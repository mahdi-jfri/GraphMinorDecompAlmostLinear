/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoGlueOuter
import all MinorDecomp.Nest.BandAlgoLetterKindLemmas
import WordRAM.Sep.Tactic

/-!
# Stage (a) Helpers and Size Bounds for Handle Lemma 10.7 (`BandAlgoLetterHandleRunCropMath`)

Provides separation-logic framing helpers, table/trace bridge lemmas, cylinder size bounds,
and explicit linear space/time bounds (`lhRunCropSpace`, `lhRunCropCost`) for Stage (a)
(`lhRunCrop`, calls 1–11 of `bandLetterHandleRun`) computing `letterHandleCropDet idx`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram
open MinorDecomp.LetterKind

/-! ## 1. Separation-Logic Framing Helpers -/

public section

theorem lhRun_free_split (p a b : ℕ) (hab : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  have hrep : List.replicate b 0 = List.replicate a 0 ++ List.replicate (b - a) 0 := by
    rw [← List.replicate_add, Nat.add_sub_cancel' hab]
  rw [Assn.free, Assn.free, Assn.free, hrep, Assn.list_append, List.length_replicate]

theorem lhRun_free_split_add (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  rw [lhRun_free_split p a (a + b) (Nat.le_add_right a b), Nat.add_sub_cancel_left]

theorem lhRun_list_pad_split (p : ℕ) (A : List ℕ) (r : ℕ) :
    Assn.list p (A ++ List.replicate r 0) = Assn.list p A * Assn.free (p + A.length) r := by
  rw [Assn.list_append, Assn.free]

theorem lhRun_encParts_split1 (p : ℕ) (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    let E := encParts ls
    let st := partStart ls i
    let P := ls.getD i []
    Assn.list p E =
      Assn.list p (E.take st) * Assn.list (p + st) P *
      Assn.list (p + st + P.length) (E.drop (st + P.length)) := by
  intro E st P
  have hle : st + P.length ≤ E.length := partStart_add_le ls hi
  have hst : st ≤ E.length := by wr_omega
  have hslice : (E.drop st).take P.length = P := encParts_drop_take ls hi
  have hE : E = E.take st ++ P ++ E.drop (st + P.length) := by
    conv_lhs => rw [← List.take_append_drop st E]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop P.length (E.drop st)]
    rw [hslice, List.drop_drop]
  conv_lhs => rw [hE]
  rw [Assn.list_append, Assn.list_append, List.length_append, List.length_take_of_le hst,
    Nat.add_assoc]

theorem lhRun_encParts_split2 (p : ℕ) (ls : List (List ℕ)) {i j : ℕ}
    (hij : i < j) (hj : j < ls.length) :
    let E := encParts ls
    let s1 := partStart ls i
    let P1 := ls.getD i []
    let s2 := partStart ls j
    let P2 := ls.getD j []
    Assn.list p E =
      Assn.list p (E.take s1) * Assn.list (p + s1) P1 *
      Assn.list (p + s1 + P1.length) ((E.drop (s1 + P1.length)).take (s2 - (s1 + P1.length))) *
      Assn.list (p + s2) P2 *
      Assn.list (p + s2 + P2.length) (E.drop (s2 + P2.length)) := by
  intro E s1 P1 s2 P2
  have hi : i < ls.length := by wr_omega
  have hle1 : s1 + P1.length ≤ E.length := partStart_add_le ls hi
  have hle2 : s2 + P2.length ≤ E.length := partStart_add_le ls hj
  have hs12 : s1 + P1.length ≤ s2 := by
    have hsucc : s1 + P1.length = partStart ls (i + 1) := (partStart_succ ls hi).symm
    rw [hsucc]
    have hsum : ((ls.take (i + 1)).map List.length).sum ≤ ((ls.take j).map List.length).sum := by
      have htk : ls.take j = ls.take (i + 1) ++ (ls.take j).drop (i + 1) := by
        conv_lhs => rw [← List.take_append_drop (i + 1) (ls.take j)]
        rw [List.take_take, Nat.min_eq_left (by wr_omega)]
      conv_rhs => rw [htk, List.map_append, List.sum_append]
      wr_omega
    dsimp only [s2, partStart]
    wr_omega
  have hsl2 : (E.drop s2).take P2.length = P2 := encParts_drop_take ls hj
  have hmid : E.drop (s1 + P1.length) =
      (E.drop (s1 + P1.length)).take (s2 - (s1 + P1.length)) ++ P2 ++ E.drop (s2 + P2.length) := by
    conv_lhs => rw [← List.take_append_drop (s2 - (s1 + P1.length)) (E.drop (s1 + P1.length))]
    rw [List.append_assoc]
    congr 1
    rw [List.drop_drop, show s1 + P1.length + (s2 - (s1 + P1.length)) = s2 by wr_omega]
    conv_lhs => rw [← List.take_append_drop P2.length (E.drop s2)]
    rw [hsl2, List.drop_drop]
  rw [lhRun_encParts_split1 p ls hi]
  conv_lhs => rw [show List.drop (partStart ls i + (ls.getD i []).length) (encParts ls) =
      E.drop (s1 + P1.length) from rfl, hmid]
  rw [Assn.list_append, Assn.list_append, List.length_append,
    List.length_take_of_le (by simp; wr_omega),
    show p + partStart ls i + (ls.getD i []).length + (s2 - (s1 + P1.length)) = p + s2 by
      dsimp only [s1, P1, s2] at hs12 ⊢; wr_omega,
    show p + partStart ls i + (ls.getD i []).length + (s2 - (s1 + P1.length) + P2.length) =
      p + s2 + P2.length by dsimp only [s1, P1, s2] at hs12 ⊢; wr_omega]
  simp only [mul_assoc]
  rfl

theorem lhRun_tab_t0_merge (p : ℕ) (M : Map) {cap : ℕ} (hcap : M.F ≤ cap) :
    Assn.list p (mapT0Table M) * Assn.free (p + M.F) (cap - M.F) = Assn.list p (tab cap M.t0N) := by
  rw [tab_t0N_eq_append_free M hcap, Assn.list_append, mapT0Table_length, Assn.free]

theorem lhRun_tab_t1_merge (p : ℕ) (M : Map) {cap : ℕ} (hcap : M.F ≤ cap) :
    Assn.list p (mapT1Table M) * Assn.free (p + M.F) (cap - M.F) = Assn.list p (tab cap M.t1N) := by
  rw [tab_t1N_eq_append_free M hcap, Assn.list_append, mapT1Table_length, Assn.free]

theorem lhRun_tab_t2_merge (p : ℕ) (M : Map) {cap : ℕ} (hcap : M.F ≤ cap) :
    Assn.list p (mapT2Table M) * Assn.free (p + M.F) (cap - M.F) = Assn.list p (tab cap M.t2N) := by
  rw [tab_t2N_eq_append_free M hcap, Assn.list_append, mapT2Table_length, Assn.free]

theorem lhRun_tab_lab_merge (p : ℕ) (M : NodeMap) {cap : ℕ} (hcap : M.F ≤ cap) :
    Assn.list p (nodeMapLabEnc M) * Assn.free (p + M.F) (cap - M.F) = Assn.list p (tab cap M.labN) := by
  rw [tab_labN_eq_append_free M hcap, Assn.list_append, nodeMapLabEnc_length, Assn.free]

/-! ## 2. Table and Trace Bridge Lemmas -/

private theorem lhRun_foldl_isNode_01 (M : NodeMap) (zs : List ℕ) (acc : List ℕ)
    (hacc : ∀ v, acc.getD v 0 = 0 ∨ acc.getD v 0 = 1) :
    ∀ v, (zs.foldl (fun acc z =>
      let c := M.labN z
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc) acc).getD v 0 = 0 ∨
      (zs.foldl (fun acc z =>
      let c := M.labN z
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc) acc).getD v 0 = 1 := by
  induction zs generalizing acc with
  | nil => exact hacc
  | cons z rest ih =>
    simp only [List.foldl_cons]
    apply ih
    intro v
    split_ifs with h1 h2
    · exact hacc v
    · by_cases hv : v < acc.length
      · rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_set]
        split_ifs
        · exact Or.inr rfl
        · rw [← List.getD_eq_getElem _ _ hv]; exact hacc v
      · rw [List.getD_eq_default _ _ (by simp; wr_omega)]; exact Or.inl rfl
    · exact hacc v

theorem lhRun_nodeMask_01 (M : NodeMap) (n v : ℕ) :
    (lcNodeMaskDet M n).getD v 0 = 0 ∨ (lcNodeMaskDet M n).getD v 0 = 1 := by
  unfold lcNodeMaskDet
  apply lhRun_foldl_isNode_01 M (List.range M.F) (List.replicate n 0)
  intro u
  by_cases hu : u < n
  · rw [List.getD_eq_getElem _ _ (by simp [hu])]; simp
  · rw [List.getD_eq_default _ _ (by simp; wr_omega)]; exact Or.inl rfl

theorem lhRun_nodeMask_length (M : NodeMap) (n : ℕ) :
    (lcNodeMaskDet M n).length = n := by
  unfold lcNodeMaskDet
  have h : ∀ (zs acc : List ℕ), (zs.foldl (fun acc z =>
      let c := M.labN z
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc) acc).length =
      acc.length := by
    intro zs
    induction zs with
    | nil => intro _; rfl
    | cons z rest ih =>
      intro acc; simp only [List.foldl_cons, ih]; split_ifs <;> simp
  rw [h]; simp

theorem lhRun_isNode_eq (M : NodeMap) (n : ℕ) :
    (fun v => decide ((lcNodeMaskDet M n).getD v 0 ≠ 0)) = lcIsNodeFn M n := by
  funext v
  rw [lcIsNodeFn_eq_maskDet]
  rcases lhRun_nodeMask_01 M n v with h0 | h1
  · simp only [List.getD_eq_getElem?_getD] at h0; simp [h0]
  · simp only [List.getD_eq_getElem?_getD] at h1; simp [h1]

theorem lhRun_edgeCellTab_length (cells : List Cell) (m : ℕ) :
    (lcEdgeCellTabDet cells m).length = m := by
  unfold lcEdgeCellTabDet
  have h1 : ∀ (es acc : List ℕ) (k : ℕ),
      (es.foldl (fun a e => if e < a.length then a.set e k else a) acc).length = acc.length := by
    intro es; induction es with
    | nil => intro _ _; rfl
    | cons e rest ih => intro acc k; simp only [List.foldl_cons, ih]; split_ifs <;> simp
  have h2 : ∀ (ks acc : List ℕ),
      (ks.foldl (fun acc k => (cells.getD k emptyCell).edges.foldl
        (fun a e => if e < a.length then a.set e k else a) acc) acc).length = acc.length := by
    intro ks; induction ks with
    | nil => intro _; rfl
    | cons k rest ih => intro acc; simp only [List.foldl_cons, ih, h1]
  rw [h2]; simp

theorem lhRun_edgeCellTab_lt (cells : List Cell) (m e : ℕ) (hpos : 0 < cells.length) :
    (lcEdgeCellTabDet cells m).getD e 0 < cells.length := by
  unfold lcEdgeCellTabDet
  have hstep : ∀ (es acc : List ℕ) (k : ℕ), k < cells.length →
      (∀ x, acc.getD x 0 < cells.length) →
      ∀ x, (es.foldl (fun a e => if e < a.length then a.set e k else a) acc).getD x 0 < cells.length := by
    intro es; induction es with
    | nil => intro acc _ _ h x; exact h x
    | cons e0 rest ih =>
      intro acc k hk hacc x
      simp only [List.foldl_cons]
      apply ih _ k hk
      intro y
      split_ifs with he0
      · by_cases hy : y < acc.length
        · rw [List.getD_eq_getElem _ _ (by simp [hy]), List.getElem_set]
          split_ifs
          · exact hk
          · rw [← List.getD_eq_getElem _ _ hy]; exact hacc y
        · rw [List.getD_eq_default _ _ (by simp; wr_omega)]; exact hpos
      · exact hacc y
  have houter : ∀ (ks acc : List ℕ), (∀ k ∈ ks, k < cells.length) →
      (∀ x, acc.getD x 0 < cells.length) →
      ∀ x, (ks.foldl (fun acc k => (cells.getD k emptyCell).edges.foldl
        (fun a e => if e < a.length then a.set e k else a) acc) acc).getD x 0 < cells.length := by
    intro ks; induction ks with
    | nil => intro acc _ h x; exact h x
    | cons k rest ih =>
      intro acc hks hacc x
      simp only [List.foldl_cons]
      apply ih _ (fun j hj => hks j (List.mem_cons_of_mem _ hj))
      exact hstep _ acc k (hks k List.mem_cons_self) hacc
  apply houter (List.range cells.length) (List.replicate m 0) (fun k hk => List.mem_range.mp hk)
  intro x
  by_cases hx : x < m
  · rw [List.getD_eq_getElem _ _ (by simp [hx])]; simpa using hpos
  · rw [List.getD_eq_default _ _ (by simp; wr_omega)]; exact hpos

/-- Tracing any grounded cycle avoiding `R.center` using the 10-word chord table `lcChordTabDet`
equals `(T.fullTrace hR hG hAv).map Fin.val`. -/
theorem lhRun_traceCycle_cyl_eq {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (i : Fin s) :
    let ls := cylParts T hR arcChoice hN P
    let cTab := lcChordTabDet R.cells fun k => ls.getD (9 + 3 * s + 2 * K + k) []
    traceCycleDet (C i)
      (fun v => decide ((lcNodeMaskDet T.map S.graph.n).getD v 0 ≠ 0))
      (fun e => (lcEdgeCellTabDet R.cells S.graph.m).getD e 0)
      (chordLookup10 cTab) =
    (T.fullTrace hR (hN.grounded i) (hN.avoids_center i)).map Fin.val := by
  classical
  intro ls cTab
  rw [lhRun_isNode_eq, ← lcEdgeCellFn_eq_tabDet]
  have hG := hN.grounded i
  have hAv := hN.avoids_center i
  unfold traceCycleDet traceCycleNodeIdxs TracedMap.fullTrace
  have hps : ((List.range (C i).verts.length).filter fun idx =>
      lcIsNodeFn T.map S.graph.n ((C i).verts.getD idx 0)) =
      (nodePositions R (C i)).map Fin.val := by
    unfold nodePositions
    have hr : List.range (C i).verts.length = (List.finRange (C i).verts.length).map Fin.val := by
      apply List.ext_getElem (by simp); intro j _ _; simp
    rw [hr, List.filter_map]
    congr 1
    apply List.filter_congr
    intro j _
    simp only [Function.comp_apply, List.getD_eq_getElem _ _ j.2]
    have hv_lt : (C i).verts[j.1]'j.2 < S.graph.n := hG.1.2.2.2.2.1 _ (List.getElem_mem j.2)
    rw [Bool.eq_iff_iff, lcIsNodeFn_spec T.map S.graph.n hv_lt, decide_eq_true_eq, T.isNode_iff]
  rw [hps]
  wr_set ps := nodePositions R (C i)
  apply List.ext_getElem (by simp)
  intro j h1 _
  have hj : j < ps.length := by simpa using h1
  have hj1 : (j + 1) % ps.length < ps.length := Nat.mod_lt _ (by wr_omega)
  have hgj : (ps.map Fin.val).getD j 0 = (ps[j]'hj).1 := by
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
  have hgj1 : (ps.map Fin.val).getD ((j + 1) % ps.length) 0 = (ps[(j + 1) % ps.length]'hj1).1 := by
    rw [List.getD_eq_getElem _ _ (by simp [hj1]), List.getElem_map]
  simp only [List.length_map, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [hgj, hgj1]
  have ha_lt : (ps[j]'hj).1 < (C i).verts.length := (ps[j]'hj).2
  have hb_lt : (ps[(j + 1) % ps.length]'hj1).1 < (C i).verts.length := (ps[(j + 1) % ps.length]'hj1).2
  have he_lt : (ps[j]'hj).1 < (C i).edges.length := hG.1.2.1.symm ▸ ha_lt
  rw [List.getD_eq_getElem _ _ he_lt, List.getD_eq_getElem _ _ ha_lt,
    List.getD_eq_getElem _ _ hb_lt]
  have hedge_lt : (C i).edges[(ps[j]'hj).1]'he_lt < S.graph.m := hG.1.edge_lt ⟨(ps[j]'hj).1, he_lt⟩
  rw [lcEdgeCellFn_rendition hR hedge_lt]
  have hci : Rendition.cellOfEdge hR hedge_lt = Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1 :=
    (Rendition.cycleCellAt_eq_of_lt hR hG.1 ha_lt).symm
  rw [hci]
  have hne : (Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1).1 ≠ R.center := by
    intro hctr
    have hlt : R.center < R.cells.length := hctr ▸ (Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1).2
    have hfin : Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1 = ⟨R.center, hlt⟩ := Fin.ext hctr
    have hm := Rendition.cellOfEdge_mem hR hedge_lt
    simp only [hci, hfin] at hm
    exact hAv hlt _ (List.getElem_mem he_lt) hm
  have h3 : R.cells[Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1].ports.length ≤ 3 :=
    hCyl.2 _ hne
  have hge2 : 2 ≤ ps.length := by
    have hfl := T.fullTrace_length hR hG hAv
    have hfl' : (T.fullTrace hR hG hAv).length = ps.length := by
      unfold TracedMap.fullTrace; simp [ps]
    have := hG.cycleNodes_length_ge_two hR
    wr_omega
  have ha_mem : (C i).verts[(ps[j]'hj).1]'ha_lt ∈
      R.cells[Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1].ports := by
    have hmem_v : (C i).verts[(ps[j]'hj).1]'ha_lt ∈
        R.cells[Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1].verts := by
      have hm := (Rendition.cycleCellAt_ends_mem hR hG.1 (ps[j]'hj).1).1
      simpa [Nat.mod_eq_of_lt ha_lt] using hm
    have hnode : R.map.IsNode ((C i).verts[(ps[j]'hj).1]'ha_lt) := by
      have hm := List.mem_filter.mp (List.getElem_mem hj)
      simpa using hm.2
    exact hR.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _) _ hmem_v hnode
  have hab : (C i).verts[(ps[j]'hj).1]'ha_lt ≠
      (C i).verts[(ps[(j + 1) % ps.length]'hj1).1]'hb_lt := by
    intro heq
    have hinj := List.Nodup.getElem_inj_iff hG.1.2.2.1 |>.mp heq
    have hps_nd : ps.Nodup := List.Nodup.filter _ (List.nodup_finRange _)
    have hj_eq : j = (j + 1) % ps.length :=
      (List.Nodup.getElem_inj_iff hps_nd).mp (Fin.ext hinj)
    by_cases hlast : j + 1 < ps.length
    · rw [Nat.mod_eq_of_lt hlast] at hj_eq; wr_omega
    · have : j + 1 = ps.length := by wr_omega
      rw [this, Nat.mod_self] at hj_eq; wr_omega
  have hb_mem : (C i).verts[(ps[(j + 1) % ps.length]'hj1).1]'hb_lt ∈
      R.cells[Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1].ports := by
    let L := (C i).verts.length
    let a := (ps[j]'hj).1
    let b := (ps[(j + 1) % ps.length]'hj1).1
    let d := if a < b then b - a else b + L - a
    have hab_idx : a ≠ b := fun h => hab (by congr 1)
    have hd_pos : 0 < d := by dsimp only [d]; split_ifs <;> wr_omega
    have hd_lt : d < L := by dsimp only [d]; split_ifs <;> wr_omega
    have hps_pw : ps.Pairwise (· < ·) := by
      dsimp only [ps, nodePositions]
      exact List.Pairwise.filter _ (List.pairwise_lt_finRange L)
    have hno : ∀ t, 0 < t → t < d →
        ¬ Rendition.IsTransitionPos hR hG.1 ⟨(a + t) % L, Nat.mod_lt _ hG.1.1⟩ := by
      intro t ht0 htd htr
      have hnode := Rendition.isTransitionPos_isNode hR hG.1 htr
      have hmem_ps : (⟨(a + t) % L, Nat.mod_lt _ hG.1.1⟩ : Fin L) ∈ ps := by
        dsimp only [ps, nodePositions]
        exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hnode⟩
      rcases List.mem_iff_getElem.mp hmem_ps with ⟨k, hk, hkeq⟩
      have hval : (ps[k]'hk).1 = (a + t) % L := congrArg Fin.val hkeq
      by_cases hlast : j + 1 < ps.length
      · have hmod : (j + 1) % ps.length = j + 1 := Nat.mod_eq_of_lt hlast
        have hab_lt : a < b := by
          have := List.pairwise_iff_getElem.mp hps_pw j (j + 1) hj hlast (by wr_omega)
          simpa [a, b, hmod] using this
        have hd_eq : d = b - a := by simp [d, hab_lt]
        have hmod_at : (a + t) % L = a + t := Nat.mod_eq_of_lt (by wr_omega)
        have hlt_kj : j < k := by
          by_contra hle
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
          · wr_omega
          · have := List.pairwise_iff_getElem.mp hps_pw k j hk hj hlt; wr_omega
        have hlt_k1 : k < j + 1 := by
          by_contra hle
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
          · have hbv : b = (ps[j + 1]'hlast).1 := by simp only [b, hmod]
            wr_omega
          · have := List.pairwise_iff_getElem.mp hps_pw (j + 1) k hlast hk hlt
            have hbv : b = (ps[j + 1]'hlast).1 := by simp only [b, hmod]
            wr_omega
        wr_omega
      · have hj_last : j + 1 = ps.length := by wr_omega
        have hmod : (j + 1) % ps.length = 0 := by rw [hj_last, Nat.mod_self]
        have hba_lt : b < a := by
          have := List.pairwise_iff_getElem.mp hps_pw 0 j (by wr_omega) hj (by wr_omega)
          simpa [a, b, hmod] using this
        have hd_eq : d = b + L - a := by dsimp only [d]; split_ifs <;> wr_omega
        by_cases hwrap : a + t < L
        · have hmod_at : (a + t) % L = a + t := Nat.mod_eq_of_lt hwrap
          have hlt_jk : j < k := by
            by_contra hle
            rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
            · wr_omega
            · have := List.pairwise_iff_getElem.mp hps_pw k j hk hj hlt; wr_omega
          wr_omega
        · have hmod_at : (a + t) % L = a + t - L := by
            have hsub : a + t = (a + t - L) + L := by wr_omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
          have hlt_k0 : k < 0 := by
            by_contra hle
            rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with h0 | hgt
            · have h0' : k = 0 := by wr_omega
              subst h0'
              have hbv : b = (ps[0]'(by wr_omega)).1 := by simp only [b, hmod]
              wr_omega
            · have := List.pairwise_iff_getElem.mp hps_pw 0 k (by wr_omega) hk hgt
              have hbv : b = (ps[0]'(by wr_omega)).1 := by simp only [b, hmod]
              wr_omega
          wr_omega
    have hsame := Rendition.same_cell_between_transitions hR hG.1 a d hno
    have hprev := hsame (d - 1) (by wr_omega)
    have hmem_v : (C i).verts[b]'hb_lt ∈ R.cells[Rendition.cycleCellAt hR hG.1 a].verts := by
      have hm := (Rendition.cycleCellAt_ends_mem hR hG.1 (a + (d - 1))).2
      have hmod_b : (a + (d - 1) + 1) % (C i).verts.length = b := by
        have hsum : a + (d - 1) + 1 = a + d := by wr_omega
        rw [hsum]; dsimp only [d, L]; split_ifs
        · rw [show a + (b - a) = b by wr_omega, Nat.mod_eq_of_lt hb_lt]
        · rw [show a + (b + (C i).verts.length - a) = b + (C i).verts.length by wr_omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
      simpa [hprev, hmod_b] using hm
    have hnode : R.map.IsNode ((C i).verts[b]'hb_lt) := by
      have hm := List.mem_filter.mp (List.getElem_mem hj1)
      simpa using hm.2
    exact hR.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _) _ hmem_v hnode
  exact lcChordTabDet_cylParts_lookup T hR arcChoice hN P
    (Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1) hne h3 ha_mem hb_mem hab

/-- Pulling `tab M.F M.labN` through `kept.map Fin.val` gives `nodeMapLabEnc (concretePeelMap M C kept)`. -/
theorem lhRun_peel_labN_map (M : NodeMap) (C : List (Fin M.F)) (kept : List (Fin M.F)) :
    ((kept.map Fin.val).map fun z => (tab M.F M.labN).getD z 0) =
      nodeMapLabEnc (concretePeelMap M C kept) := by
  apply List.ext_getElem (by simp [nodeMapLabEnc, concretePeelMap])
  intro k h1 _
  have hk : k < kept.length := by simpa using h1
  simp only [List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by simp [kept[k].2]), surf_getElem_tab]
  have hk' : k < (concretePeelMap M C kept).F := hk
  have hget := nodeMapLabEnc_getElem (concretePeelMap M C kept) ⟨k, hk'⟩
  rw [hget]
  simp only [NodeMap.labN, concretePeelMap]
  split_ifs with hlt
  · rfl
  · exact absurd (kept[k]'hk).2 hlt

/-! ## 3. Cylinder Size Bounds and Transaction Pullback Helpers -/

theorem lhRun_part_len_le_encParts (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    (ls.getD i []).length ≤ (encParts ls).length := by
  have := partStart_add_le ls hi; wr_omega

theorem lhRun_n_le_rend {S : Society} {R : Rendition} (hR : R.IsRendition S) :
    S.graph.n ≤ R.encode.length := by
  have hcov : Finset.range S.graph.n ⊆
      (Finset.range R.map.F).biUnion (fun z =>
        if hz : z < R.map.F then match R.map.lab ⟨z, hz⟩ with | some v => {v} | none => ∅ else ∅) ∪
      (R.cells.map Cell.verts).flatten.toFinset := by
    intro v hv
    rw [Finset.mem_range] at hv
    rcases hR.2.2.2.2.2.2.2.2.2.1 v hv with ⟨z, hz⟩ | ⟨c, hc, hvc⟩
    · apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      refine ⟨z.1, Finset.mem_range.mpr z.2, ?_⟩
      rw [dite_eq_left z.2, hz]
      exact Finset.mem_singleton_self v
    · apply Finset.mem_union_right
      exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨c.verts, List.mem_map_of_mem hc, hvc⟩)
  have hcard1 := Finset.card_le_card hcov
  rw [Finset.card_range] at hcard1
  have hcard2 := Finset.card_union_le
    ((Finset.range R.map.F).biUnion fun z =>
      if hz : z < R.map.F then match R.map.lab ⟨z, hz⟩ with | some v => {v} | none => ∅ else ∅)
    (R.cells.map Cell.verts).flatten.toFinset
  have hcardA : ((Finset.range R.map.F).biUnion fun z =>
      if hz : z < R.map.F then match R.map.lab ⟨z, hz⟩ with | some v => {v} | none => ∅ else ∅).card ≤
      R.map.F := by
    calc _ ≤ ∑ z ∈ Finset.range R.map.F,
        (if hz : z < R.map.F then match R.map.lab ⟨z, hz⟩ with | some v => ({v} : Finset ℕ) | none => ∅ else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Finset.range R.map.F, 1 := by
          apply Finset.sum_le_sum; intro z _
          split_ifs with hz
          · cases R.map.lab ⟨z, hz⟩ <;> simp
          · simp
      _ = R.map.F := by simp
  have hcardB : (R.cells.map Cell.verts).flatten.toFinset.card ≤
      (R.cells.map Cell.verts).flatten.length := List.toFinset_card_le _
  have hflat_le : (R.cells.map Cell.verts).flatten.length ≤ (R.cells.flatMap Cell.encode).length := by
    induction R.cells with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.length_append,
        glueCell_encode_length] at ih ⊢
      wr_omega
  have hRenc : R.encode.length = 1 + 4 * R.map.F + 2 + (R.cells.flatMap Cell.encode).length + 1 := by
    simp [Rendition.encode, glueNodeMap_encode_length]; wr_omega
  wr_omega

theorem lhRun_cells_flat_le_rend (R : Rendition) :
    (R.cells.map Cell.ports).flatten.length ≤ R.encode.length ∧
    (R.cells.map Cell.verts).flatten.length ≤ R.encode.length ∧
    (R.cells.map Cell.edges).flatten.length ≤ R.encode.length ∧
    (R.cells.flatMap Cell.encode).length ≤ R.encode.length ∧
    R.cells.length ≤ R.encode.length ∧
    1 + 4 * R.map.F + 2 + (R.cells.flatMap Cell.encode).length + 1 = R.encode.length := by
  have hsum : (R.cells.map Cell.ports).flatten.length + (R.cells.map Cell.verts).flatten.length +
      (R.cells.map Cell.edges).flatten.length + 4 * R.cells.length =
      (R.cells.flatMap Cell.encode).length := by
    induction R.cells with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.length_append,
        List.length_cons, glueCell_encode_length] at ih ⊢
      wr_omega
  have hRenc : R.encode.length = 1 + 4 * R.map.F + 2 + (R.cells.flatMap Cell.encode).length + 1 := by
    simp [Rendition.encode, glueNodeMap_encode_length]; wr_omega
  wr_omega

theorem lhRun_cyl_sum_rays_le {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) :
    ((List.range K).map fun k => if h : k < K then (P ⟨k, h⟩).verts.length else 0).sum ≤
      (encodeCylinder T hR arcChoice hN P).length := by
  unfold encodeCylinder
  rw [encParts_length]
  have hsub : ((List.range K).map fun k => if h : k < K then (P ⟨k, h⟩).verts.length else 0).sum ≤
      ((cylParts T hR arcChoice hN P).map List.length).sum := by
    unfold cylParts
    simp only [List.map_append, List.sum_append]
    have hEq : ((List.range K).map fun k => if h : k < K then (P ⟨k, h⟩).verts.length else 0) =
        ((List.ofFn fun k : Fin K => (P k).verts).map List.length) := by
      apply List.ext_getElem (by simp)
      intro j h1 _
      have hj : j < K := by simpa using h1
      simp [hj]
    rw [hEq]; wr_omega
  wr_omega

theorem lhRun_vInv_agree_cropTx {n m s r : ℕ} {vMask eMask bA bB vInv eInv : List ℕ}
    {Ps : List Path}
    (hvInv : ∀ v < n, vMask.getD v 0 ≠ 0 → vInv.getD v 0 = (ascCompactList n vMask).idxOf v)
    (heInv : ∀ e < m, eMask.getD e 0 ≠ 0 → eInv.getD e 0 = (ascCompactList m eMask).idxOf e)
    (hPs : ∀ j < r,
      let Q := Ps.getD (s + j) ⟨[], []⟩
      let ba := bA.getD j 0
      let bb := bB.getD j 0
      Q.edges.length + 1 = Q.verts.length ∧ ba + bb + 1 < Q.verts.length ∧
      (∀ v ∈ Q.verts, v < n) ∧ (∀ e ∈ Q.edges, e < m) ∧
      (∀ v ∈ (Q.verts.drop ba).take (Q.verts.length - bb - ba), vMask.getD v 0 ≠ 0) ∧
      (∀ e ∈ (Q.edges.drop ba).take (Q.verts.length - bb - ba - 1), eMask.getD e 0 ≠ 0)) :
    lcCropTxDet Ps s r bA bB vInv eInv =
      ⟨(List.range r).map fun j =>
        cropLinkagePathDet (bA.getD j 0) (bB.getD j 0)
          (ascInvTable n (ascCompactList n vMask)) (ascInvTable m (ascCompactList m eMask))
          (Ps.getD (s + j) ⟨[], []⟩)⟩ := by
  simp only [lcCropTxDet, Transaction.mk.injEq]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  obtain ⟨hE, hba, hvlt, helt, hvm, hem⟩ := hPs j hj
  wr_set Q := Ps.getD (s + j) ⟨[], []⟩
  wr_set ba := bA.getD j 0
  wr_set bb := bB.getD j 0
  have hv1 := lcCropPath_verts ba bb vInv eInv Q (by wr_omega)
  have hv2 := lcCropPath_verts ba bb (ascInvTable n (ascCompactList n vMask))
    (ascInvTable m (ascCompactList m eMask)) Q (by wr_omega)
  have he1 := lcCropPath_edges ba bb vInv eInv Q hE (by wr_omega)
  have he2 := lcCropPath_edges ba bb (ascInvTable n (ascCompactList n vMask))
    (ascInvTable m (ascCompactList m eMask)) Q hE (by wr_omega)
  cases h1 : cropLinkagePathDet ba bb vInv eInv Q with
  | mk vs1 es1 =>
    cases h2 : cropLinkagePathDet ba bb (ascInvTable n (ascCompactList n vMask))
        (ascInvTable m (ascCompactList m eMask)) Q with
    | mk vs2 es2 =>
      rw [h1] at hv1 he1; rw [h2] at hv2 he2
      dsimp only at hv1 he1 hv2 he2
      rw [Path.mk.injEq]
      constructor
      · rw [hv1, hv2]
        apply List.map_congr_left
        intro v hv
        have hlt := hvlt v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
        rw [hvInv v hlt (hvm v hv), List.getD_eq_getElem _ _ (by simp [ascInvTable, hlt])]
        simp [ascInvTable]
      · rw [he1, he2]
        apply List.map_congr_left
        intro e he
        have hlt := helt e (List.mem_of_mem_drop (List.mem_of_mem_take he))
        rw [heInv e hlt (hem e he), List.getD_eq_getElem _ _ (by simp [ascInvTable, hlt])]
        simp [ascInvTable]

theorem lhRun_vInv_agree_list {n : ℕ} {vMask vInv xs : List ℕ}
    (hvInv : ∀ v < n, vMask.getD v 0 ≠ 0 → vInv.getD v 0 = (ascCompactList n vMask).idxOf v)
    (hxs : ∀ v ∈ xs, v < n ∧ vMask.getD v 0 ≠ 0) :
    xs.map (fun v => vInv.getD v 0) =
      xs.map (fun v => (ascInvTable n (ascCompactList n vMask)).getD v 0) := by
  apply List.map_congr_left
  intro v hv
  obtain ⟨hlt, hnz⟩ := hxs v hv
  rw [hvInv v hlt hnz, List.getD_eq_getElem _ _ (by simp [ascInvTable, hlt])]
  simp [ascInvTable]

theorem lhRun_cropTx_encode_le {s r : ℕ} {bA bB vInv eInv : List ℕ} {Ps : List Path}
    (hsr : s + r ≤ Ps.length)
    (hPs : ∀ j < r,
      let Q := Ps.getD (s + j) ⟨[], []⟩
      Q.edges.length + 1 = Q.verts.length ∧ bA.getD j 0 + bB.getD j 0 + 1 < Q.verts.length) :
    (lcCropTxDet Ps s r bA bB vInv eInv).encode.length ≤ (Transaction.mk Ps).encode.length := by
  simp only [Transaction.encode, List.length_cons, lcCropTxDet]
  have hle : (((List.range r).map fun j =>
      cropLinkagePathDet (bA.getD j 0) (bB.getD j 0) vInv eInv (Ps.getD (s + j) ⟨[], []⟩)).flatMap
      Path.encode).length ≤ (Ps.flatMap Path.encode).length := by
    have hsplit : (Ps.flatMap Path.encode).length =
        ((Ps.take s).flatMap Path.encode).length +
        (((Ps.drop s).take r).flatMap Path.encode).length +
        ((Ps.drop (s + r)).flatMap Path.encode).length := by
      have h1 : Ps = Ps.take s ++ (Ps.drop s).take r ++ Ps.drop (s + r) := by
        conv_lhs => rw [← List.take_append_drop s Ps]
        rw [List.append_assoc]; congr 1
        conv_lhs => rw [← List.take_append_drop r (Ps.drop s)]
        rw [List.drop_drop]
      conv_lhs => rw [h1]
      rw [List.flatMap_append, List.flatMap_append, List.length_append, List.length_append]
    suffices (((List.range r).map fun j =>
        cropLinkagePathDet (bA.getD j 0) (bB.getD j 0) vInv eInv (Ps.getD (s + j) ⟨[], []⟩)).flatMap
        Path.encode).length ≤ (((Ps.drop s).take r).flatMap Path.encode).length by wr_omega
    clear hsplit
    induction r with
    | zero => simp
    | succ k ih =>
      have hk : k < (Ps.drop s).length := by simp; wr_omega
      have hsk : s + k < Ps.length := by wr_omega
      have ih' := ih (by wr_omega) (fun j hj => hPs j (by wr_omega))
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_singleton, List.length_append,
        List.take_succ_eq_append_getElem hk, List.flatMap_append, List.flatMap_singleton,
        List.length_append]
      obtain ⟨hE, hba⟩ := hPs k (by wr_omega)
      rw [List.getD_eq_getElem _ _ hsk] at hE hba ⊢
      have hdrop_eq : (Ps.drop s)[k]'hk = Ps[s + k]'hsk := List.getElem_drop
      rw [hdrop_eq]
      have hlv := lcCropPath_verts_length (bA.getD k 0) (bB.getD k 0) vInv eInv Ps[s + k] (by wr_omega)
      have hle' := lcCropPath_edges_length (bA.getD k 0) (bB.getD k 0) vInv eInv Ps[s + k] hE (by wr_omega)
      have hPenc : Ps[s + k].encode.length = 2 + Ps[s + k].verts.length + Ps[s + k].edges.length :=
        (glue_path_encode_fields Ps[s + k]).2.2.1
      have hCenc : (cropLinkagePathDet (bA.getD k 0) (bB.getD k 0) vInv eInv Ps[s + k]).encode.length =
          2 + (cropLinkagePathDet (bA.getD k 0) (bB.getD k 0) vInv eInv Ps[s + k]).verts.length +
            (cropLinkagePathDet (bA.getD k 0) (bB.getD k 0) vInv eInv Ps[s + k]).edges.length :=
        (glue_path_encode_fields _).2.2.1
      wr_omega
  wr_omega

end

/-! ## 4. Explicit Linear Space and Cost Bounds for Stage (a) -/

@[expose] public section

/-- Explicit linear heap space (in words) consumed by Stage (a) (`lhRunCrop`). -/
def lhRunCropSpace (cylLen linkLen : ℕ) : ℕ :=
  200 * cylLen + 4 * linkLen + 300

/-- Explicit linear time cost (with numeral constant) of Stage (a) (`lhRunCrop`). -/
def lhRunCropCost (cylLen linkLen : ℕ) : ℕ :=
  24000 * cylLen + 800 * linkLen + 15000

end

end MinorDecomp
