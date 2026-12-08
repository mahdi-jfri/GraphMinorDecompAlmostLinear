/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossDet
import all MinorDecomp.Nest.InnerCrop
import MinorDecomp.Nest.Orientation
import all MinorDecomp.Nest.BandAlgoLetterBuildMath
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Facts about the letter programs that hold for both kinds (`BandAlgoLetterKindLemmas`)

The letter programs of Lemma 10.7 (the crosscap one, `letterCrossDet`, and the handle one,
`letterHandleDet`) share their first stages: they read a cylinder, mark the nodes and the cells of
the edges, trace cycles, and peel maps along cycles. This file proves the facts about these shared
steps that the certificates of both programs use.

* Section 0: the masks `lcSideMaskDet` and `lcOnCycleMaskDet` mark what they should, `lcFlagsFin`
  inverts `List.map Fin.val`, `lcIsNodeFn` marks the nodes of a map, and `lcEdgeCellFn` gives the
  cell of an edge.
* Section 2: the traced cycle `traceCycleDet` equals the full trace `TracedMap.fullTrace`.
* Section 4: reversing a cycle, flipping its flags with `Map.alignOrient`, and aligning it to a
  side; and the flags of a peeled map, read through `peelMapDetIso`.

Nothing here depends on the kind of the band.
-/

namespace MinorDecomp.LetterKind

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 0. Masks, flags, nodes and edge cells -/

public section

lemma lcSideMaskDet_getD_eq_one (M : Map) (C : List (Fin M.F)) (f_side z : Fin M.F) :
    (lcSideMaskDet M C f_side).getD z.1 0 = 1 ↔ M.SameFaceSide C f_side z := by
  classical
  rw [List.getD_eq_getElem _ _ (by simp [lcSideMaskDet, z.2])]
  simp only [lcSideMaskDet, List.getElem_ofFn]
  split_ifs with h <;> simp [h]

lemma lcOnCycleMaskDet_getD_eq_one (M : Map) (C : List (Fin M.F)) (z : Fin M.F) :
    (lcOnCycleMaskDet M C).getD z.1 0 = 1 ↔ M.OnCycle C z := by
  classical
  rw [List.getD_eq_getElem _ _ (by simp [lcOnCycleMaskDet, z.2])]
  simp only [lcOnCycleMaskDet, List.getElem_ofFn]
  split_ifs with h <;> simp [h]

lemma lcFlagsFin_of_lt (M : NodeMap) (fs : List ℕ) (h : ∀ z ∈ fs, z < M.F) :
    (lcFlagsFin M fs).map Fin.val = fs := by
  induction fs with
  | nil => rfl
  | cons a tl ih =>
    have ha : a < M.F := h a (List.mem_cons_self ..)
    simp only [lcFlagsFin, List.filterMap_cons, dite_eq_left ha, List.map_cons]
    congr 1
    exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)

lemma lcFlagsFin_map_val (M : NodeMap) (fs : List (Fin M.F)) :
    lcFlagsFin M (fs.map Fin.val) = fs := by
  induction fs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, lcFlagsFin, List.filterMap_cons, dite_eq_left a.2]
    exact congrArg (a :: ·) ih

private lemma foldl_isNode_getD (M : NodeMap) (zs : List ℕ) (acc : List ℕ) {v : ℕ}
    (hv : v < acc.length) :
    (zs.foldl (fun acc z =>
      let c := M.labN z
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc) acc).getD v 0 = 1 ↔
      acc.getD v 0 = 1 ∨ ∃ z ∈ zs, M.labN z = v + 1 := by
  induction zs generalizing acc with
  | nil => simp
  | cons z rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hlen' : (let c := M.labN z; if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc).length = acc.length := by
      dsimp only; split_ifs <;> simp
    rw [ih _ (by rw [hlen']; exact hv)]
    have hstep : (let c := M.labN z; if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc).getD v 0 = 1 ↔
        acc.getD v 0 = 1 ∨ M.labN z = v + 1 := by
      dsimp only
      by_cases hc0 : M.labN z = 0
      · simp [hc0]
      · by_cases hlt : M.labN z - 1 < acc.length
        · rw [ite_eq_right hc0, ite_eq_left hlt,
            List.getD_eq_getElem _ _ (by simp; exact hv), List.getElem_set,
            List.getD_eq_getElem _ _ hv]
          by_cases heq : M.labN z - 1 = v
          · have : M.labN z = v + 1 := by wr_omega
            simp [this]
          · have : M.labN z ≠ v + 1 := by wr_omega
            simp [heq, this]
        · rw [ite_eq_right hc0, ite_eq_right hlt]
          have : M.labN z ≠ v + 1 := by wr_omega
          simp [this]
    rw [hstep]
    constructor
    · rintro ((hacc | hzv) | ⟨w, hw, hlw⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨z, Or.inl rfl, hzv⟩
      · exact Or.inr ⟨w, Or.inr hw, hlw⟩
    · rintro (hacc | ⟨w, rfl | hw, hlw⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hlw)
      · exact Or.inr ⟨w, hw, hlw⟩

lemma labN_eq_succ_iff (M : NodeMap) {z : Fin M.F} {v : ℕ} :
    M.labN z.1 = v + 1 ↔ M.lab z = some v := by
  have h := NodeMap.labN_val M z
  rw [h]
  cases M.lab z with
  | none => simp [labCode]
  | some u => simp [labCode]

lemma lcIsNodeFn_spec (M : NodeMap) (n : ℕ) {v : ℕ} (hv : v < n) :
    lcIsNodeFn M n v = true ↔ M.IsNode v := by
  unfold lcIsNodeFn
  dsimp only
  rw [beq_iff_eq, foldl_isNode_getD M (List.range M.F) (List.replicate n 0) (by simp [hv])]
  have h0 : (List.replicate n 0).getD v 0 ≠ 1 := by
    rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp
  simp only [h0, false_or, List.mem_range]
  constructor
  · rintro ⟨z, hz, hlab⟩
    exact ⟨⟨z, hz⟩, (labN_eq_succ_iff M (z := ⟨z, hz⟩)).mp hlab⟩
  · rintro ⟨z, hz⟩
    exact ⟨z.1, z.2, (labN_eq_succ_iff M (z := z)).mpr hz⟩

private lemma foldl_setVal_len (es : List ℕ) (k : ℕ) (acc : List ℕ) :
    (es.foldl (fun a e => if e < a.length then a.set e k else a) acc).length = acc.length := by
  induction es generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, ih]
    split_ifs <;> simp

private lemma foldl_setVal_getD (es : List ℕ) (k : ℕ) (acc : List ℕ) {e : ℕ} (he : e < acc.length) :
    (es.foldl (fun a x => if x < a.length then a.set x k else a) acc).getD e 0 =
      if e ∈ es then k else acc.getD e 0 := by
  induction es generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hlen' : (if x < acc.length then acc.set x k else acc).length = acc.length := by
      split_ifs <;> simp
    rw [ih _ (by rw [hlen']; exact he)]
    by_cases hmem : e ∈ rest
    · simp [hmem]
    · simp only [List.mem_cons, hmem, or_false, ite_false]
      by_cases hxe : e = x
      · subst hxe
        rw [ite_eq_left rfl, ite_eq_left he, List.getD_eq_getElem _ _ (by simp; exact he),
          List.getElem_set_self]
      · rw [ite_eq_right hxe]
        by_cases hx : x < acc.length
        · rw [ite_eq_left hx, List.getD_eq_getElem _ _ (by simp; exact he),
            List.getElem_set_ne (Ne.symm hxe), List.getD_eq_getElem _ _ he]
        · rw [ite_eq_right hx]

private lemma foldl_edgeCell_getD (cells : List Cell) (ks : List ℕ) (acc : List ℕ)
    {e k0 : ℕ} (he : e < acc.length) (hk0 : k0 ∈ ks)
    (he_in : e ∈ (cells.getD k0 emptyCell).edges)
    (huniq : ∀ k ∈ ks, e ∈ (cells.getD k emptyCell).edges → k = k0) :
    (ks.foldl (fun acc k => (cells.getD k emptyCell).edges.foldl
      (fun a x => if x < a.length then a.set x k else a) acc) acc).getD e 0 = k0 := by
  induction ks generalizing acc with
  | nil => simp at hk0
  | cons k rest ih =>
    simp only [List.foldl_cons]
    have hlen' : ((cells.getD k emptyCell).edges.foldl
        (fun a x => if x < a.length then a.set x k else a) acc).length = acc.length :=
      foldl_setVal_len _ _ _
    by_cases hk_rest : k0 ∈ rest
    · exact ih _ (by rw [hlen']; exact he) hk_rest
        (fun j hj hej => huniq j (List.mem_cons_of_mem _ hj) hej)
    · have hk_eq : k = k0 := (List.mem_cons.mp hk0).resolve_right hk_rest |>.symm
      subst hk_eq
      have hnone : ∀ j ∈ rest, e ∉ (cells.getD j emptyCell).edges := fun j hj hej =>
        hk_rest (huniq j (List.mem_cons_of_mem _ hj) hej ▸ hj)
      have hpres : ∀ (js : List ℕ) (a : List ℕ), e < a.length →
          (∀ j ∈ js, e ∉ (cells.getD j emptyCell).edges) →
          (js.foldl (fun b j => (cells.getD j emptyCell).edges.foldl
            (fun c x => if x < c.length then c.set x j else c) b) a).getD e 0 = a.getD e 0 := by
        intro js
        induction js with
        | nil => intro _ _ _; rfl
        | cons j tl ihj =>
          intro a ha hno
          simp only [List.foldl_cons]
          have ha' : e < ((cells.getD j emptyCell).edges.foldl
              (fun c x => if x < c.length then c.set x j else c) a).length := by
            rw [foldl_setVal_len]; exact ha
          rw [ihj _ ha' (fun r hr => hno r (List.mem_cons_of_mem _ hr)),
            foldl_setVal_getD _ _ _ ha, ite_eq_right (hno j (List.mem_cons_self ..))]
      rw [hpres rest _ (by rw [hlen']; exact he) hnone, foldl_setVal_getD _ _ _ he, ite_eq_left he_in]

lemma lcEdgeCellFn_eq (cells : List Cell) (m : ℕ) {e : ℕ} (he : e < m)
    {k : Fin cells.length} (hmem : e ∈ cells[k].edges)
    (huniq : ∀ k' : Fin cells.length, e ∈ cells[k'].edges → k' = k) :
    lcEdgeCellFn cells m e = k.1 := by
  unfold lcEdgeCellFn
  refine foldl_edgeCell_getD cells (List.range cells.length) (List.replicate m 0) (by simp [he])
    (List.mem_range.mpr k.2) (by rw [List.getD_eq_getElem _ _ k.2]; exact hmem) ?_
  intro j hj hej
  have hjlt : j < cells.length := List.mem_range.mp hj
  rw [List.getD_eq_getElem _ _ hjlt] at hej
  exact congrArg Fin.val (huniq ⟨j, hjlt⟩ hej)

lemma lcEdgeCellFn_rendition {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {e : ℕ} (he : e < S.graph.m) :
    lcEdgeCellFn R.cells S.graph.m e = (Rendition.cellOfEdge hR he).1 := by
  exact lcEdgeCellFn_eq R.cells S.graph.m he (Rendition.cellOfEdge_mem hR he)
    (fun k' hk' => Rendition.cellOfEdge_unique hR he hk')

/-! ## 1. The traced cycle is the full trace -/

lemma traceCycleDet_eq_fullTrace {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    let chordT (k a b : ℕ) : ℕ :=
      if hk : k < R.cells.length then
        if hc : k = R.center then 0 else ((T.cellData ⟨k, hk⟩ hc).chord a b).1
      else 0
    lcFlagsFin T.map (traceCycleDet C (lcIsNodeFn T.map S.graph.n)
      (lcEdgeCellFn R.cells S.graph.m) chordT) = T.fullTrace hR hG hAv := by
  classical
  intro chordT
  have hraw : traceCycleDet C (lcIsNodeFn T.map S.graph.n)
      (lcEdgeCellFn R.cells S.graph.m) chordT = (T.fullTrace hR hG hAv).map Fin.val := by
    unfold traceCycleDet traceCycleNodeIdxs TracedMap.fullTrace
    have hps : ((List.range C.verts.length).filter fun idx =>
        lcIsNodeFn T.map S.graph.n (C.verts.getD idx 0)) =
        (nodePositions R C).map Fin.val := by
      unfold nodePositions
      have hr : List.range C.verts.length = (List.finRange C.verts.length).map Fin.val := by
        apply List.ext_getElem (by simp); intro i h1 h2; simp
      rw [hr, List.filter_map]
      congr 1
      apply List.filter_congr
      intro i _
      simp only [Function.comp_apply, List.getD_eq_getElem _ _ i.2]
      have hv_lt : C.verts[i.1]'i.2 < S.graph.n := hG.1.2.2.2.2.1 _ (List.getElem_mem i.2)
      rw [Bool.eq_iff_iff, lcIsNodeFn_spec T.map S.graph.n hv_lt, decide_eq_true_eq,
        T.isNode_iff]
    rw [hps]
    wr_set ps := nodePositions R C
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < ps.length := by simpa using h1
    have hj1 : (j + 1) % ps.length < ps.length := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
    have hgj : (ps.map Fin.val).getD j 0 = (ps[j]'hj).1 := by
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
    have hgj1 : (ps.map Fin.val).getD ((j + 1) % ps.length) 0 = (ps[(j + 1) % ps.length]'hj1).1 := by
      rw [List.getD_eq_getElem _ _ (by simp [hj1]), List.getElem_map]
    simp only [List.length_map, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hgj, hgj1]
    have ha_lt : (ps[j]'hj).1 < C.verts.length := (ps[j]'hj).2
    have hb_lt : (ps[(j + 1) % ps.length]'hj1).1 < C.verts.length := (ps[(j + 1) % ps.length]'hj1).2
    have he_lt : (ps[j]'hj).1 < C.edges.length := hG.1.2.1.symm ▸ ha_lt
    rw [List.getD_eq_getElem _ _ he_lt, List.getD_eq_getElem _ _ ha_lt,
      List.getD_eq_getElem _ _ hb_lt]
    have hedge_lt : C.edges[(ps[j]'hj).1]'he_lt < S.graph.m := hG.1.edge_lt ⟨(ps[j]'hj).1, he_lt⟩
    rw [lcEdgeCellFn_rendition hR hedge_lt]
    have hci : Rendition.cellOfEdge hR hedge_lt = Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1 :=
      (Rendition.cycleCellAt_eq_of_lt hR hG.1 ha_lt).symm
    have hne : (Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1).1 ≠ R.center := by
      intro hctr
      have hlt : R.center < R.cells.length := hctr ▸ (Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1).2
      have hfin : Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1 = ⟨R.center, hlt⟩ := Fin.ext hctr
      have hm := Rendition.cellOfEdge_mem hR hedge_lt
      simp only [hci, hfin] at hm
      exact hAv hlt _ (List.getElem_mem he_lt) hm
    simp only [chordT, hci, (Rendition.cycleCellAt hR hG.1 (ps[j]'hj).1).2, ↓reduceDIte, hne,
      Fin.eta, Fin.getElem_fin]
    rfl
  rw [hraw, lcFlagsFin_map_val]


/-! ## 2. Orienting cycles, and the flags of a peeled map -/

/-- Reversing a nodup cyclic list reverses the strict order of any two elements after rotating to a
third element `x0`. -/
lemma idxOf_rotate_reverse_gt {L : List ℕ} (hnd : L.Nodup) {x0 a b : ℕ}
    (hx0 : x0 ∈ L) (ha : a ∈ L) (hb : b ∈ L)
    (h1 : (L.rotate (L.idxOf x0)).idxOf a < (L.rotate (L.idxOf x0)).idxOf b)
    (h2 : (L.rotate (L.idxOf x0)).idxOf b < L.length)
    (h0a : a ≠ x0) :
    ¬ ((L.reverse.rotate (L.reverse.idxOf x0)).idxOf a <
        (L.reverse.rotate (L.reverse.idxOf x0)).idxOf b) := by
  have hLpos : 0 < L.length := List.length_pos_of_mem hx0
  let R := L.rotate (L.idxOf x0)
  have hR_len : R.length = L.length := List.length_rotate L _
  have hR_nd : R.Nodup := List.nodup_rotate.mpr hnd
  have hx0_R : R[0]'(by wr_omega) = x0 := by
    simp only [R, List.getElem_rotate, Nat.zero_add,
      Nat.mod_eq_of_lt (List.idxOf_lt_length_iff.mpr hx0)]
    exact List.getElem_idxOf _
  have hia : R.idxOf a < L.length := lt_trans h1 h2
  have hib : R.idxOf b < L.length := h2
  have hia_pos : 0 < R.idxOf a := by
    by_contra h0
    have heq0 : R.idxOf a = 0 := by wr_omega
    have hget : R[R.idxOf a]'(hR_len.symm ▸ hia) = a := List.getElem_idxOf (hR_len.symm ▸ hia)
    have hget0 : R[0]'(by wr_omega) = a := by simpa [heq0] using hget
    rw [hx0_R] at hget0
    exact h0a hget0.symm
  -- `L.reverse.rotate (L.reverse.idxOf x0)` equals `(R.reverse).rotate (L.length - 1)`.
  have hRrev_eq : L.reverse.rotate (L.reverse.idxOf x0) = R.reverse.rotate (L.length - 1) := by
    have hnd_rev : L.reverse.Nodup := List.nodup_reverse.mpr hnd
    have hrot_rev : ∃ r, L.reverse.rotate r = R.reverse.rotate (L.length - 1) := by
      refine ⟨(L.length - L.idxOf x0) % L.length + (L.length - 1), ?_⟩
      rw [← List.rotate_rotate]
      congr 1
      apply List.ext_getElem (by simp [R])
      intro i hi1 hi2
      have hilt : i < L.length := by simpa using hi1
      simp only [R, List.getElem_rotate, List.getElem_reverse, List.length_reverse,
        List.length_rotate]
      congr 1
      have hix := List.idxOf_lt_length_iff.mpr hx0
      have h1' : (i + (L.length - L.idxOf x0) % L.length) % L.length =
          (i + L.length - L.idxOf x0) % L.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; wr_omega
      rw [h1']
      have h2' : L.length - 1 - (i + L.length - L.idxOf x0) % L.length =
          (L.length - 1 - i + L.idxOf x0) % L.length := by
        by_cases hle : L.idxOf x0 ≤ i
        · have hmod1 : (i + L.length - L.idxOf x0) % L.length = i - L.idxOf x0 := by
            have : i + L.length - L.idxOf x0 = (i - L.idxOf x0) + L.length := by wr_omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
          have hmod2 : (L.length - 1 - i + L.idxOf x0) % L.length = L.length - 1 - i + L.idxOf x0 :=
            Nat.mod_eq_of_lt (by wr_omega)
          rw [hmod1, hmod2]; wr_omega
        · have hmod1 : (i + L.length - L.idxOf x0) % L.length = i + L.length - L.idxOf x0 :=
            Nat.mod_eq_of_lt (by wr_omega)
          have hmod2 : (L.length - 1 - i + L.idxOf x0) % L.length = L.idxOf x0 - 1 - i := by
            have : L.length - 1 - i + L.idxOf x0 = (L.idxOf x0 - 1 - i) + L.length := by wr_omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
          rw [hmod1, hmod2]; wr_omega
      exact h2'
    obtain ⟨r, hr⟩ := hrot_rev
    have hr0 : (R.reverse.rotate (L.length - 1))[0]'(by simp [R, hLpos]) = x0 := by
      simp only [List.getElem_rotate, List.getElem_reverse, List.length_reverse, hR_len,
        Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega : L.length - 1 < L.length),
        show L.length - 1 - (L.length - 1) = 0 by wr_omega, hx0_R]
    have hrx0 : (L.reverse.rotate r)[0]'(by simp [hLpos]) = x0 := by
      rw [← hr0]; exact List.getElem_of_eq hr (by simp [hLpos])
    simp only [List.getElem_rotate, List.length_reverse, Nat.zero_add] at hrx0
    have hidx : L.reverse.idxOf x0 = r % L.length := by
      have hlt_r : r % L.length < L.reverse.length := by simp; exact Nat.mod_lt _ hLpos
      have hlt_ix : L.reverse.idxOf x0 < L.reverse.length := List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hx0)
      exact (hnd_rev.getElem_inj_iff).mp ((List.getElem_idxOf hlt_ix).trans hrx0.symm)
    rw [hidx, ← List.length_reverse (as := L), List.rotate_mod, hr, List.length_reverse]
  rw [hRrev_eq]
  have hpos_val : ∀ x (hx : x ∈ R), 0 < R.idxOf x →
      (R.reverse.rotate (L.length - 1)).idxOf x = L.length - R.idxOf x := by
    intro x hx hpos
    have hix : R.idxOf x < L.length := hR_len ▸ List.idxOf_lt_length_iff.mpr hx
    have hklt : L.length - R.idxOf x < (R.reverse.rotate (L.length - 1)).length := by
      rw [List.length_rotate, List.length_reverse, hR_len]; wr_omega
    have hget : (R.reverse.rotate (L.length - 1))[L.length - R.idxOf x]'hklt = x := by
      simp only [List.getElem_rotate, List.getElem_reverse, List.length_reverse, hR_len]
      have hmod : (L.length - R.idxOf x + (L.length - 1)) % L.length = L.length - 1 - R.idxOf x := by
        have : L.length - R.idxOf x + (L.length - 1) = (L.length - 1 - R.idxOf x) + L.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      have hidx_eq : L.length - 1 - (L.length - R.idxOf x + (L.length - 1)) % L.length = R.idxOf x := by
        rw [hmod]; wr_omega
      simpa only [hidx_eq] using List.getElem_idxOf (hR_len.symm ▸ hix)
    have hnd' : (R.reverse.rotate (L.length - 1)).Nodup :=
      List.nodup_rotate.mpr (List.nodup_reverse.mpr hR_nd)
    have hix' : (R.reverse.rotate (L.length - 1)).idxOf x < (R.reverse.rotate (L.length - 1)).length :=
      List.idxOf_lt_length_iff.mpr (by rw [List.mem_rotate, List.mem_reverse]; exact hx)
    exact (hnd'.getElem_inj_iff).mp ((List.getElem_idxOf hix').trans hget.symm)
  have h1' : R.idxOf a < R.idxOf b := h1
  rw [hpos_val a (List.mem_rotate.mpr ha) hia_pos,
    hpos_val b (List.mem_rotate.mpr hb) (lt_trans hia_pos h1')]
  wr_omega

/-- Labels of `M.toMap.reverseCycle Γ` equal the labels of `Γ` rotated by 1 and reversed. -/
lemma reverseCycle_labs {M : NodeMap} (hM : M.IsValid) {Γ : List (Fin M.F)}
    (hΓ : M.toMap.IsCycle Γ) {Ω : List ℕ} (hΩ : Γ.map M.lab = Ω.map some) :
    (M.toMap.reverseCycle Γ).map M.lab = (Ω.rotate 1).reverse.map some := by
  have hlen : Γ.length = Ω.length := by have := congrArg List.length hΩ; simpa using this
  have hpos : 0 < Γ.length := hΓ.1
  apply List.ext_getElem (by simp [Map.reverseCycle, hlen])
  intro i h1 h2
  have hi : i < Γ.length := by simpa [Map.reverseCycle] using h1
  simp only [Map.reverseCycle, List.map_map, List.getElem_map, List.getElem_reverse,
    Function.comp_apply, List.getElem_rotate]
  have hlab_t2 : M.lab (M.t2 (M.t0 (Γ[Γ.length - 1 - i]'(by wr_omega)))) =
      M.lab (M.t0 (Γ[Γ.length - 1 - i]'(by wr_omega))) := (hM.2.1 _).2
  rw [hlab_t2]
  have hsv := hΓ.2.2.2 ⟨Γ.length - 1 - i, by wr_omega⟩
  simp only [Fin.getElem_fin] at hsv
  rw [hM.lab_eq_of_sameVertex hsv]
  have hget : (Γ.map M.lab)[(Γ.length - 1 - i + 1) % Γ.length]'(by simp; exact Nat.mod_lt _ hpos) =
      (Ω.map some)[(Γ.length - 1 - i + 1) % Γ.length]'(by simp [← hlen]; exact Nat.mod_lt _ hpos) := by
    simp [hΩ]
  simp only [List.getElem_map] at hget
  rw [hget]
  congr 2; rw [hlen, List.length_rotate]

lemma alignOrient_map_lab {M : NodeMap} (hM : M.IsValid) (or : Fin M.F → Bool)
    (Γ : List (Fin M.F)) :
    (Map.alignOrient or Γ).map M.lab = Γ.map M.lab := by
  unfold Map.alignOrient
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  dsimp only [Function.comp_apply]
  split_ifs
  · rfl
  · exact (hM.2.1 g).2

lemma reverseCycle_alignOrient_map_lab {M : NodeMap} (hM : M.IsValid) (or : Fin M.F → Bool)
    (Γ : List (Fin M.F)) :
    (M.toMap.reverseCycle (Map.alignOrient or Γ)).map M.lab =
      (M.toMap.reverseCycle Γ).map M.lab := by
  unfold Map.reverseCycle Map.alignOrient
  simp only [List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  dsimp only [Function.comp_apply]
  split_ifs
  · rfl
  · rw [← hM.1.t0_t2, hM.1.t2_t2, (hM.2.1 _).2]

lemma reverseCycle_sameFaceSide_iff {M : Map} (_hC : M.IsClosed) (Γ : List (Fin M.F))
    (a b : Fin M.F) :
    M.SameFaceSide (M.reverseCycle Γ) a b ↔ M.SameFaceSide Γ a b := by
  have hon : ∀ z, M.OnCycle (M.reverseCycle Γ) z ↔ M.OnCycle Γ z := by
    intro z
    constructor
    · rintro ⟨d, hd, hse⟩
      simp only [Map.reverseCycle, List.mem_map, List.mem_reverse] at hd
      obtain ⟨g, hg, rfl⟩ := hd
      exact ⟨g, hg, ((M.sameEdge_t0 g).trans (M.sameEdge_t2 (M.t0 g))).trans hse⟩
    · rintro ⟨g, hg, hse⟩
      refine ⟨M.t2 (M.t0 g), ?_, (((M.sameEdge_t0 g).trans (M.sameEdge_t2 (M.t0 g))).symm).trans hse⟩
      simp only [Map.reverseCycle, List.mem_map, List.mem_reverse]
      exact ⟨g, hg, rfl⟩
  have hstep : ∀ x y, M.faceStepOff (M.OnCycle (M.reverseCycle Γ)) x y ↔ M.faceStepOff (M.OnCycle Γ) x y := by
    intro x y
    simp only [Map.faceStepOff, hon]
  constructor
  · intro h; exact h.mono fun x y hxy => (hstep x y).mp hxy
  · intro h; exact h.mono fun x y hxy => (hstep x y).mpr hxy

lemma alignOrient_sameFaceSide_iff {M : Map} (or : Fin M.F → Bool) (Γ : List (Fin M.F))
    (a b : Fin M.F) :
    M.SameFaceSide (Map.alignOrient or Γ) a b ↔ M.SameFaceSide Γ a b := by
  have hon : ∀ z, M.OnCycle (Map.alignOrient or Γ) z ↔ M.OnCycle Γ z := by
    intro z
    constructor
    · rintro ⟨d, hd, hse⟩
      simp only [Map.alignOrient, List.mem_map] at hd
      obtain ⟨g, hg, rfl⟩ := hd
      split_ifs at hse
      · exact ⟨g, hg, hse⟩
      · exact ⟨g, hg, (M.sameEdge_t2 g).trans hse⟩
    · rintro ⟨g, hg, hse⟩
      refine ⟨if or g = true then g else M.t2 g, List.mem_map_of_mem hg, ?_⟩
      split_ifs
      · exact hse
      · exact (M.sameEdge_t2 g).symm.trans hse
  have hstep : ∀ x y, M.faceStepOff (M.OnCycle (Map.alignOrient or Γ)) x y ↔ M.faceStepOff (M.OnCycle Γ) x y := by
    intro x y; simp only [Map.faceStepOff, hon]
  constructor
  · intro h; exact h.mono fun x y hxy => (hstep x y).mp hxy
  · intro h; exact h.mono fun x y hxy => (hstep x y).mpr hxy

lemma alignCycleBySide_alignOrient {M : Map} (hM : M.IsClosed) (or : Fin M.F → Bool)
    (Γ : List (Fin M.F)) (f_side : Fin M.F) (hsep : ∀ g ∈ Γ, ¬ M.SameFaceSide Γ g (M.t2 g))
    (hcov : ∀ g ∈ Γ, M.SameFaceSide Γ g f_side ∨ M.SameFaceSide Γ (M.t2 g) f_side) :
    M.alignCycleToSide (Map.alignOrient or Γ) f_side = M.alignCycleToSide Γ f_side := by
  classical
  let C1 := Map.alignOrient or Γ
  let al1 : Fin M.F → Fin M.F := fun z => if M.SameFaceSide C1 f_side z then z else M.t2 z
  let al2 : Fin M.F → Fin M.F := fun z => if M.SameFaceSide Γ f_side z then z else M.t2 z
  have hal_eq : ∀ z, al1 z = al2 z := fun z => by
    dsimp only [al1, al2]
    have h1 := alignOrient_sameFaceSide_iff or Γ f_side z
    by_cases hz : M.SameFaceSide Γ f_side z
    · rw [ite_eq_left (h1.mpr hz), ite_eq_left hz]
    · rw [ite_eq_right (fun h => hz (h1.mp h)), ite_eq_right hz]
  change C1.map al1 = Γ.map al2
  dsimp only [C1, Map.alignOrient]
  rw [List.map_map]
  apply List.map_congr_left
  intro g hg
  dsimp only [Function.comp_apply]
  rw [hal_eq]
  by_cases ho : or g = true
  · rw [ite_eq_left ho]
  · rw [ite_eq_right ho]
    dsimp only [al2]
    rcases hcov g hg with h1g | h2g
    · have h2' : ¬ M.SameFaceSide Γ f_side (M.t2 g) := fun h =>
        hsep g hg (Relation.EqvGen.trans _ f_side _ h1g h)
      have h1g' : M.SameFaceSide Γ f_side g := h1g.symm
      rw [ite_eq_right h2', hM.t2_t2, ite_eq_left h1g']
    · have h1' : ¬ M.SameFaceSide Γ f_side g := fun h =>
        hsep g hg (Relation.EqvGen.trans _ f_side _ h.symm h2g.symm)
      have h2g' : M.SameFaceSide Γ f_side (M.t2 g) := h2g.symm
      rw [ite_eq_left h2g', ite_eq_right h1']

lemma alignCycleBySide_reverseAlignOrient {M : Map} (hM : M.IsClosed) (or : Fin M.F → Bool)
    (Γ : List (Fin M.F)) (f_side : Fin M.F)
    (hsep : ∀ g ∈ Γ, ¬ M.SameFaceSide Γ g (M.t2 g))
    (hcov : ∀ g ∈ Γ, M.SameFaceSide Γ g f_side ∨ M.SameFaceSide Γ (M.t2 g) f_side) :
    M.alignCycleToSide (M.reverseCycle (Map.alignOrient or Γ)) f_side =
      M.alignCycleToSide (M.reverseCycle Γ) f_side := by
  classical
  let C1 := M.reverseCycle (Map.alignOrient or Γ)
  let C2 := M.reverseCycle Γ
  let al1 : Fin M.F → Fin M.F := fun z => if M.SameFaceSide C1 f_side z then z else M.t2 z
  let al2 : Fin M.F → Fin M.F := fun z => if M.SameFaceSide C2 f_side z then z else M.t2 z
  have hsfs1 : ∀ z, M.SameFaceSide C1 f_side z ↔ M.SameFaceSide Γ f_side z := fun z =>
    (reverseCycle_sameFaceSide_iff hM (Map.alignOrient or Γ) f_side z).trans
      (alignOrient_sameFaceSide_iff or Γ f_side z)
  have hsfs2 : ∀ z, M.SameFaceSide C2 f_side z ↔ M.SameFaceSide Γ f_side z := fun z =>
    reverseCycle_sameFaceSide_iff hM Γ f_side z
  have hal_eq : ∀ z, al1 z = al2 z := fun z => by
    dsimp only [al1, al2]
    by_cases hz : M.SameFaceSide Γ f_side z
    · rw [ite_eq_left ((hsfs1 z).mpr hz), ite_eq_left ((hsfs2 z).mpr hz)]
    · rw [ite_eq_right (fun h => hz ((hsfs1 z).mp h)), ite_eq_right (fun h => hz ((hsfs2 z).mp h))]
  change C1.map al1 = C2.map al2
  dsimp only [C1, C2, Map.reverseCycle, Map.alignOrient]
  simp only [List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg'
  dsimp only [Function.comp_apply]
  rw [hal_eq]
  by_cases ho : or g = true
  · rw [ite_eq_left ho]
  · rw [ite_eq_right ho, ← hM.t0_t2, hM.t2_t2]
    dsimp only [al2]
    have hst0 : M.SameFaceSide Γ g (M.t0 g) :=
      Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    have hst0_t2 : M.SameFaceSide Γ (M.t2 g) (M.t2 (M.t0 g)) := by
      rw [← hM.t0_t2]
      exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    rcases hcov g hg' with h1 | h2
    · have ht0 : M.SameFaceSide Γ f_side (M.t0 g) :=
        Relation.EqvGen.trans _ g _ h1.symm hst0
      have ht2 : ¬ M.SameFaceSide Γ f_side (M.t2 (M.t0 g)) := fun h =>
        hsep g hg' (Relation.EqvGen.trans _ f_side _ h1
          (Relation.EqvGen.trans _ (M.t2 (M.t0 g)) _ h hst0_t2.symm))
      rw [ite_eq_left ((hsfs2 _).mpr ht0), ite_eq_right (fun h => ht2 ((hsfs2 _).mp h)), hM.t2_t2]
    · have ht2 : M.SameFaceSide Γ f_side (M.t2 (M.t0 g)) :=
        Relation.EqvGen.trans _ (M.t2 g) _ h2.symm hst0_t2
      have ht0 : ¬ M.SameFaceSide Γ f_side (M.t0 g) := fun h =>
        hsep g hg' (Relation.EqvGen.trans _ f_side _
          (Relation.EqvGen.trans _ (M.t0 g) _ hst0 h.symm) h2.symm)
      rw [ite_eq_right (fun h => ht0 ((hsfs2 _).mp h)), ite_eq_left ((hsfs2 _).mpr ht2)]

lemma peelMapDetIso_symm_val {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (f_side : Fin M.F) (side : List ℕ)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z)
    (y : Fin (M.splitSide hM hχ C hC f_side).F) :
    ((peelMapDetIso hM hχ hC f_side side hside).symm.e y).1 =
      (keptFlagsBySide M.toMap side).idxOf (M.toMap.splitOut hM.1 hχ C hC f_side y) := by
  let φ := peelMapDetIso hM hχ hC f_side side hside
  have hnd : (keptFlagsBySide M.toMap side).Nodup := (keptFlagsBySide_spec C f_side side hside).1
  have h1 : φ.e (φ.symm.e y) = y := φ.toMapIso.equiv.apply_symm_apply y
  have h2 : M.toMap.splitOut hM.1 hχ C hC f_side (φ.e (φ.symm.e y)) =
      (keptFlagsBySide M.toMap side)[(φ.symm.e y).1]'(φ.symm.e y).2 := by
    have hval : φ.e (φ.symm.e y) = M.toMap.splitIn hM.1 hχ C hC f_side
        ((keptFlagsBySide M.toMap side)[(φ.symm.e y).1]'(φ.symm.e y).2) (by
          have := (keptFlagsBySide_spec C f_side side hside).2 ((keptFlagsBySide M.toMap side)[(φ.symm.e y).1]'(φ.symm.e y).2)
          have hmem := this.mp (List.getElem_mem (φ.symm.e y).2)
          rcases hmem with h | h
          · exact Or.inl h.symm
          · by_cases hs : M.SameFaceSide C f_side ((keptFlagsBySide M.toMap side)[(φ.symm.e y).1]'(φ.symm.e y).2)
            · exact Or.inl hs.symm
            · right; by_contra hnot
              exact hs (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ (Or.inr ⟨(hM.1.t2_t2 _).symm,
                fun ⟨c, hc, hse⟩ => hnot ⟨c, hc, hse.trans (M.toMap.sameEdge_t2 _).symm⟩⟩)))) := rfl
    rw [hval, Map.splitOut_splitIn]
  rw [h1] at h2
  rw [h2, List.Nodup.idxOf_getElem hnd _ (φ.symm.e y).2]


end

end MinorDecomp.LetterKind
