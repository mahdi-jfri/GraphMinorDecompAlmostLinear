module

public import MinorDecomp.Wall.JumpElim
public import MinorDecomp.Wall.BlockSubtrans
public import MinorDecomp.Wall.NonFlatRawCross
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of `[GSW, Lemma 7.1]`: crossing pair from an isolated non-flat block

Takes the raw crossing pair `A₀, A₁ ⊆ CI_{15}` from `nonFlat_raw_cross` (`NonFlatRawCross.lean`)
and reroutes it around all 30 outside cycle arcs (`C 1 .. C 15`, left and right of
`[L - 3 .. R + 2]`) using 30 pairwise vertex-disjoint clean detours
(`OrthTransData.non_flat_isolated_block_cross`).
-/

namespace MinorDecomp

namespace Wall

/-! ## Step 3: Public main theorem of Case 2 (`non_flat_isolated_block_cross`) -/

open scoped Classical in
public lemma nonFlat_openArc_props {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ} {𝒴 : Finset (Fin w)}
    (hZ_CI0 : ∀ z ∈ Z, z ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (hpO_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z)
    {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (hclean : ∀ d : ℕ, d < w' + 40 → ∀ hlt : sk + d < w, (⟨sk + d, hlt⟩ : Fin w) ∉ 𝒴)
    {Q : Transaction}
    (hQ_len : Q.paths.length = w')
    (hQ_props : ∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨sk + 20 + t.1, by omega⟩).verts ∧
      Q.paths[t].first = D.xs ⟨sk + 20 + t.1, by omega⟩ ∧
      Q.paths[t].last = D.ys ⟨sk + 20 + t.1, by omega⟩)
    (hQ_planar : IsPlanarWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)) :
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    let colL0 : Fin w := ⟨sk + 17, by omega⟩
    let colR0 : Fin w := ⟨sk + 20 + w' + 1, by omega⟩
    let SZ := deleteVertsSociety S Z
    let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let radCol : Fin 5 → Fin w := fun i => match i.1 with
      | 0 => colL0 | 1 => ⟨sk + 18, by omega⟩ | 2 => ⟨sk + 19, by omega⟩
      | 3 => ⟨sk + 20 + w', by omega⟩ | _ => colR0
    let keep : Fin S.graph.m → Bool := fun j =>
      decide (
        (∃ idx : Fin SZ.graph.m, idx.1 ∈ (stripSubgraph SZ Q XQ YQ).edges ∧ S.graph.edge j = SZ.graph.edge idx) ∨
        (∃ m : Fin 16, j.1 ∈ (C ⟨m.1 + 1, by omega⟩).edges) ∨
        (∃ i : Fin 5, j.1 ∈ (truncX1 hs17 D (radCol i)).edges ∨ j.1 ∈ (truncY1 hs17 D (radCol i)).edges))
    let ringOf (m : Fin 15) : Fin s := ⟨m.1 + 1, by omega⟩
    let colL (m : Fin 15) : Fin w := ⟨sk + 16 - m.1, by omega⟩
    let colR (m : Fin 15) : Fin w := ⟨sk + 20 + w' + 2 + m.1, by omega⟩
    let OpenArcL (m : Fin 15) : Set ℕ :=
      let r := ringOf m
      let ov := (D.ringCyc r).verts.rotate (D.rot r)
      {v | ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
        (t < D.cLo r ⟨colL0.1, by omega⟩ ∨ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < t)}
    let OpenArcR (m : Fin 15) : Set ℕ :=
      let r := ringOf m
      let ov := (D.ringCyc r).verts.rotate (D.rot r)
      {v | ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
        D.cHi r ⟨colR0.1, by omega⟩ < t ∧ t < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩}
    let uL (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨colL0.1, by omega⟩]'(by
        rw [List.length_rotate]; have := D.hc_bounds r ⟨colL0.1, by omega⟩; omega)
    let vL (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩]'(by
        rw [List.length_rotate]; exact (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).2)
    let uR (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨colR0.1, by omega⟩]'(by
        rw [List.length_rotate]; exact (D.hc_bounds r ⟨colR0.1, by omega⟩).2)
    let vR (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩]'(by
        rw [List.length_rotate]; have := D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩; omega)
    (∀ (col : Fin w), col ∉ 𝒴 → (col.1 < sk + 20 ∨ sk + 20 + w' - 1 < col.1) →
      ∀ v ∈ (D.pO col).verts, v ∉ (stripSubgraph SZ Q XQ YQ).verts) ∧
    (∀ (m : Fin 15) (v : ℕ), v ∈ OpenArcL m → v ∉ (stripSubgraph SZ Q XQ YQ).verts) ∧
    (∀ (m : Fin 15) (v : ℕ), v ∈ OpenArcR m → v ∉ (stripSubgraph SZ Q XQ YQ).verts) ∧
    (∀ (m : Fin 15) (e : Fin S.graph.m), keep e = true →
      ∀ x y, Joins (S.graph.edge e) x y → x ∈ OpenArcL m → y ∉ OpenArcL m → y = uL m ∨ y = vL m) ∧
    (∀ (m : Fin 15) (e : Fin S.graph.m), keep e = true →
      ∀ x y, Joins (S.graph.edge e) x y → x ∈ OpenArcR m → y ∉ OpenArcR m → y = uR m ∨ y = vR m) := by
  classical
  intro r15 CI15 colL0 colR0 SZ XQ YQ radCol keep ringOf colL colR OpenArcL OpenArcR uL vL uR vR
  let r0 : Fin s := ⟨0, hs⟩
  let r1 : Fin s := ⟨1, by omega⟩
  let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
  let L : Fin w := ⟨sk + 20, by omega⟩
  let Rf : Fin w := ⟨sk + 20 + w' - 1, by omega⟩
  have hSZ_valid : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hL2 : ∀ r : Fin s, 2 ≤ (D.ringCyc r).verts.length := fun r => by
    have h0 := D.hc_bounds r ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  have hradCol_bounds : ∀ i : Fin 5, colL0.1 ≤ (radCol i).1 ∧ (radCol i).1 ≤ colR0.1 := by
    intro i; fin_cases i <;> simp [radCol, colL0, colR0] <;> omega
  -- Helper: any vertex in `C r` (`1 ≤ r`) is NOT in `Z` (since `Z ⊆ CI0` and `CI0 ∩ C r = ∅`).
  have hCr_noZ : ∀ (r : Fin s), 0 < r.1 → ∀ v ∈ (C r).verts, v ∉ Z := fun r hr v hv hvZ =>
    Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r0 < r from Fin.mk_lt_mk.mpr hr)).1
      (hZ_CI0 v hvZ) (Or.inr hv)
  -- Helper: boundary paths of `Q` are `pO L` and `pO Rf`.
  have hbdQ_eq : ∀ v, v ∈ boundaryPathsVerts Q ↔ v ∈ (D.pO L).verts ∨ v ∈ (D.pO Rf).verts := by
    intro v; unfold boundaryPathsVerts
    have hQne : Q.paths ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hhd : Q.paths.head? = some (Q.paths[0]'(by omega)) := by
      rw [List.head?_eq_some_head hQne, List.head_eq_getElem_zero]
    have htl : Q.paths.getLast? = some (Q.paths[Q.paths.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hQne, List.getLast_eq_getElem]
    rw [hhd, htl]; simp only [Option.mem_def, Option.some.injEq, Set.mem_ofPred_eq, exists_eq_left']
    have h0v : (Q.paths[0]'(by omega)).verts = (D.pO L).verts := by
      have h := (hQ_props ⟨0, by omega⟩).1; rw [Fin.getElem_fin] at h
      have hL_eq : (⟨sk + 20 + 0, by omega⟩ : Fin w) = L := Fin.ext (by simp [L])
      rw [hL_eq] at h; exact h
    have hlv : (Q.paths[Q.paths.length - 1]'(by omega)).verts = (D.pO Rf).verts := by
      have h := (hQ_props ⟨Q.paths.length - 1, by omega⟩).1; rw [Fin.getElem_fin] at h
      have hR_eq : (⟨sk + 20 + (Q.paths.length - 1), by omega⟩ : Fin w) = Rf := Fin.ext (by dsimp only [Rf]; omega)
      rw [hR_eq] at h; exact h
    rw [h0v, hlv]
  -- Helper: any clean column `col ∉ [L..Rf]` has `D.pO col` completely disjoint from `(stripSubgraph SZ Q XQ YQ).verts`!
  have hpO_out_strip : ∀ (col : Fin w), col ∉ 𝒴 → (col.1 < L.1 ∨ Rf.1 < col.1) →
      ∀ v ∈ (D.pO col).verts, v ∉ (stripSubgraph SZ Q XQ YQ).verts := by
    intro col hcol_c hout v hvP hvSt
    have hxs_out : D.xs col ∉ (stripSubgraph SZ Q XQ YQ).verts := fun h => by
      have hXY := stripSubgraph_sites_subset hQ_planar h (isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col))
      have hout' := D.xs_not_subBank_outside hS hP (by dsimp only [L, Rf]; omega) hout
      rcases hXY with hX | hY
      · exact hout'.1 hX
      · exact hout'.2.1 hY
    obtain ⟨P', hP'p, hP'v, hP'f, _, _⟩ := liftPath_deleteVerts (S := S) (Z := Z) (D.hpO_path col).1 (hpO_noZ col hcol_c)
    have hwalk : ∀ (a b : ℕ), a ∈ P'.verts → b ∈ P'.verts →
        ∃ wk : SZ.graph.adj.Walk a b, ∀ z ∈ wk.support, z ∈ P'.verts := by
      have hsub : ∀ (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < P'.verts.length),
          ∃ wk : SZ.graph.adj.Walk (P'.verts[lo]'(by omega)) (P'.verts[hi]'hhi), ∀ z ∈ wk.support, z ∈ P'.verts := by
        intro lo hi hlo hhi
        induction hi with
        | zero =>
          have hlo0 : lo = 0 := by omega
          subst hlo0
          exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ List.getElem_mem _⟩
        | succ hi ih =>
          by_cases he : lo = hi + 1
          · subst he; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ List.getElem_mem _⟩
          · obtain ⟨wk, hwk⟩ := ih (by omega) (by omega)
            have hke : hi < P'.edges.length := by have := hP'p.2.2.1; omega
            obtain ⟨hlt, _, hjo⟩ := hP'p.2.2.2.2 ⟨hi, hke⟩
            rw [List.getD_eq_getElem P'.verts 0 (n := hi) (by omega), List.getD_eq_getElem P'.verts 0 (n := hi + 1) hhi] at hjo
            have hne : P'.verts[hi]'(by omega) ≠ P'.verts[hi + 1]'hhi := fun h => by
              have := (hP'p.2.1.getElem_inj_iff).mp h; omega
            have hadj : SZ.graph.adj.Adj (P'.verts[hi]'(by omega)) (P'.verts[hi + 1]'hhi) :=
              ⟨hne, SZ.graph.edge ⟨P'.edges[hi]'hke, hlt⟩, List.getElem_mem hlt, hjo⟩
            refine ⟨wk.append (.cons hadj .nil), fun z hz => ?_⟩
            rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with h1 | h2
            · exact hwk z h1
            · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
              subst h2; exact List.getElem_mem _
      intro a b ha hb
      rcases List.mem_iff_getElem.mp ha with ⟨i1, hi1, rfl⟩
      rcases List.mem_iff_getElem.mp hb with ⟨i2, hi2, rfl⟩
      by_cases hle : i1 ≤ i2
      · exact hsub i1 i2 hle hi2
      · obtain ⟨wk, hwk⟩ := hsub i2 i1 (by omega) hi1
        exact ⟨wk.reverse, fun z hz => hwk z (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz; exact hz)⟩
    obtain ⟨wk, hwk⟩ := hwalk v (D.xs col) (hP'v ▸ hvP) (hP'v ▸ (D.hpO_first col ▸ path_first_mem_nf (D.hpO_path col).1.1))
    have hav : ∀ z ∈ wk.support, z ∉ boundaryPathsVerts Q := fun z hz hbd => by
      have hzP : z ∈ (D.pO col).verts := hP'v ▸ hwk z hz
      rcases (hbdQ_eq z).mp hbd with hL | hRf
      · exact Set.disjoint_left.mp (D.hpO_disj col L (fun h => by have := congrArg Fin.val h; dsimp only [L, Rf] at *; omega)) hzP hL
      · exact Set.disjoint_left.mp (D.hpO_disj col Rf (fun h => by have := congrArg Fin.val h; dsimp only [L, Rf] at *; omega)) hzP hRf
    exact hxs_out (isIsolatedTransaction_walk_stays_in hIso wk hvSt hav)
  -- Helper: any walk in `S.graph` avoiding `Z` lifts to a walk in `SZ.graph`!
  have hS_adj_SZ : ∀ x y, S.graph.adj.Adj x y → x ∉ Z → y ∉ Z → SZ.graph.adj.Adj x y := by
    intro x y ⟨hne, e, he, hjo⟩ hx hy
    refine ⟨hne, e, ?_, hjo⟩
    simp only [SZ, deleteVertsSociety, deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨he, ?_⟩
    rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hx, h2 ▸ hy⟩
    · exact ⟨h1 ▸ hy, h2 ▸ hx⟩
  -- Helper: `OpenArcL m` and `OpenArcR m` are completely disjoint from `(stripSubgraph SZ Q XQ YQ).verts`!
  have hOpenL_out_strip : ∀ (m : Fin 15) (v : ℕ), v ∈ OpenArcL m → v ∉ (stripSubgraph SZ Q XQ YQ).verts := by
    intro m v hv hvSt
    let r := ringOf m
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    rcases hv with ⟨t, ht, rfl, hside⟩
    have hlen_ov : ov.length = (D.ringCyc r).verts.length := by simp [ov]
    have hcol0 : colL 0 ∉ 𝒴 := hclean 16 (by omega) (by omega)
    have hcol0_out : (colL 0).1 < L.1 ∨ Rf.1 < (colL 0).1 := Or.inl (by dsimp only [colL, L]; omega)
    have hwalk_arc : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b < ov.length),
        (∀ j (hj : j < ov.length), a ≤ j → j ≤ b → ov[j]'hj ∉ boundaryPathsVerts Q) →
        ∀ j (hj : j < ov.length), a ≤ j → j ≤ b →
        ∃ wk : SZ.graph.adj.Walk (ov[a]'(by omega)) (ov[j]'hj), ∀ z ∈ wk.support, z ∉ boundaryPathsVerts Q := by
      intro a b ha hb hno j hj h1 h2
      induction j with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hno 0 hj le_rfl h2⟩
      | succ j ih =>
        by_cases he : a = j + 1
        · subst he; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hno (j + 1) hj le_rfl h2⟩
        · obtain ⟨wk, hwk⟩ := ih (by omega) (by omega) (by omega)
          have hstep_S := cycle_adj_rot_nf (D.hringCyc_isCycle r) (hL2 r) (D.rot r) j
          have hstep_S' : S.graph.adj.Adj (ov[j]'(by omega)) (ov[j + 1]'hj) := by
            simpa only [ov, Nat.mod_eq_of_lt (by omega : j < (D.ringCyc r).verts.length),
              Nat.mod_eq_of_lt (by omega : j + 1 < (D.ringCyc r).verts.length)] using hstep_S
          have hstep_SZ : SZ.graph.adj.Adj (ov[j]'(by omega)) (ov[j + 1]'hj) :=
            hS_adj_SZ _ _ hstep_S'
              (hCr_noZ r (by dsimp only [r, ringOf]; omega) _ ((D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _))))
              (hCr_noZ r (by dsimp only [r, ringOf]; omega) _ ((D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _))))
          refine ⟨wk.append (.cons hstep_SZ .nil), fun z hz => ?_⟩
          rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with hz1 | hz2
          · exact hwk z hz1
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at hz2
            subst hz2; exact hno (j + 1) hj (by omega) h2
    have hov_no_bd : ∀ j (hj : j < ov.length),
        (j < D.cLo r ⟨colL0.1, by omega⟩ ∨ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < j) →
        ov[j]'hj ∉ boundaryPathsVerts Q := by
      intro j hj hjs hbd
      have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
      have hjC : ov[j]'hj ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem hj))
      rcases (hbdQ_eq _).mp hbd with hLP | hRP
      · rcases List.mem_iff_getElem.mp hLP with ⟨k, hk, heq⟩
        rcases (D.hxy_mem_C L r k hk).mp (heq ▸ hjC) with hX | hY
        · obtain ⟨t', ht1, ht2, _, heqt⟩ := (D.hc_mem_X r L _).mp ⟨k, hX.1, hX.2, hk, heq⟩
          have hj_eq : t' = j := (hnd.getElem_inj_iff).mp heqt
          have hs1 := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨L.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [colL0, L]; omega))
          have hs2 := D.hc_strict r (show (⟨L.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [colL0, L]; omega))
          have hb1 := D.hc_bounds r ⟨colL0.1, by omega⟩; have hb2 := D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩
          omega
        · obtain ⟨t', ht1, ht2, _, heqt⟩ := (D.hc_mem_Y r L _).mp ⟨k, hY.1, hY.2, hk, heq⟩
          have hj_eq : t' = j := (hnd.getElem_inj_iff).mp heqt
          have hs1 := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - L.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [colL0, L]; omega))
          have hs2 := D.hc_strict r (show (⟨2 * w - 1 - L.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [colL0, L]; omega))
          have hb1 := D.hc_bounds r ⟨colL0.1, by omega⟩; have hb2 := D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩
          omega
      · rcases List.mem_iff_getElem.mp hRP with ⟨k, hk, heq⟩
        rcases (D.hxy_mem_C Rf r k hk).mp (heq ▸ hjC) with hX | hY
        · obtain ⟨t', ht1, ht2, _, heqt⟩ := (D.hc_mem_X r Rf _).mp ⟨k, hX.1, hX.2, hk, heq⟩
          have hj_eq : t' = j := (hnd.getElem_inj_iff).mp heqt
          have hs1 := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨Rf.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [colL0, Rf]; omega))
          have hs2 := D.hc_strict r (show (⟨Rf.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [colL0, Rf]; omega))
          have hb1 := D.hc_bounds r ⟨colL0.1, by omega⟩; have hb2 := D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩
          omega
        · obtain ⟨t', ht1, ht2, _, heqt⟩ := (D.hc_mem_Y r Rf _).mp ⟨k, hY.1, hY.2, hk, heq⟩
          have hj_eq : t' = j := (hnd.getElem_inj_iff).mp heqt
          have hs1 := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - Rf.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [colL0, Rf]; omega))
          have hs2 := D.hc_strict r (show (⟨2 * w - 1 - Rf.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [colL0, Rf]; omega))
          have hb1 := D.hc_bounds r ⟨colL0.1, by omega⟩; have hb2 := D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩
          omega
    rcases hside with ht_lo | ht_hi
    · -- Walk along `ov[0 .. cLo r colL0 - 1]` to `ov[cLo r (colL 0)] ∈ pO (colL 0)`!
      have ht_lo' : t < D.cLo r ⟨colL0.1, by omega⟩ := ht_lo
      have hc0_lt : D.cLo r ⟨(colL 0).1, by omega⟩ < D.cLo r ⟨colL0.1, by omega⟩ := by
        have := D.hc_strict r (show (⟨(colL 0).1, by omega⟩ : Fin (2 * w)) < ⟨colL0.1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by dsimp only [colL, colL0]; omega))
        have := (D.hc_bounds r ⟨(colL 0).1, by omega⟩).1; omega
      have hhit_c0 : ov[D.cLo r ⟨(colL 0).1, by omega⟩]'(by rw [hlen_ov]; have := D.hc_bounds r ⟨(colL 0).1, by omega⟩; omega) ∈
          (D.pO (colL 0)).verts := by
        obtain ⟨k, _, _, hk, heq⟩ := (D.hc_mem_X r (colL 0) _).mpr ⟨D.cLo r ⟨(colL 0).1, by omega⟩, le_rfl,
          (D.hc_bounds r ⟨(colL 0).1, by omega⟩).1, by rw [hlen_ov]; have := D.hc_bounds r ⟨(colL 0).1, by omega⟩; omega, rfl⟩
        exact heq ▸ List.getElem_mem hk
      obtain ⟨wk1, hwk1⟩ := hwalk_arc 0 (D.cLo r ⟨colL0.1, by omega⟩ - 1) (Nat.zero_le _)
        (by rw [hlen_ov]; have := D.hc_bounds r ⟨colL0.1, by omega⟩; omega)
        (fun j hj _ h2 => hov_no_bd j hj (Or.inl (by omega))) t ht (Nat.zero_le _) (by omega)
      obtain ⟨wk2, hwk2⟩ := hwalk_arc 0 (D.cLo r ⟨colL0.1, by omega⟩ - 1) (Nat.zero_le _)
        (by rw [hlen_ov]; have := D.hc_bounds r ⟨colL0.1, by omega⟩; omega)
        (fun j hj _ h2 => hov_no_bd j hj (Or.inl (by omega))) (D.cLo r ⟨(colL 0).1, by omega⟩)
        (by rw [hlen_ov]; have := D.hc_bounds r ⟨(colL 0).1, by omega⟩; omega) (Nat.zero_le _) (by omega)
      have hreach := isIsolatedTransaction_walk_stays_in hIso (wk1.reverse.append wk2) hvSt fun z hz => by
        rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwk1 z h1
        · exact hwk2 z (List.mem_of_mem_tail h2)
      exact hpO_out_strip (colL 0) hcol0 hcol0_out _ hhit_c0 hreach
    · -- Walk along `ov[cHi r (2w-1-colL0) + 1 .. len - 1]` to `ov[cLo r (2w-1-(colL 0))] ∈ pO (colL 0)`!
      have ht_hi' : D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < t := ht_hi
      have ht' : t < ov.length := ht
      have hc0_gt : D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < D.cLo r ⟨2 * w - 1 - (colL 0).1, by omega⟩ :=
        D.hc_strict r (show (⟨2 * w - 1 - colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colL 0).1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by dsimp only [colL, colL0]; omega))
      have hc0_lt : D.cLo r ⟨2 * w - 1 - (colL 0).1, by omega⟩ < ov.length := by
        rw [hlen_ov]; have := D.hc_bounds r ⟨2 * w - 1 - (colL 0).1, by omega⟩; omega
      have hhit_c0 : ov[D.cLo r ⟨2 * w - 1 - (colL 0).1, by omega⟩]'hc0_lt ∈ (D.pO (colL 0)).verts := by
        obtain ⟨k, _, _, hk, heq⟩ := (D.hc_mem_Y r (colL 0) _).mpr ⟨D.cLo r ⟨2 * w - 1 - (colL 0).1, by omega⟩, le_rfl,
          (D.hc_bounds r ⟨2 * w - 1 - (colL 0).1, by omega⟩).1, hc0_lt, rfl⟩
        exact heq ▸ List.getElem_mem hk
      obtain ⟨wk1, hwk1⟩ := hwalk_arc (D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ + 1) (ov.length - 1) (by omega) (by omega)
        (fun j hj h1 _ => hov_no_bd j hj (Or.inr (by omega))) t ht' (by omega) (by omega)
      obtain ⟨wk2, hwk2⟩ := hwalk_arc (D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ + 1) (ov.length - 1) (by omega) (by omega)
        (fun j hj h1 _ => hov_no_bd j hj (Or.inr (by omega))) (D.cLo r ⟨2 * w - 1 - (colL 0).1, by omega⟩) hc0_lt (by omega) (by omega)
      have hreach := isIsolatedTransaction_walk_stays_in hIso (wk1.reverse.append wk2) hvSt fun z hz => by
        rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwk1 z h1
        · exact hwk2 z (List.mem_of_mem_tail h2)
      exact hpO_out_strip (colL 0) hcol0 hcol0_out _ hhit_c0 hreach
  have hOpenR_out_strip : ∀ (m : Fin 15) (v : ℕ), v ∈ OpenArcR m → v ∉ (stripSubgraph SZ Q XQ YQ).verts := by
    intro m v hv hvSt
    let r := ringOf m
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    rcases hv with ⟨t, ht, rfl, ht1, ht2⟩
    have ht1' : D.cHi r ⟨colR0.1, by omega⟩ < t := ht1
    have ht2' : t < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ := ht2
    have hlen_ov : ov.length = (D.ringCyc r).verts.length := by simp [ov]
    have hcol0 : colR 0 ∉ 𝒴 := by
      have hcol0_eq : colR 0 = ⟨sk + (20 + w' + 2), by omega⟩ := Fin.ext (by dsimp only [colR]; omega)
      rw [hcol0_eq]; exact hclean (20 + w' + 2) (by omega) (by omega)
    have hcol0_out : (colR 0).1 < L.1 ∨ Rf.1 < (colR 0).1 := Or.inr (by dsimp only [colR, Rf]; omega)
    have hc0_gt : D.cHi r ⟨colR0.1, by omega⟩ < D.cLo r ⟨(colR 0).1, by omega⟩ :=
      D.hc_strict r (show (⟨colR0.1, by omega⟩ : Fin (2 * w)) < ⟨(colR 0).1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by dsimp only [colR0, colR]; omega))
    have hc0_lt : D.cLo r ⟨(colR 0).1, by omega⟩ < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ := by
      have := D.hc_strict r (show (⟨(colR 0).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colR0.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by dsimp only [colR0, colR]; omega))
      have := (D.hc_bounds r ⟨(colR 0).1, by omega⟩).1; omega
    have hov_no_bd : ∀ j (hj : j < ov.length),
        D.cHi r ⟨colR0.1, by omega⟩ < j → j < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ →
        ov[j]'hj ∉ boundaryPathsVerts Q := by
      intro j hj hj1 hj2 hbd
      have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
      have hjC : ov[j]'hj ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem hj))
      rcases (hbdQ_eq _).mp hbd with hLP | hRP
      · rcases List.mem_iff_getElem.mp hLP with ⟨k, hk, heq⟩
        rcases (D.hxy_mem_C L r k hk).mp (heq ▸ hjC) with hX | hY
        · obtain ⟨t', _, ht2', _, heqt⟩ := (D.hc_mem_X r L _).mp ⟨k, hX.1, hX.2, hk, heq⟩
          have hj_eq : t' = j := (hnd.getElem_inj_iff).mp heqt
          have hs1 := D.hc_strict r (show (⟨L.1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [L, colR0]; omega))
          have hb := (D.hc_bounds r ⟨colR0.1, by omega⟩).1; omega
        · obtain ⟨t', ht1', _, _, heqt⟩ := (D.hc_mem_Y r L _).mp ⟨k, hY.1, hY.2, hk, heq⟩
          have hj_eq : t' = j := (hnd.getElem_inj_iff).mp heqt
          have hs1 := D.hc_strict r (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - L.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [L, colR0]; omega))
          have hb := (D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩).1; omega
      · rcases List.mem_iff_getElem.mp hRP with ⟨k, hk, heq⟩
        rcases (D.hxy_mem_C Rf r k hk).mp (heq ▸ hjC) with hX | hY
        · obtain ⟨t', _, ht2', _, heqt⟩ := (D.hc_mem_X r Rf _).mp ⟨k, hX.1, hX.2, hk, heq⟩
          have hj_eq : t' = j := (hnd.getElem_inj_iff).mp heqt
          have hs1 := D.hc_strict r (show (⟨Rf.1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [Rf, colR0]; omega))
          have hb := (D.hc_bounds r ⟨colR0.1, by omega⟩).1; omega
        · obtain ⟨t', ht1', _, _, heqt⟩ := (D.hc_mem_Y r Rf _).mp ⟨k, hY.1, hY.2, hk, heq⟩
          have hj_eq : t' = j := (hnd.getElem_inj_iff).mp heqt
          have hs1 := D.hc_strict r (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - Rf.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by dsimp only [Rf, colR0]; omega))
          have hb := (D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩).1; omega
    have hwalk_arc : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b < ov.length),
        (∀ j (hj : j < ov.length), a ≤ j → j ≤ b → ov[j]'hj ∉ boundaryPathsVerts Q) →
        ∀ j (hj : j < ov.length), a ≤ j → j ≤ b →
        ∃ wk : SZ.graph.adj.Walk (ov[a]'(by omega)) (ov[j]'hj), ∀ z ∈ wk.support, z ∉ boundaryPathsVerts Q := by
      intro a b ha hb hno j hj h1 h2
      induction j with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hno 0 hj le_rfl h2⟩
      | succ j ih =>
        by_cases he : a = j + 1
        · subst he; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hno (j + 1) hj le_rfl h2⟩
        · obtain ⟨wk, hwk⟩ := ih (by omega) (by omega) (by omega)
          have hstep_S := cycle_adj_rot_nf (D.hringCyc_isCycle r) (hL2 r) (D.rot r) j
          have hstep_S' : S.graph.adj.Adj (ov[j]'(by omega)) (ov[j + 1]'hj) := by
            simpa only [ov, Nat.mod_eq_of_lt (by omega : j < (D.ringCyc r).verts.length),
              Nat.mod_eq_of_lt (by omega : j + 1 < (D.ringCyc r).verts.length)] using hstep_S
          have hstep_SZ : SZ.graph.adj.Adj (ov[j]'(by omega)) (ov[j + 1]'hj) :=
            hS_adj_SZ _ _ hstep_S'
              (hCr_noZ r (by dsimp only [r, ringOf]; omega) _ ((D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _))))
              (hCr_noZ r (by dsimp only [r, ringOf]; omega) _ ((D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _))))
          refine ⟨wk.append (.cons hstep_SZ .nil), fun z hz => ?_⟩
          rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with hz1 | hz2
          · exact hwk z hz1
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at hz2
            subst hz2; exact hno (j + 1) hj (by omega) h2
    have hhi_ov : D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ - 1 < ov.length := by
      rw [hlen_ov]; have := D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩; omega
    obtain ⟨wk1, hwk1⟩ := hwalk_arc (D.cHi r ⟨colR0.1, by omega⟩ + 1) (D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ - 1)
      (by omega) hhi_ov (fun j hj h1 h2 => hov_no_bd j hj (by omega) (by omega)) t ht (by omega) (by omega)
    obtain ⟨wk2, hwk2⟩ := hwalk_arc (D.cHi r ⟨colR0.1, by omega⟩ + 1) (D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ - 1)
      (by omega) hhi_ov (fun j hj h1 h2 => hov_no_bd j hj (by omega) (by omega))
      (D.cLo r ⟨(colR 0).1, by omega⟩) (by omega) (by omega) (by omega)
    have hhit_c0 : ov[D.cLo r ⟨(colR 0).1, by omega⟩]'(by rw [hlen_ov]; have := D.hc_bounds r ⟨(colR 0).1, by omega⟩; omega) ∈ (D.pO (colR 0)).verts := by
      obtain ⟨k, _, _, hk, heq⟩ := (D.hc_mem_X r (colR 0) _).mpr
        ⟨D.cLo r ⟨(colR 0).1, by omega⟩, le_rfl, (D.hc_bounds r ⟨(colR 0).1, by omega⟩).1,
         by rw [hlen_ov]; have := D.hc_bounds r ⟨(colR 0).1, by omega⟩; omega, rfl⟩
      exact heq ▸ List.getElem_mem hk
    have hreach := isIsolatedTransaction_walk_stays_in hIso (wk1.reverse.append wk2) hvSt fun z hz => by
      rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with h1 | h2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwk1 z h1
      · exact hwk2 z (List.mem_of_mem_tail h2)
    exact hpO_out_strip (colR 0) hcol0 hcol0_out _ hhit_c0 hreach
  -- Boundary isolation for ANY `keep`-edge touching `OpenArcL m` or `OpenArcR m`!
  have hkeep_edge_OpenL : ∀ (m : Fin 15) (e : Fin S.graph.m), keep e = true →
      ∀ x y, Joins (S.graph.edge e) x y → x ∈ OpenArcL m → y ∉ OpenArcL m → y = uL m ∨ y = vL m := by
    intro m e hke x y hjo hxL hy_not
    let r := ringOf m
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
    rcases hxL with ⟨t, ht, rfl, hts⟩
    have hts' : t < D.cLo r ⟨colL0.1, by omega⟩ ∨ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < t := hts
    have hxC : ov[t]'ht ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
    simp only [keep, decide_eq_true_eq] at hke
    rcases hke with ⟨idx, hidx, heq⟩ | ⟨m', hm'⟩ | ⟨i, hi⟩
    · exfalso
      obtain ⟨_, h1, h2⟩ := (stripSubgraph_isSubgraphOf hSZ_valid hQ_planar).2 idx.1 hidx
      rw [heq] at hjo
      have hxSt : ov[t]'ht ∈ (stripSubgraph SZ Q XQ YQ).verts := by
        rcases hjo with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha ▸ h1
        · exact hb ▸ h2
      exact hOpenL_out_strip m _ ⟨t, ht, rfl, hts⟩ hxSt
    · have hm'_eq : m'.1 = m.1 := by
        by_contra hne
        have hlt_e : e.1 ∈ (C ⟨m'.1 + 1, by omega⟩).edges := hm'
        rcases List.mem_iff_getElem.mp hlt_e with ⟨k, hk, hgk⟩
        obtain ⟨hlt', hjo'⟩ := (hN.grounded ⟨m'.1 + 1, by omega⟩).1.2.2.2.2.2 ⟨k, hk⟩
        have heq_e : S.graph.edge e = S.graph.edge ⟨(C ⟨m'.1 + 1, by omega⟩).edges[k]'hk, hlt'⟩ := by
          congr 1; exact Fin.ext hgk.symm
        rw [heq_e] at hjo
        have hlen := (hN.grounded ⟨m'.1 + 1, by omega⟩).1.2.1
        have hpos := (hN.grounded ⟨m'.1 + 1, by omega⟩).1.1
        have hv1 : (C ⟨m'.1 + 1, by omega⟩).verts.getD k 0 ∈ (C ⟨m'.1 + 1, by omega⟩).verts := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hv2 : (C ⟨m'.1 + 1, by omega⟩).verts.getD ((k + 1) % (C ⟨m'.1 + 1, by omega⟩).verts.length) 0 ∈ (C ⟨m'.1 + 1, by omega⟩).verts := by
          rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]; exact List.getElem_mem _
        have hxC' : ov[t]'ht ∈ (C ⟨m'.1 + 1, by omega⟩).verts := by
          rcases hjo with ⟨ha, _⟩ | ⟨_, hb⟩ <;> rcases hjo' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · exact (ha.symm.trans ha') ▸ hv1
          · exact (ha.symm.trans ha') ▸ hv2
          · exact (hb.symm.trans hb') ▸ hv2
          · exact (hb.symm.trans hb') ▸ hv1
        exact Set.disjoint_left.mp (hN.disjoint r ⟨m'.1 + 1, by omega⟩ (fun h => hne (by have := congrArg Fin.val h; dsimp only [r, ringOf] at this; omega))) hxC hxC'
      have he_rc : e.1 ∈ (D.ringCyc r).edges := (D.hringCyc_edges r e.1).mpr (by
        have hfeq : (⟨m'.1 + 1, by omega⟩ : Fin s) = r := Fin.ext (by dsimp only [r, ringOf]; omega)
        exact hfeq ▸ hm')
      rcases List.mem_iff_getElem.mp he_rc with ⟨k, hk, hgk⟩
      obtain ⟨hlt', hjo'⟩ := (D.hringCyc_isCycle r).2.2.2.2.2 ⟨k, hk⟩
      have heq_e : S.graph.edge e = S.graph.edge ⟨(D.ringCyc r).edges[k]'hk, hlt'⟩ := by congr 1; exact Fin.ext hgk.symm
      rw [heq_e] at hjo
      have hlen := (D.hringCyc_isCycle r).2.1
      have hL := hL2 r
      have hk_v : k < (D.ringCyc r).verts.length := by omega
      have h1_v : (k + 1) % (D.ringCyc r).verts.length < (D.ringCyc r).verts.length := Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ hk_v, List.getD_eq_getElem _ _ h1_v] at hjo'
      -- Convert indices `k` and `(k + 1) % L` into rotated indices `p` and `(p + 1) % L` in `ov`!
      let Lc := (D.ringCyc r).verts.length
      let p := (k + Lc - D.rot r % Lc) % Lc
      have hp_lt : p < ov.length := by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)
      have hp1_lt : (p + 1) % Lc < ov.length := by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)
      have hov_p : ov[p]'hp_lt = (D.ringCyc r).verts[k]'hk_v := by
        rw [List.getElem_rotate]; congr 1
        have hr_lt := Nat.mod_lt (D.rot r) (by omega : 0 < Lc)
        dsimp only [p]; rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod _ (D.rot r % Lc), Nat.mod_mod]
        rw [← Nat.add_mod, show k + Lc - D.rot r % Lc + D.rot r % Lc = k + Lc by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk_v]
      have hov_p1 : ov[(p + 1) % Lc]'hp1_lt = (D.ringCyc r).verts[(k + 1) % Lc]'h1_v := by
        rw [List.getElem_rotate]; congr 1
        have hr_lt := Nat.mod_lt (D.rot r) (by omega : 0 < Lc)
        dsimp only [p]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 (D.rot r), ← Nat.add_assoc]
        have hstep1 : ((k + Lc - D.rot r % Lc) % Lc + D.rot r) % Lc = k := by
          rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod _ (D.rot r % Lc), Nat.mod_mod, ← Nat.add_mod,
              show k + Lc - D.rot r % Lc + D.rot r % Lc = k + Lc by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk_v]
        rw [Nat.add_mod _ 1, hstep1, Nat.add_mod_mod]
      rw [← hov_p, ← hov_p1] at hjo'
      have hy_adj : y = ov[(t + 1) % Lc]'(by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)) ∨
          y = ov[(t + Lc - 1) % Lc]'(by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)) := by
        have hteq_or : (t = p ∧ y = ov[(p + 1) % Lc]'hp1_lt) ∨ (t = (p + 1) % Lc ∧ y = ov[p]'hp_lt) := by
          rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hjo' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · left; exact ⟨(hnd.getElem_inj_iff).mp (ha.symm.trans ha'), hb.symm.trans hb'⟩
          · right; exact ⟨(hnd.getElem_inj_iff).mp (ha.symm.trans ha'), hb.symm.trans hb'⟩
          · right; exact ⟨(hnd.getElem_inj_iff).mp (hb.symm.trans hb'), ha.symm.trans ha'⟩
          · left; exact ⟨(hnd.getElem_inj_iff).mp (hb.symm.trans hb'), ha.symm.trans ha'⟩
        rcases hteq_or with ⟨rfl, rfl⟩ | ⟨hteq, rfl⟩
        · left; rfl
        · right; congr 1
          have hp_b : p < Lc := by rw [List.length_rotate] at hp_lt; exact hp_lt
          rw [hteq]
          by_cases h1 : p + 1 < Lc
          · rw [Nat.mod_eq_of_lt h1, show p + 1 + Lc - 1 = p + Lc by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp_b]
          · have : p + 1 = Lc := by omega
            rw [this, Nat.mod_self, show 0 + Lc - 1 = p by omega, Nat.mod_eq_of_lt hp_b]
      have ht_b : t < Lc := by rw [List.length_rotate] at ht; exact ht
      have hlo_b := D.hc_bounds r ⟨colL0.1, by omega⟩
      have hhi_b := D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩
      have hlo_pos : 0 < D.cLo r ⟨colL0.1, by omega⟩ := by
        have := D.hc_strict r (show (⟨0, by omega⟩ : Fin (2 * w)) < ⟨colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0]; omega))
        omega
      dsimp only [r] at hts' hlo_b hhi_b hlo_pos
      rcases hy_adj with rfl | rfl
      · by_cases hlt1 : t + 1 < Lc
        · have hmod : (t + 1) % Lc = t + 1 := Nat.mod_eq_of_lt hlt1
          by_cases h1 : t + 1 = D.cLo r ⟨colL0.1, by omega⟩
          · left; dsimp only [uL]; congr 1; rw [hmod, h1]
          · exfalso; apply hy_not
            refine ⟨(t + 1) % Lc, by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega), rfl, ?_⟩
            dsimp only [r] at h1
            rw [hmod]; rcases hts' with h | h <;> [left; right] <;> omega
        · exfalso; apply hy_not
          have he : t + 1 = Lc := by omega
          refine ⟨(t + 1) % Lc, by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega), rfl, ?_⟩
          rw [he, Nat.mod_self]; left; exact hlo_pos
      · by_cases ht0 : t = 0
        · have hmod : (t + Lc - 1) % Lc = Lc - 1 := by rw [ht0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          by_cases h1 : Lc - 1 = D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩
          · right; dsimp only [vL]; congr 1; rw [hmod, h1]
          · exfalso; apply hy_not
            refine ⟨(t + Lc - 1) % Lc, by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega), rfl, ?_⟩
            rw [hmod]; right; dsimp only [Lc, r] at h1 hhi_b ⊢; omega
        · have hmod : (t + Lc - 1) % Lc = t - 1 := by
            rw [show t + Lc - 1 = (t - 1) + Lc by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          by_cases h1 : t - 1 = D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩
          · right; dsimp only [vL]; congr 1; rw [hmod, h1]
          · exfalso; apply hy_not
            refine ⟨(t + Lc - 1) % Lc, by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega), rfl, ?_⟩
            dsimp only [r] at h1
            rw [hmod]; rcases hts' with h | h <;> [left; right] <;> omega
    · -- Edge of `truncX1 (radCol i)` or `truncY1 (radCol i)`: impossible since `radCol i ∈ [colL0..colR0]`!
      exfalso
      have hx_pO : ov[t]'ht ∈ (D.pO (radCol i)).verts := by
        have hfromP : ∀ {P0 : Path}, P0.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
            e.1 ∈ P0.edges → ov[t]'ht ∈ P0.verts := by
          intro P0 hP0 he0
          rcases List.mem_iff_getElem.mp he0 with ⟨k, hk, hgk⟩
          obtain ⟨hlt', _, hjo'⟩ := hP0.2.2.2.2 ⟨k, hk⟩
          have heq_e : S.graph.edge e = S.graph.edge ⟨P0.edges[k]'hk, hlt'⟩ := by congr 1; exact Fin.ext hgk.symm
          rw [heq_e] at hjo
          have hlen := hP0.2.2.1
          have hv1 : P0.verts.getD k 0 ∈ P0.verts := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have hv2 : P0.verts.getD (k + 1) 0 ∈ P0.verts := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          rcases hjo with ⟨ha, _⟩ | ⟨_, hb⟩ <;> rcases hjo' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · exact (ha.symm.trans ha') ▸ hv1
          · exact (ha.symm.trans ha') ▸ hv2
          · exact (hb.symm.trans hb') ▸ hv2
          · exact (hb.symm.trans hb') ▸ hv1
        rcases hi with hX | hY
        · have hx1 := hfromP (truncX1_props hs17 D (radCol i)).1 hX
          rcases (pathSlice_verts_mem _ _ _).mp hx1 with ⟨_, _, _, hk, heq⟩; exact heq ▸ List.getElem_mem hk
        · have hy1 := hfromP (truncY1_props hs17 D (radCol i)).1 hY
          rcases (pathSlice_verts_mem _ _ _).mp (List.mem_reverse.mp hy1) with ⟨_, _, _, hk, heq⟩; exact heq ▸ List.getElem_mem hk
      rcases List.mem_iff_getElem.mp hx_pO with ⟨k, hk, heq⟩
      have hb := hradCol_bounds i
      rcases (D.hxy_mem_C (radCol i) r k hk).mp (heq ▸ hxC) with hX | hY
      · obtain ⟨t', ht1, ht2, _, heqt⟩ := (D.hc_mem_X r (radCol i) _).mp ⟨k, hX.1, hX.2, hk, heq⟩
        have hteq : t' = t := (hnd.getElem_inj_iff).mp heqt
        have hlo_le : D.cLo r ⟨colL0.1, by omega⟩ ≤ D.cLo r ⟨(radCol i).1, by omega⟩ := by
          by_cases h : colL0.1 = (radCol i).1
          · have : (⟨colL0.1, by omega⟩ : Fin (2 * w)) = ⟨(radCol i).1, by omega⟩ := Fin.ext h; rw [this]
          · have := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨(radCol i).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
            have := (D.hc_bounds r ⟨colL0.1, by omega⟩).1; omega
        have hhi_le : D.cHi r ⟨(radCol i).1, by omega⟩ < D.cLo r ⟨2 * w - 1 - colL0.1, by omega⟩ :=
          D.hc_strict r (show (⟨(radCol i).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by have := (radCol i).2; omega))
        have hb2 := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
      · obtain ⟨t', ht1, ht2, _, heqt⟩ := (D.hc_mem_Y r (radCol i) _).mp ⟨k, hY.1, hY.2, hk, heq⟩
        have hteq : t' = t := (hnd.getElem_inj_iff).mp heqt
        have hlo_gt : D.cHi r ⟨colL0.1, by omega⟩ < D.cLo r ⟨2 * w - 1 - (radCol i).1, by omega⟩ :=
          D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (radCol i).1, by omega⟩ from
            Fin.mk_lt_mk.mpr (by have := (radCol i).2; omega))
        have hhi_le : D.cHi r ⟨2 * w - 1 - (radCol i).1, by omega⟩ ≤ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ := by
          by_cases h : colL0.1 = (radCol i).1
          · have : (⟨2 * w - 1 - (radCol i).1, by omega⟩ : Fin (2 * w)) = ⟨2 * w - 1 - colL0.1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this]
          · have := D.hc_strict r (show (⟨2 * w - 1 - (radCol i).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
            have := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
        have hb1 := (D.hc_bounds r ⟨colL0.1, by omega⟩).1; omega
  have hkeep_edge_OpenR : ∀ (m : Fin 15) (e : Fin S.graph.m), keep e = true →
      ∀ x y, Joins (S.graph.edge e) x y → x ∈ OpenArcR m → y ∉ OpenArcR m → y = uR m ∨ y = vR m := by
    intro m e hke x y hjo hxR hy_not
    let r := ringOf m
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
    rcases hxR with ⟨t, ht, rfl, ht1, ht2⟩
    have ht1' : D.cHi r ⟨colR0.1, by omega⟩ < t := ht1
    have ht2' : t < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ := ht2
    have hxC : ov[t]'ht ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
    simp only [keep, decide_eq_true_eq] at hke
    rcases hke with ⟨idx, hidx, heq⟩ | ⟨m', hm'⟩ | ⟨i, hi⟩
    · exfalso
      obtain ⟨_, h1, h2⟩ := (stripSubgraph_isSubgraphOf hSZ_valid hQ_planar).2 idx.1 hidx
      rw [heq] at hjo
      have hxSt : ov[t]'ht ∈ (stripSubgraph SZ Q XQ YQ).verts := by
        rcases hjo with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha ▸ h1
        · exact hb ▸ h2
      exact hOpenR_out_strip m _ ⟨t, ht, rfl, ht1, ht2⟩ hxSt
    · have hm'_eq : m'.1 = m.1 := by
        by_contra hne
        rcases List.mem_iff_getElem.mp hm' with ⟨k, hk, hgk⟩
        obtain ⟨hlt', hjo'⟩ := (hN.grounded ⟨m'.1 + 1, by omega⟩).1.2.2.2.2.2 ⟨k, hk⟩
        have heq_e : S.graph.edge e = S.graph.edge ⟨(C ⟨m'.1 + 1, by omega⟩).edges[k]'hk, hlt'⟩ := by
          congr 1; exact Fin.ext hgk.symm
        rw [heq_e] at hjo
        have hlen := (hN.grounded ⟨m'.1 + 1, by omega⟩).1.2.1
        have hpos := (hN.grounded ⟨m'.1 + 1, by omega⟩).1.1
        have hv1 : (C ⟨m'.1 + 1, by omega⟩).verts.getD k 0 ∈ (C ⟨m'.1 + 1, by omega⟩).verts := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hv2 : (C ⟨m'.1 + 1, by omega⟩).verts.getD ((k + 1) % (C ⟨m'.1 + 1, by omega⟩).verts.length) 0 ∈ (C ⟨m'.1 + 1, by omega⟩).verts := by
          rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]; exact List.getElem_mem _
        have hxC' : ov[t]'ht ∈ (C ⟨m'.1 + 1, by omega⟩).verts := by
          rcases hjo with ⟨ha, _⟩ | ⟨_, hb⟩ <;> rcases hjo' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · exact (ha.symm.trans ha') ▸ hv1
          · exact (ha.symm.trans ha') ▸ hv2
          · exact (hb.symm.trans hb') ▸ hv2
          · exact (hb.symm.trans hb') ▸ hv1
        exact Set.disjoint_left.mp (hN.disjoint r ⟨m'.1 + 1, by omega⟩ (fun h => hne (by have := congrArg Fin.val h; dsimp only [r, ringOf] at this; omega))) hxC hxC'
      have he_rc : e.1 ∈ (D.ringCyc r).edges := (D.hringCyc_edges r e.1).mpr (by
        have hfeq : (⟨m'.1 + 1, by omega⟩ : Fin s) = r := Fin.ext (by dsimp only [r, ringOf]; omega)
        exact hfeq ▸ hm')
      rcases List.mem_iff_getElem.mp he_rc with ⟨k, hk, hgk⟩
      obtain ⟨hlt', hjo'⟩ := (D.hringCyc_isCycle r).2.2.2.2.2 ⟨k, hk⟩
      have heq_e : S.graph.edge e = S.graph.edge ⟨(D.ringCyc r).edges[k]'hk, hlt'⟩ := by congr 1; exact Fin.ext hgk.symm
      rw [heq_e] at hjo
      have hlen := (D.hringCyc_isCycle r).2.1
      have hL := hL2 r
      have hk_v : k < (D.ringCyc r).verts.length := by omega
      have h1_v : (k + 1) % (D.ringCyc r).verts.length < (D.ringCyc r).verts.length := Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ hk_v, List.getD_eq_getElem _ _ h1_v] at hjo'
      let Lc := (D.ringCyc r).verts.length
      let p := (k + Lc - D.rot r % Lc) % Lc
      have hp_lt : p < ov.length := by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)
      have hp1_lt : (p + 1) % Lc < ov.length := by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)
      have hov_p : ov[p]'hp_lt = (D.ringCyc r).verts[k]'hk_v := by
        rw [List.getElem_rotate]; congr 1
        have hr_lt := Nat.mod_lt (D.rot r) (by omega : 0 < Lc)
        dsimp only [p]; rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod _ (D.rot r % Lc), Nat.mod_mod]
        rw [← Nat.add_mod, show k + Lc - D.rot r % Lc + D.rot r % Lc = k + Lc by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk_v]
      have hov_p1 : ov[(p + 1) % Lc]'hp1_lt = (D.ringCyc r).verts[(k + 1) % Lc]'h1_v := by
        rw [List.getElem_rotate]; congr 1
        have hr_lt := Nat.mod_lt (D.rot r) (by omega : 0 < Lc)
        dsimp only [p]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 (D.rot r), ← Nat.add_assoc]
        have hstep1 : ((k + Lc - D.rot r % Lc) % Lc + D.rot r) % Lc = k := by
          rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod _ (D.rot r % Lc), Nat.mod_mod, ← Nat.add_mod,
              show k + Lc - D.rot r % Lc + D.rot r % Lc = k + Lc by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk_v]
        rw [Nat.add_mod _ 1, hstep1, Nat.add_mod_mod]
      rw [← hov_p, ← hov_p1] at hjo'
      have ht_b : t < Lc := by rw [List.length_rotate] at ht; exact ht
      have hhi_b := D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩
      have hteq_or : (t = p ∧ y = ov[(p + 1) % Lc]'hp1_lt) ∨ (t = (p + 1) % Lc ∧ y = ov[p]'hp_lt) := by
        rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hjo' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · left; exact ⟨(hnd.getElem_inj_iff).mp (ha.symm.trans ha'), hb.symm.trans hb'⟩
        · right; exact ⟨(hnd.getElem_inj_iff).mp (ha.symm.trans ha'), hb.symm.trans hb'⟩
        · right; exact ⟨(hnd.getElem_inj_iff).mp (hb.symm.trans hb'), ha.symm.trans ha'⟩
        · left; exact ⟨(hnd.getElem_inj_iff).mp (hb.symm.trans hb'), ha.symm.trans ha'⟩
      rcases hteq_or with ⟨htp, rfl⟩ | ⟨hteq, rfl⟩
      · have hmod : (p + 1) % Lc = t + 1 := by rw [← htp]; exact Nat.mod_eq_of_lt (by omega)
        by_cases h1 : t + 1 = D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩
        · right; dsimp only [vR]; congr 1; rw [hmod, h1]
        · exfalso; apply hy_not
          dsimp only [r] at ht1' ht2' h1
          exact ⟨(p + 1) % Lc, by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega), rfl, by rw [hmod]; omega, by rw [hmod]; omega⟩
      · have hp_b : p < Lc := by rw [List.length_rotate] at hp_lt; exact hp_lt
        have hp_eq : p = t - 1 := by
          by_cases h1 : p + 1 < Lc
          · rw [Nat.mod_eq_of_lt h1] at hteq; omega
          · have hp1 : p + 1 = Lc := by omega
            rw [hp1, Nat.mod_self] at hteq; omega
        by_cases h1 : t - 1 = D.cHi r ⟨colR0.1, by omega⟩
        · left; dsimp only [uR]; congr 1; dsimp only [r] at h1 ⊢; omega
        · exfalso; apply hy_not
          dsimp only [r] at ht1' ht2' h1
          exact ⟨p, hp_lt, rfl, by omega, by omega⟩
    · exfalso
      have hx_pO : ov[t]'ht ∈ (D.pO (radCol i)).verts := by
        have hfromP : ∀ {P0 : Path}, P0.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
            e.1 ∈ P0.edges → ov[t]'ht ∈ P0.verts := by
          intro P0 hP0 he0
          rcases List.mem_iff_getElem.mp he0 with ⟨k, hk, hgk⟩
          obtain ⟨hlt', _, hjo'⟩ := hP0.2.2.2.2 ⟨k, hk⟩
          have heq_e : S.graph.edge e = S.graph.edge ⟨P0.edges[k]'hk, hlt'⟩ := by congr 1; exact Fin.ext hgk.symm
          rw [heq_e] at hjo
          have hlen := hP0.2.2.1
          have hv1 : P0.verts.getD k 0 ∈ P0.verts := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have hv2 : P0.verts.getD (k + 1) 0 ∈ P0.verts := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          rcases hjo with ⟨ha, _⟩ | ⟨_, hb⟩ <;> rcases hjo' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · exact (ha.symm.trans ha') ▸ hv1
          · exact (ha.symm.trans ha') ▸ hv2
          · exact (hb.symm.trans hb') ▸ hv2
          · exact (hb.symm.trans hb') ▸ hv1
        rcases hi with hX | hY
        · have hx1 := hfromP (truncX1_props hs17 D (radCol i)).1 hX
          rcases (pathSlice_verts_mem _ _ _).mp hx1 with ⟨_, _, _, hk, heq⟩; exact heq ▸ List.getElem_mem hk
        · have hy1 := hfromP (truncY1_props hs17 D (radCol i)).1 hY
          rcases (pathSlice_verts_mem _ _ _).mp (List.mem_reverse.mp hy1) with ⟨_, _, _, hk, heq⟩; exact heq ▸ List.getElem_mem hk
      rcases List.mem_iff_getElem.mp hx_pO with ⟨k, hk, heq⟩
      have hb := hradCol_bounds i
      rcases (D.hxy_mem_C (radCol i) r k hk).mp (heq ▸ hxC) with hX | hY
      · obtain ⟨t', _, ht2''', _, heqt⟩ := (D.hc_mem_X r (radCol i) _).mp ⟨k, hX.1, hX.2, hk, heq⟩
        have hteq : t' = t := (hnd.getElem_inj_iff).mp heqt
        have hhi_le : D.cHi r ⟨(radCol i).1, by omega⟩ ≤ D.cHi r ⟨colR0.1, by omega⟩ := by
          by_cases h : (radCol i).1 = colR0.1
          · have : (⟨(radCol i).1, by omega⟩ : Fin (2 * w)) = ⟨colR0.1, by omega⟩ := Fin.ext h; rw [this]
          · have := D.hc_strict r (show (⟨(radCol i).1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
            have := (D.hc_bounds r ⟨colR0.1, by omega⟩).1; omega
        omega
      · obtain ⟨t', ht1''', _, _, heqt⟩ := (D.hc_mem_Y r (radCol i) _).mp ⟨k, hY.1, hY.2, hk, heq⟩
        have hteq : t' = t := (hnd.getElem_inj_iff).mp heqt
        have hlo_ge : D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ ≤ D.cLo r ⟨2 * w - 1 - (radCol i).1, by omega⟩ := by
          by_cases h : (radCol i).1 = colR0.1
          · have : (⟨2 * w - 1 - (radCol i).1, by omega⟩ : Fin (2 * w)) = ⟨2 * w - 1 - colR0.1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this]
          · have := D.hc_strict r (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (radCol i).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
            have := (D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩).1; omega
        omega
  exact ⟨hpO_out_strip, hOpenL_out_strip, hOpenR_out_strip, hkeep_edge_OpenL, hkeep_edge_OpenR⟩


end Wall

end MinorDecomp
