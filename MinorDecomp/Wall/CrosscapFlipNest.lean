module

public import MinorDecomp.Wall.CrosscapFlipTraced
import MinorDecomp.Nest.Claim10A
import MinorDecomp.Nest.Lemma103
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions: flip-cylinder society and 16-cycle nest

Given `fm : FlipMapData hs18 ctx dX dY` and `tr : FlipTracedMapData hs18 fm`, this file constructs
the untwisted flip-cylinder society `S_flip`, its cylindrical rendition `R_flip` (supported on
`tr.M_tr`), the traced map `T_flip : TracedMap S_flip R_flip`, the 16-cycle nest `C_flip : Fin 16 →
Cycle` satisfying `T_flip.fullTrace (C_flip m) = tr.Γ_tr m`, and the `CI'_14` edge-endpoint
pullback back into `CI_{15} ∪ {dL 0..14, dR 0..14}` and the kept subgraphs of `S`.
-/

namespace MinorDecomp

namespace Wall

/-! ## 1. Auxiliary list, node, and cell-disjointness helpers -/

section FlipNestHelpers

/-- If `l.Nodup`, `s.Sublist l`, and `∀ x, x ∈ s ↔ x ∈ l ∧ P x`, then `l.filter P = s`. -/
private lemma cc_filter_eq_of_sublist_iff {α : Type*} [DecidableEq α] {l s : List α}
    (hnd : l.Nodup) (hsub : s.Sublist l) (P : α → Bool)
    (hiff : ∀ x, x ∈ s ↔ x ∈ l ∧ P x = true) :
    l.filter P = s := by
  induction hsub with
  | slnil => rfl
  | cons a hsub' ih =>
    have ⟨hna, hnd₂⟩ := List.nodup_cons.mp hnd
    have ha_not : a ∉ _ := fun hm => hna (hsub'.subset hm)
    have hPa : P a = false := by
      cases hP : P a
      · rfl
      · exfalso; exact ha_not ((hiff a).mpr ⟨List.mem_cons_self, hP⟩)
    rw [List.filter_cons_of_neg (by simp [hPa])]
    refine ih hnd₂ fun x => ?_
    constructor
    · intro hx; exact ⟨hsub'.subset hx, ((hiff x).mp hx).2⟩
    · rintro ⟨hx2, hPx⟩
      exact (hiff x).mpr ⟨List.mem_cons_of_mem a hx2, hPx⟩
  | cons_cons a hsub' ih =>
    have ⟨hna, hnd₂⟩ := List.nodup_cons.mp hnd
    have hPa : P a = true := ((hiff a).mp List.mem_cons_self).2
    rw [List.filter_cons_of_pos hPa]
    congr 1
    refine ih hnd₂ fun x => ?_
    constructor
    · intro hx; exact ⟨hsub'.subset hx, ((hiff x).mp (List.mem_cons_of_mem a hx)).2⟩
    · rintro ⟨hx2, hPx⟩
      have hne : x ≠ a := fun h => hna (h ▸ hx2)
      rcases List.mem_cons.mp ((hiff x).mpr ⟨List.mem_cons_of_mem a hx2, hPx⟩) with rfl | h1
      · exact (hne rfl).elim
      · exact h1

/-- Every node of `tr.M_tr` is a node of `R.map`. -/
private lemma cc_Mtr_isNode_imp_R {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY}
    (tr : FlipTracedMapData hs18 fm) {v : ℕ} (hv : tr.M_tr.IsNode v) :
    R.map.IsNode v := by
  have hv_f : fm.M_flip.IsNode v := (tr.hnode_iff v).mp hv
  have hv_rim : ctx.rim.M_rim.IsNode v := by
    rcases (fm.hnode_iff v).mp hv_f with hX | hY
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle v).mp hX
      exact ⟨z, hl⟩
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle v).mp hY
      exact ⟨z, hl⟩
  exact (T.isNode_iff v).mp ((ctx.rim.hMr_node v).mp hv_rim)

/-- Every terminal of an `inRecX ctx` cell is a node of `ccMRecX ctx` (hence of `tr.M_tr`). -/
private lemma cc_inRecX_port_isNode {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {i : Fin R.cells.length} (hi : inRecX ctx i) {p : ℕ} (hp : p ∈ R.cells[i].ports) :
    (ccMRecX ctx).IsNode p := by
  obtain ⟨z, hzf, hzl⟩ := T.port_in_shrunkFace hCyl arcChoice i hp
  have hno_shr : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice i) := by
    unfold TracedMap.shrunkFace; rw [dite_eq_right hi.1]
    cases arcChoice i
    · exact fun h => (T.cell_ne_outer i hi.1).1 h.symm
    · exact fun h => (T.cell_ne_outer i hi.1).2 h.symm
  have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice i)) (ctx.rim.embR z) :=
    ((ctx.rim.hMr_unt _ hno_shr).2.2.1 z).mpr hzf.symm
  have hz_side : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR z) :=
    Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hi.2
  exact (NodeMap.splitSide_isNode_iff ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle p).mpr
    ⟨ctx.rim.embR z, Or.inl hz_side, (ctx.rim.hMr_lab z).trans hzl⟩

/-- Every terminal of an `inRecY ctx` cell is a node of `ccMRecY ctx` (hence of `tr.M_tr`). -/
private lemma cc_inRecY_port_isNode {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {i : Fin R.cells.length} (hi : inRecY ctx i) {p : ℕ} (hp : p ∈ R.cells[i].ports) :
    (ccMRecY ctx).IsNode p := by
  obtain ⟨z, hzf, hzl⟩ := T.port_in_shrunkFace hCyl arcChoice i hp
  have hno_shr : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice i) := by
    unfold TracedMap.shrunkFace; rw [dite_eq_right hi.1]
    cases arcChoice i
    · exact fun h => (T.cell_ne_outer i hi.1).1 h.symm
    · exact fun h => (T.cell_ne_outer i hi.1).2 h.symm
  have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice i)) (ctx.rim.embR z) :=
    ((ctx.rim.hMr_unt _ hno_shr).2.2.1 z).mpr hzf.symm
  have hz_side : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR z) :=
    Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hi.2
  exact (NodeMap.splitSide_isNode_iff ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle p).mpr
    ⟨ctx.rim.embR z, Or.inl hz_side, (ctx.rim.hMr_lab z).trans hzl⟩

/-- Any cell in `inRecX ctx` and any cell in `inRecY ctx` are vertex-disjoint. -/
private lemma cc_inRecX_inRecY_verts_disj {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {iX iY : Fin R.cells.length} (hiX : inRecX ctx iX) (hiY : inRecY ctx iY)
    {v : ℕ} (hvX : v ∈ R.cells[iX].verts) (hvY : v ∈ R.cells[iY].verts) : False := by
  have hne : iX ≠ iY := fun h => inRecX_disj_inRecY ctx hiX (h ▸ hiY)
  have hnd : R.map.IsNode v := hR.shared_vert_is_node hne hvX hvY
  have hpX : v ∈ R.cells[iX].ports := hR.node_in_cell_is_port (List.getElem_mem iX.2) hvX hnd
  have hpY : v ∈ R.cells[iY].ports := hR.node_in_cell_is_port (List.getElem_mem iY.2) hvY hnd
  exact cc_recX_recY_nodes_disj ctx v (cc_inRecX_port_isNode hCyl ctx hiX hpX) (cc_inRecY_port_isNode hCyl ctx hiY hpY)

/-- Every vertex of a cycle `C r₁` with `r₁ < r₂` lies in `CI_{r₂}.verts`. -/
private lemma cc_ring_sub_CI {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {r₁ r₂ : Fin s} (hlt : r₁ < r₂) {v : ℕ} (hv : v ∈ (C r₁).verts) :
    v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₂) (hN.avoids_center r₂)) (C r₂)).verts := by
  have hnotO : v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₂) (hN.avoids_center r₂))).verts := fun hO =>
    Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1 (Or.inr hv) (Or.inl hO)
  have hpart := (T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r₂) (hN.avoids_center r₂)) (hN.separates r₂)).2.2.2.1
  have hv_lt : v < S.graph.n := (hN.grounded r₁).1.2.2.2.2.1 v hv
  have hu : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₂) (hN.avoids_center r₂))).verts ∪
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₂) (hN.avoids_center r₂))).verts := by
    rw [hpart]; exact hv_lt
  exact Or.inl (hu.resolve_right hnotO)

/-- The five radial columns `L - 3, L - 2, L - 1, Rf + 1, Rf + 2` in a clean block `[sk .. sk+w'+39]`. -/
@[expose] public def cc_flipRadCol {w : ℕ} (sk w' : ℕ) (hsk_hi : sk + w' + 40 ≤ w) : Fin 5 → Fin w :=
  fun i => match i.1 with
  | 0 => ⟨sk + 17, by omega⟩
  | 1 => ⟨sk + 18, by omega⟩
  | 2 => ⟨sk + 19, by omega⟩
  | 3 => ⟨sk + 20 + w', by omega⟩
  | _ => ⟨sk + 20 + w' + 1, by omega⟩

public lemma cc_flipRadCol_bounds {w sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w) (i : Fin 5) :
    sk + 16 < (cc_flipRadCol sk w' hsk_hi i).1 ∧ (cc_flipRadCol sk w' hsk_hi i).1 < sk + 20 + w' + 2 := by
  fin_cases i <;> simp [cc_flipRadCol] <;> omega

end FlipNestHelpers

/-! ## 2. Bundled flip-cylinder society, rendition, traced map, and 16-cycle nest -/

section FlipNestDataSec

/-- Bundled flip-cylinder society `S_flip`, cylindrical rendition `R_flip`, traced map `T_flip`,
16-cycle nest `C_flip`, edge lifting `eIdx`, and `CI'_14` pullback into
`CI_{15} ∪ {dL 0..14, dR 0..14}`. -/
public structure FlipNestData {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    (Z : Finset ℕ) {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (Q : Transaction)
    (ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx)
    (fm : FlipMapData hs18 ctx dX dY) (tr : FlipTracedMapData hs18 fm) where
  /-- Original X-prefixes on the 5 radial columns (`sk+17..sk+19, sk+20+w', sk+20+w'+1`). -/
  PX_orig : Fin 5 → Path
  /-- Original Y-suffixes (reversed, from `Y` into `C 0`) on the 5 radial columns. -/
  PY_orig : Fin 5 → Path
  hPX_eq : ∀ i : Fin 5,
    let col := cc_flipRadCol sk w' hsk_hi i
    let kX := cc_firstNodeIdx_X hS hCyl (by omega) hP D col
    let hkX := (cc_firstNodeIdx_X_spec hS hCyl (by omega) hP D col).2.2.1.1
    PX_orig i = pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX
  hPY_eq : ∀ i : Fin 5,
    let col := cc_flipRadCol sk w' hsk_hi i
    let kY := cc_lastNodeIdx_Y hS hCyl (by omega) hP D col
    let hkY := (cc_lastNodeIdx_Y_spec hS hCyl (by omega) hP D col).2.2.1.1
    PY_orig i = (pathSlice (D.pO col) kY ((D.pO col).verts.length - 1)
      (Nat.le_sub_one_of_lt hkY) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY) Nat.zero_lt_one)).reverse
  /-- Original edges of `S.graph` kept in `S_flip`. -/
  keptList : List (Fin S.graph.m)
  hkept_nd : keptList.Nodup
  hkept_mem : ∀ e : Fin S.graph.m, e ∈ keptList ↔
    cc_isStripEdge S Z Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩) e ∨
    (∃ i : Fin 5, e.1 ∈ (PX_orig i).edges ∨ e.1 ∈ (PY_orig i).edges) ∨
    (∃ m : Fin 16, e.1 ∈ (dX.AX m).edges ∨ e.1 ∈ (dY.AY_rev m).edges)
  /-- Flip-cylinder society `S_flip`. -/
  S_flip : Society
  hS_flip : S_flip.IsValid
  hG_n : S_flip.graph.n = S.graph.n + 32
  hG_m : S_flip.graph.m = keptList.length + 64
  hS_sites : S_flip.sites = [ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL]
  hG_edge_base : ∀ (k : ℕ) (hk : k < keptList.length),
    S_flip.graph.edge ⟨k, by rw [hG_m]; omega⟩ = S.graph.edge (keptList[k]'hk)
  hG_edge_rungL1 : ∀ j : Fin 16,
    let mj : Fin 16 := ⟨15 - j.1, by omega⟩
    S_flip.graph.edge ⟨keptList.length + 2 * j.1, by rw [hG_m]; have := j.2; omega⟩ =
      (dY.vL mj, S.graph.n + mj.1)
  hG_edge_rungL2 : ∀ j : Fin 16,
    let mj : Fin 16 := ⟨15 - j.1, by omega⟩
    S_flip.graph.edge ⟨keptList.length + 2 * j.1 + 1, by rw [hG_m]; have := j.2; omega⟩ =
      (S.graph.n + mj.1, dX.uL mj)
  hG_edge_rungR1 : ∀ j : Fin 16,
    let mj : Fin 16 := ⟨15 - j.1, by omega⟩
    S_flip.graph.edge ⟨keptList.length + 32 + 2 * j.1, by rw [hG_m]; have := j.2; omega⟩ =
      (dX.uR mj, S.graph.n + 16 + mj.1)
  hG_edge_rungR2 : ∀ j : Fin 16,
    let mj : Fin 16 := ⟨15 - j.1, by omega⟩
    S_flip.graph.edge ⟨keptList.length + 32 + 2 * j.1 + 1, by rw [hG_m]; have := j.2; omega⟩ =
      (S.graph.n + 16 + mj.1, dY.vR mj)
  /-- Cylindrical rendition `R_flip` and traced map `T_flip` supported on `tr.M_tr`. -/
  R_flip : Rendition
  hR_flip : R_flip.IsRendition S_flip
  hCyl_flip : R_flip.IsCylindrical
  T_flip : TracedMap S_flip R_flip
  hT_map : T_flip.map = tr.M_tr
  arcChoice_flip : Fin R_flip.cells.length → Bool
  /-- 16-cycle nest `C_flip` in `S_flip`. -/
  C_flip : Fin 16 → Cycle
  hN_flip : T_flip.IsNest hR_flip C_flip
  hC_verts : ∀ m : Fin 16,
    (C_flip m).verts = (dX.AX m).verts ++ [S.graph.n + 16 + m.1] ++ (dY.AY_rev m).verts ++ [S.graph.n + m.1]
  hC_edges_base : ∀ (m : Fin 16) (e : Fin S.graph.m) (he : e ∈ keptList),
    keptList.idxOf e ∈ (C_flip m).edges ↔ e.1 ∈ (dX.AX m).edges ∨ e.1 ∈ (dY.AY_rev m).edges
  /-- The last vertices of `PX_orig i` and `PY_orig i` lie in the inner subgraph `I'_0` of `C_flip 0`. -/
  hPX_last_I0 : ∀ i : Fin 5,
    (PX_orig i).last ∈ (T_flip.innerSubgraph arcChoice_flip
      (T_flip.fullTrace hR_flip (hN_flip.grounded ⟨0, by decide⟩) (hN_flip.avoids_center ⟨0, by decide⟩))).verts
  hPY_last_I0 : ∀ i : Fin 5,
    (PY_orig i).last ∈ (T_flip.innerSubgraph arcChoice_flip
      (T_flip.fullTrace hR_flip (hN_flip.grounded ⟨0, by decide⟩) (hN_flip.avoids_center ⟨0, by decide⟩))).verts
  /-- `CI'_14` edge-endpoint pullback: every edge `e_f` of `S_flip` with both endpoints in `CI'_14`
  has both endpoints in `CI_{15} ∪ {dL 0..14, dR 0..14}` and is classified into strip, 5 radial
  paths, cycles `1..15`, or left/right rungs `0..14`. -/
  hEdge_CI14_pullback :
    let r14' : Fin 16 := ⟨14, by decide⟩
    let CI14' := T_flip.closedInnerSubgraph arcChoice_flip
      (T_flip.fullTrace hR_flip (hN_flip.grounded r14') (hN_flip.avoids_center r14')) (C_flip r14')
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    let SZ := deleteVertsSociety S Z
    let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    ∀ (e_f : Fin S_flip.graph.m),
      (S_flip.graph.edge e_f).1 ∈ CI14'.verts →
      (S_flip.graph.edge e_f).2 ∈ CI14'.verts →
      (∀ v, (v = (S_flip.graph.edge e_f).1 ∨ v = (S_flip.graph.edge e_f).2) →
        (v < S.graph.n ∧ v ∈ CI15.verts ∧
          (v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
           (∃ i : Fin 5, v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts) ∨
           (∃ m : Fin 15, v ∈ (dX.AX ⟨m.1, by omega⟩).verts ∨ v ∈ (dY.AY_rev ⟨m.1, by omega⟩).verts))) ∨
        (∃ m : Fin 15, v = S.graph.n + m.1 ∨ v = S.graph.n + 16 + m.1)) ∧
      ((∃ k : Fin keptList.length, e_f.1 = k.1) ∨
       (∃ m : Fin 15,
         let j : ℕ := 15 - m.1
         e_f.1 = keptList.length + 2 * j ∨ e_f.1 = keptList.length + 2 * j + 1 ∨
         e_f.1 = keptList.length + 32 + 2 * j ∨ e_f.1 = keptList.length + 32 + 2 * j + 1))

end FlipNestDataSec

/-! ## 3. Constructing `S_flip`, `R_flip`, `T_flip`, `C_flip`, and `FlipNestData` -/

section BuildFlipNest

/-- Intermediate bundle holding `S_flip`, `R_flip`, `T_flip`, `arcChoice_flip`, and `ordList`,
used by `cc_build_flipNest`. -/
private structure FlipRendPkg {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    (Z : Finset ℕ) {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (Q : Transaction)
    (ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx)
    (fm : FlipMapData hs18 ctx dX dY) (tr : FlipTracedMapData hs18 fm) where
  PX_orig : Fin 5 → Path
  PY_orig : Fin 5 → Path
  hPX_eq : ∀ i : Fin 5,
    let col := cc_flipRadCol sk w' hsk_hi i
    let kX := cc_firstNodeIdx_X hS hCyl (by omega) hP D col
    let hkX := (cc_firstNodeIdx_X_spec hS hCyl (by omega) hP D col).2.2.1.1
    PX_orig i = pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX
  hPY_eq : ∀ i : Fin 5,
    let col := cc_flipRadCol sk w' hsk_hi i
    let kY := cc_lastNodeIdx_Y hS hCyl (by omega) hP D col
    let hkY := (cc_lastNodeIdx_Y_spec hS hCyl (by omega) hP D col).2.2.1.1
    PY_orig i = (pathSlice (D.pO col) kY ((D.pO col).verts.length - 1)
      (Nat.le_sub_one_of_lt hkY) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY) Nat.zero_lt_one)).reverse
  keptList : List (Fin S.graph.m)
  hkept_nd : keptList.Nodup
  hkept_mem : ∀ e : Fin S.graph.m, e ∈ keptList ↔
    cc_isStripEdge S Z Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩) e ∨
    (∃ i : Fin 5, e.1 ∈ (PX_orig i).edges ∨ e.1 ∈ (PY_orig i).edges) ∨
    (∃ m : Fin 16, e.1 ∈ (dX.AX m).edges ∨ e.1 ∈ (dY.AY_rev m).edges)
  S_flip : Society
  hS_flip : S_flip.IsValid
  hG_n : S_flip.graph.n = S.graph.n + 32
  hG_m : S_flip.graph.m = keptList.length + 64
  hS_sites : S_flip.sites = [ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL]
  hG_edge_base : ∀ (k : ℕ) (hk : k < keptList.length),
    S_flip.graph.edge ⟨k, by rw [hG_m]; omega⟩ = S.graph.edge (keptList[k]'hk)
  hG_edge_rungL1 : ∀ j : Fin 16,
    let mj : Fin 16 := ⟨15 - j.1, by omega⟩
    S_flip.graph.edge ⟨keptList.length + 2 * j.1, by rw [hG_m]; have := j.2; omega⟩ =
      (dY.vL mj, S.graph.n + mj.1)
  hG_edge_rungL2 : ∀ j : Fin 16,
    let mj : Fin 16 := ⟨15 - j.1, by omega⟩
    S_flip.graph.edge ⟨keptList.length + 2 * j.1 + 1, by rw [hG_m]; have := j.2; omega⟩ =
      (S.graph.n + mj.1, dX.uL mj)
  hG_edge_rungR1 : ∀ j : Fin 16,
    let mj : Fin 16 := ⟨15 - j.1, by omega⟩
    S_flip.graph.edge ⟨keptList.length + 32 + 2 * j.1, by rw [hG_m]; have := j.2; omega⟩ =
      (dX.uR mj, S.graph.n + 16 + mj.1)
  hG_edge_rungR2 : ∀ j : Fin 16,
    let mj : Fin 16 := ⟨15 - j.1, by omega⟩
    S_flip.graph.edge ⟨keptList.length + 32 + 2 * j.1 + 1, by rw [hG_m]; have := j.2; omega⟩ =
      (S.graph.n + 16 + mj.1, dY.vR mj)
  ordList : List (FlipOrdIdx ctx)
  hord_nd : ordList.Nodup
  hord_all : ∀ idx : FlipOrdIdx ctx, idx ∈ ordList
  R_flip : Rendition
  hR_flip : R_flip.IsRendition S_flip
  hCyl_flip : R_flip.IsCylindrical
  hR_map : R_flip.map = tr.M_tr
  hR_ctr : R_flip.center = 0
  hR_cells_len : R_flip.cells.length = ordList.length + 1
  hR_cell0_ports : (R_flip.cells[0]'(by rw [hR_cells_len]; omega)).ports =
    [ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse
  hR_cell_ord_ports : ∀ (p : Fin ordList.length),
    (R_flip.cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).ports = (ordList[p.1]'p.2).ports dX dY
  hR_cell_ord_verts_X : ∀ (p : Fin ordList.length) (i : Fin R.cells.length) (hi : inRecX ctx i),
    ordList[p.1]'p.2 = .inX i hi → (R_flip.cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).verts = R.cells[i].verts
  hR_cell_ord_verts_Y : ∀ (p : Fin ordList.length) (i : Fin R.cells.length) (hi : inRecY ctx i),
    ordList[p.1]'p.2 = .inY i hi → (R_flip.cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).verts = R.cells[i].verts
  hR_cell0_edges : ∀ (e : ℕ), e ∈ (R_flip.cells[0]'(by rw [hR_cells_len]; omega)).edges ↔
    ∃ (k : ℕ) (hk : k < keptList.length), e = k ∧
      ¬ inRecX ctx (Rendition.cellOfEdge hR (keptList[k]'hk).2) ∧
      ¬ inRecY ctx (Rendition.cellOfEdge hR (keptList[k]'hk).2)
  hR_cell_ord_edges_X : ∀ (p : Fin ordList.length) (i : Fin R.cells.length) (hi : inRecX ctx i),
    ordList[p.1]'p.2 = .inX i hi → ∀ (e : ℕ), e ∈ (R_flip.cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).edges ↔
      ∃ (k : ℕ) (hk : k < keptList.length), e = k ∧ Rendition.cellOfEdge hR (keptList[k]'hk).2 = i
  hR_cell_ord_edges_Y : ∀ (p : Fin ordList.length) (i : Fin R.cells.length) (hi : inRecY ctx i),
    ordList[p.1]'p.2 = .inY i hi → ∀ (e : ℕ), e ∈ (R_flip.cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).edges ↔
      ∃ (k : ℕ) (hk : k < keptList.length), e = k ∧ Rendition.cellOfEdge hR (keptList[k]'hk).2 = i
  hR_cell_ord_edges_L : ∀ (p : Fin ordList.length) (j : Fin 16),
    ordList[p.1]'p.2 = .rungL j →
    (R_flip.cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).edges = [keptList.length + 2 * j.1, keptList.length + 2 * j.1 + 1]
  hR_cell_ord_edges_R : ∀ (p : Fin ordList.length) (j : Fin 16),
    ordList[p.1]'p.2 = .rungR j →
    (R_flip.cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).edges = [keptList.length + 32 + 2 * j.1, keptList.length + 32 + 2 * j.1 + 1]
  T_flip : TracedMap S_flip R_flip
  hT_map : T_flip.map = tr.M_tr
  hT_outer : T_flip.outerFlag = hT_map.symm ▸ tr.f_out_tr
  hT_ctr : T_flip.centerFlag = hT_map.symm ▸ tr.f_ctr_tr
  hT_chord_ord : ∀ (p : Fin ordList.length) (a b : ℕ),
    (T_flip.cellData ⟨p.1 + 1, by rw [hR_cells_len]; omega⟩ (by dsimp only; rw [hR_ctr]; omega)).chord a b =
      hT_map.symm ▸ (tr.ref (ordList[p.1]'p.2)).chord a b
  arcChoice_flip : Fin R_flip.cells.length → Bool
  hT_shrunk_X : ∀ (p : Fin ordList.length) (i : Fin R.cells.length) (hi : inRecX ctx i),
    ordList[p.1]'p.2 = .inX i hi →
    T_flip.shrunkFace arcChoice_flip ⟨p.1 + 1, by rw [hR_cells_len]; omega⟩ =
      hT_map.symm ▸ (if arcChoice i then (tr.ref (.inX i hi)).faceB else (tr.ref (.inX i hi)).faceA)
  hT_shrunk_Y : ∀ (p : Fin ordList.length) (i : Fin R.cells.length) (hi : inRecY ctx i),
    ordList[p.1]'p.2 = .inY i hi →
    T_flip.shrunkFace arcChoice_flip ⟨p.1 + 1, by rw [hR_cells_len]; omega⟩ =
      hT_map.symm ▸ (if arcChoice i then (tr.ref (.inY i hi)).faceB else (tr.ref (.inY i hi)).faceA)
  hT_shrunk_L : ∀ (p : Fin ordList.length) (j : Fin 16),
    ordList[p.1]'p.2 = .rungL j →
    T_flip.shrunkFace arcChoice_flip ⟨p.1 + 1, by rw [hR_cells_len]; omega⟩ =
      hT_map.symm ▸ (tr.ref (.rungL j)).faceA
  hT_shrunk_R : ∀ (p : Fin ordList.length) (j : Fin 16),
    ordList[p.1]'p.2 = .rungR j →
    T_flip.shrunkFace arcChoice_flip ⟨p.1 + 1, by rw [hR_cells_len]; omega⟩ =
      hT_map.symm ▸ (tr.ref (.rungR j)).faceA

/-- Intermediate society package keeping `S_flip` and `keptList` abstract during rendition verification. -/
private structure FlipSocPkg {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    (Z : Finset ℕ) {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (Q : Transaction)
    (ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx)
    (fm : FlipMapData hs18 ctx dX dY) (tr : FlipTracedMapData hs18 fm) where
  PX_orig : Fin 5 → Path
  PY_orig : Fin 5 → Path
  hPX_eq : ∀ i : Fin 5,
    PX_orig i =
      let col := cc_flipRadCol sk w' hsk_hi i
      let kX := cc_firstNodeIdx_X hS hCyl (by omega) hP D col
      let hkX := (cc_firstNodeIdx_X_spec hS hCyl (by omega) hP D col).2.2.1.1
      pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX
  hPY_eq : ∀ i : Fin 5,
    PY_orig i =
      let col := cc_flipRadCol sk w' hsk_hi i
      let kY := cc_lastNodeIdx_Y hS hCyl (by omega) hP D col
      let hkY := (cc_lastNodeIdx_Y_spec hS hCyl (by omega) hP D col).2.2.1.1
      (pathSlice (D.pO col) kY ((D.pO col).verts.length - 1)
        (Nat.le_sub_one_of_lt hkY) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY) Nat.zero_lt_one)).reverse
  hPX_inRecX : ∀ (i : Fin 5) (e : Fin S.graph.m), e.1 ∈ (PX_orig i).edges → inRecX ctx (Rendition.cellOfEdge hR e.2)
  hPY_inRecY : ∀ (i : Fin 5) (e : Fin S.graph.m), e.1 ∈ (PY_orig i).edges → inRecY ctx (Rendition.cellOfEdge hR e.2)
  keptList : List (Fin S.graph.m)
  hkept_nd : keptList.Nodup
  hkept_mem : ∀ e : Fin S.graph.m, e ∈ keptList ↔
    cc_isStripEdge S Z Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩) e ∨
    (∃ i : Fin 5, e.1 ∈ (PX_orig i).edges ∨ e.1 ∈ (PY_orig i).edges) ∨
    (∃ m : Fin 16, e.1 ∈ (dX.AX m).edges ∨ e.1 ∈ (dY.AY_rev m).edges)
  S_flip : Society
  hS_flip : S_flip.IsValid
  hG_n : S_flip.graph.n = S.graph.n + 32
  hG_m : S_flip.graph.m = keptList.length + 64
  hS_sites : S_flip.sites = [ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL]
  hG_edge_base : ∀ (k : ℕ) (hk : k < keptList.length),
    S_flip.graph.edge ⟨k, by rw [hG_m]; omega⟩ = S.graph.edge (keptList[k]'hk)
  hG_edge_rungL1 : ∀ j : Fin 16,
    S_flip.graph.edge ⟨keptList.length + 2 * j.1, by rw [hG_m]; have := j.2; omega⟩ =
      (dY.vL ⟨15 - j.1, by omega⟩, S.graph.n + (15 - j.1))
  hG_edge_rungL2 : ∀ j : Fin 16,
    S_flip.graph.edge ⟨keptList.length + 2 * j.1 + 1, by rw [hG_m]; have := j.2; omega⟩ =
      (S.graph.n + (15 - j.1), dX.uL ⟨15 - j.1, by omega⟩)
  hG_edge_rungR1 : ∀ j : Fin 16,
    S_flip.graph.edge ⟨keptList.length + 32 + 2 * j.1, by rw [hG_m]; have := j.2; omega⟩ =
      (dX.uR ⟨15 - j.1, by omega⟩, S.graph.n + 16 + (15 - j.1))
  hG_edge_rungR2 : ∀ j : Fin 16,
    S_flip.graph.edge ⟨keptList.length + 32 + 2 * j.1 + 1, by rw [hG_m]; have := j.2; omega⟩ =
      (S.graph.n + 16 + (15 - j.1), dY.vR ⟨15 - j.1, by omega⟩)
  huL_lt : ∀ m : Fin 16, dX.uL m < S.graph.n
  huR_lt : ∀ m : Fin 16, dX.uR m < S.graph.n
  hvL_lt : ∀ m : Fin 16, dY.vL m < S.graph.n
  hvR_lt : ∀ m : Fin 16, dY.vR m < S.graph.n

/-- Step 1a: build `S_flip`, `keptList`, and the edge lookup formulas. -/
private theorem cc_build_flipSocPkg {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    (Z : Finset ℕ) {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (Q : Transaction)
    (ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx)
    (fm : FlipMapData hs18 ctx dX dY) (tr : FlipTracedMapData hs18 fm) :
    Nonempty (FlipSocPkg hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr) := by
  classical
  have hw2 : 2 ≤ w := by omega
  let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
  let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
  let PX_orig : Fin 5 → Path := fun i =>
    let col := cc_flipRadCol sk w' hsk_hi i
    let kX := cc_firstNodeIdx_X hS hCyl hw2 hP D col
    let hkX := (cc_firstNodeIdx_X_spec hS hCyl hw2 hP D col).2.2.1.1
    pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX
  let PY_orig : Fin 5 → Path := fun i =>
    let col := cc_flipRadCol sk w' hsk_hi i
    let kY := cc_lastNodeIdx_Y hS hCyl hw2 hP D col
    let hkY := (cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D col).2.2.1.1
    (pathSlice (D.pO col) kY ((D.pO col).verts.length - 1)
      (Nat.le_sub_one_of_lt hkY) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY) Nat.zero_lt_one)).reverse
  have hPX_inRecX : ∀ (i : Fin 5) (e : Fin S.graph.m), e.1 ∈ (PX_orig i).edges → inRecX ctx (Rendition.cellOfEdge hR e.2) := by
    intro i e he
    have hb := cc_flipRadCol_bounds hw' hsk_hi i
    exact (cc_col_prefix_inRecX hS hCyl (by omega) hw2 hP ctx (cc_flipRadCol sk w' hsk_hi i)
      (Fin.mk_lt_mk.mpr hb.1) (Fin.mk_lt_mk.mpr hb.2)).2.2.2.2 e.1 e.2 he
  have hPY_inRecY : ∀ (i : Fin 5) (e : Fin S.graph.m), e.1 ∈ (PY_orig i).edges → inRecY ctx (Rendition.cellOfEdge hR e.2) := by
    intro i e he
    have hb := cc_flipRadCol_bounds hw' hsk_hi i
    exact (cc_col_suffix_inRecY hS hCyl (by omega) hw2 hP ctx (cc_flipRadCol sk w' hsk_hi i)
      (Fin.mk_lt_mk.mpr hb.1) (Fin.mk_lt_mk.mpr hb.2)).2.2.2.2 e.1 e.2 he
  let keepEdge : Fin S.graph.m → Prop := fun e =>
    cc_isStripEdge S Z Q XQ YQ e ∨
    (∃ i : Fin 5, e.1 ∈ (PX_orig i).edges ∨ e.1 ∈ (PY_orig i).edges) ∨
    (∃ m : Fin 16, e.1 ∈ (dX.AX m).edges ∨ e.1 ∈ (dY.AY_rev m).edges)
  let keptList : List (Fin S.graph.m) := (List.finRange S.graph.m).filter (fun e => decide (keepEdge e))
  have hkept_nd : keptList.Nodup := (List.nodup_finRange _).filter _
  have hkept_mem : ∀ e : Fin S.graph.m, e ∈ keptList ↔ keepEdge e := fun e => by
    simp [keptList]
  let E_base := keptList.length
  let rungLEdges : List (ℕ × ℕ) :=
    (List.finRange 16).flatMap fun j =>
      let mj : Fin 16 := ⟨15 - j.1, by omega⟩
      [(dY.vL mj, S.graph.n + mj.1), (S.graph.n + mj.1, dX.uL mj)]
  let rungREdges : List (ℕ × ℕ) :=
    (List.finRange 16).flatMap fun j =>
      let mj : Fin 16 := ⟨15 - j.1, by omega⟩
      [(dX.uR mj, S.graph.n + 16 + mj.1), (S.graph.n + 16 + mj.1, dY.vR mj)]
  have hrungL_len : rungLEdges.length = 32 := by
    simp [rungLEdges, List.length_flatMap]
  have hrungR_len : rungREdges.length = 32 := by
    simp [rungREdges, List.length_flatMap]
  let G_flip : Graph := ⟨S.graph.n + 32, keptList.map S.graph.edge ++ rungLEdges ++ rungREdges⟩
  let sites_flip : List ℕ := [ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL]
  let S_flip : Society := ⟨G_flip, sites_flip⟩
  have hG_m : S_flip.graph.m = E_base + 64 := by
    change (keptList.map S.graph.edge ++ rungLEdges ++ rungREdges).length = E_base + 64
    simp only [List.length_append, List.length_map, hrungL_len, hrungR_len, E_base]
  have huL_lt : ∀ m : Fin 16, dX.uL m < S.graph.n := fun m => by
    have h1 := (dX.hAX_ends m).1
    have hmem : dX.uL m ∈ (dX.AX m).verts := h1 ▸ path_first_mem_nf (dX.hAX_path m).1
    exact (dX.hAX_path m).2.2.2.1 _ hmem
  have huR_lt : ∀ m : Fin 16, dX.uR m < S.graph.n := fun m => by
    have h1 := (dX.hAX_ends m).2
    have hmem : dX.uR m ∈ (dX.AX m).verts := h1 ▸ by
      rw [← path_verts_last_nf (dX.hAX_path m).1]; exact List.getElem_mem _
    exact (dX.hAX_path m).2.2.2.1 _ hmem
  have hvR_lt : ∀ m : Fin 16, dY.vR m < S.graph.n := fun m => by
    have h1 := (dY.hAY_ends m).1
    have hmem : dY.vR m ∈ (dY.AY_rev m).verts := h1 ▸ path_first_mem_nf (dY.hAY_path m).1
    exact (dY.hAY_path m).2.2.2.1 _ hmem
  have hvL_lt : ∀ m : Fin 16, dY.vL m < S.graph.n := fun m => by
    have h1 := (dY.hAY_ends m).2
    have hmem : dY.vL m ∈ (dY.AY_rev m).verts := h1 ▸ by
      rw [← path_verts_last_nf (dY.hAY_path m).1]; exact List.getElem_mem _
    exact (dY.hAY_path m).2.2.2.1 _ hmem
  have hG_edge_base : ∀ (k : ℕ) (hk : k < E_base),
      S_flip.graph.edge ⟨k, by rw [hG_m]; omega⟩ = S.graph.edge (keptList[k]'hk) := fun k hk => by
    show (keptList.map S.graph.edge ++ rungLEdges ++ rungREdges)[k]'(by
      simp only [List.length_append, List.length_map, hrungL_len, hrungR_len, E_base]; omega) = _
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_map, hrungL_len, E_base]; omega),
        List.getElem_append_left (by simp only [List.length_map]; exact hk), List.getElem_map]
  have hflatMap_pair : ∀ (f : Fin 16 → (ℕ × ℕ) × (ℕ × ℕ)) (j : Fin 16),
      let L := (List.finRange 16).flatMap fun i => [(f i).1, (f i).2]
      L.length = 32 ∧
      L[2 * j.1]'(by simp [L, List.length_flatMap]; have := j.2; omega) = (f j).1 ∧
      L[2 * j.1 + 1]'(by simp [L, List.length_flatMap]; have := j.2; omega) = (f j).2 := by
    intro f j L
    have hlen : L.length = 32 := by simp [L, List.length_flatMap]
    have hgo : ∀ (k : ℕ) (hk : k < 32), L[k]'(by omega) =
        if k % 2 = 0 then (f ⟨k / 2, by omega⟩).1 else (f ⟨k / 2, by omega⟩).2 := by
      intro k hk
      have hL_eq : L = List.ofFn (fun t : Fin 32 => if t.1 % 2 = 0 then (f ⟨t.1 / 2, by omega⟩).1 else (f ⟨t.1 / 2, by omega⟩).2) := by
        dsimp only [L]
        simp only [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.ofFn_succ]
        rfl
      have hget := congrArg (fun l : List (ℕ × ℕ) => l[k]?) hL_eq
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn] at hget
      exact Option.some.inj hget
    refine ⟨hlen, ?_, ?_⟩
    · have h1 := hgo (2 * j.1) (by have := j.2; omega)
      have hm : (2 * j.1) % 2 = 0 := by omega
      have hd : (⟨(2 * j.1) / 2, by have := j.2; omega⟩ : Fin 16) = j := Fin.ext (by dsimp only; omega)
      simpa only [hm, ↓reduceIte, hd] using h1
    · have h1 := hgo (2 * j.1 + 1) (by have := j.2; omega)
      have hm : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hd : (⟨(2 * j.1 + 1) / 2, by have := j.2; omega⟩ : Fin 16) = j := Fin.ext (by dsimp only; omega)
      simpa only [hm, ↓reduceIte, hd] using h1
  have hG_edge_rungL1 : ∀ j : Fin 16,
      S_flip.graph.edge ⟨E_base + 2 * j.1, by rw [hG_m]; have := j.2; omega⟩ =
        (dY.vL ⟨15 - j.1, by omega⟩, S.graph.n + (15 - j.1)) := fun j => by
    show (keptList.map S.graph.edge ++ rungLEdges ++ rungREdges)[E_base + 2 * j.1]'(by
      simp only [List.length_append, List.length_map, hrungL_len, hrungR_len, E_base]; have := j.2; omega) = _
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_map, hrungL_len, E_base]; have := j.2; omega),
        List.getElem_append_right (by simp only [List.length_map, E_base]; omega)]
    simp only [List.length_map, E_base, Nat.add_sub_cancel_left]
    exact (hflatMap_pair (fun i : Fin 16 =>
      ((dY.vL ⟨15 - i.1, by omega⟩, S.graph.n + (15 - i.1)), (S.graph.n + (15 - i.1), dX.uL ⟨15 - i.1, by omega⟩))) j).2.1
  have hG_edge_rungL2 : ∀ j : Fin 16,
      S_flip.graph.edge ⟨E_base + 2 * j.1 + 1, by rw [hG_m]; have := j.2; omega⟩ =
        (S.graph.n + (15 - j.1), dX.uL ⟨15 - j.1, by omega⟩) := fun j => by
    show (keptList.map S.graph.edge ++ rungLEdges ++ rungREdges)[E_base + 2 * j.1 + 1]'(by
      simp only [List.length_append, List.length_map, hrungL_len, hrungR_len, E_base]; have := j.2; omega) = _
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_map, hrungL_len, E_base]; have := j.2; omega),
        List.getElem_append_right (by simp only [List.length_map, E_base]; omega)]
    simp only [List.length_map, E_base, show E_base + 2 * j.1 + 1 - E_base = 2 * j.1 + 1 by omega]
    exact (hflatMap_pair (fun i : Fin 16 =>
      ((dY.vL ⟨15 - i.1, by omega⟩, S.graph.n + (15 - i.1)), (S.graph.n + (15 - i.1), dX.uL ⟨15 - i.1, by omega⟩))) j).2.2
  have hG_edge_rungR1 : ∀ j : Fin 16,
      S_flip.graph.edge ⟨E_base + 32 + 2 * j.1, by rw [hG_m]; have := j.2; omega⟩ =
        (dX.uR ⟨15 - j.1, by omega⟩, S.graph.n + 16 + (15 - j.1)) := fun j => by
    show (keptList.map S.graph.edge ++ rungLEdges ++ rungREdges)[E_base + 32 + 2 * j.1]'(by
      simp only [List.length_append, List.length_map, hrungL_len, hrungR_len, E_base]; have := j.2; omega) = _
    rw [List.getElem_append_right (by simp only [List.length_append, List.length_map, hrungL_len, E_base]; omega)]
    simp only [List.length_append, List.length_map, hrungL_len, E_base, Nat.add_sub_cancel_left]
    exact (hflatMap_pair (fun i : Fin 16 =>
      ((dX.uR ⟨15 - i.1, by omega⟩, S.graph.n + 16 + (15 - i.1)), (S.graph.n + 16 + (15 - i.1), dY.vR ⟨15 - i.1, by omega⟩))) j).2.1
  have hG_edge_rungR2 : ∀ j : Fin 16,
      S_flip.graph.edge ⟨E_base + 32 + 2 * j.1 + 1, by rw [hG_m]; have := j.2; omega⟩ =
        (S.graph.n + 16 + (15 - j.1), dY.vR ⟨15 - j.1, by omega⟩) := fun j => by
    show (keptList.map S.graph.edge ++ rungLEdges ++ rungREdges)[E_base + 32 + 2 * j.1 + 1]'(by
      simp only [List.length_append, List.length_map, hrungL_len, hrungR_len, E_base]; have := j.2; omega) = _
    rw [List.getElem_append_right (by simp only [List.length_append, List.length_map, hrungL_len, E_base]; omega)]
    simp only [List.length_append, List.length_map, hrungL_len, E_base,
      show E_base + 32 + 2 * j.1 + 1 - (E_base + 32) = 2 * j.1 + 1 by omega]
    exact (hflatMap_pair (fun i : Fin 16 =>
      ((dX.uR ⟨15 - i.1, by omega⟩, S.graph.n + 16 + (15 - i.1)), (S.graph.n + 16 + (15 - i.1), dY.vR ⟨15 - i.1, by omega⟩))) j).2.2
  have hS_flip : S_flip.IsValid := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [S_flip, G_flip, List.mem_append, List.mem_map, rungLEdges, rungREdges, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at he
      change e.1 < S.graph.n + 32 ∧ e.2 < S.graph.n + 32
      rcases he with (⟨k, _, rfl⟩ | ⟨j, rfl | rfl⟩) | ⟨j, rfl | rfl⟩
      · have hv := hS.1 _ (List.getElem_mem k.2)
        simp only [Graph.edge]; exact ⟨by omega, by omega⟩
      · exact ⟨by have := hvL_lt ⟨15 - j.1, by omega⟩; omega, by omega⟩
      · exact ⟨by omega, by have := huL_lt ⟨15 - j.1, by omega⟩; omega⟩
      · exact ⟨by have := huR_lt ⟨15 - j.1, by omega⟩; omega, by omega⟩
      · exact ⟨by omega, by have := hvR_lt ⟨15 - j.1, by omega⟩; omega⟩
    · have hcc : ∀ (a b : ℕ) (l : List ℕ) (x : ℕ), List.count x (a :: b :: l) = List.count x [a] + List.count x (b :: l) := fun a b l x => by
        simp only [List.count_cons, List.count_nil, Nat.zero_add]; omega
      have hperm : (sites_flip ++ ([ctx.vXL, ctx.vXR, ctx.vYR, ctx.vYL] ++ ctx.inG0X ++ ctx.inG0Y ++
          ctx.inXL ++ ctx.inXR ++ ctx.inYR ++ ctx.inYL)).Perm
          ([ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL, ctx.vXL, ctx.vXR, ctx.vYR, ctx.vYL] ++
            ctx.inX ++ ctx.inY ++ ctx.inG0X ++ ctx.inG0Y ++ ctx.inXL ++ ctx.inXR ++ ctx.inYR ++ ctx.inYL) := by
        rw [List.perm_iff_count]; intro x; dsimp only [sites_flip]
        simp only [List.count_append, hcc, List.count_nil]; omega
      exact (List.nodup_append.mp (hperm.nodup_iff.mpr ctx.hall_nodup)).1
    · intro v hv
      have hnd : tr.M_tr.IsNode v := by
        obtain ⟨r0, _, pos, _, _, hlab⟩ := tr.hf_out_app
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        exact ⟨_, hlab ⟨k, hk⟩⟩
      have hvR := hR.2.2.1 v (cc_Mtr_isNode_imp_R tr hnd)
      change v < S.graph.n + 32; omega
  exact ⟨⟨PX_orig, PY_orig, fun _ => rfl, fun _ => rfl, hPX_inRecX, hPY_inRecY,
    keptList, hkept_nd, hkept_mem, S_flip, hS_flip, rfl, hG_m, rfl,
    hG_edge_base, hG_edge_rungL1, hG_edge_rungL2, hG_edge_rungR1, hG_edge_rungR2,
    huL_lt, huR_lt, hvL_lt, hvR_lt⟩⟩

/-- Terminal nodup and rung endpoint distinctness for `c_center` and the 32 ladder rungs. -/
private lemma cc_flipRend_ports_nd {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx) :
    ([ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse).Nodup ∧
    (∀ m : Fin 16, dY.vL m ≠ dX.uL m) ∧
    (∀ m : Fin 16, dX.uR m ≠ dY.vR m) := by
  have hcc : ∀ (a b : ℕ) (l : List ℕ) (x : ℕ), List.count x (a :: b :: l) = List.count x [a] + List.count x (b :: l) := fun a b l x => by
    simp only [List.count_cons, List.count_nil, Nat.zero_add]; omega
  refine ⟨?_, ?_, ?_⟩
  · have hperm : (([ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse) ++
        ([ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL] ++ ctx.inX ++ ctx.inY ++
        ctx.inXL ++ ctx.inXR ++ ctx.inYR ++ ctx.inYL)).Perm
        ([ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL, ctx.vXL, ctx.vXR, ctx.vYR, ctx.vYL] ++
          ctx.inX ++ ctx.inY ++ ctx.inG0X ++ ctx.inG0Y ++ ctx.inXL ++ ctx.inXR ++ ctx.inYR ++ ctx.inYL) := by
      have hr1 : ([ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse).Perm
          ([ctx.vXL, ctx.vYL, ctx.vYR, ctx.vXR] ++ ctx.inG0Y ++ ctx.inG0X) := by
        refine (List.Perm.append_left _ (List.reverse_perm ctx.inG0X)).trans ?_
        refine (List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_left _ (List.reverse_perm ctx.inG0Y)))).trans ?_
        rw [List.perm_iff_count]; intro x; simp only [List.count_append, hcc, List.count_nil]; omega
      refine (hr1.append_right _).trans ?_
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, hcc, List.count_nil]; omega
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr ctx.hall_nodup)).1
  · intro m h
    have hperm : (ctx.inYL ++ ctx.inXL ++ ([ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL, ctx.vXL, ctx.vXR, ctx.vYR, ctx.vYL] ++
        ctx.inX ++ ctx.inY ++ ctx.inG0X ++ ctx.inG0Y ++ ctx.inXR ++ ctx.inYR)).Perm
        ([ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL, ctx.vXL, ctx.vXR, ctx.vYR, ctx.vYL] ++
          ctx.inX ++ ctx.inY ++ ctx.inG0X ++ ctx.inG0Y ++ ctx.inXL ++ ctx.inXR ++ ctx.inYR ++ ctx.inYL) := by
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, hcc, List.count_nil]; omega
    have hnd := (List.nodup_append.mp (hperm.nodup_iff.mpr ctx.hall_nodup)).1
    exact (List.nodup_append.mp hnd).2.2 _ (dY.hvL_mem m) _ (dX.huL_mem m) h
  · intro m h
    have hperm : (ctx.inXR ++ ctx.inYR ++ ([ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL, ctx.vXL, ctx.vXR, ctx.vYR, ctx.vYL] ++
        ctx.inX ++ ctx.inY ++ ctx.inG0X ++ ctx.inG0Y ++ ctx.inXL ++ ctx.inYL)).Perm
        ([ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL, ctx.vXL, ctx.vXR, ctx.vYR, ctx.vYL] ++
          ctx.inX ++ ctx.inY ++ ctx.inG0X ++ ctx.inG0Y ++ ctx.inXL ++ ctx.inXR ++ ctx.inYR ++ ctx.inYL) := by
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, hcc, List.count_nil]; omega
    have hnd := (List.nodup_append.mp (hperm.nodup_iff.mpr ctx.hall_nodup)).1
    exact (List.nodup_append.mp hnd).2.2 _ (dX.huR_mem m) _ (dY.hvR_mem m) h

/-- Shared-vertex obligation of `R_flip.IsRendition S_flip`: any vertex belonging to two distinct
cells of `R_flip` is a node of `tr.M_tr`. -/
private lemma cc_flipR_shared_vert {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} (tr : FlipTracedMapData hs18 fm)
    (ordList : List (FlipOrdIdx ctx)) (hord_nd : ordList.Nodup)
    (c_center : Cell) (mkOrdCell : FlipOrdIdx ctx → Cell) (R_flip : Rendition)
    (hcells_len : R_flip.cells.length = ordList.length + 1)
    (hcells_zero : R_flip.cells[0]'(by rw [hcells_len]; omega) = c_center)
    (hcells_succ : ∀ (p : Fin ordList.length),
      R_flip.cells[p.1 + 1]'(by rw [hcells_len]; omega) = mkOrdCell (ordList[p.1]'p.2))
    (hctr_nn_prop : ∀ v, v ∈ c_center.verts → ¬ tr.M_tr.IsNode v →
      v < S.graph.n ∧ ∀ i, (inRecX ctx i ∨ inRecY ctx i) → v ∉ R.cells[i].verts)
    (hmk_verts_X : ∀ i hi, (mkOrdCell (.inX i hi)).verts = R.cells[i].verts)
    (hmk_verts_Y : ∀ i hi, (mkOrdCell (.inY i hi)).verts = R.cells[i].verts)
    (hmk_ports_L : ∀ j : Fin 16, (mkOrdCell (.rungL j)).ports = [dY.vL ⟨15 - j.1, by omega⟩, dX.uL ⟨15 - j.1, by omega⟩])
    (hmk_verts_L : ∀ j : Fin 16, (mkOrdCell (.rungL j)).verts = [dY.vL ⟨15 - j.1, by omega⟩, S.graph.n + (15 - j.1), dX.uL ⟨15 - j.1, by omega⟩])
    (hmk_ports_R : ∀ j : Fin 16, (mkOrdCell (.rungR j)).ports = [dX.uR ⟨15 - j.1, by omega⟩, dY.vR ⟨15 - j.1, by omega⟩])
    (hmk_verts_R : ∀ j : Fin 16, (mkOrdCell (.rungR j)).verts = [dX.uR ⟨15 - j.1, by omega⟩, S.graph.n + 16 + (15 - j.1), dY.vR ⟨15 - j.1, by omega⟩])
    (hord_port_node : ∀ (idx : FlipOrdIdx ctx) (p : ℕ), p ∈ (mkOrdCell idx).ports → tr.M_tr.IsNode p) :
    ∀ {a b : Fin R_flip.cells.length}, a ≠ b → ∀ v, v ∈ R_flip.cells[a].verts → v ∈ R_flip.cells[b].verts → tr.M_tr.IsNode v := by
  intro a b hab v hva hvb
  rcases a with ⟨a, ha_lt⟩; rcases b with ⟨b, hb_lt⟩
  have hne : a ≠ b := fun h => hab (Fin.ext h)
  simp only [Fin.getElem_fin] at hva hvb
  have hnon_node_ord : ∀ (idx : FlipOrdIdx ctx), v ∈ (mkOrdCell idx).verts → ¬ tr.M_tr.IsNode v →
      (∃ i hi, idx = .inX i hi ∧ v ∈ R.cells[i].verts) ∨
      (∃ i hi, idx = .inY i hi ∧ v ∈ R.cells[i].verts) ∨
      (∃ j : Fin 16, idx = .rungL j ∧ v = S.graph.n + (15 - j.1)) ∨
      (∃ j : Fin 16, idx = .rungR j ∧ v = S.graph.n + 16 + (15 - j.1)) := fun idx hv_idx hnn => by
    cases idx with
    | inX i hi => exact Or.inl ⟨i, hi, rfl, (hmk_verts_X i hi) ▸ hv_idx⟩
    | inY i hi => exact Or.inr (Or.inl ⟨i, hi, rfl, (hmk_verts_Y i hi) ▸ hv_idx⟩)
    | rungL j =>
      rw [hmk_verts_L] at hv_idx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_idx
      rcases hv_idx with rfl | rfl | rfl
      · exact (hnn (hord_port_node (.rungL j) _ (by rw [hmk_ports_L]; exact List.mem_cons_self))).elim
      · exact Or.inr (Or.inr (Or.inl ⟨j, rfl, rfl⟩))
      · exact (hnn (hord_port_node (.rungL j) _ (by rw [hmk_ports_L]; exact List.mem_cons_of_mem _ List.mem_cons_self))).elim
    | rungR j =>
      rw [hmk_verts_R] at hv_idx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_idx
      rcases hv_idx with rfl | rfl | rfl
      · exact (hnn (hord_port_node (.rungR j) _ (by rw [hmk_ports_R]; exact List.mem_cons_self))).elim
      · exact Or.inr (Or.inr (Or.inr ⟨j, rfl, rfl⟩))
      · exact (hnn (hord_port_node (.rungR j) _ (by rw [hmk_ports_R]; exact List.mem_cons_of_mem _ List.mem_cons_self))).elim
  by_contra hnn
  cases a with
  | zero =>
    cases b with
    | zero => exact hne rfl
    | succ b' =>
      have hb' : b' < ordList.length := by omega
      have h0 := hctr_nn_prop v (hcells_zero ▸ hva) hnn
      have h1 : v ∈ (mkOrdCell (ordList[b']'hb')).verts := (hcells_succ ⟨b', hb'⟩) ▸ hvb
      rcases hnon_node_ord _ h1 hnn with ⟨i, hi, _, hvi⟩ | ⟨i, hi, _, hvi⟩ | ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · exact h0.2 i (Or.inl hi) hvi
      · exact h0.2 i (Or.inr hi) hvi
      · omega
      · omega
  | succ a' =>
    have ha' : a' < ordList.length := by omega
    have h1 : v ∈ (mkOrdCell (ordList[a']'ha')).verts := (hcells_succ ⟨a', ha'⟩) ▸ hva
    cases b with
    | zero =>
      have h0 := hctr_nn_prop v (hcells_zero ▸ hvb) hnn
      rcases hnon_node_ord _ h1 hnn with ⟨i, hi, _, hvi⟩ | ⟨i, hi, _, hvi⟩ | ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · exact h0.2 i (Or.inl hi) hvi
      · exact h0.2 i (Or.inr hi) hvi
      · omega
      · omega
    | succ b' =>
      have hb' : b' < ordList.length := by omega
      have h2 : v ∈ (mkOrdCell (ordList[b']'hb')).verts := (hcells_succ ⟨b', hb'⟩) ▸ hvb
      have hne_idx : ordList[a']'ha' ≠ ordList[b']'hb' := fun h =>
        hne (congrArg Nat.succ ((hord_nd.getElem_inj_iff).mp h))
      rcases hnon_node_ord _ h1 hnn with ⟨i1, hi1, ho1, hv1⟩ | ⟨i1, hi1, ho1, hv1⟩ | ⟨j1, ho1, rfl⟩ | ⟨j1, ho1, rfl⟩ <;>
      rcases hnon_node_ord _ h2 hnn with ⟨i2, hi2, ho2, hv2⟩ | ⟨i2, hi2, ho2, hv2⟩ | ⟨j2, ho2, heq⟩ | ⟨j2, ho2, heq⟩
      · have hine : i1 ≠ i2 := fun h => hne_idx (by rw [ho1, ho2]; subst h; rfl)
        have hndR := hR.shared_vert_is_node hine hv1 hv2
        exact hnn ((tr.hnode_iff v).mpr ((fm.hnode_iff v).mpr (Or.inl (cc_inRecX_port_isNode hCyl ctx hi1
          (hR.node_in_cell_is_port (List.getElem_mem i1.2) hv1 hndR)))))
      · exact cc_inRecX_inRecY_verts_disj hCyl ctx hi1 hi2 hv1 hv2
      · have := (hR.cell_props (List.getElem_mem i1.2)).2.2.1 _ hv1; omega
      · have := (hR.cell_props (List.getElem_mem i1.2)).2.2.1 _ hv1; omega
      · exact cc_inRecX_inRecY_verts_disj hCyl ctx hi2 hi1 hv2 hv1
      · have hine : i1 ≠ i2 := fun h => hne_idx (by rw [ho1, ho2]; subst h; rfl)
        have hndR := hR.shared_vert_is_node hine hv1 hv2
        exact hnn ((tr.hnode_iff v).mpr ((fm.hnode_iff v).mpr (Or.inr (cc_inRecY_port_isNode hCyl ctx hi1
          (hR.node_in_cell_is_port (List.getElem_mem i1.2) hv1 hndR)))))
      · have := (hR.cell_props (List.getElem_mem i1.2)).2.2.1 _ hv1; omega
      · have := (hR.cell_props (List.getElem_mem i1.2)).2.2.1 _ hv1; omega
      · have := (hR.cell_props (List.getElem_mem i2.2)).2.2.1 _ hv2; omega
      · have := (hR.cell_props (List.getElem_mem i2.2)).2.2.1 _ hv2; omega
      · exact hne_idx (by rw [ho1, ho2]; congr 1; apply Fin.ext; have := j1.2; have := j2.2; omega)
      · have := j1.2; have := j2.2; omega
      · have := (hR.cell_props (List.getElem_mem i2.2)).2.2.1 _ hv2; omega
      · have := (hR.cell_props (List.getElem_mem i2.2)).2.2.1 _ hv2; omega
      · have := j1.2; have := j2.2; omega
      · exact hne_idx (by rw [ho1, ho2]; congr 1; apply Fin.ext; have := j1.2; have := j2.2; omega)

/-- Transparent local copy of `cc_cellRef_of_ports_eq` (definitional `faceA`/`faceB`/`chord`). -/
private def cc_localCellRef {M : NodeMap} {c₁ c₂ : Cell} (hp : c₁.ports = c₂.ports)
    (ref : CellRefinement M c₁) : CellRefinement M c₂ where
  faceA := ref.faceA
  faceB := ref.faceB
  chord := ref.chord
  faceB_eq_of_ne_two h := ref.faceB_eq_of_ne_two (hp.symm ▸ h)
  faceA_ne_faceB_of_two h := ref.faceA_ne_faceB_of_two (hp.symm ▸ h)
  port_in_faceA p h := ref.port_in_faceA p (hp ▸ h)
  port_in_faceB p h := ref.port_in_faceB p (hp ▸ h)
  chord_lab a ha b hb hne := ref.chord_lab a (hp ▸ ha) b (hp ▸ hb) hne
  chord_t0 a ha b hb hne := ref.chord_t0 a (hp ▸ ha) b (hp ▸ hb) hne
  chord_sameFace_faceA a ha b hb hne := ref.chord_sameFace_faceA a (hp ▸ ha) b (hp ▸ hb) hne
  chord_t2_faceB_of_two h a ha b hb hne := ref.chord_t2_faceB_of_two (hp.symm ▸ h) a (hp ▸ ha) b (hp ▸ hb) hne
  chord_sameEdge_iff a ha b hb hne a' ha' b' hb' hne' :=
    ref.chord_sameEdge_iff a (hp ▸ ha) b (hp ▸ hb) hne a' (hp ▸ ha') b' (hp ▸ hb') hne'
  tri_boundary h z hz := by
    obtain ⟨a, ha, b, hb, hne, hse⟩ := ref.tri_boundary (hp.symm ▸ h) z hz
    exact ⟨a, hp ▸ ha, b, hp ▸ hb, hne, hse⟩
  tri_t2_ne h a ha b hb hne := ref.tri_t2_ne (hp.symm ▸ h) a (hp ▸ ha) b (hp ▸ hb) hne

/-- Standalone unique-edge-ownership proof for `R_flip.IsRendition S_flip`. -/
private lemma cc_flipR_edge_unique {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (keptList : List (Fin S.graph.m))
    (ordList : List (FlipOrdIdx ctx)) (hord_nd : ordList.Nodup)
    (hord_ex : ∀ idx : FlipOrdIdx ctx, ∃ p : Fin ordList.length, ordList[p.1]'p.2 = idx)
    (R_flip : Rendition)
    (hcells_len : R_flip.cells.length = ordList.length + 1)
    {e : ℕ} (he : e < keptList.length + 64)
    (hctr_edge_iff : e ∈ (R_flip.cells[0]'(by rw [hcells_len]; omega)).edges ↔
      ∃ hk : e < keptList.length, ¬ inRecX ctx (Rendition.cellOfEdge hR (keptList[e]'hk).2) ∧
        ¬ inRecY ctx (Rendition.cellOfEdge hR (keptList[e]'hk).2))
    (hord_edge_iff : ∀ (p : Fin ordList.length),
      e ∈ (R_flip.cells[p.1 + 1]'(by rw [hcells_len]; omega)).edges ↔
        match ordList[p.1]'p.2 with
        | .inX i _ => ∃ hk : e < keptList.length, Rendition.cellOfEdge hR (keptList[e]'hk).2 = i
        | .inY i _ => ∃ hk : e < keptList.length, Rendition.cellOfEdge hR (keptList[e]'hk).2 = i
        | .rungL j => e = keptList.length + 2 * j.1 ∨ e = keptList.length + 2 * j.1 + 1
        | .rungR j => e = keptList.length + 32 + 2 * j.1 ∨ e = keptList.length + 32 + 2 * j.1 + 1) :
    ∃! i : Fin R_flip.cells.length, e ∈ R_flip.cells[i].edges := by
  let E_base := keptList.length
  by_cases heB : e < E_base
  · let ci := Rendition.cellOfEdge hR (keptList[e]'heB).2
    by_cases hX : inRecX ctx ci
    · obtain ⟨p, hgp⟩ := hord_ex (.inX ci hX)
      refine ⟨⟨p.1 + 1, by rw [hcells_len]; omega⟩, (hord_edge_iff p).mpr (by rw [hgp]; exact ⟨heB, rfl⟩), ?_⟩
      rintro ⟨q, hq⟩ hqe; simp only [Fin.getElem_fin] at hqe
      cases q with
      | zero => exact ((hctr_edge_iff.mp hqe).2.1 hX).elim
      | succ q' =>
        have hq' : q' < ordList.length := by omega
        have h1 := (hord_edge_iff ⟨q', hq'⟩).mp hqe
        have hidx_eq : ordList[q']'hq' = .inX ci hX := by
          cases ho : ordList[q']'hq' with
          | inX i' hi' => rw [ho] at h1; obtain ⟨_, hci⟩ := h1; subst hci; rfl
          | inY i' hi' => rw [ho] at h1; obtain ⟨_, hci⟩ := h1; change ci = i' at hci; exact (inRecX_disj_inRecY ctx hX (hci.symm ▸ hi')).elim
          | rungL j => rw [ho] at h1; omega
          | rungR j => rw [ho] at h1; omega
        exact Fin.ext (congrArg Nat.succ ((hord_nd.getElem_inj_iff).mp (hidx_eq.trans hgp.symm)))
    · by_cases hY : inRecY ctx ci
      · obtain ⟨p, hgp⟩ := hord_ex (.inY ci hY)
        refine ⟨⟨p.1 + 1, by rw [hcells_len]; omega⟩, (hord_edge_iff p).mpr (by rw [hgp]; exact ⟨heB, rfl⟩), ?_⟩
        rintro ⟨q, hq⟩ hqe; simp only [Fin.getElem_fin] at hqe
        cases q with
        | zero => exact ((hctr_edge_iff.mp hqe).2.2 hY).elim
        | succ q' =>
          have hq' : q' < ordList.length := by omega
          have h1 := (hord_edge_iff ⟨q', hq'⟩).mp hqe
          have hidx_eq : ordList[q']'hq' = .inY ci hY := by
            cases ho : ordList[q']'hq' with
            | inX i' hi' => rw [ho] at h1; obtain ⟨_, hci⟩ := h1; change ci = i' at hci; exact (inRecX_disj_inRecY ctx (hci.symm ▸ hi') hY).elim
            | inY i' hi' => rw [ho] at h1; obtain ⟨_, hci⟩ := h1; subst hci; rfl
            | rungL j => rw [ho] at h1; omega
            | rungR j => rw [ho] at h1; omega
          exact Fin.ext (congrArg Nat.succ ((hord_nd.getElem_inj_iff).mp (hidx_eq.trans hgp.symm)))
      · refine ⟨⟨0, by rw [hcells_len]; omega⟩, hctr_edge_iff.mpr ⟨heB, hX, hY⟩, ?_⟩
        rintro ⟨q, hq⟩ hqe; simp only [Fin.getElem_fin] at hqe
        cases q with
        | zero => rfl
        | succ q' =>
          have hq' : q' < ordList.length := by omega
          have h1 := (hord_edge_iff ⟨q', hq'⟩).mp hqe
          cases ho : ordList[q']'hq' with
          | inX i' hi' => rw [ho] at h1; obtain ⟨_, hci⟩ := h1; change ci = i' at hci; exact (hX (hci.symm ▸ hi')).elim
          | inY i' hi' => rw [ho] at h1; obtain ⟨_, hci⟩ := h1; change ci = i' at hci; exact (hY (hci.symm ▸ hi')).elim
          | rungL j => rw [ho] at h1; omega
          | rungR j => rw [ho] at h1; omega
  · by_cases heL : e < E_base + 32
    · let j : Fin 16 := ⟨(e - E_base) / 2, by omega⟩
      obtain ⟨p, hgp⟩ := hord_ex (.rungL j)
      refine ⟨⟨p.1 + 1, by rw [hcells_len]; omega⟩,
        (hord_edge_iff p).mpr (by rw [hgp]; dsimp only [j]; omega), ?_⟩
      rintro ⟨q, hq⟩ hqe; simp only [Fin.getElem_fin] at hqe
      cases q with
      | zero => exact (heB (hctr_edge_iff.mp hqe).1).elim
      | succ q' =>
        have hq' : q' < ordList.length := by omega
        have h1 := (hord_edge_iff ⟨q', hq'⟩).mp hqe
        have hidx_eq : ordList[q']'hq' = .rungL j := by
          cases ho : ordList[q']'hq' with
          | inX _ _ => rw [ho] at h1; exact (heB h1.1).elim
          | inY _ _ => rw [ho] at h1; exact (heB h1.1).elim
          | rungL j' => rw [ho] at h1; congr 1; apply Fin.ext; dsimp only [j]; omega
          | rungR j' => rw [ho] at h1; omega
        exact Fin.ext (congrArg Nat.succ ((hord_nd.getElem_inj_iff).mp (hidx_eq.trans hgp.symm)))
    · let j : Fin 16 := ⟨(e - (E_base + 32)) / 2, by omega⟩
      obtain ⟨p, hgp⟩ := hord_ex (.rungR j)
      refine ⟨⟨p.1 + 1, by rw [hcells_len]; omega⟩,
        (hord_edge_iff p).mpr (by rw [hgp]; dsimp only [j]; omega), ?_⟩
      rintro ⟨q, hq⟩ hqe; simp only [Fin.getElem_fin] at hqe
      cases q with
      | zero => exact (heB (hctr_edge_iff.mp hqe).1).elim
      | succ q' =>
        have hq' : q' < ordList.length := by omega
        have h1 := (hord_edge_iff ⟨q', hq'⟩).mp hqe
        have hidx_eq : ordList[q']'hq' = .rungR j := by
          cases ho : ordList[q']'hq' with
          | inX _ _ => rw [ho] at h1; exact (heB h1.1).elim
          | inY _ _ => rw [ho] at h1; exact (heB h1.1).elim
          | rungL j' => rw [ho] at h1; have := j'.2; omega
          | rungR j' => rw [ho] at h1; congr 1; apply Fin.ext; dsimp only [j]; omega
        exact Fin.ext (congrArg Nat.succ ((hord_nd.getElem_inj_iff).mp (hidx_eq.trans hgp.symm)))

/-- Intermediate rendition-only package keeping `cells` and `ordList` abstract when building `T_flip`. -/
private structure FlipRendOnlyPkg {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    (Z : Finset ℕ) {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (Q : Transaction)
    (ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx)
    (fm : FlipMapData hs18 ctx dX dY) (tr : FlipTracedMapData hs18 fm)
    (soc : FlipSocPkg hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr) where
  ordList : List (FlipOrdIdx ctx)
  hord_nd : ordList.Nodup
  hord_all : ∀ idx : FlipOrdIdx ctx, idx ∈ ordList
  cells : List Cell
  hR_flip : (Rendition.mk tr.M_tr tr.f_out_tr.1 cells 0).IsRendition soc.S_flip
  hCyl_flip : (Rendition.mk tr.M_tr tr.f_out_tr.1 cells 0).IsCylindrical
  hR_cells_len : cells.length = ordList.length + 1
  hR_cell0_ports : (cells[0]'(by rw [hR_cells_len]; omega)).ports =
    [ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse
  hR_cell_ord_ports : ∀ (p : Fin ordList.length),
    (cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).ports = (ordList[p.1]'p.2).ports dX dY
  hR_cell_ord_verts_X : ∀ (p : Fin ordList.length) (i : Fin R.cells.length) (hi : inRecX ctx i),
    ordList[p.1]'p.2 = .inX i hi → (cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).verts = R.cells[i].verts
  hR_cell_ord_verts_Y : ∀ (p : Fin ordList.length) (i : Fin R.cells.length) (hi : inRecY ctx i),
    ordList[p.1]'p.2 = .inY i hi → (cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).verts = R.cells[i].verts
  hR_cell0_edges : ∀ (e : ℕ), e ∈ (cells[0]'(by rw [hR_cells_len]; omega)).edges ↔
    ∃ (k : ℕ) (hk : k < soc.keptList.length), e = k ∧
      ¬ inRecX ctx (Rendition.cellOfEdge hR (soc.keptList[k]'hk).2) ∧
      ¬ inRecY ctx (Rendition.cellOfEdge hR (soc.keptList[k]'hk).2)
  hR_cell_ord_edges_X : ∀ (p : Fin ordList.length) (i : Fin R.cells.length) (hi : inRecX ctx i),
    ordList[p.1]'p.2 = .inX i hi → ∀ (e : ℕ), e ∈ (cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).edges ↔
      ∃ (k : ℕ) (hk : k < soc.keptList.length), e = k ∧ Rendition.cellOfEdge hR (soc.keptList[k]'hk).2 = i
  hR_cell_ord_edges_Y : ∀ (p : Fin ordList.length) (i : Fin R.cells.length) (hi : inRecY ctx i),
    ordList[p.1]'p.2 = .inY i hi → ∀ (e : ℕ), e ∈ (cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).edges ↔
      ∃ (k : ℕ) (hk : k < soc.keptList.length), e = k ∧ Rendition.cellOfEdge hR (soc.keptList[k]'hk).2 = i
  hR_cell_ord_edges_L : ∀ (p : Fin ordList.length) (j : Fin 16),
    ordList[p.1]'p.2 = .rungL j →
    (cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).edges = [soc.keptList.length + 2 * j.1, soc.keptList.length + 2 * j.1 + 1]
  hR_cell_ord_edges_R : ∀ (p : Fin ordList.length) (j : Fin 16),
    ordList[p.1]'p.2 = .rungR j →
    (cells[p.1 + 1]'(by rw [hR_cells_len]; omega)).edges = [soc.keptList.length + 32 + 2 * j.1, soc.keptList.length + 32 + 2 * j.1 + 1]

/-- Step 1b-i of `cc_build_flipNest`: build `R_flip` (cells + rendition + cylindrical) from `FlipSocPkg`. -/
private theorem cc_build_flipRendOnly {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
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
    (hQ_cc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    {ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} {tr : FlipTracedMapData hs18 fm}
    (soc : FlipSocPkg hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr) :
    Nonempty (FlipRendOnlyPkg hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr soc) := by
  classical
  let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
  let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
  let PX_orig := soc.PX_orig; let PY_orig := soc.PY_orig
  let keptList := soc.keptList; let E_base := keptList.length
  let S_flip := soc.S_flip
  have hkept_nd := soc.hkept_nd; have hkept_mem := soc.hkept_mem
  have hPX_inRecX := soc.hPX_inRecX; have hPY_inRecY := soc.hPY_inRecY
  have hS_flip := soc.hS_flip
  have hG_n : S_flip.graph.n = S.graph.n + 32 := soc.hG_n
  have hG_m : S_flip.graph.m = E_base + 64 := soc.hG_m
  have hG_edge_base := soc.hG_edge_base
  have hG_edge_rungL1 := soc.hG_edge_rungL1; have hG_edge_rungL2 := soc.hG_edge_rungL2
  have hG_edge_rungR1 := soc.hG_edge_rungR1; have hG_edge_rungR2 := soc.hG_edge_rungR2
  have huL_lt := soc.huL_lt; have huR_lt := soc.huR_lt
  have hvL_lt := soc.hvL_lt; have hvR_lt := soc.hvR_lt
  -- Enumerate non-vortex cells `ordList : List (FlipOrdIdx ctx)`:
  let inXIdxs : List (Fin R.cells.length) := (List.finRange R.cells.length).filter (fun i => decide (inRecX ctx i))
  let inYIdxs : List (Fin R.cells.length) := (List.finRange R.cells.length).filter (fun i => decide (inRecY ctx i))
  have hinX_nd : inXIdxs.Nodup := (List.nodup_finRange _).filter _
  have hinY_nd : inYIdxs.Nodup := (List.nodup_finRange _).filter _
  let ordX : List (FlipOrdIdx ctx) := inXIdxs.attach.map fun ⟨i, hi⟩ => .inX i (by simp [inXIdxs] at hi; exact hi)
  let ordY : List (FlipOrdIdx ctx) := inYIdxs.attach.map fun ⟨i, hi⟩ => .inY i (by simp [inYIdxs] at hi; exact hi)
  let ordL : List (FlipOrdIdx ctx) := (List.finRange 16).map .rungL
  let ordR : List (FlipOrdIdx ctx) := (List.finRange 16).map .rungR
  let ordList : List (FlipOrdIdx ctx) := ordX ++ ordY ++ ordL ++ ordR
  have hord_nd : ordList.Nodup := by
    have hndX : ordX.Nodup := List.Nodup.map (fun ⟨a, _⟩ ⟨b, _⟩ h => by injection h with h'; exact Subtype.ext h')
      (List.nodup_attach.mpr hinX_nd)
    have hndY : ordY.Nodup := List.Nodup.map (fun ⟨a, _⟩ ⟨b, _⟩ h => by injection h with h'; exact Subtype.ext h')
      (List.nodup_attach.mpr hinY_nd)
    have hndL : ordL.Nodup := List.Nodup.map (fun _ _ h => by injection h) (List.nodup_finRange 16)
    have hndR : ordR.Nodup := List.Nodup.map (fun _ _ h => by injection h) (List.nodup_finRange 16)
    simp only [ordList, List.nodup_append]
    refine ⟨⟨⟨hndX, hndY, ?_⟩, hndL, ?_⟩, hndR, ?_⟩
    · intro a ha b hb; simp only [ordX, ordY, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ha hb
      rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, rfl⟩; simp
    · intro a ha b hb; simp only [ordX, ordY, ordL, List.mem_append, List.mem_map, List.mem_attach,
        List.mem_finRange, true_and, Subtype.exists] at ha hb
      rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hb with ⟨_, rfl⟩ <;> simp
    · intro a ha b hb; simp only [ordX, ordY, ordL, ordR, List.mem_append, List.mem_map, List.mem_attach,
        List.mem_finRange, true_and, Subtype.exists] at ha hb
      rcases ha with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, rfl⟩ <;> rcases hb with ⟨_, rfl⟩ <;> simp
  have hord_all : ∀ idx : FlipOrdIdx ctx, idx ∈ ordList := fun idx => by
    cases idx with
    | inX i hi =>
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      exact List.mem_map.mpr ⟨⟨i, by simp [inXIdxs, hi]⟩, List.mem_attach _ _, rfl⟩
    | inY i hi =>
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨⟨i, by simp [inYIdxs, hi]⟩, List.mem_attach _ _, rfl⟩
    | rungL j =>
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    | rungR j =>
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  -- Build `c_center` and `mkOrdCell`:
  let ctrPorts : List ℕ := [ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse
  let ctrVerts : List ℕ := ctrPorts ++
    (List.range S.graph.n).filter (fun v => decide (¬ tr.M_tr.IsNode v ∧
      ∀ i : Fin R.cells.length, (inRecX ctx i ∨ inRecY ctx i) → v ∉ R.cells[i].verts))
  let ctrEdges : List ℕ :=
    ((List.finRange E_base).filter (fun k => decide (¬ inRecX ctx (Rendition.cellOfEdge hR (keptList[k.1]'k.2).2) ∧
      ¬ inRecY ctx (Rendition.cellOfEdge hR (keptList[k.1]'k.2).2)))).map Fin.val
  let c_center : Cell := ⟨ctrPorts, ctrVerts, ctrEdges, tr.f_ctr_tr.1⟩
  let mkOrdCell (idx : FlipOrdIdx ctx) : Cell :=
    match idx with
    | .inX i hi =>
      ⟨R.cells[i].ports, R.cells[i].verts,
        ((List.finRange E_base).filter (fun k => decide (Rendition.cellOfEdge hR (keptList[k.1]'k.2).2 = i))).map Fin.val,
        (tr.ref (.inX i hi)).faceA.1⟩
    | .inY i hi =>
      ⟨R.cells[i].ports, R.cells[i].verts,
        ((List.finRange E_base).filter (fun k => decide (Rendition.cellOfEdge hR (keptList[k.1]'k.2).2 = i))).map Fin.val,
        (tr.ref (.inY i hi)).faceA.1⟩
    | .rungL j =>
      let mj : Fin 16 := ⟨15 - j.1, by omega⟩
      ⟨[dY.vL mj, dX.uL mj], [dY.vL mj, S.graph.n + mj.1, dX.uL mj],
        [E_base + 2 * j.1, E_base + 2 * j.1 + 1], (tr.ref (.rungL j)).faceA.1⟩
    | .rungR j =>
      let mj : Fin 16 := ⟨15 - j.1, by omega⟩
      ⟨[dX.uR mj, dY.vR mj], [dX.uR mj, S.graph.n + 16 + mj.1, dY.vR mj],
        [E_base + 32 + 2 * j.1, E_base + 32 + 2 * j.1 + 1], (tr.ref (.rungR j)).faceA.1⟩
  let R_flip : Rendition := ⟨tr.M_tr, tr.f_out_tr.1, c_center :: ordList.map mkOrdCell, 0⟩
  have hmk_ports : ∀ idx : FlipOrdIdx ctx, (mkOrdCell idx).ports = idx.ports dX dY := fun idx => by
    cases idx <;> rfl
  have hmk_face : ∀ idx : FlipOrdIdx ctx, (mkOrdCell idx).face = (tr.ref idx).faceA.1 := fun idx => by
    cases idx <;> rfl
  have hmk_ports_L : ∀ j : Fin 16, (mkOrdCell (.rungL j)).ports = [dY.vL ⟨15 - j.1, by omega⟩, dX.uL ⟨15 - j.1, by omega⟩] := fun _ => rfl
  have hmk_verts_L : ∀ j : Fin 16, (mkOrdCell (.rungL j)).verts = [dY.vL ⟨15 - j.1, by omega⟩, S.graph.n + (15 - j.1), dX.uL ⟨15 - j.1, by omega⟩] := fun _ => rfl
  have hmk_edges_L : ∀ j : Fin 16, (mkOrdCell (.rungL j)).edges = [E_base + 2 * j.1, E_base + 2 * j.1 + 1] := fun _ => rfl
  have hmk_ports_R : ∀ j : Fin 16, (mkOrdCell (.rungR j)).ports = [dX.uR ⟨15 - j.1, by omega⟩, dY.vR ⟨15 - j.1, by omega⟩] := fun _ => rfl
  have hmk_verts_R : ∀ j : Fin 16, (mkOrdCell (.rungR j)).verts = [dX.uR ⟨15 - j.1, by omega⟩, S.graph.n + 16 + (15 - j.1), dY.vR ⟨15 - j.1, by omega⟩] := fun _ => rfl
  have hmk_edges_R : ∀ j : Fin 16, (mkOrdCell (.rungR j)).edges = [E_base + 32 + 2 * j.1, E_base + 32 + 2 * j.1 + 1] := fun _ => rfl
  have hmk_edges_X : ∀ i hi, (mkOrdCell (.inX i hi)).edges =
      ((List.finRange E_base).filter (fun k => decide (Rendition.cellOfEdge hR (keptList[k.1]'k.2).2 = i))).map Fin.val := fun _ _ => rfl
  have hmk_edges_Y : ∀ i hi, (mkOrdCell (.inY i hi)).edges =
      ((List.finRange E_base).filter (fun k => decide (Rendition.cellOfEdge hR (keptList[k.1]'k.2).2 = i))).map Fin.val := fun _ _ => rfl
  obtain ⟨hctrPorts_nd, hrung_ne_L, hrung_ne_R⟩ := cc_flipRend_ports_nd ctx dX dY
  have hctrPorts_node : ∀ v ∈ ctrPorts, tr.M_tr.IsNode v := fun v hv => by
    obtain ⟨r0, _, pos, _, _, hlab⟩ := tr.hf_ctr_app
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨_, hlab ⟨k, hk⟩⟩
  have hord_port_node : ∀ (idx : FlipOrdIdx ctx) (p : ℕ), p ∈ (mkOrdCell idx).ports → tr.M_tr.IsNode p := fun idx p hp => by
    obtain ⟨z, _, hl⟩ := (tr.ref idx).port_in_faceA p ((hmk_ports idx) ▸ hp)
    exact ⟨z, hl⟩
  -- `c_center` edge-endpoint containment in `c_center.verts` (using `cc_Erem_props`!):
  have hErem := cc_Erem_props hS hCyl hs18 hP hZ_CI0 hpO_noZ hw' hsk_hi hclean hQ_len hQ_props hQ_cc hIso ctx
  have hctr_edge_ends : ∀ (e : ℕ), e ∈ c_center.edges →
      ∃ h : e < S_flip.graph.m, (S_flip.graph.edge ⟨e, h⟩).1 ∈ c_center.verts ∧ (S_flip.graph.edge ⟨e, h⟩).2 ∈ c_center.verts := by
    intro e he
    simp only [c_center, ctrEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
    obtain ⟨⟨k, hk⟩, ⟨hnX, hnY⟩, rfl⟩ := he
    refine ⟨by rw [hG_m]; omega, ?_⟩
    rw [hG_edge_base k hk]
    have hkeep := (hkept_mem _).mp (List.getElem_mem hk)
    have hstrip : cc_isStripEdge S Z Q XQ YQ (keptList[k]'hk) := by
      rcases hkeep with h | ⟨i, h | h⟩ | ⟨m, h | h⟩
      · exact h
      · exact (hnX (hPX_inRecX i _ h)).elim
      · exact (hnY (hPY_inRecY i _ h)).elim
      · exact (hnX (dX.hAX_edges_inRec m _ _ h)).elim
      · exact (hnY (dY.hAY_edges_inRec m _ _ h)).elim
    have hpt : ∀ v, (v = (S.graph.edge (keptList[k]'hk)).1 ∨ v = (S.graph.edge (keptList[k]'hk)).2) → v ∈ c_center.verts := by
      intro v hv
      have hv_lt : v < S.graph.n := by
        have hlt := hS.1 (S.graph.edge (keptList[k]'hk)) (List.getElem_mem (keptList[k]'hk).2)
        rcases hv with rfl | rfl <;> [exact hlt.1; exact hlt.2]
      by_cases hnd : tr.M_tr.IsNode v
      · apply List.mem_append_left
        rcases (fm.hnode_iff v).mp ((tr.hnode_iff v).mp hnd) with hX | hY
        · obtain ⟨z, hz, hl⟩ := (NodeMap.splitSide_isNode_iff ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle v).mp hX
          have hinG := (hErem _ hstrip hnX hnY v hv).1 ⟨z, hz, hl⟩
          simp [ctrPorts, hinG]
        · obtain ⟨z, hz, hl⟩ := (NodeMap.splitSide_isNode_iff ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle v).mp hY
          have hinG := (hErem _ hstrip hnX hnY v hv).2.1 ⟨z, hz, hl⟩
          simp [ctrPorts, hinG]
      · apply List.mem_append_right
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        refine ⟨hv_lt, hnd, fun i hi hv_ci => ?_⟩
        let j := Rendition.cellOfEdge hR (keptList[k]'hk).2
        have hne : i ≠ j := fun h => by subst h; rcases hi with hX | hY <;> [exact hnX hX; exact hnY hY]
        have hv_cj : v ∈ R.cells[j].verts := by
          obtain ⟨_, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem j.2) (Rendition.cellOfEdge_mem hR (keptList[k]'hk).2)
          rcases hv with rfl | rfl <;> assumption
        have hndR : R.map.IsNode v := hR.shared_vert_is_node hne hv_ci hv_cj
        have hp_ci : v ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) hv_ci hndR
        exact hnd ((tr.hnode_iff v).mpr ((fm.hnode_iff v).mpr
          (hi.elim (fun hX => Or.inl (cc_inRecX_port_isNode hCyl ctx hX hp_ci))
                   (fun hY => Or.inr (cc_inRecY_port_isNode hCyl ctx hY hp_ci)))))
    exact ⟨hpt _ (Or.inl rfl), hpt _ (Or.inr rfl)⟩
  -- Verify `R_flip.IsRendition S_flip`:
  have hcells_len : R_flip.cells.length = ordList.length + 1 := by
    dsimp only [R_flip]; rw [List.length_cons, List.length_map]
  have hcells_zero : R_flip.cells[0]'(by rw [hcells_len]; omega) = c_center := rfl
  have hcells_succ : ∀ (p : Fin ordList.length),
      R_flip.cells[p.1 + 1]'(by rw [hcells_len]; omega) = mkOrdCell (ordList[p.1]'p.2) := fun p => by
    dsimp only [R_flip]; rw [List.getElem_cons_succ, List.getElem_map]
  have hord_ex : ∀ idx : FlipOrdIdx ctx, ∃ p : Fin ordList.length, ordList[p.1]'p.2 = idx := fun idx =>
    let ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp (hord_all idx); ⟨⟨k, hk⟩, hgk⟩
  have hR_flip : R_flip.IsRendition S_flip := by
    refine ⟨tr.hMtr_val, tr.hMtr_chi, ?_, ⟨tr.f_out_tr.2, by rw [soc.hS_sites]; exact tr.hf_out_app⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Nodes `< G_flip.n`
      intro v hv; have := hR.2.2.1 v (cc_Mtr_isNode_imp_R tr hv); rw [hG_n]; omega
    · -- Per-cell properties
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc_ord
      · refine ⟨hctrPorts_nd, fun v hv => List.mem_append_left _ hv, ?_, tr.f_ctr_tr.2, tr.hf_ctr_app⟩
        intro v hv; simp only [c_center, ctrVerts, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
        rw [hG_n]
        rcases hv with h | ⟨hlt, _⟩
        · have := hR.2.2.1 v (cc_Mtr_isNode_imp_R tr (hctrPorts_node v h)); omega
        · omega
      · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc_ord
        cases idx with
        | inX i hi =>
          obtain ⟨hnd, hsub, hlt, _, _⟩ := hR.cell_props (List.getElem_mem i.2)
          refine ⟨hnd, hsub, fun v hv => by have := hlt v hv; rw [hG_n]; omega,
            (tr.ref (.inX i hi)).faceA.2, ?_⟩
          exact NodeMap.appearsAround_of_ports_le_three tr.hMtr_val (hCyl.2 i hi.1) hnd
            (fun p hp => let ⟨z, hz, hl⟩ := (tr.ref (.inX i hi)).port_in_faceA p hp; ⟨z, hz.symm, hl⟩)
        | inY i hi =>
          obtain ⟨hnd, hsub, hlt, _, _⟩ := hR.cell_props (List.getElem_mem i.2)
          refine ⟨hnd, hsub, fun v hv => by have := hlt v hv; rw [hG_n]; omega,
            (tr.ref (.inY i hi)).faceA.2, ?_⟩
          exact NodeMap.appearsAround_of_ports_le_three tr.hMtr_val (hCyl.2 i hi.1) hnd
            (fun p hp => let ⟨z, hz, hl⟩ := (tr.ref (.inY i hi)).port_in_faceA p hp; ⟨z, hz.symm, hl⟩)
        | rungL j =>
          have hnd : (mkOrdCell (.rungL j)).ports.Nodup := by
            rw [hmk_ports_L]; simp [hrung_ne_L ⟨15 - j.1, by omega⟩]
          refine ⟨hnd, fun v hv => ?_, fun v hv => ?_, (tr.ref (.rungL j)).faceA.2, ?_⟩
          · rw [hmk_ports_L] at hv; rw [hmk_verts_L]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
            rcases hv with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
          · rw [hmk_verts_L] at hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rw [hG_n]
            rcases hv with rfl | rfl | rfl
            · have := hvL_lt ⟨15 - j.1, by omega⟩; omega
            · omega
            · have := huL_lt ⟨15 - j.1, by omega⟩; omega
          · exact NodeMap.appearsAround_of_ports_le_three tr.hMtr_val (by rw [hmk_ports_L]; simp) hnd
              (fun p hp => let ⟨z, hz, hl⟩ := (tr.ref (.rungL j)).port_in_faceA p hp; ⟨z, hz.symm, hl⟩)
        | rungR j =>
          have hnd : (mkOrdCell (.rungR j)).ports.Nodup := by
            rw [hmk_ports_R]; simp [hrung_ne_R ⟨15 - j.1, by omega⟩]
          refine ⟨hnd, fun v hv => ?_, fun v hv => ?_, (tr.ref (.rungR j)).faceA.2, ?_⟩
          · rw [hmk_ports_R] at hv; rw [hmk_verts_R]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
            rcases hv with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
          · rw [hmk_verts_R] at hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rw [hG_n]
            rcases hv with rfl | rfl | rfl
            · have := huR_lt ⟨15 - j.1, by omega⟩; omega
            · omega
            · have := hvR_lt ⟨15 - j.1, by omega⟩; omega
          · exact NodeMap.appearsAround_of_ports_le_three tr.hMtr_val (by rw [hmk_ports_R]; simp) hnd
              (fun p hp => let ⟨z, hz, hl⟩ := (tr.ref (.rungR j)).port_in_faceA p hp; ⟨z, hz.symm, hl⟩)
    · -- Cells face ≠ outer face
      intro c hc hcf hof
      rcases List.mem_cons.mp hc with rfl | hc_ord
      · exact fun h => tr.hout_ne_ctr h.symm
      · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc_ord
        have heq : (⟨(mkOrdCell idx).face, hcf⟩ : Fin tr.M_tr.F) = (tr.ref idx).faceA := Fin.ext (hmk_face idx)
        rw [heq]; exact (tr.href_ne_oc idx).1
    · -- Pairwise distinct cell faces
      intro a b hab ha hb
      rcases a with ⟨a, ha_lt⟩; rcases b with ⟨b, hb_lt⟩
      have hne_ab : a ≠ b := fun h => hab (Fin.ext h)
      simp only [Fin.getElem_fin]
      cases a with
      | zero =>
        cases b with
        | zero => exact (hne_ab rfl).elim
        | succ b' =>
          have hb' : b' < ordList.length := by omega
          have hfa : (⟨R_flip.cells[0].face, ha⟩ : Fin tr.M_tr.F) = tr.f_ctr_tr := Fin.ext rfl
          have hfb : (⟨R_flip.cells[b' + 1].face, hb⟩ : Fin tr.M_tr.F) = (tr.ref (ordList[b']'hb')).faceA :=
            Fin.ext (by dsimp only; rw [hcells_succ ⟨b', hb'⟩, hmk_face])
          rw [hfa, hfb]; exact fun h => (tr.href_ne_oc _).2.2.1 h.symm
      | succ a' =>
        have ha' : a' < ordList.length := by omega
        cases b with
        | zero =>
          have hfa : (⟨R_flip.cells[a' + 1].face, ha⟩ : Fin tr.M_tr.F) = (tr.ref (ordList[a']'ha')).faceA :=
            Fin.ext (by dsimp only; rw [hcells_succ ⟨a', ha'⟩, hmk_face])
          have hfb : (⟨R_flip.cells[0].face, hb⟩ : Fin tr.M_tr.F) = tr.f_ctr_tr := Fin.ext rfl
          rw [hfa, hfb]; exact (tr.href_ne_oc _).2.2.1
        | succ b' =>
          have hb' : b' < ordList.length := by omega
          have hfa : (⟨R_flip.cells[a' + 1].face, ha⟩ : Fin tr.M_tr.F) = (tr.ref (ordList[a']'ha')).faceA :=
            Fin.ext (by dsimp only; rw [hcells_succ ⟨a', ha'⟩, hmk_face])
          have hfb : (⟨R_flip.cells[b' + 1].face, hb⟩ : Fin tr.M_tr.F) = (tr.ref (ordList[b']'hb')).faceA :=
            Fin.ext (by dsimp only; rw [hcells_succ ⟨b', hb'⟩, hmk_face])
          have hne_idx : ordList[a']'ha' ≠ ordList[b']'hb' := fun h =>
            hne_ab (congrArg Nat.succ ((hord_nd.getElem_inj_iff).mp h))
          rw [hfa, hfb]; exact (tr.href_disj _ _ hne_idx).1
    · -- Edge endpoints in cell verts
      intro c hc e he
      rcases List.mem_cons.mp hc with rfl | hc_ord
      · exact hctr_edge_ends e he
      · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc_ord
        cases idx with
        | inX i hi =>
          rw [hmk_edges_X] at he
          simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
          obtain ⟨⟨k, hk⟩, hce, rfl⟩ := he
          refine ⟨by rw [hG_m]; omega, ?_⟩
          rw [hG_edge_base k hk]
          have hmem : (keptList[k]'hk).1 ∈ R.cells[i].edges := hce ▸ Rendition.cellOfEdge_mem hR (keptList[k]'hk).2
          obtain ⟨_, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hmem
          exact ⟨h1, h2⟩
        | inY i hi =>
          rw [hmk_edges_Y] at he
          simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
          obtain ⟨⟨k, hk⟩, hce, rfl⟩ := he
          refine ⟨by rw [hG_m]; omega, ?_⟩
          rw [hG_edge_base k hk]
          have hmem : (keptList[k]'hk).1 ∈ R.cells[i].edges := hce ▸ Rendition.cellOfEdge_mem hR (keptList[k]'hk).2
          obtain ⟨_, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hmem
          exact ⟨h1, h2⟩
        | rungL j =>
          rw [hmk_edges_L] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · refine ⟨by rw [hG_m]; have := j.2; omega, ?_⟩; rw [hG_edge_rungL1 j, hmk_verts_L]; simp
          · refine ⟨by rw [hG_m]; have := j.2; omega, ?_⟩; rw [hG_edge_rungL2 j, hmk_verts_L]; simp
        | rungR j =>
          rw [hmk_edges_R] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · refine ⟨by rw [hG_m]; have := j.2; omega, ?_⟩; rw [hG_edge_rungR1 j, hmk_verts_R]; simp
          · refine ⟨by rw [hG_m]; have := j.2; omega, ?_⟩; rw [hG_edge_rungR2 j, hmk_verts_R]; simp
    · -- Unique cell owning each edge `e < S_flip.graph.m`
      intro e he
      rw [hG_m] at he
      refine cc_flipR_edge_unique ctx keptList ordList hord_nd hord_ex R_flip hcells_len he ?_ ?_
      · rw [hcells_zero]
        simp only [c_center, ctrEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨fun ⟨⟨k, hk⟩, h1, h2⟩ => ⟨h2 ▸ hk, by subst h2; exact h1⟩, fun ⟨hk, h1⟩ => ⟨⟨e, hk⟩, h1, rfl⟩⟩
      · intro p
        rw [hcells_succ p]
        cases hidx : ordList[p.1]'p.2 with
        | inX i hi =>
          rw [hmk_edges_X]
          simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact ⟨fun ⟨⟨k, hk⟩, h1, h2⟩ => ⟨h2 ▸ hk, by subst h2; exact h1⟩, fun ⟨hk, h1⟩ => ⟨⟨e, hk⟩, h1, rfl⟩⟩
        | inY i hi =>
          rw [hmk_edges_Y]
          simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact ⟨fun ⟨⟨k, hk⟩, h1, h2⟩ => ⟨h2 ▸ hk, by subst h2; exact h1⟩, fun ⟨hk, h1⟩ => ⟨⟨e, hk⟩, h1, rfl⟩⟩
        | rungL j => rw [hmk_edges_L]; simp [E_base]
        | rungR j => rw [hmk_edges_R]; simp [E_base]
    · -- Every vertex `< S_flip.graph.n` is a node or in some cell
      intro v hv
      rw [hG_n] at hv
      by_cases hvS : v < S.graph.n
      · by_cases hnd : tr.M_tr.IsNode v
        · exact Or.inl hnd
        · right
          by_cases hex : ∃ i : Fin R.cells.length, (inRecX ctx i ∨ inRecY ctx i) ∧ v ∈ R.cells[i].verts
          · obtain ⟨i, hX | hY, hvi⟩ := hex
            · exact ⟨mkOrdCell (.inX i hX), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨.inX i hX, hord_all _, rfl⟩), hvi⟩
            · exact ⟨mkOrdCell (.inY i hY), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨.inY i hY, hord_all _, rfl⟩), hvi⟩
          · push Not at hex
            refine ⟨c_center, List.mem_cons_self, List.mem_append_right _ ?_⟩
            simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨hvS, hnd, fun i hi => hex i hi⟩
      · right
        by_cases hvL : v < S.graph.n + 16
        · let j : Fin 16 := ⟨15 - (v - S.graph.n), by omega⟩
          refine ⟨mkOrdCell (.rungL j), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨.rungL j, hord_all _, rfl⟩), ?_⟩
          rw [hmk_verts_L]; simp only [j, List.mem_cons, List.not_mem_nil, or_false]; right; left; omega
        · let j : Fin 16 := ⟨15 - (v - (S.graph.n + 16)), by omega⟩
          refine ⟨mkOrdCell (.rungR j), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨.rungR j, hord_all _, rfl⟩), ?_⟩
          rw [hmk_verts_R]; simp only [j, List.mem_cons, List.not_mem_nil, or_false]; right; left; omega
    · -- Every node in a cell is a terminal of it
      intro c hc v hv hnd
      rcases List.mem_cons.mp hc with rfl | hc_ord
      · simp only [c_center, ctrVerts, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
        rcases hv with h | ⟨_, hnot, _⟩
        · exact h
        · exact (hnot hnd).elim
      · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc_ord
        have hndR : R.map.IsNode v := cc_Mtr_isNode_imp_R tr hnd
        have hv_lt : v < S.graph.n := hR.2.2.1 v hndR
        cases idx with
        | inX i hi => exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv hndR
        | inY i hi => exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv hndR
        | rungL j =>
          rw [hmk_verts_L] at hv; rw [hmk_ports_L]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
          rcases hv with rfl | rfl | rfl
          · exact Or.inl rfl
          · omega
          · exact Or.inr rfl
        | rungR j =>
          rw [hmk_verts_R] at hv; rw [hmk_ports_R]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
          rcases hv with rfl | rfl | rfl
          · exact Or.inl rfl
          · omega
          · exact Or.inr rfl
    · -- Shared vertex of two distinct cells is a node of `tr.M_tr`
      intro a b hab v hva hvb
      exact cc_flipR_shared_vert hCyl ctx tr ordList hord_nd c_center mkOrdCell R_flip
        hcells_len hcells_zero hcells_succ
        (fun w hw hnn => by
          simp only [c_center, ctrVerts, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq] at hw
          rcases hw with h | ⟨hlt, _, hall⟩
          · exact (hnn (hctrPorts_node w h)).elim
          · exact ⟨hlt, hall⟩)
        (fun _ _ => rfl) (fun _ _ => rfl) hmk_ports_L hmk_verts_L hmk_ports_R hmk_verts_R hord_port_node
        hab v hva hvb
  have hCyl_flip : R_flip.IsCylindrical := by
    refine ⟨by change 0 < R_flip.cells.length; omega, fun i hi => ?_⟩
    rcases i with ⟨i, hi_lt⟩
    cases i with
    | zero => exact (hi rfl).elim
    | succ i' =>
      have hi' : i' < ordList.length := by omega
      simp only [Fin.getElem_fin]; rw [hcells_succ ⟨i', hi'⟩]
      cases hidx : ordList[i']'hi' with
      | inX i₀ hi₀ => exact hCyl.2 i₀ hi₀.1
      | inY i₀ hi₀ => exact hCyl.2 i₀ hi₀.1
      | rungL _ => rw [hmk_ports_L]; simp
      | rungR _ => rw [hmk_ports_R]; simp
  refine ⟨⟨ordList, hord_nd, hord_all, c_center :: ordList.map mkOrdCell,
    hR_flip, hCyl_flip, hcells_len, rfl,
    fun p => by rw [hcells_succ p, hmk_ports],
    fun p i hi hgp => by rw [hcells_succ p, hgp],
    fun p i hi hgp => by rw [hcells_succ p, hgp],
    fun e => by
      rw [hcells_zero]
      simp only [c_center, ctrEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨⟨k, hk⟩, h, hke⟩ => ⟨k, hk, hke.symm, h⟩, fun ⟨k, hk, hke, h⟩ => ⟨⟨k, hk⟩, h, hke.symm⟩⟩,
    fun p i hi hgp e => by
      rw [hcells_succ p, hgp, hmk_edges_X]
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨⟨k, hk⟩, h, hke⟩ => ⟨k, hk, hke.symm, h⟩, fun ⟨k, hk, hke, h⟩ => ⟨⟨k, hk⟩, h, hke.symm⟩⟩,
    fun p i hi hgp e => by
      rw [hcells_succ p, hgp, hmk_edges_Y]
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨⟨k, hk⟩, h, hke⟩ => ⟨k, hk, hke.symm, h⟩, fun ⟨k, hk, hke, h⟩ => ⟨⟨k, hk⟩, h, hke.symm⟩⟩,
    fun p j hgp => by rw [hcells_succ p, hgp],
    fun p j hgp => by rw [hcells_succ p, hgp]⟩⟩

/-- Step 1b-ii of `cc_build_flipNest`: build `T_flip`, `arcChoice_flip`, and `FlipRendPkg` from `FlipSocPkg`. -/
private theorem cc_build_flipRendPkg {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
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
    (hQ_cc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx)
    (fm : FlipMapData hs18 ctx dX dY) (tr : FlipTracedMapData hs18 fm) :
    Nonempty (FlipRendPkg hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr) := by
  classical
  obtain ⟨soc⟩ := cc_build_flipSocPkg hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr
  obtain ⟨ro⟩ := cc_build_flipRendOnly hS hCyl hs18 hP hZ_CI0 hpO_noZ hw' hsk_hi hclean
    hQ_len hQ_props hQ_cc hIso soc
  let ordList := ro.ordList
  let R_flip : Rendition := ⟨tr.M_tr, tr.f_out_tr.1, ro.cells, 0⟩
  have hcells_len : R_flip.cells.length = ordList.length + 1 := ro.hR_cells_len
  have hord_nd : ordList.Nodup := ro.hord_nd
  have hcell_ports_eq : ∀ (i : Fin R_flip.cells.length) (hi : i.1 ≠ R_flip.center),
      have hi' : i.1 - 1 < ordList.length := by have := i.2; change i.1 ≠ 0 at hi; omega
      (⟨(ordList[i.1 - 1]'hi').ports dX dY, [], [], 0⟩ : Cell).ports = R_flip.cells[i].ports := fun i hi => by
    have hi' : i.1 - 1 < ordList.length := by have := i.2; change i.1 ≠ 0 at hi; omega
    rcases i with ⟨i, hilt⟩
    cases i with
    | zero => exact (hi rfl).elim
    | succ i' =>
      simp only [Fin.getElem_fin, Nat.add_sub_cancel]
      exact (ro.hR_cell_ord_ports ⟨i', hi'⟩).symm
  let T_flip : TracedMap soc.S_flip R_flip := {
    map := tr.M_tr
    valid := tr.hMtr_val
    sphere := tr.hMtr_chi
    hF := le_refl _
    lab_old := fun _ => rfl
    isNode_iff := fun _ => Iff.rfl
    outerFlag := tr.f_out_tr
    outer_appears := by rw [soc.hS_sites]; exact tr.hf_out_app
    centerFlag := tr.f_ctr_tr
    center_appears := fun _ => by
      change tr.M_tr.AppearsAround tr.f_ctr_tr (ro.cells[0]'(by rw [ro.hR_cells_len]; omega)).ports
      rw [ro.hR_cell0_ports]; exact tr.hf_ctr_app
    outer_ne_center := tr.hout_ne_ctr
    cellData := fun i hi =>
      have hi' : i.1 - 1 < ordList.length := by have := i.2; change i.1 ≠ 0 at hi; omega
      cc_localCellRef (hcell_ports_eq i hi) (tr.ref (ordList[i.1 - 1]'hi'))
    cell_ne_outer := fun i hi =>
      have hi' : i.1 - 1 < ordList.length := by have := i.2; change i.1 ≠ 0 at hi; omega
      ⟨(tr.href_ne_oc (ordList[i.1 - 1]'hi')).1, (tr.href_ne_oc (ordList[i.1 - 1]'hi')).2.1⟩
    cell_ne_center := fun i hi =>
      have hi' : i.1 - 1 < ordList.length := by have := i.2; change i.1 ≠ 0 at hi; omega
      ⟨(tr.href_ne_oc (ordList[i.1 - 1]'hi')).2.2.1, (tr.href_ne_oc (ordList[i.1 - 1]'hi')).2.2.2⟩
    cells_face_disjoint := fun i j hi hj hij => by
      have hi' : i.1 - 1 < ordList.length := by have := i.2; change i.1 ≠ 0 at hi; omega
      have hj' : j.1 - 1 < ordList.length := by have := j.2; change j.1 ≠ 0 at hj; omega
      have hne : ordList[i.1 - 1]'hi' ≠ ordList[j.1 - 1]'hj' := fun h =>
        hij (Fin.ext (by have := (hord_nd.getElem_inj_iff).mp h; change i.1 ≠ 0 at hi; change j.1 ≠ 0 at hj; omega))
      exact tr.href_disj _ _ hne
    chords_disjoint_cells := fun i j hi hj hij a ha b hb hab a' ha' b' hb' hab' => by
      have hi' : i.1 - 1 < ordList.length := by have := i.2; change i.1 ≠ 0 at hi; omega
      have hj' : j.1 - 1 < ordList.length := by have := j.2; change j.1 ≠ 0 at hj; omega
      have hne : ordList[i.1 - 1]'hi' ≠ ordList[j.1 - 1]'hj' := fun h =>
        hij (Fin.ext (by have := (hord_nd.getElem_inj_iff).mp h; change i.1 ≠ 0 at hi; change j.1 ≠ 0 at hj; omega))
      rw [← hcell_ports_eq i hi] at ha hb
      rw [← hcell_ports_eq j hj] at ha' hb'
      exact tr.hch_disj _ _ hne a ha b hb hab a' ha' b' hb' hab'
  }
  let arcChoice_flip : Fin R_flip.cells.length → Bool := fun i =>
    if hi : i.1 = 0 then false
    else match ordList[i.1 - 1]'(by have := i.2; omega) with
      | .inX i₀ _ => arcChoice i₀
      | .inY i₀ _ => arcChoice i₀
      | .rungL _ => false
      | .rungR _ => false
  have href_eq : ∀ a b : FlipOrdIdx ctx, a = b →
      (tr.ref a).faceA = (tr.ref b).faceA ∧ (tr.ref a).faceB = (tr.ref b).faceB := fun _ _ h => by
    subst h; exact ⟨rfl, rfl⟩
  refine ⟨⟨soc.PX_orig, soc.PY_orig, soc.hPX_eq, soc.hPY_eq, soc.keptList, soc.hkept_nd, soc.hkept_mem,
    soc.S_flip, soc.hS_flip, soc.hG_n, soc.hG_m, soc.hS_sites, soc.hG_edge_base, soc.hG_edge_rungL1, soc.hG_edge_rungL2,
    soc.hG_edge_rungR1, soc.hG_edge_rungR2, ordList, hord_nd, ro.hord_all,
    R_flip, ro.hR_flip, ro.hCyl_flip, rfl, rfl, hcells_len, ro.hR_cell0_ports,
    ro.hR_cell_ord_ports, ro.hR_cell_ord_verts_X, ro.hR_cell_ord_verts_Y, ro.hR_cell0_edges,
    ro.hR_cell_ord_edges_X, ro.hR_cell_ord_edges_Y, ro.hR_cell_ord_edges_L, ro.hR_cell_ord_edges_R,
    T_flip, rfl, rfl, rfl,
    fun p a b => rfl,
    arcChoice_flip,
    fun p i hi hgp => by
      dsimp only [TracedMap.shrunkFace, arcChoice_flip, T_flip, R_flip, cc_localCellRef, ordList] at hgp ⊢
      have hgp' : ro.ordList[p.1 + 1 - 1]'(by simpa only [Nat.add_sub_cancel] using p.2) = .inX i hi := by
        simpa only [Nat.add_sub_cancel] using hgp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hgp]
      rw [(href_eq _ _ hgp').1, (href_eq _ _ hgp').2],
    fun p i hi hgp => by
      dsimp only [TracedMap.shrunkFace, arcChoice_flip, T_flip, R_flip, cc_localCellRef, ordList] at hgp ⊢
      have hgp' : ro.ordList[p.1 + 1 - 1]'(by simpa only [Nat.add_sub_cancel] using p.2) = .inY i hi := by
        simpa only [Nat.add_sub_cancel] using hgp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hgp]
      rw [(href_eq _ _ hgp').1, (href_eq _ _ hgp').2],
    fun p j hgp => by
      dsimp only [TracedMap.shrunkFace, arcChoice_flip, T_flip, R_flip, cc_localCellRef, ordList] at hgp ⊢
      have hgp' : ro.ordList[p.1 + 1 - 1]'(by simpa only [Nat.add_sub_cancel] using p.2) = .rungL j := by
        simpa only [Nat.add_sub_cancel] using hgp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hgp,
        Bool.false_eq_true, ↓reduceIte]
      exact (href_eq _ _ hgp').1,
    fun p j hgp => by
      dsimp only [TracedMap.shrunkFace, arcChoice_flip, T_flip, R_flip, cc_localCellRef, ordList] at hgp ⊢
      have hgp' : ro.ordList[p.1 + 1 - 1]'(by simpa only [Nat.add_sub_cancel] using p.2) = .rungR j := by
        simpa only [Nat.add_sub_cancel] using hgp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hgp,
        Bool.false_eq_true, ↓reduceIte]
      exact (href_eq _ _ hgp').1⟩⟩

/-- Step 2b of `cc_build_flipNest`: pull back edges of `S_flip` with both endpoints in `CI'_14`
into `CI_15` + `{dL 0..14, dR 0..14}` and exclude `j = 0` (`m = 15`) rungs. -/
private theorem cc_flipNest_CI14_pullback {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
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
    (hQ_cc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    {ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} {tr : FlipTracedMapData hs18 fm}
    (pkg : FlipRendPkg hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr)
    (C_flip : Fin 16 → Cycle)
    (hN_flip : pkg.T_flip.IsNest pkg.hR_flip C_flip)
    (hC_verts : ∀ m : Fin 16,
      (C_flip m).verts = (dX.AX m).verts ++ [S.graph.n + 16 + m.1] ++ (dY.AY_rev m).verts ++ [S.graph.n + m.1])
    (hfullTrace_eq : ∀ m : Fin 16,
      pkg.T_flip.fullTrace pkg.hR_flip (hN_flip.grounded m) (hN_flip.avoids_center m) =
        (tr.Γ_tr m).map (fun z => pkg.hT_map.symm ▸ z)) :
    let r14' : Fin 16 := ⟨14, by decide⟩
    let CI14' := pkg.T_flip.closedInnerSubgraph pkg.arcChoice_flip
      (pkg.T_flip.fullTrace pkg.hR_flip (hN_flip.grounded r14') (hN_flip.avoids_center r14')) (C_flip r14')
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    let SZ := deleteVertsSociety S Z
    let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let E_base := pkg.keptList.length
    ∀ (e_f : Fin pkg.S_flip.graph.m),
      (pkg.S_flip.graph.edge e_f).1 ∈ CI14'.verts →
      (pkg.S_flip.graph.edge e_f).2 ∈ CI14'.verts →
      (∀ v, (v = (pkg.S_flip.graph.edge e_f).1 ∨ v = (pkg.S_flip.graph.edge e_f).2) →
        (v < S.graph.n ∧ v ∈ CI15.verts ∧
          (v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
           (∃ i : Fin 5, v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts) ∨
           (∃ m : Fin 15, v ∈ (dX.AX ⟨m.1, by omega⟩).verts ∨ v ∈ (dY.AY_rev ⟨m.1, by omega⟩).verts))) ∨
        (∃ m : Fin 15, v = S.graph.n + m.1 ∨ v = S.graph.n + 16 + m.1)) ∧
      ((∃ k : Fin pkg.keptList.length, e_f.1 = k.1) ∨
       (∃ m : Fin 15,
         let j : ℕ := 15 - m.1
         e_f.1 = E_base + 2 * j ∨ e_f.1 = E_base + 2 * j + 1 ∨
         e_f.1 = E_base + 32 + 2 * j ∨ e_f.1 = E_base + 32 + 2 * j + 1)) := by
  classical
  intro r14' CI14' r15 CI15 SZ XQ YQ E_base e_f he1 he2
  have hw2 : 2 ≤ w := by omega
  have hsfs_eq : ∀ {M₁ M₂ : NodeMap} (hM : M₁ = M₂) (Γ : List (Fin M₂.F)) (u v : Fin M₂.F),
      M₁.SameFaceSide (Γ.map fun z => hM.symm ▸ z) (hM.symm ▸ u) (hM.symm ▸ v) ↔ M₂.SameFaceSide Γ u v := by
    rintro M _ rfl Γ u v; simp
  let Γ14' := pkg.T_flip.fullTrace pkg.hR_flip (hN_flip.grounded r14') (hN_flip.avoids_center r14')
  let Γ15 := T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)
  have hErem := cc_Erem_props hS hCyl hs18 hP hZ_CI0 hpO_noZ hw' hsk_hi hclean hQ_len hQ_props hQ_cc hIso ctx
  have hC14_class : ∀ v ∈ (C_flip r14').verts,
      (v < S.graph.n ∧ v ∈ CI15.verts ∧
        (v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
         (∃ i : Fin 5, v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts) ∨
         (∃ m : Fin 15, v ∈ (dX.AX ⟨m.1, by omega⟩).verts ∨ v ∈ (dY.AY_rev ⟨m.1, by omega⟩).verts))) ∨
      (∃ m : Fin 15, v = S.graph.n + m.1 ∨ v = S.graph.n + 16 + m.1) := by
    intro v hv
    rw [hC_verts r14'] at hv; dsimp only [r14'] at hv; simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with ((hX | rfl) | hY) | rfl
    · left; exact ⟨(dX.hAX_path _).2.2.2.1 _ hX, Or.inr (dX.hAX_verts_C ⟨14, by decide⟩ _ hX),
        Or.inr (Or.inr ⟨⟨14, by decide⟩, Or.inl hX⟩)⟩
    · right; exact ⟨⟨14, by decide⟩, Or.inr rfl⟩
    · left; exact ⟨(dY.hAY_path _).2.2.2.1 _ hY, Or.inr (dY.hAY_verts_C ⟨14, by decide⟩ _ hY),
        Or.inr (Or.inr ⟨⟨14, by decide⟩, Or.inr hY⟩)⟩
    · right; exact ⟨⟨14, by decide⟩, Or.inl rfl⟩
  have hkept_class : ∀ (k : ℕ) (hk : k < E_base) (v : ℕ),
      (v = (S.graph.edge (pkg.keptList[k]'hk)).1 ∨ v = (S.graph.edge (pkg.keptList[k]'hk)).2) →
      v ∈ CI15.verts →
      v < S.graph.n ∧ v ∈ CI15.verts ∧
        (v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
         (∃ i : Fin 5, v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts) ∨
         (∃ m : Fin 15, v ∈ (dX.AX ⟨m.1, by omega⟩).verts ∨ v ∈ (dY.AY_rev ⟨m.1, by omega⟩).verts)) := by
    intro k hk v hv hvCI
    have hv_lt : v < S.graph.n := by
      have := hS.1 (S.graph.edge (pkg.keptList[k]'hk)) (List.getElem_mem (pkg.keptList[k]'hk).2)
      rcases hv with rfl | rfl <;> [exact this.1; exact this.2]
    refine ⟨hv_lt, hvCI, ?_⟩
    have hkeep := (pkg.hkept_mem _).mp (List.getElem_mem hk)
    rcases hkeep with hstrip | ⟨i, hPX | hPY⟩ | ⟨m, hAX | hAY⟩
    · left
      have hst := cc_isStripEdge_ends_in_strip hQ_cc.1 hstrip
      rcases hv with rfl | rfl <;> [exact hst.1; exact hst.2]
    · right; left; refine ⟨i, ?_⟩
      have hb := cc_flipRadCol_bounds hw' hsk_hi i
      have hPp := (cc_col_prefix_inRecX hS hCyl (by omega) hw2 hP ctx (cc_flipRadCol sk w' hsk_hi i)
        (Fin.mk_lt_mk.mpr hb.1) (Fin.mk_lt_mk.mpr hb.2)).1
      rw [← pkg.hPX_eq i] at hPp
      obtain ⟨idx, hidx, hge⟩ := List.mem_iff_getElem.mp hPX
      obtain ⟨hlt, _, hjo⟩ := hPp.2.2.2.2 ⟨idx, hidx⟩
      have hEL := hPp.2.2.1
      simp only [Fin.getElem_fin] at hjo
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hjo
      have heq_e : S.graph.edge ⟨(pkg.PX_orig i).edges[idx]'hidx, hlt⟩ = S.graph.edge (pkg.keptList[k]'hk) := by
        congr 1; exact Fin.ext hge
      rw [heq_e] at hjo
      have hv_PX : v ∈ (pkg.PX_orig i).verts := by
        rcases hv with rfl | rfl <;> rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact h1 ▸ List.getElem_mem _ | exact h2 ▸ List.getElem_mem _
      rw [pkg.hPX_eq i] at hv_PX
      obtain ⟨t, _, _, ht, rfl⟩ := (pathSlice_verts_mem _ _ v).mp hv_PX
      exact List.getElem_mem ht
    · right; left; refine ⟨i, ?_⟩
      have hb := cc_flipRadCol_bounds hw' hsk_hi i
      have hPp := (cc_col_suffix_inRecY hS hCyl (by omega) hw2 hP ctx (cc_flipRadCol sk w' hsk_hi i)
        (Fin.mk_lt_mk.mpr hb.1) (Fin.mk_lt_mk.mpr hb.2)).1
      rw [← pkg.hPY_eq i] at hPp
      obtain ⟨idx, hidx, hge⟩ := List.mem_iff_getElem.mp hPY
      obtain ⟨hlt, _, hjo⟩ := hPp.2.2.2.2 ⟨idx, hidx⟩
      have hEL := hPp.2.2.1
      simp only [Fin.getElem_fin] at hjo
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hjo
      have heq_e : S.graph.edge ⟨(pkg.PY_orig i).edges[idx]'hidx, hlt⟩ = S.graph.edge (pkg.keptList[k]'hk) := by
        congr 1; exact Fin.ext hge
      rw [heq_e] at hjo
      have hv_PY : v ∈ (pkg.PY_orig i).verts := by
        rcases hv with rfl | rfl <;> rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact h1 ▸ List.getElem_mem _ | exact h2 ▸ List.getElem_mem _
      rw [pkg.hPY_eq i] at hv_PY
      obtain ⟨t, _, _, ht, rfl⟩ := (pathSlice_verts_mem _ _ v).mp (List.mem_reverse.mp hv_PY)
      exact List.getElem_mem ht
    · right; right
      obtain ⟨idx, hidx, hge⟩ := List.mem_iff_getElem.mp hAX
      obtain ⟨hlt, _, hjo⟩ := (dX.hAX_path m).2.2.2.2 ⟨idx, hidx⟩
      have hEL := (dX.hAX_path m).2.2.1
      simp only [Fin.getElem_fin] at hjo
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hjo
      have heq_e : S.graph.edge ⟨(dX.AX m).edges[idx]'hidx, hlt⟩ = S.graph.edge (pkg.keptList[k]'hk) := by
        congr 1; exact Fin.ext hge
      rw [heq_e] at hjo
      have hv_AX : v ∈ (dX.AX m).verts := by
        rcases hv with rfl | rfl <;> rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact h1 ▸ List.getElem_mem _ | exact h2 ▸ List.getElem_mem _
      have hm15 : m.1 < 15 := by
        by_contra hge15
        have hm_eq : m = ⟨15, by decide⟩ := Fin.ext (by have := m.2; dsimp only; omega)
        have hv16 : v ∈ (C ⟨16, by omega⟩).verts := dX.hAX_verts_C ⟨15, by decide⟩ v (hm_eq ▸ hv_AX)
        exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN
          (show r15 < ⟨16, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1 hvCI (Or.inr hv16)
      exact ⟨⟨m.1, hm15⟩, Or.inl hv_AX⟩
    · right; right
      obtain ⟨idx, hidx, hge⟩ := List.mem_iff_getElem.mp hAY
      obtain ⟨hlt, _, hjo⟩ := (dY.hAY_path m).2.2.2.2 ⟨idx, hidx⟩
      have hEL := (dY.hAY_path m).2.2.1
      simp only [Fin.getElem_fin] at hjo
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hjo
      have heq_e : S.graph.edge ⟨(dY.AY_rev m).edges[idx]'hidx, hlt⟩ = S.graph.edge (pkg.keptList[k]'hk) := by
        congr 1; exact Fin.ext hge
      rw [heq_e] at hjo
      have hv_AY : v ∈ (dY.AY_rev m).verts := by
        rcases hv with rfl | rfl <;> rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact h1 ▸ List.getElem_mem _ | exact h2 ▸ List.getElem_mem _
      have hm15 : m.1 < 15 := by
        by_contra hge15
        have hm_eq : m = ⟨15, by decide⟩ := Fin.ext (by have := m.2; dsimp only; omega)
        have hv16 : v ∈ (C ⟨16, by omega⟩).verts := dY.hAY_verts_C ⟨15, by decide⟩ v (hm_eq ▸ hv_AY)
        exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN
          (show r15 < ⟨16, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1 hvCI (Or.inr hv16)
      exact ⟨⟨m.1, hm15⟩, Or.inr hv_AY⟩
  have hVerts : ∀ v, (v = (pkg.S_flip.graph.edge e_f).1 ∨ v = (pkg.S_flip.graph.edge e_f).2) →
      (v < S.graph.n ∧ v ∈ CI15.verts ∧
        (v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
         (∃ i : Fin 5, v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts) ∨
         (∃ m : Fin 15, v ∈ (dX.AX ⟨m.1, by omega⟩).verts ∨ v ∈ (dY.AY_rev ⟨m.1, by omega⟩).verts))) ∨
      (∃ m : Fin 15, v = S.graph.n + m.1 ∨ v = S.graph.n + 16 + m.1) := by
    have hpart := pkg.T_flip.inner_outer_partition pkg.hR_flip pkg.hCyl_flip pkg.arcChoice_flip
      (pkg.T_flip.fullTrace_isCycle pkg.hR_flip (hN_flip.grounded r14') (hN_flip.avoids_center r14')) (hN_flip.separates r14')
    have he_in : e_f.1 ∈ (pkg.T_flip.innerSubgraph pkg.arcChoice_flip Γ14').edges ∪
        (pkg.T_flip.outerSubgraph pkg.arcChoice_flip Γ14').edges := by
      rw [hpart.2.2.2.2.2.1]; exact e_f.2
    rcases he_in with heI | heO
    · obtain ⟨c, hc_disk, hce⟩ := heI
      rcases c with ⟨c, hc_lt⟩
      cases c with
      | zero =>
        obtain ⟨k, hk, hek, hnX, hnY⟩ := (pkg.hR_cell0_edges e_f.1).mp hce
        have hkeep := (pkg.hkept_mem _).mp (List.getElem_mem hk)
        have hstrip : cc_isStripEdge S Z Q XQ YQ (pkg.keptList[k]'hk) := by
          rcases hkeep with h | ⟨i, h | h⟩ | ⟨m, h | h⟩
          · exact h
          · exact (hnX (by
              have hb := cc_flipRadCol_bounds hw' hsk_hi i
              have h1 := (cc_col_prefix_inRecX hS hCyl (by omega) hw2 hP ctx (cc_flipRadCol sk w' hsk_hi i)
                (Fin.mk_lt_mk.mpr hb.1) (Fin.mk_lt_mk.mpr hb.2)).2.2.2.2
              rw [← pkg.hPX_eq i] at h1; exact h1 _ _ h)).elim
          · exact (hnY (by
              have hb := cc_flipRadCol_bounds hw' hsk_hi i
              have h1 := (cc_col_suffix_inRecY hS hCyl (by omega) hw2 hP ctx (cc_flipRadCol sk w' hsk_hi i)
                (Fin.mk_lt_mk.mpr hb.1) (Fin.mk_lt_mk.mpr hb.2)).2.2.2.2
              rw [← pkg.hPY_eq i] at h1; exact h1 _ _ h)).elim
          · exact (hnX (dX.hAX_edges_inRec m _ _ h)).elim
          · exact (hnY (dY.hAY_edges_inRec m _ _ h)).elim
        have heq_e : pkg.S_flip.graph.edge e_f = S.graph.edge (pkg.keptList[k]'hk) := by
          have : e_f = ⟨k, by rw [pkg.hG_m]; omega⟩ := Fin.ext hek
          rw [this, pkg.hG_edge_base k hk]
        intro v hv; rw [heq_e] at hv
        have hvI1 := (hErem _ hstrip hnX hnY v hv).2.2.2
        have hvI15 := (hN.fullTrace_inner_mono arcChoice (show (⟨1, by omega⟩ : Fin s) ≤ r15 from Fin.mk_le_mk.mpr (by omega))).1 hvI1
        exact Or.inl (hkept_class k hk v hv (Or.inl hvI15))
      | succ p' =>
        have hp' : p' < pkg.ordList.length := by rw [pkg.hR_cells_len] at hc_lt; omega
        let p : Fin pkg.ordList.length := ⟨p', hp'⟩
        cases hgp : pkg.ordList[p.1]'p.2 with
        | inX i hi =>
          simp only [Fin.getElem_fin] at hce
          obtain ⟨k, hk, hek, hci⟩ := (pkg.hR_cell_ord_edges_X p i hi hgp e_f.1).mp hce
          have heq_e : pkg.S_flip.graph.edge e_f = S.graph.edge (pkg.keptList[k]'hk) := by
            have : e_f = ⟨k, by rw [pkg.hG_m]; omega⟩ := Fin.ext hek
            rw [this, pkg.hG_edge_base k hk]
          have hdisk_tr : tr.M_tr.SameFaceSide (tr.Γ_tr r14')
              (if arcChoice i then (tr.ref (.inX i hi)).faceB else (tr.ref (.inX i hi)).faceA) tr.f_ctr_tr := by
            unfold TracedMap.onDiskSide at hc_disk
            dsimp only [Γ14'] at hc_disk
            rw [pkg.hT_shrunk_X p i hi hgp, hfullTrace_eq r14', pkg.hT_ctr] at hc_disk
            exact (hsfs_eq pkg.hT_map (tr.Γ_tr r14') _ tr.f_ctr_tr).mp hc_disk
          have hinDX := (tr.hΓ_tr_X_disk r14' i hi).mp hdisk_tr
          have hnotOut : ¬ T.onOuterSide Γ15 (T.shrunkFace arcChoice i) := fun hO => dX.hInDisk_exit14 i hi hO hinDX
          have hdisk15 : T.onDiskSide Γ15 (T.shrunkFace arcChoice i) :=
            (T.onDiskSide_iff_not_onOuterSide (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15))
              (hN.separates r15) (T.shrunkFace arcChoice i)).mpr hnotOut
          have hmem_e : (pkg.keptList[k]'hk).1 ∈ R.cells[i].edges := hci ▸ Rendition.cellOfEdge_mem hR (pkg.keptList[k]'hk).2
          obtain ⟨_, hu1, hu2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hmem_e
          intro v hv; rw [heq_e] at hv
          have hv_ci : v ∈ R.cells[i].verts := hv.elim (· ▸ hu1) (· ▸ hu2)
          exact Or.inl (hkept_class k hk v hv (Or.inl (Or.inl (Or.inr ⟨i, hdisk15, hv_ci⟩))))
        | inY i hi =>
          simp only [Fin.getElem_fin] at hce
          obtain ⟨k, hk, hek, hci⟩ := (pkg.hR_cell_ord_edges_Y p i hi hgp e_f.1).mp hce
          have heq_e : pkg.S_flip.graph.edge e_f = S.graph.edge (pkg.keptList[k]'hk) := by
            have : e_f = ⟨k, by rw [pkg.hG_m]; omega⟩ := Fin.ext hek
            rw [this, pkg.hG_edge_base k hk]
          have hdisk_tr : tr.M_tr.SameFaceSide (tr.Γ_tr r14')
              (if arcChoice i then (tr.ref (.inY i hi)).faceB else (tr.ref (.inY i hi)).faceA) tr.f_ctr_tr := by
            unfold TracedMap.onDiskSide at hc_disk
            dsimp only [Γ14'] at hc_disk
            rw [pkg.hT_shrunk_Y p i hi hgp, hfullTrace_eq r14', pkg.hT_ctr] at hc_disk
            exact (hsfs_eq pkg.hT_map (tr.Γ_tr r14') _ tr.f_ctr_tr).mp hc_disk
          have hinDY := (tr.hΓ_tr_Y_disk r14' i hi).mp hdisk_tr
          have hnotOut : ¬ T.onOuterSide Γ15 (T.shrunkFace arcChoice i) := fun hO => dY.hInDisk_exit14 i hi hO hinDY
          have hdisk15 : T.onDiskSide Γ15 (T.shrunkFace arcChoice i) :=
            (T.onDiskSide_iff_not_onOuterSide (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15))
              (hN.separates r15) (T.shrunkFace arcChoice i)).mpr hnotOut
          have hmem_e : (pkg.keptList[k]'hk).1 ∈ R.cells[i].edges := hci ▸ Rendition.cellOfEdge_mem hR (pkg.keptList[k]'hk).2
          obtain ⟨_, hu1, hu2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hmem_e
          intro v hv; rw [heq_e] at hv
          have hv_ci : v ∈ R.cells[i].verts := hv.elim (· ▸ hu1) (· ▸ hu2)
          exact Or.inl (hkept_class k hk v hv (Or.inl (Or.inl (Or.inr ⟨i, hdisk15, hv_ci⟩))))
        | rungL j =>
          have hdisk_tr : tr.M_tr.SameFaceSide (tr.Γ_tr r14') (tr.ref (.rungL j)).faceA tr.f_ctr_tr := by
            unfold TracedMap.onDiskSide at hc_disk
            dsimp only [Γ14'] at hc_disk
            rw [pkg.hT_shrunk_L p j hgp, hfullTrace_eq r14', pkg.hT_ctr] at hc_disk
            exact (hsfs_eq pkg.hT_map (tr.Γ_tr r14') _ tr.f_ctr_tr).mp hc_disk
          have hj_gt : 15 - 14 < j.1 := (tr.hΓ_tr_L_disk r14' j).mp hdisk_tr
          let mj : Fin 15 := ⟨15 - j.1, by omega⟩
          let mj16 : Fin 16 := ⟨15 - j.1, by omega⟩
          simp only [Fin.getElem_fin] at hce
          rw [pkg.hR_cell_ord_edges_L p j hgp] at hce
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
          intro v hv
          rcases hce with heq | heq
          · have he_e : pkg.S_flip.graph.edge e_f = (dY.vL mj16, S.graph.n + mj16.1) := by
              have : e_f = ⟨E_base + 2 * j.1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext heq
              rw [this, pkg.hG_edge_rungL1 j]
            rw [he_e] at hv; rcases hv with rfl | rfl
            · left
              have hmemY : dY.vL mj16 ∈ (dY.AY_rev mj16).verts :=
                (dY.hAY_ends mj16).2 ▸ by rw [← path_verts_last_nf (dY.hAY_path mj16).1]; exact List.getElem_mem _
              have hCI := cc_ring_sub_CI (arcChoice := arcChoice) hCyl hN (show (⟨mj16.1 + 1, by omega⟩ : Fin s) < r15 from Fin.mk_lt_mk.mpr (by dsimp only [mj16, r15]; omega))
                (dY.hAY_verts_C mj16 _ hmemY)
              exact ⟨(dY.hAY_path mj16).2.2.2.1 _ hmemY, hCI, Or.inr (Or.inr ⟨mj, Or.inr hmemY⟩)⟩
            · right; exact ⟨mj, Or.inl rfl⟩
          · have he_e : pkg.S_flip.graph.edge e_f = (S.graph.n + mj16.1, dX.uL mj16) := by
              have : e_f = ⟨E_base + 2 * j.1 + 1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext heq
              rw [this, pkg.hG_edge_rungL2 j]
            rw [he_e] at hv; rcases hv with rfl | rfl
            · right; exact ⟨mj, Or.inl rfl⟩
            · left
              have hmemX : dX.uL mj16 ∈ (dX.AX mj16).verts :=
                (dX.hAX_ends mj16).1 ▸ path_first_mem_nf (dX.hAX_path mj16).1
              have hCI := cc_ring_sub_CI (arcChoice := arcChoice) hCyl hN (show (⟨mj16.1 + 1, by omega⟩ : Fin s) < r15 from Fin.mk_lt_mk.mpr (by dsimp only [mj16, r15]; omega))
                (dX.hAX_verts_C mj16 _ hmemX)
              exact ⟨(dX.hAX_path mj16).2.2.2.1 _ hmemX, hCI, Or.inr (Or.inr ⟨mj, Or.inl hmemX⟩)⟩
        | rungR j =>
          have hdisk_tr : tr.M_tr.SameFaceSide (tr.Γ_tr r14') (tr.ref (.rungR j)).faceA tr.f_ctr_tr := by
            unfold TracedMap.onDiskSide at hc_disk
            dsimp only [Γ14'] at hc_disk
            rw [pkg.hT_shrunk_R p j hgp, hfullTrace_eq r14', pkg.hT_ctr] at hc_disk
            exact (hsfs_eq pkg.hT_map (tr.Γ_tr r14') _ tr.f_ctr_tr).mp hc_disk
          have hj_gt : 15 - 14 < j.1 := (tr.hΓ_tr_R_disk r14' j).mp hdisk_tr
          let mj : Fin 15 := ⟨15 - j.1, by omega⟩
          let mj16 : Fin 16 := ⟨15 - j.1, by omega⟩
          simp only [Fin.getElem_fin] at hce
          rw [pkg.hR_cell_ord_edges_R p j hgp] at hce
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
          intro v hv
          rcases hce with heq | heq
          · have he_e : pkg.S_flip.graph.edge e_f = (dX.uR mj16, S.graph.n + 16 + mj16.1) := by
              have : e_f = ⟨E_base + 32 + 2 * j.1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext heq
              rw [this, pkg.hG_edge_rungR1 j]
            rw [he_e] at hv; rcases hv with rfl | rfl
            · left
              have hmemX : dX.uR mj16 ∈ (dX.AX mj16).verts :=
                (dX.hAX_ends mj16).2 ▸ by rw [← path_verts_last_nf (dX.hAX_path mj16).1]; exact List.getElem_mem _
              have hCI := cc_ring_sub_CI (arcChoice := arcChoice) hCyl hN (show (⟨mj16.1 + 1, by omega⟩ : Fin s) < r15 from Fin.mk_lt_mk.mpr (by dsimp only [mj16, r15]; omega))
                (dX.hAX_verts_C mj16 _ hmemX)
              exact ⟨(dX.hAX_path mj16).2.2.2.1 _ hmemX, hCI, Or.inr (Or.inr ⟨mj, Or.inl hmemX⟩)⟩
            · right; exact ⟨mj, Or.inr rfl⟩
          · have he_e : pkg.S_flip.graph.edge e_f = (S.graph.n + 16 + mj16.1, dY.vR mj16) := by
              have : e_f = ⟨E_base + 32 + 2 * j.1 + 1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext heq
              rw [this, pkg.hG_edge_rungR2 j]
            rw [he_e] at hv; rcases hv with rfl | rfl
            · right; exact ⟨mj, Or.inr rfl⟩
            · left
              have hmemY : dY.vR mj16 ∈ (dY.AY_rev mj16).verts :=
                (dY.hAY_ends mj16).1 ▸ path_first_mem_nf (dY.hAY_path mj16).1
              have hCI := cc_ring_sub_CI (arcChoice := arcChoice) hCyl hN (show (⟨mj16.1 + 1, by omega⟩ : Fin s) < r15 from Fin.mk_lt_mk.mpr (by dsimp only [mj16, r15]; omega))
                (dY.hAY_verts_C mj16 _ hmemY)
              exact ⟨(dY.hAY_path mj16).2.2.2.1 _ hmemY, hCI, Or.inr (Or.inr ⟨mj, Or.inr hmemY⟩)⟩
    · obtain ⟨c, hc_out, hce⟩ := heO
      obtain ⟨_, hu1, hu2⟩ := pkg.hR_flip.edge_ends_in_cell (List.getElem_mem c.2) hce
      intro v hv
      have hvO : v ∈ (pkg.T_flip.outerSubgraph pkg.arcChoice_flip Γ14').verts :=
        Or.inl (Or.inr ⟨c, hc_out, hv.elim (· ▸ hu1) (· ▸ hu2)⟩)
      have hvCI : v ∈ CI14'.verts := hv.elim (· ▸ he1) (· ▸ he2)
      have hvC14 : v ∈ (C_flip r14').verts := by
        rcases hvCI with hvI | hvC
        · have hv_tr : v ∈ pkg.T_flip.trackNodes Γ14' := by
            have hmem : v ∈ (pkg.T_flip.innerSubgraph pkg.arcChoice_flip Γ14').verts ∩
                (pkg.T_flip.outerSubgraph pkg.arcChoice_flip Γ14').verts := ⟨hvI, hvO⟩
            rwa [hpart.2.2.1] at hmem
          obtain ⟨f, hf, hlf⟩ := hv_tr
          have hlabs := (pkg.T_flip.fullTrace_labs pkg.hR_flip (hN_flip.grounded r14') (hN_flip.avoids_center r14')).1
          have hmem_l : some v ∈ Γ14'.map pkg.T_flip.map.lab := List.mem_map.mpr ⟨f, hf, hlf⟩
          rw [hlabs] at hmem_l
          obtain ⟨u, hu, hequ⟩ := List.mem_map.mp hmem_l
          have hvu : u = v := Option.some.inj hequ
          exact hvu ▸ (List.mem_filter.mp hu).1
        · exact hvC
      exact hC14_class v hvC14
  refine ⟨hVerts, ?_⟩
  by_cases heB : e_f.1 < E_base
  · exact Or.inl ⟨⟨e_f.1, heB⟩, rfl⟩
  · right
    have hm_lt : e_f.1 < E_base + 64 := pkg.hG_m ▸ e_f.2
    by_cases heL : e_f.1 < E_base + 32
    · let j : Fin 16 := ⟨(e_f.1 - E_base) / 2, by omega⟩
      have hj_pos : 0 < j.1 := by
        by_contra h0
        have hjval : j.1 = 0 := by omega
        have hj0 : j = ⟨0, by decide⟩ := Fin.ext hjval
        have hpair : e_f.1 = E_base + 2 * j.1 ∨ e_f.1 = E_base + 2 * j.1 + 1 := by dsimp only [j]; omega
        rcases hpair with h1 | h2
        · have heq : pkg.S_flip.graph.edge e_f = (dY.vL ⟨15, by decide⟩, S.graph.n + 15) := by
            have : e_f = ⟨E_base + 2 * j.1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext h1
            rw [this, pkg.hG_edge_rungL1 j]; simp [hj0]
          rcases hVerts (S.graph.n + 15) (Or.inr (congrArg Prod.snd heq).symm) with ⟨hlt, _⟩ | ⟨m, h | h⟩ <;> omega
        · have heq : pkg.S_flip.graph.edge e_f = (S.graph.n + 15, dX.uL ⟨15, by decide⟩) := by
            have : e_f = ⟨E_base + 2 * j.1 + 1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext h2
            rw [this, pkg.hG_edge_rungL2 j]; simp [hj0]
          rcases hVerts (S.graph.n + 15) (Or.inl (congrArg Prod.fst heq).symm) with ⟨hlt, _⟩ | ⟨m, h | h⟩ <;> omega
      refine ⟨⟨15 - j.1, by omega⟩, ?_⟩
      have hj_eq : 15 - (15 - j.1) = j.1 := by have := j.2; omega
      dsimp only; rw [hj_eq]
      have hpair : e_f.1 = E_base + 2 * j.1 ∨ e_f.1 = E_base + 2 * j.1 + 1 := by dsimp only [j]; omega
      rcases hpair with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
    · let j : Fin 16 := ⟨(e_f.1 - (E_base + 32)) / 2, by omega⟩
      have hj_pos : 0 < j.1 := by
        by_contra h0
        have hjval : j.1 = 0 := by omega
        have hj0 : j = ⟨0, by decide⟩ := Fin.ext hjval
        have hpair : e_f.1 = E_base + 32 + 2 * j.1 ∨ e_f.1 = E_base + 32 + 2 * j.1 + 1 := by dsimp only [j]; omega
        rcases hpair with h1 | h2
        · have heq : pkg.S_flip.graph.edge e_f = (dX.uR ⟨15, by decide⟩, S.graph.n + 16 + 15) := by
            have : e_f = ⟨E_base + 32 + 2 * j.1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext h1
            rw [this, pkg.hG_edge_rungR1 j]; simp [hj0]
          rcases hVerts (S.graph.n + 16 + 15) (Or.inr (congrArg Prod.snd heq).symm) with ⟨hlt, _⟩ | ⟨m, h | h⟩ <;> omega
        · have heq : pkg.S_flip.graph.edge e_f = (S.graph.n + 16 + 15, dY.vR ⟨15, by decide⟩) := by
            have : e_f = ⟨E_base + 32 + 2 * j.1 + 1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext h2
            rw [this, pkg.hG_edge_rungR2 j]; simp [hj0]
          rcases hVerts (S.graph.n + 16 + 15) (Or.inl (congrArg Prod.fst heq).symm) with ⟨hlt, _⟩ | ⟨m, h | h⟩ <;> omega
      refine ⟨⟨15 - j.1, by omega⟩, ?_⟩
      have hj_eq : 15 - (15 - j.1) = j.1 := by have := j.2; omega
      dsimp only; rw [hj_eq]
      have hpair : e_f.1 = E_base + 32 + 2 * j.1 ∨ e_f.1 = E_base + 32 + 2 * j.1 + 1 := by dsimp only [j]; omega
      rcases hpair with h | h <;> [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]

/-- The `m`-th flip-cylinder nest cycle `C_flip m` (`m : Fin 16`), formed from `dX.AX m`, the
right rung `dR m`, `dY.AY_rev m`, and the left rung `dL m`. -/
private noncomputable def cc_flipCycle {S : Society} {R : Rendition} {T : TracedMap S R}
    {hS : S.IsValid} {hR : R.IsRendition S} {hCyl : R.IsCylindrical}
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {hP : IsCrosscapWithSegments S P X Y}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {Z : Finset ℕ} {sk w' : ℕ} {hw' : 2 ≤ w'} {hsk_hi : sk + w' + 40 ≤ w}
    {Q : Transaction}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} {tr : FlipTracedMapData hs18 fm}
    (pkg : FlipRendPkg hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr) (m : Fin 16) : Cycle :=
  let j : Fin 16 := ⟨15 - m.1, by omega⟩
  let E_base := pkg.keptList.length
  let ex := List.ofFn fun k : Fin (dX.AX m).edges.length =>
    pkg.keptList.idxOf ⟨(dX.AX m).edges[k.1]'k.2, ((dX.hAX_path m).2.2.2.2 k).1⟩
  let ey := List.ofFn fun k : Fin (dY.AY_rev m).edges.length =>
    pkg.keptList.idxOf ⟨(dY.AY_rev m).edges[k.1]'k.2, ((dY.hAY_path m).2.2.2.2 k).1⟩
  ⟨(dX.AX m).verts ++ [S.graph.n + 16 + m.1] ++ (dY.AY_rev m).verts ++ [S.graph.n + m.1],
    ex ++ [E_base + 32 + 2 * j.1, E_base + 32 + 2 * j.1 + 1] ++ ey ++ [E_base + 2 * j.1, E_base + 2 * j.1 + 1]⟩

/-- Step 2a: prove `pkg.T_flip.fullTrace (cc_flipCycle pkg m) = tr.Γ_tr m` (up to `pkg.hT_map`). -/
private theorem cc_flipNest_fullTrace_eq {S : Society} {R : Rendition} {T : TracedMap S R}
    {hS : S.IsValid} {hR : R.IsRendition S} {hCyl : R.IsCylindrical}
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {hP : IsCrosscapWithSegments S P X Y}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {Z : Finset ℕ} {sk w' : ℕ} {hw' : 2 ≤ w'} {hsk_hi : sk + w' + 40 ≤ w}
    {Q : Transaction}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} {tr : FlipTracedMapData hs18 fm}
    (pkg : FlipRendPkg hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr)
    (m : Fin 16)
    (hC_grounded : Rendition.IsGrounded pkg.S_flip pkg.R_flip (cc_flipCycle pkg m))
    (hC_avoids : Rendition.AvoidsCenter pkg.R_flip (cc_flipCycle pkg m)) :
    pkg.T_flip.fullTrace pkg.hR_flip hC_grounded hC_avoids =
      (tr.Γ_tr m).map (fun z => pkg.hT_map.symm ▸ z) := by
  classical
  let C_flip := cc_flipCycle pkg
  let E_base := pkg.keptList.length
  let idxOfKept (e : ℕ) (he : e < S.graph.m) : ℕ := pkg.keptList.idxOf ⟨e, he⟩
  have hC_cyc : (C_flip m).IsCycleIn pkg.S_flip.graph := hC_grounded.1
  have hord_ex : ∀ idx : FlipOrdIdx ctx, ∃ p : Fin pkg.ordList.length, pkg.ordList[p.1]'p.2 = idx := fun idx =>
    let ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp (pkg.hord_all idx); ⟨⟨k, hk⟩, hgk⟩
  let j : Fin 16 := ⟨15 - m.1, by omega⟩
  let nX := (dX.AX m).edges.length; let nY := (dY.AY_rev m).edges.length
  have hlvX : (dX.AX m).verts.length = nX + 1 := (dX.hAX_path m).2.2.1.symm
  have hlvY : (dY.AY_rev m).verts.length = nY + 1 := (dY.hAY_path m).2.2.1.symm
  let LX := (dX.Φ_AX m).length; let LY := (dY.Φ_AY m).length
  have hnode_AX : ∀ v ∈ (dX.AX m).verts, pkg.R_flip.map.IsNode v ↔ R.map.IsNode v := fun v hv => by
    rw [pkg.hR_map]; constructor
    · exact cc_Mtr_isNode_imp_R tr
    · intro hndR
      have hv_nds : v ∈ dX.nds_AX m := (dX.hnds_iff m v).mpr ⟨hv, hndR⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_nds
      have hlen := dX.hnds_len m
      have hX_nd : (ccMRecX ctx).IsNode ((dX.nds_AX m)[k]'hk) := by
        by_cases hkl : k < LX
        · exact ⟨_, (dX.hΦ_st m k hkl hk (by omega)).1⟩
        · have hpos := dX.hΦ_pos m
          have hst := (dX.hΦ_st m (LX - 1) (by omega) (by omega) (by omega)).2
          have heq : (dX.nds_AX m)[LX - 1 + 1]'(by omega) = (dX.nds_AX m)[k]'hk := by congr 1; omega
          exact ⟨_, hst.trans (congrArg some heq)⟩
      exact (tr.hnode_iff _).mpr ((fm.hnode_iff _).mpr (Or.inl hX_nd))
  have hnode_AY : ∀ v ∈ (dY.AY_rev m).verts, pkg.R_flip.map.IsNode v ↔ R.map.IsNode v := fun v hv => by
    rw [pkg.hR_map]; constructor
    · exact cc_Mtr_isNode_imp_R tr
    · intro hndR
      have hv_nds : v ∈ dY.nds_AY m := (dY.hnds_iff m v).mpr ⟨hv, hndR⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_nds
      have hlen := dY.hnds_len m
      have hY_nd : (ccMRecY ctx).IsNode ((dY.nds_AY m)[k]'hk) := by
        by_cases hkl : k < LY
        · exact ⟨_, (dY.hΦ_st m k hkl hk (by omega)).1⟩
        · have hpos := dY.hΦ_pos m
          have hst := (dY.hΦ_st m (LY - 1) (by omega) (by omega) (by omega)).2
          have heq : (dY.nds_AY m)[LY - 1 + 1]'(by omega) = (dY.nds_AY m)[k]'hk := by congr 1; omega
          exact ⟨_, hst.trans (congrArg some heq)⟩
      exact (tr.hnode_iff _).mpr ((fm.hnode_iff _).mpr (Or.inr hY_nd))
  have hfiltX : (dX.AX m).verts.filter (fun v => decide (pkg.R_flip.map.IsNode v)) = dX.nds_AX m :=
    cc_filter_eq_of_sublist_iff (dX.hAX_path m).2.1 (dX.hnds_sub m) _ fun v => by
      simp only [decide_eq_true_eq, dX.hnds_iff m v]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hnode_AX v h1).mpr h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hnode_AX v h1).mp h2⟩⟩
  have hfiltY : (dY.AY_rev m).verts.filter (fun v => decide (pkg.R_flip.map.IsNode v)) = dY.nds_AY m :=
    cc_filter_eq_of_sublist_iff (dY.hAY_path m).2.1 (dY.hnds_sub m) _ fun v => by
      simp only [decide_eq_true_eq, dY.hnds_iff m v]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hnode_AY v h1).mpr h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hnode_AY v h1).mp h2⟩⟩
  have hnd_dR : ¬ pkg.R_flip.map.IsNode (S.graph.n + 16 + m.1) := fun h => by
    rw [pkg.hR_map] at h; have := hR.2.2.1 _ (cc_Mtr_isNode_imp_R tr h); omega
  have hnd_dL : ¬ pkg.R_flip.map.IsNode (S.graph.n + m.1) := fun h => by
    rw [pkg.hR_map] at h; have := hR.2.2.1 _ (cc_Mtr_isNode_imp_R tr h); omega
  have hcycNodes : (nodePositions pkg.R_flip (C_flip m)).map (fun k => (C_flip m).verts[k.1]'k.2) =
      dX.nds_AX m ++ dY.nds_AY m := by
    have h1 : (nodePositions pkg.R_flip (C_flip m)).map (fun k => (C_flip m).verts[k.1]'k.2) =
        (C_flip m).verts.filter (fun v => decide (pkg.R_flip.map.IsNode v)) := by
      unfold nodePositions
      have hmap : (C_flip m).verts = (List.finRange (C_flip m).verts.length).map (fun k => (C_flip m).verts[k.1]'k.2) := by
        apply List.ext_getElem (by simp); intro i h1 h2; simp
      conv_rhs => rw [hmap, List.filter_map]
      rfl
    rw [h1]
    dsimp only [C_flip, cc_flipCycle]
    simp only [List.filter_append, List.filter_cons, List.filter_nil, decide_eq_true_eq,
      hnd_dR, hnd_dL, ↓reduceIte, List.append_nil, hfiltX, hfiltY]
  let ps := nodePositions pkg.R_flip (C_flip m)
  have hps_len : ps.length = LX + 1 + LY + 1 := by
    have := congrArg List.length hcycNodes
    simp only [List.length_map, List.length_append, dX.hnds_len m, dY.hnds_len m] at this
    dsimp only [ps, LX, LY]; omega
  have hΓ_len : ((tr.Γ_tr m).map (fun z => pkg.hT_map.symm ▸ z)).length = LX + 1 + LY + 1 := by
    rw [List.length_map, tr.hΓ_tr_eq m]
    simp only [List.length_append, List.length_ofFn, List.length_singleton, LX, LY]
  have hps_vert : ∀ (q : ℕ) (hq : q < ps.length),
      (C_flip m).verts[(ps[q]'hq).1]'(ps[q]'hq).2 = (dX.nds_AX m ++ dY.nds_AY m)[q]'(by rw [← hcycNodes, List.length_map]; exact hq) := fun q hq => by
    have hg := congrArg (fun l => l[q]?) hcycNodes
    rw [List.getElem?_eq_getElem (by simp; exact hq), List.getElem_map,
        List.getElem?_eq_getElem (by rw [← hcycNodes, List.length_map]; exact hq)] at hg
    exact Option.some.inj hg
  have hV_getX : ∀ k (hk : k ≤ nX), (C_flip m).verts[k]'(by dsimp only [C_flip, cc_flipCycle]; simp [hlvX, hlvY]; omega) =
      (dX.AX m).verts[k]'(by omega) := fun k hk => by
    dsimp only [C_flip, cc_flipCycle]
    rw [List.getElem_append_left (by simp [hlvX, hlvY]; omega),
        List.getElem_append_left (by simp [hlvX]; omega),
        List.getElem_append_left (by omega)]
  have hV_getY : ∀ k (hk : k ≤ nY), (C_flip m).verts[nX + 2 + k]'(by dsimp only [C_flip, cc_flipCycle]; simp [hlvX, hlvY]; omega) =
      (dY.AY_rev m).verts[k]'(by omega) := fun k hk => by
    dsimp only [C_flip, cc_flipCycle]
    rw [List.getElem_append_left (by simp [hlvX, hlvY]; omega),
        List.getElem_append_right (by simp [hlvX])]
    simp only [List.length_append, List.length_singleton, hlvX, show nX + 2 + k - (nX + 1 + 1) = k by omega]
  have hC_nd := hC_cyc.2.2.1
  apply List.ext_getElem (by unfold TracedMap.fullTrace; rw [List.length_ofFn, hps_len, hΓ_len])
  intro q hq1 hq2
  unfold TracedMap.fullTrace at hq1 ⊢; dsimp only at hq1 ⊢
  rw [List.getElem_ofFn, List.getElem_map]
  have hq_ps : q < ps.length := by rw [List.length_ofFn] at hq1; exact hq1
  have hq_next : (q + 1) % ps.length < ps.length := Nat.mod_lt _ (by omega)
  let a := ps[q]'hq_ps
  let b := ps[(q + 1) % ps.length]'hq_next
  have hva : (C_flip m).verts[a.1]'a.2 = (dX.nds_AX m ++ dY.nds_AY m)[q]'(by rw [← hcycNodes, List.length_map]; exact hq_ps) :=
    hps_vert q hq_ps
  have hvb : (C_flip m).verts[b.1]'b.2 = (dX.nds_AX m ++ dY.nds_AY m)[(q + 1) % ps.length]'(by rw [← hcycNodes, List.length_map]; exact hq_next) :=
    hps_vert ((q + 1) % ps.length) hq_next
  have hcell_eq_ord : ∀ (p : Fin pkg.ordList.length) (he_mem : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) ∈
      (pkg.R_flip.cells[p.1 + 1]'(by rw [pkg.hR_cells_len]; omega)).edges),
      Rendition.cycleCellAt pkg.hR_flip hC_cyc a.1 = ⟨p.1 + 1, by rw [pkg.hR_cells_len]; omega⟩ := fun p he_mem => by
    rw [Rendition.cycleCellAt_eq_of_lt pkg.hR_flip hC_cyc a.2]
    exact (Rendition.cellOfEdge_eq_iff pkg.hR_flip _).mpr he_mem
  have hchord_cast : ∀ (p : Fin pkg.ordList.length) (he_mem : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) ∈
      (pkg.R_flip.cells[p.1 + 1]'(by rw [pkg.hR_cells_len]; omega)).edges) (u v : ℕ)
      (h_ne : (Rendition.cycleCellAt pkg.hR_flip hC_cyc a.1).1 ≠ pkg.R_flip.center),
      (pkg.T_flip.cellData (Rendition.cycleCellAt pkg.hR_flip hC_cyc a.1) h_ne).chord u v =
        pkg.hT_map.symm ▸ (tr.ref (pkg.ordList[p.1]'p.2)).chord u v := fun p he_mem u v h_ne => by
    have hce := hcell_eq_ord p he_mem
    have hsubst : ∀ (c₁ c₂ : Fin pkg.R_flip.cells.length) (h₁ : c₁.1 ≠ pkg.R_flip.center) (h₂ : c₂.1 ≠ pkg.R_flip.center),
        c₁ = c₂ → (pkg.T_flip.cellData c₁ h₁).chord u v = (pkg.T_flip.cellData c₂ h₂).chord u v := by
      rintro c₁ _ h₁ h₂ rfl; rfl
    rw [hsubst _ ⟨p.1 + 1, by rw [pkg.hR_cells_len]; omega⟩ h_ne (by dsimp only; rw [pkg.hR_ctr]; omega) hce]
    exact pkg.hT_chord_ord p u v
  by_cases hqX : q < LX
  · have hmod : (q + 1) % ps.length = q + 1 := Nat.mod_eq_of_lt (by omega)
    have hva' : (C_flip m).verts[a.1]'a.2 = (dX.nds_AX m)[q]'(by rw [dX.hnds_len m]; omega) := by
      rw [hva, List.getElem_append_left (by rw [dX.hnds_len m]; omega)]
    have hvb' : (C_flip m).verts[b.1]'b.2 = (dX.nds_AX m)[q + 1]'(by rw [dX.hnds_len m]; omega) := by
      rw [hvb]; simp only [hmod]; rw [List.getElem_append_left (by rw [dX.hnds_len m]; omega)]
    have hqT : q < (dX.Φ_AX_T m).length := (dX.hΦ_len_eq m) ▸ hqX
    obtain ⟨i, hi_ctr, hiX, ⟨ka, hka_e, hka_v, hka_eq, hka_cell⟩, hp1, hp2, hch_T⟩ :=
      dX.hΦ_cell m q hqT (by rw [dX.hnds_len m]; omega) (by rw [dX.hnds_len m]; omega)
    have ha_eq : a.1 = ka := (hC_nd.getElem_inj_iff).mp (hva'.trans (hka_eq.symm.trans (hV_getX ka (by omega)).symm))
    obtain ⟨p, hgp⟩ := hord_ex (.inX i hiX)
    have hge_a : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) =
        idxOfKept ((dX.AX m).edges[ka]'hka_e) ((dX.hAX_path m).2.2.2.2 ⟨ka, hka_e⟩).1 := by
      have h1 : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) =
          (C_flip m).edges[ka]'(by dsimp only [C_flip, cc_flipCycle]; simp; omega) := by congr 1
      rw [h1]; dsimp only [C_flip, cc_flipCycle, idxOfKept]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; exact hka_e), List.getElem_ofFn]
    have hlt_k : idxOfKept ((dX.AX m).edges[ka]'hka_e) ((dX.hAX_path m).2.2.2.2 ⟨ka, hka_e⟩).1 < E_base :=
      List.idxOf_lt_length_iff.mpr ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inl (List.getElem_mem hka_e)⟩)))
    have he_mem : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) ∈
        (pkg.R_flip.cells[p.1 + 1]'(by rw [pkg.hR_cells_len]; omega)).edges := by
      rw [pkg.hR_cell_ord_edges_X p i hiX hgp]
      refine ⟨_, hlt_k, hge_a, ?_⟩
      have hke : pkg.keptList[idxOfKept ((dX.AX m).edges[ka]'hka_e) ((dX.hAX_path m).2.2.2.2 ⟨ka, hka_e⟩).1]'hlt_k =
          ⟨(dX.AX m).edges[ka]'hka_e, ((dX.hAX_path m).2.2.2.2 ⟨ka, hka_e⟩).1⟩ := List.getElem_idxOf hlt_k
      rw [hke]; exact (Rendition.cellOfEdge_eq_iff hR _).mpr hka_cell
    change (pkg.T_flip.cellData (Rendition.cycleCellAt pkg.hR_flip hC_cyc a.1) _).chord
      ((C_flip m).verts[a.1]'a.2) ((C_flip m).verts[b.1]'b.2) = _
    rw [hchord_cast p he_mem, hgp, hva', hvb', tr.hΓ_tr_chordX m q hqX hqT _ _ i hiX hch_T hp1 hp2]
    congr 1; simp only [tr.hΓ_tr_eq m]
    rw [List.getElem_append_left (by simp [LX, LY]; omega), List.getElem_append_left (by simp [LX]; omega),
        List.getElem_append_left (by simp [LX]; exact hqX), List.getElem_ofFn]
  · by_cases hqR : q = LX
    · subst hqR
      have hmod : (LX + 1) % ps.length = LX + 1 := Nat.mod_eq_of_lt (by omega)
      have hva' : (C_flip m).verts[a.1]'a.2 = dX.uR m := by
        rw [hva, List.getElem_append_left (by rw [dX.hnds_len m]; omega)]
        have hgl := (dX.hnds_ends m).2
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [dX.hnds_len m]; omega)] at hgl
        exact (show (dX.nds_AX m)[LX]'(by rw [dX.hnds_len m]; omega) =
          (dX.nds_AX m)[(dX.nds_AX m).length - 1]'(by rw [dX.hnds_len m]; omega) by congr 1; rw [dX.hnds_len m]; omega).trans
          (Option.some.inj hgl)
      have hvb' : (C_flip m).verts[b.1]'b.2 = dY.vR m := by
        rw [hvb]; simp only [hmod]; rw [List.getElem_append_right (by rw [dX.hnds_len m])]
        have hsub0 : LX + 1 - (dX.nds_AX m).length = 0 := by rw [dX.hnds_len m]; omega
        simp only [hsub0]
        have hhd := (dY.hnds_ends m).1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [dY.hnds_len m]; omega)] at hhd
        exact Option.some.inj hhd
      have hlastX : (C_flip m).verts[nX]'(by dsimp only [C_flip, cc_flipCycle]; simp [hlvX, hlvY]; omega) = dX.uR m := by
        rw [hV_getX nX le_rfl,
          show (dX.AX m).verts[nX]'(by omega) = (dX.AX m).verts[(dX.AX m).verts.length - 1]'(by omega) by congr 1; omega,
          path_verts_last_nf (dX.hAX_path m).1, (dX.hAX_ends m).2]
      have ha_eq : a.1 = nX := (hC_nd.getElem_inj_iff).mp (hva'.trans hlastX.symm)
      obtain ⟨p, hgp⟩ := hord_ex (.rungR j)
      have hge_a : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) = E_base + 32 + 2 * j.1 := by
        have h1 : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) =
            (C_flip m).edges[nX]'(by dsimp only [C_flip, cc_flipCycle]; simp; omega) := by congr 1
        rw [h1]; dsimp only [C_flip, cc_flipCycle]
        rw [List.getElem_append_left (by simp [nX]), List.getElem_append_left (by simp [nX]),
            List.getElem_append_right (by simp [nX])]
        simp [nX, j, E_base]
      have he_mem : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) ∈
          (pkg.R_flip.cells[p.1 + 1]'(by rw [pkg.hR_cells_len]; omega)).edges := by
        rw [pkg.hR_cell_ord_edges_R p j hgp, hge_a]; simp [E_base]
      change (pkg.T_flip.cellData (Rendition.cycleCellAt pkg.hR_flip hC_cyc a.1) _).chord
        ((C_flip m).verts[a.1]'a.2) ((C_flip m).verts[b.1]'b.2) = _
      rw [hchord_cast p he_mem, hgp, hva', hvb']
      have hm_eq : (⟨15 - j.1, by omega⟩ : Fin 16) = m := Fin.ext (by dsimp only [j]; have := m.2; omega)
      have hchR : (tr.ref (.rungR j)).chord (dX.uR m) (dY.vR m) = tr.chR j := by
        simpa only [hm_eq] using tr.hchR_eq j
      rw [hchR]; congr 1; simp only [tr.hΓ_tr_eq m]
      rw [List.getElem_append_left (by simp [LX, LY]), List.getElem_append_left (by simp [LX]),
          List.getElem_append_right (by simp [LX])]
      simp [LX, j]
    · by_cases hqY : q < LX + 1 + LY
      · let r := q - (LX + 1)
        have hrY : r < LY := by omega
        have hmod : (q + 1) % ps.length = q + 1 := Nat.mod_eq_of_lt (by omega)
        have hva' : (C_flip m).verts[a.1]'a.2 = (dY.nds_AY m)[r]'(by rw [dY.hnds_len m]; omega) := by
          rw [hva, List.getElem_append_right (by rw [dX.hnds_len m]; omega)]
          congr 1; rw [dX.hnds_len m]
        have hvb' : (C_flip m).verts[b.1]'b.2 = (dY.nds_AY m)[r + 1]'(by rw [dY.hnds_len m]; omega) := by
          rw [hvb]; simp only [hmod]; rw [List.getElem_append_right (by rw [dX.hnds_len m]; omega)]
          congr 1; rw [dX.hnds_len m]; omega
        have hrT : r < (dY.Φ_AY_T m).length := (dY.hΦ_len_eq m) ▸ hrY
        obtain ⟨i, hi_ctr, hiY, ⟨ka, hka_e, hka_v, hka_eq, hka_cell⟩, hp1, hp2, hch_T⟩ :=
          dY.hΦ_cell m r hrT (by rw [dY.hnds_len m]; omega) (by rw [dY.hnds_len m]; omega)
        have ha_eq : a.1 = nX + 2 + ka :=
          (hC_nd.getElem_inj_iff).mp (hva'.trans (hka_eq.symm.trans (hV_getY ka (by omega)).symm))
        obtain ⟨p, hgp⟩ := hord_ex (.inY i hiY)
        have hge_a : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) =
            idxOfKept ((dY.AY_rev m).edges[ka]'hka_e) ((dY.hAY_path m).2.2.2.2 ⟨ka, hka_e⟩).1 := by
          have h1 : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) =
              (C_flip m).edges[nX + 2 + ka]'(by dsimp only [C_flip, cc_flipCycle]; simp; omega) := by congr 1
          rw [h1]; dsimp only [C_flip, cc_flipCycle, idxOfKept]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [nX]
        have hlt_k : idxOfKept ((dY.AY_rev m).edges[ka]'hka_e) ((dY.hAY_path m).2.2.2.2 ⟨ka, hka_e⟩).1 < E_base :=
          List.idxOf_lt_length_iff.mpr ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inr (List.getElem_mem hka_e)⟩)))
        have he_mem : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) ∈
            (pkg.R_flip.cells[p.1 + 1]'(by rw [pkg.hR_cells_len]; omega)).edges := by
          rw [pkg.hR_cell_ord_edges_Y p i hiY hgp]
          refine ⟨_, hlt_k, hge_a, ?_⟩
          have hke : pkg.keptList[idxOfKept ((dY.AY_rev m).edges[ka]'hka_e) ((dY.hAY_path m).2.2.2.2 ⟨ka, hka_e⟩).1]'hlt_k =
              ⟨(dY.AY_rev m).edges[ka]'hka_e, ((dY.hAY_path m).2.2.2.2 ⟨ka, hka_e⟩).1⟩ := List.getElem_idxOf hlt_k
          rw [hke]; exact (Rendition.cellOfEdge_eq_iff hR _).mpr hka_cell
        change (pkg.T_flip.cellData (Rendition.cycleCellAt pkg.hR_flip hC_cyc a.1) _).chord
          ((C_flip m).verts[a.1]'a.2) ((C_flip m).verts[b.1]'b.2) = _
        rw [hchord_cast p he_mem, hgp, hva', hvb', tr.hΓ_tr_chordY m r hrY hrT _ _ i hiY hch_T hp1 hp2]
        congr 1; simp only [tr.hΓ_tr_eq m]
        rw [List.getElem_append_left (by simp [LX, LY]; omega), List.getElem_append_right (by simp [LX]; omega)]
        simp [LX, r]
      · have hqL : q = LX + 1 + LY := by omega
        subst hqL
        have hmod : (LX + 1 + LY + 1) % ps.length = 0 := by rw [← hps_len, Nat.mod_self]
        have hva' : (C_flip m).verts[a.1]'a.2 = dY.vL m := by
          rw [hva, List.getElem_append_right (by rw [dX.hnds_len m]; omega)]
          have hgl := (dY.hnds_ends m).2
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [dY.hnds_len m]; omega)] at hgl
          exact (show (dY.nds_AY m)[LX + 1 + LY - (dX.nds_AX m).length]'(by rw [dX.hnds_len m, dY.hnds_len m]; omega) =
            (dY.nds_AY m)[(dY.nds_AY m).length - 1]'(by rw [dY.hnds_len m]; omega) by
              congr 1; rw [dX.hnds_len m, dY.hnds_len m]; omega).trans (Option.some.inj hgl)
        have hvb' : (C_flip m).verts[b.1]'b.2 = dX.uL m := by
          rw [hvb]; simp only [hmod]; rw [List.getElem_append_left (by rw [dX.hnds_len m]; omega)]
          have hhd := (dX.hnds_ends m).1
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [dX.hnds_len m]; omega)] at hhd
          exact Option.some.inj hhd
        have hlastY : (C_flip m).verts[nX + 2 + nY]'(by dsimp only [C_flip, cc_flipCycle]; simp [hlvX, hlvY]; omega) = dY.vL m := by
          rw [hV_getY nY le_rfl,
            show (dY.AY_rev m).verts[nY]'(by omega) = (dY.AY_rev m).verts[(dY.AY_rev m).verts.length - 1]'(by omega) by congr 1; omega,
            path_verts_last_nf (dY.hAY_path m).1, (dY.hAY_ends m).2]
        have ha_eq : a.1 = nX + 2 + nY := (hC_nd.getElem_inj_iff).mp (hva'.trans hlastY.symm)
        obtain ⟨p, hgp⟩ := hord_ex (.rungL j)
        have hge_a : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) = E_base + 2 * j.1 := by
          have h1 : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) =
              (C_flip m).edges[nX + 2 + nY]'(by dsimp only [C_flip, cc_flipCycle]; simp; omega) := by congr 1
          rw [h1]; dsimp only [C_flip, cc_flipCycle]
          rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil, nX, nY]; omega)]
          simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil, nX, nY,
            show nX + 2 + nY - (nX + 2 + nY) = 0 by omega, List.getElem_cons_zero]
          rfl
        have he_mem : (C_flip m).edges[a.1]'(hC_cyc.2.1.symm ▸ a.2) ∈
            (pkg.R_flip.cells[p.1 + 1]'(by rw [pkg.hR_cells_len]; omega)).edges := by
          rw [pkg.hR_cell_ord_edges_L p j hgp, hge_a]; simp [E_base]
        change (pkg.T_flip.cellData (Rendition.cycleCellAt pkg.hR_flip hC_cyc a.1) _).chord
          ((C_flip m).verts[a.1]'a.2) ((C_flip m).verts[b.1]'b.2) = _
        rw [hchord_cast p he_mem, hgp, hva', hvb']
        have hm_eq : (⟨15 - j.1, by omega⟩ : Fin 16) = m := Fin.ext (by dsimp only [j]; have := m.2; omega)
        have hchL : (tr.ref (.rungL j)).chord (dY.vL m) (dX.uL m) = tr.chL j := by
          simpa only [hm_eq] using tr.hchL_eq j
        rw [hchL]; congr 1; simp only [tr.hΓ_tr_eq m]
        rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_singleton, LX, LY]; omega)]
        simp only [List.length_append, List.length_ofFn, List.length_singleton, LX, LY,
          show LX + 1 + LY - (LX + 1 + LY) = 0 by omega, List.getElem_singleton]
        rfl

/-- Step 2 of `cc_build_flipNest`: assemble the 16-cycle nest `C_flip`, prove
`T_flip.fullTrace (C_flip m) = tr.Γ_tr m`, verify `hN_flip`, `hPX_last_I0`, `hPY_last_I0`, and
prove the `CI'_14` edge-endpoint pullback. -/
public theorem cc_build_flipNest {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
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
    (hQ_cc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx)
    (fm : FlipMapData hs18 ctx dX dY) (tr : FlipTracedMapData hs18 fm) :
    Nonempty (FlipNestData hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr) := by
  classical
  have hw2 : 2 ≤ w := by omega
  obtain ⟨pkg⟩ := cc_build_flipRendPkg hS hCyl hs18 hP hZ_CI0 hpO_noZ hw' hsk_hi hclean
    hQ_len hQ_props hQ_cc hIso ctx dX dY fm tr
  have hord_ex : ∀ idx : FlipOrdIdx ctx, ∃ p : Fin pkg.ordList.length, pkg.ordList[p.1]'p.2 = idx := fun idx =>
    let ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp (pkg.hord_all idx); ⟨⟨k, hk⟩, hgk⟩
  let E_base := pkg.keptList.length
  let SZ := deleteVertsSociety S Z
  let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
  let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
  -- Helper: map an original edge of `AX m` or `AY_rev m` to its index in `pkg.keptList`:
  let idxOfKept (e : ℕ) (he : e < S.graph.m) : ℕ := pkg.keptList.idxOf ⟨e, he⟩
  -- Build the 16 cycles `C_flip : Fin 16 → Cycle`:
  let C_flip : Fin 16 → Cycle := cc_flipCycle pkg
  -- Disjointness of `(dX.AX m).verts` and `(dY.AY_rev m).verts`:
  have hAX_AY_disj : ∀ m : Fin 16, ∀ v ∈ (dX.AX m).verts, v ∉ (dY.AY_rev m).verts := by
    intro m v hvX hvY
    have hAX_pos : 0 < (dX.AX m).edges.length := by
      have h1 := dX.hΦ_pos m; have h2 := dX.hnds_len m
      have h3 := (dX.hnds_sub m).length_le; have h4 := (dX.hAX_path m).2.2.1; omega
    have hAY_pos : 0 < (dY.AY_rev m).edges.length := by
      have h1 := dY.hΦ_pos m; have h2 := dY.hnds_len m
      have h3 := (dY.hnds_sub m).length_le; have h4 := (dY.hAY_path m).2.2.1; omega
    -- Any vertex of a nonempty path is an endpoint of some edge of that path:
    have hvert_in_cell : ∀ {Q₀ : Path}, Q₀.IsPathIn S.graph {u | u < S.graph.n} {e | e < S.graph.m} →
        0 < Q₀.edges.length → ∀ u ∈ Q₀.verts, ∃ (e : ℕ) (he : e < S.graph.m),
          e ∈ Q₀.edges ∧ u ∈ R.cells[Rendition.cellOfEdge hR he].verts := by
      intro Q₀ hQ₀ hpos u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      have hlen := hQ₀.2.2.1
      by_cases hkl : k < Q₀.edges.length
      · obtain ⟨hlt, _, hjo⟩ := hQ₀.2.2.2.2 ⟨k, hkl⟩
        rw [List.getD_eq_getElem Q₀.verts 0 hk, List.getD_eq_getElem Q₀.verts 0 (by omega)] at hjo
        obtain ⟨_, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR hlt)
        refine ⟨Q₀.edges[k]'hkl, hlt, List.getElem_mem hkl, ?_⟩
        rcases hjo with ⟨ha, _⟩ | ⟨_, hb⟩ <;> [exact ha ▸ h1; exact hb ▸ h2]
      · obtain ⟨hlt, _, hjo⟩ := hQ₀.2.2.2.2 ⟨Q₀.edges.length - 1, by omega⟩
        rw [List.getD_eq_getElem Q₀.verts 0 (by omega), List.getD_eq_getElem Q₀.verts 0 (by omega)] at hjo
        obtain ⟨_, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR hlt)
        have hkeq : Q₀.verts[Q₀.edges.length - 1 + 1]'(by omega) = Q₀.verts[k]'hk := by congr 1; omega
        refine ⟨Q₀.edges[Q₀.edges.length - 1]'(by omega), hlt, List.getElem_mem _, ?_⟩
        rcases hjo with ⟨_, hb⟩ | ⟨ha, _⟩ <;> [exact hkeq ▸ hb ▸ h2; exact hkeq ▸ ha ▸ h1]
    obtain ⟨eX, heX, hmX, hv_cX⟩ := hvert_in_cell (dX.hAX_path m) hAX_pos v hvX
    obtain ⟨eY, heY, hmY, hv_cY⟩ := hvert_in_cell (dY.hAY_path m) hAY_pos v hvY
    exact cc_inRecX_inRecY_verts_disj hCyl ctx (dX.hAX_edges_inRec m eX heX hmX)
      (dY.hAY_edges_inRec m eY heY hmY) hv_cX hv_cY
  -- Verify `C_flip m` is a simple cycle in `pkg.S_flip.graph`, grounded, and avoids center `0`:
  have hC_cyc : ∀ m : Fin 16, (C_flip m).IsCycleIn pkg.S_flip.graph := by
    intro m
    let j : Fin 16 := ⟨15 - m.1, by omega⟩
    let nX := (dX.AX m).edges.length; let nY := (dY.AY_rev m).edges.length
    have hlvX : (dX.AX m).verts.length = nX + 1 := (dX.hAX_path m).2.2.1.symm
    have hlvY : (dY.AY_rev m).verts.length = nY + 1 := (dY.hAY_path m).2.2.1.symm
    have hlenV : (C_flip m).verts.length = nX + 2 + nY + 2 := by
      dsimp only [C_flip, cc_flipCycle]; simp only [List.length_append, List.length_singleton, hlvX, hlvY]; omega
    have hlenE : (C_flip m).edges.length = (C_flip m).verts.length := by
      dsimp only [C_flip, cc_flipCycle]; simp only [List.length_append, List.length_ofFn, List.length_cons,
        List.length_nil, hlvX, hlvY]; omega
    have hndV : (C_flip m).verts.Nodup := by
      dsimp only [C_flip, cc_flipCycle]
      simp only [List.nodup_append, List.nodup_singleton, List.mem_append, List.mem_singleton]
      refine ⟨⟨⟨(dX.hAX_path m).2.1, trivial, fun a ha _ h => by
        have hlt : a < S.graph.n := (dX.hAX_path m).2.2.2.1 _ ha; omega⟩, (dY.hAY_path m).2.1, ?_⟩, trivial, ?_⟩
      · intro a ha b hb hab; subst hab
        rcases ha with haX | rfl
        · exact hAX_AY_disj m _ haX hb
        · have hlt : S.graph.n + 16 + m.1 < S.graph.n := (dY.hAY_path m).2.2.2.1 _ hb; omega
      · intro a ha _ h
        rcases ha with (haX | heq) | haY
        · have hlt : a < S.graph.n := (dX.hAX_path m).2.2.2.1 _ haX; omega
        · omega
        · have hlt : a < S.graph.n := (dY.hAY_path m).2.2.2.1 _ haY; omega
    have hex_lt : ∀ k (hk : k < nX), idxOfKept ((dX.AX m).edges[k]'hk) ((dX.hAX_path m).2.2.2.2 ⟨k, hk⟩).1 < E_base := fun k hk =>
      List.idxOf_lt_length_iff.mpr ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inl (List.getElem_mem hk)⟩)))
    have hey_lt : ∀ k (hk : k < nY), idxOfKept ((dY.AY_rev m).edges[k]'hk) ((dY.hAY_path m).2.2.2.2 ⟨k, hk⟩).1 < E_base := fun k hk =>
      List.idxOf_lt_length_iff.mpr ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inr (List.getElem_mem hk)⟩)))
    have hndE : (C_flip m).edges.Nodup := by
      have hnd_eX : (dX.AX m).edges.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        have hpa := (dX.hAX_path m).2.2.2.2 a; have hpb := (dX.hAX_path m).2.2.2.2 b
        simp only [Fin.getElem_fin] at hpa hpb
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hpa hpb
        have hje : S.graph.edge ⟨(dX.AX m).edges[a.1]'a.2, hpa.1⟩ = S.graph.edge ⟨(dX.AX m).edges[b.1]'b.2, hpb.1⟩ := by
          congr 1; exact Fin.ext hab
        have hpa2 := hpa.2.2; rw [hje] at hpa2
        have hinj : ∀ {i j hi hj}, (dX.AX m).verts[i]'hi = (dX.AX m).verts[j]'hj → i = j :=
          fun h => ((dX.hAX_path m).2.1.getElem_inj_iff).mp h
        rcases hpa2 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hpb.2.2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
        · exact Fin.ext (hinj (h11.symm.trans h21))
        · have := hinj (h11.symm.trans h21); have := hinj (h12.symm.trans h22); omega
        · have := hinj (h11.symm.trans h21); have := hinj (h12.symm.trans h22); omega
        · exact Fin.ext (by have := hinj (h11.symm.trans h21); omega)
      have hnd_eY : (dY.AY_rev m).edges.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        have hpa := (dY.hAY_path m).2.2.2.2 a; have hpb := (dY.hAY_path m).2.2.2.2 b
        simp only [Fin.getElem_fin] at hpa hpb
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hpa hpb
        have hje : S.graph.edge ⟨(dY.AY_rev m).edges[a.1]'a.2, hpa.1⟩ = S.graph.edge ⟨(dY.AY_rev m).edges[b.1]'b.2, hpb.1⟩ := by
          congr 1; exact Fin.ext hab
        have hpa2 := hpa.2.2; rw [hje] at hpa2
        have hinj : ∀ {i j hi hj}, (dY.AY_rev m).verts[i]'hi = (dY.AY_rev m).verts[j]'hj → i = j :=
          fun h => ((dY.hAY_path m).2.1.getElem_inj_iff).mp h
        rcases hpa2 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hpb.2.2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
        · exact Fin.ext (hinj (h11.symm.trans h21))
        · have := hinj (h11.symm.trans h21); have := hinj (h12.symm.trans h22); omega
        · have := hinj (h11.symm.trans h21); have := hinj (h12.symm.trans h22); omega
        · exact Fin.ext (by have := hinj (h11.symm.trans h21); omega)
      have hidx_inj : ∀ {e₁ e₂ : Fin S.graph.m}, e₁ ∈ pkg.keptList → e₂ ∈ pkg.keptList →
          pkg.keptList.idxOf e₁ = pkg.keptList.idxOf e₂ → e₁ = e₂ := fun h1 h2 heq => by
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h1)
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h2)
        rw [← g1, ← g2]; congr 1
      have hnd2 : ∀ x y : ℕ, x ≠ y → [x, y].Nodup := fun x y h => by simp [h]
      dsimp only [C_flip, cc_flipCycle]
      simp only [List.nodup_append, List.mem_append, List.mem_ofFn,
        List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨⟨?_, hnd2 _ _ (by omega), ?_⟩, ?_, ?_⟩, hnd2 _ _ (by omega), ?_⟩
      · rw [List.nodup_iff_injective_getElem]
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        simp only [List.length_ofFn] at ha hb; simp only [List.getElem_ofFn] at hab
        have hfe := hidx_inj ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inl (List.getElem_mem ha)⟩)))
          ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inl (List.getElem_mem hb)⟩))) hab
        exact Fin.ext ((hnd_eX.getElem_inj_iff).mp (congrArg Fin.val hfe))
      · rintro _ ⟨k, rfl⟩ _ (rfl | rfl) heq <;> [have h := hex_lt k.1 k.2; have h := hex_lt k.1 k.2] <;>
          (dsimp only [idxOfKept, E_base] at h; omega)
      · rw [List.nodup_iff_injective_getElem]
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        simp only [List.length_ofFn] at ha hb; simp only [List.getElem_ofFn] at hab
        have hfe := hidx_inj ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inr (List.getElem_mem ha)⟩)))
          ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inr (List.getElem_mem hb)⟩))) hab
        exact Fin.ext ((hnd_eY.getElem_inj_iff).mp (congrArg Fin.val hfe))
      · rintro _ (⟨k, rfl⟩ | (rfl | rfl)) _ ⟨k', rfl⟩ heq
        · have hfe := hidx_inj ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inl (List.getElem_mem k.2)⟩)))
            ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inr (List.getElem_mem k'.2)⟩))) heq
          have h1 := dX.hAX_edges_inRec m _ ((dX.hAX_path m).2.2.2.2 k).1 (List.getElem_mem k.2)
          have h2 := dY.hAY_edges_inRec m _ ((dY.hAY_path m).2.2.2.2 k').1 (List.getElem_mem k'.2)
          exact inRecX_disj_inRecY ctx h1 (by convert h2 using 2; exact congrArg Fin.val hfe)
        · have h := hey_lt k'.1 k'.2; dsimp only [idxOfKept, E_base] at h; omega
        · have h := hey_lt k'.1 k'.2; dsimp only [idxOfKept, E_base] at h; omega
      · rintro _ ((⟨k, rfl⟩ | (rfl | rfl)) | ⟨k, rfl⟩) _ (rfl | rfl) heq
        · have h := hex_lt k.1 k.2; dsimp only [idxOfKept, E_base] at h; omega
        · have h := hex_lt k.1 k.2; dsimp only [idxOfKept, E_base] at h; omega
        · have := j.2; omega
        · have := j.2; omega
        · have := j.2; omega
        · have := j.2; omega
        · have h := hey_lt k.1 k.2; dsimp only [idxOfKept, E_base] at h; omega
        · have h := hey_lt k.1 k.2; dsimp only [idxOfKept, E_base] at h; omega
    refine ⟨by omega, hlenE, hndV, hndE, ?_, ?_⟩
    · intro v hv
      dsimp only [C_flip, cc_flipCycle] at hv; simp only [List.mem_append, List.mem_singleton] at hv
      rw [pkg.hG_n]
      rcases hv with ((hvX | rfl) | hvY) | rfl
      · have hlt : v < S.graph.n := (dX.hAX_path m).2.2.2.1 _ hvX; omega
      · omega
      · have hlt : v < S.graph.n := (dY.hAY_path m).2.2.2.1 _ hvY; omega
      · omega
    · intro ⟨q, hq⟩
      simp only [Fin.getElem_fin]
      have hqV : q < (C_flip m).verts.length := hlenE ▸ hq
      have hV_get0 : (C_flip m).verts[0]'(by omega) = dX.uL m := by
        simp only [C_flip, cc_flipCycle]
        rw [List.getElem_append_left (by simp [hlvX, hlvY]),
            List.getElem_append_left (by simp [hlvX]),
            List.getElem_append_left (by omega), path_verts_zero_nf (dX.hAX_path m).1, (dX.hAX_ends m).1]
      have hV_getX : ∀ k (hk : k ≤ nX), (C_flip m).verts[k]'(by omega) = (dX.AX m).verts[k]'(by omega) := fun k hk => by
        simp only [C_flip, cc_flipCycle]
        rw [List.getElem_append_left (by simp [hlvX, hlvY]; omega),
            List.getElem_append_left (by simp [hlvX]; omega),
            List.getElem_append_left (by omega)]
      have hV_getdR : (C_flip m).verts[nX + 1]'(by omega) = S.graph.n + 16 + m.1 := by
        simp only [C_flip, cc_flipCycle]
        rw [List.getElem_append_left (by simp [hlvX, hlvY]),
            List.getElem_append_left (by simp [hlvX]),
            List.getElem_append_right (by omega)]
        simp [hlvX]
      have hV_getY : ∀ k (hk : k ≤ nY), (C_flip m).verts[nX + 2 + k]'(by omega) = (dY.AY_rev m).verts[k]'(by omega) := fun k hk => by
        simp only [C_flip, cc_flipCycle]
        rw [List.getElem_append_left (by simp [hlvX, hlvY]; omega),
            List.getElem_append_right (by simp [hlvX])]
        simp only [List.length_append, List.length_singleton, hlvX,
          show nX + 2 + k - (nX + 1 + 1) = k by omega]
      have hV_getdL : (C_flip m).verts[nX + 2 + nY + 1]'(by omega) = S.graph.n + m.1 := by
        simp only [C_flip, cc_flipCycle]
        rw [List.getElem_append_right (by simp [hlvX, hlvY]; omega)]
        simp only [List.length_append, List.length_singleton, hlvX, hlvY,
          show nX + 2 + nY + 1 - (nX + 1 + 1 + (nY + 1)) = 0 by omega, List.getElem_singleton]
      rw [List.getD_eq_getElem _ _ hqV, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
      by_cases hqX : q < nX
      · have hge : (C_flip m).edges[q]'hq = idxOfKept ((dX.AX m).edges[q]'hqX) ((dX.hAX_path m).2.2.2.2 ⟨q, hqX⟩).1 := by
          simp only [C_flip, cc_flipCycle]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; exact hqX), List.getElem_ofFn]
        have hlt_k := hex_lt q hqX
        refine ⟨by rw [hge, pkg.hG_m]; omega, ?_⟩
        have heq_f : pkg.S_flip.graph.edge ⟨(C_flip m).edges[q]'hq, by rw [hge, pkg.hG_m]; omega⟩ =
            S.graph.edge ⟨(dX.AX m).edges[q]'hqX, ((dX.hAX_path m).2.2.2.2 ⟨q, hqX⟩).1⟩ := by
          have h1 : (⟨(C_flip m).edges[q]'hq, by rw [hge, pkg.hG_m]; omega⟩ : Fin pkg.S_flip.graph.m) =
              ⟨idxOfKept ((dX.AX m).edges[q]'hqX) ((dX.hAX_path m).2.2.2.2 ⟨q, hqX⟩).1, by rw [pkg.hG_m]; omega⟩ :=
            Fin.ext hge
          rw [h1, pkg.hG_edge_base _ hlt_k]; congr 1; exact List.getElem_idxOf hlt_k
        have hmod : (q + 1) % (C_flip m).verts.length = q + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, hV_getX q (by omega), hV_getX (q + 1) (by omega), heq_f]
        have hjo := ((dX.hAX_path m).2.2.2.2 ⟨q, hqX⟩).2.2
        rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hjo
      · by_cases hqR1 : q = nX
        · subst hqR1
          have hge : (C_flip m).edges[nX]'hq = E_base + 32 + 2 * j.1 := by
            simp only [C_flip, cc_flipCycle]
            rw [List.getElem_append_left (by simp [nX]), List.getElem_append_left (by simp [nX]),
                List.getElem_append_right (by simp [nX])]
            simp [nX, j, E_base]
          refine ⟨by rw [hge, pkg.hG_m]; have := j.2; omega, ?_⟩
          have heq_f : pkg.S_flip.graph.edge ⟨(C_flip m).edges[nX]'hq, by rw [hge, pkg.hG_m]; have := j.2; omega⟩ =
              (dX.uR m, S.graph.n + 16 + m.1) := by
            have h1 : (⟨(C_flip m).edges[nX]'hq, by rw [hge, pkg.hG_m]; have := j.2; omega⟩ : Fin pkg.S_flip.graph.m) =
                ⟨E_base + 32 + 2 * j.1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext hge
            rw [h1, pkg.hG_edge_rungR1 j]
            have hm_eq : (⟨15 - j.1, by omega⟩ : Fin 16) = m := Fin.ext (by dsimp only [j]; have := m.2; omega)
            have hm_val : 15 - j.1 = m.1 := by dsimp only [j]; have := m.2; omega
            simp only [hm_eq, hm_val]
          have hmod : (nX + 1) % (C_flip m).verts.length = nX + 1 := Nat.mod_eq_of_lt (by omega)
          have hlast : (dX.AX m).verts[nX]'(by omega) = dX.uR m := by
            rw [show (dX.AX m).verts[nX]'(by omega) = (dX.AX m).verts[(dX.AX m).verts.length - 1]'(by omega) by congr 1; omega,
              path_verts_last_nf (dX.hAX_path m).1, (dX.hAX_ends m).2]
          simp only [hmod, hV_getX nX le_rfl, hV_getdR, hlast, heq_f]
          exact Or.inl ⟨rfl, rfl⟩
        · by_cases hqR2 : q = nX + 1
          · subst hqR2
            have hge : (C_flip m).edges[nX + 1]'hq = E_base + 32 + 2 * j.1 + 1 := by
              simp only [C_flip, cc_flipCycle]
              rw [List.getElem_append_left (by simp [nX]), List.getElem_append_left (by simp [nX]),
                  List.getElem_append_right (by simp [nX])]
              simp [nX, j, E_base]
            refine ⟨by rw [hge, pkg.hG_m]; have := j.2; omega, ?_⟩
            have heq_f : pkg.S_flip.graph.edge ⟨(C_flip m).edges[nX + 1]'hq, by rw [hge, pkg.hG_m]; have := j.2; omega⟩ =
                (S.graph.n + 16 + m.1, dY.vR m) := by
              have h1 : (⟨(C_flip m).edges[nX + 1]'hq, by rw [hge, pkg.hG_m]; have := j.2; omega⟩ : Fin pkg.S_flip.graph.m) =
                  ⟨E_base + 32 + 2 * j.1 + 1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext hge
              rw [h1, pkg.hG_edge_rungR2 j]
              have hm_eq : (⟨15 - j.1, by omega⟩ : Fin 16) = m := Fin.ext (by dsimp only [j]; have := m.2; omega)
              have hm_val : 15 - j.1 = m.1 := by dsimp only [j]; have := m.2; omega
              simp only [hm_eq, hm_val]
            have hmod : (nX + 1 + 1) % (C_flip m).verts.length = nX + 2 + 0 := Nat.mod_eq_of_lt (by omega)
            have hfirst : (dY.AY_rev m).verts[0]'(by omega) = dY.vR m :=
              (path_verts_zero_nf (dY.hAY_path m).1).trans (dY.hAY_ends m).1
            simp only [hmod, hV_getdR, hV_getY 0 (Nat.zero_le _), hfirst, heq_f]
            exact Or.inl ⟨rfl, rfl⟩
          · by_cases hqY : q < nX + 2 + nY
            · let ky := q - (nX + 2)
              have hky : ky < nY := by omega
              have hge : (C_flip m).edges[q]'hq = idxOfKept ((dY.AY_rev m).edges[ky]'hky) ((dY.hAY_path m).2.2.2.2 ⟨ky, hky⟩).1 := by
                simp only [C_flip, cc_flipCycle]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                simp [nX, ky, idxOfKept]
              have hlt_k := hey_lt ky hky
              refine ⟨by rw [hge, pkg.hG_m]; omega, ?_⟩
              have heq_f : pkg.S_flip.graph.edge ⟨(C_flip m).edges[q]'hq, by rw [hge, pkg.hG_m]; omega⟩ =
                  S.graph.edge ⟨(dY.AY_rev m).edges[ky]'hky, ((dY.hAY_path m).2.2.2.2 ⟨ky, hky⟩).1⟩ := by
                have h1 : (⟨(C_flip m).edges[q]'hq, by rw [hge, pkg.hG_m]; omega⟩ : Fin pkg.S_flip.graph.m) =
                    ⟨idxOfKept ((dY.AY_rev m).edges[ky]'hky) ((dY.hAY_path m).2.2.2.2 ⟨ky, hky⟩).1, by rw [pkg.hG_m]; omega⟩ :=
                  Fin.ext hge
                rw [h1, pkg.hG_edge_base _ hlt_k]; congr 1; exact List.getElem_idxOf hlt_k
              have hmod : (q + 1) % (C_flip m).verts.length = nX + 2 + (ky + 1) := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hqeq : q = nX + 2 + ky := by omega
              have hv1 : (C_flip m).verts[q]'hqV = (dY.AY_rev m).verts[ky]'(by omega) := by
                simpa only [hqeq] using hV_getY ky (by omega)
              have hv2 : (C_flip m).verts[(q + 1) % (C_flip m).verts.length]'(Nat.mod_lt _ (by omega)) =
                  (dY.AY_rev m).verts[ky + 1]'(by omega) := by
                simpa only [hmod] using hV_getY (ky + 1) (by omega)
              rw [hv1, hv2, heq_f]
              have hjo := ((dY.hAY_path m).2.2.2.2 ⟨ky, hky⟩).2.2
              rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hjo
            · by_cases hqL1 : q = nX + 2 + nY
              · subst hqL1
                have hge : (C_flip m).edges[nX + 2 + nY]'hq = E_base + 2 * j.1 := by
                  simp only [C_flip, cc_flipCycle]
                  rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil, nX, nY]; omega)]
                  simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil, nX, nY,
                    show nX + 2 + nY - (nX + 2 + nY) = 0 by omega, List.getElem_cons_zero]
                  rfl
                refine ⟨by rw [hge, pkg.hG_m]; have := j.2; omega, ?_⟩
                have heq_f : pkg.S_flip.graph.edge ⟨(C_flip m).edges[nX + 2 + nY]'hq, by rw [hge, pkg.hG_m]; have := j.2; omega⟩ =
                    (dY.vL m, S.graph.n + m.1) := by
                  have h1 : (⟨(C_flip m).edges[nX + 2 + nY]'hq, by rw [hge, pkg.hG_m]; have := j.2; omega⟩ : Fin pkg.S_flip.graph.m) =
                      ⟨E_base + 2 * j.1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext hge
                  rw [h1, pkg.hG_edge_rungL1 j]
                  have hm_eq : (⟨15 - j.1, by omega⟩ : Fin 16) = m := Fin.ext (by dsimp only [j]; have := m.2; omega)
                  have hm_val : 15 - j.1 = m.1 := by dsimp only [j]; have := m.2; omega
                  simp only [hm_eq, hm_val]
                have hmod : (nX + 2 + nY + 1) % (C_flip m).verts.length = nX + 2 + nY + 1 := Nat.mod_eq_of_lt (by omega)
                have hlast : (dY.AY_rev m).verts[nY]'(by omega) = dY.vL m := by
                  rw [show (dY.AY_rev m).verts[nY]'(by omega) = (dY.AY_rev m).verts[(dY.AY_rev m).verts.length - 1]'(by omega) by congr 1; omega,
                    path_verts_last_nf (dY.hAY_path m).1, (dY.hAY_ends m).2]
                simp only [hmod, hV_getY nY le_rfl, hV_getdL, hlast, heq_f]
                exact Or.inl ⟨rfl, rfl⟩
              · have hqL2 : q = nX + 2 + nY + 1 := by omega
                subst hqL2
                have hge : (C_flip m).edges[nX + 2 + nY + 1]'hq = E_base + 2 * j.1 + 1 := by
                  simp only [C_flip, cc_flipCycle]
                  rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil, nX, nY]; omega)]
                  simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil, nX, nY,
                    show nX + 2 + nY + 1 - (nX + 2 + nY) = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
                  rfl
                refine ⟨by rw [hge, pkg.hG_m]; have := j.2; omega, ?_⟩
                have heq_f : pkg.S_flip.graph.edge ⟨(C_flip m).edges[nX + 2 + nY + 1]'hq, by rw [hge, pkg.hG_m]; have := j.2; omega⟩ =
                    (S.graph.n + m.1, dX.uL m) := by
                  have h1 : (⟨(C_flip m).edges[nX + 2 + nY + 1]'hq, by rw [hge, pkg.hG_m]; have := j.2; omega⟩ : Fin pkg.S_flip.graph.m) =
                      ⟨E_base + 2 * j.1 + 1, by rw [pkg.hG_m]; have := j.2; omega⟩ := Fin.ext hge
                  rw [h1, pkg.hG_edge_rungL2 j]
                  have hm_eq : (⟨15 - j.1, by omega⟩ : Fin 16) = m := Fin.ext (by dsimp only [j]; have := m.2; omega)
                  have hm_val : 15 - j.1 = m.1 := by dsimp only [j]; have := m.2; omega
                  simp only [hm_eq, hm_val]
                have hmod : (nX + 2 + nY + 1 + 1) % (C_flip m).verts.length = 0 := by rw [← hlenV, Nat.mod_self]
                simp only [hmod, hV_getdL, hV_get0, heq_f]
                exact Or.inl ⟨rfl, rfl⟩
  have hC_avoids : ∀ m : Fin 16, Rendition.AvoidsCenter pkg.R_flip (C_flip m) := by
    intro m hctr e he hmem0
    have h0' : e ∈ (pkg.R_flip.cells[0]'(by rw [pkg.hR_cells_len]; omega)).edges := by
      have : pkg.R_flip.cells[pkg.R_flip.center]'hctr = pkg.R_flip.cells[0]'(by rw [pkg.hR_cells_len]; omega) := by
        congr 1; exact pkg.hR_ctr
      exact this ▸ hmem0
    obtain ⟨k, hk, hek, hnX, hnY⟩ := (pkg.hR_cell0_edges e).mp h0'
    rw [hek] at he
    dsimp only [C_flip, cc_flipCycle] at he
    simp only [List.mem_append, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((⟨a, ha⟩ | (heq | heq)) | ⟨a, ha⟩) | (heq | heq)
    · have hke : pkg.keptList[k]'hk = ⟨(dX.AX m).edges[a.1]'a.2, ((dX.hAX_path m).2.2.2.2 a).1⟩ := by
        have hlt : pkg.keptList.idxOf ⟨(dX.AX m).edges[a.1]'a.2, ((dX.hAX_path m).2.2.2.2 a).1⟩ < pkg.keptList.length := by
          omega
        have h1 : pkg.keptList[k]'hk = pkg.keptList[pkg.keptList.idxOf ⟨(dX.AX m).edges[a.1]'a.2, ((dX.hAX_path m).2.2.2.2 a).1⟩]'hlt := by
          congr 1; exact ha.symm
        rw [h1]; exact List.getElem_idxOf hlt
      exact hnX (by rw [hke]; exact dX.hAX_edges_inRec m _ _ (List.getElem_mem a.2))
    · omega
    · omega
    · have hke : pkg.keptList[k]'hk = ⟨(dY.AY_rev m).edges[a.1]'a.2, ((dY.hAY_path m).2.2.2.2 a).1⟩ := by
        have hlt : pkg.keptList.idxOf ⟨(dY.AY_rev m).edges[a.1]'a.2, ((dY.hAY_path m).2.2.2.2 a).1⟩ < pkg.keptList.length := by
          omega
        have h1 : pkg.keptList[k]'hk = pkg.keptList[pkg.keptList.idxOf ⟨(dY.AY_rev m).edges[a.1]'a.2, ((dY.hAY_path m).2.2.2.2 a).1⟩]'hlt := by
          congr 1; exact ha.symm
        rw [h1]; exact List.getElem_idxOf hlt
      exact hnY (by rw [hke]; exact dY.hAY_edges_inRec m _ _ (List.getElem_mem a.2))
    · omega
    · omega
  have hC_grounded : ∀ m : Fin 16, Rendition.IsGrounded pkg.S_flip pkg.R_flip (C_flip m) := by
    intro m
    let j : Fin 16 := ⟨15 - m.1, by omega⟩
    refine ⟨hC_cyc m, ?_, ?_⟩
    · intro e he c hc hce
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases h0 : idx = pkg.R_flip.center
      · exact (hC_avoids m (h0 ▸ hidx) e he (by simpa only [h0] using hce)).elim
      · exact pkg.hCyl_flip.2 ⟨idx, hidx⟩ h0
    · -- `rungL j` and `rungR j` are two distinct cells both containing edges of `C_flip m`:
      obtain ⟨pL, hgpL⟩ := hord_ex (.rungL j)
      obtain ⟨pR, hgpR⟩ := hord_ex (.rungR j)
      have hne : (⟨pL.1 + 1, by rw [pkg.hR_cells_len]; omega⟩ : Fin pkg.R_flip.cells.length) ≠
          ⟨pR.1 + 1, by rw [pkg.hR_cells_len]; omega⟩ := fun h => by
        have h1 : pL.1 = pR.1 := by have := congrArg Fin.val h; dsimp only at this; omega
        have h2 := hgpL.symm.trans ((by congr 1 : pkg.ordList[pL.1]'pL.2 = pkg.ordList[pR.1]'pR.2).trans hgpR)
        exact nomatch h2
      refine ⟨⟨pL.1 + 1, by rw [pkg.hR_cells_len]; omega⟩, ⟨pR.1 + 1, by rw [pkg.hR_cells_len]; omega⟩, hne,
        ⟨E_base + 2 * j.1, by simp [C_flip, cc_flipCycle, j, E_base], by simp only [Fin.getElem_fin]; rw [pkg.hR_cell_ord_edges_L pL j hgpL]; simp [E_base]⟩,
        ⟨E_base + 32 + 2 * j.1, by simp [C_flip, cc_flipCycle, j, E_base], by simp only [Fin.getElem_fin]; rw [pkg.hR_cell_ord_edges_R pR j hgpR]; simp [E_base]⟩⟩
  have hC_disj : ∀ m₁ m₂ : Fin 16, m₁ ≠ m₂ → Disjoint {v | v ∈ (C_flip m₁).verts} {v | v ∈ (C_flip m₂).verts} := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro v h1 h2
    dsimp only [C_flip, cc_flipCycle] at h1 h2; simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at h1 h2
    have hr_ne : (⟨m₁.1 + 1, by omega⟩ : Fin s) ≠ ⟨m₂.1 + 1, by omega⟩ := fun h =>
      hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
    have hdisjC := hN.disjoint _ _ hr_ne
    have hm12 : m₁.1 ≠ m₂.1 := fun h => hne (Fin.ext h)
    rcases h1 with ((h1 | rfl) | h1) | rfl <;> rcases h2 with ((h2 | heq) | h2) | heq
    · exact Set.disjoint_left.mp hdisjC (dX.hAX_verts_C m₁ _ h1) (dX.hAX_verts_C m₂ _ h2)
    · have hlt : v < S.graph.n := (dX.hAX_path m₁).2.2.2.1 _ h1; omega
    · exact Set.disjoint_left.mp hdisjC (dX.hAX_verts_C m₁ _ h1) (dY.hAY_verts_C m₂ _ h2)
    · have hlt : v < S.graph.n := (dX.hAX_path m₁).2.2.2.1 _ h1; omega
    · have hlt : S.graph.n + 16 + m₁.1 < S.graph.n := (dX.hAX_path m₂).2.2.2.1 _ h2; omega
    · omega
    · have hlt : S.graph.n + 16 + m₁.1 < S.graph.n := (dY.hAY_path m₂).2.2.2.1 _ h2; omega
    · have := m₁.2; have := m₂.2; omega
    · exact Set.disjoint_left.mp hdisjC (dY.hAY_verts_C m₁ _ h1) (dX.hAX_verts_C m₂ _ h2)
    · have hlt : v < S.graph.n := (dY.hAY_path m₁).2.2.2.1 _ h1; omega
    · exact Set.disjoint_left.mp hdisjC (dY.hAY_verts_C m₁ _ h1) (dY.hAY_verts_C m₂ _ h2)
    · have hlt : v < S.graph.n := (dY.hAY_path m₁).2.2.2.1 _ h1; omega
    · have hlt : S.graph.n + m₁.1 < S.graph.n := (dX.hAX_path m₂).2.2.2.1 _ h2; omega
    · have := m₁.2; have := m₂.2; omega
    · have hlt : S.graph.n + m₁.1 < S.graph.n := (dY.hAY_path m₂).2.2.2.1 _ h2; omega
    · omega
  -- Prove `T_flip.fullTrace hR_flip (hC_grounded m) (hC_avoids m) = tr.Γ_tr m` (up to `pkg.hT_map`)!
  have hfullTrace_eq : ∀ m : Fin 16,
      pkg.T_flip.fullTrace pkg.hR_flip (hC_grounded m) (hC_avoids m) =
        (tr.Γ_tr m).map (fun z => pkg.hT_map.symm ▸ z) := fun m =>
    cc_flipNest_fullTrace_eq pkg m (hC_grounded m) (hC_avoids m)
  -- Transfer `SameFaceSide` across `pkg.hT_map : pkg.T_flip.map = tr.M_tr`:
  have hsfs_eq : ∀ {M₁ M₂ : NodeMap} (hM : M₁ = M₂) (Γ : List (Fin M₂.F)) (u v : Fin M₂.F),
      M₁.SameFaceSide (Γ.map fun z => hM.symm ▸ z) (hM.symm ▸ u) (hM.symm ▸ v) ↔ M₂.SameFaceSide Γ u v := by
    rintro M _ rfl Γ u v; simp
  have hN_flip : pkg.T_flip.IsNest pkg.hR_flip C_flip := by
    refine ⟨hC_grounded, hC_avoids, hC_disj, ?_, ?_⟩
    · intro m hsep
      rw [hfullTrace_eq m, pkg.hT_ctr, pkg.hT_outer] at hsep
      exact tr.hΓ_tr_sep m ((hsfs_eq pkg.hT_map (tr.Γ_tr m) tr.f_ctr_tr tr.f_out_tr).mp hsep)
    · intro m₁ m₂ h12 c hc
      rw [hfullTrace_eq m₁] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      unfold TracedMap.onDiskSide
      rw [hfullTrace_eq m₂, pkg.hT_ctr]
      exact (hsfs_eq pkg.hT_map (tr.Γ_tr m₂) c₀ tr.f_ctr_tr).mpr (tr.hΓ_tr_nested m₁ m₂ h12 c₀ hc₀)
  -- Last vertices of `PX_orig i` and `PY_orig i` lie in `I'_0`:
  have hctr_in_I0 : ∀ v ∈ (pkg.R_flip.cells[0]'(by rw [pkg.hR_cells_len]; omega)).verts,
      v ∈ (pkg.T_flip.innerSubgraph pkg.arcChoice_flip
        (pkg.T_flip.fullTrace pkg.hR_flip (hN_flip.grounded ⟨0, by decide⟩) (hN_flip.avoids_center ⟨0, by decide⟩))).verts := by
    intro v hv
    left; right
    refine ⟨⟨0, by rw [pkg.hR_cells_len]; omega⟩, ?_, hv⟩
    unfold TracedMap.onDiskSide TracedMap.shrunkFace
    rw [dite_eq_left pkg.hR_ctr.symm]
    exact Relation.EqvGen.refl _
  have hPX_last_I0 : ∀ i : Fin 5,
      (pkg.PX_orig i).last ∈ (pkg.T_flip.innerSubgraph pkg.arcChoice_flip
        (pkg.T_flip.fullTrace pkg.hR_flip (hN_flip.grounded ⟨0, by decide⟩) (hN_flip.avoids_center ⟨0, by decide⟩))).verts := by
    intro i
    let col := cc_flipRadCol sk w' hsk_hi i
    have hb := cc_flipRadCol_bounds hw' hsk_hi i
    have hsp := cc_firstNodeIdx_X_spec hS hCyl hw2 hP D col
    have hlast : (pkg.PX_orig i).last = (D.pO col).verts[cc_firstNodeIdx_X hS hCyl hw2 hP D col]'hsp.2.2.1.1 := by
      rw [pkg.hPX_eq i]; exact pathSlice_last _ _
    rw [hlast]
    have hmemC0 : (D.pO col).verts[cc_firstNodeIdx_X hS hCyl hw2 hP D col]'hsp.2.2.1.1 ∈ (C ⟨0, hs⟩).verts :=
      (D.hxy_mem_C col ⟨0, hs⟩ _ hsp.2.2.1.1).mpr (Or.inl ⟨hsp.1, hsp.2.1⟩)
    obtain ⟨t, ht1, ht2, ht_lt, hgt⟩ := (D.hc_mem_X ⟨0, hs⟩ col _).mp ⟨_, hsp.1, hsp.2.1, hsp.2.2.1.1, rfl⟩
    let ov := (D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)
    have hnd_ov : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle ⟨0, hs⟩).2.2.1
    obtain ⟨tL, htL1, htL2, htL_lt, hgtL⟩ := (D.hc_mem_X ⟨0, hs⟩ ⟨sk + 16, by omega⟩ _).mp
      ⟨ctx.kXL, ctx.hkXL_lo, ctx.hkXL_hi, ctx.hkXL_lt, ctx.hvXL_eq.symm⟩
    obtain ⟨tR, htR1, htR2, htR_lt, hgtR⟩ := (D.hc_mem_X ⟨0, hs⟩ ⟨sk + 20 + w' + 2, by omega⟩ _).mp
      ⟨ctx.kXR, ctx.hkXR_lo, ctx.hkXR_hi, ctx.hkXR_lt, ctx.hvXR_eq.symm⟩
    have hidxL : ov.idxOf ctx.vXL = tL := by rw [← hgtL]; exact hnd_ov.idxOf_getElem tL htL_lt
    have hidxR : ov.idxOf ctx.vXR = tR := by rw [← hgtR]; exact hnd_ov.idxOf_getElem tR htR_lt
    have hs1 := D.hc_strict ⟨0, hs⟩ (show (⟨sk + 16, by omega⟩ : Fin (2 * w)) < ⟨col.1, by omega⟩ from Fin.mk_lt_mk.mpr hb.1)
    have hs2 := D.hc_strict ⟨0, hs⟩ (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨sk + 20 + w' + 2, by omega⟩ from Fin.mk_lt_mk.mpr hb.2)
    dsimp only at htL1 htL2 htR1 htR2
    have hinG : (D.pO col).verts[cc_firstNodeIdx_X hS hCyl hw2 hP D col]'hsp.2.2.1.1 ∈ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] :=
      (ctx.hG0X_iff _).mpr ⟨t, ht_lt, by dsimp only [ov] at hidxL; rw [hidxL]; omega,
        by dsimp only [ov] at hidxR; rw [hidxR]; omega, hgt, hsp.2.2.1.2⟩
    have hport : (D.pO col).verts[cc_firstNodeIdx_X hS hCyl hw2 hP D col]'hsp.2.2.1.1 ∈
        (pkg.R_flip.cells[0]'(by rw [pkg.hR_cells_len]; omega)).ports := by
      rw [pkg.hR_cell0_ports]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hinG ⊢
      rcases hinG with (h | h) | h <;> [exact Or.inl (Or.inl (Or.inl (Or.inl h))); exact Or.inr h; exact Or.inl (Or.inr (Or.inr h))]
    exact hctr_in_I0 _ ((pkg.hR_flip.cell_props (List.getElem_mem _)).2.1 _ hport)
  have hPY_last_I0 : ∀ i : Fin 5,
      (pkg.PY_orig i).last ∈ (pkg.T_flip.innerSubgraph pkg.arcChoice_flip
        (pkg.T_flip.fullTrace pkg.hR_flip (hN_flip.grounded ⟨0, by decide⟩) (hN_flip.avoids_center ⟨0, by decide⟩))).verts := by
    intro i
    let col := cc_flipRadCol sk w' hsk_hi i
    have hb := cc_flipRadCol_bounds hw' hsk_hi i
    have hsp := cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D col
    have hlast : (pkg.PY_orig i).last = (D.pO col).verts[cc_lastNodeIdx_Y hS hCyl hw2 hP D col]'hsp.2.2.1.1 := by
      rw [pkg.hPY_eq i]
      exact (Path.reverse_last (pathSlice_isPathIn (D.hpO_path col).1 _ _).1).trans (pathSlice_first _ _)
    rw [hlast]
    obtain ⟨t, ht1, ht2, ht_lt, hgt⟩ := (D.hc_mem_Y ⟨0, hs⟩ col _).mp ⟨_, hsp.1, hsp.2.1, hsp.2.2.1.1, rfl⟩
    let ov := (D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)
    have hnd_ov : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle ⟨0, hs⟩).2.2.1
    obtain ⟨tL, htL1, htL2, htL_lt, hgtL⟩ := (D.hc_mem_Y ⟨0, hs⟩ ⟨sk + 16, by omega⟩ _).mp
      ⟨ctx.kYL, ctx.hkYL_lo, ctx.hkYL_hi, ctx.hkYL_lt, ctx.hvYL_eq.symm⟩
    obtain ⟨tR, htR1, htR2, htR_lt, hgtR⟩ := (D.hc_mem_Y ⟨0, hs⟩ ⟨sk + 20 + w' + 2, by omega⟩ _).mp
      ⟨ctx.kYR, ctx.hkYR_lo, ctx.hkYR_hi, ctx.hkYR_lt, ctx.hvYR_eq.symm⟩
    have hidxL : ov.idxOf ctx.vYL = tL := by rw [← hgtL]; exact hnd_ov.idxOf_getElem tL htL_lt
    have hidxR : ov.idxOf ctx.vYR = tR := by rw [← hgtR]; exact hnd_ov.idxOf_getElem tR htR_lt
    have hs1 := D.hc_strict ⟨0, hs⟩ (show (⟨w + (sk + 16), by omega⟩ : Fin (2 * w)) < ⟨w + col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have hs2 := D.hc_strict ⟨0, hs⟩ (show (⟨w + col.1, by omega⟩ : Fin (2 * w)) < ⟨w + (sk + 20 + w' + 2), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    dsimp only at htL1 htL2 htR1 htR2
    have hinG : (D.pO col).verts[cc_lastNodeIdx_Y hS hCyl hw2 hP D col]'hsp.2.2.1.1 ∈ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] :=
      (ctx.hG0Y_iff _).mpr ⟨t, ht_lt, by dsimp only [ov] at hidxL; rw [hidxL]; omega,
        by dsimp only [ov] at hidxR; rw [hidxR]; omega, hgt, hsp.2.2.1.2⟩
    have hport : (D.pO col).verts[cc_lastNodeIdx_Y hS hCyl hw2 hP D col]'hsp.2.2.1.1 ∈
        (pkg.R_flip.cells[0]'(by rw [pkg.hR_cells_len]; omega)).ports := by
      rw [pkg.hR_cell0_ports]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hinG ⊢
      rcases hinG with (h | h) | h <;> [exact Or.inl (Or.inr (Or.inl h)); exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inl (Or.inl (Or.inr h)))]
    exact hctr_in_I0 _ ((pkg.hR_flip.cell_props (List.getElem_mem _)).2.1 _ hport)
  -- `C_flip` base edge membership characterization:
  have hC_edges_base : ∀ (m : Fin 16) (e : Fin S.graph.m) (he : e ∈ pkg.keptList),
      pkg.keptList.idxOf e ∈ (C_flip m).edges ↔ e.1 ∈ (dX.AX m).edges ∨ e.1 ∈ (dY.AY_rev m).edges := by
    intro m e he
    have hidx_inj : ∀ {e₁ e₂ : Fin S.graph.m}, e₁ ∈ pkg.keptList → e₂ ∈ pkg.keptList →
        pkg.keptList.idxOf e₁ = pkg.keptList.idxOf e₂ → e₁ = e₂ := fun h1 h2 heq => by
      have g1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h1)
      have g2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h2)
      rw [← g1, ← g2]; congr 1
    have hlt_e : pkg.keptList.idxOf e < E_base := List.idxOf_lt_length_iff.mpr he
    dsimp only [C_flip, cc_flipCycle]
    simp only [List.mem_append, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (((⟨k, hk⟩ | (h | h)) | ⟨k, hk⟩) | (h | h))
      · left
        have hfe := hidx_inj ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inl (List.getElem_mem k.2)⟩))) he hk
        exact (congrArg Fin.val hfe) ▸ List.getElem_mem k.2
      · omega
      · omega
      · right
        have hfe := hidx_inj ((pkg.hkept_mem _).mpr (Or.inr (Or.inr ⟨m, Or.inr (List.getElem_mem k.2)⟩))) he hk
        exact (congrArg Fin.val hfe) ▸ List.getElem_mem k.2
      · omega
      · omega
    · rintro (hX | hY)
      · obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hX
        left; left; left; refine ⟨⟨k, hk⟩, ?_⟩
        dsimp only [idxOfKept]; congr 1; exact Fin.ext hgk
      · obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hY
        left; right; refine ⟨⟨k, hk⟩, ?_⟩
        dsimp only [idxOfKept]; congr 1; exact Fin.ext hgk
  -- `CI'_14` edge-endpoint pullback:
  have hEdge_CI14_pullback :=
    cc_flipNest_CI14_pullback hS hCyl hs18 hP hZ_CI0 hpO_noZ hw' hsk_hi hclean hQ_len hQ_props hQ_cc hIso
      pkg C_flip hN_flip (fun _ => rfl) hfullTrace_eq
  exact ⟨⟨pkg.PX_orig, pkg.PY_orig, pkg.hPX_eq, pkg.hPY_eq, pkg.keptList, pkg.hkept_nd, pkg.hkept_mem,
    pkg.S_flip, pkg.hS_flip, pkg.hG_n, pkg.hG_m, pkg.hS_sites,
    pkg.hG_edge_base, pkg.hG_edge_rungL1, pkg.hG_edge_rungL2, pkg.hG_edge_rungR1, pkg.hG_edge_rungR2,
    pkg.R_flip, pkg.hR_flip, pkg.hCyl_flip, pkg.T_flip, pkg.hT_map, pkg.arcChoice_flip,
    C_flip, hN_flip, fun _ => rfl, hC_edges_base, hPX_last_I0, hPY_last_I0, hEdge_CI14_pullback⟩⟩

end BuildFlipNest

end Wall

end MinorDecomp
