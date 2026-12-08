module

public import MinorDecomp.Wall.StripCutsCrosscapFindBlock
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap spec for `findFlatTransaction` and `flatTransCoreMod`

Proves that the existing Word-RAM procedure `findFlatTransaction` and core module
`flatTransCoreMod` (`FlatTransAlgoMain.lean`) satisfy the crosscap flat-transaction
specification `ccStripFlatTransSpec` when called with `sp := letterFlipSites S.sites X Y`
and `yp := Y.reverse`, deduced directly from `findFlatTransaction_meets_core` and
`flatTransCoreMod_wired`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Ghost input bundle for crosscap `findFlatTransaction`. -/
structure CcFlatTransInput extends CcFlatJumpElimInput where
  rem : ℕ

/-- Bundled graph-theoretic preconditions of crosscap `findFlatTransaction`. -/
structure CcFlatTransPre (x : CcFlatTransInput) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    x.S.IsValid ∧ x.R.IsCylindrical ∧
    IsOrthogonalCrosscapTransaction x.T x.hR x.arcChoice x.hs x.hN x.P x.X x.Y ∧
    5 ≤ x.p ∧ 2 ≤ x.w' ∧ x.p + 16 ≤ x.s ∧
    97 * x.p ^ 3 * (x.w' + 40) ≤ x.P.paths.length ∧
    (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
    x.M_CI0.length = x.S.graph.n ∧
    (∀ v < x.S.graph.n, x.M_CI0.getD v 0 ≠ 0 ↔ v ∈ CI0.verts)

/-- Bundled postcondition of crosscap `findFlatTransaction`: matches `find_flat_transaction_crosscap`
plus the endpoint-ordering properties on `Q_orig` (both `XQ` and `YQ` strictly increasing).
The drawn vortex-free disk rendition is held in `flatBlockHitOut outBuf ret x.S Z Q XQ YQ.reverse`. -/
structure CcFlatTransPost (x : CcFlatTransInput) (M_Z : List ℕ) (Q_orig : Transaction)
    (XQ YQ : List ℕ) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety x.S Z
    let Q := canonicalLiftTx x.S.graph Z Q_orig
    M_Z.length = x.S.graph.n ∧
    Z.card < 8 * x.p ^ 3 ∧
    (∀ z ∈ Z, z ∈ CI0.verts) ∧
    Q_orig.paths.length = x.w' ∧
    Q_orig.encode.length ≤ x.P.encode.length ∧
    (∀ q ∈ Q_orig.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < x.S.graph.n ∧ v ∉ Z) ∧
      (∀ e ∈ q.edges, e < x.S.graph.m) ∧
      q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m}) ∧
    (∀ q ∈ Q_orig.paths, ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
    Q.paths.length = x.w' ∧
    (∀ q ∈ Q.paths, ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
    XQ.Sublist x.X ∧ YQ.Sublist x.Y ∧
    XQ.Nodup ∧ YQ.Nodup ∧ (XQ ++ YQ).Nodup ∧
    (∀ i : Fin Q_orig.paths.length, Q_orig.paths[i].first ∈ XQ ∧ Q_orig.paths[i].last ∈ YQ) ∧
    StrictMono (fun i : Fin Q_orig.paths.length => XQ.idxOf Q_orig.paths[i].first) ∧
    StrictMono (fun i : Fin Q_orig.paths.length => YQ.idxOf Q_orig.paths[i].last) ∧
    IsCrosscapWithSegments SZ Q XQ YQ ∧
    IsPlanarWithSegments (deleteVertsSociety (letterFlipSociety x.S x.X x.Y) Z) Q XQ YQ.reverse ∧
    IsIsolatedTransaction SZ Q XQ YQ ∧
    IsFlatTransaction SZ Q XQ YQ.reverse

/-- Crosscap Word-RAM specification of the existing `findFlatTransaction` procedure when called
with `sp := letterFlipSites x.S.sites x.X x.Y` and `yp := x.Y.reverse`. -/
def ccStripFlatTransSpec (w C_disk : ℕ) : Spec CcFlatTransInput where
  pre := fun x =>
    (flatTransCoreSpec w C_disk (letterFlipSociety x.S x.X x.Y) x.S.sites.length
      x.P x.X x.Y.reverse (x.C ⟨0, x.hs⟩).verts x.M_CI0
      x.p x.w' x.rem (CcFlatTransPre x) (CcFlatTransPost x)
      (fun outBuf ret M_Z Q_orig XQ YQ =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig) XQ YQ.reverse)).pre ()
  post := fun x =>
    (flatTransCoreSpec w C_disk (letterFlipSociety x.S x.X x.Y) x.S.sites.length
      x.P x.X x.Y.reverse (x.C ⟨0, x.hs⟩).verts x.M_CI0
      x.p x.w' x.rem (CcFlatTransPre x) (CcFlatTransPost x)
      (fun outBuf ret M_Z Q_orig XQ YQ =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig) XQ YQ.reverse)).post ()

private lemma ccFlatTransPre_extract {x : CcFlatTransInput} (h : CcFlatTransPre x) :
    x.S.IsValid ∧ 5 ≤ x.p ∧ 2 ≤ x.w' ∧ 97 * x.p ^ 3 * (x.w' + 40) ≤ x.P.paths.length ∧
      CcFlatJePre x.toCcFlatJumpElimInput := by
  obtain ⟨hS, hCyl, hOT, hp5, hw'2, hps, hord, hnoKp, hMlen, hMCI0⟩ := h.holds
  exact ⟨hS, hp5, hw'2, hord, ⟨⟨hS, hCyl, hOT.1, hp5, hw'2, by wr_omega, hord, hnoKp, hMlen, hMCI0⟩⟩⟩

private lemma ccFlatTrans_build_findGoodPre {x : CcFlatTransInput} (hPre : CcFlatTransPre x)
    {M_Z starts : List ℕ} {𝒴 : Finset (Fin x.P.paths.length)}
    (hFin : CcFlatJeFinalPost x.toCcFlatJumpElimInput M_Z starts 𝒴) :
    CcFlatFindGoodPre ⟨x.toCcFlatJumpElimInput, M_Z, starts, 𝒴, x.rem⟩ := by
  obtain ⟨hS, hCyl, hOT, hp5, hw'2, hps, hord, hnoKp, _, _⟩ := hPre.holds
  obtain ⟨hst_ge, hst_le, hMZlen, hZcard, hYcard, hZ_CI0, hH_noZ, hpO_noZ, hno_jumps,
    hst_hi, hst_sep, hst_clean⟩ := hFin.holds
  exact ⟨⟨hS, hCyl, hOT, hp5, hw'2, hps, hord, hnoKp, hst_ge, hst_le, hMZlen, hZcard, hYcard,
    hZ_CI0, hH_noZ, hpO_noZ, hno_jumps, hst_hi, hst_sep, hst_clean⟩⟩

private lemma ccFlatTrans_build_post {x : CcFlatTransInput} (hPre : CcFlatTransPre x)
    {M_Z starts : List ℕ} {𝒴 : Finset (Fin x.P.paths.length)}
    (hFin : CcFlatJeFinalPost x.toCcFlatJumpElimInput M_Z starts 𝒴)
    {winK : ℕ} (hFG : CcFlatFindGoodPost ⟨x.toCcFlatJumpElimInput, M_Z, starts, 𝒴, x.rem⟩ winK) :
    let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
    let lo := starts.getD winK 0 + 20
    let hi := lo + x.w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Plo.last) (x.Y.idxOf Phi.last)
    CcFlatTransPost x M_Z Q_orig XQ YQ := by
  intro P_o lo hi Q_orig Plo Phi XQ YQ
  obtain ⟨hS, _, hOT, hp5, hw'2, _, _, _, _, _⟩ := hPre.holds
  obtain ⟨hst_ge, _, hMZlen, hZcard, _, hZ_CI0, _, hpO_noZ, _, hst_hi, _, hst_clean⟩ := hFin.holds
  obtain ⟨hwinK_lt, hhi_le, hCc, hIso, hFlat⟩ := hFG.holds
  dsimp only at hwinK_lt hhi_le hCc hIso hFlat
  have hcc : IsCrosscapWithSegments x.S x.P x.X x.Y := hOT.1
  have hc_lt : (x.p - 3) * (x.p - 4) / 2 < x.p ^ 3 := ft_c_lt_p3 hp5
  have hP_o_len : P_o.paths.length = x.P.paths.length := List.length_ofFn
  have hQorig_len : Q_orig.paths.length = x.w' := by
    simp only [Q_orig, List.length_take, List.length_drop, hP_o_len, hi]; wr_omega
  have hQ_len : (canonicalLiftTx x.S.graph
      ((Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) Q_orig).paths.length = x.w' := by
    simp [canonicalLiftTx, hQorig_len]
  have hQorig_enc_le : Q_orig.encode.length ≤ x.P.encode.length := by
    rw [← ccStrip_orientedTx_encode_length x.D]
    have hsub : Q_orig.paths.Sublist P_o.paths :=
      (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have hfm : ∀ {l₁ l₂ : List Path}, l₁.Sublist l₂ →
        (l₁.flatMap Path.encode).length ≤ (l₂.flatMap Path.encode).length := by
      intro l₁ l₂ hs
      induction hs with
      | slnil => simp
      | cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
      | cons_cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
    simp only [Transaction.encode, List.length_cons]
    have := hfm hsub; dsimp only [P_o] at this; wr_omega
  have hQorig_get : ∀ t : Fin Q_orig.paths.length,
      Q_orig.paths[t] = x.D.pO ⟨lo + t.1, by have := t.2; wr_omega⟩ := by
    intro ⟨t, ht⟩
    simp only [Q_orig, P_o, Fin.getElem_fin, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  have hQorig_noZ : ∀ (t : Fin Q_orig.paths.length) (v : ℕ), v ∈ Q_orig.paths[t].verts →
      v ∉ (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0 := by
    intro t v hv
    rw [hQorig_get t] at hv
    have hd : 20 + t.1 < x.w' + 40 := by have := t.2; wr_omega
    have hhi_w := hst_hi ⟨winK, by wr_omega⟩
    have hcl := hst_clean ⟨winK, by wr_omega⟩ (20 + t.1) hd (by have := t.2; dsimp only [lo] at *; wr_omega)
    have hfeq : (⟨starts.getD winK 0 + (20 + t.1), by have := t.2; dsimp only [lo] at *; wr_omega⟩ : Fin x.P.paths.length) =
        ⟨lo + t.1, by have := t.2; wr_omega⟩ := Fin.ext (by dsimp only [lo]; wr_omega)
    rw [hfeq] at hcl
    exact hpO_noZ _ hcl v hv
  have hQorig_props : ∀ q ∈ Q_orig.paths, q.verts ≠ [] ∧
      (∀ v ∈ q.verts, v < x.S.graph.n ∧ v ∉ (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) ∧
      (∀ e ∈ q.edges, e < x.S.graph.m) ∧
      q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m} := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
    have hqt := hQorig_get ⟨t, ht⟩
    simp only [Fin.getElem_fin] at hqt
    have hpi := (x.D.hpO_path ⟨lo + t, by wr_omega⟩).1
    rw [← hqt] at hpi
    refine ⟨hpi.1, fun v hv => ⟨hpi.2.2.2.1 v hv, hQorig_noZ ⟨t, ht⟩ v hv⟩, fun e he => ?_, hpi⟩
    rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩
    exact (hpi.2.2.2.2 ⟨idx, hidx⟩).1
  have hQorig_verts : ∀ q ∈ Q_orig.paths, ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
    have hqt := hQorig_get ⟨t, ht⟩
    simp only [Fin.getElem_fin] at hqt
    rw [hqt]
    refine ⟨x.P.paths[lo + t]'(by wr_omega), List.getElem_mem _, ?_⟩
    rcases x.D.hpO_eq ⟨lo + t, by wr_omega⟩ with h | h
    · exact Or.inl (congrArg Path.verts h)
    · exact Or.inr (congrArg Path.verts h)
  have hQ_verts : ∀ q ∈ (canonicalLiftTx x.S.graph
      ((Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) Q_orig).paths,
      ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    exact hQorig_verts q0 hq0
  have hXnd : x.X.Nodup := isSegmentList_nodup hS.2.1 hcc.2.2.1
  have hYnd : x.Y.Nodup := isSegmentList_nodup hS.2.1 hcc.2.2.2.1
  have hXQ_sub : XQ.Sublist x.X := subSlice_sublist x.X _ _
  have hYQ_sub : YQ.Sublist x.Y := subSlice_sublist x.Y _ _
  have hXQ_nd : XQ.Nodup := subSlice_nodup hXnd _ _
  have hYQ_nd : YQ.Nodup := subSlice_nodup hYnd _ _
  have hXY_nd : (XQ ++ YQ).Nodup := by
    rw [List.nodup_append]
    exact ⟨hXQ_nd, hYQ_nd, fun a ha b hb hab => by
      subst hab; exact Set.disjoint_left.mp hcc.2.2.2.2.1 (hXQ_sub.subset ha) (hYQ_sub.subset hb)⟩
  let Lf : Fin x.P.paths.length := ⟨lo, by wr_omega⟩
  let Rf : Fin x.P.paths.length := ⟨lo + x.w' - 1, by wr_omega⟩
  have hPlo_eq : Plo = x.D.pO Lf := by
    rw [show Plo = P_o.paths.getD lo ⟨[], []⟩ from rfl,
      List.getD_eq_getElem _ _ (by rw [hP_o_len]; wr_omega)]
    simp [P_o, Lf]
  have hPhi_eq : Phi = x.D.pO Rf := by
    rw [show Phi = P_o.paths.getD (hi - 1) ⟨[], []⟩ from rfl,
      List.getD_eq_getElem _ _ (by rw [hP_o_len]; wr_omega)]
    simp [P_o, Rf, hi]
  have hsmX := x.D.xs_idxOf_strictMono hS hcc
  have hsmY := x.D.ys_idxOf_strictMono hS hcc
  have hX_ord_LR : x.X.idxOf Plo.first ≤ x.X.idxOf Phi.first := by
    rw [hPlo_eq, hPhi_eq, x.D.hpO_first, x.D.hpO_first]
    exact le_of_lt (hsmX (Fin.mk_lt_mk.mpr (by wr_omega)))
  have hY_ord_LR : x.Y.idxOf Plo.last ≤ x.Y.idxOf Phi.last := by
    rw [hPlo_eq, hPhi_eq, x.D.hpO_last, x.D.hpO_last]
    exact le_of_lt (hsmY (Fin.mk_lt_mk.mpr (by wr_omega)))
  have hX_hi_lt : x.X.idxOf Phi.first < x.X.length :=
    List.idxOf_lt_length_iff.mpr (by rw [hPhi_eq, x.D.hpO_first]; exact x.D.xs_mem_X Rf)
  have hY_hi_lt : x.Y.idxOf Phi.last < x.Y.length :=
    List.idxOf_lt_length_iff.mpr (by rw [hPhi_eq, x.D.hpO_last]; exact x.D.ys_mem_Y Rf)
  have hidx_X : ∀ i : Fin Q_orig.paths.length,
      Q_orig.paths[i].first ∈ x.X ∧
      x.X.idxOf Plo.first ≤ x.X.idxOf Q_orig.paths[i].first ∧
      x.X.idxOf Q_orig.paths[i].first ≤ x.X.idxOf Phi.first := by
    intro i
    rw [hQorig_get i, x.D.hpO_first, hPlo_eq, hPhi_eq, x.D.hpO_first, x.D.hpO_first]
    refine ⟨x.D.xs_mem_X _, ?_, ?_⟩
    · by_cases hi0 : i.1 = 0
      · have : (⟨lo + i.1, by have := i.2; wr_omega⟩ : Fin x.P.paths.length) = Lf := Fin.ext (by dsimp [Lf]; wr_omega)
        rw [this]
      · exact le_of_lt (hsmX (Fin.mk_lt_mk.mpr (by wr_omega)))
    · by_cases hil : i.1 = x.w' - 1
      · have : (⟨lo + i.1, by have := i.2; wr_omega⟩ : Fin x.P.paths.length) = Rf := Fin.ext (by dsimp [Rf]; wr_omega)
        rw [this]
      · exact le_of_lt (hsmX (Fin.mk_lt_mk.mpr (by have := i.2; wr_omega)))
  have hidx_Y : ∀ i : Fin Q_orig.paths.length,
      Q_orig.paths[i].last ∈ x.Y ∧
      x.Y.idxOf Plo.last ≤ x.Y.idxOf Q_orig.paths[i].last ∧
      x.Y.idxOf Q_orig.paths[i].last ≤ x.Y.idxOf Phi.last := by
    intro i
    rw [hQorig_get i, x.D.hpO_last, hPlo_eq, hPhi_eq, x.D.hpO_last, x.D.hpO_last]
    refine ⟨x.D.ys_mem_Y _, ?_, ?_⟩
    · by_cases hi0 : i.1 = 0
      · have : (⟨lo + i.1, by have := i.2; wr_omega⟩ : Fin x.P.paths.length) = Lf := Fin.ext (by dsimp [Lf]; wr_omega)
        rw [this]
      · exact le_of_lt (hsmY (Fin.mk_lt_mk.mpr (by wr_omega)))
    · by_cases hil : i.1 = x.w' - 1
      · have : (⟨lo + i.1, by have := i.2; wr_omega⟩ : Fin x.P.paths.length) = Rf := Fin.ext (by dsimp [Rf]; wr_omega)
        rw [this]
      · exact le_of_lt (hsmY (Fin.mk_lt_mk.mpr (by have := i.2; wr_omega)))
  have hends_mem : ∀ i : Fin Q_orig.paths.length,
      Q_orig.paths[i].first ∈ XQ ∧ Q_orig.paths[i].last ∈ YQ := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hidx_X i
    obtain ⟨h4, h5, h6⟩ := hidx_Y i
    refine ⟨(mem_subSlice_iff hX_ord_LR hX_hi_lt _).mpr
              ⟨x.X.idxOf _, h2, h3, List.idxOf_lt_length_iff.mpr h1, List.getElem_idxOf _⟩,
            (mem_subSlice_iff hY_ord_LR hY_hi_lt _).mpr
              ⟨x.Y.idxOf _, h5, h6, List.idxOf_lt_length_iff.mpr h4, List.getElem_idxOf _⟩⟩
  have hmono_X : StrictMono (fun i : Fin Q_orig.paths.length => XQ.idxOf Q_orig.paths[i].first) := by
    intro a b hab
    obtain ⟨ha1, ha2, ha3⟩ := hidx_X a
    obtain ⟨hb1, hb2, hb3⟩ := hidx_X b
    dsimp only [XQ]
    rw [subSlice_idxOf_eq hXnd hX_ord_LR hX_hi_lt ha1 ha2 ha3,
        subSlice_idxOf_eq hXnd hX_ord_LR hX_hi_lt hb1 hb2 hb3]
    have hlt : x.X.idxOf Q_orig.paths[a].first < x.X.idxOf Q_orig.paths[b].first := by
      rw [hQorig_get a, hQorig_get b, x.D.hpO_first, x.D.hpO_first]
      exact hsmX (Fin.mk_lt_mk.mpr (by wr_omega))
    wr_omega
  have hmono_Y : StrictMono (fun i : Fin Q_orig.paths.length => YQ.idxOf Q_orig.paths[i].last) := by
    intro a b hab
    obtain ⟨ha1, ha2, ha3⟩ := hidx_Y a
    obtain ⟨hb1, hb2, hb3⟩ := hidx_Y b
    dsimp only [YQ]
    rw [subSlice_idxOf_eq hYnd hY_ord_LR hY_hi_lt ha1 ha2 ha3,
        subSlice_idxOf_eq hYnd hY_ord_LR hY_hi_lt hb1 hb2 hb3]
    have hlt : x.Y.idxOf Q_orig.paths[a].last < x.Y.idxOf Q_orig.paths[b].last := by
      rw [hQorig_get a, hQorig_get b, x.D.hpO_last, x.D.hpO_last]
      exact hsmY (Fin.mk_lt_mk.mpr (by wr_omega))
    wr_omega
  have hPl_flip : IsPlanarWithSegments
      (deleteVertsSociety (letterFlipSociety x.S x.X x.Y)
        ((Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0))
      (canonicalLiftTx x.S.graph ((Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) Q_orig)
      XQ YQ.reverse :=
    ccStrip_crosscap_to_planar_flip (isSegmentList_subset hcc.2.2.1) (isSegmentList_subset hcc.2.2.2.1) hCc
  exact ⟨⟨hMZlen, hZcard, hZ_CI0, hQorig_len, hQorig_enc_le, hQorig_props, hQorig_verts,
    hQ_len, hQ_verts, hXQ_sub, hYQ_sub, hXQ_nd, hYQ_nd, hXY_nd, hends_mem, hmono_X, hmono_Y,
    hCc, hPl_flip, hIso, hFlat⟩⟩

theorem ccStripFindFlatTransaction_meets {w C_disk : ℕ} {prog : Program}
    {f copyP incBuildP jumpElimP findGoodP extractTxP : ℕ}
    (hp : prog.procs[f]? = some (findFlatTransaction copyP incBuildP jumpElimP findGoodP extractTxP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hje : Meets w prog jumpElimP ((ccStripJumpElimCompactSpec w).withCost fun x _ =>
      flatJumpElimCost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length x.w'))
    (hfg : Meets w prog findGoodP ((ccStripFindGoodBlockSpec w C_disk).withCost fun x _ =>
      flatFindGoodBlockCost C_disk x.p x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length))
    (hext : Meets w prog extractTxP ((flatExtractTxSliceSpec w).withCost fun x _ =>
      200 * x.1.encode.length + 200)) :
    Meets w prog f ((ccStripFlatTransSpec w C_disk).withCost fun x _ =>
      flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1)) := by
  refine ⟨_, hp, fun x args => ?_⟩
  let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
  have hhyp : FlatTransCoreHyp (letterFlipSociety x.S x.X x.Y) x.S.sites.length x.P P_o x.X x.p x.w'
      (CcFlatTransPre x) (CcFlatJePre x.toCcFlatJumpElimInput)
      (CcFlatJeFinalPost x.toCcFlatJumpElimInput)
      (fun M_Z starts 𝒴 => CcFlatFindGoodPre ⟨x.toCcFlatJumpElimInput, M_Z, starts, 𝒴, x.rem⟩)
      (fun M_Z starts 𝒴 winK => CcFlatFindGoodPost ⟨x.toCcFlatJumpElimInput, M_Z, starts, 𝒴, x.rem⟩ winK)
      (CcFlatTransPost x)
      (fun M_Z starts outBuf ret winK =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
        let lo := starts.getD winK 0 + 20
        let hi := lo + x.w'
        let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
        let Plo := P_o.paths.getD lo ⟨[], []⟩
        let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig)
          (subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first))
          (subSlice x.Y (x.Y.idxOf Plo.last) (x.Y.idxOf Phi.last)).reverse)
      (fun outBuf ret M_Z Q_orig XQ YQ =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig) XQ YQ.reverse)
      (fun starts winK =>
        let lo := starts.getD winK 0 + 20
        let Plo := P_o.paths.getD lo ⟨[], []⟩
        let Phi := P_o.paths.getD (lo + x.w' - 1) ⟨[], []⟩
        subSlice x.Y (x.Y.idxOf Plo.last) (x.Y.idxOf Phi.last)) :=
    ⟨fun hPre => by
        obtain ⟨hS, hp5, hw'2, hord, hJePre⟩ := ccFlatTransPre_extract hPre
        have hXle : x.X.length ≤ x.S.graph.n := by
          have hseg : IsSegmentList x.S.sites x.X := hPre.holds.2.2.1.1.2.2.1
          have h1 : x.X.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
            List.mem_toFinset.mpr (isSegmentList_subset hseg v (List.mem_toFinset.mp hv))
          have h2 := Finset.card_le_card h1
          rw [List.toFinset_card_of_nodup (isSegmentList_nodup hS.2.1 hseg),
              List.toFinset_card_of_nodup hS.2.1] at h2
          exact le_trans h2 (valid_society_sites_le_n hS)
        exact ⟨hS.1, valid_society_sites_le_n hS, hp5, hw'2, hord,
          ccStrip_orientedTx_encode_length x.D, List.length_ofFn, hXle, hJePre⟩,
      fun hPre M_Z starts 𝒴 hFin => ⟨ccFlatTrans_build_findGoodPre hPre hFin, hFin.holds.2.1⟩,
      fun _ _ _ _ hFG => hFG.holds.2.1,
      fun hPre M_Z starts 𝒴 hFin winK hFG =>
        have hP := ccFlatTrans_build_post hPre hFin hFG
        ⟨hP, hP.holds.2.2.2.2.1, fun _ _ => rfl⟩⟩
  exact flatJe_tri_of_unit_meets x args hp
    (by simp only [Spec.withCost, ccStripFlatTransSpec, Society.size, Graph.size]; exact le_rfl)
    (fun _ => le_rfl)
    (findFlatTransaction_meets_core hp hcopy hinc
      (flatJe_meets_unit_of x.toCcFlatJumpElimInput (fun _ => le_rfl) (fun _ _ => le_rfl) hje)
      (fun M_Z starts 𝒴 => flatJe_meets_unit_of ⟨x.toCcFlatJumpElimInput, M_Z, starts, 𝒴, x.rem⟩
        (fun _ => le_rfl) (fun _ _ => le_rfl) hfg)
      hext hhyp)

/-- The existing `flatTransCoreMod` meets `ccStripFlatTransSpec` for crosscap transactions
without modification. -/
theorem ccStripFlatTransCoreMod_meets {w C_disk : ℕ} {prog : Program} {idx : String → ℕ}
    {diskEntry : String}
    (hpCore : (flatTransCoreMod diskEntry).Placed prog idx)
    (hpWram : wramGraphMod.Placed prog idx)
    (hpArr : arrayMod.Placed prog idx)
    (hdisk : Meets w prog (idx diskEntry) (diskSpec w C_disk)) :
    Meets w prog (idx "find_flat_transaction") ((ccStripFlatTransSpec w C_disk).withCost fun x _ =>
      flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1)) := by
  by_cases hw1 : 1 < 2 ^ w
  · have W := flatTransCoreMod_wired hw1 hpCore hpWram hpArr hdisk
    have hje := ccStripJumpElimCoreMod_meets (w := w) W.hpJE hpWram hpArr
    have hfg := ccStripFindGoodBlock_meets (get_proc W.hpTop "flat_find_good_block") W.htest
    exact ccStripFindFlatTransaction_meets (get_proc W.hpTop "find_flat_transaction")
      W.hcopy W.hinc hje hfg W.hext
  · have hproc := get_proc (flatTransCoreMod_placed_top hpCore) "find_flat_transaction"
    sep_enter _ with _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw3
    wr_omega

end

end MinorDecomp.Wall
