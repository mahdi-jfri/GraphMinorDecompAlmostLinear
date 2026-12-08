module

public import MinorDecomp.Wall.FlatTransAlgoMain
public import MinorDecomp.Wall.StripCutsCrosscapFlip
public import MinorDecomp.Wall.StripCutsCrosscapBlockExistence
public import MinorDecomp.Wall.StripCutsCrosscapJeProg
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap spec for `flatFindGoodBlock`

Proves that the existing Word-RAM procedure `flatFindGoodBlock` (`FlatTransAlgoMain.lean`)
finds an isolated flat crosscap block when called with the flipped society vertex list
`letterFlipSites S.sites X Y` and reversed second boundary `Y.reverse`, leaving `flatBlockHitOut`
for `(S, Z, Q, XQ, YQ.reverse)` in `outBuf`, deduced from `flatFindGoodBlock_meets_core`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

lemma ccStrip_orientedTx_encode_length {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y P.paths.length) :
    (Transaction.encode ⟨List.ofFn D.pO⟩).length = P.encode.length := by
  have hpath_len : ∀ q : Path, q.reverse.encode.length = q.encode.length := fun q => by
    simp [Path.encode, Path.reverse, encList]
  have hlen_eq : ∀ i : Fin P.paths.length, (D.pO i).encode.length = (P.paths[i.1]'i.2).encode.length := by
    intro i
    rcases D.hpO_eq i with h | h
    · rw [h]
    · rw [h]; exact hpath_len _
  have hflat : ((List.ofFn D.pO).flatMap Path.encode).length = (P.paths.flatMap Path.encode).length := by
    have h1 : ∀ (l : List Path), (l.flatMap Path.encode).length = (l.map fun q => q.encode.length).sum := by
      intro l; induction l with | nil => simp | cons a t ih => simp [ih]
    rw [h1, h1]
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    exact hlen_eq ⟨i, by simpa using hi2⟩
  simp only [Transaction.encode, List.length_cons, hflat]

lemma ccStrip_c_lt_p3 {p : ℕ} (hp : 5 ≤ p) : (p - 3) * (p - 4) / 2 < p ^ 3 :=
  ft_c_lt_p3 hp

lemma ccStrip_subSlice_nodup {l : List ℕ} (h : l.Nodup) (lo hi : ℕ) :
    (subSlice l lo hi).Nodup :=
  subSlice_nodup h lo hi

lemma ccStrip_subSlice_idxOf_eq {l : List ℕ} (hnd : l.Nodup) {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi < l.length) {v : ℕ} (hv : v ∈ l) (hv1 : lo ≤ l.idxOf v) (hv2 : l.idxOf v ≤ hi) :
    (subSlice l lo hi).idxOf v = l.idxOf v - lo :=
  subSlice_idxOf_eq hnd hlo hhi hv hv1 hv2

/-- Ghost input bundle for crosscap `flatFindGoodBlock`. -/
structure CcFlatFindGoodInput extends CcFlatJumpElimInput where
  M_Z : List ℕ
  starts : List ℕ
  𝒴 : Finset (Fin P.paths.length)
  rem : ℕ

/-- Bundled pure preconditions for crosscap `flatFindGoodBlock`. -/
structure CcFlatFindGoodPre (x : CcFlatFindGoodInput) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    let pw := x.P.paths.length
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
    x.S.IsValid ∧ x.R.IsCylindrical ∧
    IsOrthogonalCrosscapTransaction x.T x.hR x.arcChoice x.hs x.hN x.P x.X x.Y ∧
    5 ≤ x.p ∧ 2 ≤ x.w' ∧ x.p + 16 ≤ x.s ∧
    97 * x.p ^ 3 * (x.w' + 40) ≤ pw ∧
    (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
    x.p ^ 3 ≤ x.starts.length ∧ x.starts.length ≤ 97 * x.p ^ 3 ∧
    x.M_Z.length = x.S.graph.n ∧
    Z.card < 8 * x.p ^ 3 ∧ x.𝒴.card < 96 * x.p ^ 3 ∧
    (∀ z ∈ Z, z ∈ CI0.verts) ∧
    (∀ i : Fin pw, i ∉ x.𝒴 → ∀ v ∈ x.D.innerHVerts i, v ∉ Z) ∧
    (∀ i : Fin pw, i ∉ x.𝒴 → ∀ v ∈ (x.D.pO i).verts, v ∉ Z) ∧
    (∀ (J : List ℕ) (i₁ i₂ : Fin pw),
      IsSimplePath x.S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin pw, v ∉ x.D.innerHVerts j) →
      (∃ u ∈ x.D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ x.D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ → i₁ ∈ x.𝒴 ∧ i₂ ∈ x.𝒴) ∧
    (∀ k : Fin (x.p ^ 3), x.starts.getD k.1 0 + (x.w' + 40) ≤ pw) ∧
    (∀ k₁ k₂ : Fin (x.p ^ 3), k₁ < k₂ → x.starts.getD k₁.1 0 + (x.w' + 40) ≤ x.starts.getD k₂.1 0) ∧
    (∀ (k : Fin (x.p ^ 3)) (d : ℕ), d < x.w' + 40 → ∀ hlt : x.starts.getD k.1 0 + d < pw,
      (⟨x.starts.getD k.1 0 + d, hlt⟩ : Fin pw) ∉ x.𝒴)

/-- Bundled word-size fit conditions for crosscap `flatFindGoodBlock`. -/
abbrev CcFlatFindGoodFit (w C_disk : ℕ) (x : CcFlatFindGoodInput) :=
  FlatFindGoodCoreFit w C_disk x.S.graph x.S.sites.length x.X.length x.Y.length
    x.P.encode.length x.P.paths.length x.p x.rem

/-- Bundled postcondition witness of crosscap `flatFindGoodBlock`. -/
structure CcFlatFindGoodPost (x : CcFlatFindGoodInput) (winK : ℕ) : Prop where
  holds :
    let pw := x.P.paths.length
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety x.S Z
    let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
    let lo := x.starts.getD winK 0 + 20
    let hi := lo + x.w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Q := canonicalLiftTx x.S.graph Z Q_orig
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Plo.last) (x.Y.idxOf Phi.last)
    winK < (x.p - 3) * (x.p - 4) / 2 ∧
    lo + x.w' ≤ pw ∧
    IsCrosscapWithSegments SZ Q XQ YQ ∧
    IsIsolatedTransaction SZ Q XQ YQ ∧
    IsFlatTransaction SZ Q XQ YQ.reverse

/-- Crosscap specification of the existing `flatFindGoodBlock` procedure when called with
`sp := letterFlipSites x.S.sites x.X x.Y` and `yp := x.Y.reverse`. -/
def ccStripFindGoodBlockSpec (w C_disk : ℕ) : Spec CcFlatFindGoodInput where
  pre := fun x =>
    (flatFindGoodBlockCoreSpec w C_disk (letterFlipSociety x.S x.X x.Y) x.S.sites.length
      x.X x.Y.reverse ⟨List.ofFn x.D.pO⟩
      x.P.encode.length x.P.paths.length x.p x.w' x.rem x.M_Z x.starts
      (CcFlatFindGoodPre x) (CcFlatFindGoodPost x)
      (fun outBuf ret winK =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
        let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
        let lo := x.starts.getD winK 0 + 20
        let hi := lo + x.w'
        let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
        let Plo := P_o.paths.getD lo ⟨[], []⟩
        let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig)
          (subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first))
          (subSlice x.Y (x.Y.idxOf Plo.last) (x.Y.idxOf Phi.last)).reverse)).pre ()
  post := fun x =>
    (flatFindGoodBlockCoreSpec w C_disk (letterFlipSociety x.S x.X x.Y) x.S.sites.length
      x.X x.Y.reverse ⟨List.ofFn x.D.pO⟩
      x.P.encode.length x.P.paths.length x.p x.w' x.rem x.M_Z x.starts
      (CcFlatFindGoodPre x) (CcFlatFindGoodPost x)
      (fun outBuf ret winK =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
        let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
        let lo := x.starts.getD winK 0 + 20
        let hi := lo + x.w'
        let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
        let Plo := P_o.paths.getD lo ⟨[], []⟩
        let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig)
          (subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first))
          (subSlice x.Y (x.Y.idxOf Plo.last) (x.Y.idxOf Phi.last)).reverse)).post ()

private lemma ccStripFindGood_blk_info (x : CcFlatFindGoodInput) (hPre : CcFlatFindGoodPre x) :
    let n := x.S.graph.n
    let m := x.S.graph.m
    let pw := x.P.paths.length
    let Z : Finset ℕ := (Finset.range n).filter fun v => x.M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety x.S Z
    let Sflip := letterFlipSociety x.S x.X x.Y
    let SZflip := deleteVertsSociety Sflip Z
    let Yrev := x.Y.reverse
    let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
    let c := (x.p - 3) * (x.p - 4) / 2
    (∀ k < c,
      let lo := x.starts.getD k 0 + 20
      let hi := lo + x.w'
      let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
      let YQ := subSlice x.Y (x.Y.idxOf Plo.last) (x.Y.idxOf Phi.last)
      let YQrev := subSlice Yrev (Yrev.idxOf Phi.last) (Yrev.idxOf Plo.last)
      lo + 1 < hi ∧ hi ≤ pw ∧ YQrev = YQ.reverse ∧ (XQ ++ YQrev).Nodup ∧
      Plo.first ∈ x.X ∧ Phi.first ∈ x.X ∧ x.X.idxOf Plo.first ≤ x.X.idxOf Phi.first ∧
      Phi.last ∈ Yrev ∧ Plo.last ∈ Yrev ∧ Yrev.idxOf Phi.last ≤ Yrev.idxOf Plo.last ∧
      (∀ q ∈ Q_orig.paths, ∀ v ∈ q.verts, v ∉ Z) ∧
      (∀ q ∈ Q_orig.paths, q.IsPathIn x.S.graph {v | v < n} {e | e < m}) ∧
      IsCrosscapWithSegments SZ (canonicalLiftTx x.S.graph Z Q_orig) XQ YQ ∧
      IsPlanarWithSegments SZflip (canonicalLiftTx x.S.graph Z Q_orig) XQ YQrev) ∧
    (∃ k : Fin c,
      let lo := x.starts.getD k.1 0 + 20
      let hi := lo + x.w'
      let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
      let YQrev := subSlice Yrev (Yrev.idxOf Phi.last) (Yrev.idxOf Plo.last)
      IsIsolatedTransaction SZflip (canonicalLiftTx x.S.graph Z Q_orig) XQ YQrev ∧
      IsFlatTransaction SZflip (canonicalLiftTx x.S.graph Z Q_orig) XQ YQrev) := by
  obtain ⟨hS, hCyl, hOT, hp5, hw'2, hps, horder, hnoKp, hst_ge, hst_le, hMZlen,
    hZcard, hYcard, hZ_CI0, hH_noZ, hpO_noZ, hno_jumps, hst_hi, hst_sep, hst_clean⟩ := hPre.holds
  let n := x.S.graph.n; let m := x.S.graph.m; let pw := x.P.paths.length
  let Z : Finset ℕ := (Finset.range n).filter fun v => x.M_Z.getD v 0 ≠ 0
  let SZ := deleteVertsSociety x.S Z
  let Sflip := letterFlipSociety x.S x.X x.Y
  let SZflip := deleteVertsSociety Sflip Z
  let Yrev := x.Y.reverse
  let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
  let c := (x.p - 3) * (x.p - 4) / 2
  have hcc : IsCrosscapWithSegments x.S x.P x.X x.Y := hOT.1
  have hP_o_len : P_o.paths.length = pw := List.length_ofFn
  have hc_lt : c < x.p ^ 3 := ft_c_lt_p3 hp5
  have hXsub : ∀ v ∈ x.X, v ∈ x.S.sites := fun v hv => isSegmentList_subset hcc.2.2.1 v hv
  have hYsub : ∀ v ∈ x.Y, v ∈ x.S.sites := fun v hv => isSegmentList_subset hcc.2.2.2.1 v hv
  have hXnd : x.X.Nodup := isSegmentList_nodup hS.2.1 hcc.2.2.1
  have hYnd : x.Y.Nodup := isSegmentList_nodup hS.2.1 hcc.2.2.2.1
  have hXYdisj : Disjoint {v | v ∈ x.X} {v | v ∈ x.Y} := hcc.2.2.2.2.1
  have hst_hi_pw : ∀ k : Fin c, x.starts.getD k.1 0 + (x.w' + 40) ≤ pw := fun k => hst_hi ⟨k.1, by wr_omega⟩
  let Qorig_k (k : ℕ) : Transaction :=
    let lo := x.starts.getD k 0 + 20
    ⟨(P_o.paths.drop lo).take (lo + x.w' - lo)⟩
  let Qblk_fin (k : Fin c) : Transaction := canonicalLiftTx x.S.graph Z (Qorig_k k.1)
  have hblk_full : ∀ (k : ℕ) (hk : k < c),
      let sk := x.starts.getD k 0
      let lo := sk + 20
      let hi := lo + x.w'
      let Lf : Fin pw := ⟨lo, by have h := hst_hi_pw ⟨k, hk⟩; dsimp only [lo, sk] at h ⊢; wr_omega⟩
      let Rf : Fin pw := ⟨lo + x.w' - 1, by have h := hst_hi_pw ⟨k, hk⟩; dsimp only [lo, sk] at h ⊢; wr_omega⟩
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
      let YQ := subSlice x.Y (x.Y.idxOf Plo.last) (x.Y.idxOf Phi.last)
      let YQrev := subSlice Yrev (Yrev.idxOf Phi.last) (Yrev.idxOf Plo.last)
      lo + 1 < hi ∧ hi ≤ pw ∧
      XQ = x.D.subBankX Lf Rf ∧ YQ = x.D.subBankY Lf Rf ∧
      YQrev = YQ.reverse ∧ (XQ ++ YQrev).Nodup ∧
      Plo.first ∈ x.X ∧ Phi.first ∈ x.X ∧ x.X.idxOf Plo.first ≤ x.X.idxOf Phi.first ∧
      Phi.last ∈ Yrev ∧ Plo.last ∈ Yrev ∧ Yrev.idxOf Phi.last ≤ Yrev.idxOf Plo.last ∧
      (∀ q ∈ (Qorig_k k).paths, ∀ v ∈ q.verts, v ∉ Z) ∧
      (∀ q ∈ (Qorig_k k).paths, q.IsPathIn x.S.graph {v | v < n} {e | e < m}) ∧
      (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths.length = x.w' ∧
      (∀ t : Fin (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths.length,
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].verts =
          (x.D.pO ⟨sk + 20 + t.1, by
            have h1 := hst_hi_pw ⟨k, hk⟩; have h2 := t.2
            simp only [Qorig_k, canonicalLiftTx, List.length_map, List.length_take,
              List.length_drop, hP_o_len, Nat.add_sub_cancel_left] at h2
            wr_omega⟩).verts ∧
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].first =
          x.D.xs ⟨sk + 20 + t.1, by
            have h1 := hst_hi_pw ⟨k, hk⟩; have h2 := t.2
            simp only [Qorig_k, canonicalLiftTx, List.length_map, List.length_take,
              List.length_drop, hP_o_len, Nat.add_sub_cancel_left] at h2
            wr_omega⟩ ∧
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].last =
          x.D.ys ⟨sk + 20 + t.1, by
            have h1 := hst_hi_pw ⟨k, hk⟩; have h2 := t.2
            simp only [Qorig_k, canonicalLiftTx, List.length_map, List.length_take,
              List.length_drop, hP_o_len, Nat.add_sub_cancel_left] at h2
            wr_omega⟩) ∧
      IsCrosscapWithSegments SZ (canonicalLiftTx x.S.graph Z (Qorig_k k)) XQ YQ ∧
      IsPlanarWithSegments SZflip (canonicalLiftTx x.S.graph Z (Qorig_k k)) XQ YQrev := by
    intro k hk
    have hhi_k := hst_hi_pw ⟨k, hk⟩
    dsimp only at hhi_k ⊢
    let sk := x.starts.getD k 0; let lo := sk + 20; let hi := lo + x.w'
    let Lf : Fin pw := ⟨lo, by wr_omega⟩
    let Rf : Fin pw := ⟨lo + x.w' - 1, by wr_omega⟩
    have hLR : Lf < Rf := Fin.mk_lt_mk.mpr (by wr_omega)
    have hPlo : P_o.paths.getD lo ⟨[], []⟩ = x.D.pO Lf := by
      rw [List.getD_eq_getElem _ _ (by rw [hP_o_len]; wr_omega)]; simp [P_o, Lf]
    have hPhi : P_o.paths.getD (hi - 1) ⟨[], []⟩ = x.D.pO Rf := by
      rw [List.getD_eq_getElem _ _ (by rw [hP_o_len]; wr_omega)]; simp [P_o, Rf, hi]
    have hXQ_eq : subSlice x.X (x.X.idxOf (P_o.paths.getD lo ⟨[], []⟩).first)
        (x.X.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).first) = x.D.subBankX Lf Rf := by
      rw [hPlo, hPhi, x.D.hpO_first Lf, x.D.hpO_first Rf]; rfl
    have hYQ_eq : subSlice x.Y (x.Y.idxOf (P_o.paths.getD lo ⟨[], []⟩).last)
        (x.Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last) = x.D.subBankY Lf Rf := by
      rw [hPlo, hPhi, x.D.hpO_last Lf, x.D.hpO_last Rf]; rfl
    have hPloY : (P_o.paths.getD lo ⟨[], []⟩).last ∈ x.Y := by
      rw [hPlo, x.D.hpO_last]; exact x.D.ys_mem_Y Lf
    have hPhiY : (P_o.paths.getD (hi - 1) ⟨[], []⟩).last ∈ x.Y := by
      rw [hPhi, x.D.hpO_last]; exact x.D.ys_mem_Y Rf
    have hY_ord : x.Y.idxOf (P_o.paths.getD lo ⟨[], []⟩).last ≤
        x.Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last := by
      rw [hPlo, hPhi, x.D.hpO_last, x.D.hpO_last]
      exact le_of_lt (x.D.ys_idxOf_strictMono hS hcc hLR)
    have hPhiY_lt : x.Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last < x.Y.length :=
      List.idxOf_lt_length_iff.mpr hPhiY
    have hYQrev_eq : subSlice Yrev (Yrev.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)
        (Yrev.idxOf (P_o.paths.getD lo ⟨[], []⟩).last) =
        (subSlice x.Y (x.Y.idxOf (P_o.paths.getD lo ⟨[], []⟩).last)
          (x.Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)).reverse := by
      dsimp only [Yrev]
      rw [ccStrip_idxOf_reverse hYnd hPhiY, ccStrip_idxOf_reverse hYnd hPloY]
      exact ccStrip_subSlice_reverse hY_ord hPhiY_lt
    have hYrev_ord : Yrev.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last ≤
        Yrev.idxOf (P_o.paths.getD lo ⟨[], []⟩).last := by
      dsimp only [Yrev]
      rw [ccStrip_idxOf_reverse hYnd hPhiY, ccStrip_idxOf_reverse hYnd hPloY]; wr_omega
    let Qfn : Transaction :=
      ⟨List.ofFn fun t : Fin (Rf.1 - Lf.1 + 1) => x.D.pO ⟨Lf.1 + t.1, by have := Rf.2; wr_omega⟩⟩
    have hmw : Rf.1 - Lf.1 + 1 = x.w' := by dsimp only [Lf, Rf, lo, hi]; wr_omega
    have hQorig_eq : Qfn = Qorig_k k := by
      dsimp only [Qfn, Qorig_k]; simp only [Nat.add_sub_cancel_left]; congr 1
      rw [show P_o.paths = List.ofFn x.D.pO from rfl, ofFn_drop_take_eq x.D.pO (by wr_omega)]
      refine List.ext_getElem (by simp [hmw]) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn]; rfl
    have hnoZ_k : ∀ j : Fin pw, Lf ≤ j → j ≤ Rf → ∀ v ∈ (x.D.pO j).verts, v ∉ Z := by
      intro j hj1 hj2 v hv
      have hj1' : sk + 20 ≤ j.1 := hj1
      have hj2' : j.1 ≤ sk + 20 + x.w' - 1 := hj2
      have hd : j.1 - sk < x.w' + 40 := by wr_omega
      have hjlt : sk + (j.1 - sk) < x.P.paths.length := by have := j.2; dsimp only [pw] at this; wr_omega
      have hclean := hst_clean ⟨k, by wr_omega⟩ (j.1 - sk) hd hjlt
      have hjeq : (⟨sk + (j.1 - sk), hjlt⟩ : Fin x.P.paths.length) = j := Fin.ext (by dsimp only; wr_omega)
      rw [hjeq] at hclean; exact hpO_noZ j hclean v hv
    obtain ⟨hQlen_fn, hQprops_fn, hQcc_fn⟩ := ccStrip_canonicalLiftTx_block hS x.D hcc hLR hnoZ_k
    have hQlen : (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths.length = x.w' := by
      rw [← hQorig_eq]; dsimp only [Qfn]; wr_omega
    have hQcc : IsCrosscapWithSegments SZ (canonicalLiftTx x.S.graph Z (Qorig_k k))
        (subSlice x.X (x.X.idxOf (P_o.paths.getD lo ⟨[], []⟩).first)
          (x.X.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).first))
        (subSlice x.Y (x.Y.idxOf (P_o.paths.getD lo ⟨[], []⟩).last)
          (x.Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)) := by
      rw [← hQorig_eq, hXQ_eq, hYQ_eq]; exact hQcc_fn
    have hQpl_flip : IsPlanarWithSegments SZflip (canonicalLiftTx x.S.graph Z (Qorig_k k))
        (subSlice x.X (x.X.idxOf (P_o.paths.getD lo ⟨[], []⟩).first)
          (x.X.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).first))
        (subSlice Yrev (Yrev.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)
          (Yrev.idxOf (P_o.paths.getD lo ⟨[], []⟩).last)) := by
      rw [hYQrev_eq]; exact ccStrip_crosscap_to_planar_flip hXsub hYsub hQcc
    have hQprops : ∀ t : Fin (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths.length,
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].verts =
          (x.D.pO ⟨sk + 20 + t.1, by have := t.2; wr_omega⟩).verts ∧
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].first =
          x.D.xs ⟨sk + 20 + t.1, by have := t.2; wr_omega⟩ ∧
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].last =
          x.D.ys ⟨sk + 20 + t.1, by have := t.2; wr_omega⟩ := by
      intro t
      have ht' : t.1 < (canonicalLiftTx x.S.graph Z Qfn).paths.length := by rw [hQorig_eq]; exact t.2
      have hpath_eq : (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t] =
          (canonicalLiftTx x.S.graph Z Qfn).paths[t.1]'ht' := by
        simp only [Fin.getElem_fin]; congr 1
        exact congrArg (fun q => (canonicalLiftTx x.S.graph Z q).paths) hQorig_eq.symm
      rw [hpath_eq]; exact hQprops_fn ⟨t.1, ht'⟩
    have hXYnd : (subSlice x.X (x.X.idxOf (P_o.paths.getD lo ⟨[], []⟩).first)
        (x.X.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).first) ++
        subSlice Yrev (Yrev.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)
          (Yrev.idxOf (P_o.paths.getD lo ⟨[], []⟩).last)).Nodup := by
      rw [hYQrev_eq, List.nodup_append]
      refine ⟨subSlice_nodup hXnd _ _, List.nodup_reverse.mpr (subSlice_nodup hYnd _ _),
        fun a ha b hb hab => ?_⟩
      subst hab
      exact Set.disjoint_left.mp hXYdisj ((subSlice_sublist x.X _ _).subset ha)
        ((subSlice_sublist x.Y _ _).subset (List.mem_reverse.mp hb))
    have hQnoZ : ∀ q ∈ (Qorig_k k).paths, ∀ v ∈ q.verts, v ∉ Z := by
      intro q hq v hv; rw [← hQorig_eq] at hq
      rcases List.mem_ofFn.mp hq with ⟨t, rfl⟩
      exact hnoZ_k ⟨Lf.1 + t.1, by have := Rf.2; wr_omega⟩
        (Fin.mk_le_mk.mpr (by dsimp only [Lf]; wr_omega))
        (Fin.mk_le_mk.mpr (by have := t.2; dsimp only [Lf, Rf]; wr_omega)) v hv
    have hQpaths : ∀ q ∈ (Qorig_k k).paths, q.IsPathIn x.S.graph {v | v < n} {e | e < m} := by
      intro q hq; rw [← hQorig_eq] at hq
      rcases List.mem_ofFn.mp hq with ⟨t, rfl⟩; exact (x.D.hpO_path _).1
    refine ⟨by wr_omega, by wr_omega, hXQ_eq, hYQ_eq, hYQrev_eq, hXYnd,
      by rw [hPlo, x.D.hpO_first]; exact x.D.xs_mem_X Lf,
      by rw [hPhi, x.D.hpO_first]; exact x.D.xs_mem_X Rf,
      by rw [hPlo, hPhi, x.D.hpO_first, x.D.hpO_first]; exact le_of_lt (x.D.xs_idxOf_strictMono hS hcc hLR),
      List.mem_reverse.mpr hPhiY, List.mem_reverse.mpr hPloY, hYrev_ord,
      hQnoZ, hQpaths, hQlen, hQprops, hQcc, hQpl_flip⟩
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨h1, h2, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, h17, h18⟩ := hblk_full k hk
    exact ⟨h1, h2, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h17, h18⟩
  · have hgood := x.D.ccStrip_exists_good_clean_block hS hCyl hOT hp5 hw'2 hps hnoKp Z x.𝒴
      (fun k => x.starts.getD k.1 0) hZ_CI0 hH_noZ hpO_noZ hno_jumps hst_hi hst_sep hst_clean
      Qblk_fin (fun k => (hblk_full k.1 k.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun k t => (hblk_full k.1 k.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t)
      (fun k => by
        obtain ⟨_, _, hXQ, hYQ, _, _, _, _, _, _, _, _, _, _, _, _, hCc, _⟩ := hblk_full k.1 k.2
        rw [hXQ, hYQ] at hCc; exact hCc)
    rcases hgood with ⟨k, hIso, hFlat⟩
    obtain ⟨_, _, hXQ, hYQ, hYQrev, _⟩ := hblk_full k.1 k.2
    have hIso' : IsIsolatedTransaction SZ (Qblk_fin k)
        (subSlice x.X (x.X.idxOf (P_o.paths.getD (x.starts.getD k.1 0 + 20) ⟨[], []⟩).first)
          (x.X.idxOf (P_o.paths.getD (x.starts.getD k.1 0 + 20 + x.w' - 1) ⟨[], []⟩).first))
        (subSlice x.Y (x.Y.idxOf (P_o.paths.getD (x.starts.getD k.1 0 + 20) ⟨[], []⟩).last)
          (x.Y.idxOf (P_o.paths.getD (x.starts.getD k.1 0 + 20 + x.w' - 1) ⟨[], []⟩).last)) :=
      hXQ.symm ▸ hYQ.symm ▸ hIso
    have hFlat' : IsFlatTransaction SZ (Qblk_fin k)
        (subSlice x.X (x.X.idxOf (P_o.paths.getD (x.starts.getD k.1 0 + 20) ⟨[], []⟩).first)
          (x.X.idxOf (P_o.paths.getD (x.starts.getD k.1 0 + 20 + x.w' - 1) ⟨[], []⟩).first))
        (subSlice x.Y (x.Y.idxOf (P_o.paths.getD (x.starts.getD k.1 0 + 20) ⟨[], []⟩).last)
          (x.Y.idxOf (P_o.paths.getD (x.starts.getD k.1 0 + 20 + x.w' - 1) ⟨[], []⟩).last)).reverse :=
      hXQ.symm ▸ hYQ.symm ▸ hFlat
    refine ⟨k, ?_, ?_⟩
    · rw [hYQrev]; exact (ccStrip_isolated_iff_flip hXsub hYsub _ _ _).mpr hIso'
    · rw [hYQrev]; exact (ccStrip_flat_iff_flip hXsub hYsub _ _ _).mpr hFlat'

/-- The **existing** `flatFindGoodBlock` Word-RAM procedure finds an isolated flat crosscap block
when called with `sp := letterFlipSites S.sites X Y` and `yp := Y.reverse`, deduced directly from
`flatFindGoodBlock_meets_core`. -/
theorem ccStripFindGoodBlock_meets {w C_disk : ℕ} {prog : Program} {f testBlockP : ℕ}
    (hp : prog.procs[f]? = some (flatFindGoodBlock testBlockP))
    (htest : Meets w prog testBlockP ((flatTestBlockIsoAndFlatSpec w C_disk).withCost fun x _ =>
      flatBlockTestCost C_disk x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length)) :
    Meets w prog f ((ccStripFindGoodBlockSpec w C_disk).withCost fun x _ =>
      flatFindGoodBlockCost C_disk x.p x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length) := by
  refine ⟨_, hp, fun x args => ?_⟩
  have hhyp : FlatFindGoodCoreHyp (letterFlipSociety x.S x.X x.Y) x.S.sites.length
      x.X x.Y.reverse ⟨List.ofFn x.D.pO⟩
      x.P.encode.length x.P.paths.length x.p x.w' x.M_Z x.starts
      (CcFlatFindGoodPre x) (CcFlatFindGoodPost x)
      (fun outBuf ret winK =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
        let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
        let lo := x.starts.getD winK 0 + 20
        let hi := lo + x.w'
        let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
        let Plo := P_o.paths.getD lo ⟨[], []⟩
        let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig)
          (subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first))
          (subSlice x.Y (x.Y.idxOf Plo.last) (x.Y.idxOf Phi.last)).reverse) :=
    ⟨fun hPre => by
        obtain ⟨hS, hCyl, hOT, hp5, hw'2, hps, horder, _, hst_ge, hst_le, hMZlen,
          _, _, hZ_CI0, _, _, _, hst_hi, _, _⟩ := hPre.holds
        have hcc := hOT.1
        have hXsub : ∀ v ∈ x.X, v ∈ x.S.sites := fun v hv => isSegmentList_subset hcc.2.2.1 v hv
        have hYsub : ∀ v ∈ x.Y, v ∈ x.S.sites := fun v hv => isSegmentList_subset hcc.2.2.2.1 v hv
        have hXnd : x.X.Nodup := isSegmentList_nodup hS.2.1 hcc.2.2.1
        have hYnd : x.Y.Nodup := isSegmentList_nodup hS.2.1 hcc.2.2.2.1
        have hXYdisj : Disjoint {v | v ∈ x.X} {v | v ∈ x.Y} := hcc.2.2.2.2.1
        have hmem_flip : ∀ v, v ∈ letterFlipSites x.S.sites x.X x.Y ↔ v ∈ x.S.sites :=
          letterFlipSites_mem hXsub hYsub
        refine ⟨ccStrip_letterFlip_isValid hS hcc.2.2.1 hcc.2.2.2.1 hXYdisj,
          ccStrip_letterFlipSites_length hS.2.1 hXnd hYnd hXsub hYsub hXYdisj,
          hp5, hw'2, horder, hst_ge, hst_le, hMZlen, List.length_ofFn,
          ccStrip_orientedTx_encode_length x.D,
          fun z hz hmem => ci0_misses_sites x.T hCyl x.arcChoice (by wr_omega) x.hN (hZ_CI0 z hz) ((hmem_flip z).mp hmem),
          fun v hv => (hmem_flip v).mpr (hXsub v hv),
          fun v hv => (hmem_flip v).mpr (hYsub v (List.mem_reverse.mp hv)),
          hXnd, List.nodup_reverse.mpr hYnd,
          fun q hq => by
            rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
            have hpi := (x.D.hpO_path i).1
            exact ⟨hpi.1, hpi.2.2.2.1, fun e he => by
              rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩; exact (hpi.2.2.2.2 ⟨idx, hidx⟩).1⟩,
          hst_hi⟩,
      fun hPre k hk => by
        obtain ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, h14⟩ :=
          (ccStripFindGood_blk_info x hPre).1 k hk
        exact ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10, h11, h12, h14⟩,
      fun hPre => (ccStripFindGood_blk_info x hPre).2,
      fun hPre winK hwinK hIso hFlat => by
        obtain ⟨_, h2, hYQrev, _, _, _, _, _, _, _, _, _, hCc, _⟩ :=
          (ccStripFindGood_blk_info x hPre).1 winK hwinK
        have hcc := hPre.holds.2.2.1.1
        have hXsub : ∀ v ∈ x.X, v ∈ x.S.sites := fun v hv => isSegmentList_subset hcc.2.2.1 v hv
        have hYsub : ∀ v ∈ x.Y, v ∈ x.S.sites := fun v hv => isSegmentList_subset hcc.2.2.2.1 v hv
        rw [hYQrev] at hIso hFlat
        exact ⟨⟨hwinK, h2, hCc,
          (ccStrip_isolated_iff_flip hXsub hYsub _ _ _).mp hIso,
          (ccStrip_flat_iff_flip hXsub hYsub _ _ _).mp hFlat⟩⟩,
      fun hPre winK hwinK outBuf newHp => by
        obtain ⟨_, _, hYQrev, _⟩ := (ccStripFindGood_blk_info x hPre).1 winK hwinK
        have hS := hPre.holds.1
        have hcc := hPre.holds.2.2.1.1
        dsimp only at hYQrev ⊢
        rw [hYQrev]
        exact ccStrip_flatBlockHitOut_flip_eq hS hcc.2.2.1 hcc.2.2.2.1 hcc.2.2.2.2.1 _ _ _⟩
  exact flatJe_tri_of_unit_meets x args hp le_rfl (fun _ => le_rfl)
    (flatFindGoodBlock_meets_core hp htest hhyp)

end

end MinorDecomp.Wall
