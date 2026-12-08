module

public import MinorDecomp.Wall.StripCutsAlgoSingle
public import MinorDecomp.Wall.StripCutsCrosscapFlatTrans
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap spec for the existing `stripCutsSingle` procedure

Proves that the existing Word-RAM procedure `stripCutsSingle` (`StripCutsAlgoSingle.lean`)
satisfies the crosscap Lemma 10.6 single-family specification when invoked with the flipped
boundary `sp := letterFlipSites S.sites X Y` and reversed second boundary `yp := Y.reverse`,
reusing `sc_extract_substrip_oriented`, `sc_single_blocks_exist_guard_free`,
`stripScanGuardBlocks`, `stripGuardScan`, and `stripEmitDrawnSubstrip` verbatim.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Inner time/space factor for the existing `stripCutsSingle` call inside `stripCutsCrosscap`,
leaving ample headroom for `ccStripBuildFlipSites` inside `stripCutsFactor C_disk`. -/
def ccStripSingleFactor (C_disk : ℕ) (p : ℕ) : ℕ :=
  (8 * C_disk + 500000) * (p ^ 3 + 1)

private lemma ccSingle_isSegment_of_isSegmentList {Ω L : List ℕ} (h : IsSegmentList Ω L) :
    IsSegment Ω {v | v ∈ L} := by
  obtain ⟨r, ⟨suf, hrot⟩⟩ := h
  have hlen : L.length ≤ Ω.length := by
    have := congrArg List.length hrot
    rw [List.length_append, List.length_rotate] at this; wr_omega
  refine ⟨r, L.length, hlen, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv
    rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    have hpos : (r + j) % Ω.length < Ω.length := Nat.mod_lt _ (by wr_omega)
    rw [List.getD_eq_getElem _ _ hpos]
    have hget : (Ω.rotate r)[j]'(by rw [List.length_rotate]; wr_omega) = Ω[(r + j) % Ω.length]'hpos := by
      rw [List.getElem_rotate]; congr 1; rw [Nat.add_comm]
    rw [← hget]
    have hpref : (L ++ suf)[j]'(by simp; wr_omega) = L[j]'hj := List.getElem_append_left hj
    rw [← hpref]
    congr 1; exact hrot.symm
  · rintro ⟨j, hj, rfl⟩
    have hpos : (r + j) % Ω.length < Ω.length := Nat.mod_lt _ (by wr_omega)
    rw [List.getD_eq_getElem _ _ hpos]
    have hget : (Ω.rotate r)[j]'(by rw [List.length_rotate]; wr_omega) = Ω[(r + j) % Ω.length]'hpos := by
      rw [List.getElem_rotate]; congr 1; rw [Nat.add_comm]
    rw [← hget]
    have hpref : (L ++ suf)[j]'(by simp; wr_omega) = L[j]'hj := List.getElem_append_left hj
    have hmem : (Ω.rotate r)[j]'(by rw [List.length_rotate]; wr_omega) = L[j]'hj := by
      rw [← hpref]; congr 1; exact hrot.symm
    rw [hmem]
    exact List.getElem_mem hj

/-- Converse of `ccStrip_crosscap_to_planar_flip`: a planar transaction `(Q, XQ, YQ.reverse)` in
`deleteVertsSociety (letterFlipSociety S X Y) Z` whose boundaries `XQ ⊆ X`, `YQ ⊆ Y` are contiguous
segments of `S.sites` is a crosscap transaction `(Q, XQ, YQ)` in `deleteVertsSociety S Z`. -/
lemma ccStrip_planar_flip_to_crosscap {S : Society} {Z : Finset ℕ} {X Y XQ YQ : List ℕ}
    (hX_sub : ∀ v ∈ X, v ∈ S.sites) (hY_sub : ∀ v ∈ Y, v ∈ S.sites)
    (hXY_cyc : CyclicSublist (X ++ Y) S.sites ∨ CyclicSublist (X ++ Y) S.sites.reverse)
    (hXQ_seg : IsSegmentList S.sites XQ) (hYQ_seg : IsSegmentList S.sites YQ)
    (hXQ_sub : XQ.Sublist X) (hYQ_sub : YQ.Sublist Y)
    {Q : Transaction}
    (hPl : IsPlanarWithSegments (deleteVertsSociety (letterFlipSociety S X Y) Z) Q XQ YQ.reverse) :
    IsCrosscapWithSegments (deleteVertsSociety S Z) Q XQ YQ := by
  have hmem : ∀ v, v ∈ (deleteVertsSociety (letterFlipSociety S X Y) Z).sites ↔
      v ∈ (deleteVertsSociety S Z).sites := letterFlipSites_mem hX_sub hY_sub
  have hdisj : Disjoint {v | v ∈ XQ} {v | v ∈ YQ} := by
    have heq : {v | v ∈ YQ.reverse} = {v | v ∈ YQ} := by ext v; simp
    rw [← heq]; exact hPl.2.2.2.2.1
  obtain ⟨xs, ys, hxs_len, hys_len, hends, hxs_sub, hys_rev_sub⟩ := hPl.2.2.2.2.2.2
  have hys_sub : ys.Sublist YQ := List.reverse_sublist.mp hys_rev_sub
  have htx : Q.IsTransaction (deleteVertsSociety S Z) := by
    refine ⟨?_, hPl.1.2.1, ?_⟩
    · intro q hq
      obtain ⟨hpath, hinner⟩ := hPl.1.1 q hq
      exact ⟨hpath, fun v hv hvs => hinner v hv ((hmem v).mpr hvs)⟩
    · refine ⟨{v | v ∈ XQ}, {v | v ∈ YQ},
        ccSingle_isSegment_of_isSegmentList hXQ_seg,
        ccSingle_isSegment_of_isSegmentList hYQ_seg, hdisj, fun q hq => ?_⟩
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      have hfi := hends ⟨i, hi⟩
      have hxm : xs[i]'(hxs_len.symm ▸ hi) ∈ XQ := hxs_sub.subset (List.getElem_mem _)
      have hym : ys[i]'(hys_len.symm ▸ hi) ∈ YQ := hys_sub.subset (List.getElem_mem _)
      rcases hfi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ hxm, h2 ▸ hym⟩
      · exact Or.inr ⟨h1 ▸ hym, h2 ▸ hxm⟩
  have hcyc : CyclicSublist (XQ ++ YQ) (deleteVertsSociety S Z).sites ∨
      CyclicSublist (XQ ++ YQ) (deleteVertsSociety S Z).sites.reverse := by
    have hsub : (XQ ++ YQ).Sublist (X ++ Y) := List.Sublist.append hXQ_sub hYQ_sub
    rcases hXY_cyc with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨r, hsub.trans hr⟩
    · exact Or.inr ⟨r, hsub.trans hr⟩
  exact ⟨htx, hPl.2.1, hXQ_seg, hYQ_seg, hdisj, hcyc, xs, ys, hxs_len, hys_len, hends, hxs_sub, hys_sub⟩

/-- Ghost input bundle for the inner crosscap `stripCutsSingle` call (with explicit `D`). -/
structure CcStripCutsSingleInput where
  S : Society
  R : Rendition
  T : TracedMap S R
  hR : R.IsRendition S
  arcChoice : Fin R.cells.length → Bool
  p : ℕ
  nTarget : ℕ
  C : Fin (lemma106L p) → Cycle
  hN : T.IsNest hR C
  P : Transaction
  X : List ℕ
  Y : List ℕ
  D : CrosscapOrthTransData T hR arcChoice (by simp [lemma106L]) hN P X Y P.paths.length
  guards : Transaction
  M_CI0 : List ℕ
  rem : ℕ

/-- Bundled graph-theoretic preconditions of crosscap `stripCutsSingle`. -/
structure CcStripCutsSinglePre (x : CcStripCutsSingleInput) : Prop where
  holds :
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    x.S.IsValid ∧ x.R.IsCylindrical ∧
    5 ≤ x.p ∧ 2 ≤ x.nTarget ∧
    IsOrthogonalCrosscapTransaction x.T x.hR x.arcChoice (by simp [lemma106L]) x.hN x.P x.X x.Y ∧
    lemma106A x.p * x.nTarget ≤ x.P.paths.length ∧
    (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
    (∀ g ∈ x.guards.paths,
      g.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m} ∧
      g.first ∈ x.S.sites ∧ g.last ∈ x.S.sites ∧ ∀ v ∈ g.inner, v ∉ x.S.sites) ∧
    (∀ i j : Fin x.guards.paths.length, i ≠ j →
      ∀ v ∈ x.guards.paths[i].verts, v ∉ x.guards.paths[j].verts) ∧
    (∀ g ∈ x.guards.paths, ∀ q ∈ x.P.paths, Disjoint {v | v ∈ g.verts} {v | v ∈ q.verts}) ∧
    (∀ g ∈ x.guards.paths, g.first ∉ x.X ∧ g.first ∉ x.Y ∧ g.last ∉ x.X ∧ g.last ∉ x.Y) ∧
    x.M_CI0.length = x.S.graph.n ∧
    (∀ v < x.S.graph.n, x.M_CI0.getD v 0 ≠ 0 ↔ v ∈ CI0.verts)

/-- Direct word-size fit conditions for crosscap `stripCutsSingle`. -/
structure CcStripCutsSingleFit (w : ℕ) (C : ℕ → ℕ) (x : CcStripCutsSingleInput)
    (g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp : ℕ) : Prop where
  holds :
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let r0Len := (x.C r0).verts.length
    let inSz := stripSingleInputSize x.S x.P r0Len x.guards
    g + x.S.graph.encode.length < 2 ^ w ∧
    sp + sLen < 2 ^ w ∧ xp + x.X.length < 2 ^ w ∧ yp + x.Y.length < 2 ^ w ∧
    tx + x.P.encode.length < 2 ^ w ∧ r0Ptr + r0Len < 2 ^ w ∧
    mci + n < 2 ^ w ∧ gd + x.guards.encode.length < 2 ^ w ∧
    mzOut + n < 2 ^ w ∧ qOut + x.P.encode.length < 2 ^ w ∧
    outBuf + flatBlockOutSpace n m sLen < 2 ^ w ∧
    curHp + C x.p * inSz + x.rem < 2 ^ w ∧
    x.P.paths.length + 1 < 2 ^ w ∧ 3 < 2 ^ w

/-- Bundled postcondition of crosscap `stripCutsSingle`: the conclusion of
`Wall.Lemma106CrosscapStatement`, with the boundaries trimmed to the outer paths. Both boundaries
run in the order of the paths, so the trim is `StripBanksTrimmed` on `XQ` and `YQ.reverse`. The
drawn vortex-free disk rendition on `XQ ++ YQ.reverse` is held in
`flatBlockHitOut outBuf newHp x.S Z Q XQ YQ.reverse`. -/
structure CcStripCutsSinglePost (x : CcStripCutsSingleInput) (M_Z : List ℕ) (Q_orig : Transaction)
    (XQ YQ : List ℕ) : Prop where
  holds :
    let r_pen : Fin (lemma106L x.p) := ⟨x.p + 17, by simp [lemma106L]⟩
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety x.S Z
    let Q := canonicalLiftTx x.S.graph Z Q_orig
    M_Z.length = x.S.graph.n ∧
    Wram.markSet M_Z = (Z : Set ℕ) ∧
    Z.card ≤ lemma106A x.p ∧
    (∀ z ∈ Z, z ∉ x.S.sites ∧ z ∉ (x.C r_pen).verts ∧
      z ∉ (x.T.outerSubgraph x.arcChoice
        (x.T.fullTrace x.hR (x.hN.grounded r_pen) (x.hN.avoids_center r_pen))).verts) ∧
    Q_orig.paths.length = x.nTarget ∧
    Q_orig.encode.length ≤ x.P.encode.length ∧
    Q.paths.length = x.nTarget ∧
    (∀ q ∈ Q.paths, ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
    XQ.Sublist x.X ∧ YQ.Sublist x.Y ∧
    StripBanksTrimmed x.S.graph Z Q XQ YQ.reverse x.nTarget ∧
    IsCrosscapWithSegments SZ Q XQ YQ ∧
    IsIsolatedTransaction SZ Q XQ YQ ∧
    IsFlatTransaction SZ Q XQ YQ.reverse ∧
    (∀ gd ∈ x.guards.paths, Disjoint {v | v ∈ gd.verts} (stripSubgraph SZ Q XQ YQ).verts) ∧
    (∀ q ∈ Q_orig.paths, (∀ v ∈ q.verts, v < x.S.graph.n ∧ v ∉ Z) ∧
      q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m})

/-- Crosscap Word-RAM specification of the existing `stripCutsSingle` procedure when called with
`sp := letterFlipSites x.S.sites x.X x.Y` and `yp := x.Y.reverse`. -/
def ccStripCutsSingleSpec (w : ℕ) (C : ℕ → ℕ) : Spec CcStripCutsSingleInput where
  pre := fun x args =>
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let r0Len := (x.C r0).verts.length
    let inSz := stripSingleInputSize x.S x.P r0Len x.guards
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ) (gd : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (curHp : ℕ),
    ⌜args = [g, sp, sLen, xp, x.X.length, yp, x.Y.length, tx, x.P.encode.length,
        r0Ptr, r0Len, mci, gd, x.p, x.nTarget, mzOut, qOut, outBuf, curHp] ∧
      CcStripCutsSinglePre x ∧
      CcStripCutsSingleFit w C x g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp⌝ *
      Assn.list g x.S.graph.encode * Assn.list sp (letterFlipSites x.S.sites x.X x.Y) *
      Assn.list xp x.X * Assn.list yp x.Y.reverse * Assn.list tx x.P.encode *
      Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.list gd x.guards.encode *
      Assn.free mzOut n * Assn.free qOut x.P.encode.length *
      Assn.block outBuf (flatBlockOutSpace n m sLen) *
      Assn.free curHp (C x.p * inSz + x.rem) *
      $ (C x.p * inSz : ℤ)
  post := fun x args newHp =>
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let r0Len := (x.C r0).verts.length
    let inSz := stripSingleInputSize x.S x.P r0Len x.guards
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ) (gd : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (curHp : ℕ)
      (M_Z : List ℕ) (Q_orig : Transaction) (XQ : List ℕ) (YQ : List ℕ),
    let Z : Finset ℕ := (Finset.range n).filter fun v => M_Z.getD v 0 ≠ 0
    let Q := canonicalLiftTx x.S.graph Z Q_orig
    ⌜args = [g, sp, sLen, xp, x.X.length, yp, x.Y.length, tx, x.P.encode.length,
        r0Ptr, r0Len, mci, gd, x.p, x.nTarget, mzOut, qOut, outBuf, curHp] ∧
      newHp ≤ curHp + C x.p * inSz ∧
      CcStripCutsSinglePost x M_Z Q_orig XQ YQ⌝ *
      Assn.list g x.S.graph.encode * Assn.list sp (letterFlipSites x.S.sites x.X x.Y) *
      Assn.list xp x.X * Assn.list yp x.Y.reverse * Assn.list tx x.P.encode *
      Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.list gd x.guards.encode *
      Assn.list mzOut M_Z *
      Assn.list qOut Q_orig.encode *
      Assn.block (qOut + Q_orig.encode.length) (x.P.encode.length - Q_orig.encode.length) *
      flatBlockHitOut outBuf newHp x.S Z Q XQ YQ.reverse *
      Assn.free newHp x.rem

private lemma ccSingle_anti_Yrev {Qall_orig : Transaction} {Yall : List ℕ}
    (hYall_nd : Yall.Nodup)
    (hends : ∀ i : Fin Qall_orig.paths.length, Qall_orig.paths[i].last ∈ Yall)
    (hmonoY : StrictMono fun i : Fin Qall_orig.paths.length => Yall.idxOf Qall_orig.paths[i].last) :
    StrictAnti fun i : Fin Qall_orig.paths.length => Yall.reverse.idxOf Qall_orig.paths[i].last := by
  intro a b hab
  dsimp only
  rw [ccStrip_idxOf_reverse hYall_nd (hends a), ccStrip_idxOf_reverse hYall_nd (hends b)]
  have hlt : Yall.idxOf Qall_orig.paths[a].last < Yall.idxOf Qall_orig.paths[b].last := hmonoY hab
  have hlb : Yall.idxOf Qall_orig.paths[b].last < Yall.length :=
    List.idxOf_lt_length_iff.mpr (hends b)
  wr_omega

/-- Pure soundness bridge for crosscap `stripCutsSingle`. -/
private lemma ccSingle_build_post {x : CcStripCutsSingleInput} (hPre : CcStripCutsSinglePre x)
    {M_Z : List ℕ} {Qall_orig : Transaction} {Xall Yall : List ℕ}
    (hFT : CcFlatTransPost ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
        x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, 0⟩
      M_Z Qall_orig Xall Yall)
    {marks : List ℕ} {winB : ℕ}
    (hScan : ScanGuardBlocksPost ⟨letterFlipSociety x.S x.X x.Y,
        (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0,
        Xall, Yall.reverse, Qall_orig, M_Z,
        flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0),
        x.nTarget, 8 * x.p ^ 3, x.S.sites.length⟩ marks)
    (hwin_lt : winB < marks.length) (hwin_zero : marks.getD winB 0 = 0) :
    let lo := winB * x.nTarget
    let hi := lo + x.nTarget
    let Q_orig : Transaction := ⟨(Qall_orig.paths.drop lo).take (hi - lo)⟩
    let Plo := Qall_orig.paths.getD lo ⟨[], []⟩
    let Phi := Qall_orig.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice Xall (Xall.idxOf Plo.first) (Xall.idxOf Phi.first)
    let YQ := subSlice Yall (Yall.idxOf Plo.last) (Yall.idxOf Phi.last)
    let YQrev := subSlice Yall.reverse (Yall.reverse.idxOf Phi.last) (Yall.reverse.idxOf Plo.last)
    YQrev = YQ.reverse ∧
    CcStripCutsSinglePost x M_Z Q_orig XQ YQ ∧
    EmitSubstripPre ⟨⟨letterFlipSociety x.S x.X x.Y,
      (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0,
      Xall, Yall.reverse, Qall_orig, lo, hi, M_Z, x.S.sites.length⟩, 0⟩ := by
  obtain ⟨hS, hCyl, hp5, hn2, hOT, _, _, hgd_p, _, _, _, _, _⟩ := hPre.holds
  obtain ⟨hMZlen, hZcard, hZ_CI0, hQall_len, hQall_enc, hQall_props, hQall_orig, _, _,
    hXall_sub, hYall_sub, hXall_nd, hYall_nd, _, hends, hmonoX, hmonoY,
    hCcAll, hPlFlip, hIsoAll, hFlatAll⟩ := hFT.holds
  dsimp only at hMZlen hZcard hZ_CI0 hQall_len hQall_enc hQall_props hQall_orig
  dsimp only at hXall_sub hYall_sub hXall_nd hYall_nd hends hmonoX hmonoY
  dsimp only at hCcAll hPlFlip hIsoAll hFlatAll
  obtain ⟨hmlen, hmarks_iff⟩ := hScan.holds
  dsimp only at hmlen hmarks_iff
  wr_set Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
  wr_set SZ := deleteVertsSociety x.S Z
  wr_set Sflip := letterFlipSociety x.S x.X x.Y
  wr_set SZflip := deleteVertsSociety Sflip Z
  wr_set lo := winB * x.nTarget
  wr_set hi := lo + x.nTarget
  wr_set Q_orig : Transaction := ⟨(Qall_orig.paths.drop lo).take (hi - lo)⟩
  wr_set Q := canonicalLiftTx x.S.graph Z Q_orig
  wr_set Plo := Qall_orig.paths.getD lo ⟨[], []⟩
  wr_set Phi := Qall_orig.paths.getD (hi - 1) ⟨[], []⟩
  wr_set XQ := subSlice Xall (Xall.idxOf Plo.first) (Xall.idxOf Phi.first)
  wr_set YQ := subSlice Yall (Yall.idxOf Plo.last) (Yall.idxOf Phi.last)
  wr_set YQrev := subSlice Yall.reverse (Yall.reverse.idxOf Phi.last) (Yall.reverse.idxOf Plo.last)
  have hXseg : IsSegmentList x.S.sites x.X := hOT.1.2.2.1
  have hYseg : IsSegmentList x.S.sites x.Y := hOT.1.2.2.2.1
  have hXsub : ∀ v ∈ x.X, v ∈ x.S.sites := isSegmentList_subset hXseg
  have hYsub : ∀ v ∈ x.Y, v ∈ x.S.sites := isSegmentList_subset hYseg
  have hSflip_val : Sflip.IsValid := ccStrip_letterFlip_isValid hS hXseg hYseg hOT.1.2.2.2.2.1
  have hwinB_lt : winB < 8 * x.p ^ 3 + 1 := by wr_omega
  have hhi_le : hi ≤ Qall_orig.paths.length := by
    have h1 : (winB + 1) * x.nTarget ≤ (8 * x.p ^ 3 + 1) * x.nTarget := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : lo + x.nTarget = (winB + 1) * x.nTarget := by dsimp only [lo]; ring
    wr_omega
  let idx : Fin x.nTarget → Fin Qall_orig.paths.length := fun i => ⟨lo + i.1, by have := i.2; wr_omega⟩
  have hidx : StrictMono idx := fun a b hab => Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; wr_omega)
  have hIsoFlip : IsIsolatedTransaction SZflip (canonicalLiftTx Sflip.graph Z Qall_orig) Xall Yall.reverse :=
    (ccStrip_isolated_iff_flip hXsub hYsub _ Xall Yall).mpr hIsoAll
  have hFlatFlip : IsFlatTransaction SZflip (canonicalLiftTx Sflip.graph Z Qall_orig) Xall Yall.reverse :=
    (ccStrip_flat_iff_flip hXsub hYsub _ Xall Yall).mpr hFlatAll
  have hendsFlip : ∀ i : Fin Qall_orig.paths.length, Qall_orig.paths[i].first ∈ Xall ∧
      Qall_orig.paths[i].last ∈ Yall.reverse :=
    fun i => ⟨(hends i).1, List.mem_reverse.mpr (hends i).2⟩
  have hantiYrev := ccSingle_anti_Yrev hYall_nd (fun i => (hends i).2) hmonoY
  have hsub := sc_extract_substrip_oriented hSflip_val hPlFlip hIsoFlip hFlatFlip hendsFlip hmonoX hantiYrev
    hn2 idx hidx
  have hQeq : Q_orig = ⟨List.ofFn fun i : Fin x.nTarget => Qall_orig.paths[idx i]⟩ := by
    dsimp only [Q_orig]; congr 1
    simp only [hi, lo, Nat.add_sub_cancel_left]
    refine List.ext_getElem (by simp; wr_omega) fun i hi1 hi2 => ?_
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, Fin.getElem_fin, idx]
    rfl
  have hPlo : Plo = Qall_orig.paths[idx ⟨0, by wr_omega⟩] := by
    dsimp only [Plo]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [idx]
  have hPhi : Phi = Qall_orig.paths[idx ⟨x.nTarget - 1, by wr_omega⟩] := by
    dsimp only [Phi]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp only [idx, Fin.getElem_fin]; congr 1; wr_omega
  have hPlo_memY : Plo.last ∈ Yall := by rw [hPlo]; exact (hends _).2
  have hPhi_memY : Phi.last ∈ Yall := by rw [hPhi]; exact (hends _).2
  have hYord : Yall.idxOf Plo.last ≤ Yall.idxOf Phi.last := by
    rw [hPlo, hPhi]
    exact le_of_lt (hmonoY (hidx (Fin.mk_lt_mk.mpr (by wr_omega))))
  have hPhi_ltY : Yall.idxOf Phi.last < Yall.length := List.idxOf_lt_length_iff.mpr hPhi_memY
  have hYQrev_eq : YQrev = YQ.reverse := by
    dsimp only [YQrev, YQ]
    rw [ccStrip_idxOf_reverse hYall_nd hPhi_memY, ccStrip_idxOf_reverse hYall_nd hPlo_memY]
    exact ccStrip_subSlice_reverse hYord hPhi_ltY
  have hsublist : Q_orig.paths.Sublist Qall_orig.paths := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hQorig_len : Q_orig.paths.length = x.nTarget := by rw [hQeq]; simp
  have hQ_len : Q.paths.length = x.nTarget := by simp [Q, canonicalLiftTx, hQorig_len]
  have hQorig_enc : Q_orig.encode.length ≤ x.P.encode.length := by
    have hfl : ∀ {l₁ l₂ : List Path}, l₁.Sublist l₂ →
        (l₁.flatMap Path.encode).length ≤ (l₂.flatMap Path.encode).length := by
      intro l₁ l₂ h
      induction h with
      | slnil => simp
      | cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
      | cons_cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
    have h1 := hfl hsublist
    simp only [Transaction.encode, List.length_cons] at hQall_enc ⊢; wr_omega
  have hQ_orig : ∀ q ∈ Q.paths, ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    exact hQall_orig q0 (hsublist.subset hq0)
  have hXQ_sub : XQ.Sublist x.X := (subSlice_sublist Xall _ _).trans hXall_sub
  have hYQ_sub : YQ.Sublist x.Y := (subSlice_sublist Yall _ _).trans hYall_sub
  have hZ_pen : ∀ z ∈ Z, z ∉ x.S.sites ∧ z ∉ (x.C ⟨x.p + 17, by simp [lemma106L]⟩).verts ∧
      z ∉ (x.T.outerSubgraph x.arcChoice
        (x.T.fullTrace x.hR (x.hN.grounded ⟨x.p + 17, by simp [lemma106L]⟩)
          (x.hN.avoids_center ⟨x.p + 17, by simp [lemma106L]⟩))).verts :=
    fun z hz => sc_ci0_misses_penultimate_and_sites x.T hCyl x.arcChoice x.hN (hZ_CI0 z hz)
  have hZ_Sflip : ∀ z ∈ Z, z ∉ Sflip.sites := fun z hz hmem =>
    (hZ_pen z hz).1 ((letterFlipSites_mem hXsub hYsub z).mp hmem)
  have hZ_le_a : Z.card ≤ lemma106A x.p := by
    have h1 : Z.card ≤ 2 * lemma106B x.p := by dsimp only [lemma106B]; wr_omega
    exact le_trans h1 sc_lemma106_card_bound
  have hPlQ_flip : IsPlanarWithSegments SZflip Q XQ YQrev := by
    dsimp only [Q, XQ, YQrev]; rw [hQeq, hPlo, hPhi]; exact hsub.2.2.2.2.2.2.2.2.2.2.2.1
  have hIsoQ_flip : IsIsolatedTransaction SZflip Q XQ YQrev := by
    dsimp only [Q, XQ, YQrev]; rw [hQeq, hPlo, hPhi]; exact hsub.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFlatQ_flip : IsFlatTransaction SZflip Q XQ YQrev := by
    dsimp only [Q, XQ, YQrev]; rw [hQeq, hPlo, hPhi]; exact hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXYndQ : (XQ ++ YQrev).Nodup := by
    dsimp only [XQ, YQrev]; rw [hPlo, hPhi]; exact hsub.2.2.1
  have hxlo : Plo.first ∈ Xall := by rw [hPlo]; exact hsub.2.2.2.1
  have hxhi : Phi.first ∈ Xall := by rw [hPhi]; exact hsub.2.2.2.2.1
  have hxle : Xall.idxOf Plo.first ≤ Xall.idxOf Phi.first := by
    rw [hPlo, hPhi]; exact le_of_lt hsub.2.2.2.2.2.1
  have hyhi : Phi.last ∈ Yall.reverse := by rw [hPhi]; exact hsub.2.2.2.2.2.2.1
  have hylo : Plo.last ∈ Yall.reverse := by rw [hPlo]; exact hsub.2.2.2.2.2.2.2.1
  have hyle : Yall.reverse.idxOf Phi.last ≤ Yall.reverse.idxOf Plo.last := by
    rw [hPlo, hPhi]; exact le_of_lt hsub.2.2.2.2.2.2.2.2.1
  have hQ0 : Q_orig.paths.getD 0 ⟨[], []⟩ = Plo := by
    rw [hQeq, hPlo, List.getD_eq_getElem _ _ (by simp; wr_omega)]; simp
  have hQn : Q_orig.paths.getD (x.nTarget - 1) ⟨[], []⟩ = Phi := by
    rw [hQeq, hPhi, List.getD_eq_getElem _ _ (by simp; wr_omega)]; simp
  have hTrimQ : StripBanksTrimmed x.S.graph Z Q XQ YQ.reverse x.nTarget :=
    hYQrev_eq ▸ stripBanksTrimmed_subSlice x.S.graph Z hQ0 hQn hxlo hxhi hxle hyhi hylo hyle
  have hCcQ : IsCrosscapWithSegments SZ Q XQ YQ :=
    ccStrip_planar_flip_to_crosscap hXsub hYsub hOT.1.2.2.2.2.2.1
      (subSlice_isSegmentList hCcAll.2.2.1 _ _)
      (subSlice_isSegmentList hCcAll.2.2.2.1 _ _)
      hXQ_sub hYQ_sub (hYQrev_eq ▸ hPlQ_flip)
  have hIsoQ : IsIsolatedTransaction SZ Q XQ YQ :=
    (ccStrip_isolated_iff_flip hXsub hYsub Q XQ YQ).mp (hYQrev_eq ▸ hIsoQ_flip)
  have hFlatQ : IsFlatTransaction SZ Q XQ YQ.reverse :=
    (ccStrip_flat_iff_flip hXsub hYsub Q XQ YQ).mp (hYQrev_eq ▸ hFlatQ_flip)
  have hDisjGd : ∀ gd ∈ x.guards.paths, Disjoint {v | v ∈ gd.verts} (stripSubgraph SZ Q XQ YQ).verts := by
    intro gd hgd
    have hall0 := (hmarks_iff winB hwinB_lt).mp hwin_zero
    rw [Set.disjoint_left]
    intro v hvgd hvSt
    have hvlt : v < x.S.graph.n := (hgd_p gd hgd).1.2.2.2.1 v hvgd
    have hvStFlip : v ∈ (stripSubgraph SZflip Q XQ YQrev).verts := by
      rw [hYQrev_eq, ccStrip_stripSubgraph_flip_eq hXsub hYsub Q XQ YQ]; exact hvSt
    have h0 := hall0 v hvlt hvStFlip
    have hnz : (flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0)).getD v 0 ≠ 0 := by
      rw [flatMarkPathsVerts_getD_ne_zero_iff x.guards.paths (List.replicate x.S.graph.n 0)
        (by rw [List.length_replicate]; exact hvlt)]
      exact Or.inr ⟨gd, hgd, hvgd⟩
    exact hnz h0
  have hXall_lt : ∀ v ∈ Xall, v < x.S.graph.n := fun v hv =>
    hS.2.2 v (hXsub v (hXall_sub.subset hv))
  have hYallrev_lt : ∀ v ∈ Yall.reverse, v < x.S.graph.n := fun v hv =>
    hS.2.2 v (hYsub v (hYall_sub.subset (List.mem_reverse.mp hv)))
  have hXall_len : Xall.length ≤ x.S.sites.length := by
    have hsubS : Xall.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hXsub v (hXall_sub.subset (List.mem_toFinset.mp hv)))
    have hcard := Finset.card_le_card hsubS
    rw [List.toFinset_card_of_nodup hXall_nd, List.toFinset_card_of_nodup hS.2.1] at hcard; exact hcard
  have hYallrev_len : Yall.reverse.length ≤ x.S.sites.length := by
    rw [List.length_reverse]
    have hsubS : Yall.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hYsub v (hYall_sub.subset (List.mem_toFinset.mp hv)))
    have hcard := Finset.card_le_card hsubS
    rw [List.toFinset_card_of_nodup hYall_nd, List.toFinset_card_of_nodup hS.2.1] at hcard; exact hcard
  have hSflip_sLen : Sflip.sites.length = x.S.sites.length :=
    ccStrip_letterFlipSites_length hS.2.1 (isSegmentList_nodup hS.2.1 hXseg)
      (isSegmentList_nodup hS.2.1 hYseg) hXsub hYsub hOT.1.2.2.2.2.1
  refine ⟨hYQrev_eq,
    ⟨⟨hMZlen, sc_markSet_filter_eq hMZlen, hZ_le_a, hZ_pen, hQorig_len, hQorig_enc,
      hQ_len, hQ_orig, hXQ_sub, hYQ_sub, hTrimQ, hCcQ, hIsoQ, hFlatQ, hDisjGd,
      fun q hq => ⟨(hQall_props q (hsublist.subset hq)).2.1,
        (hQall_props q (hsublist.subset hq)).2.2.2⟩⟩⟩,
    ⟨⟨⟨hSflip_val, hZ_Sflip, hMZlen, sc_markSet_filter_eq hMZlen,
      hXall_nd, List.nodup_reverse.mpr hYall_nd, hXall_len, hYallrev_len, hXall_lt, hYallrev_lt,
      by dsimp only; wr_omega, hhi_le,
      fun q hq => let h := hQall_props q hq; ⟨h.1, fun v hv => (h.2.1 v hv).1, h.2.2.1⟩,
      hxlo, hxhi, hxle, hyhi, hylo, hyle,
      fun q hq v hv => ((hQall_props q (hsublist.subset hq)).2.1 v hv).2,
      fun q hq => (hQall_props q (hsublist.subset hq)).2.2.2,
      hPlQ_flip, hIsoQ_flip⟩, hSflip_sLen.symm, hXYndQ, hFlatQ_flip⟩⟩⟩

private lemma ccSingle_ftPre {x : CcStripCutsSingleInput} (hPre : CcStripCutsSinglePre x) (rem : ℕ) :
    CcFlatTransPre ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, rem⟩ := by
  obtain ⟨hS, hCyl, hp5, hn2, hOT, hord, hnoKp, _, _, _, _, hMCI_len, hMCI_iff⟩ := hPre.holds
  have hp3_pos : 125 ≤ x.p ^ 3 := sc_p3_pos hp5
  have hz_ord : 97 * x.p ^ 3 * ((8 * x.p ^ 3 + 1) * x.nTarget + 40) ≤ x.P.paths.length := by
    have h1 := sc_lemma106_order_bound (p := x.p) (n := x.nTarget) (f := 1) hn2 (by wr_omega)
    dsimp only [lemma106B] at h1
    have h2 : 97 * x.p ^ 3 * ((8 * x.p ^ 3 + 1) * x.nTarget + 40) ≤
        97 * x.p ^ 3 * ((1 * (8 * x.p ^ 3) + 1) * x.nTarget + 1 * (8 * x.p ^ 3) + 40) :=
      Nat.mul_le_mul_left _ (by rw [one_mul]; wr_omega)
    exact le_trans (le_trans h2 h1) hord
  refine ⟨⟨hS, hCyl, hOT, hp5, ?_, by simp [lemma106L], hz_ord, hnoKp, hMCI_len, hMCI_iff⟩⟩
  dsimp only
  have : 1 * x.nTarget ≤ (8 * x.p ^ 3 + 1) * x.nTarget := Nat.mul_le_mul_right _ (by wr_omega)
  wr_omega

private lemma ccSingle_scanPre {x : CcStripCutsSingleInput} (hPre : CcStripCutsSinglePre x)
    {M_Z : List ℕ} {Q_orig : Transaction} {XQ YQ : List ℕ}
    (hFT : CcFlatTransPost ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, 0⟩
      M_Z Q_orig XQ YQ) :
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let M_G := flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0)
    ScanGuardBlocksPre ⟨letterFlipSociety x.S x.X x.Y, Z, XQ, YQ.reverse, Q_orig, M_Z, M_G,
      x.nTarget, 8 * x.p ^ 3, x.S.sites.length⟩ := by
  obtain ⟨hS, hCyl, _, hn2, hOT, _, _, _, _, _, _, _, _⟩ := hPre.holds
  obtain ⟨hMZlen, _, hZ_CI0, hQall_len, _, hQall_props, _, _, _,
    hXall_sub, hYall_sub, hXall_nd, hYall_nd, _, hends, hmonoX, hmonoY,
    _, hPlFlip, hIso, hFlat⟩ := hFT.holds
  dsimp only at hMZlen hZ_CI0 hQall_len hQall_props hXall_sub hYall_sub hXall_nd hYall_nd
  dsimp only at hends hmonoX hmonoY hPlFlip hIso hFlat
  have hXseg : IsSegmentList x.S.sites x.X := hOT.1.2.2.1
  have hYseg : IsSegmentList x.S.sites x.Y := hOT.1.2.2.2.1
  have hXsub : ∀ v ∈ x.X, v ∈ x.S.sites := isSegmentList_subset hXseg
  have hYsub : ∀ v ∈ x.Y, v ∈ x.S.sites := isSegmentList_subset hYseg
  have hSflip_val : (letterFlipSociety x.S x.X x.Y).IsValid :=
    ccStrip_letterFlip_isValid hS hXseg hYseg hOT.1.2.2.2.2.1
  have hXall_le : XQ.length ≤ x.S.sites.length := by
    have hsubS : XQ.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hXsub v (hXall_sub.subset (List.mem_toFinset.mp hv)))
    have hcard := Finset.card_le_card hsubS
    rw [List.toFinset_card_of_nodup hXall_nd, List.toFinset_card_of_nodup hS.2.1] at hcard; exact hcard
  have hYallrev_le : YQ.reverse.length ≤ x.S.sites.length := by
    rw [List.length_reverse]
    have hsubS : YQ.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hYsub v (hYall_sub.subset (List.mem_toFinset.mp hv)))
    have hcard := Finset.card_le_card hsubS
    rw [List.toFinset_card_of_nodup hYall_nd, List.toFinset_card_of_nodup hS.2.1] at hcard; exact hcard
  have hXall_lt : ∀ v ∈ XQ, v < x.S.graph.n := fun v hv => hS.2.2 v (hXsub v (hXall_sub.subset hv))
  have hYallrev_lt : ∀ v ∈ YQ.reverse, v < x.S.graph.n := fun v hv =>
    hS.2.2 v (hYsub v (hYall_sub.subset (List.mem_reverse.mp hv)))
  have hZ_sites : ∀ z ∈ (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0,
      z ∉ (letterFlipSociety x.S x.X x.Y).sites := fun z hz hmem =>
    (sc_ci0_misses_penultimate_and_sites x.T hCyl x.arcChoice x.hN (hZ_CI0 z hz)).1
      ((letterFlipSites_mem hXsub hYsub z).mp hmem)
  have hMG_len : (flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0)).length = x.S.graph.n := by
    rw [flatMarkPathsVerts_length, List.length_replicate]
  exact ⟨⟨hSflip_val, hZ_sites, hMZlen, sc_markSet_filter_eq hMZlen, hMG_len,
    hXall_nd, List.nodup_reverse.mpr hYall_nd, hXall_le, hYallrev_le, hXall_lt, hYallrev_lt,
    hn2, by dsimp only; wr_omega, hQall_props,
    fun i => ⟨(hends i).1, List.mem_reverse.mpr (hends i).2⟩,
    hmonoX, ccSingle_anti_Yrev hYall_nd (fun i => (hends i).2) hmonoY,
    hPlFlip, (ccStrip_isolated_iff_flip hXsub hYsub _ XQ YQ).mpr hIso,
    (ccStrip_flat_iff_flip hXsub hYsub _ XQ YQ).mpr hFlat⟩⟩

private lemma ccSingle_exZero {x : CcStripCutsSingleInput} (hPre : CcStripCutsSinglePre x)
    {M_Z : List ℕ} {Q_orig : Transaction} {XQ YQ : List ℕ}
    (hFT : CcFlatTransPost ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, 0⟩
      M_Z Q_orig XQ YQ)
    {marks : List ℕ}
    (hScan : ScanGuardBlocksPost ⟨letterFlipSociety x.S x.X x.Y,
      (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0,
      XQ, YQ.reverse, Q_orig, M_Z,
      flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0),
      x.nTarget, 8 * x.p ^ 3, x.S.sites.length⟩ marks) :
    ∃ j < marks.length, marks.getD j 0 = 0 := by
  obtain ⟨hS, _, _, hn2, hOT, _, _, hgd_p, hgd_disj, hgd_miss, hgd_ends, _, _⟩ := hPre.holds
  obtain ⟨_, hZcard, _, hQall_len, _, _, hQall_orig, _, _,
    hXall_sub, hYall_sub, _, hYall_nd, _, hends, hmonoX, hmonoY,
    _, hPlFlip, hIso, hFlat⟩ := hFT.holds
  dsimp only at hZcard hQall_len hQall_orig hXall_sub hYall_sub hYall_nd hends hmonoX hmonoY
  dsimp only at hPlFlip hIso hFlat
  have hXseg : IsSegmentList x.S.sites x.X := hOT.1.2.2.1
  have hYseg : IsSegmentList x.S.sites x.Y := hOT.1.2.2.2.1
  have hXsub : ∀ v ∈ x.X, v ∈ x.S.sites := isSegmentList_subset hXseg
  have hYsub : ∀ v ∈ x.Y, v ∈ x.S.sites := isSegmentList_subset hYseg
  have hSflip_val : (letterFlipSociety x.S x.X x.Y).IsValid :=
    ccStrip_letterFlip_isValid hS hXseg hYseg hOT.1.2.2.2.2.1
  have hgd_p_flip : ∀ g ∈ x.guards.paths,
      g.IsPathIn (letterFlipSociety x.S x.X x.Y).graph
        {v | v < (letterFlipSociety x.S x.X x.Y).graph.n}
        {e | e < (letterFlipSociety x.S x.X x.Y).graph.m} ∧
      g.first ∈ (letterFlipSociety x.S x.X x.Y).sites ∧
      g.last ∈ (letterFlipSociety x.S x.X x.Y).sites ∧
      ∀ v ∈ g.inner, v ∉ (letterFlipSociety x.S x.X x.Y).sites := by
    intro g hg
    obtain ⟨hp, hf, hl, hin⟩ := hgd_p g hg
    exact ⟨hp, (letterFlipSites_mem hXsub hYsub _).mpr hf,
      (letterFlipSites_mem hXsub hYsub _).mpr hl,
      fun v hv hmem => hin v hv ((letterFlipSites_mem hXsub hYsub _).mp hmem)⟩
  have hgd_ends_flip : ∀ g ∈ x.guards.paths,
      g.first ∉ x.X ∧ g.first ∉ x.Y.reverse ∧ g.last ∉ x.X ∧ g.last ∉ x.Y.reverse := by
    intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := hgd_ends g hg
    exact ⟨h1, fun h => h2 (List.mem_reverse.mp h), h3, fun h => h4 (List.mem_reverse.mp h)⟩
  have hMarks_len : marks.length = 8 * x.p ^ 3 + 1 := hScan.holds.1
  obtain ⟨b, hb_miss⟩ := sc_single_blocks_exist_guard_free hSflip_val hn2 (le_of_lt hZcard)
    hXall_sub hYall_sub.reverse (by wr_omega) hQall_orig hPlFlip
    ((ccStrip_isolated_iff_flip hXsub hYsub _ XQ YQ).mpr hIso)
    ((ccStrip_flat_iff_flip hXsub hYsub _ XQ YQ).mpr hFlat)
    (fun i => ⟨(hends i).1, List.mem_reverse.mpr (hends i).2⟩)
    hmonoX (ccSingle_anti_Yrev hYall_nd (fun i => (hends i).2) hmonoY)
    x.guards.paths hgd_p_flip hgd_disj hgd_miss hgd_ends_flip
  refine ⟨b.1, by wr_omega, (hScan.holds.2 b.1 b.2).mpr fun v hv hvSt => ?_⟩
  by_contra hnz
  dsimp only at hv hvSt hnz
  have hnz' : (flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0)).getD v 0 ≠ 0 := hnz
  rw [flatMarkPathsVerts_getD_ne_zero_iff x.guards.paths (List.replicate x.S.graph.n 0)
    (by rw [List.length_replicate]; exact hv)] at hnz'
  rcases hnz' with hrep | ⟨gd, hgd, hvgd⟩
  · have : (List.replicate x.S.graph.n 0).getD v 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hv), List.getElem_replicate]
    exact hrep this
  · rw [Nat.add_sub_cancel_left] at hvSt
    exact hb_miss gd hgd v hvgd hvSt

/-- The **existing** `stripCutsSingle` Word-RAM procedure satisfies `ccStripCutsSingleSpec`
when called with `sp := letterFlipSites S.sites X Y` and `yp := Y.reverse`, deduced directly
from the unified verification `stripCutsSingle_meets_core`. -/
theorem ccStripCutsSingle_meets {w C_disk : ℕ} {prog : Program}
    {f findFlatP incBuildP markAllVertsP scanBlocksP guardScanP extractTxP emitDrawnP : ℕ}
    (hp : prog.procs[f]? = some (stripCutsSingle findFlatP incBuildP markAllVertsP scanBlocksP
      guardScanP extractTxP emitDrawnP))
    (hft : Meets w prog findFlatP ((ccStripFlatTransSpec w C_disk).withCost fun x _ =>
      flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1)))
    (hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hmv : Meets w prog markAllVertsP ((flatMarkAllPathsVertsSpec w).withCost fun x _ => 360 * x.1.encode.length + 80))
    (hscan : Meets w prog scanBlocksP ((stripScanGuardBlocksSpec w).withCost fun x _ =>
      stripScanBlocksCost x.zCnt x.S.graph.n x.S.graph.m x.sLen x.Qall_orig.encode.length))
    (hgsc : Meets w prog guardScanP ((stripGuardScanSpec w).withCost fun marks _ => 20 * marks.length + 40))
    (hext : Meets w prog extractTxP ((flatExtractTxSliceSpec w).withCost fun x _ => 200 * x.1.encode.length + 200))
    (hemit : Meets w prog emitDrawnP ((stripEmitDrawnSubstripSpec w C_disk).withCost fun x _ =>
      stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length)) :
    Meets w prog f (ccStripCutsSingleSpec w (ccStripSingleFactor C_disk)) := by
  refine ⟨_, hp, fun x args => ?_⟩
  let r0Verts := (x.C ⟨0, by simp [lemma106L]⟩).verts
  let FTPre : ℕ → Prop := fun rem' =>
    CcFlatTransPre ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, rem'⟩
  let FTPost : List ℕ → Transaction → List ℕ → List ℕ → Prop := fun M_Z Q_orig XQ YQ =>
    CcFlatTransPost ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, 0⟩ M_Z Q_orig XQ YQ
  have hft' : Meets w prog findFlatP ((stripSingleCoreFtSpec w C_disk x.S
      (letterFlipSites x.S.sites x.X x.Y) x.X x.Y.reverse x.P r0Verts x.M_CI0 x.p x.nTarget
      FTPre FTPost List.reverse).withCost fun _ _ =>
        flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + r0Verts.length + 1)) :=
    sc_meets_reindex
      (fun rem' => (⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
        x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, rem'⟩ : CcFlatTransInput))
      (fun _ _ => by
        dsimp only [Spec.withCost, stripSingleCoreFtSpec, ccStripFlatTransSpec, flatTransCoreSpec,
          letterFlipSociety, r0Verts, FTPre]
        exact le_rfl)
      (fun _ _ _ => by
        dsimp only [Spec.withCost, stripSingleCoreFtSpec, ccStripFlatTransSpec, flatTransCoreSpec,
          letterFlipSociety, r0Verts, FTPost]
        refine iSup_le fun g => iSup_le fun sp => iSup_le fun xp => iSup_le fun yp =>
          iSup_le fun tx => iSup_le fun r0Ptr => iSup_le fun mci => iSup_le fun mzOut =>
          iSup_le fun qOut => iSup_le fun outBuf => iSup_le fun ws => iSup_le fun hp =>
          iSup_le fun M_Z => iSup_le fun Q_orig => iSup_le fun XQ => iSup_le fun YQ =>
            Assn.le_iSup_of g (Assn.le_iSup_of sp (Assn.le_iSup_of xp (Assn.le_iSup_of yp
              (Assn.le_iSup_of tx (Assn.le_iSup_of r0Ptr (Assn.le_iSup_of mci (Assn.le_iSup_of mzOut
                (Assn.le_iSup_of qOut (Assn.le_iSup_of outBuf (Assn.le_iSup_of ws (Assn.le_iSup_of hp
                  (Assn.le_iSup_of M_Z (Assn.le_iSup_of Q_orig (Assn.le_iSup_of XQ (Assn.le_iSup_of YQ ?_)))))))))))))))
        repeat refine Assn.mul_le_mul_of_le ?_ le_rfl
        exact sc_pure_mono fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2.holds⟩, h3⟩)
      hft
  have hhyp : StripSingleCoreHyp x.S (letterFlipSites x.S.sites x.X x.Y) x.P x.guards x.p x.nTarget
      (CcStripCutsSinglePre x) FTPre FTPost (CcStripCutsSinglePost x) List.reverse :=
    ⟨fun hPre => by
        obtain ⟨hS, _, hp5, hn2, _, hord, _, hgd, _, _, _, _, _⟩ := hPre.holds
        exact ⟨hS.1, hp5, hn2, hord, fun g hg v hv => (hgd g hg).1.2.2.2.1 v hv⟩,
      fun rem' hPre => ccSingle_ftPre hPre rem',
      fun _ _ _ _ hFT => ⟨hFT.holds.2.2.2.1, hFT.holds.2.2.2.2.1⟩,
      fun _ _ _ _ hPre hFT => ccSingle_scanPre hPre hFT,
      fun _ _ _ _ _ hPre hFT hScan => ccSingle_exZero hPre hFT hScan,
      fun _ _ _ _ _ _ hPre hFT hScan hlt hzero =>
        let ⟨hYQrev_win, hPost, hEmit⟩ := ccSingle_build_post hPre hFT hScan (hScan.holds.1.symm ▸ hlt) hzero
        ⟨_, hPost, hEmit, fun outBuf newHp => by
          rw [hYQrev_win]
          exact ccStrip_flatBlockHitOut_flip_eq hPre.holds.1 hPre.holds.2.2.2.2.1.1.2.2.1
            hPre.holds.2.2.2.2.1.1.2.2.2.1 hPre.holds.2.2.2.2.1.1.2.2.2.2.1 _ _ _⟩⟩
  have hcore := stripCutsSingle_meets_core (rem := x.rem) hp hft' hinc hmv hscan hgsc hext hemit
    (sc_boxSingleBounds_of C_disk (CFac := ccStripSingleFactor C_disk) fun p => by
      dsimp only [ccStripSingleFactor]
      exact Nat.mul_le_mul_right (p ^ 3 + 1) (by wr_omega))
    hhyp
  exact sc_tri_of_unit_meets x args hp
    (by
      dsimp only [ccStripCutsSingleSpec, stripSingleCoreSpec, StripSingleCoreFit, r0Verts]
      simp only [List.length_reverse]
      refine iSup_le fun g => iSup_le fun sp => iSup_le fun xp => iSup_le fun yp =>
        iSup_le fun tx => iSup_le fun r0Ptr => iSup_le fun mci => iSup_le fun gd =>
        iSup_le fun mzOut => iSup_le fun qOut => iSup_le fun outBuf => iSup_le fun curHp =>
          Assn.le_iSup_of g (Assn.le_iSup_of sp (Assn.le_iSup_of xp (Assn.le_iSup_of yp
            (Assn.le_iSup_of tx (Assn.le_iSup_of r0Ptr (Assn.le_iSup_of mci (Assn.le_iSup_of gd
              (Assn.le_iSup_of mzOut (Assn.le_iSup_of qOut (Assn.le_iSup_of outBuf (Assn.le_iSup_of curHp ?_)))))))))))
      repeat refine Assn.mul_le_mul_of_le ?_ le_rfl
      exact sc_pure_mono fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.holds⟩)
    (fun _ => by
      dsimp only [ccStripCutsSingleSpec, stripSingleCoreSpec, r0Verts]
      simp only [List.length_reverse]; exact le_rfl)
    hcore

end

end MinorDecomp.Wall
