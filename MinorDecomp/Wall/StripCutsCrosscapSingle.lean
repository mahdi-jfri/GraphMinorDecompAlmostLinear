module

public import MinorDecomp.Wall.StripCutsAlgoSingle
public import MinorDecomp.Wall.StripCutsCrosscapFlatTrans
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

private lemma ccSingle_space_le (C_disk p n m sLen pw txLen r0Len gdLen : ℕ)
    (hpw : pw ≤ txLen) :
    let inSz := n + m + sLen + txLen + r0Len + gdLen + 1
    stripSingleWorkSpace n m sLen pw txLen r0Len p +
      flatTransHeapSlot C_disk n m sLen p +
      C_disk * (n + m + sLen + 1) ≤
      ccStripSingleFactor C_disk p * inSz := by
  intro inSz
  wr_set K := (p ^ 3 + 1) * inSz
  have hws : stripSingleWorkSpace n m sLen pw txLen r0Len p =
      89 * n + 52 * m + 8 * sLen + 8 * pw + 2 * txLen + 2 * r0Len + 202 * p ^ 3 + 82 := by
    simp only [stripSingleWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
      stripScanOutSpace, stripExtractSpace, flatDrawStripSocSpace]; wr_omega
  have hws_le : stripSingleWorkSpace n m sLen pw txLen r0Len p ≤ 202 * K := by
    rw [hws]
    have h1 : 89 * n + 52 * m + 8 * sLen + 8 * pw + 2 * txLen + 2 * r0Len + 82 ≤ 202 * inSz := by
      dsimp only [inSz]; wr_omega
    have h2 : 202 * p ^ 3 ≤ 202 * (p ^ 3 * inSz) := by
      rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by dsimp only [inSz]; wr_omega)
    have hK : 202 * K = 202 * (p ^ 3 * inSz) + 202 * inSz := by
      dsimp only [K]; rw [Nat.add_mul, one_mul, Nat.mul_add]
    wr_omega
  have hhp : flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) ≤ C_disk * K := by
    let T := n + m + sLen + 1
    have h1 : T ≤ inSz := by dsimp only [T, inSz]; wr_omega
    have h2 : p ^ 3 * (C_disk * T) + C_disk * T = C_disk * ((p ^ 3 + 1) * T) := by ring
    change p ^ 3 * (C_disk * T) + C_disk * T ≤ C_disk * K
    rw [h2]; exact Nat.mul_le_mul_left C_disk (Nat.mul_le_mul_left (p ^ 3 + 1) h1)
  have hsum : stripSingleWorkSpace n m sLen pw txLen r0Len p +
      flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) ≤ (C_disk + 202) * K := by
    rw [Nat.add_mul]; wr_omega
  have hfac : (C_disk + 202) * K ≤ ccStripSingleFactor C_disk p * inSz := by
    dsimp only [ccStripSingleFactor, K]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right ((p ^ 3 + 1) * inSz)
      (Nat.add_le_add (Nat.le_mul_of_pos_left C_disk (by decide)) (by norm_num))
  exact le_trans hsum hfac

private lemma ccSingle_time_le (C_disk p n m sLen txLen r0Len gdLen : ℕ) :
    let inSz := n + m + sLen + txLen + r0Len + gdLen + 1
    flatTransFactor C_disk p * (n + m + sLen + txLen + r0Len + 1) +
      incBuildCost n m + (n + 4 * m) +
      (360 * gdLen + 80) +
      stripScanBlocksCost (8 * p ^ 3) n m sLen txLen +
      (20 * (8 * p ^ 3 + 1) + 40) +
      (200 * txLen + 200) +
      stripEmitDrawnCost C_disk n m sLen txLen + 2000 ≤
      ccStripSingleFactor C_disk p * inSz := by
  intro inSz
  wr_set K := (p ^ 3 + 1) * inSz
  have hB : 1 ≤ inSz := by dsimp only [inSz]; wr_omega
  have hKpos : 1 ≤ K := Nat.mul_pos (by wr_omega) hB
  have hinSz_le_K : inSz ≤ K := by
    have : 1 * inSz ≤ (p ^ 3 + 1) * inSz := Nat.mul_le_mul_right _ (by wr_omega)
    simpa [K] using this
  have h1 : flatTransFactor C_disk p * (n + m + sLen + txLen + r0Len + 1) ≤ (2 * C_disk + 300000) * K := by
    dsimp only [flatTransFactor, K]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp only [inSz]; wr_omega))
  have hscan : stripScanBlocksCost (8 * p ^ 3) n m sLen txLen ≤ 30000 * K := by
    have ha : stripExtractCost n m sLen txLen + 60 * n + 140 ≤ 2700 * inSz := by
      simp only [stripExtractCost]; dsimp only [inSz]; wr_omega
    have hb : 8 * p ^ 3 + 1 ≤ 8 * (p ^ 3 + 1) := by wr_omega
    have hc : (8 * p ^ 3 + 1) * (stripExtractCost n m sLen txLen + 60 * n + 140) ≤ 21600 * K := by
      calc (8 * p ^ 3 + 1) * (stripExtractCost n m sLen txLen + 60 * n + 140)
          ≤ 8 * (p ^ 3 + 1) * (2700 * inSz) := Nat.mul_le_mul hb ha
        _ = 21600 * K := by dsimp only [K]; ring
    have hd : 120 ≤ 8400 * K := le_trans (by wr_omega) (Nat.le_mul_of_pos_right 8400 hKpos)
    have hsp : 30000 * K = 21600 * K + 8400 * K := by ring
    dsimp only [stripScanBlocksCost]; wr_linarith
  have hemit : stripEmitDrawnCost C_disk n m sLen txLen ≤ (2 * C_disk + 5000) * K := by
    have hsum : n + m + sLen + sLen + 1 ≤ 2 * inSz := by dsimp only [inSz]; wr_omega
    have hc : C_disk * (n + m + sLen + sLen + 1) ≤ (2 * C_disk) * inSz := by
      calc C_disk * (n + m + sLen + sLen + 1) ≤ C_disk * (2 * inSz) := Nat.mul_le_mul_left _ hsum
        _ = (2 * C_disk) * inSz := by ac_rfl
    have hlin : stripExtractCost n m sLen txLen + (120 * n + 200 * m + 80 * (sLen + sLen) + 800) + 200 ≤
        5000 * inSz := by simp only [stripExtractCost]; dsimp only [inSz]; wr_omega
    have h1' : stripEmitDrawnCost C_disk n m sLen txLen ≤ (2 * C_disk + 5000) * inSz := by
      rw [Nat.add_mul]; dsimp only [stripEmitDrawnCost, flatDrawStripSocCost]; wr_linarith
    exact le_trans h1' (Nat.mul_le_mul_left _ hinSz_le_K)
  have hmisc : incBuildCost n m + (n + 4 * m) + (360 * gdLen + 80) + (20 * (8 * p ^ 3 + 1) + 40) +
      (200 * txLen + 200) + 2000 ≤ 5000 * K := by
    have h1' : incBuildCost n m + (n + 4 * m) + (360 * gdLen + 80) + (200 * txLen + 200) + 2000 ≤ 4000 * inSz := by
      simp only [incBuildCost]; dsimp only [inSz]; wr_omega
    have h2' : 20 * (8 * p ^ 3 + 1) + 40 ≤ 200 * (p ^ 3 + 1) := by wr_omega
    have h3' : 200 * (p ^ 3 + 1) ≤ 200 * K := by
      dsimp only [K]; rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ hB
    have h4' : 4000 * inSz ≤ 4000 * K := Nat.mul_le_mul_left _ hinSz_le_K
    have hsp : 5000 * K = 4000 * K + 200 * K + 800 * K := by ring
    wr_linarith
  have hsum : (2 * C_disk + 300000) * K + 30000 * K + (2 * C_disk + 5000) * K + 5000 * K =
      (4 * C_disk + 340000) * K := by ring
  have hfac : (4 * C_disk + 340000) * K ≤ ccStripSingleFactor C_disk p * inSz := by
    dsimp only [ccStripSingleFactor, K]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right ((p ^ 3 + 1) * inSz)
      (Nat.add_le_add (Nat.mul_le_mul_right C_disk (by decide)) (by norm_num))
  wr_linarith

private lemma ccSingle_ws_split (curHp n m sLen pw txLen r0Len p : ℕ) :
    let a1 := curHp + txLen
    let a2 := a1 + flatBlockOutSpace n m sLen
    let a3 := a2 + flatTransWorkSpace n m sLen pw txLen r0Len p
    let a4 := a3 + (n + 1 + 4 * m)
    let a5 := a4 + n
    let a6 := a5 + (8 * p ^ 3 + 1)
    let a7 := a6 + stripScanOutSpace n m sLen
    let a8 := a7 + stripExtractSpace n m
    let a9 := a8 + flatDrawStripSocSpace n m sLen sLen
    Assn.free curHp (stripSingleWorkSpace n m sLen pw txLen r0Len p) =
      Assn.free curHp txLen *
      Assn.free a1 (flatBlockOutSpace n m sLen) *
      Assn.free a2 (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free a3 (n + 1 + 4 * m) *
      Assn.free a4 n *
      Assn.free a5 (8 * p ^ 3 + 1) *
      Assn.free a6 (stripScanOutSpace n m sLen) *
      Assn.free a7 (stripExtractSpace n m) *
      Assn.free a8 (flatDrawStripSocSpace n m sLen sLen) *
      Assn.free a9 4 := by
  dsimp only
  simp only [stripSingleWorkSpace]
  rw [sc_free_split, sc_free_split, sc_free_split, sc_free_split, sc_free_split,
      sc_free_split, sc_free_split, sc_free_split, sc_free_split]
  simp only [← Nat.add_assoc]

private structure CcBoxSingleProcs (w C_disk : ℕ) (prog : Program)
    (findFlatP incBuildP markAllVertsP scanBlocksP guardScanP extractTxP emitDrawnP : ℕ) : Prop where
  hft : Meets w prog findFlatP ((ccStripFlatTransSpec w C_disk).withCost fun x _ =>
    flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1))
  hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m)
  hmv : Meets w prog markAllVertsP ((flatMarkAllPathsVertsSpec w).withCost fun x _ => 360 * x.1.encode.length + 80)
  hscan : Meets w prog scanBlocksP ((stripScanGuardBlocksSpec w).withCost fun x _ =>
    stripScanBlocksCost x.zCnt x.S.graph.n x.S.graph.m x.sLen x.Qall_orig.encode.length)
  hgsc : Meets w prog guardScanP ((stripGuardScanSpec w).withCost fun marks _ => 20 * marks.length + 40)
  hext : Meets w prog extractTxP ((flatExtractTxSliceSpec w).withCost fun x _ => 200 * x.1.encode.length + 200)
  hemit : Meets w prog emitDrawnP ((stripEmitDrawnSubstripSpec w C_disk).withCost fun x _ =>
    stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length)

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

private lemma ccSingle_setup {w C_disk : ℕ} {CFac : ℕ → ℕ} {x : CcStripCutsSingleInput}
    {g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp : ℕ}
    (hSpace : ∀ p n m sLen pw txLen r0Len gdLen, pw ≤ txLen →
      stripSingleWorkSpace n m sLen pw txLen r0Len p +
        flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) ≤
        CFac p * (n + m + sLen + txLen + r0Len + gdLen + 1))
    (hPre : CcStripCutsSinglePre x)
    (hFit : CcStripCutsSingleFit w CFac x g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp) :
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let pw := x.P.paths.length
    let txLen := x.P.encode.length
    let r0Len := (x.C ⟨0, by simp [lemma106L]⟩).verts.length
    let inSz := stripSingleInputSize x.S x.P r0Len x.guards
    x.p * x.p < 2 ^ w ∧ x.p ^ 3 < 2 ^ w ∧
    (8 * x.p ^ 3 + 1) * x.nTarget + 1 < 2 ^ w ∧
    2000 < 2 ^ w ∧
    stripSingleWorkSpace n m sLen pw txLen r0Len x.p +
      flatTransHeapSlot C_disk n m sLen x.p + C_disk * (n + m + sLen + 1) ≤
      CFac x.p * inSz ∧
    curHp + (89 * n + 52 * m + 8 * sLen + 8 * pw + 2 * txLen + 2 * r0Len +
      202 * x.p ^ 3 + 82) < 2 ^ w := by
  obtain ⟨_, _, hp5, hn2, _, hord, _, _, _, _, _, _, _⟩ := hPre.holds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hhpfit, hpwfit, _⟩ := hFit.holds
  have hpw_le_tx : x.P.paths.length ≤ x.P.encode.length := sc_tx_paths_le_encode x.P
  have hp3_eq : x.p ^ 3 = x.p * x.p * x.p := by simp [pow_succ]
  have hp3_pos : 125 ≤ x.p ^ 3 := sc_p3_pos hp5
  have hz_ord : 97 * x.p ^ 3 * ((8 * x.p ^ 3 + 1) * x.nTarget + 40) ≤ x.P.paths.length := by
    have h1 := sc_lemma106_order_bound (p := x.p) (n := x.nTarget) (f := 1) hn2 (by wr_omega)
    dsimp only [lemma106B] at h1
    have h2 : 97 * x.p ^ 3 * ((8 * x.p ^ 3 + 1) * x.nTarget + 40) ≤
        97 * x.p ^ 3 * ((1 * (8 * x.p ^ 3) + 1) * x.nTarget + 1 * (8 * x.p ^ 3) + 40) :=
      Nat.mul_le_mul_left _ (by rw [one_mul]; wr_omega)
    exact le_trans (le_trans h2 h1) hord
  have hw'_le_pw : (8 * x.p ^ 3 + 1) * x.nTarget ≤ x.P.paths.length := by
    have h1 : 1 * ((8 * x.p ^ 3 + 1) * x.nTarget) ≤
        97 * x.p ^ 3 * ((8 * x.p ^ 3 + 1) * x.nTarget + 40) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hp3_lt_w : x.p ^ 3 < 2 ^ w := by
    have : x.p ^ 3 * 1 ≤ (8 * x.p ^ 3 + 1) * x.nTarget := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hp2_lt_w : x.p * x.p < 2 ^ w := by
    have : x.p * x.p ≤ x.p * x.p * x.p := Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have hsp_le := hSpace x.p x.S.graph.n x.S.graph.m x.S.sites.length
    x.P.paths.length x.P.encode.length (x.C ⟨0, by simp [lemma106L]⟩).verts.length
    x.guards.encode.length hpw_le_tx
  have hws_eq : stripSingleWorkSpace x.S.graph.n x.S.graph.m x.S.sites.length x.P.paths.length
      x.P.encode.length (x.C ⟨0, by simp [lemma106L]⟩).verts.length x.p =
      89 * x.S.graph.n + 52 * x.S.graph.m + 8 * x.S.sites.length + 8 * x.P.paths.length +
      2 * x.P.encode.length + 2 * (x.C ⟨0, by simp [lemma106L]⟩).verts.length +
      202 * x.p ^ 3 + 82 := by
    simp only [stripSingleWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
      stripScanOutSpace, stripExtractSpace, flatDrawStripSocSpace]; wr_omega
  have hws_lt : curHp + (89 * x.S.graph.n + 52 * x.S.graph.m + 8 * x.S.sites.length +
      8 * x.P.paths.length + 2 * x.P.encode.length +
      2 * (x.C ⟨0, by simp [lemma106L]⟩).verts.length + 202 * x.p ^ 3 + 82) < 2 ^ w := by
    dsimp only [stripSingleInputSize] at hhpfit hsp_le; wr_omega
  exact ⟨hp2_lt_w, hp3_lt_w, by wr_omega, by wr_omega, hsp_le, hws_lt⟩

private lemma ccSingle_ptr_bounds {w curHp outAll ftWs incBuf mG blkHit scrOut extWs drawWs hdr
    n m sLen pw txLen r0Len p : ℕ}
    (h1 : outAll = curHp + txLen)
    (h2 : ftWs = outAll + 8 + 2 * sLen + 2 * n + 2 * m)
    (h3 : incBuf = ftWs + 75 * n + 38 * m + 2 * sLen + 8 * pw + txLen + 2 * r0Len + 194 * p ^ 3 + 51)
    (h4 : mG = incBuf + n + 1 + 4 * m)
    (h5 : blkHit = mG + n)
    (h6 : scrOut = blkHit + 8 * p ^ 3 + 1)
    (h7 : extWs = scrOut + 2 * sLen + 2 + n + m)
    (h8 : drawWs = extWs + 8 * n + 3 * m + 10)
    (h9 : hdr = drawWs + n + 4 * m + 2 * sLen + 5)
    (hws : curHp + (89 * n + 52 * m + 8 * sLen + 8 * pw + 2 * txLen + 2 * r0Len + 202 * p ^ 3 + 82) < 2 ^ w) :
    curHp + txLen < 2 ^ w ∧
    outAll + flatBlockOutSpace n m sLen < 2 ^ w ∧
    ftWs + flatTransWorkSpace n m sLen pw txLen r0Len p < 2 ^ w ∧
    incBuf + (n + 1 + (m + m) + (m + m) + 0) < 2 ^ w ∧
    incBuf + n + 1 < 2 ^ w ∧
    incBuf + n + 1 + (m + m) < 2 ^ w ∧
    outAll + 8 + sLen < 2 ^ w ∧
    outAll + 8 + sLen + sLen < 2 ^ w ∧
    mG + n < 2 ^ w ∧
    blkHit + (8 * p ^ 3 + 1) < 2 ^ w ∧
    scrOut + stripScanOutSpace n m sLen < 2 ^ w ∧
    extWs + stripExtractSpace n m < 2 ^ w ∧
    drawWs + flatDrawStripSocSpace n m sLen sLen < 2 ^ w ∧
    hdr + 4 < 2 ^ w := by
  simp only [flatBlockOutSpace, sc_flatTransWorkSpace_eq, stripScanOutSpace, stripExtractSpace,
    flatDrawStripSocSpace]; wr_omega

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

private instance ccSingle_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

private instance ccSingle_affine_adj {o e n : ℕ} {adj : ℕ → List ℕ} : Affine (Assn.adj o e n adj) :=
  ⟨by unfold Assn.adj; exact (Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)⟩

set_option maxHeartbeats 1200000 in
/-- The **existing** `stripCutsSingle` Word-RAM procedure satisfies `ccStripCutsSingleSpec`
when called with `sp := letterFlipSites S.sites X Y` and `yp := Y.reverse`. -/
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
  have hbox : CcBoxSingleProcs w C_disk prog findFlatP incBuildP markAllVertsP scanBlocksP
      guardScanP extractTxP emitDrawnP := ⟨hft, hinc, hmv, hscan, hgsc, hext, hemit⟩
  clear hft hinc hmv hscan hgsc hext hemit
  sep_enter ⟨S, R, T, hR, arcChoice, p, nTarget, C, hN, P, X, Y, D, guards, M_CI0, rem⟩ with hPre hFit
  obtain ⟨hp2_lt_w, hp3_lt_w, hw'_lt_w, hw3, hsp_le', hhp_ws_exp⟩ :=
    ccSingle_setup (ccSingle_space_le C_disk) hPre hFit
  dsimp only at hp2_lt_w hp3_lt_w hw'_lt_w hw3 hsp_le' hhp_ws_exp
  have hGenc_len : S.graph.encode.length = 2 + (S.graph.m + S.graph.m) := sc_graph_encode_len S.graph
  have hG0 : S.graph.encode[0]'(by wr_omega) = S.graph.n := rfl
  have hG1 : S.graph.encode[1]'(by wr_omega) = S.graph.m := rfl
  have htx_pos : 0 < P.encode.length := by simp [Transaction.encode]
  have htx0 : P.encode[0]'htx_pos = P.paths.length := rfl
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_mul_lt : p * p * p < 2 ^ w := by rw [← hp3_eq]; exact hp3_lt_w
  sep_step; rw [hG0] at hn; subst hn
  sep_step; rw [hG1] at hm; subst hm
  sep_step; rw [htx0] at hpw; subst hpw
  sep_step
  have hp3_1_eq : p3 = p ^ 3 := by rw [hp3_eq, hp3]
  subst hp3_1_eq
  sep_step; subst hzCnt
  sep_step; subst hwPrime
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let pw := P.paths.length
  let txLen := P.encode.length
  let r0Len := (C ⟨0, by simp [lemma106L]⟩).verts.length
  let gdLen := guards.encode.length
  obtain ⟨extraHp, hextraHp⟩ := Nat.exists_eq_add_of_le hsp_le'
  have hfree_total : ccStripSingleFactor C_disk p * stripSingleInputSize S P r0Len guards + rem =
      stripSingleWorkSpace n m sLen pw txLen r0Len p +
      (flatTransHeapSlot C_disk n m sLen p + (C_disk * (n + m + sLen + 1) + (extraHp + rem))) := by
    dsimp only [n, m, sLen, pw, txLen, r0Len]; wr_linarith only [hextraHp]
  sep_apply (congrArg (Assn.free curHp) hfree_total)
  sep_apply sc_free_split curHp (stripSingleWorkSpace n m sLen pw txLen r0Len p) _
  sep_apply ccSingle_ws_split curHp n m sLen pw txLen r0Len p
  have e_outAll : curHp + txLen = outAll := by dsimp only [txLen]; wr_linarith only [houtAll]
  have e_ftWs : outAll + flatBlockOutSpace n m sLen = ftWs := by
    simp only [flatBlockOutSpace, n, m, sLen]; wr_linarith only [hftWs]
  have e_incBuf : ftWs + flatTransWorkSpace n m sLen pw txLen r0Len p = incBuf := by
    simp only [sc_flatTransWorkSpace_eq, n, m, sLen, pw, txLen, r0Len]; wr_linarith only [hincBuf]
  have e_mG : incBuf + (n + 1 + 4 * m) = mG := by dsimp only [n, m]; wr_linarith only [hmG]
  have e_blkHit : mG + n = blkHit := by dsimp only [n]; wr_linarith only [hblkHit]
  have e_scrOut : blkHit + (8 * p ^ 3 + 1) = scrOut := by wr_linarith only [hscrOut]
  have e_extWs : scrOut + stripScanOutSpace n m sLen = extWs := by
    simp only [stripScanOutSpace, n, m, sLen]; wr_linarith only [hextWs]
  have e_drawWs : extWs + stripExtractSpace n m = drawWs := by
    simp only [stripExtractSpace, n, m]; wr_linarith only [hdrawWs]
  have e_hdr : drawWs + flatDrawStripSocSpace n m sLen sLen = hdr := by
    simp only [flatDrawStripSocSpace, n, m, sLen]; wr_linarith only [hhdr]
  have e_hp0 : curHp + stripSingleWorkSpace n m sLen pw txLen r0Len p = hdr + 4 := by
    simp only [stripSingleWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
      stripScanOutSpace, stripExtractSpace, flatDrawStripSocSpace, n, m, sLen, pw, txLen, r0Len]
    wr_linarith only [houtAll, hftWs, hincBuf, hmG, hblkHit, hscrOut, hextWs, hdrawWs, hhdr]
  rw [e_outAll, e_ftWs, e_incBuf, e_mG, e_blkHit, e_scrOut, e_extWs, e_drawWs, e_hdr, e_hp0]
  clear e_outAll e_ftWs e_incBuf e_mG e_blkHit e_scrOut e_extWs e_drawWs e_hdr
  sep_apply (sc_free_le_block outAll (flatBlockOutSpace n m sLen))
  sep_apply (sc_free_le_block blkHit (8 * p ^ 3 + 1))
  sep_apply (sc_free_le_block scrOut (stripScanOutSpace n m sLen))
  sep_apply (sc_free_le_block extWs (stripExtractSpace n m))
  sep_apply (sc_free_le_block hdr 4)
  obtain ⟨hgfit, hspfit, hxpfit, hypfit, htxfit, hr0fit, hmcifit, hgdfit, hmzfit, hqoutfit,
    houtfit, hhpfit, hpwfit, _⟩ := hFit.holds
  dsimp only at hgfit hspfit hxpfit hypfit htxfit hr0fit hmcifit hgdfit hmzfit hqoutfit
  dsimp only at houtfit hhpfit hpwfit
  clear hFit
  -- 1. `findFlatP`
  obtain ⟨hqall_fit, houtAll_fit, hftWs_fit, hinc_fit, hdeg_fit, hadj_fit, hxall_max_fit,
    hyall_max_fit, hmG_fit, hblk_max_fit, hscr_fit, hextWs_fit, hdrawWs_fit, hhdr_fit⟩ :=
    ccSingle_ptr_bounds houtAll hftWs hincBuf hmG hblkHit hscrOut hextWs hdrawWs hhdr hhp_ws_exp
  have hhp0_fit : (hdr + 4) + flatTransHeapSlot C_disk S.graph.n S.graph.m S.sites.length p +
      (C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem)) < 2 ^ w := by
    dsimp only [n, m, sLen, pw, txLen, r0Len] at e_hp0 hfree_total
    wr_linarith only [hhpfit, e_hp0, hfree_total]
  have hw1 : 1 < 2 ^ w := Nat.lt_trans (by decide) hw3
  let ftIn : CcFlatTransInput :=
    ⟨⟨⟨S, R, T, hR, arcChoice, lemma106L p, by simp [lemma106L], C, hN, P, X, Y, D⟩,
      p, (8 * p ^ 3 + 1) * nTarget, M_CI0⟩,
      C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem)⟩
  have hFTPre : CcFlatTransPre ftIn := ccSingle_ftPre hPre _
  have hft := hbox.hft
  sep_step from ftIn with hFTPost hhp1_le
  clear hft hFTPre houtAll_fit hftWs_fit hhp0_fit
  wr_set Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
  have hQall_len : Q_orig.paths.length = (8 * p ^ 3 + 1) * nTarget := hFTPost.holds.2.2.2.1
  have hQall_enc : Q_orig.encode.length ≤ P.encode.length := hFTPost.holds.2.2.2.2.1
  -- 2. `incBuildP(g, incBuf)`
  have hGvalid : S.graph.IsValid := hPre.holds.1.1
  have hinc_free : Assn.free incBuf (n + 1 + 4 * m) =
      Assn.free incBuf (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m) + 0) :=
    congrArg (Assn.free incBuf) (by dsimp only [n, m]; wr_omega)
  sep_apply hinc_free
  have hinc := hbox.hinc
  unfold incBuildSpec incAssn Assn.tank at hinc
  sep_step from (S.graph, 0)
  clear hinc hinc_fit hGvalid
  have hinc0 : Assn.free (incBuf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m))) 0 = 1 := by
    simp [Assn.free]
  sep_apply hinc0
  -- 3. `markAllVertsP(gd, mG, hdr)`
  have hmG_init : Assn.free mG n = Assn.list mG (List.replicate S.graph.n 0) := rfl
  sep_apply hmG_init
  have hgd_lt : ∀ q ∈ guards.paths, ∀ v ∈ q.verts, v < (List.replicate S.graph.n 0).length := fun q hq v hv => by
    rw [List.length_replicate]; exact (hPre.holds.2.2.2.2.2.2.2.1 q hq).1.2.2.2.1 v hv
  have hmv := hbox.hmv
  sep_step from (guards, List.replicate S.graph.n 0)
  clear hmv hgd_lt
  wr_set M_G := flatMarkPathsVerts guards.paths (List.replicate S.graph.n 0)
  -- 4. Extract `(XQ, YQ.reverse)` boundary arrays from `outAll`
  sep_apply (flatBlockHitOut_to_banks_gc outAll hp1 S Z (canonicalLiftTx S.graph Z Q_orig) XQ YQ.reverse)
  sep_step
  sep_step
  sep_step
  sep_step
  -- 5. `scanBlocksP` on `Sflip := letterFlipSociety S X Y`
  let Sflip := letterFlipSociety S X Y
  have hFTPost0 : CcFlatTransPost ⟨⟨⟨S, R, T, hR, arcChoice, lemma106L p, by simp [lemma106L],
      C, hN, P, X, Y, D⟩, p, (8 * p ^ 3 + 1) * nTarget, M_CI0⟩, 0⟩ M_Z Q_orig XQ YQ := ⟨hFTPost.holds⟩
  let scanIn : ScanGuardBlocksInput := ⟨Sflip, Z, XQ, YQ.reverse, Q_orig, M_Z, M_G, nTarget, 8 * p ^ 3, S.sites.length⟩
  have hScanPre : ScanGuardBlocksPre scanIn := ccSingle_scanPre hPre hFTPost0
  have hXQ_le : XQ.length ≤ S.sites.length := hScanPre.holds.2.2.2.2.2.2.2.1
  have hYQrev_le : YQ.reverse.length ≤ S.sites.length := hScanPre.holds.2.2.2.2.2.2.2.2.1
  have hxall_fit : (outAll + 8) + XQ.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hXQ_le _) hxall_max_fit
  have hyall_fit : yallPtr + YQ.reverse.length < 2 ^ w := by
    rw [hyallPtr]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hYQrev_le _) hyall_max_fit
  have hqorig_fit : curHp + Q_orig.encode.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hQall_enc _) hqall_fit
  have hqall_len_fit : Q_orig.paths.length + 1 < 2 ^ w := by rw [hQall_len]; exact hw'_lt_w
  have hzCnt_fit : 8 * p ^ 3 + 1 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hblk_max_fit
  have hScanFit : ScanGuardBlocksFit w scanIn g incBuf (incBuf + S.graph.n + 1) (outAll + 8) yallPtr
      curHp mzOut mG blkHit scrOut extWs :=
    ⟨⟨hgfit, hdeg_fit, hadj_fit, hxall_fit, hyall_fit, hqorig_fit, hmzfit, hmG_fit,
      hblk_max_fit, hscr_fit, hextWs_fit, hqall_len_fit, hzCnt_fit, hw1⟩⟩
  have hg_scan : Assn.list g S.graph.encode = Assn.list g scanIn.S.graph.encode := rfl
  have hadj_scan : Assn.adj incBuf (incBuf + S.graph.n + 1) S.graph.n (incNbrList S.graph) =
      Assn.adj incBuf (incBuf + S.graph.n + 1) scanIn.S.graph.n (incNbrList scanIn.S.graph) := rfl
  have hscr_scan : Assn.block scrOut (stripScanOutSpace n m sLen) =
      Assn.block scrOut (stripScanOutSpace scanIn.S.graph.n scanIn.S.graph.m scanIn.sLen) := rfl
  have hext_scan : Assn.block extWs (stripExtractSpace n m) =
      Assn.block extWs (stripExtractSpace scanIn.S.graph.n scanIn.S.graph.m) := rfl
  sep_apply hg_scan
  sep_apply hadj_scan
  sep_apply hscr_scan
  sep_apply hext_scan
  have hscan := hbox.hscan
  sep_step from scanIn with _ hScanPost
  sep_apply hg_scan.symm
  sep_apply hadj_scan.symm
  sep_apply hext_scan.symm
  clear hscan hScanFit hScanPre hmG_fit hscr_fit hqall_len_fit hzCnt_fit
  -- 6. `guardScanP(blkHit, zCnt + 1)`
  have hMarks_len : marks.length = 8 * p ^ 3 + 1 := hScanPost.holds.1
  have hExZero : ∃ j < marks.length, marks.getD j 0 = 0 := ccSingle_exZero hPre hFTPost0 hScanPost
  have hblk_fit : blkHit + marks.length < 2 ^ w := by rw [hMarks_len]; exact hblk_max_fit
  have hgsc := hbox.hgsc
  sep_step from marks with _ hwin_lt hwin_zero _
  clear hgsc hExZero hblk_fit hblk_max_fit
  have hwinHi_le : winB * nTarget + nTarget ≤ Q_orig.paths.length := by
    have h1 : (winB + 1) * nTarget ≤ (8 * p ^ 3 + 1) * nTarget :=
      Nat.mul_le_mul_right _ (by rw [← hMarks_len]; exact hwin_lt)
    rw [Nat.add_mul, one_mul, ← hQall_len] at h1; exact h1
  have hwinHi_lt : winB * nTarget + nTarget < 2 ^ w :=
    Nat.lt_of_le_of_lt hwinHi_le (by rw [hQall_len]; exact Nat.lt_of_succ_lt hw'_lt_w)
  have hwinLo_lt : winB * nTarget < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hwinHi_lt
  -- 7. `winLo := winB * nTarget`; `winHi := winLo + nTarget`; `extractTxP`
  sep_step
  sep_step; subst hwinHi
  have hqOut_init : Assn.free qOut P.encode.length = Assn.list qOut (List.replicate P.encode.length 0) := rfl
  sep_apply hqOut_init
  have hqorig_le_rep : Q_orig.encode.length ≤ (List.replicate P.encode.length 0).length := by simp [hQall_enc]
  have hqout_rep_fit : qOut + (List.replicate P.encode.length 0).length < 2 ^ w := by simp [hqoutfit]
  have hext := hbox.hext
  sep_step from (Q_orig, winB * nTarget, winB * nTarget + nTarget, List.replicate P.encode.length 0)
  clear hext hqorig_le_rep hqout_rep_fit hhdr_fit
  -- 8. `emitDrawnP` on `Sflip`
  obtain ⟨hYQrev_win, hFinalPost, hEmitPre0⟩ := ccSingle_build_post hPre hFTPost0 hScanPost hwin_lt hwin_zero
  clear hFTPost0 hScanPost
  let emitIn : EmitSubstripInput :=
    ⟨⟨Sflip, Z, XQ, YQ.reverse, Q_orig, winB * nTarget, winB * nTarget + nTarget, M_Z, S.sites.length⟩, extraHp + rem⟩
  have hEmitPre : EmitSubstripPre emitIn := ⟨hEmitPre0.holds⟩
  have hhp1_emit_fit : hp1 + C_disk * (Sflip.graph.n + Sflip.graph.m + S.sites.length + 1) + (extraHp + rem) < 2 ^ w := by
    have h1 : hp1 + C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem) ≤
        (hdr + 4) + flatTransHeapSlot C_disk S.graph.n S.graph.m S.sites.length p +
        C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem) :=
      Nat.add_le_add_right (Nat.add_le_add_right hhp1_le _) _
    have h2 : (hdr + 4) + flatTransHeapSlot C_disk S.graph.n S.graph.m S.sites.length p +
        C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem) =
        curHp + ccStripSingleFactor C_disk p * stripSingleInputSize S P r0Len guards + rem := by
      dsimp only [n, m, sLen, pw, txLen, r0Len] at e_hp0 hfree_total
      wr_linarith only [e_hp0, hfree_total]
    rw [h2] at h1
    exact Nat.lt_of_le_of_lt h1 hhpfit
  have hEmitFit : EmitSubstripFit w C_disk emitIn g incBuf (incBuf + Sflip.graph.n + 1) (outAll + 8) yallPtr
      curHp mzOut outBuf extWs drawWs hp1 :=
    ⟨⟨hgfit, hdeg_fit, hadj_fit, hxall_fit, hyall_fit, hqorig_fit, hmzfit, houtfit,
      hextWs_fit, hdrawWs_fit, hhp1_emit_fit, hw1⟩⟩
  have hg_emit : Assn.list g S.graph.encode = Assn.list g emitIn.S.graph.encode := rfl
  have hadj_emit : Assn.adj incBuf (incBuf + S.graph.n + 1) S.graph.n (incNbrList S.graph) =
      Assn.adj incBuf (incBuf + S.graph.n + 1) emitIn.S.graph.n (incNbrList emitIn.S.graph) := rfl
  have hout_emit : Assn.block outBuf (flatBlockOutSpace n m sLen) =
      Assn.block outBuf (flatBlockOutSpace emitIn.S.graph.n emitIn.S.graph.m emitIn.sLen) := rfl
  have hext_emit : Assn.block extWs (stripExtractSpace n m) =
      Assn.block extWs (stripExtractSpace emitIn.S.graph.n emitIn.S.graph.m) := rfl
  have hdraw_emit : Assn.free drawWs (flatDrawStripSocSpace n m sLen sLen) =
      Assn.free drawWs (flatDrawStripSocSpace emitIn.S.graph.n emitIn.S.graph.m emitIn.sLen emitIn.sLen) := rfl
  have hfree_emit : Assn.free hp1 (C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem)) =
      Assn.free hp1 (C_disk * (emitIn.S.graph.n + emitIn.S.graph.m + emitIn.sLen + 1) + emitIn.rem) := rfl
  sep_apply hg_emit
  sep_apply hadj_emit
  sep_apply hout_emit
  sep_apply hext_emit
  sep_apply hdraw_emit
  sep_apply hfree_emit
  have hemit := hbox.hemit
  sep_step from emitIn with _ hnewHp_le
  sep_apply hg_emit.symm
  clear hemit hbox hEmitFit hEmitPre hEmitPre0 hdeg_fit hadj_fit hxall_fit hyall_fit hqorig_fit
    hextWs_fit hdrawWs_fit hhp1_emit_fit hqall_fit hxall_max_fit hyall_max_fit
  -- Rewrite `flatBlockHitOut` back from `Sflip` + `YQrev` to `S` + `YQ.reverse`
  let Q_win_orig : Transaction := ⟨(Q_orig.paths.drop (winB * nTarget)).take (winB * nTarget + nTarget - winB * nTarget)⟩
  let PloW := Q_orig.paths.getD (winB * nTarget) ⟨[], []⟩
  let PhiW := Q_orig.paths.getD (winB * nTarget + nTarget - 1) ⟨[], []⟩
  let XQW := subSlice XQ (XQ.idxOf PloW.first) (XQ.idxOf PhiW.first)
  let YQW := subSlice YQ (YQ.idxOf PloW.last) (YQ.idxOf PhiW.last)
  have hhit_rw : flatBlockHitOut outBuf newHp emitIn.S Z (canonicalLiftTx emitIn.S.graph Z Q_win_orig) XQW
        (subSlice YQ.reverse (YQ.reverse.idxOf PhiW.last) (YQ.reverse.idxOf PloW.last)) =
      flatBlockHitOut outBuf newHp S Z (canonicalLiftTx S.graph Z Q_win_orig) XQW YQW.reverse := by
    rw [hYQrev_win]
    exact ccStrip_flatBlockHitOut_flip_eq hPre.holds.1 hPre.holds.2.2.2.2.1.1.2.2.1
      hPre.holds.2.2.2.2.1.1.2.2.2.1 hPre.holds.2.2.2.2.1.1.2.2.2.2.1 _ _ _
  sep_apply hhit_rw
  have hqtail_blk : Assn.list (qOut + Q_win_orig.encode.length)
      ((List.replicate txLen 0).drop Q_win_orig.encode.length) ≤
      Assn.block (qOut + Q_win_orig.encode.length) (txLen - Q_win_orig.encode.length) :=
    Assn.list_le_block (by simp)
  sep_apply hqtail_blk
  have hfree_drop : Assn.free newHp (extraHp + rem) =
      Assn.free newHp rem * Assn.free (newHp + rem) extraHp := by
    rw [Nat.add_comm, sc_free_split]
  sep_apply hfree_drop
  have hnewHp_bound : newHp ≤ curHp + ccStripSingleFactor C_disk p * stripSingleInputSize S P r0Len guards := by
    have h1 : newHp ≤ (hdr + 4) + flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) :=
      le_trans hnewHp_le (Nat.add_le_add_right hhp1_le _)
    rw [← e_hp0, Nat.add_assoc, Nat.add_assoc] at h1
    exact le_trans h1 (Nat.add_le_add_left (by simpa [Nat.add_assoc] using hsp_le') curHp)
  have htime := ccSingle_time_le C_disk p n m sLen txLen r0Len gdLen
  have hscan_le : stripScanBlocksCost (8 * p ^ 3) n m sLen Q_orig.encode.length ≤
      stripScanBlocksCost (8 * p ^ 3) n m sLen txLen := by
    simp only [stripScanBlocksCost, stripExtractCost]
    have : 500 * Q_orig.encode.length ≤ 500 * txLen := Nat.mul_le_mul_left _ hQall_enc
    have h1 := Nat.mul_le_mul_left (8 * p ^ 3 + 1) (show 1100 * n + 600 * m + 400 * sLen +
      500 * Q_orig.encode.length + 2500 + 60 * n + 140 ≤
      1100 * n + 600 * m + 400 * sLen + 500 * txLen + 2500 + 60 * n + 140 by wr_omega)
    wr_omega
  have hemit_le : stripEmitDrawnCost C_disk n m sLen Q_orig.encode.length ≤
      stripEmitDrawnCost C_disk n m sLen txLen := by
    simp only [stripEmitDrawnCost, stripExtractCost]; wr_omega
  have hft_le : flatTransFactor C_disk p * (S.size + txLen + r0Len + 1) ≤
      flatTransFactor C_disk p * (n + m + sLen + txLen + r0Len + 1) :=
    Nat.mul_le_mul_left _ (by simp only [Society.size, Graph.size, n, m]; wr_omega)
  clear houtAll hftWs hincBuf hmG hblkHit hscrOut hextWs hdrawWs hhdr hhp_ws_exp
    hgfit hspfit hxpfit hypfit htxfit hr0fit hmcifit hgdfit hmzfit hqoutfit houtfit hhpfit hpwfit
    e_hp0 hextraHp hfree_total hsp_le' hhp1_le hnewHp_le hXQ_le hYQrev_le hwinLo_lt hwinHi_lt hwinHi_le
    hwin_lt hwin_zero hyallPtr hp2_lt_w hp3_lt_w hw'_lt_w hw3 hw1 hGenc_len hG0 hG1 htx_pos htx0
    hp3_eq hp3_mul_lt hPre hFTPost hQall_len hYQrev_win
  sep_run
  dsimp only [stripSingleInputSize, ftIn, scanIn, emitIn, Sflip, letterFlipSociety,
    n, m, sLen, pw, txLen, r0Len, gdLen] at htime hft_le hscan_le hemit_le hQall_enc hMarks_len ⊢
  wr_omega

end

end MinorDecomp.Wall
