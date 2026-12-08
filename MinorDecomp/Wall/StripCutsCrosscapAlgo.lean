module

public import MinorDecomp.Wall.StripCutsAlgoMain
public import MinorDecomp.Wall.StripCutsCrosscapSingle
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Top-level Word-RAM program and module for Lemma 10.6 (crosscap family)

Implements `stripCutsCrosscap` and the uniform deterministic module
`stripCutsCrosscapMod diskMod diskEntry` for **Lemma 10.6** (`lem:strip-cuts`,
paper) in the single-family crosscap case with guards
(`Wall.Lemma106CrosscapStatement`):

1. Builds `Y.reverse` and `letterFlipSites S.sites X Y` in bump-allocated scratch
   via `ccStripBuildFlipSites` (`O(n + |Ω|)` time and space).
2. Calls the existing `stripCutsSingle` procedure from `stripCutsMod` on the flipped
   boundary `(spFlip, xp, yRev)`, preserving all caller buffers read-only and
   emitting `M_Z`, `Q_orig`, and the drawn vortex-free disk rendition of the strip on
   boundary `XQ ++ YQ.reverse` in `flatBlockHitOut`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Top-level deterministic Word-RAM procedure for Lemma 10.6 (one crosscap family with guards).
Has the exact same 19-argument calling convention as `stripCutsSingle`. Preserves all inputs
read-only, builds `Y.reverse` and `letterFlipSites S.sites X Y` from `curHp`, and delegates to
`stripCutsSingle`. -/
wram_def stripCutsCrosscap (flipP singleP : ℕ)
    (g, sp, sLen, xp, xLen, yp, yLen, tx, txLen, r0Ptr, r0Len, mCI0, gd, pParam, nTarget,
      mzOut, qOut, outBuf, curHp) {
  n := mem[g]
  yRev := curHp
  spFlip := yRev + yLen
  markBuf := spFlip + sLen
  hpNext := markBuf + n
  unused := flipP(sp, sLen, xp, xLen, yp, yLen, n, yRev, spFlip, markBuf)
  newHp := singleP(g, spFlip, sLen, xp, xLen, yRev, yLen, tx, txLen, r0Ptr, r0Len, mCI0, gd,
    pParam, nTarget, mzOut, qOut, outBuf, hpNext)
  return newHp
}

/-- Ghost input bundle for `stripCutsCrosscap` (follows `StripCutsSingleInput` without requiring
an internal `CrosscapOrthTransData` witness). -/
structure StripCutsCrosscapInput where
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
  guards : Transaction
  M_CI0 : List ℕ
  rem : ℕ

/-- Bundled graph-theoretic preconditions of `stripCutsCrosscap`: exact hypotheses of
`Wall.Lemma106CrosscapStatement` plus the `M_CI0` mask representation. -/
structure StripCutsCrosscapPre (x : StripCutsCrosscapInput) : Prop where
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

/-- Direct word-size fit conditions for `stripCutsCrosscap` (no `wordSize` constant). -/
structure StripCutsCrosscapFit (w : ℕ) (C : ℕ → ℕ) (x : StripCutsCrosscapInput)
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

/-- Bundled postcondition of `stripCutsCrosscap`: the conclusion of
`Wall.Lemma106CrosscapStatement`, with the boundaries trimmed to the outer paths. Both boundaries
run in the order of the paths, so the trim is `StripBanksTrimmed` on `XQ` and `YQ.reverse`. The
drawn vortex-free disk rendition on boundary `XQ ++ YQ.reverse` is held in
`flatBlockHitOut outBuf newHp x.S Z Q XQ YQ.reverse`. -/
structure StripCutsCrosscapPost (x : StripCutsCrosscapInput) (M_Z : List ℕ) (Q_orig : Transaction)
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

/-- Word-RAM specification of `stripCutsCrosscap` parameterized by a unified time/space factor
`C : ℕ → ℕ`. Mirrors `stripCutsSingleSpec` with `Wall.Lemma106CrosscapStatement` and the drawn
vortex-free disk rendition on `XQ ++ YQ.reverse`. -/
def stripCutsCrosscapSpec (w : ℕ) (C : ℕ → ℕ) : Spec StripCutsCrosscapInput where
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
      StripCutsCrosscapPre x ∧
      StripCutsCrosscapFit w C x g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp⌝ *
      Assn.list g x.S.graph.encode * Assn.list sp x.S.sites *
      Assn.list xp x.X * Assn.list yp x.Y * Assn.list tx x.P.encode *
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
      StripCutsCrosscapPost x M_Z Q_orig XQ YQ⌝ *
      Assn.list g x.S.graph.encode * Assn.list sp x.S.sites *
      Assn.list xp x.X * Assn.list yp x.Y * Assn.list tx x.P.encode *
      Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.list gd x.guards.encode *
      Assn.list mzOut M_Z *
      Assn.list qOut Q_orig.encode *
      Assn.block (qOut + Q_orig.encode.length) (x.P.encode.length - Q_orig.encode.length) *
      flatBlockHitOut outBuf newHp x.S Z Q XQ YQ.reverse *
      Assn.free newHp x.rem

private instance ccWrap_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

private lemma ccWrap_factor_split (C_disk p inSz : ℕ) :
    stripCutsFactor C_disk p * inSz =
      ccStripSingleFactor C_disk p * inSz + (8 * C_disk + 500000) * (p ^ 3 + 1) * inSz := by
  dsimp only [stripCutsFactor, ccStripSingleFactor]; ring

theorem stripCutsCrosscap_meets {w C_disk : ℕ} {prog : Program} {f flipP singleP : ℕ}
    (hp : prog.procs[f]? = some (stripCutsCrosscap flipP singleP))
    (hflip : Meets w prog flipP ((ccStripBuildFlipSitesSpec w).withCost fun x _ =>
      20 * x.2.2.2 + 260 * x.1.length + 210))
    (hsingle : Meets w prog singleP (ccStripCutsSingleSpec w (ccStripSingleFactor C_disk))) :
    Meets w prog f (stripCutsCrosscapSpec w (stripCutsFactor C_disk)) := by
  sep_enter ⟨S, R, T, hR, arcChoice, p, nTarget, C, hN, P, X, Y, guards, M_CI0, rem⟩ with hPre hFit
  obtain ⟨hS, hCyl, hp5, hn2, hOT, hord, hnoKp, hgd_p, hgd_disj, hgd_miss, hgd_ends,
    hMCI_len, hMCI_iff⟩ := hPre.holds
  obtain ⟨hgfit, hspfit, hxpfit, hypfit, htxfit, hr0fit, hmcifit, hgdfit, hmzfit, hqoutfit,
    houtfit, hhpfit, hpwfit, hw3⟩ := hFit.holds
  dsimp only at hgfit hspfit hxpfit hypfit htxfit hr0fit hmcifit hgdfit hmzfit hqoutfit
  dsimp only at houtfit hhpfit hpwfit hw3
  let r0 : Fin (lemma106L p) := ⟨0, by simp [lemma106L]⟩
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let r0Len := (C r0).verts.length
  let inSz := stripSingleInputSize S P r0Len guards
  have hXseg : IsSegmentList S.sites X := hOT.1.2.2.1
  have hYseg : IsSegmentList S.sites Y := hOT.1.2.2.2.1
  have hXnd : X.Nodup := isSegmentList_nodup hS.2.1 hXseg
  have hYnd : Y.Nodup := isSegmentList_nodup hS.2.1 hYseg
  have hXsub : ∀ v ∈ X, v ∈ S.sites := isSegmentList_subset hXseg
  have hYsub : ∀ v ∈ Y, v ∈ S.sites := isSegmentList_subset hYseg
  have hXYdisj : Disjoint {v | v ∈ X} {v | v ∈ Y} := hOT.1.2.2.2.2.1
  have hYle_s : Y.length ≤ sLen := by
    have h1 : Y.toFinset ⊆ S.sites.toFinset := fun v hv => List.mem_toFinset.mpr (hYsub v (List.mem_toFinset.mp hv))
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hYnd, List.toFinset_card_of_nodup hS.2.1] at h2; exact h2
  have hflip_space : Y.length + sLen + n ≤ (8 * C_disk + 500000) * (p ^ 3 + 1) * inSz := by
    have h1 : Y.length + sLen + n ≤ 3 * inSz := by dsimp only [inSz, stripSingleInputSize, sLen, n]; wr_omega
    have h2 : 3 ≤ (8 * C_disk + 500000) * (p ^ 3 + 1) := by
      have : 1 ≤ p ^ 3 + 1 := by wr_omega
      have := Nat.mul_le_mul (show 3 ≤ 8 * C_disk + 500000 by wr_omega) this
      simpa using this
    exact le_trans h1 (Nat.mul_le_mul_right inSz h2)
  have hflip_time : 20 * n + 260 * sLen + 210 + 100 ≤ (8 * C_disk + 500000) * (p ^ 3 + 1) * inSz := by
    have h1 : 20 * n + 260 * sLen + 210 + 100 ≤ 600 * inSz := by
      dsimp only [inSz, stripSingleInputSize, sLen, n]; wr_omega
    have h2 : 600 ≤ (8 * C_disk + 500000) * (p ^ 3 + 1) := by
      have : 1 ≤ p ^ 3 + 1 := by wr_omega
      have := Nat.mul_le_mul (show 600 ≤ 8 * C_disk + 500000 by wr_omega) this
      simpa using this
    exact le_trans h1 (Nat.mul_le_mul_right inSz h2)
  have htotal_le : (Y.length + sLen + n) + ccStripSingleFactor C_disk p * inSz ≤
      stripCutsFactor C_disk p * inSz := by
    rw [ccWrap_factor_split]; wr_omega
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le htotal_le
  have hGenc_len : S.graph.encode.length = 2 + (m + m) := sc_graph_encode_len S.graph
  have hG0 : S.graph.encode[0]'(by wr_omega) = n := rfl
  have hcur_flip_fit : curHp + Y.length + sLen + n < 2 ^ w := by
    have h1 : Y.length + sLen + n ≤ stripCutsFactor C_disk p * inSz := by wr_omega
    dsimp only [inSz, r0Len, r0, sLen, n] at h1 hhpfit ⊢; wr_omega
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step -- yRev := curHp
  sep_step -- spFlip := yRev + yLen
  sep_step -- markBuf := spFlip + sLen
  sep_step -- hpNext := markBuf + n
  -- Split `Assn.free curHp (stripCutsFactor C_disk p * inSz + rem)`
  have hfree_eq : stripCutsFactor C_disk p * inSz + rem =
      Y.length + (sLen + (n + (ccStripSingleFactor C_disk p * inSz + (extra + rem)))) := by wr_omega
  sep_apply (congrArg (Assn.free curHp) hfree_eq)
  sep_apply sc_free_split curHp Y.length _
  sep_apply sc_free_split (curHp + Y.length) sLen _
  sep_apply sc_free_split (curHp + Y.length + sLen) n _
  have e_spFlip : curHp + Y.length = spFlip := by wr_omega
  have e_markBuf : spFlip + sLen = markBuf := by dsimp only [sLen] at hmarkBuf ⊢; wr_omega
  rw [e_spFlip, e_markBuf]
  sep_apply (sc_free_le_block curHp Y.length)
  sep_apply (sc_free_le_block spFlip sLen)
  sep_apply (sc_free_le_block markBuf n)
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hS_nd : S.sites.Nodup := hS.2.1
  have hS_lt : ∀ v ∈ S.sites, v < n := hS.2.2
  -- 1. `flipP(sp, sLen, xp, xLen, yp, yLen, n, yRev, spFlip, markBuf)`
  sep_step from (S.sites, X, Y, n)
  -- 2. Construct `D := CrosscapOrthTransData.build ...` and call `singleP`
  let D := CrosscapOrthTransData.build T hS hR hCyl arcChoice (by simp [lemma106L]) hN hOT
  let singleIn : CcStripCutsSingleInput :=
    ⟨S, R, T, hR, arcChoice, p, nTarget, C, hN, P, X, Y, D, guards, M_CI0, extra + rem⟩
  have hSPre : CcStripCutsSinglePre singleIn :=
    ⟨⟨hS, hCyl, hp5, hn2, hOT, hord, hnoKp, hgd_p, hgd_disj, hgd_miss, hgd_ends,
      hMCI_len, hMCI_iff⟩⟩
  have hhpNext_fit : (markBuf + n) + ccStripSingleFactor C_disk p * inSz + (extra + rem) < 2 ^ w := by
    dsimp only [inSz, r0Len, r0, sLen, n] at hextra hhpfit hspFlip hmarkBuf ⊢; wr_omega
  have hSFit : CcStripCutsSingleFit w (ccStripSingleFactor C_disk) singleIn
      g spFlip xp curHp tx r0Ptr mci gd mzOut qOut outBuf (markBuf + n) :=
    ⟨⟨hgfit, by simp only [singleIn]; dsimp only [sLen] at hcur_flip_fit ⊢; wr_omega, hxpfit,
      by simp only [singleIn]; dsimp only [sLen] at hcur_flip_fit ⊢; wr_omega, htxfit, hr0fit, hmcifit, hgdfit, hmzfit,
      hqoutfit, houtfit, hhpNext_fit, hpwfit, hw3⟩⟩
  sep_step from singleIn with hnewHp_le hSPost
  have hPost : StripCutsCrosscapPost
      ⟨S, R, T, hR, arcChoice, p, nTarget, C, hN, P, X, Y, guards, M_CI0, rem⟩
      M_Z Q_orig XQ YQ := ⟨hSPost.holds⟩
  have hfree_drop : Assn.free newHp (extra + rem) =
      Assn.free newHp rem * Assn.free (newHp + rem) extra := by
    rw [Nat.add_comm, sc_free_split]
  sep_apply hfree_drop
  have hnewHp_bound : newHp ≤ curHp + stripCutsFactor C_disk p * inSz := by
    simp only [singleIn] at hnewHp_le
    dsimp only [inSz, r0Len, r0, sLen, n] at hextra hspFlip hmarkBuf hnewHp_le ⊢; wr_omega
  have hcred_z : (20 * S.graph.n + 260 * S.sites.length + 210 + 100 : ℤ) +
      (ccStripSingleFactor C_disk p : ℤ) *
        (stripSingleInputSize S P (C ⟨0, by simp [lemma106L]⟩).verts.length guards : ℤ) ≤
      (stripCutsFactor C_disk p : ℤ) *
        (stripSingleInputSize S P (C ⟨0, by simp [lemma106L]⟩).verts.length guards : ℤ) := by
    exact_mod_cast (show 20 * n + 260 * sLen + 210 + 100 + ccStripSingleFactor C_disk p * inSz ≤
      stripCutsFactor C_disk p * inSz by rw [ccWrap_factor_split]; wr_omega)
  sep_run
  dsimp only [singleIn, n]
  push_cast
  wr_linarith only [hcred_z]

/-! ## Bundled deterministic module `stripCutsCrosscapMod` -/

def stripCutsCrosscapTopMod : WordRAM.Module String :=
  ⟨[("strip_cuts_crosscap", fun idx => stripCutsCrosscap
      (idx "sc_cc_build_flip_sites") (idx "strip_cuts_single"))]⟩

/-- Complete self-contained deterministic module for Lemma 10.6 (one crosscap family with guards),
reusing `stripCutsMod` verbatim and adding only `stripCutsCrosscap` and `ccStripFlipMod`. -/
def stripCutsCrosscapMod (diskMod : WordRAM.Module String) (diskEntry : String) :
    WordRAM.Module String :=
  ⟨stripCutsCrosscapTopMod.procs ++ ccStripFlipMod.procs ++
    (stripCutsMod diskMod diskEntry).procs⟩

private lemma ccMod_mem_stripCutsMod_cases {diskMod : WordRAM.Module String} {diskEntry : String}
    {x : String} (hx : x ∈ (stripCutsMod diskMod diskEntry).names) :
    x ∈ ["strip_cuts_single", "strip_cuts_two", "sc_em_emit_drawn", "sc_em_scan_blocks",
         "strip_guard_scan", "strip_guard_find",
         "flat_find_good_block", "find_flat_transaction",
         "flat_je_prepare", "flat_je_forest_pass", "flat_je_pass3",
         "flat_je_stage1", "flat_je_stage2", "flat_jump_elim",
         "flat_st_build_masks", "flat_st_iso_check", "flat_draw_strip_soc",
         "flat_test_block_iso_flat",
         "incCount", "incFill", "incBuild",
         "compScan", "components",
         "compOffScan", "compOffBfs", "compOffLoop", "compOff",
         "inducedSubgraph", "growEdgeKeep", "growSubgraph",
         "shadowScan", "simpleShadow",
         "copy", "copyDown", "fill", "equal", "reverse",
         "sum", "argmax", "prefixSums", "copySlice"] ∨
    x.toList.take 6 = "sc_ss_".toList ∨
    x.toList.take 3 = "je_".toList ∨
    x.toList.take 3 = "st_".toList ∨
    x.toList.take 8 = "ft_disk_".toList := by
  have hn : (stripCutsMod diskMod diskEntry).names =
      (stripCutsTopMod.names ++ stripEmitCoreMod.names ++ stripSubstripCoreMod.names ++
        stripGuardScanMod.names ++ flatTransTopMod.names ++ flatJumpElimCoreMod.names ++
        (flatStripTestCoreMod ("ft_disk_" ++ diskEntry)).names) ++
      (wramGraphMod.names ++ arrayMod.names) ++
      (renameModule (fun s => "ft_disk_" ++ s) diskMod).names := by
    simp [stripCutsMod, stripCutsCoreMod, flatTransCoreMod, WordRAM.Module.names,
      List.map_append, List.append_assoc]
  rw [hn] at hx
  simp only [List.mem_append] at hx
  rcases hx with (((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | (hx | hx)) | hx
  · left; simp only [stripCutsTopMod, WordRAM.Module.names, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  · left; simp only [stripEmitCoreMod, WordRAM.Module.names, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  · right; left; exact stripSubstripCoreMod_prefix hx
  · left; simp only [stripGuardScanMod, WordRAM.Module.names, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  · left; simp only [flatTransTopMod, WordRAM.Module.names, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  · have hje : flatJumpElimCoreMod.names =
        jeTopMod.names ++ jeOTMod.names ++ jePRMod.names ++ jeARMod.names ++
        jeBLMod.names ++ jeGLMod.names ++ jeFSMod.names ++ jeEBMod.names ++ jeHPMod.names := by
      simp [flatJumpElimCoreMod, WordRAM.Module.names, List.map_append]
    rw [hje] at hx
    simp only [List.mem_append] at hx
    rcases hx with (((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx
    · left; simp only [jeTopMod, WordRAM.Module.names, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals
      right; right; left
      simp only [jeOTMod, jePRMod, jeARMod, jeBLMod, jeGLMod, jeFSMod, jeEBMod, jeHPMod,
        renameModule_names, List.mem_map] at hx
      rcases hx with ⟨t, _, rfl⟩
      rw [String.toList_append, List.take_append_of_le_length (by decide)]; decide
  · have hst : (flatStripTestCoreMod ("ft_disk_" ++ diskEntry)).names =
        (flatStripTestTopMod ("ft_disk_" ++ diskEntry)).names ++ stSHMod.names ++ stTXMod.names ++ stHPMod.names := by
      simp [flatStripTestCoreMod, WordRAM.Module.names, List.map_append]
    rw [hst] at hx
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · left; simp only [flatStripTestTopMod, WordRAM.Module.names, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    all_goals
      right; right; right; left
      simp only [stSHMod, stTXMod, stHPMod, renameModule_names, List.mem_map] at hx
      rcases hx with ⟨t, _, rfl⟩
      rw [String.toList_append, List.take_append_of_le_length (by decide)]; decide
  · left
    have hw : wramGraphMod.names =
        ["incCount", "incFill", "incBuild",
         "compScan", "components",
         "compOffScan", "compOffBfs", "compOffLoop", "compOff",
         "inducedSubgraph", "growEdgeKeep", "growSubgraph",
         "shadowScan", "simpleShadow"] := by
      simp [wramGraphMod, incMod, compMod, compOffMod, inducedMod, simpleShadowMod, WordRAM.Module.names]
    rw [hw] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · left
    have ha : arrayMod.names =
        ["copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice"] := by
      simp [arrayMod, WordRAM.Module.names]
    rw [ha] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · right; right; right; right
    rw [renameModule_names] at hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    rw [String.toList_append, List.take_append_of_le_length (by decide)]; decide

theorem stripCutsCrosscapMod_deterministic {diskMod : WordRAM.Module String} {diskEntry : String}
    (hDiskNR : diskMod.NoRand) (hDiskND : diskMod.names.Nodup) :
    (stripCutsCrosscapMod diskMod diskEntry).NoRand ∧
      (stripCutsCrosscapMod diskMod diskEntry).names.Nodup := by
  have hSC := stripCutsMod_deterministic (diskEntry := diskEntry) hDiskNR hDiskND
  have hFL := ccStripFlipMod_deterministic
  constructor
  · intro pair hmem idx
    simp only [stripCutsCrosscapMod, List.mem_append] at hmem
    rcases hmem with (h | h) | h
    · simp only [stripCutsCrosscapTopMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      simp [stripCutsCrosscap, Stmt.NoRand]
    · exact hFL.1 pair h idx
    · exact hSC.1 pair h idx
  · have hnames : (stripCutsCrosscapMod diskMod diskEntry).names =
        (stripCutsCrosscapTopMod.names ++ ccStripFlipMod.names) ++
        (stripCutsMod diskMod diskEntry).names := by
      simp [stripCutsCrosscapMod, WordRAM.Module.names, List.map_append, List.append_assoc]
    rw [hnames]
    have hNew : stripCutsCrosscapTopMod.names ++ ccStripFlipMod.names =
        ["strip_cuts_crosscap", "sc_cc_build_flip_sites", "sc_cc_copy", "sc_cc_reverse",
         "sc_cc_fill", "sc_cc_mark", "sc_cc_append_unmarked"] := by
      simp [stripCutsCrosscapTopMod, ccStripFlipMod, WordRAM.Module.names]
    have hNew_nd : (stripCutsCrosscapTopMod.names ++ ccStripFlipMod.names).Nodup := by
      rw [hNew]; decide
    refine List.nodup_append.mpr ⟨hNew_nd, hSC.2, fun x hx y hy heq => ?_⟩
    subst heq
    rw [hNew] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases ccMod_mem_stripCutsMod_cases hy with h | h | h | h | h
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)

theorem stripCutsCrosscapMod_meets {w C_disk : ℕ} {prog : Program} {idx : String → ℕ}
    {diskMod : WordRAM.Module String} {diskEntry : String}
    (hDiskMeets : ∀ (w' : ℕ) (p' : Program) (idx' : String → ℕ),
      diskMod.Placed p' idx' → Meets w' p' (idx' diskEntry) (diskSpec w' C_disk))
    (hp : (stripCutsCrosscapMod diskMod diskEntry).Placed prog idx) :
    Meets w prog (idx "strip_cuts_crosscap")
      (stripCutsCrosscapSpec w (stripCutsFactor C_disk)) := by
  have hpTop : stripCutsCrosscapTopMod.Placed prog idx := fun n b hb =>
    hp n b (by first | mem_step | simp [stripCutsCrosscapMod, hb])
  have hpFlip : ccStripFlipMod.Placed prog idx := fun n b hb =>
    hp n b (by first | mem_step | simp [stripCutsCrosscapMod, hb])
  have hpSC : (stripCutsMod diskMod diskEntry).Placed prog idx := fun n b hb =>
    hp n b (by first | mem_step | simp [stripCutsCrosscapMod, hb])
  by_cases hw1 : 1 < 2 ^ w
  · have hpSCTop : stripCutsTopMod.Placed prog idx := fun n b hb =>
      hpSC n b (by first | mem_step | simp [stripCutsMod, stripCutsCoreMod, hb])
    have hpEmit : stripEmitCoreMod.Placed prog idx := fun n b hb =>
      hpSC n b (by first | mem_step | simp [stripCutsMod, stripCutsCoreMod, hb])
    have hpSS : stripSubstripCoreMod.Placed prog idx := fun n b hb =>
      hpSC n b (by first | mem_step | simp [stripCutsMod, stripCutsCoreMod, hb])
    have hpGS : stripGuardScanMod.Placed prog idx := fun n b hb =>
      hpSC n b (by first | mem_step | simp [stripCutsMod, stripCutsCoreMod, hb])
    have hpFT : (flatTransCoreMod ("ft_disk_" ++ diskEntry)).Placed prog idx := fun n b hb =>
      hpSC n b (by first | mem_step | simp [stripCutsMod, stripCutsCoreMod, hb])
    have hpWram : wramGraphMod.Placed prog idx := fun n b hb =>
      hpSC n b (by first | mem_step | simp [stripCutsMod, hb])
    have hpArr : arrayMod.Placed prog idx := fun n b hb =>
      hpSC n b (by first | mem_step | simp [stripCutsMod, hb])
    have hpRen : (renameModule (fun s => "ft_disk_" ++ s) diskMod).Placed prog idx := fun n b hb =>
      hpSC n b (by first | mem_step | simp [stripCutsMod, hb])
    have hpDisk : diskMod.Placed prog (fun s => idx ("ft_disk_" ++ s)) := fun n b hb =>
      hpRen ("ft_disk_" ++ n) (fun i => b (fun s => i ("ft_disk_" ++ s)))
        (by simp only [renameModule, List.mem_map]; exact ⟨(n, b), hb, rfl⟩)
    have hdisk : Meets w prog (idx ("ft_disk_" ++ diskEntry)) (diskSpec w C_disk) :=
      hDiskMeets w prog (fun s => idx ("ft_disk_" ++ s)) hpDisk
    have hft := ccStripFlatTransCoreMod_meets (w := w) hpFT hpWram hpArr hdisk
    have hpST : (flatStripTestCoreMod ("ft_disk_" ++ diskEntry)).Placed prog idx := fun n b hb =>
      hpFT n b (by first | mem_step | simp [flatTransCoreMod, hb])
    have hdraw : Meets w prog (idx "flat_draw_strip_soc") ((flatDrawStripSocSpec w C_disk).withCost fun x _ =>
        flatDrawStripSocCost C_disk x.G.n x.G.m x.XQ.length x.YQ.length) :=
      (flatStripTestCoreMod_meets (w := w) hpST hpWram hpArr hdisk).1
    have hemit_pair := stripEmitCoreMod_meets (w := w) hpEmit hpSS hpWram hpArr hdraw
    have hpInc := wramGraphMod_placed_inc hpWram
    have hPre := prefixSums_meets (w := w)
      (arrayMod_get hpArr (n := "prefixSums") (s := prefixSums) (by first | mem_step | simp [arrayMod]))
    have hinc := incBuild_meets hw1
      (hpInc.get (n := "incBuild")
        (b := fun idx => incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
        (by first | mem_step | simp [incMod]))
      (incCount_meets hw1 (hpInc.get (n := "incCount") (b := fun _ => incCount) (by first | mem_step | simp [incMod])))
      hPre
      (incFill_meets hw1 (hpInc.get (n := "incFill") (b := fun _ => incFill) (by first | mem_step | simp [incMod])))
    have hgs := stripGuardScanMod_meets (w := w) hpGS
    have hpSSTX : flatTxSliceMod.Placed prog (fun s => idx ("sc_ss_tx_" ++ s)) := fun n b hb =>
      hpSS ("sc_ss_tx_" ++ n) (fun i => b (fun s => i ("sc_ss_tx_" ++ s)))
        (by simp only [stripSubstripCoreMod, ssTXMod, renameModule, List.mem_append, List.mem_map]
            left; right; exact ⟨(n, b), hb, rfl⟩)
    have htx_hdr := flatPathHeader_meets (w := w)
      (hpSSTX.get (n := "flat_ts_path_header") (b := fun _ => flatPathHeader) (by first | mem_step | simp [flatTxSliceMod]))
    have htx_ms := markSlice_meets (w := w)
      (hpSSTX.get (n := "flat_ts_mark_slice") (b := fun _ => markSlice) (by first | mem_step | simp [flatTxSliceMod]))
    have htx_cp := copy_meets (w := w)
      (hpSSTX.get (n := "flat_ts_copy") (b := fun _ => copy) (by first | mem_step | simp [flatTxSliceMod]))
    have htx_skip := flatSkipPaths_meets (w := w)
      (hpSSTX.get (n := "flat_ts_skip_paths") (b := fun i => flatSkipPaths (i "flat_ts_path_header"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_hdr
    have hextTx := flatExtractTxSlice_meets (w := w)
      (hpSSTX.get (n := "flat_ts_extract_slice")
        (b := fun i => flatExtractTxSlice (i "flat_ts_skip_paths") (i "flat_ts_copy"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_skip htx_cp
    have htx_mv := flatMarkPathVertsOnly_meets (w := w)
      (hpSSTX.get (n := "flat_ts_mark_path_verts")
        (b := fun i => flatMarkPathVertsOnly (i "flat_ts_path_header") (i "flat_ts_mark_slice"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_hdr htx_ms
    have hmarkAll := flatMarkAllPathsVerts_meets (w := w)
      (hpSSTX.get (n := "flat_ts_mark_all_verts")
        (b := fun i => flatMarkAllPathsVerts (i "flat_ts_mark_path_verts"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_mv
    have hsingle := ccStripCutsSingle_meets
      (hpSCTop.get (n := "strip_cuts_single")
        (b := fun idx => stripCutsSingle (idx "find_flat_transaction") (idx "incBuild")
          (idx "sc_ss_tx_flat_ts_mark_all_verts") (idx "sc_em_scan_blocks")
          (idx "strip_guard_scan") (idx "sc_ss_tx_flat_ts_extract_slice")
          (idx "sc_em_emit_drawn")) (by first | mem_step | simp [stripCutsTopMod]))
      hft hinc hmarkAll hemit_pair.2 hgs hextTx hemit_pair.1
    have hflip := ccStripFlipMod_meets (w := w) hpFlip
    exact stripCutsCrosscap_meets
      (hpTop.get (n := "strip_cuts_crosscap")
        (b := fun idx => stripCutsCrosscap (idx "sc_cc_build_flip_sites") (idx "strip_cuts_single"))
        (by first | mem_step | simp [stripCutsCrosscapTopMod]))
      hflip hsingle
  · have hpCC := hpTop.get (n := "strip_cuts_crosscap")
      (b := fun idx => stripCutsCrosscap (idx "sc_cc_build_flip_sites") (idx "strip_cuts_single"))
      (by first | mem_step | simp [stripCutsCrosscapTopMod])
    sep_enter _ with _ hFit
    exact absurd hFit.holds.2.2.2.2.2.2.2.2.2.2.2.2.2 (by wr_omega)

end

end MinorDecomp.Wall
