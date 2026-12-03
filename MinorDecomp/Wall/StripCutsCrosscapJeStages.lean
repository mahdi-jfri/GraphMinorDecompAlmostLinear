module

public import MinorDecomp.Wall.FlatTransAlgoJumpElimStages
public import MinorDecomp.Wall.StripCutsCrosscapPrep
public import MinorDecomp.Wall.StripCutsCrosscapJePre
public import MinorDecomp.Wall.StripCutsCrosscapJePost
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith

/-!
# Crosscap specs for `flatJumpElimStage1` and `flatJumpElimStage2`

Proves that the existing Word-RAM procedures `flatJumpElimStage1` and `flatJumpElimStage2`
(from `FlatTransAlgoJumpElimStages.lean`) also satisfy the two-stage jump-elimination
contracts for crosscap transactions (`CrosscapOrthTransData`), reusing all existing memory
layouts and cost functions verbatim.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Input record for crosscap two-pass jump elimination. -/
structure CcFlatJumpElimInput extends CcFlatPrepInput where
  p : ℕ
  w' : ℕ
  M_CI0 : List ℕ

/-- Bundled graph-theoretic preconditions of crosscap `flatJumpElim` (opaque `structure` so
`isDefEq` never unfolds `TracedMap`/`CrosscapOrthTransData` when matching `< 2 ^ w` side conditions). -/
structure CcFlatJePre (x : CcFlatJumpElimInput) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    x.S.IsValid ∧ x.R.IsCylindrical ∧ IsCrosscapWithSegments x.S x.P x.X x.Y ∧
      5 ≤ x.p ∧ 2 ≤ x.w' ∧ x.p < x.s ∧
      97 * x.p ^ 3 * (x.w' + 40) ≤ x.P.paths.length ∧
      (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
      x.M_CI0.length = x.S.graph.n ∧
      (∀ v < x.S.graph.n, x.M_CI0.getD v 0 ≠ 0 ↔ v ∈ CI0.verts)

/-- Bundled Stage 1→2 pure postcondition (Pass 1 forest guarantees) for crosscap. -/
structure CcFlatJeStage1Post (x : CcFlatJumpElimInput)
    (next1 : FlatForestState (inducedGraph x.S.graph x.M_CI0) x.P.paths.length)
    (mask1 : List ℕ) : Prop where
  holds :
    let pw := x.P.paths.length
    let H₁ := inducedGraph x.S.graph x.M_CI0
    let parts₁ : Fin pw → Finset ℕ := fun i => flatNativeColumnVerts x.S.graph x.M_CI0 (x.D.innerHVerts i)
    next1.Represents parts₁ ∧
    (∀ (hpw2 : 2 ≤ pw), ∀ v ∈ next1.forest.verts,
      next1.forest.deg v = 1 ↔ v ∈ unionFamily (flatConsecutiveFamily hpw2 (fun i : Fin pw =>
        flatNativeColSubgraph x.S.graph x.M_CI0 (x.D.innerHVerts i)))) ∧
    mask1.length = H₁.n ∧
    markSet mask1 = ↑(next1.forest.leaves ∪ next1.forest.deg3Verts) ∧
    (next1.forest.leaves ∪ next1.forest.deg3Verts).card < 4 * x.p ^ 3 ∧
    ((Finset.univ : Finset (Fin pw)).filter fun j => next1.columns.getD j.1 0 ≠ 0).card < 12 * x.p ^ 3 ∧
    (∀ (hpw2 : 2 ≤ pw) (a b : ℕ) (walk : H₁.adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < H₁.n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b → v ∉ unionFamily (flatConsecutiveFamily hpw2 (fun i : Fin pw =>
        flatNativeColSubgraph x.S.graph x.M_CI0 (x.D.innerHVerts i)))) →
      (∀ v ∈ walk.support, v ∉ next1.forest.leaves ∪ next1.forest.deg3Verts) →
      ∀ i j : Fin pw,
        x.D.ccStripInnerColumnLabels.getD ((inducedOrigV x.S.graph x.M_CI0).getD a 0) 0 = i.1 + 1 →
        x.D.ccStripInnerColumnLabels.getD ((inducedOrigV x.S.graph x.M_CI0).getD b 0) 0 = j.1 + 1 →
        SeqIndep i j → next1.columns.getD i.1 0 ≠ 0 ∨ next1.columns.getD j.1 0 ≠ 0)

/-- Bundled final pure postcondition of crosscap `flatJumpElim`. -/
structure CcFlatJeFinalPost (x : CcFlatJumpElimInput) (M_Z starts : List ℕ)
    (𝒴 : Finset (Fin x.P.paths.length)) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    let pw := x.P.paths.length
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    x.p ^ 3 ≤ starts.length ∧ starts.length ≤ 97 * x.p ^ 3 ∧
    M_Z.length = x.S.graph.n ∧
    Z.card < 8 * x.p ^ 3 ∧ 𝒴.card < 96 * x.p ^ 3 ∧
    (∀ z ∈ Z, z ∈ CI0.verts) ∧
    (∀ i : Fin pw, i ∉ 𝒴 → ∀ v ∈ x.D.innerHVerts i, v ∉ Z) ∧
    (∀ i : Fin pw, i ∉ 𝒴 → ∀ v ∈ (x.D.pO i).verts, v ∉ Z) ∧
    (∀ (J : List ℕ) (i₁ i₂ : Fin pw),
      IsSimplePath x.S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin pw, v ∉ x.D.innerHVerts j) →
      (∃ u ∈ x.D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ x.D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ → i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴) ∧
    (∀ k : Fin (x.p ^ 3), starts.getD k.1 0 + (x.w' + 40) ≤ pw) ∧
    (∀ k₁ k₂ : Fin (x.p ^ 3), k₁ < k₂ → starts.getD k₁.1 0 + (x.w' + 40) ≤ starts.getD k₂.1 0) ∧
    (∀ (k : Fin (x.p ^ 3)) (d : ℕ), d < x.w' + 40 → ∀ hlt : starts.getD k.1 0 + d < pw,
      (⟨starts.getD k.1 0 + d, hlt⟩ : Fin pw) ∉ 𝒴)

/-! ### Stage 1 spec and proof -/

/-- Bundled word-size fit conditions for Stage 1 (crosscap). -/
structure CcFlatJeStage1Fit (w : ℕ) (x : CcFlatJumpElimInput)
    (g tx xPtr r0Ptr mci origLab blk1 mZ1 m2 colMap remapLab pPrep pPass1 : ℕ) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let pw := x.P.paths.length
    let rLen := (x.C r0).verts.length
    g + x.S.graph.encode.length < 2 ^ w ∧ tx + x.P.encode.length < 2 ^ w ∧
    xPtr + x.X.length < 2 ^ w ∧ r0Ptr + rLen < 2 ^ w ∧
    mci + n < 2 ^ w ∧ origLab + n < 2 ^ w ∧ blk1 + pw < 2 ^ w ∧
    mZ1 + n < 2 ^ w ∧ m2 + n < 2 ^ w ∧ colMap + pw < 2 ^ w ∧ remapLab + n < 2 ^ w ∧
    pPrep + flatPrepSpace n pw rLen < 2 ^ w ∧ pPass1 + flatForestPassSpace n m < 2 ^ w ∧
    pw + 1 < 2 ^ w ∧ 3 < 2 ^ w

def ccStripJumpElimStage1Spec (w : ℕ) : Spec CcFlatJumpElimInput where
  pre := fun x args =>
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let pw := x.P.paths.length
    let rLen := (x.C r0).verts.length
    ⨆ (g : ℕ) (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (mci : ℕ) (origLab : ℕ) (blk1 : ℕ)
      (mZ1 : ℕ) (m2 : ℕ) (colMap : ℕ) (remapLab : ℕ) (pPrep : ℕ) (pPass1 : ℕ),
    ⌜args = [g, tx, xPtr, x.X.length, r0Ptr, rLen, mci, origLab, blk1, mZ1, m2, colMap, remapLab, pPrep, pPass1] ∧
      CcFlatJePre x ∧
      CcFlatJeStage1Fit w x g tx xPtr r0Ptr mci origLab blk1 mZ1 m2 colMap remapLab pPrep pPass1⌝ *
      Assn.list g x.S.graph.encode * Assn.list tx x.P.encode *
      Assn.list xPtr x.X * Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      flatJeStage1Free origLab blk1 mZ1 m2 colMap remapLab pPrep pPass1 n m pw rLen
  post := fun x args ret =>
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let pw := x.P.paths.length
    let rLen := (x.C r0).verts.length
    let H₁ := inducedGraph x.S.graph x.M_CI0
    ⨆ (g : ℕ) (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (mci : ℕ) (origLab : ℕ) (blk1 : ℕ)
      (mZ1 : ℕ) (m2 : ℕ) (colMap : ℕ) (remapLab : ℕ) (pPrep : ℕ) (pPass1 : ℕ)
      (next1 : FlatForestState H₁ pw) (mask1 : List ℕ),
    let M_Z₁ := flatLiftMask n (inducedOrigV x.S.graph x.M_CI0) mask1
    let M_2 := flatDiffMask n x.M_CI0 M_Z₁
    let colMapL := flatSurvColMap pw next1.columns
    let remapL := flatRemapLabels n x.D.ccStripInnerColumnLabels colMapL
    ⌜args = [g, tx, xPtr, x.X.length, r0Ptr, rLen, mci, origLab, blk1, mZ1, m2, colMap, remapLab, pPrep, pPass1] ∧
      ret = flatSurvCount next1.columns pw ∧
      CcFlatJeStage1Post x next1 mask1⌝ *
      Assn.list g x.S.graph.encode * Assn.list tx (Transaction.encode ⟨List.ofFn x.D.pO⟩) *
      Assn.list xPtr x.X * Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      flatJeMidMem origLab blk1 mZ1 m2 colMap remapLab
        x.D.ccStripInnerColumnLabels next1.columns M_Z₁ M_2 colMapL remapL *
      Assn.block pPrep (flatPrepSpace n pw rLen) * Assn.block pPass1 (flatForestPassSpace n m)

set_option maxHeartbeats 1200000 in
theorem ccStripJumpElimStage1_meets {w : ℕ} {prog : Program}
    {f prepP forestPassP diffP survMapP remapP : ℕ}
    (hp : prog.procs[f]? = some (flatJumpElimStage1 prepP forestPassP diffP survMapP remapP))
    (hprep : Meets w prog prepP ((ccStripPrepareInnerLabelsSpec w).withCost fun x _ =>
      flatPrepCost x.S.graph.n x.X.length (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length))
    (hforestPass : ∀ (G : Graph) (cols q : ℕ) (origLab M_U : List ℕ)
      (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)),
      Meets w prog forestPassP ((flatRunForestPassSpec w G cols q origLab M_U parts 𝒜).withCost fun _ _ =>
        flatForestPassCost q G.n G.m))
    (hdiff : Meets w prog diffP ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hsurv : Meets w prog survMapP ((flatSurvColMapSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hremap : Meets w prog remapP ((flatRemapLabelsSpec w).withCost fun x _ => 65 * x.1.length + 40)) :
    Meets w prog f ((ccStripJumpElimStage1Spec w).withCost fun x _ =>
      flatJumpElimStage1Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length) := by
  sep_enter ⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩ with hJePre hFit1
  have hJP := hJePre.holds; dsimp only at hJP
  have hF1 := hFit1.holds; dsimp only at hF1
  obtain ⟨hS, hCyl, hcc, hp5, hw'2, hps, horder, hnoKp, hMlen, hMCI0⟩ := hJP
  obtain ⟨hgfit, htxfit, hxfit, hr0fit, hmcifit, holfit, hblk1fit, hmz1fit, hm2fit,
    hcmfit, hrmfit, hprepfit, hp1fit, hpwfit, hw3⟩ := hF1
  wr_set r0 : Fin s := ⟨0, hs⟩
  wr_set rLen := (C r0).verts.length
  wr_set n := S.graph.n
  wr_set m := S.graph.m
  let pw := P.paths.length
  sep_apply (show flatJeStage1Free origLab blk1 mZ1 m2 colMap remapLab pPrep pPass1 n m pw rLen =
      Assn.free origLab n * Assn.free blk1 pw * Assn.free mZ1 n * Assn.free m2 n *
      Assn.free colMap pw * Assn.free remapLab n *
      Assn.free pPrep (flatPrepSpace n pw rLen) * Assn.free pPass1 (flatForestPassSpace n m) from rfl)
  have hGval : S.graph.IsValid := hS.1
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_pos : 125 ≤ p ^ 3 := by wr_nlinarith
  have hpw_ge : 97 * p ^ 3 ≤ pw := by
    have : 97 * p ^ 3 * 1 ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
    dsimp only [pw]; wr_omega
  have hpw3 : 3 ≤ pw := by wr_omega
  have hpw2 : 2 ≤ pw := by wr_omega
  have hGenc_len : S.graph.encode.length = 2 + (m + m) := by have := graph_encode_length S.graph; wr_omega
  have hGenc_pos : 0 < S.graph.encode.length := by wr_omega
  have hGenc_gt1 : 1 < S.graph.encode.length := by wr_omega
  have hG0 : S.graph.encode[0]'(by wr_omega) = n := rfl
  have hPenc_pos : 0 < P.encode.length := by have := tx_paths_length_le_encode P; wr_omega
  have hP0 : P.encode[0]'hPenc_pos = pw := rfl
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step; rw [hP0] at hpw_1; subst hpw_1
  -- 1. prepP
  sep_step from ⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩
  -- 2. Pass 1 forest pass on H₁ = inducedGraph S.graph M_CI0
  wr_set H₁ := inducedGraph S.graph M_CI0
  wr_set lab1 := flatWriteMaskPrefix
    (fun i => D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD i 0) 0)
    (List.replicate H₁.n 0) H₁.n
  wr_set parts₁ : Fin pw → Finset ℕ := fun i => flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i)
  wr_set 𝒜₁ := flatConsecutiveFamily hpw2 (fun i : Fin pw => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i))
  have hlab1_len : lab1.length = H₁.n := by simp [lab1, flatWriteMaskPrefix_length]
  have hlab1_val : ∀ u < H₁.n, lab1.getD u 0 =
      D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD u 0) 0 := fun u hu =>
    flatGatherLabels_getD D.ccStripInnerColumnLabels (inducedOrigV S.graph M_CI0)
      (List.replicate H₁.n 0) (by rw [List.length_replicate]; rfl) hu
  obtain ⟨hp1_1, hp1_2, hp1_3, hp1_4, hp1_5, hp1_6, hp1_7, hp1_8, hp1_9, hp1_10⟩ :=
    ccStripPass1_pre hS hCyl D hp5 hps hpw2 hnoKp M_CI0 lab1 hMCI0 hlab1_len hlab1_val
  have hOL_len : D.ccStripInnerColumnLabels.length = n := D.ccStripInnerColumnLabels_length
  have hfor1 := hforestPass S.graph pw (p ^ 3) D.ccStripInnerColumnLabels M_CI0 parts₁ 𝒜₁
  sep_step from () with hrep₁ hacyc₁ hdeg₁ hleaf₁ hfamLeaf₁ hmask₁Len hmask₁Set hcut₁Card hblk₁Card hhit₁
  -- 3. diffP(mCI0, mZ1, m2, n)
  wr_set M_Z₁ := flatLiftMask n (inducedOrigV S.graph M_CI0) mask
  have hMZ1_len : M_Z₁.length = n := flatLiftMask_length n _ _
  have hm2_init : Assn.free m2 n = Assn.list m2 (List.replicate n 0) := rfl
  sep_apply hm2_init
  sep_step from (M_CI0, M_Z₁, List.replicate n 0)
  wr_set M_2 := flatDiffMask n M_CI0 M_Z₁
  have hm2_eq : flatDiffMask M_CI0.length M_CI0 M_Z₁ = M_2 := by rw [hMlen]
  rw [hm2_eq]
  have hM2_len : M_2.length = n := flatDiffMask_length n M_CI0 M_Z₁
  -- 4. survMapP(blk1, colMap, pw)
  have hblk1_len : next.columns.length = pw := hrep₁.2.2.2.1
  have hcm_init : Assn.free colMap pw = Assn.list colMap (List.replicate pw 0) := rfl
  sep_apply hcm_init
  sep_step from (next.columns, List.replicate pw 0)
  rw [hblk1_len] at hwSub
  wr_set colMapL := flatSurvColMap pw next.columns
  have hcmL_eq : flatSurvColMap next.columns.length next.columns = colMapL := by rw [hblk1_len]
  rw [hcmL_eq]
  have hcmL_len : colMapL.length = pw := flatSurvColMap_length pw next.columns
  -- 5. remapP(origLab, colMap, remapLab, n)
  have hrm_init : Assn.free remapLab n = Assn.list remapLab (List.replicate n 0) := rfl
  sep_apply hrm_init
  have hOL_le : ∀ v < D.ccStripInnerColumnLabels.length, D.ccStripInnerColumnLabels.getD v 0 ≤ colMapL.length := by
    intro v hv; rw [hcmL_len]; exact D.ccStripInnerColumnLabels_le (D.ccStripInnerColumnLabels_length ▸ hv)
  sep_step from (D.ccStripInnerColumnLabels, colMapL, List.replicate n 0)
  have hrm_eq : flatRemapLabels D.ccStripInnerColumnLabels.length D.ccStripInnerColumnLabels colMapL =
      flatRemapLabels n D.ccStripInnerColumnLabels colMapL := by rw [hOL_len]
  rw [hrm_eq]
  have hhit₁' : ∀ (hpw2' : 2 ≤ pw) (a b : ℕ) (walk : H₁.adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < H₁.n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b → v ∉ unionFamily (flatConsecutiveFamily hpw2' (fun i : Fin pw =>
        flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i)))) →
      (∀ v ∈ walk.support, v ∉ next.forest.leaves ∪ next.forest.deg3Verts) →
      ∀ i j : Fin pw,
        D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD a 0) 0 = i.1 + 1 →
        D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD b 0) 0 = j.1 + 1 →
        SeqIndep i j → next.columns.getD i.1 0 ≠ 0 ∨ next.columns.getD j.1 0 ≠ 0 :=
    fun _ a b walk hwp hwl hsup hin hcut i j ha hb hind =>
      hhit₁ a b walk hwp hwl hsup hin hcut i j
        ((hlab1_val a (hsup a (SimpleGraph.Walk.start_mem_support walk))).trans ha)
        ((hlab1_val b (hsup b (SimpleGraph.Walk.end_mem_support walk))).trans hb) hind
  have hmid_pack : Assn.list origLab D.ccStripInnerColumnLabels * Assn.list blk1 next.columns *
      Assn.list mZ1 M_Z₁ * Assn.list m2 M_2 * Assn.list colMap colMapL *
      Assn.list remapLab (flatRemapLabels n D.ccStripInnerColumnLabels colMapL) =
      flatJeMidMem origLab blk1 mZ1 m2 colMap remapLab
        D.ccStripInnerColumnLabels next.columns M_Z₁ M_2 colMapL
        (flatRemapLabels n D.ccStripInnerColumnLabels colMapL) := rfl
  have hst1_post : CcFlatJeStage1Post ⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩
      next mask :=
    ⟨⟨hrep₁, fun _ => hleaf₁, hmask₁Len, hmask₁Set, hcut₁Card, hblk₁Card, hhit₁'⟩⟩
  sep_apply hmid_pack
  sep_run
  simp only [flatJumpElimStage1Cost, hMlen, hblk1_len, hOL_len, rLen, r0, n, m, pw]
  wr_omega

/-! ### Stage 2 spec and proof -/

structure CcFlatJumpElimStage2Input extends CcFlatJumpElimInput where
  next1 : FlatForestState (inducedGraph S.graph M_CI0) P.paths.length
  mask1 : List ℕ

/-- Bundled word-size fit conditions for Stage 2 (crosscap). -/
structure CcFlatJeStage2Fit (w : ℕ) (x : CcFlatJumpElimStage2Input)
    (g mci origLab blk1 mZ1 m2 colMap remapLab blk2 mZ2 mzOut m3 blkAll flags stOut pPass2 pPass3 : ℕ) : Prop where
  holds :
    let n := x.S.graph.n
    let m := x.S.graph.m
    let pw := x.P.paths.length
    let wSub := flatSurvCount x.next1.columns pw
    g + x.S.graph.encode.length < 2 ^ w ∧ mci + n < 2 ^ w ∧
    origLab + n < 2 ^ w ∧ blk1 + pw < 2 ^ w ∧ mZ1 + n < 2 ^ w ∧ m2 + n < 2 ^ w ∧
    colMap + pw < 2 ^ w ∧ remapLab + n < 2 ^ w ∧
    blk2 + wSub < 2 ^ w ∧ mZ2 + n < 2 ^ w ∧ mzOut + n < 2 ^ w ∧ m3 + n < 2 ^ w ∧
    blkAll + pw < 2 ^ w ∧ flags + 97 * x.p ^ 3 < 2 ^ w ∧ stOut + 97 * x.p ^ 3 < 2 ^ w ∧
    pPass2 + flatForestPassSpace n m < 2 ^ w ∧ pPass3 + flatPass3Space n m < 2 ^ w ∧
    pw + 1 < 2 ^ w ∧ 3 < 2 ^ w

def ccStripJumpElimStage2Spec (w : ℕ) : Spec CcFlatJumpElimStage2Input where
  pre := fun x args =>
    let n := x.S.graph.n
    let m := x.S.graph.m
    let pw := x.P.paths.length
    let M_Z₁ := flatLiftMask n (inducedOrigV x.S.graph x.M_CI0) x.mask1
    let M_2 := flatDiffMask n x.M_CI0 M_Z₁
    let colMapL := flatSurvColMap pw x.next1.columns
    let remapL := flatRemapLabels n x.D.ccStripInnerColumnLabels colMapL
    let wSub := flatSurvCount x.next1.columns pw
    ⨆ (g : ℕ) (mci : ℕ) (origLab : ℕ) (blk1 : ℕ) (mZ1 : ℕ) (m2 : ℕ) (colMap : ℕ) (remapLab : ℕ)
      (blk2 : ℕ) (mZ2 : ℕ) (mzOut : ℕ) (m3 : ℕ) (blkAll : ℕ) (flags : ℕ) (stOut : ℕ)
      (pPass2 : ℕ) (pPass3 : ℕ),
    ⌜args = [g, mci, origLab, blk1, mZ1, m2, colMap, remapLab, pw, wSub, x.w', 97 * x.p ^ 3,
        blk2, mZ2, mzOut, m3, blkAll, flags, stOut, pPass2, pPass3] ∧
      CcFlatJePre x.toCcFlatJumpElimInput ∧
      CcFlatJeStage1Post x.toCcFlatJumpElimInput x.next1 x.mask1 ∧
      CcFlatJeStage2Fit w x g mci origLab blk1 mZ1 m2 colMap remapLab blk2 mZ2 mzOut m3 blkAll flags stOut pPass2 pPass3⌝ *
      Assn.list g x.S.graph.encode * Assn.list mci x.M_CI0 *
      flatJeMidMem origLab blk1 mZ1 m2 colMap remapLab
        x.D.ccStripInnerColumnLabels x.next1.columns M_Z₁ M_2 colMapL remapL *
      Assn.free blk2 wSub * Assn.free mzOut n * Assn.free stOut (97 * x.p ^ 3) *
      flatJeStage2Free mZ2 m3 blkAll flags pPass2 pPass3 n m pw x.p
  post := fun x args ret =>
    let n := x.S.graph.n
    let m := x.S.graph.m
    let pw := x.P.paths.length
    let wSub := flatSurvCount x.next1.columns pw
    ⨆ (g : ℕ) (mci : ℕ) (origLab : ℕ) (blk1 : ℕ) (mZ1 : ℕ) (m2 : ℕ) (colMap : ℕ) (remapLab : ℕ)
      (blk2 : ℕ) (mZ2 : ℕ) (mzOut : ℕ) (m3 : ℕ) (blkAll : ℕ) (flags : ℕ) (stOut : ℕ)
      (pPass2 : ℕ) (pPass3 : ℕ)
      (M_Z : List ℕ) (starts : List ℕ) (𝒴 : Finset (Fin pw)),
    ⌜args = [g, mci, origLab, blk1, mZ1, m2, colMap, remapLab, pw, wSub, x.w', 97 * x.p ^ 3,
        blk2, mZ2, mzOut, m3, blkAll, flags, stOut, pPass2, pPass3] ∧
      ret = starts.length ∧
      CcFlatJeFinalPost x.toCcFlatJumpElimInput M_Z starts 𝒴⌝ *
      Assn.list g x.S.graph.encode * Assn.list mci x.M_CI0 *
      Assn.list mzOut M_Z *
      Assn.list stOut (starts ++ List.replicate (97 * x.p ^ 3 - starts.length) 0) *
      flatJeStage2Blk origLab blk1 mZ1 m2 colMap remapLab blk2 mZ2 m3 blkAll flags pPass2 pPass3
        n m pw wSub x.p

set_option maxHeartbeats 1200000 in
theorem ccStripJumpElimStage2_meets {w : ℕ} {prog : Program}
    {f forestPassP unionP diffP pass3P extractP : ℕ}
    (hp : prog.procs[f]? = some (flatJumpElimStage2 forestPassP unionP diffP pass3P extractP))
    (hforestPass : ∀ (G : Graph) (cols q : ℕ) (origLab M_U : List ℕ)
      (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)),
      Meets w prog forestPassP ((flatRunForestPassSpec w G cols q origLab M_U parts 𝒜).withCost fun _ _ =>
        flatForestPassCost q G.n G.m))
    (hunion : Meets w prog unionP ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hdiff : Meets w prog diffP ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hpass3 : ∀ G : Graph, Meets w prog pass3P ((flatRunPass3Spec w G).withCost fun x _ =>
      flatPass3Cost G.n G.m x.2.2.1.length))
    (hextract : Meets w prog extractP ((flatExtractCleanBlocksSpec w).withCost fun x _ =>
      (x.2.2.1 + x.2.2.2.1) * (30 * x.2.1 + 140) + 100)) :
    Meets w prog f ((ccStripJumpElimStage2Spec w).withCost fun x _ =>
      flatJumpElimStage2Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.w') := by
  sep_enter ⟨⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩, next1, mask1⟩ with
    hJePre hSt1Post hFit2
  have hJP := hJePre.holds; dsimp only at hJP
  have hSP := hSt1Post.holds; dsimp only at hSP
  have hF2 := hFit2.holds; dsimp only at hF2
  obtain ⟨hS, hCyl, hcc, hp5, hw'2, hps, horder, hnoKp, hMlen, hMCI0⟩ := hJP
  obtain ⟨hrep₁, hfamLeaf₁, hmask₁Len, hmask₁Set, hcut₁Card, hblk₁Card, hhit₁⟩ := hSP
  obtain ⟨hgfit, hmcifit, holfit, hblk1fit, hmz1fit, hm2fit, hcmfit, hrmfit,
    hblk2fit, hmz2fit, hmzfit, hm3fit, hblkAllfit, hflagsfit, hstfit, hp2fit, hp3fit, hpwfit, hw3⟩ := hF2
  wr_set r0 : Fin s := ⟨0, hs⟩
  wr_set n := S.graph.n
  wr_set m := S.graph.m
  let pw := P.paths.length
  wr_set M_Z₁ := flatLiftMask n (inducedOrigV S.graph M_CI0) mask1
  wr_set M_2 := flatDiffMask n M_CI0 M_Z₁
  wr_set colMapL := flatSurvColMap pw next1.columns
  wr_set remapL := flatRemapLabels n D.ccStripInnerColumnLabels colMapL
  wr_set w_sub := flatSurvCount next1.columns pw
  sep_apply (show flatJeMidMem origLab blk1 mZ1 m2 colMap remapLab
      D.ccStripInnerColumnLabels next1.columns M_Z₁ M_2 colMapL remapL =
      Assn.list origLab D.ccStripInnerColumnLabels * Assn.list blk1 next1.columns *
      Assn.list mZ1 M_Z₁ * Assn.list m2 M_2 * Assn.list colMap colMapL * Assn.list remapLab remapL from rfl)
  sep_apply (show flatJeStage2Free mZ2 m3 blkAll flags pPass2 pPass3 n m pw p =
      Assn.free mZ2 n * Assn.free m3 n * Assn.free blkAll pw * Assn.free flags (97 * p ^ 3) *
      Assn.free pPass2 (flatForestPassSpace n m) * Assn.free pPass3 (flatPass3Space n m) from rfl)
  have hGval : S.graph.IsValid := hS.1
  have hMZ1_len : M_Z₁.length = n := flatLiftMask_length n _ _
  have hM2_len : M_2.length = n := flatDiffMask_length n M_CI0 M_Z₁
  have hblk1_len : next1.columns.length = pw := hrep₁.2.2.2.1
  have hcmL_len : colMapL.length = pw := flatSurvColMap_length pw next1.columns
  have hremapL_len : remapL.length = n := flatRemapLabels_length n _ _
  have hOL_len : D.ccStripInnerColumnLabels.length = n := D.ccStripInnerColumnLabels_length
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_pos : 125 ≤ p ^ 3 := by wr_nlinarith
  have hpw_ge : 97 * p ^ 3 ≤ pw := by
    have : 97 * p ^ 3 * 1 ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
    dsimp only [pw]; wr_omega
  have hpw2 : 2 ≤ pw := by wr_omega
  have hblk1_c : ((Finset.univ : Finset (Fin pw)).filter fun j => next1.columns.getD j.1 0 ≠ 0).card < 12 * p ^ 3 :=
    hblk₁Card
  have hw_sub_sum := flatSurvCount_add_blocked next1.columns pw
  have hw_sub_le : w_sub ≤ pw := by wr_omega
  have hw_sub2 : 2 ≤ w_sub := by wr_omega
  have hGenc_len : S.graph.encode.length = 2 + (m + m) := by have := graph_encode_length S.graph; wr_omega
  have hGenc_pos : 0 < S.graph.encode.length := by wr_omega
  have hGenc_gt1 : 1 < S.graph.encode.length := by wr_omega
  have hG0 : S.graph.encode[0]'(by wr_omega) = n := rfl
  sep_step; rw [hG0] at hn_1; subst hn_1
  -- 1. Pass 2 forest pass on H₂ = inducedGraph S.graph M_2
  wr_set parts₁ : Fin pw → Finset ℕ := fun i => flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i)
  obtain ⟨f₁, hf₁_mono, hf₁_z, hf₁_map, hf₁_surj⟩ := flatSurvColMap_exists_strictMono pw next1.columns
  have hM2_sub : ∀ v < n, M_2.getD v 0 ≠ 0 →
      v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)).verts := by
    intro v hv h2
    exact (hMCI0 v hv).mp ((flatDiffMask_getD_ne_zero_iff n M_CI0 M_Z₁ hv).mp h2).1
  have hpart₁_disj : ∀ i j : Fin pw, i ≠ j →
      Disjoint (flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i))
               (flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts j)) := by
    classical
    intro i j hne; refine Finset.disjoint_left.mpr fun u hui huj => ?_
    exact (cc_ft_innerHVerts_disj_col D i j hne _ (Finset.mem_filter.mp hui).2).2
      (Finset.mem_filter.mp huj).2
  have hpart₁_sub : ∀ i : Fin pw, flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i) ⊆
      unionFamily (flatConsecutiveFamily hpw2 (fun j => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts j))) := by
    intro i u hu
    rw [flatConsecutiveFamily_union]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩
  have hkeep : ∀ k v, v < n → v ∈ D.innerHVerts (f₁ k) → M_2.getD v 0 ≠ 0 := by
    classical
    intro k v hv hvin
    rw [flatDiffMask_getD_ne_zero_iff n M_CI0 M_Z₁ hv]
    refine ⟨(hMCI0 v hv).mpr (cc_ft_innerHVerts_sub_CI0 D (f₁ k) v hvin), ?_⟩
    by_contra hmz1
    change (flatLiftMask n (inducedOrigV S.graph M_CI0) mask1).getD v 0 ≠ 0 at hmz1
    rw [flatLiftMask_getD_ne_zero_iff n (inducedOrigV S.graph M_CI0) mask1
      (fun i hi => (subOrigV_getD_lt_and_pred hi).1) hv] at hmz1
    rcases hmz1 with ⟨u, hu, hmu, huv⟩
    have hu_cut : u ∈ next1.forest.leaves ∪ next1.forest.deg3Verts := by
      have : u ∈ markSet mask1 := ⟨hmask₁Len.symm ▸ hu, hmu⟩
      rw [hmask₁Set] at this; exact Finset.mem_coe.mp this
    have hu_part : u ∈ parts₁ (f₁ k) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, huv ▸ hvin⟩
    have hdisj := flatForest_cut_disjoint_unblocked next1 _ _ hrep₁ hpart₁_disj hpart₁_sub
      (hfamLeaf₁ hpw2) (f₁ k) (hf₁_z k)
    exact Finset.disjoint_left.mp hdisj hu_part hu_cut
  wr_set H₂ := inducedGraph S.graph M_2
  wr_set lab2 := flatWriteMaskPrefix
    (fun i => remapL.getD ((inducedOrigV S.graph M_2).getD i 0) 0)
    (List.replicate H₂.n 0) H₂.n
  wr_set parts₂ : Fin w_sub → Finset ℕ := fun k => flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k))
  wr_set 𝒜₂ := flatConsecutiveFamily hw_sub2 (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))
  have hlab2_len : lab2.length = H₂.n := by simp [lab2, flatWriteMaskPrefix_length]
  have hlab2_val : ∀ u < H₂.n, lab2.getD u 0 =
      remapL.getD ((inducedOrigV S.graph M_2).getD u 0) 0 := fun u hu =>
    flatGatherLabels_getD remapL (inducedOrigV S.graph M_2)
      (List.replicate H₂.n 0) (by rw [List.length_replicate]; rfl) hu
  obtain ⟨hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10⟩ :=
    ccStripPass2_pre hS hCyl D hp5 hps hnoKp M_2 next1.columns lab2 hM2_sub hw_sub2
      rfl f₁ hf₁_mono hf₁_map hkeep hlab2_len hlab2_val
  have hfor2 := hforestPass S.graph w_sub (p ^ 3) remapL M_2 parts₂ 𝒜₂
  sep_step from () with hrep₂ hacyc₂ hdeg₂ hleaf₂ hfamLeaf₂ hmask₂Len hmask₂Set hcut₂Card hblk₂Card hhit₂
  -- 2. unionP(mZ1, mZ2, mzOut, n)
  wr_set M_Z₂ := flatLiftMask n (inducedOrigV S.graph M_2) mask
  have hMZ2_len : M_Z₂.length = n := flatLiftMask_length n _ _
  have hmz_init : Assn.free mzOut n = Assn.list mzOut (List.replicate n 0) := rfl
  sep_apply hmz_init
  sep_step from (M_Z₁, M_Z₂, List.replicate n 0)
  wr_set M_Z := flatUnionMask n M_Z₁ M_Z₂
  have hMZ_eq : flatUnionMask M_Z₁.length M_Z₁ M_Z₂ = M_Z := by rw [hMZ1_len]
  rw [hMZ_eq]
  have hMZ_len : M_Z.length = n := flatUnionMask_length n M_Z₁ M_Z₂
  -- 3. diffP(mCI0, mzOut, m3, n)
  have hm3_init : Assn.free m3 n = Assn.list m3 (List.replicate n 0) := rfl
  sep_apply hm3_init
  sep_step from (M_CI0, M_Z, List.replicate n 0)
  wr_set M_3 := flatDiffMask n M_CI0 M_Z
  have hM3_eq : flatDiffMask M_CI0.length M_CI0 M_Z = M_3 := by rw [hMlen]
  rw [hM3_eq]
  have hM3_len : M_3.length = n := flatDiffMask_length n M_CI0 M_Z
  -- 4. pass3P
  have hblk2_len : next.columns.length = w_sub := hrep₂.2.2.2.1
  have hcm_le2 : ∀ i < next1.columns.length, colMapL.getD i 0 ≤ next.columns.length := by
    intro i hi; rw [hblk2_len]; exact flatSurvColMap_le pw next1.columns (hblk1_len ▸ hi)
  have hOL_le1 : ∀ v < n, D.ccStripInnerColumnLabels.getD v 0 ≤ next1.columns.length := fun v hv => by
    rw [hblk1_len]; exact D.ccStripInnerColumnLabels_le hv
  have hpass3G := hpass3 S.graph
  sep_step from (M_3, D.ccStripInnerColumnLabels, next1.columns, next.columns, colMapL) with
    _ hCO₃ hblkAll_len hblkAll_iff
  -- Apply `ccStripJumpElim_post`
  wr_set H₃ := inducedGraph S.graph M_3
  wr_set lab3 := flatWriteMaskPrefix
    (fun i => D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_3).getD i 0) 0)
    (List.replicate H₃.n 0) H₃.n
  have hlab3_len : lab3.length = H₃.n := by simp [lab3, flatWriteMaskPrefix_length]
  have hlab3_val : ∀ u < H₃.n, lab3.getD u 0 =
      D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_3).getD u 0) 0 := fun u hu =>
    flatGatherLabels_getD D.ccStripInnerColumnLabels (inducedOrigV S.graph M_3)
      (List.replicate H₃.n 0) (by rw [List.length_replicate]; rfl) hu
  have hblkAll_fin : ∀ i : Fin pw, blockedAll.getD i.1 0 ≠ 0 ↔
      next1.columns.getD i.1 0 ≠ 0 ∨
      (∃ k : Fin w_sub, f₁ k = i ∧ next.columns.getD k.1 0 ≠ 0) ∨
      (∃ c < numComp,
        (∃ u < H₃.n, lab3.getD u 0 ≠ 0 ∧ next1.columns.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c) ∧
        (∃ x ∈ N_comp c, lab3.getD x 0 = i.1 + 1)) := by
    intro i
    rw [hblkAll_iff i.1 (hblk1_len.symm ▸ i.2)]
    constructor
    · rintro (h1 | ⟨hcm_nz, hk2⟩ | h3)
      · exact Or.inl h1
      · have hle : colMapL.getD i.1 0 ≤ w_sub := flatSurvColMap_le pw next1.columns i.2
        let k : Fin w_sub := ⟨colMapL.getD i.1 0 - 1, by wr_omega⟩
        have hik : i = f₁ k := (hf₁_map i k).mp (by dsimp only [k, colMapL] at hcm_nz ⊢; wr_omega)
        exact Or.inr (Or.inl ⟨k, hik.symm, hk2⟩)
      · exact Or.inr (Or.inr h3)
    · rintro (h1 | ⟨k, rfl, hk2⟩ | h3)
      · exact Or.inl h1
      · have hcm_eq : colMapL.getD (f₁ k).1 0 = k.1 + 1 := (hf₁_map (f₁ k) k).mpr rfl
        exact Or.inr (Or.inl ⟨by wr_omega, by rw [hcm_eq]; simpa using hk2⟩)
      · exact Or.inr (Or.inr h3)
  have hhit₂' : ∀ (a b : ℕ) (walk : H₂.adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < H₂.n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b → v ∉ unionFamily 𝒜₂) →
      (∀ v ∈ walk.support, v ∉ next.forest.leaves ∪ next.forest.deg3Verts) →
      ∀ k₁ k₂ : Fin w_sub,
        remapL.getD ((inducedOrigV S.graph M_2).getD a 0) 0 = k₁.1 + 1 →
        remapL.getD ((inducedOrigV S.graph M_2).getD b 0) 0 = k₂.1 + 1 →
        SeqIndep k₁ k₂ → next.columns.getD k₁.1 0 ≠ 0 ∨ next.columns.getD k₂.1 0 ≠ 0 :=
    fun a b walk hwp hwl hsup hin hcut k₁ k₂ ha hb hind =>
      hhit₂ a b walk hwp hwl hsup hin hcut k₁ k₂
        ((hlab2_val a (hsup a (SimpleGraph.Walk.start_mem_support walk))).trans ha)
        ((hlab2_val b (hsup b (SimpleGraph.Walk.end_mem_support walk))).trans hb) hind
  obtain ⟨hZcard, hYcard, hZ_CI0, hH_noZ, hpO_noZ, hno_jumps⟩ :=
    ccStripJumpElim_post hS hCyl D hp5 hpw_ge M_CI0 hMCI0
      next1 mask1 hrep₁ (hfamLeaf₁ hpw2) hmask₁Len hmask₁Set hcut₁Card hblk₁Card (hhit₁ hpw2)
      M_Z₁ rfl M_2 rfl w_sub rfl f₁ hf₁_mono hf₁_z hf₁_map hf₁_surj
      next mask hrep₂ hleaf₂ hmask₂Len hmask₂Set hcut₂Card hblk₂Card hhit₂'
      M_Z₂ rfl M_Z rfl M_3 rfl lab3 hlab3_len hlab3_val
      numComp L_comp N_comp hCO₃ blockedAll hblkAll_fin
  -- 5. extractP
  let 𝒴 : Finset (Fin pw) := Finset.univ.filter fun i => blockedAll.getD i.1 0 ≠ 0
  let Ynat : Finset ℕ := (Finset.range pw).filter fun i => blockedAll.getD i 0 ≠ 0
  have hYnat_card : Ynat.card ≤ 96 * p ^ 3 := by
    have hsub : Ynat ⊆ 𝒴.image Fin.val := by
      intro x hx
      obtain ⟨hxr, hxnz⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_range.mp hxr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxnz⟩, rfl⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : 𝒴.card < 96 * p ^ 3 := hYcard
    wr_omega
  have hflags_init : Assn.free flags (97 * p ^ 3) = Assn.list flags (List.replicate (97 * p ^ 3) 0) := rfl
  have hst_init : Assn.free stOut (97 * p ^ 3) = Assn.list stOut (List.replicate (97 * p ^ 3) 0) := rfl
  sep_apply hflags_init
  sep_apply hst_init
  have hnumBlk_eq : 96 * p ^ 3 + p ^ 3 = 97 * p ^ 3 := by wr_omega
  have h97_ord : (96 * p ^ 3 + p ^ 3) * (w' + 40) ≤ blockedAll.length := by
    have h97 : (96 * p ^ 3 + p ^ 3) * (w' + 40) = 97 * p ^ 3 * (w' + 40) := by ring
    rw [hblkAll_len, hblk1_len]; wr_omega
  have hYnat_iff : ∀ i < blockedAll.length, blockedAll.getD i 0 ≠ 0 ↔ i ∈ Ynat := fun i hi => by
    simp only [Ynat, Finset.mem_filter, Finset.mem_range]
    have hlt : i < pw := (hblkAll_len.trans hblk1_len) ▸ hi
    exact ⟨fun h => ⟨hlt, h⟩, fun h => h.2⟩
  have hw'40_fit : w' + 40 < 2 ^ w := by
    have : 1 * (w' + 40) ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  sep_step from (blockedAll, w' + 40, 96 * p ^ 3, p ^ 3, Ynat,
    List.replicate (97 * p ^ 3) 0, List.replicate (97 * p ^ 3) 0) with _ hcnt_ge
  wr_set flagsL := flatBlockFlags blockedAll (w' + 40) (96 * p ^ 3 + p ^ 3)
  wr_set startsL := flatCleanStartsPrefix flagsL (w' + 40) (96 * p ^ 3 + p ^ 3)
  have hstarts_le : startsL.length ≤ 97 * p ^ 3 := by
    rw [show startsL = flatCleanStartsPrefix flagsL (w' + 40) (96 * p ^ 3 + p ^ 3) from rfl,
      flatCleanStartsPrefix_eq, List.length_map]
    have := List.length_filter_le (p := fun j => flagsL.getD j 0 != 0) (List.range (96 * p ^ 3 + p ^ 3))
    rw [List.length_range] at this; wr_omega
  have hdrop_rep : (List.replicate (97 * p ^ 3) 0).drop startsL.length =
      List.replicate (97 * p ^ 3 - startsL.length) 0 := List.drop_replicate
  rw [hcnt]
  rw [hdrop_rep]
  have hst_hi : ∀ k : Fin (p ^ 3), startsL.getD k.1 0 + (w' + 40) ≤ pw := fun k => by
    have hk : k.1 < startsL.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hk]
    exact (hblkAll_len.trans hblk1_len) ▸ flatCleanStarts_bound h97_ord (List.getElem_mem hk)
  have hst_sep : ∀ k₁ k₂ : Fin (p ^ 3), k₁ < k₂ → startsL.getD k₁.1 0 + (w' + 40) ≤ startsL.getD k₂.1 0 := by
    intro k₁ k₂ hlt
    have hk1 : k₁.1 < startsL.length := by wr_omega
    have hk2 : k₂.1 < startsL.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2]
    exact List.pairwise_iff_getElem.mp (flatCleanStarts_order blockedAll (w' + 40) (96 * p ^ 3 + p ^ 3))
      k₁.1 k₂.1 hk1 hk2 hlt
  have hst_clean : ∀ (k : Fin (p ^ 3)) (d : ℕ), d < w' + 40 →
      ∀ hlt : startsL.getD k.1 0 + d < pw, (⟨startsL.getD k.1 0 + d, hlt⟩ : Fin pw) ∉ 𝒴 := by
    intro k d hd hlt hmem
    have hk : k.1 < startsL.length := by wr_omega
    obtain ⟨_, _, _, hclean⟩ := flatCleanStarts_mem (List.getElem_mem hk)
    have hz := hclean d hd
    rw [← List.getD_eq_getElem _ 0 hk] at hz
    exact (Finset.mem_filter.mp hmem).2 hz
  have hblks : Assn.list origLab D.ccStripInnerColumnLabels * Assn.list blk1 next1.columns *
      Assn.list mZ1 M_Z₁ * Assn.list m2 M_2 * Assn.list colMap colMapL * Assn.list remapLab remapL *
      Assn.list blk2 next.columns * Assn.list mZ2 M_Z₂ * Assn.list m3 M_3 *
      Assn.list blkAll blockedAll * Assn.list flags flagsL *
      Assn.block pPass2 (flatForestPassSpace n m) * Assn.block pPass3 (flatPass3Space n m) ≤
      flatJeStage2Blk origLab blk1 mZ1 m2 colMap remapLab blk2 mZ2 m3 blkAll flags pPass2 pPass3
        n m pw w_sub p :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.list_le_block D.ccStripInnerColumnLabels_length) (Assn.list_le_block hblk1_len))
        (Assn.list_le_block hMZ1_len)) (Assn.list_le_block hM2_len))
        (Assn.list_le_block hcmL_len)) (Assn.list_le_block hremapL_len))
        (Assn.list_le_block hblk2_len)) (Assn.list_le_block hMZ2_len)) (Assn.list_le_block hM3_len))
        (Assn.list_le_block (hblkAll_len.trans hblk1_len)))
        (Assn.list_le_block (by simp [flagsL, flatBlockFlags]; wr_omega))) le_rfl) le_rfl
  have hfin_post : CcFlatJeFinalPost ⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩
      M_Z startsL 𝒴 :=
    ⟨⟨by wr_omega, hstarts_le, hMZ_len, hZcard, hYcard, hZ_CI0, hH_noZ, hpO_noZ, hno_jumps,
      hst_hi, hst_sep, hst_clean⟩⟩
  sep_apply hblks
  sep_run
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of g (Assn.le_iSup_of mci (Assn.le_iSup_of origLab (Assn.le_iSup_of blk1
      (Assn.le_iSup_of mZ1 (Assn.le_iSup_of m2 (Assn.le_iSup_of colMap (Assn.le_iSup_of remapLab
        (Assn.le_iSup_of blk2 (Assn.le_iSup_of mZ2 (Assn.le_iSup_of mzOut (Assn.le_iSup_of m3
          (Assn.le_iSup_of blkAll (Assn.le_iSup_of flags (Assn.le_iSup_of stOut
            (Assn.le_iSup_of pPass2 (Assn.le_iSup_of pPass3
              (Assn.le_iSup_of M_Z (Assn.le_iSup_of startsL (Assn.le_iSup_of 𝒴 le_rfl)))))))))))))))))))) le_rfl)
  rw [Assn.pure_of_holds ⟨rfl, rfl, hfin_post⟩, one_mul]
  have hnum_ex : (96 * p ^ 3 + p ^ 3) * (30 * (w' + 40) + 140) + 100 ≤
      97 * p ^ 3 * (30 * (w' + 40) + 200) := by
    have : (96 * p ^ 3 + p ^ 3) * (30 * (w' + 40) + 140) + 60 * (97 * p ^ 3) =
        97 * p ^ 3 * (30 * (w' + 40) + 200) := by ring
    wr_omega
  refine je_drop_cred ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]; dsimp only [n, m, pw]; ac_rfl
  · simp only [flatJumpElimStage2Cost, hMlen, hMZ1_len, hblk1_len, n, m, pw]; wr_omega

end

end MinorDecomp.Wall
