module

public import MinorDecomp.Wall.StripCutsAlgoSubstrip
public import MinorDecomp.Wall.StripCutsAlgoMath
public import MinorDecomp.Wall.FlatTransAlgoStripTestProg
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Drawn substrip emission and guard-block scanning for Lemma 10.6 (`lem:strip-cuts`)

This file implements and verifies two linear-time procedures building directly on
`stripExtractSubstrip`, `stripCheckMasksOverlap`, and `flatDrawStripSoc`:

1. `stripEmitDrawnSubstrip`: extracts `(XQ, YQ, M_V, M_E)` for a guaranteed-isolated,
   guaranteed-flat slice `[lo .. hi)` of `tx` in `deleteVertsSociety S Z`, calls
   `flatDrawStripSoc` (`Disk`), and packs the result into `flatBlockHitOut` (holding the drawn
   vortex-free disk rendition of the strip lifted back to `S.graph`).
2. `stripScanGuardBlocks`: scans all `zCnt + 1` consecutive blocks `[b * nTarget .. (b + 1) * nTarget)`
   of `Qall_orig`, calling `stripExtractSubstrip` + `stripCheckMasksOverlap` against the guard
   vertex mask `M_G`, and fills `blkHit[0 .. zCnt]` (`0` iff block `b` avoids all guards).

Both procedures are bundled in `stripEmitCoreMod` (prefix `"sc_em_"`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-! ## 0. Small separation-logic helpers -/

private lemma em_free_split (a n m : ℕ) :
    Assn.free a (n + m) = Assn.free a n * Assn.free (a + n) m := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma em_block_split (a n m : ℕ) :
    Assn.block a (n + m) = Assn.block a n * Assn.block (a + n) m :=
  Assn.block_add a n m

private lemma em_block_merge {a n b m : ℕ} (h : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma em_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block List.length_replicate

private lemma em_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  have : Assn.list a [v] ≤ Assn.block a 1 := Assn.list_le_block rfl
  simpa [Assn.list_cons, Assn.list_nil] using this

private lemma em_graph_encode_len (G : Graph) : G.encode.length = 2 + (G.m + G.m) := by
  have hflat : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun p => [p.1, p.2]).length = ps.length + ps.length := by
    intro ps; induction ps with
    | nil => simp
    | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; wr_omega
  unfold Graph.encode Graph.m encPairs
  simp only [List.length_cons, hflat]; wr_omega

/-! ## 1. `stripEmitDrawnSubstrip` -/

/-- Linear time budget for `stripEmitDrawnSubstrip`. -/
def stripEmitDrawnCost (C_disk n m sLen txLen : ℕ) : ℕ :=
  stripExtractCost n m sLen txLen + flatDrawStripSocCost C_disk n m sLen sLen + 200

/-- Extract `(XQ, YQ, M_V, M_E)` for isolated flat slice `[lo .. hi)` into `outBuf` and draw its
vortex-free disk rendition via `drawP`, returning `newHp`. -/
wram_def stripEmitDrawnSubstrip (extractP drawP : ℕ)
    (g, o, nb, sLen, xp, xLen, yp, yLen, tx, lo, hi, zp, outBuf, extWs, drawWs, curHp) {
  n := mem[g]
  m := mem[g + 1]
  lensOut := outBuf
  hdr := outBuf + 2
  xqOut := outBuf + 8
  yqOut := xqOut + sLen
  mvOut := yqOut + sLen
  meOut := mvOut + n
  ovOut := meOut + m
  oeOut := ovOut + n
  unused := extractP(g, o, nb, xp, xLen, yp, yLen, tx, lo, hi, zp, xqOut, yqOut, lensOut, mvOut, meOut, extWs)
  xqLen := mem[outBuf]
  yqLen := mem[outBuf + 1]
  newHp := drawP(g, mvOut, meOut, xqOut, xqLen, yqOut, yqLen, ovOut, oeOut, hdr, drawWs, curHp)
  return newHp
}

structure EmitSubstripInput extends SubstripExtractInput where
  rem : ℕ

structure EmitSubstripPre (x : EmitSubstripInput) : Prop where
  holds :
    let SZ := deleteVertsSociety x.S x.Z
    let Q_orig : Transaction := ⟨(x.P.paths.drop x.lo).take (x.hi - x.lo)⟩
    let Q := canonicalLiftTx x.S.graph x.Z Q_orig
    let Plo := x.P.paths.getD x.lo ⟨[], []⟩
    let Phi := x.P.paths.getD (x.hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    SubstripExtractPre x.toSubstripExtractInput ∧
    x.sLen = x.S.sites.length ∧
    (XQ ++ YQ).Nodup ∧
    IsFlatTransaction SZ Q XQ YQ

structure EmitSubstripFit (w C_disk : ℕ) (x : EmitSubstripInput)
    (g o nb xp yp tx zp outBuf extWs drawWs hp : ℕ) : Prop where
  holds :
    g + x.S.graph.encode.length < 2 ^ w ∧
    o + x.S.graph.n + 1 < 2 ^ w ∧
    nb + (x.S.graph.m + x.S.graph.m) < 2 ^ w ∧
    xp + x.X.length < 2 ^ w ∧ yp + x.Y.length < 2 ^ w ∧
    tx + x.P.encode.length < 2 ^ w ∧ zp + x.S.graph.n < 2 ^ w ∧
    outBuf + flatBlockOutSpace x.S.graph.n x.S.graph.m x.sLen < 2 ^ w ∧
    extWs + stripExtractSpace x.S.graph.n x.S.graph.m < 2 ^ w ∧
    drawWs + flatDrawStripSocSpace x.S.graph.n x.S.graph.m x.sLen x.sLen < 2 ^ w ∧
    hp + C_disk * (x.S.graph.n + x.S.graph.m + x.sLen + 1) + x.rem < 2 ^ w ∧ 1 < 2 ^ w

def stripEmitDrawnSubstripSpec (w C_disk : ℕ) : Spec EmitSubstripInput where
  pre := fun x args =>
    let n := x.S.graph.n
    let m := x.S.graph.m
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (zp : ℕ)
      (outBuf : ℕ) (extWs : ℕ) (drawWs : ℕ) (hp : ℕ),
    ⌜args = [g, o, nb, x.sLen, xp, x.X.length, yp, x.Y.length, tx, x.lo, x.hi, zp,
        outBuf, extWs, drawWs, hp] ∧
      EmitSubstripPre x ∧
      EmitSubstripFit w C_disk x g o nb xp yp tx zp outBuf extWs drawWs hp⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb n (incNbrList x.S.graph) *
      Assn.list xp x.X * Assn.list yp x.Y * Assn.list tx x.P.encode * Assn.list zp x.M_Z *
      Assn.block outBuf (flatBlockOutSpace n m x.sLen) *
      Assn.block extWs (stripExtractSpace n m) *
      Assn.free drawWs (flatDrawStripSocSpace n m x.sLen x.sLen) *
      Assn.free hp (C_disk * (n + m + x.sLen + 1) + x.rem)
  post := fun x args ret =>
    let n := x.S.graph.n
    let m := x.S.graph.m
    let Q_orig : Transaction := ⟨(x.P.paths.drop x.lo).take (x.hi - x.lo)⟩
    let Q := canonicalLiftTx x.S.graph x.Z Q_orig
    let Plo := x.P.paths.getD x.lo ⟨[], []⟩
    let Phi := x.P.paths.getD (x.hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (zp : ℕ)
      (outBuf : ℕ) (extWs : ℕ) (drawWs : ℕ) (hp : ℕ),
    ⌜args = [g, o, nb, x.sLen, xp, x.X.length, yp, x.Y.length, tx, x.lo, x.hi, zp,
        outBuf, extWs, drawWs, hp] ∧
      ret ≤ hp + C_disk * (n + m + x.sLen + 1)⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb n (incNbrList x.S.graph) *
      Assn.list xp x.X * Assn.list yp x.Y * Assn.list tx x.P.encode * Assn.list zp x.M_Z *
      flatBlockHitOut outBuf ret x.S x.Z Q XQ YQ *
      Assn.block extWs (stripExtractSpace n m) *
      Assn.block drawWs (flatDrawStripSocSpace n m x.sLen x.sLen) *
      Assn.free ret x.rem

private lemma em_outBuf_split (outBuf n m sLen : ℕ) :
    Assn.block outBuf (flatBlockOutSpace n m sLen) =
      Assn.block outBuf 2 *
      Assn.block (outBuf + 2) 6 *
      Assn.block (outBuf + 8) sLen *
      Assn.block (outBuf + 8 + sLen) sLen *
      Assn.block (outBuf + 8 + sLen + sLen) n *
      Assn.block (outBuf + 8 + sLen + sLen + n) m *
      Assn.block (outBuf + 8 + sLen + sLen + n + m) n *
      Assn.block (outBuf + 8 + sLen + sLen + n + m + n) m := by
  have hsp : flatBlockOutSpace n m sLen = 2 + 6 + sLen + sLen + n + m + n + m := by
    simp only [flatBlockOutSpace]; wr_omega
  rw [hsp, em_block_split, em_block_split, em_block_split, em_block_split,
      em_block_split, em_block_split, em_block_split]
  simp only [← Nat.add_assoc]

set_option maxHeartbeats 1200000 in
theorem stripEmitDrawnSubstrip_meets {w C_disk : ℕ} {prog : Program} {f extractP drawP : ℕ}
    (hp : prog.procs[f]? = some (stripEmitDrawnSubstrip extractP drawP))
    (hext : Meets w prog extractP ((stripExtractSubstripSpec w).withCost fun x _ =>
      stripExtractCost x.S.graph.n x.S.graph.m x.sLen x.P.encode.length))
    (hdraw : Meets w prog drawP ((flatDrawStripSocSpec w C_disk).withCost fun x _ =>
      flatDrawStripSocCost C_disk x.G.n x.G.m x.XQ.length x.YQ.length)) :
    Meets w prog f ((stripEmitDrawnSubstripSpec w C_disk).withCost fun x _ =>
      stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length) := by
  sep_enter ⟨⟨S, Z, X, Y, P, lo, hi, M_Z, sLen⟩, rem⟩ with hPre hFit
  obtain ⟨hExtPre, hsLen_eq, hXYnd, hFlat⟩ := hPre.holds
  dsimp only at hsLen_eq
  obtain ⟨hgfit, hofit, hnbfit, hxpfit, hypfit, htxfit, hzpfit, houtfit, hextfit, hdrawfit, hhpfit, hw⟩ := hFit.holds
  dsimp only at hgfit hofit hnbfit hxpfit hypfit htxfit hzpfit houtfit hextfit hdrawfit hhpfit hw
  let n := S.graph.n
  let m := S.graph.m
  let SZ := deleteVertsSociety S Z
  let Q_orig : Transaction := ⟨(P.paths.drop lo).take (hi - lo)⟩
  let Q := canonicalLiftTx S.graph Z Q_orig
  let Plo := P.paths.getD lo ⟨[], []⟩
  let Phi := P.paths.getD (hi - 1) ⟨[], []⟩
  let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
  let YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
  have hS : S.IsValid := hExtPre.holds.1
  have hPl : IsPlanarWithSegments SZ Q XQ YQ := hExtPre.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXle : X.length ≤ sLen := hExtPre.holds.2.2.2.2.2.2.1
  have hYle : Y.length ≤ sLen := hExtPre.holds.2.2.2.2.2.2.2.1
  have hXQ_le : XQ.length ≤ sLen := le_trans (subSlice_sublist X _ _).length_le hXle
  have hYQ_le : YQ.length ≤ sLen := le_trans (subSlice_sublist Y _ _).length_le hYle
  have hGenc_len : S.graph.encode.length = 2 + (m + m) := em_graph_encode_len S.graph
  have hG0 : S.graph.encode[0]'(by wr_omega) = n := rfl
  have hG1 : S.graph.encode[1]'(by wr_omega) = m := rfl
  have houtfit' : outBuf + (8 + 2 * sLen + 2 * n + 2 * m) < 2 ^ w := by
    simpa [flatBlockOutSpace, n, m] using houtfit
  -- Read `n, m` and compute pointers inside `outBuf`
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step; rw [hG1] at hm_1; subst hm_1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply em_outBuf_split outBuf n m sLen
  have h1 : outBuf + 8 + sLen = yqOut := by wr_omega
  have h3 : yqOut + sLen + n = meOut := by wr_omega
  have h5 : meOut + m + n = oeOut := by wr_omega
  have hExtFit : SubstripExtractFit w ⟨S, Z, X, Y, P, lo, hi, M_Z, sLen⟩
      g o nb xp yp tx zp (outBuf + 8) yqOut outBuf (yqOut + sLen) meOut extWs := by
    refine ⟨⟨hgfit, hofit, hnbfit, hxpfit, hypfit, htxfit, hzpfit, ?_, ?_, ?_, ?_, ?_, hextfit, hw⟩⟩ <;>
      (dsimp only [n, m] at houtfit' ⊢; wr_omega)
  rw [h1, h3, h5]
  -- 1. `extractP`
  sep_step from ⟨S, Z, X, Y, P, lo, hi, M_Z, sLen⟩ with hExtPost
  clear hext
  obtain ⟨hMVlen, hMElen, hMViff, hMEiff, hclosed, hXYin⟩ := hExtPost.holds
  -- 2. Read `xqLen`, `yqLen`
  sep_step -- xqLen := mem[outBuf]
  sep_step -- yqLen := mem[outBuf + 1]
  -- 3. Prepare `drawWs` and `curHp` for `drawP`
  let S_st := stripRenumberedSociety S.graph M_V M_E XQ YQ
  have hSst_sz : S_st.size ≤ n + m + sLen := by
    have hV : S_st.graph.n ≤ n := subOrigV_length_le n (markPred M_V)
    have hE : S_st.graph.m ≤ m := by
      change (maskSubGraph S.graph M_V M_E).m ≤ m; rw [maskSubGraph_m]; exact maskOrigE_length_le S.graph M_E
    simp only [Society.size, Graph.size]; wr_omega
  have hdraw_sp_le : flatDrawStripSocSpace n m XQ.length YQ.length ≤ flatDrawStripSocSpace n m sLen sLen := by
    simp only [flatDrawStripSocSpace]; wr_omega
  have hdraw_sp_eq : flatDrawStripSocSpace n m sLen sLen =
      flatDrawStripSocSpace n m XQ.length YQ.length +
      (flatDrawStripSocSpace n m sLen sLen - flatDrawStripSocSpace n m XQ.length YQ.length) := by wr_omega
  sep_apply (congrArg (Assn.free drawWs) hdraw_sp_eq)
  sep_apply em_free_split drawWs (flatDrawStripSocSpace n m XQ.length YQ.length) _
  let remHp := (C_disk * (n + m + sLen + 1) - C_disk * (S_st.size + 1)) + rem
  have hhp_le_c : C_disk * (S_st.size + 1) ≤ C_disk * (n + m + sLen + 1) :=
    Nat.mul_le_mul_left C_disk (by wr_omega)
  have hhp_eq : C_disk * (n + m + sLen + 1) + rem = C_disk * (S_st.size + 1) + remHp := by
    dsimp only [remHp]; wr_omega
  sep_apply (congrArg (Assn.free hp_1) hhp_eq)
  have hdraw_fit' : drawWs + flatDrawStripSocSpace n m XQ.length YQ.length < 2 ^ w := by
    dsimp only [n, m] at hdrawfit hdraw_sp_le ⊢; wr_omega
  have hhp_fit' : hp_1 + C_disk * (S_st.size + 1) + remHp < 2 ^ w := by
    dsimp only [remHp, n, m] at hhpfit hhp_le_c ⊢; wr_omega
  sep_step from (⟨S.graph, M_V, M_E, XQ, YQ, remHp⟩ : DrawStripInput) with _ _ hret_le hflag_iff hres_spec
  clear hdraw
  -- Since `Q` is flat, `S_st.HasOrdinaryRendition`, so `res = some R_st` and `diskFlag res = 1`!
  have hOrd : S_st.HasOrdinaryRendition :=
    (stripRenumberedSociety_iff_flat hS hPl hMViff hMEiff).2.2.mpr hFlat
  have hflag1 : diskFlag res = 1 := hflag_iff.mpr hOrd
  cases res with
  | none => simp [diskFlag] at hflag1
  | some R_st =>
    simp only [diskFlag, diskWords] at hres_spec ⊢
    obtain ⟨hRst_r, hRst_ord, hLift_r, hLift_ord⟩ := hres_spec
    have hMV_set : Wram.markSet M_V = (stripSubgraph SZ Q XQ YQ).verts := by
      ext v; unfold Wram.markSet; simp only [Set.mem_ofPred_eq, hMVlen]
      constructor
      · rintro ⟨hv, hnz⟩; exact (hMViff v hv).mp hnz
      · intro hvSt
        have hvlt : v < n := (stripSubgraph_isSubgraphOf (deleteVertsSociety_isValid hS Z) hPl).1 v hvSt
        exact ⟨hvlt, (hMViff v hvlt).mpr hvSt⟩
    rw [hMV_set] at hLift_r
    -- Collapse `drawWs` tail
    have hdraw_back : Assn.block drawWs (flatDrawStripSocSpace n m XQ.length YQ.length) *
        Assn.free (drawWs + flatDrawStripSocSpace n m XQ.length YQ.length)
          (flatDrawStripSocSpace n m sLen sLen - flatDrawStripSocSpace n m XQ.length YQ.length) ≤
        Assn.block drawWs (flatDrawStripSocSpace n m sLen sLen) := by
      calc _ ≤ Assn.block drawWs (flatDrawStripSocSpace n m XQ.length YQ.length) *
            Assn.block (drawWs + flatDrawStripSocSpace n m XQ.length YQ.length)
              (flatDrawStripSocSpace n m sLen sLen - flatDrawStripSocSpace n m XQ.length YQ.length) :=
          Assn.mul_le_mul_of_le le_rfl (em_free_le_block _ _)
        _ = Assn.block drawWs (flatDrawStripSocSpace n m sLen sLen) := by
          rw [em_block_merge rfl]; congr 1; wr_omega
    sep_apply hdraw_back
    -- Split `Assn.free newHp remHp` into `Assn.free newHp rem * Assn.free (newHp + rem) (...)`
    have hfree_sp : Assn.free newHp remHp =
        Assn.free newHp rem *
        Assn.free (newHp + rem) (C_disk * (n + m + sLen + 1) - C_disk * (S_st.size + 1)) := by
      dsimp only [remHp]; rw [Nat.add_comm, em_free_split]
    sep_apply hfree_sp
    -- Pack `flatBlockHitOut`
    wr_set origV := subOrigV n (markPred M_V)
    wr_set origE := maskOrigE S.graph M_E
    have hHitPack :
        (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) *
        (outBuf + 2 ↦ 1) * (outBuf + 2 + 1 ↦ origV.length) * (outBuf + 2 + 2 ↦ origE.length) *
        (outBuf + 2 + 3 ↦ rPtr) * (outBuf + 2 + 4 ↦ R_st.encode.length) * (outBuf + 2 + 5 ↦ newHp) *
        Assn.list (outBuf + 8) XQ * Assn.block (outBuf + 8 + XQ.length) (sLen - XQ.length) *
        Assn.list yqOut YQ * Assn.block (yqOut + YQ.length) (sLen - YQ.length) *
        Assn.list (yqOut + sLen) M_V * Assn.list meOut M_E *
        Assn.list (meOut + m) origV * Assn.block (meOut + m + origV.length) (n - origV.length) *
        Assn.list oeOut origE * Assn.block (oeOut + origE.length) (m - origE.length) *
        Assn.list rPtr R_st.encode ≤
        flatBlockHitOut outBuf newHp S Z Q XQ YQ := by
      dsimp only [flatBlockHitOut]
      refine le_trans ?_ (Assn.le_iSup_of M_V (Assn.le_iSup_of M_E (Assn.le_iSup_of R_st (Assn.le_iSup_of rPtr le_rfl))))
      rw [Assn.pure_of_holds ⟨hMVlen, hMElen, hMViff, hMEiff, hRst_r, hRst_ord, hLift_r, hLift_ord⟩, one_mul]
      have ha1 : outBuf + 2 + 1 = outBuf + 3 := by wr_omega
      have ha2 : outBuf + 2 + 2 = outBuf + 4 := by wr_omega
      have ha3 : outBuf + 2 + 3 = outBuf + 5 := by wr_omega
      have ha4 : outBuf + 2 + 4 = outBuf + 6 := by wr_omega
      have ha5 : outBuf + 2 + 5 = outBuf + 7 := by wr_omega
      have hb1 : yqOut = outBuf + 8 + S.sites.length := by wr_omega
      have hb2 : yqOut + sLen = outBuf + 8 + 2 * S.sites.length := by wr_omega
      have hb3 : meOut = outBuf + 8 + 2 * S.sites.length + n := by wr_omega
      have hb4 : meOut + m = outBuf + 8 + 2 * S.sites.length + n + m := by wr_omega
      have hb5 : oeOut = outBuf + 8 + 2 * S.sites.length + 2 * n + m := by wr_omega
      rw [ha1, ha2, ha3, ha4, ha5, hb2, hb4, hb1, hb3, hb5, hsLen_eq]
    sep_apply hHitPack
    sep_run
    all_goals first
      | (dsimp only [S_st, n, m] at hhp_le_c hret_le ⊢; wr_omega)
      | (have h1 : C_disk * (S.graph.n + S.graph.m + XQ.length + YQ.length + 1) ≤
            C_disk * (S.graph.n + S.graph.m + sLen + sLen + 1) :=
           Nat.mul_le_mul_left C_disk (by wr_omega)
         dsimp only [stripEmitDrawnCost, flatDrawStripSocCost, n, m, XQ, YQ, Plo, Phi] at h1 hXQ_le hYQ_le ⊢
         wr_omega)
  exact hS.1

/-! ## 2. `stripScanGuardBlocks` (for `stripCutsSingle`) -/

/-- Scratch buffer size for `stripScanGuardBlocks`: `2 * sLen + 2 + n + m` words. -/
def stripScanOutSpace (n m sLen : ℕ) : ℕ :=
  2 * sLen + 2 + n + m

/-- Time budget for `stripScanGuardBlocks`: `(zCnt + 1)` blocks of substrip extraction + overlap. -/
def stripScanBlocksCost (zCnt n m sLen txLen : ℕ) : ℕ :=
  (zCnt + 1) * (stripExtractCost n m sLen txLen + 60 * n + 140) + 120

/-- Scan all `zCnt + 1` blocks `[b * nTarget .. (b + 1) * nTarget)` of `qall`, writing
`blkHit[b] := 1` iff the strip of block `b` meets `mG`, else `0`. -/
wram_def stripScanGuardBlocks (extractP overlapP : ℕ)
    (g, o, nb, sLen, xp, xLen, yp, yLen, qall, zp, mG, blkHit, nTarget, zCnt, scrOut, extWs) {
  n := mem[g]
  m := mem[g + 1]
  xqTmp := scrOut
  yqTmp := xqTmp + sLen
  lensTmp := yqTmp + sLen
  mvTmp := lensTmp + 2
  meTmp := mvTmp + n
  lo := 0
  hi := 0
  h := 0
  for b in 0 .. zCnt + 1 {
    lo := b * nTarget
    hi := lo + nTarget
    unused := extractP(g, o, nb, xp, xLen, yp, yLen, qall, lo, hi, zp, xqTmp, yqTmp, lensTmp, mvTmp, meTmp, extWs)
    h := overlapP(mvTmp, mG, n)
    mem[blkHit + b] := h
  }
  return 0
}

structure ScanGuardBlocksInput where
  S : Society
  Z : Finset ℕ
  Xall : List ℕ
  Yall : List ℕ
  Qall_orig : Transaction
  M_Z : List ℕ
  M_G : List ℕ
  nTarget : ℕ
  zCnt : ℕ
  sLen : ℕ

structure ScanGuardBlocksPre (x : ScanGuardBlocksInput) : Prop where
  holds :
    let SZ := deleteVertsSociety x.S x.Z
    x.S.IsValid ∧
    (∀ z ∈ x.Z, z ∉ x.S.sites) ∧
    x.M_Z.length = x.S.graph.n ∧ Wram.markSet x.M_Z = (x.Z : Set ℕ) ∧
    x.M_G.length = x.S.graph.n ∧
    x.Xall.Nodup ∧ x.Yall.Nodup ∧ x.Xall.length ≤ x.sLen ∧ x.Yall.length ≤ x.sLen ∧
    (∀ v ∈ x.Xall, v < x.S.graph.n) ∧ (∀ v ∈ x.Yall, v < x.S.graph.n) ∧
    2 ≤ x.nTarget ∧
    (x.zCnt + 1) * x.nTarget ≤ x.Qall_orig.paths.length ∧
    (∀ q ∈ x.Qall_orig.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < x.S.graph.n ∧ v ∉ x.Z) ∧
      (∀ e ∈ q.edges, e < x.S.graph.m) ∧
      q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m}) ∧
    (∀ i : Fin x.Qall_orig.paths.length, x.Qall_orig.paths[i].first ∈ x.Xall ∧ x.Qall_orig.paths[i].last ∈ x.Yall) ∧
    StrictMono (fun i : Fin x.Qall_orig.paths.length => x.Xall.idxOf x.Qall_orig.paths[i].first) ∧
    StrictAnti (fun i : Fin x.Qall_orig.paths.length => x.Yall.idxOf x.Qall_orig.paths[i].last) ∧
    IsPlanarWithSegments SZ (canonicalLiftTx x.S.graph x.Z x.Qall_orig) x.Xall x.Yall ∧
    IsIsolatedTransaction SZ (canonicalLiftTx x.S.graph x.Z x.Qall_orig) x.Xall x.Yall ∧
    IsFlatTransaction SZ (canonicalLiftTx x.S.graph x.Z x.Qall_orig) x.Xall x.Yall

structure ScanGuardBlocksFit (w : ℕ) (x : ScanGuardBlocksInput)
    (g o nb xp yp qall zp mg blkHit scrOut extWs : ℕ) : Prop where
  holds :
    g + x.S.graph.encode.length < 2 ^ w ∧
    o + x.S.graph.n + 1 < 2 ^ w ∧
    nb + (x.S.graph.m + x.S.graph.m) < 2 ^ w ∧
    xp + x.Xall.length < 2 ^ w ∧ yp + x.Yall.length < 2 ^ w ∧
    qall + x.Qall_orig.encode.length < 2 ^ w ∧
    zp + x.S.graph.n < 2 ^ w ∧ mg + x.S.graph.n < 2 ^ w ∧
    blkHit + (x.zCnt + 1) < 2 ^ w ∧
    scrOut + stripScanOutSpace x.S.graph.n x.S.graph.m x.sLen < 2 ^ w ∧
    extWs + stripExtractSpace x.S.graph.n x.S.graph.m < 2 ^ w ∧
    x.Qall_orig.paths.length + 1 < 2 ^ w ∧ x.zCnt + 1 < 2 ^ w ∧ 1 < 2 ^ w

structure ScanGuardBlocksPost (x : ScanGuardBlocksInput) (marks : List ℕ) : Prop where
  holds :
    let SZ := deleteVertsSociety x.S x.Z
    marks.length = x.zCnt + 1 ∧
    ∀ b < x.zCnt + 1,
      let lo := b * x.nTarget
      let hi := lo + x.nTarget
      let Qb_orig : Transaction := ⟨(x.Qall_orig.paths.drop lo).take (hi - lo)⟩
      let Qb := canonicalLiftTx x.S.graph x.Z Qb_orig
      let Plo := x.Qall_orig.paths.getD lo ⟨[], []⟩
      let Phi := x.Qall_orig.paths.getD (hi - 1) ⟨[], []⟩
      let Xb := subSlice x.Xall (x.Xall.idxOf Plo.first) (x.Xall.idxOf Phi.first)
      let Yb := subSlice x.Yall (x.Yall.idxOf Phi.last) (x.Yall.idxOf Plo.last)
      marks.getD b 0 = 0 ↔ ∀ v < x.S.graph.n, v ∈ (stripSubgraph SZ Qb Xb Yb).verts → x.M_G.getD v 0 = 0

def stripScanGuardBlocksSpec (w : ℕ) : Spec ScanGuardBlocksInput where
  pre := fun x args =>
    let n := x.S.graph.n
    let m := x.S.graph.m
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (xp : ℕ) (yp : ℕ) (qall : ℕ) (zp : ℕ) (mg : ℕ)
      (blkHit : ℕ) (scrOut : ℕ) (extWs : ℕ),
    ⌜args = [g, o, nb, x.sLen, xp, x.Xall.length, yp, x.Yall.length, qall, zp, mg,
        blkHit, x.nTarget, x.zCnt, scrOut, extWs] ∧
      ScanGuardBlocksPre x ∧
      ScanGuardBlocksFit w x g o nb xp yp qall zp mg blkHit scrOut extWs⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb n (incNbrList x.S.graph) *
      Assn.list xp x.Xall * Assn.list yp x.Yall * Assn.list qall x.Qall_orig.encode *
      Assn.list zp x.M_Z * Assn.list mg x.M_G *
      Assn.block blkHit (x.zCnt + 1) *
      Assn.block scrOut (stripScanOutSpace n m x.sLen) *
      Assn.block extWs (stripExtractSpace n m)
  post := fun x args ret =>
    let n := x.S.graph.n
    let m := x.S.graph.m
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (xp : ℕ) (yp : ℕ) (qall : ℕ) (zp : ℕ) (mg : ℕ)
      (blkHit : ℕ) (scrOut : ℕ) (extWs : ℕ) (marks : List ℕ),
    ⌜args = [g, o, nb, x.sLen, xp, x.Xall.length, yp, x.Yall.length, qall, zp, mg,
        blkHit, x.nTarget, x.zCnt, scrOut, extWs] ∧ ret = 0 ∧
      ScanGuardBlocksPost x marks⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb n (incNbrList x.S.graph) *
      Assn.list xp x.Xall * Assn.list yp x.Yall * Assn.list qall x.Qall_orig.encode *
      Assn.list zp x.M_Z * Assn.list mg x.M_G *
      Assn.list blkHit marks *
      Assn.block scrOut (stripScanOutSpace n m x.sLen) *
      Assn.block extWs (stripExtractSpace n m)

private lemma em_scrOut_split (scrOut n m sLen : ℕ) :
    Assn.block scrOut (stripScanOutSpace n m sLen) =
      Assn.block scrOut sLen *
      Assn.block (scrOut + sLen) sLen *
      Assn.block (scrOut + sLen + sLen) 2 *
      Assn.block (scrOut + sLen + sLen + 2) n *
      Assn.block (scrOut + sLen + sLen + 2 + n) m := by
  have hsp : stripScanOutSpace n m sLen = sLen + sLen + 2 + n + m := by
    simp only [stripScanOutSpace]; wr_omega
  rw [hsp, em_block_split, em_block_split, em_block_split, em_block_split]
  simp only [← Nat.add_assoc]

private lemma em_scrOut_collapse (scrOut n m sLen : ℕ) {XQ YQ M_V M_E : List ℕ}
    (hXQ : XQ.length ≤ sLen) (hYQ : YQ.length ≤ sLen) (hMV : M_V.length = n) (hME : M_E.length = m) :
    Assn.list scrOut XQ * Assn.block (scrOut + XQ.length) (sLen - XQ.length) *
      Assn.list (scrOut + sLen) YQ * Assn.block (scrOut + sLen + YQ.length) (sLen - YQ.length) *
      (scrOut + sLen + sLen ↦ XQ.length) * (scrOut + sLen + sLen + 1 ↦ YQ.length) *
      Assn.list (scrOut + sLen + sLen + 2) M_V *
      Assn.list (scrOut + sLen + sLen + 2 + n) M_E ≤
      Assn.block scrOut (stripScanOutSpace n m sLen) := by
  have h1 : Assn.list scrOut XQ * Assn.block (scrOut + XQ.length) (sLen - XQ.length) ≤ Assn.block scrOut sLen := by
    calc _ ≤ Assn.block scrOut XQ.length * Assn.block (scrOut + XQ.length) (sLen - XQ.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = Assn.block scrOut sLen := by rw [em_block_merge rfl]; congr 1; wr_omega
  have h2 : Assn.list (scrOut + sLen) YQ * Assn.block (scrOut + sLen + YQ.length) (sLen - YQ.length) ≤
      Assn.block (scrOut + sLen) sLen := by
    calc _ ≤ Assn.block (scrOut + sLen) YQ.length * Assn.block (scrOut + sLen + YQ.length) (sLen - YQ.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = Assn.block (scrOut + sLen) sLen := by rw [em_block_merge rfl]; congr 1; wr_omega
  have h3 : (scrOut + sLen + sLen ↦ XQ.length) * (scrOut + sLen + sLen + 1 ↦ YQ.length) ≤
      Assn.block (scrOut + sLen + sLen) 2 := by
    calc _ ≤ Assn.block (scrOut + sLen + sLen) 1 * Assn.block (scrOut + sLen + sLen + 1) 1 :=
          Assn.mul_le_mul_of_le (em_pt_le_block _ _) (em_pt_le_block _ _)
      _ = Assn.block (scrOut + sLen + sLen) 2 := em_block_merge rfl
  have hre : Assn.list scrOut XQ * Assn.block (scrOut + XQ.length) (sLen - XQ.length) *
      Assn.list (scrOut + sLen) YQ * Assn.block (scrOut + sLen + YQ.length) (sLen - YQ.length) *
      (scrOut + sLen + sLen ↦ XQ.length) * (scrOut + sLen + sLen + 1 ↦ YQ.length) *
      Assn.list (scrOut + sLen + sLen + 2) M_V *
      Assn.list (scrOut + sLen + sLen + 2 + n) M_E =
      (Assn.list scrOut XQ * Assn.block (scrOut + XQ.length) (sLen - XQ.length)) *
      (Assn.list (scrOut + sLen) YQ * Assn.block (scrOut + sLen + YQ.length) (sLen - YQ.length)) *
      ((scrOut + sLen + sLen ↦ XQ.length) * (scrOut + sLen + sLen + 1 ↦ YQ.length)) *
      Assn.list (scrOut + sLen + sLen + 2) M_V *
      Assn.list (scrOut + sLen + sLen + 2 + n) M_E := by ac_rfl
  rw [hre]
  calc _ ≤ Assn.block scrOut sLen * Assn.block (scrOut + sLen) sLen *
        Assn.block (scrOut + sLen + sLen) 2 * Assn.block (scrOut + sLen + sLen + 2) n *
        Assn.block (scrOut + sLen + sLen + 2 + n) m :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        h1 h2) h3) (Assn.list_le_block hMV)) (Assn.list_le_block hME)
    _ = Assn.block scrOut (stripScanOutSpace n m sLen) := (em_scrOut_split scrOut n m sLen).symm

/-- Pure helper: every block `b < x.zCnt + 1` satisfies `SubstripExtractPre`. -/
private lemma em_block_extract_pre {x : ScanGuardBlocksInput} (hPre : ScanGuardBlocksPre x)
    {b : ℕ} (hb : b < x.zCnt + 1) :
    SubstripExtractPre ⟨x.S, x.Z, x.Xall, x.Yall, x.Qall_orig,
      b * x.nTarget, b * x.nTarget + x.nTarget, x.M_Z, x.sLen⟩ := by
  obtain ⟨hS, hZsites, hMZlen, hMZset, _, hXnd, hYnd, hXle, hYle, hXlt, hYlt, hn2, hQlen,
    hQprops, hends, hmonoX, hantiY, hPl, hIso, hFlat⟩ := hPre.holds
  have hbn_le : b * x.nTarget + x.nTarget ≤ x.Qall_orig.paths.length := by
    have h1 : (b + 1) * x.nTarget ≤ (x.zCnt + 1) * x.nTarget := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : b * x.nTarget + x.nTarget = (b + 1) * x.nTarget := by ring
    wr_omega
  let idx : Fin x.nTarget → Fin x.Qall_orig.paths.length := fun i =>
    ⟨b * x.nTarget + i.1, by have := i.2; wr_omega⟩
  have hidx : StrictMono idx := fun i j hij => Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; wr_omega)
  have hsub := sc_extract_substrip_oriented hS hPl hIso hFlat hends hmonoX hantiY hn2 idx hidx
  have hQeq : (⟨(x.Qall_orig.paths.drop (b * x.nTarget)).take (b * x.nTarget + x.nTarget - b * x.nTarget)⟩ : Transaction) =
      ⟨List.ofFn fun i : Fin x.nTarget => x.Qall_orig.paths[idx i]⟩ := by
    congr 1; simp only [Nat.add_sub_cancel_left]
    refine List.ext_getElem (by simp; wr_omega) fun i hi1 hi2 => ?_
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, Fin.getElem_fin, idx]
  have hPlo : x.Qall_orig.paths.getD (b * x.nTarget) ⟨[], []⟩ = x.Qall_orig.paths[idx ⟨0, by wr_omega⟩] := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [idx]
  have hPhi : x.Qall_orig.paths.getD (b * x.nTarget + x.nTarget - 1) ⟨[], []⟩ = x.Qall_orig.paths[idx ⟨x.nTarget - 1, by wr_omega⟩] := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp only [idx, Fin.getElem_fin]; congr 1; wr_omega
  have hsublist : ((x.Qall_orig.paths.drop (b * x.nTarget)).take (b * x.nTarget + x.nTarget - b * x.nTarget)).Sublist
      x.Qall_orig.paths := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  refine ⟨⟨hS, hZsites, hMZlen, hMZset, hXnd, hYnd, hXle, hYle, hXlt, hYlt, by dsimp only; wr_omega, hbn_le,
    fun q hq => let h := hQprops q hq; ⟨h.1, fun v hv => (h.2.1 v hv).1, h.2.2.1⟩,
    hPlo ▸ hsub.2.2.2.1, hPhi ▸ hsub.2.2.2.2.1, hPlo ▸ hPhi ▸ le_of_lt hsub.2.2.2.2.2.1,
    hPhi ▸ hsub.2.2.2.2.2.2.1, hPlo ▸ hsub.2.2.2.2.2.2.2.1, hPlo ▸ hPhi ▸ le_of_lt hsub.2.2.2.2.2.2.2.2.1,
    fun q hq v hv => ((hQprops q (hsublist.subset hq)).2.1 v hv).2,
    fun q hq => (hQprops q (hsublist.subset hq)).2.2.2,
    ?_, ?_⟩⟩
  · rw [hQeq, hPlo, hPhi]; exact hsub.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hQeq, hPlo, hPhi]; exact hsub.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 1200000 in
theorem stripScanGuardBlocks_meets {w : ℕ} {prog : Program} {f extractP overlapP : ℕ}
    (hp : prog.procs[f]? = some (stripScanGuardBlocks extractP overlapP))
    (hext : Meets w prog extractP ((stripExtractSubstripSpec w).withCost fun x _ =>
      stripExtractCost x.S.graph.n x.S.graph.m x.sLen x.P.encode.length))
    (hovl : Meets w prog overlapP ((stripCheckMasksOverlapSpec w).withCost fun x _ => 60 * x.1.length + 30)) :
    Meets w prog f ((stripScanGuardBlocksSpec w).withCost fun x _ =>
      stripScanBlocksCost x.zCnt x.S.graph.n x.S.graph.m x.sLen x.Qall_orig.encode.length) := by
  sep_enter ⟨S, Z, Xall, Yall, Qall_orig, M_Z, M_G, nTarget, zCnt, sLen⟩ with hPre hFit
  obtain ⟨hgfit, hofit, hnbfit, hxpfit, hypfit, hqfit, hzpfit, hmgfit, hbhfit, hscrfit, hextfit,
    hpwfit, hzfit, hw⟩ := hFit.holds
  dsimp only at hgfit hofit hnbfit hxpfit hypfit hqfit hzpfit hmgfit hbhfit hscrfit hextfit hpwfit hzfit hw
  let n := S.graph.n
  let m := S.graph.m
  let SZ := deleteVertsSociety S Z
  have hMGlen : M_G.length = n := hPre.holds.2.2.2.2.1
  have hXle : Xall.length ≤ sLen := hPre.holds.2.2.2.2.2.2.2.1
  have hYle : Yall.length ≤ sLen := hPre.holds.2.2.2.2.2.2.2.2.1
  have hn2 : 2 ≤ nTarget := hPre.holds.2.2.2.2.2.2.2.2.2.2.2.1
  have hQlen : (zCnt + 1) * nTarget ≤ Qall_orig.paths.length := hPre.holds.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGenc_len : S.graph.encode.length = 2 + (m + m) := em_graph_encode_len S.graph
  have hG0 : S.graph.encode[0]'(by wr_omega) = n := rfl
  have hG1 : S.graph.encode[1]'(by wr_omega) = m := rfl
  have hscrfit' : scrOut + (2 * sLen + 2 + n + m) < 2 ^ w := by simpa [stripScanOutSpace, n, m] using hscrfit
  sep_apply (show Assn.block blkHit (zCnt + 1) =
      ⨆ oldBH : List ℕ, ⌜oldBH.length = zCnt + 1⌝ * Assn.list blkHit oldBH from rfl)
  -- Read `n, m` and set scratch pointers + loop temporaries
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step; rw [hG1] at hm_1; subst hm_1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  let stepC := stripExtractCost n m sLen Qall_orig.encode.length + 60 * n + 120
  let loopInvP (b : ℕ) (marks : List ℕ) : Prop :=
    b ≤ zCnt + 1 ∧ marks.length = zCnt + 1 ∧
    ∀ j < b,
      let lo := j * nTarget
      let hi := lo + nTarget
      let Qj_orig : Transaction := ⟨(Qall_orig.paths.drop lo).take (hi - lo)⟩
      let Qj := canonicalLiftTx S.graph Z Qj_orig
      let Plo := Qall_orig.paths.getD lo ⟨[], []⟩
      let Phi := Qall_orig.paths.getD (hi - 1) ⟨[], []⟩
      let Xj := subSlice Xall (Xall.idxOf Plo.first) (Xall.idxOf Phi.first)
      let Yj := subSlice Yall (Yall.idxOf Phi.last) (Yall.idxOf Plo.last)
      marks.getD j 0 = 0 ↔ ∀ v < n, v ∈ (stripSubgraph SZ Qj Xj Yj).verts → M_G.getD v 0 = 0
  sep_for (fun b (st : List ℕ × ℕ × ℕ × ℕ) =>
    ⟨[g, o, nb, sLen, xp, Xall.length, yp, Yall.length, qall, zp, mg, blkHit, nTarget, zCnt,
        scrOut, extWs, n, m, scrOut, scrOut + sLen, lensTmp, lensTmp + 2, meTmp, st.2.1, st.2.2.1, st.2.2.2, b, 0],
      loopInvP b st.1,
      (zCnt + 1 - b) * stepC + 20,
      [Assn.list g S.graph.encode, Assn.adj o nb n (incNbrList S.graph),
       Assn.list xp Xall, Assn.list yp Yall, Assn.list qall Qall_orig.encode,
       Assn.list zp M_Z, Assn.list mg M_G, Assn.list blkHit st.1,
       Assn.block scrOut (stripScanOutSpace n m sLen),
       Assn.block extWs (stripExtractSpace n m)]⟩) with ⟨marks, lo_t, hi_t, h_t⟩
  · obtain ⟨hb_le, hmlen, hprev⟩ := hinv
    have hbn_le : b * nTarget + nTarget ≤ Qall_orig.paths.length := by
      have h1 : (b + 1) * nTarget ≤ (zCnt + 1) * nTarget := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : b * nTarget + nTarget = (b + 1) * nTarget := by ring
      wr_omega
    have hlo_fit : b * nTarget < 2 ^ w := by wr_omega
    have hhi_fit : b * nTarget + nTarget < 2 ^ w := by wr_omega
    have hrem_eq : zCnt + 1 - b = 1 + (zCnt + 1 - (b + 1)) := by wr_omega
    have hstep_cost : (zCnt + 1 - b) * stepC = stepC + (zCnt + 1 - (b + 1)) * stepC := by
      rw [hrem_eq, Nat.add_mul, one_mul]
    sep_step -- lo := b * nTarget
    sep_step -- hi := lo + nTarget
    sep_apply em_scrOut_split scrOut n m sLen
    have he1 : scrOut + sLen + sLen = lensTmp := by wr_omega
    have he3 : lensTmp + 2 + n = meTmp := by wr_omega
    rw [he1, he3]
    have hBlkPre := em_block_extract_pre hPre hhi
    have hBlkFit : SubstripExtractFit w ⟨S, Z, Xall, Yall, Qall_orig,
        b * nTarget, b * nTarget + nTarget, M_Z, sLen⟩
        g o nb xp yp qall zp scrOut (scrOut + sLen) lensTmp (lensTmp + 2) meTmp extWs := by
      refine ⟨⟨hgfit, hofit, hnbfit, hxpfit, hypfit, hqfit, hzpfit, ?_, ?_, ?_, ?_, ?_, hextfit, hw⟩⟩ <;>
        (dsimp only [n, m] at hscrfit' ⊢; wr_omega)
    sep_step from ⟨S, Z, Xall, Yall, Qall_orig, b * nTarget, b * nTarget + nTarget, M_Z, sLen⟩
      with _ hExtPost
    obtain ⟨hMVlen, hMElen, hMViff, _, _, _⟩ := hExtPost.holds
    have hMVlen' : M_V.length = n := hMVlen
    have hMV_MG : M_V.length = M_G.length := hMVlen'.trans hMGlen.symm
    sep_step from (M_V, M_G) with hh_1 hret01 hovl_iff -- h := overlapP(mvTmp, mG, n)
    subst hh_1
    -- Collapse `scrOut` back to `Assn.block scrOut (stripScanOutSpace n m sLen)` before final store
    let Plo := Qall_orig.paths.getD (b * nTarget) ⟨[], []⟩
    let Phi := Qall_orig.paths.getD (b * nTarget + nTarget - 1) ⟨[], []⟩
    let Xb := subSlice Xall (Xall.idxOf Plo.first) (Xall.idxOf Phi.first)
    let Yb := subSlice Yall (Yall.idxOf Phi.last) (Yall.idxOf Plo.last)
    have hXb_le : Xb.length ≤ sLen := le_trans (subSlice_sublist Xall _ _).length_le hXle
    have hYb_le : Yb.length ≤ sLen := le_trans (subSlice_sublist Yall _ _).length_le hYle
    have hcoll := em_scrOut_collapse scrOut n m sLen hXb_le hYb_le hMVlen hMElen
    rw [he1, he3] at hcoll
    sep_apply hcoll
    have hnext_inv : loopInvP (b + 1) (marks.set b (stripOverlapPrefix M_V M_G M_V.length)) := by
      refine ⟨by wr_omega, by simp [hmlen], fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · rw [List.getD_eq_getElem _ _ (by simp [hmlen]; wr_omega), List.getElem_set_ne (by wr_omega),
            ← List.getD_eq_getElem _ 0 (by wr_omega)]
        exact hprev j hlt
      · rw [List.getD_eq_getElem _ _ (by simp [hmlen]; wr_omega), List.getElem_set_self]
        constructor
        · intro h0 v hv hvSt
          by_contra hMGnz
          have hMVnz : M_V.getD v 0 ≠ 0 := (hMViff v hv).mpr hvSt
          have hv_mv : v < M_V.length := by dsimp only [n] at hMVlen ⊢; wr_omega
          have h1 : stripOverlapPrefix M_V M_G M_V.length = 1 := hovl_iff.mpr ⟨v, hv_mv, hMVnz, hMGnz⟩
          wr_omega
        · intro hall
          rcases hret01 with h0 | h1
          · exact h0
          · rcases hovl_iff.mp h1 with ⟨v, hv, hMVnz, hMGnz⟩
            have hv' : v < n := by dsimp only [n] at hMVlen ⊢; wr_omega
            exact absurd (hall v hv' ((hMViff v hv').mp hMVnz)) hMGnz
    sep_step -- mem[blkHit + b] := h
    have hz : ((zCnt + 1 : ℤ) - b) * stepC - ((zCnt + 1 : ℤ) - ((b : ℤ) + 1)) * stepC = stepC := by ring
    dsimp only [stepC, n, m] at hz hMVlen' ⊢
    rw [hMVlen']
    push_cast at hz ⊢
    wr_omega
  · obtain ⟨_, hmlen, hall⟩ := hinv
    have hPost : ScanGuardBlocksPost ⟨S, Z, Xall, Yall, Qall_orig, M_Z, M_G, nTarget, zCnt, sLen⟩ marks :=
      ⟨⟨hmlen, hall⟩⟩
    sep_run
  · dsimp only [stripScanBlocksCost, stepC, n, m]
    have h1 : (zCnt + 1) * (stripExtractCost S.graph.n S.graph.m sLen Qall_orig.encode.length +
          60 * S.graph.n + 120) + (zCnt + 1) * 11 ≤
        (zCnt + 1) * (stripExtractCost S.graph.n S.graph.m sLen Qall_orig.encode.length +
          60 * S.graph.n + 140) := by
      have ha : (zCnt + 1) * (stripExtractCost S.graph.n S.graph.m sLen Qall_orig.encode.length +
            60 * S.graph.n + 120) + (zCnt + 1) * 11 =
          (zCnt + 1) * (stripExtractCost S.graph.n S.graph.m sLen Qall_orig.encode.length +
            60 * S.graph.n + 131) := by ring
      have hb : (zCnt + 1) * (stripExtractCost S.graph.n S.graph.m sLen Qall_orig.encode.length +
            60 * S.graph.n + 131) ≤
          (zCnt + 1) * (stripExtractCost S.graph.n S.graph.m sLen Qall_orig.encode.length +
            60 * S.graph.n + 140) := Nat.mul_le_mul_left _ (by wr_omega)
      wr_omega
    have h1z : (((zCnt + 1) * (stripExtractCost S.graph.n S.graph.m sLen Qall_orig.encode.length +
          60 * S.graph.n + 120) + (zCnt + 1) * 11 : ℕ) : ℤ) ≤
        (((zCnt + 1) * (stripExtractCost S.graph.n S.graph.m sLen Qall_orig.encode.length +
          60 * S.graph.n + 140) : ℕ) : ℤ) := Nat.cast_le.mpr h1
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
    push_cast at h1z ⊢
    wr_omega
  · exact ⟨by wr_omega, by assumption, fun j hj => by wr_omega⟩

/-! ## 3. Bundled deterministic module `stripEmitCoreMod` -/

def stripEmitCoreMod : Module String :=
  ⟨[("sc_em_emit_drawn", fun idx => stripEmitDrawnSubstrip
      (idx "sc_ss_extract_substrip") (idx "flat_draw_strip_soc")),
    ("sc_em_scan_blocks", fun idx => stripScanGuardBlocks
      (idx "sc_ss_extract_substrip") (idx "sc_ss_check_overlap"))]⟩

theorem stripEmitCoreMod_deterministic :
    stripEmitCoreMod.NoRand ∧ stripEmitCoreMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [stripEmitCoreMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp [stripEmitDrawnSubstrip, Stmt.NoRand]
    · simp [stripScanGuardBlocks, forRange, forUp, Stmt.NoRand]
  · decide

theorem stripEmitCoreMod_meets {w C_disk : ℕ} {prog : Program} {idx : String → ℕ}
    (hpEmit : stripEmitCoreMod.Placed prog idx)
    (hpSS : stripSubstripCoreMod.Placed prog idx)
    (hpWram : wramGraphMod.Placed prog idx)
    (hpArr : arrayMod.Placed prog idx)
    (hdraw : Meets w prog (idx "flat_draw_strip_soc") ((flatDrawStripSocSpec w C_disk).withCost fun x _ =>
      flatDrawStripSocCost C_disk x.G.n x.G.m x.XQ.length x.YQ.length)) :
    Meets w prog (idx "sc_em_emit_drawn") ((stripEmitDrawnSubstripSpec w C_disk).withCost fun x _ =>
      stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length) ∧
    Meets w prog (idx "sc_em_scan_blocks") ((stripScanGuardBlocksSpec w).withCost fun x _ =>
      stripScanBlocksCost x.zCnt x.S.graph.n x.S.graph.m x.sLen x.Qall_orig.encode.length) := by
  have hss := stripSubstripCoreMod_meets (w := w) hpSS hpWram hpArr
  refine ⟨stripEmitDrawnSubstrip_meets
      (hpEmit.get (n := "sc_em_emit_drawn")
        (b := fun idx => stripEmitDrawnSubstrip (idx "sc_ss_extract_substrip") (idx "flat_draw_strip_soc"))
        (by first | mem_step | simp [stripEmitCoreMod])) hss.2.1 hdraw,
    stripScanGuardBlocks_meets
      (hpEmit.get (n := "sc_em_scan_blocks")
        (b := fun idx => stripScanGuardBlocks (idx "sc_ss_extract_substrip") (idx "sc_ss_check_overlap"))
        (by first | mem_step | simp [stripEmitCoreMod])) hss.2.1 hss.1⟩

end

end MinorDecomp.Wall
