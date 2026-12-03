module

public import MinorDecomp.Wall.StripCutsCrosscapFindBlock
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith

/-!
# Crosscap spec for `findFlatTransaction` and `flatTransCoreMod`

Proves that the existing Word-RAM procedure `findFlatTransaction` and core module
`flatTransCoreMod` (`FlatTransAlgoMain.lean`) satisfy the crosscap flat-transaction
specification `ccStripFlatTransSpec` when called with `sp := letterFlipSites S.sites X Y`
and `yp := Y.reverse`, with zero code duplication.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

private theorem ccFt_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private theorem ccFt_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block List.length_replicate

private theorem ccFt_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private theorem ccFt_block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private class CcFtPullFree (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.free a n :: Hs')

private instance (a n : ℕ) (Hs : List Assn) : CcFtPullFree a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

private instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : CcFtPullFree a n Hs Hs'] :
    CcFtPullFree a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

private theorem ccFt_pull_free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : CcFtPullFree a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

private lemma ccFt_incAssn_le_block (o : ℕ) (G : Graph) (hG : G.IsValid) :
    incAssn o (o + G.n + 1) (o + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [incAssn_eq_lists]
  have h1 : Assn.list o (offsets G.n (incNbrList G)) ≤ Assn.block o (G.n + 1) :=
    Assn.list_le_block (length_offsets G.n (incNbrList G))
  have h2 : Assn.list (o + G.n + 1) (targets G.n (incNbrList G)) ≤ Assn.block (o + G.n + 1) (G.m + G.m) :=
    Assn.list_le_block (length_targets_incNbrList hG)
  have h3 : Assn.list (o + G.n + 1 + (G.m + G.m)) (targets G.n (incEidList G)) ≤
      Assn.block (o + G.n + 1 + (G.m + G.m)) (G.m + G.m) :=
    Assn.list_le_block (length_targets_incEidList hG)
  calc _ ≤ Assn.block o (G.n + 1) * Assn.block (o + G.n + 1) (G.m + G.m) *
        Assn.block (o + G.n + 1 + (G.m + G.m)) (G.m + G.m) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3
    _ = Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
      rw [ccFt_block_merge (by wr_omega), ccFt_block_merge (by wr_omega)]

private lemma ccFt_valid_sites_le_n {S : Society} (hS : S.IsValid) : S.sites.length ≤ S.graph.n := by
  have hsub : S.sites.toFinset ⊆ Finset.range S.graph.n := fun v hv =>
    Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hS.2.1, Finset.card_range] at hcard
  exact hcard

private lemma ccFt_ws_split (ws n m sLen pw txLen r0Len p : ℕ) :
    let a1 := ws + txLen
    let a2 := a1 + 97 * p ^ 3
    let a3 := a2 + (n + 1 + (m + m) + (m + m))
    let a4 := a3 + 1
    let a5 := a4 + 4
    let a6 := a5 + flatJumpElimSpace n m pw r0Len p
    Assn.free ws (flatTransWorkSpace n m sLen pw txLen r0Len p) =
      Assn.free ws txLen * Assn.free a1 (97 * p ^ 3) *
      Assn.free a2 (n + 1 + (m + m) + (m + m)) *
      Assn.free a3 1 * Assn.free a4 4 *
      Assn.free a5 (flatJumpElimSpace n m pw r0Len p) *
      Assn.free a6 (flatBlockScratchSpace n m sLen) := by
  dsimp only
  have hsp : flatTransWorkSpace n m sLen pw txLen r0Len p =
      txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 +
        flatJumpElimSpace n m pw r0Len p + flatBlockScratchSpace n m sLen := by
    simp only [flatTransWorkSpace]
  rw [hsp, ccFt_free_split, ccFt_free_split, ccFt_free_split, ccFt_free_split, ccFt_free_split,
    ccFt_free_split]
  simp only [← Nat.add_assoc]

private lemma ccFt_ws_collapse (ws n m sLen pw txLen r0Len p : ℕ) :
    let a1 := ws + txLen
    let a2 := a1 + 97 * p ^ 3
    let a3 := a2 + (n + 1 + (m + m) + (m + m))
    let a4 := a3 + 1
    let a5 := a4 + 4
    let a6 := a5 + flatJumpElimSpace n m pw r0Len p
    Assn.block ws txLen * Assn.block a1 (97 * p ^ 3) *
      Assn.block a2 (n + 1 + (m + m) + (m + m)) *
      Assn.block a3 1 * Assn.block a4 4 *
      Assn.block a5 (flatJumpElimSpace n m pw r0Len p) *
      Assn.block a6 (flatBlockScratchSpace n m sLen) =
      Assn.block ws (flatTransWorkSpace n m sLen pw txLen r0Len p) := by
  dsimp only
  rw [ccFt_block_merge (by wr_omega), ccFt_block_merge (by wr_omega), ccFt_block_merge (by wr_omega),
    ccFt_block_merge (by wr_omega), ccFt_block_merge (by wr_omega), ccFt_block_merge (by wr_omega)]
  exact congrArg (Assn.block ws) (by simp only [flatTransWorkSpace])

private lemma ccFt_fg_le (C_disk p n m sLen txLen r0Len : ℕ)
    (hsum : n + m + sLen + txLen + 1 ≤ 2 * (n + m + txLen + r0Len + 1)) :
    flatFindGoodBlockCost C_disk p n m sLen txLen ≤
      2 * C_disk * p ^ 3 * (n + m + txLen + r0Len + 1) +
      9200 * p ^ 3 * (n + m + txLen + r0Len + 1) + 200 := by
  let B := n + m + txLen + r0Len + 1
  have hB : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  have ha : (C_disk + 4500) * (n + m + sLen + txLen + 1) ≤ (C_disk + 4500) * (2 * B) :=
    Nat.mul_le_mul_left _ hsum
  have hb : 100 ≤ 100 * (2 * B) := Nat.le_mul_of_pos_right 100 (Nat.mul_pos (by decide) hB)
  have hc : (C_disk + 4600) * (2 * B) = (C_disk + 4500) * (2 * B) + 100 * (2 * B) := by
    rw [show (4600 : ℕ) = 4500 + 100 by wr_omega, ← Nat.add_assoc, Nat.add_mul]
  have hab : (C_disk + 4500) * (n + m + sLen + txLen + 1) + 100 ≤ (C_disk + 4600) * (2 * B) := by
    rw [hc]; exact Nat.add_le_add ha hb
  have h1 : p ^ 3 * ((C_disk + 4500) * (n + m + sLen + txLen + 1) + 100) ≤
      p ^ 3 * ((C_disk + 4600) * (2 * B)) := Nat.mul_le_mul_left _ hab
  have h2 : p ^ 3 * ((C_disk + 4600) * (2 * B)) =
      2 * C_disk * p ^ 3 * B + 9200 * p ^ 3 * B := by
    rw [Nat.add_mul, Nat.mul_add]
    have h2a : p ^ 3 * (C_disk * (2 * B)) = 2 * C_disk * p ^ 3 * B := by ac_rfl
    have h2b : p ^ 3 * (4600 * (2 * B)) = 9200 * p ^ 3 * B := by
      have h46 : 4600 * 2 = 9200 := by wr_linarith
      calc p ^ 3 * (4600 * (2 * B))
          = p ^ 3 * ((4600 * 2) * B) := by rw [← Nat.mul_assoc 4600 2 B]
        _ = p ^ 3 * (9200 * B) := by rw [h46]
        _ = 9200 * p ^ 3 * B := by rw [← Nat.mul_assoc, Nat.mul_comm (p ^ 3) 9200]
    rw [h2a, h2b]
  dsimp only [flatFindGoodBlockCost, flatBlockTestCost]
  rw [← h2]
  exact Nat.add_le_add_right h1 200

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
The drawn vortex-free disk rendition is held in `flatBlockHitOut outBuf ret x.S Z Q XQ YQ.reverse`.
-/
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
  pre := fun x args =>
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let pw := x.P.paths.length
    let txLen := x.P.encode.length
    let r0Len := (x.C r0).verts.length
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (ws : ℕ) (hp : ℕ),
    ⌜args = [g, sp, sLen, xp, x.X.length, yp, x.Y.length, tx, txLen, r0Ptr, r0Len, mci,
        x.p, x.w', mzOut, qOut, outBuf, ws, hp] ∧
      CcFlatTransPre x ∧
      g + x.S.graph.encode.length < 2 ^ w ∧
      sp + sLen < 2 ^ w ∧ xp + x.X.length < 2 ^ w ∧ yp + x.Y.length < 2 ^ w ∧
      tx + txLen < 2 ^ w ∧ r0Ptr + r0Len < 2 ^ w ∧ mci + n < 2 ^ w ∧
      mzOut + n < 2 ^ w ∧ qOut + txLen < 2 ^ w ∧
      outBuf + flatBlockOutSpace n m sLen < 2 ^ w ∧
      ws + flatTransWorkSpace n m sLen pw txLen r0Len x.p < 2 ^ w ∧
      hp + flatTransHeapSlot C_disk n m sLen x.p + x.rem < 2 ^ w ∧
      pw + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list g x.S.graph.encode * Assn.list sp (letterFlipSites x.S.sites x.X x.Y) *
      Assn.list xp x.X * Assn.list yp x.Y.reverse * Assn.list tx x.P.encode *
      Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.free mzOut n * Assn.free qOut txLen *
      Assn.block outBuf (flatBlockOutSpace n m sLen) *
      Assn.free ws (flatTransWorkSpace n m sLen pw txLen r0Len x.p) *
      Assn.free hp (flatTransHeapSlot C_disk n m sLen x.p + x.rem)
  post := fun x args ret =>
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let pw := x.P.paths.length
    let txLen := x.P.encode.length
    let r0Len := (x.C r0).verts.length
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (ws : ℕ) (hp : ℕ)
      (M_Z : List ℕ) (Q_orig : Transaction) (XQ : List ℕ) (YQ : List ℕ),
    let Z : Finset ℕ := (Finset.range n).filter fun v => M_Z.getD v 0 ≠ 0
    let Q := canonicalLiftTx x.S.graph Z Q_orig
    ⌜args = [g, sp, sLen, xp, x.X.length, yp, x.Y.length, tx, txLen, r0Ptr, r0Len, mci,
        x.p, x.w', mzOut, qOut, outBuf, ws, hp] ∧
      CcFlatTransPost x M_Z Q_orig XQ YQ ∧
      ret ≤ hp + flatTransHeapSlot C_disk n m sLen x.p⌝ *
      Assn.list g x.S.graph.encode * Assn.list sp (letterFlipSites x.S.sites x.X x.Y) *
      Assn.list xp x.X * Assn.list yp x.Y.reverse * Assn.list tx x.P.encode *
      Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.list mzOut M_Z *
      Assn.list qOut Q_orig.encode *
      Assn.block (qOut + Q_orig.encode.length) (txLen - Q_orig.encode.length) *
      flatBlockHitOut outBuf ret x.S Z Q XQ YQ.reverse *
      Assn.block ws (flatTransWorkSpace n m sLen pw txLen r0Len x.p) *
      Assn.free ret x.rem

private structure CcBoxFtProcs (w C_disk : ℕ) (prog : Program)
    (copyP incBuildP jumpElimP findGoodP extractTxP : ℕ) : Prop where
  hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)
  hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m)
  hje : Meets w prog jumpElimP ((ccStripJumpElimCompactSpec w).withCost fun x _ =>
    flatJumpElimCost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
      (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length x.w')
  hfg : Meets w prog findGoodP ((ccStripFindGoodBlockSpec w C_disk).withCost fun x _ =>
    flatFindGoodBlockCost C_disk x.p x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length)
  hext : Meets w prog extractTxP ((flatExtractTxSliceSpec w).withCost fun x _ =>
    200 * x.1.encode.length + 200)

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
  have hc_lt : (x.p - 3) * (x.p - 4) / 2 < x.p ^ 3 := ccStrip_c_lt_p3 hp5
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
  have hXQ_nd : XQ.Nodup := ccStrip_subSlice_nodup hXnd _ _
  have hYQ_nd : YQ.Nodup := ccStrip_subSlice_nodup hYnd _ _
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
    rw [ccStrip_subSlice_idxOf_eq hXnd hX_ord_LR hX_hi_lt ha1 ha2 ha3,
        ccStrip_subSlice_idxOf_eq hXnd hX_ord_LR hX_hi_lt hb1 hb2 hb3]
    have hlt : x.X.idxOf Q_orig.paths[a].first < x.X.idxOf Q_orig.paths[b].first := by
      rw [hQorig_get a, hQorig_get b, x.D.hpO_first, x.D.hpO_first]
      exact hsmX (Fin.mk_lt_mk.mpr (by wr_omega))
    wr_omega
  have hmono_Y : StrictMono (fun i : Fin Q_orig.paths.length => YQ.idxOf Q_orig.paths[i].last) := by
    intro a b hab
    obtain ⟨ha1, ha2, ha3⟩ := hidx_Y a
    obtain ⟨hb1, hb2, hb3⟩ := hidx_Y b
    dsimp only [YQ]
    rw [ccStrip_subSlice_idxOf_eq hYnd hY_ord_LR hY_hi_lt ha1 ha2 ha3,
        ccStrip_subSlice_idxOf_eq hYnd hY_ord_LR hY_hi_lt hb1 hb2 hb3]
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

set_option maxHeartbeats 1600000 in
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
  have hbox : CcBoxFtProcs w C_disk prog copyP incBuildP jumpElimP findGoodP extractTxP :=
    ⟨hcopy, hinc, hje, hfg, hext⟩
  clear hcopy hinc hje hfg hext
  sep_enter ⟨⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩, rem⟩ with
    hPre hgfit hspfit hxpfit hypfit htxfit hr0fit hmcifit hmzfit hqoutfit houtfit hwsfit hhpfit hpwfit hw3
  obtain ⟨hS, hp5, hw'2, horder, hJePre⟩ := ccFlatTransPre_extract hPre
  dsimp only at hS hp5 hw'2 horder
  let r0 : Fin s := ⟨0, hs⟩
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let pw := P.paths.length
  let txLen := P.encode.length
  let r0Len := (C r0).verts.length
  let P_o : Transaction := ⟨List.ofFn D.pO⟩
  have hGval : S.graph.IsValid := hS.1
  have hsLen_le : sLen ≤ n := ccFt_valid_sites_le_n hS
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_pos : 125 ≤ p ^ 3 := by
    calc 125 = 5 * 5 * 5 := rfl
      _ ≤ p * p * p := Nat.mul_le_mul (Nat.mul_le_mul hp5 hp5) hp5
      _ = p ^ 3 := hp3_eq.symm
  have hpw_ge : 97 * p ^ 3 ≤ pw := by
    have : 97 * p ^ 3 * 1 ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
    dsimp only [pw]; wr_omega
  have hpw_le_tx : pw ≤ txLen := by have := tx_paths_length_le_encode P; wr_omega
  have hP_o_enc : P_o.encode.length = txLen := ccStrip_orientedTx_encode_length D
  have hP_o_len : P_o.paths.length = pw := List.length_ofFn
  have hwsfit' := hwsfit
  simp only [flatTransWorkSpace, flatJumpElimSpace, flatPrepSpace, flatForestPassSpace,
    flatPass3Space, flatBlockScratchSpace, flatBlockMasksSpace, flatIsoCheckSpace] at hwsfit'
  clear hwsfit
  sep_apply (je_graph_encode_split g S.graph)
  sep_step
  sep_step
  sep_apply (je_graph_encode_split g S.graph).symm
  have htx_split : Assn.list tx P.encode =
      (tx ↦ P.paths.length) * Assn.list (tx + 1) (P.paths.flatMap Path.encode) := by
    simp [Transaction.encode, Assn.list_cons]
  sep_apply htx_split
  sep_step
  sep_apply htx_split.symm
  clear htx_split
  subst_vars
  have hp2_lt : p * p < 2 ^ w := by
    have h1 : p * p ≤ p * p * p := Nat.le_mul_of_pos_right _ (by wr_omega)
    rw [← hp3_eq] at h1; wr_omega
  have hp3_lt : p * p * p < 2 ^ w := by rw [← hp3_eq]; wr_omega
  sep_step
  have hp3_rew : p3 = p ^ 3 := by rw [hp3_eq]; wr_omega
  subst hp3_rew
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hws_sp : Assn.free ws (flatTransWorkSpace n m sLen pw txLen r0Len p) =
      Assn.free ws txLen * Assn.free starts (97 * p ^ 3) *
      Assn.free incBuf (n + 1 + (m + m) + (m + m)) *
      Assn.free winOut 1 * Assn.free (winOut + 1) 4 *
      Assn.free jeWs (flatJumpElimSpace n m pw r0Len p) *
      Assn.free blkScr (flatBlockScratchSpace n m sLen) := by
    rw [ccFt_ws_split ws n m sLen pw txLen r0Len p]
    have e1 : starts = ws + txLen := by dsimp only [txLen]; wr_omega
    have e2 : incBuf = ws + txLen + 97 * p ^ 3 := by dsimp only [txLen]; wr_omega
    have e3 : winOut = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) := by dsimp only [n, m, txLen]; wr_omega
    have e5 : jeWs = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 := by dsimp only [n, m, txLen]; wr_omega
    have e6 : blkScr = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 +
        flatJumpElimSpace n m pw r0Len p := by
      simp only [flatJumpElimSpace, flatPrepSpace, flatForestPassSpace, flatPass3Space, n, m, pw, txLen, r0Len, r0]; wr_omega
    rw [e1, e2, e3, e5, e6]
  sep_apply hws_sp
  clear hws_sp
  -- 1. `copyP(tx, txWork, txLen)`
  have htxw_init : Assn.free ws txLen = Assn.list ws (List.replicate txLen 0) := rfl
  sep_apply htxw_init
  have hcopy := hbox.hcopy
  sep_step from (P.encode, List.replicate txLen 0)
  clear hcopy
  -- 2. `incBuildP(g, incBuf)`
  have hg_len : S.graph.encode.length = 2 + (m + m) := by have := graph_encode_length S.graph; wr_omega
  have hg_fit2 : g + 1 + 1 < 2 ^ w := by wr_omega
  have hinc_fit : incBuf + n + 1 + (m + m) + (m + m) < 2 ^ w := by dsimp only [n, m]; wr_omega
  apply ccFt_pull_free_to_tank (a := incBuf) (n := n + 1 + (m + m) + (m + m))
  have hinc := hbox.hinc
  sep_step from (S.graph, 0)
  clear hinc
  sep_apply (incAssn_eq incBuf (incBuf + n + 1) (incBuf + n + 1 + (m + m)) S.graph)
  -- 3. `jumpElimP`
  have hje_fit : jeWs + flatJumpElimSpace n m pw r0Len p < 2 ^ w := by
    simp only [flatJumpElimSpace, flatPrepSpace, flatForestPassSpace, flatPass3Space, n, m, pw, r0Len, r0]; wr_omega
  have hje := hbox.hje
  sep_step from ⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩ with hFinPost
  clear hje
  -- 4. `findGoodP`
  have hFGPre := ccFlatTrans_build_findGoodPre hPre hFinPost
  have hwin_blk : Assn.free winOut 1 ≤ Assn.block winOut 1 := ccFt_free_le_block winOut 1
  have hscr_blk : Assn.free blkScr (flatBlockScratchSpace n m sLen) ≤
      Assn.block blkScr (flatBlockScratchSpace n m sLen) := ccFt_free_le_block _ _
  sep_apply hwin_blk
  sep_apply hscr_blk
  have hFGFit : CcFlatFindGoodFit w C_disk
      ⟨⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩, M_Z, starts_1, 𝒴, rem⟩
      g incBuf (incBuf + n + 1) sp xp yp ws mzOut starts outBuf blkScr winOut hp_1 := by
    refine ⟨⟨hgfit, ?_, ?_, hspfit, hxpfit, hypfit, ?_, hmzfit, ?_, houtfit, ?_, ?_, hhpfit, hpwfit, hw3⟩⟩
    · dsimp only [n]; wr_omega
    · dsimp only [n, m]; wr_omega
    · dsimp only [txLen]; wr_omega
    · dsimp only; rw [hp3_eq]; wr_omega
    · simp only [flatBlockScratchSpace, flatBlockMasksSpace, flatIsoCheckSpace]; wr_omega
    · wr_omega
  have hfg := hbox.hfg
  sep_step from ⟨⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩, M_Z, starts_1, 𝒴, rem⟩
    with hFGPost hnewHp_le
  clear hfg
  -- 5. `winLo := mem[winOut]`; `extractTxP`
  sep_step
  have hFG_h := hFGPost.holds; dsimp only at hFG_h
  have hhi_le : starts_1.getD winK 0 + 20 + w' ≤ pw := hFG_h.2.1
  have hhdr_blk : Assn.free (winOut + 1) 4 ≤ Assn.block (winOut + 1) 4 := ccFt_free_le_block (winOut + 1) 4
  sep_apply hhdr_blk
  have hqout_init : Assn.free qOut txLen = Assn.list qOut (List.replicate txLen 0) := rfl
  sep_apply hqout_init
  have hQ_len_le : P_o.encode.length ≤ (List.replicate txLen 0).length := by rw [List.length_replicate, hP_o_enc]
  have hext := hbox.hext
  sep_step from (P_o, starts_1.getD winK 0 + 20, starts_1.getD winK 0 + 20 + w', List.replicate txLen 0)
  clear hext hbox
  let loW := starts_1.getD winK 0 + 20
  let hiW := loW + w'
  let Q_orig : Transaction := ⟨(P_o.paths.drop loW).take (hiW - loW)⟩
  let Plo := P_o.paths.getD loW ⟨[], []⟩
  let Phi := P_o.paths.getD (hiW - 1) ⟨[], []⟩
  let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
  let YQ := subSlice Y (Y.idxOf Plo.last) (Y.idxOf Phi.last)
  have hPost : CcFlatTransPost ⟨⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩, rem⟩
      M_Z Q_orig XQ YQ := ccFlatTrans_build_post hPre hFinPost hFGPost
  have hQorig_enc_le : Q_orig.encode.length ≤ txLen := hPost.holds.2.2.2.2.1
  have hqtail_blk : Assn.list (qOut + Q_orig.encode.length) ((List.replicate txLen 0).drop Q_orig.encode.length) ≤
      Assn.block (qOut + Q_orig.encode.length) (txLen - Q_orig.encode.length) :=
    Assn.list_le_block (by simp)
  sep_apply hqtail_blk
  have hinc_re : Assn.adj incBuf (incBuf + n + 1) n (incNbrList S.graph) *
      Assn.list (incBuf + n + 1 + (m + m)) (targets n (incEidList S.graph)) ≤
      Assn.block incBuf (n + 1 + (m + m) + (m + m)) := by
    rw [← incAssn_eq]; exact ccFt_incAssn_le_block incBuf S.graph hGval
  sep_apply hinc_re
  have hst_len_full : (starts_1 ++ List.replicate (97 * p ^ 3 - starts_1.length) 0).length = 97 * p ^ 3 := by
    have := hFinPost.holds.2.1; dsimp only at this; simp only [List.length_append, List.length_replicate]; wr_omega
  have hws_back : Assn.list ws P_o.encode *
      Assn.list starts (starts_1 ++ List.replicate (97 * p ^ 3 - starts_1.length) 0) *
      Assn.block incBuf (n + 1 + (m + m) + (m + m)) *
      (winOut ↦ loW) * Assn.block (winOut + 1) 4 *
      Assn.block jeWs (flatJumpElimSpace n m pw r0Len p) *
      Assn.block blkScr (flatBlockScratchSpace n m sLen) ≤
      Assn.block ws (flatTransWorkSpace n m sLen pw txLen r0Len p) := by
    have e1 : starts = ws + txLen := by dsimp only [txLen]; wr_omega
    have e2 : incBuf = ws + txLen + 97 * p ^ 3 := by dsimp only [txLen]; wr_omega
    have e3 : winOut = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) := by dsimp only [n, m, txLen]; wr_omega
    have e5 : jeWs = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 := by dsimp only [n, m, txLen]; wr_omega
    have e6 : blkScr = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 +
        flatJumpElimSpace n m pw r0Len p := by
      simp only [flatJumpElimSpace, flatPrepSpace, flatForestPassSpace, flatPass3Space, n, m, pw, txLen, r0Len, r0]; wr_omega
    rw [e1, e2, e3, e5, e6]
    calc _ ≤ Assn.block ws txLen * Assn.block (ws + txLen) (97 * p ^ 3) *
          Assn.block (ws + txLen + 97 * p ^ 3) (n + 1 + (m + m) + (m + m)) *
          Assn.block (ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m))) 1 *
          Assn.block (ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1) 4 *
          Assn.block (ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4)
            (flatJumpElimSpace n m pw r0Len p) *
          Assn.block (ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 +
            flatJumpElimSpace n m pw r0Len p) (flatBlockScratchSpace n m sLen) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block hP_o_enc)
          (Assn.list_le_block hst_len_full)) le_rfl) (ccFt_pt_le_block _ _)) le_rfl) le_rfl) le_rfl
      _ = Assn.block ws (flatTransWorkSpace n m sLen pw txLen r0Len p) :=
        ccFt_ws_collapse ws n m sLen pw txLen r0Len p
  sep_apply hws_back
  have htank0 : Assn.tank (incBuf + (n + 1 + (m + m) + (m + m))) 0 = 1 := by
    simp [Assn.tank, Assn.free, Assn.list_nil]
  sep_apply htank0
  have hXle : X.length ≤ n := by
    have hseg : IsSegmentList S.sites X := hPre.holds.2.2.1.1.2.2.1
    have h1 : X.toFinset ⊆ S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (isSegmentList_subset hseg v (List.mem_toFinset.mp hv))
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup (isSegmentList_nodup hS.2.1 hseg),
        List.toFinset_card_of_nodup hS.2.1] at h2
    exact le_trans h2 (ccFt_valid_sites_le_n hS)
  have h97_w : 97 * p ^ 3 * (30 * (w' + 40) + 200) ≤ 30 * txLen + 19400 * p ^ 3 := by
    have heq : 97 * p ^ 3 * (30 * (w' + 40) + 200) =
        30 * (97 * p ^ 3 * (w' + 40)) + 19400 * p ^ 3 := by ring
    wr_omega
  have hFG_le : flatFindGoodBlockCost C_disk p n m sLen txLen ≤
      2 * C_disk * p ^ 3 * (n + m + txLen + r0Len + 1) +
      9200 * p ^ 3 * (n + m + txLen + r0Len + 1) + 200 :=
    ccFt_fg_le C_disk p n m sLen txLen r0Len (by wr_omega)
  have hJE_main : (40000 * (4 * p ^ 3 + 1) + 4000) * (n + m + 1) ≤
      160000 * p ^ 3 * (n + m + txLen + r0Len + 1) + 44000 * (n + m + txLen + r0Len + 1) := by
    have heq : (40000 * (4 * p ^ 3 + 1) + 4000) * (n + m + 1) =
        160000 * p ^ 3 * (n + m + 1) + 44000 * (n + m + 1) := by ring
    have h1 : 160000 * p ^ 3 * (n + m + 1) ≤ 160000 * p ^ 3 * (n + m + txLen + r0Len + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have hFac_exp : flatTransFactor C_disk p * (n + m + txLen + r0Len + 1) =
      2 * C_disk * p ^ 3 * (n + m + txLen + r0Len + 1) +
      2 * C_disk * (n + m + txLen + r0Len + 1) +
      300000 * p ^ 3 * (n + m + txLen + r0Len + 1) +
      300000 * (n + m + txLen + r0Len + 1) := by
    dsimp only [flatTransFactor]; ring
  have h300_split : 300000 * p ^ 3 * (n + m + txLen + r0Len + 1) =
      9200 * p ^ 3 * (n + m + txLen + r0Len + 1) +
      160000 * p ^ 3 * (n + m + txLen + r0Len + 1) +
      19400 * p ^ 3 * (n + m + txLen + r0Len + 1) +
      111400 * p ^ 3 * (n + m + txLen + r0Len + 1) := by ring
  have hp3_term : 19400 * p ^ 3 ≤ 19400 * p ^ 3 * (n + m + txLen + r0Len + 1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  sep_run
  simp only [Society.size, Graph.size, incBuildCost, flatJumpElimCost, hP_o_enc]
  dsimp only [n, m, sLen, pw, txLen, r0Len, r0] at hFac_exp h300_split hFG_le hJE_main h97_w hp3_term hXle hpw_le_tx ⊢
  wr_omega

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
  · have hpTop : flatTransTopMod.Placed prog idx := fun n b hb =>
      hpCore n b (by simp [flatTransCoreMod, hb])
    have hpJE : flatJumpElimCoreMod.Placed prog idx := fun n b hb =>
      hpCore n b (by simp [flatTransCoreMod, hb])
    have hpST : (flatStripTestCoreMod diskEntry).Placed prog idx := fun n b hb =>
      hpCore n b (by simp [flatTransCoreMod, hb])
    have hcopy := copy_meets (w := w) (arrayMod_get hpArr (n := "copy") (s := copy) (by simp [arrayMod]))
    have hpInc := wramGraphMod_placed_inc hpWram
    have hPre := prefixSums_meets (w := w)
      (arrayMod_get hpArr (n := "prefixSums") (s := prefixSums) (by simp [arrayMod]))
    have hinc := incBuild_meets hw1
      (hpInc.get (n := "incBuild")
        (b := fun idx => incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
        (by simp [incMod]))
      (incCount_meets hw1 (hpInc.get (n := "incCount") (b := fun _ => incCount) (by simp [incMod])))
      hPre
      (incFill_meets hw1 (hpInc.get (n := "incFill") (b := fun _ => incFill) (by simp [incMod])))
    have hje := ccStripJumpElimCoreMod_meets (w := w) hpJE hpWram hpArr
    have htest := (flatStripTestCoreMod_meets (w := w) (C_disk := C_disk) hpST hpWram hpArr hdisk).2
    have hfg := ccStripFindGoodBlock_meets
      (hpTop.get (n := "flat_find_good_block")
        (b := fun idx => flatFindGoodBlock (idx "flat_test_block_iso_flat"))
        (by simp [flatTransTopMod])) htest
    have hpTX : flatTxSliceMod.Placed prog (idx ∘ fun s => "st_tx_" ++ s) :=
      placed_of_renameModule (fun n b hb => hpST n b (by simp [flatStripTestCoreMod, stTXMod, hb]))
    have htx_hdr := flatPathHeader_meets (w := w)
      (hpTX.get (n := "flat_ts_path_header") (b := fun _ => flatPathHeader) (by simp [flatTxSliceMod]))
    have htx_skip := flatSkipPaths_meets (w := w)
      (hpTX.get (n := "flat_ts_skip_paths") (b := fun idx => flatSkipPaths (idx "flat_ts_path_header"))
        (by simp [flatTxSliceMod])) htx_hdr
    have htx_cp := copy_meets (w := w)
      (hpTX.get (n := "flat_ts_copy") (b := fun _ => copy) (by simp [flatTxSliceMod]))
    have hext := flatExtractTxSlice_meets (w := w)
      (hpTX.get (n := "flat_ts_extract_slice")
        (b := fun idx => flatExtractTxSlice (idx "flat_ts_skip_paths") (idx "flat_ts_copy"))
        (by simp [flatTxSliceMod])) htx_skip htx_cp
    exact ccStripFindFlatTransaction_meets
      (hpTop.get (n := "find_flat_transaction")
        (b := fun idx => findFlatTransaction (idx "copy") (idx "incBuild") (idx "flat_jump_elim")
          (idx "flat_find_good_block") (idx "st_tx_flat_ts_extract_slice"))
        (by simp [flatTransTopMod])) hcopy hinc hje hfg hext
  · have hproc := hpCore.get (n := "find_flat_transaction")
      (b := fun idx => findFlatTransaction (idx "copy") (idx "incBuild") (idx "flat_jump_elim")
        (idx "flat_find_good_block") (idx "st_tx_flat_ts_extract_slice"))
      (by simp [flatTransCoreMod, flatTransTopMod])
    sep_enter _ with _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw3
    wr_omega

end

end MinorDecomp.Wall
