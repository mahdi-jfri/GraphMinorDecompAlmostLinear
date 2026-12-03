module

public import MinorDecomp.Wall.FlatTransAlgoMain
public import MinorDecomp.Wall.StripCutsCrosscapFlip
public import MinorDecomp.Wall.StripCutsCrosscapBlockExistence
public import MinorDecomp.Wall.StripCutsCrosscapJeProg
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith

/-!
# Crosscap spec for `flatFindGoodBlock`

Proves that the existing Word-RAM procedure `flatFindGoodBlock` (`FlatTransAlgoMain.lean`)
finds an isolated flat crosscap block when called with the flipped society vertex list
`letterFlipSites S.sites X Y` and reversed second boundary `Y.reverse`, leaving `flatBlockHitOut`
for `(S, Z, Q, XQ, YQ.reverse)` in `outBuf`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

private theorem ccFg_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private theorem ccFg_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private theorem ccFg_block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

/-- Factor `(outBuf + 2 ↦ 1)` out of `flatBlockHitOut` without unfolding its witnesses. -/
private def ccFgBlockHitOutNoFlag (outBuf newHp : ℕ) (S : Society) (Z : Finset ℕ) (Q : Transaction)
    (XQ YQ : List ℕ) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let SZ := deleteVertsSociety S Z
  ⨆ (M_V : List ℕ) (M_E : List ℕ) (R_st : Rendition) (rPtr : ℕ),
  let S_st := stripRenumberedSociety S.graph M_V M_E XQ YQ
  let origV := subOrigV n (markPred M_V)
  let origE := maskOrigE S.graph M_E
  ⌜M_V.length = n ∧ M_E.length = m ∧
    (∀ v < n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ).verts) ∧
    (∀ e < m, M_E.getD e 0 ≠ 0 ↔
      ∃ (_ : edgeMissesZ S.graph Z e = true), delEdgeNewId S.graph Z e ∈ (stripSubgraph SZ Q XQ YQ).edges) ∧
    R_st.IsRendition S_st ∧ R_st.IsOrdinary ∧
    (liftRendition origV origE R_st).IsRenditionOn S.graph (stripSubgraph SZ Q XQ YQ).verts
      {e | e < m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ) ∧
    (liftRendition origV origE R_st).IsOrdinary⌝ *
  (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) *
  (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ R_st.encode.length) * (outBuf + 7 ↦ newHp) *
  Assn.list (outBuf + 8) XQ * Assn.block (outBuf + 8 + XQ.length) (sLen - XQ.length) *
  Assn.list (outBuf + 8 + sLen) YQ * Assn.block (outBuf + 8 + sLen + YQ.length) (sLen - YQ.length) *
  Assn.list (outBuf + 8 + 2 * sLen) M_V *
  Assn.list (outBuf + 8 + 2 * sLen + n) M_E *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
    Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
    Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length) *
  Assn.list rPtr R_st.encode

private lemma ccFgBlockHitOut_pull_flag (outBuf newHp : ℕ) (S : Society) (Z : Finset ℕ)
    (Q : Transaction) (XQ YQ : List ℕ) :
    flatBlockHitOut outBuf newHp S Z Q XQ YQ =
      (outBuf + 2 ↦ 1) * ccFgBlockHitOutNoFlag outBuf newHp S Z Q XQ YQ := by
  unfold flatBlockHitOut ccFgBlockHitOutNoFlag
  simp only [Assn.mul_iSup]
  congr 1; funext M_V; congr 1; funext M_E; congr 1; funext R_st; congr 1; funext rPtr
  ac_rfl

private lemma ccFgTestOutMiss_collapse (outBuf n m sLen : ℕ) :
    Assn.block outBuf 2 * (outBuf + 2 ↦ 0) *
      Assn.block (outBuf + 3) (5 + 2 * sLen + 2 * n + 2 * m) ≤
      Assn.block outBuf (flatBlockOutSpace n m sLen) := by
  calc _ ≤ Assn.block outBuf 2 * Assn.block (outBuf + 2) 1 *
        Assn.block (outBuf + 3) (5 + 2 * sLen + 2 * n + 2 * m) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (ccFg_pt_le_block _ _)) le_rfl
    _ = Assn.block outBuf (flatBlockOutSpace n m sLen) := by
      rw [ccFg_block_merge rfl, ccFg_block_merge (by wr_omega)]
      congr 1; simp only [flatBlockOutSpace]; wr_omega

private lemma ccFg_ci0_misses_sites {S : Society} {R : Rendition} (T : TracedMap S R)
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {hs : 0 < s} (hs2 : 2 ≤ s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {z : ℕ}
    (hz : z ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts) :
    z ∉ S.sites := by
  let r1 : Fin s := ⟨1, by wr_omega⟩
  have hlt : (⟨0, hs⟩ : Fin s) < r1 := Fin.mk_lt_mk.mpr (by wr_omega)
  have hpart := (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1
  have hnotO : z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r1) (hN.avoids_center r1))).verts := fun h =>
    Set.disjoint_left.mp hpart hz (Or.inl h)
  obtain ⟨_, _, _, _, _, _, hsites, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r1) (hN.avoids_center r1)) (hN.separates r1)
  exact fun hs' => hnotO (hsites z hs')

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

private lemma ccFg_ofFn_drop_take_eq {α : Type*} {n : ℕ} (f : Fin n → α) {lo len : ℕ}
    (h : lo + len ≤ n) :
    ((List.ofFn f).drop lo).take len =
      List.ofFn fun t : Fin len => f ⟨lo + t.1, by wr_omega⟩ := by
  refine List.ext_getElem (by simp; wr_omega) fun i hi1 hi2 => ?_
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

lemma ccStrip_c_lt_p3 {p : ℕ} (hp : 5 ≤ p) : (p - 3) * (p - 4) / 2 < p ^ 3 := by
  have h1 : (p - 3) * (p - 4) ≤ p * p := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have h2 : p * p ≤ p * p * p := Nat.le_mul_of_pos_right _ (by wr_omega)
  have h3 : p ^ 3 = p * p * p := by simp [pow_succ]
  have h4 : (p - 3) * (p - 4) / 2 < (p - 3) * (p - 4) := by
    have := Nat.mul_le_mul (show 2 ≤ p - 3 by wr_omega) (show 1 ≤ p - 4 by wr_omega); wr_omega
  wr_omega

lemma ccStrip_subSlice_nodup {l : List ℕ} (h : l.Nodup) (lo hi : ℕ) :
    (subSlice l lo hi).Nodup :=
  (subSlice_sublist l lo hi).nodup h

lemma ccStrip_subSlice_idxOf_eq {l : List ℕ} (hnd : l.Nodup) {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi < l.length) {v : ℕ} (_hv : v ∈ l) (hv1 : lo ≤ l.idxOf v) (hv2 : l.idxOf v ≤ hi) :
    (subSlice l lo hi).idxOf v = l.idxOf v - lo := by
  let idx := l.idxOf v
  have hlt_sub : idx - lo < (subSlice l lo hi).length := by
    simp only [subSlice, List.length_take, List.length_drop]; wr_omega
  have hget : (subSlice l lo hi)[idx - lo]'hlt_sub = v := by
    simp only [subSlice, List.getElem_take, List.getElem_drop]
    have hadd : lo + (idx - lo) = idx := by wr_omega
    simp only [hadd, idx, List.getElem_idxOf]
  have hnd_s : (subSlice l lo hi).Nodup := ccStrip_subSlice_nodup hnd lo hi
  have hidx_eq := List.Nodup.idxOf_getElem hnd_s (idx - lo) hlt_sub
  rwa [hget] at hidx_eq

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
structure CcFlatFindGoodFit (w C_disk : ℕ) (x : CcFlatFindGoodInput)
    (g o nb sp xp yp txWork zp stPtr outBuf blkScr winOut hp : ℕ) : Prop where
  holds :
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    g + x.S.graph.encode.length < 2 ^ w ∧
    o + n + 1 < 2 ^ w ∧ nb + (m + m) < 2 ^ w ∧
    sp + sLen < 2 ^ w ∧ xp + x.X.length < 2 ^ w ∧ yp + x.Y.length < 2 ^ w ∧
    txWork + x.P.encode.length < 2 ^ w ∧ zp + n < 2 ^ w ∧
    stPtr + 97 * x.p ^ 3 < 2 ^ w ∧
    outBuf + flatBlockOutSpace n m sLen < 2 ^ w ∧
    blkScr + flatBlockScratchSpace n m sLen < 2 ^ w ∧
    winOut + 1 < 2 ^ w ∧
    hp + flatTransHeapSlot C_disk n m sLen x.p + x.rem < 2 ^ w ∧
    x.P.paths.length + 1 < 2 ^ w ∧ 3 < 2 ^ w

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
  pre := fun x args =>
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
    let startsFull := x.starts ++ List.replicate (97 * x.p ^ 3 - x.starts.length) 0
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ)
      (txWork : ℕ) (zp : ℕ) (stPtr : ℕ) (outBuf : ℕ) (blkScr : ℕ) (winOut : ℕ) (hp : ℕ),
    ⌜args = [g, o, nb, sp, sLen, xp, x.X.length, yp, x.Y.length, txWork, zp, stPtr,
        x.p, x.w', outBuf, blkScr, winOut, hp] ∧
      CcFlatFindGoodPre x ∧
      CcFlatFindGoodFit w C_disk x g o nb sp xp yp txWork zp stPtr outBuf blkScr winOut hp⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb n (incNbrList x.S.graph) *
      Assn.list sp (letterFlipSites x.S.sites x.X x.Y) * Assn.list xp x.X * Assn.list yp x.Y.reverse *
      Assn.list txWork P_o.encode * Assn.list zp x.M_Z *
      Assn.list stPtr startsFull *
      Assn.block outBuf (flatBlockOutSpace n m sLen) *
      Assn.block blkScr (flatBlockScratchSpace n m sLen) *
      Assn.block winOut 1 *
      Assn.free hp (flatTransHeapSlot C_disk n m sLen x.p + x.rem)
  post := fun x args ret =>
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let Z : Finset ℕ := (Finset.range n).filter fun v => x.M_Z.getD v 0 ≠ 0
    let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
    let startsFull := x.starts ++ List.replicate (97 * x.p ^ 3 - x.starts.length) 0
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ)
      (txWork : ℕ) (zp : ℕ) (stPtr : ℕ) (outBuf : ℕ) (blkScr : ℕ) (winOut : ℕ) (hp : ℕ)
      (winK : ℕ),
    let lo := x.starts.getD winK 0 + 20
    let hi := lo + x.w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Q := canonicalLiftTx x.S.graph Z Q_orig
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Plo.last) (x.Y.idxOf Phi.last)
    ⌜args = [g, o, nb, sp, sLen, xp, x.X.length, yp, x.Y.length, txWork, zp, stPtr,
        x.p, x.w', outBuf, blkScr, winOut, hp] ∧
      CcFlatFindGoodPost x winK ∧
      ret ≤ hp + flatTransHeapSlot C_disk n m sLen x.p⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb n (incNbrList x.S.graph) *
      Assn.list sp (letterFlipSites x.S.sites x.X x.Y) * Assn.list xp x.X * Assn.list yp x.Y.reverse *
      Assn.list txWork P_o.encode * Assn.list zp x.M_Z *
      Assn.list stPtr startsFull *
      flatBlockHitOut outBuf ret x.S Z Q XQ YQ.reverse *
      Assn.block blkScr (flatBlockScratchSpace n m sLen) *
      (winOut ↦ lo) *
      Assn.free ret x.rem

/-- Dynamic output + `winOut` state carried across iterations of crosscap `flatFindGoodBlock`. -/
private def ccFgLoopMem (outBuf winOut curHp : ℕ) (S : Society) (Z : Finset ℕ)
    (P_o : Transaction) (X Y starts : List ℕ) (w' found winK : ℕ) : Assn :=
  if found = 1 then
    let lo := starts.getD winK 0 + 20
    let hi := lo + w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Q := canonicalLiftTx S.graph Z Q_orig
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
    let YQ := subSlice Y (Y.idxOf Plo.last) (Y.idxOf Phi.last)
    flatBlockHitOut outBuf curHp S Z Q XQ YQ.reverse * (winOut ↦ lo)
  else
    Assn.block outBuf (flatBlockOutSpace S.graph.n S.graph.m S.sites.length) * Assn.block winOut 1

set_option maxHeartbeats 1200000 in
theorem ccStripFindGoodBlock_meets {w C_disk : ℕ} {prog : Program} {f testBlockP : ℕ}
    (hp : prog.procs[f]? = some (flatFindGoodBlock testBlockP))
    (htest : Meets w prog testBlockP ((flatTestBlockIsoAndFlatSpec w C_disk).withCost fun x _ =>
      flatBlockTestCost C_disk x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length)) :
    Meets w prog f ((ccStripFindGoodBlockSpec w C_disk).withCost fun x _ =>
      flatFindGoodBlockCost C_disk x.p x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length) := by
  sep_enter ⟨⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩, M_Z, starts, 𝒴, rem⟩ with
    hPre hFit
  have hP0 := hPre.holds; dsimp only at hP0
  have hF0 := hFit.holds; dsimp only at hF0
  obtain ⟨hS, hCyl, hOT, hp5, hw'2, hps, horder, hnoKp, hst_ge, hst_le, hMZlen,
    hZcard, hYcard, hZ_CI0, hH_noZ, hpO_noZ, hno_jumps, hst_hi, hst_sep, hst_clean⟩ := hP0
  obtain ⟨hgfit, hofit, hnbfit, hspfit, hxpfit, hypfit, htxfit, hzpfit, hstfit,
    houtfit, hscrfit, hwinfit, hhpfit, hpwfit, hw3⟩ := hF0
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let pw := P.paths.length
  let Z : Finset ℕ := (Finset.range n).filter fun v => M_Z.getD v 0 ≠ 0
  let SZ := deleteVertsSociety S Z
  let Sflip := letterFlipSociety S X Y
  let SZflip := deleteVertsSociety Sflip Z
  let Yrev := Y.reverse
  let P_o : Transaction := ⟨List.ofFn D.pO⟩
  let startsFull := starts ++ List.replicate (97 * p ^ 3 - starts.length) 0
  let c := (p - 3) * (p - 4) / 2
  let slot := C_disk * (n + m + sLen + 1)
  have hcc : IsCrosscapWithSegments S P X Y := hOT.1
  have hXseg : IsSegmentList S.sites X := hcc.2.2.1
  have hYseg : IsSegmentList S.sites Y := hcc.2.2.2.1
  have hXYdisj : Disjoint {v | v ∈ X} {v | v ∈ Y} := hcc.2.2.2.2.1
  have hXsub : ∀ v ∈ X, v ∈ S.sites := fun v hv => isSegmentList_subset hXseg v hv
  have hYsub : ∀ v ∈ Y, v ∈ S.sites := fun v hv => isSegmentList_subset hYseg v hv
  have hXnd : X.Nodup := isSegmentList_nodup hS.2.1 hXseg
  have hYnd : Y.Nodup := isSegmentList_nodup hS.2.1 hYseg
  have hYrev_nd : Yrev.Nodup := List.nodup_reverse.mpr hYnd
  have hYrev_len : Yrev.length = Y.length := List.length_reverse
  have hSflip_val : Sflip.IsValid := ccStrip_letterFlip_isValid hS hXseg hYseg hXYdisj
  have hSflip_sLen : Sflip.sites.length = sLen :=
    ccStrip_letterFlipSites_length hS.2.1 hXnd hYnd hXsub hYsub hXYdisj
  have hP_o_enc : P_o.encode.length = P.encode.length := ccStrip_orientedTx_encode_length D
  have hP_o_len : P_o.paths.length = pw := List.length_ofFn
  have hc_lt : c < p ^ 3 := ccStrip_c_lt_p3 hp5
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_pos : 125 ≤ p ^ 3 := by
    calc 125 = 5 * 5 * 5 := rfl
      _ ≤ p * p * p := Nat.mul_le_mul (Nat.mul_le_mul hp5 hp5) hp5
      _ = p ^ 3 := hp3_eq.symm
  have hpw_ge : 97 * p ^ 3 ≤ pw := by
    have : 97 * p ^ 3 * 1 ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
    dsimp only [pw]; wr_omega
  have hstFull_len : startsFull.length = 97 * p ^ 3 := by
    simp only [startsFull, List.length_append, List.length_replicate]; wr_omega
  have hMZ_set : Wram.markSet M_Z = (Z : Set ℕ) := by
    ext v; unfold Wram.markSet
    simp only [Set.mem_ofPred_eq, Z, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by wr_omega, h2⟩
  have hZ_sites : ∀ z ∈ Z, z ∉ S.sites := fun z hz =>
    ccFg_ci0_misses_sites T hCyl arcChoice (by wr_omega) hN (hZ_CI0 z hz)
  have hZ_Sflip_sites : ∀ z ∈ Z, z ∉ Sflip.sites := fun z hz hmem =>
    hZ_sites z hz ((letterFlipSites_mem hXsub hYsub z).mp hmem)
  have hXsub_flip : ∀ v ∈ X, v ∈ Sflip.sites := fun v hv =>
    (letterFlipSites_mem hXsub hYsub v).mpr (hXsub v hv)
  have hYrev_sub_flip : ∀ v ∈ Yrev, v ∈ Sflip.sites := fun v hv =>
    (letterFlipSites_mem hXsub hYsub v).mpr (hYsub v (List.mem_reverse.mp hv))
  have hXle : X.length ≤ Sflip.sites.length := by
    rw [hSflip_sLen]
    have h1 : X.toFinset ⊆ S.sites.toFinset := fun v hv => List.mem_toFinset.mpr (hXsub v (List.mem_toFinset.mp hv))
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hXnd, List.toFinset_card_of_nodup hS.2.1] at h2; exact h2
  have hYrev_le : Yrev.length ≤ Sflip.sites.length := by
    rw [hYrev_len, hSflip_sLen]
    have h1 : Y.toFinset ⊆ S.sites.toFinset := fun v hv => List.mem_toFinset.mpr (hYsub v (List.mem_toFinset.mp hv))
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hYnd, List.toFinset_card_of_nodup hS.2.1] at h2; exact h2
  have hPo_paths : ∀ q ∈ P_o.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < n) ∧ (∀ e ∈ q.edges, e < m) := by
    intro q hq
    rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
    have hpi := (D.hpO_path i).1
    exact ⟨hpi.1, hpi.2.2.2.1, fun e he => by
      rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩; exact (hpi.2.2.2.2 ⟨idx, hidx⟩).1⟩
  have hst_hi_pw : ∀ k : Fin c, starts.getD k.1 0 + (w' + 40) ≤ pw := fun k => hst_hi ⟨k.1, by wr_omega⟩
  let Qorig_k (k : ℕ) : Transaction :=
    let lo := starts.getD k 0 + 20
    ⟨(P_o.paths.drop lo).take w'⟩
  let Qblk_fin (k : Fin c) : Transaction := canonicalLiftTx S.graph Z (Qorig_k k.1)
  have hblk_info : ∀ (k : ℕ) (hk : k < c),
      let sk := starts.getD k 0
      let lo := sk + 20
      let hi := lo + w'
      let Lf : Fin pw := ⟨lo, by have h := hst_hi_pw ⟨k, hk⟩; dsimp only [lo, sk] at h ⊢; wr_omega⟩
      let Rf : Fin pw := ⟨lo + w' - 1, by have h := hst_hi_pw ⟨k, hk⟩; dsimp only [lo, sk] at h ⊢; wr_omega⟩
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
      let YQ := subSlice Y (Y.idxOf Plo.last) (Y.idxOf Phi.last)
      let YQrev := subSlice Yrev (Yrev.idxOf Phi.last) (Yrev.idxOf Plo.last)
      lo + 1 < hi ∧ hi ≤ pw ∧
      Plo = D.pO Lf ∧ Phi = D.pO Rf ∧
      XQ = D.subBankX Lf Rf ∧ YQ = D.subBankY Lf Rf ∧
      YQrev = YQ.reverse ∧
      (XQ ++ YQrev).Nodup ∧
      Plo.first ∈ X ∧ Phi.first ∈ X ∧ X.idxOf Plo.first ≤ X.idxOf Phi.first ∧
      Phi.last ∈ Yrev ∧ Plo.last ∈ Yrev ∧ Yrev.idxOf Phi.last ≤ Yrev.idxOf Plo.last ∧
      (∀ q ∈ (Qorig_k k).paths, ∀ v ∈ q.verts, v ∉ Z) ∧
      (∀ q ∈ (Qorig_k k).paths, q.IsPathIn S.graph {v | v < n} {e | e < m}) ∧
      (canonicalLiftTx S.graph Z (Qorig_k k)).paths.length = w' ∧
      (∀ t : Fin (canonicalLiftTx S.graph Z (Qorig_k k)).paths.length,
        (canonicalLiftTx S.graph Z (Qorig_k k)).paths[t].verts =
          (D.pO ⟨sk + 20 + t.1, by
            have h1 := hst_hi_pw ⟨k, hk⟩
            have h2 := t.2
            simp only [Qorig_k, canonicalLiftTx, List.length_map, List.length_take,
              List.length_drop, hP_o_len] at h2
            wr_omega⟩).verts ∧
        (canonicalLiftTx S.graph Z (Qorig_k k)).paths[t].first =
          D.xs ⟨sk + 20 + t.1, by
            have h1 := hst_hi_pw ⟨k, hk⟩
            have h2 := t.2
            simp only [Qorig_k, canonicalLiftTx, List.length_map, List.length_take,
              List.length_drop, hP_o_len] at h2
            wr_omega⟩ ∧
        (canonicalLiftTx S.graph Z (Qorig_k k)).paths[t].last =
          D.ys ⟨sk + 20 + t.1, by
            have h1 := hst_hi_pw ⟨k, hk⟩
            have h2 := t.2
            simp only [Qorig_k, canonicalLiftTx, List.length_map, List.length_take,
              List.length_drop, hP_o_len] at h2
            wr_omega⟩) ∧
      IsCrosscapWithSegments SZ (canonicalLiftTx S.graph Z (Qorig_k k)) XQ YQ ∧
      IsPlanarWithSegments SZflip (canonicalLiftTx S.graph Z (Qorig_k k)) XQ YQrev := by
    intro k hk
    have hhi_k := hst_hi_pw ⟨k, hk⟩
    dsimp only at hhi_k ⊢
    let sk := starts.getD k 0
    let lo := sk + 20
    let hi := lo + w'
    let Lf : Fin pw := ⟨lo, by wr_omega⟩
    let Rf : Fin pw := ⟨lo + w' - 1, by wr_omega⟩
    have hLR : Lf < Rf := Fin.mk_lt_mk.mpr (by wr_omega)
    have hPlo : P_o.paths.getD lo ⟨[], []⟩ = D.pO Lf := by
      rw [List.getD_eq_getElem _ _ (by rw [hP_o_len]; wr_omega)]
      simp [P_o, Lf]
    have hPhi : P_o.paths.getD (hi - 1) ⟨[], []⟩ = D.pO Rf := by
      rw [List.getD_eq_getElem _ _ (by rw [hP_o_len]; wr_omega)]
      simp [P_o, Rf, hi]
    have hXQ_eq : subSlice X (X.idxOf (P_o.paths.getD lo ⟨[], []⟩).first)
        (X.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).first) = D.subBankX Lf Rf := by
      rw [hPlo, hPhi, D.hpO_first Lf, D.hpO_first Rf]; rfl
    have hYQ_eq : subSlice Y (Y.idxOf (P_o.paths.getD lo ⟨[], []⟩).last)
        (Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last) = D.subBankY Lf Rf := by
      rw [hPlo, hPhi, D.hpO_last Lf, D.hpO_last Rf]; rfl
    have hPloY : (P_o.paths.getD lo ⟨[], []⟩).last ∈ Y := by
      rw [hPlo, D.hpO_last]; exact D.ys_mem_Y Lf
    have hPhiY : (P_o.paths.getD (hi - 1) ⟨[], []⟩).last ∈ Y := by
      rw [hPhi, D.hpO_last]; exact D.ys_mem_Y Rf
    have hY_ord : Y.idxOf (P_o.paths.getD lo ⟨[], []⟩).last ≤
        Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last := by
      rw [hPlo, hPhi, D.hpO_last, D.hpO_last]
      exact le_of_lt (D.ys_idxOf_strictMono hS hcc hLR)
    have hPhiY_lt : Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last < Y.length :=
      List.idxOf_lt_length_iff.mpr hPhiY
    have hYQrev_eq : subSlice Yrev (Yrev.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)
        (Yrev.idxOf (P_o.paths.getD lo ⟨[], []⟩).last) =
        (subSlice Y (Y.idxOf (P_o.paths.getD lo ⟨[], []⟩).last)
          (Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)).reverse := by
      dsimp only [Yrev]
      rw [ccStrip_idxOf_reverse hYnd hPhiY, ccStrip_idxOf_reverse hYnd hPloY]
      exact ccStrip_subSlice_reverse hY_ord hPhiY_lt
    have hYrev_ord : Yrev.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last ≤
        Yrev.idxOf (P_o.paths.getD lo ⟨[], []⟩).last := by
      dsimp only [Yrev]
      rw [ccStrip_idxOf_reverse hYnd hPhiY, ccStrip_idxOf_reverse hYnd hPloY]
      wr_omega
    let Qfn : Transaction :=
      ⟨List.ofFn fun t : Fin (Rf.1 - Lf.1 + 1) => D.pO ⟨Lf.1 + t.1, by have := Rf.2; wr_omega⟩⟩
    have hmw : Rf.1 - Lf.1 + 1 = w' := by dsimp only [Lf, Rf, lo, hi]; wr_omega
    have hQorig_eq : Qfn = Qorig_k k := by
      dsimp only [Qfn, Qorig_k]
      congr 1
      rw [show P_o.paths = List.ofFn D.pO from rfl, ccFg_ofFn_drop_take_eq D.pO (by wr_omega)]
      refine List.ext_getElem (by simp [hmw]) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn]; rfl
    have hnoZ_k : ∀ j : Fin pw, Lf ≤ j → j ≤ Rf → ∀ v ∈ (D.pO j).verts, v ∉ Z := by
      intro j hj1 hj2 v hv
      have hj1' : sk + 20 ≤ j.1 := hj1
      have hj2' : j.1 ≤ sk + 20 + w' - 1 := hj2
      have hd : j.1 - sk < w' + 40 := by wr_omega
      have hjlt : sk + (j.1 - sk) < P.paths.length := by have := j.2; dsimp only [pw] at this; wr_omega
      have hclean := hst_clean ⟨k, by wr_omega⟩ (j.1 - sk) hd hjlt
      have hjeq : (⟨sk + (j.1 - sk), hjlt⟩ : Fin P.paths.length) = j :=
        Fin.ext (by dsimp only; wr_omega)
      rw [hjeq] at hclean
      exact hpO_noZ j hclean v hv
    obtain ⟨hQlen_fn, hQprops_fn, hQcc_fn⟩ := ccStrip_canonicalLiftTx_block hS D hcc hLR hnoZ_k
    have hQlen : (canonicalLiftTx S.graph Z (Qorig_k k)).paths.length = w' := by
      rw [← hQorig_eq]; dsimp only [Qfn]; wr_omega
    have hQcc : IsCrosscapWithSegments SZ (canonicalLiftTx S.graph Z (Qorig_k k))
        (subSlice X (X.idxOf (P_o.paths.getD lo ⟨[], []⟩).first)
          (X.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).first))
        (subSlice Y (Y.idxOf (P_o.paths.getD lo ⟨[], []⟩).last)
          (Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)) := by
      rw [← hQorig_eq, hXQ_eq, hYQ_eq]; exact hQcc_fn
    have hQpl_flip : IsPlanarWithSegments SZflip (canonicalLiftTx S.graph Z (Qorig_k k))
        (subSlice X (X.idxOf (P_o.paths.getD lo ⟨[], []⟩).first)
          (X.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).first))
        (subSlice Yrev (Yrev.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)
          (Yrev.idxOf (P_o.paths.getD lo ⟨[], []⟩).last)) := by
      rw [hYQrev_eq]
      exact ccStrip_crosscap_to_planar_flip hXsub hYsub hQcc
    have hQprops : ∀ t : Fin (canonicalLiftTx S.graph Z (Qorig_k k)).paths.length,
        (canonicalLiftTx S.graph Z (Qorig_k k)).paths[t].verts =
          (D.pO ⟨sk + 20 + t.1, by have := t.2; wr_omega⟩).verts ∧
        (canonicalLiftTx S.graph Z (Qorig_k k)).paths[t].first =
          D.xs ⟨sk + 20 + t.1, by have := t.2; wr_omega⟩ ∧
        (canonicalLiftTx S.graph Z (Qorig_k k)).paths[t].last =
          D.ys ⟨sk + 20 + t.1, by have := t.2; wr_omega⟩ := by
      intro t
      have ht' : t.1 < (canonicalLiftTx S.graph Z Qfn).paths.length := by rw [hQorig_eq]; exact t.2
      have hpath_eq : (canonicalLiftTx S.graph Z (Qorig_k k)).paths[t] =
          (canonicalLiftTx S.graph Z Qfn).paths[t.1]'ht' := by
        simp only [Fin.getElem_fin]
        congr 1
        exact congrArg (fun q => (canonicalLiftTx S.graph Z q).paths) hQorig_eq.symm
      rw [hpath_eq]
      exact hQprops_fn ⟨t.1, ht'⟩
    have hXYnd : (subSlice X (X.idxOf (P_o.paths.getD lo ⟨[], []⟩).first)
        (X.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).first) ++
        subSlice Yrev (Yrev.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)
          (Yrev.idxOf (P_o.paths.getD lo ⟨[], []⟩).last)).Nodup := by
      rw [hYQrev_eq, List.nodup_append]
      refine ⟨ccStrip_subSlice_nodup hXnd _ _, List.nodup_reverse.mpr (ccStrip_subSlice_nodup hYnd _ _),
        fun a ha b hb hab => ?_⟩
      subst hab
      exact Set.disjoint_left.mp hXYdisj ((subSlice_sublist X _ _).subset ha)
        ((subSlice_sublist Y _ _).subset (List.mem_reverse.mp hb))
    have hQnoZ : ∀ q ∈ (Qorig_k k).paths, ∀ v ∈ q.verts, v ∉ Z := by
      intro q hq v hv
      rw [← hQorig_eq] at hq
      rcases List.mem_ofFn.mp hq with ⟨t, rfl⟩
      exact hnoZ_k ⟨Lf.1 + t.1, by have := Rf.2; wr_omega⟩
        (Fin.mk_le_mk.mpr (by dsimp only [Lf]; wr_omega))
        (Fin.mk_le_mk.mpr (by have := t.2; dsimp only [Lf, Rf]; wr_omega)) v hv
    have hQpaths : ∀ q ∈ (Qorig_k k).paths, q.IsPathIn S.graph {v | v < n} {e | e < m} := by
      intro q hq
      rw [← hQorig_eq] at hq
      rcases List.mem_ofFn.mp hq with ⟨t, rfl⟩
      exact (D.hpO_path _).1
    refine ⟨by wr_omega, by wr_omega, hPlo, hPhi, hXQ_eq, hYQ_eq, hYQrev_eq, hXYnd,
      by rw [hPlo, D.hpO_first]; exact D.xs_mem_X Lf,
      by rw [hPhi, D.hpO_first]; exact D.xs_mem_X Rf,
      by rw [hPlo, hPhi, D.hpO_first, D.hpO_first]; exact le_of_lt (D.xs_idxOf_strictMono hS hcc hLR),
      List.mem_reverse.mpr hPhiY,
      List.mem_reverse.mpr hPloY,
      hYrev_ord,
      hQnoZ, hQpaths, hQlen, fun t => hQprops t, hQcc, hQpl_flip⟩
  -- Existence of a good block among `0 .. c - 1`
  have hex_good : ∃ k : Fin c,
      let lo := starts.getD k.1 0 + 20
      let hi := lo + w'
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
      let YQ := subSlice Y (Y.idxOf Plo.last) (Y.idxOf Phi.last)
      IsIsolatedTransaction SZ (Qblk_fin k) XQ YQ ∧ IsFlatTransaction SZ (Qblk_fin k) XQ YQ.reverse := by
    have hgood := D.ccStrip_exists_good_clean_block hS hCyl hOT hp5 hw'2 hps hnoKp Z 𝒴
      (fun k => starts.getD k.1 0) hZ_CI0 hH_noZ hpO_noZ hno_jumps hst_hi hst_sep hst_clean
      Qblk_fin (fun k => (hblk_info k.1 k.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun k t => (hblk_info k.1 k.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t)
      (fun k => by
        have hi := hblk_info k.1 k.2
        have h1 := hi.2.2.2.2.1
        have h2 := hi.2.2.2.2.2.1
        have h3 := hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [h1, h2] at h3; exact h3)
    rcases hgood with ⟨k, hIso, hFlat⟩
    have hi := hblk_info k.1 k.2
    refine ⟨k, hi.2.2.2.2.1.symm ▸ hi.2.2.2.2.2.1.symm ▸ hIso,
               hi.2.2.2.2.1.symm ▸ hi.2.2.2.2.2.1.symm ▸ hFlat⟩
  -- Arithmetic bounds for `c := (p - 3) * (p - 4) / 2`
  have hp_fit : p < 2 ^ w := by
    have : p ≤ p ^ 3 := by rw [hp3_eq]; wr_nlinarith
    wr_omega
  have hprod_lt : (p - 3) * (p - 4) < 2 ^ w := by
    have h1 : (p - 3) * (p - 4) ≤ p * p := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have h2 : p * p ≤ p * p * p := Nat.le_mul_of_pos_right _ (by wr_omega)
    rw [← hp3_eq] at h2; wr_omega
  have hc_lt_w : c < 2 ^ w := by wr_omega
  sep_step -- c
  have hc1_eq : c_1 = c := hc_1; subst hc1_eq
  sep_step -- found := 0
  sep_step -- hp := curHp
  sep_step -- sk := 0
  sep_step -- lo := 0
  sep_step -- hi := 0
  have hinit_mem : Assn.block outBuf (flatBlockOutSpace n m sLen) * Assn.block winOut 1 =
      ccFgLoopMem outBuf winOut hp_1 S Z P_o X Y starts w' 0 0 := by
    simp [ccFgLoopMem, n, m, sLen]
  sep_apply hinit_mem
  have hslot_le : c * slot ≤ flatTransHeapSlot C_disk n m sLen p :=
    Nat.mul_le_mul_right slot (le_of_lt hc_lt)
  let stepCost := flatBlockTestCost C_disk n m sLen P.encode.length + 80
  let loopInvP (k found curHp' winK avail : ℕ) : Prop :=
    k ≤ c ∧ (found = 0 ∨ found = 1) ∧
    (c - k) * slot ≤ avail ∧ curHp' + avail ≤ hp_1 + flatTransHeapSlot C_disk n m sLen p ∧
    (found = 0 → ∀ j < k,
      let lo := starts.getD j 0 + 20
      let hi := lo + w'
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
      let YQ := subSlice Y (Y.idxOf Plo.last) (Y.idxOf Phi.last)
      ¬ (IsIsolatedTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ ∧
         IsFlatTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ.reverse)) ∧
    (found = 1 → winK < k ∧
      let lo := starts.getD winK 0 + 20
      let hi := lo + w'
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
      let YQ := subSlice Y (Y.idxOf Plo.last) (Y.idxOf Phi.last)
      IsIsolatedTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ ∧
      IsFlatTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ.reverse)
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let found := st.1
    let curHp' := st.2.1
    let sk_t := st.2.2.1
    let lo_t := st.2.2.2.1
    let hi_t := st.2.2.2.2.1
    let winK := st.2.2.2.2.2.1
    let avail := st.2.2.2.2.2.2
    ⟨[g, o, nb, sp, sLen, xp, X.length, yp, Y.length, txWork, zp, stPtr, p, w',
        outBuf, blkScr, winOut, hp_1, c, found, curHp', sk_t, lo_t, hi_t, k],
      loopInvP k found curHp' winK avail,
      (c - k) * stepCost + 20,
      [Assn.list g S.graph.encode, Assn.adj o nb n (incNbrList S.graph),
       Assn.list sp (letterFlipSites S.sites X Y), Assn.list xp X, Assn.list yp Yrev,
       Assn.list txWork P_o.encode, Assn.list zp M_Z, Assn.list stPtr startsFull,
       Assn.block blkScr (flatBlockScratchSpace n m sLen),
       ccFgLoopMem outBuf winOut curHp' S Z P_o X Y starts w' found winK,
       Assn.free curHp' (avail + rem)]⟩)
    with ⟨found, curHp', sk_t, lo_t, hi_t, winK, avail⟩
  · -- Loop body at iteration `k < c`
    obtain ⟨hk_le, hf01, havail_ge, hhp_le, hf0, hf1⟩ := hinv
    have hck_pos : 1 ≤ c - k := by wr_omega
    have hck_eq : c - k = 1 + (c - (k + 1)) := by wr_omega
    have hstep_cost : (c - k) * stepCost = stepCost + (c - (k + 1)) * stepCost := by
      rw [hck_eq, Nat.add_mul, one_mul]
    have hslot_ge : slot ≤ avail := by
      have : 1 * slot ≤ (c - k) * slot := Nat.mul_le_mul_right slot hck_pos
      wr_omega
    have hslot_rem : (c - (k + 1)) * slot ≤ avail - slot := by
      have : (c - k) * slot = slot + (c - (k + 1)) * slot := by rw [hck_eq, Nat.add_mul, one_mul]
      wr_omega
    sep_step -- if found == 0
    · have hfound0 : found = 0 := hcond
      subst hfound0
      have hmem0 : ccFgLoopMem outBuf winOut curHp' S Z P_o X Y starts w' 0 winK =
          Assn.block outBuf (flatBlockOutSpace n m sLen) * Assn.block winOut 1 := by
        simp [ccFgLoopMem, n, m, sLen]
      sep_apply hmem0
      have hk_st : k < startsFull.length := by wr_omega
      have hst_get : startsFull[k]'hk_st = starts.getD k 0 := by
        have hk_s : k < starts.length := by wr_omega
        simp only [startsFull, List.getElem_append_left hk_s, List.getD_eq_getElem _ _ hk_s]
      have hbi := hblk_info k hhi
      have hsk_hi := hst_hi ⟨k, by wr_omega⟩
      dsimp only at hbi hsk_hi
      have hlo_fit : starts.getD k 0 + 20 < 2 ^ w := by wr_omega
      have hhi_fit : starts.getD k 0 + 20 + w' < 2 ^ w := by wr_omega
      sep_step -- sk := mem[starts + k]
      simp only [hst_get]
      sep_step -- lo := sk + 20
      sep_step -- hi := lo + wPrime
      have hfree_eq : avail + rem = slot + ((avail - slot) + rem) := by wr_omega
      have hfree_rw : Assn.free curHp' (avail + rem) =
          Assn.free curHp' (slot + ((avail - slot) + rem)) := by rw [hfree_eq]
      sep_apply hfree_rw
      have hhp_test : curHp' + C_disk * (Sflip.graph.n + Sflip.graph.m + Sflip.sites.length + 1) +
          ((avail - slot) + rem) < 2 ^ w := by
        rw [hSflip_sLen]; dsimp only [Sflip, letterFlipSociety, slot, n, m, sLen] at hhp_le hslot_ge ⊢; wr_omega
      have htx_fit' : txWork + P_o.encode.length < 2 ^ w := by rw [hP_o_enc]; exact htxfit
      have hQ_sub_eq : (P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20)) =
          (Qorig_k k).paths := by
        simp only [Qorig_k, Nat.add_sub_cancel_left]
      have hQ_eq : (⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩ : Transaction) =
          Qorig_k k := congrArg Transaction.mk hQ_sub_eq
      have hPl_k : IsPlanarWithSegments SZflip
          (canonicalLiftTx Sflip.graph Z ⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩)
          (subSlice X (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).first)
            (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).first))
          (subSlice Yrev (Yrev.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).last)
            (Yrev.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).last)) := by
        rw [hQ_eq]; exact hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hQnoZ_k : ∀ q ∈ (⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩ : Transaction).paths,
          ∀ v ∈ q.verts, v ∉ Z := by rw [hQ_eq]; exact hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hQpaths_k : ∀ q ∈ (⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩ : Transaction).paths,
          q.IsPathIn Sflip.graph {v | v < Sflip.graph.n} {e | e < Sflip.graph.m} := by
        rw [hQ_eq]; exact hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hYQrev_k := hbi.2.2.2.2.2.2.1
      have hXYnd_k := hbi.2.2.2.2.2.2.2.1
      have hPloX_k := hbi.2.2.2.2.2.2.2.2.1
      have hPhiX_k := hbi.2.2.2.2.2.2.2.2.2.1
      have hXord_k := hbi.2.2.2.2.2.2.2.2.2.2.1
      have hPhiY_k := hbi.2.2.2.2.2.2.2.2.2.2.2.1
      have hPloY_k := hbi.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hYord_k := hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hout_rw : Assn.block outBuf (flatBlockOutSpace n m sLen) =
          Assn.block outBuf (flatBlockOutSpace Sflip.graph.n Sflip.graph.m Sflip.sites.length) := by
        rw [hSflip_sLen]; rfl
      have hscr_rw : Assn.block blkScr (flatBlockScratchSpace n m sLen) =
          Assn.block blkScr (flatBlockScratchSpace Sflip.graph.n Sflip.graph.m Sflip.sites.length) := by
        rw [hSflip_sLen]; rfl
      have hfree_rw2 : Assn.free curHp' (slot + ((avail - slot) + rem)) =
          Assn.free curHp' (C_disk * (Sflip.graph.n + Sflip.graph.m + Sflip.sites.length + 1) +
            ((avail - slot) + rem)) := by
        rw [hSflip_sLen]; rfl
      have hadj_rw : Assn.adj o nb n (incNbrList S.graph) =
          Assn.adj o nb Sflip.graph.n (incNbrList Sflip.graph) := rfl
      have hg_rw : Assn.list g S.graph.encode = Assn.list g Sflip.graph.encode := rfl
      have hsp_rw : Assn.list sp (letterFlipSites S.sites X Y) = Assn.list sp Sflip.sites := rfl
      sep_apply hout_rw
      sep_apply hscr_rw
      sep_apply hfree_rw2
      sep_apply hadj_rw
      sep_apply hg_rw
      sep_apply hsp_rw
      have hsp_flip_fit : sp + Sflip.sites.length < 2 ^ w := by rw [hSflip_sLen]; exact hspfit
      have hyp_rev_fit : yp + Yrev.length < 2 ^ w := by rw [hYrev_len]; exact hypfit
      have hout_flip_fit : outBuf + flatBlockOutSpace Sflip.graph.n Sflip.graph.m Sflip.sites.length < 2 ^ w := by
        rw [hSflip_sLen]; exact houtfit
      have hscr_flip_fit : blkScr + flatBlockScratchSpace Sflip.graph.n Sflip.graph.m Sflip.sites.length < 2 ^ w := by
        rw [hSflip_sLen]; exact hscrfit
      have hMZ_flip : M_Z.length = Sflip.graph.n := hMZlen
      have hg_flip_fit : g + Sflip.graph.encode.length < 2 ^ w := hgfit
      have ho_flip_fit : o + Sflip.graph.n + 1 < 2 ^ w := hofit
      have hnb_flip_fit : nb + (Sflip.graph.m + Sflip.graph.m) < 2 ^ w := by
        dsimp only [Sflip, letterFlipSociety]; wr_omega
      have hzp_flip_fit : zp + Sflip.graph.n < 2 ^ w := hzpfit
      sep_step from (⟨Sflip, Z, X, Yrev, P_o, starts.getD k 0 + 20, starts.getD k 0 + 20 + w', M_Z,
          (avail - slot) + rem⟩ : BlockTestInput) with _ _ _ _ hfl01 hfl_iff hnewHp_le
      sep_apply hscr_rw.symm
      sep_apply hadj_rw.symm
      sep_apply hg_rw.symm
      sep_apply hsp_rw.symm
      -- Rewrite `YQrev = YQ.reverse`, `Isolated`, `Flat`, and `flatBlockHitOut` back to `S`
      rw [hYQrev_k] at hfl_iff
      dsimp only [Sflip] at hfl_iff
      rw [ccStrip_isolated_iff_flip hXsub hYsub, ccStrip_flat_iff_flip hXsub hYsub] at hfl_iff
      rcases hfl01 with rfl | rfl
      · -- Miss (`flag = 0`)
        rw [ite_eq_right (by wr_omega)]
        sep_step
        sep_step
        have hmiss_rw : Assn.block (outBuf + 3) (5 + 2 * Sflip.sites.length + 2 * Sflip.graph.n + 2 * Sflip.graph.m) =
            Assn.block (outBuf + 3) (5 + 2 * sLen + 2 * n + 2 * m) := by
          rw [hSflip_sLen]; rfl
        sep_apply hmiss_rw
        sep_apply (ccFgTestOutMiss_collapse outBuf n m sLen)
        have hmem_back : Assn.block outBuf (flatBlockOutSpace n m sLen) * Assn.block winOut 1 =
            ccFgLoopMem outBuf winOut hp_2 S Z P_o X Y starts w' 0 winK := by
          simp [ccFgLoopMem, n, m, sLen]
        sep_apply hmem_back
        have hnot_k : ¬ (IsIsolatedTransaction SZ
            (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩)
            (subSlice X (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).first)
              (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).first))
            (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).last)
              (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).last)) ∧
            IsFlatTransaction SZ
            (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩)
            (subSlice X (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).first)
              (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).first))
            (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).last)
              (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).last)).reverse) := by
          intro h; exact absurd (hfl_iff.mpr h) (by wr_omega)
        have hf0_next : ∀ j < k + 1,
            let lo := starts.getD j 0 + 20
            let hi := lo + w'
            let Plo := P_o.paths.getD lo ⟨[], []⟩
            let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
            let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
            let YQ := subSlice Y (Y.idxOf Plo.last) (Y.idxOf Phi.last)
            ¬ (IsIsolatedTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ ∧
               IsFlatTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ.reverse) := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hf0 rfl j hlt
          · exact hnot_k
        have hhp_next : hp_2 + (avail - slot) ≤ hp_1 + flatTransHeapSlot C_disk n m sLen p := by
          rw [hSflip_sLen] at hnewHp_le
          dsimp only [Sflip, letterFlipSociety, slot, n, m, sLen] at hnewHp_le hslot_ge hhp_le ⊢; wr_omega
        sep_exists (0, hp_2, starts.getD k 0, starts.getD k 0 + 20, starts.getD k 0 + 20 + w', winK, avail - slot)
        · have hz : ((c : ℤ) - k) * stepCost - ((c : ℤ) - ((k : ℤ) + 1)) * stepCost = stepCost := by ring
          rw [hP_o_enc, hSflip_sLen] at *
          push_cast at hz ⊢
          dsimp only [Sflip, letterFlipSociety, stepCost, n, m, sLen] at hz ⊢; wr_omega
        · exact ⟨by wr_omega, Or.inl rfl, hslot_rem, hhp_next, fun _ => hf0_next, fun h => by wr_omega⟩
      · -- Hit (`flag = 1`)
        have hIsoFlat := hfl_iff.mp rfl
        rw [ite_eq_left rfl, hYQrev_k]
        have hhit_flip : flatBlockHitOut outBuf hp_2 Sflip Z
            (canonicalLiftTx Sflip.graph Z ⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩)
            (subSlice X (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).first)
              (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).first))
            (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).last)
              (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).last)).reverse =
            flatBlockHitOut outBuf hp_2 S Z
            (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩)
            (subSlice X (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).first)
              (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).first))
            (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).last)
              (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).last)).reverse :=
          ccStrip_flatBlockHitOut_flip_eq hS hXseg hYseg hXYdisj _ _ _
        sep_apply hhit_flip
        sep_apply (ccFgBlockHitOut_pull_flag outBuf hp_2 S Z _ _ _)
        sep_step
        sep_apply (ccFgBlockHitOut_pull_flag outBuf hp_2 S Z _ _ _).symm
        have hwin_un : Assn.block winOut 1 = ⨆ v, (winOut ↦ v) * Assn.block (winOut + 1) 0 :=
          Assn.block_succ winOut 0
        sep_apply hwin_un; simp only [Assn.block_zero]
        sep_step
        sep_step
        have hmem_hit : flatBlockHitOut outBuf hp_2 S Z
              (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩)
              (subSlice X (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).first)
                (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).first))
              (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).last)
                (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).last)).reverse *
            (winOut ↦ (starts.getD k 0 + 20)) =
            ccFgLoopMem outBuf winOut hp_2 S Z P_o X Y starts w' 1 k := by
          simp [ccFgLoopMem]
        sep_apply hmem_hit
        have hhp_next : hp_2 + (avail - slot) ≤ hp_1 + flatTransHeapSlot C_disk n m sLen p := by
          rw [hSflip_sLen] at hnewHp_le
          dsimp only [Sflip, letterFlipSociety, slot, n, m, sLen] at hnewHp_le hslot_ge hhp_le ⊢; wr_omega
        sep_exists (1, hp_2, starts.getD k 0, starts.getD k 0 + 20, starts.getD k 0 + 20 + w', k, avail - slot)
        · have hz : ((c : ℤ) - k) * stepCost - ((c : ℤ) - ((k : ℤ) + 1)) * stepCost = stepCost := by ring
          rw [hP_o_enc, hSflip_sLen] at *
          push_cast at hz ⊢
          dsimp only [Sflip, letterFlipSociety, stepCost, n, m, sLen] at hz ⊢; wr_omega
        · exact ⟨by wr_omega, Or.inr rfl, hslot_rem, hhp_next, fun h => by wr_omega, fun _ => ⟨by wr_omega, hIsoFlat⟩⟩
    · -- `found = 1`: skip
      have hfound1 : found = 1 := by wr_omega
      subst hfound1
      have ⟨hwinK_lt, hwinK_good⟩ := hf1 rfl
      have havail_next : (c - (k + 1)) * slot ≤ avail := le_trans (Nat.mul_le_mul_right slot (by wr_omega)) havail_ge
      sep_step
      exact ⟨by wr_omega, Or.inr rfl, havail_next, hhp_le, fun h => by wr_omega, fun _ => ⟨by wr_omega, hwinK_good⟩⟩
  · -- After loop (`k = c`): `found = 1`
    obtain ⟨_, hf01, _, hhp_le, hf0, hf1⟩ := hinv
    have hfound1 : found = 1 := by
      rcases hf01 with rfl | rfl
      · rcases hex_good with ⟨k0, hI0, hF0⟩
        have hnot := hf0 rfl k0.1 k0.2
        dsimp only at hnot
        have hsub : (P_o.paths.drop (starts.getD k0.1 0 + 20)).take (starts.getD k0.1 0 + 20 + w' - (starts.getD k0.1 0 + 20)) =
            (Qorig_k k0.1).paths := by simp [Qorig_k]
        have hqeq : (⟨(P_o.paths.drop (starts.getD k0.1 0 + 20)).take (starts.getD k0.1 0 + 20 + w' - (starts.getD k0.1 0 + 20))⟩ : Transaction) =
            Qorig_k k0.1 := congrArg Transaction.mk hsub
        rw [hqeq] at hnot
        exact (hnot ⟨hI0, hF0⟩).elim
      · rfl
    subst hfound1
    obtain ⟨hwinK_lt, hIsoW, hFlatW⟩ := hf1 rfl
    have hbiW := hblk_info winK hwinK_lt
    dsimp only at hbiW
    have hQsubW : (P_o.paths.drop (starts.getD winK 0 + 20)).take (starts.getD winK 0 + 20 + w' - (starts.getD winK 0 + 20)) =
        (Qorig_k winK).paths := by simp [Qorig_k]
    have hQeqW : (⟨(P_o.paths.drop (starts.getD winK 0 + 20)).take (starts.getD winK 0 + 20 + w' - (starts.getD winK 0 + 20))⟩ : Transaction) =
        Qorig_k winK := congrArg Transaction.mk hQsubW
    have hCcW : IsCrosscapWithSegments SZ
        (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop (starts.getD winK 0 + 20)).take (starts.getD winK 0 + 20 + w' - (starts.getD winK 0 + 20))⟩)
        (subSlice X (X.idxOf (P_o.paths.getD (starts.getD winK 0 + 20) ⟨[], []⟩).first)
          (X.idxOf (P_o.paths.getD (starts.getD winK 0 + 20 + w' - 1) ⟨[], []⟩).first))
        (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD winK 0 + 20) ⟨[], []⟩).last)
          (Y.idxOf (P_o.paths.getD (starts.getD winK 0 + 20 + w' - 1) ⟨[], []⟩).last)) := by
      rw [hQeqW]; exact hbiW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hPostW : CcFlatFindGoodPost
        ⟨⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩, M_Z, starts, 𝒴, rem⟩ winK :=
      ⟨⟨hwinK_lt, hbiW.2.1, hCcW, hIsoW, hFlatW⟩⟩
    have hmem_un : ccFgLoopMem outBuf winOut curHp' S Z P_o X Y starts w' 1 winK =
        flatBlockHitOut outBuf curHp' S Z
          (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop (starts.getD winK 0 + 20)).take (starts.getD winK 0 + 20 + w' - (starts.getD winK 0 + 20))⟩)
          (subSlice X (X.idxOf (P_o.paths.getD (starts.getD winK 0 + 20) ⟨[], []⟩).first)
            (X.idxOf (P_o.paths.getD (starts.getD winK 0 + 20 + w' - 1) ⟨[], []⟩).first))
          (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD winK 0 + 20) ⟨[], []⟩).last)
            (Y.idxOf (P_o.paths.getD (starts.getD winK 0 + 20 + w' - 1) ⟨[], []⟩).last)).reverse *
        (winOut ↦ (starts.getD winK 0 + 20)) := by
      simp [ccFgLoopMem]
    sep_apply hmem_un
    have hfree_drop : Assn.free curHp' (avail + rem) =
        Assn.free curHp' rem * Assn.free (curHp' + rem) avail := by
      rw [Nat.add_comm, ccFg_free_split]
    sep_apply hfree_drop
    dsimp only [n, m, sLen] at hhp_le
    sep_run
  · -- Init credits (`k = 0`)
    have hc_mul : c * (stepCost + 20) ≤ p ^ 3 * (stepCost + 20) :=
      Nat.mul_le_mul_right (stepCost + 20) (le_of_lt hc_lt)
    have hsplit1 : c * (stepCost + 20) = c * stepCost + 20 * c := by ring
    have hsplit2 : p ^ 3 * (stepCost + 20) = p ^ 3 * (flatBlockTestCost C_disk n m sLen P.encode.length + 100) := by
      dsimp only [stepCost]
    dsimp only [flatFindGoodBlockCost, stepCost, n, m, sLen] at hc_mul hsplit1 hsplit2 ⊢
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
    try wr_omega
  · -- Init fact (`k = 0`)
    exact ⟨Nat.zero_le c, Or.inl rfl, hslot_le, le_rfl, fun _ j hj => by wr_omega, fun h => by wr_omega⟩

end

end MinorDecomp.Wall
