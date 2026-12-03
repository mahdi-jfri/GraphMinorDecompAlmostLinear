module

public import MinorDecomp.Wall.StripCutsCrosscapLabels
public import MinorDecomp.Wall.FlatTransAlgoJumpElimPasses
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith

/-!
# Crosscap Specification for `flatPrepareInnerLabels`

Proves that the **existing** planar Word-RAM procedure `flatPrepareInnerLabels`
(`MinorDecomp/Wall/FlatTransAlgoJumpElimPasses.lean`) also meets
`ccStripPrepareInnerLabelsSpec` for any `CrosscapOrthTransData` without modification.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Ghost input bundle for `flatPrepareInnerLabels` in the crosscap case. -/
structure CcFlatPrepInput where
  S : Society
  R : Rendition
  T : TracedMap S R
  hR : R.IsRendition S
  arcChoice : Fin R.cells.length → Bool
  s : ℕ
  hs : 0 < s
  C : Fin s → Cycle
  hN : T.IsNest hR C
  P : Transaction
  X : List ℕ
  Y : List ℕ
  D : CrosscapOrthTransData T hR arcChoice hs hN P X Y P.paths.length

/-- Crosscap specification for the existing `flatPrepareInnerLabels` Word-RAM procedure. -/
def ccStripPrepareInnerLabelsSpec (w : ℕ) : Spec CcFlatPrepInput where
  pre := fun x args =>
    let r0 : Fin x.s := ⟨0, x.hs⟩
    ⨆ (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (labOut : ℕ) (hp : ℕ),
    ⌜args = [tx, xPtr, x.X.length, r0Ptr, (x.C r0).verts.length, x.S.graph.n, labOut, hp] ∧
      x.S.IsValid ∧ IsCrosscapWithSegments x.S x.P x.X x.Y ∧ 3 ≤ x.P.paths.length ∧
      tx + x.P.encode.length < 2 ^ w ∧ xPtr + x.X.length < 2 ^ w ∧
      r0Ptr + (x.C r0).verts.length < 2 ^ w ∧ labOut + x.S.graph.n < 2 ^ w ∧
      hp + flatPrepSpace x.S.graph.n x.P.paths.length (x.C r0).verts.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tx x.P.encode * Assn.list xPtr x.X * Assn.list r0Ptr (x.C r0).verts *
      Assn.free labOut x.S.graph.n *
      Assn.free hp (flatPrepSpace x.S.graph.n x.P.paths.length (x.C r0).verts.length)
  post := fun x args ret =>
    let r0 : Fin x.s := ⟨0, x.hs⟩
    ⨆ (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (labOut : ℕ) (hp : ℕ),
    ⌜args = [tx, xPtr, x.X.length, r0Ptr, (x.C r0).verts.length, x.S.graph.n, labOut, hp] ∧ ret = 0⌝ *
      Assn.list tx (Transaction.encode ⟨List.ofFn x.D.pO⟩) *
      Assn.list xPtr x.X * Assn.list r0Ptr (x.C r0).verts *
      Assn.list labOut x.D.ccStripInnerColumnLabels *
      Assn.block hp (flatPrepSpace x.S.graph.n x.P.paths.length (x.C r0).verts.length)

end

public section

private lemma ccPrep_path_first_mem' {Q : Path} (h : Q.verts ≠ []) : Q.first ∈ Q.verts := by
  cases hv : Q.verts with
  | nil => exact (h hv).elim
  | cons _ _ => simp [Path.first, hv]

private theorem ccPrep_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private theorem ccPrep_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private theorem ccPrep_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block List.length_replicate

private theorem ccPrep_block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma ccPrep_tx_len_le_encode (P : Transaction) :
    1 + P.paths.length ≤ P.encode.length := by
  have haux : ∀ qs : List Path, qs.length ≤ (qs.flatMap Path.encode).length := by
    intro qs
    induction qs with
    | nil => simp
    | cons Q qs ih =>
      have hQ : 1 ≤ Q.encode.length := by simp [Path.encode, encList]
      simp only [List.length_cons, List.flatMap_cons, List.length_append]; wr_omega
  simp only [Transaction.encode, List.length_cons]
  have := haux P.paths; wr_omega

private lemma ccPrep_collapse {hp n w rLen : ℕ}
    {mX contacts x0Mark rDst pathLab : List ℕ}
    (hmX : mX.length = n) (hct : contacts.length = 4 * w)
    (hx0 : x0Mark.length = n) (hrD : rDst.length = rLen) (hpL : pathLab.length = n) :
    Assn.block hp 4 *
      Assn.list (hp + 4) mX *
      Assn.list (hp + 4 + n) contacts *
      Assn.block (hp + 4 + n + 4 * w) 3 *
      Assn.list (hp + 4 + n + 4 * w + 3) x0Mark *
      Assn.block (hp + 4 + n + 4 * w + 3 + n) rLen *
      Assn.list (hp + 4 + n + 4 * w + 3 + n + rLen) rDst *
      Assn.list (hp + 4 + n + 4 * w + 3 + n + rLen + rLen) pathLab ≤
      Assn.block hp (flatPrepSpace n w rLen) := by
  have h1 : Assn.list (hp + 4) mX ≤ Assn.block (hp + 4) n := Assn.list_le_block hmX
  have h2 : Assn.list (hp + 4 + n) contacts ≤ Assn.block (hp + 4 + n) (4 * w) := Assn.list_le_block hct
  have h3 : Assn.list (hp + 4 + n + 4 * w + 3) x0Mark ≤
      Assn.block (hp + 4 + n + 4 * w + 3) n := Assn.list_le_block hx0
  have h4 : Assn.list (hp + 4 + n + 4 * w + 3 + n + rLen) rDst ≤
      Assn.block (hp + 4 + n + 4 * w + 3 + n + rLen) rLen := Assn.list_le_block hrD
  have h5 : Assn.list (hp + 4 + n + 4 * w + 3 + n + rLen + rLen) pathLab ≤
      Assn.block (hp + 4 + n + 4 * w + 3 + n + rLen + rLen) n := Assn.list_le_block hpL
  calc _ ≤ Assn.block hp 4 *
        Assn.block (hp + 4) n *
        Assn.block (hp + 4 + n) (4 * w) *
        Assn.block (hp + 4 + n + 4 * w) 3 *
        Assn.block (hp + 4 + n + 4 * w + 3) n *
        Assn.block (hp + 4 + n + 4 * w + 3 + n) rLen *
        Assn.block (hp + 4 + n + 4 * w + 3 + n + rLen) rLen *
        Assn.block (hp + 4 + n + 4 * w + 3 + n + rLen + rLen) n :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le le_rfl h1) h2) le_rfl) h3) le_rfl) h4) h5
    _ = Assn.block hp (flatPrepSpace n w rLen) := by
      rw [ccPrep_block_merge (by wr_omega), ccPrep_block_merge (by wr_omega), ccPrep_block_merge (by wr_omega),
        ccPrep_block_merge (by wr_omega), ccPrep_block_merge (by wr_omega), ccPrep_block_merge (by wr_omega),
        ccPrep_block_merge (by wr_omega)]
      exact congrArg (Assn.block hp) (by simp only [flatPrepSpace]; wr_omega)

/-- The **existing** `flatPrepareInnerLabels` Word-RAM procedure also meets
`ccStripPrepareInnerLabelsSpec` for crosscap transactions without modification. -/
theorem ccStripPrepareInnerLabels_meets {w : ℕ} {prog : Program}
    {f markRingP orientTxP prepRingP readWitP alignRingP buildLabP : ℕ}
    (hp : prog.procs[f]? = some (flatPrepareInnerLabels markRingP orientTxP prepRingP readWitP alignRingP buildLabP))
    (hmark : Meets w prog markRingP ((flatMarkRingSpec w).withCost fun x _ => 14 * x.1.length + 50 * x.2.length + 80))
    (horient : Meets w prog orientTxP ((flatOrientTransactionSpec w).withCost fun x _ => 300 * x.1.encode.length + 50))
    (hprep : Meets w prog prepRingP ((flatPrepareRingSpec w).withCost fun x _ =>
      14 * x.2.2.1.length + 50 * x.2.1.length + 600 * x.1.encode.length + 180))
    (hwit : Meets w prog readWitP ((flatReadAlignWitnessesSpec w).withCost fun x _ =>
      14 * x.2.1.length + 50 * x.1.encode.length + 450))
    (halign : Meets w prog alignRingP ((flatAlignRingSpec w).withCost fun x _ => 300 * x.1.length + 350))
    (hbuild : Meets w prog buildLabP ((flatBuildColumnLabelsSpec w).withCost fun (P, ring, old, _, _) _ =>
      40 * old.length + 60 * ring.length + 500 * P.encode.length + 300)) :
    Meets w prog f ((ccStripPrepareInnerLabelsSpec w).withCost fun x _ =>
      flatPrepCost x.S.graph.n x.X.length (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length) := by
  sep_enter ⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩ with
    hS hC hw3 htxfit hxfit hr0fit hlabfit hhpfit hw1
  wr_set r0 : Fin s := ⟨0, hs⟩
  wr_set rLen := (C r0).verts.length
  wr_set n := S.graph.n
  let pw := P.paths.length
  wr_set Qtx : Transaction := ⟨List.ofFn D.pO⟩
  wr_set target := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hQtx_len : Qtx.paths.length = pw := by simp [Qtx, pw]
  have hQtx_enc : Qtx.encode.length = P.encode.length := by
    have hmarksX_len : (markSlicePrefix X (List.replicate n 0) 0 X.length).length = n := by
      simp [length_markSlicePrefix]
    have heq := ccPrep_orient_tx_eq_pO D hC (markSlicePrefix X (List.replicate n 0) 0 X.length) hmarksX_len
      (fun v hv => by rw [flatMarkRing_getD n X v hv]; split_ifs with hm <;> simp [hm])
    have h1 := congrArg List.length heq
    rw [← h1]
    simp only [Transaction.encode, List.length_cons, flatOrientedPaths_encode_length]
  have hPenc_pos : 0 < P.encode.length := by have := ccPrep_tx_len_le_encode P; wr_omega
  have htx0 : P.encode[0]'hPenc_pos = pw := rfl
  have hX_lt : ∀ v ∈ X, v < n := fun v hv => hS.2.2 v (isSegmentList_subset hC.2.2.1 v hv)
  have hr0_lt : ∀ v ∈ (C r0).verts, v < n := fun v hv => (hN.grounded r0).1.2.2.2.2.1 v hv
  have hP_verts : ∀ Q ∈ P.paths, Q.verts ≠ [] ∧ Q.first < n := fun Q hQ => by
    have hQp := hC.1.1 Q hQ
    exact ⟨hQp.1.1, hQp.1.2.2.2.1 _ (ccPrep_path_first_mem' hQp.1.1)⟩
  have hsp_eq : flatPrepSpace n pw rLen =
      4 + (n + (4 * pw + (3 + (n + (rLen + (rLen + n)))))) := by
    simp only [flatPrepSpace]; wr_omega
  have hhpfit' : hp_1 + (4 + (n + (4 * pw + (3 + (n + (rLen + (rLen + n))))))) < 2 ^ w :=
    hsp_eq ▸ hhpfit
  sep_apply (congrArg (Assn.free hp_1) hsp_eq)
  sep_apply ccPrep_free_split hp_1 4 (n + (4 * pw + (3 + (n + (rLen + (rLen + n))))))
  sep_apply ccPrep_free_split (hp_1 + 4) n (4 * pw + (3 + (n + (rLen + (rLen + n)))))
  sep_apply ccPrep_free_split (hp_1 + 4 + n) (4 * pw) (3 + (n + (rLen + (rLen + n))))
  sep_apply ccPrep_free_split (hp_1 + 4 + n + 4 * pw) 3 (n + (rLen + (rLen + n)))
  sep_apply ccPrep_free_split (hp_1 + 4 + n + 4 * pw + 3) n (rLen + (rLen + n))
  sep_apply ccPrep_free_split (hp_1 + 4 + n + 4 * pw + 3 + n) rLen (rLen + n)
  sep_apply ccPrep_free_split (hp_1 + 4 + n + 4 * pw + 3 + n + rLen) rLen n
  sep_apply ccPrep_free_le_block hp_1 4
  sep_apply ccPrep_free_le_block (hp_1 + 4 + n) (4 * pw)
  sep_apply ccPrep_free_le_block (hp_1 + 4 + n + 4 * pw) 3
  sep_step
  rw [htx0] at hw_1; subst hw_1
  have hpw4 : pw + pw + pw + pw < 2 ^ w := by dsimp only [pw, flatPrepSpace] at *; wr_omega
  sep_step
  have hw4_eq : w4 = 4 * pw := by wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hmX_free : Assn.free (hp_1 + 4) n = Assn.list (hp_1 + 4) (List.replicate n 0) := rfl
  sep_apply hmX_free
  sep_step from (List.replicate n 0, X)
  simp only [List.length_replicate]
  wr_set marksX := markSlicePrefix X (List.replicate n 0) 0 X.length
  have hmarksX_len : marksX.length = n := by simp [marksX, length_markSlicePrefix]
  have hP_verts' : ∀ Q ∈ P.paths, Q.verts ≠ [] ∧ Q.first < marksX.length := fun Q hQ => by
    rw [hmarksX_len]; exact hP_verts Q hQ
  sep_step from (P, marksX)
  have hQtx_eq := ccPrep_orient_tx_eq_pO D hC marksX hmarksX_len
    (fun v hv => by rw [flatMarkRing_getD n X v hv]; split_ifs with hm <;> simp [hm])
  rw [hQtx_eq]
  have hprep_bounds : ∀ i (hi : i < Qtx.paths.length),
      let Q := Qtx.paths[i]'hi
      let b := D.ccStripContactBounds r0 i
      b.1 < b.2.1 ∧ b.2.1 < b.2.2.1 ∧ b.2.2.1 < b.2.2.2 ∧
      b.2.2.2 ≤ Q.verts.length ∧ (∀ v ∈ Q.verts, v < marksX.length) ∧
      ∀ j < Q.verts.length, Q.verts.getD j 0 ∈ (C r0).verts ↔
        (b.1 ≤ j ∧ j < b.2.1) ∨ (b.2.2.1 ≤ j ∧ j < b.2.2.2) := by
    intro i hi
    have hiw : i < P.paths.length := by simpa only [Qtx, List.length_ofFn] using hi
    dsimp only
    simp only [Qtx, List.getElem_ofFn, CrosscapOrthTransData.ccStripContactBounds, hiw, ↓reduceDIte]
    have hord := D.hxy_ord ⟨i, hiw⟩ r0
    refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      fun v hv => hmarksX_len ▸ (D.hpO_path ⟨i, hiw⟩).1.2.2.2.1 v hv, ?_⟩
    intro j hj
    rw [List.getD_eq_getElem _ _ hj, D.hxy_mem_C ⟨i, hiw⟩ r0 j hj]; wr_omega
  have hr0_lt' : ∀ v ∈ (C r0).verts, v < marksX.length := fun v hv => hmarksX_len.symm ▸ hr0_lt v hv
  sep_step from (Qtx, (C r0).verts, marksX, D.ccStripContactBounds r0)
  wr_set marksR0 := markSlicePrefix (C r0).verts (List.replicate marksX.length 0) 0 (C r0).verts.length
  have hmarksR0_len : marksR0.length = n := by simp [marksR0, length_markSlicePrefix, hmarksX_len]
  have hx0_free : Assn.free (hp_1 + 4 + n + 4 * pw + 3) n = Assn.list x0Mark (List.replicate n 0) := by
    rw [show x0Mark = hp_1 + 4 + n + 4 * pw + 3 by wr_omega]; rfl
  sep_apply hx0_free
  have hwit_bounds : ∀ i < 3,
      let Q := Qtx.paths.getD i ⟨[], []⟩
      (D.ccStripContactBounds r0 i).1 < (D.ccStripContactBounds r0 i).2.1 ∧
      (D.ccStripContactBounds r0 i).2.1 ≤ Q.verts.length ∧
      ∀ v ∈ Q.verts, v < (List.replicate n 0).length := by
    intro i hi3
    have hiw : i < P.paths.length := by wr_omega
    have hget : Qtx.paths.getD i ⟨[], []⟩ = D.pO ⟨i, hiw⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [Qtx, hiw])]; simp [Qtx]
    dsimp only; rw [hget]
    simp only [CrosscapOrthTransData.ccStripContactBounds, hiw, ↓reduceDIte, List.length_replicate]
    have ho := D.hxy_ord ⟨i, hiw⟩ r0
    exact ⟨by wr_omega, by wr_omega, fun v hv => (D.hpO_path ⟨i, hiw⟩).1.2.2.2.1 v hv⟩
  sep_step from (Qtx, List.replicate n 0, D.ccStripContactBounds r0)
  have hQ0 : Qtx.paths.getD 0 ⟨[], []⟩ = D.pO ⟨0, by wr_omega⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp [Qtx]; wr_omega)]; simp [Qtx]
  have hQ1 : Qtx.paths.getD 1 ⟨[], []⟩ = D.pO ⟨1, by wr_omega⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp [Qtx]; wr_omega)]; simp [Qtx]
  have hQ2 : Qtx.paths.getD 2 ⟨[], []⟩ = D.pO ⟨2, by wr_omega⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp [Qtx]; wr_omega)]; simp [Qtx]
  have hb0 : D.ccStripContactBounds r0 0 =
      (D.xLo ⟨0, by wr_omega⟩ r0, D.xHi ⟨0, by wr_omega⟩ r0 + 1, D.yLo ⟨0, by wr_omega⟩ r0, D.yHi ⟨0, by wr_omega⟩ r0 + 1) := by
    simp [CrosscapOrthTransData.ccStripContactBounds, show 0 < P.paths.length by wr_omega]
  have hb1 : D.ccStripContactBounds r0 1 =
      (D.xLo ⟨1, by wr_omega⟩ r0, D.xHi ⟨1, by wr_omega⟩ r0 + 1, D.yLo ⟨1, by wr_omega⟩ r0, D.yHi ⟨1, by wr_omega⟩ r0 + 1) := by
    simp [CrosscapOrthTransData.ccStripContactBounds, show 1 < P.paths.length by wr_omega]
  have hb2 : D.ccStripContactBounds r0 2 =
      (D.xLo ⟨2, by wr_omega⟩ r0, D.xHi ⟨2, by wr_omega⟩ r0 + 1, D.yLo ⟨2, by wr_omega⟩ r0, D.yHi ⟨2, by wr_omega⟩ r0 + 1) := by
    simp [CrosscapOrthTransData.ccStripContactBounds, show 2 < P.paths.length by wr_omega]
  simp only [hQ0, hQ1, hQ2, hb0, hb1, hb2, List.length_replicate]
  wr_set v0w := (D.pO ⟨0, by wr_omega⟩).verts.getD (D.xLo ⟨0, by wr_omega⟩ r0) 0
  wr_set v1w := (D.pO ⟨1, by wr_omega⟩).verts.getD (D.xLo ⟨1, by wr_omega⟩ r0) 0
  wr_set v2w := (D.pO ⟨2, by wr_omega⟩).verts.getD (D.xLo ⟨2, by wr_omega⟩ r0) 0
  wr_set x0M := flatLabelSlicePrefix (D.pO ⟨0, by wr_omega⟩).verts (List.replicate n 0)
    (D.xLo ⟨0, by wr_omega⟩ r0) 1 (D.xHi ⟨0, by wr_omega⟩ r0 + 1 - D.xLo ⟨0, by wr_omega⟩ r0)
  have hwout_list : Assn.list (contacts + w4) [v0w, v1w, v2w] =
      (contacts + w4 ↦ v0w) * (contacts + w4 + 1 ↦ v1w) * (contacts + w4 + 2 ↦ v2w) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]
    rw [show (1 + 1 : ℕ) = 2 by rfl]; ac_rfl
  sep_apply hwout_list
  sep_step; sep_step; sep_step
  have hwout_blk : (contacts + w4 ↦ v0w) * (contacts + w4 + 1 ↦ v1w) * (contacts + w4 + 2 ↦ v2w) ≤
      Assn.block (contacts + w4) 3 := by
    calc _ ≤ Assn.block (contacts + w4) 1 * Assn.block (contacts + w4 + 1) 1 * Assn.block (contacts + w4 + 2) 1 :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (ccPrep_pt_le_block _ _) (ccPrep_pt_le_block _ _)) (ccPrep_pt_le_block _ _)
      _ = Assn.block (contacts + w4) 3 := by rw [ccPrep_block_merge rfl, ccPrep_block_merge (by wr_omega)]
  sep_apply hwout_blk
  have hrTmp_free : Assn.free (hp_1 + 4 + n + 4 * pw + 3 + n) rLen =
      Assn.list (x0Mark + n) (List.replicate rLen 0) := by
    rw [show x0Mark + n = hp_1 + 4 + n + 4 * pw + 3 + n by wr_omega]; rfl
  have hrDst_free : Assn.free (hp_1 + 4 + n + 4 * pw + 3 + n + rLen) rLen = Assn.list rDst (List.replicate rLen 0) := by
    rw [show rDst = hp_1 + 4 + n + 4 * pw + 3 + n + rLen by wr_omega]; rfl
  sep_apply hrTmp_free
  sep_apply hrDst_free
  obtain ⟨htL3, hrot⟩ := ccPrep_ring0_rot_or_rev_aligned D hw3
  obtain ⟨hnd, hv0m, hv1m, hv2m, h01, h12, hx0b, hhi_ex⟩ := ccPrep_align_ring0_witnesses D hw3
  sep_step from ((C r0).verts, target, v0w, v1w, v2w, x0M, List.replicate rLen 0, List.replicate rLen 0)
  have hpL_free : Assn.free (hp_1 + 4 + n + 4 * pw + 3 + n + rLen + rLen) n =
      Assn.list (rDst + rLen) (List.replicate n 0) := by
    rw [show rDst + rLen = hp_1 + 4 + n + 4 * pw + 3 + n + rLen + rLen by wr_omega]; rfl
  have hlab_free : Assn.free labOut n = Assn.list labOut (List.replicate n 0) := rfl
  sep_apply hpL_free
  sep_apply hlab_free
  have htarget_len : target.length = rLen := by
    rcases hrot with ⟨k, hk | hk⟩ <;> have hlen := congrArg List.length hk <;>
      simp only [List.length_rotate, List.length_reverse] at hlen <;> simpa [target, rLen] using hlen.symm
  have htarget_lt : ∀ v ∈ target, v < (List.replicate n 0).length := fun v hv => by
    rw [List.length_replicate]
    exact (hN.grounded r0).1.2.2.2.2.1 v ((D.hringCyc_verts r0 v).mp (List.mem_rotate.mp hv))
  have hbuild_paths : ∀ i (hi : i < Qtx.paths.length),
      (D.ccStripContactBounds r0 i).1 ≤ (D.ccStripContactBounds r0 i).2.2.2 ∧
      (D.ccStripContactBounds r0 i).2.2.2 ≤ (Qtx.paths[i]'hi).verts.length ∧
      ∀ v ∈ (Qtx.paths[i]'hi).verts, v < (List.replicate n 0).length := fun i hi => by
    have hiw : i < P.paths.length := by simpa only [Qtx, List.length_ofFn] using hi
    simp only [Qtx, List.getElem_ofFn, CrosscapOrthTransData.ccStripContactBounds, hiw, ↓reduceDIte, List.length_replicate]
    have ho := D.hxy_ord ⟨i, hiw⟩ r0
    exact ⟨by wr_omega, by wr_omega, fun v hv => (D.hpO_path ⟨i, hiw⟩).1.2.2.2.1 v hv⟩
  sep_step from (Qtx, target, List.replicate n 0, List.replicate n 0, D.ccStripContactBounds r0)
  have hinner_eq : flatLabelTransactionPrefix Qtx (List.replicate (List.replicate n 0).length 0)
      (D.ccStripContactBounds r0) Qtx.paths.length = D.ccStripInnerPathLabels := by
    simp only [Qtx, List.length_replicate, List.length_ofFn, CrosscapOrthTransData.ccStripInnerPathLabels]; rfl
  have hcol_eq : flatRingLabelsPrefix target
      (flatLabelTransactionPrefix Qtx (List.replicate (List.replicate n 0).length 0)
        (D.ccStripContactBounds r0) Qtx.paths.length)
      (flatLabelTransactionPrefix Qtx (List.replicate (List.replicate n 0).length 0)
        (D.ccStripContactBounds r0) Qtx.paths.length) target.length =
      D.ccStripInnerColumnLabels := by
    rw [hinner_eq]; rfl
  rw [hcol_eq]
  have hcol_ws := ccPrep_collapse (hp := hp_1) (n := n) (w := pw) (rLen := rLen)
    (mX := marksR0) (contacts := flatContactWords (D.ccStripContactBounds r0) Qtx.paths.length)
    (x0Mark := x0M) (rDst := target)
    (pathLab := flatLabelTransactionPrefix Qtx (List.replicate (List.replicate n 0).length 0)
      (D.ccStripContactBounds r0) Qtx.paths.length)
    hmarksR0_len (by rw [flatContactWords_length, hQtx_len])
    (by simp [x0M, flatLabelSlicePrefix_length]) htarget_len
    (by rw [hinner_eq]; exact D.ccStripInnerPathLabels_length)
  have hws' : Assn.block hp_1 4 *
      Assn.list (hp_1 + 4) marksR0 *
      Assn.list contacts (flatContactWords (D.ccStripContactBounds r0) Qtx.paths.length) *
      Assn.block (contacts + w4) 3 *
      Assn.list x0Mark x0M *
      Assn.block (x0Mark + n) (C r0).verts.length *
      Assn.list rDst target *
      Assn.list (rDst + rLen) (flatLabelTransactionPrefix Qtx (List.replicate (List.replicate n 0).length 0)
        (D.ccStripContactBounds r0) Qtx.paths.length) ≤
      Assn.block hp_1 (flatPrepSpace n pw rLen) := by
    have he4 : contacts + w4 = hp_1 + 4 + n + 4 * pw := by wr_omega
    have he3 : contacts = hp_1 + 4 + n := by wr_omega
    have he6 : x0Mark + n = hp_1 + 4 + n + 4 * pw + 3 + n := by wr_omega
    have he5 : x0Mark = hp_1 + 4 + n + 4 * pw + 3 := by wr_omega
    have he8 : rDst + rLen = hp_1 + 4 + n + 4 * pw + 3 + n + rLen + rLen := by wr_omega
    have he7 : rDst = hp_1 + 4 + n + 4 * pw + 3 + n + rLen := by wr_omega
    rw [he4, he3, he6, he5, he8, he7]
    exact hcol_ws
  sep_apply hws'
  sep_run
  dsimp only [flatPrepCost, rLen, n, pw]
  rw [hmarksX_len, hQtx_enc, htarget_len, List.length_replicate]
  wr_omega

end

end MinorDecomp.Wall
