/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Nest.BandAlgoGlueStrip
public import MinorDecomp.Nest.BandAlgoGlueChords
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Writing a Level Cycle into its CSR Tables (`lpRunCyclesSplice`)

A level cycle of stage (d) is `spliceCycleDet [arc, seg]`: an arc of a cycle, then a middle path
`seg`, which is the middle path `mid` itself or its reverse. Its vertices are the vertices of
`arc` and of `seg` without their last ones, and its edges are the edges of both.

`lpRunCyclesSplice` writes these two lists right after the lists already in the two flat tables
of the stage, with four calls of `lcCopyRevSlice`. The flag `rev` is `1` when `seg` is the
reverse of `mid`. Then the vertices of `seg` without the last one are the vertices of `mid`
without the first one, read backward, so the copy starts at `rev`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Write `spliceCycleDet [arc, seg]` after `offV` words of `pDV` and `offE` words of `pDE`. -/
wram_def lpRunCyclesSplice (copyP : ℕ)
    (pAV, pAE, la, pMV, pME, lm, rev, pDV, offV, pDE, offE) {
  r0 := copyP(pAV, 0, la, pDV, offV, 0)
  r1 := copyP(pMV, rev, lm, pDV, offV + la, rev)
  r2 := copyP(pAE, 0, la, pDE, offE, 0)
  r3 := copyP(pME, 0, lm, pDE, offE + la, rev)
  return la + lm
}

/-- Input of `lpRunCyclesSplice`: the arc, the middle path, the flag, the words already in the
two tables, and the free room after them. -/
structure LpRunCycSpliceIn where
  arc : Path
  mid : Path
  rev : ℕ
  A : List ℕ
  B : List ℕ
  capV : ℕ
  capE : ℕ

/-- The middle path as it is used in the cycle. -/
def LpRunCycSpliceIn.seg (x : LpRunCycSpliceIn) : Path :=
  if x.rev = 0 then x.mid else x.mid.reverse

/-- The level cycle. -/
def LpRunCycSpliceIn.D (x : LpRunCycSpliceIn) : Cycle := spliceCycleDet [x.arc, x.seg]

/-- Spec of `lpRunCyclesSplice`. -/
def lpRunCyclesSpliceSpec (w : ℕ) : Spec LpRunCycSpliceIn where
  pre := fun x args =>
    ⨆ (pAV : ℕ) (pAE : ℕ) (pMV : ℕ) (pME : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pAV, pAE, x.arc.edges.length, pMV, pME, x.mid.edges.length, x.rev,
          pDV, x.A.length, pDE, x.B.length] ∧
        x.arc.edges.length + 1 = x.arc.verts.length ∧
        x.mid.edges.length + 1 = x.mid.verts.length ∧ x.rev ≤ 1 ∧
        x.arc.edges.length + x.mid.edges.length ≤ x.capV ∧
        x.arc.edges.length + x.mid.edges.length ≤ x.capE ∧
        pAV + x.arc.verts.length < 2 ^ w ∧ pAE + x.arc.edges.length < 2 ^ w ∧
        pMV + x.mid.verts.length < 2 ^ w ∧ pME + x.mid.edges.length < 2 ^ w ∧
        pDV + x.A.length + x.capV < 2 ^ w ∧ pDE + x.B.length + x.capE < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pAV x.arc.verts * Assn.list pAE x.arc.edges *
      Assn.list pMV x.mid.verts * Assn.list pME x.mid.edges *
      Assn.list pDV (x.A ++ List.replicate x.capV 0) *
      Assn.list pDE (x.B ++ List.replicate x.capE 0)
  post := fun x args ret =>
    ⨆ (pAV : ℕ) (pAE : ℕ) (pMV : ℕ) (pME : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pAV, pAE, x.arc.edges.length, pMV, pME, x.mid.edges.length, x.rev,
          pDV, x.A.length, pDE, x.B.length] ∧
        ret = x.arc.edges.length + x.mid.edges.length ∧
        x.D.verts.length = x.arc.edges.length + x.mid.edges.length ∧
        x.D.edges.length = x.arc.edges.length + x.mid.edges.length⌝ *
      Assn.list pAV x.arc.verts * Assn.list pAE x.arc.edges *
      Assn.list pMV x.mid.verts * Assn.list pME x.mid.edges *
      Assn.list pDV (x.A ++ x.D.verts ++ List.replicate (x.capV - x.D.verts.length) 0) *
      Assn.list pDE (x.B ++ x.D.edges ++ List.replicate (x.capE - x.D.edges.length) 0)

/-- Time of `lpRunCyclesSplice`. -/
def lpRunCyclesSpliceCost (la lm : ℕ) : ℕ := 120 * (la + lm) + 140

end

/-! ## The two lists of the cycle -/

private theorem take_eq_dropLast {l : List ℕ} {k : ℕ} (h : k + 1 = l.length) :
    (l.drop 0).take k = l.dropLast := by
  rw [List.drop_zero, List.dropLast_eq_take]; congr 1; wr_omega

private theorem seg_verts_dropLast (x : LpRunCycSpliceIn)
    (hm : x.mid.edges.length + 1 = x.mid.verts.length) (hrev : x.rev ≤ 1) :
    (if x.rev = 0 then (x.mid.verts.drop x.rev).take x.mid.edges.length
      else ((x.mid.verts.drop x.rev).take x.mid.edges.length).reverse) =
      x.seg.verts.dropLast := by
  unfold LpRunCycSpliceIn.seg
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrev with h0 | h1
  · simp only [h0, ↓reduceIte]; exact take_eq_dropLast hm
  · simp only [h1, one_ne_zero, ↓reduceIte, Path.reverse]
    rw [List.dropLast_reverse]
    congr 1
    rw [List.take_of_length_le (by simp; wr_omega)]
    exact List.drop_one

private theorem seg_edges (x : LpRunCycSpliceIn) (hrev : x.rev ≤ 1) :
    (if x.rev = 0 then (x.mid.edges.drop 0).take x.mid.edges.length
      else ((x.mid.edges.drop 0).take x.mid.edges.length).reverse) = x.seg.edges := by
  unfold LpRunCycSpliceIn.seg
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrev with h0 | h1
  · simp [h0]
  · simp [h1, Path.reverse]

private theorem D_verts_eq (x : LpRunCycSpliceIn) :
    x.D.verts = x.arc.verts.dropLast ++ x.seg.verts.dropLast := by
  simp [LpRunCycSpliceIn.D, spliceCycleDet, gluePathsToCycle]

private theorem D_edges_eq (x : LpRunCycSpliceIn) :
    x.D.edges = x.arc.edges ++ x.seg.edges := by
  simp [LpRunCycSpliceIn.D, spliceCycleDet, gluePathsToCycle]

private theorem seg_lens (x : LpRunCycSpliceIn)
    (hm : x.mid.edges.length + 1 = x.mid.verts.length) :
    x.seg.verts.dropLast.length = x.mid.edges.length ∧
      x.seg.edges.length = x.mid.edges.length := by
  unfold LpRunCycSpliceIn.seg
  split_ifs <;> simp [Path.reverse] <;> wr_omega

private theorem patch_mid (A X Y : List ℕ) (r k1 k2 : ℕ) (h1 : X.length = k1)
    (h2 : Y.length = k2) :
    (A ++ X ++ List.replicate r 0).take (A.length + k1) ++ Y ++
      (A ++ X ++ List.replicate r 0).drop (A.length + k1 + k2) =
    A ++ X ++ Y ++ List.replicate (r - k2) 0 := by
  have := glue_list_patch_prefix (A ++ X) Y (A.length + k1) k2 r (by simp [h1]) h2
  simpa [List.append_assoc] using this

private theorem patch_first (A X : List ℕ) (r k : ℕ) (h : X.length = k) :
    (A ++ List.replicate r 0).take A.length ++ X ++
      (A ++ List.replicate r 0).drop (A.length + k) =
    A ++ X ++ List.replicate (r - k) 0 :=
  glue_list_patch_prefix A X A.length k r rfl h

public theorem lpRunCyclesSplice_meets {w : ℕ} {p : Program} {fn copyP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesSplice copyP))
    (hcp : Meets w p copyP ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lpRunCyclesSpliceSpec w).withCost fun x _ =>
      lpRunCyclesSpliceCost x.arc.edges.length x.mid.edges.length) := by
  sep_enter x with ha hm hrev hcV hcE hpAV hpAE hpMV hpME hpDV hpDE hw
  dsimp only [lpRunCyclesSpliceCost, lcCopyRevSliceCost] at *
  obtain ⟨hsv, hse⟩ := seg_lens x hm
  have hDV := D_verts_eq x
  have hDE := D_edges_eq x
  have hadl : x.arc.verts.dropLast.length = x.arc.edges.length := by simp; wr_omega
  have hDVL : x.D.verts.length = x.arc.edges.length + x.mid.edges.length := by
    rw [hDV, List.length_append, hadl, hsv]
  have hDEL : x.D.edges.length = x.arc.edges.length + x.mid.edges.length := by
    rw [hDE, List.length_append, hse]
  have hav : (x.arc.verts.drop 0).take x.arc.edges.length = x.arc.verts.dropLast :=
    take_eq_dropLast ha
  have hae : (x.arc.edges.drop 0).take x.arc.edges.length = x.arc.edges := by simp
  have hsv' := seg_verts_dropLast x hm hrev
  have hse' := seg_edges x hrev
  sep_step from (⟨x.arc.verts, 0, x.arc.edges.length, x.A ++ List.replicate x.capV 0,
    x.A.length, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, hav]
  rw [patch_first x.A x.arc.verts.dropLast x.capV _ hadl]
  sep_step from (⟨x.mid.verts, x.rev, x.mid.edges.length,
    x.A ++ x.arc.verts.dropLast ++ List.replicate (x.capV - x.arc.edges.length) 0,
    x.A.length + x.arc.edges.length, x.rev⟩ : CopyRevSliceInput)
  rw [hsv', patch_mid x.A x.arc.verts.dropLast x.seg.verts.dropLast _ _ _ hadl hsv]
  sep_step from (⟨x.arc.edges, 0, x.arc.edges.length, x.B ++ List.replicate x.capE 0,
    x.B.length, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, hae]
  rw [patch_first x.B x.arc.edges x.capE _ rfl]
  sep_step from (⟨x.mid.edges, 0, x.mid.edges.length,
    x.B ++ x.arc.edges ++ List.replicate (x.capE - x.arc.edges.length) 0,
    x.B.length + x.arc.edges.length, x.rev⟩ : CopyRevSliceInput)
  rw [hse', patch_mid x.B x.arc.edges x.seg.edges _ _ _ rfl hse]
  have hv : x.A ++ x.arc.verts.dropLast ++ x.seg.verts.dropLast ++
      List.replicate (x.capV - x.arc.edges.length - x.mid.edges.length) 0 =
      x.A ++ x.D.verts ++ List.replicate (x.capV - x.D.verts.length) 0 := by
    rw [hDVL, hDV, Nat.sub_sub]; simp only [List.append_assoc]
  have he : x.B ++ x.arc.edges ++ x.seg.edges ++
      List.replicate (x.capE - x.arc.edges.length - x.mid.edges.length) 0 =
      x.B ++ x.D.edges ++ List.replicate (x.capE - x.D.edges.length) 0 := by
    rw [hDEL, hDE, Nat.sub_sub]; simp only [List.append_assoc]
  rw [hv, he]
  sep_run
