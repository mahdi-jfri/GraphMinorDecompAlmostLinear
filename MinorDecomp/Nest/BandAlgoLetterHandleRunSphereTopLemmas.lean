/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTopSpec
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): Lemmas for the Proof of `lhRunSphere`

The proofs of `lhRunSphere` and `lhRunSphereBack` move many tables between calls. This file
gives the facts about assertions that they use.

1. **Zero credit.** Some posts end with a `junk` assertion, together with a fact `X * junk ≤
   Assn.block p n`. When `X` holds only with zero credits, the junk holds no debt and can be
   thrown into `Assn.gc` (Lemma `lhRunSphTop_drop_junk`). The tables of the chords and the lifted
   flag tables have zero credit (Lemmas `lhRunSphZero_keep`, `lhRunSphZero_skel`).
2. **No debt.** The new assertions of stage (d) hold no debt, so the tactics may throw them away
   (the `Affine` instances).
3. **Views of the tables of stages (a) to (c).** Each callee owns a few lists of these tables.
   The view lemmas split a table into those lists and a rest.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Zero credit -/

@[expose] public section

/-- An assertion that holds only with zero credits. -/
def LhRunSphZero (P : Assn) : Prop := ∀ h c, P h c → c = 0

end

public theorem lhRunSphZero_list (p : ℕ) (l : List ℕ) : LhRunSphZero (Assn.list p l) :=
  fun _ _ hh => Assn.list_credits hh

public theorem lhRunSphZero_emp : LhRunSphZero Assn.emp := fun _ _ hh => hh.2

public theorem lhRunSphZero_mul {A B : Assn} (hA : LhRunSphZero A) (hB : LhRunSphZero B) :
    LhRunSphZero (A * B) := by
  rintro h c ⟨h1, h2, c1, c2, -, -, rfl, hh1, hh2⟩
  rw [hA h1 c1 hh1, hB h2 c2 hh2]; rfl

public theorem lhRunSphZero_listArr (ps : List ℕ) (ls : List (List ℕ)) :
    LhRunSphZero (lhRunListArrAssn ps ls) := by
  induction ps generalizing ls with
  | nil => cases ls <;> exact lhRunSphZero_emp
  | cons p ps ih =>
    cases ls with
    | nil => exact lhRunSphZero_emp
    | cons l ls => exact lhRunSphZero_mul (lhRunSphZero_list p l) (ih ls)

public theorem lhRunSphZero_pieceMaps (ps : List ℕ) (pcs : List (ℕ × NodeMap × ℕ)) :
    LhRunSphZero (lhRunPieceMapsAssn ps pcs) := by
  induction ps generalizing pcs with
  | nil => cases pcs <;> exact lhRunSphZero_emp
  | cons p ps ih =>
    cases pcs with
    | nil => exact lhRunSphZero_emp
    | cons pc pcs => exact lhRunSphZero_mul (lhRunSphZero_list p _) (ih pcs)

public theorem lhRunSphZero_pure (φ : Prop) : LhRunSphZero ⌜φ⌝ := fun _ _ hh => hh.2.2

public theorem lhRunSphZero_block (a n : ℕ) : LhRunSphZero (Assn.block a n) := by
  intro h c hh
  unfold Assn.block at hh
  rw [Assn.iSup_apply] at hh
  obtain ⟨l, hh⟩ := hh
  exact lhRunSphZero_mul (lhRunSphZero_pure _) (lhRunSphZero_list a l) h c hh

/-- The tables of the chords that stay in the output of stage (d) have zero credit. -/
public theorem lhRunSphZero_keep (sp : LetterHandleSphereDet) (po : LhRunChordBuildPtrs) :
    LhRunSphZero (lhRunChordKeepTabs sp po) := by
  unfold lhRunChordKeepTabs lhRunChordTabs
  repeat first | exact lhRunSphZero_list _ _ | apply lhRunSphZero_mul

/-- The skeleton and piece tables written by `lhRunBuildChordPieces` have zero credit. -/
public theorem lhRunSphZero_skel (rc : Fin 2 → LetterCrossRectDet) (sp : LetterHandleSphereDet)
    (po : LhRunChordBuildPtrs) : LhRunSphZero (lhRunChordSkelTabs rc sp po) := by
  unfold lhRunChordSkelTabs
  dsimp only
  repeat first | exact lhRunSphZero_list _ _ | exact lhRunSphZero_listArr _ _ |
    exact lhRunSphZero_pieceMaps _ _ | apply lhRunSphZero_mul

/-- A `junk` that lies, with an assertion `X` of zero credit, inside a block holds no debt, so it
can be thrown into `Assn.gc`. The reason: a block holds no debt, and `X` holds no credit. -/
public theorem lhRunSphTop_drop_junk {X J : Assn} {p n : ℕ} (hX : LhRunSphZero X)
    (hle : X * J ≤ Assn.block p n) : X * J ≤ X * Assn.gc := by
  intro h c hh
  have hc0 : 0 ≤ c := Assn.noDebt_block p n h c (hle h c hh)
  rcases hh with ⟨h1, h2, c1, c2, hd, rfl, rfl, hh1, hh2⟩
  have hc1 : c1 = 0 := hX h1 c1 hh1
  refine ⟨h1, h2, c1, c2, hd, rfl, rfl, hh1, ?_⟩
  change 0 ≤ c2
  wr_omega

/-- The junk of `lhRunSphereSkelPaste` can be thrown into `Assn.gc`. The post of the skeleton
puts it in a block with three lists and three blocks, which all have zero credit. -/
public theorem lhRunSphTop_drop_pasteJunk {A B C D E F J : Assn} {p n : ℕ}
    (hA : LhRunSphZero A) (hB : LhRunSphZero B) (hC : LhRunSphZero C) (hD : LhRunSphZero D)
    (hE : LhRunSphZero E) (hF : LhRunSphZero F)
    (hle : A * B * C * (D * E * F * J) ≤ Assn.block p n) :
    A * B * C * D * E * F * J ≤ A * B * C * D * E * F * Assn.gc := by
  have hX : LhRunSphZero (A * B * C * (D * E * F)) :=
    lhRunSphZero_mul (lhRunSphZero_mul (lhRunSphZero_mul hA hB) hC)
      (lhRunSphZero_mul (lhRunSphZero_mul hD hE) hF)
  have hle' : A * B * C * (D * E * F) * J ≤ Assn.block p n := by
    simpa only [mul_assoc] using hle
  have h := lhRunSphTop_drop_junk hX hle'
  simpa only [mul_assoc] using h

/-! ## 2. No debt -/

public theorem lhRunSph_noDebt_of_zero {P : Assn} (hP : LhRunSphZero P) : Assn.NoDebt P :=
  fun h c hh => le_of_eq (hP h c hh).symm

public instance lhRunSphTop_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

public instance lhRunSphTop_affine_listArr {ps : List ℕ} {ls : List (List ℕ)} :
    Affine (lhRunListArrAssn ps ls) :=
  ⟨lhRunSph_noDebt_of_zero (lhRunSphZero_listArr ps ls)⟩

public instance lhRunSphTop_affine_pieceMaps {ps : List ℕ} {pcs : List (ℕ × NodeMap × ℕ)} :
    Affine (lhRunPieceMapsAssn ps pcs) :=
  ⟨lhRunSph_noDebt_of_zero (lhRunSphZero_pieceMaps ps pcs)⟩

public instance lhRunSphTop_affine_cellsPad {O : List (Cell × ℕ × ℕ × List ℕ)}
    {hp capN capP capV capE : ℕ} : Affine (lhRunSphCellsPadAssn O hp capN capP capV capE) := by
  refine ⟨?_⟩
  unfold lhRunSphCellsPadAssn
  repeat first | apply Assn.NoDebt.mul | exact Assn.noDebt_block _ _

/-! ## 3. Views of the tables of stages (a) to (c) -/

@[expose] public section

/-- The tables of one refined map, without its descriptor. -/
noncomputable def lhRunSphRefOneTail (G : Graph) (M0 : NodeMap) (cells : List Cell)
    (pt : LhRunRefOnePtrs) : Assn :=
  let rf := letterRefineDet M0 cells
  Assn.list pt.pT0 (mapT0Table rf.M.toMap) *
  Assn.list pt.pT1 (mapT1Table rf.M.toMap) *
  Assn.list pt.pT2 (mapT2Table rf.M.toMap) *
  Assn.list pt.pLb (nodeMapLabEnc rf.M) *
  Assn.list pt.pFA rf.faceAs *
  Assn.list pt.pFB rf.faceBs *
  Assn.list pt.pCh (lcRefineChordTabDet M0.F rf.M cells cells.length) *
  Assn.list pt.pIsNode (lcNodeMaskDet rf.M G.n) *
  Assn.list pt.pEdgeCell (lcEdgeCellTabDet cells G.m)

/-- The tables of stage (c), without the three descriptors. -/
noncomputable def lhRunSphRefTail (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (pt : LhRunRefinePtrs) : Assn :=
  lhRunSphRefOneTail idx.S.graph cr.ring.M_out cr.ring.outerCells pt.ann *
  lhRunSphRefOneTail idx.S.graph (rc 0).M_rect (rc 0).rectCells pt.recA *
  lhRunSphRefOneTail idx.S.graph (rc 1).M_rect (rc 1).rectCells pt.recB

end

/-- The tables of stage (c) are the three descriptors and the rest. -/
public theorem lhRunSphTop_refine_split (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (pt : LhRunRefinePtrs) :
    lhRunRefineTabs idx cr rc pt =
      Assn.list pt.ann.pDesc (pt.ann.desc cr.ring.M_out cr.ring.outerCells) *
      Assn.list pt.recA.pDesc (pt.recA.desc (rc 0).M_rect (rc 0).rectCells) *
      Assn.list pt.recB.pDesc (pt.recB.desc (rc 1).M_rect (rc 1).rectCells) *
      lhRunSphRefTail idx cr rc pt := by
  unfold lhRunRefineTabs lhRunRefOneTabs lhRunSphRefTail lhRunSphRefOneTail
  dsimp only
  ac_rfl

/-! ## 4. Specs in the terms of stage (d)

A callee's spec names its own value `x`. The proofs of stage (d) call it with a value `g y` built
from the stage's own value `y`, and own its tables in another form: the tables of stages (a) to
(c) are folded. Lemma `lhRunSphTop_meets_wrap` turns the callee's spec into a spec on `y`. The
callee's pre is read from the new pre with a frame `R` (the parts of the folded tables that the
callee does not use), and the new post is read from the callee's post with the same frame. So
the split and the fold of the tables happen in two small entailments, not in the long proofs. -/

/-- A procedure that meets `S` meets `S'` on another named value `y`, read through `g`, when
the pre of `S'` gives the pre of `S` at `g y` and a frame, and the post of `S` with the frame
gives the post of `S'`. The cost is the cost of `S` at `g y`. -/
public theorem lhRunSphTop_meets_wrap {α β : Type} {w : ℕ} {p : Program} {f : ℕ}
    {S : Spec α} {S' : Spec β} (g : β → α) (R : β → List ℕ → Assn) {T : α → List ℕ → ℕ}
    (h : Meets w p f (S.withCost T))
    (hpre : ∀ y args, S'.pre y args ≤ S.pre (g y) args * R y args)
    (hpost : ∀ y args v, S.post (g y) args v * R y args ≤ S'.post y args v * Assn.gc) :
    Meets w p f (S'.withCost fun y args => T (g y) args) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun y args => ?_⟩
  have h1 := (ht (g y) args).frame (R y args)
  refine Tri.post_gc (Tri.mono_post (Tri.mono_pre h1 fun ρ => ?_) fun o _ => hpost y args o.value)
  show ⌜ρ = argRegs args⌝ * (S'.pre y args * $ (T (g y) args : ℤ)) ≤
    ⌜ρ = argRegs args⌝ * (S.pre (g y) args * $ (T (g y) args : ℤ)) * R y args
  calc _ ≤ ⌜ρ = argRegs args⌝ * ((S.pre (g y) args * R y args) * $ (T (g y) args : ℤ)) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le (hpre y args) le_rfl)
    _ = _ := by ac_rfl

/-- Lemma `lhRunSphTop_meets_wrap` when the arguments are fixed by the named value: the new pre
says `args = A y` and a fact `ok y`. The post of the callee is then read at the arguments `A y`,
so its own names for the arguments are fixed, and the fact `ok y` may be used there. -/
public theorem lhRunSphTop_meets_wrapA {α β : Type} {w : ℕ} {p : Program} {f : ℕ}
    {S : Spec α} {S' : Spec β} (g : β → α) (A : β → List ℕ) (ok : β → Prop) (R : β → Assn)
    {T : α → List ℕ → ℕ}
    (h : Meets w p f (S.withCost T))
    (hpre : ∀ y args, S'.pre y args ≤ ⌜args = A y ∧ ok y⌝ * (S.pre (g y) (A y) * R y))
    (hpost : ∀ y v, ok y → S.post (g y) (A y) v * R y ≤ S'.post y (A y) v * Assn.gc) :
    Meets w p f (S'.withCost fun y args => T (g y) args) := by
  refine lhRunSphTop_meets_wrap g (fun y args => ⌜args = A y ∧ ok y⌝ * R y) h
    (fun y args => ?_) (fun y args v => ?_)
  · refine le_trans (hpre y args) (Assn.pure_mul_le.2 fun hA => ?_)
    obtain ⟨hA, hok⟩ := hA
    subst hA
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul ⟨rfl, hok⟩ le_rfl)
  · rw [show S.post (g y) args v * (⌜args = A y ∧ ok y⌝ * R y) =
      ⌜args = A y ∧ ok y⌝ * (S.post (g y) args v * R y) by ac_rfl]
    refine Assn.pure_mul_le.2 fun hA => ?_
    obtain ⟨hA, hok⟩ := hA
    subst hA
    exact hpost y v hok

/-- The 199 words of fixed buffers at the start of the free words of `lhRunSphere`, and the
rest. -/
public theorem lhRunSphTop_free_split (hp N : ℕ) :
    Assn.free hp (199 + N) =
      Assn.free hp 66 * Assn.free (hp + 66) 32 * Assn.free (hp + 98) 4 *
      Assn.free (hp + 102) 6 * Assn.free (hp + 108) 37 * Assn.free (hp + 145) 4 *
      Assn.free (hp + 149) 33 * Assn.free (hp + 182) 17 * Assn.free (hp + 199) N := by
  have e : ∀ a b m k, b = a + m → Assn.free a (m + k) = Assn.free a m * Assn.free b k := by
    intro a b m k hb; subst hb; exact lhRunSph_free_peel a m k
  rw [show 199 + N = 66 + (133 + N) by wr_omega, e hp (hp + 66) 66 _ rfl,
    show 133 + N = 32 + (101 + N) by wr_omega, e (hp + 66) (hp + 98) 32 _ (by wr_omega),
    show 101 + N = 4 + (97 + N) by wr_omega, e (hp + 98) (hp + 102) 4 _ (by wr_omega),
    show 97 + N = 6 + (91 + N) by wr_omega, e (hp + 102) (hp + 108) 6 _ (by wr_omega),
    show 91 + N = 37 + (54 + N) by wr_omega, e (hp + 108) (hp + 145) 37 _ (by wr_omega),
    show 54 + N = 4 + (50 + N) by wr_omega, e (hp + 145) (hp + 149) 4 _ (by wr_omega),
    show 50 + N = 33 + (17 + N) by wr_omega, e (hp + 149) (hp + 182) 33 _ (by wr_omega),
    e (hp + 182) (hp + 199) 17 _ (by wr_omega)]
  simp only [mul_assoc]

end MinorDecomp
