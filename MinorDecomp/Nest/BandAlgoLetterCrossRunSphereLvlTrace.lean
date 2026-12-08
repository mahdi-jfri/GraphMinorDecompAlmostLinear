/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereSpecs
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts4
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Per-Level Cycle Gluing, Tracing, Side Masks & Scratch Reset (`BandAlgoLetterCrossRunSphereLvlTrace`)

Verifies `lcRunSphereLvlTrace` (Stage (d), Call 21c, specified in
`MinorDecomp/Nest/BandAlgoLetterCrossRunSphereSpecs.lean`) and `lcRun_bandZero_block_meets`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram
  MinorDecomp.LetterKind

/-! ## 1. Block-Zeroing Lemma & Proof of `lcRunSphereLvlTrace_meets` -/

/-- Strengthen `bandZero_meets` to accept any `Assn.block buf n`. -/
public theorem lcRun_bandZero_block_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some bandZero) :
    Meets w p fn ((lcRunBandZeroBlockSpec w).withCost fun n _ => 30 * n + 20) := by
  obtain ⟨body, hproc, ht⟩ := bandZero_meets (w := w) hp
  refine ⟨body, hproc, fun n args => ?_⟩
  refine Tri.mono_pre (P := fun ρ => ⨆ buf, ⨆ L : List ℕ,
      ⌜L.length = n⌝ * (⌜ρ = argRegs args⌝ *
        ((⌜args = [buf, n] ∧ buf + n < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.list buf L) * $ (30 * n + 20 : ℤ))))
    (Tri.exists_pre fun buf => Tri.exists_pre fun L => Tri.pure_pre fun hL => ?_) ?_
  · subst hL
    exact (ht L args).mono_pre (fun ρ => by
        simp only [Spec.withCost, bandZeroSpec]
        refine Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le ?_ le_rfl)
        exact le_iSup_of_le buf le_rfl) |>.mono_post (fun o ρ => by
        simp only [Spec.withCost, bandZeroSpec, lcRunBandZeroBlockSpec]
        exact iSup_le fun b => le_iSup_of_le b le_rfl)
  · intro ρ
    simp only [Spec.withCost, lcRunBandZeroBlockSpec, Assn.block, Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun buf => iSup_le fun L => le_iSup_of_le buf (le_iSup_of_le L ?_)
    exact le_of_eq (by ac_rfl)

private lemma free_peel (q a b : ℕ) :
    Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := by
  unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_to_tank_neg (q n : ℕ) :
    Assn.free q n = Assn.tank q (n + 0) * $ (-(n : ℤ)) := by
  rw [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

private lemma tab_eq_lab (p : ℕ) (M : NodeMap) :
    Assn.list p (nodeMapLabEnc M) = Assn.list p (tab M.F M.labN) := by
  have h := lcRun_tab_lab_merge p M (cap := M.F) le_rfl
  simpa [Assn.free, Assn.list] using h

private lemma lvlTrace_flagsFin_map_val (M : NodeMap) (fs : List ℕ) (h : ∀ z ∈ fs, z < M.F) :
    (lcFlagsFin M fs).map Fin.val = fs := by
  induction fs with
  | nil => rfl
  | cons a tl ih =>
    have ha : a < M.F := h a (by simp)
    simp only [lcFlagsFin, List.filterMap_cons, dite_eq_left ha, List.map_cons]
    congr 1; exact ih fun z hz => h z (by simp [hz])

private lemma list_set2_eq (L : List ℕ) (hL : L.length = 2) (a b : ℕ) :
    ((L.set 0 a).set 1 b) = [a, b] := by
  rcases L with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp_all

private lemma foldl_set_len (xs : List ℕ) (acc : List ℕ) :
    (xs.foldl (fun a v => if v < a.length then a.set v 1 else a) acc).length = acc.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split_ifs <;> simp

private lemma coreE_len (m : ℕ) (side : List ℕ) (cells : List Cell) (fa : List ℕ) :
    (bandCoreEdgeMaskDet m side cells fa).length = m := by
  unfold bandCoreEdgeMaskDet
  dsimp only
  have h : ∀ (ks : List ℕ) (acc : List ℕ),
      (ks.foldl (fun acc k =>
        if side.getD (fa.getD k 0) 0 = 1 then
          (cells.getD k ⟨[], [], [], 0⟩).edges.foldl
            (fun a e => if e < a.length then a.set e 1 else a) acc
        else acc) acc).length = acc.length := by
    intro ks; induction ks with
    | nil => intro acc; rfl
    | cons k tl ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      split_ifs; · exact foldl_set_len _ _
      · rfl
  rw [h, List.length_replicate]

private lemma coreV_len (n : ℕ) (M : NodeMap) (side onC : List ℕ) (cells : List Cell) (fa : List ℕ) :
    (bandCoreVertMaskDet n M side onC cells fa).length = n := by
  unfold bandCoreVertMaskDet
  dsimp only
  have h1 : ∀ (zs : List ℕ) (acc : List ℕ),
      (zs.foldl (fun acc z =>
        if side.getD z 0 = 1 ∨ onC.getD z 0 = 1 then
          if M.labN z = 0 then acc
          else if M.labN z - 1 < acc.length then acc.set (M.labN z - 1) 1 else acc
        else acc) acc).length = acc.length := by
    intro zs; induction zs with
    | nil => intro acc; rfl
    | cons z tl ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      split_ifs <;> simp
  have h2 : ∀ (ks : List ℕ) (acc : List ℕ),
      (ks.foldl (fun acc k =>
        if side.getD (fa.getD k 0) 0 = 1 then
          (cells.getD k ⟨[], [], [], 0⟩).verts.foldl
            (fun a v => if v < a.length then a.set v 1 else a) acc
        else acc) acc).length = acc.length := by
    intro ks; induction ks with
    | nil => intro acc; rfl
    | cons k tl ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      split_ifs; · exact foldl_set_len _ _
      · rfl
  rw [h2, h1, List.length_replicate]

private lemma mk_reuse_prefix_block (pReuseScr S dLen : ℕ) (segs : List Path) (tmpIdxs : List ℕ)
    (hSegsL : segs.length = 4)
    (hVFL : (segs.flatMap Path.verts).length ≤ 8 * S + 4)
    (hEFL : (segs.flatMap Path.edges).length ≤ 8 * S)
    (hDL : dLen ≤ 8 * S)
    (hTL : tmpIdxs.length = dLen) :
    Assn.block pReuseScr (2 * S + 1) *
    Assn.list (pReuseScr + 2 * S + 1) (segs.flatMap Path.verts) *
    Assn.block (pReuseScr + 2 * S + 1 + (segs.flatMap Path.verts).length)
      (8 * S + 4 - (segs.flatMap Path.verts).length) *
    Assn.list (pReuseScr + 10 * S + 5) (segs.flatMap Path.edges) *
    Assn.block (pReuseScr + 10 * S + 5 + (segs.flatMap Path.edges).length)
      (8 * S - (segs.flatMap Path.edges).length) *
    Assn.list (pReuseScr + 18 * S + 5) (glueSegVOffs segs) *
    Assn.list (pReuseScr + 18 * S + 10) (glueSegEOffs segs) *
    Assn.list (pReuseScr + 18 * S + 15) tmpIdxs *
    Assn.free (pReuseScr + 18 * S + 15 + dLen) (8 * S - dLen) ≤
    Assn.block pReuseScr (26 * S + 15) := by
  have h1 : Assn.list (pReuseScr + 2 * S + 1) (segs.flatMap Path.verts) *
      Assn.block (pReuseScr + 2 * S + 1 + (segs.flatMap Path.verts).length)
        (8 * S + 4 - (segs.flatMap Path.verts).length) ≤
      Assn.block (pReuseScr + 2 * S + 1) (8 * S + 4) := by
    refine (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl).trans ?_
    have hb := lcRunLvlSegs_block_merge (pReuseScr + 2 * S + 1) (segs.flatMap Path.verts).length
      (8 * S + 4 - (segs.flatMap Path.verts).length)
    rwa [Nat.add_sub_cancel' hVFL] at hb
  have h2 : Assn.list (pReuseScr + 10 * S + 5) (segs.flatMap Path.edges) *
      Assn.block (pReuseScr + 10 * S + 5 + (segs.flatMap Path.edges).length)
        (8 * S - (segs.flatMap Path.edges).length) ≤
      Assn.block (pReuseScr + 10 * S + 5) (8 * S) := by
    refine (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl).trans ?_
    have hb := lcRunLvlSegs_block_merge (pReuseScr + 10 * S + 5) (segs.flatMap Path.edges).length
      (8 * S - (segs.flatMap Path.edges).length)
    rwa [Nat.add_sub_cancel' hEFL] at hb
  have h3 : Assn.list (pReuseScr + 18 * S + 5) (glueSegVOffs segs) ≤
      Assn.block (pReuseScr + 18 * S + 5) 5 :=
    Assn.list_le_block (by simp [glueSegVOffs, hSegsL])
  have h4 : Assn.list (pReuseScr + 18 * S + 10) (glueSegEOffs segs) ≤
      Assn.block (pReuseScr + 18 * S + 10) 5 :=
    Assn.list_le_block (by simp [glueSegEOffs, hSegsL])
  have h5 : Assn.list (pReuseScr + 18 * S + 15) tmpIdxs *
      Assn.free (pReuseScr + 18 * S + 15 + dLen) (8 * S - dLen) ≤
      Assn.block (pReuseScr + 18 * S + 15) (8 * S) := by
    refine (Assn.mul_le_mul_of_le (Assn.list_le_block hTL)
      (lcRunLvlSegs_free_le_block _ _)).trans ?_
    have hb := lcRunLvlSegs_block_merge (pReuseScr + 18 * S + 15) dLen (8 * S - dLen)
    rwa [Nat.add_sub_cancel' hDL] at hb
  have hm1 : Assn.block pReuseScr (2 * S + 1) * Assn.block (pReuseScr + 2 * S + 1) (8 * S + 4) ≤
      Assn.block pReuseScr (10 * S + 5) := by
    have hb := lcRunLvlSegs_block_merge pReuseScr (2 * S + 1) (8 * S + 4)
    rwa [show pReuseScr + (2 * S + 1) = pReuseScr + 2 * S + 1 by wr_omega,
      show 2 * S + 1 + (8 * S + 4) = 10 * S + 5 by wr_omega] at hb
  have hm2 : Assn.block pReuseScr (10 * S + 5) * Assn.block (pReuseScr + 10 * S + 5) (8 * S) ≤
      Assn.block pReuseScr (18 * S + 5) := by
    have hb := lcRunLvlSegs_block_merge pReuseScr (10 * S + 5) (8 * S)
    rwa [show pReuseScr + (10 * S + 5) = pReuseScr + 10 * S + 5 by wr_omega,
      show 10 * S + 5 + 8 * S = 18 * S + 5 by wr_omega] at hb
  have hm3 : Assn.block pReuseScr (18 * S + 5) * Assn.block (pReuseScr + 18 * S + 5) 5 ≤
      Assn.block pReuseScr (18 * S + 10) := by
    have hb := lcRunLvlSegs_block_merge pReuseScr (18 * S + 5) 5
    rwa [show pReuseScr + (18 * S + 5) = pReuseScr + 18 * S + 5 by wr_omega,
      show 18 * S + 5 + 5 = 18 * S + 10 by wr_omega] at hb
  have hm4 : Assn.block pReuseScr (18 * S + 10) * Assn.block (pReuseScr + 18 * S + 10) 5 ≤
      Assn.block pReuseScr (18 * S + 15) := by
    have hb := lcRunLvlSegs_block_merge pReuseScr (18 * S + 10) 5
    rwa [show pReuseScr + (18 * S + 10) = pReuseScr + 18 * S + 10 by wr_omega,
      show 18 * S + 10 + 5 = 18 * S + 15 by wr_omega] at hb
  have hm5 : Assn.block pReuseScr (18 * S + 15) * Assn.block (pReuseScr + 18 * S + 15) (8 * S) ≤
      Assn.block pReuseScr (26 * S + 15) := by
    have hb := lcRunLvlSegs_block_merge pReuseScr (18 * S + 15) (8 * S)
    rwa [show pReuseScr + (18 * S + 15) = pReuseScr + 18 * S + 15 by wr_omega,
      show 18 * S + 15 + 8 * S = 26 * S + 15 by wr_omega] at hb
  calc _
      = (((((Assn.block pReuseScr (2 * S + 1) *
          (Assn.list (pReuseScr + 2 * S + 1) (segs.flatMap Path.verts) *
            Assn.block (pReuseScr + 2 * S + 1 + (segs.flatMap Path.verts).length)
              (8 * S + 4 - (segs.flatMap Path.verts).length))) *
          (Assn.list (pReuseScr + 10 * S + 5) (segs.flatMap Path.edges) *
            Assn.block (pReuseScr + 10 * S + 5 + (segs.flatMap Path.edges).length)
              (8 * S - (segs.flatMap Path.edges).length))) *
          Assn.list (pReuseScr + 18 * S + 5) (glueSegVOffs segs)) *
          Assn.list (pReuseScr + 18 * S + 10) (glueSegEOffs segs)) *
          (Assn.list (pReuseScr + 18 * S + 15) tmpIdxs *
            Assn.free (pReuseScr + 18 * S + 15 + dLen) (8 * S - dLen))) := by
        simp only [mul_assoc]
    _ ≤ (((((Assn.block pReuseScr (2 * S + 1) * Assn.block (pReuseScr + 2 * S + 1) (8 * S + 4)) *
          Assn.block (pReuseScr + 10 * S + 5) (8 * S)) *
          Assn.block (pReuseScr + 18 * S + 5) 5) *
          Assn.block (pReuseScr + 18 * S + 10) 5) *
          Assn.block (pReuseScr + 18 * S + 15) (8 * S)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) h2) h3) h4) h5
    _ ≤ Assn.block pReuseScr (26 * S + 15) :=
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le hm1 le_rfl |>.trans hm2) le_rfl |>.trans hm3)
          le_rfl |>.trans hm4) le_rfl).trans hm5

private lemma mk_reuse_full_block (pReuseScr S F nG : ℕ) (side onC coreVScrL : List ℕ)
    (hSphF : F ≤ 84 * S + 48) (hsL : side.length = F) (hoL : onC.length = F)
    (hcL : coreVScrL.length = nG) :
    Assn.block pReuseScr (26 * S + 15) *
    Assn.list (pReuseScr + 26 * S + 15) onC *
    Assn.free (pReuseScr + 26 * S + 15 + F) (84 * S + 48 - F) *
    Assn.list (pReuseScr + 110 * S + 63) side *
    Assn.block (pReuseScr + 110 * S + 63 + F) F *
    Assn.free (pReuseScr + 110 * S + 63 + (F + F)) (168 * S + 96 - 2 * F) *
    Assn.list (pReuseScr + 278 * S + 159) coreVScrL ≤
    Assn.block pReuseScr (278 * S + 159 + nG) := by
  have h6 : Assn.list (pReuseScr + 26 * S + 15) onC *
      Assn.free (pReuseScr + 26 * S + 15 + F) (84 * S + 48 - F) ≤
      Assn.block (pReuseScr + 26 * S + 15) (84 * S + 48) := by
    refine (Assn.mul_le_mul_of_le (Assn.list_le_block hoL)
      (lcRunLvlSegs_free_le_block _ _)).trans ?_
    have hb := lcRunLvlSegs_block_merge (pReuseScr + 26 * S + 15) F (84 * S + 48 - F)
    rwa [Nat.add_sub_cancel' hSphF] at hb
  have h7 : Assn.list (pReuseScr + 110 * S + 63) side *
      Assn.block (pReuseScr + 110 * S + 63 + F) F *
      Assn.free (pReuseScr + 110 * S + 63 + (F + F)) (168 * S + 96 - 2 * F) ≤
      Assn.block (pReuseScr + 110 * S + 63) (168 * S + 96) := by
    have ha : Assn.list (pReuseScr + 110 * S + 63) side *
        Assn.block (pReuseScr + 110 * S + 63 + F) F ≤
        Assn.block (pReuseScr + 110 * S + 63) (F + F) := by
      refine (Assn.mul_le_mul_of_le (Assn.list_le_block hsL) le_rfl).trans ?_
      exact lcRunLvlSegs_block_merge _ _ _
    refine (Assn.mul_le_mul_of_le ha (lcRunLvlSegs_free_le_block _ _)).trans ?_
    have hb := lcRunLvlSegs_block_merge (pReuseScr + 110 * S + 63) (F + F) (168 * S + 96 - 2 * F)
    rwa [show F + F + (168 * S + 96 - 2 * F) = 168 * S + 96 by wr_omega] at hb
  have h8 : Assn.list (pReuseScr + 278 * S + 159) coreVScrL ≤
      Assn.block (pReuseScr + 278 * S + 159) nG :=
    Assn.list_le_block hcL
  have hm6 : Assn.block pReuseScr (26 * S + 15) * Assn.block (pReuseScr + 26 * S + 15) (84 * S + 48) ≤
      Assn.block pReuseScr (110 * S + 63) := by
    have hb := lcRunLvlSegs_block_merge pReuseScr (26 * S + 15) (84 * S + 48)
    rwa [show pReuseScr + (26 * S + 15) = pReuseScr + 26 * S + 15 by wr_omega,
      show 26 * S + 15 + (84 * S + 48) = 110 * S + 63 by wr_omega] at hb
  have hm7 : Assn.block pReuseScr (110 * S + 63) * Assn.block (pReuseScr + 110 * S + 63) (168 * S + 96) ≤
      Assn.block pReuseScr (278 * S + 159) := by
    have hb := lcRunLvlSegs_block_merge pReuseScr (110 * S + 63) (168 * S + 96)
    rwa [show pReuseScr + (110 * S + 63) = pReuseScr + 110 * S + 63 by wr_omega,
      show 110 * S + 63 + (168 * S + 96) = 278 * S + 159 by wr_omega] at hb
  have hm8 : Assn.block pReuseScr (278 * S + 159) * Assn.block (pReuseScr + 278 * S + 159) nG ≤
      Assn.block pReuseScr (278 * S + 159 + nG) := by
    have hb := lcRunLvlSegs_block_merge pReuseScr (278 * S + 159) nG
    rwa [show pReuseScr + (278 * S + 159) = pReuseScr + 278 * S + 159 by wr_omega] at hb
  calc _
      = (((Assn.block pReuseScr (26 * S + 15) *
          (Assn.list (pReuseScr + 26 * S + 15) onC *
            Assn.free (pReuseScr + 26 * S + 15 + F) (84 * S + 48 - F))) *
          (Assn.list (pReuseScr + 110 * S + 63) side *
            Assn.block (pReuseScr + 110 * S + 63 + F) F *
            Assn.free (pReuseScr + 110 * S + 63 + (F + F)) (168 * S + 96 - 2 * F))) *
          Assn.list (pReuseScr + 278 * S + 159) coreVScrL) := by
        simp only [mul_assoc]
    _ ≤ (((Assn.block pReuseScr (26 * S + 15) * Assn.block (pReuseScr + 26 * S + 15) (84 * S + 48)) *
          Assn.block (pReuseScr + 110 * S + 63) (168 * S + 96)) *
          Assn.block (pReuseScr + 278 * S + 159) nG) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h6) h7) h8
    _ ≤ Assn.block pReuseScr (278 * S + 159 + nG) :=
        (Assn.mul_le_mul_of_le ((Assn.mul_le_mul_of_le hm6 le_rfl).trans hm7) le_rfl).trans hm8

attribute [local irreducible] lcRunLvlTraceRO lcSideMaskDet
  bandInsideVertMaskDet bandInsideEdgeMaskDet bandCoreVertMaskDet bandCoreEdgeMaskDet

set_option maxHeartbeats 1600000 in
public theorem lcRunSphereLvlTrace_meets {w : ℕ} {p : Program}
    {fn glueCycP traceCycP sideMasksP copyP zeroP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereLvlTrace glueCycP traceCycP sideMasksP copyP zeroP))
    (hGC : Meets w p glueCycP ((layerGlueCycleSpec w).withCost fun segs _ =>
      110 * (gluePathsToCycle segs).edges.length + 140 * segs.length + 50))
    (hTC : Meets w p traceCycP ((layerTraceCycleSpec w).withCost fun x _ => 320 * x.D.verts.length + 80))
    (hSM : Meets w p sideMasksP ((layerSideMasksSpec w).withCost fun x _ => layerSideMasksCost x))
    (hCp : Meets w p copyP ((bandCopySpec w).withCost fun x _ => 40 * x.1.length + 20))
    (hZr : Meets w p zeroP ((lcRunBandZeroBlockSpec w).withCost fun n _ => 30 * n + 20)) :
    Meets w p fn ((lcRunSphereLvlTraceSpec w).withCost fun u _ => lcRunSphereLvlTraceCost u.S) := by
  sep_enter u with hi hSegsL hSegsOk hVFL hEFL hDL hDvCap hGamCap
    hSphV hfOpen hSphF hKcS hVsS hEsS hFAL hFABd hChL hDVn hDEm hGamLt
    hnGS hmGS hOldL hpPa hpCe hpRe hpDV hpDE hpGam hpInV hpInE hpCE hpCVT hpCET hpOL hLw hw10
  dsimp only [lcRunSphereLvlTraceCost]
  dsimp only [lcRunSpherePasteSpace] at hpPa
  dsimp only [lcRunSphereCellsSpace] at hpCe
  dsimp only [lcRunLvlReuseSpace] at hpRe
  have hw1566 : 1566 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) hpPa
  have : 278 < 2 ^ w := lt_trans (by decide) hw1566
  wr_set D := gluePathsToCycle u.segs
  have hD_lens := lcRun_gluePathsToCycle_lengths u.segs hSegsOk
  have hDEL : D.edges.length = D.verts.length := hD_lens.1
  wr_set isNode := fun v => decide ((lcNodeMaskDet u.A_sph u.nG).getD v 0 ≠ 0)
  wr_set edgeCell := fun e => (lcEdgeCellTabDet u.sphCells u.mG).getD e 0
  wr_set gam := traceCycleDet D isNode edgeCell (chordLookup10 u.sphChord)
  wr_set Γf := lcFlagsFin u.A_sph gam
  have hΓf_val : Γf.map Fin.val = gam := lvlTrace_flagsFin_map_val u.A_sph gam hGamLt
  have hΓf_len : Γf.length = gam.length := by rw [← List.length_map (f := Fin.val), hΓf_val]
  have hGamLeD : gam.length ≤ D.verts.length := by
    simp only [gam, traceCycleDet, List.length_map, List.length_range]
    exact (List.length_filter_le _ _).trans (by simp)
  have hUnfRO : lcRunLvlTraceRO u pPasteBuf pCellsBuf =
      Assn.list (pPasteBuf + 9) [u.A_sph.F, u.fOpen, u.fOut] *
      Assn.list (pPasteBuf + 4 * u.S + 18) (mapT0Table u.A_sph.toMap) *
      Assn.list (pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48) (mapT1Table u.A_sph.toMap) *
      Assn.list (pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48 + 84 * u.S + 48) (mapT2Table u.A_sph.toMap) *
      Assn.list (pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48 + 84 * u.S + 48 + 84 * u.S + 48) (nodeMapLabEnc u.A_sph) *
      Assn.list pCellsBuf [u.sphCells.length, (u.sphCells.map Cell.ports).flatten.length,
        (u.sphCells.map Cell.verts).flatten.length, (u.sphCells.map Cell.edges).flatten.length] *
      Assn.list (pCellsBuf + 4) (lcNodeMaskDet u.A_sph u.nG) *
      Assn.list (pCellsBuf + u.S + 4) (lcEdgeCellTabDet u.sphCells u.mG) *
      Assn.list (pCellsBuf + 18 * u.S + 5) (u.sphCells.map Cell.verts).flatten *
      Assn.list (pCellsBuf + 22 * u.S + 5) (csrListOffs (u.sphCells.map Cell.verts)) *
      Assn.list (pCellsBuf + 26 * u.S + 6) (u.sphCells.map Cell.edges).flatten *
      Assn.list (pCellsBuf + 30 * u.S + 6) (csrListOffs (u.sphCells.map Cell.edges)) *
      Assn.list (pCellsBuf + 34 * u.S + 7) u.sphFaceAs *
      Assn.list (pCellsBuf + 42 * u.S + 7) u.sphChord := by
    unfold lcRunLvlTraceRO lcRunPasteMetaOff lcRunPasteSphTabOff
    dsimp only
    rw [show pPasteBuf + (4 * u.S + 18 + 0 * (84 * u.S + 48)) = pPasteBuf + 4 * u.S + 18 by wr_omega,
      show pPasteBuf + (4 * u.S + 18 + 1 * (84 * u.S + 48)) = pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48 by wr_omega,
      show pPasteBuf + (4 * u.S + 18 + 2 * (84 * u.S + 48)) =
        pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48 + 84 * u.S + 48 by wr_omega,
      show pPasteBuf + (4 * u.S + 18 + 3 * (84 * u.S + 48)) =
        pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48 + 84 * u.S + 48 + 84 * u.S + 48 by wr_omega]
  sep_apply hUnfRO
  -- Peel reusable tail `pTmpIdxs (8*S)`, `pOnC (84*S+48)`, `pScanTank (168*S+96)`, `pCoreVScr (nG)`
  sep_apply (show Assn.free (pReuseScr + 18 * u.S + 15) (260 * u.S + 144 + u.nG) =
      Assn.free (pReuseScr + 18 * u.S + 15) D.verts.length *
      Assn.free (pReuseScr + 18 * u.S + 15 + D.verts.length) (8 * u.S - D.verts.length) *
      Assn.free (pReuseScr + 26 * u.S + 15) u.A_sph.F *
      Assn.free (pReuseScr + 26 * u.S + 15 + u.A_sph.F) (84 * u.S + 48 - u.A_sph.F) *
      Assn.tank (pReuseScr + 110 * u.S + 63) (u.A_sph.F + u.A_sph.F + 0) *
      Assn.free (pReuseScr + 110 * u.S + 63 + (u.A_sph.F + u.A_sph.F)) (168 * u.S + 96 - 2 * u.A_sph.F) *
      Assn.free (pReuseScr + 278 * u.S + 159) u.nG * $ (-(2 * u.A_sph.F : ℤ)) by
    conv_lhs =>
      rw [show 260 * u.S + 144 + u.nG = (8 * u.S) + ((84 * u.S + 48) + ((168 * u.S + 96) + u.nG)) by wr_omega,
        free_peel (pReuseScr + 18 * u.S + 15) (8 * u.S),
        show pReuseScr + 18 * u.S + 15 + 8 * u.S = pReuseScr + 26 * u.S + 15 by wr_omega,
        free_peel (pReuseScr + 26 * u.S + 15) (84 * u.S + 48),
        show pReuseScr + 26 * u.S + 15 + (84 * u.S + 48) = pReuseScr + 110 * u.S + 63 by wr_omega,
        free_peel (pReuseScr + 110 * u.S + 63) (168 * u.S + 96),
        show pReuseScr + 110 * u.S + 63 + (168 * u.S + 96) = pReuseScr + 278 * u.S + 159 by wr_omega,
        show 8 * u.S = D.verts.length + (8 * u.S - D.verts.length) by wr_omega,
        free_peel (pReuseScr + 18 * u.S + 15) D.verts.length,
        show 84 * u.S + 48 = u.A_sph.F + (84 * u.S + 48 - u.A_sph.F) by wr_omega,
        free_peel (pReuseScr + 26 * u.S + 15) u.A_sph.F,
        show 168 * u.S + 96 = (u.A_sph.F + u.A_sph.F) + (168 * u.S + 96 - 2 * u.A_sph.F) by wr_omega,
        free_peel (pReuseScr + 110 * u.S + 63) (u.A_sph.F + u.A_sph.F),
        free_to_tank_neg (pReuseScr + 110 * u.S + 63) (u.A_sph.F + u.A_sph.F),
        show ((u.A_sph.F + u.A_sph.F : ℕ) : ℤ) = (2 * u.A_sph.F : ℤ) by push_cast; ring]
    ac_rfl)
  -- Peel `D.verts.length` off `pDVCur`, `pDECur`, `pGamCur`
  sep_apply (show Assn.free pDVCur u.dvCap =
      Assn.free pDVCur D.edges.length * Assn.free (pDVCur + D.verts.length) (u.dvCap - D.verts.length) by
    rw [hDEL, ← free_peel, Nat.add_sub_cancel' hDvCap])
  sep_apply (show Assn.free pDECur u.dvCap =
      Assn.free pDECur D.edges.length * Assn.free (pDECur + D.edges.length) (u.dvCap - D.edges.length) by
    rw [← free_peel, Nat.add_sub_cancel' (by wr_omega)])
  sep_apply (show Assn.free pGamCur u.gamCap =
      Assn.free pGamCur D.verts.length * Assn.free (pGamCur + D.verts.length) (u.gamCap - D.verts.length) by
    rw [← free_peel, Nat.add_sub_cancel' hGamCap])
  -- Box atoms untouched by Calls 1–2 (`glueCycP`, `traceCycP`)
  have hBox1 := (lcSepBox_eq (
      Assn.list (pPasteBuf + 9) [u.A_sph.F, u.fOpen, u.fOut] *
      Assn.list (pPasteBuf + 4 * u.S + 18) (mapT0Table u.A_sph.toMap) *
      Assn.list (pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48) (mapT1Table u.A_sph.toMap) *
      Assn.list (pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48 + 84 * u.S + 48) (mapT2Table u.A_sph.toMap) *
      Assn.list (pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48 + 84 * u.S + 48 + 84 * u.S + 48) (nodeMapLabEnc u.A_sph) *
      Assn.list pCellsBuf [u.sphCells.length, (u.sphCells.map Cell.ports).flatten.length,
        (u.sphCells.map Cell.verts).flatten.length, (u.sphCells.map Cell.edges).flatten.length] *
      Assn.list (pCellsBuf + 18 * u.S + 5) (u.sphCells.map Cell.verts).flatten *
      Assn.list (pCellsBuf + 22 * u.S + 5) (csrListOffs (u.sphCells.map Cell.verts)) *
      Assn.list (pCellsBuf + 26 * u.S + 6) (u.sphCells.map Cell.edges).flatten *
      Assn.list (pCellsBuf + 30 * u.S + 6) (csrListOffs (u.sphCells.map Cell.edges)) *
      Assn.list (pCellsBuf + 34 * u.S + 7) u.sphFaceAs *
      Assn.free (pReuseScr + 26 * u.S + 15) u.A_sph.F *
      Assn.free (pReuseScr + 26 * u.S + 15 + u.A_sph.F) (84 * u.S + 48 - u.A_sph.F) *
      Assn.tank (pReuseScr + 110 * u.S + 63) (u.A_sph.F + u.A_sph.F + 0) *
      Assn.free (pReuseScr + 110 * u.S + 63 + (u.A_sph.F + u.A_sph.F)) (168 * u.S + 96 - 2 * u.A_sph.F) *
      Assn.free (pReuseScr + 278 * u.S + 159) u.nG *
      Assn.free (pDVCur + D.verts.length) (u.dvCap - D.verts.length) *
      Assn.free (pDECur + D.edges.length) (u.dvCap - D.edges.length) *
      Assn.free pInVCur u.nG * Assn.free pInECur u.mG * Assn.free pCoreECur u.mG *
      Assn.free pCoreVTop u.nG * Assn.free pCoreETop u.mG *
      Assn.list pOutLens u.oldLens)).symm
  sep_apply hBox1
  -- Call 1: `layerGlueCycle`
  sep_step; subst pSegVF
  sep_step; subst pSegEF
  sep_step; subst pSegVO
  sep_step; subst pSegEO
  have hGCV_lt : pDVCur + (gluePathsToCycle u.segs).edges.length < 2 ^ w := by
    change pDVCur + D.edges.length < 2 ^ w; wr_omega
  have hGCE_lt : pDECur + (gluePathsToCycle u.segs).edges.length < 2 ^ w := by
    change pDECur + D.edges.length < 2 ^ w; wr_omega
  sep_step from u.segs
  have hdLen' : dLen = D.verts.length := by rw [hdLen]; exact hDEL
  subst hdLen'
  -- Call 2: `layerTraceCycle`
  sep_step; subst pTmpIdxs
  have hNM_L : (lcNodeMaskDet u.A_sph u.nG).length = u.nG := lcRun_nodeMask_length u.A_sph u.nG
  have hEC_L : (lcEdgeCellTabDet u.sphCells u.mG).length = u.mG := lcRun_edgeCellTab_length u.sphCells u.mG
  have hDVn' : ∀ v ∈ D.verts, v < (lcNodeMaskDet u.A_sph u.nG).length := by
    rw [hNM_L]; exact hDVn
  have hDEm' : ∀ e ∈ D.edges, e < (lcEdgeCellTabDet u.sphCells u.mG).length ∧
      10 * (lcEdgeCellTabDet u.sphCells u.mG).getD e 0 + 10 ≤ u.sphChord.length := by
    rw [hEC_L]; exact hDEm
  sep_step from (⟨D, lcNodeMaskDet u.A_sph u.nG, lcEdgeCellTabDet u.sphCells u.mG, u.sphChord⟩ : TraceCycleInput)
  have hgLen' : gLen = gam.length := by rw [hgLen]; simp [gam, traceCycleDet, traceCycleNodeIdxs, isNode]
  subst hgLen'
  -- Immediately collapse first 9 atoms of `pReuseScr` into `Assn.block pReuseScr (26 * S + 15)`
  have hTmpL : (traceCycleNodeIdxs D isNode ++
      List.replicate (D.verts.length - (traceCycleNodeIdxs D isNode).length) 0).length = D.verts.length := by
    simp only [List.length_append, List.length_replicate]
    have : (traceCycleNodeIdxs D isNode).length ≤ D.verts.length :=
      (List.length_filter_le _ _).trans (by simp)
    wr_omega
  sep_apply mk_reuse_prefix_block pReuseScr u.S D.verts.length u.segs _ hSegsL hVFL hEFL hDL hTmpL
  -- Split `outGamma = gam ++ replicate (D.verts.length - gam.length) 0` and merge trailing free with `gamCap - D.verts.length`
  sep_apply (show Assn.list pGamCur (gam ++ List.replicate (D.verts.length - gam.length) 0) *
      Assn.free (pGamCur + D.verts.length) (u.gamCap - D.verts.length) =
      Assn.list pGamCur gam * Assn.free (pGamCur + gam.length) (u.gamCap - gam.length) by
    rw [Assn.list_append, show Assn.list (pGamCur + gam.length) (List.replicate (D.verts.length - gam.length) 0) =
      Assn.free (pGamCur + gam.length) (D.verts.length - gam.length) from rfl, mul_assoc,
      show pGamCur + D.verts.length = pGamCur + gam.length + (D.verts.length - gam.length) by wr_omega,
      ← free_peel, show D.verts.length - gam.length + (u.gamCap - D.verts.length) = u.gamCap - gam.length by wr_omega])
  sep_apply hBox1.symm
  -- Read `Fsph, fOpen, kc` and compute pointers for Call 3 (`layerSideMasks`)
  sep_step; simp only [List.getElem_cons_zero] at hFsph; subst Fsph
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfOpen_1; subst fOpen
  sep_step; simp only [List.getElem_cons_zero] at hkc; subst kc
  sep_step; subst pSphT0
  sep_step; subst pSphT1
  sep_step; subst pSphT2
  sep_step; subst pSphLb
  sep_step; subst pOnC
  sep_step; subst pScanTank
  sep_step; subst pCoreVScr
  sep_step
  -- Convert `nodeMapLabEnc A_sph` to `tab A_sph.F A_sph.labN` and `gam` to `Γf.map Fin.val`
  sep_apply tab_eq_lab (pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48 + 84 * u.S + 48 + 84 * u.S + 48) u.A_sph
  sep_apply (show Assn.list pGamCur gam = Assn.list pGamCur (Γf.map Fin.val) by rw [hΓf_val])
  -- Box atoms untouched by Call 3 (`layerSideMasks`) and Call 4 (`bandCopy`)
  have hBox2 := (lcSepBox_eq (
      Assn.list (pPasteBuf + 9) [u.A_sph.F, u.fOpen, u.fOut] *
      Assn.list pCellsBuf [u.sphCells.length, (u.sphCells.map Cell.ports).flatten.length,
        (u.sphCells.map Cell.verts).flatten.length, (u.sphCells.map Cell.edges).flatten.length] *
      Assn.list (pCellsBuf + 4) (lcNodeMaskDet u.A_sph u.nG) *
      Assn.list (pCellsBuf + u.S + 4) (lcEdgeCellTabDet u.sphCells u.mG) *
      Assn.list (pCellsBuf + 42 * u.S + 7) u.sphChord *
      Assn.free (pDVCur + D.verts.length) (u.dvCap - D.verts.length) *
      Assn.free (pDECur + D.edges.length) (u.dvCap - D.edges.length) *
      Assn.free (pGamCur + gam.length) (u.gamCap - gam.length) *
      Assn.list pOutLens u.oldLens)).symm
  sep_apply hBox2
  -- Branch on `i + 1 == L`
  sep_step
  · -- Final level (`i + 1 = L`): write `coreV` into `pCoreVTop`, copy `coreE` to `pCoreETop`
    sep_step
    sep_step from (⟨u.A_sph, Γf, ⟨u.fOpen, hfOpen⟩, u.sphCells, u.sphFaceAs, D, u.nG, u.mG, 0⟩ : SideMasksInput)
    have hSideEq : side = lcSideMaskDet u.A_sph.toMap Γf ⟨u.fOpen, hfOpen⟩ :=
      lcRun_side_eq_of_isFaceSideArray hSphV gam hfOpen ‹IsFaceSideArray _ _ _ _ _ _ side›
    subst hSideEq
    sep_apply (show Assn.tank (pReuseScr + 110 * u.S + 63 + (u.A_sph.F + u.A_sph.F)) 0 = 1 by
      simp [Assn.tank, Assn.free])
    sep_step
    -- `i + 1 = L` again (else branch auto-closed by `sep_step`): `bandCopy(pCoreECur, pCoreETop, mG)`
    wr_set coreEVal := bandCoreEdgeMaskDet u.mG (lcSideMaskDet u.A_sph.toMap Γf ⟨u.fOpen, hfOpen⟩)
      u.sphCells u.sphFaceAs
    have hCoreEL : coreEVal.length = u.mG := coreE_len u.mG _ u.sphCells u.sphFaceAs
    have hCE_nil : Assn.list pCoreECur coreEVal = Assn.list pCoreECur (coreEVal ++ []) := by simp
    sep_apply hCE_nil
    sep_step from (coreEVal, ([] : List ℕ), u.mG)
    sep_apply hCE_nil.symm
    have hCE_top : Assn.list pCoreETop (coreEVal ++ List.replicate (u.mG - coreEVal.length) 0) =
        Assn.list pCoreETop coreEVal := by
      rw [hCoreEL, Nat.sub_self]; simp
    sep_apply hCE_top
    -- Zero reusable scratch (`pCoreVScr` is already `Assn.free`, rewrite to `Assn.list (replicate nG 0)`)
    sep_apply (show Assn.free (pReuseScr + 278 * u.S + 159) u.nG =
        Assn.list (pReuseScr + 278 * u.S + 159) (List.replicate u.nG 0) from rfl)
    sep_apply mk_reuse_full_block pReuseScr u.S u.A_sph.F u.nG _ _ (List.replicate u.nG 0)
      hSphF (by simp [lcSideMaskDet]) (by simp [cycleMarkArray]) List.length_replicate
    sep_step from (278 * u.S + 159 + u.nG)
    -- Unbox, restore `nodeMapLabEnc`, `gam`, write `pOutLens`, pack RO and return 0
    sep_apply hBox2.symm
    sep_apply (tab_eq_lab (pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48 + 84 * u.S + 48 + 84 * u.S + 48) u.A_sph).symm
    sep_apply (show Assn.list pGamCur (Γf.map Fin.val) = Assn.list pGamCur gam by rw [hΓf_val])
    sep_step; sep_step
    rw [list_set2_eq u.oldLens hOldL D.verts.length gam.length]
    sep_apply hUnfRO.symm
    dsimp only [Spec.withCost, lcRunSphereLvlTraceSpec, lcRunLvlReuseSpace, layerSideMasksCost]
    simp only [ite_eq_left hcond, dite_eq_left hfOpen]
    sep_step
  · -- Non-final level (`i + 1 ≠ L`): write `coreV` into `pCoreVScr`, leave `pCoreVTop/pCoreETop` free
    sep_step
    sep_step from (⟨u.A_sph, Γf, ⟨u.fOpen, hfOpen⟩, u.sphCells, u.sphFaceAs, D, u.nG, u.mG, 0⟩ : SideMasksInput)
    have hSideEq : side = lcSideMaskDet u.A_sph.toMap Γf ⟨u.fOpen, hfOpen⟩ :=
      lcRun_side_eq_of_isFaceSideArray hSphV gam hfOpen ‹IsFaceSideArray _ _ _ _ _ _ side›
    subst hSideEq
    sep_apply (show Assn.tank (pReuseScr + 110 * u.S + 63 + (u.A_sph.F + u.A_sph.F)) 0 = 1 by
      simp [Assn.tank, Assn.free])
    sep_step
    -- Zero reusable scratch (including `pCoreVScr`; `then` branch auto-closed by `sep_step`)
    sep_step
    have hCoreVL : (bandCoreVertMaskDet u.nG u.A_sph (lcSideMaskDet u.A_sph.toMap Γf ⟨u.fOpen, hfOpen⟩)
        (cycleMarkArray u.A_sph.toMap Γf) u.sphCells u.sphFaceAs).length = u.nG :=
      coreV_len u.nG u.A_sph _ _ u.sphCells u.sphFaceAs
    sep_apply mk_reuse_full_block pReuseScr u.S u.A_sph.F u.nG _ _ _
      hSphF (by simp [lcSideMaskDet]) (by simp [cycleMarkArray]) hCoreVL
    sep_step from (278 * u.S + 159 + u.nG)
    sep_apply hBox2.symm
    sep_apply (tab_eq_lab (pPasteBuf + 4 * u.S + 18 + 84 * u.S + 48 + 84 * u.S + 48 + 84 * u.S + 48) u.A_sph).symm
    sep_apply (show Assn.list pGamCur (Γf.map Fin.val) = Assn.list pGamCur gam by rw [hΓf_val])
    sep_step; sep_step
    rw [list_set2_eq u.oldLens hOldL D.verts.length gam.length]
    sep_apply hUnfRO.symm
    dsimp only [Spec.withCost, lcRunSphereLvlTraceSpec, lcRunLvlReuseSpace, layerSideMasksCost]
    simp only [ite_eq_right hcond, dite_eq_left hfOpen]
    sep_step

end MinorDecomp
