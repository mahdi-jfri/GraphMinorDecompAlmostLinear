/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildEntry
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import MinorDecomp.Nest.L107ChildCylBounds
import MinorDecomp.Nest.BandAlgoLetterChildSets
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# `letterChildCyl` meets its spec

The proof follows the procedure.

1. It reads three words of the cylinder: the number of parts, the length (the start of the part
   after the last one), and the number of vertices (the first word of the part of the graph).
   `letterChildCyl_cyl_hdr` gives their values.
2. The pack (`letterChildCylPack`) writes the words of the sphere, `nV` zeros and `nV` words
   `1`. The zeros are the mask of `Z₂ = ∅` (`letterChildCyl_setMask_empty`), and the words `1`
   are the side words (`letterChildCyl_sideWords_const`).
4. It calls the core. The tables are turned into the forms of the core by the facts of
   `LetterChildCylParts`: at level `0` the region is the outstanding set (`regV_zero`,
   `regE_zero`).
5. The core writes the words of some child. They are the words of the child of `l107ChildOf`
   (`letterChildCyl_encode_eq`).
6. All the cells before the child words are one block, and so are all the cells after them.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## 1. Facts on the words -/

/-- **Three words of a cylinder**: word `0` is the number `N` of parts, word `N + 1` is the
length of the words, and the word at the place that word `2` names is the number of vertices of
the graph. The number of vertices is at most the length, since the rendition covers every vertex
(`lcRun_n_le_rend`) and is a part of the words. -/
theorem letterChildCyl_cyl_hdr {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) {cyl : List ℕ}
    (hcyl : cyl = encodeCylinder T hR arcChoice hN P) :
    ∃ (h0 : 0 < cyl.length) (h1 : cyl[0] + 1 < cyl.length) (h2 : 2 < cyl.length)
      (h3 : cyl[2] < cyl.length),
      cyl[cyl[0] + 1] = cyl.length ∧ cyl[cyl[2]] = S.graph.n ∧ S.graph.n ≤ cyl.length := by
  have hm := l107_cyl_meta_get T hR arcChoice hN P
  simp only at hm
  rw [← hcyl] at hm
  obtain ⟨_, g2, _, _, g5, _, g7, g8⟩ := hm
  have hE : cyl = encParts (cylParts T hR arcChoice hN P) := hcyl
  have hlen := encParts_length (cylParts T hR arcChoice hN P)
  have hz := encParts_getD_zero (cylParts T hR arcChoice hN P)
  have hst := encParts_getD_start (cylParts T hR arcChoice hN P) (le_refl _)
  have hfull := partStart_full (cylParts T hR arcChoice hN P)
  have hR3 := lcRun_part_len_le_encParts (cylParts T hR arcChoice hN P) (i := 3)
    (by rw [cylParts_length]; wr_omega)
  rw [cylParts_getD_rendition] at hR3
  have hnR := lcRun_n_le_rend hR
  rw [← hE] at hlen hz hst hfull hR3
  have h0 : 0 < cyl.length := by wr_omega
  have e0 : cyl[0] = (cylParts T hR arcChoice hN P).length := by
    rw [← List.getD_eq_getElem cyl 0 h0]; exact hz
  have h1 : cyl[0] + 1 < cyl.length := by rw [e0]; wr_omega
  have h2 : 2 < cyl.length := by wr_omega
  have e2 : cyl[2] = partStart (cylParts T hR arcChoice hN P) 1 := by
    rw [← List.getD_eq_getElem cyl 0 h2]; exact g2
  have h3 : cyl[2] < cyl.length := by rw [e2]; wr_omega
  refine ⟨h0, h1, h2, h3, ?_, ?_, by wr_omega⟩
  · rw [← List.getD_eq_getElem cyl 0 h1]
    simp only [e0]
    rw [hst, hfull]
  · rw [← List.getD_eq_getElem cyl 0 h3]
    simp only [e2]
    exact g5

/-- The mask of the empty set is all zeros. -/
theorem letterChildCyl_setMask_empty (N : ℕ) :
    setMask N ((∅ : Finset ℕ) : Set ℕ) = List.replicate N 0 := by
  simp [setMask, List.ofFn_const]

/-- When every vertex goes to the opening `0`, every side word is `1`. -/
theorem letterChildCyl_sideWords_const {k : ℕ} (N : ℕ) (o : Fin k) (ho : o.1 = 0) :
    sideWords N (fun _ => some o) = List.replicate N 1 := by
  simp [sideWords, ho, List.ofFn_const]

/-! ## 2. Facts on blocks -/

/-- A block and a list just after it are a block. -/
theorem letterChildCyl_block_list_le_block {a b n m : ℕ} {l : List ℕ} (hb : b = a + n)
    (hm : m = n + l.length) : Assn.block a n * Assn.list b l ≤ Assn.block a m := by
  rw [hb, hm, Assn.block_add]
  exact mul_le_mul' le_rfl (Assn.list_le_block rfl)

/-- A block and free cells just after it are a block. -/
theorem letterChildCyl_merge_back {a b n r : ℕ} (hb : b = a + n) :
    Assn.block a n * Assn.free b r ≤ Assn.block a (n + r) := by
  rw [hb, Assn.block_add]
  exact mul_le_mul' le_rfl (Assn.free_le_block _ _)

/-- A block and seven lists after it, each just after the last, are a block. The fifth list
starts `8` cells after the fourth, which has `8` words, and the last has `k₇` words. -/
theorem letterChildCyl_merge_front {a n₀ b₁ b₂ b₃ b₄ k₇ : ℕ} {l₁ l₂ l₃ l₄ l₅ l₆ l₇ : List ℕ}
    (h₁ : b₁ = a + n₀) (h₂ : b₂ = b₁ + l₁.length) (h₃ : b₃ = b₂ + l₂.length)
    (h₄ : b₄ = b₃ + l₃.length) (h₅ : l₄.length = 8) (h₇ : l₇.length = k₇) :
    Assn.block a n₀ * Assn.list b₁ l₁ * Assn.list b₂ l₂ * Assn.list b₃ l₃ * Assn.list b₄ l₄ *
        Assn.list (b₄ + 8) l₅ * Assn.list (b₄ + 8 + l₅.length) l₆ *
        Assn.list (b₄ + 8 + l₅.length + l₆.length) l₇ ≤
      Assn.block a (b₄ + 8 + l₅.length + l₆.length + k₇ - a) := by
  have s1 := letterChildCyl_block_list_le_block (a := a) (n := n₀) (b := b₁) (l := l₁)
    (m := n₀ + l₁.length) h₁ rfl
  have s2 := letterChildCyl_block_list_le_block (a := a) (n := n₀ + l₁.length) (b := b₂) (l := l₂)
    (m := n₀ + l₁.length + l₂.length) (by wr_omega) rfl
  have s3 := letterChildCyl_block_list_le_block (a := a) (n := n₀ + l₁.length + l₂.length)
    (b := b₃) (l := l₃) (m := n₀ + l₁.length + l₂.length + l₃.length) (by wr_omega) rfl
  have s4 := letterChildCyl_block_list_le_block (a := a)
    (n := n₀ + l₁.length + l₂.length + l₃.length) (b := b₄) (l := l₄)
    (m := n₀ + l₁.length + l₂.length + l₃.length + l₄.length) (by wr_omega) rfl
  have s5 := letterChildCyl_block_list_le_block (a := a)
    (n := n₀ + l₁.length + l₂.length + l₃.length + l₄.length) (b := b₄ + 8) (l := l₅)
    (m := n₀ + l₁.length + l₂.length + l₃.length + l₄.length + l₅.length) (by wr_omega) rfl
  have s6 := letterChildCyl_block_list_le_block (a := a)
    (n := n₀ + l₁.length + l₂.length + l₃.length + l₄.length + l₅.length)
    (b := b₄ + 8 + l₅.length) (l := l₆)
    (m := n₀ + l₁.length + l₂.length + l₃.length + l₄.length + l₅.length + l₆.length)
    (by wr_omega) rfl
  have s7 := letterChildCyl_block_list_le_block (a := a)
    (n := n₀ + l₁.length + l₂.length + l₃.length + l₄.length + l₅.length + l₆.length)
    (b := b₄ + 8 + l₅.length + l₆.length) (l := l₇)
    (m := b₄ + 8 + l₅.length + l₆.length + k₇ - a) (by wr_omega) (by wr_omega)
  refine le_trans (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
    (mul_le_mul' s1 le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) ?_
  refine le_trans (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' s2 le_rfl)
    le_rfl) le_rfl) le_rfl) le_rfl) ?_
  refine le_trans (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' s3 le_rfl) le_rfl)
    le_rfl) le_rfl) ?_
  refine le_trans (mul_le_mul' (mul_le_mul' (mul_le_mul' s4 le_rfl) le_rfl) le_rfl) ?_
  refine le_trans (mul_le_mul' (mul_le_mul' s5 le_rfl) le_rfl) ?_
  exact le_trans (mul_le_mul' s6 le_rfl) s7

/-- The memory of `letterChildCyl`, cut in its parts: the two cells of the result, the cells
of the pack (the sphere, the mask of `Z₂` and the side words), the memory of the core, and the
rest. -/
theorem letterChildCyl_free_split (a P C Q : ℕ) :
    Assn.free a (2 + P + C + Q) =
      (a ↦ 0) * (a + 1 ↦ 0) * Assn.free (a + 2) P * Assn.free (a + 2 + P) C *
      Assn.free (a + 2 + P + C) Q := by
  rw [show 2 + P + C + Q = (P + (C + Q)) + 1 + 1 by wr_omega, Assn.free_succ, Assn.free_succ,
    Assn.free_add', Assn.free_add', show a + 1 + 1 = a + 2 by wr_omega]
  simp only [mul_assoc]

/-- `letterChildCyl_free_split` for any memory `S` that holds the parts. -/
theorem letterChildCyl_free_split' (a S P C : ℕ) (h : 2 + P + C ≤ S) :
    Assn.free a S =
      (a ↦ 0) * (a + 1 ↦ 0) * Assn.free (a + 2) P * Assn.free (a + 2 + P) C *
      Assn.free (a + 2 + P + C) (S - (2 + P + C)) := by
  conv_lhs => rw [show S = 2 + P + C + (S - (2 + P + C)) by wr_omega]
  exact letterChildCyl_free_split a P C _

/-! ## 3. Space and time -/

/-- The parts of the memory fit in `letterChildCylSpace`: the two cells of the result, the cells
of the sphere, the two lists of `N ≤ cl` words and the memory of the core. -/
theorem letterChildCyl_space_le {n cl sl F N : ℕ} (hN : N ≤ cl) (hF : 1 + 4 * F + 5 ≤ sl) :
    2 + (1 + 4 * F + 25 + sl + N + N) + l107ChildCylCoreSpace n cl sl n ≤
      letterChildCylSpace n cl sl n := by
  unfold l107ChildCylCoreSpace letterChildCylSpace
  have hK : cl + sl + n + 1 ≤ (n + 1) * (cl + sl + n + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
  rw [Nat.mul_assoc, Nat.mul_assoc]
  wr_omega

/-- The memory `letterChildCylSpace` is at least `400 * (n + 1)`, and at least the sum of the
lengths. The entry computes it in words, so these bound each step of the sum. -/
theorem letterChildCyl_space_ge (n cl sl : ℕ) :
    400 * (n + 1) ≤ letterChildCylSpace n cl sl n ∧
      cl + sl + n + 1 ≤ letterChildCylSpace n cl sl n := by
  unfold letterChildCylSpace
  exact ⟨Nat.le_mul_of_pos_right _ (by wr_omega), Nat.le_mul_of_pos_left _ (by wr_omega)⟩

/-- The time of the core and of the pack, and a few more steps, fit in `letterChildCylCost`. -/
theorem letterChildCyl_cost_le {n cl sl N : ℕ} (hN : N ≤ cl) :
    l107ChildCylCoreCost n cl sl n + (500 * sl + 1500 + 14 * N + 200) + 1000 ≤
      letterChildCylCost n cl sl n := by
  unfold l107ChildCylCoreCost letterChildCylCost
  have hK : cl + sl + n + 1 ≤ (n + 1) * (cl + sl + n + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
  rw [Nat.mul_assoc, Nat.mul_assoc]
  wr_omega

/-! ## 4. The proof -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **`letterChildCyl` meets `letterChildCylSpec`**, when the pack and the core meet theirs. -/
theorem letterChildCyl_meets {w : ℕ} {p : Program} {fn packP coreP : ℕ}
    (hp : p.procs[fn]? = some (letterChildCyl packP coreP))
    (hpack : Meets w p packP
      ((letterChildCylPackSpec w).withCost fun x _ => letterChildCylPackCost x.1 x.2.2))
    (hcore : Meets w p coreP (l107ChildCylCoreSpec w)) :
    Meets w p fn ((letterChildCylSpec w).withCost fun x _ =>
      letterChildCylCost x.s.n x.cylEnc.length (lpSphereWords x.sp).length x.s.n) := by
  sep_enter x with hparts hsphok hfits
  -- Abstract the 30-atom, 32-quantifier postcondition into 1-node `Q'` BEFORE destructuring `x`!
  refine se_abstract_post fun Q' hQ => ?_
  rcases x with ⟨⟨D, p0, n, S, R, T, hR, arcChoice, s0, C, hN, K, P, c, κ, r, blk, L, Gd, gpairs,
    nG, gap, d, hs, hP, hgap, m, q, hmq, Z₂, side, hA, o⟩, sp, chTab, coreVL, coreEL, voutL, eoutL,
    cutL, joinL⟩
  have hp4 := hparts.2.2.2.2; have hp8 := hp4.2.2.2.2; have hp12 := hp8.2.2.2.2
  have hm := hparts.1; have hZ := hparts.2.1; have hside := hparts.2.2.1; have ho := hparts.2.2.2.1
  have hrev := hp4.1; have hnG := hp4.2.1; have hvalid := hp4.2.2.1; have hwords := hp4.2.2.2.1
  have hDlen := hp8.1; have hΓlen := hp8.2.1; have hcoreV := hp8.2.2.1; have hcoreE := hp8.2.2.2.1
  have hvout := hp12.1; have heout := hp12.2.1; have hcut := hp12.2.2.1; have hjoin := hp12.2.2.2
  clear hp12 hp8 hp4 hparts
  have hf4 := hfits.2.2.2.2; have hf8 := hf4.2.2.2.2
  have hfCyl := hfits.1; have hfGap := hfits.2.1; have hfCV := hfits.2.2.1; have hfCE := hfits.2.2.2.1
  have hfVo := hf4.1; have hfEo := hf4.2.1; have hfCut := hf4.2.2.1; have hfJoin := hf4.2.2.2.1
  have hfH := hf8.1; have hw10 := hf8.2
  clear hf8 hf4 hfits
  dsimp only [LetterChildCylInput.cylEnc, LetterChildCylInput.space, LetterChildCylInput.out,
    LetterChildCylInput.child] at *
  subst hm hZ hside
  rw [← hcoreV, ← hcoreE, ← hvout, ← heout, ← hcut, ← hjoin]
  obtain rfl : q = 3 * n := by wr_omega
  -- The words of the cylinder that the entry reads, the memory and the time.
  obtain ⟨hc0, hc1, hc2, hc3, ec1, ec2, hnle⟩ :=
    letterChildCyl_cyl_hdr T hR arcChoice hN P (cyl := encodeCylinder T hR arcChoice hN P) rfl
  have hW := lpSphereWords_length_decomp sp
  have hME := glueNodeMap_encode_length sp.M
  have hsps : letterChildCylSphSpace sp = 1 + 4 * sp.M.F + 25 + (lpSphereWords sp).length := rfl
  have hsp := letterChildCyl_space_le (n := n) (cl := (encodeCylinder T hR arcChoice hN P).length)
    (sl := (lpSphereWords sp).length) (F := sp.M.F) hnle (by wr_omega)
  have hco := letterChildCyl_cost_le (n := n) (cl := (encodeCylinder T hR arcChoice hN P).length)
    (sl := (lpSphereWords sp).length) hnle
  obtain ⟨h400, hTle⟩ := letterChildCyl_space_ge n (encodeCylinder T hR arcChoice hN P).length
    (lpSphereWords sp).length
  -- Phase 1: 4 initial loads from `cylP` over ONLY 2 atoms (`[cylP, H1]`)!
  refine se_hide_mask [true] fun H1 hH1 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH1 ⊢
  sep_step
  sep_step
  sep_step
  sep_step
  have hcl : cylLen = (encodeCylinder T hR arcChoice hN P).length := by
    subst hnParts; exact hcylLen.trans ec1
  have hnv : nV = S.graph.n := by subst hgS; exact hnV.trans ec2
  subst hcl hnv
  clear hcylLen hnV hnParts hgS hW hME hc0 hc1 hc2 hc3 ec1 ec2
  -- Unpack `H1` (index 1) and split `Assn.free pH x.space` (index 29).
  refine se_unpack_idx 1 rfl hH1 ?_; clear hH1
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_apply (letterChildCyl_free_split' pH _ (letterChildCylSphSpace sp + S.graph.n + S.graph.n)
    (l107ChildCylCoreSpace n (encodeCylinder T hR arcChoice hN P).length
      (lpSphereWords sp).length n) hsp)
  -- Hs = [0:cylP, 1:gapP, 2..22:21 sphere atoms, 23..28:6 core atoms,
  --       29:pH↦0, 30:pH+1↦0, 31:free pack, 32:free core, 33:free tail]
  -- Phase 2: `packP` call keeping ONLY 21 sphere atoms + `free pack` (23 atoms instead of 34).
  refine se_hide_mask [false, false,
    true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, true, false, false] fun H2 hH2 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH2 ⊢
  sep_step from (sp, chTab, S.graph.n)
  clear hsphok
  -- After `packP`, Hs = [0:H2, 1..21:21 sphere atoms, 22:block, 23:pSph, 24:pZ, 25:pSide]
  -- Hide the 21 sphere atoms ONCE into `Hsph` until the final `return`!
  refine se_hide_mask [true,
    false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false,
    true, true, true, true] fun Hsph hHsph => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hHsph ⊢
  -- Hs = [0:H2, 1:block, 2:pSph, 3:pZ, 4:pSide, 5:Hsph] (only 6 atoms!)
  sep_step
  sep_step
  sep_step
  sep_step
  -- Phase 3: unpack `H2` (index 0) and keep ONLY the 12 core atoms + `H3` (13 atoms instead of 39!).
  refine se_unpack_idx 0 rfl hH2 ?_; clear hH2
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Hs = [0:cylP, 1:gapP, 2..7:coreV..join, 8:pH↦0, 9:pH+1↦0, 10:free core, 11:free tail,
  --       12:block, 13:pSph, 14:pZ, 15:pSide, 16:Hsph]
  refine se_hide_mask [true, true, true, true, true, true, true, true,
    false, false, true, false, false, true, true, true, false] fun H3 hH3 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH3 ⊢
  -- The tables in the forms of the core.
  have hrevN : (d.rev o).toNat = 0 := by rw [hrev]; rfl
  have hwl : (d.sph o).words.length = (lpSphereWords sp).length := by rw [hwords]
  have hcs : l107ChildCylCoreSpace n (encodeCylinder T hR arcChoice hN P).length
      (d.sph o).words.length (nG o) = l107ChildCylCoreSpace n
        (encodeCylinder T hR arcChoice hN P).length (lpSphereWords sp).length n := by
    rw [hwl, hnG]
  have hcc : l107ChildCylCoreCost n (encodeCylinder T hR arcChoice hN P).length
      (d.sph o).words.length (nG o) = l107ChildCylCoreCost n
        (encodeCylinder T hR arcChoice hN P).length (lpSphereWords sp).length n := by
    rw [hwl, hnG]
  sep_apply (show Assn.list pSph (lpSphereWords sp) = Assn.list pSph (d.sph o).words by
    rw [hwords])
  sep_apply (show Assn.list (pSph + sphLen) (List.replicate S.graph.n 0) =
    Assn.list (pSph + sphLen) (setMask S.graph.n ((∅ : Finset ℕ) : Set ℕ)) by
      rw [letterChildCyl_setMask_empty])
  sep_apply (show Assn.list pSide (List.replicate S.graph.n 1) =
    Assn.list pSide (sideWords S.graph.n (fun _ => some o)) by
      rw [letterChildCyl_sideWords_const _ o ho])
  sep_apply (show Assn.free hc (l107ChildCylCoreSpace n (encodeCylinder T hR arcChoice hN P).length
      (lpSphereWords sp).length n) =
    Assn.free hc (l107ChildCylCoreSpace n (encodeCylinder T hR arcChoice hN P).length
      (d.sph o).words.length (nG o)) by rw [hcs])
  sep_apply (show Assn.list pVout (setMask S.graph.n d.Vout) =
    Assn.list pVout (setMask S.graph.n (d.regV 0)) by rw [d.regV_zero])
  sep_apply (show Assn.list pEout (setMask S.graph.m d.Eout) =
    Assn.list pEout (setMask S.graph.m (d.regE 0)) by rw [d.regE_zero])
  sep_step from (⟨D, p0, n, S, R, T, hR, arcChoice, s0, C, hN, K, P, c, κ, r, blk, L, Gd, gpairs,
    nG, gap, d, hs, hP, hgap, 0, 3 * n, hmq, ∅, fun _ => some o, hA, o⟩ : L107CylCoreInput)
  clear hfCyl hfGap hfCV hfCE hfVo hfEo hfCut hfJoin
  -- The words of the core are those of the child of `l107ChildOf`.
  have hout : encodeCylinder chData.ch.T_c chData.ch.hR_c (fun _ => false) chData.ch.hN_c
      (d.childRay hP hmq chData.ch) =
      encodeCylinder (d.l107ChildOf hmq hA o).some.ch.T_c (d.l107ChildOf hmq hA o).some.ch.hR_c
        (d.l107ChildOf hmq hA o).some.ch.arcChoice_c (d.l107ChildOf hmq hA o).some.ch.hN_c
        (d.childRay hP hmq (d.l107ChildOf hmq hA o).some.ch) := by
    rw [← chData.harc]
    exact d.letterChildCyl_encode_eq hP hmq o chData _
  have hlen := congrArg List.length hout
  -- Unpack `H3` (index 0): `Hsph` stays packed (20 atoms total instead of 40!).
  refine se_unpack_idx 0 rfl hH3 ?_; clear hH3
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Read the place and the length of the child words, and store them at `pH`.
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at houtP houtLen
  -- The cells from `pH + 2` to the child words are one block, and so are the cells after them.
  sep_apply (letterChildCyl_merge_front (a := pH + 2) (n₀ := 1 + 4 * sp.M.F + 25) (b₁ := pSph)
    (b₂ := pSph + sphLen) (b₃ := pSide) (b₄ := hc) (k₇ := nG o))
  sep_apply (letterChildCyl_merge_back (a := outP + outLen)
    (b := hc + l107ChildCylCoreSpace n (encodeCylinder T hR arcChoice hN P).length
      (lpSphereWords sp).length n))
  -- The masks of the region back in the form of the post.
  sep_apply (show Assn.list pVout (setMask S.graph.n (d.regV 0)) =
    Assn.list pVout (setMask S.graph.n d.Vout) by rw [d.regV_zero])
  sep_apply (show Assn.list pEout (setMask S.graph.m (d.regE 0)) =
    Assn.list pEout (setMask S.graph.m d.Eout) by rw [d.regE_zero])
  -- Unpack `Hsph` (still at index 4: `merge_front` stayed at 3, `merge_back` at 2, `pVout/pEout` > 4).
  refine se_unpack_idx 4 rfl hHsph ?_; clear hHsph
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- The return value and the time.
  have hspace : letterChildCylSpace n (encodeCylinder T hR arcChoice hN P).length
      (lpSphereWords sp).length n = 400 * (n + 1) *
        ((encodeCylinder T hR arcChoice hN P).length + sphLen + n + 1) := by
    rw [hsphLen]; rfl
  have hpc : letterChildCylPackCost sp S.graph.n =
      500 * (lpSphereWords sp).length + 1500 + 14 * S.graph.n + 200 := rfl
  rw [hQ]
  sep_step
  all_goals first | rfl | wr_omega | simp only [List.length_ofFn] |
    (simp only [setMask, sideWords, List.length_ofFn]; wr_omega) |
    (simp only [LetterChildCylInput.space, LetterChildCylInput.cylEnc]; wr_omega)

end

end MinorDecomp
