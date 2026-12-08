module

public import MinorDecomp.Dyn.WramRefineGraftModChain5

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The first stage of the graft (`refGraftStage1`)

The graft keeps its work arrays in its scratch, cut into buffers of `bufLen` words: buffer `i`
starts at `pScr + i * bufLen`. A stage of the graft computes the addresses of the buffers that
one phase uses, and calls the phase. Its spec states the pre and the post with the data of a run
(`RefGraftRun`), so that the stages chain: the post of one stage is the pre of the next.

`refGraftStage1` runs Phase 1 (`refGraftPhase1`) on the buffers `0` to `15`. Its post gives the
queue of the explored nodes, the numbering of the vertices, the edges, the marks of the
blockages and the components by the output `RefGraftRun.p1` of the pure phase spec.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-- Runs Phase 1 on the buffers `0` to `15` of the scratch at `pScr`, of `L` words each. -/
wram_def refGraftStage1 (p1P : ℕ)
    (cap, root, B, nBlk, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pInF, pInX, pMapV, pInBlk,
     pBlk, pScr, L) {
  b1 := pScr + L
  b2 := pScr + 2 * L
  b3 := pScr + 3 * L
  b4 := pScr + 4 * L
  b5 := pScr + 5 * L
  b6 := pScr + 6 * L
  b7 := pScr + 7 * L
  b8 := pScr + 8 * L
  b9 := pScr + 9 * L
  b10 := pScr + 10 * L
  b11 := pScr + 11 * L
  b12 := pScr + 12 * L
  b13 := pScr + 13 * L
  b14 := pScr + 14 * L
  b15 := pScr + 15 * L
  nC := p1P(cap, root, B, nBlk, pLeft, pRight, pPar, pBagLen, pBag, pEdges, pInF, pInX, pMapV,
    pInBlk, pBlk, pScr, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15)
  return nC
}

/-- **Specification of `refGraftStage1`.** The pre owns the arrays of the tree, the marks, the
zero arrays `mapV` and `inBlk`, the list of the blockages and the buffers `0` to `15` with the
contents `R.s i`. The post gives the arrays that Phase 1 writes by `R.p1`; the buffers that later
stages do not read come back as blocks. -/
def refGraftStage1Spec (ws : ℕ) : Spec (RefGraftRun ws) where
  pre := fun R args =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.d.h.cap, R.d.h.root, dynBagCap R.d.k, R.d.BV.length, R.d.h.pPar, R.d.h.pLeft,
          R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.pInF, R.d.pInX, R.d.pMapV,
          R.d.pInBlk, pBlk, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      Assn.list R.d.h.pLeft R.d.a.left * Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pPar R.d.a.par * Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag * Assn.list R.d.h.pEdges R.d.a.edges *
      Assn.list R.d.pInF R.d.inF * Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pMapV (List.replicate R.d.n 0) *
      Assn.list R.d.pInBlk (List.replicate R.d.h.cap 0) * Assn.list pBlk R.d.blkL *
      Assn.list pScr (R.s 0) * Assn.list (pScr + R.d.bufLen) (R.s 1) *
      Assn.list (pScr + 2 * R.d.bufLen) (R.s 2) * Assn.list (pScr + 3 * R.d.bufLen) (R.s 3) *
      Assn.list (pScr + 4 * R.d.bufLen) (R.s 4) * Assn.list (pScr + 5 * R.d.bufLen) (R.s 5) *
      Assn.list (pScr + 6 * R.d.bufLen) (R.s 6) * Assn.list (pScr + 7 * R.d.bufLen) (R.s 7) *
      Assn.list (pScr + 8 * R.d.bufLen) (R.s 8) * Assn.list (pScr + 9 * R.d.bufLen) (R.s 9) *
      Assn.list (pScr + 10 * R.d.bufLen) (R.s 10) * Assn.list (pScr + 11 * R.d.bufLen) (R.s 11) *
      Assn.list (pScr + 12 * R.d.bufLen) (R.s 12) * Assn.list (pScr + 13 * R.d.bufLen) (R.s 13) *
      Assn.list (pScr + 14 * R.d.bufLen) (R.s 14) * Assn.list (pScr + 15 * R.d.bufLen) (R.s 15)
  post := fun R args o =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.d.h.cap, R.d.h.root, dynBagCap R.d.k, R.d.BV.length, R.d.h.pPar, R.d.h.pLeft,
          R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.pInF, R.d.pInX, R.d.pMapV,
          R.d.pInBlk, pBlk, pScr, R.d.bufLen] ∧
        o = R.p1.numComps⌝ *
      Assn.list R.d.h.pLeft R.d.a.left * Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pPar R.d.a.par * Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag * Assn.list R.d.h.pEdges R.d.a.edges *
      Assn.list R.d.pInF R.d.inF * Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pMapV R.p1.mapV * Assn.list R.d.pInBlk R.p1.inBlk * Assn.list pBlk R.d.blkL *
      Assn.list pScr R.p1.expOrd * Assn.list (pScr + R.d.bufLen) R.p1.vOf *
      Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU * Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      Assn.block (pScr + 4 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 5 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 6 * R.d.bufLen) (dynBagCap R.d.k) *
      Assn.list (pScr + 6 * R.d.bufLen + dynBagCap R.d.k) ((R.s 6).drop (dynBagCap R.d.k)) *
      Assn.block (pScr + 7 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 8 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 9 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 10 * R.d.bufLen) R.d.bufLen *
      Assn.list (pScr + 11 * R.d.bufLen) (R.p1.compId ++ (R.s 11).drop R.d1.NH) *
      Assn.list (pScr + 12 * R.d.bufLen) (R.p1.isUnb ++ (R.s 12).drop R.d1.NH) *
      Assn.list (pScr + 13 * R.d.bufLen) (R.p1.blkOfCid ++ (R.s 13).drop R.d1.NH) *
      Assn.block (pScr + 14 * R.d.bufLen) R.d.bufLen *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list (pScr + 15 * R.d.bufLen + 3) ((R.s 15).drop 3)

/-- The input of phase 1 of a run, with fields that reduce. -/
noncomputable abbrev RefGraftRun.d1r {ws : ℕ} (R : RefGraftRun ws) : RefGraftPhase1In where
  cap := R.d.h.cap
  n := R.d.n
  B := dynBagCap R.d.k
  nTot := R.d.nTot
  nBlk := R.d.BV.length
  root := R.d.nid R.d.D.tree.root
  g := ⟨R.d.a.par, R.d.a.left, R.d.a.right, R.d.a.bagLen, R.d.a.bag, R.d.a.edges⟩
  inFL := R.d.inF
  inXL := R.d.inX
  blkL := R.d.blkL
  mapV0 := List.replicate R.d.n 0
  inBlk0 := List.replicate R.d.h.cap 0
  q0 := R.s 0
  vOf0 := R.s 1
  eU0 := R.s 2
  eV0 := R.s 3
  hxU0 := R.s 4
  hxV0 := R.s 5
  tmp0 := (R.s 6).take (dynBagCap R.d.k)
  deg0 := R.s 7
  head0 := R.s 8
  cur0 := R.s 9
  adj0 := R.s 10
  comp0 := R.s 11
  isUnb0 := R.s 12
  blkOf0 := R.s 13
  bfsQ0 := R.s 14
  res0 := (R.s 15).take 3

lemma RefGraftRun.d1r_eq {ws : ℕ} (R : RefGraftRun ws) : R.d1r = R.d1 := rfl

/-- The start of buffer `i` of the scratch area is a word. -/
lemma refGraftMod_addr_lt {p L ws i : ℕ} (hi : i ≤ 53) (h : p + 53 * L < 2 ^ ws) :
    i * L < 2 ^ ws ∧ p + i * L < 2 ^ ws := by
  have : i * L ≤ 53 * L := Nat.mul_le_mul_right L hi
  wr_omega

/-- A block and a list after it fit in one block. -/
lemma refGraftMod_block_join {p k N : ℕ} {r : List ℕ} (h : k + r.length = N) :
    Assn.block p k * Assn.list (p + k) r ≤ Assn.block p N := by
  rw [← h, Assn.block_add]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block rfl)

/-- A procedure that meets a spec meets a spec with a smaller pre and a larger post, with the
same cost. -/
theorem refGraftMod_weaken {α : Type} {w : ℕ} {p : Program} {f : ℕ} {S S' : Spec α}
    {T : α → List ℕ → ℕ} (h : Meets w p f (S.withCost T))
    (hpre : ∀ x args, S'.pre x args ≤ S.pre x args)
    (hpost : ∀ x args v, S.post x args v ≤ S'.post x args v) :
    Meets w p f (S'.withCost T) :=
  Meets.weaken h fun x args _ hh c _ hx =>
    ⟨x, Assn.mul_le_mul_of_le (hpre x args) le_rfl hh c hx,
      fun v => le_trans (hpost x args v) (Assn.le_mul_gc _)⟩

/-- Hide the postcondition `Q` of `SE` behind a 1-node fvar across intermediate `sep_step`s.
Wrapped in `∧ True` so `subst_vars` leaves `Q'` abstract. -/
lemma se_hide_Q {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, (Q' = Q ∧ True) → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q :=
  h Q ⟨rfl, trivial⟩

/-- Hide the entire heap list `Hs` of `SE` behind a single 1-node fvar `[H]` across pure/arithmetic
`sep_step`s. Wrapped in `∧ True` so `subst_vars` leaves `H` abstract. -/
lemma se_hide_Hs {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ H : Assn, (H = Hs.prod ∧ True) → SE w p names l c [H] s Q) :
    SE w p names l c Hs s Q := by
  have := h Hs.prod ⟨rfl, trivial⟩
  simpa only [SE, List.prod_cons, List.prod_nil, mul_one] using this

/-- Restore the original heap list `Hs` after `se_hide_Hs`. -/
lemma se_unhide_Hs {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {H : Assn} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hEq : H = Hs.prod ∧ True) (h : SE w p names l c Hs s Q) :
    SE w p names l c [H] s Q := by
  simpa only [SE, List.prod_cons, List.prod_nil, mul_one, hEq.1] using h

/-- Linear AC rearrangement helpers for splitting and merging scratch buffers without quadratic
`ac_rfl` proofs over large products. -/
lemma assn_split_first {L A B C : Assn} (h : B = A * C) : L * B = (L * A) * C := by
  rw [h, mul_assoc]

lemma assn_split_pull {L R A B C : Assn} (h : B = A * C) :
    (L * R) * B = (L * A) * (R * C) := by
  rw [h]; ac_rfl

lemma assn_split_pull2 {L R A B C D : Assn} (h : B = (A * C) * D) :
    (L * R) * B = (L * A) * ((R * C) * D) := by
  rw [h]; ac_rfl

lemma assn_keep_left (L R A : Assn) : (L * R) * A = (L * A) * R := by ac_rfl

lemma assn_peel_left {L₁ L₂ R A : Assn} (h : L₁ * R ≤ L₂) :
    (L₁ * A) * R ≤ L₂ * A := by
  rw [← assn_keep_left]; exact Assn.mul_le_mul_of_le h le_rfl

lemma assn_peel_pair {L₁ L₂ R A B : Assn} (h : L₁ * R ≤ L₂) :
    (L₁ * A) * (R * B) ≤ L₂ * A * B := by
  rw [show (L₁ * A) * (R * B) = (L₁ * R) * (A * B) by ac_rfl,
    show L₂ * A * B = L₂ * (A * B) from mul_assoc _ _ _]
  exact Assn.mul_le_mul_of_le h le_rfl

lemma assn_peel_merge {L₁ L₂ R A B C : Assn} (h : L₁ * R ≤ L₂) (hab : A * B ≤ C) :
    (L₁ * A) * (R * B) ≤ L₂ * C := by
  rw [← assn_split_pull (B := A * B) rfl]
  exact Assn.mul_le_mul_of_le h hab

lemma assn_peel_merge3 {L₁ L₂ R A B D C : Assn} (h : L₁ * R ≤ L₂) (habd : A * B * D ≤ C) :
    (L₁ * A) * ((R * B) * D) ≤ L₂ * C := by
  rw [← assn_split_pull2 (B := A * B * D) rfl]
  exact Assn.mul_le_mul_of_le h habd

private lemma stage1_move_b6d (X b6d b7 b8 b9 b10 b11 b12 b13 b14 b15t b15d : Assn) :
    X * b6d * b7 * b8 * b9 * b10 * b11 * b12 * b13 * b14 * b15t * b15d =
    X * b7 * b8 * b9 * b10 * b11 * b12 * b13 * b14 * b15t * b6d * b15d := by
  ac_rfl

private noncomputable def refGraftStage1RawSpec (ws : ℕ) : Spec (RefGraftRun ws) where
  pre := fun R args =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.d.h.cap, R.d.h.root, dynBagCap R.d.k, R.d.BV.length, R.d.h.pPar, R.d.h.pLeft,
          R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.pInF, R.d.pInX, R.d.pMapV,
          R.d.pInBlk, pBlk, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      refGraftPhase1PreHeap R.d1r R.d.h.pLeft R.d.h.pRight R.d.h.pPar R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.pInF R.d.pInX R.d.pMapV R.d.pInBlk pBlk pScr (pScr + R.d.bufLen)
        (pScr + 2 * R.d.bufLen) (pScr + 3 * R.d.bufLen) (pScr + 4 * R.d.bufLen)
        (pScr + 5 * R.d.bufLen) (pScr + 6 * R.d.bufLen) (pScr + 7 * R.d.bufLen)
        (pScr + 8 * R.d.bufLen) (pScr + 9 * R.d.bufLen) (pScr + 10 * R.d.bufLen)
        (pScr + 11 * R.d.bufLen) (pScr + 12 * R.d.bufLen) (pScr + 13 * R.d.bufLen)
        (pScr + 14 * R.d.bufLen) (pScr + 15 * R.d.bufLen) *
      Assn.list (pScr + 6 * R.d.bufLen + dynBagCap R.d.k) ((R.s 6).drop (dynBagCap R.d.k)) *
      Assn.list (pScr + 15 * R.d.bufLen + 3) ((R.s 15).drop 3)
  post := fun R args o =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.d.h.cap, R.d.h.root, dynBagCap R.d.k, R.d.BV.length, R.d.h.pPar, R.d.h.pLeft,
          R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.pInF, R.d.pInX, R.d.pMapV,
          R.d.pInBlk, pBlk, pScr, R.d.bufLen] ∧
        o = R.p1.numComps⌝ *
      refGraftPhase1PostHeap R.d1r R.d.h.pLeft R.d.h.pRight R.d.h.pPar R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.pInF R.d.pInX R.d.pMapV R.d.pInBlk pBlk pScr (pScr + R.d.bufLen)
        (pScr + 2 * R.d.bufLen) (pScr + 3 * R.d.bufLen) (pScr + 4 * R.d.bufLen)
        (pScr + 5 * R.d.bufLen) (pScr + 6 * R.d.bufLen) (pScr + 7 * R.d.bufLen)
        (pScr + 8 * R.d.bufLen) (pScr + 9 * R.d.bufLen) (pScr + 10 * R.d.bufLen)
        (pScr + 11 * R.d.bufLen) (pScr + 12 * R.d.bufLen) (pScr + 13 * R.d.bufLen)
        (pScr + 14 * R.d.bufLen) (pScr + 15 * R.d.bufLen) *
      Assn.list (pScr + 6 * R.d.bufLen + dynBagCap R.d.k) ((R.s 6).drop (dynBagCap R.d.k)) *
      Assn.list (pScr + 15 * R.d.bufLen + 3) ((R.s 15).drop 3)

private theorem refGraftStage1Raw_meets {ws : ℕ} {prog : Program} {f p1P K : ℕ}
    (hp : prog.procs[f]? = some (refGraftStage1 p1P))
    (hp1 : Meets ws prog p1P ((refGraftPhase1Spec ws).withCost fun d _ =>
      K * refGraftPhase1Cost d)) :
    Meets ws prog f ((refGraftStage1RawSpec ws).withCost fun R _ =>
      K * refGraftPhase1Cost R.d1 + 200) := by
  sep_enter R with hws
  sep_words
  have hb4 : 4 ≤ R.d.bufLen := by have := R.bufLen_eq; wr_omega
  have hv : RefGraftPhase1Valid ws R.d1r := R.valid1
  have hroot : R.d.h.root = R.d.nid R.d.D.tree.root := R.hp.rep.root_eq
  have hnC_eq : R.d1r.rBfs.1 = R.p1.numComps := R.p1_eq.2.2.2.2.2.2.2.2.1
  -- The steps of the addresses are fast with `R.d.bufLen` as a variable `L` and a 3-atom heap.
  generalize hL0 : R.d.bufLen = L at *
  replace hL0 : R.d.bufLen = L ∧ True := ⟨hL0, trivial⟩
  have h64 : 64 < 2 ^ ws := by wr_omega
  have hw : L < 2 ^ ws := by wr_omega
  have ha1 : pScr + L < 2 ^ ws := by wr_omega
  obtain ⟨hm2, ha2⟩ := refGraftMod_addr_lt (i := 2) (by norm_num) hws
  obtain ⟨hm3, ha3⟩ := refGraftMod_addr_lt (i := 3) (by norm_num) hws
  obtain ⟨hm4, ha4⟩ := refGraftMod_addr_lt (i := 4) (by norm_num) hws
  obtain ⟨hm5, ha5⟩ := refGraftMod_addr_lt (i := 5) (by norm_num) hws
  obtain ⟨hm6, ha6⟩ := refGraftMod_addr_lt (i := 6) (by norm_num) hws
  obtain ⟨hm7, ha7⟩ := refGraftMod_addr_lt (i := 7) (by norm_num) hws
  obtain ⟨hm8, ha8⟩ := refGraftMod_addr_lt (i := 8) (by norm_num) hws
  obtain ⟨hm9, ha9⟩ := refGraftMod_addr_lt (i := 9) (by norm_num) hws
  obtain ⟨hm10, ha10⟩ := refGraftMod_addr_lt (i := 10) (by norm_num) hws
  obtain ⟨hm11, ha11⟩ := refGraftMod_addr_lt (i := 11) (by norm_num) hws
  obtain ⟨hm12, ha12⟩ := refGraftMod_addr_lt (i := 12) (by norm_num) hws
  obtain ⟨hm13, ha13⟩ := refGraftMod_addr_lt (i := 13) (by norm_num) hws
  obtain ⟨hm14, ha14⟩ := refGraftMod_addr_lt (i := 14) (by norm_num) hws
  obtain ⟨hm15, ha15⟩ := refGraftMod_addr_lt (i := 15) (by norm_num) hws
  apply se_hide_Q; intro Qpost hQpost
  apply se_hide_Hs; intro Hpre hHpre
  iterate 15 sep_step
  subst_vars
  obtain ⟨hL0, -⟩ := hL0
  subst hL0
  apply se_unhide_Hs hHpre; clear hHpre
  sep_step from R.d1r
  rw [hnC_eq] at hnC
  rw [hQpost.1]; clear hQpost
  sep_step
  rw [RefGraftRun.d1r_eq]; wr_omega

/-- **`refGraftStage1` meets its spec**, for Phase 1 with the cost `K * refGraftPhase1Cost`. -/
theorem refGraftStage1_meets {ws : ℕ} {prog : Program} {f p1P K : ℕ}
    (hp : prog.procs[f]? = some (refGraftStage1 p1P))
    (hp1 : Meets ws prog p1P ((refGraftPhase1Spec ws).withCost fun d _ =>
      K * refGraftPhase1Cost d)) :
    Meets ws prog f ((refGraftStage1Spec ws).withCost fun R _ =>
      K * refGraftPhase1Cost R.d1 + 200) := by
  refine refGraftMod_weaken (refGraftStage1Raw_meets hp hp1) ?_ ?_
  · intro R args
    refine iSup_mono fun pBlk => iSup_mono fun pScr => ?_
    have hb4 : 4 ≤ R.d.bufLen := by have := R.bufLen_eq; wr_omega
    have hBL : dynBagCap R.d.k ≤ R.d.bufLen := by
      have := Nat.le_mul_self (dynBagCap R.d.k); have := R.bufLen_eq; wr_omega
    rw [refGraftPhase1PreHeap_def,
      refGraftP1_split (p := pScr + 6 * R.d.bufLen) (k := dynBagCap R.d.k) (xs := R.s 6)
        (by rw [R.sL 6]; exact hBL),
      refGraftP1_split (p := pScr + 15 * R.d.bufLen) (k := 3) (xs := R.s 15)
        (by rw [R.sL 15]; wr_omega)]
    dsimp only [RefGraftRun.d1r]
    simp only [← mul_assoc]
    exact (stage1_move_b6d ..).le
  · intro R args o
    refine iSup_mono fun pBlk => iSup_mono fun pScr => ?_
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := R.p1_eq
    rw [refGraftPhase1PostHeap_def, RefGraftRun.d1r_eq,
      ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e10, ← e11, ← e12]
    dsimp only [RefGraftRun.d1]
    rw [R.sL 4, R.sL 5, R.sL 7, R.sL 8, R.sL 9, R.sL 10, R.sL 14]
    simp only [← mul_assoc]
    exact (stage1_move_b6d ..).symm.le

end MinorDecomp.Dyn
