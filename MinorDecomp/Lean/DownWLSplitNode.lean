module

public import MinorDecomp.Lean.DownWLCollect
public import MinorDecomp.Lean.DownWLPart
public import MinorDecomp.Lean.DownWLSplitMath
public import MinorDecomp.Lean.DownWLTorso
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Case 3 of Lemma 9.9: split a node into well-linked parts

Let `y` be an internal node other than the root, whose children all have well-linked sides. Case
3 of Lemma 9.9 (`lem:downwlalgfinallem`) splits the hyperedges of `torso(y)` other than the one
of the parent edge into well-linked parts with Lemma 9.6, and then splits `y` by the parts of
size at least two with Lemma 8.3. The program `dwSplitNode` does this in three calls:

1. `dwCollect` writes the arena hyperedges of `y` below the parent into a buffer;
2. `pwPart` (Lemma 9.6) reorders them into parts `D` and writes the ends of the parts;
3. if there are at least two parts, a `0` before the ends makes them offsets of a family, and
   `sbdSplitFamily` (Lemma 8.3) splits `y` by this family.

It returns the number of parts. Its cost is that of Lemma 9.6, `2^{O(λ)} · r² · deg(y)`, plus
`O(∑ |V(e)| + deg(y))` for the rest.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

/-- Case 3 of Lemma 9.9 at the node `y`. -/
wram_def dwSplitNode (collectP partP famP : ℕ)
    (sbdDescP, y, kk, aP, fP, tP, stP, outP, hP, sI, sQ, blkP,
     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  hgDescP := mem[sbdDescP + 1]
  nParP := mem[sbdDescP + 7]
  nHeadP := mem[sbdDescP + 8]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  hTorsoEP := mem[sbdDescP + 17]
  n := collectP(nParP, nHeadP, hEdgeP, hNextP, hTorsoEP, y, aP)
  out1 := outP + 1
  h := partP(hgDescP, aP, n, kk, fP, tP, stP, out1, hP, sI, sQ, blkP)
  if 1 < h {
    mem[outP] := 0
    z := famP(sbdDescP, y, outP, aP, h, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P,
      om2P)
  } else {
  }
  return h
}

/-- `dwSplitNode` makes no random choice. -/
theorem dwSplitNode_noRand (collectP partP famP : ℕ) :
    (dwSplitNode collectP partP famP).NoRand := by
  wram_no_rand

namespace SBDState

/-- The capacities and word bounds that Lemma 8.3 needs to split `y` by at most `n` parts with
`n` hyperedges of `sumE` vertices in all. -/
structure DwFamCtx (w : ℕ) (S : SBDState) (y n sumE : ℕ) : Prop where
  nCap : S.nodeNext + n ≤ S.capN
  teCap : S.teNext + n ≤ S.capTE
  aCap : S.adhNext + sumE ≤ S.capA
  vCap : S.vNext + 2 * sumE ≤ S.hg.capV
  eCap : S.hg.edgeNext + n + 2 * n ≤ S.hg.capE
  iCap : S.hg.incNext + 3 * sumE ≤ S.hg.capI
  npW : n + 1 < 2 ^ w
  nW : S.nodeNext + n < 2 ^ w
  teW : 2 * (S.teNext + n) < 2 ^ w
  aW : S.adhNext + sumE < 2 ^ w
  vW : S.vNext + 2 * sumE + 1 < 2 ^ w
  sW : 2 * sumE + 1 < 2 ^ w
  numW : S.hg.numEdges + 2 * n + 4 < 2 ^ w
  totW : S.hg.totalInc + 3 * sumE < 2 ^ w
  degW : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + n + 2 * n + 3 < 2 ^ w
  szW : S.nSize.getD y 0 + sumE + 2 < 2 ^ w
  cW : n + 2 * sumE + 2 < 2 ^ w

/-- The logical input of `dwSplitNode` (also referenced by `DownWLTurn` / `DownSicTurn`). -/
structure DwSplitIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  y : ℕ
  kk : ℕ
  NB : ℕ
  A0 : List ℕ
  F : List ℕ
  T : List ℕ
  stk : List ℕ
  o : List ℕ
  nodeOut : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ

/-- The family of Lemma 8.3 that `dwSplitNode` splits `y` by: the parts `D`. -/
@[expose] def dwFam (x : DwSplitIn) (D : List (List ℕ)) : SplitFamilyIn :=
  ⟨x.G, x.L, x.S, x.y, 0 :: pwEnds 0 D, D.flatten, D.length, x.nodeOut, x.vOut, x.bdOut,
    x.gBdOut, x.touched, x.mapOut⟩

/-- The cost of `dwSplitNode`. -/
@[expose] def dwSplitCost (β r n sumE : ℕ) : ℕ :=
  pwPartCost β r n + 1700 * sumE + 5800 * n + 2000

/-! ## Scratch work areas of Lemmas 9.2 and 9.9 (`DwScr`) -/

/-- The scratch areas of the loops of Lemmas 9.2 and 9.9: `bufP` of `M` cells, `tcP` of `2M`
cells, ten arrays of `M` cells, `outP` of `1 + M` cells, `hP` of `4` cells, and three pairs of
cells. -/
structure DwScr where
  M : ℕ
  bufP : ℕ
  aP : ℕ
  fP : ℕ
  tP : ℕ
  stP : ℕ
  outP : ℕ
  hP : ℕ
  nodeOutP : ℕ
  vOutP : ℕ
  bdOutP : ℕ
  gBdOutP : ℕ
  tcP : ℕ
  moP : ℕ
  ohP : ℕ
  o2P : ℕ
  om2P : ℕ

/-- The scratch areas are below `2 ^ w`. -/
@[expose] def DwScr.Ok (w : ℕ) (sc : DwScr) : Prop :=
  sc.bufP + sc.M < 2 ^ w ∧ sc.aP + sc.M < 2 ^ w ∧ sc.fP + sc.M < 2 ^ w ∧ sc.tP + sc.M < 2 ^ w ∧
    sc.stP + sc.M < 2 ^ w ∧ sc.outP + sc.M + 1 < 2 ^ w ∧ sc.hP + 3 < 2 ^ w ∧
    sc.nodeOutP + sc.M < 2 ^ w ∧ sc.vOutP + sc.M < 2 ^ w ∧ sc.bdOutP + sc.M < 2 ^ w ∧
    sc.gBdOutP + sc.M < 2 ^ w ∧ sc.tcP + 2 * sc.M < 2 ^ w ∧ sc.moP + sc.M < 2 ^ w ∧
    sc.ohP + 2 < 2 ^ w ∧ sc.o2P + 2 < 2 ^ w ∧ sc.om2P + 2 < 2 ^ w

/-- The part of `DwScr` touched by `dwKids` (`tcP` and `o2P`). -/
@[irreducible] def DwScr.kidsAssn (sc : DwScr) : Assn :=
  Assn.block sc.tcP (2 * sc.M) * Assn.block sc.o2P 2

/-- The part of `DwScr` touched only by `pwPart` (`fP, tP, stP, hP`). -/
@[irreducible] def DwScr.pwAssn (sc : DwScr) : Assn :=
  Assn.block sc.fP sc.M * Assn.block sc.tP sc.M * Assn.block sc.stP sc.M * Assn.block sc.hP 4

/-- The part of `DwScr` touched only by `sbdSplitFamily` (plus `kidsAssn`). -/
@[irreducible] def DwScr.famAssn (sc : DwScr) : Assn :=
  sc.kidsAssn * Assn.block sc.nodeOutP sc.M * Assn.block sc.vOutP sc.M *
  Assn.block sc.bdOutP sc.M * Assn.block sc.gBdOutP sc.M * Assn.block sc.moP sc.M *
  Assn.block sc.ohP 2 * Assn.block sc.om2P 2

/-- The part of `DwScr` touched only by Case 3 (`dwSplitNode`/`scSplitNode`). -/
@[irreducible] def DwScr.c3RestAssn (sc : DwScr) : Assn :=
  Assn.block sc.aP sc.M * Assn.block sc.fP sc.M * Assn.block sc.tP sc.M * Assn.block sc.stP sc.M *
  Assn.block sc.outP 1 * Assn.block (sc.outP + 1) sc.M * Assn.block sc.hP 4 *
  Assn.block sc.nodeOutP sc.M * Assn.block sc.vOutP sc.M * Assn.block sc.bdOutP sc.M *
  Assn.block sc.gBdOutP sc.M * Assn.block sc.moP sc.M *
  Assn.block sc.ohP 2 * Assn.block sc.om2P 2

/-- The scratch areas of `dwCase3` (`kidsAssn * c3RestAssn`). -/
@[irreducible] def DwScr.c3Assn (sc : DwScr) : Assn :=
  sc.kidsAssn * sc.c3RestAssn

/-- All scratch areas of `dwStep`/`dwLoop`/`dwMain`/`dwLemma43` (`bufP * c3Assn`). -/
@[irreducible] def DwScr.assn (sc : DwScr) : Assn :=
  Assn.block sc.bufP sc.M * sc.c3Assn

lemma DwScr.kidsAssn_eq (sc : DwScr) :
    sc.kidsAssn = Assn.block sc.tcP (2 * sc.M) * Assn.block sc.o2P 2 := by
  unfold DwScr.kidsAssn; rfl

lemma DwScr.pwAssn_eq (sc : DwScr) :
    sc.pwAssn = Assn.block sc.fP sc.M * Assn.block sc.tP sc.M *
      Assn.block sc.stP sc.M * Assn.block sc.hP 4 := by
  unfold DwScr.pwAssn; rfl

lemma DwScr.famAssn_eq (sc : DwScr) :
    sc.famAssn =
      Assn.block sc.nodeOutP sc.M * Assn.block sc.vOutP sc.M *
      Assn.block sc.bdOutP sc.M * Assn.block sc.gBdOutP sc.M *
      Assn.block sc.tcP (2 * sc.M) * Assn.block sc.moP sc.M *
      Assn.block sc.ohP 2 * Assn.block sc.o2P 2 * Assn.block sc.om2P 2 := by
  unfold DwScr.famAssn DwScr.kidsAssn; ac_rfl

lemma DwScr.c3RestAssn_eq (sc : DwScr) :
    sc.c3RestAssn =
      Assn.block sc.aP sc.M * Assn.block sc.fP sc.M * Assn.block sc.tP sc.M *
      Assn.block sc.stP sc.M * Assn.block sc.outP 1 * Assn.block (sc.outP + 1) sc.M *
      Assn.block sc.hP 4 * Assn.block sc.nodeOutP sc.M * Assn.block sc.vOutP sc.M *
      Assn.block sc.bdOutP sc.M * Assn.block sc.gBdOutP sc.M * Assn.block sc.moP sc.M *
      Assn.block sc.ohP 2 * Assn.block sc.om2P 2 := by
  unfold DwScr.c3RestAssn; rfl

lemma DwScr.c3Assn_eq (sc : DwScr) : sc.c3Assn = sc.kidsAssn * sc.c3RestAssn := by
  unfold DwScr.c3Assn; rfl

lemma DwScr.c3Assn_split (sc : DwScr) :
    sc.c3Assn = Assn.block sc.aP sc.M * Assn.block sc.outP 1 * Assn.block (sc.outP + 1) sc.M *
      sc.pwAssn * sc.famAssn := by
  unfold DwScr.c3Assn DwScr.c3RestAssn DwScr.pwAssn DwScr.famAssn; ac_rfl

lemma DwScr.assn_eq (sc : DwScr) : sc.assn = Assn.block sc.bufP sc.M * sc.c3Assn := by
  unfold DwScr.assn; rfl

lemma DwScr.assn_le_gc (sc : DwScr) : sc.assn ≤ Assn.gc := by
  refine Assn.NoDebt.le_gc ?_
  rw [sc.assn_eq, sc.c3Assn_eq, sc.kidsAssn_eq, sc.c3RestAssn_eq]
  exact (Assn.noDebt_block _ _).mul (((Assn.noDebt_block _ _).mul (Assn.noDebt_block _ _)).mul
    ((((((((((((((Assn.noDebt_block _ _).mul (Assn.noDebt_block _ _)).mul
      (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul
      (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul
      (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul
      (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)))

lemma dw_block_eq_list (a n : ℕ) :
    Assn.block a n = ⨆ (l : List ℕ), ⌜l.length = n⌝ * Assn.list a l := rfl

lemma dw_block_split_le (a k m : ℕ) (h : k ≤ m) :
    Assn.block a m = Assn.block a k * Assn.block (a + k) (m - k) := by
  simpa only [Nat.add_sub_of_le h] using Assn.block_add a k (m - k)

lemma dw_block_one_eq (a : ℕ) : Assn.block a 1 = ⨆ (x : ℕ), (a ↦ x) := by
  rw [Assn.block_succ]; congr 1; funext x; rw [Assn.block_zero, mul_one]

lemma dw_cell_le_block_one (a x : ℕ) : (a ↦ x) ≤ Assn.block a 1 := by
  rw [dw_block_one_eq]; exact Assn.le_iSup_of x le_rfl

lemma dw_block_two_eq (a : ℕ) : Assn.block a 2 = ⨆ (x : ℕ) (y : ℕ), (a ↦ x) * (a + 1 ↦ y) := by
  rw [Assn.block_succ]; congr 1; funext x
  rw [Assn.block_succ, Assn.mul_iSup]; congr 1; funext y; rw [Assn.block_zero, mul_one]

lemma dw_cells_le_block_two (a x y : ℕ) : (a ↦ x) * (a + 1 ↦ y) ≤ Assn.block a 2 := by
  rw [dw_block_two_eq]; exact Assn.le_iSup_of x (Assn.le_iSup_of y le_rfl)

lemma dw_block_four_eq (a : ℕ) :
    Assn.block a 4 =
      ⨆ (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ),
        (a ↦ s0) * (a + 1 ↦ s1) * (a + 2 ↦ s2) * (a + 3 ↦ s3) := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Assn.block_succ]
  congr 1; funext s0
  rw [show (3 : ℕ) = 2 + 1 from rfl, Assn.block_succ, Assn.mul_iSup]
  congr 1; funext s1
  rw [show (2 : ℕ) = 1 + 1 from rfl, Assn.block_succ, Assn.mul_iSup, Assn.mul_iSup]
  congr 1; funext s2
  rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.block_succ, Assn.mul_iSup, Assn.mul_iSup, Assn.mul_iSup]
  congr 1; funext s3
  rw [Assn.block_zero, mul_one]
  simp only [mul_assoc, Nat.add_assoc]

lemma dw_cells_le_block_four (a s0 s1 s2 s3 : ℕ) :
    (a ↦ s0) * (a + 1 ↦ s1) * (a + 2 ↦ s2) * (a + 3 ↦ s3) ≤ Assn.block a 4 := by
  rw [dw_block_four_eq]
  exact Assn.le_iSup_of s0 (Assn.le_iSup_of s1 (Assn.le_iSup_of s2 (Assn.le_iSup_of s3 le_rfl)))

private lemma dw_pure_mul_pair (P Q : Prop) (A B : Assn) :
    (⌜P⌝ * A) * (⌜Q⌝ * B) = ⌜P ∧ Q⌝ * (A * B) := by
  ext h c
  rw [Assn.mul_apply, Assn.pure_mul_apply, Assn.mul_apply]
  constructor
  · rintro ⟨h1, h2, c1, c2, hd, rfl, rfl, ha, hb⟩
    rw [Assn.pure_mul_apply] at ha hb
    exact ⟨⟨ha.1, hb.1⟩, h1, h2, c1, c2, hd, rfl, rfl, ha.2, hb.2⟩
  · rintro ⟨⟨hp, hq⟩, h1, h2, c1, c2, hd, rfl, rfl, ha, hb⟩
    exact ⟨h1, h2, c1, c2, hd, rfl, rfl,
      Assn.pure_mul_apply.mpr ⟨hp, ha⟩, Assn.pure_mul_apply.mpr ⟨hq, hb⟩⟩

lemma DwScr.pwAssn_unpack (sc : DwScr) {n : ℕ} (hn : n ≤ sc.M) :
    sc.pwAssn =
      (⨆ (F : List ℕ) (T : List ℕ) (stk : List ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ),
        ⌜F.length = n ∧ T.length = n ∧ stk.length = n⌝ *
        Assn.list sc.fP F * Assn.list sc.tP T * Assn.list sc.stP stk *
        (sc.hP ↦ s0) * (sc.hP + 1 ↦ s1) * (sc.hP + 2 ↦ s2) * (sc.hP + 3 ↦ s3)) *
      (Assn.block (sc.fP + n) (sc.M - n) * Assn.block (sc.tP + n) (sc.M - n) *
        Assn.block (sc.stP + n) (sc.M - n)) := by
  rw [sc.pwAssn_eq, dw_block_split_le sc.fP n sc.M hn, dw_block_split_le sc.tP n sc.M hn,
    dw_block_split_le sc.stP n sc.M hn]
  have hre :
      Assn.block sc.fP n * Assn.block (sc.fP + n) (sc.M - n) *
        (Assn.block sc.tP n * Assn.block (sc.tP + n) (sc.M - n)) *
        (Assn.block sc.stP n * Assn.block (sc.stP + n) (sc.M - n)) * Assn.block sc.hP 4 =
      (Assn.block sc.fP n * Assn.block sc.tP n * Assn.block sc.stP n * Assn.block sc.hP 4) *
        (Assn.block (sc.fP + n) (sc.M - n) * Assn.block (sc.tP + n) (sc.M - n) *
          Assn.block (sc.stP + n) (sc.M - n)) := by ac_rfl
  rw [hre]; congr 1
  rw [dw_block_eq_list sc.fP n, dw_block_eq_list sc.tP n, dw_block_eq_list sc.stP n,
    dw_block_four_eq sc.hP]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  ext h c
  simp only [Assn.iSup_apply]
  constructor
  · rintro ⟨s0, s1, s2, s3, stk, T, F, hx⟩
    rw [dw_pure_mul_pair, dw_pure_mul_pair, and_assoc] at hx
    simp only [mul_assoc] at hx
    exact ⟨F, T, stk, s0, s1, s2, s3, by simpa only [mul_assoc] using hx⟩
  · rintro ⟨F, T, stk, s0, s1, s2, s3, hx⟩
    refine ⟨s0, s1, s2, s3, stk, T, F, ?_⟩
    rw [dw_pure_mul_pair, dw_pure_mul_pair, and_assoc]
    simpa only [mul_assoc] using hx

lemma DwScr.pwAssn_pack (sc : DwScr) {n : ℕ} (hn : n ≤ sc.M)
    {F T stk : List ℕ} (hF : F.length = n) (hT : T.length = n) (hS : stk.length = n)
    (s0 s1 s2 s3 : ℕ) :
    Assn.list sc.fP F * Assn.list sc.tP T * Assn.list sc.stP stk *
      (sc.hP ↦ s0) * (sc.hP + 1 ↦ s1) * (sc.hP + 2 ↦ s2) * (sc.hP + 3 ↦ s3) *
      (Assn.block (sc.fP + n) (sc.M - n) * Assn.block (sc.tP + n) (sc.M - n) *
        Assn.block (sc.stP + n) (sc.M - n)) ≤ sc.pwAssn := by
  rw [sc.pwAssn_eq, dw_block_split_le sc.fP n sc.M hn, dw_block_split_le sc.tP n sc.M hn,
    dw_block_split_le sc.stP n sc.M hn]
  have hL :
      Assn.list sc.fP F * Assn.list sc.tP T * Assn.list sc.stP stk *
        (sc.hP ↦ s0) * (sc.hP + 1 ↦ s1) * (sc.hP + 2 ↦ s2) * (sc.hP + 3 ↦ s3) *
        (Assn.block (sc.fP + n) (sc.M - n) * Assn.block (sc.tP + n) (sc.M - n) *
          Assn.block (sc.stP + n) (sc.M - n)) =
      (Assn.list sc.fP F * Assn.block (sc.fP + n) (sc.M - n)) *
      (Assn.list sc.tP T * Assn.block (sc.tP + n) (sc.M - n)) *
      (Assn.list sc.stP stk * Assn.block (sc.stP + n) (sc.M - n)) *
      ((sc.hP ↦ s0) * (sc.hP + 1 ↦ s1) * (sc.hP + 2 ↦ s2) * (sc.hP + 3 ↦ s3)) := by ac_rfl
  rw [hL]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.list_le_block hF) le_rfl)
    (Assn.mul_le_mul_of_le (Assn.list_le_block hT) le_rfl))
    (Assn.mul_le_mul_of_le (Assn.list_le_block hS) le_rfl))
    (dw_cells_le_block_four sc.hP s0 s1 s2 s3)

lemma DwScr.famAssn_pack (sc : DwScr)
    {nodeOut vOut bdOut gBdOut tc mo : List ℕ}
    (hNO : nodeOut.length = sc.M) (hVO : vOut.length = sc.M) (hBO : bdOut.length = sc.M)
    (hGB : gBdOut.length = sc.M) (hTC : tc.length = 2 * sc.M) (hMO : mo.length = sc.M)
    (a0 a1 b0 b1 c0 c1 : ℕ) :
    Assn.list sc.nodeOutP nodeOut * Assn.list sc.vOutP vOut * Assn.list sc.bdOutP bdOut *
      Assn.list sc.gBdOutP gBdOut * Assn.list sc.tcP tc * Assn.list sc.moP mo *
      (sc.ohP ↦ a0) * (sc.ohP + 1 ↦ a1) * (sc.o2P ↦ b0) * (sc.o2P + 1 ↦ b1) *
      (sc.om2P ↦ c0) * (sc.om2P + 1 ↦ c1) ≤ sc.famAssn := by
  rw [sc.famAssn_eq]
  have hL :
      Assn.list sc.nodeOutP nodeOut * Assn.list sc.vOutP vOut * Assn.list sc.bdOutP bdOut *
        Assn.list sc.gBdOutP gBdOut * Assn.list sc.tcP tc * Assn.list sc.moP mo *
        (sc.ohP ↦ a0) * (sc.ohP + 1 ↦ a1) * (sc.o2P ↦ b0) * (sc.o2P + 1 ↦ b1) *
        (sc.om2P ↦ c0) * (sc.om2P + 1 ↦ c1) =
      Assn.list sc.nodeOutP nodeOut * Assn.list sc.vOutP vOut * Assn.list sc.bdOutP bdOut *
        Assn.list sc.gBdOutP gBdOut * Assn.list sc.tcP tc * Assn.list sc.moP mo *
        ((sc.ohP ↦ a0) * (sc.ohP + 1 ↦ a1)) * ((sc.o2P ↦ b0) * (sc.o2P + 1 ↦ b1)) *
        ((sc.om2P ↦ c0) * (sc.om2P + 1 ↦ c1)) := by ac_rfl
  rw [hL]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.list_le_block hNO) (Assn.list_le_block hVO))
        (Assn.list_le_block hBO)) (Assn.list_le_block hGB))
      (Assn.list_le_block hTC)) (Assn.list_le_block hMO))
    (dw_cells_le_block_two sc.ohP a0 a1))
    (dw_cells_le_block_two sc.o2P b0 b1))
    (dw_cells_le_block_two sc.om2P c0 c1)

/-! ## Opaque `sbdAssn` splits (never unfolding untouched SBD arrays) -/

/-- The SBD arrays not touched by `dwCollect` or `pwPart`. -/
@[irreducible] def dwSbdRest (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
  Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg * Assn.list L.nSizeP S.nSize *
  Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
  Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hNodeP S.hNode *
  Assn.list L.hOppP S.hOpp * Assn.list L.hPrevP S.hPrev *
  sbdAdhAssn L S * Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH *
  Assn.list L.gMarkP S.gMark

lemma dwSbd_split (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      dwSbdRest L S * Assn.list L.descP L.descList * collectAssn L S * hgAssn L.hgL S.hg := by
  unfold sbdAssn dwSbdRest sbdNodeAssn sbdEdgeAssn sbdArenaAssn collectAssn; ac_rfl

/-- The SBD arrays not touched by `dwCollect`, `parArena`, or `scPart`. -/
@[irreducible] def scSbdRest (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
  Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg * Assn.list L.nSizeP S.nSize *
  Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
  Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hOppP S.hOpp * Assn.list L.hPrevP S.hPrev *
  sbdAdhAssn L S * Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH *
  Assn.list L.gMarkP S.gMark

lemma scSbd_split (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      scSbdRest L S * Assn.list L.descP L.descList * collectAssn L S *
      Assn.list L.hNodeP S.hNode * hgAssn L.hgL S.hg := by
  unfold sbdAssn scSbdRest sbdNodeAssn sbdEdgeAssn sbdArenaAssn collectAssn; ac_rfl

/-- The SBD arrays other than `descList` and `nDeg` (used by `dwCase3`). -/
@[irreducible] def dwSbdNoDeg (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
  Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nSizeP S.nSize *
  Assn.list L.nParEdgeP S.nParEdge * Assn.list L.nEdgeHeadP S.nEdgeHead *
  sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S

lemma dwSbd_nDeg_split (L : SBDLayout) (S : SBDState) :
    sbdAssn L S = dwSbdNoDeg L S * Assn.list L.descP L.descList * Assn.list L.nDegP S.nDeg := by
  unfold sbdAssn dwSbdNoDeg sbdNodeAssn; ac_rfl

/-! ## Generic `DwScr`-bundled split-node specification -/

/-- The bundled input of `dwSplitNode` and `scSplitNode`: the store, node, adhesion bound,
number of work areas, and scratch bundle `dw`. -/
structure DwSplitNodeIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  y : ℕ
  kk : ℕ
  NB : ℕ
  dw : DwScr

/-- What `dwSplitNode` proves about its output: the parts `D` of Lemma 9.6 and the new store. -/
@[expose] def DwSplitOk (w : ℕ) (x : DwSplitIn) (D : List (List ℕ)) (S' : SBDState)
    (nodeOut' : List ℕ) : Prop :=
  D.flatten.Perm (x.S.childArena x.y) ∧ (∀ C ∈ D, C ≠ []) ∧
    (∀ C ∈ D, x.S.hg.toHGraph.IsWellLinked C.toFinset) ∧
    (∀ C ∈ D, x.S.hg.toHGraph.lam C.toFinset ≤
      x.S.hg.toHGraph.lam (x.S.childArena x.y).toFinset) ∧
    D.length ≤ 2 ^ x.S.hg.toHGraph.lam (x.S.childArena x.y).toFinset ∧
    ((D.length ≤ 1 ∧ S' = x.S) ∨ (2 ≤ D.length ∧ SplitFamilyPost (dwFam x D) S' nodeOut')) ∧
    x.L.AddrsOk S' w

/-- Generic split-node specification shared by Lemma 9.9 (`dwSplitNode`) and Lemma 9.2
(`scSplitNode`), with all scratch buffers bundled in `x.dw.c3Assn`. -/
@[expose] def dwSplitNodeSpecGen (w : ℕ) (Extra : ℕ → Prop)
    (PostOk : DwSplitIn → List (List ℕ) → SBDState → List ℕ → Prop) : Spec DwSplitNodeIn where
  pre := fun x args =>
    ⨆ (sI : ℕ) (sQ : ℕ) (blkP : ℕ),
      let n := (x.S.childArena x.y).length
      let sumE := lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)
      ⌜args = [x.L.descP, x.y, x.kk, x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP,
          sI, sQ, blkP, x.dw.nodeOutP, x.dw.vOutP, x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP, x.dw.moP,
          x.dw.ohP, x.dw.o2P, x.dw.om2P] ∧
        x.S.ValidAdh x.G ∧ x.y < x.S.capN ∧ x.S.nActive.getD x.y 0 = 1 ∧
        x.S.nIsLeaf.getD x.y 0 = 0 ∧ x.y ≠ x.S.root ∧
        (∀ hV : x.S.Valid x.G, hV.toSBD.adhSize ≤ x.kk) ∧ Extra x.kk ∧
        2 * 2 ^ x.kk ≤ x.NB ∧ x.kk * n ≤ sI ∧ x.kk * x.kk * n ≤ sQ ∧
        (x.S.nodeHalfEdges x.y).length ≤ x.dw.M ∧ n ≤ x.dw.M ∧ sumE ≤ x.dw.M ∧
        DwFamCtx w x.S x.y n sumE ∧
        x.L.AddrsOk x.S w ∧ n + sI + 2 < 2 ^ w ∧ 23 < 2 ^ w ∧
        blkP + x.NB * pwBlk sI sQ < 2 ^ w ∧ x.dw.Ok w⌝ *
      sbdAssn x.L x.S * Assn.tank blkP (x.NB * pwBlk sI sQ) * x.dw.c3Assn
  post := fun x args v =>
    ⨆ (sI : ℕ) (sQ : ℕ) (blkP : ℕ) (D : List (List ℕ)) (S' : SBDState),
      ⌜args = [x.L.descP, x.y, x.kk, x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP,
          sI, sQ, blkP, x.dw.nodeOutP, x.dw.vOutP, x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP, x.dw.moP,
          x.dw.ohP, x.dw.o2P, x.dw.om2P] ∧
        v = D.length ∧
        (∃ (xs : DwSplitIn) (nodeOut' : List ℕ),
          xs.G = x.G ∧ xs.L = x.L ∧ xs.S = x.S ∧ xs.y = x.y ∧ xs.kk = x.kk ∧
          PostOk xs D S' nodeOut')⌝ *
      sbdAssn x.L S' * x.dw.c3Assn

/-- **Case 3 of Lemma 9.9.** -/
abbrev dwSplitNodeSpec (w : ℕ) : Spec DwSplitNodeIn :=
  dwSplitNodeSpecGen w (fun _ => True) (DwSplitOk w)

/-! ## Shared helpers and unified `if 1 < h { mem[outP] := 0; famP(...); } return h` tail -/

lemma dw_edgeSetWork_eq (H : HGraph ℕ ℕ) (C : List ℕ) :
    edgeSetWork H C = lsSumInc H C + C.length + 1 := by
  unfold edgeSetWork lsSumInc
  induction C with
  | nil => simp
  | cons e C ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; wr_omega

lemma dw_length_le_flatten {D : List (List ℕ)} (hne : ∀ C ∈ D, C ≠ []) :
    D.length ≤ D.flatten.length := by
  induction D with
  | nil => simp
  | cons C D ih =>
    have h1 := List.length_pos_of_ne_nil (hne C (List.mem_cons_self ..))
    have h2 := ih fun C' h => hne C' (List.mem_cons_of_mem _ h)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    wr_omega

private lemma dw_pack_c3_of_parts (dw : DwScr) {n : ℕ} (hn : n ≤ dw.M)
    {A_head o_head : List ℕ} (hA : A_head.length = n) (ho : o_head.length = n) :
    Assn.list dw.aP A_head * Assn.block (dw.aP + n) (dw.M - n) *
      Assn.block dw.outP 1 *
      Assn.list (dw.outP + 1) o_head * Assn.block (dw.outP + 1 + n) (dw.M - n) *
      dw.pwAssn * dw.famAssn ≤ dw.c3Assn := by
  rw [dw.c3Assn_split, dw_block_split_le dw.aP n dw.M hn,
    dw_block_split_le (dw.outP + 1) n dw.M hn]
  have hL :
      Assn.list dw.aP A_head * Assn.block (dw.aP + n) (dw.M - n) *
        Assn.block dw.outP 1 *
        Assn.list (dw.outP + 1) o_head * Assn.block (dw.outP + 1 + n) (dw.M - n) *
        dw.pwAssn * dw.famAssn =
      (Assn.list dw.aP A_head * Assn.block (dw.aP + n) (dw.M - n)) *
        Assn.block dw.outP 1 *
        (Assn.list (dw.outP + 1) o_head * Assn.block (dw.outP + 1 + n) (dw.M - n)) *
        dw.pwAssn * dw.famAssn := by ac_rfl
  rw [hL]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.list_le_block hA) le_rfl) le_rfl)
    (Assn.mul_le_mul_of_le (Assn.list_le_block ho) le_rfl)) le_rfl) le_rfl

private lemma dw_pack_c3_of_fam_parts (dw : DwScr) {n k : ℕ} (hn : n ≤ dw.M) (hk : k ≤ n)
    {D_flat E_off : List ℕ} (hD : D_flat.length = n) (hE : E_off.length = k) :
    Assn.list dw.outP (0 :: E_off) * Assn.list dw.aP D_flat *
      Assn.block (dw.aP + n) (dw.M - n) *
      Assn.block (dw.outP + 1 + k) (n - k) * Assn.block (dw.outP + 1 + n) (dw.M - n) *
      dw.pwAssn * dw.famAssn ≤ dw.c3Assn := by
  rw [dw.c3Assn_split, Assn.list_cons, dw_block_split_le dw.aP n dw.M hn,
    dw_block_split_le (dw.outP + 1) n dw.M hn, dw_block_split_le (dw.outP + 1) k n hk]
  have hL :
      (dw.outP ↦ 0) * Assn.list (dw.outP + 1) E_off * Assn.list dw.aP D_flat *
        Assn.block (dw.aP + n) (dw.M - n) *
        Assn.block (dw.outP + 1 + k) (n - k) * Assn.block (dw.outP + 1 + n) (dw.M - n) *
        dw.pwAssn * dw.famAssn =
      (Assn.list dw.aP D_flat * Assn.block (dw.aP + n) (dw.M - n)) *
        (dw.outP ↦ 0) *
        ((Assn.list (dw.outP + 1) E_off * Assn.block (dw.outP + 1 + k) (n - k)) *
          Assn.block (dw.outP + 1 + n) (dw.M - n)) *
        dw.pwAssn * dw.famAssn := by ac_rfl
  rw [hL]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.list_le_block hD) le_rfl)
    (dw_cell_le_block_one dw.outP 0))
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block hE) le_rfl) le_rfl))
    le_rfl) le_rfl

private lemma dw_famAssn_unpack_le (dw : DwScr) :
    dw.famAssn ≤
      ⨆ (nodeOut : List ℕ) (vOut : List ℕ) (bdOut : List ℕ) (gBdOut : List ℕ)
        (tc : List ℕ) (mo : List ℕ) (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      ⌜nodeOut.length = dw.M ∧ vOut.length = dw.M ∧ bdOut.length = dw.M ∧
        gBdOut.length = dw.M ∧ tc.length = 2 * dw.M ∧ mo.length = dw.M⌝ *
      (Assn.list dw.nodeOutP nodeOut * Assn.list dw.vOutP vOut * Assn.list dw.bdOutP bdOut *
        Assn.list dw.gBdOutP gBdOut * Assn.list dw.tcP tc * Assn.list dw.moP mo *
        (dw.ohP ↦ a0) * (dw.ohP + 1 ↦ a1) * (dw.o2P ↦ b0) * (dw.o2P + 1 ↦ b1) *
        (dw.om2P ↦ c0) * (dw.om2P + 1 ↦ c1)) := by
  rw [dw.famAssn_eq, dw_block_eq_list dw.nodeOutP dw.M, dw_block_eq_list dw.vOutP dw.M,
    dw_block_eq_list dw.bdOutP dw.M, dw_block_eq_list dw.gBdOutP dw.M,
    dw_block_eq_list dw.tcP (2 * dw.M), dw_block_eq_list dw.moP dw.M,
    dw_block_two_eq dw.ohP, dw_block_two_eq dw.o2P, dw_block_two_eq dw.om2P]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  refine iSup_le fun c0 => iSup_le fun c1 => iSup_le fun b0 => iSup_le fun b1 =>
    iSup_le fun a0 => iSup_le fun a1 => iSup_le fun mo => iSup_le fun tc =>
    iSup_le fun gb => iSup_le fun bd => iSup_le fun vo => iSup_le fun no => ?_
  refine le_trans ?_ (Assn.le_iSup_of no (Assn.le_iSup_of vo (Assn.le_iSup_of bd
    (Assn.le_iSup_of gb (Assn.le_iSup_of tc (Assn.le_iSup_of mo (Assn.le_iSup_of a0
    (Assn.le_iSup_of a1 (Assn.le_iSup_of b0 (Assn.le_iSup_of b1 (Assn.le_iSup_of c0
    (Assn.le_iSup_of c1 le_rfl))))))))))))
  rw [dw_pure_mul_pair, dw_pure_mul_pair, dw_pure_mul_pair, dw_pure_mul_pair, dw_pure_mul_pair,
    and_assoc, and_assoc, and_assoc, and_assoc]
  exact le_of_eq (by ac_rfl)

private lemma dw_fam_post_pack {w : ℕ} {x : DwSplitNodeIn} {xs : DwSplitIn} {D : List (List ℕ)}
    {r : ℕ}
    (_hG : xs.G = x.G) (hL : xs.L = x.L) (_hS : xs.S = x.S) (hy : xs.y = x.y)
    (hD : D.flatten.length = (x.S.childArena x.y).length)
    (hM : (x.S.childArena x.y).length ≤ x.dw.M) (hDk : D.length ≤ (x.S.childArena x.y).length)
    (hVO : xs.vOut.length = x.dw.M) (hBO : xs.bdOut.length = x.dw.M)
    (hGB : xs.gBdOut.length = x.dw.M) (hTC : xs.touched.length = 2 * x.dw.M)
    (hMO : xs.mapOut.length = x.dw.M) (hNO : xs.nodeOut.length = x.dw.M) :
    let n := (x.S.childArena x.y).length
    (sbdSplitFamilySpec w).post (dwFam xs D)
        [x.L.descP, x.y, x.dw.outP, x.dw.aP, D.length, x.dw.nodeOutP, x.dw.vOutP, x.dw.bdOutP,
          x.dw.gBdOutP, x.dw.tcP, x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] r *
      (Assn.block (x.dw.aP + n) (x.dw.M - n) *
        Assn.block (x.dw.outP + 1 + D.length) (n - D.length) *
        Assn.block (x.dw.outP + 1 + n) (x.dw.M - n) * x.dw.pwAssn) ≤
    ⨆ (S' : SBDState) (nodeOut' : List ℕ),
      ⌜SplitFamilyPost (dwFam xs D) S' nodeOut' ∧ x.L.AddrsOk S' w⌝ *
      sbdAssn x.L S' * x.dw.c3Assn := by
  intro n
  dsimp only [sbdSplitFamilySpec]
  simp only [Assn.iSup_mul]
  refine iSup_le fun offP => iSup_le fun edgesP => iSup_le fun nodeOutP => iSup_le fun vOutP =>
    iSup_le fun bdOutP => iSup_le fun gBdOutP => iSup_le fun tcP => iSup_le fun moP =>
    iSup_le fun ohP => iSup_le fun o2P => iSup_le fun om2P => iSup_le fun S' =>
    iSup_le fun nodeOut' => iSup_le fun vOut' => iSup_le fun bdOut' => iSup_le fun gBdOut' =>
    iSup_le fun touched' => iSup_le fun mapOut' => iSup_le fun a0' => iSup_le fun a1' =>
    iSup_le fun b0' => iSup_le fun b1' => iSup_le fun c0' => iSup_le fun c1' => ?_
  rw [mul_assoc, mul_assoc]
  intro h₀ c₀ hm
  obtain ⟨⟨hargs, -, hsfp, hvO', hbdO', hgbdO', htc', hmo', hAd'⟩, hrest⟩ :=
    Assn.pure_mul_apply.mp hm
  have heq : offP = x.dw.outP ∧ edgesP = x.dw.aP ∧ nodeOutP = x.dw.nodeOutP ∧
      vOutP = x.dw.vOutP ∧ bdOutP = x.dw.bdOutP ∧ gBdOutP = x.dw.gBdOutP ∧
      tcP = x.dw.tcP ∧ moP = x.dw.moP ∧ ohP = x.dw.ohP ∧ o2P = x.dw.o2P ∧ om2P = x.dw.om2P := by
    simp only [dwFam, hL, hy, List.cons.injEq, and_true] at hargs
    rcases hargs with ⟨-, -, h1, h2, -, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm,
      h10.symm, h11.symm⟩
  rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hno' : nodeOut'.length = x.dw.M := by
    have := hsfp.nodeOut_len; dsimp only [dwFam] at this; omega
  have hbuf_le :
      sbdSplitFamBufAssn (dwFam xs D) x.dw.outP x.dw.aP x.dw.nodeOutP x.dw.vOutP x.dw.bdOutP
        x.dw.gBdOutP x.dw.tcP x.dw.moP x.dw.ohP x.dw.o2P x.dw.om2P
        nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1' ≤
      Assn.list x.dw.outP (0 :: pwEnds 0 D) * Assn.list x.dw.aP D.flatten * x.dw.famAssn := by
    dsimp only [sbdSplitFamBufAssn, dwFam]
    have hre :
        Assn.list x.dw.outP (0 :: pwEnds 0 D) * Assn.list x.dw.aP D.flatten *
          Assn.list x.dw.nodeOutP nodeOut' * Assn.list x.dw.vOutP vOut' *
          Assn.list x.dw.bdOutP bdOut' * Assn.list x.dw.gBdOutP gBdOut' *
          Assn.list x.dw.tcP touched' * Assn.list x.dw.moP mapOut' *
          (x.dw.ohP ↦ a0') * (x.dw.ohP + 1 ↦ a1') * (x.dw.o2P ↦ b0') * (x.dw.o2P + 1 ↦ b1') *
          (x.dw.om2P ↦ c0') * (x.dw.om2P + 1 ↦ c1') =
        (Assn.list x.dw.outP (0 :: pwEnds 0 D) * Assn.list x.dw.aP D.flatten) *
          (Assn.list x.dw.nodeOutP nodeOut' * Assn.list x.dw.vOutP vOut' *
            Assn.list x.dw.bdOutP bdOut' * Assn.list x.dw.gBdOutP gBdOut' *
            Assn.list x.dw.tcP touched' * Assn.list x.dw.moP mapOut' *
            (x.dw.ohP ↦ a0') * (x.dw.ohP + 1 ↦ a1') * (x.dw.o2P ↦ b0') * (x.dw.o2P + 1 ↦ b1') *
            (x.dw.om2P ↦ c0') * (x.dw.om2P + 1 ↦ c1')) := by ac_rfl
    rw [hre]
    exact Assn.mul_le_mul_of_le le_rfl (x.dw.famAssn_pack hno' (hvO'.trans hVO) (hbdO'.trans hBO)
      (hgbdO'.trans hGB) (htc'.trans hTC) (hmo'.trans hMO) a0' a1' b0' b1' c0' c1')
  have hcomb_le :
      (Assn.list x.dw.outP (0 :: pwEnds 0 D) * Assn.list x.dw.aP D.flatten * x.dw.famAssn) *
        (Assn.block (x.dw.aP + n) (x.dw.M - n) *
          Assn.block (x.dw.outP + 1 + D.length) (n - D.length) *
          Assn.block (x.dw.outP + 1 + n) (x.dw.M - n) * x.dw.pwAssn) ≤ x.dw.c3Assn := by
    have hre :
        (Assn.list x.dw.outP (0 :: pwEnds 0 D) * Assn.list x.dw.aP D.flatten * x.dw.famAssn) *
          (Assn.block (x.dw.aP + n) (x.dw.M - n) *
            Assn.block (x.dw.outP + 1 + D.length) (n - D.length) *
            Assn.block (x.dw.outP + 1 + n) (x.dw.M - n) * x.dw.pwAssn) =
        Assn.list x.dw.outP (0 :: pwEnds 0 D) * Assn.list x.dw.aP D.flatten *
          Assn.block (x.dw.aP + n) (x.dw.M - n) *
          Assn.block (x.dw.outP + 1 + D.length) (n - D.length) *
          Assn.block (x.dw.outP + 1 + n) (x.dw.M - n) *
          x.dw.pwAssn * x.dw.famAssn := by ac_rfl
    rw [hre]
    exact dw_pack_c3_of_fam_parts x.dw hM hDk hD (length_pwEnds 0 D)
  have hAd'' : x.L.AddrsOk S' w := by simpa only [dwFam, hL] using hAd'
  have hstep :
      sbdAssn (dwFam xs D).L S' *
        (sbdSplitFamBufAssn (dwFam xs D) x.dw.outP x.dw.aP x.dw.nodeOutP x.dw.vOutP x.dw.bdOutP
          x.dw.gBdOutP x.dw.tcP x.dw.moP x.dw.ohP x.dw.o2P x.dw.om2P
          nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1' *
        (Assn.block (x.dw.aP + n) (x.dw.M - n) *
          Assn.block (x.dw.outP + 1 + D.length) (n - D.length) *
          Assn.block (x.dw.outP + 1 + n) (x.dw.M - n) * x.dw.pwAssn)) ≤
      ⨆ (S' : SBDState) (nodeOut' : List ℕ),
        ⌜SplitFamilyPost (dwFam xs D) S' nodeOut' ∧ x.L.AddrsOk S' w⌝ *
        sbdAssn x.L S' * x.dw.c3Assn := by
    refine le_trans ?_ (Assn.le_iSup_of S' (Assn.le_iSup_of nodeOut' le_rfl))
    have hL' : (dwFam xs D).L = x.L := hL
    rw [hL']
    have hle : _ ≤ sbdAssn x.L S' * x.dw.c3Assn :=
      Assn.mul_le_mul_of_le le_rfl ((Assn.mul_le_mul_of_le hbuf_le le_rfl).trans hcomb_le)
    rw [mul_assoc (⌜SplitFamilyPost (dwFam xs D) S' nodeOut' ∧ x.L.AddrsOk S' w⌝)]
    exact fun h c hx => Assn.pure_mul_apply.mpr ⟨⟨hsfp, hAd''⟩, hle h c hx⟩
  exact hstep h₀ c₀ hrest

private lemma dw_fam_pre_le {w : ℕ} {x : DwSplitNodeIn} {D : List (List ℕ)}
    {nodeOut vOut bdOut gBdOut tc mo : List ℕ} {a0 a1 b0 b1 c0 c1 : ℕ}
    {n sumE : ℕ}
    (hVA : ValidAdh x.G x.S) (hyc : x.y < x.S.capN) (hya : x.S.nActive.getD x.y 0 = 1)
    (hyl : x.S.nIsLeaf.getD x.y 0 = 0)
    (hCSR : ValidCSROff (0 :: pwEnds 0 D) D.flatten D.length)
    (hEnd : D.flatten.Nodup) (hEsub : ∀ e ∈ D.flatten, e ∈ x.S.torsoEdgeSet x.y)
    (hdeg3 : 3 + (csrSumLenGe2 (0 :: pwEnds 0 D) D.flatten D.length -
      csrCntGe2 (0 :: pwEnds 0 D) D.flatten D.length) ≤ x.S.nDeg.getD x.y 0)
    (hFam : DwFamCtx w x.S x.y n sumE) (hAd : x.L.AddrsOk x.S w) (hdwOk : DwScr.Ok w x.dw)
    (hDle : D.length ≤ n) (hDflat : D.flatten.length = n)
    (hsumE : (D.flatten.map fun e => (x.S.hg.toHGraph.inc e).card).sum = sumE)
    (hnM : n ≤ x.dw.M) (hsumM : sumE ≤ x.dw.M)
    (hNO : nodeOut.length = x.dw.M) (hVO : vOut.length = x.dw.M) (hBO : bdOut.length = x.dw.M)
    (hGB : gBdOut.length = x.dw.M) (hTC : tc.length = 2 * x.dw.M) (hMO : mo.length = x.dw.M) :
    let xs : DwSplitIn := ⟨x.G, x.L, x.S, x.y, x.kk, x.NB, [], [], [], [], [],
      nodeOut, vOut, bdOut, gBdOut, tc, mo⟩
    sbdAssn x.L x.S *
      sbdSplitFamBufAssn (dwFam xs D) x.dw.outP x.dw.aP x.dw.nodeOutP x.dw.vOutP
        x.dw.bdOutP x.dw.gBdOutP x.dw.tcP x.dw.moP x.dw.ohP x.dw.o2P x.dw.om2P
        nodeOut vOut bdOut gBdOut tc mo a0 a1 b0 b1 c0 c1 ≤
    (sbdSplitFamilySpec w).pre (dwFam xs D)
      [x.L.descP, x.y, x.dw.outP, x.dw.aP, D.length, x.dw.nodeOutP, x.dw.vOutP, x.dw.bdOutP,
        x.dw.gBdOutP, x.dw.tcP, x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] := by
  intro xs
  refine le_trans ?_ (le_iSup _ x.dw.outP)
  refine le_trans ?_ (le_iSup _ x.dw.aP)
  refine le_trans ?_ (le_iSup _ x.dw.nodeOutP)
  refine le_trans ?_ (le_iSup _ x.dw.vOutP)
  refine le_trans ?_ (le_iSup _ x.dw.bdOutP)
  refine le_trans ?_ (le_iSup _ x.dw.gBdOutP)
  refine le_trans ?_ (le_iSup _ x.dw.tcP)
  refine le_trans ?_ (le_iSup _ x.dw.moP)
  refine le_trans ?_ (le_iSup _ x.dw.ohP)
  refine le_trans ?_ (le_iSup _ x.dw.o2P)
  refine le_trans ?_ (le_iSup _ x.dw.om2P)
  refine le_trans ?_ (le_iSup _ a0)
  refine le_trans ?_ (le_iSup _ a1)
  refine le_trans ?_ (le_iSup _ b0)
  refine le_trans ?_ (le_iSup _ b1)
  refine le_trans ?_ (le_iSup _ c0)
  refine le_trans ?_ (le_iSup _ c1)
  intro h₀ c₀ hx
  dsimp only [sbdSplitFamilySpec, dwFam, xs]
  rw [mul_assoc]
  refine Assn.pure_mul_apply.mpr ⟨?_, hx⟩
  obtain ⟨-, haP_ok, -, -, -, houtP_ok, -, hnoP_ok, hvOP_ok, hbdOP_ok, hgbdOP_ok, htcP_ok,
    hmoP_ok, hohP_ok, ho2P_ok, hom2P_ok⟩ := hdwOk
  have hF1 := hFam.nCap; have hF2 := hFam.teCap; have hF3 := hFam.aCap
  have hF4 := hFam.vCap; have hF5 := hFam.eCap; have hF6 := hFam.iCap
  have hF7 := hFam.npW; have hF8 := hFam.nW; have hF9 := hFam.teW; have hF10 := hFam.aW
  have hF11 := hFam.vW; have hF12 := hFam.sW; have hF13 := hFam.numW; have hF14 := hFam.totW
  have hF15 : ∀ lv < x.S.hg.capV,
      x.S.hg.vDeg.getD lv 0 + D.flatten.length + 2 * D.length + 3 < 2 ^ w := fun lv hlv => by
    have := hFam.degW lv hlv; omega
  have hF16 := hFam.szW; have hF17 := hFam.cW
  have hoff : x.dw.outP + (0 :: pwEnds 0 D).length < 2 ^ w := by
    simp only [List.length_cons, length_pwEnds]; omega
  rw [hsumE]
  refine ⟨rfl, hVA, hyc, hya, hyl, hCSR, hEnd, hEsub, hdeg3,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, hF15, by omega, by omega, hAd,
    hoff, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    hohP_ok, ho2P_ok, hom2P_ok⟩

/-- Unified verification of the shared tail
`if 1 < h { mem[outP] := 0; z := famP(...); } else {} return h`
for both `dwSplitNode` (Lemma 9.9) and `scSplitNode` (Lemma 9.2). -/
theorem se_dwSplitNode_tail {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {famP rH rZ : ℕ}
    {Extra : ℕ → Prop} {PostOk : DwSplitIn → List (List ℕ) → SBDState → List ℕ → Prop}
    {x : DwSplitNodeIn} {sI sQ blkP : ℕ} {D : List (List ℕ)} {o : List ℕ}
    (hfam : Meets w p famP ((sbdSplitFamilySpec w).withCost fun I _ =>
      1700 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 60))
    (hVA : x.S.ValidAdh x.G) (hyc : x.y < x.S.capN)
    (hya : x.S.nActive.getD x.y 0 = 1) (hyl : x.S.nIsLeaf.getD x.y 0 = 0)
    (hFam : DwFamCtx w x.S x.y (x.S.childArena x.y).length
      (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)))
    (hAd : x.L.AddrsOk x.S w) (hw2 : 23 < 2 ^ w) (hdwOk : x.dw.Ok w)
    (hnM : (x.S.childArena x.y).length ≤ x.dw.M)
    (hsumM : lsSumInc x.S.hg.toHGraph (x.S.childArena x.y) ≤ x.dw.M)
    (hnd : (x.S.childArena x.y).Nodup)
    (hsubT : ∀ e ∈ x.S.childArena x.y, e ∈ x.S.torsoEdgeSet x.y)
    (hlen' : (x.S.childArena x.y).length + 1 = (x.S.nodeHalfEdges x.y).length)
    (hPerm : D.flatten.Perm (x.S.childArena x.y)) (hDne : ∀ C ∈ D, C ≠ [])
    (hoLen : o.length = (x.S.childArena x.y).length) (hoTake : o.take D.length = pwEnds 0 D)
    (hPost : ∀ (xs : DwSplitIn) (S' : SBDState) (nodeOut' : List ℕ),
      xs.G = x.G → xs.L = x.L → xs.S = x.S → xs.y = x.y → xs.kk = x.kk →
      ((D.length ≤ 1 ∧ S' = x.S) ∨ (2 ≤ D.length ∧ SplitFamilyPost (dwFam xs D) S' nodeOut')) →
      x.L.AddrsOk S' w → PostOk xs D S' nodeOut')
    (hreg0 : l.getD 0 0 = x.L.descP) (hreg1 : l.getD 1 0 = x.y)
    (hreg3 : l.getD 3 0 = x.dw.aP) (hreg7 : l.getD 7 0 = x.dw.outP)
    (hreg12 : l.getD 12 0 = x.dw.nodeOutP) (hreg13 : l.getD 13 0 = x.dw.vOutP)
    (hreg14 : l.getD 14 0 = x.dw.bdOutP) (hreg15 : l.getD 15 0 = x.dw.gBdOutP)
    (hreg16 : l.getD 16 0 = x.dw.tcP) (hreg17 : l.getD 17 0 = x.dw.moP)
    (hreg18 : l.getD 18 0 = x.dw.ohP) (hreg19 : l.getD 19 0 = x.dw.o2P)
    (hreg20 : l.getD 20 0 = x.dw.om2P)
    (hregH : l.getD rH 0 = D.length) (hrZ : rZ < l.length) (hHneZ : rH ≠ rZ)
    (hHs : Hs.prod ≤ sbdAssn x.L x.S * Assn.list x.dw.aP D.flatten *
      Assn.block (x.dw.aP + (x.S.childArena x.y).length) (x.dw.M - (x.S.childArena x.y).length) *
      Assn.block x.dw.outP 1 * Assn.list (x.dw.outP + 1) o *
      Assn.block (x.dw.outP + 1 + (x.S.childArena x.y).length)
        (x.dw.M - (x.S.childArena x.y).length) *
      x.dw.pwAssn * x.dw.famAssn)
    (hCred : (1700 * (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y) +
        (x.S.childArena x.y).length + 1) + 4000 * (x.S.childArena x.y).length + 100 : ℤ) ≤ c) :
    SE w p names l c Hs
      (.seq (.cond (.bin .lt (.const 1) (.reg rH))
          (.seq (.store (.reg 7) (.const 0))
            (.call rZ famP [.reg 0, .reg 1, .reg 7, .reg 3, .reg rH, .reg 12, .reg 13, .reg 14,
              .reg 15, .reg 16, .reg 17, .reg 18, .reg 19, .reg 20]))
          .nop)
        (.ret (.reg rH)))
      (fun o' _ => (dwSplitNodeSpecGen w Extra PostOk).post x
        [x.L.descP, x.y, x.kk, x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP, sI, sQ,
          blkP, x.dw.nodeOutP, x.dw.vOutP, x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP, x.dw.moP,
          x.dw.ohP, x.dw.o2P, x.dw.om2P] o'.value) := by
  let Ar := x.S.childArena x.y
  let n := Ar.length
  let sumE := lsSumInc x.S.hg.toHGraph Ar
  have hw1 : 1 < 2 ^ w := Nat.lt_trans (by decide : 1 < 23) hw2
  have hDle : D.length ≤ n := by
    have h1 := dw_length_le_flatten hDne
    have h2 : D.flatten.length = n := hPerm.length_eq
    omega
  have hDflat : D.flatten.length = n := hPerm.length_eq
  refine SE.cond_seq (v := if 1 < D.length then 1 else 0) (n := 4) (c' := c - 4)
    (EvalsTo.lt (EvalsTo.const hw1) ((EvalsTo.reg rH).congr_val hregH) hw1)
    rfl rfl (fun hlt_ne => ?_) (fun hlt_eq => ?_)
  · -- Branch 1: `2 ≤ D.length`, write `mem[outP] := 0` and call `famP`.
    have hD2 : 2 ≤ D.length := by
      split_ifs at hlt_ne with h
      · exact h
      · exact absurd rfl hlt_ne
    refine SE.seq_assoc (c' := c - 4 - 1) rfl ?_
    -- Split `o` into `pwEnds 0 D` + tail block, unpack `outP ↦ o0` and `dw.famAssn`.
    have hsumE : (D.flatten.map fun e => (x.S.hg.toHGraph.inc e).card).sum = sumE :=
      (hPerm.map _).sum_eq
    have hwork : edgeSetWork x.S.hg.toHGraph D.flatten = sumE + n + 1 := by
      have h1 : lsSumInc x.S.hg.toHGraph D.flatten = sumE := hsumE
      rw [dw_edgeSetWork_eq, hDflat, h1]
    have hCSR := validCSROff_pwEnds D
    have hEnd : D.flatten.Nodup := hPerm.nodup_iff.mpr hnd
    have hEsub : ∀ e ∈ D.flatten, e ∈ x.S.torsoEdgeSet x.y := fun e he => hsubT e (hPerm.subset he)
    have hnDeg : x.S.nDeg.getD x.y 0 = D.flatten.length + 1 := by
      rw [← (hVA.1.node_dll x.y hyc hya).2.1, ← hlen', hDflat]
    have hdeg3 := pw_split_deg D hDne hD2 hnDeg
    have hsplit_o : Assn.list (x.dw.outP + 1) o ≤
        Assn.list (x.dw.outP + 1) (pwEnds 0 D) * Assn.block (x.dw.outP + 1 + D.length) (n - D.length) := by
      rw [list_split (x.dw.outP + 1) (xs := o) (h := D.length) (by rw [hoLen]; exact hDle), hoTake]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hoLen]; rfl))
    -- Unpack `outP ↦ o0` and `dw.famAssn` using `Tri.mono_pre` + `Tri.exists_pre`!
    refine Tri.mono_pre (P := fun ρ => ⨆ (o0 : ℕ) (nodeOut : List ℕ) (vOut : List ℕ) (bdOut : List ℕ)
        (gBdOut : List ℕ) (tc : List ℕ) (mo : List ℕ) (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ)
        (c0 : ℕ) (c1 : ℕ),
        ⌜nodeOut.length = x.dw.M ∧ vOut.length = x.dw.M ∧ bdOut.length = x.dw.M ∧
          gBdOut.length = x.dw.M ∧ tc.length = 2 * x.dw.M ∧ mo.length = x.dw.M⌝ *
        (⌜ρ = argRegs l⌝ * $ (c - 4 - 1) *
          ([x.dw.outP ↦ o0, sbdAssn x.L x.S, Assn.list x.dw.aP D.flatten,
            Assn.list (x.dw.outP + 1) (pwEnds 0 D),
            Assn.list x.dw.nodeOutP nodeOut * Assn.list x.dw.vOutP vOut *
              Assn.list x.dw.bdOutP bdOut * Assn.list x.dw.gBdOutP gBdOut *
              Assn.list x.dw.tcP tc * Assn.list x.dw.moP mo *
              (x.dw.ohP ↦ a0) * (x.dw.ohP + 1 ↦ a1) * (x.dw.o2P ↦ b0) * (x.dw.o2P + 1 ↦ b1) *
              (x.dw.om2P ↦ c0) * (x.dw.om2P + 1 ↦ c1),
            Assn.block (x.dw.aP + n) (x.dw.M - n) *
              Assn.block (x.dw.outP + 1 + D.length) (n - D.length) *
              Assn.block (x.dw.outP + 1 + n) (x.dw.M - n) * x.dw.pwAssn]).prod)) ?_ ?_
    · refine Tri.exists_pre fun o0 => Tri.exists_pre fun nodeOut => Tri.exists_pre fun vOut =>
        Tri.exists_pre fun bdOut => Tri.exists_pre fun gBdOut => Tri.exists_pre fun tc =>
        Tri.exists_pre fun mo => Tri.exists_pre fun a0 => Tri.exists_pre fun a1 =>
        Tri.exists_pre fun b0 => Tri.exists_pre fun b1 => Tri.exists_pre fun c0 =>
        Tri.exists_pre fun c1 => Tri.pure_pre fun ⟨hNO, hVO, hBO, hGB, hTC, hMO⟩ => ?_
      -- Step 1: `mem[outP] := 0`.
      refine SE.store_seq (names := names) (pre := []) (A := x.dw.outP ↦ o0) (x := x.dw.outP)
        (v₀ := o0) (v := 0) (upd := fun u => x.dw.outP ↦ u) (n := 4) (c' := c - 4 - 1 - 4)
        ⟨1, (mul_one _).symm, fun _ => (mul_one _).symm⟩
        ((EvalsTo.reg 7).congr_val hreg7) (EvalsTo.const (Nat.lt_trans Nat.zero_lt_one hw1))
        rfl rfl ?_
      -- Step 2: `z := famP(...)`.
      let xs : DwSplitIn := ⟨x.G, x.L, x.S, x.y, x.kk, x.NB, [], [], [], [], [],
        nodeOut, vOut, bdOut, gBdOut, tc, mo⟩
      let costF : ℤ := (1700 * edgeSetWork x.S.hg.toHGraph D.flatten + 4000 * D.length + 60 : ℕ)
      let famArgs : List ℕ :=
        [x.L.descP, x.y, x.dw.outP, x.dw.aP, D.length, x.dw.nodeOutP, x.dw.vOutP, x.dw.bdOutP,
          x.dw.gBdOutP, x.dw.tcP, x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P]
      let remBlk : Assn :=
        Assn.block (x.dw.aP + n) (x.dw.M - n) *
        Assn.block (x.dw.outP + 1 + D.length) (n - D.length) *
        Assn.block (x.dw.outP + 1 + n) (x.dw.M - n) * x.dw.pwAssn
      refine SE.call_seq hfam (dwFam xs D) (vs := famArgs)
        (c₁ := c - 4 - 1 - 4 - costF) (Hs₁ := [remBlk]) (n := 16)
        (EvalsArgs.cons ((EvalsTo.reg 0).congr_val hreg0)
        (EvalsArgs.cons ((EvalsTo.reg 1).congr_val hreg1)
        (EvalsArgs.cons ((EvalsTo.reg 7).congr_val hreg7)
        (EvalsArgs.cons ((EvalsTo.reg 3).congr_val hreg3)
        (EvalsArgs.cons ((EvalsTo.reg rH).congr_val hregH)
        (EvalsArgs.cons ((EvalsTo.reg 12).congr_val hreg12)
        (EvalsArgs.cons ((EvalsTo.reg 13).congr_val hreg13)
        (EvalsArgs.cons ((EvalsTo.reg 14).congr_val hreg14)
        (EvalsArgs.cons ((EvalsTo.reg 15).congr_val hreg15)
        (EvalsArgs.cons ((EvalsTo.reg 16).congr_val hreg16)
        (EvalsArgs.cons ((EvalsTo.reg 17).congr_val hreg17)
        (EvalsArgs.cons ((EvalsTo.reg 18).congr_val hreg18)
        (EvalsArgs.cons ((EvalsTo.reg 19).congr_val hreg19)
        (EvalsArgs.cons ((EvalsTo.reg 20).congr_val hreg20) EvalsArgs.nil))))))))))))))
        ?_ hrZ rfl fun zVal => ?_
      · -- Precondition of `sbdSplitFamilySpec`.
        have hcs : $ (c - 4 - 1 - 4) = $ costF * $ (c - 4 - 1 - 4 - costF) := by
          rw [← Assn.credits_add]; congr 1; ring
        have hpre_fam := dw_fam_pre_le (x := x) (D := D) (a0 := a0) (a1 := a1)
          (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1)
          hVA hyc hya hyl hCSR hEnd hEsub hdeg3 hFam hAd hdwOk hDle hDflat hsumE hnM hsumM
          hNO hVO hBO hGB hTC hMO
        have hre_pre :
            ([] ++ (x.dw.outP ↦ 0) :: [sbdAssn x.L x.S, Assn.list x.dw.aP D.flatten,
              Assn.list (x.dw.outP + 1) (pwEnds 0 D),
              Assn.list x.dw.nodeOutP nodeOut * Assn.list x.dw.vOutP vOut *
                Assn.list x.dw.bdOutP bdOut * Assn.list x.dw.gBdOutP gBdOut *
                Assn.list x.dw.tcP tc * Assn.list x.dw.moP mo *
                (x.dw.ohP ↦ a0) * (x.dw.ohP + 1 ↦ a1) * (x.dw.o2P ↦ b0) * (x.dw.o2P + 1 ↦ b1) *
                (x.dw.om2P ↦ c0) * (x.dw.om2P + 1 ↦ c1),
              Assn.block (x.dw.aP + n) (x.dw.M - n) *
                Assn.block (x.dw.outP + 1 + D.length) (n - D.length) *
                Assn.block (x.dw.outP + 1 + n) (x.dw.M - n) * x.dw.pwAssn]).prod =
            (sbdAssn x.L x.S *
              sbdSplitFamBufAssn (dwFam xs D) x.dw.outP x.dw.aP x.dw.nodeOutP x.dw.vOutP
                x.dw.bdOutP x.dw.gBdOutP x.dw.tcP x.dw.moP x.dw.ohP x.dw.o2P x.dw.om2P
                nodeOut vOut bdOut gBdOut tc mo a0 a1 b0 b1 c0 c1) * [remBlk].prod := by
          simp only [List.nil_append, List.prod_cons, List.prod_nil, mul_one,
            sbdSplitFamBufAssn, dwFam, Assn.list_cons, remBlk]
          ac_rfl
        rw [hcs, hre_pre]
        calc ($ costF * $ (c - 4 - 1 - 4 - costF)) *
              (sbdAssn x.L x.S * sbdSplitFamBufAssn (dwFam xs D) x.dw.outP x.dw.aP x.dw.nodeOutP
                x.dw.vOutP x.dw.bdOutP x.dw.gBdOutP x.dw.tcP x.dw.moP x.dw.ohP x.dw.o2P x.dw.om2P
                nodeOut vOut bdOut gBdOut tc mo a0 a1 b0 b1 c0 c1 * [remBlk].prod)
            = (sbdAssn x.L x.S * sbdSplitFamBufAssn (dwFam xs D) x.dw.outP x.dw.aP x.dw.nodeOutP
                x.dw.vOutP x.dw.bdOutP x.dw.gBdOutP x.dw.tcP x.dw.moP x.dw.ohP x.dw.o2P x.dw.om2P
                nodeOut vOut bdOut gBdOut tc mo a0 a1 b0 b1 c0 c1 * $ costF) *
              ($ (c - 4 - 1 - 4 - costF) * [remBlk].prod) := by ac_rfl
          _ ≤ ((sbdSplitFamilySpec w).withCost fun I _ =>
                1700 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 60).pre
                (dwFam xs D) famArgs * ($ (c - 4 - 1 - 4 - costF) * [remBlk].prod) := by
              refine Assn.mul_le_mul_of_le ?_ le_rfl
              dsimp only [Spec.withCost, costF, dwFam]
              exact Assn.mul_le_mul_of_le hpre_fam le_rfl
      · -- Step 3: `return h`.
        have hregH' : argRegs (l.set rZ zVal) rH = D.length := by
          rw [argRegs_apply, List.getD_eq_getElem?_getD, List.getElem?_set_ne hHneZ.symm,
            ← List.getD_eq_getElem?_getD, hregH]
        refine SE.ret ((EvalsTo.reg rH).congr_val hregH') rfl rfl ?_
        have hcred' : (0 : ℤ) ≤ c - 4 - 1 - 4 - costF - 16 - 2 := by
          dsimp only [costF]; rw [hwork]
          clear * - hDle hCred
          dsimp only [Ar, n, sumE] at hDle hCred ⊢; omega
        have hpack := dw_fam_post_pack (w := w) (x := x) (xs := xs) (D := D) (r := zVal)
          rfl rfl rfl rfl hDflat hnM hDle hVO hBO hGB hTC hMO hNO
        have hprod : ([remBlk] ++ [((sbdSplitFamilySpec w).withCost fun I _ =>
              1700 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 60).post
              (dwFam xs D) famArgs zVal]).prod =
            (sbdSplitFamilySpec w).post (dwFam xs D) famArgs zVal * remBlk := by
          simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, Spec.withCost]
          exact mul_comm _ _
        rw [hprod]
        calc $ (c - 4 - 1 - 4 - costF - 16 - 2) *
              ((sbdSplitFamilySpec w).post (dwFam xs D) famArgs zVal * remBlk)
            ≤ Assn.gc * (⨆ (S' : SBDState) (nodeOut' : List ℕ),
                ⌜SplitFamilyPost (dwFam xs D) S' nodeOut' ∧ x.L.AddrsOk S' w⌝ *
                sbdAssn x.L S' * x.dw.c3Assn) :=
              Assn.mul_le_mul_of_le (Assn.noDebt_credits hcred').le_gc hpack
          _ = (⨆ (S' : SBDState) (nodeOut' : List ℕ),
                ⌜SplitFamilyPost (dwFam xs D) S' nodeOut' ∧ x.L.AddrsOk S' w⌝ *
                sbdAssn x.L S' * x.dw.c3Assn) * Assn.gc := mul_comm _ _
          _ ≤ (dwSplitNodeSpecGen w Extra PostOk).post x
                [x.L.descP, x.y, x.kk, x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP,
                  sI, sQ, blkP, x.dw.nodeOutP, x.dw.vOutP, x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP,
                  x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] D.length * Assn.gc := by
              refine Assn.mul_le_mul_of_le ?_ le_rfl
              refine iSup_le fun S' => iSup_le fun nodeOut' => ?_
              refine le_trans ?_ (le_iSup _ sI)
              refine le_trans ?_ (le_iSup _ sQ)
              refine le_trans ?_ (le_iSup _ blkP)
              refine le_trans ?_ (le_iSup _ D)
              refine le_trans ?_ (le_iSup _ S')
              intro h₀ c₀ hm
              obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1, hc3⟩ := hm
              obtain ⟨⟨hsfp, hAd'⟩, hsbd⟩ := Assn.pure_mul_apply.mp hp1
              exact ⟨h1, h2, c1, c2, hd, rfl, rfl,
                Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl, ⟨xs, nodeOut', rfl, rfl, rfl, rfl, rfl,
                  hPost xs S' nodeOut' rfl rfl rfl rfl rfl (Or.inr ⟨hD2, hsfp⟩) hAd'⟩⟩, hsbd⟩, hc3⟩
    · -- Precondition entailment unpacking `outP ↦ o0` and `dw.famAssn`.
      intro ρ
      have hstep : Hs.prod ≤
          (sbdAssn x.L x.S * Assn.list x.dw.aP D.flatten *
            Assn.list (x.dw.outP + 1) (pwEnds 0 D) *
            (Assn.block (x.dw.aP + n) (x.dw.M - n) *
              Assn.block (x.dw.outP + 1 + D.length) (n - D.length) *
              Assn.block (x.dw.outP + 1 + n) (x.dw.M - n) * x.dw.pwAssn)) *
          Assn.block x.dw.outP 1 * x.dw.famAssn :=
        hHs.trans (le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hsplit_o) le_rfl) le_rfl) le_rfl)
          (le_of_eq (by dsimp only [Ar, n]; ac_rfl)))
      refine (Assn.mul_le_mul_of_le le_rfl hstep).trans ?_
      rw [dw_block_one_eq]
      refine (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
        (dw_famAssn_unpack_le x.dw))).trans ?_
      simp only [Assn.iSup_mul, Assn.mul_iSup]
      refine iSup_le fun no => iSup_le fun vo => iSup_le fun bd => iSup_le fun gb =>
        iSup_le fun tc => iSup_le fun mo => iSup_le fun a0 => iSup_le fun a1 =>
        iSup_le fun b0 => iSup_le fun b1 => iSup_le fun c0 => iSup_le fun c1 =>
        iSup_le fun o0 => ?_
      refine le_trans ?_ (Assn.le_iSup_of o0 (Assn.le_iSup_of no (Assn.le_iSup_of vo
        (Assn.le_iSup_of bd (Assn.le_iSup_of gb (Assn.le_iSup_of tc (Assn.le_iSup_of mo
        (Assn.le_iSup_of a0 (Assn.le_iSup_of a1 (Assn.le_iSup_of b0 (Assn.le_iSup_of b1
        (Assn.le_iSup_of c0 (Assn.le_iSup_of c1 le_rfl)))))))))))))
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact le_of_eq (by ac_rfl)
  · -- Branch 2: `D.length ≤ 1`, do nothing (`nop`) and `return h`.
    have hD1 : D.length ≤ 1 := by
      by_contra h
      rw [ite_eq_left_iff.mpr fun h' => absurd (by omega) h'] at hlt_eq
      exact one_ne_zero hlt_eq
    refine SE.nop_seq (n := 2) (c' := c - 4 - 2) rfl rfl ?_
    refine SE.ret ((EvalsTo.reg rH).congr_val hregH) rfl rfl ?_
    have hcred' : (0 : ℤ) ≤ c - 4 - 2 - 2 := by clear * - hCred; omega
    have hpack : Hs.prod ≤ sbdAssn x.L x.S * x.dw.c3Assn := by
      refine hHs.trans (le_trans (le_of_eq (by ac_rfl))
        (Assn.mul_le_mul_of_le le_rfl (dw_pack_c3_of_parts x.dw hnM hDflat hoLen)))
    let xs : DwSplitIn := ⟨x.G, x.L, x.S, x.y, x.kk, x.NB, [], [], [], [], [], [], [], [], [], [], []⟩
    calc $ (c - 4 - 2 - 2) * Hs.prod
        ≤ Assn.gc * (sbdAssn x.L x.S * x.dw.c3Assn) :=
          Assn.mul_le_mul_of_le (Assn.noDebt_credits hcred').le_gc hpack
      _ = (sbdAssn x.L x.S * x.dw.c3Assn) * Assn.gc := mul_comm _ _
      _ ≤ (dwSplitNodeSpecGen w Extra PostOk).post x
            [x.L.descP, x.y, x.kk, x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP,
              sI, sQ, blkP, x.dw.nodeOutP, x.dw.vOutP, x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP,
              x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] D.length * Assn.gc := by
          refine Assn.mul_le_mul_of_le ?_ le_rfl
          refine le_trans ?_ (le_iSup _ sI)
          refine le_trans ?_ (le_iSup _ sQ)
          refine le_trans ?_ (le_iSup _ blkP)
          refine le_trans ?_ (le_iSup _ D)
          refine le_trans ?_ (le_iSup _ x.S)
          intro h₀ c₀ hm
          obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hsbd, hc3⟩ := hm
          exact ⟨h1, h2, c1, c2, hd, rfl, rfl,
            Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl, ⟨xs, [], rfl, rfl, rfl, rfl, rfl,
              hPost xs x.S [] rfl rfl rfl rfl rfl (Or.inl ⟨hD1, rfl⟩) hAd⟩⟩, hsbd⟩, hc3⟩

set_option maxHeartbeats 4000000 in
/-- **Korhonen, Lemma 9.9 (`lem:downwlalgfinallem`), Case 3**, the program. -/
theorem dwSplitNode_meets {w : ℕ} {p : Program} {f collectP partP famP : ℕ}
    (hp : p.procs[f]? = some (dwSplitNode collectP partP famP))
    (hcol : Meets w p collectP ((dwCollectSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.y).length + 30))
    (hpart : Meets w p partP ((pwPartSpec w).withCost fun x _ =>
      pwPartCost (x.S.toHGraph.lam x.A.toFinset) x.r x.A.length))
    (hfam : Meets w p famP ((sbdSplitFamilySpec w).withCost fun I _ =>
      1700 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 60)) :
    Meets w p f ((dwSplitNodeSpec w).withCost fun x _ =>
      dwSplitCost (x.S.hg.toHGraph.lam (x.S.childArena x.y).toFinset) x.kk
        (x.S.childArena x.y).length (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y))) := by
  sep_enter ⟨G, L, S, y, kk, NB, dw⟩ with hVA hyc hya hyl hyr hadh hTr hNB hsI hsQ hA0M hnM hsumM
    hFam hAd hw1 hw2 hblkP hdwOk
  have hV := hVA.1
  wr_set yN : S.ActiveNode := ⟨y, hyc, hya⟩
  have ht : 2 ≤ S.activeTree.degree yN := by
    by_contra hlt
    have h1 := (hV.leaf_flag yN).1.mpr (by wr_omega)
    change S.nIsLeaf.getD y 0 = 1 at h1
    wr_omega
  obtain ⟨hpv, hp_in, hp_edge, hnd, hset, hpmem, hpar, hlen⟩ := hV.childArena_facts yN hyr ht
  have hlen' : (S.childArena y).length + 1 = (S.nodeHalfEdges y).length := hlen
  have hset' : (S.childArena y).toFinset = S.torsoEdgeSet y \ {S.hTorsoE.getD hpv 0} := hset
  have hnd' : (S.childArena y).Nodup := hnd
  have hdegL : (S.nodeHalfEdges y).length = S.activeTree.degree yN := by
    rw [(hV.node_dll y hyc hya).2.1]; exact sbd_node_deg_eq hV yN
  wr_set Ar := S.childArena y with hAr
  have hAne : Ar ≠ [] := by
    intro h0
    have : Ar.length = 0 := by rw [h0]; rfl
    wr_omega
  have hsubT : ∀ e ∈ Ar, e ∈ S.torsoEdgeSet y := by
    intro e he
    have : e ∈ Ar.toFinset := List.mem_toFinset.mpr he
    rw [hset'] at this; exact (Finset.mem_sdiff.mp this).1
  have hsub : ∀ e ∈ Ar, e ∈ S.hg.toHGraph.edges := by
    intro e he
    have heT := hsubT e he
    simp only [torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
    obtain ⟨h, hh, rfl⟩ := heT
    exact (hV.arena_edge_of_half yN ht h hh).1
  have hrank : ∀ e ∈ Ar, (S.hg.toHGraph.inc e).card ≤ kk := fun e he =>
    (arena_card_inc_le hVA ht (hsubT e he)).trans (hadh hV)
  have hlamA : S.hg.toHGraph.lam Ar.toFinset ≤ kk := by
    rw [hset']; exact (arena_lam_sdiff_le hVA ht hpmem).trans (hadh hV)
  have hsumI := lsSumInc_le_mul S.hg.toHGraph hrank
  have hsumQ := lsSumSq_le_mul S.hg.toHGraph hrank
  have hctx : PwCtx w L.hgL S.hg Ar kk sI sQ :=
    ⟨hV.hg_valid, hnd', hsub, hrank, by wr_omega, by wr_omega, hw1, hw2, hAd.hgDescP,
      hAd.hgVDegP, hAd.hgVMarkP, hAd.hgEIncHeadP, hAd.hgIncVP, hAd.hgEiNextP⟩
  have hNB' : 2 * 2 ^ S.hg.toHGraph.lam Ar.toFinset ≤ NB :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hlamA)) hNB
  have hD := hAd.descP
  have hdl : L.descList.length = 23 := rfl
  have hdwOk' := hdwOk
  obtain ⟨-, haP_ok, hfP_ok, htP_ok, hstP_ok, houtP_ok, hhP_ok, -⟩ := hdwOk'
  -- Split `sbdAssn` (4 atoms!) and `dw.c3Assn` (5 atoms!).
  sep_apply (dwSbd_split L S)
  sep_apply (dw.c3Assn_split)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  change hgDescP = L.hgL.descP at hhgDescP
  change nParP = L.nParEdgeP at hnParP
  change nHeadP = L.nEdgeHeadP at hnHeadP
  change hEdgeP = L.hEdgeP at hhEdgeP
  change hNextP = L.hNextP at hhNextP
  change hTorsoEP = L.hTorsoEP at hhTorsoEP
  subst hhgDescP hnParP hnHeadP hhEdgeP hhNextP hhTorsoEP
  -- Unpack `aP` for `dwCollect`.
  sep_apply (dw_block_eq_list dw.aP dw.M)
  rename' l => A0
  sep_step from (⟨G, L, S, y, A0⟩ : DwCollectIn)
  have hAtake : A.take Ar.length = Ar := by rw [hAr]; assumption
  have hAlen : A.length = A0.length := by assumption
  rw [← hAr] at hn
  subst hn
  -- Split `A` into `Ar` + tail block, unpack `outP + 1` and `dw.pwAssn` for `pwPart`.
  sep_apply (list_split dw.aP (xs := A) (h := Ar.length) (by wr_omega))
  rw [hAtake]
  sep_apply Assn.list_le_block (a := dw.aP + Ar.length)
    (show (A.drop Ar.length).length = dw.M - Ar.length by simp; wr_omega)
  sep_apply (dw_block_split_le (dw.outP + 1) Ar.length dw.M hnM)
  sep_apply (dw_block_eq_list (dw.outP + 1) Ar.length)
  rename' l => o0L
  sep_apply (dw.pwAssn_unpack hnM)
  have haP' : dw.aP + Ar.length < 2 ^ w := by wr_omega
  have hfP' : dw.fP + Ar.length < 2 ^ w := by wr_omega
  have htP' : dw.tP + Ar.length < 2 ^ w := by wr_omega
  have hstP' : dw.stP + Ar.length < 2 ^ w := by wr_omega
  have houtP' : dw.outP + 1 + Ar.length < 2 ^ w := by wr_omega
  sep_step
  subst hout1
  sep_step from (⟨L.hgL, S.hg, Ar, kk, NB⟩ : PwPartIn)
  -- Immediately repack `dw.pwAssn` and `sbdAssn`!
  sep_apply (dw.pwAssn_pack hnM (by assumption) (by assumption) (by assumption) s0_1 s1_1 s2_1 s3_1)
  sep_apply (dwSbd_split L S).symm
  have hPerm : D.flatten.Perm Ar := by assumption
  have hDne : ∀ C ∈ D, C ≠ [] := by assumption
  have hDwl : ∀ C ∈ D, S.hg.toHGraph.IsKWellLinked kk C.toFinset := by assumption
  have hDlam : ∀ C ∈ D, S.hg.toHGraph.lam C.toFinset ≤ S.hg.toHGraph.lam Ar.toFinset := by assumption
  have hDlen : D.length ≤ 2 ^ S.hg.toHGraph.lam Ar.toFinset := by assumption
  have hoLen : o.length = Ar.length := by assumption
  have hoTake : o.take D.length = pwEnds 0 D := by assumption
  have hwlD : ∀ C ∈ D, S.hg.toHGraph.IsWellLinked C.toFinset := fun C hC =>
    (hDwl C hC).isWellLinked_of_lam_le ((hDlam C hC).trans hlamA)
  refine se_dwSplitNode_tail (Extra := fun _ => True) (x := ⟨G, L, S, y, kk, NB, dw⟩)
    (sI := sI) (sQ := sQ) (blkP := blkP) (D := D) (o := o) hfam hVA hyc hya hyl hFam hAd hw2
    hdwOk hnM hsumM hnd' hsubT hlen' hPerm hDne hoLen hoTake
    (fun xs S' no' _ hL hS hy _ hbr hAd' => by
      subst hL hS hy
      exact ⟨hPerm, hDne, hwlD, hDlam, hDlen, hbr, hAd'⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp) (by decide) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_of_eq (by ac_rfl)
  · clear * - hlen'
    unfold dwSplitCost; dsimp only [Ar] at hlen' ⊢; omega

end SBDState

end MinorDecomp
