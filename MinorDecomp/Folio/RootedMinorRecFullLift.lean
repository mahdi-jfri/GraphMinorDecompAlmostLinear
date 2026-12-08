module

public import MinorDecomp.Folio.RootedMinorRecFullParts
public import MinorDecomp.Folio.PartrecEntries
public import MinorDecomp.Folio.RootedMinorCompModelAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Model-Mode Step Building Blocks (`RootedMinorRecFullLift`)

Implements and verifies the three non-prep sub-stages of the recursive step (`a ≥ 1`) in model mode
of **Lemma 14.1**:
1. `rmFullEvalBoundsProg`: evaluates `(eB, tc) = (rmModMaxBound f a d, rmModTblCapConst a d)` at run
   time via `cePairNumProg` and two `rootedBoundSpec` evaluators.
2. `rmFullSolveJProg`: writes `(J.n, J.m)` at `stPtr + 6, stPtr + 7` (making `stPtr + 6` hold
   `J.encode` zero-copy), computes `g = 3a + d` and `h = max (eMax + 1) (max 2 (g * a))`, and calls
   `rmSolveRowsOrCliqueProg` on `(J, X_J, d, h, a, g)`.
3. `rmFullLiftSizesProg` + `rmFullLiftRunProg` + `rmFullLiftWrapProg`: computes all Lemma 14.2
   buffer sizes, splits `rmModLoopPostStateMem` + `eOrig` + `rmFullH2WithOrigV` + `N` + `E` into
   `liftGlueMem gl ...` via an exact equality lemma (`rmFullLift_glueMem_split`), runs
   `liftFolioTableProg` (`LiftAlgo`), and writes `(tblOutPtr, (encodeFolioTable entries_G).length)`
   at `(hp, hp + 1)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Local heap helpers -/

private lemma free_split_fl (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_two_fl (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, List.replicate_succ]

private lemma pt_le_block_fl (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private lemma block_merge_fl {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma padList_split_mid {xs : List ℕ} {mid cap : ℕ}
    (h1 : xs.length ≤ mid) (h2 : mid ≤ cap) (a : ℕ) :
    Assn.list a (Wram.padList cap xs) =
      Assn.list a (Wram.padList mid xs) * Assn.list (a + mid) (List.replicate (cap - mid) 0) := by
  have heq : Wram.padList cap xs = Wram.padList mid xs ++ List.replicate (cap - mid) 0 := by
    unfold Wram.padList
    rw [List.append_assoc, ← List.replicate_add]
    congr 2; wr_omega
  rw [heq, Assn.list_append, Wram.length_padList h1]

/-! ## Section 1: Runtime evaluation of `(eB, tc)` (`rmFullEvalBoundsProg`) -/

/-- Evaluates `eB = rmModMaxBound f a d` and `tc = rmModTblCapConst a d` at run time via
`pairP(a, d)`, `evalEbP`, and `evalTcP`, storing `(eB, tc)` at `(hp, hp + 1)` and returning `h2`. -/
wram_def rmFullEvalBoundsProg (pairP evalEbP evalTcP : ℕ) (a, d, hp) {
  p := pairP(a, d)
  h1 := evalEbP(p, hp + 2)
  eB := mem[hp + 2]
  h2 := evalTcP(p, h1)
  tc := mem[h1]
  mem[hp] := eB
  mem[hp + 1] := tc
  return h2
}

def rmFullEvalBoundsSpace (T_eb T_tc : ℕ → ℕ) (a d : ℕ) : ℕ :=
  2 + T_eb (Nat.pair a d) + T_tc (Nat.pair a d)

def rmFullEvalBoundsCost (T_eb T_tc : ℕ → ℕ) (a d : ℕ) : ℕ :=
  T_eb (Nat.pair a d) + T_tc (Nat.pair a d) + 120

def rmFullEvalBoundsSpec (w : ℕ) (f : ℕ × ℕ → ℕ) (T_eb T_tc : ℕ → ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, d, r) args => ⨆ hp : ℕ,
    ⌜args = [a, d, hp] ∧
      (max a d + 1) * (max a d + 1) + 4 < 2 ^ w ∧
      rmModMaxBound f a d < 2 ^ w ∧
      rmModTblCapConst a d < 2 ^ w ∧
      hp + rmFullEvalBoundsSpace T_eb T_tc a d + r < 2 ^ w⌝ *
    Assn.free hp (rmFullEvalBoundsSpace T_eb T_tc a d + r) *
    $ ((rmFullEvalBoundsCost T_eb T_tc a d : ℕ) : ℤ)
  post := fun (a, d, r) args v => ⨆ hp : ℕ,
    ⌜args = [a, d, hp] ∧ hp + 2 ≤ v ∧ v ≤ hp + rmFullEvalBoundsSpace T_eb T_tc a d⌝ *
    (hp ↦ rmModMaxBound f a d) * (hp + 1 ↦ rmModTblCapConst a d) *
    Assn.block (hp + 2) (v - (hp + 2)) *
    Assn.free v r

theorem rmFullEvalBounds_meets {w : ℕ} {f : ℕ × ℕ → ℕ} {T_eb T_tc : ℕ → ℕ}
    {prog : Program} {fIdx pairP evalEbP evalTcP : ℕ}
    (hproc : prog.procs[fIdx]? = some (rmFullEvalBoundsProg pairP evalEbP evalTcP))
    (hpair : Meets w prog pairP ((cePairNumSpec w).withCost fun _ _ => 30))
    (heb : Meets w prog evalEbP
      (rootedBoundSpec w (fun p => rmModMaxBound f p.unpair.1 p.unpair.2) T_eb))
    (htc : Meets w prog evalTcP
      (rootedBoundSpec w (fun p => rmModTblCapConst p.unpair.1 p.unpair.2) T_tc)) :
    Meets w prog fIdx (rmFullEvalBoundsSpec w f T_eb T_tc) := by
  sep_enter ⟨a, d, r⟩ with hmaxW heBW htcW hhpW
  wr_set p0 := Nat.pair a d
  have hsp : rmFullEvalBoundsSpace T_eb T_tc a d + r = 2 + (T_eb p0 + (T_tc p0 + r)) := by
    unfold rmFullEvalBoundsSpace; dsimp only [p0]; wr_omega
  sep_apply (congrArg (Assn.free hp) hsp)
  sep_apply free_split_fl hp 2 (T_eb p0 + (T_tc p0 + r))
  sep_apply free_two_fl hp
  sep_step from (a, d) -- p := pairP(a, d)
  have heb_unp : rmModMaxBound f p0.unpair.1 p0.unpair.2 = rmModMaxBound f a d := by
    simp [p0, Nat.unpair_pair]
  have htc_unp : rmModTblCapConst p0.unpair.1 p0.unpair.2 = rmModTblCapConst a d := by
    simp [p0, Nat.unpair_pair]
  sep_step from (p0, T_tc p0 + r) with hh1_lo hh1_hi -- h1 := evalEbP(p, hp + 2)
  sep_apply (congrArg (fun v => (hp + 2 ↦ v)) heb_unp)
  sep_step -- eB := mem[hp + 2]
  sep_step from (p0, r) with hh2_lo hh2_hi -- h2 := evalTcP(p, h1)
  sep_apply (congrArg (fun v => (h1 ↦ v)) htc_unp)
  sep_step -- tc := mem[h1]
  sep_step -- mem[hp] := eB
  sep_step -- mem[hp + 1] := tc
  have hblk : (hp + 2 ↦ rmModMaxBound f a d) * Assn.block (hp + 2 + 1) (h1 - (hp + 2 + 1)) *
      (h1 ↦ rmModTblCapConst a d) * Assn.block (h1 + 1) (h2 - (h1 + 1)) ≤
      Assn.block (hp + 2) (h2 - (hp + 2)) := by
    calc _ ≤ Assn.block (hp + 2) 1 * Assn.block (hp + 2 + 1) (h1 - (hp + 2 + 1)) *
              Assn.block h1 1 * Assn.block (h1 + 1) (h2 - (h1 + 1)) := by
            gcongr
            · exact pt_le_block_fl _ _
            · exact pt_le_block_fl _ _
      _ = Assn.block (hp + 2) (h2 - (hp + 2)) := by
            rw [block_merge_fl (by wr_omega), block_merge_fl (by wr_omega), block_merge_fl (by wr_omega)]
            congr 1; wr_omega
  sep_apply hblk
  have hcr : (30 : ℤ) + (T_eb p0 : ℤ) + (T_tc p0 : ℤ) + 80 ≤ (rmFullEvalBoundsCost T_eb T_tc a d : ℤ) := by
    unfold rmFullEvalBoundsCost; dsimp only [p0]; push_cast; wr_omega
  sep_step -- return h2

/-! ## Section 2: Solving `(J, X_J)` via `rmSolveRowsOrCliqueProg` (`rmFullSolveJProg`) -/

/-- Writes `(J.n, J.m)` into `stPtr + 6, stPtr + 7` (so `stPtr + 6` holds `J.encode` zero-copy),
computes `g = 3 * a + d`, `h = max (eMax + 1) (max 2 (g * a))`, and calls `solveP` on
`(J, X_J, d, h, a, g, hpEnd)`, returning `v1`. -/
wram_def rmFullSolveJProg (max2P solveP : ℕ) (arrs, xJPtr, a, d) {
  stPtr := mem[arrs + 10]
  jN := mem[stPtr]
  jM := mem[stPtr + 1]
  hpEnd := mem[stPtr + 2]
  eMax := mem[stPtr + 3]
  mem[stPtr + 6] := jN
  mem[stPtr + 7] := jM
  g := 3 * a + d
  h1 := max2P(2, g * a)
  h := max2P(eMax + 1, h1)
  v1 := solveP(stPtr + 6, a, xJPtr, d, h, a, g, hpEnd)
  return v1
}

structure RmFullSolveJArgs where
  A : RmModArrs
  J : Graph
  X_J : List ℕ
  d : ℕ
  eMax : ℕ
  capE : ℕ
  hpEnd : ℕ
  r : ℕ

def RmFullSolveJPre (w : ℕ) (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (C_gf : ℕ × ℕ → ℕ)
    (x : RmFullSolveJArgs) (arrs xJPtr : ℕ) : Prop :=
  let a := x.X_J.length; let d := x.d; let g := 3 * a + d
  let h := max (x.eMax + 1) (max 2 (g * a))
  1 ≤ a ∧ x.J.IsValid ∧ x.X_J.Nodup ∧ (∀ v ∈ x.X_J, v < x.J.n) ∧
  x.J.m ≤ x.capE ∧ x.A.outE = x.A.stPtr + 8 ∧
  (∀ M : MinorModel, M.IsModel (completeGraph h) x.J →
    IsWellLinkedClique x.J x.X_J.toFinset g (groupCliqueModel h a g M)) ∧
  arrs + 22 < 2 ^ w ∧ x.A.stPtr + 8 + (x.capE + x.capE) < 2 ^ w ∧
  xJPtr + a < 2 ^ w ∧
  x.hpEnd + rmSolveRowsOrCliqueSpace T_roc C_gf a d h g x.J.n x.J.size + x.r < 2 ^ w ∧
  T_roc (h, a, d) x.J.size + 2 < 2 ^ w ∧
  h * h + 4 < 2 ^ w ∧ g * g + 4 < 2 ^ w ∧
  2 * x.J.m + 4 < 2 ^ w ∧ x.J.n + 2 < 2 ^ w ∧
  2 * (a + d) * (a + d) + 4 * (a + d) + 10 < 2 ^ w ∧
  (allCanonicalRowSpecs a d).length + 2 ^ ((a + d) * (a + d)) + 2 < 2 ^ w ∧
  (rowTable a d).length + 2 < 2 ^ w ∧
  C_gf (a, d) * (x.J.size + 1) + 2 < 2 ^ w ∧
  22 < 2 ^ w

def rmFullSolveJSpec (w : ℕ) (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (C_gf : ℕ × ℕ → ℕ) :
    Spec RmFullSolveJArgs where
  pre := fun x args => ⨆ (arrs : ℕ) (xJPtr : ℕ),
    let a := x.X_J.length; let d := x.d; let g := 3 * a + d
    let h := max (x.eMax + 1) (max 2 (g * a))
    ⌜args = [arrs, xJPtr, a, d] ∧ RmFullSolveJPre w T_roc C_gf x arrs xJPtr⌝ *
    Assn.list arrs x.A.toList *
    Assn.list xJPtr x.X_J *
    (x.A.stPtr ↦ x.J.n) * (x.A.stPtr + 1 ↦ x.J.m) *
    (x.A.stPtr + 2 ↦ x.hpEnd) * (x.A.stPtr + 3 ↦ x.eMax) *
    (x.A.stPtr + 6 ↦ 0) * (x.A.stPtr + 7 ↦ 0) *
    Assn.list x.A.outE (Wram.padList (x.capE + x.capE) (edgeCells x.J.edges)) *
    Assn.free x.hpEnd (rmSolveRowsOrCliqueSpace T_roc C_gf a d h g x.J.n x.J.size + x.r) *
    $ ((rmSolveRowsOrCliqueCost T_roc C_gf a d h g x.J.n x.J.size + 160 : ℕ) : ℤ)
  post := fun x args v1 => ⨆ (arrs : ℕ) (xJPtr : ℕ) (tblJPtr : ℕ)
      (entries_J : List (ConcreteRow × RowWitness)),
    let a := x.X_J.length; let d := x.d; let g := 3 * a + d
    let h := max (x.eMax + 1) (max 2 (g * a))
    ⌜args = [arrs, xJPtr, a, d] ∧
      x.hpEnd + 2 ≤ tblJPtr ∧ tblJPtr + (encodeFolioTable entries_J).length ≤ v1 ∧
      v1 ≤ x.hpEnd + rmSolveRowsOrCliqueSpace T_roc C_gf a d h g x.J.n x.J.size ∧
      ∃ hnd : x.X_J.Nodup, IsFolioTable x.J x.X_J hnd d entries_J⌝ *
    Assn.list arrs x.A.toList *
    Assn.list xJPtr x.X_J *
    (x.A.stPtr ↦ x.J.n) * (x.A.stPtr + 1 ↦ x.J.m) *
    (x.A.stPtr + 2 ↦ x.hpEnd) * (x.A.stPtr + 3 ↦ x.eMax) *
    (x.A.stPtr + 6 ↦ x.J.n) * (x.A.stPtr + 7 ↦ x.J.m) *
    Assn.list x.A.outE (Wram.padList (x.capE + x.capE) (edgeCells x.J.edges)) *
    (x.hpEnd ↦ tblJPtr) * (x.hpEnd + 1 ↦ (encodeFolioTable entries_J).length) *
    Assn.block (x.hpEnd + 2) (tblJPtr - (x.hpEnd + 2)) *
    Assn.list tblJPtr (encodeFolioTable entries_J) *
    Assn.block (tblJPtr + (encodeFolioTable entries_J).length)
      (v1 - (tblJPtr + (encodeFolioTable entries_J).length)) *
    Assn.free v1 x.r

private lemma rmFull_jEncode_split {stPtr outE capE : ℕ} {J : Graph}
    (hout : outE = stPtr + 8) (_hm : J.m ≤ capE) :
    (stPtr + 6 ↦ J.n) * (stPtr + 7 ↦ J.m) *
      Assn.list outE (Wram.padList (capE + capE) (edgeCells J.edges)) =
      Assn.list (stPtr + 6) J.encode *
      Assn.list (stPtr + 8 + (J.m + J.m)) (List.replicate (capE + capE - (J.m + J.m)) 0) := by
  subst hout
  have hlen : (edgeCells J.edges).length = J.m + J.m := by
    rw [length_edgeCells]; unfold Graph.m; wr_omega
  have hpad : Wram.padList (capE + capE) (edgeCells J.edges) =
      edgeCells J.edges ++ List.replicate (capE + capE - (J.m + J.m)) 0 := by
    unfold Wram.padList; rw [hlen]
  rw [hpad, Assn.list_append, hlen]
  have hJ : Assn.list (stPtr + 6) J.encode =
      (stPtr + 6 ↦ J.n) * (stPtr + 7 ↦ J.m) * Assn.list (stPtr + 8) (edgeCells J.edges) := by
    simpa [Nat.add_assoc] using Wram.list_encode_eq (stPtr + 6) J
  rw [hJ]; ac_rfl

theorem rmFullSolveJ_meets {w : ℕ} {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ} {C_gf : ℕ × ℕ → ℕ}
    {prog : Program} {f max2P solveP : ℕ}
    (hproc : prog.procs[f]? = some (rmFullSolveJProg max2P solveP))
    (hmax2 : Meets w prog max2P ((rmMax2Spec w).withCost fun _ _ => 25))
    (hsolve : Meets w prog solveP ((rmSolveRowsOrCliqueSpec w T_roc C_gf).withCost fun x _ =>
      rmSolveRowsOrCliqueCost T_roc C_gf x.2.1.length x.2.2.1 x.2.2.2.1
        x.2.2.2.2.2.1 x.1.n x.1.size)) :
    Meets w prog f (rmFullSolveJSpec w T_roc C_gf) := by
  sep_enter x with hpre
  rcases x with ⟨A, J, X_J, d, eMax, capE, hpEnd, r⟩
  dsimp only [rmFullSolveJSpec, RmFullSolveJPre] at hpre ⊢
  rcases hpre with ⟨ha1, hJ, hXJ_nd, hXJ_lt, hJm_cap, hAoutE, hWL, harrsW, hstW, hxJW,
    hhpEndW, hTrocW, hh2W, hg2W, h2mW, hjNW, h2adW, hallW, hrtW, hCgfW, hw22⟩
  wr_set g0 := 3 * X_J.length + d
  wr_set h10 := max 2 (g0 * X_J.length)
  wr_set h0 := max (eMax + 1) h10
  have hAlen : A.toList.length = 22 := A.toList_length
  have hga_le_h : g0 * X_J.length ≤ h0 := le_trans (le_max_right 2 _) (le_max_right _ _)
  have hh0_ge2 : 2 ≤ h0 := le_trans (le_max_left 2 _) (le_max_right _ _)
  have hh0_lt : h0 < 2 ^ w := by
    have : h0 ≤ h0 * h0 := Nat.le_mul_self h0; wr_omega
  have hg0_lt : g0 < 2 ^ w := by
    have : g0 ≤ g0 * g0 := Nat.le_mul_self g0; wr_omega
  have hga_lt : g0 * X_J.length < 2 ^ w := lt_of_le_of_lt hga_le_h hh0_lt
  have heM1_lt : eMax + 1 < 2 ^ w := lt_of_le_of_lt (le_max_left _ _) hh0_lt
  have hh10_lt : h10 < 2 ^ w := lt_of_le_of_lt (le_max_right _ _) hh0_lt
  have hjEncW : A.stPtr + 6 + J.encode.length < 2 ^ w := by
    have := graph_encode_length J; wr_omega
  sep_step -- stPtr := mem[arrs + 10]
  have hst_eq : stPtr = A.stPtr := by rw [hstPtr]; simp [RmModArrs.toList]
  subst hst_eq
  sep_step -- jN
  sep_step -- jM
  sep_step -- hpEnd
  sep_step -- eMax
  sep_step -- mem[stPtr + 6] := jN
  sep_step -- mem[stPtr + 7] := jM
  sep_step -- g := 3 * a + d
  have hg_eq : g = g0 := hg
  subst hg_eq
  sep_step from (2, g0 * X_J.length) -- h1 := max2P(2, g * a)
  subst hh1
  sep_step from (eMax + 1, h10) -- h := max2P(eMax + 1, h1)
  subst hh
  sep_apply (rmFull_jEncode_split hAoutE hJm_cap)
  have hsolvePre : RmSolveRowsOrCliquePre w T_roc C_gf J X_J d h0 X_J.length g0 r (A.stPtr + 6) xJPtr hpEnd :=
    ⟨hh0_ge2, hJ, hXJ_nd, hXJ_lt, ha1, hga_le_h, le_rfl, hWL,
     hjEncW, hxJW, hhpEndW, hTrocW, hh2W, hg2W, h2mW, hjNW, h2adW, hallW, hrtW, hCgfW⟩
  sep_step from (J, X_J, d, h0, X_J.length, g0, r) with htbl_lo htbl_hi hv1_le hftJ -- v1 := solveP(...)
  clear hsolvePre
  sep_apply (rmFull_jEncode_split hAoutE hJm_cap).symm
  sep_step -- return v1

/-! ## Section 3: Lemma 14.2 table-lifting wrapper (`rmFullLiftSizesProg`, `rmFullLiftRunProg`,
`rmFullLiftWrapProg`) -/

/-- Part 1 of `rmFullLiftSizesProg`: computes `[trCap, jnCap, eCap, maxRepN, p1Sz, p2Sz]` into
`szBuf[0..5]`. -/
wram_def rmFullLiftSizes1Prog (max2P : ℕ) (a, d, eB, jM, tblCap, szBuf) {
  K := a + d
  trCap := 1 + K + jM
  jnCap := K * K
  eCap := trCap + tblCap
  maxRepN := max2P(a, eB)
  mr2 := maxRepN * maxRepN
  p1 := 6 * maxRepN + 4 * mr2
  p1 := p1 + 2 * a
  p1 := p1 + 2 * trCap
  p1 := p1 + 2 * jnCap + 3
  p2 := tblCap + 2 * mr2
  p2 := p2 + 3 * maxRepN + 2 * a
  mem[szBuf] := trCap
  mem[szBuf + 1] := jnCap
  mem[szBuf + 2] := eCap
  mem[szBuf + 3] := maxRepN
  mem[szBuf + 4] := p1
  mem[szBuf + 5] := p2
  return 0
}

/-- Computes the 8 Lemma 14.2 capacity/size parameters `[trCap, jnCap, eCap, maxRepN, p1Sz, p2Sz,
szA, workSz]` and stores them in `szBuf[0..7]`. -/
wram_def rmFullLiftSizesProg (sizes1P : ℕ) (a, d, eB, jN, jM, gN, numC, tblCap, szBuf) {
  x := sizes1P(a, d, eB, jM, tblCap, szBuf)
  trCap := mem[szBuf]
  jnCap := mem[szBuf + 1]
  eCap := mem[szBuf + 2]
  p1Sz := mem[szBuf + 4]
  p2Sz := mem[szBuf + 5]
  szA := jN + gN
  szA := szA + numC + numC + 1
  wB := 2 * gN + 2 * eCap
  wB := wB + 2 * trCap + 2 * jnCap + 4
  wC := 2 * jnCap + 2 * numC
  wC := wC + trCap + 2
  wP2 := 2 * (a + d) + 7 * gN
  wP2 := wP2 + 5 * eCap + p1Sz
  wP2 := wP2 + p2Sz + 3
  workSz := szA + wB
  workSz := workSz + wC + wP2
  mem[szBuf + 6] := szA
  mem[szBuf + 7] := workSz
  return 0
}

structure RmFullLiftSizesArgs where
  a : ℕ
  d : ℕ
  eB : ℕ
  jN : ℕ
  jM : ℕ
  gN : ℕ
  numC : ℕ
  tblCap : ℕ
  szBuf : ℕ

def rmFullLiftSizes1List (a d eB jM tblCap : ℕ) : List ℕ :=
  let K := a + d
  let trCap := 1 + K + jM
  let jnCap := K * K
  let eCap := trCap + tblCap
  let maxRepN := max a eB
  [trCap, jnCap, eCap, maxRepN, pieceP1BufSize a maxRepN trCap jnCap, pieceP2BufSize a maxRepN tblCap]

def rmFullLiftSizesList (x : RmFullLiftSizesArgs) : List ℕ :=
  let K := x.a + x.d
  let trCap := 1 + K + x.jM
  let jnCap := K * K
  let eCap := trCap + x.tblCap
  let maxRepN := max x.a x.eB
  let p1Sz := pieceP1BufSize x.a maxRepN trCap jnCap
  let p2Sz := pieceP2BufSize x.a maxRepN x.tblCap
  let szA := liftWorkA x.jN x.gN x.numC
  let workSz := liftOneWitnessWorkSize x.jN x.gN x.numC K jnCap trCap jnCap eCap x.a maxRepN x.tblCap
  [trCap, jnCap, eCap, maxRepN, p1Sz, p2Sz, szA, workSz]

def rmFullLiftSizes1Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, d, eB, jM, tblCap, szBuf) args =>
    let K := a + d; let trCap := 1 + K + jM; let jnCap := K * K
    let eCap := trCap + tblCap; let maxRepN := max a eB
    ⌜args = [a, d, eB, jM, tblCap, szBuf] ∧
      szBuf + 6 < 2 ^ w ∧
      pieceP1BufSize a maxRepN trCap jnCap + pieceP2BufSize a maxRepN tblCap + eCap + 8 < 2 ^ w ∧
      6 < 2 ^ w⌝ *
    Assn.free szBuf 6
  post := fun (a, d, eB, jM, tblCap, szBuf) args res =>
    ⌜args = [a, d, eB, jM, tblCap, szBuf] ∧ res = 0⌝ *
    Assn.list szBuf (rmFullLiftSizes1List a d eB jM tblCap)

def rmFullLiftSizesSpec (w : ℕ) : Spec RmFullLiftSizesArgs where
  pre := fun x args =>
    let K := x.a + x.d
    let trCap := 1 + K + x.jM
    let jnCap := K * K
    let eCap := trCap + x.tblCap
    let maxRepN := max x.a x.eB
    let workSz := liftOneWitnessWorkSize x.jN x.gN x.numC K jnCap trCap jnCap eCap x.a maxRepN x.tblCap
    ⌜args = [x.a, x.d, x.eB, x.jN, x.jM, x.gN, x.numC, x.tblCap, x.szBuf] ∧
      x.szBuf + 8 < 2 ^ w ∧ workSz + 8 < 2 ^ w ∧ 8 < 2 ^ w⌝ *
    Assn.free x.szBuf 8
  post := fun x args res =>
    ⌜args = [x.a, x.d, x.eB, x.jN, x.jM, x.gN, x.numC, x.tblCap, x.szBuf] ∧ res = 0⌝ *
    Assn.list x.szBuf (rmFullLiftSizesList x)

private lemma pieceP1BufSize_eq_poly (a maxRepN trCap jnCap : ℕ) :
    pieceP1BufSize a maxRepN trCap jnCap =
      6 * maxRepN + 4 * (maxRepN * maxRepN) + 2 * a + 2 * trCap + 2 * jnCap + 3 := by
  unfold pieceP1BufSize extractLocalRowOutCap extractLocalRowScratch; ring

private lemma pieceP2BufSize_eq_poly (a maxRepN tblCap : ℕ) :
    pieceP2BufSize a maxRepN tblCap =
      tblCap + 2 * (maxRepN * maxRepN) + 3 * maxRepN + 2 * a := by
  unfold pieceP2BufSize tableLookupScratch rowIsoScratch; ring

private lemma liftOneWitnessWorkSize_eq_poly (jN gN numC K jnCap trCap eCap a maxRepN tblCap : ℕ) :
    liftOneWitnessWorkSize jN gN numC K jnCap trCap jnCap eCap a maxRepN tblCap =
      liftWorkA jN gN numC +
      (2 * gN + 2 * eCap + 2 * trCap + 2 * jnCap + 4) +
      (2 * jnCap + 2 * numC + trCap + 2) +
      (2 * K + 7 * gN + 5 * eCap + pieceP1BufSize a maxRepN trCap jnCap +
        pieceP2BufSize a maxRepN tblCap + 3) := by
  unfold liftOneWitnessWorkSize liftWorkP1Size liftWorkB liftWorkC liftWorkP2Size trimBranchTreeScratch
  ring

theorem rmFullLiftSizes1_meets {w : ℕ} {prog : Program} {f max2P : ℕ}
    (hproc : prog.procs[f]? = some (rmFullLiftSizes1Prog max2P))
    (hmax2 : Meets w prog max2P ((rmMax2Spec w).withCost fun _ _ => 25)) :
    Meets w prog f ((rmFullLiftSizes1Spec w).withCost fun _ _ => 180) := by
  sep_enter ⟨a, d, eB, jM, tblCap, szBuf⟩ with hbufW hsumW hw6
  dsimp only [rmFullLiftSizes1Spec, rmFullLiftSizes1List] at hbufW hsumW hw6 ⊢
  generalize htr_def : 1 + (a + d) + jM = tr0 at hsumW ⊢
  generalize hjn_def : (a + d) * (a + d) = jn0 at hsumW ⊢
  generalize he_def : tr0 + tblCap = e0 at hsumW ⊢
  generalize hmr_def : max a eB = mr0 at hsumW ⊢
  generalize hp1_def : pieceP1BufSize a mr0 tr0 jn0 = p10 at hsumW ⊢
  generalize hp2_def : pieceP2BufSize a mr0 tblCap = p20 at hsumW ⊢
  have hp1_eq : p10 = 6 * mr0 + 4 * (mr0 * mr0) + 2 * a + 2 * tr0 + 2 * jn0 + 3 := by
    rw [← hp1_def]; exact pieceP1BufSize_eq_poly a mr0 tr0 jn0
  have hp2_eq : p20 = tblCap + 2 * (mr0 * mr0) + 3 * mr0 + 2 * a := by
    rw [← hp2_def]; exact pieceP2BufSize_eq_poly a mr0 tblCap
  have haW : a < 2 ^ w := by wr_omega
  have heBW : eB < 2 ^ w := by have : eB ≤ mr0 := hmr_def ▸ le_max_right a eB; wr_omega
  have hlist_post : [tr0, jn0, e0, mr0, p10, p20] =
      [1 + (a + d) + jM, (a + d) * (a + d), 1 + (a + d) + jM + tblCap, max a eB,
        pieceP1BufSize a (max a eB) (1 + (a + d) + jM) ((a + d) * (a + d)),
        pieceP2BufSize a (max a eB) tblCap] := by
    rw [htr_def, hjn_def, he_def, hmr_def, hp1_def, hp2_def]
  clear hp1_def hp2_def
  have hfree6 : Assn.free szBuf 6 =
      (szBuf ↦ 0) * (szBuf + 1 ↦ 0) * (szBuf + 2 ↦ 0) *
      (szBuf + 3 ↦ 0) * (szBuf + 4 ↦ 0) * (szBuf + 5 ↦ 0) := by
    simp [Assn.free, Assn.list, List.replicate_succ, mul_assoc]
  sep_apply hfree6
  sep_step -- K
  sep_step -- trCap
  have htr_eq : trCap = tr0 := by rw [htrCap, htr_def]
  subst trCap
  sep_step -- jnCap
  sep_step -- eCap
  sep_step from (a, eB) -- maxRepN := max2P(a, eB)
  sep_step -- mr2
  sep_step -- p1 (1)
  sep_step -- p1 (2)
  sep_step -- p1 (3)
  sep_step -- p1 (4)
  have hp1_v : p1_3 = p10 := by
    rw [hp1_3, hp1_2, hp1_1, hp1, hmr2, hjnCap, htr_def, hmr_def, hjn_def, hp1_eq]
  subst p1_3
  sep_step -- p2 (1)
  sep_step -- p2 (2)
  have hp2_v : p2_1 = p20 := by
    rw [hp2_1, hp2, hmr2, hmr_def, hp2_eq]
  subst p2_1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show (szBuf ↦ 1 + (a + d) + jM) * (szBuf + 1 ↦ jnCap) * (szBuf + 2 ↦ eCap) *
      (szBuf + 3 ↦ max a eB) * (szBuf + 4 ↦ p10) * (szBuf + 5 ↦ p20) =
      Assn.list szBuf [tr0, jn0, e0, mr0, p10, p20] by
    rw [hjnCap, heCap, htr_def, hjn_def, he_def, hmr_def]; simp [Assn.list, mul_assoc])
  sep_step -- return 0

theorem rmFullLiftSizes_meets {w : ℕ} {prog : Program} {f sizes1P : ℕ}
    (hproc : prog.procs[f]? = some (rmFullLiftSizesProg sizes1P))
    (hsizes1 : Meets w prog sizes1P ((rmFullLiftSizes1Spec w).withCost fun _ _ => 180)) :
    Meets w prog f ((rmFullLiftSizesSpec w).withCost fun _ _ => 360) := by
  sep_enter x with hbufW hworkW hw8
  rcases x with ⟨a, d, eB, jN, jM, gN, numC, tblCap, szBuf⟩
  dsimp only [rmFullLiftSizesSpec, rmFullLiftSizesList] at hbufW hworkW hw8 ⊢
  generalize htr_def : 1 + (a + d) + jM = tr0 at hworkW ⊢
  generalize hjn_def : (a + d) * (a + d) = jn0 at hworkW ⊢
  generalize he_def : tr0 + tblCap = e0 at hworkW ⊢
  generalize hmr_def : max a eB = mr0 at hworkW ⊢
  generalize hp1_def : pieceP1BufSize a mr0 tr0 jn0 = p10 at hworkW ⊢
  generalize hp2_def : pieceP2BufSize a mr0 tblCap = p20 at hworkW ⊢
  generalize hszA_def : liftWorkA jN gN numC = szA0 at hworkW ⊢
  generalize hwk_def : liftOneWitnessWorkSize jN gN numC (a + d) jn0 tr0 jn0 e0 a mr0 tblCap = wk0 at hworkW ⊢
  have hszA_eq : szA0 = jN + gN + numC + numC + 1 := by rw [← hszA_def]; rfl
  have hwk_eq : wk0 = szA0 + (2 * gN + 2 * e0 + 2 * tr0 + 2 * jn0 + 4) +
      (2 * jn0 + 2 * numC + tr0 + 2) + (2 * (a + d) + 7 * gN + 5 * e0 + p10 + p20 + 3) := by
    rw [← hwk_def, ← hszA_def, ← hp1_def, ← hp2_def]
    exact liftOneWitnessWorkSize_eq_poly jN gN numC (a + d) jn0 tr0 e0 a mr0 tblCap
  have hsum1W : pieceP1BufSize a (max a eB) (1 + (a + d) + jM) ((a + d) * (a + d)) +
      pieceP2BufSize a (max a eB) tblCap + (1 + (a + d) + jM + tblCap) + 8 < 2 ^ w := by
    rw [htr_def, hjn_def, he_def, hmr_def, hp1_def, hp2_def]; wr_omega
  have hlist1_eq : rmFullLiftSizes1List a d eB jM tblCap = [tr0, jn0, e0, mr0, p10, p20] := by
    unfold rmFullLiftSizes1List; dsimp only
    rw [htr_def, hjn_def, he_def, hmr_def, hp1_def, hp2_def]
  have hlist_post : [tr0, jn0, e0, mr0, p10, p20, szA0, wk0] =
      [1 + (a + d) + jM, (a + d) * (a + d), 1 + (a + d) + jM + tblCap, max a eB,
        pieceP1BufSize a (max a eB) (1 + (a + d) + jM) ((a + d) * (a + d)),
        pieceP2BufSize a (max a eB) tblCap,
        liftWorkA jN gN numC,
        liftOneWitnessWorkSize jN gN numC (a + d) ((a + d) * (a + d)) (1 + (a + d) + jM)
          ((a + d) * (a + d)) (1 + (a + d) + jM + tblCap) a (max a eB) tblCap] := by
    rw [htr_def, hjn_def, he_def, hmr_def, hp1_def, hp2_def, hszA_def, hwk_def]
  clear htr_def hjn_def he_def hmr_def hp1_def hp2_def hszA_def hwk_def
  sep_apply (show Assn.free szBuf 8 = Assn.free szBuf 6 * (szBuf + 6 ↦ 0) * (szBuf + 7 ↦ 0) by
    rw [show (8 : ℕ) = 6 + 2 by wr_omega, free_split_fl, free_two_fl, mul_assoc])
  sep_step from (a, d, eB, jM, tblCap, szBuf) -- x := sizes1P(...)
  sep_apply (congrArg (Assn.list szBuf) hlist1_eq)
  sep_step; sep_step; sep_step; sep_step; sep_step
  have htr_e : trCap = tr0 := by rw [htrCap]; rfl
  have hjn_e : jnCap = jn0 := by rw [hjnCap]; rfl
  have he_e : eCap = e0 := by rw [heCap]; rfl
  have hp1_e : p1Sz = p10 := by rw [hp1Sz]; rfl
  have hp2_e : p2Sz = p20 := by rw [hp2Sz]; rfl
  subst trCap jnCap eCap p1Sz p2Sz
  sep_step -- szA (1)
  sep_step -- szA (2)
  have hszA_v : szA = szA0 := by wr_omega
  subst szA
  sep_step -- wB (1)
  sep_step -- wB (2)
  sep_step -- wC (1)
  sep_step -- wC (2)
  sep_step -- wP2 (1)
  sep_step -- wP2 (2)
  sep_step -- wP2 (3)
  sep_step -- workSz (1)
  sep_step -- workSz (2)
  have hwk_v : workSz_1 = wk0 := by wr_omega
  subst workSz_1
  sep_step -- mem[szBuf + 6] := szA
  sep_step -- mem[szBuf + 7] := workSz
  sep_apply (show Assn.list szBuf [tr0, jn0, e0, mr0, p10, p20] *
      (szBuf + 6 ↦ szA0) * (szBuf + 7 ↦ wk0) =
      Assn.list szBuf [tr0, jn0, e0, mr0, p10, p20, szA0, wk0] by
    simp [Assn.list, mul_assoc])
  sep_step -- return 0

/-- Reads all Lemma 14.2 pointers from `arrs` and `szBuf`, calls `liftFolioTableProg`, writes
`(tblOutPtr, outEnd - tblOutPtr)` at `(hp, hp + 1)`, and returns `workBuf + workSz`. -/
wram_def rmFullLiftRunProg (liftP : ℕ) (g, arrs, h2, a, eB, numC, uN, tblCap, szBuf, v1, hp) {
  gN := mem[g]
  gM := mem[g + 1]
  stPtr := mem[arrs + 10]
  jN := mem[stPtr]
  hpEnd := mem[stPtr + 2]
  tblJPtr := mem[hpEnd]
  uPtr := h2 + 2 + gM + gM
  vOwner := mem[arrs + 11]
  eSup := mem[arrs + 12]
  eOrig := eSup + gM + gN * (eB * eB)
  eLocU := mem[arrs + 13]
  eLocV := mem[arrs + 14]
  portsOff := mem[arrs + 1]
  portsData := mem[arrs + 17]
  repN := mem[arrs + 15]
  repPrivOff := mem[arrs + 16]
  origVOff := mem[arrs + 18]
  origVData := mem[arrs + 19]
  origEOff := mem[arrs + 5]
  origEData := mem[arrs + 6]
  tblOff := mem[arrs + 20]
  tblData := mem[arrs + 21]
  trCap := mem[szBuf]
  jnCap := mem[szBuf + 1]
  eCap := mem[szBuf + 2]
  maxRepN := mem[szBuf + 3]
  p1Sz := mem[szBuf + 4]
  p2Sz := mem[szBuf + 5]
  szA := mem[szBuf + 6]
  workSz := mem[szBuf + 7]
  tblOutPtr := v1
  inPosCell := tblOutPtr + tblCap
  workBuf := inPosCell + 1
  outEnd := liftP(g, tblJPtr, jN, gN, numC, uN, uPtr, vOwner, eSup, eOrig, eLocU, eLocV,
    portsOff, portsData, repN, repPrivOff, origVOff, origVData, origEOff, origEData,
    tblOff, tblData, tblOutPtr, inPosCell, workBuf, trCap, jnCap, eCap, a, maxRepN, tblCap,
    p1Sz, p2Sz, szA)
  mem[hp] := tblOutPtr
  mem[hp + 1] := outEnd - tblOutPtr
  return workBuf + workSz
}

/-- Wrapper computing Lemma 14.2 sizes into `[v1, v1 + 8)` and then running `rmFullLiftRunProg` with
`tblOutPtr = v1 + 8`. -/
wram_def rmFullLiftWrapProg (sizesP liftRunP : ℕ) (g, arrs, h2, a, d, eB, numC, uN, tblCap, v1, hp) {
  gN := mem[g]
  stPtr := mem[arrs + 10]
  jN := mem[stPtr]
  jM := mem[stPtr + 1]
  x := sizesP(a, d, eB, jN, jM, gN, numC, tblCap, v1)
  vEnd := liftRunP(g, arrs, h2, a, eB, numC, uN, tblCap, v1, v1 + 8, hp)
  return vEnd
}

/-- Exact untouched-remainder bundle when splitting `rmModLoopPostStateMem` + `eOrig` +
`rmFullH2WithOrigV` + `N` + `E` into `liftGlueMem gl ...`. -/
def rmFullLiftGlueRest (A : RmModArrs) (h2 : ℕ) (G C_R : Graph) (M_1 : List ℕ) (numC : ℕ)
    (L : List ℕ) (N : ℕ → List ℕ) (embRList : List ℕ)
    (H_rep : ℕ → Graph) (entries : ℕ → List (ConcreteRow × RowWitness))
    (capV capE origVCap tblCap hpEnd eMax : ℕ) : Assn :=
  let embRfn := fun x => embRList.getD x 0
  let J := compactGraph C_R numC N embRfn H_rep
  let origV := Wram.inducedOrigV G M_1
  let E := adjOf (edgePairs G L numC)
  Assn.block h2 (2 + (G.m + G.m)) *
  Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length + G.m + G.n) *
  Assn.list A.nlist (targets numC N) *
  (A.eoff + (numC + 1) ↦ start E (numC + 1)) *
  Assn.list (A.elist + start E numC) (E numC) *
  Assn.list A.outE (Wram.padList (capE + capE) (edgeCells J.edges)) *
  (A.stPtr ↦ J.n) * (A.stPtr + 1 ↦ J.m) *
  (A.stPtr + 2 ↦ hpEnd) * (A.stPtr + 3 ↦ eMax) *
  (A.stPtr + 4 ↦ origVCap) * (A.stPtr + 5 ↦ (tblDataPrefix entries numC).length) *
  Assn.list (A.vOwner + J.n) (List.replicate (capV - J.n) 0) *
  Assn.list (A.eSup + J.m) (List.replicate (capE - J.m) 0) *
  Assn.list (A.eSup + capE + J.m) (List.replicate (capE - J.m) 0) *
  Assn.list (A.eLocU + J.m) (List.replicate (capE - J.m) 0) *
  Assn.list (A.eLocV + J.m) (List.replicate (capE - J.m) 0) *
  Assn.list (A.tblData + (tblDataPrefix entries numC).length)
    (List.replicate (tblCap - (tblDataPrefix entries numC).length) 0)

/-- Exact zero-copy equality splitting the model-mode loop postcondition + `G.encode` + `h2` + `N` +
`E` + `eOrig` into `liftGlueMem gl ... * rmFullLiftGlueRest ...`. -/
theorem rmFullLift_glueMem_split
    {G : Graph} (hG : G.IsValid)
    {M_1 : List ℕ} {R : Finset ℕ} (hM_len : M_1.length = G.n) (hM_set : Wram.markSet M_1 = (R : Set ℕ))
    {numC a d eB tblCap : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    (hNlt_a : ∀ c < numC, (N c).length < a)
    {H_rep : ℕ → Graph} {entries : ℕ → List (ConcreteRow × RowWitness)}
    (hH_simp : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n)
    (hH_le : ∀ c < numC, (H_rep c).n ≤ eB)
    (hH_fol : ∀ c < numC,
      folio (H_rep c) (Finset.range (N c).length) d =
        folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d)
    (hH_tbl : ∀ c < numC,
      IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c))
    (htbl_le : (tblDataPrefix entries numC).length ≤ tblCap)
    {A : RmModArrs} {g h2 capV capE origVCap hpEnd eMax : ℕ}
    (hJn_le : (compactGraph (Wram.inducedGraph G M_1) numC N
      (fun x => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD x 0) H_rep).n ≤ capV)
    (hJm_le : (compactGraph (Wram.inducedGraph G M_1) numC N
      (fun x => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD x 0) H_rep).m ≤ capE) :
    let C_R := Wram.inducedGraph G M_1
    let embRList := embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n
    let gl := mkGlueLayoutOfCompModel hG hM_len hM_set hComp hNlt_a hH_simp hH_ge hH_le hH_fol hH_tbl htbl_le
    Assn.list g G.encode *
    rmFullH2WithOrigV h2 G (Wram.inducedOrigV G M_1) *
    Assn.adj A.noff A.nlist numC N *
    Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list (A.eSup + capE) (Wram.padList capE (Wram.inducedOrigE G M_1)) *
    rmModLoopPostStateMem A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax =
    liftGlueMem gl g (h2 + 2 + (G.m + G.m)) A.vOwner A.eSup (A.eSup + capE) A.eLocU A.eLocV
      A.noff A.portsData A.repN A.repPrivOff A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData *
    rmFullLiftGlueRest A h2 G C_R M_1 numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax := by
  intro C_R embRList gl
  wr_set embRfn := fun x => embRList.getD x 0
  wr_set J := compactGraph C_R numC N embRfn H_rep
  obtain ⟨hports, horigV, horigE, htbl⟩ :=
    mkGlueLayout_fns_eq hG hM_len hM_set hComp hNlt_a hH_simp hH_ge hH_le hH_fol hH_tbl htbl_le
  have hvo_len : (vOwnerPrefix C_R N H_rep numC).length = J.n := vOwnerPrefix_length C_R N H_rep numC
  have hes_len : (eSupPrefix C_R H_rep numC).length = J.m := by
    rw [eSupPrefix_length]; exact (compactGraph_m C_R numC N embRfn H_rep).symm
  have helu_len : (eLocUPrefix C_R H_rep numC).length = J.m := by
    rw [eLocUPrefix_length]; exact (compactGraph_m C_R numC N embRfn H_rep).symm
  have helv_len : (eLocVPrefix C_R H_rep numC).length = J.m := by
    rw [eLocVPrefix_length]; exact (compactGraph_m C_R numC N embRfn H_rep).symm
  have hoe_le : (Wram.inducedOrigE G M_1).length ≤ J.m := by
    have h1 : (Wram.inducedOrigE G M_1).length = C_R.m := by
      simp only [C_R, Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, Wram.inducedOrigE, List.length_map]
    rw [h1, compactGraph_m C_R numC N embRfn H_rep]
    exact base_le_glueEdgeOff C_R H_rep numC
  have hN_sp : Assn.adj A.noff A.nlist numC N =
      Assn.list A.noff (offsets numC N) * Assn.list A.nlist (targets numC N) := (adj_eq ..).symm
  have hE_sp := adj_origEFn_split_of_compModel gl G L numC rfl horigE A.eoff A.elist
  have hvo_sp := padList_split_exact (cap := capV) (xs := vOwnerPrefix C_R N H_rep numC) (by wr_omega) A.vOwner
  have hes_sp := padList_split_exact (cap := capE) (xs := eSupPrefix C_R H_rep numC) (by wr_omega) A.eSup
  have heo_sp := padList_split_mid (xs := Wram.inducedOrigE G M_1) (mid := J.m) (cap := capE) hoe_le hJm_le (A.eSup + capE)
  have helu_sp := padList_split_exact (cap := capE) (xs := eLocUPrefix C_R H_rep numC) (by wr_omega) A.eLocU
  have helv_sp := padList_split_exact (cap := capE) (xs := eLocVPrefix C_R H_rep numC) (by wr_omega) A.eLocV
  have htbl_sp := padList_split_exact (cap := tblCap) (xs := tblDataPrefix entries numC) htbl_le A.tblData
  rw [hvo_len] at hvo_sp
  rw [hes_len] at hes_sp
  rw [helu_len] at helu_sp
  rw [helv_len] at helv_sp
  have hp_adj := adj_portsFn_eq_of_compModel gl numC N embRfn rfl hports A.noff A.portsData
  have hov_adj := adj_origVFn_eq_of_compModel gl G L N numC rfl horigV A.origVOff A.origVData
  have ht_adj := adj_tblFn_eq_of_compModel gl entries numC rfl htbl A.tblOff A.tblData
  unfold rmFullH2WithOrigV rmModLoopPostStateMem liftGlueMem rmFullLiftGlueRest
  dsimp only [gl, mkGlueLayoutOfCompModel, C_R, embRList, embRfn, J] at hE_sp hp_adj hov_adj ht_adj ⊢
  rw [hN_sp, hE_sp, hvo_sp, hes_sp, heo_sp, helu_sp, helv_sp, htbl_sp]
  rw [← hp_adj, ← hov_adj, ← ht_adj]
  ac_rfl

structure RmFullLiftRunArgs where
  gl : GlueLayout
  A : RmModArrs
  X_J : List ℕ
  entries_J : List (ConcreteRow × RowWitness)
  a : ℕ
  d : ℕ
  eB : ℕ
  h2 : ℕ
  capE : ℕ
  hpEnd : ℕ
  tblJPtr : ℕ
  tblCap : ℕ
  szBuf : ℕ
  v1 : ℕ
  hp : ℕ
  r : ℕ

def RmFullLiftRunPre (w : ℕ) (x : RmFullLiftRunArgs) (g arrs : ℕ) : Prop :=
  let gl := x.gl; let A := x.A
  let K := x.a + x.d; let trCap := 1 + K + gl.CG.J.m; let jnCap := K * K
  let eCap := trCap + x.tblCap
  let workSz := liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K jnCap trCap jnCap eCap x.a gl.maxRepN x.tblCap
  gl.maxA = x.a ∧ gl.maxRepN = max x.a x.eB ∧ gl.wLocCap = x.tblCap ∧
  x.capE = gl.G.m + gl.G.n * (x.eB * x.eB) ∧
  arrs + 22 < 2 ^ w ∧ x.szBuf + 8 < 2 ^ w ∧
  A.stPtr + 4 < 2 ^ w ∧ x.hpEnd + 2 < 2 ^ w ∧ x.hp + 2 < 2 ^ w ∧
  x.v1 + x.tblCap + 1 + workSz + x.r < 2 ^ w ∧
  x.eB * x.eB < 2 ^ w ∧ gl.G.n * (x.eB * x.eB) < 2 ^ w ∧ 22 < 2 ^ w ∧
  ∃ hXJ_nd : x.X_J.Nodup,
    LiftFolioTablePre w gl x.X_J hXJ_nd x.entries_J K jnCap trCap jnCap eCap x.tblCap
      g x.tblJPtr (x.h2 + 2 + (gl.G.m + gl.G.m))
      A.vOwner A.eSup (A.eSup + x.capE) A.eLocU A.eLocV
      A.noff A.portsData A.repN A.repPrivOff
      A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData
      x.v1 (x.v1 + x.tblCap) (x.v1 + x.tblCap + 1)

def rmFullLiftRunSpec (w : ℕ) : Spec RmFullLiftRunArgs where
  pre := fun x args => ⨆ (g : ℕ) (arrs : ℕ),
    let gl := x.gl; let A := x.A
    let K := x.a + x.d; let trCap := 1 + K + gl.CG.J.m; let jnCap := K * K
    let eCap := trCap + x.tblCap
    let workSz := liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K jnCap trCap jnCap eCap x.a gl.maxRepN x.tblCap
    let szArgs : RmFullLiftSizesArgs := ⟨x.a, x.d, x.eB, gl.CG.J.n, gl.CG.J.m, gl.G.n, gl.c, x.tblCap, x.szBuf⟩
    ⌜args = [g, arrs, x.h2, x.a, x.eB, gl.c, gl.uList.length, x.tblCap, x.szBuf, x.v1, x.hp] ∧
      RmFullLiftRunPre w x g arrs⌝ *
    Assn.list arrs A.toList *
    (A.stPtr ↦ gl.CG.J.n) * (A.stPtr + 2 ↦ x.hpEnd) *
    (x.hpEnd ↦ x.tblJPtr) *
    (x.hp ↦ 0) * (x.hp + 1 ↦ 0) *
    Assn.list x.szBuf (rmFullLiftSizesList szArgs) *
    liftGlueMem gl g (x.h2 + 2 + (gl.G.m + gl.G.m))
      A.vOwner A.eSup (A.eSup + x.capE) A.eLocU A.eLocV
      A.noff A.portsData A.repN A.repPrivOff
      A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData *
    Assn.list x.tblJPtr (encodeFolioTable x.entries_J) *
    Assn.free x.v1 (x.tblCap + 1 + workSz + x.r) *
    $ ((liftFolioTableCost gl x.entries_J eCap + 250 : ℕ) : ℤ)
  post := fun x args vEnd => ⨆ (g : ℕ) (arrs : ℕ) (entries_G : List (ConcreteRow × RowWitness)),
    let gl := x.gl; let A := x.A
    let K := x.a + x.d; let trCap := 1 + K + gl.CG.J.m; let jnCap := K * K
    let eCap := trCap + x.tblCap
    let workSz := liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K jnCap trCap jnCap eCap x.a gl.maxRepN x.tblCap
    let szArgs : RmFullLiftSizesArgs := ⟨x.a, x.d, x.eB, gl.CG.J.n, gl.CG.J.m, gl.G.n, gl.c, x.tblCap, x.szBuf⟩
    ⌜args = [g, arrs, x.h2, x.a, x.eB, gl.c, gl.uList.length, x.tblCap, x.szBuf, x.v1, x.hp] ∧
      vEnd = x.v1 + x.tblCap + 1 + workSz ∧
      (encodeFolioTable entries_G).length ≤ x.tblCap ∧
      entries_G.map Prod.fst = x.entries_J.map Prod.fst ∧
      (∀ e ∈ entries_G, e.2.IsValid gl.G (x.X_J.map fun v => gl.uList.getD v 0) e.1)⌝ *
    Assn.list arrs A.toList *
    (A.stPtr ↦ gl.CG.J.n) * (A.stPtr + 2 ↦ x.hpEnd) *
    (x.hpEnd ↦ x.tblJPtr) *
    (x.hp ↦ x.v1) * (x.hp + 1 ↦ (encodeFolioTable entries_G).length) *
    Assn.list x.szBuf (rmFullLiftSizesList szArgs) *
    liftGlueMem gl g (x.h2 + 2 + (gl.G.m + gl.G.m))
      A.vOwner A.eSup (A.eSup + x.capE) A.eLocU A.eLocV
      A.noff A.portsData A.repN A.repPrivOff
      A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData *
    Assn.list x.tblJPtr (encodeFolioTable x.entries_J) *
    Assn.list x.v1 (encodeFolioTable entries_G) *
    Assn.block (x.v1 + (encodeFolioTable entries_G).length)
      (vEnd - (x.v1 + (encodeFolioTable entries_G).length)) *
    Assn.free vEnd x.r

private lemma liftGlueMem_split_g (gl : GlueLayout) (g uPtr vOwner eSup eOrig eLocU eLocV
    portsOff portsData repN repPrivOff origVOff origVData origEOff origEData tblOff tblData : ℕ) :
    liftGlueMem gl g uPtr vOwner eSup eOrig eLocU eLocV
      portsOff portsData repN repPrivOff origVOff origVData origEOff origEData tblOff tblData =
    (g ↦ gl.G.n) * (g + 1 ↦ gl.G.m) * Assn.list (g + 2) (edgeCells gl.G.edges) *
    (Assn.list uPtr gl.uList *
     Assn.list vOwner gl.vOwner * Assn.list eSup gl.eSup *
     Assn.list eOrig gl.eOrig * Assn.list eLocU gl.eLocU * Assn.list eLocV gl.eLocV *
     Assn.adj portsOff portsData gl.c gl.portsFn *
     Assn.list repN gl.repN * Assn.list repPrivOff gl.repPrivOff *
     Assn.adj origVOff origVData gl.c gl.origVFn *
     Assn.adj origEOff origEData gl.c gl.origEFn *
     Assn.adj tblOff tblData gl.c gl.tblFn) := by
  unfold liftGlueMem
  have hG : Assn.list g gl.G.encode =
      (g ↦ gl.G.n) * (g + 1 ↦ gl.G.m) * Assn.list (g + 2) (edgeCells gl.G.edges) := by
    simpa [Nat.add_assoc] using Wram.list_encode_eq g gl.G
  rw [hG]; simp only [mul_assoc]

theorem rmFullLiftRun_meets {w : ℕ} {prog : Program} {f liftP : ℕ}
    (hproc : prog.procs[f]? = some (rmFullLiftRunProg liftP))
    (hlift : Meets w prog liftP ((liftFolioTableSpec w).withCost fun x _ =>
      liftFolioTableCost x.1 x.2.2.1 x.2.2.2.2.2.2.2.1)) :
    Meets w prog f (rmFullLiftRunSpec w) := by
  sep_enter x with hpre
  rcases x with ⟨gl, A, X_J, entries_J, a, d, eB, h2, capE, hpEnd, tblJPtr, tblCap, szBuf, v1, hp, r⟩
  dsimp only [rmFullLiftRunSpec, RmFullLiftRunPre] at hpre ⊢
  rcases hpre with ⟨hmaxA, hmaxRepN, hwLocCap, hcapE_eq, harrsW, hszBufW, hstW, hhpEndW, hhpW,
    hv1W, heB2W, hneB2W, hw22, hliftPreEx⟩
  wr_set K0 := a + d
  wr_set tr0 := 1 + K0 + gl.CG.J.m
  wr_set jn0 := K0 * K0
  wr_set e0 := tr0 + tblCap
  wr_set mr0 := max a eB
  wr_set p10 := pieceP1BufSize a mr0 tr0 jn0
  wr_set p20 := pieceP2BufSize a mr0 tblCap
  wr_set szA0 := liftWorkA gl.CG.J.n gl.G.n gl.c
  wr_set workSz0 := liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K0 jn0 tr0 jn0 e0 a gl.maxRepN tblCap
  have hAlen : A.toList.length = 22 := A.toList_length
  have hszLen : (rmFullLiftSizesList ⟨a, d, eB, gl.CG.J.n, gl.CG.J.m, gl.G.n, gl.c, tblCap, szBuf⟩).length = 8 := rfl
  have hgW : g + gl.G.encode.length < 2 ^ w := hliftPreEx.choose_spec.2.2.2.2.2.1
  have hg2W : g + 2 < 2 ^ w := by have := graph_encode_length gl.G; wr_omega
  have huPtrW : h2 + 2 + (gl.G.m + gl.G.m) < 2 ^ w := by
    have := hliftPreEx.choose_spec.2.2.2.2.2.2.2.2.2.1; wr_omega
  have heOrigW : A.eSup + capE < 2 ^ w := by
    have := hliftPreEx.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  sep_apply (liftGlueMem_split_g gl g (h2 + 2 + (gl.G.m + gl.G.m))
    A.vOwner A.eSup (A.eSup + capE) A.eLocU A.eLocV
    A.noff A.portsData A.repN A.repPrivOff A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData)
  sep_step -- gN := mem[g]
  sep_step -- gM := mem[g + 1]
  sep_apply (liftGlueMem_split_g gl g (h2 + 2 + (gl.G.m + gl.G.m))
    A.vOwner A.eSup (A.eSup + capE) A.eLocU A.eLocV
    A.noff A.portsData A.repN A.repPrivOff A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData).symm
  sep_step -- stPtr
  have hst_eq : stPtr = A.stPtr := by rw [hstPtr]; simp [RmModArrs.toList]
  subst hst_eq
  sep_step -- jN
  sep_step -- hpEnd
  sep_step -- tblJPtr
  sep_step -- uPtr
  have huPtr_eq : uPtr = h2 + 2 + (gl.G.m + gl.G.m) := by wr_omega
  subst huPtr_eq
  sep_step -- vOwner
  have hvO : vOwner = A.vOwner := by rw [hvOwner]; simp [RmModArrs.toList]
  subst hvO
  sep_step -- eSup
  have heS : eSup = A.eSup := by rw [heSup]; simp [RmModArrs.toList]
  subst heS
  sep_step -- eOrig
  have heO : eOrig = A.eSup + capE := by rw [heOrig, hcapE_eq, hgN, hgM]; wr_omega
  subst heO
  sep_step -- eLocU
  have heLU : eLocU = A.eLocU := by rw [heLocU]; simp [RmModArrs.toList]
  subst heLU
  sep_step -- eLocV
  have heLV : eLocV = A.eLocV := by rw [heLocV]; simp [RmModArrs.toList]
  subst heLV
  sep_step -- portsOff
  have hpO : portsOff = A.noff := by rw [hportsOff]; simp [RmModArrs.toList]
  subst hpO
  sep_step -- portsData
  have hpD : portsData = A.portsData := by rw [hportsData]; simp [RmModArrs.toList]
  subst hpD
  sep_step -- repN
  have hrN : repN = A.repN := by rw [hrepN]; simp [RmModArrs.toList]
  subst hrN
  sep_step -- repPrivOff
  have hrPO : repPrivOff = A.repPrivOff := by rw [hrepPrivOff]; simp [RmModArrs.toList]
  subst hrPO
  sep_step -- origVOff
  have hoVO : origVOff = A.origVOff := by rw [horigVOff]; simp [RmModArrs.toList]
  subst hoVO
  sep_step -- origVData
  have hoVD : origVData = A.origVData := by rw [horigVData]; simp [RmModArrs.toList]
  subst hoVD
  sep_step -- origEOff
  have hoEO : origEOff = A.eoff := by rw [horigEOff]; simp [RmModArrs.toList]
  subst hoEO
  sep_step -- origEData
  have hoED : origEData = A.elist := by rw [horigEData]; simp [RmModArrs.toList]
  subst hoED
  sep_step -- tblOff
  have htO : tblOff = A.tblOff := by rw [htblOff]; simp [RmModArrs.toList]
  subst htO
  sep_step -- tblData
  have htD : tblData = A.tblData := by rw [htblData]; simp [RmModArrs.toList]
  subst htD
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have htr_e : trCap = tr0 := by rw [htrCap]; rfl
  have hjn_e : jnCap = jn0 := by rw [hjnCap]; rfl
  have heC_e : eCap = e0 := by rw [heCap]; rfl
  have hmr_e : maxRepN = gl.maxRepN := by rw [hmaxRepN_1, hmaxRepN]; rfl
  have hp1_e : p1Sz = pieceP1BufSize gl.maxA gl.maxRepN tr0 jn0 := by
    rw [hp1Sz, hmaxA, hmaxRepN]; rfl
  have hp2_e : p2Sz = pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap := by
    rw [hp2Sz, hmaxA, hmaxRepN, hwLocCap]; rfl
  have hszA_e : szA = szA0 := by rw [hszA]; rfl
  have hwk_e : workSz = workSz0 := by
    rw [hworkSz]; dsimp only [rmFullLiftSizesList, workSz0]; rw [hmaxRepN]; rfl
  subst htr_e hjn_e heC_e hmr_e hp1_e hp2_e hszA_e hwk_e
  sep_step -- tblOutPtr := v1
  sep_step -- inPosCell := tblOutPtr + tblCap
  sep_step -- workBuf := inPosCell + 1
  have hfree_sp : Assn.free v1 (tblCap + 1 + workSz0 + r) =
      Assn.free v1 tblCap * Assn.free (v1 + tblCap) 1 *
      Assn.free (v1 + tblCap + 1) workSz0 * Assn.free (v1 + tblCap + 1 + workSz0) r := by
    rw [show tblCap + 1 + workSz0 + r = tblCap + (1 + (workSz0 + r)) by wr_omega,
      free_split_fl, free_split_fl, free_split_fl, Nat.add_assoc, Nat.add_assoc]
    simp only [mul_assoc, Nat.add_assoc]
  sep_apply hfree_sp
  sep_apply (show Assn.free v1 tblCap ≤ Assn.block v1 tblCap from Assn.list_le_block List.length_replicate)
  sep_apply (show Assn.free (v1 + tblCap) 1 ≤ Assn.block (v1 + tblCap) 1 from Assn.list_le_block List.length_replicate)
  sep_apply (show Assn.free (v1 + tblCap + 1) workSz0 ≤
      Assn.block (v1 + tblCap + 1) (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K0 jn0 tr0 jn0 e0 gl.maxA gl.maxRepN gl.wLocCap) by
    rw [hmaxA, hwLocCap]; exact Assn.list_le_block List.length_replicate)
  have hlift_args_eq : gl.maxA = a ∧ gl.wLocCap = tblCap := ⟨hmaxA, hwLocCap⟩
  sep_step from (gl, X_J, entries_J, K0, jn0, tr0, jn0, e0, tblCap)
    with houtEnd_eq henc_le hrows_eq hvalG -- outEnd := liftP(...)
  sep_apply (show Assn.block (v1 + tblCap + 1) (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K0 jn0 tr0 jn0 e0 gl.maxA gl.maxRepN gl.wLocCap) =
      Assn.block (v1 + tblCap + 1) workSz0 by rw [hmaxA, hwLocCap])
  sep_step -- mem[hp] := tblOutPtr
  sep_step -- mem[hp + 1] := outEnd - tblOutPtr
  have hsub_len : outEnd - v1 = (encodeFolioTable entries_G).length := by wr_omega
  sep_apply (congrArg (fun v => (hp + 1 ↦ v)) hsub_len)
  have hblk_end :
      Assn.block (v1 + (encodeFolioTable entries_G).length) (tblCap - (encodeFolioTable entries_G).length) *
      Assn.block (v1 + tblCap) 1 *
      Assn.block (v1 + tblCap + 1) workSz0 =
      Assn.block (v1 + (encodeFolioTable entries_G).length)
        (v1 + tblCap + 1 + workSz0 - (v1 + (encodeFolioTable entries_G).length)) := by
    rw [block_merge_fl (by wr_omega), block_merge_fl (by wr_omega)]
    congr 1; wr_omega
  sep_apply hblk_end
  sep_step -- return workBuf + workSz

def rmFullLiftWrapSpace (gl : GlueLayout) (a d tblCap : ℕ) : ℕ :=
  let K := a + d; let trCap := 1 + K + gl.CG.J.m; let jnCap := K * K; let eCap := trCap + tblCap
  8 + tblCap + 1 + liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K jnCap trCap jnCap eCap a gl.maxRepN tblCap

def rmFullLiftWrapCost (gl : GlueLayout) (entries_J : List (ConcreteRow × RowWitness))
    (a d tblCap : ℕ) : ℕ :=
  let eCap := 1 + (a + d) + gl.CG.J.m + tblCap
  liftFolioTableCost gl entries_J eCap + 720

structure RmFullLiftWrapArgs where
  gl : GlueLayout
  A : RmModArrs
  X_J : List ℕ
  entries_J : List (ConcreteRow × RowWitness)
  a : ℕ
  d : ℕ
  eB : ℕ
  h2 : ℕ
  capE : ℕ
  hpEnd : ℕ
  tblJPtr : ℕ
  tblCap : ℕ
  v1 : ℕ
  hp : ℕ
  r : ℕ

def rmFullLiftWrapSpec (w : ℕ) : Spec RmFullLiftWrapArgs where
  pre := fun x args => ⨆ (g : ℕ) (arrs : ℕ),
    let gl := x.gl; let A := x.A
    let K := x.a + x.d; let trCap := 1 + K + gl.CG.J.m; let jnCap := K * K
    let eCap := trCap + x.tblCap
    let workSz := liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K jnCap trCap jnCap eCap x.a gl.maxRepN x.tblCap
    ⌜args = [g, arrs, x.h2, x.a, x.d, x.eB, gl.c, gl.uList.length, x.tblCap, x.v1, x.hp] ∧
      workSz + 8 < 2 ^ w ∧
      RmFullLiftRunPre w ⟨gl, A, x.X_J, x.entries_J, x.a, x.d, x.eB, x.h2, x.capE,
        x.hpEnd, x.tblJPtr, x.tblCap, x.v1, x.v1 + 8, x.hp, x.r⟩ g arrs⌝ *
    Assn.list arrs A.toList *
    (A.stPtr ↦ gl.CG.J.n) * (A.stPtr + 1 ↦ gl.CG.J.m) * (A.stPtr + 2 ↦ x.hpEnd) *
    (x.hpEnd ↦ x.tblJPtr) *
    (x.hp ↦ 0) * (x.hp + 1 ↦ 0) *
    liftGlueMem gl g (x.h2 + 2 + (gl.G.m + gl.G.m))
      A.vOwner A.eSup (A.eSup + x.capE) A.eLocU A.eLocV
      A.noff A.portsData A.repN A.repPrivOff
      A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData *
    Assn.list x.tblJPtr (encodeFolioTable x.entries_J) *
    Assn.free x.v1 (rmFullLiftWrapSpace gl x.a x.d x.tblCap + x.r) *
    $ ((rmFullLiftWrapCost gl x.entries_J x.a x.d x.tblCap : ℕ) : ℤ)
  post := fun x args vEnd => ⨆ (g : ℕ) (arrs : ℕ) (entries_G : List (ConcreteRow × RowWitness)),
    let gl := x.gl; let A := x.A
    ⌜args = [g, arrs, x.h2, x.a, x.d, x.eB, gl.c, gl.uList.length, x.tblCap, x.v1, x.hp] ∧
      vEnd = x.v1 + rmFullLiftWrapSpace gl x.a x.d x.tblCap ∧
      (encodeFolioTable entries_G).length ≤ x.tblCap ∧
      entries_G.map Prod.fst = x.entries_J.map Prod.fst ∧
      (∀ e ∈ entries_G, e.2.IsValid gl.G (x.X_J.map fun v => gl.uList.getD v 0) e.1)⌝ *
    Assn.list arrs A.toList *
    (A.stPtr ↦ gl.CG.J.n) * (A.stPtr + 1 ↦ gl.CG.J.m) * (A.stPtr + 2 ↦ x.hpEnd) *
    (x.hpEnd ↦ x.tblJPtr) *
    (x.hp ↦ x.v1 + 8) * (x.hp + 1 ↦ (encodeFolioTable entries_G).length) *
    liftGlueMem gl g (x.h2 + 2 + (gl.G.m + gl.G.m))
      A.vOwner A.eSup (A.eSup + x.capE) A.eLocU A.eLocV
      A.noff A.portsData A.repN A.repPrivOff
      A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData *
    Assn.list x.tblJPtr (encodeFolioTable x.entries_J) *
    Assn.block x.v1 8 *
    Assn.list (x.v1 + 8) (encodeFolioTable entries_G) *
    Assn.block (x.v1 + 8 + (encodeFolioTable entries_G).length)
      (vEnd - (x.v1 + 8 + (encodeFolioTable entries_G).length)) *
    Assn.free vEnd x.r

theorem rmFullLiftWrap_meets {w : ℕ} {prog : Program} {f sizesP liftRunP : ℕ}
    (hproc : prog.procs[f]? = some (rmFullLiftWrapProg sizesP liftRunP))
    (hsizes : Meets w prog sizesP ((rmFullLiftSizesSpec w).withCost fun _ _ => 360))
    (hrun : Meets w prog liftRunP (rmFullLiftRunSpec w)) :
    Meets w prog f (rmFullLiftWrapSpec w) := by
  sep_enter x with hworkW hrunPre
  rcases x with ⟨gl, A, X_J, entries_J, a, d, eB, h2, capE, hpEnd, tblJPtr, tblCap, v1, hp, r⟩
  dsimp only [rmFullLiftWrapSpec] at hworkW hrunPre ⊢
  have hrunPre_copy := hrunPre
  dsimp only [RmFullLiftRunPre] at hrunPre
  rcases hrunPre with ⟨_hmaxA, hmaxRepN, _hwLocCap, _hcapE, harrsW, hv1_8W, hstW, _hhpEndW, _hhpW,
    hv1EndW, _heB2W, _hneB2W, hw22, hliftPreEx⟩
  have hAlen : A.toList.length = 22 := A.toList_length
  have hgW : g + gl.G.encode.length < 2 ^ w := hliftPreEx.choose_spec.2.2.2.2.2.1
  have hg2W : g + 2 < 2 ^ w := by have := graph_encode_length gl.G; wr_omega
  wr_set K0 := a + d
  wr_set tr0 := 1 + K0 + gl.CG.J.m
  wr_set jn0 := K0 * K0
  wr_set e0 := tr0 + tblCap
  wr_set workSz0 := liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K0 jn0 tr0 jn0 e0 a gl.maxRepN tblCap
  have hsp_eq : rmFullLiftWrapSpace gl a d tblCap + r = 8 + (tblCap + 1 + workSz0 + r) := by
    unfold rmFullLiftWrapSpace; dsimp only [workSz0, e0, jn0, tr0, K0]; wr_omega
  sep_apply (congrArg (Assn.free v1) hsp_eq)
  sep_apply free_split_fl v1 8 (tblCap + 1 + workSz0 + r)
  sep_apply (liftGlueMem_split_g gl g (h2 + 2 + (gl.G.m + gl.G.m))
    A.vOwner A.eSup (A.eSup + capE) A.eLocU A.eLocV
    A.noff A.portsData A.repN A.repPrivOff A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData)
  sep_step -- gN := mem[g]
  sep_apply (liftGlueMem_split_g gl g (h2 + 2 + (gl.G.m + gl.G.m))
    A.vOwner A.eSup (A.eSup + capE) A.eLocU A.eLocV
    A.noff A.portsData A.repN A.repPrivOff A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData).symm
  sep_step -- stPtr := mem[arrs + 10]
  have hst_eq : stPtr = A.stPtr := by rw [hstPtr]; simp [RmModArrs.toList]
  subst hst_eq
  sep_step -- jN
  sep_step -- jM
  have hwork_mr : liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K0 jn0 tr0 jn0 e0 a (max a eB) tblCap + 8 < 2 ^ w := by
    rw [← hmaxRepN]; exact hworkW
  sep_step from (⟨a, d, eB, gl.CG.J.n, gl.CG.J.m, gl.G.n, gl.c, tblCap, v1⟩ : RmFullLiftSizesArgs) -- x := sizesP(...)
  sep_step from (⟨gl, A, X_J, entries_J, a, d, eB, h2, capE, hpEnd, tblJPtr, tblCap, v1, v1 + 8, hp, r⟩ :
      RmFullLiftRunArgs) with henc_le hrows_eq hvalG -- vEnd := liftRunP(...)
  sep_apply (Assn.list_le_block (a := v1) (n := 8)
    (l := rmFullLiftSizesList ⟨a, d, eB, gl.CG.J.n, gl.CG.J.m, gl.G.n, gl.c, tblCap, v1⟩) rfl)
  have hvEnd_wrap : vEnd = v1 + rmFullLiftWrapSpace gl a d tblCap := by
    rw [hvEnd]; unfold rmFullLiftWrapSpace; dsimp only [workSz0, K0, tr0, jn0, e0]; wr_omega
  sep_step -- return vEnd
  · unfold rmFullLiftWrapCost; push_cast; wr_omega

end MinorDecomp
