module

public import MinorDecomp.Wall.FlatTransAlgoMain
public import MinorDecomp.Wall.StripCutsAlgoEmit
public import MinorDecomp.Wall.StripCutsAlgoScan
public import MinorDecomp.Wall.StripCutsTrim
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Top-level Word-RAM programs for Lemma 10.6 (`lem:strip-cuts`)

This file implements and verifies the two deterministic Word-RAM procedures of **Lemma 10.6**
(`\label{lem:strip-cuts}`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. `stripCutsSingle` (single-family case with proper society specified additional paths):
   - Calls `findFlatTransaction` with `w' = (8p^3 + 1) * n` to obtain deletions `Z`
     (`|Z| < 8p^3`) and `w'` isolated flat paths `Qall_orig` with boundaries `(Xall, Yall)`.
   - Builds incidence arrays `(o, nb)` once and marks all specified additional path vertices in
     `M_G`.
   - Calls `stripScanGuardBlocks` on all `8p^3 + 1` consecutive `n`-path blocks of `Qall_orig`,
     then calls `stripGuardScan` (`MinorDecomp/Wall/StripCutsAlgoScan.lean`) to pick a block
     avoiding all guards (existence guaranteed by `sc_single_blocks_exist_guard_free`).
   - Extracts the winning `n`-path transaction `Q_orig` into `qOut` and calls
     `stripEmitDrawnSubstrip` (`Disk`) to produce `flatBlockHitOut` containing the drawn ordinary
     disk rendition of the strip lifted back to `S.graph`.
2. `stripCutsTwo` (two-family case):
   - Calls `findFlatTransaction` on `P₁` and `P₂` with `w' = (16p^3 + 1) * n + 16p^3` to obtain
     `(Z₁, Q1a_orig, X1a, Y1a)` and `(Z₂, Q2a_orig, X2a, Y2a)`.
   - Pools `Z := Z₁ ∪ Z₂` into `mzOut` via `flatUnionMaskProc` (`|Z| ≤ 16p^3 ≤ lemma106A p`).
   - Selects `n` surviving original paths avoiding `Z` from each family via `flatSelectSurvivingTx`
     (correctness via `sc_surviving_paths_substrip`), builds incidence arrays once, and emits both
     drawn vortex-free disk renditions via `stripEmitDrawnSubstrip`.
   - Proves pairwise vertex-disjointness of the two strip subgraphs via `disjoint_stripSubgraphs`.

Both procedures are parameterized uniformly over all `p ≥ 5, n ≥ 2` in a single deterministic
linkable `Module String` (`stripCutsMod diskMod diskEntry`) with explicit computable factor
`stripCutsFactor C_disk p := (10000 * C_disk + 20000000) * (p ^ 3 + 1)` governing BOTH time and
space (via a single bump-allocator heap pointer `curHp`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-! ## 0. Shared factor, computability, and separation-logic helpers -/

/-- Unified computable `p`-dependent factor governing BOTH time and bump-allocated space of
`stripCutsSingle` and `stripCutsTwo` for every `p ≥ 5, n ≥ 2`. -/
def stripCutsFactor (C_disk : ℕ) (p : ℕ) : ℕ :=
  (16 * C_disk + 1000000) * (p ^ 3 + 1)

theorem stripCutsFactor_computable (C_disk : ℕ) : Computable (stripCutsFactor C_disk) := by
  have hp3 : Primrec (fun p : ℕ => p ^ 3) := by
    have h1 : Primrec (fun p : ℕ => p * p) := Primrec.nat_mul.comp Primrec.id Primrec.id
    have h2 : Primrec (fun p : ℕ => p * p * p) := Primrec.nat_mul.comp h1 Primrec.id
    have heq : (fun p : ℕ => p ^ 3) = (fun p : ℕ => p * p * p) := by
      funext p; simp [pow_succ]
    rw [heq]; exact h2
  have h : Primrec (stripCutsFactor C_disk) :=
    Primrec.nat_mul.comp (Primrec.const (16 * C_disk + 1000000))
      (Primrec.nat_add.comp hp3 (Primrec.const 1))
  exact h.to_comp

lemma sc_free_split (a n m : ℕ) :
    Assn.free a (n + m) = Assn.free a n * Assn.free (a + n) m := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

lemma sc_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block List.length_replicate

lemma sc_graph_encode_len (G : Graph) : G.encode.length = 2 + (G.m + G.m) := by
  have hflat : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun p => [p.1, p.2]).length = ps.length + ps.length := by
    intro ps; induction ps with
    | nil => simp
    | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; wr_omega
  unfold Graph.encode Graph.m encPairs
  simp only [List.length_cons, hflat]; wr_omega

lemma sc_flatTransWorkSpace_eq (n m sLen pw txLen r0Len p : ℕ) :
    flatTransWorkSpace n m sLen pw txLen r0Len p =
      75 * n + 38 * m + 2 * sLen + 8 * pw + txLen + 2 * r0Len + 194 * p ^ 3 + 51 := by
  simp only [flatTransWorkSpace, flatJumpElimSpace, flatPrepSpace, flatForestPassSpace,
    flatPass3Space, flatBlockScratchSpace, flatBlockMasksSpace, flatIsoCheckSpace]
  wr_omega

/-- Extract the boundary lengths and boundary society vertex lists `(XQ, YQ)` from
`flatBlockHitOut`, absorbing the remaining scratch cells into `Assn.gc`. -/
lemma flatBlockHitOut_to_banks_gc (outBuf newHp : ℕ) (S : Society) (Z : Finset ℕ)
    (Q : Transaction) (XQ YQ : List ℕ) :
    flatBlockHitOut outBuf newHp S Z Q XQ YQ ≤
      (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) *
      Assn.list (outBuf + 8) XQ * Assn.list (outBuf + 8 + S.sites.length) YQ * Assn.gc := by
  unfold flatBlockHitOut
  refine iSup_le fun M_V => iSup_le fun M_E => iSup_le fun R_st => iSup_le fun rPtr => ?_
  simp only [mul_assoc]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.pure_le_one _) le_rfl) ?_
  rw [one_mul]
  let rest : Assn :=
    (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ (subOrigV S.graph.n (markPred M_V)).length) *
    (outBuf + 4 ↦ (maskOrigE S.graph M_E).length) *
    (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ R_st.encode.length) * (outBuf + 7 ↦ newHp) *
    Assn.block (outBuf + 8 + XQ.length) (S.sites.length - XQ.length) *
    Assn.block (outBuf + 8 + S.sites.length + YQ.length) (S.sites.length - YQ.length) *
    Assn.list (outBuf + 8 + 2 * S.sites.length) M_V *
    Assn.list (outBuf + 8 + 2 * S.sites.length + S.graph.n) M_E *
    Assn.list (outBuf + 8 + 2 * S.sites.length + S.graph.n + S.graph.m)
      (subOrigV S.graph.n (markPred M_V)) *
    Assn.block (outBuf + 8 + 2 * S.sites.length + S.graph.n + S.graph.m +
        (subOrigV S.graph.n (markPred M_V)).length)
      (S.graph.n - (subOrigV S.graph.n (markPred M_V)).length) *
    Assn.list (outBuf + 8 + 2 * S.sites.length + 2 * S.graph.n + S.graph.m)
      (maskOrigE S.graph M_E) *
    Assn.block (outBuf + 8 + 2 * S.sites.length + 2 * S.graph.n + S.graph.m +
        (maskOrigE S.graph M_E).length)
      (S.graph.m - (maskOrigE S.graph M_E).length) *
    Assn.list rPtr R_st.encode
  have hnd : rest.NoDebt := by
    dsimp only [rest]
    repeat (first | apply Assn.NoDebt.mul | exact Assn.noDebt_pointsTo _ _ | exact Assn.noDebt_list _ _ | exact Assn.noDebt_block _ _)
  have hperm :
      (outBuf ↦ XQ.length) * ((outBuf + 1 ↦ YQ.length) * ((outBuf + 2 ↦ 1) *
      ((outBuf + 3 ↦ (subOrigV S.graph.n (markPred M_V)).length) *
      ((outBuf + 4 ↦ (maskOrigE S.graph M_E).length) *
      ((outBuf + 5 ↦ rPtr) * ((outBuf + 6 ↦ R_st.encode.length) * ((outBuf + 7 ↦ newHp) *
      (Assn.list (outBuf + 8) XQ * (Assn.block (outBuf + 8 + XQ.length) (S.sites.length - XQ.length) *
      (Assn.list (outBuf + 8 + S.sites.length) YQ *
      (Assn.block (outBuf + 8 + S.sites.length + YQ.length) (S.sites.length - YQ.length) *
      (Assn.list (outBuf + 8 + 2 * S.sites.length) M_V *
      (Assn.list (outBuf + 8 + 2 * S.sites.length + S.graph.n) M_E *
      (Assn.list (outBuf + 8 + 2 * S.sites.length + S.graph.n + S.graph.m)
        (subOrigV S.graph.n (markPred M_V)) *
      (Assn.block (outBuf + 8 + 2 * S.sites.length + S.graph.n + S.graph.m +
          (subOrigV S.graph.n (markPred M_V)).length)
        (S.graph.n - (subOrigV S.graph.n (markPred M_V)).length) *
      (Assn.list (outBuf + 8 + 2 * S.sites.length + 2 * S.graph.n + S.graph.m)
        (maskOrigE S.graph M_E) *
      (Assn.block (outBuf + 8 + 2 * S.sites.length + 2 * S.graph.n + S.graph.m +
          (maskOrigE S.graph M_E).length)
        (S.graph.m - (maskOrigE S.graph M_E).length) *
      Assn.list rPtr R_st.encode))))))))))))))))) =
      (outBuf ↦ XQ.length) * ((outBuf + 1 ↦ YQ.length) *
      (Assn.list (outBuf + 8) XQ * (Assn.list (outBuf + 8 + S.sites.length) YQ * rest))) := by
    dsimp only [rest]; ac_rfl
  rw [hperm]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
    (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hnd.le_gc)))

lemma sc_tx_paths_le_encode (P : Transaction) : P.paths.length ≤ P.encode.length := by
  have h1 : ∀ ps : List Path, ps.length ≤ (ps.flatMap Path.encode).length := by
    intro ps; induction ps with
    | nil => simp
    | cons q t ih =>
      have hq : 1 ≤ q.encode.length := by simp [Path.encode, encList]
      simp only [List.length_cons, List.flatMap_cons, List.length_append]; wr_omega
  simp only [Transaction.encode, List.length_cons]
  have := h1 P.paths; wr_omega

lemma sc_p3_pos {p : ℕ} (hp : 5 ≤ p) : 125 ≤ p ^ 3 := by
  have h : p ^ 3 = p * p * p := by simp [pow_succ]
  rw [h]
  calc 125 = 5 * 5 * 5 := rfl
    _ ≤ p * p * p := Nat.mul_le_mul (Nat.mul_le_mul hp hp) hp

lemma sc_markSet_filter_eq {n : ℕ} {M : List ℕ} (hM : M.length = n) :
    Wram.markSet M = (((Finset.range n).filter fun v => M.getD v 0 ≠ 0 : Finset ℕ) : Set ℕ) := by
  ext v
  simp only [Wram.markSet, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, hM]

/-! ## 1. `stripCutsSingle` (Lemma 10.6, single-family case with guards) -/

/-- Internal workspace size carved from `curHp` by `stripCutsSingle`. -/
def stripSingleWorkSpace (n m sLen pw txLen r0Len p : ℕ) : ℕ :=
  txLen + flatBlockOutSpace n m sLen + flatTransWorkSpace n m sLen pw txLen r0Len p +
    (n + 1 + 4 * m) + n + (8 * p ^ 3 + 1) + stripScanOutSpace n m sLen +
    stripExtractSpace n m + flatDrawStripSocSpace n m sLen sLen + 4

/-- Input size of `stripCutsSingle`: `S.graph.n + S.graph.m + S.sites.length + P.encode.length + |C_0| + guards.encode.length + 1`. -/
def stripSingleInputSize (S : Society) (P : Transaction) (r0Len : ℕ) (guards : Transaction) : ℕ :=
  S.graph.n + S.graph.m + S.sites.length + P.encode.length + r0Len + guards.encode.length + 1

/-- Top-level deterministic Word-RAM procedure for Lemma 10.6 (single-family case with guards).
Carves all internal scratch and disk heap from the single bump-allocator `curHp`.
Writes `M_Z` to `mzOut`, `Q_orig.encode` to `qOut`, and `flatBlockHitOut` (holding `XQ, YQ, M_V,
M_E, origV, origE`, and the drawn ordinary disk rendition) to `outBuf`. Returns `newHp`. -/
wram_def stripCutsSingle (findFlatP incBuildP markAllVertsP scanBlocksP guardScanP extractTxP emitDrawnP : ℕ)
    (g, sp, sLen, xp, xLen, yp, yLen, tx, txLen, r0Ptr, r0Len, mCI0, gd, pParam, nTarget,
      mzOut, qOut, outBuf, curHp) {
  n := mem[g]
  m := mem[g + 1]
  pw := mem[tx]
  p3 := pParam * pParam * pParam
  zCnt := 8 * p3
  wPrime := (zCnt + 1) * nTarget
  qallBuf := curHp
  outAll := qallBuf + txLen
  ftWs := outAll + 8 + 2 * sLen + 2 * n + 2 * m
  incBuf := ftWs + 75 * n + 38 * m + 2 * sLen + 8 * pw + txLen + 2 * r0Len + 194 * p3 + 51
  mG := incBuf + n + 1 + 4 * m
  blkHit := mG + n
  scrOut := blkHit + zCnt + 1
  extWs := scrOut + 2 * sLen + 2 + n + m
  drawWs := extWs + 8 * n + 3 * m + 10
  hdr := drawWs + n + 4 * m + 2 * sLen + 5
  hp0 := hdr + 4
  hp1 := findFlatP(g, sp, sLen, xp, xLen, yp, yLen, tx, txLen, r0Ptr, r0Len, mCI0, pParam, wPrime,
    mzOut, qallBuf, outAll, ftWs, hp0)
  unused := incBuildP(g, incBuf)
  unused := markAllVertsP(gd, mG, hdr)
  xallLen := mem[outAll]
  yallLen := mem[outAll + 1]
  xallPtr := outAll + 8
  yallPtr := xallPtr + sLen
  unused := scanBlocksP(g, incBuf, incBuf + n + 1, sLen, xallPtr, xallLen, yallPtr, yallLen,
    qallBuf, mzOut, mG, blkHit, nTarget, zCnt, scrOut, extWs)
  winB := guardScanP(blkHit, zCnt + 1)
  winLo := winB * nTarget
  winHi := winLo + nTarget
  unused := extractTxP(qallBuf, winLo, winHi, qOut, hdr)
  newHp := emitDrawnP(g, incBuf, incBuf + n + 1, sLen, xallPtr, xallLen, yallPtr, yallLen,
    qallBuf, winLo, winHi, mzOut, outBuf, extWs, drawWs, hp1)
  return newHp
}

/-- Ghost input bundle for `stripCutsSingle`. -/
structure StripCutsSingleInput where
  S : Society
  R : Rendition
  T : TracedMap S R
  hR : R.IsRendition S
  arcChoice : Fin R.cells.length → Bool
  p : ℕ
  nTarget : ℕ
  C : Fin (lemma106L p) → Cycle
  hN : T.IsNest hR C
  P : Transaction
  X : List ℕ
  Y : List ℕ
  D : OrthTransData T hR arcChoice (by simp [lemma106L]) hN P X Y P.paths.length
  guards : Transaction
  M_CI0 : List ℕ
  rem : ℕ

/-- Bundled graph-theoretic preconditions of `stripCutsSingle` (exact hypotheses of
`lemma_10_6_single` plus the `M_CI0` mask representation). -/
structure StripCutsSinglePre (x : StripCutsSingleInput) : Prop where
  holds :
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    x.S.IsValid ∧ x.R.IsCylindrical ∧
    5 ≤ x.p ∧ 2 ≤ x.nTarget ∧
    IsOrthogonalPlanarTransaction x.T x.hR x.arcChoice (by simp [lemma106L]) x.hN x.P x.X x.Y ∧
    lemma106A x.p * x.nTarget ≤ x.P.paths.length ∧
    (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
    (∀ g ∈ x.guards.paths,
      g.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m} ∧
      g.first ∈ x.S.sites ∧ g.last ∈ x.S.sites ∧ ∀ v ∈ g.inner, v ∉ x.S.sites) ∧
    (∀ i j : Fin x.guards.paths.length, i ≠ j →
      ∀ v ∈ x.guards.paths[i].verts, v ∉ x.guards.paths[j].verts) ∧
    (∀ g ∈ x.guards.paths, ∀ q ∈ x.P.paths, Disjoint {v | v ∈ g.verts} {v | v ∈ q.verts}) ∧
    (∀ g ∈ x.guards.paths, g.first ∉ x.X ∧ g.first ∉ x.Y ∧ g.last ∉ x.X ∧ g.last ∉ x.Y) ∧
    x.M_CI0.length = x.S.graph.n ∧
    (∀ v < x.S.graph.n, x.M_CI0.getD v 0 ≠ 0 ↔ v ∈ CI0.verts)

/-- Direct word-size fit conditions for `stripCutsSingle` (no `wordSize` constant). -/
structure StripCutsSingleFit (w : ℕ) (C : ℕ → ℕ) (x : StripCutsSingleInput)
    (g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp : ℕ) : Prop where
  holds :
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let r0Len := (x.C r0).verts.length
    let inSz := stripSingleInputSize x.S x.P r0Len x.guards
    g + x.S.graph.encode.length < 2 ^ w ∧
    sp + sLen < 2 ^ w ∧ xp + x.X.length < 2 ^ w ∧ yp + x.Y.length < 2 ^ w ∧
    tx + x.P.encode.length < 2 ^ w ∧ r0Ptr + r0Len < 2 ^ w ∧
    mci + n < 2 ^ w ∧ gd + x.guards.encode.length < 2 ^ w ∧
    mzOut + n < 2 ^ w ∧ qOut + x.P.encode.length < 2 ^ w ∧
    outBuf + flatBlockOutSpace n m sLen < 2 ^ w ∧
    curHp + C x.p * inSz + x.rem < 2 ^ w ∧
    x.P.paths.length + 1 < 2 ^ w ∧ 3 < 2 ^ w

/-- Bundled postcondition of `stripCutsSingle`: the conclusion of `lemma_10_6_single`, with the
boundaries trimmed to the outer paths (`StripBanksTrimmed`). Each path of `Q_orig` is a path of `S`
whose vertices are not in `Z`. The drawn vortex-free disk rendition is held in `flatBlockHitOut`. -/
structure StripCutsSinglePost (x : StripCutsSingleInput) (M_Z : List ℕ) (Q_orig : Transaction)
    (XQ YQ : List ℕ) : Prop where
  holds :
    let r_pen : Fin (lemma106L x.p) := ⟨x.p + 17, by simp [lemma106L]⟩
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety x.S Z
    let Q := canonicalLiftTx x.S.graph Z Q_orig
    M_Z.length = x.S.graph.n ∧
    Wram.markSet M_Z = (Z : Set ℕ) ∧
    Z.card ≤ lemma106A x.p ∧
    (∀ z ∈ Z, z ∉ x.S.sites ∧ z ∉ (x.C r_pen).verts ∧
      z ∉ (x.T.outerSubgraph x.arcChoice
        (x.T.fullTrace x.hR (x.hN.grounded r_pen) (x.hN.avoids_center r_pen))).verts) ∧
    Q_orig.paths.length = x.nTarget ∧
    Q_orig.encode.length ≤ x.P.encode.length ∧
    (∀ q ∈ Q_orig.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < x.S.graph.n ∧ v ∉ Z) ∧
      (∀ e ∈ q.edges, e < x.S.graph.m) ∧
      q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m}) ∧
    Q.paths.length = x.nTarget ∧
    (∀ q ∈ Q.paths, ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
    XQ.Sublist x.X ∧ YQ.Sublist x.Y ∧
    StripBanksTrimmed x.S.graph Z Q XQ YQ x.nTarget ∧
    IsPlanarWithSegments SZ Q XQ YQ ∧
    IsIsolatedTransaction SZ Q XQ YQ ∧
    IsFlatTransaction SZ Q XQ YQ ∧
    (∀ gd ∈ x.guards.paths, Disjoint {v | v ∈ gd.verts} (stripSubgraph SZ Q XQ YQ).verts)

/-- Word-RAM specification of `stripCutsSingle` parameterized by a unified time/space factor
`C : ℕ → ℕ`. -/
def stripCutsSingleSpec (w : ℕ) (C : ℕ → ℕ) : Spec StripCutsSingleInput where
  pre := fun x args =>
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let r0Len := (x.C r0).verts.length
    let inSz := stripSingleInputSize x.S x.P r0Len x.guards
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ) (gd : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (curHp : ℕ),
    ⌜args = [g, sp, sLen, xp, x.X.length, yp, x.Y.length, tx, x.P.encode.length,
        r0Ptr, r0Len, mci, gd, x.p, x.nTarget, mzOut, qOut, outBuf, curHp] ∧
      StripCutsSinglePre x ∧
      StripCutsSingleFit w C x g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp⌝ *
      Assn.list g x.S.graph.encode * Assn.list sp x.S.sites *
      Assn.list xp x.X * Assn.list yp x.Y * Assn.list tx x.P.encode *
      Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.list gd x.guards.encode *
      Assn.free mzOut n * Assn.free qOut x.P.encode.length *
      Assn.block outBuf (flatBlockOutSpace n m sLen) *
      Assn.free curHp (C x.p * inSz + x.rem) *
      $ (C x.p * inSz : ℤ)
  post := fun x args newHp =>
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let r0Len := (x.C r0).verts.length
    let inSz := stripSingleInputSize x.S x.P r0Len x.guards
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ) (gd : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (curHp : ℕ)
      (M_Z : List ℕ) (Q_orig : Transaction) (XQ : List ℕ) (YQ : List ℕ),
    let Z : Finset ℕ := (Finset.range n).filter fun v => M_Z.getD v 0 ≠ 0
    let Q := canonicalLiftTx x.S.graph Z Q_orig
    ⌜args = [g, sp, sLen, xp, x.X.length, yp, x.Y.length, tx, x.P.encode.length,
        r0Ptr, r0Len, mci, gd, x.p, x.nTarget, mzOut, qOut, outBuf, curHp] ∧
      newHp ≤ curHp + C x.p * inSz ∧
      StripCutsSinglePost x M_Z Q_orig XQ YQ⌝ *
      Assn.list g x.S.graph.encode * Assn.list sp x.S.sites *
      Assn.list xp x.X * Assn.list yp x.Y * Assn.list tx x.P.encode *
      Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.list gd x.guards.encode *
      Assn.list mzOut M_Z *
      Assn.list qOut Q_orig.encode *
      Assn.block (qOut + Q_orig.encode.length) (x.P.encode.length - Q_orig.encode.length) *
      flatBlockHitOut outBuf newHp x.S Z Q XQ YQ *
      Assn.free newHp x.rem

/-- Monotonicity of `Assn.pure` under implication. -/
lemma sc_pure_mono {P Q : Prop} (h : P → Q) : (⌜P⌝ : Assn) ≤ ⌜Q⌝ := by
  intro hp tk ⟨hP, hrest⟩
  exact ⟨h hP, hrest⟩

/-- Reindex and weaken/strengthen a `Meets` specification along a ghost-input map `g`. -/
lemma sc_meets_reindex {α β : Type} {w : ℕ} {prog : Program} {f : ℕ}
    {S1 : Spec β} {S2 : Spec α} (g : α → β)
    (hpre : ∀ x args, S2.pre x args ≤ S1.pre (g x) args)
    (hpost : ∀ x args r, S1.post (g x) args r ≤ S2.post x args r)
    (h : Meets w prog f S1) : Meets w prog f S2 := by
  obtain ⟨body, hbody, htri⟩ := h
  exact ⟨body, hbody, fun x args =>
    (htri (g x) args).conseq
      (fun _ => le_trans (Assn.mul_le_mul_of_le le_rfl (hpre x args))
        (by simpa only [mul_one] using Assn.mul_le_mul_of_le (le_refl _) Assn.one_le_gc))
      (fun o _ => le_trans (hpost x args o.value)
        (by simpa only [mul_one] using Assn.mul_le_mul_of_le (le_refl _) Assn.one_le_gc))⟩

/-- Extract a `Tri` for one concrete input from a `Spec Unit` verification. -/
lemma sc_tri_of_unit_meets {α : Type} {w : ℕ} {prog : Program} {f : ℕ} {body}
    {S1 : Spec Unit} {S2 : Spec α} (x : α) (args : List ℕ)
    (hp : prog.procs[f]? = some body)
    (hpre : S2.pre x args ≤ S1.pre () args)
    (hpost : ∀ r, S1.post () args r ≤ S2.post x args r)
    (h : Meets w prog f S1) :
    Tri w prog (fun r => ⌜r = argRegs args⌝ * S2.pre x args) body (fun o _ => S2.post x args o.value) := by
  obtain ⟨body', hbody', htri⟩ := h
  rw [hp] at hbody'; cases Option.some.inj hbody'
  exact (htri () args).conseq
    (fun _ => le_trans (Assn.mul_le_mul_of_le le_rfl hpre)
      (by simpa only [mul_one] using Assn.mul_le_mul_of_le (le_refl _) Assn.one_le_gc))
    (fun o _ => le_trans (hpost o.value)
      (by simpa only [mul_one] using Assn.mul_le_mul_of_le (le_refl _) Assn.one_le_gc))

/-- Pure case-specific hypotheses for the unified verification `stripCutsSingle_meets_core`. -/
structure StripSingleCoreHyp
    (S : Society) (sitesIn : List ℕ) (P : Transaction) (guards : Transaction)
    (p nTarget : ℕ) (Pre : Prop) (FTPre : ℕ → Prop)
    (FTPost : List ℕ → Transaction → List ℕ → List ℕ → Prop)
    (Post : List ℕ → Transaction → List ℕ → List ℕ → Prop)
    (postY : List ℕ → List ℕ) : Prop where
  hPreBasic : Pre →
    S.graph.IsValid ∧ 5 ≤ p ∧ 2 ≤ nTarget ∧
    lemma106A p * nTarget ≤ P.paths.length ∧
    ∀ g ∈ guards.paths, ∀ v ∈ g.verts, v < S.graph.n
  hFTPre : ∀ rem', Pre → FTPre rem'
  hFTPostLen : ∀ M_Z Q_orig XQ YQ, FTPost M_Z Q_orig XQ YQ →
    Q_orig.paths.length = (8 * p ^ 3 + 1) * nTarget ∧
    Q_orig.encode.length ≤ P.encode.length
  hScanPre : ∀ M_Z Q_orig XQ YQ, Pre → FTPost M_Z Q_orig XQ YQ →
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let M_G := flatMarkPathsVerts guards.paths (List.replicate S.graph.n 0)
    ScanGuardBlocksPre ⟨⟨S.graph, sitesIn⟩, Z, XQ, postY YQ, Q_orig, M_Z, M_G,
      nTarget, 8 * p ^ 3, S.sites.length⟩
  hExZero : ∀ M_Z Q_orig XQ YQ marks, Pre → FTPost M_Z Q_orig XQ YQ →
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let M_G := flatMarkPathsVerts guards.paths (List.replicate S.graph.n 0)
    ScanGuardBlocksPost ⟨⟨S.graph, sitesIn⟩, Z, XQ, postY YQ, Q_orig, M_Z, M_G,
      nTarget, 8 * p ^ 3, S.sites.length⟩ marks →
    ∃ j < marks.length, marks.getD j 0 = 0
  hBuildPost : ∀ M_Z Q_orig XQ YQ marks winB, Pre → FTPost M_Z Q_orig XQ YQ →
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let M_G := flatMarkPathsVerts guards.paths (List.replicate S.graph.n 0)
    ScanGuardBlocksPost ⟨⟨S.graph, sitesIn⟩, Z, XQ, postY YQ, Q_orig, M_Z, M_G,
      nTarget, 8 * p ^ 3, S.sites.length⟩ marks →
    winB < 8 * p ^ 3 + 1 → marks.getD winB 0 = 0 →
    let lo := winB * nTarget
    let hi := lo + nTarget
    let Q_win : Transaction := ⟨(Q_orig.paths.drop lo).take (hi - lo)⟩
    let Plo := Q_orig.paths.getD lo ⟨[], []⟩
    let Phi := Q_orig.paths.getD (hi - 1) ⟨[], []⟩
    let XQW := subSlice XQ (XQ.idxOf Plo.first) (XQ.idxOf Phi.first)
    let YQrevW := subSlice (postY YQ) ((postY YQ).idxOf Phi.last) ((postY YQ).idxOf Plo.last)
    ∃ YQ_out : List ℕ,
      Post M_Z Q_win XQW YQ_out ∧
      EmitSubstripPre ⟨⟨⟨S.graph, sitesIn⟩, Z, XQ, postY YQ, Q_orig, lo, hi, M_Z,
        S.sites.length⟩, 0⟩ ∧
      ∀ outBuf newHp,
        flatBlockHitOut outBuf newHp ⟨S.graph, sitesIn⟩ Z (canonicalLiftTx S.graph Z Q_win)
          XQW YQrevW =
        flatBlockHitOut outBuf newHp S Z (canonicalLiftTx S.graph Z Q_win)
          XQW (postY YQ_out)

/-- Shared word-size fit condition for `stripSingleCoreSpec`. -/
def StripSingleCoreFit (w : ℕ) (CFac : ℕ → ℕ)
    (S : Society) (X Y_in : List ℕ) (P : Transaction) (r0Verts : List ℕ)
    (guards : Transaction) (p rem : ℕ)
    (g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp : ℕ) : Prop :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let r0Len := r0Verts.length
  let inSz := stripSingleInputSize S P r0Len guards
  g + S.graph.encode.length < 2 ^ w ∧
  sp + sLen < 2 ^ w ∧ xp + X.length < 2 ^ w ∧ yp + Y_in.length < 2 ^ w ∧
  tx + P.encode.length < 2 ^ w ∧ r0Ptr + r0Len < 2 ^ w ∧
  mci + n < 2 ^ w ∧ gd + guards.encode.length < 2 ^ w ∧
  mzOut + n < 2 ^ w ∧ qOut + P.encode.length < 2 ^ w ∧
  outBuf + flatBlockOutSpace n m sLen < 2 ^ w ∧
  curHp + CFac p * inSz + rem < 2 ^ w ∧
  P.paths.length + 1 < 2 ^ w ∧ 3 < 2 ^ w

/-- Shared `findFlatTransaction` specification view on fixed concrete inputs, indexed by `rem'`. -/
def stripSingleCoreFtSpec (w C_disk : ℕ)
    (S : Society) (sitesIn X Y_in : List ℕ) (P : Transaction) (r0Verts M_CI0 : List ℕ)
    (p nTarget : ℕ) (FTPre : ℕ → Prop)
    (FTPost : List ℕ → Transaction → List ℕ → List ℕ → Prop)
    (postY : List ℕ → List ℕ) : Spec ℕ where
  pre := fun rem' args =>
    let n := S.graph.n
    let m := S.graph.m
    let sLen := S.sites.length
    let pw := P.paths.length
    let txLen := P.encode.length
    let r0Len := r0Verts.length
    let w' := (8 * p ^ 3 + 1) * nTarget
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (ws : ℕ) (hp : ℕ),
    ⌜args = [g, sp, sLen, xp, X.length, yp, Y_in.length, tx, txLen, r0Ptr, r0Len, mci,
        p, w', mzOut, qOut, outBuf, ws, hp] ∧
      FTPre rem' ∧
      g + S.graph.encode.length < 2 ^ w ∧
      sp + sLen < 2 ^ w ∧ xp + X.length < 2 ^ w ∧ yp + Y_in.length < 2 ^ w ∧
      tx + txLen < 2 ^ w ∧ r0Ptr + r0Len < 2 ^ w ∧ mci + n < 2 ^ w ∧
      mzOut + n < 2 ^ w ∧ qOut + txLen < 2 ^ w ∧
      outBuf + flatBlockOutSpace n m sLen < 2 ^ w ∧
      ws + flatTransWorkSpace n m sLen pw txLen r0Len p < 2 ^ w ∧
      hp + flatTransHeapSlot C_disk n m sLen p + rem' < 2 ^ w ∧
      pw + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list g S.graph.encode * Assn.list sp sitesIn *
      Assn.list xp X * Assn.list yp Y_in * Assn.list tx P.encode *
      Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 *
      Assn.free mzOut n * Assn.free qOut txLen *
      Assn.block outBuf (flatBlockOutSpace n m sLen) *
      Assn.free ws (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free hp (flatTransHeapSlot C_disk n m sLen p + rem')
  post := fun rem' args ret =>
    let n := S.graph.n
    let m := S.graph.m
    let sLen := S.sites.length
    let pw := P.paths.length
    let txLen := P.encode.length
    let r0Len := r0Verts.length
    let w' := (8 * p ^ 3 + 1) * nTarget
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (ws : ℕ) (hp : ℕ)
      (M_Z : List ℕ) (Q_orig : Transaction) (XQ : List ℕ) (YQ : List ℕ),
    let Z : Finset ℕ := (Finset.range n).filter fun v => M_Z.getD v 0 ≠ 0
    let Q := canonicalLiftTx S.graph Z Q_orig
    ⌜args = [g, sp, sLen, xp, X.length, yp, Y_in.length, tx, txLen, r0Ptr, r0Len, mci,
        p, w', mzOut, qOut, outBuf, ws, hp] ∧
      FTPost M_Z Q_orig XQ YQ ∧
      ret ≤ hp + flatTransHeapSlot C_disk n m sLen p⌝ *
      Assn.list g S.graph.encode * Assn.list sp sitesIn *
      Assn.list xp X * Assn.list yp Y_in * Assn.list tx P.encode *
      Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 *
      Assn.list mzOut M_Z *
      Assn.list qOut Q_orig.encode *
      Assn.block (qOut + Q_orig.encode.length) (txLen - Q_orig.encode.length) *
      flatBlockHitOut outBuf ret S Z Q XQ (postY YQ) *
      Assn.block ws (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free ret rem'

/-- Shared `stripCutsSingle` specification on fixed concrete inputs (`Spec Unit`). -/
def stripSingleCoreSpec (w : ℕ) (CFac : ℕ → ℕ)
    (S : Society) (sitesIn X Y_in : List ℕ) (P : Transaction) (r0Verts : List ℕ)
    (guards : Transaction) (M_CI0 : List ℕ) (p nTarget rem : ℕ)
    (Pre : Prop) (Post : List ℕ → Transaction → List ℕ → List ℕ → Prop)
    (postY : List ℕ → List ℕ) : Spec Unit where
  pre := fun _ args =>
    let n := S.graph.n
    let m := S.graph.m
    let sLen := S.sites.length
    let r0Len := r0Verts.length
    let inSz := stripSingleInputSize S P r0Len guards
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ) (gd : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (curHp : ℕ),
    ⌜args = [g, sp, sLen, xp, X.length, yp, Y_in.length, tx, P.encode.length,
        r0Ptr, r0Len, mci, gd, p, nTarget, mzOut, qOut, outBuf, curHp] ∧
      Pre ∧ StripSingleCoreFit w CFac S X Y_in P r0Verts guards p rem
        g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp⌝ *
      Assn.list g S.graph.encode * Assn.list sp sitesIn *
      Assn.list xp X * Assn.list yp Y_in * Assn.list tx P.encode *
      Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 *
      Assn.list gd guards.encode *
      Assn.free mzOut n * Assn.free qOut P.encode.length *
      Assn.block outBuf (flatBlockOutSpace n m sLen) *
      Assn.free curHp (CFac p * inSz + rem) *
      $ (CFac p * inSz : ℤ)
  post := fun _ args newHp =>
    let n := S.graph.n
    let sLen := S.sites.length
    let r0Len := r0Verts.length
    let inSz := stripSingleInputSize S P r0Len guards
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ) (gd : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (curHp : ℕ)
      (M_Z : List ℕ) (Q_orig : Transaction) (XQ : List ℕ) (YQ : List ℕ),
    let Z : Finset ℕ := (Finset.range n).filter fun v => M_Z.getD v 0 ≠ 0
    let Q := canonicalLiftTx S.graph Z Q_orig
    ⌜args = [g, sp, sLen, xp, X.length, yp, Y_in.length, tx, P.encode.length,
        r0Ptr, r0Len, mci, gd, p, nTarget, mzOut, qOut, outBuf, curHp] ∧
      newHp ≤ curHp + CFac p * inSz ∧
      Post M_Z Q_orig XQ YQ⌝ *
      Assn.list g S.graph.encode * Assn.list sp sitesIn *
      Assn.list xp X * Assn.list yp Y_in * Assn.list tx P.encode *
      Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 *
      Assn.list gd guards.encode *
      Assn.list mzOut M_Z *
      Assn.list qOut Q_orig.encode *
      Assn.block (qOut + Q_orig.encode.length) (P.encode.length - Q_orig.encode.length) *
      flatBlockHitOut outBuf newHp S Z Q XQ (postY YQ) *
      Assn.free newHp rem

/-- Shared space bound for `stripCutsSingle` for any factor dominating `(C_disk + 202) * (p ^ 3 + 1)`. -/
lemma sc_single_space_le_of (C_disk : ℕ) {CFac : ℕ → ℕ}
    (hCF : ∀ p, (C_disk + 202) * (p ^ 3 + 1) ≤ CFac p)
    (p n m sLen pw txLen r0Len gdLen : ℕ) (hpw : pw ≤ txLen) :
    let inSz := n + m + sLen + txLen + r0Len + gdLen + 1
    stripSingleWorkSpace n m sLen pw txLen r0Len p +
      flatTransHeapSlot C_disk n m sLen p +
      C_disk * (n + m + sLen + 1) ≤
      CFac p * inSz := by
  intro inSz
  wr_set K := (p ^ 3 + 1) * inSz
  have hws : stripSingleWorkSpace n m sLen pw txLen r0Len p =
      89 * n + 52 * m + 8 * sLen + 8 * pw + 2 * txLen + 2 * r0Len + 202 * p ^ 3 + 82 := by
    simp only [stripSingleWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
      stripScanOutSpace, stripExtractSpace, flatDrawStripSocSpace]
    wr_omega
  have hws_le : stripSingleWorkSpace n m sLen pw txLen r0Len p ≤ 202 * K := by
    rw [hws]
    have h1 : 89 * n + 52 * m + 8 * sLen + 8 * pw + 2 * txLen + 2 * r0Len + 82 ≤ 202 * inSz := by
      dsimp only [inSz]; wr_omega
    have h2 : 202 * p ^ 3 ≤ 202 * (p ^ 3 * inSz) := by
      rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by dsimp only [inSz]; wr_omega)
    have hK : 202 * K = 202 * (p ^ 3 * inSz) + 202 * inSz := by
      dsimp only [K]; rw [Nat.add_mul, one_mul, Nat.mul_add]
    wr_omega
  have hhp : flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) ≤ C_disk * K := by
    let T := n + m + sLen + 1
    have h1 : T ≤ inSz := by dsimp only [T, inSz]; wr_omega
    have h2 : p ^ 3 * (C_disk * T) + C_disk * T = C_disk * ((p ^ 3 + 1) * T) := by ring
    change p ^ 3 * (C_disk * T) + C_disk * T ≤ C_disk * K
    rw [h2]; exact Nat.mul_le_mul_left C_disk (Nat.mul_le_mul_left (p ^ 3 + 1) h1)
  have hsum : stripSingleWorkSpace n m sLen pw txLen r0Len p +
      flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) ≤ (C_disk + 202) * K := by
    rw [Nat.add_mul]; wr_omega
  have hfac : (C_disk + 202) * K ≤ CFac p * inSz := by
    dsimp only [K]; rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right inSz (hCF p)
  exact le_trans hsum hfac

/-- Shared time bound for `stripCutsSingle` for any factor dominating `(4 * C_disk + 340000) * (p ^ 3 + 1)`. -/
lemma sc_single_time_le_of (C_disk : ℕ) {CFac : ℕ → ℕ}
    (hCF : ∀ p, (4 * C_disk + 340000) * (p ^ 3 + 1) ≤ CFac p)
    (p n m sLen txLen r0Len gdLen : ℕ) :
    let inSz := n + m + sLen + txLen + r0Len + gdLen + 1
    flatTransFactor C_disk p * (n + m + sLen + txLen + r0Len + 1) +
      incBuildCost n m + (n + 4 * m) +
      (360 * gdLen + 80) +
      stripScanBlocksCost (8 * p ^ 3) n m sLen txLen +
      (20 * (8 * p ^ 3 + 1) + 40) +
      (200 * txLen + 200) +
      stripEmitDrawnCost C_disk n m sLen txLen + 2000 ≤
      CFac p * inSz := by
  intro inSz
  wr_set K := (p ^ 3 + 1) * inSz
  have hB : 1 ≤ inSz := by dsimp only [inSz]; wr_omega
  have hKpos : 1 ≤ K := Nat.mul_pos (by wr_omega) hB
  have hinSz_le_K : inSz ≤ K := by
    have : 1 * inSz ≤ (p ^ 3 + 1) * inSz := Nat.mul_le_mul_right _ (by wr_omega)
    simpa [K] using this
  have h1 : flatTransFactor C_disk p * (n + m + sLen + txLen + r0Len + 1) ≤ (2 * C_disk + 300000) * K := by
    dsimp only [flatTransFactor, K]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp only [inSz]; wr_omega))
  have hscan : stripScanBlocksCost (8 * p ^ 3) n m sLen txLen ≤ 30000 * K := by
    have ha : stripExtractCost n m sLen txLen + 60 * n + 140 ≤ 2700 * inSz := by
      simp only [stripExtractCost]; dsimp only [inSz]; wr_omega
    have hb : 8 * p ^ 3 + 1 ≤ 8 * (p ^ 3 + 1) := by wr_omega
    have hc : (8 * p ^ 3 + 1) * (stripExtractCost n m sLen txLen + 60 * n + 140) ≤ 21600 * K := by
      calc (8 * p ^ 3 + 1) * (stripExtractCost n m sLen txLen + 60 * n + 140)
          ≤ 8 * (p ^ 3 + 1) * (2700 * inSz) := Nat.mul_le_mul hb ha
        _ = 21600 * K := by dsimp only [K]; ring
    have hd : 120 ≤ 8400 * K := le_trans (by wr_omega) (Nat.le_mul_of_pos_right 8400 hKpos)
    have hsp : 30000 * K = 21600 * K + 8400 * K := by ring
    dsimp only [stripScanBlocksCost]; wr_linarith
  have hemit : stripEmitDrawnCost C_disk n m sLen txLen ≤ (2 * C_disk + 5000) * K := by
    have hsum : n + m + sLen + sLen + 1 ≤ 2 * inSz := by dsimp only [inSz]; wr_omega
    have hc : C_disk * (n + m + sLen + sLen + 1) ≤ (2 * C_disk) * inSz := by
      calc C_disk * (n + m + sLen + sLen + 1) ≤ C_disk * (2 * inSz) := Nat.mul_le_mul_left _ hsum
        _ = (2 * C_disk) * inSz := by ac_rfl
    have hlin : stripExtractCost n m sLen txLen + (120 * n + 200 * m + 80 * (sLen + sLen) + 800) + 200 ≤
        5000 * inSz := by simp only [stripExtractCost]; dsimp only [inSz]; wr_omega
    have h1' : stripEmitDrawnCost C_disk n m sLen txLen ≤ (2 * C_disk + 5000) * inSz := by
      rw [Nat.add_mul]; dsimp only [stripEmitDrawnCost, flatDrawStripSocCost]; wr_linarith
    exact le_trans h1' (Nat.mul_le_mul_left _ hinSz_le_K)
  have hmisc : incBuildCost n m + (n + 4 * m) + (360 * gdLen + 80) + (20 * (8 * p ^ 3 + 1) + 40) +
      (200 * txLen + 200) + 2000 ≤ 5000 * K := by
    have h1' : incBuildCost n m + (n + 4 * m) + (360 * gdLen + 80) + (200 * txLen + 200) + 2000 ≤ 4000 * inSz := by
      simp only [incBuildCost]; dsimp only [inSz]; wr_omega
    have h2' : 20 * (8 * p ^ 3 + 1) + 40 ≤ 200 * (p ^ 3 + 1) := by wr_omega
    have h3' : 200 * (p ^ 3 + 1) ≤ 200 * K := by
      dsimp only [K]; rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ hB
    have h4' : 4000 * inSz ≤ 4000 * K := Nat.mul_le_mul_left _ hinSz_le_K
    have hsp : 5000 * K = 4000 * K + 200 * K + 800 * K := by ring
    wr_linarith
  have hsum : (2 * C_disk + 300000) * K + 30000 * K + (2 * C_disk + 5000) * K + 5000 * K =
      (4 * C_disk + 340000) * K := by ring
  have hfac : (4 * C_disk + 340000) * K ≤ CFac p * inSz := by
    dsimp only [K]; rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right inSz (hCF p)
  wr_linarith

/-- Shared space/time bound bundle for `stripCutsSingle_meets_core`. -/
structure BoxSingleBounds (C_disk : ℕ) (CFac : ℕ → ℕ) : Prop where
  hSpace : ∀ p n m sLen pw txLen r0Len gdLen, pw ≤ txLen →
    stripSingleWorkSpace n m sLen pw txLen r0Len p +
      flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) ≤
      CFac p * (n + m + sLen + txLen + r0Len + gdLen + 1)
  hTime : ∀ p n m sLen txLen r0Len gdLen,
    flatTransFactor C_disk p * (n + m + sLen + txLen + r0Len + 1) +
      incBuildCost n m + (n + 4 * m) + (360 * gdLen + 80) +
      stripScanBlocksCost (8 * p ^ 3) n m sLen txLen +
      (20 * (8 * p ^ 3 + 1) + 40) + (200 * txLen + 200) +
      stripEmitDrawnCost C_disk n m sLen txLen + 2000 ≤
      CFac p * (n + m + sLen + txLen + r0Len + gdLen + 1)

/-- Shared `BoxSingleBounds` constructor for any factor dominating `(4 * C_disk + 340000) * (p ^ 3 + 1)`. -/
lemma sc_boxSingleBounds_of (C_disk : ℕ) {CFac : ℕ → ℕ}
    (hCF : ∀ p, (4 * C_disk + 340000) * (p ^ 3 + 1) ≤ CFac p) :
    BoxSingleBounds C_disk CFac :=
  ⟨sc_single_space_le_of C_disk fun p => le_trans (Nat.mul_le_mul_right _ (by wr_omega)) (hCF p),
   sc_single_time_le_of C_disk hCF⟩

private lemma sc_single_ws_split (curHp n m sLen pw txLen r0Len p : ℕ) :
    let a1 := curHp + txLen
    let a2 := a1 + flatBlockOutSpace n m sLen
    let a3 := a2 + flatTransWorkSpace n m sLen pw txLen r0Len p
    let a4 := a3 + (n + 1 + 4 * m)
    let a5 := a4 + n
    let a6 := a5 + (8 * p ^ 3 + 1)
    let a7 := a6 + stripScanOutSpace n m sLen
    let a8 := a7 + stripExtractSpace n m
    let a9 := a8 + flatDrawStripSocSpace n m sLen sLen
    Assn.free curHp (stripSingleWorkSpace n m sLen pw txLen r0Len p) =
      Assn.free curHp txLen *
      Assn.free a1 (flatBlockOutSpace n m sLen) *
      Assn.free a2 (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free a3 (n + 1 + 4 * m) *
      Assn.free a4 n *
      Assn.free a5 (8 * p ^ 3 + 1) *
      Assn.free a6 (stripScanOutSpace n m sLen) *
      Assn.free a7 (stripExtractSpace n m) *
      Assn.free a8 (flatDrawStripSocSpace n m sLen sLen) *
      Assn.free a9 4 := by
  dsimp only
  simp only [stripSingleWorkSpace]
  rw [sc_free_split, sc_free_split, sc_free_split, sc_free_split, sc_free_split,
      sc_free_split, sc_free_split, sc_free_split, sc_free_split]
  simp only [← Nat.add_assoc]

private structure BoxSingleCoreProcs (w C_disk : ℕ)
    (S : Society) (sitesIn X Y_in : List ℕ) (P : Transaction) (r0Verts M_CI0 : List ℕ)
    (p nTarget : ℕ) (FTPre : ℕ → Prop)
    (FTPost : List ℕ → Transaction → List ℕ → List ℕ → Prop)
    (postY : List ℕ → List ℕ) (prog : Program)
    (findFlatP incBuildP markAllVertsP scanBlocksP guardScanP extractTxP emitDrawnP : ℕ) : Prop where
  hft : Meets w prog findFlatP ((stripSingleCoreFtSpec w C_disk S sitesIn X Y_in P r0Verts M_CI0
    p nTarget FTPre FTPost postY).withCost fun _ _ =>
      flatTransFactor C_disk p * (S.size + P.encode.length + r0Verts.length + 1))
  hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m)
  hmv : Meets w prog markAllVertsP ((flatMarkAllPathsVertsSpec w).withCost fun x _ => 360 * x.1.encode.length + 80)
  hscan : Meets w prog scanBlocksP ((stripScanGuardBlocksSpec w).withCost fun x _ =>
    stripScanBlocksCost x.zCnt x.S.graph.n x.S.graph.m x.sLen x.Qall_orig.encode.length)
  hgsc : Meets w prog guardScanP ((stripGuardScanSpec w).withCost fun marks _ => 20 * marks.length + 40)
  hext : Meets w prog extractTxP ((flatExtractTxSliceSpec w).withCost fun x _ => 200 * x.1.encode.length + 200)
  hemit : Meets w prog emitDrawnP ((stripEmitDrawnSubstripSpec w C_disk).withCost fun x _ =>
    stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length)

/-- Pure soundness bridge for `stripCutsSingle`. -/
private lemma sc_single_build_post {x : StripCutsSingleInput} (hPre : StripCutsSinglePre x)
    {M_Z : List ℕ} {Qall_orig : Transaction} {Xall Yall : List ℕ}
    (hFT : FlatTransPost ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
        x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, 0⟩
      M_Z Qall_orig Xall Yall)
    {marks : List ℕ} {winB : ℕ}
    (hScan : ScanGuardBlocksPost ⟨x.S, (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0,
        Xall, Yall, Qall_orig, M_Z, flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0),
        x.nTarget, 8 * x.p ^ 3, x.S.sites.length⟩ marks)
    (hwin_lt : winB < marks.length) (hwin_zero : marks.getD winB 0 = 0) :
    let lo := winB * x.nTarget
    let hi := lo + x.nTarget
    let Q_orig : Transaction := ⟨(Qall_orig.paths.drop lo).take (hi - lo)⟩
    let Plo := Qall_orig.paths.getD lo ⟨[], []⟩
    let Phi := Qall_orig.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice Xall (Xall.idxOf Plo.first) (Xall.idxOf Phi.first)
    let YQ := subSlice Yall (Yall.idxOf Phi.last) (Yall.idxOf Plo.last)
    StripCutsSinglePost x M_Z Q_orig XQ YQ ∧
    EmitSubstripPre ⟨⟨x.S, (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0,
      Xall, Yall, Qall_orig, lo, hi, M_Z, x.S.sites.length⟩, 0⟩ := by
  obtain ⟨hS, hCyl, hp5, hn2, _, _, _, hgd_p, _, _, _, _, _⟩ := hPre.holds
  obtain ⟨hMZlen, hZcard, hZ_CI0, hQall_len, hQall_enc, hQall_props, hQall_orig, _, _,
    hXall_sub, hYall_sub, hXall_nd, hYall_nd, _, hends, hmonoX, hantiY, hPl, hIso, hFlat⟩ := hFT.holds
  dsimp only at hMZlen hZcard hZ_CI0 hQall_len hQall_enc hQall_props hQall_orig
  dsimp only at hXall_sub hYall_sub hXall_nd hYall_nd hends hmonoX hantiY hPl hIso hFlat
  obtain ⟨hmlen, hmarks_iff⟩ := hScan.holds
  dsimp only at hmlen hmarks_iff
  wr_set Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
  wr_set SZ := deleteVertsSociety x.S Z
  wr_set lo := winB * x.nTarget
  wr_set hi := lo + x.nTarget
  wr_set Q_orig : Transaction := ⟨(Qall_orig.paths.drop lo).take (hi - lo)⟩
  wr_set Q := canonicalLiftTx x.S.graph Z Q_orig
  wr_set Plo := Qall_orig.paths.getD lo ⟨[], []⟩
  wr_set Phi := Qall_orig.paths.getD (hi - 1) ⟨[], []⟩
  wr_set XQ := subSlice Xall (Xall.idxOf Plo.first) (Xall.idxOf Phi.first)
  wr_set YQ := subSlice Yall (Yall.idxOf Phi.last) (Yall.idxOf Plo.last)
  have hwinB_lt : winB < 8 * x.p ^ 3 + 1 := by wr_omega
  have hhi_le : hi ≤ Qall_orig.paths.length := by
    have h1 : (winB + 1) * x.nTarget ≤ (8 * x.p ^ 3 + 1) * x.nTarget := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : lo + x.nTarget = (winB + 1) * x.nTarget := by dsimp only [lo]; ring
    wr_omega
  let idx : Fin x.nTarget → Fin Qall_orig.paths.length := fun i => ⟨lo + i.1, by have := i.2; wr_omega⟩
  have hidx : StrictMono idx := fun a b hab => Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; wr_omega)
  have hsub := sc_extract_substrip_oriented hS hPl hIso hFlat hends hmonoX hantiY hn2 idx hidx
  have hQeq : Q_orig = ⟨List.ofFn fun i : Fin x.nTarget => Qall_orig.paths[idx i]⟩ := by
    dsimp only [Q_orig]; congr 1
    simp only [hi, lo, Nat.add_sub_cancel_left]
    refine List.ext_getElem (by simp; wr_omega) fun i hi1 hi2 => ?_
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, Fin.getElem_fin, idx]
    rfl
  have hPlo : Plo = Qall_orig.paths[idx ⟨0, by wr_omega⟩] := by
    dsimp only [Plo]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [idx]
  have hPhi : Phi = Qall_orig.paths[idx ⟨x.nTarget - 1, by wr_omega⟩] := by
    dsimp only [Phi]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp only [idx, Fin.getElem_fin]; congr 1; wr_omega
  have hsublist : Q_orig.paths.Sublist Qall_orig.paths := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hQorig_len : Q_orig.paths.length = x.nTarget := by rw [hQeq]; simp
  have hQ_len : Q.paths.length = x.nTarget := by simp [Q, canonicalLiftTx, hQorig_len]
  have hQorig_enc : Q_orig.encode.length ≤ x.P.encode.length := by
    have hfl : ∀ {l₁ l₂ : List Path}, l₁.Sublist l₂ →
        (l₁.flatMap Path.encode).length ≤ (l₂.flatMap Path.encode).length := by
      intro l₁ l₂ h
      induction h with
      | slnil => simp
      | cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
      | cons_cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
    have h1 := hfl hsublist
    simp only [Transaction.encode, List.length_cons] at hQall_enc ⊢; wr_omega
  have hQ_orig : ∀ q ∈ Q.paths, ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    exact hQall_orig q0 (hsublist.subset hq0)
  have hXQ_sub : XQ.Sublist x.X := by
    have : XQ.Sublist Xall := subSlice_sublist Xall _ _
    exact this.trans hXall_sub
  have hYQ_sub : YQ.Sublist x.Y := by
    have : YQ.Sublist Yall := subSlice_sublist Yall _ _
    exact this.trans hYall_sub
  have hZ_pen : ∀ z ∈ Z, z ∉ x.S.sites ∧ z ∉ (x.C ⟨x.p + 17, by simp [lemma106L]⟩).verts ∧
      z ∉ (x.T.outerSubgraph x.arcChoice
        (x.T.fullTrace x.hR (x.hN.grounded ⟨x.p + 17, by simp [lemma106L]⟩)
          (x.hN.avoids_center ⟨x.p + 17, by simp [lemma106L]⟩))).verts :=
    fun z hz => sc_ci0_misses_penultimate_and_sites x.T hCyl x.arcChoice x.hN (hZ_CI0 z hz)
  have hZ_le_a : Z.card ≤ lemma106A x.p := by
    have h1 : Z.card ≤ 2 * lemma106B x.p := by dsimp only [lemma106B]; wr_omega
    exact le_trans h1 sc_lemma106_card_bound
  have hPlQ : IsPlanarWithSegments SZ Q XQ YQ := by
    dsimp only [Q, XQ, YQ]; rw [hQeq, hPlo, hPhi]; exact hsub.2.2.2.2.2.2.2.2.2.2.2.1
  have hIsoQ : IsIsolatedTransaction SZ Q XQ YQ := by
    dsimp only [Q, XQ, YQ]; rw [hQeq, hPlo, hPhi]; exact hsub.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFlatQ : IsFlatTransaction SZ Q XQ YQ := by
    dsimp only [Q, XQ, YQ]; rw [hQeq, hPlo, hPhi]; exact hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXYndQ : (XQ ++ YQ).Nodup := by
    dsimp only [XQ, YQ]; rw [hPlo, hPhi]; exact hsub.2.2.1
  have hxlo : Plo.first ∈ Xall := by rw [hPlo]; exact hsub.2.2.2.1
  have hxhi : Phi.first ∈ Xall := by rw [hPhi]; exact hsub.2.2.2.2.1
  have hxle : Xall.idxOf Plo.first ≤ Xall.idxOf Phi.first := by
    rw [hPlo, hPhi]; exact le_of_lt hsub.2.2.2.2.2.1
  have hyhi : Phi.last ∈ Yall := by rw [hPhi]; exact hsub.2.2.2.2.2.2.1
  have hylo : Plo.last ∈ Yall := by rw [hPlo]; exact hsub.2.2.2.2.2.2.2.1
  have hyle : Yall.idxOf Phi.last ≤ Yall.idxOf Plo.last := by
    rw [hPlo, hPhi]; exact le_of_lt hsub.2.2.2.2.2.2.2.2.1
  have hQ0 : Q_orig.paths.getD 0 ⟨[], []⟩ = Plo := by
    rw [hQeq, hPlo, List.getD_eq_getElem _ _ (by simp; wr_omega)]; simp
  have hQn : Q_orig.paths.getD (x.nTarget - 1) ⟨[], []⟩ = Phi := by
    rw [hQeq, hPhi, List.getD_eq_getElem _ _ (by simp; wr_omega)]; simp
  have hTrimQ : StripBanksTrimmed x.S.graph Z Q XQ YQ x.nTarget :=
    stripBanksTrimmed_subSlice x.S.graph Z hQ0 hQn hxlo hxhi hxle hyhi hylo hyle
  have hDisjGd : ∀ gd ∈ x.guards.paths, Disjoint {v | v ∈ gd.verts} (stripSubgraph SZ Q XQ YQ).verts := by
    intro gd hgd
    have hall0 := (hmarks_iff winB hwinB_lt).mp hwin_zero
    rw [Set.disjoint_left]
    intro v hvgd hvSt
    have hvlt : v < x.S.graph.n := (hgd_p gd hgd).1.2.2.2.1 v hvgd
    have h0 := hall0 v hvlt hvSt
    have hnz : (flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0)).getD v 0 ≠ 0 := by
      rw [flatMarkPathsVerts_getD_ne_zero_iff x.guards.paths (List.replicate x.S.graph.n 0)
        (by rw [List.length_replicate]; exact hvlt)]
      exact Or.inr ⟨gd, hgd, hvgd⟩
    exact hnz h0
  have hXall_lt : ∀ v ∈ Xall, v < x.S.graph.n := fun v hv =>
    hS.2.2 v (isSegmentList_subset hPre.holds.2.2.2.2.1.1.2.2.1 v (hXall_sub.subset hv))
  have hYall_lt : ∀ v ∈ Yall, v < x.S.graph.n := fun v hv =>
    hS.2.2 v (isSegmentList_subset hPre.holds.2.2.2.2.1.1.2.2.2.1 v (hYall_sub.subset hv))
  have hXall_len : Xall.length ≤ x.S.sites.length := by
    have hsubS : Xall.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (isSegmentList_subset hPre.holds.2.2.2.2.1.1.2.2.1 v
        (hXall_sub.subset (List.mem_toFinset.mp hv)))
    have hcard := Finset.card_le_card hsubS
    rw [List.toFinset_card_of_nodup hXall_nd, List.toFinset_card_of_nodup hS.2.1] at hcard; exact hcard
  have hYall_len : Yall.length ≤ x.S.sites.length := by
    have hsubS : Yall.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (isSegmentList_subset hPre.holds.2.2.2.2.1.1.2.2.2.1 v
        (hYall_sub.subset (List.mem_toFinset.mp hv)))
    have hcard := Finset.card_le_card hsubS
    rw [List.toFinset_card_of_nodup hYall_nd, List.toFinset_card_of_nodup hS.2.1] at hcard; exact hcard
  refine ⟨⟨⟨hMZlen, sc_markSet_filter_eq hMZlen, hZ_le_a, hZ_pen, hQorig_len, hQorig_enc,
      fun q hq => hQall_props q (hsublist.subset hq),
      hQ_len, hQ_orig, hXQ_sub, hYQ_sub, hTrimQ, hPlQ, hIsoQ, hFlatQ, hDisjGd⟩⟩,
    ⟨⟨⟨hS, fun z hz => (hZ_pen z hz).1, hMZlen, sc_markSet_filter_eq hMZlen,
      hXall_nd, hYall_nd, hXall_len, hYall_len, hXall_lt, hYall_lt, by dsimp only; wr_omega, hhi_le,
      fun q hq => let h := hQall_props q hq; ⟨h.1, fun v hv => (h.2.1 v hv).1, h.2.2.1⟩,
      hxlo, hxhi, hxle, hyhi, hylo, hyle,
      fun q hq v hv => ((hQall_props q (hsublist.subset hq)).2.1 v hv).2,
      fun q hq => (hQall_props q (hsublist.subset hq)).2.2.2,
      hPlQ, hIsoQ⟩, rfl, hXYndQ, hFlatQ⟩⟩⟩

/-- Pure arithmetic setup for `stripCutsSingle_meets_core`, shared by both planar and crosscap
cases and kept out of the `SE` context so `sep_omega` sees a minimal linear context. -/
private lemma sc_single_setup_core {w C_disk : ℕ} {CFac : ℕ → ℕ}
    {S : Society} {X Y_in : List ℕ} {P : Transaction} {r0Verts : List ℕ}
    {guards : Transaction} {p nTarget rem : ℕ}
    {g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp : ℕ}
    (hSpace : ∀ p n m sLen pw txLen r0Len gdLen, pw ≤ txLen →
      stripSingleWorkSpace n m sLen pw txLen r0Len p +
        flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) ≤
        CFac p * (n + m + sLen + txLen + r0Len + gdLen + 1))
    (hp5 : 5 ≤ p) (hn2 : 2 ≤ nTarget) (hord : lemma106A p * nTarget ≤ P.paths.length)
    (hFit : StripSingleCoreFit w CFac S X Y_in P r0Verts guards p rem
      g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp) :
    let n := S.graph.n
    let m := S.graph.m
    let sLen := S.sites.length
    let pw := P.paths.length
    let txLen := P.encode.length
    let r0Len := r0Verts.length
    let inSz := stripSingleInputSize S P r0Len guards
    p * p < 2 ^ w ∧ p ^ 3 < 2 ^ w ∧
    (8 * p ^ 3 + 1) * nTarget + 1 < 2 ^ w ∧
    2000 < 2 ^ w ∧
    stripSingleWorkSpace n m sLen pw txLen r0Len p +
      flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) ≤
      CFac p * inSz ∧
    curHp + (89 * n + 52 * m + 8 * sLen + 8 * pw + 2 * txLen + 2 * r0Len +
      202 * p ^ 3 + 82) < 2 ^ w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hhpfit, hpwfit, _⟩ := hFit
  have hpw_le_tx : P.paths.length ≤ P.encode.length := sc_tx_paths_le_encode P
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_pos : 125 ≤ p ^ 3 := sc_p3_pos hp5
  have hz_ord : 97 * p ^ 3 * ((8 * p ^ 3 + 1) * nTarget + 40) ≤ P.paths.length := by
    have h1 := sc_lemma106_order_bound (p := p) (n := nTarget) (f := 1) hn2 (by wr_omega)
    dsimp only [lemma106B] at h1
    have h2 : 97 * p ^ 3 * ((8 * p ^ 3 + 1) * nTarget + 40) ≤
        97 * p ^ 3 * ((1 * (8 * p ^ 3) + 1) * nTarget + 1 * (8 * p ^ 3) + 40) :=
      Nat.mul_le_mul_left _ (by rw [one_mul]; wr_omega)
    exact le_trans (le_trans h2 h1) hord
  have hw'_le_pw : (8 * p ^ 3 + 1) * nTarget ≤ P.paths.length := by
    have h1 : 1 * ((8 * p ^ 3 + 1) * nTarget) ≤
        97 * p ^ 3 * ((8 * p ^ 3 + 1) * nTarget + 40) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hp3_lt_w : p ^ 3 < 2 ^ w := by
    have : p ^ 3 * 1 ≤ (8 * p ^ 3 + 1) * nTarget := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hp2_lt_w : p * p < 2 ^ w := by
    have : p * p ≤ p * p * p := Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have hsp_le := hSpace p S.graph.n S.graph.m S.sites.length
    P.paths.length P.encode.length r0Verts.length guards.encode.length hpw_le_tx
  have hws_eq : stripSingleWorkSpace S.graph.n S.graph.m S.sites.length P.paths.length
      P.encode.length r0Verts.length p =
      89 * S.graph.n + 52 * S.graph.m + 8 * S.sites.length + 8 * P.paths.length +
      2 * P.encode.length + 2 * r0Verts.length + 202 * p ^ 3 + 82 := by
    simp only [stripSingleWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
      stripScanOutSpace, stripExtractSpace, flatDrawStripSocSpace]; wr_omega
  have hws_lt : curHp + (89 * S.graph.n + 52 * S.graph.m + 8 * S.sites.length +
      8 * P.paths.length + 2 * P.encode.length +
      2 * r0Verts.length + 202 * p ^ 3 + 82) < 2 ^ w := by
    dsimp only [stripSingleInputSize] at hhpfit hsp_le
    wr_omega
  exact ⟨hp2_lt_w, hp3_lt_w, by wr_omega, by wr_omega, hsp_le, hws_lt⟩

private lemma sc_single_ptr_bounds {w curHp outAll ftWs incBuf mG blkHit scrOut extWs drawWs hdr
    n m sLen pw txLen r0Len p : ℕ}
    (h1 : outAll = curHp + txLen)
    (h2 : ftWs = outAll + 8 + 2 * sLen + 2 * n + 2 * m)
    (h3 : incBuf = ftWs + 75 * n + 38 * m + 2 * sLen + 8 * pw + txLen + 2 * r0Len + 194 * p ^ 3 + 51)
    (h4 : mG = incBuf + n + 1 + 4 * m)
    (h5 : blkHit = mG + n)
    (h6 : scrOut = blkHit + 8 * p ^ 3 + 1)
    (h7 : extWs = scrOut + 2 * sLen + 2 + n + m)
    (h8 : drawWs = extWs + 8 * n + 3 * m + 10)
    (h9 : hdr = drawWs + n + 4 * m + 2 * sLen + 5)
    (hws : curHp + (89 * n + 52 * m + 8 * sLen + 8 * pw + 2 * txLen + 2 * r0Len + 202 * p ^ 3 + 82) < 2 ^ w) :
    curHp + txLen < 2 ^ w ∧
    outAll + flatBlockOutSpace n m sLen < 2 ^ w ∧
    ftWs + flatTransWorkSpace n m sLen pw txLen r0Len p < 2 ^ w ∧
    incBuf + (n + 1 + (m + m) + (m + m) + 0) < 2 ^ w ∧
    incBuf + n + 1 < 2 ^ w ∧
    incBuf + n + 1 + (m + m) < 2 ^ w ∧
    outAll + 8 + sLen < 2 ^ w ∧
    outAll + 8 + sLen + sLen < 2 ^ w ∧
    mG + n < 2 ^ w ∧
    blkHit + (8 * p ^ 3 + 1) < 2 ^ w ∧
    scrOut + stripScanOutSpace n m sLen < 2 ^ w ∧
    extWs + stripExtractSpace n m < 2 ^ w ∧
    drawWs + flatDrawStripSocSpace n m sLen sLen < 2 ^ w ∧
    hdr + 4 < 2 ^ w := by
  simp only [flatBlockOutSpace, sc_flatTransWorkSpace_eq, stripScanOutSpace, stripExtractSpace,
    flatDrawStripSocSpace]
  have b10 : hdr + 4 < 2 ^ w := by
    have : hdr + 4 = curHp + (89 * n + 52 * m + 8 * sLen + 8 * pw + 2 * txLen + 2 * r0Len + 202 * p ^ 3 + 82) := by
      rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]; ring
    exact this ▸ hws
  have b9 : drawWs + (n + 4 * m + sLen + sLen + 5) < 2 ^ w := by
    have : drawWs + (n + 4 * m + sLen + sLen + 5) = hdr := by rw [h9]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b10
  have b8 : extWs + (8 * n + 3 * m + 10) < 2 ^ w := by
    have : extWs + (8 * n + 3 * m + 10) = drawWs := by rw [h8]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b9
  have b7 : scrOut + (2 * sLen + 2 + n + m) < 2 ^ w := by
    have : scrOut + (2 * sLen + 2 + n + m) = extWs := by rw [h7]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b8
  have b6 : blkHit + (8 * p ^ 3 + 1) < 2 ^ w := by
    have : blkHit + (8 * p ^ 3 + 1) = scrOut := by rw [h6]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b7
  have b5 : mG + n < 2 ^ w := by
    rw [← h5]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b6
  have b4 : incBuf + (n + 1 + 4 * m) < 2 ^ w := by
    have : incBuf + (n + 1 + 4 * m) = mG := by rw [h4]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b5
  have b3 : ftWs + (75 * n + 38 * m + 2 * sLen + 8 * pw + txLen + 2 * r0Len + 194 * p ^ 3 + 51) < 2 ^ w := by
    have : ftWs + (75 * n + 38 * m + 2 * sLen + 8 * pw + txLen + 2 * r0Len + 194 * p ^ 3 + 51) = incBuf := by
      rw [h3]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b4
  have b2 : outAll + (8 + 2 * sLen + 2 * n + 2 * m) < 2 ^ w := by
    have : outAll + (8 + 2 * sLen + 2 * n + 2 * m) = ftWs := by rw [h2]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b3
  have b1 : curHp + txLen < 2 ^ w := by
    rw [← h1]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b2
  refine ⟨b1, b2, b3, ?_, ?_, ?_, ?_, ?_, b5, b6, b7, b8, b9, b10⟩
  · exact (show incBuf + (n + 1 + (m + m) + (m + m) + 0) = incBuf + (n + 1 + 4 * m) by ring) ▸ b4
  · exact lt_of_le_of_lt (show incBuf + n + 1 ≤ incBuf + (n + 1 + 4 * m) by
      rw [show incBuf + (n + 1 + 4 * m) = incBuf + n + 1 + 4 * m by ring]; exact Nat.le_add_right _ _) b4
  · exact lt_of_le_of_lt (show incBuf + n + 1 + (m + m) ≤ incBuf + (n + 1 + 4 * m) by
      rw [show incBuf + (n + 1 + 4 * m) = incBuf + n + 1 + (m + m) + (m + m) by ring]; exact Nat.le_add_right _ _) b4
  · exact lt_of_le_of_lt (show outAll + 8 + sLen ≤ outAll + (8 + 2 * sLen + 2 * n + 2 * m) by
      rw [show outAll + (8 + 2 * sLen + 2 * n + 2 * m) = outAll + 8 + sLen + (sLen + 2 * n + 2 * m) by ring]
      exact Nat.le_add_right _ _) b2
  · exact lt_of_le_of_lt (show outAll + 8 + sLen + sLen ≤ outAll + (8 + 2 * sLen + 2 * n + 2 * m) by
      rw [show outAll + (8 + 2 * sLen + 2 * n + 2 * m) = outAll + 8 + sLen + sLen + (2 * n + 2 * m) by ring]
      exact Nat.le_add_right _ _) b2

private lemma sc_single_ftPre {x : StripCutsSingleInput} (hPre : StripCutsSinglePre x) (rem : ℕ) :
    FlatTransPre ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, rem⟩ := by
  obtain ⟨hS, hCyl, hp5, hn2, hOT, hord, hnoKp, _, _, _, _, hMCI_len, hMCI_iff⟩ := hPre.holds
  have hp3_pos : 125 ≤ x.p ^ 3 := sc_p3_pos hp5
  have hz_ord : 97 * x.p ^ 3 * ((8 * x.p ^ 3 + 1) * x.nTarget + 40) ≤ x.P.paths.length := by
    have h1 := sc_lemma106_order_bound (p := x.p) (n := x.nTarget) (f := 1) hn2 (by wr_omega)
    dsimp only [lemma106B] at h1
    have h2 : 97 * x.p ^ 3 * ((8 * x.p ^ 3 + 1) * x.nTarget + 40) ≤
        97 * x.p ^ 3 * ((1 * (8 * x.p ^ 3) + 1) * x.nTarget + 1 * (8 * x.p ^ 3) + 40) :=
      Nat.mul_le_mul_left _ (by rw [one_mul]; wr_omega)
    exact le_trans (le_trans h2 h1) hord
  refine ⟨⟨hS, hCyl, hOT, hp5, ?_, by simp [lemma106L], hz_ord, hnoKp, hMCI_len, hMCI_iff⟩⟩
  dsimp only
  have : 1 * x.nTarget ≤ (8 * x.p ^ 3 + 1) * x.nTarget := Nat.mul_le_mul_right _ (by wr_omega)
  wr_omega

private lemma sc_single_scanPre {x : StripCutsSingleInput} (hPre : StripCutsSinglePre x)
    {M_Z : List ℕ} {Q_orig : Transaction} {XQ YQ : List ℕ}
    (hFT : FlatTransPost ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, 0⟩
      M_Z Q_orig XQ YQ) :
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let M_G := flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0)
    ScanGuardBlocksPre ⟨x.S, Z, XQ, YQ, Q_orig, M_Z, M_G, x.nTarget, 8 * x.p ^ 3, x.S.sites.length⟩ := by
  obtain ⟨hS, hCyl, _, hn2, hOT, _, _, _, _, _, _, _, _⟩ := hPre.holds
  obtain ⟨hMZlen, _, hZ_CI0, hQall_len, _, hQall_props, _, _, _,
    hXall_sub, hYall_sub, hXall_nd, hYall_nd, _, hends, hmonoX, hantiY, hPl, hIso, hFlat⟩ := hFT.holds
  dsimp only at hMZlen hZ_CI0 hQall_len hQall_props hXall_sub hYall_sub hXall_nd hYall_nd
  dsimp only at hends hmonoX hantiY hPl hIso hFlat
  have hXall_le : XQ.length ≤ x.S.sites.length := by
    have hsubS : XQ.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (isSegmentList_subset hOT.1.2.2.1 v (hXall_sub.subset (List.mem_toFinset.mp hv)))
    have hcard := Finset.card_le_card hsubS
    rw [List.toFinset_card_of_nodup hXall_nd, List.toFinset_card_of_nodup hS.2.1] at hcard; exact hcard
  have hYall_le : YQ.length ≤ x.S.sites.length := by
    have hsubS : YQ.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (isSegmentList_subset hOT.1.2.2.2.1 v (hYall_sub.subset (List.mem_toFinset.mp hv)))
    have hcard := Finset.card_le_card hsubS
    rw [List.toFinset_card_of_nodup hYall_nd, List.toFinset_card_of_nodup hS.2.1] at hcard; exact hcard
  have hXall_lt : ∀ v ∈ XQ, v < x.S.graph.n := fun v hv =>
    hS.2.2 v (isSegmentList_subset hOT.1.2.2.1 v (hXall_sub.subset hv))
  have hYall_lt : ∀ v ∈ YQ, v < x.S.graph.n := fun v hv =>
    hS.2.2 v (isSegmentList_subset hOT.1.2.2.2.1 v (hYall_sub.subset hv))
  have hZ_sites : ∀ z ∈ (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0, z ∉ x.S.sites :=
    fun z hz => (sc_ci0_misses_penultimate_and_sites x.T hCyl x.arcChoice x.hN (hZ_CI0 z hz)).1
  have hMG_len : (flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0)).length = x.S.graph.n := by
    rw [flatMarkPathsVerts_length, List.length_replicate]
  exact ⟨⟨hS, hZ_sites, hMZlen, sc_markSet_filter_eq hMZlen, hMG_len,
    hXall_nd, hYall_nd, hXall_le, hYall_le, hXall_lt, hYall_lt, hn2, by dsimp only; wr_omega,
    hQall_props, hends, hmonoX, hantiY, hPl, hIso, hFlat⟩⟩

private lemma sc_single_exZero {x : StripCutsSingleInput} (hPre : StripCutsSinglePre x)
    {M_Z : List ℕ} {Q_orig : Transaction} {XQ YQ : List ℕ}
    (hFT : FlatTransPost ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, 0⟩
      M_Z Q_orig XQ YQ)
    {marks : List ℕ}
    (hScan : ScanGuardBlocksPost ⟨x.S, (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0,
      XQ, YQ, Q_orig, M_Z, flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0),
      x.nTarget, 8 * x.p ^ 3, x.S.sites.length⟩ marks) :
    ∃ j < marks.length, marks.getD j 0 = 0 := by
  obtain ⟨hS, _, _, hn2, _, _, _, hgd_p, hgd_disj, hgd_miss, hgd_ends, _, _⟩ := hPre.holds
  obtain ⟨_, hZcard, _, hQall_len, _, _, hQall_orig, _, _,
    hXall_sub, hYall_sub, _, _, _, hends, hmonoX, hantiY, hPl, hIso, hFlat⟩ := hFT.holds
  dsimp only at hZcard hQall_len hQall_orig hXall_sub hYall_sub hends hmonoX hantiY hPl hIso hFlat
  have hMarks_len : marks.length = 8 * x.p ^ 3 + 1 := hScan.holds.1
  obtain ⟨b, hb_miss⟩ := sc_single_blocks_exist_guard_free hS hn2 (le_of_lt hZcard) hXall_sub hYall_sub
    (by wr_omega) hQall_orig hPl hIso hFlat hends hmonoX hantiY
    x.guards.paths hgd_p hgd_disj hgd_miss hgd_ends
  refine ⟨b.1, by wr_omega, (hScan.holds.2 b.1 b.2).mpr fun v hv hvSt => ?_⟩
  by_contra hnz
  dsimp only at hv hvSt hnz
  have hnz' : (flatMarkPathsVerts x.guards.paths (List.replicate x.S.graph.n 0)).getD v 0 ≠ 0 := hnz
  rw [flatMarkPathsVerts_getD_ne_zero_iff x.guards.paths (List.replicate x.S.graph.n 0)
    (by rw [List.length_replicate]; exact hv)] at hnz'
  rcases hnz' with hrep | ⟨gd, hgd, hvgd⟩
  · have : (List.replicate x.S.graph.n 0).getD v 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
    exact hrep this
  · rw [Nat.add_sub_cancel_left] at hvSt
    exact hb_miss gd hgd v hvgd hvSt

private instance sc_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

private instance sc_affine_adj {o e n : ℕ} {adj : ℕ → List ℕ} : Affine (Assn.adj o e n adj) :=
  ⟨by unfold Assn.adj; exact (Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)⟩

private def scPack1 (A : Assn) : Assn := A
private lemma scPack1_in (A : Assn) : A = scPack1 A := rfl
private lemma scPack1_out (A : Assn) : scPack1 A = A := rfl
private instance scPack1_affine {A : Assn} [h : Affine A] : Affine (scPack1 A) := h
attribute [local irreducible] scPack1

private lemma sc_single_hp0_eq {curHp outAll ftWs incBuf mG blkHit scrOut extWs drawWs hdr
    n m sLen pw txLen r0Len p : ℕ}
    (houtAll : outAll = curHp + txLen)
    (hftWs : ftWs = outAll + 8 + 2 * sLen + 2 * n + 2 * m)
    (hincBuf : incBuf = ftWs + 75 * n + 38 * m + 2 * sLen + 8 * pw + txLen + 2 * r0Len + 194 * p ^ 3 + 51)
    (hmG : mG = incBuf + n + 1 + 4 * m)
    (hblkHit : blkHit = mG + n)
    (hscrOut : scrOut = blkHit + 8 * p ^ 3 + 1)
    (hextWs : extWs = scrOut + 2 * sLen + 2 + n + m)
    (hdrawWs : drawWs = extWs + 8 * n + 3 * m + 10)
    (hhdr : hdr = drawWs + n + 4 * m + 2 * sLen + 5) :
    curHp + stripSingleWorkSpace n m sLen pw txLen r0Len p = hdr + 4 := by
  simp only [stripSingleWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
    stripScanOutSpace, stripExtractSpace, flatDrawStripSocSpace]
  rw [hhdr, hdrawWs, hextWs, hscrOut, hblkHit, hmG, hincBuf, hftWs, houtAll]; ring

private lemma sc_single_ws_split_packed {curHp outAll ftWs incBuf mG blkHit scrOut extWs drawWs hdr
    n m sLen pw txLen r0Len p ftSlot emSlot extraHp rem total : ℕ}
    (htot : total = stripSingleWorkSpace n m sLen pw txLen r0Len p +
      (ftSlot + (emSlot + (extraHp + rem))))
    (houtAll : outAll = curHp + txLen)
    (hftWs : ftWs = outAll + 8 + 2 * sLen + 2 * n + 2 * m)
    (hincBuf : incBuf = ftWs + 75 * n + 38 * m + 2 * sLen + 8 * pw + txLen + 2 * r0Len + 194 * p ^ 3 + 51)
    (hmG : mG = incBuf + n + 1 + 4 * m)
    (hblkHit : blkHit = mG + n)
    (hscrOut : scrOut = blkHit + 8 * p ^ 3 + 1)
    (hextWs : extWs = scrOut + 2 * sLen + 2 + n + m)
    (hdrawWs : drawWs = extWs + 8 * n + 3 * m + 10)
    (hhdr : hdr = drawWs + n + 4 * m + 2 * sLen + 5) :
    Assn.free curHp total ≤
      Assn.free curHp txLen *
      Assn.block outAll (flatBlockOutSpace n m sLen) *
      Assn.free ftWs (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free (hdr + 4) (ftSlot + (emSlot + (extraHp + rem))) *
      scPack1 (Assn.free incBuf (n + 1 + 4 * m) * Assn.free mG n * Assn.block hdr 4) *
      scPack1 (Assn.block blkHit (8 * p ^ 3 + 1) * Assn.block scrOut (stripScanOutSpace n m sLen) *
        Assn.block extWs (stripExtractSpace n m)) *
      scPack1 (Assn.free drawWs (flatDrawStripSocSpace n m sLen sLen)) := by
  have e_outAll : curHp + txLen = outAll := houtAll.symm
  have e_ftWs : outAll + flatBlockOutSpace n m sLen = ftWs := by
    simp only [flatBlockOutSpace]; rw [hftWs]; ring
  have e_incBuf : ftWs + flatTransWorkSpace n m sLen pw txLen r0Len p = incBuf := by
    simp only [sc_flatTransWorkSpace_eq]; rw [hincBuf]; ring
  have e_mG : incBuf + (n + 1 + 4 * m) = mG := by rw [hmG]; ring
  have e_blkHit : mG + n = blkHit := hblkHit.symm
  have e_scrOut : blkHit + (8 * p ^ 3 + 1) = scrOut := by rw [hscrOut]; ring
  have e_extWs : scrOut + stripScanOutSpace n m sLen = extWs := by
    simp only [stripScanOutSpace]; rw [hextWs]; ring
  have e_drawWs : extWs + stripExtractSpace n m = drawWs := by
    simp only [stripExtractSpace]; rw [hdrawWs]; ring
  have e_hdr : drawWs + flatDrawStripSocSpace n m sLen sLen = hdr := by
    simp only [flatDrawStripSocSpace]; rw [hhdr]; ring
  have e_hp0 := sc_single_hp0_eq houtAll hftWs hincBuf hmG hblkHit hscrOut hextWs hdrawWs hhdr
  rw [htot, sc_free_split, sc_single_ws_split curHp n m sLen pw txLen r0Len p]
  rw [e_outAll, e_ftWs, e_incBuf, e_mG, e_blkHit, e_scrOut, e_extWs, e_drawWs, e_hdr, e_hp0,
      scPack1_out, scPack1_out, scPack1_out]
  have hL : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Assn,
      a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 =
      (a0 * a1 * a2 * a10) * (a3 * a4 * a9) * (a5 * a6 * a7) * a8 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10; ac_rfl
  rw [hL]
  have h1 : Assn.free curHp txLen * Assn.free outAll (flatBlockOutSpace n m sLen) *
      Assn.free ftWs (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free (hdr + 4) (ftSlot + (emSlot + (extraHp + rem))) ≤
      Assn.free curHp txLen * Assn.block outAll (flatBlockOutSpace n m sLen) *
      Assn.free ftWs (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free (hdr + 4) (ftSlot + (emSlot + (extraHp + rem))) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (sc_free_le_block _ _)) le_rfl) le_rfl
  have h2 : Assn.free incBuf (n + 1 + 4 * m) * Assn.free mG n * Assn.free hdr 4 ≤
      Assn.free incBuf (n + 1 + 4 * m) * Assn.free mG n * Assn.block hdr 4 :=
    Assn.mul_le_mul_of_le le_rfl (sc_free_le_block _ _)
  have h3 : Assn.free blkHit (8 * p ^ 3 + 1) * Assn.free scrOut (stripScanOutSpace n m sLen) *
      Assn.free extWs (stripExtractSpace n m) ≤
      Assn.block blkHit (8 * p ^ 3 + 1) * Assn.block scrOut (stripScanOutSpace n m sLen) *
      Assn.block extWs (stripExtractSpace n m) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (sc_free_le_block _ _) (sc_free_le_block _ _)) (sc_free_le_block _ _)
  have hR : (Assn.free curHp txLen * Assn.block outAll (flatBlockOutSpace n m sLen) *
      Assn.free ftWs (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free (hdr + 4) (ftSlot + (emSlot + (extraHp + rem)))) *
      (Assn.free incBuf (n + 1 + 4 * m) * Assn.free mG n * Assn.block hdr 4) *
      (Assn.block blkHit (8 * p ^ 3 + 1) * Assn.block scrOut (stripScanOutSpace n m sLen) *
      Assn.block extWs (stripExtractSpace n m)) *
      Assn.free drawWs (flatDrawStripSocSpace n m sLen sLen) =
      Assn.free curHp txLen * Assn.block outAll (flatBlockOutSpace n m sLen) *
      Assn.free ftWs (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free (hdr + 4) (ftSlot + (emSlot + (extraHp + rem))) *
      (Assn.free incBuf (n + 1 + 4 * m) * Assn.free mG n * Assn.block hdr 4) *
      (Assn.block blkHit (8 * p ^ 3 + 1) * Assn.block scrOut (stripScanOutSpace n m sLen) *
      Assn.block extWs (stripExtractSpace n m)) *
      Assn.free drawWs (flatDrawStripSocSpace n m sLen sLen) := by simp only [mul_assoc]
  rw [← hR]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3) le_rfl

private lemma sc1_generalize_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q = Q' → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

set_option maxHeartbeats 1200000 in
/-- Unified symbolic-execution verification of `stripCutsSingle` on fixed concrete inputs,
instantiated once for the planar case (`stripCutsSingle_meets`) and once for the crosscap case
(`ccStripCutsSingle_meets`). -/
theorem stripCutsSingle_meets_core {w C_disk : ℕ} {CFac : ℕ → ℕ}
    {S : Society} {sitesIn X Y_in : List ℕ} {P : Transaction} {r0Verts : List ℕ}
    {guards : Transaction} {M_CI0 : List ℕ} {p nTarget rem : ℕ}
    {Pre : Prop} {FTPre : ℕ → Prop}
    {FTPost : List ℕ → Transaction → List ℕ → List ℕ → Prop}
    {Post : List ℕ → Transaction → List ℕ → List ℕ → Prop}
    {postY : List ℕ → List ℕ} {prog : Program}
    {f findFlatP incBuildP markAllVertsP scanBlocksP guardScanP extractTxP emitDrawnP : ℕ}
    (hp : prog.procs[f]? = some (stripCutsSingle findFlatP incBuildP markAllVertsP scanBlocksP
      guardScanP extractTxP emitDrawnP))
    (hft : Meets w prog findFlatP ((stripSingleCoreFtSpec w C_disk S sitesIn X Y_in P r0Verts M_CI0
      p nTarget FTPre FTPost postY).withCost fun _ _ =>
        flatTransFactor C_disk p * (S.size + P.encode.length + r0Verts.length + 1)))
    (hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hmv : Meets w prog markAllVertsP ((flatMarkAllPathsVertsSpec w).withCost fun x _ => 360 * x.1.encode.length + 80))
    (hscan : Meets w prog scanBlocksP ((stripScanGuardBlocksSpec w).withCost fun x _ =>
      stripScanBlocksCost x.zCnt x.S.graph.n x.S.graph.m x.sLen x.Qall_orig.encode.length))
    (hgsc : Meets w prog guardScanP ((stripGuardScanSpec w).withCost fun marks _ => 20 * marks.length + 40))
    (hext : Meets w prog extractTxP ((flatExtractTxSliceSpec w).withCost fun x _ => 200 * x.1.encode.length + 200))
    (hemit : Meets w prog emitDrawnP ((stripEmitDrawnSubstripSpec w C_disk).withCost fun x _ =>
      stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length))
    (hbnd : BoxSingleBounds C_disk CFac)
    (hhyp : StripSingleCoreHyp S sitesIn P guards p nTarget Pre FTPre FTPost Post postY) :
    Meets w prog f (stripSingleCoreSpec w CFac S sitesIn X Y_in P r0Verts guards M_CI0
      p nTarget rem Pre Post postY) := by
  have hbox : BoxSingleCoreProcs w C_disk S sitesIn X Y_in P r0Verts M_CI0 p nTarget
      FTPre FTPost postY prog findFlatP incBuildP markAllVertsP scanBlocksP guardScanP
      extractTxP emitDrawnP := ⟨hft, hinc, hmv, hscan, hgsc, hext, hemit⟩
  clear hft hinc hmv hscan hgsc hext hemit
  sep_enter _ with hPre hFit
  refine sc1_generalize_post fun postFn hPost => ?_
  have hPreB := hhyp.hPreBasic hPre
  obtain ⟨hp2_lt_w, hp3_lt_w, hw'_lt_w, hw3, hsp_le', hhp_ws_exp⟩ :=
    sc_single_setup_core hbnd.hSpace hPreB.2.1 hPreB.2.2.1 hPreB.2.2.2.1 hFit
  have hGenc_len : S.graph.encode.length = 2 + (S.graph.m + S.graph.m) :=
    sc_graph_encode_len S.graph
  have hG0 : S.graph.encode[0]'(by wr_omega) = S.graph.n := rfl
  have hG1 : S.graph.encode[1]'(by wr_omega) = S.graph.m := rfl
  have htx_pos : 0 < P.encode.length := by simp [Transaction.encode]
  have htx0 : P.encode[0]'htx_pos = P.paths.length := rfl
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_mul_lt : p * p * p < 2 ^ w := by rw [← hp3_eq]; exact hp3_lt_w
  -- Pack unused atoms during header loads & pointer arithmetic
  sep_apply (scPack1_in (Assn.list sp sitesIn * Assn.list xp X * Assn.list yp Y_in *
    Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 * Assn.free mzOut S.graph.n))
  sep_apply (scPack1_in (Assn.list gd guards.encode))
  sep_apply (scPack1_in (Assn.free qOut P.encode.length))
  sep_apply (scPack1_in (Assn.block outBuf (flatBlockOutSpace S.graph.n S.graph.m S.sites.length)))
  sep_step; rw [hG0] at hn; subst hn
  sep_step; rw [hG1] at hm; subst hm
  sep_step; rw [htx0] at hpw; subst hpw
  sep_apply (scPack1_in (Assn.list g S.graph.encode * Assn.list tx P.encode *
    Assn.free curHp (CFac p * stripSingleInputSize S P r0Verts.length guards + rem)))
  sep_step -- p3
  have hp3_1_eq : p3 = p ^ 3 := by rw [hp3_eq, hp3]
  subst hp3_1_eq
  sep_step -- zCnt
  subst hzCnt
  sep_step -- wPrime
  subst hwPrime
  -- Pointer arithmetic (only 5 packed boxes in heap!)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Unpack Phase-1 atoms & split `Assn.free curHp (CFac p * inSz + rem)` in one packed step
  sep_apply (scPack1_out (Assn.list g S.graph.encode * Assn.list tx P.encode *
    Assn.free curHp (CFac p * stripSingleInputSize S P r0Verts.length guards + rem)))
  sep_apply (scPack1_out (Assn.list sp sitesIn * Assn.list xp X * Assn.list yp Y_in *
    Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 * Assn.free mzOut S.graph.n))
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let pw := P.paths.length
  let txLen := P.encode.length
  let r0Len := r0Verts.length
  let gdLen := guards.encode.length
  obtain ⟨extraHp, hextraHp⟩ := Nat.exists_eq_add_of_le hsp_le'
  have hfree_total : CFac p * stripSingleInputSize S P r0Len guards + rem =
      stripSingleWorkSpace n m sLen pw txLen r0Len p +
      (flatTransHeapSlot C_disk n m sLen p + (C_disk * (n + m + sLen + 1) + (extraHp + rem))) := by
    dsimp only [n, m, sLen, pw, txLen, r0Len]; wr_linarith only [hextraHp]
  have e_hp0 : curHp + stripSingleWorkSpace n m sLen pw txLen r0Len p = hdr + 4 :=
    sc_single_hp0_eq houtAll hftWs hincBuf hmG hblkHit hscrOut hextWs hdrawWs hhdr
  sep_apply (sc_single_ws_split_packed hfree_total houtAll hftWs hincBuf hmG hblkHit hscrOut hextWs hdrawWs hhdr)
  obtain ⟨hgfit, hspfit, hxpfit, hypfit, htxfit, hr0fit, hmcifit, hgdfit, hmzfit, hqoutfit,
    houtfit, hhpfit, hpwfit, _⟩ := hFit
  -- 1. `findFlatP`
  obtain ⟨hqall_fit, houtAll_fit, hftWs_fit, hinc_fit, hdeg_fit, hadj_fit, hxall_max_fit,
    hyall_max_fit, hmG_fit, hblk_max_fit, hscr_fit, hextWs_fit, hdrawWs_fit, hhdr_fit⟩ :=
    sc_single_ptr_bounds houtAll hftWs hincBuf hmG hblkHit hscrOut hextWs hdrawWs hhdr hhp_ws_exp
  have hhp0_fit : (hdr + 4) + flatTransHeapSlot C_disk S.graph.n S.graph.m S.sites.length p +
      (C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem)) < 2 ^ w := by
    dsimp only [n, m, sLen, pw, txLen, r0Len] at e_hp0 hfree_total
    wr_linarith only [hhpfit, e_hp0, hfree_total]
  have hw1 : 1 < 2 ^ w := Nat.lt_trans (by decide) hw3
  let ftRem : ℕ := C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem)
  have hFTPre : FTPre ftRem := hhyp.hFTPre ftRem hPre
  have hft := hbox.hft
  sep_step from ftRem with hFTPost hhp1_le
  clear hft hFTPre houtAll_fit hftWs_fit hhp0_fit
  wr_set Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
  obtain ⟨hQall_len, hQall_enc⟩ := hhyp.hFTPostLen M_Z Q_orig XQ YQ hFTPost
  -- Pack finished read-only inputs (`sp, xp, yp, tx, r0Ptr, mci`), dead `ftWs`/`qall` tail, and `hp1`
  sep_apply (scPack1_in (Assn.list sp sitesIn * Assn.list xp X * Assn.list yp Y_in *
    Assn.list tx P.encode * Assn.list r0Ptr r0Verts * Assn.list mci M_CI0))
  sep_apply (scPack1_in (Assn.block ftWs (flatTransWorkSpace n m sLen pw txLen r0Len p) *
    Assn.block (curHp + Q_orig.encode.length) (txLen - Q_orig.encode.length)))
  sep_apply (scPack1_in (Assn.free hp1 ftRem))
  sep_apply (scPack1_in (Assn.list mzOut M_Z * Assn.list curHp Q_orig.encode *
    flatBlockHitOut outAll hp1 S Z (canonicalLiftTx S.graph Z Q_orig) XQ (postY YQ)))
  sep_apply (scPack1_out (Assn.free incBuf (n + 1 + 4 * m) * Assn.free mG n * Assn.block hdr 4))
  -- 2. `incBuildP(g, incBuf)`
  have hGvalid : S.graph.IsValid := hPreB.1
  have hinc_free : Assn.free incBuf (n + 1 + 4 * m) =
      Assn.free incBuf (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m) + 0) :=
    congrArg (Assn.free incBuf) (by dsimp only [n, m]; wr_omega)
  sep_apply hinc_free
  have hinc := hbox.hinc
  unfold incBuildSpec incAssn Assn.tank at hinc
  sep_step from (S.graph, 0)
  clear hinc hinc_fit hGvalid
  have hinc0 : Assn.free (incBuf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m))) 0 = 1 := by
    simp [Assn.free]
  sep_apply hinc0
  -- 3. `markAllVertsP(gd, mG, hdr)`
  sep_apply (scPack1_out (Assn.list gd guards.encode))
  have hmG_init : Assn.free mG n = Assn.list mG (List.replicate S.graph.n 0) := rfl
  sep_apply hmG_init
  have hgd_lt : ∀ q ∈ guards.paths, ∀ v ∈ q.verts, v < (List.replicate S.graph.n 0).length := fun q hq v hv => by
    rw [List.length_replicate]; exact hPreB.2.2.2.2 q hq v hv
  have hmv := hbox.hmv
  sep_step from (guards, List.replicate S.graph.n 0)
  clear hmv hgd_lt hPreB
  sep_apply (scPack1_in (Assn.list gd guards.encode))
  sep_apply (scPack1_in (Assn.block hdr 4))
  wr_set M_G := flatMarkPathsVerts guards.paths (List.replicate S.graph.n 0)
  -- 4. Extract `(XQ, postY YQ)` boundary arrays from `outAll`
  sep_apply (scPack1_out (Assn.list mzOut M_Z * Assn.list curHp Q_orig.encode *
    flatBlockHitOut outAll hp1 S Z (canonicalLiftTx S.graph Z Q_orig) XQ (postY YQ)))
  sep_apply (scPack1_out (Assn.block blkHit (8 * p ^ 3 + 1) * Assn.block scrOut (stripScanOutSpace n m sLen) *
    Assn.block extWs (stripExtractSpace n m)))
  sep_apply (flatBlockHitOut_to_banks_gc outAll hp1 S Z (canonicalLiftTx S.graph Z Q_orig) XQ (postY YQ))
  sep_step; sep_step; sep_step; sep_step
  -- 5. `scanBlocksP` on `⟨S.graph, sitesIn⟩`
  let Swork : Society := ⟨S.graph, sitesIn⟩
  let scanIn : ScanGuardBlocksInput := ⟨Swork, Z, XQ, postY YQ, Q_orig, M_Z, M_G, nTarget, 8 * p ^ 3, S.sites.length⟩
  have hScanPre : ScanGuardBlocksPre scanIn := hhyp.hScanPre M_Z Q_orig XQ YQ hPre hFTPost
  have hXQ_le : XQ.length ≤ S.sites.length := hScanPre.holds.2.2.2.2.2.2.2.1
  have hYQ_le : (postY YQ).length ≤ S.sites.length := hScanPre.holds.2.2.2.2.2.2.2.2.1
  have hxall_fit : (outAll + 8) + XQ.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hXQ_le _) hxall_max_fit
  have hyall_fit : yallPtr + (postY YQ).length < 2 ^ w := by
    rw [hyallPtr]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hYQ_le _) hyall_max_fit
  have hqorig_fit : curHp + Q_orig.encode.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hQall_enc _) hqall_fit
  have hqall_len_fit : Q_orig.paths.length + 1 < 2 ^ w := by rw [hQall_len]; exact hw'_lt_w
  have hzCnt_fit : 8 * p ^ 3 + 1 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hblk_max_fit
  have hScanFit : ScanGuardBlocksFit w scanIn g incBuf (incBuf + S.graph.n + 1) (outAll + 8) yallPtr
      curHp mzOut mG blkHit scrOut extWs :=
    ⟨⟨hgfit, hdeg_fit, hadj_fit, hxall_fit, hyall_fit, hqorig_fit, hmzfit, hmG_fit,
      hblk_max_fit, hscr_fit, hextWs_fit, hqall_len_fit, hzCnt_fit, hw1⟩⟩
  have hscan := hbox.hscan
  sep_step from scanIn with _ hScanPost
  clear hscan hScanFit hScanPre hmG_fit hscr_fit hqall_len_fit hzCnt_fit
  -- Pack dead `mG`, `scrOut` and idle emit inputs during `guardScanP` + `extractTxP`
  sep_apply (scPack1_in (Assn.list mG M_G * Assn.block scrOut (stripScanOutSpace n m sLen)))
  sep_apply (scPack1_in (Assn.list g S.graph.encode * Assn.adj incBuf (incBuf + S.graph.n + 1) S.graph.n (incNbrList S.graph) *
    Assn.list (outAll + 8) XQ * Assn.list yallPtr (postY YQ) * Assn.list mzOut M_Z *
    Assn.block extWs (stripExtractSpace n m)))
  -- 6. `guardScanP(blkHit, zCnt + 1)`
  have hMarks_len : marks.length = 8 * p ^ 3 + 1 := hScanPost.holds.1
  have hExZero : ∃ j < marks.length, marks.getD j 0 = 0 :=
    hhyp.hExZero M_Z Q_orig XQ YQ marks hPre hFTPost hScanPost
  have hblk_fit : blkHit + marks.length < 2 ^ w := by rw [hMarks_len]; exact hblk_max_fit
  have hgsc := hbox.hgsc
  sep_step from marks with _ hwin_lt hwin_zero _
  clear hgsc hExZero hblk_fit hblk_max_fit
  sep_apply (scPack1_in (Assn.list blkHit marks))
  have hwinHi_le : winB * nTarget + nTarget ≤ Q_orig.paths.length := by
    have h1 : (winB + 1) * nTarget ≤ (8 * p ^ 3 + 1) * nTarget :=
      Nat.mul_le_mul_right _ (by rw [← hMarks_len]; exact hwin_lt)
    rw [Nat.add_mul, one_mul, ← hQall_len] at h1; exact h1
  have hwinHi_lt : winB * nTarget + nTarget < 2 ^ w :=
    Nat.lt_of_le_of_lt hwinHi_le (by rw [hQall_len]; exact Nat.lt_of_succ_lt hw'_lt_w)
  have hwinLo_lt : winB * nTarget < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hwinHi_lt
  -- 7. `winLo := winB * nTarget`; `winHi := winLo + nTarget`; `extractTxP`
  sep_step
  sep_step; subst hwinHi
  sep_apply (scPack1_out (Assn.free qOut P.encode.length))
  sep_apply (scPack1_out (Assn.block hdr 4))
  have hqOut_init : Assn.free qOut P.encode.length = Assn.list qOut (List.replicate P.encode.length 0) := rfl
  sep_apply hqOut_init
  have hqorig_le_rep : Q_orig.encode.length ≤ (List.replicate P.encode.length 0).length := by simp [hQall_enc]
  have hqout_rep_fit : qOut + (List.replicate P.encode.length 0).length < 2 ^ w := by simp [hqoutfit]
  have hext := hbox.hext
  sep_step from (Q_orig, winB * nTarget, winB * nTarget + nTarget, List.replicate P.encode.length 0)
  clear hext hqorig_le_rep hqout_rep_fit hhdr_fit
  -- Pack finished `qOut` + `qOut` tail & dead `hdr`; unpack emit atoms
  let Q_win_orig : Transaction := ⟨(Q_orig.paths.drop (winB * nTarget)).take (winB * nTarget + nTarget - winB * nTarget)⟩
  have hqtail_blk : Assn.list (qOut + Q_win_orig.encode.length)
      ((List.replicate txLen 0).drop Q_win_orig.encode.length) ≤
      Assn.block (qOut + Q_win_orig.encode.length) (txLen - Q_win_orig.encode.length) :=
    Assn.list_le_block (by simp)
  sep_apply hqtail_blk
  sep_apply (scPack1_in (Assn.list qOut Q_win_orig.encode *
    Assn.block (qOut + Q_win_orig.encode.length) (txLen - Q_win_orig.encode.length)))
  sep_apply (scPack1_in (Assn.block hdr 4))
  sep_apply (scPack1_out (Assn.list g S.graph.encode * Assn.adj incBuf (incBuf + S.graph.n + 1) S.graph.n (incNbrList S.graph) *
    Assn.list (outAll + 8) XQ * Assn.list yallPtr (postY YQ) * Assn.list mzOut M_Z *
    Assn.block extWs (stripExtractSpace n m)))
  sep_apply (scPack1_out (Assn.block outBuf (flatBlockOutSpace S.graph.n S.graph.m S.sites.length)))
  sep_apply (scPack1_out (Assn.free drawWs (flatDrawStripSocSpace n m sLen sLen)))
  sep_apply (scPack1_out (Assn.free hp1 ftRem))
  -- 8. `emitDrawnP`
  obtain ⟨YQ_out, hFinalPost, hEmitPre0, hHitEq⟩ :=
    hhyp.hBuildPost M_Z Q_orig XQ YQ marks winB hPre hFTPost hScanPost (hMarks_len ▸ hwin_lt) hwin_zero
  clear hScanPost
  let emitIn : EmitSubstripInput :=
    ⟨⟨Swork, Z, XQ, postY YQ, Q_orig, winB * nTarget, winB * nTarget + nTarget, M_Z, S.sites.length⟩,
      extraHp + rem⟩
  have hEmitPre : EmitSubstripPre emitIn := ⟨hEmitPre0.holds⟩
  have hhp1_emit_fit : hp1 + C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem) < 2 ^ w := by
    have h1 : hp1 + C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem) ≤
        (hdr + 4) + flatTransHeapSlot C_disk S.graph.n S.graph.m S.sites.length p +
        C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem) :=
      Nat.add_le_add_right (Nat.add_le_add_right hhp1_le _) _
    have h2 : (hdr + 4) + flatTransHeapSlot C_disk S.graph.n S.graph.m S.sites.length p +
        C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem) =
        curHp + CFac p * stripSingleInputSize S P r0Len guards + rem := by
      dsimp only [n, m, sLen, pw, txLen, r0Len] at e_hp0 hfree_total
      wr_linarith only [e_hp0, hfree_total]
    rw [h2] at h1
    exact Nat.lt_of_le_of_lt h1 hhpfit
  have hEmitFit : EmitSubstripFit w C_disk emitIn g incBuf (incBuf + S.graph.n + 1) (outAll + 8) yallPtr
      curHp mzOut outBuf extWs drawWs hp1 :=
    ⟨⟨hgfit, hdeg_fit, hadj_fit, hxall_fit, hyall_fit, hqorig_fit, hmzfit, houtfit,
      hextWs_fit, hdrawWs_fit, hhp1_emit_fit, hw1⟩⟩
  have hemit := hbox.hemit
  sep_step from emitIn with _ hnewHp_le
  clear hemit hbox hEmitFit hEmitPre hEmitPre0 hdeg_fit hadj_fit hxall_fit hyall_fit hqorig_fit
    hextWs_fit hdrawWs_fit hhp1_emit_fit hqall_fit hxall_max_fit hyall_max_fit
  -- Finalize output memory and credits
  sep_apply (hHitEq outBuf newHp)
  have hfree_drop : Assn.free newHp (extraHp + rem) =
      Assn.free newHp rem * Assn.free (newHp + rem) extraHp := by
    rw [Nat.add_comm, sc_free_split]
  sep_apply hfree_drop
  sep_apply (scPack1_out (Assn.list sp sitesIn * Assn.list xp X * Assn.list yp Y_in *
    Assn.list tx P.encode * Assn.list r0Ptr r0Verts * Assn.list mci M_CI0))
  sep_apply (scPack1_out (Assn.list gd guards.encode))
  sep_apply (scPack1_out (Assn.list qOut Q_win_orig.encode *
    Assn.block (qOut + Q_win_orig.encode.length) (txLen - Q_win_orig.encode.length)))
  have hnewHp_bound : newHp ≤ curHp + CFac p * stripSingleInputSize S P r0Len guards := by
    have h1 : newHp ≤ (hdr + 4) + flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) :=
      le_trans hnewHp_le (Nat.add_le_add_right hhp1_le _)
    rw [← e_hp0, Nat.add_assoc, Nat.add_assoc] at h1
    exact le_trans h1 (Nat.add_le_add_left (by simpa [Nat.add_assoc] using hsp_le') curHp)
  have htime := hbnd.hTime p n m sLen txLen r0Len gdLen
  have hscan_le : stripScanBlocksCost (8 * p ^ 3) n m sLen Q_orig.encode.length ≤
      stripScanBlocksCost (8 * p ^ 3) n m sLen txLen := by
    simp only [stripScanBlocksCost, stripExtractCost]
    have : 500 * Q_orig.encode.length ≤ 500 * txLen := Nat.mul_le_mul_left _ hQall_enc
    have h1 := Nat.mul_le_mul_left (8 * p ^ 3 + 1) (show 1100 * n + 600 * m + 400 * sLen +
      500 * Q_orig.encode.length + 2500 + 60 * n + 140 ≤
      1100 * n + 600 * m + 400 * sLen + 500 * txLen + 2500 + 60 * n + 140 by wr_omega)
    wr_omega
  have hemit_le : stripEmitDrawnCost C_disk n m sLen Q_orig.encode.length ≤
      stripEmitDrawnCost C_disk n m sLen txLen := by
    simp only [stripEmitDrawnCost, stripExtractCost]; wr_omega
  have hft_le : flatTransFactor C_disk p * (S.size + txLen + r0Len + 1) ≤
      flatTransFactor C_disk p * (n + m + sLen + txLen + r0Len + 1) :=
    Nat.mul_le_mul_left _ (by simp only [Society.size, Graph.size, n, m]; wr_omega)
  clear houtAll hftWs hincBuf hmG hblkHit hscrOut hextWs hdrawWs hhdr hhp_ws_exp
    hgfit hspfit hxpfit hypfit htxfit hr0fit hmcifit hgdfit hmzfit hqoutfit houtfit hhpfit hpwfit
    e_hp0 hextraHp hfree_total hsp_le' hhp1_le hnewHp_le hXQ_le hYQ_le hwinLo_lt hwinHi_lt hwinHi_le
    hwin_lt hwin_zero hyallPtr hp2_lt_w hp3_lt_w hw'_lt_w hw3 hw1 hGenc_len hG0 hG1 htx_pos htx0
    hp3_eq hp3_mul_lt hPre hFTPost hQall_len hHitEq hhyp
  subst hPost
  sep_run
  dsimp only [stripSingleInputSize, ftRem, scanIn, emitIn, Swork,
    n, m, sLen, pw, txLen, r0Len, gdLen] at htime hft_le hscan_le hemit_le hQall_enc hMarks_len ⊢
  wr_omega

theorem stripCutsSingle_meets {w C_disk : ℕ} {prog : Program}
    {f findFlatP incBuildP markAllVertsP scanBlocksP guardScanP extractTxP emitDrawnP : ℕ}
    (hp : prog.procs[f]? = some (stripCutsSingle findFlatP incBuildP markAllVertsP scanBlocksP
      guardScanP extractTxP emitDrawnP))
    (hft : Meets w prog findFlatP ((flatTransSpec w C_disk).withCost fun x _ =>
      flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1)))
    (hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hmv : Meets w prog markAllVertsP ((flatMarkAllPathsVertsSpec w).withCost fun x _ => 360 * x.1.encode.length + 80))
    (hscan : Meets w prog scanBlocksP ((stripScanGuardBlocksSpec w).withCost fun x _ =>
      stripScanBlocksCost x.zCnt x.S.graph.n x.S.graph.m x.sLen x.Qall_orig.encode.length))
    (hgsc : Meets w prog guardScanP ((stripGuardScanSpec w).withCost fun marks _ => 20 * marks.length + 40))
    (hext : Meets w prog extractTxP ((flatExtractTxSliceSpec w).withCost fun x _ => 200 * x.1.encode.length + 200))
    (hemit : Meets w prog emitDrawnP ((stripEmitDrawnSubstripSpec w C_disk).withCost fun x _ =>
      stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length)) :
    Meets w prog f (stripCutsSingleSpec w (stripCutsFactor C_disk)) := by
  refine ⟨_, hp, fun x args => ?_⟩
  let r0Verts := (x.C ⟨0, by simp [lemma106L]⟩).verts
  let FTPre : ℕ → Prop := fun rem' =>
    FlatTransPre ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, rem'⟩
  let FTPost : List ℕ → Transaction → List ℕ → List ℕ → Prop := fun M_Z Q_orig XQ YQ =>
    FlatTransPost ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, 0⟩ M_Z Q_orig XQ YQ
  have hft' : Meets w prog findFlatP ((stripSingleCoreFtSpec w C_disk x.S x.S.sites x.X x.Y x.P
      r0Verts x.M_CI0 x.p x.nTarget FTPre FTPost id).withCost fun _ _ =>
        flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + r0Verts.length + 1)) :=
    sc_meets_reindex
      (fun rem' => (⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
        x.C, x.hN, x.P, x.X, x.Y, x.D⟩, x.p, (8 * x.p ^ 3 + 1) * x.nTarget, x.M_CI0⟩, rem'⟩ : FlatTransInput))
      (fun _ _ => by dsimp only [Spec.withCost, stripSingleCoreFtSpec, flatTransSpec, r0Verts, FTPre]; exact le_rfl)
      (fun _ _ _ => by
        dsimp only [Spec.withCost, stripSingleCoreFtSpec, flatTransSpec, r0Verts, FTPost]
        refine iSup_le fun g => iSup_le fun sp => iSup_le fun xp => iSup_le fun yp =>
          iSup_le fun tx => iSup_le fun r0Ptr => iSup_le fun mci => iSup_le fun mzOut =>
          iSup_le fun qOut => iSup_le fun outBuf => iSup_le fun ws => iSup_le fun hp =>
          iSup_le fun M_Z => iSup_le fun Q_orig => iSup_le fun XQ => iSup_le fun YQ =>
            Assn.le_iSup_of g (Assn.le_iSup_of sp (Assn.le_iSup_of xp (Assn.le_iSup_of yp
              (Assn.le_iSup_of tx (Assn.le_iSup_of r0Ptr (Assn.le_iSup_of mci (Assn.le_iSup_of mzOut
                (Assn.le_iSup_of qOut (Assn.le_iSup_of outBuf (Assn.le_iSup_of ws (Assn.le_iSup_of hp
                  (Assn.le_iSup_of M_Z (Assn.le_iSup_of Q_orig (Assn.le_iSup_of XQ (Assn.le_iSup_of YQ ?_)))))))))))))))
        repeat refine Assn.mul_le_mul_of_le ?_ le_rfl
        exact sc_pure_mono fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2.holds⟩, h3⟩)
      hft
  have hhyp : StripSingleCoreHyp x.S x.S.sites x.P x.guards x.p x.nTarget
      (StripCutsSinglePre x) FTPre FTPost (StripCutsSinglePost x) id :=
    ⟨fun hPre => by
        obtain ⟨hS, _, hp5, hn2, _, hord, _, hgd, _, _, _, _, _⟩ := hPre.holds
        exact ⟨hS.1, hp5, hn2, hord, fun g hg v hv => (hgd g hg).1.2.2.2.1 v hv⟩,
      fun rem' hPre => sc_single_ftPre hPre rem',
      fun _ _ _ _ hFT => ⟨hFT.holds.2.2.2.1, hFT.holds.2.2.2.2.1⟩,
      fun _ _ _ _ hPre hFT => sc_single_scanPre hPre hFT,
      fun _ _ _ _ _ hPre hFT hScan => sc_single_exZero hPre hFT hScan,
      fun _ _ _ _ _ _ hPre hFT hScan hlt hzero =>
        let ⟨hPost, hEmit⟩ := sc_single_build_post hPre hFT hScan (hScan.holds.1.symm ▸ hlt) hzero
        ⟨_, hPost, hEmit, fun _ _ => rfl⟩⟩
  have hcore := stripCutsSingle_meets_core (rem := x.rem) hp hft' hinc hmv hscan hgsc hext hemit
    (sc_boxSingleBounds_of C_disk (CFac := stripCutsFactor C_disk) fun p => by
      dsimp only [stripCutsFactor]
      exact Nat.mul_le_mul_right (p ^ 3 + 1) (by wr_omega))
    hhyp
  exact sc_tri_of_unit_meets x args hp
    (by
      dsimp only [stripCutsSingleSpec, stripSingleCoreSpec, StripSingleCoreFit, r0Verts]
      refine iSup_le fun g => iSup_le fun sp => iSup_le fun xp => iSup_le fun yp =>
        iSup_le fun tx => iSup_le fun r0Ptr => iSup_le fun mci => iSup_le fun gd =>
        iSup_le fun mzOut => iSup_le fun qOut => iSup_le fun outBuf => iSup_le fun curHp =>
          Assn.le_iSup_of g (Assn.le_iSup_of sp (Assn.le_iSup_of xp (Assn.le_iSup_of yp
            (Assn.le_iSup_of tx (Assn.le_iSup_of r0Ptr (Assn.le_iSup_of mci (Assn.le_iSup_of gd
              (Assn.le_iSup_of mzOut (Assn.le_iSup_of qOut (Assn.le_iSup_of outBuf (Assn.le_iSup_of curHp ?_)))))))))))
      repeat refine Assn.mul_le_mul_of_le ?_ le_rfl
      exact sc_pure_mono fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.holds⟩)
    (fun _ => by dsimp only [stripCutsSingleSpec, stripSingleCoreSpec, r0Verts]; exact le_rfl)
    hcore


end

end MinorDecomp.Wall
