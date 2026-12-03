module

public import MinorDecomp.Wall.FlatTransAlgoMain
public import MinorDecomp.Wall.StripCutsAlgoEmit
public import MinorDecomp.Wall.StripCutsAlgoScan
public import MinorDecomp.Wall.StripCutsTrim
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-- Pure space bound for `stripCutsSingle`. -/
private lemma sc_single_space_le (C_disk p n m sLen pw txLen r0Len gdLen : ℕ)
    (hpw : pw ≤ txLen) :
    let inSz := n + m + sLen + txLen + r0Len + gdLen + 1
    stripSingleWorkSpace n m sLen pw txLen r0Len p +
      flatTransHeapSlot C_disk n m sLen p +
      C_disk * (n + m + sLen + 1) ≤
      stripCutsFactor C_disk p * inSz := by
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
  have hfac : (C_disk + 202) * K ≤ stripCutsFactor C_disk p * inSz := by
    dsimp only [stripCutsFactor, K]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right ((p ^ 3 + 1) * inSz)
      (Nat.add_le_add (Nat.le_mul_of_pos_left C_disk (by decide)) (by norm_num))
  exact le_trans hsum hfac

/-- Pure time bound for `stripCutsSingle`. -/
private lemma sc_single_time_le (C_disk p n m sLen txLen r0Len gdLen : ℕ) :
    let inSz := n + m + sLen + txLen + r0Len + gdLen + 1
    flatTransFactor C_disk p * (n + m + sLen + txLen + r0Len + 1) +
      incBuildCost n m + (n + 4 * m) +
      (360 * gdLen + 80) +
      stripScanBlocksCost (8 * p ^ 3) n m sLen txLen +
      (20 * (8 * p ^ 3 + 1) + 40) +
      (200 * txLen + 200) +
      stripEmitDrawnCost C_disk n m sLen txLen + 2000 ≤
      stripCutsFactor C_disk p * inSz := by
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
  have hfac : (4 * C_disk + 340000) * K ≤ stripCutsFactor C_disk p * inSz := by
    dsimp only [stripCutsFactor, K]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right ((p ^ 3 + 1) * inSz)
      (Nat.add_le_add (Nat.mul_le_mul_right C_disk (by decide)) (by norm_num))
  wr_linarith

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

private structure BoxSingleProcs (w C_disk : ℕ) (prog : Program)
    (findFlatP incBuildP markAllVertsP scanBlocksP guardScanP extractTxP emitDrawnP : ℕ) : Prop where
  hft : Meets w prog findFlatP ((flatTransSpec w C_disk).withCost fun x _ =>
    flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1))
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

/-- Pure arithmetic setup for `stripCutsSingle_meets_gen`, kept out of the `SE` context so
`sep_omega` sees only a minimal linear-arithmetic context during symbolic execution. -/
private lemma sc_single_setup {w C_disk : ℕ} {CFac : ℕ → ℕ} {x : StripCutsSingleInput}
    {g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp : ℕ}
    (hSpace : ∀ p n m sLen pw txLen r0Len gdLen, pw ≤ txLen →
      stripSingleWorkSpace n m sLen pw txLen r0Len p +
        flatTransHeapSlot C_disk n m sLen p + C_disk * (n + m + sLen + 1) ≤
        CFac p * (n + m + sLen + txLen + r0Len + gdLen + 1))
    (hPre : StripCutsSinglePre x)
    (hFit : StripCutsSingleFit w CFac x g sp xp yp tx r0Ptr mci gd mzOut qOut outBuf curHp) :
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let pw := x.P.paths.length
    let txLen := x.P.encode.length
    let r0Len := (x.C ⟨0, by simp [lemma106L]⟩).verts.length
    let inSz := stripSingleInputSize x.S x.P r0Len x.guards
    x.p * x.p < 2 ^ w ∧ x.p ^ 3 < 2 ^ w ∧
    (8 * x.p ^ 3 + 1) * x.nTarget + 1 < 2 ^ w ∧
    2000 < 2 ^ w ∧
    stripSingleWorkSpace n m sLen pw txLen r0Len x.p +
      flatTransHeapSlot C_disk n m sLen x.p + C_disk * (n + m + sLen + 1) ≤
      CFac x.p * inSz ∧
    curHp + (89 * n + 52 * m + 8 * sLen + 8 * pw + 2 * txLen + 2 * r0Len +
      202 * x.p ^ 3 + 82) < 2 ^ w := by
  obtain ⟨_, _, hp5, hn2, _, hord, _, _, _, _, _, _, _⟩ := hPre.holds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hhpfit, hpwfit, _⟩ := hFit.holds
  have hpw_le_tx : x.P.paths.length ≤ x.P.encode.length := sc_tx_paths_le_encode x.P
  have hp3_eq : x.p ^ 3 = x.p * x.p * x.p := by simp [pow_succ]
  have hp3_pos : 125 ≤ x.p ^ 3 := sc_p3_pos hp5
  have hz_ord : 97 * x.p ^ 3 * ((8 * x.p ^ 3 + 1) * x.nTarget + 40) ≤ x.P.paths.length := by
    have h1 := sc_lemma106_order_bound (p := x.p) (n := x.nTarget) (f := 1) hn2 (by wr_omega)
    dsimp only [lemma106B] at h1
    have h2 : 97 * x.p ^ 3 * ((8 * x.p ^ 3 + 1) * x.nTarget + 40) ≤
        97 * x.p ^ 3 * ((1 * (8 * x.p ^ 3) + 1) * x.nTarget + 1 * (8 * x.p ^ 3) + 40) :=
      Nat.mul_le_mul_left _ (by rw [one_mul]; wr_omega)
    exact le_trans (le_trans h2 h1) hord
  have hw'_le_pw : (8 * x.p ^ 3 + 1) * x.nTarget ≤ x.P.paths.length := by
    have h1 : 1 * ((8 * x.p ^ 3 + 1) * x.nTarget) ≤
        97 * x.p ^ 3 * ((8 * x.p ^ 3 + 1) * x.nTarget + 40) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hp3_lt_w : x.p ^ 3 < 2 ^ w := by
    have : x.p ^ 3 * 1 ≤ (8 * x.p ^ 3 + 1) * x.nTarget := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hp2_lt_w : x.p * x.p < 2 ^ w := by
    have : x.p * x.p ≤ x.p * x.p * x.p := Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have hsp_le := hSpace x.p x.S.graph.n x.S.graph.m x.S.sites.length
    x.P.paths.length x.P.encode.length (x.C ⟨0, by simp [lemma106L]⟩).verts.length
    x.guards.encode.length hpw_le_tx
  have hws_eq : stripSingleWorkSpace x.S.graph.n x.S.graph.m x.S.sites.length x.P.paths.length
      x.P.encode.length (x.C ⟨0, by simp [lemma106L]⟩).verts.length x.p =
      89 * x.S.graph.n + 52 * x.S.graph.m + 8 * x.S.sites.length + 8 * x.P.paths.length +
      2 * x.P.encode.length + 2 * (x.C ⟨0, by simp [lemma106L]⟩).verts.length +
      202 * x.p ^ 3 + 82 := by
    simp only [stripSingleWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
      stripScanOutSpace, stripExtractSpace, flatDrawStripSocSpace]; wr_omega
  have hws_lt : curHp + (89 * x.S.graph.n + 52 * x.S.graph.m + 8 * x.S.sites.length +
      8 * x.P.paths.length + 2 * x.P.encode.length +
      2 * (x.C ⟨0, by simp [lemma106L]⟩).verts.length + 202 * x.p ^ 3 + 82) < 2 ^ w := by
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
  wr_omega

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

private structure BoxSingleBounds (C_disk : ℕ) (CFac : ℕ → ℕ) : Prop where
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

private instance sc_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

private instance sc_affine_adj {o e n : ℕ} {adj : ℕ → List ℕ} : Affine (Assn.adj o e n adj) :=
  ⟨by unfold Assn.adj; exact (Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)⟩

set_option maxHeartbeats 1200000 in
private theorem stripCutsSingle_meets_gen {w C_disk : ℕ} {CFac : ℕ → ℕ} {prog : Program}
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
      stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length))
    (hbnd : BoxSingleBounds C_disk CFac) :
    Meets w prog f (stripCutsSingleSpec w CFac) := by
  have hbox : BoxSingleProcs w C_disk prog findFlatP incBuildP markAllVertsP scanBlocksP
      guardScanP extractTxP emitDrawnP := ⟨hft, hinc, hmv, hscan, hgsc, hext, hemit⟩
  clear hft hinc hmv hscan hgsc hext hemit
  sep_enter ⟨S, R, T, hR, arcChoice, p, nTarget, C, hN, P, X, Y, D, guards, M_CI0, rem⟩ with hPre hFit
  obtain ⟨hp2_lt_w, hp3_lt_w, hw'_lt_w, hw3, hsp_le', hhp_ws_exp⟩ :=
    sc_single_setup hbnd.hSpace hPre hFit
  dsimp only at hp2_lt_w hp3_lt_w hw'_lt_w hw3 hsp_le' hhp_ws_exp
  have hGenc_len : S.graph.encode.length = 2 + (S.graph.m + S.graph.m) := sc_graph_encode_len S.graph
  have hG0 : S.graph.encode[0]'(by wr_omega) = S.graph.n := rfl
  have hG1 : S.graph.encode[1]'(by wr_omega) = S.graph.m := rfl
  have htx_pos : 0 < P.encode.length := by simp [Transaction.encode]
  have htx0 : P.encode[0]'htx_pos = P.paths.length := rfl
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_mul_lt : p * p * p < 2 ^ w := by rw [← hp3_eq]; exact hp3_lt_w
  sep_step; rw [hG0] at hn; subst hn
  sep_step; rw [hG1] at hm; subst hm
  sep_step; rw [htx0] at hpw; subst hpw
  sep_step -- p3
  have hp3_1_eq : p3 = p ^ 3 := by rw [hp3_eq, hp3]
  subst hp3_1_eq
  sep_step -- zCnt
  subst hzCnt
  sep_step -- wPrime
  subst hwPrime
  -- Pointer arithmetic (minimal context so `sep_omega` closes every fit in <1ms)
  sep_step -- qallBuf
  sep_step -- outAll
  sep_step -- ftWs
  sep_step -- incBuf
  sep_step -- mG
  sep_step -- blkHit
  sep_step -- scrOut
  sep_step -- extWs
  sep_step -- drawWs
  sep_step -- hdr
  sep_step -- hp0
  -- Split `Assn.free curHp (CFac p * inSz + rem)` into internal workspace + heap
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let pw := P.paths.length
  let txLen := P.encode.length
  let r0Len := (C ⟨0, by simp [lemma106L]⟩).verts.length
  let gdLen := guards.encode.length
  obtain ⟨extraHp, hextraHp⟩ := Nat.exists_eq_add_of_le hsp_le'
  have hfree_total : CFac p * stripSingleInputSize S P r0Len guards + rem =
      stripSingleWorkSpace n m sLen pw txLen r0Len p +
      (flatTransHeapSlot C_disk n m sLen p + (C_disk * (n + m + sLen + 1) + (extraHp + rem))) := by
    dsimp only [n, m, sLen, pw, txLen, r0Len]; wr_linarith only [hextraHp]
  sep_apply (congrArg (Assn.free curHp) hfree_total)
  sep_apply sc_free_split curHp (stripSingleWorkSpace n m sLen pw txLen r0Len p) _
  sep_apply sc_single_ws_split curHp n m sLen pw txLen r0Len p
  have e_outAll : curHp + txLen = outAll := by dsimp only [txLen]; wr_linarith only [houtAll]
  have e_ftWs : outAll + flatBlockOutSpace n m sLen = ftWs := by
    simp only [flatBlockOutSpace, n, m, sLen]; wr_linarith only [hftWs]
  have e_incBuf : ftWs + flatTransWorkSpace n m sLen pw txLen r0Len p = incBuf := by
    simp only [sc_flatTransWorkSpace_eq, n, m, sLen, pw, txLen, r0Len]; wr_linarith only [hincBuf]
  have e_mG : incBuf + (n + 1 + 4 * m) = mG := by dsimp only [n, m]; wr_linarith only [hmG]
  have e_blkHit : mG + n = blkHit := by dsimp only [n]; wr_linarith only [hblkHit]
  have e_scrOut : blkHit + (8 * p ^ 3 + 1) = scrOut := by wr_linarith only [hscrOut]
  have e_extWs : scrOut + stripScanOutSpace n m sLen = extWs := by
    simp only [stripScanOutSpace, n, m, sLen]; wr_linarith only [hextWs]
  have e_drawWs : extWs + stripExtractSpace n m = drawWs := by
    simp only [stripExtractSpace, n, m]; wr_linarith only [hdrawWs]
  have e_hdr : drawWs + flatDrawStripSocSpace n m sLen sLen = hdr := by
    simp only [flatDrawStripSocSpace, n, m, sLen]; wr_linarith only [hhdr]
  have e_hp0 : curHp + stripSingleWorkSpace n m sLen pw txLen r0Len p = hdr + 4 := by
    simp only [stripSingleWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
      stripScanOutSpace, stripExtractSpace, flatDrawStripSocSpace, n, m, sLen, pw, txLen, r0Len]
    wr_linarith only [houtAll, hftWs, hincBuf, hmG, hblkHit, hscrOut, hextWs, hdrawWs, hhdr]
  rw [e_outAll, e_ftWs, e_incBuf, e_mG, e_blkHit, e_scrOut, e_extWs, e_drawWs, e_hdr, e_hp0]
  clear e_outAll e_ftWs e_incBuf e_mG e_blkHit e_scrOut e_extWs e_drawWs e_hdr
  -- Prepare `Assn.block outAll`, `Assn.block blkHit`, `Assn.block scrOut`, `Assn.block extWs`, `Assn.block hdr`
  sep_apply (sc_free_le_block outAll (flatBlockOutSpace n m sLen))
  sep_apply (sc_free_le_block blkHit (8 * p ^ 3 + 1))
  sep_apply (sc_free_le_block scrOut (stripScanOutSpace n m sLen))
  sep_apply (sc_free_le_block extWs (stripExtractSpace n m))
  sep_apply (sc_free_le_block hdr 4)
  obtain ⟨hgfit, hspfit, hxpfit, hypfit, htxfit, hr0fit, hmcifit, hgdfit, hmzfit, hqoutfit,
    houtfit, hhpfit, hpwfit, _⟩ := hFit.holds
  dsimp only at hgfit hspfit hxpfit hypfit htxfit hr0fit hmcifit hgdfit hmzfit hqoutfit
  dsimp only at houtfit hhpfit hpwfit
  clear hFit
  -- 1. `findFlatP` (pre-prove all `< 2 ^ w` pointer bounds via `sc_single_ptr_bounds` in <1ms)
  obtain ⟨hqall_fit, houtAll_fit, hftWs_fit, hinc_fit, hdeg_fit, hadj_fit, hxall_max_fit,
    hyall_max_fit, hmG_fit, hblk_max_fit, hscr_fit, hextWs_fit, hdrawWs_fit, hhdr_fit⟩ :=
    sc_single_ptr_bounds houtAll hftWs hincBuf hmG hblkHit hscrOut hextWs hdrawWs hhdr hhp_ws_exp
  have hhp0_fit : (hdr + 4) + flatTransHeapSlot C_disk S.graph.n S.graph.m S.sites.length p +
      (C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem)) < 2 ^ w := by
    dsimp only [n, m, sLen, pw, txLen, r0Len] at e_hp0 hfree_total
    wr_linarith only [hhpfit, e_hp0, hfree_total]
  have hw1 : 1 < 2 ^ w := Nat.lt_trans (by decide) hw3
  let ftIn : FlatTransInput :=
    ⟨⟨⟨S, R, T, hR, arcChoice, lemma106L p, by simp [lemma106L], C, hN, P, X, Y, D⟩,
      p, (8 * p ^ 3 + 1) * nTarget, M_CI0⟩,
      C_disk * (S.graph.n + S.graph.m + S.sites.length + 1) + (extraHp + rem)⟩
  have hFTPre : FlatTransPre ftIn := sc_single_ftPre hPre _
  have hft := hbox.hft
  sep_step from ftIn with hFTPost hhp1_le
  clear hft hFTPre houtAll_fit hftWs_fit hhp0_fit
  wr_set Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
  have hQall_len : Q_orig.paths.length = (8 * p ^ 3 + 1) * nTarget := hFTPost.holds.2.2.2.1
  have hQall_enc : Q_orig.encode.length ≤ P.encode.length := hFTPost.holds.2.2.2.2.1
  -- 2. `incBuildP(g, incBuf)`
  have hGvalid : S.graph.IsValid := hPre.holds.1.1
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
  have hmG_init : Assn.free mG n = Assn.list mG (List.replicate S.graph.n 0) := rfl
  sep_apply hmG_init
  have hgd_lt : ∀ q ∈ guards.paths, ∀ v ∈ q.verts, v < (List.replicate S.graph.n 0).length := fun q hq v hv => by
    rw [List.length_replicate]; exact (hPre.holds.2.2.2.2.2.2.2.1 q hq).1.2.2.2.1 v hv
  have hmv := hbox.hmv
  sep_step from (guards, List.replicate S.graph.n 0)
  clear hmv hgd_lt
  wr_set M_G := flatMarkPathsVerts guards.paths (List.replicate S.graph.n 0)
  -- 4. Extract `(XQ, YQ)` boundary arrays from `outAll`
  sep_apply (flatBlockHitOut_to_banks_gc outAll hp1 S Z (canonicalLiftTx S.graph Z Q_orig) XQ YQ)
  sep_step -- xallLen := mem[outAll]
  sep_step -- yallLen := mem[outAll + 1]
  sep_step -- xallPtr := outAll + 8
  sep_step -- yallPtr := xallPtr + sLen
  -- 5. `scanBlocksP`
  have hFTPost0 : FlatTransPost ⟨⟨⟨S, R, T, hR, arcChoice, lemma106L p, by simp [lemma106L],
      C, hN, P, X, Y, D⟩, p, (8 * p ^ 3 + 1) * nTarget, M_CI0⟩, 0⟩ M_Z Q_orig XQ YQ := ⟨hFTPost.holds⟩
  let scanIn : ScanGuardBlocksInput := ⟨S, Z, XQ, YQ, Q_orig, M_Z, M_G, nTarget, 8 * p ^ 3, S.sites.length⟩
  have hScanPre : ScanGuardBlocksPre scanIn := sc_single_scanPre hPre hFTPost0
  have hXQ_le : XQ.length ≤ S.sites.length := hScanPre.holds.2.2.2.2.2.2.2.1
  have hYQ_le : YQ.length ≤ S.sites.length := hScanPre.holds.2.2.2.2.2.2.2.2.1
  have hxall_fit : (outAll + 8) + XQ.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hXQ_le _) hxall_max_fit
  have hyall_fit : yallPtr + YQ.length < 2 ^ w := by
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
  sep_step from scanIn with hScanPost
  clear hscan hScanFit hScanPre hmG_fit hscr_fit hqall_len_fit hzCnt_fit
  -- 6. `guardScanP(blkHit, zCnt + 1)`
  have hMarks_len : marks.length = 8 * p ^ 3 + 1 := hScanPost.holds.1
  have hExZero : ∃ j < marks.length, marks.getD j 0 = 0 := sc_single_exZero hPre hFTPost0 hScanPost
  have hblk_fit : blkHit + marks.length < 2 ^ w := by rw [hMarks_len]; exact hblk_max_fit
  have hgsc := hbox.hgsc
  sep_step from marks with _ hwin_lt hwin_zero _
  clear hgsc hExZero hblk_fit hblk_max_fit
  have hwinHi_le : winB * nTarget + nTarget ≤ Q_orig.paths.length := by
    have h1 : (winB + 1) * nTarget ≤ (8 * p ^ 3 + 1) * nTarget :=
      Nat.mul_le_mul_right _ (by rw [← hMarks_len]; exact hwin_lt)
    rw [Nat.add_mul, one_mul, ← hQall_len] at h1; exact h1
  have hwinHi_lt : winB * nTarget + nTarget < 2 ^ w :=
    Nat.lt_of_le_of_lt hwinHi_le (by rw [hQall_len]; exact Nat.lt_of_succ_lt hw'_lt_w)
  have hwinLo_lt : winB * nTarget < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hwinHi_lt
  -- 7. `winLo := winB * nTarget`; `winHi := winLo + nTarget`; `extractTxP(qallBuf, winLo, winHi, qOut, hdr)`
  sep_step -- winLo (small: winB * nTarget)
  sep_step -- winHi
  subst hwinHi
  have hqOut_init : Assn.free qOut P.encode.length = Assn.list qOut (List.replicate P.encode.length 0) := rfl
  sep_apply hqOut_init
  have hqorig_le_rep : Q_orig.encode.length ≤ (List.replicate P.encode.length 0).length := by simp [hQall_enc]
  have hqout_rep_fit : qOut + (List.replicate P.encode.length 0).length < 2 ^ w := by simp [hqoutfit]
  have hext := hbox.hext
  sep_step from (Q_orig, winB * nTarget, winB * nTarget + nTarget, List.replicate P.encode.length 0)
  clear hext hqorig_le_rep hqout_rep_fit hhdr_fit
  -- 8. `emitDrawnP`
  obtain ⟨hFinalPost, hEmitPre0⟩ := sc_single_build_post hPre hFTPost0 hScanPost hwin_lt hwin_zero
  clear hFTPost0 hScanPost
  let emitIn : EmitSubstripInput :=
    ⟨⟨S, Z, XQ, YQ, Q_orig, winB * nTarget, winB * nTarget + nTarget, M_Z, S.sites.length⟩, extraHp + rem⟩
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
  sep_step from emitIn with hnewHp_le
  clear hemit hbox hEmitFit hEmitPre hEmitPre0 hdeg_fit hadj_fit hxall_fit hyall_fit hqorig_fit
    hextWs_fit hdrawWs_fit hhp1_emit_fit hqall_fit hxall_max_fit hyall_max_fit
  -- Finalize output memory and credits
  let Q_win_orig : Transaction := ⟨(Q_orig.paths.drop (winB * nTarget)).take (winB * nTarget + nTarget - winB * nTarget)⟩
  have hqtail_blk : Assn.list (qOut + Q_win_orig.encode.length)
      ((List.replicate txLen 0).drop Q_win_orig.encode.length) ≤
      Assn.block (qOut + Q_win_orig.encode.length) (txLen - Q_win_orig.encode.length) :=
    Assn.list_le_block (by simp)
  sep_apply hqtail_blk
  have hfree_drop : Assn.free newHp (extraHp + rem) =
      Assn.free newHp rem * Assn.free (newHp + rem) extraHp := by
    rw [Nat.add_comm, sc_free_split]
  sep_apply hfree_drop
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
    hp3_eq hp3_mul_lt hPre hFTPost hQall_len
  sep_run
  dsimp only [stripSingleInputSize, ftIn, scanIn, emitIn, n, m, sLen, pw, txLen, r0Len, gdLen]
    at htime hft_le hscan_le hemit_le hQall_enc hMarks_len ⊢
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
    Meets w prog f (stripCutsSingleSpec w (stripCutsFactor C_disk)) :=
  stripCutsSingle_meets_gen hp hft hinc hmv hscan hgsc hext hemit
    ⟨sc_single_space_le C_disk, sc_single_time_le C_disk⟩


end

end MinorDecomp.Wall
