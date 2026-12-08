module

public import MinorDecomp.Wall.StripCutsAlgoSingle
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-! ## 2. `stripCutsTwo` (Lemma 10.6, two-family case) -/

/-- Internal workspace size carved from `curHp` by `stripCutsTwo`. -/
def stripTwoWorkSpace (n m sLen pw1 tx1Len pw2 tx2Len r0Len p : ℕ) : ℕ :=
  n + n + tx1Len + tx2Len + flatBlockOutSpace n m sLen + flatBlockOutSpace n m sLen +
    flatTransWorkSpace n m sLen pw1 tx1Len r0Len p +
    flatTransWorkSpace n m sLen pw2 tx2Len r0Len p +
    (n + 1 + 4 * m) + stripExtractSpace n m +
    flatDrawStripSocSpace n m sLen sLen + flatDrawStripSocSpace n m sLen sLen + 1 + 4

/-- Input size of `stripCutsTwo`: `S.graph.n + S.graph.m + S.sites.length + P₁.encode.length + P₂.encode.length + |C_0| + 1`. -/
def stripTwoInputSize (S : Society) (P₁ P₂ : Transaction) (r0Len : ℕ) : ℕ :=
  S.graph.n + S.graph.m + S.sites.length + P₁.encode.length + P₂.encode.length + r0Len + 1

/-- Top-level deterministic Word-RAM procedure for Lemma 10.6 (two-family case).
Carves all internal scratch and disk heap from the single bump-allocator `curHp`.
Writes the pooled deletion mask `M_Z` to `mzOut`, the two `n`-path surviving subtransactions to
`q1Out` and `q2Out`, and both `flatBlockHitOut` drawn vortex-free disk renditions to `out1Buf` and
`out2Buf`. Returns `newHp`. -/
wram_def stripCutsTwo (findFlatP unionMaskP selectSurvP incBuildP emitDrawnP : ℕ)
    (g, sp, sLen, xp1, x1Len, yp1, y1Len, tx1, tx1Len,
      xp2, x2Len, yp2, y2Len, tx2, tx2Len,
      r0Ptr, r0Len, mCI0, pParam, nTarget,
      mzOut, q1Out, out1Buf, q2Out, out2Buf, curHp) {
  n := mem[g]
  m := mem[g + 1]
  pw1 := mem[tx1]
  pw2 := mem[tx2]
  p3 := pParam * pParam * pParam
  zCnt := 16 * p3
  wPrime := (zCnt + 1) * nTarget + zCnt
  mz1 := curHp
  mz2 := mz1 + n
  q1a := mz2 + n
  q2a := q1a + tx1Len
  out1a := q2a + tx2Len
  out2a := out1a + 8 + 2 * sLen + 2 * n + 2 * m
  ftWs1 := out2a + 8 + 2 * sLen + 2 * n + 2 * m
  ftWs2 := ftWs1 + 75 * n + 38 * m + 2 * sLen + 8 * pw1 + tx1Len + 2 * r0Len + 194 * p3 + 51
  incBuf := ftWs2 + 75 * n + 38 * m + 2 * sLen + 8 * pw2 + tx2Len + 2 * r0Len + 194 * p3 + 51
  extWs := incBuf + n + 1 + 4 * m
  drawWs1 := extWs + 8 * n + 3 * m + 10
  drawWs2 := drawWs1 + n + 4 * m + 2 * sLen + 5
  res1 := drawWs2 + n + 4 * m + 2 * sLen + 5
  hdr := res1 + 1
  hp0 := hdr + 4
  hp1 := findFlatP(g, sp, sLen, xp1, x1Len, yp1, y1Len, tx1, tx1Len, r0Ptr, r0Len, mCI0,
    pParam, wPrime, mz1, q1a, out1a, ftWs1, hp0)
  hp2 := findFlatP(g, sp, sLen, xp2, x2Len, yp2, y2Len, tx2, tx2Len, r0Ptr, r0Len, mCI0,
    pParam, wPrime, mz2, q2a, out2a, ftWs2, hp1)
  unused := unionMaskP(mz1, mz2, mzOut, n)
  unused := selectSurvP(q1a, mzOut, nTarget, q1Out, res1, hdr)
  unused := selectSurvP(q2a, mzOut, nTarget, q2Out, res1, hdr)
  unused := incBuildP(g, incBuf)
  x1aLen := mem[out1a]
  y1aLen := mem[out1a + 1]
  x1aPtr := out1a + 8
  y1aPtr := x1aPtr + sLen
  hp3 := emitDrawnP(g, incBuf, incBuf + n + 1, sLen, x1aPtr, x1aLen, y1aPtr, y1aLen,
    q1Out, 0, nTarget, mzOut, out1Buf, extWs, drawWs1, hp2)
  x2aLen := mem[out2a]
  y2aLen := mem[out2a + 1]
  x2aPtr := out2a + 8
  y2aPtr := x2aPtr + sLen
  newHp := emitDrawnP(g, incBuf, incBuf + n + 1, sLen, x2aPtr, x2aLen, y2aPtr, y2aLen,
    q2Out, 0, nTarget, mzOut, out2Buf, extWs, drawWs2, hp3)
  return newHp
}

/-- Ghost input bundle for `stripCutsTwo`. -/
structure StripCutsTwoInput where
  S : Society
  R : Rendition
  T : TracedMap S R
  hR : R.IsRendition S
  arcChoice : Fin R.cells.length → Bool
  p : ℕ
  nTarget : ℕ
  C : Fin (lemma106L p) → Cycle
  hN : T.IsNest hR C
  P₁ : Transaction
  X₁ : List ℕ
  Y₁ : List ℕ
  D₁ : OrthTransData T hR arcChoice (by simp [lemma106L]) hN P₁ X₁ Y₁ P₁.paths.length
  P₂ : Transaction
  X₂ : List ℕ
  Y₂ : List ℕ
  D₂ : OrthTransData T hR arcChoice (by simp [lemma106L]) hN P₂ X₂ Y₂ P₂.paths.length
  M_CI0 : List ℕ
  rem : ℕ

/-- Bundled graph-theoretic preconditions of `stripCutsTwo` (exact hypotheses of `lemma_10_6_two`
plus the `M_CI0` mask representation). -/
structure StripCutsTwoPre (x : StripCutsTwoInput) : Prop where
  holds :
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    x.S.IsValid ∧ x.R.IsCylindrical ∧
    5 ≤ x.p ∧ 2 ≤ x.nTarget ∧
    IsOrthogonalPlanarTransaction x.T x.hR x.arcChoice (by simp [lemma106L]) x.hN x.P₁ x.X₁ x.Y₁ ∧
    IsOrthogonalPlanarTransaction x.T x.hR x.arcChoice (by simp [lemma106L]) x.hN x.P₂ x.X₂ x.Y₂ ∧
    lemma106A x.p * x.nTarget ≤ x.P₁.paths.length ∧
    lemma106A x.p * x.nTarget ≤ x.P₂.paths.length ∧
    (∀ q₁ ∈ x.P₁.paths, ∀ q₂ ∈ x.P₂.paths, Disjoint {v | v ∈ q₁.verts} {v | v ∈ q₂.verts}) ∧
    Disjoint {v | v ∈ x.X₁ ∨ v ∈ x.Y₁} {v | v ∈ x.X₂ ∨ v ∈ x.Y₂} ∧
    (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
    x.M_CI0.length = x.S.graph.n ∧
    (∀ v < x.S.graph.n, x.M_CI0.getD v 0 ≠ 0 ↔ v ∈ CI0.verts)

/-- Direct word-size fit conditions for `stripCutsTwo` (no `wordSize` constant). -/
structure StripCutsTwoFit (w : ℕ) (C : ℕ → ℕ) (x : StripCutsTwoInput)
    (g sp xp1 yp1 tx1 xp2 yp2 tx2 r0Ptr mci mzOut q1Out out1Buf q2Out out2Buf curHp : ℕ) : Prop where
  holds :
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let r0Len := (x.C r0).verts.length
    let inSz := stripTwoInputSize x.S x.P₁ x.P₂ r0Len
    g + x.S.graph.encode.length < 2 ^ w ∧
    sp + sLen < 2 ^ w ∧
    xp1 + x.X₁.length < 2 ^ w ∧ yp1 + x.Y₁.length < 2 ^ w ∧ tx1 + x.P₁.encode.length < 2 ^ w ∧
    xp2 + x.X₂.length < 2 ^ w ∧ yp2 + x.Y₂.length < 2 ^ w ∧ tx2 + x.P₂.encode.length < 2 ^ w ∧
    r0Ptr + r0Len < 2 ^ w ∧ mci + n < 2 ^ w ∧
    mzOut + n < 2 ^ w ∧
    q1Out + x.P₁.encode.length < 2 ^ w ∧ out1Buf + flatBlockOutSpace n m sLen < 2 ^ w ∧
    q2Out + x.P₂.encode.length < 2 ^ w ∧ out2Buf + flatBlockOutSpace n m sLen < 2 ^ w ∧
    curHp + C x.p * inSz + x.rem < 2 ^ w ∧
    x.P₁.paths.length + 1 < 2 ^ w ∧ x.P₂.paths.length + 1 < 2 ^ w ∧ 3 < 2 ^ w

/-- Bundled postcondition of `stripCutsTwo`: the conclusion of `lemma_10_6_two`, with the boundaries
of each strip trimmed to its outer paths (`StripBanksTrimmed`). Each path of `Q₁_orig` and `Q₂_orig`
is a path of `S` whose vertices are not in `Z`. The two drawn vortex-free disk renditions are held
in `flatBlockHitOut` at `out1Buf` and `out2Buf`. -/
structure StripCutsTwoPost (x : StripCutsTwoInput) (M_Z : List ℕ)
    (Q₁_orig : Transaction) (XQ₁ YQ₁ : List ℕ)
    (Q₂_orig : Transaction) (XQ₂ YQ₂ : List ℕ) : Prop where
  holds :
    let r_pen : Fin (lemma106L x.p) := ⟨x.p + 17, by simp [lemma106L]⟩
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety x.S Z
    let Q₁ := canonicalLiftTx x.S.graph Z Q₁_orig
    let Q₂ := canonicalLiftTx x.S.graph Z Q₂_orig
    M_Z.length = x.S.graph.n ∧
    Wram.markSet M_Z = (Z : Set ℕ) ∧
    Z.card ≤ lemma106A x.p ∧
    (∀ z ∈ Z, z ∉ x.S.sites ∧ z ∉ (x.C r_pen).verts ∧
      z ∉ (x.T.outerSubgraph x.arcChoice
        (x.T.fullTrace x.hR (x.hN.grounded r_pen) (x.hN.avoids_center r_pen))).verts) ∧
    Q₁_orig.paths.length = x.nTarget ∧ Q₂_orig.paths.length = x.nTarget ∧
    Q₁_orig.encode.length ≤ x.P₁.encode.length ∧ Q₂_orig.encode.length ≤ x.P₂.encode.length ∧
    (∀ q ∈ Q₁_orig.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < x.S.graph.n ∧ v ∉ Z) ∧
      (∀ e ∈ q.edges, e < x.S.graph.m) ∧
      q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m}) ∧
    (∀ q ∈ Q₂_orig.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < x.S.graph.n ∧ v ∉ Z) ∧
      (∀ e ∈ q.edges, e < x.S.graph.m) ∧
      q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m}) ∧
    Q₁.paths.length = x.nTarget ∧ Q₂.paths.length = x.nTarget ∧
    (∀ q ∈ Q₁.paths, ∃ p₀ ∈ x.P₁.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
    (∀ q ∈ Q₂.paths, ∃ p₀ ∈ x.P₂.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
    XQ₁.Sublist x.X₁ ∧ YQ₁.Sublist x.Y₁ ∧ XQ₂.Sublist x.X₂ ∧ YQ₂.Sublist x.Y₂ ∧
    StripBanksTrimmed x.S.graph Z Q₁ XQ₁ YQ₁ x.nTarget ∧
    StripBanksTrimmed x.S.graph Z Q₂ XQ₂ YQ₂ x.nTarget ∧
    IsPlanarWithSegments SZ Q₁ XQ₁ YQ₁ ∧
    IsIsolatedTransaction SZ Q₁ XQ₁ YQ₁ ∧
    IsFlatTransaction SZ Q₁ XQ₁ YQ₁ ∧
    IsPlanarWithSegments SZ Q₂ XQ₂ YQ₂ ∧
    IsIsolatedTransaction SZ Q₂ XQ₂ YQ₂ ∧
    IsFlatTransaction SZ Q₂ XQ₂ YQ₂ ∧
    Disjoint (stripSubgraph SZ Q₁ XQ₁ YQ₁).verts (stripSubgraph SZ Q₂ XQ₂ YQ₂).verts

/-- Word-RAM specification of `stripCutsTwo` parameterized by a unified time/space factor
`C : ℕ → ℕ`. -/
def stripCutsTwoSpec (w : ℕ) (C : ℕ → ℕ) : Spec StripCutsTwoInput where
  pre := fun x args =>
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let r0Len := (x.C r0).verts.length
    let inSz := stripTwoInputSize x.S x.P₁ x.P₂ r0Len
    ⨆ (g : ℕ) (sp : ℕ) (xp1 : ℕ) (yp1 : ℕ) (tx1 : ℕ) (xp2 : ℕ) (yp2 : ℕ) (tx2 : ℕ)
      (r0Ptr : ℕ) (mci : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ) (q2Out : ℕ) (out2Buf : ℕ)
      (curHp : ℕ),
    ⌜args = [g, sp, sLen, xp1, x.X₁.length, yp1, x.Y₁.length, tx1, x.P₁.encode.length,
        xp2, x.X₂.length, yp2, x.Y₂.length, tx2, x.P₂.encode.length,
        r0Ptr, r0Len, mci, x.p, x.nTarget, mzOut, q1Out, out1Buf, q2Out, out2Buf, curHp] ∧
      StripCutsTwoPre x ∧
      StripCutsTwoFit w C x g sp xp1 yp1 tx1 xp2 yp2 tx2 r0Ptr mci mzOut q1Out out1Buf q2Out out2Buf curHp⌝ *
      Assn.list g x.S.graph.encode * Assn.list sp x.S.sites *
      Assn.list xp1 x.X₁ * Assn.list yp1 x.Y₁ * Assn.list tx1 x.P₁.encode *
      Assn.list xp2 x.X₂ * Assn.list yp2 x.Y₂ * Assn.list tx2 x.P₂.encode *
      Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.free mzOut n *
      Assn.free q1Out x.P₁.encode.length * Assn.block out1Buf (flatBlockOutSpace n m sLen) *
      Assn.free q2Out x.P₂.encode.length * Assn.block out2Buf (flatBlockOutSpace n m sLen) *
      Assn.free curHp (C x.p * inSz + x.rem) *
      $ (C x.p * inSz : ℤ)
  post := fun x args newHp =>
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let r0Len := (x.C r0).verts.length
    let inSz := stripTwoInputSize x.S x.P₁ x.P₂ r0Len
    ⨆ (g : ℕ) (sp : ℕ) (xp1 : ℕ) (yp1 : ℕ) (tx1 : ℕ) (xp2 : ℕ) (yp2 : ℕ) (tx2 : ℕ)
      (r0Ptr : ℕ) (mci : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ) (q2Out : ℕ) (out2Buf : ℕ)
      (curHp : ℕ) (hp3 : ℕ)
      (M_Z : List ℕ) (Q₁_orig : Transaction) (XQ₁ : List ℕ) (YQ₁ : List ℕ)
      (Q₂_orig : Transaction) (XQ₂ : List ℕ) (YQ₂ : List ℕ),
    let Z : Finset ℕ := (Finset.range n).filter fun v => M_Z.getD v 0 ≠ 0
    let Q₁ := canonicalLiftTx x.S.graph Z Q₁_orig
    let Q₂ := canonicalLiftTx x.S.graph Z Q₂_orig
    ⌜args = [g, sp, sLen, xp1, x.X₁.length, yp1, x.Y₁.length, tx1, x.P₁.encode.length,
        xp2, x.X₂.length, yp2, x.Y₂.length, tx2, x.P₂.encode.length,
        r0Ptr, r0Len, mci, x.p, x.nTarget, mzOut, q1Out, out1Buf, q2Out, out2Buf, curHp] ∧
      hp3 ≤ curHp + C x.p * inSz ∧ newHp ≤ curHp + C x.p * inSz ∧
      StripCutsTwoPost x M_Z Q₁_orig XQ₁ YQ₁ Q₂_orig XQ₂ YQ₂⌝ *
      Assn.list g x.S.graph.encode * Assn.list sp x.S.sites *
      Assn.list xp1 x.X₁ * Assn.list yp1 x.Y₁ * Assn.list tx1 x.P₁.encode *
      Assn.list xp2 x.X₂ * Assn.list yp2 x.Y₂ * Assn.list tx2 x.P₂.encode *
      Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.list mzOut M_Z *
      Assn.list q1Out Q₁_orig.encode *
      Assn.block (q1Out + Q₁_orig.encode.length) (x.P₁.encode.length - Q₁_orig.encode.length) *
      flatBlockHitOut out1Buf hp3 x.S Z Q₁ XQ₁ YQ₁ *
      Assn.list q2Out Q₂_orig.encode *
      Assn.block (q2Out + Q₂_orig.encode.length) (x.P₂.encode.length - Q₂_orig.encode.length) *
      flatBlockHitOut out2Buf newHp x.S Z Q₂ XQ₂ YQ₂ *
      Assn.free newHp x.rem

/-- Pure space bound for `stripCutsTwo`. -/
private lemma sc_two_space_le (C_disk p n m sLen pw1 tx1Len pw2 tx2Len r0Len : ℕ)
    (hpw1 : pw1 ≤ tx1Len) (hpw2 : pw2 ≤ tx2Len) :
    let inSz := n + m + sLen + tx1Len + tx2Len + r0Len + 1
    stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p +
      flatTransHeapSlot C_disk n m sLen p + flatTransHeapSlot C_disk n m sLen p +
      C_disk * (n + m + sLen + 1) + C_disk * (n + m + sLen + 1) ≤
      stripCutsFactor C_disk p * inSz := by
  intro inSz
  wr_set K := (p ^ 3 + 1) * inSz
  have hws : stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p =
      167 * n + 95 * m + 12 * sLen + 8 * pw1 + 2 * tx1Len + 8 * pw2 + 2 * tx2Len +
      4 * r0Len + 388 * p ^ 3 + 144 := by
    simp only [stripTwoWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
      stripExtractSpace, flatDrawStripSocSpace]
    wr_omega
  have hws_le : stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p ≤ 388 * K := by
    rw [hws]
    have h1 : 167 * n + 95 * m + 12 * sLen + 8 * pw1 + 2 * tx1Len + 8 * pw2 + 2 * tx2Len +
        4 * r0Len + 144 ≤ 388 * inSz := by dsimp only [inSz]; wr_omega
    have h2 : 388 * p ^ 3 ≤ 388 * (p ^ 3 * inSz) := by
      rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by dsimp only [inSz]; wr_omega)
    have hK : 388 * K = 388 * (p ^ 3 * inSz) + 388 * inSz := by
      dsimp only [K]; rw [Nat.add_mul, one_mul, Nat.mul_add]
    wr_omega
  have hhp : flatTransHeapSlot C_disk n m sLen p + flatTransHeapSlot C_disk n m sLen p +
      C_disk * (n + m + sLen + 1) + C_disk * (n + m + sLen + 1) ≤ (2 * C_disk) * K := by
    let T := n + m + sLen + 1
    have h1 : T ≤ inSz := by dsimp only [T, inSz]; wr_omega
    have h2 : p ^ 3 * (C_disk * T) + C_disk * T = C_disk * ((p ^ 3 + 1) * T) := by ring
    have h3 : C_disk * ((p ^ 3 + 1) * T) ≤ C_disk * K :=
      Nat.mul_le_mul_left C_disk (Nat.mul_le_mul_left (p ^ 3 + 1) h1)
    have h4 : (2 * C_disk) * K = C_disk * K + C_disk * K := by ring
    change p ^ 3 * (C_disk * T) + p ^ 3 * (C_disk * T) + C_disk * T + C_disk * T ≤ (2 * C_disk) * K
    wr_linarith
  have hsum : stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p +
      flatTransHeapSlot C_disk n m sLen p + flatTransHeapSlot C_disk n m sLen p +
      C_disk * (n + m + sLen + 1) + C_disk * (n + m + sLen + 1) ≤ (2 * C_disk + 388) * K := by
    rw [Nat.add_mul]; wr_linarith
  have hfac : (2 * C_disk + 388) * K ≤ stripCutsFactor C_disk p * inSz := by
    dsimp only [stripCutsFactor, K]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right ((p ^ 3 + 1) * inSz)
      (Nat.add_le_add (Nat.mul_le_mul_right C_disk (by decide)) (by norm_num))
  exact le_trans hsum hfac

/-- Pure time bound for `stripCutsTwo`. -/
private lemma sc_two_time_le (C_disk p n m sLen tx1Len tx2Len r0Len : ℕ) :
    let inSz := n + m + sLen + tx1Len + tx2Len + r0Len + 1
    flatTransFactor C_disk p * (n + m + sLen + tx1Len + r0Len + 1) +
      flatTransFactor C_disk p * (n + m + sLen + tx2Len + r0Len + 1) +
      (60 * n + 40) +
      (360 * tx1Len + 100) + (360 * tx2Len + 100) +
      incBuildCost n m + (n + 4 * m) +
      stripEmitDrawnCost C_disk n m sLen tx1Len +
      stripEmitDrawnCost C_disk n m sLen tx2Len + 2000 ≤
      stripCutsFactor C_disk p * inSz := by
  intro inSz
  wr_set K := (p ^ 3 + 1) * inSz
  have hinSz_le_K : inSz ≤ K := by
    have : 1 * inSz ≤ (p ^ 3 + 1) * inSz := Nat.mul_le_mul_right _ (by wr_omega)
    simpa [K] using this
  have h1 : flatTransFactor C_disk p * (n + m + sLen + tx1Len + r0Len + 1) ≤ (2 * C_disk + 300000) * K := by
    dsimp only [flatTransFactor, K]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp only [inSz]; wr_omega))
  have h2 : flatTransFactor C_disk p * (n + m + sLen + tx2Len + r0Len + 1) ≤ (2 * C_disk + 300000) * K := by
    dsimp only [flatTransFactor, K]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp only [inSz]; wr_omega))
  have hemit : ∀ t ≤ tx1Len + tx2Len, stripEmitDrawnCost C_disk n m sLen t ≤ (2 * C_disk + 5000) * K := by
    intro t ht
    have hsum : n + m + sLen + sLen + 1 ≤ 2 * inSz := by dsimp only [inSz]; wr_omega
    have hc : C_disk * (n + m + sLen + sLen + 1) ≤ (2 * C_disk) * inSz := by
      calc C_disk * (n + m + sLen + sLen + 1) ≤ C_disk * (2 * inSz) := Nat.mul_le_mul_left _ hsum
        _ = (2 * C_disk) * inSz := by ac_rfl
    have hlin : stripExtractCost n m sLen t + (120 * n + 200 * m + 80 * (sLen + sLen) + 800) + 200 ≤
        5000 * inSz := by simp only [stripExtractCost]; dsimp only [inSz]; wr_omega
    have hle1 : stripEmitDrawnCost C_disk n m sLen t ≤ (2 * C_disk + 5000) * inSz := by
      rw [Nat.add_mul]; dsimp only [stripEmitDrawnCost, flatDrawStripSocCost]; wr_linarith
    exact le_trans hle1 (Nat.mul_le_mul_left _ hinSz_le_K)
  have he1 := hemit tx1Len (by wr_omega)
  have he2 := hemit tx2Len (by wr_omega)
  have hmisc : (60 * n + 40) + (360 * tx1Len + 100) + (360 * tx2Len + 100) +
      incBuildCost n m + (n + 4 * m) + 2000 ≤ 5000 * K := by
    have ha : (60 * n + 40) + (360 * tx1Len + 100) + (360 * tx2Len + 100) +
        incBuildCost n m + (n + 4 * m) + 2000 ≤ 5000 * inSz := by simp only [incBuildCost]; dsimp only [inSz]; wr_omega
    exact le_trans ha (Nat.mul_le_mul_left _ hinSz_le_K)
  have hsum : (2 * C_disk + 300000) * K + (2 * C_disk + 300000) * K +
      (2 * C_disk + 5000) * K + (2 * C_disk + 5000) * K + 5000 * K =
      (8 * C_disk + 615000) * K := by ring
  have hfac : (8 * C_disk + 615000) * K ≤ stripCutsFactor C_disk p * inSz := by
    dsimp only [stripCutsFactor, K]; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right ((p ^ 3 + 1) * inSz)
      (Nat.add_le_add (Nat.mul_le_mul_right C_disk (by decide)) (by norm_num))
  wr_linarith

private lemma sc_two_ws_split (curHp n m sLen pw1 tx1Len pw2 tx2Len r0Len p : ℕ) :
    let a1 := curHp + n
    let a2 := a1 + n
    let a3 := a2 + tx1Len
    let a4 := a3 + tx2Len
    let a5 := a4 + flatBlockOutSpace n m sLen
    let a6 := a5 + flatBlockOutSpace n m sLen
    let a7 := a6 + flatTransWorkSpace n m sLen pw1 tx1Len r0Len p
    let a8 := a7 + flatTransWorkSpace n m sLen pw2 tx2Len r0Len p
    let a9 := a8 + (n + 1 + 4 * m)
    let a10 := a9 + stripExtractSpace n m
    let a11 := a10 + flatDrawStripSocSpace n m sLen sLen
    let a12 := a11 + flatDrawStripSocSpace n m sLen sLen
    let a13 := a12 + 1
    Assn.free curHp (stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p) =
      Assn.free curHp n * Assn.free a1 n *
      Assn.free a2 tx1Len * Assn.free a3 tx2Len *
      Assn.free a4 (flatBlockOutSpace n m sLen) *
      Assn.free a5 (flatBlockOutSpace n m sLen) *
      Assn.free a6 (flatTransWorkSpace n m sLen pw1 tx1Len r0Len p) *
      Assn.free a7 (flatTransWorkSpace n m sLen pw2 tx2Len r0Len p) *
      Assn.free a8 (n + 1 + 4 * m) *
      Assn.free a9 (stripExtractSpace n m) *
      Assn.free a10 (flatDrawStripSocSpace n m sLen sLen) *
      Assn.free a11 (flatDrawStripSocSpace n m sLen sLen) *
      Assn.free a12 1 * Assn.free a13 4 := by
  dsimp only
  simp only [stripTwoWorkSpace]
  rw [sc_free_split, sc_free_split, sc_free_split, sc_free_split, sc_free_split,
      sc_free_split, sc_free_split, sc_free_split, sc_free_split, sc_free_split,
      sc_free_split, sc_free_split, sc_free_split]
  simp only [← Nat.add_assoc]

private structure BoxTwoProcs (w C_disk : ℕ) (prog : Program)
    (findFlatP unionMaskP selectSurvP incBuildP emitDrawnP : ℕ) : Prop where
  hft : Meets w prog findFlatP ((flatTransSpec w C_disk).withCost fun x _ =>
    flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1))
  hunion : Meets w prog unionMaskP ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40)
  hsurv : Meets w prog selectSurvP ((flatSelectSurvivingTxSpec w).withCost fun x _ => 360 * x.1.encode.length + 100)
  hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m)
  hemit : Meets w prog emitDrawnP ((stripEmitDrawnSubstripSpec w C_disk).withCost fun x _ =>
    stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length)

/-- Pure soundness bridge for `stripCutsTwo`. -/
private lemma sc_two_build_post {x : StripCutsTwoInput} (hPre : StripCutsTwoPre x)
    {M_Z1 M_Z2 : List ℕ} {Q1a_orig Q2a_orig : Transaction} {X1a Y1a X2a Y2a : List ℕ}
    (hFT1 : FlatTransPost ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
        x.C, x.hN, x.P₁, x.X₁, x.Y₁, x.D₁⟩, x.p, (16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3, x.M_CI0⟩, 0⟩
      M_Z1 Q1a_orig X1a Y1a)
    (hFT2 : FlatTransPost ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
        x.C, x.hN, x.P₂, x.X₂, x.Y₂, x.D₂⟩, x.p, (16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3, x.M_CI0⟩, 0⟩
      M_Z2 Q2a_orig X2a Y2a) :
    let M_Z := flatUnionMask x.S.graph.n M_Z1 M_Z2
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let Q₁_orig : Transaction := ⟨survivingPaths Q1a_orig.paths M_Z x.nTarget⟩
    let Q₂_orig : Transaction := ⟨survivingPaths Q2a_orig.paths M_Z x.nTarget⟩
    let XQ₁ := subSlice X1a (X1a.idxOf (Q₁_orig.paths.getD 0 ⟨[], []⟩).first)
      (X1a.idxOf (Q₁_orig.paths.getD (x.nTarget - 1) ⟨[], []⟩).first)
    let YQ₁ := subSlice Y1a (Y1a.idxOf (Q₁_orig.paths.getD (x.nTarget - 1) ⟨[], []⟩).last)
      (Y1a.idxOf (Q₁_orig.paths.getD 0 ⟨[], []⟩).last)
    let XQ₂ := subSlice X2a (X2a.idxOf (Q₂_orig.paths.getD 0 ⟨[], []⟩).first)
      (X2a.idxOf (Q₂_orig.paths.getD (x.nTarget - 1) ⟨[], []⟩).first)
    let YQ₂ := subSlice Y2a (Y2a.idxOf (Q₂_orig.paths.getD (x.nTarget - 1) ⟨[], []⟩).last)
      (Y2a.idxOf (Q₂_orig.paths.getD 0 ⟨[], []⟩).last)
    StripCutsTwoPost x M_Z Q₁_orig XQ₁ YQ₁ Q₂_orig XQ₂ YQ₂ ∧
    EmitSubstripPre ⟨⟨x.S, Z, X1a, Y1a, Q₁_orig, 0, x.nTarget, M_Z, x.S.sites.length⟩, 0⟩ ∧
    EmitSubstripPre ⟨⟨x.S, Z, X2a, Y2a, Q₂_orig, 0, x.nTarget, M_Z, x.S.sites.length⟩, 0⟩ := by
  obtain ⟨hS, hCyl, hp5, hn2, hOT1, hOT2, _, _, hPdisj, hBdisj, _, _, _⟩ := hPre.holds
  obtain ⟨hMZ1len, hZ1card, hZ1_CI0, hQ1a_len, hQ1a_enc, hQ1a_props, hQ1a_orig, _, _,
    hX1a_sub, hY1a_sub, hX1a_nd, hY1a_nd, _, hends1, hmono1, hanti1, hPl1, hIso1, hFlat1⟩ := hFT1.holds
  obtain ⟨hMZ2len, hZ2card, hZ2_CI0, hQ2a_len, hQ2a_enc, hQ2a_props, hQ2a_orig, _, _,
    hX2a_sub, hY2a_sub, hX2a_nd, hY2a_nd, _, hends2, hmono2, hanti2, hPl2, hIso2, hFlat2⟩ := hFT2.holds
  dsimp only at hMZ1len hZ1card hZ1_CI0 hQ1a_len hQ1a_enc hQ1a_props hQ1a_orig
  dsimp only at hX1a_sub hY1a_sub hX1a_nd hY1a_nd hends1 hmono1 hanti1 hPl1 hIso1 hFlat1
  dsimp only at hMZ2len hZ2card hZ2_CI0 hQ2a_len hQ2a_enc hQ2a_props hQ2a_orig
  dsimp only at hX2a_sub hY2a_sub hX2a_nd hY2a_nd hends2 hmono2 hanti2 hPl2 hIso2 hFlat2
  wr_set M_Z := flatUnionMask x.S.graph.n M_Z1 M_Z2
  wr_set Z₁ : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z1.getD v 0 ≠ 0
  wr_set Z₂ : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z2.getD v 0 ≠ 0
  wr_set Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
  have hMZlen : M_Z.length = x.S.graph.n := flatUnionMask_length x.S.graph.n M_Z1 M_Z2
  have hZ_eq : Z = Z₁ ∪ Z₂ := by
    ext v
    simp only [Z, Z₁, Z₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hv, hnz⟩
      rw [flatUnionMask_getD_ne_zero_iff x.S.graph.n M_Z1 M_Z2 hv] at hnz
      rcases hnz with h | h <;> [exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, h⟩]
    · rintro (⟨hv, h⟩ | ⟨hv, h⟩)
      · exact ⟨hv, (flatUnionMask_getD_ne_zero_iff x.S.graph.n M_Z1 M_Z2 hv).mpr (Or.inl h)⟩
      · exact ⟨hv, (flatUnionMask_getD_ne_zero_iff x.S.graph.n M_Z1 M_Z2 hv).mpr (Or.inr h)⟩
  have hZ1_sub : Z₁ ⊆ Z := hZ_eq ▸ Finset.subset_union_left
  have hZ2_sub : Z₂ ⊆ Z := hZ_eq ▸ Finset.subset_union_right
  have hZ_le_z : Z.card ≤ 16 * x.p ^ 3 := by
    rw [hZ_eq]
    have := Finset.card_union_le Z₁ Z₂; wr_omega
  have hZ_le_a : Z.card ≤ lemma106A x.p := by
    have : Z.card ≤ 2 * lemma106B x.p := by dsimp only [lemma106B]; wr_omega
    exact le_trans this sc_lemma106_card_bound
  have hZ_CI0 : ∀ v ∈ Z, v ∈ (x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded ⟨0, by simp [lemma106L]⟩) (x.hN.avoids_center ⟨0, by simp [lemma106L]⟩))
      (x.C ⟨0, by simp [lemma106L]⟩)).verts := by
    intro v hv; rw [hZ_eq, Finset.mem_union] at hv
    rcases hv with h | h <;> [exact hZ1_CI0 v h; exact hZ2_CI0 v h]
  have hZ_pen : ∀ z ∈ Z, z ∉ x.S.sites ∧ z ∉ (x.C ⟨x.p + 17, by simp [lemma106L]⟩).verts ∧
      z ∉ (x.T.outerSubgraph x.arcChoice
        (x.T.fullTrace x.hR (x.hN.grounded ⟨x.p + 17, by simp [lemma106L]⟩)
          (x.hN.avoids_center ⟨x.p + 17, by simp [lemma106L]⟩))).verts :=
    fun z hz => sc_ci0_misses_penultimate_and_sites x.T hCyl x.arcChoice x.hN (hZ_CI0 z hz)
  have hMZ_set : Wram.markSet M_Z = (Z : Set ℕ) := sc_markSet_filter_eq hMZlen
  have hS1 := sc_surviving_paths_substrip hS hZ1_sub hMZlen hMZ_set hn2 hZ_le_z
    hX1a_sub hY1a_sub (by wr_omega) (fun q hq => (hQ1a_props q hq).2.2.2) hQ1a_orig
    hPl1 hIso1 hFlat1 hends1 hmono1 hanti1
  have hS2 := sc_surviving_paths_substrip hS hZ2_sub hMZlen hMZ_set hn2 hZ_le_z
    hX2a_sub hY2a_sub (by wr_omega) (fun q hq => (hQ2a_props q hq).2.2.2) hQ2a_orig
    hPl2 hIso2 hFlat2 hends2 hmono2 hanti2
  wr_set Q₁_orig : Transaction := ⟨survivingPaths Q1a_orig.paths M_Z x.nTarget⟩
  wr_set Q₂_orig : Transaction := ⟨survivingPaths Q2a_orig.paths M_Z x.nTarget⟩
  wr_set Q₁ := canonicalLiftTx x.S.graph Z Q₁_orig
  wr_set Q₂ := canonicalLiftTx x.S.graph Z Q₂_orig
  wr_set XQ₁ := subSlice X1a (X1a.idxOf (Q₁_orig.paths.getD 0 ⟨[], []⟩).first)
    (X1a.idxOf (Q₁_orig.paths.getD (x.nTarget - 1) ⟨[], []⟩).first)
  wr_set YQ₁ := subSlice Y1a (Y1a.idxOf (Q₁_orig.paths.getD (x.nTarget - 1) ⟨[], []⟩).last)
    (Y1a.idxOf (Q₁_orig.paths.getD 0 ⟨[], []⟩).last)
  wr_set XQ₂ := subSlice X2a (X2a.idxOf (Q₂_orig.paths.getD 0 ⟨[], []⟩).first)
    (X2a.idxOf (Q₂_orig.paths.getD (x.nTarget - 1) ⟨[], []⟩).first)
  wr_set YQ₂ := subSlice Y2a (Y2a.idxOf (Q₂_orig.paths.getD (x.nTarget - 1) ⟨[], []⟩).last)
    (Y2a.idxOf (Q₂_orig.paths.getD 0 ⟨[], []⟩).last)
  dsimp only at hS1 hS2
  have hQ1_orig_v : ∀ q ∈ Q₁.paths, ∃ p₀ ∈ x.P₁.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse := by
    intro q hq; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩; exact hS1.2.2.2.1 q0 hq0
  have hQ2_orig_v : ∀ q ∈ Q₂.paths, ∃ p₀ ∈ x.P₂.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse := by
    intro q hq; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩; exact hS2.2.2.2.1 q0 hq0
  have hDisj : Disjoint (stripSubgraph (deleteVertsSociety x.S Z) Q₁ XQ₁ YQ₁).verts
      (stripSubgraph (deleteVertsSociety x.S Z) Q₂ XQ₂ YQ₂).verts := by
    refine disjoint_stripSubgraphs (deleteVertsSociety_isValid hS Z)
      hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_ ?_
    · intro q₁ hq1 q₂ hq2
      obtain ⟨p₁, hp1, hv1⟩ := hQ1_orig_v q₁ hq1
      obtain ⟨p₂, hp2, hv2⟩ := hQ2_orig_v q₂ hq2
      rw [Set.disjoint_left]; intro v h1 h2
      have h1' : v ∈ p₁.verts := hv1.elim (fun h => h ▸ h1) (fun h => List.mem_reverse.mp (h ▸ h1))
      have h2' : v ∈ p₂.verts := hv2.elim (fun h => h ▸ h2) (fun h => List.mem_reverse.mp (h ▸ h2))
      exact Set.disjoint_left.mp (hPdisj p₁ hp1 p₂ hp2) h1' h2'
    · rw [Set.disjoint_left]; intro v h1 h2
      exact Set.disjoint_left.mp hBdisj
        (h1.elim (fun h => Or.inl (hS1.2.2.2.2.2.2.2.2.2.2.1.subset h))
                 (fun h => Or.inr (hS1.2.2.2.2.2.2.2.2.2.2.2.1.subset h)))
        (h2.elim (fun h => Or.inl (hS2.2.2.2.2.2.2.2.2.2.2.1.subset h))
                 (fun h => Or.inr (hS2.2.2.2.2.2.2.2.2.2.2.2.1.subset h)))
  have htake1 : (⟨(Q₁_orig.paths.drop 0).take (x.nTarget - 0)⟩ : Transaction) = Q₁_orig := by
    have h1 : Q₁_orig.paths.length = x.nTarget := hS1.1
    dsimp only [Q₁_orig] at h1 ⊢; congr 1; simp [h1]
  have htake2 : (⟨(Q₂_orig.paths.drop 0).take (x.nTarget - 0)⟩ : Transaction) = Q₂_orig := by
    have h2 : Q₂_orig.paths.length = x.nTarget := hS2.1
    dsimp only [Q₂_orig] at h2 ⊢; congr 1; simp [h2]
  have hlen_sub : ∀ {L A : List ℕ}, L.Nodup → L.Sublist A → IsSegmentList x.S.sites A →
      L.length ≤ x.S.sites.length ∧ ∀ v ∈ L, v < x.S.graph.n := by
    intro L A hnd hsub hseg
    have hsubS : L.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (isSegmentList_subset hseg v (hsub.subset (List.mem_toFinset.mp hv)))
    have hcard := Finset.card_le_card hsubS
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hS.2.1] at hcard
    exact ⟨hcard, fun v hv => hS.2.2 v (isSegmentList_subset hseg v (hsub.subset hv))⟩
  have hX1a_ok := hlen_sub hX1a_nd hX1a_sub hOT1.1.2.2.1
  have hY1a_ok := hlen_sub hY1a_nd hY1a_sub hOT1.1.2.2.2.1
  have hX2a_ok := hlen_sub hX2a_nd hX2a_sub hOT2.1.2.2.1
  have hY2a_ok := hlen_sub hY2a_nd hY2a_sub hOT2.1.2.2.2.1
  have hQ1_len : Q₁.paths.length = x.nTarget := by
    dsimp only [Q₁, canonicalLiftTx]; rw [List.length_map]; exact hS1.1
  have hQ2_len : Q₂.paths.length = x.nTarget := by
    dsimp only [Q₂, canonicalLiftTx]; rw [List.length_map]; exact hS2.1
  refine ⟨⟨⟨hMZlen, hMZ_set, hZ_le_a, hZ_pen, hS1.1, hS2.1,
      le_trans hS1.2.1 hQ1a_enc, le_trans hS2.2.1 hQ2a_enc, hS1.2.2.1, hS2.2.2.1,
      hQ1_len, hQ2_len,
      hQ1_orig_v, hQ2_orig_v,
      hS1.2.2.2.2.2.2.2.2.2.2.1, hS1.2.2.2.2.2.2.2.2.2.2.2.1,
      hS2.2.2.2.2.2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.2.2.2.2.2.1,
      stripBanksTrimmed_subSlice x.S.graph Z rfl rfl hS1.2.2.2.2.1 hS1.2.2.2.2.2.1
        hS1.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.2.2.1,
      stripBanksTrimmed_subSlice x.S.graph Z rfl rfl hS2.2.2.2.2.1 hS2.2.2.2.2.2.1
        hS2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.2.1,
      hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hDisj⟩⟩, ?_, ?_⟩
  · refine ⟨⟨⟨hS, fun z hz => (hZ_pen z hz).1, hMZlen, hMZ_set,
      hX1a_nd, hY1a_nd, hX1a_ok.1, hY1a_ok.1, hX1a_ok.2, hY1a_ok.2, by dsimp only; wr_omega,
      by dsimp only; exact le_of_eq hS1.1.symm,
      fun q hq => let h := hS1.2.2.1 q hq; ⟨h.1, fun v hv => (h.2.1 v hv).1, h.2.2.1⟩,
      hS1.2.2.2.2.1, hS1.2.2.2.2.2.1, hS1.2.2.2.2.2.2.1,
      hS1.2.2.2.2.2.2.2.1, hS1.2.2.2.2.2.2.2.2.1, hS1.2.2.2.2.2.2.2.2.2.1,
      fun q hq v hv => by rw [htake1] at hq; exact (hS1.2.2.1 q hq).2.1 v hv |>.2,
      fun q hq => by rw [htake1] at hq; exact (hS1.2.2.1 q hq).2.2.2,
      by dsimp only; rw [htake1]; exact hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by dsimp only; rw [htake1]; exact hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      rfl, hS1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by dsimp only; rw [htake1]; exact hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  · refine ⟨⟨⟨hS, fun z hz => (hZ_pen z hz).1, hMZlen, hMZ_set,
      hX2a_nd, hY2a_nd, hX2a_ok.1, hY2a_ok.1, hX2a_ok.2, hY2a_ok.2, by dsimp only; wr_omega,
      by dsimp only; exact le_of_eq hS2.1.symm,
      fun q hq => let h := hS2.2.2.1 q hq; ⟨h.1, fun v hv => (h.2.1 v hv).1, h.2.2.1⟩,
      hS2.2.2.2.2.1, hS2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.1,
      hS2.2.2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.2.2.2.1,
      fun q hq v hv => by rw [htake2] at hq; exact (hS2.2.2.1 q hq).2.1 v hv |>.2,
      fun q hq => by rw [htake2] at hq; exact (hS2.2.2.1 q hq).2.2.2,
      by dsimp only; rw [htake2]; exact hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by dsimp only; rw [htake2]; exact hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      rfl, hS2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by dsimp only; rw [htake2]; exact hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- Pure arithmetic setup for `stripCutsTwo_meets_gen`, kept out of the `SE` context so `sep_omega`
sees only a minimal linear-arithmetic context during symbolic execution. -/
private lemma sc_two_setup {w C_disk : ℕ} {CFac : ℕ → ℕ} {x : StripCutsTwoInput}
    {g sp xp1 yp1 tx1 xp2 yp2 tx2 r0Ptr mci mzOut q1Out out1Buf q2Out out2Buf curHp : ℕ}
    (hSpace : ∀ p n m sLen pw1 tx1Len pw2 tx2Len r0Len, pw1 ≤ tx1Len → pw2 ≤ tx2Len →
      stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p +
        flatTransHeapSlot C_disk n m sLen p + flatTransHeapSlot C_disk n m sLen p +
        C_disk * (n + m + sLen + 1) + C_disk * (n + m + sLen + 1) ≤
        CFac p * (n + m + sLen + tx1Len + tx2Len + r0Len + 1))
    (hPre : StripCutsTwoPre x)
    (hFit : StripCutsTwoFit w CFac x g sp xp1 yp1 tx1 xp2 yp2 tx2 r0Ptr mci
      mzOut q1Out out1Buf q2Out out2Buf curHp) :
    let n := x.S.graph.n
    let m := x.S.graph.m
    let sLen := x.S.sites.length
    let pw1 := x.P₁.paths.length
    let pw2 := x.P₂.paths.length
    let tx1Len := x.P₁.encode.length
    let tx2Len := x.P₂.encode.length
    let r0Len := (x.C ⟨0, by simp [lemma106L]⟩).verts.length
    let inSz := stripTwoInputSize x.S x.P₁ x.P₂ r0Len
    x.p * x.p < 2 ^ w ∧ x.p ^ 3 < 2 ^ w ∧
    (16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3 < 2 ^ w ∧
    2000 < 2 ^ w ∧
    stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len x.p +
      flatTransHeapSlot C_disk n m sLen x.p + flatTransHeapSlot C_disk n m sLen x.p +
      C_disk * (n + m + sLen + 1) + C_disk * (n + m + sLen + 1) ≤
      CFac x.p * inSz ∧
    curHp + (167 * n + 95 * m + 12 * sLen + 8 * pw1 + 2 * tx1Len + 8 * pw2 + 2 * tx2Len +
      4 * r0Len + 388 * x.p ^ 3 + 144) < 2 ^ w := by
  obtain ⟨_, _, hp5, hn2, _, _, hord1, _, _, _, _, _, _⟩ := hPre.holds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhpfit, hpw1fit, _, _⟩ := hFit.holds
  have hpw1_le : x.P₁.paths.length ≤ x.P₁.encode.length := sc_tx_paths_le_encode x.P₁
  have hpw2_le : x.P₂.paths.length ≤ x.P₂.encode.length := sc_tx_paths_le_encode x.P₂
  have hp3_eq : x.p ^ 3 = x.p * x.p * x.p := by simp [pow_succ]
  have hp3_pos : 125 ≤ x.p ^ 3 := sc_p3_pos hp5
  have hz_ord1 : 97 * x.p ^ 3 * ((16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3 + 40) ≤
      x.P₁.paths.length := by
    have h1 := sc_lemma106_order_bound (p := x.p) (n := x.nTarget) (f := 2) hn2 le_rfl
    dsimp only [lemma106B] at h1
    have heq : 2 * (8 * x.p ^ 3) = 16 * x.p ^ 3 := by wr_omega
    rw [heq] at h1; exact le_trans h1 hord1
  have hw'_le_pw1 : (16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3 ≤ x.P₁.paths.length := by
    have : 1 * ((16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3) ≤
        97 * x.p ^ 3 * ((16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3 + 40) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hp3_lt_w : x.p ^ 3 < 2 ^ w := by wr_omega
  have hp2_lt_w : x.p * x.p < 2 ^ w := by
    have : x.p * x.p ≤ x.p * x.p * x.p := Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have hsp_le := hSpace x.p x.S.graph.n x.S.graph.m x.S.sites.length
    x.P₁.paths.length x.P₁.encode.length x.P₂.paths.length x.P₂.encode.length
    (x.C ⟨0, by simp [lemma106L]⟩).verts.length hpw1_le hpw2_le
  have hws_eq : stripTwoWorkSpace x.S.graph.n x.S.graph.m x.S.sites.length
      x.P₁.paths.length x.P₁.encode.length x.P₂.paths.length x.P₂.encode.length
      (x.C ⟨0, by simp [lemma106L]⟩).verts.length x.p =
      167 * x.S.graph.n + 95 * x.S.graph.m + 12 * x.S.sites.length +
      8 * x.P₁.paths.length + 2 * x.P₁.encode.length +
      8 * x.P₂.paths.length + 2 * x.P₂.encode.length +
      4 * (x.C ⟨0, by simp [lemma106L]⟩).verts.length + 388 * x.p ^ 3 + 144 := by
    simp only [stripTwoWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
      stripExtractSpace, flatDrawStripSocSpace]; wr_omega
  have hws_lt : curHp + (167 * x.S.graph.n + 95 * x.S.graph.m + 12 * x.S.sites.length +
      8 * x.P₁.paths.length + 2 * x.P₁.encode.length +
      8 * x.P₂.paths.length + 2 * x.P₂.encode.length +
      4 * (x.C ⟨0, by simp [lemma106L]⟩).verts.length + 388 * x.p ^ 3 + 144) < 2 ^ w := by
    dsimp only [stripTwoInputSize] at hhpfit hsp_le
    wr_omega
  exact ⟨hp2_lt_w, hp3_lt_w, by wr_omega, by wr_omega, hsp_le, hws_lt⟩

private lemma sc_two_ptr_bounds {w curHp mz2 q1a q2a out1a out2a ftWs1 ftWs2 incBuf extWs
    drawWs1 drawWs2 res1 n m sLen pw1 tx1Len pw2 tx2Len r0Len p : ℕ}
    (h1 : mz2 = curHp + n)
    (h2 : q1a = mz2 + n)
    (h3 : q2a = q1a + tx1Len)
    (h4 : out1a = q2a + tx2Len)
    (h5 : out2a = out1a + 8 + 2 * sLen + 2 * n + 2 * m)
    (h6 : ftWs1 = out2a + 8 + 2 * sLen + 2 * n + 2 * m)
    (h7 : ftWs2 = ftWs1 + 75 * n + 38 * m + 2 * sLen + 8 * pw1 + tx1Len + 2 * r0Len + 194 * p ^ 3 + 51)
    (h8 : incBuf = ftWs2 + 75 * n + 38 * m + 2 * sLen + 8 * pw2 + tx2Len + 2 * r0Len + 194 * p ^ 3 + 51)
    (h9 : extWs = incBuf + n + 1 + 4 * m)
    (h10 : drawWs1 = extWs + 8 * n + 3 * m + 10)
    (h11 : drawWs2 = drawWs1 + n + 4 * m + 2 * sLen + 5)
    (h12 : res1 = drawWs2 + n + 4 * m + 2 * sLen + 5)
    (hws : curHp + (167 * n + 95 * m + 12 * sLen + 8 * pw1 + 2 * tx1Len + 8 * pw2 + 2 * tx2Len +
      4 * r0Len + 388 * p ^ 3 + 144) < 2 ^ w) :
    curHp + n < 2 ^ w ∧
    mz2 + n < 2 ^ w ∧
    q1a + tx1Len < 2 ^ w ∧
    q2a + tx2Len < 2 ^ w ∧
    out1a + flatBlockOutSpace n m sLen < 2 ^ w ∧
    out2a + flatBlockOutSpace n m sLen < 2 ^ w ∧
    ftWs1 + flatTransWorkSpace n m sLen pw1 tx1Len r0Len p < 2 ^ w ∧
    ftWs2 + flatTransWorkSpace n m sLen pw2 tx2Len r0Len p < 2 ^ w ∧
    incBuf + (n + 1 + (m + m) + (m + m) + 0) < 2 ^ w ∧
    incBuf + n + 1 < 2 ^ w ∧
    incBuf + n + 1 + (m + m) < 2 ^ w ∧
    out1a + 8 + sLen < 2 ^ w ∧
    out1a + 8 + sLen + sLen < 2 ^ w ∧
    out2a + 8 + sLen < 2 ^ w ∧
    out2a + 8 + sLen + sLen < 2 ^ w ∧
    extWs + stripExtractSpace n m < 2 ^ w ∧
    drawWs1 + flatDrawStripSocSpace n m sLen sLen < 2 ^ w ∧
    drawWs2 + flatDrawStripSocSpace n m sLen sLen < 2 ^ w ∧
    res1 + 1 < 2 ^ w ∧
    res1 + 1 + 4 < 2 ^ w := by
  simp only [flatBlockOutSpace, sc_flatTransWorkSpace_eq, stripExtractSpace, flatDrawStripSocSpace]
  have b13 : res1 + 1 + 4 < 2 ^ w := by
    have : res1 + 1 + 4 = curHp + (167 * n + 95 * m + 12 * sLen + 8 * pw1 + 2 * tx1Len + 8 * pw2 + 2 * tx2Len +
        4 * r0Len + 388 * p ^ 3 + 144) := by
      rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; ring
    exact this ▸ hws
  have b12b : res1 + 1 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) b13
  have b12 : drawWs2 + (n + 4 * m + sLen + sLen + 5) < 2 ^ w := by
    have : drawWs2 + (n + 4 * m + sLen + sLen + 5) = res1 := by rw [h12]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b12b
  have b11 : drawWs1 + (n + 4 * m + sLen + sLen + 5) < 2 ^ w := by
    have : drawWs1 + (n + 4 * m + sLen + sLen + 5) = drawWs2 := by rw [h11]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b12
  have b10 : extWs + (8 * n + 3 * m + 10) < 2 ^ w := by
    have : extWs + (8 * n + 3 * m + 10) = drawWs1 := by rw [h10]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b11
  have b9 : incBuf + (n + 1 + 4 * m) < 2 ^ w := by
    have : incBuf + (n + 1 + 4 * m) = extWs := by rw [h9]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b10
  have b8 : ftWs2 + (75 * n + 38 * m + 2 * sLen + 8 * pw2 + tx2Len + 2 * r0Len + 194 * p ^ 3 + 51) < 2 ^ w := by
    have : ftWs2 + (75 * n + 38 * m + 2 * sLen + 8 * pw2 + tx2Len + 2 * r0Len + 194 * p ^ 3 + 51) = incBuf := by
      rw [h8]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b9
  have b7 : ftWs1 + (75 * n + 38 * m + 2 * sLen + 8 * pw1 + tx1Len + 2 * r0Len + 194 * p ^ 3 + 51) < 2 ^ w := by
    have : ftWs1 + (75 * n + 38 * m + 2 * sLen + 8 * pw1 + tx1Len + 2 * r0Len + 194 * p ^ 3 + 51) = ftWs2 := by
      rw [h7]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b8
  have b6 : out2a + (8 + 2 * sLen + 2 * n + 2 * m) < 2 ^ w := by
    have : out2a + (8 + 2 * sLen + 2 * n + 2 * m) = ftWs1 := by rw [h6]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b7
  have b5 : out1a + (8 + 2 * sLen + 2 * n + 2 * m) < 2 ^ w := by
    have : out1a + (8 + 2 * sLen + 2 * n + 2 * m) = out2a := by rw [h5]; ring
    rw [this]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b6
  have b4 : q2a + tx2Len < 2 ^ w := by rw [← h4]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b5
  have b3 : q1a + tx1Len < 2 ^ w := by rw [← h3]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b4
  have b2 : mz2 + n < 2 ^ w := by rw [← h2]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b3
  have b1 : curHp + n < 2 ^ w := by rw [← h1]; exact lt_of_le_of_lt (Nat.le_add_right _ _) b2
  refine ⟨b1, b2, b3, b4, b5, b6, b7, b8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, b10, b11, b12, b12b, b13⟩
  · exact (show incBuf + (n + 1 + (m + m) + (m + m) + 0) = incBuf + (n + 1 + 4 * m) by ring) ▸ b9
  · exact lt_of_le_of_lt (show incBuf + n + 1 ≤ incBuf + (n + 1 + 4 * m) by
      rw [show incBuf + (n + 1 + 4 * m) = incBuf + n + 1 + 4 * m by ring]; exact Nat.le_add_right _ _) b9
  · exact lt_of_le_of_lt (show incBuf + n + 1 + (m + m) ≤ incBuf + (n + 1 + 4 * m) by
      rw [show incBuf + (n + 1 + 4 * m) = incBuf + n + 1 + (m + m) + (m + m) by ring]; exact Nat.le_add_right _ _) b9
  · exact lt_of_le_of_lt (show out1a + 8 + sLen ≤ out1a + (8 + 2 * sLen + 2 * n + 2 * m) by
      rw [show out1a + (8 + 2 * sLen + 2 * n + 2 * m) = out1a + 8 + sLen + (sLen + 2 * n + 2 * m) by ring]
      exact Nat.le_add_right _ _) b5
  · exact lt_of_le_of_lt (show out1a + 8 + sLen + sLen ≤ out1a + (8 + 2 * sLen + 2 * n + 2 * m) by
      rw [show out1a + (8 + 2 * sLen + 2 * n + 2 * m) = out1a + 8 + sLen + sLen + (2 * n + 2 * m) by ring]
      exact Nat.le_add_right _ _) b5
  · exact lt_of_le_of_lt (show out2a + 8 + sLen ≤ out2a + (8 + 2 * sLen + 2 * n + 2 * m) by
      rw [show out2a + (8 + 2 * sLen + 2 * n + 2 * m) = out2a + 8 + sLen + (sLen + 2 * n + 2 * m) by ring]
      exact Nat.le_add_right _ _) b6
  · exact lt_of_le_of_lt (show out2a + 8 + sLen + sLen ≤ out2a + (8 + 2 * sLen + 2 * n + 2 * m) by
      rw [show out2a + (8 + 2 * sLen + 2 * n + 2 * m) = out2a + 8 + sLen + sLen + (2 * n + 2 * m) by ring]
      exact Nat.le_add_right _ _) b6

private lemma sc_two_ftPre1 {x : StripCutsTwoInput} (hPre : StripCutsTwoPre x) (rem : ℕ) :
    FlatTransPre ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P₁, x.X₁, x.Y₁, x.D₁⟩, x.p, (16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3,
      x.M_CI0⟩, rem⟩ := by
  obtain ⟨hS, hCyl, hp5, hn2, hOT1, _, hord1, _, _, _, hnoKp, hMCI_len, hMCI_iff⟩ := hPre.holds
  have hz_ord1 : 97 * x.p ^ 3 * ((16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3 + 40) ≤
      x.P₁.paths.length := by
    have h1 := sc_lemma106_order_bound (p := x.p) (n := x.nTarget) (f := 2) hn2 le_rfl
    dsimp only [lemma106B] at h1
    have heq : 2 * (8 * x.p ^ 3) = 16 * x.p ^ 3 := by wr_omega
    rw [heq] at h1; exact le_trans h1 hord1
  refine ⟨⟨hS, hCyl, hOT1, hp5, ?_, by simp [lemma106L], hz_ord1, hnoKp, hMCI_len, hMCI_iff⟩⟩
  dsimp only
  have : 1 * x.nTarget ≤ (16 * x.p ^ 3 + 1) * x.nTarget := Nat.mul_le_mul_right _ (by wr_omega)
  wr_omega

private lemma sc_two_ftPre2 {x : StripCutsTwoInput} (hPre : StripCutsTwoPre x) (rem : ℕ) :
    FlatTransPre ⟨⟨⟨x.S, x.R, x.T, x.hR, x.arcChoice, lemma106L x.p, by simp [lemma106L],
      x.C, x.hN, x.P₂, x.X₂, x.Y₂, x.D₂⟩, x.p, (16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3,
      x.M_CI0⟩, rem⟩ := by
  obtain ⟨hS, hCyl, hp5, hn2, _, hOT2, _, hord2, _, _, hnoKp, hMCI_len, hMCI_iff⟩ := hPre.holds
  have hz_ord2 : 97 * x.p ^ 3 * ((16 * x.p ^ 3 + 1) * x.nTarget + 16 * x.p ^ 3 + 40) ≤
      x.P₂.paths.length := by
    have h1 := sc_lemma106_order_bound (p := x.p) (n := x.nTarget) (f := 2) hn2 le_rfl
    dsimp only [lemma106B] at h1
    have heq : 2 * (8 * x.p ^ 3) = 16 * x.p ^ 3 := by wr_omega
    rw [heq] at h1; exact le_trans h1 hord2
  refine ⟨⟨hS, hCyl, hOT2, hp5, ?_, by simp [lemma106L], hz_ord2, hnoKp, hMCI_len, hMCI_iff⟩⟩
  dsimp only
  have : 1 * x.nTarget ≤ (16 * x.p ^ 3 + 1) * x.nTarget := Nat.mul_le_mul_right _ (by wr_omega)
  wr_omega

private structure ScTwoPtrs1 (w curHp mz2 q1a q2a out1a out2a ftWs1 ftWs2
    n m sLen pw1 tx1Len pw2 tx2Len r0Len p : ℕ) : Prop where
  hmz2 : mz2 = curHp + n
  hq1a : q1a = mz2 + n
  hq2a : q2a = q1a + tx1Len
  hout1a : out1a = q2a + tx2Len
  hout2a : out2a = out1a + 8 + 2 * sLen + 2 * n + 2 * m
  hftWs1 : ftWs1 = out2a + 8 + 2 * sLen + 2 * n + 2 * m
  hftWs2 : ftWs2 = ftWs1 + 75 * n + 38 * m + 2 * sLen + 8 * pw1 + tx1Len + 2 * r0Len + 194 * p ^ 3 + 51
  hws : curHp + (167 * n + 95 * m + 12 * sLen + 8 * pw1 + 2 * tx1Len + 8 * pw2 + 2 * tx2Len +
    4 * r0Len + 388 * p ^ 3 + 144) < 2 ^ w

private lemma sc_two_after_ftWs2 {w curHp mz2 q1a q2a out1a out2a ftWs1 ftWs2
    n m sLen pw1 tx1Len pw2 tx2Len r0Len p : ℕ}
    (h : ScTwoPtrs1 w curHp mz2 q1a q2a out1a out2a ftWs1 ftWs2 n m sLen pw1 tx1Len pw2 tx2Len r0Len p) :
    ftWs2 + (86 * n + 53 * m + 6 * sLen + 8 * pw2 + tx2Len + 2 * r0Len + 194 * p ^ 3 + 77) < 2 ^ w := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; wr_omega

private lemma sc_two_after_incBuf {w ftWs2 incBuf n m sLen pw2 tx2Len r0Len p : ℕ}
    (h1 : incBuf = ftWs2 + 75 * n + 38 * m + 2 * sLen + 8 * pw2 + tx2Len + 2 * r0Len + 194 * p ^ 3 + 51)
    (h2 : ftWs2 + (86 * n + 53 * m + 6 * sLen + 8 * pw2 + tx2Len + 2 * r0Len + 194 * p ^ 3 + 77) < 2 ^ w) :
    incBuf + (11 * n + 15 * m + 4 * sLen + 26) < 2 ^ w := by wr_omega

private structure BoxTwoBounds (C_disk : ℕ) (CFac : ℕ → ℕ) : Prop where
  hSpace : ∀ p n m sLen pw1 tx1Len pw2 tx2Len r0Len, pw1 ≤ tx1Len → pw2 ≤ tx2Len →
    stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p +
      flatTransHeapSlot C_disk n m sLen p + flatTransHeapSlot C_disk n m sLen p +
      C_disk * (n + m + sLen + 1) + C_disk * (n + m + sLen + 1) ≤
      CFac p * (n + m + sLen + tx1Len + tx2Len + r0Len + 1)
  hTime : ∀ p n m sLen tx1Len tx2Len r0Len,
    flatTransFactor C_disk p * (n + m + sLen + tx1Len + r0Len + 1) +
      flatTransFactor C_disk p * (n + m + sLen + tx2Len + r0Len + 1) +
      (60 * n + 40) + (360 * tx1Len + 100) + (360 * tx2Len + 100) +
      incBuildCost n m + (n + 4 * m) +
      stripEmitDrawnCost C_disk n m sLen tx1Len +
      stripEmitDrawnCost C_disk n m sLen tx2Len + 2000 ≤
      CFac p * (n + m + sLen + tx1Len + tx2Len + r0Len + 1)

private instance sc_two_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

private instance sc_two_affine_adj {o e n : ℕ} {adj : ℕ → List ℕ} : Affine (Assn.adj o e n adj) :=
  ⟨by unfold Assn.adj; exact (Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)⟩

private def scPack (A : Assn) : Assn := A
private lemma scPack_in (A : Assn) : A = scPack A := rfl
private lemma scPack_out (A : Assn) : scPack A = A := rfl
private instance scPack_affine {A : Assn} [h : Affine A] : Affine (scPack A) := h
attribute [local irreducible] scPack

private lemma sc_two_hp0_eq {curHp mz2 q1a q2a out1a out2a ftWs1 ftWs2 incBuf extWs
    drawWs1 drawWs2 res1 n m sLen pw1 tx1Len pw2 tx2Len r0Len p : ℕ}
    (hmz2 : mz2 = curHp + n)
    (hq1a : q1a = mz2 + n)
    (hq2a : q2a = q1a + tx1Len)
    (hout1a : out1a = q2a + tx2Len)
    (hout2a : out2a = out1a + 8 + 2 * sLen + 2 * n + 2 * m)
    (hftWs1 : ftWs1 = out2a + 8 + 2 * sLen + 2 * n + 2 * m)
    (hftWs2 : ftWs2 = ftWs1 + 75 * n + 38 * m + 2 * sLen + 8 * pw1 + tx1Len + 2 * r0Len + 194 * p ^ 3 + 51)
    (hincBuf : incBuf = ftWs2 + 75 * n + 38 * m + 2 * sLen + 8 * pw2 + tx2Len + 2 * r0Len + 194 * p ^ 3 + 51)
    (hextWs : extWs = incBuf + n + 1 + 4 * m)
    (hdrawWs1 : drawWs1 = extWs + 8 * n + 3 * m + 10)
    (hdrawWs2 : drawWs2 = drawWs1 + n + 4 * m + 2 * sLen + 5)
    (hres1 : res1 = drawWs2 + n + 4 * m + 2 * sLen + 5) :
    curHp + stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p = res1 + 1 + 4 := by
  simp only [stripTwoWorkSpace, flatBlockOutSpace, sc_flatTransWorkSpace_eq,
    stripExtractSpace, flatDrawStripSocSpace]
  rw [hres1, hdrawWs2, hdrawWs1, hextWs, hincBuf, hftWs2, hftWs1, hout2a, hout1a, hq2a, hq1a, hmz2]; ring

private lemma sc_two_ws_split_packed {curHp mz2 q1a q2a out1a out2a ftWs1 ftWs2 incBuf extWs
    drawWs1 drawWs2 res1 n m sLen pw1 tx1Len pw2 tx2Len r0Len p ftSlot emSlot extraHp rem total : ℕ}
    (htot : total = stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p +
      (ftSlot + (ftSlot + (emSlot + (emSlot + (extraHp + rem))))))
    (hmz2 : mz2 = curHp + n)
    (hq1a : q1a = mz2 + n)
    (hq2a : q2a = q1a + tx1Len)
    (hout1a : out1a = q2a + tx2Len)
    (hout2a : out2a = out1a + 8 + 2 * sLen + 2 * n + 2 * m)
    (hftWs1 : ftWs1 = out2a + 8 + 2 * sLen + 2 * n + 2 * m)
    (hftWs2 : ftWs2 = ftWs1 + 75 * n + 38 * m + 2 * sLen + 8 * pw1 + tx1Len + 2 * r0Len + 194 * p ^ 3 + 51)
    (hincBuf : incBuf = ftWs2 + 75 * n + 38 * m + 2 * sLen + 8 * pw2 + tx2Len + 2 * r0Len + 194 * p ^ 3 + 51)
    (hextWs : extWs = incBuf + n + 1 + 4 * m)
    (hdrawWs1 : drawWs1 = extWs + 8 * n + 3 * m + 10)
    (hdrawWs2 : drawWs2 = drawWs1 + n + 4 * m + 2 * sLen + 5)
    (hres1 : res1 = drawWs2 + n + 4 * m + 2 * sLen + 5) :
    Assn.free curHp total ≤
      Assn.free curHp n * Assn.free q1a tx1Len * Assn.block out1a (flatBlockOutSpace n m sLen) *
      Assn.free ftWs1 (flatTransWorkSpace n m sLen pw1 tx1Len r0Len p) *
      Assn.free (res1 + 1 + 4) (ftSlot + (ftSlot + (emSlot + (emSlot + (extraHp + rem))))) *
      scPack (Assn.free mz2 n * Assn.free q2a tx2Len * Assn.block out2a (flatBlockOutSpace n m sLen) *
        Assn.free ftWs2 (flatTransWorkSpace n m sLen pw2 tx2Len r0Len p)) *
      scPack (Assn.block res1 1 * Assn.block (res1 + 1) 4) *
      scPack (Assn.free incBuf (n + 1 + 4 * m) * Assn.block extWs (stripExtractSpace n m) *
        Assn.free drawWs1 (flatDrawStripSocSpace n m sLen sLen) *
        Assn.free drawWs2 (flatDrawStripSocSpace n m sLen sLen)) := by
  have e_mz2 : curHp + n = mz2 := hmz2.symm
  have e_q1a : mz2 + n = q1a := hq1a.symm
  have e_q2a : q1a + tx1Len = q2a := hq2a.symm
  have e_out1a : q2a + tx2Len = out1a := hout1a.symm
  have e_out2a : out1a + flatBlockOutSpace n m sLen = out2a := by
    simp only [flatBlockOutSpace]; rw [hout2a]; ring
  have e_ftWs1 : out2a + flatBlockOutSpace n m sLen = ftWs1 := by
    simp only [flatBlockOutSpace]; rw [hftWs1]; ring
  have e_ftWs2 : ftWs1 + flatTransWorkSpace n m sLen pw1 tx1Len r0Len p = ftWs2 := by
    simp only [sc_flatTransWorkSpace_eq]; rw [hftWs2]; ring
  have e_incBuf : ftWs2 + flatTransWorkSpace n m sLen pw2 tx2Len r0Len p = incBuf := by
    simp only [sc_flatTransWorkSpace_eq]; rw [hincBuf]; ring
  have e_extWs : incBuf + (n + 1 + 4 * m) = extWs := by rw [hextWs]; ring
  have e_drawWs1 : extWs + stripExtractSpace n m = drawWs1 := by
    simp only [stripExtractSpace]; rw [hdrawWs1]; ring
  have e_drawWs2 : drawWs1 + flatDrawStripSocSpace n m sLen sLen = drawWs2 := by
    simp only [flatDrawStripSocSpace]; rw [hdrawWs2]; ring
  have e_res1 : drawWs2 + flatDrawStripSocSpace n m sLen sLen = res1 := by
    simp only [flatDrawStripSocSpace]; rw [hres1]; ring
  have e_hp0 := sc_two_hp0_eq hmz2 hq1a hq2a hout1a hout2a hftWs1 hftWs2 hincBuf hextWs hdrawWs1 hdrawWs2 hres1
  rw [htot, sc_free_split, sc_two_ws_split curHp n m sLen pw1 tx1Len pw2 tx2Len r0Len p]
  rw [e_mz2, e_q1a, e_q2a, e_out1a, e_out2a, e_ftWs1, e_ftWs2, e_incBuf, e_extWs, e_drawWs1,
      e_drawWs2, e_res1, e_hp0, scPack_out, scPack_out, scPack_out]
  have hL : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Assn,
      a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 =
      (a0 * a2 * a4 * a6 * a14) * (a1 * a3 * a5 * a7) * (a12 * a13) * (a8 * a9 * a10 * a11) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    have h1 : a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 = (a0 * a2 * a4 * a6) * (a1 * a3 * a5 * a7) := by ac_rfl
    have h2 : a8 * a9 * a10 * a11 * a12 * a13 * a14 = a14 * (a12 * a13) * (a8 * a9 * a10 * a11) := by ac_rfl
    rw [show a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 =
        (a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7) * (a8 * a9 * a10 * a11 * a12 * a13 * a14) by simp only [mul_assoc],
      h1, h2]
    ac_rfl
  rw [hL]
  have h1 : Assn.free curHp n * Assn.free q1a tx1Len * Assn.free out1a (flatBlockOutSpace n m sLen) *
      Assn.free ftWs1 (flatTransWorkSpace n m sLen pw1 tx1Len r0Len p) *
      Assn.free (res1 + 1 + 4) (ftSlot + (ftSlot + (emSlot + (emSlot + (extraHp + rem))))) ≤
      Assn.free curHp n * Assn.free q1a tx1Len * Assn.block out1a (flatBlockOutSpace n m sLen) *
      Assn.free ftWs1 (flatTransWorkSpace n m sLen pw1 tx1Len r0Len p) *
      Assn.free (res1 + 1 + 4) (ftSlot + (ftSlot + (emSlot + (emSlot + (extraHp + rem))))) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (sc_free_le_block _ _)) le_rfl) le_rfl
  have h2 : Assn.free mz2 n * Assn.free q2a tx2Len * Assn.free out2a (flatBlockOutSpace n m sLen) *
      Assn.free ftWs2 (flatTransWorkSpace n m sLen pw2 tx2Len r0Len p) ≤
      Assn.free mz2 n * Assn.free q2a tx2Len * Assn.block out2a (flatBlockOutSpace n m sLen) *
      Assn.free ftWs2 (flatTransWorkSpace n m sLen pw2 tx2Len r0Len p) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (sc_free_le_block _ _)) le_rfl
  have h3 : Assn.free res1 1 * Assn.free (res1 + 1) 4 ≤ Assn.block res1 1 * Assn.block (res1 + 1) 4 :=
    Assn.mul_le_mul_of_le (sc_free_le_block _ _) (sc_free_le_block _ _)
  have h4 : Assn.free incBuf (n + 1 + 4 * m) * Assn.free extWs (stripExtractSpace n m) *
      Assn.free drawWs1 (flatDrawStripSocSpace n m sLen sLen) *
      Assn.free drawWs2 (flatDrawStripSocSpace n m sLen sLen) ≤
      Assn.free incBuf (n + 1 + 4 * m) * Assn.block extWs (stripExtractSpace n m) *
      Assn.free drawWs1 (flatDrawStripSocSpace n m sLen sLen) *
      Assn.free drawWs2 (flatDrawStripSocSpace n m sLen sLen) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (sc_free_le_block _ _)) le_rfl) le_rfl
  have hR : (Assn.free curHp n * Assn.free q1a tx1Len * Assn.block out1a (flatBlockOutSpace n m sLen) *
      Assn.free ftWs1 (flatTransWorkSpace n m sLen pw1 tx1Len r0Len p) *
      Assn.free (res1 + 1 + 4) (ftSlot + (ftSlot + (emSlot + (emSlot + (extraHp + rem)))))) *
      (Assn.free mz2 n * Assn.free q2a tx2Len * Assn.block out2a (flatBlockOutSpace n m sLen) *
      Assn.free ftWs2 (flatTransWorkSpace n m sLen pw2 tx2Len r0Len p)) *
      (Assn.block res1 1 * Assn.block (res1 + 1) 4) *
      (Assn.free incBuf (n + 1 + 4 * m) * Assn.block extWs (stripExtractSpace n m) *
      Assn.free drawWs1 (flatDrawStripSocSpace n m sLen sLen) *
      Assn.free drawWs2 (flatDrawStripSocSpace n m sLen sLen)) =
      Assn.free curHp n * Assn.free q1a tx1Len * Assn.block out1a (flatBlockOutSpace n m sLen) *
      Assn.free ftWs1 (flatTransWorkSpace n m sLen pw1 tx1Len r0Len p) *
      Assn.free (res1 + 1 + 4) (ftSlot + (ftSlot + (emSlot + (emSlot + (extraHp + rem))))) *
      (Assn.free mz2 n * Assn.free q2a tx2Len * Assn.block out2a (flatBlockOutSpace n m sLen) *
      Assn.free ftWs2 (flatTransWorkSpace n m sLen pw2 tx2Len r0Len p)) *
      (Assn.block res1 1 * Assn.block (res1 + 1) 4) *
      (Assn.free incBuf (n + 1 + 4 * m) * Assn.block extWs (stripExtractSpace n m) *
      Assn.free drawWs1 (flatDrawStripSocSpace n m sLen sLen) *
      Assn.free drawWs2 (flatDrawStripSocSpace n m sLen sLen)) := by simp only [mul_assoc]
  rw [← hR]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3) h4

private lemma sc2_generalize_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q = Q' → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

set_option maxHeartbeats 1800000 in
private theorem stripCutsTwo_meets_gen {w C_disk : ℕ} {CFac : ℕ → ℕ} {prog : Program}
    {f findFlatP unionMaskP selectSurvP incBuildP emitDrawnP : ℕ}
    (hp : prog.procs[f]? = some (stripCutsTwo findFlatP unionMaskP selectSurvP incBuildP emitDrawnP))
    (hft : Meets w prog findFlatP ((flatTransSpec w C_disk).withCost fun x _ =>
      flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1)))
    (hunion : Meets w prog unionMaskP ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hsurv : Meets w prog selectSurvP ((flatSelectSurvivingTxSpec w).withCost fun x _ => 360 * x.1.encode.length + 100))
    (hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hemit : Meets w prog emitDrawnP ((stripEmitDrawnSubstripSpec w C_disk).withCost fun x _ =>
      stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length))
    (hbnd : BoxTwoBounds C_disk CFac) :
    Meets w prog f (stripCutsTwoSpec w CFac) := by
  have hbox : BoxTwoProcs w C_disk prog findFlatP unionMaskP selectSurvP incBuildP emitDrawnP :=
    ⟨hft, hunion, hsurv, hinc, hemit⟩
  clear hft hunion hsurv hinc hemit
  sep_enter ⟨S, R, T, hR, arcChoice, p, nTarget, C, hN, P₁, X₁, Y₁, D₁, P₂, X₂, Y₂, D₂, M_CI0, rem⟩
    with hPre hFit
  refine sc2_generalize_post fun postFn hPost => ?_
  obtain ⟨hp2_lt_w, hp3_lt_w, hw'_lt_w, hw3, hsp_le', hhp_ws_exp⟩ :=
    sc_two_setup hbnd.hSpace hPre hFit
  dsimp only at hp2_lt_w hp3_lt_w hw'_lt_w hw3 hsp_le' hhp_ws_exp
  have hGenc_len : S.graph.encode.length = 2 + (S.graph.m + S.graph.m) := sc_graph_encode_len S.graph
  have hG0 : S.graph.encode[0]'(by wr_omega) = S.graph.n := rfl
  have hG1 : S.graph.encode[1]'(by wr_omega) = S.graph.m := rfl
  have htx1_pos : 0 < P₁.encode.length := by simp [Transaction.encode]
  have htx2_pos : 0 < P₂.encode.length := by simp [Transaction.encode]
  have htx1_0 : P₁.encode[0]'htx1_pos = P₁.paths.length := rfl
  have htx2_0 : P₂.encode[0]'htx2_pos = P₂.paths.length := rfl
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_mul_lt : p * p * p < 2 ^ w := by rw [← hp3_eq]; exact hp3_lt_w
  -- Pack unused atoms before header loads & pointer arithmetic
  sep_apply (scPack_in (Assn.free mzOut S.graph.n * Assn.free q1Out P₁.encode.length * Assn.free q2Out P₂.encode.length))
  sep_apply (scPack_in (Assn.block out1Buf (flatBlockOutSpace S.graph.n S.graph.m S.sites.length) *
    Assn.block out2Buf (flatBlockOutSpace S.graph.n S.graph.m S.sites.length)))
  sep_apply (scPack_in (Assn.list sp S.sites * Assn.list r0Ptr (C ⟨0, by simp [lemma106L]⟩).verts * Assn.list mci M_CI0))
  sep_apply (scPack_in (Assn.list xp1 X₁ * Assn.list yp1 Y₁))
  sep_apply (scPack_in (Assn.list xp2 X₂ * Assn.list yp2 Y₂))
  -- Read `n, m, pw1, pw2` and compute workspace pointers (minimal context & packed heap!)
  sep_step; rw [hG0] at hn; subst hn
  sep_step; rw [hG1] at hm; subst hm
  sep_step; rw [htx1_0] at hpw1; subst hpw1
  sep_step; rw [htx2_0] at hpw2; subst hpw2
  sep_apply (scPack_in (Assn.list tx2 P₂.encode))
  sep_apply (scPack_in (Assn.list g S.graph.encode * Assn.list tx1 P₁.encode *
    Assn.free curHp (CFac p * stripTwoInputSize S P₁ P₂ (C ⟨0, by simp [lemma106L]⟩).verts.length + rem)))
  sep_step -- p3
  have hp3_1_eq : p3 = p ^ 3 := by rw [hp3_eq, hp3]
  subst hp3_1_eq
  clear hp3
  sep_step -- zCnt
  subst hzCnt
  sep_step -- wPrime
  subst hwPrime
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- mz1..ftWs1
  sep_step -- ftWs2
  have hptrs1 : ScTwoPtrs1 w curHp mz2 q1a q2a out1a out2a ftWs1 ftWs2
      S.graph.n S.graph.m S.sites.length P₁.paths.length P₁.encode.length
      P₂.paths.length P₂.encode.length (C ⟨0, by simp [lemma106L]⟩).verts.length p :=
    ⟨hmz2, hq1a, hq2a, hout1a, hout2a, hftWs1, hftWs2, hhp_ws_exp⟩
  have hws_ft2 := sc_two_after_ftWs2 hptrs1
  clear hmz2 hq1a hq2a hout1a hout2a hftWs1 hftWs2 hhp_ws_exp
  sep_step -- incBuf
  have hws_inc := sc_two_after_incBuf hincBuf hws_ft2
  have hincBuf_box : ∃ _ : Unit, incBuf = ftWs2 + 75 * S.graph.n + 38 * S.graph.m +
      2 * S.sites.length + 8 * P₂.paths.length + P₂.encode.length +
      2 * (C ⟨0, by simp [lemma106L]⟩).verts.length + 194 * p ^ 3 + 51 := ⟨(), hincBuf⟩
  clear hincBuf hws_ft2
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- extWs..hp0
  subst hhp0
  clear hws_inc
  obtain ⟨hmz2, hq1a, hq2a, hout1a, hout2a, hftWs1, hftWs2, hhp_ws_exp⟩ := hptrs1
  obtain ⟨_, hincBuf⟩ := hincBuf_box
  -- Unpack Phase-1 atoms & split `Assn.free curHp (CFac p * inSz + rem)` in one packed step
  sep_apply (scPack_out (Assn.list g S.graph.encode * Assn.list tx1 P₁.encode *
    Assn.free curHp (CFac p * stripTwoInputSize S P₁ P₂ (C ⟨0, by simp [lemma106L]⟩).verts.length + rem)))
  sep_apply (scPack_out (Assn.list sp S.sites * Assn.list r0Ptr (C ⟨0, by simp [lemma106L]⟩).verts * Assn.list mci M_CI0))
  sep_apply (scPack_out (Assn.list xp1 X₁ * Assn.list yp1 Y₁))
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let pw1 := P₁.paths.length
  let pw2 := P₂.paths.length
  let tx1Len := P₁.encode.length
  let tx2Len := P₂.encode.length
  let r0Len := (C ⟨0, by simp [lemma106L]⟩).verts.length
  let ftSlot := flatTransHeapSlot C_disk n m sLen p
  let emSlot := C_disk * (n + m + sLen + 1)
  obtain ⟨extraHp, hextraHp⟩ := Nat.exists_eq_add_of_le hsp_le'
  have hfree_total : CFac p * stripTwoInputSize S P₁ P₂ r0Len + rem =
      stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p +
      (ftSlot + (ftSlot + (emSlot + (emSlot + (extraHp + rem))))) := by
    dsimp only [ftSlot, emSlot, n, m, sLen, pw1, pw2, tx1Len, tx2Len, r0Len]
    wr_linarith only [hextraHp]
  have e_hp0 : curHp + stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p = res1 + 1 + 4 :=
    sc_two_hp0_eq hmz2 hq1a hq2a hout1a hout2a hftWs1 hftWs2 hincBuf hextWs hdrawWs1 hdrawWs2 hres1
  sep_apply (sc_two_ws_split_packed hfree_total hmz2 hq1a hq2a hout1a hout2a hftWs1 hftWs2
    hincBuf hextWs hdrawWs1 hdrawWs2 hres1)
  obtain ⟨hgfit, hspfit, hxp1fit, hyp1fit, htx1fit, hxp2fit, hyp2fit, htx2fit, hr0fit, hmcifit,
    hmzfit, hq1fit, hout1fit, hq2fit, hout2fit, hhpfit, hpw1fit, hpw2fit, _⟩ := hFit.holds
  dsimp only at hgfit hspfit hxp1fit hyp1fit htx1fit hxp2fit hyp2fit htx2fit hr0fit hmcifit
  dsimp only at hmzfit hq1fit hout1fit hq2fit hout2fit hhpfit hpw1fit hpw2fit
  clear hFit
  -- 1. `findFlatP` on family 1 (pre-prove all `< 2 ^ w` bounds via `sc_two_ptr_bounds` in <1ms)
  obtain ⟨hm1_fit, hm2_fit, hq1a_fit, hq2a_fit, hout1a_fit, hout2a_fit, hftWs1_fit, hftWs2_fit,
    hinc_fit, hdeg_fit, hadj_fit, hx1a_max_fit, hy1a_max_fit, hx2a_max_fit, hy2a_max_fit,
    hextWs_fit, hdrawWs1_fit, hdrawWs2_fit, hres1_fit, hhdr_fit⟩ :=
    sc_two_ptr_bounds hmz2 hq1a hq2a hout1a hout2a hftWs1 hftWs2 hincBuf hextWs hdrawWs1 hdrawWs2
      hres1 hhp_ws_exp
  clear hmz2 hq1a hq2a hout1a hout2a hftWs1 hftWs2 hincBuf hextWs hdrawWs1 hdrawWs2 hres1 hhp_ws_exp
  have hhp0_fit : (res1 + 1 + 4) + flatTransHeapSlot C_disk S.graph.n S.graph.m S.sites.length p +
      (ftSlot + (emSlot + (emSlot + (extraHp + rem)))) < 2 ^ w := by
    dsimp only [n, m, sLen, pw1, pw2, tx1Len, tx2Len, r0Len, ftSlot, emSlot] at e_hp0 hfree_total ⊢
    wr_linarith only [hhpfit, e_hp0, hfree_total]
  have hw1 : 1 < 2 ^ w := Nat.lt_trans (by decide) hw3
  let ftIn1 : FlatTransInput :=
    ⟨⟨⟨S, R, T, hR, arcChoice, lemma106L p, by simp [lemma106L], C, hN, P₁, X₁, Y₁, D₁⟩,
      p, (16 * p ^ 3 + 1) * nTarget + 16 * p ^ 3, M_CI0⟩,
      ftSlot + (emSlot + (emSlot + (extraHp + rem)))⟩
  have hFTPre1 : FlatTransPre ftIn1 := sc_two_ftPre1 hPre _
  have hft := hbox.hft
  sep_step from ftIn1 with hFTPost1 hhp1_le
  clear hFTPre1 hftWs1_fit hhp0_fit
  -- Pack family-1 done/dead/result atoms; unpack family-2 atoms
  sep_apply (scPack_in (Assn.list xp1 X₁ * Assn.list yp1 Y₁ * Assn.list tx1 P₁.encode))
  sep_apply (scPack_in (Assn.block ftWs1 (flatTransWorkSpace n m sLen pw1 tx1Len r0Len p) *
    Assn.block (q1a + Q_orig.encode.length) (tx1Len - Q_orig.encode.length)))
  sep_apply (scPack_in (Assn.list curHp M_Z * Assn.list q1a Q_orig.encode))
  sep_apply (scPack_in (flatBlockHitOut out1a hp1 S
    ((Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0)
    (canonicalLiftTx S.graph ((Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) Q_orig) XQ YQ))
  sep_apply (scPack_out (Assn.list xp2 X₂ * Assn.list yp2 Y₂))
  sep_apply (scPack_out (Assn.list tx2 P₂.encode))
  sep_apply (scPack_out (Assn.free mz2 n * Assn.free q2a tx2Len * Assn.block out2a (flatBlockOutSpace n m sLen) *
    Assn.free ftWs2 (flatTransWorkSpace n m sLen pw2 tx2Len r0Len p)))
  -- 2. `findFlatP` on family 2
  have hhp1_fit : hp1 + flatTransHeapSlot C_disk S.graph.n S.graph.m S.sites.length p +
      (emSlot + (emSlot + (extraHp + rem))) < 2 ^ w := by
    have h1 : hp1 + flatTransHeapSlot C_disk S.graph.n S.graph.m S.sites.length p +
        (emSlot + (emSlot + (extraHp + rem))) ≤
        (res1 + 1 + 4) + ftSlot + ftSlot + (emSlot + (emSlot + (extraHp + rem))) :=
      Nat.add_le_add_right (Nat.add_le_add_right hhp1_le _) _
    have h2 : (res1 + 1 + 4) + ftSlot + ftSlot + (emSlot + (emSlot + (extraHp + rem))) =
        curHp + CFac p * stripTwoInputSize S P₁ P₂ r0Len + rem := by
      dsimp only [n, m, sLen, pw1, pw2, tx1Len, tx2Len, r0Len, ftSlot, emSlot] at e_hp0 hfree_total ⊢
      wr_linarith only [e_hp0, hfree_total]
    rw [h2] at h1
    exact Nat.lt_of_le_of_lt h1 hhpfit
  let ftIn2 : FlatTransInput :=
    ⟨⟨⟨S, R, T, hR, arcChoice, lemma106L p, by simp [lemma106L], C, hN, P₂, X₂, Y₂, D₂⟩,
      p, (16 * p ^ 3 + 1) * nTarget + 16 * p ^ 3, M_CI0⟩,
      emSlot + (emSlot + (extraHp + rem))⟩
  have hFTPre2 : FlatTransPre ftIn2 := sc_two_ftPre2 hPre _
  sep_step from ftIn2 with hFTPost2 hhp2_le
  clear hft hFTPre2 hftWs2_fit hhp1_fit
  -- Pack all remaining read-only inputs (`sp, xp2, yp2, tx2, r0Ptr, mci`) + dead/later atoms
  sep_apply (scPack_in (Assn.list sp S.sites * Assn.list xp2 X₂ * Assn.list yp2 Y₂ *
    Assn.list tx2 P₂.encode * Assn.list r0Ptr (C ⟨0, by simp [lemma106L]⟩).verts * Assn.list mci M_CI0))
  sep_apply (scPack_in (Assn.block ftWs2 (flatTransWorkSpace n m sLen pw2 tx2Len r0Len p) *
    Assn.block (q2a + Q_orig_1.encode.length) (tx2Len - Q_orig_1.encode.length)))
  sep_apply (scPack_in (flatBlockHitOut out2a hp2 S
    ((Finset.range S.graph.n).filter fun v => M_Z_1.getD v 0 ≠ 0)
    (canonicalLiftTx S.graph ((Finset.range S.graph.n).filter fun v => M_Z_1.getD v 0 ≠ 0) Q_orig_1) XQ_1 YQ_1))
  sep_apply (scPack_in (Assn.list g S.graph.encode * Assn.free hp2 (emSlot + (emSlot + (extraHp + rem)))))
  sep_apply (scPack_out (Assn.list curHp M_Z * Assn.list q1a Q_orig.encode))
  sep_apply (scPack_out (Assn.free mzOut S.graph.n * Assn.free q1Out P₁.encode.length * Assn.free q2Out P₂.encode.length))
  sep_apply (scPack_out (Assn.block res1 1 * Assn.block (res1 + 1) 4))
  have hMZ1_len : M_Z.length = S.graph.n := hFTPost1.holds.1
  have hMZ2_len : M_Z_1.length = S.graph.n := hFTPost2.holds.1
  have hQ1a_enc : Q_orig.encode.length ≤ P₁.encode.length := hFTPost1.holds.2.2.2.2.1
  have hQ2a_enc : Q_orig_1.encode.length ≤ P₂.encode.length := hFTPost2.holds.2.2.2.2.1
  -- 3. `unionMaskP(mz1, mz2, mzOut, n)`
  have hmz_init : Assn.free mzOut S.graph.n = Assn.list mzOut (List.replicate S.graph.n 0) := rfl
  sep_apply hmz_init
  have hmz_rep_len : (List.replicate S.graph.n 0).length = S.graph.n := List.length_replicate
  have hmz1_m_fit : curHp + M_Z.length < 2 ^ w := by rw [hMZ1_len]; exact hm1_fit
  have hmz2_m_fit : mz2 + M_Z_1.length < 2 ^ w := by rw [hMZ2_len]; exact hm2_fit
  have hmzout_rep_fit : mzOut + (List.replicate S.graph.n 0).length < 2 ^ w := by
    rw [hmz_rep_len]; exact hmzfit
  have hunion := hbox.hunion
  sep_step from (M_Z, M_Z_1, List.replicate S.graph.n 0)
  clear hunion hmz1_m_fit hmz2_m_fit hmzout_rep_fit hm1_fit hm2_fit
  sep_apply (scPack_in (Assn.list curHp M_Z * Assn.list mz2 M_Z_1))
  wr_set M_Z_pool := flatUnionMask S.graph.n M_Z M_Z_1
  have hMZpool_eq : flatUnionMask M_Z.length M_Z M_Z_1 = M_Z_pool := by rw [hMZ1_len]
  rw [hMZpool_eq]
  have hMZpool_len : M_Z_pool.length = S.graph.n := flatUnionMask_length S.graph.n M_Z M_Z_1
  -- 4. `selectSurvP` on family 1 and family 2
  have hq1_init : Assn.free q1Out P₁.encode.length = Assn.list q1Out (List.replicate P₁.encode.length 0) := rfl
  have hq2_init : Assn.free q2Out P₂.encode.length = Assn.list q2Out (List.replicate P₂.encode.length 0) := rfl
  sep_apply hq1_init
  sep_apply hq2_init
  have hQ1a_vlt : ∀ q ∈ Q_orig.paths, ∀ v ∈ q.verts, v < M_Z_pool.length := fun q hq v hv => by
    rw [hMZpool_len]; exact ((hFTPost1.holds.2.2.2.2.2.1 q hq).2.1 v hv).1
  have hQ2a_vlt : ∀ q ∈ Q_orig_1.paths, ∀ v ∈ q.verts, v < M_Z_pool.length := fun q hq v hv => by
    rw [hMZpool_len]; exact ((hFTPost2.holds.2.2.2.2.2.1 q hq).2.1 v hv).1
  have hq1a_enc_fit : q1a + Q_orig.encode.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hQ1a_enc _) hq1a_fit
  have hq2a_enc_fit : q2a + Q_orig_1.encode.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hQ2a_enc _) hq2a_fit
  have hq1a_le_rep : Q_orig.encode.length ≤ (List.replicate P₁.encode.length 0).length := by simp [hQ1a_enc]
  have hq2a_le_rep : Q_orig_1.encode.length ≤ (List.replicate P₂.encode.length 0).length := by simp [hQ2a_enc]
  have hq1out_rep_fit : q1Out + (List.replicate P₁.encode.length 0).length < 2 ^ w := by simp [hq1fit]
  have hq2out_rep_fit : q2Out + (List.replicate P₂.encode.length 0).length < 2 ^ w := by simp [hq2fit]
  have hmzpool_fit : mzOut + M_Z_pool.length < 2 ^ w := by rw [hMZpool_len]; exact hmzfit
  have hsurv := hbox.hsurv
  sep_step from (Q_orig, M_Z_pool, nTarget, List.replicate P₁.encode.length 0)
  sep_step from (Q_orig_1, M_Z_pool, nTarget, List.replicate P₂.encode.length 0)
  clear hsurv hq1a_enc_fit hq2a_enc_fit hq1a_le_rep hq2a_le_rep hq1out_rep_fit hq2out_rep_fit
    hmzpool_fit hQ1a_vlt hQ2a_vlt hres1_fit hhdr_fit
  -- Pack dead `q1a, q2a, res1, res1+1` and pack `q2Out` until Step 8; unpack `g, hp2, incBuf..drawWs2`
  sep_apply (scPack_in (Assn.list q1a Q_orig.encode * Assn.list q2a Q_orig_1.encode *
    Assn.block res1 1 * Assn.block (res1 + 1) 4))
  sep_apply (scPack_out (Assn.list g S.graph.encode * Assn.free hp2 (emSlot + (emSlot + (extraHp + rem)))))
  sep_apply (scPack_out (Assn.free incBuf (n + 1 + 4 * m) * Assn.block extWs (stripExtractSpace n m) *
    Assn.free drawWs1 (flatDrawStripSocSpace n m sLen sLen) *
    Assn.free drawWs2 (flatDrawStripSocSpace n m sLen sLen)))
  -- 5. `incBuildP(g, incBuf)`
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
  -- 6. Build pure postcondition + both `EmitSubstripPre`s
  have hFT1_0 : FlatTransPost ⟨⟨⟨S, R, T, hR, arcChoice, lemma106L p, by simp [lemma106L],
      C, hN, P₁, X₁, Y₁, D₁⟩, p, (16 * p ^ 3 + 1) * nTarget + 16 * p ^ 3, M_CI0⟩, 0⟩
      M_Z Q_orig XQ YQ := ⟨hFTPost1.holds⟩
  have hFT2_0 : FlatTransPost ⟨⟨⟨S, R, T, hR, arcChoice, lemma106L p, by simp [lemma106L],
      C, hN, P₂, X₂, Y₂, D₂⟩, p, (16 * p ^ 3 + 1) * nTarget + 16 * p ^ 3, M_CI0⟩, 0⟩
      M_Z_1 Q_orig_1 XQ_1 YQ_1 := ⟨hFTPost2.holds⟩
  obtain ⟨hFinalPost, hEmitPre1_0, hEmitPre2_0⟩ := sc_two_build_post hPre hFT1_0 hFT2_0
  clear hFT1_0 hFT2_0
  wr_set Z_pool : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z_pool.getD v 0 ≠ 0
  wr_set Q₁_s : Transaction := ⟨survivingPaths Q_orig.paths M_Z_pool nTarget⟩
  wr_set Q₂_s : Transaction := ⟨survivingPaths Q_orig_1.paths M_Z_pool nTarget⟩
  have hq1_tail : Assn.list (q1Out + Q₁_s.encode.length) ((List.replicate tx1Len 0).drop Q₁_s.encode.length) ≤
      Assn.block (q1Out + Q₁_s.encode.length) (tx1Len - Q₁_s.encode.length) :=
    Assn.list_le_block (by simp)
  have hq2_tail : Assn.list (q2Out + Q₂_s.encode.length) ((List.replicate tx2Len 0).drop Q₂_s.encode.length) ≤
      Assn.block (q2Out + Q₂_s.encode.length) (tx2Len - Q₂_s.encode.length) :=
    Assn.list_le_block (by simp)
  sep_apply hq1_tail
  sep_apply hq2_tail
  sep_apply (scPack_in (Assn.list q2Out Q₂_s.encode *
    Assn.block (q2Out + Q₂_s.encode.length) (tx2Len - Q₂_s.encode.length) *
    Assn.free drawWs2 (flatDrawStripSocSpace n m sLen sLen)))
  sep_apply (scPack_out (Assn.block out1Buf (flatBlockOutSpace S.graph.n S.graph.m S.sites.length) *
    Assn.block out2Buf (flatBlockOutSpace S.graph.n S.graph.m S.sites.length)))
  sep_apply (scPack_out (flatBlockHitOut out1a hp1 S
    ((Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0)
    (canonicalLiftTx S.graph ((Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) Q_orig) XQ YQ))
  -- 7. Extract boundaries of family 1 from `out1a` and emit drawn substrip 1
  sep_apply (flatBlockHitOut_to_banks_gc out1a hp1 S
    ((Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0)
    (canonicalLiftTx S.graph ((Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) Q_orig) XQ YQ)
  sep_step; sep_step; sep_step; sep_step
  have hQ1s_enc : Q₁_s.encode.length ≤ P₁.encode.length := hFinalPost.holds.2.2.2.2.2.2.1
  have hQ2s_enc : Q₂_s.encode.length ≤ P₂.encode.length := hFinalPost.holds.2.2.2.2.2.2.2.1
  let emitIn1 : EmitSubstripInput :=
    ⟨⟨S, Z_pool, XQ, YQ, Q₁_s, 0, nTarget, M_Z_pool, S.sites.length⟩, emSlot + (extraHp + rem)⟩
  have hEmitPre1 : EmitSubstripPre emitIn1 := ⟨hEmitPre1_0.holds⟩
  have hXQ1_le : XQ.length ≤ S.sites.length := hEmitPre1_0.holds.1.holds.2.2.2.2.2.2.1
  have hYQ1_le : YQ.length ≤ S.sites.length := hEmitPre1_0.holds.1.holds.2.2.2.2.2.2.2.1
  have hXQ2_le : XQ_1.length ≤ S.sites.length := hEmitPre2_0.holds.1.holds.2.2.2.2.2.2.1
  have hYQ2_le : YQ_1.length ≤ S.sites.length := hEmitPre2_0.holds.1.holds.2.2.2.2.2.2.2.1
  have hx1a_fit : (out1a + 8) + XQ.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hXQ1_le _) hx1a_max_fit
  have hy1a_fit : y1aPtr + YQ.length < 2 ^ w := by
    rw [hy1aPtr]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hYQ1_le _) hy1a_max_fit
  have hq1s_fit : q1Out + Q₁_s.encode.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hQ1s_enc _) hq1fit
  have hhp2_emit_fit : hp2 + emSlot + (emSlot + (extraHp + rem)) < 2 ^ w := by
    have h1 : hp2 ≤ (res1 + 1 + 4) + ftSlot + ftSlot :=
      le_trans hhp2_le (Nat.add_le_add_right hhp1_le _)
    have h2 : hp2 + emSlot + (emSlot + (extraHp + rem)) ≤
        (res1 + 1 + 4) + ftSlot + ftSlot + emSlot + (emSlot + (extraHp + rem)) :=
      Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
    have h3 : (res1 + 1 + 4) + ftSlot + ftSlot + emSlot + (emSlot + (extraHp + rem)) =
        curHp + CFac p * stripTwoInputSize S P₁ P₂ r0Len + rem := by
      dsimp only [n, m, sLen, pw1, pw2, tx1Len, tx2Len, r0Len, ftSlot, emSlot] at e_hp0 hfree_total ⊢
      wr_linarith only [e_hp0, hfree_total]
    rw [h3] at h2
    exact Nat.lt_of_le_of_lt h2 hhpfit
  have hEmitFit1 : EmitSubstripFit w C_disk emitIn1 g incBuf (incBuf + S.graph.n + 1) (out1a + 8) y1aPtr
      q1Out mzOut out1Buf extWs drawWs1 hp2 :=
    ⟨⟨hgfit, hdeg_fit, hadj_fit, hx1a_fit, hy1a_fit, hq1s_fit, hmzfit, hout1fit,
      hextWs_fit, hdrawWs1_fit, hhp2_emit_fit, hw1⟩⟩
  have hemit := hbox.hemit
  sep_step from emitIn1 with hhp3_le
  clear hEmitPre1 hEmitFit1 hEmitPre1_0 hx1a_fit hy1a_fit hq1s_fit hhp2_emit_fit hdrawWs1_fit
    hx1a_max_fit hy1a_max_fit
  -- Pack finished family-1 outputs & dead family-1 emit scratch; unpack family-2
  have htake1 : (⟨(Q₁_s.paths.drop 0).take (nTarget - 0)⟩ : Transaction) = Q₁_s := by
    have hlen : Q₁_s.paths.length = nTarget := hFinalPost.holds.2.2.2.2.1
    change (⟨(Q₁_s.paths.drop 0).take (nTarget - 0)⟩ : Transaction) = ⟨Q₁_s.paths⟩
    congr 1; simp [List.take_of_length_le (le_of_eq hlen)]
  rw [htake1]
  sep_apply (scPack_in (Assn.list q1Out Q₁_s.encode *
    Assn.block (q1Out + Q₁_s.encode.length) (tx1Len - Q₁_s.encode.length) *
    flatBlockHitOut out1Buf hp3 S Z_pool (canonicalLiftTx S.graph Z_pool Q₁_s)
      (subSlice XQ (XQ.idxOf (Q₁_s.paths.getD 0 ⟨[], []⟩).first)
        (XQ.idxOf (Q₁_s.paths.getD (nTarget - 1) ⟨[], []⟩).first))
      (subSlice YQ (YQ.idxOf (Q₁_s.paths.getD (nTarget - 1) ⟨[], []⟩).last)
        (YQ.idxOf (Q₁_s.paths.getD 0 ⟨[], []⟩).last))))
  sep_apply (scPack_in (Assn.list (out1a + 8) XQ * Assn.list y1aPtr YQ *
    Assn.block drawWs1 (flatDrawStripSocSpace n m sLen sLen)))
  sep_apply (scPack_out (Assn.list q2Out Q₂_s.encode *
    Assn.block (q2Out + Q₂_s.encode.length) (tx2Len - Q₂_s.encode.length) *
    Assn.free drawWs2 (flatDrawStripSocSpace n m sLen sLen)))
  sep_apply (scPack_out (flatBlockHitOut out2a hp2 S
    ((Finset.range S.graph.n).filter fun v => M_Z_1.getD v 0 ≠ 0)
    (canonicalLiftTx S.graph ((Finset.range S.graph.n).filter fun v => M_Z_1.getD v 0 ≠ 0) Q_orig_1) XQ_1 YQ_1))
  -- 8. Extract boundaries of family 2 from `out2a` and emit drawn substrip 2
  sep_apply (flatBlockHitOut_to_banks_gc out2a hp2 S
    ((Finset.range S.graph.n).filter fun v => M_Z_1.getD v 0 ≠ 0)
    (canonicalLiftTx S.graph ((Finset.range S.graph.n).filter fun v => M_Z_1.getD v 0 ≠ 0) Q_orig_1) XQ_1 YQ_1)
  sep_step; sep_step; sep_step; sep_step
  let emitIn2 : EmitSubstripInput :=
    ⟨⟨S, Z_pool, XQ_1, YQ_1, Q₂_s, 0, nTarget, M_Z_pool, S.sites.length⟩, extraHp + rem⟩
  have hEmitPre2 : EmitSubstripPre emitIn2 := ⟨hEmitPre2_0.holds⟩
  have hx2a_fit : (out2a + 8) + XQ_1.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hXQ2_le _) hx2a_max_fit
  have hy2a_fit : y2aPtr + YQ_1.length < 2 ^ w := by
    rw [hy2aPtr]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hYQ2_le _) hy2a_max_fit
  have hq2s_fit : q2Out + Q₂_s.encode.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hQ2s_enc _) hq2fit
  have hhp3_emit_fit : hp3 + emSlot + (extraHp + rem) < 2 ^ w := by
    have h1 : hp3 ≤ (res1 + 1 + 4) + ftSlot + ftSlot + emSlot :=
      le_trans hhp3_le (Nat.add_le_add_right (le_trans hhp2_le (Nat.add_le_add_right hhp1_le _)) _)
    have h2 : hp3 + emSlot + (extraHp + rem) ≤
        (res1 + 1 + 4) + ftSlot + ftSlot + emSlot + emSlot + (extraHp + rem) :=
      Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
    have h3 : (res1 + 1 + 4) + ftSlot + ftSlot + emSlot + emSlot + (extraHp + rem) =
        curHp + CFac p * stripTwoInputSize S P₁ P₂ r0Len + rem := by
      dsimp only [n, m, sLen, pw1, pw2, tx1Len, tx2Len, r0Len, ftSlot, emSlot] at e_hp0 hfree_total ⊢
      wr_linarith only [e_hp0, hfree_total]
    rw [h3] at h2
    exact Nat.lt_of_le_of_lt h2 hhpfit
  have hEmitFit2 : EmitSubstripFit w C_disk emitIn2 g incBuf (incBuf + S.graph.n + 1) (out2a + 8) y2aPtr
      q2Out mzOut out2Buf extWs drawWs2 hp3 :=
    ⟨⟨hgfit, hdeg_fit, hadj_fit, hx2a_fit, hy2a_fit, hq2s_fit, hmzfit, hout2fit,
      hextWs_fit, hdrawWs2_fit, hhp3_emit_fit, hw1⟩⟩
  sep_step from emitIn2 with hnewHp_le
  clear hemit hbox hEmitPre2 hEmitFit2 hEmitPre2_0 hdeg_fit hadj_fit hx2a_fit hy2a_fit hq2s_fit
    hhp3_emit_fit hextWs_fit hdrawWs2_fit hx2a_max_fit hy2a_max_fit
  -- Finalize heap remainder, unpack postcondition atoms, and credits
  have hfree_drop : Assn.free newHp (extraHp + rem) =
      Assn.free newHp rem * Assn.free (newHp + rem) extraHp := by
    rw [Nat.add_comm, sc_free_split]
  sep_apply hfree_drop
  have htake2 : (⟨(Q₂_s.paths.drop 0).take (nTarget - 0)⟩ : Transaction) = Q₂_s := by
    have hlen : Q₂_s.paths.length = nTarget := hFinalPost.holds.2.2.2.2.2.1
    change (⟨(Q₂_s.paths.drop 0).take (nTarget - 0)⟩ : Transaction) = ⟨Q₂_s.paths⟩
    congr 1; simp [List.take_of_length_le (le_of_eq hlen)]
  rw [htake2]
  sep_apply (scPack_out (Assn.list xp1 X₁ * Assn.list yp1 Y₁ * Assn.list tx1 P₁.encode))
  sep_apply (scPack_out (Assn.list sp S.sites * Assn.list xp2 X₂ * Assn.list yp2 Y₂ *
    Assn.list tx2 P₂.encode * Assn.list r0Ptr (C ⟨0, by simp [lemma106L]⟩).verts * Assn.list mci M_CI0))
  sep_apply (scPack_out (Assn.list q1Out Q₁_s.encode *
    Assn.block (q1Out + Q₁_s.encode.length) (tx1Len - Q₁_s.encode.length) *
    flatBlockHitOut out1Buf hp3 S Z_pool (canonicalLiftTx S.graph Z_pool Q₁_s)
      (subSlice XQ (XQ.idxOf (Q₁_s.paths.getD 0 ⟨[], []⟩).first)
        (XQ.idxOf (Q₁_s.paths.getD (nTarget - 1) ⟨[], []⟩).first))
      (subSlice YQ (YQ.idxOf (Q₁_s.paths.getD (nTarget - 1) ⟨[], []⟩).last)
        (YQ.idxOf (Q₁_s.paths.getD 0 ⟨[], []⟩).last))))
  have hhp3_bound : hp3 ≤ curHp + CFac p * stripTwoInputSize S P₁ P₂ r0Len := by
    have h1 : hp3 ≤ (res1 + 1 + 4) + ftSlot + ftSlot + emSlot :=
      le_trans hhp3_le (Nat.add_le_add_right (le_trans hhp2_le (Nat.add_le_add_right hhp1_le _)) _)
    have h2 : (res1 + 1 + 4) + ftSlot + ftSlot + emSlot ≤
        curHp + (stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p + ftSlot + ftSlot + emSlot + emSlot) := by
      rw [← e_hp0]
      have heq : curHp + stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p + ftSlot + ftSlot + emSlot =
          curHp + (stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p + ftSlot + ftSlot + emSlot) := by
        simp only [Nat.add_assoc]
      rw [heq]
      exact Nat.add_le_add_left (Nat.le_add_right _ emSlot) curHp
    exact le_trans (le_trans h1 h2) (Nat.add_le_add_left hsp_le' curHp)
  have hnewHp_bound : newHp ≤ curHp + CFac p * stripTwoInputSize S P₁ P₂ r0Len := by
    have h1 : newHp ≤ (res1 + 1 + 4) + ftSlot + ftSlot + emSlot + emSlot :=
      le_trans hnewHp_le (Nat.add_le_add_right (le_trans hhp3_le
        (Nat.add_le_add_right (le_trans hhp2_le (Nat.add_le_add_right hhp1_le _)) _)) _)
    rw [← e_hp0] at h1
    have h2 : curHp + stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p + ftSlot + ftSlot + emSlot + emSlot =
        curHp + (stripTwoWorkSpace n m sLen pw1 tx1Len pw2 tx2Len r0Len p + ftSlot + ftSlot + emSlot + emSlot) := by
      simp only [Nat.add_assoc]
    rw [h2] at h1
    exact le_trans h1 (Nat.add_le_add_left hsp_le' curHp)
  have htime := hbnd.hTime p n m sLen tx1Len tx2Len r0Len
  have hft1_le : flatTransFactor C_disk p * (S.size + tx1Len + r0Len + 1) ≤
      flatTransFactor C_disk p * (n + m + sLen + tx1Len + r0Len + 1) :=
    Nat.mul_le_mul_left _ (by simp only [Society.size, Graph.size, n, m]; wr_omega)
  have hft2_le : flatTransFactor C_disk p * (S.size + tx2Len + r0Len + 1) ≤
      flatTransFactor C_disk p * (n + m + sLen + tx2Len + r0Len + 1) :=
    Nat.mul_le_mul_left _ (by simp only [Society.size, Graph.size, n, m]; wr_omega)
  have he1_le : stripEmitDrawnCost C_disk n m sLen Q₁_s.encode.length ≤
      stripEmitDrawnCost C_disk n m sLen tx1Len := by
    simp only [stripEmitDrawnCost, stripExtractCost]; wr_omega
  have he2_le : stripEmitDrawnCost C_disk n m sLen Q₂_s.encode.length ≤
      stripEmitDrawnCost C_disk n m sLen tx2Len := by
    simp only [stripEmitDrawnCost, stripExtractCost]; wr_omega
  clear hgfit hspfit hxp1fit hyp1fit htx1fit hxp2fit hyp2fit htx2fit hr0fit hmcifit
    hmzfit hq1fit hout1fit hq2fit hout2fit hhpfit hpw1fit hpw2fit e_hp0 hextraHp hfree_total
    hsp_le' hhp1_le hhp2_le hhp3_le hnewHp_le hXQ1_le hYQ1_le hXQ2_le hYQ2_le hy1aPtr hy2aPtr
    hp2_lt_w hp3_lt_w hw'_lt_w hw3 hw1 hGenc_len hG0 hG1 htx1_pos htx2_pos htx1_0 htx2_0
    hp3_eq hp3_mul_lt hPre hFTPost1 hFTPost2 hMZ2_len hMZpool_eq hMZpool_len hmz_rep_len
    hq1a_fit hq2a_fit hout1a_fit hout2a_fit htake1 htake2
  subst hPost
  sep_run
  dsimp only [stripTwoInputSize, ftIn1, ftIn2, emitIn1, emitIn2, n, m, sLen, pw1, pw2, tx1Len, tx2Len, r0Len]
    at htime hft1_le hft2_le he1_le he2_le hQ1a_enc hQ2a_enc hQ1s_enc hQ2s_enc hMZ1_len ⊢
  wr_omega

theorem stripCutsTwo_meets {w C_disk : ℕ} {prog : Program}
    {f findFlatP unionMaskP selectSurvP incBuildP emitDrawnP : ℕ}
    (hp : prog.procs[f]? = some (stripCutsTwo findFlatP unionMaskP selectSurvP incBuildP emitDrawnP))
    (hft : Meets w prog findFlatP ((flatTransSpec w C_disk).withCost fun x _ =>
      flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1)))
    (hunion : Meets w prog unionMaskP ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hsurv : Meets w prog selectSurvP ((flatSelectSurvivingTxSpec w).withCost fun x _ => 360 * x.1.encode.length + 100))
    (hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hemit : Meets w prog emitDrawnP ((stripEmitDrawnSubstripSpec w C_disk).withCost fun x _ =>
      stripEmitDrawnCost C_disk x.S.graph.n x.S.graph.m x.sLen x.P.encode.length)) :
    Meets w prog f (stripCutsTwoSpec w (stripCutsFactor C_disk)) :=
  stripCutsTwo_meets_gen hp hft hunion hsurv hinc hemit
    ⟨sc_two_space_le C_disk, sc_two_time_le C_disk⟩

/-! ## 3. Bundled uniform deterministic module `stripCutsMod` -/

/-- Top-level procedures of Lemma 10.6 (`strip_cuts_single` and `strip_cuts_two`). -/
def stripCutsTopMod : Module String :=
  ⟨[("strip_cuts_single", fun idx => stripCutsSingle
      (idx "find_flat_transaction") (idx "incBuild")
      (idx "sc_ss_tx_flat_ts_mark_all_verts") (idx "sc_em_scan_blocks")
      (idx "strip_guard_scan") (idx "sc_ss_tx_flat_ts_extract_slice")
      (idx "sc_em_emit_drawn")),
    ("strip_cuts_two", fun idx => stripCutsTwo
      (idx "find_flat_transaction") (idx "sc_ss_hp_flat_je_union_mask")
      (idx "sc_ss_tx_flat_ts_select_surviving") (idx "incBuild")
      (idx "sc_em_emit_drawn"))]⟩

/-- Core module for Lemma 10.6 (without `wramGraphMod`, `arrayMod`, and the renamed `Disk` module).
-/
def stripCutsCoreMod (diskEntry : String) : Module String :=
  ⟨stripCutsTopMod.procs ++ stripEmitCoreMod.procs ++ stripSubstripCoreMod.procs ++
    stripGuardScanMod.procs ++ (flatTransCoreMod diskEntry).procs⟩

/-- Complete self-contained deterministic linkable module for Lemma 10.6 (`lem:strip-cuts`)
parameterized by any `Disk` module `(diskMod, diskEntry)`. -/
def stripCutsMod (diskMod : Module String) (diskEntry : String) : Module String :=
  ⟨(stripCutsCoreMod ("ft_disk_" ++ diskEntry)).procs ++
    wramGraphMod.procs ++ arrayMod.procs ++
    (renameModule (fun s => "ft_disk_" ++ s) diskMod).procs⟩

private lemma sc_mem_flatTransCore_cases {diskEntry x : String}
    (hx : x ∈ (flatTransCoreMod diskEntry).names) :
    x ∈ ["flat_find_good_block", "find_flat_transaction",
         "flat_je_prepare", "flat_je_forest_pass", "flat_je_pass3",
         "flat_je_stage1", "flat_je_stage2", "flat_jump_elim",
         "flat_st_build_masks", "flat_st_iso_check", "flat_draw_strip_soc",
         "flat_test_block_iso_flat"] ∨
    x.toList.take 3 = "je_".toList ∨ x.toList.take 3 = "st_".toList := by
  have hnames : (flatTransCoreMod diskEntry).names =
      flatTransTopMod.names ++ flatJumpElimCoreMod.names ++ (flatStripTestCoreMod diskEntry).names := by
    simp [flatTransCoreMod, Module.names, List.map_append]
  rw [hnames] at hx
  simp only [List.mem_append] at hx
  rcases hx with (h | h) | h
  · left; simp only [flatTransTopMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | rfl <;> simp
  · have hje : flatJumpElimCoreMod.names =
        jeTopMod.names ++ jeOTMod.names ++ jePRMod.names ++ jeARMod.names ++
        jeBLMod.names ++ jeGLMod.names ++ jeFSMod.names ++ jeEBMod.names ++ jeHPMod.names := by
      simp [flatJumpElimCoreMod, Module.names, List.map_append]
    rw [hje] at h; simp only [List.mem_append] at h
    rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · left; simp only [jeTopMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals
      right; left
      simp only [jeOTMod, jePRMod, jeARMod, jeBLMod, jeGLMod, jeFSMod, jeEBMod, jeHPMod,
        renameModule_names, List.mem_map] at h
      rcases h with ⟨t, _, rfl⟩
      rw [String.toList_append, List.take_append_of_le_length (by decide)]; decide
  · have hst : (flatStripTestCoreMod diskEntry).names =
        (flatStripTestTopMod diskEntry).names ++ stSHMod.names ++ stTXMod.names ++ stHPMod.names := by
      simp [flatStripTestCoreMod, Module.names, List.map_append]
    rw [hst] at h; simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · left; simp only [flatStripTestTopMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl <;> simp
    all_goals
      right; right
      simp only [stSHMod, stTXMod, stHPMod, renameModule_names, List.mem_map] at h
      rcases h with ⟨t, _, rfl⟩
      rw [String.toList_append, List.take_append_of_le_length (by decide)]; decide

theorem stripCutsMod_deterministic {diskMod : Module String} {diskEntry : String}
    (hDiskNR : diskMod.NoRand) (hDiskND : diskMod.names.Nodup) :
    (stripCutsMod diskMod diskEntry).NoRand ∧ (stripCutsMod diskMod diskEntry).names.Nodup := by
  have hFT := flatTransCoreMod_deterministic ("ft_disk_" ++ diskEntry)
  have hSS := stripSubstripCoreMod_deterministic
  have hEM := stripEmitCoreMod_deterministic
  have hGS := stripGuardScanMod_deterministic
  have hRenNR : (renameModule (fun s => "ft_disk_" ++ s) diskMod).NoRand := by
    intro pair hmem idx
    simp only [renameModule, List.mem_map] at hmem
    rcases hmem with ⟨q, hq, rfl⟩
    exact hDiskNR q hq (fun s => idx ("ft_disk_" ++ s))
  have hRenND : (renameModule (fun s => "ft_disk_" ++ s) diskMod).names.Nodup := by
    have hnames : (renameModule (fun s => "ft_disk_" ++ s) diskMod).names =
        diskMod.names.map (fun s => "ft_disk_" ++ s) := by
      simp [renameModule, Module.names, List.map_map]
    rw [hnames]
    exact hDiskND.map (fun a b h => by
      have := congrArg (fun s => s.toList.drop 8) h
      simp only [String.toList_append, List.drop_left' (show "ft_disk_".toList.length = 8 by decide)] at this
      exact String.ext_iff.mpr this)
  have hwa_names : wramGraphMod.names ++ arrayMod.names =
      ["incCount", "incFill", "incBuild",
       "compScan", "components",
       "compOffScan", "compOffBfs", "compOffLoop", "compOff",
       "inducedSubgraph", "growEdgeKeep", "growSubgraph",
       "shadowScan", "simpleShadow",
       "copy", "copyDown", "fill", "equal", "reverse",
       "sum", "argmax", "prefixSums", "copySlice"] := by
    simp [wramGraphMod, incMod, compMod, compOffMod, inducedMod, simpleShadowMod, arrayMod, Module.names]
  have hwa_nd : (wramGraphMod.names ++ arrayMod.names).Nodup := by rw [hwa_names]; decide
  have harr_nr : arrayMod.NoRand := by unfold arrayMod; wram_no_rand
  have hcore_part_nd : (stripCutsTopMod.names ++ stripEmitCoreMod.names ++
      stripSubstripCoreMod.names ++ stripGuardScanMod.names).Nodup := by
    have h1 : (stripCutsTopMod.names ++ stripEmitCoreMod.names).Nodup := by decide
    have h2 : (stripCutsTopMod.names ++ stripEmitCoreMod.names ++ stripSubstripCoreMod.names).Nodup := by
      refine List.nodup_append.mpr ⟨h1, hSS.2, fun x hx y hy heq => ?_⟩
      subst heq
      have hss := stripSubstripCoreMod_prefix hy
      have hne : x.toList.take 6 ≠ "sc_ss_".toList := by
        simp only [stripCutsTopMod, stripEmitCoreMod, Module.names, List.map_cons, List.map_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl) | (rfl | rfl) <;> decide
      exact hne hss
    refine List.nodup_append.mpr ⟨h2, hGS.2, fun x hx y hy heq => ?_⟩
    subst heq
    have hgs : x ∈ ["strip_guard_scan", "strip_guard_find"] := hy
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simp only [stripCutsTopMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp at hgs
    · simp only [stripEmitCoreMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp at hgs
    · have hss := stripSubstripCoreMod_prefix hx
      rcases List.mem_cons.mp hgs with rfl | hgs
      · exact absurd hss (by decide)
      · rcases List.mem_cons.mp hgs with rfl | hgs
        · exact absurd hss (by decide)
        · exact List.not_mem_nil hgs
  have hcore_part_cases : ∀ x ∈ stripCutsTopMod.names ++ stripEmitCoreMod.names ++
      stripSubstripCoreMod.names ++ stripGuardScanMod.names,
      x ∈ ["strip_cuts_single", "strip_cuts_two", "sc_em_emit_drawn", "sc_em_scan_blocks",
           "strip_guard_scan", "strip_guard_find"] ∨
      x.toList.take 6 = "sc_ss_".toList := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · left; simp only [stripCutsTopMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    · left; simp only [stripEmitCoreMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    · right; exact stripSubstripCoreMod_prefix hx
    · left; simp only [stripGuardScanMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl <;> simp
  have hcore_nd : (stripCutsCoreMod ("ft_disk_" ++ diskEntry)).names.Nodup := by
    have hnames : (stripCutsCoreMod ("ft_disk_" ++ diskEntry)).names =
        (stripCutsTopMod.names ++ stripEmitCoreMod.names ++
          stripSubstripCoreMod.names ++ stripGuardScanMod.names) ++
        (flatTransCoreMod ("ft_disk_" ++ diskEntry)).names := by
      simp [stripCutsCoreMod, Module.names, List.map_append, List.append_assoc]
    rw [hnames]
    refine List.nodup_append.mpr ⟨hcore_part_nd, hFT.2, fun x hx y hy heq => ?_⟩
    subst heq
    rcases hcore_part_cases x hx with hA | hA <;> rcases sc_mem_flatTransCore_cases hy with hB | hB | hB
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hA hB
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hB
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hB (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hB (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hA (by decide)
    · have h3 : x.toList.take 3 = "sc_".toList := by
        have := congrArg (List.take 3) hA; simpa [List.take_take] using this
      rw [hB] at h3; exact absurd h3 (by decide)
    · have h3 : x.toList.take 3 = "sc_".toList := by
        have := congrArg (List.take 3) hA; simpa [List.take_take] using this
      rw [hB] at h3; exact absurd h3 (by decide)
  constructor
  · intro pair hmem idx
    simp only [stripCutsMod, stripCutsCoreMod, List.mem_append] at hmem
    rcases hmem with ((((((h | h) | h) | h) | h) | h) | h) | h
    · simp only [stripCutsTopMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [stripCutsSingle, stripCutsTwo, Stmt.NoRand]
    · exact hEM.1 pair h idx
    · exact hSS.1 pair h idx
    · exact hGS.1 pair h idx
    · exact hFT.1 pair h idx
    · exact wramGraphMod_noRand pair h idx
    · exact harr_nr pair h idx
    · exact hRenNR pair h idx
  · have hnames : (stripCutsMod diskMod diskEntry).names =
        ((stripCutsCoreMod ("ft_disk_" ++ diskEntry)).names ++
          (wramGraphMod.names ++ arrayMod.names)) ++
        (renameModule (fun s => "ft_disk_" ++ s) diskMod).names := by
      simp [stripCutsMod, Module.names, List.map_append, List.append_assoc]
    rw [hnames]
    have hcore_cases : ∀ x ∈ (stripCutsCoreMod ("ft_disk_" ++ diskEntry)).names,
        x ∈ ["strip_cuts_single", "strip_cuts_two", "sc_em_emit_drawn", "sc_em_scan_blocks",
             "strip_guard_scan", "strip_guard_find",
             "flat_find_good_block", "find_flat_transaction",
             "flat_je_prepare", "flat_je_forest_pass", "flat_je_pass3",
             "flat_je_stage1", "flat_je_stage2", "flat_jump_elim",
             "flat_st_build_masks", "flat_st_iso_check", "flat_draw_strip_soc",
             "flat_test_block_iso_flat"] ∨
        x.toList.take 6 = "sc_ss_".toList ∨
        x.toList.take 3 = "je_".toList ∨ x.toList.take 3 = "st_".toList := by
      intro x hx
      have hn : (stripCutsCoreMod ("ft_disk_" ++ diskEntry)).names =
          (stripCutsTopMod.names ++ stripEmitCoreMod.names ++
            stripSubstripCoreMod.names ++ stripGuardScanMod.names) ++
          (flatTransCoreMod ("ft_disk_" ++ diskEntry)).names := by
        simp [stripCutsCoreMod, Module.names, List.map_append, List.append_assoc]
      rw [hn] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · rcases hcore_part_cases x h1 with h | h
        · left; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · exact Or.inr (Or.inl h)
      · rcases sc_mem_flatTransCore_cases h2 with h | h | h
        · left; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have hwa_not_core : ∀ y ∈ wramGraphMod.names ++ arrayMod.names,
        y ∉ ["strip_cuts_single", "strip_cuts_two", "sc_em_emit_drawn", "sc_em_scan_blocks",
             "strip_guard_scan", "strip_guard_find",
             "flat_find_good_block", "find_flat_transaction",
             "flat_je_prepare", "flat_je_forest_pass", "flat_je_pass3",
             "flat_je_stage1", "flat_je_stage2", "flat_jump_elim",
             "flat_st_build_masks", "flat_st_iso_check", "flat_draw_strip_soc",
             "flat_test_block_iso_flat"] ∧
        y.toList.take 6 ≠ "sc_ss_".toList ∧
        y.toList.take 3 ≠ "je_".toList ∧ y.toList.take 3 ≠ "st_".toList ∧
        y.toList.take 3 ≠ "ft_".toList := by
      intro y hy; rw [hwa_names] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hCW_nd : ((stripCutsCoreMod ("ft_disk_" ++ diskEntry)).names ++
        (wramGraphMod.names ++ arrayMod.names)).Nodup := by
      refine List.nodup_append.mpr ⟨hcore_nd, hwa_nd, fun x hx y hy heq => ?_⟩
      subst heq
      have hwa := hwa_not_core x hy
      rcases hcore_cases x hx with h | h | h | h
      · exact hwa.1 h
      · exact hwa.2.1 h
      · exact hwa.2.2.1 h
      · exact hwa.2.2.2.1 h
    refine List.nodup_append.mpr ⟨hCW_nd, hRenND, fun x hx y hy heq => ?_⟩
    subst heq
    have hft8 : x.toList.take 8 = "ft_disk_".toList := by
      rw [renameModule_names] at hy
      rcases List.mem_map.mp hy with ⟨t, _, rfl⟩
      rw [String.toList_append, List.take_append_of_le_length (by decide)]; decide
    have hft3 : x.toList.take 3 = "ft_".toList := by
      have := congrArg (List.take 3) hft8; simpa [List.take_take] using this
    rcases List.mem_append.mp hx with h1 | h2
    · rcases hcore_cases x h1 with h | h | h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hft3 (by decide)
      · have h3 : x.toList.take 3 = "sc_".toList := by
          have := congrArg (List.take 3) h; simpa [List.take_take] using this
        rw [hft3] at h3; exact absurd h3 (by decide)
      · rw [hft3] at h; exact absurd h (by decide)
      · rw [hft3] at h; exact absurd h (by decide)
    · exact (hwa_not_core x h2).2.2.2.2 hft3

theorem stripCutsMod_meets {w C_disk : ℕ} {prog : Program} {idx : String → ℕ}
    {diskMod : Module String} {diskEntry : String}
    (hDiskMeets : ∀ (w' : ℕ) (p' : Program) (idx' : String → ℕ),
      diskMod.Placed p' idx' → Meets w' p' (idx' diskEntry) (diskSpec w' C_disk))
    (hp : (stripCutsMod diskMod diskEntry).Placed prog idx) :
    Meets w prog (idx "strip_cuts_single") (stripCutsSingleSpec w (stripCutsFactor C_disk)) ∧
    Meets w prog (idx "strip_cuts_two") (stripCutsTwoSpec w (stripCutsFactor C_disk)) := by
  have hpTop : stripCutsTopMod.Placed prog idx := fun n b hb =>
    hp n b (by first | mem_step | simp [stripCutsMod, stripCutsCoreMod, hb])
  by_cases hw1 : 1 < 2 ^ w
  · have hpEmit : stripEmitCoreMod.Placed prog idx := fun n b hb =>
      hp n b (by first | mem_step | simp [stripCutsMod, stripCutsCoreMod, hb])
    have hpSS : stripSubstripCoreMod.Placed prog idx := fun n b hb =>
      hp n b (by first | mem_step | simp [stripCutsMod, stripCutsCoreMod, hb])
    have hpGS : stripGuardScanMod.Placed prog idx := fun n b hb =>
      hp n b (by first | mem_step | simp [stripCutsMod, stripCutsCoreMod, hb])
    have hpFT : (flatTransCoreMod ("ft_disk_" ++ diskEntry)).Placed prog idx := fun n b hb =>
      hp n b (by first | mem_step | simp [stripCutsMod, stripCutsCoreMod, hb])
    have hpWram : wramGraphMod.Placed prog idx := fun n b hb =>
      hp n b (by first | mem_step | simp [stripCutsMod, hb])
    have hpArr : arrayMod.Placed prog idx := fun n b hb =>
      hp n b (by first | mem_step | simp [stripCutsMod, hb])
    have hpRen : (renameModule (fun s => "ft_disk_" ++ s) diskMod).Placed prog idx := fun n b hb =>
      hp n b (by first | mem_step | simp [stripCutsMod, hb])
    have hpDisk : diskMod.Placed prog (fun s => idx ("ft_disk_" ++ s)) := fun n b hb =>
      hpRen ("ft_disk_" ++ n) (fun i => b (fun s => i ("ft_disk_" ++ s)))
        (by simp only [renameModule, List.mem_map]; exact ⟨(n, b), hb, rfl⟩)
    have hdisk : Meets w prog (idx ("ft_disk_" ++ diskEntry)) (diskSpec w C_disk) :=
      hDiskMeets w prog (fun s => idx ("ft_disk_" ++ s)) hpDisk
    have hft := flatTransCoreMod_meets (w := w) hpFT hpWram hpArr hdisk
    have hpST : (flatStripTestCoreMod ("ft_disk_" ++ diskEntry)).Placed prog idx := fun n b hb =>
      hpFT n b (by first | mem_step | simp [flatTransCoreMod, hb])
    have hdraw : Meets w prog (idx "flat_draw_strip_soc") ((flatDrawStripSocSpec w C_disk).withCost fun x _ =>
        flatDrawStripSocCost C_disk x.G.n x.G.m x.XQ.length x.YQ.length) :=
      (flatStripTestCoreMod_meets (w := w) hpST hpWram hpArr hdisk).1
    have hemit_pair := stripEmitCoreMod_meets (w := w) hpEmit hpSS hpWram hpArr hdraw
    have hpInc := wramGraphMod_placed_inc hpWram
    have hPre := prefixSums_meets (w := w)
      (arrayMod_get hpArr (n := "prefixSums") (s := prefixSums) (by first | mem_step | simp [arrayMod]))
    have hinc := incBuild_meets hw1
      (hpInc.get (n := "incBuild")
        (b := fun idx => incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
        (by first | mem_step | simp [incMod]))
      (incCount_meets hw1 (hpInc.get (n := "incCount") (b := fun _ => incCount) (by first | mem_step | simp [incMod])))
      hPre
      (incFill_meets hw1 (hpInc.get (n := "incFill") (b := fun _ => incFill) (by first | mem_step | simp [incMod])))
    have hgs := stripGuardScanMod_meets (w := w) hpGS
    have hpSSTX : flatTxSliceMod.Placed prog (fun s => idx ("sc_ss_tx_" ++ s)) := fun n b hb =>
      hpSS ("sc_ss_tx_" ++ n) (fun i => b (fun s => i ("sc_ss_tx_" ++ s)))
        (by simp only [stripSubstripCoreMod, ssTXMod, renameModule, List.mem_append, List.mem_map]
            left; right; exact ⟨(n, b), hb, rfl⟩)
    have hpSSHP : flatJumpElimHelpersMod.Placed prog (fun s => idx ("sc_ss_hp_" ++ s)) := fun n b hb =>
      hpSS ("sc_ss_hp_" ++ n) (fun i => b (fun s => i ("sc_ss_hp_" ++ s)))
        (by simp only [stripSubstripCoreMod, ssHPMod, renameModule, List.mem_append, List.mem_map]
            right; exact ⟨(n, b), hb, rfl⟩)
    have htx_hdr := flatPathHeader_meets (w := w)
      (hpSSTX.get (n := "flat_ts_path_header") (b := fun _ => flatPathHeader) (by first | mem_step | simp [flatTxSliceMod]))
    have htx_ms := markSlice_meets (w := w)
      (hpSSTX.get (n := "flat_ts_mark_slice") (b := fun _ => markSlice) (by first | mem_step | simp [flatTxSliceMod]))
    have htx_cp := copy_meets (w := w)
      (hpSSTX.get (n := "flat_ts_copy") (b := fun _ => copy) (by first | mem_step | simp [flatTxSliceMod]))
    have htx_skip := flatSkipPaths_meets (w := w)
      (hpSSTX.get (n := "flat_ts_skip_paths") (b := fun i => flatSkipPaths (i "flat_ts_path_header"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_hdr
    have hextTx := flatExtractTxSlice_meets (w := w)
      (hpSSTX.get (n := "flat_ts_extract_slice")
        (b := fun i => flatExtractTxSlice (i "flat_ts_skip_paths") (i "flat_ts_copy"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_skip htx_cp
    have htx_mv := flatMarkPathVertsOnly_meets (w := w)
      (hpSSTX.get (n := "flat_ts_mark_path_verts")
        (b := fun i => flatMarkPathVertsOnly (i "flat_ts_path_header") (i "flat_ts_mark_slice"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_hdr htx_ms
    have hmarkAll := flatMarkAllPathsVerts_meets (w := w)
      (hpSSTX.get (n := "flat_ts_mark_all_verts")
        (b := fun i => flatMarkAllPathsVerts (i "flat_ts_mark_path_verts"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_mv
    have htx_chk := flatCheckPathMissesMask_meets (w := w)
      (hpSSTX.get (n := "flat_ts_check_path_mask")
        (b := fun i => flatCheckPathMissesMask (i "flat_ts_path_header"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_hdr
    have hsurvTx := flatSelectSurvivingTx_meets (w := w)
      (hpSSTX.get (n := "flat_ts_select_surviving")
        (b := fun i => flatSelectSurvivingTx (i "flat_ts_check_path_mask") (i "flat_ts_copy"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_chk htx_cp
    have hunion := flatUnionMaskProc_meets (w := w)
      (hpSSHP.get (n := "flat_je_union_mask") (b := fun _ => flatUnionMaskProc)
        (by first | mem_step | simp [flatJumpElimHelpersMod]))
    refine ⟨stripCutsSingle_meets
        (hpTop.get (n := "strip_cuts_single")
          (b := fun idx => stripCutsSingle (idx "find_flat_transaction") (idx "incBuild")
            (idx "sc_ss_tx_flat_ts_mark_all_verts") (idx "sc_em_scan_blocks")
            (idx "strip_guard_scan") (idx "sc_ss_tx_flat_ts_extract_slice")
            (idx "sc_em_emit_drawn")) (by first | mem_step | simp [stripCutsTopMod]))
        hft hinc hmarkAll hemit_pair.2 hgs hextTx hemit_pair.1,
      stripCutsTwo_meets
        (hpTop.get (n := "strip_cuts_two")
          (b := fun idx => stripCutsTwo (idx "find_flat_transaction")
            (idx "sc_ss_hp_flat_je_union_mask") (idx "sc_ss_tx_flat_ts_select_surviving")
            (idx "incBuild") (idx "sc_em_emit_drawn")) (by first | mem_step | simp [stripCutsTopMod]))
        hft hunion hsurvTx hinc hemit_pair.1⟩
  · constructor
    · have hpS := hpTop.get (n := "strip_cuts_single")
        (b := fun idx => stripCutsSingle (idx "find_flat_transaction") (idx "incBuild")
          (idx "sc_ss_tx_flat_ts_mark_all_verts") (idx "sc_em_scan_blocks")
          (idx "strip_guard_scan") (idx "sc_ss_tx_flat_ts_extract_slice")
          (idx "sc_em_emit_drawn")) (by first | mem_step | simp [stripCutsTopMod])
      sep_enter _ with _ hFit
      exact absurd hFit.holds.2.2.2.2.2.2.2.2.2.2.2.2.2 (by wr_omega)
    · have hpT := hpTop.get (n := "strip_cuts_two")
        (b := fun idx => stripCutsTwo (idx "find_flat_transaction")
          (idx "sc_ss_hp_flat_je_union_mask") (idx "sc_ss_tx_flat_ts_select_surviving")
          (idx "incBuild") (idx "sc_em_emit_drawn")) (by first | mem_step | simp [stripCutsTopMod])
      sep_enter _ with _ hFit
      exact absurd hFit.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by wr_omega)

end

end MinorDecomp.Wall

