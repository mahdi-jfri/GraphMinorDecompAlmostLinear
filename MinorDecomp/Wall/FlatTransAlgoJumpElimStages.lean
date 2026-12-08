module

public import MinorDecomp.Wall.FlatTransAlgoJumpElimPasses
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Stages of the two-pass jump elimination program `flatJumpElim`

Composes `flatPrepareInnerLabels`, `flatRunForestPass`, `flatRunPass3CompOff`
(from `FlatTransAlgoJumpElimPasses.lean`), the mask/remap helpers
(`FlatTransAlgoJumpElimHelpers.lean`), and `flatExtractCleanBlocks` (`FlatTransAlgoExtract.lean`)
into the two stages of `flatJumpElim` (`flatJumpElimStage1_meets`, `flatJumpElimStage2_meets`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

theorem je_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private theorem je_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block (List.length_replicate)

private theorem je_block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

theorem je_graph_encode_split (a : ℕ) (G : Graph) :
    Assn.list a G.encode =
      (a ↦ G.n) * (a + 1 ↦ G.m) * Assn.list (a + 2) (edgeCells G.edges) := by
  have henc : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
  rw [henc, Assn.list_cons, Assn.list_cons, Nat.add_assoc]
  ac_rfl

lemma tx_paths_length_le_encode (P : Transaction) :
    1 + P.paths.length ≤ P.encode.length := by
  have haux : ∀ qs : List Path, qs.length ≤ (qs.flatMap Path.encode).length := by
    intro qs
    induction qs with
    | nil => simp
    | cons Q qs ih =>
      have hQ : 1 ≤ Q.encode.length := by simp [Path.encode, encList]
      simp only [List.length_cons, List.flatMap_cons, List.length_append]; wr_omega
  simp only [Transaction.encode, List.length_cons]
  have := haux P.paths; wr_omega

lemma je_drop_cred {c : ℤ} {A B : Assn} (hperm : A = B) (hc : 0 ≤ c) :
    $ c * A ≤ B * Assn.gc := by
  rw [hperm]
  calc $ c * B = B * $ c := by ac_rfl
    _ ≤ B * Assn.gc := Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc hc)

/-! ## Procedure 4: `flatJumpElim` -/

/-- Workspace size for `flatJumpElim`. -/
def flatJumpElimSpace (n m pw rLen p : ℕ) : ℕ :=
  6 * n + 4 * pw + 97 * p ^ 3 +
    flatPrepSpace n pw rLen +
    2 * flatForestPassSpace n m +
    flatPass3Space n m

/-- Time budget for `flatJumpElim` (linear at fixed `p`). -/
def flatJumpElimCost (p n m pw xLen rLen txLen w' : ℕ) : ℕ :=
  (40000 * (4 * p ^ 3 + 1) + 4000) * (n + m + 1) +
    1500 * txLen + 500 * rLen + 200 * xLen + 500 * pw +
    97 * p ^ 3 * (30 * (w' + 40) + 200) + 5000

/-- Stage 1 of `flatJumpElim`: prepare inner labels, run Pass 1 Gallai forest, build `M_2`,
`colMap`, and `remapLab`, returning `wSub = flatSurvCount blk1 pw`. -/
wram_def flatJumpElimStage1 (prepP forestPassP diffP survMapP remapP : ℕ)
    (g, tx, xPtr, xLen, r0Ptr, r0Len, mCI0, origLab, blk1, mZ1, m2, colMap, remapLab, pPrep, pPass1) {
  n := mem[g]
  pw := mem[tx]
  unused := prepP(tx, xPtr, xLen, r0Ptr, r0Len, n, origLab, pPrep)
  unused := forestPassP(g, mCI0, origLab, pw, blk1, mZ1, pPass1)
  unused := diffP(mCI0, mZ1, m2, n)
  wSub := survMapP(blk1, colMap, pw)
  unused := remapP(origLab, colMap, remapLab, n)
  return wSub
}

/-- Stage 2 of `flatJumpElim`: run Pass 2 Gallai forest, union `M_Z`, build `M_3`, run Pass 3
`compOff` and extract clean blocks, returning `cnt`. -/
wram_def flatJumpElimStage2 (forestPassP unionP diffP pass3P extractP : ℕ)
    (g, mCI0, origLab, blk1, mZ1, m2, colMap, remapLab, pw, wSub, wPrime, numBlk,
      blk2, mZ2, mzOut, m3, blkAll, flags, startsOut, pPass2, pPass3) {
  n := mem[g]
  unused := forestPassP(g, m2, remapLab, wSub, blk2, mZ2, pPass2)
  unused := unionP(mZ1, mZ2, mzOut, n)
  unused := diffP(mCI0, mzOut, m3, n)
  unused := pass3P(g, m3, origLab, blk1, blk2, colMap, pw, blkAll, pPass3)
  cnt := extractP(blkAll, wPrime + 40, numBlk, flags, startsOut)
  return cnt
}

/-- Time budget for Stage 1. -/
def flatJumpElimStage1Cost (p n m pw xLen rLen txLen : ℕ) : ℕ :=
  flatPrepCost n xLen rLen txLen + flatForestPassCost (p ^ 3) n m + 200 * n + 100 * pw + 500

/-- Time budget for Stage 2. -/
def flatJumpElimStage2Cost (p n m pw w' : ℕ) : ℕ :=
  flatForestPassCost (p ^ 3) n m + flatPass3Cost n m pw + 160 * n +
    97 * p ^ 3 * (30 * (w' + 40) + 200) + 500

/-- Complete two-pass jump elimination + clean block extraction for `[GSW, Lemma 7.1]`.
Orients `tx` in place to `⟨List.ofFn D.pO⟩`, writes the vertex cut mask `M_Z` to `mzOut` (`n` words),
writes clean block starts (at least `p^3` entries of width `w' + 40`) to `startsOut` (`97 * p^3` words),
and returns the number of clean blocks found. -/
wram_def flatJumpElim (stage1P stage2P : ℕ)
    (g, tx, xPtr, xLen, r0Ptr, r0Len, mCI0, pParam, wPrime, mzOut, startsOut, hp) {
  n := mem[g]
  m := mem[g + 1]
  pw := mem[tx]
  p2 := pParam * pParam
  p3 := p2 * pParam
  numBlk := 97 * p3
  origLab := hp
  blk1 := origLab + n
  mZ1 := blk1 + pw
  m2 := mZ1 + n
  colMap := m2 + n
  remapLab := colMap + pw
  blk2 := remapLab + n
  mZ2 := blk2 + pw
  m3 := mZ2 + n
  blkAll := m3 + n
  flags := blkAll + pw
  pPrep := flags + numBlk
  pPass1 := pPrep + 7 + 3 * n + 4 * pw + 2 * r0Len
  pPass2 := pPass1 + 21 * n + 9 * m + 8
  pPass3 := pPass2 + 21 * n + 9 * m + 8
  wSub := stage1P(g, tx, xPtr, xLen, r0Ptr, r0Len, mCI0, origLab, blk1, mZ1, m2, colMap, remapLab, pPrep, pPass1)
  cnt := stage2P(g, mCI0, origLab, blk1, mZ1, m2, colMap, remapLab, pw, wSub, wPrime, numBlk,
    blk2, mZ2, mzOut, m3, blkAll, flags, startsOut, pPass2, pPass3)
  return cnt
}

/-- Ghost input bundle for `flatJumpElim`. -/
structure FlatJumpElimInput extends FlatPrepInput where
  p : ℕ
  w' : ℕ
  M_CI0 : List ℕ

def flatJumpElimSpec (w : ℕ) : Spec FlatJumpElimInput where
  pre := fun x args =>
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    ⨆ (g : ℕ) (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (mci : ℕ) (mzOut : ℕ) (stOut : ℕ) (hp : ℕ),
    ⌜args = [g, tx, xPtr, x.X.length, r0Ptr, (x.C r0).verts.length, mci, x.p, x.w', mzOut, stOut, hp] ∧
      x.S.IsValid ∧ x.R.IsCylindrical ∧ IsPlanarWithSegments x.S x.P x.X x.Y ∧
      5 ≤ x.p ∧ 2 ≤ x.w' ∧ x.p < x.s ∧
      97 * x.p ^ 3 * (x.w' + 40) ≤ x.P.paths.length ∧
      (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
      x.M_CI0.length = x.S.graph.n ∧
      (∀ v < x.S.graph.n, x.M_CI0.getD v 0 ≠ 0 ↔ v ∈ CI0.verts) ∧
      g + x.S.graph.encode.length < 2 ^ w ∧ tx + x.P.encode.length < 2 ^ w ∧
      xPtr + x.X.length < 2 ^ w ∧ r0Ptr + (x.C r0).verts.length < 2 ^ w ∧
      mci + x.S.graph.n < 2 ^ w ∧ mzOut + x.S.graph.n < 2 ^ w ∧
      stOut + 97 * x.p ^ 3 < 2 ^ w ∧
      hp + flatJumpElimSpace x.S.graph.n x.S.graph.m x.P.paths.length (x.C r0).verts.length x.p < 2 ^ w ∧
      x.P.paths.length + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list g x.S.graph.encode * Assn.list tx x.P.encode *
      Assn.list xPtr x.X * Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.free mzOut x.S.graph.n * Assn.free stOut (97 * x.p ^ 3) *
      Assn.free hp (flatJumpElimSpace x.S.graph.n x.S.graph.m x.P.paths.length (x.C r0).verts.length x.p)
  post := fun x args ret =>
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    let pw := x.P.paths.length
    ⨆ (g : ℕ) (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (mci : ℕ) (mzOut : ℕ) (stOut : ℕ) (hp : ℕ)
      (M_Z : List ℕ) (starts : List ℕ) (𝒴 : Finset (Fin pw)),
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    ⌜args = [g, tx, xPtr, x.X.length, r0Ptr, (x.C r0).verts.length, mci, x.p, x.w', mzOut, stOut, hp] ∧
      ret = starts.length ∧ x.p ^ 3 ≤ starts.length ∧ starts.length ≤ 97 * x.p ^ 3 ∧
      M_Z.length = x.S.graph.n ∧
      Z.card < 8 * x.p ^ 3 ∧ 𝒴.card < 96 * x.p ^ 3 ∧
      (∀ z ∈ Z, z ∈ CI0.verts) ∧
      (∀ i : Fin pw, i ∉ 𝒴 → ∀ v ∈ x.D.innerHVerts i, v ∉ Z) ∧
      (∀ i : Fin pw, i ∉ 𝒴 → ∀ v ∈ (x.D.pO i).verts, v ∉ Z) ∧
      (∀ (J : List ℕ) (i₁ i₂ : Fin pw),
        IsSimplePath x.S.graph.adj J → 2 ≤ J.length →
        (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
        (∀ v ∈ pathInner J, ∀ j : Fin pw, v ∉ x.D.innerHVerts j) →
        (∃ u ∈ x.D.innerHVerts i₁, J.head? = some u) →
        (∃ v ∈ x.D.innerHVerts i₂, J.getLast? = some v) →
        SeqIndep i₁ i₂ → i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴) ∧
      (∀ k : Fin (x.p ^ 3), starts.getD k.1 0 + (x.w' + 40) ≤ pw) ∧
      (∀ k₁ k₂ : Fin (x.p ^ 3), k₁ < k₂ → starts.getD k₁.1 0 + (x.w' + 40) ≤ starts.getD k₂.1 0) ∧
      (∀ (k : Fin (x.p ^ 3)) (d : ℕ), d < x.w' + 40 → ∀ hlt : starts.getD k.1 0 + d < pw,
        (⟨starts.getD k.1 0 + d, hlt⟩ : Fin pw) ∉ 𝒴)⌝ *
      Assn.list g x.S.graph.encode * Assn.list tx (Transaction.encode ⟨List.ofFn x.D.pO⟩) *
      Assn.list xPtr x.X * Assn.list r0Ptr (x.C r0).verts * Assn.list mci x.M_CI0 *
      Assn.list mzOut M_Z *
      Assn.list stOut (starts ++ List.replicate (97 * x.p ^ 3 - starts.length) 0) *
      Assn.block hp (flatJumpElimSpace x.S.graph.n x.S.graph.m pw (x.C r0).verts.length x.p)

lemma jumpElim_ws_collapse {hp n m pw rLen p wSub : ℕ}
    (hwSub : wSub ≤ pw) :
    let numBlk := 97 * p ^ 3
    let a0 := hp + 6 * n + 4 * pw + numBlk
    Assn.block hp n * Assn.block (hp + n) pw * Assn.block (hp + n + pw) n *
      Assn.block (hp + n + pw + n) n * Assn.block (hp + n + pw + n + n) pw *
      Assn.block (hp + n + pw + n + n + pw) n *
      (Assn.block (hp + n + pw + n + n + pw + n) wSub *
        Assn.free (hp + n + pw + n + n + pw + n + wSub) (pw - wSub)) *
      Assn.block (hp + n + pw + n + n + pw + n + pw) n *
      Assn.block (hp + n + pw + n + n + pw + n + pw + n) n *
      Assn.block (hp + n + pw + n + n + pw + n + pw + n + n) pw *
      Assn.block (hp + n + pw + n + n + pw + n + pw + n + n + pw) numBlk *
      Assn.block a0 (flatPrepSpace n pw rLen) *
      Assn.block (a0 + flatPrepSpace n pw rLen) (flatForestPassSpace n m) *
      Assn.block (a0 + flatPrepSpace n pw rLen + flatForestPassSpace n m) (flatForestPassSpace n m) *
      Assn.block (a0 + flatPrepSpace n pw rLen + flatForestPassSpace n m + flatForestPassSpace n m)
        (flatPass3Space n m) ≤
      Assn.block hp (flatJumpElimSpace n m pw rLen p) := by
  dsimp only
  have hblk2_b : Assn.block (hp + n + pw + n + n + pw + n) wSub *
      Assn.free (hp + n + pw + n + n + pw + n + wSub) (pw - wSub) ≤
      Assn.block (hp + n + pw + n + n + pw + n) pw := by
    calc _ ≤ Assn.block (hp + n + pw + n + n + pw + n) wSub *
          Assn.block (hp + n + pw + n + n + pw + n + wSub) (pw - wSub) :=
        Assn.mul_le_mul_of_le le_rfl (je_free_le_block _ _)
      _ = Assn.block (hp + n + pw + n + n + pw + n) pw := by
        rw [je_block_merge rfl]; congr 1; wr_omega
  calc _ ≤ Assn.block hp n * Assn.block (hp + n) pw * Assn.block (hp + n + pw) n *
        Assn.block (hp + n + pw + n) n * Assn.block (hp + n + pw + n + n) pw *
        Assn.block (hp + n + pw + n + n + pw) n *
        Assn.block (hp + n + pw + n + n + pw + n) pw *
        Assn.block (hp + n + pw + n + n + pw + n + pw) n *
        Assn.block (hp + n + pw + n + n + pw + n + pw + n) n *
        Assn.block (hp + n + pw + n + n + pw + n + pw + n + n) pw *
        Assn.block (hp + n + pw + n + n + pw + n + pw + n + n + pw) (97 * p ^ 3) *
        Assn.block (hp + 6 * n + 4 * pw + 97 * p ^ 3) (flatPrepSpace n pw rLen) *
        Assn.block (hp + 6 * n + 4 * pw + 97 * p ^ 3 + flatPrepSpace n pw rLen) (flatForestPassSpace n m) *
        Assn.block (hp + 6 * n + 4 * pw + 97 * p ^ 3 + flatPrepSpace n pw rLen + flatForestPassSpace n m)
          (flatForestPassSpace n m) *
        Assn.block (hp + 6 * n + 4 * pw + 97 * p ^ 3 + flatPrepSpace n pw rLen +
          flatForestPassSpace n m + flatForestPassSpace n m) (flatPass3Space n m) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          le_rfl le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
          hblk2_b) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
    _ = Assn.block hp (flatJumpElimSpace n m pw rLen p) := by
      rw [je_block_merge (by wr_omega), je_block_merge (by wr_omega), je_block_merge (by wr_omega),
        je_block_merge (by wr_omega), je_block_merge (by wr_omega), je_block_merge (by wr_omega),
        je_block_merge (by wr_omega), je_block_merge (by wr_omega), je_block_merge (by wr_omega),
        je_block_merge (by wr_omega), je_block_merge (by wr_omega), je_block_merge (by wr_omega),
        je_block_merge (by wr_omega), je_block_merge (by wr_omega)]
      exact congrArg (Assn.block hp) (by simp only [flatJumpElimSpace]; wr_omega)

/-- Bundled workspace blocks for Stage 1 free inputs, Stage 1→2 handoff, Stage 2 free inputs,
and Stage 2 final blocks. Keeping these bundled avoids quadratic `isDefEq` matching in
`flatJumpElim_meets`. -/
def flatJeStage1Free (origLab blk1 mZ1 m2 colMap remapLab pPrep pPass1 n m pw rLen : ℕ) : Assn :=
  Assn.free origLab n * Assn.free blk1 pw * Assn.free mZ1 n * Assn.free m2 n *
    Assn.free colMap pw * Assn.free remapLab n *
    Assn.free pPrep (flatPrepSpace n pw rLen) * Assn.free pPass1 (flatForestPassSpace n m)

def flatJeMidMem (origLab blk1 mZ1 m2 colMap remapLab : ℕ)
    (origLabL blk1L mZ1L m2L colMapL remapL : List ℕ) : Assn :=
  Assn.list origLab origLabL * Assn.list blk1 blk1L * Assn.list mZ1 mZ1L *
    Assn.list m2 m2L * Assn.list colMap colMapL * Assn.list remapLab remapL

def flatJeStage2Free (mZ2 m3 blkAll flags pPass2 pPass3 n m pw p : ℕ) : Assn :=
  Assn.free mZ2 n * Assn.free m3 n * Assn.free blkAll pw * Assn.free flags (97 * p ^ 3) *
    Assn.free pPass2 (flatForestPassSpace n m) * Assn.free pPass3 (flatPass3Space n m)

def flatJeStage2Blk (origLab blk1 mZ1 m2 colMap remapLab blk2 mZ2 m3 blkAll flags pPass2 pPass3
    n m pw wSub p : ℕ) : Assn :=
  Assn.block origLab n * Assn.block blk1 pw * Assn.block mZ1 n * Assn.block m2 n *
    Assn.block colMap pw * Assn.block remapLab n * Assn.block blk2 wSub *
    Assn.block mZ2 n * Assn.block m3 n * Assn.block blkAll pw * Assn.block flags (97 * p ^ 3) *
    Assn.block pPass2 (flatForestPassSpace n m) * Assn.block pPass3 (flatPass3Space n m)

/-- Bundled graph-theoretic preconditions of `flatJumpElim` (opaque `structure` so `isDefEq` never
unfolds `TracedMap`/`OrthTransData` when matching `< 2 ^ w` side conditions). -/
structure FlatJePre (x : FlatJumpElimInput) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    x.S.IsValid ∧ x.R.IsCylindrical ∧ IsPlanarWithSegments x.S x.P x.X x.Y ∧
      5 ≤ x.p ∧ 2 ≤ x.w' ∧ x.p < x.s ∧
      97 * x.p ^ 3 * (x.w' + 40) ≤ x.P.paths.length ∧
      (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
      x.M_CI0.length = x.S.graph.n ∧
      (∀ v < x.S.graph.n, x.M_CI0.getD v 0 ≠ 0 ↔ v ∈ CI0.verts)

/-- Shared Stage 1→2 pure postcondition body (identical for planar and crosscap). -/
def FlatJeStage1PostBody (G : Graph) (M_CI0 : List ℕ) (pw p : ℕ)
    (innerHVerts : Fin pw → Set ℕ) (origLabL : List ℕ)
    (next1 : FlatForestState (inducedGraph G M_CI0) pw) (mask1 : List ℕ) : Prop :=
  let H₁ := inducedGraph G M_CI0
  let parts₁ : Fin pw → Finset ℕ := fun i => flatNativeColumnVerts G M_CI0 (innerHVerts i)
  next1.Represents parts₁ ∧
  (∀ (hpw2 : 2 ≤ pw), ∀ v ∈ next1.forest.verts,
    next1.forest.deg v = 1 ↔ v ∈ unionFamily (flatConsecutiveFamily hpw2 (fun i : Fin pw =>
      flatNativeColSubgraph G M_CI0 (innerHVerts i)))) ∧
  mask1.length = H₁.n ∧
  markSet mask1 = ↑(next1.forest.leaves ∪ next1.forest.deg3Verts) ∧
  (next1.forest.leaves ∪ next1.forest.deg3Verts).card < 4 * p ^ 3 ∧
  ((Finset.univ : Finset (Fin pw)).filter fun j => next1.columns.getD j.1 0 ≠ 0).card < 12 * p ^ 3 ∧
  (∀ (hpw2 : 2 ≤ pw) (a b : ℕ) (walk : H₁.adj.Walk a b),
    walk.IsPath → 0 < walk.length →
    (∀ v ∈ walk.support, v < H₁.n) →
    (∀ v ∈ walk.support, v ≠ a → v ≠ b → v ∉ unionFamily (flatConsecutiveFamily hpw2 (fun i : Fin pw =>
      flatNativeColSubgraph G M_CI0 (innerHVerts i)))) →
    (∀ v ∈ walk.support, v ∉ next1.forest.leaves ∪ next1.forest.deg3Verts) →
    ∀ i j : Fin pw,
      origLabL.getD ((inducedOrigV G M_CI0).getD a 0) 0 = i.1 + 1 →
      origLabL.getD ((inducedOrigV G M_CI0).getD b 0) 0 = j.1 + 1 →
      SeqIndep i j → next1.columns.getD i.1 0 ≠ 0 ∨ next1.columns.getD j.1 0 ≠ 0)

/-- Shared final postcondition body (identical for planar and crosscap). -/
def FlatJeFinalPostBody (G : Graph) (CI0Verts : Set ℕ) (pw p w' : ℕ)
    (innerHVerts : Fin pw → Set ℕ) (pO : Fin pw → Path)
    (M_Z starts : List ℕ) (𝒴 : Finset (Fin pw)) : Prop :=
  let Z : Finset ℕ := (Finset.range G.n).filter fun v => M_Z.getD v 0 ≠ 0
  p ^ 3 ≤ starts.length ∧ starts.length ≤ 97 * p ^ 3 ∧
  M_Z.length = G.n ∧
  Z.card < 8 * p ^ 3 ∧ 𝒴.card < 96 * p ^ 3 ∧
  (∀ z ∈ Z, z ∈ CI0Verts) ∧
  (∀ i : Fin pw, i ∉ 𝒴 → ∀ v ∈ innerHVerts i, v ∉ Z) ∧
  (∀ i : Fin pw, i ∉ 𝒴 → ∀ v ∈ (pO i).verts, v ∉ Z) ∧
  (∀ (J : List ℕ) (i₁ i₂ : Fin pw),
    IsSimplePath G.adj J → 2 ≤ J.length →
    (∀ v ∈ J, v ∈ CI0Verts ∧ v ∉ Z) →
    (∀ v ∈ pathInner J, ∀ j : Fin pw, v ∉ innerHVerts j) →
    (∃ u ∈ innerHVerts i₁, J.head? = some u) →
    (∃ v ∈ innerHVerts i₂, J.getLast? = some v) →
    SeqIndep i₁ i₂ → i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴) ∧
  (∀ k : Fin (p ^ 3), starts.getD k.1 0 + (w' + 40) ≤ pw) ∧
  (∀ k₁ k₂ : Fin (p ^ 3), k₁ < k₂ → starts.getD k₁.1 0 + (w' + 40) ≤ starts.getD k₂.1 0) ∧
  (∀ (k : Fin (p ^ 3)) (d : ℕ), d < w' + 40 → ∀ hlt : starts.getD k.1 0 + d < pw,
    (⟨starts.getD k.1 0 + d, hlt⟩ : Fin pw) ∉ 𝒴)

/-- Bundled Stage 1→2 pure postcondition (Pass 1 forest guarantees). -/
structure FlatJeStage1Post (x : FlatJumpElimInput)
    (next1 : FlatForestState (inducedGraph x.S.graph x.M_CI0) x.P.paths.length)
    (mask1 : List ℕ) : Prop where
  holds : FlatJeStage1PostBody x.S.graph x.M_CI0 x.P.paths.length x.p
    x.D.innerHVerts x.D.flatInnerColumnLabels next1 mask1

/-- Bundled final pure postcondition of `flatJumpElim`. -/
structure FlatJeFinalPost (x : FlatJumpElimInput) (M_Z starts : List ℕ)
    (𝒴 : Finset (Fin x.P.paths.length)) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    FlatJeFinalPostBody x.S.graph CI0.verts x.P.paths.length x.p x.w'
      x.D.innerHVerts x.D.pO M_Z starts 𝒴

/-! ### Shared free-variable core for Stage 1 & Stage 2 (planar & crosscap) -/

lemma flatJe_pure_mono {P Q : Prop} (h : P → Q) : (⌜P⌝ : Assn) ≤ ⌜Q⌝ :=
  fun _ _ ⟨hp, h0⟩ => ⟨h hp, h0⟩

lemma flatJe_tri_of_unit_meets {α : Type*} {w : ℕ} {prog : Program} {f : ℕ} {body : Stmt}
    {S : Spec α} {S' : Spec Unit} (x : α) (args : List ℕ)
    (hp : prog.procs[f]? = some body)
    (hpre : S.pre x args ≤ S'.pre () args)
    (hpost : ∀ v, S'.post () args v ≤ S.post x args v)
    (h : Meets w prog f S') :
    Tri w prog (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body (fun o _ => S.post x args o.value) := by
  obtain ⟨b, hb, ht⟩ := h
  rw [hp] at hb; cases Option.some.inj hb
  exact (ht () args).conseq
    (fun ρ => le_trans (Assn.mul_le_mul_of_le le_rfl hpre) (Assn.le_mul_gc _))
    (fun o _ => le_trans (hpost o.value) (Assn.le_mul_gc _))

lemma flatJe_meets_unit_of {α : Type*} {w : ℕ} {prog : Program} {f : ℕ}
    {S : Spec α} {S' : Spec Unit} (x : α)
    (hpre : ∀ args, S'.pre () args ≤ S.pre x args)
    (hpost : ∀ args v, S.post x args v ≤ S'.post () args v)
    (h : Meets w prog f S) :
    Meets w prog f S' := by
  obtain ⟨b, hb, ht⟩ := h
  exact ⟨b, hb, fun () args =>
    (ht x args).conseq
      (fun ρ => le_trans (Assn.mul_le_mul_of_le le_rfl (hpre args)) (Assn.le_mul_gc _))
      (fun o _ => le_trans (hpost args o.value) (Assn.le_mul_gc _))⟩

/-- Shared 10-conjunct precondition of `flatRunForestPassSpec`. -/
def FlatForestPassPreProp (G : Graph) (M_U labels : List ℕ) (cols q : ℕ)
    (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)) : Prop :=
  let H := inducedGraph G M_U
  H.IsValid ∧ 0 < cols ∧ labels.length = H.n ∧
  (∀ u < H.n, labels.getD u 0 ≤ cols) ∧
  (∀ u < H.n, ∀ i : Fin cols, u ∈ parts i ↔ labels.getD u 0 = i.1 + 1) ∧
  (∀ i j : Fin cols, i ≠ j → Disjoint (parts i) (parts j)) ∧
  (∀ X ∈ 𝒜, ∃ k : Fin (cols - 1), X = parts ⟨k.1, by wr_omega⟩ ∪ parts ⟨k.1 + 1, by wr_omega⟩) ∧
  (∀ u < H.n, labels.getD u 0 ≠ 0 ↔ u ∈ unionFamily 𝒜) ∧
  (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage H.adj 𝒜 ℛ ∧ ℛ.card = q) ∧
  cols ≤ H.n

structure FlatJeStage1CoreFit (w : ℕ) (G : Graph) (P : Transaction) (X r0Verts : List ℕ)
    (g tx xPtr r0Ptr mci origLab blk1 mZ1 m2 colMap remapLab pPrep pPass1 : ℕ) : Prop where
  holds :
    let n := G.n
    let m := G.m
    let pw := P.paths.length
    let rLen := r0Verts.length
    g + G.encode.length < 2 ^ w ∧ tx + P.encode.length < 2 ^ w ∧
    xPtr + X.length < 2 ^ w ∧ r0Ptr + rLen < 2 ^ w ∧
    mci + n < 2 ^ w ∧ origLab + n < 2 ^ w ∧ blk1 + pw < 2 ^ w ∧
    mZ1 + n < 2 ^ w ∧ m2 + n < 2 ^ w ∧ colMap + pw < 2 ^ w ∧ remapLab + n < 2 ^ w ∧
    pPrep + flatPrepSpace n pw rLen < 2 ^ w ∧ pPass1 + flatForestPassSpace n m < 2 ^ w ∧
    pw + 1 < 2 ^ w ∧ 3 < 2 ^ w

/-- Unit-indexed specification of `prepP` used by `flatJumpElimStage1_meets_core`. -/
def flatJePrepCallSpec (w n : ℕ) (P : Transaction) (X r0Verts pOEnc origLabL : List ℕ)
    (Pre : Prop) : Spec Unit where
  pre := fun () args =>
    ⨆ (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (labOut : ℕ) (hp : ℕ),
    ⌜args = [tx, xPtr, X.length, r0Ptr, r0Verts.length, n, labOut, hp] ∧
      Pre ∧
      tx + P.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
      r0Ptr + r0Verts.length < 2 ^ w ∧ labOut + n < 2 ^ w ∧
      hp + flatPrepSpace n P.paths.length r0Verts.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tx P.encode * Assn.list xPtr X * Assn.list r0Ptr r0Verts *
      Assn.free labOut n * Assn.free hp (flatPrepSpace n P.paths.length r0Verts.length)
  post := fun () args ret =>
    ⨆ (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (labOut : ℕ) (hp : ℕ),
    ⌜args = [tx, xPtr, X.length, r0Ptr, r0Verts.length, n, labOut, hp] ∧ ret = 0⌝ *
      Assn.list tx pOEnc * Assn.list xPtr X * Assn.list r0Ptr r0Verts *
      Assn.list labOut origLabL * Assn.block hp (flatPrepSpace n P.paths.length r0Verts.length)

def flatJumpElimStage1CoreSpec (w : ℕ) (G : Graph) (P : Transaction)
    (X r0Verts M_CI0 pOEnc origLabL : List ℕ) (Pre : Prop)
    (Post1 : FlatForestState (inducedGraph G M_CI0) P.paths.length → List ℕ → Prop) : Spec Unit where
  pre := fun () args =>
    let n := G.n
    let m := G.m
    let pw := P.paths.length
    let rLen := r0Verts.length
    ⨆ (g : ℕ) (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (mci : ℕ) (origLab : ℕ) (blk1 : ℕ)
      (mZ1 : ℕ) (m2 : ℕ) (colMap : ℕ) (remapLab : ℕ) (pPrep : ℕ) (pPass1 : ℕ),
    ⌜args = [g, tx, xPtr, X.length, r0Ptr, rLen, mci, origLab, blk1, mZ1, m2, colMap, remapLab, pPrep, pPass1] ∧
      Pre ∧
      FlatJeStage1CoreFit w G P X r0Verts g tx xPtr r0Ptr mci origLab blk1 mZ1 m2 colMap remapLab pPrep pPass1⌝ *
      Assn.list g G.encode * Assn.list tx P.encode *
      Assn.list xPtr X * Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 *
      flatJeStage1Free origLab blk1 mZ1 m2 colMap remapLab pPrep pPass1 n m pw rLen
  post := fun () args ret =>
    let n := G.n
    let m := G.m
    let pw := P.paths.length
    let rLen := r0Verts.length
    let H₁ := inducedGraph G M_CI0
    ⨆ (g : ℕ) (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (mci : ℕ) (origLab : ℕ) (blk1 : ℕ)
      (mZ1 : ℕ) (m2 : ℕ) (colMap : ℕ) (remapLab : ℕ) (pPrep : ℕ) (pPass1 : ℕ)
      (next1 : FlatForestState H₁ pw) (mask1 : List ℕ),
    let M_Z₁ := flatLiftMask n (inducedOrigV G M_CI0) mask1
    let M_2 := flatDiffMask n M_CI0 M_Z₁
    let colMapL := flatSurvColMap pw next1.columns
    let remapL := flatRemapLabels n origLabL colMapL
    ⌜args = [g, tx, xPtr, X.length, r0Ptr, rLen, mci, origLab, blk1, mZ1, m2, colMap, remapLab, pPrep, pPass1] ∧
      ret = flatSurvCount next1.columns pw ∧
      Post1 next1 mask1⌝ *
      Assn.list g G.encode * Assn.list tx pOEnc *
      Assn.list xPtr X * Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 *
      flatJeMidMem origLab blk1 mZ1 m2 colMap remapLab
        origLabL next1.columns M_Z₁ M_2 colMapL remapL *
      Assn.block pPrep (flatPrepSpace n pw rLen) * Assn.block pPass1 (flatForestPassSpace n m)

structure FlatJeStage1CoreHyp (G : Graph) (P : Transaction) (M_CI0 origLabL : List ℕ) (p w' : ℕ)
    (innerHVerts : Fin P.paths.length → Set ℕ) (Pre : Prop)
    (Post1 : FlatForestState (inducedGraph G M_CI0) P.paths.length → List ℕ → Prop) : Prop where
  basic : Pre →
    G.IsValid ∧ 5 ≤ p ∧ 2 ≤ w' ∧ 97 * p ^ 3 * (w' + 40) ≤ P.paths.length ∧
    M_CI0.length = G.n ∧ origLabL.length = G.n ∧
    (∀ v < G.n, origLabL.getD v 0 ≤ P.paths.length)
  pass1 : Pre → ∀ (hpw2 : 2 ≤ P.paths.length) (lab1 : List ℕ),
    lab1.length = (inducedGraph G M_CI0).n →
    (∀ u < (inducedGraph G M_CI0).n, lab1.getD u 0 = origLabL.getD ((inducedOrigV G M_CI0).getD u 0) 0) →
    FlatForestPassPreProp G M_CI0 lab1 P.paths.length (p ^ 3)
      (fun i => flatNativeColumnVerts G M_CI0 (innerHVerts i))
      (flatConsecutiveFamily hpw2 (fun i : Fin P.paths.length => flatNativeColSubgraph G M_CI0 (innerHVerts i)))
  mkPost : Pre → ∀ next1 mask1,
    FlatJeStage1PostBody G M_CI0 P.paths.length p innerHVerts origLabL next1 mask1 →
    Post1 next1 mask1

set_option maxHeartbeats 1200000 in
theorem flatJumpElimStage1_meets_core {w : ℕ} {prog : Program}
    {f prepP forestPassP diffP survMapP remapP : ℕ}
    {G : Graph} {P : Transaction} {X r0Verts M_CI0 pOEnc origLabL : List ℕ} {p w' : ℕ}
    {innerHVerts : Fin P.paths.length → Set ℕ} {Pre : Prop}
    {Post1 : FlatForestState (inducedGraph G M_CI0) P.paths.length → List ℕ → Prop}
    (hp : prog.procs[f]? = some (flatJumpElimStage1 prepP forestPassP diffP survMapP remapP))
    (hprep : Meets w prog prepP ((flatJePrepCallSpec w G.n P X r0Verts pOEnc origLabL Pre).withCost
      fun _ _ => flatPrepCost G.n X.length r0Verts.length P.encode.length))
    (hforestPass : ∀ (G : Graph) (cols q : ℕ) (origLab M_U : List ℕ)
      (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)),
      Meets w prog forestPassP ((flatRunForestPassSpec w G cols q origLab M_U parts 𝒜).withCost fun _ _ =>
        flatForestPassCost q G.n G.m))
    (hdiff : Meets w prog diffP ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hsurv : Meets w prog survMapP ((flatSurvColMapSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hremap : Meets w prog remapP ((flatRemapLabelsSpec w).withCost fun x _ => 65 * x.1.length + 40))
    (hhyp : FlatJeStage1CoreHyp G P M_CI0 origLabL p w' innerHVerts Pre Post1) :
    Meets w prog f ((flatJumpElimStage1CoreSpec w G P X r0Verts M_CI0 pOEnc origLabL Pre Post1).withCost
      fun _ _ => flatJumpElimStage1Cost p G.n G.m P.paths.length X.length r0Verts.length P.encode.length) := by
  sep_enter _ with hJePre hFit1
  have hF1 := hFit1.holds; dsimp only at hF1
  obtain ⟨hGval, hp5, hw'2, horder, hMlen, hOL_len, hOL_le0⟩ := hhyp.basic hJePre
  obtain ⟨hgfit, htxfit, hxfit, hr0fit, hmcifit, holfit, hblk1fit, hmz1fit, hm2fit,
    hcmfit, hrmfit, hprepfit, hp1fit, hpwfit, hw3⟩ := hF1
  wr_set rLen := r0Verts.length
  wr_set n := G.n
  wr_set m := G.m
  let pw := P.paths.length
  sep_apply (show flatJeStage1Free origLab blk1 mZ1 m2 colMap remapLab pPrep pPass1 n m pw rLen =
      Assn.free origLab n * Assn.free blk1 pw * Assn.free mZ1 n * Assn.free m2 n *
      Assn.free colMap pw * Assn.free remapLab n *
      Assn.free pPrep (flatPrepSpace n pw rLen) * Assn.free pPass1 (flatForestPassSpace n m) from rfl)
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_pos : 125 ≤ p ^ 3 := by wr_nlinarith
  have hpw_ge : 97 * p ^ 3 ≤ pw := by
    have : 97 * p ^ 3 * 1 ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
    dsimp only [pw]; wr_omega
  have hpw2 : 2 ≤ pw := by wr_omega
  have hGenc_len : G.encode.length = 2 + (m + m) := by have := graph_encode_length G; wr_omega
  have hGenc_pos : 0 < G.encode.length := by wr_omega
  have hGenc_gt1 : 1 < G.encode.length := by wr_omega
  have hG0 : G.encode[0]'(by wr_omega) = n := rfl
  have hPenc_pos : 0 < P.encode.length := by have := tx_paths_length_le_encode P; wr_omega
  have hP0 : P.encode[0]'hPenc_pos = pw := rfl
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step; rw [hP0] at hpw_1; subst hpw_1
  -- 1. prepP
  sep_step from ()
  -- 2. Pass 1 forest pass on H₁ = inducedGraph G M_CI0
  wr_set H₁ := inducedGraph G M_CI0
  wr_set lab1 := flatWriteMaskPrefix
    (fun i => origLabL.getD ((inducedOrigV G M_CI0).getD i 0) 0)
    (List.replicate H₁.n 0) H₁.n
  wr_set parts₁ : Fin pw → Finset ℕ := fun i => flatNativeColumnVerts G M_CI0 (innerHVerts i)
  wr_set 𝒜₁ := flatConsecutiveFamily hpw2 (fun i : Fin pw => flatNativeColSubgraph G M_CI0 (innerHVerts i))
  have hlab1_len : lab1.length = H₁.n := by simp [lab1, flatWriteMaskPrefix_length]
  have hlab1_val : ∀ u < H₁.n, lab1.getD u 0 =
      origLabL.getD ((inducedOrigV G M_CI0).getD u 0) 0 := fun u hu =>
    flatGatherLabels_getD origLabL (inducedOrigV G M_CI0)
      (List.replicate H₁.n 0) (by rw [List.length_replicate]; rfl) hu
  obtain ⟨hp1_1, hp1_2, hp1_3, hp1_4, hp1_5, hp1_6, hp1_7, hp1_8, hp1_9, hp1_10⟩ :=
    hhyp.pass1 hJePre hpw2 lab1 hlab1_len hlab1_val
  have hfor1 := hforestPass G pw (p ^ 3) origLabL M_CI0 parts₁ 𝒜₁
  sep_step from () with hrep₁ hacyc₁ hdeg₁ hleaf₁ hfamLeaf₁ hmask₁Len hmask₁Set hcut₁Card hblk₁Card hhit₁
  -- 3. diffP(mCI0, mZ1, m2, n)
  wr_set M_Z₁ := flatLiftMask n (inducedOrigV G M_CI0) mask
  have hMZ1_len : M_Z₁.length = n := flatLiftMask_length n _ _
  have hm2_init : Assn.free m2 n = Assn.list m2 (List.replicate n 0) := rfl
  sep_apply hm2_init
  sep_step from (M_CI0, M_Z₁, List.replicate n 0)
  wr_set M_2 := flatDiffMask n M_CI0 M_Z₁
  have hm2_eq : flatDiffMask M_CI0.length M_CI0 M_Z₁ = M_2 := by rw [hMlen]
  rw [hm2_eq]
  have hM2_len : M_2.length = n := flatDiffMask_length n M_CI0 M_Z₁
  -- 4. survMapP(blk1, colMap, pw)
  have hblk1_len : next.columns.length = pw := hrep₁.2.2.2.1
  have hcm_init : Assn.free colMap pw = Assn.list colMap (List.replicate pw 0) := rfl
  sep_apply hcm_init
  sep_step from (next.columns, List.replicate pw 0)
  rw [hblk1_len] at hwSub
  wr_set colMapL := flatSurvColMap pw next.columns
  have hcmL_eq : flatSurvColMap next.columns.length next.columns = colMapL := by rw [hblk1_len]
  rw [hcmL_eq]
  have hcmL_len : colMapL.length = pw := flatSurvColMap_length pw next.columns
  -- 5. remapP(origLab, colMap, remapLab, n)
  have hrm_init : Assn.free remapLab n = Assn.list remapLab (List.replicate n 0) := rfl
  sep_apply hrm_init
  have hOL_le : ∀ v < origLabL.length, origLabL.getD v 0 ≤ colMapL.length := by
    intro v hv; rw [hcmL_len]; exact hOL_le0 v (hOL_len ▸ hv)
  sep_step from (origLabL, colMapL, List.replicate n 0)
  have hrm_eq : flatRemapLabels origLabL.length origLabL colMapL =
      flatRemapLabels n origLabL colMapL := by rw [hOL_len]
  rw [hrm_eq]
  have hhit₁' : ∀ (hpw2' : 2 ≤ pw) (a b : ℕ) (walk : H₁.adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < H₁.n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b → v ∉ unionFamily (flatConsecutiveFamily hpw2' (fun i : Fin pw =>
        flatNativeColSubgraph G M_CI0 (innerHVerts i)))) →
      (∀ v ∈ walk.support, v ∉ next.forest.leaves ∪ next.forest.deg3Verts) →
      ∀ i j : Fin pw,
        origLabL.getD ((inducedOrigV G M_CI0).getD a 0) 0 = i.1 + 1 →
        origLabL.getD ((inducedOrigV G M_CI0).getD b 0) 0 = j.1 + 1 →
        SeqIndep i j → next.columns.getD i.1 0 ≠ 0 ∨ next.columns.getD j.1 0 ≠ 0 :=
    fun _ a b walk hwp hwl hsup hin hcut i j ha hb hind =>
      hhit₁ a b walk hwp hwl hsup hin hcut i j
        ((hlab1_val a (hsup a (SimpleGraph.Walk.start_mem_support walk))).trans ha)
        ((hlab1_val b (hsup b (SimpleGraph.Walk.end_mem_support walk))).trans hb) hind
  have hmid_pack : Assn.list origLab origLabL * Assn.list blk1 next.columns *
      Assn.list mZ1 M_Z₁ * Assn.list m2 M_2 * Assn.list colMap colMapL *
      Assn.list remapLab (flatRemapLabels n origLabL colMapL) =
      flatJeMidMem origLab blk1 mZ1 m2 colMap remapLab
        origLabL next.columns M_Z₁ M_2 colMapL (flatRemapLabels n origLabL colMapL) := rfl
  have hst1_post :=
    hhyp.mkPost hJePre next mask ⟨hrep₁, fun _ => hleaf₁, hmask₁Len, hmask₁Set, hcut₁Card, hblk₁Card, hhit₁'⟩
  sep_apply hmid_pack
  sep_run
  simp only [flatJumpElimStage1Cost, hMlen, hblk1_len, hOL_len, rLen, n, m, pw]
  wr_omega

/-! ### Stage 1 spec and proof -/

/-- Bundled word-size fit conditions for Stage 1 (opaque `structure` so `sep_step` matches it in O(1)). -/
abbrev FlatJeStage1Fit (w : ℕ) (x : FlatJumpElimInput) :=
  FlatJeStage1CoreFit w x.S.graph x.P x.X (x.C ⟨0, x.hs⟩).verts

def flatJumpElimStage1Spec (w : ℕ) : Spec FlatJumpElimInput where
  pre := fun x =>
    (flatJumpElimStage1CoreSpec w x.S.graph x.P x.X (x.C ⟨0, x.hs⟩).verts x.M_CI0
      (Transaction.encode ⟨List.ofFn x.D.pO⟩) x.D.flatInnerColumnLabels
      (FlatJePre x) (FlatJeStage1Post x)).pre ()
  post := fun x =>
    (flatJumpElimStage1CoreSpec w x.S.graph x.P x.X (x.C ⟨0, x.hs⟩).verts x.M_CI0
      (Transaction.encode ⟨List.ofFn x.D.pO⟩) x.D.flatInnerColumnLabels
      (FlatJePre x) (FlatJeStage1Post x)).post ()

theorem flatJumpElimStage1_meets {w : ℕ} {prog : Program}
    {f prepP forestPassP diffP survMapP remapP : ℕ}
    (hp : prog.procs[f]? = some (flatJumpElimStage1 prepP forestPassP diffP survMapP remapP))
    (hprep : Meets w prog prepP ((flatPrepareInnerLabelsSpec w).withCost fun x _ =>
      flatPrepCost x.S.graph.n x.X.length (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length))
    (hforestPass : ∀ (G : Graph) (cols q : ℕ) (origLab M_U : List ℕ)
      (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)),
      Meets w prog forestPassP ((flatRunForestPassSpec w G cols q origLab M_U parts 𝒜).withCost fun _ _ =>
        flatForestPassCost q G.n G.m))
    (hdiff : Meets w prog diffP ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hsurv : Meets w prog survMapP ((flatSurvColMapSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hremap : Meets w prog remapP ((flatRemapLabelsSpec w).withCost fun x _ => 65 * x.1.length + 40)) :
    Meets w prog f ((flatJumpElimStage1Spec w).withCost fun x _ =>
      flatJumpElimStage1Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length) := by
  refine ⟨_, hp, fun x args => ?_⟩
  let r0 : Fin x.s := ⟨0, x.hs⟩
  have hprep' : Meets w prog prepP
      ((flatJePrepCallSpec w x.S.graph.n x.P x.X (x.C r0).verts
        (Transaction.encode ⟨List.ofFn x.D.pO⟩) x.D.flatInnerColumnLabels (FlatJePre x)).withCost
        fun _ _ => flatPrepCost x.S.graph.n x.X.length (x.C r0).verts.length x.P.encode.length) :=
    flatJe_meets_unit_of x.toFlatPrepInput
      (fun a => by
        dsimp only [Spec.withCost, flatJePrepCallSpec, flatPrepareInnerLabelsSpec, r0]
        refine Assn.mul_le_mul_of_le (iSup_le fun tx => iSup_le fun xPtr => iSup_le fun r0Ptr =>
          iSup_le fun labOut => iSup_le fun hp => Assn.le_iSup_of tx (Assn.le_iSup_of xPtr
            (Assn.le_iSup_of r0Ptr (Assn.le_iSup_of labOut (Assn.le_iSup_of hp ?_))))) le_rfl
        repeat refine Assn.mul_le_mul_of_le ?_ le_rfl
        exact flatJe_pure_mono fun ⟨ha, hPre, hfit⟩ => by
          obtain ⟨hS, _, hpl, hp5, hw'2, _, hord, _, _, _⟩ := hPre.holds
          have hp3 : x.p ^ 3 = x.p * x.p * x.p := by simp [pow_succ]
          have hp3_pos : 125 ≤ x.p ^ 3 := by wr_nlinarith
          have hpw3 : 3 ≤ x.P.paths.length := by
            have : 97 * x.p ^ 3 * 1 ≤ 97 * x.p ^ 3 * (x.w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
            wr_omega
          exact ⟨ha, ⟨hS, hpl⟩, hpw3, hfit⟩)
      (fun _ _ => le_rfl) hprep
  have hhyp : FlatJeStage1CoreHyp x.S.graph x.P x.M_CI0 x.D.flatInnerColumnLabels x.p x.w'
      x.D.innerHVerts (FlatJePre x) (FlatJeStage1Post x) :=
    ⟨fun hPre => by
        obtain ⟨hS, _, _, hp5, hw'2, _, hord, _, hMlen, _⟩ := hPre.holds
        exact ⟨hS.1, hp5, hw'2, hord, hMlen, x.D.flatInnerColumnLabels_length,
          fun v hv => x.D.flatInnerColumnLabels_le hv⟩,
      fun hPre hpw2 lab1 hlen hval => by
        obtain ⟨hS, hCyl, _, hp5, _, hps, _, hnoKp, _, hMCI0⟩ := hPre.holds
        exact flatPass1_pre hS hCyl x.D hp5 hps hpw2 hnoKp x.M_CI0 lab1 hMCI0 hlen hval,
      fun _ _ _ h => ⟨h⟩⟩
  exact flatJe_tri_of_unit_meets x args hp le_rfl (fun _ => le_rfl)
    (flatJumpElimStage1_meets_core hp hprep' hforestPass hdiff hsurv hremap hhyp)

/-! ### Stage 2 free-variable core -/

structure FlatJeStage2CoreFit (w : ℕ) (G : Graph) (pw p : ℕ)
    (M_CI0 : List ℕ) (next1 : FlatForestState (inducedGraph G M_CI0) pw)
    (g mci origLab blk1 mZ1 m2 colMap remapLab blk2 mZ2 mzOut m3 blkAll flags stOut pPass2 pPass3 : ℕ) : Prop where
  holds :
    let n := G.n
    let m := G.m
    let wSub := flatSurvCount next1.columns pw
    g + G.encode.length < 2 ^ w ∧ mci + n < 2 ^ w ∧
    origLab + n < 2 ^ w ∧ blk1 + pw < 2 ^ w ∧ mZ1 + n < 2 ^ w ∧ m2 + n < 2 ^ w ∧
    colMap + pw < 2 ^ w ∧ remapLab + n < 2 ^ w ∧
    blk2 + wSub < 2 ^ w ∧ mZ2 + n < 2 ^ w ∧ mzOut + n < 2 ^ w ∧ m3 + n < 2 ^ w ∧
    blkAll + pw < 2 ^ w ∧ flags + 97 * p ^ 3 < 2 ^ w ∧ stOut + 97 * p ^ 3 < 2 ^ w ∧
    pPass2 + flatForestPassSpace n m < 2 ^ w ∧ pPass3 + flatPass3Space n m < 2 ^ w ∧
    pw + 1 < 2 ^ w ∧ 3 < 2 ^ w

def flatJumpElimStage2CoreSpec (w : ℕ) (G : Graph) (pw p w' : ℕ)
    (M_CI0 origLabL : List ℕ) (next1 : FlatForestState (inducedGraph G M_CI0) pw) (mask1 : List ℕ)
    (Pre : Prop) (Post1 : Prop)
    (FinPost : List ℕ → List ℕ → Finset (Fin pw) → Prop) : Spec Unit where
  pre := fun () args =>
    let n := G.n
    let m := G.m
    let M_Z₁ := flatLiftMask n (inducedOrigV G M_CI0) mask1
    let M_2 := flatDiffMask n M_CI0 M_Z₁
    let colMapL := flatSurvColMap pw next1.columns
    let remapL := flatRemapLabels n origLabL colMapL
    let wSub := flatSurvCount next1.columns pw
    ⨆ (g : ℕ) (mci : ℕ) (origLab : ℕ) (blk1 : ℕ) (mZ1 : ℕ) (m2 : ℕ) (colMap : ℕ) (remapLab : ℕ)
      (blk2 : ℕ) (mZ2 : ℕ) (mzOut : ℕ) (m3 : ℕ) (blkAll : ℕ) (flags : ℕ) (stOut : ℕ)
      (pPass2 : ℕ) (pPass3 : ℕ),
    ⌜args = [g, mci, origLab, blk1, mZ1, m2, colMap, remapLab, pw, wSub, w', 97 * p ^ 3,
        blk2, mZ2, mzOut, m3, blkAll, flags, stOut, pPass2, pPass3] ∧
      Pre ∧ Post1 ∧
      FlatJeStage2CoreFit w G pw p M_CI0 next1 g mci origLab blk1 mZ1 m2 colMap remapLab
        blk2 mZ2 mzOut m3 blkAll flags stOut pPass2 pPass3⌝ *
      Assn.list g G.encode * Assn.list mci M_CI0 *
      flatJeMidMem origLab blk1 mZ1 m2 colMap remapLab
        origLabL next1.columns M_Z₁ M_2 colMapL remapL *
      Assn.free blk2 wSub * Assn.free mzOut n * Assn.free stOut (97 * p ^ 3) *
      flatJeStage2Free mZ2 m3 blkAll flags pPass2 pPass3 n m pw p
  post := fun () args ret =>
    let n := G.n
    let m := G.m
    let wSub := flatSurvCount next1.columns pw
    ⨆ (g : ℕ) (mci : ℕ) (origLab : ℕ) (blk1 : ℕ) (mZ1 : ℕ) (m2 : ℕ) (colMap : ℕ) (remapLab : ℕ)
      (blk2 : ℕ) (mZ2 : ℕ) (mzOut : ℕ) (m3 : ℕ) (blkAll : ℕ) (flags : ℕ) (stOut : ℕ)
      (pPass2 : ℕ) (pPass3 : ℕ)
      (M_Z : List ℕ) (starts : List ℕ) (𝒴 : Finset (Fin pw)),
    ⌜args = [g, mci, origLab, blk1, mZ1, m2, colMap, remapLab, pw, wSub, w', 97 * p ^ 3,
        blk2, mZ2, mzOut, m3, blkAll, flags, stOut, pPass2, pPass3] ∧
      ret = starts.length ∧
      FinPost M_Z starts 𝒴⌝ *
      Assn.list g G.encode * Assn.list mci M_CI0 *
      Assn.list mzOut M_Z *
      Assn.list stOut (starts ++ List.replicate (97 * p ^ 3 - starts.length) 0) *
      flatJeStage2Blk origLab blk1 mZ1 m2 colMap remapLab blk2 mZ2 m3 blkAll flags pPass2 pPass3
        n m pw wSub p

structure FlatJeStage2CoreHyp (G : Graph) (CI0Verts : Set ℕ) (pw p w' : ℕ)
    (M_CI0 origLabL : List ℕ)
    (innerHVerts : Fin pw → Set ℕ) (pO : Fin pw → Path)
    (next1 : FlatForestState (inducedGraph G M_CI0) pw) (mask1 : List ℕ)
    (Pre : Prop) (Post1 : Prop)
    (FinPost : List ℕ → List ℕ → Finset (Fin pw) → Prop) : Prop where
  basic : Pre →
    G.IsValid ∧ 5 ≤ p ∧ 2 ≤ w' ∧ 97 * p ^ 3 * (w' + 40) ≤ pw ∧
    M_CI0.length = G.n ∧ (∀ v < G.n, M_CI0.getD v 0 ≠ 0 ↔ v ∈ CI0Verts) ∧
    origLabL.length = G.n ∧ (∀ v < G.n, origLabL.getD v 0 ≤ pw)
  post1 : Post1 → FlatJeStage1PostBody G M_CI0 pw p innerHVerts origLabL next1 mask1
  disj : ∀ i j : Fin pw, i ≠ j → Disjoint (innerHVerts i) (innerHVerts j)
  subCI0 : ∀ (i : Fin pw) (v : ℕ), v ∈ innerHVerts i → v ∈ CI0Verts
  pass2 : Pre → ∀ (M_2 lab2 : List ℕ),
    (∀ v < G.n, M_2.getD v 0 ≠ 0 → v ∈ CI0Verts) →
    ∀ (hw_sub2 : 2 ≤ flatSurvCount next1.columns pw)
      (f₁ : Fin (flatSurvCount next1.columns pw) → Fin pw),
      StrictMono f₁ →
      (∀ (i : Fin pw) (k : Fin (flatSurvCount next1.columns pw)),
        (flatSurvColMap pw next1.columns).getD i.1 0 = k.1 + 1 ↔ i = f₁ k) →
      (∀ k v, v < G.n → v ∈ innerHVerts (f₁ k) → M_2.getD v 0 ≠ 0) →
      lab2.length = (inducedGraph G M_2).n →
      (∀ u < (inducedGraph G M_2).n,
        lab2.getD u 0 =
          (flatRemapLabels G.n origLabL (flatSurvColMap pw next1.columns)).getD
            ((inducedOrigV G M_2).getD u 0) 0) →
      FlatForestPassPreProp G M_2 lab2 (flatSurvCount next1.columns pw) (p ^ 3)
        (fun k => flatNativeColumnVerts G M_2 (innerHVerts (f₁ k)))
        (flatConsecutiveFamily hw_sub2 (fun k => flatNativeColSubgraph G M_2 (innerHVerts (f₁ k))))
  post2 : Pre → Post1 →
    ∀ (_hpw_ge : 97 * p ^ 3 ≤ pw)
      (M_Z₁ M_2 : List ℕ),
      M_Z₁ = flatLiftMask G.n (inducedOrigV G M_CI0) mask1 →
      M_2 = flatDiffMask G.n M_CI0 M_Z₁ →
      ∀ (w_sub : ℕ) (_hw_sub : w_sub = flatSurvCount next1.columns pw)
        (f₁ : Fin w_sub → Fin pw),
        StrictMono f₁ →
        (∀ k, next1.columns.getD (f₁ k).1 0 = 0) →
        (∀ (i : Fin pw) (k : Fin w_sub),
          (flatSurvColMap pw next1.columns).getD i.1 0 = k.1 + 1 ↔ i = f₁ k) →
        (∀ i : Fin pw, next1.columns.getD i.1 0 = 0 → ∃ k, f₁ k = i) →
        ∀ (next₂ : FlatForestState (inducedGraph G M_2) w_sub) (mask₂ : List ℕ),
          next₂.Represents (fun k : Fin w_sub => flatNativeColumnVerts G M_2 (innerHVerts (f₁ k))) →
          (∀ (hw_sub2 : 2 ≤ w_sub), ∀ v ∈ next₂.forest.verts,
            next₂.forest.deg v = 1 ↔ v ∈ unionFamily (flatConsecutiveFamily hw_sub2
              (fun k : Fin w_sub => flatNativeColSubgraph G M_2 (innerHVerts (f₁ k))))) →
          mask₂.length = (inducedGraph G M_2).n →
          markSet mask₂ = ↑(next₂.forest.leaves ∪ next₂.forest.deg3Verts) →
          (next₂.forest.leaves ∪ next₂.forest.deg3Verts).card < 4 * p ^ 3 →
          ((Finset.univ : Finset (Fin w_sub)).filter fun k => next₂.columns.getD k.1 0 ≠ 0).card < 12 * p ^ 3 →
          (∀ (hw_sub2 : 2 ≤ w_sub) (a b : ℕ) (walk : (inducedGraph G M_2).adj.Walk a b),
            walk.IsPath → 0 < walk.length →
            (∀ v ∈ walk.support, v < (inducedGraph G M_2).n) →
            (∀ v ∈ walk.support, v ≠ a → v ≠ b → v ∉ unionFamily (flatConsecutiveFamily hw_sub2
              (fun k : Fin w_sub => flatNativeColSubgraph G M_2 (innerHVerts (f₁ k))))) →
            (∀ v ∈ walk.support, v ∉ next₂.forest.leaves ∪ next₂.forest.deg3Verts) →
            ∀ k₁ k₂ : Fin w_sub,
              (flatRemapLabels G.n origLabL (flatSurvColMap pw next1.columns)).getD
                ((inducedOrigV G M_2).getD a 0) 0 = k₁.1 + 1 →
              (flatRemapLabels G.n origLabL (flatSurvColMap pw next1.columns)).getD
                ((inducedOrigV G M_2).getD b 0) 0 = k₂.1 + 1 →
              SeqIndep k₁ k₂ → next₂.columns.getD k₁.1 0 ≠ 0 ∨ next₂.columns.getD k₂.1 0 ≠ 0) →
          ∀ (M_Z₂ M_Z M_3 lab3 : List ℕ),
            M_Z₂ = flatLiftMask G.n (inducedOrigV G M_2) mask₂ →
            M_Z = flatUnionMask G.n M_Z₁ M_Z₂ →
            M_3 = flatDiffMask G.n M_CI0 M_Z →
            lab3.length = (inducedGraph G M_3).n →
            (∀ u < (inducedGraph G M_3).n, lab3.getD u 0 = origLabL.getD ((inducedOrigV G M_3).getD u 0) 0) →
            ∀ (numComp : ℕ) (L_comp : List ℕ) (N_comp : ℕ → List ℕ),
              IsCompOff (inducedGraph G M_3)
                (markSet (flatUnblockedVertMask (inducedGraph G M_3).n lab3 next1.columns))
                numComp L_comp N_comp →
              ∀ (blockedAll : List ℕ),
                (∀ i : Fin pw, blockedAll.getD i.1 0 ≠ 0 ↔
                  next1.columns.getD i.1 0 ≠ 0 ∨
                  (∃ k : Fin w_sub, f₁ k = i ∧ next₂.columns.getD k.1 0 ≠ 0) ∨
                  (∃ c < numComp,
                    (∃ u < (inducedGraph G M_3).n, lab3.getD u 0 ≠ 0 ∧ next1.columns.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c) ∧
                    (∃ x ∈ N_comp c, lab3.getD x 0 = i.1 + 1))) →
                let Z : Finset ℕ := (Finset.range G.n).filter fun v => M_Z.getD v 0 ≠ 0
                let 𝒴 : Finset (Fin pw) := Finset.univ.filter fun i => blockedAll.getD i.1 0 ≠ 0
                Z.card < 8 * p ^ 3 ∧ 𝒴.card < 96 * p ^ 3 ∧
                (∀ z ∈ Z, z ∈ CI0Verts) ∧
                (∀ i : Fin pw, i ∉ 𝒴 → ∀ v ∈ innerHVerts i, v ∉ Z) ∧
                (∀ i : Fin pw, i ∉ 𝒴 → ∀ v ∈ (pO i).verts, v ∉ Z) ∧
                (∀ (J : List ℕ) (i₁ i₂ : Fin pw),
                  IsSimplePath G.adj J → 2 ≤ J.length →
                  (∀ v ∈ J, v ∈ CI0Verts ∧ v ∉ Z) →
                  (∀ v ∈ pathInner J, ∀ j : Fin pw, v ∉ innerHVerts j) →
                  (∃ u ∈ innerHVerts i₁, J.head? = some u) →
                  (∃ v ∈ innerHVerts i₂, J.getLast? = some v) →
                  SeqIndep i₁ i₂ → i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴)
  mkFin : ∀ M_Z starts 𝒴,
    FlatJeFinalPostBody G CI0Verts pw p w' innerHVerts pO M_Z starts 𝒴 →
    FinPost M_Z starts 𝒴

set_option maxHeartbeats 1200000 in
theorem flatJumpElimStage2_meets_core {w : ℕ} {prog : Program}
    {f forestPassP unionP diffP pass3P extractP : ℕ}
    {G : Graph} {CI0Verts : Set ℕ} {pw p w' : ℕ}
    {M_CI0 origLabL : List ℕ}
    {innerHVerts : Fin pw → Set ℕ} {pO : Fin pw → Path}
    {next1 : FlatForestState (inducedGraph G M_CI0) pw} {mask1 : List ℕ}
    {Pre Post1 : Prop} {FinPost : List ℕ → List ℕ → Finset (Fin pw) → Prop}
    (hp : prog.procs[f]? = some (flatJumpElimStage2 forestPassP unionP diffP pass3P extractP))
    (hforestPass : ∀ (G : Graph) (cols q : ℕ) (origLab M_U : List ℕ)
      (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)),
      Meets w prog forestPassP ((flatRunForestPassSpec w G cols q origLab M_U parts 𝒜).withCost fun _ _ =>
        flatForestPassCost q G.n G.m))
    (hunion : Meets w prog unionP ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hdiff : Meets w prog diffP ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hpass3 : ∀ G : Graph, Meets w prog pass3P ((flatRunPass3Spec w G).withCost fun x _ =>
      flatPass3Cost G.n G.m x.2.2.1.length))
    (hextract : Meets w prog extractP ((flatExtractCleanBlocksSpec w).withCost fun x _ =>
      (x.2.2.1 + x.2.2.2.1) * (30 * x.2.1 + 140) + 100))
    (hhyp : FlatJeStage2CoreHyp G CI0Verts pw p w' M_CI0 origLabL innerHVerts pO next1 mask1 Pre Post1 FinPost) :
    Meets w prog f ((flatJumpElimStage2CoreSpec w G pw p w' M_CI0 origLabL next1 mask1 Pre Post1 FinPost).withCost
      fun _ _ => flatJumpElimStage2Cost p G.n G.m pw w') := by
  sep_enter _ with hJePre hSt1Post hFit2
  have hF2 := hFit2.holds; dsimp only at hF2
  obtain ⟨hGval, hp5, hw'2, horder, hMlen, hMCI0, hOL_len, hOL_le0⟩ := hhyp.basic hJePre
  obtain ⟨hrep₁, hfamLeaf₁, hmask₁Len, hmask₁Set, hcut₁Card, hblk₁Card, hhit₁⟩ := hhyp.post1 hSt1Post
  obtain ⟨hgfit, hmcifit, holfit, hblk1fit, hmz1fit, hm2fit, hcmfit, hrmfit,
    hblk2fit, hmz2fit, hmzfit, hm3fit, hblkAllfit, hflagsfit, hstfit, hp2fit, hp3fit, hpwfit, hw3⟩ := hF2
  wr_set n := G.n
  wr_set m := G.m
  wr_set M_Z₁ := flatLiftMask n (inducedOrigV G M_CI0) mask1
  wr_set M_2 := flatDiffMask n M_CI0 M_Z₁
  wr_set colMapL := flatSurvColMap pw next1.columns
  wr_set remapL := flatRemapLabels n origLabL colMapL
  wr_set w_sub := flatSurvCount next1.columns pw
  sep_apply (show flatJeMidMem origLab blk1 mZ1 m2 colMap remapLab
      origLabL next1.columns M_Z₁ M_2 colMapL remapL =
      Assn.list origLab origLabL * Assn.list blk1 next1.columns *
      Assn.list mZ1 M_Z₁ * Assn.list m2 M_2 * Assn.list colMap colMapL * Assn.list remapLab remapL from rfl)
  sep_apply (show flatJeStage2Free mZ2 m3 blkAll flags pPass2 pPass3 n m pw p =
      Assn.free mZ2 n * Assn.free m3 n * Assn.free blkAll pw * Assn.free flags (97 * p ^ 3) *
      Assn.free pPass2 (flatForestPassSpace n m) * Assn.free pPass3 (flatPass3Space n m) from rfl)
  have hMZ1_len : M_Z₁.length = n := flatLiftMask_length n _ _
  have hM2_len : M_2.length = n := flatDiffMask_length n M_CI0 M_Z₁
  have hblk1_len : next1.columns.length = pw := hrep₁.2.2.2.1
  have hcmL_len : colMapL.length = pw := flatSurvColMap_length pw next1.columns
  have hremapL_len : remapL.length = n := flatRemapLabels_length n _ _
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_pos : 125 ≤ p ^ 3 := by wr_nlinarith
  have hpw_ge : 97 * p ^ 3 ≤ pw := by
    have : 97 * p ^ 3 * 1 ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have hpw2 : 2 ≤ pw := by wr_omega
  have hblk1_c : ((Finset.univ : Finset (Fin pw)).filter fun j => next1.columns.getD j.1 0 ≠ 0).card < 12 * p ^ 3 :=
    hblk₁Card
  have hw_sub_sum := flatSurvCount_add_blocked next1.columns pw
  have hw_sub_le : w_sub ≤ pw := by wr_omega
  have hw_sub2 : 2 ≤ w_sub := by wr_omega
  have hGenc_len : G.encode.length = 2 + (m + m) := by have := graph_encode_length G; wr_omega
  have hGenc_pos : 0 < G.encode.length := by wr_omega
  have hGenc_gt1 : 1 < G.encode.length := by wr_omega
  have hG0 : G.encode[0]'(by wr_omega) = n := rfl
  sep_step; rw [hG0] at hn_1; subst hn_1
  -- 1. Pass 2 forest pass on H₂ = inducedGraph G M_2
  wr_set parts₁ : Fin pw → Finset ℕ := fun i => flatNativeColumnVerts G M_CI0 (innerHVerts i)
  obtain ⟨f₁, hf₁_mono, hf₁_z, hf₁_map, hf₁_surj⟩ := flatSurvColMap_exists_strictMono pw next1.columns
  have hM2_sub : ∀ v < n, M_2.getD v 0 ≠ 0 → v ∈ CI0Verts := fun v hv h2 =>
    (hMCI0 v hv).mp ((flatDiffMask_getD_ne_zero_iff n M_CI0 M_Z₁ hv).mp h2).1
  have hpart₁_disj : ∀ i j : Fin pw, i ≠ j →
      Disjoint (flatNativeColumnVerts G M_CI0 (innerHVerts i))
               (flatNativeColumnVerts G M_CI0 (innerHVerts j)) := by
    classical
    intro i j hne; refine Finset.disjoint_left.mpr fun u hui huj => ?_
    exact Set.disjoint_left.mp (hhyp.disj i j hne)
      (Finset.mem_filter.mp hui).2 (Finset.mem_filter.mp huj).2
  have hpart₁_sub : ∀ i : Fin pw, flatNativeColumnVerts G M_CI0 (innerHVerts i) ⊆
      unionFamily (flatConsecutiveFamily hpw2 (fun j => flatNativeColSubgraph G M_CI0 (innerHVerts j))) := by
    intro i u hu
    rw [flatConsecutiveFamily_union]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩
  have hkeep : ∀ k v, v < n → v ∈ innerHVerts (f₁ k) → M_2.getD v 0 ≠ 0 := by
    classical
    intro k v hv hvin
    rw [flatDiffMask_getD_ne_zero_iff n M_CI0 M_Z₁ hv]
    refine ⟨(hMCI0 v hv).mpr (hhyp.subCI0 (f₁ k) v hvin), ?_⟩
    by_contra hmz1
    change (flatLiftMask n (inducedOrigV G M_CI0) mask1).getD v 0 ≠ 0 at hmz1
    rw [flatLiftMask_getD_ne_zero_iff n (inducedOrigV G M_CI0) mask1
      (fun i hi => (subOrigV_getD_lt_and_pred hi).1) hv] at hmz1
    rcases hmz1 with ⟨u, hu, hmu, huv⟩
    have hu_cut : u ∈ next1.forest.leaves ∪ next1.forest.deg3Verts := by
      have : u ∈ markSet mask1 := ⟨hmask₁Len.symm ▸ hu, hmu⟩
      rw [hmask₁Set] at this; exact Finset.mem_coe.mp this
    have hu_part : u ∈ parts₁ (f₁ k) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, huv ▸ hvin⟩
    have hdisj := flatForest_cut_disjoint_unblocked next1 _ _ hrep₁ hpart₁_disj hpart₁_sub
      (hfamLeaf₁ hpw2) (f₁ k) (hf₁_z k)
    exact Finset.disjoint_left.mp hdisj hu_part hu_cut
  wr_set H₂ := inducedGraph G M_2
  wr_set lab2 := flatWriteMaskPrefix
    (fun i => remapL.getD ((inducedOrigV G M_2).getD i 0) 0)
    (List.replicate H₂.n 0) H₂.n
  wr_set parts₂ : Fin w_sub → Finset ℕ := fun k => flatNativeColumnVerts G M_2 (innerHVerts (f₁ k))
  wr_set 𝒜₂ := flatConsecutiveFamily hw_sub2 (fun k : Fin w_sub => flatNativeColSubgraph G M_2 (innerHVerts (f₁ k)))
  have hlab2_len : lab2.length = H₂.n := by simp [lab2, flatWriteMaskPrefix_length]
  have hlab2_val : ∀ u < H₂.n, lab2.getD u 0 =
      remapL.getD ((inducedOrigV G M_2).getD u 0) 0 := fun u hu =>
    flatGatherLabels_getD remapL (inducedOrigV G M_2)
      (List.replicate H₂.n 0) (by rw [List.length_replicate]; rfl) hu
  obtain ⟨hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10⟩ :=
    hhyp.pass2 hJePre M_2 lab2 hM2_sub hw_sub2 f₁ hf₁_mono hf₁_map hkeep hlab2_len hlab2_val
  have hfor2 := hforestPass G w_sub (p ^ 3) remapL M_2 parts₂ 𝒜₂
  sep_step from () with hrep₂ hacyc₂ hdeg₂ hleaf₂ hfamLeaf₂ hmask₂Len hmask₂Set hcut₂Card hblk₂Card hhit₂
  -- 2. unionP(mZ1, mZ2, mzOut, n)
  wr_set M_Z₂ := flatLiftMask n (inducedOrigV G M_2) mask
  have hMZ2_len : M_Z₂.length = n := flatLiftMask_length n _ _
  have hmz_init : Assn.free mzOut n = Assn.list mzOut (List.replicate n 0) := rfl
  sep_apply hmz_init
  sep_step from (M_Z₁, M_Z₂, List.replicate n 0)
  wr_set M_Z := flatUnionMask n M_Z₁ M_Z₂
  have hMZ_eq : flatUnionMask M_Z₁.length M_Z₁ M_Z₂ = M_Z := by rw [hMZ1_len]
  rw [hMZ_eq]
  have hMZ_len : M_Z.length = n := flatUnionMask_length n M_Z₁ M_Z₂
  -- 3. diffP(mCI0, mzOut, m3, n)
  have hm3_init : Assn.free m3 n = Assn.list m3 (List.replicate n 0) := rfl
  sep_apply hm3_init
  sep_step from (M_CI0, M_Z, List.replicate n 0)
  wr_set M_3 := flatDiffMask n M_CI0 M_Z
  have hM3_eq : flatDiffMask M_CI0.length M_CI0 M_Z = M_3 := by rw [hMlen]
  rw [hM3_eq]
  have hM3_len : M_3.length = n := flatDiffMask_length n M_CI0 M_Z
  -- 4. pass3P
  have hblk2_len : next.columns.length = w_sub := hrep₂.2.2.2.1
  have hcm_le2 : ∀ i < next1.columns.length, colMapL.getD i 0 ≤ next.columns.length := by
    intro i hi; rw [hblk2_len]; exact flatSurvColMap_le pw next1.columns (hblk1_len ▸ hi)
  have hOL_le1 : ∀ v < n, origLabL.getD v 0 ≤ next1.columns.length := fun v hv => by
    rw [hblk1_len]; exact hOL_le0 v hv
  have hpass3G := hpass3 G
  sep_step from (M_3, origLabL, next1.columns, next.columns, colMapL) with
    _ hCO₃ hblkAll_len hblkAll_iff
  -- Apply `hhyp.post2`
  wr_set H₃ := inducedGraph G M_3
  wr_set lab3 := flatWriteMaskPrefix
    (fun i => origLabL.getD ((inducedOrigV G M_3).getD i 0) 0)
    (List.replicate H₃.n 0) H₃.n
  have hlab3_len : lab3.length = H₃.n := by simp [lab3, flatWriteMaskPrefix_length]
  have hlab3_val : ∀ u < H₃.n, lab3.getD u 0 =
      origLabL.getD ((inducedOrigV G M_3).getD u 0) 0 := fun u hu =>
    flatGatherLabels_getD origLabL (inducedOrigV G M_3)
      (List.replicate H₃.n 0) (by rw [List.length_replicate]; rfl) hu
  have hblkAll_fin : ∀ i : Fin pw, blockedAll.getD i.1 0 ≠ 0 ↔
      next1.columns.getD i.1 0 ≠ 0 ∨
      (∃ k : Fin w_sub, f₁ k = i ∧ next.columns.getD k.1 0 ≠ 0) ∨
      (∃ c < numComp,
        (∃ u < H₃.n, lab3.getD u 0 ≠ 0 ∧ next1.columns.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c) ∧
        (∃ x ∈ N_comp c, lab3.getD x 0 = i.1 + 1)) := by
    intro i
    rw [hblkAll_iff i.1 (hblk1_len.symm ▸ i.2)]
    constructor
    · rintro (h1 | ⟨hcm_nz, hk2⟩ | h3)
      · exact Or.inl h1
      · have hle : colMapL.getD i.1 0 ≤ w_sub := flatSurvColMap_le pw next1.columns i.2
        let k : Fin w_sub := ⟨colMapL.getD i.1 0 - 1, by wr_omega⟩
        have hik : i = f₁ k := (hf₁_map i k).mp (by dsimp only [k, colMapL] at hcm_nz ⊢; wr_omega)
        exact Or.inr (Or.inl ⟨k, hik.symm, hk2⟩)
      · exact Or.inr (Or.inr h3)
    · rintro (h1 | ⟨k, rfl, hk2⟩ | h3)
      · exact Or.inl h1
      · have hcm_eq : colMapL.getD (f₁ k).1 0 = k.1 + 1 := (hf₁_map (f₁ k) k).mpr rfl
        exact Or.inr (Or.inl ⟨by wr_omega, by rw [hcm_eq]; simpa using hk2⟩)
      · exact Or.inr (Or.inr h3)
  have hhit₂' : ∀ (hw_sub2' : 2 ≤ w_sub) (a b : ℕ) (walk : H₂.adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < H₂.n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b → v ∉ unionFamily (flatConsecutiveFamily hw_sub2'
        (fun k : Fin w_sub => flatNativeColSubgraph G M_2 (innerHVerts (f₁ k))))) →
      (∀ v ∈ walk.support, v ∉ next.forest.leaves ∪ next.forest.deg3Verts) →
      ∀ k₁ k₂ : Fin w_sub,
        remapL.getD ((inducedOrigV G M_2).getD a 0) 0 = k₁.1 + 1 →
        remapL.getD ((inducedOrigV G M_2).getD b 0) 0 = k₂.1 + 1 →
        SeqIndep k₁ k₂ → next.columns.getD k₁.1 0 ≠ 0 ∨ next.columns.getD k₂.1 0 ≠ 0 :=
    fun _ a b walk hwp hwl hsup hin hcut k₁ k₂ ha hb hind =>
      hhit₂ a b walk hwp hwl hsup hin hcut k₁ k₂
        ((hlab2_val a (hsup a (SimpleGraph.Walk.start_mem_support walk))).trans ha)
        ((hlab2_val b (hsup b (SimpleGraph.Walk.end_mem_support walk))).trans hb) hind
  obtain ⟨hZcard, hYcard, hZ_CI0, hH_noZ, hpO_noZ, hno_jumps⟩ :=
    hhyp.post2 hJePre hSt1Post hpw_ge M_Z₁ M_2 rfl rfl w_sub rfl f₁ hf₁_mono hf₁_z hf₁_map hf₁_surj
      next mask hrep₂ (fun _ => hleaf₂) hmask₂Len hmask₂Set hcut₂Card hblk₂Card hhit₂'
      M_Z₂ M_Z M_3 lab3 rfl rfl rfl hlab3_len hlab3_val
      numComp L_comp N_comp hCO₃ blockedAll hblkAll_fin
  -- 5. extractP
  let 𝒴 : Finset (Fin pw) := Finset.univ.filter fun i => blockedAll.getD i.1 0 ≠ 0
  let Ynat : Finset ℕ := (Finset.range pw).filter fun i => blockedAll.getD i 0 ≠ 0
  have hYnat_card : Ynat.card ≤ 96 * p ^ 3 := by
    have hsub : Ynat ⊆ 𝒴.image Fin.val := by
      intro x hx
      obtain ⟨hxr, hxnz⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_range.mp hxr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxnz⟩, rfl⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : 𝒴.card < 96 * p ^ 3 := hYcard
    wr_omega
  have hflags_init : Assn.free flags (97 * p ^ 3) = Assn.list flags (List.replicate (97 * p ^ 3) 0) := rfl
  have hst_init : Assn.free stOut (97 * p ^ 3) = Assn.list stOut (List.replicate (97 * p ^ 3) 0) := rfl
  sep_apply hflags_init
  sep_apply hst_init
  have hnumBlk_eq : 96 * p ^ 3 + p ^ 3 = 97 * p ^ 3 := by wr_omega
  have h97_ord : (96 * p ^ 3 + p ^ 3) * (w' + 40) ≤ blockedAll.length := by
    have h97 : (96 * p ^ 3 + p ^ 3) * (w' + 40) = 97 * p ^ 3 * (w' + 40) := by ring
    rw [hblkAll_len, hblk1_len]; wr_omega
  have hYnat_iff : ∀ i < blockedAll.length, blockedAll.getD i 0 ≠ 0 ↔ i ∈ Ynat := fun i hi => by
    simp only [Ynat, Finset.mem_filter, Finset.mem_range]
    have hlt : i < pw := (hblkAll_len.trans hblk1_len) ▸ hi
    exact ⟨fun h => ⟨hlt, h⟩, fun h => h.2⟩
  have hw'40_fit : w' + 40 < 2 ^ w := by
    have : 1 * (w' + 40) ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  sep_step from (blockedAll, w' + 40, 96 * p ^ 3, p ^ 3, Ynat,
    List.replicate (97 * p ^ 3) 0, List.replicate (97 * p ^ 3) 0) with _ hcnt_ge
  wr_set flagsL := flatBlockFlags blockedAll (w' + 40) (96 * p ^ 3 + p ^ 3)
  wr_set startsL := flatCleanStartsPrefix flagsL (w' + 40) (96 * p ^ 3 + p ^ 3)
  have hstarts_le : startsL.length ≤ 97 * p ^ 3 := by
    rw [show startsL = flatCleanStartsPrefix flagsL (w' + 40) (96 * p ^ 3 + p ^ 3) from rfl,
      flatCleanStartsPrefix_eq, List.length_map]
    have := List.length_filter_le (p := fun j => flagsL.getD j 0 != 0) (List.range (96 * p ^ 3 + p ^ 3))
    rw [List.length_range] at this; wr_omega
  have hdrop_rep : (List.replicate (97 * p ^ 3) 0).drop startsL.length =
      List.replicate (97 * p ^ 3 - startsL.length) 0 := List.drop_replicate
  rw [hcnt]
  rw [hdrop_rep]
  have hst_hi : ∀ k : Fin (p ^ 3), startsL.getD k.1 0 + (w' + 40) ≤ pw := fun k => by
    have hk : k.1 < startsL.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hk]
    exact (hblkAll_len.trans hblk1_len) ▸ flatCleanStarts_bound h97_ord (List.getElem_mem hk)
  have hst_sep : ∀ k₁ k₂ : Fin (p ^ 3), k₁ < k₂ → startsL.getD k₁.1 0 + (w' + 40) ≤ startsL.getD k₂.1 0 := by
    intro k₁ k₂ hlt
    have hk1 : k₁.1 < startsL.length := by wr_omega
    have hk2 : k₂.1 < startsL.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2]
    exact List.pairwise_iff_getElem.mp (flatCleanStarts_order blockedAll (w' + 40) (96 * p ^ 3 + p ^ 3))
      k₁.1 k₂.1 hk1 hk2 hlt
  have hst_clean : ∀ (k : Fin (p ^ 3)) (d : ℕ), d < w' + 40 →
      ∀ hlt : startsL.getD k.1 0 + d < pw, (⟨startsL.getD k.1 0 + d, hlt⟩ : Fin pw) ∉ 𝒴 := by
    intro k d hd hlt hmem
    have hk : k.1 < startsL.length := by wr_omega
    obtain ⟨_, _, _, hclean⟩ := flatCleanStarts_mem (List.getElem_mem hk)
    have hz := hclean d hd
    rw [← List.getD_eq_getElem _ 0 hk] at hz
    exact (Finset.mem_filter.mp hmem).2 hz
  have hblks : Assn.list origLab origLabL * Assn.list blk1 next1.columns *
      Assn.list mZ1 M_Z₁ * Assn.list m2 M_2 * Assn.list colMap colMapL * Assn.list remapLab remapL *
      Assn.list blk2 next.columns * Assn.list mZ2 M_Z₂ * Assn.list m3 M_3 *
      Assn.list blkAll blockedAll * Assn.list flags flagsL *
      Assn.block pPass2 (flatForestPassSpace n m) * Assn.block pPass3 (flatPass3Space n m) ≤
      flatJeStage2Blk origLab blk1 mZ1 m2 colMap remapLab blk2 mZ2 m3 blkAll flags pPass2 pPass3
        n m pw w_sub p :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.list_le_block hOL_len) (Assn.list_le_block hblk1_len))
        (Assn.list_le_block hMZ1_len)) (Assn.list_le_block hM2_len))
        (Assn.list_le_block hcmL_len)) (Assn.list_le_block hremapL_len))
        (Assn.list_le_block hblk2_len)) (Assn.list_le_block hMZ2_len)) (Assn.list_le_block hM3_len))
        (Assn.list_le_block (hblkAll_len.trans hblk1_len)))
        (Assn.list_le_block (by simp [flagsL, flatBlockFlags]; wr_omega))) le_rfl) le_rfl
  have hfin_post : FinPost M_Z startsL 𝒴 :=
    hhyp.mkFin M_Z startsL 𝒴 ⟨by wr_omega, hstarts_le, hMZ_len, hZcard, hYcard, hZ_CI0, hH_noZ,
      hpO_noZ, hno_jumps, hst_hi, hst_sep, hst_clean⟩
  sep_apply hblks
  sep_run
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of g (Assn.le_iSup_of mci (Assn.le_iSup_of origLab (Assn.le_iSup_of blk1
      (Assn.le_iSup_of mZ1 (Assn.le_iSup_of m2 (Assn.le_iSup_of colMap (Assn.le_iSup_of remapLab
        (Assn.le_iSup_of blk2 (Assn.le_iSup_of mZ2 (Assn.le_iSup_of mzOut (Assn.le_iSup_of m3
          (Assn.le_iSup_of blkAll (Assn.le_iSup_of flags (Assn.le_iSup_of stOut
            (Assn.le_iSup_of pPass2 (Assn.le_iSup_of pPass3
              (Assn.le_iSup_of M_Z (Assn.le_iSup_of startsL (Assn.le_iSup_of 𝒴 le_rfl)))))))))))))))))))) le_rfl)
  rw [Assn.pure_of_holds ⟨rfl, rfl, hfin_post⟩, one_mul]
  have hnum_ex : (96 * p ^ 3 + p ^ 3) * (30 * (w' + 40) + 140) + 100 ≤
      97 * p ^ 3 * (30 * (w' + 40) + 200) := by
    have : (96 * p ^ 3 + p ^ 3) * (30 * (w' + 40) + 140) + 60 * (97 * p ^ 3) =
        97 * p ^ 3 * (30 * (w' + 40) + 200) := by ring
    wr_omega
  refine je_drop_cred ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]; dsimp only [n, m]; ac_rfl
  · simp only [flatJumpElimStage2Cost, hMlen, hMZ1_len, hblk1_len, n, m]; wr_omega

/-! ### Stage 2 spec and proof -/

structure FlatJumpElimStage2Input extends FlatJumpElimInput where
  next1 : FlatForestState (inducedGraph S.graph M_CI0) P.paths.length
  mask1 : List ℕ

/-- Bundled word-size fit conditions for Stage 2 (opaque `structure` so `sep_step` matches it in O(1)). -/
abbrev FlatJeStage2Fit (w : ℕ) (x : FlatJumpElimStage2Input) :=
  FlatJeStage2CoreFit w x.S.graph x.P.paths.length x.p x.M_CI0 x.next1

def flatJumpElimStage2Spec (w : ℕ) : Spec FlatJumpElimStage2Input where
  pre := fun x =>
    (flatJumpElimStage2CoreSpec w x.S.graph x.P.paths.length x.p x.w'
      x.M_CI0 x.D.flatInnerColumnLabels x.next1 x.mask1
      (FlatJePre x.toFlatJumpElimInput) (FlatJeStage1Post x.toFlatJumpElimInput x.next1 x.mask1)
      (FlatJeFinalPost x.toFlatJumpElimInput)).pre ()
  post := fun x =>
    (flatJumpElimStage2CoreSpec w x.S.graph x.P.paths.length x.p x.w'
      x.M_CI0 x.D.flatInnerColumnLabels x.next1 x.mask1
      (FlatJePre x.toFlatJumpElimInput) (FlatJeStage1Post x.toFlatJumpElimInput x.next1 x.mask1)
      (FlatJeFinalPost x.toFlatJumpElimInput)).post ()

theorem flatJumpElimStage2_meets {w : ℕ} {prog : Program}
    {f forestPassP unionP diffP pass3P extractP : ℕ}
    (hp : prog.procs[f]? = some (flatJumpElimStage2 forestPassP unionP diffP pass3P extractP))
    (hforestPass : ∀ (G : Graph) (cols q : ℕ) (origLab M_U : List ℕ)
      (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)),
      Meets w prog forestPassP ((flatRunForestPassSpec w G cols q origLab M_U parts 𝒜).withCost fun _ _ =>
        flatForestPassCost q G.n G.m))
    (hunion : Meets w prog unionP ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hdiff : Meets w prog diffP ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hpass3 : ∀ G : Graph, Meets w prog pass3P ((flatRunPass3Spec w G).withCost fun x _ =>
      flatPass3Cost G.n G.m x.2.2.1.length))
    (hextract : Meets w prog extractP ((flatExtractCleanBlocksSpec w).withCost fun x _ =>
      (x.2.2.1 + x.2.2.2.1) * (30 * x.2.1 + 140) + 100)) :
    Meets w prog f ((flatJumpElimStage2Spec w).withCost fun x _ =>
      flatJumpElimStage2Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.w') := by
  refine ⟨_, hp, fun x args => ?_⟩
  let r0 : Fin x.s := ⟨0, x.hs⟩
  let CI0Verts := (x.T.closedInnerSubgraph x.arcChoice
    (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)).verts
  have hhyp : FlatJeStage2CoreHyp x.S.graph CI0Verts x.P.paths.length x.p x.w'
      x.M_CI0 x.D.flatInnerColumnLabels x.D.innerHVerts x.D.pO x.next1 x.mask1
      (FlatJePre x.toFlatJumpElimInput) (FlatJeStage1Post x.toFlatJumpElimInput x.next1 x.mask1)
      (FlatJeFinalPost x.toFlatJumpElimInput) :=
    ⟨fun hPre => by
        obtain ⟨hS, _, _, hp5, hw'2, _, hord, _, hMlen, hMCI0⟩ := hPre.holds
        exact ⟨hS.1, hp5, hw'2, hord, hMlen, hMCI0, x.D.flatInnerColumnLabels_length,
          fun v hv => x.D.flatInnerColumnLabels_le hv⟩,
      fun hPost1 => hPost1.holds,
      fun i j hne => Set.disjoint_left.mpr fun v hvi hvj => (ft_innerHVerts_disj_col x.D i j hne v hvi).2 hvj,
      fun i v hv => ft_innerHVerts_sub_CI0 x.D i v hv,
      fun hPre M_2 lab2 hM2_sub hw_sub2 f₁ hf₁_mono hf₁_map hkeep hlen hval => by
        obtain ⟨hS, hCyl, _, hp5, _, hps, _, hnoKp, _, _⟩ := hPre.holds
        exact flatPass2_pre hS hCyl x.D hp5 hps hnoKp M_2 x.next1.columns lab2 hM2_sub hw_sub2
          rfl f₁ hf₁_mono hf₁_map hkeep hlen hval,
      fun hPre hPost1 hpw_ge M_Z₁ M_2 hMZ1 hM2 w_sub hw_sub f₁ hf₁_mono hf₁_z hf₁_map hf₁_surj
          next₂ mask₂ hrep₂ hleaf₂ hmask₂Len hmask₂Set hcut₂Card hblk₂Card hhit₂
          M_Z₂ M_Z M_3 lab3 hMZ2 hMZ hM3 hlab3_len hlab3_val numComp L_comp N_comp hCO₃
          blockedAll hblkAll_fin => by
        obtain ⟨hS, hCyl, _, hp5, _, _, _, _, _, hMCI0⟩ := hPre.holds
        obtain ⟨hrep₁, hfamLeaf₁, hmask₁Len, hmask₁Set, hcut₁Card, hblk₁Card, hhit₁⟩ := hPost1.holds
        have hpw2 : 2 ≤ x.P.paths.length := by
          have _hp3 : x.p ^ 3 = x.p * x.p * x.p := by simp [pow_succ]
          wr_nlinarith
        have hw_sub2 : 2 ≤ w_sub := by
          have := flatSurvCount_add_blocked x.next1.columns x.P.paths.length
          wr_omega
        exact flatJumpElim_post hS hCyl x.D hp5 hpw_ge x.M_CI0 hMCI0
          x.next1 x.mask1 hrep₁ (hfamLeaf₁ hpw2) hmask₁Len hmask₁Set hcut₁Card hblk₁Card (hhit₁ hpw2)
          M_Z₁ hMZ1 M_2 hM2 w_sub hw_sub f₁ hf₁_mono hf₁_z hf₁_map hf₁_surj
          next₂ mask₂ hrep₂ (hleaf₂ hw_sub2) hmask₂Len hmask₂Set hcut₂Card hblk₂Card (hhit₂ hw_sub2)
          M_Z₂ hMZ2 M_Z hMZ M_3 hM3 lab3 hlab3_len hlab3_val
          numComp L_comp N_comp hCO₃ blockedAll hblkAll_fin,
      fun _ _ _ h => ⟨h⟩⟩
  exact flatJe_tri_of_unit_meets x args hp le_rfl (fun _ => le_rfl)
    (flatJumpElimStage2_meets_core hp hforestPass hunion hdiff hpass3 hextract hhyp)


end

end MinorDecomp.Wall
