module

public import MinorDecomp.Society.DiskAlgoEmit
public import MinorDecomp.Society.CompactAlgo
import WordRAM.Std.ListFacts
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`, supplied `B`) — Shared assertions, space formulas, and block lemmas

Shared separation-logic assertions, space bounds, and pure block-collapse lemmas used across the
split implementation of the supplied-bag branch of **Lemma 8.3 (A vortex-free disk test)**
(`lem:r5s-rural`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time*.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

/-! ## Adjacency splitting and `posRotBufAssn` helpers -/

/-- Exact reversible split of `Assn.adj o l (n + 1) F` into `Assn.adj o l n F` plus its final
offset word and bucket `F n`. -/
theorem adj_succ_split (o l n : ℕ) (F : ℕ → List ℕ) :
    Assn.adj o l (n + 1) F =
      Assn.adj o l n F *
      (o + (n + 1) ↦ start F (n + 1)) *
      Assn.list (l + start F n) (F n) := by
  rw [← adj_eq, ← adj_eq]
  have hoff : offsets (n + 1) F = offsets n F ++ [start F (n + 1)] := by
    simp [offsets, List.range_succ]
  have htgt : targets (n + 1) F = targets n F ++ F n := by
    simp [targets, List.range_succ]
  rw [hoff, htgt, Assn.list_append, Assn.list_append, length_offsets, length_targets,
    Assn.list_cons, Assn.list_nil, mul_one]
  ac_rfl

/-- The 8 unused arrays/tail-blocks of `posRotBufAssn` (everything except `p0Off, p0Rot, p0Next, p0Orig`),
bundled into one assertion. -/
def posRotBufRestAssn (p0Buf nB mH : ℕ) (P_0 : PosRot) : Assn :=
  Assn.list p0Buf (edgeCells P_0.ends) *
  Assn.block (p0Buf + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
  Assn.block (p0Buf + 2 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
  Assn.block (p0Buf + 4 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
  Assn.list (p0Buf + 6 * mH + nB + 1) (posRotPrevList P_0) *
  Assn.block (p0Buf + 6 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
  Assn.block (p0Buf + 8 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
  Assn.block (p0Buf + 10 * mH + nB + 1) (nB + mH + 4)

/-- Split `posRotBufAssn` into the four arrays passed to `diskSuppliedPlanar` plus `posRotBufRestAssn`. -/
theorem posRotBufAssn_split_4 {p0Buf nB mH : ℕ} {P_0 : PosRot}
    (hPn : P_0.n = nB) (hPm : P_0.m ≤ mH) :
    posRotBufAssn p0Buf nB mH P_0 =
      Assn.list (p0Buf + 2 * mH) (posRotOffsets P_0) *
      Assn.list (p0Buf + 2 * mH + nB + 1) P_0.rot.flatten *
      Assn.list (p0Buf + 4 * mH + nB + 1) (posRotNextList P_0) *
      Assn.list (p0Buf + 8 * mH + nB + 1) (posRotOrigList P_0) *
      posRotBufRestAssn p0Buf nB mH P_0 := by
  unfold posRotBufAssn posRotBufRestAssn
  rw [Assn.pure_of_holds ⟨hPn, hPm⟩, one_mul]
  ac_rfl

/-- Collapse `posRotBufAssn p0Buf nB mH P_0` into `Assn.block p0Buf (p0BufSpace nB mH)`. -/
theorem posRotBufAssn_le_block {p0Buf nB mH : ℕ} {P_0 : PosRot} (hP0 : P_0.IsValid) :
    posRotBufAssn p0Buf nB mH P_0 ≤ Assn.block p0Buf (p0BufSpace nB mH) := by
  intro h c hh
  unfold posRotBufAssn at hh
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, h11, h12⟩ := hh
  obtain ⟨h2a, h2b, c2a, c2b, hd2, rfl, rfl, h21, h22⟩ := h11
  obtain ⟨h3a, h3b, c3a, c3b, hd3, rfl, rfl, h31, h32⟩ := h21
  obtain ⟨h4a, h4b, c4a, c4b, hd4, rfl, rfl, h41, h42⟩ := h31
  obtain ⟨h5a, h5b, c5a, c5b, hd5, rfl, rfl, h51, h52⟩ := h41
  obtain ⟨h6a, h6b, c6a, c6b, hd6, rfl, rfl, h61, h62⟩ := h51
  obtain ⟨h7a, h7b, c7a, c7b, hd7, rfl, rfl, h71, h72⟩ := h61
  obtain ⟨h8a, h8b, c8a, c8b, hd8, rfl, rfl, h81, h82⟩ := h71
  obtain ⟨h9a, h9b, c9a, c9b, hd9, rfl, rfl, h91, h92⟩ := h81
  obtain ⟨h10a, h10b, c10a, c10b, hd10, rfl, rfl, h101, h102⟩ := h91
  obtain ⟨h11a, h11b, c11a, c11b, hd11, rfl, rfl, h111, h112⟩ := h101
  obtain ⟨h12a, h12b, c12a, c12b, hd12b, rfl, rfl, h121, h122⟩ := h111
  obtain ⟨⟨hPn, hPm⟩, rfl, rfl⟩ := h121
  have hle_e : (edgeCells P_0.ends).length = 2 * P_0.m := by
    rw [length_edgeCells, hP0.ends_len]; wr_omega
  have hle_off : (posRotOffsets P_0).length = nB + 1 := by
    rw [posRotOffsets, length_offsets, hPn]
  have hle_flat : P_0.rot.flatten.length = 2 * P_0.m := by
    rw [hP0.rot_perm.length_eq, List.length_range]
  have hle_nx : (posRotNextList P_0).length = 2 * P_0.m := by simp [posRotNextList]
  have hle_pr : (posRotPrevList P_0).length = 2 * P_0.m := by simp [posRotPrevList]
  have hle_og : (posRotOrigList P_0).length = 2 * P_0.m := by simp [posRotOrigList]
  have hall :
      Assn.list p0Buf (edgeCells P_0.ends) *
      Assn.block (p0Buf + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
      Assn.list (p0Buf + 2 * mH) (posRotOffsets P_0) *
      Assn.list (p0Buf + 2 * mH + nB + 1) P_0.rot.flatten *
      Assn.block (p0Buf + 2 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
      Assn.list (p0Buf + 4 * mH + nB + 1) (posRotNextList P_0) *
      Assn.block (p0Buf + 4 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
      Assn.list (p0Buf + 6 * mH + nB + 1) (posRotPrevList P_0) *
      Assn.block (p0Buf + 6 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
      Assn.list (p0Buf + 8 * mH + nB + 1) (posRotOrigList P_0) *
      Assn.block (p0Buf + 8 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
      Assn.block (p0Buf + 10 * mH + nB + 1) (nB + mH + 4) ≤
      Assn.block p0Buf (p0BufSpace nB mH) := by
    calc _ ≤
        Assn.block p0Buf (2 * P_0.m) *
        Assn.block (p0Buf + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
        Assn.block (p0Buf + 2 * mH) (nB + 1) *
        Assn.block (p0Buf + 2 * mH + nB + 1) (2 * P_0.m) *
        Assn.block (p0Buf + 2 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
        Assn.block (p0Buf + 4 * mH + nB + 1) (2 * P_0.m) *
        Assn.block (p0Buf + 4 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
        Assn.block (p0Buf + 6 * mH + nB + 1) (2 * P_0.m) *
        Assn.block (p0Buf + 6 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
        Assn.block (p0Buf + 8 * mH + nB + 1) (2 * P_0.m) *
        Assn.block (p0Buf + 8 * mH + nB + 1 + 2 * P_0.m) (2 * mH - 2 * P_0.m) *
        Assn.block (p0Buf + 10 * mH + nB + 1) (nB + mH + 4) := by
          gcongr
          · exact Assn.list_le_block hle_e
          · exact Assn.list_le_block hle_off
          · exact Assn.list_le_block hle_flat
          · exact Assn.list_le_block hle_nx
          · exact Assn.list_le_block hle_pr
          · exact Assn.list_le_block hle_og
      _ = Assn.block p0Buf (p0BufSpace nB mH) := by
          unfold p0BufSpace
          rw [block_merge_eq rfl, block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
              block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
              block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
              block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
          exact congrArg (Assn.block p0Buf) (by wr_omega)
  apply hall
  rw [Heap.empty_union, Int.zero_add]
  exact ⟨_, _, _, _, hd12, rfl, rfl,
    ⟨_, _, _, _, hd2, rfl, rfl,
      ⟨_, _, _, _, hd3, rfl, rfl,
        ⟨_, _, _, _, hd4, rfl, rfl,
          ⟨_, _, _, _, hd5, rfl, rfl,
            ⟨_, _, _, _, hd6, rfl, rfl,
              ⟨_, _, _, _, hd7, rfl, rfl,
                ⟨_, _, _, _, hd8, rfl, rfl,
                  ⟨_, _, _, _, hd9, rfl, rfl,
                    ⟨_, _, _, _, hd10, rfl, rfl,
                      ⟨_, _, _, _, hd11, rfl, rfl, h122, h112⟩,
                      h102⟩, h92⟩, h82⟩, h72⟩, h62⟩, h52⟩, h42⟩, h32⟩, h22⟩, h12⟩

/-! ## Piece-preparation assertions and space bounds -/

/-- Total scratch/data space (in words) owned by `diskPrepPieces` starting at `buf`. -/
def diskPiecesSpace (n m : ℕ) : ℕ :=
  13 * n + 12 * m + 9

/-- Tail blocks of `Wram.subGraphAssn` bundled into one opaque assertion. -/
def diskSubTailAssn (h2 : ℕ) (G C_B : Graph) (origV origE : List ℕ) : Assn :=
  Assn.block (h2 + 1 + 1 + (C_B.m + C_B.m)) (G.m + G.m - (C_B.m + C_B.m)) *
  Assn.block (h2 + 1 + 1 + (G.m + G.m) + origV.length) (G.n - origV.length) *
  Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
  Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + G.m) G.n

/-- Tail blocks of `Wram.compOffAssn` (and `L`) bundled into one opaque assertion. -/
def diskCompTailAssn (h4 : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) : Assn :=
  Assn.list h4 L *
  Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
  Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
  Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1)

/-- Tail blocks of `compactBucket` bundled into one opaque assertion. -/
def diskBktTailAssn (h5 : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) : Assn :=
  let h6 := h5 + (G.n + G.n)
  let h7 := h6 + (numC + 1 + 1 + G.n)
  let h8 := h7 + (G.m + G.m)
  let h9 := h8 + (numC + 1 + 1 + G.m)
  let V := pieceVerts L G.n numC
  let E := pieceEdgeIds G L numC
  Assn.block h5 (G.n + G.n) *
  (h6 + (numC + 1) ↦ start V (numC + 1)) *
  Assn.list (h6 + numC + 2 + start V numC) (V numC) *
  Assn.block h7 (G.m + G.m) *
  (h8 + (numC + 1) ↦ start E (numC + 1)) *
  Assn.list (h8 + numC + 2 + start E numC) (E numC) *
  Assn.free h9 (2 * (G.n - numC))

/-- Unused/tail scratch blocks inside `[buf, buf + diskPiecesSpace G.n G.m)` after `diskPrepPieces`,
bundled into one opaque assertion from 4 sub-bundles. -/
def diskPiecesRestAssn (buf : ℕ) (G : Graph) (C_B : Graph) (numC : ℕ)
    (L : List ℕ) (N : ℕ → List ℕ) (origV origE : List ℕ) : Assn :=
  let h2 := buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  let h4 := h3 + G.n
  let h5 := h4 + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1)
  Assn.block buf (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
  diskSubTailAssn h2 G C_B origV origE *
  diskCompTailAssn h4 G numC L N *
  diskBktTailAssn h5 G numC L

/-- The 5 output atoms of `diskPrepPieces` that are idle during `diskPrepTestGraph`
(`origV`, `origE`, `V`, `E`, `diskPiecesRestAssn`), bundled into one opaque assertion. -/
def diskPiecesIdleAssn (buf : ℕ) (G C_B : Graph) (numC : ℕ)
    (L : List ℕ) (N : ℕ → List ℕ) (origV origE : List ℕ) : Assn :=
  let h2 := buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  let h4 := h3 + G.n
  let h5 := h4 + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1)
  let h6 := h5 + (G.n + G.n)
  let h8 := h6 + (numC + 1 + 1 + G.n) + (G.m + G.m)
  Assn.list (h2 + 1 + 1 + (G.m + G.m)) origV *
  Assn.list (h2 + 1 + 1 + (G.m + G.m) + G.n) origE *
  Assn.adj h6 (h6 + numC + 2) numC (pieceVerts L G.n numC) *
  Assn.adj h8 (h8 + numC + 2) numC (pieceEdgeIds G L numC) *
  diskPiecesRestAssn buf G C_B numC L N origV origE

/-- All outputs of `diskPrepPieces` inside `[buf, buf + diskPiecesSpace G.n G.m)`, bundled into
one opaque assertion so `diskSuppliedMain` carries only 1 atom across `planarityAndFilter`. -/
def diskPiecesAllAssn (buf : ℕ) (G C_B : Graph) (numC : ℕ)
    (L : List ℕ) (N : ℕ → List ℕ) (origV origE embR : List ℕ) : Assn :=
  let h2 := buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  let h4 := h3 + G.n
  Assn.list h2 C_B.encode *
  Assn.list h3 embR *
  Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
  diskPiecesIdleAssn buf G C_B numC L N origV origE

/-- Unpack `diskPiecesAllAssn` into the 8 atoms needed by `diskSuppliedPlanar`. -/
theorem diskPiecesAllAssn_unpack (buf : ℕ) (G C_B : Graph) (numC : ℕ)
    (L : List ℕ) (N : ℕ → List ℕ) (origV origE embR : List ℕ) :
    let h2 := buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := h4 + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1)
    let h6 := h5 + (G.n + G.n)
    let h8 := h6 + (numC + 1 + 1 + G.n) + (G.m + G.m)
    diskPiecesAllAssn buf G C_B numC L N origV origE embR =
      Assn.list h2 C_B.encode *
      Assn.list h3 embR *
      Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
      Assn.list (h2 + 1 + 1 + (G.m + G.m)) origV *
      Assn.list (h2 + 1 + 1 + (G.m + G.m) + G.n) origE *
      Assn.adj h6 (h6 + numC + 2) numC (pieceVerts L G.n numC) *
      Assn.adj h8 (h8 + numC + 2) numC (pieceEdgeIds G L numC) *
      diskPiecesRestAssn buf G C_B numC L N origV origE := by
  unfold diskPiecesAllAssn diskPiecesIdleAssn; dsimp only; ac_rfl

/-- Collapse `diskPiecesAllAssn` into a single `Assn.block buf (diskPiecesSpace G.n G.m)`. -/
theorem diskPiecesAllAssn_le_block {buf : ℕ} {G C_B : Graph} {numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} {origV origE embR : List ℕ}
    (hCBm : C_B.m ≤ G.m) (hov : origV.length ≤ G.n) (hoe : origE.length ≤ G.m)
    (hemb : embR.length = G.n) (hL : L.length = G.n) (hnumC : numC ≤ G.n)
    (hstartN : start N numC ≤ G.m + G.m) :
    diskPiecesAllAssn buf G C_B numC L N origV origE embR ≤
    Assn.block buf (diskPiecesSpace G.n G.m) := by
  unfold diskPiecesAllAssn diskPiecesIdleAssn diskPiecesRestAssn
    diskSubTailAssn diskCompTailAssn diskBktTailAssn
  dsimp only
  wr_set h2 := buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  wr_set h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  wr_set h4 := h3 + G.n
  wr_set h5 := h4 + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1)
  wr_set h6 := h5 + (G.n + G.n)
  wr_set h7 := h6 + (numC + 1 + 1 + G.n)
  wr_set h8 := h7 + (G.m + G.m)
  wr_set h9 := h8 + (numC + 1 + 1 + G.m)
  have hvp_len : (vertPairs L G.n numC).length = G.n := by simp [vertPairs]
  have hvp_keys : ∀ x ∈ vertPairs L G.n numC, x.1 < numC + 1 := fun x hx => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp only; split_ifs <;> wr_omega
  have hep_len : (edgePairs G L numC).length = G.m := by simp [edgePairs]
  have hep_keys : ∀ x ∈ edgePairs G L numC, x.1 < numC + 1 := fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; dsimp only [edgeOwner]; split_ifs <;> wr_omega
  have hblk_h2 :
      Assn.list h2 C_B.encode *
      Assn.block (h2 + 1 + 1 + (C_B.m + C_B.m)) (G.m + G.m - (C_B.m + C_B.m)) *
      Assn.list (h2 + 1 + 1 + (G.m + G.m)) origV *
      Assn.block (h2 + 1 + 1 + (G.m + G.m) + origV.length) (G.n - origV.length) *
      Assn.list (h2 + 1 + 1 + (G.m + G.m) + G.n) origE *
      Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
      Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + G.m) G.n ≤
      Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) :=
    subGraphAssn_le_block hCBm hov hoe
  have hblk_h3 : Assn.list h3 embR ≤ Assn.block h3 G.n := Assn.list_le_block hemb
  have hblk_h4 :
      Assn.list h4 L *
      Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
      Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
      Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
      Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) ≤
      Assn.block h4 (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) := by
    have h1 : Assn.list h4 L * Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
        Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
        Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) ≤
        Assn.block h4 (G.n + (G.n + 1) + (G.m + G.m)) := by
      rw [← adj_eq]
      calc _ ≤ Assn.block h4 G.n *
               (Assn.block (h4 + G.n) (numC + 1) * Assn.block (h4 + G.n + (numC + 1)) (G.n - numC)) *
               (Assn.block (h4 + G.n + G.n + 1) (start N numC) *
                Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC)) := by
            have := Assn.list_le_block (a := h4) hL
            have := Assn.list_le_block (a := h4 + G.n) (length_offsets numC N)
            have := Assn.list_le_block (a := h4 + G.n + G.n + 1) (length_targets numC N)
            calc Assn.list h4 L * (Assn.list (h4 + G.n) (offsets numC N) * Assn.list (h4 + G.n + G.n + 1) (targets numC N)) *
                  Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
                  Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC)
                = Assn.list h4 L * (Assn.list (h4 + G.n) (offsets numC N) * Assn.block (h4 + G.n + (numC + 1)) (G.n - numC)) *
                  (Assn.list (h4 + G.n + G.n + 1) (targets numC N) *
                    Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC)) := by ac_rfl
              _ ≤ _ := by gcongr
        _ = Assn.block h4 (G.n + (G.n + 1) + (G.m + G.m)) := by
            rw [block_merge_eq rfl, block_merge_eq rfl, block_merge_eq rfl, block_merge_eq (by wr_omega)]
            exact congrArg (Assn.block h4) (by wr_omega)
    refine le_trans (Assn.mul_le_mul_of_le h1 le_rfl) ?_
    rw [block_merge_eq (by wr_omega)]
    exact le_of_eq (congrArg (Assn.block h4) (by wr_omega))
  have hblk_h6 :
      Assn.adj h6 (h6 + numC + 2) numC (pieceVerts L G.n numC) *
      (h6 + (numC + 1) ↦ start (pieceVerts L G.n numC) (numC + 1)) *
      Assn.list (h6 + numC + 2 + start (pieceVerts L G.n numC) numC) (pieceVerts L G.n numC numC) ≤
      Assn.block h6 (numC + 1 + 1 + G.n) := by
    rw [← adj_succ_split h6 (h6 + numC + 2) numC (pieceVerts L G.n numC)]
    exact adj_le_block (by wr_omega) (by change start (adjOf (vertPairs L G.n numC)) (numC + 1) = G.n
                                         rw [start_adjOf_eq hvp_keys, hvp_len])
  have hblk_h8 :
      Assn.adj h8 (h8 + numC + 2) numC (pieceEdgeIds G L numC) *
      (h8 + (numC + 1) ↦ start (pieceEdgeIds G L numC) (numC + 1)) *
      Assn.list (h8 + numC + 2 + start (pieceEdgeIds G L numC) numC) (pieceEdgeIds G L numC numC) ≤
      Assn.block h8 (numC + 1 + 1 + G.m) := by
    rw [← adj_succ_split h8 (h8 + numC + 2) numC (pieceEdgeIds G L numC)]
    exact adj_le_block (by wr_omega) (by change start (adjOf (edgePairs G L numC)) (numC + 1) = G.m
                                         rw [start_adjOf_eq hep_keys, hep_len])
  have hblk_h9 : Assn.free h9 (2 * (G.n - numC)) ≤ Assn.block h9 (2 * (G.n - numC)) :=
    Assn.free_le_block h9 (2 * (G.n - numC))
  have hreord :
      Assn.list h2 C_B.encode *
      Assn.list h3 embR *
      Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
      (Assn.list (h2 + 1 + 1 + (G.m + G.m)) origV *
       Assn.list (h2 + 1 + 1 + (G.m + G.m) + G.n) origE *
       Assn.adj h6 (h6 + numC + 2) numC (pieceVerts L G.n numC) *
       Assn.adj h8 (h8 + numC + 2) numC (pieceEdgeIds G L numC) *
       (Assn.block buf (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
        (Assn.block (h2 + 1 + 1 + (C_B.m + C_B.m)) (G.m + G.m - (C_B.m + C_B.m)) *
         Assn.block (h2 + 1 + 1 + (G.m + G.m) + origV.length) (G.n - origV.length) *
         Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
         Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + G.m) G.n) *
        (Assn.list h4 L *
         Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
         Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
         Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1)) *
        (Assn.block h5 (G.n + G.n) *
         (h6 + (numC + 1) ↦ start (pieceVerts L G.n numC) (numC + 1)) *
         Assn.list (h6 + numC + 2 + start (pieceVerts L G.n numC) numC) (pieceVerts L G.n numC numC) *
         Assn.block h7 (G.m + G.m) *
         (h8 + (numC + 1) ↦ start (pieceEdgeIds G L numC) (numC + 1)) *
         Assn.list (h8 + numC + 2 + start (pieceEdgeIds G L numC) numC) (pieceEdgeIds G L numC numC) *
         Assn.free h9 (2 * (G.n - numC))))) =
      Assn.block buf (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
      (Assn.list h2 C_B.encode *
       Assn.block (h2 + 1 + 1 + (C_B.m + C_B.m)) (G.m + G.m - (C_B.m + C_B.m)) *
       Assn.list (h2 + 1 + 1 + (G.m + G.m)) origV *
       Assn.block (h2 + 1 + 1 + (G.m + G.m) + origV.length) (G.n - origV.length) *
       Assn.list (h2 + 1 + 1 + (G.m + G.m) + G.n) origE *
       Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
       Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + G.m) G.n) *
      Assn.list h3 embR *
      (Assn.list h4 L *
       Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
       Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
       Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
       Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1)) *
      Assn.block h5 (G.n + G.n) *
      (Assn.adj h6 (h6 + numC + 2) numC (pieceVerts L G.n numC) *
       (h6 + (numC + 1) ↦ start (pieceVerts L G.n numC) (numC + 1)) *
       Assn.list (h6 + numC + 2 + start (pieceVerts L G.n numC) numC) (pieceVerts L G.n numC numC)) *
      Assn.block h7 (G.m + G.m) *
      (Assn.adj h8 (h8 + numC + 2) numC (pieceEdgeIds G L numC) *
       (h8 + (numC + 1) ↦ start (pieceEdgeIds G L numC) (numC + 1)) *
       Assn.list (h8 + numC + 2 + start (pieceEdgeIds G L numC) numC) (pieceEdgeIds G L numC numC)) *
      Assn.free h9 (2 * (G.n - numC)) := by ac_rfl
  calc _ = _ := hreord
    _ ≤ Assn.block buf (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
        Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) *
        Assn.block h3 G.n *
        Assn.block h4 (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
        Assn.block h5 (G.n + G.n) *
        Assn.block h6 (numC + 1 + 1 + G.n) *
        Assn.block h7 (G.m + G.m) *
        Assn.block h8 (numC + 1 + 1 + G.m) *
        Assn.block h9 (2 * (G.n - numC)) := by gcongr
    _ = Assn.block buf (diskPiecesSpace G.n G.m) := by
        unfold diskPiecesSpace
        rw [block_merge_eq rfl, block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
        exact congrArg (Assn.block buf) (by wr_omega)

/-! ## Test-graph space constants and supplied-bag budget -/

/-- Upper bound on the edge count of `H_raw` (and hence `H_test`). -/
def diskTestCapE (mB numC omLen : ℕ) : ℕ :=
  mB + 3 * numC + 2 * omLen

/-- Offset from `buf` to the final `H_test` incidence array `hInc2` inside `diskPrepTestGraph`. -/
def diskTestInc2Off (nB mB numC omLen : ℕ) : ℕ :=
  let capE := diskTestCapE mB numC omLen
  (2 + 2 * capE) + (nB + 2 + 4 * capE) + (3 + nB + 3 * capE)

/-- Total space (in words) used by `diskPrepTestGraph` starting at `buf`. -/
def diskTestPrepSpace (nB mB numC omLen : ℕ) : ℕ :=
  diskTestInc2Off nB mB numC omLen + (nB + 2 + 4 * diskTestCapE mB numC omLen)

/-- Linear time and space constant for `diskSuppliedMain` (`diskSuppliedSpec w diskSuppliedBudget`). -/
def diskSuppliedBudget : ℕ := 250000

theorem diskSupplied_space_bound {n m nB mB numC omLen mH m0 : ℕ}
    (hnB : nB ≤ n) (hmB : mB ≤ m) (hnumC : numC ≤ n) (hom : omLen ≤ n)
    (hmH : mH ≤ mB + 3 * numC + 2 * omLen) (hm0 : m0 ≤ mH) :
    3 + diskPiecesSpace n m + diskTestPrepSpace nB mB n omLen +
      planaritySpace (nB + 1) mH + p0BufSpace nB mH +
      diskPlanScrSpace nB m0 numC mB + diskOutCap n m ≤
    diskSuppliedBudget * (n + m + 1) := by
  unfold diskPiecesSpace diskTestPrepSpace diskTestInc2Off diskTestCapE
    planaritySpace p0BufSpace diskPlanScrSpace diskStage1Space diskTablesSpace
    diskExpListsSpace diskExpMaxSpace diskOutCap diskSuppliedBudget
  dsimp only; wr_omega

theorem diskSupplied_space_gap4 {n m nB mB numC omLen mH m0 : ℕ}
    (hnB : nB ≤ n) (hmB : mB ≤ m) (hnumC : numC ≤ n) (hom : omLen ≤ n)
    (hmH : mH ≤ mB + 3 * numC + 2 * omLen) (hm0 : m0 ≤ mH) :
    4 + (3 + diskPiecesSpace n m + diskTestPrepSpace nB mB n omLen +
      planaritySpace (nB + 1) mH + p0BufSpace nB mH +
      diskPlanScrSpace nB m0 numC mB + diskOutCap n m) ≤
    diskSuppliedBudget * (n + m + 1) := by
  unfold diskPiecesSpace diskTestPrepSpace diskTestInc2Off diskTestCapE
    planaritySpace p0BufSpace diskPlanScrSpace diskStage1Space diskTablesSpace
    diskExpListsSpace diskExpMaxSpace diskOutCap diskSuppliedBudget
  dsimp only; wr_omega

theorem diskPlanScrSpace_eq (nB m0 numC mB : ℕ) :
    diskPlanScrSpace nB m0 numC mB = 15 + 19 * nB + 76 * m0 + 61 * numC + 37 * mB := by
  unfold diskPlanScrSpace diskStage1Space diskTablesSpace diskExpListsSpace diskExpMaxSpace
  ring

theorem diskTestInc2Off_eq (nB mB numC omLen : ℕ) :
    diskTestInc2Off nB mB numC omLen = 7 + 2 * nB + 9 * diskTestCapE mB numC omLen := by
  unfold diskTestInc2Off; ring

theorem diskTestPrepSpace_mono {nB mB numC n omLen : ℕ} (h : numC ≤ n) :
    diskTestPrepSpace nB mB numC omLen ≤ diskTestPrepSpace nB mB n omLen := by
  unfold diskTestPrepSpace diskTestInc2Off diskTestCapE; dsimp only; wr_omega

theorem diskSociety_encode_split (a : ℕ) (S : Society) :
    Assn.list a S.encode =
      Assn.list a S.graph.encode *
      (a + 2 + S.graph.m + S.graph.m ↦ S.sites.length) *
      Assn.list (a + 2 + S.graph.m + S.graph.m + 1) S.sites := by
  rw [Society.encode, Assn.list_append, graph_encode_length,
    encList, Assn.list_cons,
    show a + (2 + 2 * S.graph.m) = a + 2 + S.graph.m + S.graph.m by wr_omega]
  ac_rfl

theorem pieceVerts_start_le (L : List ℕ) (n numC : ℕ) :
    start (pieceVerts L n numC) numC ≤ n := by
  have hvp_keys : ∀ x ∈ vertPairs L n numC, x.1 < numC + 1 := fun x hx => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp only; split_ifs <;> wr_omega
  have h1 : start (pieceVerts L n numC) numC ≤ start (pieceVerts L n numC) (numC + 1) :=
    start_mono _ (Nat.le_succ numC)
  have h2 : start (pieceVerts L n numC) (numC + 1) = n := by
    change start (adjOf (vertPairs L n numC)) (numC + 1) = n
    rw [start_adjOf_eq hvp_keys]; simp [vertPairs]
  wr_omega

theorem pieceEdgeIds_start_le (G : Graph) (L : List ℕ) (numC : ℕ) :
    start (pieceEdgeIds G L numC) numC ≤ G.m := by
  have hep_keys : ∀ x ∈ edgePairs G L numC, x.1 < numC + 1 := fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; dsimp only [edgeOwner]; split_ifs <;> wr_omega
  have h1 : start (pieceEdgeIds G L numC) numC ≤ start (pieceEdgeIds G L numC) (numC + 1) :=
    start_mono _ (Nat.le_succ numC)
  have h2 : start (pieceEdgeIds G L numC) (numC + 1) = G.m := by
    change start (adjOf (edgePairs G L numC)) (numC + 1) = G.m
    rw [start_adjOf_eq hep_keys]; simp [edgePairs]
  wr_omega

theorem disk_merge_3_blocks {hp buf hTest p0Buf scrV a c : ℕ}
    (hb : buf = hp + 3) (h1 : hTest = buf + a) (h2 : hTest ≤ p0Buf) (h4 : scrV = p0Buf + c) :
    Assn.block buf a * Assn.block hTest (p0Buf - hTest) * Assn.block p0Buf c =
    Assn.block (hp + 3) (scrV - (hp + 3)) := by
  subst hb h1 h4
  rw [block_merge_eq rfl, block_merge_eq (by wr_omega)]
  exact congrArg (Assn.block (hp + 3)) (by wr_omega)

theorem disk_merge_4_blocks {hp buf hTest p0Buf scr outPtr a c d : ℕ}
    (hb : buf = hp + 3) (h1 : hTest = buf + a) (h2 : hTest ≤ p0Buf)
    (h4 : scr = p0Buf + c) (h5 : outPtr = scr + d) :
    Assn.block buf a * Assn.block hTest (p0Buf - hTest) * Assn.block p0Buf c * Assn.block scr d =
    Assn.block (hp + 3) (outPtr - (hp + 3)) := by
  subst hb h1 h4 h5
  rw [block_merge_eq rfl, block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
  exact congrArg (Assn.block (hp + 3)) (by wr_omega)

theorem disk_merge_test_blocks {hTest hInc2 hPl p0Buf off nB mH capE plSp : ℕ}
    (h1 : hInc2 = hTest + off) (h2 : hPl = hInc2 + (nB + 2 + 4 * capE))
    (h3 : p0Buf = hPl + plSp) (hm : mH ≤ capE) :
    Assn.block hTest off *
    Assn.block hInc2 (nB + 2 + 4 * mH) *
    Assn.block (hInc2 + nB + 2 + 4 * mH) (4 * capE - 4 * mH) *
    Assn.block hPl plSp =
    Assn.block hTest (p0Buf - hTest) := by
  subst h1 h2 h3
  rw [block_merge_eq rfl, block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
  exact congrArg (Assn.block hTest) (by wr_omega)

theorem disk_tail_free_drop {outPtr len cap rem4 r : ℕ} (hle : len ≤ cap) :
    Assn.free (outPtr + len) (cap - len) * Assn.free (outPtr + cap) (rem4 + r) ≤
    Assn.free (outPtr + len) r * Assn.gc := by
  have hcat : Assn.free (outPtr + len) (cap - len) * Assn.free (outPtr + cap) (rem4 + r) =
      Assn.free (outPtr + len) ((cap - len) + (rem4 + r)) := by
    rw [free_split (outPtr + len) (cap - len) (rem4 + r),
      show outPtr + len + (cap - len) = outPtr + cap by wr_omega]
  rw [hcat, show (cap - len) + (rem4 + r) = r + ((cap - len) + rem4) by wr_omega, free_split]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc

end MinorDecomp
