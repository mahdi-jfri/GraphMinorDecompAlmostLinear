module

public import MinorDecomp.Dyn.WramLeanInit
public import MinorDecomp.Dyn.WramLeanThreshold
public import WordRAM.Std.Adjacency

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 of `tdLeanToShallow`: `[Lean]` Call, Decoding, BFS, and Binarization (`tdLeanBinStage`)

Splits Stage 1 into two small deterministic procedures:
* `tdLeanCallDecode`: invokes `LeanContract.entry`, decodes `encLists D.bags` via `tdDecodeBags`,
  and fills `cPar, cLeft, cRight` with `mCap = 3 * K`.
* `tdLeanBfsBin`: duplicates tree edges (`tdDupEdges`), builds CSR adjacency (`adjBuild`), runs
  `bfs` from `0`, and binarizes the tree (`tdBinarizeTree`).
* `tdLeanBinStage`: composes `tdLeanCallDecode` and `tdLeanBfsBin`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp
open scoped Classical

section LeanBinStageHelpers

/-- Space (words) needed by `tdLeanCallDecode`. -/
def leanCallDecodeSpace (cV cE w : ℕ) (G : Graph) : ℕ :=
  let B := leanBudget cV cE G
  let B0 := 3 * w + 3
  B + (3 * B) * (B0 + 4) + 8

/-- Space (words) needed by `tdLeanBfsBin` for `D.k ≤ B`. -/
def leanBfsBinSpace (B : ℕ) : ℕ :=
  12 * B + 16

/-- Total bump space (words) needed by `tdLeanBinStage`. -/
def leanBinStageSpace (cV cE w : ℕ) (G : Graph) : ℕ :=
  8 + leanCallDecodeSpace cV cE w G + leanBfsBinSpace (leanBudget cV cE G)

lemma free_split_le (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  unfold Assn.free
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

lemma free_drop_tail (p s r : ℕ) :
    Assn.free p (s + r) ≤ Assn.free p r * Assn.gc := by
  rw [Nat.add_comm s r, free_split_le p r s]
  exact mul_le_mul' le_rfl (Assn.noDebt_free (p + r) s).le_gc

lemma free_le_block_lb (p n : ℕ) : Assn.free p n ≤ Assn.block p n := by
  unfold Assn.free Assn.block
  exact le_trans (by simp [List.length_replicate])
    (le_iSup (fun l : List ℕ => ⌜l.length = n⌝ * Assn.list p l) (List.replicate n 0))

lemma list_le_block_lb (p : ℕ) (xs : List ℕ) : Assn.list p xs ≤ Assn.block p xs.length := by
  unfold Assn.block
  exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = xs.length⌝ * Assn.list p l) xs)

lemma tank_zero_eq_one_lb (p : ℕ) : Assn.tank p 0 = 1 := by
  unfold Assn.tank Assn.free
  simp

lemma adj_le_block_lb (pO pA K : ℕ) (Ga : ℕ → List ℕ) :
    Assn.adj pO pA K Ga ≤ Assn.block pO (K + 1) * Assn.block pA (start Ga K) := by
  unfold Assn.adj
  exact mul_le_mul' (by simpa [length_offsets] using list_le_block_lb pO (offsets K Ga))
    (by simpa [length_targets] using list_le_block_lb pA (targets K Ga))

lemma block_one_lb (p : ℕ) : Assn.block p 1 = ⨆ v, (p ↦ v) := by
  simp only [Assn.block]; apply le_antisymm
  · rw [iSup_le_iff]; intro l; rcases l with _ | ⟨v, _ | ⟨w, tl⟩⟩
    · simp only [List.length_nil, Nat.zero_ne_one, Assn.pure_false_mul]; exact bot_le
    · simp only [List.length_cons, List.length_nil, Assn.pure_true, one_mul, Assn.list_cons,
        Assn.list_nil, mul_one]; exact le_iSup (fun v' => p ↦ v') v
    · simp only [List.length_cons, show tl.length + 1 + 1 ≠ 1 by wr_omega, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp [Assn.list]) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

lemma block_eight_split_lb (p : ℕ) :
    Assn.block p 8 =
      (⨆ v0, p ↦ v0) * (⨆ v1, p + 1 ↦ v1) * (⨆ v2, p + 2 ↦ v2) *
      (⨆ v3, p + 3 ↦ v3) * (⨆ v4, p + 4 ↦ v4) * (⨆ v5, p + 5 ↦ v5) *
      (⨆ v6, p + 6 ↦ v6) * (⨆ v7, p + 7 ↦ v7) := by
  have h8 : (8 : ℕ) = ((((((1 + 1) + 1) + 1) + 1) + 1) + 1) + 1 := rfl
  conv_lhs => rw [h8]
  simp only [Assn.block_add, block_one_lb]

lemma td_treeEdges_length {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G) :
    D.treeEdges.length = D.k - 1 := by
  have hspec := td_adjOf_dupPairs_spec hD
  wr_set Ga := adjOf (dupPairs D.treeEdges)
  have hcard : D.tree.edgeFinset.card + 1 = D.k := by
    have htr := hD.2.2.1.card_edgeFinset
    simpa [Fintype.card_fin] using htr
  have hsum_deg : ∑ u : Fin D.k, D.tree.degree u = 2 * D.tree.edgeFinset.card :=
    D.tree.sum_degrees_eq_twice_card_edges
  have hstart_sum : ∀ m, start Ga m = (Finset.range m).sum (fun u => (Ga u).length) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [start_succ, Finset.sum_range_succ, ih]
  have hdeg_eq : ∀ u : Fin D.k, (Ga u.1).length = D.tree.degree u := by
    intro u
    rw [← List.toFinset_card_of_nodup (hspec.2.2.1 u.1 u.2), SimpleGraph.degree]
    apply Finset.card_bij (fun (v : ℕ) hv => ⟨v, hspec.1 u.1 u.2 v (List.mem_toFinset.mp hv)⟩)
    · intro v hv
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((hspec.2.1 u _).mp (List.mem_toFinset.mp hv))
    · intro a _ b _ h; exact congrArg Fin.val h
    · intro v hv
      exact ⟨v.1, List.mem_toFinset.mpr ((hspec.2.1 u v).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)), rfl⟩
  have hbij : (Finset.range D.k).sum (fun u => (Ga u).length) = ∑ u : Fin D.k, (Ga u.1).length := by
    symm; apply Finset.sum_bij (fun (u : Fin D.k) _ => u.1)
    · intro u _; exact Finset.mem_range.mpr u.2
    · intro a _ b _ h; exact Fin.ext h
    · intro u hu; exact ⟨⟨u, Finset.mem_range.mp hu⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have h2 : 2 * D.treeEdges.length = 2 * D.tree.edgeFinset.card := by
    rw [← hspec.2.2.2, hstart_sum, hbij, ← hsum_deg]
    exact Finset.sum_congr rfl fun u _ => hdeg_eq u
  wr_omega

private lemma flatRow_append_left {xs ys : List ℕ} {B0 i : ℕ}
    (hlen : (i + 1) * B0 ≤ xs.length) :
    flatRow (xs ++ ys) B0 i = flatRow xs B0 i := by
  unfold flatRow
  have h1 : i * B0 ≤ xs.length := le_trans (by wr_nlinarith) hlen
  have h2 : i * B0 + B0 = (i + 1) * B0 := by ring
  rw [List.drop_append_of_le_length h1, List.take_append_of_le_length (by rw [List.length_drop]; wr_omega)]

private lemma flatRow_flatMap_encodeBagRow {bags : List (List ℕ)} {B0 : ℕ}
    (hcards : ∀ b ∈ bags, b.toFinset.card ≤ B0) {i : ℕ} (hi : i < bags.length) :
    flatRow (bags.flatMap fun b => encodeBagRow B0 b.toFinset) B0 i =
      encodeBagRow B0 (bags[i]'hi).toFinset := by
  induction bags generalizing i with
  | nil => simp at hi
  | cons b tl ih =>
    simp only [List.flatMap_cons]
    have hblen : (encodeBagRow B0 b.toFinset).length = B0 :=
      encodeBagRow_length (hcards b (by simp))
    cases i with
    | zero =>
      unfold flatRow
      rw [Nat.zero_mul, List.drop_zero, List.take_append_of_le_length (le_of_eq hblen.symm),
        List.take_of_length_le (le_of_eq hblen)]
      rfl
    | succ i =>
      unfold flatRow
      have hmul : (i + 1) * B0 = B0 + i * B0 := by ring
      rw [hmul, List.drop_append, List.drop_eq_nil_of_le (by rw [hblen]; exact Nat.le_add_right _ _),
        List.nil_append, hblen, Nat.add_sub_cancel_left]
      exact ih (fun x hx => hcards x (by simp [hx])) (by simp at hi; wr_omega)

private lemma reclaim_lean_part {hp outPtr hp1 : ℕ} {D : TreeDecomp}
    (h1 : hp + 2 ≤ outPtr) (h2 : outPtr + D.encode.length ≤ hp1) :
    (hp ↦ outPtr) * (hp + 1 ↦ D.encode.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr (encLists D.bags) *
      Assn.list (outPtr + (encLists D.bags).length) (encPairs D.treeEdges) *
      Assn.block (outPtr + D.encode.length) (hp1 - (outPtr + D.encode.length)) ≤
      Assn.block hp (hp1 - hp) := by
  have ha : (hp ↦ outPtr) * (hp + 1 ↦ D.encode.length) ≤ Assn.block hp 2 := by
    have : (hp ↦ outPtr) * (hp + 1 ↦ D.encode.length) = Assn.list hp [outPtr, D.encode.length] := by
      simp [Assn.list]
    rw [this]; exact list_le_block_lb hp [outPtr, D.encode.length]
  have hb : Assn.list outPtr (encLists D.bags) *
      Assn.list (outPtr + (encLists D.bags).length) (encPairs D.treeEdges) ≤
      Assn.block outPtr D.encode.length := by
    rw [← Assn.list_append]; exact list_le_block_lb outPtr D.encode
  have hstep : (hp ↦ outPtr) * (hp + 1 ↦ D.encode.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      (Assn.list outPtr (encLists D.bags) *
       Assn.list (outPtr + (encLists D.bags).length) (encPairs D.treeEdges)) *
      Assn.block (outPtr + D.encode.length) (hp1 - (outPtr + D.encode.length)) ≤
      Assn.block hp 2 * Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.block outPtr D.encode.length *
      Assn.block (outPtr + D.encode.length) (hp1 - (outPtr + D.encode.length)) :=
    mul_le_mul' (mul_le_mul' (mul_le_mul' ha le_rfl) hb) le_rfl
  refine le_trans (le_of_eq (by ac_rfl)) (le_trans hstep (le_of_eq ?_))
  rw [← Assn.block_add, show 2 + (outPtr - (hp + 2)) = outPtr - hp by wr_omega]
  have hout : outPtr = hp + (outPtr - hp) := by wr_omega
  conv_lhs => arg 1; arg 2; rw [hout]
  rw [← Assn.block_add]
  have hout2 : outPtr + D.encode.length = hp + (outPtr - hp + D.encode.length) := by wr_omega
  rw [hout2, ← Assn.block_add]
  congr 1; wr_omega

private lemma reclaim_bfs_part {hp2 K : ℕ} {es : List (ℕ × ℕ)} {dist : List ℕ}
    (hstart : start (adjOf (dupPairs es)) K = 2 * es.length)
    (hdist : dist.length = K) :
    Assn.list hp2 (edgeCells (dupPairs es)) *
      Assn.adj (hp2 + 4 * es.length) (hp2 + 4 * es.length + K + 1) K (adjOf (dupPairs es)) *
      Assn.list (hp2 + 4 * es.length + (K + 1 + (dupPairs es).length)) dist *
      Assn.block (hp2 + 4 * es.length + (K + 1 + (dupPairs es).length) + K) K ≤
      Assn.block hp2 ((hp2 + 4 * es.length + (K + 1 + (dupPairs es).length) + K + K) - hp2) := by
  have hdup : (dupPairs es).length = 2 * es.length := dupPairs_length es
  have h1 : Assn.list hp2 (edgeCells (dupPairs es)) ≤ Assn.block hp2 (4 * es.length) := by
    simpa [edgeCells_dupPairs_length] using list_le_block_lb hp2 (edgeCells (dupPairs es))
  have h2 : Assn.adj (hp2 + 4 * es.length) (hp2 + 4 * es.length + K + 1) K (adjOf (dupPairs es)) ≤
      Assn.block (hp2 + 4 * es.length) (K + 1) *
      Assn.block (hp2 + 4 * es.length + K + 1) (2 * es.length) := by
    simpa [hstart] using adj_le_block_lb _ _ K (adjOf (dupPairs es))
  have h3 : Assn.list (hp2 + 4 * es.length + (K + 1 + (dupPairs es).length)) dist ≤
      Assn.block (hp2 + 4 * es.length + (K + 1 + (dupPairs es).length)) K := by
    simpa [hdist] using list_le_block_lb _ dist
  have h4 : Assn.block (hp2 + 4 * es.length + (K + 1 + (dupPairs es).length) + K) K ≤
      Assn.block (hp2 + 4 * es.length + (K + 1 + (dupPairs es).length) + K) K := le_rfl
  have hstep := mul_le_mul' (mul_le_mul' (mul_le_mul' h1 h2) h3) h4
  refine le_trans hstep (le_of_eq ?_)
  rw [← mul_assoc (Assn.block hp2 _), ← Assn.block_add,
    show hp2 + 4 * es.length + K + 1 = hp2 + (4 * es.length + (K + 1)) by wr_omega,
    ← Assn.block_add,
    show hp2 + 4 * es.length + (K + 1 + (dupPairs es).length) =
      hp2 + (4 * es.length + (K + 1) + 2 * es.length) by wr_omega,
    ← Assn.block_add,
    show hp2 + (4 * es.length + (K + 1) + 2 * es.length) + K =
      hp2 + (4 * es.length + (K + 1) + 2 * es.length + K) by wr_omega,
    ← Assn.block_add]
  congr 1; wr_omega

end LeanBinStageHelpers

/-! ## Tiny Helpers: `tdWriteHdr8` and `tdInitSentinels3` -/

section LeanBinStageMicro

wram_def tdWriteHdr8 (p, v0, v1, v2, v3, v4, v5, v6, v7) {
  mem[p] := v0
  mem[p + 1] := v1
  mem[p + 2] := v2
  mem[p + 3] := v3
  mem[p + 4] := v4
  mem[p + 5] := v5
  mem[p + 6] := v6
  mem[p + 7] := v7
  return 0
}

structure WriteHdr8In where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ

def tdWriteHdr8Spec (ws : ℕ) : Spec WriteHdr8In where
  pre := fun d args =>
    ⨆ (p : ℕ),
      ⌜args = [p, d.v0, d.v1, d.v2, d.v3, d.v4, d.v5, d.v6, d.v7] ∧
        p + 8 < 2 ^ ws ∧
        d.v0 < 2 ^ ws ∧ d.v1 < 2 ^ ws ∧ d.v2 < 2 ^ ws ∧ d.v3 < 2 ^ ws ∧
        d.v4 < 2 ^ ws ∧ d.v5 < 2 ^ ws ∧ d.v6 < 2 ^ ws ∧ d.v7 < 2 ^ ws⌝ *
      Assn.block p 8
  post := fun d args ret =>
    ⨆ (p : ℕ),
      ⌜args = [p, d.v0, d.v1, d.v2, d.v3, d.v4, d.v5, d.v6, d.v7] ∧ ret = 0⌝ *
      Assn.list p [d.v0, d.v1, d.v2, d.v3, d.v4, d.v5, d.v6, d.v7]

theorem tdWriteHdr8_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some tdWriteHdr8) :
    Meets ws prog f ((tdWriteHdr8Spec ws).withCost fun _ _ => 60) := by
  sep_enter d with hp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7
  sep_words
  sep_apply block_eight_split_lb p
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show (p ↦ d.v0) * (p + 1 ↦ d.v1) * (p + 2 ↦ d.v2) * (p + 3 ↦ d.v3) *
      (p + 4 ↦ d.v4) * (p + 5 ↦ d.v5) * (p + 6 ↦ d.v6) * (p + 7 ↦ d.v7) =
      Assn.list p [d.v0, d.v1, d.v2, d.v3, d.v4, d.v5, d.v6, d.v7] by
    simp [Assn.list, mul_assoc])
  sep_step -- return 0

wram_def tdInitSentinels3 (fillP : ℕ) (pCPar, pCLeft, pCRight, mCap) {
  _f1 := fillP(pCPar, mCap, mCap)
  _f2 := fillP(pCLeft, mCap, mCap)
  _f3 := fillP(pCRight, mCap, mCap)
  return 0
}

def tdInitSentinels3Spec (ws : ℕ) : Spec ℕ where
  pre := fun mCap args =>
    ⨆ (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ),
      ⌜args = [pCPar, pCLeft, pCRight, mCap] ∧
        pCPar + mCap < 2 ^ ws ∧ pCLeft + mCap < 2 ^ ws ∧ pCRight + mCap < 2 ^ ws ∧
        mCap + 4 < 2 ^ ws⌝ *
      Assn.free pCPar mCap * Assn.free pCLeft mCap * Assn.free pCRight mCap
  post := fun mCap args ret =>
    ⨆ (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ),
      ⌜args = [pCPar, pCLeft, pCRight, mCap] ∧ ret = 0⌝ *
      Assn.list pCPar (List.replicate mCap mCap) *
      Assn.list pCLeft (List.replicate mCap mCap) *
      Assn.list pCRight (List.replicate mCap mCap)

theorem tdInitSentinels3_meets {ws : ℕ} {prog : Program} {f fillP : ℕ} {Kfill : ℕ}
    (hf : prog.procs[f]? = some (tdInitSentinels3 fillP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Kfill * (xs.length + 1))) :
    Meets ws prog f ((tdInitSentinels3Spec ws).withCost fun mCap _ => 3 * (Kfill * (mCap + 1)) + 30) := by
  sep_enter mCap with hpP hpL hpR hm
  sep_words
  sep_apply (show Assn.free pCPar mCap = Assn.list pCPar (List.replicate mCap 0) from rfl)
  sep_apply (show Assn.free pCLeft mCap = Assn.list pCLeft (List.replicate mCap 0) from rfl)
  sep_apply (show Assn.free pCRight mCap = Assn.list pCRight (List.replicate mCap 0) from rfl)
  sep_step from (List.replicate mCap 0, mCap)
  sep_step from (List.replicate mCap 0, mCap)
  sep_step from (List.replicate mCap 0, mCap)
  sep_step -- return 0

end LeanBinStageMicro

/-! ## Substage 1a: `tdLeanCallDecode` (`leanP` + `tdDecodeBags` + `tdInitSentinels3` + `tdWriteHdr8`) -/

section LeanCallDecode

wram_def tdAllocBinArrays (decBagsP initSent3P writeHdr8P : ℕ) (outPtr, K, hp1, B0, pDecHdr) {
  mCap := 3 * K
  pTopBL := hp1
  pTopBag := pTopBL + mCap
  pCPar := pTopBag + mCap * B0
  pCLeft := pCPar + mCap
  pCRight := pCLeft + mCap
  pRes2 := pCRight + mCap
  hp2 := pRes2 + 2
  pEdgesEnc := decBagsP(outPtr, pTopBL, pTopBag, B0)
  _f := initSent3P(pCPar, pCLeft, pCRight, mCap)
  _h := writeHdr8P(pDecHdr, K, pEdgesEnc, pTopBL, pTopBag, pCPar, pCLeft, pCRight, pRes2)
  return hp2
}

wram_def tdLeanCallDecode (leanP allocBinP : ℕ) (w, pG, lenG, hp, pDecHdr) {
  h := w + 2
  B0 := 3 * w + 3
  hp1 := leanP(h, pG, lenG, hp)
  outPtr := mem[hp]
  K := mem[outPtr]
  hp2 := allocBinP(outPtr, K, hp1, B0, pDecHdr)
  return hp2
}

structure LeanBinStageIn where
  w : ℕ
  G : Graph
  r : ℕ

/-- Bundled ownership for the 6 flat binarizer arrays of `st : BinTreeState` plus `pRes2`. -/
irreducible_def binArraysAssn (pTopBL pTopBag pCPar pCLeft pCRight pRes2 : ℕ) (st : BinTreeState) : Assn :=
  Assn.list pTopBL st.topBL * Assn.list pTopBag st.topBag *
  Assn.list pCPar st.cPar * Assn.list pCLeft st.cLeft * Assn.list pCRight st.cRight *
  Assn.block pRes2 2

/-- Canonical initial `BinTreeState` produced by `tdLeanCallDecode` from `D` and row stride `B0`. -/
def binInitState (D : TreeDecomp) (B0 : ℕ) : BinTreeState :=
  let mCap := 3 * D.k
  { topBL := (D.bags.map fun b => b.toFinset.card) ++ List.replicate (mCap - D.k) 0
    topBag := (D.bags.flatMap fun b => encodeBagRow B0 b.toFinset) ++ List.replicate ((mCap - D.k) * B0) 0
    cPar := List.replicate mCap mCap
    cLeft := List.replicate mCap mCap
    cRight := List.replicate mCap mCap
    nextId := D.k }

lemma binInitState_props {D : TreeDecomp} {B0 : ℕ} (hW : ∀ t : Fin D.k, (D.bag t.1).card ≤ B0) :
    let mCap := 3 * D.k
    let st0 := binInitState D B0
    st0.nextId = D.k ∧ st0.topBL.length = mCap ∧ st0.topBag.length = mCap * B0 ∧
    st0.cPar = List.replicate mCap mCap ∧ st0.cLeft = List.replicate mCap mCap ∧
    st0.cRight = List.replicate mCap mCap ∧
    (∀ u : Fin D.k, st0.topBL.getD u.1 0 = (D.bag u.1).card ∧
      flatRow st0.topBag B0 u.1 = encodeBagRow B0 (D.bag u.1)) := by
  have hbags_len : D.bags.length = D.k := rfl
  have hcards_mem : ∀ b ∈ D.bags, b.toFinset.card ≤ B0 := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hbag_eq : D.bag i = (D.bags[i]'hi).toFinset := by
      unfold TreeDecomp.bag; simp [List.getElem?_eq_getElem hi]
    rw [← hbag_eq]; exact hW ⟨i, hi⟩
  have hflat_len : (D.bags.flatMap fun b => encodeBagRow B0 b.toFinset).length = D.k * B0 := by
    rw [List.length_flatMap]
    have hmap : (D.bags.map fun b => (encodeBagRow B0 b.toFinset).length) = List.replicate D.k B0 := by
      apply List.ext_getElem
      · simp [hbags_len]
      · intro i hi1 hi2; simp only [List.getElem_map, List.getElem_replicate]
        exact encodeBagRow_length (hcards_mem _ (List.getElem_mem _))
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hmCapB : 3 * D.k * B0 = D.k * B0 + (3 * D.k - D.k) * B0 := by
    rw [← Nat.add_mul, show D.k + (3 * D.k - D.k) = 3 * D.k by wr_omega]
  refine ⟨rfl, by simp [binInitState, hbags_len]; wr_omega, ?_, rfl, rfl, rfl, fun u => ?_⟩
  · simp only [binInitState, List.length_append, hflat_len, List.length_replicate, ← hmCapB]
  · have hbag_u : D.bag u.1 = (D.bags[u.1]'u.2).toFinset := by
      unfold TreeDecomp.bag; simp [List.getElem?_eq_getElem u.2]
    constructor
    · dsimp only [binInitState]
      rw [List.getD_eq_getElem _ _ (by simp [hbags_len]; wr_omega),
        List.getElem_append_left (by simp [hbags_len, u.2]), List.getElem_map, hbag_u]
      rfl
    · dsimp only [binInitState]
      rw [flatRow_append_left (by rw [hflat_len]; exact Nat.mul_le_mul_right B0 u.2),
        flatRow_flatMap_encodeBagRow hcards_mem u.2, hbag_u]

def tdLeanCallDecodeSpec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec LeanBinStageIn where
  pre := fun d args =>
    ⨆ (pG : ℕ) (hp : ℕ) (pDecHdr : ℕ),
      ⌜args = [d.w, pG, d.G.encode.length, hp, pDecHdr] ∧
        d.G.IsSimple ∧ ¬ d.G.TreewidthGt d.w ∧
        pG + d.G.encode.length < 2 ^ ws ∧
        pDecHdr + 8 < 2 ^ ws ∧
        hp + leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G + d.r + 128 < 2 ^ ws ∧
        leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G + 3 * d.w + 128 < 2 ^ ws⌝ *
      Assn.list pG d.G.encode *
      Assn.free hp (leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G + d.r) *
      Assn.block pDecHdr 8
  post := fun d args hp2 =>
    ⨆ (pG : ℕ) (hp : ℕ) (pDecHdr : ℕ) (outPtr : ℕ) (hp1 : ℕ) (D : TreeDecomp) (st0 : BinTreeState),
      let B0 := 3 * d.w + 3
      let mCap := 3 * D.k
      let pTopBag := hp1 + mCap
      let pCPar := pTopBag + mCap * B0
      let pCLeft := pCPar + mCap
      let pCRight := pCLeft + mCap
      let pRes2 := pCRight + mCap
      ⌜args = [d.w, pG, d.G.encode.length, hp, pDecHdr] ∧
        st0 = binInitState D B0 ∧
        D.IsLean d.G (d.w + 2) ∧
        (∀ t : Fin D.k, (D.bag t.1).card ≤ B0) ∧
        D.k ≤ leanBudget (C (d.w + 2)) C' d.G ∧
        hp + 2 ≤ outPtr ∧ outPtr + D.encode.length ≤ hp1 ∧
        hp2 = pRes2 + 2 ∧ hp2 ≤ hp + leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G⌝ *
      Assn.list pG d.G.encode *
      (hp ↦ outPtr) * (hp + 1 ↦ D.encode.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr (encLists D.bags) *
      Assn.list (outPtr + (encLists D.bags).length) (encPairs D.treeEdges) *
      Assn.block (outPtr + D.encode.length) (hp1 - (outPtr + D.encode.length)) *
      binArraysAssn hp1 pTopBag pCPar pCLeft pCRight pRes2 st0 *
      Assn.free hp2 d.r *
      Assn.list pDecHdr [D.k, outPtr + (encLists D.bags).length,
        hp1, pTopBag, pCPar, pCLeft, pCRight, pRes2]

private lemma callDecode_credit {B B0 K encL Kdec Kfill : ℕ}
    (hK : K ≤ B) (henc : encL ≤ B) :
    B + Kdec * (encL * (B0 + 1) + 1) + (3 * (Kfill * (3 * K + 1)) + 30) + 60 + 140 ≤
      (1 + Kdec + 9 * Kfill + 240) * ((B + 1) * (B0 + 1)) := by
  have h1 : encL * (B0 + 1) + 1 ≤ (B + 1) * (B0 + 1) := by wr_nlinarith
  have h2 : 3 * K + 1 ≤ 3 * ((B + 1) * (B0 + 1)) := by wr_nlinarith
  have h3 : Kdec * (encL * (B0 + 1) + 1) ≤ Kdec * ((B + 1) * (B0 + 1)) := Nat.mul_le_mul_left _ h1
  have h4 : Kfill * (3 * K + 1) ≤ Kfill * (3 * ((B + 1) * (B0 + 1))) := Nat.mul_le_mul_left _ h2
  have h5 : 1 ≤ (B + 1) * (B0 + 1) := by wr_nlinarith
  have h6 : B ≤ (B + 1) * (B0 + 1) := by wr_nlinarith
  wr_linarith

private lemma callDecode_carve_free (hp1 mCap B0 K slack r : ℕ) (hK : K ≤ mCap) :
    Assn.free hp1 (mCap + (mCap * B0 + (mCap + (mCap + (mCap + (2 + (slack + r))))))) ≤
      Assn.block hp1 K * Assn.free (hp1 + K) (mCap - K) *
      Assn.block (hp1 + mCap) (K * B0) * Assn.free (hp1 + mCap + K * B0) ((mCap - K) * B0) *
      Assn.free (hp1 + mCap + mCap * B0) mCap *
      Assn.free (hp1 + mCap + mCap * B0 + mCap) mCap *
      Assn.free (hp1 + mCap + mCap * B0 + mCap + mCap) mCap *
      Assn.block (hp1 + mCap + mCap * B0 + mCap + mCap + mCap) 2 *
      Assn.free (hp1 + mCap + mCap * B0 + mCap + mCap + mCap + 2) r * Assn.gc := by
  have hmCap_split : mCap = K + (mCap - K) := by wr_omega
  have hmCapB_split : mCap * B0 = K * B0 + (mCap - K) * B0 := by
    rw [← Nat.add_mul, ← hmCap_split]
  rw [free_split_le hp1 mCap, free_split_le (hp1 + mCap) (mCap * B0),
    free_split_le (hp1 + mCap + mCap * B0) mCap,
    free_split_le (hp1 + mCap + mCap * B0 + mCap) mCap,
    free_split_le (hp1 + mCap + mCap * B0 + mCap + mCap) mCap,
    free_split_le (hp1 + mCap + mCap * B0 + mCap + mCap + mCap) 2]
  have ha : Assn.free hp1 mCap ≤ Assn.block hp1 K * Assn.free (hp1 + K) (mCap - K) := by
    conv_lhs => rw [hmCap_split]
    rw [free_split_le hp1 K (mCap - K)]
    exact mul_le_mul' (free_le_block_lb _ _) le_rfl
  have hb : Assn.free (hp1 + mCap) (mCap * B0) ≤
      Assn.block (hp1 + mCap) (K * B0) * Assn.free (hp1 + mCap + K * B0) ((mCap - K) * B0) := by
    conv_lhs => rw [hmCapB_split]
    rw [free_split_le (hp1 + mCap) (K * B0) ((mCap - K) * B0)]
    exact mul_le_mul' (free_le_block_lb _ _) le_rfl
  have hc : Assn.free (hp1 + mCap + mCap * B0 + mCap + mCap + mCap) 2 ≤
      Assn.block (hp1 + mCap + mCap * B0 + mCap + mCap + mCap) 2 := free_le_block_lb _ _
  have hd : Assn.free (hp1 + mCap + mCap * B0 + mCap + mCap + mCap + 2) (slack + r) ≤
      Assn.free (hp1 + mCap + mCap * B0 + mCap + mCap + mCap + 2) r * Assn.gc :=
    free_drop_tail _ slack r
  refine le_trans (mul_le_mul' ha (mul_le_mul' hb (mul_le_mul' le_rfl
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hc hd)))))) (le_of_eq (by ac_rfl))

private lemma assemble_binInitState (hp1 B0 : ℕ) (D : TreeDecomp)
    (hcards : ∀ b ∈ D.bags, b.toFinset.card ≤ B0) :
    let mCap := 3 * D.k
    Assn.list hp1 (D.bags.map fun b => b.toFinset.card) *
      Assn.free (hp1 + D.k) (mCap - D.k) *
      Assn.list (hp1 + mCap) (D.bags.flatMap fun b => encodeBagRow B0 b.toFinset) *
      Assn.free (hp1 + mCap + D.k * B0) ((mCap - D.k) * B0) *
      Assn.list (hp1 + mCap + mCap * B0) (List.replicate mCap mCap) *
      Assn.list (hp1 + mCap + mCap * B0 + mCap) (List.replicate mCap mCap) *
      Assn.list (hp1 + mCap + mCap * B0 + mCap + mCap) (List.replicate mCap mCap) *
      Assn.block (hp1 + mCap + mCap * B0 + mCap + mCap + mCap) 2 =
      binArraysAssn hp1 (hp1 + mCap) (hp1 + mCap + mCap * B0) (hp1 + mCap + mCap * B0 + mCap)
        (hp1 + mCap + mCap * B0 + mCap + mCap) (hp1 + mCap + mCap * B0 + mCap + mCap + mCap)
        (binInitState D B0) := by
  have hbags_len : D.bags.length = D.k := rfl
  have hflat_len : (D.bags.flatMap fun b => encodeBagRow B0 b.toFinset).length = D.k * B0 := by
    rw [List.length_flatMap]
    have hmap : (D.bags.map fun b => (encodeBagRow B0 b.toFinset).length) = List.replicate D.k B0 := by
      apply List.ext_getElem
      · simp [hbags_len]
      · intro i hi1 hi2; simp only [List.getElem_map, List.getElem_replicate]
        exact encodeBagRow_length (hcards _ (List.getElem_mem _))
    rw [hmap, List.sum_replicate, smul_eq_mul]
  dsimp only
  rw [binArraysAssn_def]
  unfold binInitState Assn.free
  dsimp only
  rw [Assn.list_append, Assn.list_append, List.length_map, hbags_len, hflat_len]
  ac_rfl

structure AllocBinIn where
  D : TreeDecomp
  B0 : ℕ
  slack : ℕ
  r : ℕ

def tdAllocBinArraysSpec (ws : ℕ) : Spec AllocBinIn where
  pre := fun d args =>
    ⨆ (outPtr : ℕ) (hp1 : ℕ) (pDecHdr : ℕ),
      let mCap := 3 * d.D.k
      let need := 4 * mCap + mCap * d.B0 + 2
      ⌜args = [outPtr, d.D.k, hp1, d.B0, pDecHdr] ∧
        (∀ t : Fin d.D.k, (d.D.bag t.1).card ≤ d.B0) ∧
        outPtr + (encLists d.D.bags).length + 16 < 2 ^ ws ∧
        pDecHdr + 8 < 2 ^ ws ∧
        hp1 + need + d.slack + d.r + 64 < 2 ^ ws ∧
        (encLists d.D.bags).length + mCap * d.B0 + mCap + d.B0 + 64 < 2 ^ ws⌝ *
      Assn.list outPtr (encLists d.D.bags) *
      Assn.free hp1 (need + d.slack + d.r) *
      Assn.block pDecHdr 8
  post := fun d args hp2 =>
    ⨆ (outPtr : ℕ) (hp1 : ℕ) (pDecHdr : ℕ),
      let mCap := 3 * d.D.k
      let pTopBag := hp1 + mCap
      let pCPar := pTopBag + mCap * d.B0
      let pCLeft := pCPar + mCap
      let pCRight := pCLeft + mCap
      let pRes2 := pCRight + mCap
      ⌜args = [outPtr, d.D.k, hp1, d.B0, pDecHdr] ∧ hp2 = pRes2 + 2⌝ *
      Assn.list outPtr (encLists d.D.bags) *
      binArraysAssn hp1 pTopBag pCPar pCLeft pCRight pRes2 (binInitState d.D d.B0) *
      Assn.free hp2 d.r *
      Assn.list pDecHdr [d.D.k, outPtr + (encLists d.D.bags).length,
        hp1, pTopBag, pCPar, pCLeft, pCRight, pRes2]

theorem tdAllocBinArrays_meets {ws : ℕ} {prog : Program}
    {f decBagsP initSent3P writeHdr8P : ℕ} {Kdec Kfill : ℕ}
    (hf : prog.procs[f]? = some (tdAllocBinArrays decBagsP initSent3P writeHdr8P))
    (hdec : Meets ws prog decBagsP ((tdDecodeBagsSpec ws).withCost fun d _ =>
      Kdec * ((encLists d.bags).length * (d.B0 + 1) + 1)))
    (hsent : Meets ws prog initSent3P ((tdInitSentinels3Spec ws).withCost fun mCap _ =>
      3 * (Kfill * (mCap + 1)) + 30))
    (hhdr : Meets ws prog writeHdr8P ((tdWriteHdr8Spec ws).withCost fun _ _ => 60)) :
    Meets ws prog f ((tdAllocBinArraysSpec ws).withCost fun d _ =>
      Kdec * ((encLists d.D.bags).length * (d.B0 + 1) + 1) +
        3 * (Kfill * (3 * d.D.k + 1)) + 200) := by
  sep_enter d with hbags_le hout_ws hpDec_ws hhp1_ws hsp_ws
  sep_words
  wr_set mCap := 3 * d.D.k
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hDB_le : d.D.k * d.B0 ≤ mCap * d.B0 := Nat.mul_le_mul_right d.B0 (by wr_omega)
  have hDB_le' : d.D.bags.length * d.B0 ≤ mCap * d.B0 := hDB_le
  have h_all_ws : hp1 + mCap + mCap * d.B0 + mCap + mCap + mCap + 2 + d.slack + d.r + 64 < 2 ^ ws := by
    wr_omega
  have h_all_ws' : hp1 + 3 * d.D.k + 3 * d.D.k * d.B0 + 3 * d.D.k + 3 * d.D.k + 3 * d.D.k + 2 + d.slack + d.r + 64 < 2 ^ ws :=
    h_all_ws
  have h_sp_ws' : (encLists d.D.bags).length + mCap * d.B0 + mCap + d.B0 + 64 < 2 ^ ws := hsp_ws
  sep_step -- mCap := 3 * K
  try subst hmCap_1
  sep_step -- pTopBL := hp1
  sep_step -- pTopBag := pTopBL + mCap
  try subst hpTopBag
  sep_step -- pCPar := pTopBag + mCap * B0
  try subst hpCPar
  sep_step -- pCLeft := pCPar + mCap
  try subst hpCLeft
  sep_step -- pCRight := pCLeft + mCap
  try subst hpCRight
  sep_step -- pRes2 := pCRight + mCap
  try subst hpRes2
  sep_step -- hp2 := pRes2 + 2
  try subst hhp2
  have hcarve : 4 * mCap + mCap * d.B0 + 2 + d.slack + d.r =
      mCap + (mCap * d.B0 + (mCap + (mCap + (mCap + (2 + (d.slack + d.r)))))) := by wr_omega
  rw [hcarve]
  sep_apply callDecode_carve_free hp1 mCap d.B0 d.D.k d.slack d.r (by wr_omega)
  have hcards_mem : ∀ b ∈ d.D.bags, b.toFinset.card ≤ d.B0 := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hbag_eq : d.D.bag i = (d.D.bags[i]'hi).toFinset := by
      unfold TreeDecomp.bag; simp [List.getElem?_eq_getElem hi]
    rw [← hbag_eq]; exact hbags_le ⟨i, hi⟩
  have hbags_len : d.D.bags.length = d.D.k := rfl
  have hdec_ws : (encLists d.D.bags).length + d.D.bags.length * d.B0 + d.D.bags.length + d.B0 + 64 < 2 ^ ws := by
    wr_omega
  sep_apply (show Assn.block hp1 d.D.k = Assn.block hp1 d.D.bags.length from rfl)
  sep_apply (show Assn.block (hp1 + mCap) (d.D.k * d.B0) = Assn.block (hp1 + 3 * d.D.k) (d.D.bags.length * d.B0) from rfl)
  sep_step from (⟨d.D.bags, d.B0⟩ : DecodeBagsIn)
  subst hpEdgesEnc
  sep_step from mCap
  sep_step from (⟨d.D.k, outPtr + (encLists d.D.bags).length, hp1, hp1 + mCap,
    hp1 + mCap + mCap * d.B0, hp1 + mCap + mCap * d.B0 + mCap,
    hp1 + mCap + mCap * d.B0 + mCap + mCap, hp1 + mCap + mCap * d.B0 + mCap + mCap + mCap⟩ : WriteHdr8In)
  sep_apply assemble_binInitState hp1 d.B0 d.D hcards_mem
  sep_step -- return hp2

theorem tdLeanCallDecode_meets {ws : ℕ} {prog : Program}
    {f leanP allocBinP : ℕ} {C : ℕ → ℕ} {C' Kdec Kfill : ℕ}
    (hf : prog.procs[f]? = some (tdLeanCallDecode leanP allocBinP))
    (hlean : Meets ws prog leanP (leanSpec ws C C'))
    (halloc : Meets ws prog allocBinP ((tdAllocBinArraysSpec ws).withCost fun d _ =>
      Kdec * ((encLists d.D.bags).length * (d.B0 + 1) + 1) +
        3 * (Kfill * (3 * d.D.k + 1)) + 200)) :
    Meets ws prog f ((tdLeanCallDecodeSpec ws C C').withCost fun d _ =>
      (1 + Kdec + 9 * Kfill + 260) * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))) := by
  sep_enter d with hsimp htw hpG hpDec hhp hsp_ws
  sep_words
  wr_set B := leanBudget (C (d.w + 2)) C' d.G
  wr_set B0 := 3 * d.w + 3
  have hsp_eq : leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G = B + (3 * B) * (B0 + 4) + 8 := rfl
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h3B_exp : (3 * B) * (B0 + 4) = (3 * B) * B0 + 12 * B := by ring
  sep_step -- h := w + 2
  try subst hh
  sep_step -- B0 := 3 * w + 3
  try subst hB0_1
  have hvalid : d.G.IsValid := hsimp.1
  have hfree1 : leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G + d.r =
      B + ((3 * B) * (B0 + 4) + 8 + d.r) := by wr_omega
  rw [hfree1]
  sep_step from (d.w + 2, d.G, (3 * B) * (B0 + 4) + 8 + d.r)
  have hDlean : D.IsLean d.G (d.w + 2) := by assumption
  have hbags_le : ∀ t : Fin D.k, (D.bag t.1).card ≤ B0 := (leanTD_to_shallow_binary hDlean htw).1
  have hDenc_pos : 0 < D.encode.length := by unfold TreeDecomp.encode encLists; simp
  have hDenc_le : D.encode.length ≤ B := by wr_omega
  have hK_le_B : D.k ≤ B := le_trans (treeDecomp_k_le_encode_length D) hDenc_le
  have hDenc_split : D.encode = encLists D.bags ++ encPairs D.treeEdges := rfl
  have hencL_le : (encLists D.bags).length ≤ D.encode.length := by
    rw [hDenc_split, List.length_append]; wr_omega
  have hDenc_head : ∀ h, D.encode[0]'h = D.k := fun _ => rfl
  sep_step -- outPtr := mem[hp]
  sep_step -- K := mem[outPtr]
  rw [hDenc_head] at hK; subst hK
  sep_apply (show Assn.list outPtr D.encode =
      Assn.list outPtr (encLists D.bags) *
      Assn.list (outPtr + (encLists D.bags).length) (encPairs D.treeEdges) by
    rw [hDenc_split, Assn.list_append])
  wr_set mCap := 3 * D.k
  have hmCap_B : mCap * B0 ≤ (3 * B) * B0 := Nat.mul_le_mul_right B0 (by wr_omega)
  have hmCap_B' : 3 * D.k * (3 * d.w + 3) ≤ (3 * B) * B0 := hmCap_B
  wr_set slack := (3 * B) * (B0 + 4) + 8 - (4 * mCap + mCap * B0 + 2)
  have hneed_eq : (3 * B) * (B0 + 4) + 8 + d.r = (4 * mCap + mCap * B0 + 2) + slack + d.r := by wr_omega
  have halloc_ws1 : hp1 + (4 * mCap + mCap * B0 + 2) + slack + d.r + 64 < 2 ^ ws := by wr_omega
  have halloc_ws2 : (encLists D.bags).length + mCap * B0 + mCap + B0 + 64 < 2 ^ ws := by wr_omega
  rw [hneed_eq]
  sep_step from (⟨D, B0, slack, d.r⟩ : AllocBinIn)
  have hhp2_le : hp2 ≤ hp + leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G := by
    dsimp only [mCap] at hmCap_B; wr_omega
  sep_step -- return hp2
  have hcred : B + Kdec * ((encLists D.bags).length * (B0 + 1) + 1) + 3 * (Kfill * (3 * D.k + 1)) + 200 + 50 ≤
      (1 + Kdec + 9 * Kfill + 260) * ((B + 1) * (3 * d.w + 4)) := by
    have h1 := callDecode_credit (B := B) (B0 := B0) (K := D.k) (encL := (encLists D.bags).length)
      (Kdec := Kdec) (Kfill := Kfill) hK_le_B (by wr_omega)
    have hpos : 20 ≤ 20 * ((B + 1) * (3 * d.w + 4)) := Nat.le_mul_of_pos_right 20 (Nat.mul_pos (by wr_omega) (by wr_omega))
    have hdist : (1 + Kdec + 9 * Kfill + 260) * ((B + 1) * (3 * d.w + 4)) =
        (1 + Kdec + 9 * Kfill + 240) * ((B + 1) * (3 * d.w + 4)) + 20 * ((B + 1) * (3 * d.w + 4)) := by ring
    have hB01 : B0 + 1 = 3 * d.w + 4 := by wr_omega
    rw [hB01] at h1 ⊢
    wr_omega
  have hZ : ((B + (Kdec * ((encLists D.bags).length * (B0 + 1) + 1) + 3 * (Kfill * (3 * D.k + 1)) + 200) + 50 : ℕ) : ℤ) ≤
      (((1 + Kdec + 9 * Kfill + 260) * ((B + 1) * (3 * d.w + 4)) : ℕ) : ℤ) := by
    exact_mod_cast (by wr_omega : B + (Kdec * ((encLists D.bags).length * (B0 + 1) + 1) +
      3 * (Kfill * (3 * D.k + 1)) + 200) + 50 ≤ (1 + Kdec + 9 * Kfill + 260) * ((B + 1) * (3 * d.w + 4)))
  dsimp only [B, B0] at hZ ⊢; push_cast at hZ ⊢
  rw [show (3 * (d.w : ℤ) + 3 + 1) = 3 * (d.w : ℤ) + 4 by ring] at hZ ⊢
  wr_linarith

end LeanCallDecode

/-! ## Substage 1b: `tdLeanBfsBin` (`tdDupEdges` + `adjBuild` + `bfs` + `tdBinarizeTree`) -/

section LeanBfsBin

wram_def tdLeanBfsBin (dupEdgesP adjBuildP bfsP binTreeP writeHdr8P : ℕ) (B0, pDecHdr, hp2, pMid) {
  K := mem[pDecHdr]
  pEdgesEnc := mem[pDecHdr + 1]
  pTopBL := mem[pDecHdr + 2]
  pTopBag := mem[pDecHdr + 3]
  pCPar := mem[pDecHdr + 4]
  pCLeft := mem[pDecHdr + 5]
  pCRight := mem[pDecHdr + 6]
  pRes2 := mem[pDecHdr + 7]
  mCap := 3 * K
  mTree := mem[pEdgesEnc]
  pDup := hp2
  hp3 := pDup + 4 * mTree
  mDir := dupEdgesP(pEdgesEnc, pDup)
  pOff := hp3
  pAdj := hp3 + K + 1
  hp4 := adjBuildP(pDup, K, mDir, hp3)
  pDist := hp4
  hp5 := bfsP(pOff, pAdj, K, 0, hp4)
  mBin := binTreeP(K, pOff, pAdj, pDist, pTopBL, pTopBag, pCPar, pCLeft, pCRight, mCap, B0, pRes2)
  _h := writeHdr8P(pMid, K, mBin, pTopBL, pTopBag, pCPar, pCLeft, pCRight, pRes2)
  return hp5
}

structure LeanBfsBinIn where
  G : Graph
  D : TreeDecomp
  st0 : BinTreeState
  B : ℕ
  B0 : ℕ
  r : ℕ
  pEdgesEnc : ℕ
  pTopBL : ℕ
  pTopBag : ℕ
  pCPar : ℕ
  pCLeft : ℕ
  pCRight : ℕ
  pRes2 : ℕ

def tdLeanBfsBinSpec (ws : ℕ) : Spec LeanBfsBinIn where
  pre := fun d args =>
    ⨆ (pDecHdr : ℕ) (hp2 : ℕ) (pMid : ℕ),
      let mCap := 3 * d.D.k
      ⌜args = [d.B0, pDecHdr, hp2, pMid] ∧
        d.D.IsTreeDecomposition d.G ∧
        d.D.k ≤ d.B ∧
        d.st0.nextId = d.D.k ∧ d.st0.topBL.length = mCap ∧ d.st0.topBag.length = mCap * d.B0 ∧
        d.st0.cPar.length = mCap ∧ d.st0.cLeft.length = mCap ∧ d.st0.cRight.length = mCap ∧
        pDecHdr + 8 < 2 ^ ws ∧ pMid + 8 < 2 ^ ws ∧
        d.pEdgesEnc + 1 + 2 * d.D.treeEdges.length < 2 ^ ws ∧
        d.pTopBL + mCap < 2 ^ ws ∧ d.pTopBag + mCap * d.B0 < 2 ^ ws ∧
        d.pCPar + mCap < 2 ^ ws ∧ d.pCLeft + mCap < 2 ^ ws ∧ d.pCRight + mCap < 2 ^ ws ∧
        d.pRes2 + 2 < 2 ^ ws ∧
        hp2 + leanBfsBinSpace d.B + d.r + 128 < 2 ^ ws ∧
        leanBfsBinSpace d.B + mCap * d.B0 + mCap + d.B0 + 128 < 2 ^ ws⌝ *
      Assn.list d.pEdgesEnc (encPairs d.D.treeEdges) *
      binArraysAssn d.pTopBL d.pTopBag d.pCPar d.pCLeft d.pCRight d.pRes2 d.st0 *
      Assn.free hp2 (leanBfsBinSpace d.B + d.r) *
      Assn.list pDecHdr [d.D.k, d.pEdgesEnc, d.pTopBL, d.pTopBag, d.pCPar, d.pCLeft, d.pCRight, d.pRes2] *
      Assn.block pMid 8
  post := fun d args hp5 =>
    ⨆ (pDecHdr : ℕ) (hp2 : ℕ) (pMid : ℕ) (dist : List ℕ) (stF : BinTreeState),
      let mCap := 3 * d.D.k
      let Ga := adjOf (dupPairs d.D.treeEdges)
      ⌜args = [d.B0, pDecHdr, hp2, pMid] ∧
        stF = binTreeModel Ga dist mCap d.B0 d.st0 d.D.k ∧
        BfsDist d.D.k Ga 0 dist ∧
        hp2 ≤ hp5 ∧ hp5 ≤ hp2 + leanBfsBinSpace d.B⌝ *
      Assn.list d.pEdgesEnc (encPairs d.D.treeEdges) *
      binArraysAssn d.pTopBL d.pTopBag d.pCPar d.pCLeft d.pCRight d.pRes2 stF *
      Assn.block hp2 (hp5 - hp2) *
      Assn.free hp5 d.r *
      Assn.list pDecHdr [d.D.k, d.pEdgesEnc, d.pTopBL, d.pTopBag, d.pCPar, d.pCLeft, d.pCRight, d.pRes2] *
      Assn.list pMid [d.D.k, stF.nextId, d.pTopBL, d.pTopBag, d.pCPar, d.pCLeft, d.pCRight, d.pRes2]

private lemma bfsBin_credit {B B0 K E Kdup Kadj Kbfs Kbin : ℕ}
    (hK : K ≤ B) (hE : E ≤ K) :
    (K + 1 + 2 * E + 2 * K) + Kdup * (E + 1) + Kadj * (K + 2 * E + 1) +
      Kbfs * (K + 2 * E + 1) + Kbin * (2 * E * (B0 + 1) + K + 1) + 60 + 180 ≤
      (Kdup + 3 * Kadj + 3 * Kbfs + 3 * Kbin + 250) * ((B + 1) * (B0 + 1)) := by
  have h0 : 1 ≤ (B + 1) * (B0 + 1) := by wr_nlinarith
  have h1 : K + 1 + 2 * E + 2 * K ≤ 5 * ((B + 1) * (B0 + 1)) := by wr_nlinarith
  have h2 : Kdup * (E + 1) ≤ Kdup * ((B + 1) * (B0 + 1)) :=
    Nat.mul_le_mul_left _ (by wr_nlinarith)
  have h3 : Kadj * (K + 2 * E + 1) ≤ Kadj * (3 * ((B + 1) * (B0 + 1))) :=
    Nat.mul_le_mul_left _ (by wr_nlinarith)
  have h4 : Kbfs * (K + 2 * E + 1) ≤ Kbfs * (3 * ((B + 1) * (B0 + 1))) :=
    Nat.mul_le_mul_left _ (by wr_nlinarith)
  have h5 : Kbin * (2 * E * (B0 + 1) + K + 1) ≤ Kbin * (3 * ((B + 1) * (B0 + 1))) :=
    Nat.mul_le_mul_left _ (by wr_nlinarith)
  wr_linarith

private lemma binTreeModel_nextId_le_lb (Ga : ℕ → List ℕ) (dist : List ℕ) (mCap B0 : ℕ)
    (st0 : BinTreeState) (t : ℕ) :
    (binTreeModel Ga dist mCap B0 st0 t).nextId ≤ st0.nextId + start Ga t := by
  have hfold : ∀ u k rem cur st,
      (binNodeFold Ga dist u mCap B0 k rem cur st).2.2.nextId ≤ st.nextId + k := by
    intro u k; induction k with
    | zero => intro _ _ _; simp [binNodeFold]
    | succ k ih =>
      intro rem cur st
      simp only [binNodeFold]
      generalize hres : binNodeFold Ga dist u mCap B0 k rem cur st = p
      have h1 : p.2.2.nextId ≤ st.nextId + k := by rw [← hres]; exact ih rem cur st
      rcases p with ⟨rem1, cur1, st1⟩
      dsimp only at h1 ⊢
      split_ifs
      · unfold binAttachOne; split_ifs <;> dsimp only <;> wr_omega
      · dsimp only; wr_omega
  induction t with
  | zero => simp [binTreeModel, start]
  | succ t ih =>
    simp only [binTreeModel, binNodeModel, start_succ]
    exact le_trans (hfold t (Ga t).length _ t (binTreeModel Ga dist mCap B0 st0 t)) (by wr_omega)

theorem tdLeanBfsBin_meets {ws : ℕ} {prog : Program}
    {f dupEdgesP adjBuildP bfsP binTreeP writeHdr8P : ℕ} {Kdup Kadj Kbfs Kbin : ℕ}
    (hf : prog.procs[f]? = some (tdLeanBfsBin dupEdgesP adjBuildP bfsP binTreeP writeHdr8P))
    (hdup : Meets ws prog dupEdgesP ((tdDupEdgesSpec ws).withCost fun es _ => Kdup * (es.length + 1)))
    (hadj : Meets ws prog adjBuildP ((adjBuildSpec ws).withCost fun x _ => Kadj * (x.1 + x.2.1.length + 1)))
    (hbfs : Meets ws prog bfsP ((bfsSpec ws).withCost fun x _ => Kbfs * (x.1 + start x.2.1 x.1 + 1)))
    (hbin : Meets ws prog binTreeP ((tdBinarizeTreeSpec ws).withCost fun d _ =>
      Kbin * (start d.G d.K * (d.B0 + 1) + d.K + 1)))
    (hhdr : Meets ws prog writeHdr8P ((tdWriteHdr8Spec ws).withCost fun _ _ => 60)) :
    Meets ws prog f ((tdLeanBfsBinSpec ws).withCost fun d _ =>
      (Kdup + 3 * Kadj + 3 * Kbfs + 3 * Kbin + 250) * ((d.B + 1) * (d.B0 + 1))) := by
  sep_enter d with hD hK_le hnext0 hbl0 hbag0 hp0 hl0 hr0 hpDec hpMid hpE
    hpBL hpBag hpP hpL hpR hpRes hhp2 hsp_ws
  sep_words
  have hK_pos : 1 ≤ d.D.k := by
    obtain ⟨t⟩ := hD.2.2.1.1.nonempty; exact Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
  have hE_len : d.D.treeEdges.length = d.D.k - 1 := td_treeEdges_length hD
  have hspec := td_adjOf_dupPairs_spec hD
  wr_set Ga := adjOf (dupPairs d.D.treeEdges)
  have hstart_eq : start Ga d.D.k = 2 * d.D.treeEdges.length := hspec.2.2.2
  have hdup_len : (dupPairs d.D.treeEdges).length = 2 * d.D.treeEdges.length := dupPairs_length _
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hsp_lb : leanBfsBinSpace d.B = 12 * d.B + 16 := rfl
  have hencP_pos : 0 < (encPairs d.D.treeEdges).length := by unfold encPairs; simp
  have hencP_head : ∀ h, (encPairs d.D.treeEdges)[0]'h = d.D.treeEdges.length := fun _ => rfl
  -- Read 8-word header from `pDecHdr`:
  sep_step; simp only [List.getElem_cons_zero] at hK; subst hK
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpEdgesEnc; subst hpEdgesEnc
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpTopBL; subst hpTopBL
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpTopBag; subst hpTopBag
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpCPar; subst hpCPar
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpCLeft; subst hpCLeft
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpCRight; subst hpCRight
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpRes2; subst hpRes2
  wr_set mCap := 3 * d.D.k
  sep_step -- mCap := 3 * K
  try subst hmCap_1
  sep_step -- mTree := mem[pEdgesEnc]
  rw [hencP_head] at hmTree; subst hmTree
  sep_step -- pDup := hp2
  sep_step -- hp3 := pDup + 4 * mTree
  wr_set tankN := d.D.k + 1 + (dupPairs d.D.treeEdges).length + (d.D.k + d.D.k)
  wr_set slack := leanBfsBinSpace d.B - (4 * d.D.treeEdges.length + tankN)
  have hcarve : leanBfsBinSpace d.B + d.r =
      4 * d.D.treeEdges.length + (tankN + (slack + d.r)) := by
    dsimp only [tankN, slack]; rw [hsp_lb, hdup_len]; wr_omega
  rw [hcarve]
  sep_apply free_split_le hp2 (4 * d.D.treeEdges.length) _
  sep_apply free_split_le (hp2 + 4 * d.D.treeEdges.length) tankN _
  sep_apply free_le_block_lb hp2 (4 * d.D.treeEdges.length)
  sep_step from d.D.treeEdges
  subst hmDir
  sep_step -- pOff := hp3
  sep_step -- pAdj := hp3 + K + 1
  have hdup_tail : ∀ e ∈ dupPairs d.D.treeEdges, e.1 < d.D.k := fun e he => by
    unfold dupPairs at he
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨p, hp_e, rfl | rfl⟩
    · exact (hD.1 p hp_e).1
    · exact (hD.1 p hp_e).2.1
  sep_apply (show Assn.free (hp2 + 4 * d.D.treeEdges.length) tankN =
      Assn.tank (hp2 + 4 * d.D.treeEdges.length) tankN * $ (-(tankN : ℤ)) by
    unfold Assn.tank; rw [mul_assoc, ← Assn.credits_add]; simp)
  sep_step from (d.D.k, dupPairs d.D.treeEdges, d.D.k + d.D.k)
  subst hhp4
  sep_step -- pDist := hp4
  try subst hpDist
  have hGa_lt : ∀ u < d.D.k, ∀ v ∈ Ga u, v < d.D.k := hspec.1
  sep_step from (d.D.k, Ga, 0, 0)
  subst hhp5
  sep_apply tank_zero_eq_one_lb (hp2 + 4 * d.D.treeEdges.length + (d.D.k + 1 + (dupPairs d.D.treeEdges).length) + (d.D.k + d.D.k))
  sep_apply (show Assn.dists (hp2 + 4 * d.D.treeEdges.length + (d.D.k + 1 + (dupPairs d.D.treeEdges).length)) d.D.k Ga 0 =
      ⨆ dist : List ℕ, ⌜BfsDist d.D.k Ga 0 dist⌝ *
        Assn.list (hp2 + 4 * d.D.treeEdges.length + (d.D.k + 1 + (dupPairs d.D.treeEdges).length)) dist from rfl)
  have hbfs_dist : BfsDist d.D.k Ga 0 dist := by assumption
  have hdist_len : dist.length = d.D.k := hbfs_dist.1
  sep_apply (binArraysAssn_def d.pTopBL d.pTopBag d.pCPar d.pCLeft d.pCRight d.pRes2 d.st0)
  sep_step from (⟨d.D.k, Ga, dist, mCap, d.B0, d.st0⟩ : BinTreeIn)
  subst hmBin
  wr_set stF := binTreeModel Ga dist mCap d.B0 d.st0 d.D.k
  have hstF_next_lt : stF.nextId < 2 ^ ws := by
    have hle : stF.nextId ≤ d.st0.nextId + start Ga d.D.k := binTreeModel_nextId_le_lb Ga dist mCap d.B0 d.st0 d.D.k
    wr_omega
  sep_step from (⟨d.D.k, stF.nextId, d.pTopBL, d.pTopBag, d.pCPar, d.pCLeft, d.pCRight, d.pRes2⟩ : WriteHdr8In)
  sep_apply (binArraysAssn_def d.pTopBL d.pTopBag d.pCPar d.pCLeft d.pCRight d.pRes2 stF).symm
  sep_apply reclaim_bfs_part (hp2 := hp2) (K := d.D.k) (es := d.D.treeEdges) (dist := dist) hstart_eq hbfs_dist.1
  wr_set hp5v := hp2 + 4 * d.D.treeEdges.length + (d.D.k + 1 + (dupPairs d.D.treeEdges).length) + d.D.k + d.D.k
  sep_apply (show Assn.free (hp2 + 4 * d.D.treeEdges.length + tankN) (slack + d.r) =
      Assn.free hp5v (slack + d.r) by congr 1; wr_omega)
  sep_apply free_drop_tail hp5v slack d.r
  sep_step -- return hp5
  have hcred := bfsBin_credit (B := d.B) (B0 := d.B0) (K := d.D.k) (E := d.D.treeEdges.length)
    (Kdup := Kdup) (Kadj := Kadj) (Kbfs := Kbfs) (Kbin := Kbin) hK_le (by wr_omega)
  have hZ : (((d.D.k + 1 + 2 * d.D.treeEdges.length + 2 * d.D.k) + Kdup * (d.D.treeEdges.length + 1) +
      Kadj * (d.D.k + 2 * d.D.treeEdges.length + 1) + Kbfs * (d.D.k + 2 * d.D.treeEdges.length + 1) +
      Kbin * (2 * d.D.treeEdges.length * (d.B0 + 1) + d.D.k + 1) + 60 + 180 : ℕ) : ℤ) ≤
      (((Kdup + 3 * Kadj + 3 * Kbfs + 3 * Kbin + 250) * ((d.B + 1) * (d.B0 + 1)) : ℕ) : ℤ) := by
    exact_mod_cast hcred
  have htank : tankN = d.D.k + 1 + 2 * d.D.treeEdges.length + (d.D.k + d.D.k) := by
    dsimp only [tankN]; rw [hdup_len]
  rw [hdup_len, hstart_eq] at *
  try rw [htank]
  push_cast at hZ ⊢; wr_linarith

end LeanBfsBin

/-! ## Composed Stage 1: `tdLeanBinStage` (`tdLeanCallDecode` + `tdLeanBfsBin`) -/

section LeanBinStageComposed

wram_def tdLeanBinStage (callDecP bfsBinP : ℕ) (w, pG, lenG, hp, pMid) {
  pDecHdr := hp
  hp0 := hp + 8
  hp2 := callDecP(w, pG, lenG, hp0, pDecHdr)
  B0 := 3 * w + 3
  hp5 := bfsBinP(B0, pDecHdr, hp2, pMid)
  return hp5
}

def tdLeanBinStageSpec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec LeanBinStageIn where
  pre := fun d args =>
    ⨆ (pG : ℕ) (hp : ℕ) (pMid : ℕ),
      ⌜args = [d.w, pG, d.G.encode.length, hp, pMid] ∧
        d.G.IsSimple ∧ ¬ d.G.TreewidthGt d.w ∧
        pG + d.G.encode.length < 2 ^ ws ∧
        pMid + 8 < 2 ^ ws ∧
        hp + leanBinStageSpace (C (d.w + 2)) C' d.w d.G + d.r + 256 < 2 ^ ws ∧
        leanBinStageSpace (C (d.w + 2)) C' d.w d.G + 3 * d.w + 256 < 2 ^ ws⌝ *
      Assn.list pG d.G.encode *
      Assn.free hp (leanBinStageSpace (C (d.w + 2)) C' d.w d.G + d.r) *
      Assn.block pMid 8
  post := fun d args hp5 =>
    ⨆ (pG : ℕ) (hp : ℕ) (pMid : ℕ) (hp1 : ℕ) (K : ℕ) (D : TreeDecomp) (dist : List ℕ) (stF : BinTreeState),
      let B0 := 3 * d.w + 3
      let mCap := 3 * K
      let pTopBag := hp1 + mCap
      let pCPar := pTopBag + mCap * B0
      let pCLeft := pCPar + mCap
      let pCRight := pCLeft + mCap
      let pRes2 := pCRight + mCap
      let Ga := adjOf (dupPairs D.treeEdges)
      ⌜args = [d.w, pG, d.G.encode.length, hp, pMid] ∧
        K = D.k ∧
        stF = binTreeModel Ga dist (3 * D.k) B0 (binInitState D B0) D.k ∧
        D.IsLean d.G (d.w + 2) ∧
        (∀ t : Fin D.k, (D.bag t.1).card ≤ B0) ∧
        D.k ≤ leanBudget (C (d.w + 2)) C' d.G ∧
        BfsDist D.k Ga 0 dist ∧
        hp + 8 ≤ hp1 ∧ pRes2 + 2 ≤ hp5 ∧
        hp5 ≤ hp + leanBinStageSpace (C (d.w + 2)) C' d.w d.G⌝ *
      Assn.list pG d.G.encode *
      Assn.block hp (hp1 - hp) *
      binArraysAssn hp1 pTopBag pCPar pCLeft pCRight pRes2 stF *
      Assn.block (pRes2 + 2) (hp5 - (pRes2 + 2)) *
      Assn.free hp5 d.r *
      Assn.list pMid [K, stF.nextId, hp1, pTopBag, pCPar, pCLeft, pCRight, pRes2]

theorem tdLeanBinStage_meets {ws : ℕ} {prog : Program} {f callDecP bfsBinP : ℕ}
    {C : ℕ → ℕ} {C' K1 K2 : ℕ}
    (hf : prog.procs[f]? = some (tdLeanBinStage callDecP bfsBinP))
    (h1 : Meets ws prog callDecP ((tdLeanCallDecodeSpec ws C C').withCost fun d _ =>
      K1 * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))))
    (h2 : Meets ws prog bfsBinP ((tdLeanBfsBinSpec ws).withCost fun d _ =>
      K2 * ((d.B + 1) * (d.B0 + 1)))) :
    Meets ws prog f ((tdLeanBinStageSpec ws C C').withCost fun d _ =>
      (K1 + K2 + 60) * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))) := by
  sep_enter d with hsimp htw hpG hpMid hhp hsp_ws
  sep_words
  wr_set B := leanBudget (C (d.w + 2)) C' d.G
  wr_set B0 := 3 * d.w + 3
  have hsp_def : leanBinStageSpace (C (d.w + 2)) C' d.w d.G =
      8 + leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G + leanBfsBinSpace B := rfl
  have hcd_def : leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G = B + (3 * B) * (B0 + 4) + 8 := rfl
  have hbb_def : leanBfsBinSpace B = 12 * B + 16 := rfl
  have h3B_exp : (3 * B) * (B0 + 4) = (3 * B) * B0 + 12 * B := by ring
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- pDecHdr := hp
  sep_step -- hp0 := hp + 8
  have hcarve : leanBinStageSpace (C (d.w + 2)) C' d.w d.G + d.r =
      8 + (leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G + (leanBfsBinSpace B + d.r)) := by wr_omega
  rw [hcarve]
  sep_apply free_split_le hp 8 _
  sep_apply free_le_block_lb hp 8
  sep_step from (⟨d.w, d.G, leanBfsBinSpace B + d.r⟩ : LeanBinStageIn)
  have hst0_eq : st0 = binInitState D B0 := by assumption
  have hDlean : D.IsLean d.G (d.w + 2) := by assumption
  have hD : D.IsTreeDecomposition d.G := hDlean.1
  have hbags_le : ∀ t : Fin D.k, (D.bag t.1).card ≤ B0 := by assumption
  have hst0_props := binInitState_props hbags_le
  rw [← hst0_eq] at hst0_props
  rcases hst0_props with ⟨hnext0, hbl0, hbag0, hp0_eq, hl0_eq, hr0_eq, _⟩
  have hp0 : st0.cPar.length = 3 * D.k := by rw [hp0_eq, List.length_replicate]
  have hl0 : st0.cLeft.length = 3 * D.k := by rw [hl0_eq, List.length_replicate]
  have hr0 : st0.cRight.length = 3 * D.k := by rw [hr0_eq, List.length_replicate]
  have hmCapB : 3 * D.k * B0 ≤ (3 * B) * B0 := Nat.mul_le_mul_right B0 (by wr_omega)
  have hmCapB' : 3 * D.k * (3 * d.w + 3) ≤ (3 * B) * B0 := hmCapB
  have hhp2_eq : hp2 = hp1 + 3 * D.k + 3 * D.k * B0 + 3 * D.k + 3 * D.k + 3 * D.k + 2 := by assumption
  have hhp2_le : hp2 ≤ hp + 8 + leanCallDecodeSpace (C (d.w + 2)) C' d.w d.G := by wr_omega
  have h_pTopBL_lt : hp1 + 3 * D.k < 2 ^ ws := by wr_omega
  have h_pTopBag_lt : hp1 + 3 * D.k + 3 * D.k * B0 < 2 ^ ws := by wr_omega
  have h_pCPar_lt : hp1 + 3 * D.k + 3 * D.k * B0 + 3 * D.k < 2 ^ ws := by wr_omega
  have h_pCLeft_lt : hp1 + 3 * D.k + 3 * D.k * B0 + 3 * D.k + 3 * D.k < 2 ^ ws := by wr_omega
  have h_pCRight_lt : hp1 + 3 * D.k + 3 * D.k * B0 + 3 * D.k + 3 * D.k + 3 * D.k < 2 ^ ws := by wr_omega
  have h_pRes2_lt : hp1 + 3 * D.k + 3 * D.k * B0 + 3 * D.k + 3 * D.k + 3 * D.k + 2 < 2 ^ ws := by wr_omega
  have h_bfs_sp_lt : leanBfsBinSpace B + 3 * D.k * B0 + 3 * D.k + B0 + 128 < 2 ^ ws := by wr_omega
  sep_step -- B0 := 3 * w + 3
  try subst hB0_1
  have hDenc_edges : outPtr + (encLists D.bags).length + 1 + 2 * D.treeEdges.length ≤ outPtr + D.encode.length := by
    have h1 : D.encode = encLists D.bags ++ encPairs D.treeEdges := rfl
    have h2 : (encPairs D.treeEdges).length = 1 + 2 * D.treeEdges.length := by
      unfold encPairs; simp only [List.length_cons]
      have : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
        intro ps; induction ps with | nil => simp | cons p tl ih => simp [ih]; wr_omega
      rw [this]; wr_omega
    rw [h1, List.length_append, h2]; wr_omega
  wr_set mCap := 3 * D.k
  sep_step from (⟨d.G, D, st0, B, B0, d.r, outPtr + (encLists D.bags).length,
    hp1, hp1 + mCap, hp1 + mCap + mCap * B0, hp1 + mCap + mCap * B0 + mCap,
    hp1 + mCap + mCap * B0 + mCap + mCap, hp1 + mCap + mCap * B0 + mCap + mCap + mCap⟩ : LeanBfsBinIn)
  -- Reclaim `pDecHdr` + `[hp + 8, hp1)` into `Assn.block hp (hp1 - hp)`:
  sep_apply (show Assn.list hp [D.k, outPtr + (encLists D.bags).length,
      hp1, hp1 + mCap, hp1 + mCap + mCap * B0, hp1 + mCap + mCap * B0 + mCap,
      hp1 + mCap + mCap * B0 + mCap + mCap, hp1 + mCap + mCap * B0 + mCap + mCap + mCap] ≤
      Assn.block hp 8 from list_le_block_lb hp _)
  sep_apply reclaim_lean_part (hp := hp + 8) (outPtr := outPtr) (hp1 := hp1) (D := D) (by wr_omega) (by wr_omega)
  sep_apply (show Assn.block hp 8 * Assn.block (hp + 8) (hp1 - (hp + 8)) = Assn.block hp (hp1 - hp) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  have hstF_bin : stF = binTreeModel (adjOf (dupPairs D.treeEdges)) dist (3 * D.k) B0 (binInitState D B0) D.k := by
    rwa [← hst0_eq]
  sep_step -- return hp5
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup_of_le pG (le_iSup_of_le hp (le_iSup_of_le pMid (le_iSup_of_le hp1
      (le_iSup_of_le D.k (le_iSup_of_le D (le_iSup_of_le dist (le_iSup_of_le stF le_rfl)))))))) le_rfl)
  have hpure : [d.w, pG, d.G.encode.length, hp, pMid] = [d.w, pG, d.G.encode.length, hp, pMid] ∧
      D.k = D.k ∧
      stF = binTreeModel (adjOf (dupPairs D.treeEdges)) dist (3 * D.k) B0 (binInitState D B0) D.k ∧
      D.IsLean d.G (d.w + 2) ∧ (∀ t : Fin D.k, (D.bag t.1).card ≤ B0) ∧
      D.k ≤ B ∧ BfsDist D.k (adjOf (dupPairs D.treeEdges)) 0 dist ∧
      hp + 8 ≤ hp1 ∧ hp1 + 3 * D.k + 3 * D.k * B0 + 3 * D.k + 3 * D.k + 3 * D.k + 2 ≤ hp5 ∧
      hp5 ≤ hp + leanBinStageSpace (C (d.w + 2)) C' d.w d.G :=
    ⟨rfl, rfl, hstF_bin, hDlean, hbags_le, by assumption, by assumption, by wr_omega,
      by dsimp only [mCap] at hhp2_eq; wr_omega, by wr_omega⟩
  rw [eq_true hpure, Assn.pure_true, one_mul]
  have hcr : (0 : ℤ) ≤
      ↑((K1 + K2 + 60) * ((B + 1) * (3 * d.w + 4))) - 8 -
      ↑(K1 * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))) - 14 -
      ↑(K2 * ((B + 1) * (B0 + 1))) - 8 := by
    have hB01 : B0 + 1 = 3 * d.w + 4 := by wr_omega
    have hsum : K1 * ((B + 1) * (3 * d.w + 4)) + K2 * ((B + 1) * (B0 + 1)) + 60 ≤
        (K1 + K2 + 60) * ((B + 1) * (3 * d.w + 4)) := by
      rw [hB01]
      have h60 : 60 ≤ 60 * ((B + 1) * (3 * d.w + 4)) :=
        Nat.le_mul_of_pos_right 60 (Nat.mul_pos (by wr_omega) (by wr_omega))
      have hdist : (K1 + K2 + 60) * ((B + 1) * (3 * d.w + 4)) =
          K1 * ((B + 1) * (3 * d.w + 4)) + K2 * ((B + 1) * (3 * d.w + 4)) + 60 * ((B + 1) * (3 * d.w + 4)) := by ring
      wr_omega
    have hZ : ((K1 * ((B + 1) * (3 * d.w + 4)) + K2 * ((B + 1) * (B0 + 1)) + 60 : ℕ) : ℤ) ≤
        (((K1 + K2 + 60) * ((B + 1) * (3 * d.w + 4)) : ℕ) : ℤ) := by exact_mod_cast hsum
    dsimp only [B, B0] at hZ ⊢; push_cast at hZ ⊢
    rw [show (3 * (d.w : ℤ) + 3 + 1) = 3 * (d.w : ℤ) + 4 by ring] at hZ ⊢
    wr_linarith
  refine le_trans (le_of_eq (by rw [hhp2_eq]; simp only [List.prod_cons, List.prod_nil, mul_one, mCap]; ac_rfl))
    (Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc hcr))

end LeanBinStageComposed

end MinorDecomp.Dyn
