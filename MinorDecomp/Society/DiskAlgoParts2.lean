module

public import MinorDecomp.Society.DiskAlgoParts1
public import MinorDecomp.Planarity.Spec
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (A vortex-free disk test) — Word-RAM subroutines, part 2

This file implements and verifies the auxiliary test-graph emitter, `Planarity` wrapper, and
hub-filtered `PosRot` extraction subroutines for Lemma 8.3 (`lem:r5s-rural`)
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*:

1. `emitDiskTestRaw`: emits the encoded raw auxiliary multigraph `(diskTestRawGraph ...).encode`
   from `C_B.encode`, component-terminal adjacency arrays `(no, nl)`, `embR`, and `Ω`.
2. `filterRotEdges` and `filterRotLists`: extract the hub-deleted spherical rotation system
   `P_0 = R.toPosRot.filterEdges nB id id kept eIdx` from `Planarity.rotSystem hPl R` into a
   caller-owned buffer disjoint from `hPl`.
3. `buildNextPrevOrig`: builds the flat lookup arrays `nextDart`, `prevDart`, and `origin` of any
   valid `PosRot` in linear time (reused for both `P_0` and `P_fin`).
4. `planarityAndFilter`: invokes `Planarity.planarityEntry` on `H_test`, runs `filterRotEdges`,
   `filterRotLists`, and `buildNextPrevOrig` on a planar return, drops `rotSystem hPl R` into
   `Assn.gc`, and applies `tri_recover_block` so that `Assn.block hPl (planaritySpace ...)` is
   recovered cleanly in both branches.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open MinorDecomp.Planarity

namespace MinorDecomp

/-! ## Section 1: Raw test-graph emitter `emitDiskTestRaw` -/

/-- Emit `(diskTestRawGraph C_B numC N embR Ω).encode` into `dst`, using `copyP`, `compP`
(`emitCompPortPairs`), and `rimP` (`emitRimAndSpokes`). Returns the end pointer
`dst + 2 + 2 * H_raw.m`. -/
wram_def emitDiskTestRaw (copyP compP rimP : ℕ) (cPtr, no, nl, numC, embR, omPtr, omLen, dst) {
  nB := mem[cPtr]
  mB := mem[cPtr + 1]
  x := copyP(cPtr + 2, dst + 2, mB + mB)
  cntC := compP(no, nl, numC, embR, dst + 2 + mB + mB)
  pEnd := rimP(omPtr, omLen, embR, nB, dst + 2 + mB + mB + cntC + cntC)
  mem[dst] := nB + 1
  mem[dst + 1] := mB + cntC + omLen + omLen
  return pEnd
}

/-- Capacity (in words) needed at `dst` for `emitDiskTestRaw`. -/
def diskTestRawCap (mB numC omLen : ℕ) : ℕ :=
  2 + 2 * mB + 6 * numC + 4 * omLen

def emitDiskTestRawSpec (w : ℕ) : Spec (Graph × ℕ × (ℕ → List ℕ) × List ℕ × List ℕ) where
  pre := fun (C_B, numC, N, embR, Ω) args =>
    ⨆ (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (omPtr : ℕ) (dst : ℕ),
    ⌜args = [cPtr, no, nl, numC, er, omPtr, Ω.length, dst] ∧
      (∀ c < numC, (N c).length ≤ 3 ∧ ∀ x ∈ N c, x < embR.length) ∧
      (∀ v ∈ Ω, v < embR.length) ∧
      cPtr + 2 + 2 * C_B.m < 2 ^ w ∧
      dst + diskTestRawCap C_B.m numC Ω.length < 2 ^ w ∧
      C_B.n + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list cPtr C_B.encode * Assn.adj no nl numC N * Assn.list er embR * Assn.list omPtr Ω *
    Assn.free dst (diskTestRawCap C_B.m numC Ω.length)
  post := fun (C_B, numC, N, embR, Ω) args v =>
    ⨆ (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (omPtr : ℕ) (dst : ℕ),
    let H_raw := diskTestRawGraph C_B numC N embR Ω
    ⌜args = [cPtr, no, nl, numC, er, omPtr, Ω.length, dst] ∧
      v = dst + H_raw.encode.length ∧ H_raw.encode.length ≤ diskTestRawCap C_B.m numC Ω.length⌝ *
    Assn.list cPtr C_B.encode * Assn.adj no nl numC N * Assn.list er embR * Assn.list omPtr Ω *
    Assn.list dst H_raw.encode *
    Assn.free v (diskTestRawCap C_B.m numC Ω.length - H_raw.encode.length)

private lemma free_split_add2 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  change Assn.list a (List.replicate (m + n) 0) =
    Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate n 0)
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

theorem emitDiskTestRaw_meets {w : ℕ} {p : Program} {f copyP compP rimP : ℕ}
    (hproc : p.procs[f]? = some (emitDiskTestRaw copyP compP rimP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hcomp : Meets w p compP ((emitCompPortPairsSpec w).withCost fun x _ => 180 * x.1 + 30))
    (hrim : Meets w p rimP ((emitRimAndSpokesSpec w).withCost fun x _ => 90 * x.1.length + 35)) :
    Meets w p f ((emitDiskTestRawSpec w).withCost fun x _ =>
      40 * x.1.m + 200 * x.2.1 + 100 * x.2.2.2.2.length + 180) := by
  sep_enter ⟨C_B, numC, N, embR, Ω⟩ with hN hΩ hcPtr hdst hnB1 hw3
  have hcap_def : diskTestRawCap C_B.m numC Ω.length =
      2 + (C_B.m + C_B.m) + (3 * numC + 3 * numC) + 4 * Ω.length := by
    unfold diskTestRawCap; wr_omega
  have hc_split : Assn.list cPtr C_B.encode =
      (cPtr ↦ C_B.n) * (cPtr + 1 ↦ C_B.m) * Assn.list (cPtr + 2) (edgeCells C_B.edges) := by
    rw [Wram.list_encode_eq cPtr C_B, show cPtr + 1 + 1 = cPtr + 2 by wr_omega]
  sep_apply hc_split
  have hdst_split : Assn.free dst (diskTestRawCap C_B.m numC Ω.length) =
      (dst ↦ 0) * (dst + 1 ↦ 0) *
      Assn.list (dst + 2) (List.replicate (C_B.m + C_B.m) 0) *
      Assn.free (dst + 2 + C_B.m + C_B.m) (3 * numC + 3 * numC) *
      Assn.free (dst + 2 + C_B.m + C_B.m + (3 * numC + 3 * numC)) (4 * Ω.length) := by
    rw [hcap_def, free_split_add2, free_split_add2, free_split_add2]
    have h2 : Assn.free dst 2 = (dst ↦ 0) * (dst + 1 ↦ 0) := by
      change Assn.list dst [0, 0] = _; simp [Assn.list_cons, Assn.list_nil]
    rw [h2]
    have ha1 : dst + (2 + (C_B.m + C_B.m)) = dst + 2 + C_B.m + C_B.m := by wr_omega
    have ha2 : dst + (2 + (C_B.m + C_B.m) + (3 * numC + 3 * numC)) =
        dst + 2 + C_B.m + C_B.m + (3 * numC + 3 * numC) := by wr_omega
    rw [ha1, ha2]; rfl
  sep_apply hdst_split
  sep_step -- nB
  sep_step -- mB
  have hlen_cb : (edgeCells C_B.edges).length = C_B.m + C_B.m := by rw [length_edgeCells]; rfl
  sep_step from (edgeCells C_B.edges, List.replicate (C_B.m + C_B.m) 0) -- copyP
  sep_step from (numC, N, embR, 3 * numC) -- compP
  have hcle := compPortEdgesPrefix_length_le N embR numC
  let esC := compPortEdgesPrefix N embR numC
  have hesC_eq : (compPortEdgesPrefix N embR numC).length = esC.length := rfl
  have hesC_le : esC.length ≤ 3 * numC := hcle
  have hpad_split : Assn.list (dst + 2 + C_B.m + C_B.m) (Wram.padList (3 * numC + 3 * numC) (edgeCells esC)) *
      Assn.free (dst + 2 + C_B.m + C_B.m + (3 * numC + 3 * numC)) (4 * Ω.length) =
      Assn.list (dst + 2 + C_B.m + C_B.m) (edgeCells esC) *
      Assn.free (dst + 2 + C_B.m + C_B.m + esC.length + esC.length) (4 * Ω.length) *
      Assn.free (dst + 2 + C_B.m + C_B.m + esC.length + esC.length + 4 * Ω.length)
        (3 * numC + 3 * numC - (esC.length + esC.length)) := by
    rw [Wram.padList, Assn.list_append, length_edgeCells]
    change Assn.list _ (edgeCells esC) *
      Assn.free (dst + 2 + C_B.m + C_B.m + (esC.length + esC.length))
        (3 * numC + 3 * numC - (esC.length + esC.length)) *
      Assn.free (dst + 2 + C_B.m + C_B.m + (3 * numC + 3 * numC)) (4 * Ω.length) = _
    have h1 : dst + 2 + C_B.m + C_B.m + (esC.length + esC.length) +
        (3 * numC + 3 * numC - (esC.length + esC.length)) =
        dst + 2 + C_B.m + C_B.m + (3 * numC + 3 * numC) := by wr_omega
    rw [mul_assoc, ← h1, ← free_split_add2, Nat.add_comm _ (4 * Ω.length), free_split_add2]
    have h2 : dst + 2 + C_B.m + C_B.m + (esC.length + esC.length) =
        dst + 2 + C_B.m + C_B.m + esC.length + esC.length := by wr_omega
    rw [h2, mul_assoc]
  subst hcntC
  sep_apply hpad_split
  sep_step from (Ω, embR, C_B.n) -- rimP
  sep_step -- mem[dst] := nB + 1
  sep_step -- mem[dst + 1] := ...
  let H_raw := diskTestRawGraph C_B numC N embR Ω
  have hHm : H_raw.m = C_B.m + esC.length + Ω.length + Ω.length := by
    simp only [H_raw, diskTestRawGraph, Graph.m, List.length_append, esC, length_rimAndSpokeEdgesPrefix]
    wr_omega
  have hHenc_len : H_raw.encode.length = 2 + 2 * C_B.m + 2 * esC.length + 4 * Ω.length := by
    rw [graph_encode_length, hHm]; wr_omega
  have hHenc_merge :
      (dst ↦ C_B.n + 1) * (dst + 1 ↦ C_B.m + esC.length + Ω.length + Ω.length) *
      Assn.list (dst + 2) (edgeCells C_B.edges) *
      Assn.list (dst + 2 + C_B.m + C_B.m) (edgeCells esC) *
      Assn.list (dst + 2 + C_B.m + C_B.m + esC.length + esC.length)
        (edgeCells (rimAndSpokeEdgesPrefix Ω embR C_B.n Ω.length)) =
      Assn.list dst H_raw.encode := by
    rw [Wram.list_encode_eq dst H_raw]
    have hHn : H_raw.n = C_B.n + 1 := rfl
    have hec : edgeCells H_raw.edges =
        edgeCells C_B.edges ++ edgeCells esC ++
          edgeCells (rimAndSpokeEdgesPrefix Ω embR C_B.n Ω.length) := by
      simp [H_raw, diskTestRawGraph, esC, edgeCells, List.flatMap_append]
    rw [hHn, hHm, hec, Assn.list_append, Assn.list_append, List.length_append,
      length_edgeCells, length_edgeCells]
    change _ = (dst ↦ C_B.n + 1) * (dst + 1 ↦ C_B.m + esC.length + Ω.length + Ω.length) *
      (Assn.list (dst + 1 + 1) (edgeCells C_B.edges) *
       Assn.list (dst + 1 + 1 + (C_B.m + C_B.m)) (edgeCells esC) *
       Assn.list (dst + 1 + 1 + (C_B.m + C_B.m + (esC.length + esC.length)))
         (edgeCells (rimAndSpokeEdgesPrefix Ω embR C_B.n Ω.length)))
    have ha0 : dst + 1 + 1 = dst + 2 := by wr_omega
    have ha1 : dst + 2 + (C_B.m + C_B.m) = dst + 2 + C_B.m + C_B.m := by wr_omega
    have ha2 : dst + 2 + (C_B.m + C_B.m + (esC.length + esC.length)) =
        dst + 2 + C_B.m + C_B.m + esC.length + esC.length := by wr_omega
    rw [ha0, ha1, ha2]; ac_rfl
  sep_apply hc_split.symm
  sep_apply hHenc_merge
  have hrem_eq : 3 * numC + 3 * numC - (esC.length + esC.length) =
      diskTestRawCap C_B.m numC Ω.length - H_raw.encode.length := by
    rw [hcap_def, hHenc_len]; wr_omega
  have hpEnd_eq : dst + 2 + C_B.m + C_B.m + esC.length + esC.length + 4 * Ω.length =
      dst + H_raw.encode.length := by rw [hHenc_len]; wr_omega
  have hH_eq : (diskTestRawGraph C_B numC N embR Ω).encode.length = H_raw.encode.length := rfl
  rw [hrem_eq, hpEnd_eq]
  sep_run

/-! ## Section 2: Filtering `Planarity.RotationSystem` to `P_0` -/

/-- Edges `e < lim` of `R` whose endpoints both lie in `0 .. nB - 1`. -/
def keptEdgesPrefix (ends : List (ℕ × ℕ)) (nB lim : ℕ) : List ℕ :=
  (List.range lim).filter fun e => decide ((ends.getD e (0, 0)).1 < nB ∧ (ends.getD e (0, 0)).2 < nB)

/-- Filtered edge endpoints `(u, v)` for `keptEdgesPrefix ends nB lim`. -/
def keptEndsPrefix (ends : List (ℕ × ℕ)) (nB lim : ℕ) : List (ℕ × ℕ) :=
  (keptEdgesPrefix ends nB lim).map fun e => ends.getD e (0, 0)

/-- `1`-based edge index map of length `m'` populated for edges `0 .. lim - 1`. -/
def eIdxArrPrefix (ends : List (ℕ × ℕ)) (nB m' : ℕ) : ℕ → List ℕ
  | 0 => List.replicate m' 0
  | e + 1 =>
    let prev := eIdxArrPrefix ends nB m' e
    let p := ends.getD e (0, 0)
    if p.1 < nB ∧ p.2 < nB then
      prev.set e ((keptEdgesPrefix ends nB e).length + 1)
    else prev

theorem length_eIdxArrPrefix (ends : List (ℕ × ℕ)) (nB m' lim : ℕ) :
    (eIdxArrPrefix ends nB m' lim).length = m' := by
  induction lim with
  | zero => simp [eIdxArrPrefix]
  | succ e ih =>
    unfold eIdxArrPrefix
    dsimp only
    split_ifs <;> simp [ih]

theorem keptEdgesPrefix_succ (ends : List (ℕ × ℕ)) (nB e : ℕ) :
    keptEdgesPrefix ends nB (e + 1) =
      keptEdgesPrefix ends nB e ++
        if (ends.getD e (0, 0)).1 < nB ∧ (ends.getD e (0, 0)).2 < nB then [e] else [] := by
  unfold keptEdgesPrefix
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h1 : (ends.getD e (0, 0)).1 < nB ∧ (ends.getD e (0, 0)).2 < nB
  · rw [ite_pos' h1, decide_eq_true h1]; simp
  · rw [ite_neg' h1, decide_eq_false h1]; simp

theorem eIdxArrPrefix_succ (ends : List (ℕ × ℕ)) (nB m' e : ℕ) :
    eIdxArrPrefix ends nB m' (e + 1) =
      if (ends.getD e (0, 0)).1 < nB ∧ (ends.getD e (0, 0)).2 < nB then
        (eIdxArrPrefix ends nB m' e).set e ((keptEdgesPrefix ends nB e).length + 1)
      else eIdxArrPrefix ends nB m' e := rfl

theorem keptEdgesPrefix_nodup (ends : List (ℕ × ℕ)) (nB lim : ℕ) :
    (keptEdgesPrefix ends nB lim).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem mem_keptEdgesPrefix_iff {ends : List (ℕ × ℕ)} {nB lim e : ℕ} :
    e ∈ keptEdgesPrefix ends nB lim ↔
      e < lim ∧ (ends.getD e (0, 0)).1 < nB ∧ (ends.getD e (0, 0)).2 < nB := by
  simp [keptEdgesPrefix]

theorem length_keptEdgesPrefix_le (ends : List (ℕ × ℕ)) (nB lim : ℕ) :
    (keptEdgesPrefix ends nB lim).length ≤ lim := by
  have := List.length_filter_le (fun e => decide ((ends.getD e (0, 0)).1 < nB ∧ (ends.getD e (0, 0)).2 < nB))
    (List.range lim)
  simpa [keptEdgesPrefix] using this

theorem eIdxArrPrefix_getD {ends : List (ℕ × ℕ)} {nB m' lim e : ℕ} (hlim : lim ≤ m') :
    let arr := eIdxArrPrefix ends nB m' lim
    (arr.getD e 0 = 0 ↔ e ∉ keptEdgesPrefix ends nB lim) ∧
    ∀ j, arr.getD e 0 = j + 1 ↔ ∃ hj : j < (keptEdgesPrefix ends nB lim).length,
      (keptEdgesPrefix ends nB lim)[j]'hj = e := by
  induction lim generalizing e with
  | zero =>
    simp [eIdxArrPrefix, keptEdgesPrefix]
  | succ k ih =>
    have hk : k ≤ m' := by wr_omega
    have hlen_prev : (eIdxArrPrefix ends nB m' k).length = m' := length_eIdxArrPrefix ends nB m' k
    unfold eIdxArrPrefix
    dsimp only
    rw [keptEdgesPrefix_succ]
    split_ifs with hcond
    · by_cases hek : e = k
      · subst hek
        have hget : ((eIdxArrPrefix ends nB m' e).set e ((keptEdgesPrefix ends nB e).length + 1)).getD e 0 =
            (keptEdgesPrefix ends nB e).length + 1 := by
          rw [List.getD_eq_getElem _ _ (by simp [hlen_prev]; wr_omega), List.getElem_set_self]
        rw [hget]
        constructor
        · constructor
          · intro h; wr_omega
          · intro h; exfalso; exact h (by simp)
        · intro j
          constructor
          · intro hj
            have hje : j = (keptEdgesPrefix ends nB e).length := by wr_omega
            subst hje
            refine ⟨by simp, ?_⟩
            rw [List.getElem_append_right (le_refl _)]
            simp
          · rintro ⟨hj, hval⟩
            by_cases hlt : j < (keptEdgesPrefix ends nB e).length
            · rw [List.getElem_append_left hlt] at hval
              have hmem : (keptEdgesPrefix ends nB e)[j]'hlt ∈ keptEdgesPrefix ends nB e :=
                List.getElem_mem hlt
              rw [hval] at hmem
              have := mem_keptEdgesPrefix_iff.mp hmem; wr_omega
            · have : j = (keptEdgesPrefix ends nB e).length := by simp at hj; wr_omega
              wr_omega
      · have hget : ((eIdxArrPrefix ends nB m' k).set k ((keptEdgesPrefix ends nB k).length + 1)).getD e 0 =
            (eIdxArrPrefix ends nB m' k).getD e 0 := by
          by_cases hem : e < m'
          · rw [List.getD_eq_getElem _ _ (by simp [hlen_prev]; exact hem),
              List.getD_eq_getElem _ _ (by rw [hlen_prev]; exact hem),
              List.getElem_set_ne (Ne.symm hek)]
          · rw [List.getD_eq_default _ _ (by simp [hlen_prev]; wr_omega),
              List.getD_eq_default _ _ (by rw [hlen_prev]; wr_omega)]
        rw [hget]
        obtain ⟨ih0, ihs⟩ := ih hk (e := e)
        constructor
        · rw [ih0]; simp [hek]
        · intro j
          rw [ihs j]
          constructor
          · rintro ⟨hj, hval⟩
            exact ⟨by simp; wr_omega, by rw [List.getElem_append_left hj]; exact hval⟩
          · rintro ⟨hj, hval⟩
            by_cases hlt : j < (keptEdgesPrefix ends nB k).length
            · exact ⟨hlt, by rw [List.getElem_append_left hlt] at hval; exact hval⟩
            · have : j = (keptEdgesPrefix ends nB k).length := by simp at hj; wr_omega
              subst this
              rw [List.getElem_append_right (le_refl _)] at hval
              simp at hval; exact absurd hval.symm hek
    · simp only [List.append_nil]
      exact ih hk

/-- Option-valued edge re-indexer decoded from `eIdxArrPrefix ends nB m' mH`. -/
def eIdxFun (ends : List (ℕ × ℕ)) (nB m' mH : ℕ) (e : ℕ) : Option ℕ :=
  let v := (eIdxArrPrefix ends nB m' mH).getD e 0
  if 0 < v then some (v - 1) else none

theorem eIdxFun_some_iff {ends : List (ℕ × ℕ)} {nB m' mH : ℕ} (h : mH ≤ m') (e j : ℕ) :
    eIdxFun ends nB m' mH e = some j ↔
      ∃ hj : j < (keptEdgesPrefix ends nB mH).length, (keptEdgesPrefix ends nB mH)[j]'hj = e := by
  unfold eIdxFun
  dsimp only
  have ⟨h0, hs⟩ := eIdxArrPrefix_getD (ends := ends) (nB := nB) (m' := m') (e := e) h
  constructor
  · intro heq
    split_ifs at heq with hpos
    · injection heq with hv
      exact (hs j).mp (by wr_omega)
  · intro hex
    have hv := (hs j).mpr hex
    rw [hv]; simp

/-- Scan the first `mH` edges of `R` at `pEnds`, writing kept endpoints (both `< nB`) into
`p0Ends` and 1-based new edge indices into `eIdx[0 .. m' - 1]`. Returns `m0 = kept.length`. -/
wram_def filterRotEdges (pEnds, mH, nB, p0Ends, eIdx) {
  m0 := 0
  for e in 0 .. mH {
    u := mem[pEnds + e + e]
    v := mem[pEnds + e + e + 1]
    if u < nB {
      if v < nB {
        mem[p0Ends + m0 + m0] := u
        mem[p0Ends + m0 + m0 + 1] := v
        m0 := m0 + 1
        mem[eIdx + e] := m0
      } else { skip }
    } else { skip }
    u := 0; v := 0
  }
  return m0
}

def filterRotEdgesSpec (w : ℕ) : Spec (List (ℕ × ℕ) × ℕ × ℕ) where
  pre := fun (ends, mH, nB) args => ⨆ (pEnds : ℕ) (p0Ends : ℕ) (eIdx : ℕ),
    ⌜args = [pEnds, mH, nB, p0Ends, eIdx] ∧ mH ≤ ends.length ∧
      pEnds + 2 * ends.length ≤ 2 ^ w ∧
      p0Ends + 2 * mH < 2 ^ w ∧ eIdx + ends.length < 2 ^ w ∧
      mH + 1 < 2 ^ w ∧ nB < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list pEnds (edgeCells ends) * Assn.free p0Ends (mH + mH) * Assn.free eIdx ends.length
  post := fun (ends, mH, nB) args v => ⨆ (pEnds : ℕ) (p0Ends : ℕ) (eIdx : ℕ),
    ⌜args = [pEnds, mH, nB, p0Ends, eIdx] ∧ v = (keptEdgesPrefix ends nB mH).length⌝ *
    Assn.list pEnds (edgeCells ends) *
    Assn.list p0Ends (Wram.padList (mH + mH) (edgeCells (keptEndsPrefix ends nB mH))) *
    Assn.list eIdx (eIdxArrPrefix ends nB ends.length mH)

private lemma edgeCells_getElem_even {es : List (ℕ × ℕ)} {e : ℕ} (he : e < es.length) :
    (edgeCells es)[e + e]'(by rw [length_edgeCells]; wr_omega) = (es.getD e (0, 0)).1 := by
  induction es generalizing e with
  | nil => simp at he
  | cons p tl ih =>
    cases e with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using he
      have h1 : (edgeCells (p :: tl))[k + 1 + (k + 1)]'(by rw [length_edgeCells]; simp; wr_omega) =
          (edgeCells tl)[k + k]'(by rw [length_edgeCells]; wr_omega) := by
        simp [edgeCells, show k + 1 + (k + 1) = k + k + 2 by wr_omega]
      rw [h1, ih hk]; simp

private lemma edgeCells_getElem_odd {es : List (ℕ × ℕ)} {e : ℕ} (he : e < es.length) :
    (edgeCells es)[e + e + 1]'(by rw [length_edgeCells]; wr_omega) = (es.getD e (0, 0)).2 := by
  induction es generalizing e with
  | nil => simp at he
  | cons p tl ih =>
    cases e with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using he
      have h1 : (edgeCells (p :: tl))[k + 1 + (k + 1) + 1]'(by rw [length_edgeCells]; simp; wr_omega) =
          (edgeCells tl)[k + k + 1]'(by rw [length_edgeCells]; wr_omega) := by
        simp [edgeCells, show k + 1 + (k + 1) + 1 = k + k + 1 + 2 by wr_omega]
      rw [h1, ih hk]; simp

private lemma padList_set_kept {cap : ℕ} {es : List (ℕ × ℕ)} (h : es.length + 1 ≤ cap) (a b : ℕ) :
    ((Wram.padList (cap + cap) (edgeCells es)).set (es.length + es.length) a).set
      (es.length + es.length + 1) b =
    Wram.padList (cap + cap) (edgeCells (es ++ [(a, b)])) := by
  apply List.ext_getElem
  · rw [List.length_set, List.length_set, Wram.length_padList (by rw [length_edgeCells]; wr_omega),
      Wram.length_padList (by rw [length_edgeCells, List.length_append]; simp; wr_omega)]
  · intro i hi1 hi2
    have hlen_ec : (edgeCells es).length = es.length + es.length := length_edgeCells es
    have hlen_new : (edgeCells (es ++ [(a, b)])).length = es.length + es.length + 2 := by
      rw [length_edgeCells, List.length_append]; simp; wr_omega
    have hlen_p : (Wram.padList (cap + cap) (edgeCells es)).length = cap + cap :=
      Wram.length_padList (by wr_omega)
    have hcat : edgeCells (es ++ [(a, b)]) = edgeCells es ++ [a, b] := by
      simp [edgeCells, List.flatMap_append]
    by_cases h1 : i = es.length + es.length + 1
    · subst h1
      rw [List.getElem_set_self]
      simp only [Wram.padList]
      rw [List.getElem_append_left (by wr_omega)]
      simp [hcat, hlen_ec]
    · rw [List.getElem_set_ne (Ne.symm h1)]
      by_cases h0 : i = es.length + es.length
      · subst h0
        rw [List.getElem_set_self]
        simp only [Wram.padList]
        rw [List.getElem_append_left (by wr_omega)]
        simp [hcat, hlen_ec]
      · rw [List.getElem_set_ne (Ne.symm h0)]
        by_cases hlt : i < es.length + es.length
        · simp only [Wram.padList]
          rw [List.getElem_append_left (by wr_omega), List.getElem_append_left (by wr_omega)]
          simp only [hcat]; rw [List.getElem_append_left (by wr_omega)]
        · simp only [Wram.padList]
          rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega)]
          simp

theorem filterRotEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some filterRotEdges) :
    Meets w p f ((filterRotEdgesSpec w).withCost fun x _ => 95 * x.2.1 + 35) := by
  sep_enter ⟨ends, mH, nB⟩ with hmH hpE hp0E heIdx hmH1 hnB hw1
  have hlen_ec : (edgeCells ends).length = ends.length + ends.length := length_edgeCells ends
  sep_apply (show Assn.free p0Ends (mH + mH) =
      Assn.list p0Ends (Wram.padList (mH + mH) (edgeCells (keptEndsPrefix ends nB 0))) by
    simp [Assn.free, Wram.padList, keptEndsPrefix, keptEdgesPrefix, edgeCells])
  sep_apply (show Assn.free eIdx ends.length = Assn.list eIdx (eIdxArrPrefix ends nB ends.length 0) from rfl)
  sep_step -- m0 := 0
  sep_for fun e =>
    ⟨[pEnds, mH, nB, p0Ends, eIdx, (keptEdgesPrefix ends nB e).length, e, 0, 0],
      e ≤ mH, 80 * (mH - e) + 15,
      [Assn.list pEnds (edgeCells ends),
       Assn.list p0Ends (Wram.padList (mH + mH) (edgeCells (keptEndsPrefix ends nB e))),
       Assn.list eIdx (eIdxArrPrefix ends nB ends.length e)]⟩
  · have hke_le := length_keptEdgesPrefix_le ends nB e
    have hke_len : (keptEndsPrefix ends nB e).length = (keptEdgesPrefix ends nB e).length := by
      simp [keptEndsPrefix]
    have hpad_len : (Wram.padList (mH + mH) (edgeCells (keptEndsPrefix ends nB e))).length = mH + mH :=
      Wram.length_padList (by rw [length_edgeCells, hke_len]; wr_omega)
    have harr_len : (eIdxArrPrefix ends nB ends.length e).length = ends.length :=
      length_eIdxArrPrefix ends nB ends.length e
    have he_lt : e < ends.length := by wr_omega
    have hu_eq : (edgeCells ends)[e + e]'(by wr_omega) = (ends.getD e (0, 0)).1 := edgeCells_getElem_even he_lt
    have hv_eq : (edgeCells ends)[e + e + 1]'(by wr_omega) = (ends.getD e (0, 0)).2 := edgeCells_getElem_odd he_lt
    sep_step -- u
    rw [hu_eq] at hu; subst hu
    sep_step -- v
    rw [hv_eq] at hv; subst hv
    sep_step -- if u < nB
    · sep_step -- if v < nB
      · have hboth : (ends.getD e (0, 0)).1 < nB ∧ (ends.getD e (0, 0)).2 < nB := ⟨hcond, hcond_1⟩
        sep_run
        · have hset := padList_set_kept (cap := mH) (es := keptEndsPrefix ends nB e) (by wr_omega)
            (ends.getD e (0, 0)).1 (ends.getD e (0, 0)).2
          rw [hke_len] at hset
          rw [hset]; congr 2
          unfold keptEndsPrefix
          rw [keptEdgesPrefix_succ, ite_pos' hboth, List.map_append, List.map_singleton]
        · rw [eIdxArrPrefix_succ, ite_pos' hboth, hm0]
        · rw [keptEdgesPrefix_succ, ite_pos' hboth, List.length_append, List.length_singleton, hm0]
      · have hnboth : ¬ ((ends.getD e (0, 0)).1 < nB ∧ (ends.getD e (0, 0)).2 < nB) := by wr_omega
        sep_run
        · unfold keptEndsPrefix; rw [keptEdgesPrefix_succ, ite_neg' hnboth, List.append_nil]
        · rw [eIdxArrPrefix_succ, ite_neg' hnboth]
        · rw [keptEdgesPrefix_succ, ite_neg' hnboth, List.append_nil]
    · have hnboth : ¬ ((ends.getD e (0, 0)).1 < nB ∧ (ends.getD e (0, 0)).2 < nB) := by wr_omega
      sep_run
      · unfold keptEndsPrefix; rw [keptEdgesPrefix_succ, ite_neg' hnboth, List.append_nil]
      · rw [eIdxArrPrefix_succ, ite_neg' hnboth]
      · rw [keptEdgesPrefix_succ, ite_neg' hnboth, List.append_nil]
  · sep_step -- return m0

/-- Filtered rotation list of vertex `u` in `R` under `eIdxArr` (1-based edge map). -/
def filtRotOf (rot : List (List ℕ)) (eIdxArr : List ℕ) (u : ℕ) : List ℕ :=
  (rot.getD u []).filterMap fun d =>
    let code := eIdxArr.getD (d / 2) 0
    if 0 < code then some (2 * (code - 1) + d % 2) else none

/-- Filtered rotation list prefix of vertex `u` over its first `len` darts. -/
def filtRotTake (rot : List (List ℕ)) (eIdxArr : List ℕ) (u len : ℕ) : List ℕ :=
  ((rot.getD u []).take len).filterMap fun d =>
    let code := eIdxArr.getD (d / 2) 0
    if 0 < code then some (2 * (code - 1) + d % 2) else none

theorem filtRotTake_zero (rot : List (List ℕ)) (eIdxArr : List ℕ) (u : ℕ) :
    filtRotTake rot eIdxArr u 0 = [] := by simp [filtRotTake]

theorem filtRotTake_full (rot : List (List ℕ)) (eIdxArr : List ℕ) (u : ℕ) :
    filtRotTake rot eIdxArr u (rot.getD u []).length = filtRotOf rot eIdxArr u := by
  simp [filtRotTake, filtRotOf]

theorem filtRotTake_succ {rot : List (List ℕ)} {eIdxArr : List ℕ} {u k : ℕ}
    (hk : k < (rot.getD u []).length) :
    let d := (rot.getD u [])[k]'hk
    let code := eIdxArr.getD (d / 2) 0
    filtRotTake rot eIdxArr u (k + 1) =
      filtRotTake rot eIdxArr u k ++
        if 0 < code then [2 * (code - 1) + d % 2] else [] := by
  dsimp only
  unfold filtRotTake
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> rfl

/-- Stepwise prefix of `p0Off` (length `nB + 1`), populated at `0 .. u - 1` with `start (filtRotOf ...)`. -/
def filtOffPrefix (rot : List (List ℕ)) (eIdxArr : List ℕ) (nB : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (nB + 1) 0
  | u + 1 => (filtOffPrefix rot eIdxArr nB u).set u (start (filtRotOf rot eIdxArr) u)

theorem length_filtOffPrefix (rot : List (List ℕ)) (eIdxArr : List ℕ) (nB u : ℕ) :
    (filtOffPrefix rot eIdxArr nB u).length = nB + 1 := by
  induction u with
  | zero => simp [filtOffPrefix]
  | succ k ih => simp [filtOffPrefix, ih]

theorem filtOffPrefix_full_set (rot : List (List ℕ)) (eIdxArr : List ℕ) (nB : ℕ) :
    (filtOffPrefix rot eIdxArr nB nB).set nB (start (filtRotOf rot eIdxArr) nB) =
      offsets nB (filtRotOf rot eIdxArr) := by
  have hlen : (filtOffPrefix rot eIdxArr nB nB).length = nB + 1 := length_filtOffPrefix _ _ _ _
  have hget : ∀ m u (hu : u < m) (hmn : m ≤ nB),
      (filtOffPrefix rot eIdxArr nB m)[u]'(by rw [length_filtOffPrefix]; wr_omega) =
        start (filtRotOf rot eIdxArr) u := by
    intro m
    induction m with
    | zero => intro u hu; wr_omega
    | succ k ih =>
      intro u hu hkn
      unfold filtOffPrefix
      by_cases huk : u = k
      · subst huk; rw [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm huk)]; exact ih u (by wr_omega) (by wr_omega)
  apply List.ext_getElem (by simp [hlen, length_offsets])
  intro i hi1 hi2
  rw [length_offsets] at hi2
  by_cases hin : i = nB
  · subst hin
    rw [List.getElem_set_self, ← List.getD_eq_getElem _ 0, offsets_getD _ le_rfl]
  · rw [List.getElem_set_ne (Ne.symm hin), hget nB i (by wr_omega) le_rfl,
      ← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]

/-- Filter vertex rotation lists `0 .. nB - 1` from `(pOff, pRot)` using 1-based `eIdx`,
writing `P_0.rotOffsets` at `p0Off` and `P_0.rot.flatten` into padded `p0Rot`. Returns `2 * m0`. -/
wram_def filterRotLists (pOff, pRot, eIdx, nB, p0Off, p0Rot) {
  pos := 0
  for u in 0 .. nB {
    mem[p0Off + u] := pos
    s0 := mem[pOff + u]
    s1 := mem[pOff + u + 1]
    for k in s0 .. s1 {
      d := mem[pRot + k]
      e := d / 2
      code := mem[eIdx + e]
      if 0 < code {
        j := code - 1
        mem[p0Rot + pos] := j + j + d % 2
        pos := pos + 1
      } else { skip }
      d := 0; e := 0; code := 0; j := 0
    }
    s0 := 0; s1 := 0; k := 0
  }
  mem[p0Off + nB] := pos
  return pos
}

def filterRotListsSpec (w : ℕ) : Spec (RotationSystem × List ℕ × ℕ × ℕ) where
  pre := fun (R, eIdxArr, nB, cap) args =>
    ⨆ (pOff : ℕ) (pRot : ℕ) (eIdx : ℕ) (p0Off : ℕ) (p0Rot : ℕ),
    ⌜args = [pOff, pRot, eIdx, nB, p0Off, p0Rot] ∧
      R.IsValid ∧ nB ≤ R.n' ∧ eIdxArr.length = R.m' ∧
      start (filtRotOf R.rot eIdxArr) nB ≤ cap ∧
      (∀ d < 2 * R.m', eIdxArr.getD (d / 2) 0 ≤ cap) ∧
      pOff + R.n' + 1 ≤ 2 ^ w ∧ pRot + 2 * R.m' ≤ 2 ^ w ∧
      eIdx + R.m' < 2 ^ w ∧ p0Off + nB + 1 < 2 ^ w ∧
      p0Rot + cap < 2 ^ w ∧ 2 * cap + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list pOff R.rotOffsets * Assn.list pRot R.rot.flatten *
    Assn.list eIdx eIdxArr * Assn.free p0Off (nB + 1) * Assn.free p0Rot cap
  post := fun (R, eIdxArr, nB, cap) args v =>
    ⨆ (pOff : ℕ) (pRot : ℕ) (eIdx : ℕ) (p0Off : ℕ) (p0Rot : ℕ),
    ⌜args = [pOff, pRot, eIdx, nB, p0Off, p0Rot] ∧ v = start (filtRotOf R.rot eIdxArr) nB⌝ *
    Assn.list pOff R.rotOffsets * Assn.list pRot R.rot.flatten *
    Assn.list eIdx eIdxArr *
    Assn.list p0Off (offsets nB (filtRotOf R.rot eIdxArr)) *
    Assn.list p0Rot (Wram.padList cap (targets nB (filtRotOf R.rot eIdxArr)))

private lemma rot_flatten_eq_targets {R : RotationSystem} (hV : R.IsValid) :
    R.rot.flatten = targets R.n' (fun u => R.rot.getD u []) := by
  unfold targets
  congr 1
  apply List.ext_getElem (by simp [hV.2.2.2.1])
  intro i hi1 hi2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]

private lemma start_rot_eq_two_m' {R : RotationSystem} (hV : R.IsValid) :
    start (fun u => R.rot.getD u []) R.n' = 2 * R.m' := by
  have h1 : (targets R.n' (fun u => R.rot.getD u [])).length = start (fun u => R.rot.getD u []) R.n' :=
    length_targets R.n' _
  rw [← rot_flatten_eq_targets hV] at h1
  rw [← h1, hV.2.2.2.2.2.2.2.length_eq, List.length_range]

private lemma padList_set_one {cap : ℕ} {xs : List ℕ} (h : xs.length + 1 ≤ cap) (v : ℕ) :
    (Wram.padList cap xs).set xs.length v = Wram.padList cap (xs ++ [v]) := by
  apply List.ext_getElem
  · rw [List.length_set, Wram.length_padList (by wr_omega), Wram.length_padList (by simp; wr_omega)]
  · intro i hi1 hi2
    by_cases he : i = xs.length
    · subst he
      rw [List.getElem_set_self]
      simp only [Wram.padList]
      rw [List.getElem_append_left (by simp)]
      simp
    · rw [List.getElem_set_ne (Ne.symm he)]
      by_cases hlt : i < xs.length
      · simp only [Wram.padList]
        rw [List.getElem_append_left hlt, List.getElem_append_left (by simp; wr_omega),
          List.getElem_append_left hlt]
      · simp only [Wram.padList]
        rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by simp; wr_omega)]
        simp

private lemma filtRotTake_length_le {rot : List (List ℕ)} {eIdxArr : List ℕ} {u k : ℕ}
    (_hk : k ≤ (rot.getD u []).length) :
    (filtRotTake rot eIdxArr u k).length ≤ (filtRotOf rot eIdxArr u).length := by
  unfold filtRotTake filtRotOf
  have hsub : List.Sublist ((rot.getD u []).take k) (rot.getD u []) := List.take_sublist k _
  exact (hsub.filterMap _).length_le

theorem filterRotLists_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some filterRotLists) :
    Meets w p f ((filterRotListsSpec w).withCost fun x _ =>
      100 * x.2.2.1 + 185 * x.1.m' + 55) := by
  sep_enter ⟨R, eIdxArr, nB, cap⟩ with hV hnB heLen hcap hcode hpOff hpRot heIdx hp0Off hp0Rot h2cap hw2
  have hflat : R.rot.flatten = targets R.n' (fun u => R.rot.getD u []) := rot_flatten_eq_targets hV
  have hstart_tot : start (fun u => R.rot.getD u []) R.n' = 2 * R.m' := start_rot_eq_two_m' hV
  have hlo : R.rotOffsets.length = R.n' + 1 := length_offsets R.n' _
  have hlt : R.rot.flatten.length = 2 * R.m' := by rw [hflat, length_targets, hstart_tot]
  have hstart_nB : start (fun v => R.rot.getD v []) nB ≤ 2 * R.m' := by
    rw [← hstart_tot]; exact start_mono _ hnB
  sep_apply (show Assn.free p0Off (nB + 1) = Assn.list p0Off (filtOffPrefix R.rot eIdxArr nB 0) from rfl)
  sep_apply (show Assn.free p0Rot cap =
      Assn.list p0Rot (Wram.padList cap (targets 0 (filtRotOf R.rot eIdxArr))) by
    simp [Assn.free, Wram.padList, targets])
  sep_step -- pos := 0
  sep_for fun u =>
    ⟨[pOff, pRot, eIdx, nB, p0Off, p0Rot, start (filtRotOf R.rot eIdxArr) u, u, 0, 0, 0, 0, 0, 0, 0],
      u ≤ nB,
      85 * (nB - u) + 85 * (2 * R.m' - start (fun v => R.rot.getD v []) u) + 25,
      [Assn.list pOff R.rotOffsets, Assn.list pRot R.rot.flatten, Assn.list eIdx eIdxArr,
       Assn.list p0Off (filtOffPrefix R.rot eIdxArr nB u),
       Assn.list p0Rot (Wram.padList cap (targets u (filtRotOf R.rot eIdxArr)))]⟩
  · have hu_lt : u < R.n' := by wr_omega
    have hO0 : R.rotOffsets[u]'(by wr_omega) = start (fun v => R.rot.getD v []) u := by
      rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
    have hO1 : R.rotOffsets[u + 1]'(by wr_omega) =
        start (fun v => R.rot.getD v []) u + (R.rot.getD u []).length := by
      rw [← List.getD_eq_getElem _ 0, show R.rotOffsets.getD (u + 1) 0 =
        start (fun v => R.rot.getD v []) (u + 1) from offsets_getD _ (by wr_omega), start_succ]
    have hmono_R : start (fun v => R.rot.getD v []) (u + 1) ≤ 2 * R.m' := by
      rw [← hstart_tot]; exact start_mono _ (by wr_omega)
    have hsucc_R : start (fun v => R.rot.getD v []) (u + 1) =
        start (fun v => R.rot.getD v []) u + (R.rot.getD u []).length := start_succ _ u
    have hmono_F : start (filtRotOf R.rot eIdxArr) (u + 1) ≤ cap :=
      (start_mono _ (by wr_omega)).trans hcap
    have hsucc_F : start (filtRotOf R.rot eIdxArr) (u + 1) =
        start (filtRotOf R.rot eIdxArr) u + (filtRotOf R.rot eIdxArr u).length := start_succ _ u
    have hoff_len : (filtOffPrefix R.rot eIdxArr nB u).length = nB + 1 :=
      length_filtOffPrefix _ _ _ _
    have hpad_len : (Wram.padList cap (targets u (filtRotOf R.rot eIdxArr))).length = cap :=
      Wram.length_padList (by rw [length_targets]; wr_omega)
    sep_step -- mem[p0Off + u] := pos
    sep_step -- s0
    rw [hO0] at hs0; subst hs0
    sep_step -- s1
    rw [hO1] at hs1; subst hs1
    have hinit_rot :
        Wram.padList cap (targets u (filtRotOf R.rot eIdxArr)) =
        Wram.padList cap (targets u (filtRotOf R.rot eIdxArr) ++
          filtRotTake R.rot eIdxArr u (start (fun v => R.rot.getD v []) u - start (fun v => R.rot.getD v []) u)) := by
      simp [filtRotTake_zero]
    sep_apply (congrArg (Assn.list p0Rot) hinit_rot)
    sep_for fun k =>
      ⟨[pOff, pRot, eIdx, nB, p0Off, p0Rot,
        start (filtRotOf R.rot eIdxArr) u +
          (filtRotTake R.rot eIdxArr u (k - start (fun v => R.rot.getD v []) u)).length,
        u, start (fun v => R.rot.getD v []) u,
        start (fun v => R.rot.getD v []) u + (R.rot.getD u []).length, k, 0, 0, 0, 0],
        start (fun v => R.rot.getD v []) u ≤ k ∧
          k ≤ start (fun v => R.rot.getD v []) u + (R.rot.getD u []).length,
        85 * (nB - (u + 1)) +
          85 * (2 * R.m' - (start (fun v => R.rot.getD v []) u + (R.rot.getD u []).length)) +
          75 * (start (fun v => R.rot.getD v []) u + (R.rot.getD u []).length - k) + 40,
        [Assn.list pOff R.rotOffsets, Assn.list pRot R.rot.flatten, Assn.list eIdx eIdxArr,
         Assn.list p0Off ((filtOffPrefix R.rot eIdxArr nB u).set u (start (filtRotOf R.rot eIdxArr) u)),
         Assn.list p0Rot (Wram.padList cap (targets u (filtRotOf R.rot eIdxArr) ++
           filtRotTake R.rot eIdxArr u (k - start (fun v => R.rot.getD v []) u)))]⟩
    · wr_set j := k - start (fun v => R.rot.getD v []) u
      have hj_lt : j < (R.rot.getD u []).length := by wr_omega
      have htake_le := filtRotTake_length_le (rot := R.rot) (eIdxArr := eIdxArr) (u := u) (k := j) (by wr_omega)
      have hlen_cur : (targets u (filtRotOf R.rot eIdxArr) ++ filtRotTake R.rot eIdxArr u j).length =
          start (filtRotOf R.rot eIdxArr) u + (filtRotTake R.rot eIdxArr u j).length := by
        rw [List.length_append, length_targets]
      have hpad_k : (Wram.padList cap (targets u (filtRotOf R.rot eIdxArr) ++
          filtRotTake R.rot eIdxArr u j)).length = cap :=
        Wram.length_padList (by wr_omega)
      have hd_get : R.rot.flatten[k]'(by wr_omega) = (R.rot.getD u [])[j]'hj_lt := by
        have h1 : R.rot.flatten.getD k 0 = (R.rot.getD u []).getD j 0 := by
          rw [hflat, show k = start (fun v => R.rot.getD v []) u + j by wr_omega]
          exact targets_getD hu_lt hj_lt
        rw [← List.getD_eq_getElem _ 0, h1, List.getD_eq_getElem _ _ hj_lt]
      have hd_lt : (R.rot.getD u [])[j]'hj_lt < 2 * R.m' :=
        (hV.2.2.2.2.2.2.1 u hu_lt _ (List.getElem_mem hj_lt)).1
      have hcode_lt : eIdxArr.getD ((R.rot.getD u [])[j]'hj_lt / 2) 0 ≤ cap := hcode _ hd_lt
      have hcode_get : eIdxArr[(R.rot.getD u [])[j]'hj_lt / 2]'(by wr_omega) =
          eIdxArr.getD ((R.rot.getD u [])[j]'hj_lt / 2) 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hj1 : k + 1 - start (fun v => R.rot.getD v []) u = j + 1 := by wr_omega
      have hstep_take := filtRotTake_succ (rot := R.rot) (eIdxArr := eIdxArr) hj_lt
      sep_step with hd_eq -- d
      rw [hd_get] at hd_eq; subst hd_eq
      sep_step -- e
      subst he
      sep_step -- code
      rw [hcode_get] at hcode_1; subst hcode_1
      sep_step -- if 0 < code
      · have htake_succ_len : (filtRotTake R.rot eIdxArr u j).length + 1 ≤ (filtRotOf R.rot eIdxArr u).length := by
          have := filtRotTake_length_le (rot := R.rot) (eIdxArr := eIdxArr) (u := u) (k := j + 1) (by wr_omega)
          rw [hstep_take, ite_pos' hcond, List.length_append] at this; simpa using this
        sep_run
        · rw [hj1, hstep_take, ite_pos' hcond, ← List.append_assoc]
          have hset := padList_set_one (cap := cap)
            (xs := targets u (filtRotOf R.rot eIdxArr) ++ filtRotTake R.rot eIdxArr u j)
            (by wr_omega) (2 * (eIdxArr.getD ((R.rot.getD u [])[j]'hj_lt / 2) 0 - 1) + (R.rot.getD u [])[j]'hj_lt % 2)
          rw [hlen_cur] at hset
          rw [show j_1 + j_1 + (R.rot.getD u [])[j]'hj_lt % 2 =
            2 * (eIdxArr.getD ((R.rot.getD u [])[j]'hj_lt / 2) 0 - 1) + (R.rot.getD u [])[j]'hj_lt % 2 by wr_omega]
          exact hset
        · rw [hj1, hstep_take, ite_pos' hcond, List.length_append]; simp; wr_omega
      · sep_run
        · rw [hj1, hstep_take, ite_neg' (by wr_omega)]; simp
        · rw [hj1, hstep_take, ite_neg' (by wr_omega)]; simp
    · have hsub : start (fun v => R.rot.getD v []) u + (R.rot.getD u []).length -
          start (fun v => R.rot.getD v []) u = (R.rot.getD u []).length := by wr_omega
      have hfull_eq : targets u (filtRotOf R.rot eIdxArr) ++
          filtRotTake R.rot eIdxArr u (R.rot.getD u []).length =
          targets (u + 1) (filtRotOf R.rot eIdxArr) := by
        rw [filtRotTake_full, targets_succ]
      sep_run
      · rw [hsub, hfull_eq]
      · rw [hsub, filtRotTake_full, hsucc_F]
    · simp [filtRotTake_zero]
  · have hoff_len : (filtOffPrefix R.rot eIdxArr nB nB).length = nB + 1 :=
      length_filtOffPrefix _ _ _ _
    sep_step -- mem[p0Off + nB] := pos
    sep_apply (congrArg (Assn.list p0Off) (filtOffPrefix_full_set R.rot eIdxArr nB))
    sep_step -- return pos

/-! ## Section 3: Lookup-table builder `buildNextPrevOrig` (reused for `P_0` and `P_fin`) -/

/-- Exact `nextDart` array `[P.nextDart 0, …, P.nextDart (2 * P.m - 1)]`. -/
def posRotNextList (P : PosRot) : List ℕ :=
  (List.range (2 * P.m)).map P.nextDart

/-- Exact `prevDart` array `[P.prevDart 0, …, P.prevDart (2 * P.m - 1)]`. -/
def posRotPrevList (P : PosRot) : List ℕ :=
  (List.range (2 * P.m)).map P.prevDart

/-- Exact `origin` array `[P.origin 0, …, P.origin (2 * P.m - 1)]`. -/
def posRotOrigList (P : PosRot) : List ℕ :=
  (List.range (2 * P.m)).map P.origin

/-- Offset array of `P`'s vertex rotation lists. -/
def posRotOffsets (P : PosRot) : List ℕ :=
  offsets P.n (fun u => P.rot.getD u [])

theorem posRot_flatten_eq_targets {P : PosRot} (hP : P.IsValid) :
    P.rot.flatten = targets P.n (fun u => P.rot.getD u []) := by
  unfold targets
  congr 1
  apply List.ext_getElem (by simp [hP.rot_len])
  intro i hi1 hi2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]

theorem posRot_start_eq_two_m {P : PosRot} (hP : P.IsValid) :
    start (fun u => P.rot.getD u []) P.n = 2 * P.m := by
  have h1 := length_targets P.n (fun u => P.rot.getD u [])
  rw [← posRot_flatten_eq_targets hP, hP.rot_perm.length_eq, List.length_range] at h1
  exact h1.symm

/-- Predicate characterizing partial progress of `buildNextPrevOrig` after processing vertices
`0 .. u - 1` and the first `j` darts of vertex `u`. -/
def NextPrevOrigInv (P : PosRot) (u j : ℕ) (nx pr og : List ℕ) : Prop :=
  nx.length = 2 * P.m ∧ pr.length = 2 * P.m ∧ og.length = 2 * P.m ∧
  (∀ v < u, ∀ d ∈ P.rot.getD v [],
    nx.getD d 0 = P.nextDart d ∧ pr.getD (P.nextDart d) 0 = d ∧ og.getD d 0 = v) ∧
  (∀ t < j, ∀ ht : t < (P.rot.getD u []).length,
    let d := (P.rot.getD u [])[t]'ht
    nx.getD d 0 = P.nextDart d ∧ pr.getD (P.nextDart d) 0 = d ∧ og.getD d 0 = u)

theorem nextPrevOrigInv_full {P : PosRot} (hP : P.IsValid) {nx pr og : List ℕ}
    (hinv : NextPrevOrigInv P P.n 0 nx pr og) :
    nx = posRotNextList P ∧ pr = posRotPrevList P ∧ og = posRotOrigList P := by
  obtain ⟨hnx, hpr, hog, hall, _⟩ := hinv
  have hmem_v : ∀ d < 2 * P.m, P.origin d < P.n ∧ d ∈ P.rot.getD (P.origin d) [] := fun d hd => by
    have hmem_f : d ∈ P.rot.flatten := hP.rot_perm.mem_iff.mpr (List.mem_range.mpr hd)
    obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hmem_f
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hl
    have hvn : v < P.n := hP.rot_len ▸ hv
    have hd_get : d ∈ P.rot.getD v [] := by rw [List.getD_eq_getElem _ _ hv]; exact hdl
    have hor := (hP.rot_mem v hvn d hd_get).2
    rw [hor]; exact ⟨hvn, hd_get⟩
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [posRotNextList, hnx])
    intro d hd1 hd2
    unfold posRotNextList at hd2 ⊢
    rw [List.length_map, List.length_range] at hd2
    obtain ⟨hvn, hd_mem⟩ := hmem_v d hd2
    rw [← List.getD_eq_getElem _ 0 hd1, (hall _ hvn d hd_mem).1]
    simp
  · apply List.ext_getElem (by simp [posRotPrevList, hpr])
    intro d hd1 hd2
    unfold posRotPrevList at hd2 ⊢
    rw [List.length_map, List.length_range] at hd2
    have hp_lt := P.prevDart_lt hP hd2
    obtain ⟨hvn, hp_mem⟩ := hmem_v (P.prevDart d) hp_lt
    have hnp := P.nextDart_prevDart hP hd2
    have hget := (hall _ hvn (P.prevDart d) hp_mem).2.1
    rw [hnp] at hget
    rw [← List.getD_eq_getElem _ 0 hd1, hget]
    simp
  · apply List.ext_getElem (by simp [posRotOrigList, hog])
    intro d hd1 hd2
    unfold posRotOrigList at hd2 ⊢
    rw [List.length_map, List.length_range] at hd2
    obtain ⟨hvn, hd_mem⟩ := hmem_v d hd2
    rw [← List.getD_eq_getElem _ 0 hd1, (hall _ hvn d hd_mem).2.2]
    simp

/-- Given a valid `PosRot`'s `(pOff, pRot)` of `n` vertices and `m` edges, build its `2 * m`-word
arrays `pNext`, `pPrev`, and `pOrig` in linear time. -/
wram_def buildNextPrevOrig (pOff, pRot, n, pNext, pPrev, pOrig) {
  for u in 0 .. n {
    s0 := mem[pOff + u]
    s1 := mem[pOff + u + 1]
    for k in s0 .. s1 {
      d := mem[pRot + k]
      mem[pOrig + d] := u
      kn := k + 1
      if kn == s1 { kn := s0 } else { skip }
      dn := mem[pRot + kn]
      mem[pNext + d] := dn
      mem[pPrev + dn] := d
      d := 0; kn := 0; dn := 0
    }
    s0 := 0; s1 := 0; k := 0
  }
  return 0
}

def buildNextPrevOrigSpec (w : ℕ) : Spec PosRot where
  pre := fun P args => ⨆ (pOff : ℕ) (pRot : ℕ) (pNext : ℕ) (pPrev : ℕ) (pOrig : ℕ),
    ⌜args = [pOff, pRot, P.n, pNext, pPrev, pOrig] ∧ P.IsValid ∧
      pOff + P.n + 1 < 2 ^ w ∧ pRot + 2 * P.m < 2 ^ w ∧
      pNext + 2 * P.m < 2 ^ w ∧ pPrev + 2 * P.m < 2 ^ w ∧ pOrig + 2 * P.m < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list pOff (posRotOffsets P) * Assn.list pRot P.rot.flatten *
    Assn.free pNext (2 * P.m) * Assn.free pPrev (2 * P.m) * Assn.free pOrig (2 * P.m)
  post := fun P args v => ⨆ (pOff : ℕ) (pRot : ℕ) (pNext : ℕ) (pPrev : ℕ) (pOrig : ℕ),
    ⌜args = [pOff, pRot, P.n, pNext, pPrev, pOrig] ∧ v = 0⌝ *
    Assn.list pOff (posRotOffsets P) * Assn.list pRot P.rot.flatten *
    Assn.list pNext (posRotNextList P) * Assn.list pPrev (posRotPrevList P) *
    Assn.list pOrig (posRotOrigList P)

private lemma posRot_rot_nodup {P : PosRot} (hP : P.IsValid) {u : ℕ} (hu : u < P.n) :
    (P.rot.getD u []).Nodup := by
  have hnd_flat : P.rot.flatten.Nodup := hP.rot_perm.nodup_iff.mpr List.nodup_range
  have hmem : P.rot.getD u [] ∈ P.rot := by
    rw [List.getD_eq_getElem _ _ (hP.rot_len ▸ hu)]; exact List.getElem_mem _
  exact (List.nodup_flatten.mp hnd_flat).1 _ hmem

private lemma posRot_rot_disj {P : PosRot} (hP : P.IsValid) {u v : ℕ} (hu : u < P.n) (hv : v < P.n)
    (huv : u ≠ v) {d : ℕ} (hd1 : d ∈ P.rot.getD u []) (hd2 : d ∈ P.rot.getD v []) : False := by
  have h1 := (hP.rot_mem u hu d hd1).2
  have h2 := (hP.rot_mem v hv d hd2).2
  exact huv (h1.symm.trans h2)

private lemma posRot_nextDart_getElem {P : PosRot} (hP : P.IsValid) {u j : ℕ}
    (hu : u < P.n) (hj : j < (P.rot.getD u []).length) :
    P.nextDart ((P.rot.getD u [])[j]'hj) =
      (P.rot.getD u [])[(j + 1) % (P.rot.getD u []).length]'(Nat.mod_lt _ (by wr_omega)) := by
  wr_set d := (P.rot.getD u [])[j]'hj
  have hd_mem : d ∈ P.rot.getD u [] := List.getElem_mem hj
  have hd_o : P.origin d = u := (hP.rot_mem u hu d hd_mem).2
  have hnd := posRot_rot_nodup hP hu
  unfold PosRot.nextDart
  rw [hd_o]
  exact nextInList_getElem hnd hj

theorem buildNextPrevOrig_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some buildNextPrevOrig) :
    Meets w p f ((buildNextPrevOrigSpec w).withCost fun P _ => 100 * P.n + 185 * P.m + 55) := by
  sep_enter P with hP hpOff hpRot hpN hpP hpO hw1
  have hflat := posRot_flatten_eq_targets hP
  have hstart_tot := posRot_start_eq_two_m hP
  have hlo : (posRotOffsets P).length = P.n + 1 := length_offsets P.n _
  have hlt : P.rot.flatten.length = 2 * P.m := by rw [hflat, length_targets, hstart_tot]
  have hinv0 : NextPrevOrigInv P 0 0 (List.replicate (2 * P.m) 0)
      (List.replicate (2 * P.m) 0) (List.replicate (2 * P.m) 0) :=
    ⟨by simp, by simp, by simp, fun _ h => by wr_omega, fun _ h => by wr_omega⟩
  sep_apply (show Assn.free pNext (2 * P.m) = Assn.list pNext (List.replicate (2 * P.m) 0) from rfl)
  sep_apply (show Assn.free pPrev (2 * P.m) = Assn.list pPrev (List.replicate (2 * P.m) 0) from rfl)
  sep_apply (show Assn.free pOrig (2 * P.m) = Assn.list pOrig (List.replicate (2 * P.m) 0) from rfl)
  sep_for (fun u (st : List ℕ × List ℕ × List ℕ) =>
    ⟨[pOff, pRot, P.n, pNext, pPrev, pOrig, u, 0, 0, 0, 0, 0, 0],
      u ≤ P.n ∧ NextPrevOrigInv P u 0 st.1 st.2.1 st.2.2,
      85 * (P.n - u) + 85 * (2 * P.m - start (fun v => P.rot.getD v []) u) + 25,
      [Assn.list pOff (posRotOffsets P), Assn.list pRot P.rot.flatten,
       Assn.list pNext st.1, Assn.list pPrev st.2.1, Assn.list pOrig st.2.2]⟩)
    with ⟨nx, pr, og⟩
  · have hO0 : (posRotOffsets P)[u]'(by wr_omega) = start (fun v => P.rot.getD v []) u := by
      rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
    have hO1 : (posRotOffsets P)[u + 1]'(by wr_omega) =
        start (fun v => P.rot.getD v []) u + (P.rot.getD u []).length := by
      rw [← List.getD_eq_getElem _ 0, show (posRotOffsets P).getD (u + 1) 0 =
        start (fun v => P.rot.getD v []) (u + 1) from offsets_getD _ (by wr_omega), start_succ]
    have hmono : start (fun v => P.rot.getD v []) (u + 1) ≤ 2 * P.m := by
      rw [← hstart_tot]; exact start_mono _ (by wr_omega)
    have hsucc : start (fun v => P.rot.getD v []) (u + 1) =
        start (fun v => P.rot.getD v []) u + (P.rot.getD u []).length := start_succ _ u
    sep_step; rw [hO0] at hs0; subst hs0
    sep_step; rw [hO1] at hs1; subst hs1
    sep_for (fun k (st : List ℕ × List ℕ × List ℕ) =>
      ⟨[pOff, pRot, P.n, pNext, pPrev, pOrig, u,
        start (fun v => P.rot.getD v []) u,
        start (fun v => P.rot.getD v []) u + (P.rot.getD u []).length, k, 0, 0, 0],
        NextPrevOrigInv P u (k - start (fun v => P.rot.getD v []) u) st.1 st.2.1 st.2.2,
        85 * (P.n - (u + 1)) +
          85 * (2 * P.m - (start (fun v => P.rot.getD v []) u + (P.rot.getD u []).length)) +
          75 * (start (fun v => P.rot.getD v []) u + (P.rot.getD u []).length - k) + 40,
        [Assn.list pOff (posRotOffsets P), Assn.list pRot P.rot.flatten,
         Assn.list pNext st.1, Assn.list pPrev st.2.1, Assn.list pOrig st.2.2]⟩)
      with ⟨nx', pr', og'⟩
    · obtain ⟨hnx', hpr', hog', hall_v, hall_t⟩ := hinv_2
      wr_set j := k - start (fun v => P.rot.getD v []) u
      have hj_lt : j < (P.rot.getD u []).length := by wr_omega
      have hd_get : P.rot.flatten[k]'(by wr_omega) = (P.rot.getD u [])[j]'hj_lt := by
        have h1 : P.rot.flatten.getD k 0 = (P.rot.getD u []).getD j 0 := by
          rw [hflat, show k = start (fun v => P.rot.getD v []) u + j by wr_omega]
          exact targets_getD hhi hj_lt
        rw [← List.getD_eq_getElem _ 0, h1, List.getD_eq_getElem _ _ hj_lt]
      wr_set d := (P.rot.getD u [])[j]'hj_lt
      have hd_lt : d < 2 * P.m := (hP.rot_mem u hhi d (List.getElem_mem hj_lt)).1
      have hdn_eq : P.nextDart d = (P.rot.getD u [])[(j + 1) % (P.rot.getD u []).length]'(Nat.mod_lt _ (by wr_omega)) :=
        posRot_nextDart_getElem hP hhi hj_lt
      have hdn_lt : P.nextDart d < 2 * P.m := P.nextDart_lt hP hd_lt
      have hstep_inv : NextPrevOrigInv P u (k + 1 - start (fun v => P.rot.getD v []) u)
          (nx'.set d (P.nextDart d)) (pr'.set (P.nextDart d) d) (og'.set d u) := by
        have hnd_u := posRot_rot_nodup hP hhi
        refine ⟨by simp [hnx'], by simp [hpr'], by simp [hog'], ?_, ?_⟩
        · intro v hv d' hd'
          have hvn : v < P.n := by wr_omega
          have hne_d : d' ≠ d := fun hEq => posRot_rot_disj hP hvn hhi (by wr_omega) hd' (hEq ▸ List.getElem_mem hj_lt)
          have hne_dn : P.nextDart d' ≠ P.nextDart d := fun hEq =>
            hne_d (by rw [← P.prevDart_nextDart hP (hP.rot_mem v hvn d' hd').1, hEq, P.prevDart_nextDart hP hd_lt])
          have ⟨h1, h2, h3⟩ := hall_v v hv d' hd'
          have hd'_lt := (hP.rot_mem v hvn d' hd').1
          have hdn'_lt := P.nextDart_lt hP hd'_lt
          refine ⟨?_, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ (by simp [hnx']; exact hd'_lt),
              List.getElem_set_ne hne_d.symm, ← List.getD_eq_getElem _ 0 (by rw [hnx']; exact hd'_lt)]; exact h1
          · rw [List.getD_eq_getElem _ _ (by simp [hpr']; exact hdn'_lt),
              List.getElem_set_ne hne_dn.symm, ← List.getD_eq_getElem _ 0 (by rw [hpr']; exact hdn'_lt)]; exact h2
          · rw [List.getD_eq_getElem _ _ (by simp [hog']; exact hd'_lt),
              List.getElem_set_ne hne_d.symm, ← List.getD_eq_getElem _ 0 (by rw [hog']; exact hd'_lt)]; exact h3
        · intro t ht htl
          by_cases htj : t = j
          · subst htj
            refine ⟨?_, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by simp [hnx']; exact hd_lt), List.getElem_set_self]
            · rw [List.getD_eq_getElem _ _ (by simp [hpr']; exact hdn_lt), List.getElem_set_self]
            · rw [List.getD_eq_getElem _ _ (by simp [hog']; exact hd_lt), List.getElem_set_self]
          · have ht_lt : t < j := by wr_omega
            wr_set d' := (P.rot.getD u [])[t]'htl
            have hne_d : d' ≠ d := fun hEq => htj ((List.Nodup.getElem_inj_iff hnd_u).mp hEq)
            have hd'_lt := (hP.rot_mem u hhi d' (List.getElem_mem htl)).1
            have hdn'_lt := P.nextDart_lt hP hd'_lt
            have hne_dn : P.nextDart d' ≠ P.nextDart d := fun hEq =>
              hne_d (by rw [← P.prevDart_nextDart hP hd'_lt, hEq, P.prevDart_nextDart hP hd_lt])
            have ⟨h1, h2, h3⟩ := hall_t t ht_lt htl
            refine ⟨?_, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by simp [hnx']; exact hd'_lt),
                List.getElem_set_ne hne_d.symm, ← List.getD_eq_getElem _ 0 (by rw [hnx']; exact hd'_lt)]; exact h1
            · rw [List.getD_eq_getElem _ _ (by simp [hpr']; exact hdn'_lt),
                List.getElem_set_ne hne_dn.symm, ← List.getD_eq_getElem _ 0 (by rw [hpr']; exact hdn'_lt)]; exact h2
            · rw [List.getD_eq_getElem _ _ (by simp [hog']; exact hd'_lt),
                List.getElem_set_ne hne_d.symm, ← List.getD_eq_getElem _ 0 (by rw [hog']; exact hd'_lt)]; exact h3
      sep_step with hd_eq -- d
      rw [hd_get] at hd_eq; subst hd_eq
      sep_step -- mem[pOrig + d] := u
      sep_step -- kn := k + 1
      sep_step -- if kn == s1
      · have hmod : (j + 1) % (P.rot.getD u []).length = 0 := by
          rw [show j + 1 = (P.rot.getD u []).length by wr_omega, Nat.mod_self]
        have hdn_get : P.rot.flatten[start (fun v => P.rot.getD v []) u]'(by wr_omega) = P.nextDart d := by
          have h1 : P.rot.flatten.getD (start (fun v => P.rot.getD v []) u) 0 = (P.rot.getD u []).getD 0 0 := by
            rw [hflat, show start (fun v => P.rot.getD v []) u = start (fun v => P.rot.getD v []) u + 0 by wr_omega]
            exact targets_getD hhi (by wr_omega)
          rw [← List.getD_eq_getElem _ 0, h1, List.getD_eq_getElem _ _ (by wr_omega), hdn_eq]
          congr 1; exact hmod.symm
        sep_step with hkn_eq; subst hkn_eq -- kn := s0
        sep_step -- dn
        rw [hdn_get] at hdn; subst hdn
        sep_run
      · have hj1_lt : j + 1 < (P.rot.getD u []).length := by wr_omega
        have hmod : (j + 1) % (P.rot.getD u []).length = j + 1 := Nat.mod_eq_of_lt hj1_lt
        have hdn_get : P.rot.flatten[k + 1]'(by wr_omega) = P.nextDart d := by
          have h1 : P.rot.flatten.getD (k + 1) 0 = (P.rot.getD u []).getD (j + 1) 0 := by
            rw [hflat, show k + 1 = start (fun v => P.rot.getD v []) u + (j + 1) by wr_omega]
            exact targets_getD hhi hj1_lt
          rw [← List.getD_eq_getElem _ 0, h1, List.getD_eq_getElem _ _ hj1_lt, hdn_eq]
          congr 1; exact hmod.symm
        sep_step; sep_step -- skip; dn
        rw [hdn_get] at hdn; subst hdn
        sep_run
    · have hinv_next : NextPrevOrigInv P (u + 1) 0 nx' pr' og' := by
        obtain ⟨h1, h2, h3, hv, ht⟩ := hinv_2
        refine ⟨h1, h2, h3, ?_, fun _ h => by wr_omega⟩
        intro v hvlt d hd_mem
        by_cases hvu : v = u
        · subst hvu
          obtain ⟨t, htl, rfl⟩ := List.mem_iff_getElem.mp hd_mem
          exact ht t (by wr_omega) htl
        · exact hv v (by wr_omega) d hd_mem
      sep_run
    · simpa [Nat.sub_self] using hinv_1
  · obtain ⟨rfl, rfl, rfl⟩ := nextPrevOrigInv_full hP hinv_1
    sep_step -- return 0

/-! ## Section 4: `planarityAndFilter` (with `tri_recover_block`!) -/

/-- Scratch/output buffer size at `p0Buf` for `planarityAndFilter` on a test graph with `nB + 1`
vertices and `mH` edges. Holds:
* `p0Ends` (`2 * mH`), `p0Off` (`nB + 1`), `p0Rot` (`2 * mH`),
* `p0Next` (`2 * mH`), `p0Prev` (`2 * mH`), `p0Orig` (`2 * mH`),
* `eIdx` (`mH + nB + 4`, since `R.m' ≤ mH + max (nB + 1) 2 ≤ mH + nB + 2`). -/
def p0BufSpace (nB mH : ℕ) : ℕ :=
  2 * nB + 11 * mH + 5

/-- Separation-logic assertion owning the 6 flat `P_0` arrays inside `[p0Buf, p0Buf + p0BufSpace nB mH)`. -/
def posRotBufAssn (p0Buf nB mH : ℕ) (P_0 : PosRot) : Assn :=
  ⌜P_0.n = nB ∧ P_0.m ≤ mH⌝ *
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
  Assn.block (p0Buf + 10 * mH + nB + 1) (nB + mH + 4)

/-- Run `planP` (`Planarity.planarityEntry`) on `H_test` (`nH = nB + 1`), and if planar filter
the resulting spherical rotation system into `p0Buf` (`P_0` on `0 .. nB - 1`).
Returns `0` if non-planar, or `m0 + 1` (`P_0.m = m0`) if planar.
Because `p0Buf` is disjoint from `[hPl, hPl + planaritySpace (nB + 1) mH)`, `tri_recover_block`
returns `Assn.block hPl (planaritySpace (nB + 1) mH)` in BOTH branches! -/
wram_def planarityAndFilter (planP filtEP filtLP bldP : ℕ) (o, nb, ed, nB, mH, hPl, p0Buf) {
  ok := planP(o, nb, ed, nB + 1, mH, hPl)
  if ok == 0 {
    return 0
  } else {
    pEnds := mem[hPl + 2]
    pOff := mem[hPl + 4]
    pRot := mem[hPl + 5]
    p0Ends := p0Buf
    p0Off := p0Ends + mH + mH
    p0Rot := p0Off + nB + 1
    p0Next := p0Rot + mH + mH
    p0Prev := p0Next + mH + mH
    p0Orig := p0Prev + mH + mH
    eIdx := p0Orig + mH + mH
    m0 := filtEP(pEnds, mH, nB, p0Ends, eIdx)
    d2 := filtLP(pOff, pRot, eIdx, nB, p0Off, p0Rot)
    x := bldP(p0Off, p0Rot, nB, p0Next, p0Prev, p0Orig)
    return m0 + 1
  }
}

/-- Specification of `planarityAndFilter` on a valid `IsDiskTestGraph` `H_test`. -/
def planarityAndFilterSpec (w : ℕ) :
    Spec (Society × Finset ℕ × ℕ × (ℕ → ℕ) × (ℕ → ℕ) × Graph) where
  pre := fun (S, B, nB, vOld, vNew, H_test) args =>
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (hPl : ℕ) (p0Buf : ℕ),
    ⌜args = [o, nb, ed, nB, H_test.m, hPl, p0Buf] ∧
      S.IsValid ∧ 4 ≤ S.sites.length ∧ IsLinkedBag S.graph S.sites.toFinset B 4 ∧
      IsDiskTestGraph S B nB vOld vNew H_test ∧
      hPl + planaritySpace (nB + 1) H_test.m < 2 ^ w ∧
      p0Buf + p0BufSpace nB H_test.m < 2 ^ w ∧
      (hPl + planaritySpace (nB + 1) H_test.m ≤ o ∨ o + nB + 2 ≤ hPl) ∧
      (hPl + planaritySpace (nB + 1) H_test.m ≤ nb ∨ nb + 2 * H_test.m ≤ hPl) ∧
      (hPl + planaritySpace (nB + 1) H_test.m ≤ ed ∨ ed + 2 * H_test.m ≤ hPl) ∧
      (hPl + planaritySpace (nB + 1) H_test.m ≤ p0Buf ∨ p0Buf + p0BufSpace nB H_test.m ≤ hPl) ∧
      4 * H_test.m + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Wram.incAssn o nb ed H_test *
    Assn.free hPl (planaritySpace (nB + 1) H_test.m) *
    Assn.free p0Buf (p0BufSpace nB H_test.m)
  post := fun (S, _B, nB, _vOld, _vNew, H_test) args v =>
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (hPl : ℕ) (p0Buf : ℕ),
    ⌜args = [o, nb, ed, nB, H_test.m, hPl, p0Buf]⌝ *
    Wram.incAssn o nb ed H_test *
    Assn.block hPl (planaritySpace (nB + 1) H_test.m) *
    if v = 0 then
      ⌜S.HasProperCross⌝ * Assn.block p0Buf (p0BufSpace nB H_test.m)
    else
      ⨆ (P_0 : PosRot) (R_rot : RotationSystem) (kept : List ℕ) (eIdx : ℕ → Option ℕ),
        ⌜v = P_0.m + 1 ∧
          R_rot.Contains H_test ∧ R_rot.IsSphereEmbedding ∧
          kept.Nodup ∧
          (∀ e, e ∈ kept ↔
            e < H_test.m ∧ (R_rot.ends.getD e (0, 0)).1 < nB ∧ (R_rot.ends.getD e (0, 0)).2 < nB) ∧
          (∀ e j, eIdx e = some j ↔ ∃ hj : j < kept.length, kept[j]'hj = e) ∧
          P_0 = R_rot.toPosRot.filterEdges nB id id kept eIdx ∧
          P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.toMap.eulerChar = 2⌝ *
        posRotBufAssn p0Buf nB H_test.m P_0

/-- Core spec without `Assn.block hPl ...` (recovered via `tri_recover_block`). -/
private def planarityAndFilterCoreSpec (w : ℕ) :
    Spec (Society × Finset ℕ × ℕ × (ℕ → ℕ) × (ℕ → ℕ) × Graph) where
  pre := (planarityAndFilterSpec w).pre
  post := fun (S, _B, nB, _vOld, _vNew, H_test) args v =>
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (hPl : ℕ) (p0Buf : ℕ),
    ⌜args = [o, nb, ed, nB, H_test.m, hPl, p0Buf]⌝ *
    Wram.incAssn o nb ed H_test *
    if v = 0 then
      ⌜S.HasProperCross⌝ * Assn.block p0Buf (p0BufSpace nB H_test.m)
    else
      ⨆ (P_0 : PosRot) (R_rot : RotationSystem) (kept : List ℕ) (eIdx : ℕ → Option ℕ),
        ⌜v = P_0.m + 1 ∧
          R_rot.Contains H_test ∧ R_rot.IsSphereEmbedding ∧
          kept.Nodup ∧
          (∀ e, e ∈ kept ↔
            e < H_test.m ∧ (R_rot.ends.getD e (0, 0)).1 < nB ∧ (R_rot.ends.getD e (0, 0)).2 < nB) ∧
          (∀ e j, eIdx e = some j ↔ ∃ hj : j < kept.length, kept[j]'hj = e) ∧
          P_0 = R_rot.toPosRot.filterEdges nB id id kept eIdx ∧
          P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.toMap.eulerChar = 2⌝ *
        posRotBufAssn p0Buf nB H_test.m P_0

/-- Helper: `filtRotOf R.rot (eIdxArrPrefix R.ends nB R.m' H.m)` agrees with `(filterEdges ...).rot`. -/
private lemma filterEdges_rot_eq (R : RotationSystem) (nB mH : ℕ) (_hmH : mH ≤ R.m') :
    let kept := keptEdgesPrefix R.ends nB mH
    let eIdx := eIdxFun R.ends nB R.m' mH
    let P_0 := R.toPosRot.filterEdges nB id id kept eIdx
    P_0.rot = (List.range nB).map (filtRotOf R.rot (eIdxArrPrefix R.ends nB R.m' mH)) := by
  intro kept eIdx P_0
  simp only [P_0, PosRot.filterEdges, RotationSystem.toPosRot, id_eq]
  congr 1; funext u
  unfold filtRotOf eIdx eIdxFun
  congr 1; funext d
  dsimp only
  split_ifs <;> rfl

private lemma filterEdges_ends_eq (R : RotationSystem) (nB mH : ℕ) :
    let kept := keptEdgesPrefix R.ends nB mH
    let eIdx := eIdxFun R.ends nB R.m' mH
    let P_0 := R.toPosRot.filterEdges nB id id kept eIdx
    P_0.ends = keptEndsPrefix R.ends nB mH := by
  simp [PosRot.filterEdges, RotationSystem.toPosRot, keptEndsPrefix]

private theorem heap_disj_ico_posRotBufAssn {p0Buf nB mH a n : ℕ} {P_0 : PosRot}
    (hV : P_0.IsValid) {h : Heap} {c : ℤ}
    (hh : posRotBufAssn p0Buf nB mH P_0 h c)
    (hdisj : p0Buf + p0BufSpace nB mH ≤ a ∨ a + n ≤ p0Buf) :
    ∀ x ∈ Set.Ico a (a + n), h x = none := by
  unfold posRotBufAssn at hh
  have hsp : p0BufSpace nB mH = 2 * nB + 11 * mH + 5 := rfl
  obtain ⟨hb1, hb2, _, _, _, rfl, _, h11, h12⟩ := hh
  obtain ⟨hb1a, hb1b, _, _, _, rfl, _, h21, h22⟩ := h11
  obtain ⟨hb2a, hb2b, _, _, _, rfl, _, h31, h32⟩ := h21
  obtain ⟨hb3a, hb3b, _, _, _, rfl, _, h41, h42⟩ := h31
  obtain ⟨hb4a, hb4b, _, _, _, rfl, _, h51, h52⟩ := h41
  obtain ⟨hb5a, hb5b, _, _, _, rfl, _, h61, h62⟩ := h51
  obtain ⟨hb6a, hb6b, _, _, _, rfl, _, h71, h72⟩ := h61
  obtain ⟨hb7a, hb7b, _, _, _, rfl, _, h81, h82⟩ := h71
  obtain ⟨hb8a, hb8b, _, _, _, rfl, _, h91, h92⟩ := h81
  obtain ⟨hb9a, hb9b, _, _, _, rfl, _, h101, h102⟩ := h91
  obtain ⟨hb10a, hb10b, _, _, _, rfl, _, h111, h112⟩ := h101
  obtain ⟨hb11a, hb11b, _, _, _, rfl, _, h121, h122⟩ := h111
  obtain ⟨⟨hPn, hPm⟩, rfl, _⟩ := h121
  have hle_e : (edgeCells P_0.ends).length = 2 * P_0.m := by
    rw [length_edgeCells, hV.ends_len]; wr_omega
  have hle_off : (posRotOffsets P_0).length = nB + 1 := by
    rw [posRotOffsets, length_offsets, hPn]
  have hle_flat : P_0.rot.flatten.length = 2 * P_0.m := by
    rw [hV.rot_perm.length_eq, List.length_range]
  have hle_nx : (posRotNextList P_0).length = 2 * P_0.m := by simp [posRotNextList]
  have hle_pr : (posRotPrevList P_0).length = 2 * P_0.m := by simp [posRotPrevList]
  have hle_og : (posRotOrigList P_0).length = 2 * P_0.m := by simp [posRotOrigList]
  have hd_u : ∀ {x y : Heap} {z : ℕ}, x z = none → y z = none → (x.union y) z = none :=
    fun hx hy => by rw [Heap.union_apply_of_none hx]; exact hy
  intro x hx
  refine hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rfl
  · exact heap_disj_ico_list h122 (by wr_omega) x hx
  · exact heap_disj_ico_block h112 (by wr_omega) x hx
  · exact heap_disj_ico_list h102 (by wr_omega) x hx
  · exact heap_disj_ico_list h92 (by wr_omega) x hx
  · exact heap_disj_ico_block h82 (by wr_omega) x hx
  · exact heap_disj_ico_list h72 (by wr_omega) x hx
  · exact heap_disj_ico_block h62 (by wr_omega) x hx
  · exact heap_disj_ico_list h52 (by wr_omega) x hx
  · exact heap_disj_ico_block h42 (by wr_omega) x hx
  · exact heap_disj_ico_list h32 (by wr_omega) x hx
  · exact heap_disj_ico_block h22 (by wr_omega) x hx
  · exact heap_disj_ico_block h12 (by wr_omega) x hx

private theorem heap_disj_ico_incAssn {o nb ed a n : ℕ} {H : Graph} (hHs : H.IsSimple)
    {h : Heap} {c : ℤ} (hh : Wram.incAssn o nb ed H h c)
    (hdo : o + (H.n + 1) ≤ a ∨ a + n ≤ o)
    (hdnb : nb + 2 * H.m ≤ a ∨ a + n ≤ nb)
    (hded : ed + 2 * H.m ≤ a ∨ a + n ≤ ed) :
    ∀ x ∈ Set.Ico a (a + n), h x = none := by
  rw [wram_incAssn_eq_planarity hHs] at hh
  unfold incArrays at hh
  have hlo : (incOffsets H).length = H.n + 1 := length_incOffsets H
  have hlnb : (incNbrs H).length = 2 * H.m := length_incNbrs hHs
  have hled : (incEdges H).length = 2 * H.m := (length_incEdges_eq_incNbrs H).trans hlnb
  exact heap_disj_ico_star hh
    (fun h1 c1 h1' => heap_disj_ico_star h1'
      (fun _ _ h' => heap_disj_ico_list h' (by rw [hlo]; exact hdo))
      (fun _ _ h' => heap_disj_ico_list h' (by rw [hlnb]; exact hdnb)))
    (fun _ _ h' => heap_disj_ico_list h' (by rw [hled]; exact hded))

private lemma split_p0Buf_free (p0Buf nB mH m' : ℕ) (hm' : m' ≤ nB + mH + 4) :
    Assn.free p0Buf (p0BufSpace nB mH) =
    Assn.free p0Buf (mH + mH) *
    Assn.free (p0Buf + 2 * mH) (nB + 1) *
    Assn.free (p0Buf + 2 * mH + nB + 1) (2 * mH) *
    Assn.free (p0Buf + 4 * mH + nB + 1) (2 * mH) *
    Assn.free (p0Buf + 6 * mH + nB + 1) (2 * mH) *
    Assn.free (p0Buf + 8 * mH + nB + 1) (2 * mH) *
    Assn.free (p0Buf + 10 * mH + nB + 1) m' *
    Assn.free (p0Buf + 10 * mH + nB + 1 + m') (nB + mH + 4 - m') := by
  have hsp : p0BufSpace nB mH = 2 * nB + 11 * mH + 5 := rfl
  have h1 := free_split_add2 p0Buf (2 * mH) (2 * nB + 9 * mH + 5)
  have h2 := free_split_add2 (p0Buf + 2 * mH) (nB + 1) (nB + 9 * mH + 4)
  have h3 := free_split_add2 (p0Buf + 2 * mH + nB + 1) (2 * mH) (nB + 7 * mH + 4)
  have h4 := free_split_add2 (p0Buf + 4 * mH + nB + 1) (2 * mH) (nB + 5 * mH + 4)
  have h5 := free_split_add2 (p0Buf + 6 * mH + nB + 1) (2 * mH) (nB + 3 * mH + 4)
  have h6 := free_split_add2 (p0Buf + 8 * mH + nB + 1) (2 * mH) (nB + mH + 4)
  have h7 := free_split_add2 (p0Buf + 10 * mH + nB + 1) m' (nB + mH + 4 - m')
  conv_lhs =>
    rw [show p0BufSpace nB mH = 2 * mH + (2 * nB + 9 * mH + 5) by wr_omega, h1,
      show 2 * nB + 9 * mH + 5 = (nB + 1) + (nB + 9 * mH + 4) by wr_omega, h2,
      show p0Buf + 2 * mH + (nB + 1) = p0Buf + 2 * mH + nB + 1 by wr_omega,
      show nB + 9 * mH + 4 = 2 * mH + (nB + 7 * mH + 4) by wr_omega, h3,
      show p0Buf + 2 * mH + nB + 1 + 2 * mH = p0Buf + 4 * mH + nB + 1 by wr_omega,
      show nB + 7 * mH + 4 = 2 * mH + (nB + 5 * mH + 4) by wr_omega, h4,
      show p0Buf + 4 * mH + nB + 1 + 2 * mH = p0Buf + 6 * mH + nB + 1 by wr_omega,
      show nB + 5 * mH + 4 = 2 * mH + (nB + 3 * mH + 4) by wr_omega, h5,
      show p0Buf + 6 * mH + nB + 1 + 2 * mH = p0Buf + 8 * mH + nB + 1 by wr_omega,
      show nB + 3 * mH + 4 = 2 * mH + (nB + mH + 4) by wr_omega, h6,
      show p0Buf + 8 * mH + nB + 1 + 2 * mH = p0Buf + 10 * mH + nB + 1 by wr_omega,
      show nB + mH + 4 = m' + (nB + mH + 4 - m') by wr_omega, h7,
      show Assn.free p0Buf (2 * mH) = Assn.free p0Buf (mH + mH) by rw [show 2 * mH = mH + mH by wr_omega]]
  ac_rfl

private theorem se_unpack_planarity_fail {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {s : Stmt} {Q : Outcome → Regs → Assn} {pre post : List Assn}
    {ok hPl : ℕ} {H : Graph} (hok : ok = 0)
    (hsub : ¬ H.EmbedsIn 2 True → SE w p names l c (pre ++ post) s Q) :
    SE w p names l c (pre ++
      (if ok = 0 then ⌜¬ H.EmbedsIn 2 True⌝
       else ⨆ R : RotationSystem,
         ⌜R.Contains H ∧ R.IsSphereEmbedding ∧
           R.n' ≤ max H.n 2 ∧ R.m' ≤ H.m + max H.n 2⌝ * rotSystem hPl R) :: post) s Q := by
  unfold SE at hsub ⊢
  intro st ω hp hf cr hpre hd hin hok_a hw
  rw [ite_pos' hok] at hpre
  have hrew : (pre ++ ⌜¬ H.EmbedsIn 2 True⌝ :: post).prod =
      ⌜¬ H.EmbedsIn 2 True⌝ * (pre ++ post).prod := by
    simp only [List.prod_append, List.prod_cons]; ac_rfl
  rw [hrew] at hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hpre_r, hpure_rest⟩ := hpre
  obtain ⟨hp_h, hrest_h, cp, crest, _, rfl, rfl, ⟨hnp, rfl, rfl⟩, hrest⟩ := hpure_rest
  rw [Heap.empty_union] at hd12 hd hin hok_a
  rw [Int.zero_add]
  exact hsub hnp st ω (h1.union hrest_h) hf (c1 + crest)
    ⟨h1, hrest_h, c1, crest, hd12, rfl, rfl, hpre_r, hrest⟩
    hd hin hok_a hw

private theorem se_unpack_planarity_ok {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {s : Stmt} {Q : Outcome → Regs → Assn} {pre post : List Assn}
    {ok hPl : ℕ} {H : Graph} (hok : ok ≠ 0)
    (hsub : ∀ (R : RotationSystem) (pEnds pOrig pOff pRot : ℕ),
      R.Contains H → R.IsSphereEmbedding →
      R.n' ≤ max H.n 2 → R.m' ≤ H.m + max H.n 2 →
      SE w p names l c (pre ++
        [Assn.list hPl [R.n', R.m', pEnds, pOrig, pOff, pRot],
         Assn.list pEnds (edgeCells R.ends),
         Assn.list pOrig (R.isOrig.map Bool.toNat),
         Assn.list pOff R.rotOffsets,
         Assn.list pRot R.rot.flatten] ++ post) s Q) :
    SE w p names l c (pre ++
      (if ok = 0 then ⌜¬ H.EmbedsIn 2 True⌝
       else ⨆ R : RotationSystem,
         ⌜R.Contains H ∧ R.IsSphereEmbedding ∧
           R.n' ≤ max H.n 2 ∧ R.m' ≤ H.m + max H.n 2⌝ * rotSystem hPl R) :: post) s Q := by
  unfold SE at hsub ⊢
  intro st ω hp hf cr hpre hd hin hok_a hw
  rw [ite_neg' hok] at hpre
  have hrew : (pre ++ (⨆ R : RotationSystem,
      ⌜R.Contains H ∧ R.IsSphereEmbedding ∧
        R.n' ≤ max H.n 2 ∧ R.m' ≤ H.m + max H.n 2⌝ * rotSystem hPl R) :: post).prod =
      ⨆ (R : RotationSystem) (pEnds : ℕ) (pOrig : ℕ) (pOff : ℕ) (pRot : ℕ),
        ⌜R.Contains H ∧ R.IsSphereEmbedding ∧
          R.n' ≤ max H.n 2 ∧ R.m' ≤ H.m + max H.n 2⌝ *
        (pre ++ [Assn.list hPl [R.n', R.m', pEnds, pOrig, pOff, pRot],
          Assn.list pEnds (edgeCells R.ends),
          Assn.list pOrig (R.isOrig.map Bool.toNat),
          Assn.list pOff R.rotOffsets,
          Assn.list pRot R.rot.flatten] ++ post).prod := by
    unfold rotSystem
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      Assn.iSup_mul, Assn.mul_iSup]
    congr 1; funext R; congr 1; funext pEnds; congr 1; funext pOrig; congr 1; funext pOff; congr 1; funext pRot
    ac_rfl
  rw [hrew] at hpre
  simp only [Assn.mul_iSup, Assn.iSup_apply] at hpre
  obtain ⟨R, pEnds, pOrig, pOff, pRot, hpre'⟩ := hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hpre_r, hpure_rest⟩ := hpre'
  obtain ⟨hp_h, hrest_h, cp, crest, _, rfl, rfl, ⟨⟨hRC, hRSph, hRn, hRm⟩, rfl, rfl⟩, hrest⟩ := hpure_rest
  rw [Heap.empty_union] at hd12 hd hin hok_a
  rw [Int.zero_add]
  exact hsub R pEnds pOrig pOff pRot hRC hRSph hRn hRm st ω (h1.union hrest_h) hf (c1 + crest)
    ⟨h1, hrest_h, c1, crest, hd12, rfl, rfl, hpre_r, hrest⟩
    hd hin hok_a hw

private theorem planarityAndFilterCore_meets {w : ℕ} {p : Program} {f planP filtEP filtLP bldP : ℕ}
    (hproc : p.procs[f]? = some (planarityAndFilter planP filtEP filtLP bldP))
    (hplan : Meets w p planP ((planaritySpec w).withCost fun G _ => 7500 * (G.n + G.m + 1)))
    (hfiltE : Meets w p filtEP ((filterRotEdgesSpec w).withCost fun x _ => 95 * x.2.1 + 35))
    (hfiltL : Meets w p filtLP ((filterRotListsSpec w).withCost fun x _ => 100 * x.2.2.1 + 185 * x.1.m' + 55))
    (hbld : Meets w p bldP ((buildNextPrevOrigSpec w).withCost fun P _ => 100 * P.n + 185 * P.m + 55)) :
    Meets w p f ((planarityAndFilterCoreSpec w).withCost fun x _ =>
      8200 * (x.2.2.1 + x.2.2.2.2.2.m + 2)) := by
  sep_enter ⟨S, B, nB, vOld, vNew, H_test⟩ with
    hS hΩ4 hB hH hhPl hp0Buf hdo hdnb hded hdp0 h4m hw4
  have hHn : H_test.n = nB + 1 := hH.2.1
  have hHs : H_test.IsSimple := hH.1
  have hsp_eq : p0BufSpace nB H_test.m = 2 * nB + 11 * H_test.m + 5 := rfl
  have hhPl' : hPl + planaritySpace H_test.n H_test.m < 2 ^ w := by rw [hHn]; exact hhPl
  sep_apply (wram_incAssn_eq_planarity hHs o nb ed)
  sep_apply (show Assn.free hPl (planaritySpace (nB + 1) H_test.m) =
      Assn.free hPl (planaritySpace H_test.n H_test.m) by rw [hHn])
  sep_step from H_test -- ok := planP(o, nb, ed, nB + 1, mH, hPl)
  sep_step -- if ok == 0
  · -- Branch `ok = 0`: non-planar ⇒ `S.HasProperCross`.
    refine se_unpack_planarity_fail (pre := [_, _]) (post := []) hcond fun hnp => ?_
    have hcross : S.HasProperCross := diskTestGraph_not_planar_implies_cross hS hΩ4 hB hH hnp
    sep_apply (wram_incAssn_eq_planarity hHs o nb ed).symm
    sep_apply (Assn.free_le_block (a := p0Buf) (n := p0BufSpace nB H_test.m))
    sep_run
    simp only [↓reduceIte]
    sep_entail
  · -- Branch `ok ≠ 0` (`ok = 1`): planar, unpack `R_rot` and `rotSystem hPl R_rot`.
    refine se_unpack_planarity_ok (pre := [_, _]) (post := []) hcond
      fun R_rot pEnds pOrig pOff pRot hRC hRSph hRn_le hRm_le => ?_
    have hRV : R_rot.IsValid := hRSph.1
    have hRm_pos : 0 < R_rot.m' := hRV.1
    have hRends_len : R_rot.ends.length = R_rot.m' := hRV.2.1
    have hRends_ec : (edgeCells R_rot.ends).length = 2 * R_rot.ends.length := by
      rw [length_edgeCells]; wr_omega
    have hRrot_len : R_rot.rot.length = R_rot.n' := hRV.2.2.2.1
    have hRoff_len : R_rot.rotOffsets.length = R_rot.n' + 1 := length_offsets R_rot.n' _
    have hRflat_len : R_rot.rot.flatten.length = 2 * R_rot.m' := by
      rw [hRV.2.2.2.2.2.2.2.length_eq, List.length_range]
    have hHm_le : H_test.m ≤ R_rot.m' := hRC.2.1
    have hnB_le : nB ≤ R_rot.n' := by have := hRC.1; wr_omega
    have hRm_bound : R_rot.m' ≤ nB + H_test.m + 4 := by wr_omega
    sep_words
    sep_apply (split_p0Buf_free p0Buf nB H_test.m R_rot.m' hRm_bound)
    sep_step with hpEnds; subst hpEnds
    sep_step with hpOff; subst hpOff
    sep_step with hpRot; subst hpRot
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- p0Ends..eIdx
    sep_step from (R_rot.ends, H_test.m, nB) -- m0 := filtEP(...)
    wr_set kept := keptEdgesPrefix R_rot.ends nB H_test.m
    wr_set eIdxArr := eIdxArrPrefix R_rot.ends nB R_rot.m' H_test.m
    wr_set eIdx := eIdxFun R_rot.ends nB R_rot.m' H_test.m
    wr_set P_0 := R_rot.toPosRot.filterEdges nB id id kept eIdx
    have hkept_nd : kept.Nodup := keptEdgesPrefix_nodup R_rot.ends nB H_test.m
    have hkept_iff : ∀ e, e ∈ kept ↔
        e < H_test.m ∧ (R_rot.ends.getD e (0, 0)).1 < nB ∧ (R_rot.ends.getD e (0, 0)).2 < nB :=
      fun _ => mem_keptEdgesPrefix_iff
    have heIdx_some : ∀ e j, eIdx e = some j ↔ ∃ hj : j < kept.length, kept[j]'hj = e :=
      fun e j => eIdxFun_some_iff hHm_le e j
    have hfh := diskTestGraph_filter_hub hS hΩ4 hB hH hRC hRSph hkept_nd hkept_iff heIdx_some
    obtain ⟨hP0_val, hP0_cl, hP0_χ, hP0_n, _⟩ := hfh
    have hP0_m : P_0.m = kept.length := rfl
    have hP0_m_le : P_0.m ≤ H_test.m := length_keptEdgesPrefix_le R_rot.ends nB H_test.m
    have hP0_rot_eq : P_0.rot = (List.range nB).map (filtRotOf R_rot.rot eIdxArr) :=
      filterEdges_rot_eq R_rot nB H_test.m hHm_le
    have hP0_ends_eq : P_0.ends = keptEndsPrefix R_rot.ends nB H_test.m :=
      filterEdges_ends_eq R_rot nB H_test.m
    have hfilt_eq : ∀ u < nB, P_0.rot.getD u [] = filtRotOf R_rot.rot eIdxArr u := by
      intro u hu
      rw [hP0_rot_eq, List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
    have hstart_filt : start (filtRotOf R_rot.rot eIdxArr) nB = 2 * P_0.m := by
      have h1 := posRot_start_eq_two_m hP0_val
      rw [hP0_n] at h1
      rw [← h1]
      unfold start; congr 1
      apply List.ext_getElem (by simp)
      intro u hu _
      simp only [List.length_map, List.length_range] at hu
      simp only [List.getElem_map, List.getElem_range]
      rw [hfilt_eq u hu]
    have hcode_le : ∀ d < 2 * R_rot.m', eIdxArr.getD (d / 2) 0 ≤ 2 * H_test.m := by
      intro d _
      have ⟨_, hs⟩ := eIdxArrPrefix_getD (ends := R_rot.ends) (nB := nB) (m' := R_rot.m')
        (e := d / 2) hHm_le
      have hkept_le : (keptEdgesPrefix R_rot.ends nB H_test.m).length ≤ H_test.m :=
        length_keptEdgesPrefix_le R_rot.ends nB H_test.m
      wr_set v := (eIdxArrPrefix R_rot.ends nB R_rot.m' H_test.m).getD (d / 2) 0
      change v ≤ 2 * H_test.m
      rcases Nat.eq_zero_or_pos v with hz | hpos
      · wr_omega
      · obtain ⟨hj, _⟩ := (hs (v - 1)).mp (by wr_omega)
        wr_omega
    have hoff_eq : offsets nB (filtRotOf R_rot.rot eIdxArr) = posRotOffsets P_0 := by
      unfold posRotOffsets; rw [hP0_n]
      apply List.ext_getElem (by simp [length_offsets])
      intro i hi _
      rw [length_offsets] at hi
      rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
        offsets_getD _ (by wr_omega), offsets_getD _ (by wr_omega)]
      unfold start; congr 1
      apply List.ext_getElem (by simp)
      intro u hu _
      simp only [List.length_map, List.length_range] at hu
      simp only [List.getElem_map, List.getElem_range]
      rw [hfilt_eq u (by wr_omega)]
    have htgt_eq : targets nB (filtRotOf R_rot.rot eIdxArr) = P_0.rot.flatten := by
      rw [posRot_flatten_eq_targets hP0_val, hP0_n]
      unfold targets
      apply congrArg List.flatten
      apply List.ext_getElem (by simp)
      intro u hu _
      simp only [List.length_map, List.length_range] at hu
      simp only [List.getElem_map, List.getElem_range]
      rw [hfilt_eq u hu]
    have heIdx_len : eIdxArr.length = R_rot.m' := length_eIdxArrPrefix R_rot.ends nB R_rot.m' H_test.m
    sep_apply (show Assn.list (p0Buf + 10 * H_test.m + nB + 1)
        (eIdxArrPrefix R_rot.ends nB R_rot.ends.length H_test.m) =
        Assn.list (p0Buf + 10 * H_test.m + nB + 1) eIdxArr by rw [hRends_len])
    sep_step from (R_rot, eIdxArr, nB, 2 * H_test.m) -- d2 := filtLP(...)
    have hrot_split :
        Assn.list (p0Buf + 2 * H_test.m + nB + 1)
          (Wram.padList (2 * H_test.m) (targets nB (filtRotOf R_rot.rot eIdxArr))) =
        Assn.list (p0Buf + 2 * H_test.m + nB + 1) P_0.rot.flatten *
        Assn.free (p0Buf + 2 * H_test.m + nB + 1 + 2 * P_0.m) (2 * H_test.m - 2 * P_0.m) := by
      rw [htgt_eq, Wram.padList, Assn.list_append,
        hP0_val.rot_perm.length_eq, List.length_range]
      rfl
    have hsplit_2m : ∀ a,
        Assn.free a (2 * H_test.m) =
        Assn.free a (2 * P_0.m) * Assn.free (a + 2 * P_0.m) (2 * H_test.m - 2 * P_0.m) := fun a => by
      conv_lhs => rw [show 2 * H_test.m = 2 * P_0.m + (2 * H_test.m - 2 * P_0.m) by wr_omega]
      exact free_split_add2 _ _ _
    sep_apply (congrArg (Assn.list (p0Buf + 2 * H_test.m)) hoff_eq)
    sep_apply hrot_split
    sep_apply (hsplit_2m (p0Buf + 4 * H_test.m + nB + 1))
    sep_apply (hsplit_2m (p0Buf + 6 * H_test.m + nB + 1))
    sep_apply (hsplit_2m (p0Buf + 8 * H_test.m + nB + 1))
    -- offset table fits in a word
    have hp0Off_n : p0Off + P_0.n + 1 < 2 ^ w := by rw [show P_0.n = nB from hP0_n]; wr_omega
    sep_step from P_0 -- x := bldP(...)
    have hends_split :
        Assn.list p0Buf (Wram.padList (H_test.m + H_test.m)
          (edgeCells (keptEndsPrefix R_rot.ends nB H_test.m))) =
        Assn.list p0Buf (edgeCells P_0.ends) *
        Assn.free (p0Buf + 2 * P_0.m) (2 * H_test.m - 2 * P_0.m) := by
      rw [← hP0_ends_eq, Wram.padList, Assn.list_append, length_edgeCells, hP0_val.ends_len]
      rw [show P_0.m + P_0.m = 2 * P_0.m by wr_omega, show H_test.m + H_test.m = 2 * H_test.m by wr_omega]
      rfl
    have heidx_blk :
        Assn.list (p0Buf + 10 * H_test.m + nB + 1) eIdxArr *
        Assn.free (p0Buf + 10 * H_test.m + nB + 1 + R_rot.m') (nB + H_test.m + 4 - R_rot.m') ≤
        Assn.block (p0Buf + 10 * H_test.m + nB + 1) (nB + H_test.m + 4) := by
      have hcat : Assn.list (p0Buf + 10 * H_test.m + nB + 1) eIdxArr *
          Assn.free (p0Buf + 10 * H_test.m + nB + 1 + R_rot.m') (nB + H_test.m + 4 - R_rot.m') =
          Assn.list (p0Buf + 10 * H_test.m + nB + 1)
            (eIdxArr ++ List.replicate (nB + H_test.m + 4 - R_rot.m') 0) := by
        rw [Assn.list_append, heIdx_len]; rfl
      rw [hcat]
      exact Assn.list_le_block (by simp [heIdx_len]; wr_omega)
    sep_apply (wram_incAssn_eq_planarity hHs o nb ed).symm
    sep_apply hends_split
    sep_apply (Assn.free_le_block (p0Buf + 2 * P_0.m) (2 * H_test.m - 2 * P_0.m))
    sep_apply (Assn.free_le_block (p0Buf + 2 * H_test.m + nB + 1 + 2 * P_0.m) (2 * H_test.m - 2 * P_0.m))
    sep_apply (Assn.free_le_block (p0Buf + 4 * H_test.m + nB + 1 + 2 * P_0.m) (2 * H_test.m - 2 * P_0.m))
    sep_apply (Assn.free_le_block (p0Buf + 6 * H_test.m + nB + 1 + 2 * P_0.m) (2 * H_test.m - 2 * P_0.m))
    sep_apply (Assn.free_le_block (p0Buf + 8 * H_test.m + nB + 1 + 2 * P_0.m) (2 * H_test.m - 2 * P_0.m))
    sep_apply heidx_blk
    sep_step -- return m0 + 1
    unfold posRotBufAssn
    sep_exists P_0, R_rot, kept, eIdx

theorem planarityAndFilter_meets {w : ℕ} {p : Program} {f planP filtEP filtLP bldP : ℕ}
    (hproc : p.procs[f]? = some (planarityAndFilter planP filtEP filtLP bldP))
    (hplan : Meets w p planP ((planaritySpec w).withCost fun G _ => 7500 * (G.n + G.m + 1)))
    (hfiltE : Meets w p filtEP ((filterRotEdgesSpec w).withCost fun x _ => 95 * x.2.1 + 35))
    (hfiltL : Meets w p filtLP ((filterRotListsSpec w).withCost fun x _ => 100 * x.2.2.1 + 185 * x.1.m' + 55))
    (hbld : Meets w p bldP ((buildNextPrevOrigSpec w).withCost fun P _ => 100 * P.n + 185 * P.m + 55)) :
    Meets w p f ((planarityAndFilterSpec w).withCost fun x _ =>
      8200 * (x.2.2.1 + x.2.2.2.2.2.m + 2)) := by
  obtain ⟨body, hbody, hcore_tri⟩ := planarityAndFilterCore_meets hproc hplan hfiltE hfiltL hbld
  refine ⟨body, hbody, fun ⟨S, B, nB, vOld, vNew, H_test⟩ args => ?_⟩
  unfold planarityAndFilterSpec Spec.withCost
  dsimp only
  intro st ω hp hf cr hpre hd hin hok hw
  obtain ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, rfl, hreg, hpre_c⟩ := hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hpre_i, hcost⟩ := hpre_c
  simp only [Assn.iSup_apply] at hpre_i
  obtain ⟨o, nb, ed, hPl, p0Buf, hpre_i⟩ := hpre_i
  obtain ⟨hpa, hpb, cpa, cpb, hdpab, rfl, rfl, hp1, hfree_p0⟩ := hpre_i
  obtain ⟨hpa1, hpa2, cpa1, cpa2, hdpa12, rfl, rfl, hp2, hfree_hPl⟩ := hp1
  obtain ⟨hp2a, hp2b, cp2a, cp2b, hdp2ab, rfl, rfl, hpure, hinc⟩ := hp2
  obtain ⟨⟨rfl, hS, hΩ4, hB, hH, hhPl, hp0Buf, hdo, hdnb, hded, hdp0, h4m, hw4⟩, rfl, rfl⟩ := hpure
  have hHn : H_test.n = nB + 1 := hH.2.1
  have hHs : H_test.IsSimple := hH.1
  have hsp_eq : p0BufSpace nB H_test.m = 2 * nB + 11 * H_test.m + 5 := rfl
  let Qpost : Outcome → Regs → Assn := fun oc _ =>
    (planarityAndFilterCoreSpec w).post (S, B, nB, vOld, vNew, H_test)
      [o, nb, ed, nB, H_test.m, hPl, p0Buf] oc.value
  have hbase : Tri w p
      (fun ρ =>
        (⌜ρ = argRegs [o, nb, ed, nB, H_test.m, hPl, p0Buf]⌝ *
          Wram.incAssn o nb ed H_test *
          Assn.free p0Buf (p0BufSpace nB H_test.m) *
          $ (↑(8200 * (nB + H_test.m + 2)))) *
        Assn.free hPl (planaritySpace (nB + 1) H_test.m))
      body Qpost := by
    have ht := hcore_tri (S, B, nB, vOld, vNew, H_test) [o, nb, ed, nB, H_test.m, hPl, p0Buf]
    refine Tri.conseq ht (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)
    dsimp only [planarityAndFilterCoreSpec, planarityAndFilterSpec, Spec.withCost]
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine le_trans ?_ (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le
      (le_iSup_of_le o <| le_iSup_of_le nb <| le_iSup_of_le ed <|
       le_iSup_of_le hPl <| le_iSup_of_le p0Buf le_rfl) le_rfl))
    have hp' : [o, nb, ed, nB, H_test.m, hPl, p0Buf] = [o, nb, ed, nB, H_test.m, hPl, p0Buf] ∧
        S.IsValid ∧ 4 ≤ S.sites.length ∧ IsLinkedBag S.graph S.sites.toFinset B 4 ∧
        IsDiskTestGraph S B nB vOld vNew H_test ∧
        hPl + planaritySpace (nB + 1) H_test.m < 2 ^ w ∧
        p0Buf + p0BufSpace nB H_test.m < 2 ^ w ∧
        (hPl + planaritySpace (nB + 1) H_test.m ≤ o ∨ o + nB + 2 ≤ hPl) ∧
        (hPl + planaritySpace (nB + 1) H_test.m ≤ nb ∨ nb + 2 * H_test.m ≤ hPl) ∧
        (hPl + planaritySpace (nB + 1) H_test.m ≤ ed ∨ ed + 2 * H_test.m ≤ hPl) ∧
        (hPl + planaritySpace (nB + 1) H_test.m ≤ p0Buf ∨ p0Buf + p0BufSpace nB H_test.m ≤ hPl) ∧
        4 * H_test.m + 4 < 2 ^ w ∧ 4 < 2 ^ w :=
      ⟨rfl, hS, hΩ4, hB, hH, hhPl, hp0Buf, hdo, hdnb, hded, hdp0, h4m, hw4⟩
    have hp_one : (⌜[o, nb, ed, nB, H_test.m, hPl, p0Buf] = [o, nb, ed, nB, H_test.m, hPl, p0Buf] ∧
        S.IsValid ∧ 4 ≤ S.sites.length ∧ IsLinkedBag S.graph S.sites.toFinset B 4 ∧
        IsDiskTestGraph S B nB vOld vNew H_test ∧
        hPl + planaritySpace (nB + 1) H_test.m < 2 ^ w ∧
        p0Buf + p0BufSpace nB H_test.m < 2 ^ w ∧
        (hPl + planaritySpace (nB + 1) H_test.m ≤ o ∨ o + nB + 2 ≤ hPl) ∧
        (hPl + planaritySpace (nB + 1) H_test.m ≤ nb ∨ nb + 2 * H_test.m ≤ hPl) ∧
        (hPl + planaritySpace (nB + 1) H_test.m ≤ ed ∨ ed + 2 * H_test.m ≤ hPl) ∧
        (hPl + planaritySpace (nB + 1) H_test.m ≤ p0Buf ∨ p0Buf + p0BufSpace nB H_test.m ≤ hPl) ∧
        4 * H_test.m + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ : Assn) = 1 := by
      funext h c; apply propext
      show (_ ∧ h = Heap.empty ∧ c = 0) ↔ (h = Heap.empty ∧ c = 0)
      simp only [hp', true_and]
    rw [hp_one, one_mul]
    exact le_of_eq (by ac_rfl)
  have hQ_disj : ∀ oc ρ h c, Qpost oc ρ h c →
      ∀ x ∈ Set.Ico hPl (hPl + planaritySpace (nB + 1) H_test.m), h x = none := by
    intro oc ρ h c hh
    dsimp only [Qpost, planarityAndFilterCoreSpec] at hh
    simp only [Assn.iSup_apply] at hh
    obtain ⟨o', nb', ed', hPl', p0Buf', hh⟩ := hh
    obtain ⟨h1', h2', _, _, _, rfl, _, hP1, hP2⟩ := hh
    obtain ⟨h1a', h1b', _, _, _, rfl, _, hpure', hinc'⟩ := hP1
    obtain ⟨heq, rfl, _⟩ := hpure'
    injection heq with ho' htl; injection htl with hnb' htl; injection htl with hed' htl
    injection htl with _ htl; injection htl with _ htl; injection htl with hhPl' htl
    injection htl with hp0' _
    subst ho'; subst hnb'; subst hed'; subst hhPl'; subst hp0'
    rw [Heap.empty_union]
    intro x hx
    rw [Heap.union_apply_of_none
      (heap_disj_ico_incAssn hHs hinc' (by wr_omega) (by wr_omega) (by wr_omega) x hx)]
    split_ifs at hP2 with hv0
    · exact heap_disj_ico_star hP2 (fun _ _ hp => heap_disj_ico_pure hp)
        (fun _ _ hb => heap_disj_ico_block hb (by wr_omega)) x hx
    · simp only [Assn.iSup_apply] at hP2
      obtain ⟨P_0, R_rot, kept, eIdx, hP2⟩ := hP2
      have ⟨_, _, _, _, _, _, _, hp_pure, _⟩ := hP2
      exact heap_disj_ico_star hP2 (fun _ _ hp => heap_disj_ico_pure hp)
        (fun _ _ hbuf => heap_disj_ico_posRotBufAssn hp_pure.1.2.2.2.2.2.2.2.1 hbuf (by wr_omega)) x hx
  have hrec := tri_recover_block hbase hQ_disj
  have hpre_rec :
      ((⌜st.regs = argRegs [o, nb, ed, nB, H_test.m, hPl, p0Buf]⌝ *
          Wram.incAssn o nb ed H_test *
          Assn.free p0Buf (p0BufSpace nB H_test.m) *
          $ (↑(8200 * (nB + H_test.m + 2)))) *
        Assn.free hPl (planaritySpace (nB + 1) H_test.m))
      (h1a.union ((((Heap.empty.union hp2b).union hpa2).union hpb).union h2))
      (c1a + (0 + cp2b + cpa2 + cpb + c2)) := by
    have heq_assn :
        ⌜st.regs = argRegs [o, nb, ed, nB, H_test.m, hPl, p0Buf]⌝ *
          ((Wram.incAssn o nb ed H_test * Assn.free hPl (planaritySpace (nB + 1) H_test.m) *
            Assn.free p0Buf (p0BufSpace nB H_test.m)) *
           $ (↑(8200 * (nB + H_test.m + 2)))) =
        (⌜st.regs = argRegs [o, nb, ed, nB, H_test.m, hPl, p0Buf]⌝ *
          Wram.incAssn o nb ed H_test *
          Assn.free p0Buf (p0BufSpace nB H_test.m) *
          $ (↑(8200 * (nB + H_test.m + 2)))) *
        Assn.free hPl (planaritySpace (nB + 1) H_test.m) := by ac_rfl
    rw [← heq_assn, Heap.empty_union]
    rw [Heap.empty_union] at hd1ab hd12 hdpa12 hdpab
    exact ⟨h1a, ((hp2b.union hpa2).union hpb).union h2, c1a, cp2b + cpa2 + cpb + c2,
      hd1ab, rfl, by wr_omega, hreg,
      ⟨(hp2b.union hpa2).union hpb, h2, cp2b + cpa2 + cpb, c2, hd12, rfl, rfl,
        ⟨hp2b.union hpa2, hpb, cp2b + cpa2, cpb, hdpab, rfl, rfl,
          ⟨hp2b, hpa2, cp2b, cpa2, hdpa12, rfl, rfl, hinc, hfree_hPl⟩, hfree_p0⟩, hcost⟩⟩
  have hpost : ∀ oc ρ,
      Qpost oc ρ * Assn.block hPl (planaritySpace (nB + 1) H_test.m) ≤
      (planarityAndFilterSpec w).post (S, B, nB, vOld, vNew, H_test)
        [o, nb, ed, nB, H_test.m, hPl, p0Buf] oc.value := by
    intro oc _ h c hh
    dsimp only [Qpost, planarityAndFilterCoreSpec, planarityAndFilterSpec] at hh ⊢
    obtain ⟨h1', h2', c1', c2', hd12', rfl, rfl, hq, hblk⟩ := hh
    simp only [Assn.iSup_apply] at hq ⊢
    obtain ⟨o', nb', ed', hPl', p0Buf', hq⟩ := hq
    refine ⟨o', nb', ed', hPl', p0Buf', ?_⟩
    obtain ⟨ha, hb, ca, cb, hdab, rfl, rfl, h1a', h2b⟩ := hq
    obtain ⟨ha1, ha2, ca1, ca2, hda12, rfl, rfl, hpure', hinc'⟩ := h1a'
    obtain ⟨heq, rfl, rfl⟩ := hpure'
    have ⟨_, _, _, hhPl_eq, _⟩ : o = o' ∧ nb = nb' ∧ ed = ed' ∧ hPl = hPl' ∧ p0Buf = p0Buf' := by
      simpa using heq
    subst hhPl_eq
    have hd_all : Heap.Disjoint (Heap.empty.union ha2) h2' := (Heap.disjoint_union_left.mp hd12').1
    have hd_ab2 : Heap.Disjoint hb h2' := (Heap.disjoint_union_left.mp hd12').2
    refine ⟨(Heap.empty.union ha2).union h2', hb, ca2 + c2', cb,
      Heap.disjoint_union_left.mpr ⟨hdab, hd_ab2.symm⟩,
      by rw [Heap.union_assoc, Heap.union_comm hd_ab2]; exact (Heap.union_assoc _ _ _).symm, by wr_omega,
      ⟨Heap.empty.union ha2, h2', ca2, c2', hd_all, rfl, rfl,
        ⟨Heap.empty, ha2, 0, ca2, Heap.disjoint_empty_left _, rfl, by wr_omega,
          ⟨heq, rfl, rfl⟩, hinc'⟩, hblk⟩, h2b⟩
  exact (Tri.conseq hrec (fun _ => Assn.le_mul_gc _) (fun oc ρ => (hpost oc ρ).trans (Assn.le_mul_gc _)))
    st ω _ hf _ hpre_rec hd hin hok hw

end MinorDecomp
