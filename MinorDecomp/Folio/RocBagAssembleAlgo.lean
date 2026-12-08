module

public import MinorDecomp.Folio.RocBagAssembleMath
public import MinorDecomp.Folio.RocBagHelpers
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Bag assembly Word-RAM program for the rows-or-clique step of Lemma 14.1 (`RocBagAssembleAlgo`)

This file implements the deterministic Word-RAM procedures that assemble the bag graph `J_u` and
renumbered parent separator `S_u_ren` at each bag `u` during the postorder pass of **the
rows-or-clique step of Lemma 14.1** (Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026).

To keep total assembly time across all `k` bags linear in `∑_u (|B_u| + |ownedE_u| + |S_u| +
∑_{c ∈ ch(u)} (H_c.size + |S_c|))`, a single reusable array `posBuf[0..G.n - 1]` (initialized to
all zeros once before the postorder loop) is populated on `B_u` by `rocPosInit` and cleared back to
all zeros on `B_u` by `rocPosReset` after each bag, never scanning all of `0..G.n - 1` per bag.

## Exported procedures (`rocBagAssembleMod`)
- `rocPosInit` / `rocPosReset`: populate and clear `posBuf` on `B_u` in `O(|B_u|)` steps.
- `rocMapViaPos`: map `S_u ⊆ B_u` to `S_u.map B_u.idxOf` in `O(|S_u|)` steps.
- `rocEmitCtxEdges`: emit `edgeCells (rocBagCtxEdges G B_u ownedE_u)` in `O(|ownedE_u|)` steps.
- `rocEmitOneChild` / `rocEmitAllChildren`: remap child bounded graphs `H_c` into `J_u`'s edge
  buffer via `rocChVertMap` in `O(∑_c (H_c.m + 1))` steps.
- `rocCopyChildSeps`: copy child separators `S_c` (`c ∈ C_u`) from the global separator CSR into
  bag `u`'s local child-separator CSR `(scOffPtr, scValPtr)` (matching `bagDescAssn`).
- `rocComputeChBases`: collect `chGPtrArr` and compute `rocChBases`, `J_u.n`, and `∑_c H_c.m` in
  `O(|C_u|)` steps.
- `rocAssembleBag`: top-level bag assembler reading the 13-word bag descriptor header at `descPtr`
  and writing `S_u_ren` and `J_u.encode`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Reusable vertex-position buffer (`rocPosInit`, `rocPosReset`, `rocMapViaPos`) -/

/-- Partial position table: `pos[v] = (B.take k).idxOf v` if `v ∈ B.take k`, else `0`. -/
def bagPosList (n : ℕ) (B : List ℕ) (k : ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ B.take k then (B.take k).idxOf v else 0

theorem bagPosList_length (n : ℕ) (B : List ℕ) (k : ℕ) : (bagPosList n B k).length = n := by
  simp [bagPosList]

theorem bagPosList_zero (n : ℕ) (B : List ℕ) : bagPosList n B 0 = List.replicate n 0 := by
  apply List.ext_getElem <;> simp [bagPosList]

theorem bagPosList_getElem_of_mem {n : ℕ} {B : List ℕ} {v : ℕ} (hv : v < n) (hmem : v ∈ B) :
    (bagPosList n B B.length)[v]'(by rw [bagPosList_length]; exact hv) = B.idxOf v := by
  simp [bagPosList, hmem]

private lemma bagPosList_set_succ {n : ℕ} {B : List ℕ} (hnd : B.Nodup)
    {k : ℕ} (hk : k < B.length) :
    (bagPosList n B k).set (B[k]'hk) k = bagPosList n B (k + 1) := by
  have htake_nd : (B.take (k + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
  apply List.ext_getElem
  · simp [bagPosList_length]
  · intro v hv1 hv2
    have hvn : v < n := by simpa [bagPosList_length] using hv2
    by_cases hveq : B[k]'hk = v
    · subst hveq
      rw [List.getElem_set_self]
      simp only [bagPosList, List.getElem_map, List.getElem_range]
      have hmem : B[k]'hk ∈ B.take (k + 1) := by
        rw [List.take_succ_eq_append_getElem hk]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      simp only [hmem, ↓reduceIte]
      have hget : (B.take (k + 1))[k]'(by simp; wr_omega) = B[k]'hk := List.getElem_take
      rw [← hget]
      exact (List.Nodup.idxOf_getElem htake_nd k (by simp; wr_omega)).symm
    · rw [List.getElem_set_ne hveq]
      simp only [bagPosList, List.getElem_map, List.getElem_range]
      by_cases hmem : v ∈ B.take k
      · have hmem1 : v ∈ B.take (k + 1) := by
          rw [List.take_succ_eq_append_getElem hk]; exact List.mem_append_left _ hmem
        simp only [hmem, hmem1, ↓reduceIte]
        have hidx_lt : (B.take k).idxOf v < (B.take k).length := List.idxOf_lt_length_of_mem hmem
        have htake_eq := List.take_succ_eq_append_getElem hk
        have hget_v : (B.take (k + 1))[(B.take k).idxOf v]'(by simp at hidx_lt ⊢; wr_omega) = v := by
          simp only [htake_eq, List.getElem_append_left hidx_lt, List.getElem_idxOf hidx_lt]
        conv_rhs => rw [← hget_v]
        exact (List.Nodup.idxOf_getElem htake_nd _ _).symm
      · have hnot1 : v ∉ B.take (k + 1) := by
          rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]
          rintro (h | h)
          · exact hmem h
          · exact hveq h.symm
        simp only [hmem, hnot1, ↓reduceIte]

/-- Partial clearing table: `pos[v] = B.idxOf v` if `v ∈ B.drop k`, else `0`. -/
private def bagPosClear (n : ℕ) (B : List ℕ) (k : ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ B.drop k then B.idxOf v else 0

private lemma bagPosClear_length (n : ℕ) (B : List ℕ) (k : ℕ) : (bagPosClear n B k).length = n := by
  simp [bagPosClear]

private lemma bagPosClear_zero (n : ℕ) (B : List ℕ) :
    bagPosClear n B 0 = bagPosList n B B.length := by
  apply List.ext_getElem <;> simp [bagPosClear, bagPosList]

private lemma bagPosClear_all (n : ℕ) (B : List ℕ) :
    bagPosClear n B B.length = List.replicate n 0 := by
  apply List.ext_getElem <;> simp [bagPosClear]

private lemma bagPosClear_set_succ {n : ℕ} {B : List ℕ} (hnd : B.Nodup)
    {k : ℕ} (hk : k < B.length) :
    (bagPosClear n B k).set (B[k]'hk) 0 = bagPosClear n B (k + 1) := by
  apply List.ext_getElem
  · simp [bagPosClear_length]
  · intro v hv1 hv2
    have hvn : v < n := by simpa [bagPosClear_length] using hv2
    by_cases hveq : B[k]'hk = v
    · subst hveq
      rw [List.getElem_set_self]
      simp only [bagPosClear, List.getElem_map, List.getElem_range]
      have hnot : B[k]'hk ∉ B.drop (k + 1) := by
        intro hmem
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
        rw [List.getElem_drop] at hget
        have hlt : k + 1 + j < B.length := by simp at hj; wr_omega
        have hEq := (List.Nodup.getElem_inj_iff hnd).mp hget
        wr_omega
      simp only [hnot, ↓reduceIte]
    · rw [List.getElem_set_ne hveq]
      simp only [bagPosClear, List.getElem_map, List.getElem_range]
      have hdrop : B.drop k = (B[k]'hk) :: B.drop (k + 1) := List.drop_eq_getElem_cons hk
      have hiff : v ∈ B.drop k ↔ v ∈ B.drop (k + 1) := by
        rw [hdrop, List.mem_cons]
        exact ⟨fun h => h.resolve_left (Ne.symm hveq), Or.inr⟩
      by_cases hm : v ∈ B.drop (k + 1)
      · have hm0 : v ∈ B.drop k := hiff.mpr hm
        simp only [hm0, hm, ↓reduceIte]
      · have hm0 : v ∉ B.drop k := fun h => hm (hiff.mp h)
        simp only [hm0, hm, ↓reduceIte]

/-- Populate `posBuf[B[i]] := i` for `i = 0 .. bLen - 1`. -/
wram_def rocPosInit (bPtr, bLen, posBuf) {
  for i in 0 .. bLen {
    v := mem[bPtr + i]
    mem[posBuf + v] := i
  }
  return 0
}

/-- Named input for `rocPosInitSpec` and `rocPosResetSpec`. -/
structure RocPosBufInput where
  n : ℕ
  B : List ℕ
  hnd : B.Nodup
  bPtr : ℕ
  posBuf : ℕ

/-- Cost of `rocPosInit` / `rocPosReset`. -/
def rocPosBufCost (bLen : ℕ) : ℕ := 40 * bLen + 30

/-- Specification of `rocPosInit`. -/
def rocPosInitSpec (w : ℕ) : Spec RocPosBufInput where
  pre := fun inp args =>
    ⌜args = [inp.bPtr, inp.B.length, inp.posBuf] ∧
      (∀ v ∈ inp.B, v < inp.n) ∧
      inp.bPtr + inp.B.length < 2 ^ w ∧
      inp.posBuf + inp.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.bPtr inp.B *
    Assn.list inp.posBuf (List.replicate inp.n 0) *
    $ (rocPosBufCost inp.B.length : ℤ)
  post := fun inp args v =>
    ⌜args = [inp.bPtr, inp.B.length, inp.posBuf] ∧ v = 0⌝ *
    Assn.list inp.bPtr inp.B *
    Assn.list inp.posBuf (bagPosList inp.n inp.B inp.B.length)

theorem rocPosInit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocPosInit) :
    Meets w p f (rocPosInitSpec w) := by
  sep_enter ⟨n, B, hnd, bPtr, posBuf⟩ with hBlt hbW hpW hw1
  sep_apply (congrArg (Assn.list posBuf) (bagPosList_zero n B).symm)
  sep_for (fun i (v0 : ℕ) =>
    ⟨[bPtr, B.length, posBuf, i, v0], i ≤ B.length,
     (30 * (B.length - i) + 12 : ℤ),
     [Assn.list bPtr B, Assn.list posBuf (bagPosList n B i)]⟩) with v0
  · have hpos_len : (bagPosList n B i).length = n := bagPosList_length n B i
    have hv_lt : B[i]'hhi < n := hBlt _ (List.getElem_mem hhi)
    sep_words
    sep_step -- v := mem[bPtr + i]
    sep_step -- mem[posBuf + v] := i
    rw [bagPosList_set_succ hnd hhi]
  · sep_step -- return 0
  · unfold rocPosBufCost; wr_omega

/-- Clear `posBuf[B[i]] := 0` for `i = 0 .. bLen - 1`, restoring `List.replicate n 0`. -/
wram_def rocPosReset (bPtr, bLen, posBuf) {
  for i in 0 .. bLen {
    v := mem[bPtr + i]
    mem[posBuf + v] := 0
  }
  return 0
}

/-- Specification of `rocPosReset`. -/
def rocPosResetSpec (w : ℕ) : Spec RocPosBufInput where
  pre := fun inp args =>
    ⌜args = [inp.bPtr, inp.B.length, inp.posBuf] ∧
      (∀ v ∈ inp.B, v < inp.n) ∧
      inp.bPtr + inp.B.length < 2 ^ w ∧
      inp.posBuf + inp.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.bPtr inp.B *
    Assn.list inp.posBuf (bagPosList inp.n inp.B inp.B.length) *
    $ (rocPosBufCost inp.B.length : ℤ)
  post := fun inp args v =>
    ⌜args = [inp.bPtr, inp.B.length, inp.posBuf] ∧ v = 0⌝ *
    Assn.list inp.bPtr inp.B *
    Assn.list inp.posBuf (List.replicate inp.n 0)

theorem rocPosReset_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocPosReset) :
    Meets w p f (rocPosResetSpec w) := by
  sep_enter ⟨n, B, hnd, bPtr, posBuf⟩ with hBlt hbW hpW hw1
  sep_apply (congrArg (Assn.list posBuf) (bagPosClear_zero n B).symm)
  sep_for (fun i (v0 : ℕ) =>
    ⟨[bPtr, B.length, posBuf, i, v0], i ≤ B.length,
     (30 * (B.length - i) + 12 : ℤ),
     [Assn.list bPtr B, Assn.list posBuf (bagPosClear n B i)]⟩) with v0
  · have hpos_len : (bagPosClear n B i).length = n := bagPosClear_length n B i
    have hv_lt : B[i]'hhi < n := hBlt _ (List.getElem_mem hhi)
    sep_words
    sep_step -- v := mem[bPtr + i]
    sep_step -- mem[posBuf + v] := 0
    rw [bagPosClear_set_succ hnd hhi]
  · rw [bagPosClear_all]
    sep_step -- return 0
  · unfold rocPosBufCost; wr_omega

/-- Map every vertex in `S` (`⊆ B`) via `posBuf` into `outPtr[0..S.length - 1]`. -/
wram_def rocMapViaPos (sPtr, sLen, posBuf, outPtr) {
  for i in 0 .. sLen {
    v := mem[sPtr + i]
    pv := mem[posBuf + v]
    mem[outPtr + i] := pv
  }
  return 0
}

/-- Named input for `rocMapViaPosSpec`. -/
structure RocMapViaPosInput where
  n : ℕ
  B : List ℕ
  S : List ℕ
  sPtr : ℕ
  posBuf : ℕ
  outPtr : ℕ

/-- Cost of `rocMapViaPos`. -/
def rocMapViaPosCost (sLen : ℕ) : ℕ := 50 * sLen + 35

/-- Specification of `rocMapViaPos`. -/
def rocMapViaPosSpec (w : ℕ) : Spec RocMapViaPosInput where
  pre := fun inp args =>
    ⌜args = [inp.sPtr, inp.S.length, inp.posBuf, inp.outPtr] ∧
      (∀ v ∈ inp.B, v < inp.n) ∧
      (∀ v ∈ inp.S, v ∈ inp.B) ∧
      inp.sPtr + inp.S.length < 2 ^ w ∧
      inp.posBuf + inp.n < 2 ^ w ∧
      inp.outPtr + inp.S.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.sPtr inp.S *
    Assn.list inp.posBuf (bagPosList inp.n inp.B inp.B.length) *
    Assn.free inp.outPtr inp.S.length *
    $ (rocMapViaPosCost inp.S.length : ℤ)
  post := fun inp args v =>
    ⌜args = [inp.sPtr, inp.S.length, inp.posBuf, inp.outPtr] ∧ v = 0⌝ *
    Assn.list inp.sPtr inp.S *
    Assn.list inp.posBuf (bagPosList inp.n inp.B inp.B.length) *
    Assn.list inp.outPtr (inp.S.map fun x => inp.B.idxOf x)

theorem rocMapViaPos_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocMapViaPos) :
    Meets w p f (rocMapViaPosSpec w) := by
  sep_enter ⟨n, B, S, sPtr, posBuf, outPtr⟩ with hBlt hSsub hsW hpW hoW hw1
  have hfree0 : Assn.free outPtr S.length = Assn.list outPtr (List.replicate S.length 0) := rfl
  sep_apply hfree0
  sep_for (fun i (st : ℕ × ℕ) =>
    let cur := (S.take i).map (fun x => B.idxOf x) ++ List.replicate (S.length - i) 0
    ⟨[sPtr, S.length, posBuf, outPtr, i, st.1, st.2], i ≤ S.length,
     (40 * (S.length - i) + 12 : ℤ),
     [Assn.list sPtr S, Assn.list posBuf (bagPosList n B B.length), Assn.list outPtr cur]⟩)
    with ⟨v0, pv0⟩
  · have hpos_len : (bagPosList n B B.length).length = n := bagPosList_length n B B.length
    have hv_mem : S[i]'hhi ∈ B := hSsub _ (List.getElem_mem hhi)
    have hv_lt : S[i]'hhi < n := hBlt _ hv_mem
    have hcur_len : ((S.take i).map (fun x => B.idxOf x) ++ List.replicate (S.length - i) 0).length =
        S.length := by simp; wr_omega
    have hpos_get := bagPosList_getElem_of_mem hv_lt hv_mem
    sep_words
    sep_step -- v := mem[sPtr + i]
    sep_step -- pv := mem[posBuf + v]
    rw [hpv, hpos_get]
    sep_step -- mem[outPtr + i] := pv
    have hset : (((S.take i).map (fun x => B.idxOf x) ++ List.replicate (S.length - i) 0).set i
        (B.idxOf (S[i]'hhi))) =
        (S.take (i + 1)).map (fun x => B.idxOf x) ++ List.replicate (S.length - (i + 1)) 0 := by
      have hlen_p : ((S.take i).map (fun x => B.idxOf x)).length = i := by simp; wr_omega
      have hrep : List.replicate (S.length - i) 0 = 0 :: List.replicate (S.length - (i + 1)) 0 := by
        rw [show S.length - i = (S.length - (i + 1)) + 1 by wr_omega, List.replicate_succ]
      rw [hrep, List.set_append, hlen_p]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
      rw [List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton, List.append_assoc]
      rfl
    rw [hset]
  · simp only [List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_step -- return 0
  · simp only [Nat.sub_zero]
    unfold rocMapViaPosCost; wr_omega

/-- In-place specification of `rocMapViaPos`: when `outPtr = sPtr`, overwrites `S` in place with
`S.map B.idxOf`. -/
def rocMapViaPosInPlaceSpec (w : ℕ) : Spec RocMapViaPosInput where
  pre := fun inp args =>
    ⌜args = [inp.sPtr, inp.S.length, inp.posBuf, inp.sPtr] ∧
      (∀ v ∈ inp.B, v < inp.n) ∧
      (∀ v ∈ inp.S, v ∈ inp.B) ∧
      inp.sPtr + inp.S.length < 2 ^ w ∧
      inp.posBuf + inp.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.sPtr inp.S *
    Assn.list inp.posBuf (bagPosList inp.n inp.B inp.B.length) *
    $ (rocMapViaPosCost inp.S.length : ℤ)
  post := fun inp args v =>
    ⌜args = [inp.sPtr, inp.S.length, inp.posBuf, inp.sPtr] ∧ v = 0⌝ *
    Assn.list inp.sPtr (inp.S.map fun x => inp.B.idxOf x) *
    Assn.list inp.posBuf (bagPosList inp.n inp.B inp.B.length)

theorem rocMapViaPos_meets_inPlace {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocMapViaPos) :
    Meets w p f (rocMapViaPosInPlaceSpec w) := by
  sep_enter ⟨n, B, S, sPtr, posBuf, _outPtr⟩ with hBlt hSsub hsW hpW hw1
  sep_for (fun i (st : ℕ × ℕ) =>
    let cur := (S.take i).map (fun x => B.idxOf x) ++ S.drop i
    ⟨[sPtr, S.length, posBuf, sPtr, i, st.1, st.2], i ≤ S.length,
     (40 * (S.length - i) + 12 : ℤ),
     [Assn.list sPtr cur, Assn.list posBuf (bagPosList n B B.length)]⟩)
    with ⟨v0, pv0⟩
  · have hpos_len : (bagPosList n B B.length).length = n := bagPosList_length n B B.length
    have hv_mem : S[i]'hhi ∈ B := hSsub _ (List.getElem_mem hhi)
    have hv_lt : S[i]'hhi < n := hBlt _ hv_mem
    have hlen_p : ((S.take i).map (fun x => B.idxOf x)).length = i := by simp; wr_omega
    have hcur_len : ((S.take i).map (fun x => B.idxOf x) ++ S.drop i).length = S.length := by
      simp; wr_omega
    have hcur_get : ((S.take i).map (fun x => B.idxOf x) ++ S.drop i)[i]'(by wr_omega) = S[i]'hhi := by
      simp [List.getElem_append_right, show i + (i - min i S.length) = i by wr_omega]
    have hpos_get := bagPosList_getElem_of_mem hv_lt hv_mem
    sep_words
    sep_step -- v := mem[sPtr + i]
    rw [hv, hcur_get]
    sep_step -- pv := mem[posBuf + v]
    rw [hpv, hpos_get]
    sep_step -- mem[outPtr + i] := pv
    have hset : (((S.take i).map (fun x => B.idxOf x) ++ S.drop i).set i (B.idxOf (S[i]'hhi))) =
        (S.take (i + 1)).map (fun x => B.idxOf x) ++ S.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hhi, List.set_append, hlen_p]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
      rw [List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton, List.append_assoc]
      rfl
    rw [hset]
  · simp only [List.take_length, List.drop_length, List.append_nil]
    sep_step -- return 0
  · simp only [Nat.sub_zero]
    unfold rocMapViaPosCost; wr_omega

private lemma offsets_map_eq (deg : ℕ) (f : ℕ → List ℕ) (g : ℕ → ℕ) :
    offsets deg (fun i => (f i).map g) = offsets deg f := by
  have hst : ∀ j, start (fun i => (f i).map g) j = start f j := by
    intro j; induction j with
    | zero => simp [start]
    | succ j _ => simp [start]
  unfold offsets; simp [hst]

private lemma targets_map_eq (deg : ℕ) (f : ℕ → List ℕ) (g : ℕ → ℕ) :
    targets deg (fun i => (f i).map g) = (targets deg f).map g := by
  unfold targets
  rw [List.map_flatMap]

/-! ## Section 2: Emitting context and child edges (`rocEmitCtxEdges`, `rocEmitOneChild`, `rocEmitAllChildren`) -/

private lemma edgeCells_getElem_pair (L : List (ℕ × ℕ)) {k : ℕ} (hk : k < L.length) :
    (edgeCells L)[k + k]'(by rw [length_edgeCells]; wr_omega) = (L[k]'hk).1 ∧
    (edgeCells L)[k + k + 1]'(by rw [length_edgeCells]; wr_omega) = (L[k]'hk).2 := by
  induction L generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    cases k with
    | zero => simp [edgeCells]
    | succ k' =>
      have hk' : k' < tl.length := by simpa using hk
      have h := ih hk'
      change (hd.1 :: hd.2 :: edgeCells tl)[k' + 1 + (k' + 1)]'_ = tl[k'].1 ∧
        (hd.1 :: hd.2 :: edgeCells tl)[k' + 1 + (k' + 1) + 1]'_ = tl[k'].2
      exact ⟨by simpa [show k' + 1 + (k' + 1) = k' + k' + 2 by wr_omega] using h.1,
        by simpa [show k' + 1 + (k' + 1) + 1 = k' + k' + 1 + 2 by wr_omega] using h.2⟩

private lemma edgeCells_append (L₁ L₂ : List (ℕ × ℕ)) :
    edgeCells (L₁ ++ L₂) = edgeCells L₁ ++ edgeCells L₂ := by
  induction L₁ with
  | nil => rfl
  | cons hd tl ih => simp [edgeCells]

/-- Emit remapped owned context edges `edgeCells (rocBagCtxEdges G B ownedE)` at `outPtr`,
returning `outPtr + 2 * oeLen`. -/
wram_def rocEmitCtxEdges (gPtr, oePtr, oeLen, posBuf, outPtr) {
  for i in 0 .. oeLen {
    eid := mem[oePtr + i]
    u := mem[gPtr + 2 + eid + eid]
    v := mem[gPtr + 2 + eid + eid + 1]
    pu := mem[posBuf + u]
    pv := mem[posBuf + v]
    mem[outPtr + i + i] := pu
    mem[outPtr + i + i + 1] := pv
  }
  return outPtr + oeLen + oeLen
}

/-- Named input for `rocEmitCtxEdgesSpec`. -/
structure RocEmitCtxEdgesInput where
  G : Graph
  B : List ℕ
  ownedE : List ℕ
  gPtr : ℕ
  oePtr : ℕ
  posBuf : ℕ
  outPtr : ℕ

/-- Cost of `rocEmitCtxEdges`. -/
def rocEmitCtxEdgesCost (oeLen : ℕ) : ℕ := 90 * oeLen + 45

/-- Specification of `rocEmitCtxEdges`. -/
def rocEmitCtxEdgesSpec (w : ℕ) : Spec RocEmitCtxEdgesInput where
  pre := fun inp args =>
    ⌜args = [inp.gPtr, inp.oePtr, inp.ownedE.length, inp.posBuf, inp.outPtr] ∧
      (∀ v ∈ inp.B, v < inp.G.n) ∧
      (∀ eid ∈ inp.ownedE, eid < inp.G.m ∧
        (inp.G.edges.getD eid (0, 0)).1 ∈ inp.B ∧ (inp.G.edges.getD eid (0, 0)).2 ∈ inp.B) ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.oePtr + inp.ownedE.length < 2 ^ w ∧
      inp.posBuf + inp.G.n < 2 ^ w ∧
      inp.outPtr + 2 * inp.ownedE.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.oePtr inp.ownedE *
    Assn.list inp.posBuf (bagPosList inp.G.n inp.B inp.B.length) *
    Assn.free inp.outPtr (2 * inp.ownedE.length) *
    $ (rocEmitCtxEdgesCost inp.ownedE.length : ℤ)
  post := fun inp args v =>
    ⌜args = [inp.gPtr, inp.oePtr, inp.ownedE.length, inp.posBuf, inp.outPtr] ∧
      v = inp.outPtr + 2 * inp.ownedE.length⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.oePtr inp.ownedE *
    Assn.list inp.posBuf (bagPosList inp.G.n inp.B inp.B.length) *
    Assn.list inp.outPtr (edgeCells (rocBagCtxEdges inp.G inp.B inp.ownedE))

theorem rocEmitCtxEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocEmitCtxEdges) :
    Meets w p f (rocEmitCtxEdgesSpec w) := by
  sep_enter ⟨G, B, ownedE, gPtr, oePtr, posBuf, outPtr⟩ with hBlt hOE hgW hoeW hpW hoW hw2
  have hG_split : Assn.list gPtr G.encode =
      (gPtr ↦ G.n) * ((gPtr + 1) ↦ G.m) * Assn.list (gPtr + 2) (edgeCells G.edges) := by
    simpa [Nat.add_assoc] using Wram.list_encode_eq gPtr G
  have hfree0 : Assn.free outPtr (2 * ownedE.length) =
      Assn.list outPtr (List.replicate (2 * ownedE.length) 0) := rfl
  sep_apply hG_split
  sep_apply hfree0
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let cur := edgeCells (rocBagCtxEdges G B (ownedE.take i)) ++
      List.replicate (2 * (ownedE.length - i)) 0
    ⟨[gPtr, oePtr, ownedE.length, posBuf, outPtr, i, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     i ≤ ownedE.length,
     (75 * (ownedE.length - i) + 20 : ℤ),
     [(gPtr ↦ G.n), ((gPtr + 1) ↦ G.m), Assn.list (gPtr + 2) (edgeCells G.edges),
      Assn.list oePtr ownedE, Assn.list posBuf (bagPosList G.n B B.length),
      Assn.list outPtr cur]⟩) with ⟨eid0, u0, v0, pu0, pv0⟩
  · wr_set eid := ownedE[i]'hhi
    have heid_ok := hOE eid (List.getElem_mem hhi)
    have heid_lt : eid < G.edges.length := heid_ok.1
    have hget_ed : G.edges.getD eid (0, 0) = G.edges[eid]'heid_lt := List.getD_eq_getElem _ _ heid_lt
    have hu_mem : (G.edges[eid]'heid_lt).1 ∈ B := by rw [← hget_ed]; exact heid_ok.2.1
    have hv_mem : (G.edges[eid]'heid_lt).2 ∈ B := by rw [← hget_ed]; exact heid_ok.2.2
    have hu_lt : (G.edges[eid]'heid_lt).1 < G.n := hBlt _ hu_mem
    have hv_lt : (G.edges[eid]'heid_lt).2 < G.n := hBlt _ hv_mem
    have hec_len : (edgeCells G.edges).length = 2 * G.m := by
      rw [length_edgeCells]; unfold Graph.m; wr_omega
    have hec_e := edgeCells_getElem_pair G.edges heid_lt
    have hpos_len : (bagPosList G.n B B.length).length = G.n := bagPosList_length G.n B B.length
    have hpref_len : (edgeCells (rocBagCtxEdges G B (ownedE.take i))).length = 2 * i := by
      rw [length_edgeCells]; simp [rocBagCtxEdges]; wr_omega
    have hcur_len : (edgeCells (rocBagCtxEdges G B (ownedE.take i)) ++
        List.replicate (2 * (ownedE.length - i)) 0).length = 2 * ownedE.length := by
      rw [List.length_append, hpref_len, List.length_replicate]; wr_omega
    have hg_enc_len : G.encode.length = 2 + 2 * G.m := by
      have := graph_encode_length G; unfold Graph.m at this ⊢; wr_omega
    have hpos_u := bagPosList_getElem_of_mem hu_lt hu_mem
    have hpos_v := bagPosList_getElem_of_mem hv_lt hv_mem
    sep_words
    sep_step -- eid := mem[oePtr + i]
    sep_step -- u := mem[gPtr + 2 + eid + eid]
    sep_step -- v := mem[gPtr + 2 + eid + eid + 1]
    rw [hu, hv, hec_e.1, hec_e.2]
    sep_step -- pu := mem[posBuf + u]
    sep_step -- pv := mem[posBuf + v]
    rw [hpu, hpv, hpos_u, hpos_v]
    sep_step -- mem[outPtr + i + i] := pu
    sep_step -- mem[outPtr + i + i + 1] := pv
    have hset : (((edgeCells (rocBagCtxEdges G B (ownedE.take i)) ++
        List.replicate (2 * (ownedE.length - i)) 0).set (i + i)
          (B.idxOf (G.edges[eid]'heid_lt).1)).set (i + i + 1)
          (B.idxOf (G.edges[eid]'heid_lt).2)) =
        edgeCells (rocBagCtxEdges G B (ownedE.take (i + 1))) ++
          List.replicate (2 * (ownedE.length - (i + 1))) 0 := by
      have hrep : List.replicate (2 * (ownedE.length - i)) 0 =
          0 :: 0 :: List.replicate (2 * (ownedE.length - (i + 1))) 0 := by
        rw [show 2 * (ownedE.length - i) = (2 * (ownedE.length - (i + 1)) + 1) + 1 by wr_omega,
          List.replicate_succ, List.replicate_succ]
      rw [hrep, List.set_append, hpref_len]
      have h1 : ¬ (i + i < 2 * i) := by wr_omega
      have h2 : i + i - 2 * i = 0 := by wr_omega
      simp only [h1, h2, ↓reduceIte, List.set_cons_zero]
      rw [List.set_append, hpref_len]
      have h3 : ¬ (i + i + 1 < 2 * i) := by wr_omega
      have h4 : i + i + 1 - 2 * i = 1 := by wr_omega
      simp only [h3, h4, ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
      rw [List.take_succ_eq_append_getElem hhi]
      unfold rocBagCtxEdges
      rw [List.map_append, List.map_singleton, edgeCells_append, List.append_assoc]
      dsimp only [eid] at hget_ed ⊢
      rw [hget_ed]
      simp only [edgeCells, List.flatMap_singleton, List.cons_append, List.nil_append]
    rw [hset]
  · simp only [List.take_length, Nat.sub_self, Nat.mul_zero, List.replicate_zero, List.append_nil]
    sep_apply hG_split.symm
    sep_step -- return outPtr + oeLen + oeLen
  · simp only [Nat.sub_zero]
    unfold rocEmitCtxEdgesCost; wr_omega

/-- Emit remapped edges of one child graph `H` into `outPtr[0..2*H.m - 1]`, returning `outPtr + 2*H.m`. -/
wram_def rocEmitOneChild (scPtr, scLen, hPtr, base, posBuf, outPtr) {
  hm := mem[hPtr + 1]
  for e in 0 .. hm {
    u := mem[hPtr + 2 + e + e]
    v := mem[hPtr + 2 + e + e + 1]
    if u < scLen {
      sv := mem[scPtr + u]
      ru := mem[posBuf + sv]
    } else {
      ru := base + (u - scLen)
    }
    if v < scLen {
      sv := mem[scPtr + v]
      rv := mem[posBuf + sv]
    } else {
      rv := base + (v - scLen)
    }
    mem[outPtr + e + e] := ru
    mem[outPtr + e + e + 1] := rv
  }
  return outPtr + hm + hm
}

/-- Named input for `rocEmitOneChildSpec`. -/
structure RocEmitOneChildInput where
  n : ℕ
  B : List ℕ
  sc : List ℕ
  H : Graph
  base : ℕ
  scPtr : ℕ
  hPtr : ℕ
  posBuf : ℕ
  outPtr : ℕ

/-- Cost of `rocEmitOneChild`. -/
def rocEmitOneChildCost (hm : ℕ) : ℕ := 130 * hm + 55

/-- Specification of `rocEmitOneChild`. -/
def rocEmitOneChildSpec (w : ℕ) : Spec RocEmitOneChildInput where
  pre := fun inp args =>
    ⌜args = [inp.scPtr, inp.sc.length, inp.hPtr, inp.base, inp.posBuf, inp.outPtr] ∧
      inp.H.IsValid ∧
      (∀ v ∈ inp.B, v < inp.n) ∧
      (∀ v ∈ inp.sc, v ∈ inp.B) ∧
      inp.base + (inp.H.n - inp.sc.length) < 2 ^ w ∧
      inp.scPtr + inp.sc.length < 2 ^ w ∧
      inp.hPtr + inp.H.encode.length < 2 ^ w ∧
      inp.posBuf + inp.n < 2 ^ w ∧
      inp.outPtr + 2 * inp.H.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list inp.scPtr inp.sc *
    Assn.list inp.hPtr inp.H.encode *
    Assn.list inp.posBuf (bagPosList inp.n inp.B inp.B.length) *
    Assn.free inp.outPtr (2 * inp.H.m) *
    $ (rocEmitOneChildCost inp.H.m : ℤ)
  post := fun inp args v =>
    let remapped := inp.H.edges.map fun e =>
      (rocChVertMap inp.B inp.sc inp.base e.1, rocChVertMap inp.B inp.sc inp.base e.2)
    ⌜args = [inp.scPtr, inp.sc.length, inp.hPtr, inp.base, inp.posBuf, inp.outPtr] ∧
      v = inp.outPtr + 2 * inp.H.m⌝ *
    Assn.list inp.scPtr inp.sc *
    Assn.list inp.hPtr inp.H.encode *
    Assn.list inp.posBuf (bagPosList inp.n inp.B inp.B.length) *
    Assn.list inp.outPtr (edgeCells remapped)

theorem rocEmitOneChild_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocEmitOneChild) :
    Meets w p f (rocEmitOneChildSpec w) := by
  sep_enter ⟨n, B, sc, H, base, scPtr, hPtr, posBuf, outPtr⟩
    with hHval hBlt hscSub hbaseW hscW hhW hpW hoW hw2
  have hH_split : Assn.list hPtr H.encode =
      (hPtr ↦ H.n) * ((hPtr + 1) ↦ H.m) * Assn.list (hPtr + 2) (edgeCells H.edges) := by
    simpa [Nat.add_assoc] using Wram.list_encode_eq hPtr H
  have hH_len : H.encode.length = 2 + 2 * H.m := by
    have := graph_encode_length H; unfold Graph.m at this ⊢; wr_omega
  have hfree0 : Assn.free outPtr (2 * H.m) = Assn.list outPtr (List.replicate (2 * H.m) 0) := rfl
  sep_apply hH_split
  sep_step -- hm := mem[hPtr + 1]
  sep_apply hfree0
  let fMap : ℕ × ℕ → ℕ × ℕ := fun e => (rocChVertMap B sc base e.1, rocChVertMap B sc base e.2)
  sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let cur := edgeCells ((H.edges.take e).map fMap) ++ List.replicate (2 * (H.m - e)) 0
    ⟨[scPtr, sc.length, hPtr, base, posBuf, outPtr, H.m, e,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     e ≤ H.m,
     (115 * (H.m - e) + 25 : ℤ),
     [Assn.list scPtr sc, (hPtr ↦ H.n), ((hPtr + 1) ↦ H.m),
      Assn.list (hPtr + 2) (edgeCells H.edges),
      Assn.list posBuf (bagPosList n B B.length),
      Assn.list outPtr cur]⟩) with ⟨u0, v0, sv0, ru0, rv0⟩
  · have he_lt : e < H.edges.length := hhi
    wr_set u := (H.edges[e]'he_lt).1
    wr_set v := (H.edges[e]'he_lt).2
    have hH_uv := hHval _ (List.getElem_mem he_lt)
    have hec_len : (edgeCells H.edges).length = 2 * H.m := by
      rw [length_edgeCells]; unfold Graph.m; wr_omega
    have hec_e := edgeCells_getElem_pair H.edges he_lt
    have hpos_len : (bagPosList n B B.length).length = n := bagPosList_length n B B.length
    have hpref_len : (edgeCells ((H.edges.take e).map fMap)).length = 2 * e := by
      rw [length_edgeCells]; simp; unfold Graph.m at hhi; wr_omega
    have hcur_len : (edgeCells ((H.edges.take e).map fMap) ++
        List.replicate (2 * (H.m - e)) 0).length = 2 * H.m := by
      rw [List.length_append, hpref_len, List.length_replicate]; wr_omega
    have hset_fn : ∀ (ruVal rvVal : ℕ),
        ruVal = rocChVertMap B sc base u → rvVal = rocChVertMap B sc base v →
        (((edgeCells ((H.edges.take e).map fMap) ++
            List.replicate (2 * (H.m - e)) 0).set (e + e) ruVal).set (e + e + 1) rvVal) =
          edgeCells ((H.edges.take (e + 1)).map fMap) ++
            List.replicate (2 * (H.m - (e + 1))) 0 := by
      intro ruVal rvVal hru hrv
      have hrep : List.replicate (2 * (H.m - e)) 0 =
          0 :: 0 :: List.replicate (2 * (H.m - (e + 1))) 0 := by
        rw [show 2 * (H.m - e) = (2 * (H.m - (e + 1)) + 1) + 1 by wr_omega,
          List.replicate_succ, List.replicate_succ]
      rw [hrep, List.set_append, hpref_len]
      have h1 : ¬ (e + e < 2 * e) := by wr_omega
      have h2 : e + e - 2 * e = 0 := by wr_omega
      simp only [h1, h2, ↓reduceIte, List.set_cons_zero]
      rw [List.set_append, hpref_len]
      have h3 : ¬ (e + e + 1 < 2 * e) := by wr_omega
      have h4 : e + e + 1 - 2 * e = 1 := by wr_omega
      simp only [h3, h4, ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
      rw [List.take_succ_eq_append_getElem he_lt, List.map_append, List.map_singleton,
        edgeCells_append]
      simp [edgeCells, fMap, hru, hrv, u, v]
    sep_words
    sep_step -- u := mem[hPtr + 2 + e + e]
    sep_step -- v := mem[hPtr + 2 + e + e + 1]
    rw [hu_1, hv_1, hec_e.1, hec_e.2]
    sep_step -- if u < scLen
    · have hsu_mem : sc[u]'hcond ∈ B := hscSub _ (List.getElem_mem hcond)
      have hsu_lt : sc[u]'hcond < n := hBlt _ hsu_mem
      dsimp only [u] at hsu_lt
      have hpos_su := bagPosList_getElem_of_mem hsu_lt hsu_mem
      have hru_eq : B.idxOf (sc[u]'hcond) = rocChVertMap B sc base u := by
        unfold rocChVertMap; split_ifs
        · rw [List.getD_eq_getElem _ _ hcond]
        · wr_omega
      sep_step -- flatten seq
      sep_step -- sv := mem[scPtr + u]
      rw [hsv]
      sep_step -- ru := mem[posBuf + sv]
      rw [hru, hpos_su]
      sep_step -- if v < scLen
      · have hsv_mem : sc[v]'hcond_1 ∈ B := hscSub _ (List.getElem_mem hcond_1)
        have hsv_lt : sc[v]'hcond_1 < n := hBlt _ hsv_mem
        dsimp only [v] at hsv_lt
        have hpos_sv := bagPosList_getElem_of_mem hsv_lt hsv_mem
        have hrv_eq : B.idxOf (sc[v]'hcond_1) = rocChVertMap B sc base v := by
          unfold rocChVertMap; split_ifs
          · rw [List.getD_eq_getElem _ _ hcond_1]
          · wr_omega
        sep_step -- flatten seq
        sep_step -- sv := mem[scPtr + v]
        rw [hsv_1]
        sep_step -- rv := mem[posBuf + sv]
        rw [hrv, hpos_sv]
        sep_step -- mem[outPtr + e + e] := ru
        sep_step -- mem[outPtr + e + e + 1] := rv
        rw [hset_fn _ _ hru_eq hrv_eq]
      · have hrv_eq : base + (v - sc.length) = rocChVertMap B sc base v := by
          unfold rocChVertMap; split_ifs
          · wr_omega
          · rfl
        sep_step -- rv := base + (v - scLen)
        rw [hrv]
        sep_step -- mem[outPtr + e + e] := ru
        sep_step -- mem[outPtr + e + e + 1] := rv
        rw [hset_fn _ _ hru_eq hrv_eq]
    · have hru_eq : base + (u - sc.length) = rocChVertMap B sc base u := by
        unfold rocChVertMap; split_ifs
        · wr_omega
        · rfl
      sep_step -- ru := base + (u - scLen)
      rw [hru]
      sep_step -- if v < scLen
      · have hsv_mem : sc[v]'hcond_1 ∈ B := hscSub _ (List.getElem_mem hcond_1)
        have hsv_lt : sc[v]'hcond_1 < n := hBlt _ hsv_mem
        dsimp only [v] at hsv_lt
        have hpos_sv := bagPosList_getElem_of_mem hsv_lt hsv_mem
        have hrv_eq : B.idxOf (sc[v]'hcond_1) = rocChVertMap B sc base v := by
          unfold rocChVertMap; split_ifs
          · rw [List.getD_eq_getElem _ _ hcond_1]
          · wr_omega
        sep_step -- flatten seq
        sep_step -- sv := mem[scPtr + v]
        rw [hsv]
        sep_step -- rv := mem[posBuf + sv]
        rw [hrv, hpos_sv]
        sep_step -- mem[outPtr + e + e] := ru
        sep_step -- mem[outPtr + e + e + 1] := rv
        rw [hset_fn _ _ hru_eq hrv_eq]
      · have hrv_eq : base + (v - sc.length) = rocChVertMap B sc base v := by
          unfold rocChVertMap; split_ifs
          · wr_omega
          · rfl
        sep_step -- rv := base + (v - scLen)
        rw [hrv]
        sep_step -- mem[outPtr + e + e] := ru
        sep_step -- mem[outPtr + e + e + 1] := rv
        rw [hset_fn _ _ hru_eq hrv_eq]
  · have htk : H.edges.take H.m = H.edges := List.take_length
    simp only [htk, Nat.sub_self, Nat.mul_zero, List.replicate_zero, List.append_nil]
    sep_apply hH_split.symm
    sep_step -- return outPtr + hm + hm
  · simp only [Nat.sub_zero]
    unfold rocEmitOneChildCost; wr_omega

/-- Helper: split a `List.prod` of heap assertions at index `i`. -/
theorem list_prod_split {L : List Assn} {i : ℕ} (hi : i < L.length) :
    L.prod = (L.take i).prod * L[i] * (L.drop (i + 1)).prod := by
  conv_lhs => rw [← List.take_append_drop i L, List.drop_eq_getElem_cons hi]
  rw [List.prod_append, List.prod_cons, mul_assoc]

/-- Helper: sum of child edge counts `∑_{i < k} H_i.m`. -/
def rocChEdgeSum (chGraphs : List Graph) (k : ℕ) : ℕ :=
  ((List.range k).map fun i => (chGraphs.getD i ⟨0, []⟩).m).sum

theorem rocChEdgeSum_zero (chGraphs : List Graph) : rocChEdgeSum chGraphs 0 = 0 := rfl

theorem rocChEdgeSum_succ (chGraphs : List Graph) (k : ℕ) :
    rocChEdgeSum chGraphs (k + 1) = rocChEdgeSum chGraphs k + (chGraphs.getD k ⟨0, []⟩).m := by
  unfold rocChEdgeSum
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem rocChEdgeSum_mono (chGraphs : List Graph) {a b : ℕ} (hab : a ≤ b) :
    rocChEdgeSum chGraphs a ≤ rocChEdgeSum chGraphs b := by
  induction b with
  | zero =>
    have h0 : a = 0 := by wr_omega
    rw [h0]
  | succ k ih =>
    by_cases h : a ≤ k
    · exact le_trans (ih h) (by rw [rocChEdgeSum_succ]; wr_omega)
    · have hk1 : a = k + 1 := by wr_omega
      rw [hk1]

private lemma rocChRemapEdges_take_length (B : List ℕ) (chSeps : List (List ℕ))
    (chGraphs : List Graph) (k : ℕ) :
    ((List.range k).flatMap (rocChOneEdges B chSeps chGraphs B.length)).length =
      rocChEdgeSum chGraphs k := by
  induction k with
  | zero => simp [rocChEdgeSum]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
      rocChEdgeSum_succ]
    simp [rocChOneEdges, Graph.m]

/-- Helper: slice `targets deg f` at child `i`. -/
private lemma targets_split_at (deg : ℕ) (f : ℕ → List ℕ) {i : ℕ} (hi : i < deg) :
    targets deg f = targets i f ++ f i ++ ((List.range deg).drop (i + 1)).flatMap f := by
  unfold targets
  have htk : (List.range deg).take i = List.range i := by
    apply List.ext_getElem <;> simp; wr_omega
  conv_lhs => rw [← List.take_append_drop i (List.range deg), htk,
    List.drop_eq_getElem_cons (by simp; wr_omega)]
  simp only [List.getElem_range, List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- Emit remapped edges of all `deg` child graphs into `outPtr[0..2*totM - 1]`. -/
wram_def rocEmitAllChildren (emitOneP : ℕ) (deg, scOffPtr, scValPtr, basePtr, chGPtrArr, posBuf, outPtr) {
  cur := outPtr
  for i in 0 .. deg {
    lo := mem[scOffPtr + i]
    hi := mem[scOffPtr + i + 1]
    hPtr := mem[chGPtrArr + i]
    base := mem[basePtr + i]
    cur := emitOneP(scValPtr + lo, hi - lo, hPtr, base, posBuf, cur)
    skip
  }
  return cur
}

/-- Named input for `rocEmitAllChildrenSpec`. -/
structure RocEmitAllChInput where
  n : ℕ
  B : List ℕ
  chSeps : List (List ℕ)
  chGraphs : List Graph
  chGPtrs : List ℕ
  scOffPtr : ℕ
  scValPtr : ℕ
  basePtr : ℕ
  chGPtrArr : ℕ
  posBuf : ℕ
  outPtr : ℕ

/-- Cost of `rocEmitAllChildren`. -/
def rocEmitAllChCost (deg totM : ℕ) : ℕ := 135 * totM + 115 * deg + 80

/-- Specification of `rocEmitAllChildren`. -/
def rocEmitAllChildrenSpec (w : ℕ) : Spec RocEmitAllChInput where
  pre := fun inp args =>
    let deg := inp.chGraphs.length
    let totM := rocChEdgeSum inp.chGraphs deg
    ⌜args = [deg, inp.scOffPtr, inp.scValPtr, inp.basePtr, inp.chGPtrArr, inp.posBuf, inp.outPtr] ∧
      inp.chSeps.length = deg ∧
      inp.chGPtrs.length = deg ∧
      (∀ v ∈ inp.B, v < inp.n) ∧
      (∀ sc ∈ inp.chSeps, ∀ v ∈ sc, v ∈ inp.B) ∧
      (∀ i (hi : i < deg), (inp.chGraphs[i]'hi).IsValid) ∧
      (∀ i (hi : i < deg),
        (inp.chGPtrs.getD i 0) + (inp.chGraphs[i]'hi).encode.length < 2 ^ w) ∧
      rocChBaseAt inp.B.length inp.chSeps inp.chGraphs deg < 2 ^ w ∧
      inp.scOffPtr + (deg + 1) < 2 ^ w ∧
      inp.scValPtr + start (fun i => inp.chSeps.getD i []) deg < 2 ^ w ∧
      inp.basePtr + deg < 2 ^ w ∧
      inp.chGPtrArr + deg < 2 ^ w ∧
      inp.posBuf + inp.n < 2 ^ w ∧
      inp.outPtr + 2 * totM < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.adj inp.scOffPtr inp.scValPtr deg (fun i => inp.chSeps.getD i []) *
    Assn.list inp.basePtr (rocChBases inp.B.length inp.chSeps inp.chGraphs) *
    Assn.list inp.chGPtrArr inp.chGPtrs *
    ((List.range deg).map fun i =>
      Assn.list (inp.chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list inp.posBuf (bagPosList inp.n inp.B inp.B.length) *
    Assn.free inp.outPtr (2 * totM) *
    $ (rocEmitAllChCost deg totM : ℤ)
  post := fun inp args v =>
    let deg := inp.chGraphs.length
    let totM := rocChEdgeSum inp.chGraphs deg
    ⌜args = [deg, inp.scOffPtr, inp.scValPtr, inp.basePtr, inp.chGPtrArr, inp.posBuf, inp.outPtr] ∧
      v = inp.outPtr + 2 * totM⌝ *
    Assn.adj inp.scOffPtr inp.scValPtr deg (fun i => inp.chSeps.getD i []) *
    Assn.list inp.basePtr (rocChBases inp.B.length inp.chSeps inp.chGraphs) *
    Assn.list inp.chGPtrArr inp.chGPtrs *
    ((List.range deg).map fun i =>
      Assn.list (inp.chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list inp.posBuf (bagPosList inp.n inp.B inp.B.length) *
    Assn.list inp.outPtr (edgeCells (rocChRemapEdges inp.B inp.chSeps inp.chGraphs))

theorem rocEmitAllChildren_meets {w : ℕ} {p : Program} {f emitOneP : ℕ}
    (hproc : p.procs[f]? = some (rocEmitAllChildren emitOneP))
    (hemit : Meets w p emitOneP (rocEmitOneChildSpec w)) :
    Meets w p f (rocEmitAllChildrenSpec w) := by
  sep_enter ⟨n, B, chSeps, chGraphs, chGPtrs, scOffPtr, scValPtr, basePtr, chGPtrArr, posBuf, outPtr⟩
    with hscLen hgpLen hBlt hscSub hchVal hchGW hjnW hscoW hscvW hbW hgaW hpW hoW hw2
  wr_set deg := chGraphs.length
  wr_set totM := rocChEdgeSum chGraphs deg
  let scF : ℕ → List ℕ := fun i => chSeps.getD i []
  let chAtoms : List Assn := (List.range deg).map fun i =>
    Assn.list (chGPtrs.getD i 0) (chGraphs.getD i ⟨0, []⟩).encode
  sep_apply (adj_eq scOffPtr scValPtr deg scF).symm
  sep_step -- cur := outPtr
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ) =>
    let doneM := rocChEdgeSum chGraphs i
    let doneE := (List.range i).flatMap (rocChOneEdges B chSeps chGraphs B.length)
    ⟨[deg, scOffPtr, scValPtr, basePtr, chGPtrArr, posBuf, outPtr,
      outPtr + 2 * doneM, i, st.1, st.2.1, st.2.2.1, st.2.2.2],
     i ≤ deg,
     (135 * (totM - doneM) + 95 * (deg - i) + 20 : ℤ),
     [Assn.list scOffPtr (offsets deg scF),
      Assn.list scValPtr (targets deg scF),
      Assn.list basePtr (rocChBases B.length chSeps chGraphs),
      Assn.list chGPtrArr chGPtrs,
      chAtoms.prod,
      Assn.list posBuf (bagPosList n B B.length),
      Assn.list outPtr (edgeCells doneE),
      Assn.free (outPtr + 2 * doneM) (2 * (totM - doneM))]⟩) with ⟨lo0, hi0, hP0, b0⟩
  · wr_set doneM := rocChEdgeSum chGraphs i
    wr_set doneE := (List.range i).flatMap (rocChOneEdges B chSeps chGraphs B.length)
    wr_set H := chGraphs.getD i ⟨0, []⟩
    wr_set sc := chSeps.getD i []
    wr_set base := rocChBaseAt B.length chSeps chGraphs i
    have hi_ch : i < chGraphs.length := hhi
    have hH_eq : H = chGraphs[i]'hi_ch := List.getD_eq_getElem _ _ hi_ch
    have hsc_mem : sc ∈ chSeps := by
      dsimp only [sc]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega)
    have hsc_sub : ∀ v ∈ sc, v ∈ B := hscSub sc hsc_mem
    have hH_val : H.IsValid := by rw [hH_eq]; exact hchVal i hi_ch
    have hH_W : chGPtrs.getD i 0 + H.encode.length < 2 ^ w := by rw [hH_eq]; exact hchGW i hi_ch
    have hbase_W : base + (H.n - sc.length) < 2 ^ w := by
      have hm := rocChBaseAt_mono B.length chSeps chGraphs (show i + 1 ≤ deg by wr_omega)
      rw [rocChBaseAt_succ] at hm; unfold rocChPriv at hm; dsimp only [base, H, sc]; wr_omega
    have hdone_le : doneM + H.m ≤ totM := by
      have hm := rocChEdgeSum_mono chGraphs (show i + 1 ≤ deg by wr_omega)
      rw [rocChEdgeSum_succ] at hm; exact hm
    have hsc_len : (offsets deg scF).length = deg + 1 := length_offsets deg scF
    have hlo_get : (offsets deg scF)[i]'(by wr_omega) = start scF i := by simp [offsets]
    have hhi_get : (offsets deg scF)[i + 1]'(by wr_omega) = start scF (i + 1) := by simp [offsets]
    have hstart_succ : start scF (i + 1) = start scF i + sc.length := start_succ scF i
    have hstart_le : start scF (i + 1) ≤ start scF deg := start_mono scF (by wr_omega)
    have hgp_get : chGPtrs[i]'(by wr_omega) = chGPtrs.getD i 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hbase_len : (rocChBases B.length chSeps chGraphs).length = deg :=
      rocChBases_length B.length chSeps chGraphs
    have hbase_get : (rocChBases B.length chSeps chGraphs)[i]'(by wr_omega) = base := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact rocChBases_getD B.length chSeps chGraphs hi_ch
    have hsc_split : Assn.list scValPtr (targets deg scF) =
        Assn.list scValPtr (targets i scF) *
        Assn.list (scValPtr + start scF i) sc *
        Assn.list (scValPtr + start scF i + sc.length)
          (((List.range deg).drop (i + 1)).flatMap scF) := by
      conv_lhs => rw [targets_split_at deg scF hhi, Assn.list_append, Assn.list_append]
      rw [length_targets, List.length_append, length_targets, Nat.add_assoc]
    have hch_split : chAtoms.prod =
        (chAtoms.take i).prod *
        Assn.list (chGPtrs.getD i 0) H.encode *
        (chAtoms.drop (i + 1)).prod := by
      have hlen_a : chAtoms.length = deg := by simp [chAtoms]
      have hs := list_prod_split (L := chAtoms) (i := i) (by wr_omega)
      have hget_a : chAtoms[i]'(by wr_omega) = Assn.list (chGPtrs.getD i 0) H.encode := by
        simp [chAtoms, H]
      rw [← hget_a]; exact hs
    have hfree_split : Assn.free (outPtr + 2 * doneM) (2 * (totM - doneM)) =
        Assn.free (outPtr + 2 * doneM) (2 * H.m) *
        Assn.free (outPtr + 2 * doneM + 2 * H.m) (2 * (totM - (doneM + H.m))) := by
      conv_lhs =>
        rw [show 2 * (totM - doneM) = 2 * H.m + 2 * (totM - (doneM + H.m)) by wr_omega, Assn.free_add']
    sep_words
    sep_step -- lo := mem[scOffPtr + i]
    sep_step -- hi := mem[scOffPtr + i + 1]
    sep_step -- hPtr := mem[chGPtrArr + i]
    sep_step -- base := mem[basePtr + i]
    rw [hlo_1, hhi_1, hbase_1, hlo_get, hhi_get, hgp_get, hbase_get]
    have hsc_W : scValPtr + start scF i + sc.length < 2 ^ w := by
      dsimp only [scF] at hstart_succ hstart_le ⊢; wr_omega
    sep_apply hsc_split
    sep_apply hch_split
    sep_apply hfree_split
    sep_step from ⟨n, B, sc, H, base, scValPtr + start scF i, chGPtrs.getD i 0, posBuf,
        outPtr + 2 * doneM⟩ -- cur := emitOneP(...)
    sep_apply hch_split.symm
    sep_apply hsc_split.symm
    have hdone_next : (List.range (i + 1)).flatMap (rocChOneEdges B chSeps chGraphs B.length) =
        doneE ++ rocChOneEdges B chSeps chGraphs B.length i := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen_doneE : (edgeCells doneE).length = 2 * doneM := by
      rw [length_edgeCells, rocChRemapEdges_take_length]; wr_omega
    have hjoin_e : Assn.list outPtr (edgeCells doneE) *
        Assn.list (outPtr + 2 * doneM)
          (edgeCells (H.edges.map fun e => (rocChVertMap B sc base e.1, rocChVertMap B sc base e.2))) =
        Assn.list outPtr
          (edgeCells ((List.range (i + 1)).flatMap (rocChOneEdges B chSeps chGraphs B.length))) := by
      rw [hdone_next, edgeCells_append, Assn.list_append, hlen_doneE]; rfl
    sep_apply hjoin_e
    have hsum_next : rocChEdgeSum chGraphs (i + 1) = doneM + H.m := rocChEdgeSum_succ chGraphs i
    rw [show outPtr + 2 * doneM + 2 * H.m = outPtr + 2 * rocChEdgeSum chGraphs (i + 1) by wr_omega,
      show totM - (doneM + H.m) = totM - rocChEdgeSum chGraphs (i + 1) by wr_omega]
    have hcur_eq : cur = outPtr + 2 * rocChEdgeSum chGraphs (i + 1) := by wr_omega
    rw [hcur_eq]
    sep_step -- skip
    unfold rocEmitOneChildCost; wr_omega
  · sep_apply (adj_eq scOffPtr scValPtr deg scF)
    rw [show totM - rocChEdgeSum chGraphs deg = 0 by wr_omega, Nat.mul_zero, Assn.free_zero]
    sep_step -- return cur
  · simp only [rocChEdgeSum_zero, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
      List.range_zero, List.flatMap_nil, edgeCells, Assn.list_nil, one_mul]
    rw [mul_comm _ Assn.gc]
    exact Assn.mul_le_mul_of_le (Assn.credits_le_gc (by unfold rocEmitAllChCost; wr_omega)) le_rfl

/-! ## Section 3: Copying child separators and computing child offsets (`rocCopyChildSeps`, `rocComputeChBases`) -/

private lemma targets_drop_take_eq (k : ℕ) (f : ℕ → List ℕ) {c : ℕ} (hc : c < k) :
    ((targets k f).drop (start f c)).take (f c).length = f c := by
  rw [targets_split_at k f hc, List.append_assoc, List.drop_append, length_targets,
    Nat.sub_self, List.drop_zero, ← length_targets c f, List.drop_length, List.nil_append,
    List.take_append_of_le_length le_rfl, List.take_length]

/-- Copy separators `seps (C[i])` for `i = 0 .. deg - 1` from global separator CSR `(soPtr, svPtr)`
into local child-separator CSR `(scOffPtr, scValPtr)`, returning `start chSeps deg`. -/
wram_def rocCopyChildSeps (copySliceP : ℕ) (deg, cPtr, soPtr, svPtr, scOffPtr, scValPtr) {
  pos := 0
  for i in 0 .. deg {
    mem[scOffPtr + i] := pos
    c := mem[cPtr + i]
    lo := mem[soPtr + c]
    hi := mem[soPtr + c + 1]
    len := hi - lo
    ign := copySliceP(svPtr, lo, scValPtr, pos, len)
    pos := pos + len
  }
  mem[scOffPtr + deg] := pos
  return pos
}

/-- Named input for `rocCopyChildSepsSpec`. -/
structure RocCopyChildSepsInput where
  k : ℕ
  seps : ℕ → List ℕ
  C : List ℕ
  cPtr : ℕ
  soPtr : ℕ
  svPtr : ℕ
  scOffPtr : ℕ
  scValPtr : ℕ
  scValCap : ℕ

/-- Cost of `rocCopyChildSeps`. -/
def rocCopyChildSepsCost (deg totSc : ℕ) : ℕ := 75 * deg + 30 * totSc + 50

/-- Specification of `rocCopyChildSeps`. -/
def rocCopyChildSepsSpec (w : ℕ) : Spec RocCopyChildSepsInput where
  pre := fun inp args =>
    let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
    let totSc := start chF inp.C.length
    ⌜args = [inp.C.length, inp.cPtr, inp.soPtr, inp.svPtr, inp.scOffPtr, inp.scValPtr] ∧
      (∀ c ∈ inp.C, c < inp.k) ∧
      totSc ≤ inp.scValCap ∧
      inp.cPtr + inp.C.length < 2 ^ w ∧
      inp.soPtr + (inp.k + 1) < 2 ^ w ∧
      inp.svPtr + start inp.seps inp.k < 2 ^ w ∧
      inp.scOffPtr + (inp.C.length + 1) < 2 ^ w ∧
      inp.scValPtr + inp.scValCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.cPtr inp.C *
    Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
    Assn.free inp.scOffPtr (inp.C.length + 1) *
    Assn.free inp.scValPtr inp.scValCap *
    $ (rocCopyChildSepsCost inp.C.length totSc : ℤ)
  post := fun inp args v =>
    let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
    let totSc := start chF inp.C.length
    ⌜args = [inp.C.length, inp.cPtr, inp.soPtr, inp.svPtr, inp.scOffPtr, inp.scValPtr] ∧
      v = totSc⌝ *
    Assn.list inp.cPtr inp.C *
    Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
    Assn.adj inp.scOffPtr inp.scValPtr inp.C.length chF *
    Assn.free (inp.scValPtr + totSc) (inp.scValCap - totSc)

theorem rocCopyChildSeps_meets {w : ℕ} {p : Program} {f copySliceP : ℕ}
    (hproc : p.procs[f]? = some (rocCopyChildSeps copySliceP))
    (hcopy : Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f (rocCopyChildSepsSpec w) := by
  sep_enter ⟨k, seps, C, cPtr, soPtr, svPtr, scOffPtr, scValPtr, scValCap⟩
    with hClt hcap hcW hsoW hsvW hscoW hscvW hw1
  let chF : ℕ → List ℕ := fun i => seps (C.getD i 0)
  wr_set deg := C.length
  wr_set totSc := start chF deg
  have hsco0 : Assn.free scOffPtr (deg + 1) = Assn.list scOffPtr (List.replicate (deg + 1) 0) := rfl
  have hscv0 : Assn.free scValPtr scValCap = Assn.list scValPtr (List.replicate scValCap 0) := rfl
  sep_apply (adj_eq soPtr svPtr k seps).symm
  sep_apply hsco0
  sep_apply hscv0
  sep_step -- pos := 0
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let pos := start chF i
    let offCur := (List.range i).map (start chF) ++ List.replicate (deg + 1 - i) 0
    let valCur := targets i chF ++ List.replicate (scValCap - pos) 0
    ⟨[deg, cPtr, soPtr, svPtr, scOffPtr, scValPtr, pos, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     i ≤ deg,
     (65 * (deg - i) + 30 * (totSc - pos) + 20 : ℤ),
     [Assn.list cPtr C,
      Assn.list soPtr (offsets k seps),
      Assn.list svPtr (targets k seps),
      Assn.list scOffPtr offCur,
      Assn.list scValPtr valCur]⟩) with ⟨c0, lo0, hi0, len0, ign0⟩
  · wr_set pos := start chF i
    wr_set offCur := (List.range i).map (start chF) ++ List.replicate (deg + 1 - i) 0
    wr_set valCur := targets i chF ++ List.replicate (scValCap - pos) 0
    wr_set c := C[i]'hhi
    have hc_lt : c < k := hClt c (List.getElem_mem hhi)
    have hc_getD : C.getD i 0 = c := List.getD_eq_getElem _ _ hhi
    have hch_i : chF i = seps c := by dsimp only [chF]; rw [hc_getD]
    have hpos_succ : start chF (i + 1) = pos + (seps c).length := by rw [start_succ, hch_i]
    have hpos_le : pos + (seps c).length ≤ totSc := by
      rw [← hpos_succ]; exact start_mono chF (by wr_omega)
    have hso_len : (offsets k seps).length = k + 1 := length_offsets k seps
    have hlo_get : (offsets k seps)[c]'(by wr_omega) = start seps c := by simp [offsets]
    have hhi_get : (offsets k seps)[c + 1]'(by wr_omega) = start seps (c + 1) := by simp [offsets]
    have hseps_succ : start seps (c + 1) = start seps c + (seps c).length := start_succ seps c
    have hseps_le : start seps (c + 1) ≤ start seps k := start_mono seps (by wr_omega)
    have hoff_len : offCur.length = deg + 1 := by simp [offCur]; wr_omega
    have hval_len : valCur.length = scValCap := by simp [valCur, length_targets]; wr_omega
    have htarg_len : (targets k seps).length = start seps k := length_targets k seps
    have hoff_set : offCur.set i pos =
        (List.range (i + 1)).map (start chF) ++ List.replicate (deg + 1 - (i + 1)) 0 := by
      have hrep : List.replicate (deg + 1 - i) 0 = 0 :: List.replicate (deg + 1 - (i + 1)) 0 := by
        rw [show deg + 1 - i = (deg + 1 - (i + 1)) + 1 by wr_omega, List.replicate_succ]
      rw [show offCur = (List.range i).map (start chF) ++ List.replicate (deg + 1 - i) 0 from rfl,
        hrep, List.set_append]
      simp only [List.length_map, List.length_range, lt_irrefl, ↓reduceIte, Nat.sub_self,
        List.set_cons_zero, List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append]
      rfl
    sep_words
    sep_step -- mem[scOffPtr + i] := pos
    rw [hoff_set]
    sep_step -- c := mem[cPtr + i]
    sep_step -- lo := mem[soPtr + c]
    sep_step -- hi := mem[soPtr + c + 1]
    rw [hlo_1, hhi_1, hlo_get, hhi_get]
    sep_step -- len := hi - lo
    have hlen_eq : len = (seps c).length := by wr_omega
    rw [hlen_eq]
    sep_step from (targets k seps, valCur, start seps c, pos, (seps c).length) -- ign := copySliceP(...)
    have hval_next : valCur.take pos ++
        (((targets k seps).drop (start seps c)).take (seps c).length ++
          valCur.drop (pos + (seps c).length)) =
        targets (i + 1) chF ++ List.replicate (scValCap - start chF (i + 1)) 0 := by
      have hlen_ti : (targets i chF).length = pos := length_targets i chF
      have ht1 : valCur.take pos = targets i chF := by
        dsimp only [valCur]
        rw [List.take_append_of_le_length (le_of_eq hlen_ti.symm), List.take_of_length_le (le_of_eq hlen_ti)]
      have hd1 : valCur.drop (pos + (seps c).length) =
          List.replicate (scValCap - start chF (i + 1)) 0 := by
        dsimp only [valCur]
        rw [List.drop_append, hlen_ti, List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
          Nat.add_sub_cancel_left, List.drop_replicate, hpos_succ, Nat.sub_sub]
      have htarg_succ : targets (i + 1) chF = targets i chF ++ chF i := by
        unfold targets; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [ht1, hd1, targets_drop_take_eq k seps hc_lt, htarg_succ, hch_i, List.append_assoc]
    sep_apply (congrArg (Assn.list scValPtr) hval_next)
    sep_step -- pos := pos + len
  · have hoff_end_len : ((List.range deg).map (start chF) ++ List.replicate (deg + 1 - deg) 0).length =
        deg + 1 := by simp
    have hoff_final : ((List.range deg).map (start chF) ++ List.replicate (deg + 1 - deg) 0).set
        deg totSc = offsets deg chF := by
      rw [show deg + 1 - deg = 1 by wr_omega, List.replicate_one, List.set_append]
      simp only [List.length_map, List.length_range, lt_irrefl, ↓reduceIte, Nat.sub_self,
        List.set_cons_zero]
      unfold offsets
      rw [List.range_succ, List.map_append, List.map_singleton]
    have hval_split : Assn.list scValPtr (targets deg chF ++ List.replicate (scValCap - totSc) 0) =
        Assn.list scValPtr (targets deg chF) *
        Assn.free (scValPtr + totSc) (scValCap - totSc) := by
      rw [Assn.list_append, length_targets]; rfl
    sep_step -- mem[scOffPtr + deg] := pos
    rw [hoff_final]
    sep_apply hval_split
    sep_apply (adj_eq scOffPtr scValPtr deg chF)
    sep_apply (adj_eq soPtr svPtr k seps)
    sep_step -- return pos
  · simp only [start_zero, Nat.sub_zero]
    unfold rocCopyChildSepsCost; wr_omega

/-- Collect `chGPtrArr[i] := allHPtrs[C[i]]`, compute `basePtr[i] := curN`, and accumulate
`curN = J.n` and `totM = ∑ H_c.m` into `stPtr[0..1]`. -/
wram_def rocComputeChBases (deg, cPtr, scOffPtr, allHPtrs, chGPtrArr, basePtr, stPtr) {
  curN := mem[stPtr]
  totM := 0
  for i in 0 .. deg {
    c := mem[cPtr + i]
    hPtr := mem[allHPtrs + c]
    mem[chGPtrArr + i] := hPtr
    mem[basePtr + i] := curN
    hn := mem[hPtr]
    hm := mem[hPtr + 1]
    scLen := mem[scOffPtr + i + 1] - mem[scOffPtr + i]
    curN := curN + (hn - scLen)
    totM := totM + hm
  }
  mem[stPtr] := curN
  mem[stPtr + 1] := totM
  return 0
}

/-- Named input for `rocComputeChBasesSpec`. -/
structure RocComputeChBasesInput where
  k : ℕ
  bLen : ℕ
  C : List ℕ
  chSeps : List (List ℕ)
  chGraphs : List Graph
  allHPtrs : List ℕ
  cPtr : ℕ
  scOffPtr : ℕ
  allHPtrArr : ℕ
  chGPtrArr : ℕ
  basePtr : ℕ
  stPtr : ℕ
  st1 : ℕ

/-- Cost of `rocComputeChBases`. -/
def rocComputeChBasesCost (deg : ℕ) : ℕ := 95 * deg + 55

/-- Specification of `rocComputeChBases`. -/
def rocComputeChBasesSpec (w : ℕ) : Spec RocComputeChBasesInput where
  pre := fun inp args =>
    let deg := inp.C.length
    let chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
    ⌜args = [deg, inp.cPtr, inp.scOffPtr, inp.allHPtrArr, inp.chGPtrArr, inp.basePtr, inp.stPtr] ∧
      inp.chSeps.length = deg ∧
      inp.chGraphs.length = deg ∧
      inp.allHPtrs.length = inp.k ∧
      (∀ c ∈ inp.C, c < inp.k) ∧
      (∀ i < deg, (inp.chSeps.getD i []).length ≤ (inp.chGraphs.getD i ⟨0, []⟩).n) ∧
      (∀ i < deg, (chGPtrs.getD i 0) + (inp.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w) ∧
      rocChBaseAt inp.bLen inp.chSeps inp.chGraphs deg < 2 ^ w ∧
      rocChEdgeSum inp.chGraphs deg < 2 ^ w ∧
      inp.cPtr + deg < 2 ^ w ∧
      inp.scOffPtr + (deg + 1) < 2 ^ w ∧
      inp.allHPtrArr + inp.k < 2 ^ w ∧
      inp.chGPtrArr + deg < 2 ^ w ∧
      inp.basePtr + deg < 2 ^ w ∧
      inp.stPtr + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.cPtr inp.C *
    Assn.list inp.scOffPtr (offsets deg (fun i => inp.chSeps.getD i [])) *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    ((List.range deg).map fun i =>
      Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.free inp.chGPtrArr deg *
    Assn.free inp.basePtr deg *
    (inp.stPtr ↦ inp.bLen) * ((inp.stPtr + 1) ↦ inp.st1) *
    $ (rocComputeChBasesCost deg : ℤ)
  post := fun inp args v =>
    let deg := inp.C.length
    let chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
    ⌜args = [deg, inp.cPtr, inp.scOffPtr, inp.allHPtrArr, inp.chGPtrArr, inp.basePtr, inp.stPtr] ∧
      v = 0⌝ *
    Assn.list inp.cPtr inp.C *
    Assn.list inp.scOffPtr (offsets deg (fun i => inp.chSeps.getD i [])) *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    ((List.range deg).map fun i =>
      Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list inp.chGPtrArr chGPtrs *
    Assn.list inp.basePtr (rocChBases inp.bLen inp.chSeps inp.chGraphs) *
    (inp.stPtr ↦ rocChBaseAt inp.bLen inp.chSeps inp.chGraphs deg) *
    ((inp.stPtr + 1) ↦ rocChEdgeSum inp.chGraphs deg)

theorem rocComputeChBases_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocComputeChBases) :
    Meets w p f (rocComputeChBasesSpec w) := by
  sep_enter ⟨k, bLen, C, chSeps, chGraphs, allHPtrs, cPtr, scOffPtr, allHPtrArr, chGPtrArr,
      basePtr, stPtr, st1⟩
    with hscLen hcgLen halLen hClt hscLe hchGW hjnW htmW hcW hscoW halW hgaW hbW hstW hw1
  wr_set deg := C.length
  wr_set chGPtrs := C.map fun c => allHPtrs.getD c 0
  let scF : ℕ → List ℕ := fun i => chSeps.getD i []
  let chAtoms : List Assn := (List.range deg).map fun i =>
    Assn.list (chGPtrs.getD i 0) (chGraphs.getD i ⟨0, []⟩).encode
  have hga0 : Assn.free chGPtrArr deg = Assn.list chGPtrArr (List.replicate deg 0) := rfl
  have hb0 : Assn.free basePtr deg = Assn.list basePtr (List.replicate deg 0) := rfl
  sep_apply hga0
  sep_apply hb0
  sep_step -- curN := mem[stPtr]
  sep_step -- totM := 0
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let curN := rocChBaseAt bLen chSeps chGraphs i
    let totM := rocChEdgeSum chGraphs i
    let gpCur := chGPtrs.take i ++ List.replicate (deg - i) 0
    let bCur := (List.range i).map (rocChBaseAt bLen chSeps chGraphs) ++ List.replicate (deg - i) 0
    ⟨[deg, cPtr, scOffPtr, allHPtrArr, chGPtrArr, basePtr, stPtr,
      curN, totM, i, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     i ≤ deg,
     (80 * (deg - i) + 25 : ℤ),
     [Assn.list cPtr C,
      Assn.list scOffPtr (offsets deg scF),
      Assn.list allHPtrArr allHPtrs,
      chAtoms.prod,
      Assn.list chGPtrArr gpCur,
      Assn.list basePtr bCur,
      (stPtr ↦ bLen), ((stPtr + 1) ↦ st1)]⟩) with ⟨c0, hp0, hn0, hm0, sl0⟩
  · wr_set curN := rocChBaseAt bLen chSeps chGraphs i
    wr_set totM := rocChEdgeSum chGraphs i
    wr_set H := chGraphs.getD i ⟨0, []⟩
    wr_set sc := chSeps.getD i []
    have hi_cg : i < chGraphs.length := by wr_omega
    have hH_eq : H = chGraphs[i]'hi_cg := List.getD_eq_getElem _ _ hi_cg
    have hc_lt : C[i]'hhi < k := hClt _ (List.getElem_mem hhi)
    have hgp_i : chGPtrs.getD i 0 = allHPtrs[C[i]'hhi]'(by wr_omega) := by
      dsimp only [chGPtrs]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by wr_omega)]
    have hsc_len : (offsets deg scF).length = deg + 1 := length_offsets deg scF
    have hlo_get : (offsets deg scF)[i]'(by wr_omega) = start scF i := by simp [offsets]
    have hhi_get : (offsets deg scF)[i + 1]'(by wr_omega) = start scF (i + 1) := by simp [offsets]
    have hstart_succ : start scF (i + 1) = start scF i + sc.length := start_succ scF i
    have hgp_len : (chGPtrs.take i ++ List.replicate (deg - i) 0).length = deg := by
      simp [chGPtrs]; wr_omega
    have hb_len : ((List.range i).map (rocChBaseAt bLen chSeps chGraphs) ++
        List.replicate (deg - i) 0).length = deg := by simp; wr_omega
    have hch_split : chAtoms.prod =
        (chAtoms.take i).prod *
        Assn.list (chGPtrs.getD i 0) H.encode *
        (chAtoms.drop (i + 1)).prod := by
      have hlen_a : chAtoms.length = deg := by simp [chAtoms]
      have hs := list_prod_split (L := chAtoms) (i := i) (by wr_omega)
      have hget_a : chAtoms[i]'(by wr_omega) = Assn.list (chGPtrs.getD i 0) H.encode := by
        simp [chAtoms, H]
      rw [← hget_a]; exact hs
    have hH_head : Assn.list (chGPtrs.getD i 0) H.encode =
        (chGPtrs.getD i 0 ↦ H.n) * ((chGPtrs.getD i 0 + 1) ↦ H.m) *
        Assn.list (chGPtrs.getD i 0 + 2) (edgeCells H.edges) := by
      simpa [Nat.add_assoc] using Wram.list_encode_eq (chGPtrs.getD i 0) H
    have hcurN_next : rocChBaseAt bLen chSeps chGraphs (i + 1) = curN + (H.n - sc.length) := by
      rw [rocChBaseAt_succ]; rfl
    have htotM_next : rocChEdgeSum chGraphs (i + 1) = totM + H.m := rocChEdgeSum_succ chGraphs i
    have hcurN_W : curN + (H.n - sc.length) < 2 ^ w := by
      rw [← hcurN_next]
      exact lt_of_le_of_lt (rocChBaseAt_mono bLen chSeps chGraphs (by wr_omega)) hjnW
    have htotM_W : totM + H.m < 2 ^ w := by
      rw [← htotM_next]
      exact lt_of_le_of_lt (rocChEdgeSum_mono chGraphs (by wr_omega)) htmW
    have hsc_le_n : sc.length ≤ H.n := hscLe i hhi
    have hH_W : chGPtrs.getD i 0 + H.encode.length < 2 ^ w := hchGW i hhi
    have hH_len : H.encode.length = 2 + 2 * H.m := by
      have := graph_encode_length H; unfold Graph.m at this ⊢; wr_omega
    have hgp_set : (chGPtrs.take i ++ List.replicate (deg - i) 0).set i (chGPtrs.getD i 0) =
        chGPtrs.take (i + 1) ++ List.replicate (deg - (i + 1)) 0 := by
      have hrep : List.replicate (deg - i) 0 = 0 :: List.replicate (deg - (i + 1)) 0 := by
        rw [show deg - i = (deg - (i + 1)) + 1 by wr_omega, List.replicate_succ]
      have hlen_t : (chGPtrs.take i).length = i := by simp [chGPtrs]; wr_omega
      rw [hrep, List.set_append, hlen_t]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
      rw [List.take_succ_eq_append_getElem (by simp [chGPtrs]; wr_omega), List.append_assoc,
        List.singleton_append, List.getD_eq_getElem _ _ (by simp [chGPtrs]; wr_omega)]
    have hb_set : ((List.range i).map (rocChBaseAt bLen chSeps chGraphs) ++
        List.replicate (deg - i) 0).set i curN =
        (List.range (i + 1)).map (rocChBaseAt bLen chSeps chGraphs) ++
          List.replicate (deg - (i + 1)) 0 := by
      have hrep : List.replicate (deg - i) 0 = 0 :: List.replicate (deg - (i + 1)) 0 := by
        rw [show deg - i = (deg - (i + 1)) + 1 by wr_omega, List.replicate_succ]
      rw [hrep, List.set_append]
      simp only [List.length_map, List.length_range, lt_irrefl, ↓reduceIte, Nat.sub_self,
        List.set_cons_zero, List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, curN]
    sep_words
    sep_step -- c := mem[cPtr + i]
    sep_step -- hPtr := mem[allHPtrArr + c]
    rw [hhPtr, ← hgp_i]
    sep_step -- mem[chGPtrArr + i] := hPtr
    sep_step -- mem[basePtr + i] := curN
    rw [hgp_set, hb_set]
    sep_apply hch_split
    sep_apply hH_head
    sep_step -- hn := mem[hPtr]
    sep_step -- hm := mem[hPtr + 1]
    sep_apply hH_head.symm
    sep_apply hch_split.symm
    sep_step -- scLen := mem[scOffPtr + i + 1] - mem[scOffPtr + i]
    rw [hlo_get, hhi_get] at hscLen_1
    have hsl_eq : scLen = sc.length := by wr_omega
    sep_step -- curN := curN + (hn - scLen)
    sep_step -- totM := totM + hm
  · have htk_gp : chGPtrs.take deg = chGPtrs := by
      have : chGPtrs.length = deg := by simp [chGPtrs, deg]
      rw [← this, List.take_length]
    have hb_all : (List.range deg).map (rocChBaseAt bLen chSeps chGraphs) =
        rocChBases bLen chSeps chGraphs := by
      unfold rocChBases; rw [hcgLen]
    simp only [htk_gp, hb_all, Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_step -- mem[stPtr] := curN
    sep_step -- mem[stPtr + 1] := totM
    sep_step -- return 0
  · simp only [Nat.sub_zero]
    unfold rocComputeChBasesCost; wr_omega

/-! ## Section 4: Top-level bag assembler (`rocAssembleBag`) and `rocBagAssembleMod` -/

/-- Assemble bag `u`'s graph `J_u` at `jPtr` and renumbered separator `S_u_ren` at `sRenPtr`
using the 13-word bag descriptor header at `descPtr` and the reusable all-zero `posBuf`. -/
wram_def rocAssembleBag (posInitP mapP ctxP chP posResetP : ℕ)
    (gPtr, descPtr, posBuf, sRenPtr, jn, totChM) {
  a0 := mem[descPtr]
  a1 := mem[descPtr + 1]
  ign := posInitP(a1, a0, posBuf)
  a2 := mem[descPtr + 4]
  a3 := mem[descPtr + 5]
  ign := mapP(a3, a2, posBuf, sRenPtr)
  a2 := mem[descPtr + 2]
  a3 := mem[descPtr + 3]
  a4 := mem[descPtr + 11]
  mem[a4] := jn
  mem[a4 + 1] := a2 + totChM
  eCur := ctxP(gPtr, a3, a2, posBuf, a4 + 2)
  a2 := mem[descPtr + 6]
  a3 := mem[descPtr + 7]
  a4 := mem[descPtr + 8]
  ign := mem[descPtr + 9]
  a5 := mem[descPtr + 10]
  eCur := chP(a2, a3, a4, ign, a5, posBuf, eCur)
  a5 := mem[a3 + a2]
  ign := mapP(a4, a5, posBuf, a4)
  ign := posResetP(a1, a0, posBuf)
  return eCur
}

/-- Named input for `rocAssembleBagSpec`. -/
structure RocAssembleBagInput where
  G : Graph
  B : List ℕ
  hB_nd : B.Nodup
  ownedE : List ℕ
  S : List ℕ
  chSeps : List (List ℕ)
  chGraphs : List Graph
  chGPtrs : List ℕ
  gPtr : ℕ
  descPtr : ℕ
  bPtr : ℕ
  oePtr : ℕ
  sPtr : ℕ
  scOffPtr : ℕ
  scValPtr : ℕ
  basePtr : ℕ
  chGPtrArr : ℕ
  jPtr : ℕ
  tblPtr0 : ℕ
  posBuf : ℕ
  sRenPtr : ℕ

/-- Cost of `rocAssembleBag`. -/
def rocAssembleBagCost (bLen oeLen sLen deg totSc totChM : ℕ) : ℕ :=
  80 * bLen + 90 * oeLen + 50 * sLen + 115 * deg + 50 * totSc + 135 * totChM + 410

/-- Specification of `rocAssembleBag`. -/
def rocAssembleBagSpec (w : ℕ) : Spec RocAssembleBagInput where
  pre := fun inp args =>
    let deg := inp.chGraphs.length
    let J := rocAssembledGraph inp.G inp.B inp.ownedE inp.chSeps inp.chGraphs
    let totSc := start (fun i => inp.chSeps.getD i []) deg
    let totChM := rocChEdgeSum inp.chGraphs deg
    ⌜args = [inp.gPtr, inp.descPtr, inp.posBuf, inp.sRenPtr, J.n, totChM] ∧
      inp.chSeps.length = deg ∧
      inp.chGPtrs.length = deg ∧
      (∀ v ∈ inp.B, v < inp.G.n) ∧
      (∀ v ∈ inp.S, v ∈ inp.B) ∧
      (∀ eid ∈ inp.ownedE, eid < inp.G.m ∧
        (inp.G.edges.getD eid (0, 0)).1 ∈ inp.B ∧ (inp.G.edges.getD eid (0, 0)).2 ∈ inp.B) ∧
      (∀ sc ∈ inp.chSeps, ∀ v ∈ sc, v ∈ inp.B) ∧
      (∀ i (hi : i < deg), (inp.chGraphs[i]'hi).IsValid) ∧
      (∀ i (hi : i < deg), (inp.chGPtrs.getD i 0) + (inp.chGraphs[i]'hi).encode.length < 2 ^ w) ∧
      J.n < 2 ^ w ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.descPtr + 13 < 2 ^ w ∧
      inp.bPtr + inp.B.length < 2 ^ w ∧
      inp.oePtr + inp.ownedE.length < 2 ^ w ∧
      inp.sPtr + inp.S.length < 2 ^ w ∧
      inp.scOffPtr + (deg + 1) < 2 ^ w ∧
      inp.scValPtr + totSc < 2 ^ w ∧
      inp.basePtr + deg < 2 ^ w ∧
      inp.chGPtrArr + deg < 2 ^ w ∧
      inp.posBuf + inp.G.n < 2 ^ w ∧
      inp.sRenPtr + inp.S.length < 2 ^ w ∧
      inp.jPtr + J.encode.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.descPtr [inp.B.length, inp.bPtr, inp.ownedE.length, inp.oePtr, inp.S.length,
      inp.sPtr, deg, inp.scOffPtr, inp.scValPtr, inp.basePtr, inp.chGPtrArr, inp.jPtr, inp.tblPtr0] *
    Assn.list inp.bPtr inp.B *
    Assn.list inp.oePtr inp.ownedE *
    Assn.list inp.sPtr inp.S *
    Assn.adj inp.scOffPtr inp.scValPtr deg (fun i => inp.chSeps.getD i []) *
    Assn.list inp.basePtr (rocChBases inp.B.length inp.chSeps inp.chGraphs) *
    Assn.list inp.chGPtrArr inp.chGPtrs *
    ((List.range deg).map fun i =>
      Assn.list (inp.chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list inp.posBuf (List.replicate inp.G.n 0) *
    Assn.free inp.sRenPtr inp.S.length *
    Assn.free inp.jPtr J.encode.length *
    $ (rocAssembleBagCost inp.B.length inp.ownedE.length inp.S.length deg totSc totChM : ℤ)
  post := fun inp args v =>
    let deg := inp.chGraphs.length
    let J := rocAssembledGraph inp.G inp.B inp.ownedE inp.chSeps inp.chGraphs
    let totChM := rocChEdgeSum inp.chGraphs deg
    ⌜args = [inp.gPtr, inp.descPtr, inp.posBuf, inp.sRenPtr, J.n, totChM] ∧
      v = inp.jPtr + J.encode.length⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.descPtr [inp.B.length, inp.bPtr, inp.ownedE.length, inp.oePtr, inp.S.length,
      inp.sPtr, deg, inp.scOffPtr, inp.scValPtr, inp.basePtr, inp.chGPtrArr, inp.jPtr, inp.tblPtr0] *
    Assn.list inp.bPtr inp.B *
    Assn.list inp.oePtr inp.ownedE *
    Assn.list inp.sPtr inp.S *
    Assn.adj inp.scOffPtr inp.scValPtr deg (fun i => (inp.chSeps.getD i []).map inp.B.idxOf) *
    Assn.list inp.basePtr (rocChBases inp.B.length inp.chSeps inp.chGraphs) *
    Assn.list inp.chGPtrArr inp.chGPtrs *
    ((List.range deg).map fun i =>
      Assn.list (inp.chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list inp.posBuf (List.replicate inp.G.n 0) *
    Assn.list inp.sRenPtr (inp.S.map fun x => inp.B.idxOf x) *
    Assn.list inp.jPtr J.encode

theorem rocAssembleBag_meets {w : ℕ} {p : Program}
    {f posInitP mapP ctxP chP posResetP : ℕ}
    (hproc : p.procs[f]? = some (rocAssembleBag posInitP mapP ctxP chP posResetP))
    (hinit : Meets w p posInitP (rocPosInitSpec w))
    (hmap : Meets w p mapP (rocMapViaPosSpec w))
    (hmapIn : Meets w p mapP (rocMapViaPosInPlaceSpec w))
    (hctx : Meets w p ctxP (rocEmitCtxEdgesSpec w))
    (hch : Meets w p chP (rocEmitAllChildrenSpec w))
    (hreset : Meets w p posResetP (rocPosResetSpec w)) :
    Meets w p f (rocAssembleBagSpec w) := by
  sep_enter ⟨G, B, hB_nd, ownedE, S, chSeps, chGraphs, chGPtrs, gPtr, descPtr, bPtr, oePtr, sPtr,
      scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tblPtr0, posBuf, sRenPtr⟩
    with hscLen hgpLen hBlt hSsub hOE hscSub hchVal hchGW hjnW hgW hdW hbW hoeW hsW hscoW hscvW
      hbaseW hgaW hpW hsrW hjW hw2
  have hmapBox : Unit → Meets w p mapP (rocMapViaPosInPlaceSpec w) := fun _ => hmapIn
  clear hmapIn
  wr_set deg := chGraphs.length
  wr_set J := rocAssembledGraph G B ownedE chSeps chGraphs
  wr_set totSc := start (fun i => chSeps.getD i []) deg
  wr_set totChM := rocChEdgeSum chGraphs deg
  have hJm : J.m = ownedE.length + totChM := by
    unfold J rocAssembledGraph Graph.m
    rw [List.length_append]
    have h1 : (rocBagCtxEdges G B ownedE).length = ownedE.length := by simp [rocBagCtxEdges]
    have h2 : (rocChRemapEdges B chSeps chGraphs).length = totChM :=
      rocChRemapEdges_take_length B chSeps chGraphs deg
    wr_omega
  have hJ_enc_len : J.encode.length = 2 + 2 * ownedE.length + 2 * totChM := by
    have := graph_encode_length J; wr_omega
  have hj_split : Assn.free jPtr J.encode.length =
      (jPtr ↦ 0) * ((jPtr + 1) ↦ 0) *
      Assn.free (jPtr + 2) (2 * ownedE.length) *
      Assn.free (jPtr + 2 + 2 * ownedE.length) (2 * totChM) := by
    have hf1 : ∀ a, Assn.free a 1 = (a ↦ 0) := fun a => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    rw [hJ_enc_len, show 2 + 2 * ownedE.length + 2 * totChM =
        1 + (1 + (2 * ownedE.length + 2 * totChM)) by wr_omega,
      Assn.free_add', hf1, Assn.free_add', hf1, Assn.free_add',
      show jPtr + 1 + 1 = jPtr + 2 by wr_omega]
    simp only [mul_assoc]
  sep_apply hj_split
  sep_step -- a0 := mem[descPtr]
  sep_step -- a1 := mem[descPtr + 1]
  sep_step from ⟨G.n, B, hB_nd, bPtr, posBuf⟩ -- posInitP
  sep_step -- a2 := mem[descPtr + 4]
  sep_step -- a3 := mem[descPtr + 5]
  sep_step from ⟨G.n, B, S, sPtr, posBuf, sRenPtr⟩ -- mapP
  sep_step -- a2 := mem[descPtr + 2]
  sep_step -- a3 := mem[descPtr + 3]
  sep_step -- a4 := mem[descPtr + 11]
  rw [ha4]
  sep_step -- mem[a4] := jn
  sep_step -- mem[a4 + 1] := a2 + totChM
  sep_step from ⟨G, B, ownedE, gPtr, oePtr, posBuf, jPtr + 2⟩ -- ctxP
  sep_step -- a2 := mem[descPtr + 6]
  sep_step -- a3 := mem[descPtr + 7]
  sep_step -- a4 := mem[descPtr + 8]
  sep_step -- ign := mem[descPtr + 9]
  sep_step -- a5 := mem[descPtr + 10]
  sep_step from ⟨G.n, B, chSeps, chGraphs, chGPtrs, scOffPtr, scValPtr, basePtr, chGPtrArr,
      posBuf, jPtr + 2 + 2 * ownedE.length⟩ -- chP
  let scF : ℕ → List ℕ := fun i => chSeps.getD i []
  sep_apply (adj_eq scOffPtr scValPtr deg scF).symm
  have hoff_len : (offsets deg scF).length = deg + 1 := length_offsets deg scF
  have htarg_len : (targets deg scF).length = totSc := length_targets deg scF
  have hoff_last : (offsets deg scF)[deg]'(by wr_omega) = totSc := by
    simp [offsets, totSc, scF]
  have htarg_sub : ∀ v ∈ targets deg scF, v ∈ B := by
    intro v hv
    simp only [targets, List.mem_flatMap, List.mem_range] at hv
    obtain ⟨i, hi, hv'⟩ := hv
    have hsc_mem : chSeps.getD i [] ∈ chSeps := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega)
    exact hscSub _ hsc_mem v hv'
  sep_step -- a5 := mem[a3 + a2]
  have ha5_eq : a5_1 = totSc := by
    rw [ha5_1]; simpa [show a3_2 + a2_2 - scOffPtr = deg by wr_omega] using hoff_last
  rw [ha5_eq]
  clear hmap
  have hmapIn := hmapBox ()
  sep_step from ⟨G.n, B, targets deg scF, scValPtr, posBuf, scValPtr⟩ -- mapP (in-place)
  have hadj_mapped : Assn.list scOffPtr (offsets deg scF) *
      Assn.list scValPtr ((targets deg scF).map B.idxOf) =
      Assn.adj scOffPtr scValPtr deg (fun i => (chSeps.getD i []).map B.idxOf) := by
    rw [← offsets_map_eq deg scF B.idxOf, ← targets_map_eq deg scF B.idxOf]
    exact adj_eq scOffPtr scValPtr deg (fun i => (scF i).map B.idxOf)
  sep_apply hadj_mapped
  sep_step from ⟨G.n, B, hB_nd, bPtr, posBuf⟩ -- posResetP
  have hJ_join : (jPtr ↦ J.n) * ((jPtr + 1) ↦ (ownedE.length + totChM)) *
      Assn.list (jPtr + 2) (edgeCells (rocBagCtxEdges G B ownedE)) *
      Assn.list (jPtr + 2 + 2 * ownedE.length) (edgeCells (rocChRemapEdges B chSeps chGraphs)) =
      Assn.list jPtr J.encode := by
    have hctx_len : (edgeCells (rocBagCtxEdges G B ownedE)).length = 2 * ownedE.length := by
      rw [length_edgeCells]; simp [rocBagCtxEdges]; wr_omega
    have hmerge : Assn.list (jPtr + 2) (edgeCells (rocBagCtxEdges G B ownedE)) *
        Assn.list (jPtr + 2 + 2 * ownedE.length) (edgeCells (rocChRemapEdges B chSeps chGraphs)) =
        Assn.list (jPtr + 2) (edgeCells J.edges) := by
      rw [← hctx_len, ← Assn.list_append, ← edgeCells_append]; rfl
    rw [mul_assoc, hmerge, ← hJm]
    simpa [Nat.add_assoc, mul_assoc] using (Wram.list_encode_eq jPtr J).symm
  sep_apply hJ_join
  sep_step -- return eCur
  all_goals
    -- relate J.n to rocChBaseAt
    have hJn_base : (rocAssembledGraph G B ownedE chSeps chGraphs).n =
        rocChBaseAt B.length chSeps chGraphs chGraphs.length := rfl
    dsimp only [deg, totSc, totChM, J] at *
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
    try unfold rocAssembleBagCost rocPosBufCost rocMapViaPosCost rocEmitCtxEdgesCost rocEmitAllChCost
    wr_omega

/-- Split a CSR `Assn.adj oPtr vPtr k f` into its offset table plus one contiguous `Assn.list`
slice per entry `0, …, k - 1`. Used after the postorder loop to hand each bag's `B_u`, `ownedE_u`,
and `S_u` slices into its `bagDescAssn` without copying. -/
theorem adj_split_slices (oPtr vPtr k : ℕ) (f : ℕ → List ℕ) :
    Assn.adj oPtr vPtr k f =
      Assn.list oPtr (offsets k f) *
      ((List.range k).map fun u => Assn.list (vPtr + start f u) (f u)).prod := by
  rw [← adj_eq]
  congr 1
  induction k with
  | zero => simp [targets]
  | succ k ih =>
    have htarg_succ : targets (k + 1) f = targets k f ++ f k := by
      unfold targets; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [htarg_succ, Assn.list_append, length_targets, ih,
      List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]

/-- Deterministic Word-RAM module bundling all bag-assembly procedures. -/
def rocBagAssembleMod : Module String :=
  ⟨[("rocPosInit", fun _ => rocPosInit),
    ("rocPosReset", fun _ => rocPosReset),
    ("rocMapViaPos", fun _ => rocMapViaPos),
    ("rocEmitCtxEdges", fun _ => rocEmitCtxEdges),
    ("rocEmitOneChild", fun _ => rocEmitOneChild),
    ("rocEmitAllChildren", fun idx => rocEmitAllChildren (idx "rocEmitOneChild")),
    ("rocCopyChildSeps", fun idx => rocCopyChildSeps (idx "copySlice")),
    ("rocComputeChBases", fun _ => rocComputeChBases),
    ("rocAssembleBag", fun idx => rocAssembleBag (idx "rocPosInit") (idx "rocMapViaPos")
      (idx "rocEmitCtxEdges") (idx "rocEmitAllChildren") (idx "rocPosReset"))]⟩

theorem rocBagAssembleMod_noRand : rocBagAssembleMod.NoRand := by
  unfold rocBagAssembleMod; wram_no_rand

end MinorDecomp
