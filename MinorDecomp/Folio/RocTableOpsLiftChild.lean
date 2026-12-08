module

public import MinorDecomp.Folio.RocTableOpsLiftMath
public import MinorDecomp.Folio.LiftLocalMainAlgo
public import MinorDecomp.Folio.LiftAlgoApply
public import MinorDecomp.Folio.LiftAlgoPieceDefs
public import MinorDecomp.Folio.FewerNamesAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2 Child Task Extraction & Emission for `liftBagStep` (`RocTableOpsLiftChild`)

Implements and verifies Phase 2 of `liftBagStep`: iterating over `usedList` (nodup used child
indices `< deg`), extracting each child's local row `R_i` via `extractLocalRowDecompProg`,
emitting `(i :: req_i.encode)` directly into the contiguous output buffer with zero copying,
and establishing `Nonempty (RocBagChildTaskSpec ...)` for every emitted child task:

1. `rocEmitChildBrIdsProg`: writes `encList brIds_i` (`partBranch` mapped via `req.brIds`,
   followed by `padLen` copies of `numBr`).
2. `rocFindOneJnIdProg` / `rocEmitChildJnIdsProg`: writes `encList jnIds_i` by matching each
   edge of `R_i.graph` against `jnFn i` (guaranteed to hit by `rocBag_findParentJoin_exists`).
3. `rocEmitChildReqProg`: writes `i`, runs `extractLocalRowDecompProg` directly at `taskOut + 1`,
   skips `R_i.labels` via `skipEncListsProg`, and appends `encList brIds_i` and `encList jnIds_i`.
4. `rocEmitOneChildTaskProg`: slices child `i`'s CSR/graph metadata, runs `fillBrOfLocProg`,
   `extractLocalEdgePairsProg`, `extractLocalJoinPairsProg`, and `rocEmitChildReqProg`, and
   packages `Nonempty (RocBagChildTaskSpec ...)`.
5. `rocEmitAllChildTasksProg`: loops `idx = 0 .. usedList.length - 1` calling
   `rocEmitOneChildTaskProg` and accumulates the contiguous task list `tasks`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Capacities & Pure Helpers -/

/-- Upper bound on the encoded size `1 + req_i.encode.length` of a single child task `(i, req_i)`
when every child graph has order `≤ eMax`. -/
def rocOneTaskCap (eMax : ℕ) : ℕ :=
  1 + extractLocalRowOutCap eMax eMax + (1 + 2 * eMax) + (1 + eMax * eMax)

/-- Size of the reusable per-child Phase 2 scratch block (`brOfLoc`, `partOf`, `partBr`, `padOut`,
and `extractLocalRowScratch`). -/
def rocPhase2ScrSize (eMax : ℕ) : ℕ :=
  4 * eMax + extractLocalRowScratch eMax

theorem extractLocalRowOutCap_mono {a₁ n₁ a₂ n₂ : ℕ} (ha : a₁ ≤ a₂) (hn : n₁ ≤ n₂) :
    extractLocalRowOutCap a₁ n₁ ≤ extractLocalRowOutCap a₂ n₂ := by
  unfold extractLocalRowOutCap
  have hsq : n₁ * n₁ ≤ n₂ * n₂ := Nat.mul_le_mul hn hn
  have h1 : 2 * n₁ * n₁ = 2 * (n₁ * n₁) := by ring
  have h2 : 2 * n₂ * n₂ = 2 * (n₂ * n₂) := by ring
  wr_omega

theorem extractLocalRowScratch_mono {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    extractLocalRowScratch n₁ ≤ extractLocalRowScratch n₂ := by
  unfold extractLocalRowScratch
  have hsq : n₁ * n₁ ≤ n₂ * n₂ := Nat.mul_le_mul hn hn
  wr_omega

/-- Pure child `brIds` list emitted by `rocEmitChildBrIdsProg`. -/
def rocChildBrIds (numParts padLen numBr : ℕ) (partBr brIds : List ℕ) : List ℕ :=
  ((List.range numParts).map fun idx => brIds.getD (partBr.getD idx 0) numBr) ++
  List.replicate padLen numBr

theorem rocChildBrIds_length (numParts padLen numBr : ℕ) (partBr brIds : List ℕ) :
    (rocChildBrIds numParts padLen numBr partBr brIds).length = numParts + padLen := by
  simp [rocChildBrIds]

theorem rocChildBrIds_getD_part {numParts padLen numBr : ℕ} {partBr brIds : List ℕ}
    {idx : ℕ} (hidx : idx < numParts) :
    (rocChildBrIds numParts padLen numBr partBr brIds).getD idx numBr =
      brIds.getD (partBr.getD idx 0) numBr := by
  unfold rocChildBrIds
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by simp [hidx])]
  simp

theorem rocChildBrIds_getD_pad {numParts padLen numBr : ℕ} {partBr brIds : List ℕ}
    {t : ℕ} (ht : t < padLen) :
    (rocChildBrIds numParts padLen numBr partBr brIds).getD (numParts + t) numBr = numBr := by
  unfold rocChildBrIds
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_right (by simp)]
  simp

/-- A valid `LocalRowExtraction` on `(a_i, n_i)` with `a_i ≤ n_i ≤ eMax` produces a row `R_i`
with `R_i.graph.n ≤ 2 * eMax` and `R_i.graph.m ≤ eMax * eMax`. -/
theorem roc_localRow_bounds {a_i n_i rN eMax numParts : ℕ}
    {brOfLoc partOf partBranch padPorts : List ℕ} {trEdges jnEdges : List (ℕ × ℕ)}
    {R_i : ConcreteRow}
    (ha_le : a_i ≤ n_i) (hn_le : n_i ≤ eMax)
    (hEx : LocalRowExtraction a_i n_i rN brOfLoc trEdges jnEdges numParts partOf partBranch padPorts R_i) :
    padPorts.length ≤ a_i ∧
    R_i.graph.n ≤ 2 * eMax ∧
    R_i.graph.m ≤ eMax * eMax := by
  have hpad_le : padPorts.length ≤ a_i := by
    have hsub : padPorts.toFinset ⊆ Finset.range a_i := fun p hp =>
      Finset.mem_range.mpr ((hEx.pad_iff p).mp (List.mem_toFinset.mp hp)).1
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hEx.pad_nd, Finset.card_range] at hc
  have hnp_le : numParts ≤ n_i := hEx.numParts_le
  have hrN_le : R_i.graph.n ≤ 2 * eMax := by rw [hEx.row_n]; wr_omega
  have hrM_le : R_i.graph.m ≤ eMax * eMax := by
    have hnd_e : R_i.graph.edges.Nodup := List.Nodup.of_map _ hEx.row_simple.2.2
    have hsub : R_i.graph.edges.toFinset ⊆ Finset.range eMax ×ˢ Finset.range eMax := by
      intro e he
      have hm := List.mem_toFinset.mp he
      have hs := hEx.row_edge_sound e hm
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by wr_omega), Finset.mem_range.mpr (by wr_omega)⟩
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd_e, Finset.card_product, Finset.card_range] at hc
    exact hc
  exact ⟨hpad_le, hrN_le, hrM_le⟩

/-- Splits a product over `List.range n` at an arbitrary index `i < n`. -/
theorem range_prod_split (n : ℕ) (f : ℕ → Assn) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).prod =
      (((List.range n).take i).map f).prod * f i * (((List.range n).drop (i + 1)).map f).prod := by
  have hsp : List.range n = (List.range n).take i ++ i :: (List.range n).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i (List.range n)]
    congr 1
    rw [List.drop_eq_getElem_cons (by simp [hi]), List.getElem_range]
  conv_lhs => rw [hsp]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_assoc]

/-! ## Section 2: `rocEmitChildBrIdsProg` -/

wram_def rocEmitChildBrIdsProg (numParts, padLen, partBrPtr, brIdsData, numBr, outPtr) {
  rN := numParts + padLen
  mem[outPtr] := rN
  k := 0
  while k < numParts {
    u := mem[partBrPtr + k]
    g := mem[brIdsData + u]
    mem[outPtr + 1 + k] := g
    k := k + 1
  }
  t := 0
  while t < padLen {
    mem[outPtr + 1 + numParts + t] := numBr
    t := t + 1
  }
  return outPtr + 1 + rN
}

structure RocEmitChildBrIdsInput where
  numParts : ℕ
  padLen : ℕ
  numBr : ℕ
  partBr : List ℕ
  brIds : List ℕ
  partBrPtr : ℕ
  brIdsData : ℕ
  outPtr : ℕ

def rocEmitChildBrIdsSpec (w : ℕ) : Spec RocEmitChildBrIdsInput where
  pre := fun x args =>
    ⌜args = [x.numParts, x.padLen, x.partBrPtr, x.brIdsData, x.numBr, x.outPtr] ∧
      x.partBr.length = x.numParts ∧
      (∀ idx < x.numParts, x.partBr.getD idx 0 < x.brIds.length) ∧
      x.partBrPtr + x.numParts < 2 ^ w ∧
      x.brIdsData + x.brIds.length < 2 ^ w ∧
      x.outPtr + 1 + x.numParts + x.padLen < 2 ^ w ∧
      x.numParts + x.padLen + 2 < 2 ^ w ∧ x.numBr < 2 ^ w⌝ *
    Assn.list x.partBrPtr x.partBr *
    Assn.list x.brIdsData x.brIds *
    Assn.block x.outPtr (1 + x.numParts + x.padLen)
  post := fun x args endOut =>
    let res := rocChildBrIds x.numParts x.padLen x.numBr x.partBr x.brIds
    ⌜args = [x.numParts, x.padLen, x.partBrPtr, x.brIdsData, x.numBr, x.outPtr] ∧
      endOut = x.outPtr + 1 + x.numParts + x.padLen⌝ *
    Assn.list x.partBrPtr x.partBr *
    Assn.list x.brIdsData x.brIds *
    Assn.list x.outPtr (encList res)

def rocEmitChildBrIdsCost (numParts padLen : ℕ) : ℕ :=
  40 * numParts + 35 * padLen + 70

theorem rocEmitChildBrIds_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some rocEmitChildBrIdsProg) :
    Meets w prog f ((rocEmitChildBrIdsSpec w).withCost fun x _ => rocEmitChildBrIdsCost x.numParts x.padLen) := by
  sep_enter x with hpbLen hpbLt hpbW hbiW houtW hrNW hnbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_apply (show Assn.block x.outPtr (1 + x.numParts + x.padLen) =
      Assn.block x.outPtr 1 *
      Assn.block (x.outPtr + 1) x.numParts *
      Assn.block (x.outPtr + 1 + x.numParts) x.padLen by
    conv_lhs => rw [Assn.block_add, Assn.block_add]
    rw [Nat.add_assoc])
  refine se_unpack_block (pre := [Assn.list x.partBrPtr x.partBr, Assn.list x.brIdsData x.brIds])
    (post := [Assn.block (x.outPtr + 1) x.numParts, Assn.block (x.outPtr + 1 + x.numParts) x.padLen])
    fun c0 hc0 => ?_
  sep_step -- rN := numParts + padLen
  sep_step -- mem[outPtr] := rN
  sep_apply (show Assn.list x.outPtr (c0.set 0 (x.numParts + x.padLen)) = (x.outPtr ↦ x.numParts + x.padLen) by
    cases c0 with | nil => simp at hc0 | cons _ t => cases t with | nil => simp | cons _ _ => simp at hc0)
  sep_step -- k := 0
  let pList : ℕ → List ℕ := fun k => (List.range k).map fun idx => x.brIds.getD (x.partBr.getD idx 0) x.numBr
  sep_apply (show Assn.block (x.outPtr + 1) x.numParts =
      Assn.list (x.outPtr + 1) (pList 0) * Assn.block (x.outPtr + 1 + 0) (x.numParts - 0) by
    simp [pList])
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let k := st.1; let u_ := st.2.1; let g_ := st.2.2
      ⟨[x.numParts, x.padLen, x.partBrPtr, x.brIdsData, x.numBr, x.outPtr,
        x.numParts + x.padLen, k, u_, g_, 0],
       k ≤ x.numParts,
       40 * (x.numParts - k) + 35 * x.padLen + 35,
       [Assn.list x.partBrPtr x.partBr, Assn.list x.brIdsData x.brIds,
        x.outPtr ↦ x.numParts + x.padLen,
        Assn.list (x.outPtr + 1) (pList k),
        Assn.block (x.outPtr + 1 + k) (x.numParts - k),
        Assn.block (x.outPtr + 1 + x.numParts) x.padLen]⟩)
    (fun st => x.numParts - st.1)
    from (0, 0, 0)
    with ⟨k, u_, g_⟩
  · have hk : k < x.numParts := by wr_omega
    have hu_lt : x.partBr[k]'(by wr_omega) < x.brIds.length := by
      have := hpbLt k hk; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    sep_apply (show Assn.block (x.outPtr + 1 + k) (x.numParts - k) =
        Assn.block (x.outPtr + 1 + k) 1 * Assn.block (x.outPtr + 1 + (k + 1)) (x.numParts - (k + 1)) by
      conv_lhs => rw [show x.numParts - k = 1 + (x.numParts - (k + 1)) by wr_omega, Assn.block_add]
      rw [show x.outPtr + 1 + k + 1 = x.outPtr + 1 + (k + 1) by wr_omega])
    refine se_unpack_block
      (pre := [Assn.list x.partBrPtr x.partBr, Assn.list x.brIdsData x.brIds,
               x.outPtr ↦ x.numParts + x.padLen, Assn.list (x.outPtr + 1) (pList k)])
      (post := [Assn.block (x.outPtr + 1 + (k + 1)) (x.numParts - (k + 1)),
                Assn.block (x.outPtr + 1 + x.numParts) x.padLen])
      fun ck hck => ?_
    sep_step -- u := mem[partBrPtr + k]
    sep_step -- g := mem[brIdsData + u]
    sep_step -- mem[outPtr + 1 + k] := g
    sep_apply (show Assn.list (x.outPtr + 1) (pList k) * Assn.list (x.outPtr + 1 + k) (ck.set 0 g) =
        Assn.list (x.outPtr + 1) (pList (k + 1)) by
      have hck1 : ck.set 0 g = [g] := by
        cases ck with | nil => simp at hck | cons _ t => cases t with | nil => simp | cons _ _ => simp at hck
      have hg_eq : g = x.brIds.getD (x.partBr.getD k 0) x.numBr := by
        rw [‹g = _›, List.getD_eq_getElem x.partBr 0 (by wr_omega), List.getD_eq_getElem x.brIds x.numBr hu_lt]
        simp only [‹u = _›]
      rw [hck1, hg_eq]
      dsimp only [pList]
      rw [List.range_succ, List.map_append, List.map_singleton, Assn.list_append, List.length_map, List.length_range])
    sep_step -- k := k + 1
  · have hkeq : k = x.numParts := by wr_omega
    subst hkeq
    sep_apply (show Assn.block (x.outPtr + 1 + x.numParts) (x.numParts - x.numParts) = 1 by simp)
    sep_step -- t := 0
    sep_apply (show Assn.block (x.outPtr + 1 + x.numParts) x.padLen =
        Assn.list (x.outPtr + 1 + x.numParts) (List.replicate 0 x.numBr) *
        Assn.block (x.outPtr + 1 + x.numParts + 0) (x.padLen - 0) by simp)
    sep_while
      (fun (t : ℕ) =>
        ⟨[x.numParts, x.padLen, x.partBrPtr, x.brIdsData, x.numBr, x.outPtr,
          x.numParts + x.padLen, x.numParts, u_, g_, t],
         t ≤ x.padLen,
         35 * (x.padLen - t) + 20,
         [Assn.list x.partBrPtr x.partBr, Assn.list x.brIdsData x.brIds,
          x.outPtr ↦ x.numParts + x.padLen,
          Assn.list (x.outPtr + 1) (pList x.numParts),
          Assn.list (x.outPtr + 1 + x.numParts) (List.replicate t x.numBr),
          Assn.block (x.outPtr + 1 + x.numParts + t) (x.padLen - t)]⟩)
      (fun t => x.padLen - t)
      from 0
      with t
    · have ht : t < x.padLen := by wr_omega
      sep_apply (show Assn.block (x.outPtr + 1 + x.numParts + t) (x.padLen - t) =
          Assn.block (x.outPtr + 1 + x.numParts + t) 1 *
          Assn.block (x.outPtr + 1 + x.numParts + (t + 1)) (x.padLen - (t + 1)) by
        conv_lhs => rw [show x.padLen - t = 1 + (x.padLen - (t + 1)) by wr_omega, Assn.block_add]
        rw [show x.outPtr + 1 + x.numParts + t + 1 = x.outPtr + 1 + x.numParts + (t + 1) by wr_omega])
      refine se_unpack_block
        (pre := [Assn.list x.partBrPtr x.partBr, Assn.list x.brIdsData x.brIds,
                 x.outPtr ↦ x.numParts + x.padLen, Assn.list (x.outPtr + 1) (pList x.numParts),
                 Assn.list (x.outPtr + 1 + x.numParts) (List.replicate t x.numBr)])
        (post := [Assn.block (x.outPtr + 1 + x.numParts + (t + 1)) (x.padLen - (t + 1))])
        fun ct hct => ?_
      sep_step -- mem[outPtr + 1 + numParts + t] := numBr
      sep_apply (show Assn.list (x.outPtr + 1 + x.numParts) (List.replicate t x.numBr) *
          Assn.list (x.outPtr + 1 + x.numParts + t) (ct.set 0 x.numBr) =
          Assn.list (x.outPtr + 1 + x.numParts) (List.replicate (t + 1) x.numBr) by
        have hct1 : ct.set 0 x.numBr = [x.numBr] := by
          cases ct with | nil => simp at hct | cons _ tl => cases tl with | nil => simp | cons _ _ => simp at hct
        rw [hct1, List.replicate_succ', Assn.list_append, List.length_replicate])
      sep_step -- t := t + 1
    · have hteq : t = x.padLen := by wr_omega
      subst hteq
      sep_apply (show Assn.block (x.outPtr + 1 + x.numParts + x.padLen) (x.padLen - x.padLen) = 1 by simp)
      sep_apply (show (x.outPtr ↦ x.numParts + x.padLen) *
          Assn.list (x.outPtr + 1) (pList x.numParts) *
          Assn.list (x.outPtr + 1 + x.numParts) (List.replicate x.padLen x.numBr) =
          Assn.list x.outPtr (encList (rocChildBrIds x.numParts x.padLen x.numBr x.partBr x.brIds)) by
        unfold encList rocChildBrIds
        rw [List.length_append, List.length_map, List.length_range, List.length_replicate,
          Assn.list_cons, Assn.list_append, List.length_map, List.length_range, mul_assoc])
      sep_step -- return outPtr + 1 + rN
  · unfold rocEmitChildBrIdsCost; push_cast; wr_omega

/-! ## Section 3: `rocFindOneJnIdProg` and `rocEmitChildJnIdsProg` -/

wram_def rocFindOneJnIdProg
    (p1, p2, partOfPtr, jnSliceLen, jnSlicePtr, wJnPtr, eLocUPtr, eLocVPtr, jnIdsData) {
  s := 0
  while s < jnSliceLen {
    e := mem[jnSlicePtr + s]
    eid := mem[wJnPtr + 1 + e]
    lu := mem[eLocUPtr + eid]
    lv := mem[eLocVPtr + eid]
    q1 := mem[partOfPtr + lu]
    q2 := mem[partOfPtr + lv]
    if q1 == p1 {
      if q2 == p2 {
        res := mem[jnIdsData + e]
        return res
      } else {
        skip
      }
    } else {
      skip
    }
    if q1 == p2 {
      if q2 == p1 {
        res := mem[jnIdsData + e]
        return res
      } else {
        skip
      }
    } else {
      skip
    }
    s := s + 1
  }
  return 0
}

structure RocFindOneJnIdInput where
  hN : ℕ
  jm : ℕ
  numJn : ℕ
  p1 : ℕ
  p2 : ℕ
  partOf : List ℕ
  jnSlice : List ℕ
  wJoin : List ℕ
  eLocU : List ℕ
  eLocV : List ℕ
  jnIds : List ℕ
  partOfPtr : ℕ
  jnSlicePtr : ℕ
  wJnPtr : ℕ
  eLocUPtr : ℕ
  eLocVPtr : ℕ
  jnIdsData : ℕ

def rocFindOneJnIdSpec (w : ℕ) : Spec RocFindOneJnIdInput where
  pre := fun x args =>
    ⌜args = [x.p1, x.p2, x.partOfPtr, x.jnSlice.length, x.jnSlicePtr, x.wJnPtr,
        x.eLocUPtr, x.eLocVPtr, x.jnIdsData] ∧
      x.partOf.length = x.hN ∧
      x.eLocU.length = x.jm ∧ x.eLocV.length = x.jm ∧
      x.jnIds.length = x.wJoin.length ∧
      (∀ e ∈ x.jnSlice, e < x.wJoin.length ∧ x.wJoin.getD e 0 < x.jm ∧
        x.eLocU.getD (x.wJoin.getD e 0) 0 < x.hN ∧ x.eLocV.getD (x.wJoin.getD e 0) 0 < x.hN) ∧
      (∃ e ∈ x.jnSlice,
        let eid := x.wJoin.getD e 0
        let q1 := x.partOf.getD (x.eLocU.getD eid 0) x.hN
        let q2 := x.partOf.getD (x.eLocV.getD eid 0) x.hN
        (q1 = x.p1 ∧ q2 = x.p2) ∨ (q1 = x.p2 ∧ q2 = x.p1)) ∧
      x.partOfPtr + x.hN < 2 ^ w ∧
      x.jnSlicePtr + x.jnSlice.length < 2 ^ w ∧
      x.wJnPtr + (encList x.wJoin).length < 2 ^ w ∧
      x.eLocUPtr + x.jm < 2 ^ w ∧ x.eLocVPtr + x.jm < 2 ^ w ∧
      x.jnIdsData + x.jnIds.length < 2 ^ w ∧
      x.jnSlice.length + 2 < 2 ^ w ∧ x.p1 < 2 ^ w ∧ x.p2 < 2 ^ w⌝ *
    Assn.list x.partOfPtr x.partOf *
    Assn.list x.jnSlicePtr x.jnSlice *
    Assn.list x.wJnPtr (encList x.wJoin) *
    Assn.list x.eLocUPtr x.eLocU *
    Assn.list x.eLocVPtr x.eLocV *
    Assn.list x.jnIdsData x.jnIds
  post := fun x args res =>
    ⌜args = [x.p1, x.p2, x.partOfPtr, x.jnSlice.length, x.jnSlicePtr, x.wJnPtr,
        x.eLocUPtr, x.eLocVPtr, x.jnIdsData] ∧
      ∃ e ∈ x.jnSlice,
        let eid := x.wJoin.getD e 0
        let q1 := x.partOf.getD (x.eLocU.getD eid 0) x.hN
        let q2 := x.partOf.getD (x.eLocV.getD eid 0) x.hN
        ((q1 = x.p1 ∧ q2 = x.p2) ∨ (q1 = x.p2 ∧ q2 = x.p1)) ∧
        res = x.jnIds.getD e x.numJn⌝ *
    Assn.list x.partOfPtr x.partOf *
    Assn.list x.jnSlicePtr x.jnSlice *
    Assn.list x.wJnPtr (encList x.wJoin) *
    Assn.list x.eLocUPtr x.eLocU *
    Assn.list x.eLocVPtr x.eLocV *
    Assn.list x.jnIdsData x.jnIds

def rocFindOneJnIdCost (jnSliceLen : ℕ) : ℕ :=
  75 * jnSliceLen + 50

set_option maxHeartbeats 600000 in
theorem rocFindOneJnId_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some rocFindOneJnIdProg) :
    Meets w prog f ((rocFindOneJnIdSpec w).withCost fun x _ => rocFindOneJnIdCost x.jnSlice.length) := by
  sep_enter x with hpoLen huLen hvLen hjiLen hjsOk hEx hpoW hjsW hwjW huW hvW hjiW hjsLenW hp1W hp2W
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList x.wJoin).length = 1 + x.wJoin.length := by simp [encList]; wr_omega
  sep_step -- s := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let s := st.1; let e_ := st.2.1; let eid_ := st.2.2.1; let lu_ := st.2.2.2.1
      let lv_ := st.2.2.2.2.1; let q1_ := st.2.2.2.2.2.1; let q2_ := st.2.2.2.2.2.2.1; let res_ := st.2.2.2.2.2.2.2
      ⟨[x.p1, x.p2, x.partOfPtr, x.jnSlice.length, x.jnSlicePtr, x.wJnPtr,
        x.eLocUPtr, x.eLocVPtr, x.jnIdsData, s, e_, eid_, lu_, lv_, q1_, q2_, res_],
       s ≤ x.jnSlice.length ∧
         ∀ s' < s,
           let e' := x.jnSlice.getD s' 0
           let eid' := x.wJoin.getD e' 0
           let q1' := x.partOf.getD (x.eLocU.getD eid' 0) x.hN
           let q2' := x.partOf.getD (x.eLocV.getD eid' 0) x.hN
           ¬((q1' = x.p1 ∧ q2' = x.p2) ∨ (q1' = x.p2 ∧ q2' = x.p1)),
       75 * (x.jnSlice.length - s) + 25,
       [Assn.list x.partOfPtr x.partOf, Assn.list x.jnSlicePtr x.jnSlice,
        Assn.list x.wJnPtr (encList x.wJoin), Assn.list x.eLocUPtr x.eLocU,
        Assn.list x.eLocVPtr x.eLocV, Assn.list x.jnIdsData x.jnIds]⟩)
    (fun st => x.jnSlice.length - st.1)
    from (0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨s, e_, eid_, lu_, lv_, q1_, q2_, res_⟩
  · have hs : s < x.jnSlice.length := by wr_omega
    wr_set eVal := x.jnSlice[s]'hs
    have heMem : eVal ∈ x.jnSlice := List.getElem_mem hs
    obtain ⟨he_lt, heid_lt, hlu_lt, hlv_lt⟩ := hjsOk eVal heMem
    have heid_get : (encList x.wJoin)[eVal + 1]'(by simp [encList]; wr_omega) = x.wJoin.getD eVal 0 :=
      (List.getD_eq_getElem _ _ he_lt).symm
    wr_set eidVal := x.wJoin.getD eVal 0
    have hlu_get : x.eLocU[eidVal]'(by wr_omega) = x.eLocU.getD eidVal 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hlv_get : x.eLocV[eidVal]'(by wr_omega) = x.eLocV.getD eidVal 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hq1_get : x.partOf[x.eLocU.getD eidVal 0]'(by wr_omega) = x.partOf.getD (x.eLocU.getD eidVal 0) x.hN :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hq2_get : x.partOf[x.eLocV.getD eidVal 0]'(by wr_omega) = x.partOf.getD (x.eLocV.getD eidVal 0) x.hN :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step -- e := mem[jnSlicePtr + s]
    have he1 : e = eVal := ‹e = _›
    subst he1
    sep_step -- eid := mem[wJnPtr + 1 + e]
    have heid1 : eid = eidVal := by rw [‹eid = _›]; exact heid_get
    subst heid1
    sep_step -- lu := mem[eLocUPtr + eid]
    have hlu1 : lu = x.eLocU.getD eidVal 0 := by rw [‹lu = _›, hlu_get]
    subst hlu1
    sep_step -- lv := mem[eLocVPtr + eid]
    have hlv1 : lv = x.eLocV.getD eidVal 0 := by rw [‹lv = _›, hlv_get]
    subst hlv1
    sep_step -- q1 := mem[partOfPtr + lu]
    have hq1_1 : q1 = x.partOf.getD (x.eLocU.getD eidVal 0) x.hN := by rw [‹q1 = _›, hq1_get]
    subst hq1_1
    sep_step -- q2 := mem[partOfPtr + lv]
    have hq2_1 : q2 = x.partOf.getD (x.eLocV.getD eidVal 0) x.hN := by rw [‹q2 = _›, hq2_get]
    subst hq2_1
    sep_step -- if q1 == p1
    · sep_step -- if q2 == p2
      · sep_step; sep_step -- res := mem[jnIdsData + e]
        sep_step -- return res
        exact ⟨eVal, heMem, Or.inl ⟨‹_›, ‹_›⟩, by rw [‹res = _›, List.getD_eq_getElem _ _ (by wr_omega)]⟩
      · sep_step -- skip
        sep_step -- if q1 == p2
        · sep_step -- if q2 == p1 (contradictory with q1 = p1 = p2 and q2 ≠ p2!)
          · sep_step -- skip
            sep_step -- s := s + 1
            · intro s' hs'
              by_cases hss : s' = s
              · subst hss; rw [List.getD_eq_getElem _ _ hs]; dsimp only [eVal, eidVal] at *
                rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> wr_omega
              · exact hinv_1 s' (by wr_omega)
        · sep_step -- skip
          sep_step -- s := s + 1
          · intro s' hs'
            by_cases hss : s' = s
            · subst hss; rw [List.getD_eq_getElem _ _ hs]; dsimp only [eVal, eidVal] at *
              rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> wr_omega
            · exact hinv_1 s' (by wr_omega)
    · sep_step -- skip
      sep_step -- if q1 == p2
      · sep_step -- if q2 == p1
        · sep_step; sep_step -- res := mem[jnIdsData + e]
          sep_step -- return res
          exact ⟨eVal, heMem, Or.inr ⟨‹_›, ‹_›⟩, by rw [‹res = _›, List.getD_eq_getElem _ _ (by wr_omega)]⟩
        · sep_step -- skip
          sep_step -- s := s + 1
          · intro s' hs'
            by_cases hss : s' = s
            · subst hss; rw [List.getD_eq_getElem _ _ hs]; dsimp only [eVal, eidVal] at *
              rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> wr_omega
            · exact hinv_1 s' (by wr_omega)
      · sep_step -- skip
        sep_step -- s := s + 1
        · intro s' hs'
          by_cases hss : s' = s
          · subst hss; rw [List.getD_eq_getElem _ _ hs]; dsimp only [eVal, eidVal] at *
            rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> wr_omega
          · exact hinv_1 s' (by wr_omega)
  · -- exit: impossible because `hEx` guarantees a match in `x.jnSlice`!
    exfalso
    obtain ⟨e, he_mem, hmatch⟩ := hEx
    obtain ⟨s', hs', rfl⟩ := List.getElem_of_mem he_mem
    have hnot := hinv_1 s' (by wr_omega)
    rw [List.getD_eq_getElem _ _ hs'] at hnot
    exact hnot hmatch
  · unfold rocFindOneJnIdCost; push_cast; wr_omega

wram_def rocEmitChildJnIdsProg (findJnP : ℕ)
    (rIGraphPtr, partOfPtr, jnSliceLen, jnSlicePtr, wJnPtr, eLocUPtr, eLocVPtr, jnIdsData, outPtr) {
  rM := mem[rIGraphPtr + 1]
  mem[outPtr] := rM
  k := 0
  while k < rM {
    p1 := mem[rIGraphPtr + 2 + k + k]
    p2 := mem[rIGraphPtr + 2 + k + k + 1]
    g := findJnP(p1, p2, partOfPtr, jnSliceLen, jnSlicePtr, wJnPtr, eLocUPtr, eLocVPtr, jnIdsData)
    mem[outPtr + 1 + k] := g
    k := k + 1
  }
  return outPtr + 1 + rM
}

structure RocEmitChildJnIdsInput where
  hN : ℕ
  jm : ℕ
  numJn : ℕ
  R_i : ConcreteRow
  partOf : List ℕ
  jnSlice : List ℕ
  wJoin : List ℕ
  eLocU : List ℕ
  eLocV : List ℕ
  jnIds : List ℕ
  rIGraphPtr : ℕ
  partOfPtr : ℕ
  jnSlicePtr : ℕ
  wJnPtr : ℕ
  eLocUPtr : ℕ
  eLocVPtr : ℕ
  jnIdsData : ℕ
  outPtr : ℕ

def rocEmitChildJnIdsSpec (w : ℕ) : Spec RocEmitChildJnIdsInput where
  pre := fun x args =>
    ⌜args = [x.rIGraphPtr, x.partOfPtr, x.jnSlice.length, x.jnSlicePtr, x.wJnPtr,
        x.eLocUPtr, x.eLocVPtr, x.jnIdsData, x.outPtr] ∧
      x.partOf.length = x.hN ∧
      x.eLocU.length = x.jm ∧ x.eLocV.length = x.jm ∧
      x.jnIds.length = x.wJoin.length ∧
      (∀ e ∈ x.jnSlice, e < x.wJoin.length ∧ x.wJoin.getD e 0 < x.jm ∧
        x.eLocU.getD (x.wJoin.getD e 0) 0 < x.hN ∧ x.eLocV.getD (x.wJoin.getD e 0) 0 < x.hN) ∧
      (∀ e_i : Fin x.R_i.graph.m,
        let p1 := (x.R_i.graph.edge e_i).1
        let p2 := (x.R_i.graph.edge e_i).2
        p1 < 2 ^ w ∧ p2 < 2 ^ w ∧
        ∃ e ∈ x.jnSlice,
          let eid := x.wJoin.getD e 0
          let q1 := x.partOf.getD (x.eLocU.getD eid 0) x.hN
          let q2 := x.partOf.getD (x.eLocV.getD eid 0) x.hN
          (q1 = p1 ∧ q2 = p2) ∨ (q1 = p2 ∧ q2 = p1)) ∧
      x.rIGraphPtr + x.R_i.graph.encode.length < 2 ^ w ∧
      x.partOfPtr + x.hN < 2 ^ w ∧
      x.jnSlicePtr + x.jnSlice.length < 2 ^ w ∧
      x.wJnPtr + (encList x.wJoin).length < 2 ^ w ∧
      x.eLocUPtr + x.jm < 2 ^ w ∧ x.eLocVPtr + x.jm < 2 ^ w ∧
      x.jnIdsData + x.jnIds.length < 2 ^ w ∧
      x.outPtr + 1 + x.R_i.graph.m < 2 ^ w ∧
      x.jnSlice.length + 2 < 2 ^ w ∧ 2 * x.R_i.graph.m + 4 < 2 ^ w⌝ *
    Assn.list x.rIGraphPtr x.R_i.graph.encode *
    Assn.list x.partOfPtr x.partOf *
    Assn.list x.jnSlicePtr x.jnSlice *
    Assn.list x.wJnPtr (encList x.wJoin) *
    Assn.list x.eLocUPtr x.eLocU *
    Assn.list x.eLocVPtr x.eLocV *
    Assn.list x.jnIdsData x.jnIds *
    Assn.block x.outPtr (1 + x.R_i.graph.m)
  post := fun x args endOut => ⨆ (jnIds_i : List ℕ),
    ⌜args = [x.rIGraphPtr, x.partOfPtr, x.jnSlice.length, x.jnSlicePtr, x.wJnPtr,
        x.eLocUPtr, x.eLocVPtr, x.jnIdsData, x.outPtr] ∧
      endOut = x.outPtr + 1 + x.R_i.graph.m ∧
      jnIds_i.length = x.R_i.graph.m ∧
      ∀ e_i : Fin x.R_i.graph.m,
        let p1 := (x.R_i.graph.edge e_i).1
        let p2 := (x.R_i.graph.edge e_i).2
        ∃ e ∈ x.jnSlice,
          let eid := x.wJoin.getD e 0
          let q1 := x.partOf.getD (x.eLocU.getD eid 0) x.hN
          let q2 := x.partOf.getD (x.eLocV.getD eid 0) x.hN
          ((q1 = p1 ∧ q2 = p2) ∨ (q1 = p2 ∧ q2 = p1)) ∧
          jnIds_i.getD e_i.1 x.numJn = x.jnIds.getD e x.numJn⌝ *
    Assn.list x.rIGraphPtr x.R_i.graph.encode *
    Assn.list x.partOfPtr x.partOf *
    Assn.list x.jnSlicePtr x.jnSlice *
    Assn.list x.wJnPtr (encList x.wJoin) *
    Assn.list x.eLocUPtr x.eLocU *
    Assn.list x.eLocVPtr x.eLocV *
    Assn.list x.jnIdsData x.jnIds *
    Assn.list x.outPtr (encList jnIds_i)

def rocEmitChildJnIdsCost (rM jnSliceLen : ℕ) : ℕ :=
  rM * (rocFindOneJnIdCost jnSliceLen + 55) + 70

private lemma roc_edgeCells_getElem_even (es : List (ℕ × ℕ)) {k : ℕ} (hk : k < es.length) :
    (edgeCells es)[2 * k]'(by rw [length_edgeCells]; wr_omega) = (es[k]'hk).1 := by
  induction es generalizing k with
  | nil => simp at hk
  | cons e t ih =>
    cases k with
    | zero => simp [edgeCells]
    | succ k =>
      have hk' : k < t.length := by simpa using hk
      have h1 : edgeCells (e :: t) = e.1 :: e.2 :: edgeCells t := rfl
      simp only [h1]
      exact ih hk'

private lemma roc_edgeCells_getElem_odd (es : List (ℕ × ℕ)) {k : ℕ} (hk : k < es.length) :
    (edgeCells es)[2 * k + 1]'(by rw [length_edgeCells]; wr_omega) = (es[k]'hk).2 := by
  induction es generalizing k with
  | nil => simp at hk
  | cons e t ih =>
    cases k with
    | zero => simp [edgeCells]
    | succ k =>
      have hk' : k < t.length := by simpa using hk
      have h1 : edgeCells (e :: t) = e.1 :: e.2 :: edgeCells t := rfl
      simp only [h1]
      exact ih hk'

private lemma roc_graph_encode_length (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  have h1 : G.encode = [G.n, G.m] ++ edgeCells G.edges := rfl
  rw [h1, List.length_append, length_edgeCells]; simp [Graph.m]; wr_omega

private lemma graph_encode_edge_fst (G : Graph) {k : ℕ} (hk : k < G.m) :
    G.encode[k + k + 2]'(by rw [roc_graph_encode_length]; wr_omega) =
      (G.edges[k]'hk).1 := by
  have h1 : G.encode = [G.n, G.m] ++ edgeCells G.edges := rfl
  simp only [h1]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; wr_omega)]
  have h2 : k + k + 2 - [G.n, G.m].length = 2 * k := by simp only [List.length_cons, List.length_nil]; wr_omega
  simp only [h2]
  exact roc_edgeCells_getElem_even G.edges hk

private lemma graph_encode_edge_snd (G : Graph) {k : ℕ} (hk : k < G.m) :
    G.encode[k + k + 3]'(by rw [roc_graph_encode_length]; wr_omega) =
      (G.edges[k]'hk).2 := by
  have h1 : G.encode = [G.n, G.m] ++ edgeCells G.edges := rfl
  simp only [h1]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; wr_omega)]
  have h2 : k + k + 3 - [G.n, G.m].length = 2 * k + 1 := by simp only [List.length_cons, List.length_nil]; wr_omega
  simp only [h2]
  exact roc_edgeCells_getElem_odd G.edges hk

set_option maxHeartbeats 600000 in
theorem rocEmitChildJnIds_meets {w : ℕ} {prog : Program} {f findJnP : ℕ}
    (hp : prog.procs[f]? = some (rocEmitChildJnIdsProg findJnP))
    (hfind : Meets w prog findJnP ((rocFindOneJnIdSpec w).withCost fun x _ => rocFindOneJnIdCost x.jnSlice.length)) :
    Meets w prog f ((rocEmitChildJnIdsSpec w).withCost fun x _ => rocEmitChildJnIdsCost x.R_i.graph.m x.jnSlice.length) := by
  sep_enter x with hpoLen huLen hvLen hjiLen hjsOk hExAll hrgW hpoW hjsW hwjW huW hvW hjiW houtW hjsLenW hrMW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hrg_len : x.R_i.graph.encode.length = 2 + 2 * x.R_i.graph.m := roc_graph_encode_length x.R_i.graph
  have hrg_m : x.R_i.graph.encode[1]'(by wr_omega) = x.R_i.graph.m := by simp [Graph.encode, encPairs, Graph.m]
  sep_apply (show Assn.block x.outPtr (1 + x.R_i.graph.m) =
      Assn.block x.outPtr 1 * Assn.block (x.outPtr + 1) x.R_i.graph.m by
    rw [← Assn.block_add])
  refine se_unpack_block
    (pre := [Assn.list x.rIGraphPtr x.R_i.graph.encode, Assn.list x.partOfPtr x.partOf,
             Assn.list x.jnSlicePtr x.jnSlice, Assn.list x.wJnPtr (encList x.wJoin),
             Assn.list x.eLocUPtr x.eLocU, Assn.list x.eLocVPtr x.eLocV, Assn.list x.jnIdsData x.jnIds])
    (post := [Assn.block (x.outPtr + 1) x.R_i.graph.m])
    fun c0 hc0 => ?_
  sep_step -- rM := mem[rIGraphPtr + 1]
  have hrM_eq : rM = x.R_i.graph.m := by rw [‹rM = _›, hrg_m]
  subst hrM_eq
  sep_step -- mem[outPtr] := rM
  sep_apply (show Assn.list x.outPtr (c0.set 0 x.R_i.graph.m) = (x.outPtr ↦ x.R_i.graph.m) by
    cases c0 with | nil => simp at hc0 | cons _ t => cases t with | nil => simp | cons _ _ => simp at hc0)
  sep_step -- k := 0
  wr_set perStep := rocFindOneJnIdCost x.jnSlice.length + 55
  sep_apply (show Assn.block (x.outPtr + 1) x.R_i.graph.m =
      Assn.list (x.outPtr + 1) ([] : List ℕ) * Assn.block (x.outPtr + 1 + 0) (x.R_i.graph.m - 0) by simp)
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let k := st.1; let p1_ := st.2.1; let p2_ := st.2.2.1; let g_ := st.2.2.2.1; let acc := st.2.2.2.2
      ⟨[x.rIGraphPtr, x.partOfPtr, x.jnSlice.length, x.jnSlicePtr, x.wJnPtr,
        x.eLocUPtr, x.eLocVPtr, x.jnIdsData, x.outPtr, x.R_i.graph.m, k, p1_, p2_, g_],
       k ≤ x.R_i.graph.m ∧ acc.length = k ∧
         ∀ (e_i : Fin x.R_i.graph.m), e_i.1 < k →
           let p1 := (x.R_i.graph.edge e_i).1
           let p2 := (x.R_i.graph.edge e_i).2
           ∃ e ∈ x.jnSlice,
             let eid := x.wJoin.getD e 0
             let q1 := x.partOf.getD (x.eLocU.getD eid 0) x.hN
             let q2 := x.partOf.getD (x.eLocV.getD eid 0) x.hN
             ((q1 = p1 ∧ q2 = p2) ∨ (q1 = p2 ∧ q2 = p1)) ∧
             acc.getD e_i.1 x.numJn = x.jnIds.getD e x.numJn,
       (x.R_i.graph.m - k) * perStep + 25,
       [Assn.list x.rIGraphPtr x.R_i.graph.encode, Assn.list x.partOfPtr x.partOf,
        Assn.list x.jnSlicePtr x.jnSlice, Assn.list x.wJnPtr (encList x.wJoin),
        Assn.list x.eLocUPtr x.eLocU, Assn.list x.eLocVPtr x.eLocV, Assn.list x.jnIdsData x.jnIds,
        x.outPtr ↦ x.R_i.graph.m,
        Assn.list (x.outPtr + 1) acc,
        Assn.block (x.outPtr + 1 + k) (x.R_i.graph.m - k)]⟩)
    (fun st => x.R_i.graph.m - st.1)
    from (0, 0, 0, 0, [])
    with ⟨k, p1_, p2_, g_, acc⟩
  · have hk : k < x.R_i.graph.m := by wr_omega
    obtain ⟨hp1W, hp2W, hEx_k⟩ := hExAll ⟨k, hk⟩
    have hf1 := graph_encode_edge_fst x.R_i.graph hk
    have hf2 := graph_encode_edge_snd x.R_i.graph hk
    have hmulZ : ((x.R_i.graph.m : ℤ) - (k : ℤ)) * (perStep : ℤ) =
        (perStep : ℤ) + ((x.R_i.graph.m : ℤ) - ((k + 1 : ℕ) : ℤ)) * (perStep : ℤ) := by
      push_cast; ring
    sep_apply (show Assn.block (x.outPtr + 1 + k) (x.R_i.graph.m - k) =
        Assn.block (x.outPtr + 1 + k) 1 * Assn.block (x.outPtr + 1 + (k + 1)) (x.R_i.graph.m - (k + 1)) by
      conv_lhs => rw [show x.R_i.graph.m - k = 1 + (x.R_i.graph.m - (k + 1)) by wr_omega, Assn.block_add]
      rw [show x.outPtr + 1 + k + 1 = x.outPtr + 1 + (k + 1) by wr_omega])
    refine se_unpack_block
      (pre := [Assn.list x.rIGraphPtr x.R_i.graph.encode, Assn.list x.partOfPtr x.partOf,
               Assn.list x.jnSlicePtr x.jnSlice, Assn.list x.wJnPtr (encList x.wJoin),
               Assn.list x.eLocUPtr x.eLocU, Assn.list x.eLocVPtr x.eLocV, Assn.list x.jnIdsData x.jnIds,
               x.outPtr ↦ x.R_i.graph.m, Assn.list (x.outPtr + 1) acc])
      (post := [Assn.block (x.outPtr + 1 + (k + 1)) (x.R_i.graph.m - (k + 1))])
      fun ck hck => ?_
    sep_step -- p1
    have hp1_eq : p1 = (x.R_i.graph.edge ⟨k, hk⟩).1 := by rw [‹p1 = _›]; exact hf1
    subst hp1_eq
    sep_step -- p2
    have hp2_eq : p2 = (x.R_i.graph.edge ⟨k, hk⟩).2 := by rw [‹p2 = _›]; exact hf2
    subst hp2_eq
    let fIn : RocFindOneJnIdInput := {
      hN := x.hN, jm := x.jm, numJn := x.numJn,
      p1 := (x.R_i.graph.edge ⟨k, hk⟩).1, p2 := (x.R_i.graph.edge ⟨k, hk⟩).2,
      partOf := x.partOf, jnSlice := x.jnSlice, wJoin := x.wJoin,
      eLocU := x.eLocU, eLocV := x.eLocV, jnIds := x.jnIds,
      partOfPtr := x.partOfPtr, jnSlicePtr := x.jnSlicePtr, wJnPtr := x.wJnPtr,
      eLocUPtr := x.eLocUPtr, eLocVPtr := x.eLocVPtr, jnIdsData := x.jnIdsData
    }
    sep_step from fIn -- g := findJnP(...)
    sep_step -- mem[outPtr + 1 + k] := g
    sep_apply (show Assn.list (x.outPtr + 1) acc * Assn.list (x.outPtr + 1 + k) (ck.set 0 g) =
        Assn.list (x.outPtr + 1) (acc ++ [g]) by
      have hck1 : ck.set 0 g = [g] := by
        cases ck with | nil => simp at hck | cons _ t => cases t with | nil => simp | cons _ _ => simp at hck
      rw [hck1, Assn.list_append, hinv_1])
    sep_step -- k := k + 1
    · dsimp only [fIn, perStep] at hmulZ ⊢; wr_omega
    · intro e_i hei
      by_cases hjk : e_i.1 = k
      · have hei_eq : e_i = ⟨k, hk⟩ := Fin.ext hjk
        subst hei_eq
        obtain ⟨e, he_m, hmatch, hgeq⟩ := ‹∃ e ∈ fIn.jnSlice, _›
        refine ⟨e, he_m, hmatch, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [hinv_1]), List.getElem_append_right (by wr_omega)]
        simp [hinv_1, hgeq, fIn]
      · obtain ⟨e, he_m, hmatch, hgeq⟩ := hinv_2 e_i (by wr_omega)
        refine ⟨e, he_m, hmatch, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega),
          List.getElem_append_left (by wr_omega), ← List.getD_eq_getElem _ x.numJn (by wr_omega)]
        exact hgeq
  · have hkeq : k = x.R_i.graph.m := by wr_omega
    subst hkeq
    sep_apply (show Assn.block (x.outPtr + 1 + x.R_i.graph.m) (x.R_i.graph.m - x.R_i.graph.m) = 1 by simp)
    sep_apply (show (x.outPtr ↦ x.R_i.graph.m) * Assn.list (x.outPtr + 1) acc = Assn.list x.outPtr (encList acc) by
      unfold encList; rw [hinv_1, Assn.list_cons])
    sep_step -- return outPtr + 1 + rM
    · exact fun e_i => hinv_2 e_i e_i.2
  · dsimp only [perStep]; unfold rocEmitChildJnIdsCost
    simp only [Nat.cast_zero, sub_zero]; push_cast; wr_omega

/-! ## Section 4: `rocEmitChildReqProg` -/

wram_def rocEmitChildReqProg (elrP skipP emitBrP emitJnP : ℕ)
    (i, eMax, a_i, n_i, rN, numBr, trLen, trLocPtr, jnLen, jnLocPtr,
     jnSlicePtr, wJnPtr, eLocUPtr, eLocVPtr, brIdsData, jnIdsData, p2Scr, taskOut) {
  brOfLocPtr := p2Scr
  partOfOut := p2Scr + eMax
  partBrOut := partOfOut + eMax
  padOut := partBrOut + eMax
  elrScratch := padOut + eMax
  mem[taskOut] := i
  rOut := taskOut + 1
  numParts := elrP(a_i, n_i, rN, brOfLocPtr, trLen, trLocPtr, jnLen, jnLocPtr,
    partOfOut, partBrOut, padOut, rOut, elrScratch)
  rN_i := mem[rOut]
  rM_i := mem[rOut + 1]
  padLen := rN_i - numParts
  brOut := skipP(rOut + 2 + rM_i + rM_i)
  jnOut := emitBrP(numParts, padLen, partBrOut, brIdsData, numBr, brOut)
  endOut := emitJnP(rOut, partOfOut, jnLen, jnSlicePtr, wJnPtr, eLocUPtr, eLocVPtr, jnIdsData, jnOut)
  return endOut
}

structure RocEmitChildReqInput where
  i : ℕ
  eMax : ℕ
  a_i : ℕ
  n_i : ℕ
  rN : ℕ
  jm : ℕ
  numBr : ℕ
  numJn : ℕ
  brOfLoc : List ℕ
  trEdges : List (ℕ × ℕ)
  jnSlice : List ℕ
  wJoin : List ℕ
  eLocU : List ℕ
  eLocV : List ℕ
  brIds : List ℕ
  jnIds : List ℕ
  trLocPtr : ℕ
  jnLocPtr : ℕ
  jnSlicePtr : ℕ
  wJnPtr : ℕ
  eLocUPtr : ℕ
  eLocVPtr : ℕ
  brIdsData : ℕ
  jnIdsData : ℕ
  p2Scr : ℕ
  taskOut : ℕ

def rocEmitChildReqSpec (w : ℕ) : Spec RocEmitChildReqInput where
  pre := fun x args =>
    let jnEdges := localJoinEdgePairsOf x.wJoin x.eLocU x.eLocV x.jnSlice
    ⌜args = [x.i, x.eMax, x.a_i, x.n_i, x.rN, x.numBr, x.trEdges.length, x.trLocPtr,
        x.jnSlice.length, x.jnLocPtr, x.jnSlicePtr, x.wJnPtr, x.eLocUPtr, x.eLocVPtr,
        x.brIdsData, x.jnIdsData, x.p2Scr, x.taskOut] ∧
      x.a_i ≤ x.n_i ∧ x.n_i ≤ x.eMax ∧
      x.brOfLoc.length = x.n_i ∧
      (∀ v < x.n_i, x.brOfLoc.getD v x.rN ≤ x.rN) ∧
      (∀ e ∈ x.trEdges, e.1 < x.n_i ∧ e.2 < x.n_i ∧
        x.brOfLoc.getD e.1 x.rN < x.rN ∧ x.brOfLoc.getD e.1 x.rN = x.brOfLoc.getD e.2 x.rN) ∧
      x.eLocU.length = x.jm ∧ x.eLocV.length = x.jm ∧
      x.brIds.length = x.rN ∧ x.jnIds.length = x.wJoin.length ∧
      (∀ e ∈ x.jnSlice, e < x.wJoin.length ∧ x.wJoin.getD e 0 < x.jm ∧
        x.eLocU.getD (x.wJoin.getD e 0) 0 < x.n_i ∧ x.eLocV.getD (x.wJoin.getD e 0) 0 < x.n_i) ∧
      x.trLocPtr + 2 * x.trEdges.length < 2 ^ w ∧
      x.jnLocPtr + 2 * x.jnSlice.length < 2 ^ w ∧
      x.jnSlicePtr + x.jnSlice.length < 2 ^ w ∧
      x.wJnPtr + (encList x.wJoin).length < 2 ^ w ∧
      x.eLocUPtr + x.jm < 2 ^ w ∧ x.eLocVPtr + x.jm < 2 ^ w ∧
      x.brIdsData + x.rN < 2 ^ w ∧ x.jnIdsData + x.jnIds.length < 2 ^ w ∧
      x.p2Scr + rocPhase2ScrSize x.eMax < 2 ^ w ∧
      x.taskOut + rocOneTaskCap x.eMax < 2 ^ w ∧
      x.eMax * x.eMax + 4 < 2 ^ w ∧ x.rN + 2 < 2 ^ w ∧
      2 * x.trEdges.length + 4 < 2 ^ w ∧ 2 * x.jnSlice.length + 4 < 2 ^ w ∧
      2 * (x.eMax * x.eMax) + 4 < 2 ^ w ∧ 2 * x.eMax + 4 < 2 ^ w ∧
      x.i < 2 ^ w ∧ x.numBr < 2 ^ w⌝ *
    Assn.list x.trLocPtr (x.trEdges.flatMap fun e => [e.1, e.2]) *
    Assn.list x.jnLocPtr (jnEdges.flatMap fun e => [e.1, e.2]) *
    Assn.list x.jnSlicePtr x.jnSlice *
    Assn.list x.wJnPtr (encList x.wJoin) *
    Assn.list x.eLocUPtr x.eLocU *
    Assn.list x.eLocVPtr x.eLocV *
    Assn.list x.brIdsData x.brIds *
    Assn.list x.jnIdsData x.jnIds *
    Assn.list x.p2Scr x.brOfLoc *
    Assn.block (x.p2Scr + x.n_i) (rocPhase2ScrSize x.eMax - x.n_i) *
    Assn.block x.taskOut (rocOneTaskCap x.eMax)
  post := fun x args endOut => ⨆ (req_i : LiftReq),
    let jnEdges := localJoinEdgePairsOf x.wJoin x.eLocU x.eLocV x.jnSlice
    ⌜args = [x.i, x.eMax, x.a_i, x.n_i, x.rN, x.numBr, x.trEdges.length, x.trLocPtr,
        x.jnSlice.length, x.jnLocPtr, x.jnSlicePtr, x.wJnPtr, x.eLocUPtr, x.eLocVPtr,
        x.brIdsData, x.jnIdsData, x.p2Scr, x.taskOut] ∧
      1 + req_i.encode.length ≤ rocOneTaskCap x.eMax ∧
      endOut = x.taskOut + 1 + req_i.encode.length ∧
      ∃ numParts partOf partBranch padPorts,
        LocalRowExtraction x.a_i x.n_i x.rN x.brOfLoc x.trEdges jnEdges
          numParts partOf partBranch padPorts req_i.row ∧
        req_i.brIds.length = req_i.row.graph.n ∧
        (∀ idx < numParts, req_i.brIds.getD idx x.numBr = x.brIds.getD (partBranch.getD idx 0) x.numBr) ∧
        (∀ t < padPorts.length, req_i.brIds.getD (numParts + t) x.numBr = x.numBr) ∧
        req_i.jnIds.length = req_i.row.graph.m ∧
        (∀ e_i : Fin req_i.row.graph.m,
          let p1 := (req_i.row.graph.edge e_i).1
          let p2 := (req_i.row.graph.edge e_i).2
          ∃ e ∈ x.jnSlice,
            let eid := x.wJoin.getD e 0
            let q1 := partOf.getD (x.eLocU.getD eid 0) x.n_i
            let q2 := partOf.getD (x.eLocV.getD eid 0) x.n_i
            ((q1 = p1 ∧ q2 = p2) ∨ (q1 = p2 ∧ q2 = p1)) ∧
            req_i.jnIds.getD e_i.1 x.numJn = x.jnIds.getD e x.numJn)⌝ *
    Assn.list x.trLocPtr (x.trEdges.flatMap fun e => [e.1, e.2]) *
    Assn.list x.jnLocPtr (jnEdges.flatMap fun e => [e.1, e.2]) *
    Assn.list x.jnSlicePtr x.jnSlice *
    Assn.list x.wJnPtr (encList x.wJoin) *
    Assn.list x.eLocUPtr x.eLocU *
    Assn.list x.eLocVPtr x.eLocV *
    Assn.list x.brIdsData x.brIds *
    Assn.list x.jnIdsData x.jnIds *
    Assn.block x.p2Scr (rocPhase2ScrSize x.eMax) *
    Assn.list x.taskOut (x.i :: req_i.encode) *
    Assn.block (x.taskOut + 1 + req_i.encode.length) (rocOneTaskCap x.eMax - (1 + req_i.encode.length))

def rocEmitChildReqCost (eMax trLen jnLen : ℕ) : ℕ :=
  extractLocalRowDecompCost eMax eMax trLen jnLen +
  rmSkipEncListsCost (2 * eMax) +
  rocEmitChildBrIdsCost eMax eMax +
  rocEmitChildJnIdsCost (eMax * eMax) jnLen + 150

private lemma extractLocalRowDecompCost_mono_an {a₁ n₁ a₂ n₂ trLen jnLen : ℕ}
    (ha : a₁ ≤ a₂) (hn : n₁ ≤ n₂) :
    extractLocalRowDecompCost a₁ n₁ trLen jnLen ≤ extractLocalRowDecompCost a₂ n₂ trLen jnLen := by
  unfold extractLocalRowDecompCost
  have hsq : n₁ * n₁ ≤ n₂ * n₂ := Nat.mul_le_mul hn hn
  have hcb : n₁ * n₁ * n₁ ≤ n₂ * n₂ * n₂ := Nat.mul_le_mul hsq hn
  have hna : n₁ * a₁ ≤ n₂ * a₂ := Nat.mul_le_mul hn ha
  have h1 : 120 * n₁ * a₁ = 120 * (n₁ * a₁) := by ring
  have h2 : 120 * n₂ * a₂ = 120 * (n₂ * a₂) := by ring
  wr_omega

private lemma block_add_eq {a n₁ n₂ b : ℕ} (h : b = a + n₁) :
    Assn.block a n₁ * Assn.block b n₂ = Assn.block a (n₁ + n₂) := by
  subst h; exact (Assn.block_add a n₁ n₂).symm

set_option maxHeartbeats 800000 in
theorem rocEmitChildReq_meets {w : ℕ} {prog : Program} {f elrP skipP emitBrP emitJnP : ℕ}
    (hp : prog.procs[f]? = some (rocEmitChildReqProg elrP skipP emitBrP emitJnP))
    (helr : Meets w prog elrP ((extractLocalRowSpec w).withCost fun x _ =>
      extractLocalRowDecompCost x.1 x.2.1 x.2.2.2.2.1.length x.2.2.2.2.2.length))
    (hskip : Meets w prog skipP ((rmSkipEncListsSpec w).withCost fun ls _ => rmSkipEncListsCost ls.length))
    (hbr : Meets w prog emitBrP ((rocEmitChildBrIdsSpec w).withCost fun x _ => rocEmitChildBrIdsCost x.numParts x.padLen))
    (hjn : Meets w prog emitJnP ((rocEmitChildJnIdsSpec w).withCost fun x _ => rocEmitChildJnIdsCost x.R_i.graph.m x.jnSlice.length)) :
    Meets w prog f ((rocEmitChildReqSpec w).withCost fun x _ =>
      rocEmitChildReqCost x.eMax x.trEdges.length x.jnSlice.length) := by
  sep_enter x with ha_le hn_le hbrLen hbrLe htrOk huLen hvLen hbiLen hjiLen hjsOk htrW hjnW hjsW hwjW huW hvW hbiW hjiW hscrW htaskW hesqW hrNW h2trW h2jnW h2esqW h2eW hiW hnbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hscr_le : x.p2Scr + 4 * x.eMax + extractLocalRowScratch x.eMax < 2 ^ w := by
    unfold rocPhase2ScrSize at hscrW; wr_omega
  have htask_le1 : x.taskOut + 1 + extractLocalRowOutCap x.eMax x.eMax < 2 ^ w := by
    unfold rocOneTaskCap at htaskW; wr_omega
  wr_set jnEdges := localJoinEdgePairsOf x.wJoin x.eLocU x.eLocV x.jnSlice
  have hjnLen_eq : jnEdges.length = x.jnSlice.length := by simp [jnEdges, localJoinEdgePairsOf]
  have hjn_lt : ∀ e ∈ jnEdges, e.1 < x.n_i ∧ e.2 < x.n_i := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    obtain ⟨_, _, h1, h2⟩ := hjsOk j hj
    exact ⟨h1, h2⟩
  have htrFlat_len : (x.trEdges.flatMap fun e => [e.1, e.2]).length = 2 * x.trEdges.length := pairFlat_length x.trEdges
  have hjnFlat_len : (jnEdges.flatMap fun e => [e.1, e.2]).length = 2 * x.jnSlice.length := by
    rw [pairFlat_length, hjnLen_eq]
  have helrCap_le : extractLocalRowOutCap x.a_i x.n_i ≤ extractLocalRowOutCap x.eMax x.eMax :=
    extractLocalRowOutCap_mono (le_trans ha_le hn_le) hn_le
  have helrScr_le : extractLocalRowScratch x.n_i ≤ extractLocalRowScratch x.eMax :=
    extractLocalRowScratch_mono hn_le
  have hni_sq_le : x.n_i * x.n_i ≤ x.eMax * x.eMax := Nat.mul_le_mul hn_le hn_le
  -- Split `p2Scr` tail into `brOfLoc` tail + `partOf` + `partBr` + `padOut` + `elrScratch`
  sep_apply (show Assn.block (x.p2Scr + x.n_i) (rocPhase2ScrSize x.eMax - x.n_i) =
      Assn.block (x.p2Scr + x.n_i) (x.eMax - x.n_i) *
      Assn.block (x.p2Scr + x.eMax) x.n_i *
      Assn.block (x.p2Scr + x.eMax + x.n_i) (x.eMax - x.n_i) *
      Assn.block (x.p2Scr + x.eMax + x.eMax) x.n_i *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.n_i) (x.eMax - x.n_i) *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax) x.a_i *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax + x.a_i) (x.eMax - x.a_i) *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax + x.eMax) (extractLocalRowScratch x.n_i) *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax + x.eMax + extractLocalRowScratch x.n_i)
        (extractLocalRowScratch x.eMax - extractLocalRowScratch x.n_i) by
    unfold rocPhase2ScrSize
    repeat rw [block_add_eq (by wr_omega)]
    congr 1; wr_omega)
  -- Split `taskOut` into `1` + `extractLocalRowOutCap a_i n_i` + tail
  sep_apply (show Assn.block x.taskOut (rocOneTaskCap x.eMax) =
      Assn.block x.taskOut 1 *
      Assn.block (x.taskOut + 1) (extractLocalRowOutCap x.a_i x.n_i) *
      Assn.block (x.taskOut + 1 + extractLocalRowOutCap x.a_i x.n_i)
        (rocOneTaskCap x.eMax - 1 - extractLocalRowOutCap x.a_i x.n_i) by
    unfold rocOneTaskCap
    repeat rw [block_add_eq (by wr_omega)]
    congr 1; wr_omega)
  refine se_unpack_block
    (pre := [Assn.list x.trLocPtr (x.trEdges.flatMap fun e => [e.1, e.2]),
             Assn.list x.jnLocPtr (jnEdges.flatMap fun e => [e.1, e.2]),
             Assn.list x.jnSlicePtr x.jnSlice, Assn.list x.wJnPtr (encList x.wJoin),
             Assn.list x.eLocUPtr x.eLocU, Assn.list x.eLocVPtr x.eLocV,
             Assn.list x.brIdsData x.brIds, Assn.list x.jnIdsData x.jnIds,
             Assn.list x.p2Scr x.brOfLoc,
             Assn.block (x.p2Scr + x.n_i) (x.eMax - x.n_i),
             Assn.block (x.p2Scr + x.eMax) x.n_i,
             Assn.block (x.p2Scr + x.eMax + x.n_i) (x.eMax - x.n_i),
             Assn.block (x.p2Scr + x.eMax + x.eMax) x.n_i,
             Assn.block (x.p2Scr + x.eMax + x.eMax + x.n_i) (x.eMax - x.n_i),
             Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax) x.a_i,
             Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax + x.a_i) (x.eMax - x.a_i),
             Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax + x.eMax) (extractLocalRowScratch x.n_i),
             Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax + x.eMax + extractLocalRowScratch x.n_i)
               (extractLocalRowScratch x.eMax - extractLocalRowScratch x.n_i)])
    (post := [Assn.block (x.taskOut + 1) (extractLocalRowOutCap x.a_i x.n_i),
              Assn.block (x.taskOut + 1 + extractLocalRowOutCap x.a_i x.n_i)
                (rocOneTaskCap x.eMax - 1 - extractLocalRowOutCap x.a_i x.n_i)])
    fun c0 hc0 => ?_
  sep_step -- brOfLocPtr
  sep_step -- partOfOut
  have hpoPtr_eq : partOfOut = x.p2Scr + x.eMax := ‹partOfOut = _›; subst hpoPtr_eq
  sep_step -- partBrOut
  have hpbPtr_eq : partBrOut = x.p2Scr + x.eMax + x.eMax := ‹partBrOut = _›; subst hpbPtr_eq
  sep_step -- padOut
  have hpadPtr_eq : padOut = x.p2Scr + x.eMax + x.eMax + x.eMax := ‹padOut = _›; subst hpadPtr_eq
  sep_step -- elrScratch
  have helrPtr_eq : elrScratch = x.p2Scr + x.eMax + x.eMax + x.eMax + x.eMax := ‹elrScratch = _›; subst helrPtr_eq
  sep_step -- mem[taskOut] := i
  sep_apply (show Assn.list x.taskOut (c0.set 0 x.i) = (x.taskOut ↦ x.i) by
    cases c0 with | nil => simp at hc0 | cons _ t => cases t with | nil => simp | cons _ _ => simp at hc0)
  sep_step -- rOut := taskOut + 1
  have hrOut_eq : rOut = x.taskOut + 1 := ‹rOut = _›
  subst hrOut_eq
  have hrOutW : x.taskOut + 1 + extractLocalRowOutCap x.a_i x.n_i < 2 ^ w := by unfold rocOneTaskCap at htaskW; wr_omega
  have hscrElrW : x.p2Scr + x.eMax + x.eMax + x.eMax + x.eMax + extractLocalRowScratch x.n_i < 2 ^ w := by
    unfold rocPhase2ScrSize at hscrW; wr_omega
  sep_step from (x.a_i, x.n_i, x.rN, x.brOfLoc, x.trEdges, jnEdges) -- elrP
  have hEx : LocalRowExtraction x.a_i x.n_i x.rN x.brOfLoc x.trEdges jnEdges numParts partOf partBranch padPorts R_i := ‹_›
  have hRenc_le : R_i.encode.length ≤ extractLocalRowOutCap x.a_i x.n_i := ‹_›
  obtain ⟨hpad_le, hrN_le, hrM_le⟩ := roc_localRow_bounds ha_le hn_le hEx
  have hR_gLen : R_i.graph.encode.length = 2 + 2 * R_i.graph.m := roc_graph_encode_length R_i.graph
  have hR_enc_eq : R_i.encode = R_i.graph.encode ++ encLists R_i.labels := rfl
  -- Split `Assn.list (taskOut + 1) R_i.encode` into `R_i.graph.encode` and `encLists R_i.labels`
  sep_apply (show Assn.list (x.taskOut + 1) R_i.encode =
      Assn.list (x.taskOut + 1) R_i.graph.encode *
      Assn.list (x.taskOut + 1 + 2 + 2 * R_i.graph.m) (encLists R_i.labels) by
    rw [hR_enc_eq, Assn.list_append, hR_gLen, show x.taskOut + 1 + (2 + 2 * R_i.graph.m) = x.taskOut + 1 + 2 + 2 * R_i.graph.m by wr_omega])
  have hRg_0 : R_i.graph.encode[0]'(by wr_omega) = R_i.graph.n := by simp [Graph.encode]
  have hRg_1 : R_i.graph.encode[1]'(by wr_omega) = R_i.graph.m := by simp [Graph.encode, encPairs, Graph.m]
  sep_step -- rN_i := mem[rOut]
  have hrNi_eq : rN_i = R_i.graph.n := by rw [‹rN_i = _›]; exact hRg_0
  subst hrNi_eq
  sep_step -- rM_i := mem[rOut + 1]
  have hrMi_eq : rM_i = R_i.graph.m := by rw [‹rM_i = _›]; exact hRg_1
  subst hrMi_eq
  sep_step -- padLen := rN_i - numParts
  have hpadLen_eq : padLen = padPorts.length := by have := hEx.row_n; wr_omega
  subst hpadLen_eq
  have hskipW : x.taskOut + 1 + 2 + 2 * R_i.graph.m + (encLists R_i.labels).length < 2 ^ w := by
    have : R_i.encode.length = 2 + 2 * R_i.graph.m + (encLists R_i.labels).length := by
      rw [hR_enc_eq, List.length_append, hR_gLen]
    wr_omega
  have hlabLen_W : R_i.labels.length + 2 < 2 ^ w := by rw [hEx.row_labels_len]; wr_omega
  sep_step from R_i.labels -- brOut := skipP(...)
  have hbrOut_eq : brOut = x.taskOut + 1 + R_i.encode.length := by
    have h1 : R_i.encode.length = 2 + 2 * R_i.graph.m + (encLists R_i.labels).length := by
      rw [hR_enc_eq, List.length_append, hR_gLen]
    wr_omega
  subst hbrOut_eq
  -- Merge the leftover of `extractLocalRowOutCap` with the rest of `rocOneTaskCap`, then split for `brIds`, `jnIds`, tail
  have htot_le : 1 + R_i.encode.length + (1 + R_i.graph.n) + (1 + R_i.graph.m) ≤ rocOneTaskCap x.eMax := by
    unfold rocOneTaskCap; wr_omega
  sep_apply (show Assn.block (x.taskOut + 1 + R_i.encode.length) (extractLocalRowOutCap x.a_i x.n_i - R_i.encode.length) *
      Assn.block (x.taskOut + 1 + extractLocalRowOutCap x.a_i x.n_i)
        (rocOneTaskCap x.eMax - 1 - extractLocalRowOutCap x.a_i x.n_i) =
      Assn.block (x.taskOut + 1 + R_i.encode.length) (1 + numParts + padPorts.length) *
      Assn.block (x.taskOut + 1 + R_i.encode.length + 1 + numParts + padPorts.length) (1 + R_i.graph.m) *
      Assn.block (x.taskOut + 1 + (R_i.encode.length + (1 + R_i.graph.n) + (1 + R_i.graph.m)))
        (rocOneTaskCap x.eMax - (1 + (R_i.encode.length + (1 + R_i.graph.n) + (1 + R_i.graph.m)))) by
    have hRn := hEx.row_n
    unfold rocOneTaskCap at htot_le ⊢
    rw [block_add_eq (by wr_omega)]
    conv_rhs => repeat rw [block_add_eq (by wr_omega)]
    congr 1; wr_omega)
  let brIn : RocEmitChildBrIdsInput := {
    numParts := numParts, padLen := padPorts.length, numBr := x.numBr,
    partBr := partBranch, brIds := x.brIds,
    partBrPtr := x.p2Scr + x.eMax + x.eMax, brIdsData := x.brIdsData,
    outPtr := x.taskOut + 1 + R_i.encode.length
  }
  have hpb_len : partBranch.length = numParts := hEx.partBranch_len
  have hpb_lt : ∀ idx < numParts, partBranch.getD idx 0 < x.brIds.length := fun idx hidx => by
    rw [hbiLen]; exact hEx.partBranch_lt idx hidx
  have hbr_outW : x.taskOut + 1 + R_i.encode.length + 1 + numParts + padPorts.length < 2 ^ w := by
    have := hEx.row_n; wr_omega
  have hbr_pbW : brIn.partBrPtr + brIn.numParts < 2 ^ w := by dsimp only [brIn]; have := hEx.numParts_le; wr_omega
  have hbr_biW : brIn.brIdsData + brIn.brIds.length < 2 ^ w := by dsimp only [brIn]; wr_omega
  have hbr_nW : brIn.numParts + brIn.padLen + 2 < 2 ^ w := by dsimp only [brIn]; have := hEx.row_n; wr_omega
  sep_step from brIn -- jnOut := emitBrP(...)
  have hjnOut_eq : jnOut = x.taskOut + 1 + R_i.encode.length + 1 + numParts + padPorts.length := ‹jnOut = _›
  subst hjnOut_eq
  let jnIn : RocEmitChildJnIdsInput := {
    hN := x.n_i, jm := x.jm, numJn := x.numJn, R_i := R_i,
    partOf := partOf, jnSlice := x.jnSlice, wJoin := x.wJoin,
    eLocU := x.eLocU, eLocV := x.eLocV, jnIds := x.jnIds,
    rIGraphPtr := x.taskOut + 1, partOfPtr := x.p2Scr + x.eMax,
    jnSlicePtr := x.jnSlicePtr, wJnPtr := x.wJnPtr,
    eLocUPtr := x.eLocUPtr, eLocVPtr := x.eLocVPtr, jnIdsData := x.jnIdsData,
    outPtr := x.taskOut + 1 + R_i.encode.length + 1 + numParts + padPorts.length
  }
  have hEx_jn : ∀ e_i : Fin R_i.graph.m,
      let p1 := (R_i.graph.edge e_i).1
      let p2 := (R_i.graph.edge e_i).2
      p1 < 2 ^ w ∧ p2 < 2 ^ w ∧
      ∃ e ∈ x.jnSlice,
        let eid := x.wJoin.getD e 0
        let q1 := partOf.getD (x.eLocU.getD eid 0) x.n_i
        let q2 := partOf.getD (x.eLocV.getD eid 0) x.n_i
        (q1 = p1 ∧ q2 = p2) ∨ (q1 = p2 ∧ q2 = p1) := by
    intro e_i
    have hs := hEx.row_edge_sound _ (List.getElem_mem e_i.2)
    have hnp := hEx.numParts_le
    have h1 : (R_i.graph.edge e_i).1 < numParts := hs.1
    have h2 : (R_i.graph.edge e_i).2 < numParts := hs.2.1
    refine ⟨by wr_omega, by wr_omega, ?_⟩
    exact rocBag_findParentJoin_exists (eLocU := fun eid => x.eLocU.getD eid 0)
      (eLocV := fun eid => x.eLocV.getD eid 0) hEx e_i
  have hpo_len : partOf.length = x.n_i := hEx.partOf_len
  have hjn_outW : x.taskOut + 1 + R_i.encode.length + 1 + numParts + padPorts.length + 1 + R_i.graph.m < 2 ^ w := by
    have := hEx.row_n; wr_omega
  have hjn_rgW : jnIn.rIGraphPtr + jnIn.R_i.graph.encode.length < 2 ^ w := by
    dsimp only [jnIn]; rw [hR_gLen]; wr_omega
  have hjn_poW : jnIn.partOfPtr + jnIn.hN < 2 ^ w := by dsimp only [jnIn]; wr_omega
  have hjn_jsW : jnIn.jnSlice.length + 2 < 2 ^ w := by dsimp only [jnIn]; wr_omega
  have hjn_2mW : 2 * jnIn.R_i.graph.m + 4 < 2 ^ w := by dsimp only [jnIn]; wr_omega
  sep_step from jnIn -- endOut := emitJnP(...)
  dsimp only [jnIn] at *
  -- Reassemble `p2Scr` block
  sep_apply (Assn.list_le_block (a := x.p2Scr) hbrLen)
  sep_apply (Assn.list_le_block (a := x.p2Scr + x.eMax) hpo_len)
  sep_apply (Assn.list_le_block (a := x.p2Scr + x.eMax + x.eMax) hpb_len)
  sep_apply (Assn.list_le_block (a := x.p2Scr + x.eMax + x.eMax + x.eMax) (rfl : padPorts.length = padPorts.length))
  sep_apply (show Assn.block x.p2Scr x.n_i *
      Assn.block (x.p2Scr + x.n_i) (x.eMax - x.n_i) *
      Assn.block (x.p2Scr + x.eMax) x.n_i *
      Assn.block (x.p2Scr + x.eMax + x.n_i) (x.eMax - x.n_i) *
      Assn.block (x.p2Scr + x.eMax + x.eMax) numParts *
      Assn.block (x.p2Scr + x.eMax + x.eMax + numParts) (x.n_i - numParts) *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.n_i) (x.eMax - x.n_i) *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax) padPorts.length *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax + padPorts.length) (x.a_i - padPorts.length) *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax + x.a_i) (x.eMax - x.a_i) *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax + x.eMax) (extractLocalRowScratch x.n_i) *
      Assn.block (x.p2Scr + x.eMax + x.eMax + x.eMax + x.eMax + extractLocalRowScratch x.n_i)
        (extractLocalRowScratch x.eMax - extractLocalRowScratch x.n_i) =
      Assn.block x.p2Scr (rocPhase2ScrSize x.eMax) by
    have hnp := hEx.numParts_le
    unfold rocPhase2ScrSize
    repeat rw [block_add_eq (by wr_omega)]
    congr 1; wr_omega)
  -- Reassemble `x.i :: req_i.encode`
  let brIds_i := rocChildBrIds numParts padPorts.length x.numBr partBranch x.brIds
  let req_i : LiftReq := { row := R_i, brIds := brIds_i, jnIds := jnIds_i }
  have hreq_enc_len : req_i.encode.length = R_i.encode.length + (1 + R_i.graph.n) + (1 + R_i.graph.m) := by
    simp only [req_i, LiftReq.encode, encList, List.length_append, List.length_cons,
      brIds_i, rocChildBrIds_length, ‹jnIds_i.length = R_i.graph.m›, hEx.row_n]
    wr_omega
  sep_apply (show (x.taskOut ↦ x.i) *
      Assn.list (x.taskOut + 1) R_i.graph.encode *
      Assn.list (x.taskOut + 1 + 2 + 2 * R_i.graph.m) (encLists R_i.labels) *
      Assn.list (x.taskOut + 1 + R_i.encode.length) (encList brIds_i) *
      Assn.list (x.taskOut + 1 + R_i.encode.length + 1 + numParts + padPorts.length) (encList jnIds_i) =
      Assn.list x.taskOut (x.i :: req_i.encode) by
    have hbr_el : (encList brIds_i).length = 1 + numParts + padPorts.length := by
      simp [encList, brIds_i, rocChildBrIds_length]; wr_omega
    simp only [req_i, LiftReq.encode, Assn.list_cons, Assn.list_append, List.length_append, hR_enc_eq, hR_gLen, hbr_el]
    have h1 : x.taskOut + 1 + (2 + 2 * R_i.graph.m) = x.taskOut + 1 + 2 + 2 * R_i.graph.m := by wr_omega
    have h2 : x.taskOut + 1 + (2 + 2 * R_i.graph.m + (encLists R_i.labels).length) =
        x.taskOut + 1 + R_i.encode.length := by rw [hR_enc_eq, List.length_append, hR_gLen]
    have h3 : x.taskOut + 1 + (2 + 2 * R_i.graph.m + (encLists R_i.labels).length + (1 + numParts + padPorts.length)) =
        x.taskOut + 1 + R_i.encode.length + 1 + numParts + padPorts.length := by
      rw [hR_enc_eq, List.length_append, hR_gLen]; wr_omega
    rw [h1, h2, h3]; simp only [mul_assoc])
  sep_apply (show Assn.block (x.taskOut + 1 + (R_i.encode.length + (1 + R_i.graph.n) + (1 + R_i.graph.m)))
      (rocOneTaskCap x.eMax - (1 + (R_i.encode.length + (1 + R_i.graph.n) + (1 + R_i.graph.m)))) =
      Assn.block (x.taskOut + 1 + req_i.encode.length) (rocOneTaskCap x.eMax - (1 + req_i.encode.length)) by
    rw [hreq_enc_len])
  have hbr_len_i : req_i.brIds.length = req_i.row.graph.n := by
    simp [req_i, brIds_i, rocChildBrIds_length, hEx.row_n]
  have hbr_part : ∀ idx < numParts,
      req_i.brIds.getD idx x.numBr = x.brIds.getD (partBranch.getD idx 0) x.numBr := fun idx hidx =>
    rocChildBrIds_getD_part hidx
  have hbr_pad : ∀ t < padPorts.length, req_i.brIds.getD (numParts + t) x.numBr = x.numBr := fun t ht =>
    rocChildBrIds_getD_pad ht
  have hend_eq : endOut = x.taskOut + 1 + req_i.encode.length := by
    have := hEx.row_n; wr_omega
  have hc1 := extractLocalRowDecompCost_mono_an (trLen := x.trEdges.length) (jnLen := jnEdges.length)
    (le_trans ha_le hn_le) hn_le
  rw [hjnLen_eq] at hc1
  have hc2 : rmSkipEncListsCost R_i.labels.length ≤ rmSkipEncListsCost (2 * x.eMax) := by
    unfold rmSkipEncListsCost; rw [hEx.row_labels_len]; wr_omega
  have hc3 : rocEmitChildBrIdsCost numParts padPorts.length ≤ rocEmitChildBrIdsCost x.eMax x.eMax := by
    unfold rocEmitChildBrIdsCost; have := hEx.numParts_le; wr_omega
  have hc4 : rocEmitChildJnIdsCost R_i.graph.m x.jnSlice.length ≤
      rocEmitChildJnIdsCost (x.eMax * x.eMax) x.jnSlice.length := by
    unfold rocEmitChildJnIdsCost
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hrM_le) _
  have h1Z : (extractLocalRowDecompCost x.a_i x.n_i x.trEdges.length jnEdges.length : ℤ) ≤
      extractLocalRowDecompCost x.eMax x.eMax x.trEdges.length x.jnSlice.length := by
    rw [hjnLen_eq]; exact_mod_cast hc1
  have h2Z : (rmSkipEncListsCost R_i.labels.length : ℤ) ≤ rmSkipEncListsCost (2 * x.eMax) := by exact_mod_cast hc2
  have h3Z : (rocEmitChildBrIdsCost numParts padPorts.length : ℤ) ≤ rocEmitChildBrIdsCost x.eMax x.eMax := by exact_mod_cast hc3
  have h4Z : (rocEmitChildJnIdsCost R_i.graph.m x.jnSlice.length : ℤ) ≤ rocEmitChildJnIdsCost (x.eMax * x.eMax) x.jnSlice.length := by exact_mod_cast hc4
  unfold rocEmitChildReqCost
  dsimp only [brIn, jnIn]
  have hEx_out : LocalRowExtraction x.a_i x.n_i x.rN x.brOfLoc x.trEdges
      (localJoinEdgePairsOf x.wJoin x.eLocU x.eLocV x.jnSlice)
      numParts partOf partBranch padPorts req_i.row := hEx
  have hjn_spec : ∀ e_i : Fin req_i.row.graph.m,
      let p1 := (req_i.row.graph.edge e_i).1
      let p2 := (req_i.row.graph.edge e_i).2
      ∃ e ∈ x.jnSlice,
        let eid := x.wJoin.getD e 0
        let q1 := partOf.getD (x.eLocU.getD eid 0) x.n_i
        let q2 := partOf.getD (x.eLocV.getD eid 0) x.n_i
        ((q1 = p1 ∧ q2 = p2) ∨ (q1 = p2 ∧ q2 = p1)) ∧
        req_i.jnIds.getD e_i.1 x.numJn = x.jnIds.getD e x.numJn := ‹_›
  have hPost : ∃ numParts partOf partBranch padPorts,
      LocalRowExtraction x.a_i x.n_i x.rN x.brOfLoc x.trEdges
        (localJoinEdgePairsOf x.wJoin x.eLocU x.eLocV x.jnSlice)
        numParts partOf partBranch padPorts req_i.row ∧
      req_i.brIds.length = req_i.row.graph.n ∧
      (∀ idx < numParts, req_i.brIds.getD idx x.numBr = x.brIds.getD (partBranch.getD idx 0) x.numBr) ∧
      (∀ t < padPorts.length, req_i.brIds.getD (numParts + t) x.numBr = x.numBr) ∧
      req_i.jnIds.length = req_i.row.graph.m ∧
      (∀ e_i : Fin req_i.row.graph.m,
        let p1 := (req_i.row.graph.edge e_i).1
        let p2 := (req_i.row.graph.edge e_i).2
        ∃ e ∈ x.jnSlice,
          let eid := x.wJoin.getD e 0
          let q1 := partOf.getD (x.eLocU.getD eid 0) x.n_i
          let q2 := partOf.getD (x.eLocV.getD eid 0) x.n_i
          ((q1 = p1 ∧ q2 = p2) ∨ (q1 = p2 ∧ q2 = p1)) ∧
          req_i.jnIds.getD e_i.1 x.numJn = x.jnIds.getD e x.numJn) :=
    ⟨numParts, partOf, partBranch, padPorts, hEx_out, hbr_len_i, hbr_part, hbr_pad,
      ‹jnIds_i.length = R_i.graph.m›, hjn_spec⟩
  sep_step -- return endOut

/-! ## Section 5: `rocEmitOneChildTaskProg` -/

wram_def rocEmitOneChildTaskProg (fillBrP exTrP exJnP emitReqP : ℕ)
    (i, eMax, rN, numBr, scOffPtr, scValPtr, basePtr, chGPtrArr,
     trOffPtr, trValPtr, jnOffPtr, jnValPtr,
     gBrOfPtr, wJnPtr, eLocUPtr, eLocVPtr, brIdsData, jnIdsData,
     p2Scr, trLocPtr, jnLocPtr, taskOut) {
  scLo := mem[scOffPtr + i]
  scHi := mem[scOffPtr + i + 1]
  a_i := scHi - scLo
  base_i := mem[basePtr + i]
  hPtr := mem[chGPtrArr + i]
  n_i := mem[hPtr]
  trLo := mem[trOffPtr + i]
  trHi := mem[trOffPtr + i + 1]
  trLen := trHi - trLo
  jnLo := mem[jnOffPtr + i]
  jnHi := mem[jnOffPtr + i + 1]
  jnLen := jnHi - jnLo
  tmp := fillBrP(a_i, n_i, scValPtr + scLo, base_i, gBrOfPtr, p2Scr)
  tmp := exTrP(trLen, trValPtr + trLo, eLocUPtr, eLocVPtr, trLocPtr)
  tmp := exJnP(jnLen, jnValPtr + jnLo, wJnPtr, eLocUPtr, eLocVPtr, jnLocPtr)
  endOut := emitReqP(i, eMax, a_i, n_i, rN, numBr, trLen, trLocPtr, jnLen, jnLocPtr,
    jnValPtr + jnLo, wJnPtr, eLocUPtr, eLocVPtr, brIdsData, jnIdsData, p2Scr, taskOut)
  return endOut
}

structure RocEmitOneChildTaskInput where
  G : Graph
  d' : ℕ
  eMax : ℕ
  V : BagAssemblyView G d' eMax
  req : LiftReq
  numBr : ℕ
  numJn : ℕ
  W_J : RowWitness
  gBrOf : List ℕ
  usedList : List ℕ
  trFn : ℕ → List ℕ
  jnFn : ℕ → List ℕ
  ctxV : List (ℕ × ℕ)
  ctxE : List (ℕ × ℕ)
  ctxJ : List (ℕ × ℕ)
  i : ℕ
  scOffPtr : ℕ
  scValPtr : ℕ
  basePtr : ℕ
  chGPtrArr : ℕ
  chGPtrs : List ℕ
  trOffPtr : ℕ
  trValPtr : ℕ
  jnOffPtr : ℕ
  jnValPtr : ℕ
  gBrOfPtr : ℕ
  wJnPtr : ℕ
  eLocUPtr : ℕ
  eLocVPtr : ℕ
  brIdsData : ℕ
  jnIdsData : ℕ
  p2Scr : ℕ
  trLocPtr : ℕ
  jnLocPtr : ℕ
  taskOut : ℕ

def rocEmitOneChildTaskSpec (w : ℕ) : Spec RocEmitOneChildTaskInput where
  pre := fun x args =>
    let V := x.V
    let deg := V.chSeps.length
    let scF : ℕ → List ℕ := fun j => (V.chSeps.getD j []).map V.B.idxOf
    ⌜args = [x.i, x.eMax, x.req.row.graph.n, x.numBr,
        x.scOffPtr, x.scValPtr, x.basePtr, x.chGPtrArr,
        x.trOffPtr, x.trValPtr, x.jnOffPtr, x.jnValPtr,
        x.gBrOfPtr, x.wJnPtr, x.eLocUPtr, x.eLocVPtr, x.brIdsData, x.jnIdsData,
        x.p2Scr, x.trLocPtr, x.jnLocPtr, x.taskOut] ∧
      x.i < deg ∧
      x.chGPtrs.length = V.chGraphs.length ∧
      x.req.row.IsValid V.S.length ∧
      x.req.brIds.length = x.req.row.graph.n ∧
      x.req.jnIds.length = x.req.row.graph.m ∧
      x.W_J.IsValid V.J (V.S.map V.B.idxOf) x.req.row ∧
      RocBagScannedData V x.req x.numBr x.numJn x.W_J x.gBrOf x.usedList x.trFn x.jnFn x.ctxV x.ctxE x.ctxJ ∧
      start x.trFn deg ≤ V.J.m ∧
      start x.jnFn deg ≤ V.J.m ∧
      x.scOffPtr + (deg + 1) < 2 ^ w ∧
      x.scValPtr + start scF deg < 2 ^ w ∧
      x.basePtr + V.chBases.length < 2 ^ w ∧
      x.chGPtrArr + x.chGPtrs.length < 2 ^ w ∧
      (∀ j < V.chGraphs.length, x.chGPtrs.getD j 0 + (V.chGraphs.getD j ⟨0, []⟩).encode.length < 2 ^ w) ∧
      x.trOffPtr + (deg + 1) < 2 ^ w ∧
      x.trValPtr + start x.trFn deg < 2 ^ w ∧
      x.jnOffPtr + (deg + 1) < 2 ^ w ∧
      x.jnValPtr + start x.jnFn deg < 2 ^ w ∧
      x.gBrOfPtr + V.J.n < 2 ^ w ∧
      x.wJnPtr + (encList x.W_J.joinEdges).length < 2 ^ w ∧
      x.eLocUPtr + V.J.m < 2 ^ w ∧ x.eLocVPtr + V.J.m < 2 ^ w ∧
      x.brIdsData + x.req.brIds.length < 2 ^ w ∧
      x.jnIdsData + x.req.jnIds.length < 2 ^ w ∧
      x.p2Scr + rocPhase2ScrSize x.eMax < 2 ^ w ∧
      x.trLocPtr + 2 * V.J.m < 2 ^ w ∧
      x.jnLocPtr + 2 * V.J.m < 2 ^ w ∧
      x.taskOut + rocOneTaskCap x.eMax < 2 ^ w ∧
      x.eMax * x.eMax + 4 < 2 ^ w ∧ x.req.row.graph.n + 2 < 2 ^ w ∧
      V.J.n + 2 < 2 ^ w ∧ 2 * V.J.m + 4 < 2 ^ w ∧
      2 * (x.eMax * x.eMax) + 4 < 2 ^ w ∧ 2 * x.eMax + 4 < 2 ^ w ∧
      deg + 2 < 2 ^ w ∧ x.numBr < 2 ^ w⌝ *
    Assn.adj x.scOffPtr x.scValPtr deg scF *
    Assn.list x.basePtr V.chBases *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range V.chGraphs.length).map fun j =>
      Assn.list (x.chGPtrs.getD j 0) (V.chGraphs.getD j ⟨0, []⟩).encode).prod *
    Assn.adj x.trOffPtr x.trValPtr deg x.trFn *
    Assn.adj x.jnOffPtr x.jnValPtr deg x.jnFn *
    Assn.list x.gBrOfPtr x.gBrOf *
    Assn.list x.wJnPtr (encList x.W_J.joinEdges) *
    Assn.list x.eLocUPtr (rocBagELocUList V) *
    Assn.list x.eLocVPtr (rocBagELocVList V) *
    Assn.list x.brIdsData x.req.brIds *
    Assn.list x.jnIdsData x.req.jnIds *
    Assn.block x.p2Scr (rocPhase2ScrSize x.eMax) *
    Assn.block x.trLocPtr (2 * V.J.m) *
    Assn.block x.jnLocPtr (2 * V.J.m) *
    Assn.block x.taskOut (rocOneTaskCap x.eMax)
  post := fun x args endOut => ⨆ (req_i : LiftReq),
    let V := x.V
    let deg := V.chSeps.length
    let scF : ℕ → List ℕ := fun j => (V.chSeps.getD j []).map V.B.idxOf
    ⌜args = [x.i, x.eMax, x.req.row.graph.n, x.numBr,
        x.scOffPtr, x.scValPtr, x.basePtr, x.chGPtrArr,
        x.trOffPtr, x.trValPtr, x.jnOffPtr, x.jnValPtr,
        x.gBrOfPtr, x.wJnPtr, x.eLocUPtr, x.eLocVPtr, x.brIdsData, x.jnIdsData,
        x.p2Scr, x.trLocPtr, x.jnLocPtr, x.taskOut] ∧
      1 + req_i.encode.length ≤ rocOneTaskCap x.eMax ∧
      endOut = x.taskOut + 1 + req_i.encode.length ∧
      Nonempty (RocBagChildTaskSpec V x.req x.numBr x.numJn x.W_J x.gBrOf x.trFn x.jnFn x.i req_i)⌝ *
    Assn.adj x.scOffPtr x.scValPtr deg scF *
    Assn.list x.basePtr V.chBases *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range V.chGraphs.length).map fun j =>
      Assn.list (x.chGPtrs.getD j 0) (V.chGraphs.getD j ⟨0, []⟩).encode).prod *
    Assn.adj x.trOffPtr x.trValPtr deg x.trFn *
    Assn.adj x.jnOffPtr x.jnValPtr deg x.jnFn *
    Assn.list x.gBrOfPtr x.gBrOf *
    Assn.list x.wJnPtr (encList x.W_J.joinEdges) *
    Assn.list x.eLocUPtr (rocBagELocUList V) *
    Assn.list x.eLocVPtr (rocBagELocVList V) *
    Assn.list x.brIdsData x.req.brIds *
    Assn.list x.jnIdsData x.req.jnIds *
    Assn.block x.p2Scr (rocPhase2ScrSize x.eMax) *
    Assn.block x.trLocPtr (2 * V.J.m) *
    Assn.block x.jnLocPtr (2 * V.J.m) *
    Assn.list x.taskOut (x.i :: req_i.encode) *
    Assn.block (x.taskOut + 1 + req_i.encode.length) (rocOneTaskCap x.eMax - (1 + req_i.encode.length))

def rocEmitOneChildTaskCost (eMax trLen jnLen : ℕ) : ℕ :=
  fillBrOfLocCost eMax + extractLocalEdgePairsCost trLen + extractLocalJoinPairsCost jnLen +
  rocEmitChildReqCost eMax trLen jnLen + 150

private lemma start_slice_le {deg : ℕ} (F : ℕ → List ℕ) {i : ℕ} (hi : i < deg) :
    start F i + (F i).length ≤ start F deg := by
  have h1 : start F (i + 1) ≤ start F deg := start_mono F (by wr_omega)
  rwa [start_succ] at h1

private lemma rocBagELocU_getD {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)
    {eid : ℕ} (heid : eid < V.J.m) :
    (rocBagELocUList V).getD eid 0 = rocBagELocU V eid := by
  unfold rocBagELocUList
  rw [List.getD_eq_getElem _ _ (by simp [heid])]; simp

private lemma rocBagELocV_getD {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)
    {eid : ℕ} (heid : eid < V.J.m) :
    (rocBagELocVList V).getD eid 0 = rocBagELocV V eid := by
  unfold rocBagELocVList
  rw [List.getD_eq_getElem _ _ (by simp [heid])]; simp

set_option maxHeartbeats 1600000 in
theorem rocEmitOneChildTask_meets {w : ℕ} {prog : Program} {f fillBrP exTrP exJnP emitReqP : ℕ}
    (hp : prog.procs[f]? = some (rocEmitOneChildTaskProg fillBrP exTrP exJnP emitReqP))
    (hfillBr : Meets w prog fillBrP ((fillBrOfLocSpec w).withCost fun x _ => fillBrOfLocCost x.1))
    (hexTr : Meets w prog exTrP ((extractLocalEdgePairsSpec w).withCost fun x _ => extractLocalEdgePairsCost x.2.2.2.length))
    (hexJn : Meets w prog exJnP ((extractLocalJoinPairsSpec w).withCost fun x _ => extractLocalJoinPairsCost x.2.2.2.2.length))
    (hemitReq : Meets w prog emitReqP ((rocEmitChildReqSpec w).withCost fun x _ =>
      rocEmitChildReqCost x.eMax x.trEdges.length x.jnSlice.length)) :
    Meets w prog f ((rocEmitOneChildTaskSpec w).withCost fun x _ =>
      rocEmitOneChildTaskCost x.eMax (x.trFn x.i).length (x.jnFn x.i).length) := by
  sep_enter x with hi hchPtrLen hR hbrLen hjnLen hWJ hSc htrTot hjnTot hscOW hscVW hbaseW hchAW hchGW htrOW htrVW hjnOW hjnVW hgbW hwjW heuW hevW hbiW hjiW hscrW htrLocW hjnLocW htaskW hesqW hrNW hjnW h2jmW h2esqW h2eW hdegW hnbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set V := x.V
  wr_set deg := V.chSeps.length
  wr_set scF : ℕ → List ℕ := fun j => (V.chSeps.getD j []).map V.B.idxOf
  wr_set gA : ℕ → Assn := fun j => Assn.list (x.chGPtrs.getD j 0) (V.chGraphs.getD j ⟨0, []⟩).encode
  have hi_cg : x.i < V.chGraphs.length := V.hchLen.symm ▸ hi
  have hi_cb : x.i < V.chBases.length := V.hchBasesLen.symm ▸ hi
  have hi_cp : x.i < x.chGPtrs.length := hchPtrLen.symm ▸ hi_cg
  wr_set H := V.chGraphs.getD x.i ⟨0, []⟩
  wr_set sc := V.chSeps.getD x.i []
  have hH_prop : H.IsSimple ∧ sc.length ≤ H.n ∧ H.n ≤ x.eMax := by
    have := V.hchGraphs x.i hi_cg
    dsimp only [H, sc]; rwa [List.getD_eq_getElem _ _ hi_cg]
  have ha_le : sc.length ≤ H.n := hH_prop.2.1
  have hn_le : H.n ≤ x.eMax := hH_prop.2.2
  have hscF_len : (scF x.i).length = sc.length := by simp [scF, sc]
  have htr_sl := start_slice_le x.trFn hi
  have hjn_sl := start_slice_le x.jnFn hi
  have hsc_sl := start_slice_le scF hi
  -- Unfold `Assn.adj` and split CSR slices and `gA x.i`
  sep_apply (show Assn.adj x.scOffPtr x.scValPtr deg scF =
      Assn.list x.scOffPtr (offsets deg scF) * Assn.list x.scValPtr (targets deg scF) by rfl)
  sep_apply (show Assn.adj x.trOffPtr x.trValPtr deg x.trFn =
      Assn.list x.trOffPtr (offsets deg x.trFn) * Assn.list x.trValPtr (targets deg x.trFn) by rfl)
  sep_apply (show Assn.adj x.jnOffPtr x.jnValPtr deg x.jnFn =
      Assn.list x.jnOffPtr (offsets deg x.jnFn) * Assn.list x.jnValPtr (targets deg x.jnFn) by rfl)
  have hsc_tar_eq : Assn.list x.scValPtr (targets deg scF) =
      Assn.list x.scValPtr (targets x.i scF) *
      Assn.list (x.scValPtr + start scF x.i) (scF x.i) *
      Assn.list (x.scValPtr + start scF x.i + (scF x.i).length)
        (((List.range deg).drop (x.i + 1)).flatMap scF) := by
    rw [targets_split_piece deg scF hi, Assn.list_append, Assn.list_append, List.length_append, length_targets, ← Nat.add_assoc]
  have htr_tar_eq : Assn.list x.trValPtr (targets deg x.trFn) =
      Assn.list x.trValPtr (targets x.i x.trFn) *
      Assn.list (x.trValPtr + start x.trFn x.i) (x.trFn x.i) *
      Assn.list (x.trValPtr + start x.trFn x.i + (x.trFn x.i).length)
        (((List.range deg).drop (x.i + 1)).flatMap x.trFn) := by
    rw [targets_split_piece deg x.trFn hi, Assn.list_append, Assn.list_append, List.length_append, length_targets, ← Nat.add_assoc]
  have hjn_tar_eq : Assn.list x.jnValPtr (targets deg x.jnFn) =
      Assn.list x.jnValPtr (targets x.i x.jnFn) *
      Assn.list (x.jnValPtr + start x.jnFn x.i) (x.jnFn x.i) *
      Assn.list (x.jnValPtr + start x.jnFn x.i + (x.jnFn x.i).length)
        (((List.range deg).drop (x.i + 1)).flatMap x.jnFn) := by
    rw [targets_split_piece deg x.jnFn hi, Assn.list_append, Assn.list_append, List.length_append, length_targets, ← Nat.add_assoc]
  have hgA_split : ((List.range V.chGraphs.length).map gA).prod =
      (((List.range V.chGraphs.length).take x.i).map gA).prod *
      Assn.list (x.chGPtrs.getD x.i 0) H.encode *
      (((List.range V.chGraphs.length).drop (x.i + 1)).map gA).prod :=
    range_prod_split V.chGraphs.length gA hi_cg
  sep_apply hsc_tar_eq
  sep_apply htr_tar_eq
  sep_apply hjn_tar_eq
  sep_apply hgA_split
  -- Offset lookup facts
  have hscO_len : (offsets deg scF).length = deg + 1 := length_offsets deg scF
  have htrO_len : (offsets deg x.trFn).length = deg + 1 := length_offsets deg x.trFn
  have hjnO_len : (offsets deg x.jnFn).length = deg + 1 := length_offsets deg x.jnFn
  have hscLo_g : (offsets deg scF)[x.i]'(by wr_omega) = start scF x.i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD scF (by wr_omega)
  have hscHi_g : (offsets deg scF)[x.i + 1]'(by wr_omega) = start scF (x.i + 1) := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD scF (by wr_omega)
  have htrLo_g : (offsets deg x.trFn)[x.i]'(by wr_omega) = start x.trFn x.i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD x.trFn (by wr_omega)
  have htrHi_g : (offsets deg x.trFn)[x.i + 1]'(by wr_omega) = start x.trFn (x.i + 1) := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD x.trFn (by wr_omega)
  have hjnLo_g : (offsets deg x.jnFn)[x.i]'(by wr_omega) = start x.jnFn x.i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD x.jnFn (by wr_omega)
  have hjnHi_g : (offsets deg x.jnFn)[x.i + 1]'(by wr_omega) = start x.jnFn (x.i + 1) := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD x.jnFn (by wr_omega)
  have hbase_g : V.chBases[x.i]'hi_cb = V.chBases.getD x.i 0 := (List.getD_eq_getElem _ _ hi_cb).symm
  have hchP_g : x.chGPtrs[x.i]'hi_cp = x.chGPtrs.getD x.i 0 := (List.getD_eq_getElem _ _ hi_cp).symm
  have hH_n_g : H.encode[0]'(by simp [Graph.encode]) = H.n := by simp [Graph.encode]
  have hH_enc_pos : 0 < H.encode.length := by simp [Graph.encode]
  have hH_W : x.chGPtrs.getD x.i 0 + H.encode.length < 2 ^ w := hchGW x.i hi_cg
  -- Step through the 12 header loads
  sep_step -- scLo
  have hscLo_eq : scLo = start scF x.i := by rw [‹scLo = _›, hscLo_g]
  subst hscLo_eq
  sep_step -- scHi
  have hscHi_eq : scHi = start scF (x.i + 1) := by rw [‹scHi = _›, hscHi_g]
  subst hscHi_eq
  sep_step -- a_i
  have ha_eq : a_i = (scF x.i).length := by rw [‹a_i = _›, start_succ]; wr_omega
  subst ha_eq
  sep_step -- base_i
  have hbase_eq : base_i = V.chBases.getD x.i 0 := by rw [‹base_i = _›, hbase_g]
  subst hbase_eq
  sep_step -- hPtr
  have hhPtr_eq : hPtr = x.chGPtrs.getD x.i 0 := by rw [‹hPtr = _›, hchP_g]
  subst hhPtr_eq
  sep_step -- n_i
  have hn_eq : n_i = H.n := by rw [‹n_i = _›]; exact hH_n_g
  subst hn_eq
  sep_step -- trLo
  have htrLo_eq : trLo = start x.trFn x.i := by rw [‹trLo = _›, htrLo_g]
  subst htrLo_eq
  sep_step -- trHi
  have htrHi_eq : trHi = start x.trFn (x.i + 1) := by rw [‹trHi = _›, htrHi_g]
  subst htrHi_eq
  sep_step -- trLen
  have htrLen_eq : trLen = (x.trFn x.i).length := by rw [‹trLen = _›, start_succ]; wr_omega
  subst htrLen_eq
  sep_step -- jnLo
  have hjnLo_eq : jnLo = start x.jnFn x.i := by rw [‹jnLo = _›, hjnLo_g]
  subst hjnLo_eq
  sep_step -- jnHi
  have hjnHi_eq : jnHi = start x.jnFn (x.i + 1) := by rw [‹jnHi = _›, hjnHi_g]
  subst hjnHi_eq
  sep_step -- jnLen
  have hjnLen_eq : jnLen = (x.jnFn x.i).length := by rw [‹jnLen = _›, start_succ]; wr_omega
  subst hjnLen_eq
  -- Split `p2Scr`, `trLocPtr`, `jnLocPtr` blocks for the 3 prep calls
  sep_apply (show Assn.block x.p2Scr (rocPhase2ScrSize x.eMax) =
      Assn.block x.p2Scr H.n * Assn.block (x.p2Scr + H.n) (rocPhase2ScrSize x.eMax - H.n) by
    unfold rocPhase2ScrSize
    rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.block x.trLocPtr (2 * V.J.m) =
      Assn.block x.trLocPtr (2 * (x.trFn x.i).length) *
      Assn.block (x.trLocPtr + 2 * (x.trFn x.i).length) (2 * V.J.m - 2 * (x.trFn x.i).length) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.block x.jnLocPtr (2 * V.J.m) =
      Assn.block x.jnLocPtr (2 * (x.jnFn x.i).length) *
      Assn.block (x.jnLocPtr + 2 * (x.jnFn x.i).length) (2 * V.J.m - 2 * (x.jnFn x.i).length) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  -- Preconditions for `fillBrOfLocProg`
  have hgb_len : x.gBrOf.length = V.J.n := hSc.gBrOf_len
  have hscF_lt : ∀ p ∈ scF x.i, p < x.gBrOf.length := by
    intro p hp; rw [hgb_len]
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have hvB : v ∈ V.B := (V.hchSeps sc (by dsimp only [sc]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).2 v hv
    exact lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hvB) V.hJ_n
  have hpriv_le : V.chBases.getD x.i 0 + (H.n - (scF x.i).length) ≤ x.gBrOf.length := by
    rw [hgb_len, hscF_len, rocBagBaseAt_eq_chBases V hi_cg]
    have h1 := rocBagBaseAt_succ V x.i
    have h2 := rocBagBaseAt_mono V (show x.i + 1 ≤ V.chGraphs.length by wr_omega)
    rw [rocBagBaseAt_full] at h2
    have : rocBagChPriv V x.i = H.n - sc.length := rfl
    wr_omega
  have hp2_HnW : x.p2Scr + H.n < 2 ^ w := by unfold rocPhase2ScrSize at hscrW; wr_omega
  sep_step from (H.n, V.chBases.getD x.i 0, scF x.i, x.gBrOf) -- fillBrP
  -- Preconditions for `extractLocalEdgePairsProg` and `extractLocalJoinPairsProg`
  have heu_len : (rocBagELocUList V).length = V.J.m := by simp [rocBagELocUList]
  have hev_len : (rocBagELocVList V).length = V.J.m := by simp [rocBagELocVList]
  have htr_eids : ∀ eid ∈ x.trFn x.i, eid < V.J.m := fun eid heid => by
    obtain ⟨_, u, hu, hte⟩ := (hSc.trFn_spec x.i hi eid).mp heid
    exact ((hWJ.2.2.2.1 u hu).2.2.2.2.1 eid hte).1
  have hjn_ok : ∀ e ∈ x.jnFn x.i, e < x.W_J.joinEdges.length ∧ x.W_J.joinEdges.getD e 0 < V.J.m := fun e he => by
    obtain ⟨he_lt, _⟩ := (hSc.jnFn_spec x.i hi e).mp he
    exact ⟨by rw [hWJ.2.2.1]; exact he_lt, (hWJ.2.2.2.2.2 ⟨e, he_lt⟩).1⟩
  sep_step from (V.J.m, rocBagELocUList V, rocBagELocVList V, x.trFn x.i) -- exTrP
  sep_step from (V.J.m, x.W_J.joinEdges, rocBagELocUList V, rocBagELocVList V, x.jnFn x.i) -- exJnP
  -- Prepare `emitReqP` input and prove its pure preconditions
  wr_set brOfLoc := localBrOfList (scF x.i) x.gBrOf (V.chBases.getD x.i 0) H.n
  wr_set trEdges := localEdgePairsOf (rocBagELocUList V) (rocBagELocVList V) (x.trFn x.i)
  have hbr_eq_math : brOfLoc = (List.range H.n).map fun u => x.gBrOf.getD (rocBagRepEmb V ⟨x.i, hi⟩ u) x.req.row.graph.n := by
    refine List.ext_getElem (by simp [brOfLoc, localBrOfList]) fun u hu _ => ?_
    have hu_lt : u < H.n := by simpa [brOfLoc, localBrOfList] using hu
    simp only [brOfLoc, localBrOfList, List.getElem_map, List.getElem_range, hscF_len]
    dsimp only [rocBagRepEmb]
    by_cases hus : u < (V.chSeps.getD x.i []).length
    · have hus' : u < sc.length := hus
      simp only [hus, hus', ↓reduceIte]
      have hget : (scF x.i).getD u 0 = V.B.idxOf ((V.chSeps.getD x.i []).getD u 0) := by
        dsimp only [scF]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hus), List.getElem_map, List.getD_eq_getElem _ _ hus]
      rw [hget]
      have hlt_jn : V.B.idxOf ((V.chSeps.getD x.i []).getD u 0) < V.J.n := by
        have hvB := (V.hchSeps (V.chSeps.getD x.i []) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).2
          ((V.chSeps.getD x.i []).getD u 0) (by rw [List.getD_eq_getElem _ _ hus]; exact List.getElem_mem hus)
        exact lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hvB) V.hJ_n
      rw [List.getD_eq_getElem x.gBrOf 0 (by wr_omega), List.getD_eq_getElem x.gBrOf x.req.row.graph.n (by wr_omega)]
    · have hus' : ¬ u < sc.length := hus
      simp only [hus, hus', ↓reduceIte]
      have hlt_jn : V.chBases.getD x.i 0 + (u - (V.chSeps.getD x.i []).length) < V.J.n := by
        have hpl : V.chBases.getD x.i 0 + (H.n - sc.length) ≤ V.J.n := by rw [← hscF_len, ← hgb_len]; exact hpriv_le
        dsimp only [sc] at hpl; wr_omega
      rw [List.getD_eq_getElem x.gBrOf 0 (by wr_omega), List.getD_eq_getElem x.gBrOf x.req.row.graph.n (by wr_omega)]
  have htr_eq_math : trEdges = (x.trFn x.i).map fun eid => (rocBagELocU V eid, rocBagELocV V eid) := by
    unfold trEdges localEdgePairsOf
    apply List.map_congr_left
    intro eid heid
    have heid_lt := htr_eids eid heid
    rw [rocBagELocU_getD V heid_lt, rocBagELocV_getD V heid_lt]
  have hjn_eq_math : localJoinEdgePairsOf x.W_J.joinEdges (rocBagELocUList V) (rocBagELocVList V) (x.jnFn x.i) =
      (x.jnFn x.i).map fun e => (rocBagELocU V (x.W_J.joinEdges.getD e 0), rocBagELocV V (x.W_J.joinEdges.getD e 0)) := by
    unfold localJoinEdgePairsOf
    apply List.map_congr_left
    intro e he
    have heid_lt := (hjn_ok e he).2
    dsimp only
    rw [rocBagELocU_getD V heid_lt, rocBagELocV_getD V heid_lt]
  have hbr_len_ok : brOfLoc.length = H.n := by simp [brOfLoc, localBrOfList]
  have hbr_le_ok : ∀ u < H.n, brOfLoc.getD u x.req.row.graph.n ≤ x.req.row.graph.n := by
    intro u hu
    rw [hbr_eq_math, List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
    have hemb_lt : rocBagRepEmb V ⟨x.i, hi⟩ u < V.J.n := by
      dsimp only [rocBagRepEmb]
      split_ifs with hus
      · have hvB := (V.hchSeps sc (by dsimp only [sc]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).2
          (sc.getD u 0) (by rw [List.getD_eq_getElem _ _ hus]; exact List.getElem_mem hus)
        exact lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hvB) V.hJ_n
      · have hpl : V.chBases.getD x.i 0 + (H.n - sc.length) ≤ V.J.n := by rw [← hscF_len, ← hgb_len]; exact hpriv_le
        dsimp only [sc] at hpl; wr_omega
    exact (hSc.gBrOf_spec _ hemb_lt).2
  -- Helper: any edge `eid < V.J.m` with `rocBagESup V eid = x.i + 1` has `rocBagELocU/V V eid < H.n` and
  -- `V.J.edges.getD eid (0,0)` = `(rocBagRepEmb V ⟨x.i, hi⟩ (rocBagELocU V eid), rocBagRepEmb V ⟨x.i, hi⟩ (rocBagELocV V eid))`
  have hchild_edge_info : ∀ eid < V.J.m, rocBagESup V eid = x.i + 1 →
      rocBagELocU V eid < H.n ∧ rocBagELocV V eid < H.n ∧
      V.J.edges.getD eid (0, 0) = (rocBagRepEmb V ⟨x.i, hi⟩ (rocBagELocU V eid), rocBagRepEmb V ⟨x.i, hi⟩ (rocBagELocV V eid)) := by
    intro eid heid hsup
    have hge : V.ownedE.length ≤ eid := by
      by_contra hlt
      have h0 : rocBagESup V eid = 0 := rocBagESup_ctx V (by wr_omega)
      wr_omega
    obtain ⟨k, hk_cg, hk1, hk2⟩ := rocBag_exists_edge_interval V hge heid
    obtain ⟨hsup_k, hlu_k, hlv_k⟩ := rocBagESup_piece V hk_cg hk1 hk2
    have hki : k = x.i := by wr_omega
    subst hki
    have hloc_lt : eid - rocBagChEdgeOff V x.i < H.m := by
      have := rocBagChEdgeOff_succ V x.i; dsimp only [H] at *; wr_omega
    have hedge_H := hH_prop.1.1 _ (List.getElem_mem hloc_lt)
    rw [← List.getD_eq_getElem _ (0, 0) hloc_lt] at hedge_H
    have hJ_get : V.J.edges.getD eid (0, 0) =
        (rocBagRepEmb V ⟨x.i, hi⟩ (rocBagELocU V eid), rocBagRepEmb V ⟨x.i, hi⟩ (rocBagELocV V eid)) := by
      have hJ_get_raw := rocBag_J_edge_piece V hi_cg (t := eid - rocBagChEdgeOff V x.i) hloc_lt
      rw [Nat.add_sub_of_le hk1] at hJ_get_raw
      rw [hJ_get_raw, hlu_k, hlv_k]
    exact ⟨hlu_k ▸ hedge_H.1, hlv_k ▸ hedge_H.2, hJ_get⟩
  have htr_req_ok : ∀ e ∈ trEdges, e.1 < H.n ∧ e.2 < H.n ∧
      brOfLoc.getD e.1 x.req.row.graph.n < x.req.row.graph.n ∧
      brOfLoc.getD e.1 x.req.row.graph.n = brOfLoc.getD e.2 x.req.row.graph.n := by
    intro e he
    rw [htr_eq_math] at he
    obtain ⟨eid, heid_tr, rfl⟩ := List.mem_map.mp he
    obtain ⟨hsup, u, hu, hte⟩ := (hSc.trFn_spec x.i hi eid).mp heid_tr
    have heid_lt := htr_eids eid heid_tr
    obtain ⟨hlu_lt, hlv_lt, hJ_eq⟩ := hchild_edge_info eid heid_lt hsup
    have hends := (hWJ.2.2.2.1 u hu).2.2.2.2.1 eid hte
    rw [hJ_eq] at hends
    have hemb1_lt : rocBagRepEmb V ⟨x.i, hi⟩ (rocBagELocU V eid) < V.J.n :=
      (hWJ.2.2.2.1 u hu).2.1 _ hends.2.1
    have hemb2_lt : rocBagRepEmb V ⟨x.i, hi⟩ (rocBagELocV V eid) < V.J.n :=
      (hWJ.2.2.2.1 u hu).2.1 _ hends.2.2
    have hb1 : brOfLoc.getD (rocBagELocU V eid) x.req.row.graph.n = u := by
      rw [hbr_eq_math, List.getD_eq_getElem _ _ (by simp [hlu_lt]), List.getElem_map, List.getElem_range]
      exact ((hSc.gBrOf_spec _ hemb1_lt).1 u hu).mpr hends.2.1
    have hb2 : brOfLoc.getD (rocBagELocV V eid) x.req.row.graph.n = u := by
      rw [hbr_eq_math, List.getD_eq_getElem _ _ (by simp [hlv_lt]), List.getElem_map, List.getElem_range]
      exact ((hSc.gBrOf_spec _ hemb2_lt).1 u hu).mpr hends.2.2
    exact ⟨hlu_lt, hlv_lt, by rw [hb1]; exact hu, by rw [hb1, hb2]⟩
  have hjn_req_ok : ∀ e ∈ x.jnFn x.i,
      e < x.W_J.joinEdges.length ∧ x.W_J.joinEdges.getD e 0 < V.J.m ∧
      (rocBagELocUList V).getD (x.W_J.joinEdges.getD e 0) 0 < H.n ∧
      (rocBagELocVList V).getD (x.W_J.joinEdges.getD e 0) 0 < H.n := by
    intro e he
    obtain ⟨he_lt, hsup⟩ := (hSc.jnFn_spec x.i hi e).mp he
    obtain ⟨he_wlt, heid_lt⟩ := hjn_ok e he
    obtain ⟨hlu_lt, hlv_lt, _⟩ := hchild_edge_info _ heid_lt hsup
    exact ⟨he_wlt, heid_lt, by rw [rocBagELocU_getD V heid_lt]; exact hlu_lt,
      by rw [rocBagELocV_getD V heid_lt]; exact hlv_lt⟩
  let reqIn : RocEmitChildReqInput := {
    i := x.i, eMax := x.eMax, a_i := (scF x.i).length, n_i := H.n,
    rN := x.req.row.graph.n, jm := V.J.m, numBr := x.numBr, numJn := x.numJn,
    brOfLoc := brOfLoc, trEdges := trEdges, jnSlice := x.jnFn x.i,
    wJoin := x.W_J.joinEdges, eLocU := rocBagELocUList V, eLocV := rocBagELocVList V,
    brIds := x.req.brIds, jnIds := x.req.jnIds,
    trLocPtr := x.trLocPtr, jnLocPtr := x.jnLocPtr,
    jnSlicePtr := x.jnValPtr + start x.jnFn x.i, wJnPtr := x.wJnPtr,
    eLocUPtr := x.eLocUPtr, eLocVPtr := x.eLocVPtr,
    brIdsData := x.brIdsData, jnIdsData := x.jnIdsData,
    p2Scr := x.p2Scr, taskOut := x.taskOut
  }
  have htrE_len : trEdges.length = (x.trFn x.i).length := by simp [trEdges, localEdgePairsOf]
  have hji_wlen : x.req.jnIds.length = x.W_J.joinEdges.length := by rw [hjnLen, hWJ.2.2.1]
  have hreq_a_le : reqIn.a_i ≤ reqIn.n_i := by dsimp only [reqIn]; wr_omega
  have hreq_trLen : (x.trFn x.i).length = reqIn.trEdges.length := htrE_len.symm
  have hreq_trLocW : reqIn.trLocPtr + 2 * reqIn.trEdges.length < 2 ^ w := by dsimp only [reqIn]; wr_omega
  have hreq_jnLocW : reqIn.jnLocPtr + 2 * reqIn.jnSlice.length < 2 ^ w := by dsimp only [reqIn]; wr_omega
  have hreq_jnSlW : reqIn.jnSlicePtr + reqIn.jnSlice.length < 2 ^ w := by dsimp only [reqIn]; wr_omega
  have hreq_biW : reqIn.brIdsData + reqIn.rN < 2 ^ w := by dsimp only [reqIn]; wr_omega
  have hreq_2trW : 2 * reqIn.trEdges.length + 4 < 2 ^ w := by dsimp only [reqIn]; wr_omega
  have hreq_2jnW : 2 * reqIn.jnSlice.length + 4 < 2 ^ w := by dsimp only [reqIn]; wr_omega
  sep_step from reqIn -- endOut := emitReqP(...)
  -- Reassemble CSRs, `gA`, and `trLocPtr`/`jnLocPtr` blocks
  sep_apply hsc_tar_eq.symm
  sep_apply htr_tar_eq.symm
  sep_apply hjn_tar_eq.symm
  sep_apply hgA_split.symm
  sep_apply (show Assn.list x.scOffPtr (offsets deg scF) * Assn.list x.scValPtr (targets deg scF) =
      Assn.adj x.scOffPtr x.scValPtr deg scF by rfl)
  sep_apply (show Assn.list x.trOffPtr (offsets deg x.trFn) * Assn.list x.trValPtr (targets deg x.trFn) =
      Assn.adj x.trOffPtr x.trValPtr deg x.trFn by rfl)
  sep_apply (show Assn.list x.jnOffPtr (offsets deg x.jnFn) * Assn.list x.jnValPtr (targets deg x.jnFn) =
      Assn.adj x.jnOffPtr x.jnValPtr deg x.jnFn by rfl)
  sep_apply (Assn.list_le_block (a := x.trLocPtr) (by rw [pairFlat_length, htrE_len]))
  sep_apply (Assn.list_le_block (a := x.jnLocPtr) (by rw [pairFlat_length]; dsimp only [reqIn]; simp [localJoinEdgePairsOf]))
  sep_apply (show Assn.block x.trLocPtr (2 * (x.trFn x.i).length) *
      Assn.block (x.trLocPtr + 2 * (x.trFn x.i).length) (2 * V.J.m - 2 * (x.trFn x.i).length) =
      Assn.block x.trLocPtr (2 * V.J.m) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.block x.jnLocPtr (2 * (x.jnFn x.i).length) *
      Assn.block (x.jnLocPtr + 2 * (x.jnFn x.i).length) (2 * V.J.m - 2 * (x.jnFn x.i).length) =
      Assn.block x.jnLocPtr (2 * V.J.m) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  -- Package `RocBagChildTaskSpec`
  have hSpec : Nonempty (RocBagChildTaskSpec V x.req x.numBr x.numJn x.W_J x.gBrOf x.trFn x.jnFn x.i req_i) := by
    obtain ⟨numParts, partOf, partBranch, padPorts, hEx0, hbr_l, hbr_p, hbr_pad, hjn_l, hjn_s⟩ :=
      (‹∃ numParts partOf partBranch padPorts, _›)
    refine ⟨{
      hi := hi, numParts := numParts, partOf := partOf, partBranch := partBranch, padPorts := padPorts,
      hEx := by
        dsimp only [reqIn] at hEx0
        rw [hscF_len, hbr_eq_math, htr_eq_math, hjn_eq_math] at hEx0
        exact hEx0,
      hbrIds_len := hbr_l,
      hbrIds_part := hbr_p,
      hbrIds_pad := hbr_pad,
      hjnIds_len := hjn_l,
      hjnIds_spec := fun e_i => by
        dsimp only [reqIn] at hjn_s
        obtain ⟨e, he_jn, hmatch, hgeq⟩ := hjn_s e_i
        have heid_lt := (hjn_ok e he_jn).2
        rw [rocBagELocU_getD V heid_lt, rocBagELocV_getD V heid_lt] at hmatch
        exact ⟨e, he_jn, hmatch, hgeq⟩
    }⟩
  have hfb : fillBrOfLocCost H.n ≤ fillBrOfLocCost x.eMax := by unfold fillBrOfLocCost; wr_omega
  have hfbZ : (fillBrOfLocCost H.n : ℤ) ≤ fillBrOfLocCost x.eMax := by exact_mod_cast hfb
  unfold rocEmitOneChildTaskCost
  dsimp only [reqIn]
  rw [htrE_len]
  sep_step -- return endOut

/-! ## Section 6: `rocEmitAllChildTasksProg` -/

wram_def rocEmitAllChildTasksProg (emitOneP : ℕ)
    (usedCnt, usedListPtr, eMax, rN, numBr,
     scOffPtr, scValPtr, basePtr, chGPtrArr,
     trOffPtr, trValPtr, jnOffPtr, jnValPtr,
     gBrOfPtr, wJnPtr, eLocUPtr, eLocVPtr, brIdsData, jnIdsData,
     p2Scr, trLocPtr, jnLocPtr, tasksOut) {
  cur := tasksOut
  idx := 0
  while idx < usedCnt {
    i := mem[usedListPtr + idx]
    cur := emitOneP(i, eMax, rN, numBr, scOffPtr, scValPtr, basePtr, chGPtrArr,
      trOffPtr, trValPtr, jnOffPtr, jnValPtr,
      gBrOfPtr, wJnPtr, eLocUPtr, eLocVPtr, brIdsData, jnIdsData,
      p2Scr, trLocPtr, jnLocPtr, cur)
    idx := idx + 1
  }
  return cur
}

structure RocEmitAllChildTasksInput where
  G : Graph
  d' : ℕ
  eMax : ℕ
  V : BagAssemblyView G d' eMax
  req : LiftReq
  numBr : ℕ
  numJn : ℕ
  W_J : RowWitness
  gBrOf : List ℕ
  usedList : List ℕ
  trFn : ℕ → List ℕ
  jnFn : ℕ → List ℕ
  ctxV : List (ℕ × ℕ)
  ctxE : List (ℕ × ℕ)
  ctxJ : List (ℕ × ℕ)
  usedListPtr : ℕ
  scOffPtr : ℕ
  scValPtr : ℕ
  basePtr : ℕ
  chGPtrArr : ℕ
  chGPtrs : List ℕ
  trOffPtr : ℕ
  trValPtr : ℕ
  jnOffPtr : ℕ
  jnValPtr : ℕ
  gBrOfPtr : ℕ
  wJnPtr : ℕ
  eLocUPtr : ℕ
  eLocVPtr : ℕ
  brIdsData : ℕ
  jnIdsData : ℕ
  p2Scr : ℕ
  trLocPtr : ℕ
  jnLocPtr : ℕ
  tasksOut : ℕ

def rocEmitAllChildTasksSpec (w : ℕ) : Spec RocEmitAllChildTasksInput where
  pre := fun x args =>
    let V := x.V
    let deg := V.chSeps.length
    let scF : ℕ → List ℕ := fun j => (V.chSeps.getD j []).map V.B.idxOf
    ⌜args = [x.usedList.length, x.usedListPtr, x.eMax, x.req.row.graph.n, x.numBr,
        x.scOffPtr, x.scValPtr, x.basePtr, x.chGPtrArr,
        x.trOffPtr, x.trValPtr, x.jnOffPtr, x.jnValPtr,
        x.gBrOfPtr, x.wJnPtr, x.eLocUPtr, x.eLocVPtr, x.brIdsData, x.jnIdsData,
        x.p2Scr, x.trLocPtr, x.jnLocPtr, x.tasksOut] ∧
      x.chGPtrs.length = V.chGraphs.length ∧
      x.req.row.IsValid V.S.length ∧
      x.req.brIds.length = x.req.row.graph.n ∧
      x.req.jnIds.length = x.req.row.graph.m ∧
      x.W_J.IsValid V.J (V.S.map V.B.idxOf) x.req.row ∧
      RocBagScannedData V x.req x.numBr x.numJn x.W_J x.gBrOf x.usedList x.trFn x.jnFn x.ctxV x.ctxE x.ctxJ ∧
      start x.trFn deg ≤ V.J.m ∧
      start x.jnFn deg ≤ V.J.m ∧
      x.usedListPtr + x.usedList.length < 2 ^ w ∧
      x.scOffPtr + (deg + 1) < 2 ^ w ∧
      x.scValPtr + start scF deg < 2 ^ w ∧
      x.basePtr + V.chBases.length < 2 ^ w ∧
      x.chGPtrArr + x.chGPtrs.length < 2 ^ w ∧
      (∀ j < V.chGraphs.length, x.chGPtrs.getD j 0 + (V.chGraphs.getD j ⟨0, []⟩).encode.length < 2 ^ w) ∧
      x.trOffPtr + (deg + 1) < 2 ^ w ∧
      x.trValPtr + start x.trFn deg < 2 ^ w ∧
      x.jnOffPtr + (deg + 1) < 2 ^ w ∧
      x.jnValPtr + start x.jnFn deg < 2 ^ w ∧
      x.gBrOfPtr + V.J.n < 2 ^ w ∧
      x.wJnPtr + (encList x.W_J.joinEdges).length < 2 ^ w ∧
      x.eLocUPtr + V.J.m < 2 ^ w ∧ x.eLocVPtr + V.J.m < 2 ^ w ∧
      x.brIdsData + x.req.brIds.length < 2 ^ w ∧
      x.jnIdsData + x.req.jnIds.length < 2 ^ w ∧
      x.p2Scr + rocPhase2ScrSize x.eMax < 2 ^ w ∧
      x.trLocPtr + 2 * V.J.m < 2 ^ w ∧
      x.jnLocPtr + 2 * V.J.m < 2 ^ w ∧
      x.tasksOut + x.usedList.length * rocOneTaskCap x.eMax < 2 ^ w ∧
      x.eMax * x.eMax + 4 < 2 ^ w ∧ x.req.row.graph.n + 2 < 2 ^ w ∧
      V.J.n + 2 < 2 ^ w ∧ 2 * V.J.m + 4 < 2 ^ w ∧
      2 * (x.eMax * x.eMax) + 4 < 2 ^ w ∧ 2 * x.eMax + 4 < 2 ^ w ∧
      deg + 2 < 2 ^ w ∧ x.numBr < 2 ^ w⌝ *
    Assn.list x.usedListPtr x.usedList *
    Assn.adj x.scOffPtr x.scValPtr deg scF *
    Assn.list x.basePtr V.chBases *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range V.chGraphs.length).map fun j =>
      Assn.list (x.chGPtrs.getD j 0) (V.chGraphs.getD j ⟨0, []⟩).encode).prod *
    Assn.adj x.trOffPtr x.trValPtr deg x.trFn *
    Assn.adj x.jnOffPtr x.jnValPtr deg x.jnFn *
    Assn.list x.gBrOfPtr x.gBrOf *
    Assn.list x.wJnPtr (encList x.W_J.joinEdges) *
    Assn.list x.eLocUPtr (rocBagELocUList V) *
    Assn.list x.eLocVPtr (rocBagELocVList V) *
    Assn.list x.brIdsData x.req.brIds *
    Assn.list x.jnIdsData x.req.jnIds *
    Assn.block x.p2Scr (rocPhase2ScrSize x.eMax) *
    Assn.block x.trLocPtr (2 * V.J.m) *
    Assn.block x.jnLocPtr (2 * V.J.m) *
    Assn.block x.tasksOut (x.usedList.length * rocOneTaskCap x.eMax)
  post := fun x args endOut => ⨆ (tasks : List (ℕ × LiftReq)),
    let V := x.V
    let deg := V.chSeps.length
    let scF : ℕ → List ℕ := fun j => (V.chSeps.getD j []).map V.B.idxOf
    let encTasks := tasks.flatMap fun p => p.1 :: p.2.encode
    ⌜args = [x.usedList.length, x.usedListPtr, x.eMax, x.req.row.graph.n, x.numBr,
        x.scOffPtr, x.scValPtr, x.basePtr, x.chGPtrArr,
        x.trOffPtr, x.trValPtr, x.jnOffPtr, x.jnValPtr,
        x.gBrOfPtr, x.wJnPtr, x.eLocUPtr, x.eLocVPtr, x.brIdsData, x.jnIdsData,
        x.p2Scr, x.trLocPtr, x.jnLocPtr, x.tasksOut] ∧
      encTasks.length ≤ x.usedList.length * rocOneTaskCap x.eMax ∧
      endOut = x.tasksOut + encTasks.length ∧
      tasks.map Prod.fst = x.usedList ∧
      ∀ p ∈ tasks, Nonempty (RocBagChildTaskSpec V x.req x.numBr x.numJn x.W_J x.gBrOf x.trFn x.jnFn p.1 p.2)⌝ *
    Assn.list x.usedListPtr x.usedList *
    Assn.adj x.scOffPtr x.scValPtr deg scF *
    Assn.list x.basePtr V.chBases *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range V.chGraphs.length).map fun j =>
      Assn.list (x.chGPtrs.getD j 0) (V.chGraphs.getD j ⟨0, []⟩).encode).prod *
    Assn.adj x.trOffPtr x.trValPtr deg x.trFn *
    Assn.adj x.jnOffPtr x.jnValPtr deg x.jnFn *
    Assn.list x.gBrOfPtr x.gBrOf *
    Assn.list x.wJnPtr (encList x.W_J.joinEdges) *
    Assn.list x.eLocUPtr (rocBagELocUList V) *
    Assn.list x.eLocVPtr (rocBagELocVList V) *
    Assn.list x.brIdsData x.req.brIds *
    Assn.list x.jnIdsData x.req.jnIds *
    Assn.block x.p2Scr (rocPhase2ScrSize x.eMax) *
    Assn.block x.trLocPtr (2 * V.J.m) *
    Assn.block x.jnLocPtr (2 * V.J.m) *
    Assn.list x.tasksOut encTasks *
    Assn.block (x.tasksOut + encTasks.length) (x.usedList.length * rocOneTaskCap x.eMax - encTasks.length)

/-- Per-child base cost (when `trLen = jnLen = 0`) plus linear coefficients for `trLen` and `jnLen`. -/
def rocChildPerBaseCost (eMax : ℕ) : ℕ :=
  rocEmitOneChildTaskCost eMax 0 0 + 50

def rocChildPerTrCost : ℕ := 150
def rocChildPerJnCost (eMax : ℕ) : ℕ := 75 * (eMax * eMax) + 250

def rocEmitAllChildTasksCost (eMax usedLen trSum jnSum : ℕ) : ℕ :=
  usedLen * rocChildPerBaseCost eMax + trSum * rocChildPerTrCost + jnSum * rocChildPerJnCost eMax + 80

private lemma rocEmitOneChildTaskCost_le_decomp (eMax trLen jnLen : ℕ) :
    rocEmitOneChildTaskCost eMax trLen jnLen + 50 ≤
      rocChildPerBaseCost eMax + trLen * rocChildPerTrCost + jnLen * rocChildPerJnCost eMax := by
  unfold rocChildPerBaseCost rocChildPerTrCost rocChildPerJnCost
    rocEmitOneChildTaskCost rocEmitChildReqCost extractLocalRowDecompCost
    extractLocalEdgePairsCost extractLocalJoinPairsCost
    rocEmitChildJnIdsCost rocFindOneJnIdCost
  have h1 : eMax * eMax * (75 * jnLen + 50 + 55) =
      eMax * eMax * (50 + 55) + jnLen * (75 * (eMax * eMax)) := by ring
  have h2 : jnLen * (75 * (eMax * eMax) + 250) = jnLen * (75 * (eMax * eMax)) + jnLen * 250 := by ring
  wr_omega

set_option maxHeartbeats 800000 in
theorem rocEmitAllChildTasks_meets {w : ℕ} {prog : Program} {f emitOneP : ℕ}
    (hp : prog.procs[f]? = some (rocEmitAllChildTasksProg emitOneP))
    (hone : Meets w prog emitOneP ((rocEmitOneChildTaskSpec w).withCost fun x _ =>
      rocEmitOneChildTaskCost x.eMax (x.trFn x.i).length (x.jnFn x.i).length)) :
    Meets w prog f ((rocEmitAllChildTasksSpec w).withCost fun x _ =>
      rocEmitAllChildTasksCost x.eMax x.usedList.length
        (x.usedList.map fun i => (x.trFn i).length).sum
        (x.usedList.map fun i => (x.jnFn i).length).sum) := by
  sep_enter x with hchPtrLen hR hbrLen hjnLen hWJ hSc htrTot hjnTot hulW hscOW hscVW hbaseW hchAW hchGW htrOW htrVW hjnOW hjnVW hgbW hwjW heuW hevW hbiW hjiW hscrW htrLocW hjnLocW htasksW hesqW hrNW hjnW h2jmW h2esqW h2eW hdegW hnbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set V := x.V
  wr_set deg := V.chSeps.length
  wr_set scF : ℕ → List ℕ := fun j => (V.chSeps.getD j []).map V.B.idxOf
  wr_set totCap := x.usedList.length * rocOneTaskCap x.eMax
  have hul_le_deg : x.usedList.length ≤ deg := by
    have hsub : x.usedList.toFinset ⊆ Finset.range deg := fun i hi =>
      Finset.mem_range.mpr (hSc.used_lt i (List.mem_toFinset.mp hi))
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hSc.used_nd, Finset.card_range] at hc
  sep_step -- cur := tasksOut
  sep_step -- idx := 0
  sep_apply (show Assn.block x.tasksOut totCap =
      Assn.list x.tasksOut ([] : List ℕ) * Assn.block (x.tasksOut + 0) (totCap - 0) by simp)
  sep_while
    (fun (st : ℕ × ℕ × List (ℕ × LiftReq)) =>
      let idx := st.1; let i_ := st.2.1; let tasks := st.2.2
      let enc := tasks.flatMap fun p => p.1 :: p.2.encode
      let remTr := ((x.usedList.drop idx).map fun j => (x.trFn j).length).sum
      let remJn := ((x.usedList.drop idx).map fun j => (x.jnFn j).length).sum
      ⟨[x.usedList.length, x.usedListPtr, x.eMax, x.req.row.graph.n, x.numBr,
        x.scOffPtr, x.scValPtr, x.basePtr, x.chGPtrArr,
        x.trOffPtr, x.trValPtr, x.jnOffPtr, x.jnValPtr,
        x.gBrOfPtr, x.wJnPtr, x.eLocUPtr, x.eLocVPtr, x.brIdsData, x.jnIdsData,
        x.p2Scr, x.trLocPtr, x.jnLocPtr, x.tasksOut,
        x.tasksOut + enc.length, idx, i_],
       idx ≤ x.usedList.length ∧
         enc.length ≤ idx * rocOneTaskCap x.eMax ∧
         tasks.map Prod.fst = x.usedList.take idx ∧
         (∀ p ∈ tasks, Nonempty (RocBagChildTaskSpec V x.req x.numBr x.numJn x.W_J x.gBrOf x.trFn x.jnFn p.1 p.2)),
       (x.usedList.length - idx) * rocChildPerBaseCost x.eMax +
         remTr * rocChildPerTrCost + remJn * rocChildPerJnCost x.eMax + 30,
       [Assn.list x.usedListPtr x.usedList,
        Assn.adj x.scOffPtr x.scValPtr deg scF,
        Assn.list x.basePtr V.chBases,
        Assn.list x.chGPtrArr x.chGPtrs,
        ((List.range V.chGraphs.length).map fun j =>
          Assn.list (x.chGPtrs.getD j 0) (V.chGraphs.getD j ⟨0, []⟩).encode).prod,
        Assn.adj x.trOffPtr x.trValPtr deg x.trFn,
        Assn.adj x.jnOffPtr x.jnValPtr deg x.jnFn,
        Assn.list x.gBrOfPtr x.gBrOf,
        Assn.list x.wJnPtr (encList x.W_J.joinEdges),
        Assn.list x.eLocUPtr (rocBagELocUList V),
        Assn.list x.eLocVPtr (rocBagELocVList V),
        Assn.list x.brIdsData x.req.brIds,
        Assn.list x.jnIdsData x.req.jnIds,
        Assn.block x.p2Scr (rocPhase2ScrSize x.eMax),
        Assn.block x.trLocPtr (2 * V.J.m),
        Assn.block x.jnLocPtr (2 * V.J.m),
        Assn.list x.tasksOut enc,
        Assn.block (x.tasksOut + enc.length) (totCap - enc.length)]⟩)
    (fun st => x.usedList.length - st.1)
    from (0, 0, [])
    with ⟨idx, i_, tasks⟩
  · have hidx : idx < x.usedList.length := by wr_omega
    wr_set enc := tasks.flatMap fun p => p.1 :: p.2.encode
    wr_set ci := x.usedList[idx]'hidx
    have hci_lt : ci < deg := hSc.used_lt ci (List.getElem_mem hidx)
    have hcap_room : enc.length + rocOneTaskCap x.eMax ≤ totCap := by
      have h1 : (idx + 1) * rocOneTaskCap x.eMax ≤ x.usedList.length * rocOneTaskCap x.eMax :=
        Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (idx + 1) * rocOneTaskCap x.eMax = idx * rocOneTaskCap x.eMax + rocOneTaskCap x.eMax := by ring
      wr_omega
    sep_step -- i := mem[usedListPtr + idx]
    have hi_eq : i = ci := ‹i = _›
    subst hi_eq
    sep_apply (show Assn.block (x.tasksOut + enc.length) (totCap - enc.length) =
        Assn.block (x.tasksOut + enc.length) (rocOneTaskCap x.eMax) *
        Assn.block (x.tasksOut + enc.length + rocOneTaskCap x.eMax)
          (totCap - enc.length - rocOneTaskCap x.eMax) by
      conv_lhs => rw [show totCap - enc.length = rocOneTaskCap x.eMax + (totCap - enc.length - rocOneTaskCap x.eMax) by wr_omega,
        Assn.block_add])
    let oneIn : RocEmitOneChildTaskInput := {
      G := x.G, d' := x.d', eMax := x.eMax, V := x.V, req := x.req,
      numBr := x.numBr, numJn := x.numJn, W_J := x.W_J, gBrOf := x.gBrOf,
      usedList := x.usedList, trFn := x.trFn, jnFn := x.jnFn,
      ctxV := x.ctxV, ctxE := x.ctxE, ctxJ := x.ctxJ, i := ci,
      scOffPtr := x.scOffPtr, scValPtr := x.scValPtr, basePtr := x.basePtr,
      chGPtrArr := x.chGPtrArr, chGPtrs := x.chGPtrs,
      trOffPtr := x.trOffPtr, trValPtr := x.trValPtr, jnOffPtr := x.jnOffPtr, jnValPtr := x.jnValPtr,
      gBrOfPtr := x.gBrOfPtr, wJnPtr := x.wJnPtr, eLocUPtr := x.eLocUPtr, eLocVPtr := x.eLocVPtr,
      brIdsData := x.brIdsData, jnIdsData := x.jnIdsData,
      p2Scr := x.p2Scr, trLocPtr := x.trLocPtr, jnLocPtr := x.jnLocPtr,
      taskOut := x.tasksOut + enc.length
    }
    have htask_W : x.tasksOut + enc.length + rocOneTaskCap x.eMax < 2 ^ w := by wr_omega
    sep_step from oneIn -- cur := emitOneP(...)
    wr_set enc' := (tasks ++ [(ci, req_i)]).flatMap fun p => p.1 :: p.2.encode
    have henc'_eq : enc' = enc ++ (ci :: req_i.encode) := by
      simp [enc', enc, List.flatMap_append]
    have henc'_len : enc'.length = enc.length + (1 + req_i.encode.length) := by
      rw [henc'_eq, List.length_append, List.length_cons]; wr_omega
    have hcur_eq : cur = x.tasksOut + enc'.length := by dsimp only [oneIn] at *; wr_omega
    sep_apply (show Assn.list x.tasksOut enc * Assn.list (x.tasksOut + enc.length) (ci :: req_i.encode) =
        Assn.list x.tasksOut enc' by
      rw [henc'_eq, Assn.list_append])
    sep_apply (show Assn.block (x.tasksOut + enc.length + 1 + req_i.encode.length)
          (rocOneTaskCap x.eMax - (1 + req_i.encode.length)) *
        Assn.block (x.tasksOut + enc.length + rocOneTaskCap x.eMax)
          (totCap - enc.length - rocOneTaskCap x.eMax) =
        Assn.block (x.tasksOut + enc'.length) (totCap - enc'.length) by
      have h1 : 1 + req_i.encode.length ≤ rocOneTaskCap x.eMax := ‹_›
      conv_lhs =>
        rw [show x.tasksOut + enc.length + rocOneTaskCap x.eMax =
            (x.tasksOut + enc.length + 1 + req_i.encode.length) +
            (rocOneTaskCap x.eMax - (1 + req_i.encode.length)) by wr_omega,
          ← Assn.block_add]
      rw [show x.tasksOut + enc.length + 1 + req_i.encode.length = x.tasksOut + enc'.length by wr_omega]
      congr 1; wr_omega)
    have h1 : 1 + req_i.encode.length ≤ rocOneTaskCap x.eMax := ‹_›
    have hle_next : enc'.length ≤ (idx + 1) * rocOneTaskCap x.eMax := by
      have : (idx + 1) * rocOneTaskCap x.eMax = idx * rocOneTaskCap x.eMax + rocOneTaskCap x.eMax := by ring
      wr_omega
    have hfst_next : (tasks ++ [(ci, req_i)]).map Prod.fst = x.usedList.take (idx + 1) := by
      rw [List.map_append, List.map_singleton, hinv_2, List.take_succ_eq_append_getElem hidx]
    have hsp_next : ∀ p ∈ tasks ++ [(ci, req_i)],
        Nonempty (RocBagChildTaskSpec V x.req x.numBr x.numJn x.W_J x.gBrOf x.trFn x.jnFn p.1 p.2) := by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hinv_3 p h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ‹Nonempty _›
    have hdrop_eq : x.usedList.drop idx = ci :: x.usedList.drop (idx + 1) :=
      List.drop_eq_getElem_cons hidx
    have hremTr : ((x.usedList.drop idx).map fun j => (x.trFn j).length).sum =
        (x.trFn ci).length + ((x.usedList.drop (idx + 1)).map fun j => (x.trFn j).length).sum := by
      rw [hdrop_eq, List.map_cons, List.sum_cons]
    have hremJn : ((x.usedList.drop idx).map fun j => (x.jnFn j).length).sum =
        (x.jnFn ci).length + ((x.usedList.drop (idx + 1)).map fun j => (x.jnFn j).length).sum := by
      rw [hdrop_eq, List.map_cons, List.sum_cons]
    have hstep_cost := rocEmitOneChildTaskCost_le_decomp x.eMax (x.trFn ci).length (x.jnFn ci).length
    have hstepZ : (rocEmitOneChildTaskCost x.eMax (x.trFn ci).length (x.jnFn ci).length : ℤ) + 50 ≤
        rocChildPerBaseCost x.eMax + (x.trFn ci).length * 150 +
        (x.jnFn ci).length * rocChildPerJnCost x.eMax := by
      unfold rocChildPerTrCost at hstep_cost; exact_mod_cast hstep_cost
    have hmulB : ((x.usedList.length : ℤ) - (idx : ℤ)) * (rocChildPerBaseCost x.eMax : ℤ) =
        rocChildPerBaseCost x.eMax + ((x.usedList.length : ℤ) - ((idx + 1 : ℕ) : ℤ)) * rocChildPerBaseCost x.eMax := by
      push_cast; ring
    have hmulTr : (((x.usedList.drop idx).map fun j => (x.trFn j).length).sum : ℤ) * 150 =
        (x.trFn ci).length * 150 +
        (((x.usedList.drop (idx + 1)).map fun j => (x.trFn j).length).sum : ℤ) * 150 := by
      rw [hremTr]; push_cast; ring
    have hmulJn : (((x.usedList.drop idx).map fun j => (x.jnFn j).length).sum : ℤ) * (rocChildPerJnCost x.eMax : ℤ) =
        (x.jnFn ci).length * rocChildPerJnCost x.eMax +
        (((x.usedList.drop (idx + 1)).map fun j => (x.jnFn j).length).sum : ℤ) * rocChildPerJnCost x.eMax := by
      rw [hremJn]; push_cast; ring
    dsimp only [oneIn]
    sep_step -- idx := idx + 1
    all_goals
      try (dsimp only [enc'] at hcur_eq; exact hcur_eq)
      try exact hfst_next
      try exact hsp_next
      try (unfold rocChildPerTrCost; wr_omega)
      try wr_omega
      try sep_entail
  · have hidx_eq : idx = x.usedList.length := by wr_omega
    subst hidx_eq
    have hfst_full : tasks.map Prod.fst = x.usedList := by simpa using hinv_2
    sep_step -- return cur
    all_goals
      try exact hfst_full
      try exact hinv_3
      try (simp only [sub_self, zero_mul, List.drop_length, List.map_nil, List.sum_nil,
            Nat.cast_zero, zero_add]; wr_omega)
      try wr_omega
      try sep_entail
  all_goals
    try (unfold rocEmitAllChildTasksCost rocChildPerTrCost; simp only [List.drop_zero, Nat.cast_zero, sub_zero]
         rw [mul_comm]; exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by push_cast; wr_omega)))
    try simp

end MinorDecomp
