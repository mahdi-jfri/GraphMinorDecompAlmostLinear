module

public import MinorDecomp.Folio.LiftAlgoMath
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Witness-Scanning & Bucketing Helpers for Algorithmic Lifting (`LiftAlgoParts`, Lemma 14.2)

Implements and verifies the linear-time scanning and pair-collection procedures for
**Lemma 14.2 (Replacement along an attachment set)** (Section 14):

1. `markUsedProg`: deduplicated piece marking (`usedMark`, `usedList`, `usedCnt`).
2. `pushPairProg`: appends `(k, v)` to a flat `edgeCells` pair buffer with counter cell.
3. `pushVertPairProg`: deduplicated `(u, ov)` branch-vertex pair append using `seenV`.
4. `scanOneBranchVertsProg` / `scanAllBranchVertsProg`: scans `W_J.branches`, fills `gBrOf`,
   collects context vertices `(u, uList[v])` into `bPairs`, and marks private-vertex piece owners.
5. `scanOneBranchTreesProg` / `scanAllBranchTreesProg`: scans `W_J.branchTrees`, collects
   context tree edges `(u, eOrig[eid])` into `ePairs`, marks piece suppliers, and collects
   `(i, eid)` into `trPairs`.
6. `scanJoinEdgesProg`: scans `W_J.joinEdges`, writes `eOrig[eid]` into `liftedJoin[j]` for
   context-supplied joins, marks piece suppliers, and collects `(i, j)` into `jnPairs`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Pure list/pair helpers -/

private lemma edgeCells_append_one (ps : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    edgeCells (ps ++ [p]) = edgeCells ps ++ [p.1, p.2] := by
  simp [edgeCells, List.flatMap_append]

private lemma list_getD_set_ite {l : List ℕ} {i j x : ℕ} (hi : i < l.length) :
    (l.set i x).getD j 0 = if i = j then x else l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_set]
  · have hne : i ≠ j := by wr_omega
    simp only [hne, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-! ## Section 1: `markUsedProg` (deduplicated used-piece marking) -/

/-- Valid state of `(uMark, uList)` over `c` pieces: `uMark` is the indicator of `uList`,
`uList` is nodup with entries `< c`. -/
def UsedStateValid (c : ℕ) (uMark uList : List ℕ) : Prop :=
  uMark.length = c ∧
  uList.Nodup ∧
  (∀ k ∈ uList, k < c) ∧
  (∀ k < c, uMark.getD k 0 = if k ∈ uList then 1 else 0)

theorem usedStateValid_len_le {c : ℕ} {uMark uList : List ℕ} (h : UsedStateValid c uMark uList) :
    uList.length ≤ c := by
  have hsub : uList.toFinset ⊆ Finset.range c := fun k hk =>
    Finset.mem_range.mpr (h.2.2.1 k (List.mem_toFinset.mp hk))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.2.1, Finset.card_range] at hc
  exact hc

/-- Pure step of `markUsedProg`. -/
def markUsedStep (i : ℕ) (uMark uList : List ℕ) : List ℕ × List ℕ :=
  if uMark.getD i 0 == 0 then (uMark.set i 1, uList ++ [i]) else (uMark, uList)

theorem markUsedStep_valid {c i : ℕ} {uMark uList : List ℕ}
    (hv : UsedStateValid c uMark uList) (hi : i < c) :
    UsedStateValid c (markUsedStep i uMark uList).1 (markUsedStep i uMark uList).2 ∧
    (∀ k, k ∈ (markUsedStep i uMark uList).2 ↔ k = i ∨ k ∈ uList) := by
  unfold markUsedStep
  have hmi := hv.2.2.2 i hi
  by_cases hmem : i ∈ uList
  · have hm1 : uMark.getD i 0 = 1 := by simpa [hmem] using hmi
    simp only [hm1, beq_iff_eq, one_ne_zero, ↓reduceIte]
    exact ⟨hv, fun k => ⟨Or.inr, fun h => h.elim (fun h => h ▸ hmem) id⟩⟩
  · have hm0 : uMark.getD i 0 = 0 := by simpa [hmem] using hmi
    simp only [hm0, beq_self_eq_true, ↓reduceIte]
    refine ⟨⟨by simp [hv.1], List.nodup_append.mpr ⟨hv.2.1, List.nodup_singleton i, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hmem (h ▸ ha)⟩,
      fun k hk => by rcases List.mem_append.mp hk with h1 | h2
                     · exact hv.2.2.1 k h1
                     · simp at h2; wr_omega,
      fun k hk => by
        have hlen := hv.1
        rw [list_getD_set_ite (by wr_omega)]
        by_cases hki : i = k
        · subst hki; simp
        · simp only [hki, ↓reduceIte, List.mem_append, List.mem_singleton]
          have hne' : k ≠ i := Ne.symm hki
          simpa [hne'] using hv.2.2.2 k hk⟩,
      fun k => by simp only [List.mem_append, List.mem_singleton]; tauto⟩

wram_def markUsedProg (i, usedMarkPtr, usedListPtr, cntCell) {
  m := mem[usedMarkPtr + i]
  if m == 0 {
    mem[usedMarkPtr + i] := 1
    cnt := mem[cntCell]
    mem[usedListPtr + cnt] := i
    mem[cntCell] := cnt + 1
  } else {
    skip
  }
  return 0
}

def markUsedSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (c, i, uMark, uList) args =>
    ⨆ (usedMarkPtr : ℕ) (usedListPtr : ℕ) (cntCell : ℕ),
    ⌜args = [i, usedMarkPtr, usedListPtr, cntCell] ∧
      i < c ∧ UsedStateValid c uMark uList ∧
      usedMarkPtr + c < 2 ^ w ∧ usedListPtr + c < 2 ^ w ∧
      cntCell + 1 < 2 ^ w ∧ c + 2 < 2 ^ w⌝ *
    Assn.list usedMarkPtr uMark *
    Assn.list usedListPtr uList *
    Assn.block (usedListPtr + uList.length) (c - uList.length) *
    (cntCell ↦ uList.length)
  post := fun (c, i, uMark, uList) args res =>
    ⨆ (usedMarkPtr : ℕ) (usedListPtr : ℕ) (cntCell : ℕ),
    let st := markUsedStep i uMark uList
    ⌜args = [i, usedMarkPtr, usedListPtr, cntCell] ∧ res = 0⌝ *
    Assn.list usedMarkPtr st.1 *
    Assn.list usedListPtr st.2 *
    Assn.block (usedListPtr + st.2.length) (c - st.2.length) *
    (cntCell ↦ st.2.length)

def markUsedCost : ℕ := 60

theorem markUsed_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some markUsedProg) :
    Meets w prog f ((markUsedSpec w).withCost fun _ _ => markUsedCost) := by
  sep_enter ⟨c, i, uMark, uList⟩ with hi hv humW hulW hcW hc2W
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hum_len : uMark.length = c := hv.1
  have hlen_le : uList.length ≤ c := usedStateValid_len_le hv
  have hmi_eq : uMark[i]'(by rw [hv.1]; exact hi) = uMark.getD i 0 :=
    (List.getD_eq_getElem _ _ (by rw [hv.1]; exact hi)).symm
  sep_step -- m := mem[usedMarkPtr + i]
  sep_step -- if m == 0
  · have hm0 : uMark.getD i 0 = 0 := by rw [← hmi_eq]; exact ‹_›
    have hnotmem : i ∉ uList := by
      intro hmem; have h1 := hv.2.2.2 i hi; simp only [hmem, ↓reduceIte] at h1; wr_omega
    have hlt_c : uList.length < c := by
      have hsub : insert i uList.toFinset ⊆ Finset.range c := by
        intro k hk; rcases Finset.mem_insert.mp hk with rfl | h
        · exact Finset.mem_range.mpr hi
        · exact Finset.mem_range.mpr (hv.2.2.1 k (List.mem_toFinset.mp h))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simpa using hnotmem),
        List.toFinset_card_of_nodup hv.2.1, Finset.card_range] at hc
      wr_omega
    sep_step; sep_step -- mem[usedMarkPtr + i] := 1
    sep_step; sep_step -- cnt := mem[cntCell]
    sep_apply (show Assn.block (usedListPtr + uList.length) (c - uList.length) =
        Assn.block (usedListPtr + uList.length) 1 *
        Assn.block (usedListPtr + uList.length + 1) (c - uList.length - 1) by
      rw [← Assn.block_add]; congr 1; wr_omega)
    refine se_unpack_block
      (pre := [Assn.list usedMarkPtr (uMark.set i 1), Assn.list usedListPtr uList])
      (post := [Assn.block (usedListPtr + uList.length + 1) (c - uList.length - 1), cntCell ↦ uList.length])
      fun cell0 hcell0 => ?_
    sep_step; sep_step -- mem[usedListPtr + cnt] := i
    sep_apply (show Assn.list usedListPtr uList * Assn.list (usedListPtr + uList.length) (cell0.set 0 i) =
        Assn.list usedListPtr (uList ++ [i]) by
      have hc : cell0.set 0 i = [i] := by
        cases cell0 with | nil => simp at hcell0 | cons _ t => cases t with | nil => simp | cons _ _ => simp at hcell0
      rw [hc, ← Assn.list_append])
    sep_step -- mem[cntCell] := cnt + 1
    sep_step -- return 0
    all_goals
      simp only [markUsedStep, hm0, beq_self_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
      try (unfold markUsedCost; sep_entail)
  · have hmne : uMark.getD i 0 ≠ 0 := by rw [← hmi_eq]; exact ‹_›
    sep_step -- skip
    sep_step -- return 0
    all_goals
      simp only [markUsedStep, beq_iff_eq, hmne, ↓reduceIte]
      try (unfold markUsedCost; sep_entail)

/-! ## Section 2: `pushPairProg` and `pushVertPairProg` -/

wram_def pushPairProg (k, v, pairsPtr, lenCell) {
  n := mem[lenCell]
  mem[pairsPtr + n + n] := k
  mem[pairsPtr + n + n + 1] := v
  mem[lenCell] := n + 1
  return 0
}

def pushPairSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List (ℕ × ℕ)) where
  pre := fun (cap, k, v, ps) args => ⨆ (pairsPtr : ℕ) (lenCell : ℕ),
    ⌜args = [k, v, pairsPtr, lenCell] ∧
      ps.length < cap ∧
      pairsPtr + 2 * cap < 2 ^ w ∧ lenCell + 1 < 2 ^ w ∧
      2 * cap + 2 < 2 ^ w ∧ k < 2 ^ w ∧ v < 2 ^ w⌝ *
    Assn.list pairsPtr (edgeCells ps) *
    Assn.block (pairsPtr + 2 * ps.length) (2 * cap - 2 * ps.length) *
    (lenCell ↦ ps.length)
  post := fun (cap, k, v, ps) args res => ⨆ (pairsPtr : ℕ) (lenCell : ℕ),
    ⌜args = [k, v, pairsPtr, lenCell] ∧ res = 0⌝ *
    Assn.list pairsPtr (edgeCells (ps ++ [(k, v)])) *
    Assn.block (pairsPtr + 2 * (ps.length + 1)) (2 * cap - 2 * (ps.length + 1)) *
    (lenCell ↦ ps.length + 1)

def pushPairCost : ℕ := 50

theorem pushPair_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some pushPairProg) :
    Meets w prog f ((pushPairSpec w).withCost fun _ _ => pushPairCost) := by
  sep_enter ⟨cap, k, v, ps⟩ with hlt hpW hlW h2cW hkW hvW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hec_len : (edgeCells ps).length = 2 * ps.length := by rw [length_edgeCells]; wr_omega
  sep_apply (show Assn.block (pairsPtr + 2 * ps.length) (2 * cap - 2 * ps.length) =
      Assn.block (pairsPtr + 2 * ps.length) 2 *
      Assn.block (pairsPtr + 2 * (ps.length + 1)) (2 * cap - 2 * (ps.length + 1)) by
    rw [show pairsPtr + 2 * (ps.length + 1) = (pairsPtr + 2 * ps.length) + 2 by wr_omega, ← Assn.block_add]
    congr 1; wr_omega)
  refine se_unpack_block (pre := [Assn.list pairsPtr (edgeCells ps)])
    (post := [Assn.block (pairsPtr + 2 * (ps.length + 1)) (2 * cap - 2 * (ps.length + 1)), lenCell ↦ ps.length])
    fun two0 htwo0 => ?_
  sep_step -- n := mem[lenCell]
  sep_step -- mem[pairsPtr + n + n] := k
  sep_step -- mem[pairsPtr + n + n + 1] := v
  sep_step -- mem[lenCell] := n + 1
  sep_apply (show Assn.list pairsPtr (edgeCells ps) *
      Assn.list (pairsPtr + 2 * ps.length) ((two0.set 0 k).set 1 v) =
      Assn.list pairsPtr (edgeCells (ps ++ [(k, v)])) by
    have h2 : (two0.set 0 k).set 1 v = [k, v] := by
      cases two0 with | nil => simp at htwo0 | cons _ t1 => cases t1 with
        | nil => simp at htwo0 | cons _ t2 => cases t2 with | nil => simp | cons _ _ => simp at htwo0
    rw [h2, edgeCells_append_one, Assn.list_append, hec_len])
  sep_step -- return 0
  unfold pushPairCost; norm_num

/-- Valid deduplicated `(branch, origVert)` pair buffer state over `G.n` vertices. -/
def SeenBPairsValid (gn : ℕ) (seenV : List ℕ) (bPairs : List (ℕ × ℕ)) : Prop :=
  seenV.length = gn ∧
  (bPairs.map Prod.snd).Nodup ∧
  (∀ p ∈ bPairs, p.2 < gn) ∧
  (∀ v < gn, seenV.getD v 0 = if v ∈ bPairs.map Prod.snd then 1 else 0)

theorem seenBPairsValid_len_le {gn : ℕ} {seenV : List ℕ} {bPairs : List (ℕ × ℕ)}
    (h : SeenBPairsValid gn seenV bPairs) : bPairs.length ≤ gn := by
  have hsub : (bPairs.map Prod.snd).toFinset ⊆ Finset.range gn := fun v hv => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr (h.2.2.1 p hp)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.2.1, List.length_map, Finset.card_range] at hc
  exact hc

def pushVertPairStep (u ov : ℕ) (seenV : List ℕ) (bPairs : List (ℕ × ℕ)) :
    List ℕ × List (ℕ × ℕ) :=
  if seenV.getD ov 0 == 0 then (seenV.set ov 1, bPairs ++ [(u, ov)]) else (seenV, bPairs)

theorem pushVertPairStep_valid {gn u ov : ℕ} {seenV : List ℕ} {bPairs : List (ℕ × ℕ)}
    (hv : SeenBPairsValid gn seenV bPairs) (hov : ov < gn) :
    SeenBPairsValid gn (pushVertPairStep u ov seenV bPairs).1 (pushVertPairStep u ov seenV bPairs).2 ∧
    (∀ p, p ∈ (pushVertPairStep u ov seenV bPairs).2 → p = (u, ov) ∨ p ∈ bPairs) ∧
    (ov ∉ bPairs.map Prod.snd → (pushVertPairStep u ov seenV bPairs).2 = bPairs ++ [(u, ov)]) ∧
    (ov ∈ bPairs.map Prod.snd → (pushVertPairStep u ov seenV bPairs).2 = bPairs) := by
  unfold pushVertPairStep
  have hs := hv.2.2.2 ov hov
  by_cases hmem : ov ∈ bPairs.map Prod.snd
  · have hs1 : seenV.getD ov 0 = 1 := by simpa [hmem] using hs
    simp only [hs1, beq_iff_eq, one_ne_zero, ↓reduceIte]
    exact ⟨hv, fun _ h => Or.inr h, fun hn => absurd hmem hn, fun _ => trivial⟩
  · have hs0 : seenV.getD ov 0 = 0 := by simpa [hmem] using hs
    simp only [hs0, beq_self_eq_true, ↓reduceIte]
    refine ⟨⟨by simp [hv.1], ?_, ?_, ?_⟩, fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact Or.inr h1
        · simp at h2; exact Or.inl h2, fun _ => trivial, fun hm => absurd hm hmem⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      exact ⟨hv.2.1, List.nodup_singleton ov, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hmem (h ▸ ha)⟩
    · intro p hp; rcases List.mem_append.mp hp with h1 | h2
      · exact hv.2.2.1 p h1
      · simp at h2; subst h2; exact hov
    · intro v hv_lt
      have hlen := hv.1
      rw [list_getD_set_ite (by wr_omega), List.map_append, List.map_singleton]
      by_cases hvo : ov = v
      · subst hvo; simp
      · simp only [hvo, ↓reduceIte, List.mem_append, List.mem_singleton]
        have hne' : v ≠ ov := Ne.symm hvo
        simp only [hne', or_false]
        exact hv.2.2.2 v hv_lt

wram_def pushVertPairProg (pushPairP : ℕ) (u, ov, seenVPtr, bPairsPtr, bLenCell) {
  s := mem[seenVPtr + ov]
  if s == 0 {
    mem[seenVPtr + ov] := 1
    x := pushPairP(u, ov, bPairsPtr, bLenCell)
  } else {
    skip
  }
  return 0
}

def pushVertPairSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) where
  pre := fun (gn, u, ov, seenV, bPairs) args =>
    ⨆ (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ),
    ⌜args = [u, ov, seenVPtr, bPairsPtr, bLenCell] ∧
      ov < gn ∧ SeenBPairsValid gn seenV bPairs ∧
      seenVPtr + gn < 2 ^ w ∧ bPairsPtr + 2 * gn < 2 ^ w ∧
      bLenCell + 1 < 2 ^ w ∧ 2 * gn + 2 < 2 ^ w ∧ u < 2 ^ w⌝ *
    Assn.list seenVPtr seenV *
    Assn.list bPairsPtr (edgeCells bPairs) *
    Assn.block (bPairsPtr + 2 * bPairs.length) (2 * gn - 2 * bPairs.length) *
    (bLenCell ↦ bPairs.length)
  post := fun (gn, u, ov, seenV, bPairs) args res =>
    ⨆ (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ),
    let st := pushVertPairStep u ov seenV bPairs
    ⌜args = [u, ov, seenVPtr, bPairsPtr, bLenCell] ∧ res = 0⌝ *
    Assn.list seenVPtr st.1 *
    Assn.list bPairsPtr (edgeCells st.2) *
    Assn.block (bPairsPtr + 2 * st.2.length) (2 * gn - 2 * st.2.length) *
    (bLenCell ↦ st.2.length)

def pushVertPairCost : ℕ := pushPairCost + 45

theorem pushVertPair_meets {w : ℕ} {prog : Program} {f pushPairP : ℕ}
    (hp : prog.procs[f]? = some (pushVertPairProg pushPairP))
    (hpush : Meets w prog pushPairP ((pushPairSpec w).withCost fun _ _ => pushPairCost)) :
    Meets w prog f ((pushVertPairSpec w).withCost fun _ _ => pushVertPairCost) := by
  sep_enter ⟨gn, u, ov, seenV, bPairs⟩ with hov hv hsW hbpW hblW h2gW huW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hsv_len : seenV.length = gn := hv.1
  have hlen_le : bPairs.length ≤ gn := seenBPairsValid_len_le hv
  have hso_eq : seenV[ov]'(by rw [hv.1]; exact hov) = seenV.getD ov 0 :=
    (List.getD_eq_getElem _ _ (by rw [hv.1]; exact hov)).symm
  sep_step -- s := mem[seenVPtr + ov]
  sep_step -- if s == 0
  · have hs0 : seenV.getD ov 0 = 0 := by rw [← hso_eq]; exact ‹_›
    have hnotmem : ov ∉ bPairs.map Prod.snd := by
      intro hmem; have h1 := hv.2.2.2 ov hov; simp only [hmem, ↓reduceIte] at h1; wr_omega
    have hlt_gn : bPairs.length < gn := by
      have hsub : insert ov (bPairs.map Prod.snd).toFinset ⊆ Finset.range gn := by
        intro k hk; rcases Finset.mem_insert.mp hk with rfl | h
        · exact Finset.mem_range.mpr hov
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
          exact Finset.mem_range.mpr (hv.2.2.1 p hp)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simpa using hnotmem),
        List.toFinset_card_of_nodup hv.2.1, List.length_map, Finset.card_range] at hc
      wr_omega
    sep_step; sep_step -- mem[seenVPtr + ov] := 1
    sep_step from (gn, u, ov, bPairs) -- pushPairP
    sep_step -- return 0
    all_goals
      simp only [pushVertPairStep, hs0, beq_self_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
      try (unfold pushVertPairCost pushPairCost; sep_entail)
  · have hsne : seenV.getD ov 0 ≠ 0 := by rw [← hso_eq]; exact ‹_›
    sep_step -- skip
    sep_step -- return 0
    all_goals
      simp only [pushVertPairStep, beq_iff_eq, hsne, ↓reduceIte]
      try (unfold pushVertPairCost pushPairCost; sep_entail)

/-! ## Section 3: Scanning `W_J.branches` (`scanOneBranchVertsProg` / `scanAllBranchVertsProg`) -/

/-- Pure fold of `scanOneBranchVertsProg` over a branch vertex list `bv`. -/
def scanVertsFold (u uN : ℕ) (uList vOwner : List ℕ) :
    List ℕ → List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) →
    List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)
  | [], st => st
  | v :: vs, (gBrOf, seenV, uMark, uListP, bPairs) =>
    let gBrOf' := gBrOf.set v u
    if v < uN then
      let ov := uList.getD v 0
      let (seenV', bPairs') := pushVertPairStep u ov seenV bPairs
      scanVertsFold u uN uList vOwner vs (gBrOf', seenV', uMark, uListP, bPairs')
    else
      let pi := vOwner.getD v 0 - 1
      let (uMark', uListP') := markUsedStep pi uMark uListP
      scanVertsFold u uN uList vOwner vs (gBrOf', seenV, uMark', uListP', bPairs)

theorem scanVertsFold_append (u uN : ℕ) (uList vOwner l₁ l₂ : List ℕ) (st) :
    scanVertsFold u uN uList vOwner (l₁ ++ l₂) st =
      scanVertsFold u uN uList vOwner l₂ (scanVertsFold u uN uList vOwner l₁ st) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.cons_append, scanVertsFold]
    split_ifs <;> exact ih _

theorem scanVertsFold_preserves {gn jn c u uN : ℕ} {uList vOwner bv : List ℕ}
    {gBrOf seenV uMark uListP : List ℕ} {bPairs : List (ℕ × ℕ)}
    (huLen : uList.length = uN) (huLt : ∀ v ∈ uList, v < gn)
    (_hvLen : vOwner.length = jn)
    (hvOwn : ∀ v < jn, uN ≤ v → 0 < vOwner.getD v 0 ∧ vOwner.getD v 0 - 1 < c)
    (hbv : ∀ v ∈ bv, v < jn)
    (hgLen : gBrOf.length = jn)
    (hseen : SeenBPairsValid gn seenV bPairs)
    (hused : UsedStateValid c uMark uListP) :
    let res := scanVertsFold u uN uList vOwner bv (gBrOf, seenV, uMark, uListP, bPairs)
    res.1.length = jn ∧
    SeenBPairsValid gn res.2.1 res.2.2.2.2 ∧
    UsedStateValid c res.2.2.1 res.2.2.2.1 ∧
    (∀ v < jn, res.1.getD v 0 = if v ∈ bv then u else gBrOf.getD v 0) ∧
    (∀ p ∈ bPairs, p ∈ res.2.2.2.2) ∧
    (∀ p ∈ res.2.2.2.2, p ∈ bPairs ∨ ∃ v ∈ bv, v < uN ∧ p = (u, uList.getD v 0)) ∧
    (∀ v ∈ bv, v < uN → uList.getD v 0 ∈ res.2.2.2.2.map Prod.snd) ∧
    (∀ i, i ∈ res.2.2.2.1 ↔ i ∈ uListP ∨ ∃ v ∈ bv, uN ≤ v ∧ i = vOwner.getD v 0 - 1) := by
  induction bv generalizing gBrOf seenV uMark uListP bPairs with
  | nil =>
    refine ⟨hgLen, hseen, hused, fun _ _ => rfl, fun _ h => h, fun _ h => Or.inl h,
      fun _ h => by simp at h, fun _ => by simp [scanVertsFold]⟩
  | cons v vs ih =>
    have hv_lt : v < jn := hbv v (List.mem_cons_self ..)
    have hvs_lt : ∀ x ∈ vs, x < jn := fun x hx => hbv x (List.mem_cons_of_mem v hx)
    have hg'_len : (gBrOf.set v u).length = jn := by simp [hgLen]
    simp only [scanVertsFold]
    split_ifs with hvu
    · have hov_lt : uList.getD v 0 < gn := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact huLt _ (List.getElem_mem _)
      obtain ⟨hseen', hp_sub, hp_new, hp_old⟩ := pushVertPairStep_valid (u := u) hseen hov_lt
      have hp_mono : ∀ p ∈ bPairs, p ∈ (pushVertPairStep u (uList.getD v 0) seenV bPairs).2 := fun p hp => by
        by_cases hm : uList.getD v 0 ∈ bPairs.map Prod.snd
        · rw [hp_old hm]; exact hp
        · rw [hp_new hm]; exact List.mem_append_left _ hp
      have hov_in : uList.getD v 0 ∈ (pushVertPairStep u (uList.getD v 0) seenV bPairs).2.map Prod.snd := by
        by_cases hm : uList.getD v 0 ∈ bPairs.map Prod.snd
        · rw [hp_old hm]; exact hm
        · rw [hp_new hm, List.map_append, List.map_singleton]; simp
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hvs_lt hg'_len hseen' hused
      refine ⟨h1, h2, h3, fun w hw => ?_, fun p hp => h5 p (hp_mono p hp), fun p hp => ?_, fun w hw hwu => ?_, fun i => ?_⟩
      · rw [h4 w hw, list_getD_set_ite (by wr_omega)]
        by_cases hws : w ∈ vs
        · simp [hws]
        · by_cases hvw : v = w
          · subst hvw; simp
          · have hne : w ≠ v := Ne.symm hvw; simp [hws, hvw, hne]
      · rcases h6 p hp with hpre | ⟨w, hws, hwu, rfl⟩
        · rcases hp_sub p hpre with rfl | hp0
          · exact Or.inr ⟨v, List.mem_cons_self .., hvu, rfl⟩
          · exact Or.inl hp0
        · exact Or.inr ⟨w, List.mem_cons_of_mem v hws, hwu, rfl⟩
      · rcases List.mem_cons.mp hw with rfl | hws
        · obtain ⟨p, hp, hp2⟩ := List.mem_map.mp hov_in
          exact List.mem_map.mpr ⟨p, h5 p hp, hp2⟩
        · exact h7 w hws hwu
      · rw [h8 i]; constructor
        · rintro (h | ⟨w, hws, hwu, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨w, List.mem_cons_of_mem v hws, hwu, rfl⟩
        · rintro (h | ⟨w, hw, hwu, rfl⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hw with rfl | hws
            · wr_omega
            · exact Or.inr ⟨w, hws, hwu, rfl⟩
    · have hpi_lt : vOwner.getD v 0 - 1 < c := (hvOwn v hv_lt (by wr_omega)).2
      obtain ⟨hused', hused_mem⟩ := markUsedStep_valid hused hpi_lt
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hvs_lt hg'_len hseen hused'
      refine ⟨h1, h2, h3, fun w hw => ?_, h5, fun p hp => ?_, fun w hw hwu => ?_, fun i => ?_⟩
      · rw [h4 w hw, list_getD_set_ite (by wr_omega)]
        by_cases hws : w ∈ vs
        · simp [hws]
        · by_cases hvw : v = w
          · subst hvw; simp
          · have hne : w ≠ v := Ne.symm hvw; simp [hws, hvw, hne]
      · rcases h6 p hp with hpre | ⟨w, hws, hwu, rfl⟩
        · exact Or.inl hpre
        · exact Or.inr ⟨w, List.mem_cons_of_mem v hws, hwu, rfl⟩
      · rcases List.mem_cons.mp hw with rfl | hws
        · wr_omega
        · exact h7 w hws hwu
      · rw [h8 i, hused_mem i]; constructor
        · rintro ((rfl | h) | ⟨w, hws, hwu, rfl⟩)
          · exact Or.inr ⟨v, List.mem_cons_self .., by wr_omega, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨w, List.mem_cons_of_mem v hws, hwu, rfl⟩
        · rintro (h | ⟨w, hw, hwu, rfl⟩)
          · exact Or.inl (Or.inr h)
          · rcases List.mem_cons.mp hw with rfl | hws
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨w, hws, hwu, rfl⟩

wram_def scanOneBranchVertsProg (pushVertP markUsedP : ℕ)
    (u, bPtr, uN, uPtr, vOwnerPtr, gBrOfPtr, seenVPtr, usedMarkPtr, usedListPtr, cntCell, bPairsPtr, bLenCell) {
  len := mem[bPtr]
  p := bPtr + 1
  j := 0
  while j < len {
    v := mem[p]
    mem[gBrOfPtr + v] := u
    if v < uN {
      ov := mem[uPtr + v]
      x := pushVertP(u, ov, seenVPtr, bPairsPtr, bLenCell)
    } else {
      ow := mem[vOwnerPtr + v]
      pi := ow - 1
      x := markUsedP(pi, usedMarkPtr, usedListPtr, cntCell)
    }
    p := p + 1
    j := j + 1
  }
  return p
}

def scanOneBranchVertsSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ ×
          List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) where
  pre := fun (gn, jn, c, u, uList, vOwner, bv, gBrOf, seenV, uMark, uListP, bPairs) args =>
    ⨆ (bPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (gBrOfPtr : ℕ) (seenVPtr : ℕ)
      (usedMarkPtr : ℕ) (usedListPtr : ℕ) (cntCell : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ),
    ⌜args = [u, bPtr, uList.length, uPtr, vOwnerPtr, gBrOfPtr, seenVPtr,
        usedMarkPtr, usedListPtr, cntCell, bPairsPtr, bLenCell] ∧
      (∀ v ∈ uList, v < gn) ∧ vOwner.length = jn ∧
      (∀ v < jn, uList.length ≤ v → 0 < vOwner.getD v 0 ∧ vOwner.getD v 0 - 1 < c) ∧
      (∀ v ∈ bv, v < jn) ∧ gBrOf.length = jn ∧
      SeenBPairsValid gn seenV bPairs ∧ UsedStateValid c uMark uListP ∧
      bPtr + (encList bv).length < 2 ^ w ∧
      uPtr + uList.length < 2 ^ w ∧ vOwnerPtr + jn < 2 ^ w ∧ gBrOfPtr + jn < 2 ^ w ∧
      seenVPtr + gn < 2 ^ w ∧ usedMarkPtr + c < 2 ^ w ∧ usedListPtr + c < 2 ^ w ∧
      cntCell + 1 < 2 ^ w ∧ bPairsPtr + 2 * gn < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
      2 * gn + 2 < 2 ^ w ∧ c + 2 < 2 ^ w ∧ u < 2 ^ w ∧ bv.length + 2 < 2 ^ w⌝ *
    Assn.list bPtr (encList bv) *
    Assn.list uPtr uList *
    Assn.list vOwnerPtr vOwner *
    Assn.list gBrOfPtr gBrOf *
    Assn.list seenVPtr seenV *
    Assn.list usedMarkPtr uMark *
    Assn.list usedListPtr uListP *
    Assn.block (usedListPtr + uListP.length) (c - uListP.length) *
    (cntCell ↦ uListP.length) *
    Assn.list bPairsPtr (edgeCells bPairs) *
    Assn.block (bPairsPtr + 2 * bPairs.length) (2 * gn - 2 * bPairs.length) *
    (bLenCell ↦ bPairs.length)
  post := fun (gn, _jn, c, u, uList, vOwner, bv, gBrOf, seenV, uMark, uListP, bPairs) args endP =>
    ⨆ (bPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (gBrOfPtr : ℕ) (seenVPtr : ℕ)
      (usedMarkPtr : ℕ) (usedListPtr : ℕ) (cntCell : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ),
    let res := scanVertsFold u uList.length uList vOwner bv (gBrOf, seenV, uMark, uListP, bPairs)
    ⌜args = [u, bPtr, uList.length, uPtr, vOwnerPtr, gBrOfPtr, seenVPtr,
        usedMarkPtr, usedListPtr, cntCell, bPairsPtr, bLenCell] ∧
      endP = bPtr + (encList bv).length⌝ *
    Assn.list bPtr (encList bv) *
    Assn.list uPtr uList *
    Assn.list vOwnerPtr vOwner *
    Assn.list gBrOfPtr res.1 *
    Assn.list seenVPtr res.2.1 *
    Assn.list usedMarkPtr res.2.2.1 *
    Assn.list usedListPtr res.2.2.2.1 *
    Assn.block (usedListPtr + res.2.2.2.1.length) (c - res.2.2.2.1.length) *
    (cntCell ↦ res.2.2.2.1.length) *
    Assn.list bPairsPtr (edgeCells res.2.2.2.2) *
    Assn.block (bPairsPtr + 2 * res.2.2.2.2.length) (2 * gn - 2 * res.2.2.2.2.length) *
    (bLenCell ↦ res.2.2.2.2.length)

def scanOneBranchVertsCost (len : ℕ) : ℕ :=
  len * (max pushVertPairCost markUsedCost + 55) + 90

set_option maxHeartbeats 800000 in
theorem scanOneBranchVerts_meets {w : ℕ} {prog : Program} {f pushVertP markUsedP : ℕ}
    (hp : prog.procs[f]? = some (scanOneBranchVertsProg pushVertP markUsedP))
    (hpushV : Meets w prog pushVertP ((pushVertPairSpec w).withCost fun _ _ => pushVertPairCost))
    (hmark : Meets w prog markUsedP ((markUsedSpec w).withCost fun _ _ => markUsedCost)) :
    Meets w prog f ((scanOneBranchVertsSpec w).withCost fun x _ =>
      scanOneBranchVertsCost x.2.2.2.2.2.2.1.length) := by
  sep_enter ⟨gn, jn, c, u, uList, vOwner, bv, gBrOf0, seenV0, uMark0, uListP0, bPairs0⟩ with
    huLt hvLen hvOwn hbv hgLen0 hseen0 hused0 hbW huW hvoW hgW hsW humW hulW hcW hbpW hblW h2gW hc2W huW2 hbvW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList bv).length = 1 + bv.length := by simp [encList]; wr_omega
  sep_step -- len := mem[bPtr]
  have hlen_eq : len = bv.length := ‹len = _›
  subst hlen_eq
  sep_step -- p := bPtr + 1
  sep_step -- j := 0
  wr_set perStep := max pushVertPairCost markUsedCost + 55
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let j := st.1; let v_ := st.2.1; let ov_ := st.2.2.1; let ow_ := st.2.2.2.1; let pi_ := st.2.2.2.2.1; let x_ := st.2.2.2.2.2
      let cur := scanVertsFold u uList.length uList vOwner (bv.take j) (gBrOf0, seenV0, uMark0, uListP0, bPairs0)
      ⟨[u, bPtr, uList.length, uPtr, vOwnerPtr, gBrOfPtr, seenVPtr,
        usedMarkPtr, usedListPtr, cntCell, bPairsPtr, bLenCell,
        bv.length, bPtr + 1 + j, j, v_, ov_, x_, ow_, pi_],
       j ≤ bv.length,
       (bv.length - j) * perStep + 25,
       [Assn.list bPtr (encList bv), Assn.list uPtr uList, Assn.list vOwnerPtr vOwner,
        Assn.list gBrOfPtr cur.1, Assn.list seenVPtr cur.2.1,
        Assn.list usedMarkPtr cur.2.2.1, Assn.list usedListPtr cur.2.2.2.1,
        Assn.block (usedListPtr + cur.2.2.2.1.length) (c - cur.2.2.2.1.length),
        cntCell ↦ cur.2.2.2.1.length,
        Assn.list bPairsPtr (edgeCells cur.2.2.2.2),
        Assn.block (bPairsPtr + 2 * cur.2.2.2.2.length) (2 * gn - 2 * cur.2.2.2.2.length),
        bLenCell ↦ cur.2.2.2.2.length]⟩)
    (fun st => bv.length - st.1)
    from (0, 0, 0, 0, 0, 0)
    with ⟨j, v_, ov_, ow_, pi_, x_⟩
  · have hj_lt : j < bv.length := by wr_omega
    wr_set cur := scanVertsFold u uList.length uList vOwner (bv.take j) (gBrOf0, seenV0, uMark0, uListP0, bPairs0)
    have hcur_pr := scanVertsFold_preserves (u := u) (bv := bv.take j) rfl huLt hvLen hvOwn
      (fun x hx => hbv x (List.mem_of_mem_take hx)) hgLen0 hseen0 hused0
    have hcur_gLen : cur.1.length = jn := hcur_pr.1
    have hcur_seen : SeenBPairsValid gn cur.2.1 cur.2.2.2.2 := hcur_pr.2.1
    have hcur_used : UsedStateValid c cur.2.2.1 cur.2.2.2.1 := hcur_pr.2.2.1
    wr_set v := bv[j]'hj_lt
    have hv_lt : v < jn := hbv v (List.getElem_mem hj_lt)
    have henc_get : (encList bv)[j + 1]'(by simp [encList]; wr_omega) = v := rfl
    have htake_succ : bv.take (j + 1) = bv.take j ++ [v] := List.take_succ_eq_append_getElem hj_lt
    have hfold_succ : scanVertsFold u uList.length uList vOwner (bv.take (j + 1)) (gBrOf0, seenV0, uMark0, uListP0, bPairs0) =
        scanVertsFold u uList.length uList vOwner [v] cur := by
      rw [htake_succ, scanVertsFold_append]
    have hmulZ : ((bv.length : ℤ) - (j : ℤ)) * (perStep : ℤ) =
        (perStep : ℤ) + ((bv.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (perStep : ℤ) := by
      push_cast; ring
    sep_step -- v := mem[p]
    have hv1_eq : v_1 = v := by rw [‹v_1 = _›]; exact henc_get
    subst hv1_eq
    sep_step -- mem[gBrOfPtr + v] := u
    sep_step -- if v < uN
    · have hvu : v < uList.length := ‹v < uList.length›
      have hov_lt : uList.getD v 0 < gn := by rw [List.getD_eq_getElem _ _ hvu]; exact huLt _ (List.getElem_mem hvu)
      have hu_get : uList[v]'hvu = uList.getD v 0 := (List.getD_eq_getElem _ _ hvu).symm
      sep_step; sep_step -- ov := mem[uPtr + v]
      sep_step from (gn, u, uList[v]'hvu, cur.2.1, cur.2.2.2.2) -- pushVertP
      sep_step -- p := p + 1
      sep_step -- j := j + 1
      all_goals
        try rw [hfold_succ]
        try rw [hu_get]
        try simp only [scanVertsFold, hvu, ↓reduceIte]
        try sep_entail
    · have hvge : uList.length ≤ v := by wr_omega
      have hvo_pos : 0 < vOwner.getD v 0 ∧ vOwner.getD v 0 - 1 < c := hvOwn v hv_lt hvge
      have hvo_get : vOwner[v]'(by wr_omega) = vOwner.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; sep_step -- ow := mem[vOwnerPtr + v]
      sep_step; sep_step -- pi := ow - 1
      sep_step from (c, vOwner[v]'(by wr_omega) - 1, cur.2.2.1, cur.2.2.2.1) -- markUsedP
      sep_step -- p := p + 1
      sep_step -- j := j + 1
      all_goals
        try rw [hfold_succ]
        try rw [hvo_get]
        try simp only [scanVertsFold, show ¬ v < uList.length by wr_omega, ↓reduceIte]
        try sep_entail
        try (dsimp only [perStep] at hmulZ ⊢; wr_omega)
  · have hj_eq : j = bv.length := by wr_omega
    subst hj_eq
    sep_step -- return p
    · rw [List.take_length]; sep_entail
  · dsimp only [perStep]; unfold scanOneBranchVertsCost pushVertPairCost markUsedCost pushPairCost
    simp only [List.take_zero, scanVertsFold]; push_cast; sep_entail

/-! ## Section 4: Scanning `W_J.branchTrees` and `W_J.joinEdges` -/

/-- Pure fold of `scanOneBranchTreesProg` over a branch tree edge list `te`. -/
def scanTreesFold (u : ℕ) (eSup eOrig : List ℕ) :
    List ℕ → List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) →
    List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
  | [], st => st
  | eid :: es, (uMark, uListP, ePairs, trPairs) =>
    let sup := eSup.getD eid 0
    if sup == 0 then
      scanTreesFold u eSup eOrig es (uMark, uListP, ePairs ++ [(u, eOrig.getD eid 0)], trPairs)
    else
      let pi := sup - 1
      let (uMark', uListP') := markUsedStep pi uMark uListP
      scanTreesFold u eSup eOrig es (uMark', uListP', ePairs, trPairs ++ [(pi, eid)])

theorem scanTreesFold_append (u : ℕ) (eSup eOrig l₁ l₂ : List ℕ) (st) :
    scanTreesFold u eSup eOrig (l₁ ++ l₂) st =
      scanTreesFold u eSup eOrig l₂ (scanTreesFold u eSup eOrig l₁ st) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons eid es ih =>
    simp only [List.cons_append, scanTreesFold]
    split_ifs <;> exact ih _

theorem scanTreesFold_preserves {c jm u : ℕ} {eSup eOrig te uMark uListP : List ℕ}
    {ePairs trPairs : List (ℕ × ℕ)}
    (_hsLen : eSup.length = jm) (hsLt : ∀ eid < jm, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < c)
    (hte : ∀ eid ∈ te, eid < jm)
    (hused : UsedStateValid c uMark uListP) :
    let res := scanTreesFold u eSup eOrig te (uMark, uListP, ePairs, trPairs)
    UsedStateValid c res.1 res.2.1 ∧
    res.2.2.1 = ePairs ++ ((te.filter fun eid => eSup.getD eid 0 == 0).map fun eid => (u, eOrig.getD eid 0)) ∧
    res.2.2.2 = trPairs ++ ((te.filter fun eid => eSup.getD eid 0 != 0).map fun eid => (eSup.getD eid 0 - 1, eid)) ∧
    (∀ i, i ∈ res.2.1 ↔ i ∈ uListP ∨ ∃ eid ∈ te, eSup.getD eid 0 ≠ 0 ∧ i = eSup.getD eid 0 - 1) := by
  induction te generalizing uMark uListP ePairs trPairs with
  | nil => exact ⟨hused, by simp [scanTreesFold], by simp [scanTreesFold], fun _ => by simp [scanTreesFold]⟩
  | cons eid es ih =>
    have heid_lt : eid < jm := hte eid (List.mem_cons_self ..)
    have hes_lt : ∀ x ∈ es, x < jm := fun x hx => hte x (List.mem_cons_of_mem eid hx)
    simp only [scanTreesFold]
    by_cases hs0 : eSup.getD eid 0 = 0
    · simp only [hs0, beq_self_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih hes_lt hused
      refine ⟨h1, ?_, ?_, fun i => ?_⟩
      · rw [h2]; simp only [List.filter_cons, hs0, beq_self_eq_true, ↓reduceIte, List.map_cons, List.append_assoc, List.singleton_append]
      · rw [h3]; simp only [List.filter_cons, hs0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      · rw [h4 i]; constructor
        · rintro (h | ⟨x, hxs, hx0, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, List.mem_cons_of_mem eid hxs, hx0, rfl⟩
        · rintro (h | ⟨x, hx, hx0, rfl⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hx with rfl | hxs
            · exact absurd hs0 hx0
            · exact Or.inr ⟨x, hxs, hx0, rfl⟩
    · have hne_b : (eSup.getD eid 0 == 0) = false := beq_false_of_ne hs0
      have hne_b2 : (eSup.getD eid 0 != 0) = true := bne_iff_ne.mpr hs0
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hused', hused_mem⟩ := markUsedStep_valid hused (hsLt eid heid_lt hs0)
      obtain ⟨h1, h2, h3, h4⟩ := ih hes_lt hused'
      refine ⟨h1, ?_, ?_, fun i => ?_⟩
      · rw [h2]; simp only [List.filter_cons, hne_b, Bool.false_eq_true, ↓reduceIte]
      · rw [h3]; simp only [List.filter_cons, hne_b2, ↓reduceIte, List.map_cons, List.append_assoc, List.singleton_append]
      · rw [h4 i, hused_mem i]; constructor
        · rintro ((rfl | h) | ⟨x, hxs, hx0, rfl⟩)
          · exact Or.inr ⟨eid, List.mem_cons_self .., hs0, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, List.mem_cons_of_mem eid hxs, hx0, rfl⟩
        · rintro (h | ⟨x, hx, hx0, rfl⟩)
          · exact Or.inl (Or.inr h)
          · rcases List.mem_cons.mp hx with rfl | hxs
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨x, hxs, hx0, rfl⟩

wram_def scanOneBranchTreesProg (markUsedP pushPairP : ℕ)
    (u, tPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell, ePairsPtr, eLenCell, trPairsPtr, trLenCell) {
  len := mem[tPtr]
  p := tPtr + 1
  j := 0
  while j < len {
    eid := mem[p]
    sup := mem[eSupPtr + eid]
    if sup == 0 {
      oe := mem[eOrigPtr + eid]
      x := pushPairP(u, oe, ePairsPtr, eLenCell)
    } else {
      pi := sup - 1
      x := markUsedP(pi, usedMarkPtr, usedListPtr, cntCell)
      x := pushPairP(pi, eid, trPairsPtr, trLenCell)
    }
    p := p + 1
    j := j + 1
  }
  return p
}

def scanOneBranchTreesSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ ×
          List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) where
  pre := fun (c, jm, eCap, trCap, u, eSup, eOrig, te, uMark, uListP, ePairs, trPairs) args =>
    ⨆ (tPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ) (usedMarkPtr : ℕ) (usedListPtr : ℕ)
      (cntCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ) (trPairsPtr : ℕ) (trLenCell : ℕ),
    ⌜args = [u, tPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell,
        ePairsPtr, eLenCell, trPairsPtr, trLenCell] ∧
      eSup.length = jm ∧ eOrig.length = jm ∧
      (∀ eid < jm, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < c) ∧
      (∀ eid ∈ te, eid < jm) ∧
      UsedStateValid c uMark uListP ∧
      ePairs.length + te.length ≤ eCap ∧ trPairs.length + te.length ≤ trCap ∧
      tPtr + (encList te).length < 2 ^ w ∧
      eSupPtr + jm < 2 ^ w ∧ eOrigPtr + jm < 2 ^ w ∧
      usedMarkPtr + c < 2 ^ w ∧ usedListPtr + c < 2 ^ w ∧ cntCell + 1 < 2 ^ w ∧
      ePairsPtr + 2 * eCap < 2 ^ w ∧ eLenCell + 1 < 2 ^ w ∧
      trPairsPtr + 2 * trCap < 2 ^ w ∧ trLenCell + 1 < 2 ^ w ∧
      2 * eCap + 2 < 2 ^ w ∧ 2 * trCap + 2 < 2 ^ w ∧
      c + 2 < 2 ^ w ∧ u < 2 ^ w ∧ jm < 2 ^ w ∧ te.length + 2 < 2 ^ w⌝ *
    Assn.list tPtr (encList te) *
    Assn.list eSupPtr eSup *
    Assn.list eOrigPtr eOrig *
    Assn.list usedMarkPtr uMark *
    Assn.list usedListPtr uListP *
    Assn.block (usedListPtr + uListP.length) (c - uListP.length) *
    (cntCell ↦ uListP.length) *
    Assn.list ePairsPtr (edgeCells ePairs) *
    Assn.block (ePairsPtr + 2 * ePairs.length) (2 * eCap - 2 * ePairs.length) *
    (eLenCell ↦ ePairs.length) *
    Assn.list trPairsPtr (edgeCells trPairs) *
    Assn.block (trPairsPtr + 2 * trPairs.length) (2 * trCap - 2 * trPairs.length) *
    (trLenCell ↦ trPairs.length)
  post := fun (c, _jm, eCap, trCap, u, eSup, eOrig, te, uMark, uListP, ePairs, trPairs) args endP =>
    ⨆ (tPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ) (usedMarkPtr : ℕ) (usedListPtr : ℕ)
      (cntCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ) (trPairsPtr : ℕ) (trLenCell : ℕ),
    let res := scanTreesFold u eSup eOrig te (uMark, uListP, ePairs, trPairs)
    ⌜args = [u, tPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell,
        ePairsPtr, eLenCell, trPairsPtr, trLenCell] ∧
      endP = tPtr + (encList te).length⌝ *
    Assn.list tPtr (encList te) *
    Assn.list eSupPtr eSup *
    Assn.list eOrigPtr eOrig *
    Assn.list usedMarkPtr res.1 *
    Assn.list usedListPtr res.2.1 *
    Assn.block (usedListPtr + res.2.1.length) (c - res.2.1.length) *
    (cntCell ↦ res.2.1.length) *
    Assn.list ePairsPtr (edgeCells res.2.2.1) *
    Assn.block (ePairsPtr + 2 * res.2.2.1.length) (2 * eCap - 2 * res.2.2.1.length) *
    (eLenCell ↦ res.2.2.1.length) *
    Assn.list trPairsPtr (edgeCells res.2.2.2) *
    Assn.block (trPairsPtr + 2 * res.2.2.2.length) (2 * trCap - 2 * res.2.2.2.length) *
    (trLenCell ↦ res.2.2.2.length)

def scanOneBranchTreesCost (len : ℕ) : ℕ :=
  len * (markUsedCost + pushPairCost + 65) + 90

set_option maxHeartbeats 800000 in
theorem scanOneBranchTrees_meets {w : ℕ} {prog : Program} {f markUsedP pushPairP : ℕ}
    (hp : prog.procs[f]? = some (scanOneBranchTreesProg markUsedP pushPairP))
    (hmark : Meets w prog markUsedP ((markUsedSpec w).withCost fun _ _ => markUsedCost))
    (hpush : Meets w prog pushPairP ((pushPairSpec w).withCost fun _ _ => pushPairCost)) :
    Meets w prog f ((scanOneBranchTreesSpec w).withCost fun x _ =>
      scanOneBranchTreesCost x.2.2.2.2.2.2.2.1.length) := by
  sep_enter ⟨c, jm, eCap, trCap, u, eSup, eOrig, te, uMark0, uListP0, ePairs0, trPairs0⟩ with
    hsLen hoLen hsLt hte hused0 heCap htrCap htW hsW hoW humW hulW hcW hepW helW htpW htlW h2eW h2tW hc2W huW hjmW hteW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList te).length = 1 + te.length := by simp [encList]; wr_omega
  sep_step -- len := mem[tPtr]
  have hlen_eq : len = te.length := ‹len = _›
  subst hlen_eq
  sep_step -- p := tPtr + 1
  sep_step -- j := 0
  wr_set perStep := markUsedCost + pushPairCost + 65
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let j := st.1; let eid_ := st.2.1; let sup_ := st.2.2.1; let oe_ := st.2.2.2.1; let pi_ := st.2.2.2.2.1; let x_ := st.2.2.2.2.2
      let cur := scanTreesFold u eSup eOrig (te.take j) (uMark0, uListP0, ePairs0, trPairs0)
      ⟨[u, tPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell,
        ePairsPtr, eLenCell, trPairsPtr, trLenCell,
        te.length, tPtr + 1 + j, j, eid_, sup_, oe_, x_, pi_],
       j ≤ te.length,
       (te.length - j) * perStep + 25,
       [Assn.list tPtr (encList te), Assn.list eSupPtr eSup, Assn.list eOrigPtr eOrig,
        Assn.list usedMarkPtr cur.1, Assn.list usedListPtr cur.2.1,
        Assn.block (usedListPtr + cur.2.1.length) (c - cur.2.1.length),
        cntCell ↦ cur.2.1.length,
        Assn.list ePairsPtr (edgeCells cur.2.2.1),
        Assn.block (ePairsPtr + 2 * cur.2.2.1.length) (2 * eCap - 2 * cur.2.2.1.length),
        eLenCell ↦ cur.2.2.1.length,
        Assn.list trPairsPtr (edgeCells cur.2.2.2),
        Assn.block (trPairsPtr + 2 * cur.2.2.2.length) (2 * trCap - 2 * cur.2.2.2.length),
        trLenCell ↦ cur.2.2.2.length]⟩)
    (fun st => te.length - st.1)
    from (0, 0, 0, 0, 0, 0)
    with ⟨j, eid_, sup_, oe_, pi_, x_⟩
  · have hj_lt : j < te.length := by wr_omega
    wr_set cur := scanTreesFold u eSup eOrig (te.take j) (uMark0, uListP0, ePairs0, trPairs0)
    have hcur_pr := scanTreesFold_preserves (u := u) (eOrig := eOrig) (te := te.take j)
      (ePairs := ePairs0) (trPairs := trPairs0) hsLen hsLt (fun x hx => hte x (List.mem_of_mem_take hx)) hused0
    have hcur_used : UsedStateValid c cur.1 cur.2.1 := hcur_pr.1
    have heLen_le : cur.2.2.1.length ≤ ePairs0.length + j := by
      rw [hcur_pr.2.1, List.length_append, List.length_map]
      have := List.length_filter_le (fun eid => eSup.getD eid 0 == 0) (te.take j)
      simp only [List.length_take] at this; wr_omega
    have htrLen_le : cur.2.2.2.length ≤ trPairs0.length + j := by
      rw [hcur_pr.2.2.1, List.length_append, List.length_map]
      have := List.length_filter_le (fun eid => eSup.getD eid 0 != 0) (te.take j)
      simp only [List.length_take] at this; wr_omega
    wr_set eid := te[j]'hj_lt
    have heid_lt : eid < jm := hte eid (List.getElem_mem hj_lt)
    have henc_get : (encList te)[j + 1]'(by simp [encList]; wr_omega) = eid := rfl
    have hsup_get : eSup[eid]'(by wr_omega) = eSup.getD eid 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have htake_succ : te.take (j + 1) = te.take j ++ [eid] := List.take_succ_eq_append_getElem hj_lt
    have hfold_succ : scanTreesFold u eSup eOrig (te.take (j + 1)) (uMark0, uListP0, ePairs0, trPairs0) =
        scanTreesFold u eSup eOrig [eid] cur := by
      rw [htake_succ, scanTreesFold_append]
    have hmulZ : ((te.length : ℤ) - (j : ℤ)) * (perStep : ℤ) =
        (perStep : ℤ) + ((te.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (perStep : ℤ) := by
      push_cast; ring
    sep_step -- eid := mem[p]
    have heid1_eq : eid_1 = eid := by rw [‹eid_1 = _›]; exact henc_get
    subst heid1_eq
    sep_step -- sup := mem[eSupPtr + eid]
    sep_step -- if sup == 0
    · have hs0 : eSup.getD eid 0 = 0 := by rw [← hsup_get]; exact ‹_›
      have ho_get : eOrig[eid]'(by wr_omega) = eOrig.getD eid 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; sep_step -- oe := mem[eOrigPtr + eid]
      sep_step from (eCap, u, eOrig[eid]'(by wr_omega), cur.2.2.1) -- pushPairP
      sep_step -- p := p + 1
      sep_step -- j := j + 1
      all_goals
        try rw [hfold_succ]
        try rw [ho_get]
        try simp only [scanTreesFold, hs0, beq_self_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
        try sep_entail
    · have hsne : eSup.getD eid 0 ≠ 0 := by rw [← hsup_get]; exact ‹_›
      have hpi_lt : eSup.getD eid 0 - 1 < c := hsLt eid heid_lt hsne
      sep_step; sep_step -- pi := sup - 1
      sep_step; sep_step from (c, eSup[eid]'(by wr_omega) - 1, cur.1, cur.2.1) -- markUsedP
      sep_step from (trCap, eSup[eid]'(by wr_omega) - 1, eid, cur.2.2.2) -- pushPairP
      sep_step -- p := p + 1
      sep_step -- j := j + 1
      all_goals
        try rw [hfold_succ]
        try rw [hsup_get]
        try simp only [scanTreesFold, beq_false_of_ne hsne, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
        try sep_entail
  · have hj_eq : j = te.length := by wr_omega
    subst hj_eq
    sep_step -- return p
    · rw [List.take_length]; sep_entail
  · dsimp only [perStep]; unfold scanOneBranchTreesCost markUsedCost pushPairCost
    simp only [List.take_zero, scanTreesFold]; push_cast; sep_entail

/-- Pure fold of `scanJoinEdgesProg` over `W_J.joinEdges`. -/
def scanJoinsFold (eSup eOrig : List ℕ) (je : List ℕ) :
    ℕ → List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) →
    List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)
  | 0, st => st
  | k + 1, st0 =>
    let (uMark, uListP, lJoin, jnPairs) := scanJoinsFold eSup eOrig je k st0
    let eid := je.getD k 0
    let sup := eSup.getD eid 0
    if sup == 0 then
      (uMark, uListP, lJoin.set k (eOrig.getD eid 0), jnPairs)
    else
      let pi := sup - 1
      let (uMark', uListP') := markUsedStep pi uMark uListP
      (uMark', uListP', lJoin, jnPairs ++ [(pi, k)])

theorem scanJoinsFold_preserves {c jm : ℕ} {eSup eOrig je uMark uListP lJoin : List ℕ}
    {jnPairs : List (ℕ × ℕ)}
    (_hsLen : eSup.length = jm) (hsLt : ∀ eid < jm, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < c)
    (hje : ∀ eid ∈ je, eid < jm)
    (hljLen : lJoin.length = je.length)
    (hused : UsedStateValid c uMark uListP) :
    ∀ k ≤ je.length,
      let res := scanJoinsFold eSup eOrig je k (uMark, uListP, lJoin, jnPairs)
      UsedStateValid c res.1 res.2.1 ∧
      res.2.2.1.length = je.length ∧
      (∀ j < k, eSup.getD (je.getD j 0) 0 = 0 → res.2.2.1.getD j 0 = eOrig.getD (je.getD j 0) 0) ∧
      res.2.2.2 = jnPairs ++
        (((List.range k).filter fun j => eSup.getD (je.getD j 0) 0 != 0).map
          fun j => (eSup.getD (je.getD j 0) 0 - 1, j)) ∧
      (∀ i, i ∈ res.2.1 ↔ i ∈ uListP ∨ ∃ j < k, eSup.getD (je.getD j 0) 0 ≠ 0 ∧ i = eSup.getD (je.getD j 0) 0 - 1) := by
  intro k; induction k with
  | zero =>
    intro _; exact ⟨hused, hljLen, fun _ h => by wr_omega, by simp [scanJoinsFold], fun _ => by simp [scanJoinsFold]⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by wr_omega)
    wr_set prev := scanJoinsFold eSup eOrig je k (uMark, uListP, lJoin, jnPairs)
    have hk_lt : k < je.length := by wr_omega
    have heid_lt : je.getD k 0 < jm := by
      rw [List.getD_eq_getElem _ _ hk_lt]; exact hje _ (List.getElem_mem hk_lt)
    simp only [scanJoinsFold]
    by_cases hs0 : eSup.getD (je.getD k 0) 0 = 0
    · simp only [hs0, beq_self_eq_true, ↓reduceIte]
      refine ⟨h1, by rw [List.length_set]; exact h2, fun j hj hj0 => ?_, ?_, fun i => ?_⟩
      · rw [list_getD_set_ite (by rw [h2]; exact hk_lt)]
        by_cases hjk : k = j
        · subst hjk; simp
        · simp only [hjk, ↓reduceIte]; exact h3 j (by wr_omega) hj0
      · rw [h4, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
        simp only [hs0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      · rw [h5 i]; constructor
        · rintro (h | ⟨j, hj, hj0, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, by wr_omega, hj0, rfl⟩
        · rintro (h | ⟨j, hj, hj0, rfl⟩)
          · exact Or.inl h
          · by_cases hjk : j = k
            · subst hjk; exact absurd hs0 hj0
            · exact Or.inr ⟨j, by wr_omega, hj0, rfl⟩
    · have hnb : (eSup.getD (je.getD k 0) 0 == 0) = false := beq_false_of_ne hs0
      have hnb2 : (eSup.getD (je.getD k 0) 0 != 0) = true := bne_iff_ne.mpr hs0
      simp only [hnb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hused', hused_mem⟩ := markUsedStep_valid h1 (hsLt _ heid_lt hs0)
      refine ⟨hused', h2, fun j hj hj0 => ?_, ?_, fun i => ?_⟩
      · by_cases hjk : j = k
        · subst hjk; exact absurd hj0 hs0
        · exact h3 j (by wr_omega) hj0
      · rw [h4, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
        simp only [hnb2, ↓reduceIte, List.map_append, List.map_singleton, List.append_assoc]
      · rw [hused_mem i, h5 i]; constructor
        · rintro (rfl | h | ⟨j, hj, hj0, rfl⟩)
          · exact Or.inr ⟨k, by wr_omega, hs0, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨j, by wr_omega, hj0, rfl⟩
        · rintro (h | ⟨j, hj, hj0, rfl⟩)
          · exact Or.inr (Or.inl h)
          · by_cases hjk : j = k
            · subst hjk; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨j, by wr_omega, hj0, rfl⟩)

wram_def scanJoinEdgesProg (markUsedP pushPairP : ℕ)
    (jPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell, lJoinPtr, jnPairsPtr, jnLenCell) {
  rM := mem[jPtr]
  j := 0
  while j < rM {
    eid := mem[jPtr + 1 + j]
    sup := mem[eSupPtr + eid]
    if sup == 0 {
      oe := mem[eOrigPtr + eid]
      mem[lJoinPtr + j] := oe
    } else {
      pi := sup - 1
      x := markUsedP(pi, usedMarkPtr, usedListPtr, cntCell)
      x := pushPairP(pi, j, jnPairsPtr, jnLenCell)
    }
    j := j + 1
  }
  return 0
}

def scanJoinEdgesSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (c, jm, eSup, eOrig, je, uMark, uListP) args =>
    ⨆ (jPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ) (usedMarkPtr : ℕ) (usedListPtr : ℕ)
      (cntCell : ℕ) (lJoinPtr : ℕ) (jnPairsPtr : ℕ) (jnLenCell : ℕ),
    ⌜args = [jPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell,
        lJoinPtr, jnPairsPtr, jnLenCell] ∧
      eSup.length = jm ∧ eOrig.length = jm ∧
      (∀ eid < jm, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < c) ∧
      (∀ eid ∈ je, eid < jm) ∧
      UsedStateValid c uMark uListP ∧
      jPtr + (encList je).length < 2 ^ w ∧
      eSupPtr + jm < 2 ^ w ∧ eOrigPtr + jm < 2 ^ w ∧
      usedMarkPtr + c < 2 ^ w ∧ usedListPtr + c < 2 ^ w ∧ cntCell + 1 < 2 ^ w ∧
      lJoinPtr + je.length < 2 ^ w ∧
      jnPairsPtr + 2 * je.length < 2 ^ w ∧ jnLenCell + 1 < 2 ^ w ∧
      2 * je.length + 2 < 2 ^ w ∧ c + 2 < 2 ^ w ∧ jm < 2 ^ w⌝ *
    Assn.list jPtr (encList je) *
    Assn.list eSupPtr eSup *
    Assn.list eOrigPtr eOrig *
    Assn.list usedMarkPtr uMark *
    Assn.list usedListPtr uListP *
    Assn.block (usedListPtr + uListP.length) (c - uListP.length) *
    (cntCell ↦ uListP.length) *
    Assn.block lJoinPtr je.length *
    Assn.block jnPairsPtr (2 * je.length) *
    (jnLenCell ↦ 0)
  post := fun (c, _jm, eSup, eOrig, je, uMark, uListP) args res =>
    ⨆ (jPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ) (usedMarkPtr : ℕ) (usedListPtr : ℕ)
      (cntCell : ℕ) (lJoinPtr : ℕ) (jnPairsPtr : ℕ) (jnLenCell : ℕ) (lJoin0 : List ℕ),
    let out := scanJoinsFold eSup eOrig je je.length (uMark, uListP, lJoin0, [])
    ⌜args = [jPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell,
        lJoinPtr, jnPairsPtr, jnLenCell] ∧
      res = 0 ∧ lJoin0.length = je.length⌝ *
    Assn.list jPtr (encList je) *
    Assn.list eSupPtr eSup *
    Assn.list eOrigPtr eOrig *
    Assn.list usedMarkPtr out.1 *
    Assn.list usedListPtr out.2.1 *
    Assn.block (usedListPtr + out.2.1.length) (c - out.2.1.length) *
    (cntCell ↦ out.2.1.length) *
    Assn.list lJoinPtr out.2.2.1 *
    Assn.list jnPairsPtr (edgeCells out.2.2.2) *
    Assn.block (jnPairsPtr + 2 * out.2.2.2.length) (2 * je.length - 2 * out.2.2.2.length) *
    (jnLenCell ↦ out.2.2.2.length)

def scanJoinEdgesCost (rM : ℕ) : ℕ :=
  rM * (markUsedCost + pushPairCost + 65) + 120

set_option maxHeartbeats 800000 in
theorem scanJoinEdges_meets {w : ℕ} {prog : Program} {f markUsedP pushPairP : ℕ}
    (hp : prog.procs[f]? = some (scanJoinEdgesProg markUsedP pushPairP))
    (hmark : Meets w prog markUsedP ((markUsedSpec w).withCost fun _ _ => markUsedCost))
    (hpush : Meets w prog pushPairP ((pushPairSpec w).withCost fun _ _ => pushPairCost)) :
    Meets w prog f ((scanJoinEdgesSpec w).withCost fun x _ =>
      scanJoinEdgesCost x.2.2.2.2.1.length) := by
  sep_enter ⟨c, jm, eSup, eOrig, je, uMark0, uListP0⟩ with
    hsLen hoLen hsLt hje hused0 hjW hsW hoW humW hulW hcW hljW hjpW hjlW h2jeW hc2W hjmW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList je).length = 1 + je.length := by simp [encList]; wr_omega
  refine se_unpack_block
    (pre := [Assn.list jPtr (encList je), Assn.list eSupPtr eSup, Assn.list eOrigPtr eOrig,
      Assn.list usedMarkPtr uMark0, Assn.list usedListPtr uListP0,
      Assn.block (usedListPtr + uListP0.length) (c - uListP0.length), cntCell ↦ uListP0.length])
    (post := [Assn.block jnPairsPtr (2 * je.length), jnLenCell ↦ 0])
    fun lJoin0 hlJoin0 => ?_
  sep_apply (show Assn.block jnPairsPtr (2 * je.length) =
      Assn.list jnPairsPtr (edgeCells []) * Assn.block (jnPairsPtr + 2 * ([] : List (ℕ × ℕ)).length) (2 * je.length - 2 * ([] : List (ℕ × ℕ)).length) by
    simp [edgeCells, Assn.list_nil])
  sep_step -- rM := mem[jPtr]
  have hrM_eq : rM = je.length := ‹rM = _›
  subst hrM_eq
  sep_step -- j := 0
  wr_set perStep := markUsedCost + pushPairCost + 65
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let j := st.1; let eid_ := st.2.1; let sup_ := st.2.2.1; let oe_ := st.2.2.2.1; let pi_ := st.2.2.2.2.1; let x_ := st.2.2.2.2.2
      let cur := scanJoinsFold eSup eOrig je j (uMark0, uListP0, lJoin0, [])
      ⟨[jPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell, lJoinPtr, jnPairsPtr, jnLenCell,
        je.length, j, eid_, sup_, oe_, pi_, x_],
       j ≤ je.length,
       (je.length - j) * perStep + 25,
       [Assn.list jPtr (encList je), Assn.list eSupPtr eSup, Assn.list eOrigPtr eOrig,
        Assn.list usedMarkPtr cur.1, Assn.list usedListPtr cur.2.1,
        Assn.block (usedListPtr + cur.2.1.length) (c - cur.2.1.length),
        cntCell ↦ cur.2.1.length,
        Assn.list lJoinPtr cur.2.2.1,
        Assn.list jnPairsPtr (edgeCells cur.2.2.2),
        Assn.block (jnPairsPtr + 2 * cur.2.2.2.length) (2 * je.length - 2 * cur.2.2.2.length),
        jnLenCell ↦ cur.2.2.2.length]⟩)
    (fun st => je.length - st.1)
    from (0, 0, 0, 0, 0, 0)
    with ⟨j, eid_, sup_, oe_, pi_, x_⟩
  · have hj_lt : j < je.length := by wr_omega
    wr_set cur := scanJoinsFold eSup eOrig je j (uMark0, uListP0, lJoin0, [])
    have hcur_pr := scanJoinsFold_preserves (eOrig := eOrig) (jnPairs := []) hsLen hsLt hje hlJoin0 hused0 j (by wr_omega)
    have hcur_used : UsedStateValid c cur.1 cur.2.1 := hcur_pr.1
    have hcur_ljLen : cur.2.2.1.length = je.length := hcur_pr.2.1
    have hcur_jpLe : cur.2.2.2.length ≤ j := by
      rw [hcur_pr.2.2.2.1, List.nil_append, List.length_map]
      have := List.length_filter_le (fun k => eSup.getD (je.getD k 0) 0 != 0) (List.range j)
      simpa using this
    wr_set eid := je.getD j 0
    have heid_lt : eid < jm := by dsimp only [eid]; rw [List.getD_eq_getElem _ _ hj_lt]; exact hje _ (List.getElem_mem hj_lt)
    have henc_get : (encList je)[j + 1]'(by simp [encList]; wr_omega) = eid :=
      (List.getD_eq_getElem _ _ hj_lt).symm
    have hsup_get : eSup[eid]'(by wr_omega) = eSup.getD eid 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hmulZ : ((je.length : ℤ) - (j : ℤ)) * (perStep : ℤ) =
        (perStep : ℤ) + ((je.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (perStep : ℤ) := by
      push_cast; ring
    sep_step -- eid := mem[jPtr + 1 + j]
    have heid1_eq : eid_1 = eid := by rw [‹eid_1 = _›]; exact henc_get
    subst heid1_eq
    sep_step -- sup := mem[eSupPtr + eid]
    sep_step -- if sup == 0
    · have hs0 : eSup.getD eid 0 = 0 := by rw [← hsup_get]; exact ‹_›
      have ho_get : eOrig[eid]'(by wr_omega) = eOrig.getD eid 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; sep_step -- oe := mem[eOrigPtr + eid]
      sep_step -- mem[lJoinPtr + j] := oe
      sep_step -- j := j + 1
      all_goals
        try rw [ho_get]
        try (simp only [scanJoinsFold]; dsimp only [eid, cur] at hs0 ⊢; simp only [hs0, beq_self_eq_true, ↓reduceIte])
        try sep_entail
        try (dsimp only [perStep] at hmulZ ⊢; wr_omega)
    · have hsne : eSup.getD eid 0 ≠ 0 := by rw [← hsup_get]; exact ‹_›
      have hpi_lt : eSup.getD eid 0 - 1 < c := hsLt eid heid_lt hsne
      sep_step; sep_step -- pi := sup - 1
      sep_step; sep_step from (c, eSup[eid]'(by wr_omega) - 1, cur.1, cur.2.1) -- markUsedP
      sep_step from (je.length, eSup[eid]'(by wr_omega) - 1, j, cur.2.2.2) -- pushPairP
      sep_step -- j := j + 1
      all_goals
        try rw [hsup_get]
        try (simp only [scanJoinsFold]; dsimp only [eid, cur] at hsne ⊢; simp only [beq_false_of_ne hsne, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton])
        try sep_entail
        try (dsimp only [perStep] at hmulZ ⊢; wr_omega)
  · have hj_eq : j = je.length := by wr_omega
    subst hj_eq
    sep_step -- return 0
  · dsimp only [perStep]; unfold scanJoinEdgesCost markUsedCost pushPairCost
    simp only [scanJoinsFold, List.length_nil]; push_cast; sep_entail

end MinorDecomp
