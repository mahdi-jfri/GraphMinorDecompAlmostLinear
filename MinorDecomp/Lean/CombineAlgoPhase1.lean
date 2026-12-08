module

public import MinorDecomp.Lean.CombineAlgoDefs
import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1 and low-level helpers for Main Lemma 4.8

This file implements and proves three linear-time helper procedures for **Korhonen, Main Lemma 4.8**:

* `combineComputeOff`: scans `0 .. S.nodeNext - 1` to fill `nodeOff[t] = combineOffAt S tds t`
  for every active internal node `t`, and returns `N_bag = combineOffAt S tds S.nodeNext`,
  in time `O(S.nodeNext + 1)`.
* `combineMarkVerts` and `combineClearVerts`: write `gMark[vMap[u]] := u` and restore
  `gMark[vMap[u]] := 0` for `u = 0 .. n_t - 1`, each in time `O(n_t + 1)`.
* `combineReadAdh`: traverses an adhesion SLL `S.teAdhSlots te`, maps each global vertex through
  `gMark` into `adhBuf`, and returns its length, in time `O(|adh(te)| + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Phase 1: `combineComputeOff` (`O(S.nodeNext + 1)`) -/

/-- Compute `nodeOff[t]` for every active internal node `t < nodeNext` and return `N_bag`. -/
wram_def combineComputeOff (nActiveP, nIsLeafP, tdDescP, nodeOffP, nodeNext) {
  cur := 0
  t := 0
  while t < nodeNext {
    act := mem[nActiveP + t]
    if act == 1 {
      lf := mem[nIsLeafP + t]
      if lf == 0 {
        mem[nodeOffP + t] := cur
        dP := mem[tdDescP + t]
        kt := mem[dP + 1]
        cur := cur + kt
      }
    }
    t := t + 1
  }
  return cur
}

/-- Input bundle for `combineComputeOff`. -/
structure CombineOffIn where
  S : SBDState
  tds : ℕ → TorsoTDData
  nodeOff0 : List ℕ

/-- Pure state of `nodeOff` after scanning indices `< t`. -/
def combineOffList (S : SBDState) (tds : ℕ → TorsoTDData) (off0 : List ℕ) : ℕ → List ℕ
  | 0 => off0
  | t + 1 =>
    if combineIsInt S t = true then
      (combineOffList S tds off0 t).set t (combineOffAt S tds t)
    else
      combineOffList S tds off0 t

lemma combineOffList_length (S : SBDState) (tds : ℕ → TorsoTDData) (off0 : List ℕ) (t : ℕ) :
    (combineOffList S tds off0 t).length = off0.length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold combineOffList
    split_ifs <;> simp [ih]

lemma combineOffList_getD (S : SBDState) (tds : ℕ → TorsoTDData) (off0 : List ℕ)
    {m t : ℕ} (ht : t < m) (hcap : m ≤ off0.length) (hint : combineIsInt S t = true) :
    (combineOffList S tds off0 m).getD t 0 = combineOffAt S tds t := by
  induction m with
  | zero => wr_omega
  | succ m ih =>
    unfold combineOffList
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · split_ifs with hm
      · rw [hg_getD_set_ne (by wr_omega : m ≠ t)]
        exact ih hlt (by wr_omega)
      · exact ih hlt (by wr_omega)
    · rw [ite_eq_left hint]
      exact hg_getD_set_self (by rw [combineOffList_length]; wr_omega)

/-- Specification of `combineComputeOff`. -/
def combineComputeOffSpec (w : ℕ) : Spec CombineOffIn where
  pre := fun x args => ⨆ (nActP : ℕ) (nLeafP : ℕ) (tdP : ℕ) (offP : ℕ),
    ⌜args = [nActP, nLeafP, tdP, offP, x.S.nodeNext] ∧
      x.S.StructValid ∧ x.S.nodeNext ≤ x.nodeOff0.length ∧
      (∀ t < x.S.nodeNext, combineIsInt x.S t = true → (x.tds t).AddrsOk w) ∧
      combineOffAt x.S x.tds x.S.nodeNext < 2 ^ w ∧
      1 < 2 ^ w ∧
      nActP + x.S.capN < 2 ^ w ∧ nLeafP + x.S.capN < 2 ^ w ∧
      tdP + x.S.nodeNext < 2 ^ w ∧ offP + x.nodeOff0.length < 2 ^ w⌝ *
    Assn.list nActP x.S.nActive * Assn.list nLeafP x.S.nIsLeaf *
    Assn.list tdP (combineTDDescList x.S x.tds) *
    torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
    Assn.list offP x.nodeOff0
  post := fun x args r => ⨆ (nActP : ℕ) (nLeafP : ℕ) (tdP : ℕ) (offP : ℕ),
    ⌜args = [nActP, nLeafP, tdP, offP, x.S.nodeNext] ∧
      r = combineOffAt x.S x.tds x.S.nodeNext⌝ *
    Assn.list nActP x.S.nActive * Assn.list nLeafP x.S.nIsLeaf *
    Assn.list tdP (combineTDDescList x.S x.tds) *
    torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
    Assn.list offP (combineOffList x.S x.tds x.nodeOff0 x.S.nodeNext)

theorem combineComputeOff_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some combineComputeOff) :
    Meets w p f ((combineComputeOffSpec w).withCost fun x _ => 60 * x.S.nodeNext + 30) := by
  sep_enter x with hSV hoffLen hAd hOffW h1W hA1 hA2 hA3 hA4
  sep_step; sep_step
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[nActP, nLeafP, tdP, offP, x.S.nodeNext, combineOffAt x.S x.tds q.1, q.1,
        q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2],
      q.1 ≤ x.S.nodeNext,
      60 * (x.S.nodeNext - q.1) + 10,
      [Assn.list nActP x.S.nActive, Assn.list nLeafP x.S.nIsLeaf,
       Assn.list tdP (combineTDDescList x.S x.tds),
       torsoTDPrefixAssn x.S x.tds x.S.nodeNext,
       Assn.list offP (combineOffList x.S x.tds x.nodeOff0 q.1)]⟩ : SInv))
    (fun q => x.S.nodeNext - q.1)
    from (0, 0, 0, 0, 0)
    with ⟨t, act_r, lf_r, dP_r, kt_r⟩
  · have ht_cap : t < x.S.capN := lt_of_lt_of_le hcond hSV.nodeNext_le
    have hact_len : t < x.S.nActive.length := by rw [hSV.len_nActive]; exact ht_cap
    have hlf_len : t < x.S.nIsLeaf.length := by rw [hSV.len_nIsLeaf]; exact ht_cap
    have htd_len : t < (combineTDDescList x.S x.tds).length := by simp [combineTDDescList, hcond]
    have hoff_l : t < (combineOffList x.S x.tds x.nodeOff0 t).length := by
      rw [combineOffList_length]; wr_omega
    sep_step -- act := mem[nActP + t]
    rw [← List.getD_eq_getElem x.S.nActive 0 hact_len] at hact
    subst hact
    sep_step -- if act == 1
    · have hact1 : x.S.nActive.getD t 0 = 1 := hcond_1
      sep_step; sep_step -- seq_assoc; lf := mem[nLeafP + t]
      rw [← List.getD_eq_getElem x.S.nIsLeaf 0 hlf_len] at hlf
      subst hlf
      sep_step -- if lf == 0
      · have hlf0 : x.S.nIsLeaf.getD t 0 = 0 := hcond_2
        have hint : combineIsInt x.S t = true := (combineIsInt_eq_true x.S t).mpr ⟨hact1, hlf0⟩
        have hAdt := hAd t hcond hint
        have hsucc_off := combineOffAt_succ x.S x.tds t
        rw [ite_eq_left hint] at hsucc_off
        have hmono : combineOffAt x.S x.tds (t + 1) ≤ combineOffAt x.S x.tds x.S.nodeNext :=
          combineIntSum_mono x.S (fun u => (x.tds u).Dt.k) (by wr_omega)
        have hcur_w : combineOffAt x.S x.tds t + (x.tds t).Dt.k < 2 ^ w := by wr_omega
        sep_apply torsoTDPrefixAssn_split x.S x.tds hcond hint
        sep_apply torsoTDAssn_unfold (x.tds t)
        sep_apply torsoTD_descList_eq (x.tds t).layout (x.tds t).Pt.n (x.tds t).Dt.k (x.tds t).Dt.treeEdges.length
        sep_step; sep_step; sep_step; sep_step -- seq_assoc; store; seq_assoc; dP := mem[tdP + t]
        have hdP_val : (combineTDDescList x.S x.tds)[t]'htd_len = (x.tds t).layout.descP := by
          simp [combineTDDescList]
        rw [hdP_val] at hdP
        subst hdP
        sep_step; sep_step -- seq_assoc; kt := mem[dP + 1]
        sep_step -- cur := cur + kt
        sep_apply (torsoTD_descList_eq (x.tds t).layout (x.tds t).Pt.n (x.tds t).Dt.k (x.tds t).Dt.treeEdges.length).symm
        sep_apply (torsoTDAssn_unfold (x.tds t)).symm
        sep_apply (torsoTDPrefixAssn_split x.S x.tds hcond hint).symm
        have hlist_eq : (combineOffList x.S x.tds x.nodeOff0 t).set t (combineOffAt x.S x.tds t) =
            combineOffList x.S x.tds x.nodeOff0 (t + 1) := by
          simp only [combineOffList, hint, ↓reduceIte]
        subst hkt; subst hcur
        rw [hlist_eq, ← hsucc_off]
        sep_run
      · have hlf_ne : x.S.nIsLeaf.getD t 0 ≠ 0 := hcond_2
        have hnint : combineIsInt x.S t ≠ true := by
          rw [ne_eq, combineIsInt_eq_true]; exact fun h => hlf_ne h.2
        have hsucc_off : combineOffAt x.S x.tds (t + 1) = combineOffAt x.S x.tds t := by
          rw [combineOffAt_succ, ite_eq_right hnint, Nat.add_zero]
        have hlist_eq : combineOffList x.S x.tds x.nodeOff0 (t + 1) =
            combineOffList x.S x.tds x.nodeOff0 t := by
          simp only [combineOffList, ite_eq_right hnint]
        rw [← hsucc_off, ← hlist_eq]
        sep_run
    · have hact_ne : x.S.nActive.getD t 0 ≠ 1 := hcond_1
      have hnint : combineIsInt x.S t ≠ true := by
        rw [ne_eq, combineIsInt_eq_true]; exact fun h => hact_ne h.1
      have hsucc_off : combineOffAt x.S x.tds (t + 1) = combineOffAt x.S x.tds t := by
        rw [combineOffAt_succ, ite_eq_right hnint, Nat.add_zero]
      have hlist_eq : combineOffList x.S x.tds x.nodeOff0 (t + 1) =
          combineOffList x.S x.tds x.nodeOff0 t := by
        simp only [combineOffList, ite_eq_right hnint]
      rw [← hsucc_off, ← hlist_eq]
      sep_run
  · have ht_eq : t = x.S.nodeNext := by wr_omega
    subst ht_eq
    sep_run

/-! ## Marking and clearing `gMark` on one torso (`O(n_t + 1)`) -/

/-- Write `gMark[vMap[u]] := u` for `u = 0 .. len - 1`. -/
wram_def combineMarkVerts (vMapP, gMarkP, len) {
  for u in 0 .. len {
    gv := mem[vMapP + u]
    mem[gMarkP + gv] := u
  }
  return 0
}

/-- Restore `gMark[vMap[u]] := 0` for `u = 0 .. len - 1`. -/
wram_def combineClearVerts (vMapP, gMarkP, len) {
  for u in 0 .. len {
    gv := mem[vMapP + u]
    mem[gMarkP + gv] := 0
  }
  return 0
}

/-- Pure list after marking `gMark[vMap[j]] := j` for `j < u`. -/
def markVertsPre (vMap gMark : List ℕ) : ℕ → List ℕ
  | 0 => gMark
  | u + 1 => (markVertsPre vMap gMark u).set (vMap.getD u 0) u

lemma markVertsPre_length (vMap gMark : List ℕ) (u : ℕ) :
    (markVertsPre vMap gMark u).length = gMark.length := by
  induction u with
  | zero => rfl
  | succ u ih => simp [markVertsPre, ih]

lemma markVertsPre_getD_mem {vMap gMark : List ℕ}
    (hinj : Set.InjOn (fun j => vMap.getD j 0) (Finset.range vMap.length))
    (hlt : ∀ j < vMap.length, vMap.getD j 0 < gMark.length)
    {m j : ℕ} (hj : j < m) (hm : m ≤ vMap.length) :
    (markVertsPre vMap gMark m).getD (vMap.getD j 0) 0 = j := by
  induction m with
  | zero => wr_omega
  | succ m ih =>
    unfold markVertsPre
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | rfl
    · have hne : vMap.getD m 0 ≠ vMap.getD j 0 := fun heq =>
        by have := hinj (Finset.mem_range.mpr (by wr_omega)) (Finset.mem_range.mpr (by wr_omega)) heq; wr_omega
      rw [hg_getD_set_ne hne]
      exact ih hlt' (by wr_omega)
    · exact hg_getD_set_self (by rw [markVertsPre_length]; exact hlt j (by wr_omega))

lemma markVertsPre_getD_other {vMap gMark : List ℕ} {m gv : ℕ}
    (hnot : ∀ j < m, vMap.getD j 0 ≠ gv) :
    (markVertsPre vMap gMark m).getD gv 0 = gMark.getD gv 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold markVertsPre
    rw [hg_getD_set_ne (hnot m (Nat.lt_succ_self m))]
    exact ih fun j hj => hnot j (Nat.lt_succ_of_lt hj)

/-- Pure list after clearing `gMark[vMap[j]] := 0` for `j < u`. -/
def clearVertsPre (vMap gMark : List ℕ) : ℕ → List ℕ
  | 0 => gMark
  | u + 1 => (clearVertsPre vMap gMark u).set (vMap.getD u 0) 0

lemma clearVertsPre_length (vMap gMark : List ℕ) (u : ℕ) :
    (clearVertsPre vMap gMark u).length = gMark.length := by
  induction u with
  | zero => rfl
  | succ u ih => simp [clearVertsPre, ih]

lemma clearVertsPre_of_markVertsPre {vMap : List ℕ} {cap : ℕ} :
    clearVertsPre vMap (markVertsPre vMap (List.replicate cap 0) vMap.length) vMap.length =
      List.replicate cap 0 := by
  apply List.ext_getElem
  · rw [clearVertsPre_length, markVertsPre_length, List.length_replicate]
  · intro i hi1 hi2
    rw [List.getElem_replicate]
    rw [List.getElem_eq_getD 0]
    have hzero : ∀ m ≤ vMap.length,
        (∀ j, m ≤ j → j < vMap.length → vMap.getD j 0 ≠ i) →
        (clearVertsPre vMap (markVertsPre vMap (List.replicate cap 0) vMap.length) m).getD i 0 = 0 := by
      intro m hm htail
      induction m with
      | zero =>
        change (markVertsPre vMap (List.replicate cap 0) vMap.length).getD i 0 = 0
        rw [markVertsPre_getD_other (fun j hj => htail j (Nat.zero_le _) hj)]
        rw [List.getD_eq_getElem (List.replicate cap 0) 0 hi2, List.getElem_replicate]
      | succ m ih =>
        unfold clearVertsPre
        by_cases heq : vMap.getD m 0 = i
        · rw [heq]; exact hg_getD_set_self (by rw [clearVertsPre_length, markVertsPre_length, List.length_replicate]; simpa using hi2)
        · rw [hg_getD_set_ne heq]
          exact ih (by wr_omega) fun j hj1 hj2 => by
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt'
            · exact heq
            · exact htail j (by wr_omega) hj2
    exact hzero vMap.length le_rfl fun j hj1 hj2 => by wr_omega

def combineMarkVertsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (vMap, cap) args => ⨆ (vMapP : ℕ) (gMarkP : ℕ),
    ⌜args = [vMapP, gMarkP, vMap.length] ∧
      (∀ u < vMap.length, vMap.getD u 0 < cap) ∧
      1 < 2 ^ w ∧ vMapP + vMap.length < 2 ^ w ∧ gMarkP + cap < 2 ^ w⌝ *
    Assn.list vMapP vMap * Assn.list gMarkP (List.replicate cap 0)
  post := fun (vMap, cap) args r => ⨆ (vMapP : ℕ) (gMarkP : ℕ),
    ⌜args = [vMapP, gMarkP, vMap.length] ∧ r = 0⌝ *
    Assn.list vMapP vMap * Assn.list gMarkP (markVertsPre vMap (List.replicate cap 0) vMap.length)

theorem combineMarkVerts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some combineMarkVerts) :
    Meets w p f ((combineMarkVertsSpec w).withCost fun x _ => 40 * x.1.length + 25) := by
  sep_enter ⟨vMap, cap⟩ with hlt h1W hvP hgP
  sep_for (fun u (gv : ℕ) =>
    ⟨[vMapP, gMarkP, vMap.length, u, gv], u ≤ vMap.length,
      25 * (vMap.length - u) + 5,
      [Assn.list vMapP vMap, Assn.list gMarkP (markVertsPre vMap (List.replicate cap 0) u)]⟩) with gv
  · have hv_eq : vMap[u]'hhi = vMap.getD u 0 := (List.getD_eq_getElem vMap 0 hhi).symm
    have hgv_lt : vMap.getD u 0 < (markVertsPre vMap (List.replicate cap 0) u).length := by
      rw [markVertsPre_length, List.length_replicate]; exact hlt u hhi
    sep_step
    rw [hv_eq]
    sep_step
  · sep_run

def combineClearVertsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (vMap, cap) args => ⨆ (vMapP : ℕ) (gMarkP : ℕ),
    ⌜args = [vMapP, gMarkP, vMap.length] ∧
      (∀ u < vMap.length, vMap.getD u 0 < cap) ∧
      1 < 2 ^ w ∧ vMapP + vMap.length < 2 ^ w ∧ gMarkP + cap < 2 ^ w⌝ *
    Assn.list vMapP vMap * Assn.list gMarkP (markVertsPre vMap (List.replicate cap 0) vMap.length)
  post := fun (vMap, cap) args r => ⨆ (vMapP : ℕ) (gMarkP : ℕ),
    ⌜args = [vMapP, gMarkP, vMap.length] ∧ r = 0⌝ *
    Assn.list vMapP vMap * Assn.list gMarkP (List.replicate cap 0)

theorem combineClearVerts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some combineClearVerts) :
    Meets w p f ((combineClearVertsSpec w).withCost fun x _ => 40 * x.1.length + 25) := by
  sep_enter ⟨vMap, cap⟩ with hlt h1W hvP hgP
  sep_for (fun u (gv : ℕ) =>
    ⟨[vMapP, gMarkP, vMap.length, u, gv], u ≤ vMap.length,
      25 * (vMap.length - u) + 5,
      [Assn.list vMapP vMap,
       Assn.list gMarkP (clearVertsPre vMap (markVertsPre vMap (List.replicate cap 0) vMap.length) u)]⟩) with gv
  · have hv_eq : vMap[u]'hhi = vMap.getD u 0 := (List.getD_eq_getElem vMap 0 hhi).symm
    have hgv_lt : vMap.getD u 0 < (clearVertsPre vMap (markVertsPre vMap (List.replicate cap 0) vMap.length) u).length := by
      rw [clearVertsPre_length, markVertsPre_length, List.length_replicate]; exact hlt u hhi
    sep_step
    rw [hv_eq]
    sep_step
  · rw [clearVertsPre_of_markVertsPre]
    sep_run

/-! ## Reading one adhesion SLL mapped through `gMark` (`O(|adh| + 1)`) -/

/-- Traverse the adhesion SLL starting at `head` (`aVert`, `aNext`), map each vertex through
`gMark`, store the mapped list at `dst`, and return its length. -/
wram_def combineReadAdh (aVertP, aNextP, gMarkP, head, dstP) {
  s := head
  len := 0
  while 0 < s {
    gv := mem[aVertP + s]
    lv := mem[gMarkP + gv]
    mem[dstP + len] := lv
    len := len + 1
    s := mem[aNextP + s]
  }
  return len
}

/-- Input bundle for `combineReadAdh`. -/
structure CombineReadAdhIn where
  aVert : List ℕ
  aNext : List ℕ
  gMark : List ℕ
  head : ℕ
  slots : List ℕ
  dst0 : List ℕ

def combineReadAdhSpec (w : ℕ) : Spec CombineReadAdhIn where
  pre := fun x args => ⨆ (aVertP : ℕ) (aNextP : ℕ) (gMarkP : ℕ) (dstP : ℕ),
    ⌜args = [aVertP, aNextP, gMarkP, x.head, dstP] ∧
      ValidSLL x.head x.aNext x.aVert.length x.slots ∧
      x.aNext.length = x.aVert.length ∧
      x.slots.length ≤ x.dst0.length ∧
      (∀ s ∈ x.slots, x.aVert.getD s 0 < x.gMark.length) ∧
      1 < 2 ^ w ∧
      aVertP + x.aVert.length < 2 ^ w ∧ aNextP + x.aNext.length < 2 ^ w ∧
      gMarkP + x.gMark.length < 2 ^ w ∧ dstP + x.dst0.length < 2 ^ w⌝ *
    Assn.list aVertP x.aVert * Assn.list aNextP x.aNext *
    Assn.list gMarkP x.gMark * Assn.list dstP x.dst0
  post := fun x args r => ⨆ (aVertP : ℕ) (aNextP : ℕ) (gMarkP : ℕ) (dstP : ℕ) (dst' : List ℕ),
    ⌜args = [aVertP, aNextP, gMarkP, x.head, dstP] ∧
      r = x.slots.length ∧
      dst'.length = x.dst0.length ∧
      dst'.take x.slots.length = x.slots.map (fun s => x.gMark.getD (x.aVert.getD s 0) 0)⌝ *
    Assn.list aVertP x.aVert * Assn.list aNextP x.aNext *
    Assn.list gMarkP x.gMark * Assn.list dstP dst'

theorem combineReadAdh_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some combineReadAdh) :
    Meets w p f ((combineReadAdhSpec w).withCost fun x _ => 45 * x.slots.length + 25) := by
  sep_enter x with hSLL hlenA hdstLen hgvLt h1W hA1 hA2 hA3 hA4
  sep_step; sep_step
  sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[aVertP, aNextP, gMarkP, x.head, dstP,
        if q.1 < x.slots.length then x.slots.getD q.1 0 else 0, q.1, q.2.2.1, q.2.2.2],
      q.1 ≤ x.slots.length ∧ q.2.1.length = x.dst0.length ∧
        q.2.1.take q.1 = (x.slots.take q.1).map (fun s => x.gMark.getD (x.aVert.getD s 0) 0),
      45 * (x.slots.length - q.1) + 10,
      [Assn.list aVertP x.aVert, Assn.list aNextP x.aNext,
       Assn.list gMarkP x.gMark, Assn.list dstP q.2.1]⟩ : SInv))
    (fun q => x.slots.length - q.1)
    from (0, x.dst0, 0, 0)
    with ⟨i, dstCur, gv_r, lv_r⟩
  · have hi_lt : i < x.slots.length := by
      by_contra hge
      rw [ite_eq_right hge] at hcond
      wr_omega
    rw [ite_eq_left hi_lt]
    wr_set s := x.slots.getD i 0
    have hs_mem : s ∈ x.slots := by
      dsimp only [s]; rw [List.getD_eq_getElem x.slots 0 hi_lt]; exact List.getElem_mem hi_lt
    have hs_bd := hSLL.bounds s hs_mem
    have hs_ltV : s < x.aVert.length := hs_bd.2
    have hs_ltN : s < x.aNext.length := by wr_omega
    have hgv_eq : x.aVert[s]'hs_ltV = x.aVert.getD s 0 := (List.getD_eq_getElem x.aVert 0 hs_ltV).symm
    have hgv_lt : x.aVert.getD s 0 < x.gMark.length := hgvLt s hs_mem
    have hlv_eq : x.gMark[x.aVert.getD s 0]'hgv_lt = x.gMark.getD (x.aVert.getD s 0) 0 :=
      (List.getD_eq_getElem x.gMark 0 hgv_lt).symm
    have hi_dst : i < dstCur.length := by wr_omega
    have hnxt_eq : x.aNext[s]'hs_ltN = if i + 1 < x.slots.length then x.slots.getD (i + 1) 0 else 0 := by
      rw [← List.getD_eq_getElem x.aNext 0 hs_ltN]
      by_cases hnext : i + 1 < x.slots.length
      · rw [ite_eq_left hnext]
        have hstep := hSLL.step i hnext
        dsimp only [s]
        rw [List.getD_eq_getElem x.slots 0 hi_lt, List.getD_eq_getElem x.slots 0 hnext]
        exact hstep
      · rw [ite_eq_right hnext]
        have hne : x.slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
        have hlast_eq : x.slots.getLast hne = s := by
          rw [List.getLast_eq_getElem]
          dsimp only [s]
          rw [List.getD_eq_getElem x.slots 0 hi_lt]
          congr 1; wr_omega
        rw [← hlast_eq]
        exact hSLL.last_zero hne
    sep_step -- gv := mem[aVertP + s]
    rw [hgv_eq] at hgv; subst hgv
    sep_step -- lv := mem[gMarkP + gv]
    rw [hlv_eq] at hlv; subst hlv
    sep_step -- mem[dstP + i] := lv
    sep_step -- len := len + 1
    sep_step -- s := mem[aNextP + s]
    have htake_next : (dstCur.set i (x.gMark.getD (x.aVert.getD s 0) 0)).take (i + 1) =
        (x.slots.take (i + 1)).map (fun s => x.gMark.getD (x.aVert.getD s 0) 0) := by
      have hi_set : i < (dstCur.set i (x.gMark.getD (x.aVert.getD s 0) 0)).length := by
        rw [List.length_set]; exact hi_dst
      rw [List.take_add_one, List.getElem?_eq_getElem hi_set,
        List.getElem_set_self hi_set, Option.toList_some, List.take_set_of_le (le_refl i), hinv_2]
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
        List.map_append, List.map_singleton]
      congr 2; dsimp only [s]; rw [List.getD_eq_getElem x.slots 0 hi_lt]
    exact htake_next
  · have hi_eq : i = x.slots.length := by
      by_contra hne
      have hlt : i < x.slots.length := by wr_omega
      rw [ite_eq_left hlt] at hcond
      have hs_mem : x.slots.getD i 0 ∈ x.slots := by
        rw [List.getD_eq_getElem x.slots 0 hlt]; exact List.getElem_mem hlt
      have := (hSLL.bounds _ hs_mem).1
      wr_omega
    subst hi_eq
    have htake_full : dstCur.take x.slots.length =
        x.slots.map (fun s => x.gMark.getD (x.aVert.getD s 0) 0) := by
      simpa [List.take_length] using hinv_2
    sep_run
  · have hhead : x.head = if 0 < x.slots.length then x.slots.getD 0 0 else 0 := by
      have hh := hSLL.head_eq
      rcases hslots : x.slots with _ | ⟨hd, tl⟩
      · simp [hh, hslots]
      · simp [hh, hslots]
    rw [← hhead]

end MinorDecomp
