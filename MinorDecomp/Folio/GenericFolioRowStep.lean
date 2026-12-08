module

public import MinorDecomp.Folio.GenericFolioEdgeSub
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime row-table single-assignment step (`gfGenRowTableStep`)

This file defines the pure `rowSpecsPrefix` / `rowSpecsForAssign` helpers and verifies the
straight-line single-assignment step `gfGenRowTableStep` called inside `gfGenRowTableRN`
(`MinorDecomp.Folio.GenericFolioRowRN`).
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Pure row-spec slice for one `rN ≤ k + δ` and one `assign`. -/
def rowSpecsForAssign (k δ rN : ℕ) (hrN : rN ≤ k + δ) (assign : List ℕ) : List (RowSpec k δ) :=
  if hdet : ((List.range rN).filter fun u =>
      ((List.range k).filter fun i => assign.getD i rN == u).isEmpty).length ≤ δ then
    (allSublists (allPairs rN)).attach.map fun ⟨es, hes⟩ =>
      mkRowSpec k δ rN hrN assign es hdet (mem_allSublists_iff.mp hes)
  else []

lemma rowSpecsForAssign_flatMap_eq (k δ rN : ℕ) (hrN : rN ≤ k + δ) (assign : List ℕ) :
    (rowSpecsForAssign k δ rN hrN assign).flatMap RowSpec.encodeFlat =
      if ((List.range rN).filter fun u =>
          ((List.range k).filter fun i => assign.getD i rN == u).isEmpty).length ≤ δ then
        emitEdgeSubsetsWords (encLists (rowConsList k rN assign)) (allPairs rN)
      else [] := by
  unfold rowSpecsForAssign emitEdgeSubsetsWords
  split_ifs with hdet
  · rw [List.flatMap_map]
    have hgo : ∀ (ls : List (List (ℕ × ℕ))) (hls : ∀ es ∈ ls, es.Sublist (allPairs rN)),
        (ls.attach.flatMap fun ⟨es, hes⟩ => (mkRowSpec k δ rN hrN assign es hdet (hls es hes)).encodeFlat) =
          ls.flatMap fun es => encLists (rowConsList k rN assign) ++ es.length :: es.flatMap (fun e => [e.1, e.2]) := by
      intro ls hls; induction ls with
      | nil => simp
      | cons a t ih =>
        simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
        congr 1
        exact ih (fun es hes => hls es (List.mem_cons_of_mem _ hes))
    exact hgo (allSublists (allPairs rN)) (fun es hes => mem_allSublists_iff.mp hes)
  · simp

lemma rowSpecsForAssign_length_eq (k δ rN : ℕ) (hrN : rN ≤ k + δ) (assign : List ℕ) :
    (rowSpecsForAssign k δ rN hrN assign).length =
      if ((List.range rN).filter fun u =>
          ((List.range k).filter fun i => assign.getD i rN == u).isEmpty).length ≤ δ then
        (allSublists (allPairs rN)).length
      else 0 := by
  unfold rowSpecsForAssign
  split_ifs <;> simp

/-- Prefix of `allCanonicalRowSpecs k δ` for `rN < rLim`. -/
def rowSpecsPrefix (k δ rLim : ℕ) : List (RowSpec k δ) :=
  (List.range rLim).flatMap fun rN =>
    if hrN : rN ≤ k + δ then
      (allLists (rN + 1) k).flatMap fun assign => rowSpecsForAssign k δ rN hrN assign
    else []

lemma rowSpecsPrefix_full (k δ : ℕ) :
    rowSpecsPrefix k δ (k + δ + 1) = allCanonicalRowSpecs k δ := by
  unfold rowSpecsPrefix allCanonicalRowSpecs
  have hgo : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x ≤ k + δ),
      (l.flatMap fun rN => if hrN : rN ≤ k + δ then (allLists (rN + 1) k).flatMap (rowSpecsForAssign k δ rN hrN) else []) =
      (l.attach.flatMap fun ⟨rN, hrN⟩ => (allLists (rN + 1) k).flatMap (rowSpecsForAssign k δ rN (hl rN hrN))) := by
    intro l hl; induction l with
    | nil => simp
    | cons a t ih =>
      have ha : a ≤ k + δ := hl a (List.mem_cons_self ..)
      simp only [List.flatMap_cons, List.attach_cons, List.flatMap_map, ha, ↓reduceDIte]
      congr 1
      exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  exact hgo (List.range (k + δ + 1)) (fun x hx => by have := List.mem_range.mp hx; wr_omega)

lemma rowSpecsPrefix_succ (k δ rN : ℕ) (hrN : rN ≤ k + δ) :
    rowSpecsPrefix k δ (rN + 1) =
      rowSpecsPrefix k δ rN ++
        (allLists (rN + 1) k).flatMap (rowSpecsForAssign k δ rN hrN) := by
  unfold rowSpecsPrefix
  simp [List.range_succ, List.flatMap_append, hrN]

lemma rowSpecsPrefix_take_bounds (k δ rN : ℕ) (hrN : rN ≤ k + δ) (j : ℕ) :
    ((rowSpecsPrefix k δ rN ++ ((allLists (rN + 1) k).take j).flatMap (rowSpecsForAssign k δ rN hrN)).flatMap
        RowSpec.encodeFlat).length ≤ (rowTable k δ).length ∧
    (rowSpecsPrefix k δ rN ++ ((allLists (rN + 1) k).take j).flatMap (rowSpecsForAssign k δ rN hrN)).length ≤
        (allCanonicalRowSpecs k δ).length := by
  have hsub1 : (rowSpecsPrefix k δ rN ++ ((allLists (rN + 1) k).take j).flatMap (rowSpecsForAssign k δ rN hrN)).Sublist
      (rowSpecsPrefix k δ (rN + 1)) := by
    rw [rowSpecsPrefix_succ k δ rN hrN]
    exact List.Sublist.append (List.Sublist.refl _) ((List.take_sublist j _).flatMap _)
  have hsub2 : (rowSpecsPrefix k δ (rN + 1)).Sublist (allCanonicalRowSpecs k δ) := by
    rw [← rowSpecsPrefix_full k δ]
    have hgo : ∀ m, rN + 1 ≤ m → m ≤ k + δ + 1 → (rowSpecsPrefix k δ (rN + 1)).Sublist (rowSpecsPrefix k δ m) := by
      intro m; induction m with
      | zero => intro h _; wr_omega
      | succ m ihm =>
        intro hle hm
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · rw [rowSpecsPrefix_succ k δ m (by wr_omega)]
          exact (ihm (by wr_omega) (by wr_omega)).trans (List.sublist_append_left _ _)
    exact hgo (k + δ + 1) (by wr_omega) le_rfl
  have hsub := hsub1.trans hsub2
  exact ⟨(hsub.flatMap RowSpec.encodeFlat).length_le, hsub.length_le⟩

lemma allLists_mem_info {b len : ℕ} {l : List ℕ} (hl : l ∈ allLists b len) :
    l.length = len ∧ ∀ x ∈ l, x < b := by
  induction len generalizing l with
  | zero => simp [allLists] at hl; subst hl; simp
  | succ len ihl =>
    simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map] at hl
    rcases hl with ⟨a, ha, t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := ihl ht
    exact ⟨by simp [h1], fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [ha, h2 x hx]⟩

/-- Straight-line single-assignment step for `gfGenRowTableRN`: emits all edge-subset rows for
the current `assign`, updates `outMeta[0..1]`, advances `assign` via `odomP`, and returns `hasA`
(`1` if more assignments remain, `0` if done). -/
wram_def gfGenRowTableStep (odomP buildConstP emitEdgesP : ℕ)
    (k, δ, rN, E, tbl, assign, constBuf, pairsU, pairsV, eBits, tmpMeta, outMeta) {
  cLen := buildConstP(k, δ, rN, assign, constBuf)
  if 0 < cLen {
    pos := mem[outMeta]
    numRows := mem[outMeta + 1]
    x := emitEdgesP(E, pairsU, pairsV, eBits, constBuf, cLen, tbl, pos, numRows, tmpMeta)
    mem[outMeta] := mem[tmpMeta]
    mem[outMeta + 1] := mem[tmpMeta + 1]
  }
  hasA := odomP(k, rN + 1, assign)
  return hasA
}

/-- Input bundle for `gfGenRowTableStepSpec`. -/
structure RowStepInput where
  k : ℕ
  δ : ℕ
  rN : ℕ
  aIdx : ℕ
  hrN : rN ≤ k + δ
  haLt : aIdx < (allLists (rN + 1) k).length

/-- Specification of `gfGenRowTableStep`. -/
def gfGenRowTableStepSpec (w : ℕ) : Spec RowStepInput where
  pre := fun inp args =>
    let K := inp.k + inp.δ
    let rTbl := rowTable inp.k inp.δ
    let allAs := allLists (inp.rN + 1) inp.k
    let curSpecs := rowSpecsPrefix inp.k inp.δ inp.rN ++
      (allAs.take inp.aIdx).flatMap (rowSpecsForAssign inp.k inp.δ inp.rN inp.hrN)
    let curWords := curSpecs.flatMap RowSpec.encodeFlat
    let aL := allAs[inp.aIdx]'inp.haLt
    ⨆ (tbl : ℕ) (assignA : ℕ) (cbA : ℕ) (pUA : ℕ) (pVA : ℕ) (ebA : ℕ) (tmA : ℕ) (outMeta : ℕ),
    ⌜args = [inp.k, inp.δ, inp.rN, (allPairs inp.rN).length, tbl, assignA, cbA, pUA, pVA, ebA, tmA, outMeta] ∧
      tbl + rTbl.length < 2 ^ w ∧
      assignA + inp.k < 2 ^ w ∧
      cbA + (2 * K + 2) < 2 ^ w ∧
      pUA + K * K < 2 ^ w ∧
      pVA + K * K < 2 ^ w ∧
      ebA + K * K < 2 ^ w ∧
      tmA + 2 < 2 ^ w ∧
      outMeta + 2 < 2 ^ w ∧
      (allCanonicalRowSpecs inp.k inp.δ).length + 2 ^ (K * K) + 2 < 2 ^ w ∧
      K * K + 4 * K + 10 < 2 ^ w⌝ *
    Assn.list tbl (curWords ++ List.replicate (rTbl.length - curWords.length) 0) *
    Assn.list assignA aL *
    Assn.block cbA (2 * K + 2) *
    Assn.list pUA ((allPairs inp.rN).map Prod.fst) *
    Assn.list pVA ((allPairs inp.rN).map Prod.snd) *
    Assn.block ebA (K * K) *
    Assn.block tmA 2 *
    Assn.list outMeta [curWords.length, curSpecs.length]
  post := fun inp args hasA =>
    let K := inp.k + inp.δ
    let rTbl := rowTable inp.k inp.δ
    let allAs := allLists (inp.rN + 1) inp.k
    let nxtSpecs := rowSpecsPrefix inp.k inp.δ inp.rN ++
      (allAs.take (inp.aIdx + 1)).flatMap (rowSpecsForAssign inp.k inp.δ inp.rN inp.hrN)
    let nxtWords := nxtSpecs.flatMap RowSpec.encodeFlat
    let aL := allAs[inp.aIdx]'inp.haLt
    ⨆ (tbl : ℕ) (assignA : ℕ) (cbA : ℕ) (pUA : ℕ) (pVA : ℕ) (ebA : ℕ) (tmA : ℕ) (outMeta : ℕ) (aL' : List ℕ),
    ⌜args = [inp.k, inp.δ, inp.rN, (allPairs inp.rN).length, tbl, assignA, cbA, pUA, pVA, ebA, tmA, outMeta] ∧
      ((hasA = 1 ∧ ∃ hi : inp.aIdx + 1 < allAs.length, aL' = allAs[inp.aIdx + 1]'hi) ∨
       (hasA = 0 ∧ inp.aIdx + 1 = allAs.length ∧ aL' = aL))⌝ *
    Assn.list tbl (nxtWords ++ List.replicate (rTbl.length - nxtWords.length) 0) *
    Assn.list assignA aL' *
    Assn.block cbA (2 * K + 2) *
    Assn.list pUA ((allPairs inp.rN).map Prod.fst) *
    Assn.list pVA ((allPairs inp.rN).map Prod.snd) *
    Assn.block ebA (K * K) *
    Assn.block tmA 2 *
    Assn.list outMeta [nxtWords.length, nxtSpecs.length]

/-- Step cost of `gfGenRowTableStep`. -/
def gfGenRowTableStepCost (k δ : ℕ) : ℕ :=
  let K := k + δ
  gfBuildConstBufCost k δ + gfEmitEdgeSubsetsCost (K * K) (2 * K + 2) + gfOdomNextCost k + 90

set_option maxHeartbeats 600000 in
theorem gfGenRowTableStep_meets {w : ℕ} {prog : Program}
    {f odomP buildConstP emitEdgesP : ℕ}
    (hp : prog.procs[f]? = some (gfGenRowTableStep odomP buildConstP emitEdgesP))
    (hodom : Meets w prog odomP ((gfOdomNextSpec w).withCost fun x _ => gfOdomNextCost x.1))
    (hbuildC : Meets w prog buildConstP ((gfBuildConstBufSpec w).withCost fun x _ => gfBuildConstBufCost x.1 x.2.1))
    (hemitE : Meets w prog emitEdgesP ((gfEmitEdgeSubsetsSpec w).withCost fun x _ =>
      gfEmitEdgeSubsetsCost x.1.length x.2.1.length)) :
    Meets w prog f ((gfGenRowTableStepSpec w).withCost fun inp _ => gfGenRowTableStepCost inp.k inp.δ) := by
  sep_enter ⟨k, δ, rN, aIdx, hrN_le, ha_lt⟩ with htblW hassW hcbW hpUW hpVW hebW htmW homW hnrW hKW
  wr_set K := k + δ
  wr_set rTbl := rowTable k δ
  wr_set allAs := allLists (rN + 1) k
  wr_set aL := allAs[aIdx]'ha_lt
  wr_set specsP := rowSpecsPrefix k δ rN
  wr_set curSpecs := specsP ++ (allAs.take aIdx).flatMap (rowSpecsForAssign k δ rN hrN_le)
  wr_set curWords := curSpecs.flatMap RowSpec.encodeFlat
  have h1w : 1 < 2 ^ w := by wr_omega
  have h2w : 2 < 2 ^ w := by wr_omega
  have hps_le : (allPairs rN).length ≤ K * K := le_trans (allPairs_length_le rN) (Nat.mul_le_mul hrN_le hrN_le)
  have ha_info : aL.length = k ∧ ∀ x ∈ aL, x < rN + 1 := allLists_mem_info (List.getElem_mem ha_lt)
  have hcur_bounds := rowSpecsPrefix_take_bounds k δ rN hrN_le aIdx
  have hcur_w_le : curWords.length ≤ rTbl.length := hcur_bounds.1
  have hcur_s_le : curSpecs.length ≤ (allCanonicalRowSpecs k δ).length := hcur_bounds.2
  have hnxt_bounds := rowSpecsPrefix_take_bounds k δ rN hrN_le (aIdx + 1)
  have hstep_specs : specsP ++ (allAs.take (aIdx + 1)).flatMap (rowSpecsForAssign k δ rN hrN_le) =
      curSpecs ++ rowSpecsForAssign k δ rN hrN_le aL := by
    rw [List.take_succ_eq_append_getElem ha_lt, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  have hstep_words : (specsP ++ (allAs.take (aIdx + 1)).flatMap (rowSpecsForAssign k δ rN hrN_le)).flatMap RowSpec.encodeFlat =
      curWords ++ (rowSpecsForAssign k δ rN hrN_le aL).flatMap RowSpec.encodeFlat := by
    rw [hstep_specs, List.flatMap_append]
  have hod_step : odomNext (rN + 1) k aL = allAs[aIdx + 1]? := odomNext_allLists (by wr_omega) aIdx ha_lt
  sep_step from (k, δ, rN, aL, 2 * K + 2) -- cLen := buildConstP(...)
  wr_set empTot := ((List.range rN).filter fun u =>
    ((List.range k).filter fun i => aL.getD i rN == u).isEmpty).length
  wr_set encC := encLists (rowConsList k rN aL)
  sep_step -- if 0 < cLen
  · have hdet : empTot ≤ δ := by by_contra hc; simp only [hc, ↓reduceIte] at h; wr_omega
    simp only [hdet, ↓reduceIte] at h ⊢
    obtain ⟨hcLen_eq, _, hcLen_le⟩ := h
    have heb_split : Assn.block ebA (K * K) =
        Assn.block ebA (allPairs rN).length * Assn.block (ebA + (allPairs rN).length) (K * K - (allPairs rN).length) := by
      rw [← Assn.block_add, Nat.add_sub_of_le hps_le]
    sep_apply heb_split
    have htbl_cur_len : (curWords ++ List.replicate (rTbl.length - curWords.length) 0).length = rTbl.length := by
      simp; wr_omega
    have hemit_words : (rowSpecsForAssign k δ rN hrN_le aL).flatMap RowSpec.encodeFlat =
        emitEdgeSubsetsWords encC (allPairs rN) := by
      rw [rowSpecsForAssign_flatMap_eq]
      simp only [show ((List.range rN).filter fun u => ((List.range k).filter fun i => aL.getD i rN == u).isEmpty).length ≤ δ from hdet,
        ↓reduceIte]; rfl
    have hemit_cnt : (rowSpecsForAssign k δ rN hrN_le aL).length = (allSublists (allPairs rN)).length := by
      rw [rowSpecsForAssign_length_eq]
      simp only [show ((List.range rN).filter fun u => ((List.range k).filter fun i => aL.getD i rN == u).isEmpty).length ≤ δ from hdet,
        ↓reduceIte]
    have hpos_fit : curWords.length + (emitEdgeSubsetsWords encC (allPairs rN)).length ≤ rTbl.length := by
      have h1 := hnxt_bounds.1; rw [hstep_words, List.length_append, hemit_words] at h1; exact h1
    have hnr_fit : curSpecs.length + (allSublists (allPairs rN)).length + 1 < 2 ^ w := by
      rw [allSublists_length]
      have hpow : 2 ^ (allPairs rN).length ≤ 2 ^ (K * K) := Nat.pow_le_pow_right (by wr_omega) hps_le
      wr_omega
    have hps_lt_w : ∀ p ∈ allPairs rN, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := fun p hp => by
      have hlt := mem_completeGraph_edges_iff.mp hp; wr_omega
    sep_step; sep_step; sep_step; sep_step -- seq_assoc; pos := mem[outMeta]; seq_assoc; numRows := mem[outMeta + 1]
    have hpos_eq : pos = curWords.length := by simpa using hpos
    have hnr_eq : numRows = curSpecs.length := by simpa using hnumRows
    subst hpos_eq; subst hnr_eq
    sep_step; sep_step from (allPairs rN, encC, curWords ++ List.replicate (rTbl.length - curWords.length) 0,
        curWords.length, curSpecs.length) -- emitEdgesP
    sep_step; sep_step; sep_step -- seq_assoc; mem[outMeta] := mem[tmpMeta]; mem[outMeta + 1] := mem[tmpMeta + 1]
    have hcb_repack : Assn.list cbA encC * Assn.block (cbA + encC.length) (2 * K + 2 - encC.length) ≤
        Assn.block cbA (2 * K + 2) := by
      calc _ ≤ Assn.block cbA encC.length * Assn.block (cbA + encC.length) (2 * K + 2 - encC.length) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
        _ = Assn.block cbA (2 * K + 2) := by rw [← Assn.block_add, Nat.add_sub_of_le (by wr_omega)]
    sep_apply hcb_repack
    sep_apply heb_split.symm
    sep_apply (Assn.list_le_block (a := tmA) (n := 2) rfl)
    have htbl_upd :
        (curWords ++ List.replicate (rTbl.length - curWords.length) 0).take curWords.length ++
          emitEdgeSubsetsWords encC (allPairs rN) ++
        (curWords ++ List.replicate (rTbl.length - curWords.length) 0).drop
          (curWords.length + (emitEdgeSubsetsWords encC (allPairs rN)).length) =
        (specsP ++ (allAs.take (aIdx + 1)).flatMap (rowSpecsForAssign k δ rN hrN_le)).flatMap RowSpec.encodeFlat ++
          List.replicate (rTbl.length - ((specsP ++ (allAs.take (aIdx + 1)).flatMap (rowSpecsForAssign k δ rN hrN_le)).flatMap RowSpec.encodeFlat).length) 0 := by
      rw [hstep_words, hemit_words, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl,
        List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left,
        List.drop_replicate, List.length_append, Nat.sub_sub]
    sep_apply (congrArg (Assn.list tbl) htbl_upd)
    have h1 : ((specsP ++ (allAs.take (aIdx + 1)).flatMap (rowSpecsForAssign k δ rN hrN_le)).flatMap RowSpec.encodeFlat).length =
        curWords.length + (emitEdgeSubsetsWords encC (allPairs rN)).length := by
      rw [hstep_words, List.length_append, hemit_words]
    have h2 : (specsP ++ (allAs.take (aIdx + 1)).flatMap (rowSpecsForAssign k δ rN hrN_le)).length =
        curSpecs.length + (allSublists (allPairs rN)).length := by
      rw [hstep_specs, List.length_append, hemit_cnt]
    have hom_upd : (([curWords.length, curSpecs.length].set 0
          ([curWords.length + (emitEdgeSubsetsWords encC (allPairs rN)).length,
            curSpecs.length + (allSublists (allPairs rN)).length][0])).set 1
          ([curWords.length + (emitEdgeSubsetsWords encC (allPairs rN)).length,
            curSpecs.length + (allSublists (allPairs rN)).length][1])) =
        [((specsP ++ (allAs.take (aIdx + 1)).flatMap (rowSpecsForAssign k δ rN hrN_le)).flatMap RowSpec.encodeFlat).length,
          (specsP ++ (allAs.take (aIdx + 1)).flatMap (rowSpecsForAssign k δ rN hrN_le)).length] := by
      rw [h1, h2]; rfl
    sep_apply (congrArg (Assn.list outMeta) hom_upd)
    have hcost_emit : gfEmitEdgeSubsetsCost (allPairs rN).length encC.length ≤
        gfEmitEdgeSubsetsCost (K * K) (2 * K + 2) := by
      unfold gfEmitEdgeSubsetsCost
      have hpow : 2 ^ (allPairs rN).length ≤ 2 ^ (K * K) := Nat.pow_le_pow_right (by wr_omega) hps_le
      have hmul : 2 ^ (allPairs rN).length * (30 * encC.length + 210 * (allPairs rN).length + 240) ≤
          2 ^ (K * K) * (30 * (2 * K + 2) + 210 * (K * K) + 240) :=
        Nat.mul_le_mul hpow (by wr_omega)
      wr_linarith
    sep_step from (k, rN + 1, aL) -- hasA := odomP(...)
    sep_step -- return hasA
    · unfold gfGenRowTableStepCost; dsimp only [K] at hcost_emit ⊢; push_cast; wr_linarith
    · rcases (by assumption : (hasA = 1 ∧ _) ∨ (hasA = 0 ∧ _)) with ⟨rfl, nxt, hsome⟩ | ⟨rfl, hnone⟩
      · have hlt1 : aIdx + 1 < allAs.length := by
          by_contra hc; have hn := List.getElem?_eq_none (l := allAs) (i := aIdx + 1) (by wr_omega)
          rw [hod_step, hn] at hsome; cases hsome
        have hnxt : nxt = allAs[aIdx + 1]'hlt1 := by
          rw [hod_step, List.getElem?_eq_getElem hlt1] at hsome; exact (Option.some.inj hsome).symm
        exact Or.inl ⟨rfl, hlt1, by rw [hsome, Option.getD_some, hnxt]⟩
      · have hge : allAs.length ≤ aIdx + 1 := by
          rw [hod_step] at hnone; exact List.getElem?_eq_none_iff.mp hnone
        exact Or.inr ⟨rfl, by dsimp only [allAs] at hge ⊢; wr_omega, by rw [hnone]; rfl⟩
  · have hndet : ¬ empTot ≤ δ := by intro hdet; simp only [hdet, ↓reduceIte] at h; wr_omega
    simp only [hndet, ↓reduceIte] at h ⊢
    have hnil_a : rowSpecsForAssign k δ rN hrN_le aL = [] := by
      unfold rowSpecsForAssign
      simp only [show ¬ ((List.range rN).filter fun u => ((List.range k).filter fun i => aL.getD i rN == u).isEmpty).length ≤ δ from hndet,
        ↓reduceDIte]
    have hstep_same : specsP ++ (allAs.take (aIdx + 1)).flatMap (rowSpecsForAssign k δ rN hrN_le) = curSpecs := by
      rw [hstep_specs, hnil_a, List.append_nil]
    sep_step -- consume empty else
    sep_apply (congrArg (fun s => Assn.list tbl (s.flatMap RowSpec.encodeFlat ++ List.replicate (rTbl.length - (s.flatMap RowSpec.encodeFlat).length) 0)) hstep_same.symm)
    sep_apply (congrArg (fun s => Assn.list outMeta [(s.flatMap RowSpec.encodeFlat).length, s.length]) hstep_same.symm)
    sep_step from (k, rN + 1, aL) -- hasA := odomP(...)
    sep_step -- return hasA
    · unfold gfGenRowTableStepCost; dsimp only [K]; push_cast
      have h0 : (0 : ℤ) ≤ (gfEmitEdgeSubsetsCost ((k + δ) * (k + δ)) (2 * (k + δ) + 2) : ℤ) := Nat.cast_nonneg _
      wr_linarith
    · rcases (by assumption : (hasA = 1 ∧ _) ∨ (hasA = 0 ∧ _)) with ⟨rfl, nxt, hsome⟩ | ⟨rfl, hnone⟩
      · have hlt1 : aIdx + 1 < allAs.length := by
          by_contra hc; have hn := List.getElem?_eq_none (l := allAs) (i := aIdx + 1) (by wr_omega)
          rw [hod_step, hn] at hsome; cases hsome
        have hnxt : nxt = allAs[aIdx + 1]'hlt1 := by
          rw [hod_step, List.getElem?_eq_getElem hlt1] at hsome; exact (Option.some.inj hsome).symm
        exact Or.inl ⟨rfl, hlt1, by rw [hsome, Option.getD_some, hnxt]⟩
      · have hge : allAs.length ≤ aIdx + 1 := by
          rw [hod_step] at hnone; exact List.getElem?_eq_none_iff.mp hnone
        exact Or.inr ⟨rfl, by dsimp only [allAs] at hge ⊢; wr_omega, by rw [hnone]; rfl⟩

end

end MinorDecomp
