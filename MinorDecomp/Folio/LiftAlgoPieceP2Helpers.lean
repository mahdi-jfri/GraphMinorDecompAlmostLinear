module

public import MinorDecomp.Folio.LiftAlgoPiece
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Per-Used-Piece Lifting Phase 2 Helpers (`LiftAlgoPieceP2Helpers`, Lemma 14.2)

Decomposes Phase 2 of per-used-piece lifting (**Lemma 14.2**) into two small,
low-atom procedures:
1. `liftOnePieceP2LookupProg`: performs strictly ONE local table lookup (`rm_tableLookup`) on
   piece `i`'s folio table, guaranteeing a hit via `localWitness_of_tableLookupResult` and
   producing `W_i.encode` at `p2Buf`.
2. `liftOnePieceP2BrTrProg`: skips `W_i.branches` and `W_i.branchTrees`, applies them to
   `(seenV, bPairs)` and `ePairs`, and returns `jPtr = p2Buf + (encLists W_i.branches).length +
   (encLists W_i.branchTrees).length`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Scratch size for `liftOnePieceP2Prog`: `wLocCap + tableLookupScratch maxA maxRepN`. -/
def pieceP2BufSize (maxA maxRepN wLocCap : ℕ) : ℕ :=
  wLocCap + tableLookupScratch maxA maxRepN

theorem encLists_sum_len_le (ls : List (List ℕ)) (k : ℕ) :
    ((ls.take k).map List.length).sum ≤ (encLists ls).length := by
  have h1 : ∀ xs : List (List ℕ), (xs.map List.length).sum ≤ (xs.flatMap encList).length := fun xs => by
    induction xs with
    | nil => simp
    | cons h t ih => simp [encList]; wr_omega
  have h2 : ((ls.take k).map List.length).sum ≤ (ls.map List.length).sum := by
    have hsp := List.take_append_drop k ls
    conv_rhs => rw [← hsp]
    rw [List.map_append, List.sum_append]; wr_omega
  have h3 : (encLists ls).length = 1 + (ls.flatMap encList).length := by simp [encLists]; wr_omega
  wr_linarith [h1 ls]

theorem witness_len_le_folioTable {entries : List (ConcreteRow × RowWitness)}
    {e : ConcreteRow × RowWitness} (he : e ∈ entries) :
    e.2.encode.length ≤ (encodeFolioTable entries).length := by
  unfold encodeFolioTable
  rw [List.length_cons]
  have hmem : ∀ xs : List (ConcreteRow × RowWitness), e ∈ xs →
      e.2.encode.length ≤ (xs.flatMap fun p => p.1.encode ++ p.2.encode).length := fun xs => by
    induction xs with
    | nil => intro h; simp at h
    | cons x t ih =>
      intro h; simp only [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp h with rfl | ht
      · wr_omega
      · have := ih ht; wr_omega
  have := hmem entries he; wr_omega

theorem pieceP2Buf_split (maxA maxRepN wLocCap p2Buf : ℕ) :
    Assn.block p2Buf (pieceP2BufSize maxA maxRepN wLocCap) =
      Assn.block p2Buf wLocCap * Assn.block (p2Buf + wLocCap) (tableLookupScratch maxA maxRepN) := by
  unfold pieceP2BufSize; rw [Assn.block_add]

/-! ## Section 1: `liftOnePieceP2LookupProg` (ONE local table lookup) -/

wram_def liftOnePieceP2LookupProg (lookupP : ℕ)
    (i, portsOffPtr, tblOffPtr, tblDataPtr, rIBufPtr, p2Buf, wLocCap) {
  pS := mem[portsOffPtr + i]
  pE := mem[portsOffPtr + i + 1]
  a_i := pE - pS
  tblS := mem[tblOffPtr + i]
  wEnd := lookupP(a_i, rIBufPtr, tblDataPtr + tblS, p2Buf, p2Buf + wLocCap)
  return wEnd
}

def liftOnePieceP2LookupSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness ×
          ℕ × ℕ × List ℕ × List ℕ × List ℕ × ConcreteRow) where
  pre := fun (gl, X_J, R_J, W_J, i, numParts, partOf, partBr, padPorts, R_i) args =>
    ⨆ (portsOffPtr : ℕ) (tblOffPtr : ℕ) (tblDataPtr : ℕ) (rIBufPtr : ℕ) (p2Buf : ℕ),
    ⌜args = [i, portsOffPtr, tblOffPtr, tblDataPtr, rIBufPtr, p2Buf, gl.wLocCap] ∧
      ∃ hi : i < gl.c,
        let fi : Fin gl.c := ⟨i, hi⟩
        (∀ v ∈ X_J, v < gl.uList.length) ∧
        R_J.IsValid X_J.length ∧ R_J.detail ≤ gl.d ∧ W_J.IsValid gl.CG.J X_J R_J ∧
        numParts ≤ (gl.CG.repPiece fi).n ∧ partOf.length = (gl.CG.repPiece fi).n ∧ partBr.length = numParts ∧
        gl.CG.IsLocalPieceRow X_J R_J W_J fi
          (partsOfPartOf (gl.CG.repPiece fi).n numParts partOf) partBr padPorts R_i ∧
        (∀ e ∈ gl.entries fi, e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
        (gl.entries fi).length + 2 < 2 ^ w ∧
        R_i.graph.n + 2 < 2 ^ w ∧ R_i.graph.m + 2 < 2 ^ w ∧
        gl.maxA + 2 < 2 ^ w ∧ gl.maxRepN + 2 < 2 ^ w ∧ gl.wLocCap + 2 < 2 ^ w ∧
        portsOffPtr + (gl.c + 1) < 2 ^ w ∧
        tblOffPtr + (gl.c + 1) < 2 ^ w ∧ tblDataPtr + start gl.tblFn gl.c < 2 ^ w ∧
        rIBufPtr + R_i.encode.length < 2 ^ w ∧
        p2Buf + pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap < 2 ^ w⌝ *
    Assn.list portsOffPtr (offsets gl.c gl.portsFn) *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.list rIBufPtr R_i.encode *
    Assn.block p2Buf (pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap)
  post := fun (gl, _X_J, _R_J, _W_J, i, _numParts, _partOf, _partBr, _padPorts, R_i) args wEnd =>
    ⨆ (portsOffPtr : ℕ) (tblOffPtr : ℕ) (tblDataPtr : ℕ) (rIBufPtr : ℕ) (p2Buf : ℕ) (W_i : RowWitness),
    ⌜args = [i, portsOffPtr, tblOffPtr, tblDataPtr, rIBufPtr, p2Buf, gl.wLocCap] ∧
      wEnd = p2Buf + W_i.encode.length ∧
      W_i.encode.length ≤ gl.wLocCap ∧
      W_i.encode.length ≤ (gl.tblFn i).length ∧
      ∃ hi : i < gl.c, W_i.IsValid (gl.CG.origPiece ⟨i, hi⟩) (List.range (gl.CG.ports ⟨i, hi⟩).length) R_i⌝ *
    Assn.list portsOffPtr (offsets gl.c gl.portsFn) *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.list rIBufPtr R_i.encode *
    Assn.list p2Buf W_i.encode *
    Assn.block (p2Buf + W_i.encode.length) (gl.wLocCap - W_i.encode.length) *
    Assn.block (p2Buf + gl.wLocCap) (tableLookupScratch gl.maxA gl.maxRepN)

def liftOnePieceP2LookupCost (gl : GlueLayout) (R_i : ConcreteRow) (i : ℕ) : ℕ :=
  (if hi : i < gl.c then tableLookupCost (gl.CG.ports ⟨i, hi⟩).length R_i (gl.entries ⟨i, hi⟩) else 0) + 120

private lemma localRow_n_le_maxRepN {gl : GlueLayout} {X_J : List ℕ} {R_J : ConcreteRow}
    {W_J : RowWitness} {fi : Fin gl.c} {numParts : ℕ} {partOf partBr padPorts : List ℕ} {R_i : ConcreteRow}
    (hLoc : gl.CG.IsLocalPieceRow X_J R_J W_J fi
      (partsOfPartOf (gl.CG.repPiece fi).n numParts partOf) partBr padPorts R_i) :
    R_i.graph.n ≤ gl.maxRepN := by
  wr_set n_i := (gl.CG.repPiece fi).n
  have h1 : R_i.graph.n = (partsOfPartOf n_i numParts partOf).length + padPorts.length := hLoc.row_n
  have hparts_len : (partsOfPartOf n_i numParts partOf).length = numParts := by simp [partsOfPartOf]
  have hsub : ((Finset.range numParts).biUnion fun idx => ((partsOfPartOf n_i numParts partOf).getD idx []).toFinset) ∪
      padPorts.toFinset ⊆ Finset.range n_i := by
    intro w hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · obtain ⟨idx, hidx, hmw⟩ := Finset.mem_biUnion.mp h1
      exact Finset.mem_range.mpr (hLoc.part_lt idx (by rw [hparts_len]; exact Finset.mem_range.mp hidx) w (List.mem_toFinset.mp hmw))
    · exact Finset.mem_range.mpr (lt_of_lt_of_le ((hLoc.pad_iff w).mp (List.mem_toFinset.mp h2)).1 (gl.CG.repPiece_ge fi))
  have hdisj_pp : Disjoint ((Finset.range numParts).biUnion fun idx => ((partsOfPartOf n_i numParts partOf).getD idx []).toFinset)
      padPorts.toFinset := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨idx, hidx, hmw⟩ := Finset.mem_biUnion.mp hw1
    exact ((hLoc.pad_iff w).mp (List.mem_toFinset.mp hw2)).2 idx (by rw [hparts_len]; exact Finset.mem_range.mp hidx)
      (List.mem_toFinset.mp hmw)
  have hcard_u : numParts + padPorts.length ≤ n_i := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_pp, Finset.card_biUnion, List.toFinset_card_of_nodup hLoc.pad_nd,
      Finset.card_range] at hc
    · have hge_np : numParts ≤ ∑ idx ∈ Finset.range numParts, ((partsOfPartOf n_i numParts partOf).getD idx []).toFinset.card := by
        have : ∀ idx ∈ Finset.range numParts, 1 ≤ ((partsOfPartOf n_i numParts partOf).getD idx []).toFinset.card := fun idx hidx => by
          have hconn := hLoc.part_conn idx (by rw [hparts_len]; exact Finset.mem_range.mp hidx)
          obtain ⟨⟨x, hx⟩⟩ := hconn.nonempty
          exact Finset.card_pos.mpr ⟨x, hx⟩
        calc numParts = ∑ _idx ∈ Finset.range numParts, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum this
      wr_omega
    · intro x hx y hy hne
      exact hLoc.part_disj x (by rw [hparts_len]; exact Finset.mem_range.mp hx)
        y (by rw [hparts_len]; exact Finset.mem_range.mp hy) hne
  have hn_le := gl.maxRepN_ge fi
  wr_omega

theorem liftOnePieceP2Lookup_meets {w : ℕ} {prog : Program} {f lookupP : ℕ}
    (hp : prog.procs[f]? = some (liftOnePieceP2LookupProg lookupP))
    (hlookup : Meets w prog lookupP ((tableLookupSpec w).withCost fun x _ => tableLookupCost x.1 x.2.1 x.2.2.1)) :
    Meets w prog f ((liftOnePieceP2LookupSpec w).withCost fun x _ =>
      liftOnePieceP2LookupCost x.1 x.2.2.2.2.2.2.2.2.2 x.2.2.2.2.1) := by
  sep_enter ⟨gl, X_J, R_J, W_J, i, numParts, partOf, partBr, padPorts, R_i⟩ with hpre
  rcases hpre with ⟨hi, hXJ_lt, hRJ, hRJ_det, hWJ, hnp_le, hpo_len, hpb_len, hLoc,
     hentNW, hentLenW, hrINW, hrIMW, hmaxAW, hmaxNW, hwCapW, hpoW, htoW, htdW, hrIPtrW, hp2W⟩
  have hw1 : 1 < 2 ^ w := by wr_omega
  let fi : Fin gl.c := ⟨i, hi⟩
  wr_set a_i := (gl.CG.ports fi).length
  have hportsFn_i : gl.portsFn i = gl.CG.ports fi := by simp [GlueLayout.portsFn, hi, fi]
  have htblFn_i : gl.tblFn i = encodeFolioTable (gl.entries fi) := by simp [GlueLayout.tblFn, hi, fi]
  have hpo_off_len : (offsets gl.c gl.portsFn).length = gl.c + 1 := length_offsets gl.c gl.portsFn
  have hto_off_len : (offsets gl.c gl.tblFn).length = gl.c + 1 := length_offsets gl.c gl.tblFn
  have hpo_u : (offsets gl.c gl.portsFn)[i]'(by wr_omega) = start gl.portsFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hpo_u1 : (offsets gl.c gl.portsFn)[i + 1]'(by wr_omega) = start gl.portsFn i + a_i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), offsets_getD _ (by wr_omega), start_succ, hportsFn_i]
  have hto_u : (offsets gl.c gl.tblFn)[i]'(by wr_omega) = start gl.tblFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have htd_sliceW : tblDataPtr + start gl.tblFn i + (encodeFolioTable (gl.entries fi)).length < 2 ^ w := by
    have := start_mono gl.tblFn (show i + 1 ≤ gl.c by wr_omega); rw [start_succ, htblFn_i] at this; wr_omega
  have hp2W_exp : p2Buf + (gl.wLocCap + tableLookupScratch gl.maxA gl.maxRepN) < 2 ^ w := hp2W
  have hRi_val : R_i.IsValid a_i := hLoc.isValid
  have hRi_n_le : R_i.graph.n ≤ gl.maxRepN := localRow_n_le_maxRepN hLoc
  have ha_le_max : a_i ≤ gl.maxA := gl.maxA_ge fi
  have hlk_le : tableLookupScratch a_i R_i.graph.n ≤ tableLookupScratch gl.maxA gl.maxRepN := by
    unfold tableLookupScratch rowIsoScratch
    have := Nat.mul_le_mul hRi_n_le hRi_n_le; wr_omega
  have hent_pre : ∀ e ∈ gl.entries fi, e.1.IsValid a_i ∧
      e.2.branches.length = e.1.graph.n ∧ e.2.branchTrees.length = e.1.graph.n ∧
      e.2.joinEdges.length = e.1.graph.m ∧ e.2.encode.length ≤ gl.wLocCap ∧
      e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w := fun e he => by
    obtain ⟨h1, _, hw⟩ := (gl.tbl_valid fi).1 e he
    obtain ⟨hnw, hmw⟩ := hentNW e he
    exact ⟨by simpa [List.length_range] using h1, hw.1, hw.2.1, hw.2.2.1, gl.wLocCap_ge fi e he, hnw, hmw⟩
  sep_apply (show Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn =
      Assn.list tblOffPtr (offsets gl.c gl.tblFn) * Assn.list tblDataPtr (targets gl.c gl.tblFn) from rfl)
  sep_step -- pS
  have hpS_eq : pS = start gl.portsFn i := by rw [‹pS = _›]; exact hpo_u
  subst hpS_eq
  sep_step -- pE
  have hpE_eq : pE = start gl.portsFn i + a_i := by rw [‹pE = _›]; exact hpo_u1
  subst hpE_eq
  sep_step -- a_i
  have hai_eq : a_i_1 = a_i := by wr_omega
  subst hai_eq
  sep_step -- tblS
  have htblS_eq : tblS = start gl.tblFn i := by rw [‹tblS = _›]; exact hto_u
  subst htblS_eq
  have htbl_rejoin := targets_rejoin_piece tblDataPtr gl.c i gl.tblFn hi
  rw [htblFn_i] at htbl_rejoin
  sep_apply (pieceP2Buf_split gl.maxA gl.maxRepN gl.wLocCap p2Buf)
  sep_apply htbl_rejoin.symm
  sep_apply (show Assn.block (p2Buf + gl.wLocCap) (tableLookupScratch gl.maxA gl.maxRepN) =
      Assn.block (p2Buf + gl.wLocCap) (tableLookupScratch a_i R_i.graph.n) *
      Assn.block (p2Buf + gl.wLocCap + tableLookupScratch a_i R_i.graph.n)
        (tableLookupScratch gl.maxA gl.maxRepN - tableLookupScratch a_i R_i.graph.n) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hlk_le])
  sep_step from (a_i, R_i, gl.entries fi, gl.wLocCap) -- wEnd := lookupP(...)
  sep_apply htbl_rejoin
  sep_apply (show Assn.block (p2Buf + gl.wLocCap) (tableLookupScratch a_i R_i.graph.n) *
      Assn.block (p2Buf + gl.wLocCap + tableLookupScratch a_i R_i.graph.n)
        (tableLookupScratch gl.maxA gl.maxRepN - tableLookupScratch a_i R_i.graph.n) =
      Assn.block (p2Buf + gl.wLocCap) (tableLookupScratch gl.maxA gl.maxRepN) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hlk_le])
  sep_apply (show Assn.list tblOffPtr (offsets gl.c gl.tblFn) * Assn.list tblDataPtr (targets gl.c gl.tblFn) =
      Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn from rfl)
  obtain ⟨W_i, hres_some, hWi_valid⟩ := localWitness_of_tableLookupResult gl.CG hXJ_lt hRJ hWJ hRJ_det fi
    hLoc (gl.folio_eq fi) (gl.tbl_valid fi) ‹TableLookupResult a_i R_i (gl.entries fi) res›
  subst hres_some
  dsimp only at *
  obtain ⟨e_hit, he_hit_mem, perm_hit, hperm_hit, hWi_pb⟩ := ‹TableLookupResult a_i R_i (gl.entries fi) (some W_i)›
  have hWi_len_eq : W_i.encode.length = e_hit.2.encode.length := by
    have hev := (gl.tbl_valid fi).1 e_hit he_hit_mem
    have he1_val : e_hit.1.IsValid a_i := by simpa [List.length_range] using hev.1
    have hadjM := rowIsoPerm_edges_match hRi_val he1_val hperm_hit
    rw [hWi_pb]
    exact pullback_encode_length_eq hRi_val he1_val hperm_hit hev.2.2.1 hev.2.2.2.1 hev.2.2.2.2.1 hadjM.1
  have hWi_le_cap : W_i.encode.length ≤ gl.wLocCap := by rw [hWi_len_eq]; exact gl.wLocCap_ge fi e_hit he_hit_mem
  have hWi_le_tbl : W_i.encode.length ≤ (gl.tblFn i).length := by
    rw [hWi_len_eq, htblFn_i]; exact witness_len_le_folioTable he_hit_mem
  have hcost_lk : tableLookupCost a_i R_i (gl.entries fi) + 120 = liftOnePieceP2LookupCost gl R_i i := by
    unfold liftOnePieceP2LookupCost; simp only [hi, ↓reduceDIte]; rfl
  sep_step -- return wEnd
  exact ⟨hi, hWi_valid⟩

/-! ## Section 2: `liftOnePieceP2BrTrProg` (skip + apply branches & trees) -/

wram_def liftOnePieceP2BrTrProg (skipEncP appBrP appTrP : ℕ)
    (i, numParts, partBrPtr, wIBuf, origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr,
     seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell) {
  ovS := mem[origVOffPtr + i]
  oeS := mem[origEOffPtr + i]
  tPtr := skipEncP(wIBuf)
  jPtr := skipEncP(tPtr)
  x := appBrP(numParts, partBrPtr, wIBuf, origVDataPtr + ovS, seenVPtr, bPairsPtr, bLenCell)
  x := appTrP(numParts, partBrPtr, tPtr, origEDataPtr + oeS, ePairsPtr, eLenCell)
  return jPtr
}

def liftOnePieceP2BrTrSpec (w : ℕ) :
    Spec (GlueLayout × ℕ × ℕ × List ℕ × ConcreteRow × RowWitness ×
          List ℕ × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)) where
  pre := fun (gl, i, numParts, partBr, R_i, W_i, seenV0, bPairs0, eCap, ePairs0) args =>
    ⨆ (partBrPtr : ℕ) (wIBuf : ℕ) (origVOffPtr : ℕ) (origVDataPtr : ℕ)
      (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ),
    ⌜args = [i, numParts, partBrPtr, wIBuf, origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell] ∧
      ∃ hi : i < gl.c,
        W_i.IsValid (gl.CG.origPiece ⟨i, hi⟩) (List.range (gl.CG.ports ⟨i, hi⟩).length) R_i ∧
        numParts ≤ R_i.graph.n ∧ partBr.length = numParts ∧
        (∀ idx < numParts, partBr.getD idx 0 < 2 ^ w) ∧
        W_i.encode.length ≤ gl.wLocCap ∧
        W_i.encode.length ≤ (gl.tblFn i).length ∧
        SeenBPairsValid gl.G.n seenV0 bPairs0 ∧
        ePairs0.length + (gl.tblFn i).length ≤ eCap ∧
        R_i.graph.n + 2 < 2 ^ w ∧ 2 * gl.G.n + 2 < 2 ^ w ∧ 2 * eCap + 2 < 2 ^ w ∧
        partBrPtr + partBr.length < 2 ^ w ∧
        wIBuf + W_i.encode.length < 2 ^ w ∧
        origVOffPtr + (gl.c + 1) < 2 ^ w ∧ origVDataPtr + start gl.origVFn gl.c < 2 ^ w ∧
        origEOffPtr + (gl.c + 1) < 2 ^ w ∧ origEDataPtr + start gl.origEFn gl.c < 2 ^ w ∧
        seenVPtr + gl.G.n < 2 ^ w ∧ bPairsPtr + 2 * gl.G.n < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
        ePairsPtr + 2 * eCap < 2 ^ w ∧ eLenCell + 1 < 2 ^ w⌝ *
    Assn.list partBrPtr partBr *
    Assn.list wIBuf W_i.encode *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.list seenVPtr seenV0 *
    Assn.list bPairsPtr (edgeCells bPairs0) *
    Assn.block (bPairsPtr + 2 * bPairs0.length) (2 * gl.G.n - 2 * bPairs0.length) *
    (bLenCell ↦ bPairs0.length) *
    Assn.list ePairsPtr (edgeCells ePairs0) *
    Assn.block (ePairsPtr + 2 * ePairs0.length) (2 * eCap - 2 * ePairs0.length) *
    (eLenCell ↦ ePairs0.length)
  post := fun (gl, i, numParts, partBr, _R_i, W_i, seenV0, bPairs0, eCap, ePairs0) args jPtr =>
    ⨆ (partBrPtr : ℕ) (wIBuf : ℕ) (origVOffPtr : ℕ) (origVDataPtr : ℕ)
      (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ),
    let bRes := applyBranchesFold partBr (gl.origVFn i) W_i.branches numParts (seenV0, bPairs0)
    let eRes := applyTreesFold partBr (gl.origEFn i) W_i.branchTrees numParts ePairs0
    ⌜args = [i, numParts, partBrPtr, wIBuf, origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell] ∧
      jPtr = wIBuf + (encLists W_i.branches).length + (encLists W_i.branchTrees).length⌝ *
    Assn.list partBrPtr partBr *
    Assn.list wIBuf W_i.encode *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.list seenVPtr bRes.1 *
    Assn.list bPairsPtr (edgeCells bRes.2) *
    Assn.block (bPairsPtr + 2 * bRes.2.length) (2 * gl.G.n - 2 * bRes.2.length) *
    (bLenCell ↦ bRes.2.length) *
    Assn.list ePairsPtr (edgeCells eRes) *
    Assn.block (ePairsPtr + 2 * eRes.length) (2 * eCap - 2 * eRes.length) *
    (eLenCell ↦ eRes.length)

def liftOnePieceP2BrTrCost (rIN tblLen : ℕ) : ℕ :=
  2 * rmSkipEncListsCost rIN + (pushVertPairCost + pushPairCost + 240) * tblLen + 260

theorem liftOnePieceP2BrTr_meets {w : ℕ} {prog : Program} {f skipEncP appBrP appTrP : ℕ}
    (hp : prog.procs[f]? = some (liftOnePieceP2BrTrProg skipEncP appBrP appTrP))
    (hskip : Meets w prog skipEncP ((rmSkipEncListsSpec w).withCost fun ls _ => rmSkipEncListsCost ls.length))
    (happBr : Meets w prog appBrP ((applyLocalBranchesSpec w).withCost fun x _ => applyLocalBranchesCost x.2.2.2.2.1))
    (happTr : Meets w prog appTrP ((applyLocalTreesSpec w).withCost fun x _ => applyLocalTreesCost x.2.2.2.2.1)) :
    Meets w prog f ((liftOnePieceP2BrTrSpec w).withCost fun x _ =>
      liftOnePieceP2BrTrCost x.2.2.2.2.1.graph.n (x.1.tblFn x.2.1).length) := by
  sep_enter ⟨gl, i, numParts, partBr, R_i, W_i, seenV0, bPairs0, eCap, ePairs0⟩ with hpre
  rcases hpre with ⟨hi, hWi_valid, hnp_le, hpb_len, hpbW, hWi_le_cap, hWi_le_tbl, hseen0, heCap,
     hrINW, h2gW, h2eW, hpbPtrW, hwiW, hovoW, hovdW, hoeoW, hoedW, hsW, hbpW, hblW, hepW, helW⟩
  have hw1 : 1 < 2 ^ w := by wr_omega
  let fi : Fin gl.c := ⟨i, hi⟩
  have horigVFn_i : gl.origVFn i = (List.range (gl.CG.origPiece fi).n).map (gl.CG.origVert fi) := by
    simp [GlueLayout.origVFn, hi, fi]
  have horigEFn_i : gl.origEFn i = (List.range (gl.CG.origPiece fi).m).map (gl.CG.origEdge fi) := by
    simp [GlueLayout.origEFn, hi, fi]
  have hovo_off_len : (offsets gl.c gl.origVFn).length = gl.c + 1 := length_offsets gl.c gl.origVFn
  have hoeo_off_len : (offsets gl.c gl.origEFn).length = gl.c + 1 := length_offsets gl.c gl.origEFn
  have hovo_u : (offsets gl.c gl.origVFn)[i]'(by wr_omega) = start gl.origVFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hoeo_u : (offsets gl.c gl.origEFn)[i]'(by wr_omega) = start gl.origEFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hov_sliceW : origVDataPtr + start gl.origVFn i + (gl.origVFn i).length < 2 ^ w := by
    have := start_mono gl.origVFn (show i + 1 ≤ gl.c by wr_omega); rw [start_succ] at this; wr_omega
  have hoe_sliceW : origEDataPtr + start gl.origEFn i + (gl.origEFn i).length < 2 ^ w := by
    have := start_mono gl.origEFn (show i + 1 ≤ gl.c by wr_omega); rw [start_succ] at this; wr_omega
  have hWi_enc : W_i.encode = encLists W_i.branches ++ encLists W_i.branchTrees ++ encList W_i.joinEdges := rfl
  have hWi_sum_len : W_i.encode.length = (encLists W_i.branches).length + (encLists W_i.branchTrees).length +
      (encList W_i.joinEdges).length := by rw [hWi_enc, List.length_append, List.length_append]
  have hWi_rejoin : Assn.list wIBuf (encLists W_i.branches) *
      Assn.list (wIBuf + (encLists W_i.branches).length) (encLists W_i.branchTrees) *
      Assn.list (wIBuf + (encLists W_i.branches).length + (encLists W_i.branchTrees).length) (encList W_i.joinEdges) =
      Assn.list wIBuf W_i.encode := by
    rw [hWi_enc, Assn.list_append, Assn.list_append, List.length_append, ← Nat.add_assoc]
  have hov_br : ∀ idx < W_i.branches.length, ∀ z ∈ W_i.branches.getD idx [],
      z < (gl.origVFn i).length ∧ (gl.origVFn i).getD z 0 < gl.G.n := fun idx hidx z hz => by
    rw [hWi_valid.1] at hidx
    have hz_lt : z < (gl.CG.origPiece fi).n := (hWi_valid.2.2.2.1 idx hidx).2.1 z (List.mem_toFinset.mpr hz)
    have hlen_ov : (gl.origVFn i).length = (gl.CG.origPiece fi).n := by simp [horigVFn_i]
    refine ⟨by wr_omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp only [horigVFn_i, List.getElem_map, List.getElem_range]
    exact gl.CG.origVert_lt fi z hz_lt
  have hoe_tr : ∀ idx < W_i.branchTrees.length, ∀ e ∈ W_i.branchTrees.getD idx [], e < (gl.origEFn i).length := fun idx hidx e he => by
    rw [hWi_valid.2.1] at hidx
    have he_lt : e < (gl.CG.origPiece fi).m := ((hWi_valid.2.2.2.1 idx hidx).2.2.2.2.1 e he).1
    simpa [horigEFn_i] using he_lt
  have htr_sum_le : ((W_i.branchTrees.take numParts).map List.length).sum ≤ (gl.tblFn i).length :=
    le_trans (encLists_sum_len_le W_i.branchTrees numParts) (by wr_omega)
  have hbr_len : W_i.branches.length = R_i.graph.n := hWi_valid.1
  have htr_len : W_i.branchTrees.length = R_i.graph.n := hWi_valid.2.1
  sep_apply (show Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn =
      Assn.list origVOffPtr (offsets gl.c gl.origVFn) * Assn.list origVDataPtr (targets gl.c gl.origVFn) from rfl)
  sep_apply (show Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn =
      Assn.list origEOffPtr (offsets gl.c gl.origEFn) * Assn.list origEDataPtr (targets gl.c gl.origEFn) from rfl)
  sep_step -- ovS
  have hovS_eq : ovS = start gl.origVFn i := by rw [‹ovS = _›]; exact hovo_u
  subst hovS_eq
  sep_step -- oeS
  have hoeS_eq : oeS = start gl.origEFn i := by rw [‹oeS = _›]; exact hoeo_u
  subst hoeS_eq
  sep_apply hWi_rejoin.symm
  sep_step from W_i.branches -- tPtr := skipEncP(wIBuf)
  sep_step from W_i.branchTrees -- jPtr := skipEncP(tPtr)
  have hov_rejoin := targets_rejoin_piece origVDataPtr gl.c i gl.origVFn hi
  have hoe_rejoin := targets_rejoin_piece origEDataPtr gl.c i gl.origEFn hi
  sep_apply hov_rejoin.symm
  sep_step from (gl.G.n, numParts, partBr, gl.origVFn i, W_i.branches, seenV0, bPairs0) -- appBrP
  sep_apply hov_rejoin
  sep_apply hoe_rejoin.symm
  sep_step from (eCap, numParts, partBr, gl.origEFn i, W_i.branchTrees, ePairs0) -- appTrP
  sep_apply hoe_rejoin
  sep_apply hWi_rejoin
  sep_apply (show Assn.list origVOffPtr (offsets gl.c gl.origVFn) * Assn.list origVDataPtr (targets gl.c gl.origVFn) =
      Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn from rfl)
  sep_apply (show Assn.list origEOffPtr (offsets gl.c gl.origEFn) * Assn.list origEDataPtr (targets gl.c gl.origEFn) =
      Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn from rfl)
  sep_step -- return jPtr
  have hcost_bt : 2 * rmSkipEncListsCost R_i.graph.n + applyLocalBranchesCost W_i.branches +
      applyLocalTreesCost W_i.branchTrees + 100 ≤ liftOnePieceP2BrTrCost R_i.graph.n (gl.tblFn i).length := by
    unfold liftOnePieceP2BrTrCost applyLocalBranchesCost applyLocalTreesCost
    have h1 : (pushVertPairCost + 120) * (encLists W_i.branches).length ≤ (pushVertPairCost + 120) * (gl.tblFn i).length :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have h2 : (pushPairCost + 120) * (encLists W_i.branchTrees).length ≤ (pushPairCost + 120) * (gl.tblFn i).length :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have h3 : (pushVertPairCost + pushPairCost + 240) * (gl.tblFn i).length =
        (pushVertPairCost + 120) * (gl.tblFn i).length + (pushPairCost + 120) * (gl.tblFn i).length := by ring
    wr_omega
  rw [hbr_len, htr_len]; wr_omega

end MinorDecomp
