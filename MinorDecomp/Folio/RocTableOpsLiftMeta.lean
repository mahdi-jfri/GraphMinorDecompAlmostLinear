module

public import MinorDecomp.Folio.RocTableOpsLiftMath
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Entry 2 (`liftBagStep`) Phase 0 & Metadata Builders (`RocTableOpsLiftMeta`)

Implements and verifies the four small Word-RAM helpers that run before scanning `W_J`:
1. `rocMeasureFolioTblProg`: computes `tblEnd = tblPtr + (encodeFolioTable entries).length` in a
   single linear pass using `skipSrcEntryProg`.
2. `rocBuildVOwnerProg`: builds `rocBagVOwnerList V` (`[0..V.J.n-1]`) in `O(V.J.n + deg)` time
   using `WordRAM.Std.fill`.
3. `rocCopyGraphEndsProg`: copies `H.edges.map Prod.fst` and `H.edges.map Prod.snd` out of
   `H.encode` into two contiguous buffers in `O(H.m)` time.
4. `rocBuildEdgeMetaProg`: builds `rocBagESupList V`, `rocBagELocUList V`, `rocBagELocVList V`
   (`[0..V.J.m-1]`) in `O(V.J.m + deg)` time.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `rocMeasureFolioTblProg` -/

wram_def rocMeasureFolioTblProg (skipSrcP : ℕ) (tblPtr) {
  cnt := mem[tblPtr]
  cur := tblPtr + 1
  for i in 0 .. cnt {
    cur := skipSrcP(1, cur)
    cur := cur
  }
  return cur
}

def rocMeasureFolioTblCost (entries : List (ConcreteRow × RowWitness)) : ℕ :=
  (entries.map fun e => skipSrcEntryCost (.inr e) + 50).sum + 10 * entries.length + 80

def rocMeasureFolioTblSpec (w : ℕ) : Spec (List (ConcreteRow × RowWitness)) where
  pre := fun entries args => ⨆ (tblPtr : ℕ),
    ⌜args = [tblPtr] ∧
      (∀ e ∈ entries, e.1.labels.length = e.1.graph.n ∧
        e.2.branches.length = e.1.graph.n ∧ e.2.branchTrees.length = e.1.graph.n ∧
        e.2.joinEdges.length = e.1.graph.m ∧
        e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
      tblPtr + (encodeFolioTable entries).length < 2 ^ w ∧
      entries.length + 2 < 2 ^ w⌝ *
    Assn.list tblPtr (encodeFolioTable entries)
  post := fun entries args res => ⨆ (tblPtr : ℕ),
    ⌜args = [tblPtr] ∧ res = tblPtr + (encodeFolioTable entries).length⌝ *
    Assn.list tblPtr (encodeFolioTable entries)

private lemma encodeFolioTable_flatMap_src (entries : List (ConcreteRow × RowWitness)) :
    encodeFolioTable entries = entries.length :: entries.flatMap (fun e => srcEntryWords (.inr e)) := rfl

private lemma flatMap_src_take_drop (entries : List (ConcreteRow × RowWitness)) {i : ℕ}
    (hi : i < entries.length) :
    entries.flatMap (fun e => srcEntryWords (.inr e)) =
      (entries.take i).flatMap (fun e => srcEntryWords (.inr e)) ++
      srcEntryWords (.inr (entries[i]'hi)) ++
      (entries.drop (i + 1)).flatMap (fun e => srcEntryWords (.inr e)) := by
  conv_lhs => rw [← List.take_append_drop i entries, List.drop_eq_getElem_cons hi]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private lemma flatMap_src_take_succ (entries : List (ConcreteRow × RowWitness)) {i : ℕ}
    (hi : i < entries.length) :
    (entries.take (i + 1)).flatMap (fun e => srcEntryWords (.inr e)) =
      (entries.take i).flatMap (fun e => srcEntryWords (.inr e)) ++
      srcEntryWords (.inr (entries[i]'hi)) := by
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton]

private lemma map_sum_drop_cons {α : Type*} (f : α → ℕ) (l : List α) {i : ℕ} (hi : i < l.length) :
    ((l.drop i).map f).sum = f (l[i]'hi) + ((l.drop (i + 1)).map f).sum := by
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

theorem rocMeasureFolioTbl_meets {w : ℕ} {prog : Program} {f skipSrcP : ℕ}
    (hp : prog.procs[f]? = some (rocMeasureFolioTblProg skipSrcP))
    (hskip : Meets w prog skipSrcP ((skipSrcEntrySpec w).withCost fun ent _ => skipSrcEntryCost ent)) :
    Meets w prog f ((rocMeasureFolioTblSpec w).withCost fun entries _ => rocMeasureFolioTblCost entries) := by
  sep_enter entries with hent htblW hcntW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have htbl_pos : 1 ≤ (encodeFolioTable entries).length := by simp [encodeFolioTable]
  let fEnc : ConcreteRow × RowWitness → List ℕ := fun e => srcEntryWords (.inr e)
  let fCost : ConcreteRow × RowWitness → ℕ := fun e => skipSrcEntryCost (.inr e) + 50
  sep_apply (show Assn.list tblPtr (encodeFolioTable entries) =
      (tblPtr ↦ entries.length) *
      Assn.list (tblPtr + 1) ((entries.take 0).flatMap fEnc) *
      Assn.list (tblPtr + 1 + ((entries.take 0).flatMap fEnc).length) ((entries.drop 0).flatMap fEnc) by
    simp only [encodeFolioTable_flatMap_src, Assn.list_cons, List.take_zero, List.flatMap_nil,
      List.length_nil, Nat.add_zero, List.drop_zero, Assn.list_nil, mul_one]; rfl)
  sep_step -- cnt := mem[tblPtr]
  sep_step -- cur := tblPtr + 1
  unfold rocMeasureFolioTblCost
  have hdrop0 : ((entries.drop 0).map fCost).sum =
      (entries.map fun e => skipSrcEntryCost (.inr e) + 50).sum := rfl
  sep_for fun i =>
    ⟨[tblPtr, entries.length, tblPtr + 1 + ((entries.take i).flatMap fEnc).length, i],
      i ≤ entries.length,
      ((entries.drop i).map fCost).sum + 20,
      [(tblPtr ↦ entries.length),
       Assn.list (tblPtr + 1) ((entries.take i).flatMap fEnc),
       Assn.list (tblPtr + 1 + ((entries.take i).flatMap fEnc).length) ((entries.drop i).flatMap fEnc)]⟩
  · -- body `i < entries.length`
    have hsplit : (entries.drop i).flatMap fEnc =
        fEnc (entries[i]'hhi) ++ (entries.drop (i + 1)).flatMap fEnc := by
      rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons]
    sep_apply (show Assn.list (tblPtr + 1 + ((entries.take i).flatMap fEnc).length) ((entries.drop i).flatMap fEnc) =
        Assn.list (tblPtr + 1 + ((entries.take i).flatMap fEnc).length) (srcEntryWords (.inr (entries[i]'hhi))) *
        Assn.list (tblPtr + 1 + ((entries.take i).flatMap fEnc).length + (srcEntryWords (.inr (entries[i]'hhi))).length)
          ((entries.drop (i + 1)).flatMap fEnc) by
      rw [hsplit, Assn.list_append])
    obtain ⟨hlbl, hbr, htr, hjn, hnW, hmW⟩ := hent (entries[i]'hhi) (List.getElem_mem hhi)
    have hlbl' : (srcEntryRow (.inr (entries[i]'hhi))).labels.length =
        (srcEntryRow (.inr (entries[i]'hhi))).graph.n := hlbl
    have hnW' : (srcEntryRow (.inr (entries[i]'hhi))).graph.n + 2 < 2 ^ w := hnW
    have hmW' : (srcEntryRow (.inr (entries[i]'hhi))).graph.m + 2 < 2 ^ w := hmW
    have hlen_full : (encodeFolioTable entries).length =
        1 + ((entries.take i).flatMap fEnc).length + (srcEntryWords (.inr (entries[i]'hhi))).length +
        ((entries.drop (i + 1)).flatMap fEnc).length := by
      rw [encodeFolioTable_flatMap_src, List.length_cons, flatMap_src_take_drop entries hhi,
        List.length_append, List.length_append]; dsimp only [fEnc]; wr_omega
    have hsPosW : tblPtr + 1 + ((entries.take i).flatMap fEnc).length +
        (srcEntryWords (.inr (entries[i]'hhi))).length < 2 ^ w := by wr_omega
    have hcost_step : ((entries.drop i).map fCost).sum =
        skipSrcEntryCost (.inr (entries[i]'hhi)) + 50 + ((entries.drop (i + 1)).map fCost).sum :=
      map_sum_drop_cons fCost entries hhi
    have hlen_succ : ((entries.take (i + 1)).flatMap fEnc).length =
        ((entries.take i).flatMap fEnc).length + (srcEntryWords (.inr (entries[i]'hhi))).length := by
      rw [flatMap_src_take_succ entries hhi, List.length_append]
    sep_step from (Sum.inr (entries[i]'hhi)) -- skipSrcP(1, cur)
    have hmerge : Assn.list (tblPtr + 1) ((entries.take i).flatMap fEnc) *
        Assn.list (tblPtr + 1 + ((entries.take i).flatMap fEnc).length) (srcEntryWords (.inr (entries[i]'hhi))) =
        Assn.list (tblPtr + 1) ((entries.take (i + 1)).flatMap fEnc) := by
      rw [flatMap_src_take_succ entries hhi, Assn.list_append]
    sep_apply hmerge
    sep_step -- cur := cur
  · -- exit `i = entries.length`
    have htake : entries.take entries.length = entries := List.take_length
    have hdrop : entries.drop entries.length = [] := List.drop_length
    have hlen_eq : (encodeFolioTable entries).length = 1 + (entries.flatMap fEnc).length := by
      rw [encodeFolioTable_flatMap_src, List.length_cons]; dsimp only [fEnc]; wr_omega
    sep_apply (show (tblPtr ↦ entries.length) *
        Assn.list (tblPtr + 1) ((entries.take entries.length).flatMap fEnc) *
        Assn.list (tblPtr + 1 + ((entries.take entries.length).flatMap fEnc).length)
          ((entries.drop entries.length).flatMap fEnc) =
        Assn.list tblPtr (encodeFolioTable entries) by
      rw [htake, hdrop, List.flatMap_nil, Assn.list_nil, mul_one,
        encodeFolioTable_flatMap_src, Assn.list_cons])
    sep_step
    rw [htake]; wr_omega

/-! ## Section 2: FlatMap characterizations of bag metadata lists -/

section MetaLists

variable {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)

theorem rocBagVOwnerList_length : (rocBagVOwnerList V).length = V.J.n := by
  simp [rocBagVOwnerList]

theorem rocBagVOwnerList_getD {v : ℕ} (hv : v < V.J.n) :
    (rocBagVOwnerList V).getD v 0 = rocBagVOwner V v := by
  rw [rocBagVOwnerList, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]

theorem rocBagESupList_length : (rocBagESupList V).length = V.J.m := by
  simp [rocBagESupList]

theorem rocBagESupList_getD {eid : ℕ} (heid : eid < V.J.m) :
    (rocBagESupList V).getD eid 0 = rocBagESup V eid := by
  rw [rocBagESupList, List.getD_eq_getElem _ _ (by simp [heid]), List.getElem_map, List.getElem_range]

theorem rocBagELocUList_length : (rocBagELocUList V).length = V.J.m := by
  simp [rocBagELocUList]

theorem rocBagELocVList_length : (rocBagELocVList V).length = V.J.m := by
  simp [rocBagELocVList]

private lemma rocBagVOwner_prefix_len (k : ℕ) :
    (List.replicate V.B.length 0 ++
      (List.range k).flatMap fun i => List.replicate (rocBagChPriv V i) (i + 1)).length =
    rocBagBaseAt V k := by
  induction k with
  | zero => simp [rocBagBaseAt]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
      List.length_append, ih, List.length_replicate, rocBagBaseAt_succ]

private lemma rocBagVOwnerList_eq_flatMap :
    rocBagVOwnerList V =
      List.replicate V.B.length 0 ++
      (List.range V.chGraphs.length).flatMap fun i => List.replicate (rocBagChPriv V i) (i + 1) := by
  have hlen : (List.replicate V.B.length 0 ++
      (List.range V.chGraphs.length).flatMap fun i => List.replicate (rocBagChPriv V i) (i + 1)).length = V.J.n := by
    rw [rocBagVOwner_prefix_len, rocBagBaseAt_full]
  apply List.ext_getElem (by rw [rocBagVOwnerList_length, hlen])
  intro v hv _
  rw [rocBagVOwnerList_length] at hv
  rw [← List.getD_eq_getElem _ 0 (by rw [rocBagVOwnerList_length]; exact hv),
    rocBagVOwnerList_getD V hv]
  rw [← List.getD_eq_getElem _ 0 (by rw [hlen]; exact hv)]
  by_cases hlt : v < V.B.length
  · rw [rocBagVOwner_ctx V hlt, List.getD_append _ _ _ _ (by simp [hlt]),
      List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
  · obtain ⟨i, hi, h1, h2⟩ := rocBag_exists_priv_interval V (by wr_omega) hv
    rw [(rocBagVOwner_priv V hi h1 h2).1]
    have hpre_len : ∀ n, ((List.range n).flatMap fun j => List.replicate (rocBagChPriv V j) (j + 1)).length =
        rocBagBaseAt V n - V.B.length := fun n => by
      have := rocBagVOwner_prefix_len V n
      rw [List.length_append, List.length_replicate] at this; wr_omega
    have hrange : List.range V.chGraphs.length =
        List.range i ++ i :: (List.range V.chGraphs.length).drop (i + 1) := by
      have ht : (List.range V.chGraphs.length).take i = List.range i := by
        rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hi)]
      have hd : (List.range V.chGraphs.length).drop i = i :: (List.range V.chGraphs.length).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi]), List.getElem_range]
      rw [← ht, ← hd, List.take_append_drop]
    have hbase_ge : V.B.length ≤ rocBagBaseAt V i := by unfold rocBagBaseAt; wr_omega
    rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
    rw [List.length_replicate, hrange, List.flatMap_append, List.flatMap_cons,
      List.getD_append_right _ _ _ _ (by rw [hpre_len]; wr_omega)]
    have hoff : v - V.B.length - ((List.range i).flatMap fun j => List.replicate (rocBagChPriv V j) (j + 1)).length =
        v - rocBagBaseAt V i := by rw [hpre_len]; wr_omega
    rw [hoff]
    have hlt_priv : v - rocBagBaseAt V i < rocBagChPriv V i := by
      rw [rocBagBaseAt_succ] at h2; wr_omega
    rw [List.getD_append _ _ _ _ (by simp [hlt_priv]),
      List.getD_eq_getElem _ _ (by simp [hlt_priv]), List.getElem_replicate]

private lemma rocBagEdge_prefix_len (f : ℕ → List ℕ)
    (hf : ∀ i, (f i).length = (V.chGraphs.getD i ⟨0, []⟩).m) (k : ℕ) :
    (List.replicate V.ownedE.length 0 ++ (List.range k).flatMap f).length = rocBagChEdgeOff V k := by
  induction k with
  | zero => simp [rocBagChEdgeOff]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
      List.length_append, ih, hf k, rocBagChEdgeOff_succ]

private lemma rocBagEdgeList_eq_flatMap (g : ℕ → ℕ) (f : ℕ → List ℕ)
    (hf_len : ∀ i, (f i).length = (V.chGraphs.getD i ⟨0, []⟩).m)
    (hg_ctx : ∀ eid < V.ownedE.length, g eid = 0)
    (hg_piece : ∀ i < V.chGraphs.length, ∀ eid,
      rocBagChEdgeOff V i ≤ eid → eid < rocBagChEdgeOff V (i + 1) →
      g eid = (f i).getD (eid - rocBagChEdgeOff V i) 0) :
    (List.range V.J.m).map g =
      List.replicate V.ownedE.length 0 ++ (List.range V.chGraphs.length).flatMap f := by
  have hlen : (List.replicate V.ownedE.length 0 ++ (List.range V.chGraphs.length).flatMap f).length = V.J.m := by
    rw [rocBagEdge_prefix_len V f hf_len, rocBag_J_m_eq]
  apply List.ext_getElem (by rw [List.length_map, List.length_range, hlen])
  intro eid heid _
  rw [List.length_map, List.length_range] at heid
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 (by rw [hlen]; exact heid)]
  by_cases hlt : eid < V.ownedE.length
  · rw [hg_ctx eid hlt, List.getD_append _ _ _ _ (by simp [hlt]),
      List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
  · obtain ⟨i, hi, h1, h2⟩ := rocBag_exists_edge_interval V (by wr_omega) heid
    rw [hg_piece i hi eid h1 h2]
    have hpre_len : ∀ n, ((List.range n).flatMap f).length = rocBagChEdgeOff V n - V.ownedE.length := fun n => by
      have := rocBagEdge_prefix_len V f hf_len n
      rw [List.length_append, List.length_replicate] at this; wr_omega
    have hrange : List.range V.chGraphs.length =
        List.range i ++ i :: (List.range V.chGraphs.length).drop (i + 1) := by
      have ht : (List.range V.chGraphs.length).take i = List.range i := by
        rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hi)]
      have hd : (List.range V.chGraphs.length).drop i = i :: (List.range V.chGraphs.length).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi]), List.getElem_range]
      rw [← ht, ← hd, List.take_append_drop]
    have hoff_ge : V.ownedE.length ≤ rocBagChEdgeOff V i := by unfold rocBagChEdgeOff; wr_omega
    rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
    rw [List.length_replicate, hrange, List.flatMap_append, List.flatMap_cons,
      List.getD_append_right _ _ _ _ (by rw [hpre_len]; wr_omega)]
    have hoff : eid - V.ownedE.length - ((List.range i).flatMap f).length = eid - rocBagChEdgeOff V i := by
      rw [hpre_len]; wr_omega
    rw [hoff]
    have hlt_m : eid - rocBagChEdgeOff V i < (f i).length := by
      rw [hf_len, rocBagChEdgeOff_succ] at *; wr_omega
    rw [List.getD_append _ _ _ _ hlt_m]

private lemma rocBagESupList_eq_flatMap :
    rocBagESupList V =
      List.replicate V.ownedE.length 0 ++
      (List.range V.chGraphs.length).flatMap fun i => List.replicate (V.chGraphs.getD i ⟨0, []⟩).m (i + 1) :=
  rocBagEdgeList_eq_flatMap V (rocBagESup V)
    (fun i => List.replicate (V.chGraphs.getD i ⟨0, []⟩).m (i + 1))
    (fun _ => List.length_replicate)
    (fun _ hlt => rocBagESup_ctx V hlt)
    (fun i hi eid h1 h2 => by
      have ht : eid - rocBagChEdgeOff V i < (V.chGraphs.getD i ⟨0, []⟩).m := by
        rw [rocBagChEdgeOff_succ] at h2; wr_omega
      rw [(rocBagESup_piece V hi h1 h2).1, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact ht),
        List.getElem_replicate])

private lemma rocBagELocUList_eq_flatMap :
    rocBagELocUList V =
      List.replicate V.ownedE.length 0 ++
      (List.range V.chGraphs.length).flatMap fun i => (V.chGraphs.getD i ⟨0, []⟩).edges.map Prod.fst :=
  rocBagEdgeList_eq_flatMap V (rocBagELocU V)
    (fun i => (V.chGraphs.getD i ⟨0, []⟩).edges.map Prod.fst)
    (fun _ => List.length_map _)
    (fun eid hlt => by
      unfold rocBagELocU
      have hnone : (List.range V.chGraphs.length).find? (fun i =>
          decide (rocBagChEdgeOff V i ≤ eid ∧ eid < rocBagChEdgeOff V (i + 1))) = none := by
        rw [List.find?_eq_none]; intro i _
        have : V.ownedE.length ≤ rocBagChEdgeOff V i := by unfold rocBagChEdgeOff; wr_omega
        simp; wr_omega
      rw [hnone])
    (fun i hi eid h1 h2 => by
      have ht : eid - rocBagChEdgeOff V i < (V.chGraphs.getD i ⟨0, []⟩).edges.length := by
        rw [rocBagChEdgeOff_succ] at h2; unfold Graph.m at h2; wr_omega
      rw [(rocBagESup_piece V hi h1 h2).2.1,
        List.getD_eq_getElem ((V.chGraphs.getD i ⟨0, []⟩).edges.map Prod.fst) 0 (by rw [List.length_map]; exact ht),
        List.getElem_map, List.getD_eq_getElem _ _ ht])

private lemma rocBagELocVList_eq_flatMap :
    rocBagELocVList V =
      List.replicate V.ownedE.length 0 ++
      (List.range V.chGraphs.length).flatMap fun i => (V.chGraphs.getD i ⟨0, []⟩).edges.map Prod.snd :=
  rocBagEdgeList_eq_flatMap V (rocBagELocV V)
    (fun i => (V.chGraphs.getD i ⟨0, []⟩).edges.map Prod.snd)
    (fun _ => List.length_map _)
    (fun eid hlt => by
      unfold rocBagELocV
      have hnone : (List.range V.chGraphs.length).find? (fun i =>
          decide (rocBagChEdgeOff V i ≤ eid ∧ eid < rocBagChEdgeOff V (i + 1))) = none := by
        rw [List.find?_eq_none]; intro i _
        have : V.ownedE.length ≤ rocBagChEdgeOff V i := by unfold rocBagChEdgeOff; wr_omega
        simp; wr_omega
      rw [hnone])
    (fun i hi eid h1 h2 => by
      have ht : eid - rocBagChEdgeOff V i < (V.chGraphs.getD i ⟨0, []⟩).edges.length := by
        rw [rocBagChEdgeOff_succ] at h2; unfold Graph.m at h2; wr_omega
      rw [(rocBagESup_piece V hi h1 h2).2.2,
        List.getD_eq_getElem ((V.chGraphs.getD i ⟨0, []⟩).edges.map Prod.snd) 0 (by rw [List.length_map]; exact ht),
        List.getElem_map, List.getD_eq_getElem _ _ ht])

end MetaLists

/-! ## Section 3: Helper to merge the child-graphs product assertion -/

private lemma range_prod_take_succ (f : ℕ → Assn) (i : ℕ) :
    ((List.range (i + 1)).map f).prod = ((List.range i).map f).prod * f i := by
  rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one]

/-! ## Section 4: `rocBuildVOwnerProg` -/

wram_def rocBuildVOwnerProg (fillP : ℕ) (bLen, deg, scOffPtr, basePtr, chGPtrArr, vOwnerPtr) {
  tmp := fillP(vOwnerPtr, bLen, 0)
  for i in 0 .. deg {
    a_i := mem[scOffPtr + i + 1] - mem[scOffPtr + i]
    base_i := mem[basePtr + i]
    hPtr := mem[chGPtrArr + i]
    n_i := mem[hPtr]
    priv_i := n_i - a_i
    tmp := fillP(vOwnerPtr + base_i, priv_i, i + 1)
    tmp := 0
    a_i := 0
    base_i := 0
    hPtr := 0
    n_i := 0
    priv_i := 0
  }
  return 0
}

def rocBuildVOwnerCost (jN deg : ℕ) : ℕ :=
  14 * jN + 120 * deg + 90

structure RocBuildVOwnerInput where
  G : Graph
  d' : ℕ
  eMax : ℕ
  V : BagAssemblyView G d' eMax
  scOffPtr : ℕ
  scValPtr : ℕ
  basePtr : ℕ
  chGPtrArr : ℕ
  chGPtrs : List ℕ
  vOwnerPtr : ℕ

def rocBuildVOwnerSpec (w : ℕ) : Spec RocBuildVOwnerInput where
  pre := fun x args =>
    let deg := x.V.chSeps.length
    ⌜args = [x.V.B.length, deg, x.scOffPtr, x.basePtr, x.chGPtrArr, x.vOwnerPtr] ∧
      x.chGPtrs.length = x.V.chGraphs.length ∧
      x.scOffPtr + (deg + 1) < 2 ^ w ∧
      x.basePtr + x.V.chBases.length < 2 ^ w ∧
      x.chGPtrArr + x.chGPtrs.length < 2 ^ w ∧
      (∀ i < x.V.chGraphs.length,
        x.chGPtrs.getD i 0 + (x.V.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w) ∧
      x.vOwnerPtr + x.V.J.n < 2 ^ w ∧
      deg + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj x.scOffPtr x.scValPtr deg (fun i => (x.V.chSeps.getD i []).map x.V.B.idxOf) *
    Assn.list x.basePtr x.V.chBases *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range x.V.chGraphs.length).map fun i =>
      Assn.list (x.chGPtrs.getD i 0) (x.V.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.block x.vOwnerPtr x.V.J.n
  post := fun x args res =>
    let deg := x.V.chSeps.length
    ⌜args = [x.V.B.length, deg, x.scOffPtr, x.basePtr, x.chGPtrArr, x.vOwnerPtr] ∧ res = 0⌝ *
    Assn.adj x.scOffPtr x.scValPtr deg (fun i => (x.V.chSeps.getD i []).map x.V.B.idxOf) *
    Assn.list x.basePtr x.V.chBases *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range x.V.chGraphs.length).map fun i =>
      Assn.list (x.chGPtrs.getD i 0) (x.V.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list x.vOwnerPtr (rocBagVOwnerList x.V)

theorem rocBuildVOwner_meets {w : ℕ} {prog : Program} {f fillP : ℕ}
    (hp : prog.procs[f]? = some (rocBuildVOwnerProg fillP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w prog f ((rocBuildVOwnerSpec w).withCost fun x _ => rocBuildVOwnerCost x.V.J.n x.V.chSeps.length) := by
  sep_enter x with hchPtrLen hscW hbaseW hchAW hchGW hvoW hdegW hw1
  wr_set V := x.V
  wr_set deg := V.chSeps.length
  have hdeg_cg : V.chGraphs.length = deg := V.hchLen
  have hdeg_cb : V.chBases.length = deg := V.hchBasesLen
  have hB_le : V.B.length ≤ V.J.n := V.hJ_n
  let scF : ℕ → List ℕ := fun i => (V.chSeps.getD i []).map V.B.idxOf
  let gA : ℕ → Assn := fun i => Assn.list (x.chGPtrs.getD i 0) (V.chGraphs.getD i ⟨0, []⟩).encode
  -- Split `vOwnerPtr` block into `[0..|B|-1]` and `[|B|..J.n-1]`
  sep_apply (show Assn.block x.vOwnerPtr V.J.n =
      Assn.block x.vOwnerPtr V.B.length * Assn.block (x.vOwnerPtr + V.B.length) (V.J.n - V.B.length) by
    conv_lhs => rw [show V.J.n = V.B.length + (V.J.n - V.B.length) by wr_omega, Assn.block_add])
  refine se_unpack_block
    (pre := [Assn.adj x.scOffPtr x.scValPtr deg scF,
             Assn.list x.basePtr V.chBases,
             Assn.list x.chGPtrArr x.chGPtrs,
             ((List.range V.chGraphs.length).map gA).prod])
    (post := [Assn.block (x.vOwnerPtr + V.B.length) (V.J.n - V.B.length)])
    fun xs0 hxs0 => ?_
  simp only [List.cons_append, List.nil_append]
  have hxs0_len : xs0.length = V.B.length := hxs0
  sep_step from (xs0, 0) -- fillP(vOwnerPtr, bLen, 0)
  rw [hxs0_len]
  -- Prepare `i = 0` shape for `sep_for`
  sep_apply (show Assn.adj x.scOffPtr x.scValPtr deg scF =
      Assn.list x.scOffPtr (offsets deg scF) * Assn.list x.scValPtr (targets deg scF) by rfl)
  sep_apply (show ((List.range V.chGraphs.length).map gA).prod =
      ((List.range 0).map gA).prod * (((List.range V.chGraphs.length).drop 0).map gA).prod by
    simp only [List.range_zero, List.map_nil, List.prod_nil, one_mul, List.drop_zero])
  sep_apply (show Assn.list x.vOwnerPtr (List.replicate V.B.length 0) =
      Assn.list x.vOwnerPtr (List.replicate V.B.length 0 ++
        (List.range 0).flatMap fun j => List.replicate (rocBagChPriv V j) (j + 1)) by
    simp only [List.range_zero, List.flatMap_nil, List.append_nil])
  sep_apply (show Assn.block (x.vOwnerPtr + V.B.length) (V.J.n - V.B.length) =
      Assn.block (x.vOwnerPtr + rocBagBaseAt V 0) (V.J.n - rocBagBaseAt V 0) by
    rw [rocBagBaseAt_zero])
  unfold rocBuildVOwnerCost
  have hbase0 : rocBagBaseAt V 0 = V.B.length := rocBagBaseAt_zero V
  sep_for fun i =>
    ⟨[V.B.length, deg, x.scOffPtr, x.basePtr, x.chGPtrArr, x.vOwnerPtr, 0, i, 0, 0, 0, 0, 0],
      i ≤ deg,
      14 * (V.J.n - rocBagBaseAt V i) + 110 * (deg - i) + 20,
      [Assn.list x.scOffPtr (offsets deg scF),
       Assn.list x.scValPtr (targets deg scF),
       Assn.list x.basePtr V.chBases,
       Assn.list x.chGPtrArr x.chGPtrs,
       ((List.range i).map gA).prod,
       (((List.range V.chGraphs.length).drop i).map gA).prod,
       Assn.list x.vOwnerPtr (List.replicate V.B.length 0 ++
         (List.range i).flatMap fun j => List.replicate (rocBagChPriv V j) (j + 1)),
       Assn.block (x.vOwnerPtr + rocBagBaseAt V i) (V.J.n - rocBagBaseAt V i)]⟩
  · -- body `i < deg`
    have hi_cg : i < V.chGraphs.length := hdeg_cg.symm ▸ hhi
    have hi_cb : i < V.chBases.length := hdeg_cb.symm ▸ hhi
    have hi_cp : i < x.chGPtrs.length := hchPtrLen.symm ▸ hi_cg
    have hoff_len : (offsets deg scF).length = deg + 1 := length_offsets deg scF
    have hoff_i : (offsets deg scF)[i]'(by rw [hoff_len]; wr_omega) = start scF i := by
      rw [← List.getD_eq_getElem _ 0 (by rw [hoff_len]; wr_omega)]; exact offsets_getD scF (by wr_omega)
    have hoff_s : (offsets deg scF)[i + 1]'(by rw [hoff_len]; wr_omega) = start scF (i + 1) := by
      rw [← List.getD_eq_getElem _ 0 (by rw [hoff_len]; wr_omega)]; exact offsets_getD scF (by wr_omega)
    have hdiff : start scF (i + 1) - start scF i = (V.chSeps.getD i []).length := by
      rw [start_succ]; simp only [scF, List.length_map]; wr_omega
    have hbase_eq : V.chBases[i]'hi_cb = rocBagBaseAt V i := by
      rw [← List.getD_eq_getElem _ 0 hi_cb]; exact rocBagBaseAt_eq_chBases V hi_cg
    have hbase_succ_le : rocBagBaseAt V (i + 1) ≤ V.J.n := by
      rw [← rocBagBaseAt_full V]; exact rocBagBaseAt_mono V (by wr_omega)
    have hbase_le_n : rocBagBaseAt V i ≤ V.J.n := le_trans (rocBagBaseAt_mono V (Nat.le_succ i)) hbase_succ_le
    sep_apply (show (((List.range V.chGraphs.length).drop i).map gA).prod =
        Assn.list (x.chGPtrs.getD i 0) (V.chGraphs.getD i ⟨0, []⟩).encode *
        (((List.range V.chGraphs.length).drop (i + 1)).map gA).prod by
      rw [List.drop_eq_getElem_cons (by simp [hi_cg]), List.getElem_range, List.map_cons, List.prod_cons])
    have hchPtr_eq : x.chGPtrs[i]'hi_cp = x.chGPtrs.getD i 0 := (List.getD_eq_getElem _ 0 hi_cp).symm
    have hG_enc_n : (V.chGraphs.getD i ⟨0, []⟩).encode[0]'(by simp [Graph.encode]) =
        (V.chGraphs.getD i ⟨0, []⟩).n := by simp [Graph.encode]
    have hG_enc_len : 0 < (V.chGraphs.getD i ⟨0, []⟩).encode.length := by simp [Graph.encode]
    have hsucc_eq := rocBagBaseAt_succ V i
    sep_apply (show Assn.block (x.vOwnerPtr + rocBagBaseAt V i) (V.J.n - rocBagBaseAt V i) =
        Assn.block (x.vOwnerPtr + rocBagBaseAt V i) (rocBagChPriv V i) *
        Assn.block (x.vOwnerPtr + rocBagBaseAt V (i + 1)) (V.J.n - rocBagBaseAt V (i + 1)) by
      conv_lhs => rw [show V.J.n - rocBagBaseAt V i = rocBagChPriv V i + (V.J.n - rocBagBaseAt V (i + 1)) by wr_omega,
        Assn.block_add]
      rw [show x.vOwnerPtr + rocBagBaseAt V i + rocBagChPriv V i = x.vOwnerPtr + rocBagBaseAt V (i + 1) by wr_omega])
    sep_step -- a_i
    sep_step -- base_i
    sep_step -- hPtr
    have ha_i : a_i = (V.chSeps.getD i []).length := by simp only [*]
    have hbase_i : base_i = rocBagBaseAt V i := by simp only [*]
    have hhPtr_i : hPtr = x.chGPtrs.getD i 0 := by simp only [*]
    rw [ha_i, hbase_i, hhPtr_i]
    sep_step -- n_i
    sep_step -- priv_i
    have hn_i : n_i = (V.chGraphs.getD i ⟨0, []⟩).n := by simp only [*]
    have hpriv_i : priv_i = rocBagChPriv V i := by simp only [*]; rfl
    rw [hn_i, hpriv_i]
    sep_apply (show ((List.range i).map gA).prod *
        Assn.list (x.chGPtrs.getD i 0) (V.chGraphs.getD i ⟨0, []⟩).encode =
        ((List.range (i + 1)).map gA).prod by
      exact (range_prod_take_succ gA i).symm)
    refine se_unpack_block
      (pre := [Assn.list x.scOffPtr (offsets deg scF),
               Assn.list x.scValPtr (targets deg scF),
               Assn.list x.basePtr V.chBases,
               Assn.list x.chGPtrArr x.chGPtrs,
               ((List.range (i + 1)).map gA).prod,
               (((List.range V.chGraphs.length).drop (i + 1)).map gA).prod,
               Assn.list x.vOwnerPtr (List.replicate V.B.length 0 ++
                 (List.range i).flatMap fun j => List.replicate (rocBagChPriv V j) (j + 1))])
      (post := [Assn.block (x.vOwnerPtr + rocBagBaseAt V (i + 1)) (V.J.n - rocBagBaseAt V (i + 1))])
      fun xsi hxsi => ?_
    simp only [List.cons_append, List.nil_append]
    have hxsi_len : xsi.length = rocBagChPriv V i := hxsi
    sep_step from (xsi, i + 1) -- fillP(vOwnerPtr + base_i, priv_i, i + 1)
    rw [hxsi_len]
    sep_apply (show Assn.list x.vOwnerPtr (List.replicate V.B.length 0 ++
          (List.range i).flatMap fun j => List.replicate (rocBagChPriv V j) (j + 1)) *
        Assn.list (x.vOwnerPtr + rocBagBaseAt V i) (List.replicate (rocBagChPriv V i) (i + 1)) =
        Assn.list x.vOwnerPtr (List.replicate V.B.length 0 ++
          (List.range (i + 1)).flatMap fun j => List.replicate (rocBagChPriv V j) (j + 1)) by
      conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
        Assn.list_append, rocBagVOwner_prefix_len])
    sep_run -- tmp := 0; a_i := 0; ...
  · -- exit `i = deg`
    have hdrop : (List.range V.chGraphs.length).drop deg = [] := by
      rw [← hdeg_cg, List.drop_eq_nil_iff, List.length_range]
    have hfull : rocBagBaseAt V deg = V.J.n := by rw [← hdeg_cg]; exact rocBagBaseAt_full V
    have hfull_cg : rocBagBaseAt V V.chGraphs.length = V.J.n := rocBagBaseAt_full V
    sep_apply (show (((List.range V.chGraphs.length).drop deg).map gA).prod = 1 by
      rw [hdrop, List.map_nil, List.prod_nil])
    sep_apply (show Assn.block (x.vOwnerPtr + rocBagBaseAt V deg) (V.J.n - rocBagBaseAt V deg) = 1 by
      rw [hfull, Nat.sub_self, Assn.block_zero])
    sep_apply (show Assn.list x.scOffPtr (offsets deg scF) * Assn.list x.scValPtr (targets deg scF) =
        Assn.adj x.scOffPtr x.scValPtr deg scF by rfl)
    rw [← hdeg_cg, ← rocBagVOwnerList_eq_flatMap V]
    sep_step

/-! ## Section 5: `rocCopyGraphEndsProg` and `rocBuildEdgeMetaProg` -/

wram_def rocCopyGraphEndsProg (hPtr, m, uOut, vOut) {
  for t in 0 .. m {
    mem[uOut + t] := mem[hPtr + 2 + 2 * t]
    mem[vOut + t] := mem[hPtr + 2 + 2 * t + 1]
  }
  return 0
}

def rocCopyGraphEndsCost (m : ℕ) : ℕ :=
  40 * m + 30

def rocCopyGraphEndsSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (H, us, vs) args => ⨆ (hPtr : ℕ) (uOut : ℕ) (vOut : ℕ),
    ⌜args = [hPtr, H.m, uOut, vOut] ∧
      us.length = H.m ∧ vs.length = H.m ∧
      hPtr + H.encode.length < 2 ^ w ∧
      uOut + H.m < 2 ^ w ∧ vOut + H.m < 2 ^ w ∧
      2 * H.m + 4 < 2 ^ w⌝ *
    Assn.list hPtr H.encode *
    Assn.list uOut us *
    Assn.list vOut vs
  post := fun (H, _us, _vs) args res => ⨆ (hPtr : ℕ) (uOut : ℕ) (vOut : ℕ),
    ⌜args = [hPtr, H.m, uOut, vOut] ∧ res = 0⌝ *
    Assn.list hPtr H.encode *
    Assn.list uOut (H.edges.map Prod.fst) *
    Assn.list vOut (H.edges.map Prod.snd)

private lemma graph_encode_edge_fst (H : Graph) {t : ℕ} (ht : t < H.edges.length) :
    H.encode[2 + 2 * t]'(by simp [Graph.encode, encPairs_length]; wr_omega) = (H.edges[t]'ht).1 := by
  have h1 : H.encode = H.n :: H.m :: edgeCells H.edges := by
    simp [Graph.encode, encPairs, Graph.m, edgeCells]
  have h2 : 2 + 2 * t = 2 * t + 2 := by wr_omega
  simp only [h1, h2, List.getElem_cons_succ]
  have haux : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (edgeCells es)[2 * k]'(by rw [length_edgeCells]; wr_omega) = (es[k]'hk).1 := by
    intro es; induction es with
    | nil => intro _ hk; simp at hk
    | cons p ps ih =>
      intro k hk; cases k with
      | zero => simp [edgeCells]
      | succ k' =>
        have hk' : k' < ps.length := by simp at hk; wr_omega
        have hc : edgeCells (p :: ps) = p.1 :: p.2 :: edgeCells ps := by simp [edgeCells]
        have hi : 2 * (k' + 1) = 2 * k' + 2 := by wr_omega
        simp only [hc, hi, List.getElem_cons_succ]
        exact ih k' hk'
  exact haux H.edges t ht

private lemma graph_encode_edge_snd (H : Graph) {t : ℕ} (ht : t < H.edges.length) :
    H.encode[2 + 2 * t + 1]'(by simp [Graph.encode, encPairs_length]; wr_omega) = (H.edges[t]'ht).2 := by
  have h1 : H.encode = H.n :: H.m :: edgeCells H.edges := by
    simp [Graph.encode, encPairs, Graph.m, edgeCells]
  have h2 : 2 + 2 * t + 1 = (2 * t + 1) + 2 := by wr_omega
  simp only [h1, h2, List.getElem_cons_succ]
  have haux : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (edgeCells es)[2 * k + 1]'(by rw [length_edgeCells]; wr_omega) = (es[k]'hk).2 := by
    intro es; induction es with
    | nil => intro _ hk; simp at hk
    | cons p ps ih =>
      intro k hk; cases k with
      | zero => simp [edgeCells]
      | succ k' =>
        have hk' : k' < ps.length := by simp at hk; wr_omega
        have hc : edgeCells (p :: ps) = p.1 :: p.2 :: edgeCells ps := by simp [edgeCells]
        have hi : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by wr_omega
        simp only [hc, hi, List.getElem_cons_succ]
        exact ih k' hk'
  exact haux H.edges t ht

theorem rocCopyGraphEnds_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some rocCopyGraphEndsProg) :
    Meets w prog f ((rocCopyGraphEndsSpec w).withCost fun x _ => rocCopyGraphEndsCost x.1.m) := by
  sep_enter ⟨H, us, vs⟩ with hus hvs hhW huW hvW hmW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hEnc_len : H.encode.length = 2 + 2 * H.m := by
    simp [Graph.encode, encPairs_length, Graph.m]; wr_omega
  sep_apply (show Assn.list uOut us = Assn.list uOut ((H.edges.map Prod.fst).take 0 ++ us.drop 0) by simp)
  sep_apply (show Assn.list vOut vs = Assn.list vOut ((H.edges.map Prod.snd).take 0 ++ vs.drop 0) by simp)
  unfold rocCopyGraphEndsCost
  sep_for fun t =>
    ⟨[hPtr, H.m, uOut, vOut, t], t ≤ H.m, 30 * (H.m - t) + 10,
      [Assn.list hPtr H.encode,
       Assn.list uOut ((H.edges.map Prod.fst).take t ++ us.drop t),
       Assn.list vOut ((H.edges.map Prod.snd).take t ++ vs.drop t)]⟩
  · -- body `t < H.m`
    have ht_e : t < H.edges.length := hhi
    sep_run
    · exact set_take_append_drop (by simp [ht_e]) (by simp [Graph.m, hus])
        (by simp only [List.getElem_map]; convert (graph_encode_edge_fst H ht_e).symm using 2; wr_omega)
    · exact set_take_append_drop (by simp [ht_e]) (by simp [Graph.m, hvs])
        (by simp only [List.getElem_map]; convert (graph_encode_edge_snd H ht_e).symm using 2; wr_omega)
  · -- exit `t = H.m`
    have htu : (H.edges.map Prod.fst).take H.m ++ us.drop H.m = H.edges.map Prod.fst := by
      rw [show H.m = (H.edges.map Prod.fst).length by simp [Graph.m], List.take_length,
        show (H.edges.map Prod.fst).length = us.length by simp [Graph.m, hus], List.drop_length, List.append_nil]
    have htv : (H.edges.map Prod.snd).take H.m ++ vs.drop H.m = H.edges.map Prod.snd := by
      rw [show H.m = (H.edges.map Prod.snd).length by simp [Graph.m], List.take_length,
        show (H.edges.map Prod.snd).length = vs.length by simp [Graph.m, hvs], List.drop_length, List.append_nil]
    rw [htu, htv]
    sep_step

wram_def rocBuildEdgeMetaProg (fillP copyEndsP : ℕ)
    (oeLen, deg, chGPtrArr, eSupPtr, eLocUPtr, eLocVPtr) {
  tmp := fillP(eSupPtr, oeLen, 0)
  tmp := fillP(eLocUPtr, oeLen, 0)
  tmp := fillP(eLocVPtr, oeLen, 0)
  eCur := oeLen
  for i in 0 .. deg {
    hPtr := mem[chGPtrArr + i]
    m_i := mem[hPtr + 1]
    tmp := fillP(eSupPtr + eCur, m_i, i + 1)
    tmp := copyEndsP(hPtr, m_i, eLocUPtr + eCur, eLocVPtr + eCur)
    eCur := eCur + m_i
    hPtr := 0
    m_i := 0
  }
  return 0
}

def rocBuildEdgeMetaCost (jM deg : ℕ) : ℕ :=
  80 * jM + 130 * deg + 150

structure RocBuildEdgeMetaInput where
  G : Graph
  d' : ℕ
  eMax : ℕ
  V : BagAssemblyView G d' eMax
  chGPtrArr : ℕ
  chGPtrs : List ℕ
  eSupPtr : ℕ
  eLocUPtr : ℕ
  eLocVPtr : ℕ

def rocBuildEdgeMetaSpec (w : ℕ) : Spec RocBuildEdgeMetaInput where
  pre := fun x args =>
    let deg := x.V.chSeps.length
    ⌜args = [x.V.ownedE.length, deg, x.chGPtrArr, x.eSupPtr, x.eLocUPtr, x.eLocVPtr] ∧
      x.chGPtrs.length = x.V.chGraphs.length ∧
      x.chGPtrArr + x.chGPtrs.length < 2 ^ w ∧
      (∀ i < x.V.chGraphs.length,
        x.chGPtrs.getD i 0 + (x.V.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w) ∧
      x.eSupPtr + x.V.J.m < 2 ^ w ∧
      x.eLocUPtr + x.V.J.m < 2 ^ w ∧
      x.eLocVPtr + x.V.J.m < 2 ^ w ∧
      2 * x.V.J.m + 4 < 2 ^ w ∧ deg + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range x.V.chGraphs.length).map fun i =>
      Assn.list (x.chGPtrs.getD i 0) (x.V.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.block x.eSupPtr x.V.J.m *
    Assn.block x.eLocUPtr x.V.J.m *
    Assn.block x.eLocVPtr x.V.J.m
  post := fun x args res =>
    let deg := x.V.chSeps.length
    ⌜args = [x.V.ownedE.length, deg, x.chGPtrArr, x.eSupPtr, x.eLocUPtr, x.eLocVPtr] ∧ res = 0⌝ *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range x.V.chGraphs.length).map fun i =>
      Assn.list (x.chGPtrs.getD i 0) (x.V.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list x.eSupPtr (rocBagESupList x.V) *
    Assn.list x.eLocUPtr (rocBagELocUList x.V) *
    Assn.list x.eLocVPtr (rocBagELocVList x.V)

theorem rocBuildEdgeMeta_meets {w : ℕ} {prog : Program} {f fillP copyEndsP : ℕ}
    (hp : prog.procs[f]? = some (rocBuildEdgeMetaProg fillP copyEndsP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hcopy : Meets w prog copyEndsP ((rocCopyGraphEndsSpec w).withCost fun x _ => rocCopyGraphEndsCost x.1.m)) :
    Meets w prog f ((rocBuildEdgeMetaSpec w).withCost fun x _ => rocBuildEdgeMetaCost x.V.J.m x.V.chSeps.length) := by
  sep_enter x with hchPtrLen hchAW hchGW hsupW huW hvW h2mW hdegW hw1
  wr_set V := x.V
  wr_set deg := V.chSeps.length
  have hdeg_cg : V.chGraphs.length = deg := V.hchLen
  have hoe_le : V.ownedE.length ≤ V.J.m := by
    rw [rocBag_J_m_eq V]; unfold rocBagChEdgeOff; wr_omega
  let gA : ℕ → Assn := fun i => Assn.list (x.chGPtrs.getD i 0) (V.chGraphs.getD i ⟨0, []⟩).encode
  -- Split prefix `[0..oeLen-1]` from all three blocks and zero them
  sep_apply (show Assn.block x.eSupPtr V.J.m =
      Assn.block x.eSupPtr V.ownedE.length * Assn.block (x.eSupPtr + V.ownedE.length) (V.J.m - V.ownedE.length) by
    conv_lhs => rw [show V.J.m = V.ownedE.length + (V.J.m - V.ownedE.length) by wr_omega, Assn.block_add])
  sep_apply (show Assn.block x.eLocUPtr V.J.m =
      Assn.block x.eLocUPtr V.ownedE.length * Assn.block (x.eLocUPtr + V.ownedE.length) (V.J.m - V.ownedE.length) by
    conv_lhs => rw [show V.J.m = V.ownedE.length + (V.J.m - V.ownedE.length) by wr_omega, Assn.block_add])
  sep_apply (show Assn.block x.eLocVPtr V.J.m =
      Assn.block x.eLocVPtr V.ownedE.length * Assn.block (x.eLocVPtr + V.ownedE.length) (V.J.m - V.ownedE.length) by
    conv_lhs => rw [show V.J.m = V.ownedE.length + (V.J.m - V.ownedE.length) by wr_omega, Assn.block_add])
  refine se_unpack_block
    (pre := [Assn.list x.chGPtrArr x.chGPtrs, ((List.range V.chGraphs.length).map gA).prod])
    (post := [Assn.block (x.eSupPtr + V.ownedE.length) (V.J.m - V.ownedE.length),
              Assn.block x.eLocUPtr V.ownedE.length,
              Assn.block (x.eLocUPtr + V.ownedE.length) (V.J.m - V.ownedE.length),
              Assn.block x.eLocVPtr V.ownedE.length,
              Assn.block (x.eLocVPtr + V.ownedE.length) (V.J.m - V.ownedE.length)])
    fun s0 hs0 => ?_
  simp only [List.cons_append, List.nil_append]
  have hs0_len : s0.length = V.ownedE.length := hs0
  sep_step from (s0, 0) -- fillP(eSupPtr, oeLen, 0)
  rw [hs0_len]
  refine se_unpack_block
    (pre := [Assn.list x.chGPtrArr x.chGPtrs, ((List.range V.chGraphs.length).map gA).prod,
             Assn.block (x.eSupPtr + V.ownedE.length) (V.J.m - V.ownedE.length)])
    (post := [Assn.block (x.eLocUPtr + V.ownedE.length) (V.J.m - V.ownedE.length),
              Assn.block x.eLocVPtr V.ownedE.length,
              Assn.block (x.eLocVPtr + V.ownedE.length) (V.J.m - V.ownedE.length),
              Assn.list x.eSupPtr (List.replicate V.ownedE.length 0)])
    fun u0 hu0 => ?_
  simp only [List.cons_append, List.nil_append]
  have hu0_len : u0.length = V.ownedE.length := hu0
  sep_step from (u0, 0) -- fillP(eLocUPtr, oeLen, 0)
  rw [hu0_len]
  refine se_unpack_block
    (pre := [Assn.list x.chGPtrArr x.chGPtrs, ((List.range V.chGraphs.length).map gA).prod,
             Assn.block (x.eSupPtr + V.ownedE.length) (V.J.m - V.ownedE.length),
             Assn.block (x.eLocUPtr + V.ownedE.length) (V.J.m - V.ownedE.length)])
    (post := [Assn.block (x.eLocVPtr + V.ownedE.length) (V.J.m - V.ownedE.length),
              Assn.list x.eSupPtr (List.replicate V.ownedE.length 0),
              Assn.list x.eLocUPtr (List.replicate V.ownedE.length 0)])
    fun v0 hv0 => ?_
  simp only [List.cons_append, List.nil_append]
  have hv0_len : v0.length = V.ownedE.length := hv0
  sep_step from (v0, 0) -- fillP(eLocVPtr, oeLen, 0)
  rw [hv0_len]
  sep_step -- eCur := oeLen
  have heCur : eCur = rocBagChEdgeOff V 0 := by rw [rocBagChEdgeOff_zero]; wr_omega
  rw [heCur]
  let fSup : ℕ → List ℕ := fun j => List.replicate (V.chGraphs.getD j ⟨0, []⟩).m (j + 1)
  let fU : ℕ → List ℕ := fun j => (V.chGraphs.getD j ⟨0, []⟩).edges.map Prod.fst
  let fV : ℕ → List ℕ := fun j => (V.chGraphs.getD j ⟨0, []⟩).edges.map Prod.snd
  -- Prepare `i = 0` shape for `sep_for`
  sep_apply (show ((List.range V.chGraphs.length).map gA).prod =
      ((List.range 0).map gA).prod * (((List.range V.chGraphs.length).drop 0).map gA).prod by
    simp only [List.range_zero, List.map_nil, List.prod_nil, one_mul, List.drop_zero])
  sep_apply (show Assn.list x.eSupPtr (List.replicate V.ownedE.length 0) =
      Assn.list x.eSupPtr (List.replicate V.ownedE.length 0 ++ (List.range 0).flatMap fSup) by simp)
  sep_apply (show Assn.list x.eLocUPtr (List.replicate V.ownedE.length 0) =
      Assn.list x.eLocUPtr (List.replicate V.ownedE.length 0 ++ (List.range 0).flatMap fU) by simp)
  sep_apply (show Assn.list x.eLocVPtr (List.replicate V.ownedE.length 0) =
      Assn.list x.eLocVPtr (List.replicate V.ownedE.length 0 ++ (List.range 0).flatMap fV) by simp)
  sep_apply (show Assn.block (x.eSupPtr + V.ownedE.length) (V.J.m - V.ownedE.length) =
      Assn.block (x.eSupPtr + rocBagChEdgeOff V 0) (V.J.m - rocBagChEdgeOff V 0) by rw [rocBagChEdgeOff_zero])
  sep_apply (show Assn.block (x.eLocUPtr + V.ownedE.length) (V.J.m - V.ownedE.length) =
      Assn.block (x.eLocUPtr + rocBagChEdgeOff V 0) (V.J.m - rocBagChEdgeOff V 0) by rw [rocBagChEdgeOff_zero])
  sep_apply (show Assn.block (x.eLocVPtr + V.ownedE.length) (V.J.m - V.ownedE.length) =
      Assn.block (x.eLocVPtr + rocBagChEdgeOff V 0) (V.J.m - rocBagChEdgeOff V 0) by rw [rocBagChEdgeOff_zero])
  unfold rocBuildEdgeMetaCost
  sep_for fun i =>
    ⟨[V.ownedE.length, deg, x.chGPtrArr, x.eSupPtr, x.eLocUPtr, x.eLocVPtr, 0, rocBagChEdgeOff V i, i, 0, 0],
      i ≤ deg,
      70 * (V.J.m - rocBagChEdgeOff V i) + 120 * (deg - i) + 20,
      [Assn.list x.chGPtrArr x.chGPtrs,
       ((List.range i).map gA).prod,
       (((List.range V.chGraphs.length).drop i).map gA).prod,
       Assn.list x.eSupPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fSup),
       Assn.block (x.eSupPtr + rocBagChEdgeOff V i) (V.J.m - rocBagChEdgeOff V i),
       Assn.list x.eLocUPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fU),
       Assn.block (x.eLocUPtr + rocBagChEdgeOff V i) (V.J.m - rocBagChEdgeOff V i),
       Assn.list x.eLocVPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fV),
       Assn.block (x.eLocVPtr + rocBagChEdgeOff V i) (V.J.m - rocBagChEdgeOff V i)]⟩
  · -- body `i < deg`
    have hi_cg : i < V.chGraphs.length := hdeg_cg.symm ▸ hhi
    have hi_cp : i < x.chGPtrs.length := hchPtrLen.symm ▸ hi_cg
    have hoff_succ_le : rocBagChEdgeOff V (i + 1) ≤ V.J.m := by
      rw [rocBag_J_m_eq V]; exact rocBagChEdgeOff_mono V (by wr_omega)
    have hoff_le : rocBagChEdgeOff V i ≤ V.J.m := le_trans (rocBagChEdgeOff_mono V (Nat.le_succ i)) hoff_succ_le
    have hoff_succ := rocBagChEdgeOff_succ V i
    wr_set H := V.chGraphs.getD i ⟨0, []⟩
    have hchPtr_eq : x.chGPtrs[i]'hi_cp = x.chGPtrs.getD i 0 := (List.getD_eq_getElem _ 0 hi_cp).symm
    have hHG_W := hchGW i hi_cg
    sep_apply (show (((List.range V.chGraphs.length).drop i).map gA).prod =
        Assn.list (x.chGPtrs.getD i 0) (V.chGraphs.getD i ⟨0, []⟩).encode *
        (((List.range V.chGraphs.length).drop (i + 1)).map gA).prod by
      rw [List.drop_eq_getElem_cons (by simp [hi_cg]), List.getElem_range, List.map_cons, List.prod_cons])
    have hEnc_m : H.encode[1]'(by simp [Graph.encode, encPairs]) = H.m := by simp [Graph.encode, encPairs, Graph.m]
    have hEnc_len2 : 1 < H.encode.length := by simp [Graph.encode, encPairs]
    have hHm_le : H.m ≤ V.J.m := by wr_omega
    sep_step -- hPtr := mem[chGPtrArr + i]
    have hhPtr_i : hPtr = x.chGPtrs.getD i 0 := by simp only [*]
    rw [hhPtr_i]
    sep_step -- m_i := mem[hPtr + 1]
    have hm_i : m_i = H.m := by simp only [*]; exact hEnc_m
    rw [hm_i]
    -- Split `H.m` from `eSup`, `eLocU`, `eLocV`
    sep_apply (show Assn.block (x.eSupPtr + rocBagChEdgeOff V i) (V.J.m - rocBagChEdgeOff V i) =
        Assn.block (x.eSupPtr + rocBagChEdgeOff V i) H.m *
        Assn.block (x.eSupPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)) by
      conv_lhs => rw [show V.J.m - rocBagChEdgeOff V i = H.m + (V.J.m - rocBagChEdgeOff V (i + 1)) by wr_omega,
        Assn.block_add]
      rw [show x.eSupPtr + rocBagChEdgeOff V i + H.m = x.eSupPtr + rocBagChEdgeOff V (i + 1) by wr_omega])
    sep_apply (show Assn.block (x.eLocUPtr + rocBagChEdgeOff V i) (V.J.m - rocBagChEdgeOff V i) =
        Assn.block (x.eLocUPtr + rocBagChEdgeOff V i) H.m *
        Assn.block (x.eLocUPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)) by
      conv_lhs => rw [show V.J.m - rocBagChEdgeOff V i = H.m + (V.J.m - rocBagChEdgeOff V (i + 1)) by wr_omega,
        Assn.block_add]
      rw [show x.eLocUPtr + rocBagChEdgeOff V i + H.m = x.eLocUPtr + rocBagChEdgeOff V (i + 1) by wr_omega])
    sep_apply (show Assn.block (x.eLocVPtr + rocBagChEdgeOff V i) (V.J.m - rocBagChEdgeOff V i) =
        Assn.block (x.eLocVPtr + rocBagChEdgeOff V i) H.m *
        Assn.block (x.eLocVPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)) by
      conv_lhs => rw [show V.J.m - rocBagChEdgeOff V i = H.m + (V.J.m - rocBagChEdgeOff V (i + 1)) by wr_omega,
        Assn.block_add]
      rw [show x.eLocVPtr + rocBagChEdgeOff V i + H.m = x.eLocVPtr + rocBagChEdgeOff V (i + 1) by wr_omega])
    refine se_unpack_block
      (pre := [Assn.list x.chGPtrArr x.chGPtrs, ((List.range i).map gA).prod, gA i,
               (((List.range V.chGraphs.length).drop (i + 1)).map gA).prod,
               Assn.list x.eSupPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fSup)])
      (post := [Assn.block (x.eSupPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)),
                Assn.list x.eLocUPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fU),
                Assn.block (x.eLocUPtr + rocBagChEdgeOff V i) H.m,
                Assn.block (x.eLocUPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)),
                Assn.list x.eLocVPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fV),
                Assn.block (x.eLocVPtr + rocBagChEdgeOff V i) H.m,
                Assn.block (x.eLocVPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1))])
      fun si hsi => ?_
    simp only [List.cons_append, List.nil_append]
    have hsi_len : si.length = H.m := hsi
    sep_step from (si, i + 1) -- fillP(eSupPtr + eCur, m_i, i + 1)
    rw [hsi_len]
    refine se_unpack_block
      (pre := [Assn.list x.chGPtrArr x.chGPtrs, ((List.range i).map gA).prod, gA i,
               (((List.range V.chGraphs.length).drop (i + 1)).map gA).prod,
               Assn.list x.eSupPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fSup),
               Assn.block (x.eSupPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)),
               Assn.list x.eLocUPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fU)])
      (post := [Assn.block (x.eLocUPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)),
                Assn.list x.eLocVPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fV),
                Assn.block (x.eLocVPtr + rocBagChEdgeOff V i) H.m,
                Assn.block (x.eLocVPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)),
                Assn.list (x.eSupPtr + rocBagChEdgeOff V i) (List.replicate H.m (i + 1))])
      fun ui hui => ?_
    simp only [List.cons_append, List.nil_append]
    refine se_unpack_block
      (pre := [Assn.list x.chGPtrArr x.chGPtrs, ((List.range i).map gA).prod, gA i,
               (((List.range V.chGraphs.length).drop (i + 1)).map gA).prod,
               Assn.list x.eSupPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fSup),
               Assn.block (x.eSupPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)),
               Assn.list x.eLocUPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fU),
               Assn.list (x.eLocUPtr + rocBagChEdgeOff V i) ui,
               Assn.block (x.eLocUPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)),
               Assn.list x.eLocVPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fV)])
      (post := [Assn.block (x.eLocVPtr + rocBagChEdgeOff V (i + 1)) (V.J.m - rocBagChEdgeOff V (i + 1)),
                Assn.list (x.eSupPtr + rocBagChEdgeOff V i) (List.replicate H.m (i + 1))])
      fun vi hvi => ?_
    simp only [List.cons_append, List.nil_append]
    sep_step from (H, ui, vi) -- copyEndsP
    sep_apply (show ((List.range i).map gA).prod * Assn.list (x.chGPtrs.getD i 0) H.encode =
        ((List.range (i + 1)).map gA).prod by
      exact (range_prod_take_succ gA i).symm)
    sep_apply (show Assn.list x.eSupPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fSup) *
        Assn.list (x.eSupPtr + rocBagChEdgeOff V i) (fSup i) =
        Assn.list x.eSupPtr (List.replicate V.ownedE.length 0 ++ (List.range (i + 1)).flatMap fSup) by
      conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
        Assn.list_append, rocBagEdge_prefix_len V fSup (fun _ => List.length_replicate)])
    sep_apply (show Assn.list x.eLocUPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fU) *
        Assn.list (x.eLocUPtr + rocBagChEdgeOff V i) (fU i) =
        Assn.list x.eLocUPtr (List.replicate V.ownedE.length 0 ++ (List.range (i + 1)).flatMap fU) by
      conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
        Assn.list_append, rocBagEdge_prefix_len V fU (fun _ => List.length_map _)])
    sep_apply (show Assn.list x.eLocVPtr (List.replicate V.ownedE.length 0 ++ (List.range i).flatMap fV) *
        Assn.list (x.eLocVPtr + rocBagChEdgeOff V i) (fV i) =
        Assn.list x.eLocVPtr (List.replicate V.ownedE.length 0 ++ (List.range (i + 1)).flatMap fV) by
      conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
        Assn.list_append, rocBagEdge_prefix_len V fV (fun _ => List.length_map _)])
    unfold rocCopyGraphEndsCost
    sep_run -- eCur := eCur + m_i; hPtr := 0; m_i := 0
  · -- exit `i = deg`
    have hdrop : (List.range V.chGraphs.length).drop deg = [] := by
      rw [← hdeg_cg, List.drop_eq_nil_iff, List.length_range]
    have hfull : rocBagChEdgeOff V deg = V.J.m := by rw [← hdeg_cg, rocBag_J_m_eq]
    have hfull_cg : rocBagChEdgeOff V V.chGraphs.length = V.J.m := (rocBag_J_m_eq V).symm
    sep_apply (show (((List.range V.chGraphs.length).drop deg).map gA).prod = 1 by
      rw [hdrop, List.map_nil, List.prod_nil])
    sep_apply (show Assn.block (x.eSupPtr + rocBagChEdgeOff V deg) (V.J.m - rocBagChEdgeOff V deg) = 1 by
      rw [hfull, Nat.sub_self, Assn.block_zero])
    sep_apply (show Assn.block (x.eLocUPtr + rocBagChEdgeOff V deg) (V.J.m - rocBagChEdgeOff V deg) = 1 by
      rw [hfull, Nat.sub_self, Assn.block_zero])
    sep_apply (show Assn.block (x.eLocVPtr + rocBagChEdgeOff V deg) (V.J.m - rocBagChEdgeOff V deg) = 1 by
      rw [hfull, Nat.sub_self, Assn.block_zero])
    rw [← hdeg_cg, ← rocBagESupList_eq_flatMap V, ← rocBagELocUList_eq_flatMap V, ← rocBagELocVList_eq_flatMap V]
    sep_step

end MinorDecomp
