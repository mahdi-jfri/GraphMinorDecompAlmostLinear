module

public import MinorDecomp.Folio.RocRowQueryDefs
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Single-row MSO₂ query and witness extraction (`RocRowQueryOne`)

Implements and verifies:
1. `rocQueryExtractWitness`: given a positive `BagQuery` witness encoding `Mso.encodeWitness vLists eLists`
   at `bqOut`, runs `rocParseVLists`, `rocRunBranchBfs`, and `rocEmitWitness` to write an original
   `RowWitness` at `outCur` and return `outCur + W.encode.length`.
2. `rocQueryOneRow`: queries one canonical row entry in `rocQueryTable` using `Mso.BagQueryContract`,
   copies its `ConcreteRow` encoding on a hit, invokes `rocQueryExtractWitness` in model mode, and
   writes `[nextPos, outCur', curHp', hit]` into `resPtr[0..3]`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure helper lemmas for witness extraction and entry splitting -/

/-- Irreducible wrappers for heavy encoded lists so `assumption`, `sep_frame`, and kernel `whnf`
never unfold `rowModelFormula`, `ConcreteRow.encode`, or `rocQueryEntry`. -/
@[irreducible] def rocPhiEnc (a d' : ℕ) (spec : RowSpec a d') : List ℕ :=
  (rowModelFormula a d' spec).encode

@[irreducible] def rocCrEnc (a d' : ℕ) (spec : RowSpec a d') : List ℕ :=
  spec.rocToConcreteRow.encode

@[irreducible] def rocEntryList (a d' : ℕ) (spec : RowSpec a d') : List ℕ :=
  rocQueryEntry a d' spec

private lemma rocPhiEnc_eq (a d' : ℕ) (spec : RowSpec a d') :
    rocPhiEnc a d' spec = (rowModelFormula a d' spec).encode := by
  unfold rocPhiEnc; rfl

private lemma rocCrEnc_eq (a d' : ℕ) (spec : RowSpec a d') :
    rocCrEnc a d' spec = spec.rocToConcreteRow.encode := by
  unfold rocCrEnc; rfl

private lemma rocEntryList_eq (a d' : ℕ) (spec : RowSpec a d') :
    rocEntryList a d' spec = rocQueryEntry a d' spec := by
  unfold rocEntryList; rfl

private lemma res0_set4 {res0 : List ℕ} (h : res0.length = 4) (a b c d : ℕ) :
    (((res0.set 0 a).set 1 b).set 2 c).set 3 d = [a, b, c, d] := by
  rcases res0 with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩ <;> simp at h
  rfl

private lemma rocQueryCtxBody_split_bq (c : RocQueryCtx) :
    rocQueryCtxBody c =
      Mso.bagQueryInputAssn c.eAddr c.vlAddr c.elAddr c.boAddr c.beAddr c.teAddr
        (labelledInduced c.J c.U c.S) (renumberInducedTD c.U c.D) *
      (Wram.incAssn c.oG c.bG c.eG (inducedSubgraph c.J c.U) *
        (Assn.list c.ovPtr (inducedOrigV c.J c.U) *
          Assn.list c.oePtr (Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))))) := by
  unfold rocQueryCtxBody; dsimp only; ac_rfl

private lemma rocQueryCtxBody_split_wit (c : RocQueryCtx) :
    Wram.incAssn c.oG c.bG c.eG (inducedSubgraph c.J c.U) *
      (Assn.list c.ovPtr (inducedOrigV c.J c.U) *
        Assn.list c.oePtr (Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U)))) =
    Wram.incAssn c.oG c.bG c.eG (inducedSubgraph c.J c.U) *
      Assn.list c.ovPtr (inducedOrigV c.J c.U) *
      Assn.list c.oePtr (Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))) := by
  rw [mul_assoc]

private lemma rocEntry_split1 (pos a d' : ℕ) (spec : RowSpec a d') :
    Assn.list pos (rocEntryList a d' spec) =
      (pos ↦ spec.rN) *
      Assn.list (pos + 1) (spec.rEdges.length :: (rocPhiEnc a d' spec).length ::
        (rocPhiEnc a d' spec ++ (rocCrEnc a d' spec).length :: rocCrEnc a d' spec)) := by
  rw [rocEntryList_eq, rocPhiEnc_eq, rocCrEnc_eq]
  unfold rocQueryEntry
  simp only [List.cons_append, List.nil_append, List.append_assoc, Assn.list_cons]

private lemma rocEntry_split2 (pos a d' : ℕ) (spec : RowSpec a d') :
    Assn.list (pos + 1) (spec.rEdges.length :: (rocPhiEnc a d' spec).length ::
        (rocPhiEnc a d' spec ++ (rocCrEnc a d' spec).length :: rocCrEnc a d' spec)) =
      ((pos + 1) ↦ spec.rEdges.length) *
      Assn.list (pos + 2) ((rocPhiEnc a d' spec).length ::
        (rocPhiEnc a d' spec ++ (rocCrEnc a d' spec).length :: rocCrEnc a d' spec)) := by
  rw [Assn.list_cons]

private lemma rocEntry_split3 (pos a d' : ℕ) (spec : RowSpec a d') :
    Assn.list (pos + 2) ((rocPhiEnc a d' spec).length ::
        (rocPhiEnc a d' spec ++ (rocCrEnc a d' spec).length :: rocCrEnc a d' spec)) =
      ((pos + 2) ↦ (rocPhiEnc a d' spec).length) *
      Assn.list (pos + 3) (rocPhiEnc a d' spec ++ (rocCrEnc a d' spec).length :: rocCrEnc a d' spec) := by
  rw [Assn.list_cons]

private lemma rocEntry_split4 (pos a d' : ℕ) (spec : RowSpec a d') :
    Assn.list (pos + 3) (rocPhiEnc a d' spec ++ (rocCrEnc a d' spec).length :: rocCrEnc a d' spec) =
      Assn.list (pos + 3) (rocPhiEnc a d' spec) *
      Assn.list (pos + 3 + (rocPhiEnc a d' spec).length) ((rocCrEnc a d' spec).length :: rocCrEnc a d' spec) :=
  Assn.list_append _ _ _

private lemma rocEntry_split5 (pos a d' : ℕ) (spec : RowSpec a d') :
    Assn.list (pos + 3 + (rocPhiEnc a d' spec).length) ((rocCrEnc a d' spec).length :: rocCrEnc a d' spec) =
      ((pos + 3 + (rocPhiEnc a d' spec).length) ↦ (rocCrEnc a d' spec).length) *
      Assn.list (pos + 3 + (rocPhiEnc a d' spec).length + 1) (rocCrEnc a d' spec) :=
  Assn.list_cons _ _ _

private lemma rocEntry_length_eq (a d' : ℕ) (spec : RowSpec a d') :
    (rocEntryList a d' spec).length =
      3 + (rocPhiEnc a d' spec).length + 1 + (rocCrEnc a d' spec).length := by
  rw [rocEntryList_eq, rocPhiEnc_eq, rocCrEnc_eq]
  unfold rocQueryEntry; simp [List.length_append]; wr_omega

/-- Pure helper extracting `rocParseVLists` and `rocRunBranchBfs` preconditions from `φ.Satisfies`. -/
private lemma rocExtract_witness_facts {c : RocQueryCtx} {spec : RowSpec c.a c.d'}
    {A : Mso.Assignment spec.rN spec.rEdges.length}
    {vLists eLists : List (List ℕ)}
    (hJ : c.J.IsValid) (hU : c.U ⊆ Finset.range c.J.n) (hSnd : c.S.Nodup)
    (hSU : c.S.toFinset ⊆ c.U) (hSlen : c.S.length = c.a)
    (hsat : (rowModelFormula c.a c.d' spec).Satisfies (labelledInduced c.J c.U c.S) A)
    (hwit : Mso.IsWitnessLists A vLists eLists) :
    let G' := inducedSubgraph c.J c.U
    let origE := Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))
    vLists.length = spec.rN ∧
    eLists.length = spec.rEdges.length ∧
    (∀ u (hu : u < vLists.length), 0 < (vLists[u]'hu).length ∧ ∀ v ∈ vLists[u]'hu, v < G'.n) ∧
    (∀ u (hu : u < vLists.length) v (hv : v < vLists.length), u ≠ v →
      Disjoint (vLists[u]'hu).toFinset (vLists[v]'hv).toFinset) ∧
    (∀ j (hj : j < eLists.length), ∃ hpos : 0 < (eLists[j]'hj).length,
      (eLists[j]'hj)[0]'hpos < origE.length) ∧
    (Mso.encodeWitness vLists eLists).length ≤ Mso.witnessBound spec.rN spec.rEdges.length G'.n G'.m := by
  obtain ⟨hA_val, hA_conn, hA_disj, _, hA_join⟩ :=
    (rowModelFormula_satisfies_iff hJ hU hSnd hSU hSlen spec A).mp hsat
  obtain ⟨hvlen, helen, hvSets, heSets⟩ := hwit
  refine ⟨hvlen, helen, ?_, ?_, ?_, Mso.length_encodeWitness_le hA_val ⟨hvlen, helen, hvSets, heSets⟩⟩
  · intro u hu
    obtain ⟨_, _, hfin⟩ := hvSets ⟨u, by wr_omega⟩
    obtain ⟨⟨v0, hv0⟩⟩ := (hA_conn ⟨u, by wr_omega⟩).nonempty
    have hmem0 : v0 ∈ vLists[u]'hu := by rw [← List.mem_toFinset, hfin]; exact hv0
    refine ⟨List.length_pos_of_mem hmem0, fun v hv => ?_⟩
    have hvA : v ∈ A.vSets ⟨u, by wr_omega⟩ := by rw [← hfin, List.mem_toFinset]; exact hv
    exact Finset.mem_range.mp (hA_val.1 ⟨u, by wr_omega⟩ hvA)
  · intro u hu v hv huv
    obtain ⟨_, _, hfu⟩ := hvSets ⟨u, by wr_omega⟩
    obtain ⟨_, _, hfv⟩ := hvSets ⟨v, by wr_omega⟩
    rw [hfu, hfv]
    exact hA_disj ⟨u, by wr_omega⟩ ⟨v, by wr_omega⟩ (fun h => huv (congrArg Fin.val h))
  · intro j hj
    obtain ⟨_, _, hfin⟩ := heSets ⟨j, by wr_omega⟩
    obtain ⟨e0, he0⟩ := (hA_join ⟨j, by wr_omega⟩).1
    have hmem0 : e0 ∈ eLists[j]'hj := by rw [← List.mem_toFinset, hfin]; exact he0
    have hpos : 0 < (eLists[j]'hj).length := List.length_pos_of_mem hmem0
    refine ⟨hpos, ?_⟩
    have h0A : (eLists[j]'hj)[0]'hpos ∈ A.eSets ⟨j, by wr_omega⟩ := by
      rw [← hfin, List.mem_toFinset]; exact List.getElem_mem hpos
    have hlt : (eLists[j]'hj)[0]'hpos < (inducedSubgraph c.J c.U).m :=
      Finset.mem_range.mp (hA_val.2 ⟨j, by wr_omega⟩ h0A)
    have hlen : (Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))).length =
        (inducedSubgraph c.J c.U).m := (Wram.subGraph_m c.J _ _).symm
    wr_omega

/-- Pure helper converting `rocRunBranchBfs` output into `rocEmitWitness` preconditions and `RowWitness.IsValid`. -/
private lemma rocExtract_bfs_valid {c : RocQueryCtx} {spec : RowSpec c.a c.d'}
    {A : Mso.Assignment spec.rN spec.rEdges.length}
    {vLists eLists Qs Ts : List (List ℕ)}
    (hJ : c.J.IsValid) (hU : c.U ⊆ Finset.range c.J.n) (hSnd : c.S.Nodup)
    (hSU : c.S.toFinset ⊆ c.U) (hSlen : c.S.length = c.a)
    (hsat : (rowModelFormula c.a c.d' spec).Satisfies (labelledInduced c.J c.U c.S) A)
    (hwit : Mso.IsWitnessLists A vLists eLists)
    (hQs_len : Qs.length = spec.rN) (hTs_len : Ts.length = spec.rN)
    (hBs_tree : ∀ u (hu : u < spec.rN),
      (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = A.vSets ⟨u, hu⟩ ∧
      IsBranchTree (inducedSubgraph c.J c.U) (A.vSets ⟨u, hu⟩) (Ts.getD u [])) :
    let origV := inducedOrigV c.J c.U
    let origE := Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))
    let W : RowWitness :=
      { branches := Qs.map (List.map fun v => origV.getD v 0)
        branchTrees := Ts.map (List.map fun e => origE.getD e 0)
        joinEdges := (eLists.map fun l => l.getD 0 0).map fun e => origE.getD e 0 }
    (∀ v ∈ Qs.flatten, v < origV.length) ∧
    (∀ e ∈ Ts.flatten, e < origE.length) ∧
    W.IsValid c.J c.S spec.rocToConcreteRow := by
  obtain ⟨hA_val, _, _, _, hA_join⟩ :=
    (rowModelFormula_satisfies_iff hJ hU hSnd hSU hSlen spec A).mp hsat
  obtain ⟨_, helen, _, heSets⟩ := hwit
  have hQ_lt : ∀ v ∈ Qs.flatten, v < (inducedOrigV c.J c.U).length := by
    intro v hv
    rw [List.mem_flatten] at hv
    obtain ⟨q, hq, hvq⟩ := hv
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hq
    have huN : u < spec.rN := by wr_omega
    have h1 := (hBs_tree u huN).2.1
    rw [List.getD_eq_getElem _ _ hu] at h1
    have hmem : v ∈ A.vSets ⟨u, huN⟩ := by rw [← h1, List.mem_toFinset]; exact hvq
    simpa [labelledInduced, inducedSubgraph_n] using Finset.mem_range.mp (hA_val.1 ⟨u, huN⟩ hmem)
  have hT_lt : ∀ e ∈ Ts.flatten, e < (Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))).length := by
    intro e he
    rw [List.mem_flatten] at he
    obtain ⟨t, ht, het⟩ := he
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ht
    have huN : u < spec.rN := by wr_omega
    have hbt := (hBs_tree u huN).2.2
    rw [List.getD_eq_getElem _ _ hu] at hbt
    have hlt := (hbt.2.2.2.2.1 e het).1
    have hlen : (Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))).length =
        (inducedSubgraph c.J c.U).m := (Wram.subGraph_m c.J _ _).symm
    wr_omega
  refine ⟨hQ_lt, hT_lt, ?_⟩
  refine rowWitness_of_mso_bfs hJ hU hSnd hSU hSlen spec hsat hQs_len hTs_len (by simp [helen])
    (fun u => hBs_tree u.1 u.2) ?_
  intro j
  obtain ⟨hj', _, hfin⟩ := heSets j
  obtain ⟨e0, he0⟩ := (hA_join j).1
  have hpos : 0 < (eLists[j.1]'hj').length :=
    List.length_pos_of_mem (by rw [← List.mem_toFinset, hfin]; exact he0)
  rw [List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_map,
    List.getD_eq_getElem _ _ hpos, ← hfin, List.mem_toFinset]
  exact List.getElem_mem hpos

/-! ## Section 2: Witness extraction helper (`rocQueryExtractWitness`) -/

/-- Given a positive `BagQuery` witness at `bqOut` (`Mso.encodeWitness vLists eLists`), parse its
vertex sets, build spanning branch trees via BFS, and emit the original `RowWitness` at `outCur`,
returning `outCur + W.encode.length`. -/
wram_def rocQueryExtractWitness (parseVP bfsP emitWP : ℕ)
    (ctx, bqOut, rN, rE, outCur, curHp) {
  n' := mem[ctx + 1]
  oG := mem[ctx + 10]
  bG := mem[ctx + 11]
  eG := mem[ctx + 12]
  ovPtr := mem[ctx + 13]
  oePtr := mem[ctx + 14]
  brId := curHp
  vis := brId + n'
  vBuf := vis + n'
  teBuf := vBuf + n'
  roots := teBuf + n'
  qLens := roots + rN
  tLens := qLens + rN
  bfsMeta := tLens + rN
  ePtr := parseVP(bqOut, rN, brId, roots)
  ign := bfsP(rN, oG, bG, eG, brId, vis, vBuf, teBuf, roots, qLens, tLens, bfsMeta)
  outCur := emitWP(rN, rE, ePtr, ovPtr, oePtr, vBuf, teBuf, qLens, tLens, outCur)
  return outCur
}

/-- Named input for `rocQueryExtractWitnessSpec`. -/
structure RocQueryExtractWitInput where
  c : RocQueryCtx
  spec : RowSpec c.a c.d'
  A : Mso.Assignment spec.rN spec.rEdges.length
  vLists : List (List ℕ)
  eLists : List (List ℕ)
  cap : ℕ

/-- Cost of `rocQueryExtractWitness`. -/
def rocQueryExtractWitCost (n' m' rN rE vEncLen : ℕ) : ℕ :=
  80 * vEncLen + 130 * m' + 360 * n' + 290 * rN + 140 * rE + 500

/-- Specification of `rocQueryExtractWitness`. -/
def rocQueryExtractWitnessSpec (w : ℕ) : Spec RocQueryExtractWitInput where
  pre := fun inp args =>
    ⨆ (ctx : ℕ) (bqOut : ℕ) (outCur : ℕ) (curHp : ℕ),
    let G' := inducedSubgraph inp.c.J inp.c.U
    let L := labelledInduced inp.c.J inp.c.U inp.c.S
    let bfsSp := 4 * G'.n + 3 * inp.spec.rN + 2
    ⌜args = [ctx, bqOut, inp.spec.rN, inp.spec.rEdges.length, outCur, curHp] ∧
      rocQueryCtxValid w inp.c ∧
      (rowModelFormula inp.c.a inp.c.d' inp.spec).Satisfies L inp.A ∧
      Mso.IsWitnessLists inp.A inp.vLists inp.eLists ∧
      rocRowWitnessCap G'.n inp.spec ≤ inp.cap ∧
      bqOut + (Mso.encodeWitness inp.vLists inp.eLists).length < 2 ^ w ∧
      outCur + inp.cap < 2 ^ w ∧
      curHp + bfsSp < 2 ^ w ∧
      G'.n < 2 ^ w ∧ inp.spec.rN + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    rocQueryCtxAssn inp.c ctx *
    Assn.list bqOut (Mso.encodeWitness inp.vLists inp.eLists) *
    Assn.free outCur inp.cap *
    Assn.free curHp bfsSp *
    $ (rocQueryExtractWitCost G'.n G'.m inp.spec.rN inp.spec.rEdges.length (encLists inp.vLists).length : ℤ)
  post := fun inp args outCur' =>
    ⨆ (ctx : ℕ) (bqOut : ℕ) (outCur : ℕ) (curHp : ℕ) (W : RowWitness),
    let G' := inducedSubgraph inp.c.J inp.c.U
    let bfsSp := 4 * G'.n + 3 * inp.spec.rN + 2
    ⌜args = [ctx, bqOut, inp.spec.rN, inp.spec.rEdges.length, outCur, curHp] ∧
      outCur' = outCur + W.encode.length ∧
      W.encode.length ≤ rocRowWitnessCap G'.n inp.spec ∧
      W.IsValid inp.c.J inp.c.S inp.spec.rocToConcreteRow⌝ *
    rocQueryCtxAssn inp.c ctx *
    Assn.list bqOut (Mso.encodeWitness inp.vLists inp.eLists) *
    Assn.list outCur W.encode *
    Assn.free (outCur + W.encode.length) (inp.cap - W.encode.length) *
    Assn.block curHp bfsSp

theorem rocQueryExtractWitness_meets {w : ℕ} {p : Program} {f parseVP bfsP emitWP : ℕ}
    (hp : p.procs[f]? = some (rocQueryExtractWitness parseVP bfsP emitWP))
    (hparse : Meets w p parseVP ((rocParseVListsSpec w).withCost fun x _ => 80 * (encLists x.2.1).length + 50))
    (hbfs : Meets w p bfsP ((rocRunBranchBfsSpec w).withCost fun x _ =>
      130 * x.1.m + 80 * x.1.n + 150 * x.2.1.length + 60))
    (hemit : Meets w p emitWP ((rocEmitWitnessSpec w).withCost fun x _ =>
      140 * (x.1.flatten.length + x.2.1.flatten.length + x.1.length + x.2.2.1.length) + 250)) :
    Meets w p f (rocQueryExtractWitnessSpec w) := by
  sep_enter ⟨c, spec, A, vLists, eLists, cap⟩
    with hctx hsat hwit hcap hbqW houtW hhpW hn'W hrNW hw1
  obtain ⟨hJ, hU, hSnd, hSU, hSlen, _, _, _, _, _, _, _, _⟩ := hctx
  wr_set G' := inducedSubgraph c.J c.U
  wr_set origV := inducedOrigV c.J c.U
  wr_set origE := Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))
  wr_set bfsSp := 4 * G'.n + 3 * spec.rN + 2
  have hG'val : G'.IsValid := inducedSubgraph_isValid hJ c.U
  obtain ⟨hvlen, helen, hv_ne, hv_disj, hE_lt, _⟩ :=
    rocExtract_witness_facts hJ hU hSnd hSU hSlen hsat hwit
  let Bs : List (Finset ℕ) := (List.finRange spec.rN).map A.vSets
  have hBs_len : Bs.length = spec.rN := by simp [Bs]
  have hctx_len : (rocCtxWords c).length = 15 := rfl
  -- Split `rocQueryCtxAssn` pairwise (2 atoms at a time!)
  sep_apply (rocQueryCtxAssn_eq_list_mul_body c ctx)
  sep_apply (rocQueryCtxBody_split_bq c)
  sep_apply (rocQueryCtxBody_split_wit c)
  sep_step -- n' := mem[ctx + 1]
  have hn'_eq : n' = G'.n := by rw [hn']; rfl
  rw [hn'_eq] at *
  sep_step -- oG := mem[ctx + 10]
  have hoG_eq : oG = c.oG := by rw [hoG]; rfl
  rw [hoG_eq] at *
  sep_step -- bG := mem[ctx + 11]
  have hbG_eq : bG = c.bG := by rw [hbG]; rfl
  rw [hbG_eq] at *
  sep_step -- eG := mem[ctx + 12]
  have heG_eq : eG = c.eG := by rw [heG]; rfl
  rw [heG_eq] at *
  sep_step -- ovPtr := mem[ctx + 13]
  have hov_eq : ovPtr = c.ovPtr := by rw [hovPtr]; rfl
  rw [hov_eq] at *
  sep_step -- oePtr := mem[ctx + 14]
  have hoe_eq : oePtr = c.oePtr := by rw [hoePtr]; rfl
  rw [hoe_eq] at *
  -- Split `Assn.free curHp bfsSp` cleanly with short address names
  wr_set pVis := curHp + G'.n
  wr_set pVBuf := pVis + G'.n
  wr_set pTeBuf := pVBuf + G'.n
  wr_set pRoots := pTeBuf + G'.n
  wr_set pQLens := pRoots + spec.rN
  wr_set pTLens := pQLens + spec.rN
  wr_set pMeta := pTLens + spec.rN
  have hbfs_free : Assn.free curHp bfsSp =
      Assn.list curHp (List.replicate G'.n 0) *
      Assn.list pVis (List.replicate G'.n 0) *
      Assn.list pVBuf (List.replicate G'.n 0) *
      Assn.list pTeBuf (List.replicate G'.n 0) *
      Assn.list pRoots (List.replicate vLists.length 0) *
      Assn.list pQLens (List.replicate Bs.length 0) *
      Assn.list pTLens (List.replicate Bs.length 0) *
      Assn.list pMeta [0, 0] := by
    have hsum : bfsSp = G'.n + (G'.n + (G'.n + (G'.n + (spec.rN + (spec.rN + (spec.rN + 2)))))) := by
      dsimp only [bfsSp]; wr_omega
    rw [hsum]; simp only [mul_assoc, hvlen, hBs_len]
    refine free_split_step pVis rfl ?_
    refine free_split_step pVBuf rfl ?_
    refine free_split_step pTeBuf rfl ?_
    refine free_split_step pRoots rfl ?_
    refine free_split_step pQLens rfl ?_
    refine free_split_step pTLens rfl ?_
    refine free_split_step pMeta rfl rfl
  sep_apply hbfs_free
  sep_step -- brId := curHp
  sep_step -- vis := brId + n'
  rw [show vis = pVis from hvis] at *
  sep_step -- vBuf := vis + n'
  rw [show vBuf = pVBuf from hvBuf] at *
  sep_step -- teBuf := vBuf + n'
  rw [show teBuf = pTeBuf from hteBuf] at *
  sep_step -- roots := teBuf + n'
  rw [show roots = pRoots from hroots] at *
  sep_step -- qLens := roots + rN
  rw [show qLens = pQLens from hqLens] at *
  sep_step -- tLens := qLens + rN
  rw [show tLens = pTLens from htLens] at *
  sep_step -- bfsMeta := tLens + rN
  rw [show bfsMeta = pMeta from hbfsMeta] at *
  have hparse_w : bqOut + (encLists vLists).length < 2 ^ w := by
    have : (encLists vLists).length ≤ (Mso.encodeWitness vLists eLists).length := by
      unfold Mso.encodeWitness; simp
    wr_omega
  unfold Mso.encodeWitness
  sep_step from (G', vLists, encLists eLists) with _ hbr_len hbr_get -- parseVP
  sep_apply (Assn.list_append bqOut (encLists vLists) (encLists eLists))
  have hBs_prop : ∀ u (hu : u < Bs.length),
      Bs[u]'hu ⊆ Finset.range G'.n ∧ G'.IsConnectedSet ((Bs[u]'hu) : Set ℕ) ∧
      (vLists.map fun l => l.getD 0 0).getD u 0 ∈ Bs[u]'hu ∧
      ∀ v < G'.n, brId1.getD v 0 = u + 1 ↔ v ∈ Bs[u]'hu := by
    obtain ⟨hA_val, hA_conn, _, _, _⟩ :=
      (rowModelFormula_satisfies_iff hJ hU hSnd hSU hSlen spec A).mp hsat
    intro u hu
    have hget : Bs[u]'hu = A.vSets ⟨u, by wr_omega⟩ := by simp [Bs]
    rw [hget]
    obtain ⟨hu', _, hfin⟩ := hwit.2.2.1 ⟨u, by wr_omega⟩
    refine ⟨hA_val.1 ⟨u, by wr_omega⟩, hA_conn ⟨u, by wr_omega⟩, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [hvlen]; wr_omega), List.getElem_map,
        List.getD_eq_getElem _ _ (hv_ne u hu').1, ← hfin, List.mem_toFinset]
      exact List.getElem_mem (hv_ne u hu').1
    · intro v hv
      rw [hbr_get u hu' v hv, ← hfin, List.mem_toFinset]
  have hBs_disj : ∀ u (hu : u < Bs.length) v (hv : v < Bs.length), u ≠ v →
      Disjoint (Bs[u]'hu) (Bs[v]'hv) := by
    obtain ⟨_, _, hA_disj, _, _⟩ :=
      (rowModelFormula_satisfies_iff hJ hU hSnd hSU hSlen spec A).mp hsat
    intro u hu v hv huv
    simp only [Bs, List.getElem_map, List.getElem_finRange]
    exact hA_disj ⟨u, by wr_omega⟩ ⟨v, by wr_omega⟩ (fun h => huv (congrArg Fin.val h))
  sep_step from (G', Bs, brId1, vLists.map fun l => l.getD 0 0)
    with _ hvis_len hom_len hQs_len hTs_len hQv_len hTv_len hBs_tree -- bfsP
  have hQflat_le : Qs.flatten.length ≤ G'.n := by wr_omega
  have hTflat_le : Ts.flatten.length ≤ G'.n := by wr_omega
  obtain ⟨hQ_lt, hT_lt, hW_valid⟩ := rocExtract_bfs_valid (Qs := Qs) (Ts := Ts) hJ hU hSnd hSU hSlen hsat hwit
    (by wr_omega) (by wr_omega) (fun u hu => by
      have h1 := hBs_tree u (by wr_omega)
      simpa [Bs] using h1)
  wr_set W : RowWitness :=
    { branches := Qs.map (List.map fun v => origV.getD v 0)
      branchTrees := Ts.map (List.map fun e => origE.getD e 0)
      joinEdges := (eLists.map fun l => l.getD 0 0).map fun e => origE.getD e 0 }
  have hW_le : W.encode.length ≤ rocRowWitnessCap G'.n spec :=
    roc_rowWitness_encode_length_le (a := c.a) (d' := c.d') (n' := G'.n) (spec := spec)
      (origV := origV) (origE := origE) (by wr_omega) (by wr_omega) helen hQflat_le hTflat_le
  have hW_cap : W.encode.length ≤ cap := le_trans hW_le hcap
  have hePtr_w : bqOut + (encLists vLists).length + (encLists eLists).length < 2 ^ w := by
    unfold Mso.encodeWitness at hbqW; simp only [List.length_append] at hbqW; wr_omega
  sep_step from (Qs, Ts, eLists, origV, origE, vTail, teTail, cap) -- emitWP
  -- Fold every dead array pairwise (only 1- and 2-atom `sep_apply`s!)
  sep_apply (Assn.list_append bqOut (encLists vLists) (encLists eLists)).symm
  sep_apply (rocQueryCtxBody_split_wit c).symm
  sep_apply (rocQueryCtxBody_split_bq c).symm
  sep_apply (rocQueryCtxAssn_eq_list_mul_body c ctx).symm
  sep_apply (list_le_block_of_len (a := curHp) hbr_len)
  sep_apply (list_le_block_of_len (a := pVis) hvis_len)
  sep_apply (list_le_block_of_len (a := pVBuf) (by rw [List.length_append]; exact hQv_len))
  sep_apply (list_le_block_of_len (a := pTeBuf) (by rw [List.length_append]; exact hTv_len))
  sep_apply (list_le_block_of_len (a := pRoots) (by simp [hvlen] : (vLists.map fun l => l.getD 0 0).length = spec.rN))
  sep_apply (list_le_block_of_len (a := pQLens) (by simp [hQs_len, hBs_len] : (Qs.map List.length).length = spec.rN))
  sep_apply (list_le_block_of_len (a := pTLens) (by simp [hTs_len, hBs_len] : (Ts.map List.length).length = spec.rN))
  sep_apply (list_le_block_of_len (a := pMeta) hom_len)
  sep_apply (block_chain (k₁ := G'.n) (k₂ := G'.n) (show pVis = curHp + G'.n from rfl) rfl)
  sep_apply (block_chain (k₁ := G'.n + G'.n) (k₂ := G'.n) (show pVBuf = curHp + (G'.n + G'.n) by dsimp only [pVBuf, pVis]; wr_omega) rfl)
  sep_apply (block_chain (k₁ := G'.n + G'.n + G'.n) (k₂ := G'.n) (show pTeBuf = curHp + (G'.n + G'.n + G'.n) by dsimp only [pTeBuf, pVBuf, pVis]; wr_omega) rfl)
  sep_apply (block_chain (k₁ := G'.n + G'.n + G'.n + G'.n) (k₂ := spec.rN) (show pRoots = curHp + (G'.n + G'.n + G'.n + G'.n) by dsimp only [pRoots, pTeBuf, pVBuf, pVis]; wr_omega) rfl)
  sep_apply (block_chain (k₁ := G'.n + G'.n + G'.n + G'.n + spec.rN) (k₂ := spec.rN) (show pQLens = curHp + (G'.n + G'.n + G'.n + G'.n + spec.rN) by dsimp only [pQLens, pRoots, pTeBuf, pVBuf, pVis]; wr_omega) rfl)
  sep_apply (block_chain (k₁ := G'.n + G'.n + G'.n + G'.n + spec.rN + spec.rN) (k₂ := spec.rN) (show pTLens = curHp + (G'.n + G'.n + G'.n + G'.n + spec.rN + spec.rN) by dsimp only [pTLens, pQLens, pRoots, pTeBuf, pVBuf, pVis]; wr_omega) rfl)
  sep_apply (block_chain (k₁ := G'.n + G'.n + G'.n + G'.n + spec.rN + spec.rN + spec.rN) (k₂ := 2) (show pMeta = curHp + (G'.n + G'.n + G'.n + G'.n + spec.rN + spec.rN + spec.rN) by dsimp only [pMeta, pTLens, pQLens, pRoots, pTeBuf, pVBuf, pVis]; wr_omega)
    (show G'.n + G'.n + G'.n + G'.n + spec.rN + spec.rN + spec.rN + 2 = bfsSp by dsimp only [bfsSp]; wr_omega))
  sep_step -- return outCur
  unfold rocQueryExtractWitCost
  wr_omega

/-! ## Section 3: Context-reading `BagQuery` wrapper (`rocQueryRunBq`) -/

/-- Load the 10 `BagQuery` context parameters from `ctx[0..9]` and invoke `bqP`, returning `curHp'`. -/
wram_def rocQueryRunBq (bqP : ℕ) (ctx, phiPtr, phiLen, bqOut, bqHp) {
  b := mem[ctx]
  n' := mem[ctx + 1]
  m' := mem[ctx + 2]
  eAddr := mem[ctx + 3]
  vlAddr := mem[ctx + 4]
  elAddr := mem[ctx + 5]
  kBags := mem[ctx + 6]
  boAddr := mem[ctx + 7]
  beAddr := mem[ctx + 8]
  teAddr := mem[ctx + 9]
  curHp := bqP(b, phiPtr, phiLen, n', m', eAddr, vlAddr, elAddr, kBags, boAddr, beAddr, teAddr, bqOut, bqHp)
  return curHp
}

/-- Specification of `rocQueryRunBq`: owns `rocQueryCtxAssn c ctx`, `rocPhiEnc`, and the two `BagQuery`
free buffers, returning `curHp'` with `Mso.bagQueryOutAssn` and `(bqHp ↦ hit)`. -/
def rocQueryRunBqSpec (w : ℕ) (C_bq : ℕ × List ℕ → ℕ) :
    Spec ((c : RocQueryCtx) × RowSpec c.a c.d' × ℕ) where
  pre := fun ⟨c, spec, rem⟩ args =>
    ⨆ (ctx : ℕ) (phiPtr : ℕ) (bqOut : ℕ),
    let G' := inducedSubgraph c.J c.U
    let D' := renumberInducedTD c.U c.D
    let phiEnc := rocPhiEnc c.a c.d' spec
    let wCap := Mso.witnessBound spec.rN spec.rEdges.length G'.n G'.m
    let bqBud := 1 + C_bq (c.b, phiEnc) * (G'.n + G'.m + Mso.decompSize D' + 1)
    ⌜args = [ctx, phiPtr, phiEnc.length, bqOut, bqOut + wCap] ∧
      rocQueryCtxValid w c ∧
      phiPtr + phiEnc.length < 2 ^ w ∧
      bqOut + wCap < 2 ^ w ∧
      bqOut + wCap + bqBud + rem < 2 ^ w⌝ *
    rocQueryCtxAssn c ctx *
    Assn.list phiPtr phiEnc *
    Assn.free bqOut wCap *
    Assn.free (bqOut + wCap) (bqBud + rem) *
    $ ((bqBud + 80 : ℕ) : ℤ)
  post := fun ⟨c, spec, rem⟩ args v =>
    ⨆ (ctx : ℕ) (phiPtr : ℕ) (bqOut : ℕ) (hit : ℕ),
    let G' := inducedSubgraph c.J c.U
    let D' := renumberInducedTD c.U c.D
    let L := labelledInduced c.J c.U c.S
    let phiEnc := rocPhiEnc c.a c.d' spec
    let wCap := Mso.witnessBound spec.rN spec.rEdges.length G'.n G'.m
    let bqBud := 1 + C_bq (c.b, phiEnc) * (G'.n + G'.m + Mso.decompSize D' + 1)
    ⌜args = [ctx, phiPtr, phiEnc.length, bqOut, bqOut + wCap] ∧
      bqOut + wCap + 1 ≤ v ∧ v ≤ bqOut + wCap + bqBud⌝ *
    rocQueryCtxAssn c ctx *
    Assn.list phiPtr phiEnc *
    Mso.bagQueryOutAssn (rowModelFormula c.a c.d' spec) bqOut L hit *
    ((bqOut + wCap) ↦ hit) *
    Assn.block (bqOut + wCap + 1) (v - (bqOut + wCap + 1)) *
    Assn.free v rem

/-- Wrapper spec for `bqP` pinning the 6 `c.*` addresses (zero `⨆` address search during `sep_step`). -/
private def rocBqFixedSpec (w : ℕ) (C_bq : ℕ × List ℕ → ℕ) (c : RocQueryCtx)
    (spec : RowSpec c.a c.d') : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (phiPtr, curHp, wCap, rem) args =>
    let G' := inducedSubgraph c.J c.U
    let L := labelledInduced c.J c.U c.S
    let D' := renumberInducedTD c.U c.D
    let φ := rowModelFormula c.a c.d' spec
    let bqBud := 1 + C_bq (c.b, φ.encode) * (G'.n + G'.m + Mso.decompSize D' + 1)
    ⌜args = [c.b, phiPtr, φ.encode.length, G'.n, G'.m,
        c.eAddr, c.vlAddr, c.elAddr, D'.k, c.boAddr, c.beAddr, c.teAddr, curHp, curHp + wCap] ∧
      L.IsValid (c.a + 1) 1 ∧ D'.IsTreeDecomposition L.graph ∧ Mso.WidthAtMost D' c.b ∧
      wCap = Mso.witnessBound spec.rN spec.rEdges.length G'.n G'.m ∧
      phiPtr + φ.encode.length < 2 ^ w ∧
      c.eAddr + 2 * G'.m < 2 ^ w ∧
      c.vlAddr + G'.n < 2 ^ w ∧
      c.elAddr + G'.m < 2 ^ w ∧
      c.boAddr + (D'.k + 1) < 2 ^ w ∧
      c.beAddr + Mso.bagTotalSize D' < 2 ^ w ∧
      c.teAddr + 2 * D'.treeEdges.length < 2 ^ w ∧
      curHp + wCap < 2 ^ w ∧
      curHp + wCap + bqBud + rem < 2 ^ w⌝ *
    Assn.list phiPtr φ.encode *
    Mso.bagQueryInputAssn c.eAddr c.vlAddr c.elAddr c.boAddr c.beAddr c.teAddr L D' *
    Assn.free curHp wCap *
    Assn.free (curHp + wCap) (bqBud + rem) *
    $ (bqBud : ℤ)
  post := fun (phiPtr, curHp, wCap, rem) args v =>
    ⨆ (hit : ℕ),
    let G' := inducedSubgraph c.J c.U
    let L := labelledInduced c.J c.U c.S
    let D' := renumberInducedTD c.U c.D
    let φ := rowModelFormula c.a c.d' spec
    let bqBud := 1 + C_bq (c.b, φ.encode) * (G'.n + G'.m + Mso.decompSize D' + 1)
    ⌜args = [c.b, phiPtr, φ.encode.length, G'.n, G'.m,
        c.eAddr, c.vlAddr, c.elAddr, D'.k, c.boAddr, c.beAddr, c.teAddr, curHp, curHp + wCap] ∧
      curHp + wCap + 1 ≤ v ∧ v ≤ curHp + wCap + bqBud⌝ *
    Assn.list phiPtr φ.encode *
    Mso.bagQueryInputAssn c.eAddr c.vlAddr c.elAddr c.boAddr c.beAddr c.teAddr L D' *
    Mso.bagQueryOutAssn φ curHp L hit *
    ((curHp + wCap) ↦ hit) *
    Assn.block (curHp + wCap + 1) (v - (curHp + wCap + 1)) *
    Assn.free v rem

private lemma rocBqFixed_meets {w : ℕ} {p : Program} {bqP : ℕ}
    {C_bq : ℕ × List ℕ → ℕ} (c : RocQueryCtx) (spec : RowSpec c.a c.d')
    (hbq : Meets w p bqP (Mso.bagQueryRuntimeSpec w C_bq (rowModelFormula c.a c.d' spec))) :
    Meets w p bqP (rocBqFixedSpec w C_bq c spec) := by
  obtain ⟨body, hbody, htri⟩ := hbq
  refine ⟨body, hbody, fun ⟨phiPtr, curHp, wCap, rem⟩ args => ?_⟩
  have h := htri (c.b, labelledInduced c.J c.U c.S, renumberInducedTD c.U c.D, rem) args
  dsimp only [rocBqFixedSpec]
  have hpre : ∀ ρ, ⌜ρ = argRegs args⌝ *
      (⌜args = [c.b, phiPtr, (rowModelFormula c.a c.d' spec).encode.length,
          (inducedSubgraph c.J c.U).n, (inducedSubgraph c.J c.U).m,
          c.eAddr, c.vlAddr, c.elAddr, (renumberInducedTD c.U c.D).k,
          c.boAddr, c.beAddr, c.teAddr, curHp, curHp + wCap] ∧
        (labelledInduced c.J c.U c.S).IsValid (c.a + 1) 1 ∧
        (renumberInducedTD c.U c.D).IsTreeDecomposition (labelledInduced c.J c.U c.S).graph ∧
        Mso.WidthAtMost (renumberInducedTD c.U c.D) c.b ∧
        wCap = Mso.witnessBound spec.rN spec.rEdges.length
          (inducedSubgraph c.J c.U).n (inducedSubgraph c.J c.U).m ∧
        phiPtr + (rowModelFormula c.a c.d' spec).encode.length < 2 ^ w ∧
        c.eAddr + 2 * (inducedSubgraph c.J c.U).m < 2 ^ w ∧
        c.vlAddr + (inducedSubgraph c.J c.U).n < 2 ^ w ∧
        c.elAddr + (inducedSubgraph c.J c.U).m < 2 ^ w ∧
        c.boAddr + ((renumberInducedTD c.U c.D).k + 1) < 2 ^ w ∧
        c.beAddr + Mso.bagTotalSize (renumberInducedTD c.U c.D) < 2 ^ w ∧
        c.teAddr + 2 * (renumberInducedTD c.U c.D).treeEdges.length < 2 ^ w ∧
        curHp + wCap < 2 ^ w ∧
        curHp + wCap + (1 + C_bq (c.b, (rowModelFormula c.a c.d' spec).encode) *
          ((inducedSubgraph c.J c.U).n + (inducedSubgraph c.J c.U).m +
            Mso.decompSize (renumberInducedTD c.U c.D) + 1)) + rem < 2 ^ w⌝ *
        Assn.list phiPtr (rowModelFormula c.a c.d' spec).encode *
        Mso.bagQueryInputAssn c.eAddr c.vlAddr c.elAddr c.boAddr c.beAddr c.teAddr
          (labelledInduced c.J c.U c.S) (renumberInducedTD c.U c.D) *
        Assn.free curHp wCap *
        Assn.free (curHp + wCap) (1 + C_bq (c.b, (rowModelFormula c.a c.d' spec).encode) *
          ((inducedSubgraph c.J c.U).n + (inducedSubgraph c.J c.U).m +
            Mso.decompSize (renumberInducedTD c.U c.D) + 1) + rem) *
        $ ((1 + C_bq (c.b, (rowModelFormula c.a c.d' spec).encode) *
          ((inducedSubgraph c.J c.U).n + (inducedSubgraph c.J c.U).m +
            Mso.decompSize (renumberInducedTD c.U c.D) + 1)) : ℤ)) =
      ⌜args = [c.b, phiPtr, (rowModelFormula c.a c.d' spec).encode.length,
          (inducedSubgraph c.J c.U).n, (inducedSubgraph c.J c.U).m,
          c.eAddr, c.vlAddr, c.elAddr, (renumberInducedTD c.U c.D).k,
          c.boAddr, c.beAddr, c.teAddr, curHp, curHp + wCap] ∧
        (labelledInduced c.J c.U c.S).IsValid (c.a + 1) 1 ∧
        (renumberInducedTD c.U c.D).IsTreeDecomposition (labelledInduced c.J c.U c.S).graph ∧
        Mso.WidthAtMost (renumberInducedTD c.U c.D) c.b ∧
        wCap = Mso.witnessBound spec.rN spec.rEdges.length
          (inducedSubgraph c.J c.U).n (inducedSubgraph c.J c.U).m ∧
        phiPtr + (rowModelFormula c.a c.d' spec).encode.length < 2 ^ w ∧
        c.eAddr + 2 * (inducedSubgraph c.J c.U).m < 2 ^ w ∧
        c.vlAddr + (inducedSubgraph c.J c.U).n < 2 ^ w ∧
        c.elAddr + (inducedSubgraph c.J c.U).m < 2 ^ w ∧
        c.boAddr + ((renumberInducedTD c.U c.D).k + 1) < 2 ^ w ∧
        c.beAddr + Mso.bagTotalSize (renumberInducedTD c.U c.D) < 2 ^ w ∧
        c.teAddr + 2 * (renumberInducedTD c.U c.D).treeEdges.length < 2 ^ w ∧
        curHp + wCap < 2 ^ w ∧
        curHp + wCap + (1 + C_bq (c.b, (rowModelFormula c.a c.d' spec).encode) *
          ((inducedSubgraph c.J c.U).n + (inducedSubgraph c.J c.U).m +
            Mso.decompSize (renumberInducedTD c.U c.D) + 1)) + rem < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ *
        (Assn.list phiPtr (rowModelFormula c.a c.d' spec).encode *
        Mso.bagQueryInputAssn c.eAddr c.vlAddr c.elAddr c.boAddr c.beAddr c.teAddr
          (labelledInduced c.J c.U c.S) (renumberInducedTD c.U c.D) *
        Assn.free curHp wCap *
        Assn.free (curHp + wCap) (1 + C_bq (c.b, (rowModelFormula c.a c.d' spec).encode) *
          ((inducedSubgraph c.J c.U).n + (inducedSubgraph c.J c.U).m +
            Mso.decompSize (renumberInducedTD c.U c.D) + 1) + rem) *
        $ ((1 + C_bq (c.b, (rowModelFormula c.a c.d' spec).encode) *
          ((inducedSubgraph c.J c.U).n + (inducedSubgraph c.J c.U).m +
            Mso.decompSize (renumberInducedTD c.U c.D) + 1)) : ℤ))) :=
    fun _ => by ac_rfl
  refine Tri.mono_pre ?_ (fun ρ => le_of_eq (hpre ρ))
  refine Tri.pure_pre fun ⟨hargs, hLv, hDtd, hDw, hwEq, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ?_
  subst hwEq
  refine (h.mono_pre fun ρ => ?_).mono_post fun o _ => ?_
  · refine Assn.mul_le_mul_of_le le_rfl ?_
    refine le_iSup_of_le phiPtr (le_iSup_of_le c.eAddr (le_iSup_of_le c.vlAddr
      (le_iSup_of_le c.elAddr (le_iSup_of_le c.boAddr (le_iSup_of_le c.beAddr
      (le_iSup_of_le c.teAddr (le_iSup_of_le curHp (le_iSup_of_le (curHp +
        Mso.witnessBound spec.rN spec.rEdges.length (inducedSubgraph c.J c.U).n
          (inducedSubgraph c.J c.U).m) ?_))))))))
    dsimp only [Mso.bagQueryRuntimeSpec, Mso.bagQueryInputSize, labelledInduced]
    simp only [mul_assoc]
    exact Assn.le_pure_mul ⟨hargs, hLv, hDtd, hDw, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ le_rfl
  · dsimp only [Mso.bagQueryRuntimeSpec, Mso.bagQueryInputSize, labelledInduced]
    refine iSup_le fun p1 => iSup_le fun p2 => iSup_le fun p3 => iSup_le fun p4 =>
      iSup_le fun p5 => iSup_le fun p6 => iSup_le fun p7 => iSup_le fun p8 =>
      iSup_le fun p9 => iSup_le fun hit => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs', hlo, hhi⟩ => ?_
    have hEq := hargs.symm.trans hargs'
    simp only [List.cons.injEq, and_true, true_and] at hEq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hEq
    refine le_iSup_of_le hit ?_
    exact Assn.le_pure_mul ⟨hargs, hlo, hhi⟩ (le_of_eq (by ac_rfl))

theorem rocQueryRunBq_meets {w : ℕ} {p : Program} {f bqP : ℕ} {C_bq : ℕ × List ℕ → ℕ}
    (hp : p.procs[f]? = some (rocQueryRunBq bqP))
    (hbq : ∀ (lv le nV nE : ℕ) (φ : Mso.Formula lv le 0 0 nV nE),
      Meets w p bqP (Mso.bagQueryRuntimeSpec w C_bq φ)) :
    Meets w p f (rocQueryRunBqSpec w C_bq) := by
  sep_enter ⟨c, spec, rem⟩ with hctx hphiW hwCapW hbqW
  obtain ⟨hJ, hU, hSnd, hSU, hSlen, hD, hDw, heW, hvlW, helW, hboW, hbeW, hteW⟩ := hctx
  wr_set G' := inducedSubgraph c.J c.U
  wr_set D' := renumberInducedTD c.U c.D
  wr_set L := labelledInduced c.J c.U c.S
  wr_set φ := rowModelFormula c.a c.d' spec
  wr_set wCap := Mso.witnessBound spec.rN spec.rEdges.length G'.n G'.m
  have hLval : L.IsValid (c.a + 1) 1 := by simpa [hSlen] using labelledInduced_isValid hJ c.U c.S
  have hD'td : D'.IsTreeDecomposition L.graph := renumberInducedTD_isTreeDecomp hJ hU hD
  have hD'w : Mso.WidthAtMost D' c.b := renumberInducedTD_widthAtMost hDw
  have hctx_len : (rocCtxWords c).length = 15 := rfl
  sep_apply (rocQueryCtxAssn_eq_list_mul_body c ctx)
  sep_apply (rocQueryCtxBody_split_bq c)
  sep_step -- b := mem[ctx]
  rw [show b = c.b by rw [hb]; rfl]
  sep_step -- n' := mem[ctx + 1]
  rw [show n' = G'.n by rw [hn']; rfl]
  sep_step -- m' := mem[ctx + 2]
  rw [show m' = G'.m by rw [hm']; rfl]
  sep_step -- eAddr := mem[ctx + 3]
  rw [show eAddr = c.eAddr by rw [heAddr]; rfl]
  sep_step -- vlAddr := mem[ctx + 4]
  rw [show vlAddr = c.vlAddr by rw [hvlAddr]; rfl]
  sep_step -- elAddr := mem[ctx + 5]
  rw [show elAddr = c.elAddr by rw [helAddr]; rfl]
  sep_step -- kBags := mem[ctx + 6]
  rw [show kBags = D'.k by rw [hkBags]; rfl]
  sep_step -- boAddr := mem[ctx + 7]
  rw [show boAddr = c.boAddr by rw [hboAddr]; rfl]
  sep_step -- beAddr := mem[ctx + 8]
  rw [show beAddr = c.beAddr by rw [hbeAddr]; rfl]
  sep_step -- teAddr := mem[ctx + 9]
  rw [show teAddr = c.teAddr by rw [hteAddr]; rfl]
  have hbq_fixed := rocBqFixed_meets c spec (hbq (c.a + 1) 1 spec.rN spec.rEdges.length φ)
  clear hbq
  rw [rocPhiEnc_eq c.a c.d' spec] at hphiW hbqW ⊢
  sep_step from (phiPtr, bqOut, wCap, rem) -- curHp := bqP(...)
  rw [← rocPhiEnc_eq c.a c.d' spec] at hphiW hbqW ⊢
  sep_apply (rocQueryCtxBody_split_bq c).symm
  sep_apply (rocQueryCtxAssn_eq_list_mul_body c ctx).symm
  sep_step -- return curHp
  all_goals (try rw [rocPhiEnc_eq c.a c.d' spec]; dsimp only [G', D', φ, wCap] at *; wr_omega)

/-! ## Section 4: Hit-branch emitter (`rocQueryEmitHit`) -/

/-- Emit a positive row's `ConcreteRow` encoding via `copyP`, and in model mode (`mode ≠ 0`)
extract and append its original `RowWitness` via `extractWitP`. Returns the updated `outCur`. -/
wram_def rocQueryEmitHit (copyP extractWitP : ℕ)
    (mode, ctx, crPtr, crLen, bqOut, rN, rE, outCur, curHp) {
  ign := copyP(crPtr, outCur, crLen)
  outCur := outCur + crLen
  if mode {
    outCur := extractWitP(ctx, bqOut, rN, rE, outCur, curHp)
    return outCur
  } else {
    return outCur
  }
}

/-- Named input for `rocQueryEmitHitSpec`. -/
structure RocQueryEmitHitInput where
  mode : ℕ
  c : RocQueryCtx
  spec : RowSpec c.a c.d'
  A : Mso.Assignment spec.rN spec.rEdges.length
  vLists : List (List ℕ)
  eLists : List (List ℕ)
  outCap : ℕ

/-- Cost of `rocQueryEmitHit`. -/
def rocQueryEmitHitCost (n' m' rN rE crLen vEncLen : ℕ) : ℕ :=
  (17 * crLen + 10) + rocQueryExtractWitCost n' m' rN rE vEncLen + 50

/-- Specification of `rocQueryEmitHit`. -/
def rocQueryEmitHitSpec (w : ℕ) : Spec RocQueryEmitHitInput where
  pre := fun inp args =>
    ⨆ (ctx : ℕ) (crPtr : ℕ) (bqOut : ℕ) (outCur : ℕ) (curHp : ℕ),
    let G' := inducedSubgraph inp.c.J inp.c.U
    let L := labelledInduced inp.c.J inp.c.U inp.c.S
    let crEnc := rocCrEnc inp.c.a inp.c.d' inp.spec
    let bfsSp := 4 * G'.n + 3 * inp.spec.rN + 2
    ⌜args = [inp.mode, ctx, crPtr, crEnc.length, bqOut, inp.spec.rN, inp.spec.rEdges.length, outCur, curHp] ∧
      rocQueryCtxValid w inp.c ∧
      (rowModelFormula inp.c.a inp.c.d' inp.spec).Satisfies L inp.A ∧
      Mso.IsWitnessLists inp.A inp.vLists inp.eLists ∧
      rocQueryRowOutCap inp.c.a inp.c.d' G'.n inp.spec ≤ inp.outCap ∧
      crPtr + crEnc.length < 2 ^ w ∧
      bqOut + (Mso.encodeWitness inp.vLists inp.eLists).length < 2 ^ w ∧
      outCur + inp.outCap < 2 ^ w ∧
      curHp + bfsSp < 2 ^ w ∧
      G'.n < 2 ^ w ∧ inp.spec.rN + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    rocQueryCtxAssn inp.c ctx *
    Assn.list crPtr crEnc *
    Assn.list bqOut (Mso.encodeWitness inp.vLists inp.eLists) *
    Assn.free outCur inp.outCap *
    Assn.free curHp bfsSp *
    $ (rocQueryEmitHitCost G'.n G'.m inp.spec.rN inp.spec.rEdges.length crEnc.length (encLists inp.vLists).length : ℤ)
  post := fun inp args outCur' =>
    ⨆ (ctx : ℕ) (crPtr : ℕ) (bqOut : ℕ) (outCur : ℕ) (curHp : ℕ) (emitted : List ℕ),
    let G' := inducedSubgraph inp.c.J inp.c.U
    let cr := inp.spec.rocToConcreteRow
    let crEnc := rocCrEnc inp.c.a inp.c.d' inp.spec
    let bfsSp := 4 * G'.n + 3 * inp.spec.rN + 2
    ⌜args = [inp.mode, ctx, crPtr, crEnc.length, bqOut, inp.spec.rN, inp.spec.rEdges.length, outCur, curHp] ∧
      outCur' = outCur + emitted.length ∧
      emitted.length ≤ rocQueryRowOutCap inp.c.a inp.c.d' G'.n inp.spec ∧
      ∃ W : RowWitness,
        emitted = (if inp.mode = 0 then cr.encode else cr.encode ++ W.encode) ∧
        (inp.mode ≠ 0 → W.IsValid inp.c.J inp.c.S cr)⌝ *
    rocQueryCtxAssn inp.c ctx *
    Assn.list crPtr crEnc *
    Assn.list bqOut (Mso.encodeWitness inp.vLists inp.eLists) *
    Assn.list outCur emitted *
    Assn.free (outCur + emitted.length) (inp.outCap - emitted.length) *
    Assn.block curHp bfsSp

theorem rocQueryEmitHit_meets {w : ℕ} {p : Program} {f copyP extractWitP : ℕ}
    (hp : p.procs[f]? = some (rocQueryEmitHit copyP extractWitP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hextract : Meets w p extractWitP (rocQueryExtractWitnessSpec w)) :
    Meets w p f (rocQueryEmitHitSpec w) := by
  sep_enter ⟨mode, c, spec, A, vLists, eLists, outCap⟩
    with hctx hsat hwit houtCap hcrW hbqW houtW hhpW hn'W hrNW hw1
  wr_set G' := inducedSubgraph c.J c.U
  wr_set crEnc := rocCrEnc c.a c.d' spec
  wr_set bfsSp := 4 * G'.n + 3 * spec.rN + 2
  have hcrEnc_eq : crEnc = spec.rocToConcreteRow.encode := rocCrEnc_eq c.a c.d' spec
  have hcr_le : crEnc.length ≤ outCap := by
    rw [hcrEnc_eq]; unfold rocQueryRowOutCap at houtCap; wr_omega
  have hout_split : Assn.free outCur outCap =
      Assn.list outCur (List.replicate crEnc.length 0) *
      Assn.free (outCur + crEnc.length) (outCap - crEnc.length) := by
    conv_lhs => rw [show outCap = crEnc.length + (outCap - crEnc.length) by wr_omega]
    rw [Assn.free_add', Assn.free]
  sep_apply hout_split
  sep_step from (crEnc, List.replicate crEnc.length 0) -- copyP
  sep_step -- outCur := outCur + crLen
  rw [houtCur_1]
  sep_step -- if mode
  · -- Model mode (`mode ≠ 0`)
    have hcap_le : rocRowWitnessCap G'.n spec ≤ outCap - crEnc.length := by
      rw [hcrEnc_eq]; unfold rocQueryRowOutCap at houtCap; wr_omega
    sep_step from (⟨c, spec, A, vLists, eLists, outCap - crEnc.length⟩ : RocQueryExtractWitInput)
      with hW_le hW_val houtCur2 -- extractWitP
    rw [houtCur2]
    sep_apply (Assn.list_append outCur crEnc W.encode).symm
    have hlen_add : crEnc.length + W.encode.length = (crEnc ++ W.encode).length :=
      (List.length_append).symm
    have hfree_eq : Assn.free (outCur + crEnc.length + W.encode.length)
        (outCap - crEnc.length - W.encode.length) =
        Assn.free (outCur + (crEnc ++ W.encode).length)
          (outCap - (crEnc ++ W.encode).length) := by
      rw [← hlen_add, Nat.add_assoc, Nat.sub_sub]
    sep_apply hfree_eq
    rw [show outCur + crEnc.length + W.encode.length = outCur + (crEnc ++ W.encode).length by
      rw [← hlen_add, Nat.add_assoc]]
    sep_step -- return outCur
    all_goals first
      | exact ⟨W, by simp [hcond, hcrEnc_eq], fun _ => hW_val⟩
      | (simp only [List.length_append, hcrEnc_eq]; unfold rocQueryRowOutCap; dsimp only [G'] at *; wr_omega)
      | (unfold rocQueryEmitHitCost; dsimp only [G'] at *; wr_omega)
  · -- Value mode (`mode = 0`)
    sep_apply (Assn.free_le_block curHp bfsSp)
    sep_step -- return outCur
    all_goals first
      | exact ⟨emptyRowWitness, by simp [hcond, hcrEnc_eq], fun hne => absurd hcond hne⟩
      | (rw [hcrEnc_eq]; unfold rocQueryRowOutCap; dsimp only [G'] at *; wr_omega)
      | (unfold rocQueryEmitHitCost; dsimp only [G'] at *; wr_omega)

/-! ## Section 5: Row execution step (`rocQueryStepRow`) and single-row driver (`rocQueryOneRow`) -/

/-- Execute `runBqP` on a parsed row entry, dispatch to `emitHitP` on hit, and write
`[nextPos, outCur', curHp', hit]` into `resPtr[0..3]`. -/
wram_def rocQueryStepRow (runBqP emitHitP : ℕ)
    (mode, ctx, phiPtr, phiLen, crPtr, crLen, rN, rE, n', bqOut, bqHp, outCur, nextPos, resPtr) {
  curHp := runBqP(ctx, phiPtr, phiLen, bqOut, bqHp)
  hit := mem[bqHp]
  if hit {
    outCur := emitHitP(mode, ctx, crPtr, crLen, bqOut, rN, rE, outCur, curHp)
    curHp := curHp + 4 * n' + 3 * rN + 2
    mem[resPtr] := nextPos
    mem[resPtr + 1] := outCur
    mem[resPtr + 2] := curHp
    mem[resPtr + 3] := hit
    return 0
  } else {
    mem[resPtr] := nextPos
    mem[resPtr + 1] := outCur
    mem[resPtr + 2] := curHp
    mem[resPtr + 3] := hit
    return 0
  }
}

/-- Cost of `rocQueryStepRow`. -/
def rocQueryStepRowCost (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz : ℕ) (spec : RowSpec a d') : ℕ :=
  let φ := rowModelFormula a d' spec
  let cr := spec.rocToConcreteRow
  let wCap := Mso.witnessBound spec.rN spec.rEdges.length n' m'
  let bqBud := 1 + C_bq (b, φ.encode) * (n' + m' + dSz + 1)
  (bqBud + 80) + rocQueryEmitHitCost n' m' spec.rN spec.rEdges.length cr.encode.length wCap + 100

/-- Pure logical postcondition for querying one canonical row `spec` in `mode`. -/
def RocOneRowResult (mode : ℕ) (c : RocQueryCtx) (spec : RowSpec c.a c.d')
    (hit : ℕ) (emitted : List ℕ) : Prop :=
  let cr := spec.rocToConcreteRow
  (hit = 0 →
    emitted = [] ∧
    ∀ (hnd : c.S.Nodup) (hL : c.S.length = c.a),
      ¬ (cr.toRow c.S hnd (by rw [hL]; exact spec.rocToConcreteRow_isValid)).HasModelOn c.J c.U) ∧
  (hit ≠ 0 →
    ∃ W : RowWitness,
      hit = 1 ∧
      emitted = (if mode = 0 then cr.encode else cr.encode ++ W.encode) ∧
      (∀ (hnd : c.S.Nodup) (hL : c.S.length = c.a),
        (cr.toRow c.S hnd (by rw [hL]; exact spec.rocToConcreteRow_isValid)).HasModelOn c.J c.U) ∧
      (mode ≠ 0 → W.IsValid c.J c.S cr))

/-- Named input for `rocQueryStepRowSpec`, pinning pointer addresses so `sep_frame` matches
each heap atom syntactically without unifying heavy encoded lists against metavariables. -/
structure RocQueryStepRowInput where
  mode : ℕ
  c : RocQueryCtx
  spec : RowSpec c.a c.d'
  outCap : ℕ
  remHp : ℕ
  ctx : ℕ
  phiPtr : ℕ
  crPtr : ℕ
  curHp : ℕ
  outCur : ℕ
  nextPos : ℕ
  resPtr : ℕ

/-- Specification of `rocQueryStepRow`. -/
def rocQueryStepRowSpec (w : ℕ) (C_bq : ℕ × List ℕ → ℕ) : Spec RocQueryStepRowInput where
  pre := fun inp args =>
    ⨆ (res0 : List ℕ),
    let G' := inducedSubgraph inp.c.J inp.c.U
    let D' := renumberInducedTD inp.c.U inp.c.D
    let phiEnc := rocPhiEnc inp.c.a inp.c.d' inp.spec
    let crEnc := rocCrEnc inp.c.a inp.c.d' inp.spec
    let wCap := Mso.witnessBound inp.spec.rN inp.spec.rEdges.length G'.n G'.m
    let sp := rocQueryRowSpace C_bq inp.c.b inp.c.a inp.c.d' G'.n G'.m (Mso.decompSize D') inp.spec
    let tm := rocQueryStepRowCost C_bq inp.c.b inp.c.a inp.c.d' G'.n G'.m (Mso.decompSize D') inp.spec
    ⌜args = [inp.mode, inp.ctx, inp.phiPtr, phiEnc.length, inp.crPtr, crEnc.length,
        inp.spec.rN, inp.spec.rEdges.length, G'.n, inp.curHp, inp.curHp + wCap,
        inp.outCur, inp.nextPos, inp.resPtr] ∧
      rocQueryCtxValid w inp.c ∧
      res0.length = 4 ∧
      rocQueryRowOutCap inp.c.a inp.c.d' G'.n inp.spec ≤ inp.outCap ∧
      inp.phiPtr + phiEnc.length < 2 ^ w ∧
      inp.crPtr + crEnc.length < 2 ^ w ∧
      inp.outCur + inp.outCap < 2 ^ w ∧
      inp.curHp + sp + inp.remHp < 2 ^ w ∧
      inp.nextPos < 2 ^ w ∧
      inp.resPtr + 4 < 2 ^ w ∧
      G'.n < 2 ^ w ∧ inp.spec.rN + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    rocQueryCtxAssn inp.c inp.ctx *
    Assn.list inp.phiPtr phiEnc *
    Assn.list inp.crPtr crEnc *
    Assn.free inp.outCur inp.outCap *
    Assn.free inp.curHp (sp + inp.remHp) *
    Assn.list inp.resPtr res0 *
    $ (tm : ℤ)
  post := fun inp args r =>
    ⨆ (curHp1 : ℕ) (hit : ℕ) (emitted : List ℕ),
    let G' := inducedSubgraph inp.c.J inp.c.U
    let D' := renumberInducedTD inp.c.U inp.c.D
    let phiEnc := rocPhiEnc inp.c.a inp.c.d' inp.spec
    let crEnc := rocCrEnc inp.c.a inp.c.d' inp.spec
    let wCap := Mso.witnessBound inp.spec.rN inp.spec.rEdges.length G'.n G'.m
    let sp := rocQueryRowSpace C_bq inp.c.b inp.c.a inp.c.d' G'.n G'.m (Mso.decompSize D') inp.spec
    ⌜args = [inp.mode, inp.ctx, inp.phiPtr, phiEnc.length, inp.crPtr, crEnc.length,
        inp.spec.rN, inp.spec.rEdges.length, G'.n, inp.curHp, inp.curHp + wCap,
        inp.outCur, inp.nextPos, inp.resPtr] ∧ r = 0 ∧
      inp.curHp ≤ curHp1 ∧ curHp1 ≤ inp.curHp + sp ∧
      emitted.length ≤ rocQueryRowOutCap inp.c.a inp.c.d' G'.n inp.spec ∧
      RocOneRowResult inp.mode inp.c inp.spec hit emitted⌝ *
    rocQueryCtxAssn inp.c inp.ctx *
    Assn.list inp.phiPtr phiEnc *
    Assn.list inp.crPtr crEnc *
    Assn.list inp.outCur emitted *
    Assn.free (inp.outCur + emitted.length) (inp.outCap - emitted.length) *
    Assn.block inp.curHp (curHp1 - inp.curHp) *
    Assn.free curHp1 inp.remHp *
    Assn.list inp.resPtr [inp.nextPos, inp.outCur + emitted.length, curHp1, hit]

private lemma rocStepRow_hit_cost {C_bq : ℕ × List ℕ → ℕ} {b a d' n' m' dSz vEncLen : ℕ}
    {spec : RowSpec a d'} (hv : vEncLen ≤ Mso.witnessBound spec.rN spec.rEdges.length n' m') :
    let bqBud := 1 + C_bq (b, rocPhiEnc a d' spec) * (n' + m' + dSz + 1)
    (bqBud + 80) +
      rocQueryEmitHitCost n' m' spec.rN spec.rEdges.length (rocCrEnc a d' spec).length vEncLen + 100 ≤
      rocQueryStepRowCost C_bq b a d' n' m' dSz spec := by
  dsimp only; rw [rocPhiEnc_eq, rocCrEnc_eq]
  unfold rocQueryStepRowCost rocQueryEmitHitCost rocQueryExtractWitCost; dsimp only; wr_omega

private lemma rocStepRow_miss_cost {C_bq : ℕ × List ℕ → ℕ} {b a d' n' m' dSz : ℕ}
    {spec : RowSpec a d'} :
    let bqBud := 1 + C_bq (b, rocPhiEnc a d' spec) * (n' + m' + dSz + 1)
    (bqBud + 80) + 100 ≤ rocQueryStepRowCost C_bq b a d' n' m' dSz spec := by
  dsimp only; rw [rocPhiEnc_eq]
  unfold rocQueryStepRowCost; dsimp only; wr_omega

theorem rocQueryStepRow_meets {w : ℕ} {p : Program} {f runBqP emitHitP : ℕ}
    {C_bq : ℕ × List ℕ → ℕ}
    (hp : p.procs[f]? = some (rocQueryStepRow runBqP emitHitP))
    (hrunBq : Meets w p runBqP (rocQueryRunBqSpec w C_bq))
    (hemitHit : Meets w p emitHitP (rocQueryEmitHitSpec w)) :
    Meets w p f (rocQueryStepRowSpec w C_bq) := by
  sep_enter ⟨mode, c, spec, outCap, remHp, ctx, phiPtr, crPtr, curHp, outCur, nextPos, resPtr⟩
    with hctx hresLen houtCap hphiW hcrW houtW hhpW hnextW hresW hn'W hrNW hw1
  have hctx0 := hctx
  obtain ⟨hJ, hU, hSnd, hSU, hSlen, _, _, _, _, _, _, _, _⟩ := hctx
  wr_set G' := inducedSubgraph c.J c.U
  wr_set D' := renumberInducedTD c.U c.D
  wr_set L := labelledInduced c.J c.U c.S
  wr_set φ := rowModelFormula c.a c.d' spec
  wr_set cr := spec.rocToConcreteRow
  wr_set wCap := Mso.witnessBound spec.rN spec.rEdges.length G'.n G'.m
  wr_set bqBud := 1 + C_bq (c.b, rocPhiEnc c.a c.d' spec) * (G'.n + G'.m + Mso.decompSize D' + 1)
  wr_set bfsSp := 4 * G'.n + 3 * spec.rN + 2
  wr_set sp := rocQueryRowSpace C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') spec
  wr_set tm := rocQueryStepRowCost C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') spec
  have hsp_eq : sp = wCap + bqBud + bfsSp := by
    dsimp only [sp, rocQueryRowSpace, bqBud, wCap, bfsSp]; rw [rocPhiEnc_eq]
  have hbqBud_def : bqBud = 1 + C_bq (c.b, rocPhiEnc c.a c.d' spec) *
      ((inducedSubgraph c.J c.U).n + (inducedSubgraph c.J c.U).m + Mso.decompSize (renumberInducedTD c.U c.D) + 1) := rfl
  have hsp_def : sp = rocQueryRowSpace C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n
      (inducedSubgraph c.J c.U).m (Mso.decompSize (renumberInducedTD c.U c.D)) spec := rfl
  have htm_def : tm = rocQueryStepRowCost C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n
      (inducedSubgraph c.J c.U).m (Mso.decompSize (renumberInducedTD c.U c.D)) spec := rfl
  have hwCap_def : wCap = Mso.witnessBound spec.rN spec.rEdges.length
      (inducedSubgraph c.J c.U).n (inducedSubgraph c.J c.U).m := rfl
  have hcost_m : (bqBud + 80) + 100 ≤ tm := rocStepRow_miss_cost (C_bq := C_bq) (b := c.b) (dSz := Mso.decompSize D')
  have hcost_h_all : ∀ vEncLen ≤ wCap,
      (bqBud + 80) + rocQueryEmitHitCost G'.n G'.m spec.rN spec.rEdges.length (rocCrEnc c.a c.d' spec).length vEncLen + 100 ≤ tm :=
    fun _ hv => rocStepRow_hit_cost (C_bq := C_bq) (b := c.b) (dSz := Mso.decompSize D') hv
  have hrunBq_w : curHp + Mso.witnessBound spec.rN spec.rEdges.length (inducedSubgraph c.J c.U).n
      (inducedSubgraph c.J c.U).m + (1 + C_bq (c.b, rocPhiEnc c.a c.d' spec) *
        ((inducedSubgraph c.J c.U).n + (inducedSubgraph c.J c.U).m + Mso.decompSize (renumberInducedTD c.U c.D) + 1)) +
      (bfsSp + remHp) < 2 ^ w := by
    change curHp + wCap + bqBud + (bfsSp + remHp) < 2 ^ w; wr_omega
  have hhp_split : Assn.free curHp (sp + remHp) =
      Assn.free curHp wCap * Assn.free (curHp + wCap) (bqBud + (bfsSp + remHp)) := by
    have hsp' : sp + remHp = wCap + (bqBud + (bfsSp + remHp)) := by wr_omega
    rw [hsp', Assn.free_add']
  sep_apply hhp_split
  sep_step from ⟨c, spec, bfsSp + remHp⟩ -- curHp := runBqP(...)
  clear hrunBq
  have hbq_lo' : curHp + wCap + 1 ≤ curHp_1 := by assumption
  have hbq_hi' : curHp_1 ≤ curHp + wCap + bqBud := by assumption
  -- Make `bqBud`, `sp`, `tm` opaque `ℕ`s so `omega` closes everything without `nlinarith`!
  clear_value bqBud sp tm
  sep_step -- hit := mem[bqHp]
  sep_step -- if hit
  · -- Hit branch (`hit ≠ 0`)
    have hhit_unfold : Mso.bagQueryOutAssn φ curHp L hit ≤
        ⨆ (A : Mso.Assignment spec.rN spec.rEdges.length) (vLists : List (List ℕ)) (eLists : List (List ℕ)),
          ⌜hit = 1 ∧ φ.Satisfies L A ∧ Mso.IsWitnessLists A vLists eLists⌝ *
          Assn.list curHp (Mso.encodeWitness vLists eLists) *
          Assn.block (curHp + (Mso.encodeWitness vLists eLists).length)
            (wCap - (Mso.encodeWitness vLists eLists).length) := by
      unfold Mso.bagQueryOutAssn
      exact sup_le (Assn.pure_mul_le.mpr fun ⟨h0, _⟩ => absurd h0 hcond) le_rfl
    sep_apply hhit_unfold
    have hhit1 : hit = 1 := by assumption
    rw [hhit1]
    have hsat : φ.Satisfies L A := by assumption
    have hwit : Mso.IsWitnessLists A vLists eLists := by assumption
    obtain ⟨_, _, _, _, _, hwit_len⟩ := rocExtract_witness_facts hJ hU hSnd hSU hSlen hsat hwit
    have hmod_on : ∀ (hnd : c.S.Nodup) (hL : c.S.length = c.a),
        (cr.toRow c.S hnd (by rw [hL]; exact spec.rocToConcreteRow_isValid)).HasModelOn c.J c.U :=
      fun hnd hL => (exists_sat_rowModelFormula_iff hJ hU hnd hSU hL spec).mp ⟨A, hsat⟩
    have hv_enc_le : (encLists vLists).length ≤ wCap := by
      have : (encLists vLists).length ≤ (Mso.encodeWitness vLists eLists).length := by
        unfold Mso.encodeWitness; simp
      wr_omega
    have hcurHp1_bfs_w : curHp_1 + (4 * (inducedSubgraph c.J c.U).n + 3 * spec.rN + 2) < 2 ^ w := by
      change curHp_1 + bfsSp < 2 ^ w; wr_omega
    sep_apply (Assn.free_add' curHp_1 bfsSp remHp)
    sep_step from (⟨mode, c, spec, A, vLists, eLists, outCap⟩ : RocQueryEmitHitInput)
      with hem_le hW_ex houtCur1 -- emitHitP
    obtain ⟨W, hem_eq, hW_val⟩ := hW_ex
    rw [houtCur1]
    sep_step -- curHp := curHp + 4 * n' + 3 * rN + 2
    rw [show curHp_2 = curHp_1 + bfsSp by rw [hcurHp_2]; dsimp only [bfsSp]; wr_omega]
    sep_step -- mem[resPtr] := nextPos
    sep_step -- mem[resPtr + 1] := outCur
    sep_step -- mem[resPtr + 2] := curHp
    sep_step -- mem[resPtr + 3] := hit
    sep_apply (list_le_block_of_len (a := curHp) (rfl : (Mso.encodeWitness vLists eLists).length = _))
    sep_apply (roc_block_merge2 (show (Mso.encodeWitness vLists eLists).length +
        (wCap - (Mso.encodeWitness vLists eLists).length) = wCap by wr_omega))
    sep_apply (roc_pt_le_block (curHp + wCap) 1)
    sep_apply (roc_block_merge2 (show 1 + (curHp_1 - (curHp + wCap + 1)) = curHp_1 - (curHp + wCap) by wr_omega))
    sep_apply (block_chain rfl (show wCap + (curHp_1 - (curHp + wCap)) = curHp_1 - curHp by wr_omega))
    sep_apply (block_chain (show curHp_1 = curHp + (curHp_1 - curHp) by wr_omega)
      (show curHp_1 - curHp + bfsSp = curHp_1 + bfsSp - curHp by wr_omega))
    sep_apply (congrArg (Assn.list resPtr) (res0_set4 hresLen _ _ _ _))
    have hres_ok : RocOneRowResult mode c spec 1 emitted :=
      ⟨fun h0 => absurd h0 (by wr_omega), fun _ => ⟨W, rfl, hem_eq, hmod_on, hW_val⟩⟩
    have hcost_h := hcost_h_all _ hv_enc_le
    sep_step -- return 0
    all_goals (try rw [← hbqBud_def]; dsimp only [G', D'] at hcost_h ⊢; wr_omega)
  · -- Miss branch (`hit = 0`)
    have hmiss_unfold : Mso.bagQueryOutAssn φ curHp L hit ≤
        ⌜hit = 0 ∧ ¬ ∃ A : Mso.Assignment spec.rN spec.rEdges.length, φ.Satisfies L A⌝ *
          Assn.block curHp wCap := by
      unfold Mso.bagQueryOutAssn
      refine sup_le le_rfl (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_)
      rw [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨h1, _⟩ => by wr_omega
    sep_apply hmiss_unfold
    have hhit0 : hit = 0 := by assumption
    rw [hhit0]
    have hnosat : ¬ ∃ A : Mso.Assignment spec.rN spec.rEdges.length, φ.Satisfies L A := by assumption
    have hnomod : ∀ (hnd : c.S.Nodup) (hL : c.S.length = c.a),
        ¬ (cr.toRow c.S hnd (by rw [hL]; exact spec.rocToConcreteRow_isValid)).HasModelOn c.J c.U :=
      fun hnd hL hmod => hnosat ((exists_sat_rowModelFormula_iff hJ hU hnd hSU hL spec).mpr hmod)
    sep_step -- mem[resPtr] := nextPos
    sep_step -- mem[resPtr + 1] := outCur
    sep_step -- mem[resPtr + 2] := curHp
    sep_step -- mem[resPtr + 3] := hit
    sep_apply (roc_pt_le_block (curHp + wCap) 0)
    sep_apply (roc_block_merge2 (show 1 + (curHp_1 - (curHp + wCap + 1)) = curHp_1 - (curHp + wCap) by wr_omega))
    sep_apply (block_chain rfl (show wCap + (curHp_1 - (curHp + wCap)) = curHp_1 - curHp by wr_omega))
    have hfree_drop : Assn.free curHp_1 (bfsSp + remHp) ≤ Assn.free curHp_1 remHp * Assn.gc := by
      rw [show bfsSp + remHp = remHp + bfsSp by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    sep_apply hfree_drop
    sep_apply (show Assn.free outCur outCap =
        Assn.list outCur [] * Assn.free (outCur + ([] : List ℕ).length) (outCap - ([] : List ℕ).length) by simp)
    sep_apply (congrArg (Assn.list resPtr) (res0_set4 hresLen _ _ _ _))
    rw [show [nextPos, outCur, curHp_1, 0] =
        [nextPos, outCur + ([] : List ℕ).length, curHp_1, 0] by simp]
    have hres_ok : RocOneRowResult mode c spec 0 [] :=
      ⟨fun _ => ⟨rfl, hnomod⟩, fun hne => absurd rfl hne⟩
    sep_step -- return 0

/-- Parse one canonical row entry at `pos` and delegate execution to `stepRowP`.
Writes `[nextPos, outCur', curHp', hit]` into `resPtr[0..3]`. -/
wram_def rocQueryOneRow (stepRowP : ℕ)
    (mode, ctx, pos, outCur, curHp, resPtr) {
  n' := mem[ctx + 1]
  m' := mem[ctx + 2]
  rN := mem[pos]
  rE := mem[pos + 1]
  phiLen := mem[pos + 2]
  phiPtr := pos + 3
  crLenPtr := phiPtr + phiLen
  crLen := mem[crLenPtr]
  crPtr := crLenPtr + 1
  nextPos := crPtr + crLen
  wCap := rN + 1 + rN * n' + rE + 1 + rE * m'
  bqOut := curHp
  bqHp := bqOut + wCap
  ign := stepRowP(mode, ctx, phiPtr, phiLen, crPtr, crLen, rN, rE, n', bqOut, bqHp, outCur, nextPos, resPtr)
  return 0
}

/-- Named input for `rocQueryOneRowSpec`, pinning pointer addresses for fast syntactic framing. -/
structure RocQueryOneRowInput where
  mode : ℕ
  c : RocQueryCtx
  spec : RowSpec c.a c.d'
  outCap : ℕ
  remHp : ℕ
  ctx : ℕ
  pos : ℕ
  outCur : ℕ
  curHp : ℕ
  resPtr : ℕ

/-- Specification of `rocQueryOneRow` for a single canonical row `spec`. -/
def rocQueryOneRowSpec (w : ℕ) (C_bq : ℕ × List ℕ → ℕ) : Spec RocQueryOneRowInput where
  pre := fun inp args =>
    ⨆ (res0 : List ℕ),
    let G' := inducedSubgraph inp.c.J inp.c.U
    let D' := renumberInducedTD inp.c.U inp.c.D
    let entry := rocQueryEntry inp.c.a inp.c.d' inp.spec
    let sp := rocQueryRowSpace C_bq inp.c.b inp.c.a inp.c.d' G'.n G'.m (Mso.decompSize D') inp.spec
    let tm := rocQueryRowTime C_bq inp.c.b inp.c.a inp.c.d' G'.n G'.m (Mso.decompSize D') inp.spec
    ⌜args = [inp.mode, inp.ctx, inp.pos, inp.outCur, inp.curHp, inp.resPtr] ∧
      rocQueryCtxValid w inp.c ∧
      res0.length = 4 ∧
      rocQueryRowOutCap inp.c.a inp.c.d' G'.n inp.spec ≤ inp.outCap ∧
      inp.pos + entry.length < 2 ^ w ∧
      inp.outCur + inp.outCap < 2 ^ w ∧
      inp.curHp + sp + inp.remHp < 2 ^ w ∧
      inp.resPtr + 4 < 2 ^ w ∧
      G'.n < 2 ^ w ∧ inp.spec.rN + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    rocQueryCtxAssn inp.c inp.ctx *
    Assn.list inp.pos entry *
    Assn.free inp.outCur inp.outCap *
    Assn.free inp.curHp (sp + inp.remHp) *
    Assn.list inp.resPtr res0 *
    $ (tm : ℤ)
  post := fun inp args r =>
    ⨆ (curHp1 : ℕ) (hit : ℕ) (emitted : List ℕ),
    let G' := inducedSubgraph inp.c.J inp.c.U
    let D' := renumberInducedTD inp.c.U inp.c.D
    let entry := rocQueryEntry inp.c.a inp.c.d' inp.spec
    let sp := rocQueryRowSpace C_bq inp.c.b inp.c.a inp.c.d' G'.n G'.m (Mso.decompSize D') inp.spec
    ⌜args = [inp.mode, inp.ctx, inp.pos, inp.outCur, inp.curHp, inp.resPtr] ∧ r = 0 ∧
      inp.curHp ≤ curHp1 ∧ curHp1 ≤ inp.curHp + sp ∧
      emitted.length ≤ rocQueryRowOutCap inp.c.a inp.c.d' G'.n inp.spec ∧
      RocOneRowResult inp.mode inp.c inp.spec hit emitted⌝ *
    rocQueryCtxAssn inp.c inp.ctx *
    Assn.list inp.pos entry *
    Assn.list inp.outCur emitted *
    Assn.free (inp.outCur + emitted.length) (inp.outCap - emitted.length) *
    Assn.block inp.curHp (curHp1 - inp.curHp) *
    Assn.free curHp1 inp.remHp *
    Assn.list inp.resPtr [inp.pos + entry.length, inp.outCur + emitted.length, curHp1, hit]

private lemma rocOneRow_step_cost {C_bq : ℕ × List ℕ → ℕ} {b a d' n' m' dSz : ℕ}
    {spec : RowSpec a d'} :
    rocQueryStepRowCost C_bq b a d' n' m' dSz spec + 160 ≤
      rocQueryRowTime C_bq b a d' n' m' dSz spec := by
  unfold rocQueryRowTime rocQueryStepRowCost rocQueryEmitHitCost rocQueryExtractWitCost
  dsimp only; wr_omega

theorem rocQueryOneRow_meets {w : ℕ} {p : Program} {f stepRowP : ℕ}
    {C_bq : ℕ × List ℕ → ℕ}
    (hp : p.procs[f]? = some (rocQueryOneRow stepRowP))
    (hstep : Meets w p stepRowP (rocQueryStepRowSpec w C_bq)) :
    Meets w p f (rocQueryOneRowSpec w C_bq) := by
  sep_enter ⟨mode, c, spec, outCap, remHp, ctx, pos, outCur, curHp, resPtr⟩
    with hctx hresLen houtCap hposW houtW hhpW hresW hn'W hrNW hw1
  wr_set G' := inducedSubgraph c.J c.U
  wr_set D' := renumberInducedTD c.U c.D
  rw [← rocEntryList_eq c.a c.d' spec] at hposW ⊢
  wr_set wCap := Mso.witnessBound spec.rN spec.rEdges.length G'.n G'.m
  wr_set sp := rocQueryRowSpace C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') spec
  have hwCap_le_sp : wCap ≤ sp := by unfold sp rocQueryRowSpace; wr_omega
  have hcost : rocQueryStepRowCost C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n
      (inducedSubgraph c.J c.U).m (Mso.decompSize (renumberInducedTD c.U c.D)) spec + 160 ≤
      rocQueryRowTime C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n
      (inducedSubgraph c.J c.U).m (Mso.decompSize (renumberInducedTD c.U c.D)) spec :=
    rocOneRow_step_cost (C_bq := C_bq) (b := c.b) (dSz := Mso.decompSize (renumberInducedTD c.U c.D))
  have hentry_len : (rocEntryList c.a c.d' spec).length =
      3 + (rocPhiEnc c.a c.d' spec).length + 1 + (rocCrEnc c.a c.d' spec).length :=
    rocEntry_length_eq c.a c.d' spec
  have hctx_len : (rocCtxWords c).length = 15 := rfl
  have hcurHp_wCap_w : curHp + wCap < 2 ^ w := by wr_omega
  -- Load ONLY `n'` and `m'` from `ctx`, then fold `rocQueryCtxAssn` right back
  sep_apply (rocQueryCtxAssn_eq_list_mul_body c ctx)
  sep_step -- n' := mem[ctx + 1]
  rw [show n' = G'.n by rw [hn']; rfl]
  sep_step -- m' := mem[ctx + 2]
  rw [show m' = G'.m by rw [hm']; rfl]
  sep_apply (rocQueryCtxAssn_eq_list_mul_body c ctx).symm
  -- Split `Assn.list pos (rocEntryList ...)` pairwise (2 atoms per step)
  sep_apply (rocEntry_split1 pos c.a c.d' spec)
  sep_apply (rocEntry_split2 pos c.a c.d' spec)
  sep_apply (rocEntry_split3 pos c.a c.d' spec)
  sep_apply (rocEntry_split4 pos c.a c.d' spec)
  sep_apply (rocEntry_split5 pos c.a c.d' spec)
  sep_step -- rN := mem[pos]
  rw [hrN]
  sep_step -- rE := mem[pos + 1]
  rw [hrE]
  sep_step -- phiLen := mem[pos + 2]
  rw [hphiLen]
  sep_step -- phiPtr := pos + 3
  sep_step -- crLenPtr := phiPtr + phiLen
  rw [hcrLenPtr]
  sep_step -- crLen := mem[crLenPtr]
  rw [hcrLen]
  sep_step -- crPtr := crLenPtr + 1
  rw [hcrPtr]
  sep_step -- nextPos := crPtr + crLen
  rw [show nextPos = pos + (rocEntryList c.a c.d' spec).length by rw [hnextPos, hentry_len]; wr_omega]
  have hwCap_eq : spec.rN + 1 + spec.rN * G'.n + spec.rEdges.length + 1 + spec.rEdges.length * G'.m = wCap := by
    unfold wCap Mso.witnessBound; wr_omega
  have hwCap_w : spec.rN + 1 + spec.rN * G'.n + spec.rEdges.length + 1 + spec.rEdges.length * G'.m < 2 ^ w := by
    rw [hwCap_eq]; wr_omega
  sep_step -- wCap := ...
  rw [show wCap_1 = wCap by rw [hwCap_1, hwCap_eq]]
  sep_step -- bqOut := curHp
  sep_step -- bqHp := bqOut + wCap
  sep_step from (⟨mode, c, spec, outCap, remHp, ctx, pos + 3,
      pos + 3 + (rocPhiEnc c.a c.d' spec).length + 1, curHp, outCur,
      pos + (rocEntryList c.a c.d' spec).length, resPtr⟩ : RocQueryStepRowInput) -- ign := stepRowP(...)
  -- Fold `entry` back pairwise (only ONCE, straight-line!)
  sep_apply (rocEntry_split5 pos c.a c.d' spec).symm
  sep_apply (rocEntry_split4 pos c.a c.d' spec).symm
  sep_apply (rocEntry_split3 pos c.a c.d' spec).symm
  sep_apply (rocEntry_split2 pos c.a c.d' spec).symm
  sep_apply (rocEntry_split1 pos c.a c.d' spec).symm
  rw [rocEntryList_eq c.a c.d' spec]
  sep_step -- return 0
  all_goals (dsimp only [sp, G', D'] at *; wr_omega)

end MinorDecomp
