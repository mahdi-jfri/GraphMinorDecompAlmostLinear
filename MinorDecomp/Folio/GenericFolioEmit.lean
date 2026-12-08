module

public import MinorDecomp.Folio.GenericFolioEmitOne
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3c-2 of `[KPS, Lemma 8.1]`: full row-table emission (`gfEmitAllRows`)

This file verifies `gfEmitAllRows_meets` as a 1-call `for` loop over `gfEmitOneRow`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Specification of `gfEmitAllRows`: emits all canonical row models from `C : CliqueData G X k δ`
into `outA[0 .. out.length)`, returning `out.length` and proving `IsGenericFolioOutput G X δ out`. -/
def gfEmitAllRowsSpec (w k δ : ℕ) :
    Spec (EmitAllInput k δ) where
  pre := fun ⟨G, _, C, inp⟩ args =>
    let K := k + δ
    let rows := allCanonicalRowSpecs k δ
    ⨆ (tblA : ℕ) (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ)
      (joinMatA : ℕ) (headA : ℕ) (outA : ℕ) (outMeta : ℕ),
    ⌜args = [K, rows.length, tblA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, headA, outA, outMeta] ∧
      inp.head0.length = K ∧ inp.om0.length = 2 ∧
      genericFolioOutCap k δ G.n ≤ inp.out0.length ∧
      (rowTable k δ).length < 2 ^ w ∧ inp.out0.length < 2 ^ w ∧
      G.n < 2 ^ w ∧ K * K < 2 ^ w ∧
      joinMatA + K * K < 2 ^ w ∧ outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tblA (rowTable k δ) *
      Assn.list cVOffA (offsets K C.cV) *
      Assn.list cVBufA (targets K C.cV ++ inp.cVTail) *
      Assn.list cTOffA (offsets K C.cT) *
      Assn.list cTBufA (targets K C.cT ++ inp.cTTail) *
      Assn.list joinMatA C.joinMat *
      Assn.list headA inp.head0 *
      Assn.list outA inp.out0 *
      Assn.list outMeta inp.om0
  post := fun ⟨G, X, C, inp⟩ args outLen =>
    let K := k + δ
    let rows := allCanonicalRowSpecs k δ
    ⨆ (tblA : ℕ) (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ)
      (joinMatA : ℕ) (headA : ℕ) (outA : ℕ) (outMeta : ℕ)
      (head1 : List ℕ) (om1 : List ℕ) (out : List ℕ),
    ⌜args = [K, rows.length, tblA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, headA, outA, outMeta] ∧
      outLen = out.length ∧ out.length ≤ genericFolioOutCap k δ G.n ∧
      head1.length = K ∧ om1.length = 2 ∧
      (X.card = k → IsGenericFolioOutput G X δ out)⌝ *
      Assn.list tblA (rowTable k δ) *
      Assn.list cVOffA (offsets K C.cV) *
      Assn.list cVBufA (targets K C.cV ++ inp.cVTail) *
      Assn.list cTOffA (offsets K C.cT) *
      Assn.list cTBufA (targets K C.cT ++ inp.cTTail) *
      Assn.list joinMatA C.joinMat *
      Assn.list headA head1 *
      Assn.list outA (out ++ inp.out0.drop out.length) *
      Assn.list outMeta om1

/-- Step cost of `gfEmitAllRows`: `O_{k, δ}(G.n + 1)`. -/
def gfEmitAllRowsCost (k δ n : ℕ) : ℕ :=
  let K := k + δ
  let numRows := (allCanonicalRowSpecs k δ).length
  numRows * (130 * oneRowOutCap k δ n + 520 * K + 65 * K * K + 620) + 160

private lemma rowTable_drop_at {k δ idx : ℕ} (hidx : idx < (allCanonicalRowSpecs k δ).length) :
    (rowTable k δ).drop (rowTableOff k δ idx) =
      ((allCanonicalRowSpecs k δ)[idx]'hidx).encodeFlat ++
        (((allCanonicalRowSpecs k δ).drop (idx + 1)).flatMap RowSpec.encodeFlat) := by
  wr_set rows := allCanonicalRowSpecs k δ
  have hsplit : rows = rows.take idx ++ (rows[idx]'hidx :: rows.drop (idx + 1)) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  unfold rowTable rowTableOff
  have h1 : rows.flatMap RowSpec.encodeFlat =
      (rows.take idx).flatMap RowSpec.encodeFlat ++
        ((rows[idx]'hidx).encodeFlat ++ (rows.drop (idx + 1)).flatMap RowSpec.encodeFlat) := by
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  change (rows.flatMap RowSpec.encodeFlat).drop ((rows.take idx).flatMap RowSpec.encodeFlat).length = _
  rw [h1, List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]

private lemma rowTableOff_succ {k δ idx : ℕ} (hidx : idx < (allCanonicalRowSpecs k δ).length) :
    rowTableOff k δ (idx + 1) =
      rowTableOff k δ idx + ((allCanonicalRowSpecs k δ)[idx]'hidx).encodeFlat.length := by
  unfold rowTableOff
  rw [List.take_succ_eq_append_getElem hidx, List.flatMap_append, List.flatMap_singleton,
    List.length_append]

private lemma rowTableOff_le_len {k δ idx : ℕ} :
    rowTableOff k δ idx ≤ (rowTable k δ).length := by
  unfold rowTableOff rowTable
  exact ((List.take_sublist idx (allCanonicalRowSpecs k δ)).flatMap RowSpec.encodeFlat).length_le

private lemma isGenericFolioOutput_of_cliqueData {G : Graph} {X : Finset ℕ} {k δ : ℕ}
    (C : CliqueData G X k δ) (hcard : X.card = k) :
    IsGenericFolioOutput G X δ
      (((allCanonicalRowSpecs k δ).map fun spec => emitRowWords C.cV C.cT C.joinMat spec).flatten) := by
  subst hcard
  let namesFn : Fin X.card → ℕ := fun i => C.names.getD i.1 0
  have hbij : ∀ i, namesFn i ∈ X := fun i => by
    dsimp only [namesFn]
    rw [List.getD_eq_getElem _ _ (by rw [C.names_len]; exact i.2)]
    exact C.names_sub _ (List.getElem_mem _)
  have hinj : Function.Injective namesFn := fun i j heq => by
    dsimp only [namesFn] at heq
    rw [List.getD_eq_getElem _ _ (by rw [C.names_len]; exact i.2),
      List.getD_eq_getElem _ _ (by rw [C.names_len]; exact j.2)] at heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff C.names_nd).mp heq)
  let chunks := (allCanonicalRowSpecs X.card δ).map fun spec => emitRowWords C.cV C.cT C.joinMat spec
  refine ⟨namesFn, hbij, hinj, chunks, by simp [chunks], fun i => ?_, rfl⟩
  have hget : chunks.getD i.1 [] = emitRowWords C.cV C.cT C.joinMat ((allCanonicalRowSpecs X.card δ)[i]) := by
    rw [List.getD_eq_getElem _ _ (by simp [chunks, i.2])]
    simp [chunks]
  rw [hget]
  exact isEncodedRowTreeModel_of_cliqueData C ((allCanonicalRowSpecs X.card δ)[i])

private def emitAllInv {G : Graph} {X : Finset ℕ} {k δ : ℕ} (C : CliqueData G X k δ)
    (out0 : List ℕ) (idx tblPosC outPosC : ℕ) (headArr outArr omArr : List ℕ) : Prop :=
  let rows := allCanonicalRowSpecs k δ
  let prefOut := ((rows.take idx).map fun spec => emitRowWords C.cV C.cT C.joinMat spec).flatten
  idx ≤ rows.length ∧
  tblPosC = rowTableOff k δ idx ∧
  outPosC = prefOut.length ∧
  headArr.length = k + δ ∧
  omArr.length = 2 ∧
  outArr = prefOut ++ out0.drop outPosC

set_option maxHeartbeats 400000 in
theorem gfEmitAllRows_meets {w k δ : ℕ} {p : Program} {f emitOneP : ℕ}
    (hp : p.procs[f]? = some (gfEmitAllRows emitOneP))
    (heOne : Meets w p emitOneP ((gfEmitOneRowSpec w k δ).withCost fun x _ =>
      gfEmitOneRowCost k δ x)) :
    Meets w p f ((gfEmitAllRowsSpec w k δ).withCost fun x _ =>
      gfEmitAllRowsCost k δ x.G.n) := by
  sep_enter ⟨G, X, C, inp⟩ with hhead0 hom0 hout_cap htbl_w hout_w hn_w hKK_w hjm_fit houtMeta_w hw1
  wr_set K := k + δ
  wr_set rows := allCanonicalRowSpecs k δ
  let allOut := (rows.map fun spec => emitRowWords C.cV C.cT C.joinMat spec).flatten
  have hallOut_le : allOut.length ≤ genericFolioOutCap k δ G.n := allRowsOut_len_le C
  have hstart_cV_le : start C.cV K ≤ G.n := by
    have hsum := cliqueData_sum_cV_le C (cs := List.range K) List.nodup_range (fun c hc => List.mem_range.mp hc)
    have hst : ∀ m, start C.cV m = ((List.range m).flatMap C.cV).length := by
      intro m; induction m with
      | zero => simp [start]
      | succ m ih => rw [start_succ, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
    rw [hst K]; exact hsum
  have hstart_cT_le : start C.cT K ≤ G.n := by
    have hle : ∀ m ≤ K, start C.cT m ≤ start C.cV m := by
      intro m; induction m with
      | zero => intro _; simp [start]
      | succ m ih =>
        intro hm
        rw [start_succ, start_succ]
        have h1 := cliqueData_cT_len_lt C (show m < K by wr_omega)
        have h2 := ih (by wr_omega); wr_omega
    exact le_trans (hle K (le_refl _)) hstart_cV_le
  have hcV_w : ∀ c < K, (C.cV c).length < 2 ^ w := fun c hc => by
    have h1 := start_mono C.cV (show c + 1 ≤ K by wr_omega); rw [start_succ] at h1; wr_omega
  have hcT_w : ∀ c < K, (C.cT c).length < 2 ^ w := fun c hc => by
    have := cliqueData_cT_len_lt C hc; have := hcV_w c hc; wr_omega
  have hsV_w : ∀ c < K, start C.cV c + (C.cV c).length < 2 ^ w := fun c hc => by
    have h1 := start_mono C.cV (show c + 1 ≤ K by wr_omega); rw [start_succ] at h1; wr_omega
  have hsT_w : ∀ c < K, start C.cT c + (C.cT c).length < 2 ^ w := fun c hc => by
    have h1 := start_mono C.cT (show c + 1 ≤ K by wr_omega); rw [start_succ] at h1; wr_omega
  sep_step -- tblPos := 0
  sep_step -- outPos := 0
  sep_for (fun idx (st : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    let headArr := st.1; let outArr := st.2.1; let omArr := st.2.2.1
    let tblPosC := st.2.2.2.1; let outPosC := st.2.2.2.2.1; let x0 := st.2.2.2.2.2
    ⟨[K, rows.length, tblA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, headA, outA, outMeta,
      tblPosC, outPosC, idx, x0],
     emitAllInv C inp.out0 idx tblPosC outPosC headArr outArr omArr,
     (rows.length - idx) * (130 * oneRowOutCap k δ G.n + 520 * K + 65 * K * K + 600) + 40,
     [Assn.list tblA (rowTable k δ),
      Assn.list cVOffA (offsets K C.cV),
      Assn.list cVBufA (targets K C.cV ++ inp.cVTail),
      Assn.list cTOffA (offsets K C.cT),
      Assn.list cTBufA (targets K C.cT ++ inp.cTTail),
      Assn.list joinMatA C.joinMat,
      Assn.list headA headArr,
      Assn.list outA outArr,
      Assn.list outMeta omArr]⟩) with ⟨headArr, outArr, omArr, tblPosC, outPosC, t_x⟩
  · dsimp only
    rcases hinv with ⟨_, htblC, houtC, hhead_len, hom_len, houtArr⟩
    wr_set spec := rows[idx]'hhi
    wr_set prefOut := ((rows.take idx).map fun s => emitRowWords C.cV C.cT C.joinMat s).flatten
    have hdrop_row := rowTable_drop_at (k := k) (δ := δ) hhi
    have htbl_succ := rowTableOff_succ (k := k) (δ := δ) hhi
    have htbl_next_le : rowTableOff k δ (idx + 1) ≤ (rowTable k δ).length := rowTableOff_le_len
    have hdrop_ex : ∃ tblTail, (rowTable k δ).drop tblPosC = spec.encodeFlat ++ tblTail :=
      ⟨_, by rw [htblC]; exact hdrop_row⟩
    have htbl_le : tblPosC + spec.encodeFlat.length ≤ (rowTable k δ).length := by
      have h1 : ((allCanonicalRowSpecs k δ)[idx]'hhi).encodeFlat.length = spec.encodeFlat.length := rfl
      wr_omega
    have hpref_next_le : prefOut.length + (emitRowWords C.cV C.cT C.joinMat spec).length ≤ allOut.length := by
      have hsub : (rows.take (idx + 1)).Sublist rows := List.take_sublist _ _
      have h1 := ((hsub.map fun s => emitRowWords C.cV C.cT C.joinMat s).flatten).length_le
      rw [List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton, List.length_append] at h1
      exact h1
    have houtArr_len : outArr.length = inp.out0.length := by
      rw [houtArr, List.length_append, List.length_drop]; wr_omega
    have hout_le : outPosC + (emitRowWords C.cV C.cT C.joinMat spec).length ≤ outArr.length := by wr_omega
    have hjm_len : C.joinMat.length = K * K := C.joinMat_len
    have hspec_v_w : ∀ u < spec.rN, ((spec.constituents.getD u []).flatMap C.cV).length < 2 ^ w := by
      intro u hu
      have hmem : spec.constituents.getD u [] ∈ spec.constituents := by
        rw [List.getD_eq_getElem _ _ (by rw [spec.constituents_len]; exact hu)]; exact List.getElem_mem _
      have hle := cliqueData_sum_cV_le C (spec.constituents_nd _ hmem) (spec.constituents_lt _ hmem)
      wr_omega
    have hspec_t_w : ∀ u < spec.rN,
        ((spec.constituents.getD u []).flatMap C.cT).length + ((spec.constituents.getD u []).length - 1) < 2 ^ w := by
      intro u hu
      have hmem : spec.constituents.getD u [] ∈ spec.constituents := by
        rw [List.getD_eq_getElem _ _ (by rw [spec.constituents_len]; exact hu)]; exact List.getElem_mem _
      have hsum_eq : ∀ l : List ℕ, (∀ c ∈ l, c < K) →
          (l.flatMap C.cT).length + l.length = (l.flatMap C.cV).length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro hl
          have ha := cliqueData_cT_len_lt C (hl a (List.mem_cons_self ..))
          have ht := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
          simp only [List.flatMap_cons, List.length_append, List.length_cons]; wr_omega
      have h1 := hsum_eq _ (spec.constituents_lt _ hmem)
      have h2 := cliqueData_sum_cV_le C (spec.constituents_nd _ hmem) (spec.constituents_lt _ hmem)
      wr_omega
    sep_step from (⟨rowTable k δ, tblPosC, spec, C.cV, C.cT, C.joinMat,
      inp.cVTail, inp.cTTail, headArr, outArr, outPosC, omArr⟩ : EmitOneInput k δ)
    sep_step -- tblPos := mem[outMeta]
    sep_step -- outPos := mem[outMeta + 1]
    · unfold gfEmitOneRowCost gfEmitRowVertsCost gfEmitRowTreesCost gfEmitRowJEdgesCost
      have hv_le := emitRowVerts_enc_len_le C spec
      have ht_le := emitRowTrees_enc_len_le C spec
      have he_le := rowSpec_rEdges_length_le spec
      have hrow_le := emitRowWords_len_le C spec
      have h1 : (encLists (emitRowVerts C.cV spec)).length + (encLists (emitRowTrees C.cT C.joinMat spec)).length ≤
          oneRowOutCap k δ G.n := by
        have hre : (emitRowWords C.cV C.cT C.joinMat spec).length =
            (encLists (emitRowVerts C.cV spec)).length +
            (encLists (emitRowTrees C.cT C.joinMat spec)).length +
            (encList (emitRowJEdges C.joinMat spec)).length := by
          simp [emitRowWords]; wr_omega
        wr_omega
      have h1_z : ((encLists (emitRowVerts C.cV spec)).length : ℤ) +
          ((encLists (emitRowTrees C.cT C.joinMat spec)).length : ℤ) ≤ (oneRowOutCap k δ G.n : ℤ) := by
        exact_mod_cast h1
      have he_z : (spec.rEdges.length : ℤ) ≤ (K : ℤ) * (K : ℤ) := by exact_mod_cast he_le
      have hdiff :
          ((rows.length : ℤ) - (idx : ℤ)) * (130 * (oneRowOutCap k δ G.n : ℤ) + 520 * (K : ℤ) + 65 * (K : ℤ) * (K : ℤ) + 600) -
          ((rows.length : ℤ) - ((idx : ℤ) + 1)) * (130 * (oneRowOutCap k δ G.n : ℤ) + 520 * (K : ℤ) + 65 * (K : ℤ) * (K : ℤ) + 600) =
          130 * (oneRowOutCap k δ G.n : ℤ) + 520 * (K : ℤ) + 65 * (K : ℤ) * (K : ℤ) + 600 := by ring
      have hK_z : (K : ℤ) = (k : ℤ) + (δ : ℤ) := by dsimp only [K]; push_cast; rfl
      push_cast; wr_linarith
    · unfold emitAllInv
      have hrows_len : rows.length = (allCanonicalRowSpecs k δ).length := rfl
      have hpref_next : (((allCanonicalRowSpecs k δ).take (idx + 1)).map fun s => emitRowWords C.cV C.cT C.joinMat s).flatten =
          prefOut ++ emitRowWords C.cV C.cT C.joinMat spec := by
        change ((rows.take (idx + 1)).map fun s => emitRowWords C.cV C.cT C.joinMat s).flatten = _
        rw [List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton,
          List.flatten_append, List.flatten_singleton]
      have htp_eq : tblPos = rowTableOff k δ (idx + 1) := by
        have h1 : tblPos = tblPosC + spec.encodeFlat.length := by simpa using htblPos
        rw [h1, htblC, htbl_succ]
      refine ⟨by wr_omega, htp_eq, ?_, by assumption, rfl, ?_⟩
      · rw [hpref_next]; simp [houtC]
      · rw [hpref_next, houtArr, houtC, List.take_append_of_le_length (le_refl _), List.take_length,
          List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
          Nat.add_sub_cancel_left, List.drop_drop, Nat.add_comm, List.append_assoc]
  · rcases hinv with ⟨_, _, houtC, hhead_len, hom_len, houtArr⟩
    rw [List.take_length] at houtC houtArr
    change outPosC = allOut.length at houtC
    change outArr = allOut ++ inp.out0.drop outPosC at houtArr
    have hout_w_lt : outPosC < 2 ^ w := by wr_omega
    rw [houtC] at houtArr
    sep_apply (congrArg (Assn.list outA) houtArr)
    refine SE.ret (EvalsTo.reg 12) (by rfl : (((Expr.reg 12).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    sep_exists tblA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, headA, outA, outMeta, headArr, omArr, allOut
    · exact houtC
    · intro hcard; exact isGenericFolioOutput_of_cliqueData C hcard
  · unfold gfEmitAllRowsCost; dsimp only [rows, K]
    simp only [Nat.sub_zero]; push_cast; wr_nlinarith
  · unfold emitAllInv
    refine ⟨Nat.zero_le _, by simp [rowTableOff], by simp, hhead0, hom0, by simp⟩

end

end MinorDecomp
