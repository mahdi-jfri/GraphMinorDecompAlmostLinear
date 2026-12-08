module

public import MinorDecomp.Folio.GenericFolioEmitTrees
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3c-1 of `[KPS, Lemma 8.1]`: single-row emission (`gfEmitOneRow`)

Verifies `gfEmitOneRow_meets`, the straight-line 3-call body factored out of `gfEmitAllRows`
so that `gfEmitAllRows_meets` in `GenericFolioEmit.lean` is a 1-call `for` loop.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Helper bundle of untouched buffer inputs for `gfEmitAllRowsSpec`. -/
structure EmitAllBuffers where
  cVTail : List ℕ
  cTTail : List ℕ
  head0 : List ℕ
  out0 : List ℕ
  om0 : List ℕ

/-- Bundled input for `gfEmitAllRowsSpec`, carrying `C : CliqueData G X k δ` explicitly so callers
do not leave `C` as an existential metavariable during `sep_step`. -/
structure EmitAllInput (k δ : ℕ) where
  G : Graph
  X : Finset ℕ
  C : CliqueData G X k δ
  buf : EmitAllBuffers

/-- Bundled input for `gfEmitOneRowSpec` (parameterized by an arbitrary `tbl` and `spec`, with no
dependency on `allCanonicalRowSpecs` or `rowTable`). -/
structure EmitOneInput (k δ : ℕ) where
  tbl : List ℕ
  tblPos : ℕ
  spec : RowSpec k δ
  cV : ℕ → List ℕ
  cT : ℕ → List ℕ
  joinMat : List ℕ
  cVTail : List ℕ
  cTTail : List ℕ
  headArr : List ℕ
  outArr : List ℕ
  outPos : ℕ
  omArr : List ℕ

/-- Specification of `gfEmitOneRow`: emits `emitRowWords cV cT joinMat spec` at `outArr[outPos ..]`
and writes `(tblPos + spec.encodeFlat.length, outPos + (emitRowWords cV cT joinMat spec).length)`
to `outMeta`. -/
def gfEmitOneRowSpec (w k δ : ℕ) : Spec (EmitOneInput k δ) where
  pre := fun inp args =>
    let K := k + δ
    let em := emitRowWords inp.cV inp.cT inp.joinMat inp.spec
    ⨆ (tblA : ℕ) (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ)
      (joinMatA : ℕ) (headA : ℕ) (outA : ℕ) (outMeta : ℕ),
    ⌜args = [K, tblA, inp.tblPos, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, headA, outA, inp.outPos, outMeta] ∧
      (∃ tblTail, inp.tbl.drop inp.tblPos = inp.spec.encodeFlat ++ tblTail) ∧
      inp.tblPos + inp.spec.encodeFlat.length ≤ inp.tbl.length ∧
      inp.outPos + em.length ≤ inp.outArr.length ∧
      inp.headArr.length = K ∧ inp.omArr.length = 2 ∧
      inp.joinMat.length = K * K ∧
      (∀ u < inp.spec.rN, ((inp.spec.constituents.getD u []).flatMap inp.cV).length < 2 ^ w) ∧
      (∀ u < inp.spec.rN,
        ((inp.spec.constituents.getD u []).flatMap inp.cT).length +
          ((inp.spec.constituents.getD u []).length - 1) < 2 ^ w) ∧
      (∀ c < K, (inp.cV c).length < 2 ^ w) ∧
      (∀ c < K, (inp.cT c).length < 2 ^ w) ∧
      (∀ c < K, start inp.cV c + (inp.cV c).length < 2 ^ w) ∧
      (∀ c < K, start inp.cT c + (inp.cT c).length < 2 ^ w) ∧
      inp.tbl.length < 2 ^ w ∧ inp.outArr.length < 2 ^ w ∧
      K * K < 2 ^ w ∧ joinMatA + K * K < 2 ^ w ∧ outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tblA inp.tbl *
      Assn.list cVOffA (offsets K inp.cV) *
      Assn.list cVBufA (targets K inp.cV ++ inp.cVTail) *
      Assn.list cTOffA (offsets K inp.cT) *
      Assn.list cTBufA (targets K inp.cT ++ inp.cTTail) *
      Assn.list joinMatA inp.joinMat *
      Assn.list headA inp.headArr *
      Assn.list outA inp.outArr *
      Assn.list outMeta inp.omArr
  post := fun inp args r =>
    let K := k + δ
    let em := emitRowWords inp.cV inp.cT inp.joinMat inp.spec
    ⨆ (tblA : ℕ) (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ)
      (joinMatA : ℕ) (headA : ℕ) (outA : ℕ) (outMeta : ℕ) (head1 : List ℕ),
    ⌜args = [K, tblA, inp.tblPos, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, headA, outA, inp.outPos, outMeta] ∧
      r = 0 ∧ head1.length = K⌝ *
      Assn.list tblA inp.tbl *
      Assn.list cVOffA (offsets K inp.cV) *
      Assn.list cVBufA (targets K inp.cV ++ inp.cVTail) *
      Assn.list cTOffA (offsets K inp.cT) *
      Assn.list cTBufA (targets K inp.cT ++ inp.cTTail) *
      Assn.list joinMatA inp.joinMat *
      Assn.list headA head1 *
      Assn.list outA (inp.outArr.take inp.outPos ++ em ++ inp.outArr.drop (inp.outPos + em.length)) *
      Assn.list outMeta [inp.tblPos + inp.spec.encodeFlat.length, inp.outPos + em.length]

/-- Exact step cost of `gfEmitOneRow` in terms of the emitted lengths and `spec`. -/
def gfEmitOneRowCost (k δ : ℕ) (inp : EmitOneInput k δ) : ℕ :=
  gfEmitRowVertsCost k δ inp.cV inp.spec +
  gfEmitRowTreesCost k δ inp.cT inp.joinMat inp.spec +
  gfEmitRowJEdgesCost inp.spec + 55

lemma encodeFlat_len_eq {k δ : ℕ} (spec : RowSpec k δ) :
    spec.encodeFlat.length = (encLists spec.constituents).length + 1 + 2 * spec.rEdges.length := by
  have hflat_len : ∀ es : List (ℕ × ℕ), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
    intro es; induction es with
    | nil => simp
    | cons a t ih => simp [ih]; wr_omega
  simp only [RowSpec.encodeFlat, List.length_append, List.length_cons, hflat_len]
  wr_omega

private lemma list_splice_twice {α : Type*} (l a b : List α) (p : ℕ)
    (hp : p + a.length + b.length ≤ l.length) :
    let l1 := l.take p ++ a ++ l.drop (p + a.length)
    l1.take (p + a.length) ++ b ++ l1.drop (p + a.length + b.length) =
      l.take p ++ (a ++ b) ++ l.drop (p + a.length + b.length) := by
  intro l1
  have hlen1 : (l.take p ++ a).length = p + a.length := by
    rw [List.length_append, List.length_take_of_le (by wr_omega)]
  have htake : l1.take (p + a.length) = l.take p ++ a := by
    dsimp only [l1]
    rw [← hlen1, List.take_append_of_le_length (le_refl _), List.take_length]
  have hdrop : l1.drop (p + a.length + b.length) = l.drop (p + a.length + b.length) := by
    dsimp only [l1]
    rw [List.drop_append, hlen1, List.drop_eq_nil_of_le (by rw [hlen1]; wr_omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_drop, Nat.add_comm]
  rw [htake, hdrop]; simp [List.append_assoc]

set_option maxHeartbeats 400000 in
theorem gfEmitOneRow_meets {w k δ : ℕ} {p : Program} {f emitVP emitTP emitJP : ℕ}
    (hp : p.procs[f]? = some (gfEmitOneRow emitVP emitTP emitJP))
    (heV : Meets w p emitVP ((gfEmitRowVertsSpec w k δ).withCost fun x _ =>
      gfEmitRowVertsCost k δ x.2.2.2.1 x.2.2.1))
    (heT : Meets w p emitTP ((gfEmitRowTreesSpec w k δ).withCost fun x _ =>
      gfEmitRowTreesCost k δ x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.1))
    (heJ : Meets w p emitJP ((gfEmitRowJEdgesSpec w k δ).withCost fun x _ =>
      gfEmitRowJEdgesCost x.2.2.1)) :
    Meets w p f ((gfEmitOneRowSpec w k δ).withCost fun x _ =>
      gfEmitOneRowCost k δ x) := by
  sep_enter inp with hdrop_ex htbl_le hout_le hhead_len hom_len hjm_len
    hspec_v_w hspec_t_w hcV_w hcT_w hsV_w hsT_w htbl_w hout_w hKK_w hjm_fit houtMeta_w hw1
  wr_set K := k + δ
  wr_set emV := encLists (emitRowVerts inp.cV inp.spec)
  wr_set emT := encLists (emitRowTrees inp.cT inp.joinMat inp.spec)
  wr_set emJ := encList (emitRowJEdges inp.joinMat inp.spec)
  have hrow_eq : emitRowWords inp.cV inp.cT inp.joinMat inp.spec = emV ++ emT ++ emJ := rfl
  have hrow_len : (emitRowWords inp.cV inp.cT inp.joinMat inp.spec).length = emV.length + emT.length + emJ.length := by
    simp [hrow_eq]; wr_omega
  have hemJ_len : emJ.length = 1 + inp.spec.rEdges.length := by simp [emJ, encList, emitRowJEdges]; wr_omega
  have hflat_len := encodeFlat_len_eq inp.spec
  rcases hdrop_ex with ⟨tblTail, hdrop_row⟩
  have hdrop_const_ex : ∃ t, inp.tbl.drop inp.tblPos = encLists inp.spec.constituents ++ t := by
    refine ⟨(inp.spec.rEdges.length :: inp.spec.rEdges.flatMap fun e => [e.1, e.2]) ++ tblTail, ?_⟩
    rw [hdrop_row, RowSpec.encodeFlat, List.append_assoc]
  have hdrop_edges_ex : ∃ t, inp.tbl.drop (inp.tblPos + (encLists inp.spec.constituents).length) =
      (inp.spec.rEdges.length :: inp.spec.rEdges.flatMap fun e => [e.1, e.2]) ++ t := by
    refine ⟨tblTail, ?_⟩
    rw [list_drop_add, hdrop_row, RowSpec.encodeFlat, List.append_assoc,
      List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]
  have htbl_c : inp.tblPos + (encLists inp.spec.constituents).length ≤ inp.tbl.length := by wr_omega
  have htbl_j : inp.tblPos + (encLists inp.spec.constituents).length + 1 + 2 * inp.spec.rEdges.length ≤ inp.tbl.length := by wr_omega
  have hout_v : inp.outPos + (encLists (emitRowVerts inp.cV inp.spec)).length ≤ inp.outArr.length := by
    change inp.outPos + emV.length ≤ inp.outArr.length; wr_omega
  generalize hPost : (fun (o : Outcome) (_ : Regs) =>
      ((gfEmitOneRowSpec w k δ).withCost fun x _ => gfEmitOneRowCost k δ x).post inp
        [K, tblA, inp.tblPos, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, headA, outA, inp.outPos, outMeta] o.value) = postFn
  -- Step 1: `emitVP`
  sep_step from (inp.tbl, inp.tblPos, inp.spec, inp.cV, inp.cVTail, inp.outArr, inp.outPos, inp.headArr, inp.omArr)
  clear heV
  sep_step with houtPos_r -- outPos := mem[outMeta + 1]
  -- simplify loaded outPos
  have houtPos_eq : outPos = inp.outPos + emV.length := by
    simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using houtPos_r
  obtain ⟨outArr1, houtArr1_def⟩ :
      ∃ b, inp.outArr.take inp.outPos ++ emV ++ inp.outArr.drop (inp.outPos + emV.length) = b := ⟨_, rfl⟩
  sep_apply (congrArg (Assn.list outA) houtArr1_def)
  have houtArr1_len : outArr1.length = inp.outArr.length := by
    rw [← houtArr1_def, List.length_append, List.length_append, List.length_take_of_le (by wr_omega), List.length_drop]; wr_omega
  -- Step 2: `emitTP`
  have hout_t : inp.outPos + emV.length + (encLists (emitRowTrees inp.cT inp.joinMat inp.spec)).length ≤ outArr1.length := by
    change inp.outPos + emV.length + emT.length ≤ outArr1.length; wr_omega
  sep_step from (inp.tbl, inp.tblPos, inp.spec, inp.cT, inp.cTTail, inp.joinMat, outArr1, inp.outPos + emV.length,
    [inp.tblPos + (encLists inp.spec.constituents).length, inp.outPos + emV.length])
  clear heT
  sep_step -- tblPos := mem[outMeta]
  sep_step with houtPos1_r -- outPos := mem[outMeta + 1]
  -- simplify loaded outPos_1
  have houtPos1_eq : outPos_1 = inp.outPos + emV.length + emT.length := by
    simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using houtPos1_r
  obtain ⟨outArr2, houtArr2_def⟩ :
      ∃ b, inp.outArr.take inp.outPos ++ (emV ++ emT) ++ inp.outArr.drop (inp.outPos + emV.length + emT.length) = b := ⟨_, rfl⟩
  have houtArr2_from :
      outArr1.take (inp.outPos + emV.length) ++ emT ++ outArr1.drop (inp.outPos + emV.length + emT.length) = outArr2 := by
    rw [← houtArr2_def, ← houtArr1_def]
    exact list_splice_twice inp.outArr emV emT inp.outPos (by wr_omega)
  sep_apply (congrArg (Assn.list outA) houtArr2_from)
  have houtArr2_len : outArr2.length = inp.outArr.length := by
    rw [← houtArr2_def, List.length_append, List.length_append, List.length_append,
      List.length_take_of_le (by wr_omega), List.length_drop]; wr_omega
  -- Step 3: `emitJP`
  have hout_j : inp.outPos + emV.length + emT.length + 1 + inp.spec.rEdges.length ≤ outArr2.length := by wr_omega
  sep_step from (inp.tbl, inp.tblPos + (encLists inp.spec.constituents).length, inp.spec,
    inp.headArr.drop inp.spec.rN, inp.joinMat, outArr2, inp.outPos + emV.length + emT.length,
    [inp.tblPos + (encLists inp.spec.constituents).length, inp.outPos + emV.length + emT.length])
  clear heJ
  -- Match postcondition
  have houtArr3_eq :
      outArr2.take (inp.outPos + emV.length + emT.length) ++ emJ ++
        outArr2.drop (inp.outPos + emV.length + emT.length + emJ.length) =
      inp.outArr.take inp.outPos ++ emitRowWords inp.cV inp.cT inp.joinMat inp.spec ++
        inp.outArr.drop (inp.outPos + (emitRowWords inp.cV inp.cT inp.joinMat inp.spec).length) := by
    have hsp := list_splice_twice inp.outArr (emV ++ emT) emJ inp.outPos (by simp; wr_omega)
    rw [List.length_append, ← Nat.add_assoc] at hsp
    rw [houtArr2_def] at hsp
    rw [hrow_len, hrow_eq, ← List.append_assoc]
    simpa [List.append_assoc, Nat.add_assoc] using hsp
  have hom_eq :
      [inp.tblPos + (encLists inp.spec.constituents).length + 1 + 2 * inp.spec.rEdges.length,
       inp.outPos + emV.length + emT.length + emJ.length] =
      [inp.tblPos + inp.spec.encodeFlat.length,
       inp.outPos + (emitRowWords inp.cV inp.cT inp.joinMat inp.spec).length] := by
    rw [hflat_len, hrow_len]; simp; exact ⟨by wr_omega, by wr_omega⟩
  sep_apply (congrArg (Assn.list outA) houtArr3_eq)
  sep_apply (congrArg (Assn.list outMeta) hom_eq)
  refine SE.ret (EvalsTo.const (by wr_omega)) (by rfl : (((Expr.const 0).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
  rw [← hPost]
  unfold gfEmitOneRowSpec; dsimp only [Spec.withCost]
  sep_exists tblA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, headA, outA, outMeta,
    inp.spec.constituents.map (fun cs => cs.headD 0) ++ inp.headArr.drop inp.spec.rN
  · unfold gfEmitOneRowCost; push_cast; wr_omega
  · simp only [List.length_append, List.length_map, inp.spec.constituents_len, List.length_drop, hhead_len]
    have := inp.spec.rN_le; wr_omega

end

end MinorDecomp
