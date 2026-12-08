module

public import MinorDecomp.Folio.RocTableOpsLiftPhase2
import MinorDecomp.Wram.FastArithHook

/-!
# Entry 2 (`liftBagStep`) top-level Word-RAM driver, verification, and module

This file defines:
1. `rocLiftBagCoreProg` (core driver receiving unpacked descriptor fields) and
   `rocLiftBagStepProg` (reads the 13-word bag descriptor and calls `rocLiftBagCoreProg`);
2. `rocLiftBagCore_meets` and `rocLiftBagStep_meets` against `liftBagStepSpec w rocLiftBagConst`;
3. `rocLiftBagStepMod : Module String` bundling `rocLiftBagStep` and all its `roc_*` helpers.
-/

public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Space and Time Budget Lemmas -/

private lemma free_split_main (hp tblLen lkScrSz p1ScrSz p2ScrSz jM outCap remSp r : ℕ) :
    Assn.free hp (2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 2 * jM + 2 * jM + outCap + remSp + r) ≤
      (hp ↦ 0) * (hp + 1 ↦ 0) *
      Assn.block (hp + 2) tblLen *
      Assn.block (hp + 2 + tblLen) lkScrSz *
      Assn.free (hp + 2 + tblLen + lkScrSz) p1ScrSz *
      Assn.block (hp + 2 + tblLen + lkScrSz + p1ScrSz) p2ScrSz *
      Assn.block (hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz) (2 * jM) *
      Assn.block (hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 2 * jM) (2 * jM) *
      Assn.free (hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM) outCap *
      Assn.free (hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM + outCap) r *
      Assn.gc := by
  have h1 : 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 2 * jM + 2 * jM + outCap + remSp + r =
      1 + (1 + (tblLen + (lkScrSz + (p1ScrSz + (p2ScrSz + (2 * jM + (2 * jM + (outCap + (r + remSp))))))))) := by
    wr_omega
  rw [h1]
  rw [roc_free_split_eq (b := hp + 1) (by wr_omega),
      roc_free_split_eq (b := hp + 2) (by wr_omega),
      roc_free_split_eq (b := hp + 2 + tblLen) (by wr_omega),
      roc_free_split_eq (b := hp + 2 + tblLen + lkScrSz) (by wr_omega),
      roc_free_split_eq (b := hp + 2 + tblLen + lkScrSz + p1ScrSz) (by wr_omega),
      roc_free_split_eq (b := hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz) (by wr_omega),
      roc_free_split_eq (b := hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 2 * jM) (by wr_omega),
      roc_free_split_eq (b := hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM) (by wr_omega),
      roc_free_split_eq (b := hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM + outCap) (by wr_omega),
      roc_free_split_eq (b := hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM + outCap + r) (by wr_omega)]
  have hb : ∀ a n, Assn.free a n ≤ Assn.block a n := fun a n => Assn.list_le_block List.length_replicate
  have h1c : ∀ a, Assn.free a 1 = (a ↦ 0) := fun a => by simp [Assn.free, Assn.list]
  simp only [h1c, ← mul_assoc]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl le_rfl) (hb _ _)) (hb _ _))
    le_rfl) (hb _ _)) (hb _ _)) (hb _ _)) le_rfl) le_rfl) (roc_free_le_gc _ _)

private lemma rocLiftBag_space_le_bud {a d' eMax jN jM bLen oeLen tblLen deg rN reqLen : ℕ}
    (hb : bLen ≤ jN) (hoe : oeLen ≤ jM) (hrN : rN ≤ a + d') :
    let lkScrSz := tableLookupScratch a rN
    let p1ScrSz := rocPhase1ScrSize jN jM deg
    let p2ScrSz := rocPhase2ScrSize eMax
    let oneTaskCap := rocOneTaskCap eMax
    let outCap := (1 + 2 * bLen) + (1 + 2 * oeLen) + (1 + 2 * oeLen) + 1 + deg * oneTaskCap
    2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 2 * jM + 2 * jM + outCap ≤
      rocLiftBagConst (a, d', eMax) * (jN + jM + tblLen + deg + reqLen + 1) := by
  intro lkScrSz p1ScrSz p2ScrSz oneTaskCap outCap
  wr_set sz := jN + jM + tblLen + deg + reqLen + 1
  have hlk : lkScrSz ≤ tableLookupScratch a (a + d') := by
    unfold lkScrSz tableLookupScratch rowIsoScratch
    have := Nat.mul_le_mul hrN hrN; wr_omega
  have hC : 25 + oneTaskCap + tableLookupScratch a (a + d') + p2ScrSz ≤ rocLiftBagConst (a, d', eMax) :=
    rocLiftBagConst_ge_sp a d' eMax
  dsimp only [outCap]
  wr_set S_lk := tableLookupScratch a (a + d')
  wr_set S_p2 := p2ScrSz
  wr_set S_ot := oneTaskCap
  clear_value S_lk S_p2 S_ot
  have h1 : 2 + tblLen + lkScrSz + p1ScrSz + S_p2 + 2 * jM + 2 * jM +
      ((1 + 2 * bLen) + (1 + 2 * oeLen) + (1 + 2 * oeLen) + 1 + deg * S_ot) ≤
      25 * (jN + jM + tblLen + deg + 1) + deg * S_ot + S_lk + S_p2 := by
    unfold p1ScrSz rocPhase1ScrSize; wr_omega
  have h2 : 25 * (jN + jM + tblLen + deg + 1) + deg * S_ot + S_lk + S_p2 ≤
      (25 + S_ot + S_lk + S_p2) * sz := by
    have hm1 : 25 * (jN + jM + tblLen + deg + 1) ≤ 25 * sz := Nat.mul_le_mul_left 25 (by wr_omega)
    have hm2 : deg * S_ot ≤ S_ot * sz := by
      rw [Nat.mul_comm deg S_ot]; exact Nat.mul_le_mul_left S_ot (by wr_omega)
    have hm3 : S_lk ≤ S_lk * sz := Nat.le_mul_of_pos_right _ (by wr_omega)
    have hm4 : S_p2 ≤ S_p2 * sz := Nat.le_mul_of_pos_right _ (by wr_omega)
    have hdist : (25 + S_ot + S_lk + S_p2) * sz = 25 * sz + S_ot * sz + S_lk * sz + S_p2 * sz := by ring
    wr_omega
  exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_right sz hC))

private lemma rocLiftBag_time_le_bud {a d' eMax jN jM tblLen deg reqLen wLen usedLen trSum jnSum rLabLen : ℕ}
    {R : ConcreteRow} {entries : List (ConcreteRow × RowWitness)}
    (htbl_eq : tblLen = (encodeFolioTable entries).length)
    (hRn : R.graph.n ≤ a + d') (hRm : R.graph.m ≤ (a + d') * (a + d'))
    (hLab : rLabLen = R.graph.n)
    (hlen : entries.length ≤ rocRowCountBound a d')
    (hent : ∀ e ∈ entries, e.1.graph.n ≤ a + d' ∧ e.1.graph.m ≤ (a + d') * (a + d'))
    (hwLen : wLen ≤ tblLen) (hused : usedLen ≤ deg) (htr : trSum ≤ jM) (hjn : jnSum ≤ jM) :
    rocMeasureFolioTblCost entries + tableLookupCost a R entries +
    rmSkipEncListsCost rLabLen +
    rocLiftBagPhase1Cost jN jM deg wLen +
    rocLiftBagPhase2WrapCost eMax usedLen trSum jnSum + 600 ≤
      rocLiftBagConst (a, d', eMax) * (jN + jM + tblLen + deg + reqLen + 1) := by
  wr_set sz := jN + jM + tblLen + deg + reqLen + 1
  have h1 := rocBag_measureTblCost_le hlen (fun e he => (hent e he).1)
  have h2 := rocBag_tableLookupCost_le hRn hRm hlen hent
  rw [← htbl_eq] at h2
  have h3 : rmSkipEncListsCost rLabLen ≤ 35 * (a + d') + 60 := by
    unfold rmSkipEncListsCost; wr_omega
  have h4 : rocLiftBagPhase1Cost jN jM deg wLen ≤ 28 * jN + 298 * jM + 354 * deg + 245 * tblLen + 1400 := by
    unfold rocLiftBagPhase1Cost; wr_omega
  have h5 : rocLiftBagPhase2WrapCost eMax usedLen trSum jnSum ≤
      deg * rocChildPerBaseCost eMax + jM * rocChildPerTrCost + jM * rocChildPerJnCost eMax + 230 := by
    unfold rocLiftBagPhase2WrapCost rocEmitAllChildTasksCost
    have := Nat.mul_le_mul_right (rocChildPerBaseCost eMax) hused
    have := Nat.mul_le_mul_right rocChildPerTrCost htr
    have := Nat.mul_le_mul_right (rocChildPerJnCost eMax) hjn
    wr_omega
  wr_set A := rocRowCountBound a d' * (rocTableLookupBasePer a d' + 105 * (a + d') + 400)
  wr_set B := rocChildPerBaseCost eMax
  wr_set C0 := rocChildPerTrCost
  wr_set D := rocChildPerJnCost eMax
  wr_set E := 35 * (a + d') + 5000
  have hC : A + B + C0 + D + E ≤ rocLiftBagConst (a, d', eMax) := by
    unfold rocLiftBagConst A B C0 D E; dsimp only; wr_omega
  have hrc_mul : rocRowCountBound a d' * (rocTableLookupBasePer a d' + 50 * tblLen) +
      rocRowCountBound a d' * (105 * (a + d') + 340) ≤ A * (tblLen + 1) := by
    have heq : rocRowCountBound a d' * (rocTableLookupBasePer a d' + 50 * tblLen) +
        rocRowCountBound a d' * (105 * (a + d') + 340) =
        rocRowCountBound a d' * (rocTableLookupBasePer a d' + 105 * (a + d') + 340 + 50 * tblLen) := by ring
    rw [heq]
    have hle : rocTableLookupBasePer a d' + 105 * (a + d') + 340 + 50 * tblLen ≤
        (rocTableLookupBasePer a d' + 105 * (a + d') + 400) * (tblLen + 1) := by
      wr_set bp := rocTableLookupBasePer a d'
      clear_value bp
      have hd : (bp + 105 * (a + d') + 400) * (tblLen + 1) =
          (bp + 105 * (a + d') + 400) * tblLen + (bp + 105 * (a + d') + 400) := by ring
      have h50 : 50 * tblLen ≤ (bp + 105 * (a + d') + 400) * tblLen :=
        Nat.mul_le_mul_right tblLen (by wr_omega)
      wr_omega
    calc rocRowCountBound a d' * (rocTableLookupBasePer a d' + 105 * (a + d') + 340 + 50 * tblLen)
        ≤ rocRowCountBound a d' * ((rocTableLookupBasePer a d' + 105 * (a + d') + 400) * (tblLen + 1)) :=
          Nat.mul_le_mul_left _ hle
      _ = A * (tblLen + 1) := by dsimp only [A]; ring
  have h12 : rocMeasureFolioTblCost entries + tableLookupCost a R entries ≤ A * (tblLen + 1) + 280 := by
    have ha := Nat.add_le_add h1 h2
    have hsum : rocRowCountBound a d' * (105 * (a + d') + 340) + 80 +
        (rocRowCountBound a d' * (rocTableLookupBasePer a d' + 50 * tblLen) + 200) =
        (rocRowCountBound a d' * (rocTableLookupBasePer a d' + 50 * tblLen) +
          rocRowCountBound a d' * (105 * (a + d') + 340)) + 280 := by ring
    exact le_trans ha (by rw [hsum]; exact Nat.add_le_add_right hrc_mul 280)
  have h5' : rocLiftBagPhase2WrapCost eMax usedLen trSum jnSum ≤
      deg * B + jM * C0 + jM * D + 230 := h5
  have hE1 : 354 ≤ E := le_trans (by decide : 354 ≤ 5000) (Nat.le_add_left 5000 (35 * (a + d')))
  have hE2 : 35 * (a + d') + 2600 ≤ E := Nat.add_le_add_left (by decide : 2600 ≤ 5000) (35 * (a + d'))
  have hmulC := Nat.mul_le_mul_right sz hC
  -- Clear definitions and hypotheses mentioning `rocRowCountBound` / `rocLiftBagConst` so `omega` is instant
  clear h1 h2 h5 hrc_mul hC hlen hent hRn hRm hLab htbl_eq hwLen hused htr hjn
  clear_value A B C0 D E
  have hlin : A * (tblLen + 1) + deg * B + jM * C0 + jM * D +
      (28 * jN + 298 * jM + 354 * deg + 245 * tblLen + 35 * (a + d') + 2600) ≤
      (A + B + C0 + D + E) * sz := by
    clear hmulC h12 h3 h4 h5'
    have hmA : A * (tblLen + 1) ≤ A * sz := Nat.mul_le_mul_left A (by wr_omega)
    have hmB : deg * B ≤ B * sz := by rw [Nat.mul_comm deg B]; exact Nat.mul_le_mul_left B (by wr_omega)
    have hmC : jM * C0 ≤ C0 * sz := by rw [Nat.mul_comm jM C0]; exact Nat.mul_le_mul_left C0 (by wr_omega)
    have hmD : jM * D ≤ D * sz := by rw [Nat.mul_comm jM D]; exact Nat.mul_le_mul_left D (by wr_omega)
    have hmE : 28 * jN + 298 * jM + 354 * deg + 245 * tblLen + 35 * (a + d') + 2600 ≤ E * sz := by
      have h1' : E * (jN + jM + tblLen + deg + 1) ≤ E * sz := Nat.mul_le_mul_left E (by wr_omega)
      have h2' : E * (jN + jM + tblLen + deg + 1) = E * (jN + jM + tblLen + deg) + E := by ring
      have h3' : 354 * (jN + jM + tblLen + deg) ≤ E * (jN + jM + tblLen + deg) :=
        Nat.mul_le_mul_right _ hE1
      wr_omega
    have hdist : (A + B + C0 + D + E) * sz = A * sz + B * sz + C0 * sz + D * sz + E * sz := by ring
    rw [hdist]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hmA hmB) hmC) hmD) hmE
  have hfin : rocMeasureFolioTblCost entries + tableLookupCost a R entries +
      rmSkipEncListsCost rLabLen + rocLiftBagPhase1Cost jN jM deg wLen +
      rocLiftBagPhase2WrapCost eMax usedLen trSum jnSum + 600 ≤
      A * (tblLen + 1) + deg * B + jM * C0 + jM * D +
      (28 * jN + 298 * jM + 354 * deg + 245 * tblLen + 35 * (a + d') + 2600) := by
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h12 h3) h4) h5'
    have hsum' := Nat.add_le_add_right hsum 600
    have hrhs : A * (tblLen + 1) + 280 + (35 * (a + d') + 60) +
        (28 * jN + 298 * jM + 354 * deg + 245 * tblLen + 1400) +
        (deg * B + jM * C0 + jM * D + 230) + 600 ≤
        A * (tblLen + 1) + deg * B + jM * C0 + jM * D +
        (28 * jN + 298 * jM + 354 * deg + 245 * tblLen + 35 * (a + d') + 2600) := by
      clear h12 h3 h4 h5' hmulC hlin hsum hsum'
      wr_omega
    exact le_trans hsum' hrhs
  exact le_trans hfin (le_trans hlin hmulC)

/-! ## Section 2: Core Driver `rocLiftBagCoreProg` (Unpacked Descriptor Fields) -/

wram_def rocLiftBagCoreProg (skipEncP measureTblP lookupP phase1P phase2P : ℕ)
    (d', eMax, numBr, numJn, bLen, bPtr, oeLen, oePtr, a, deg,
     scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tblPtr, reqPtr, hp) {
  jN := mem[jPtr]
  jM := mem[jPtr + 1]
  rN := mem[reqPtr]
  rM := mem[reqPtr + 1]
  brIdsPtr := skipEncP(reqPtr + 2 + rM + rM)
  brIdsData := brIdsPtr + 1
  jnIdsData := brIdsData + rN + 1
  tblEnd := measureTblP(tblPtr)
  tblLen := tblEnd - tblPtr
  wJBuf := hp + 2
  lkScr := wJBuf + tblLen
  lkScrSz := 2 * (rN * rN) + 2 * a + 3 * rN
  scrBase := lkScr + lkScrSz
  p1ScrSz := 2 * jN + 9 * jM + 4 * deg + 5
  p2Scr := scrBase + p1ScrSz
  p2ScrSz := 2 * (eMax * eMax) + 5 * eMax
  trLocPtr := p2Scr + p2ScrSz
  jnLocPtr := trLocPtr + 2 * jM
  outPtr := jnLocPtr + 2 * jM
  oneTaskCap := 3 * (eMax * eMax) + 5 * eMax + 6
  outCap := 4 + 2 * bLen + 4 * oeLen + deg * oneTaskCap
  vEnd := outPtr + outCap
  wEnd := lookupP(a, reqPtr, tblPtr, wJBuf, lkScr)
  tasksHdr := phase1P(bLen, bPtr, oeLen, oePtr, deg, scOffPtr, basePtr, chGPtrArr,
    jN, jM, rN, numBr, numJn, brIdsData, jnIdsData, wJBuf, scrBase, outPtr)
  outEnd := phase2P(eMax, rN, numBr, deg, jN, jM, scOffPtr, scValPtr, basePtr, chGPtrArr,
    brIdsData, jnIdsData, scrBase, p2Scr, trLocPtr, jnLocPtr, tasksHdr)
  mem[hp] := outPtr
  mem[hp + 1] := outEnd - outPtr
  return vEnd
}

/-- Specification for `rocLiftBagCoreProg` (receiving unpacked bag-descriptor fields). -/
private def rocLiftBagCoreSpec (w : ℕ) : Spec LiftBagStepInput where
  pre := fun inp args =>
    let tblLen := (encodeFolioTable inp.V.tbl).length
    let bud := rocLiftBagConst (inp.V.S.length, inp.d', inp.eMax) *
      (inp.V.J.size + tblLen + inp.V.chSeps.length + inp.req.encode.length + 1)
    ⌜args = [inp.d', inp.eMax, inp.numBr, inp.numJn, inp.V.B.length, inp.bPtr,
        inp.V.ownedE.length, inp.oePtr, inp.V.S.length, inp.V.chSeps.length,
        inp.scOffPtr, inp.scValPtr, inp.basePtr, inp.chGPtrArr,
        inp.jPtr, inp.tblPtr, inp.reqPtr, inp.hp] ∧
      inp.G.IsValid ∧ inp.chGPtrs.length = inp.V.chGraphs.length ∧
      inp.req.IsValid inp.V.S.length inp.d' inp.numBr inp.numJn ∧
      (∃ hR : inp.req.row.IsValid inp.V.S.length,
        (inp.req.row.toRow (inp.V.S.map fun v => inp.V.B.idxOf v) inp.V.hS_ren_nd
          (by simpa using hR)).HasModel inp.V.J) ∧
      BagDescWordBounds w inp ∧
      inp.reqPtr + inp.req.encode.length < 2 ^ w ∧
      inp.hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list inp.bPtr inp.V.B *
    Assn.list inp.oePtr inp.V.ownedE *
    Assn.adj inp.scOffPtr inp.scValPtr inp.V.chSeps.length
      (fun i => (inp.V.chSeps.getD i []).map inp.V.B.idxOf) *
    Assn.list inp.basePtr inp.V.chBases *
    Assn.list inp.chGPtrArr inp.chGPtrs *
    ((List.range inp.V.chGraphs.length).map fun i =>
      Assn.list (inp.chGPtrs.getD i 0) (inp.V.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list inp.jPtr inp.V.J.encode *
    Assn.list inp.tblPtr (encodeFolioTable inp.V.tbl) *
    Assn.list inp.reqPtr inp.req.encode *
    Assn.free inp.hp (bud + inp.r) *
    $ ((bud - 100 : ℕ) : ℤ)
  post := fun inp args v => ⨆ (outPtr : ℕ) (out : BagLiftOut),
    let tblLen := (encodeFolioTable inp.V.tbl).length
    let bud := rocLiftBagConst (inp.V.S.length, inp.d', inp.eMax) *
      (inp.V.J.size + tblLen + inp.V.chSeps.length + inp.req.encode.length + 1)
    ⌜args = [inp.d', inp.eMax, inp.numBr, inp.numJn, inp.V.B.length, inp.bPtr,
        inp.V.ownedE.length, inp.oePtr, inp.V.S.length, inp.V.chSeps.length,
        inp.scOffPtr, inp.scValPtr, inp.basePtr, inp.chGPtrArr,
        inp.jPtr, inp.tblPtr, inp.reqPtr, inp.hp] ∧
      inp.hp + 2 ≤ outPtr ∧ outPtr + out.encode.length ≤ v ∧ v ≤ inp.hp + bud ∧
      IsBagLiftStep inp.V inp.req inp.numBr inp.numJn out⌝ *
    Assn.list inp.bPtr inp.V.B *
    Assn.list inp.oePtr inp.V.ownedE *
    Assn.adj inp.scOffPtr inp.scValPtr inp.V.chSeps.length
      (fun i => (inp.V.chSeps.getD i []).map inp.V.B.idxOf) *
    Assn.list inp.basePtr inp.V.chBases *
    Assn.list inp.chGPtrArr inp.chGPtrs *
    ((List.range inp.V.chGraphs.length).map fun i =>
      Assn.list (inp.chGPtrs.getD i 0) (inp.V.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list inp.jPtr inp.V.J.encode *
    Assn.list inp.tblPtr (encodeFolioTable inp.V.tbl) *
    Assn.list inp.reqPtr inp.req.encode *
    (inp.hp ↦ outPtr) * (inp.hp + 1 ↦ out.encode.length) *
    Assn.block (inp.hp + 2) (outPtr - (inp.hp + 2)) *
    Assn.list outPtr out.encode *
    Assn.block (outPtr + out.encode.length) (v - (outPtr + out.encode.length)) *
    Assn.free v inp.r

set_option maxHeartbeats 6000000 in
private theorem rocLiftBagCore_meets {w : ℕ} {prog : Program}
    {f skipEncP measureTblP lookupP phase1P phase2P : ℕ}
    (hp : prog.procs[f]? = some (rocLiftBagCoreProg skipEncP measureTblP lookupP phase1P phase2P))
    (hskip : Meets w prog skipEncP ((rmSkipEncListsSpec w).withCost fun ls _ => rmSkipEncListsCost ls.length))
    (hmeas : Meets w prog measureTblP ((rocMeasureFolioTblSpec w).withCost fun entries _ =>
      rocMeasureFolioTblCost entries))
    (hlk : Meets w prog lookupP ((tableLookupSpec w).withCost fun x _ =>
      tableLookupCost x.1 x.2.1 x.2.2.1))
    (hp1 : Meets w prog phase1P ((rocLiftBagPhase1Spec w).withCost fun x _ =>
      rocLiftBagPhase1Cost x.V.J.n x.V.J.m x.V.chSeps.length x.W_J.encode.length))
    (hp2 : Meets w prog phase2P ((rocLiftBagPhase2WrapSpec w).withCost fun x _ =>
      rocLiftBagPhase2WrapCost x.eMax x.usedList.length
        (start x.trFn x.V.chSeps.length) (start x.jnFn x.V.chSeps.length))) :
    Meets w prog f (rocLiftBagCoreSpec w) := by
  sep_enter inp with hG hchPtrLen hreqVal hhasMod hbdW hreqW hhpW
  refine roc_se_reg_lt fun hargsW => ?_
  have hnumBrW : inp.numBr < 2 ^ w := hargsW inp.numBr (by simp)
  have hnumJnW : inp.numJn < 2 ^ w := hargsW inp.numJn (by simp)
  let V := inp.V
  let a := V.S.length
  let d' := inp.d'
  let eMax := inp.eMax
  let K := a + d'
  let deg := V.chSeps.length
  let jN := V.J.n
  let jM := V.J.m
  let rN := inp.req.row.graph.n
  let rM := inp.req.row.graph.m
  let tblLen := (encodeFolioTable V.tbl).length
  let sz := V.J.size + tblLen + deg + inp.req.encode.length + 1
  wr_set C := rocLiftBagConst (inp.V.S.length, inp.d', inp.eMax) with hC_def
  wr_set bud := C * (inp.V.J.size + (encodeFolioTable inp.V.tbl).length + inp.V.chSeps.length + inp.req.encode.length + 1) with hbud_def
  obtain ⟨hbPtrW, hoePtrW, hsPtrW, hscOffW, hscValW, hbasePtrW, hchGPtrArrW, hchGW, hjPtrW, htblPtrW, hw1⟩ := hbdW
  refine roc_se_list_vals_lt (ptr := inp.bPtr) (xs := inp.V.B) (by simp) fun hBW => ?_
  refine roc_se_list_vals_lt (ptr := inp.oePtr) (xs := inp.V.ownedE) (by simp) fun hOEW => ?_
  obtain ⟨hR, hRdet, hbrLen, hjnLen, hbrIdsLe, hjnIdsLe⟩ := hreqVal
  have hbrIdsW : ∀ g ∈ inp.req.brIds, g < 2 ^ w := fun g hg => lt_of_le_of_lt (hbrIdsLe g hg) hnumBrW
  have hjnIdsW : ∀ g ∈ inp.req.jnIds, g < 2 ^ w := fun g hg => lt_of_le_of_lt (hjnIdsLe g hg) hnumJnW
  have hrN_le : rN ≤ K := inp.req.row.graph_n_le_of_detail hR hRdet
  have hrM_le : rM ≤ K * K := le_trans (rocBag_simple_m_le_sq hR.1) (Nat.mul_le_mul hrN_le hrN_le)
  have htbl_len_le : V.tbl.length ≤ rocRowCountBound a d' := by
    have := folioTable_length_le V.htbl; simpa [a] using this
  have htbl_ent : ∀ e ∈ V.tbl, e.1.IsValid a ∧
      e.1.graph.n ≤ K ∧ e.1.graph.m ≤ K * K ∧
      e.2.branches.length = e.1.graph.n ∧ e.2.branchTrees.length = e.1.graph.n ∧
      e.2.joinEdges.length = e.1.graph.m ∧ e.2.encode.length ≤ tblLen := fun e he => by
    obtain ⟨heR, heDet, heW⟩ := V.htbl.1 e he
    have heR' : e.1.IsValid a := by simpa [a] using heR
    have hen : e.1.graph.n ≤ K := e.1.graph_n_le_of_detail heR' heDet
    have hem : e.1.graph.m ≤ K * K := le_trans (rocBag_simple_m_le_sq heR'.1) (Nat.mul_le_mul hen hen)
    exact ⟨heR', hen, hem, heW.1, heW.2.1, heW.2.2.1, rocBag_witness_len_le_folioTable he⟩
  have hbLen_le : V.B.length ≤ jN := V.hJ_n
  have hoeLen_le : V.ownedE.length ≤ jM := by
    rw [show jM = V.J.m from rfl, rocBag_J_m_eq V]; unfold rocBagChEdgeOff; wr_omega
  have hJsize : V.J.size = jN + jM := rfl
  -- Bump space sizes and `vEnd ≤ inp.hp + bud`
  wr_set lkScrSz := tableLookupScratch a rN
  wr_set p1ScrSz := rocPhase1ScrSize jN jM deg
  wr_set p2ScrSz := rocPhase2ScrSize eMax
  wr_set oneTaskCap := rocOneTaskCap eMax
  wr_set outCap := (1 + 2 * V.B.length) + (1 + 2 * V.ownedE.length) + (1 + 2 * V.ownedE.length) + 1 + deg * oneTaskCap
  wr_set totSp := 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 2 * jM + 2 * jM + outCap
  have hlkScr_le : lkScrSz ≤ tableLookupScratch a K := by
    unfold lkScrSz tableLookupScratch rowIsoScratch
    have := Nat.mul_le_mul hrN_le hrN_le; wr_omega
  have hC_ge : 25 + oneTaskCap + tableLookupScratch a K + p2ScrSz ≤ C :=
    rocLiftBagConst_ge_sp a d' eMax
  have hC_5000 : 5000 ≤ C := rocLiftBagConst_ge_5000 a d' eMax
  have hC_le_bud : C ≤ bud := by
    calc C = C * 1 := (Nat.mul_one C).symm
      _ ≤ C * sz := Nat.mul_le_mul_left C (by dsimp only [sz]; wr_omega)
  have htotSp_le_bud : totSp ≤ bud :=
    rocLiftBag_space_le_bud hbLen_le hoeLen_le hrN_le
  have houtCap_le_bud_raw : True →
      inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM + outCap ≤
        inp.hp + rocLiftBagConst (inp.V.S.length, inp.d', inp.eMax) *
          (inp.V.J.size + (encodeFolioTable inp.V.tbl).length + inp.V.chSeps.length + inp.req.encode.length + 1) := fun _ => by
    rw [← hC_def, ← hbud_def]; dsimp only [totSp] at htotSp_le_bud; wr_omega
  have hhpW' : inp.hp + bud + inp.r < 2 ^ w := hhpW
  have hC_ltW : C < 2 ^ w := by wr_omega
  have hK2_ltC : K * K + 4 ≤ C := by
    have : 2 * (K * K) ≤ tableLookupScratch a K := by unfold tableLookupScratch rowIsoScratch; wr_omega
    wr_omega
  have htot_tm_fn : ∀ (wLen usedLen trSum jnSum : ℕ),
      wLen ≤ tblLen → usedLen ≤ deg → trSum ≤ jM → jnSum ≤ jM →
      rocMeasureFolioTblCost V.tbl + tableLookupCost a inp.req.row V.tbl +
      rmSkipEncListsCost inp.req.row.labels.length +
      rocLiftBagPhase1Cost jN jM deg wLen +
      rocLiftBagPhase2WrapCost eMax usedLen trSum jnSum + 600 ≤ bud :=
    fun wLen usedLen trSum jnSum hw hu ht hj =>
      rocLiftBag_time_le_bud rfl hrN_le hrM_le hR.2.1 htbl_len_le
        (fun e he => ⟨(htbl_ent e he).2.1, (htbl_ent e he).2.2.1⟩) hw hu ht hj
  have hrc_ltC : rocRowCountBound a d' + 4 ≤ C := rocLiftBagConst_ge_rc a d' eMax
  wr_set rcB := rocRowCountBound a d' with hrcB_def
  have htbl_len_le' : V.tbl.length ≤ rcB := htbl_len_le
  have hrc_ltC' : rcB + 4 ≤ C := hrc_ltC
  clear htbl_len_le hrc_ltC
  have heMax2_ltC : 2 * (eMax * eMax) + 4 ≤ C := by
    have : 3 * (eMax * eMax) + 5 * eMax + 6 = oneTaskCap := (rocOneTaskCap_eq eMax).symm
    wr_omega
  -- Linear identities exposing all local abbreviations to `omega` without unfolding exponentials
  have hK_le_K2 : K ≤ K * K := Nat.le_mul_self K
  have hK_def : K = a + d' := rfl
  have ha_def : a = inp.V.S.length := rfl
  have hdeg_def : deg = V.chSeps.length := rfl
  have hdeg_def2 : deg = inp.V.chSeps.length := rfl
  have hjN_def : jN = V.J.n := rfl
  have hjM_def : jM = V.J.m := rfl
  have heMax_def : eMax = inp.eMax := rfl
  have honeTask_eq : oneTaskCap = 3 * (inp.eMax * inp.eMax) + 5 * inp.eMax + 6 := rocOneTaskCap_eq inp.eMax
  have hp2Scr_eq : p2ScrSz = 2 * (inp.eMax * inp.eMax) + 5 * inp.eMax := by
    dsimp only [p2ScrSz, eMax]; rw [rocPhase2ScrSize_eq]; ring
  have hp2Scr_def : p2ScrSz = rocPhase2ScrSize eMax := rfl
  have hlkScr_def : lkScrSz = tableLookupScratch a rN := rfl
  have hlkScr_eq : lkScrSz = 2 * (rN * rN) + 2 * inp.V.S.length + 3 * rN := by
    unfold lkScrSz tableLookupScratch rowIsoScratch; dsimp only [a, V]; ring
  have hp1Scr_eq : p1ScrSz = 2 * jN + 9 * jM + 4 * deg + 5 := by
    unfold p1ScrSz rocPhase1ScrSize; ring
  have houtCap_eq : outCap = 4 + 2 * inp.V.B.length + 4 * inp.V.ownedE.length + inp.V.chSeps.length * oneTaskCap := by
    dsimp only [outCap, deg, V]; wr_omega
  have htotSp_eq : totSp = 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM + outCap := by
    dsimp only [totSp]; wr_omega
  -- Erase `rocLiftBagConst` / `rocRowCountBound` completely from context before any `sep_step` or `omega`
  clear_value C bud rcB
  clear hC_def hbud_def hrcB_def
  -- Split `V.J.encode` and `inp.req.encode` (keep `Assn.free inp.hp (bud + inp.r)` folded until `lookupP`)
  wr_set remSp := bud - totSp
  have hbud_sp : bud + inp.r = 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 2 * jM + 2 * jM + outCap + remSp + inp.r := by
    wr_omega
  have hreq_enc_len := liftReq_encode_len inp.req
  have hR_enc_len : inp.req.row.encode.length = 2 + 2 * rM + (encLists inp.req.row.labels).length := by
    show (inp.req.row.graph.encode ++ encLists inp.req.row.labels).length = _
    rw [List.length_append, graph_encode_len_main]
  have hj_enc_split : Assn.list inp.jPtr V.J.encode =
      (inp.jPtr ↦ jN) * (inp.jPtr + 1 ↦ jM) * Assn.list (inp.jPtr + 2) (V.J.edges.flatMap fun e => [e.1, e.2]) := by
    unfold Graph.encode encPairs; dsimp only [jN, jM, Graph.m]
    simp only [Assn.list_cons, mul_assoc]
  have hr_enc_split : Assn.list inp.reqPtr inp.req.row.graph.encode =
      (inp.reqPtr ↦ rN) * (inp.reqPtr + 1 ↦ rM) *
        Assn.list (inp.reqPtr + 2) (inp.req.row.graph.edges.flatMap fun e => [e.1, e.2]) := by
    unfold Graph.encode encPairs; dsimp only [rN, rM, Graph.m]
    simp only [Assn.list_cons, mul_assoc]
  have hreq_split : Assn.list inp.reqPtr inp.req.encode =
      Assn.list inp.reqPtr inp.req.row.graph.encode *
      Assn.list (inp.reqPtr + 2 + 2 * rM) (encLists inp.req.row.labels) *
      (inp.reqPtr + inp.req.row.encode.length ↦ inp.req.brIds.length) *
      Assn.list (inp.reqPtr + inp.req.row.encode.length + 1) inp.req.brIds *
      (inp.reqPtr + inp.req.row.encode.length + 1 + rN ↦ inp.req.jnIds.length) *
      Assn.list (inp.reqPtr + inp.req.row.encode.length + 1 + rN + 1) inp.req.jnIds := by
    show Assn.list inp.reqPtr (inp.req.row.encode ++ (inp.req.brIds.length :: inp.req.brIds) ++
      (inp.req.jnIds.length :: inp.req.jnIds)) = _
    rw [Assn.list_append, Assn.list_append, Assn.list, Assn.list]
    have h1 : Assn.list inp.reqPtr inp.req.row.encode =
        Assn.list inp.reqPtr inp.req.row.graph.encode *
        Assn.list (inp.reqPtr + 2 + 2 * rM) (encLists inp.req.row.labels) := by
      show Assn.list inp.reqPtr (inp.req.row.graph.encode ++ encLists inp.req.row.labels) = _
      rw [Assn.list_append, graph_encode_len_main, Nat.add_assoc]
    rw [h1, List.length_append, List.length_cons, hbrLen]
    have ha1 : inp.reqPtr + (inp.req.row.encode.length + (rN + 1)) = inp.reqPtr + inp.req.row.encode.length + 1 + rN := by wr_omega
    rw [ha1]; simp only [mul_assoc]
  have hreq_row_join : Assn.list inp.reqPtr inp.req.row.graph.encode *
      Assn.list (inp.reqPtr + 2 + 2 * rM) (encLists inp.req.row.labels) =
      Assn.list inp.reqPtr inp.req.row.encode := by
    show _ = Assn.list inp.reqPtr (inp.req.row.graph.encode ++ encLists inp.req.row.labels)
    rw [Assn.list_append, graph_encode_len_main, Nat.add_assoc]
  sep_apply hreq_split
  sep_apply hj_enc_split
  sep_apply hr_enc_split
  -- 1. Read J.n, J.m, req.row.graph.n, req.row.graph.m directly from points-to atoms
  have hj_len : V.J.encode.length = 2 + 2 * jM := graph_encode_len_main V.J
  have hr_len : inp.req.row.graph.encode.length = 2 + 2 * rM := graph_encode_len_main inp.req.row.graph
  sep_step -- jN := mem[jPtr]
  sep_step -- jM := mem[jPtr + 1]
  sep_step -- rN := mem[reqPtr]
  sep_step -- rM := mem[reqPtr + 1]
  sep_apply hj_enc_split.symm
  sep_apply hr_enc_split.symm
  -- 2. Locate brIdsData, jnIdsData via skipEncP
  sep_apply (show Assn.list (inp.reqPtr + 2 + 2 * rM) (encLists inp.req.row.labels) =
      Assn.list (inp.reqPtr + 2 + rM + rM) (encLists inp.req.row.labels) by congr 1; wr_omega)
  sep_step from inp.req.row.labels -- brIdsPtr := skipEncP(...)
  have hbrPtr_v : brIdsPtr = inp.reqPtr + inp.req.row.encode.length := by rw [‹brIdsPtr = _›]; wr_omega
  subst hbrPtr_v
  sep_apply (show Assn.list (inp.reqPtr + 2 + rM + rM) (encLists inp.req.row.labels) =
      Assn.list (inp.reqPtr + 2 + 2 * rM) (encLists inp.req.row.labels) by congr 1; wr_omega)
  sep_step -- brIdsData := brIdsPtr + 1
  sep_step -- jnIdsData := brIdsData + rN + 1
  -- 3. Measure folio table length
  sep_step from V.tbl -- tblEnd := measureTblP(tblPtr)
  have htblEnd_v : tblEnd = inp.tblPtr + tblLen := ‹tblEnd = _›
  subst htblEnd_v
  sep_step -- tblLen := tblEnd - tblPtr
  -- 4. Compute bump layout pointers (subst each fvar cleanly)
  sep_step -- wJBuf := hp + 2
  sep_step -- lkScr := wJBuf + tblLen
  sep_step -- lkScrSz := 2 * (rN * rN) + 2 * a + 3 * rN
  sep_step -- scrBase := lkScr + lkScrSz
  sep_step -- p1ScrSz := 2 * jN + 9 * jM + 4 * deg + 5
  sep_step -- p2Scr := scrBase + p1ScrSz
  sep_step -- p2ScrSz := 2 * (eMax * eMax) + 5 * eMax
  sep_step -- trLocPtr := p2Scr + p2ScrSz
  sep_step -- jnLocPtr := trLocPtr + 2 * jM
  sep_step -- outPtr := jnLocPtr + 2 * jM
  sep_step -- oneTaskCap := 3 * (eMax * eMax) + 5 * eMax + 6
  have honeCap_v : oneTaskCap_1 = oneTaskCap := by
    rw [‹oneTaskCap_1 = _›, ← rocOneTaskCap_eq]
  subst honeCap_v
  sep_step -- outCap := 4 + 2 * bLen + 4 * oeLen + deg * oneTaskCap
  sep_step -- vEnd := outPtr + outCap
  have htblLen_v : tblLen_1 = tblLen := by wr_omega
  subst htblLen_v
  have hwJBuf_v : wJBuf = inp.hp + 2 := by wr_omega
  subst hwJBuf_v
  have hlkScrSz_v : lkScrSz_1 = lkScrSz := by
    rw [‹lkScrSz_1 = _›]; dsimp only [lkScrSz, a, rN, V]; unfold tableLookupScratch rowIsoScratch; ring
  subst hlkScrSz_v
  have hscrBase_v : scrBase = inp.hp + 2 + tblLen + lkScrSz := by wr_omega
  subst hscrBase_v
  have hp1ScrSz_v : p1ScrSz_1 = p1ScrSz := by
    rw [‹p1ScrSz_1 = _›]; dsimp only [p1ScrSz, jN, jM, deg, V]; unfold rocPhase1ScrSize; ring
  subst hp1ScrSz_v
  have hp2ScrSz_v : p2ScrSz_1 = p2ScrSz := by
    rw [‹p2ScrSz_1 = _›]; dsimp only [p2ScrSz]; rw [rocPhase2ScrSize_eq]; dsimp only [eMax]; ring
  subst hp2ScrSz_v
  have htrLoc_v : trLocPtr = inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz := by wr_omega
  subst htrLoc_v
  have hjnLoc_v : jnLocPtr = inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 2 * jM := by wr_omega
  subst hjnLoc_v
  have houtPtr_v : outPtr = inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM := by wr_omega
  subst houtPtr_v
  have houtCap_v : outCap_1 = outCap := by
    rw [‹outCap_1 = _›]; dsimp only [outCap, deg, V]; ring
  subst houtCap_v
  -- 5. Now split `Assn.free inp.hp (bud + inp.r)` and run table lookup for W_J
  sep_apply (show Assn.free inp.hp (bud + inp.r) ≤
      (inp.hp ↦ 0) * (inp.hp + 1 ↦ 0) *
      Assn.block (inp.hp + 2) tblLen *
      Assn.block (inp.hp + 2 + tblLen) lkScrSz *
      Assn.free (inp.hp + 2 + tblLen + lkScrSz) p1ScrSz *
      Assn.block (inp.hp + 2 + tblLen + lkScrSz + p1ScrSz) p2ScrSz *
      Assn.block (inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz) (2 * jM) *
      Assn.block (inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 2 * jM) (2 * jM) *
      Assn.free (inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM) outCap *
      Assn.free (inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM + outCap) inp.r *
      Assn.gc by
    rw [hbud_sp]; exact free_split_main inp.hp tblLen lkScrSz p1ScrSz p2ScrSz jM outCap remSp inp.r)
  sep_apply hreq_row_join
  sep_step from (a, inp.req.row, V.tbl, tblLen) -- wEnd := lookupP(...)
  obtain ⟨W_J, hres_some, hWJ_val⟩ := rocBag_tableLookup_hit V hR hRdet hhasMod.2 ‹TableLookupResult a inp.req.row V.tbl res›
  subst hres_some
  dsimp only
  have hWJ_len_le : W_J.encode.length ≤ tblLen := rocBag_WJ_len_le_tblLen V hR ‹TableLookupResult a inp.req.row V.tbl (some W_J)›
  -- 6. Phase 1: metadata, witness scans, CSRs, ctxV/ctxE/ctxJ streaming
  let p1In : RocLiftBagPhase1Input :=
    { G := inp.G, d' := d', eMax := eMax, V := V, req := inp.req,
      numBr := inp.numBr, numJn := inp.numJn, W_J := W_J,
      bPtr := inp.bPtr, oePtr := inp.oePtr, scOffPtr := inp.scOffPtr, scValPtr := inp.scValPtr,
      basePtr := inp.basePtr, chGPtrArr := inp.chGPtrArr, chGPtrs := inp.chGPtrs,
      brIdsData := inp.reqPtr + inp.req.row.encode.length + 1,
      jnIdsData := inp.reqPtr + inp.req.row.encode.length + 1 + rN + 1,
      wJBuf := inp.hp + 2,
      scrBase := inp.hp + 2 + tblLen + lkScrSz,
      outPtr := inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM,
      outCap := outCap }
  sep_step from p1In -- tasksHdr := phase1P(...)
  have hScan : RocBagScannedData V inp.req inp.numBr inp.numJn W_J gBrOf usedList trFn jnFn ctxV ctxE ctxJ := by
    simpa only [p1In] using ‹RocBagScannedData _ _ _ _ _ _ _ _ _ _ _ _›
  have hused_le : usedList.length ≤ deg := by simpa only [p1In] using ‹usedList.length ≤ p1In.V.chSeps.length›
  have hstTr_le : start trFn deg ≤ jM := by simpa only [p1In] using ‹start trFn p1In.V.chSeps.length ≤ p1In.V.J.m›
  have hstJn_le : start jnFn deg ≤ jM := by simpa only [p1In] using ‹start jnFn p1In.V.chSeps.length ≤ p1In.V.J.m›
  wr_set ctxEnc := rocEncPairs ctxV ++ rocEncPairs ctxE ++ rocEncPairs ctxJ
  have hctxEnc_le : ctxEnc.length ≤ (1 + 2 * V.B.length) + (1 + 2 * V.ownedE.length) + (1 + 2 * V.ownedE.length) := by
    simpa only [ctxEnc, p1In] using
      ‹(rocEncPairs ctxV ++ rocEncPairs ctxE ++ rocEncPairs ctxJ).length ≤
        (1 + 2 * p1In.V.B.length) + (1 + 2 * p1In.V.ownedE.length) + (1 + 2 * p1In.V.ownedE.length)›
  have htasksHdr_eq : tasksHdr = inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM + ctxEnc.length := by
    simpa only [ctxEnc, p1In] using
      ‹tasksHdr = p1In.outPtr + (rocEncPairs ctxV ++ rocEncPairs ctxE ++ rocEncPairs ctxJ).length›
  subst htasksHdr_eq
  -- 7. Phase 2 wrapper: emit all child tasks and collapse Phase 1 scratch
  wr_set scrB := inp.hp + 2 + tblLen + lkScrSz
  wr_set outP := inp.hp + 2 + tblLen + lkScrSz + p1ScrSz + p2ScrSz + 4 * jM
  have husedCap_le : 1 + usedList.length * oneTaskCap ≤ outCap - ctxEnc.length := by
    have hmul : usedList.length * oneTaskCap ≤ deg * oneTaskCap := Nat.mul_le_mul_right _ hused_le
    dsimp only [outCap]; wr_omega
  let p2In : RocLiftBagPhase2WrapInput :=
    { G := inp.G, d' := d', eMax := eMax, V := V, req := inp.req,
      numBr := inp.numBr, numJn := inp.numJn, W_J := W_J,
      gBrOf := gBrOf, usedList := usedList, trFn := trFn, jnFn := jnFn,
      ctxV := ctxV, ctxE := ctxE, ctxJ := ctxJ,
      scOffPtr := inp.scOffPtr, scValPtr := inp.scValPtr, basePtr := inp.basePtr,
      chGPtrArr := inp.chGPtrArr, chGPtrs := inp.chGPtrs,
      brIdsData := inp.reqPtr + inp.req.row.encode.length + 1,
      jnIdsData := inp.reqPtr + inp.req.row.encode.length + 1 + rN + 1,
      wJBuf := inp.hp + 2,
      scrBase := scrB,
      p2Scr := scrB + p1ScrSz,
      trLocPtr := scrB + p1ScrSz + p2ScrSz,
      jnLocPtr := scrB + p1ScrSz + p2ScrSz + 2 * jM,
      tasksHdr := outP + ctxEnc.length,
      tasksRemCap := outCap - ctxEnc.length }
  sep_step from p2In -- outEnd := phase2P(...)
  wr_set encTasks := tasks.flatMap fun p => p.1 :: p.2.encode
  have hencTasks_le : 1 + encTasks.length ≤ outCap - ctxEnc.length := by
    simpa only [encTasks, p2In] using
      ‹1 + (tasks.flatMap fun p => p.1 :: p.2.encode).length ≤ p2In.tasksRemCap›
  have houtEnd_v : outEnd = outP + ctxEnc.length + 1 + encTasks.length := by
    simpa only [encTasks, p2In] using
      ‹outEnd = p2In.tasksHdr + 1 + (tasks.flatMap fun p => p.1 :: p.2.encode).length›
  have htasks_fst : tasks.map Prod.fst = usedList := by
    simpa only [p2In] using ‹tasks.map Prod.fst = p2In.usedList›
  have htasks_spec : ∀ p ∈ tasks, Nonempty (RocBagChildTaskSpec V inp.req inp.numBr inp.numJn W_J gBrOf trFn jnFn p.1 p.2) := by
    simpa only [p2In] using ‹∀ p ∈ tasks, Nonempty (RocBagChildTaskSpec _ _ _ _ _ _ _ _ _ _)›
  subst houtEnd_v
  -- Construct `out : BagLiftOut` and prove `IsBagLiftStep`
  let out : BagLiftOut := { ctxV := ctxV, ctxE := ctxE, ctxJ := ctxJ, childTasks := tasks }
  have hout_enc : out.encode = ctxEnc ++ [tasks.length] ++ encTasks := rfl
  have hout_enc_len : out.encode.length = ctxEnc.length + 1 + encTasks.length := by
    rw [hout_enc, List.length_append, List.length_append, List.length_singleton]
  have hout_le_cap : out.encode.length ≤ outCap := by wr_omega
  have hisStep : IsBagLiftStep V inp.req inp.numBr inp.numJn out :=
    rocBagLift_isBagLiftStep hG V ⟨hR, hRdet, hbrLen, hjnLen, hbrIdsLe, hjnIdsLe⟩
      hWJ_val hScan htasks_fst htasks_spec
  -- 8. Write (outPtr, out.encode.length) into hp, hp + 1 and return vEnd
  sep_step -- mem[hp] := outPtr
  sep_step -- mem[hp + 1] := outEnd - outPtr
  have houtDiff : outP + ctxEnc.length + 1 + encTasks.length - outP = out.encode.length := by wr_omega
  sep_apply (show (inp.hp + 1 ↦ outP + ctxEnc.length + 1 + encTasks.length - outP) =
      (inp.hp + 1 ↦ out.encode.length) by rw [houtDiff])
  -- Reassemble `inp.req.encode`, `out.encode`, scratch block `[hp+2, outP)`, trailing block
  sep_apply hreq_row_join.symm
  sep_apply hreq_split.symm
  sep_apply (show Assn.list outP ctxEnc * (outP + ctxEnc.length ↦ tasks.length) *
      Assn.list (outP + ctxEnc.length + 1) encTasks = Assn.list outP out.encode by
    have hlen1 : (ctxEnc ++ [tasks.length]).length = ctxEnc.length + 1 := by simp
    rw [hout_enc,
      Assn.list_append (a := outP) (l₁ := ctxEnc ++ [tasks.length]) (l₂ := encTasks),
      Assn.list_append (a := outP) (l₁ := ctxEnc) (l₂ := [tasks.length]),
      Assn.list_cons, Assn.list_nil, mul_one, hlen1, ← Nat.add_assoc])
  sep_apply (show Assn.block (outP + ctxEnc.length + 1 + encTasks.length) (outCap - ctxEnc.length - (1 + encTasks.length)) =
      Assn.block (outP + out.encode.length) (outP + outCap - (outP + out.encode.length)) by
    congr 1 <;> wr_omega)
  have hscr_col :
      Assn.list (inp.hp + 2) W_J.encode *
      Assn.block (inp.hp + 2 + W_J.encode.length) (tblLen - W_J.encode.length) *
      Assn.block (inp.hp + 2 + tblLen) lkScrSz *
      Assn.block scrB p1ScrSz *
      Assn.block (scrB + p1ScrSz) p2ScrSz *
      Assn.block (scrB + p1ScrSz + p2ScrSz) (2 * jM) *
      Assn.block (scrB + p1ScrSz + p2ScrSz + 2 * jM) (2 * jM) ≤
      Assn.block (inp.hp + 2) (outP - (inp.hp + 2)) := by
    calc _ ≤
        Assn.block (inp.hp + 2) W_J.encode.length *
        Assn.block (inp.hp + 2 + W_J.encode.length) (tblLen - W_J.encode.length) *
        Assn.block (inp.hp + 2 + tblLen) lkScrSz *
        Assn.block scrB p1ScrSz *
        Assn.block (scrB + p1ScrSz) p2ScrSz *
        Assn.block (scrB + p1ScrSz + p2ScrSz) (2 * jM) *
        Assn.block (scrB + p1ScrSz + p2ScrSz + 2 * jM) (2 * jM) := by
          repeat apply Assn.mul_le_mul_of_le
          · exact Assn.list_le_block rfl
          · exact le_rfl
          · exact le_rfl
          · exact le_rfl
          · exact le_rfl
          · exact le_rfl
          · exact le_rfl
      _ = Assn.block (inp.hp + 2) (outP - (inp.hp + 2)) := by
          unfold scrB outP
          repeat rw [roc_block_add_eq (by wr_omega)]
          congr 1; wr_omega
  sep_apply hscr_col
  have htot_tm := htot_tm_fn W_J.encode.length usedList.length (start trFn deg) (start jnFn deg)
    hWJ_len_le hused_le hstTr_le hstJn_le
  -- Return `vEnd` directly via `SE.ret` + `generalize` + `ac_rfl` (avoiding `sep_entail` on 16 atoms)
  refine SE.ret (EvalsTo.reg 39) rfl rfl ?_
  · simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Outcome.value,
      rocLiftBagCoreSpec, Assn.iSup_mul]
    refine Assn.le_iSup_of outP (Assn.le_iSup_of out ?_)
    have hpure : True ∧
        inp.hp + 2 ≤ outP ∧ outP + out.encode.length ≤ outP + outCap ∧
        outP + outCap ≤ inp.hp + rocLiftBagConst (inp.V.S.length, inp.d', inp.eMax) *
          (inp.V.J.size + (encodeFolioTable inp.V.tbl).length + inp.V.chSeps.length + inp.req.encode.length + 1) ∧
        IsBagLiftStep inp.V inp.req inp.numBr inp.numJn out :=
      ⟨trivial, by dsimp only [outP]; wr_omega, by wr_omega, by simpa only [outP] using houtCap_le_bud_raw trivial, hisStep⟩
    rw [eq_true hpure, Assn.pure_true, one_mul]
    refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
      simp only [Expr.size]; dsimp only [p1In, p2In]; dsimp only [jN, jM, deg] at htot_tm; wr_omega)) le_rfl) ?_
    simp only [List.prod_cons, List.prod_nil, mul_one]
    dsimp only [p1In, p2In, V]
    generalize Assn.list inp.bPtr inp.V.B = _A0
    generalize Assn.list inp.oePtr inp.V.ownedE = _A1
    generalize Assn.adj inp.scOffPtr inp.scValPtr inp.V.chSeps.length
        (fun i => (inp.V.chSeps.getD i []).map inp.V.B.idxOf) = _A2
    generalize Assn.list inp.basePtr inp.V.chBases = _A3
    generalize Assn.list inp.chGPtrArr inp.chGPtrs = _A4
    generalize ((List.range inp.V.chGraphs.length).map fun i =>
        Assn.list (inp.chGPtrs.getD i 0) (inp.V.chGraphs.getD i ⟨0, []⟩).encode).prod = _A5
    generalize Assn.list inp.jPtr inp.V.J.encode = _A6
    generalize Assn.list inp.tblPtr (encodeFolioTable inp.V.tbl) = _A7
    generalize Assn.list inp.reqPtr inp.req.encode = _A8
    generalize (inp.hp ↦ outP) = _A9
    generalize (inp.hp + 1 ↦ out.encode.length) = _A10
    generalize Assn.block (inp.hp + 2) (outP - (inp.hp + 2)) = _A11
    generalize Assn.list outP out.encode = _A12
    generalize Assn.block (outP + out.encode.length) (outP + outCap - (outP + out.encode.length)) = _A13
    generalize Assn.free (outP + outCap) inp.r = _A14
    exact le_of_eq (by ac_rfl)
  all_goals
    try exact hisStep
    try exact hR
    try exact hWJ_val
    try exact hScan
    try exact hBW
    try exact hOEW
    try exact hbrIdsW
    try exact hjnIdsW
    try dsimp only [p1In]
    try dsimp only [p2In]
    try dsimp only [scrB]
    try dsimp only [outP]
    try dsimp only [out]
    try wr_omega
    try (dsimp only [outCap]; wr_omega)
    try (intro e he; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := htbl_ent e he
         exact ⟨h1.2.1, h4, h5, h6, by wr_omega, by wr_omega⟩)
    try (intro e he; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := htbl_ent e he
         exact ⟨h1, h4, h5, h6, h7, by wr_omega, by wr_omega⟩)
    try (rw [hR.2.1]; wr_omega)
    try (have := rowWitness_encode_len_split W_J; wr_omega)
    try (push_cast; wr_omega)

/-! ## Section 3: Top-Level `rocLiftBagStepProg` and Verification against `liftBagStepSpec` -/

wram_def rocLiftBagStepProg (coreP : ℕ)
    (d', eMax, numBr, numJn, gPtr, descPtr, reqPtr, hp) {
  bLen := mem[descPtr]
  bPtr := mem[descPtr + 1]
  oeLen := mem[descPtr + 2]
  oePtr := mem[descPtr + 3]
  a := mem[descPtr + 4]
  deg := mem[descPtr + 6]
  scOffPtr := mem[descPtr + 7]
  scValPtr := mem[descPtr + 8]
  basePtr := mem[descPtr + 9]
  chGPtrArr := mem[descPtr + 10]
  jPtr := mem[descPtr + 11]
  tblPtr := mem[descPtr + 12]
  vEnd := coreP(d', eMax, numBr, numJn, bLen, bPtr, oeLen, oePtr, a, deg,
    scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tblPtr, reqPtr, hp)
  return vEnd
}

private lemma int_sub_100_le {n : ℕ} (h : 5000 ≤ n) :
    (0 : ℤ) ≤ (n : ℤ) - 70 - ((n - 100 : ℕ) : ℤ) - 22 := by
  wr_omega

/-- Verification of `rocLiftBagStepProg` against `liftBagStepSpec w rocLiftBagConst`. -/
theorem rocLiftBagStep_meets {w : ℕ} {prog : Program}
    {f coreP skipEncP measureTblP lookupP phase1P phase2P : ℕ}
    (hp : prog.procs[f]? = some (rocLiftBagStepProg coreP))
    (hcore : prog.procs[coreP]? = some (rocLiftBagCoreProg skipEncP measureTblP lookupP phase1P phase2P))
    (hskip : Meets w prog skipEncP ((rmSkipEncListsSpec w).withCost fun ls _ => rmSkipEncListsCost ls.length))
    (hmeas : Meets w prog measureTblP ((rocMeasureFolioTblSpec w).withCost fun entries _ =>
      rocMeasureFolioTblCost entries))
    (hlk : Meets w prog lookupP ((tableLookupSpec w).withCost fun x _ =>
      tableLookupCost x.1 x.2.1 x.2.2.1))
    (hp1 : Meets w prog phase1P ((rocLiftBagPhase1Spec w).withCost fun x _ =>
      rocLiftBagPhase1Cost x.V.J.n x.V.J.m x.V.chSeps.length x.W_J.encode.length))
    (hp2 : Meets w prog phase2P ((rocLiftBagPhase2WrapSpec w).withCost fun x _ =>
      rocLiftBagPhase2WrapCost x.eMax x.usedList.length
        (start x.trFn x.V.chSeps.length) (start x.jnFn x.V.chSeps.length))) :
    Meets w prog f (liftBagStepSpec w rocLiftBagConst) := by
  have hcoreM := rocLiftBagCore_meets hcore hskip hmeas hlk hp1 hp2
  sep_enter inp with hG hchPtrLen hreqVal hhasMod hgW hdescW hbdW hreqW hhpW
  let tblLen := (encodeFolioTable inp.V.tbl).length
  let sz := inp.V.J.size + tblLen + inp.V.chSeps.length + inp.req.encode.length + 1
  have hbud_ge : 5000 ≤ rocLiftBagConst (inp.V.S.length, inp.d', inp.eMax) * sz := by
    have hC := rocLiftBagConst_ge_5000 inp.V.S.length inp.d' inp.eMax
    calc 5000 ≤ rocLiftBagConst (inp.V.S.length, inp.d', inp.eMax) * 1 := by wr_omega
      _ ≤ rocLiftBagConst (inp.V.S.length, inp.d', inp.eMax) * sz := Nat.mul_le_mul_left _ (by dsimp only [sz]; wr_omega)
  have hbd_def : bagDescAssn inp.descPtr inp.V inp.bPtr inp.oePtr inp.sPtr inp.scOffPtr inp.scValPtr
      inp.basePtr inp.chGPtrArr inp.jPtr inp.tblPtr inp.chGPtrs =
      (inp.descPtr ↦ inp.V.B.length) *
      (inp.descPtr + 1 ↦ inp.bPtr) *
      (inp.descPtr + 2 ↦ inp.V.ownedE.length) *
      (inp.descPtr + 3 ↦ inp.oePtr) *
      (inp.descPtr + 4 ↦ inp.V.S.length) *
      (inp.descPtr + 5 ↦ inp.sPtr) *
      (inp.descPtr + 6 ↦ inp.V.chSeps.length) *
      (inp.descPtr + 7 ↦ inp.scOffPtr) *
      (inp.descPtr + 8 ↦ inp.scValPtr) *
      (inp.descPtr + 9 ↦ inp.basePtr) *
      (inp.descPtr + 10 ↦ inp.chGPtrArr) *
      (inp.descPtr + 11 ↦ inp.jPtr) *
      (inp.descPtr + 12 ↦ inp.tblPtr) *
      Assn.list inp.bPtr inp.V.B *
      Assn.list inp.oePtr inp.V.ownedE *
      Assn.list inp.sPtr inp.V.S *
      Assn.adj inp.scOffPtr inp.scValPtr inp.V.chSeps.length (fun i => (inp.V.chSeps.getD i []).map inp.V.B.idxOf) *
      Assn.list inp.basePtr inp.V.chBases *
      Assn.list inp.chGPtrArr inp.chGPtrs *
      ((List.range inp.V.chGraphs.length).map fun i =>
        Assn.list (inp.chGPtrs.getD i 0) (inp.V.chGraphs.getD i ⟨0, []⟩).encode).prod *
      Assn.list inp.jPtr inp.V.J.encode *
      Assn.list inp.tblPtr (encodeFolioTable inp.V.tbl) := by
    unfold bagDescAssn
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hbd_def
  sep_step -- bLen
  sep_step -- bPtr
  sep_step -- oeLen
  sep_step -- oePtr
  sep_step -- a
  sep_step -- deg
  sep_step -- scOffPtr
  sep_step -- scValPtr
  sep_step -- basePtr
  sep_step -- chGPtrArr
  sep_step -- jPtr
  sep_step -- tblPtr
  sep_step from inp -- vEnd := coreP(...)
  sep_apply hbd_def.symm
  sep_step -- return vEnd
  all_goals
    try wr_omega
    try exact hG
    try exact hchPtrLen
    try exact hreqVal
    try exact hhasMod
    try exact hbdW
    try exact ‹IsBagLiftStep _ _ _ _ _›
    try exact int_sub_100_le hbud_ge

/-! ## Section 4: `rocLiftBagStepMod` -/

/-- Deterministic `Module String` bundling `rocLiftBagStep` and all its `roc_*` helpers
(calling external `"fill"`, `"adjBuild"`, `"rm_skipEncLists"`, `"rm_skipSrcEntry"`,
`"rm_tableLookup"`, `"rm_extractLocalRow"`). -/
@[expose] def rocLiftBagStepMod : Module String := ⟨[
  ("roc_markUsed", fun _ => markUsedProg),
  ("roc_pushPair", fun _ => pushPairProg),
  ("roc_fillBrOfLoc", fun _ => fillBrOfLocProg),
  ("roc_extractLocalEdgePairs", fun _ => extractLocalEdgePairsProg),
  ("roc_extractLocalJoinPairs", fun _ => extractLocalJoinPairsProg),
  ("roc_buildCSRFromBlock", fun idx => buildCSRFromBlockProg (idx "fill") (idx "adjBuild")),
  ("roc_measureFolioTbl", fun idx => rocMeasureFolioTblProg (idx "rm_skipSrcEntry")),
  ("roc_buildVOwner", fun idx => rocBuildVOwnerProg (idx "fill")),
  ("roc_copyGraphEnds", fun _ => rocCopyGraphEndsProg),
  ("roc_buildEdgeMeta", fun idx => rocBuildEdgeMetaProg (idx "fill") (idx "roc_copyGraphEnds")),
  ("roc_scanOneBranch", fun idx => rocScanOneBranchProg (idx "roc_markUsed") (idx "roc_pushPair")),
  ("roc_scanAllBranches", fun idx => rocScanAllBranchesProg (idx "roc_scanOneBranch")),
  ("roc_scanOneTree", fun idx => rocScanOneTreeProg (idx "roc_markUsed") (idx "roc_pushPair")),
  ("roc_scanAllTrees", fun idx => rocScanAllTreesProg (idx "roc_scanOneTree")),
  ("roc_scanJoins", fun idx => rocScanJoinsProg (idx "roc_markUsed") (idx "roc_pushPair")),
  ("roc_emitChildBrIds", fun _ => rocEmitChildBrIdsProg),
  ("roc_findOneJnId", fun _ => rocFindOneJnIdProg),
  ("roc_emitChildJnIds", fun idx => rocEmitChildJnIdsProg (idx "roc_findOneJnId")),
  ("roc_emitChildReq", fun idx => rocEmitChildReqProg (idx "rm_extractLocalRow")
    (idx "rm_skipEncLists") (idx "roc_emitChildBrIds") (idx "roc_emitChildJnIds")),
  ("roc_emitOneChildTask", fun idx => rocEmitOneChildTaskProg (idx "roc_fillBrOfLoc")
    (idx "roc_extractLocalEdgePairs") (idx "roc_extractLocalJoinPairs") (idx "roc_emitChildReq")),
  ("roc_emitAllChildTasks", fun idx => rocEmitAllChildTasksProg (idx "roc_emitOneChildTask")),
  ("roc_liftBagPhase1", fun idx => rocLiftBagPhase1Prog (idx "fill")
    (idx "roc_buildVOwner") (idx "roc_buildEdgeMeta") (idx "roc_scanAllBranches")
    (idx "roc_scanAllTrees") (idx "roc_scanJoins") (idx "roc_buildCSRFromBlock")),
  ("roc_liftBagPhase2Wrap", fun idx => rocLiftBagPhase2WrapProg (idx "roc_emitAllChildTasks")),
  ("roc_liftBagCore", fun idx => rocLiftBagCoreProg (idx "rm_skipEncLists")
    (idx "roc_measureFolioTbl") (idx "rm_tableLookup")
    (idx "roc_liftBagPhase1") (idx "roc_liftBagPhase2Wrap")),
  ("rocLiftBagStep", fun idx => rocLiftBagStepProg (idx "roc_liftBagCore"))
]⟩

theorem rocLiftBagStepMod_noRand : rocLiftBagStepMod.NoRand := by
  unfold rocLiftBagStepMod; wram_no_rand

end MinorDecomp
