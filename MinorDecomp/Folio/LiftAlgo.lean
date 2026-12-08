module

public import MinorDecomp.Folio.LiftAlgoSingle
public import MinorDecomp.Folio.FewerNamesQueryAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Full Table Lifting Algorithm and Module (`LiftAlgo`, Lemma 14.2)

Completes Lemma 14.2 (Section 14):
1. `folioTable_lift_isValid`: pure validity theorem showing that lifting every witness in a valid
   detail-`d` folio table of `(J, X_J)` produces a valid, complete, deduplicated detail-`d` folio
   table `IsFolioTable G X_G hXG_nd d entries_G`.
2. `liftOneTableEntryProg` / `liftOneTableEntry_meets`: copies `R_J.encode`, calls
   `liftOneWitnessProg` (strictly ONE local read per used piece, ZERO reads on unused pieces),
   and advances `inPosCell` past `R_J.encode ++ W_J.encode`.
3. `liftFolioTableProg` / `liftFolioTable_meets`: loops over all entries of `encodeFolioTable entries_J`
   to emit `encodeFolioTable entries_G` satisfying `IsFolioTable gl.G X_G hXG_nd gl.d entries_G`.
4. `liftMod` / `liftMod_noRand`: deterministic linkable `Module String` bundling all lifting
   procedures (`LiftAlgoParts` through `LiftAlgo`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure table-lifting validity (`folioTable_lift_isValid`) -/

theorem X_G_nodup {gl : GlueLayout} {X_J : List ℕ} (hXJ_nd : X_J.Nodup)
    (hXJ_lt : ∀ v ∈ X_J, v < gl.uList.length) :
    (X_J.map fun v => gl.uList.getD v 0).Nodup := by
  refine List.Nodup.map_on (fun u hu v hv hEq => ?_) hXJ_nd
  exact injOn_getD_of_nodup gl.CG.hu_nd
    (Finset.mem_range.mpr (hXJ_lt u hu)) (Finset.mem_range.mpr (hXJ_lt v hv)) hEq

/-- If two lists of named vertices `X₁, X₂` have the same length and are nodup, then two valid
`ConcreteRow`s define equivalent rows on `X₁` iff they define equivalent rows on `X₂`. -/
lemma rowEquiv_transfer {X₁ X₂ : List ℕ} (hnd₁ : X₁.Nodup) (hnd₂ : X₂.Nodup)
    (hlen : X₁.length = X₂.length) {R₁ R₂ : ConcreteRow}
    (hR₁ : R₁.IsValid X₁.length) (hR₂ : R₂.IsValid X₁.length) :
    RowEquiv (R₁.toRow X₁ hnd₁ hR₁) (R₂.toRow X₁ hnd₁ hR₂) ↔
      RowEquiv (R₁.toRow X₂ hnd₂ (hlen ▸ hR₁)) (R₂.toRow X₂ hnd₂ (hlen ▸ hR₂)) := by
  rw [← rowIsoCheck_eq_true_iff hnd₁ hR₁ hR₂, ← rowIsoCheck_eq_true_iff hnd₂ (hlen ▸ hR₁) (hlen ▸ hR₂), hlen]

/-- Lifting every witness in a valid detail-`d` folio table of `(J, X_J)` yields a valid,
complete, deduplicated detail-`d` folio table of `(G, X_G)` whenever `(J, X_J)` and `(G, X_G)`
realize the same detail-`d` concrete rows. -/
theorem folioTable_lift_isValid {gl : GlueLayout} {X_J : List ℕ} (hXJ_nd : X_J.Nodup)
    (hXJ_lt : ∀ v ∈ X_J, v < gl.uList.length)
    {entries_J entries_G : List (ConcreteRow × RowWitness)}
    (hTblJ : IsFolioTable gl.CG.J X_J hXJ_nd gl.d entries_J)
    (hHasModel_iff : ∀ (Rrow : ConcreteRow) (hR : Rrow.IsValid X_J.length), Rrow.detail ≤ gl.d →
      ((Rrow.toRow X_J hXJ_nd hR).HasModel gl.CG.J ↔
        (Rrow.toRow (X_J.map fun v => gl.uList.getD v 0) (X_G_nodup hXJ_nd hXJ_lt)
          (by simpa using hR)).HasModel gl.G))
    (hrows : entries_G.map Prod.fst = entries_J.map Prod.fst)
    (hvalG : ∀ e ∈ entries_G, e.2.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) e.1) :
    IsFolioTable gl.G (X_J.map fun v => gl.uList.getD v 0) (X_G_nodup hXJ_nd hXJ_lt) gl.d entries_G := by
  wr_set X_G := X_J.map fun v => gl.uList.getD v 0
  have hXG_nd : X_G.Nodup := X_G_nodup hXJ_nd hXJ_lt
  have hlenX : X_G.length = X_J.length := List.length_map _
  have hlenE : entries_G.length = entries_J.length := by
    have h := congrArg List.length hrows; simpa using h
  have hrow_eq : ∀ i (hi : i < entries_G.length),
      (entries_G[i]'hi).1 = (entries_J[i]'(hlenE ▸ hi)).1 := fun i hi => by
    have h1 := congrArg (fun l => l[i]?) hrows
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (hlenE ▸ hi), Option.map_some, Option.some.injEq] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have heJ := hTblJ.1 (entries_J[i]'(hlenE ▸ hi)) (List.getElem_mem _)
    have hr := hrow_eq i hi
    exact ⟨by rw [hlenX, hr]; exact heJ.1, by rw [hr]; exact heJ.2.1, hvalG _ (List.getElem_mem hi)⟩
  · intro i hi j hj hij hRi hRj heq
    have hEqG : RowEquiv ((entries_G[i]'hi).1.toRow X_G hXG_nd hRi)
        ((entries_G[j]'hj).1.toRow X_G hXG_nd hRj) := Quotient.exact heq
    have hEqJ := (rowEquiv_transfer hXG_nd hXJ_nd hlenX hRi hRj).mp hEqG
    have hRiJ : (entries_J[i]'(hlenE ▸ hi)).1.IsValid X_J.length := (hTblJ.1 _ (List.getElem_mem _)).1
    have hRjJ : (entries_J[j]'(hlenE ▸ hj)).1.IsValid X_J.length := (hTblJ.1 _ (List.getElem_mem _)).1
    have hEqJ' : RowEquiv ((entries_J[i]'(hlenE ▸ hi)).1.toRow X_J hXJ_nd hRiJ)
        ((entries_J[j]'(hlenE ▸ hj)).1.toRow X_J hXJ_nd hRjJ) := by
      simpa only [hrow_eq i hi, hrow_eq j hj] using hEqJ
    exact hTblJ.2.1 i (hlenE ▸ hi) j (hlenE ▸ hj) hij hRiJ hRjJ (Quotient.sound hEqJ')
  · intro c hc
    induction c using Quotient.ind with
    | _ R =>
      obtain ⟨hdet, hmodG⟩ := hc
      obtain ⟨spec, _, ⟨iso⟩⟩ := exists_iso_canonical_concreteRow hXG_nd R hdet
      wr_set Rsp := spec.toConcreteRow
      have hRspG : Rsp.IsValid X_G.length := spec.toConcreteRow_isValid
      have hRspJ : Rsp.IsValid X_J.length := hlenX ▸ hRspG
      have hRsp_det : Rsp.detail ≤ gl.d := spec.toConcreteRow_detail_le
      have hmodG_sp : (Rsp.toRow X_G hXG_nd hRspG).HasModel gl.G := iso.hasModel_iff.mp hmodG
      have hmodJ_sp : (Rsp.toRow X_J hXJ_nd hRspJ).HasModel gl.CG.J :=
        (hHasModel_iff Rsp hRspJ hRsp_det).mpr (by simpa only [X_G] using hmodG_sp)
      have hcJ : (⟦Rsp.toRow X_J hXJ_nd hRspJ⟧ : RowClass X_J.toFinset) ∈ folio gl.CG.J X_J.toFinset gl.d :=
        ⟨by change (Rsp.toRow X_J hXJ_nd hRspJ).detail ≤ gl.d; rw [ConcreteRow.toRow_detail]; exact hRsp_det, hmodJ_sp⟩
      obtain ⟨eJ, heJ_mem, heJ_val, heJ_eq⟩ := hTblJ.2.2 _ hcJ
      obtain ⟨i, hiJ, rfl⟩ := List.mem_iff_getElem.mp heJ_mem
      have hiG : i < entries_G.length := hlenE.symm ▸ hiJ
      have hEqJ : RowEquiv ((entries_J[i]'hiJ).1.toRow X_J hXJ_nd heJ_val)
          (Rsp.toRow X_J hXJ_nd hRspJ) := Quotient.exact heJ_eq
      have hEqG := (rowEquiv_transfer hXJ_nd hXG_nd hlenX.symm heJ_val hRspJ).mp hEqJ
      have hGi_val : (entries_G[i]'hiG).1.IsValid X_G.length := by
        rw [hrow_eq i hiG, hlenX]; exact heJ_val
      have hEqG' : RowEquiv ((entries_G[i]'hiG).1.toRow X_G hXG_nd hGi_val)
          (Rsp.toRow X_G hXG_nd hRspG) := by
        simpa only [hrow_eq i hiG] using hEqG
      refine ⟨entries_G[i]'hiG, List.getElem_mem hiG, hGi_val, ?_⟩
      exact (Quotient.sound hEqG').trans (Quotient.sound ⟨iso.symm⟩)

/-! ## Section 2: Bundled read-only layout assertion and `liftOneTableEntryProg` -/

/-- Bundled read-only heap assertion for `gl : GlueLayout` (keeps caller proofs to ~6 atoms). -/
def liftGlueMem (gl : GlueLayout)
    (gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
     portsOffPtr portsDataPtr repNPtr repPrivOffPtr
     origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr : ℕ) : Assn :=
  Assn.list gPtr gl.G.encode *
  Assn.list uPtr gl.uList * Assn.list vOwnerPtr gl.vOwner *
  Assn.list eSupPtr gl.eSup * Assn.list eOrigPtr gl.eOrig *
  Assn.list eLocUPtr gl.eLocU * Assn.list eLocVPtr gl.eLocV *
  Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
  Assn.list repNPtr gl.repN * Assn.list repPrivOffPtr gl.repPrivOff *
  Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
  Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
  Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn

/-- Skips an encoded `RowWitness` at `wJPtr`, returning `wJPtr + W_J.encode.length`. -/
wram_def skipWitnessProg (skipEncP : ℕ) (wJPtr) {
  p := skipEncP(wJPtr)
  p := skipEncP(p)
  jLen := mem[p]
  return p + 1 + jLen
}

def skipWitnessSpec (w : ℕ) : Spec RowWitness where
  pre := fun W args => ⨆ wJPtr : ℕ,
    ⌜args = [wJPtr] ∧ wJPtr + W.encode.length < 2 ^ w ∧
      W.branches.length + 2 < 2 ^ w ∧ W.branchTrees.length + 2 < 2 ^ w ∧
      W.joinEdges.length + 2 < 2 ^ w⌝ *
    Assn.list wJPtr W.encode
  post := fun W args nextIn => ⨆ wJPtr : ℕ,
    ⌜args = [wJPtr] ∧ nextIn = wJPtr + W.encode.length⌝ *
    Assn.list wJPtr W.encode

def skipWitnessCost (W : RowWitness) : ℕ :=
  rmSkipEncListsCost W.branches.length + rmSkipEncListsCost W.branchTrees.length + 60

theorem skipWitness_meets {w : ℕ} {prog : Program} {f skipEncP : ℕ}
    (hp : prog.procs[f]? = some (skipWitnessProg skipEncP))
    (hskip : Meets w prog skipEncP ((rmSkipEncListsSpec w).withCost fun ls _ => rmSkipEncListsCost ls.length)) :
    Meets w prog f ((skipWitnessSpec w).withCost fun W _ => skipWitnessCost W) := by
  sep_enter W with hwW hbrW htrW hjeW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hW_enc : W.encode = encLists W.branches ++ encLists W.branchTrees ++ encList W.joinEdges := rfl
  have hW_len : W.encode.length =
      (encLists W.branches).length + (encLists W.branchTrees).length + (1 + W.joinEdges.length) := by
    rw [hW_enc, List.length_append, List.length_append]; simp [encList]; wr_omega
  have hsplit_W : Assn.list wJPtr W.encode =
      Assn.list wJPtr (encLists W.branches) *
      Assn.list (wJPtr + (encLists W.branches).length) (encLists W.branchTrees) *
      Assn.list (wJPtr + (encLists W.branches).length + (encLists W.branchTrees).length) (encList W.joinEdges) := by
    rw [hW_enc, Assn.list_append, Assn.list_append, List.length_append, ← Nat.add_assoc]
  sep_apply hsplit_W
  sep_step from W.branches -- p := skipEncP(wJPtr)
  sep_step from W.branchTrees -- p := skipEncP(p)
  have hje_pos : 0 < (encList W.joinEdges).length := by simp [encList]
  have hp1_eq : p_1 = wJPtr + (encLists W.branches).length + (encLists W.branchTrees).length := by wr_omega
  subst hp1_eq
  sep_step -- jLen := mem[p]
  have hjLen_eq : jLen = W.joinEdges.length := by rw [‹jLen = _›]; rfl
  subst hjLen_eq
  sep_apply hsplit_W.symm
  unfold skipWitnessCost
  sep_step -- return p + 1 + jLen
  all_goals wr_omega

/-- Lifts one encoded folio-table entry `(R_J, W_J)` at `mem[inPosCell]`, copies `R_J.encode` to
`outPos`, lifts `W_J` to `W_G` at `outPos + R_J.encode.length`, updates `mem[inPosCell]` to the
next entry pointer, and returns `outPos + R_J.encode.length + W_G.encode.length`. -/
wram_def liftOneTableEntryProg (skipEncP copyP oneWitP skipWitP : ℕ)
    (gPtr, inPosCell, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr, eLocUPtr, eLocVPtr,
     portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
     origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
     outPos, workBuf, trCap, jnCap, eCap, maxA, maxRepN, wLocCap, p1Sz, p2Sz, szA) {
  inPos := mem[inPosCell]
  rN_J := mem[inPos]
  rM_J := mem[inPos + 1]
  wJPtr := skipEncP(inPos + 2 + rM_J + rM_J)
  rLen := wJPtr - inPos
  x := copyP(inPos, outPos, rLen)
  szB := gN + gN + 1 + eCap + eCap + 1 + trCap + trCap + 1 + rM_J + rM_J + 1
  szC := rM_J + c + 1 + trCap + c + 1 + rM_J
  outEnd := oneWitP(gPtr, wJPtr, rN_J, rM_J, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
    eLocUPtr, eLocVPtr, portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
    origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
    outPos + rLen, workBuf, trCap, jnCap, eCap, maxA, maxRepN, wLocCap, p1Sz, p2Sz, szA, szB, szC)
  nextIn := skipWitP(wJPtr)
  mem[inPosCell] := nextIn
  return outEnd
}

/-- Output buffer words sufficient to emit `(R_J, W_G)` for entry `(R_J, W_J)`. -/
def liftEntryOutNeed (gN : ℕ) (R_J : ConcreteRow) : ℕ :=
  R_J.encode.length + (2 * (1 + R_J.graph.n + gN) + (1 + R_J.graph.m))

def LiftOneEntryPre (w : ℕ) (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (rNCap rMCap trCap jnCap eCap outCap : ℕ)
    (gPtr inPosCell inPos uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
     portsOffPtr portsDataPtr repNPtr repPrivOffPtr
     origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
     outPos workBuf : ℕ) : Prop :=
  (∀ v ∈ X_J, v < gl.uList.length) ∧
  R_J.IsValid X_J.length ∧ R_J.detail ≤ gl.d ∧ W_J.IsValid gl.CG.J X_J R_J ∧
  R_J.graph.n ≤ rNCap ∧ R_J.graph.m ≤ rMCap ∧
  (encLists W_J.branchTrees).length ≤ trCap ∧ R_J.graph.m ≤ jnCap ∧
  (encLists W_J.branchTrees).length + start gl.tblFn gl.c ≤ eCap ∧
  liftEntryOutNeed gl.G.n R_J ≤ outCap ∧
  (∀ fi : Fin gl.c, (∀ e ∈ gl.entries fi, e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
    (gl.entries fi).length + 2 < 2 ^ w) ∧
  gPtr + gl.G.encode.length < 2 ^ w ∧ inPosCell + 1 < 2 ^ w ∧
  inPos + R_J.encode.length + W_J.encode.length < 2 ^ w ∧
  uPtr + gl.uList.length < 2 ^ w ∧ vOwnerPtr + gl.CG.J.n < 2 ^ w ∧
  eSupPtr + gl.CG.J.m < 2 ^ w ∧ eOrigPtr + gl.CG.J.m < 2 ^ w ∧
  eLocUPtr + gl.CG.J.m < 2 ^ w ∧ eLocVPtr + gl.CG.J.m < 2 ^ w ∧
  portsOffPtr + (gl.c + 1) < 2 ^ w ∧ portsDataPtr + start gl.portsFn gl.c < 2 ^ w ∧
  repNPtr + gl.c < 2 ^ w ∧ repPrivOffPtr + gl.c < 2 ^ w ∧
  origVOffPtr + (gl.c + 1) < 2 ^ w ∧ origVDataPtr + start gl.origVFn gl.c < 2 ^ w ∧
  origEOffPtr + (gl.c + 1) < 2 ^ w ∧ origEDataPtr + start gl.origEFn gl.c < 2 ^ w ∧
  tblOffPtr + (gl.c + 1) < 2 ^ w ∧ tblDataPtr + start gl.tblFn gl.c < 2 ^ w ∧
  outPos + outCap < 2 ^ w ∧
  workBuf + liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
    trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap < 2 ^ w ∧
  2 * gl.maxRepN * gl.maxRepN + 4 < 2 ^ w ∧
  gl.G.m * 2 + 4 < 2 ^ w ∧ 2 * gl.G.n + 2 < 2 ^ w ∧ 2 * eCap + 4 < 2 ^ w ∧
  2 * trCap + 4 < 2 ^ w ∧ 2 * jnCap + 4 < 2 ^ w ∧
  gl.c + 1 + trCap + 2 < 2 ^ w ∧ gl.c + 1 + rMCap + 2 < 2 ^ w ∧
  rNCap + 1 + gl.G.n + 2 < 2 ^ w ∧ rNCap + 1 + eCap + 2 < 2 ^ w ∧
  gl.CG.J.n + 2 < 2 ^ w ∧ gl.CG.J.m + 2 < 2 ^ w ∧
  W_J.encode.length + 2 < 2 ^ w ∧ gl.wLocCap + 2 < 2 ^ w

def liftOneTableEntrySpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gl, X_J, R_J, W_J, inPos, rNCap, rMCap, trCap, jnCap, eCap, outCap) args =>
    ⨆ (gPtr : ℕ) (inPosCell : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ) (outPos : ℕ) (workBuf : ℕ),
    ⌜args = [gPtr, inPosCell, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr, eLocUPtr, eLocVPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        outPos, workBuf, trCap, jnCap, eCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap,
        pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap,
        liftWorkA gl.CG.J.n gl.G.n gl.c] ∧
      LiftOneEntryPre w gl X_J R_J W_J rNCap rMCap trCap jnCap eCap outCap
        gPtr inPosCell inPos uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
        outPos workBuf⌝ *
    liftGlueMem gl gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
      portsOffPtr portsDataPtr repNPtr repPrivOffPtr
      origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr *
    (inPosCell ↦ inPos) *
    Assn.list inPos (R_J.encode ++ W_J.encode) *
    Assn.block outPos outCap *
    Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
      trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)
  post := fun (gl, X_J, R_J, W_J, inPos, rNCap, rMCap, trCap, jnCap, eCap, outCap) args outEnd =>
    ⨆ (gPtr : ℕ) (inPosCell : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ) (outPos : ℕ) (workBuf : ℕ) (W_G : RowWitness),
    ⌜args = [gPtr, inPosCell, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr, eLocUPtr, eLocVPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        outPos, workBuf, trCap, jnCap, eCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap,
        pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap,
        liftWorkA gl.CG.J.n gl.G.n gl.c] ∧
      outEnd = outPos + (R_J.encode ++ W_G.encode).length ∧
      (R_J.encode ++ W_G.encode).length ≤ liftEntryOutNeed gl.G.n R_J ∧
      W_G.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) R_J⌝ *
    liftGlueMem gl gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
      portsOffPtr portsDataPtr repNPtr repPrivOffPtr
      origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr *
    (inPosCell ↦ (inPos + R_J.encode.length + W_J.encode.length)) *
    Assn.list inPos (R_J.encode ++ W_J.encode) *
    Assn.list outPos (R_J.encode ++ W_G.encode) *
    Assn.block (outPos + (R_J.encode ++ W_G.encode).length) (outCap - (R_J.encode ++ W_G.encode).length) *
    Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
      trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)

def liftOneTableEntryCost (gl : GlueLayout) (R_J : ConcreteRow) (W_J : RowWitness) (eCap : ℕ) : ℕ :=
  3 * rmSkipEncListsCost R_J.graph.n + (17 * R_J.encode.length + 10) +
  liftOneWitnessCost gl R_J W_J eCap + 220

private lemma graph_encode_len_lift (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  simp [Graph.encode, encPairs, Graph.m]; wr_omega

private lemma block_split3 {a s1 s2 cap : ℕ} (h : s1 + s2 ≤ cap) :
    Assn.block a cap =
      Assn.block a s1 * Assn.block (a + s1) s2 * Assn.block (a + s1 + s2) (cap - s1 - s2) := by
  rw [show a + s1 + s2 = a + (s1 + s2) by wr_omega, ← Assn.block_add, ← Assn.block_add,
    show s1 + s2 + (cap - s1 - s2) = cap by wr_omega]

private lemma block_merge_rem {a s1 s2 wLen cap : ℕ} (h1 : wLen ≤ s2) (h2 : s1 + s2 ≤ cap) :
    Assn.block (a + s1 + wLen) (s2 - wLen) * Assn.block (a + s1 + s2) (cap - s1 - s2) =
      Assn.block (a + (s1 + wLen)) (cap - (s1 + wLen)) := by
  rw [show a + s1 + s2 = a + s1 + wLen + (s2 - wLen) by wr_omega, ← Assn.block_add,
    show a + (s1 + wLen) = a + s1 + wLen by wr_omega,
    show s2 - wLen + (cap - s1 - s2) = cap - (s1 + wLen) by wr_omega]

theorem liftOneTableEntry_meets {w : ℕ} {prog : Program} {f skipEncP copyP oneWitP skipWitP : ℕ}
    (hp : prog.procs[f]? = some (liftOneTableEntryProg skipEncP copyP oneWitP skipWitP))
    (hskip : Meets w prog skipEncP ((rmSkipEncListsSpec w).withCost fun ls _ => rmSkipEncListsCost ls.length))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hone : Meets w prog oneWitP ((liftOneWitnessSpec w).withCost fun x _ =>
      liftOneWitnessCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2.1))
    (hskipW : Meets w prog skipWitP ((skipWitnessSpec w).withCost fun W _ => skipWitnessCost W)) :
    Meets w prog f ((liftOneTableEntrySpec w).withCost fun x _ =>
      liftOneTableEntryCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1) := by
  sep_enter ⟨gl, X_J, R_J, W_J, inPos, rNCap, rMCap, trCap, jnCap, eCap, outCap⟩ with hpre
  rcases hpre with ⟨hXJ_lt, hRJ, hRJ_det, hWJ, hrN_le, hrM_le, htrCap, hjnCap, heCapTot, houtNeed,
    hEntW, hgW, hicW, hinW, huW, hvoW, hesW, heoW, heluW, helvW, hpoW, hpdW, hrnW, hrpoW,
    hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW, houtW, hworkW,
    h2nnW, hgmW, h2gW, h2eW, h2trW, h2jnW, hctW, hcmW, hrnbW, hrneW, hjN2W, hjM2W, hwJ2W, hwCapW⟩
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hwork_mono := liftOneWitnessWorkSize_mono (jN := gl.CG.J.n) (gN := gl.G.n) (c := gl.c)
    (trCap := trCap) (jnCap := jnCap) (eCap := eCap) (maxA := gl.maxA) (maxRepN := gl.maxRepN)
    (wLocCap := gl.wLocCap) hrN_le hrM_le
  have hB_lt_w : liftWorkB gl.G.n R_J.graph.m trCap eCap < 2 ^ w := by
    have hle : liftWorkB gl.G.n R_J.graph.m trCap eCap ≤
        liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c R_J.graph.n R_J.graph.m trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap := by
      unfold liftOneWitnessWorkSize liftWorkP1Size; wr_omega
    wr_omega
  have hC_lt_w : liftWorkC gl.c R_J.graph.m trCap < 2 ^ w := by
    have hle : liftWorkC gl.c R_J.graph.m trCap ≤
        liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c R_J.graph.n R_J.graph.m trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap := by
      unfold liftOneWitnessWorkSize liftWorkP1Size; wr_omega
    wr_omega
  have hR_enc : R_J.encode = R_J.graph.encode ++ encLists R_J.labels := rfl
  have hR_glen : R_J.graph.encode.length = 2 + 2 * R_J.graph.m := graph_encode_len_lift R_J.graph
  have hR_len : R_J.encode.length = R_J.graph.encode.length + (encLists R_J.labels).length := by
    rw [hR_enc, List.length_append]
  have hlbl_len : R_J.labels.length = R_J.graph.n := hRJ.2.1
  have hbr_len : W_J.branches.length = R_J.graph.n := hWJ.1
  have htr_len : W_J.branchTrees.length = R_J.graph.n := hWJ.2.1
  have hje_len : W_J.joinEdges.length = R_J.graph.m := hWJ.2.2.1
  have hW_enc : W_J.encode = encLists W_J.branches ++ encLists W_J.branchTrees ++ encList W_J.joinEdges := rfl
  have hW_len : W_J.encode.length =
      (encLists W_J.branches).length + (encLists W_J.branchTrees).length + (1 + R_J.graph.m) := by
    rw [hW_enc, List.length_append, List.length_append]; simp [encList, hje_len]; wr_omega
  have hsplit_in : Assn.list inPos (R_J.encode ++ W_J.encode) =
      Assn.list inPos R_J.graph.encode *
      Assn.list (inPos + 2 + R_J.graph.m + R_J.graph.m) (encLists R_J.labels) *
      Assn.list (inPos + R_J.encode.length) W_J.encode := by
    rw [Assn.list_append, hR_enc, Assn.list_append]
    have haddr : inPos + R_J.graph.encode.length = inPos + 2 + R_J.graph.m + R_J.graph.m := by wr_omega
    rw [haddr, ← hR_enc]
  sep_step -- inPos := mem[inPosCell]
  sep_apply hsplit_in
  sep_step -- rN_J := mem[inPos]
  have hrN_eq : rN_J = R_J.graph.n := by rw [‹rN_J = _›]; rfl
  subst hrN_eq
  sep_step -- rM_J := mem[inPos + 1]
  have hrM_eq : rM_J = R_J.graph.m := by rw [‹rM_J = _›]; rfl
  subst hrM_eq
  sep_step from R_J.labels -- wJPtr := skipEncP(...)
  have hwJ_eq : wJPtr = inPos + R_J.encode.length := by rw [‹wJPtr = _›]; wr_omega
  subst hwJ_eq
  sep_apply (show Assn.list inPos R_J.graph.encode *
      Assn.list (inPos + 2 + R_J.graph.m + R_J.graph.m) (encLists R_J.labels) =
      Assn.list inPos R_J.encode by
    rw [hR_enc, Assn.list_append, show inPos + R_J.graph.encode.length = inPos + 2 + R_J.graph.m + R_J.graph.m by wr_omega])
  sep_step -- rLen := wJPtr - inPos
  have hrLen_eq : rLen = R_J.encode.length := by wr_omega
  subst hrLen_eq
  have hneed_def : liftEntryOutNeed gl.G.n R_J =
      R_J.encode.length + (2 * (1 + R_J.graph.n + gl.G.n) + (1 + R_J.graph.m)) := rfl
  have hR_le_out : R_J.encode.length ≤ outCap := by wr_omega
  wr_set wOutCap := 2 * (1 + R_J.graph.n + gl.G.n) + (1 + R_J.graph.m)
  sep_apply (block_split3 (a := outPos) (s1 := R_J.encode.length) (s2 := wOutCap) (cap := outCap) (by wr_omega))
  refine se_unpack_block
    (pre := [liftGlueMem gl gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr,
      inPosCell ↦ inPos, Assn.list inPos R_J.encode, Assn.list (inPos + R_J.encode.length) W_J.encode])
    (post := [Assn.block (outPos + R_J.encode.length) wOutCap,
      Assn.block (outPos + R_J.encode.length + wOutCap) (outCap - R_J.encode.length - wOutCap),
      Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
        trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)]) fun dst0 hdst0 => ?_
  sep_step from (R_J.encode, dst0) -- x := copyP(...)
  unfold liftWorkB at hB_lt_w; unfold liftWorkC at hC_lt_w
  sep_step -- szB := ...
  have hszB : szB = liftWorkB gl.G.n R_J.graph.m trCap eCap := by rw [‹szB = _›]; unfold liftWorkB; wr_omega
  subst hszB
  sep_step -- szC := ...
  have hszC : szC = liftWorkC gl.c R_J.graph.m trCap := by rw [‹szC = _›]; unfold liftWorkC; wr_omega
  subst hszC
  wr_set wSzCur := liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c R_J.graph.n R_J.graph.m
    trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap
  wr_set wSzMax := liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
    trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap
  sep_apply (show Assn.block workBuf wSzMax =
      Assn.block workBuf wSzCur * Assn.block (workBuf + wSzCur) (wSzMax - wSzCur) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hwork_mono])
  sep_apply (show liftGlueMem gl gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
      portsOffPtr portsDataPtr repNPtr repPrivOffPtr
      origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr =
      Assn.list gPtr gl.G.encode *
      Assn.list uPtr gl.uList * Assn.list vOwnerPtr gl.vOwner *
      Assn.list eSupPtr gl.eSup * Assn.list eOrigPtr gl.eOrig *
      Assn.list eLocUPtr gl.eLocU * Assn.list eLocVPtr gl.eLocV *
      Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
      Assn.list repNPtr gl.repN * Assn.list repPrivOffPtr gl.repPrivOff *
      Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
      Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
      Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn from rfl)
  have honePre : LiftOneWitnessPre w gl X_J R_J W_J trCap jnCap eCap wOutCap
      gPtr (inPos + R_J.encode.length) uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
      portsOffPtr portsDataPtr repNPtr repPrivOffPtr
      origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
      (outPos + R_J.encode.length) workBuf :=
    ⟨hXJ_lt, hRJ, hRJ_det, hWJ, htrCap, hjnCap, heCapTot, le_rfl, hEntW,
     hgW, by wr_omega, huW, hvoW, hesW, heoW, heluW, helvW, hpoW, hpdW, hrnW, hrpoW,
     hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW, by wr_omega, by wr_omega,
     h2nnW, hgmW, h2gW, h2eW, h2trW, h2jnW, hctW, by wr_omega, by wr_omega, by wr_omega,
     hjN2W, hjM2W, hwJ2W, hwCapW⟩
  sep_step from (gl, X_J, R_J, W_J, trCap, jnCap, eCap, wOutCap) -- outEnd := oneWitP(...)
  sep_apply (show Assn.list gPtr gl.G.encode *
      Assn.list uPtr gl.uList * Assn.list vOwnerPtr gl.vOwner *
      Assn.list eSupPtr gl.eSup * Assn.list eOrigPtr gl.eOrig *
      Assn.list eLocUPtr gl.eLocU * Assn.list eLocVPtr gl.eLocV *
      Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
      Assn.list repNPtr gl.repN * Assn.list repPrivOffPtr gl.repPrivOff *
      Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
      Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
      Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn =
      liftGlueMem gl gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
      portsOffPtr portsDataPtr repNPtr repPrivOffPtr
      origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr from rfl)
  sep_apply (show Assn.block workBuf wSzCur * Assn.block (workBuf + wSzCur) (wSzMax - wSzCur) =
      Assn.block workBuf wSzMax by rw [← Assn.block_add, Nat.add_sub_cancel' hwork_mono])
  sep_step from W_J -- nextIn := skipWitP(wJPtr)
  sep_step -- mem[inPosCell] := nextIn
  sep_apply (show Assn.list inPos R_J.encode * Assn.list (inPos + R_J.encode.length) W_J.encode =
      Assn.list inPos (R_J.encode ++ W_J.encode) by rw [Assn.list_append])
  sep_apply (show Assn.list outPos R_J.encode * Assn.list (outPos + R_J.encode.length) W_G.encode =
      Assn.list outPos (R_J.encode ++ W_G.encode) by rw [Assn.list_append])
  have hWG_le : W_G.encode.length ≤ wOutCap := ‹W_G.encode.length ≤ wOutCap›
  have hmerge_out : Assn.block (outPos + R_J.encode.length + W_G.encode.length) (wOutCap - W_G.encode.length) *
      Assn.block (outPos + R_J.encode.length + wOutCap) (outCap - R_J.encode.length - wOutCap) =
      Assn.block (outPos + (R_J.encode ++ W_G.encode).length) (outCap - (R_J.encode ++ W_G.encode).length) := by
    rw [List.length_append]; exact block_merge_rem hWG_le (by wr_omega)
  sep_apply hmerge_out
  unfold liftOneTableEntryCost skipWitnessCost
  sep_step -- return outEnd
  rw [hlbl_len, hbr_len, htr_len]; push_cast; wr_omega

/-! ## Section 3: Full table-lifting loop (`liftFolioTableProg`, Lemma 14.2) -/

/-- Total output buffer words sufficient to lift all entries of `entries_J`. -/
def liftEntriesOutNeed (gN : ℕ) (entries_J : List (ConcreteRow × RowWitness)) : ℕ :=
  (entries_J.map fun e => liftEntryOutNeed gN e.1).sum

lemma liftEntriesOutNeed_drop_eq {gN : ℕ} {entries_J : List (ConcreteRow × RowWitness)}
    {k : ℕ} (hk : k < entries_J.length) :
    liftEntriesOutNeed gN (entries_J.drop k) =
      liftEntryOutNeed gN (entries_J[k]'hk).1 + liftEntriesOutNeed gN (entries_J.drop (k + 1)) := by
  unfold liftEntriesOutNeed
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons]

private lemma encodeFolioTable_split {entries : List (ConcreteRow × RowWitness)}
    {k : ℕ} (hk : k < entries.length) :
    encodeFolioTable entries =
      (entries.length :: (entries.take k).flatMap fun p => p.1.encode ++ p.2.encode) ++
      ((entries[k]'hk).1.encode ++ (entries[k]'hk).2.encode) ++
      ((entries.drop (k + 1)).flatMap fun p => p.1.encode ++ p.2.encode) := by
  unfold encodeFolioTable
  have hsplit : entries = entries.take k ++ [entries[k]'hk] ++ entries.drop (k + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  conv_lhs => rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  simp [List.cons_append, List.append_assoc]

/-- Lifts an entire encoded detail-`d` folio table `encodeFolioTable entries_J` on `(J, X_J)` to
`encodeFolioTable entries_G` on `(G, X_G)` using strictly ONE local read per used piece per
witness and ZERO reads on unused pieces. -/
wram_def liftFolioTableProg (oneEntryP : ℕ)
    (gPtr, tblJPtr, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr, eLocUPtr, eLocVPtr,
     portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
     origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
     tblOutPtr, inPosCell, workBuf, trCap, jnCap, eCap, maxA, maxRepN, wLocCap, p1Sz, p2Sz, szA) {
  numE := mem[tblJPtr]
  mem[tblOutPtr] := numE
  mem[inPosCell] := tblJPtr + 1
  outPos := tblOutPtr + 1
  k := 0
  while k < numE {
    outPos := oneEntryP(gPtr, inPosCell, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
      eLocUPtr, eLocVPtr, portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
      origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
      outPos, workBuf, trCap, jnCap, eCap, maxA, maxRepN, wLocCap, p1Sz, p2Sz, szA)
    k := k + 1
  }
  return outPos
}

def LiftFolioTablePre (w : ℕ) (gl : GlueLayout) (X_J : List ℕ) (hXJ_nd : X_J.Nodup)
    (entries_J : List (ConcreteRow × RowWitness))
    (rNCap rMCap trCap jnCap eCap tblOutCap : ℕ)
    (gPtr tblJPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
     portsOffPtr portsDataPtr repNPtr repPrivOffPtr
     origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
     tblOutPtr inPosCell workBuf : ℕ) : Prop :=
  (∀ v ∈ X_J, v < gl.uList.length) ∧
  IsFolioTable gl.CG.J X_J hXJ_nd gl.d entries_J ∧
  (∀ e ∈ entries_J,
    e.1.graph.n ≤ rNCap ∧ e.1.graph.m ≤ rMCap ∧
    (encLists e.2.branchTrees).length ≤ trCap ∧ e.1.graph.m ≤ jnCap ∧
    (encLists e.2.branchTrees).length + start gl.tblFn gl.c ≤ eCap) ∧
  1 + liftEntriesOutNeed gl.G.n entries_J ≤ tblOutCap ∧
  (∀ fi : Fin gl.c, (∀ e ∈ gl.entries fi, e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
    (gl.entries fi).length + 2 < 2 ^ w) ∧
  gPtr + gl.G.encode.length < 2 ^ w ∧
  tblJPtr + (encodeFolioTable entries_J).length < 2 ^ w ∧
  entries_J.length + 2 < 2 ^ w ∧
  inPosCell + 1 < 2 ^ w ∧
  uPtr + gl.uList.length < 2 ^ w ∧ vOwnerPtr + gl.CG.J.n < 2 ^ w ∧
  eSupPtr + gl.CG.J.m < 2 ^ w ∧ eOrigPtr + gl.CG.J.m < 2 ^ w ∧
  eLocUPtr + gl.CG.J.m < 2 ^ w ∧ eLocVPtr + gl.CG.J.m < 2 ^ w ∧
  portsOffPtr + (gl.c + 1) < 2 ^ w ∧ portsDataPtr + start gl.portsFn gl.c < 2 ^ w ∧
  repNPtr + gl.c < 2 ^ w ∧ repPrivOffPtr + gl.c < 2 ^ w ∧
  origVOffPtr + (gl.c + 1) < 2 ^ w ∧ origVDataPtr + start gl.origVFn gl.c < 2 ^ w ∧
  origEOffPtr + (gl.c + 1) < 2 ^ w ∧ origEDataPtr + start gl.origEFn gl.c < 2 ^ w ∧
  tblOffPtr + (gl.c + 1) < 2 ^ w ∧ tblDataPtr + start gl.tblFn gl.c < 2 ^ w ∧
  tblOutPtr + tblOutCap < 2 ^ w ∧
  workBuf + liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
    trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap < 2 ^ w ∧
  2 * gl.maxRepN * gl.maxRepN + 4 < 2 ^ w ∧
  gl.G.m * 2 + 4 < 2 ^ w ∧ 2 * gl.G.n + 2 < 2 ^ w ∧ 2 * eCap + 4 < 2 ^ w ∧
  2 * trCap + 4 < 2 ^ w ∧ 2 * jnCap + 4 < 2 ^ w ∧
  gl.c + 1 + trCap + 2 < 2 ^ w ∧ gl.c + 1 + rMCap + 2 < 2 ^ w ∧
  rNCap + 1 + gl.G.n + 2 < 2 ^ w ∧ rNCap + 1 + eCap + 2 < 2 ^ w ∧
  gl.CG.J.n + 2 < 2 ^ w ∧ gl.CG.J.m + 2 < 2 ^ w ∧
  (encodeFolioTable entries_J).length + 2 < 2 ^ w ∧ gl.wLocCap + 2 < 2 ^ w

def liftFolioTableSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × List (ConcreteRow × RowWitness) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gl, X_J, entries_J, rNCap, rMCap, trCap, jnCap, eCap, tblOutCap) args =>
    ⨆ (gPtr : ℕ) (tblJPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ) (tblOutPtr : ℕ) (inPosCell : ℕ) (workBuf : ℕ),
    ⌜args = [gPtr, tblJPtr, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr, eLocUPtr, eLocVPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        tblOutPtr, inPosCell, workBuf, trCap, jnCap, eCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap,
        pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap,
        liftWorkA gl.CG.J.n gl.G.n gl.c] ∧
      ∃ hXJ_nd : X_J.Nodup,
        LiftFolioTablePre w gl X_J hXJ_nd entries_J rNCap rMCap trCap jnCap eCap tblOutCap
          gPtr tblJPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
          portsOffPtr portsDataPtr repNPtr repPrivOffPtr
          origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
          tblOutPtr inPosCell workBuf⌝ *
    liftGlueMem gl gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
      portsOffPtr portsDataPtr repNPtr repPrivOffPtr
      origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr *
    Assn.list tblJPtr (encodeFolioTable entries_J) *
    Assn.block tblOutPtr tblOutCap *
    Assn.block inPosCell 1 *
    Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
      trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)
  post := fun (gl, X_J, entries_J, rNCap, rMCap, trCap, jnCap, eCap, tblOutCap) args outEnd =>
    ⨆ (gPtr : ℕ) (tblJPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ) (tblOutPtr : ℕ) (inPosCell : ℕ) (workBuf : ℕ)
      (entries_G : List (ConcreteRow × RowWitness)),
    ⌜args = [gPtr, tblJPtr, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr, eLocUPtr, eLocVPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        tblOutPtr, inPosCell, workBuf, trCap, jnCap, eCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap,
        pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap,
        liftWorkA gl.CG.J.n gl.G.n gl.c] ∧
      outEnd = tblOutPtr + (encodeFolioTable entries_G).length ∧
      (encodeFolioTable entries_G).length ≤ tblOutCap ∧
      entries_G.map Prod.fst = entries_J.map Prod.fst ∧
      (∀ e ∈ entries_G, e.2.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) e.1)⌝ *
    liftGlueMem gl gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
      portsOffPtr portsDataPtr repNPtr repPrivOffPtr
      origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr *
    Assn.list tblJPtr (encodeFolioTable entries_J) *
    Assn.list tblOutPtr (encodeFolioTable entries_G) *
    Assn.block (tblOutPtr + (encodeFolioTable entries_G).length) (tblOutCap - (encodeFolioTable entries_G).length) *
    Assn.block inPosCell 1 *
    Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
      trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)

def liftFolioTableCost (gl : GlueLayout) (entries_J : List (ConcreteRow × RowWitness)) (eCap : ℕ) : ℕ :=
  (entries_J.map fun e => liftOneTableEntryCost gl e.1 e.2 eCap + 50).sum + 120

private lemma drop_cost_eq {gl : GlueLayout} {entries_J : List (ConcreteRow × RowWitness)} {eCap k : ℕ}
    (hk : k < entries_J.length) :
    ((entries_J.drop k).map fun e => liftOneTableEntryCost gl e.1 e.2 eCap + 50).sum =
      liftOneTableEntryCost gl (entries_J[k]'hk).1 (entries_J[k]'hk).2 eCap + 50 +
      ((entries_J.drop (k + 1)).map fun e => liftOneTableEntryCost gl e.1 e.2 eCap + 50).sum := by
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons]

theorem liftFolioTable_meets {w : ℕ} {prog : Program} {f oneEntryP : ℕ}
    (hp : prog.procs[f]? = some (liftFolioTableProg oneEntryP))
    (hone : Meets w prog oneEntryP ((liftOneTableEntrySpec w).withCost fun x _ =>
      liftOneTableEntryCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1)) :
    Meets w prog f ((liftFolioTableSpec w).withCost fun x _ =>
      liftFolioTableCost x.1 x.2.2.1 x.2.2.2.2.2.2.2.1) := by
  sep_enter ⟨gl, X_J, entries_J, rNCap, rMCap, trCap, jnCap, eCap, tblOutCap⟩ with hpreEx
  obtain ⟨hXJ_nd, hpre⟩ := hpreEx
  rcases hpre with ⟨hXJ_lt, hTblJ, hEntCap, houtNeed, hEntW, hgW, htblJW, hnumEW, hicW,
    huW, hvoW, hesW, heoW, heluW, helvW, hpoW, hpdW, hrnW, hrpoW,
    hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW, houtW, hworkW,
    h2nnW, hgmW, h2gW, h2eW, h2trW, h2jnW, hctW, hcmW, hrnbW, hrneW, hjN2W, hjM2W, htblJ2W, hwCapW⟩
  have hw1 : 1 < 2 ^ w := by wr_omega
  have htblJ_pos : 0 < (encodeFolioTable entries_J).length := by simp [encodeFolioTable]
  have houtCap_pos : 1 ≤ tblOutCap := by wr_omega
  sep_step -- numE := mem[tblJPtr]
  have hnumE_eq : numE = entries_J.length := by rw [‹numE = _›]; rfl
  subst hnumE_eq
  sep_apply (show Assn.block tblOutPtr tblOutCap =
      Assn.block tblOutPtr 1 * Assn.block (tblOutPtr + 1) (tblOutCap - 1) by
    rw [← Assn.block_add, Nat.add_sub_of_le houtCap_pos])
  refine se_unpack_block
    (pre := [liftGlueMem gl gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr,
      Assn.list tblJPtr (encodeFolioTable entries_J)])
    (post := [Assn.block (tblOutPtr + 1) (tblOutCap - 1), Assn.block inPosCell 1,
      Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
        trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)]) fun cOut hcOut => ?_
  rcases cOut with _ | ⟨vOut, _ | _⟩ <;> simp at hcOut
  simp only [Assn.list_singleton]
  sep_step -- mem[tblOutPtr] := numE
  refine se_unpack_block
    (pre := [liftGlueMem gl gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr,
      Assn.list tblJPtr (encodeFolioTable entries_J), tblOutPtr ↦ entries_J.length,
      Assn.block (tblOutPtr + 1) (tblOutCap - 1)])
    (post := [Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
        trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)]) fun cIn hcIn => ?_
  rcases cIn with _ | ⟨vIn, _ | _⟩ <;> simp at hcIn
  simp only [Assn.list_singleton]
  sep_step -- mem[inPosCell] := tblJPtr + 1
  sep_step -- outPos := tblOutPtr + 1
  sep_step -- k := 0
  sep_apply (show (tblOutPtr ↦ entries_J.length) = Assn.list tblOutPtr [entries_J.length] by simp)
  sep_apply (show (inPosCell ↦ (tblJPtr + 1)) = (inPosCell ↦ (tblJPtr + folioTableOff entries_J 0)) by
    rw [folioTableOff_zero])
  -- initial output buffer capacity fits the remaining entries
  have houtNeed0 : (List.flatMap (fun p : ConcreteRow × RowWitness => p.1.encode ++ p.2.encode) []).length +
      1 + liftEntriesOutNeed gl.G.n (List.drop 0 entries_J) ≤ tblOutCap := by
    simpa using houtNeed
  sep_while
    (fun (st : ℕ × List (ConcreteRow × RowWitness)) =>
      let k := st.1; let entriesG := st.2
      let outPref := entries_J.length :: entriesG.flatMap fun p => p.1.encode ++ p.2.encode
      ⟨[gPtr, tblJPtr, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr, eLocUPtr, eLocVPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        tblOutPtr, inPosCell, workBuf, trCap, jnCap, eCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap,
        pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap,
        liftWorkA gl.CG.J.n gl.G.n gl.c,
        entries_J.length, tblOutPtr + outPref.length, k],
       k ≤ entries_J.length ∧
         entriesG.map Prod.fst = (entries_J.take k).map Prod.fst ∧
         (∀ e ∈ entriesG, e.2.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) e.1) ∧
         outPref.length + liftEntriesOutNeed gl.G.n (entries_J.drop k) ≤ tblOutCap,
       ((entries_J.drop k).map fun e => liftOneTableEntryCost gl e.1 e.2 eCap + 50).sum + 40,
       [liftGlueMem gl gPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
          portsOffPtr portsDataPtr repNPtr repPrivOffPtr
          origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr,
        Assn.list tblJPtr (encodeFolioTable entries_J),
        inPosCell ↦ (tblJPtr + folioTableOff entries_J k),
        Assn.list tblOutPtr outPref,
        Assn.block (tblOutPtr + outPref.length) (tblOutCap - outPref.length),
        Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c rNCap rMCap
          trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)]⟩)
    (fun st => entries_J.length - st.1)
    from (0, [])
    with ⟨k, entriesG⟩
  · have hk : k < entries_J.length := by wr_omega
    wr_set e := entries_J[k]'hk
    have he_mem : e ∈ entries_J := List.getElem_mem hk
    have he_val := hTblJ.1 e he_mem
    have he_cap := hEntCap e he_mem
    wr_set inPre := entries_J.length :: (entries_J.take k).flatMap fun p => p.1.encode ++ p.2.encode
    wr_set inSuf := (entries_J.drop (k + 1)).flatMap fun p => p.1.encode ++ p.2.encode
    have hinPre_len : inPre.length = folioTableOff entries_J k := by simp [inPre, folioTableOff]; wr_omega
    have htbl_split : Assn.list tblJPtr (encodeFolioTable entries_J) =
        Assn.list tblJPtr inPre *
        Assn.list (tblJPtr + folioTableOff entries_J k) (e.1.encode ++ e.2.encode) *
        Assn.list (tblJPtr + folioTableOff entries_J k + (e.1.encode ++ e.2.encode).length) inSuf := by
      rw [encodeFolioTable_split hk, Assn.list_append, Assn.list_append, List.length_append]
      change Assn.list tblJPtr inPre * Assn.list (tblJPtr + inPre.length) (e.1.encode ++ e.2.encode) *
        Assn.list (tblJPtr + (inPre.length + (e.1.encode ++ e.2.encode).length)) inSuf = _
      rw [hinPre_len, Nat.add_assoc]
    have htbl_len_eq : (encodeFolioTable entries_J).length =
        folioTableOff entries_J k + e.1.encode.length + e.2.encode.length + inSuf.length := by
      rw [encodeFolioTable_split hk, List.length_append, List.length_append, List.length_append]
      change inPre.length + (e.1.encode.length + e.2.encode.length) + inSuf.length = _
      rw [hinPre_len]; wr_omega
    sep_apply htbl_split
    wr_set outPref := entries_J.length :: entriesG.flatMap fun p => p.1.encode ++ p.2.encode
    have houtPref_len : outPref.length = (entriesG.flatMap fun p => p.1.encode ++ p.2.encode).length + 1 := rfl
    have hdrop_need : liftEntriesOutNeed gl.G.n (entries_J.drop k) =
        liftEntryOutNeed gl.G.n e.1 + liftEntriesOutNeed gl.G.n (entries_J.drop (k + 1)) :=
      liftEntriesOutNeed_drop_eq (gN := gl.G.n) hk
    have honePre : LiftOneEntryPre w gl X_J e.1 e.2 rNCap rMCap trCap jnCap eCap (tblOutCap - outPref.length)
        gPtr inPosCell (tblJPtr + folioTableOff entries_J k)
        uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
        (tblOutPtr + outPref.length) workBuf :=
      ⟨hXJ_lt, he_val.1, he_val.2.1, he_val.2.2, he_cap.1, he_cap.2.1, he_cap.2.2.1, he_cap.2.2.2.1,
       he_cap.2.2.2.2, by wr_omega, hEntW, hgW, hicW, by wr_omega,
       huW, hvoW, hesW, heoW, heluW, helvW, hpoW, hpdW, hrnW, hrpoW,
       hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW, by wr_omega, hworkW,
       h2nnW, hgmW, h2gW, h2eW, h2trW, h2jnW, hctW, hcmW, hrnbW, hrneW, hjN2W, hjM2W, by wr_omega, hwCapW⟩
    sep_apply (show Assn.block (tblOutPtr + ((entriesG.flatMap fun p => p.1.encode ++ p.2.encode).length + 1))
        (tblOutCap - ((entriesG.flatMap fun p => p.1.encode ++ p.2.encode).length + 1)) =
        Assn.block (tblOutPtr + outPref.length) (tblOutCap - outPref.length) by rw [houtPref_len])
    sep_step from (gl, X_J, e.1, e.2, tblJPtr + folioTableOff entries_J k, rNCap, rMCap, trCap, jnCap, eCap, tblOutCap - outPref.length) -- oneEntryP
    sep_apply htbl_split.symm
    wr_set entriesG' := entriesG ++ [(e.1, W_G)]
    have houtPref_next : (entries_J.length :: entriesG'.flatMap fun p => p.1.encode ++ p.2.encode) =
        outPref ++ (e.1.encode ++ W_G.encode) := by
      simp [entriesG', outPref, List.flatMap_append]
    sep_apply (show Assn.list tblOutPtr outPref *
        Assn.list (tblOutPtr + outPref.length) (e.1.encode ++ W_G.encode) =
        Assn.list tblOutPtr (entries_J.length :: entriesG'.flatMap fun p => p.1.encode ++ p.2.encode) by
      rw [houtPref_next, Assn.list_append tblOutPtr outPref])
    have hlen_next : (entries_J.length :: entriesG'.flatMap fun p => p.1.encode ++ p.2.encode).length =
        outPref.length + (e.1.encode ++ W_G.encode).length := by rw [houtPref_next, List.length_append]
    sep_apply (show Assn.block (tblOutPtr + outPref.length + (e.1.encode ++ W_G.encode).length)
        (tblOutCap - outPref.length - (e.1.encode ++ W_G.encode).length) =
        Assn.block (tblOutPtr + (entries_J.length :: entriesG'.flatMap fun p => p.1.encode ++ p.2.encode).length)
          (tblOutCap - (entries_J.length :: entriesG'.flatMap fun p => p.1.encode ++ p.2.encode).length) by
      rw [hlen_next, ← Nat.add_assoc, Nat.sub_sub])
    sep_apply (show (inPosCell ↦ (tblJPtr + folioTableOff entries_J k + e.1.encode.length + e.2.encode.length)) =
        (inPosCell ↦ (tblJPtr + folioTableOff entries_J (k + 1))) by
      rw [folioTableOff_succ entries_J hk]; dsimp only [e]; congr 1; wr_omega)
    have hrows_next : entriesG'.map Prod.fst = (entries_J.take (k + 1)).map Prod.fst := by
      simp only [entriesG', List.map_append, List.map_singleton, hinv_1,
        List.take_succ_eq_append_getElem hk]; rfl
    have hval_next : ∀ x ∈ entriesG', x.2.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) x.1 := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hinv_2 x h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ‹W_G.IsValid _ _ _›
    have hrem_next : (entries_J.length :: entriesG'.flatMap fun p => p.1.encode ++ p.2.encode).length +
        liftEntriesOutNeed gl.G.n (entries_J.drop (k + 1)) ≤ tblOutCap := by
      have := ‹(e.1.encode ++ W_G.encode).length ≤ liftEntryOutNeed gl.G.n e.1›
      simp only [List.length_cons] at hlen_next ⊢; wr_omega
    have hout_next : outPos = tblOutPtr + ((entriesG'.flatMap fun p => p.1.encode ++ p.2.encode).length + 1) := by
      rw [‹outPos = _›]; simp only [List.length_cons] at hlen_next ⊢; wr_omega
    sep_step -- k := k + 1
    · have hdc : ((entries_J.drop k).map fun p => liftOneTableEntryCost gl p.1 p.2 eCap + 50).sum =
          liftOneTableEntryCost gl e.1 e.2 eCap + 50 +
          ((entries_J.drop (k + 1)).map fun p => liftOneTableEntryCost gl p.1 p.2 eCap + 50).sum :=
        drop_cost_eq (gl := gl) (eCap := eCap) hk
      have hdcZ : (((entries_J.drop k).map fun p => liftOneTableEntryCost gl p.1 p.2 eCap + 50).sum : ℤ) =
          (liftOneTableEntryCost gl e.1 e.2 eCap : ℤ) + 50 +
          (((entries_J.drop (k + 1)).map fun p => liftOneTableEntryCost gl p.1 p.2 eCap + 50).sum : ℤ) := by
        exact_mod_cast hdc
      push_cast at hdcZ ⊢; wr_linarith
  · have hkeq : k = entries_J.length := by wr_omega
    subst hkeq
    have hrows_full : entriesG.map Prod.fst = entries_J.map Prod.fst := by simpa using hinv_1
    have hlenG : entriesG.length = entries_J.length := by
      have h := congrArg List.length hrows_full; simpa using h
    have henc_eq : (entries_J.length :: entriesG.flatMap fun p => p.1.encode ++ p.2.encode) =
        encodeFolioTable entriesG := by rw [← hlenG]; rfl
    sep_apply (show Assn.list tblOutPtr (entries_J.length :: entriesG.flatMap fun p => p.1.encode ++ p.2.encode) =
        Assn.list tblOutPtr (encodeFolioTable entriesG) by rw [henc_eq])
    sep_apply (show Assn.block (tblOutPtr + (entries_J.length :: entriesG.flatMap fun p => p.1.encode ++ p.2.encode).length)
          (tblOutCap - (entries_J.length :: entriesG.flatMap fun p => p.1.encode ++ p.2.encode).length) =
        Assn.block (tblOutPtr + (encodeFolioTable entriesG).length)
          (tblOutCap - (encodeFolioTable entriesG).length) by rw [henc_eq])
    sep_apply (show (inPosCell ↦ (tblJPtr + folioTableOff entries_J entries_J.length)) ≤
        Assn.block inPosCell 1 by
      simpa using (Assn.list_le_block (a := inPosCell) (l := [tblJPtr + folioTableOff entries_J entries_J.length]) rfl))
    have henc_le : (encodeFolioTable entriesG).length ≤ tblOutCap := by
      rw [← henc_eq]; simp only [List.length_cons] at hinv_3 ⊢; wr_omega
    sep_step -- return outPos
  · simp only [List.drop_zero, liftFolioTableCost]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by push_cast; wr_linarith))
  · simp

/-! ## Section 4: Deterministic linkable module `liftMod` (Lemma 14.2) -/

/-- Deterministic linkable module containing all Lemma 14.2 lifting procedures (`LiftAlgoParts`
through `LiftAlgo`). Expects `fill`, `copy`, `adjBuild`, `rm_skipEncLists`, `rm_tableLookup`,
`rm_extractLocalRow`, and `rm_trimBranchTree` from the shared modules. -/
def liftMod : Module String := ⟨[
  ("rm_markUsed", fun _ => markUsedProg),
  ("rm_pushPair", fun _ => pushPairProg),
  ("rm_pushVertPair", fun idx => pushVertPairProg (idx "rm_pushPair")),
  ("rm_scanOneBranchVerts", fun idx => scanOneBranchVertsProg (idx "rm_pushVertPair") (idx "rm_markUsed")),
  ("rm_scanOneBranchTrees", fun idx => scanOneBranchTreesProg (idx "rm_markUsed") (idx "rm_pushPair")),
  ("rm_scanJoinEdges", fun idx => scanJoinEdgesProg (idx "rm_markUsed") (idx "rm_pushPair")),
  ("rm_scanAllBranchVerts", fun idx => scanAllBranchVertsProg (idx "rm_scanOneBranchVerts")),
  ("rm_scanAllBranchTrees", fun idx => scanAllBranchTreesProg (idx "rm_scanOneBranchTrees")),
  ("rm_fillBrOfLoc", fun _ => fillBrOfLocProg),
  ("rm_extractLocalEdgePairs", fun _ => extractLocalEdgePairsProg),
  ("rm_extractLocalJoinPairs", fun _ => extractLocalJoinPairsProg),
  ("rm_applyOneLocalBranch", fun idx => applyOneLocalBranchProg (idx "rm_pushVertPair")),
  ("rm_applyOneLocalTree", fun idx => applyOneLocalTreeProg (idx "rm_pushPair")),
  ("rm_findEdgeIdx", fun _ => findEdgeIdxProg),
  ("rm_applyLocalBranches", fun idx => applyLocalBranchesProg (idx "rm_applyOneLocalBranch")),
  ("rm_applyLocalTrees", fun idx => applyLocalTreesProg (idx "rm_applyOneLocalTree")),
  ("rm_applyLocalJoins", fun idx => applyLocalJoinsProg (idx "rm_findEdgeIdx")),
  ("rm_emitEncListsFromCSR", fun idx => emitEncListsFromCSRProg (idx "copy")),
  ("rm_emitTrimmedTrees", fun idx => emitTrimmedTreesProg (idx "rm_trimBranchTree")),
  ("rm_emitTrimmedWitness", fun idx => emitTrimmedWitnessProg (idx "rm_emitEncListsFromCSR")
    (idx "rm_emitTrimmedTrees") (idx "copy")),
  ("rm_liftOnePieceP1FillBr", fun idx => liftOnePieceP1FillBrProg (idx "rm_fillBrOfLoc")),
  ("rm_liftOnePieceP1ExtPairs", fun idx => liftOnePieceP1ExtPairsProg (idx "rm_extractLocalEdgePairs")
    (idx "rm_extractLocalJoinPairs")),
  ("rm_liftOnePieceP1Prep", fun idx => liftOnePieceP1PrepProg (idx "rm_liftOnePieceP1FillBr")
    (idx "rm_liftOnePieceP1ExtPairs")),
  ("rm_liftOnePieceP1RunExt", fun idx => liftOnePieceP1RunExtProg (idx "rm_extractLocalRow")),
  ("rm_liftOnePieceP1", fun idx => liftOnePieceP1Prog (idx "rm_liftOnePieceP1Prep")
    (idx "rm_liftOnePieceP1RunExt")),
  ("rm_liftOnePieceP2Lookup", fun idx => liftOnePieceP2LookupProg (idx "rm_tableLookup")),
  ("rm_liftOnePieceP2BrTr", fun idx => liftOnePieceP2BrTrProg (idx "rm_skipEncLists")
    (idx "rm_applyLocalBranches") (idx "rm_applyLocalTrees")),
  ("rm_liftOnePieceP2Joins", fun idx => liftOnePieceP2JoinsProg (idx "rm_applyLocalJoins")),
  ("rm_liftOnePieceP2", fun idx => liftOnePieceP2Prog (idx "rm_liftOnePieceP2Lookup")
    (idx "rm_liftOnePieceP2BrTr") (idx "rm_liftOnePieceP2Joins")),
  ("rm_liftOnePiece", fun idx => liftOnePieceProg (idx "rm_liftOnePieceP1") (idx "rm_liftOnePieceP2")),
  ("rm_liftUsedPiecesLoop", fun idx => liftUsedPiecesLoopProg (idx "rm_liftOnePiece")),
  ("rm_buildCSRFromBlock", fun idx => buildCSRFromBlockProg (idx "fill") (idx "adjBuild")),
  ("rm_liftPhase1Init", fun idx => liftPhase1InitProg (idx "fill")),
  ("rm_liftPhase1Scan", fun idx => liftPhase1ScanProg (idx "rm_liftPhase1Init")
    (idx "rm_scanAllBranchVerts") (idx "rm_scanAllBranchTrees") (idx "rm_scanJoinEdges")),
  ("rm_liftWitnessPhase1", fun idx => liftWitnessPhase1Prog (idx "rm_liftPhase1Scan")
    (idx "rm_buildCSRFromBlock")),
  ("rm_liftWitnessPhase2Emit", fun idx => liftWitnessPhase2EmitProg (idx "fill")
    (idx "rm_buildCSRFromBlock") (idx "rm_emitTrimmedWitness")),
  ("rm_liftWitnessPhase2", fun idx => liftWitnessPhase2Prog (idx "rm_liftUsedPiecesLoop")
    (idx "rm_liftWitnessPhase2Emit")),
  ("rm_liftOneWitnessP1Wrap", fun idx => liftOneWitnessP1WrapProg (idx "rm_liftWitnessPhase1")),
  ("rm_liftOneWitnessP2Wrap", fun idx => liftOneWitnessP2WrapProg (idx "rm_liftWitnessPhase2")),
  ("rm_liftOneWitness", fun idx => liftOneWitnessProg (idx "rm_liftOneWitnessP1Wrap")
    (idx "rm_liftOneWitnessP2Wrap")),
  ("rm_skipWitness", fun idx => skipWitnessProg (idx "rm_skipEncLists")),
  ("rm_liftOneTableEntry", fun idx => liftOneTableEntryProg (idx "rm_skipEncLists") (idx "copy")
    (idx "rm_liftOneWitness") (idx "rm_skipWitness")),
  ("rm_liftFolioTable", fun idx => liftFolioTableProg (idx "rm_liftOneTableEntry"))
]⟩

theorem liftMod_noRand : liftMod.NoRand := by
  unfold liftMod; wram_no_rand

end MinorDecomp
