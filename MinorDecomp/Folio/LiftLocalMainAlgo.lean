module

public import MinorDecomp.Folio.LiftLocalEmitAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Decomposed `rm_extractLocalRow` Wrapper and Linkable Module (`LiftLocalMainAlgo`)

Composes `buildTrMatProg`, `findLocalPartsProg`, `collectPadPortsProg`, `emitLocalEdgesProg`, and
`emitLocalLabelsProg` in two flat phases (`extractLocalRowPhase1Prog`, `extractLocalRowPhase2Prog`)
into `extractLocalRowDecompProg` satisfying `extractLocalRowSpec`, and exports the deterministic
linkable module `liftLocalDecompMod`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Phase 1 (`buildTrMat` + `findLocalParts` + `collectPadPorts`) -/

def phase1PostProp (a_i n_i rN_J : ℕ) (brOfLoc : List ℕ) (trEdges : List (ℕ × ℕ))
    (numParts : ℕ) (partOf partBranch padPorts : List ℕ) : Prop :=
  numParts = partBranch.length ∧ numParts ≤ n_i ∧ partOf.length = n_i ∧
  (∀ idx < numParts, partBranch.getD idx 0 < rN_J) ∧
  (∀ u < n_i, (partOf.getD u n_i < numParts ↔ brOfLoc.getD u rN_J < rN_J) ∧
    (partOf.getD u n_i < numParts ∨ partOf.getD u n_i = n_i)) ∧
  (∀ u < n_i, partOf.getD u n_i < numParts → partBranch.getD (partOf.getD u n_i) 0 = brOfLoc.getD u rN_J) ∧
  (∀ idx < numParts, ∃ u < n_i, partOf.getD u n_i = idx) ∧
  (∀ idx < numParts, ((localPairGraph n_i trEdges).induce {u : ℕ | u < n_i ∧ partOf.getD u n_i = idx}).Connected) ∧
  (∀ u₁ < n_i, ∀ u₂ < n_i, (localPairGraph n_i trEdges).Adj u₁ u₂ →
    partOf.getD u₁ n_i < numParts → partOf.getD u₂ n_i = partOf.getD u₁ n_i) ∧
  padPorts.length ≤ a_i ∧
  padPorts = (List.range a_i).filter (fun p => partOf.getD p n_i == n_i)

wram_def extractLocalRowPhase1Prog (trMatP partsP padP : ℕ)
    (a_i, n_i, rN_J, brOfLocPtr, trLen, trPtr, partOfOut, partBrOut, padOut, trMat, que, padCell) {
  x := trMatP(n_i, trLen, trPtr, trMat)
  numParts := partsP(n_i, rN_J, brOfLocPtr, trMat, partOfOut, partBrOut, que)
  padLen := padP(a_i, n_i, partOfOut, padOut)
  mem[padCell] := padLen
  return numParts
}

def extractLocalRowPhase1Spec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) where
  pre := fun (a_i, n_i, rN_J, brOfLoc, trEdges) args =>
    ⨆ (brOfLocPtr : ℕ) (trPtr : ℕ) (partOfOut : ℕ) (partBrOut : ℕ) (padOut : ℕ)
      (trMat : ℕ) (que : ℕ) (padCell : ℕ),
    ⌜args = [a_i, n_i, rN_J, brOfLocPtr, trEdges.length, trPtr,
        partOfOut, partBrOut, padOut, trMat, que, padCell] ∧
      a_i ≤ n_i ∧ brOfLoc.length = n_i ∧
      (∀ u < n_i, brOfLoc.getD u rN_J ≤ rN_J) ∧
      (∀ e ∈ trEdges, e.1 < n_i ∧ e.2 < n_i ∧ brOfLoc.getD e.1 rN_J < rN_J ∧ brOfLoc.getD e.1 rN_J = brOfLoc.getD e.2 rN_J) ∧
      brOfLocPtr + n_i < 2 ^ w ∧
      trPtr + 2 * trEdges.length < 2 ^ w ∧
      partOfOut + n_i < 2 ^ w ∧
      partBrOut + n_i < 2 ^ w ∧
      padOut + a_i < 2 ^ w ∧
      trMat + n_i * n_i < 2 ^ w ∧
      que + n_i < 2 ^ w ∧
      padCell + 1 < 2 ^ w ∧
      n_i * n_i + 4 < 2 ^ w ∧ rN_J + 2 < 2 ^ w ∧ 2 * trEdges.length + 4 < 2 ^ w⌝ *
    Assn.list brOfLocPtr brOfLoc *
    Assn.list trPtr (trEdges.flatMap fun e => [e.1, e.2]) *
    Assn.block partOfOut n_i *
    Assn.block partBrOut n_i *
    Assn.block padOut a_i *
    Assn.block trMat (n_i * n_i) *
    Assn.block que n_i *
    Assn.block padCell 1
  post := fun (a_i, n_i, rN_J, brOfLoc, trEdges) args numParts =>
    ⨆ (brOfLocPtr : ℕ) (trPtr : ℕ) (partOfOut : ℕ) (partBrOut : ℕ) (padOut : ℕ)
      (trMat : ℕ) (que : ℕ) (padCell : ℕ)
      (partOf : List ℕ) (partBranch : List ℕ) (padPorts : List ℕ),
    ⌜args = [a_i, n_i, rN_J, brOfLocPtr, trEdges.length, trPtr,
        partOfOut, partBrOut, padOut, trMat, que, padCell] ∧
      phase1PostProp a_i n_i rN_J brOfLoc trEdges numParts partOf partBranch padPorts⌝ *
    Assn.list brOfLocPtr brOfLoc *
    Assn.list trPtr (trEdges.flatMap fun e => [e.1, e.2]) *
    Assn.list partOfOut partOf *
    Assn.list partBrOut partBranch *
    Assn.block (partBrOut + numParts) (n_i - numParts) *
    Assn.list padOut padPorts *
    Assn.block (padOut + padPorts.length) (a_i - padPorts.length) *
    Assn.block trMat (n_i * n_i) *
    Assn.block que n_i *
    (padCell ↦ padPorts.length)

def extractLocalRowPhase1Cost (a_i n_i trLen : ℕ) : ℕ :=
  buildTrMatCost n_i trLen + findLocalPartsCost n_i + collectPadPortsCost a_i + 80

set_option maxHeartbeats 600000 in
theorem extractLocalRowPhase1_meets {w : ℕ} {prog : Program} {f trMatP partsP padP : ℕ}
    (hp : prog.procs[f]? = some (extractLocalRowPhase1Prog trMatP partsP padP))
    (htr : Meets w prog trMatP ((buildTrMatSpec w).withCost fun x _ => buildTrMatCost x.1 x.2.length))
    (hparts : Meets w prog partsP ((findLocalPartsSpec w).withCost fun x _ => findLocalPartsCost x.1))
    (hpad : Meets w prog padP ((collectPadPortsSpec w).withCost fun x _ => collectPadPortsCost x.1)) :
    Meets w prog f ((extractLocalRowPhase1Spec w).withCost fun x _ =>
      extractLocalRowPhase1Cost x.1 x.2.1 x.2.2.2.2.length) := by
  sep_enter ⟨a_i, n_i, rN_J, brOfLoc, trEdges⟩ with ha_le hbr_len hbr_le htr_br hbrW htrW hpoW hpbW hpadW htmW hqW hpcW hnnW hrNW h2trW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hni_le_nn : n_i ≤ n_i * n_i := Nat.le_mul_self n_i
  have htrFlat_len : (trEdges.flatMap fun e => [e.1, e.2]).length = 2 * trEdges.length := pairFlat_length trEdges
  sep_step from (n_i, trEdges) -- trMatP
  sep_step from (n_i, rN_J, brOfLoc, trEdges, mat) -- partsP
  sep_step from (a_i, n_i, partOf) -- padP
  refine se_unpack_block
    (pre := [])
    (post := [Assn.list trPtr (trEdges.flatMap fun e => [e.1, e.2]), Assn.list brOfLocPtr brOfLoc,
      Assn.list trMat mat, Assn.list partBrOut partBranch,
      Assn.block (partBrOut + partBranch.length) (n_i - partBranch.length), Assn.block que n_i,
      Assn.list partOfOut partOf, Assn.list padOut padPorts,
      Assn.block (padOut + padPorts.length) (a_i - padPorts.length)]) fun c0 hc0 => ?_
  sep_step -- mem[padCell] := padLen
  sep_apply (show Assn.list padCell (c0.set 0 padPorts.length) = (padCell ↦ padPorts.length) by
    cases c0 with | nil => simp at hc0 | cons _ t => cases t with | nil => simp | cons _ _ => simp at hc0)
  sep_apply (Assn.list_le_block ‹IsLocalPairMat n_i trEdges mat›.1)
  have hp1 : phase1PostProp a_i n_i rN_J brOfLoc trEdges partBranch.length partOf partBranch padPorts :=
    ⟨rfl, ‹partBranch.length ≤ n_i›, ‹partOf.length = n_i›,
      ‹∀ idx < partBranch.length, partBranch.getD idx 0 < rN_J›,
      ‹∀ u < n_i, (partOf.getD u n_i < partBranch.length ↔ brOfLoc.getD u rN_J < rN_J) ∧ _›,
      ‹∀ u < n_i, partOf.getD u n_i < partBranch.length → partBranch.getD (partOf.getD u n_i) 0 = brOfLoc.getD u rN_J›,
      ‹∀ idx < partBranch.length, ∃ u < n_i, partOf.getD u n_i = idx›,
      ‹∀ idx < partBranch.length, ((localPairGraph n_i trEdges).induce {u : ℕ | u < n_i ∧ partOf.getD u n_i = idx}).Connected›,
      ‹∀ u₁ < n_i, ∀ u₂ < n_i, (localPairGraph n_i trEdges).Adj u₁ u₂ → _›,
      ‹padPorts.length ≤ a_i›,
      ‹padPorts = (List.range a_i).filter fun p => partOf.getD p n_i == n_i›⟩
  sep_step -- return numParts
  unfold extractLocalRowPhase1Cost; push_cast; wr_omega

/-! ## Section 2: Phase 2 (`emitLocalEdges` + header + `emitLocalLabels`) -/

def phase2PostProp (a_i n_i numParts : ℕ) (partOf padPorts : List ℕ)
    (jnEdges : List (ℕ × ℕ)) (R_i : ConcreteRow) : Prop :=
  R_i.graph.n = numParts + padPorts.length ∧
  R_i.graph.IsSimple ∧
  R_i.labels.length = R_i.graph.n ∧
  (∀ idx < numParts, R_i.labels.getD idx [] = (List.range a_i).filter fun p => partOf.getD p n_i == idx) ∧
  (∀ t < padPorts.length, R_i.labels.getD (numParts + t) [] = [padPorts.getD t 0]) ∧
  (∀ e ∈ R_i.graph.edges, e.1 < numParts ∧ e.2 < numParts ∧
    ∃ je ∈ jnEdges,
      (partOf.getD je.1 n_i = e.1 ∧ partOf.getD je.2 n_i = e.2) ∨
      (partOf.getD je.1 n_i = e.2 ∧ partOf.getD je.2 n_i = e.1)) ∧
  (∀ je ∈ jnEdges,
    let p₁ := partOf.getD je.1 n_i
    let p₂ := partOf.getD je.2 n_i
    p₁ < numParts → p₂ < numParts → p₁ ≠ p₂ → R_i.graph.adj.Adj p₁ p₂) ∧
  R_i.encode.length ≤ extractLocalRowOutCap a_i n_i

wram_def extractLocalRowPhase2Prog (edgesP labelsP : ℕ)
    (a_i, n_i, numParts, padLen, jnLen, jnPtr, partOfOut, padOut, partMat, rOut) {
  rM := edgesP(n_i, numParts, jnLen, jnPtr, partOfOut, partMat, rOut)
  rN := numParts + padLen
  mem[rOut] := rN
  mem[rOut + 1] := rM
  ePos := rOut + 2 + rM + rM
  x := labelsP(a_i, numParts, padLen, partOfOut, padOut, ePos)
  return 0
}

def extractLocalRowPhase2Spec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) where
  pre := fun (a_i, n_i, numParts, partOf, padPorts, jnEdges) args =>
    ⨆ (jnPtr : ℕ) (partOfOut : ℕ) (padOut : ℕ) (partMat : ℕ) (rOut : ℕ),
    ⌜args = [a_i, n_i, numParts, padPorts.length, jnEdges.length, jnPtr,
        partOfOut, padOut, partMat, rOut] ∧
      a_i ≤ n_i ∧ numParts ≤ n_i ∧ partOf.length = n_i ∧
      padPorts = (List.range a_i).filter (fun p => partOf.getD p n_i == n_i) ∧
      (∀ e ∈ jnEdges, e.1 < n_i ∧ e.2 < n_i) ∧
      jnPtr + 2 * jnEdges.length < 2 ^ w ∧
      partOfOut + n_i < 2 ^ w ∧
      padOut + padPorts.length < 2 ^ w ∧
      partMat + n_i * n_i < 2 ^ w ∧
      rOut + extractLocalRowOutCap a_i n_i < 2 ^ w ∧
      n_i * n_i + 4 < 2 ^ w ∧ 2 * n_i * n_i + 4 < 2 ^ w ∧
      n_i * 2 + a_i + 4 < 2 ^ w ∧ 2 * jnEdges.length + 4 < 2 ^ w⌝ *
    Assn.list jnPtr (jnEdges.flatMap fun e => [e.1, e.2]) *
    Assn.list partOfOut partOf *
    Assn.list padOut padPorts *
    Assn.block partMat (n_i * n_i) *
    Assn.block rOut (extractLocalRowOutCap a_i n_i)
  post := fun (a_i, n_i, numParts, partOf, padPorts, jnEdges) args res =>
    ⨆ (jnPtr : ℕ) (partOfOut : ℕ) (padOut : ℕ) (partMat : ℕ) (rOut : ℕ) (R_i : ConcreteRow),
    ⌜args = [a_i, n_i, numParts, padPorts.length, jnEdges.length, jnPtr,
        partOfOut, padOut, partMat, rOut] ∧
      res = 0 ∧
      phase2PostProp a_i n_i numParts partOf padPorts jnEdges R_i⌝ *
    Assn.list jnPtr (jnEdges.flatMap fun e => [e.1, e.2]) *
    Assn.list partOfOut partOf *
    Assn.list padOut padPorts *
    Assn.block partMat (n_i * n_i) *
    Assn.list rOut R_i.encode *
    Assn.block (rOut + R_i.encode.length) (extractLocalRowOutCap a_i n_i - R_i.encode.length)

def extractLocalRowPhase2Cost (a_i n_i numParts padLen jnLen : ℕ) : ℕ :=
  emitLocalEdgesCost n_i jnLen + emitLocalLabelsCost a_i numParts padLen + 80

set_option maxHeartbeats 600000 in
theorem extractLocalRowPhase2_meets {w : ℕ} {prog : Program} {f edgesP labelsP : ℕ}
    (hp : prog.procs[f]? = some (extractLocalRowPhase2Prog edgesP labelsP))
    (hedges : Meets w prog edgesP ((emitLocalEdgesSpec w).withCost fun x _ => emitLocalEdgesCost x.1 x.2.2.2.length))
    (hlabels : Meets w prog labelsP ((emitLocalLabelsSpec w).withCost fun x _ =>
      emitLocalLabelsCost x.1 x.2.2.1 x.2.2.2.2.1.length)) :
    Meets w prog f ((extractLocalRowPhase2Spec w).withCost fun x _ =>
      extractLocalRowPhase2Cost x.1 x.2.1 x.2.2.1 x.2.2.2.2.1.length x.2.2.2.2.2.length) := by
  sep_enter ⟨a_i, n_i, numParts, partOf, padPorts, jnEdges⟩ with ha_le hnp_le hpo_len hpad_eq hjn_lt hjnW hpoW hpadW hpmW hrW hnnW h2nnW h2naW h2jnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hjnFlat_len : (jnEdges.flatMap fun e => [e.1, e.2]).length = 2 * jnEdges.length := pairFlat_length jnEdges
  have hpad_le : padPorts.length ≤ a_i := by
    rw [hpad_eq]; simpa using List.length_filter_le (fun p => partOf.getD p n_i == n_i) (List.range a_i)
  have hcap_def : extractLocalRowOutCap a_i n_i = 2 + 2 * n_i * n_i + (1 + 2 * n_i + a_i) := by
    unfold extractLocalRowOutCap; wr_omega
  sep_apply (show Assn.block rOut (extractLocalRowOutCap a_i n_i) =
      Assn.block rOut 2 *
      Assn.block (rOut + 2) (2 * n_i * n_i) *
      Assn.block (rOut + 2 + 2 * n_i * n_i) (1 + 2 * n_i + a_i) by
    rw [hcap_def, Assn.block_add, Assn.block_add]; simp only [← Nat.add_assoc])
  sep_step from (n_i, numParts, partOf, jnEdges) -- edgesP
  refine se_unpack_block
    (pre := [Assn.list padOut padPorts])
    (post := [Assn.block (rOut + 2 + 2 * n_i * n_i) (1 + 2 * n_i + a_i),
      Assn.list jnPtr (jnEdges.flatMap fun e => [e.1, e.2]), Assn.list partOfOut partOf,
      Assn.block partMat (n_i * n_i),
      Assn.list (rOut + 2) (edges.flatMap fun e => [e.1, e.2]),
      Assn.block (rOut + 2 + (edges.flatMap fun e => [e.1, e.2]).length)
        (2 * n_i * n_i - (edges.flatMap fun e => [e.1, e.2]).length)]) fun hdr0 hhdr0 => ?_
  have heFlat_len : (edges.flatMap fun e => [e.1, e.2]).length = 2 * edges.length := pairFlat_length edges
  have hedges_le : edges.length ≤ n_i * n_i := ‹edges.length ≤ n_i * n_i›
  have h2nn_eq : 2 * n_i * n_i = 2 * (n_i * n_i) := by ring
  sep_step -- rN := numParts + padLen
  sep_step -- mem[rOut] := rN
  sep_step -- mem[rOut + 1] := rM
  sep_step -- ePos := rOut + 2 + rM + rM
  wr_set labCap := 2 * n_i * n_i - (edges.flatMap fun e => [e.1, e.2]).length + (1 + 2 * n_i + a_i)
  sep_apply (show Assn.block (rOut + 2 + (edges.flatMap fun e => [e.1, e.2]).length)
        (2 * n_i * n_i - (edges.flatMap fun e => [e.1, e.2]).length) *
      Assn.block (rOut + 2 + 2 * n_i * n_i) (1 + 2 * n_i + a_i) =
      Assn.block (rOut + 2 + edges.length + edges.length) labCap by
    have haddr : rOut + 2 + (edges.flatMap fun e => [e.1, e.2]).length = rOut + 2 + edges.length + edges.length := by wr_omega
    rw [haddr, show rOut + 2 + 2 * n_i * n_i =
        (rOut + 2 + edges.length + edges.length) + (2 * n_i * n_i - (edges.flatMap fun e => [e.1, e.2]).length) by wr_omega]
    rw [← Assn.block_add])
  sep_step from (a_i, n_i, numParts, partOf, padPorts, labCap) -- labelsP
  wr_set G_i : Graph := ⟨numParts + padPorts.length, edges⟩
  wr_set L_i : List (List ℕ) := localLabelsOf a_i n_i numParts partOf padPorts
  obtain ⟨R_i, hRi_def⟩ : ∃ R : ConcreteRow, R = ⟨G_i, L_i⟩ := ⟨⟨G_i, L_i⟩, rfl⟩
  have hR_enc : R_i.encode = [numParts + padPorts.length, edges.length] ++
      (edges.flatMap fun e => [e.1, e.2]) ++ encLists L_i := by
    rw [hRi_def]; simp [G_i, ConcreteRow.encode, Graph.encode, encPairs]
  have hR_enc_len : R_i.encode.length = 2 + 2 * edges.length + (encLists L_i).length := by
    rw [hR_enc, List.length_append, List.length_append]; simp [heFlat_len]
  have hR_enc_le : R_i.encode.length ≤ extractLocalRowOutCap a_i n_i := by
    have := encLists_localLabelsOf_length_le ha_le hnp_le hpad_eq
    unfold extractLocalRowOutCap; wr_omega
  have hhdr_eq : (hdr0.set 0 (numParts + padPorts.length)).set 1 edges.length = [numParts + padPorts.length, edges.length] := by
    cases hdr0 with
    | nil => simp at hhdr0
    | cons _ t1 => cases t1 with
      | nil => simp at hhdr0
      | cons _ t2 => cases t2 with
        | nil => simp
        | cons _ _ => simp at hhdr0
  sep_apply (show Assn.list rOut ((hdr0.set 0 (numParts + padPorts.length)).set 1 edges.length) *
      Assn.list (rOut + 2) (edges.flatMap fun e => [e.1, e.2]) *
      Assn.list (rOut + 2 + edges.length + edges.length) (encLists L_i) =
      Assn.list rOut R_i.encode by
    rw [hhdr_eq, hR_enc, Assn.list_append, Assn.list_append]
    simp only [List.length_append, heFlat_len, List.length_cons, List.length_nil]
    congr 1; congr 1; wr_omega)
  sep_apply (show Assn.block (rOut + 2 + edges.length + edges.length + (encLists L_i).length) (labCap - (encLists L_i).length) =
      Assn.block (rOut + R_i.encode.length) (extractLocalRowOutCap a_i n_i - R_i.encode.length) by
    congr 1 <;> wr_omega)
  have hp2 : phase2PostProp a_i n_i numParts partOf padPorts jnEdges R_i := by
    rw [hRi_def]
    refine ⟨rfl, ?_, localLabelsOf_length a_i n_i numParts partOf padPorts, ?_, ?_, ?_, ?_, hRi_def ▸ hR_enc_le⟩
    · refine ⟨fun e he => ?_, fun e he => ?_, ?_⟩
      · have h := ‹∀ e ∈ edges, e.1 < numParts ∧ e.2 < numParts ∧ e.1 ≠ e.2 ∧ _› e he
        dsimp only [G_i]; exact ⟨by wr_omega, by wr_omega⟩
      · exact (‹∀ e ∈ edges, e.1 < numParts ∧ e.2 < numParts ∧ e.1 ≠ e.2 ∧ _› e he).2.2.1
      · rw [List.nodup_iff_injective_getElem]
        intro i₁ i₂ hEq
        by_contra hne
        have h1 : i₁.1 < edges.length := by simpa [G_i] using i₁.2
        have h2 : i₂.1 < edges.length := by simpa [G_i] using i₂.2
        have hne_val : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
        have hpair := ‹∀ i₁ (h₁ : i₁ < edges.length), ∀ i₂ (h₂ : i₂ < edges.length), i₁ ≠ i₂ → _› i₁.1 h1 i₂.1 h2 hne_val
        simp only [G_i, List.getElem_map, Sym2.eq_iff] at hEq
        exact hpair (by simpa [Prod.ext_iff] using hEq)
    · intro idx hidx
      simp only [L_i, localLabelsOf]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      simp
    · intro t ht
      simp only [L_i, localLabelsOf]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_map]
      rw [List.getD_eq_getElem _ _ ht]
    · intro e he
      obtain ⟨h1, h2, _, je, hje, hcases⟩ := ‹∀ e ∈ edges, e.1 < numParts ∧ e.2 < numParts ∧ e.1 ≠ e.2 ∧ _› e he
      exact ⟨h1, h2, je, hje, hcases⟩
    · intro je hje
      dsimp only
      intro h1 h2 hne
      obtain ⟨e, he, hcases⟩ := ‹∀ je ∈ jnEdges,
        partOf.getD je.1 n_i < numParts → partOf.getD je.2 n_i < numParts →
        partOf.getD je.1 n_i ≠ partOf.getD je.2 n_i → _› je hje h1 h2 hne
      exact ⟨hne, e, he, hcases⟩
  sep_step -- return 0
  unfold extractLocalRowPhase2Cost; push_cast; wr_omega

/-! ## Section 3: Main `extractLocalRowDecompProg` (2 calls!) and `liftLocalDecompMod` -/

def extractLocalRowDecompCost (a_i n_i trLen jnLen : ℕ) : ℕ :=
  120 * (n_i * n_i * n_i) + 120 * (n_i * n_i) + 120 * n_i * a_i +
    250 * n_i + 120 * a_i + 80 * trLen + 120 * jnLen + 600

private lemma extractLocalRowDecompCost_dom (a_i n_i numParts padLen trLen jnLen : ℕ)
    (hnp : numParts ≤ n_i) (hpad : padLen ≤ a_i) :
    extractLocalRowPhase1Cost a_i n_i trLen + extractLocalRowPhase2Cost a_i n_i numParts padLen jnLen + 100 ≤
    extractLocalRowDecompCost a_i n_i trLen jnLen := by
  unfold extractLocalRowDecompCost extractLocalRowPhase1Cost extractLocalRowPhase2Cost
    buildTrMatCost findLocalPartsCost bfsMarkPartCost
    collectPadPortsCost emitLocalEdgesCost emitLocalLabelsCost
  have h1 : numParts * (55 * a_i + 60) ≤ n_i * (55 * a_i + 60) := Nat.mul_le_mul_right _ hnp
  have h2 : n_i * (65 * (n_i * n_i) + 50 * n_i + 50 + 60) =
      65 * (n_i * n_i * n_i) + 50 * (n_i * n_i) + 110 * n_i := by ring
  have h3 : n_i * (55 * a_i + 60) = 55 * (n_i * a_i) + 60 * n_i := by ring
  have h4 : 120 * n_i * a_i = 120 * (n_i * a_i) := by ring
  wr_omega

private lemma extractLocalRowScratch_split (n_i : ℕ) (scratch : ℕ) :
    Assn.block scratch (extractLocalRowScratch n_i) =
      Assn.block scratch (n_i * n_i) *
      Assn.block (scratch + n_i * n_i) n_i *
      Assn.block (scratch + n_i * n_i + n_i) (n_i * n_i) := by
  unfold extractLocalRowScratch
  rw [Assn.block_add, Assn.block_add, Nat.add_assoc]

wram_def extractLocalRowDecompProg (phase1P phase2P : ℕ)
    (a_i, n_i, rN_J, brOfLocPtr, trLen, trPtr, jnLen, jnPtr, partOfOut, partBrOut, padOut, rOut, scratch) {
  nn := n_i * n_i
  trMat := scratch
  que := trMat + nn
  partMat := que + n_i
  numParts := phase1P(a_i, n_i, rN_J, brOfLocPtr, trLen, trPtr, partOfOut, partBrOut, padOut, trMat, que, rOut)
  padLen := mem[rOut]
  x := phase2P(a_i, n_i, numParts, padLen, jnLen, jnPtr, partOfOut, padOut, partMat, rOut)
  return numParts
}

set_option maxHeartbeats 600000 in
theorem extractLocalRowDecomp_meets {w : ℕ} {prog : Program} {f phase1P phase2P : ℕ}
    (hp : prog.procs[f]? = some (extractLocalRowDecompProg phase1P phase2P))
    (hp1 : Meets w prog phase1P ((extractLocalRowPhase1Spec w).withCost fun x _ =>
      extractLocalRowPhase1Cost x.1 x.2.1 x.2.2.2.2.length))
    (hp2 : Meets w prog phase2P ((extractLocalRowPhase2Spec w).withCost fun x _ =>
      extractLocalRowPhase2Cost x.1 x.2.1 x.2.2.1 x.2.2.2.2.1.length x.2.2.2.2.2.length)) :
    Meets w prog f ((extractLocalRowSpec w).withCost fun x _ =>
      extractLocalRowDecompCost x.1 x.2.1 x.2.2.2.2.1.length x.2.2.2.2.2.length) := by
  sep_enter ⟨a_i, n_i, rN_J, brOfLoc, trEdges, jnEdges⟩ with ha_le hbr_len hbr_le htr_br hjn_lt hbrW htrW hjnW hpoW hpbW hpadW hrW hscrW hnnW hrNW h2trW h2jnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hni_le_nn : n_i ≤ n_i * n_i := Nat.le_mul_self n_i
  have htrFlat_len : (trEdges.flatMap fun e => [e.1, e.2]).length = 2 * trEdges.length := pairFlat_length trEdges
  have hjnFlat_len : (jnEdges.flatMap fun e => [e.1, e.2]).length = 2 * jnEdges.length := pairFlat_length jnEdges
  have hcap_ge1 : 1 ≤ extractLocalRowOutCap a_i n_i := by unfold extractLocalRowOutCap; wr_omega
  have hscr_def : extractLocalRowScratch n_i = n_i * n_i + n_i + n_i * n_i := rfl
  have h2nnW : 2 * n_i * n_i + 4 < 2 ^ w := by
    unfold extractLocalRowOutCap at hrW
    rcases Nat.eq_zero_or_pos n_i with rfl | hn_pos
    · simp at hnnW ⊢; wr_omega
    · have : 2 * n_i * n_i = 2 * (n_i * n_i) := by ring
      wr_omega
  have h2naW : n_i * 2 + a_i + 4 < 2 ^ w := by
    unfold extractLocalRowOutCap at hrW
    rcases Nat.eq_zero_or_pos n_i with rfl | hn_pos
    · have : a_i = 0 := by wr_omega
      subst this; simp at hnnW ⊢; wr_omega
    · have h1 : 1 ≤ n_i * n_i := Nat.mul_pos hn_pos hn_pos
      have : 2 * n_i * n_i = 2 * (n_i * n_i) := by ring
      wr_omega
  sep_apply (extractLocalRowScratch_split n_i scratch)
  sep_apply (show Assn.block rOut (extractLocalRowOutCap a_i n_i) =
      Assn.block rOut 1 * Assn.block (rOut + 1) (extractLocalRowOutCap a_i n_i - 1) by
    rw [← Assn.block_add, Nat.add_sub_of_le hcap_ge1])
  sep_step -- nn := n_i * n_i
  sep_step -- trMat := scratch
  sep_step -- que := trMat + nn
  sep_step -- partMat := que + n_i
  sep_step from (a_i, n_i, rN_J, brOfLoc, trEdges) -- phase1P
  obtain ⟨hnp_eq, hnp_le, hpo_len, hpb_lt, hpo_iff, hpo_br, hp_ne, hp_conn, hp_cl, hpad_le, hpad_eq⟩ :=
    ‹phase1PostProp a_i n_i rN_J brOfLoc trEdges numParts partOf partBranch padPorts›
  sep_step -- padLen := mem[rOut]
  sep_apply (show (rOut ↦ padPorts.length) * Assn.block (rOut + 1) (extractLocalRowOutCap a_i n_i - 1) ≤
      Assn.block rOut (extractLocalRowOutCap a_i n_i) by
    calc (rOut ↦ padPorts.length) * Assn.block (rOut + 1) (extractLocalRowOutCap a_i n_i - 1)
        ≤ Assn.block rOut 1 * Assn.block (rOut + 1) (extractLocalRowOutCap a_i n_i - 1) :=
          Assn.mul_le_mul_of_le (by simpa using (Assn.list_le_block (a := rOut) (l := [padPorts.length]) rfl)) le_rfl
      _ = Assn.block rOut (1 + (extractLocalRowOutCap a_i n_i - 1)) := (Assn.block_add ..).symm
      _ = Assn.block rOut (extractLocalRowOutCap a_i n_i) := by rw [Nat.add_sub_of_le hcap_ge1])
  sep_step from (a_i, n_i, numParts, partOf, padPorts, jnEdges) -- phase2P
  obtain ⟨hRn, hRsimp, hRll, hRlp, hRlpad, hRes, hRec, hRenc_le⟩ :=
    ‹phase2PostProp a_i n_i numParts partOf padPorts jnEdges R_i›
  sep_apply (extractLocalRowScratch_split n_i scratch).symm
  have hEx : LocalRowExtraction a_i n_i rN_J brOfLoc trEdges jnEdges numParts partOf partBranch padPorts R_i :=
    { numParts_le := hnp_le
      partOf_len := hpo_len
      partBranch_len := hnp_eq.symm
      partBranch_lt := hpb_lt
      partOf_lt_iff := hpo_iff
      partOf_branch := hpo_br
      part_nonempty := hp_ne
      part_conn := hp_conn
      part_closed := hp_cl
      pad_nd := by rw [hpad_eq]; exact List.nodup_range.filter _
      pad_iff := fun p => by rw [hpad_eq]; simp
      row_n := hRn
      row_simple := hRsimp
      row_labels_len := hRll
      row_label_part := hRlp
      row_label_pad := hRlpad
      row_edge_sound := hRes
      row_edge_complete := hRec }
  sep_step -- return numParts
  have hdom := extractLocalRowDecompCost_dom a_i n_i numParts padPorts.length trEdges.length jnEdges.length hnp_le hpad_le
  have hdomZ : (extractLocalRowPhase1Cost a_i n_i trEdges.length : ℤ) +
      extractLocalRowPhase2Cost a_i n_i numParts padPorts.length jnEdges.length + 100 ≤
      extractLocalRowDecompCost a_i n_i trEdges.length jnEdges.length := by exact_mod_cast hdom
  wr_omega

/-- Deterministic linkable module containing the verified decomposed `rm_extractLocalRow` and its helpers. -/
def liftLocalDecompMod : Module String := ⟨[
  ("rm_buildTrMat", fun idx => buildTrMatProg (idx "fill")),
  ("rm_bfsScanRow", fun _ => bfsScanRowProg),
  ("rm_bfsMarkPart", fun idx => bfsMarkPartProg (idx "rm_bfsScanRow")),
  ("rm_findLocalParts", fun idx => findLocalPartsProg (idx "fill") (idx "rm_bfsMarkPart")),
  ("rm_collectPadPorts", fun _ => collectPadPortsProg),
  ("rm_emitLocalEdges", fun idx => emitLocalEdgesProg (idx "fill")),
  ("rm_emitOnePartLabel", fun _ => emitOnePartLabelProg),
  ("rm_emitLocalLabels", fun idx => emitLocalLabelsProg (idx "rm_emitOnePartLabel")),
  ("rm_extractLocalRowP1", fun idx => extractLocalRowPhase1Prog
    (idx "rm_buildTrMat") (idx "rm_findLocalParts") (idx "rm_collectPadPorts")),
  ("rm_extractLocalRowP2", fun idx => extractLocalRowPhase2Prog
    (idx "rm_emitLocalEdges") (idx "rm_emitLocalLabels")),
  ("rm_extractLocalRow", fun idx => extractLocalRowDecompProg
    (idx "rm_extractLocalRowP1") (idx "rm_extractLocalRowP2"))
]⟩

theorem liftLocalDecompMod_noRand : liftLocalDecompMod.NoRand := by
  unfold liftLocalDecompMod; wram_no_rand

end MinorDecomp
