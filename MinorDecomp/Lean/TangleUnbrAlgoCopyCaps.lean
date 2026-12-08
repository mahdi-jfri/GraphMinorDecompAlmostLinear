module

public import MinorDecomp.Lean.HGraphOpsCompl
import MinorDecomp.Wram.FastArithHook

/-!
# Capacities of the copied local stores in Lemma 11.4

The local chipping loop needs spare edge identifiers after copying a torso.
The complement-copy loop of Lemma 3.11 is used with twice the initial edge
capacity. This file proves its graph labels and allocated capacities, using
the same copy invariant and mapped boundary insertion.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Copy the complement-contracted side with spare edge identifiers for
later chipping steps. The capacity is computed from the run-time edge count. -/
wram_def connChipContractCompl (computeBdP markCompP initP addEdgeP copyMappedP addMappedP clearMarksP : ℕ)
    (descP, cPtr, cLen, vOut, bdOut, outHdr, dstH, dstCapI) {
  bdLen := computeBdP(descP, cPtr, cLen, vOut, bdOut, outHdr)
  vLen := mem[outHdr]
  x := markCompP(descP, vOut, vLen)
  x := initP(vLen, 2 * (cLen + 1), dstCapI, dstH)
  i := 0
  while i < cLen {
    e := mem[cPtr + i]
    eNew := addEdgeP(dstH)
    x := copyMappedP(descP, e, dstH, eNew)
    i := i + 1
  }
  eCompl := addEdgeP(dstH)
  x := addMappedP(descP, dstH, eCompl, bdOut, bdLen)
  x := clearMarksP(descP, vOut, vLen)
  return eCompl
}

/-- Lemma 3.11's complement-copy specification with spare edge identifiers
and the allocated capacities retained for later steps in Lemma 11.4. -/
def connChipContractComplSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (L, S, C, vOut, bdOut, dstCapI) args =>
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ)
      (dstH : ℕ) (remTank : ℕ),
      let capV' := (S.toHGraph.edgeVerts C.toFinset).card
      let sumInc := (C.map fun e => (S.toHGraph.inc e).card).sum
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr, dstH, dstCapI] ∧
        S.Valid ∧ C.Nodup ∧ (∀ e ∈ C, e ∈ S.toHGraph.edges) ∧
        sumInc ≤ vOut.length ∧ sumInc ≤ bdOut.length ∧
        1 + sumInc + S.toHGraph.lam C.toFinset ≤ dstCapI ∧
        2 * (C.length + 1) + 2 < 2 ^ w ∧ sumInc + S.toHGraph.lam C.toFinset + 2 < 2 ^ w ∧
        17 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧
        cPtr + C.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w ∧ outHdr + 2 < 2 ^ w ∧
        dstH + hgSpace capV' (2 * (C.length + 1)) dstCapI < 2 ^ w⌝ *
      hgAssn L S * Assn.list cPtr C * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (outHdr ↦ a0) * (outHdr + 1 ↦ a1) *
      Assn.tank dstH (hgSpace capV' (2 * (C.length + 1)) dstCapI + remTank)
  post := fun (L, S, C, vOut, bdOut, dstCapI) args eCompl =>
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (dstH : ℕ) (remTank : ℕ)
      (S' : HGState) (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ) (bdLen : ℕ),
      let capV' := (S.toHGraph.edgeVerts C.toFinset).card
      let L' := mkHGLayout dstH capV' (2 * (C.length + 1)) dstCapI
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr, dstH, dstCapI] ∧
        eCompl = C.length ∧ S'.Valid ∧ S'.capV = capV' ∧
        S'.capE = 2 * (C.length + 1) ∧ S'.capI = dstCapI ∧ S'.edgeNext = C.length + 1 ∧ vLen = capV' ∧ bdLen = S.toHGraph.lam C.toFinset ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
        (vOut'.take vLen).Nodup ∧ (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts C.toFinset ∧
        S'.toHGraph.edges = Finset.range (C.length + 1) ∧
        (∀ i (hi : i < C.length),
          (S'.toHGraph.inc i).image (fun j => vOut'.getD j 0) = S.toHGraph.inc (C[i]'hi)) ∧
        (S'.toHGraph.inc C.length).image (fun j => vOut'.getD j 0) = S.toHGraph.bd C.toFinset ∧
        (∀ e' ∈ S'.toHGraph.edges, ∀ j ∈ S'.toHGraph.inc e', j < vLen) ∧
        S'.incNext = 1 + (C.map fun e => (S.toHGraph.inc e).card).sum + S.toHGraph.lam C.toFinset⌝ *
      hgAssn L S * Assn.list cPtr C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen) *
      hgAssn L' S' * Assn.tank (dstH + hgSpace capV' (2 * (C.length + 1)) dstCapI) remTank


private structure ConnChipCopyInv (S S₁ : HGState) (C vMark : List ℕ) (vLen dstCapI i : ℕ) : Prop where
  hi : i ≤ C.length
  valid : S₁.Valid
  capV : S₁.capV = vLen
  capE : S₁.capE = 2 * (C.length + 1)
  capI : S₁.capI = dstCapI
  edgeNext : S₁.edgeNext = i
  incNext : S₁.incNext = 1 + ((C.take i).map fun e => (S.toHGraph.inc e).card).sum
  totalInc : S₁.totalInc = ((C.take i).map fun e => (S.toHGraph.inc e).card).sum
  vDeg_le : ∀ u < vLen, S₁.vDeg.getD u 0 ≤ i
  edges : S₁.toHGraph.edges = Finset.range i
  inc_mapped : ∀ j (hj : j < i),
    S₁.toHGraph.inc j = (S.toHGraph.inc (C[j]'(lt_of_lt_of_le hj hi))).image (fun v => vMark.getD v 0 - 1)

set_option maxHeartbeats 600000 in
/-- The complement-copy loop of Lemma 3.11, used for the local stores
in Lemma 11.4, reserves and retains its allocated capacities and graph labels.
The proof follows the same copy loop and mapped boundary insertion. -/
theorem connChipContractCompl_meets {w : ℕ} {p : Program}
    {f computeBdP markCompP initP addEdgeP copyMappedP addMappedP clearMarksP : ℕ}
    (hp : p.procs[f]? = some (connChipContractCompl computeBdP markCompP initP addEdgeP copyMappedP addMappedP clearMarksP))
    (hbd : Meets w p computeBdP ((hgComputeBdSpec w).withCost fun x _ => 220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hmk : Meets w p markCompP ((hgMarkCompactSpec w).withCost fun x _ => 40 * x.2.2.2 + 40))
    (hinit : Meets w p initP ((hgInitSpec w).withCost fun _ _ => 180))
    (haddE : Meets w p addEdgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (hcopy : Meets w p copyMappedP ((hgCopyEdgeMappedSpec w).withCost fun x _ => 260 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 80))
    (haddM : Meets w p addMappedP ((hgAddMappedListSpec w).withCost fun x _ => 250 * x.2.2.2.2.2.2.2 + 60))
    (hclr : Meets w p clearMarksP ((hgClearMarksSpec w).withCost fun x _ => 40 * x.2.2.2.2 + 40)) :
    Meets w p f ((connChipContractComplSpec w).withCost fun x _ => 1100 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 900) := by
  sep_enter ⟨L, S, C, vOut, bdOut, dstCapI⟩ with hV hndC hCsub hcapVOut hcapBOut hdstCapI hlenW hsumW hw17 hdesc hvD hvM heH hiV heiN hcP hvOutP hbdOutP hhdrP hdstTank
  wr_set capV' := (S.toHGraph.edgeVerts C.toFinset).card
  wr_set sumInc := (C.map fun e => (S.toHGraph.inc e).card).sum
  wr_set L' := mkHGLayout dstH capV' (2 * (C.length + 1)) dstCapI
  have hsum_split : ∀ i ≤ C.length,
      ((C.take i).map fun e => (S.toHGraph.inc e).card).sum +
      ((C.drop i).map fun e => (S.toHGraph.inc e).card).sum = sumInc := fun i _ => by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hcapV'_le : capV' ≤ sumInc := hgOps_edgeVerts_card_le_sum_inc S.toHGraph C
  have hlam_le : S.toHGraph.lam C.toFinset ≤ sumInc := hgOps_lam_le_sum_inc S.toHGraph hCsub
  sep_step from (L, S, C, vOut, bdOut)
  sep_step
  have hvLen_eq : vLen = capV' := by assumption
  have hbdLen_eq : bdLen = S.toHGraph.lam C.toFinset := by assumption
  have hvOut'_nd : (vOut'.take vLen).Nodup := by assumption
  have hvOut'_set : (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts C.toFinset := by assumption
  have hbdOut'_nd : (bdOut'.take bdLen).Nodup := by rwa [hbdLen_eq]
  have hbdOut'_set : (bdOut'.take bdLen).toFinset = S.toHGraph.bd C.toFinset := by rwa [hbdLen_eq]
  have hvOut'_ltV : ∀ v ∈ vOut'.take vLen, v < S.capV := fun v hv => by
    rw [← List.mem_toFinset, hvOut'_set] at hv
    obtain ⟨e, heC, hve⟩ := HGraph.mem_edgeVerts.mp hv
    have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp (hCsub e (List.mem_toFinset.mp heC))
    simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map] at hve
    obtain ⟨s, hs, rfl⟩ := hve
    exact (((hV.eSLL e (lt_of_lt_of_le he_lt hV.edgeNext_le)).1 ha).2.2.2 s hs).2
  sep_step from (L, S, vOut', vLen)
  have hvM_at : ∀ j < vLen, vMark.getD (vOut'.getD j 0) 0 = j + 1 := by assumption
  have hvM_out : ∀ v < S.capV, v ∉ vOut'.take vLen → vMark.getD v 0 = 0 := by assumption
  have hvM_mem : ∀ v ∈ S.toHGraph.edgeVerts C.toFinset,
      ∃ j < vLen, vOut'.getD j 0 = v ∧ vMark.getD v 0 = j + 1 := fun v hv => by
    rw [← hvOut'_set, List.mem_toFinset] at hv
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hv
    have hj_lt : j < vLen := by rw [List.length_take] at hj; wr_omega
    rw [List.getElem_take] at hjeq
    have hgj : vOut'.getD j 0 = v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; exact hjeq
    exact ⟨j, hj_lt, hgj, hgj ▸ hvM_at j hj_lt⟩
  have hvM_inj : ∀ u ∈ S.toHGraph.edgeVerts C.toFinset, ∀ v ∈ S.toHGraph.edgeVerts C.toFinset,
      vMark.getD u 0 = vMark.getD v 0 → u = v := fun u hu v hv heq => by
    obtain ⟨ju, hju, hgu, hmu⟩ := hvM_mem u hu
    obtain ⟨jv, hjv, hgv, hmv⟩ := hvM_mem v hv
    have hje : ju = jv := by wr_omega
    subst hje; exact hgu.symm.trans hgv
  have hL'_bounds : L'.descP + 13 < 2 ^ w ∧ L'.hdrP + 4 < 2 ^ w ∧
      L'.vDegP + capV' < 2 ^ w ∧ L'.vIncHeadP + capV' < 2 ^ w ∧ L'.vMarkP + capV' < 2 ^ w ∧
      L'.eActiveP + (2 * (C.length + 1)) < 2 ^ w ∧ L'.eSizeP + (2 * (C.length + 1)) < 2 ^ w ∧
      L'.eIncHeadP + (2 * (C.length + 1)) < 2 ^ w ∧
      L'.incVP + dstCapI < 2 ^ w ∧ L'.incEP + dstCapI < 2 ^ w ∧
      L'.viPrevP + dstCapI < 2 ^ w ∧ L'.viNextP + dstCapI < 2 ^ w ∧
      L'.eiNextP + dstCapI < 2 ^ w := by
    dsimp only [L', mkHGLayout, hgSpace] at hdstTank ⊢
    refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  rw [← hvLen_eq] at hdstTank
  sep_apply (show Assn.tank dstH (hgSpace capV' (2 * (C.length + 1)) dstCapI + remTank) =
    Assn.tank dstH (hgSpace vLen (2 * (C.length + 1)) dstCapI + remTank) by rw [hvLen_eq])
  sep_step from (vLen, 2 * (C.length + 1), dstCapI, remTank)
  sep_step
  wr_set L'' := mkHGLayout dstH vLen (2 * (C.length + 1)) dstCapI
  have hL''_eq : L'' = L' := by simp [L'', L', hvLen_eq]
  sep_while (fun (q : ℕ × HGState × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, cPtr, C.length, vOutP, bdOutP, outHdr, dstH, dstCapI,
       bdLen, vLen, q.2.2.2.2, q.1, q.2.2.1, q.2.2.2.1, 0],
      ConnChipCopyInv S q.2.1 C vMark vLen dstCapI q.1,
      360 * ((C.drop q.1).map fun e => (S.toHGraph.inc e).card + 1).sum +
        250 * bdLen + 40 * vLen + 260,
      [hgAssn L { S with vMark := vMark }, hgAssn L'' q.2.1,
        Assn.list cPtr C, Assn.list vOutP vOut', Assn.list bdOutP bdOut',
        (outHdr ↦ vLen), (outHdr + 1 ↦ bdLen),
        Assn.tank (dstH + hgSpace vLen (2 * (C.length + 1)) dstCapI) remTank]⟩ : SInv))
    (fun q => C.length - q.1)
    from (0, emptyHGState vLen (2 * (C.length + 1)) dstCapI, 0, 0, dstH + hgSpace vLen (2 * (C.length + 1)) dstCapI)
    with ⟨i, S₁, e_r, eNew_r, x_r⟩
  · wr_set e₀ := C[i]'hcond
    have he₀_memC : e₀ ∈ C.toFinset := List.mem_toFinset.mpr (List.getElem_mem hcond)
    have he₀ : e₀ ∈ S.toHGraph.edges := hCsub e₀ (List.getElem_mem hcond)
    have hdrop_eq : C.drop i = e₀ :: C.drop (i + 1) := List.drop_eq_getElem_cons hcond
    have htake_eq : C.take (i + 1) = C.take i ++ [e₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hcond, Option.toList_some]
    have hcapV1 := hinv.capV
    have hcapE1 := hinv.capE
    have hcapI1 := hinv.capI
    have hedgeN1 := hinv.edgeNext
    have hincN1 := hinv.incNext
    have htot1 := hinv.totalInc
    have hnum1 : S₁.numEdges = i := by rw [hinv.valid.numEdges_eq, hinv.edges, Finset.card_range]
    have hs_part := hsum_split i (le_of_lt hcond)
    rw [hdrop_eq, List.map_cons, List.sum_cons] at hs_part
    have hL''_b : L''.descP + 13 < 2 ^ w ∧ L''.hdrP + 4 < 2 ^ w ∧
        L''.vDegP + vLen < 2 ^ w ∧ L''.vIncHeadP + vLen < 2 ^ w ∧
        L''.eActiveP + (2 * (C.length + 1)) < 2 ^ w ∧ L''.eSizeP + (2 * (C.length + 1)) < 2 ^ w ∧
        L''.eIncHeadP + (2 * (C.length + 1)) < 2 ^ w ∧
        L''.incVP + dstCapI < 2 ^ w ∧ L''.incEP + dstCapI < 2 ^ w ∧
        L''.viPrevP + dstCapI < 2 ^ w ∧ L''.viNextP + dstCapI < 2 ^ w ∧
        L''.eiNextP + dstCapI < 2 ^ w := by
      rw [hL''_eq, hvLen_eq]; exact ⟨hL'_bounds.1, hL'_bounds.2.1, hL'_bounds.2.2.1,
        hL'_bounds.2.2.2.1, hL'_bounds.2.2.2.2.2.1, hL'_bounds.2.2.2.2.2.2.1,
        hL'_bounds.2.2.2.2.2.2.2.1, hL'_bounds.2.2.2.2.2.2.2.2.1, hL'_bounds.2.2.2.2.2.2.2.2.2.1,
        hL'_bounds.2.2.2.2.2.2.2.2.2.2.1, hL'_bounds.2.2.2.2.2.2.2.2.2.2.2.1,
        hL'_bounds.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hV1 := hinv.valid
    obtain ⟨hLb1, hLb2, hLb3, hLb4, hLb5, hLb6, hLb7, hLb8, hLb9, hLb10, hLb11, hLb12⟩ := hL''_b
    sep_step
    sep_step from (L'', S₁)
    wr_set S₂ := S₁.addEdge
    have hS2_capV : S₂.capV = vLen := hcapV1
    have hS2_capE : S₂.capE = 2 * (C.length + 1) := hcapE1
    have hS2_capI : S₂.capI = dstCapI := hcapI1
    have hS2_incN : S₂.incNext = S₁.incNext := rfl
    have hS2_tot : S₂.totalInc = S₁.totalInc := rfl
    have hS2_valid : S₂.Valid := by assumption
    have heNew_mem : i ∈ S₂.toHGraph.edges := by
      rw [‹S₂.toHGraph.edges = insert S₁.edgeNext S₁.toHGraph.edges›, hedgeN1]
      exact Finset.mem_insert_self _ _
    have heNew_emp : S₂.toHGraph.inc i = ∅ := by
      rwa [← hedgeN1]
    have hvB_e₀ : ∀ v ∈ S.toHGraph.inc e₀, 1 ≤ vMark.getD v 0 ∧ vMark.getD v 0 - 1 < S₂.capV := by
      intro v hv
      obtain ⟨j, hj, _, hmj⟩ := hvM_mem v (HGraph.mem_edgeVerts.mpr ⟨e₀, he₀_memC, hv⟩)
      wr_omega
    have hvInj_e₀ : ∀ u ∈ S.toHGraph.inc e₀, ∀ v ∈ S.toHGraph.inc e₀,
        vMark.getD u 0 = vMark.getD v 0 → u = v := fun u hu v hv =>
      hvM_inj u (HGraph.mem_edgeVerts.mpr ⟨e₀, he₀_memC, hu⟩) v
        (HGraph.mem_edgeVerts.mpr ⟨e₀, he₀_memC, hv⟩)
    have hdeg2 : ∀ u < S₂.capV, S₂.vDeg.getD u 0 + 1 < 2 ^ w := fun u hu => by
      have : S₂.vDeg.getD u 0 = S₁.vDeg.getD u 0 := rfl
      have := hinv.vDeg_le u (by wr_omega); wr_omega
    sep_step from (L, S, vMark, e₀, L'', S₂, i)
    sep_step
    · rw [hdrop_eq, List.map_cons, List.sum_cons]; wr_omega
    · refine ⟨by wr_omega, by assumption, by rw [‹S''.capV = S₂.capV›]; exact hcapV1,
        by rw [‹S''.capE = S₂.capE›]; exact hcapE1, by rw [‹S''.capI = S₂.capI›]; exact hcapI1,
        by rw [‹S''.edgeNext = S₂.edgeNext›]; dsimp only [S₂, HGState.addEdge]; wr_omega,
        ?_, ?_, fun u hu => ?_, ?_, fun j hj => ?_⟩
      · rw [‹S''.incNext = S₂.incNext + (S.toHGraph.inc e₀).card›, htake_eq, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton]
        change S₁.incNext + (S.toHGraph.inc e₀).card = _; wr_omega
      · rw [‹S''.totalInc = S₂.totalInc + (S.toHGraph.inc e₀).card›, htake_eq, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton]
        change S₁.totalInc + (S.toHGraph.inc e₀).card = _; wr_omega
      · have h1 := ‹∀ u < S₂.capV, S''.vDeg.getD u 0 ≤ S₂.vDeg.getD u 0 + 1› u (by rw [← hcapV1] at hu; exact hu)
        have h2 := hinv.vDeg_le u hu
        change S''.vDeg.getD u 0 ≤ i + 1
        have : S₂.vDeg.getD u 0 = S₁.vDeg.getD u 0 := rfl; wr_omega
      · rw [‹S''.toHGraph.edges = S₂.toHGraph.edges›, ‹S₂.toHGraph.edges = insert S₁.edgeNext S₁.toHGraph.edges›,
          hedgeN1, hinv.edges, Finset.range_add_one]
      · by_cases hji : j = i
        · subst j; assumption
        · have hjlt : j < i := by wr_omega
          rw [‹∀ e' ≠ i, S''.toHGraph.inc e' = S₂.toHGraph.inc e'› j hji,
            ‹∀ e' ≠ S₁.edgeNext, S₂.toHGraph.inc e' = S₁.toHGraph.inc e'› j (by wr_omega),
            hinv.inc_mapped j hjlt]
  · -- Loop exit: all `C.length` edges copied; now add `eCompl = C.length` and clear marks
    have hieq : i = C.length := by have := hinv.hi; wr_omega
    subst i
    have htake_all : C.take C.length = C := List.take_length
    have hcapV1 := hinv.capV
    have hcapE1 := hinv.capE
    have hcapI1 := hinv.capI
    have hedgeN1 := hinv.edgeNext
    have hincN1 : S₁.incNext = 1 + sumInc := by rw [hinv.incNext, htake_all]
    have htot1 : S₁.totalInc = sumInc := by rw [hinv.totalInc, htake_all]
    have hnum1 : S₁.numEdges = C.length := by rw [hinv.valid.numEdges_eq, hinv.edges, Finset.card_range]
    have hL''_b : L''.descP + 13 < 2 ^ w ∧ L''.hdrP + 4 < 2 ^ w ∧
        L''.vDegP + vLen < 2 ^ w ∧ L''.vIncHeadP + vLen < 2 ^ w ∧
        L''.eActiveP + (2 * (C.length + 1)) < 2 ^ w ∧ L''.eSizeP + (2 * (C.length + 1)) < 2 ^ w ∧
        L''.eIncHeadP + (2 * (C.length + 1)) < 2 ^ w ∧
        L''.incVP + dstCapI < 2 ^ w ∧ L''.incEP + dstCapI < 2 ^ w ∧
        L''.viPrevP + dstCapI < 2 ^ w ∧ L''.viNextP + dstCapI < 2 ^ w ∧
        L''.eiNextP + dstCapI < 2 ^ w := by
      rw [hL''_eq, hvLen_eq]; exact ⟨hL'_bounds.1, hL'_bounds.2.1, hL'_bounds.2.2.1,
        hL'_bounds.2.2.2.1, hL'_bounds.2.2.2.2.2.1, hL'_bounds.2.2.2.2.2.2.1,
        hL'_bounds.2.2.2.2.2.2.2.1, hL'_bounds.2.2.2.2.2.2.2.2.1, hL'_bounds.2.2.2.2.2.2.2.2.2.1,
        hL'_bounds.2.2.2.2.2.2.2.2.2.2.1, hL'_bounds.2.2.2.2.2.2.2.2.2.2.2.1,
        hL'_bounds.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hV1 := hinv.valid
    obtain ⟨hLb1, hLb2, hLb3, hLb4, hLb5, hLb6, hLb7, hLb8, hLb9, hLb10, hLb11, hLb12⟩ := hL''_b
    sep_step from (L'', S₁)
    wr_set S₂ := S₁.addEdge
    have hS2_capV : S₂.capV = vLen := hcapV1
    have hS2_capE : S₂.capE = 2 * (C.length + 1) := hcapE1
    have hS2_capI : S₂.capI = dstCapI := hcapI1
    have hS2_incN : S₂.incNext = S₁.incNext := rfl
    have hS2_tot : S₂.totalInc = S₁.totalInc := rfl
    have hS2_valid : S₂.Valid := by assumption
    have heC_mem : C.length ∈ S₂.toHGraph.edges := by
      rw [‹S₂.toHGraph.edges = insert S₁.edgeNext S₁.toHGraph.edges›, hedgeN1]
      exact Finset.mem_insert_self _ _
    have heC_emp : S₂.toHGraph.inc C.length = ∅ := by rwa [← hedgeN1]
    have hCsub' : C.toFinset ⊆ S.toHGraph.edges := fun e he => hCsub e (List.mem_toFinset.mp he)
    have hbd_subV : S.toHGraph.bd C.toFinset ⊆ S.toHGraph.edgeVerts C.toFinset :=
      S.toHGraph.bd_subset_edgeVerts hCsub'
    have hbd_props : ∀ v ∈ bdOut'.take bdLen,
        v < S.capV ∧ 1 ≤ vMark.getD v 0 ∧ vMark.getD v 0 - 1 < S₂.capV := fun v hv => by
      have hv_bd : v ∈ S.toHGraph.bd C.toFinset := by rw [← hbdOut'_set, List.mem_toFinset]; exact hv
      have hv_V := hbd_subV hv_bd
      obtain ⟨j, hj, hgv, hmj⟩ := hvM_mem v hv_V
      have hv_in : v ∈ vOut'.take vLen := by rw [← List.mem_toFinset, hvOut'_set]; exact hv_V
      have : S₂.capV = vLen := hcapV1
      exact ⟨hvOut'_ltV v hv_in, by wr_omega, by wr_omega⟩
    have hbd_inj : ∀ u ∈ bdOut'.take bdLen, ∀ v ∈ bdOut'.take bdLen,
        vMark.getD u 0 = vMark.getD v 0 → u = v := fun u hu v hv =>
      hvM_inj u (hbd_subV (by rw [← hbdOut'_set, List.mem_toFinset]; exact hu))
        v (hbd_subV (by rw [← hbdOut'_set, List.mem_toFinset]; exact hv))
    have hdeg2 : ∀ u < S₂.capV, S₂.vDeg.getD u 0 + 1 < 2 ^ w := fun u hu => by
      have : S₂.capV = vLen := hcapV1
      have : S₂.vDeg.getD u 0 = S₁.vDeg.getD u 0 := rfl
      have := hinv.vDeg_le u (by wr_omega); wr_omega
    sep_step from (L, S, vMark, L'', S₂, C.length, bdOut', bdLen)
    sep_step from (L, S, vMark, vOut', vLen)
    have hfinalV : S''.capV = capV' := by
      rw [‹S''.capV = S₂.capV›, hS2_capV, hvLen_eq]
    have hfinalE : S''.capE = 2 * (C.length + 1) := by
      rw [‹S''.capE = S₂.capE›, hS2_capE]
    have hfinalI : S''.capI = dstCapI := by
      rw [‹S''.capI = S₂.capI›, hS2_capI]
    have hfinalNext : S''.edgeNext = C.length + 1 := by
      rw [‹S''.edgeNext = S₂.edgeNext›]
      change S₁.edgeNext + 1 = C.length + 1
      rw [hedgeN1]
    have hfinalInc : S''.incNext = 1+sumInc+S.toHGraph.lam C.toFinset := by
      rw [‹S''.incNext = S₂.incNext+bdLen›,hS2_incN,hincN1,hbdLen_eq]
    rw [hL''_eq, hvLen_eq]
    sep_run
    · rw [‹S''.toHGraph.edges = S₂.toHGraph.edges›, ‹S₂.toHGraph.edges = insert S₁.edgeNext S₁.toHGraph.edges›,
        hedgeN1, hinv.edges, Finset.range_add_one]
    · intro k hk
      have hne : k ≠ C.length := by wr_omega
      rw [‹∀ e' ≠ C.length, S''.toHGraph.inc e' = S₂.toHGraph.inc e'› k hne,
        ‹∀ e' ≠ S₁.edgeNext, S₂.toHGraph.inc e' = S₁.toHGraph.inc e'› k (by wr_omega),
        hinv.inc_mapped k hk, Finset.image_image]
      ext v; simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨j, _, hgj, hmj⟩ := hvM_mem u (HGraph.mem_edgeVerts.mpr ⟨C[k]'hk, List.mem_toFinset.mpr (List.getElem_mem hk), hu⟩)
        rw [hmj, Nat.add_sub_cancel, hgj]; exact hu
      · intro hv
        obtain ⟨j, _, hgj, hmj⟩ := hvM_mem v (HGraph.mem_edgeVerts.mpr ⟨C[k]'hk, List.mem_toFinset.mpr (List.getElem_mem hk), hv⟩)
        exact ⟨v, hv, by rw [hmj, Nat.add_sub_cancel, hgj]⟩
    · rw [‹S''.toHGraph.inc C.length = (bdOut'.take bdLen).toFinset.image _›, hbdOut'_set, Finset.image_image]
      ext v; simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨j, _, hgj, hmj⟩ := hvM_mem u (hbd_subV hu)
        rw [hmj, Nat.add_sub_cancel, hgj]; exact hu
      · intro hv
        obtain ⟨j, _, hgj, hmj⟩ := hvM_mem v (hbd_subV hv)
        exact ⟨v, hv, by rw [hmj, Nat.add_sub_cancel, hgj]⟩
    · intro e' he' j hj
      have hV'' : S''.Valid := by assumption
      have ⟨he'_lt, ha'⟩ := hV''.mem_edges_iff.mp he'
      simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map] at hj
      obtain ⟨s, hs, rfl⟩ := hj
      have hlt := (((hV''.eSLL e' (lt_of_lt_of_le he'_lt hV''.edgeNext_le)).1 ha').2.2.2 s hs).2
      have : S''.capV = vLen := by rw [‹S''.capV = S₂.capV›]; exact hcapV1
      wr_omega
  · have hsum_le := hgOps_sum_inc_le_edgeSetWork S.toHGraph C
    simp only [edgeSetWork, List.drop_zero] at hsum_le ⊢
    wr_omega
  · refine ⟨Nat.zero_le _, emptyHGState_valid (by wr_omega), rfl, rfl, rfl, rfl, rfl, rfl,
      fun u hu => by simp [emptyHGState], by simp [emptyHGState, HGState.toHGraph],
      fun _ h => by wr_omega⟩

end MinorDecomp
