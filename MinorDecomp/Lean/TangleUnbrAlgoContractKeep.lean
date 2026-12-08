module

public import MinorDecomp.Lean.HGraphOpsBase
import MinorDecomp.Wram.FastArithHook

/-!
# Keeping local-store reservations through a chipping contraction

Lemma 11.4 repeatedly contracts discovered chips in the remaining torso.
The existing in-place contraction already preserves the allocated arrays.
This file proves its capacity and allocation-counter postconditions as well
as its graph contract, using the deletion-loop invariant and the same
boundary insertion. No new procedure is introduced.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The in-place contraction contract with its unchanged capacities and
exact next edge and incidence counters retained for the chipping loop. -/
def connChipContractKeepSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ) where
  pre := (hgContractInPlaceSpec w).pre
  post := fun (L, S, C, vOut, bdOut) args eNew =>
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (S' : HGState) (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ) (bdLen : ℕ),
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr] ∧
        S'.Valid ∧ eNew = S.edgeNext ∧ eNew ∉ S.toHGraph.edges ∧
        S'.toHGraph.edges = insert eNew (S.toHGraph.edges \ C.toFinset) ∧
        S'.toHGraph.inc eNew = S.toHGraph.bd C.toFinset ∧
        (∀ e ∈ S.toHGraph.edges \ C.toFinset, S'.toHGraph.inc e = S.toHGraph.inc e) ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
        S'.capV = S.capV ∧ S'.capE = S.capE ∧ S'.capI = S.capI ∧
        S'.edgeNext = S.edgeNext+1 ∧
        S'.incNext = S.incNext+S.toHGraph.lam C.toFinset⌝ *
      hgAssn L S' * Assn.list cPtr C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen)

private structure ContractKeepInv (S S₁ : HGState) (C : List ℕ) (i : ℕ) : Prop where
  hi : i ≤ C.length
  valid : S₁.Valid
  capV : S₁.capV = S.capV
  capE : S₁.capE = S.capE
  capI : S₁.capI = S.capI
  edgeNext : S₁.edgeNext = S.edgeNext
  incNext : S₁.incNext = S.incNext
  numEdges_le : S₁.numEdges ≤ S.numEdges
  totalInc_le : S₁.totalInc ≤ S.totalInc
  vDeg_le : ∀ v < S.capV, S₁.vDeg.getD v 0 ≤ S.vDeg.getD v 0
  edges : S₁.toHGraph.edges = S.toHGraph.edges \ (C.take i).toFinset
  inc : ∀ e ∈ S₁.toHGraph.edges, S₁.toHGraph.inc e = S.toHGraph.inc e

set_option maxHeartbeats 600000 in
/-- The existing in-place contraction keeps all reserved capacities and
advances its two allocation counters by exactly the inserted boundary. Its
cost stays `700 * edgeSetWork G C + 450`. -/
theorem connChipContractKeep_meets {w : ℕ} {p : Program}
    {f computeBdP delEdgeP addEdgeP addIncListP : ℕ}
    (hp : p.procs[f]? = some (hgContractInPlace computeBdP delEdgeP addEdgeP addIncListP))
    (hbd : Meets w p computeBdP ((hgComputeBdSpec w).withCost fun x _ => 220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hdel : Meets w p delEdgeP ((hgDelEdgeSpec w).withCost fun x _ => 180 * (x.2.1.toHGraph.inc x.2.2).card + 100))
    (haddE : Meets w p addEdgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (haddL : Meets w p addIncListP ((hgAddIncListSpec w).withCost fun x _ => 240 * x.2.2.2.2 + 50)) :
    Meets w p f ((connChipContractKeepSpec w).withCost fun x _ => 700 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 450) := by
  sep_enter ⟨L, S, C, vOut, bdOut⟩ with hV hndC hCsub hcapVOut hcapBOut hcapE hcapI hnumW htotW hdegW hlenW hsumW hdesc hhdr hvD hvH hvM heA heS heH hiV hiE hviP hviN heiN hcP hvOutP hbdOutP hhdrP
  sep_step from (L, S, C, vOut, bdOut)
  sep_step
  -- Registers: [descP, cPtr, cLen, vOut, bdOut, outHdr, bdLen, i, e, x, eNew]
  sep_while (fun (q : ℕ × HGState × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, cPtr, C.length, vOutP, bdOutP, outHdr, bdLen, q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2],
      ContractKeepInv S q.2.1 C q.1,
      200 * ((C.drop q.1).map fun e => (S.toHGraph.inc e).card + 1).sum + 240 * bdLen + 220,
      [hgAssn L q.2.1, Assn.list cPtr C, Assn.list vOutP vOut', Assn.list bdOutP bdOut',
        (outHdr ↦ vLen), (outHdr + 1 ↦ bdLen)]⟩ : SInv))
    (fun q => C.length - q.1)
    from (0, S, 0, 0, 0)
    with ⟨i, S₁, e_r, x_r, eNew_r⟩
  · wr_set e₀ := C[i]'hcond
    have hdrop_eq : C.drop i = e₀ :: C.drop (i + 1) := List.drop_eq_getElem_cons hcond
    have htake_eq : C.take (i + 1) = C.take i ++ [e₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hcond, Option.toList_some]
    have he₀_not_prev : e₀ ∉ C.take i := by
      intro hm
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
      have hj_i : j < i := by rw [List.length_take] at hj; wr_omega
      rw [List.getElem_take] at hjeq
      have hinj := List.nodup_iff_injective_getElem.mp hndC
      have heq := hinj (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨i, hcond⟩) (by simpa [e₀] using hjeq)
      have : j = i := congrArg Fin.val heq; wr_omega
    have he₀_in1 : e₀ ∈ S₁.toHGraph.edges := by
      rw [hinv.edges, Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨hCsub e₀ (List.getElem_mem hcond), he₀_not_prev⟩
    have hinc_e₀ : S₁.toHGraph.inc e₀ = S.toHGraph.inc e₀ := hinv.inc e₀ he₀_in1
    have hV1 := hinv.valid
    have hcapV1 := hinv.capV
    have hcapE1 := hinv.capE
    have hcapI1 := hinv.capI
    sep_step
    sep_step from (L, S₁, e₀)
    sep_step
    · rw [hdrop_eq, List.map_cons, List.sum_cons, hinc_e₀]; wr_omega
    · have hdel_v : (S₁.delEdge e₀).Valid := by assumption
      have hdel_e : (S₁.delEdge e₀).toHGraph.edges = S₁.toHGraph.edges.erase e₀ := by assumption
      have hdel_i : ∀ e' ≠ e₀, (S₁.delEdge e₀).toHGraph.inc e' = S₁.toHGraph.inc e' := by assumption
      have hsub_e : (S₁.delEdge e₀).toHGraph.edges = S.toHGraph.edges \ (C.take (i + 1)).toFinset := by
        rw [hdel_e, hinv.edges, htake_eq, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
        ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
          Finset.notMem_empty, or_false]
        tauto
      refine ⟨by wr_omega, hdel_v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v hv => ?_, hsub_e, fun e' he' => ?_⟩
      · have : (S₁.delEdge e₀).capV = S₁.capV := by
          have := hinv.valid.len_vDeg; have := hdel_v.len_vDeg
          -- `unlinkSlots` preserves `capV`
          have hloop : ∀ (ls : List ℕ) (T : HGState), (T.unlinkSlots ls).capV = T.capV := by
            intro ls; induction ls with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
          exact hloop _ _
        wr_omega
      · have hloop : ∀ (ls : List ℕ) (T : HGState), (T.unlinkSlots ls).capE = T.capE := by
          intro ls; induction ls with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
        rw [← hcapE1]; exact hloop _ _
      · have hloop : ∀ (ls : List ℕ) (T : HGState), (T.unlinkSlots ls).capI = T.capI := by
          intro ls; induction ls with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
        rw [← hcapI1]; exact hloop _ _
      · have hloop : ∀ (ls : List ℕ) (T : HGState), (T.unlinkSlots ls).edgeNext = T.edgeNext := by
          intro ls; induction ls with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
        rw [← hinv.edgeNext]; exact hloop _ _
      · have hloop : ∀ (ls : List ℕ) (T : HGState), (T.unlinkSlots ls).incNext = T.incNext := by
          intro ls; induction ls with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
        rw [← hinv.incNext]; exact hloop _ _
      · rw [hdel_v.numEdges_eq, hdel_e, Finset.card_erase_of_mem he₀_in1, ← hinv.valid.numEdges_eq]
        have := hinv.numEdges_le; wr_omega
      · rw [hdel_v.totalInc_eq, hdel_e]
        have hsum1 : ∑ x ∈ S₁.toHGraph.edges.erase e₀, ((S₁.delEdge e₀).toHGraph.inc x).card =
            ∑ x ∈ S₁.toHGraph.edges.erase e₀, (S₁.toHGraph.inc x).card :=
          Finset.sum_congr rfl fun x hx => by rw [hdel_i x (Finset.mem_erase.mp hx).1]
        rw [hsum1]
        have hle := Finset.sum_le_sum_of_subset (f := fun x => (S₁.toHGraph.inc x).card) (Finset.erase_subset e₀ S₁.toHGraph.edges)
        rw [← hinv.valid.totalInc_eq] at hle; exact le_trans hle hinv.totalInc_le
      · have hv1 : v < (S₁.delEdge e₀).capV := by
          have hloop : ∀ (ls : List ℕ) (T : HGState), (T.unlinkSlots ls).capV = T.capV := by
            intro ls; induction ls with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
          have : (S₁.delEdge e₀).capV = S₁.capV := hloop _ _
          wr_omega
        rw [hdel_v.vDeg_eq_card_incEdges hv1]
        have hsub_inc : (S₁.delEdge e₀).toHGraph.incEdges v ⊆ S₁.toHGraph.incEdges v := by
          intro x hx
          simp only [HGraph.incEdges, Finset.mem_filter] at hx ⊢
          rw [hdel_e, Finset.mem_erase] at hx
          exact ⟨hx.1.2, (hdel_i x hx.1.1) ▸ hx.2⟩
        have hle := Finset.card_le_card hsub_inc
        rw [← hinv.valid.vDeg_eq_card_incEdges (by wr_omega)] at hle
        exact le_trans hle (hinv.vDeg_le v hv)
      · rw [hdel_e, Finset.mem_erase] at he'
        rw [hdel_i e' he'.1, hinv.inc e' he'.2]
  · -- Loop exit: all edges in `C` have been deleted from `S₁`
    have hieq : i = C.length := by have := hinv.hi; wr_omega
    subst hieq
    have htake_all : C.take C.length = C := List.take_length
    have hedges1 : S₁.toHGraph.edges = S.toHGraph.edges \ C.toFinset := by
      rw [hinv.edges, htake_all]
    have hcapV1 := hinv.capV
    have hcapE1 := hinv.capE
    have hcapI1 := hinv.capI
    have hedgeN1 := hinv.edgeNext
    have hincN1 := hinv.incNext
    have hnum1 := hinv.numEdges_le
    have htot1 := hinv.totalInc_le
    have hbdLen_eq : bdLen = S.toHGraph.lam C.toFinset := by assumption
    have hbd_set : (bdOut'.take bdLen).toFinset = S.toHGraph.bd C.toFinset := by rwa [hbdLen_eq]
    have hbd_nd : (bdOut'.take bdLen).Nodup := by rwa [hbdLen_eq]
    have hbd_ltV : ∀ v ∈ bdOut'.take bdLen, v < S₁.capV := fun v hv => by
      rw [← List.mem_toFinset, hbd_set] at hv
      have hv_in : v ∈ S.toHGraph.verts := S.toHGraph.bd_subset_verts C.toFinset hv
      obtain ⟨e', he'G, hve'⟩ := HGraph.mem_verts.mp hv_in
      have ⟨he'_lt, ha'⟩ := hV.mem_edges_iff.mp he'G
      simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map] at hve'
      obtain ⟨s, hs, rfl⟩ := hve'
      rw [hcapV1]
      exact (((hV.eSLL e' (lt_of_lt_of_le he'_lt hV.edgeNext_le)).1 ha').2.2.2 s hs).2
    have hV1 := hinv.valid
    sep_step from (L, S₁)
    wr_set S₂ := S₁.addEdge
    have heNew_mem : S₁.edgeNext ∈ S₂.toHGraph.edges := by
      rw [‹S₂.toHGraph.edges = insert S₁.edgeNext S₁.toHGraph.edges›]; exact Finset.mem_insert_self _ _
    have haddE_vDeg : ∀ v < S₂.capV, S₂.vDeg.getD v 0 + 1 < 2 ^ w := fun v hv => by
      have hv0 : v < S.capV := by dsimp only [S₂, HGState.addEdge] at hv; wr_omega
      have : S₂.vDeg.getD v 0 = S₁.vDeg.getD v 0 := rfl
      rw [this]; have := hinv.vDeg_le v hv0; have := hdegW v hv0; wr_omega
    have hbd_lt_w : bdLen < 2 ^ w := by
      have hlam_le := hgOps_lam_le_sum_inc S.toHGraph hCsub; wr_omega
    have hbd_le_bo : bdLen ≤ bdOut'.length := by wr_omega
    have hS2_capV : S₂.capV = S.capV := hcapV1
    have hS2_capE : S₂.capE = S.capE := hcapE1
    have hS2_capI : S₂.capI = S.capI := hcapI1
    have hS2_edgeNext : S₂.edgeNext = S.edgeNext+1 := by
      change S₁.edgeNext+1 = S.edgeNext+1
      rw [hedgeN1]
    have hS2_incNext : S₂.incNext = S.incNext := hincN1
    have hS2_totalInc : S₂.totalInc ≤ S.totalInc := htot1
    have hS2_inc_le : S₂.incNext + bdLen ≤ S₂.capI := by wr_omega
    have hS2_tot_lt : S₂.totalInc + bdLen < 2 ^ w := by wr_omega
    have hS2_valid : S₂.Valid := by assumption
    have hS2_emp : S₂.toHGraph.inc S₁.edgeNext = ∅ := by assumption
    have hL_vD : L.vDegP + S₂.capV < 2 ^ w := by wr_omega
    have hL_vH : L.vIncHeadP + S₂.capV < 2 ^ w := by wr_omega
    have hL_eS : L.eSizeP + S₂.capE < 2 ^ w := by wr_omega
    have hL_eH : L.eIncHeadP + S₂.capE < 2 ^ w := by wr_omega
    have hL_iV : L.incVP + S₂.capI < 2 ^ w := by wr_omega
    have hL_iE : L.incEP + S₂.capI < 2 ^ w := by wr_omega
    have hL_viP : L.viPrevP + S₂.capI < 2 ^ w := by wr_omega
    have hL_viN : L.viNextP + S₂.capI < 2 ^ w := by wr_omega
    have hL_eiN : L.eiNextP + S₂.capI < 2 ^ w := by wr_omega
    have hbd_ltV2 : ∀ v ∈ bdOut'.take bdLen, v < S₂.capV := by simpa [hS2_capV, hcapV1] using hbd_ltV
    sep_step from (L, S₂, S₁.edgeNext, bdOut', bdLen)
    sep_run
    · intro hmem; have := (hV.mem_edges_iff.mp hmem).1; wr_omega
    · rw [‹S'.toHGraph.inc S₁.edgeNext = (bdOut'.take bdLen).toFinset›, hbd_set]
    · intro e' he'
      have hne : e' ≠ S₁.edgeNext := fun heq => by
        rw [heq, hedgeN1] at he'
        have := (hV.mem_edges_iff.mp (Finset.mem_sdiff.mp he').1).1; wr_omega
      rw [‹∀ e' ≠ S₁.edgeNext, S'.toHGraph.inc e' = S₂.toHGraph.inc e'› e' hne,
        ‹∀ e' ≠ S₁.edgeNext, S₂.toHGraph.inc e' = S₁.toHGraph.inc e'› e' hne,
        hinv.inc e' (hedges1 ▸ he')]
  · have hlam_le := hgOps_lam_le_sum_inc S.toHGraph hCsub
    have hsum_le := hgOps_sum_inc_le_edgeSetWork S.toHGraph C
    simp only [edgeSetWork, List.drop_zero] at hsum_le ⊢
    wr_omega
  · refine ⟨Nat.zero_le _, hV, rfl, rfl, rfl, rfl, rfl, le_refl _, le_refl _,
      fun _ _ => le_refl _, by simp, fun _ _ => rfl⟩


end MinorDecomp
