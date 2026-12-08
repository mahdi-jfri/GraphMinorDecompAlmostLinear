module

public import MinorDecomp.Lean.HGraphDelBd
public import MinorDecomp.Lean.TangleUnbr
public import MinorDecomp.Wram.Components
import MinorDecomp.Wram.FastArithHook

/-!
# In-place contraction of an edge set in a stored hypergraph (Korhonen, Lemma 3.12)

* Helper lemmas on `hgAssn` and on `edgeSetWork G C = Σ_{e ∈ C} (|V(e)| + 1) + 1`, the cost
  measure of Korhonen, Lemmas 3.11–3.13.
* `hgAddIncList`: add a list of distinct vertices to a new empty hyperedge.
* **Korhonen, Lemma 3.12 (`lem:hypergraph_impl4`)**: `hgContractInPlace` — given a duplicate-free
  list `C ⊆ E(G)`, turns the stored representation of `G` into `G ◁ C` in place, preserving all
  edge IDs in `C̄` and vertex IDs in `V(C̄)`, and returning the new edge ID `e_C`, in time
  `O(edgeSetWork G C) = O(|C| · (rank(G) + 1) + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

lemma hgOps_assn_unfold (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark *
      Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
      Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext := rfl

lemma hgOps_getElem_mem_take {l : List ℕ} {i n : ℕ} (hi : i < n) (hn : n ≤ l.length) :
    l[i]'(lt_of_lt_of_le hi hn) ∈ l.take n := by
  have h1 : i < (l.take n).length := by rw [List.length_take]; wr_omega
  have h2 : (l.take n)[i]'h1 = l[i]'(lt_of_lt_of_le hi hn) := List.getElem_take
  rw [← h2]; exact List.getElem_mem h1

lemma hgOps_sum_inc_le_edgeSetWork (G : HGraph ℕ ℕ) (C : List ℕ) :
    (C.map fun e => (G.inc e).card).sum ≤ edgeSetWork G C := by
  unfold edgeSetWork
  have h : (C.map fun e => (G.inc e).card).sum ≤ (C.map fun e => (G.inc e).card + 1).sum := by
    induction C with
    | nil => simp
    | cons _ _ ih => simp [List.map_cons, List.sum_cons]; wr_omega
  wr_omega

lemma hgOps_len_le_edgeSetWork (G : HGraph ℕ ℕ) (C : List ℕ) :
    C.length ≤ edgeSetWork G C := by
  unfold edgeSetWork
  have h : C.length ≤ (C.map fun e => (G.inc e).card + 1).sum := by
    induction C with
    | nil => simp
    | cons _ _ ih => simp [List.map_cons, List.sum_cons]; wr_omega
  wr_omega

lemma hgOps_edgeVerts_card_le_sum_inc (G : HGraph ℕ ℕ) (C : List ℕ) :
    (G.edgeVerts C.toFinset).card ≤ (C.map fun e => (G.inc e).card).sum := by
  induction C with
  | nil => simp
  | cons e rest ih =>
    simp only [List.toFinset_cons, HGraph.edgeVerts, Finset.biUnion_insert, List.map_cons, List.sum_cons]
    have h1 := Finset.card_union_le (G.inc e) (rest.toFinset.biUnion G.inc)
    dsimp only [HGraph.edgeVerts] at ih
    wr_omega

lemma hgOps_lam_le_sum_inc (G : HGraph ℕ ℕ) {C : List ℕ} (hC : ∀ e ∈ C, e ∈ G.edges) :
    G.lam C.toFinset ≤ (C.map fun e => (G.inc e).card).sum := by
  have hsub : C.toFinset ⊆ G.edges := fun e he => hC e (List.mem_toFinset.mp he)
  exact (Finset.card_le_card (G.bd_subset_edgeVerts hsub)).trans (hgOps_edgeVerts_card_le_sum_inc G C)


/-! ## Helper: add a list of distinct vertices to a freshly created empty hyperedge -/

/-- Add every vertex `vs[0..len-1]` to active hyperedge `e` via `addIncP`, in `O(len + 1)`. -/
wram_def hgAddIncList (addIncP : ℕ) (descP, e, vsPtr, len) {
  i := 0
  while i < len {
    v := mem[vsPtr + i]
    s := addIncP(descP, e, v)
    i := i + 1
  }
  return 0
}

def hgAddIncListSpec (w : ℕ) : Spec (HGLayout × HGState × ℕ × List ℕ × ℕ) where
  pre := fun (L, S, e, vs, len) args =>
    ⨆ (vsPtr : ℕ),
      ⌜args = [L.descP, e, vsPtr, len] ∧ S.Valid ∧
        e ∈ S.toHGraph.edges ∧ S.toHGraph.inc e = ∅ ∧
        len ≤ vs.length ∧ (vs.take len).Nodup ∧
        (∀ v ∈ vs.take len, v < S.capV) ∧
        S.incNext + len ≤ S.capI ∧
        S.totalInc + len < 2 ^ w ∧
        (∀ v < S.capV, S.vDeg.getD v 0 + 1 < 2 ^ w) ∧
        len < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.hdrP + 4 < 2 ^ w ∧
        L.vDegP + S.capV < 2 ^ w ∧ L.vIncHeadP + S.capV < 2 ^ w ∧
        L.eSizeP + S.capE < 2 ^ w ∧ L.eIncHeadP + S.capE < 2 ^ w ∧
        L.incVP + S.capI < 2 ^ w ∧ L.incEP + S.capI < 2 ^ w ∧
        L.viPrevP + S.capI < 2 ^ w ∧ L.viNextP + S.capI < 2 ^ w ∧
        L.eiNextP + S.capI < 2 ^ w ∧ vsPtr + vs.length < 2 ^ w⌝ *
      hgAssn L S * Assn.list vsPtr vs
  post := fun (L, S, e, vs, len) args r =>
    ⨆ (vsPtr : ℕ) (S' : HGState),
      ⌜args = [L.descP, e, vsPtr, len] ∧ r = 0 ∧ S'.Valid ∧
        S'.capV = S.capV ∧ S'.capE = S.capE ∧ S'.capI = S.capI ∧
        S'.edgeNext = S.edgeNext ∧ S'.incNext = S.incNext + len ∧
        S'.totalInc = S.totalInc + len ∧
        S'.toHGraph.edges = S.toHGraph.edges ∧
        S'.toHGraph.inc e = (vs.take len).toFinset ∧
        ∀ e' ≠ e, S'.toHGraph.inc e' = S.toHGraph.inc e'⌝ *
      hgAssn L S' * Assn.list vsPtr vs

private structure AddIncListInv (S S₁ : HGState) (e : ℕ) (vs : List ℕ) (len i : ℕ) : Prop where
  hi : i ≤ len
  valid : S₁.Valid
  capV : S₁.capV = S.capV
  capE : S₁.capE = S.capE
  capI : S₁.capI = S.capI
  edgeNext : S₁.edgeNext = S.edgeNext
  incNext : S₁.incNext = S.incNext + i
  totalInc : S₁.totalInc = S.totalInc + i
  vDeg_le : ∀ v < S.capV, S₁.vDeg.getD v 0 ≤ S.vDeg.getD v 0 + if v ∈ vs.take i then 1 else 0
  edges : S₁.toHGraph.edges = S.toHGraph.edges
  inc_e : S₁.toHGraph.inc e = (vs.take i).toFinset
  inc_other : ∀ e' ≠ e, S₁.toHGraph.inc e' = S.toHGraph.inc e'

theorem hgAddIncList_meets {w : ℕ} {p : Program} {f addIncP : ℕ}
    (hp : p.procs[f]? = some (hgAddIncList addIncP))
    (hadd : Meets w p addIncP ((hgAddIncSpec w).withCost fun _ _ => 200)) :
    Meets w p f ((hgAddIncListSpec w).withCost fun x _ => 240 * x.2.2.2.2 + 50) := by
  sep_enter ⟨L, S, e, vs, len⟩ with hV he hemp hlen hnd hlt hcapI htot hdeg hlenW hdesc hhdr hvD hvH heS heH hiV hiE hviP hviN heiN hvsP
  sep_step
  -- Registers: [descP, e, vsPtr, len, i, v, s]
  sep_while (fun (q : ℕ × HGState × ℕ × ℕ) =>
    (⟨[L.descP, e, vsPtr, len, q.1, q.2.2.1, q.2.2.2],
      AddIncListInv S q.2.1 e vs len q.1,
      240 * (len - q.1) + 25,
      [hgAssn L q.2.1, Assn.list vsPtr vs]⟩ : SInv))
    (fun q => len - q.1)
    from (0, S, 0, 0)
    with ⟨i, S₁, v_r, s_r⟩
  · have hi_vs : i < vs.length := lt_of_lt_of_le hcond hlen
    wr_set v₀ := vs[i]'hi_vs
    have hv_in_all : v₀ ∈ vs.take len := hgOps_getElem_mem_take hcond hlen
    have hv_lt : v₀ < S.capV := hlt v₀ hv_in_all
    have hv_not_prev : v₀ ∉ vs.take i := by
      intro hm
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
      have hj_i : j < i := by rw [List.length_take] at hj; wr_omega
      rw [List.getElem_take] at hjeq
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have h1 : j < (vs.take len).length := by rw [List.length_take]; wr_omega
      have h2 : i < (vs.take len).length := by rw [List.length_take]; wr_omega
      have heq := hinj (a₁ := ⟨j, h1⟩) (a₂ := ⟨i, h2⟩) (by simpa [v₀] using hjeq)
      have : j = i := congrArg Fin.val heq; wr_omega
    have hv_not_inc : v₀ ∉ S₁.toHGraph.inc e := by
      rw [hinv.inc_e, List.mem_toFinset]; exact hv_not_prev
    have he1 : e ∈ S₁.toHGraph.edges := by rw [hinv.edges]; exact he
    have hdeg1 : S₁.vDeg.getD v₀ 0 + 1 < 2 ^ w := by
      have hd1 := hinv.vDeg_le v₀ hv_lt
      rw [ite_eq_right hv_not_prev] at hd1
      have := hdeg v₀ hv_lt; wr_omega
    have hsz1 : S₁.eSize.getD e 0 + 1 < 2 ^ w := by
      rw [hinv.valid.eSize_eq_card_inc he1, hinv.inc_e]
      have hle1 : (vs.take i).toFinset.card ≤ (vs.take i).length := List.toFinset_card_le _
      have hle2 : (vs.take i).length ≤ i := List.length_take_le i vs
      wr_omega
    have htake_succ : vs.take (i + 1) = vs.take i ++ [v₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_vs, Option.toList_some]
    have hcapV1 := hinv.capV
    have hcapE1 := hinv.capE
    have hcapI1 := hinv.capI
    have hincN1 := hinv.incNext
    have htot1 := hinv.totalInc
    have hV1 := hinv.valid
    sep_step
    sep_step from (L, S₁, e, v₀)
    sep_step
    refine ⟨by wr_omega, by assumption, hcapV1, hcapE1, hcapI1, hinv.edgeNext,
      by dsimp only [HGState.addInc]; wr_omega, by dsimp only [HGState.addInc]; wr_omega,
      fun u hu => ?_, by rw [← hinv.edges]; assumption, ?_, fun e' hne => ?_⟩
    · have hlen_vD1 : S₁.vDeg.length = S.capV := by rw [hinv.valid.len_vDeg, hcapV1]
      dsimp only [HGState.addInc]
      simp only [htake_succ, List.mem_append, List.mem_singleton]
      by_cases huv : u = v₀
      · subst u
        rw [hg_getD_set_self (by wr_omega : v₀ < S₁.vDeg.length), ite_eq_left (Or.inr rfl)]
        have hd1 := hinv.vDeg_le v₀ hv_lt
        rw [ite_eq_right hv_not_prev] at hd1; wr_omega
      · rw [hg_getD_set_ne (Ne.symm huv)]
        have hd1 := hinv.vDeg_le u hu
        by_cases hm : u ∈ vs.take i
        · rw [ite_eq_left hm] at hd1; rw [ite_eq_left (Or.inl hm)]; exact hd1
        · rw [ite_eq_right hm] at hd1; rw [ite_eq_right (by tauto)]; exact hd1
    · rw [htake_succ, ‹(S₁.addInc e v₀).toHGraph.inc e = insert v₀ (S₁.toHGraph.inc e)›, hinv.inc_e]
      ext x; simp [or_comm]
    · rw [← hinv.inc_other e' hne]; exact ‹∀ e' ≠ e, (S₁.addInc e v₀).toHGraph.inc e' = S₁.toHGraph.inc e'› e' hne
  · have hieq : i = len := by have := hinv.hi; wr_omega
    subst hieq
    sep_run
    · exact hinv.valid
    · exact hinv.capV
    · exact hinv.capE
    · exact hinv.capI
    · exact hinv.edgeNext
    · exact hinv.incNext
    · exact hinv.totalInc
    · exact hinv.edges
    · exact hinv.inc_e
    · exact hinv.inc_other
  · refine ⟨Nat.zero_le _, hV, rfl, rfl, rfl, rfl, by simp, by simp,
      fun _ _ => by simp, rfl, by simpa using hemp, fun _ _ => rfl⟩

/-! ## Korhonen, Lemma 3.12 (`lem:hypergraph_impl4`): `hgContractInPlace` -/

/-- **Korhonen, Lemma 3.12 (`lem:hypergraph_impl4`)**:
Given a duplicate-free list `C` of active hyperedges of `G`, turns `G` into `G ◁ C` in place,
preserving all edge IDs in `C̄` and vertex IDs in `V(C̄)`, and returning the new edge ID `e_C`,
in `O(edgeSetWork G C) = O(|C| · (rank(G) + 1) + 1)` time. -/
wram_def hgContractInPlace (computeBdP delEdgeP addEdgeP addIncListP : ℕ)
    (descP, cPtr, cLen, vOut, bdOut, outHdr) {
  bdLen := computeBdP(descP, cPtr, cLen, vOut, bdOut, outHdr)
  i := 0
  while i < cLen {
    e := mem[cPtr + i]
    x := delEdgeP(descP, e)
    i := i + 1
  }
  eNew := addEdgeP(descP)
  x := addIncListP(descP, eNew, bdOut, bdLen)
  return eNew
}

def hgContractInPlaceSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ) where
  pre := fun (L, S, C, vOut, bdOut) args =>
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ),
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr] ∧ S.Valid ∧
        C.Nodup ∧ (∀ e ∈ C, e ∈ S.toHGraph.edges) ∧
        (C.map fun e => (S.toHGraph.inc e).card).sum ≤ vOut.length ∧
        (C.map fun e => (S.toHGraph.inc e).card).sum ≤ bdOut.length ∧
        S.edgeNext < S.capE ∧
        S.incNext + S.toHGraph.lam C.toFinset ≤ S.capI ∧
        S.numEdges + 1 < 2 ^ w ∧
        S.totalInc + S.toHGraph.lam C.toFinset < 2 ^ w ∧
        (∀ v < S.capV, S.vDeg.getD v 0 + 1 < 2 ^ w) ∧
        C.length + 1 < 2 ^ w ∧
        (C.map fun e => (S.toHGraph.inc e).card).sum + 1 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.hdrP + 4 < 2 ^ w ∧
        L.vDegP + S.capV < 2 ^ w ∧ L.vIncHeadP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eActiveP + S.capE < 2 ^ w ∧ L.eSizeP + S.capE < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧
        L.incVP + S.capI < 2 ^ w ∧ L.incEP + S.capI < 2 ^ w ∧
        L.viPrevP + S.capI < 2 ^ w ∧ L.viNextP + S.capI < 2 ^ w ∧
        L.eiNextP + S.capI < 2 ^ w ∧
        cPtr + C.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w ∧ outHdr + 2 < 2 ^ w⌝ *
      hgAssn L S * Assn.list cPtr C * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (outHdr ↦ a0) * (outHdr + 1 ↦ a1)
  post := fun (L, S, C, vOut, bdOut) args eNew =>
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (S' : HGState) (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ) (bdLen : ℕ),
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr] ∧
        S'.Valid ∧ eNew = S.edgeNext ∧ eNew ∉ S.toHGraph.edges ∧
        S'.toHGraph.edges = insert eNew (S.toHGraph.edges \ C.toFinset) ∧
        S'.toHGraph.inc eNew = S.toHGraph.bd C.toFinset ∧
        (∀ e ∈ S.toHGraph.edges \ C.toFinset, S'.toHGraph.inc e = S.toHGraph.inc e) ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length⌝ *
      hgAssn L S' * Assn.list cPtr C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen)

end MinorDecomp
