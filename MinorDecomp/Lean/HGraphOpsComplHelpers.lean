module

public import MinorDecomp.Lean.HGraphOpsBase
import MinorDecomp.Wram.FastArithHook

/-!
# Helpers for the contraction of the complement of an edge set (Korhonen, Lemma 3.11)

The four helper programs of `hgContractCompl` (`HGraphOpsCompl.lean`): `hgCopyEdgeMapped` copies
one hyperedge with its vertices renamed, `hgMarkCompact` and `hgClearMarks` number and unnumber
the vertices of a list, and `hgAddMappedList` adds a renamed vertex list to a new hyperedge.

That program proves **Korhonen, Lemma 3.11 (`lem:hypergraph_impl3`)**: given `C ⊆ E(G)`, it builds
a fresh `HGStore` representing `G ◁ C̄` on compact vertices `0 .. |V(C)| - 1` (with inverse map
`vOut[0..|V(C)|-1]` to `V_G(C)`) and edges `0 .. |C|` (`i < |C|` mapping to `C[i]`, and `|C|`
being `e_{C̄}`), restoring `G` unchanged, in time `O(edgeSetWork G C)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Korhonen, Lemma 3.11 (`lem:hypergraph_impl3`): `hgContractCompl` -/

/-- Helper: copy all vertices of active edge `e` in `srcDescP` into active empty edge `dstE` in
`dstDescP`, translating each vertex `v` to `vMark[v] - 1`, in `O(|V(e)| + 1)`. -/
wram_def hgCopyEdgeMapped (addIncP : ℕ) (srcDescP, e, dstDescP, dstE) {
  vMarkP := mem[srcDescP + 3]
  eIncHeadP := mem[srcDescP + 6]
  incVP := mem[srcDescP + 8]
  eiNextP := mem[srcDescP + 12]
  cur := mem[eIncHeadP + e]
  while 0 < cur {
    v := mem[incVP + cur]
    mv := mem[vMarkP + v]
    nxt := mem[eiNextP + cur]
    s := addIncP(dstDescP, dstE, mv - 1)
    cur := nxt
  }
  return 0
}

def hgCopyEdgeMappedSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × ℕ × HGLayout × HGState × ℕ) where
  pre := fun (L, S, vMark, e, L', S', dstE) args =>
    ⌜args = [L.descP, e, L'.descP, dstE] ∧ S.Valid ∧ S'.Valid ∧
      e ∈ S.toHGraph.edges ∧ dstE ∈ S'.toHGraph.edges ∧ S'.toHGraph.inc dstE = ∅ ∧
      vMark.length = S.capV ∧
      (∀ v ∈ S.toHGraph.inc e, 1 ≤ vMark.getD v 0 ∧ vMark.getD v 0 - 1 < S'.capV) ∧
      (∀ u ∈ S.toHGraph.inc e, ∀ v ∈ S.toHGraph.inc e, vMark.getD u 0 = vMark.getD v 0 → u = v) ∧
      S'.incNext + (S.toHGraph.inc e).card ≤ S'.capI ∧
      S'.totalInc + (S.toHGraph.inc e).card < 2 ^ w ∧
      (∀ v < S'.capV, S'.vDeg.getD v 0 + 1 < 2 ^ w) ∧
      (S.toHGraph.inc e).card < 2 ^ w ∧
      L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧ L.eIncHeadP + S.capE < 2 ^ w ∧
      L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧
      L'.descP + 13 < 2 ^ w ∧ L'.hdrP + 4 < 2 ^ w ∧
      L'.vDegP + S'.capV < 2 ^ w ∧ L'.vIncHeadP + S'.capV < 2 ^ w ∧
      L'.eSizeP + S'.capE < 2 ^ w ∧ L'.eIncHeadP + S'.capE < 2 ^ w ∧
      L'.incVP + S'.capI < 2 ^ w ∧ L'.incEP + S'.capI < 2 ^ w ∧
      L'.viPrevP + S'.capI < 2 ^ w ∧ L'.viNextP + S'.capI < 2 ^ w ∧
      L'.eiNextP + S'.capI < 2 ^ w⌝ *
    hgAssn L { S with vMark := vMark } * hgAssn L' S'
  post := fun (L, S, vMark, e, L', S', dstE) args r =>
    ⨆ (S'' : HGState),
      ⌜args = [L.descP, e, L'.descP, dstE] ∧ r = 0 ∧ S''.Valid ∧
        S''.capV = S'.capV ∧ S''.capE = S'.capE ∧ S''.capI = S'.capI ∧
        S''.edgeNext = S'.edgeNext ∧ S''.incNext = S'.incNext + (S.toHGraph.inc e).card ∧
        S''.totalInc = S'.totalInc + (S.toHGraph.inc e).card ∧
        S''.toHGraph.edges = S'.toHGraph.edges ∧
        S''.toHGraph.inc dstE = (S.toHGraph.inc e).image (fun v => vMark.getD v 0 - 1) ∧
        (∀ u < S'.capV, S''.vDeg.getD u 0 ≤ S'.vDeg.getD u 0 + 1) ∧
        ∀ e' ≠ dstE, S''.toHGraph.inc e' = S'.toHGraph.inc e'⌝ *
      hgAssn L { S with vMark := vMark } * hgAssn L' S''

private structure CopyMappedInv (S S' S₁ : HGState) (vMark : List ℕ) (e dstE : ℕ)
    (done rem : List ℕ) : Prop where
  split : S.eSlots e = done ++ rem
  sll : ValidSLL (rem.headD 0) S.eiNext S.incNext rem
  valid : S₁.Valid
  capV : S₁.capV = S'.capV
  capE : S₁.capE = S'.capE
  capI : S₁.capI = S'.capI
  edgeNext : S₁.edgeNext = S'.edgeNext
  incNext : S₁.incNext = S'.incNext + done.length
  totalInc : S₁.totalInc = S'.totalInc + done.length
  vDeg_le : ∀ u < S'.capV, S₁.vDeg.getD u 0 ≤ S'.vDeg.getD u 0 +
    if u ∈ done.map (fun s => vMark.getD (S.incV.getD s 0) 0 - 1) then 1 else 0
  edges : S₁.toHGraph.edges = S'.toHGraph.edges
  inc_e : S₁.toHGraph.inc dstE = (done.map fun s => vMark.getD (S.incV.getD s 0) 0 - 1).toFinset
  inc_other : ∀ e' ≠ dstE, S₁.toHGraph.inc e' = S'.toHGraph.inc e'

theorem hgCopyEdgeMapped_meets {w : ℕ} {p : Program} {f addIncP : ℕ}
    (hp : p.procs[f]? = some (hgCopyEdgeMapped addIncP))
    (hadd : Meets w p addIncP ((hgAddIncSpec w).withCost fun _ _ => 200)) :
    Meets w p f ((hgCopyEdgeMappedSpec w).withCost fun x _ => 260 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 80) := by
  sep_enter ⟨L, S, vMark, e, L', S', dstE⟩ with hV hV' he hdstE hemp hlenM hmB hmInj hcapI' htot' hdeg' hcardW hdesc hvM heH hiV heiN hdesc' hhdr' hvD' hvH' heS' heH' hiV' hiE' hviP' hviN' heiN'
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, hlen0, hnd_v, hprops0⟩ := (hV.eSLL e he_cap).1 ha
  have hcard0 : (S.eSlots e).length = (S.toHGraph.inc e).card := by
    rw [hlen0, hV.eSize_eq_card_inc he]
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_eiN := hV.len_eiNext
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step; sep_step; sep_step; sep_step
  rw [heH_g] at hcur; subst hcur
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
  -- Registers: [srcDescP, e, dstDescP, dstE, vMarkP, eIncHeadP, incVP, eiNextP, cur, v, mv, nxt, s]
  sep_while (fun (q : List ℕ × List ℕ × HGState × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, e, L'.descP, dstE, L.vMarkP, L.eIncHeadP, L.incVP, L.eiNextP,
       q.2.1.headD 0, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2],
      CopyMappedInv S S' q.2.2.1 vMark e dstE q.1 q.2.1,
      260 * q.2.1.length + 40,
      [hgAssn L { S with vMark := vMark }, hgAssn L' q.2.2.1]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], S.eSlots e, S', 0, 0, 0, 0)
    with ⟨done, rem, S₁, v_r, mv_r, nxt_r, s_r⟩
  · cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      have hs_in0 : s ∈ S.eSlots e := by rw [hinv.split]; simp
      have hs_b := hsll0.bounds s hs_in0
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hv_lt : S.incV.getD s 0 < S.capV := (hprops0 s hs_in0).2
      have hv_inc : S.incV.getD s 0 ∈ S.toHGraph.inc e := by
        simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map]
        exact ⟨s, hs_in0, rfl⟩
      have ⟨hm_pos, hm_lt⟩ := hmB _ hv_inc
      wr_set u₀ := vMark.getD (S.incV.getD s 0) 0 - 1
      have hu₀_not_done : u₀ ∉ done.map (fun x => vMark.getD (S.incV.getD x 0) 0 - 1) := by
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨x, hx_done, hxeq⟩ := hm
        have hx_in0 : x ∈ S.eSlots e := by rw [hinv.split]; simp [hx_done]
        have hx_inc : S.incV.getD x 0 ∈ S.toHGraph.inc e := by
          simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map]
          exact ⟨x, hx_in0, rfl⟩
        have hxm_pos := (hmB _ hx_inc).1
        have hvm_eq : vMark.getD (S.incV.getD x 0) 0 = vMark.getD (S.incV.getD s 0) 0 := by wr_omega
        have hv_eq : S.incV.getD x 0 = S.incV.getD s 0 := hmInj _ hx_inc _ hv_inc hvm_eq
        have hnd' := hnd_v
        rw [hinv.split, List.map_append, List.map_cons, List.nodup_append] at hnd'
        exact hnd'.2.2 _ (List.mem_map.mpr ⟨x, hx_done, rfl⟩) _ (List.mem_cons_self ..) hv_eq
      have hlen_split : done.length + (rest.length + 1) = (S.toHGraph.inc e).card := by
        rw [← hcard0, hinv.split, List.length_append, List.length_cons]
      have hlt_iV : s < S.incV.length := by wr_omega
      have hlt_vM : S.incV.getD s 0 < vMark.length := by wr_omega
      have hlt_eiN : s < S.eiNext.length := by wr_omega
      have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_iV]
        rfl
      have hvM_g : vMark[S.incV.getD s 0]'hlt_vM = vMark.getD (S.incV.getD s 0) 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_vM]
        rfl
      have heiN_g : S.eiNext[s]'hlt_eiN = S.eiNext.getD s 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_eiN]
        rfl
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hinv.sll.tail
      have hcapV1 := hinv.capV
      have hcapE1 := hinv.capE
      have hcapI1 := hinv.capI
      have hincN1 := hinv.incNext
      have htot1 := hinv.totalInc
      have hdstE1 : dstE ∈ S₁.toHGraph.edges := by rw [hinv.edges]; exact hdstE
      have hu₀_not_inc : u₀ ∉ S₁.toHGraph.inc dstE := by
        rw [hinv.inc_e, List.mem_toFinset]; exact hu₀_not_done
      have hdeg1 : S₁.vDeg.getD u₀ 0 + 1 < 2 ^ w := by
        have hd1 := hinv.vDeg_le u₀ hm_lt
        rw [ite_eq_right hu₀_not_done] at hd1; have := hdeg' u₀ hm_lt; wr_omega
      have hsz1 : S₁.eSize.getD dstE 0 + 1 < 2 ^ w := by
        rw [hinv.valid.eSize_eq_card_inc hdstE1, hinv.inc_e]
        have hle1 : (done.map fun x => vMark.getD (S.incV.getD x 0) 0 - 1).toFinset.card ≤ done.length := by
          simpa using List.toFinset_card_le (done.map fun x => vMark.getD (S.incV.getD x 0) 0 - 1)
        wr_omega
      have hV1 := hinv.valid
      sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
      sep_step; rw [hiV_g] at hv; subst hv
      sep_step; rw [hvM_g] at hmv; subst hmv
      sep_step; rw [heiN_g, htail.head_eq] at hnxt; subst hnxt
      sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
      sep_step from (L', S₁, dstE, u₀)
      sep_step
      sep_exists (done ++ [s], rest, S₁.addInc dstE u₀, S.incV.getD s 0, vMark.getD (S.incV.getD s 0) 0, rest.headD 0, S₁.incNext)
      refine ⟨by rw [hinv.split]; simp, htail.head_eq ▸ htail, by assumption, hcapV1, hcapE1, hcapI1,
        hinv.edgeNext, by dsimp only [HGState.addInc]; simp; wr_omega,
        by dsimp only [HGState.addInc]; simp; wr_omega, fun u hu => ?_, by rw [← hinv.edges]; assumption,
        ?_, fun e' hne => ?_⟩
      · have hlen_vD1 : S₁.vDeg.length = S'.capV := by rw [hinv.valid.len_vDeg, hcapV1]
        dsimp only [HGState.addInc]
        simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
        by_cases huv : u = u₀
        · subst u
          rw [hg_getD_set_self (by wr_omega : u₀ < S₁.vDeg.length), ite_eq_left (Or.inr rfl)]
          have hd1 := hinv.vDeg_le u₀ hm_lt; rw [ite_eq_right hu₀_not_done] at hd1; wr_omega
        · rw [hg_getD_set_ne (Ne.symm huv)]
          have hd1 := hinv.vDeg_le u hu
          by_cases hm : u ∈ done.map (fun x => vMark.getD (S.incV.getD x 0) 0 - 1)
          · rw [ite_eq_left hm] at hd1; rw [ite_eq_left (Or.inl hm)]; exact hd1
          · rw [ite_eq_right hm] at hd1; rw [ite_eq_right (by tauto)]; exact hd1
      · rw [‹(S₁.addInc dstE u₀).toHGraph.inc dstE = insert u₀ (S₁.toHGraph.inc dstE)›, hinv.inc_e]
        ext x; simp [u₀]
      · rw [← hinv.inc_other e' hne]
        exact ‹∀ e' ≠ dstE, (S₁.addInc dstE u₀).toHGraph.inc e' = S₁.toHGraph.inc e'› e' hne
  · have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hinv.sll.bounds s (List.mem_cons_self ..)).1
        simp at hcond; wr_omega
    subst hnil
    have hdone : done = S.eSlots e := by simpa using hinv.split.symm
    subst hdone
    sep_run
    · exact hinv.valid
    · exact hinv.capV
    · exact hinv.capE
    · exact hinv.capI
    · exact hinv.edgeNext
    · rw [hinv.incNext, hcard0]
    · rw [hinv.totalInc, hcard0]
    · exact hinv.edges
    · rw [hinv.inc_e]
      ext u
      simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨S.incV.getD s 0, ⟨s, hs, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
    · intro u hu; have := hinv.vDeg_le u hu; split_ifs at this <;> wr_omega
    · exact hinv.inc_other
  · rw [hsll0.head_eq]
  · exact ⟨rfl, hsll0.head_eq ▸ hsll0, hV', rfl, rfl, rfl, rfl, by simp, by simp,
      fun _ _ => by simp, rfl, by simpa using hemp, fun _ _ => rfl⟩

/-- Helper: map `vOut[0..vLen-1]` into `vMark[vOut[i]] := i + 1` in `O(vLen + 1)`. -/
wram_def hgMarkCompact (descP, vOut, vLen) {
  vMarkP := mem[descP + 3]
  i := 0
  while i < vLen {
    v := mem[vOut + i]
    mem[vMarkP + v] := i + 1
    i := i + 1
  }
  return 0
}

/-- Helper: clear `vMark[vOut[i]] := 0` for `i = 0 .. vLen - 1`, in `O(vLen + 1)`. -/
wram_def hgClearMarks (descP, vOut, vLen) {
  vMarkP := mem[descP + 3]
  i := 0
  while i < vLen {
    v := mem[vOut + i]
    mem[vMarkP + v] := 0
    i := i + 1
  }
  return 0
}

def hgMarkCompactSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × ℕ) where
  pre := fun (L, S, vOut, vLen) args =>
    ⨆ (vOutP : ℕ),
      ⌜args = [L.descP, vOutP, vLen] ∧ S.Valid ∧
        vLen ≤ vOut.length ∧ (vOut.take vLen).Nodup ∧
        (∀ v ∈ vOut.take vLen, v < S.capV) ∧
        vLen + 1 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w⌝ *
      hgAssn L S * Assn.list vOutP vOut
  post := fun (L, S, vOut, vLen) args r =>
    ⨆ (vOutP : ℕ) (vMark : List ℕ),
      ⌜args = [L.descP, vOutP, vLen] ∧ r = 0 ∧ vMark.length = S.capV ∧
        (∀ i < vLen, vMark.getD (vOut.getD i 0) 0 = i + 1) ∧
        (∀ v < S.capV, v ∉ vOut.take vLen → vMark.getD v 0 = 0)⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list vOutP vOut

private structure MarkCompactInv (S : HGState) (vOut : List ℕ) (vLen i : ℕ) (vm : List ℕ) : Prop where
  hi : i ≤ vLen
  lenM : vm.length = S.capV
  at_idx : ∀ j < i, vm.getD (vOut.getD j 0) 0 = j + 1
  outside : ∀ v < S.capV, v ∉ vOut.take i → vm.getD v 0 = 0

theorem hgMarkCompact_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some hgMarkCompact) :
    Meets w p f ((hgMarkCompactSpec w).withCost fun x _ => 40 * x.2.2.2 + 40) := by
  sep_enter ⟨L, S, vOut, vLen⟩ with hV hleV hndV hltV hfitV hdesc hvM hvOutP
  sep_apply (hgOps_assn_unfold L S)
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := S.vMark }).symm
  sep_while (fun (q : ℕ × List ℕ × ℕ) =>
    (⟨[L.descP, vOutP, vLen, L.vMarkP, q.1, q.2.2],
      MarkCompactInv S vOut vLen q.1 q.2.1,
      40 * (vLen - q.1) + 15,
      [hgAssn L { S with vMark := q.2.1 }, Assn.list vOutP vOut]⟩ : SInv))
    (fun q => vLen - q.1)
    from (0, S.vMark, 0)
    with ⟨i, vm, v_r⟩
  · have hi_vo : i < vOut.length := lt_of_lt_of_le hcond hleV
    wr_set v₀ := vOut[i]'hi_vo
    have hv_lt : v₀ < S.capV := hltV v₀ (hgOps_getElem_mem_take hcond hleV)
    have htake_succ : vOut.take (i + 1) = vOut.take i ++ [v₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_vo, Option.toList_some]
    have hlm := hinv.lenM
    sep_apply (hgOps_assn_unfold L { S with vMark := vm })
    sep_step; sep_step
    sep_apply (hgOps_assn_unfold L { S with vMark := vm.set v₀ (i + 1) }).symm
    sep_step
    refine ⟨by wr_omega, by simp [hlm], fun j hj => ?_, fun u hu hun => ?_⟩
    · have hj' : j < vOut.length := lt_of_lt_of_le (by wr_omega : j < vLen) hleV
      have hgetj : vOut.getD j 0 = vOut[j]'hj' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
      by_cases hje : j = i
      · subst j; rw [hgetj]; exact hg_getD_set_self (by wr_omega : v₀ < vm.length)
      · have hjlt : j < i := by wr_omega
        have hne : vOut.getD j 0 ≠ v₀ := fun heq => by
          rw [hgetj] at heq
          have hinj := List.nodup_iff_injective_getElem.mp hndV
          have h1 : j < (vOut.take vLen).length := by rw [List.length_take]; wr_omega
          have h2 : i < (vOut.take vLen).length := by rw [List.length_take]; wr_omega
          have hfi := hinj (a₁ := ⟨j, h1⟩) (a₂ := ⟨i, h2⟩) (by simpa [v₀] using heq)
          have : j = i := congrArg Fin.val hfi; wr_omega
        rw [hg_getD_set_ne (Ne.symm hne)]; exact hinv.at_idx j hjlt
    · rw [htake_succ, List.mem_append, List.mem_singleton, not_or] at hun
      rw [hg_getD_set_ne (Ne.symm hun.2)]; exact hinv.outside u hu hun.1
  · have hieq : i = vLen := by have := hinv.hi; wr_omega
    subst i
    sep_run
    · exact hinv.lenM
    · exact hinv.at_idx
    · exact hinv.outside
  · refine ⟨Nat.zero_le _, hV.len_vMark, fun _ h => by wr_omega, fun v hv _ => ?_⟩
    rw [hV.vMark_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; wr_omega),
      List.getElem_replicate]; rfl

def hgClearMarksSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × ℕ) where
  pre := fun (L, S, vMark, vOut, vLen) args =>
    ⨆ (vOutP : ℕ),
      ⌜args = [L.descP, vOutP, vLen] ∧ S.Valid ∧
        vMark.length = S.capV ∧ vLen ≤ vOut.length ∧
        (∀ v ∈ vOut.take vLen, v < S.capV) ∧
        (∀ v < S.capV, v ∉ vOut.take vLen → vMark.getD v 0 = 0) ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list vOutP vOut
  post := fun (L, S, _vMark, vOut, vLen) args r =>
    ⨆ (vOutP : ℕ),
      ⌜args = [L.descP, vOutP, vLen] ∧ r = 0⌝ *
      hgAssn L S * Assn.list vOutP vOut

private structure ClearMarksInv (S : HGState) (vOut : List ℕ) (vLen i : ℕ) (vm : List ℕ) : Prop where
  hi : i ≤ vLen
  lenM : vm.length = S.capV
  cleared : ∀ v < S.capV, v ∈ vOut.take i → vm.getD v 0 = 0
  outside : ∀ v < S.capV, v ∉ vOut.take vLen → vm.getD v 0 = 0

theorem hgClearMarks_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some hgClearMarks) :
    Meets w p f ((hgClearMarksSpec w).withCost fun x _ => 40 * x.2.2.2.2 + 40) := by
  sep_enter ⟨L, S, vMark, vOut, vLen⟩ with hV hlenM hleV hltV hout hdesc hvM hvOutP
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
  sep_while (fun (q : ℕ × List ℕ × ℕ) =>
    (⟨[L.descP, vOutP, vLen, L.vMarkP, q.1, q.2.2],
      ClearMarksInv S vOut vLen q.1 q.2.1,
      40 * (vLen - q.1) + 15,
      [hgAssn L { S with vMark := q.2.1 }, Assn.list vOutP vOut]⟩ : SInv))
    (fun q => vLen - q.1)
    from (0, vMark, 0)
    with ⟨i, vm, v_r⟩
  · have hi_vo : i < vOut.length := lt_of_lt_of_le hcond hleV
    wr_set v₀ := vOut[i]'hi_vo
    have hv_lt : v₀ < S.capV := hltV v₀ (hgOps_getElem_mem_take hcond hleV)
    have htake_succ : vOut.take (i + 1) = vOut.take i ++ [v₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_vo, Option.toList_some]
    have hlm := hinv.lenM
    sep_apply (hgOps_assn_unfold L { S with vMark := vm })
    sep_step; sep_step
    sep_apply (hgOps_assn_unfold L { S with vMark := vm.set v₀ 0 }).symm
    sep_step
    refine ⟨by wr_omega, by simp [hlm], fun u hu hm => ?_, fun u hu hun => ?_⟩
    · rw [htake_succ, List.mem_append, List.mem_singleton] at hm
      by_cases huv : u = v₀
      · subst u; exact hg_getD_set_self (by wr_omega : v₀ < vm.length)
      · rw [hg_getD_set_ne (Ne.symm huv)]; exact hinv.cleared u hu (hm.resolve_right huv)
    · by_cases huv : u = v₀
      · subst u; exact hg_getD_set_self (by wr_omega : v₀ < vm.length)
      · rw [hg_getD_set_ne (Ne.symm huv)]; exact hinv.outside u hu hun
  · have hieq : i = vLen := by have := hinv.hi; wr_omega
    subst i
    have hlm := hinv.lenM
    have hvm_eq : vm = S.vMark := by
      rw [hV.vMark_zero]
      apply List.ext_getElem (by rw [hlm, List.length_replicate])
      intro u hu _
      rw [List.getElem_replicate]
      have hg : vm[u] = vm.getD u 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; rfl
      rw [hg]
      by_cases hm : u ∈ vOut.take vLen
      · exact hinv.cleared u (by wr_omega) hm
      · exact hinv.outside u (by wr_omega) hm
    rw [hvm_eq]
    sep_run
  · exact ⟨Nat.zero_le _, hlenM, fun _ _ h => by simp at h, hout⟩

/-- Helper: add mapped boundary vertices `bdOut[0..bdLen-1]` (translated via `vMark[v] - 1`) to
active empty edge `dstE` in `dstDescP`, in `O(bdLen + 1)`. -/
wram_def hgAddMappedList (addIncP : ℕ) (srcDescP, dstDescP, dstE, vsPtr, len) {
  vMarkP := mem[srcDescP + 3]
  i := 0
  while i < len {
    v := mem[vsPtr + i]
    mv := mem[vMarkP + v]
    s := addIncP(dstDescP, dstE, mv - 1)
    i := i + 1
  }
  return 0
}

def hgAddMappedListSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × HGLayout × HGState × ℕ × List ℕ × ℕ) where
  pre := fun (L, S, vMark, L', S', dstE, vs, len) args =>
    ⨆ (vsPtr : ℕ),
      ⌜args = [L.descP, L'.descP, dstE, vsPtr, len] ∧ S.Valid ∧ S'.Valid ∧
        dstE ∈ S'.toHGraph.edges ∧ S'.toHGraph.inc dstE = ∅ ∧
        vMark.length = S.capV ∧ len ≤ vs.length ∧ (vs.take len).Nodup ∧
        (∀ v ∈ vs.take len, v < S.capV ∧ 1 ≤ vMark.getD v 0 ∧ vMark.getD v 0 - 1 < S'.capV) ∧
        (∀ u ∈ vs.take len, ∀ v ∈ vs.take len, vMark.getD u 0 = vMark.getD v 0 → u = v) ∧
        S'.incNext + len ≤ S'.capI ∧ S'.totalInc + len < 2 ^ w ∧
        (∀ u < S'.capV, S'.vDeg.getD u 0 + 1 < 2 ^ w) ∧ len < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧ vsPtr + vs.length < 2 ^ w ∧
        L'.descP + 13 < 2 ^ w ∧ L'.hdrP + 4 < 2 ^ w ∧
        L'.vDegP + S'.capV < 2 ^ w ∧ L'.vIncHeadP + S'.capV < 2 ^ w ∧
        L'.eSizeP + S'.capE < 2 ^ w ∧ L'.eIncHeadP + S'.capE < 2 ^ w ∧
        L'.incVP + S'.capI < 2 ^ w ∧ L'.incEP + S'.capI < 2 ^ w ∧
        L'.viPrevP + S'.capI < 2 ^ w ∧ L'.viNextP + S'.capI < 2 ^ w ∧
        L'.eiNextP + S'.capI < 2 ^ w⌝ *
      hgAssn L { S with vMark := vMark } * hgAssn L' S' * Assn.list vsPtr vs
  post := fun (L, S, vMark, L', S', dstE, vs, len) args r =>
    ⨆ (vsPtr : ℕ) (S'' : HGState),
      ⌜args = [L.descP, L'.descP, dstE, vsPtr, len] ∧ r = 0 ∧ S''.Valid ∧
        S''.capV = S'.capV ∧ S''.capE = S'.capE ∧ S''.capI = S'.capI ∧
        S''.edgeNext = S'.edgeNext ∧ S''.incNext = S'.incNext + len ∧
        S''.toHGraph.edges = S'.toHGraph.edges ∧
        S''.toHGraph.inc dstE = (vs.take len).toFinset.image (fun v => vMark.getD v 0 - 1) ∧
        ∀ e' ≠ dstE, S''.toHGraph.inc e' = S'.toHGraph.inc e'⌝ *
      hgAssn L { S with vMark := vMark } * hgAssn L' S'' * Assn.list vsPtr vs

private structure AddMappedInv (S' S₁ : HGState) (vMark vs : List ℕ) (dstE len i : ℕ) : Prop where
  hi : i ≤ len
  valid : S₁.Valid
  capV : S₁.capV = S'.capV
  capE : S₁.capE = S'.capE
  capI : S₁.capI = S'.capI
  edgeNext : S₁.edgeNext = S'.edgeNext
  incNext : S₁.incNext = S'.incNext + i
  totalInc : S₁.totalInc = S'.totalInc + i
  vDeg_le : ∀ u < S'.capV, S₁.vDeg.getD u 0 ≤ S'.vDeg.getD u 0 +
    if u ∈ (vs.take i).map (fun v => vMark.getD v 0 - 1) then 1 else 0
  edges : S₁.toHGraph.edges = S'.toHGraph.edges
  inc_e : S₁.toHGraph.inc dstE = ((vs.take i).map fun v => vMark.getD v 0 - 1).toFinset
  inc_other : ∀ e' ≠ dstE, S₁.toHGraph.inc e' = S'.toHGraph.inc e'

theorem hgAddMappedList_meets {w : ℕ} {p : Program} {f addIncP : ℕ}
    (hp : p.procs[f]? = some (hgAddMappedList addIncP))
    (hadd : Meets w p addIncP ((hgAddIncSpec w).withCost fun _ _ => 200)) :
    Meets w p f ((hgAddMappedListSpec w).withCost fun x _ => 250 * x.2.2.2.2.2.2.2 + 60) := by
  sep_enter ⟨L, S, vMark, L', S', dstE, vs, len⟩ with hV hV' hdstE hemp hlenM hlen hnd hmB hmInj hcapI' htot' hdeg' hlenW hdesc hvM hvsP hdesc' hhdr' hvD' hvH' heS' heH' hiV' hiE' hviP' hviN' heiN'
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
  sep_while (fun (q : ℕ × HGState × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, L'.descP, dstE, vsPtr, len, L.vMarkP, q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2],
      AddMappedInv S' q.2.1 vMark vs dstE len q.1,
      250 * (len - q.1) + 25,
      [hgAssn L { S with vMark := vMark }, hgAssn L' q.2.1, Assn.list vsPtr vs]⟩ : SInv))
    (fun q => len - q.1)
    from (0, S', 0, 0, 0)
    with ⟨i, S₁, v_r, mv_r, s_r⟩
  · have hi_vs : i < vs.length := lt_of_lt_of_le hcond hlen
    wr_set v₀ := vs[i]'hi_vs
    have hv_in_all : v₀ ∈ vs.take len := hgOps_getElem_mem_take hcond hlen
    have ⟨hv_lt, hm_pos, hm_lt⟩ := hmB v₀ hv_in_all
    wr_set u₀ := vMark.getD v₀ 0 - 1
    have hu₀_not_prev : u₀ ∉ (vs.take i).map (fun v => vMark.getD v 0 - 1) := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨x, hx_prev, hxeq⟩ := hm
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hx_prev
      have hj_i : j < i := by rw [List.length_take] at hj; wr_omega
      rw [List.getElem_take] at hjeq
      have hx_all : x ∈ vs.take len := by
        rw [← hjeq]; exact hgOps_getElem_mem_take (by wr_omega : j < len) hlen
      have hxm_pos := (hmB x hx_all).2.1
      have hvm_eq : vMark.getD x 0 = vMark.getD v₀ 0 := by wr_omega
      have hxv : x = v₀ := hmInj x hx_all v₀ hv_in_all hvm_eq
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have h1 : j < (vs.take len).length := by rw [List.length_take]; wr_omega
      have h2 : i < (vs.take len).length := by rw [List.length_take]; wr_omega
      have hfi := hinj (a₁ := ⟨j, h1⟩) (a₂ := ⟨i, h2⟩) (by simpa [v₀] using hjeq.trans hxv)
      have : j = i := congrArg Fin.val hfi; wr_omega
    have hlt_vM : v₀ < vMark.length := by wr_omega
    have hvM_g : vMark[v₀]'hlt_vM = vMark.getD v₀ 0 := by
      conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_vM]
      rfl
    have htake_succ : vs.take (i + 1) = vs.take i ++ [v₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_vs, Option.toList_some]
    have hcapV1 := hinv.capV
    have hcapE1 := hinv.capE
    have hcapI1 := hinv.capI
    have hincN1 := hinv.incNext
    have htot1 := hinv.totalInc
    have hdstE1 : dstE ∈ S₁.toHGraph.edges := by rw [hinv.edges]; exact hdstE
    have hu₀_not_inc : u₀ ∉ S₁.toHGraph.inc dstE := by
      rw [hinv.inc_e, List.mem_toFinset]; exact hu₀_not_prev
    have hdeg1 : S₁.vDeg.getD u₀ 0 + 1 < 2 ^ w := by
      have hd1 := hinv.vDeg_le u₀ hm_lt
      rw [ite_eq_right hu₀_not_prev] at hd1; have := hdeg' u₀ hm_lt; wr_omega
    have hsz1 : S₁.eSize.getD dstE 0 + 1 < 2 ^ w := by
      rw [hinv.valid.eSize_eq_card_inc hdstE1, hinv.inc_e]
      have hle1 : ((vs.take i).map fun v => vMark.getD v 0 - 1).toFinset.card ≤ (vs.take i).length := by
        simpa using List.toFinset_card_le ((vs.take i).map fun v => vMark.getD v 0 - 1)
      have hle2 : (vs.take i).length ≤ i := List.length_take_le i vs
      wr_omega
    sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
    sep_step
    sep_step; rw [hvM_g] at hmv; subst hmv
    sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
    have hV_s1 := hinv.valid
    sep_step from (L', S₁, dstE, u₀)
    sep_step
    refine ⟨by wr_omega, by assumption, hcapV1, hcapE1, hcapI1, hinv.edgeNext,
      by dsimp only [HGState.addInc]; wr_omega, by dsimp only [HGState.addInc]; wr_omega,
      fun u hu => ?_, by rw [← hinv.edges]; assumption, ?_, fun e' hne => ?_⟩
    · have hlen_vD1 : S₁.vDeg.length = S'.capV := by rw [hinv.valid.len_vDeg, hcapV1]
      dsimp only [HGState.addInc]
      simp only [htake_succ, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
      by_cases huv : u = u₀
      · subst u
        rw [hg_getD_set_self (by wr_omega : u₀ < S₁.vDeg.length), ite_eq_left (Or.inr rfl)]
        have hd1 := hinv.vDeg_le u₀ hm_lt; rw [ite_eq_right hu₀_not_prev] at hd1; wr_omega
      · rw [hg_getD_set_ne (Ne.symm huv)]
        have hd1 := hinv.vDeg_le u hu
        by_cases hm : u ∈ (vs.take i).map (fun v => vMark.getD v 0 - 1)
        · rw [ite_eq_left hm] at hd1; rw [ite_eq_left (Or.inl hm)]; exact hd1
        · rw [ite_eq_right hm] at hd1; rw [ite_eq_right (by tauto)]; exact hd1
    · rw [htake_succ, ‹(S₁.addInc dstE u₀).toHGraph.inc dstE = insert u₀ (S₁.toHGraph.inc dstE)›, hinv.inc_e]
      ext x; simp [u₀]
    · rw [← hinv.inc_other e' hne]
      exact ‹∀ e' ≠ dstE, (S₁.addInc dstE u₀).toHGraph.inc e' = S₁.toHGraph.inc e'› e' hne
  · have hieq : i = len := by have := hinv.hi; wr_omega
    subst i
    sep_run
    · exact hinv.valid
    · exact hinv.capV
    · exact hinv.capE
    · exact hinv.capI
    · exact hinv.edgeNext
    · exact hinv.incNext
    · exact hinv.edges
    · rw [hinv.inc_e]; ext u; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    · exact hinv.inc_other
  · refine ⟨Nat.zero_le _, hV', rfl, rfl, rfl, rfl, by simp, by simp,
      fun _ _ => by simp, rfl, by simpa using hemp, fun _ _ => rfl⟩

end MinorDecomp
