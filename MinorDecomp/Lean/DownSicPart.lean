module

public import MinorDecomp.Lean.DownSicGroup
public import MinorDecomp.Lean.HGraphOps
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# The parts of Lemma 9.2

Let `e_p` be a hyperedge and `A` a list of other hyperedges of a hypergraph, so that the boundary
of each internal component `K` of `A` is `V(K) ∩ V(e_p)`. Lemma 9.2 (`lem:algdownwlsemicon`)
splits `A` into the unions of internal components with the same boundary. The program `scPart`
does this in five calls:

1. `hgInternalComps` (Lemma 3.13) labels the internal components of `A`;
2. `scKeys` writes the word of the boundary of each component, a set of vertices of `e_p`;
3. `scPairs` and `adjBuild` group `A` by these words;
4. `scEnds` writes the ends of the non-empty groups;
5. `copy` writes the grouped list over `A`.

There are at most `2^{|V(e_p)|}` groups. Each is semi-internally connected, and its boundary lies
in `V(e_p)`. The scratch space comes from a tank of `11 sI + 7 |A| + 2^{|V(e_p)|} + 7` words,
where `sI` bounds `∑_{e ∈ A} |V(e)|`. The time is `O(|V(e_p)| · sI + |A| + 2^{|V(e_p)|})`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

/-- Lemma 9.2: split `A` into the unions of internal components with the same boundary. -/
wram_def scPart (icP keysP pairsP adjP endsP copyP : ℕ) (descP, aP, n, ep, outP, tankP, sI) {
  eSizeP := mem[descP + 5]
  b := mem[eSizeP + ep]
  nb := 1 <<< b
  bdP := tankP + sI
  hdr := bdP + sI
  bip := hdr + 3
  kP := bip + 2 + 2 * sI
  pP := kP + n
  hd := pP + 2 * n
  ic := hd + nb + 1 + n
  c := icP(descP, aP, n, tankP, bdP, hdr, bip, ic)
  lab := mem[hdr + 2]
  x := keysP(descP, aP, n, ep, lab, kP)
  x := pairsP(aP, n, lab, kP, pP)
  x := adjP(pP, nb, n, hd)
  cnt := endsP(hd, nb, outP)
  src := hd + nb + 1
  x := copyP(src, aP, n)
  return cnt
}

/-- The facts that `scPart` needs on the store, `A` and `e_p`, with the bound `sI` on
`∑_{e ∈ A} |V(e)|`. -/
structure ScPartCtx (w : ℕ) (L : HGLayout) (S : HGState) (A : List ℕ) (ep sI : ℕ) : Prop where
  key : KeyOk w L S ep
  nodup : A.Nodup
  sub : ∀ e ∈ A, e ∈ S.toHGraph.edges
  bdK : ∀ e ∈ A, S.toHGraph.bd (S.toHGraph.intComp A.toFinset e) =
    S.toHGraph.edgeVerts (S.toHGraph.intComp A.toFinset e) ∩ S.toHGraph.inc ep
  sumInc : lsSumInc S.toHGraph A ≤ sI
  w1 : A.length + sI + 2 < 2 ^ w
  wvD : L.vDegP + S.capV < 2 ^ w

/-- The words of scratch space of `scPart`. -/
@[expose] def scPartWords (n sI b : ℕ) : ℕ := 11 * sI + 7 * n + 2 ^ b + 7

/-- The cost of `scPart`. -/
@[expose] def scPartCost (b n s : ℕ) : ℕ := (40 * b + 1800) * s + 2100 * n + 70 * 2 ^ b + 3600

/-- **Lemma 9.2, the parts.** The parts `D` list `A` (their concatenation is the new list at
`aP`), are non-empty and semi-internally connected, have boundary in `V(e_p)`, and there are at
most `2^{|V(e_p)|}` of them. The output lists the ends of their segments, and the result is
their number. -/
def scPartSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × ℕ) where
  pre := fun (L, S, A, ep) args =>
    ⨆ (aP : ℕ) (outP : ℕ) (tankP : ℕ) (sI : ℕ) (T : ℕ) (o : List ℕ),
      ⌜args = [L.descP, aP, A.length, ep, outP, tankP, sI] ∧ ScPartCtx w L S A ep sI ∧
        o.length = A.length ∧ scPartWords A.length sI (S.toHGraph.inc ep).card ≤ T ∧
        aP + A.length < 2 ^ w ∧ outP + A.length < 2 ^ w ∧ tankP + T < 2 ^ w⌝ *
      hgAssn L S * Assn.list aP A * Assn.list outP o * Assn.tank tankP T
  post := fun (L, S, A, ep) args v =>
    ⨆ (aP : ℕ) (outP : ℕ) (tankP : ℕ) (sI : ℕ) (D : List (List ℕ)) (o : List ℕ),
      ⌜args = [L.descP, aP, A.length, ep, outP, tankP, sI] ∧
        v = D.length ∧ D.flatten.Perm A ∧ (∀ C ∈ D, C ≠ []) ∧
        (∀ C ∈ D, S.toHGraph.IsSemiInternallyConnected C.toFinset ∧
          S.toHGraph.bd C.toFinset ⊆ S.toHGraph.inc ep) ∧
        D.length ≤ 2 ^ (S.toHGraph.inc ep).card ∧
        o.take D.length = pwEnds 0 D ∧ o.length = A.length⌝ *
      hgAssn L S * Assn.list aP D.flatten * Assn.list outP o

/-- The scratch space of `scPart`, cut from its tank. -/
lemma scPart_carve (t sI n nb R : ℕ) :
    Assn.tank t (4 * sI + 5 + 3 * n + ((nb + 1 + n) + R)) ≤
      Assn.list t (List.replicate sI 0) * Assn.list (t + sI) (List.replicate sI 0) *
      (t + sI + sI ↦ 0) * (t + sI + sI + 1 ↦ 0) * (t + sI + sI + 2 ↦ 0) *
      (t + sI + sI + 3 ↦ 0) * (t + sI + sI + 3 + 1 ↦ 0) *
      Assn.list (t + sI + sI + 3 + 2) (List.replicate (2 * sI) 0) *
      Assn.list (t + sI + sI + 3 + 2 + 2 * sI) (List.replicate n 0) *
      Assn.list (t + sI + sI + 3 + 2 + 2 * sI + n) (List.replicate (2 * n) 0) *
      Assn.tank (t + sI + sI + 3 + 2 + 2 * sI + n + 2 * n) (nb + 1 + n) *
      Assn.tank (t + sI + sI + 3 + 2 + 2 * sI + n + 2 * n + nb + 1 + n) R * Assn.gc := by
  refine le_trans (Assn.tank_take t _ _) ?_
  rw [tank_add]
  have e1 : 4 * sI + 5 + 3 * n = sI + (sI + (3 + (2 + (2 * sI + (n + 2 * n))))) := by wr_omega
  rw [e1]
  rw [list_replicate_split t sI, list_replicate_split (t + sI) sI,
    list_replicate_split (t + sI + sI) 3, list_replicate_split (t + sI + sI + 3) 2,
    list_replicate_split (t + sI + sI + 3 + 2) (2 * sI),
    list_replicate_split (t + sI + sI + 3 + 2 + 2 * sI) n]
  have a1 : t + (sI + (sI + (3 + (2 + (2 * sI + (n + 2 * n)))))) =
      t + sI + sI + 3 + 2 + 2 * sI + n + 2 * n := by wr_omega
  have a2 : t + sI + sI + 3 + 2 + 2 * sI + n + 2 * n + (nb + 1 + n) =
      t + sI + sI + 3 + 2 + 2 * sI + n + 2 * n + nb + 1 + n := by wr_omega
  rw [a1, a2]
  have h3 : Assn.list (t + sI + sI) (List.replicate 3 0) =
      (t + sI + sI ↦ 0) * (t + sI + sI + 1 ↦ 0) * (t + sI + sI + 2 ↦ 0) := by
    simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one,
      mul_assoc, show t + sI + sI + 1 + 1 = t + sI + sI + 2 by wr_omega]
  have h2 : Assn.list (t + sI + sI + 3) (List.replicate 2 0) =
      (t + sI + sI + 3 ↦ 0) * (t + sI + sI + 3 + 1 ↦ 0) := by
    simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one]
  rw [h3, h2]
  apply le_of_eq
  ac_rfl

lemma edgeSetWork_eq_sumInc (H : HGraph ℕ ℕ) (C : List ℕ) :
    edgeSetWork H C = lsSumInc H C + C.length + 1 := by
  unfold edgeSetWork lsSumInc
  induction C with
  | nil => simp
  | cons e C ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; wr_omega

set_option maxHeartbeats 8000000 in
/-- **Korhonen, Lemma 9.2 (`lem:algdownwlsemicon`), the parts**, the program. -/
theorem scPart_meets {w : ℕ} {p : Program} {f icP keysP pairsP adjP endsP copyP : ℕ}
    (hp : p.procs[f]? = some (scPart icP keysP pairsP adjP endsP copyP))
    (hic : Meets w p icP ((hgInternalCompsSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 1200))
    (hkeys : Meets w p keysP ((scKeysSpec w).withCost fun x _ =>
      (40 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 100) * lsSumInc x.2.1.toHGraph x.2.2.1 +
        100 * x.2.2.1.length + 20))
    (hpairs : Meets w p pairsP ((scPairsSpec w).withCost fun x _ => 50 * x.2.1.length + 20))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hends : Meets w p endsP ((scEndsSpec w).withCost fun x _ => 40 * x.2.1 + 30))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((scPartSpec w).withCost fun x _ =>
      scPartCost (x.2.1.toHGraph.inc x.2.2.2).card x.2.2.1.length
        (lsSumInc x.2.1.toHGraph x.2.2.1)) := by
  sep_enter ⟨L, S, A, ep⟩ with hctx ho hT haP houtP htk
  have hctx' := hctx
  obtain ⟨hok, hnd, hsub, hbdK, hsI, hw1, hwvD⟩ := hctx'
  have hok' := hok
  obtain ⟨hV, he, hbw, hdesc, hvM, heH, hiV, heiN⟩ := hok'
  wr_set b := (S.toHGraph.inc ep).card with hb_def
  have hsumE : (A.map fun e => (S.toHGraph.inc e).card).sum = lsSumInc S.toHGraph A := rfl
  obtain ⟨R2, rfl⟩ : ∃ R2, T = 4 * sI + 5 + 3 * A.length + ((2 ^ b + 1 + A.length) +
      ((3 * (A.length + (A.map fun e => (S.toHGraph.inc e).card).sum) + 1 +
        4 * (A.map fun e => (S.toHGraph.inc e).card).sum) + R2)) := by
    refine ⟨T - (4 * sI + 5 + 3 * A.length + ((2 ^ b + 1 + A.length) +
      (3 * (A.length + lsSumInc S.toHGraph A) + 1 + 4 * lsSumInc S.toHGraph A))), ?_⟩
    rw [hsumE]; unfold scPartWords at hT; wr_omega
  sep_apply (scPart_carve tankP sI A.length (2 ^ b) _)
  have he_lt : ep < S.eSize.length := by
    rw [hV.len_eSize]; exact lt_of_lt_of_le (hV.mem_edges_iff.mp he).1 hV.edgeNext_le
  have hb_g : S.eSize[ep]'he_lt = b := by
    rw [← List.getD_eq_getElem _ 0 he_lt]; exact hV.eSize_eq_card_inc he
  have hsh : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, one_mul]
  sep_apply (hgOps_assn_unfold L S)
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step
  sep_step
  rw [hb_g] at *
  sep_step
  rw [hsh] at *
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L S).symm
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hb_1 hhdr hkP hpP hhd hic_1
  rw [hsh]
  have hsI2 : 2 * (A.map fun e => (S.toHGraph.inc e).card).sum ≤ (List.replicate (2 * sI) 0).length := by
    rw [List.length_replicate, hsumE]; wr_omega
  sep_step from (L, S, A, List.replicate sI 0, List.replicate sI 0, List.replicate (2 * sI) 0)
  have hcl1 : A.length ≤ compLabels.length := by assumption
  have hcl3 : ∀ i < A.length, compLabels.getD i 0 ≤ i := by assumption
  have hcl4 : ∀ i (hi : i < A.length), ∀ j (hj : j < A.length),
      compLabels.getD i 0 = compLabels.getD j 0 ↔
        A[j]'hj ∈ S.toHGraph.intComp A.toFinset (A[i]'hi) := by assumption
  have hlt' : ∀ i < A.length, compLabels.getD i 0 < A.length := fun i hi =>
    lt_of_le_of_lt (hcl3 i hi) hi
  have hG : GroupHyp S A compLabels ep := ⟨hV, he, hsub, hcl3, hcl4, hbdK⟩
  sep_step
  subst_vars
  sep_step from (L, S, A, ep, compLabels)
  wr_set K := keyArr S.toHGraph (slotVerts S ep) A compLabels A.length A.length with hK
  have hKl : K.length = A.length := length_keyArr _ _ _ _ _ _
  have hlt2 : ∀ i < A.length, compLabels.getD i 0 < K.length := by rw [hKl]; exact hlt'
  sep_step from (K, A, compLabels)
  wr_set E := pairList K A compLabels A.length with hE
  have hEl : E.length = A.length := length_pairList _ _ _ _
  have hEt : ∀ x ∈ E, x.1 < 2 ^ b := hG.pairs_fst_lt
  rw [hsh]
  rw [show 2 ^ b + 1 + A.length = 2 ^ b + 1 + E.length + 0 by wr_omega]
  sep_step from (2 ^ b, E, 0)
  wr_set D := grpParts S A compLabels ep with hD
  have hDb : D = bucketsOf (adjOf E) (2 ^ b) := rfl
  have hDf : D.flatten = targets (2 ^ b) (adjOf E) := flatten_bucketsOf _ _
  have hperm : D.flatten.Perm A := hG.parts_perm
  have hDfl : D.flatten.length = A.length := hperm.length_eq
  have hDl : D.length ≤ o.length := by
    have := length_bucketsOf_le_flatten (adjOf E) (2 ^ b)
    rw [← hDb] at this; wr_omega
  -- bucket count fits in the output buffer
  have hbl : (bucketsOf (adjOf E) (2 ^ b)).length ≤ o.length := hDl
  have htl : (targets (2 ^ b) (adjOf E)).length = A.length := by rw [← hDf, hDfl]
  unfold Assn.adj
  sep_step from (adjOf E, 2 ^ b, o)
  have hcntD : cnt = D.length := by rw [hDb]; assumption
  sep_step
  sep_step from (targets (2 ^ b) (adjOf E), A)
  rw [← hDf, ← hDb]
  have hne : ∀ C ∈ D, C ≠ [] := fun C hC => GroupHyp.parts_ne hC
  have hsic : ∀ C ∈ D, S.toHGraph.IsSemiInternallyConnected C.toFinset ∧
      S.toHGraph.bd C.toFinset ⊆ S.toHGraph.inc ep := fun C hC => hG.parts_sic hC
  have hDk : D.length ≤ 2 ^ b := GroupHyp.parts_length S A compLabels ep
  have hot : (pwEnds 0 D ++ o.drop D.length).take D.length = pwEnds 0 D := by simp
  have hol : (pwEnds 0 D ++ o.drop D.length).length = A.length := by simp; wr_omega
  have hsw := edgeSetWork_eq_sumInc S.toHGraph A
  sep_step
  simp only [scPartCost, adjBuildCost, hsw, hEl, hDfl, ← hb_def]
  push_cast; ring_nf; wr_omega

end MinorDecomp
