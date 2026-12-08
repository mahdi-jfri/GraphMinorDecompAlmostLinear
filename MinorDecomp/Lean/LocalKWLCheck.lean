module

public import MinorDecomp.Lean.LocalKWLMath
import MinorDecomp.Wram.FastArithHook

/-!
# The test of one candidate (for Korhonen's Lemma 7.4)

For each set `B` listed by Lemma 7.3, the proof of Lemma 7.4
computes `λ(B)` and `λ(Ā \ B) = λ(A ∪ B)` and keeps `B` when it is a candidate (`KwCand`). The
program `kwCheck` gets the list of `A` followed by the list of `B`. It checks with the marks of
`A` that `B` is disjoint from `A` (`kwDisj`), computes `V(B)` and `bd(B)`, and then `bd(A ∪ B)`
(`hgComputeBd`). It returns `0` when `B` is not a candidate, and `λ(B) + λ(A ∪ B) + 1`
(`kwSum + 1`) when it is. The cost is `O(|B| + (|A| + |B|) rank(G))`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-! ## Disjointness from `A` -/

wram_def kwDisj (emP, bP, n) {
  for i in 0 .. n {
    e := mem[bP + i]
    if mem[emP + e] == 1 { return 0 }
  }
  return 1
}

/-- `kwDisj` tells whether the list `B` avoids the marked list `A`. -/
@[expose] def kwDisjSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (A, B, N) args => ⨆ (emP : ℕ) (bP : ℕ),
    ⌜args = [emP, bP, B.length] ∧ (∀ e ∈ A, e < N) ∧ (∀ e ∈ B, e < N) ∧ 1 < 2 ^ w⌝ *
    Assn.list emP (lcMarks (List.replicate N 0) A 1) * Assn.list bP B
  post := fun (A, B, N) args r => ⨆ (emP : ℕ) (bP : ℕ),
    ⌜args = [emP, bP, B.length] ∧
      ((r = 1 ∧ ∀ e ∈ B, e ∉ A) ∨ (r = 0 ∧ ∃ e ∈ B, e ∈ A))⌝ *
    Assn.list emP (lcMarks (List.replicate N 0) A 1) * Assn.list bP B

theorem kwDisj_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some kwDisj) :
    Meets w p f ((kwDisjSpec w).withCost fun x _ => 25 * x.2.1.length + 20) := by
  sep_enter ⟨A, B, N⟩ with hA hB hw
  have hg : ∀ e, (lcMarks (List.replicate N 0) A 1).getD e 0 = if e ∈ A then 1 else 0 := by
    intro e
    rw [getD_lcMarks (fun x hx => by simpa using hA x hx)]
    split_ifs
    · rfl
    · simp
  have hlen : (lcMarks (List.replicate N 0) A 1).length = N := by
    rw [length_lcMarks, List.length_replicate]
  sep_for (fun i (t : ℕ) => ⟨[emP, bP, B.length, i, t],
      i ≤ B.length ∧ ∀ j < i, B.getD j 0 ∉ A, 15 * (B.length - i) + 5,
      [Assn.list emP (lcMarks (List.replicate N 0) A 1), Assn.list bP B]⟩) with t
  · have hiB : B[i] ∈ B := List.getElem_mem (by wr_omega)
    have hlt : B[i] < N := hB _ hiB
    have hm : (lcMarks (List.replicate N 0) A 1)[B[i]]'(by wr_omega) = if B[i] ∈ A then 1 else 0 := by
      have h := hg B[i]
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at h
    sep_step
    sep_step
    · rw [hm] at hcond
      have hin : B[i] ∈ A := by
        by_contra h; rw [ite_eq_right h] at hcond; exact absurd hcond (by decide)
      sep_run
      exact Or.inr ⟨rfl, B[i], hiB, hin⟩
    · rw [hm] at hcond
      have hout : B[i] ∉ A := fun h => by rw [ite_eq_left h] at hcond; exact hcond rfl
      have hnext : i + 1 ≤ B.length ∧ ∀ j < i + 1, B.getD j 0 ∉ A := by
        refine ⟨by wr_omega, fun j hj => ?_⟩
        rcases Nat.lt_or_ge j i with h | h
        · exact hinv_1 j h
        · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ (by wr_omega)]; exact hout
      sep_step
      all_goals exact hnext.2
  · sep_run
    refine Or.inl ⟨rfl, fun e he => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have := hinv_1 j (by wr_omega)
    rwa [List.getD_eq_getElem _ _ hj] at this

/-! ## The test -/

private lemma kwCand_list_iff {G : HGraph ℕ ℕ} {s k : ℕ} {A B : List ℕ} (hB : ∀ e ∈ B, e ∈ G.edges)
    (hd : ∀ e ∈ B, e ∉ A) :
    KwCand G s k A.toFinset B.toFinset ↔ G.lam B.toFinset < G.lam A.toFinset ∧
      G.lam (A ++ B).toFinset < G.lam A.toFinset ∧
      (G.lam B.toFinset < k ∨ G.lam (A ++ B).toFinset < k) ∧
      (G.edgeVerts B.toFinset).card < s := by
  rw [kwCand_iff (fun e he => hB e (List.mem_toFinset.mp he)), List.toFinset_append]
  have : Disjoint B.toFinset A.toFinset := Finset.disjoint_left.mpr fun e he h =>
    hd e (List.mem_toFinset.mp he) (List.mem_toFinset.mp h)
  simp only [this, true_and]

private lemma not_kwCand_of_mem {G : HGraph ℕ ℕ} {s k : ℕ} {A B : List ℕ} (h : ∃ e ∈ B, e ∈ A) :
    ¬ KwCand G s k A.toFinset B.toFinset := by
  intro hc
  obtain ⟨e, heB, heA⟩ := h
  have := (kwCand_iff (s := s) (k := k) (A := A.toFinset) hc.subset_edges).mp hc
  exact Finset.disjoint_left.mp this.1 (List.mem_toFinset.mpr heB) (List.mem_toFinset.mpr heA)

private lemma kwSum_list (G : HGraph ℕ ℕ) (A B : List ℕ) :
    kwSum G A.toFinset B.toFinset = G.lam B.toFinset + G.lam (A ++ B).toFinset := by
  rw [kwSum, List.toFinset_append]

/-- The two answers of `kwCheck`. -/
@[expose] def KwCheckOut (G : HGraph ℕ ℕ) (s k : ℕ) (A B : List ℕ) (r : ℕ) : Prop :=
  (r = 0 ∧ ¬ KwCand G s k A.toFinset B.toFinset) ∨
    (r = kwSum G A.toFinset B.toFinset + 1 ∧ KwCand G s k A.toFinset B.toFinset)

wram_def kwCheck (disjP bdP : ℕ) (descP, aP, aLen, bLen, emP, vOutP, bdOutP, hdrP, s, k, lamA) {
  bP := aP + aLen
  ok := disjP(emP, bP, bLen)
  if ok == 0 { return 0 }
  l1 := bdP(descP, bP, bLen, vOutP, bdOutP, hdrP)
  nv := mem[hdrP]
  if s < nv + 1 { return 0 }
  tot := aLen + bLen
  l2 := bdP(descP, aP, tot, vOutP, bdOutP, hdrP)
  if lamA < l1 + 1 { return 0 }
  if lamA < l2 + 1 { return 0 }
  if l1 < k { return l1 + l2 + 1 }
  if l2 < k { return l1 + l2 + 1 }
  return 0
}

/-- **The test of one candidate.** The array at `aP` holds `A` and then `B`. -/
@[expose] def kwCheckSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (L, S, A, B, vOut, bdOut, s, k) args =>
    ⨆ (aP : ℕ) (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [L.descP, aP, A.length, B.length, emP, vOutP, bdOutP, hdrP, s, k,
        S.toHGraph.lam A.toFinset] ∧ S.Valid ∧ A.Nodup ∧ B.Nodup ∧
      (∀ e ∈ A, e ∈ S.toHGraph.edges) ∧ (∀ e ∈ B, e ∈ S.toHGraph.edges) ∧
      ((A ++ B).map fun e => (S.toHGraph.inc e).card).sum ≤ vOut.length ∧
      ((A ++ B).map fun e => (S.toHGraph.inc e).card).sum ≤ bdOut.length ∧
      A.length + B.length + 1 < 2 ^ w ∧ s + 1 < 2 ^ w ∧ vOut.length + 1 < 2 ^ w ∧
      2 * bdOut.length + 2 < 2 ^ w ∧ LcAddrs w L S ∧ aP + (A.length + B.length) < 2 ^ w ∧
      vOutP + vOut.length < 2 ^ w ∧ bdOutP + bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w⌝ *
    hgAssn L S * Assn.list emP (lcMarks (List.replicate S.capE 0) A 1) *
    Assn.list aP (A ++ B) * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
    (hdrP ↦ a0) * (hdrP + 1 ↦ a1)
  post := fun (L, S, A, B, vOut, bdOut, s, k) args r =>
    ⨆ (aP : ℕ) (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (a0 : ℕ) (a1 : ℕ)
      (vOut' : List ℕ) (bdOut' : List ℕ),
    ⌜args = [L.descP, aP, A.length, B.length, emP, vOutP, bdOutP, hdrP, s, k,
        S.toHGraph.lam A.toFinset] ∧ vOut'.length = vOut.length ∧
      bdOut'.length = bdOut.length ∧ KwCheckOut S.toHGraph s k A B r⌝ *
    hgAssn L S * Assn.list emP (lcMarks (List.replicate S.capE 0) A 1) *
    Assn.list aP (A ++ B) * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
    (hdrP ↦ a0) * (hdrP + 1 ↦ a1)

/-- The cost of `kwCheck`. -/
@[expose] def kwCheckCost (G : HGraph ℕ ℕ) (A B : List ℕ) : ℕ :=
  25 * B.length + 220 * edgeSetWork G B + 220 * edgeSetWork G (A ++ B) + 500

set_option maxHeartbeats 1000000 in
theorem kwCheck_meets {w : ℕ} {p : Program} {f disjP bdP : ℕ}
    (hp : p.procs[f]? = some (kwCheck disjP bdP))
    (hdisj : Meets w p disjP ((kwDisjSpec w).withCost fun x _ => 25 * x.2.1.length + 20))
    (hbd : Meets w p bdP ((hgComputeBdSpec w).withCost fun x _ =>
      220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150)) :
    Meets w p f ((kwCheckSpec w).withCost fun x _ =>
      kwCheckCost x.2.1.toHGraph x.2.2.1 x.2.2.2.1) := by
  sep_enter ⟨L, S, A, B, vOut, bdOut, s, k⟩
    with hV hAn hBn hAE hBE hsv hsb hwAB hws hwv hwb hA haP hvOutP hbdOutP hhdrP
  obtain ⟨hdesc, hvD, hvH, hvM, heH, hiV, hiE, hviN, heiN⟩ := hA
  have hAc : ∀ e ∈ A, e < S.capE := fun e he => hV.lt_capE (hAE e he)
  have hBc : ∀ e ∈ B, e < S.capE := fun e he => hV.lt_capE (hBE e he)
  have hsumB : (B.map fun e => (S.toHGraph.inc e).card).sum ≤
      ((A ++ B).map fun e => (S.toHGraph.inc e).card).sum := by simp
  sep_step
  sep_apply (Assn.list_append aP A B)
  obtain rfl : bP = aP + A.length := by assumption
  sep_step from (A, B, S.capE)
  have hdo : (ok = 1 ∧ ∀ e ∈ B, e ∉ A) ∨ (ok = 0 ∧ ∃ e ∈ B, e ∈ A) := by assumption
  sep_step
  · sep_apply (Assn.list_append aP A B).symm
    sep_run
    · unfold kwCheckCost; wr_omega
    · rcases hdo with ⟨h1, -⟩ | ⟨-, hm⟩
      · wr_omega
      · exact Or.inl ⟨rfl, not_kwCand_of_mem hm⟩
  · have hdis : ∀ e ∈ B, e ∉ A := by
      rcases hdo with ⟨-, h⟩ | ⟨h0, -⟩
      · exact h
      · wr_omega
    sep_step
    sep_step from (L, S, B, vOut, bdOut)
    have hl1 : l1 = S.toHGraph.lam B.toFinset := by assumption
    have hv1 : vLen = (S.toHGraph.edgeVerts B.toFinset).card := by assumption
    have hl1b : S.toHGraph.lam B.toFinset ≤ bdOut.length := by assumption
    have hvl : vLen ≤ vOut.length := by assumption
    have hvO1 : vOut'.length = vOut.length := by assumption
    have hbO1 : bdOut'.length = bdOut.length := by assumption
    sep_step
    sep_step
    · sep_apply (Assn.list_append aP A B).symm
      sep_run
      · unfold kwCheckCost; wr_omega
      · refine Or.inl ⟨rfl, fun hc => ?_⟩
        have := ((kwCand_list_iff hBE hdis).mp hc).2.2.2
        wr_omega
    · sep_step
      sep_step
      sep_apply (Assn.list_append aP A B).symm
      have hABn : (A ++ B).Nodup := List.nodup_append.mpr ⟨hAn, hBn, fun a ha b hb hab => by
        subst hab; exact hdis a hb ha⟩
      have hABE : ∀ e ∈ A ++ B, e ∈ S.toHGraph.edges := fun e he => by
        rcases List.mem_append.mp he with h | h
        · exact hAE e h
        · exact hBE e h
      sep_step from (L, S, A ++ B, vOut', bdOut')
      have hl2 : l2 = S.toHGraph.lam (A ++ B).toFinset := by assumption
      have hl2b : S.toHGraph.lam (A ++ B).toFinset ≤ bdOut'.length := by assumption
      have hiff := kwCand_list_iff (s := s) (k := k) hBE hdis
      have hsum := kwSum_list S.toHGraph A B
      sep_step
      · sep_run
        · unfold kwCheckCost; wr_omega
        · exact Or.inl ⟨rfl, fun hc => by have := (hiff.mp hc).1; wr_omega⟩
      · sep_step
        sep_step
        · sep_run
          · unfold kwCheckCost; wr_omega
          · exact Or.inl ⟨rfl, fun hc => by have := (hiff.mp hc).2.1; wr_omega⟩
        · sep_step
          sep_step
          · sep_run
            · unfold kwCheckCost; wr_omega
            · exact Or.inr ⟨by wr_omega, hiff.mpr ⟨by wr_omega, by wr_omega, Or.inl (by wr_omega), by wr_omega⟩⟩
          · sep_step
            sep_step
            · sep_run
              · unfold kwCheckCost; wr_omega
              · exact Or.inr ⟨by wr_omega, hiff.mpr ⟨by wr_omega, by wr_omega, Or.inr (by wr_omega), by wr_omega⟩⟩
            · sep_step
              sep_run
              · unfold kwCheckCost; wr_omega
              · refine Or.inl ⟨rfl, fun hc => ?_⟩
                have := (hiff.mp hc).2.2.1
                wr_omega

end MinorDecomp
