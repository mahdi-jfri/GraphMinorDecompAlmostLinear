module

public import MinorDecomp.Lean.HGraphOps
import MinorDecomp.Wram.FastArithHook

/-!
# The internal-connectivity test in Korhonen's Lemma 11.2

Section 11 of arXiv:2411.02658v1 tests internal connectivity using Lemma 3.13.
Its program returns component labels for the listed hyperedges. Checking that the
nonempty list of hyperedges has one label decides internal connectivity. We scan
only the hyperedge labels, since the work array can also contain vertex labels.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Test whether the first `n` component labels are nonempty and all equal. -/
wram_def connChipLabels (a, n) {
  if n == 0 { return 0 }
  first := mem[a]
  for i in 0 .. n {
    if mem[a + i] == first { skip } else { return 0 }
  }
  return 1
}

/-- The label scan preserves its entire input array and reads only its first `n`
entries. This is the scan following Lemma 3.13 in the proof of Lemma 11.2. -/
def connChipLabelsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (labels, n) args => ⨆ a : ℕ,
    ⌜args = [a, n] ∧ n ≤ labels.length ∧ 1 < 2 ^ w⌝ * Assn.list a labels
  post := fun (labels, n) args r => ⨆ a : ℕ,
    ⌜args = [a, n] ∧ (r = 0 ∨ r = 1) ∧
      (r = 1 ↔ 0 < n ∧ ∀ i < n, labels.getD i 0 = labels.getD 0 0)⌝ *
    Assn.list a labels

/-- The connectivity-label scan takes at most `30 n + 40` steps. -/
theorem connChipLabels_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some connChipLabels) :
    Meets w p f ((connChipLabelsSpec w).withCost fun x _ => 30 * x.2 + 40) := by
  sep_enter ⟨labels, n⟩ with hlen hw
  sep_step
  · sep_run
  · have hpos : 0 < n := by wr_omega
    have hfirst : labels[0]'(by wr_omega) = labels.getD 0 0 :=
      (List.getD_eq_getElem labels 0 (by wr_omega)).symm
    sep_step
    sep_step
    sep_for fun i => ⟨[a, n, labels[0]'(by wr_omega), i],
      ∀ j < i, labels.getD j 0 = labels.getD 0 0,
      20 * (n - i) + 5, [Assn.list a labels]⟩
    · have hget : labels.getD i 0 = labels[i]'(by wr_omega) := List.getD_eq_getElem _ _ _
      sep_step
      · sep_run
        intro j hj
        rcases Nat.lt_or_ge j i with hj' | hj'
        · exact hinv j hj'
        · have hji : j = i := by wr_omega
          rw [hji, hget, hcond_1, hfirst]
      · have hbad : labels.getD i 0 ≠ labels.getD 0 0 := by
          rw [hget, ← hfirst]
          exact hcond_1
        sep_run
        exact ⟨by wr_omega, fun h => (hbad (h.2 i hhi)).elim⟩
    · sep_run
      exact iff_of_true rfl ⟨hpos, hinv⟩

/-- The labels returned by Lemma 3.13 decide the connectivity condition of
Lemma 11.2. The bound on the number of labels is part of that procedure's post. -/
theorem internallyConnected_iff_componentLabels {G : HGraph ℕ ℕ} {A labels : List ℕ}
    (hA : A.toFinset ⊆ G.edges)
    (hlabels : ∀ i (hi : i < A.length), ∀ j (hj : j < A.length),
      labels.getD i 0 = labels.getD j 0 ↔ A[j]'hj ∈ G.intComp A.toFinset (A[i]'hi)) :
    G.IsInternallyConnected A.toFinset ↔
      0 < A.length ∧ ∀ i < A.length, labels.getD i 0 = labels.getD 0 0 := by
  classical
  constructor
  · intro hconnected
    have hpos : 0 < A.length := by
      obtain ⟨e, he⟩ := hconnected.1
      have := List.length_pos_of_mem (List.mem_toFinset.mp he)
      exact this
    refine ⟨hpos, fun i hi => ?_⟩
    have hroot : A[0]'hpos ∈ A.toFinset := List.mem_toFinset.mpr (List.getElem_mem hpos)
    have hc := G.intComp_isInternalComponent hA hroot
    have heq : G.intComp A.toFinset (A[0]'hpos) = A.toFinset :=
      (hc.2.2 _ (Finset.Subset.refl _) hc.1 hconnected).symm
    apply Eq.symm
    apply (hlabels 0 hpos i hi).mpr
    rw [heq]
    exact List.mem_toFinset.mpr (List.getElem_mem hi)
  · rintro ⟨hpos, hall⟩
    have hroot : A[0]'hpos ∈ A.toFinset := List.mem_toFinset.mpr (List.getElem_mem hpos)
    have heq : G.intComp A.toFinset (A[0]'hpos) = A.toFinset := by
      apply Finset.Subset.antisymm (G.intComp_subset _ _) _
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      exact (hlabels 0 hpos i hi).mp (hall i hi).symm
    rw [← heq]
    exact (G.intComp_isInternalComponent hA hroot).2.1

/-- Run Lemma 3.13 and test the labels of its hyperedge nodes. -/
wram_def connChipConnected (componentsP labelsP : ℕ)
    (descP, aPtr, aLen, vOut, bdOut, outHdr, bipBuf, tankP) {
  c := componentsP(descP, aPtr, aLen, vOut, bdOut, outHdr, bipBuf, tankP)
  labels := mem[outHdr + 2]
  r := labelsP(labels, aLen)
  return r
}

/-- The internal-connectivity test in Lemma 11.2. It has exactly the workspace
precondition of Lemma 3.13 and preserves the graph and the tested edge list. -/
def connChipConnectedSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := (hgInternalCompsSpec w).pre
  post := fun (L, S, A, _, _, _) args r =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (bipBuf : ℕ) (tankP : ℕ),
    ⌜args = [L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, bipBuf, tankP] ∧
      (r = 0 ∨ r = 1) ∧ (r = 1 ↔ S.toHGraph.IsInternallyConnected A.toFinset)⌝ *
    hgAssn L S * Assn.list aPtr A

/-- Including Lemma 3.13, the test takes linear incidence work. -/
theorem connChipConnected_meets {w : ℕ} {p : Program} {f componentsP labelsP : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (connChipConnected componentsP labelsP))
    (hc : Meets w p componentsP ((hgInternalCompsSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 1200))
    (hl : Meets w p labelsP ((connChipLabelsSpec w).withCost fun x _ => 30 * x.2 + 40)) :
    Meets w p f ((connChipConnectedSpec w).withCost fun x _ =>
      1800 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 1400) := by
  sep_enter ⟨L, S, A, vOut, bdOut, bipEs⟩ with hV hnd hAE hv hb he hfit
    hd hdeg hmark hhead hinc hnext haP hvP hbP hhP heP htP
  have hA : A.toFinset ⊆ S.toHGraph.edges := fun e he => hAE e (List.mem_toFinset.mp he)
  have hwork : A.length ≤ edgeSetWork S.toHGraph A := by
    exact hgOps_len_le_edgeSetWork _ _
  sep_step from (L, S, A, vOut, bdOut, bipEs)
  have hlen : A.length ≤ compLabels.length := by assumption
  have hlabels : ∀ i (hi : i < A.length), ∀ j (hj : j < A.length),
      compLabels.getD i 0 = compLabels.getD j 0 ↔
        A[j]'hj ∈ S.toHGraph.intComp A.toFinset (A[i]'hi) := by assumption
  have hiff := internallyConnected_iff_componentLabels hA hlabels
  sep_step
  sep_step from (compLabels, A.length)
  sep_run

end MinorDecomp
