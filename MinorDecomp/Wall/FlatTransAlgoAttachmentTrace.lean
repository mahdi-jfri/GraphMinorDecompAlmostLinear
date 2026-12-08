module

public import MinorDecomp.Wall.FlatTransAlgoAttachmentScan
public import MinorDecomp.Wall.FlatTransAlgoExtremaRep
import MinorDecomp.Wram.FastArithHook

/-!
# Recorded component attachments

The boundary scan in the proof of GSW Lemma 7.1 records precisely the
available terminals it encounters. The trace below is proof data. The program
stores only the extrema and their witnesses.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Attachments in the first `j` boundary entries with nonzero terminal labels
and an unblocked column. A label is one plus its column. -/
def flatAttachmentTrace (labels blocked neighbors : List ℕ) (comp : ℕ) :
    ℕ → Finset (ℕ × ℕ × ℕ)
  | 0 => ∅
  | j + 1 =>
    let old := flatAttachmentTrace labels blocked neighbors comp j
    let vertex := neighbors.getD j 0
    let lab := labels.getD vertex 0
    if lab = 0 then old
    else if blocked.getD (lab - 1) 0 = 0 then insert (comp, lab - 1, vertex) old
    else old

/-- Every recorded triple names an available terminal in the boundary list. -/
theorem flatAttachmentTrace_mem {labels blocked neighbors : List ℕ}
    {comp j c k v : ℕ} (hj : j ≤ neighbors.length)
    (hmem : (c, k, v) ∈ flatAttachmentTrace labels blocked neighbors comp j) :
    c = comp ∧ v ∈ neighbors ∧ labels.getD v 0 = k + 1 ∧ blocked.getD k 0 = 0 := by
  induction j with
  | zero => simp [flatAttachmentTrace] at hmem
  | succ j ih =>
    have hj' : j < neighbors.length := by wr_omega
    dsimp only [flatAttachmentTrace] at hmem
    split_ifs at hmem with hz hb
    · exact ih (by wr_omega) hmem
    · rcases Finset.mem_insert.mp hmem with heq | hmem
      · cases heq
        refine ⟨rfl, ?_, by wr_omega, hb⟩
        rw [List.getD_eq_getElem neighbors 0 hj']
        exact List.getElem_mem hj'
      · exact ih (by wr_omega) hmem
    · exact ih (by wr_omega) hmem

/-- Every available terminal in a scanned boundary position is recorded. -/
theorem flatAttachmentTrace_complete {labels blocked neighbors : List ℕ}
    {comp i j : ℕ} (hij : i < j)
    (hlabel : labels.getD (neighbors.getD i 0) 0 ≠ 0)
    (hblocked : blocked.getD (labels.getD (neighbors.getD i 0) 0 - 1) 0 = 0) :
    (comp, labels.getD (neighbors.getD i 0) 0 - 1, neighbors.getD i 0) ∈
      flatAttachmentTrace labels blocked neighbors comp j := by
  induction j with
  | zero => wr_omega
  | succ j ih =>
    by_cases heq : i = j
    · subst i
      simp only [flatAttachmentTrace, hlabel, hblocked, ↓reduceIte, Finset.mem_insert_self]
    · have old := ih (by wr_omega)
      dsimp only [flatAttachmentTrace]
      split_ifs <;> first | exact old | exact Finset.mem_insert_of_mem old

/-- A scan can extend a trace already represented by the tables. -/
theorem flatAttachmentPrefix_rep_union {slots cols comp : ℕ}
    {labels blocked neighbors low high lowSite highSite : List ℕ}
    {prior : Finset (ℕ × ℕ × ℕ)}
    (hrep : FlatExtremaRep slots cols prior low high lowSite highSite)
    (hc : comp < slots)
    (hneighbors : ∀ v ∈ neighbors, v < labels.length ∧ labels.getD v 0 ≤ cols)
    {j : ℕ} (hj : j ≤ neighbors.length) :
    let s := flatAttachmentPrefix labels blocked neighbors comp
      (low, high, lowSite, highSite) j
    FlatExtremaRep slots cols (prior ∪ flatAttachmentTrace labels blocked neighbors comp j)
      s.1 s.2.1 s.2.2.1 s.2.2.2 := by
  induction j with
  | zero => simpa only [flatAttachmentTrace, flatAttachmentPrefix, Finset.union_empty] using hrep
  | succ j ih =>
    have hj' : j < neighbors.length := by wr_omega
    have hv := hneighbors _ (List.getElem_mem hj')
    have hg := List.getD_eq_getElem neighbors 0 hj'
    have bound : labels.getD (neighbors.getD j 0) 0 ≤ cols := by
      rw [hg]; exact hv.2
    have old := ih (by wr_omega)
    dsimp only [flatAttachmentPrefix, flatAttachmentTrace]
    split_ifs with hz hb
    · exact old
    · rw [Finset.union_insert]
      exact flatExtremaRep_record old hc (by wr_omega)
    · exact old

end

end MinorDecomp.Wall
