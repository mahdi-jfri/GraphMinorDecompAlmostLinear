module

public import MinorDecomp.Wall.FlatTransAlgoAllAttachments
public import MinorDecomp.Wall.FlatTransAlgoAttachmentTrace
import MinorDecomp.Wram.FastArithHook

/-!
# Meaning of a complete component-boundary pass

The pass for GSW Lemma 7.1 keeps extrema for every component.
Its combined trace records available terminals from each boundary list.
The representation proof connects that trace with the arrays used to find
independent attachment columns.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- All available attachments in the first `j` component boundary lists. -/
def flatAllAttachmentTrace (labels blocked : List ℕ) (rows : ℕ → List ℕ) :
    ℕ → Finset (ℕ × ℕ × ℕ)
  | 0 => ∅
  | j + 1 => flatAllAttachmentTrace labels blocked rows j ∪
      flatAttachmentTrace labels blocked (rows j) j (rows j).length

/-- The pass preserves the attachment-table representation across components. -/
theorem flatAllAttachmentsPrefix_rep {slots cols : ℕ}
    {labels blocked low high lowSite highSite : List ℕ} {rows : ℕ → List ℕ}
    (hrep : FlatExtremaRep slots cols ∅ low high lowSite highSite)
    (hrows : ∀ c < slots, ∀ v ∈ rows c, v < labels.length ∧ labels.getD v 0 ≤ cols)
    {j : ℕ} (hj : j ≤ slots) :
    let s := flatAllAttachmentsPrefix labels blocked rows (low, high, lowSite, highSite) j
    FlatExtremaRep slots cols (flatAllAttachmentTrace labels blocked rows j)
      s.1 s.2.1 s.2.2.1 s.2.2.2 := by
  induction j with
  | zero => exact hrep
  | succ j ih =>
    have hjs : j < slots := by wr_omega
    exact flatAttachmentPrefix_rep_union (ih (by wr_omega)) hjs (hrows j hjs) le_rfl

/-- Recorded attachments name terminals in the corresponding component boundary. -/
theorem flatAllAttachmentTrace_mem {labels blocked : List ℕ} {rows : ℕ → List ℕ}
    {j c k v : ℕ} (hmem : (c, k, v) ∈ flatAllAttachmentTrace labels blocked rows j) :
    c < j ∧ v ∈ rows c ∧ labels.getD v 0 = k + 1 ∧ blocked.getD k 0 = 0 := by
  induction j with
  | zero => simp [flatAllAttachmentTrace] at hmem
  | succ j ih =>
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · have h := ih hmem
      exact ⟨Nat.lt_succ_of_lt h.1, h.2⟩
    · have h := flatAttachmentTrace_mem le_rfl hmem
      obtain rfl := h.1
      exact ⟨Nat.lt_succ_self _, h.2⟩

/-- Every scanned available terminal belongs to the combined trace. -/
theorem flatAllAttachmentTrace_complete {labels blocked : List ℕ} {rows : ℕ → List ℕ}
    {j c v : ℕ} (hc : c < j) (hv : v ∈ rows c)
    (hlabel : labels.getD v 0 ≠ 0)
    (hblocked : blocked.getD (labels.getD v 0 - 1) 0 = 0) :
    (c, labels.getD v 0 - 1, v) ∈ flatAllAttachmentTrace labels blocked rows j := by
  induction j with
  | zero => wr_omega
  | succ j ih =>
    apply Finset.mem_union.mpr
    by_cases heq : c = j
    · subst c
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      have hg := List.getD_eq_getElem (rows j) 0 hi
      right
      simpa only [hg] using flatAttachmentTrace_complete (labels := labels) (blocked := blocked)
        (neighbors := rows j) (comp := j) hi
        (by simpa only [hg] using hlabel) (by simpa only [hg] using hblocked)
    · exact Or.inl (ih (by wr_omega))

/-- The trace contains exactly the available terminals of the scanned rows. -/
theorem flatAllAttachmentTrace_mem_iff {labels blocked : List ℕ} {rows : ℕ → List ℕ}
    {j c k v : ℕ} :
    (c, k, v) ∈ flatAllAttachmentTrace labels blocked rows j ↔
      c < j ∧ v ∈ rows c ∧ labels.getD v 0 = k + 1 ∧ blocked.getD k 0 = 0 := by
  constructor
  · exact flatAllAttachmentTrace_mem
  · rintro ⟨hc, hv, hl, hb⟩
    have hn : labels.getD v 0 ≠ 0 := by wr_omega
    have hk : labels.getD v 0 - 1 = k := by wr_omega
    have h := flatAllAttachmentTrace_complete hc hv hn (by rw [hk]; exact hb)
    simpa only [hk] using h

end

end MinorDecomp.Wall
