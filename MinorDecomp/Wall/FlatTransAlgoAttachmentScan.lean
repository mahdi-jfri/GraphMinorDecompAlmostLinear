module

public import MinorDecomp.Wall.FlatTransAlgoExtrema
import MinorDecomp.Wram.FastArithHook

/-!
# Scanning a component's boundary attachments

The extension search in the consecutive-column case of the maximal-forest proof
of GSW Theorem 6.3 (arXiv:2504.02532v1, Section 6.1) reuses `Wram.compOff`.
Its neighbourhood list for a component contains exactly the removed vertices
adjacent to that component. This file scans that list, keeps available terminal
vertices, and records their extreme columns. The sum of the neighbourhood-list
lengths is bounded by twice the number of graph edges by `compOffAssn`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Extrema after the first `j` boundary vertices of one component. -/
def flatAttachmentPrefix (labels blocked neighbors : List ℕ) (comp : ℕ)
    (initial : List ℕ × List ℕ × List ℕ × List ℕ) : ℕ → List ℕ × List ℕ × List ℕ × List ℕ
  | 0 => initial
  | j + 1 =>
    let old := flatAttachmentPrefix labels blocked neighbors comp initial j
    let vertex := neighbors.getD j 0
    let lab := labels.getD vertex 0
    if lab = 0 then old
    else if blocked.getD (lab - 1) 0 = 0 then
      flatAttachmentExtrema old.1 old.2.1 old.2.2.1 old.2.2.2 comp (lab - 1) vertex
    else old

/-- A boundary scan preserves all four component-array lengths. -/
theorem flatAttachmentPrefix_lengths (labels blocked neighbors : List ℕ) (comp : ℕ)
    (initial : List ℕ × List ℕ × List ℕ × List ℕ) (j : ℕ) :
    let s := flatAttachmentPrefix labels blocked neighbors comp initial j
    s.1.length = initial.1.length ∧ s.2.1.length = initial.2.1.length ∧
      s.2.2.1.length = initial.2.2.1.length ∧ s.2.2.2.length = initial.2.2.2.length := by
  induction j with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    dsimp only [flatAttachmentPrefix]
    split
    · exact ih
    · split
      · obtain ⟨h1, h2, h3, h4⟩ := flatAttachmentExtrema_lengths
          (flatAttachmentPrefix labels blocked neighbors comp initial j).1
          (flatAttachmentPrefix labels blocked neighbors comp initial j).2.1
          (flatAttachmentPrefix labels blocked neighbors comp initial j).2.2.1
          (flatAttachmentPrefix labels blocked neighbors comp initial j).2.2.2
          comp (labels.getD (neighbors.getD j 0) 0 - 1) (neighbors.getD j 0)
        exact ⟨h1.trans ih.1, h2.trans ih.2.1, h3.trans ih.2.2.1, h4.trans ih.2.2.2⟩
      · exact ih

/-- Scan the boundary list supplied by `compOff` for one component. -/
wram_def flatScanAttachments (recordP : ℕ) (nb, len, labels, blocked, lp, hp, lv, hv, comp) {
  for j in 0 .. len {
    vertex := mem[nb + j]
    lab := mem[labels + vertex]
    if lab {
      col := lab - 1
      if mem[blocked + col] {
        skip
      } else {
        unused := recordP(lp, hp, lv, hv, comp, col, vertex)
      }
    }
    vertex := 0
    lab := 0
    col := 0
    unused := 0
  }
  return 0
}

/-- The boundary list and label arrays are preserved. A terminal label is one
plus its column. Zero labels and blocked columns contribute no attachment. -/
def flatScanAttachmentsSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (labels, blocked, neighbors, low, high, lowSite, highSite, comp) args =>
    ⨆ (nb : ℕ) (labelPtr : ℕ) (blockPtr : ℕ) (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ),
    ⌜args = [nb, neighbors.length, labelPtr, blockPtr, lp, hp, lv, hv, comp] ∧
      comp < low.length ∧ high.length = low.length ∧ lowSite.length = low.length ∧
      highSite.length = low.length ∧
      (∀ v ∈ neighbors, v < labels.length ∧ labels.getD v 0 ≤ blocked.length) ∧ 1 < 2 ^ w⌝ *
    Assn.list nb neighbors * Assn.list labelPtr labels * Assn.list blockPtr blocked *
    Assn.list lp low * Assn.list hp high * Assn.list lv lowSite * Assn.list hv highSite
  post := fun (labels, blocked, neighbors, low, high, lowSite, highSite, comp) args ret =>
    ⨆ (nb : ℕ) (labelPtr : ℕ) (blockPtr : ℕ) (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ),
    let s := flatAttachmentPrefix labels blocked neighbors comp (low, high, lowSite, highSite) neighbors.length
    ⌜args = [nb, neighbors.length, labelPtr, blockPtr, lp, hp, lv, hv, comp] ∧ ret = 0⌝ *
    Assn.list nb neighbors * Assn.list labelPtr labels * Assn.list blockPtr blocked *
    Assn.list lp s.1 * Assn.list hp s.2.1 * Assn.list lv s.2.2.1 * Assn.list hv s.2.2.2

/-- Scanning a component boundary takes at most `180 * neighbors.length + 40` steps. -/
theorem flatScanAttachments_meets {w : ℕ} {p : Program} {f recordP : ℕ}
    (hproc : p.procs[f]? = some (flatScanAttachments recordP))
    (hrecord : Meets w p recordP ((flatRecordAttachmentSpec w).withCost fun _ _ => 80)) :
    Meets w p f ((flatScanAttachmentsSpec w).withCost fun x _ => 180 * x.2.2.1.length + 40) := by
  sep_enter ⟨labels, blocked, neighbors, low, high, lowSite, highSite, comp⟩ with
    hc hh hlv hhv hneighbors hw
  let initial := (low, high, lowSite, highSite)
  sep_for fun j =>
    let s := flatAttachmentPrefix labels blocked neighbors comp initial j
    ⟨[nb, neighbors.length, labelPtr, blockPtr, lp, hp, lv, hv, comp, j, 0, 0, 0, 0],
      j ≤ neighbors.length, 160 * (neighbors.length - j) + 10,
      [Assn.list nb neighbors, Assn.list labelPtr labels, Assn.list blockPtr blocked,
       Assn.list lp s.1, Assn.list hp s.2.1, Assn.list lv s.2.2.1, Assn.list hv s.2.2.2]⟩
  · let s := flatAttachmentPrefix labels blocked neighbors comp initial j
    have hlens := flatAttachmentPrefix_lengths labels blocked neighbors comp initial j
    have hvertex := hneighbors _ (List.getElem_mem hhi)
    have hng := List.getD_eq_getElem neighbors 0 hhi
    have hlg := List.getD_eq_getElem labels 0 hvertex.1
    have hbound : labels[neighbors[j]'hhi]'hvertex.1 ≤ blocked.length := hlg ▸ hvertex.2
    have hcS : comp < s.1.length := by rw [hlens.1]; exact hc
    have hH : s.2.1.length = s.1.length := hlens.2.1.trans hh |>.trans hlens.1.symm
    have hLV : s.2.2.1.length = s.1.length := hlens.2.2.1.trans hlv |>.trans hlens.1.symm
    have hHV : s.2.2.2.length = s.1.length := hlens.2.2.2.trans hhv |>.trans hlens.1.symm
    sep_step
    sep_step
    try subst lab
    sep_step
    · sep_step
      have hcol : labels[neighbors[j]'hhi]'hvertex.1 - 1 < blocked.length := by wr_omega
      have hbg := List.getD_eq_getElem blocked 0 hcol
      sep_step
      · subst col
        sep_step
        · have hnext : flatAttachmentPrefix labels blocked neighbors comp initial (j + 1) = s := by
            rw [flatAttachmentPrefix]
            simp only [hng, hlg, hbg]
            split_ifs <;> rfl
          rw [hnext]
          sep_run
        · have hnext : flatAttachmentPrefix labels blocked neighbors comp initial (j + 1) =
              flatAttachmentExtrema s.1 s.2.1 s.2.2.1 s.2.2.2 comp
                (labels[neighbors[j]'hhi]'hvertex.1 - 1) (neighbors[j]'hhi) := by
            rw [flatAttachmentPrefix]
            simp only [hng, hlg, hbg]
            split_ifs <;> first | rfl | wr_omega
          sep_step from (s.1, s.2.1, s.2.2.1, s.2.2.2, comp,
            labels[neighbors[j]'hhi]'hvertex.1 - 1, neighbors[j]'hhi)
          rw [hnext]
          sep_run

    · have hnext : flatAttachmentPrefix labels blocked neighbors comp initial (j + 1) = s := by
        rw [flatAttachmentPrefix]
        simp only [hng, hlg]
        split_ifs <;> rfl
      rw [hnext]
      sep_run
  · sep_run

end

end MinorDecomp.Wall
