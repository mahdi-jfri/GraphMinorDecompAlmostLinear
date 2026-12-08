module

public import MinorDecomp.Wall.FlatTransAlgoAttachmentScan
public import MinorDecomp.Wall.FlatTransAlgoBoundaryArrays
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Scanning all component boundaries

The forest-extension search for GSW Lemma 7.1 reads the boundary
lists returned by `compOff`. One pass calls the attachment scan on each row.
Its cost is linear in the number of components and the sum of row lengths.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Tables after scanning the first `j` component boundary lists. -/
def flatAllAttachmentsPrefix (labels blocked : List ℕ) (rows : ℕ → List ℕ)
    (initial : List ℕ × List ℕ × List ℕ × List ℕ) :
    ℕ → List ℕ × List ℕ × List ℕ × List ℕ
  | 0 => initial
  | j + 1 => flatAttachmentPrefix labels blocked (rows j) j
      (flatAllAttachmentsPrefix labels blocked rows initial j) (rows j).length

/-- Read each component's offset pair and scan its boundary. -/
wram_def flatAllAttachments (scanP : ℕ) (off, nb, labels, blocked, lp, hp, lv, hv, count) {
  for j in 0 .. count {
    first := mem[off + j]
    last := mem[off + j + 1]
    unused := scanP(nb + first, last - first, labels, blocked, lp, hp, lv, hv, j)
    first := 0
    last := 0
    unused := 0
  }
  return 0
}

/-- The pass preserves the boundary arrays, terminal labels, and blocked columns.
Only the four component tables change. -/
def flatAllAttachmentsSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × (ℕ → List ℕ) × ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (labels, blocked, rows, count, low, high, lowSite, highSite) args =>
    ⨆ (off : ℕ) (nb : ℕ) (labelPtr : ℕ) (blockPtr : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ),
    ⌜args = [off, nb, labelPtr, blockPtr, lp, hp, lv, hv, count] ∧
      low.length = count ∧ high.length = count ∧ lowSite.length = count ∧ highSite.length = count ∧
      (∀ j < count, ∀ v ∈ rows j, v < labels.length ∧ labels.getD v 0 ≤ blocked.length) ∧
      nb + start rows count < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj off nb count rows * Assn.list labelPtr labels * Assn.list blockPtr blocked *
    Assn.list lp low * Assn.list hp high * Assn.list lv lowSite * Assn.list hv highSite
  post := fun (labels, blocked, rows, count, low, high, lowSite, highSite) args ret =>
    ⨆ (off : ℕ) (nb : ℕ) (labelPtr : ℕ) (blockPtr : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ),
    let s := flatAllAttachmentsPrefix labels blocked rows (low, high, lowSite, highSite) count
    ⌜args = [off, nb, labelPtr, blockPtr, lp, hp, lv, hv, count] ∧ ret = 0⌝ *
    Assn.adj off nb count rows * Assn.list labelPtr labels * Assn.list blockPtr blocked *
    Assn.list lp s.1 * Assn.list hp s.2.1 * Assn.list lv s.2.2.1 * Assn.list hv s.2.2.2

/-- Scanning component boundaries preserves all four table lengths. -/
theorem flatAllAttachmentsPrefix_lengths (labels blocked : List ℕ) (rows : ℕ → List ℕ)
    (initial : List ℕ × List ℕ × List ℕ × List ℕ) (j : ℕ) :
    let s := flatAllAttachmentsPrefix labels blocked rows initial j
    s.1.length = initial.1.length ∧ s.2.1.length = initial.2.1.length ∧
    s.2.2.1.length = initial.2.2.1.length ∧ s.2.2.2.length = initial.2.2.2.length := by
  induction j with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    have h := flatAttachmentPrefix_lengths labels blocked (rows j) j
      (flatAllAttachmentsPrefix labels blocked rows initial j) (rows j).length
    exact ⟨h.1.trans ih.1, h.2.1.trans ih.2.1,
      h.2.2.1.trans ih.2.2.1, h.2.2.2.trans ih.2.2.2⟩

/-- The pass costs at most `180 * total boundary length + 120 * count + 50`. -/
theorem flatAllAttachments_meets {w : ℕ} {p : Program} {f scanP : ℕ}
    (hproc : p.procs[f]? = some (flatAllAttachments scanP))
    (hscan : Meets w p scanP ((flatScanAttachmentsSpec w).withCost fun x _ =>
      180 * x.2.2.1.length + 40)) :
    Meets w p f ((flatAllAttachmentsSpec w).withCost fun x _ =>
      180 * start x.2.2.1 x.2.2.2.1 + 120 * x.2.2.2.1 + 50) := by
  sep_enter ⟨labels, blocked, rows, count, low, high, lowSite, highSite⟩ with
    hl hh hlv hhv hrows hspace hw
  let initial := (low, high, lowSite, highSite)
  rw [← adj_eq]
  sep_for fun j =>
    let s := flatAllAttachmentsPrefix labels blocked rows initial j
    ⟨[off, nb, labelPtr, blockPtr, lp, hp, lv, hv, count, j, 0, 0, 0],
      j ≤ count,
      180 * (start rows count - start rows j) + 100 * (count - j) + 10,
      [Assn.list off (offsets count rows), Assn.list nb (targets count rows),
       Assn.list labelPtr labels, Assn.list blockPtr blocked,
       Assn.list lp s.1, Assn.list hp s.2.1, Assn.list lv s.2.2.1, Assn.list hv s.2.2.2]⟩
  · let s := flatAllAttachmentsPrefix labels blocked rows initial j
    have lens := flatAllAttachmentsPrefix_lengths labels blocked rows initial j
    have hc : j < s.1.length := by rw [lens.1]; exact hl ▸ hhi
    have hH : s.2.1.length = s.1.length := by rw [lens.2.1, lens.1]; exact hh.trans hl.symm
    have hLV : s.2.2.1.length = s.1.length := by rw [lens.2.2.1, lens.1]; exact hlv.trans hl.symm
    have hHV : s.2.2.2.length = s.1.length := by rw [lens.2.2.2, lens.1]; exact hhv.trans hl.symm
    have hrow := hrows j hhi
    have hstart := start_mono rows (show j + 1 ≤ count by wr_omega)
    have hstep := start_succ rows j
    have hoff0 := offsets_getD rows (show j ≤ count by wr_omega)
    have hoff1 := offsets_getD rows (show j + 1 ≤ count by wr_omega)
    have ho0 : j < (offsets count rows).length := by rw [length_offsets]; wr_omega
    have ho1 : j + 1 < (offsets count rows).length := by rw [length_offsets]; wr_omega
    have hg0 := List.getD_eq_getElem (offsets count rows) 0 ho0
    have hg1 := List.getD_eq_getElem (offsets count rows) 0 ho1
    have hval0 : (offsets count rows)[j] = start rows j := hg0.symm.trans hoff0
    have hval1 : (offsets count rows)[j + 1] = start rows (j + 1) := hg1.symm.trans hoff1
    sep_step
    sep_step
    sep_apply (flatBoundaryTargets_assn nb rows hhi)
    have hsub : start rows (j + 1) - start rows j = (rows j).length := by rw [hstep]; wr_omega
    sep_step from (labels, blocked, rows j, s.1, s.2.1, s.2.2.1, s.2.2.2, j)
    sep_apply (flatBoundaryTargets_assn nb rows hhi).symm
    simp only [flatAllAttachmentsPrefix]
    sep_run
  · dsimp only [Spec.withCost, flatAllAttachmentsSpec]
    simp only [← adj_eq]
    sep_run

/-- One deterministic module scans all component boundaries. -/
def flatAllAttachmentsMod : Module String :=
  ⟨[("flat_all_attachments", fun idx => flatAllAttachments (idx "flat_scan_attachments")),
    ("flat_scan_attachments", fun idx => flatScanAttachments (idx "flat_record_attachment")),
    ("flat_record_attachment", fun _ => flatRecordAttachment)]⟩

/-- Every placing program has the verified component-boundary pass. -/
theorem flatAllAttachmentsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatAllAttachmentsMod.Placed p idx) :
    Meets w p (idx "flat_all_attachments")
      ((flatAllAttachmentsSpec w).withCost fun x _ =>
        180 * start x.2.2.1 x.2.2.2.1 + 120 * x.2.2.2.1 + 50) := by
  apply flatAllAttachments_meets
  · exact hp.get (n := "flat_all_attachments")
      (b := fun idx => flatAllAttachments (idx "flat_scan_attachments"))
      (by first | mem_step | simp [flatAllAttachmentsMod])
  · apply flatScanAttachments_meets
    · exact hp.get (n := "flat_scan_attachments")
        (b := fun idx => flatScanAttachments (idx "flat_record_attachment"))
        (by first | mem_step | simp [flatAllAttachmentsMod])
    · exact flatRecordAttachment_meets (hp.get (n := "flat_record_attachment")
        (b := fun _ => flatRecordAttachment) (by first | mem_step | simp [flatAllAttachmentsMod]))

/-- All three procedures are deterministic and have distinct names. -/
theorem flatAllAttachmentsMod_deterministic :
    flatAllAttachmentsMod.NoRand ∧ flatAllAttachmentsMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatAllAttachmentsMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
      simp [flatAllAttachments, flatScanAttachments, flatRecordAttachment,
        forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall
