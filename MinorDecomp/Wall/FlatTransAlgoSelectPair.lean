module

public import MinorDecomp.Wall.FlatTransAlgoAttachmentPair
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Selecting a component boundary pair

The component extension test in GSW Lemma 7.1 resets and scans
the attachment tables. If it finds independent extreme columns, it writes
their terminal witnesses to a pair buffer. Failure returns the component
count and a zero pair, together with the scan's absence certificate.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Search the boundaries and copy the chosen terminal witnesses. -/
wram_def flatSelectAttachmentPair (fillP searchP readP : ℕ)
    (off, nb, labels, blocked, lp, hp, lv, hv, count, cols, pair) {
  unused := fillP(pair, 2, 0)
  found := searchP(off, nb, labels, blocked, lp, hp, lv, hv, count, cols)
  if found < count { unused := readP(lv, hv, count, found, pair) }
  return found
}

/-- The returned component is wide, or the count sentinel certifies no wide
component exists. The buffer contains its extreme terminal witnesses. -/
def flatSelectAttachmentPairSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun (labels, blocked, rows, count, cols) args =>
    ⨆ (off : ℕ) (nb : ℕ) (labelPtr : ℕ) (blockPtr : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ) (pair : ℕ),
    ⌜args = [off, nb, labelPtr, blockPtr, lp, hp, lv, hv, count, cols, pair] ∧
      0 < cols ∧ blocked.length = cols ∧ cols + 1 < 2 ^ w ∧
      (∀ j < count, ∀ v ∈ rows j, v < labels.length ∧ labels.getD v 0 ≤ cols) ∧
      nb + start rows count < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj off nb count rows * Assn.list labelPtr labels * Assn.list blockPtr blocked *
    Assn.block lp count * Assn.block hp count *
    Assn.block lv count * Assn.block hv count * Assn.block pair 2
  post := fun (labels, blocked, rows, count, cols) args ret =>
    ⨆ (off : ℕ) (nb : ℕ) (labelPtr : ℕ) (blockPtr : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ) (pair : ℕ)
      (low : List ℕ) (high : List ℕ) (lowSite : List ℕ) (highSite : List ℕ),
    ⌜args = [off, nb, labelPtr, blockPtr, lp, hp, lv, hv, count, cols, pair] ∧
      FlatExtremaRep count cols (flatAllAttachmentTrace labels blocked rows count)
        low high lowSite highSite ∧ ret ≤ count ∧
      (ret < count → low.getD ret 0 + 1 < high.getD ret 0) ∧
      (∀ j < ret, high.getD j 0 ≤ low.getD j 0 + 1)⌝ *
    Assn.adj off nb count rows * Assn.list labelPtr labels * Assn.list blockPtr blocked *
    Assn.list lp low * Assn.list hp high * Assn.list lv lowSite * Assn.list hv highSite *
    Assn.list pair [if ret < count then lowSite.getD ret 0 else 0,
      if ret < count then highSite.getD ret 0 else 0]

/-- Boundary scanning and copying cost at most
`180 * total boundary length + 260 * count + 550` steps. -/
theorem flatSelectAttachmentPair_meets {w : ℕ} {p : Program} {f fillP searchP readP : ℕ}
    (hproc : p.procs[f]? = some (flatSelectAttachmentPair fillP searchP readP))
    (hfill : Meets w p fillP ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10))
    (hsearch : Meets w p searchP ((flatSearchAttachmentsBlockSpec w).withCost fun x _ =>
      180 * start x.2.2.1 x.2.2.2.1 + 260 * x.2.2.2.1 + 300))
    (hread : Meets w p readP ((flatReadAttachmentPairSpec w).withCost fun _ _ => 40)) :
    Meets w p f ((flatSelectAttachmentPairSpec w).withCost fun x _ =>
      180 * start x.2.2.1 x.2.2.2.1 + 260 * x.2.2.2.1 + 550) := by
  sep_enter ⟨labels, blocked, rows, count, cols⟩ with
    hcols hblocked hfit hrows hspace hw
  sep_step from (2, 0)
  sep_step from (labels, blocked, rows, count, cols)
  have hls : lowSite.length = count := h.2.2.1
  have hhs : highSite.length = lowSite.length := h.2.2.2.1.trans hls.symm
  sep_step
  · sep_apply (Assn.list_le_block (a := pair) (l := List.replicate 2 0) List.length_replicate)
    sep_step from (lowSite, highSite, found)
    sep_run
    simp only [ite_eq_left hcond]
  · sep_run

/-- One module scans boundaries and extracts the chosen terminal pair. -/
def flatSelectPairMod : Module String :=
  ⟨[("flat_select_attachment_pair", fun idx => flatSelectAttachmentPair
      (idx "flat_attachment_fill") (idx "flat_search_attachments_block")
      (idx "flat_read_attachment_pair")),
    ("flat_read_attachment_pair", fun _ => flatReadAttachmentPair)] ++
    flatAttachmentBlockMod.procs⟩

/-- Every placing program implements the pair selector within its explicit bound. -/
theorem flatSelectPairMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatSelectPairMod.Placed p idx) :
    Meets w p (idx "flat_select_attachment_pair")
      ((flatSelectAttachmentPairSpec w).withCost fun x _ =>
        180 * start x.2.2.1 x.2.2.2.1 + 260 * x.2.2.2.1 + 550) := by
  have hb : flatAttachmentBlockMod.Placed p idx := by
    intro n b hh
    exact hp n b (List.mem_append_right _ hh)
  have hs : flatAttachmentSearchMod.Placed p idx := by
    intro n b hh
    exact hb n b (List.mem_append_right _ hh)
  apply flatSelectAttachmentPair_meets
  · exact hp.get (n := "flat_select_attachment_pair")
      (b := fun idx => flatSelectAttachmentPair (idx "flat_attachment_fill")
        (idx "flat_search_attachments_block") (idx "flat_read_attachment_pair"))
      (by first | mem_step | simp [flatSelectPairMod])
  · exact flatFillBlock_meets (hs.get (n := "flat_attachment_fill")
      (b := fun _ => fill) (by first | mem_step | simp [flatAttachmentSearchMod]))
  · exact flatAttachmentBlockMod_meets hb
  · exact flatReadAttachmentPair_meets (hp.get (n := "flat_read_attachment_pair")
      (b := fun _ => flatReadAttachmentPair) (by first | mem_step | simp [flatSelectPairMod]))

/-- The component selector is deterministic and has distinct procedure names. -/
theorem flatSelectPairMod_deterministic :
    flatSelectPairMod.NoRand ∧ flatSelectPairMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hmain | hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
      rcases hmain with rfl | rfl
      · simp [flatSelectAttachmentPair, Stmt.NoRand]
      · exact flatReadAttachmentPair_noRand
    · exact flatAttachmentBlockMod_deterministic.1 pair hb idx
  · decide

end

end MinorDecomp.Wall
