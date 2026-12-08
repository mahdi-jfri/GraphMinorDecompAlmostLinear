module

public import MinorDecomp.Wall.FlatTransAlgoAttachmentSearch
public import MinorDecomp.Wall.FlatTransAlgoFillBlock
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Reusing the component attachment workspace

An extension pass may reuse the four extrema tables from an earlier pass.
The standard fill procedure clears each owned block before the existing
attachment search. The same component-boundary certificate is returned,
with a linear cost for resetting the tables.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Reset the four tables and search the component attachment rows. -/
wram_def flatSearchAttachmentsBlock (fillP searchP : ℕ)
    (off, nb, labels, blocked, lp, hp, lv, hv, count, cols) {
  unused := fillP(lp, count, 0)
  unused := fillP(hp, count, 0)
  unused := fillP(lv, count, 0)
  unused := fillP(hv, count, 0)
  found := searchP(off, nb, labels, blocked, lp, hp, lv, hv, count, cols)
  return found
}

/-- The attachment search accepts arbitrary old contents in its four owned
workspace tables and returns the exact boundary extrema certificate. -/
def flatSearchAttachmentsBlockSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun (labels, blocked, rows, count, cols) args =>
    ⨆ (off : ℕ) (nb : ℕ) (labelPtr : ℕ) (blockPtr : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ),
    ⌜args = [off, nb, labelPtr, blockPtr, lp, hp, lv, hv, count, cols] ∧
      0 < cols ∧ blocked.length = cols ∧ cols + 1 < 2 ^ w ∧
      (∀ j < count, ∀ v ∈ rows j, v < labels.length ∧ labels.getD v 0 ≤ cols) ∧
      nb + start rows count < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj off nb count rows * Assn.list labelPtr labels * Assn.list blockPtr blocked *
    Assn.block lp count * Assn.block hp count *
    Assn.block lv count * Assn.block hv count
  post := fun (labels, blocked, rows, count, cols) args ret =>
    ⨆ (off : ℕ) (nb : ℕ) (labelPtr : ℕ) (blockPtr : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ)
      (low : List ℕ) (high : List ℕ) (lowSite : List ℕ) (highSite : List ℕ),
    ⌜args = [off, nb, labelPtr, blockPtr, lp, hp, lv, hv, count, cols] ∧
      FlatExtremaRep count cols (flatAllAttachmentTrace labels blocked rows count)
        low high lowSite highSite ∧ ret ≤ count ∧
      (ret < count → low.getD ret 0 + 1 < high.getD ret 0) ∧
      (∀ j < ret, high.getD j 0 ≤ low.getD j 0 + 1)⌝ *
    Assn.adj off nb count rows * Assn.list labelPtr labels * Assn.list blockPtr blocked *
    Assn.list lp low * Assn.list hp high * Assn.list lv lowSite * Assn.list hv highSite

/-- Resetting the tables and searching costs at most
`180 * total boundary length + 260 * count + 300` steps. -/
theorem flatSearchAttachmentsBlock_meets {w : ℕ} {p : Program} {f fillP searchP : ℕ}
    (hproc : p.procs[f]? = some (flatSearchAttachmentsBlock fillP searchP))
    (hfill : Meets w p fillP ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10))
    (hsearch : Meets w p searchP ((flatSearchAttachmentsSpec w).withCost fun x _ =>
      180 * start x.2.2.1 x.2.2.2.1 + 200 * x.2.2.2.1 + 180)) :
    Meets w p f ((flatSearchAttachmentsBlockSpec w).withCost fun x _ =>
      180 * start x.2.2.1 x.2.2.2.1 + 260 * x.2.2.2.1 + 300) := by
  sep_enter ⟨labels, blocked, rows, count, cols⟩ with
    hcols hblocked hfit hrows hspace hw
  sep_step from (count, 0)
  sep_step from (count, 0)
  sep_step from (count, 0)
  sep_step from (count, 0)
  sep_step from (labels, blocked, rows, count, cols)
  sep_run

/-- One deterministic module searches arbitrary owned attachment tables. -/
def flatAttachmentBlockMod : Module String :=
  ⟨[("flat_search_attachments_block", fun idx => flatSearchAttachmentsBlock
      (idx "flat_attachment_fill") (idx "flat_search_attachments"))] ++
    flatAttachmentSearchMod.procs⟩

/-- Every placing program implements resetting and searching with the stated cost. -/
theorem flatAttachmentBlockMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatAttachmentBlockMod.Placed p idx) :
    Meets w p (idx "flat_search_attachments_block")
      ((flatSearchAttachmentsBlockSpec w).withCost fun x _ =>
        180 * start x.2.2.1 x.2.2.2.1 + 260 * x.2.2.2.1 + 300) := by
  have hs : flatAttachmentSearchMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  apply flatSearchAttachmentsBlock_meets
  · exact hp.get (n := "flat_search_attachments_block")
      (b := fun idx => flatSearchAttachmentsBlock (idx "flat_attachment_fill")
        (idx "flat_search_attachments")) (by first | mem_step | simp [flatAttachmentBlockMod])
  · exact flatFillBlock_meets (hs.get (n := "flat_attachment_fill")
      (b := fun _ => fill) (by first | mem_step | simp [flatAttachmentSearchMod]))
  · exact flatAttachmentSearchMod_meets hs

/-- Resetting and searching have no random instructions and distinct procedure names. -/
theorem flatAttachmentBlockMod_deterministic :
    flatAttachmentBlockMod.NoRand ∧ flatAttachmentBlockMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hmain | hs
    · simp only [List.mem_singleton] at hmain
      subst pair
      simp [flatSearchAttachmentsBlock, Stmt.NoRand]
    · exact flatAttachmentSearchMod_deterministic.1 pair hs idx
  · decide

end

end MinorDecomp.Wall
