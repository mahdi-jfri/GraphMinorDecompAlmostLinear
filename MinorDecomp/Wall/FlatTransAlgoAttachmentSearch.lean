module

public import MinorDecomp.Wall.FlatTransAlgoAllAttachmentTrace
public import MinorDecomp.Wall.FlatTransAlgoFindComponent
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Searching component attachments

The forest-extension step of GSW Lemma 7.1 initializes the minimum
column sentinel, scans the component boundaries, and finds a component with
independent attachment columns. The tables retain the terminal witnesses.
The procedure is uniform in the column count and the component count.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Initialize extrema, scan boundary rows, and find independent attachments. -/
wram_def flatSearchAttachments (fillP scanP findP : ℕ)
    (off, nb, labels, blocked, lp, hp, lv, hv, count, cols) {
  unused := fillP(lp, count, cols)
  unused := scanP(off, nb, labels, blocked, lp, hp, lv, hv, count)
  found := findP(lp, hp, count)
  return found
}

/-- All workspace tables start at zero. The minimum table is initialized to the
column-count sentinel. The result is the first wide component, or `count`.
The four resulting tables represent exactly the available boundary terminals. -/
def flatSearchAttachmentsSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun (labels, blocked, rows, count, cols) args =>
    ⨆ (off : ℕ) (nb : ℕ) (labelPtr : ℕ) (blockPtr : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ),
    ⌜args = [off, nb, labelPtr, blockPtr, lp, hp, lv, hv, count, cols] ∧
      0 < cols ∧ blocked.length = cols ∧ cols + 1 < 2 ^ w ∧
      (∀ j < count, ∀ v ∈ rows j, v < labels.length ∧ labels.getD v 0 ≤ cols) ∧
      nb + start rows count < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj off nb count rows * Assn.list labelPtr labels * Assn.list blockPtr blocked *
    Assn.list lp (List.replicate count 0) * Assn.list hp (List.replicate count 0) *
    Assn.list lv (List.replicate count 0) * Assn.list hv (List.replicate count 0)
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

/-- The attachment search costs at most
`180 * total boundary length + 200 * count + 180` steps. -/
theorem flatSearchAttachments_meets {w : ℕ} {p : Program} {f fillP scanP findP : ℕ}
    (hproc : p.procs[f]? = some (flatSearchAttachments fillP scanP findP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hscan : Meets w p scanP ((flatAllAttachmentsSpec w).withCost fun x _ =>
      180 * start x.2.2.1 x.2.2.2.1 + 120 * x.2.2.2.1 + 50))
    (hfind : Meets w p findP ((flatFindWideComponentSpec w).withCost fun x _ =>
      40 * x.1.length + 30)) :
    Meets w p f ((flatSearchAttachmentsSpec w).withCost fun x _ =>
      180 * start x.2.2.1 x.2.2.2.1 + 200 * x.2.2.2.1 + 180) := by
  sep_enter ⟨labels, blocked, rows, count, cols⟩ with
    hcols hblocked hfit hrows hspace hw
  let initial := (List.replicate count cols, List.replicate count 0,
    List.replicate count 0, List.replicate count 0)
  have hil : initial.1.length = count := List.length_replicate
  have hih : initial.2.1.length = count := List.length_replicate
  have hilv : initial.2.2.1.length = count := List.length_replicate
  have hihv : initial.2.2.2.length = count := List.length_replicate
  let s := flatAllAttachmentsPrefix labels blocked rows initial count
  have hrep : FlatExtremaRep count cols (flatAllAttachmentTrace labels blocked rows count)
      s.1 s.2.1 s.2.2.1 s.2.2.2 :=
    flatAllAttachmentsPrefix_rep (flatExtremaRep_initial count cols hcols) hrows le_rfl
  have hlow : s.1.length = count := hrep.1
  have hhigh : s.2.1.length = s.1.length := hrep.2.1.trans hlow.symm
  have hword := flatExtremaRep_low_fit hrep hfit
  have hrows' : ∀ j < count, ∀ v ∈ rows j,
      v < labels.length ∧ labels.getD v 0 ≤ blocked.length := by
    simpa only [hblocked] using hrows
  sep_step from (List.replicate count 0, cols)
  simp only [List.length_replicate]
  sep_step from (labels, blocked, rows, count, initial.1, initial.2.1,
    initial.2.2.1, initial.2.2.2)
  sep_step from (s.1, s.2.1)
  sep_run

/-- One module initializes and searches all component attachment tables. -/
def flatAttachmentSearchMod : Module String :=
  ⟨[("flat_search_attachments", fun idx => flatSearchAttachments
      (idx "flat_attachment_fill") (idx "flat_all_attachments") (idx "flat_find_wide_component")),
    ("flat_attachment_fill", fun _ => fill),
    ("flat_find_wide_component", fun _ => flatFindWideComponent)] ++ flatAllAttachmentsMod.procs⟩

/-- The module implements the attachment search in every placing program. -/
theorem flatAttachmentSearchMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatAttachmentSearchMod.Placed p idx) :
    Meets w p (idx "flat_search_attachments")
      ((flatSearchAttachmentsSpec w).withCost fun x _ =>
        180 * start x.2.2.1 x.2.2.2.1 + 200 * x.2.2.2.1 + 180) := by
  have hscan : flatAllAttachmentsMod.Placed p idx := by
    intro n b hb
    exact hp n b (by
      change (n, b) ∈ _ ++ flatAllAttachmentsMod.procs
      exact List.mem_append_right _ hb)
  apply flatSearchAttachments_meets
  · exact hp.get (n := "flat_search_attachments")
      (b := fun idx => flatSearchAttachments (idx "flat_attachment_fill")
        (idx "flat_all_attachments") (idx "flat_find_wide_component"))
      (by first | mem_step | simp [flatAttachmentSearchMod])
  · exact fill_meets (hp.get (n := "flat_attachment_fill")
      (b := fun _ => fill) (by first | mem_step | simp [flatAttachmentSearchMod]))
  · exact flatAllAttachmentsMod_meets hscan
  · exact flatFindWideComponent_meets (hp.get (n := "flat_find_wide_component")
      (b := fun _ => flatFindWideComponent) (by first | mem_step | simp [flatAttachmentSearchMod]))

/-- The search module has no random instructions and has distinct names. -/
theorem flatAttachmentSearchMod_deterministic :
    flatAttachmentSearchMod.NoRand ∧ flatAttachmentSearchMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hmem | hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · simp [flatSearchAttachments, Stmt.NoRand]
      · simp [fill, forRange, forUp, Stmt.NoRand]
      · exact flatFindWideComponent_noRand
    · exact flatAllAttachmentsMod_deterministic.1 pair hmem idx
  · decide

end

end MinorDecomp.Wall
