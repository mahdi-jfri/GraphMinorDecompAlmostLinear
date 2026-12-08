module

public import MinorDecomp.Nest.BandAlgoRectProcs
public import MinorDecomp.Wall.Lemma131MapTables
public import MinorDecomp.Surface.CylEncode
import MinorDecomp.Wram.FastArithHook

/-!
# The cylinder words of Lemma 13.1: the spec and the fixed traced map

The program of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), must write the working cylinder as words, `encodeCylinder T hR (fun _ => false) hN P`
(`Surface/CylEncode.lean`), for the society `S`, its cylindrical rendition `R`, the `σ` cycles `C`
and the `σ` radial paths `P` that stage 4C leaves in memory. These words name a traced map `T`: its
map, its shrunk faces, its chords and the masks of the cycles. So the program fixes `T`.

This file fixes the format of that piece of the program (`l131CylSpec`), and the closed forms of
the traced map it writes. The map is the refinement `refineOrdCellsDet` of the refinement step of
the program of Lemma 10.7 (`Nest/BandAlgoRectRefineMath.lean`), which adds `0`, `1` or `3` edges in
each non-vortex cell, in the order of the cells.

* `L131CylInput`, `l131CylSpec`: the input in memory, and the output
  `encodeCylinder T hR (fun _ => false) (hN T) P` for one traced map `T`.
* `l131PinMap`, `l131PinBase`, `l131PinShrunk`, `l131PinChord`: the refined map, the first new flag
  of each cell, the shrunk faces and the chords, in closed form.
* `L131Pinned T`: the traced map `T` has these closed forms.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## The fixed traced map -/

/-- The refined map: every non-vortex cell of `R` gets its chords (`refineOrdCellsDet`). -/
def l131PinMap (R : Rendition) : NodeMap :=
  refineOrdCellsDet R.map R.cells R.center

/-- The number of flags before cell `i` is refined. The new flags of cell `i` start here. -/
def l131PinBase (R : Rendition) (i : ℕ) : ℕ :=
  (refineOrdPrefix R.map R.cells R.center i).F

/-- The shrunk face of cell `i` for the side `b`: the face of the centre cell; for 2 terminals the
first new flag (`b = false`) or the third (`b = true`); for 3 terminals the third new flag (the
middle triangle); and the face of the cell otherwise. -/
def l131PinShrunk (R : Rendition) (b : Bool) (i : ℕ) : ℕ :=
  if hi : i < R.cells.length then
    if i = R.center then (R.cells[i]'hi).face
    else if (R.cells[i]'hi).ports.length = 2 then l131PinBase R i + (if b then 2 else 0)
    else if (R.cells[i]'hi).ports.length = 3 then l131PinBase R i + 2
    else (R.cells[i]'hi).face
  else 0

/-- The chord from terminal `a` to terminal `b` of cell `i`, in the closed form of the refinement
(`diskRefineChord`): both refinements add the same edges in the same order. -/
def l131PinChord (R : Rendition) (i a b : ℕ) : ℕ :=
  diskRefineChord (l131PinMap R) R.cells (l131PinBase R) i a b

/-- The traced map `T` has the closed forms: its map is `l131PinMap R`, its outer and centre flags
are the outer face and the face of the centre cell, and its shrunk faces (for both sides) and
its chords (for every pair of terminals, also `a = b`) are `l131PinShrunk` and `l131PinChord`. -/
def L131Pinned {S : Society} {R : Rendition} (T : TracedMap S R) : Prop :=
  T.map = l131PinMap R ∧ T.outerFlag.1 = R.outer ∧
  (∀ h : R.center < R.cells.length, T.centerFlag.1 = (R.cells[R.center]'h).face) ∧
  (∀ (b : Bool) (i : Fin R.cells.length),
    (T.shrunkFace (fun _ => b) i).1 = l131PinShrunk R b i.1) ∧
  ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
    a ∈ R.cells[i].ports → b ∈ R.cells[i].ports →
      ((T.cellData i hi).chord a b).1 = l131PinChord R i.1 a b

/-! ## The spec of the cylinder words -/

/-- The input of the cylinder words: the society `S` and its cylindrical rendition `R`, the `σ`
cycles `C`, which are a nest for every traced map (`hN`, the post of stage 4C), the `σ` radial paths
`P`, the pointers of the words of `S`, `R`, `C` and `P`, and the free memory `rem` left to the
caller. -/
structure L131CylInput where
  /-- The society. -/
  S : Society
  /-- The rendition. -/
  R : Rendition
  /-- `R` is a rendition of `S`. -/
  hR : R.IsRendition S
  /-- `R` is cylindrical. -/
  hCyl : R.IsCylindrical
  /-- The number of cycles and of radial paths. -/
  σ : ℕ
  /-- The cycles. -/
  C : Fin σ → Cycle
  /-- The radial paths. -/
  P : Fin σ → Path
  /-- The cycles are a nest for every traced map. -/
  hN : ∀ T : TracedMap S R, T.IsNest hR C
  /-- The words `S.encode`. -/
  pS : ℕ
  /-- The words `R.encode`. -/
  pR : ℕ
  /-- The words `encodeCycles (List.ofFn C)`. -/
  pC : ℕ
  /-- The words `Transaction.encode ⟨List.ofFn P⟩`. -/
  pP : ℕ
  /-- The free memory left to the caller. -/
  rem : ℕ

/-- The length of the input words. -/
def l131CylLen (x : L131CylInput) : ℕ :=
  x.S.encode.length + x.R.encode.length + (encodeCycles (List.ofFn x.C)).length +
    (Transaction.encode ⟨List.ofFn x.P⟩).length

/-- The memory of the cylinder words. -/
def l131CylSpace (x : L131CylInput) : ℕ :=
  200 * (x.σ + 1) * (l131CylLen x + 1)

/-- The time of the cylinder words. -/
def l131CylCost (x : L131CylInput) : ℕ :=
  100000 * (x.σ + 1) * (l131CylLen x + 1)

/-- Word-RAM specification of the cylinder words of Lemma 13.1.

* **Arguments:** `[pS, pR, pC, pP, σ, hp]`.
* **Precondition:** the words of `S`, `R`, the cycles and the radial paths, and
  `l131CylSpace x + rem` free words at `hp`.
* **Postcondition:** the program returns `v = hp + out.length`, where `out` is
  `encodeCylinder T hR (fun _ => false) (hN T) P` for a traced map `T` of `S` and `R`. -/
def l131CylSpec (w : ℕ) : Spec L131CylInput where
  pre := fun x args => ⨆ hp : ℕ,
    ⌜args = [x.pS, x.pR, x.pC, x.pP, x.σ, hp] ∧
      x.pS + x.S.encode.length < 2 ^ w ∧ x.pR + x.R.encode.length < 2 ^ w ∧
      x.pC + (encodeCycles (List.ofFn x.C)).length < 2 ^ w ∧
      x.pP + (Transaction.encode ⟨List.ofFn x.P⟩).length < 2 ^ w ∧
      hp + l131CylSpace x + x.rem < 2 ^ w⌝ *
    Assn.list x.pS x.S.encode * Assn.list x.pR x.R.encode *
    Assn.list x.pC (encodeCycles (List.ofFn x.C)) *
    Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
    Assn.free hp (l131CylSpace x + x.rem) * $ (l131CylCost x : ℤ)
  post := fun x args v => ⨆ (hp : ℕ) (out : List ℕ),
    ⌜args = [x.pS, x.pR, x.pC, x.pP, x.σ, hp] ∧ v = hp + out.length ∧
      out.length ≤ l131CylSpace x ∧
      ∃ T : TracedMap x.S x.R, out = encodeCylinder T x.hR (fun _ => false) (x.hN T) x.P⌝ *
    Assn.list x.pS x.S.encode * Assn.list x.pR x.R.encode *
    Assn.list x.pC (encodeCycles (List.ofFn x.C)) *
    Assn.list x.pP (Transaction.encode ⟨List.ofFn x.P⟩) *
    Assn.list hp out * Assn.free v x.rem

end

end MinorDecomp.Wall
