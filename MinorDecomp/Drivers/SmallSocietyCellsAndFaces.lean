module

public import MinorDecomp.Drivers.SmallSocietyRenditionConditions
import WordRAM.Sep.Tactic

/-!
# Checking packed cells and the faces they mark

The packed-cell scan writes the flags of the cell faces. Prefix the
outer flag and check that every marked face is distinct.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

def renditionCellsAndFacesOK (G : Graph) (R : Rendition) (d : ℕ) : Prop :=
  packedCellsOK G R.map R.cells R.center d ∧
  ∀ (ho : R.outer < R.map.F) (hc : ∀ c ∈ R.cells, c.face < R.map.F),
    (R.markedFaces ho hc).Pairwise fun t s => ¬ R.map.SameFace s t

def renditionCellsAndFacesCost (G : Graph) (R : Rendition) (d : ℕ) : ℕ :=
  let n := (R.cells.flatMap Cell.encode).length
  let k := R.cells.length
  (packedCellBudget G R.map n d + 450) * k + 120 +
    (((95 * R.map.F + 170) * (k + 1) + 150) * (k + 1) + 60) + 170

/-- Test the cell conditions and check face separation once the flags are in range. -/
wram_def checkedRenditionCellsAndFaces (checkCells distinct : ℕ)
    (ea, m, cap, a, b, lab, F, cells, n, k, center, bound, outer, h, faceArr) {
  mem[faceArr] := outer
  localGood := checkCells(ea, m, cap, a, b, lab, F, cells, n, k, center, bound, h, faceArr + 1)
  if localGood == 0 { return 0 }
  separated := distinct(a, b, F, faceArr, k + 1)
  return separated
}

def checkedRenditionCellsAndFacesSpec (w : ℕ) : Spec (Graph × Rendition × ℕ × ℕ) where
  pre := fun (G, R, d, old) args =>
    ⨆ (ea : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (cells : ℕ) (h : ℕ) (faceArr : ℕ),
    let words := R.cells.flatMap Cell.encode
    let M := R.map
    ⌜args = [ea, G.m, G.n, a, b, lab, M.F, cells, words.length, R.cells.length,
        R.center, d, R.outer, h, faceArr] ∧
      ea + G.m + G.m < 2 ^ w ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ lab + M.F < 2 ^ w ∧
      cells + words.length < 2 ^ w ∧ faceArr + 1 + R.cells.length < 2 ^ w ∧
      h + words.length + cellDepthSpace G < 2 ^ w ∧
      G.n < 2 ^ w ∧ d + 1 < 2 ^ w ∧ words.length + words.length + 1 < 2 ^ w ∧ 3 < 2 ^ w ∧
      Function.Involutive M.t0 ∧ Function.Involutive M.t1 ∧ R.outer < M.F⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list cells words * Assn.block h (words.length + cellDepthSpace G) *
    (faceArr ↦ old) * Assn.block (faceArr + 1) R.cells.length * $ (renditionCellsAndFacesCost G R d : ℤ)
  post := fun (G, R, d, _) args r =>
    ⨆ (ea : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (cells : ℕ) (h : ℕ) (faceArr : ℕ),
    let words := R.cells.flatMap Cell.encode
    let M := R.map
    ⌜args = [ea, G.m, G.n, a, b, lab, M.F, cells, words.length, R.cells.length,
        R.center, d, R.outer, h, faceArr] ∧
      r ≤ 1 ∧ (r = 1 ↔ renditionCellsAndFacesOK G R d)⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list cells words * Assn.block h (words.length + cellDepthSpace G) *
    (faceArr ↦ R.outer) * Assn.block (faceArr + 1) R.cells.length

/-- The face array keeps the outside flag at index zero, followed by the cells in order. -/
theorem Rendition.markedFaces_words (R : Rendition) (ho : R.outer < R.map.F)
    (hc : ∀ c ∈ R.cells, c.face < R.map.F) :
    (R.markedFaces ho hc).map Fin.val = R.outer :: R.cells.map Cell.face := by
  simp only [Rendition.markedFaces, List.map_cons, List.map_ofFn, Function.comp_def]
  congr 1
  apply List.ext_getElem
  · simp
  · simp

/-- Both the local cell checks and global face separation are necessary and sufficient. -/
theorem checkedRenditionCellsAndFaces_meets {w : ℕ} {p : Program} {f checkCells distinct : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionCellsAndFaces checkCells distinct))
    (hCells : Meets w p checkCells (checkedPackedCellsSpec w))
    (hDistinct : Meets w p distinct (checkedDistinctFacesSpec w)) :
    Meets w p f (checkedRenditionCellsAndFacesSpec w) := by
  sep_enter ⟨G, R, d, old⟩ with he ha hb hl hcs hFaces hWork hG hd hsum hw ht0 ht1 ho
  simp only [renditionCellsAndFacesCost]
  sep_step
  sep_step from (G, R.map, R.cells, R.center, d)
  have hLocal : localGood = 1 ↔ packedCellsOK G R.map R.cells R.center d := by assumption
  have hBit : localGood ≤ 1 := by assumption
  sep_step
  · have hBad : (0 : ℕ) = 1 ↔ renditionCellsAndFacesOK G R d := by
      refine ⟨fun hh => by wr_omega, fun hh => ?_⟩
      have := hLocal.mpr hh.1
      wr_omega
    simp only [Nat.cast_add]
    sep_run
    simp only [hcond, Nat.zero_ne_one, ↓reduceIte]
    sep_entail
  · have hPacked : packedCellsOK G R.map R.cells R.center d := hLocal.mp (by wr_omega)
    have hOne : localGood = 1 := by wr_omega
    let hc := packedCellsOK_face_bounds hPacked
    let fs := R.markedFaces ho hc
    have hLen : fs.length = R.cells.length + 1 := by simp [fs, Rendition.markedFaces]
    have hList : (faceArr ↦ R.outer) * Assn.list (faceArr + 1) (R.cells.map Cell.face) =
        Assn.list faceArr (fs.map Fin.val) := by
      rw [R.markedFaces_words ho hc, Assn.list_cons]
    sep_step
    sep_apply (show (if localGood = 1 then Assn.list (faceArr + 1) (R.cells.map Cell.face)
      else Assn.block (faceArr + 1) R.cells.length) =
      Assn.list (faceArr + 1) (R.cells.map Cell.face) from ite_eq_left hOne)
    sep_apply hList
    sep_step from ⟨R.map.toMap, fs⟩
    have hSep : separated = 1 ↔ fs.Pairwise (fun t s => ¬ R.map.SameFace s t) := by assumption
    have hGood : separated = 1 ↔ renditionCellsAndFacesOK G R d := by
      refine ⟨fun h => ⟨hPacked, fun _ _ => hSep.mp h⟩, fun h => hSep.mpr (h.2 ho hc)⟩
    sep_apply hList.symm
    sep_apply Assn.list_le_block (a := faceArr + 1) (List.length_map _)
    simp only [hLen, Nat.cast_add]
    sep_run

end MinorDecomp
