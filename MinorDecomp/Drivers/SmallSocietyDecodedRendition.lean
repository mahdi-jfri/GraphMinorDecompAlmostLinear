module

public import MinorDecomp.Drivers.SmallSocietyCellsAndFaces
public import MinorDecomp.Drivers.SmallSocietyOuterFace
import WordRAM.Sep.Tactic

/-!
# Checking a rendition after validating the map

Read the decoded arrays for the sphere map, outer flag and cell records.
Check the society order, the cells and their faces, and ownership of
vertices and edges.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

def decodedRenditionCost (S : Society) (R : Rendition) (d : ℕ) : ℕ :=
  outerFaceCost R.map S.sites + renditionCellsAndFacesCost S.graph R d +
    ((renditionOwnerCost R.map R.cells + 50) * S.graph.n + 65) +
    ((renditionOwnerCost R.map R.cells + 50) * S.graph.m + 65) + 400

/-- Decide the rendition and depth conditions using the checked node map. -/
wram_def checkedDecodedRendition (checkOuter checkCells owners : ℕ)
    (ea, m, cap, sites, ns, a, b, lab, F, outer, cells, n, k, center, bound, h, siteScratch, faces) {
  outerGood := checkOuter(a, b, lab, F, sites, ns, outer, siteScratch)
  if outerGood == 0 { return 0 }
  cellsGood := checkCells(ea, m, cap, a, b, lab, F, cells, n, k, center, bound, outer, h, faces)
  if cellsGood == 0 { return 0 }
  vGood := owners(lab, F, cells, n, k, cap, 0)
  eGood := owners(lab, F, cells, n, k, m, 1)
  return vGood * eGood
}

def checkedDecodedRenditionSpec (w : ℕ) : Spec (Society × Rendition × ℕ) where
  pre := fun (S, R, d) args =>
    ⨆ (ea : ℕ) (sites : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (cells : ℕ)
    (h : ℕ) (siteScratch : ℕ) (faces : ℕ),
    let words := R.cells.flatMap Cell.encode
    let M := R.map
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, a, b, lab, M.F, R.outer, cells, words.length,
        R.cells.length, R.center, d, h, siteScratch, faces] ∧
      ea + S.graph.m + S.graph.m < 2 ^ w ∧ sites + S.sites.length < 2 ^ w ∧
      a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ lab + M.F < 2 ^ w ∧
      cells + words.length < 2 ^ w ∧ faces + 1 + R.cells.length < 2 ^ w ∧
      h + words.length + cellDepthSpace S.graph < 2 ^ w ∧ siteScratch + S.sites.length < 2 ^ w ∧
      S.graph.n < 2 ^ w ∧ d + 1 < 2 ^ w ∧ words.length + words.length + 1 < 2 ^ w ∧ 3 < 2 ^ w ∧
      S.IsValid ∧ M.IsValid ∧ M.eulerChar = 2 ∧ (∀ v, M.IsNode v → v < S.graph.n)⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list cells words *
    Assn.block h (words.length + cellDepthSpace S.graph) * Assn.block siteScratch S.sites.length *
    Assn.block faces (1 + R.cells.length) * $ (decodedRenditionCost S R d : ℤ)
  post := fun (S, R, d) args r =>
    ⨆ (ea : ℕ) (sites : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (cells : ℕ)
    (h : ℕ) (siteScratch : ℕ) (faces : ℕ),
    let words := R.cells.flatMap Cell.encode
    let M := R.map
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, a, b, lab, M.F, R.outer, cells, words.length,
        R.cells.length, R.center, d, h, siteScratch, faces] ∧
      r ≤ 1 ∧ (r = 1 ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d)⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list cells words *
    Assn.block h (words.length + cellDepthSpace S.graph) * Assn.block siteScratch S.sites.length *
    Assn.block faces (1 + R.cells.length)

private theorem block_head_le (a n x : ℕ) :
    (a ↦ x) * Assn.block (a + 1) n ≤ Assn.block a (1 + n) :=
  (le_iSup (fun x => (a ↦ x) * Assn.block (a + 1) n) x).trans
    (by rw [Nat.add_comm 1 n, Assn.block_succ])

private theorem two_bits_correct {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) :
    u * v = 1 ↔ u = 1 ∧ v = 1 := by
  have hu' : u = 0 ∨ u = 1 := by wr_omega
  have hv' : v = 0 ∨ v = 1 := by wr_omega
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> decide

/-- The composed Boolean answer agrees with all three rendition predicates. -/
theorem checkedDecodedRendition_meets {w : ℕ} {p : Program} {f checkOuter checkCells owners : ℕ}
    (hp : p.procs[f]? = some (checkedDecodedRendition checkOuter checkCells owners))
    (hOuter : Meets w p checkOuter (checkedOuterFaceSpec w))
    (hCells : Meets w p checkCells (checkedRenditionCellsAndFacesSpec w))
    (hOwners : Meets w p owners (checkedRenditionOwnersSpec w)) :
    Meets w p f (checkedDecodedRenditionSpec w) := by
  sep_enter ⟨S, R, d⟩ with he hs ha hb hl hc hf hh hsites hcap hd hsum hw hS hM hEuler hLabels
  have ht0 : Function.Involutive R.map.t0 := fun t => (hM.1.2.1 t).1
  have ht1 : Function.Involutive R.map.t1 := fun t => (hM.1.2.1 t).2.1
  have hrange : ∀ v ∈ S.sites, v + 1 < 2 ^ w := fun v hv =>
    lt_of_le_of_lt (Nat.succ_le_of_lt (hS.2.2 v hv)) hcap
  have hEq := decodedRenditionOK_iff (S := S) (R := R) (d := d) hM hEuler hLabels
  simp only [decodedRenditionCost]
  sep_step from (R.map, S.sites, R.outer)
  have hOut : outerGood = 1 ↔ ∃ ho : R.outer < R.map.F,
      R.map.AppearsAround ⟨R.outer, ho⟩ S.sites := by assumption
  have hOutBit : outerGood ≤ 1 := by assumption
  sep_step
  · have hbad : (0 : ℕ) = 1 ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d := by
      refine ⟨fun h => by wr_omega, fun h => ?_⟩
      have := hOut.mpr (hEq.mpr h).1
      wr_omega
    simp only [Nat.cast_add]
    sep_run
  · obtain ⟨ho, hoOrder⟩ := hOut.mp (by wr_omega)
    sep_step
    sep_apply (show Assn.block faces (1 + R.cells.length) =
      ⨆ x, (faces ↦ x) * Assn.block (faces + 1) R.cells.length by
        rw [Nat.add_comm, Assn.block_succ])
    sep_step from (S.graph, R, d, x)
    have hCell : cellsGood = 1 ↔ renditionCellsAndFacesOK S.graph R d := by assumption
    have hCellBit : cellsGood ≤ 1 := by assumption
    sep_apply block_head_le faces R.cells.length R.outer
    sep_step
    · have hbad : (0 : ℕ) = 1 ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d := by
        refine ⟨fun h => by wr_omega, fun h => ?_⟩
        have hh := hEq.mpr h
        have := hCell.mpr ⟨hh.2.1, hh.2.2.1⟩
        wr_omega
      simp only [Nat.cast_add]
      sep_run
    · have hCF := hCell.mp (by wr_omega)
      sep_step
      sep_step from (R.map, R.cells, S.graph.n, (0 : ℕ))
      sep_step from (R.map, R.cells, S.graph.m, (1 : ℕ))
      have hv : vGood = 1 ↔ ∀ v < S.graph.n, renditionOwnerOK R.map R.cells v 0 := by assumption
      have hed : eGood = 1 ↔ ∀ e < S.graph.m, renditionOwnerOK R.map R.cells e 1 := by assumption
      have hvb : vGood ≤ 1 := by assumption
      have heb : eGood ≤ 1 := by assumption
      have hm : vGood * eGood ≤ 1 := Nat.mul_le_mul hvb heb
      have hGood : vGood * eGood = 1 ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d := by
        rw [two_bits_correct hvb heb, hv, hed, ← hEq]
        exact ⟨fun h => ⟨⟨ho, hoOrder⟩, hCF.1, hCF.2, h.1, h.2⟩, fun h => h.2.2.2⟩
      simp only [Nat.cast_add]
      sep_run

end MinorDecomp
