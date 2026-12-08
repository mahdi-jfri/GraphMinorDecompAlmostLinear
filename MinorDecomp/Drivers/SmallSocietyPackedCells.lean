module

public import MinorDecomp.Drivers.SmallSocietyPackedCell
public import MinorDecomp.Drivers.SmallSocietyOwnershipScan
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Checking all packed cells of a rendition

Reuse the cell workspace and write each cell's face flag into a separate
array. The designated center can have more than three terminals.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- The budget of one cell, using the total candidate length for each of its fields. -/
def packedCellBudget (G : Graph) (M : NodeMap) (l d : ℕ) : ℕ :=
  let xs : List ℕ := List.replicate l 0
  packedCellCost G M ⟨xs, xs, xs, 0⟩ d

/-- Increasing any field length to the total record length only increases the budget. -/
theorem packedCellCost_le (G : Graph) (M : NodeMap) (C : Cell) (l d : ℕ)
    (hp : C.ports.length ≤ l) (hv : C.verts.length ≤ l) (he : C.edges.length ≤ l) :
    packedCellCost G M C d ≤ packedCellBudget G M l d := by
  simp only [packedCellBudget, packedCellCost, renditionCellCost, cellDepthCost, depthTestCost,
    DepthTestData.limit, cellCheckSociety, scanDepthRoundCost, decodedCrookedBudget,
    pathListRoundCost, segmentPairCost, List.length_replicate]
  gcongr

/-- The bit indicates that the non-vortex cell terminal limit applies at index `i`. -/
def nonCenterBit (i center : ℕ) : ℕ := if i = center then 0 else 1

wram_def nonCenterCell (i, center) {
  if i == center { return 0 } else { return 1 }
}

def nonCenterCellSpec : Spec (ℕ × ℕ) where
  pre := fun (i, center) args => ⌜args = [i, center]⌝ * $ 15
  post := fun (i, center) args r => ⌜args = [i, center] ∧ r = nonCenterBit i center⌝

theorem nonCenterCell_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some nonCenterCell) : Meets w p f nonCenterCellSpec := by
  sep_enter ⟨i, center⟩
  sep_run <;> simp [nonCenterBit, hcond]

/-- Scan a complete cell list and write its face array when every cell passes. -/
wram_def checkedPackedCells (mode cellOK cellEnd : ℕ)
    (ea, m, cap, a, b, lab, F, cells, n, k, center, bound, h, faces) {
  cursor := 0
  if center < k { skip } else { return 0 }
  for i in 0 .. k {
    ordinary := mode(i, center)
    good := cellOK(ea, m, cap, a, b, lab, F, cells + cursor, bound, ordinary, h, faces + i)
    if good == 0 { return 0 }
    cursor := cellEnd(cells, n, cursor)
  }
  return 1
}

/-- Each cell passes its own checks, and the center is a listed cell. -/
def packedCellsOK (G : Graph) (M : NodeMap) (cs : List Cell) (center d : ℕ) : Prop :=
  center < cs.length ∧ ∀ (i : ℕ) (hi : i < cs.length),
    packedCellOK G M cs[i] d (nonCenterBit i center)

def checkedPackedCellsSpec (w : ℕ) : Spec (Graph × NodeMap × List Cell × ℕ × ℕ) where
  pre := fun (G, M, cs, center, d) args =>
    ⨆ (ea : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (cells : ℕ) (h : ℕ) (faces : ℕ),
    let words := cs.flatMap Cell.encode
    ⌜args = [ea, G.m, G.n, a, b, lab, M.F, cells, words.length, cs.length, center, d, h, faces] ∧
      ea + G.m + G.m < 2 ^ w ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ lab + M.F < 2 ^ w ∧
      cells + words.length < 2 ^ w ∧ faces + cs.length < 2 ^ w ∧
      h + words.length + cellDepthSpace G < 2 ^ w ∧
      G.n < 2 ^ w ∧ d + 1 < 2 ^ w ∧ words.length + words.length + 1 < 2 ^ w ∧ 3 < 2 ^ w ∧
      Function.Involutive M.t0 ∧ Function.Involutive M.t1⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list cells words * Assn.block h (words.length + cellDepthSpace G) * Assn.block faces cs.length *
    $ (((packedCellBudget G M words.length d + 450) * cs.length + 120 : ℕ) : ℤ)
  post := fun (G, M, cs, center, d) args r =>
    ⨆ (ea : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (cells : ℕ) (h : ℕ) (faces : ℕ),
    let words := cs.flatMap Cell.encode
    ⌜args = [ea, G.m, G.n, a, b, lab, M.F, cells, words.length, cs.length, center, d, h, faces] ∧
      r ≤ 1 ∧ (r = 1 ↔ packedCellsOK G M cs center d)⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list cells words * Assn.block h (words.length + cellDepthSpace G) *
    if r = 1 then Assn.list faces (cs.map Cell.face) else Assn.block faces cs.length

private theorem packedCells_work_split (h l depth n : ℕ) (hn : n ≤ l) :
    Assn.block h (l + depth) =
      Assn.block h n * Assn.block (h + n) depth * Assn.block (h + n + depth) (l - n) := by
  rw [show l + depth = n + depth + (l - n) by wr_omega, Assn.block_add h (n + depth), Assn.block_add h n]
  rw [Nat.add_assoc h n depth]

private theorem packedCells_face_slot (f i : ℕ) (xs ys : List ℕ) (hx : i ≤ xs.length) (v : ℕ) :
    Assn.list f (xs.take i ++ v :: ys) =
      Assn.list f (xs.take i) * ((f + i) ↦ v) * Assn.list (f + i + 1) ys := by
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hx, Assn.list_cons]
  ac_rfl

private theorem packedCells_credit_step (budget cost i k : ℕ) (hcost : cost ≤ budget) (hi : i < k) :
    (0 : ℤ) ≤ (budget + 425 : ℤ) * ((k : ℤ) - i) + 5 - cost - 250 ∧
    (budget + 425 : ℤ) * ((k : ℤ) - (i + 1)) + 5 ≤
      (budget + 425 : ℤ) * ((k : ℤ) - i) + 5 - cost - 300 := by
  have h : (cost : ℤ) ≤ budget := by exact_mod_cast hcost
  have hi' : (1 : ℤ) ≤ (k : ℤ) - i := by wr_omega
  have hc := mul_le_mul_of_nonneg_left hi' (show (0 : ℤ) ≤ budget + 425 by positivity)
  constructor <;> wr_nlinarith only [h, hc]

private theorem packedCells_credit_entry (budget k : ℕ) :
    (0 : ℤ) ≤ ↑((budget + 450) * k + 120) - 9 - ↑((k - 0) * 9 + 8) -
      ((↑budget + 425) * ((k : ℤ) - ↑(0 : ℕ)) + 5) := by
  simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, sub_zero]
  wr_nlinarith only [show (0 : ℤ) ≤ k by positivity]

/-- The cursor and the face prefix advance together after each successful cell check. -/
theorem checkedPackedCells_meets {w : ℕ} {p : Program} {f mode cellOK cellEnd : ℕ}
    (hp : p.procs[f]? = some (checkedPackedCells mode cellOK cellEnd))
    (hMode : Meets w p mode nonCenterCellSpec)
    (hCell : Meets w p cellOK (checkedPackedCellSpec w))
    (hEnd : Meets w p cellEnd (checkedCellEndSpec w)) :
    Meets w p f (checkedPackedCellsSpec w) := by
  sep_enter ⟨G, M, cs, center, d⟩ with hEa hA hB hLab hCells hFaces hWork hCap hDepth hSum hw hInvA hInvB
  let words := cs.flatMap Cell.encode
  change cells + words.length < 2 ^ w at hCells
  change h + words.length + cellDepthSpace G < 2 ^ w at hWork
  change words.length + words.length + 1 < 2 ^ w at hSum
  let pref (i : ℕ) := (cs.take i).flatMap Cell.encode
  let fs := cs.map Cell.face
  let budget := packedCellBudget G M words.length d
  have hfs : fs.length = cs.length := List.length_map _
  sep_step
  sep_step
  · sep_step
    sep_apply (show Assn.block faces cs.length = ⨆ ys : List ℕ,
      ⌜ys.length = cs.length⌝ * Assn.list faces ys from rfl)
    have hy : ys.length = cs.length := by assumption
    sep_for (fun i (r : ℕ × ℕ) =>
      ⟨[ea, G.m, G.n, a, b, lab, M.F, cells, words.length, cs.length, center, d, h, faces,
        (pref i).length, i, r.1, r.2],
        i ≤ cs.length ∧ (∀ j (hj : j < i) (hc : j < cs.length),
          packedCellOK G M cs[j] d (nonCenterBit j center)),
        (budget + 425) * (cs.length - i) + 5,
        [Assn.list ea (edgeCells G.edges), Assn.list a (List.ofFn fun t => (M.t0 t).val),
          Assn.list b (List.ofFn fun t => (M.t1 t).val),
          Assn.list lab (List.ofFn fun t => labCode (M.lab t)), Assn.list cells words,
          Assn.block h (words.length + cellDepthSpace G),
          Assn.list faces (fs.take i ++ ys.drop i)]⟩) with ⟨oldOrd, oldGood⟩
    · let C := cs[i]
      let suf := (cs.drop (i + 1)).flatMap Cell.encode
      have hwrd : words = pref i ++ C.encode ++ suf := cells_encoding_split hhi
      have hlen := congrArg List.length hwrd
      simp only [List.length_append] at hlen
      have hClen := cell_encode_length C
      have hFitCell : cells + (pref i).length + C.encode.length < 2 ^ w := by wr_omega
      have hFitWork : h + C.ports.length + cellDepthSpace G < 2 ^ w := by wr_omega
      have hFitSum : C.ports.length + C.ports.length + 1 < 2 ^ w := by wr_omega
      have hScratch := packedCells_work_split h words.length (cellDepthSpace G) C.ports.length (by wr_omega)
      have hCellCost := packedCellCost_le G M C words.length d (by wr_omega) (by wr_omega) (by wr_omega)
      have hcred := packedCells_credit_step budget (packedCellCost G M C d) i cs.length hCellCost hhi
      have hSplit : Assn.list cells words =
          Assn.list cells (pref i) * Assn.list (cells + (pref i).length) C.encode *
            Assn.list (cells + ((pref i).length + C.encode.length)) suf := by
        conv_lhs => rw [hwrd, Assn.list_append, Assn.list_append, List.length_append]
      have hiy : i < ys.length := by wr_omega
      have hif : i < fs.length := by wr_omega
      have hOld : ys.drop i = ys[i] :: ys.drop (i + 1) := List.drop_eq_getElem_cons hiy
      have hInc : fs.take (i + 1) = fs.take i ++ [C.face] := by
        rw [List.take_succ_eq_append_getElem hif]
        have hw : fs[i] = C.face := by simp [fs, C]
        rw [hw]
      have hArray : (fs.take (i + 1) ++ ys.drop (i + 1)).length = cs.length := by
        rw [List.length_append, List.length_take, List.length_drop, hy, hfs, Nat.min_eq_left (by wr_omega)]
        wr_omega
      have hOrdbit : nonCenterBit i center ≤ 1 := by simp [nonCenterBit]; split <;> wr_omega
      have hPrefix : pref (i + 1) = pref i ++ C.encode := by
        change (cs.take (i + 1)).flatMap Cell.encode = (cs.take i).flatMap Cell.encode ++ cs[i].encode
        rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append]
        simp
      have hExact : words.drop (pref i).length = C.encode ++ suf := by
        rw [hwrd, List.append_assoc]
        simp
      have hEndOffset : checkedCellEndOffset words (pref i).length = (pref (i + 1)).length :=
        (checkedCellEndOffset_eq_iff (by rw [hPrefix, List.length_append, cell_encode_length]; wr_omega)).mpr
          ⟨C, suf, hExact, by rw [hPrefix, List.length_append]⟩
      sep_step from (i, center)
      sep_apply hSplit
      sep_apply hScratch
      sep_apply congrArg (fun zs => Assn.list faces (fs.take i ++ zs)) hOld
      sep_apply packedCells_face_slot faces i fs (ys.drop (i + 1)) (Nat.le_of_lt hif) ys[i]
      sep_step from (G, M, C, d, nonCenterBit i center, ys[i])
      have hBit : good ≤ 1 := by assumption
      have hGood : good = 1 ↔ packedCellOK G M C d (nonCenterBit i center) := by assumption
      sep_apply hSplit.symm
      sep_apply hScratch.symm
      sep_apply (packedCells_face_slot faces i fs (ys.drop (i + 1)) (Nat.le_of_lt hif) C.face).symm
      have heq : fs.take i ++ C.face :: ys.drop (i + 1) = fs.take (i + 1) ++ ys.drop (i + 1) := by
        rw [hInc, List.append_assoc]
        rfl
      sep_apply congrArg (Assn.list faces) heq
      sep_step
      · sep_apply Assn.list_le_block (a := faces) hArray
        have hBad : (0 : ℕ) = 1 ↔ packedCellsOK G M cs center d := by
          refine ⟨fun he => by wr_omega, fun hh => ?_⟩
          have := hGood.mpr (hh.2 i hhi)
          wr_omega
        simp only [Nat.cast_add]
        sep_run
        simp only [Nat.zero_ne_one, ↓reduceIte]
        sep_entail
      · sep_step
        have hpref : ∀ j (hj : j < i + 1) (hc : j < cs.length),
            packedCellOK G M cs[j] d (nonCenterBit j center) := by
          intro j hj hc
          rcases Nat.lt_or_eq_of_le (show j ≤ i by wr_omega) with hj' | rfl
          · exact hinv_1 j hj' hc
          · exact hGood.mp (by wr_omega)
        sep_step from (words, (pref i).length)
    · have hFaceWords : fs.take cs.length ++ ys.drop cs.length = fs :=
        WordRAM.Std.take_append_drop_eq (by wr_omega) (by wr_omega)
      sep_apply congrArg (Assn.list faces) hFaceWords
      have hPass : (1 : ℕ) = 1 ↔ packedCellsOK G M cs center d :=
        ⟨fun _ => ⟨hcond, fun j hj => hinv_1 j hj hj⟩, fun _ => rfl⟩
      sep_run
      simp only [↓reduceIte]
      sep_entail
    · exact packedCells_credit_entry budget cs.length
  · have hBad : (0 : ℕ) = 1 ↔ packedCellsOK G M cs center d := by
      refine ⟨fun h => by wr_omega, fun h => ?_⟩
      have := h.1
      wr_omega
    simp only [Nat.cast_add]
    sep_run
    simp only [Nat.zero_ne_one, ↓reduceIte]
    sep_entail

end MinorDecomp
