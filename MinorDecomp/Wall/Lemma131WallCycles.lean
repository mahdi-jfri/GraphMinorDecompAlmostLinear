module

public import MinorDecomp.Wall.Lemma131WallRead
import MinorDecomp.Wram.FastArithHook

/-!
# Wall Layer-Cycle Extraction Procedures for Lemma 13.1

This file builds verified Word-RAM procedures on top of `Lemma131WallRead` to emit concentric layer
coordinates `elemWallLayerCoords h ℓ` and trace concentric layer cycles `B.layerCycle ℓ` of an
interior subwall `B` of `W₀`, for **Lemma 13.1** (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

* `emitLayerRunH`: emits one horizontal run (`top` or `bottom`) of `elemWallLayerCoords h ℓ`.
* `emitLayerRunV`: emits one vertical zigzag run (`right` or `left`) of `elemWallLayerCoords h ℓ`.
* `emitLayerCoords`: composes four calls to `emitLayerRunH` / `emitLayerRunV` to write
  `(elemWallLayerCoords h ℓ).map Prod.fst` and `.map Prod.snd` into `(dstR, dstC)` in `O(h)` time.
* `traceWallCoordCycle`: walks any valid cyclic list of wall grid coordinates `(cR, cC)` of length
  `L` inside interior subwall `(rInt, jInt)` of `W₀`, calling `appendHorizEdge` / `appendVertEdge`
  to emit the oriented vertex list and `eMap`-remapped edge list of the cycle in `O(|C| + L)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp.Wall

/-! ## 1. `emitLayerRunH`, `emitLayerRunV`, and `emitLayerCoords` -/

/-- Exact length of `elemWallLayerCoords h ℓ` for `2 * ℓ + 2 < h`. -/
lemma elemWallLayerCoords_length {h ℓ : ℕ} (hl : 2 * ℓ + 2 < h) :
    (elemWallLayerCoords h ℓ).length = 8 * (h - 1 - 2 * ℓ) - 2 := by
  unfold elemWallLayerCoords
  dsimp only
  simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap]
  have hlenR : (List.map (fun k =>
      (if (ℓ + 1 + k) % 2 = ℓ % 2 then [(ℓ + 1 + k, 2 * (h - 1 - ℓ) + (1 - ℓ % 2)),
        (ℓ + 1 + k, 2 * (h - 1 - ℓ) + ℓ % 2)]
       else [(ℓ + 1 + k, 2 * (h - 1 - ℓ) + ℓ % 2),
        (ℓ + 1 + k, 2 * (h - 1 - ℓ) + (1 - ℓ % 2))]).length)
      (List.range (h - 1 - ℓ - ℓ - 1))).sum = 2 * (h - 1 - ℓ - ℓ - 1) := by
    have hconst : ∀ k, (if (ℓ + 1 + k) % 2 = ℓ % 2 then
        [(ℓ + 1 + k, 2 * (h - 1 - ℓ) + (1 - ℓ % 2)), (ℓ + 1 + k, 2 * (h - 1 - ℓ) + ℓ % 2)]
        else [(ℓ + 1 + k, 2 * (h - 1 - ℓ) + ℓ % 2),
          (ℓ + 1 + k, 2 * (h - 1 - ℓ) + (1 - ℓ % 2))]).length = 2 := by
      intro k; split_ifs <;> rfl
    simp [hconst]; ring
  have hlenL : (List.map (fun k =>
      (if (h - 1 - ℓ - 1 - k) % 2 = ℓ % 2 then [(h - 1 - ℓ - 1 - k, 2 * ℓ + ℓ % 2),
        (h - 1 - ℓ - 1 - k, 2 * ℓ + (1 - ℓ % 2))]
       else [(h - 1 - ℓ - 1 - k, 2 * ℓ + (1 - ℓ % 2)),
        (h - 1 - ℓ - 1 - k, 2 * ℓ + ℓ % 2)]).length)
      (List.range (h - 1 - ℓ - ℓ - 1))).sum = 2 * (h - 1 - ℓ - ℓ - 1) := by
    have hconst : ∀ k, (if (h - 1 - ℓ - 1 - k) % 2 = ℓ % 2 then
        [(h - 1 - ℓ - 1 - k, 2 * ℓ + ℓ % 2), (h - 1 - ℓ - 1 - k, 2 * ℓ + (1 - ℓ % 2))]
        else [(h - 1 - ℓ - 1 - k, 2 * ℓ + (1 - ℓ % 2)),
          (h - 1 - ℓ - 1 - k, 2 * ℓ + ℓ % 2)]).length = 2 := by
      intro k; split_ifs <;> rfl
    simp [hconst]; ring
  rw [hlenR, hlenL]; wr_omega

lemma list_set_prefix_step {D pref : List ℕ} {v : ℕ}
    (hlen : pref.length < D.length) :
    (pref ++ D.drop pref.length).set pref.length v =
      (pref ++ [v]) ++ D.drop (pref.length + 1) := by
  have hdrop : D.drop pref.length = D[pref.length]'hlen :: D.drop (pref.length + 1) := by
    rw [List.drop_eq_getElem_cons hlen]
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self, hdrop, List.set_cons_zero]
  simp [List.append_assoc]

lemma append_seg_prefix {D pref seg : List ℕ}
    (hlen : pref.length + seg.length ≤ D.length) :
    (pref ++ D.drop pref.length).take pref.length ++ seg ++
      (pref ++ D.drop pref.length).drop (pref.length + seg.length) =
      (pref ++ seg) ++ D.drop (pref.length + seg.length) := by
  have hnil : pref.drop (pref.length + seg.length) = [] :=
    List.drop_eq_nil_of_le (by wr_omega)
  rw [List.take_left' rfl, List.drop_append, hnil, List.nil_append,
      Nat.add_sub_cancel_left, List.drop_drop, List.append_assoc]

/-- Pure horizontal run of `count` row/col coordinates `(row, startCol ± k)`. -/
def layerRunHCoords (row startCol dir count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map fun k => (row, if dir = 1 then startCol + k else startCol - k)

/-- Pure vertical zigzag run of `2 * count` row/col coordinates. -/
def layerRunVCoords (startRow dir colEq colNe par count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).flatMap fun k =>
    let i := if dir = 1 then startRow + k else startRow - k
    if i % 2 = par then [(i, colEq), (i, colNe)] else [(i, colNe), (i, colEq)]

lemma layerRunHCoords_length (row startCol dir count : ℕ) :
    (layerRunHCoords row startCol dir count).length = count := by
  simp [layerRunHCoords]

lemma layerRunVCoords_length (startRow dir colEq colNe par count : ℕ) :
    (layerRunVCoords startRow dir colEq colNe par count).length = 2 * count := by
  induction count with
  | zero => simp [layerRunVCoords]
  | succ k ih =>
    unfold layerRunVCoords at ih ⊢
    simp only [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
    rw [ih]; split_ifs <;> simp <;> wr_omega

lemma elemWallLayerCoords_eq_runs {h ℓ : ℕ} :
    let b := h - 1 - ℓ
    let p := ℓ % 2
    let q := 1 - p
    let nTB := 2 * b - 2 * ℓ + 1
    let nRL := b - ℓ - 1
    elemWallLayerCoords h ℓ =
      layerRunHCoords ℓ (2 * ℓ + p) 1 nTB ++
      layerRunVCoords (ℓ + 1) 1 (2 * b + q) (2 * b + p) p nRL ++
      layerRunHCoords b (2 * b + q) 0 nTB ++
      layerRunVCoords (b - 1) 0 (2 * ℓ + p) (2 * ℓ + q) p nRL := by
  unfold elemWallLayerCoords layerRunHCoords layerRunVCoords
  simp only [↓reduceIte, Nat.zero_ne_one]

/-- Word-RAM procedure `emitLayerRunH`: writes `layerRunHCoords row startCol dir count` into
`(dstR, dstC)` at offset `pos`, returning `pos + count`. -/
wram_def emitLayerRunH (row, startCol, dir, count, dstR, dstC, pos) {
  if dir == 1 {
    for k in 0 .. count {
      mem[dstR + pos + k] := row
      mem[dstC + pos + k] := startCol + k
    }
  } else {
    for k in 0 .. count {
      mem[dstR + pos + k] := row
      mem[dstC + pos + k] := startCol - k
    }
  }
  return pos + count
}

/-- Specification of `emitLayerRunH`. -/
def emitLayerRunHSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (row, startCol, dir, count, dstR, dstC, pos) args =>
    ⨆ (pR : ℕ) (pC : ℕ),
      ⌜args = [row, startCol, dir, count, pR, pC, pos] ∧
        pos + count ≤ dstR.length ∧ pos + count ≤ dstC.length ∧
        row < 2 ^ w ∧ dir < 2 ^ w ∧ startCol + count < 2 ^ w ∧
        pR + dstR.length < 2 ^ w ∧ pC + dstC.length < 2 ^ w⌝ *
      Assn.list pR dstR * Assn.list pC dstC
  post := fun (row, startCol, dir, count, dstR, dstC, pos) args ret =>
    let cs := layerRunHCoords row startCol dir count
    ⨆ (pR : ℕ) (pC : ℕ),
      ⌜args = [row, startCol, dir, count, pR, pC, pos] ∧ ret = pos + count⌝ *
      Assn.list pR (dstR.take pos ++ cs.map Prod.fst ++ dstR.drop (pos + count)) *
      Assn.list pC (dstC.take pos ++ cs.map Prod.snd ++ dstC.drop (pos + count))

/-- Explicit linear step bound for `emitLayerRunH`. -/
def emitLayerRunHCost (count : ℕ) : ℕ := 50 * count + 40

theorem emitLayerRunH_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some emitLayerRunH) :
    Meets w p f ((emitLayerRunHSpec w).withCost fun x _ => emitLayerRunHCost x.2.2.2.1) := by
  sep_enter ⟨row, startCol, dir, count, dstR, dstC, pos⟩ with
    hR hC hrow hdir hsc hpR hpC
  dsimp only [emitLayerRunHCost]
  have hinitR : dstR = dstR.take pos ++ (layerRunHCoords row startCol dir 0).map Prod.fst ++
      dstR.drop (pos + 0) := by simp [layerRunHCoords, List.take_append_drop]
  have hinitC : dstC = dstC.take pos ++ (layerRunHCoords row startCol dir 0).map Prod.snd ++
      dstC.drop (pos + 0) := by simp [layerRunHCoords, List.take_append_drop]
  sep_step -- if dir == 1
  · sep_for (fun k =>
      ⟨[row, startCol, dir, count, pR, pC, pos, k],
       k ≤ count,
       35 * (count - k) + 12,
       [Assn.list pR (dstR.take pos ++ (layerRunHCoords row startCol dir k).map Prod.fst ++ dstR.drop (pos + k)),
        Assn.list pC (dstC.take pos ++ (layerRunHCoords row startCol dir k).map Prod.snd ++ dstC.drop (pos + k))]⟩)
    · have hlR : (dstR.take pos ++ (layerRunHCoords row startCol dir k).map Prod.fst ++ dstR.drop (pos + k)).length =
          dstR.length := by simp [layerRunHCoords_length]; wr_omega
      have hlC : (dstC.take pos ++ (layerRunHCoords row startCol dir k).map Prod.snd ++ dstC.drop (pos + k)).length =
          dstC.length := by simp [layerRunHCoords_length]; wr_omega
      have hsetR : (dstR.take pos ++ (layerRunHCoords row startCol dir k).map Prod.fst ++ dstR.drop (pos + k)).set
          (pos + k) row = dstR.take pos ++ (layerRunHCoords row startCol dir (k + 1)).map Prod.fst ++
          dstR.drop (pos + (k + 1)) := by
        have hdrop : dstR.drop (pos + k) = dstR[pos + k]'(by wr_omega) :: dstR.drop (pos + (k + 1)) := by
          rw [List.drop_eq_getElem_cons (by wr_omega)]; rfl
        have hpl : (dstR.take pos ++ (layerRunHCoords row startCol dir k).map Prod.fst).length = pos + k := by
          simp [layerRunHCoords_length]; wr_omega
        rw [List.set_append, ite_eq_right (by rw [hpl]; wr_omega), hpl, Nat.sub_self, hdrop, List.set_cons_zero]
        simp [layerRunHCoords, List.range_succ, List.append_assoc]
      have hsetC : (dstC.take pos ++ (layerRunHCoords row startCol dir k).map Prod.snd ++ dstC.drop (pos + k)).set
          (pos + k) (startCol + k) = dstC.take pos ++ (layerRunHCoords row startCol dir (k + 1)).map Prod.snd ++
          dstC.drop (pos + (k + 1)) := by
        have hdrop : dstC.drop (pos + k) = dstC[pos + k]'(by wr_omega) :: dstC.drop (pos + (k + 1)) := by
          rw [List.drop_eq_getElem_cons (by wr_omega)]; rfl
        have hpl : (dstC.take pos ++ (layerRunHCoords row startCol dir k).map Prod.snd).length = pos + k := by
          simp [layerRunHCoords_length]; wr_omega
        rw [List.set_append, ite_eq_right (by rw [hpl]; wr_omega), hpl, Nat.sub_self, hdrop, List.set_cons_zero]
        simp [layerRunHCoords, hcond, List.range_succ, List.append_assoc]
      sep_step; rw [hsetR]
      sep_step
    · sep_run
  · sep_for (fun k =>
      ⟨[row, startCol, dir, count, pR, pC, pos, k],
       k ≤ count,
       35 * (count - k) + 12,
       [Assn.list pR (dstR.take pos ++ (layerRunHCoords row startCol dir k).map Prod.fst ++ dstR.drop (pos + k)),
        Assn.list pC (dstC.take pos ++ (layerRunHCoords row startCol dir k).map Prod.snd ++ dstC.drop (pos + k))]⟩)
    · have hlR : (dstR.take pos ++ (layerRunHCoords row startCol dir k).map Prod.fst ++ dstR.drop (pos + k)).length =
          dstR.length := by simp [layerRunHCoords_length]; wr_omega
      have hlC : (dstC.take pos ++ (layerRunHCoords row startCol dir k).map Prod.snd ++ dstC.drop (pos + k)).length =
          dstC.length := by simp [layerRunHCoords_length]; wr_omega
      have hsetR : (dstR.take pos ++ (layerRunHCoords row startCol dir k).map Prod.fst ++ dstR.drop (pos + k)).set
          (pos + k) row = dstR.take pos ++ (layerRunHCoords row startCol dir (k + 1)).map Prod.fst ++
          dstR.drop (pos + (k + 1)) := by
        have hdrop : dstR.drop (pos + k) = dstR[pos + k]'(by wr_omega) :: dstR.drop (pos + (k + 1)) := by
          rw [List.drop_eq_getElem_cons (by wr_omega)]; rfl
        have hpl : (dstR.take pos ++ (layerRunHCoords row startCol dir k).map Prod.fst).length = pos + k := by
          simp [layerRunHCoords_length]; wr_omega
        rw [List.set_append, ite_eq_right (by rw [hpl]; wr_omega), hpl, Nat.sub_self, hdrop, List.set_cons_zero]
        simp [layerRunHCoords, List.range_succ, List.append_assoc]
      have hsetC : (dstC.take pos ++ (layerRunHCoords row startCol dir k).map Prod.snd ++ dstC.drop (pos + k)).set
          (pos + k) (startCol - k) = dstC.take pos ++ (layerRunHCoords row startCol dir (k + 1)).map Prod.snd ++
          dstC.drop (pos + (k + 1)) := by
        have hdrop : dstC.drop (pos + k) = dstC[pos + k]'(by wr_omega) :: dstC.drop (pos + (k + 1)) := by
          rw [List.drop_eq_getElem_cons (by wr_omega)]; rfl
        have hpl : (dstC.take pos ++ (layerRunHCoords row startCol dir k).map Prod.snd).length = pos + k := by
          simp [layerRunHCoords_length]; wr_omega
        rw [List.set_append, ite_eq_right (by rw [hpl]; wr_omega), hpl, Nat.sub_self, hdrop, List.set_cons_zero]
        simp [layerRunHCoords, hcond, List.range_succ, List.append_assoc]
      sep_step; rw [hsetR]
      sep_step
    · sep_run

/-- Word-RAM procedure `emitLayerRunV`: writes `layerRunVCoords startRow dir colEq colNe par count`
into `(dstR, dstC)` at offset `pos`, returning `pos + 2 * count`. -/
wram_def emitLayerRunV (startRow, dir, colEq, colNe, par, count, dstR, dstC, pos) {
  for k in 0 .. count {
    if dir == 1 {
      i := startRow + k
    } else {
      i := startRow - k
    }
    mem[dstR + pos] := i
    mem[dstR + pos + 1] := i
    if i % 2 == par {
      mem[dstC + pos] := colEq
      mem[dstC + pos + 1] := colNe
    } else {
      mem[dstC + pos] := colNe
      mem[dstC + pos + 1] := colEq
    }
    pos := pos + 2
  }
  return pos
}

/-- Specification of `emitLayerRunV`. -/
def emitLayerRunVSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (startRow, dir, colEq, colNe, par, count, dstR, dstC, pos) args =>
    ⨆ (pR : ℕ) (pC : ℕ),
      ⌜args = [startRow, dir, colEq, colNe, par, count, pR, pC, pos] ∧
        pos + 2 * count ≤ dstR.length ∧ pos + 2 * count ≤ dstC.length ∧
        dir < 2 ^ w ∧ colEq < 2 ^ w ∧ colNe < 2 ^ w ∧ par < 2 ^ w ∧
        startRow + count < 2 ^ w ∧
        pR + dstR.length < 2 ^ w ∧ pC + dstC.length < 2 ^ w⌝ *
      Assn.list pR dstR * Assn.list pC dstC
  post := fun (startRow, dir, colEq, colNe, par, count, dstR, dstC, pos) args ret =>
    let cs := layerRunVCoords startRow dir colEq colNe par count
    ⨆ (pR : ℕ) (pC : ℕ),
      ⌜args = [startRow, dir, colEq, colNe, par, count, pR, pC, pos] ∧ ret = pos + 2 * count⌝ *
      Assn.list pR (dstR.take pos ++ cs.map Prod.fst ++ dstR.drop (pos + 2 * count)) *
      Assn.list pC (dstC.take pos ++ cs.map Prod.snd ++ dstC.drop (pos + 2 * count))

/-- Explicit linear step bound for `emitLayerRunV`. -/
def emitLayerRunVCost (count : ℕ) : ℕ := 140 * count + 40

private lemma set_two_entries {D pref : List ℕ} {pos m a b : ℕ}
    (hpl : pref.length = m) (hcap : pos + m + 2 ≤ D.length) :
    ((D.take pos ++ pref ++ D.drop (pos + m)).set (pos + m) a).set (pos + m + 1) b =
      D.take pos ++ (pref ++ [a, b]) ++ D.drop (pos + (m + 2)) := by
  have hd1 : D.drop (pos + m) = D[pos + m]'(by wr_omega) :: D[pos + m + 1]'(by wr_omega) :: D.drop (pos + (m + 2)) := by
    rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_getElem_cons (by wr_omega)]; rfl
  have hlen1 : (D.take pos ++ pref).length = pos + m := by simp [hpl]; wr_omega
  rw [List.set_append, ite_eq_right (by rw [hlen1]; wr_omega), hlen1, Nat.sub_self, hd1, List.set_cons_zero]
  rw [List.set_append, ite_eq_right (by rw [hlen1]; wr_omega), hlen1,
      show pos + m + 1 - (pos + m) = 1 by wr_omega, List.set_cons_succ, List.set_cons_zero]
  simp [List.append_assoc]

theorem emitLayerRunV_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some emitLayerRunV) :
    Meets w p f ((emitLayerRunVSpec w).withCost fun x _ => emitLayerRunVCost x.2.2.2.2.2.1) := by
  sep_enter ⟨startRow, dir, colEq, colNe, par, count, dstR, dstC, pos⟩ with
    hR hC hdir hce hcn hpar hsr hpR hpC
  dsimp only [emitLayerRunVCost]
  have hinitR : dstR = dstR.take pos ++ (layerRunVCoords startRow dir colEq colNe par 0).map Prod.fst ++
      dstR.drop (pos + 2 * 0) := by simp [layerRunVCoords, List.take_append_drop]
  have hinitC : dstC = dstC.take pos ++ (layerRunVCoords startRow dir colEq colNe par 0).map Prod.snd ++
      dstC.drop (pos + 2 * 0) := by simp [layerRunVCoords, List.take_append_drop]
  sep_for (fun k (i_t : ℕ) =>
    ⟨[startRow, dir, colEq, colNe, par, count, pR, pC, pos + 2 * k, k, i_t],
     k ≤ count,
     120 * (count - k) + 15,
     [Assn.list pR (dstR.take pos ++ (layerRunVCoords startRow dir colEq colNe par k).map Prod.fst ++
        dstR.drop (pos + 2 * k)),
      Assn.list pC (dstC.take pos ++ (layerRunVCoords startRow dir colEq colNe par k).map Prod.snd ++
        dstC.drop (pos + 2 * k))]⟩) with i_t
  · have hlR_m : ((layerRunVCoords startRow dir colEq colNe par k).map Prod.fst).length = 2 * k := by
      simp [layerRunVCoords_length]
    have hlC_m : ((layerRunVCoords startRow dir colEq colNe par k).map Prod.snd).length = 2 * k := by
      simp [layerRunVCoords_length]
    have hcurR : (dstR.take pos ++ (layerRunVCoords startRow dir colEq colNe par k).map Prod.fst ++
        dstR.drop (pos + 2 * k)).length = dstR.length := by simp [hlR_m]; wr_omega
    have hcurC : (dstC.take pos ++ (layerRunVCoords startRow dir colEq colNe par k).map Prod.snd ++
        dstC.drop (pos + 2 * k)).length = dstC.length := by simp [hlC_m]; wr_omega
    let iv := if dir = 1 then startRow + k else startRow - k
    have hsetR : ((dstR.take pos ++ (layerRunVCoords startRow dir colEq colNe par k).map Prod.fst ++
        dstR.drop (pos + 2 * k)).set (pos + 2 * k) iv).set (pos + 2 * k + 1) iv =
        dstR.take pos ++ (layerRunVCoords startRow dir colEq colNe par (k + 1)).map Prod.fst ++
        dstR.drop (pos + 2 * (k + 1)) := by
      rw [set_two_entries hlR_m (by wr_omega), show 2 * k + 2 = 2 * (k + 1) by wr_omega]
      congr 2; simp only [layerRunVCoords, List.range_succ, List.flatMap_append, List.map_append,
        List.flatMap_singleton, iv]; split_ifs <;> rfl
    have hsetC_eq : iv % 2 = par →
        ((dstC.take pos ++ (layerRunVCoords startRow dir colEq colNe par k).map Prod.snd ++
          dstC.drop (pos + 2 * k)).set (pos + 2 * k) colEq).set (pos + 2 * k + 1) colNe =
        dstC.take pos ++ (layerRunVCoords startRow dir colEq colNe par (k + 1)).map Prod.snd ++
        dstC.drop (pos + 2 * (k + 1)) := by
      intro hpar_eq
      rw [set_two_entries hlC_m (by wr_omega), show 2 * k + 2 = 2 * (k + 1) by wr_omega]
      congr 2; simp only [layerRunVCoords, List.range_succ, List.flatMap_append, List.map_append,
        List.flatMap_singleton]
      change _ = _ ++ List.map Prod.snd (if iv % 2 = par then [(iv, colEq), (iv, colNe)] else [(iv, colNe), (iv, colEq)])
      rw [ite_eq_left hpar_eq]; rfl
    have hsetC_ne : iv % 2 ≠ par →
        ((dstC.take pos ++ (layerRunVCoords startRow dir colEq colNe par k).map Prod.snd ++
          dstC.drop (pos + 2 * k)).set (pos + 2 * k) colNe).set (pos + 2 * k + 1) colEq =
        dstC.take pos ++ (layerRunVCoords startRow dir colEq colNe par (k + 1)).map Prod.snd ++
        dstC.drop (pos + 2 * (k + 1)) := by
      intro hpar_ne
      rw [set_two_entries hlC_m (by wr_omega), show 2 * k + 2 = 2 * (k + 1) by wr_omega]
      congr 2; simp only [layerRunVCoords, List.range_succ, List.flatMap_append, List.map_append,
        List.flatMap_singleton]
      change _ = _ ++ List.map Prod.snd (if iv % 2 = par then [(iv, colEq), (iv, colNe)] else [(iv, colNe), (iv, colEq)])
      rw [ite_eq_right hpar_ne]; rfl
    sep_step -- if dir == 1
    · have hiv : startRow + k = iv := by dsimp only [iv]; rw [ite_eq_left hcond]
      sep_step; rw [hiv]
      sep_step; sep_step; rw [hsetR]
      sep_step -- if i % 2 == par
      · sep_step; sep_step; sep_step; rw [hsetC_eq hcond_1]; sep_run
      · sep_step; sep_step; sep_step; rw [hsetC_ne hcond_1]; sep_run
    · have hiv : startRow - k = iv := by dsimp only [iv]; rw [ite_eq_right hcond]
      sep_step; rw [hiv]
      sep_step; sep_step; rw [hsetR]
      sep_step -- if i % 2 == par
      · sep_step; sep_step; sep_step; rw [hsetC_eq hcond_1]; sep_run
      · sep_step; sep_step; sep_step; rw [hsetC_ne hcond_1]; sep_run
  · sep_run

/-- Word-RAM procedure `emitLayerCoords`: emits the row and column arrays of
`elemWallLayerCoords h ell` into `(dstR, dstC)` via `runHP` / `runVP` and returns its length. -/
wram_def emitLayerCoords (runHP runVP : ℕ) (h, ell, dstR, dstC) {
  b := h - 1 - ell
  p := ell % 2
  q := 1 - p
  nTB := 2 * b - 2 * ell + 1
  nRL := b - ell - 1
  pos := 0
  pos := runHP(ell, 2 * ell + p, 1, nTB, dstR, dstC, pos)
  pos := runVP(ell + 1, 1, 2 * b + q, 2 * b + p, p, nRL, dstR, dstC, pos)
  pos := runHP(b, 2 * b + q, 0, nTB, dstR, dstC, pos)
  pos := runVP(b - 1, 0, 2 * ell + p, 2 * ell + q, p, nRL, dstR, dstC, pos)
  return pos
}

/-- Specification of `emitLayerCoords`. -/
def emitLayerCoordsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (h, ell, cap) args =>
    ⨆ (pR : ℕ) (pC : ℕ),
      ⌜args = [h, ell, pR, pC] ∧
        2 * ell + 2 < h ∧
        8 * (h - 1 - 2 * ell) - 2 ≤ cap ∧
        pR + cap < 2 ^ w ∧
        pC + cap < 2 ^ w ∧
        4 * h + 4 < 2 ^ w⌝ *
      Assn.free pR cap * Assn.free pC cap
  post := fun (h, ell, cap) args ret =>
    let cs := elemWallLayerCoords h ell
    ⨆ (pR : ℕ) (pC : ℕ),
      ⌜args = [h, ell, pR, pC] ∧ ret = cs.length⌝ *
      Assn.list pR (cs.map Prod.fst) * Assn.free (pR + cs.length) (cap - cs.length) *
      Assn.list pC (cs.map Prod.snd) * Assn.free (pC + cs.length) (cap - cs.length)

/-- Explicit linear step bound for `emitLayerCoords`. -/
def emitLayerCoordsCost (h : ℕ) : ℕ := 600 * h + 300

private lemma emitLayer_append_step {D : List ℕ} {A B : List (ℕ × ℕ)} {nA nB : ℕ}
    (hA : A.length = nA) (hB : B.length = nB) (hcap : nA + nB ≤ D.length) :
    ((A.map Prod.fst ++ D.drop nA).take nA ++ B.map Prod.fst ++
      (A.map Prod.fst ++ D.drop nA).drop (nA + nB) =
      (A ++ B).map Prod.fst ++ D.drop (nA + nB)) ∧
    ((A.map Prod.snd ++ D.drop nA).take nA ++ B.map Prod.snd ++
      (A.map Prod.snd ++ D.drop nA).drop (nA + nB) =
      (A ++ B).map Prod.snd ++ D.drop (nA + nB)) := by
  have hlAf : (A.map Prod.fst).length = nA := by rw [List.length_map, hA]
  have hlAs : (A.map Prod.snd).length = nA := by rw [List.length_map, hA]
  have hlBf : (B.map Prod.fst).length = nB := by rw [List.length_map, hB]
  have hlBs : (B.map Prod.snd).length = nB := by rw [List.length_map, hB]
  constructor
  · have h := append_seg_prefix (D := D) (pref := A.map Prod.fst) (seg := B.map Prod.fst) (by wr_omega)
    rw [hlAf, hlBf, ← List.map_append] at h; exact h
  · have h := append_seg_prefix (D := D) (pref := A.map Prod.snd) (seg := B.map Prod.snd) (by wr_omega)
    rw [hlAs, hlBs, ← List.map_append] at h; exact h

theorem emitLayerCoords_meets {w : ℕ} {p : Program} {f runHP runVP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (emitLayerCoords runHP runVP))
    (hH : Meets w p runHP ((emitLayerRunHSpec w).withCost fun x _ => emitLayerRunHCost x.2.2.2.1))
    (hV : Meets w p runVP ((emitLayerRunVSpec w).withCost fun x _ => emitLayerRunVCost x.2.2.2.2.2.1)) :
    Meets w p f ((emitLayerCoordsSpec w).withCost fun x _ => emitLayerCoordsCost x.1) := by
  sep_enter ⟨h, ell, cap⟩ with hl hcap hpR hpC hhfit
  dsimp only [emitLayerCoordsCost]
  let b0 := h - 1 - ell
  let pp := ell % 2
  let qq := 1 - pp
  let nTB0 := 2 * b0 - 2 * ell + 1
  let nRL0 := b0 - ell - 1
  let D := List.replicate cap 0
  have hDlen : D.length = cap := List.length_replicate
  have hlenCs : (elemWallLayerCoords h ell).length = 2 * nTB0 + 4 * nRL0 := by
    rw [elemWallLayerCoords_length hl]; dsimp only [nTB0, nRL0, b0]; wr_omega
  let c1 := layerRunHCoords ell (2 * ell + pp) 1 nTB0
  let c2 := layerRunVCoords (ell + 1) 1 (2 * b0 + qq) (2 * b0 + pp) pp nRL0
  let c3 := layerRunHCoords b0 (2 * b0 + qq) 0 nTB0
  let c4 := layerRunVCoords (b0 - 1) 0 (2 * ell + pp) (2 * ell + qq) pp nRL0
  have hc1l : c1.length = nTB0 := layerRunHCoords_length ..
  have hc2l : c2.length = 2 * nRL0 := layerRunVCoords_length ..
  have hc3l : c3.length = nTB0 := layerRunHCoords_length ..
  have hc4l : c4.length = 2 * nRL0 := layerRunVCoords_length ..
  have hc12l : (c1 ++ c2).length = nTB0 + 2 * nRL0 := by rw [List.length_append, hc1l, hc2l]
  have hc123l : (c1 ++ c2 ++ c3).length = nTB0 + 2 * nRL0 + nTB0 := by
    rw [List.length_append, hc12l, hc3l]
  have hfreeR : Assn.free pR cap = Assn.list pR D := rfl
  have hfreeC : Assn.free pC cap = Assn.list pC D := rfl
  sep_apply hfreeR
  sep_apply hfreeC
  sep_step; try subst b
  sep_step; try subst p_1
  sep_step; try subst q
  sep_step; try subst nTB
  sep_step; try subst nRL
  sep_step -- pos := 0
  sep_step -- runHP (top)
  try subst pos
  have h1R : D.take 0 ++ c1.map Prod.fst ++ D.drop (0 + nTB0) = c1.map Prod.fst ++ D.drop nTB0 := by simp
  have h1C : D.take 0 ++ c1.map Prod.snd ++ D.drop (0 + nTB0) = c1.map Prod.snd ++ D.drop nTB0 := by simp
  rw [h1R, h1C, Nat.zero_add]
  have hl1R : (c1.map Prod.fst ++ D.drop nTB0).length = cap := by
    rw [List.length_append, List.length_map, hc1l, List.length_drop, hDlen]; wr_omega
  have hl1C : (c1.map Prod.snd ++ D.drop nTB0).length = cap := by
    rw [List.length_append, List.length_map, hc1l, List.length_drop, hDlen]; wr_omega
  sep_step -- runVP (right)
  try subst pos
  obtain ⟨h2R, h2C⟩ := emitLayer_append_step (D := D) hc1l hc2l (by wr_omega)
  rw [h2R, h2C]
  have hl2R : ((c1 ++ c2).map Prod.fst ++ D.drop (nTB0 + 2 * nRL0)).length = cap := by
    rw [List.length_append, List.length_map, hc12l, List.length_drop, hDlen]; wr_omega
  have hl2C : ((c1 ++ c2).map Prod.snd ++ D.drop (nTB0 + 2 * nRL0)).length = cap := by
    rw [List.length_append, List.length_map, hc12l, List.length_drop, hDlen]; wr_omega
  sep_step -- runHP (bottom)
  try subst pos
  obtain ⟨h3R, h3C⟩ := emitLayer_append_step (D := D) hc12l hc3l (by wr_omega)
  rw [h3R, h3C]
  have hl3R : ((c1 ++ c2 ++ c3).map Prod.fst ++ D.drop (nTB0 + 2 * nRL0 + nTB0)).length = cap := by
    rw [List.length_append, List.length_map, hc123l, List.length_drop, hDlen]; wr_omega
  have hl3C : ((c1 ++ c2 ++ c3).map Prod.snd ++ D.drop (nTB0 + 2 * nRL0 + nTB0)).length = cap := by
    rw [List.length_append, List.length_map, hc123l, List.length_drop, hDlen]; wr_omega
  sep_step -- runVP (left)
  try subst pos
  obtain ⟨h4R, h4C⟩ := emitLayer_append_step (D := D) hc123l hc4l (by wr_omega)
  have hcs : c1 ++ c2 ++ c3 ++ c4 = elemWallLayerCoords h ell := (elemWallLayerCoords_eq_runs (h := h) (ℓ := ell)).symm
  have hlen4 : nTB0 + 2 * nRL0 + nTB0 + 2 * nRL0 = (elemWallLayerCoords h ell).length := by wr_omega
  rw [h4R, h4C, hcs, hlen4]
  have hsplitR : Assn.list pR ((elemWallLayerCoords h ell).map Prod.fst ++ D.drop (elemWallLayerCoords h ell).length) =
      Assn.list pR ((elemWallLayerCoords h ell).map Prod.fst) *
      Assn.free (pR + (elemWallLayerCoords h ell).length) (cap - (elemWallLayerCoords h ell).length) := by
    rw [Assn.list_append, List.length_map, List.drop_replicate]; rfl
  have hsplitC : Assn.list pC ((elemWallLayerCoords h ell).map Prod.snd ++ D.drop (elemWallLayerCoords h ell).length) =
      Assn.list pC ((elemWallLayerCoords h ell).map Prod.snd) *
      Assn.free (pC + (elemWallLayerCoords h ell).length) (cap - (elemWallLayerCoords h ell).length) := by
    rw [Assn.list_append, List.length_map, List.drop_replicate]; rfl
  sep_apply hsplitR
  sep_apply hsplitC
  sep_step -- return pos
  dsimp only [emitLayerRunHCost, emitLayerRunVCost, nTB0, nRL0, b0]; clear * - hl; wr_omega

/-! ## 2. `traceWallCoordCycle`: trace any wall coordinate cycle via `appH`/`appV` -/

/-- Pure single-step oriented vertex segment for an adjacent wall pair `(r1, c1) → (r2, c2)` in `W₀`. -/
def wallPairSegV (gHV gVV : ℕ → List ℕ) (bt : List ℕ) (Q r1 c1 r2 c2 : ℕ) : List ℕ :=
  let startV := bt.getD (r1 * (2 * Q) + c1) 0
  if r1 = r2 then
    orientSegV (gHV (r1 * (2 * Q - 1) + (c1 - if c2 < c1 then 1 else 0))) startV
  else
    orientSegV (gVV ((r1 - if r2 < r1 then 1 else 0) * (2 * Q) + c1)) startV

/-- Pure single-step oriented `eMap`-remapped edge segment for `(r1, c1) → (r2, c2)` in `W₀`. -/
def wallPairSegE (gHV gHE gVV gVE : ℕ → List ℕ) (bt eMap : List ℕ) (Q r1 c1 r2 c2 : ℕ) : List ℕ :=
  let startV := bt.getD (r1 * (2 * Q) + c1) 0
  if r1 = r2 then
    let eI := r1 * (2 * Q - 1) + (c1 - if c2 < c1 then 1 else 0)
    orientSegE (gHV eI) (gHE eI) eMap startV
  else
    let eI := (r1 - if r2 < r1 then 1 else 0) * (2 * Q) + c1
    orientSegE (gVV eI) (gVE eI) eMap startV

/-- Validity predicate for a single adjacent wall pair `(r1, c1) → (r2, c2)` in `W₀`. -/
def WallPairValid (gHV gHE gVV gVE : ℕ → List ℕ) (eMap : List ℕ) (Q r1 c1 r2 c2 : ℕ) : Prop :=
  r1 < Q ∧ c1 < 2 * Q ∧
  if r1 = r2 then
    let cMin := c1 - if c2 < c1 then 1 else 0
    let eI := r1 * (2 * Q - 1) + cMin
    cMin < 2 * Q - 1 ∧
    (gHV eI).length = (gHE eI).length + 1 ∧
    ∀ t (ht : t < (gHE eI).length), (gHE eI)[t]'ht < eMap.length
  else
    let rMin := r1 - if r2 < r1 then 1 else 0
    let eI := rMin * (2 * Q) + c1
    rMin < Q - 1 ∧
    (gVV eI).length = (gVE eI).length + 1 ∧
    ∀ t (ht : t < (gVE eI).length), (gVE eI)[t]'ht < eMap.length

lemma wallPairSegV_length_eq {gHV gHE gVV gVE : ℕ → List ℕ} {bt eMap : List ℕ}
    {Q r1 c1 r2 c2 : ℕ} (hV : WallPairValid gHV gHE gVV gVE eMap Q r1 c1 r2 c2) :
    (wallPairSegV gHV gVV bt Q r1 c1 r2 c2).length =
      (wallPairSegE gHV gHE gVV gVE bt eMap Q r1 c1 r2 c2).length := by
  unfold WallPairValid at hV
  unfold wallPairSegV wallPairSegE
  dsimp only
  by_cases hr : r1 = r2
  · simp only [hr, ↓reduceIte] at hV ⊢
    rw [orientSegV_length hV.2.2.2.1, orientSegE_length rfl]
  · simp only [hr, ↓reduceIte] at hV ⊢
    rw [orientSegV_length hV.2.2.2.1, orientSegE_length rfl]

/-- Word-RAM procedure `appendWallCoordEdge`: dispatches a single adjacent wall coordinate step
`(r1, c1) → (r2, c2)` in `W₀` to `appH` (if `r1 == r2`) or `appV` (otherwise). -/
wram_def appendWallCoordEdge (appH appV : ℕ)
    (oh, vh, ohe, hE, ov, vv, ove, vE, bt, Q, r1, c1, r2, c2, eMap, dstV, dstE, pos) {
  if r1 == r2 {
    cMin := c1 - (c2 < c1)
    pos := appH(oh, vh, ohe, hE, bt, Q, r1, cMin, c1, eMap, dstV, dstE, pos)
  } else {
    rMin := r1 - (r2 < r1)
    pos := appV(ov, vv, ove, vE, bt, Q, rMin, r1, c1, eMap, dstV, dstE, pos)
  }
  return pos
}

/-- Specification of `appendWallCoordEdge`. -/
def appendWallCoordEdgeSpec (w : ℕ) :
    Spec ((ℕ → List ℕ) × (ℕ → List ℕ) × (ℕ → List ℕ) × (ℕ → List ℕ) ×
          List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (gHV, gHE, gVV, gVE, bt, Q, r1, c1, r2, c2, eMap, dstV, dstE, pos) args =>
    let lenE := (wallPairSegE gHV gHE gVV gVE bt eMap Q r1 c1 r2 c2).length
    ⨆ (pOH : ℕ) (pVH : ℕ) (pOHE : ℕ) (pHE : ℕ) (pOV : ℕ) (pVV : ℕ) (pOVE : ℕ) (pVE : ℕ)
      (pBT : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, r1, c1, r2, c2, pEM, pDV, pDE, pos] ∧
        2 ≤ Q ∧ bt.length = Q * (2 * Q) ∧
        WallPairValid gHV gHE gVV gVE eMap Q r1 c1 r2 c2 ∧
        r2 < 2 ^ w ∧ c2 < 2 ^ w ∧
        pos + lenE ≤ dstV.length ∧ pos + lenE ≤ dstE.length ∧
        pOH + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pVH + start gHV (Q * (2 * Q - 1)) < 2 ^ w ∧
        pOHE + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pHE + start gHE (Q * (2 * Q - 1)) < 2 ^ w ∧
        pOV + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        pVV + start gVV ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        pOVE + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        pVE + start gVE ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        pBT + Q * (2 * Q) < 2 ^ w ∧
        pEM + eMap.length < 2 ^ w ∧
        pDV + dstV.length < 2 ^ w ∧
        pDE + dstE.length < 2 ^ w⌝ *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV *
      Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE *
      Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gVV *
      Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gVE *
      Assn.list pBT bt * Assn.list pEM eMap * Assn.list pDV dstV * Assn.list pDE dstE
  post := fun (gHV, gHE, gVV, gVE, bt, Q, r1, c1, r2, c2, eMap, dstV, dstE, pos) args ret =>
    let segV := wallPairSegV gHV gVV bt Q r1 c1 r2 c2
    let segE := wallPairSegE gHV gHE gVV gVE bt eMap Q r1 c1 r2 c2
    let lenE := segE.length
    ⨆ (pOH : ℕ) (pVH : ℕ) (pOHE : ℕ) (pHE : ℕ) (pOV : ℕ) (pVV : ℕ) (pOVE : ℕ) (pVE : ℕ)
      (pBT : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, r1, c1, r2, c2, pEM, pDV, pDE, pos] ∧
        ret = pos + lenE⌝ *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV *
      Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE *
      Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gVV *
      Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gVE *
      Assn.list pBT bt * Assn.list pEM eMap *
      Assn.list pDV (dstV.take pos ++ segV ++ dstV.drop (pos + lenE)) *
      Assn.list pDE (dstE.take pos ++ segE ++ dstE.drop (pos + lenE))

/-- Explicit linear step bound for `appendWallCoordEdge`. -/
def appendWallCoordEdgeCost (lenE : ℕ) : ℕ := 65 * lenE + 190

theorem appendWallCoordEdge_meets {w : ℕ} {p : Program} {f appH appV : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (appendWallCoordEdge appH appV))
    (happH : Meets w p appH ((appendHorizEdgeSpec w).withCost fun x _ =>
      appendHorizEdgeCost (x.2.1 (x.2.2.2.2.1 * (2 * x.2.2.2.1 - 1) +
        x.2.2.2.2.2.1)).length))
    (happV : Meets w p appV ((appendVertEdgeSpec w).withCost fun x _ =>
      appendVertEdgeCost (x.2.1 (x.2.2.2.2.1 * (2 * x.2.2.2.1) +
        x.2.2.2.2.2.2.1)).length)) :
    Meets w p f ((appendWallCoordEdgeSpec w).withCost fun x _ =>
      appendWallCoordEdgeCost
        (wallPairSegE x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1).length) := by
  sep_enter ⟨gHV, gHE, gVV, gVE, bt, Q, r1, c1, r2, c2, eMap, dstV, dstE, pos⟩ with
    hQ2 hbtl hVal hr2w hc2w hposV hposE hpOH hpVH hpOHE hpHE hpOV hpVV hpOVE hpVE hpBT hpEM hpDV hpDE
  dsimp only [appendWallCoordEdgeCost]
  obtain ⟨hr1_lt, hc1_lt, hval_if⟩ := hVal
  have h2Q_lt : 2 * Q < 2 ^ w := by
    have : 2 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hQ2
    wr_omega
  sep_step -- if r1 == r2
  · rw [ite_eq_left hcond] at hval_if
    obtain ⟨hcM_lt, hgv_len, hge_lt⟩ := hval_if
    have hsegV : wallPairSegV gHV gVV bt Q r1 c1 r2 c2 =
        orientSegV (gHV (r1 * (2 * Q - 1) + (c1 - if c2 < c1 then 1 else 0)))
          (bt.getD (r1 * (2 * Q) + c1) 0) := by
      unfold wallPairSegV; dsimp only; rw [ite_eq_left hcond]
    have hsegE : wallPairSegE gHV gHE gVV gVE bt eMap Q r1 c1 r2 c2 =
        orientSegE (gHV (r1 * (2 * Q - 1) + (c1 - if c2 < c1 then 1 else 0)))
          (gHE (r1 * (2 * Q - 1) + (c1 - if c2 < c1 then 1 else 0))) eMap
          (bt.getD (r1 * (2 * Q) + c1) 0) := by
      unfold wallPairSegE; dsimp only; rw [ite_eq_left hcond]
    have hlenE : (wallPairSegE gHV gHE gVV gVE bt eMap Q r1 c1 r2 c2).length =
        (gHE (r1 * (2 * Q - 1) + (c1 - if c2 < c1 then 1 else 0))).length := by
      rw [hsegE, orientSegE_length rfl]
    rw [hlenE] at hposV hposE
    sep_step; sep_step; subst cMin
    sep_step from (gHV, gHE, bt, Q, r1, c1 - if c2 < c1 then 1 else 0, c1, eMap, dstV, dstE, pos)
    try subst pos_1
    rw [← hsegV, ← hsegE, ← hlenE]
    sep_step -- return pos
    dsimp only [appendHorizEdgeCost]; rw [hlenE]; wr_omega
  · rw [ite_eq_right hcond] at hval_if
    obtain ⟨hrM_lt, hgv_len, hge_lt⟩ := hval_if
    have hsegV : wallPairSegV gHV gVV bt Q r1 c1 r2 c2 =
        orientSegV (gVV ((r1 - if r2 < r1 then 1 else 0) * (2 * Q) + c1))
          (bt.getD (r1 * (2 * Q) + c1) 0) := by
      unfold wallPairSegV; dsimp only; rw [ite_eq_right hcond]
    have hsegE : wallPairSegE gHV gHE gVV gVE bt eMap Q r1 c1 r2 c2 =
        orientSegE (gVV ((r1 - if r2 < r1 then 1 else 0) * (2 * Q) + c1))
          (gVE ((r1 - if r2 < r1 then 1 else 0) * (2 * Q) + c1)) eMap
          (bt.getD (r1 * (2 * Q) + c1) 0) := by
      unfold wallPairSegE; dsimp only; rw [ite_eq_right hcond]
    have hlenE : (wallPairSegE gHV gHE gVV gVE bt eMap Q r1 c1 r2 c2).length =
        (gVE ((r1 - if r2 < r1 then 1 else 0) * (2 * Q) + c1)).length := by
      rw [hsegE, orientSegE_length rfl]
    rw [hlenE] at hposV hposE
    sep_step; sep_step; subst rMin
    sep_step from (gVV, gVE, bt, Q, r1 - if r2 < r1 then 1 else 0, r1, c1, eMap, dstV, dstE, pos)
    try subst pos_1
    rw [← hsegV, ← hsegE, ← hlenE]
    sep_step -- return pos
    dsimp only [appendVertEdgeCost]; rw [hlenE]; wr_omega

/-- Pure single-step oriented vertex segment for cyclic coordinate step `k` in `(rInt, jInt)` of `W₀`. -/
def wallStepSegV (gHV gVV : ℕ → List ℕ) (bt : List ℕ) (Q rInt jInt : ℕ)
    (cR cC : List ℕ) (k : ℕ) : List ℕ :=
  let L := cR.length
  wallPairSegV gHV gVV bt Q (rInt + cR.getD k 0) (jInt + cC.getD k 0)
    (rInt + cR.getD ((k + 1) % L) 0) (jInt + cC.getD ((k + 1) % L) 0)

/-- Pure single-step oriented `eMap`-remapped edge segment for cyclic coordinate step `k`. -/
def wallStepSegE (gHV gHE gVV gVE : ℕ → List ℕ) (bt eMap : List ℕ) (Q rInt jInt : ℕ)
    (cR cC : List ℕ) (k : ℕ) : List ℕ :=
  let L := cR.length
  wallPairSegE gHV gHE gVV gVE bt eMap Q (rInt + cR.getD k 0) (jInt + cC.getD k 0)
    (rInt + cR.getD ((k + 1) % L) 0) (jInt + cC.getD ((k + 1) % L) 0)

/-- Prefix concatenation of the first `m` oriented vertex segments of a wall coordinate cycle. -/
def wallCoordCycleV (gHV gVV : ℕ → List ℕ) (bt : List ℕ) (Q rInt jInt : ℕ)
    (cR cC : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).flatMap (wallStepSegV gHV gVV bt Q rInt jInt cR cC)

/-- Prefix concatenation of the first `m` oriented remapped edge segments of a wall coordinate cycle. -/
def wallCoordCycleE (gHV gHE gVV gVE : ℕ → List ℕ) (bt eMap : List ℕ) (Q rInt jInt : ℕ)
    (cR cC : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).flatMap (wallStepSegE gHV gHE gVV gVE bt eMap Q rInt jInt cR cC)

/-- Validity predicate for a cyclic coordinate list `(cR, cC)` inside interior subwall `(rInt, jInt)`
of a `Q × Q` wall CSR `(gHV, gHE, gVV, gVE, bt)`. -/
def WallCoordCycleValid (gHV gHE gVV gVE : ℕ → List ℕ) (eMap : List ℕ) (Q rInt jInt : ℕ)
    (cR cC : List ℕ) : Prop :=
  0 < cR.length ∧ cR.length = cC.length ∧
  ∀ k, k < cR.length →
    WallPairValid gHV gHE gVV gVE eMap Q (rInt + cR.getD k 0) (jInt + cC.getD k 0)
      (rInt + cR.getD ((k + 1) % cR.length) 0) (jInt + cC.getD ((k + 1) % cR.length) 0)

lemma wallCoordCycleV_length_eq {gHV gHE gVV gVE : ℕ → List ℕ} {bt eMap : List ℕ}
    {Q rInt jInt : ℕ} {cR cC : List ℕ}
    (hV : WallCoordCycleValid gHV gHE gVV gVE eMap Q rInt jInt cR cC) {m : ℕ} (hm : m ≤ cR.length) :
    (wallCoordCycleV gHV gVV bt Q rInt jInt cR cC m).length =
      (wallCoordCycleE gHV gHE gVV gVE bt eMap Q rInt jInt cR cC m).length := by
  induction m with
  | zero => simp [wallCoordCycleV, wallCoordCycleE]
  | succ m ih =>
    simp only [wallCoordCycleV, wallCoordCycleE, List.range_succ, List.flatMap_append,
      List.length_append, List.flatMap_singleton]
    exact congrArg₂ (· + ·) (ih (by wr_omega)) (wallPairSegV_length_eq (hV.2.2 m (by wr_omega)))

/-- Word-RAM procedure `traceWallCoordCycle`: walks cyclic wall coordinates `(cR, cC)` of length `L`
calling `stepP` (`appendWallCoordEdge`) to write the cycle's vertices and remapped edges into
`(dstV, dstE)`. -/
wram_def traceWallCoordCycle (stepP : ℕ)
    (oh, vh, ohe, hE, ov, vv, ove, vE, bt, Q, rInt, jInt, cR, cC, L, eMap, dstV, dstE) {
  pos := 0
  for k in 0 .. L {
    r1 := mem[cR + k]
    c1 := mem[cC + k]
    kn := (k + 1) % L
    r2 := mem[cR + kn]
    c2 := mem[cC + kn]
    pos := stepP(oh, vh, ohe, hE, ov, vv, ove, vE, bt, Q,
      rInt + r1, jInt + c1, rInt + r2, jInt + c2, eMap, dstV, dstE, pos)
    kn := 0
  }
  return pos
}

/-- Specification of `traceWallCoordCycle`. -/
def traceWallCoordCycleSpec (w : ℕ) :
    Spec ((ℕ → List ℕ) × (ℕ → List ℕ) × (ℕ → List ℕ) × (ℕ → List ℕ) ×
          List ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (gHV, gHE, gVV, gVE, bt, Q, rInt, jInt, cR, cC, eMap, cap) args =>
    let tot := (wallCoordCycleE gHV gHE gVV gVE bt eMap Q rInt jInt cR cC cR.length).length
    ⨆ (pOH : ℕ) (pVH : ℕ) (pOHE : ℕ) (pHE : ℕ) (pOV : ℕ) (pVV : ℕ) (pOVE : ℕ) (pVE : ℕ)
      (pBT : ℕ) (pCR : ℕ) (pCC : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt,
                pCR, pCC, cR.length, pEM, pDV, pDE] ∧
        2 ≤ Q ∧ bt.length = Q * (2 * Q) ∧
        WallCoordCycleValid gHV gHE gVV gVE eMap Q rInt jInt cR cC ∧
        tot ≤ cap ∧
        pOH + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pVH + start gHV (Q * (2 * Q - 1)) < 2 ^ w ∧
        pOHE + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pHE + start gHE (Q * (2 * Q - 1)) < 2 ^ w ∧
        pOV + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        pVV + start gVV ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        pOVE + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        pVE + start gVE ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        pBT + Q * (2 * Q) < 2 ^ w ∧
        pCR + cR.length < 2 ^ w ∧
        pCC + cC.length < 2 ^ w ∧
        cR.length + 1 < 2 ^ w ∧
        pEM + eMap.length < 2 ^ w ∧
        pDV + cap < 2 ^ w ∧
        pDE + cap < 2 ^ w⌝ *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV *
      Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE *
      Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gVV *
      Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gVE *
      Assn.list pBT bt * Assn.list pCR cR * Assn.list pCC cC * Assn.list pEM eMap *
      Assn.free pDV cap * Assn.free pDE cap
  post := fun (gHV, gHE, gVV, gVE, bt, Q, rInt, jInt, cR, cC, eMap, cap) args ret =>
    let vs := wallCoordCycleV gHV gVV bt Q rInt jInt cR cC cR.length
    let es := wallCoordCycleE gHV gHE gVV gVE bt eMap Q rInt jInt cR cC cR.length
    ⨆ (pOH : ℕ) (pVH : ℕ) (pOHE : ℕ) (pHE : ℕ) (pOV : ℕ) (pVV : ℕ) (pOVE : ℕ) (pVE : ℕ)
      (pBT : ℕ) (pCR : ℕ) (pCC : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt,
                pCR, pCC, cR.length, pEM, pDV, pDE] ∧
        ret = es.length⌝ *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV *
      Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE *
      Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gVV *
      Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gVE *
      Assn.list pBT bt * Assn.list pCR cR * Assn.list pCC cC * Assn.list pEM eMap *
      Assn.list pDV vs * Assn.free (pDV + vs.length) (cap - vs.length) *
      Assn.list pDE es * Assn.free (pDE + es.length) (cap - es.length)

/-- Explicit linear step bound for `traceWallCoordCycle`. -/
def traceWallCoordCycleCost (L tot : ℕ) : ℕ := 65 * tot + 280 * L + 50

theorem traceWallCoordCycle_meets {w : ℕ} {p : Program} {f stepP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (traceWallCoordCycle stepP))
    (hstep : Meets w p stepP ((appendWallCoordEdgeSpec w).withCost fun x _ =>
      appendWallCoordEdgeCost
        (wallPairSegE x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1).length)) :
    Meets w p f ((traceWallCoordCycleSpec w).withCost fun x _ =>
      traceWallCoordCycleCost x.2.2.2.2.2.2.2.2.1.length
        (wallCoordCycleE x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.1.length).length) := by
  sep_enter ⟨gHV, gHE, gVV, gVE, bt, Q, rInt, jInt, cR, cC, eMap, cap⟩ with
    hQ2 hbtl hVal hcap hpOH hpVH hpOHE hpHE hpOV hpVV hpOVE hpVE hpBT hpCR hpCC hLfit hpEM hpDV hpDE
  dsimp only [traceWallCoordCycleCost]
  let D := List.replicate cap 0
  have hDlen : D.length = cap := List.length_replicate
  have hLpos : 0 < cR.length := hVal.1
  have hcClen : cC.length = cR.length := hVal.2.1.symm
  have h2Q_lt : 2 * Q < 2 ^ w := by
    have : 2 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hQ2
    wr_omega
  let prefV (k : ℕ) := wallCoordCycleV gHV gVV bt Q rInt jInt cR cC k
  let prefE (k : ℕ) := wallCoordCycleE gHV gHE gVV gVE bt eMap Q rInt jInt cR cC k
  let tot := (prefE cR.length).length
  have htot_le : tot ≤ cap := hcap
  have hpref_mono : ∀ a b, a ≤ b → (prefE a).length ≤ (prefE b).length := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    simp only [prefE, wallCoordCycleE, List.range_add, List.flatMap_append, List.length_append]
    wr_omega
  have hpref0V : Assn.free pDV cap = Assn.list pDV (prefV 0 ++ D.drop (prefE 0).length) := by
    simp [Assn.free, prefV, prefE, wallCoordCycleV, wallCoordCycleE, D]
  have hpref0E : Assn.free pDE cap = Assn.list pDE (prefE 0 ++ D.drop (prefE 0).length) := by
    simp [Assn.free, prefE, wallCoordCycleE, D]
  sep_apply hpref0V
  sep_apply hpref0E
  sep_step -- pos := 0
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt,
      pCR, pCC, cR.length, pEM, pDV, pDE, (prefE k).length, k,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     k ≤ cR.length,
     65 * (tot - (prefE k).length) + 260 * (cR.length - k) + 20,
     [Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV, Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE,
      Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gVV, Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gVE,
      Assn.list pBT bt, Assn.list pCR cR, Assn.list pCC cC, Assn.list pEM eMap,
      Assn.list pDV (prefV k ++ D.drop (prefE k).length),
      Assn.list pDE (prefE k ++ D.drop (prefE k).length)]⟩) with st
  · have hk : k < cR.length := by wr_omega
    have hkn : (k + 1) % cR.length < cR.length := Nat.mod_lt _ hLpos
    have hpair := hVal.2.2 k hk
    have hpairNext := hVal.2.2 ((k + 1) % cR.length) hkn
    have hr1_lt : rInt + cR.getD k 0 < Q := hpair.1
    have hc1_lt : jInt + cC.getD k 0 < 2 * Q := hpair.2.1
    have hr2_lt : rInt + cR.getD ((k + 1) % cR.length) 0 < Q := hpairNext.1
    have hc2_lt : jInt + cC.getD ((k + 1) % cR.length) 0 < 2 * Q := hpairNext.2.1
    have hlenV_eq : (prefV k).length = (prefE k).length := wallCoordCycleV_length_eq hVal (by wr_omega)
    have hcurV_len : (prefV k ++ D.drop (prefE k).length).length = cap := by
      have := hpref_mono k cR.length (by wr_omega)
      simp [hlenV_eq, hDlen]; wr_omega
    have hcurE_len : (prefE k ++ D.drop (prefE k).length).length = cap := by
      have := hpref_mono k cR.length (by wr_omega)
      simp [hDlen]; wr_omega
    have hDV_lt : pDV + (prefV k ++ D.drop (prefE k).length).length < 2 ^ w := by wr_omega
    have hDE_lt : pDE + (prefE k ++ D.drop (prefE k).length).length < 2 ^ w := by wr_omega
    have hr1_eq : cR[k]'hk = cR.getD k 0 := (List.getD_eq_getElem _ _ hk).symm
    have hc1_eq : cC[k]'(by wr_omega) = cC.getD k 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hr2_eq : cR[(k + 1) % cR.length]'hkn = cR.getD ((k + 1) % cR.length) 0 :=
      (List.getD_eq_getElem _ _ hkn).symm
    have hc2_eq : cC[(k + 1) % cR.length]'(by wr_omega) = cC.getD ((k + 1) % cR.length) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hsuccV : prefV (k + 1) = prefV k ++ wallPairSegV gHV gVV bt Q
        (rInt + cR.getD k 0) (jInt + cC.getD k 0)
        (rInt + cR.getD ((k + 1) % cR.length) 0) (jInt + cC.getD ((k + 1) % cR.length) 0) := by
      simp [prefV, wallCoordCycleV, wallStepSegV, List.range_succ, List.flatMap_append]
    have hsuccE : prefE (k + 1) = prefE k ++ wallPairSegE gHV gHE gVV gVE bt eMap Q
        (rInt + cR.getD k 0) (jInt + cC.getD k 0)
        (rInt + cR.getD ((k + 1) % cR.length) 0) (jInt + cC.getD ((k + 1) % cR.length) 0) := by
      simp [prefE, wallCoordCycleE, wallStepSegE, List.range_succ, List.flatMap_append]
    have hseg_len_eq := wallPairSegV_length_eq (bt := bt) hpair
    have hlen_succE : (prefE (k + 1)).length = (prefE k).length +
        (wallPairSegE gHV gHE gVV gVE bt eMap Q
          (rInt + cR.getD k 0) (jInt + cC.getD k 0)
          (rInt + cR.getD ((k + 1) % cR.length) 0) (jInt + cC.getD ((k + 1) % cR.length) 0)).length := by
      rw [hsuccE, List.length_append]
    have hnext_le : (prefE (k + 1)).length ≤ tot := hpref_mono (k + 1) cR.length (by wr_omega)
    have hposV_le : (prefE k).length +
        (wallPairSegE gHV gHE gVV gVE bt eMap Q
          (rInt + cR.getD k 0) (jInt + cC.getD k 0)
          (rInt + cR.getD ((k + 1) % cR.length) 0) (jInt + cC.getD ((k + 1) % cR.length) 0)).length ≤
        (prefV k ++ D.drop (prefE k).length).length := by wr_omega
    have hposE_le : (prefE k).length +
        (wallPairSegE gHV gHE gVV gVE bt eMap Q
          (rInt + cR.getD k 0) (jInt + cC.getD k 0)
          (rInt + cR.getD ((k + 1) % cR.length) 0) (jInt + cC.getD ((k + 1) % cR.length) 0)).length ≤
        (prefE k ++ D.drop (prefE k).length).length := by wr_omega
    have happV_eq := append_seg_prefix (D := D) (pref := prefV k)
      (seg := wallPairSegV gHV gVV bt Q (rInt + cR.getD k 0) (jInt + cC.getD k 0)
        (rInt + cR.getD ((k + 1) % cR.length) 0) (jInt + cC.getD ((k + 1) % cR.length) 0))
      (by rw [hlenV_eq, hseg_len_eq, hDlen]; wr_omega)
    rw [hlenV_eq, hseg_len_eq] at happV_eq
    have happE_eq := append_seg_prefix (D := D) (pref := prefE k)
      (seg := wallPairSegE gHV gHE gVV gVE bt eMap Q (rInt + cR.getD k 0) (jInt + cC.getD k 0)
        (rInt + cR.getD ((k + 1) % cR.length) 0) (jInt + cC.getD ((k + 1) % cR.length) 0))
      (by rw [hDlen]; wr_omega)
    sep_step; try subst r1
    sep_step; try subst c1
    sep_step; try subst kn
    sep_step; try subst r2
    sep_step; try subst c2
    simp only [hr1_eq, hc1_eq, hr2_eq, hc2_eq]
    sep_step from (gHV, gHE, gVV, gVE, bt, Q, rInt + cR.getD k 0, jInt + cC.getD k 0,
      rInt + cR.getD ((k + 1) % cR.length) 0, jInt + cC.getD ((k + 1) % cR.length) 0, eMap,
      prefV k ++ D.drop (prefE k).length, prefE k ++ D.drop (prefE k).length, (prefE k).length)
    try subst pos
    rw [happV_eq, ← hsuccV, happE_eq, ← hsuccE, ← hlen_succE]
    sep_step -- kn := 0
    · dsimp only [appendWallCoordEdgeCost]; clear * - hlen_succE hnext_le hk; wr_omega
  · -- Post-loop: split free tails and return pos
    have hlen_fin : (prefV cR.length).length = tot := wallCoordCycleV_length_eq hVal le_rfl
    have hsplitV : Assn.list pDV (prefV cR.length ++ D.drop tot) =
        Assn.list pDV (prefV cR.length) * Assn.free (pDV + (prefV cR.length).length) (cap - (prefV cR.length).length) := by
      rw [← hlen_fin, Assn.list_append, List.drop_replicate]; rfl
    have hsplitE : Assn.list pDE (prefE cR.length ++ D.drop tot) =
        Assn.list pDE (prefE cR.length) * Assn.free (pDE + (prefE cR.length).length) (cap - (prefE cR.length).length) := by
      rw [Assn.list_append, List.drop_replicate]; rfl
    sep_apply hsplitV
    sep_apply hsplitE
    sep_step -- return pos
  · clear * -; dsimp only [prefE, wallCoordCycleE, tot]; simp; wr_omega

end MinorDecomp.Wall
