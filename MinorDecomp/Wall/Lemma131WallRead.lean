module

public import MinorDecomp.Wall.Lemma131WallSlice
import MinorDecomp.Wram.FastArithHook

/-!
# Wall Edge-Path Reading Procedures for Lemma 13.1

This file provides verified Word-RAM procedures for reading oriented subdivided edge-paths from a
wall CSR encoding `(oh, vh, ohe, hE, ov, vv, ove, vE, bt)` and remapping their `G`-edges through
`gEdgeToComp` (`eMap`), used in the Word-RAM algorithm for **Lemma 13.1** (`lem:wall-state`,
Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

* `appendOrientedSeg`: copies the `dropLast` vertices and `eMap`-remapped edges of a single
  subdivided edge-path (forward or reversed according to whether its first vertex equals `startV`)
  into output buffers `(dstV, dstE)` at offset `pos`, in `O(lenE + 1)` steps.
* `appendHorizEdge`: looks up the horizontal edge-path between `(row, col1)` and `(row, col2)`
  (`|col1 - col2| = 1`) in `(oh, vh, ohe, hE, bt)` and delegates to `appendOrientedSeg`.
* `appendVertEdge`: looks up the vertical edge-path between `(row1, col)` and `(row2, col)`
  (`|row1 - row2| = 1`) in `(ov, vv, ove, vE, bt)` and delegates to `appendOrientedSeg`.
* `readCoreEdge`: reads the first edge of the oriented horizontal edge-path `(row, col) → (row, col + 1)`
  (used at layer `σ + 7` of `B` to determine `i_core = edgeToCell[eMap[e₀]]` in `O(1)` steps).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp.Wall

/-! ## 1. Pure oriented segment helpers -/

/-- Oriented `dropLast` vertex sequence of a subdivided edge-path `pv` starting at `startV`. -/
def orientSegV (pv : List ℕ) (startV : ℕ) : List ℕ :=
  (if pv.headD 0 = startV then pv else pv.reverse).dropLast

/-- Oriented `eMap`-remapped edge sequence of a subdivided edge-path `(pv, pe)` starting at `startV`. -/
def orientSegE (pv pe eMap : List ℕ) (startV : ℕ) : List ℕ :=
  (if pv.headD 0 = startV then pe else pe.reverse).map fun e => eMap.getD e 0

lemma orientSegV_length {pv : List ℕ} {startV lenE : ℕ} (hlen : pv.length = lenE + 1) :
    (orientSegV pv startV).length = lenE := by
  unfold orientSegV
  split_ifs <;> simp [hlen]

lemma orientSegE_length {pv pe eMap : List ℕ} {startV lenE : ℕ} (hlen : pe.length = lenE) :
    (orientSegE pv pe eMap startV).length = lenE := by
  unfold orientSegE
  split_ifs <;> simp [hlen]

lemma orientSegV_eq_path {P : Path} {startV : ℕ} :
    orientSegV P.verts startV = (if P.first = startV then P else P.rev).verts.dropLast := by
  unfold orientSegV Path.first
  split_ifs <;> rfl

lemma orientSegE_eq_path {P : Path} {eMap : List ℕ} {startV : ℕ} :
    orientSegE P.verts P.edges eMap startV =
      (if P.first = startV then P else P.rev).edges.map (fun e => eMap.getD e 0) := by
  unfold orientSegE Path.first
  split_ifs <;> rfl

private lemma list_set_take_seg {D seg : List ℕ} {pos t : ℕ}
    (hpos : pos + seg.length ≤ D.length) (ht : t < seg.length) :
    (D.take pos ++ seg.take t ++ D.drop (pos + t)).set (pos + t) (seg[t]'ht) =
      D.take pos ++ seg.take (t + 1) ++ D.drop (pos + (t + 1)) := by
  have h1 : (D.take pos).length = pos := List.length_take_of_le (by wr_omega)
  have h2 : (seg.take t).length = t := List.length_take_of_le (by wr_omega)
  have hlen12 : (D.take pos ++ seg.take t).length = pos + t := by simp [h1, h2]
  have hdrop_ne : D.drop (pos + t) ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp at this; wr_omega
  have hdrop_cons : D.drop (pos + t) = D[pos + t]'(by wr_omega) :: D.drop (pos + (t + 1)) := by
    rw [List.drop_eq_getElem_cons (by wr_omega)]; rfl
  rw [List.set_append, if_neg (by rw [hlen12]; wr_omega), hlen12, Nat.sub_self,
      hdrop_cons, List.set_cons_zero]
  simp only [List.append_assoc]
  congr 1
  rw [List.take_succ_eq_append_getElem ht, List.append_assoc, List.singleton_append]

private lemma targets_drop_take_len {srcN u : ℕ} {g : ℕ → List ℕ} (hu : u < srcN) :
    ((targets srcN g).drop (start g u)).take (g u).length = g u := by
  apply List.ext_getElem
  · have hlen := length_targets srcN g
    have hmo := start_mono g (show u + 1 ≤ srcN by wr_omega)
    rw [start_succ] at hmo
    simp [hlen]; wr_omega
  · intro r h1 h2
    have hlt : start g u + r < (targets srcN g).length := by
      rw [length_targets]
      have hmo := start_mono g (show u + 1 ≤ srcN by wr_omega)
      rw [start_succ] at hmo; wr_omega
    simp only [List.getElem_take, List.getElem_drop]
    have hgd := targets_getD (n := srcN) (G := g) hu h2
    rwa [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ h2] at hgd

private lemma targets_drop_take_add_one {srcN u len : ℕ} {g : ℕ → List ℕ}
    (hu : u < srcN) (hlen : (g u).length = len + 1) :
    ((targets srcN g).drop (start g u)).take (len + 1) = g u := by
  rw [← hlen]; exact targets_drop_take_len hu

/-! ## 2. `appendOrientedSeg`: orient and remap one subdivided edge-path -/

/-- Word-RAM procedure `appendOrientedSeg`: appends the oriented `dropLast` vertices and
`eMap`-remapped edges of a single edge-path slice `(srcV[loV..loV+lenE], srcE[loE..loE+lenE-1])`
into `(dstV, dstE)` starting at `pos`, returning `pos + lenE`. -/
wram_def appendOrientedSeg (srcV, srcE, loV, loE, lenE, startV, eMap, dstV, dstE, pos) {
  if mem[srcV + loV] == startV {
    for t in 0 .. lenE {
      mem[dstV + pos + t] := mem[srcV + loV + t]
      e := mem[srcE + loE + t]
      mem[dstE + pos + t] := mem[eMap + e]
    }
  } else {
    for t in 0 .. lenE {
      mem[dstV + pos + t] := mem[srcV + loV + lenE - t]
      e := mem[srcE + loE + lenE - 1 - t]
      mem[dstE + pos + t] := mem[eMap + e]
    }
  }
  return pos + lenE
}

/-- Specification of `appendOrientedSeg`. -/
def appendOrientedSegSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (srcV, srcE, loV, loE, lenE, startV, eMap, dstV, dstE, pos) args =>
    ⨆ (pSV : ℕ) (pSE : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pSV, pSE, loV, loE, lenE, startV, pEM, pDV, pDE, pos] ∧
        loV + lenE + 1 ≤ srcV.length ∧
        loE + lenE ≤ srcE.length ∧
        pos + lenE ≤ dstV.length ∧
        pos + lenE ≤ dstE.length ∧
        (∀ t < lenE, srcE.getD (loE + t) 0 < eMap.length) ∧
        pSV + srcV.length < 2 ^ w ∧
        pSE + srcE.length < 2 ^ w ∧
        pEM + eMap.length < 2 ^ w ∧
        pDV + dstV.length < 2 ^ w ∧
        pDE + dstE.length < 2 ^ w ∧
        startV < 2 ^ w⌝ *
      Assn.list pSV srcV * Assn.list pSE srcE * Assn.list pEM eMap *
      Assn.list pDV dstV * Assn.list pDE dstE
  post := fun (srcV, srcE, loV, loE, lenE, startV, eMap, dstV, dstE, pos) args ret =>
    let pv := (srcV.drop loV).take (lenE + 1)
    let pe := (srcE.drop loE).take lenE
    let segV := orientSegV pv startV
    let segE := orientSegE pv pe eMap startV
    ⨆ (pSV : ℕ) (pSE : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pSV, pSE, loV, loE, lenE, startV, pEM, pDV, pDE, pos] ∧
        ret = pos + lenE⌝ *
      Assn.list pSV srcV * Assn.list pSE srcE * Assn.list pEM eMap *
      Assn.list pDV (dstV.take pos ++ segV ++ dstV.drop (pos + lenE)) *
      Assn.list pDE (dstE.take pos ++ segE ++ dstE.drop (pos + lenE))

/-- Explicit linear step bound for `appendOrientedSeg`. -/
def appendOrientedSegCost (lenE : ℕ) : ℕ := 65 * lenE + 50

theorem appendOrientedSeg_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some appendOrientedSeg) :
    Meets w p f ((appendOrientedSegSpec w).withCost fun x _ => appendOrientedSegCost x.2.2.2.2.1) := by
  sep_enter ⟨srcV, srcE, loV, loE, lenE, startV, eMap, dstV, dstE, pos⟩ with
    hloV hloE hposV hposE heLt hpSV hpSE hpEM hpDV hpDE hstart
  dsimp only [appendOrientedSegCost]
  let pv := (srcV.drop loV).take (lenE + 1)
  let pe := (srcE.drop loE).take lenE
  let segV := orientSegV pv startV
  let segE := orientSegE pv pe eMap startV
  have hpv_len : pv.length = lenE + 1 := by simp [pv]; wr_omega
  have hpe_len : pe.length = lenE := by simp [pe]; wr_omega
  have hsegV_len : segV.length = lenE := orientSegV_length hpv_len
  have hsegE_len : segE.length = lenE := orientSegE_length hpe_len
  have hpv_head : pv.headD 0 = srcV[loV]'(by wr_omega) := by
    have h0 : 0 < pv.length := by wr_omega
    rw [List.headD_eq_getD, List.getD_eq_getElem _ _ h0]
    simp [pv]
  have heLt' : ∀ t (ht : t < lenE), srcE[loE + t]'(by wr_omega) < eMap.length := by
    intro t ht
    have := heLt t ht
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hinitV : dstV = dstV.take pos ++ segV.take 0 ++ dstV.drop (pos + 0) := by
    simp [List.take_append_drop]
  have hinitE : dstE = dstE.take pos ++ segE.take 0 ++ dstE.drop (pos + 0) := by
    simp [List.take_append_drop]
  sep_step -- if mem[srcV + loV] == startV
  · -- Forward branch: srcV[loV] = startV
    have hfwd : pv.headD 0 = startV := by rw [hpv_head]; wr_omega
    have hsegV_get : ∀ t (ht : t < lenE), segV[t]'(by wr_omega) = srcV[loV + t]'(by wr_omega) := by
      intro t ht
      simp only [segV, orientSegV, hfwd, ↓reduceIte, List.getElem_dropLast, pv,
        List.getElem_take, List.getElem_drop]
    have hsegE_get : ∀ t (ht : t < lenE),
        segE[t]'(by wr_omega) = eMap[srcE[loE + t]'(by wr_omega)]'(heLt' t ht) := by
      intro t ht
      simp only [segE, orientSegE, hfwd, ↓reduceIte, List.getElem_map, pe,
        List.getElem_take, List.getElem_drop]
      exact List.getD_eq_getElem _ _ (heLt' t ht)
    sep_for (fun t (e_t : ℕ) =>
      ⟨[pSV, pSE, loV, loE, lenE, startV, pEM, pDV, pDE, pos, t, e_t],
       t ≤ lenE,
       50 * (lenE - t) + 15,
       [Assn.list pSV srcV, Assn.list pSE srcE, Assn.list pEM eMap,
        Assn.list pDV (dstV.take pos ++ segV.take t ++ dstV.drop (pos + t)),
        Assn.list pDE (dstE.take pos ++ segE.take t ++ dstE.drop (pos + t))]⟩) with e_t
    · have hcurV : (dstV.take pos ++ segV.take t ++ dstV.drop (pos + t)).length = dstV.length := by
        simp [hsegV_len]; wr_omega
      have hcurE : (dstE.take pos ++ segE.take t ++ dstE.drop (pos + t)).length = dstE.length := by
        simp [hsegE_len]; wr_omega
      have hsetV := list_set_take_seg (D := dstV) (seg := segV) (pos := pos) (t := t)
        (by wr_omega) (by wr_omega)
      have hsetE := list_set_take_seg (D := dstE) (seg := segE) (pos := pos) (t := t)
        (by wr_omega) (by wr_omega)
      have hgv := hsegV_get t (by wr_omega)
      have hge := hsegE_get t (by wr_omega)
      have he_lt := heLt' t (by wr_omega)
      sep_step -- mem[dstV + pos + t] := mem[srcV + loV + t]
      rw [← hgv, hsetV]
      sep_step; subst e -- e := mem[srcE + loE + t]
      sep_step -- mem[dstE + pos + t] := mem[eMap + e]
      rw [← hge, hsetE]
    · rw [List.take_of_length_le (le_of_eq hsegV_len), List.take_of_length_le (le_of_eq hsegE_len)]
      sep_run
  · -- Reversed branch: srcV[loV] ≠ startV
    have hrev : pv.headD 0 ≠ startV := by rw [hpv_head]; wr_omega
    have hsegV_get : ∀ t (ht : t < lenE), segV[t]'(by wr_omega) = srcV[loV + lenE - t]'(by wr_omega) := by
      intro t ht
      simp only [segV, orientSegV, hrev, ↓reduceIte, List.getElem_dropLast, List.getElem_reverse,
        hpv_len, pv, List.getElem_take, List.getElem_drop]
      congr 1; wr_omega
    have hrev_lt : ∀ t (ht : t < lenE), srcE[loE + lenE - 1 - t]'(by wr_omega) < eMap.length := by
      intro t ht
      have h1 := heLt' (lenE - 1 - t) (by wr_omega)
      have heq : loE + (lenE - 1 - t) = loE + lenE - 1 - t := by wr_omega
      simpa [heq] using h1
    have hsegE_get : ∀ t (ht : t < lenE),
        segE[t]'(by wr_omega) = eMap[srcE[loE + lenE - 1 - t]'(by wr_omega)]'(hrev_lt t ht) := by
      intro t ht
      simp only [segE, orientSegE, hrev, ↓reduceIte, List.getElem_map, List.getElem_reverse,
        hpe_len, pe, List.getElem_take, List.getElem_drop]
      have heq : loE + (lenE - 1 - t) = loE + lenE - 1 - t := by wr_omega
      simp only [heq]
      exact List.getD_eq_getElem _ _ (hrev_lt t ht)
    sep_for (fun t (e_t : ℕ) =>
      ⟨[pSV, pSE, loV, loE, lenE, startV, pEM, pDV, pDE, pos, t, e_t],
       t ≤ lenE,
       50 * (lenE - t) + 15,
       [Assn.list pSV srcV, Assn.list pSE srcE, Assn.list pEM eMap,
        Assn.list pDV (dstV.take pos ++ segV.take t ++ dstV.drop (pos + t)),
        Assn.list pDE (dstE.take pos ++ segE.take t ++ dstE.drop (pos + t))]⟩) with e_t
    · have hcurV : (dstV.take pos ++ segV.take t ++ dstV.drop (pos + t)).length = dstV.length := by
        simp [hsegV_len]; wr_omega
      have hcurE : (dstE.take pos ++ segE.take t ++ dstE.drop (pos + t)).length = dstE.length := by
        simp [hsegE_len]; wr_omega
      have hsetV := list_set_take_seg (D := dstV) (seg := segV) (pos := pos) (t := t)
        (by wr_omega) (by wr_omega)
      have hsetE := list_set_take_seg (D := dstE) (seg := segE) (pos := pos) (t := t)
        (by wr_omega) (by wr_omega)
      have hgv := hsegV_get t (by wr_omega)
      have hge := hsegE_get t (by wr_omega)
      have he_lt' := hrev_lt t (by wr_omega)
      have haddrV : pSV + loV + lenE - t = pSV + (loV + lenE - t) := by wr_omega
      have haddrE : pSE + loE + lenE - 1 - t = pSE + (loE + lenE - 1 - t) := by wr_omega
      sep_step -- mem[dstV + pos + t] := mem[srcV + loV + lenE - t]
      rw [← hgv, hsetV]
      sep_step; subst e -- e := mem[srcE + loE + lenE - 1 - t]
      sep_step -- mem[dstE + pos + t] := mem[eMap + e]
      rw [← hge, hsetE]
    · rw [List.take_of_length_le (le_of_eq hsegV_len), List.take_of_length_le (le_of_eq hsegE_len)]
      sep_run

/-! ## 3. `appendHorizEdge` and `appendVertEdge` -/

/-- Word-RAM procedure `appendHorizEdge`: looks up horizontal wall edge-path
`(row, cMin) ↔ (row, cMin + 1)` oriented from `(row, startCol)` and delegates to `appP`
(`appendOrientedSeg`). -/
wram_def appendHorizEdge (appP : ℕ)
    (oh, vh, ohe, hE, bt, Q, row, cMin, startCol, eMap, dstV, dstE, pos) {
  wH := 2 * Q - 1
  eIdx := row * wH + cMin
  loV := mem[oh + eIdx]
  loE := mem[ohe + eIdx]
  hiE := mem[ohe + eIdx + 1]
  lenE := hiE - loE
  startV := mem[bt + row * (2 * Q) + startCol]
  pos := appP(vh, hE, loV, loE, lenE, startV, eMap, dstV, dstE, pos)
  return pos
}

/-- Specification of `appendHorizEdge`. -/
def appendHorizEdgeSpec (w : ℕ) :
    Spec ((ℕ → List ℕ) × (ℕ → List ℕ) × List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (gV, gE, bt, Q, row, cMin, startCol, eMap, dstV, dstE, pos) args =>
    let eIdx := row * (2 * Q - 1) + cMin
    let lenE := (gE eIdx).length
    ⨆ (pOH : ℕ) (pVH : ℕ) (pOHE : ℕ) (pHE : ℕ) (pBT : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pOH, pVH, pOHE, pHE, pBT, Q, row, cMin, startCol, pEM, pDV, pDE, pos] ∧
        2 ≤ Q ∧ row < Q ∧ cMin < 2 * Q - 1 ∧ startCol < 2 * Q ∧
        bt.length = Q * (2 * Q) ∧
        (gV eIdx).length = lenE + 1 ∧
        pos + lenE ≤ dstV.length ∧
        pos + lenE ≤ dstE.length ∧
        (∀ t (ht : t < lenE), (gE eIdx)[t]'ht < eMap.length) ∧
        pOH + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pVH + start gV (Q * (2 * Q - 1)) < 2 ^ w ∧
        pOHE + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pHE + start gE (Q * (2 * Q - 1)) < 2 ^ w ∧
        pBT + Q * (2 * Q) < 2 ^ w ∧
        pEM + eMap.length < 2 ^ w ∧
        pDV + dstV.length < 2 ^ w ∧
        pDE + dstE.length < 2 ^ w⌝ *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gV *
      Assn.adj pOHE pHE (Q * (2 * Q - 1)) gE *
      Assn.list pBT bt * Assn.list pEM eMap *
      Assn.list pDV dstV * Assn.list pDE dstE
  post := fun (gV, gE, bt, Q, row, cMin, startCol, eMap, dstV, dstE, pos) args ret =>
    let eIdx := row * (2 * Q - 1) + cMin
    let lenE := (gE eIdx).length
    let startV := bt.getD (row * (2 * Q) + startCol) 0
    let segV := orientSegV (gV eIdx) startV
    let segE := orientSegE (gV eIdx) (gE eIdx) eMap startV
    ⨆ (pOH : ℕ) (pVH : ℕ) (pOHE : ℕ) (pHE : ℕ) (pBT : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pOH, pVH, pOHE, pHE, pBT, Q, row, cMin, startCol, pEM, pDV, pDE, pos] ∧
        ret = pos + lenE⌝ *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gV *
      Assn.adj pOHE pHE (Q * (2 * Q - 1)) gE *
      Assn.list pBT bt * Assn.list pEM eMap *
      Assn.list pDV (dstV.take pos ++ segV ++ dstV.drop (pos + lenE)) *
      Assn.list pDE (dstE.take pos ++ segE ++ dstE.drop (pos + lenE))

/-- Explicit linear step bound for `appendHorizEdge`. -/
def appendHorizEdgeCost (lenE : ℕ) : ℕ := 65 * lenE + 150

theorem appendHorizEdge_meets {w : ℕ} {p : Program} {f appP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (appendHorizEdge appP))
    (happ : Meets w p appP ((appendOrientedSegSpec w).withCost fun x _ =>
      appendOrientedSegCost x.2.2.2.2.1)) :
    Meets w p f ((appendHorizEdgeSpec w).withCost fun x _ =>
      appendHorizEdgeCost (x.2.1 (x.2.2.2.2.1 * (2 * x.2.2.2.1 - 1) +
        x.2.2.2.2.2.1)).length) := by
  sep_enter ⟨gV, gE, bt, Q, row, cMin, startCol, eMap, dstV, dstE, pos⟩ with
    hQ2 hrow hcMin hstartCol hbtl hgvLen hposV hposE heLt hpOH hpVH hpOHE hpHE hpBT hpEM hpDV hpDE
  dsimp only [appendHorizEdgeCost]
  let nH := Q * (2 * Q - 1)
  let eIdx := row * (2 * Q - 1) + cMin
  let lenE := (gE eIdx).length
  have heIdx_lt : eIdx < nH := by
    have h1 : (row + 1) * (2 * Q - 1) ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (row + 1) * (2 * Q - 1) = row * (2 * Q - 1) + (2 * Q - 1) := by ring
    wr_omega
  have hbtIdx_lt : row * (2 * Q) + startCol < bt.length := by
    rw [hbtl]
    have h1 : (row + 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (row + 1) * (2 * Q) = row * (2 * Q) + 2 * Q := by ring
    wr_omega
  have hOlenV : (offsets nH gV).length = nH + 1 := length_offsets nH gV
  have hOlenE : (offsets nH gE).length = nH + 1 := length_offsets nH gE
  have hBlenV : (targets nH gV).length = start gV nH := length_targets nH gV
  have hBlenE : (targets nH gE).length = start gE nH := length_targets nH gE
  have hstV_le : start gV eIdx + lenE + 1 ≤ start gV nH := by
    have := start_mono gV (show eIdx + 1 ≤ nH by wr_omega)
    rw [start_succ, hgvLen] at this; wr_omega
  have hstE_le : start gE eIdx + lenE ≤ start gE nH := by
    have := start_mono gE (show eIdx + 1 ≤ nH by wr_omega)
    rw [start_succ] at this; exact this
  have hloV_eq : (offsets nH gV)[eIdx]'(by wr_omega) = start gV eIdx := by
    have := offsets_getD (n := nH) gV (by wr_omega : eIdx ≤ nH)
    rwa [List.getD_eq_getElem] at this
  have hloE_eq : (offsets nH gE)[eIdx]'(by wr_omega) = start gE eIdx := by
    have := offsets_getD (n := nH) gE (by wr_omega : eIdx ≤ nH)
    rwa [List.getD_eq_getElem] at this
  have hhiE_eq : (offsets nH gE)[eIdx + 1]'(by wr_omega) = start gE eIdx + lenE := by
    have := offsets_getD (n := nH) gE (by wr_omega : eIdx + 1 ≤ nH)
    rw [List.getD_eq_getElem, start_succ] at this; exact this
  have hsegV_eq : ((targets nH gV).drop (start gV eIdx)).take (lenE + 1) = gV eIdx :=
    targets_drop_take_add_one heIdx_lt hgvLen
  have hsegE_eq : ((targets nH gE).drop (start gE eIdx)).take lenE = gE eIdx :=
    targets_drop_take_len heIdx_lt
  have hsrcE_lt : ∀ t < lenE, (targets nH gE).getD (start gE eIdx + t) 0 < eMap.length := by
    intro t ht
    have hgd := targets_getD (n := nH) (G := gE) heIdx_lt ht
    rw [hgd, List.getD_eq_getElem _ _ ht]; exact heLt t ht
  have hbt_get : bt[row * (2 * Q) + startCol]'hbtIdx_lt = bt.getD (row * (2 * Q) + startCol) 0 :=
    (List.getD_eq_getElem _ _ hbtIdx_lt).symm
  have h2Q_lt : 2 * Q < 2 ^ w := by
    have : 2 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hQ2
    wr_omega
  have hpVH' : pVH + start gV nH < 2 ^ w := hpVH
  have hpHE' : pHE + start gE nH < 2 ^ w := hpHE
  have hadjV : Assn.adj pOH pVH nH gV =
      Assn.list pOH (offsets nH gV) * Assn.list pVH (targets nH gV) := rfl
  have hadjE : Assn.adj pOHE pHE nH gE =
      Assn.list pOHE (offsets nH gE) * Assn.list pHE (targets nH gE) := rfl
  sep_apply hadjV
  sep_apply hadjE
  sep_step; subst wH -- wH := 2 * Q - 1
  sep_step; subst eIdx_1 -- eIdx := row * wH + cMin
  sep_step; subst loV; rw [hloV_eq]
  sep_step; subst loE; rw [hloE_eq]
  sep_step; subst hiE; rw [hhiE_eq]
  sep_step; subst lenE_1; rw [Nat.add_sub_cancel_left]
  sep_step; subst startV; rw [hbt_get]
  sep_step -- appP
  rw [hsegV_eq, hsegE_eq]
  sep_step -- return pos
  simp only [Assn.adj]
  sep_entail
  clear * -; dsimp only [appendOrientedSegCost, lenE, eIdx]; wr_omega

/-- Word-RAM procedure `appendVertEdge`: looks up vertical wall edge-path
`(rMin, col) ↔ (rMin + 1, col)` oriented from `(startRow, col)` and delegates to `appP`
(`appendOrientedSeg`). -/
wram_def appendVertEdge (appP : ℕ)
    (ov, vv, ove, vE, bt, Q, rMin, startRow, col, eMap, dstV, dstE, pos) {
  wV := 2 * Q
  eIdx := rMin * wV + col
  loV := mem[ov + eIdx]
  loE := mem[ove + eIdx]
  hiE := mem[ove + eIdx + 1]
  lenE := hiE - loE
  startV := mem[bt + startRow * wV + col]
  pos := appP(vv, vE, loV, loE, lenE, startV, eMap, dstV, dstE, pos)
  return pos
}

/-- Specification of `appendVertEdge`. -/
def appendVertEdgeSpec (w : ℕ) :
    Spec ((ℕ → List ℕ) × (ℕ → List ℕ) × List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (gV, gE, bt, Q, rMin, startRow, col, eMap, dstV, dstE, pos) args =>
    let eIdx := rMin * (2 * Q) + col
    let lenE := (gE eIdx).length
    ⨆ (pOV : ℕ) (pVV : ℕ) (pOVE : ℕ) (pVE : ℕ) (pBT : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pOV, pVV, pOVE, pVE, pBT, Q, rMin, startRow, col, pEM, pDV, pDE, pos] ∧
        2 ≤ Q ∧ rMin < Q - 1 ∧ startRow < Q ∧ col < 2 * Q ∧
        bt.length = Q * (2 * Q) ∧
        (gV eIdx).length = lenE + 1 ∧
        pos + lenE ≤ dstV.length ∧
        pos + lenE ≤ dstE.length ∧
        (∀ t (ht : t < lenE), (gE eIdx)[t]'ht < eMap.length) ∧
        pOV + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        pVV + start gV ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        pOVE + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        pVE + start gE ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        pBT + Q * (2 * Q) < 2 ^ w ∧
        pEM + eMap.length < 2 ^ w ∧
        pDV + dstV.length < 2 ^ w ∧
        pDE + dstE.length < 2 ^ w⌝ *
      Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gV *
      Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gE *
      Assn.list pBT bt * Assn.list pEM eMap *
      Assn.list pDV dstV * Assn.list pDE dstE
  post := fun (gV, gE, bt, Q, rMin, startRow, col, eMap, dstV, dstE, pos) args ret =>
    let eIdx := rMin * (2 * Q) + col
    let lenE := (gE eIdx).length
    let startV := bt.getD (startRow * (2 * Q) + col) 0
    let segV := orientSegV (gV eIdx) startV
    let segE := orientSegE (gV eIdx) (gE eIdx) eMap startV
    ⨆ (pOV : ℕ) (pVV : ℕ) (pOVE : ℕ) (pVE : ℕ) (pBT : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pOV, pVV, pOVE, pVE, pBT, Q, rMin, startRow, col, pEM, pDV, pDE, pos] ∧
        ret = pos + lenE⌝ *
      Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gV *
      Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gE *
      Assn.list pBT bt * Assn.list pEM eMap *
      Assn.list pDV (dstV.take pos ++ segV ++ dstV.drop (pos + lenE)) *
      Assn.list pDE (dstE.take pos ++ segE ++ dstE.drop (pos + lenE))

/-- Explicit linear step bound for `appendVertEdge`. -/
def appendVertEdgeCost (lenE : ℕ) : ℕ := 65 * lenE + 150

theorem appendVertEdge_meets {w : ℕ} {p : Program} {f appP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (appendVertEdge appP))
    (happ : Meets w p appP ((appendOrientedSegSpec w).withCost fun x _ =>
      appendOrientedSegCost x.2.2.2.2.1)) :
    Meets w p f ((appendVertEdgeSpec w).withCost fun x _ =>
      appendVertEdgeCost (x.2.1 (x.2.2.2.2.1 * (2 * x.2.2.2.1) +
        x.2.2.2.2.2.2.1)).length) := by
  sep_enter ⟨gV, gE, bt, Q, rMin, startRow, col, eMap, dstV, dstE, pos⟩ with
    hQ2 hrMin hstartRow hcol hbtl hgvLen hposV hposE heLt hpOV hpVV hpOVE hpVE hpBT hpEM hpDV hpDE
  dsimp only [appendVertEdgeCost]
  let nV := (Q - 1) * (2 * Q)
  let eIdx := rMin * (2 * Q) + col
  let lenE := (gE eIdx).length
  have heIdx_lt : eIdx < nV := by
    have h1 : (rMin + 1) * (2 * Q) ≤ (Q - 1) * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (rMin + 1) * (2 * Q) = rMin * (2 * Q) + 2 * Q := by ring
    wr_omega
  have hbtIdx_lt : startRow * (2 * Q) + col < bt.length := by
    rw [hbtl]
    have h1 : (startRow + 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (startRow + 1) * (2 * Q) = startRow * (2 * Q) + 2 * Q := by ring
    wr_omega
  have hOlenV : (offsets nV gV).length = nV + 1 := length_offsets nV gV
  have hOlenE : (offsets nV gE).length = nV + 1 := length_offsets nV gE
  have hBlenV : (targets nV gV).length = start gV nV := length_targets nV gV
  have hBlenE : (targets nV gE).length = start gE nV := length_targets nV gE
  have hstV_le : start gV eIdx + lenE + 1 ≤ start gV nV := by
    have := start_mono gV (show eIdx + 1 ≤ nV by wr_omega)
    rw [start_succ, hgvLen] at this; wr_omega
  have hstE_le : start gE eIdx + lenE ≤ start gE nV := by
    have := start_mono gE (show eIdx + 1 ≤ nV by wr_omega)
    rw [start_succ] at this; exact this
  have hloV_eq : (offsets nV gV)[eIdx]'(by wr_omega) = start gV eIdx := by
    have := offsets_getD (n := nV) gV (by wr_omega : eIdx ≤ nV)
    rwa [List.getD_eq_getElem] at this
  have hloE_eq : (offsets nV gE)[eIdx]'(by wr_omega) = start gE eIdx := by
    have := offsets_getD (n := nV) gE (by wr_omega : eIdx ≤ nV)
    rwa [List.getD_eq_getElem] at this
  have hhiE_eq : (offsets nV gE)[eIdx + 1]'(by wr_omega) = start gE eIdx + lenE := by
    have := offsets_getD (n := nV) gE (by wr_omega : eIdx + 1 ≤ nV)
    rw [List.getD_eq_getElem, start_succ] at this; exact this
  have hsegV_eq : ((targets nV gV).drop (start gV eIdx)).take (lenE + 1) = gV eIdx :=
    targets_drop_take_add_one heIdx_lt hgvLen
  have hsegE_eq : ((targets nV gE).drop (start gE eIdx)).take lenE = gE eIdx :=
    targets_drop_take_len heIdx_lt
  have hsrcE_lt : ∀ t < lenE, (targets nV gE).getD (start gE eIdx + t) 0 < eMap.length := by
    intro t ht
    have hgd := targets_getD (n := nV) (G := gE) heIdx_lt ht
    rw [hgd, List.getD_eq_getElem _ _ ht]; exact heLt t ht
  have hbt_get : bt[startRow * (2 * Q) + col]'hbtIdx_lt = bt.getD (startRow * (2 * Q) + col) 0 :=
    (List.getD_eq_getElem _ _ hbtIdx_lt).symm
  have h2Q_lt : 2 * Q < 2 ^ w := by
    have : 2 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hQ2
    wr_omega
  have hpVV' : pVV + start gV nV < 2 ^ w := hpVV
  have hpVE' : pVE + start gE nV < 2 ^ w := hpVE
  have hadjV : Assn.adj pOV pVV nV gV =
      Assn.list pOV (offsets nV gV) * Assn.list pVV (targets nV gV) := rfl
  have hadjE : Assn.adj pOVE pVE nV gE =
      Assn.list pOVE (offsets nV gE) * Assn.list pVE (targets nV gE) := rfl
  sep_apply hadjV
  sep_apply hadjE
  sep_step -- wV := 2 * Q
  sep_step; subst eIdx_1 -- eIdx := rMin * wV + col
  sep_step; subst loV; rw [hloV_eq]
  sep_step; subst loE; rw [hloE_eq]
  sep_step; subst hiE; rw [hhiE_eq]
  sep_step; subst lenE_1; rw [Nat.add_sub_cancel_left]
  sep_step; subst startV; rw [hbt_get]
  sep_step -- appP
  rw [hsegV_eq, hsegE_eq]
  sep_step -- return pos
  simp only [Assn.adj]
  sep_entail
  clear * -; dsimp only [appendOrientedSegCost, lenE, eIdx]; wr_omega

/-! ## 4. `readCoreEdge`: O(1) lookup of the core cell `i_core` -/

/-- Word-RAM procedure `readCoreEdge`: reads the first edge `e₀` of the oriented horizontal
edge-path from `(row, col)` to `(row, col + 1)` in `W₀`, remaps it through `eMap` (`gEdgeToComp`),
and returns `eToCell[eComp]` in `O(1)` time. -/
wram_def readCoreEdge (oh, vh, ohe, hE, bt, Q, row, col, eMap, eToCell) {
  wH := 2 * Q - 1
  eIdx := row * wH + col
  loV := mem[oh + eIdx]
  loE := mem[ohe + eIdx]
  hiE := mem[ohe + eIdx + 1]
  startV := mem[bt + row * (2 * Q) + col]
  if mem[vh + loV] == startV {
    eG := mem[hE + loE]
  } else {
    eG := mem[hE + hiE - 1]
  }
  eComp := mem[eMap + eG]
  res := mem[eToCell + eComp]
  return res
}

/-- Specification of `readCoreEdge`. -/
def readCoreEdgeSpec (w : ℕ) :
    Spec ((ℕ → List ℕ) × (ℕ → List ℕ) × List ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (gV, gE, bt, Q, row, col, eMap, eToCell) args =>
    let eIdx := row * (2 * Q - 1) + col
    ⨆ (pOH : ℕ) (pVH : ℕ) (pOHE : ℕ) (pHE : ℕ) (pBT : ℕ) (pEM : ℕ) (pEC : ℕ),
      ⌜args = [pOH, pVH, pOHE, pHE, pBT, Q, row, col, pEM, pEC] ∧
        2 ≤ Q ∧ row < Q ∧ col < 2 * Q - 1 ∧
        bt.length = Q * (2 * Q) ∧
        0 < (gE eIdx).length ∧
        (gV eIdx).length = (gE eIdx).length + 1 ∧
        (∀ e ∈ gE eIdx, e < eMap.length ∧ eMap.getD e 0 < eToCell.length) ∧
        pOH + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pVH + start gV (Q * (2 * Q - 1)) < 2 ^ w ∧
        pOHE + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pHE + start gE (Q * (2 * Q - 1)) < 2 ^ w ∧
        pBT + Q * (2 * Q) < 2 ^ w ∧
        pEM + eMap.length < 2 ^ w ∧
        pEC + eToCell.length < 2 ^ w⌝ *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gV *
      Assn.adj pOHE pHE (Q * (2 * Q - 1)) gE *
      Assn.list pBT bt * Assn.list pEM eMap * Assn.list pEC eToCell
  post := fun (gV, gE, bt, Q, row, col, eMap, eToCell) args ret =>
    let eIdx := row * (2 * Q - 1) + col
    let startV := bt.getD (row * (2 * Q) + col) 0
    let eComp := (orientSegE (gV eIdx) (gE eIdx) eMap startV).headD 0
    ⨆ (pOH : ℕ) (pVH : ℕ) (pOHE : ℕ) (pHE : ℕ) (pBT : ℕ) (pEM : ℕ) (pEC : ℕ),
      ⌜args = [pOH, pVH, pOHE, pHE, pBT, Q, row, col, pEM, pEC] ∧
        ret = eToCell.getD eComp 0⌝ *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gV *
      Assn.adj pOHE pHE (Q * (2 * Q - 1)) gE *
      Assn.list pBT bt * Assn.list pEM eMap * Assn.list pEC eToCell

theorem readCoreEdge_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some readCoreEdge) :
    Meets w p f ((readCoreEdgeSpec w).withCost fun _ _ => 120) := by
  sep_enter ⟨gV, gE, bt, Q, row, col, eMap, eToCell⟩ with
    hQ2 hrow hcol hbtl hgePos hgvLen heMem hpOH hpVH hpOHE hpHE hpBT hpEM hpEC
  let nH := Q * (2 * Q - 1)
  let eIdx := row * (2 * Q - 1) + col
  let lenE := (gE eIdx).length
  have hgePos' : 0 < lenE := hgePos
  have hgvLen' : (gV eIdx).length = lenE + 1 := hgvLen
  have heIdx_lt : eIdx < nH := by
    have h1 : (row + 1) * (2 * Q - 1) ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (row + 1) * (2 * Q - 1) = row * (2 * Q - 1) + (2 * Q - 1) := by ring
    wr_omega
  have hbtIdx_lt : row * (2 * Q) + col < bt.length := by
    rw [hbtl]
    have h1 : (row + 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (row + 1) * (2 * Q) = row * (2 * Q) + 2 * Q := by ring
    wr_omega
  have hOlenV : (offsets nH gV).length = nH + 1 := length_offsets nH gV
  have hOlenE : (offsets nH gE).length = nH + 1 := length_offsets nH gE
  have hBlenV : (targets nH gV).length = start gV nH := length_targets nH gV
  have hBlenE : (targets nH gE).length = start gE nH := length_targets nH gE
  have hstV_le : start gV eIdx + lenE + 1 ≤ start gV nH := by
    have := start_mono gV (show eIdx + 1 ≤ nH by wr_omega)
    rw [start_succ, hgvLen'] at this; wr_omega
  have hstE_le : start gE eIdx + lenE ≤ start gE nH := by
    have := start_mono gE (show eIdx + 1 ≤ nH by wr_omega)
    rw [start_succ] at this; exact this
  have hpHE' : pHE + start gE nH < 2 ^ w := hpHE
  have hloV_eq : (offsets nH gV)[eIdx]'(by wr_omega) = start gV eIdx := by
    have := offsets_getD (n := nH) gV (by wr_omega : eIdx ≤ nH)
    rwa [List.getD_eq_getElem] at this
  have hloE_eq : (offsets nH gE)[eIdx]'(by wr_omega) = start gE eIdx := by
    have := offsets_getD (n := nH) gE (by wr_omega : eIdx ≤ nH)
    rwa [List.getD_eq_getElem] at this
  have hhiE_eq : (offsets nH gE)[eIdx + 1]'(by wr_omega) = start gE eIdx + lenE := by
    have := offsets_getD (n := nH) gE (by wr_omega : eIdx + 1 ≤ nH)
    rw [List.getD_eq_getElem, start_succ] at this; exact this
  have hv0_eq : (targets nH gV)[start gV eIdx]'(by wr_omega) = (gV eIdx).headD 0 := by
    have hgd := targets_getD (n := nH) (G := gV) heIdx_lt (show 0 < (gV eIdx).length by wr_omega)
    rw [Nat.add_zero, List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hgd
    rw [hgd, List.headD_eq_getD, List.getD_eq_getElem _ _ (by wr_omega)]
  have he0_eq : (targets nH gE)[start gE eIdx]'(by wr_omega) = (gE eIdx)[0]'hgePos' := by
    have hgd := targets_getD (n := nH) (G := gE) heIdx_lt hgePos'
    rw [Nat.add_zero, List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hgePos'] at hgd
    exact hgd
  have helast_eq : (targets nH gE)[start gE eIdx + lenE - 1]'(by wr_omega) = (gE eIdx)[lenE - 1]'(by wr_omega) := by
    have hgd := targets_getD (n := nH) (G := gE) heIdx_lt (show lenE - 1 < (gE eIdx).length by wr_omega)
    have hadd : start gE eIdx + (lenE - 1) = start gE eIdx + lenE - 1 := by wr_omega
    rw [hadd, List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hgd
    exact hgd
  have hbt_get : bt[row * (2 * Q) + col]'hbtIdx_lt = bt.getD (row * (2 * Q) + col) 0 :=
    (List.getD_eq_getElem _ _ hbtIdx_lt).symm
  have h2Q_lt : 2 * Q < 2 ^ w := by
    have : 2 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hQ2
    wr_omega
  have hpVH' : pVH + start gV nH < 2 ^ w := hpVH
  have hpHE' : pHE + start gE nH < 2 ^ w := hpHE
  have hadjV : Assn.adj pOH pVH nH gV =
      Assn.list pOH (offsets nH gV) * Assn.list pVH (targets nH gV) := rfl
  have hadjE : Assn.adj pOHE pHE nH gE =
      Assn.list pOHE (offsets nH gE) * Assn.list pHE (targets nH gE) := rfl
  sep_apply hadjV
  sep_apply hadjE
  sep_step; subst wH
  sep_step; subst eIdx_1
  sep_step; subst loV; rw [hloV_eq]
  sep_step; subst loE; rw [hloE_eq]
  sep_step; subst hiE; rw [hhiE_eq]
  sep_step; subst startV; rw [hbt_get]
  sep_step -- if mem[vh + loV] == startV
  · have hfwd : (gV eIdx).headD 0 = bt.getD (row * (2 * Q) + col) 0 := by rw [← hv0_eq]; wr_omega
    have hm0 := heMem _ (List.getElem_mem hgePos')
    have hhead_eq : (orientSegE (gV eIdx) (gE eIdx) eMap (bt.getD (row * (2 * Q) + col) 0)).headD 0 =
        eMap.getD ((gE eIdx)[0]'hgePos') 0 := by
      simp only [orientSegE, hfwd, ↓reduceIte, List.headD_eq_getD]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map]
    sep_step; subst eG; rw [he0_eq]
    sep_step; subst eComp
    rw [(List.getD_eq_getElem eMap 0 hm0.1).symm]
    sep_step; subst res
    rw [(List.getD_eq_getElem eToCell 0 hm0.2).symm, ← hhead_eq]
    sep_step -- return res
    simp only [Assn.adj]; sep_entail
  · have hrev : (gV eIdx).headD 0 ≠ bt.getD (row * (2 * Q) + col) 0 := by rw [← hv0_eq]; wr_omega
    have hml := heMem _ (List.getElem_mem (show lenE - 1 < (gE eIdx).length by wr_omega))
    have hhead_eq : (orientSegE (gV eIdx) (gE eIdx) eMap (bt.getD (row * (2 * Q) + col) 0)).headD 0 =
        eMap.getD ((gE eIdx)[lenE - 1]'(by wr_omega)) 0 := by
      unfold orientSegE
      rw [if_neg hrev, List.headD_eq_getD, List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_map, List.getElem_reverse]
      simp [lenE]
    have haddr : pHE + (start gE eIdx + lenE) - 1 = pHE + (start gE eIdx + lenE - 1) := by wr_omega
    sep_step; subst eG; rw [helast_eq]
    sep_step; subst eComp
    rw [(List.getD_eq_getElem eMap 0 hml.1).symm]
    sep_step; subst res
    rw [(List.getD_eq_getElem eToCell 0 hml.2).symm, ← hhead_eq]
    sep_step -- return res
    simp only [Assn.adj]; sep_entail

end MinorDecomp.Wall
