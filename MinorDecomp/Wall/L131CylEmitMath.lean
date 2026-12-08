module

public import MinorDecomp.Wall.L131CylTables
import MinorDecomp.Wram.FastArithHook

/-!
# Closed-Form Cylinder Parts, `encParts` Writer Invariants, and Item Slicing (Piece c-4)

This file defines the closed-form parts list `l131CylPartsForm` for piece c-4 of the cylinder-words
program of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), and proves the pure lemmas used by the emitter procedures:

1. `l131PinChordWords` and `l131CylPartsForm`, matching `cylParts` (`Surface/CylEncode.lean`) part
   by part with the closed forms of `L131Pinned` (`Wall/L131CylSpec.lean`), together with its part
   count (`9 + 5 * σ + R.cells.length`), part-length bounds, and `encParts` length bounds.
2. The `encParts` incremental writer invariant (`l131EncHdrPref`): writing header slots `j + 1` and
   body parts one by one assembles `encParts ps`.
3. Unified pair-item encoding (`l131PairEnc` / `l131EmitItemStart`) covering both `encodeCycles` and
   `Transaction.encode`, with exact per-item slice lemmas for `verts` and `edges`, plus mask
   flattening slice lemmas and `Society.encode` graph/sites slice lemmas.
4. `l131PinBase_add_le_l131PinMap_F`: for every non-vortex cell `i ≠ R.center`,
   `l131PinBase R i + 4 ≤ (l131PinMap R).F` when `ports.length = 2` and
   `l131PinBase R i + 12 ≤ (l131PinMap R).F` when `ports.length = 3` (discharging the preconditions
   of `lookupChordSpec` and bounding `l131PinShrunk`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## 1. Closed-Form Cylinder Parts -/

/-- Closed-form chord words of cell `i`: empty for the centre cell, and otherwise the chord flag
`l131PinChord R i a b` for each ordered pair `(a, b)` of terminals of cell `i`. -/
def l131PinChordWords (R : Rendition) (i : Fin R.cells.length) : List ℕ :=
  if i.1 = R.center then []
  else R.cells[i].ports.flatMap fun a =>
    R.cells[i].ports.map fun b => l131PinChord R i.1 a b

/-- The closed-form list of parts of the working cylinder (matching `cylParts` in
`Surface/CylEncode.lean` with the closed forms of `L131Pinned` in place of `T`). -/
def l131CylPartsForm (S : Society) (R : Rendition) (σ : ℕ)
    (C : Fin σ → Cycle) (P : Fin σ → Path) (masks : Fin σ → List ℕ) : List (List ℕ) :=
  let nC := R.cells.length
  [[σ, σ, nC], S.graph.encode, S.sites, R.encode, (l131PinMap R).encode,
   [R.outer, (R.cells.getD R.center emptyCell).face],
   List.ofFn (fun i : Fin nC => l131PinShrunk R false i),
   List.ofFn (fun i : Fin nC => l131PinShrunk R true i),
   List.replicate nC 0] ++
  List.ofFn (fun i => (C i).verts) ++ List.ofFn (fun i => (C i).edges) ++
  List.ofFn (fun k => (P k).verts) ++ List.ofFn (fun k => (P k).edges) ++
  List.ofFn masks ++ List.ofFn (fun i : Fin nC => l131PinChordWords R i)

/-! ## 2. Incremental `encParts` Header Prefix -/

/-- Header of `encParts ps` after writing the part count `ps.length` at slot `0` and the first
`j` start offsets at slots `1 .. j` (leaving zeros in the remaining `ps.length + 1 - j` slots). -/
def l131EncHdrPref (ps : List (List ℕ)) (j : ℕ) : List ℕ :=
  ps.length :: ((partStarts (ps.length + 2) ps).take j ++ (List.replicate (ps.length + 1) 0).drop j)

/-! ## 3. Unified Pair-Item Encoding (`encodeCycles` and `Transaction.encode`) -/

/-- Generic encoding of a list of `(verts, edges)` items: count followed by
`encList p.1 ++ encList p.2` for each item. -/
def l131PairEnc (xs : List (List ℕ × List ℕ)) : List ℕ :=
  xs.length :: xs.flatMap fun p => encList p.1 ++ encList p.2

/-- Word offset inside `l131PairEnc xs` where item `i` begins. -/
def l131EmitItemStart (xs : List (List ℕ × List ℕ)) (i : ℕ) : ℕ :=
  1 + ((xs.take i).flatMap fun p => encList p.1 ++ encList p.2).length

end

public section

/-! ## 4. Lemmas on `l131EncHdrPref` and `encParts` -/

lemma l131EncHdrPref_length (ps : List (List ℕ)) {j : ℕ} (hj : j ≤ ps.length + 1) :
    (l131EncHdrPref ps j).length = ps.length + 2 := by
  simp only [l131EncHdrPref, List.length_cons, List.length_append, List.length_take,
    partStarts_length, List.length_drop, List.length_replicate]
  wr_omega

lemma l131EncHdrPref_set_zero (ps : List (List ℕ)) :
    (List.replicate (ps.length + 2) 0).set 0 ps.length = l131EncHdrPref ps 0 := by
  rw [show ps.length + 2 = (ps.length + 1) + 1 by wr_omega, List.replicate_succ, List.set_cons_zero]
  rfl

lemma l131EncHdrPref_set_step (ps : List (List ℕ)) {j : ℕ} (hj : j ≤ ps.length) :
    (l131EncHdrPref ps j).set (j + 1) (partStart ps j) = l131EncHdrPref ps (j + 1) := by
  simp only [l131EncHdrPref, List.set_cons_succ]
  congr 1
  have hps_len : (partStarts (ps.length + 2) ps).length = ps.length + 1 := partStarts_length _ _
  have hpref_len : ((partStarts (ps.length + 2) ps).take j).length = j := by
    rw [List.length_take, hps_len]; wr_omega
  rw [List.set_append, ite_eq_right (by wr_omega), hpref_len, Nat.sub_self, List.take_succ_eq_append_getElem
    (by rw [hps_len]; wr_omega), List.append_assoc, List.singleton_append]
  congr 1
  have hget : (partStarts (ps.length + 2) ps)[j]'(by rw [hps_len]; wr_omega) = partStart ps j := by
    rw [← List.getD_eq_getElem _ 0 (by rw [hps_len]; wr_omega)]
    exact partStarts_getD (ps.length + 2) ps hj
  rw [hget]
  have hlt : j < (List.replicate (ps.length + 1) 0).length := by simp; wr_omega
  rw [← List.cons_getElem_drop_succ (h := hlt), List.set_cons_zero]

lemma l131EncHdrPref_full (ps : List (List ℕ)) :
    l131EncHdrPref ps (ps.length + 1) = ps.length :: partStarts (ps.length + 2) ps := by
  simp [l131EncHdrPref, partStarts_length]

lemma partStart_zero (ps : List (List ℕ)) : partStart ps 0 = ps.length + 2 := by
  simp [partStart]

lemma partStart_succ (ps : List (List ℕ)) {j : ℕ} (hj : j < ps.length) :
    partStart ps (j + 1) = partStart ps j + (ps[j]'hj).length := by
  simp only [partStart, List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]
  wr_omega

lemma partStart_full (ps : List (List ℕ)) : partStart ps ps.length = (encParts ps).length := by
  simp [partStart, encParts_length]

lemma partStart_mono (ps : List (List ℕ)) {i j : ℕ} (h : i ≤ j) :
    partStart ps i ≤ partStart ps j := by
  simp only [partStart]
  have hsub : (ps.take i).Sublist (ps.take j) := by
    rw [show ps.take i = (ps.take j).take i by rw [List.take_take, Nat.min_eq_left h]]
    exact List.take_sublist _ _
  have := (hsub.map List.length).sum_le_sum (fun _ _ => Nat.zero_le _)
  wr_omega

lemma partStart_le_encParts (ps : List (List ℕ)) (j : ℕ) :
    partStart ps j ≤ (encParts ps).length := by
  by_cases hj : j ≤ ps.length
  · rw [← partStart_full ps]; exact partStart_mono ps hj
  · rw [← partStart_full ps]; simp only [partStart, List.take_of_length_le (by wr_omega : ps.length ≤ j),
      List.take_length]; exact le_rfl

lemma partStart_eq_add_take_flatten (ps : List (List ℕ)) (j : ℕ) :
    partStart ps j = ps.length + 2 + (ps.take j).flatten.length := by
  simp [partStart, List.length_flatten]

lemma encParts_eq_hdr_append_flatten (ps : List (List ℕ)) :
    encParts ps = l131EncHdrPref ps (ps.length + 1) ++ ps.flatten := by
  rw [l131EncHdrPref_full]; rfl

lemma assn_encParts_init (hp : ℕ) (ps : List (List ℕ)) (rem : ℕ) :
    Assn.free hp ((encParts ps).length + rem) =
      Assn.list hp (List.replicate (ps.length + 2) 0) *
      Assn.free (hp + partStart ps 0) ((encParts ps).length - partStart ps 0) *
      Assn.free (hp + (encParts ps).length) rem := by
  have hle : ps.length + 2 ≤ (encParts ps).length := by rw [encParts_length]; wr_omega
  rw [Assn.free_add']
  congr 1
  have h1 : (encParts ps).length = (ps.length + 2) + ((encParts ps).length - (ps.length + 2)) := by
    wr_omega
  conv_lhs => rw [h1, Assn.free_add']
  rw [partStart_zero]; rfl

lemma assn_encParts_step (hp : ℕ) (ps : List (List ℕ)) {j : ℕ} (hj : j < ps.length) :
    Assn.free (hp + partStart ps j) ((encParts ps).length - partStart ps j) =
      Assn.free (hp + partStart ps j) (ps[j]'hj).length *
      Assn.free (hp + partStart ps (j + 1)) ((encParts ps).length - partStart ps (j + 1)) := by
  have h1 := partStart_succ ps hj
  have h2 := partStart_le_encParts ps (j + 1)
  have heq : (encParts ps).length - partStart ps j =
      (ps[j]'hj).length + ((encParts ps).length - partStart ps (j + 1)) := by wr_omega
  rw [heq, Assn.free_add', show hp + partStart ps j + (ps[j]'hj).length = hp + partStart ps (j + 1) by wr_omega]

lemma assn_encParts_append_part (hp : ℕ) (ps : List (List ℕ)) {j : ℕ} (hj : j < ps.length) :
    Assn.list (hp + (ps.length + 2)) (ps.take j).flatten *
      Assn.list (hp + partStart ps j) (ps[j]'hj) =
      Assn.list (hp + (ps.length + 2)) (ps.take (j + 1)).flatten := by
  rw [List.take_succ_eq_append_getElem hj, List.flatten_append, List.flatten_singleton,
      Assn.list_append, partStart_eq_add_take_flatten,
      show hp + (ps.length + 2 + (ps.take j).flatten.length) =
        hp + (ps.length + 2) + (ps.take j).flatten.length by wr_omega]

lemma assn_encParts_finish (hp : ℕ) (ps : List (List ℕ)) :
    Assn.list hp (l131EncHdrPref ps (ps.length + 1)) *
      Assn.list (hp + (ps.length + 2)) (ps.take ps.length).flatten *
      Assn.free (hp + partStart ps ps.length) ((encParts ps).length - partStart ps ps.length) =
      Assn.list hp (encParts ps) := by
  rw [partStart_full, Nat.sub_self, Assn.free_zero, mul_one, List.take_length,
      encParts_eq_hdr_append_flatten, Assn.list_append, l131EncHdrPref_length ps le_rfl]

/-! ## 5. Lemmas on `l131CylPartsForm` -/

lemma l131CylPartsForm_length (S : Society) (R : Rendition) (σ : ℕ)
    (C : Fin σ → Cycle) (P : Fin σ → Path) (masks : Fin σ → List ℕ) :
    (l131CylPartsForm S R σ C P masks).length = 9 + 5 * σ + R.cells.length := by
  simp only [l131CylPartsForm, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn]
  wr_omega

lemma l131PinChordWords_length_le {R : Rendition} (hCyl : R.IsCylindrical)
    (i : Fin R.cells.length) :
    (l131PinChordWords R i).length ≤ 9 := by
  unfold l131PinChordWords
  split_ifs with h
  · simp
  · have hle3 : R.cells[i].ports.length ≤ 3 := hCyl.2 i h
    rw [List.length_flatMap]
    have hmap : (R.cells[i].ports.map fun a => (R.cells[i].ports.map fun b => l131PinChord R i.1 a b).length) =
        List.replicate R.cells[i].ports.length R.cells[i].ports.length := by
      apply List.ext_getElem (by simp)
      intro k h1 h2; simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul hle3 hle3

lemma l131CylPartsForm_encParts_ge (S : Society) (R : Rendition) (σ : ℕ)
    (C : Fin σ → Cycle) (P : Fin σ → Path) (masks : Fin σ → List ℕ) :
    23 + 5 * σ + R.cells.length ≤ (encParts (l131CylPartsForm S R σ C P masks)).length := by
  rw [encParts_length, l131CylPartsForm_length]
  have hsum : 12 ≤ ((l131CylPartsForm S R σ C P masks).map List.length).sum := by
    simp only [l131CylPartsForm, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.length_cons, List.length_nil]
    have hR := rendition_encode_length R
    have hG : 2 ≤ S.graph.encode.length := by simp [Graph.encode, encPairs]
    have hM := nodeMap_encode_length (l131PinMap R)
    wr_omega
  wr_omega

/-! ## 6. `Society.encode`, `l131PairEnc`, and Mask Slicing -/

lemma society_encode_graph_len (S : Society) :
    S.graph.encode.length = 2 + 2 * S.graph.m := by
  have h1 := society_encode_length S
  have h2 : S.encode.length = S.graph.encode.length + (1 + S.sites.length) := by
    simp [Society.encode, encList]; wr_omega
  wr_omega

lemma society_encode_slices (S : Society) :
    let gLen := 2 + 2 * S.graph.m
    (S.encode.drop 0).take gLen = S.graph.encode ∧
    S.encode[gLen]'(by rw [society_encode_length]; wr_omega) = S.sites.length ∧
    (S.encode.drop (gLen + 1)).take S.sites.length = S.sites := by
  intro gLen
  have hg : S.graph.encode.length = gLen := society_encode_graph_len S
  refine ⟨?_, ?_, ?_⟩
  · simp [Society.encode, ← hg]
  · simp only [Society.encode, encList]
    rw [List.getElem_append_right (by wr_omega)]
    simp [hg]
  · simp only [Society.encode, encList]
    rw [show S.graph.encode ++ S.sites.length :: S.sites =
        (S.graph.encode ++ [S.sites.length]) ++ S.sites by simp]
    rw [List.drop_append, List.drop_of_length_le (by simp [hg]), List.nil_append,
        show gLen + 1 - (S.graph.encode ++ [S.sites.length]).length = 0 by simp [hg],
        List.drop_zero, List.take_length]

lemma encodeCycles_eq_l131PairEnc (σ : ℕ) (C : Fin σ → Cycle) :
    encodeCycles (List.ofFn C) = l131PairEnc (List.ofFn fun i => ((C i).verts, (C i).edges)) := by
  simp only [encodeCycles, l131PairEnc, List.length_ofFn]
  congr 1
  rw [show (List.ofFn fun i => ((C i).verts, (C i).edges)) =
      (List.ofFn C).map (fun c => (c.verts, c.edges)) by simp [List.map_ofFn, Function.comp_def]]
  rw [List.flatMap_map]; rfl

lemma transaction_encode_eq_l131PairEnc (σ : ℕ) (P : Fin σ → Path) :
    Transaction.encode ⟨List.ofFn P⟩ = l131PairEnc (List.ofFn fun k => ((P k).verts, (P k).edges)) := by
  simp only [Transaction.encode, l131PairEnc, List.length_ofFn]
  congr 1
  rw [show (List.ofFn fun k => ((P k).verts, (P k).edges)) =
      (List.ofFn P).map (fun p => (p.verts, p.edges)) by simp [List.map_ofFn, Function.comp_def]]
  rw [List.flatMap_map]; rfl

lemma l131EmitItemStart_zero (xs : List (List ℕ × List ℕ)) : l131EmitItemStart xs 0 = 1 := by
  simp [l131EmitItemStart]

lemma l131EmitItemStart_full (xs : List (List ℕ × List ℕ)) :
    l131EmitItemStart xs xs.length = (l131PairEnc xs).length := by
  simp [l131EmitItemStart, l131PairEnc]; wr_omega

lemma l131PairEnc_item_slice (xs : List (List ℕ × List ℕ)) {i : ℕ} (hi : i < xs.length) :
    let p := xs[i]'hi
    let pos0 := l131EmitItemStart xs i
    let pos1 := pos0 + 1 + p.1.length
    let pos2 := pos1 + 1 + p.2.length
    pos2 = l131EmitItemStart xs (i + 1) ∧
    pos2 ≤ (l131PairEnc xs).length ∧
    (l131PairEnc xs)[pos0]'(by
      have : pos0 < pos2 := by wr_omega
      have hle : pos2 ≤ (l131PairEnc xs).length := by
        have h1 : xs = xs.take (i + 1) ++ xs.drop (i + 1) := (List.take_append_drop _ _).symm
        have h2 : pos2 = l131EmitItemStart xs (i + 1) := by
          simp only [pos2, pos1, pos0, p, l131EmitItemStart, List.take_succ_eq_append_getElem hi,
            List.flatMap_append, List.length_append, List.flatMap_singleton, encList, List.length_cons]
          wr_omega
        rw [h2, l131EmitItemStart, l131PairEnc, List.length_cons]
        conv_rhs => rw [h1, List.flatMap_append, List.length_append]
        wr_omega
      wr_omega) = p.1.length ∧
    ((l131PairEnc xs).drop (pos0 + 1)).take p.1.length = p.1 ∧
    (l131PairEnc xs)[pos1]'(by
      have h1 : xs = xs.take (i + 1) ++ xs.drop (i + 1) := (List.take_append_drop _ _).symm
      have h2 : pos2 = l131EmitItemStart xs (i + 1) := by
        simp only [pos2, pos1, pos0, p, l131EmitItemStart, List.take_succ_eq_append_getElem hi,
          List.flatMap_append, List.length_append, List.flatMap_singleton, encList, List.length_cons]
        wr_omega
      have hle : pos2 ≤ (l131PairEnc xs).length := by
        rw [h2, l131EmitItemStart, l131PairEnc, List.length_cons]
        conv_rhs => rw [h1, List.flatMap_append, List.length_append]
        wr_omega
      wr_omega) = p.2.length ∧
    ((l131PairEnc xs).drop (pos1 + 1)).take p.2.length = p.2 := by
  intro p pos0 pos1 pos2
  have hpos2_eq : pos2 = l131EmitItemStart xs (i + 1) := by
    simp only [pos2, pos1, pos0, p, l131EmitItemStart, List.take_succ_eq_append_getElem hi,
      List.flatMap_append, List.length_append, List.flatMap_singleton, encList, List.length_cons]
    wr_omega
  have hfm_split : xs.flatMap (fun q => encList q.1 ++ encList q.2) =
      (xs.take i).flatMap (fun q => encList q.1 ++ encList q.2) ++
      (encList p.1 ++ encList p.2) ++
      (xs.drop (i + 1)).flatMap (fun q => encList q.1 ++ encList q.2) := by
    have h1 : xs = xs.take i ++ p :: xs.drop (i + 1) := by
      have := List.take_append_drop i xs
      rw [← List.cons_getElem_drop_succ (h := hi)] at this
      exact this.symm
    conv_lhs => rw [h1]
    simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  let pref := xs.length :: (xs.take i).flatMap (fun q => encList q.1 ++ encList q.2)
  let suff := (xs.drop (i + 1)).flatMap (fun q => encList q.1 ++ encList q.2)
  have hpref_len : pref.length = pos0 := by simp [pref, pos0, l131EmitItemStart]; wr_omega
  have hsplit : l131PairEnc xs = pref ++ [p.1.length] ++ p.1 ++ [p.2.length] ++ p.2 ++ suff := by
    unfold l131PairEnc
    rw [hfm_split]
    simp only [pref, suff, encList, List.cons_append, List.nil_append, List.append_assoc]
  have hpos2_le : pos2 ≤ (l131PairEnc xs).length := by
    rw [hsplit]; simp only [List.length_append, hpref_len, List.length_cons, List.length_nil, pos2, pos1]
    wr_omega
  refine ⟨hpos2_eq, hpos2_le, ?_, ?_, ?_, ?_⟩
  · simp only [hsplit, List.append_assoc]
    rw [List.getElem_append_right (by wr_omega)]
    simp [hpref_len]
  · have h1 : l131PairEnc xs = (pref ++ [p.1.length]) ++ (p.1 ++ ([p.2.length] ++ p.2 ++ suff)) := by
      simpa only [List.append_assoc] using hsplit
    have hl : (pref ++ [p.1.length]).length = pos0 + 1 := by simp [hpref_len]
    rw [h1, List.drop_append, hl, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by wr_omega), List.nil_append, List.take_left]
  · have h1 : l131PairEnc xs = (pref ++ [p.1.length] ++ p.1) ++ ([p.2.length] ++ (p.2 ++ suff)) := by
      simpa only [List.append_assoc] using hsplit
    have hl : (pref ++ [p.1.length] ++ p.1).length = pos1 := by simp [hpref_len, pos1]; wr_omega
    simp only [h1]
    rw [List.getElem_append_right (by wr_omega)]
    have hz : pos1 - (pref.length + (p.1.length + 1)) = 0 := by wr_omega
    simp [hz]
  · have h1 : l131PairEnc xs = (pref ++ [p.1.length] ++ p.1 ++ [p.2.length]) ++ (p.2 ++ suff) := by
      simpa only [List.append_assoc] using hsplit
    have hl : (pref ++ [p.1.length] ++ p.1 ++ [p.2.length]).length = pos1 + 1 := by
      simp [hpref_len, pos1]; wr_omega
    rw [h1, List.drop_append, hl, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by wr_omega), List.nil_append, List.take_left]

lemma flatten_ofFn_masks_length {σ m : ℕ} (masks : Fin σ → List ℕ)
    (hm : ∀ i : Fin σ, (masks i).length = m) :
    (List.flatten (List.ofFn masks)).length = σ * m := by
  rw [List.length_flatten, List.map_ofFn]
  have h1 : List.ofFn (List.length ∘ masks) = List.replicate σ m := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp [hm]
  rw [h1, List.sum_replicate, smul_eq_mul]

lemma flatten_ofFn_masks_slice {σ m : ℕ} (masks : Fin σ → List ℕ)
    (hm : ∀ i : Fin σ, (masks i).length = m) (i : Fin σ) :
    ((List.flatten (List.ofFn masks)).drop (i.1 * m)).take m = masks i := by
  have hsplit : List.ofFn masks =
      (List.ofFn masks).take i.1 ++ masks i :: (List.ofFn masks).drop (i.1 + 1) := by
    have h := (List.take_append_drop i.1 (List.ofFn masks)).symm
    rwa [← List.cons_getElem_drop_succ (h := by simp [i.2]), List.getElem_ofFn] at h
  have hpref_len : ((List.ofFn masks).take i.1).flatten.length = i.1 * m := by
    rw [List.length_flatten]
    have h1 : ((List.ofFn masks).take i.1).map List.length = List.replicate i.1 m := by
      apply List.ext_getElem (by simp)
      intro k h1 h2
      have hk : k < σ := by simp at h1; wr_omega
      simp [hm ⟨k, hk⟩]
    rw [h1, List.sum_replicate, smul_eq_mul]
  conv_lhs => rw [hsplit]
  rw [List.flatten_append, List.flatten_cons, List.drop_append, hpref_len, Nat.sub_self,
      List.drop_zero, List.drop_of_length_le (by wr_omega), List.nil_append, ← hm i, List.take_left]

/-! ## 7. `l131PinBase` Bounds for `lookupChord` and `l131PinShrunk` -/

private lemma refineOrdPrefix_succ_eq (M : NodeMap) (cells : List Cell) (center : ℕ)
    {k : ℕ} (hk : k < cells.length) :
    refineOrdPrefix M cells center (k + 1) =
      if k = center then refineOrdPrefix M cells center k
      else refineCellDet (refineOrdPrefix M cells center k) cells[k] := by
  unfold refineOrdPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk])]
  simp only [List.getElem_finRange, Option.toList_some, List.filter_append, List.filter_cons,
    List.filter_nil]
  by_cases hkc : k = center
  · simp [hkc]
  · simp only [Fin.val_cast, Fin.getElem_fin, decide_eq_true hkc, ite_true,
      ite_eq_right hkc, List.map_append, List.map_singleton]
    have hfold : ∀ (M0 : NodeMap) (l : List Cell) (c : Cell),
        refineCellsListDet M0 (l ++ [c]) = refineCellDet (refineCellsListDet M0 l) c := by
      intro M0 l c; induction l generalizing M0 with
      | nil => rfl
      | cons a l ih => exact ih (refineCellDet M0 a)
    exact hfold M _ _

private lemma refineCellDet_F_ge (M : NodeMap) (c : Cell) : M.F ≤ (refineCellDet M c).F := by
  unfold refineCellDet; split_ifs
  · unfold refineCellAtCorners
    generalize (scanFaceCornersDet M _ _).map (fun t => t.2.1) = cs
    rcases cs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> dsimp only <;> wr_omega
  · exact le_rfl

private lemma refineOrdPrefix_F_mono (M : NodeMap) (cells : List Cell) (center : ℕ)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ cells.length) :
    (refineOrdPrefix M cells center a).F ≤ (refineOrdPrefix M cells center b).F := by
  induction hab with
  | refl => exact le_rfl
  | step hle ih =>
    rename_i k
    have hk : k < cells.length := by wr_omega
    rw [refineOrdPrefix_succ_eq M cells center hk]
    split_ifs
    · exact ih (by wr_omega)
    · exact le_trans (ih (by wr_omega)) (refineCellDet_F_ge _ _)

/-- For every non-vortex cell `i ≠ R.center`, refining cell `i` adds 4 flags when it has 2 terminals
and 12 flags when it has 3 terminals, so `l131PinBase R i + 4 ≤ (l131PinMap R).F` (resp. `+ 12`). -/
lemma l131PinBase_add_le_l131PinMap_F {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (i : Fin R.cells.length) (hi : i.1 ≠ R.center) :
    (R.cells[i].ports.length = 2 → l131PinBase R i.1 + 4 ≤ (l131PinMap R).F) ∧
    (R.cells[i].ports.length = 3 → l131PinBase R i.1 + 12 ≤ (l131PinMap R).F) := by
  obtain ⟨hMv, hord, hdist⟩ := rendition_refine_preconds hR hCyl
  let ordPref := ((List.finRange R.cells.length).take i.1).filter (fun j => decide (j.1 ≠ R.center))
  have hnd_p : ordPref.Nodup := ((List.nodup_finRange _).sublist (List.take_sublist _ _)).filter _
  let csP : List Cell := ordPref.map fun j => R.cells[j]
  have hcsP_props : ∀ c ∈ csP, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports := by
    intro c hc; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    simp only [ordPref, List.mem_filter, decide_eq_true_eq] at hj; exact hord j hj.2
  have hcsP_dist : ∀ a b : Fin csP.length, a ≠ b →
      ∀ (ha : csP[a].face < R.map.F) (hb : csP[b].face < R.map.F),
        ¬ R.map.SameFace ⟨csP[a].face, ha⟩ ⟨csP[b].face, hb⟩ := by
    intro a b hab ha hb
    have ha' : a.1 < ordPref.length := by simpa [csP] using a.2
    have hb' : b.1 < ordPref.length := by simpa [csP] using b.2
    have hne : ordPref[a.1]'ha' ≠ ordPref[b.1]'hb' := fun h =>
      hab (Fin.ext ((List.Nodup.getElem_inj_iff hnd_p).mp h))
    have hac : (ordPref[a.1]'ha').1 ≠ R.center := by
      have := List.getElem_mem ha'; simp only [ordPref, List.mem_filter, decide_eq_true_eq] at this; exact this.2
    have hbc : (ordPref[b.1]'hb').1 ≠ R.center := by
      have := List.getElem_mem hb'; simp only [ordPref, List.mem_filter, decide_eq_true_eq] at this; exact this.2
    have hca : csP[a] = R.cells[ordPref[a.1]'ha'] := by simp [csP]
    have hcb : csP[b] = R.cells[ordPref[b.1]'hb'] := by simp [csP]
    have hfa : (⟨csP[a].face, ha⟩ : Fin R.map.F) = ⟨R.cells[ordPref[a.1]'ha'].face, hca ▸ ha⟩ := by
      congr 1; exact congrArg Cell.face hca
    have hfb : (⟨csP[b].face, hb⟩ : Fin R.map.F) = ⟨R.cells[ordPref[b.1]'hb'].face, hcb ▸ hb⟩ := by
      congr 1; exact congrArg Cell.face hcb
    rw [hfa, hfb]; exact hdist _ _ hne hac hbc _ _
  obtain ⟨ms, hms_eq⟩ := refineCellsListDet_spec hMv csP hcsP_props hcsP_dist
  have hMi_eq : refineOrdPrefix R.map R.cells R.center i.1 = ms.M'.toNodeMap := hms_eq.symm
  obtain ⟨hnd_i, _, hf0, happ0⟩ := hord i hi
  have hunt : ∀ c ∈ csP, ∀ hcf : c.face < R.map.F, ¬ R.map.SameFace ⟨c.face, hcf⟩ ⟨R.cells[i].face, hf0⟩ := by
    intro c hc hcf; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    simp only [ordPref, List.mem_filter, decide_eq_true_eq] at hj
    have hj_lt : j.1 < i.1 := by
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj.1
      simp only [List.length_take, List.length_finRange, Nat.min_eq_left (le_of_lt i.2)] at hidx
      simp only [List.getElem_take, List.getElem_finRange] at hget
      have hv : idx = j.1 := by simpa using congrArg Fin.val hget
      wr_omega
    exact hdist j i (fun h => by rw [h] at hj_lt; wr_omega) hj.2 hi hcf hf0
  have hfi : R.cells[i].face < (refineOrdPrefix R.map R.cells R.center i.1).F := by
    rw [hMi_eq]; exact Nat.lt_of_lt_of_le hf0 ms.hF
  have happ_i : (refineOrdPrefix R.map R.cells R.center i.1).AppearsAround ⟨R.cells[i].face, hfi⟩
      R.cells[i].ports := by
    have h := ms.untouched_appears ⟨R.cells[i].face, hf0⟩ hunt _ happ0
    have htr : ∀ (M : NodeMap) (heq : M = ms.M'.toNodeMap) (hf : R.cells[i].face < M.F),
        M.AppearsAround ⟨R.cells[i].face, hf⟩ R.cells[i].ports := by
      rintro _ rfl _; exact h
    exact htr _ hMi_eq hfi
  have hval_i : (refineOrdPrefix R.map R.cells R.center i.1).IsValid := hMi_eq ▸ ms.valid.1
  have hscan := (scanFaceCornersDet_spec hval_i hnd_i happ_i).1
  have hmono : (refineOrdPrefix R.map R.cells R.center (i.1 + 1)).F ≤ (l131PinMap R).F := by
    have hfin : refineOrdPrefix R.map R.cells R.center R.cells.length = l131PinMap R := by
      unfold refineOrdPrefix l131PinMap refineOrdCellsDet; rw [List.take_of_length_le (by simp)]
    rw [← hfin]; exact refineOrdPrefix_F_mono R.map R.cells R.center i.2 le_rfl
  have hsucc : (refineOrdPrefix R.map R.cells R.center (i.1 + 1)).F =
      (refineCellDet (refineOrdPrefix R.map R.cells R.center i.1) R.cells[i]).F := by
    rw [refineOrdPrefix_succ_eq R.map R.cells R.center i.2, ite_eq_right hi]; rfl
  constructor
  · intro h2
    have hlen : ((scanFaceCornersDet (refineOrdPrefix R.map R.cells R.center i.1)
        ⟨R.cells[i].face, hfi⟩ R.cells[i].ports).map fun t => t.2.1).length = 2 := by
      rw [List.length_map]; exact hscan.trans h2
    have hstep : (refineCellDet (refineOrdPrefix R.map R.cells R.center i.1) R.cells[i]).F =
        l131PinBase R i.1 + 4 := by
      unfold refineCellDet; rw [dite_eq_left ⟨hfi, Or.inl h2⟩]; unfold refineCellAtCorners
      generalize ((scanFaceCornersDet _ _ _).map fun t => t.2.1) = cs at hlen ⊢
      rcases cs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at hlen
      rfl
    wr_omega
  · intro h3
    have hlen : ((scanFaceCornersDet (refineOrdPrefix R.map R.cells R.center i.1)
        ⟨R.cells[i].face, hfi⟩ R.cells[i].ports).map fun t => t.2.1).length = 3 := by
      rw [List.length_map]; exact hscan.trans h3
    have hstep : (refineCellDet (refineOrdPrefix R.map R.cells R.center i.1) R.cells[i]).F =
        l131PinBase R i.1 + 12 := by
      unfold refineCellDet; rw [dite_eq_left ⟨hfi, Or.inr h3⟩]; unfold refineCellAtCorners
      generalize ((scanFaceCornersDet _ _ _).map fun t => t.2.1) = cs at hlen ⊢
      rcases cs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp at hlen
      rfl
    wr_omega

end

end MinorDecomp.Wall
