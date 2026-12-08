module

public import MinorDecomp.Nest.DiskSplitHyp
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The encoding of a cylinder as words

The proof of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), passes cylinders between its parts. Lemma 13.1 returns the first one. Each stage reads its
cylinder to build the graph of the restriction test (Section 10, `par:surface-crop`). A hit hands
the cylinder to Lemma 10.7, which returns the next one. A miss hands it to the fill of Lemma 10.2.
These programs must agree on how a cylinder is written in memory. This file fixes that format.

A cylinder is a society `S`, a cylindrical rendition `R` of `S` with its traced map `T`, a choice
of side for each cell with two terminals, `s` nested cycles `C`, and `K` radial paths `P`. Section 4
of the paper says how a surface rendition is stored: the map as three permutations of flags, the
labels, and for each cell its terminals, vertices and edges. We write the cylinder as a list of
parts in that spirit (`cylParts`):

* part `0`: the three numbers `s`, `K` and the number of cells;
* parts `1` to `8`: the graph of `S`, the society vertices of `S`, the rendition `R`
  (`Rendition.encode`), the map of `T` (`NodeMap.encode`), the outer and centre flags of `T`, the
  two shrunk faces of each cell, and the side chosen for each cell;
* then the vertices of each cycle, the edges of each cycle, the vertices of each radial path and the
  edges of each radial path;
* then, for each cycle, one word per edge of `S`: `1` if the edge lies in the inner graph of the
  cycle, and `0` if not. The restriction test of `par:surface-crop` reads this mask at cycle
  `c - 2`. The program that builds a cylinder computes these masks while it traces the cycles;
* last, for each cell other than the centre, the flag of the chord between each ordered pair of its
  terminals.

`encParts` writes a list of parts with a header: the number of parts, then where each part starts.
A reader finds part `i` by reading word `i + 1` (`encParts_getD_start`), and reads word `j` of it
at that position plus `j` (`encParts_getD_part`). The lemmas `cylParts_getD_*` say which part holds
what. The fill of Lemma 10.2 takes a cylinder in this format (`encodeBankedCylinder`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## A list of parts with a header -/

/-- The positions at which the parts `ls` start, when the first one starts at `base`, followed by
the position where the last one ends. -/
def partStarts (base : ℕ) : List (List ℕ) → List ℕ
  | [] => [base]
  | l :: ls => base :: partStarts (base + l.length) ls

/-- A list of parts written as words: the number `k` of parts, then the `k + 1` positions where the
parts start and where the last one ends, then the parts one after the other. -/
def encParts (ls : List (List ℕ)) : List ℕ :=
  ls.length :: partStarts (ls.length + 2) ls ++ ls.flatten

/-- The position in `encParts ls` at which part `i` starts. -/
def partStart (ls : List (List ℕ)) (i : ℕ) : ℕ :=
  ls.length + 2 + ((ls.take i).map List.length).sum

end

public section

theorem partStarts_length (base : ℕ) (ls : List (List ℕ)) :
    (partStarts base ls).length = ls.length + 1 := by
  induction ls generalizing base with
  | nil => rfl
  | cons l ls ih => simp [partStarts, ih]

theorem partStarts_getD (base : ℕ) (ls : List (List ℕ)) {i : ℕ} (hi : i ≤ ls.length) :
    (partStarts base ls).getD i 0 = base + ((ls.take i).map List.length).sum := by
  induction ls generalizing base i with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hi
    subst hi
    simp [partStarts]
  | cons l ls ih =>
    cases i with
    | zero => simp [partStarts]
    | succ i =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hi
      simp only [partStarts, List.getD_cons_succ, ih _ hi, List.take_succ_cons, List.map_cons,
        List.sum_cons]
      omega

theorem encParts_length (ls : List (List ℕ)) :
    (encParts ls).length = ls.length + 2 + (ls.map List.length).sum := by
  simp [encParts, partStarts_length, List.length_flatten]
  omega

/-- Word `0` of `encParts ls` is the number of parts. -/
theorem encParts_getD_zero (ls : List (List ℕ)) : (encParts ls).getD 0 0 = ls.length := by
  simp [encParts]

/-- Word `i + 1` of `encParts ls` is the position where part `i` starts. For `i` equal to the
number of parts, it is the length of `encParts ls`. -/
theorem encParts_getD_start (ls : List (List ℕ)) {i : ℕ} (hi : i ≤ ls.length) :
    (encParts ls).getD (i + 1) 0 = partStart ls i := by
  unfold encParts
  rw [List.getD_append _ _ _ _ (by simp [partStarts_length]; omega), List.getD_cons_succ,
    partStarts_getD _ _ hi, partStart]

theorem partStart_succ (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    partStart ls (i + 1) = partStart ls i + (ls.getD i []).length := by
  unfold partStart
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil]
  omega

theorem partStart_length (ls : List (List ℕ)) : partStart ls ls.length = (encParts ls).length := by
  rw [partStart, List.take_length, encParts_length]

private theorem flatten_getD (ls : List (List ℕ)) {i j : ℕ} (hi : i < ls.length)
    (hj : j < (ls.getD i []).length) :
    ls.flatten.getD (((ls.take i).map List.length).sum + j) 0 = (ls.getD i []).getD j 0 := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons l ls ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hj
      simp only [List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.flatten_cons]
      exact List.getD_append _ _ _ _ hj
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getD_cons_succ] at hj
      simp only [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by omega), ← ih hi hj]
      congr 1
      omega

/-- Word `j` of part `i` sits at `partStart ls i + j` in `encParts ls`. -/
theorem encParts_getD_part (ls : List (List ℕ)) {i j : ℕ} (hi : i < ls.length)
    (hj : j < (ls.getD i []).length) :
    (encParts ls).getD (partStart ls i + j) 0 = (ls.getD i []).getD j 0 := by
  unfold encParts partStart
  rw [List.getD_append_right _ _ _ _ (by simp [partStarts_length]; omega)]
  simp only [List.length_cons, partStarts_length]
  rw [← flatten_getD ls hi hj]
  congr 1
  omega

/-- Part `i` of `encParts ls` lies inside it. -/
theorem partStart_add_le (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    partStart ls i + (ls.getD i []).length ≤ (encParts ls).length := by
  rw [← partStart_succ ls hi, ← partStart_length]
  unfold partStart
  have hsum : ((ls.take (i + 1)).map List.length).sum ≤ (ls.map List.length).sum := by
    have h := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop (i + 1) ls)
    simp only [List.map_append, List.sum_append] at h
    omega
  rw [List.take_length]
  omega

/-- Part `i` of `encParts ls`, cut out of it. -/
theorem encParts_drop_take (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    ((encParts ls).drop (partStart ls i)).take (ls.getD i []).length = ls.getD i [] := by
  have hle := partStart_add_le ls hi
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    omega
  · intro j h1 h2
    rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
      ← List.getD_eq_getElem _ 0 h2, encParts_getD_part ls hi h2]

end

/-! ## The parts of a cylinder -/

@[expose] public section

namespace TracedMap

variable {S : Society} {R : Rendition}

/-- The flags of the chords of cell `i` (Section 10): for each ordered pair `(a, b)`
of its terminals, in the order of `R.cells[i].ports`, the flag of the chord from `a` to `b`. The
centre cell has no chords. -/
def chordWords (T : TracedMap S R) (i : Fin R.cells.length) : List ℕ :=
  if hi : i.1 = R.center then []
  else R.cells[i].ports.flatMap fun a =>
    R.cells[i].ports.map fun b => ((T.cellData i hi).chord a b).1

open Classical in
/-- One word per edge of `S`: `1` if the edge lies in the inner graph of the curve `Γ`, and `0` if
not. -/
noncomputable def innerMask (T : TracedMap S R) (arcChoice : Fin R.cells.length → Bool)
    (Γ : List (Fin T.map.F)) : List ℕ :=
  List.ofFn fun e : Fin S.graph.m =>
    if e.1 ∈ (T.innerSubgraph arcChoice Γ).edges then 1 else 0

end TracedMap

/-- The parts of a cylinder: the society `S`, the rendition `R` with its traced map `T` and choice
of sides `arcChoice`, the `s` cycles `C` of the nest `hN`, and the `K` radial paths `P`. The list of
parts is described at the top of this file. -/
noncomputable def cylParts {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) : List (List ℕ) :=
  [[s, K, R.cells.length], S.graph.encode, S.sites, R.encode, T.map.encode,
      [T.outerFlag.1, T.centerFlag.1],
      List.ofFn (fun i => (T.shrunkFace (fun _ => false) i).1),
      List.ofFn (fun i => (T.shrunkFace (fun _ => true) i).1),
      List.ofFn (fun i => (arcChoice i).toNat)] ++
    List.ofFn (fun i => (C i).verts) ++ List.ofFn (fun i => (C i).edges) ++
    List.ofFn (fun k => (P k).verts) ++ List.ofFn (fun k => (P k).edges) ++
    List.ofFn (fun i => T.innerMask arcChoice
      (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))) ++
    List.ofFn T.chordWords

/-- The cylinder written as words: `encParts` of `cylParts`. -/
noncomputable def encodeCylinder {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) : List ℕ :=
  encParts (cylParts T hR arcChoice hN P)

/-- A banked cylinder of Lemmas 10.2 and 10.8 written as words: its cylinder with the `t` radial
paths, red then blue, as the radial paths. This is the input of the fill of Lemma 10.2. -/
noncomputable def encodeBankedCylinder {S : Society} {t : ℕ} (cyl : BankedCylinder S t) :
    List ℕ :=
  encodeCylinder cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials

end

/-! ## Reading the parts of a cylinder -/

public section

/-- Closes a goal about the lengths of explicit lists. -/
local macro "len_tac" : tactic =>
  `(tactic| (simp only [List.length_cons, List.length_nil, List.length_ofFn]; omega))

private theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

namespace TracedMap

variable {S : Society} {R : Rendition}

theorem innerMask_length (T : TracedMap S R) (arcChoice : Fin R.cells.length → Bool)
    (Γ : List (Fin T.map.F)) : (T.innerMask arcChoice Γ).length = S.graph.m := by
  simp [innerMask]

/-- Word `e` of the mask of `Γ` is nonzero exactly when edge `e` lies in the inner graph of `Γ`. -/
theorem innerMask_getD_ne_zero (T : TracedMap S R) (arcChoice : Fin R.cells.length → Bool)
    (Γ : List (Fin T.map.F)) {e : ℕ} (he : e < S.graph.m) :
    (T.innerMask arcChoice Γ).getD e 0 ≠ 0 ↔ e ∈ (T.innerSubgraph arcChoice Γ).edges := by
  unfold innerMask
  rw [getD_ofFn _ ⟨e, he⟩]
  split_ifs with h <;> simp [h]

end TracedMap

section Parts

variable {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
  (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
  {K : ℕ} (P : Fin K → Path)

/-- The number of parts of a cylinder. -/
theorem cylParts_length :
    (cylParts T hR arcChoice hN P).length = 9 + 3 * s + 2 * K + R.cells.length := by
  simp [cylParts]
  omega

private theorem cylParts_head (i : ℕ) (hi : i < 9) :
    (cylParts T hR arcChoice hN P).getD i [] =
      ([[s, K, R.cells.length], S.graph.encode, S.sites, R.encode, T.map.encode,
        [T.outerFlag.1, T.centerFlag.1],
        List.ofFn (fun i => (T.shrunkFace (fun _ => false) i).1),
        List.ofFn (fun i => (T.shrunkFace (fun _ => true) i).1),
        List.ofFn (fun i => (arcChoice i).toNat)] : List (List ℕ)).getD i [] := by
  unfold cylParts
  simp only [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by simpa using hi)]

theorem cylParts_getD_counts :
    (cylParts T hR arcChoice hN P).getD 0 [] = [s, K, R.cells.length] :=
  cylParts_head T hR arcChoice hN P 0 (by omega)

theorem cylParts_getD_graph :
    (cylParts T hR arcChoice hN P).getD 1 [] = S.graph.encode :=
  cylParts_head T hR arcChoice hN P 1 (by omega)

theorem cylParts_getD_sites :
    (cylParts T hR arcChoice hN P).getD 2 [] = S.sites :=
  cylParts_head T hR arcChoice hN P 2 (by omega)

theorem cylParts_getD_rendition :
    (cylParts T hR arcChoice hN P).getD 3 [] = R.encode :=
  cylParts_head T hR arcChoice hN P 3 (by omega)

theorem cylParts_getD_map :
    (cylParts T hR arcChoice hN P).getD 4 [] = T.map.encode :=
  cylParts_head T hR arcChoice hN P 4 (by omega)

theorem cylParts_getD_flags :
    (cylParts T hR arcChoice hN P).getD 5 [] = [T.outerFlag.1, T.centerFlag.1] :=
  cylParts_head T hR arcChoice hN P 5 (by omega)

theorem cylParts_getD_faceA :
    (cylParts T hR arcChoice hN P).getD 6 [] =
      List.ofFn (fun i => (T.shrunkFace (fun _ => false) i).1) :=
  cylParts_head T hR arcChoice hN P 6 (by omega)

theorem cylParts_getD_faceB :
    (cylParts T hR arcChoice hN P).getD 7 [] =
      List.ofFn (fun i => (T.shrunkFace (fun _ => true) i).1) :=
  cylParts_head T hR arcChoice hN P 7 (by omega)

theorem cylParts_getD_arcs :
    (cylParts T hR arcChoice hN P).getD 8 [] = List.ofFn (fun i => (arcChoice i).toNat) :=
  cylParts_head T hR arcChoice hN P 8 (by omega)

/-- Part `9 + i` holds the vertices of cycle `i`. -/
theorem cylParts_getD_ringVerts (i : Fin s) :
    (cylParts T hR arcChoice hN P).getD (9 + i.1) [] = (C i).verts := by
  unfold cylParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac), List.getD_append _ _ _ _ (by len_tac)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
  exact getD_ofFn _ i _

/-- Part `9 + s + i` holds the edges of cycle `i`. -/
theorem cylParts_getD_ringEdges (i : Fin s) :
    (cylParts T hR arcChoice hN P).getD (9 + s + i.1) [] = (C i).edges := by
  unfold cylParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append _ _ _ _ (by len_tac)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn]
  rw [show 9 + s + i.1 - 9 - s = i.1 by omega]
  exact getD_ofFn _ i _

/-- Part `9 + 2s + k` holds the vertices of radial path `k`. -/
theorem cylParts_getD_rayVerts (k : Fin K) :
    (cylParts T hR arcChoice hN P).getD (9 + 2 * s + k.1) [] = (P k).verts := by
  unfold cylParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append _ _ _ _ (by len_tac)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn]
  rw [show 9 + 2 * s + k.1 - 9 - s - s = k.1 by omega]
  exact getD_ofFn _ k _

/-- Part `9 + 2s + K + k` holds the edges of radial path `k`. -/
theorem cylParts_getD_rayEdges (k : Fin K) :
    (cylParts T hR arcChoice hN P).getD (9 + 2 * s + K + k.1) [] = (P k).edges := by
  unfold cylParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append _ _ _ _ (by len_tac)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn]
  rw [show 9 + 2 * s + K + k.1 - 9 - s - s - K = k.1 by omega]
  exact getD_ofFn _ k _

/-- Part `9 + 2s + 2K + i` holds the inner-graph mask of cycle `i`. -/
theorem cylParts_getD_mask (i : Fin s) :
    (cylParts T hR arcChoice hN P).getD (9 + 2 * s + 2 * K + i.1) [] =
      T.innerMask arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i)) := by
  unfold cylParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append _ _ _ _ (by len_tac)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn]
  rw [show 9 + 2 * s + 2 * K + i.1 - 9 - s - s - K - K = i.1 by omega]
  exact getD_ofFn _ i _

/-- Part `9 + 3s + 2K + c` holds the chord flags of cell `c`. -/
theorem cylParts_getD_chords (c : Fin R.cells.length) :
    (cylParts T hR arcChoice hN P).getD (9 + 3 * s + 2 * K + c.1) [] = T.chordWords c := by
  unfold cylParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn]
  rw [show 9 + 3 * s + 2 * K + c.1 - 9 - s - s - K - K - s = c.1 by omega]
  exact getD_ofFn _ c _

end Parts

end

end MinorDecomp
