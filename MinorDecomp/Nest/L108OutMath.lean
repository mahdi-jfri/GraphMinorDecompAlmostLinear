module

public import MinorDecomp.Nest.L108CylRaysMath
public import MinorDecomp.Nest.Lemma108Build
public import MinorDecomp.Nest.Lemma108Contract
public import MinorDecomp.Nest.Lemma108PasteGlue
public import MinorDecomp.Surface.LetterAlgo
public import MinorDecomp.Surface.PasteMain
import MinorDecomp.Wram.FastArithHook

/-!
# Combinatorial and encoding lemmas for the output of `splitEntry`

This file supplies the pure word-level facts used by the Word-RAM builders of the output step
(`L108OutGlue.lean`, `L108Out.lean`):

* `l108OutZl`: the deduplicated deletion list from `setMask n d.Z` and `Z₂l`, with `Nodup`,
  `toFinset = d.Z ∪ Z₂l.toFinset`, and length at most `n`.
* `l108Out_cRed_gap_val0`, `l108Out_cBlue_gap_val0`, `l108Out_cRed_gap_val1`,
  `l108Out_cBlue_gap_val1`: the rotated indices of the `x / 2` red and blue legs of each gap are
  four consecutive integer intervals inside the strictly increasing gap lists `dr.pc.gap o`,
  enabling an `O(nG o)` scan to build `dr.kmap o`.
* `l108Out_childCyl_encode`, `l108Out_childCyl_length_le`: `encodeBankedCylinder (dr.childCyl bc o)`
  equals the radial path path-reindexing of part `6 + o` of `bc.childrenWords` by `dr.kmap o`, and
  is no longer than that part.
* `l108Out_childrenParts_*`, `l108Out_isListedBy`, `l108Out_i107Parts_*`, `l108Out_dParts_0`,
  `l108Out_asgParts_0`: exact part indices and slices of the input word arrays.
* `l108OutCellOff`, `l108Out_rend_cell_*`, `l108Out_glueRend_words_eq`, `l108Out_total_length_le`:
  cell-offset traversal of `Rendition.encode`, word-level decomposition of `l108GlueRend.words`,
  and the linear output length bound.
* `l108Out_assn_split_part`: splitting `Assn.list p (encParts ls)` to expose part `i`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## Deletion list `l108OutZl` -/

/-- The combined deletion list built by masking `Z₁` and `Z₂l` over `0 .. n - 1` and collecting
all marked vertices in increasing order. -/
def l108OutZl (n : ℕ) (Z₁ : Finset ℕ) (Z₂l : List ℕ) : List ℕ :=
  (List.range n).filter (fun v => decide (v ∈ Z₁ ∨ v ∈ Z₂l))

theorem l108OutZl_nodup (n : ℕ) (Z₁ : Finset ℕ) (Z₂l : List ℕ) :
    (l108OutZl n Z₁ Z₂l).Nodup :=
  List.nodup_range.filter _

theorem l108OutZl_length_le (n : ℕ) (Z₁ : Finset ℕ) (Z₂l : List ℕ) :
    (l108OutZl n Z₁ Z₂l).length ≤ n := by
  unfold l108OutZl
  calc ((List.range n).filter _).length ≤ (List.range n).length := List.length_filter_le _ _
    _ = n := List.length_range

theorem l108OutZl_toFinset {n : ℕ} {Z₁ : Finset ℕ} {Z₂l : List ℕ}
    (h1 : ∀ z ∈ Z₁, z < n) (h2 : ∀ z ∈ Z₂l, z < n) :
    (l108OutZl n Z₁ Z₂l).toFinset = Z₁ ∪ Z₂l.toFinset := by
  ext v
  simp only [l108OutZl, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_union]
  constructor
  · exact fun h => h.2
  · intro hv
    refine ⟨?_, hv⟩
    rcases hv with hv | hv
    · exact h1 v hv
    · exact h2 v hv

/-- The combined boolean mask word for `Z₁` and `Z₂l`. -/
def l108OutMask (n : ℕ) (Z₁ : Finset ℕ) (Z₂l : List ℕ) : List ℕ :=
  List.ofFn (fun v : Fin n => if v.1 ∈ Z₁ ∨ v.1 ∈ Z₂l then 1 else 0)

theorem l108OutMask_length (n : ℕ) (Z₁ : Finset ℕ) (Z₂l : List ℕ) :
    (l108OutMask n Z₁ Z₂l).length = n := by
  simp [l108OutMask]

theorem l108OutMask_getElem {n : ℕ} {Z₁ : Finset ℕ} {Z₂l : List ℕ} {v : ℕ} (hv : v < n) :
    (l108OutMask n Z₁ Z₂l)[v]'(by rw [l108OutMask_length]; exact hv) =
      if v ∈ Z₁ ∨ v ∈ Z₂l then 1 else 0 := by
  simp [l108OutMask]

/-- Updating `setMask n Z₁` with `1` at every vertex of `Z₂l` yields `l108OutMask n Z₁ Z₂l`. -/
theorem l108OutMask_set_step {n : ℕ} {Z₁ : Finset ℕ} {Z₂l : List ℕ} {k : ℕ}
    (hk : k < Z₂l.length) (_hlt : Z₂l[k]'hk < n) :
    (l108OutMask n Z₁ (Z₂l.take k)).set (Z₂l[k]'hk) 1 =
      l108OutMask n Z₁ (Z₂l.take (k + 1)) := by
  apply List.ext_getElem
  · simp [l108OutMask_length]
  · intro v h1 h2
    have hv : v < n := by simpa [l108OutMask_length] using h2
    have htake : Z₂l.take (k + 1) = Z₂l.take k ++ [Z₂l[k]'hk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
    have hmem : ∀ w, w ∈ Z₂l.take (k + 1) ↔ w ∈ Z₂l.take k ∨ w = Z₂l[k]'hk := fun w => by
      rw [htake, List.mem_append, List.mem_singleton]
    rw [l108OutMask_getElem hv]
    by_cases hveq : v = Z₂l[k]'hk
    · subst hveq
      rw [List.getElem_set_self]
      simp [hmem]
    · rw [List.getElem_set_ne (Ne.symm hveq), l108OutMask_getElem hv]
      simp [hmem, hveq]

theorem l108OutMask_zero (n : ℕ) (Z₁ : Finset ℕ) :
    l108OutMask n Z₁ [] = setMask n (Z₁ : Set ℕ) := by
  unfold l108OutMask setMask
  congr 1; funext v
  simp

/-! ## Child radial path reindexing (`dr.kmap o`) -/

section ChildKmap

open SplitInput (opL opR op_cases)

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ} {dr : I.Drawn D}

theorem l108Out_shift_le_half_sub_x : dr.pc.shift + x ≤ I.t / 2 := by
  have := I.u_ge; have := I.half_eq; have := I.t_eq; have := I.u_def
  have := dr.pc.sel0_lt
  unfold SplitInput.PlanarChoice.shift
  wr_omega

theorem l108Out_cRed_gap_val0 (i : Fin (x / 2)) :
    (dr.pc.gap opL (dr.cRed opL i)).1 = (I.t / 2 - x - dr.pc.shift) + i.1 := by
  have hsh := l108Out_shift_le_half_sub_x (dr := dr)
  have h := dr.redK_val opL ⟨i.1, SplitInput.Drawn.half_lt i⟩
  change (dr.pc.gap opL (dr.cRed opL i)).1 = _ at h
  rw [h, show (opL : Fin BandKind.planar.openings).1 = 0 from rfl, dr.pc.redLeg_rot_val0]
  dsimp only []
  wr_omega

theorem l108Out_cBlue_gap_val0 (j : Fin (x / 2)) :
    (dr.pc.gap opL (dr.cBlue opL j)).1 = (I.t / 2 - dr.pc.shift) + j.1 := by
  have hsh := l108Out_shift_le_half_sub_x (dr := dr)
  have h := dr.blueK_val opL ⟨j.1, SplitInput.Drawn.half_lt j⟩
  change (dr.pc.gap opL (dr.cBlue opL j)).1 = _ at h
  rw [h, show (opL : Fin BandKind.planar.openings).1 = 0 from rfl, dr.pc.blueLeg_rot_val0]
  dsimp only []
  wr_omega

theorem l108Out_cRed_gap_val1 (i : Fin (x / 2)) :
    (dr.pc.gap opR (dr.cRed opR i)).1 = (I.t - dr.pc.shift) + i.1 := by
  have hsh := l108Out_shift_le_half_sub_x (dr := dr)
  have := I.half_eq
  have h := dr.redK_val opR ⟨i.1, SplitInput.Drawn.half_lt i⟩
  change (dr.pc.gap opR (dr.cRed opR i)).1 = _ at h
  rw [h, show (opR : Fin BandKind.planar.openings).1 = 1 from rfl, dr.pc.redLeg_rot_val1]
  dsimp only []
  wr_omega

theorem l108Out_cBlue_gap_val1 (j : Fin (x / 2)) :
    (dr.pc.gap opR (dr.cBlue opR j)).1 = (I.t - x - dr.pc.shift) + j.1 := by
  have hsh := l108Out_shift_le_half_sub_x (dr := dr)
  have := I.half_eq; have := I.t_eq
  have h := dr.blueK_val opR ⟨j.1, SplitInput.Drawn.half_lt j⟩
  change (dr.pc.gap opR (dr.cBlue opR j)).1 = _ at h
  rw [h, show (opR : Fin BandKind.planar.openings).1 = 1 from rfl, dr.pc.blueLeg_rot_val1]
  dsimp only []
  wr_omega

/-- The word list of `dr.kmap o` splits into the `x / 2` red gap indices followed by the `x / 2`
blue gap indices. -/
theorem l108Out_kmapWords_split (o : Fin BandKind.planar.openings) :
    List.ofFn (fun idx : Fin x => (dr.kmap o idx).1) =
      List.ofFn (fun i : Fin (x / 2) => (dr.cRed o i).1) ++
      List.ofFn (fun j : Fin (x / 2) => (dr.cBlue o j).1) := by
  have hx := I.hx_even
  apply List.ext_getElem
  · simp; wr_omega
  · intro idx h1 h2
    have hidx : idx < x := by simpa using h1
    rw [List.getElem_ofFn]
    by_cases hlt : idx < x / 2
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_ofFn,
        dr.kmap_of_lt o ⟨idx, hidx⟩ hlt]
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_ofFn,
        dr.kmap_of_ge o ⟨idx, hidx⟩ hlt]
      simp

/-- Uniqueness of range match in a strictly monotone gap array: if `(gap o k).1 = lo + d` and
`(gap o (tgt d)).1 = lo + d`, then `k = tgt d`. -/
theorem l108Out_gap_unique (o : Fin BandKind.planar.openings) {k₁ k₂ : Fin (dr.pc.nG o)}
    (h : (dr.pc.gap o k₁).1 = (dr.pc.gap o k₂).1) : k₁ = k₂ :=
  (dr.pc.gap_strictMono o).injective (Fin.ext h)

/-- `encodeBankedCylinder (dr.childCyl bc o)` is literally the radial path path-reindexing of `bc`'s
child cylinder for opening `o` along `dr.kmap o`. -/
theorem l108Out_childCyl_encode {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
    (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side)
    (o : Fin BandKind.planar.openings) :
    encodeBankedCylinder (dr.childCyl bc o) =
      encodeCylinder (bc.T' o) (bc.hR' o) (bc.arcChoice' o) (bc.hN' o) (bc.P' o ∘ dr.kmap o) := by
  unfold encodeBankedCylinder
  have hall : (dr.childCyl bc o).allRadials = bc.P' o ∘ dr.kmap o :=
    funext (dr.childCyl_allRadials bc o)
  rw [hall]
  rfl

/-- Reindexing the child cylinder by `dr.kmap o` does not increase its encoded length. -/
theorem l108Out_childCyl_length_le {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin BandKind.planar.openings)}
    (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side)
    (o : Fin BandKind.planar.openings) :
    (encodeBankedCylinder (dr.childCyl bc o)).length ≤
      (encodeCylinder (bc.T' o) (bc.hR' o) (bc.arcChoice' o) (bc.hN' o) (bc.P' o)).length := by
  rw [l108Out_childCyl_encode]
  exact l108Cyl_encode_length_le_of_inj _ _ _ _ (bc.P' o) (dr.kmap_injective o)

end ChildKmap

/-! ## Parts of `bc.childrenWords`, `I107.enc`, `d.words`, and `asgEnc` -/

section InputParts

open SplitInput (opL opR)

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {r : ℕ} {blk : Fin (BandKind.planar.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin BandKind.planar.openings → ℕ}
  {gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K}
  {pic : BandPicture D p n T hR arcChoice hN P c .planar r blk L Gd gpairs nG gap}
  {m q : ℕ} {hmq : m + q = 3 * n} {hq : 0 < q} {Z₂ : Finset ℕ}
  {side : ℕ → Option (Fin BandKind.planar.openings)}
  (bc : BandChildren pic m q hmq hq Z₂ side)

/-- The vertex embedding list of opening `o`. -/
def l108OutVl (o : Fin BandKind.planar.openings) : List ℕ :=
  List.ofFn (fun u : Fin (bc.S' o).graph.n => (bc.emb o).vEmb u)

/-- The edge embedding list of opening `o`. -/
def l108OutEl (o : Fin BandKind.planar.openings) : List ℕ :=
  List.ofFn (fun i : Fin (bc.S' o).graph.m => (bc.emb o).eEmb i)

theorem l108Out_isListedBy (o : Fin BandKind.planar.openings) :
    (bc.emb o).IsListedBy (l108OutVl bc o) (l108OutEl bc o) := by
  refine ⟨by simp [l108OutVl], by simp [l108OutEl], ?_, ?_⟩
  · intro u hu
    rw [List.getD_eq_getElem _ _ (by simp [l108OutVl]; exact hu)]
    simp [l108OutVl]
  · intro i hi
    rw [List.getD_eq_getElem _ _ (by simp [l108OutEl]; exact hi)]
    simp [l108OutEl]

private theorem l108Out_ofFn_op {α : Type*} (f : Fin BandKind.planar.openings → α) :
    List.ofFn f = [f opL, f opR] := by
  apply List.ext_getElem
  · simp; rfl
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    rcases i with _ | _ | i
    · rfl
    · rfl
    · exfalso; change _ < 2 at h1; wr_omega

theorem l108Out_childrenParts_eq :
    bc.childrenParts =
      [bc.B.encode,
       [(bc.holes opL).1, (bc.holes opR).1],
       l108OutVl bc opL,
       l108OutVl bc opR,
       l108OutEl bc opL,
       l108OutEl bc opR,
       encodeCylinder (bc.T' opL) (bc.hR' opL) (bc.arcChoice' opL) (bc.hN' opL) (bc.P' opL),
       encodeCylinder (bc.T' opR) (bc.hR' opR) (bc.arcChoice' opR) (bc.hN' opR) (bc.P' opR),
       List.ofFn (fun k => bc.rayEnd opL k),
       List.ofFn (fun k => bc.rayEnd opR k)] := by
  unfold BandChildren.childrenParts l108OutVl l108OutEl
  simp only [l108Out_ofFn_op, List.cons_append, List.nil_append]

theorem l108Out_childrenParts_length : bc.childrenParts.length = 10 := by
  rw [l108Out_childrenParts_eq]; rfl

theorem l108Out_i107Parts_eq (I107 : Lemma107PlanarInput) :
    I107.parts =
      [encodeCylinder I107.T I107.hR I107.arcChoice I107.hN I107.P,
       (Transaction.mk I107.L).encode,
       (Transaction.mk I107.Gd).encode,
       I107.gpairs.flatMap (fun x => [x.1, x.2]),
       List.ofFn (fun j => (I107.blk j).1),
       List.ofFn (fun k => (I107.gap opL k).1),
       List.ofFn (fun k => (I107.gap opR k).1)] := by
  unfold Lemma107PlanarInput.parts
  simp only [l108Out_ofFn_op, List.cons_append, List.nil_append]

theorem l108Out_i107Parts_length (I107 : Lemma107PlanarInput) : I107.parts.length = 7 := by
  rw [l108Out_i107Parts_eq]; rfl

theorem l108Out_dParts_getD_0 {I107 : Lemma107PlanarInput} (d : I107.Drawing D) :
    d.parts.getD 0 [] = setMask I107.S.graph.n d.Z ∧ 1 ≤ d.parts.length := by
  unfold BandSphereData.parts
  simp

end InputParts

/-! ## Cell offset traversal of `Rendition.encode` and `l108GlueRend.words` -/

/-- Word length of `Cell.encode c`. -/
theorem l108Out_cell_encode_length (c : Cell) :
    c.encode.length = 4 + c.ports.length + c.verts.length + c.edges.length := by
  simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]
  wr_omega

/-- Byte/word offset of cell `k` inside `cells.flatMap Cell.encode`. -/
def l108OutCellOff (cells : List Cell) (k : ℕ) : ℕ :=
  ((cells.take k).flatMap Cell.encode).length

theorem l108OutCellOff_succ (cells : List Cell) {k : ℕ} (hk : k < cells.length) :
    l108OutCellOff cells (k + 1) =
      l108OutCellOff cells k + (cells[k]'hk).encode.length := by
  unfold l108OutCellOff
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatMap_append,
    List.flatMap_singleton, List.length_append]

theorem l108OutCellOff_length (cells : List Cell) :
    l108OutCellOff cells cells.length = (cells.flatMap Cell.encode).length := by
  unfold l108OutCellOff
  rw [List.take_length]

theorem l108OutCellOff_le (cells : List Cell) {k : ℕ} (_hk : k ≤ cells.length) :
    l108OutCellOff cells k ≤ (cells.flatMap Cell.encode).length := by
  rw [← l108OutCellOff_length]
  unfold l108OutCellOff
  have h : cells = cells.take k ++ cells.drop k := (List.take_append_drop k cells).symm
  conv_rhs => rw [List.take_length, h, List.flatMap_append, List.length_append]
  wr_omega

/-- Word `0` of `R.encode` is `R.map.F`. -/
theorem l108Out_rend_encode_getElem_F (R : Rendition) :
    R.encode[0]'(by simp [Rendition.encode, surf_encode_length]) = R.map.F := by
  simp only [Rendition.encode, NodeMap.encode, Map.encode, List.cons_append, List.getElem_cons_zero]

/-- `R.encode` decomposes as `R.map.encode ++ [R.outer, R.cells.length] ++ R.cells.flatMap Cell.encode ++ [R.center]`. -/
theorem l108Out_rend_encode_eq (R : Rendition) :
    R.encode = R.map.encode ++ [R.outer, R.cells.length] ++
      R.cells.flatMap Cell.encode ++ [R.center] := by
  simp only [Rendition.encode, List.cons_append, List.nil_append, List.append_assoc]

theorem l108Out_rend_encode_length (R : Rendition) :
    R.encode.length = 4 + 4 * R.map.F + (R.cells.flatMap Cell.encode).length := by
  rw [l108Out_rend_encode_eq]
  simp only [List.length_append, List.length_cons, List.length_nil, surf_encode_length]
  wr_omega

/-- Reading `R.map.encode`, `R.outer`, and `R.cells.length` from `R.encode`. -/
theorem l108Out_rend_header (R : Rendition) :
    R.encode.take (1 + 4 * R.map.F) = R.map.encode ∧
    R.encode[1 + 4 * R.map.F]'(by rw [l108Out_rend_encode_length]; wr_omega) = R.outer ∧
    R.encode[2 + 4 * R.map.F]'(by rw [l108Out_rend_encode_length]; wr_omega) = R.cells.length := by
  have hm := surf_encode_length R.map
  refine ⟨?_, ?_, ?_⟩
  · rw [l108Out_rend_encode_eq, List.append_assoc, List.append_assoc, ← hm, List.take_left]
  · rw [← List.getD_eq_getElem _ 0, l108Out_rend_encode_eq, List.append_assoc, List.append_assoc,
      List.getD_append_right _ _ _ _ (by wr_omega), hm, Nat.sub_self]
    rfl
  · rw [← List.getD_eq_getElem _ 0, l108Out_rend_encode_eq, List.append_assoc, List.append_assoc,
      List.getD_append_right _ _ _ _ (by wr_omega), hm,
      show 2 + 4 * R.map.F - (1 + 4 * R.map.F) = 1 by wr_omega]
    rfl

/-- Slice of cell `k` inside `R.encode` at `3 + 4 * R.map.F + l108OutCellOff R.cells k`. -/
theorem l108Out_rend_cell_slice (R : Rendition) {k : ℕ} (hk : k < R.cells.length) :
    let off := 3 + 4 * R.map.F + l108OutCellOff R.cells k
    let c := R.cells[k]'hk
    (R.encode.drop off).take c.encode.length = c.encode := by
  intro off c
  have hpre : R.encode =
      (R.map.encode ++ [R.outer, R.cells.length] ++ (R.cells.take k).flatMap Cell.encode) ++
      c.encode ++
      ((R.cells.drop (k + 1)).flatMap Cell.encode ++ [R.center]) := by
    have hsplit : R.cells = R.cells.take k ++ c :: R.cells.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
    have hfm : R.cells.flatMap Cell.encode =
        (R.cells.take k).flatMap Cell.encode ++ c.encode ++
        (R.cells.drop (k + 1)).flatMap Cell.encode := by
      conv_lhs => rw [hsplit]
      simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rw [l108Out_rend_encode_eq, hfm]
    simp only [List.append_assoc]
  have hoff : (R.map.encode ++ [R.outer, R.cells.length] ++
      (R.cells.take k).flatMap Cell.encode).length = off := by
    simp only [List.length_append, List.length_cons, List.length_nil, surf_encode_length]
    dsimp only [off, l108OutCellOff]; wr_omega
  rw [hpre, List.append_assoc, ← hoff, List.drop_left, List.take_left]

/-- Exact field reads of cell `k` inside `R.encode` at
`off = 3 + 4 * R.map.F + l108OutCellOff R.cells k`. -/
theorem l108Out_rend_cell_fields (R : Rendition) {k : ℕ} (hk : k < R.cells.length) :
    let off := 3 + 4 * R.map.F + l108OutCellOff R.cells k
    let c := R.cells[k]'hk
    off + c.encode.length ≤ R.encode.length ∧
    R.encode[off]'(by
      have := l108OutCellOff_succ R.cells hk
      have := l108OutCellOff_le R.cells (show k + 1 ≤ R.cells.length by wr_omega)
      have := l108Out_rend_encode_length R
      have := l108Out_cell_encode_length c
      dsimp only [off, c] at *; wr_omega) = c.ports.length ∧
    (R.encode.drop (off + 1)).take c.ports.length = c.ports ∧
    R.encode[off + 1 + c.ports.length]'(by
      have := l108OutCellOff_succ R.cells hk
      have := l108OutCellOff_le R.cells (show k + 1 ≤ R.cells.length by wr_omega)
      have := l108Out_rend_encode_length R
      have := l108Out_cell_encode_length c
      dsimp only [off, c] at *; wr_omega) = c.verts.length ∧
    R.encode[off + 2 + c.ports.length + c.verts.length]'(by
      have := l108OutCellOff_succ R.cells hk
      have := l108OutCellOff_le R.cells (show k + 1 ≤ R.cells.length by wr_omega)
      have := l108Out_rend_encode_length R
      have := l108Out_cell_encode_length c
      dsimp only [off, c] at *; wr_omega) = c.edges.length ∧
    R.encode[off + 3 + c.ports.length + c.verts.length + c.edges.length]'(by
      have := l108OutCellOff_succ R.cells hk
      have := l108OutCellOff_le R.cells (show k + 1 ≤ R.cells.length by wr_omega)
      have := l108Out_rend_encode_length R
      have := l108Out_cell_encode_length c
      dsimp only [off, c] at *; wr_omega) = c.face := by
  intro off c
  have hsucc := l108OutCellOff_succ R.cells hk
  have hle := l108OutCellOff_le R.cells (show k + 1 ≤ R.cells.length by wr_omega)
  have hRlen := l108Out_rend_encode_length R
  have hclen := l108Out_cell_encode_length c
  have hbound : off + c.encode.length ≤ R.encode.length := by dsimp [off, c] at *; wr_omega
  have hsl := l108Out_rend_cell_slice R hk
  have hget : ∀ i (hi : i < c.encode.length),
      R.encode[off + i]'(by wr_omega) = c.encode[i]'hi := fun i hi => by
    have h1 : ((R.encode.drop off).take c.encode.length)[i]'(by
        rw [List.length_take, List.length_drop]; wr_omega) = c.encode[i]'hi := by
      rw [List.getElem_of_eq hsl]
    simpa [List.getElem_take, List.getElem_drop] using h1
  have hcEq : c.encode =
      [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
      [c.edges.length] ++ c.edges ++ [c.face] := by
    simp only [Cell.encode, encList, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨hbound, ?_, ?_, ?_, ?_, ?_⟩
  · have := hget 0 (by wr_omega); simpa [hcEq] using this
  · have h1 : (R.encode.drop (off + 1)).take c.ports.length =
        ((R.encode.drop off).take c.encode.length |>.drop 1).take c.ports.length := by
      rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by wr_omega)]
    rw [h1, hsl, hcEq]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.append_assoc, List.take_left]
  · simp only [show off + 1 + c.ports.length = off + (1 + c.ports.length) by wr_omega]
    rw [hget (1 + c.ports.length) (by wr_omega), ← List.getD_eq_getElem _ 0, hcEq]
    have hpre : ([c.ports.length] ++ c.ports).length = 1 + c.ports.length := by simp; wr_omega
    simp only [List.append_assoc]
    rw [← List.append_assoc [c.ports.length], List.getD_append_right _ _ _ _ (by wr_omega), hpre,
      Nat.sub_self]
    rfl
  · simp only [show off + 2 + c.ports.length + c.verts.length =
        off + (2 + c.ports.length + c.verts.length) by wr_omega]
    rw [hget (2 + c.ports.length + c.verts.length) (by wr_omega), ← List.getD_eq_getElem _ 0, hcEq]
    have hpre : ([c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts).length =
        2 + c.ports.length + c.verts.length := by simp; wr_omega
    simp only [List.append_assoc]
    rw [← List.append_assoc [c.ports.length], ← List.append_assoc ([c.ports.length] ++ c.ports),
      ← List.append_assoc ([c.ports.length] ++ c.ports ++ [c.verts.length]),
      List.getD_append_right _ _ _ _ (by wr_omega), hpre, Nat.sub_self]
    rfl
  · simp only [show off + 3 + c.ports.length + c.verts.length + c.edges.length =
        off + (3 + c.ports.length + c.verts.length + c.edges.length) by wr_omega]
    rw [hget (3 + c.ports.length + c.verts.length + c.edges.length) (by wr_omega),
      ← List.getD_eq_getElem _ 0, hcEq]
    have hpre : ([c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
        [c.edges.length] ++ c.edges).length =
        3 + c.ports.length + c.verts.length + c.edges.length := by simp; wr_omega
    rw [List.getD_append_right _ _ _ _ (by wr_omega), hpre, Nat.sub_self]
    rfl

/-! ## `l108GlueRend.words` and total output length bound -/

section GlueWords

open SplitInput (opL opR op_cases)

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {r : ℕ} {blk : Fin (BandKind.planar.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin BandKind.planar.openings → ℕ}
  {gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K}
  {pic : BandPicture D p n T hR arcChoice hN P c .planar r blk L Gd gpairs nG gap}
  {m q : ℕ} {hmq : m + q = 3 * n} {hq : 0 < q} {Z₂ : Finset ℕ}
  {side : ℕ → Option (Fin BandKind.planar.openings)}
  (bc : BandChildren pic m q hmq hq Z₂ side)

/-- The filtered cell list matching `bc.ordCells` by raw index `k < nc`. -/
def l108OutOrdCellsOf (cells : List Cell) (h0 h1 : ℕ) : List Cell :=
  ((List.range cells.length).filter (fun k => decide (k ≠ h0 ∧ k ≠ h1))).map
    (fun k => cells.getD k ⟨[], [], [], 0⟩)

theorem l108Out_ordCells_eq :
    bc.ordCells = l108OutOrdCellsOf bc.B.cells (bc.holes opL).1 (bc.holes opR).1 := by
  unfold BandChildren.ordCells BandChildren.ordIdx l108OutOrdCellsOf
  have hp : ∀ i : Fin bc.B.cells.length,
      decide (∀ o, i ≠ bc.holes o) = decide (i.1 ≠ (bc.holes opL).1 ∧ i.1 ≠ (bc.holes opR).1) := by
    intro i
    simp only [decide_eq_decide]
    constructor
    · intro h
      exact ⟨fun e => h opL (Fin.ext e), fun e => h opR (Fin.ext e)⟩
    · rintro ⟨h0, h1⟩ o
      rcases op_cases o with rfl | rfl
      · exact fun e => h0 (congrArg Fin.val e)
      · exact fun e => h1 (congrArg Fin.val e)
  simp only [hp]
  have hmap : ∀ l : List (Fin bc.B.cells.length),
      (l.filter (fun i => decide (i.1 ≠ (bc.holes opL).1 ∧ i.1 ≠ (bc.holes opR).1))).map
        (fun i => bc.B.cells[i]) =
      ((l.map Fin.val).filter (fun k => decide (k ≠ (bc.holes opL).1 ∧ k ≠ (bc.holes opR).1))).map
        (fun k => bc.B.cells.getD k ⟨[], [], [], 0⟩) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases ha : a.1 ≠ (bc.holes opL).1 ∧ a.1 ≠ (bc.holes opR).1
      · rw [decide_eq_true ha]
        simp only [↓reduceIte, List.map_cons, ih, List.getD_eq_getElem _ _ a.2]; rfl
      · rw [decide_eq_false ha]
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
  rw [hmap (List.finRange bc.B.cells.length)]
  have hval : (List.finRange bc.B.cells.length).map Fin.val = List.range bc.B.cells.length := by
    apply List.ext_getElem <;> simp
  rw [hval]

/-- Number of non-vortex cells is `bc.B.cells.length - 2`. -/
theorem l108Out_ordCells_length : bc.ordCells.length + 2 = bc.B.cells.length := by
  have hne : bc.holes opL ≠ bc.holes opR := fun h => by
    have := bc.holes_inj h
    exact (by decide : opL ≠ opR) this
  have h1 : (bc.ordIdx).length = (bc.ordIdx).toFinset.card :=
    (List.toFinset_card_of_nodup (bc.ordIdx_nodup)).symm
  have hset : (bc.ordIdx).toFinset = (Finset.univ \ {bc.holes opL, bc.holes opR}) := by
    ext i
    simp only [List.mem_toFinset, BandChildren.mem_ordIdx, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · exact fun h => ⟨h opL, h opR⟩
    · rintro ⟨h0, h1⟩ o
      rcases op_cases o with rfl | rfl <;> assumption
  have hsub : ({bc.holes opL, bc.holes opR} : Finset (Fin bc.B.cells.length)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hcard : ({bc.holes opL, bc.holes opR} : Finset (Fin bc.B.cells.length)).card = 2 :=
    Finset.card_pair hne
  rw [BandChildren.ordCells_length, h1, hset, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    Finset.card_univ, Fintype.card_fin, hcard]
  have h2le : 2 ≤ bc.B.cells.length := by
    have := Finset.card_le_card hsub
    simpa [hcard] using this
  wr_omega

/-- Word-level decomposition of `(l108GlueRend (bc.twoHoleDisk hports) vl₁ el₁ vl₂ el₂).words`. -/
theorem l108Out_glueRend_words_eq (hports : ∀ o, 4 ≤ (bc.hole o).ports.length)
    (vl₁ el₁ vl₂ el₂ : List ℕ) :
    (l108GlueRend (bc.twoHoleDisk hports) vl₁ el₁ vl₂ el₂).words =
      bc.B.map.encode ++ [bc.B.cells.length + 1] ++
      (l108OuterCell S.sites bc.B.outer).encode ++
      (Cell.mk (bc.hole opR).ports vl₂ el₂ (bc.hole opR).face).encode ++
      (Cell.mk (bc.hole opL).ports vl₁ el₁ (bc.hole opL).face).encode ++
      (l108OutOrdCellsOf bc.B.cells (bc.holes opL).1 (bc.holes opR).1).flatMap Cell.encode := by
  have hlen := l108Out_ordCells_length bc
  have hord := l108Out_ordCells_eq bc
  have hlen' : (l108OutOrdCellsOf bc.B.cells (bc.holes opL).1 (bc.holes opR).1).length + 1 + 1 + 1 =
      bc.B.cells.length + 1 := by rw [← hord]; wr_omega
  unfold SurfaceRendition.words l108GlueRend
  simp only [BandChildren.twoHoleDisk, List.length_cons, List.flatMap_cons, hord, hlen',
    List.cons_append, List.nil_append, List.append_assoc]

/-- The flattened non-vortex cells plus the two hole cells have total encoded length equal to
`bc.B.cells.flatMap Cell.encode`. -/
theorem l108Out_ordCells_flatMap_le :
    (bc.hole opL).encode.length + (bc.hole opR).encode.length +
      (bc.ordCells.flatMap Cell.encode).length = (bc.B.cells.flatMap Cell.encode).length := by
  have hne : bc.holes opL ≠ bc.holes opR := fun h =>
    (by decide : opL ≠ opR) (bc.holes_inj h)
  have hsumB : (bc.B.cells.flatMap Cell.encode).length =
      ∑ i : Fin bc.B.cells.length, (bc.B.cells[i]).encode.length := by
    rw [List.length_flatMap, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  have hsumO : (bc.ordCells.flatMap Cell.encode).length =
      ∑ i ∈ (bc.ordIdx).toFinset, (bc.B.cells[i]).encode.length := by
    rw [BandChildren.ordCells, List.length_flatMap, List.map_map,
      ← List.sum_toFinset _ bc.ordIdx_nodup]
    rfl
  have hset : (bc.ordIdx).toFinset = Finset.univ \ {bc.holes opL, bc.holes opR} := by
    ext i
    simp only [List.mem_toFinset, BandChildren.mem_ordIdx, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · exact fun h => ⟨h opL, h opR⟩
    · rintro ⟨h0, h1⟩ o
      rcases op_cases o with rfl | rfl <;> assumption
  have hsub : ({bc.holes opL, bc.holes opR} : Finset (Fin bc.B.cells.length)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [hsumB, hsumO, hset]
  have hadd := Finset.sum_sdiff hsub (f := fun i : Fin bc.B.cells.length => (bc.B.cells[i]).encode.length)
  rw [Finset.sum_pair hne] at hadd
  unfold BandChildren.hole
  wr_omega

/-- Length upper bound for `(l108GlueRend (bc.twoHoleDisk hports) vl₁ el₁ vl₂ el₂).words`. -/
theorem l108Out_glueRend_length_le (hports : ∀ o, 4 ≤ (bc.hole o).ports.length)
    (vl₁ el₁ vl₂ el₂ : List ℕ) :
    (l108GlueRend (bc.twoHoleDisk hports) vl₁ el₁ vl₂ el₂).words.length ≤
      bc.B.encode.length + 2 * S.sites.length + vl₁.length + el₁.length +
        vl₂.length + el₂.length + 13 := by
  rw [l108Out_glueRend_words_eq bc hports vl₁ el₁ vl₂ el₂, ← l108Out_ordCells_eq bc]
  have hord := l108Out_ordCells_flatMap_le bc
  have hBlen := l108Out_rend_encode_length bc.B
  have hMlen := surf_encode_length bc.B.map
  have hL := l108Out_cell_encode_length (bc.hole opL)
  have hR := l108Out_cell_encode_length (bc.hole opR)
  have hO := l108Out_cell_encode_length (l108OuterCell S.sites bc.B.outer)
  have hC1 := l108Out_cell_encode_length ⟨(bc.hole opL).ports, vl₁, el₁, (bc.hole opL).face⟩
  have hC2 := l108Out_cell_encode_length ⟨(bc.hole opR).ports, vl₂, el₂, (bc.hole opR).face⟩
  simp only [List.length_append, List.length_cons, List.length_nil, l108OuterCell] at hO hC1 hC2 ⊢
  wr_omega

/-- Sum of lengths of parts `0, 2, 3, 4, 5, 6, 7` of `bc.childrenWords` is at most
`bc.childrenWords.length`. -/
theorem l108Out_childrenParts_sum_le :
    bc.B.encode.length + (l108OutVl bc opL).length + (l108OutVl bc opR).length +
      (l108OutEl bc opL).length + (l108OutEl bc opR).length +
      (encodeCylinder (bc.T' opL) (bc.hR' opL) (bc.arcChoice' opL) (bc.hN' opL) (bc.P' opL)).length +
      (encodeCylinder (bc.T' opR) (bc.hR' opR) (bc.arcChoice' opR) (bc.hN' opR) (bc.P' opR)).length ≤
      bc.childrenWords.length := by
  unfold BandChildren.childrenWords
  rw [encParts_length, l108Out_childrenParts_eq]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  wr_omega

/-- Combined output length bound for `st1Enc`, `st2Enc`, and `glueEnc`. -/
theorem l108Out_total_length_le {st1Len st2Len : ℕ}
    (hports : ∀ o, 4 ≤ (bc.hole o).ports.length) (Zl : List ℕ) (hZl : Zl.length ≤ S.graph.n)
    (h1 : st1Len ≤
      (encodeCylinder (bc.T' opL) (bc.hR' opL) (bc.arcChoice' opL) (bc.hN' opL) (bc.P' opL)).length)
    (h2 : st2Len ≤
      (encodeCylinder (bc.T' opR) (bc.hR' opR) (bc.arcChoice' opR) (bc.hN' opR) (bc.P' opR)).length) :
    let vl₁ := l108OutVl bc opL
    let el₁ := l108OutEl bc opL
    let vl₂ := l108OutVl bc opR
    let el₂ := l108OutEl bc opR
    let glueEnc := encParts [Zl, (l108GlueRend (bc.twoHoleDisk hports) vl₁ el₁ vl₂ el₂).words,
      vl₁, el₁, vl₂, el₂]
    st1Len + st2Len + glueEnc.length ≤
      S.graph.n + 2 * S.sites.length + 2 * bc.childrenWords.length + 21 := by
  intro vl₁ el₁ vl₂ el₂ glueEnc
  have hgl : glueEnc.length = 8 + Zl.length +
      (l108GlueRend (bc.twoHoleDisk hports) vl₁ el₁ vl₂ el₂).words.length +
      vl₁.length + el₁.length + vl₂.length + el₂.length := by
    simp only [glueEnc, encParts_length, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    wr_omega
  have hrend := l108Out_glueRend_length_le bc hports vl₁ el₁ vl₂ el₂
  have hsum := l108Out_childrenParts_sum_le bc
  dsimp only [vl₁, el₁, vl₂, el₂] at hgl hrend ⊢
  wr_omega

end GlueWords

/-! ## Separation-logic splitting of `encParts` -/

/-- Expose part `i` of `encParts ls` as a separate `Assn.list` chunk. -/
theorem l108Out_assn_split_part (p : ℕ) (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    Assn.list p (encParts ls) =
      Assn.list p ((encParts ls).take (partStart ls i)) *
      Assn.list (p + partStart ls i) (ls.getD i []) *
      Assn.list (p + partStart ls (i + 1)) ((encParts ls).drop (partStart ls (i + 1))) := by
  have hsucc := partStart_succ ls hi
  have hle1 : partStart ls i ≤ (encParts ls).length :=
    le_trans (partStart_mono ls (by wr_omega)) (partStart_length ls).le
  have hle2 : partStart ls (i + 1) ≤ (encParts ls).length :=
    le_trans (partStart_mono ls (by wr_omega)) (partStart_length ls).le
  have hpart : ((encParts ls).drop (partStart ls i)).take (ls.getD i []).length = ls.getD i [] := by
    have h := encParts_part ls hi
    rw [hsucc, Nat.add_sub_cancel_left] at h
    exact h
  have hdecomp : encParts ls =
      (encParts ls).take (partStart ls i) ++ ls.getD i [] ++
      (encParts ls).drop (partStart ls (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop (partStart ls i) (encParts ls)]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop (ls.getD i []).length
      ((encParts ls).drop (partStart ls i))]
    rw [hpart, List.drop_drop, ← hsucc]
  conv_lhs => rw [hdecomp]
  simp only [Assn.list_append, List.length_append, List.length_take, Nat.min_eq_left hle1]
  rw [← hsucc]

end

end MinorDecomp
