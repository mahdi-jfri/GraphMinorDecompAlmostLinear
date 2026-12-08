module

public import MinorDecomp.Surface.CellPaste
public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Wram.FastArithHook

/-!
# The contract of the paste into a cell

The proof of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), pastes a rendition into the current cell twice: the band of Lemma 10.7 at a hit, and the disk
of Lemma 10.2 at the end ("Paste the result into the current disk"). Both are given in the
coordinates of the society of the cell. The program moves them into `G` along the embedding of the
society (`Rendition.relabel`) and pastes the map into the face of the cell (`cellPaste_of_paste`).

This file states that step as a program (`cellPasteSpec`, `CellPasteContract`). The surface
rendition is written as Section 4 stores it: the map with its labels, then the
cells (`SurfaceRendition.words`). The post is the conclusion of `cellPaste_of_paste`. The cost is
linear in the length of the input and in the largest vertex named in it (`labBound`): the program
finds the terminals around a face with a table indexed by the vertices of `G`. When `R` is a
rendition of `G - A`, this bound is at most `|A|` plus the length of the words of `R`
(`labBound_le_of_renditionOff`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-- The surface rendition written as words: the map with labels, the number of cells, then each
cell (`Cell.encode`). -/
def SurfaceRendition.words (R : SurfaceRendition) : List ℕ :=
  R.map.encode ++ R.cells.length :: R.cells.flatMap Cell.encode

/-- Logical index of `cellPasteSpec`: the graph `G`, the set `V` of the vertices of `G` that the
surface rendition `R` draws, the cell `i₀`, the list `Z` of vertices of the cell to delete, the
rendition `B` in the coordinates of the society of the cell, the images `vEmb` and `eEmb` of the
vertices and edges of that society, and the free memory `rem` left to the caller. -/
structure CellPasteIdx where
  /-- The graph. -/
  G : Graph
  /-- The vertices that `R` draws. -/
  V : Finset ℕ
  /-- The surface rendition. -/
  R : SurfaceRendition
  /-- The cell into which `B` is pasted. -/
  i₀ : ℕ
  /-- The vertices of the cell to delete. -/
  Z : List ℕ
  /-- The rendition to paste, in the coordinates of the society of the cell. -/
  B : Rendition
  /-- The vertex of `G` for each vertex of the society. -/
  vEmb : List ℕ
  /-- The edge of `G` for each edge of the society. -/
  eEmb : List ℕ
  /-- The free memory left to the caller. -/
  rem : ℕ

namespace CellPasteIdx

/-- The rendition `B` moved into `G`. -/
def child (idx : CellPasteIdx) : Rendition :=
  idx.B.relabel (fun u => idx.vEmb.getD u 0) (fun i => idx.eEmb.getD i 0)

/-- One more than the largest vertex of `G` named in the input: the labels of the map of `R` and
the entries of `vEmb`. The program keeps a table indexed by these vertices, to find the terminals of
the cell around its face and around the outer face of `B`. -/
def labBound (idx : CellPasteIdx) : ℕ :=
  ((List.ofFn fun x => labCode (idx.R.map.lab x)) ++ idx.vEmb.map (· + 1)).foldr max 0

/-- The time and memory of the paste for the constant `c`: `c` times the length of the input plus
the size `labBound` of the table, plus one. -/
def cost (c : ℕ) (idx : CellPasteIdx) : ℕ :=
  c * (idx.R.words.length + idx.Z.length + idx.B.encode.length + idx.vEmb.length +
    idx.eEmb.length + idx.labBound + 1)

end CellPasteIdx

/-- The hypotheses of `cellPaste_of_paste` on the index `idx`: `R` is a surface rendition
of `G[V]`, the cell `i₀` has at least four terminals, `Z` lists vertices of the cell that are not
terminals, and `B` moved into `G` is a bordered rendition, with boundary the terminals of the cell,
of the graph of the cell minus `Z`. -/
def CellPastePre (idx : CellPasteIdx) : Prop :=
  idx.R.IsRenditionOn idx.G idx.V ∧
  ∃ hi : idx.i₀ < idx.R.cells.length,
    4 ≤ idx.R.cells[idx.i₀].ports.length ∧
    (∀ z ∈ idx.Z, z ∈ idx.R.cells[idx.i₀].verts ∧ z ∉ idx.R.cells[idx.i₀].ports) ∧
    idx.child.IsBorderedRenditionOn idx.G {v | v ∈ idx.R.cells[idx.i₀].verts ∧ v ∉ idx.Z}
      {j | j ∈ idx.R.cells[idx.i₀].edges ∧ ∃ h : j < idx.G.m,
        (idx.G.edge ⟨j, h⟩).1 ∉ idx.Z ∧ (idx.G.edge ⟨j, h⟩).2 ∉ idx.Z}
      idx.R.cells[idx.i₀].ports

/-- `out` is a correct output of the paste on `idx`: the words of a surface rendition of
`G[V \ Z]` with the Euler characteristic and the orientability of the pasted surface, whose cells
are the cells of `R` other than `i₀`, then the cells of `B` moved into `G`, up to their faces
(the conclusion of `cellPaste_of_paste`). -/
def IsCellPasteAnswer (idx : CellPasteIdx) (out : List ℕ) : Prop :=
  ∃ R' : SurfaceRendition, out = R'.words ∧
    R'.IsRenditionOn idx.G (idx.V \ idx.Z.toFinset) ∧
    R'.map.eulerChar = idx.R.map.eulerChar + idx.child.map.eulerChar - 2 ∧
    (R'.map.IsOrientable ↔ idx.R.map.IsOrientable ∧ idx.child.map.IsOrientable) ∧
    R'.cells.map Cell.data = (idx.R.cells.eraseIdx idx.i₀ ++ idx.child.cells).map Cell.data

/-- Word-RAM specification of the paste into a cell (Lemma 10.1),
with time and memory `idx.cost c`.

* **Arguments:** `[rPtr, R.words.length, i₀, zPtr, Z.length, bPtr, B.encode.length, vPtr,
  vEmb.length, ePtr, eEmb.length, hp]`.
* **Precondition:** `CellPastePre`.
* **Postcondition:** the program writes `(outPtr, out.length)` at `hp, hp + 1` and `out` at
  `outPtr`, where `out` is a correct output (`IsCellPasteAnswer`). -/
def cellPasteSpec (w c : ℕ) : Spec CellPasteIdx where
  pre := fun idx args => ⨆ (rPtr : ℕ) (zPtr : ℕ) (bPtr : ℕ) (vPtr : ℕ) (ePtr : ℕ) (hp : ℕ),
    ⌜args = [rPtr, idx.R.words.length, idx.i₀, zPtr, idx.Z.length, bPtr, idx.B.encode.length,
        vPtr, idx.vEmb.length, ePtr, idx.eEmb.length, hp] ∧
      CellPastePre idx ∧
      rPtr + idx.R.words.length < 2 ^ w ∧ zPtr + idx.Z.length < 2 ^ w ∧
      bPtr + idx.B.encode.length < 2 ^ w ∧ vPtr + idx.vEmb.length < 2 ^ w ∧
      ePtr + idx.eEmb.length < 2 ^ w ∧ hp + idx.cost c + idx.rem < 2 ^ w⌝ *
    Assn.list rPtr idx.R.words * Assn.list zPtr idx.Z * Assn.list bPtr idx.B.encode *
    Assn.list vPtr idx.vEmb * Assn.list ePtr idx.eEmb *
    Assn.free hp (idx.cost c + idx.rem) * $ (idx.cost c : ℤ)
  post := fun idx args v =>
    ⨆ (rPtr : ℕ) (zPtr : ℕ) (bPtr : ℕ) (vPtr : ℕ) (ePtr : ℕ) (hp : ℕ) (outPtr : ℕ)
      (out : List ℕ),
    ⌜args = [rPtr, idx.R.words.length, idx.i₀, zPtr, idx.Z.length, bPtr, idx.B.encode.length,
        vPtr, idx.vEmb.length, ePtr, idx.eEmb.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + idx.cost c ∧
      IsCellPasteAnswer idx out⌝ *
    Assn.list rPtr idx.R.words * Assn.list zPtr idx.Z * Assn.list bPtr idx.B.encode *
    Assn.list vPtr idx.vEmb * Assn.list ePtr idx.eEmb *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out * Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v idx.rem

/-- **Module contract of the paste into a cell** (Lemma 10.1): one
deterministic module with an entry `entry` that meets `cellPasteSpec w c` for a constant `c`. -/
def CellPasteContract : Prop :=
  ∃ (c : ℕ) (m : Module String) (entry : String),
    m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
    ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
      Meets w p (idx entry) (cellPasteSpec w c)

end

public section

private theorem foldr_max_le {l : List ℕ} {n : ℕ} (h : ∀ a ∈ l, a ≤ n) :
    l.foldr max 0 ≤ n := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- `labBound` is at most `n` when the labels of `R` and the entries of `vEmb` are below `n`. -/
theorem CellPasteIdx.labBound_le {idx : CellPasteIdx} {n : ℕ}
    (hlab : ∀ x v, idx.R.map.lab x = some v → v < n) (hv : ∀ v ∈ idx.vEmb, v < n) :
    idx.labBound ≤ n := by
  unfold CellPasteIdx.labBound
  refine foldr_max_le fun a ha => ?_
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨x, rfl⟩ := List.mem_ofFn.mp ha
    cases h : idx.R.map.lab x with
    | none => simp [labCode]
    | some v => simp only [labCode]; exact hlab x v h
  · obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ha
    exact hv v hv'

/-- A set of vertices with a surface rendition has at most as many vertices as the words of the
rendition: each vertex is the label of a flag or a vertex of a cell. -/
theorem SurfaceRendition.card_le_words {G : Graph} {V : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOn G V) : V.card ≤ R.words.length := by
  classical
  obtain ⟨_, _, _, _, _, _, hcov, _, _⟩ := hR
  let L : List ℕ := (List.ofFn fun x => R.map.lab x).filterMap id ++ R.cells.flatMap Cell.verts
  have hsub : V ⊆ L.toFinset := by
    intro v hv
    rcases hcov v hv with ⟨x, hx⟩ | ⟨c, hc, hvc⟩
    · exact List.mem_toFinset.mpr (List.mem_append_left _
        (List.mem_filterMap.mpr ⟨R.map.lab x, List.mem_ofFn.mpr ⟨x, rfl⟩, hx⟩))
    · exact List.mem_toFinset.mpr (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨c, hc, hvc⟩))
  have h1 : ((List.ofFn fun x => R.map.lab x).filterMap id).length ≤ R.map.F :=
    (List.length_filterMap_le _ _).trans (by simp)
  have h2 : (R.cells.flatMap Cell.verts).length ≤ (R.cells.flatMap Cell.encode).length := by
    simp only [List.length_flatMap]
    apply List.sum_le_sum
    intro c _
    simp [Cell.encode, encList]
    wr_omega
  have hw : R.words.length = 1 + 4 * R.map.F + 1 + (R.cells.flatMap Cell.encode).length := by
    simp [SurfaceRendition.words, NodeMap.encode, Map.encode]
    wr_omega
  calc V.card ≤ L.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.length := List.toFinset_card_le L
    _ ≤ R.words.length := by simp only [L, List.length_append]; wr_omega

/-- When `R` is a rendition of `G - A` and the entries of `vEmb` are vertices of `G`, `labBound`
is at most `|A|` plus the length of the words of `R`. -/
theorem CellPasteIdx.labBound_le_of_renditionOff {idx : CellPasteIdx} {A : Finset ℕ}
    (hR : idx.R.IsRenditionOff idx.G A) (hv : ∀ v ∈ idx.vEmb, v < idx.G.n) :
    idx.labBound ≤ A.card + idx.R.words.length := by
  classical
  have hn : idx.G.n ≤ A.card + idx.R.words.length := by
    have h1 := SurfaceRendition.card_le_words hR
    have h2 : (Finset.range idx.G.n).card ≤ (Finset.range idx.G.n \ A).card + A.card :=
      Finset.card_le_card_sdiff_add_card
    rw [Finset.card_range] at h2
    wr_omega
  refine le_trans (CellPasteIdx.labBound_le (n := idx.G.n) (fun x v hx => ?_) hv) hn
  exact Finset.mem_range.mp (Finset.mem_sdiff.mp (hR.2.1 v ⟨x, hx⟩)).1

/-- The cell `i₀` of `R`, or an empty cell when there is none. -/
def CellPasteIdx.cell (idx : CellPasteIdx) : Cell := idx.R.cells.getD idx.i₀ ⟨[], [], [], 0⟩

theorem CellPasteIdx.cell_eq (idx : CellPasteIdx) (hi : idx.i₀ < idx.R.cells.length) :
    idx.cell = idx.R.cells[idx.i₀] := by
  simp [CellPasteIdx.cell, List.getD_eq_getElem?_getD, hi]

/-- The words of the paste for the corners `cs₀` of the face of the cell and the corners `cs_c` of
the outer face of the child: draw the two boundary cycles (`NodeMap.rimFold`), paste the two maps
along the faces of the flags `F + 2` (`NodeMap.pasteWords`), and list the cells of `R` other than
`i₀` and the cells of the child at their faces in the pasted map (`SurfaceRendition.pasteCells`). -/
@[expose] noncomputable def cellPasteWords (idx : CellPasteIdx) (cs₀ cs_c : List ℕ) : List ℕ :=
  if h : idx.R.map.F + 2 < (idx.R.map.rimFold cs₀).F ∧
      idx.child.map.F + 2 < (idx.child.map.rimFold cs_c).F then
    NodeMap.pasteWords (idx.R.map.rimFold cs₀) (idx.child.map.rimFold cs_c) ⟨_, h.1⟩ ⟨_, h.2⟩ ++
      (SurfaceRendition.pasteCells idx.R idx.i₀ idx.child
        (NodeMap.pasteInLN (idx.R.map.rimFold cs₀) ⟨_, h.1⟩)
        (NodeMap.pasteInRN (idx.R.map.rimFold cs₀) (idx.child.map.rimFold cs_c) ⟨_, h.1⟩
          ⟨_, h.2⟩)).length ::
      (SurfaceRendition.pasteCells idx.R idx.i₀ idx.child
        (NodeMap.pasteInLN (idx.R.map.rimFold cs₀) ⟨_, h.1⟩)
        (NodeMap.pasteInRN (idx.R.map.rimFold cs₀) (idx.child.map.rimFold cs_c) ⟨_, h.1⟩
          ⟨_, h.2⟩)).flatMap Cell.encode
  else []

/-- **The words of the paste are a correct output** (`cellPaste_of_paste`, with the
pasted map of `pasteOneHoleN`): when `cs₀` names corners of the face of the cell at which its
terminals appear in order, and `cs_c` names such corners of the outer face of the child,
`cellPasteWords` is a correct output of the paste. -/
theorem isCellPasteAnswer_cellPasteWords {idx : CellPasteIdx} (hpre : CellPastePre idx)
    {cs₀ cs_c : List ℕ} (h0 : idx.R.map.IsRimCornersAt idx.cell.face idx.cell.ports cs₀)
    (hc : idx.child.map.IsRimCornersAt idx.child.outer idx.cell.ports cs_c) :
    IsCellPasteAnswer idx (cellPasteWords idx cs₀ cs_c) := by
  classical
  obtain ⟨hR, hi, h4, hZ, hB⟩ := hpre
  rw [idx.cell_eq hi] at h0 hc
  have hZ' : ∀ z ∈ idx.Z.toFinset, z ∈ idx.R.cells[idx.i₀].verts ∧
      z ∉ idx.R.cells[idx.i₀].ports := fun z hz => hZ z (List.mem_toFinset.mp hz)
  have hB' : idx.child.IsBorderedRenditionOn idx.G
      {v | v ∈ idx.R.cells[idx.i₀].verts ∧ v ∉ idx.Z.toFinset}
      {j | j ∈ idx.R.cells[idx.i₀].edges ∧ ∃ h : j < idx.G.m,
        (idx.G.edge ⟨j, h⟩).1 ∉ idx.Z.toFinset ∧ (idx.G.edge ⟨j, h⟩).2 ∉ idx.Z.toFinset}
      idx.R.cells[idx.i₀].ports := by simpa using hB
  obtain ⟨hRv, -, hRcell, -, -, -, -, hRport, -⟩ := id hR
  obtain ⟨hBv, hBnode, ⟨hBo, -⟩, -⟩ := id hB'
  obtain ⟨hΩnd, -, -, hf0, -⟩ := hRcell _ (List.getElem_mem hi)
  obtain ⟨hf0', hcs₀⟩ := h0
  obtain ⟨hBo', hcs_c⟩ := hc
  have hshared : ∀ v, idx.R.map.IsNode v → idx.child.map.IsNode v →
      v ∈ idx.R.cells[idx.i₀].ports := fun v hv0 hvc =>
    hRport _ (List.getElem_mem hi) v (hBnode v hvc).1 hv0
  obtain ⟨r₀, r_c, Mp, in0, inc, hr₀, hr_c, henc, hin0, hinc, hMpv, hMpe, hMpo, hMpN, happL,
    happR, hsfL, hsfR, hsfLR⟩ := pasteOneHoleN hRv hBv h4 hΩnd hcs₀ hcs_c hshared
  have hlt : idx.R.map.F + 2 < (idx.R.map.rimFold cs₀).F ∧
      idx.child.map.F + 2 < (idx.child.map.rimFold cs_c).F := ⟨hr₀ ▸ r₀.2, hr_c ▸ r_c.2⟩
  have er₀ : r₀ = ⟨_, hlt.1⟩ := Fin.ext hr₀
  have er_c : r_c = ⟨_, hlt.2⟩ := Fin.ext hr_c
  subst er₀ er_c
  refine ⟨⟨Mp, SurfaceRendition.pasteCells idx.R idx.i₀ idx.child
      (NodeMap.pasteInLN (idx.R.map.rimFold cs₀) ⟨_, hlt.1⟩)
      (NodeMap.pasteInRN (idx.R.map.rimFold cs₀) (idx.child.map.rimFold cs_c) ⟨_, hlt.1⟩
        ⟨_, hlt.2⟩)⟩, ?_, ?_, hMpe, hMpo, SurfaceRendition.pasteCells_data _ _ _ _ _⟩
  · unfold cellPasteWords
    rw [dite_eq_left hlt]
    simp only [SurfaceRendition.words, henc]
  · exact SurfaceRendition.cellPaste_of_paste hR ⟨idx.i₀, hi⟩ hZ' hB' ⟨_, hf0'⟩ rfl ⟨_, hBo'⟩ rfl
      hMpv hMpN happL happR hsfL hsfR hsfLR (fun z hz => (hin0 z hz).symm)
      (fun z hz => (hinc z hz).symm)

end

end MinorDecomp
