module

public import MinorDecomp.Nest.Lemma108PasteFaces
import MinorDecomp.Wram.FastArithHook

/-!
# The output of the paste into a cell, with the cells that touch

The paste into a cell of Lemma 10.1 writes the words `cellPasteWords idx cs₀ cs_c`
(`IsCellPasteWords`, `Lemma108PasteCell`). This file reads from these words a surface rendition
`R'` as in `SurfaceRendition.cellPaste_of_paste`, and says which of its cells touch
(`IsCellPasteAnswerT`). The cells of `R'` are the cells of the host other than `i₀`, with their
faces moved by `face0`, then the cells of the child, with their faces moved by `facec`
(`SurfaceRendition.pasteCells`). By `pasteOneHoleN_touch`:

* two host cells that touch in `R'` touched in the host;
* two child cells that touch in `R'` touched in the child;
* a host cell that touches a child cell in `R'` touched the cell `i₀` in the host.

Two cells touch when their faces touch (`NodeMap.CellsTouch`). The closed vortex disks of a
rendition are disjoint exactly when no two of its vortex cells touch.
-/

namespace MinorDecomp

@[expose] public section

/-- Two cells touch in a map: their faces are flags of the map, and the faces touch. -/
def NodeMap.CellsTouch (M : NodeMap) (c c' : Cell) : Prop :=
  ∃ (h : c.face < M.F) (h' : c'.face < M.F), M.FacesTouch ⟨c.face, h⟩ ⟨c'.face, h'⟩

theorem NodeMap.CellsTouch.symm {M : NodeMap} {c c' : Cell} (h : M.CellsTouch c c') :
    M.CellsTouch c' c := by
  obtain ⟨h1, h2, ht⟩ := h
  exact ⟨h2, h1, ht.symm⟩

/-- The cell `c` with its face moved by `fm`. -/
def Cell.withFace (fm : ℕ → ℕ) (c : Cell) : Cell :=
  ⟨c.ports, c.verts, c.edges, fm c.face⟩

theorem pasteCells_eq_withFace (R : SurfaceRendition) (i₀ : ℕ) (B : Rendition)
    (face0 facec : ℕ → ℕ) :
    SurfaceRendition.pasteCells R i₀ B face0 facec =
      (R.cells.eraseIdx i₀).map (Cell.withFace face0) ++ B.cells.map (Cell.withFace facec) :=
  rfl

/-- **The output of the paste, with the cells that touch.** `R'` is a surface rendition of
`G[V \ Z]` whose cells are those of `SurfaceRendition.pasteCells` for some face maps `face0` and
`facec`, with the Euler characteristic of the paste, such that two host cells, or two child cells,
that touch in `R'` touched before, and a host cell that touches a child cell touched the cell
`i₀`. -/
def IsCellPasteResultT (idx : CellPasteIdx) (R' : SurfaceRendition) : Prop :=
  ∃ face0 facec : ℕ → ℕ,
    R'.cells = SurfaceRendition.pasteCells idx.R idx.i₀ idx.child face0 facec ∧
    R'.IsRenditionOn idx.G (idx.V \ idx.Z.toFinset) ∧
    R'.map.eulerChar = idx.R.map.eulerChar + idx.child.map.eulerChar - 2 ∧
    (∀ c ∈ idx.R.cells.eraseIdx idx.i₀, ∀ c' ∈ idx.R.cells.eraseIdx idx.i₀,
      R'.map.CellsTouch (c.withFace face0) (c'.withFace face0) → idx.R.map.CellsTouch c c') ∧
    (∀ k ∈ idx.child.cells, ∀ k' ∈ idx.child.cells,
      R'.map.CellsTouch (k.withFace facec) (k'.withFace facec) →
        idx.child.map.CellsTouch k k') ∧
    (∀ c ∈ idx.R.cells.eraseIdx idx.i₀, ∀ k ∈ idx.child.cells,
      R'.map.CellsTouch (c.withFace face0) (k.withFace facec) →
        idx.R.map.CellsTouch c idx.cell)

/-- `out` is the words of an output of the paste with the cells that touch
(`IsCellPasteResultT`). -/
def IsCellPasteAnswerT (idx : CellPasteIdx) (out : List ℕ) : Prop :=
  ∃ R' : SurfaceRendition, out = R'.words ∧ IsCellPasteResultT idx R'

set_option maxHeartbeats 1000000 in
/-- **The words of the paste give the output with the cells that touch** (`pasteOneHoleN_touch`,
as in `isCellPasteAnswer_cellPasteWords`). -/
theorem isCellPasteAnswerT_of_words {idx : CellPasteIdx} (hpre : CellPastePre idx)
    {out : List ℕ} (hw : IsCellPasteWords idx out) : IsCellPasteAnswerT idx out := by
  classical
  obtain ⟨cs₀, cs_c, h0, hc, rfl⟩ := hw
  obtain ⟨hR, hi, h4, hZ, hB⟩ := hpre
  have hce := idx.cell_eq hi
  rw [hce] at h0 hc
  have hZ' : ∀ z ∈ idx.Z.toFinset, z ∈ idx.R.cells[idx.i₀].verts ∧
      z ∉ idx.R.cells[idx.i₀].ports := fun z hz => hZ z (List.mem_toFinset.mp hz)
  have hB' : idx.child.IsBorderedRenditionOn idx.G
      {v | v ∈ idx.R.cells[idx.i₀].verts ∧ v ∉ idx.Z.toFinset}
      {j | j ∈ idx.R.cells[idx.i₀].edges ∧ ∃ h : j < idx.G.m,
        (idx.G.edge ⟨j, h⟩).1 ∉ idx.Z.toFinset ∧ (idx.G.edge ⟨j, h⟩).2 ∉ idx.Z.toFinset}
      idx.R.cells[idx.i₀].ports := by simpa using hB
  obtain ⟨hRv, -, hRcell, hRdist, -, -, -, hRport, -⟩ := id hR
  obtain ⟨hBv, hBnode, ⟨hBo, -⟩, hBcell, hBout, -⟩ := id hB'
  obtain ⟨hΩnd, -, -, hf0, -⟩ := hRcell _ (List.getElem_mem hi)
  obtain ⟨hf0', hcs₀⟩ := h0
  obtain ⟨hBo', hcs_c⟩ := hc
  have hshared : ∀ v, idx.R.map.IsNode v → idx.child.map.IsNode v →
      v ∈ idx.R.cells[idx.i₀].ports := fun v hv0 hvc =>
    hRport _ (List.getElem_mem hi) v (hBnode v hvc).1 hv0
  obtain ⟨r₀, r_c, Mp, in0, inc, hr₀, hr_c, henc, hin0, hinc, hMpv, hMpe, hMpo, hMpN, happL,
    happR, hsfL, hsfR, hsfLR, hT1, hT2, hT3⟩ :=
    pasteOneHoleN_touch hRv hBv h4 hΩnd hcs₀ hcs_c hshared
  have hlt : idx.R.map.F + 2 < (idx.R.map.rimFold cs₀).F ∧
      idx.child.map.F + 2 < (idx.child.map.rimFold cs_c).F := ⟨hr₀ ▸ r₀.2, hr_c ▸ r_c.2⟩
  have er₀ : r₀ = ⟨_, hlt.1⟩ := Fin.ext hr₀
  have er_c : r_c = ⟨_, hlt.2⟩ := Fin.ext hr_c
  subst er₀ er_c
  -- The faces of the host cells other than `i₀`, and of the child cells, are off the hole.
  have hoff0 : ∀ c ∈ idx.R.cells.eraseIdx idx.i₀, ∃ hf : c.face < idx.R.map.F,
      ¬ idx.R.map.SameFace ⟨idx.R.cells[idx.i₀].face, hf0'⟩ ⟨c.face, hf⟩ := by
    intro c hc
    obtain ⟨i, hi', hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hc
    obtain ⟨-, -, -, hfi, -⟩ := hRcell _ (List.getElem_mem hi')
    exact ⟨hfi, hRdist ⟨idx.i₀, hi⟩ ⟨i, hi'⟩ (fun h => hne (congrArg Fin.val h).symm) hf0' hfi⟩
  have hoffc : ∀ k ∈ idx.child.cells, ∃ hf : k.face < idx.child.map.F,
      ¬ idx.child.map.SameFace ⟨idx.child.outer, hBo'⟩ ⟨k.face, hf⟩ := by
    intro k hk
    obtain ⟨-, -, -, hfk, -⟩ := hBcell k hk
    exact ⟨hfk, fun h => hBout k hk hfk hBo' h.symm⟩
  refine ⟨⟨Mp, SurfaceRendition.pasteCells idx.R idx.i₀ idx.child
      (NodeMap.pasteInLN (idx.R.map.rimFold cs₀) ⟨_, hlt.1⟩)
      (NodeMap.pasteInRN (idx.R.map.rimFold cs₀) (idx.child.map.rimFold cs_c) ⟨_, hlt.1⟩
        ⟨_, hlt.2⟩)⟩, ?_, _, _, rfl, ?_, hMpe, ?_, ?_, ?_⟩
  · unfold cellPasteWords
    rw [dite_eq_left hlt]
    simp only [SurfaceRendition.words, henc]
  · exact SurfaceRendition.cellPaste_of_paste hR ⟨idx.i₀, hi⟩ hZ' hB' ⟨_, hf0'⟩ rfl ⟨_, hBo'⟩ rfl
      hMpv hMpN happL happR hsfL hsfR hsfLR (fun z hz => (hin0 z hz).symm)
      (fun z hz => (hinc z hz).symm)
  · rintro c hc c' hc' ⟨h1, h2, ht⟩
    obtain ⟨hf, hn⟩ := hoff0 c hc
    obtain ⟨hf', hn'⟩ := hoff0 c' hc'
    rw [show (⟨_, h1⟩ : Fin Mp.F) = in0 ⟨c.face, hf⟩ hn from Fin.ext (hin0 _ hn).symm,
      show (⟨_, h2⟩ : Fin Mp.F) = in0 ⟨c'.face, hf'⟩ hn' from Fin.ext (hin0 _ hn').symm] at ht
    exact ⟨hf, hf', hT1 _ hn _ hn' ht⟩
  · rintro k hk k' hk' ⟨h1, h2, ht⟩
    obtain ⟨hf, hn⟩ := hoffc k hk
    obtain ⟨hf', hn'⟩ := hoffc k' hk'
    rw [show (⟨_, h1⟩ : Fin Mp.F) = inc ⟨k.face, hf⟩ hn from Fin.ext (hinc _ hn).symm,
      show (⟨_, h2⟩ : Fin Mp.F) = inc ⟨k'.face, hf'⟩ hn' from Fin.ext (hinc _ hn').symm] at ht
    exact ⟨hf, hf', hT2 _ hn _ hn' ht⟩
  · rintro c hc k hk ⟨h1, h2, ht⟩
    obtain ⟨hf, hn⟩ := hoff0 c hc
    obtain ⟨hf', hn'⟩ := hoffc k hk
    rw [show (⟨_, h1⟩ : Fin Mp.F) = in0 ⟨c.face, hf⟩ hn from Fin.ext (hin0 _ hn).symm,
      show (⟨_, h2⟩ : Fin Mp.F) = inc ⟨k.face, hf'⟩ hn' from Fin.ext (hinc _ hn').symm] at ht
    rw [hce]
    exact ⟨hf, hf0', hT3 _ hn _ hn' ht⟩

end

end MinorDecomp
