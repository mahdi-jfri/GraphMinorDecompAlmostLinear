module

public import MinorDecomp.Surface.PasteOne
public import MinorDecomp.Surface.Relabel
public import MinorDecomp.Rendition.Surface
import MinorDecomp.Wram.FastArithHook

/-!
# Pasting a rendition into a cell of a surface rendition

The proof of Lemma 10.1 (`lem:r5g-local`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), replaces the
current cell of a surface rendition by a rendition of the graph inside it: by the band of Lemma 10.7
at a hit, and by the disk of Lemma 10.2 at a miss. "Paste the result into the current disk."

`cellPaste_of_paste` does this. Let `R` be a surface rendition of `G[V]`, let `i₀` be a
cell of `R` with terminals `Ω` (at least four of them), and let `B` be a bordered rendition of the
graph of the cell minus a set `Z` of nonports, with boundary `Ω`. Then pasting the map of `B` into
the face of the cell gives a surface rendition of `G[V \ Z]`, whose Euler
characteristic is `χ(R) + χ(B) - 2`, which is orientable exactly when both maps are, and whose
cells are the other cells of `R` and the cells of `B` (up to their faces).
-/

namespace MinorDecomp

public section

/-- The data of a cell other than its face: its terminals, its vertices and its edges. -/
@[expose] def Cell.data (c : Cell) : List ℕ × List ℕ × List ℕ :=
  (c.ports, c.verts, c.edges)

/-- Two lists of cells with the same data have cells with the same data at each position. -/
theorem Cell.data_getElem_of_map_eq {l l' : List Cell} (h : l.map Cell.data = l'.map Cell.data)
    {i : ℕ} (hi : i < l.length) (hi' : i < l'.length) : l[i].data = l'[i].data := by
  have := List.getElem_of_eq h (by simpa using hi)
  simpa using this

/-- Each vertex that appears around a face is a node. -/
theorem NodeMap.AppearsAround.isNode {M : NodeMap} {x : Fin M.F} {ω : List ℕ}
    (h : M.AppearsAround x ω) {v : ℕ} (hv : v ∈ ω) : M.IsNode v := by
  obtain ⟨y, _, pos, _, _, hlab⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨_, hlab ⟨i, hi⟩⟩

end

/-- The position in `l` of entry `i` of `l.eraseIdx k`. -/
private def skipIdx (k i : ℕ) : ℕ :=
  if i < k then i else i + 1

private theorem getElem_eraseIdx_skip {α : Type} {l : List α} {k i : ℕ}
    (hi : i < (l.eraseIdx k).length) :
    ∃ h : skipIdx k i < l.length, (l.eraseIdx k)[i] = l[skipIdx k i] := by
  have hlen := List.length_eraseIdx (l := l) (i := k)
  by_cases hik : i < k
  · have h : skipIdx k i < l.length := by
      unfold skipIdx; rw [ite_eq_left hik]; split_ifs at hlen <;> wr_omega
    refine ⟨h, ?_⟩
    rw [List.getElem_eraseIdx_of_lt _ hik]
    simp only [skipIdx, hik, ↓reduceIte]
  · have h : skipIdx k i < l.length := by
      unfold skipIdx; rw [ite_eq_right hik]; split_ifs at hlen <;> wr_omega
    refine ⟨h, ?_⟩
    rw [List.getElem_eraseIdx_of_ge _ (by wr_omega)]
    simp only [skipIdx, hik, ↓reduceIte]

private theorem skipIdx_ne (k i : ℕ) : skipIdx k i ≠ k := by
  unfold skipIdx; split_ifs <;> wr_omega

private theorem skipIdx_inj {k i j : ℕ} (h : skipIdx k i = skipIdx k j) : i = j := by
  unfold skipIdx at h; split_ifs at h <;> wr_omega

/-- The entry of `l.eraseIdx k` that is entry `i'` of `l`. -/
private theorem exists_skipIdx {k i' : ℕ} (hk : i' ≠ k) : ∃ i, skipIdx k i = i' ∧
    (i' < k → i = i') ∧ (k < i' → i = i' - 1) := by
  by_cases h : i' < k
  · exact ⟨i', by simp [skipIdx, h], fun _ => rfl, fun h' => by wr_omega⟩
  · exact ⟨i' - 1, by unfold skipIdx; split_ifs <;> wr_omega, fun h' => by wr_omega, fun _ => rfl⟩

public section

namespace SurfaceRendition

/-- The cells of the pasted rendition: the cells of `R` other than `i₀`, with the faces `face0`,
then the cells of `B`, with the faces `facec`. -/
@[expose] def pasteCells (R : SurfaceRendition) (i₀ : ℕ) (B : Rendition) (face0 facec : ℕ → ℕ) :
    List Cell :=
  (R.cells.eraseIdx i₀).map (fun c => ⟨c.ports, c.verts, c.edges, face0 c.face⟩) ++
    B.cells.map fun c => ⟨c.ports, c.verts, c.edges, facec c.face⟩

theorem pasteCells_data (R : SurfaceRendition) (i₀ : ℕ) (B : Rendition) (face0 facec : ℕ → ℕ) :
    (pasteCells R i₀ B face0 facec).map Cell.data = (R.cells.eraseIdx i₀ ++ B.cells).map Cell.data := by
  simp only [pasteCells, List.map_append, List.map_map]
  rfl

set_option maxHeartbeats 1600000 in
/-- **Pasting a rendition into a cell, for a given pasted map** (Lemma 10.1). Let
`R` be a surface rendition of `G[V]` and `i₀` a cell of `R` with terminals `Ω`, at least four of
them. Let `B` be a bordered rendition, with boundary `Ω`, of the graph of the cell after deleting a
set `Z` of its vertices that are not terminals. Let `Mp` be a map into which the flags of `R`
outside the face `hole` of the cell (`in0`) and the flags of `B` outside its outer face (`inc`) go
as the paste says. Then `Mp`, with the cells of `R` other than `i₀` and the cells of `B` at the
faces given by `in0` and `inc`, is a surface rendition of `G[V \ Z]`. -/
theorem cellPaste_of_paste {G : Graph} {V : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOn G V) (i₀ : Fin R.cells.length)
    {Z : Finset ℕ} (hZ : ∀ z ∈ Z, z ∈ R.cells[i₀].verts ∧ z ∉ R.cells[i₀].ports)
    {B : Rendition}
    (hB : B.IsBorderedRenditionOn G {v | v ∈ R.cells[i₀].verts ∧ v ∉ Z}
      {j | j ∈ R.cells[i₀].edges ∧ ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 ∉ Z ∧
        (G.edge ⟨j, h⟩).2 ∉ Z}
      R.cells[i₀].ports)
    (hole : Fin R.map.F) (hhole : hole.1 = R.cells[i₀].face)
    (outer : Fin B.map.F) (houter : outer.1 = B.outer)
    {Mp : NodeMap} {in0 : ∀ z : Fin R.map.F, ¬ R.map.SameFace hole z → Fin Mp.F}
    {inc : ∀ z : Fin B.map.F, ¬ B.map.SameFace outer z → Fin Mp.F}
    (hMpv : Mp.IsValid) (hMpN : ∀ v, Mp.IsNode v ↔ R.map.IsNode v ∨ B.map.IsNode v)
    (happL : ∀ z hz ω', R.map.AppearsAround z ω' → Mp.AppearsAround (in0 z hz) ω')
    (happR : ∀ z hz ω', B.map.AppearsAround z ω' → Mp.AppearsAround (inc z hz) ω')
    (hsfL : ∀ a ha b hb, Mp.SameFace (in0 a ha) (in0 b hb) ↔ R.map.SameFace a b)
    (hsfR : ∀ a ha b hb, Mp.SameFace (inc a ha) (inc b hb) ↔ B.map.SameFace a b)
    (hsfLR : ∀ a ha b hb, ¬ Mp.SameFace (in0 a ha) (inc b hb))
    {face0 facec : ℕ → ℕ} (hf0 : ∀ z hz, face0 z.1 = (in0 z hz).1)
    (hfc : ∀ z hz, facec z.1 = (inc z hz).1) :
    (⟨Mp, pasteCells R i₀ B face0 facec⟩ : SurfaceRendition).IsRenditionOn G (V \ Z) := by
  classical
  obtain ⟨hRv, hRnode, hRcell, hRdist, hRedge, hRcov, hRvcov, hRport, hRshare⟩ := hR
  obtain ⟨hBv, hBnode, ⟨hBo, hBapp⟩, hBcell, hBout, hBdist, hBedge, hBcov, hBvcov, hBport,
    hBshare⟩ := hB
  wr_set Ω := R.cells[i₀].ports with hΩ
  obtain ⟨hΩnd, hΩsub, hc0V, hf0', happ0⟩ := hRcell _ (List.getElem_mem i₀.2)
  obtain ⟨hole, hholeF⟩ := hole
  subst hhole
  obtain ⟨outer, houterF⟩ := outer
  subst houter
  let host : List Cell :=
    (R.cells.eraseIdx i₀).map fun c => ⟨c.ports, c.verts, c.edges, face0 c.face⟩
  let child : List Cell := B.cells.map fun c => ⟨c.ports, c.verts, c.edges, facec c.face⟩
  change (⟨Mp, host ++ child⟩ : SurfaceRendition).IsRenditionOn G (V \ Z)
  -- The cells of `R` other than `i₀` lie in other faces than the cell `i₀`.
  have hface0 : ∀ i : Fin R.cells.length, i ≠ i₀ →
      ∃ (hf : R.cells[i].face < R.map.F)
        (hn : ¬ R.map.SameFace ⟨R.cells[i₀].face, hholeF⟩ ⟨R.cells[i].face, hf⟩),
        face0 R.cells[i].face = (in0 _ hn).1 := by
    intro i hi
    obtain ⟨_, _, _, hf, _⟩ := hRcell _ (List.getElem_mem i.2)
    have hn : ¬ R.map.SameFace ⟨R.cells[i₀].face, hholeF⟩ ⟨R.cells[i].face, hf⟩ :=
      hRdist i₀ i (Ne.symm hi) hholeF hf
    exact ⟨hf, hn, hf0 ⟨_, hf⟩ hn⟩
  have hfacec : ∀ k : Fin B.cells.length,
      ∃ (hf : B.cells[k].face < B.map.F)
        (hn : ¬ B.map.SameFace ⟨B.outer, houterF⟩ ⟨B.cells[k].face, hf⟩),
        facec B.cells[k].face = (inc _ hn).1 := by
    intro k
    obtain ⟨_, _, _, hf, _⟩ := hBcell _ (List.getElem_mem k.2)
    have hn : ¬ B.map.SameFace ⟨B.outer, houterF⟩ ⟨B.cells[k].face, hf⟩ := fun h =>
      hBout _ (List.getElem_mem k.2) hf houterF h.symm
    exact ⟨hf, hn, hfc ⟨_, hf⟩ hn⟩
  -- Every vertex of the cell `i₀` that is a node of `R` is a terminal of the cell.
  have hport0 : ∀ v ∈ R.cells[i₀].verts, R.map.IsNode v → v ∈ Ω := fun v hv hn =>
    hRport _ (List.getElem_mem i₀.2) v hv hn
  -- A vertex of the cell `i₀` and of another cell is a terminal of the cell `i₀`.
  have hshare0 : ∀ i : Fin R.cells.length, i ≠ i₀ → ∀ v ∈ R.cells[i].verts,
      v ∈ R.cells[i₀].verts → v ∈ Ω := fun i hi v hvi hv0 =>
    hport0 v hv0 (hRshare i i₀ hi v hvi hv0)
  have hnotZ_host : ∀ i : Fin R.cells.length, i ≠ i₀ → ∀ v ∈ R.cells[i].verts, v ∉ Z :=
    fun i hi v hv hz => (hZ v hz).2 (hshare0 i hi v hv (hZ v hz).1)
  -- The entries of the list of cells.
  have hlen_host : host.length = R.cells.length - 1 := by
    simp [host, List.length_eraseIdx_of_lt i₀.2]
  have hlen_child : child.length = B.cells.length := by simp [child]
  have hcases : ∀ (i : ℕ) (hi : i < (host ++ child).length),
      (∃ i' : Fin R.cells.length, i' ≠ i₀ ∧ i < host.length ∧ i'.1 = skipIdx i₀ i ∧
        (host ++ child)[i] = ⟨R.cells[i'].ports, R.cells[i'].verts, R.cells[i'].edges,
          face0 R.cells[i'].face⟩) ∨
      (∃ k : Fin B.cells.length, host.length ≤ i ∧ k.1 = i - host.length ∧
        (host ++ child)[i] = ⟨B.cells[k].ports, B.cells[k].verts, B.cells[k].edges,
          facec B.cells[k].face⟩) := by
    intro i hi
    by_cases hih : i < host.length
    · left
      have hi' : i < (R.cells.eraseIdx i₀).length := by simpa [host] using hih
      obtain ⟨hs, hget⟩ := getElem_eraseIdx_skip hi'
      refine ⟨⟨skipIdx i₀ i, hs⟩, fun h => skipIdx_ne i₀ i (congrArg Fin.val h), hih, rfl, ?_⟩
      rw [List.getElem_append_left hih]
      simp only [host, List.getElem_map, hget]
      rfl
    · right
      have hk : i - host.length < B.cells.length := by
        simp only [List.length_append] at hi
        wr_omega
      refine ⟨⟨i - host.length, hk⟩, by wr_omega, rfl, ?_⟩
      rw [List.getElem_append_right (by wr_omega)]
      simp only [child, List.getElem_map]
      rfl
  clear_value host child
  -- The host index of a cell `i' ≠ i₀` of `R`.
  have hhost_idx : ∀ i' : Fin R.cells.length, i' ≠ i₀ →
      ∃ i, ∃ hi : i < (host ++ child).length, i < host.length ∧ skipIdx i₀ i = i'.1 := by
    intro i' hne
    obtain ⟨i, hi, h1, h2⟩ := exists_skipIdx (k := i₀.1) (i' := i'.1)
      (fun h => hne (Fin.ext h))
    have hlt : i < host.length := by
      rw [hlen_host]
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · rw [h1 h]; wr_omega
      · rw [h2 h]; have := i'.2; wr_omega
    exact ⟨i, by simp only [List.length_append]; wr_omega, hlt, hi⟩
  -- The child index of a cell of `B`.
  have hchild_idx : ∀ k : Fin B.cells.length, host.length + k.1 < (host ++ child).length :=
    fun k => by simp only [List.length_append, hlen_child]; wr_omega
  refine ⟨hMpv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nodes.
    intro v hv
    rcases (hMpN v).mp hv with h | h
    · refine Finset.mem_sdiff.mpr ⟨hRnode v h, fun hz => (hZ v hz).2 (hport0 v (hZ v hz).1 h)⟩
    · obtain ⟨hv0, hvZ⟩ := hBnode v h
      exact Finset.mem_sdiff.mpr ⟨hc0V v hv0, hvZ⟩
  · -- Cells.
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases hcases i hi with ⟨i', hne, _, _, heq⟩ | ⟨k, _, _, heq⟩
    · rw [heq]
      obtain ⟨hnd, hsub, hV, _, _⟩ := hRcell _ (List.getElem_mem i'.2)
      obtain ⟨hf, hn, hfeq⟩ := hface0 i' hne
      obtain ⟨_, _, _, hf', happ⟩ := hRcell _ (List.getElem_mem i'.2)
      refine ⟨hnd, hsub, fun v hv => Finset.mem_sdiff.mpr ⟨hV v hv, hnotZ_host i' hne v hv⟩,
        ?_⟩
      dsimp only
      rw [hfeq]
      exact ⟨(in0 _ hn).2, happL _ hn _ happ⟩
    · rw [heq]
      obtain ⟨hnd, hsub, hV, _, happ⟩ := hBcell _ (List.getElem_mem k.2)
      obtain ⟨hf, hn, hfeq⟩ := hfacec k
      refine ⟨hnd, hsub, fun v hv => Finset.mem_sdiff.mpr ⟨hc0V v (hV v hv).1, (hV v hv).2⟩, ?_⟩
      dsimp only
      rw [hfeq]
      exact ⟨(inc _ hn).2, happR _ hn _ happ⟩
  · -- Distinct cells lie in distinct faces.
    intro i j hij hfi hfj
    have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    show ¬ Mp.SameFace ⟨(host ++ child)[i.1].face, hfi⟩ ⟨(host ++ child)[j.1].face, hfj⟩
    rcases hcases i.1 i.2 with ⟨i', hne_i, hih, hii, heqi⟩ | ⟨ki, hih, hki, heqi⟩ <;>
    rcases hcases j.1 j.2 with ⟨j', hne_j, hjh, hjj, heqj⟩ | ⟨kj, hjh, hkj, heqj⟩
    · obtain ⟨hf1, hn1, hfeq1⟩ := hface0 i' hne_i
      obtain ⟨hf2, hn2, hfeq2⟩ := hface0 j' hne_j
      have e1 : (⟨(host ++ child)[i.1].face, hfi⟩ : Fin Mp.F) = in0 _ hn1 :=
        Fin.ext (by show (host ++ child)[i.1].face = _; rw [heqi]; exact hfeq1)
      have e2 : (⟨(host ++ child)[j.1].face, hfj⟩ : Fin Mp.F) = in0 _ hn2 :=
        Fin.ext (by show (host ++ child)[j.1].face = _; rw [heqj]; exact hfeq2)
      have hne' : i' ≠ j' := fun h => hij' (skipIdx_inj (by rw [← hii, ← hjj, h]))
      rw [e1, e2, hsfL]
      exact hRdist i' j' hne' hf1 hf2
    · obtain ⟨hf1, hn1, hfeq1⟩ := hface0 i' hne_i
      obtain ⟨hf2, hn2, hfeq2⟩ := hfacec kj
      have e1 : (⟨(host ++ child)[i.1].face, hfi⟩ : Fin Mp.F) = in0 _ hn1 :=
        Fin.ext (by show (host ++ child)[i.1].face = _; rw [heqi]; exact hfeq1)
      have e2 : (⟨(host ++ child)[j.1].face, hfj⟩ : Fin Mp.F) = inc _ hn2 :=
        Fin.ext (by show (host ++ child)[j.1].face = _; rw [heqj]; exact hfeq2)
      rw [e1, e2]
      exact hsfLR _ hn1 _ hn2
    · obtain ⟨hf1, hn1, hfeq1⟩ := hfacec ki
      obtain ⟨hf2, hn2, hfeq2⟩ := hface0 j' hne_j
      have e1 : (⟨(host ++ child)[i.1].face, hfi⟩ : Fin Mp.F) = inc _ hn1 :=
        Fin.ext (by show (host ++ child)[i.1].face = _; rw [heqi]; exact hfeq1)
      have e2 : (⟨(host ++ child)[j.1].face, hfj⟩ : Fin Mp.F) = in0 _ hn2 :=
        Fin.ext (by show (host ++ child)[j.1].face = _; rw [heqj]; exact hfeq2)
      rw [e1, e2]
      exact fun h => hsfLR _ hn2 _ hn1 h.symm
    · obtain ⟨hf1, hn1, hfeq1⟩ := hfacec ki
      obtain ⟨hf2, hn2, hfeq2⟩ := hfacec kj
      have e1 : (⟨(host ++ child)[i.1].face, hfi⟩ : Fin Mp.F) = inc _ hn1 :=
        Fin.ext (by show (host ++ child)[i.1].face = _; rw [heqi]; exact hfeq1)
      have e2 : (⟨(host ++ child)[j.1].face, hfj⟩ : Fin Mp.F) = inc _ hn2 :=
        Fin.ext (by show (host ++ child)[j.1].face = _; rw [heqj]; exact hfeq2)
      have hne' : ki ≠ kj := fun h => hij' (by
        have := congrArg Fin.val h; wr_omega)
      rw [e1, e2, hsfR]
      exact hBdist ki kj hne' hf1 hf2
  · -- Edges of cells.
    intro c hc j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases hcases i hi with ⟨i', _, _, _, heq⟩ | ⟨k, _, _, heq⟩
    · rw [heq] at hj ⊢
      exact hRedge _ (List.getElem_mem i'.2) j hj
    · rw [heq] at hj ⊢
      obtain ⟨h, _, h1, h2⟩ := hBedge _ (List.getElem_mem k.2) j hj
      exact ⟨h, h1, h2⟩
  · -- Each edge lies in exactly one cell.
    intro j h1 h2
    have h1' := (Finset.mem_sdiff.mp h1)
    have h2' := (Finset.mem_sdiff.mp h2)
    obtain ⟨i, hji, huniq⟩ := hRcov j h1'.1 h2'.1
    by_cases hi0 : i = i₀
    · -- The edge is inside the cell `i₀`: it is an edge of `B`.
      subst hi0
      obtain ⟨k, hjk, hkuniq⟩ := hBcov j.1 ⟨hji, j.2, h1'.2, h2'.2⟩
      have hidx : host.length + k.1 < (host ++ child).length := hchild_idx k
      refine ⟨⟨host.length + k.1, hidx⟩, ?_, fun i'' hi'' => ?_⟩
      · rcases hcases _ hidx with ⟨i', _, hlt, _, _⟩ | ⟨k', _, hk', heq⟩
        · wr_omega
        · simp only [Fin.getElem_fin, heq]
          have : k' = k := Fin.ext (by wr_omega)
          rw [this]; exact hjk
      · rcases hcases i''.1 i''.2 with ⟨i', hne, _, _, heq⟩ | ⟨k', hle, hk', heq⟩
        · simp only [Fin.getElem_fin, heq] at hi''
          exact absurd (huniq i' hi'') hne
        · simp only [Fin.getElem_fin, heq] at hi''
          have h3 := congrArg Fin.val (hkuniq k' hi'')
          exact Fin.ext (by simp only at h3 ⊢; wr_omega)
    · obtain ⟨ih, hih, hih_lt, hskip⟩ := hhost_idx i hi0
      refine ⟨⟨ih, hih⟩, ?_, fun i'' hi'' => ?_⟩
      · rcases hcases ih hih with ⟨i', _, _, hii', heq⟩ | ⟨k', hle, _, _⟩
        · simp only [Fin.getElem_fin, heq]
          have : i' = i := Fin.ext (by rw [hii', hskip])
          rw [this]; exact hji
        · wr_omega
      · rcases hcases i''.1 i''.2 with ⟨i', hne, _, hii', heq⟩ | ⟨k', _, _, heq⟩
        · simp only [Fin.getElem_fin, heq] at hi''
          have h1 := huniq i' hi''
          exact Fin.ext (skipIdx_inj (by rw [← hii', hskip, h1]))
        · simp only [Fin.getElem_fin, heq] at hi''
          obtain ⟨_, hj0, _⟩ := hBedge _ (List.getElem_mem k'.2) j.1 hi''
          exact absurd (huniq i₀ hj0.1).symm hi0
  · -- Each vertex is a node or in a cell.
    intro v hv
    have hv' := Finset.mem_sdiff.mp hv
    rcases hRvcov v hv'.1 with hn | ⟨c, hc, hvc⟩
    · exact Or.inl ((hMpN v).mpr (Or.inl hn))
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hi0 : (⟨i, hi⟩ : Fin R.cells.length) = i₀
      · obtain rfl : i = i₀.1 := (congrArg Fin.val hi0)
        have hv0 : v ∈ R.cells[i₀].verts := hvc
        rcases hBvcov v ⟨hv0, hv'.2⟩ with hn | ⟨c', hc', hvc'⟩
        · exact Or.inl ((hMpN v).mpr (Or.inr hn))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc'
          refine Or.inr ⟨_, List.getElem_mem (hchild_idx ⟨k, hk⟩), ?_⟩
          rcases hcases _ (hchild_idx ⟨k, hk⟩) with ⟨i', _, hlt, _, _⟩ | ⟨k', _, hk', heq⟩
          · wr_omega
          · rw [heq]
            have : k' = ⟨k, hk⟩ := Fin.ext (by simpa using hk')
            rw [this]; exact hvc'
      · obtain ⟨ih, hih, hih_lt, hskip⟩ := hhost_idx _ hi0
        rcases hcases ih hih with ⟨i', _, _, hii', heq⟩ | ⟨k', hle, _, _⟩
        · refine Or.inr ⟨_, List.getElem_mem hih, ?_⟩
          rw [heq]
          have : i' = ⟨i, hi⟩ := Fin.ext (by rw [hii', hskip])
          rw [this]; exact hvc
        · wr_omega
  · -- Nodes in a cell are terminals.
    intro c hc v hv hn
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases hcases i hi with ⟨i', hne, _, _, heq⟩ | ⟨k, _, _, heq⟩
    · rw [heq] at hv ⊢
      rcases (hMpN v).mp hn with h | h
      · exact hRport _ (List.getElem_mem i'.2) v hv h
      · have hv0 := (hBnode v h).1
        exact hRport _ (List.getElem_mem i'.2) v hv (hRshare i' i₀ hne v hv hv0)
    · rw [heq] at hv ⊢
      rcases (hMpN v).mp hn with h | h
      · have hv0 := ((hBcell _ (List.getElem_mem k.2)).2.2.1 v hv).1
        exact hBport _ (List.getElem_mem k.2) v hv (hBapp.isNode (hport0 v hv0 h))
      · exact hBport _ (List.getElem_mem k.2) v hv h
  · -- Vertices in two cells are nodes.
    intro i j hij v hvi hvj
    have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases hcases i.1 i.2 with ⟨i', hne_i, _, hii, heqi⟩ | ⟨ki, _, hki, heqi⟩ <;>
    rcases hcases j.1 j.2 with ⟨j', hne_j, _, hjj, heqj⟩ | ⟨kj, _, hkj, heqj⟩
    · simp only [Fin.getElem_fin, heqi, heqj] at hvi hvj
      have hne' : i' ≠ j' := fun h => hij' (skipIdx_inj (by rw [← hii, ← hjj, h]))
      exact (hMpN v).mpr (Or.inl (hRshare i' j' hne' v hvi hvj))
    · simp only [Fin.getElem_fin, heqi, heqj] at hvi hvj
      have hv0 := ((hBcell _ (List.getElem_mem kj.2)).2.2.1 v hvj).1
      exact (hMpN v).mpr (Or.inl (hRshare i' i₀ hne_i v hvi hv0))
    · simp only [Fin.getElem_fin, heqi, heqj] at hvi hvj
      have hv0 := ((hBcell _ (List.getElem_mem ki.2)).2.2.1 v hvi).1
      exact (hMpN v).mpr (Or.inl (hRshare j' i₀ hne_j v hvj hv0))
    · simp only [Fin.getElem_fin, heqi, heqj] at hvi hvj
      have hne' : ki ≠ kj := fun h => hij' (by have := congrArg Fin.val h; wr_omega)
      exact (hMpN v).mpr (Or.inr (hBshare ki kj hne' v hvi hvj))

end SurfaceRendition

end

end MinorDecomp
