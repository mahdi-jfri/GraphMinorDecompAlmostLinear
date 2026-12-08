module

public import MinorDecomp.Surface.Stage
public import MinorDecomp.Nest.Lemma102
import MinorDecomp.Maps.Surfaces
import MinorDecomp.Wram.FastArithHook

/-!
# The fill of the last disk

Step 3 of the pseudocode of Lemma 10.1 (`lem:r5g-local`, and the proof at) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026): "On a miss, fill the current disk by Lemma 10.2 with `T` radial paths and stop." The fill is
a disk rendition of the society of the current disk after deleting at most `T` vertices, with
breadth and depth at most `T` and disjoint closed vortex disks.

`Stage.fillWith` takes the fill of Lemma 10.2 on the first `T` cycles and radial paths of the
current disk, moves its rendition into `G` (`Rendition.relabel_isRenditionOn`) and pastes it into
the current cell (`cellPaste_of_paste`). The other cells of the stage are ordinary, so the vortices
of the result are those of the fill.
-/

namespace MinorDecomp

public section

/-- In a disk rendition whose closed vortex disks are disjoint, distinct vortex cells share no
terminal: a common terminal would label a corner of each of the two faces, and these corners would
lie at one vertex of the map. -/
theorem Rendition.ports_disjoint_of_closedVortexDisksDisjoint {G : Graph} {V E : Set ℕ}
    {Ω : List ℕ} {R : Rendition} (hR : R.IsRenditionOn G V E Ω)
    (hdisj : R.ClosedVortexDisksDisjoint) {i j : Fin R.cells.length} (hij : i ≠ j)
    (hi : 4 ≤ R.cells[i].ports.length) (hj : 4 ≤ R.cells[j].ports.length) {v : ℕ}
    (hvi : v ∈ R.cells[i].ports) (hvj : v ∈ R.cells[j].ports) : False := by
  have hcorner : ∀ k : Fin R.cells.length, v ∈ R.cells[k].ports →
      ∃ (hk : R.cells[k].face < R.map.F) (z : Fin R.map.F),
        R.map.SameFace ⟨R.cells[k].face, hk⟩ z ∧ R.map.lab z = some v := by
    intro k hvk
    obtain ⟨-, -, -, hk, x, hx, pos, -, -, hlab⟩ := hR.2.2.2.2.1 _ (List.getElem_mem k.2)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hvk
    exact ⟨hk, _, hx.trans (Map.sameFace_faceStep_iterate _ x _), hlab ⟨m, hm⟩⟩
  obtain ⟨hfi, z₁, hz₁, hl₁⟩ := hcorner i hvi
  obtain ⟨hfj, z₂, hz₂, hl₂⟩ := hcorner j hvj
  exact hdisj i j hij hi hj hfi hfj z₁ z₂ hz₁ hz₂ (hR.1.2.2 z₁ z₂ v hl₁ hl₂)

namespace Stage

variable {G : Graph} {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ} {M : ℕ}
  {keep : List (List ℕ × List ℕ × List ℕ)} {j s a : ℕ}

/-- The hypotheses of the paste at the fill: the deletions `Z` of a fill of the current disk,
moved into `G`, are vertices of the current cell and not terminals of it, and the fill moved into
`G` is a disk rendition of the cell minus them, with the breadth of the fill, its depth and disjoint
vortex disks (`Rendition.relabel_isRenditionOn`). -/
theorem pasteFill (St : Stage G WD t0 M keep j s a) {T : ℕ} {Z : Finset ℕ} {B' : Rendition}
    (hZ : ∀ z ∈ Z, z < St.S.graph.n ∧ z ∉ St.S.sites)
    (hB' : B'.IsRenditionAfterDelete St.S Z) (hBd : B'.DepthAtMostOn St.S.graph T)
    (hBdisj : B'.ClosedVortexDisksDisjoint) :
    (∀ z ∈ Z.image St.emb.vEmb, z ∈ St.R.cells[St.i₀].verts ∧ z ∉ St.R.cells[St.i₀].ports) ∧
    (B'.relabel St.emb.vEmb St.emb.eEmb).IsRenditionOn G
      {v | v ∈ St.R.cells[St.i₀].verts ∧ v ∉ Z.image St.emb.vEmb}
      {j | j ∈ St.R.cells[St.i₀].edges ∧ ∃ h : j < G.m,
        (G.edge ⟨j, h⟩).1 ∉ Z.image St.emb.vEmb ∧ (G.edge ⟨j, h⟩).2 ∉ Z.image St.emb.vEmb}
      St.R.cells[St.i₀].ports ∧
    (B'.relabel St.emb.vEmb St.emb.eEmb).breadth = B'.breadth ∧
    (B'.relabel St.emb.vEmb St.emb.eEmb).DepthAtMostOn G T ∧
    (B'.relabel St.emb.vEmb St.emb.eEmb).ClosedVortexDisksDisjoint := by
  classical
  have hZlt : ∀ z ∈ Z, z < St.S.graph.n := fun z hz => (hZ z hz).1
  obtain ⟨hBrel, hBrel_br, hBrel_d, hBrel_disj, -⟩ :=
    Rendition.relabel_isRenditionOn St.emb hZlt hB' hBd hBdisj
  exact ⟨St.image_mem_cell hZ, hBrel, hBrel_br, hBrel_d, hBrel_disj⟩

set_option maxHeartbeats 1600000 in
/-- **The fill, from given outputs** (Lemma 10.1, step 3). Let `Z`
and `B'` be a fill of the current disk: at most `T` deletions that are not society vertices, and a
disk rendition of the society of the disk minus `Z` with breadth and depth at most `T` and disjoint
closed vortex disks. Let `R''` be `B'` moved into `G` and pasted into the current cell (the
conclusion of `cellPaste_of_paste`). Then `R''` is a rendition of `G` minus the deletions of the
stage and the image of `Z`, on the surface of the word of the stage, with depth and breadth at most
`T`, disjoint vortex disks, and the kept cells of Lemma 13.1 among its cells. -/
theorem fillWith (St : Stage G WD t0 M keep j s a) {T : ℕ} {Z : Finset ℕ} {B' : Rendition}
    (hZcard : Z.card ≤ T) (hZ : ∀ z ∈ Z, z < St.S.graph.n ∧ z ∉ St.S.sites)
    (hB' : B'.IsRenditionAfterDelete St.S Z) (hBbr : B'.breadth ≤ T)
    (hBd : B'.DepthAtMostOn St.S.graph T) (hBdisj : B'.ClosedVortexDisksDisjoint)
    (R'' : SurfaceRendition)
    (hR'' : R''.IsRenditionOn G ((Finset.range G.n \ St.A) \ Z.image St.emb.vEmb))
    (hχ'' : R''.map.eulerChar =
      St.R.map.eulerChar + (B'.relabel St.emb.vEmb St.emb.eEmb).map.eulerChar - 2)
    (hor'' : R''.map.IsOrientable ↔
      St.R.map.IsOrientable ∧ (B'.relabel St.emb.vEmb St.emb.eEmb).map.IsOrientable)
    (hdata : R''.cells.map Cell.data =
      (St.R.cells.eraseIdx St.i₀ ++ (B'.relabel St.emb.vEmb St.emb.eEmb).cells).map Cell.data) :
    St.A ∪ Z.image St.emb.vEmb ⊆ Finset.range G.n ∧ (St.A ∪ Z.image St.emb.vEmb).card ≤ a + T ∧
      R''.IsRenditionOff G (St.A ∪ Z.image St.emb.vEmb) ∧ R''.DepthAtMost G T ∧
      R''.breadth ≤ T ∧ R''.map.eulerChar = SurfaceWord.eulerChar St.w ∧
      (R''.map.IsOrientable ↔ SurfaceWord.isOrientable St.w = true) ∧
      R''.DisjointVortexDisks ∧ keep ⊆ R''.cells.map Cell.data := by
  classical
  obtain ⟨-, hBrel, hBrel_br, hBrel_d, hBrel_disj⟩ := St.pasteFill hZ hB' hBd hBdisj
  wr_set Brel := B'.relabel St.emb.vEmb St.emb.eEmb with hBrel_def
  wr_set E₀ := St.R.cells.eraseIdx St.i₀ with hE₀
  -- The cells of `E₀` are ordinary.
  have hE₀ord : ∀ c ∈ E₀, c.IsOrdinary := by
    intro c hc
    obtain ⟨k, hk, hki, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hc
    exact St.hord ⟨k, hk⟩ (fun h => hki (congrArg Fin.val h))
  -- Each vortex cell of `R''` has the data of a vortex cell of the fill.
  have hvortex : ∀ c ∈ R''.cells, c.IsVortex → ∃ d ∈ Brel.cells, d.data = c.data ∧
      4 ≤ d.ports.length := by
    intro c hc hcv
    have hmem : c.data ∈ (E₀ ++ Brel.cells).map Cell.data := by
      rw [← hdata]; exact List.mem_map_of_mem hc
    obtain ⟨d, hd, hdc⟩ := List.mem_map.mp hmem
    have hports : d.ports = c.ports := congrArg Prod.fst hdc
    have hd4 : 4 ≤ d.ports.length := by
      rw [hports]; exact hcv
    rcases List.mem_append.mp hd with hd | hd
    · exact absurd (hE₀ord d hd) (by unfold Cell.IsOrdinary; wr_omega)
    · exact ⟨d, hd, hdc, hd4⟩
  -- The deletion set.
  have hA' : St.A ∪ Z.image St.emb.vEmb ⊆ Finset.range G.n := by
    refine Finset.union_subset St.hA fun z hz => ?_
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (St.emb.hv_lt _ (hZ z₀ hz₀).1)
  have hAcard' : (St.A ∪ Z.image St.emb.vEmb).card ≤ a + T :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add St.hAcard (Finset.card_image_le.trans hZcard))
  have hset : ((Finset.range G.n \ St.A : Finset ℕ) \ Z.image St.emb.vEmb : Finset ℕ) =
      (Finset.range G.n \ (St.A ∪ Z.image St.emb.vEmb) : Finset ℕ) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hRen' : R''.IsRenditionOff G (St.A ∪ Z.image St.emb.vEmb) := by
    unfold SurfaceRendition.IsRenditionOff
    rw [← hset]
    exact hR''
  refine ⟨hA', hAcard', hRen', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Depth.
    rw [SurfaceRendition.depthAtMost_iff_transactions hRen' Finset.sdiff_subset]
    intro c hc hcv Tr hTr
    obtain ⟨d, hd, hdc, hd4⟩ := hvortex c hc hcv
    have hv : d.verts = c.verts := congrArg (fun x => x.2.1) hdc
    have he : d.edges = c.edges := congrArg (fun x => x.2.2) hdc
    have hp' : d.ports = c.ports := congrArg Prod.fst hdc
    refine hBrel_d d hd hd4 Tr ?_
    rw [hv, he, hp']
    exact hTr
  · -- Breadth.
    have hcount : R''.breadth = (R''.cells.map Cell.data).countP
        (fun x => decide (4 ≤ x.1.length)) := by
      unfold SurfaceRendition.breadth SurfaceRendition.vortices
      rw [← List.countP_eq_length_filter, List.countP_map]
      rfl
    rw [hcount, hdata, List.map_append, List.countP_append]
    have hE₀0 : (E₀.map Cell.data).countP (fun x => decide (4 ≤ x.1.length)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have := hE₀ord c hc
      unfold Cell.IsOrdinary at this
      show ¬ (decide (4 ≤ c.ports.length) = true)
      simp only [decide_eq_true_eq]
      wr_omega
    have hB0 : (Brel.cells.map Cell.data).countP (fun x => decide (4 ≤ x.1.length)) =
        Brel.breadth := by
      unfold Rendition.breadth
      rw [← List.countP_eq_length_filter, List.countP_map]
      rfl
    rw [hE₀0, hB0, hBrel_br]
    wr_omega
  · -- Euler characteristic.
    rw [hχ'', St.hχ, hBrel.2.1]
    ring
  · -- Orientability.
    rw [hor'', St.hor]
    exact ⟨fun h => h.1, fun h => ⟨h, Map.isOrientable_of_eulerChar_eq_two hBrel.1.1 hBrel.2.1⟩⟩
  · -- Disjoint vortex disks.
    intro i k hik hi hk
    refine ⟨fun v hvi hvk => ?_, fun hfi hfk => hR''.distinct_faces hik hfi hfk⟩
    have hlenR : R''.cells.length = E₀.length + Brel.cells.length := by
      have := congrArg List.length hdata
      simp only [List.length_map, List.length_append] at this
      wr_omega
    have hidx : ∀ m : Fin R''.cells.length, R''.cells[m].IsVortex →
        ∃ hm : E₀.length ≤ m.1, R''.cells[m].ports =
          (Brel.cells[m.1 - E₀.length]'(by wr_omega)).ports := by
      intro m hm
      have hm' : m.1 < (E₀ ++ Brel.cells).length := by simp only [List.length_append]; wr_omega
      have hpm : R''.cells[m].ports = (E₀ ++ Brel.cells)[m.1].ports :=
        congrArg Prod.fst (Cell.data_getElem_of_map_eq hdata m.2 hm')
      by_cases hlt : m.1 < E₀.length
      · exfalso
        rw [List.getElem_append_left hlt] at hpm
        have := hE₀ord _ (List.getElem_mem hlt)
        unfold Cell.IsOrdinary at this
        unfold Cell.IsVortex at hm
        rw [hpm] at hm
        wr_omega
      · refine ⟨by wr_omega, ?_⟩
        rw [hpm, List.getElem_append_right (by wr_omega)]
    obtain ⟨hi0, hpi⟩ := hidx i hi
    obtain ⟨hk0, hpk⟩ := hidx k hk
    have hi' : 4 ≤ (Brel.cells[i.1 - E₀.length]'(by wr_omega)).ports.length := by
      rw [← hpi]; exact hi
    have hk' : 4 ≤ (Brel.cells[k.1 - E₀.length]'(by wr_omega)).ports.length := by
      rw [← hpk]; exact hk
    rw [hpi] at hvi
    rw [hpk] at hvk
    exact Rendition.ports_disjoint_of_closedVortexDisksDisjoint hBrel hBrel_disj
      (i := ⟨i.1 - E₀.length, by wr_omega⟩) (j := ⟨k.1 - E₀.length, by wr_omega⟩)
      (fun h => hik (Fin.ext (by have := congrArg Fin.val h; simp only at this; wr_omega)))
      hi' hk' hvi hvk
  · -- The kept cells.
    rw [hdata, List.map_append]
    exact List.Subset.trans St.hkeep (List.subset_append_left _ _)

end Stage

end

end MinorDecomp
