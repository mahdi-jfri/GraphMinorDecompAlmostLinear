module

public import MinorDecomp.Nest.BandAlgoPlanarKind
public import MinorDecomp.Nest.Lemma107PlanarData
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The sphere data of a planar band, at given spheres, radial paths, and host (`Lemma107PlanarGiven`)

Lemma 10.7 (`lem:band-step`, planar kind `AA^R`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) produces a
`BandSphereData` for a planar band directly from its given objects:

* `PlanarRaysData`: bundles the given gap radial path indices `cut`, `join`, `enter` for both
  openings and their 10 facts, with sphere transport and uniqueness lemmas for `cut` and `join`.
* `PlanarHost`: bundles the two-hole host rendition `(host, hole, rev)` and its host clauses, with
  transport across spheres sharing `coreV`/`coreE`/`topList` and across `NodeMapIso`.
* `PlanarGiven`: bundles `Z`, `g`, `Vout`, `Eout`, `sph`, `rays`, `sel`, `H`, and the remaining
  clauses of `BandSphereData lemma107PlanarD … .planar …`.
* `planarData_of_given` / `planarData_of_given_fields`: constructs `BandSphereData` whose fields
  are definitionally the given objects.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 2. Gap Radial Path Indices (`PlanarRaysData`) -/

/-- Bundled gap radial path indices `cut`, `join`, `enter` and their 10 clauses for two given planar
opening spheres `sph : Fin BandKind.planar.openings → BandSphere S.graph n`. -/
structure PlanarRaysData {p n : ℕ} {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path)
    (nG : Fin BandKind.planar.openings → ℕ)
    (gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K)
    (Z : Finset ℕ) (g : ℕ) (hg_lt : g + 3 * n + 3 < s)
    (sph : Fin BandKind.planar.openings → BandSphere S.graph n) where
  cut : (o : Fin BandKind.planar.openings) → Fin (nG o) → ℕ
  join : (o : Fin BandKind.planar.openings) → Fin (nG o) → ℕ
  enter : (o : Fin BandKind.planar.openings) → Fin (nG o) → ℕ
  enter_le : ∀ o k, enter o k ≤ join o k
  join_lt_cut : ∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length
  cut_opening : ∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ (sph o).ports ∧
    (P (gap o k)).verts.getD (cut o k) 0 ∈ (C ⟨g, by wr_omega⟩).verts ∧
    ∀ j < cut o k, ∀ o', (P (gap o k)).verts.getD j 0 ∉ (sph o').ports
  contacts : ∀ o k (i : Fin (3 * n + 2)),
    (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ ((sph o).D i).verts ↔
      (P (gap o k)).verts.getD j 0 ∈ (C ⟨g + i.1 + 1, by have := i.2; wr_omega⟩).verts)) ∧
    ∀ j < (P (gap o k)).verts.length,
      (P (gap o k)).verts.getD j 0 ∈ (C ⟨g + i.1 + 1, by have := i.2; wr_omega⟩).verts →
      j < cut o k
  ray_off : ∀ o k, ∀ j ≤ cut o k, (P (gap o k)).verts.getD j 0 ∉ Z ∧
    ∀ o', o' ≠ o → (P (gap o k)).verts.getD j 0 ∉ (sph o').insideV (BandSphere.top n)
  enter_out : ∀ o k, (sph o).M.IsNode ((P (gap o k)).verts.getD (enter o k) 0) ∧
    ((P (gap o k)).verts.getD (enter o k) 0 ∈ ((sph o).D (BandSphere.top n)).verts ∨
      ∃ z, (sph o).M.lab z = some ((P (gap o k)).verts.getD (enter o k) 0) ∧
        (sph o).M.SameFaceSide ((sph o).Γ (BandSphere.top n)) z (sph o).fOut)
  ray_cells : ∀ o k, ∀ e ∈ ((P (gap o k)).subpath (enter o k) (cut o k)).edges,
    ∃ k' : Fin (sph o).cells.length, e ∈ (sph o).cells[k'].edges
  ray_orth : ∀ o k (i : Fin (3 * n + 2)),
    IsOrthogonalToCycle ((P (gap o k)).subpath (enter o k) (cut o k)) ((sph o).D i)
  join_last : ∀ o k,
    (P (gap o k)).verts.getD (join o k) 0 ∈ ((sph o).D (BandSphere.top n)).verts ∧
    R.map.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
    (sph o).M.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
    ∀ j, join o k < j → j ≤ cut o k →
      (P (gap o k)).verts.getD j 0 ∈ ((sph o).D (BandSphere.top n)).verts →
      ¬ R.map.IsNode ((P (gap o k)).verts.getD j 0) ∧
      ¬ (sph o).M.IsNode ((P (gap o k)).verts.getD j 0)
  leg_outside : ∀ o k, ∀ v ∈ ((P (gap o k)).subpath 0 (join o k)).verts,
    v ∉ (T.ringClosedInner hR arcChoice hN ⟨g + 3 * n + 1, by wr_omega⟩).verts

namespace PlanarRaysData

/-- Transport `PlanarRaysData` across a replacement of `sph` that preserves `ports`, `D`'s vertex
and edge sets, `insideV top`, `M.IsNode`, cell edge coverage, and outer-side entry. -/
def transportSph {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path}
    {nG : Fin BandKind.planar.openings → ℕ}
    {gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K}
    {Z : Finset ℕ} {g : ℕ} {hg_lt : g + 3 * n + 3 < s}
    {sph sph' : Fin BandKind.planar.openings → BandSphere S.graph n}
    (rays : PlanarRaysData (p := p) T hR arcChoice hN P nG gap Z g hg_lt sph)
    (hports : ∀ o, (sph' o).ports = (sph o).ports)
    (hD_verts : ∀ o i v, v ∈ ((sph' o).D i).verts ↔ v ∈ ((sph o).D i).verts)
    (hD_edges : ∀ o i e, e ∈ ((sph' o).D i).edges ↔ e ∈ ((sph o).D i).edges)
    (hnode : ∀ o v, (sph' o).M.IsNode v ↔ (sph o).M.IsNode v)
    (hinsideTop : ∀ o, (sph' o).insideV (BandSphere.top n) = (sph o).insideV (BandSphere.top n))
    (hcellE : ∀ o e, (∃ k : Fin (sph o).cells.length, e ∈ (sph o).cells[k].edges) →
      ∃ k : Fin (sph' o).cells.length, e ∈ (sph' o).cells[k].edges)
    (hout : ∀ o v,
      (∃ z, (sph o).M.lab z = some v ∧ (sph o).M.SameFaceSide ((sph o).Γ (BandSphere.top n)) z (sph o).fOut) →
      ∃ z, (sph' o).M.lab z = some v ∧ (sph' o).M.SameFaceSide ((sph' o).Γ (BandSphere.top n)) z (sph' o).fOut) :
    PlanarRaysData (p := p) T hR arcChoice hN P nG gap Z g hg_lt sph' where
  cut := rays.cut
  join := rays.join
  enter := rays.enter
  enter_le := rays.enter_le
  join_lt_cut := rays.join_lt_cut
  cut_opening o k := by
    have h := rays.cut_opening o k
    exact ⟨(hports o).symm ▸ h.1, h.2.1, fun j hj o' => (hports o').symm ▸ h.2.2 j hj o'⟩
  contacts o k i := by
    obtain ⟨h1, h2⟩ := rays.contacts o k i
    exact ⟨fun j hj => (hD_verts o i _).trans (h1 j hj), h2⟩
  ray_off o k j hj := by
    have h := rays.ray_off o k j hj
    exact ⟨h.1, fun o' ho' => (hinsideTop o').symm ▸ h.2 o' ho'⟩
  enter_out o k := by
    obtain ⟨hn, hD_or⟩ := rays.enter_out o k
    refine ⟨(hnode o _).mpr hn, ?_⟩
    rcases hD_or with hDv | hside
    · left; exact (hD_verts o (BandSphere.top n) _).mpr hDv
    · right; exact hout o _ hside
  ray_cells o k e he := hcellE o e (rays.ray_cells o k e he)
  ray_orth o k i := by
    obtain ⟨a₀, a₁, hle, hlt, hv, he⟩ := rays.ray_orth o k i
    exact ⟨a₀, a₁, hle, hlt, fun t => (hD_verts o i _).trans (hv t), fun t => (hD_edges o i _).trans (he t)⟩
  join_last o k := by
    obtain ⟨h1, h2, h3, h4⟩ := rays.join_last o k
    refine ⟨(hD_verts o (BandSphere.top n) _).mpr h1, h2, (hnode o _).mpr h3, fun j hj1 hj2 hjD => ?_⟩
    obtain ⟨hRnot, hSnot⟩ := h4 j hj1 hj2 ((hD_verts o (BandSphere.top n) _).mp hjD)
    exact ⟨hRnot, fun h => hSnot ((hnode o _).mp h)⟩
  leg_outside := rays.leg_outside

end PlanarRaysData

/-! ## 3. Two-Hole Host Rendition (`PlanarHost`) -/

/-- The two-hole planar host rendition `(host, hole, rev)` for two given opening spheres `sph`. -/
structure PlanarHost (S : Society) {n : ℕ} (Z : Finset ℕ) (Vout Eout : Set ℕ)
    (sph : Fin BandKind.planar.openings → BandSphere S.graph n) where
  host : Rendition
  hole : Fin BandKind.planar.openings → Fin host.cells.length
  rev : Fin BandKind.planar.openings → Bool
  host_rend : host.IsBorderedRenditionOn S.graph (bandHostV S.graph Z Vout sph)
    (bandHostE S.graph Z Eout sph) S.sites
  host_euler : host.map.eulerChar = BandKind.planar.eulerChar
  host_orient : host.map.IsOrientable ↔ BandKind.planar.isOrientable = true
  hole_inj : Function.Injective hole
  hole_disj : ∀ o₁ o₂, o₁ ≠ o₂ →
    ∀ (h₁ : host.cells[hole o₁].face < host.map.F) (h₂ : host.cells[hole o₂].face < host.map.F)
      (z₁ z₂ : Fin host.map.F), host.map.SameFace ⟨_, h₁⟩ z₁ → host.map.SameFace ⟨_, h₂⟩ z₂ →
      ¬ host.map.SameVertex z₁ z₂
  host_ordinary : ∀ i : Fin host.cells.length, (∀ o, i ≠ hole o) → host.cells[i].IsOrdinary
  hole_ports : ∀ o, host.cells[hole o].ports =
    if rev o then (sph o).topList.reverse else (sph o).topList
  hole_verts : ∀ o, host.cells[hole o].verts = host.cells[hole o].ports
  hole_edges : ∀ o, host.cells[hole o].edges = []

namespace PlanarHost

/-- Transport a `PlanarHost` along a `NodeMapIso` `φ : NodeMapIso H.host.map M₂`, remapping
`outer` and every cell's `face` through `φ.e` while preserving `hole` and `rev`. -/
def transportMapIso {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph : Fin BandKind.planar.openings → BandSphere S.graph n}
    (H : PlanarHost S Z Vout Eout sph) {M₂ : NodeMap} (φ : NodeMapIso H.host.map M₂) :
    PlanarHost S Z Vout Eout sph :=
  let hOut : H.host.outer < H.host.map.F := H.host_rend.2.2.1.choose
  let cells₂ : List Cell := H.host.cells.map fun c =>
    if h : c.face < H.host.map.F then { c with face := (φ.e ⟨c.face, h⟩).1 } else c
  let host₂ : Rendition := ⟨M₂, (φ.e ⟨H.host.outer, hOut⟩).1, cells₂, H.host.center⟩
  let hole₂ : Fin BandKind.planar.openings → Fin host₂.cells.length :=
    fun o => ⟨(H.hole o).1, by simp [host₂, cells₂]⟩
  have hcell_face : ∀ c ∈ H.host.cells, c.face < H.host.map.F := fun c hc =>
    (H.host_rend.2.2.2.1 c hc).2.2.2.choose
  have hcell_get : ∀ (k : Fin H.host.cells.length),
      cells₂[k.1]'(by simp [cells₂]) =
        { H.host.cells[k] with face := (φ.e ⟨H.host.cells[k].face, hcell_face _ (List.getElem_mem k.2)⟩).1 } := by
    intro k
    have hlt := hcell_face _ (List.getElem_mem k.2)
    simp [cells₂, hlt]
  { host := host₂
    hole := hole₂
    rev := H.rev
    host_rend := by
      obtain ⟨hval, hnodes, ⟨hOut', hOutApp⟩, hcells, hnotOut, hdisj, hedges, hcov, hverts, hnp, hsh⟩ :=
        H.host_rend
      refine ⟨φ.isValid_of hval, fun v hv => hnodes v ((φ.isNode_iff v).mp hv),
        ⟨(φ.e ⟨H.host.outer, hOut⟩).2, (φ.appearsAround_iff ⟨H.host.outer, hOut⟩ S.sites).mpr hOutApp⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have hlt := hcell_face c₀ hc₀
        simp only [hlt, ↓reduceDIte]
        obtain ⟨hnd, hpv, hvv, ⟨_, happ⟩⟩ := hcells c₀ hc₀
        exact ⟨hnd, hpv, hvv, ⟨(φ.e ⟨c₀.face, hlt⟩).2, (φ.appearsAround_iff ⟨c₀.face, hlt⟩ c₀.ports).mpr happ⟩⟩
      · intro c hc hcf hof
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have hlt := hcell_face c₀ hc₀
        simp only [hlt, ↓reduceDIte] at hcf ⊢
        intro hsf
        exact hnotOut c₀ hc₀ hlt hOut ((φ.sameFace_iff ⟨c₀.face, hlt⟩ ⟨H.host.outer, hOut⟩).mp hsf)
      · intro i j hij hi hj hsf
        have hi₀ : i.1 < H.host.cells.length := by simpa [host₂, cells₂] using i.2
        have hj₀ : j.1 < H.host.cells.length := by simpa [host₂, cells₂] using j.2
        have hij₀ : (⟨i.1, hi₀⟩ : Fin H.host.cells.length) ≠ ⟨j.1, hj₀⟩ :=
          fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
        have hgi := hcell_get ⟨i.1, hi₀⟩
        have hgj := hcell_get ⟨j.1, hj₀⟩
        have hfi : (⟨host₂.cells[i].face, hi⟩ : Fin M₂.F) =
            φ.e ⟨H.host.cells[i.1]'hi₀ |>.face, hcell_face _ (List.getElem_mem hi₀)⟩ :=
          Fin.ext (by simpa [host₂] using congrArg Cell.face hgi)
        have hfj : (⟨host₂.cells[j].face, hj⟩ : Fin M₂.F) =
            φ.e ⟨H.host.cells[j.1]'hj₀ |>.face, hcell_face _ (List.getElem_mem hj₀)⟩ :=
          Fin.ext (by simpa [host₂] using congrArg Cell.face hgj)
        rw [hfi, hfj, φ.sameFace_iff] at hsf
        exact hdisj ⟨i.1, hi₀⟩ ⟨j.1, hj₀⟩ hij₀ _ _ hsf
      · intro c hc e he
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have hlt := hcell_face c₀ hc₀
        simp only [hlt, ↓reduceDIte] at he ⊢
        exact hedges c₀ hc₀ e he
      · intro e he
        obtain ⟨i, hi, huniq⟩ := hcov e he
        refine ⟨⟨i.1, by simp [host₂, cells₂]⟩, ?_, fun i' hi' => ?_⟩
        · have hlt := hcell_face _ (List.getElem_mem i.2)
          simpa [host₂, cells₂, hlt] using hi
        · have hi'₀ : i'.1 < H.host.cells.length := by simpa [host₂, cells₂] using i'.2
          have hgi' := hcell_get ⟨i'.1, hi'₀⟩
          have hmem : e ∈ (H.host.cells[i'.1]'hi'₀).edges := by
            have : e ∈ (cells₂[i'.1]'(by simp [cells₂]; exact hi'₀)).edges := hi'
            rw [hgi'] at this; exact this
          exact Fin.ext (by simpa using congrArg Fin.val (huniq ⟨i'.1, hi'₀⟩ hmem))
      · intro v hv
        rcases hverts v hv with hn | ⟨c₀, hc₀, hvc⟩
        · exact Or.inl ((φ.isNode_iff v).mpr hn)
        · have hlt := hcell_face c₀ hc₀
          exact Or.inr ⟨{ c₀ with face := (φ.e ⟨c₀.face, hlt⟩).1 },
            List.mem_map.mpr ⟨c₀, hc₀, by simp [hlt]⟩, hvc⟩
      · intro c hc v hv hn
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have hlt := hcell_face c₀ hc₀
        simp only [hlt, ↓reduceDIte] at hv ⊢
        exact hnp c₀ hc₀ v hv ((φ.isNode_iff v).mp hn)
      · intro i j hij v h1 h2
        have hi₀ : i.1 < H.host.cells.length := by simpa [host₂, cells₂] using i.2
        have hj₀ : j.1 < H.host.cells.length := by simpa [host₂, cells₂] using j.2
        have hij₀ : (⟨i.1, hi₀⟩ : Fin H.host.cells.length) ≠ ⟨j.1, hj₀⟩ :=
          fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
        have hgi := hcell_get ⟨i.1, hi₀⟩
        have hgj := hcell_get ⟨j.1, hj₀⟩
        have h1' : v ∈ (H.host.cells[i.1]'hi₀).verts := by
          have : v ∈ (cells₂[i.1]'(by simp [cells₂]; exact hi₀)).verts := h1
          rw [hgi] at this; exact this
        have h2' : v ∈ (H.host.cells[j.1]'hj₀).verts := by
          have : v ∈ (cells₂[j.1]'(by simp [cells₂]; exact hj₀)).verts := h2
          rw [hgj] at this; exact this
        exact (φ.isNode_iff v).mpr (hsh ⟨i.1, hi₀⟩ ⟨j.1, hj₀⟩ hij₀ v h1' h2')
    host_euler := φ.eulerChar_eq.trans H.host_euler
    host_orient := by
      have hori : M₂.IsOrientable ↔ H.host.map.IsOrientable := by
        constructor
        · rintro ⟨col, hcol⟩
          refine ⟨fun x => col (φ.e x), fun x => ?_⟩
          dsimp only
          refine ⟨by rw [← φ.map_t0]; exact (hcol (φ.e x)).1,
                  by rw [← φ.map_t1]; exact (hcol (φ.e x)).2.1,
                  by rw [← φ.map_t2]; exact (hcol (φ.e x)).2.2⟩
        · rintro ⟨col, hcol⟩
          refine ⟨fun y => col (φ.symm.e y), fun y => ?_⟩
          dsimp only
          refine ⟨by rw [← φ.symm.map_t0]; exact (hcol (φ.symm.e y)).1,
                  by rw [← φ.symm.map_t1]; exact (hcol (φ.symm.e y)).2.1,
                  by rw [← φ.symm.map_t2]; exact (hcol (φ.symm.e y)).2.2⟩
      exact hori.trans H.host_orient
    hole_inj := fun o₁ o₂ h => H.hole_inj (Fin.ext (by simpa [hole₂] using congrArg Fin.val h))
    hole_disj := fun o₁ o₂ hne h₁ h₂ z₁ z₂ hsf1 hsf2 hsv => by
      have hg1 := hcell_get (H.hole o₁)
      have hg2 := hcell_get (H.hole o₂)
      have hf1 : (⟨host₂.cells[hole₂ o₁].face, h₁⟩ : Fin M₂.F) =
          φ.e ⟨H.host.cells[H.hole o₁].face, hcell_face _ (List.getElem_mem (H.hole o₁).2)⟩ :=
        Fin.ext (by simpa [host₂, hole₂] using congrArg Cell.face hg1)
      have hf2 : (⟨host₂.cells[hole₂ o₂].face, h₂⟩ : Fin M₂.F) =
          φ.e ⟨H.host.cells[H.hole o₂].face, hcell_face _ (List.getElem_mem (H.hole o₂).2)⟩ :=
        Fin.ext (by simpa [host₂, hole₂] using congrArg Cell.face hg2)
      obtain ⟨w₁, rfl⟩ := φ.e.surjective z₁
      obtain ⟨w₂, rfl⟩ := φ.e.surjective z₂
      rw [hf1, φ.sameFace_iff] at hsf1
      rw [hf2, φ.sameFace_iff] at hsf2
      exact H.hole_disj o₁ o₂ hne _ _ w₁ w₂ hsf1 hsf2 ((φ.sameVertex_iff w₁ w₂).mp hsv)
    host_ordinary := fun i hi => by
      have hi₀ : i.1 < H.host.cells.length := by simpa [host₂, cells₂] using i.2
      have hgi := hcell_get ⟨i.1, hi₀⟩
      have hord := H.host_ordinary ⟨i.1, hi₀⟩
        (fun o ho => hi o (Fin.ext (by simpa [hole₂] using congrArg Fin.val ho)))
      dsimp only [Cell.IsOrdinary] at hord ⊢
      simpa [host₂, hgi] using hord
    hole_ports := fun o => by
      have hgo := hcell_get (H.hole o)
      have h := H.hole_ports o
      simpa [host₂, hole₂, hgo] using h
    hole_verts := fun o => by
      have hgo := hcell_get (H.hole o)
      have h := H.hole_verts o
      simpa [host₂, hole₂, hgo] using h
    hole_edges := fun o => by
      have hgo := hcell_get (H.hole o)
      have h := H.hole_edges o
      simpa [host₂, hole₂, hgo] using h }

/-- Replace the two vortex hole cells of a `PlanarHost` (updating their `ports`/`verts`,
representative face flags within the same `SameFace` classes, and `rev`) alongside spheres `sph'`
that preserve `coreV`, `coreE`, and the vertex set of each `topList`. -/
def withHoles {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph sph' : Fin BandKind.planar.openings → BandSphere S.graph n}
    (H : PlanarHost S Z Vout Eout sph)
    (hV : ∀ o, (sph' o).coreV = (sph o).coreV)
    (hE : ∀ o, (sph' o).coreE = (sph o).coreE)
    (hT_mem : ∀ o v, v ∈ (sph' o).topList ↔ v ∈ (sph o).topList)
    (rev' : Fin BandKind.planar.openings → Bool)
    (newFace : Fin BandKind.planar.openings → Fin H.host.map.F)
    (hface : ∀ o (hf : H.host.cells[H.hole o].face < H.host.map.F),
      H.host.map.SameFace ⟨H.host.cells[H.hole o].face, hf⟩ (newFace o))
    (hnd : ∀ o, (if rev' o then (sph' o).topList.reverse else (sph' o).topList).Nodup)
    (happ : ∀ o, H.host.map.AppearsAround (newFace o)
      (if rev' o then (sph' o).topList.reverse else (sph' o).topList)) :
    PlanarHost S Z Vout Eout sph' :=
  let o0 : Fin BandKind.planar.openings := ⟨0, by decide⟩
  let o1 : Fin BandKind.planar.openings := ⟨1, by decide⟩
  let newPorts (o : Fin BandKind.planar.openings) : List ℕ :=
    if rev' o then (sph' o).topList.reverse else (sph' o).topList
  let holeCell (o : Fin BandKind.planar.openings) : Cell :=
    ⟨newPorts o, newPorts o, [], (newFace o).1⟩
  let cells' : List Cell := List.ofFn fun i : Fin H.host.cells.length =>
    if i = H.hole o0 then holeCell o0
    else if i = H.hole o1 then holeCell o1
    else H.host.cells[i]
  let host' : Rendition := ⟨H.host.map, H.host.outer, cells', H.host.center⟩
  let hole' : Fin BandKind.planar.openings → Fin host'.cells.length :=
    fun o => ⟨(H.hole o).1, by simp [host', cells']⟩
  have h01 : H.hole o1 ≠ H.hole o0 := fun h => by
    have := congrArg Fin.val (H.hole_inj h); simp [o0, o1] at this
  have hcell_get_hole : ∀ o, cells'[(H.hole o).1]'(by simp [cells']) = holeCell o := fun o => by
    have ho : o = o0 ∨ o = o1 := by
      rcases o with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by simp [BandKind.openings] at hv; wr_omega
      rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases ho with rfl | rfl
    · simp [cells']
    · simp [cells', h01]
  have hcell_get_ord : ∀ (i : Fin H.host.cells.length), (∀ o, i ≠ H.hole o) →
      cells'[i.1]'(by simp [cells']) = H.host.cells[i] := fun i hi => by
    simp [cells', hi o0, hi o1]
  have hports_mem : ∀ o v, v ∈ newPorts o ↔ v ∈ H.host.cells[H.hole o].verts := fun o v => by
    rw [H.hole_verts o, H.hole_ports o]
    dsimp only [newPorts]
    split_ifs <;> simp [hT_mem o v]
  have hcell_face_old : ∀ i : Fin H.host.cells.length, H.host.cells[i].face < H.host.map.F := fun i =>
    (H.host_rend.2.2.2.1 _ (List.getElem_mem i.2)).2.2.2.choose
  have hcell_sf : ∀ (i : Fin H.host.cells.length) (hf : (cells'[i.1]'(by simp [cells'])).face < H.host.map.F),
      H.host.map.SameFace ⟨H.host.cells[i].face, hcell_face_old i⟩ ⟨(cells'[i.1]'(by simp [cells'])).face, hf⟩ := by
    intro i hf
    by_cases h0 : i = H.hole o0
    · subst h0
      have hget := hcell_get_hole o0
      have heq : (⟨(cells'[(H.hole o0).1]'(by simp [cells'])).face, hf⟩ : Fin H.host.map.F) = newFace o0 :=
        Fin.ext (by simp [hget, holeCell])
      rw [heq]; exact hface o0 (hcell_face_old (H.hole o0))
    · by_cases h1 : i = H.hole o1
      · subst h1
        have hget := hcell_get_hole o1
        have heq : (⟨(cells'[(H.hole o1).1]'(by simp [cells'])).face, hf⟩ : Fin H.host.map.F) = newFace o1 :=
          Fin.ext (by simp [hget, holeCell])
        rw [heq]; exact hface o1 (hcell_face_old (H.hole o1))
      · have hord : ∀ o, i ≠ H.hole o := fun o => by
          rcases o with ⟨v, hv⟩
          have : v = 0 ∨ v = 1 := by simp [BandKind.openings] at hv; wr_omega
          rcases this with rfl | rfl
          · exact h0
          · exact h1
        have hget := hcell_get_ord i hord
        have heq : (⟨(cells'[i.1]'(by simp [cells'])).face, hf⟩ : Fin H.host.map.F) =
            ⟨H.host.cells[i].face, hcell_face_old i⟩ := Fin.ext (by simp [hget])
        rw [heq]; exact H.host.map.sameFace_refl _
  have hHV : bandHostV S.graph Z Vout sph' = bandHostV S.graph Z Vout sph := by
    ext v; simp [bandHostV, hV, hT_mem]
  have hHE : bandHostE S.graph Z Eout sph' = bandHostE S.graph Z Eout sph := by
    ext e; simp [bandHostE, hE]
  { host := host'
    hole := hole'
    rev := rev'
    host_rend := by
      rw [hHV, hHE]
      obtain ⟨hval, hnodes, ⟨hOut, hOutApp⟩, hcells, hnotOut, hdisj, hedges, hcov, hverts, hnp, hsh⟩ :=
        H.host_rend
      refine ⟨hval, hnodes, ⟨hOut, hOutApp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        by_cases h0 : i = H.hole o0
        · simp only [h0, ↓reduceIte, holeCell]
          refine ⟨hnd o0, fun _ h => h, fun v hv => ?_, ⟨(newFace o0).2, happ o0⟩⟩
          exact (hcells _ (List.getElem_mem (H.hole o0).2)).2.2.1 v ((hports_mem o0 v).mp hv)
        · by_cases h1 : i = H.hole o1
          · simp only [h1, h01, ↓reduceIte, holeCell]
            refine ⟨hnd o1, fun _ h => h, fun v hv => ?_, ⟨(newFace o1).2, happ o1⟩⟩
            exact (hcells _ (List.getElem_mem (H.hole o1).2)).2.2.1 v ((hports_mem o1 v).mp hv)
          · simp only [h0, h1, ↓reduceIte]
            exact hcells _ (List.getElem_mem i.2)
      · intro c hc hf ho hsf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have hi0 : i < H.host.cells.length := by simpa [host', cells'] using hi
        exact hnotOut _ (List.getElem_mem hi0) (hcell_face_old ⟨i, hi0⟩) ho
          ((hcell_sf ⟨i, hi0⟩ hf).trans hsf)
      · intro i j hij hfi hfj hsf
        have hi0 : i.1 < H.host.cells.length := by simpa [host', cells'] using i.2
        have hj0 : j.1 < H.host.cells.length := by simpa [host', cells'] using j.2
        have hij0 : (⟨i.1, hi0⟩ : Fin H.host.cells.length) ≠ ⟨j.1, hj0⟩ :=
          fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
        exact hdisj ⟨i.1, hi0⟩ ⟨j.1, hj0⟩ hij0 (hcell_face_old ⟨i.1, hi0⟩) (hcell_face_old ⟨j.1, hj0⟩)
          (((hcell_sf ⟨i.1, hi0⟩ hfi).trans hsf).trans (hcell_sf ⟨j.1, hj0⟩ hfj).symm)
      · intro c hc e he
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        by_cases h0 : i = H.hole o0
        · simp [h0, holeCell] at he
        · by_cases h1 : i = H.hole o1
          · simp [h1, h01, holeCell] at he
          · simp only [h0, h1, ↓reduceIte] at he ⊢
            exact hedges _ (List.getElem_mem i.2) e he
      · intro e he
        obtain ⟨i, hce, huniq⟩ := hcov e he
        have hnot_hole : ∀ o, i ≠ H.hole o := fun o heq => by
          rw [heq, H.hole_edges o] at hce; exact List.not_mem_nil hce
        refine ⟨⟨i.1, by simp [host', cells']⟩, ?_, fun i' hi' => ?_⟩
        · change e ∈ (cells'[i.1]'(by simp [cells'])).edges
          rw [hcell_get_ord i hnot_hole]; exact hce
        · have hi'0 : i'.1 < H.host.cells.length := by simpa [host', cells'] using i'.2
          have hnot' : ∀ o, (⟨i'.1, hi'0⟩ : Fin H.host.cells.length) ≠ H.hole o := fun o heq => by
            have hg := hcell_get_hole o
            have hval : i'.1 = (H.hole o).1 := congrArg Fin.val heq
            have hci : cells'[i'.1]'(by simp [cells']; exact hi'0) = holeCell o := by
              simpa [hval] using hg
            change e ∈ (cells'[i'.1]'(by simp [cells']; exact hi'0)).edges at hi'
            rw [hci] at hi'; exact List.not_mem_nil hi'
          change e ∈ (cells'[i'.1]'(by simp [cells']; exact hi'0)).edges at hi'
          rw [hcell_get_ord ⟨i'.1, hi'0⟩ hnot'] at hi'
          have heq_idx : (⟨i'.1, hi'0⟩ : Fin H.host.cells.length) = i := huniq ⟨i'.1, hi'0⟩ hi'
          have hval_idx : i'.1 = i.1 := congrArg Fin.val heq_idx
          exact Fin.ext hval_idx
      · intro v hv
        rcases hverts v hv with hn | ⟨c, hc, hvc⟩
        · exact Or.inl hn
        · right
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          have hi' : i < cells'.length := by simp [cells']; exact hi
          refine ⟨cells'[i]'hi', List.getElem_mem _, ?_⟩
          by_cases h0 : (⟨i, hi⟩ : Fin H.host.cells.length) = H.hole o0
          · have hval : i = (H.hole o0).1 := congrArg Fin.val h0
            subst hval
            rw [hcell_get_hole o0]
            exact (hports_mem o0 v).mpr hvc
          · by_cases h1 : (⟨i, hi⟩ : Fin H.host.cells.length) = H.hole o1
            · have hval : i = (H.hole o1).1 := congrArg Fin.val h1
              subst hval
              rw [hcell_get_hole o1]
              exact (hports_mem o1 v).mpr hvc
            · have hord : ∀ o, (⟨i, hi⟩ : Fin H.host.cells.length) ≠ H.hole o := fun o => by
                rcases o with ⟨k, hk⟩
                have : k = 0 ∨ k = 1 := by simp [BandKind.openings] at hk; wr_omega
                rcases this with rfl | rfl <;> [exact h0; exact h1]
              rw [hcell_get_ord ⟨i, hi⟩ hord]; exact hvc
      · intro c hc v hv hndv
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        by_cases h0 : i = H.hole o0
        · simp [h0, holeCell] at hv ⊢; exact hv
        · by_cases h1 : i = H.hole o1
          · simp [h1, h01, holeCell] at hv ⊢; exact hv
          · simp only [h0, h1, ↓reduceIte] at hv ⊢
            exact hnp _ (List.getElem_mem i.2) v hv hndv
      · intro i j hij v h1 h2
        have hi0 : i.1 < H.host.cells.length := by simpa [host', cells'] using i.2
        have hj0 : j.1 < H.host.cells.length := by simpa [host', cells'] using j.2
        have hij0 : (⟨i.1, hi0⟩ : Fin H.host.cells.length) ≠ ⟨j.1, hj0⟩ :=
          fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
        have hmem_old : ∀ (k : Fin H.host.cells.length),
            v ∈ (cells'[k.1]'(by simp [cells'])).verts → v ∈ H.host.cells[k].verts := fun k hvk => by
          by_cases h0 : k = H.hole o0
          · subst h0; rw [hcell_get_hole o0] at hvk; exact (hports_mem o0 v).mp hvk
          · by_cases h1 : k = H.hole o1
            · subst h1; rw [hcell_get_hole o1] at hvk; exact (hports_mem o1 v).mp hvk
            · have hord : ∀ o, k ≠ H.hole o := fun o => by
                rcases o with ⟨m, hm⟩
                have : m = 0 ∨ m = 1 := by simp [BandKind.openings] at hm; wr_omega
                rcases this with rfl | rfl <;> [exact h0; exact h1]
              rw [hcell_get_ord k hord] at hvk; exact hvk
        exact hsh ⟨i.1, hi0⟩ ⟨j.1, hj0⟩ hij0 v (hmem_old ⟨i.1, hi0⟩ h1) (hmem_old ⟨j.1, hj0⟩ h2)
    host_euler := H.host_euler
    host_orient := H.host_orient
    hole_inj := fun o₁ o₂ h => H.hole_inj (Fin.ext (by simpa [hole'] using congrArg Fin.val h))
    hole_disj := fun o₁ o₂ hne h₁ h₂ z₁ z₂ hsf1 hsf2 hsv => by
      have hs1 := hcell_sf (H.hole o₁) h₁
      have hs2 := hcell_sf (H.hole o₂) h₂
      exact H.hole_disj o₁ o₂ hne (hcell_face_old (H.hole o₁)) (hcell_face_old (H.hole o₂))
        z₁ z₂ (hs1.trans hsf1) (hs2.trans hsf2) hsv
    host_ordinary := fun i hi => by
      have hi0 : i.1 < H.host.cells.length := by simpa [host', cells'] using i.2
      have hord : ∀ o, (⟨i.1, hi0⟩ : Fin H.host.cells.length) ≠ H.hole o :=
        fun o ho => hi o (Fin.ext (by simpa [hole'] using congrArg Fin.val ho))
      have hget := hcell_get_ord ⟨i.1, hi0⟩ hord
      change (cells'[i.1]'(by simp [cells']; exact hi0)).IsOrdinary
      rw [hget]; exact H.host_ordinary ⟨i.1, hi0⟩ hord
    hole_ports := fun o => by
      change (cells'[(H.hole o).1]'(by simp [cells'])).ports = newPorts o
      rw [hcell_get_hole o]
    hole_verts := fun o => by
      change (cells'[(H.hole o).1]'(by simp [cells'])).verts =
        (cells'[(H.hole o).1]'(by simp [cells'])).ports
      rw [hcell_get_hole o]
    hole_edges := fun o => by
      change (cells'[(H.hole o).1]'(by simp [cells'])).edges = []
      rw [hcell_get_hole o] }

end PlanarHost

/-! ## 4. `PlanarGiven` and `planarData_of_given_fields` -/

/-- All given objects and verified facts for assembling a planar `BandSphereData`
(`lemma107PlanarD`, `BandKind.planar`). -/
structure PlanarGiven {p n : ℕ} {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (c : ℕ) (r : ℕ)
    (blk : Fin (BandKind.planar.blocks * r) → Fin K) (L Gd : List Path)
    (gpairs : List (ℕ × ℕ)) (nG : Fin BandKind.planar.openings → ℕ)
    (gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K) where
  Z : Finset ℕ
  Z_card : Z.card ≤ lemma107PlanarD p
  Z_nonsociety : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites
  g : ℕ
  g_lt : g + 3 * n + 3 < s
  crop_lt : c < g
  g_le : g + 3 * n + 3 ≤ c + lemma107PlanarD p * n
  Vout : Set ℕ
  Eout : Set ℕ
  Vout_sub : ∀ v ∈ Vout, v < S.graph.n ∧ v ∉ Z
  Eout_sub : ∀ e ∈ Eout, ∃ h : e < S.graph.m,
    (S.graph.edge ⟨e, h⟩).1 ∈ Vout ∧ (S.graph.edge ⟨e, h⟩).2 ∈ Vout
  sph : Fin BandKind.planar.openings → BandSphere S.graph n
  contact : ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ Z →
    (S.graph.edge ⟨e, h⟩).2 ∉ Z → e ∉ Eout →
    ((S.graph.edge ⟨e, h⟩).1 ∈ Vout → ∃ o, (S.graph.edge ⟨e, h⟩).1 ∈ (sph o).ports) ∧
    ((S.graph.edge ⟨e, h⟩).2 ∈ Vout → ∃ o, (S.graph.edge ⟨e, h⟩).2 ∈ (sph o).ports)
  ports_Vout : ∀ o, ∀ v ∈ (sph o).ports, v ∈ Vout
  sph_Z : ∀ o, (∀ v, (sph o).M.IsNode v → v ∉ Z) ∧ ∀ c ∈ (sph o).cells, ∀ v ∈ c.verts, v ∉ Z
  cells_Eout : ∀ o, ∀ c ∈ (sph o).cells, ∀ e ∈ c.edges, e ∉ Eout
  Vout_meet : ∀ o, ∀ v ∈ Vout, ((sph o).M.IsNode v ∨ ∃ c ∈ (sph o).cells, v ∈ c.verts) →
    v ∈ (sph o).ports
  sites_out : ∀ v ∈ S.sites, v ∉ Vout ∧ ∀ o, v ∉ (sph o).insideV (BandSphere.top n)
  top_disj : ∀ o o', o ≠ o' →
    Disjoint ((sph o).insideV (BandSphere.top n)) ((sph o').insideV (BandSphere.top n))
  foreign : ∀ o o', o ≠ o' → ∀ v ∈ (sph o').insideV ⟨3 * n, by wr_omega⟩,
    ¬ (sph o).M.IsNode v ∧ ∀ c ∈ (sph o).cells, v ∉ c.verts
  Dcyc_parts : ∀ o (i : Fin (3 * n + 2)), ∀ v ∈ ((sph o).D i).verts,
    v ∈ (C ⟨g + i.1 + 1, by have := i.2; wr_omega⟩).verts ∨ ∃ Q ∈ L, v ∈ Q.verts
  enclose : ∀ o (i : Fin (3 * n + 2)) (hi : i.1 < 3 * n),
    (∀ v ∈ (sph o).insideV i,
      v ∈ (T.ringInner hR arcChoice hN ⟨g + i.1 + 2, by wr_omega⟩).verts) ∧
    ∀ e ∈ (sph o).insideE i, e ∈ (T.ringInner hR arcChoice hN ⟨g + i.1 + 2, by wr_omega⟩).edges
  enclose_out : (∀ v ∈ Vout, v ∈ (T.ringInner hR arcChoice hN ⟨g + 2, by wr_omega⟩).verts) ∧
    ∀ e ∈ Eout, e ∈ (T.ringInner hR arcChoice hN ⟨g + 2, by wr_omega⟩).edges
  rays : PlanarRaysData (p := p) T hR arcChoice hN P nG gap Z g g_lt sph
  gap_order : ∀ o i,
    CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) ((sph o).D i)).last)
      ((sph o).D i).verts ∨
    CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) ((sph o).D i)).last)
      ((sph o).D i).verts.reverse
  sel : Fin BandKind.planar.families → Fin n → Fin r
  sel_mono : ∀ φ, StrictMono (sel φ)
  rail_avoid : ∀ φ t,
    (∀ v ∈ (letterPath L r φ.1 (sel φ t).1).verts, v ∉ Z ∧ v ∉ Vout ∧
      ∀ o, v ∉ (sph o).insideV (BandSphere.top n) ∧
        ∀ k, v ∉ ((P (gap o k)).subpath 0 (rays.cut o k)).verts) ∧
    ∀ e ∈ (letterPath L r φ.1 (sel φ t).1).edges, e ∉ Eout
  guard_meets : ∀ j (hj : j < gpairs.length), ∀ o i, ∀ v ∈ (Gd.getD j ⟨[], []⟩).verts,
    v ∈ (sph o).insideV i →
    v ∈ Vout ∨ ∃ a ∈ [(gpairs[j]'hj).1, (gpairs[j]'hj).2], ∃ ha : a < K,
      BandKind.planar.InGap r blk o.1 a ∧ ∃ q < (P ⟨a, ha⟩).verts.length,
        (P ⟨a, ha⟩).verts.getD q 0 = v ∧
        ((∀ q' < q, (P ⟨a, ha⟩).verts.getD q' 0 ∉ (sph o).ports) ∨
          v ∈ (sph o).insideV ⟨0, by wr_omega⟩)
  H : PlanarHost S Z Vout Eout sph
  top_order : ∀ o (w : Fin (nG o) → ℕ),
    (∀ k, w k ∈ ((P (gap o k)).subpath (rays.enter o k) (rays.cut o k)).verts ∧
      w k ∈ ((sph o).D (BandSphere.top n)).verts ∧ (sph o).M.IsNode (w k)) →
    (List.ofFn w).Sublist H.host.cells[H.hole o].ports

/-- Construct a planar `BandSphereData` directly from a `PlanarGiven`, keeping every given object
definitionally in its corresponding field. -/
def planarData_of_given {p n : ℕ} {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (c : ℕ) (r : ℕ)
    (blk : Fin (BandKind.planar.blocks * r) → Fin K) (L Gd : List Path)
    (gpairs : List (ℕ × ℕ)) (nG : Fin BandKind.planar.openings → ℕ)
    (gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K)
    (G : PlanarGiven (p := p) (n := n) T hR arcChoice hN P c r blk L Gd gpairs nG gap) :
    BandSphereData lemma107PlanarD p n T hR arcChoice hN P c .planar r blk L Gd gpairs nG gap where
  Z := G.Z
  Z_card := G.Z_card
  Z_nonsociety := G.Z_nonsociety
  g := G.g
  g_lt := G.g_lt
  crop_lt := G.crop_lt
  g_le := G.g_le
  Vout := G.Vout
  Eout := G.Eout
  Vout_sub := G.Vout_sub
  Eout_sub := G.Eout_sub
  sph := G.sph
  contact := G.contact
  ports_Vout := G.ports_Vout
  sph_Z := G.sph_Z
  cells_Eout := G.cells_Eout
  Vout_meet := G.Vout_meet
  sites_out := G.sites_out
  top_disj := G.top_disj
  foreign := G.foreign
  Dcyc_parts := G.Dcyc_parts
  enclose := G.enclose
  enclose_out := G.enclose_out
  cut := G.rays.cut
  join := G.rays.join
  enter := G.rays.enter
  enter_le := G.rays.enter_le
  join_lt_cut := G.rays.join_lt_cut
  cut_opening := G.rays.cut_opening
  contacts := G.rays.contacts
  ray_off := G.rays.ray_off
  enter_out := G.rays.enter_out
  ray_cells := G.rays.ray_cells
  ray_orth := G.rays.ray_orth
  join_last := G.rays.join_last
  gap_order := G.gap_order
  leg_outside := G.rays.leg_outside
  sel := G.sel
  sel_mono := G.sel_mono
  rail_avoid := G.rail_avoid
  guard_meets := G.guard_meets
  host := G.H.host
  hole := G.H.hole
  host_rend := G.H.host_rend
  host_euler := G.H.host_euler
  host_orient := G.H.host_orient
  hole_inj := G.H.hole_inj
  hole_disj := G.H.hole_disj
  host_ordinary := G.H.host_ordinary
  rev := G.H.rev
  hole_ports := G.H.hole_ports
  hole_verts := G.H.hole_verts
  hole_edges := G.H.hole_edges
  top_order := G.top_order

/-- Field summary for `planarData_of_given`: every given object (`Z`, `g`, `Vout`, `Eout`, `cut`,
`join`, `enter`, `sel`, `sph`, `insideV`, `insideE`, `coreV`, `coreE`, `host`, `hole`, `rev`)
appears definitionally in its corresponding field of the returned `BandSphereData`. -/
theorem planarData_of_given_fields {p n : ℕ} {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (c : ℕ) (r : ℕ)
    (blk : Fin (BandKind.planar.blocks * r) → Fin K) (L Gd : List Path)
    (gpairs : List (ℕ × ℕ)) (nG : Fin BandKind.planar.openings → ℕ)
    (gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K)
    (G : PlanarGiven (p := p) (n := n) T hR arcChoice hN P c r blk L Gd gpairs nG gap) :
    let d := planarData_of_given T hR arcChoice hN P c r blk L Gd gpairs nG gap G
    d.Z = G.Z ∧ d.g = G.g ∧ d.Vout = G.Vout ∧ d.Eout = G.Eout ∧
    d.cut = G.rays.cut ∧ d.join = G.rays.join ∧ d.enter = G.rays.enter ∧
    d.sel = G.sel ∧ d.sph = G.sph ∧
    (∀ o i, (d.sph o).insideV i = (G.sph o).insideV i) ∧
    (∀ o i, (d.sph o).insideE i = (G.sph o).insideE i) ∧
    (∀ o, (d.sph o).coreV = (G.sph o).coreV) ∧
    (∀ o, (d.sph o).coreE = (G.sph o).coreE) ∧
    d.host = G.H.host ∧ d.hole = G.H.hole ∧ d.rev = G.H.rev :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

namespace PlanarGiven

/-- Package any `BandSphereData` for `BandKind.planar` as a `PlanarGiven` with identical fields. -/
def ofBandSphereData {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c r : ℕ}
    {blk : Fin (BandKind.planar.blocks * r) → Fin K} {L Gd : List Path}
    {gpairs : List (ℕ × ℕ)} {nG : Fin BandKind.planar.openings → ℕ}
    {gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K}
    (d : BandSphereData lemma107PlanarD p n T hR arcChoice hN P c .planar r blk L Gd gpairs nG gap) :
    PlanarGiven (p := p) (n := n) T hR arcChoice hN P c r blk L Gd gpairs nG gap where
  Z := d.Z
  Z_card := d.Z_card
  Z_nonsociety := d.Z_nonsociety
  g := d.g
  g_lt := d.g_lt
  crop_lt := d.crop_lt
  g_le := d.g_le
  Vout := d.Vout
  Eout := d.Eout
  Vout_sub := d.Vout_sub
  Eout_sub := d.Eout_sub
  sph := d.sph
  contact := d.contact
  ports_Vout := d.ports_Vout
  sph_Z := d.sph_Z
  cells_Eout := d.cells_Eout
  Vout_meet := d.Vout_meet
  sites_out := d.sites_out
  top_disj := d.top_disj
  foreign := d.foreign
  Dcyc_parts := d.Dcyc_parts
  enclose := d.enclose
  enclose_out := d.enclose_out
  rays :=
    { cut := d.cut, join := d.join, enter := d.enter
      enter_le := d.enter_le, join_lt_cut := d.join_lt_cut, cut_opening := d.cut_opening
      contacts := d.contacts, ray_off := d.ray_off, enter_out := d.enter_out
      ray_cells := d.ray_cells, ray_orth := d.ray_orth, join_last := d.join_last
      leg_outside := d.leg_outside }
  gap_order := d.gap_order
  sel := d.sel
  sel_mono := d.sel_mono
  rail_avoid := d.rail_avoid
  guard_meets := d.guard_meets
  H :=
    { host := d.host, hole := d.hole, rev := d.rev
      host_rend := d.host_rend, host_euler := d.host_euler, host_orient := d.host_orient
      hole_inj := d.hole_inj, hole_disj := d.hole_disj, host_ordinary := d.host_ordinary
      hole_ports := d.hole_ports, hole_verts := d.hole_verts, hole_edges := d.hole_edges }
  top_order := d.top_order

/-- Replace `G.sph` and `G.H` in a `PlanarGiven` with spheres `sph'` and host `H'` that have the
same `ports`, `D` (vertex/edge sets and cyclic order up to rotation/reversal), `M.IsNode`, cell
vertex/edge coverage, `insideV`, `insideE`, `coreV`, `coreE`, `topList`, outer-side entry, and
vortex cell terminals. -/
def replaceSphHost {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c r : ℕ}
    {blk : Fin (BandKind.planar.blocks * r) → Fin K} {L Gd : List Path}
    {gpairs : List (ℕ × ℕ)} {nG : Fin BandKind.planar.openings → ℕ}
    {gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K}
    (G : PlanarGiven (p := p) (n := n) T hR arcChoice hN P c r blk L Gd gpairs nG gap)
    (sph' : Fin BandKind.planar.openings → BandSphere S.graph n)
    (H' : PlanarHost S G.Z G.Vout G.Eout sph')
    (hports : ∀ o, (sph' o).ports = (G.sph o).ports)
    (hD_verts : ∀ o i v, v ∈ ((sph' o).D i).verts ↔ v ∈ ((G.sph o).D i).verts)
    (hD_edges : ∀ o i e, e ∈ ((sph' o).D i).edges ↔ e ∈ ((G.sph o).D i).edges)
    (hD_rot : ∀ o i,
      (∃ rot, ((G.sph o).D i).verts.rotate rot = ((sph' o).D i).verts) ∨
      (∃ rot, ((G.sph o).D i).verts.rotate rot = ((sph' o).D i).verts.reverse))
    (hnode : ∀ o v, (sph' o).M.IsNode v ↔ (G.sph o).M.IsNode v)
    (hcellV : ∀ o v, (∃ cl ∈ (sph' o).cells, v ∈ cl.verts) ↔ ∃ cl ∈ (G.sph o).cells, v ∈ cl.verts)
    (hcellE : ∀ o e, (∃ cl ∈ (sph' o).cells, e ∈ cl.edges) ↔ ∃ cl ∈ (G.sph o).cells, e ∈ cl.edges)
    (hinsideV : ∀ o i, (sph' o).insideV i = (G.sph o).insideV i)
    (hinsideE : ∀ o i, (sph' o).insideE i = (G.sph o).insideE i)
    (hout : ∀ o v,
      (∃ z, (G.sph o).M.lab z = some v ∧ (G.sph o).M.SameFaceSide ((G.sph o).Γ (BandSphere.top n)) z (G.sph o).fOut) →
      ∃ z, (sph' o).M.lab z = some v ∧ (sph' o).M.SameFaceSide ((sph' o).Γ (BandSphere.top n)) z (sph' o).fOut)
    (htop_order : ∀ o (w : Fin (nG o) → ℕ),
      (∀ k, w k ∈ ((P (gap o k)).subpath (G.rays.enter o k) (G.rays.cut o k)).verts ∧
        w k ∈ ((sph' o).D (BandSphere.top n)).verts ∧ (sph' o).M.IsNode (w k)) →
      (List.ofFn w).Sublist H'.host.cells[H'.hole o].ports) :
    PlanarGiven (p := p) (n := n) T hR arcChoice hN P c r blk L Gd gpairs nG gap where
  Z := G.Z
  Z_card := G.Z_card
  Z_nonsociety := G.Z_nonsociety
  g := G.g
  g_lt := G.g_lt
  crop_lt := G.crop_lt
  g_le := G.g_le
  Vout := G.Vout
  Eout := G.Eout
  Vout_sub := G.Vout_sub
  Eout_sub := G.Eout_sub
  sph := sph'
  contact e h h1 h2 he := by
    obtain ⟨c1, c2⟩ := G.contact e h h1 h2 he
    exact ⟨fun hv => let ⟨o, ho⟩ := c1 hv; ⟨o, (hports o).symm ▸ ho⟩,
           fun hv => let ⟨o, ho⟩ := c2 hv; ⟨o, (hports o).symm ▸ ho⟩⟩
  ports_Vout o v hv := G.ports_Vout o v (hports o ▸ hv)
  sph_Z o :=
    ⟨fun v hv => (G.sph_Z o).1 v ((hnode o v).mp hv),
     fun cl hcl v hv =>
       let ⟨cl₀, hcl₀, hv₀⟩ := (hcellV o v).mp ⟨cl, hcl, hv⟩
       (G.sph_Z o).2 cl₀ hcl₀ v hv₀⟩
  cells_Eout o cl hcl e he :=
    let ⟨cl₀, hcl₀, he₀⟩ := (hcellE o e).mp ⟨cl, hcl, he⟩
    G.cells_Eout o cl₀ hcl₀ e he₀
  Vout_meet o v hv hm := by
    rw [hports o]
    refine G.Vout_meet o v hv ?_
    rcases hm with hn | hc
    · exact Or.inl ((hnode o v).mp hn)
    · exact Or.inr ((hcellV o v).mp hc)
  sites_out v hv :=
    ⟨(G.sites_out v hv).1, fun o => (hinsideV o (BandSphere.top n)).symm ▸ (G.sites_out v hv).2 o⟩
  top_disj o o' hne := by
    rw [hinsideV o, hinsideV o']; exact G.top_disj o o' hne
  foreign o o' hne v hv := by
    rw [hinsideV o'] at hv
    obtain ⟨hn, hc⟩ := G.foreign o o' hne v hv
    exact ⟨fun h => hn ((hnode o v).mp h), fun cl hcl hvc =>
      let ⟨cl₀, hcl₀, hv₀⟩ := (hcellV o v).mp ⟨cl, hcl, hvc⟩
      hc cl₀ hcl₀ hv₀⟩
  Dcyc_parts o i v hv := G.Dcyc_parts o i v ((hD_verts o i v).mp hv)
  enclose o i hi := by rw [hinsideV o i, hinsideE o i]; exact G.enclose o i hi
  enclose_out := G.enclose_out
  rays := G.rays.transportSph hports hD_verts hD_edges hnode (fun o => hinsideV o (BandSphere.top n))
    (fun o e ⟨k, hk⟩ => by
      obtain ⟨cl, hcl, he⟩ := (hcellE o e).mpr ⟨_, List.getElem_mem k.2, hk⟩
      obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hcl
      exact ⟨⟨k', hk'⟩, he⟩)
    hout
  gap_order o i := by
    have hfcp : ∀ k : Fin (nG o),
        (firstContactPrefix (P (gap o k)) ((sph' o).D i)).last =
        (firstContactPrefix (P (gap o k)) ((G.sph o).D i)).last := fun k => by
      have hpred : (fun v => decide (v ∈ ((sph' o).D i).verts)) = (fun v => decide (v ∈ ((G.sph o).D i).verts)) := by
        funext v; simp only [hD_verts o i v]
      simp only [firstContactPrefix, Path.last, hpred]
    have hlist : (List.ofFn fun k => (firstContactPrefix (P (gap o k)) ((sph' o).D i)).last) =
        (List.ofFn fun k => (firstContactPrefix (P (gap o k)) ((G.sph o).D i)).last) := by
      congr 1; funext k; exact hfcp k
    rw [hlist]
    have hrot_cs : ∀ {A B C : List ℕ} {rot : ℕ}, B.rotate rot = C → CyclicSublist A B → CyclicSublist A C := by
      intro A B C rot hBC ⟨r', hr'⟩
      by_cases hlen : B.length = 0
      · have hB0 : B = [] := List.eq_nil_of_length_eq_zero hlen
        subst hB0; refine ⟨0, ?_⟩; simpa [← hBC] using hr'
      · refine ⟨(r' + B.length - rot % B.length) % B.length, ?_⟩
        rw [← hBC, List.rotate_rotate]
        have h1 := Nat.mod_lt rot (Nat.pos_of_ne_zero hlen)
        have hmod : (rot + (r' + B.length - rot % B.length) % B.length) % B.length = r' % B.length := by
          have h2 : rot % B.length + (r' + B.length - rot % B.length) = r' + B.length := by wr_omega
          rw [Nat.add_mod_mod, ← Nat.mod_add_mod, h2, Nat.add_mod_right]
        rw [← List.rotate_mod, hmod, List.rotate_mod]; exact hr'
    have hrev_rot : ∀ {B C : List ℕ} {rot : ℕ}, B.rotate rot = C → ∃ r', B.reverse.rotate r' = C.reverse := by
      intro B C rot hBC
      refine ⟨B.length - rot % B.length, ?_⟩
      rw [← hBC, List.reverse_rotate]
    rcases hD_rot o i with ⟨rot, hr⟩ | ⟨rot, hr⟩
    · rcases G.gap_order o i with h1 | h2
      · exact Or.inl (hrot_cs hr h1)
      · obtain ⟨r', hr'⟩ := hrev_rot hr
        exact Or.inr (hrot_cs hr' h2)
    · rcases G.gap_order o i with h1 | h2
      · exact Or.inr (hrot_cs hr h1)
      · obtain ⟨r', hr'⟩ := hrev_rot hr
        rw [List.reverse_reverse] at hr'
        exact Or.inl (hrot_cs hr' h2)
  sel := G.sel
  sel_mono := G.sel_mono
  rail_avoid φ t := by
    obtain ⟨h1, h2⟩ := G.rail_avoid φ t
    exact ⟨fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.1, fun o =>
      ⟨(hinsideV o (BandSphere.top n)).symm ▸ ((h1 v hv).2.2 o).1, ((h1 v hv).2.2 o).2⟩⟩, h2⟩
  guard_meets j hj o i v hv hin := by
    rw [hinsideV o i] at hin
    rcases G.guard_meets j hj o i v hv hin with hV | ⟨a, ha, hlt, hgap, q, hq, hqv, hrest⟩
    · exact Or.inl hV
    · refine Or.inr ⟨a, ha, hlt, hgap, q, hq, hqv, ?_⟩
      rcases hrest with h1 | h2
      · exact Or.inl fun q' hq' => (hports o).symm ▸ h1 q' hq'
      · exact Or.inr (hinsideV o ⟨0, by wr_omega⟩ ▸ h2)
  H := H'
  top_order := htop_order

end PlanarGiven

end

end MinorDecomp
