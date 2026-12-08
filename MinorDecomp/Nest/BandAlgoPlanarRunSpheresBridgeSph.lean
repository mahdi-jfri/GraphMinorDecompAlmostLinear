/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresFacts
import MinorDecomp.Nest.BandAlgoPlanarRunSpheresPost
import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSphFacts
import MinorDecomp.Nest.BandAlgoPlanarCertHost
import MinorDecomp.Nest.BandAlgoPlanarCertCycles
import MinorDecomp.Nest.BandAlgoPlanarCertBand
import MinorDecomp.Nest.BandAlgoGluePlanar2
import MinorDecomp.Nest.BandAlgoPlanarRunRefBandFacts
import MinorDecomp.Nest.BandAlgoLetterCrossRunHostFactsAux
import MinorDecomp.Nest.BandAlgoLetterKindLemmas
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Subperm
import MinorDecomp.Wram.FastArithHook

/-!
# The Sphere and Host Facts of Stage (e) (`BandAlgoPlanarRunSpheresBridgeSph`)

Here we prove the facts 2, 3 and 6 of `BandAlgoPlanarRunSpheresFacts`: the facts of the two
sphere peels (`lpRunSpheresSphFact_holds`), of the host peel (`lpRunSpheresHostFact_holds`), and
of the chord tables of the two spheres (`lpRunSpheresChordFact_holds`).

The facts about maps and faces come from three certificates of the planar picture.

1. The band certificate `planarRefBandDet_cert` says that the map of the refined band is
   isomorphic to a valid sphere. It also writes the two opening faces and the faces of the cells
   as images of flags under that isomorphism, so they are flags.
2. The cycles certificate `planarCyclesDet_cert` says that each trace is a cycle of that map.
3. The host certificate `planarSpheresHostDet_cert` gives two band spheres whose maps, faces,
   cells and level cycles are those of the peeled spheres. A band sphere is a valid sphere, its
   level cycles are cycles of the graph, and each edge of a level cycle lies in one of its cells.

The rest are size bounds. The slot size `S` of stage (e) (`lpRunSpheresCapOf`) holds four times
the flags of the refined band, fourteen words per cell, the flat lists of the cells and of the
traces, and the two lists of each opening. A peel keeps at most the flags and the cells of the
refined band. A level cycle has distinct vertices, and each of them lies in a kept cell, so the
cycle is at most as long as the flat list of the vertices of the cells.

The chord tables need no certificate: the strengthened chord facts of stage (c)
(`LpSurfChordOk`) are what `lpPeelSphereDet_chord_lookup` asks for.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet planarCyclesDet

/-! ## 1. Lists -/

/-- An entry of a list of lists is at most as long as the flat list. -/
private theorem getD_length_le_flatten (Γs : List (List ℕ)) (i : ℕ) :
    (Γs.getD i []).length ≤ Γs.flatten.length := by
  induction Γs generalizing i with
  | nil => simp
  | cons γ Γs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ, List.flatten_cons, List.length_append]
      have := ih i
      wr_omega

/-- The values of a list of flags are below the number of flags. -/
private theorem lt_of_map_val {F : ℕ} {Γ : List (Fin F)} {l : List ℕ}
    (h : Γ.map Fin.val = l) : ∀ z ∈ l, z < F := by
  intro z hz
  rw [← h] at hz
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hz
  exact c.2

/-- If each entry of a list of lists is below `F`, then so is each element of the flat list. -/
private theorem flatten_lt {Γs : List (List ℕ)} {F : ℕ}
    (h : ∀ i < Γs.length, ∀ z ∈ Γs.getD i [], z < F) : ∀ z ∈ Γs.flatten, z < F := by
  intro z hz
  obtain ⟨l, hl, hzl⟩ := List.mem_flatten.mp hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  exact h i hi z (by rwa [List.getD_eq_getElem _ _ hi])

/-- The words of a list of cells: four words for each cell (three lengths and the face), then
the terminals, the vertices and the edges. -/
private theorem flatMap_encode_length (cs : List Cell) :
    (cs.flatMap Cell.encode).length = 4 * cs.length + (cs.map Cell.ports).flatten.length +
      (cs.map Cell.verts).flatten.length + (cs.map Cell.edges).flatten.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, Cell.encode, encList,
      List.length_cons, List.map_cons, List.flatten_cons, List.length_nil]
    wr_omega

/-- A cycle given by its list of flags stays a cycle when the map is replaced by an equal map
and the flags by their numbers. -/
private theorem isCycle_of_eq {M₁ M₂ : NodeMap} (h : M₁ = M₂) {Γ : List (Fin M₁.F)}
    {l : List ℕ} (hl : Γ.map Fin.val = l) (hΓ : M₁.toMap.IsCycle Γ) :
    M₂.toMap.IsCycle (lcFlagsFin M₂ l) := by
  subst h hl
  rw [lcFlagsFin_map_val]
  exact hΓ

/-! ## 2. The refined band -/

/-- The slot size `lpRunSpheresCapOf` of stage (e), written for any outputs of stages (b), (c),
(d). -/
private def lpRunBridgeCap (n : ℕ) (rc2 : PlanarRectDet) (rb : PlanarRefBandDet)
    (cyc : PlanarCyclesDet) : ℕ :=
  4 * rb.M_ref.F + 14 * rb.surfCells.length + (rb.surfCells.map Cell.ports).flatten.length +
    (rb.surfCells.map Cell.verts).flatten.length + (rb.surfCells.map Cell.edges).flatten.length +
    3 * (cyc.Γ1.flatten.length + cyc.Γ2.flatten.length) + rc2.inR.length + rc2.inL.length +
    rb.inG1.length + rb.inG2.length + 3 * n + 30

/-- The two face lists of the refined band have one entry for each cell. -/
private theorem face_lengths (cr : PlanarCropDet) (rc2 : PlanarRectDet) :
    (planarRefBandDet cr rc2).surfFaceAs.length = (planarRefBandDet cr rc2).surfCells.length ∧
    (planarRefBandDet cr rc2).surfFaceBs.length = (planarRefBandDet cr rc2).surfCells.length := by
  obtain ⟨_, hFA, hFB, _, _, hFR, hFBR, _, _, _, _, _, _, _, _, _, hsc, hsfa, hsfb, _⟩ :=
    lpRunRefBand_det_fields cr rc2
  constructor
  · rw [hsfa, hsc, hFA, hFR]
    simp [lcRefineFaceAs]
  · rw [hsfb, hsc, hFB, hFBR]
    simp [lcRefineFaceBs]

variable {I : Lemma107PlanarInput} {st : PlanarStripOut} {cc : PlanarCropCert I}
  {rc2 : PlanarRectDet} {rb : PlanarRefBandDet}

/-- The facts of the refined band that its certificate gives: its map is a valid sphere, and the
two opening faces and the faces of the cells are flags. Each of them is the image of a flag
under the isomorphism `bc.φ_ref`. -/
private theorem rb_facts (bc : PlanarBandCertAt I st cc rc2 rb)
    (hfaL : rb.surfFaceAs.length = rb.surfCells.length)
    (hfbL : rb.surfFaceBs.length = rb.surfCells.length) :
    rb.M_ref.IsValid ∧ rb.M_ref.eulerChar = 2 ∧ rb.f_open1 < rb.M_ref.F ∧
      rb.f_open2 < rb.M_ref.F ∧ (∀ u ∈ rb.surfFaceAs, u < rb.M_ref.F) ∧
      ∀ u ∈ rb.surfFaceBs, u < rb.M_ref.F := by
  have hk : ∀ k < rb.surfCells.length, k < bc.rb.surfCells.length := fun k hk => by
    rw [← bc.hsurfCells_len]; exact hk
  refine ⟨bc.φ_ref.isValid_of bc.peel0.hM, bc.φ_ref.eulerChar_eq.trans bc.peel0.hχ, ?_, ?_, ?_,
    ?_⟩
  · rw [← bc.hfopen1]; exact (bc.φ_ref.e _).2
  · rw [← bc.hfopen2]; exact (bc.φ_ref.e _).2
  · intro u hu
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hu
    have h := bc.hsurfFaceAs ⟨k, hk k (by wr_omega)⟩
    rw [List.getD_eq_getElem _ _ hk'] at h
    rw [h]; exact (bc.φ_ref.e _).2
  · intro u hu
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hu
    have h := bc.hsurfFaceBs ⟨k, hk k (by wr_omega)⟩
    rw [List.getD_eq_getElem _ _ hk'] at h
    rw [h]; exact (bc.φ_ref.e _).2

/-! ## 3. A sphere peel -/

/-- The peeled map has at most the flags of the refined band. -/
private theorem peel_F_le (x : LpRunSphPeelIn) : x.sp.M.F ≤ x.rb.M_ref.F := by
  have h : x.sp.M =
      (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γo) ⟨x.rb.outer_ref, x.hout⟩).1 :=
    (lpPeelSphereDet_fields x.G x.n x.rb x.hout x.fOpenRef x.ports x.Ds x.Γs x.Γo x.chTab).1
  rw [h]
  exact lcRunHost_peelDet_F_le

/-- The peeled sphere keeps some of the cells of the refined band, each with one face. -/
private theorem peel_cells (x : LpRunSphPeelIn) :
    x.sp.faceAs.length = x.sp.cells.length ∧ x.sp.cells.length ≤ x.rb.surfCells.length ∧
      (x.sp.cells.map Cell.verts).flatten.length ≤
        (x.rb.surfCells.map Cell.verts).flatten.length ∧
      (x.sp.cells.map Cell.edges).flatten.length ≤
        (x.rb.surfCells.map Cell.edges).flatten.length := by
  obtain ⟨-, -, -, hc, hfa, -, -, -⟩ :=
    lpPeelSphereDet_fields x.G x.n x.rb x.hout x.fOpenRef x.ports x.Ds x.Γs x.Γo x.chTab
  unfold LpRunSphPeelIn.sp
  rw [hfa, hc]
  have hv := lpSphereRecsPref_flat_le x.rb.surfCells x.rb.surfFaceAs x.rb.surfFaceBs
    (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γo) ⟨x.rb.outer_ref, x.hout⟩).2.1
    (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γo) ⟨x.rb.outer_ref, x.hout⟩).2.2.1 x.chTab
    Cell.verts (fun _ _ h => (lpSphereCellRec_lists h).2.1) x.rb.surfCells.length le_rfl
  have he := lpSphereRecsPref_flat_le x.rb.surfCells x.rb.surfFaceAs x.rb.surfFaceBs
    (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γo) ⟨x.rb.outer_ref, x.hout⟩).2.1
    (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γo) ⟨x.rb.outer_ref, x.hout⟩).2.2.1 x.chTab
    Cell.edges (fun _ _ h => (lpSphereCellRec_lists h).2.2.1) x.rb.surfCells.length le_rfl
  have htv : (x.rb.surfCells.map Cell.verts).take x.rb.surfCells.length =
      x.rb.surfCells.map Cell.verts := List.take_of_length_le (by simp)
  have hte : (x.rb.surfCells.map Cell.edges).take x.rb.surfCells.length =
      x.rb.surfCells.map Cell.edges := List.take_of_length_le (by simp)
  rw [htv] at hv
  rw [hte] at he
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.length_map]
    exact lpSphereRecsPref_length_le _ _ _ _ _ _ _
  · rw [List.map_map]
    exact hv
  · rw [List.map_map]
    exact he

/-- A level cycle of a band sphere is at most as long as the flat list of the vertices of its
cells. Its vertices are distinct, and each of them is an end of an edge of the cycle, which lies
in a cell together with its ends. -/
private theorem bandSphere_D_le {G : Graph} {n : ℕ} (B : BandSphere G n) (i : Fin (3 * n + 2)) :
    (B.D i).verts.length ≤ (B.cells.map Cell.verts).flatten.length := by
  obtain ⟨_, hEV, hnd, _, _, hjoin⟩ := B.D_cyc i
  refine (List.Nodup.subperm hnd fun v hv => ?_).length_le
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hj' : j < (B.D i).edges.length := by wr_omega
  obtain ⟨_, hJ⟩ := hjoin ⟨j, hj'⟩
  obtain ⟨k, hk⟩ := B.D_cov i _ (List.getElem_mem hj')
  obtain ⟨_, h1, h2⟩ := B.cell_edges _ (List.getElem_mem k.2) _ hk
  refine List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem k.2), ?_⟩
  rw [List.getD_eq_getElem _ _ hj] at hJ
  rcases hJ with ⟨he, -⟩ | ⟨-, he⟩
  · rw [← he]; exact h1
  · rw [← he]; exact h2

/-- The facts of a sphere peel from the facts of the refined band and of the traces, and a bound
on the slot size. -/
private theorem peel_ok {G : Graph} {n : ℕ} {rb : PlanarRefBandDet}
    (hout : rb.outer_ref < rb.M_ref.F) {f : ℕ} {ports : List ℕ} {Ds : List Cycle}
    {Γs : List (List ℕ)} {Γo chTab : List ℕ} {S : ℕ} (hM : rb.M_ref.IsValid)
    (hχ : rb.M_ref.eulerChar = 2) (hC : rb.M_ref.toMap.IsCycle (lcFlagsFin rb.M_ref Γo))
    (hGo : ∀ z ∈ Γo, z < rb.M_ref.F) (hfo : f < rb.M_ref.F) (htop : 3 * n + 1 < Γs.length)
    (hGs : ∀ z ∈ Γs.flatten, z < rb.M_ref.F)
    (hfaL : rb.surfFaceAs.length = rb.surfCells.length)
    (hfbL : rb.surfFaceBs.length = rb.surfCells.length)
    (hfaF : ∀ u ∈ rb.surfFaceAs, u < rb.M_ref.F) (hfbF : ∀ u ∈ rb.surfFaceBs, u < rb.M_ref.F)
    (hch : LpSurfChordOk rb chTab)
    (hS : 4 * rb.M_ref.F + 14 * rb.surfCells.length +
      (rb.surfCells.map Cell.ports).flatten.length +
      (rb.surfCells.map Cell.verts).flatten.length +
      (rb.surfCells.map Cell.edges).flatten.length + 3 * Γs.flatten.length + Γo.length + 30 ≤
        S) :
    LpRunSphPeelIn.Ok ⟨G, n, rb, hout, f, ports, Ds, Γs, Γo, chTab, S⟩ := by
  have hT := getD_length_le_flatten Γs (3 * n + 1)
  exact ⟨hM, hχ, hC, hGo, hfo, htop, hGs, hfaL, hfbL, hch.hlen.ge, hfaF, hfbF, hch.hslice,
    (by wr_omega : 19 ≤ S), (by wr_omega : Γo.length ≤ S), (by wr_omega : 2 * rb.M_ref.F ≤ S),
    (by wr_omega : 10 * rb.surfCells.length + 10 ≤ S),
    (by wr_omega : (rb.surfCells.map Cell.ports).flatten.length ≤ S),
    (by wr_omega : (rb.surfCells.map Cell.verts).flatten.length ≤ S),
    (by wr_omega : (rb.surfCells.map Cell.edges).flatten.length ≤ S),
    (by wr_omega : Γs.flatten.length ≤ S), (by wr_omega : (Γs.getD (3 * n + 1) []).length ≤ S)⟩

/-- The facts of the build of one opening sphere. The peeled sphere matches a band sphere `B`:
the same map, opening face, cells, faces of the cells, level cycles and traces. -/
private theorem sphIn_ok (x : LpRunSphIn) (B : BandSphere x.pl.G x.pl.n) (hpl : x.pl.Ok)
    (hports : x.pl.ports = bandOpeningDet x.cStart x.cEnd x.inSide x.inGap)
    (hΓo : x.pl.Γo = x.Γos.getD (3 * x.pl.n + 1) [])
    (hΓs : x.pl.Γs.length = 3 * x.pl.n + 2) (hTo : 3 * x.pl.n + 1 < x.Γos.length)
    (hBM : B.M = x.pl.sp.M) (hBfo : B.fOpen.1 = x.pl.sp.fOpen) (hBc : B.cells = x.pl.sp.cells)
    (hBfa : ∀ k : Fin B.cells.length, (B.refs k).faceA.1 = x.pl.sp.faceAs.getD k.1 0)
    (hBDΓ : ∀ i : Fin (3 * x.pl.n + 2), B.D i = x.pl.sp.D.getD i.1 ⟨[], []⟩ ∧
      (B.Γ i).map Fin.val = x.pl.sp.Γ.getD i.1 [])
    (hDl : x.pl.sp.D.length = 3 * x.pl.n + 2) (hΓl : x.pl.sp.Γ.length = 3 * x.pl.n + 2)
    (hS4 : 1 + 4 * x.pl.rb.M_ref.F ≤ x.pl.S)
    (hSO : 2 + x.inSide.length + x.inGap.length ≤ x.pl.S) (hSL : 3 * x.pl.n + 3 ≤ x.pl.S) :
    x.Ok := by
  have hF := peel_F_le x.pl
  obtain ⟨hfaL, hnc, hV, hE⟩ := peel_cells x.pl
  have hΓf : x.pl.sp.Γ.flatten.length = x.pl.Γs.flatten.length :=
    lpRunSph_Γ_flatten_length _ _ _ _ _ _ _ _
  have hSF := hpl.hSF
  have hSG := hpl.hSG
  have hSV := hpl.hSV
  have hSc := hpl.hSc
  have hFeq : B.M.F = x.pl.sp.M.F := congrArg (fun M : NodeMap => M.F) hBM
  have hval : x.pl.sp.M.IsValid := hBM ▸ B.valid
  have hfo : x.pl.sp.fOpen < x.pl.sp.M.F := by
    rw [← hBfo]
    exact B.fOpen.2.trans_eq hFeq
  have hfaF : ∀ u ∈ x.pl.sp.faceAs, u < x.pl.sp.M.F := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hk' : k < B.cells.length := by rw [hBc]; wr_omega
    have h := hBfa ⟨k, hk'⟩
    rw [List.getD_eq_getElem _ _ hk] at h
    rw [← h]
    exact (B.refs ⟨k, hk'⟩).faceA.2.trans_eq hFeq
  have hlv : ∀ j < 3 * x.pl.n + 2, x.lv.Ok j := by
    intro j hj
    have hBj := hBDΓ ⟨j, hj⟩
    have hG : ∀ y ∈ x.pl.sp.Γ.getD j [], y < x.pl.sp.M.F := fun y hy =>
      (lt_of_map_val hBj.2 y hy).trans_eq hFeq
    have hD : (x.pl.sp.D.getD j ⟨[], []⟩).edges.length =
        (x.pl.sp.D.getD j ⟨[], []⟩).verts.length := by
      rw [← hBj.1]
      exact (B.D_cyc _).2.1
    have hDle : (x.pl.sp.D.getD j ⟨[], []⟩).verts.length ≤
        (x.pl.rb.surfCells.map Cell.verts).flatten.length := by
      rw [← hBj.1]
      exact (bandSphere_D_le B _).trans (by rw [hBc]; exact hV)
    have hGj := getD_length_le_flatten x.pl.sp.Γ j
    exact ⟨hval, hfo, (by wr_omega : j < x.pl.sp.Γ.length), (by wr_omega : j < x.pl.sp.D.length), hG,
      hD, hfaL, hfaF, (by wr_omega : 2 * x.pl.sp.M.F ≤ x.pl.S),
      (by wr_omega : (x.pl.sp.Γ.getD j []).length ≤ x.pl.S), hDle.trans hSV, hV.trans hSV,
      hE.trans hpl.hSE, (by wr_omega : x.pl.sp.cells.length + 1 ≤ x.pl.S)⟩
  exact ⟨hpl, hports, hΓo, hlv, hfo, hval.1, hΓs, hTo, (by wr_omega : 1 + 4 * x.pl.sp.M.F ≤ x.pl.S),
    hSO, hSL⟩

/-! ## 4. The two sphere peels -/

/-- **The sphere of opening `0`.** It is peeled from the refined band along the top trace of
opening `1`. -/
private theorem sph0_ok (z : LpRunSphStIn) {cc : PlanarCropCert z.I}
    {bc : PlanarBandCertAt z.I z.st cc z.rc2 z.rb}
    (cycc : PlanarCyclesCertAt z.I z.st cc z.rc2 z.rb bc z.cyc)
    (shc : PlanarSpheresHostCertAt z.I z.st cc z.rc2 z.rb bc
      (planarSpheresHostDet z.I z.rc2 z.rb z.cyc))
    (hfaL : z.rb.surfFaceAs.length = z.rb.surfCells.length)
    (hfbL : z.rb.surfFaceBs.length = z.rb.surfCells.length) (hch : LpSurfChordOk z.rb z.surfCh)
    (hS : lpRunBridgeCap z.I.n z.rc2 z.rb z.cyc ≤ z.S) : (z.sph 0).Ok := by
  obtain ⟨hM, hχ, hfo, -, hfaF, hfbF⟩ := rb_facts bc hfaL hfbL
  have hn : 3 * z.I.n + 1 < 3 * z.I.n + 2 := by wr_omega
  have hl1 := cycc.hΓ1_len
  have hl2 := cycc.hΓ2_len
  have hΓ : ∀ i < z.cyc.Γ1.length, ∀ y ∈ z.cyc.Γ1.getD i [], y < z.rb.M_ref.F := fun i hi =>
    lt_of_map_val (cycc.hΓ1_spec ⟨i, by wr_omega⟩).1
  have hT := cycc.hΓ2_spec ⟨3 * z.I.n + 1, hn⟩
  have hg := getD_length_le_flatten z.cyc.Γ2 (3 * z.I.n + 1)
  unfold lpRunBridgeCap at hS
  have hSp : 4 * z.rb.M_ref.F + 14 * z.rb.surfCells.length +
      (z.rb.surfCells.map Cell.ports).flatten.length +
      (z.rb.surfCells.map Cell.verts).flatten.length +
      (z.rb.surfCells.map Cell.edges).flatten.length + 3 * z.cyc.Γ1.flatten.length +
      (z.cyc.Γ2.getD (3 * z.I.n + 1) []).length + 30 ≤ z.S := by wr_omega
  have hpl : LpRunSphPeelIn.Ok ⟨z.I.S.graph, z.I.n, z.rb, z.hout, z.rb.f_open1,
      bandOpeningDet z.rc2.xR z.rc2.yR z.rc2.inR z.rb.inG1, z.cyc.D1, z.cyc.Γ1,
      z.cyc.Γ2.getD (3 * z.I.n + 1) [], z.surfCh, z.S⟩ :=
    peel_ok z.hout hM hχ hT.2.1 (lt_of_map_val hT.1) hfo (by wr_omega) (flatten_lt hΓ) hfaL hfbL
      hfaF hfbF hch hSp
  have h0 := lpRunHost_sph0 z.I z.rc2 z.rb z.cyc
  have hBM := shc.hsph0_M
  have hBfo := shc.hsph0_fOpen
  have hBc := shc.hsph0_cells
  have hBr := shc.hsph0_refs
  have hBDΓ := shc.hsph0_DΓ
  have hDl := shc.hsph0_D_len
  have hΓl := shc.hsph0_Γ_len
  rw [h0] at hBM hBfo hBc hBr hBDΓ hDl hΓl
  rw [LpRunSphStIn.sph, ite_eq_left rfl]
  exact sphIn_ok _ _ hpl rfl rfl hl1 (by wr_omega : 3 * z.I.n + 1 < z.cyc.Γ2.length) hBM hBfo hBc
    (fun k => (hBr k).1) hBDΓ hDl hΓl (by wr_omega : 1 + 4 * z.rb.M_ref.F ≤ z.S)
    (by wr_omega : 2 + z.rc2.inR.length + z.rb.inG1.length ≤ z.S) (by wr_omega : 3 * z.I.n + 3 ≤ z.S)

/-- **The sphere of opening `1`.** It is peeled from the refined band along the top trace of
opening `0`. -/
private theorem sph1_ok (z : LpRunSphStIn) {cc : PlanarCropCert z.I}
    {bc : PlanarBandCertAt z.I z.st cc z.rc2 z.rb}
    (cycc : PlanarCyclesCertAt z.I z.st cc z.rc2 z.rb bc z.cyc)
    (shc : PlanarSpheresHostCertAt z.I z.st cc z.rc2 z.rb bc
      (planarSpheresHostDet z.I z.rc2 z.rb z.cyc))
    (hfaL : z.rb.surfFaceAs.length = z.rb.surfCells.length)
    (hfbL : z.rb.surfFaceBs.length = z.rb.surfCells.length) (hch : LpSurfChordOk z.rb z.surfCh)
    (hS : lpRunBridgeCap z.I.n z.rc2 z.rb z.cyc ≤ z.S) : (z.sph 1).Ok := by
  obtain ⟨hM, hχ, -, hfo, hfaF, hfbF⟩ := rb_facts bc hfaL hfbL
  have hn : 3 * z.I.n + 1 < 3 * z.I.n + 2 := by wr_omega
  have hl1 := cycc.hΓ1_len
  have hl2 := cycc.hΓ2_len
  have hΓ : ∀ i < z.cyc.Γ2.length, ∀ y ∈ z.cyc.Γ2.getD i [], y < z.rb.M_ref.F := fun i hi =>
    lt_of_map_val (cycc.hΓ2_spec ⟨i, by wr_omega⟩).1
  have hT := cycc.hΓ1_spec ⟨3 * z.I.n + 1, hn⟩
  have hg := getD_length_le_flatten z.cyc.Γ1 (3 * z.I.n + 1)
  unfold lpRunBridgeCap at hS
  have hSp : 4 * z.rb.M_ref.F + 14 * z.rb.surfCells.length +
      (z.rb.surfCells.map Cell.ports).flatten.length +
      (z.rb.surfCells.map Cell.verts).flatten.length +
      (z.rb.surfCells.map Cell.edges).flatten.length + 3 * z.cyc.Γ2.flatten.length +
      (z.cyc.Γ1.getD (3 * z.I.n + 1) []).length + 30 ≤ z.S := by wr_omega
  have hpl : LpRunSphPeelIn.Ok ⟨z.I.S.graph, z.I.n, z.rb, z.hout, z.rb.f_open2,
      bandOpeningDet z.rc2.y1 z.rc2.x1 z.rc2.inL z.rb.inG2, z.cyc.D2, z.cyc.Γ2,
      z.cyc.Γ1.getD (3 * z.I.n + 1) [], z.surfCh, z.S⟩ :=
    peel_ok z.hout hM hχ hT.2.1 (lt_of_map_val hT.1) hfo (by wr_omega) (flatten_lt hΓ) hfaL hfbL
      hfaF hfbF hch hSp
  have h1 := lpRunHost_sph1 z.I z.rc2 z.rb z.cyc
  have hBM := shc.hsph1_M
  have hBfo := shc.hsph1_fOpen
  have hBc := shc.hsph1_cells
  have hBr := shc.hsph1_refs
  have hBDΓ := shc.hsph1_DΓ
  have hDl := shc.hsph1_D_len
  have hΓl := shc.hsph1_Γ_len
  rw [h1] at hBM hBfo hBc hBr hBDΓ hDl hΓl
  rw [LpRunSphStIn.sph, ite_eq_right one_ne_zero]
  exact sphIn_ok _ _ hpl rfl rfl hl2 (by wr_omega : 3 * z.I.n + 1 < z.cyc.Γ1.length) hBM hBfo hBc
    (fun k => (hBr k).1) hBDΓ hDl hΓl (by wr_omega : 1 + 4 * z.rb.M_ref.F ≤ z.S)
    (by wr_omega : 2 + z.rc2.inL.length + z.rb.inG2.length ≤ z.S) (by wr_omega : 3 * z.I.n + 3 ≤ z.S)

/-! ## 5. The host peel -/

/-- The host map has at most the flags of the refined band: it is the refined band peeled twice,
or the refined band itself. -/
private theorem host_F_le (I : Lemma107PlanarInput) (rc2 : PlanarRectDet) (rb : PlanarRefBandDet)
    (cyc : PlanarCyclesDet) : (planarSpheresHostDet I rc2 rb cyc).host.map.F ≤ rb.M_ref.F := by
  unfold planarSpheresHostDet
  dsimp only
  split_ifs
  · exact lcRunHost_peelDet_F_le.trans lcRunHost_peelDet_F_le
  · exact le_rfl
  · exact le_rfl

/-- **The host peel.** Its first peel is the peel of the sphere of opening `1`, so the map of the
first peel is the map of a band sphere, and the second trace is a trace of that band sphere. -/
private theorem host_ok (x : LpRunHostIn) {st : PlanarStripOut} {cc : PlanarCropCert x.I}
    {bc : PlanarBandCertAt x.I st cc x.rc2 x.rb}
    (cycc : PlanarCyclesCertAt x.I st cc x.rc2 x.rb bc x.cyc)
    (shc : PlanarSpheresHostCertAt x.I st cc x.rc2 x.rb bc
      (planarSpheresHostDet x.I x.rc2 x.rb x.cyc))
    (hfaL : x.rb.surfFaceAs.length = x.rb.surfCells.length)
    (hfbL : x.rb.surfFaceBs.length = x.rb.surfCells.length)
    (hS : lpRunBridgeCap x.I.n x.rc2 x.rb x.cyc ≤ x.S) : x.Ok := by
  obtain ⟨hM, hχ, -, -, hfaF, -⟩ := rb_facts bc hfaL hfbL
  have hn : 3 * x.I.n + 1 < 3 * x.I.n + 2 := by wr_omega
  have hΓ1 := cycc.hΓ1_spec ⟨3 * x.I.n + 1, hn⟩
  have hΓ2 := cycc.hΓ2_spec ⟨3 * x.I.n + 1, hn⟩
  have h0 := lpRunHost_sph0 x.I x.rc2 x.rb x.cyc
  have h1 := lpRunHost_sph1 x.I x.rc2 x.rb x.cyc
  obtain ⟨hM1, -, -, -, -, -, hΓf, -⟩ := lpPeelSphereDet_fields x.I.S.graph x.I.n x.rb x.hout
    x.rb.f_open2 (bandOpeningDet x.rc2.y1 x.rc2.x1 x.rc2.inL x.rb.inG2) x.cyc.D2 x.cyc.Γ2
    (x.cyc.Γ1.getD (3 * x.I.n + 1) []) []
  have hBM : (shc.G'.sph ⟨1, by decide⟩).M = x.pl1.1 := by
    rw [shc.hsph1_M, h1]
    exact hM1
  have hBΓ : ((shc.G'.sph ⟨1, by decide⟩).Γ (BandSphere.top x.I.n)).map Fin.val =
      x.Γ2Top.map fun z => x.pl1.2.2.1.getD z 0 := by
    rw [(shc.hsph1_DΓ _).2, h1, hΓf]
    exact List.getD_map _ [] _
  have hM1v : x.pl1.1.IsValid := hBM ▸ (shc.G'.sph ⟨1, by decide⟩).valid
  have hχ1 : x.pl1.1.eulerChar = 2 := hBM ▸ (shc.G'.sph ⟨1, by decide⟩).sphere
  have hC2 := isCycle_of_eq hBM hBΓ ((shc.G'.sph ⟨1, by decide⟩).Γ_cyc _)
  have ht0 : x.sh.sph0.topList.length = x.Γ1Top.length := by
    unfold LpRunHostIn.sh
    rw [h0]
    exact lpRunSph_topList_length _ _ _ _ _ _ _ _ x.hout
  have ht1 : x.sh.sph1.topList.length = x.Γ2Top.length := by
    unfold LpRunHostIn.sh
    rw [h1]
    exact lpRunSph_topList_length _ _ _ _ _ _ _ _ x.hout
  have henc := flatMap_encode_length x.rb.surfCells
  have hhF : x.sh.host.map.F ≤ x.rb.M_ref.F := host_F_le _ _ _ _
  have hF1 : x.pl1.1.F ≤ x.rb.M_ref.F := lcRunHost_peelDet_F_le
  have hg1 : x.Γ1Top.length ≤ x.cyc.Γ1.flatten.length := getD_length_le_flatten _ _
  have hg2 : x.Γ2Top.length ≤ x.cyc.Γ2.flatten.length := getD_length_le_flatten _ _
  have hl1 := cycc.hΓ1_len
  have hl2 := cycc.hΓ2_len
  have htop : x.top = 3 * x.I.n + 1 := rfl
  unfold lpRunBridgeCap at hS
  exact ⟨hM, hχ, hΓ1.2.1, hM1v, hχ1, hC2, lt_of_map_val hΓ1.1, lt_of_map_val hΓ2.1, hfaL, hfaF,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega⟩

/-! ## 6. The facts 2, 3 and 6 -/

/-- **Fact 2.** The facts of the two sphere peels. -/
public theorem lpRunSpheresSphFact_holds (C_strip : ℕ → ℕ) : LpRunSpheresSphFact C_strip := by
  intro I st surfCh hout hpre
  obtain ⟨cc, srem, hst⟩ := hpre.hst
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre.hpre cc hst
  have cycc := planarCyclesDet_cert I cc bc
  obtain ⟨shc⟩ := planarSpheresHostDet_cert I cc bc cycc
  obtain ⟨hfaL, hfbL⟩ := face_lengths (planarCropDet I) (planarRectDet I (planarCropDet I) st)
  exact ⟨sph0_ok (lpRunSphZ I st surfCh hout) cycc shc hfaL hfbL hpre.hch le_rfl,
    sph1_ok (lpRunSphZ I st surfCh hout) cycc shc hfaL hfbL hpre.hch le_rfl⟩

/-- **Fact 3.** The facts of the host peel. -/
public theorem lpRunSpheresHostFact_holds (C_strip : ℕ → ℕ) : LpRunSpheresHostFact C_strip := by
  intro I st surfCh hout hpre
  obtain ⟨cc, srem, hst⟩ := hpre.hst
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre.hpre cc hst
  have cycc := planarCyclesDet_cert I cc bc
  obtain ⟨shc⟩ := planarSpheresHostDet_cert I cc bc cycc
  obtain ⟨hfaL, hfbL⟩ := face_lengths (planarCropDet I) (planarRectDet I (planarCropDet I) st)
  exact host_ok (lpRunSphZ I st surfCh hout).host cycc shc hfaL hfbL le_rfl

/-- The chord table that a sphere peel builds agrees with the chords of the peeled sphere, when
the chord table of stage (c) agrees with the chords of the refined band. -/
private theorem peel_chordOk (x : LpRunSphPeelIn) (hch : LpSurfChordOk x.rb x.chTab) :
    LpSphChordOk x.sp x.ch := by
  have hc : x.sp.cells = (lpSphereRecsPref x.rb.surfCells x.rb.surfFaceAs x.rb.surfFaceBs
      (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γo) ⟨x.rb.outer_ref, x.hout⟩).2.1
      (lcPeelDet x.rb.M_ref (lcFlagsFin x.rb.M_ref x.Γo) ⟨x.rb.outer_ref, x.hout⟩).2.2.1
      x.chTab x.rb.surfCells.length).map (·.1) :=
    (lpPeelSphereDet_fields x.G x.n x.rb x.hout x.fOpenRef x.ports x.Ds x.Γs x.Γo
      x.chTab).2.2.2.1
  unfold LpSphChordOk
  refine ⟨?_, lpPeelSphereDet_chord_lookup x.G x.n x.rb x.hout x.fOpenRef x.ports x.Ds x.Γs x.Γo
    x.chTab hch.hlen.ge hch.hlp⟩
  rw [hc, List.length_map]
  exact lpSphereRecsPref_chTab_length _ _ _ _ _ _ hch.hlen.ge

/-- **Fact 6.** The chord tables that the two sphere peels build agree with the chords of the
two spheres of `planarPictureDet`. -/
public theorem lpRunSpheresChordFact_holds (C_strip : ℕ → ℕ) :
    LpRunSpheresChordFact C_strip := by
  intro I st surfCh hout hpre
  have h0 : (planarPictureDet I st).sh.sph0 = ((lpRunSphZ I st surfCh hout).sph 0).pl.sp :=
    lpRunPic_sph0 (lpRunSphZ I st surfCh hout)
  have h1 : (planarPictureDet I st).sh.sph1 = ((lpRunSphZ I st surfCh hout).sph 1).pl.sp :=
    lpRunPic_sph1 (lpRunSphZ I st surfCh hout)
  have hpl : ∀ o, ((lpRunSphZ I st surfCh hout).sph o).pl.rb = lpRunRB I st ∧
      ((lpRunSphZ I st surfCh hout).sph o).pl.chTab = surfCh := fun o => by
    unfold LpRunSphStIn.sph
    split_ifs <;> exact ⟨rfl, rfl⟩
  rw [h0, h1]
  refine ⟨peel_chordOk _ ?_, peel_chordOk _ ?_⟩
  · rw [(hpl 0).1, (hpl 0).2]
    exact hpre.hch
  · rw [(hpl 1).1, (hpl 1).2]
    exact hpre.hch

end MinorDecomp
