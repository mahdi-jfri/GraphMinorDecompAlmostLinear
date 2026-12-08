module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertSphere
public import MinorDecomp.Nest.BandAlgoLetterHostCertHandleCells
public import MinorDecomp.Nest.Lemma107LetterGivenHandle
public import MinorDecomp.Nest.LetterHandleInputGraph
public import MinorDecomp.Nest.LetterHandleInput
public import MinorDecomp.Nest.LetterHandleRays
public import MinorDecomp.Nest.Lemma107LetterHandleEnc
public import MinorDecomp.Nest.Lemma107LetterHandleRail
public import MinorDecomp.Nest.LetterHandleHostSrcCells
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The given objects of a handle band, from the program (Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) builds, for a handle band, a
traced child sphere, the radial paths of the gaps and a host on the torus. The proof collects them
in a `LetterHandleGiven`, from which it reads the answer of the band (`letterHandleData_of_given`).
Here we build that `LetterHandleGiven` from the program's objects:

1. *The host input as a definition* (`LetterHandleHostInput.ofSetup`). Nest gives the input of
   the host only inside a proof (`letterHandleInput`). We write the same input as a definition,
   so that we can read its fields.
2. *The host of the program.* The records of the program hold the objects of this input
   (`lhHostMatch`), so the rendition that the program builds is a host of the sphere `lhSph pc`
   of the program (`lhHost_exists`, by `letterHandleHostDet_isHost`).
3. *The given objects* (`lhGiven_exists`): the sphere `lhSph pc`, the radial paths of nest on it
   (`letterHandleRaysData_of_ringIso`) and the host of the program, put together by
   `LetterHandleGiven.ofRingIso`, with the proof that the insides of the traces are enclosed
   (`letterHandleEnclose_of_rail (letterHandleRail_of_cells letterHandleCells)`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.HandleHostCert

public section

/-! ## 1. The host input as a definition -/

namespace LetterHandleHostInput

open HandleInput

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path} {radG : Fin g → Path}

/-- **The host input of a handle band**, the one that `letterHandleInput` builds, as a
definition. Take the restriction `su` of a handle band, its chords `ch`, the cycle `X` of its eight
pieces, and a traced sphere `sph` on the child sphere of `X` whose top closed inside misses the
society vertices. The sources are the refined annulus and the two refined rectangles of `su`, the
chords are those of `ch`, and the cycle is `X`. -/
noncomputable def ofSetup
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A) (hsfo : HEq sph.fOpen X.toChordRing.toRing.fo)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft) (hscs : sph.cells = X.toChordRing.cells)
    (hsrefs : HEq sph.refs X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = su.openPorts)
    (hsites : ∀ v ∈ S.sites, v ∉ sph.insideV (BandSphere.top n)) :
    LetterHandleHostInput S su.Zs su.Vout su.Eout sph where
  Ma := HandleInput.Ma su
  fa := su.fa
  fsite := letterOuter su.ext.rc su.msA
  Ωa := su.Ωc
  fa_simple := HandleInput.fa_simple su
  fa_labs := su.hole_labs
  fsite_sites := (letterAnnulus_props su.ext.rc su.msA).2.2.2.2.2.2.1
  fa_fsite := HandleInput.fa_fsite su
  Ma_off := HandleInput.Ma_off su
  MA := HandleInput.MR su 0
  fA := su.fr 0
  ΩA := su.Λ 0
  fA_simple := (letterRect_props su.ext.rc (su.prep.rect 0) (su.msR 0)).2.2.2.2.1
  fA_labs := su.cap_labs 0
  MA_off := HandleInput.MR_off su 0
  MB := HandleInput.MR su 1
  fB := su.fr 1
  ΩB := su.Λ 1
  fB_simple := (letterRect_props su.ext.rc (su.prep.rect 1) (su.msR 1)).2.2.2.2.1
  fB_labs := su.cap_labs 1
  MB_off := HandleInput.MR_off su 1
  x1A := su.x1' 0
  xRA := su.xR' 0
  y1A := su.y1' 0
  yRA := su.yR' 0
  x1B := su.x1' 1
  xRB := su.xR' 1
  y1B := su.y1' 1
  yRB := su.yR' 1
  inXA := su.inX' 0
  inYA := su.inY' 0
  inRA := su.Rs 0
  inLA := su.Ls 0
  inXB := su.inX' 1
  inYB := su.inY' 1
  inRB := su.Rs 1
  inLB := su.Ls 1
  G1 := su.prep.inG1
  G2 := su.prep.inG2
  G3 := su.prep.inG3
  G4 := su.prep.inG4
  shift := 0
  Ωa_eq := HandleInput.Ωa_eq su
  ΩA_eq := HandleInput.ΩR_eq su 0
  ΩB_eq := HandleInput.ΩR_eq su 1
  Ωa_nd := su.Ωc_nodup
  ΩA_nd := su.Λ_nodup 0
  ΩB_nd := su.Λ_nodup 1
  shared_A := HandleInput.shared_R su 0
  shared_B := HandleInput.shared_R su 1
  shared_AB := HandleInput.shared_AB su
  shared_edges := HandleInput.shared_edges su
  shared_edges_AB := HandleInput.shared_edges_AB su
  W1 := ch.W1
  W2 := ch.W2
  W3 := ch.W3
  W4 := ch.W4
  SA1 := ch.S1 0
  SA2 := ch.S2 0
  SB1 := ch.S1 1
  SB2 := ch.S2 1
  W_cells := ⟨ch.W1_cells, ch.W2_cells, ch.W3_cells, ch.W4_cells⟩
  S_cells := ⟨ch.S1_cells 0, ch.S2_cells 0, ch.S1_cells 1, ch.S2_cells 1⟩
  W1_ends := HandleInput.W1_ends su ch
  W2_ends := HandleInput.W2_ends su ch
  W3_ends := HandleInput.W3_ends su ch
  W4_ends := HandleInput.W4_ends su ch
  SA1_ends := HandleInput.S1_ends su ch 0
  SA2_ends := HandleInput.S2_ends su ch 0
  SB1_ends := HandleInput.S1_ends su ch 1
  SB2_ends := HandleInput.S2_ends su ch 1
  order_XA := HandleInput.order_XA su ch
  order_XB := HandleInput.order_XB su ch
  order_YA := HandleInput.order_YA su ch
  order_YB := HandleInput.order_YB su ch
  W_disj := HandleInput.W_disj su ch
  SA_disj := HandleInput.S_disj su ch 0
  SB_disj := HandleInput.S_disj su ch 1
  far_W1 := HandleInput.far_W1 su ch
  far_W2 := HandleInput.far_W2 su ch
  far_W3 := HandleInput.far_W3 su ch
  far_W4 := HandleInput.far_W4 su ch
  X := X.toChordRing
  X_Ms := rfl
  X_Ω := rfl
  X_f := HEq.rfl
  X_ch := HEq.rfl
  X_cs := rfl
  X_refs := HEq.rfl
  sph_M := hsM
  sph_fo := hsfo
  sph_ft := hsft
  sph_cells := hscs
  sph_refs := hsrefs
  ft_labs := HandleInput.ft_labs su ch X sph hsM hsft hscs
  ft_top := HandleInput.ft_top su ch sph hD
  ports_src := HandleInput.ports_src su sph hports
  ports_top := HandleInput.ports_top su sph hD hports
  src_Z := HandleInput.src_Z su
  src_Eout := HandleInput.src_Eout su
  Vout_src := HandleInput.Vout_src su sph hports
  Vout_sph := HandleInput.Vout_sph su ch X sph hsM hsft hscs hports
  cover_V := HandleInput.cover_V su
  cover_E := HandleInput.cover_E su
  sites_out := fun v hv => ⟨HandleInput.sites_not_Vout su v hv, hsites v hv⟩

end LetterHandleHostInput

/-! ## 2. The host of the program -/

/-- A list of length `k` is the list of the values of `f`, if its entries are those of `f`. -/
private theorem list_eq_finRange_map {k : ℕ} {l : List ℕ} {f : Fin k → ℕ} (hlen : l.length = k)
    (hget : ∀ t : Fin k, l.getD t.1 0 = f t) : l = (List.finRange k).map f := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  rw [List.getElem_map, List.getElem_finRange, ← List.getD_eq_getElem _ 0 h1]
  exact hget ⟨i, hlen ▸ h1⟩

section Handle

attribute [local irreducible] letterHandleSphereDet letterPasteRingDet letterRing8SkelDet

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}

/-- The outer flag of the program is that of the restriction of the pieces. -/
theorem lhCr_outer_out (hrun : LetterHandleRunHit cc st run) :
    (letterHandleCropDet idx).ring.outer_out = (lhSetup hrun).ext.rc.outer_out.1 := by
  rw [cc.hring, cc.ring.houter_out_eq, ← hrun.hrc]
  rfl

variable {hrun : LetterHandleRunHit cc st run} (pc : LetterHandlePasteCert hrun)

/-- The sphere of the program moved back to the map of the cycle, as the host input asks. -/
noncomputable abbrev lhSphBack : BandSphere idx.S.graph idx.n :=
  (lhSph pc).transportIso pc.e.symm

/-- The society vertices miss the top closed inside of the sphere of the program
(`letterHandleEnclose_of_rail`). -/
theorem lhSph_sites :
    ∀ v ∈ idx.S.sites, v ∉ (lhSphBack pc).insideV (BandSphere.top idx.n) :=
  (letterHandleEnclose_of_rail (letterHandleRail_of_cells letterHandleCells) idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx) (lhRadX idx H.hK)
    (lhRadY idx H.hK) (lhRadG idx) (lhSetup hrun) pc.ch pc.X (lhSphBack pc) rfl
    (heq_of_eq (lhSph_fo pc)) (heq_of_eq (lhSph_ft pc)) (lhSph_cells pc) (lhSph_refs pc)
    (lhSph_D pc) (lhSph_ports pc)).2.1

/-- **The host input of the program's sphere**: `LetterHandleHostInput.ofSetup` on the pieces,
the chords and the cycle of `pc`, and the sphere of the program moved back to the cycle. -/
noncomputable def lhHostInput : LetterHandleHostInput idx.S (lhSetup hrun).Zs
    (lhSetup hrun).Vout (lhSetup hrun).Eout (lhSphBack pc) :=
  LetterHandleHostInput.ofSetup (lhSetup hrun) pc.ch pc.X (lhSphBack pc) rfl
    (heq_of_eq (lhSph_fo pc)) (heq_of_eq (lhSph_ft pc)) (lhSph_cells pc) (lhSph_refs pc)
    (lhSph_D pc) (lhSph_ports pc) (lhSph_sites pc)

/-- The program's refined annulus has one first face for each cell. -/
private theorem lhRfA_faceAs_length :
    (lhRfA idx).faceAs.length = (lhSetup hrun).ext.rc.outerCells.length := by
  simp only [lhRfA, letterRefineDet, lcRefineFaceAs, List.length_map, List.length_range,
    lhCr_outerCells hrun]

private theorem lhRfA_faceBs_length :
    (lhRfA idx).faceBs.length = (lhSetup hrun).ext.rc.outerCells.length := by
  simp only [lhRfA, letterRefineDet, lcRefineFaceBs, List.length_map, List.length_range,
    lhCr_outerCells hrun]

private theorem lhRfR_faceAs_length (φ : Fin 2) :
    (lhRfR idx st φ).faceAs.length =
      (liftRectCells (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)).length := by
  simp only [lhRfR, letterRefineDet, lcRefineFaceAs, List.length_map, List.length_range,
    (lhRcD_spec hrun φ).2.2.1]

private theorem lhRfR_faceBs_length (φ : Fin 2) :
    (lhRfR idx st φ).faceBs.length =
      (liftRectCells (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)).length := by
  simp only [lhRfR, letterRefineDet, lcRefineFaceBs, List.length_map, List.length_range,
    (lhRcD_spec hrun φ).2.2.1]

/-- **The records of the program hold the objects of the host input** (`LetterHandleHostMatch`):
the maps, faces and cells of the sources (`lhRfA_meta`, `lhRfR_meta`, `lhRcD_spec`,
`lhCr_outerCells`), the eight chords (`LetterHandlePasteCert.hmatch`), the boundaries
(`lhSpD_Xb`, `lhSpD_Yb`), and the sphere with its top trace and cells (`lhSph_lvΓ_top`,
`lhSph_sphCells`, `lhSph_sphFaceAs`). -/
theorem lhHostMatch :
    LetterHandleHostMatch (lhHostInput pc) (letterHandleCropDet idx) (lhRcD idx st)
      (lhRfA idx) (lhRfR idx st) (lhSpD idx st) where
  hMa := (lhRfA_meta hrun).1
  hfa := lhSpD_fa hrun
  hΩc := congrArg List.length (lhSpD_Ωc hrun)
  hMaCells := lhCr_outerCells hrun
  hMaFaceAs := list_eq_finRange_map (lhRfA_faceAs_length (hrun := hrun))
    fun k => ((lhRfA_meta hrun).2 k).1
  hMaFaceBs := list_eq_finRange_map (lhRfA_faceBs_length (hrun := hrun))
    fun k => ((lhRfA_meta hrun).2 k).2.1
  hfsite := lhCr_outer_out hrun
  hMA := (lhRfR_meta hrun 0).1
  hMB := (lhRfR_meta hrun 1).1
  hfA := (lhRcD_spec hrun 0).2.1
  hfB := (lhRcD_spec hrun 1).2.1
  hΛA := congrArg List.length (lhSpD_Λ hrun 0)
  hΛB := congrArg List.length (lhSpD_Λ hrun 1)
  hMACells := (lhRcD_spec hrun 0).2.2.1
  hMBCells := (lhRcD_spec hrun 1).2.2.1
  hMAFaceAs := list_eq_finRange_map (lhRfR_faceAs_length (hrun := hrun) 0)
    fun k => ((lhRfR_meta hrun 0).2 k).1
  hMAFaceBs := list_eq_finRange_map (lhRfR_faceBs_length (hrun := hrun) 0)
    fun k => ((lhRfR_meta hrun 0).2 k).2.1
  hMBFaceAs := list_eq_finRange_map (lhRfR_faceAs_length (hrun := hrun) 1)
    fun k => ((lhRfR_meta hrun 1).2 k).1
  hMBFaceBs := list_eq_finRange_map (lhRfR_faceBs_length (hrun := hrun) 1)
    fun k => ((lhRfR_meta hrun 1).2 k).2.1
  hW1 := pc.hmatch 0
  hW2 := pc.hmatch 6
  hW3 := pc.hmatch 4
  hW4 := pc.hmatch 2
  hSA1 := pc.hmatch 3
  hSA2 := pc.hmatch 7
  hSB1 := pc.hmatch 1
  hSB2 := pc.hmatch 5
  hXbA := lhSpD_Xb hrun 0
  hXbB := lhSpD_Xb hrun 1
  hYbA := lhSpD_Yb hrun 0
  hYbB := lhSpD_Yb hrun 1
  hinXA := (lhRcD_spec hrun 0).2.2.2.1
  hinXB := (lhRcD_spec hrun 1).2.2.2.1
  hinYA := (lhRcD_spec hrun 0).2.2.2.2.1
  hinYB := (lhRcD_spec hrun 1).2.2.2.2.1
  hsM := rfl
  hfOut := lhSph_fOut_val pc
  hΓ := lhSph_lvΓ_top pc
  hsCells := lhSph_sphCells pc
  hsFaceAs := lhSph_sphFaceAs pc

/-- **The rendition of the program is a host of its sphere** (`letterHandleHostDet_isHost`), with
its vortex cell first. -/
theorem lhHost_exists :
    ∃ Hh : LetterHost idx.S (lhSetup hrun).Zs (lhSetup hrun).Vout (lhSetup hrun).Eout (lhSph pc)
      .handle, Hh.host = (letterHandleHostDet (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx)
        (lhRfR idx st) (lhSpD idx st)).H ∧ Hh.hole.1 = 0 :=
  letterHandleHostDet_isHost (lhHostMatch pc)

/-! ## 3. The given objects -/

/-- **The given objects of a handle band, from the program.** The traced sphere is the sphere
`lhSph pc` of the program, and the host is the rendition of the program with its vortex cell
first. The radial paths are those of nest on this sphere (`letterHandleRaysData_of_ringIso`), and
`LetterHandleGiven.ofRingIso` puts the three together. -/
theorem lhGiven_exists :
    ∃ G : LetterHandleGiven H.hn idx.T idx.hR idx.arcChoice H.hs idx.hN idx.P
        ⟨idx.c, by have := H.hc_room; wr_omega⟩ H.hc_room (lhBlk idx H.hK) idx.L (fun _ => idx.n)
        (fun _ => idx.gap) (lhSetup hrun),
      G.sph = lhSph pc ∧
      G.H.host = (letterHandleHostDet (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx)
        (lhRfR idx st) (lhSpD idx st)).H ∧ G.H.hole.1 = 0 := by
  obtain ⟨Hh, hHh, hHh0⟩ := lhHost_exists pc
  obtain ⟨rays⟩ := letterHandleRaysData_of_ringIso letterHandleRays H.hn idx.T idx.hR
    idx.arcChoice H.hs idx.hN idx.P H.hP ⟨idx.c, by have := H.hc_room; wr_omega⟩ H.hc_room
    (lhPaths idx) (lhRadX idx H.hK) (lhRadY idx H.hK) (fun _ => idx.n) (fun _ => idx.gap)
    (fun _ => H.hgap) (lhSetup hrun) pc.ch pc.X (lhSph pc) pc.e.symm (lhSph_fo pc) (lhSph_ft pc)
    (lhSph_cells pc) (lhSph_refs pc) (lhSph_D pc) (lhSph_ports pc)
  exact ⟨LetterHandleGiven.ofRingIso
    (letterHandleEnclose_of_rail (letterHandleRail_of_cells letterHandleCells)) letterHandleInput H.hn idx.T idx.hR idx.arcChoice
    H.hs idx.hN idx.P ⟨idx.c, by have := H.hc_room; wr_omega⟩ H.hc_room (lhBlk idx H.hK) idx.L
    (fun _ => idx.n) (fun _ => idx.gap) (lhSetup hrun) pc.ch pc.X (lhSph pc) pc.e.symm
    (lhSph_fo pc) (lhSph_ft pc) (lhSph_cells pc) (lhSph_refs pc) (lhSph_D pc) (lhSph_ports pc)
    (fun w hw => lhSph_top pc w hw) rays Hh, rfl, hHh, hHh0⟩

end Handle

end

end MinorDecomp
