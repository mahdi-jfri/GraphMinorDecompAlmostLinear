/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
import all MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
public import MinorDecomp.Wall.StripCutsAlgoMain
import MinorDecomp.Surface.Lemma101
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Auxiliary Lemmas for the Handle Strip Call (`BandAlgoLetterHandleRunStripAux`)

Pure graph-theoretic, descriptor-slot, and separation-logic heap-splitting helpers used by
`lhRunStrip_meets` in `Nest/BandAlgoLetterHandleRunStrip.lean`:

- `lhRunStrip_tx_paths_succ_le_encode`, `lhRunStrip_ring_lens`, `lhRunStrip_r0Verts_eq`:
  encoding bounds and cycle-vertex alignment between `letterHandleCropDet` and
  `letterHandleStripInput`.
- `lhRunStrip_pre`: derives `StripCutsTwoPre` for `letterHandleStripInput` from `Lemma107Pre`
  and `LetterHandleCropCert`.
- `lhRunStrip_cropTabsRest`, `lhRunStrip_cropTabs_split`, `lhRunStrip_cropDesc_slots`:
  splits `lhRunCropTabs` into the 11 tables read by `lhRunStrip` plus an opaque frame and
  projects the 20 descriptor slots of `LhRunCropPtrs.desc`.
- `lhRunStrip_free6`, `lhRunStrip_list6`, `lhRunStrip_free_split`: splits the free heap
  buffer at `hp` into the 6-word pointer record and the `stripCutsTwo` output/heap regions.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

private theorem list52_strip_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25
     a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49
     a50 a51 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51]
    ∃ (_ : L.length = 52),
      L[10]'(by wr_omega) = a10 ∧ L[11]'(by wr_omega) = a11 ∧ L[12]'(by wr_omega) = a12 ∧
      L[13]'(by wr_omega) = a13 ∧ L[14]'(by wr_omega) = a14 ∧ L[15]'(by wr_omega) = a15 ∧
      L[16]'(by wr_omega) = a16 ∧ L[17]'(by wr_omega) = a17 ∧ L[18]'(by wr_omega) = a18 ∧
      L[19]'(by wr_omega) = a19 ∧ L[35]'(by wr_omega) = a35 ∧ L[36]'(by wr_omega) = a36 ∧
      L[37]'(by wr_omega) = a37 ∧ L[38]'(by wr_omega) = a38 ∧ L[39]'(by wr_omega) = a39 ∧
      L[40]'(by wr_omega) = a40 ∧ L[41]'(by wr_omega) = a41 ∧ L[42]'(by wr_omega) = a42 ∧
      L[43]'(by wr_omega) = a43 ∧ L[44]'(by wr_omega) = a44 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

public section

/-- Every encoded transaction has length at least `T.paths.length + 1`. -/
theorem lhRunStrip_tx_paths_succ_le_encode (T : Transaction) :
    T.paths.length + 1 ≤ T.encode.length := by
  have hflat : ∀ ps : List Path, ps.length ≤ (ps.flatMap Path.encode).length := by
    intro ps
    induction ps with
    | nil => simp
    | cons P rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hP : 2 ≤ P.encode.length := by
        simp [Path.encode, encList]; wr_omega
      wr_omega
  have := hflat T.paths
  simp only [Transaction.encode, List.length_cons]
  wr_omega

/-- The compacted handle restricted society's vertex, edge, and society vertex counts equal the
lengths stored in slots `10..12` of `LhRunCropPtrs.desc`. -/
theorem lhRunStrip_ring_lens (idx : Lemma107Idx) :
    let rc := (letterHandleCropDet idx).ring
    rc.keptV.length = rc.S_g.graph.n ∧
    rc.keptE.length = rc.S_g.graph.m ∧
    rc.Ω_g.length = rc.S_g.sites.length := by
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [letterHandleCropDet, letterRingCropDet, compactSocietyDet, compactGraphDet, Graph.m]
    exact (List.length_map _).symm
  · dsimp only [letterHandleCropDet, letterRingCropDet, compactSocietyDet]
    exact (List.length_map _).symm

/-- The pulled-back inner cycle `C_{c+1}` vertices stored at `pt.pR0Verts` equal those of
`letterBandRings` cycle `0`. -/
theorem lhRunStrip_r0Verts_eq {idx : Lemma107Idx} {H : LetterHandlePre idx}
    (cc : LetterHandleCropCert H) :
    let rc := (letterHandleCropDet idx).ring
    let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
    r0Verts = (letterBandRings H.hn H.hc_room cc.ring.rc ⟨0, by simp [Wall.lemma106L]⟩).verts ∧
    (lhRing idx (idx.c + 1)).verts.length =
      (letterBandRings H.hn H.hc_room cc.ring.rc ⟨0, by simp [Wall.lemma106L]⟩).verts.length := by
  have hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s := bandStep_g_lt H.hn H.hc_room
  have hr0 : idx.c + 1 < idx.s := by wr_omega
  have hC0 : letterBandRings H.hn H.hc_room cc.ring.rc ⟨0, by simp [Wall.lemma106L]⟩ =
      pullCycle cc.ring.rc.vInv cc.ring.rc.eInv (idx.C ⟨idx.c + 1, hr0⟩) := by
    dsimp only [letterBandRings]
    rw [cc.ring.rc.hC_sub]
  have hring : lhRing idx (idx.c + 1) = idx.C ⟨idx.c + 1, hr0⟩ := by
    dsimp only [lhRing]
    exact dite_eq_left hr0
  have hverts : ((lhRing idx (idx.c + 1)).verts.map
      fun v => (letterHandleCropDet idx).ring.vInv.getD v 0) =
      (letterBandRings H.hn H.hc_room cc.ring.rc ⟨0, by simp [Wall.lemma106L]⟩).verts := by
    rw [hring, hC0, cc.hring]
    dsimp only [pullCycle]
    apply List.map_congr_left
    intro v hv
    have hvlt : v < idx.S.graph.n := (idx.hN.grounded ⟨idx.c + 1, hr0⟩).1.2.2.2.2.1 v hv
    exact cc.ring.hvInv_getD v hvlt
  refine ⟨hverts, ?_⟩
  rw [hring, hC0]
  simp [pullCycle]

/-- The Stage 1 certified handle restriction satisfies all graph-theoretic preconditions
`StripCutsTwoPre` of `stripCutsTwoSpec`. -/
theorem lhRunStrip_pre {idx : Lemma107Idx} (hPre107 : Lemma107Pre wallBandStepD idx)
    {H : LetterHandlePre idx} (cc : LetterHandleCropCert H) (rem : ℕ) :
    StripCutsTwoPre (letterHandleStripInput cc (letterHandleCropDet idx).ring.mCI0 rem) := by
  obtain ⟨hp5, _, _, hnoKp, _, _, _, _, _, hr, _, _, _, _⟩ := hPre107
  have hord : ∀ φ : Fin 2, Wall.lemma106A idx.p * (8 * idx.n) ≤ (lhCropTx cc φ).paths.length := by
    intro φ
    rw [letterCropTx_length]
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
    have hmul : 8 * Wall.lemma106A idx.p * idx.n ≤ wallBandStepD idx.p * idx.n :=
      Nat.mul_le_mul_right idx.n h1
    rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    wr_omega
  refine ⟨⟨cc.ring.rc.hS_g, cc.ring.rc.hCyl_g, hp5, bandStep_8n_ge2 H.hn,
    cc.lcr.hOT 0, cc.lcr.hOT 1, hord 0, hord 1, cc.lcr.hP_disj, cc.lcr.hbanks, ?_, ?_, ?_⟩⟩
  · intro hm
    exact hnoKp (societyEmbed_hasMinor cc.ring.rc.emb
      ((completeGraph_eq_wallCompleteGraph idx.p).symm ▸ hm))
  · dsimp only [letterHandleStripInput]; rw [cc.hring]; exact cc.ring.hmCI0_len
  · intro u hu
    dsimp only [letterHandleStripInput]
    rw [cc.hring]
    exact (cc.ring.hmCI0_iff u hu).trans Iff.rfl

/-- Opaque remainder of `lhRunCropTabs` untouched by `lhRunStrip`. -/
noncomputable def lhRunStrip_cropTabsRest (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  Assn.list pt.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list pt.pOCFace (rc.outerCells.map Cell.face) *
  Assn.list pt.pOCNp (rc.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOCPF ops.flatten *
  Assn.list pt.pOCPO (csrListOffs ops) *
  Assn.list pt.pOCVF ovs.flatten *
  Assn.list pt.pOCVO (csrListOffs ovs) *
  Assn.list pt.pOCEF oes.flatten *
  Assn.list pt.pOCEO (csrListOffs oes) *
  Assn.list pt.pKeptV rc.keptV *
  Assn.list pt.pKeptE rc.keptE *
  Assn.list pt.pOmG rc.Ω_g *
  Assn.list pt.pOmMask rc.omMask *
  Assn.list pt.pB0 rc.b0 *
  Assn.list pt.pVMask rc.vMask_g *
  Assn.list pt.pEMask rc.eMask_g

/-- Split `lhRunCropTabs` into the 11 tables read by `lhRunStrip` and the opaque frame
`lhRunStrip_cropTabsRest`. -/
theorem lhRunStrip_cropTabs_split (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
    lhRunCropTabs idx pt =
      Assn.list pt.pDesc (pt.desc idx) *
      Assn.list pt.pSgG rc.S_g.graph.encode *
      Assn.list pt.pSgSites rc.S_g.sites *
      Assn.list pt.pXSubA (cr.X_sub 0) *
      Assn.list pt.pYSubA (cr.Y_sub 0) *
      Assn.list pt.pPcropA (cr.P_crop 0).encode *
      Assn.list pt.pXSubB (cr.X_sub 1) *
      Assn.list pt.pYSubB (cr.Y_sub 1) *
      Assn.list pt.pPcropB (cr.P_crop 1).encode *
      Assn.list pt.pR0Verts r0Verts *
      Assn.list pt.pMCI0 rc.mCI0 *
      lhRunStrip_cropTabsRest idx pt := by
  apply le_antisymm <;> (dsimp only [lhRunCropTabs, lhRunStrip_cropTabsRest]; sep_entail)

/-- Six contiguous free words expand to six zero-initialized points-to cells. -/
theorem lhRunStrip_free6 (hp : ℕ) :
    Assn.free hp 6 =
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) * (hp + 5 ↦ 0) := by
  change Assn.list hp [0, 0, 0, 0, 0, 0] = _
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

/-- Six contiguous points-to cells fold into a 6-element `Assn.list`. -/
theorem lhRunStrip_list6 (hp a b c d e f : ℕ) :
    (hp ↦ a) * (hp + 1 ↦ b) * (hp + 2 ↦ c) * (hp + 3 ↦ d) * (hp + 4 ↦ e) * (hp + 5 ↦ f) =
      Assn.list hp [a, b, c, d, e, f] := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

/-- Carve the free heap buffer at `hp` into the 6-word descriptor cells and the `stripCutsTwo`
output buffers and heap region. -/
theorem lhRunStrip_free_split (hp ng mg sLen tx1Len tx2Len stripHeap rem : ℕ) :
    let fb := flatBlockOutSpace ng mg sLen
    Assn.free hp ((6 + ng + tx1Len + fb + tx2Len + fb + stripHeap) + rem) ≤
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) * (hp + 5 ↦ 0) *
      Assn.free (hp + 6) ng *
      Assn.free (hp + 6 + ng) tx1Len *
      Assn.block (hp + 6 + ng + tx1Len) fb *
      Assn.free (hp + 6 + ng + tx1Len + fb) tx2Len *
      Assn.block (hp + 6 + ng + tx1Len + fb + tx2Len) fb *
      Assn.free (hp + 6 + ng + tx1Len + fb + tx2Len + fb) (stripHeap + rem) := by
  intro fb
  have heq : (6 + ng + tx1Len + fb + tx2Len + fb + stripHeap) + rem =
      6 + (ng + (tx1Len + (fb + (tx2Len + (fb + (stripHeap + rem)))))) := by wr_omega
  rw [heq, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
    Assn.free_add', lhRunStrip_free6]
  have hblk1 := Assn.free_le_block (hp + 6 + ng + tx1Len) fb
  have hblk2 := Assn.free_le_block (hp + 6 + ng + tx1Len + fb + tx2Len) fb
  simp only [mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
    (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
      (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
        (Assn.mul_le_mul_of_le hblk1 (Assn.mul_le_mul_of_le le_rfl
          (Assn.mul_le_mul_of_le hblk2 le_rfl))))))))))

/-- Project the 20 descriptor slots of `LhRunCropPtrs.desc` read by `lhRunStrip`. -/
theorem lhRunStrip_cropDesc_slots (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let r0Len := (lhRing idx (idx.c + 1)).verts.length
    ∃ (D : List ℕ) (_ : D.length = 52),
      D = pt.desc idx ∧
      D[10]'(by wr_omega) = rc.S_g.graph.n ∧ D[11]'(by wr_omega) = rc.S_g.graph.m ∧
      D[12]'(by wr_omega) = rc.S_g.sites.length ∧
      D[13]'(by wr_omega) = (cr.X_sub 0).length ∧ D[14]'(by wr_omega) = (cr.Y_sub 0).length ∧
      D[15]'(by wr_omega) = (cr.P_crop 0).encode.length ∧
      D[16]'(by wr_omega) = (cr.X_sub 1).length ∧ D[17]'(by wr_omega) = (cr.Y_sub 1).length ∧
      D[18]'(by wr_omega) = (cr.P_crop 1).encode.length ∧ D[19]'(by wr_omega) = r0Len ∧
      D[35]'(by wr_omega) = pt.pSgG ∧ D[36]'(by wr_omega) = pt.pSgSites ∧
      D[37]'(by wr_omega) = pt.pXSubA ∧ D[38]'(by wr_omega) = pt.pYSubA ∧
      D[39]'(by wr_omega) = pt.pXSubB ∧ D[40]'(by wr_omega) = pt.pYSubB ∧
      D[41]'(by wr_omega) = pt.pPcropA ∧ D[42]'(by wr_omega) = pt.pPcropB ∧
      D[43]'(by wr_omega) = pt.pR0Verts ∧ D[44]'(by wr_omega) = pt.pMCI0 := by
  have hlens := lhRunStrip_ring_lens idx
  obtain ⟨hL, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h35, h36, h37, h38, h39, h40,
    h41, h42, h43, h44⟩ :=
    list52_strip_slots
      (letterHandleCropDet idx).ring.g idx.s idx.K idx.R.cells.length idx.S.graph.n idx.S.graph.m
      (letterHandleCropDet idx).ring.M_out.F (letterHandleCropDet idx).ring.outer_out
      (letterHandleCropDet idx).ring.hole_out (letterHandleCropDet idx).ring.outerCells.length
      (letterHandleCropDet idx).ring.keptV.length (letterHandleCropDet idx).ring.keptE.length
      (letterHandleCropDet idx).ring.Ω_g.length
      ((letterHandleCropDet idx).X_sub 0).length ((letterHandleCropDet idx).Y_sub 0).length
      ((letterHandleCropDet idx).P_crop 0).encode.length
      ((letterHandleCropDet idx).X_sub 1).length ((letterHandleCropDet idx).Y_sub 1).length
      ((letterHandleCropDet idx).P_crop 1).encode.length
      (lhRing idx (idx.c + 1)).verts.length
      ((letterHandleCropDet idx).ring.outerCells.map Cell.ports).flatten.length
      ((letterHandleCropDet idx).ring.outerCells.map Cell.verts).flatten.length
      ((letterHandleCropDet idx).ring.outerCells.map Cell.edges).flatten.length
      pt.pOutT0 pt.pOutT1 pt.pOutT2 pt.pOutLb
      pt.pOCFace pt.pOCNp pt.pOCPF pt.pOCPO pt.pOCVF pt.pOCVO pt.pOCEF pt.pOCEO
      pt.pSgG pt.pSgSites pt.pXSubA pt.pYSubA pt.pXSubB pt.pYSubB
      pt.pPcropA pt.pPcropB pt.pR0Verts pt.pMCI0
      pt.pKeptV pt.pKeptE pt.pOmG pt.pOmMask pt.pB0 pt.pVMask pt.pEMask
  exact ⟨pt.desc idx, hL, rfl, h10.trans hlens.1, h11.trans hlens.2.1, h12.trans hlens.2.2,
    h13, h14, h15, h16, h17, h18, h19, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44⟩

end

end MinorDecomp
