module

public import MinorDecomp.Nest.L107ChildPrepSets
public import MinorDecomp.Nest.L107ChildPrepSpecs
import Mathlib.Data.List.GetD

/-!
# The Opening-Set Procedure (`L107ChildPrepAlgo`)

Verified deterministic Word-RAM procedure `l107ChildBuildOpeningSets` implementing the kind-generic
contract `l107ChildBuildOpeningSetsSpec w` (`MinorDecomp/Nest/L107ChildPrepSpecs.lean`) for
every `κ : BandKind` and every level `m` with `m + q = 3 * n`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep
open scoped Classical

/-! ## 0. `setMask` / `L107RimMaskValid` and membership bridges -/

section Bridges

private lemma l107p_setMask_valid (N : ℕ) (A : Set ℕ) : L107RimMaskValid N A (setMask N A) := by
  refine ⟨by simp [setMask], ?_, ?_⟩
  · intro i hi
    rw [setMask, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    split_ifs <;> simp
  · intro i hi
    rw [setMask, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    by_cases hA : i ∈ A <;> simp [hA]

private lemma l107p_rimMaskValid_eq_setMask {N : ℕ} {A : Set ℕ} {xs : List ℕ}
    (h : L107RimMaskValid N A xs) : xs = setMask N A := by
  apply List.ext_getElem (by simp [setMask, h.1])
  intro i h1 _
  have hi : i < N := h.1 ▸ h1
  rw [← List.getD_eq_getElem xs 0 h1]
  simp only [setMask, List.getElem_ofFn]
  by_cases hA : i ∈ A
  · rw [ite_eq_left hA]; exact (h.2.2 i hi).mpr hA
  · rw [ite_eq_right hA]
    rcases h.2.1 i hi with h0 | h1'
    · exact h0
    · exact absurd ((h.2.2 i hi).mp h1') hA

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}

private lemma l107p_holeV_iff
    (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    {m : ℕ} {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)} {o : Fin κ.openings}
    {regV coreV z2 : List ℕ}
    (hregV : L107RimMaskValid S.graph.n (d.regV m) regV)
    (hcoreV : L107RimMaskValid S.graph.n (d.sph o).coreV coreV)
    (hz2 : L107RimMaskValid S.graph.n {v | v ∈ Z₂} z2) :
    ∀ v < S.graph.n, v ∈ d.holeV m Z₂ side o ↔
      (regV.getD v 0 = 0 ∧ coreV.getD v 0 = 1) ∨
      (regV.getD v 0 = 1 ∧ z2.getD v 0 = 0 ∧ (sideWords S.graph.n side).getD v 0 = o.1 + 1) := by
  intro v hv
  unfold BandSphereData.holeV
  simp only [Set.mem_ofPred_eq]
  have hrv := hregV.2.2 v hv; have hrb := hregV.2.1 v hv
  have hcv := hcoreV.2.2 v hv
  have hzv := hz2.2.2 v hv; have hzb := hz2.2.1 v hv
  have hsv := l107p_sideWords_getD_eq (side := side) (o := o) hv
  constructor
  · rintro (⟨hc, hnr⟩ | ⟨hr, hnz, hs⟩)
    · exact Or.inl ⟨by rcases hrb with h | h; exact h; exact absurd (hrv.mp h) hnr, hcv.mpr hc⟩
    · exact Or.inr ⟨hrv.mpr hr, by rcases hzb with h | h; exact h; exact absurd (hzv.mp h) hnz, hsv.mpr hs⟩
  · rintro (⟨hr0, hc1⟩ | ⟨hr1, hz0, hs1⟩)
    · exact Or.inl ⟨hcv.mp hc1, fun hr => by have := hrv.mpr hr; wr_omega⟩
    · exact Or.inr ⟨hrv.mp hr1, fun hz => by have := hzv.mpr hz; wr_omega, hsv.mp hs1⟩

private lemma l107p_ctrV_iff
    (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    {m : ℕ} {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)} {o : Fin κ.openings}
    {regV z2 rimN : List ℕ}
    (hregV : L107RimMaskValid S.graph.n (d.regV m) regV)
    (hz2 : L107RimMaskValid S.graph.n {v | v ∈ Z₂} z2)
    (hrimN : L107RimMaskValid S.graph.n ((d.sph o).rimN m) rimN) :
    ∀ v < S.graph.n, v ∈ d.ctrV m Z₂ side o ↔
      regV.getD v 0 = 1 ∧ z2.getD v 0 = 0 ∧ (sideWords S.graph.n side).getD v 0 = o.1 + 1 ∧
      (((d.sph o).l107OutCellVPref m (d.sph o).cells.length).getD v 0 = 0 ∨ rimN.getD v 0 = 1) := by
  intro v hv
  unfold BandSphereData.ctrV
  simp only [Set.mem_ofPred_eq]
  have hrv := hregV.2.2 v hv
  have hzv := hz2.2.2 v hv; have hzb := hz2.2.1 v hv
  have hsv := l107p_sideWords_getD_eq (side := side) (o := o) hv
  have hov := (d.sph o).l107OutCellVPref_getD_full m hv
  have hob := l107p_outCellV_bit (d.sph o) m hv
  have hrn := hrimN.2.2 v hv
  constructor
  · rintro ⟨hr, hnz, hs, hall⟩
    refine ⟨hrv.mpr hr, by rcases hzb with h | h; exact h; exact absurd (hzv.mp h) hnz,
      hsv.mpr hs, ?_⟩
    rcases hob with h0 | h1
    · exact Or.inl h0
    · obtain ⟨k, houtk, hvk⟩ := hov.mp (by wr_omega)
      exact Or.inr (hrn.mpr (hall k houtk hvk))
  · rintro ⟨hr1, hz0, hs1, h4⟩
    refine ⟨hrv.mp hr1, fun hz => by have := hzv.mpr hz; wr_omega, hsv.mp hs1, fun k houtk hvk => ?_⟩
    rcases h4 with h0 | h1
    · exact absurd h0 (hov.mpr ⟨k, houtk, hvk⟩)
    · exact hrn.mp h1

private lemma l107p_regE_ends_lt
    (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    {m : ℕ} {regE : List ℕ}
    (hregE : L107RimMaskValid S.graph.m (d.regE m) regE) :
    ∀ e (he : e < S.graph.m), regE.getD e 0 = 1 →
      (S.graph.edge ⟨e, he⟩).1 < S.graph.n ∧ (S.graph.edge ⟨e, he⟩).2 < S.graph.n := by
  intro e he hr1
  obtain ⟨_, h1, h2⟩ := d.regE_ends ((hregE.2.2 e he).mp hr1)
  exact ⟨(d.regV_lt_Z h1).1, (d.regV_lt_Z h2).1⟩

private lemma l107p_holeE_iff
    (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    {m : ℕ} {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)} {o : Fin κ.openings}
    {regE coreE z2 : List ℕ}
    (hregE : L107RimMaskValid S.graph.m (d.regE m) regE)
    (hcoreE : L107RimMaskValid S.graph.m (d.sph o).coreE coreE)
    (hz2 : L107RimMaskValid S.graph.n {v | v ∈ Z₂} z2) :
    ∀ e (he : e < S.graph.m), e ∈ d.holeE m Z₂ side o ↔
      (regE.getD e 0 = 0 ∧ coreE.getD e 0 = 1) ∨
      (regE.getD e 0 = 1 ∧ z2.getD (S.graph.edge ⟨e, he⟩).1 0 = 0 ∧
        z2.getD (S.graph.edge ⟨e, he⟩).2 0 = 0 ∧
        (sideWords S.graph.n side).getD (S.graph.edge ⟨e, he⟩).1 0 = o.1 + 1) := by
  intro e he
  unfold BandSphereData.holeE
  simp only [Set.mem_ofPred_eq]
  have hre := hregE.2.2 e he; have hrb := hregE.2.1 e he
  have hce := hcoreE.2.2 e he
  have hends := l107p_regE_ends_lt d hregE e he
  constructor
  · rintro (⟨hc, hnr⟩ | ⟨hr, ⟨_, hnz1, hnz2, hs⟩⟩)
    · exact Or.inl ⟨by rcases hrb with h | h; exact h; exact absurd (hre.mp h) hnr, hce.mpr hc⟩
    · have hr1 := hre.mpr hr
      have ⟨hu, hv⟩ := hends hr1
      have hzu := hz2.2.2 _ hu; have hzub := hz2.2.1 _ hu
      have hzv := hz2.2.2 _ hv; have hzvb := hz2.2.1 _ hv
      exact Or.inr ⟨hr1,
        by rcases hzub with h | h; exact h; exact absurd (hzu.mp h) hnz1,
        by rcases hzvb with h | h; exact h; exact absurd (hzv.mp h) hnz2,
        (l107p_sideWords_getD_eq hu).mpr hs⟩
  · rintro (⟨hr0, hc1⟩ | ⟨hr1, hzu0, hzv0, hs1⟩)
    · exact Or.inl ⟨hce.mp hc1, fun hr => by have := hre.mpr hr; wr_omega⟩
    · have ⟨hu, hv⟩ := hends hr1
      exact Or.inr ⟨hre.mp hr1, he,
        fun hz => by have := (hz2.2.2 _ hu).mpr hz; wr_omega,
        fun hz => by have := (hz2.2.2 _ hv).mpr hz; wr_omega,
        (l107p_sideWords_getD_eq hu).mp hs1⟩

private lemma l107p_ctrE_iff
    (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    {m : ℕ} {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)} {o : Fin κ.openings}
    {regE z2 : List ℕ}
    (hregE : L107RimMaskValid S.graph.m (d.regE m) regE)
    (hz2 : L107RimMaskValid S.graph.n {v | v ∈ Z₂} z2) :
    ∀ e (he : e < S.graph.m), e ∈ d.ctrE m Z₂ side o ↔
      regE.getD e 0 = 1 ∧ ((d.sph o).l107OutCellEPref m (d.sph o).cells.length).getD e 0 = 0 ∧
      z2.getD (S.graph.edge ⟨e, he⟩).1 0 = 0 ∧ z2.getD (S.graph.edge ⟨e, he⟩).2 0 = 0 ∧
      (sideWords S.graph.n side).getD (S.graph.edge ⟨e, he⟩).1 0 = o.1 + 1 := by
  intro e he
  unfold BandSphereData.ctrE
  simp only [Set.mem_ofPred_eq]
  have hre := hregE.2.2 e he
  have hoe := (d.sph o).l107OutCellEPref_getD_full m he
  have hob := l107p_outCellE_bit (d.sph o) m he
  have hends := l107p_regE_ends_lt d hregE e he
  constructor
  · rintro ⟨hr, ⟨_, hnz1, hnz2, hs⟩, hall⟩
    have hr1 := hre.mpr hr
    have ⟨hu, hv⟩ := hends hr1
    have hzu := hz2.2.2 _ hu; have hzub := hz2.2.1 _ hu
    have hzv := hz2.2.2 _ hv; have hzvb := hz2.2.1 _ hv
    refine ⟨hr1, ?_,
      by rcases hzub with h | h; exact h; exact absurd (hzu.mp h) hnz1,
      by rcases hzvb with h | h; exact h; exact absurd (hzv.mp h) hnz2,
      (l107p_sideWords_getD_eq hu).mpr hs⟩
    rcases hob with h0 | h1
    · exact h0
    · obtain ⟨k, houtk, hek⟩ := hoe.mp (by wr_omega)
      exact absurd hek (hall k houtk)
  · rintro ⟨hr1, hoe0, hzu0, hzv0, hs1⟩
    have ⟨hu, hv⟩ := hends hr1
    refine ⟨hre.mp hr1, ⟨he,
      fun hz => by have := (hz2.2.2 _ hu).mpr hz; wr_omega,
      fun hz => by have := (hz2.2.2 _ hv).mpr hz; wr_omega,
      (l107p_sideWords_getD_eq hu).mp hs1⟩,
      fun k houtk hek => hoe.mpr ⟨k, houtk, hek⟩ hoe0⟩

end Bridges

/-! ## 1. `l107ChildBuildOpeningSets` -/

@[expose] public section

/-- Build all opening-`o` vertex/edge sets, inverse maps, `eCtrMask`, `rimS`, `survKs`, `isInt`,
and counts `[vLen, eLen, vcLen, ecLen, nSurv]` into the output buffers of
`l107ChildBuildOpeningSetsSpec`. -/
wram_def l107ChildBuildOpeningSets (rimMasksP scanSurvP holeVP ctrVP holeEP ctrEP : ℕ)
    (nV, nE, m, n, o, gEdgesP, regVP, regEP, coreVP, coreEP, z2P, sideP,
      sphP, outMP, inTopP, vListP, eListP, vCtrP, eCtrP, vInvP, eInvP,
      eCtrMaskP, rimSP, survKsP, isIntP, resP, scrP) {
  p1 := mem[sphP + 2]
  nc := mem[sphP + (p1 + 2)]
  o1 := o + 1
  pOutV := scrP + nV
  pOutE := pOutV + nV
  pBdry := pOutE + nE
  pRes2 := pBdry + nc
  t1 := rimMasksP(m, sphP, scrP, rimSP)
  t2 := scanSurvP(sphP, outMP, inTopP, pOutV, pOutE, survKsP, isIntP, pBdry, pRes2)
  vLen := holeVP(nV, o1, regVP, coreVP, z2P, sideP, vListP, vInvP)
  vcLen := ctrVP(nV, o1, regVP, z2P, sideP, pOutV, scrP, vCtrP)
  eLen := holeEP(nE, o1, gEdgesP, regEP, coreEP, z2P, sideP, eListP, eInvP)
  ecLen := ctrEP(nE, o1, gEdgesP, regEP, pOutE, z2P, sideP, eCtrP, eCtrMaskP)
  nSurv := mem[pRes2]
  mem[resP] := vLen
  mem[resP + 1] := eLen
  mem[resP + 2] := vcLen
  mem[resP + 3] := ecLen
  mem[resP + 4] := nSurv
  return 0
}

end

private lemma l107p_scr_split (pScr nV nE nc scrLen : ℕ) (hle : 2 * nV + nE + nc + 2 ≤ scrLen) :
    Assn.free pScr scrLen =
      Assn.free pScr nV *
      Assn.free (pScr + nV) nV *
      Assn.free (pScr + nV + nV) nE *
      Assn.free (pScr + nV + nV + nE) nc *
      Assn.free (pScr + nV + nV + nE + nc) 2 *
      Assn.free (pScr + nV + nV + nE + nc + 2) (scrLen - (2 * nV + nE + nc + 2)) := by
  have hlen : scrLen = nV + nV + nE + nc + 2 + (scrLen - (2 * nV + nE + nc + 2)) := by wr_omega
  conv_lhs =>
    rw [hlen, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) rfl rfl) (congrArg (Assn.free · _) (by wr_omega)))
    (congrArg (Assn.free · _) (by wr_omega))) (congrArg (Assn.free · _) (by wr_omega)))
    (congrArg (Assn.free · _) (by wr_omega))

private lemma l107p_scr_merge (pScr nV nE nc scrLen : ℕ) (hle : 2 * nV + nE + nc + 2 ≤ scrLen)
    (rimN outV outE bdry : List ℕ) (nSurv nBdry : ℕ)
    (hrimN : rimN.length = nV) (houtV : outV.length = nV) (houtE : outE.length = nE)
    (hbdry_le : bdry.length ≤ nc) :
    Assn.list pScr rimN *
    Assn.list (pScr + nV) outV *
    Assn.list (pScr + nV + nV) outE *
    Assn.list (pScr + nV + nV + nE) bdry *
    Assn.free (pScr + nV + nV + nE + bdry.length) (nc - bdry.length) *
    Assn.list (pScr + nV + nV + nE + nc) [nSurv, nBdry] *
    Assn.free (pScr + nV + nV + nE + nc + 2) (scrLen - (2 * nV + nE + nc + 2)) ≤
      Assn.block pScr scrLen := by
  have h1 : Assn.list pScr rimN ≤ Assn.block pScr nV := Assn.list_le_block hrimN
  have h2 : Assn.list (pScr + nV) outV ≤ Assn.block (pScr + nV) nV := Assn.list_le_block houtV
  have h3 : Assn.list (pScr + nV + nV) outE ≤ Assn.block (pScr + nV + nV) nE :=
    Assn.list_le_block houtE
  have h4 : Assn.list (pScr + nV + nV + nE) bdry *
      Assn.free (pScr + nV + nV + nE + bdry.length) (nc - bdry.length) ≤
      Assn.block (pScr + nV + nV + nE) nc := by
    calc _ ≤ Assn.block (pScr + nV + nV + nE) bdry.length *
            Assn.block (pScr + nV + nV + nE + bdry.length) (nc - bdry.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.free_le_block _ _)
      _ = Assn.block (pScr + nV + nV + nE) (bdry.length + (nc - bdry.length)) :=
          (Assn.block_add _ _ _).symm
      _ = Assn.block (pScr + nV + nV + nE) nc := by congr 1; wr_omega
  have h5 : Assn.list (pScr + nV + nV + nE + nc) [nSurv, nBdry] ≤
      Assn.block (pScr + nV + nV + nE + nc) 2 := Assn.list_le_block rfl
  have h6 : Assn.free (pScr + nV + nV + nE + nc + 2) (scrLen - (2 * nV + nE + nc + 2)) ≤
      Assn.block (pScr + nV + nV + nE + nc + 2) (scrLen - (2 * nV + nE + nc + 2)) :=
    Assn.free_le_block _ _
  calc Assn.list pScr rimN *
        Assn.list (pScr + nV) outV *
        Assn.list (pScr + nV + nV) outE *
        Assn.list (pScr + nV + nV + nE) bdry *
        Assn.free (pScr + nV + nV + nE + bdry.length) (nc - bdry.length) *
        Assn.list (pScr + nV + nV + nE + nc) [nSurv, nBdry] *
        Assn.free (pScr + nV + nV + nE + nc + 2) (scrLen - (2 * nV + nE + nc + 2))
      = Assn.list pScr rimN * Assn.list (pScr + nV) outV * Assn.list (pScr + nV + nV) outE *
        (Assn.list (pScr + nV + nV + nE) bdry *
          Assn.free (pScr + nV + nV + nE + bdry.length) (nc - bdry.length)) *
        Assn.list (pScr + nV + nV + nE + nc) [nSurv, nBdry] *
        Assn.free (pScr + nV + nV + nE + nc + 2) (scrLen - (2 * nV + nE + nc + 2)) := by ac_rfl
    _ ≤ Assn.block pScr nV * Assn.block (pScr + nV) nV * Assn.block (pScr + nV + nV) nE *
        Assn.block (pScr + nV + nV + nE) nc * Assn.block (pScr + nV + nV + nE + nc) 2 *
        Assn.block (pScr + nV + nV + nE + nc + 2) (scrLen - (2 * nV + nE + nc + 2)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3) h4) h5) h6
    _ = Assn.block pScr scrLen := by
      have hlen : scrLen = nV + nV + nE + nc + 2 + (scrLen - (2 * nV + nE + nc + 2)) := by wr_omega
      conv_rhs =>
        rw [hlen, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (congrArg₂ (· * ·) rfl rfl) (congrArg (Assn.block · _) (by wr_omega)))
        (congrArg (Assn.block · _) (by wr_omega))) (congrArg (Assn.block · _) (by wr_omega)))
        (congrArg (Assn.block · _) (by wr_omega))

set_option maxHeartbeats 1200000 in
public theorem l107ChildBuildOpeningSets_meets {w : ℕ} {p : Program}
    {f rimMasksP scanSurvP holeVP ctrVP holeEP ctrEP : ℕ}
    (hp : p.procs[f]? = some (l107ChildBuildOpeningSets rimMasksP scanSurvP holeVP ctrVP holeEP ctrEP))
    (hRim : Meets w p rimMasksP ((l107BuildRimMasksSpec w).withCost fun s _ =>
      l107BuildRimMasksCost s.G.n s.B.M.F))
    (hScan : Meets w p scanSurvP ((l107ScanSurvCellsSpec w).withCost fun s _ =>
      l107ScanSurvCellsCost (s.B.cells.flatMap Cell.encode).length))
    (hHoleV : Meets w p holeVP ((l107BuildHoleVSpec w).withCost fun s _ => l107BuildHoleVCost s.nV))
    (hCtrV : Meets w p ctrVP ((l107BuildCtrVSpec w).withCost fun s _ => l107BuildCtrVCost s.nV))
    (hHoleE : Meets w p holeEP ((l107BuildHoleESpec w).withCost fun s _ => l107BuildHoleECost s.G.m))
    (hCtrE : Meets w p ctrEP ((l107BuildCtrESpec w).withCost fun s _ => l107BuildCtrECost s.G.m)) :
    Meets w p f (l107ChildBuildOpeningSetsSpec w) := by
  sep_enter s with hGval hw2 hkop hnV1 hnE1 hpEdges hpRegV hpRegE hpCoreV hpCoreE hpZ2 hpSide
    hpSph hpOutM hpInTop hpVList hpEList hpVCtr hpECtr hpVInv hpEInv hpECtrM hpRimS
    hpSurv hpIsInt hpRes hpScr
  rcases s with ⟨D, p_, n, S, R, T, hR, arcChoice, s_, C, hN, K, P, c, κ, r, blk, L, Gd,
    gpairs, nG, gap, d, m, q, hmq, Z₂, side, hA, o, outM, inTop,
    houtL, houtIff, houtB, hinL, hinIff, hinB⟩
  dsimp only [l107ChildBuildSetsCost, l107ChildBuildSetsScratch] at *
  let B := d.sph o
  let nV := S.graph.n
  let nE := S.graph.m
  let nc := B.cells.length
  let scrLen := 32 * (nV + nE + B.words.length + 1)
  have hm : m ≤ 3 * n := by wr_omega
  have hplen := B.l107p_parts_length
  have hwlen_ge := l107p_words_len_ge B
  have hw4 : 4 < 2 ^ w := by wr_omega
  have hF_le : 4 * B.M.F + 1 ≤ B.words.length := B.sph_F_le_words
  have hnc_le : 2 * B.cells.length ≤ B.words.length := B.sph_cells_le_words
  have hwords_eq : B.words.length = (d.sph o).words.length := rfl
  have hnV_eq : nV = S.graph.n := rfl
  have hnE_eq : nE = S.graph.m := rfl
  have hnc_eq : nc = B.cells.length := rfl
  have hpScr_end : scrP + S.graph.n + S.graph.n + S.graph.m + B.cells.length + 2 < 2 ^ w := by
    wr_omega
  have henc_le : (B.cells.flatMap Cell.encode).length ≤ B.words.length := by
    have h := B.sph_cells_sum_encode_le_words
    rw [List.length_flatMap]
    have hmap : (List.ofFn fun k : Fin B.cells.length => B.cells[k].encode).map List.length =
        B.cells.map (fun c => c.encode.length) := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    rwa [hmap] at h
  have h1add := (l107p_words_meta_bounds B).2
  have hp1_g := l107p_words_get_start B (i := 1) (by wr_omega)
  have hnc_g := l107p_words_get_nc B
  have hregV := l107p_setMask_valid nV (d.regV m)
  have hregE := l107p_setMask_valid nE (d.regE m)
  have hcoreV := l107p_setMask_valid nV B.coreV
  have hcoreE := l107p_setMask_valid nE B.coreE
  have hz2 := l107p_setMask_valid nV (Z₂ : Set ℕ)
  have hregVL := hregV.1; have hregVB := hregV.2.1
  have hregEL := hregE.1; have hregEB := hregE.2.1
  have hcoreVL := hcoreV.1; have hcoreVB := hcoreV.2.1
  have hcoreEL := hcoreE.1; have hcoreEB := hcoreE.2.1
  have hz2L := hz2.1; have hz2B := hz2.2.1
  have hsideL : (sideWords nV side).length = nV := by simp [sideWords]
  have hscr_ge : 2 * nV + nE + nc + 2 ≤ scrLen := by dsimp only [scrLen]; wr_omega
  sep_apply (l107p_scr_split scrP nV nE nc scrLen hscr_ge)
  sep_step; (try subst p1); rw [hp1_g]
  sep_step; (try subst nc_1); rw [hnc_g]
  sep_step; (try subst o1)
  sep_step; (try subst pOutV)
  sep_step; (try subst pOutE)
  sep_step; (try subst pBdry)
  sep_step; (try subst pRes2)
  -- 1. `l107BuildRimMasks`
  sep_step from (⟨S.graph, n, B, m, hm⟩ : L107RimMasksInput)
  -- 2. `l107ScanSurvCells`
  sep_step from (⟨S.graph, n, B, m, hm, outM, inTop⟩ : L107ScanSurvInput)
  -- 3. `l107BuildHoleV`
  have hV_iff := l107p_holeV_iff d (side := side) hregV hcoreV hz2
  sep_step from (⟨nV, o.1 + 1, setMask nV (d.regV m), setMask nV B.coreV,
    setMask nV (Z₂ : Set ℕ), sideWords nV side, d.holeV m Z₂ side o⟩ : L107HoleVInput)
  -- 4. `l107BuildCtrV`
  have hCV_iff := l107p_ctrV_iff d (side := side) hregV hz2 h_1
  have hrimNL := h_1.1; have hrimNB := h_1.2.1
  have houtV_L : (B.l107OutCellVPref m nc).length = nV := by simp [BandSphere.l107OutCellVPref, nV]
  have houtV_B : ∀ v < nV, (B.l107OutCellVPref m nc).getD v 0 = 0 ∨
      (B.l107OutCellVPref m nc).getD v 0 = 1 := fun v hv => l107p_outCellV_bit B m hv
  sep_step from (⟨nV, o.1 + 1, setMask nV (d.regV m), setMask nV (Z₂ : Set ℕ),
    sideWords nV side, B.l107OutCellVPref m nc, rimN, d.ctrV m Z₂ side o⟩ : L107CtrVInput)
  -- 5. `l107BuildHoleE`
  have hE_iff := l107p_holeE_iff d (side := side) hregE hcoreE hz2
  have hregE_ends := l107p_regE_ends_lt d hregE
  sep_step from (⟨S.graph, o.1 + 1, setMask nE (d.regE m), setMask nE B.coreE,
    setMask nV (Z₂ : Set ℕ), sideWords nV side, d.holeE m Z₂ side o⟩ : L107HoleEInput)
  -- 6. `l107BuildCtrE`
  have hCE_iff := l107p_ctrE_iff d (side := side) (o := o) hregE hz2
  have houtE_L : (B.l107OutCellEPref m nc).length = nE := by simp [BandSphere.l107OutCellEPref, nE]
  have houtE_B : ∀ e < nE, (B.l107OutCellEPref m nc).getD e 0 = 0 ∨
      (B.l107OutCellEPref m nc).getD e 0 = 1 := fun e he => l107p_outCellE_bit B m he
  sep_step from (⟨S.graph, o.1 + 1, setMask nE (d.regE m), B.l107OutCellEPref m nc,
    setMask nV (Z₂ : Set ℕ), sideWords nV side, d.ctrE m Z₂ side o⟩ : L107CtrEInput)
  -- 7. Write 5 counts into `resP`
  have hres5 : Assn.free resP 5 = Assn.list resP [0, 0, 0, 0, 0] := rfl
  sep_apply hres5
  sep_step; (try subst nSurv); simp only [List.getElem_cons_zero]
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- 8. Rewrite boundary cycles, eCtrMask, inv tables, isInt, and merge scratch into
  -- `Assn.block scrP scrLen`
  have hrimS_eq : rimS = setMask nV (d.rimS m o) := by
    have h2' : L107RimMaskValid nV (d.rimS m o) rimS := h_2
    exact l107p_rimMaskValid_eq_setMask h2'
  have heCtrM_eq : mask = setMask nE (d.ctrE m Z₂ side o) := l107p_rimMaskValid_eq_setMask h_3
  rw [hrimS_eq, heCtrM_eq]
  have hsurv_le : (B.l107PeelSurvKs m).length ≤ nc := by
    dsimp only [BandSphere.l107PeelSurvKs, nc]
    exact (List.length_filter_le _ _).trans (by simp)
  have hbdry_len : (B.l107BdryIdxPref m nc).length = (List.map Fin.val (B.l107PeelSurvKs m)).length := by
    rw [B.l107BdryIdxPref_length m nc, B.l107SurvKsPref_full m, List.length_map]
  have hbdry_le : (B.l107BdryIdxPref m nc).length ≤ nc := by
    rw [hbdry_len, List.length_map]; exact hsurv_le
  have hmerge := l107p_scr_merge scrP nV nE nc scrLen hscr_ge
    rimN (B.l107OutCellVPref m nc) (B.l107OutCellEPref m nc) (B.l107BdryIdxPref m nc)
    (List.map Fin.val (B.l107PeelSurvKs m)).length
    (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length
    h_1.1 houtV_L houtE_L hbdry_le
  rw [hbdry_len] at hmerge
  sep_apply hmerge
  sep_apply (show Assn.block scrP scrLen =
    Assn.block scrP (l107ChildBuildSetsScratch nV nE B.words.length) from rfl)
  sep_apply (show Assn.list vInvP (l107ChildInvTable nV (l107ChildSetList nV (d.holeV m Z₂ side o))) =
    Assn.list vInvP (List.ofFn fun v : Fin nV => l107ChildVInv (l107ChildSetList nV (d.holeV m Z₂ side o)) v.1) from rfl)
  sep_apply (show Assn.list eInvP (l107ChildInvTable S.graph.m (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))) =
    Assn.list eInvP (List.ofFn fun e : Fin nE => l107ChildEInv (l107ChildSetList nE (d.holeE m Z₂ side o)) e.1) from rfl)
  have hisInt_len : (List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length =>
      (B.l107PeelIsInt m hm j).toNat).length = (B.l107PeelSurvKs m).length := by
    simp [BandSphere.l107PeelOrdCells_length]
  simp only [List.length_map, List.set_cons_zero, List.set_cons_succ]
  rw [hvLen, heLen, hvcLen, hecLen]
  sep_apply (show Assn.free (isIntP + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) =
    Assn.free (isIntP + (List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length =>
      (B.l107PeelIsInt m hm j).toNat).length)
      (B.cells.length - (List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length =>
        (B.l107PeelIsInt m hm j).toNat).length) by rw [hisInt_len])
  dsimp only [l107BuildRimMasksCost, l107ScanSurvCellsCost, l107BuildHoleVCost, l107BuildCtrVCost,
    l107BuildHoleECost, l107BuildCtrECost]
  sep_step

end MinorDecomp
