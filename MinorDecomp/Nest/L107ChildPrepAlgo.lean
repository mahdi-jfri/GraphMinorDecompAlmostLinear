module

public import MinorDecomp.Nest.L107ChildPrepSets
public import MinorDecomp.Nest.L107ChildPrepSpecs
import MinorDecomp.Wram.PackAtom
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The Opening-Set Procedure (`L107ChildPrepAlgo`)

Verified deterministic Word-RAM procedure `l107ChildBuildOpeningSets` implementing the kind-generic
contract `l107ChildBuildOpeningSetsSpec w` (`MinorDecomp/Nest/L107ChildPrepSpecs.lean`) for
every `κ : BandKind` and every level `m` with `m + q = 3 * n`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Wram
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

private def stmtDrop : ℕ → Stmt → Stmt
  | 0, s => s
  | n + 1, .seq _ t => stmtDrop n t
  | _ + 1, s => s

private def prepAlgoNames : List String :=
  ["nV", "nE", "m", "n", "o", "gEdgesP", "regVP", "regEP", "coreVP", "coreEP", "z2P", "sideP",
   "sphP", "outMP", "inTopP", "vListP", "eListP", "vCtrP", "eCtrP", "vInvP", "eInvP",
   "eCtrMaskP", "rimSP", "survKsP", "isIntP", "resP", "scrP",
   "p1", "nc", "o1", "pOutV", "pOutE", "pBdry", "pRes2", "t1", "t2",
   "vLen", "vcLen", "eLen", "ecLen", "nSurv"]

private theorem se_heap_eq' {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hh : Hs.prod = Hs'.prod) (hse : SE w p names l c Hs' s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at hse ⊢; rwa [hh]

private theorem perm_prep_init {aGE aRV aRE aCV aCE aZ2 aSide aSph aOutM aInTop
    aVL aEL aVC aEC aVI aEI aECM aRS aSK aII aRes aS0 aS1 aS2 aS3 aS4 aS5 : Assn} :
    aGE * (aRV * (aRE * (aCV * (aCE * (aZ2 * (aSide * (aSph * (aOutM * (aInTop *
    (aVL * (aEL * (aVC * (aEC * (aVI * (aEI * (aECM * (aRS * (aSK * (aII * (aRes *
    ((aS0 * aS1 * aS2 * aS3 * aS4 * aS5) * 1))))))))))))))))))))) =
    aSph * ((aS0 * aRS * (aOutM * aInTop * aS1 * aS2 * aSK * aII * aS3 * aS4) *
      (aRV * aCV * aZ2 * aSide * aVL * aVI) * (aGE * aRE * aCE * aEL * aVC * aEC * aEI * aECM * aRes * aS5)) * 1) := by
  ac_rfl

private theorem perm_prep_c1 {aSph aS0 aRS R1 R2 R3 : Assn} :
    aSph * ((aS0 * aRS * R1 * R2 * R3) * 1) =
    aSph * (aS0 * (aRS * ((R1 * R2 * R3) * 1))) := by ac_rfl

private theorem perm_prep_c2 {aSph aS0 aRS aOutM aInTop aS1 aS2 aSK aII aS3 aS4 R2 R3 : Assn} :
    ((aOutM * aInTop * aS1 * aS2 * aSK * aII * aS3 * aS4) * R2 * R3) * (aSph * (aS0 * (aRS * 1))) =
    aSph * (aOutM * (aInTop * (aS1 * (aS2 * (aSK * (aII * (aS3 * (aS4 * ((aS0 * aRS * R2 * R3) * 1))))))))) := by ac_rfl

private theorem perm_prep_c3 {aSph aOutM aInTop aS1 aS2 aSK aSKf aII aIIf aS3 aS3f aS4
    aS0 aRS aRV aCV aZ2 aSide aVL aVI R3 : Assn} :
    (aS0 * aRS * (aRV * aCV * aZ2 * aSide * aVL * aVI) * R3) *
      (aSph * (aOutM * (aInTop * (aS1 * (aS2 * (aSK * (aSKf * (aII * (aIIf * (aS3 * (aS3f * (aS4 * 1)))))))))))) =
    aRV * (aCV * (aZ2 * (aSide * (aVL * (aVI * ((aSph * aOutM * aInTop * aS0 * aRS * aS1 * aS2 *
      aSK * aSKf * aII * aIIf * aS3 * aS3f * aS4 * R3) * 1)))))) := by ac_rfl

private theorem perm_prep_c4 {aRV aCV aZ2 aSide aVL aVLf aVI aSph aOutM aInTop aS0 aRS aS1 aS2
    aSK aSKf aII aIIf aS3 aS3f aS4 aGE aRE aCE aEL aVC aEC aEI aECM aRes aS5 : Assn} :
    (aSph * aOutM * aInTop * aS0 * aRS * aS1 * aS2 * aSK * aSKf * aII * aIIf * aS3 * aS3f * aS4 *
      (aGE * aRE * aCE * aEL * aVC * aEC * aEI * aECM * aRes * aS5)) *
      (aRV * (aCV * (aZ2 * (aSide * (aVL * (aVLf * (aVI * 1))))))) =
    aRV * (aZ2 * (aSide * (aS1 * (aS0 * (aVC *
      ((aGE * aRE * aCE * aEL * aEI * (aS2 * aEC * aECM) * (aS4 * aRes) *
        (aSph * aOutM * aInTop * aCV * aVL * aVLf * aVI * aRS * aSK * aSKf * aII * aIIf * aS3 * aS3f * aS5)) * 1)))))) := by ac_rfl

private theorem perm_prep_c5 {aRV aZ2 aSide aS1 aS0 aVC aVCf aGE aRE aCE aEL aEI R1 R2 R3 : Assn} :
    (aGE * aRE * aCE * aEL * aEI * R1 * R2 * R3) * (aRV * (aZ2 * (aSide * (aS1 * (aS0 * (aVC * (aVCf * 1))))))) =
    aGE * (aRE * (aCE * (aZ2 * (aSide * (aEL * (aEI * ((aRV * aS0 * aS1 * aVC * aVCf * R1 * R2 * R3) * 1))))))) := by ac_rfl

private theorem perm_prep_c6 {aGE aRE aCE aZ2 aSide aEL aELf aEI aRV aS0 aS1 aVC aVCf aS2 aEC aECM R2 R3 : Assn} :
    (aRV * aS0 * aS1 * aVC * aVCf * (aS2 * aEC * aECM) * R2 * R3) *
      (aGE * (aRE * (aCE * (aZ2 * (aSide * (aEL * (aELf * (aEI * 1)))))))) =
    aGE * (aRE * (aS2 * (aZ2 * (aSide * (aEC * (aECM *
      ((aCE * aEL * aELf * aEI * aRV * aS0 * aS1 * aVC * aVCf * R2 * R3) * 1))))))) := by ac_rfl

private theorem perm_prep_res {aGE aRE aS2 aZ2 aSide aEC aECf aECM aCE aEL aELf aEI aRV aS0 aS1 aVC aVCf aS4 aRes R3 : Assn} :
    (aCE * aEL * aELf * aEI * aRV * aS0 * aS1 * aVC * aVCf * (aS4 * aRes) * R3) *
      (aGE * (aRE * (aS2 * (aZ2 * (aSide * (aEC * (aECf * (aECM * 1)))))))) =
    aS4 * (aRes *
      ((aGE * aRV * aRE * aCE * aZ2 * aSide * aEL * aELf * aVC * aVCf * aEC * aECf * aEI * aECM *
        (aS0 * aS1 * aS2) * R3) * 1)) := by ac_rfl

private theorem perm_prep_post {aS4 aRes aGE aRV aRE aCE aZ2 aSide aEL aELf aVC aVCf aEC aECf aEI aECM
    aS0 aS1 aS2 aSph aOutM aInTop aCV aVL aVLf aVI aRS aSK aSKf aII aIIf aS3 aS3f aS5 : Assn} :
    aS4 * (aRes *
      ((aGE * aRV * aRE * aCE * aZ2 * aSide * aEL * aELf * aVC * aVCf * aEC * aECf * aEI * aECM *
        (aS0 * aS1 * aS2) *
        (aSph * aOutM * aInTop * aCV * aVL * aVLf * aVI * aRS * aSK * aSKf * aII * aIIf * aS3 * aS3f * aS5)) * 1)) =
    aGE * aRV * aRE * aCV * aCE * aZ2 * aSide * aSph * aOutM * aInTop *
      aVL * aVLf * aEL * aELf * aVC * aVCf * aEC * aECf * aVI * aEI * aECM * aRS *
      aSK * aSKf * aII * aIIf * aRes * (aS0 * aS1 * aS2 * aS3 * aS3f * aS4 * aS5) := by ac_rfl

private theorem buildSetsPlain_tail {w : ℕ} {p : Program}
    {rimMasksP scanSurvP holeVP ctrVP holeEP ctrEP : ℕ}
    (hCtrV : Meets w p ctrVP ((l107BuildCtrVSpec w).withCost fun s _ => l107BuildCtrVCost s.nV))
    (hHoleE : Meets w p holeEP ((l107BuildHoleESpec w).withCost fun s _ => l107BuildHoleECost s.G.m))
    (hCtrE : Meets w p ctrEP ((l107BuildCtrESpec w).withCost fun s _ => l107BuildCtrECost s.G.m))
    (G : Graph) (n m o : ℕ) (hm : m ≤ 3 * n) (B : BandSphere G n)
    (regV regE coreV coreE z2 side outM inTop rimN : List ℕ)
    (holeV ctrV holeE ctrE : Set ℕ)
    (gEdgesP regVP regEP coreVP coreEP z2P sideP sphP outMP inTopP
     vListP eListP vCtrP eCtrP vInvP eInvP eCtrMaskP rimSP survKsP isIntP resP scrP t1 t2 : ℕ)
    (_hGval : G.IsValid) (hw2 : 2 < 2 ^ w) (_ho1W : o + 1 < 2 ^ w)
    (_hnV1 : G.n + 1 < 2 ^ w) (_hnE1 : G.m + 1 < 2 ^ w)
    (hpEdges : gEdgesP + 2 * G.m < 2 ^ w) (hpRegV : regVP + G.n < 2 ^ w) (hpRegE : regEP + G.m < 2 ^ w)
    (hpCoreE : coreEP + G.m < 2 ^ w) (hpZ2 : z2P + G.n < 2 ^ w) (hpSide : sideP + G.n < 2 ^ w)
    (hpEList : eListP + G.m < 2 ^ w) (hpVCtr : vCtrP + G.n < 2 ^ w) (hpECtr : eCtrP + G.m < 2 ^ w)
    (hpEInv : eInvP + G.m < 2 ^ w) (hpECtrM : eCtrMaskP + G.m < 2 ^ w)
    (hpRes : resP + 5 < 2 ^ w) (hpScr : scrP + l107ChildBuildSetsScratch G.n G.m B.words.length < 2 ^ w)
    (hregVL : regV.length = G.n) (hregVB : ∀ v < G.n, regV.getD v 0 = 0 ∨ regV.getD v 0 = 1)
    (hregEL : regE.length = G.m) (hregEB : ∀ e < G.m, regE.getD e 0 = 0 ∨ regE.getD e 0 = 1)
    (hcoreEL : coreE.length = G.m) (hcoreEB : ∀ e < G.m, coreE.getD e 0 = 0 ∨ coreE.getD e 0 = 1)
    (hz2L : z2.length = G.n) (hz2B : ∀ v < G.n, z2.getD v 0 = 0 ∨ z2.getD v 0 = 1)
    (hsideL : side.length = G.n)
    (hrimN : L107RimMaskValid G.n (B.rimN m) rimN)
    (hCV_iff : ∀ v < G.n, v ∈ ctrV ↔ regV.getD v 0 = 1 ∧ z2.getD v 0 = 0 ∧ side.getD v 0 = o + 1 ∧
      ((B.l107OutCellVPref m B.cells.length).getD v 0 = 0 ∨ rimN.getD v 0 = 1))
    (hE_iff : ∀ e (he : e < G.m), e ∈ holeE ↔ (regE.getD e 0 = 0 ∧ coreE.getD e 0 = 1) ∨
      (regE.getD e 0 = 1 ∧ z2.getD (G.edge ⟨e, he⟩).1 0 = 0 ∧ z2.getD (G.edge ⟨e, he⟩).2 0 = 0 ∧
        side.getD (G.edge ⟨e, he⟩).1 0 = o + 1))
    (hregE_ends : ∀ e (he : e < G.m), regE.getD e 0 = 1 → (G.edge ⟨e, he⟩).1 < G.n ∧ (G.edge ⟨e, he⟩).2 < G.n)
    (hCE_iff : ∀ e (he : e < G.m), e ∈ ctrE ↔ regE.getD e 0 = 1 ∧
      (B.l107OutCellEPref m B.cells.length).getD e 0 = 0 ∧
      z2.getD (G.edge ⟨e, he⟩).1 0 = 0 ∧ z2.getD (G.edge ⟨e, he⟩).2 0 = 0 ∧
      side.getD (G.edge ⟨e, he⟩).1 0 = o + 1)
    (rimS_set : Set ℕ) (rimS_l : List ℕ) (hrimS_eq : rimS_l = setMask G.n rimS_set)
    (c : ℤ) (hc : (l107BuildCtrVCost G.n + l107BuildHoleECost G.m + l107BuildCtrECost G.m + 100 : ℕ) ≤ c)
    (F3 : Assn)
    (hF3 : Assn.list sphP B.words * Assn.list outMP outM * Assn.list inTopP inTop *
      Assn.list scrP rimN * Assn.list rimSP rimS_l *
      Assn.list (scrP + G.n) (B.l107OutCellVPref m B.cells.length) *
      Assn.list (scrP + G.n + G.n) (B.l107OutCellEPref m B.cells.length) *
      Assn.list survKsP ((B.l107PeelSurvKs m).map Fin.val) *
      Assn.free (survKsP + ((B.l107PeelSurvKs m).map Fin.val).length) (B.cells.length - ((B.l107PeelSurvKs m).map Fin.val).length) *
      Assn.list isIntP (List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length => (B.l107PeelIsInt m hm j).toNat) *
      Assn.free (isIntP + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
      Assn.list (scrP + G.n + G.n + G.m) (B.l107BdryIdxPref m B.cells.length) *
      Assn.free (scrP + G.n + G.n + G.m + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
      Assn.list (scrP + G.n + G.n + G.m + B.cells.length)
        [((B.l107PeelSurvKs m).map Fin.val).length, (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length] *
      (Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]) * Assn.list regEP regE *
       Assn.list coreEP coreE * Assn.free eListP G.m * Assn.free vCtrP G.n * Assn.free eCtrP G.m *
       Assn.free eInvP G.m * Assn.free eCtrMaskP G.m * Assn.free resP 5 *
       Assn.free (scrP + G.n + G.n + G.m + B.cells.length + 2)
         (l107ChildBuildSetsScratch G.n G.m B.words.length - (2 * G.n + G.m + B.cells.length + 2))) = packAssn F3)
    (Q : Outcome → Regs → Assn)
    (hQ : ∀ r,
      let vList := l107ChildSetList G.n holeV
      let eList := l107ChildSetList G.m holeE
      let V_ctr := setList G.n ctrV
      let E_ctr := setList G.m ctrE
      let survKs := B.l107PeelSurvKs m
      let isIntW := List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length => (B.l107PeelIsInt m hm j).toNat
      Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]) *
      Assn.list regVP regV * Assn.list regEP regE *
      Assn.list coreVP coreV * Assn.list coreEP coreE *
      Assn.list z2P z2 * Assn.list sideP side *
      Assn.list sphP B.words * Assn.list outMP outM * Assn.list inTopP inTop *
      Assn.list vListP vList * Assn.free (vListP + vList.length) (G.n - vList.length) *
      Assn.list eListP eList * Assn.free (eListP + eList.length) (G.m - eList.length) *
      Assn.list vCtrP V_ctr * Assn.free (vCtrP + V_ctr.length) (G.n - V_ctr.length) *
      Assn.list eCtrP E_ctr * Assn.free (eCtrP + E_ctr.length) (G.m - E_ctr.length) *
      Assn.list vInvP (List.ofFn fun v : Fin G.n => l107ChildVInv vList v.1) *
      Assn.list eInvP (List.ofFn fun e : Fin G.m => l107ChildEInv eList e.1) *
      Assn.list eCtrMaskP (setMask G.m ctrE) * Assn.list rimSP (setMask G.n rimS_set) *
      Assn.list survKsP (survKs.map Fin.val) * Assn.free (survKsP + survKs.length) (B.cells.length - survKs.length) *
      Assn.list isIntP isIntW * Assn.free (isIntP + isIntW.length) (B.cells.length - isIntW.length) *
      Assn.list resP [vList.length, eList.length, V_ctr.length, E_ctr.length, survKs.length] *
      Assn.block scrP (l107ChildBuildSetsScratch G.n G.m B.words.length) ≤ Q (.returned 0) r) :
    SE w p prepAlgoNames
      [G.n, G.m, m, n, o, gEdgesP, regVP, regEP, coreVP, coreEP, z2P, sideP,
       sphP, outMP, inTopP, vListP, eListP, vCtrP, eCtrP, vInvP, eInvP,
       eCtrMaskP, rimSP, survKsP, isIntP, resP, scrP,
       partStart B.parts 1, B.cells.length, o + 1, scrP + G.n, scrP + G.n + G.n,
       scrP + G.n + G.n + G.m, scrP + G.n + G.n + G.m + B.cells.length,
       t1, t2, (l107ChildSetList G.n holeV).length, 0, 0, 0, 0]
      c
      [packAssn F3,
       Assn.list regVP regV, Assn.list coreVP coreV, Assn.list z2P z2, Assn.list sideP side,
       Assn.list vListP (l107ChildSetList G.n holeV),
       Assn.free (vListP + (l107ChildSetList G.n holeV).length) (G.n - (l107ChildSetList G.n holeV).length),
       Assn.list vInvP (l107ChildInvTable G.n (l107ChildSetList G.n holeV))]
      (stmtDrop 10 (l107ChildBuildOpeningSets rimMasksP scanSurvP holeVP ctrVP holeEP ctrEP)) Q := by
  dsimp only [stmtDrop, l107ChildBuildOpeningSets]
  have hnc_le : 2 * B.cells.length ≤ B.words.length := B.sph_cells_le_words
  have hscr_ge : 2 * G.n + G.m + B.cells.length + 2 ≤ l107ChildBuildSetsScratch G.n G.m B.words.length := by
    unfold l107ChildBuildSetsScratch; wr_omega
  have hpScr_end : scrP + G.n + G.n + G.m + B.cells.length + 2 < 2 ^ w := by
    unfold l107ChildBuildSetsScratch at hpScr; wr_omega
  have hrimNL := hrimN.1; have hrimNB := hrimN.2.1
  have houtV_L : (B.l107OutCellVPref m B.cells.length).length = G.n := by simp [BandSphere.l107OutCellVPref]
  have houtV_B : ∀ v < G.n, (B.l107OutCellVPref m B.cells.length).getD v 0 = 0 ∨
      (B.l107OutCellVPref m B.cells.length).getD v 0 = 1 := fun v hv => l107p_outCellV_bit B m hv
  have houtE_L : (B.l107OutCellEPref m B.cells.length).length = G.m := by simp [BandSphere.l107OutCellEPref]
  have houtE_B : ∀ e < G.m, (B.l107OutCellEPref m B.cells.length).getD e 0 = 0 ∨
      (B.l107OutCellEPref m B.cells.length).getD e 0 = 1 := fun e he => l107p_outCellE_bit B m he
  -- Call 4: `ctrVP` (7 atoms!)
  obtain ⟨F4, hF4⟩ := pack_exists
    (Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]) * Assn.list regEP regE *
     Assn.list coreEP coreE * Assn.free eListP G.m * Assn.free eInvP G.m *
     (Assn.list (scrP + G.n + G.n) (B.l107OutCellEPref m B.cells.length) * Assn.free eCtrP G.m * Assn.free eCtrMaskP G.m) *
     (Assn.list (scrP + G.n + G.n + G.m + B.cells.length)
       [((B.l107PeelSurvKs m).map Fin.val).length, (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length] *
      Assn.free resP 5) *
     (Assn.list sphP B.words * Assn.list outMP outM * Assn.list inTopP inTop * Assn.list coreVP coreV *
      Assn.list vListP (l107ChildSetList G.n holeV) *
      Assn.free (vListP + (l107ChildSetList G.n holeV).length) (G.n - (l107ChildSetList G.n holeV).length) *
      Assn.list vInvP (l107ChildInvTable G.n (l107ChildSetList G.n holeV)) * Assn.list rimSP rimS_l *
      Assn.list survKsP ((B.l107PeelSurvKs m).map Fin.val) *
      Assn.free (survKsP + ((B.l107PeelSurvKs m).map Fin.val).length) (B.cells.length - ((B.l107PeelSurvKs m).map Fin.val).length) *
      Assn.list isIntP (List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length => (B.l107PeelIsInt m hm j).toNat) *
      Assn.free (isIntP + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
      Assn.list (scrP + G.n + G.n + G.m) (B.l107BdryIdxPref m B.cells.length) *
      Assn.free (scrP + G.n + G.n + G.m + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
      Assn.free (scrP + G.n + G.n + G.m + B.cells.length + 2)
        (l107ChildBuildSetsScratch G.n G.m B.words.length - (2 * G.n + G.m + B.cells.length + 2))))
  refine se_heap_eq' (Hs' :=
    [Assn.list regVP regV, Assn.list z2P z2, Assn.list sideP side,
     Assn.list (scrP + G.n) (B.l107OutCellVPref m B.cells.length),
     Assn.list scrP rimN, Assn.free vCtrP G.n, packAssn F4])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF3, ← hF4, perm_prep_c4]) ?_
  sep_step from (⟨G.n, o + 1, regV, z2, side, B.l107OutCellVPref m B.cells.length, rimN, ctrV⟩ : L107CtrVInput)
  -- Call 5: `holeEP` (8 atoms!)
  obtain ⟨F5, hF5⟩ := pack_exists
    (Assn.list regVP regV * Assn.list scrP rimN *
     Assn.list (scrP + G.n) (B.l107OutCellVPref m B.cells.length) *
     Assn.list vCtrP (setList G.n ctrV) * Assn.free (vCtrP + (setList G.n ctrV).length) (G.n - (setList G.n ctrV).length) *
     (Assn.list (scrP + G.n + G.n) (B.l107OutCellEPref m B.cells.length) * Assn.free eCtrP G.m * Assn.free eCtrMaskP G.m) *
     (Assn.list (scrP + G.n + G.n + G.m + B.cells.length)
       [((B.l107PeelSurvKs m).map Fin.val).length, (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length] *
      Assn.free resP 5) *
     (Assn.list sphP B.words * Assn.list outMP outM * Assn.list inTopP inTop * Assn.list coreVP coreV *
      Assn.list vListP (l107ChildSetList G.n holeV) *
      Assn.free (vListP + (l107ChildSetList G.n holeV).length) (G.n - (l107ChildSetList G.n holeV).length) *
      Assn.list vInvP (l107ChildInvTable G.n (l107ChildSetList G.n holeV)) * Assn.list rimSP rimS_l *
      Assn.list survKsP ((B.l107PeelSurvKs m).map Fin.val) *
      Assn.free (survKsP + ((B.l107PeelSurvKs m).map Fin.val).length) (B.cells.length - ((B.l107PeelSurvKs m).map Fin.val).length) *
      Assn.list isIntP (List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length => (B.l107PeelIsInt m hm j).toNat) *
      Assn.free (isIntP + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
      Assn.list (scrP + G.n + G.n + G.m) (B.l107BdryIdxPref m B.cells.length) *
      Assn.free (scrP + G.n + G.n + G.m + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
      Assn.free (scrP + G.n + G.n + G.m + B.cells.length + 2)
        (l107ChildBuildSetsScratch G.n G.m B.words.length - (2 * G.n + G.m + B.cells.length + 2))))
  refine se_heap_eq' (Hs' :=
    [Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]), Assn.list regEP regE, Assn.list coreEP coreE,
     Assn.list z2P z2, Assn.list sideP side, Assn.free eListP G.m, Assn.free eInvP G.m, packAssn F5])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF4, ← hF5, perm_prep_c5]) ?_
  sep_step from (⟨G, o + 1, regE, coreE, z2, side, holeE⟩ : L107HoleEInput)
  -- Call 6: `ctrEP` (8 atoms!)
  obtain ⟨F6, hF6⟩ := pack_exists
    (Assn.list coreEP coreE * Assn.list eListP (l107ChildSetList G.m holeE) *
     Assn.free (eListP + (l107ChildSetList G.m holeE).length) (G.m - (l107ChildSetList G.m holeE).length) *
     Assn.list eInvP (l107ChildInvTable G.m (l107ChildSetList G.m holeE)) *
     Assn.list regVP regV * Assn.list scrP rimN *
     Assn.list (scrP + G.n) (B.l107OutCellVPref m B.cells.length) *
     Assn.list vCtrP (setList G.n ctrV) * Assn.free (vCtrP + (setList G.n ctrV).length) (G.n - (setList G.n ctrV).length) *
     (Assn.list (scrP + G.n + G.n + G.m + B.cells.length)
       [((B.l107PeelSurvKs m).map Fin.val).length, (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length] *
      Assn.free resP 5) *
     (Assn.list sphP B.words * Assn.list outMP outM * Assn.list inTopP inTop * Assn.list coreVP coreV *
      Assn.list vListP (l107ChildSetList G.n holeV) *
      Assn.free (vListP + (l107ChildSetList G.n holeV).length) (G.n - (l107ChildSetList G.n holeV).length) *
      Assn.list vInvP (l107ChildInvTable G.n (l107ChildSetList G.n holeV)) * Assn.list rimSP rimS_l *
      Assn.list survKsP ((B.l107PeelSurvKs m).map Fin.val) *
      Assn.free (survKsP + ((B.l107PeelSurvKs m).map Fin.val).length) (B.cells.length - ((B.l107PeelSurvKs m).map Fin.val).length) *
      Assn.list isIntP (List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length => (B.l107PeelIsInt m hm j).toNat) *
      Assn.free (isIntP + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
      Assn.list (scrP + G.n + G.n + G.m) (B.l107BdryIdxPref m B.cells.length) *
      Assn.free (scrP + G.n + G.n + G.m + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
      Assn.free (scrP + G.n + G.n + G.m + B.cells.length + 2)
        (l107ChildBuildSetsScratch G.n G.m B.words.length - (2 * G.n + G.m + B.cells.length + 2))))
  refine se_heap_eq' (Hs' :=
    [Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]), Assn.list regEP regE,
     Assn.list (scrP + G.n + G.n) (B.l107OutCellEPref m B.cells.length),
     Assn.list z2P z2, Assn.list sideP side, Assn.free eCtrP G.m, Assn.free eCtrMaskP G.m, packAssn F6])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF5, ← hF6, perm_prep_c6]) ?_
  sep_step from (⟨G, o + 1, regE, B.l107OutCellEPref m B.cells.length, z2, side, ctrE⟩ : L107CtrEInput)
  -- 6 scalar/store steps on 3 atoms!
  obtain ⟨F7, hF7⟩ := pack_exists
    (Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]) * Assn.list regVP regV * Assn.list regEP regE *
     Assn.list coreEP coreE * Assn.list z2P z2 * Assn.list sideP side *
     Assn.list eListP (l107ChildSetList G.m holeE) *
     Assn.free (eListP + (l107ChildSetList G.m holeE).length) (G.m - (l107ChildSetList G.m holeE).length) *
     Assn.list vCtrP (setList G.n ctrV) * Assn.free (vCtrP + (setList G.n ctrV).length) (G.n - (setList G.n ctrV).length) *
     Assn.list eCtrP (setList G.m ctrE) * Assn.free (eCtrP + (setList G.m ctrE).length) (G.m - (setList G.m ctrE).length) *
     Assn.list eInvP (l107ChildInvTable G.m (l107ChildSetList G.m holeE)) * Assn.list eCtrMaskP mask *
     (Assn.list scrP rimN * Assn.list (scrP + G.n) (B.l107OutCellVPref m B.cells.length) *
      Assn.list (scrP + G.n + G.n) (B.l107OutCellEPref m B.cells.length)) *
     (Assn.list sphP B.words * Assn.list outMP outM * Assn.list inTopP inTop * Assn.list coreVP coreV *
      Assn.list vListP (l107ChildSetList G.n holeV) *
      Assn.free (vListP + (l107ChildSetList G.n holeV).length) (G.n - (l107ChildSetList G.n holeV).length) *
      Assn.list vInvP (l107ChildInvTable G.n (l107ChildSetList G.n holeV)) * Assn.list rimSP rimS_l *
      Assn.list survKsP ((B.l107PeelSurvKs m).map Fin.val) *
      Assn.free (survKsP + ((B.l107PeelSurvKs m).map Fin.val).length) (B.cells.length - ((B.l107PeelSurvKs m).map Fin.val).length) *
      Assn.list isIntP (List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length => (B.l107PeelIsInt m hm j).toNat) *
      Assn.free (isIntP + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
      Assn.list (scrP + G.n + G.n + G.m) (B.l107BdryIdxPref m B.cells.length) *
      Assn.free (scrP + G.n + G.n + G.m + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
      Assn.free (scrP + G.n + G.n + G.m + B.cells.length + 2)
        (l107ChildBuildSetsScratch G.n G.m B.words.length - (2 * G.n + G.m + B.cells.length + 2))))
  refine se_heap_eq' (Hs' :=
    [Assn.list (scrP + G.n + G.n + G.m + B.cells.length)
       [((B.l107PeelSurvKs m).map Fin.val).length, (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length],
     Assn.list resP [0, 0, 0, 0, 0], packAssn F7])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF6, ← hF7, perm_prep_res]; rfl) ?_
  sep_step; subst nSurv; simp only [List.getElem_cons_zero]
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.length_map, List.set_cons_zero, List.set_cons_succ]
  rw [heLen, hvcLen, hecLen]
  -- Return 0 via `SE.ret`!
  refine SE.ret (v := 0) (EvalsTo.const (by wr_omega)) (n := 2) rfl
    (c' := c - 66 - ↑(l107BuildCtrVCost G.n) - ↑(l107BuildHoleECost G.m) - ↑(l107BuildCtrECost G.m))
    (by ring) ?_
  simp only [List.prod_cons, List.prod_nil]
  rw [← hF7, perm_prep_post, mul_comm ($ _)]
  have hc_nn : (0 : ℤ) ≤ c - 66 - ↑(l107BuildCtrVCost G.n) - ↑(l107BuildHoleECost G.m) - ↑(l107BuildCtrECost G.m) := by
    wr_omega
  have heCtrM_eq : mask = setMask G.m ctrE := l107p_rimMaskValid_eq_setMask h_1
  have hsurv_le : (B.l107PeelSurvKs m).length ≤ B.cells.length := by
    dsimp only [BandSphere.l107PeelSurvKs]; exact (List.length_filter_le _ _).trans (by simp)
  have hbdry_len : (B.l107BdryIdxPref m B.cells.length).length = ((B.l107PeelSurvKs m).map Fin.val).length := by
    rw [B.l107BdryIdxPref_length m B.cells.length, B.l107SurvKsPref_full m, List.length_map]
  have hmerge := l107p_scr_merge scrP G.n G.m B.cells.length (l107ChildBuildSetsScratch G.n G.m B.words.length)
    hscr_ge rimN (B.l107OutCellVPref m B.cells.length) (B.l107OutCellEPref m B.cells.length)
    (B.l107BdryIdxPref m B.cells.length) ((B.l107PeelSurvKs m).map Fin.val).length
    (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length
    hrimNL houtV_L houtE_L (by rw [hbdry_len, List.length_map]; exact hsurv_le)
  rw [hbdry_len, List.length_map] at hmerge
  have hisInt_len : (List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length => (B.l107PeelIsInt m hm j).toNat).length =
      (B.l107PeelSurvKs m).length := by simp [BandSphere.l107PeelOrdCells_length]
  rw [heCtrM_eq, hrimS_eq, List.length_map]
  have hQ' := fun r => by have h := hQ r; dsimp only at h; rwa [hisInt_len] at h
  exact le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hmerge) (Assn.noDebt_credits hc_nn))
    (Assn.mul_le_mul_of_le (hQ' _) le_rfl)

private theorem buildSetsPlain {w : ℕ} {p : Program}
    {rimMasksP scanSurvP holeVP ctrVP holeEP ctrEP : ℕ}
    (hRim : Meets w p rimMasksP ((l107BuildRimMasksSpec w).withCost fun s _ =>
      l107BuildRimMasksCost s.G.n s.B.M.F))
    (hScan : Meets w p scanSurvP ((l107ScanSurvCellsSpec w).withCost fun s _ =>
      l107ScanSurvCellsCost (s.B.cells.flatMap Cell.encode).length))
    (hHoleV : Meets w p holeVP ((l107BuildHoleVSpec w).withCost fun s _ => l107BuildHoleVCost s.nV))
    (hCtrV : Meets w p ctrVP ((l107BuildCtrVSpec w).withCost fun s _ => l107BuildCtrVCost s.nV))
    (hHoleE : Meets w p holeEP ((l107BuildHoleESpec w).withCost fun s _ => l107BuildHoleECost s.G.m))
    (hCtrE : Meets w p ctrEP ((l107BuildCtrESpec w).withCost fun s _ => l107BuildCtrECost s.G.m))
    (G : Graph) (n m o : ℕ) (hm : m ≤ 3 * n) (B : BandSphere G n)
    (regV regE coreV coreE z2 side outM inTop : List ℕ)
    (holeV ctrV holeE ctrE : Set ℕ)
    (gEdgesP regVP regEP coreVP coreEP z2P sideP sphP outMP inTopP
     vListP eListP vCtrP eCtrP vInvP eInvP eCtrMaskP rimSP survKsP isIntP resP scrP : ℕ)
    (hGval : G.IsValid) (hw2 : 2 < 2 ^ w) (ho1W : o + 1 < 2 ^ w)
    (hnV1 : G.n + 1 < 2 ^ w) (hnE1 : G.m + 1 < 2 ^ w)
    (hpEdges : gEdgesP + 2 * G.m < 2 ^ w)
    (hpRegV : regVP + G.n < 2 ^ w) (hpRegE : regEP + G.m < 2 ^ w)
    (hpCoreV : coreVP + G.n < 2 ^ w) (hpCoreE : coreEP + G.m < 2 ^ w)
    (hpZ2 : z2P + G.n < 2 ^ w) (hpSide : sideP + G.n < 2 ^ w)
    (hpSph : sphP + B.words.length < 2 ^ w)
    (hpOutM : outMP + B.M.F < 2 ^ w) (hpInTop : inTopP + B.M.F < 2 ^ w)
    (hpVList : vListP + G.n < 2 ^ w) (hpEList : eListP + G.m < 2 ^ w)
    (hpVCtr : vCtrP + G.n < 2 ^ w) (hpECtr : eCtrP + G.m < 2 ^ w)
    (hpVInv : vInvP + G.n < 2 ^ w) (hpEInv : eInvP + G.m < 2 ^ w)
    (hpECtrM : eCtrMaskP + G.m < 2 ^ w) (hpRimS : rimSP + G.n < 2 ^ w)
    (hpSurv : survKsP + B.cells.length < 2 ^ w) (hpIsInt : isIntP + B.cells.length < 2 ^ w)
    (hpRes : resP + 5 < 2 ^ w) (hpScr : scrP + l107ChildBuildSetsScratch G.n G.m B.words.length < 2 ^ w)
    (hregVL : regV.length = G.n) (hregVB : ∀ v < G.n, regV.getD v 0 = 0 ∨ regV.getD v 0 = 1)
    (hregEL : regE.length = G.m) (hregEB : ∀ e < G.m, regE.getD e 0 = 0 ∨ regE.getD e 0 = 1)
    (hcoreVL : coreV.length = G.n) (hcoreVB : ∀ v < G.n, coreV.getD v 0 = 0 ∨ coreV.getD v 0 = 1)
    (hcoreEL : coreE.length = G.m) (hcoreEB : ∀ e < G.m, coreE.getD e 0 = 0 ∨ coreE.getD e 0 = 1)
    (hz2L : z2.length = G.n) (hz2B : ∀ v < G.n, z2.getD v 0 = 0 ∨ z2.getD v 0 = 1)
    (hsideL : side.length = G.n)
    (houtL : outM.length = B.M.F) (houtIff : ∀ z : Fin B.M.F, outM.getD z.1 0 = 1 ↔ B.outM m z)
    (houtB : ∀ z < B.M.F, outM.getD z 0 = 0 ∨ outM.getD z 0 = 1)
    (hinL : inTop.length = B.M.F) (hinIff : ∀ z : Fin B.M.F, inTop.getD z.1 0 = 1 ↔ B.inTop z)
    (hinB : ∀ z < B.M.F, inTop.getD z 0 = 0 ∨ inTop.getD z 0 = 1)
    (hV_iff : ∀ v < G.n, v ∈ holeV ↔ (regV.getD v 0 = 0 ∧ coreV.getD v 0 = 1) ∨
      (regV.getD v 0 = 1 ∧ z2.getD v 0 = 0 ∧ side.getD v 0 = o + 1))
    (hCV_iff : ∀ rimN, L107RimMaskValid G.n (B.rimN m) rimN →
      ∀ v < G.n, v ∈ ctrV ↔ regV.getD v 0 = 1 ∧ z2.getD v 0 = 0 ∧ side.getD v 0 = o + 1 ∧
        ((B.l107OutCellVPref m B.cells.length).getD v 0 = 0 ∨ rimN.getD v 0 = 1))
    (hE_iff : ∀ e (he : e < G.m), e ∈ holeE ↔ (regE.getD e 0 = 0 ∧ coreE.getD e 0 = 1) ∨
      (regE.getD e 0 = 1 ∧ z2.getD (G.edge ⟨e, he⟩).1 0 = 0 ∧ z2.getD (G.edge ⟨e, he⟩).2 0 = 0 ∧
        side.getD (G.edge ⟨e, he⟩).1 0 = o + 1))
    (hregE_ends : ∀ e (he : e < G.m), regE.getD e 0 = 1 → (G.edge ⟨e, he⟩).1 < G.n ∧ (G.edge ⟨e, he⟩).2 < G.n)
    (hCE_iff : ∀ e (he : e < G.m), e ∈ ctrE ↔ regE.getD e 0 = 1 ∧
      (B.l107OutCellEPref m B.cells.length).getD e 0 = 0 ∧
      z2.getD (G.edge ⟨e, he⟩).1 0 = 0 ∧ z2.getD (G.edge ⟨e, he⟩).2 0 = 0 ∧
      side.getD (G.edge ⟨e, he⟩).1 0 = o + 1)
    (Q : Outcome → Regs → Assn)
    (hQ : ∀ r,
      let vList := l107ChildSetList G.n holeV
      let eList := l107ChildSetList G.m holeE
      let V_ctr := setList G.n ctrV
      let E_ctr := setList G.m ctrE
      let survKs := B.l107PeelSurvKs m
      let isIntW := List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length => (B.l107PeelIsInt m hm j).toNat
      Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]) *
      Assn.list regVP regV * Assn.list regEP regE *
      Assn.list coreVP coreV * Assn.list coreEP coreE *
      Assn.list z2P z2 * Assn.list sideP side *
      Assn.list sphP B.words * Assn.list outMP outM * Assn.list inTopP inTop *
      Assn.list vListP vList * Assn.free (vListP + vList.length) (G.n - vList.length) *
      Assn.list eListP eList * Assn.free (eListP + eList.length) (G.m - eList.length) *
      Assn.list vCtrP V_ctr * Assn.free (vCtrP + V_ctr.length) (G.n - V_ctr.length) *
      Assn.list eCtrP E_ctr * Assn.free (eCtrP + E_ctr.length) (G.m - E_ctr.length) *
      Assn.list vInvP (List.ofFn fun v : Fin G.n => l107ChildVInv vList v.1) *
      Assn.list eInvP (List.ofFn fun e : Fin G.m => l107ChildEInv eList e.1) *
      Assn.list eCtrMaskP (setMask G.m ctrE) *
      Assn.list rimSP (setMask G.n (if m = 0 then {v | v ∈ B.ports}
        else {v | ∃ h : m - 1 < 3 * n + 2, v ∈ (B.D ⟨m - 1, h⟩).verts})) *
      Assn.list survKsP (survKs.map Fin.val) * Assn.free (survKsP + survKs.length) (B.cells.length - survKs.length) *
      Assn.list isIntP isIntW * Assn.free (isIntP + isIntW.length) (B.cells.length - isIntW.length) *
      Assn.list resP [vList.length, eList.length, V_ctr.length, E_ctr.length, survKs.length] *
      Assn.block scrP (l107ChildBuildSetsScratch G.n G.m B.words.length) ≤ Q (.returned 0) r) :
    SE w p prepAlgoNames
      [G.n, G.m, m, n, o, gEdgesP, regVP, regEP, coreVP, coreEP, z2P, sideP,
       sphP, outMP, inTopP, vListP, eListP, vCtrP, eCtrP, vInvP, eInvP,
       eCtrMaskP, rimSP, survKsP, isIntP, resP, scrP,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      (l107ChildBuildSetsCost G.n G.m B.words.length : ℤ)
      [Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]),
       Assn.list regVP regV, Assn.list regEP regE,
       Assn.list coreVP coreV, Assn.list coreEP coreE,
       Assn.list z2P z2, Assn.list sideP side,
       Assn.list sphP B.words, Assn.list outMP outM, Assn.list inTopP inTop,
       Assn.free vListP G.n, Assn.free eListP G.m,
       Assn.free vCtrP G.n, Assn.free eCtrP G.m,
       Assn.free vInvP G.n, Assn.free eInvP G.m,
       Assn.free eCtrMaskP G.m, Assn.free rimSP G.n,
       Assn.free survKsP B.cells.length, Assn.free isIntP B.cells.length,
       Assn.free resP 5, Assn.free scrP (l107ChildBuildSetsScratch G.n G.m B.words.length)]
      (l107ChildBuildOpeningSets rimMasksP scanSurvP holeVP ctrVP holeEP ctrEP) Q := by
  have hplen := B.l107p_parts_length
  have hwlen_ge := l107p_words_len_ge B
  have hF_le : 4 * B.M.F + 1 ≤ B.words.length := B.sph_F_le_words
  have hnc_le : 2 * B.cells.length ≤ B.words.length := B.sph_cells_le_words
  have hscr_ge : 2 * G.n + G.m + B.cells.length + 2 ≤ l107ChildBuildSetsScratch G.n G.m B.words.length := by
    unfold l107ChildBuildSetsScratch; wr_omega
  have hpScr_end : scrP + G.n + G.n + G.m + B.cells.length + 2 < 2 ^ w := by
    unfold l107ChildBuildSetsScratch at hpScr; wr_omega
  have henc_le : (B.cells.flatMap Cell.encode).length ≤ B.words.length := by
    have h := B.sph_cells_sum_encode_le_words
    rw [List.length_flatMap]
    have hmap : (List.ofFn fun k : Fin B.cells.length => B.cells[k].encode).map List.length =
        B.cells.map (fun c => c.encode.length) := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rwa [hmap] at h
  have h1add := (l107p_words_meta_bounds B).2
  have hp1_g := l107p_words_get_start B (i := 1) (by wr_omega)
  have hnc_g := l107p_words_get_nc B
  -- Pack 22 atoms → 2 atoms for the 7 scalar setup steps!
  obtain ⟨F0, hF0⟩ := pack_exists
    (Assn.free scrP G.n * Assn.free rimSP G.n *
     (Assn.list outMP outM * Assn.list inTopP inTop *
      Assn.free (scrP + G.n) G.n * Assn.free (scrP + G.n + G.n) G.m *
      Assn.free survKsP B.cells.length * Assn.free isIntP B.cells.length *
      Assn.free (scrP + G.n + G.n + G.m) B.cells.length *
      Assn.free (scrP + G.n + G.n + G.m + B.cells.length) 2) *
     (Assn.list regVP regV * Assn.list coreVP coreV * Assn.list z2P z2 * Assn.list sideP side *
      Assn.free vListP G.n * Assn.free vInvP G.n) *
     (Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]) * Assn.list regEP regE *
      Assn.list coreEP coreE * Assn.free eListP G.m * Assn.free vCtrP G.n * Assn.free eCtrP G.m *
      Assn.free eInvP G.m * Assn.free eCtrMaskP G.m * Assn.free resP 5 *
      Assn.free (scrP + G.n + G.n + G.m + B.cells.length + 2)
        (l107ChildBuildSetsScratch G.n G.m B.words.length - (2 * G.n + G.m + B.cells.length + 2))))
  refine se_heap_eq' (Hs' := [Assn.list sphP B.words, packAssn F0])
    (by
      simp only [List.prod_cons, List.prod_nil]
      rw [l107p_scr_split scrP G.n G.m B.cells.length (l107ChildBuildSetsScratch G.n G.m B.words.length) hscr_ge,
        ← hF0, perm_prep_init]) ?_
  dsimp only [l107ChildBuildOpeningSets]
  sep_step; subst p1; rw [hp1_g]
  sep_step; subst nc; rw [hnc_g]
  sep_step
  sep_step; subst pOutV
  sep_step; subst pOutE
  sep_step; subst pBdry
  sep_step; subst pRes2
  -- Call 1: `rimMasksP` (4 atoms!)
  obtain ⟨F1, hF1⟩ := pack_exists
    ((Assn.list outMP outM * Assn.list inTopP inTop *
      Assn.free (scrP + G.n) G.n * Assn.free (scrP + G.n + G.n) G.m *
      Assn.free survKsP B.cells.length * Assn.free isIntP B.cells.length *
      Assn.free (scrP + G.n + G.n + G.m) B.cells.length *
      Assn.free (scrP + G.n + G.n + G.m + B.cells.length) 2) *
     (Assn.list regVP regV * Assn.list coreVP coreV * Assn.list z2P z2 * Assn.list sideP side *
      Assn.free vListP G.n * Assn.free vInvP G.n) *
     (Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]) * Assn.list regEP regE *
      Assn.list coreEP coreE * Assn.free eListP G.m * Assn.free vCtrP G.n * Assn.free eCtrP G.m *
      Assn.free eInvP G.m * Assn.free eCtrMaskP G.m * Assn.free resP 5 *
      Assn.free (scrP + G.n + G.n + G.m + B.cells.length + 2)
        (l107ChildBuildSetsScratch G.n G.m B.words.length - (2 * G.n + G.m + B.cells.length + 2))))
  refine se_heap_eq' (Hs' := [Assn.list sphP B.words, Assn.free scrP G.n, Assn.free rimSP G.n, packAssn F1])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF0, ← hF1, perm_prep_c1]) ?_
  sep_step from (⟨G, n, B, m, hm⟩ : L107RimMasksInput)
  -- Call 2: `scanSurvP` (10 atoms!)
  obtain ⟨F2, hF2⟩ := pack_exists
    (Assn.list scrP rimN * Assn.list rimSP rimS *
     (Assn.list regVP regV * Assn.list coreVP coreV * Assn.list z2P z2 * Assn.list sideP side *
      Assn.free vListP G.n * Assn.free vInvP G.n) *
     (Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]) * Assn.list regEP regE *
      Assn.list coreEP coreE * Assn.free eListP G.m * Assn.free vCtrP G.n * Assn.free eCtrP G.m *
      Assn.free eInvP G.m * Assn.free eCtrMaskP G.m * Assn.free resP 5 *
      Assn.free (scrP + G.n + G.n + G.m + B.cells.length + 2)
        (l107ChildBuildSetsScratch G.n G.m B.words.length - (2 * G.n + G.m + B.cells.length + 2))))
  refine se_heap_eq' (Hs' :=
    [Assn.list sphP B.words, Assn.list outMP outM, Assn.list inTopP inTop,
     Assn.free (scrP + G.n) G.n, Assn.free (scrP + G.n + G.n) G.m,
     Assn.free survKsP B.cells.length, Assn.free isIntP B.cells.length,
     Assn.free (scrP + G.n + G.n + G.m) B.cells.length,
     Assn.free (scrP + G.n + G.n + G.m + B.cells.length) 2, packAssn F2])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF1, ← hF2, perm_prep_c2]) ?_
  sep_step from (⟨G, n, B, m, hm, outM, inTop⟩ : L107ScanSurvInput)
  -- Call 3: `holeVP` (7 atoms!)
  obtain ⟨F3, hF3⟩ := pack_exists
    (Assn.list sphP B.words * Assn.list outMP outM * Assn.list inTopP inTop *
     Assn.list scrP rimN * Assn.list rimSP rimS *
     Assn.list (scrP + G.n) (B.l107OutCellVPref m B.cells.length) *
     Assn.list (scrP + G.n + G.n) (B.l107OutCellEPref m B.cells.length) *
     Assn.list survKsP ((B.l107PeelSurvKs m).map Fin.val) *
     Assn.free (survKsP + ((B.l107PeelSurvKs m).map Fin.val).length) (B.cells.length - ((B.l107PeelSurvKs m).map Fin.val).length) *
     Assn.list isIntP (List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length => (B.l107PeelIsInt m hm j).toNat) *
     Assn.free (isIntP + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
     Assn.list (scrP + G.n + G.n + G.m) (B.l107BdryIdxPref m B.cells.length) *
     Assn.free (scrP + G.n + G.n + G.m + (B.l107PeelSurvKs m).length) (B.cells.length - (B.l107PeelSurvKs m).length) *
     Assn.list (scrP + G.n + G.n + G.m + B.cells.length)
       [((B.l107PeelSurvKs m).map Fin.val).length, (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length] *
     (Assn.list gEdgesP (G.edges.flatMap fun p => [p.1, p.2]) * Assn.list regEP regE *
      Assn.list coreEP coreE * Assn.free eListP G.m * Assn.free vCtrP G.n * Assn.free eCtrP G.m *
      Assn.free eInvP G.m * Assn.free eCtrMaskP G.m * Assn.free resP 5 *
      Assn.free (scrP + G.n + G.n + G.m + B.cells.length + 2)
        (l107ChildBuildSetsScratch G.n G.m B.words.length - (2 * G.n + G.m + B.cells.length + 2))))
  refine se_heap_eq' (Hs' :=
    [Assn.list regVP regV, Assn.list coreVP coreV, Assn.list z2P z2, Assn.list sideP side,
     Assn.free vListP G.n, Assn.free vInvP G.n, packAssn F3])
    (by simp only [List.prod_cons, List.prod_nil]; rw [← hF2, ← hF3, perm_prep_c3]; simp only [List.length_map]) ?_
  sep_step from (⟨G.n, o + 1, regV, coreV, z2, side, holeV⟩ : L107HoleVInput)
  rw [hvLen]
  refine buildSetsPlain_tail (rimMasksP := rimMasksP) (scanSurvP := scanSurvP) (holeVP := holeVP)
    hCtrV hHoleE hCtrE G n m o hm B regV regE coreV coreE z2 side outM inTop rimN
    holeV ctrV holeE ctrE gEdgesP regVP regEP coreVP coreEP z2P sideP sphP outMP inTopP
    vListP eListP vCtrP eCtrP vInvP eInvP eCtrMaskP rimSP survKsP isIntP resP scrP 0 t2
    hGval hw2 ho1W hnV1 hnE1 hpEdges hpRegV hpRegE hpCoreE hpZ2 hpSide
    hpEList hpVCtr hpECtr hpEInv hpECtrM hpRes hpScr
    hregVL hregVB hregEL hregEB hcoreEL hcoreEB hz2L hz2B hsideL
    h_1 (hCV_iff rimN h_1) hE_iff hregE_ends hCE_iff
    (if m = 0 then {v | v ∈ B.ports} else {v | ∃ h : m - 1 < 3 * n + 2, v ∈ (B.D ⟨m - 1, h⟩).verts})
    rimS (l107p_rimMaskValid_eq_setMask h_2)
    _ ?_ F3 hF3 Q hQ
  dsimp only [l107ChildBuildSetsCost, l107BuildRimMasksCost, l107ScanSurvCellsCost,
    l107BuildHoleVCost, l107BuildCtrVCost, l107BuildHoleECost, l107BuildCtrECost]
  wr_omega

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
  dsimp only at *
  have hm : m ≤ 3 * n := by wr_omega
  have ho2 : o.1 < κ.openings := o.2
  have ho1W : o.1 + 1 < 2 ^ w := by wr_omega
  have hregV := l107p_setMask_valid S.graph.n (d.regV m)
  have hregE := l107p_setMask_valid S.graph.m (d.regE m)
  have hcoreV := l107p_setMask_valid S.graph.n (d.sph o).coreV
  have hcoreE := l107p_setMask_valid S.graph.m (d.sph o).coreE
  have hz2 := l107p_setMask_valid S.graph.n (Z₂ : Set ℕ)
  refine buildSetsPlain hRim hScan hHoleV hCtrV hHoleE hCtrE
    S.graph n m o.1 hm (d.sph o)
    (setMask S.graph.n (d.regV m)) (setMask S.graph.m (d.regE m))
    (setMask S.graph.n (d.sph o).coreV) (setMask S.graph.m (d.sph o).coreE)
    (setMask S.graph.n (Z₂ : Set ℕ)) (sideWords S.graph.n side) outM inTop
    (d.holeV m Z₂ side o) (d.ctrV m Z₂ side o) (d.holeE m Z₂ side o) (d.ctrE m Z₂ side o)
    gEdgesP regVP regEP coreVP coreEP z2P sideP sphP outMP inTopP
    vListP eListP vCtrP eCtrP vInvP eInvP eCtrMaskP rimSP survKsP isIntP resP scrP
    hGval hw2 ho1W hnV1 hnE1 hpEdges hpRegV hpRegE hpCoreV hpCoreE hpZ2 hpSide
    hpSph hpOutM hpInTop hpVList hpEList hpVCtr hpECtr hpVInv hpEInv hpECtrM hpRimS
    hpSurv hpIsInt hpRes hpScr
    hregV.1 hregV.2.1 hregE.1 hregE.2.1 hcoreV.1 hcoreV.2.1 hcoreE.1 hcoreE.2.1 hz2.1 hz2.2.1
    (by simp [sideWords]) houtL houtIff houtB hinL hinIff hinB
    (l107p_holeV_iff d (side := side) hregV hcoreV hz2)
    (fun rimN hrimN => l107p_ctrV_iff d (side := side) hregV hz2 hrimN)
    (l107p_holeE_iff d (side := side) hregE hcoreE hz2)
    (l107p_regE_ends_lt d hregE)
    (l107p_ctrE_iff d (side := side) (o := o) hregE hz2)
    _ fun _ => ?_
  dsimp only [l107ChildBuildOpeningSetsSpec]
  refine Assn.le_iSup_of gEdgesP (Assn.le_iSup_of regVP (Assn.le_iSup_of regEP
    (Assn.le_iSup_of coreVP (Assn.le_iSup_of coreEP (Assn.le_iSup_of z2P (Assn.le_iSup_of sideP
    (Assn.le_iSup_of sphP (Assn.le_iSup_of outMP (Assn.le_iSup_of inTopP
    (Assn.le_iSup_of vListP (Assn.le_iSup_of eListP (Assn.le_iSup_of vCtrP (Assn.le_iSup_of eCtrP
    (Assn.le_iSup_of vInvP (Assn.le_iSup_of eInvP (Assn.le_iSup_of eCtrMaskP (Assn.le_iSup_of rimSP
    (Assn.le_iSup_of survKsP (Assn.le_iSup_of isIntP (Assn.le_iSup_of resP (Assn.le_iSup_of scrP
    ?_)))))))))))))))))))))
  simp only [mul_assoc]
  exact Assn.le_pure_mul ⟨trivial, rfl⟩ le_rfl


end MinorDecomp
