/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertOut
public import MinorDecomp.Nest.BandAlgoLetterBuildMain
import MinorDecomp.Nest.BandAlgoLetterCrossCertRect
import MinorDecomp.Nest.BandAlgoLetterCrossCertRefine
import MinorDecomp.Nest.BandAlgoLetterCrossCertCycles
import MinorDecomp.Nest.BandAlgoLetterCrossCertChords
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereMap
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphere
import all MinorDecomp.Nest.BandAlgoLetterCrossDet
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# End-to-End Certification of the Crosscap Lemma 10.7 Pipeline (`BandAlgoLetterCrossCert`)

Chains Stages 1–6 (`letterCrossCropDet_cert`, `letterCrossStrip_cert`, `letterCrossRect_cert`,
`letterCrossRefine_cert`, `letterCrossCycles_cert`, `letterCrossChords_cert`,
`letterCrossSphereMap_cert`, `letterCrossSphereHost_cert`, `letterCrossOut_cert`) and connects
the deterministic crosscap pipeline `letterCrossDet idx st` to `bandLetterBuild_certifies_cross`
and to the shared child-cylinder entry:

1. **`letterCrossDet_certifies`:** under `Lemma107Pre wallBandStepD idx` (with `idx.ℓ = .crosscap`)
   and `LetterCrossStripValid` on `st`, `(letterCrossDet idx st).answerWords` satisfies
   `IsLemma107Answer wallBandStepD idx (letterCrossDet idx st).answerWords`, using
   `ch := (d.l107ChildOf hmq hA 0).some.ch` for `m = 0`, `Z₂ = ∅`, `side = fun _ => some 0`,
   `o = 0`.
2. **`letterCrossDet_childParts`:** under the same hypotheses, produces the drawing
   `d : BandSphereData ...` and `hA : d.IsAssign 0 ∅ (fun _ => some 0)` such that the tables of
   the crosscap pipeline equal `(d.sph 0).words = lpSphereWords (lcSphRec idx.n sp out.opening)`,
   `setMask` of `d.Vout`, `d.Eout`, `(d.sph 0).coreV`, `(d.sph 0).coreE`, the lists
   `List.ofFn (d.cut 0)` and `List.ofFn (d.join 0)`, `d.rev 0 = false`, and
   `(letterCrossDet idx st).cyl' = encodeCylinder ch.T_c ch.hR_c ch.arcChoice_c ch.hN_c (d.childRay ... ch)`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet letterCrossOutDet

private theorem letterCrossDet_fields (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    let x := letterCrossDet idx st
    let hs := letterCrossStage5 idx st
    let out := letterCrossStage6 idx st
    x.fill.H = hs.H ∧
    x.fill.holeIdx.1 = hs.holeIdx.1 ∧
    x.fill.Vh = ascCompactList idx.S.graph.n out.holeVMask ∧
    x.fill.Eh = ascCompactList idx.S.graph.m out.holeEMask ∧
    x.Zl = (letterCrossRectDet idx (letterCrossCropDet idx) st).Zl ∧
    x.cyl' = out.cyl' ∧
    x.split.G = idx.S.graph ∧
    x.split.vMask = out.holeVMask ∧
    x.split.eMask = out.holeEMask := by
  unfold letterCrossDet
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setMask_getD_ne_zero' {N : ℕ} (X : Set ℕ) {i : ℕ} (hi : i < N) :
    (setMask N X).getD i 0 ≠ 0 ↔ i ∈ X := by
  classical
  rw [List.getD_eq_getElem _ _ (by simp [setMask, hi])]
  simp [setMask]

public section

/-- **Child-program table alignment (`letterCrossDet_childParts`):** under
`Lemma107Pre wallBandStepD idx` (with `idx.ℓ = .crosscap`) and `LetterCrossStripValid` on `st`,
there exist a `BandSphereData` drawing `d` and assignment proof
`hA : d.IsAssign 0 ∅ (fun _ => some 0)` such that:
- `(d.sph 0).words = lpSphereWords (lcSphRec idx.n sp out.opening)`,
- `setMask` of `d.Vout`, `d.Eout`, `(d.sph 0).coreV`, `(d.sph 0).coreE` equal `out.voutMask`,
  `out.eoutMask`, `sp.coreVTop`, `sp.coreETop`,
- `List.ofFn (d.cut 0) = out.cut` and `List.ofFn (d.join 0) = out.join`,
- the opening is not reversed: `d.rev 0 = false`, and
- `(letterCrossDet idx st).cyl'` equals the encoded child cylinder of
  `ch := (d.l107ChildOf hmq hA 0).some.ch`. -/
theorem letterCrossDet_childParts (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap)
    (hpre : Lemma107Pre wallBandStepD idx)
    {hn : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (hValid : LetterCrossStripValid idx hn hs hc_room hK cc st) :
    let sp := letterCrossStage4 idx st
    let out := letterCrossStage6 idx st
    let o₀ : Fin (BandKind.letter .crosscap).openings := ⟨0, Nat.one_pos⟩
    ∃ (d : BandSphereData wallBandStepD idx.p idx.n idx.T idx.hR idx.arcChoice idx.hN idx.P idx.c
        (.letter .crosscap) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) idx.L [] []
        (fun _ => idx.n) (fun _ => idx.gap))
      (hA : d.IsAssign 0 ∅ (fun _ => some o₀)),
      let ch := (d.l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA o₀).some.ch
      (d.sph o₀).words = lpSphereWords (lcSphRec idx.n sp out.opening) ∧
      setMask idx.S.graph.n d.Vout = out.voutMask ∧
      setMask idx.S.graph.m d.Eout = out.eoutMask ∧
      setMask idx.S.graph.n (d.sph o₀).coreV = sp.coreVTop ∧
      setMask idx.S.graph.m (d.sph o₀).coreE = sp.coreETop ∧
      List.ofFn (d.cut o₀) = out.cut ∧
      List.ofFn (d.join o₀) = out.join ∧
      d.rev o₀ = false ∧
      ∀ (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P),
        (letterCrossDet idx st).cyl' = encodeCylinder ch.T_c ch.hR_c ch.arcChoice_c ch.hN_c
          (d.childRay (hP := hP) (hmq := (by wr_omega : 0 + 3 * idx.n = 3 * idx.n)) ch) := by
  have ⟨_, _, _, _, _, _, hc, hP, _, _, _, hlink0, hgap, _⟩ := hpre
  have hlink : IsRayLinkage idx.S idx.P
      (bandRayPairs (.letter .crosscap) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩))
      idx.L (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, by wr_omega⟩) := by
    rw [hℓ] at hlink0; rwa [surfaceWordPairs_crosscap_eq hK] at hlink0
  obtain ⟨sc⟩ := letterCrossStrip_cert idx hn hs hc_room hK cc st hValid
  obtain ⟨rc⟩ := letterCrossRect_cert idx hℓ hpre hn hs hc_room hK cc st hValid sc
  obtain ⟨rfc⟩ := letterCrossRefine_cert idx hℓ hpre hn hs hc_room hK cc st sc rc
  let cycC := letterCrossCycles_cert idx hn hs hc_room hK cc st sc rc rfc
  obtain ⟨chc⟩ := letterCrossChords_cert idx hn hs hc_room hK cc st sc rc rfc cycC
  obtain ⟨smap⟩ := letterCrossSphereMap_cert idx hn hs hc_room hK cc st sc rc rfc cycC chc
  obtain ⟨shd⟩ := letterCrossSphereHost_cert idx hn hs hc_room hK cc st sc rc rfc cycC chc smap
  obtain ⟨outC⟩ := letterCrossOut_cert idx hn hs hc_room hP hK hlink hgap cc st sc rc rfc cycC chc shd
  have hf := letterCrossDet_fields idx st
  refine ⟨letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩
    hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap)
    rfc.toSetup outC.G, outC.hA, outC.hWords, outC.hVoutMask, outC.hEoutMask, outC.hCoreVMask,
    outC.hCoreEMask, outC.hCut, outC.hJoin, rfl, fun _ => hf.2.2.2.2.2.1.trans outC.hcyl⟩

/-- **End-to-end certification of `letterCrossDet` (`letterCrossDet_certifies`):** under
`Lemma107Pre wallBandStepD idx` (with `idx.ℓ = .crosscap`) and `LetterCrossStripValid` on `st`,
the output `(letterCrossDet idx st).answerWords` emitted by the letter build (`"bandLetterBuild"`)
satisfies `IsLemma107Answer wallBandStepD idx (letterCrossDet idx st).answerWords`, certified via
`bandLetterBuild_certifies_cross` with `ch := (d.l107ChildOf hmq hA 0).some.ch`. -/
theorem letterCrossDet_certifies (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap)
    (hpre : Lemma107Pre wallBandStepD idx)
    {hn : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (hValid : LetterCrossStripValid idx hn hs hc_room hK cc st) :
    IsLemma107Answer wallBandStepD idx (letterCrossDet idx st).answerWords := by
  have ⟨_, _, _, _, hCyl, _, hc, hP, _, _, _, hlink0, hgap, _⟩ := hpre
  have hlink : IsRayLinkage idx.S idx.P
      (bandRayPairs (.letter .crosscap) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩))
      idx.L (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, by wr_omega⟩) := by
    rw [hℓ] at hlink0; rwa [surfaceWordPairs_crosscap_eq hK] at hlink0
  obtain ⟨sc⟩ := letterCrossStrip_cert idx hn hs hc_room hK cc st hValid
  obtain ⟨rc⟩ := letterCrossRect_cert idx hℓ hpre hn hs hc_room hK cc st hValid sc
  obtain ⟨rfc⟩ := letterCrossRefine_cert idx hℓ hpre hn hs hc_room hK cc st sc rc
  let cycC := letterCrossCycles_cert idx hn hs hc_room hK cc st sc rc rfc
  obtain ⟨chc⟩ := letterCrossChords_cert idx hn hs hc_room hK cc st sc rc rfc cycC
  obtain ⟨smap⟩ := letterCrossSphereMap_cert idx hn hs hc_room hK cc st sc rc rfc cycC chc
  obtain ⟨shd⟩ := letterCrossSphereHost_cert idx hn hs hc_room hK cc st sc rc rfc cycC chc smap
  obtain ⟨outC⟩ := letterCrossOut_cert idx hn hs hc_room hP hK hlink hgap cc st sc rc rfc cycC chc shd
  have hf := letterCrossDet_fields idx st
  let d := letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩
    hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap)
    rfc.toSetup outC.G
  let o₀ : Fin (BandKind.letter .crosscap).openings := ⟨0, Nat.one_pos⟩
  let chData := (d.l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) outC.hA o₀).some
  have hvList_eq : ascCompactList idx.S.graph.n (letterCrossStage6 idx st).holeVMask =
      l107ChildSetList idx.S.graph.n (d.holeV 0 ∅ (fun _ => some o₀) o₀) := by
    rw [outC.hHoleVMask]
    exact ascCompactList_eq_l107ChildSetList fun v hv => setMask_getD_ne_zero' _ hv
  have heList_eq : ascCompactList idx.S.graph.m (letterCrossStage6 idx st).holeEMask =
      l107ChildSetList idx.S.graph.m (d.holeE 0 ∅ (fun _ => some o₀) o₀) := by
    rw [outC.hHoleEMask]
    exact ascCompactList_eq_l107ChildSetList fun e he => setMask_getD_ne_zero' _ he
  have hholeV_lt : ∀ v ∈ d.holeV 0 ∅ (fun _ => some o₀) o₀, v < idx.S.graph.n := fun v hv => by
    rcases hv with ⟨hcore, _⟩ | ⟨hreg, _, _⟩
    · exact (d.sph o₀).insideV_lt ((d.sph o₀).coreV_sub_insideV hcore)
    · exact (d.regV_lt_Z hreg).1
  have hholeE_lt : ∀ e ∈ d.holeE 0 ∅ (fun _ => some o₀) o₀, e < idx.S.graph.m := fun e he => by
    rcases he with ⟨hcore, _⟩ | ⟨hreg, _, _⟩
    · exact ((d.sph o₀).insideE_ends ((d.sph o₀).coreE_sub_insideE hcore)).1
    · exact (d.regE_ends hreg).1
  refine bandLetterBuild_certifies_cross idx hℓ hn hCyl hs hc_room hP hK hlink hgap rfc.toSetup
    outC.G (letterCrossDet idx st)
    (hf.1.trans outC.hHost)
    (hf.2.1.trans outC.hHole)
    (hf.2.2.2.2.1 ▸ sc.hZl_nd)
    (by
      rw [hf.2.2.2.2.1, sc.hZl_set]
      change sc.ext.Z_g.image cc.rc.emb.vEmb = sc.ext.Z_g.image sc.ext.rc.emb.vEmb
      rw [sc.hrc])
    (fun v => by rw [hf.2.2.1, hvList_eq]; exact mem_l107ChildSetList hholeV_lt)
    (fun e => by rw [hf.2.2.2.1, heList_eq]; exact mem_l107ChildSetList hholeE_lt)
    chData.ch
    (by
      rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hvList_eq]
      have hlen : chData.ch.S_c.graph.n =
          (l107ChildSetList idx.S.graph.n (d.holeV 0 ∅ (fun _ => some o₀) o₀)).length := by
        rw [chData.hS_eq]; rfl
      apply List.ext_getElem (by simp [hlen])
      intro u h1 h2
      rw [List.getElem_ofFn]
      exact (List.getD_eq_getElem _ _ h1).symm.trans (congrFun chData.hvEmb u).symm)
    (by
      rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2, heList_eq]
      have hlen : chData.ch.S_c.graph.m =
          (l107ChildSetList idx.S.graph.m (d.holeE 0 ∅ (fun _ => some o₀) o₀)).length := by
        rw [chData.hS_eq]; simp [l107ChildSociety, l107ChildGraph, Graph.m]; rfl
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      rw [List.getElem_ofFn]
      exact (List.getD_eq_getElem _ _ h1).symm.trans (congrFun chData.heEmb i).symm)
    (hf.2.2.2.2.2.1.trans outC.hcyl)

end

end MinorDecomp
