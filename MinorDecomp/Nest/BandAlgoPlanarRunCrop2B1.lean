/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop2A
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 2B1: Boundary Vertex Mask (`BandAlgoPlanarRunCrop2B1`)

Implements `lpCropOmMask`: builds `cr.omMask` of length `nG` via a single `lcSetSlice` call from
`Ω_raw` in `O(E + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Index for `lpCropOmMaskSpec`: setup pointers plus `pOmRaw` stored at `pOD + 17`. -/
structure LpCropOmMaskInput where
  I : Lemma107PlanarInput
  hg : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0 : I.c + 1 < I.s
  ptS : LpCropSetupPtrs
  pOmRaw : ℕ

/-- Builds `cr.omMask` of length `nG` at `cur` via `lcSetSlice`, returning `cur + nG`. -/
wram_def lpCropOmMask (setSliceP : ℕ) (pSD, pOD, cur) {
  nG := mem[pSD + 17]
  lenFg := mem[pSD + 22]
  pOmRaw := mem[pOD + 17]
  t := setSliceP(pOmRaw, 0, lenFg, cur, nG, 1)
  cur := cur + nG
  return cur
}

def lpCropOmMaskCost (E : ℕ) : ℕ := 80 * E + 120

/-- Spec of `lpCropOmMask`. -/
def lpCropOmMaskSpec (w : ℕ) : Spec LpCropOmMaskInput where
  pre := fun x args =>
    let I := x.I
    let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
    let Ωraw := Fg.map fun z => I.T.map.labN z.1 - 1
    ⨆ (pOD : ℕ) (cur : ℕ),
      ⌜args = [x.ptS.pSD, pOD, cur] ∧ I.Pre lemma107PlanarD ∧
        x.ptS.pSD + 24 < 2 ^ w ∧ pOD + 18 < 2 ^ w ∧
        cur + I.S.graph.n < 2 ^ w ∧ x.pOmRaw + Fg.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list (pOD + 17) [x.pOmRaw] *
      Assn.list x.pOmRaw Ωraw *
      Assn.free cur I.S.graph.n
  post := fun x args ret =>
    ⨆ (pOD : ℕ) (cur : ℕ),
      let I := x.I
      let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
        (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      let Ωraw := Fg.map fun z => I.T.map.labN z.1 - 1
      ⌜args = [x.ptS.pSD, pOD, cur] ∧ ret = cur + I.S.graph.n⌝ *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list (pOD + 17) [x.pOmRaw] *
      Assn.list x.pOmRaw Ωraw *
      Assn.list cur (planarCropDet I).omMask

end

set_option maxHeartbeats 600000 in
public theorem lpCropOmMask_meets {w : ℕ} {prog : Program} {fn setSliceP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropOmMask setSliceP))
    (hSet : Meets w prog setSliceP ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30)) :
    Meets w prog fn ((lpCropOmMaskSpec w).withCost fun x _ => lpCropOmMaskCost x.I.enc.length) := by
  sep_enter ⟨I, hg, hr0, ptS, pOmRaw0⟩ with hpre hpSDFit hpODFit hcurFit hpORFit hw2
  dsimp only [lpCropOmMaskCost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  wr_set Ωraw := Fg.map fun z => I.T.map.labN z.1 - 1
  have hlG_le : Fg.length ≤ I.enc.length := le_trans rf.hrawG_len hb.hF
  have hlG_def : Fg.length = (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)).length := rfl
  have hraw := (lpCO_rawG_eq I hpre hg).2.2.1
  dsimp only [lpCropSetupDesc]
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnG; subst hnG
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenFg; subst hlenFg
  sep_step
  have hpOR_eq : pOmRaw0 = pOmRaw := by
    simp only [List.getElem_cons_zero] at hpOmRaw; exact hpOmRaw.symm
  subst hpOR_eq; clear hpOmRaw
  sep_apply (show Assn.free cur I.S.graph.n = Assn.list cur (List.replicate I.S.graph.n 0) from rfl)
  sep_step from (Ωraw, 0, Fg.length, List.replicate I.S.graph.n 0, 1)
  have hom_eq : lcSetFold ((Ωraw.drop 0).take Fg.length) 1 (List.replicate I.S.graph.n 0) =
      (planarCropDet I).omMask := by
    have htake : (Ωraw.drop 0).take Fg.length = Ωraw := by simp [Ωraw]
    rw [htake, lcSetFold_markListMask, ← hraw]
  rw [hom_eq]
  sep_step
  have hcur1 : cur_1 = cur + I.S.graph.n := by wr_omega
  subst hcur1; clear hcur_1
  refine SE.ret (v := cur + I.S.graph.n) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropOmMaskSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of pOD (Assn.le_iSup_of cur le_rfl)) le_rfl)
  dsimp only [lpCropSetupDesc]
  sep_entail
  · simp only [Ωraw, List.length_map]; wr_omega
  · simpa [Ωraw] using hpORFit

end MinorDecomp
