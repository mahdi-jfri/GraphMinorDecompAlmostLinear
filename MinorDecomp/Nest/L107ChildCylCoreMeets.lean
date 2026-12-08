module

public import MinorDecomp.Nest.L107ChildCylStageBlocks
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.PackAtom
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Correctness of `l107ChildCylCore` (`L107ChildCylCoreMeets`)

Proves `l107ChildCylCore_meets`: `l107ChildCylCore` meets `l107ChildCylCoreSpec w`, given the six
stage procedures `stage1P`–`stage6P` by their specifications `l107ChildCylStage1Spec`–
`l107ChildCylStage6Spec` and their stage costs.

`l107ChildCylCore` is proved first in `corePlain_meets` over
plain `ℕ` and opaque `Assn` variables with specialized stage specs, and then instantiated to
`l107ChildCylCoreSpec w`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Plain-variable specification and proof for `l107ChildCylCore` -/

private structure CorePlain (α : Type) where
  n : ℕ
  m : ℕ
  o : ℕ
  rev : ℕ
  cylP : ℕ
  cylW : List ℕ
  sphP : ℕ
  sphLen : ℕ
  coreVP : ℕ
  coreEP : ℕ
  regVP : ℕ
  regEP : ℕ
  z2P : ℕ
  sideP : ℕ
  gapP : ℕ
  cutP : ℕ
  joinP : ℕ
  nG : ℕ
  hp : ℕ
  p1 : ℕ
  nV : ℕ
  nE : ℕ
  vLen : ℕ
  eLen : ℕ
  vCtrLen : ℕ
  eCtrLen : ℕ
  nSurv : ℕ
  outLen : ℕ
  outCap : ℕ
  outReg : ℕ
  bLoad : ℕ
  bPeel : ℕ
  bSets : ℕ
  szSets : ℕ
  bRay : ℕ
  szRay : ℕ
  bMaps : ℕ
  szMaps : ℕ
  cur1 : α → ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  budget : ℕ
  A_sph : Assn
  A_coreV : Assn
  A_coreE : Assn
  A_regV : Assn
  A_regE : Assn
  A_z2 : Assn
  A_side : Assn
  A_gap : Assn
  A_cut : Assn
  A_join : Assn
  H_load : Assn
  H_peel : α → Assn
  H_setsBody : Assn
  H_ray : Assn
  H_maps : Assn
  H_emit : α → Assn
  A_vList : Assn
  A_eList : Assn
  A_rayEnds : Assn
  A_out : Assn

private def CorePlain.H_sets {α : Type} (P : CorePlain α) : Assn :=
  P.H_setsBody *
    Assn.list (P.bSets + 4 * P.nV + 4 * P.nE + 2 * P.sphLen)
      [P.vLen, P.eLen, P.vCtrLen, P.eCtrLen, P.nSurv]

private def s1PlainSpec {α : Type} (P : CorePlain α) : Spec Unit where
  pre _ args :=
    ⌜args = [P.n, P.m, P.sphP, P.sphLen, P.bLoad, P.bPeel]⌝ *
    P.A_sph * Assn.free P.bLoad (6 * P.sphLen + 6) * Assn.free P.bPeel (17 * P.sphLen + 3) *
    $ (P.c1 : ℤ)
  post _ args ret :=
    ⨆ k : α,
      ⌜args = [P.n, P.m, P.sphP, P.sphLen, P.bLoad, P.bPeel] ∧ ret = 0⌝ *
      P.A_sph * P.H_load * P.H_peel k

private def s2PlainSpec {α : Type} (P : CorePlain α) : Spec α where
  pre k args :=
    ⌜args = [P.n, P.m, P.o, P.nV, P.nE, P.cylP, P.sphP, P.sphLen,
             P.regVP, P.regEP, P.coreVP, P.coreEP, P.z2P, P.sideP, P.bPeel, P.bSets, P.hp]⌝ *
    Assn.list P.cylP P.cylW * P.A_sph *
    P.A_regV * P.A_regE * P.A_coreV * P.A_coreE * P.A_z2 * P.A_side *
    P.H_peel k * Assn.free P.bSets P.szSets * Assn.free (P.hp + 8) P.outReg *
    $ (P.c2 : ℤ)
  post _ args ret :=
    ⨆ k' : α,
      ⌜args = [P.n, P.m, P.o, P.nV, P.nE, P.cylP, P.sphP, P.sphLen,
               P.regVP, P.regEP, P.coreVP, P.coreEP, P.z2P, P.sideP, P.bPeel, P.bSets, P.hp] ∧
        ret = 0⌝ *
      Assn.list P.cylP P.cylW * P.A_sph *
      P.A_regV * P.A_regE * P.A_coreV * P.A_coreE * P.A_z2 * P.A_side *
      P.H_peel k' * P.H_sets * P.A_vList * P.A_eList *
      Assn.free (P.hp + 8 + P.vLen + P.eLen) (P.outReg - (P.vLen + P.eLen))

private def s3PlainSpec {α : Type} (P : CorePlain α) : Spec Unit where
  pre _ args :=
    ⌜args = [P.n, P.m, P.nV, P.nE, P.nG, P.cylP, P.sphP, P.sphLen,
             P.gapP, P.cutP, P.bSets, P.bRay, P.hp]⌝ *
    Assn.list P.cylP P.cylW * P.A_sph * P.A_gap * P.A_cut *
    P.H_sets * Assn.free P.bRay P.szRay *
    Assn.free (P.hp + 8 + P.vLen + P.eLen) (P.outReg - (P.vLen + P.eLen)) *
    $ (P.c3 : ℤ)
  post _ args ret :=
    ⌜args = [P.n, P.m, P.nV, P.nE, P.nG, P.cylP, P.sphP, P.sphLen,
             P.gapP, P.cutP, P.bSets, P.bRay, P.hp] ∧ ret = 0⌝ *
    Assn.list P.cylP P.cylW * P.A_sph * P.A_gap * P.A_cut *
    P.H_sets * P.H_ray * P.A_rayEnds *
    Assn.free (P.hp + 8 + P.vLen + P.eLen + P.nG) (P.outReg - (P.vLen + P.eLen + P.nG))

private def s4PlainSpec {α : Type} (P : CorePlain α) : Spec α where
  pre k args :=
    ⌜args = [P.m, P.nV, P.nE, P.sphP, P.sphLen, P.bLoad, P.bPeel, P.bSets, P.bMaps]⌝ *
    P.A_sph * P.H_load * P.H_peel k * P.H_sets * Assn.free P.bMaps P.szMaps *
    $ (P.c4 : ℤ)
  post _ args ret :=
    ⨆ k' : α,
      ⌜args = [P.m, P.nV, P.nE, P.sphP, P.sphLen, P.bLoad, P.bPeel, P.bSets, P.bMaps] ∧ ret = 0⌝ *
      P.A_sph * P.H_load * P.H_peel k' * P.H_sets * P.H_maps

private def s5PlainSpec {α : Type} (P : CorePlain α) : Spec α where
  pre k args :=
    ⌜args = [P.n, P.m, P.rev, P.nV, P.nE, P.nG, P.cylP, P.sphP, P.sphLen,
             P.bLoad, P.bPeel, P.bSets, P.bMaps, P.hp]⌝ *
    Assn.list P.cylP P.cylW * P.A_sph *
    P.H_load * P.H_peel k * P.H_sets * P.H_maps *
    Assn.free (P.hp + 8 + P.vLen + P.eLen + P.nG) (P.outReg - (P.vLen + P.eLen + P.nG)) *
    $ (P.c5 : ℤ)
  post _ args ret :=
    ⨆ k' : α,
      ⌜args = [P.n, P.m, P.rev, P.nV, P.nE, P.nG, P.cylP, P.sphP, P.sphLen,
               P.bLoad, P.bPeel, P.bSets, P.bMaps, P.hp] ∧ ret = P.cur1 k'⌝ *
      Assn.list P.cylP P.cylW * P.A_sph *
      P.H_load * P.H_peel k' * P.H_sets * P.H_maps * P.H_emit k'

private def s6PlainSpec {α : Type} (P : CorePlain α) : Spec α where
  pre k args :=
    ⌜args = [P.n, P.m, P.nV, P.nE, P.nG, P.cylP, P.sphP, P.sphLen,
             P.gapP, P.joinP, P.bLoad, P.bPeel, P.bSets, P.bRay, P.bMaps, P.hp, P.cur1 k]⌝ *
    Assn.list P.cylP P.cylW * P.A_sph * P.A_gap * P.A_join * P.A_rayEnds *
    P.H_load * P.H_peel k * P.H_sets * P.H_ray * P.H_maps * P.H_emit k *
    $ (P.c6 : ℤ)
  post k args ret :=
    ⨆ k' : α,
      ⌜args = [P.n, P.m, P.nV, P.nE, P.nG, P.cylP, P.sphP, P.sphLen,
               P.gapP, P.joinP, P.bLoad, P.bPeel, P.bSets, P.bRay, P.bMaps, P.hp, P.cur1 k] ∧
        ret = P.outLen⌝ *
      Assn.list P.cylP P.cylW * P.A_sph * P.A_gap * P.A_join * P.A_rayEnds *
      P.H_load * P.H_peel k' * P.H_sets * P.H_ray * P.H_maps * P.A_out *
      Assn.free (P.hp + 8 + P.vLen + P.eLen + P.nG + P.outLen)
        (P.outReg - (P.vLen + P.eLen + P.nG + P.outLen))

private def corePlainSpec {α : Type} (w : ℕ) (P : CorePlain α) : Spec Unit where
  pre _ args :=
    ⌜args = [P.n, P.m, P.o, P.rev, P.cylP, P.cylW.length, P.sphP, P.sphLen,
             P.coreVP, P.coreEP, P.regVP, P.regEP, P.z2P, P.sideP,
             P.gapP, P.cutP, P.joinP, P.nG, P.hp] ∧
      -- Layout equations
      P.outCap = 40 * (P.n + 1) * (P.cylW.length + P.sphLen + P.nG + 1) ∧
      P.outReg = P.nV + P.nE + P.nG + P.outCap ∧
      P.bLoad = P.hp + 8 + P.outReg ∧
      P.bPeel = P.bLoad + 6 * P.sphLen + 6 ∧
      P.bSets = P.bPeel + 17 * P.sphLen + 3 ∧
      P.szSets = 4 * P.nV + 4 * P.nE + 2 * P.sphLen + 5 + 32 * (P.nV + P.nE + P.sphLen + 1) ∧
      P.bRay = P.bSets + P.szSets ∧
      P.szRay = (3 * P.n - P.m) * P.nE + 32 * (P.sphLen + P.nE + 1) ∧
      P.bMaps = P.bRay + P.szRay ∧
      P.szMaps = 6 * P.sphLen + 4 * (3 * P.sphLen + 4) + 2 ∧
      -- Cylinder reads
      2 < P.cylW.length ∧ P.cylW.getD 2 0 = P.p1 ∧
      P.p1 + 1 < P.cylW.length ∧ P.cylW.getD P.p1 0 = P.nV ∧ P.cylW.getD (P.p1 + 1) 0 = P.nE ∧
      -- Word-size & length bounds
      P.m ≤ 3 * P.n ∧ 3 * P.n < 2 ^ w ∧
      40 * (P.n + 1) < 2 ^ w ∧ P.cylW.length + P.sphLen + P.nG + 1 < 2 ^ w ∧
      P.cylP + P.cylW.length < 2 ^ w ∧
      P.bMaps + P.szMaps < 2 ^ w ∧
      P.vLen ≤ P.nV ∧ P.eLen ≤ P.nE ∧ P.outLen ≤ P.outCap ∧
      P.c1 + P.c2 + P.c3 + P.c4 + P.c5 + P.c6 + 2000 ≤ P.budget⌝ *
    Assn.list P.cylP P.cylW * P.A_sph *
    P.A_coreV * P.A_coreE * P.A_regV * P.A_regE * P.A_z2 * P.A_side *
    P.A_gap * P.A_cut * P.A_join *
    Assn.free P.hp 8 *
    Assn.free (P.hp + 8) P.outReg *
    Assn.free P.bLoad (6 * P.sphLen + 6) *
    Assn.free P.bPeel (17 * P.sphLen + 3) *
    Assn.free P.bSets P.szSets *
    Assn.free P.bRay P.szRay *
    Assn.free P.bMaps P.szMaps *
    $ (P.budget : ℤ)
  post _ args ret :=
    let vListP := P.hp + 8
    let eListP := vListP + P.vLen
    let rayEndP := eListP + P.eLen
    let outP := rayEndP + P.nG
    ⨆ k : α,
      ⌜args = [P.n, P.m, P.o, P.rev, P.cylP, P.cylW.length, P.sphP, P.sphLen,
               P.coreVP, P.coreEP, P.regVP, P.regEP, P.z2P, P.sideP,
               P.gapP, P.cutP, P.joinP, P.nG, P.hp] ∧
        ret = outP + P.outLen⌝ *
      Assn.list P.cylP P.cylW * P.A_sph *
      P.A_coreV * P.A_coreE * P.A_regV * P.A_regE * P.A_z2 * P.A_side *
      P.A_gap * P.A_cut * P.A_join *
      Assn.list P.hp [outP, P.outLen, rayEndP, P.nG, vListP, P.vLen, eListP, P.eLen] *
      P.A_vList * P.A_eList * P.A_rayEnds * P.A_out *
      Assn.free (outP + P.outLen) (P.outReg - (P.vLen + P.eLen + P.nG + P.outLen)) *
      P.H_load * P.H_peel k * P.H_sets * P.H_ray * P.H_maps

private theorem se_heap_eq {w : ℕ} {p : Program} {names : List String}
    {l : List ℕ} {c : ℤ} {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hh : Hs.prod = Hs'.prod) (hse : SE w p names l c Hs' s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at hse ⊢; rwa [hh]

private theorem mul16_le_right {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 A B : Assn}
    (h : A ≤ B) :
    a0 * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * (a8 * (a9 * (a10 * (a11 * (a12 * (a13 * (a14 * (a15 * A))))))))))))))) ≤
    a0 * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * (a8 * (a9 * (a10 * (a11 * (a12 * (a13 * (a14 * (a15 * B))))))))))))))) :=
  Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
    (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
    (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
    (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
    (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
    (Assn.mul_le_mul_of_le le_rfl h)))))))))))))))

private theorem perm_core_hdr {h8 f1 f2 ct c s g j ar hl hp hs hr hm ao fr : Assn} :
    h8 * (f1 * (f2 * (ct * (c * (s * (g * (j * (ar * (hl * (hp * (hs * (hr * (hm * (ao * fr)))))))))))))) =
    h8 * ((c * s * f1 * (g * ct * j)) * (f2 * ar * ao * fr * hl * hp * hs * hr * hm)) := by
  simp only [mul_left_comm, mul_comm]

private theorem free_used_eq (hp vl el nG ol outReg : ℕ) :
    Assn.free (hp + 8 + vl + el + nG + ol) (outReg - (vl + el + nG + ol)) =
      Assn.free (hp + (8 + vl + el + nG + ol)) (8 + outReg - (8 + vl + el + nG + ol)) := by
  congr 1 <;> omega

private theorem perm_core_mid {g ct j h8 br bm hl c s rv re cv ce z sd hpe hs av ae fr : Assn} :
    g * (ct * (j * (h8 * (br * (bm * (hl * (c * (s * (rv * (re * (cv * (ce * (z * (sd * (hpe * (hs * (av * (ae * fr)))))))))))))))))) =
    c * (s * (g * (ct * (j * (hl * (hpe * (hs * (br * (bm * (fr *
      (h8 * (cv * ce * rv * re * z * sd) * (av * ae)))))))))))) := by
  simp only [mul_left_comm, mul_comm]

private theorem perm_core_post {hdr c s f1 g ct j f2 ar ao fr hl hp hs hr hm : Assn} :
    hdr * ((c * s * f1 * (g * ct * j)) * (f2 * ar * ao * fr * hl * hp * hs * hr * hm)) =
    c * s * f1 * g * ct * j * hdr * f2 * ar * ao * fr * hl * hp * hs * hr * hm := by
  simp only [mul_left_comm, mul_comm]

/-! ## 1. Split `corePlain_meets` into 2 halves + `PackAtom` + `se_store_hdr` -/

private theorem corePlain_tail {α : Type} {w : ℕ} {p : Program}
    {stage3P stage4P stage5P stage6P : ℕ} (P : CorePlain α)
    (hS3 : Meets w p stage3P (s3PlainSpec P))
    (hS4 : Meets w p stage4P (s4PlainSpec P))
    (hS5 : Meets w p stage5P (s5PlainSpec P))
    (hS6 : Meets w p stage6P (s6PlainSpec P))
    {t1 t2 : ℕ} {k2 : α} {c : ℤ} {Q : Outcome → Regs → Assn}
    (hszSetsEq : P.szSets = 4 * P.nV + 4 * P.nE + 2 * P.sphLen + 5 + 32 * (P.nV + P.nE + P.sphLen + 1))
    (h40W : 40 * (P.n + 1) < 2 ^ w)
    (_hsumW : P.cylW.length + P.sphLen + P.nG + 1 < 2 ^ w)
    (_hw_bMaps : P.bMaps < 2 ^ w)
    (_hw_bRay : P.bRay + P.szRay < 2 ^ w)
    (hw_bSets : P.bSets + P.szSets < 2 ^ w)
    (hw_bPeel : P.bPeel + 17 * P.sphLen + 3 < 2 ^ w)
    (hw_bLoad : P.bLoad + 6 * P.sphLen + 6 < 2 ^ w)
    (hw_outReg : P.hp + 8 + P.outReg < 2 ^ w)
    (hbLoadEq : P.bLoad = P.hp + 8 + P.outReg)
    (hbPeelEq : P.bPeel = P.bLoad + 6 * P.sphLen + 6)
    (hbSetsEq : P.bSets = P.bPeel + 17 * P.sphLen + 3)
    (hbRayEq : P.bRay = P.bSets + P.szSets)
    (hbMapsEq : P.bMaps = P.bRay + P.szRay)
    (houtRegEq : P.outReg = P.nV + P.nE + P.nG + P.outCap)
    (hvLe : P.vLen ≤ P.nV) (heLe : P.eLen ≤ P.nE) (houtLe : P.outLen ≤ P.outCap)
    (hCost : (P.c3 + P.c4 + P.c5 + P.c6 + 700 : ℕ) ≤ c)
    (hQ : ∀ (k6 : α) (r : Regs),
      let vListP := P.hp + 8
      let eListP := vListP + P.vLen
      let rayEndP := eListP + P.eLen
      let outP := rayEndP + P.nG
      Assn.list P.cylP P.cylW * P.A_sph *
      (P.A_coreV * P.A_coreE * P.A_regV * P.A_regE * P.A_z2 * P.A_side) *
      P.A_gap * P.A_cut * P.A_join *
      Assn.list P.hp [outP, P.outLen, rayEndP, P.nG, vListP, P.vLen, eListP, P.eLen] *
      (P.A_vList * P.A_eList) * P.A_rayEnds * P.A_out *
      Assn.free (outP + P.outLen) (P.outReg - (P.vLen + P.eLen + P.nG + P.outLen)) *
      P.H_load * P.H_peel k6 * P.H_sets * P.H_ray * P.H_maps ≤
      Q (.returned (outP + P.outLen)) r) :
    SE w p
      ["n", "m", "o", "rev", "cylP", "cylLen", "sphP", "sphLen",
       "coreVP", "coreEP", "regVP", "regEP", "z2P", "sideP", "gapP", "cutP", "joinP", "nG", "hp",
       "p1", "nV", "nE", "outCap", "outReg", "bLoad", "bPeel", "bSets", "szSets", "bRay", "szRay", "bMaps",
       "t1", "t2", "t3", "t4", "cur1", "outLen",
       "setsResP", "vLen", "eLen", "vListP", "eListP", "rayEndP", "outP"]
      [P.n, P.m, P.o, P.rev, P.cylP, P.cylW.length, P.sphP, P.sphLen,
       P.coreVP, P.coreEP, P.regVP, P.regEP, P.z2P, P.sideP, P.gapP, P.cutP, P.joinP, P.nG, P.hp,
       P.p1, P.nV, P.nE, P.outCap, P.outReg, P.bLoad, P.bPeel, P.bSets, P.szSets, P.bRay, P.szRay, P.bMaps,
       t1, t2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      c
      [Assn.list P.cylP P.cylW, P.A_sph, P.A_gap, P.A_cut, P.A_join,
       P.H_load, P.H_peel k2, P.H_sets, Assn.free P.bRay P.szRay, Assn.free P.bMaps P.szMaps,
       Assn.free (P.hp + 8 + P.vLen + P.eLen) (P.outReg - (P.vLen + P.eLen)),
       packAssn (Assn.free P.hp 8 *
         (P.A_coreV * P.A_coreE * P.A_regV * P.A_regE * P.A_z2 * P.A_side) *
         (P.A_vList * P.A_eList))]
      (Stmt.seq (.call 33 stage3P [.reg 0, .reg 1, .reg 20, .reg 21, .reg 17, .reg 4, .reg 6, .reg 7, .reg 14, .reg 15, .reg 26, .reg 28, .reg 18])
       (Stmt.seq (.call 34 stage4P [.reg 1, .reg 20, .reg 21, .reg 6, .reg 7, .reg 24, .reg 25, .reg 26, .reg 30])
        (Stmt.seq (.call 35 stage5P [.reg 0, .reg 1, .reg 3, .reg 20, .reg 21, .reg 17, .reg 4, .reg 6, .reg 7, .reg 24, .reg 25, .reg 26, .reg 30, .reg 18])
         (Stmt.seq (.call 36 stage6P [.reg 0, .reg 1, .reg 20, .reg 21, .reg 17, .reg 4, .reg 6, .reg 7, .reg 14, .reg 16, .reg 24, .reg 25, .reg 26, .reg 28, .reg 30, .reg 18, .reg 35])
          (Stmt.seq (.assign 37 (.bin .add (.bin .add (.bin .add (.reg 26) (.bin .mul (.const 4) (.reg 20))) (.bin .mul (.const 4) (.reg 21))) (.bin .mul (.const 2) (.reg 7))))
           (Stmt.seq (.assign 38 (.load (.reg 37)))
            (Stmt.seq (.assign 39 (.load (.bin .add (.reg 37) (.const 1))))
             (Stmt.seq (.assign 40 (.bin .add (.reg 18) (.const 8)))
              (Stmt.seq (.assign 41 (.bin .add (.reg 40) (.reg 38)))
               (Stmt.seq (.assign 42 (.bin .add (.reg 41) (.reg 39)))
                (Stmt.seq (.assign 43 (.bin .add (.reg 42) (.reg 17)))
                 (storeHdrStmt 18 0 [43, 36, 42, 17, 40, 38, 41, 39]
                   (.ret (.bin .add (.reg 43) (.reg 36)))))))))))))))
      Q := by
  let F1 : Assn := P.A_coreV * P.A_coreE * P.A_regV * P.A_regE * P.A_z2 * P.A_side
  let F2 : Assn := P.A_vList * P.A_eList
  obtain ⟨F0, hF0⟩ := pack_exists (Assn.free P.hp 8 * F1 * F2)
  sep_apply (show packAssn (Assn.free P.hp 8 * F1 * F2) = packAssn F0 by rw [packAssn_eq, hF0])
  -- Stages 3–6
  sep_step from ()
  sep_step from k2
  rename' k' => k4
  sep_step from k4
  rename' k' => k5
  sep_step from k5
  rename' k' => k6
  -- Read `vLen`, `eLen` from `setsResP`, compute `vListP, eListP, rayEndP, outP`
  have hw_setsRes : P.bSets + 4 * P.nV + 4 * P.nE + 2 * P.sphLen + 5 < 2 ^ w := by wr_omega
  have hsetsUnf : P.H_sets = P.H_setsBody *
      Assn.list (P.bSets + 4 * P.nV + 4 * P.nE + 2 * P.sphLen)
        [P.vLen, P.eLen, P.vCtrLen, P.eCtrLen, P.nSurv] := rfl
  sep_apply hsetsUnf
  sep_step; subst setsResP
  sep_step; subst vLen
  sep_step; subst eLen
  sep_apply hsetsUnf.symm
  sep_step; subst vListP
  sep_step; subst eListP
  sep_step; subst rayEndP
  sep_step; subst outP
  -- Unpack `F0` (only 4 atoms!), move `Assn.free P.hp 8` to head, store 8-word header in ONE step!
  sep_apply hF0.symm
  refine se_heap_eq
    (Hs' := Assn.free P.hp 8 ::
      [(Assn.list P.cylP P.cylW * P.A_sph * F1 * (P.A_gap * P.A_cut * P.A_join)) *
       (F2 * P.A_rayEnds * P.A_out *
        Assn.free (P.hp + 8 + P.vLen + P.eLen + P.nG + P.outLen)
          (P.outReg - (P.vLen + P.eLen + P.nG + P.outLen)) *
        P.H_load * P.H_peel k6 * P.H_sets * P.H_ray * P.H_maps)])
    (by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact perm_core_hdr) ?_
  refine se_store_hdr (rBase := 18) (h := P.hp) (off := 0) (rs := [43, 36, 42, 17, 40, 38, 41, 39])
    rfl (by simp only [List.length_cons, List.length_nil]; wr_omega) ?_
  refine SE.ret (v := P.hp + 8 + P.vLen + P.eLen + P.nG + P.outLen)
    (EvalsTo.add (EvalsTo.reg 43) (EvalsTo.reg 36) (by wr_omega))
    (n := 4) rfl
    (c' := c - (158 + P.c3 + P.c4 + P.c5 + P.c6 : ℕ))
    (by simp only [List.length_cons, List.length_nil]; push_cast; ring) ?_
  have hc_nonneg : (0 : ℤ) ≤ c - (158 + P.c3 + P.c4 + P.c5 + P.c6 : ℕ) := by
    push_cast at hCost ⊢; linarith
  refine le_trans ?_ (Assn.mul_le_mul_of_le (hQ k6 _) (Assn.noDebt_credits hc_nonneg))
  simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
  rw [mul_comm ($ _)]
  exact Assn.mul_le_mul_of_le (le_of_eq perm_core_post) le_rfl

private theorem corePlain_meets {α : Type} {w : ℕ} {p : Program}
    {f stage1P stage2P stage3P stage4P stage5P stage6P : ℕ} (P : CorePlain α)
    (hp : p.procs[f]? = some (l107ChildCylCore stage1P stage2P stage3P stage4P stage5P stage6P))
    (hS1 : Meets w p stage1P (s1PlainSpec P))
    (hS2 : Meets w p stage2P (s2PlainSpec P))
    (hS3 : Meets w p stage3P (s3PlainSpec P))
    (hS4 : Meets w p stage4P (s4PlainSpec P))
    (hS5 : Meets w p stage5P (s5PlainSpec P))
    (hS6 : Meets w p stage6P (s6PlainSpec P)) :
    Meets w p f (corePlainSpec w P) := by
  sep_enter _ with houtCapEq houtRegEq hbLoadEq hbPeelEq hbSetsEq hszSetsEq hbRayEq hszRayEq
    hbMapsEq hszMapsEq hcyl2Lt hcylG2 hp1Lt hcylGnV hcylGnE hm3n h3nW h40W hsumW hcylW hbMapsW
    hvLe heLe houtLe hcost
  generalize hPost : (fun (o : Outcome) (_ : Regs) => (corePlainSpec w P).post () _ o.value) = postFn
  have hw_bMaps : P.bMaps < 2 ^ w := by wr_omega
  have hw_bRay : P.bRay + P.szRay < 2 ^ w := by wr_omega
  have hw_bSets : P.bSets + P.szSets < 2 ^ w := by wr_omega
  have hw_bPeel : P.bPeel + 17 * P.sphLen + 3 < 2 ^ w := by wr_omega
  have hw_bLoad : P.bLoad + 6 * P.sphLen + 6 < 2 ^ w := by wr_omega
  have hw_outReg : P.hp + 8 + P.outReg < 2 ^ w := by wr_omega
  have hw_outCap : P.outCap < 2 ^ w := by wr_omega
  -- Pack ALL 17 untouched atoms during the 12 scalar/load steps (leaving ONLY 2 atoms!)
  obtain ⟨F_pre, hF_pre⟩ := pack_exists
    (P.A_sph * P.A_coreV * P.A_coreE * P.A_regV * P.A_regE * P.A_z2 * P.A_side *
      P.A_gap * P.A_cut * P.A_join * Assn.free P.hp 8 * Assn.free (P.hp + 8) P.outReg *
      Assn.free P.bLoad (6 * P.sphLen + 6) * Assn.free P.bPeel (17 * P.sphLen + 3) *
      Assn.free P.bSets P.szSets * Assn.free P.bRay P.szRay * Assn.free P.bMaps P.szMaps)
  sep_apply hF_pre
  sep_step
  have hp1_eq : p1 = P.p1 := by rw [hp1, ← List.getD_eq_getElem _ 0 hcyl2Lt]; exact hcylG2
  subst hp1_eq
  sep_step
  have hnV_eq : nV = P.nV := by rw [hnV, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hcylGnV
  subst hnV_eq
  sep_step
  have hnE_eq : nE = P.nE := by rw [hnE, ← List.getD_eq_getElem _ 0 hp1Lt]; exact hcylGnE
  subst hnE_eq
  have hw_40prod : 40 * (P.n + 1) * (P.cylW.length + P.sphLen + P.nG + 1) < 2 ^ w := by wr_omega
  sep_step; have houtCap_eq : outCap = P.outCap := by rw [houtCap, ← houtCapEq]
  subst houtCap_eq
  sep_step; have houtReg_eq : outReg = P.outReg := by rw [houtReg]; wr_omega
  subst houtReg_eq
  sep_step; have hbLoad_eq : bLoad = P.bLoad := by rw [hbLoad, ← hbLoadEq]
  subst hbLoad_eq
  sep_step; have hbPeel_eq : bPeel = P.bPeel := by rw [hbPeel, ← hbPeelEq]
  subst hbPeel_eq
  sep_step; have hbSets_eq : bSets = P.bSets := by rw [hbSets, ← hbSetsEq]
  subst hbSets_eq
  sep_step; have hszSets_eq : szSets = P.szSets := by rw [hszSets, ← hszSetsEq]
  subst hszSets_eq
  sep_step; have hbRay_eq : bRay = P.bRay := by rw [hbRay, ← hbRayEq]
  subst hbRay_eq
  sep_step; have hszRay_eq : szRay = P.szRay := by rw [hszRay, ← hszRayEq]
  subst hszRay_eq
  sep_step; have hbMaps_eq : bMaps = P.bMaps := by rw [hbMaps, ← hbMapsEq]
  subst hbMaps_eq
  -- Unpack `F_pre` and run Stages 1–2!
  sep_apply hF_pre.symm
  sep_step from ()
  rename' k => k1
  sep_step from k1
  rename' k' => k2
  -- Delegate Stages 3–6 + header store + return to `corePlain_tail`!
  refine se_heap_eq
    (by
      simp only [List.prod_cons, List.prod_nil, mul_one, packAssn_eq]
      exact perm_core_mid)
    (corePlain_tail P hS3 hS4 hS5 hS6 hszSetsEq h40W hsumW hw_bMaps hw_bRay hw_bSets hw_bPeel hw_bLoad
      hw_outReg hbLoadEq hbPeelEq hbSetsEq hbRayEq hbMapsEq houtRegEq hvLe heLe houtLe ?_ ?_)
  · push_cast at hcost ⊢; linarith
  · intro k6 r
    subst hPost
    dsimp only [corePlainSpec, Outcome.value]
    refine Assn.le_iSup_of k6 ?_
    rw [Assn.pure_of_holds ⟨rfl, rfl⟩, one_mul]
    exact le_of_eq (by simp only [mul_assoc])

/-! ## 2. Arithmetic bounds, stage-block collapse, and AC helpers -/

private lemma tri_of_pure_args {w : ℕ} {p : Program} {b : Stmt} {a a₀ : List ℕ}
    {P0 : Assn} {Q0 : Outcome → Regs → Assn}
    (h : a = a₀ → Tri w p (fun ρ => ⌜ρ = argRegs a⌝ * P0) b Q0) :
    Tri w p (fun ρ => ⌜ρ = argRegs a⌝ * (⌜a = a₀⌝ * P0)) b Q0 := by
  refine Tri.conseq (P := fun ρ => ⌜a = a₀⌝ * (⌜ρ = argRegs a⌝ * P0))
    (Tri.pure_pre h) (fun ρ => by rw [mul_left_comm]; exact Assn.le_mul_gc _)
    (fun _ _ => Assn.le_mul_gc _)

private lemma core_arith_bounds {w n m κop cylLen sphLen nG nV nE hp : ℕ}
    (hκ : κop ≤ 2) (_hm : m ≤ 3 * n) (hnV : nV ≤ cylLen) (hnE : 2 + 2 * nE ≤ cylLen)
    (hhp : hp + l107ChildCylCoreSpace n cylLen sphLen nG < 2 ^ w) :
    let outCap := l107CylOutCap n cylLen sphLen nG
    let outReg := nV + nE + nG + outCap
    let bLoad := hp + 8 + outReg
    let bPeel := bLoad + l107CylSzLoad sphLen
    let bSets := bPeel + l107CylSzPeel sphLen
    let bRay := bSets + l107CylSzSets sphLen nV nE
    let bMaps := bRay + l107CylSzRay n m sphLen nE
    2 < 2 ^ w ∧ 3 * n < 2 ^ w ∧ κop + 1 < 2 ^ w ∧ nV + 1 < 2 ^ w ∧ nE + 1 < 2 ^ w ∧
    l107CylCap sphLen < 2 ^ w ∧
    40 * (n + 1) < 2 ^ w ∧ cylLen + sphLen + nG + 1 < 2 ^ w ∧
    hp + 8 + outReg < 2 ^ w ∧
    bLoad + l107CylSzLoad sphLen < 2 ^ w ∧
    bPeel + l107CylSzPeel sphLen < 2 ^ w ∧
    bSets + l107CylSzSets sphLen nV nE < 2 ^ w ∧
    bRay + l107CylSzRay n m sphLen nE < 2 ^ w ∧
    bMaps + l107CylSzMaps sphLen < 2 ^ w ∧
    8 + nV + nE + nG + outCap + l107CylScrTotal n m sphLen nV nE ≤
      l107ChildCylCoreSpace n cylLen sphLen nG := by
  have hsp : 8 + nV + nE + nG + l107CylOutCap n cylLen sphLen nG +
      l107CylScrTotal n m sphLen nV nE ≤ l107ChildCylCoreSpace n cylLen sphLen nG :=
    l107CylCore_space_le hnV (by wr_omega)
  have hL : 1 ≤ cylLen + sphLen + nG + 1 := by wr_omega
  have h1 : cylLen + sphLen + nG + 1 ≤ (n + 1) * (cylLen + sphLen + nG + 1) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have h2 : n + 1 ≤ (n + 1) * (cylLen + sphLen + nG + 1) :=
    Nat.le_mul_of_pos_right _ hL
  have hspUnf : l107ChildCylCoreSpace n cylLen sphLen nG =
      200 * ((n + 1) * (cylLen + sphLen + nG + 1)) := by
    unfold l107ChildCylCoreSpace; ring
  have hscrUnf : l107CylScrTotal n m sphLen nV nE =
      l107CylSzLoad sphLen + l107CylSzPeel sphLen + l107CylSzSets sphLen nV nE +
      l107CylSzRay n m sphLen nE + l107CylSzMaps sphLen := rfl
  have hCylCap : l107CylCap sphLen = 3 * sphLen + 4 := rfl
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hsp⟩

private lemma core_merge_stage_blocks
    (hp n m cylLen sphLen nG nV nE used : ℕ)
    (hused : used ≤ 8 + nV + nE + nG + l107CylOutCap n cylLen sphLen nG)
    (hsp : 8 + nV + nE + nG + l107CylOutCap n cylLen sphLen nG +
        l107CylScrTotal n m sphLen nV nE ≤ l107ChildCylCoreSpace n cylLen sphLen nG)
    (s : L107CylCoreInput) (outM inTop otn : List ℕ)
    (hsph : sphLen = (s.d.sph s.o).words.length)
    (hnV : nV = s.S.graph.n) (hnE : nE = s.S.graph.m)
    (hn : n = s.n) (hm : m = s.m)
    (hv : L107Stage1OutValid s.toPeelInput outM inTop otn) :
    let outCap := l107CylOutCap n cylLen sphLen nG
    let outReg := nV + nE + nG + outCap
    let bLoad := hp + 8 + outReg
    let bPeel := bLoad + l107CylSzLoad sphLen
    let bSets := bPeel + l107CylSzPeel sphLen
    let bRay := bSets + l107CylSzSets sphLen nV nE
    let bMaps := bRay + l107CylSzRay n m sphLen nE
    let tail := bMaps + l107CylSzMaps sphLen
    Assn.free (hp + used) (8 + outReg - used) *
    l107Stage1LoadHeap s.toPeelInput bLoad *
    l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
    l107Stage2SetsHeap s bSets *
    l107Stage3RayHeap s bRay *
    l107Stage4MapsHeap s bMaps *
    Assn.free tail (l107ChildCylCoreSpace n cylLen sphLen nG -
      (8 + outReg + l107CylScrTotal n m sphLen nV nE)) ≤
    Assn.block (hp + used) (l107ChildCylCoreSpace n cylLen sphLen nG - used) := by
  subst hsph hnV hnE hn hm
  let outReg := s.S.graph.n + s.S.graph.m + nG + l107CylOutCap s.n cylLen (s.d.sph s.o).words.length nG
  let bLoad := hp + 8 + outReg
  let bPeel := bLoad + l107CylSzLoad (s.d.sph s.o).words.length
  let bSets := bPeel + l107CylSzPeel (s.d.sph s.o).words.length
  let bRay := bSets + l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m
  let bMaps := bRay + l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m
  have h1 := l107Stage1LoadHeap_le_block s.toPeelInput bLoad
  have h2 := l107Stage1PeelHeap_le_block s.toPeelInput bPeel hv
  have h3 := l107Stage2SetsHeap_le_block s bSets
  have h4 := l107Stage3RayHeap_le_block s bRay
  have h5 := l107Stage4MapsHeap_le_block s bMaps
  exact (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) h2) h3) h4) h5) le_rfl).trans
    (l107_merge_core_top hp s.n s.m cylLen (s.d.sph s.o).words.length nG s.S.graph.n s.S.graph.m used hused hsp)

private lemma core_pre_ac
    (P0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 F0 F1 F2 F3 F4 F5 F6 F7 C : Assn) :
    P0 * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * (A10 * (A11 *
      (F0 * (F1 * (F2 * (F3 * (F4 * (F5 * (F6 * (F7 * C))))))))))))))))))) =
    P0 * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * (A10 * (A11 *
      (F0 * (F1 * (F2 * (F3 * (F4 * (F5 * (F6 * (C * F7))))))))))))))))))) := by
  rw [mul_comm F7 C]

/-! ## 3. Main theorem: `l107ChildCylCore_meets` -/

/-! ## 2. Extracted `corePlainOf` and 6 stage specialization lemmas -/

attribute [local irreducible] l107Stage1LoadHeap l107Stage1PeelHeap l107Stage2SetsBody
  l107Stage3RayHeap l107Stage4MapsHeap l107Stage5EmitHeap

private abbrev CorePeelSub (s : L107CylCoreInput) :=
  { t : List ℕ × List ℕ × List ℕ // L107Stage1OutValid s.toPeelInput t.1 t.2.1 t.2.2 }

private noncomputable def corePlainOf (s : L107CylCoreInput)
    (cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1 : ℕ) :
    CorePlain (CorePeelSub s) :=
  let B := s.d.sph s.o
  let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
  let cylPartsL := cylParts s.T s.hR s.arcChoice s.hN s.P
  let sphLen := B.words.length
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let nG := s.nG s.o
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
  let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
  let rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP hm s.o k
  let cost := l107ChildCylCoreCost s.n cylEnc.length sphLen nG
  let nSurv := (B.l107PeelSurvKs s.m).length
  let hdrLen := 9 + 3 * s.q + 2 * nG + (1 + nSurv) + 2
  let outCap := l107CylOutCap s.n cylEnc.length sphLen nG
  let outReg := s.outReg
  let bLoad := hp_1 + 8 + outReg
  let bPeel := bLoad + l107CylSzLoad sphLen
  let bSets := bPeel + l107CylSzPeel sphLen
  let szSets := l107CylSzSets sphLen nV nE
  let bRay := bSets + szSets
  let szRay := l107CylSzRay s.n s.m sphLen nE
  let bMaps := bRay + szRay
  let szMaps := l107CylSzMaps sphLen
  { n := s.n, m := s.m, o := s.o.1, rev := (s.d.rev s.o).toNat,
    cylP := cylP, cylW := cylEnc, sphP := sphP, sphLen := sphLen,
    coreVP := coreVP, coreEP := coreEP, regVP := regVP, regEP := regEP,
    z2P := z2P, sideP := sideP, gapP := gapP, cutP := cutP, joinP := joinP,
    nG := nG, hp := hp_1, p1 := partStart cylPartsL 1, nV := nV, nE := nE,
    vLen := vList.length, eLen := eList.length, vCtrLen := V_ctr.length, eCtrLen := E_ctr.length,
    nSurv := nSurv, outLen := s.outWords.length,
    outCap := outCap, outReg := outReg, bLoad := bLoad, bPeel := bPeel,
    bSets := bSets, szSets := szSets, bRay := bRay, szRay := szRay,
    bMaps := bMaps, szMaps := szMaps,
    cur1 := fun k => hdrLen + (l107CylP0To3Parts (s.emitP03In k.1.2.2 0)).flatten.length,
    c1 := l107ChildCylStage1Cost sphLen,
    c2 := l107ChildCylStage2Cost nV nE sphLen,
    c3 := l107ChildCylStage3Cost s.n cylEnc.length sphLen,
    c4 := l107ChildCylStage4Cost sphLen,
    c5 := l107ChildCylStage5Cost s.n cylEnc.length sphLen nG,
    c6 := l107ChildCylStage6Cost s.n cylEnc.length sphLen nG,
    budget := cost,
    A_sph := Assn.list sphP B.words,
    A_coreV := Assn.list coreVP (setMask nV B.coreV),
    A_coreE := Assn.list coreEP (setMask nE B.coreE),
    A_regV := Assn.list regVP (setMask nV (s.d.regV s.m)),
    A_regE := Assn.list regEP (setMask nE (s.d.regE s.m)),
    A_z2 := Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)),
    A_side := Assn.list sideP (sideWords nV s.side),
    A_gap := Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1),
    A_cut := Assn.list cutP (List.ofFn fun k => s.d.cut s.o k),
    A_join := Assn.list joinP (List.ofFn fun k => s.d.join s.o k),
    H_load := l107Stage1LoadHeap s.toPeelInput bLoad,
    H_peel := fun k => l107Stage1PeelHeap s.toPeelInput bPeel k.1.1 k.1.2.1 k.1.2.2,
    H_setsBody := l107Stage2SetsBody s bSets,
    H_ray := l107Stage3RayHeap s bRay,
    H_maps := l107Stage4MapsHeap s bMaps,
    H_emit := fun k => l107Stage5EmitHeap s k.1.2.2 (hp_1 + 8 + vList.length + eList.length + nG)
      (outReg - (vList.length + eList.length + nG)),
    A_vList := Assn.list (hp_1 + 8) vList,
    A_eList := Assn.list (hp_1 + 8 + vList.length) eList,
    A_rayEnds := Assn.list (hp_1 + 8 + vList.length + eList.length) rayEnds,
    A_out := Assn.list (hp_1 + 8 + vList.length + eList.length + nG) s.outWords }

private lemma core_s1_plain {w : ℕ} {p : Program} {stage1P : ℕ}
    (s : L107CylCoreInput) (cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1 : ℕ)
    (hS1 : Meets w p stage1P ((l107ChildCylStage1Spec w).withCost fun s _ =>
      l107ChildCylStage1Cost s.B.words.length))
    (hw2 : 2 < 2 ^ w) (hsphP : sphP + (s.d.sph s.o).words.length < 2 ^ w)
    (hbLoadW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length < 2 ^ w)
    (hbPeelW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length < 2 ^ w) :
    Meets w p stage1P (s1PlainSpec (corePlainOf s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1)) := by
  obtain ⟨b1, hb1, ht1⟩ := hS1
  refine ⟨b1, hb1, fun _ a => ?_⟩
  dsimp only [s1PlainSpec, corePlainOf]; simp only [mul_assoc]
  refine tri_of_pure_args fun ha => (ht1 s.toPeelInput a).conseq (fun ρ => ?_) (fun o _ => ?_)
  · dsimp only [Spec.withCost, l107ChildCylStage1Spec]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    let bLoad := hp_1 + 8 + s.outReg
    let bPeel := bLoad + l107CylSzLoad (s.d.sph s.o).words.length
    refine Assn.le_iSup_of sphP (Assn.le_iSup_of bLoad (Assn.le_iSup_of bPeel ?_))
    simp only [mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul ⟨ha, hw2, hsphP, hbLoadW, hbPeelW⟩ le_rfl)
  · dsimp only [Spec.withCost, l107ChildCylStage1Spec]
    refine iSup_le fun sphP' => iSup_le fun bLoad' => iSup_le fun bPeel' =>
      iSup_le fun outM => iSup_le fun inTop => iSup_le fun otn => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ha', hr', hv'⟩ => ?_
    have heq := ha.symm.trans ha'
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨_, _, rfl, _, rfl, rfl⟩ := heq
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of ⟨(outM, inTop, otn), hv'⟩ ?_
    exact Assn.le_pure_mul ⟨ha, hr'⟩ le_rfl

private lemma core_s2_plain {w : ℕ} {p : Program} {stage2P : ℕ}
    (s : L107CylCoreInput) (cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1 : ℕ)
    (hS2 : Meets w p stage2P ((l107ChildCylStage2Spec w).withCost fun s _ =>
      l107ChildCylStage2Cost s.S.graph.n s.S.graph.m (s.d.sph s.o).words.length))
    (hGv : s.S.graph.IsValid) (hw2 : 2 < 2 ^ w) (hκW : s.κ.openings + 1 < 2 ^ w)
    (hnVW : s.S.graph.n + 1 < 2 ^ w) (hnEW : s.S.graph.m + 1 < 2 ^ w)
    (hcylP : cylP + (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length < 2 ^ w)
    (hsphP : sphP + (s.d.sph s.o).words.length < 2 ^ w)
    (hregVP : regVP + s.S.graph.n < 2 ^ w) (hregEP : regEP + s.S.graph.m < 2 ^ w)
    (hcoreVP : coreVP + s.S.graph.n < 2 ^ w) (hcoreEP : coreEP + s.S.graph.m < 2 ^ w)
    (hz2P : z2P + s.S.graph.n < 2 ^ w) (hsideP : sideP + s.S.graph.n < 2 ^ w)
    (hbPeelW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length < 2 ^ w)
    (hbSetsW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length +
      l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m < 2 ^ w)
    (hhpOutW : hp_1 + 8 + s.outReg < 2 ^ w) :
    Meets w p stage2P (s2PlainSpec (corePlainOf s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1)) := by
  obtain ⟨b2, hb2, ht2⟩ := hS2
  refine ⟨b2, hb2, fun k a => ?_⟩
  dsimp only [s2PlainSpec, corePlainOf]; simp only [mul_assoc]
  refine tri_of_pure_args fun ha => (ht2 s a).conseq (fun ρ => ?_) (fun o _ => ?_)
  · dsimp only [Spec.withCost, l107ChildCylStage2Spec]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    let bPeel := hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length
    let bSets := bPeel + l107CylSzPeel (s.d.sph s.o).words.length
    refine Assn.le_iSup_of cylP (Assn.le_iSup_of sphP (Assn.le_iSup_of regVP
      (Assn.le_iSup_of regEP (Assn.le_iSup_of coreVP (Assn.le_iSup_of coreEP
        (Assn.le_iSup_of z2P (Assn.le_iSup_of sideP (Assn.le_iSup_of bPeel
          (Assn.le_iSup_of bSets (Assn.le_iSup_of hp_1 (Assn.le_iSup_of k.1.1
            (Assn.le_iSup_of k.1.2.1 (Assn.le_iSup_of k.1.2.2 ?_)))))))))))))
    simp only [mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul
      ⟨ha, hGv, k.2, hw2, hκW, hnVW, hnEW, hcylP, hsphP, hregVP, hregEP,
        hcoreVP, hcoreEP, hz2P, hsideP, hbPeelW, hbSetsW, hhpOutW⟩ le_rfl)
  · dsimp only [Spec.withCost, l107ChildCylStage2Spec, l107Stage2SetsHeap, CorePlain.H_sets]
    refine iSup_le fun cylP' => iSup_le fun sphP' => iSup_le fun regVP' =>
      iSup_le fun regEP' => iSup_le fun coreVP' => iSup_le fun coreEP' =>
      iSup_le fun z2P' => iSup_le fun sideP' => iSup_le fun bPeel' =>
      iSup_le fun bSets' => iSup_le fun hp' => iSup_le fun outM' =>
      iSup_le fun inTop' => iSup_le fun otn' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ha', hr', hv'⟩ => ?_
    have heq := ha.symm.trans ha'
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨_, _, _, _, _, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of ⟨(outM', inTop', otn'), hv'⟩ ?_
    exact Assn.le_pure_mul ⟨ha, hr'⟩ le_rfl

private lemma core_s3_plain {w : ℕ} {p : Program} {stage3P : ℕ}
    (s : L107CylCoreInput) (cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1 : ℕ)
    (hS3 : Meets w p stage3P ((l107ChildCylStage3Spec w).withCost fun s _ =>
      l107ChildCylStage3Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length))
    (hw2 : 2 < 2 ^ w) (h3nW : 3 * s.n < 2 ^ w)
    (hcylP : cylP + (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length < 2 ^ w)
    (hsphP : sphP + (s.d.sph s.o).words.length < 2 ^ w)
    (hgapP : gapP + s.nG s.o < 2 ^ w) (hcutP : cutP + s.nG s.o < 2 ^ w)
    (hbSetsW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length +
      l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m < 2 ^ w)
    (hbRayW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length +
      l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m +
      l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m < 2 ^ w)
    (hhpOutW : hp_1 + 8 + s.outReg < 2 ^ w) :
    Meets w p stage3P (s3PlainSpec (corePlainOf s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1)) := by
  obtain ⟨b3, hb3, ht3⟩ := hS3
  refine ⟨b3, hb3, fun _ a => ?_⟩
  dsimp only [s3PlainSpec, corePlainOf]; simp only [mul_assoc]
  refine tri_of_pure_args fun ha => (ht3 s a).conseq (fun ρ => ?_) (fun o _ => ?_)
  · dsimp only [Spec.withCost, l107ChildCylStage3Spec, l107Stage2SetsHeap, CorePlain.H_sets]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    let bSets := hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length
    let bRay := bSets + l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m
    refine Assn.le_iSup_of cylP (Assn.le_iSup_of sphP (Assn.le_iSup_of gapP
      (Assn.le_iSup_of cutP (Assn.le_iSup_of bSets (Assn.le_iSup_of bRay (Assn.le_iSup_of hp_1 ?_))))))
    simp only [mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul
      ⟨ha, hw2, h3nW, hcylP, hsphP, hgapP, hcutP, hbSetsW, hbRayW, hhpOutW⟩ le_rfl)
  · dsimp only [Spec.withCost, l107ChildCylStage3Spec, l107Stage2SetsHeap, CorePlain.H_sets]
    refine iSup_le fun cylP' => iSup_le fun sphP' => iSup_le fun gapP' =>
      iSup_le fun cutP' => iSup_le fun bSets' => iSup_le fun bRay' => iSup_le fun hp' => ?_
    conv_lhs => simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ha', hr'⟩ => ?_
    have heq := ha.symm.trans ha'
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨_, _, _, _, _, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩ := heq
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [mul_assoc]
    exact Assn.le_pure_mul ⟨ha, hr'⟩ le_rfl

private lemma core_s4_plain {w : ℕ} {p : Program} {stage4P : ℕ}
    (s : L107CylCoreInput) (cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1 : ℕ)
    (hS4 : Meets w p stage4P ((l107ChildCylStage4Spec w).withCost fun s _ =>
      l107ChildCylStage4Cost (s.d.sph s.o).words.length))
    (hw2 : 2 < 2 ^ w) (hnVW : s.S.graph.n + 1 < 2 ^ w)
    (hcapW : l107CylCap (s.d.sph s.o).words.length < 2 ^ w)
    (hsphP : sphP + (s.d.sph s.o).words.length < 2 ^ w)
    (hbLoadW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length < 2 ^ w)
    (hbPeelW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length < 2 ^ w)
    (hbSetsW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length +
      l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m < 2 ^ w)
    (hbMapsW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length +
      l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m +
      l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m +
      l107CylSzMaps (s.d.sph s.o).words.length < 2 ^ w) :
    Meets w p stage4P (s4PlainSpec (corePlainOf s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1)) := by
  obtain ⟨b4, hb4, ht4⟩ := hS4
  refine ⟨b4, hb4, fun k a => ?_⟩
  dsimp only [s4PlainSpec, corePlainOf]; simp only [mul_assoc]
  refine tri_of_pure_args fun ha => (ht4 s a).conseq (fun ρ => ?_) (fun o _ => ?_)
  · dsimp only [Spec.withCost, l107ChildCylStage4Spec, l107Stage2SetsHeap, CorePlain.H_sets]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    let bLoad := hp_1 + 8 + s.outReg
    let bPeel := bLoad + l107CylSzLoad (s.d.sph s.o).words.length
    let bSets := bPeel + l107CylSzPeel (s.d.sph s.o).words.length
    let bMaps := bSets + l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m +
      l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m
    refine Assn.le_iSup_of sphP (Assn.le_iSup_of bLoad (Assn.le_iSup_of bPeel
      (Assn.le_iSup_of bSets (Assn.le_iSup_of bMaps (Assn.le_iSup_of k.1.1
        (Assn.le_iSup_of k.1.2.1 (Assn.le_iSup_of k.1.2.2 ?_)))))))
    simp only [mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul
      ⟨ha, k.2, hw2, hnVW, hcapW, hsphP, hbLoadW, hbPeelW, hbSetsW, hbMapsW⟩ le_rfl)
  · dsimp only [Spec.withCost, l107ChildCylStage4Spec, l107Stage2SetsHeap, CorePlain.H_sets]
    refine iSup_le fun sphP' => iSup_le fun bLoad' => iSup_le fun bPeel' =>
      iSup_le fun bSets' => iSup_le fun bMaps' => iSup_le fun outM' =>
      iSup_le fun inTop' => iSup_le fun otn' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ha', hr', hv'⟩ => ?_
    have heq := ha.symm.trans ha'
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨_, _, _, rfl, _, rfl, rfl, rfl, rfl⟩ := heq
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of ⟨(outM', inTop', otn'), hv'⟩ ?_
    exact Assn.le_pure_mul ⟨ha, hr'⟩ le_rfl

private lemma core_s5_plain {w : ℕ} {p : Program} {stage5P : ℕ}
    (s : L107CylCoreInput) (cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1 : ℕ)
    (hS5 : Meets w p stage5P ((l107ChildCylStage5Spec w).withCost fun s _ =>
      l107ChildCylStage5Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length (s.nG s.o)))
    (hGv : s.S.graph.IsValid) (hw2 : 2 < 2 ^ w) (h3nW : 3 * s.n < 2 ^ w)
    (hcylP : cylP + (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length < 2 ^ w)
    (hsphP : sphP + (s.d.sph s.o).words.length < 2 ^ w)
    (hbLoadW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length < 2 ^ w)
    (hbPeelW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length < 2 ^ w)
    (hbSetsW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length +
      l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m < 2 ^ w)
    (hbMapsW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length +
      l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m +
      l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m +
      l107CylSzMaps (s.d.sph s.o).words.length < 2 ^ w)
    (hhpOutW : hp_1 + 8 + s.outReg < 2 ^ w) :
    Meets w p stage5P (s5PlainSpec (corePlainOf s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1)) := by
  obtain ⟨b5, hb5, ht5⟩ := hS5
  refine ⟨b5, hb5, fun k a => ?_⟩
  dsimp only [s5PlainSpec, corePlainOf]; simp only [mul_assoc]
  refine tri_of_pure_args fun ha => (ht5 s a).conseq (fun ρ => ?_) (fun o _ => ?_)
  · dsimp only [Spec.withCost, l107ChildCylStage5Spec, l107Stage2SetsHeap, CorePlain.H_sets]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    let bLoad := hp_1 + 8 + s.outReg
    let bPeel := bLoad + l107CylSzLoad (s.d.sph s.o).words.length
    let bSets := bPeel + l107CylSzPeel (s.d.sph s.o).words.length
    let bMaps := bSets + l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m +
      l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m
    refine Assn.le_iSup_of cylP (Assn.le_iSup_of sphP (Assn.le_iSup_of bLoad
      (Assn.le_iSup_of bPeel (Assn.le_iSup_of bSets (Assn.le_iSup_of bMaps
        (Assn.le_iSup_of hp_1 (Assn.le_iSup_of k.1.1
          (Assn.le_iSup_of k.1.2.1 (Assn.le_iSup_of k.1.2.2 ?_)))))))))
    simp only [mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul
      ⟨ha, hGv, k.2, hw2, h3nW, hcylP, hsphP, hbLoadW, hbPeelW, hbSetsW, hbMapsW, hhpOutW⟩ le_rfl)
  · dsimp only [Spec.withCost, l107ChildCylStage5Spec, l107Stage2SetsHeap, CorePlain.H_sets]
    refine iSup_le fun cylP' => iSup_le fun sphP' => iSup_le fun bLoad' =>
      iSup_le fun bPeel' => iSup_le fun bSets' => iSup_le fun bMaps' =>
      iSup_le fun hp' => iSup_le fun outM' => iSup_le fun inTop' => iSup_le fun otn' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ha', hr', hv'⟩ => ?_
    have heq := ha.symm.trans ha'
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨_, _, _, _, _, _, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩ := heq
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of ⟨(outM', inTop', otn'), hv'⟩ ?_
    exact Assn.le_pure_mul ⟨ha, hr'⟩ le_rfl

private lemma core_s6_plain {w : ℕ} {p : Program} {stage6P : ℕ}
    (s : L107CylCoreInput) (cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1 : ℕ)
    (hS6 : Meets w p stage6P ((l107ChildCylStage6Spec w).withCost fun s _ =>
      l107ChildCylStage6Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length (s.nG s.o)))
    (hGv : s.S.graph.IsValid) (hw2 : 2 < 2 ^ w) (h3nW : 3 * s.n < 2 ^ w)
    (hcylP : cylP + (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length < 2 ^ w)
    (hsphP : sphP + (s.d.sph s.o).words.length < 2 ^ w)
    (hgapP : gapP + s.nG s.o < 2 ^ w) (hjoinP : joinP + s.nG s.o < 2 ^ w)
    (hbLoadW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length < 2 ^ w)
    (hbPeelW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length < 2 ^ w)
    (hbSetsW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length +
      l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m < 2 ^ w)
    (hbRayW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length +
      l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m +
      l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m < 2 ^ w)
    (hbMapsW : hp_1 + 8 + s.outReg + l107CylSzLoad (s.d.sph s.o).words.length +
      l107CylSzPeel (s.d.sph s.o).words.length +
      l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m +
      l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m +
      l107CylSzMaps (s.d.sph s.o).words.length < 2 ^ w)
    (hhpOutW : hp_1 + 8 + s.outReg < 2 ^ w) :
    Meets w p stage6P (s6PlainSpec (corePlainOf s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1)) := by
  obtain ⟨b6, hb6, ht6⟩ := hS6
  refine ⟨b6, hb6, fun k a => ?_⟩
  dsimp only [s6PlainSpec, corePlainOf]; simp only [mul_assoc]
  refine tri_of_pure_args fun ha => (ht6 s a).conseq (fun ρ => ?_) (fun o _ => ?_)
  · dsimp only [Spec.withCost, l107ChildCylStage6Spec, l107Stage2SetsHeap, CorePlain.H_sets]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    let bLoad := hp_1 + 8 + s.outReg
    let bPeel := bLoad + l107CylSzLoad (s.d.sph s.o).words.length
    let bSets := bPeel + l107CylSzPeel (s.d.sph s.o).words.length
    let bRay := bSets + l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m
    let bMaps := bRay + l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m
    refine Assn.le_iSup_of cylP (Assn.le_iSup_of sphP (Assn.le_iSup_of gapP
      (Assn.le_iSup_of joinP (Assn.le_iSup_of bLoad (Assn.le_iSup_of bPeel
        (Assn.le_iSup_of bSets (Assn.le_iSup_of bRay (Assn.le_iSup_of bMaps
          (Assn.le_iSup_of hp_1 (Assn.le_iSup_of k.1.1
            (Assn.le_iSup_of k.1.2.1 (Assn.le_iSup_of k.1.2.2 ?_))))))))))))
    simp only [mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul
      ⟨ha, hGv, k.2, hw2, h3nW, hcylP, hsphP, hgapP, hjoinP,
        hbLoadW, hbPeelW, hbSetsW, hbRayW, hbMapsW, hhpOutW⟩ le_rfl)
  · dsimp only [Spec.withCost, l107ChildCylStage6Spec, l107Stage2SetsHeap, CorePlain.H_sets]
    refine iSup_le fun cylP' => iSup_le fun sphP' => iSup_le fun gapP' =>
      iSup_le fun joinP' => iSup_le fun bLoad' => iSup_le fun bPeel' =>
      iSup_le fun bSets' => iSup_le fun bRay' => iSup_le fun bMaps' =>
      iSup_le fun hp' => iSup_le fun outM' => iSup_le fun inTop' => iSup_le fun otn' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ha', hr', hv'⟩ => ?_
    have heq := ha.symm.trans ha'
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨_, _, _, _, _, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := heq
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of ⟨(outM', inTop', otn'), hv'⟩ ?_
    exact Assn.le_pure_mul ⟨ha, hr'⟩ le_rfl

private lemma core_post_entail {w : ℕ} (s : L107CylCoreInput)
    (cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1 : ℕ)
    (args : List ℕ) (o : Outcome)
    (hargs : args = [s.n, s.m, s.o.1, (s.d.rev s.o).toNat, cylP,
        (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length, sphP, (s.d.sph s.o).words.length,
        coreVP, coreEP, regVP, regEP, z2P, sideP, gapP, cutP, joinP, s.nG s.o, hp_1])
    (hvList_le : (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)).length ≤ s.S.graph.n)
    (heList_le : (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length ≤ s.S.graph.m)
    (houtLen_le : s.outWords.length ≤ l107CylOutCap s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
      (s.d.sph s.o).words.length (s.nG s.o))
    (hsp : 8 + s.S.graph.n + s.S.graph.m + s.nG s.o +
        l107CylOutCap s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
          (s.d.sph s.o).words.length (s.nG s.o) +
        l107CylScrTotal s.n s.m (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m ≤
      l107ChildCylCoreSpace s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length (s.nG s.o)) :
    let P := corePlainOf s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let sphLen := (s.d.sph s.o).words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let nG := s.nG s.o
    let space := l107ChildCylCoreSpace s.n cylEnc.length sphLen nG
    let tail := hp_1 + 8 + s.outReg + l107CylSzLoad sphLen + l107CylSzPeel sphLen +
      l107CylSzSets sphLen nV nE + l107CylSzRay s.n s.m sphLen nE + l107CylSzMaps sphLen
    let A_tail : Assn := Assn.free tail (space - (8 + s.outReg + l107CylScrTotal s.n s.m sphLen nV nE))
    (corePlainSpec w P).post () args o.value * A_tail ≤
      (l107ChildCylCoreSpec w).post s args o.value * Assn.gc := by
  dsimp only [corePlainSpec, l107ChildCylCoreSpec]
  let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
  let sphLen := (s.d.sph s.o).words.length
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let nG := s.nG s.o
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let space := l107ChildCylCoreSpace s.n cylEnc.length sphLen nG
  conv_lhs => simp only [Assn.iSup_mul]
  refine iSup_le fun k => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨_, hret'⟩ => ?_
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine Assn.le_iSup_of cylP ?_; refine Assn.le_iSup_of sphP ?_; refine Assn.le_iSup_of coreVP ?_
  refine Assn.le_iSup_of coreEP ?_; refine Assn.le_iSup_of regVP ?_; refine Assn.le_iSup_of regEP ?_
  refine Assn.le_iSup_of z2P ?_; refine Assn.le_iSup_of sideP ?_; refine Assn.le_iSup_of gapP ?_
  refine Assn.le_iSup_of cutP ?_; refine Assn.le_iSup_of joinP ?_; refine Assn.le_iSup_of hp_1 ?_
  refine Assn.le_iSup_of s.chData ?_
  let used := 8 + vList.length + eList.length + nG + s.outWords.length
  have hused_le_reg : used ≤ 8 + nV + nE + nG + l107CylOutCap s.n cylEnc.length sphLen nG := by
    dsimp only [used, vList, eList, cylEnc, sphLen, nV, nE, nG]; wr_omega
  have hused_le_sp : used ≤ space :=
    le_trans hused_le_reg (le_trans (Nat.le_add_right _ _) hsp)
  have hret_eq : o.value = hp_1 + used := by
    rw [hret']; dsimp only [corePlainOf, used, vList, eList, nG, nV, nE]; wr_omega
  have hpostFact :
      args = [s.n, s.m, s.o.1, (s.d.rev s.o).toNat, cylP, cylEnc.length, sphP, sphLen,
              coreVP, coreEP, regVP, regEP, z2P, sideP, gapP, cutP, joinP, nG, hp_1] ∧
      used ≤ space ∧ o.value = hp_1 + used := ⟨hargs, hused_le_sp, hret_eq⟩
  have hmulA : ∀ a b c : Assn, (a * b) * c = a * (b * c) := mul_assoc
  refine Assn.le_pure_mul hpostFact ?_
  have hfreeOut := free_used_eq hp_1 vList.length eList.length nG s.outWords.length s.outReg
  have hmerge := core_merge_stage_blocks hp_1 s.n s.m cylEnc.length sphLen nG nV nE used
    hused_le_reg hsp s k.1.1 k.1.2.1 k.1.2.2 rfl rfl rfl rfl rfl k.2
  simp only [l107Stage2SetsHeap, hmulA] at hmerge
  dsimp only [corePlainOf, CorePlain.H_sets]
  rw [hfreeOut]
  dsimp only [L107CylCoreInput.outWords]
  simp only [hmulA]
  exact mul16_le_right hmerge

/-- `l107ChildCylCore` meets `l107ChildCylCoreSpec w` given Stages 1–6 by their specifications. -/
public theorem l107ChildCylCore_meets {w : ℕ} {p : Program}
    {f stage1P stage2P stage3P stage4P stage5P stage6P : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylCore stage1P stage2P stage3P stage4P stage5P stage6P))
    (hS1 : Meets w p stage1P ((l107ChildCylStage1Spec w).withCost fun s _ =>
      l107ChildCylStage1Cost s.B.words.length))
    (hS2 : Meets w p stage2P ((l107ChildCylStage2Spec w).withCost fun s _ =>
      l107ChildCylStage2Cost s.S.graph.n s.S.graph.m (s.d.sph s.o).words.length))
    (hS3 : Meets w p stage3P ((l107ChildCylStage3Spec w).withCost fun s _ =>
      l107ChildCylStage3Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length))
    (hS4 : Meets w p stage4P ((l107ChildCylStage4Spec w).withCost fun s _ =>
      l107ChildCylStage4Cost (s.d.sph s.o).words.length))
    (hS5 : Meets w p stage5P ((l107ChildCylStage5Spec w).withCost fun s _ =>
      l107ChildCylStage5Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length (s.nG s.o)))
    (hS6 : Meets w p stage6P ((l107ChildCylStage6Spec w).withCost fun s _ =>
      l107ChildCylStage6Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length (s.nG s.o))) :
    Meets w p f (l107ChildCylCoreSpec w) := by
  refine ⟨_, hp, fun s args => ?_⟩
  let B := s.d.sph s.o
  let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
  let sphLen := B.words.length
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let nG := s.nG s.o
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let space := l107ChildCylCoreSpace s.n cylEnc.length sphLen nG
  let cost := l107ChildCylCoreCost s.n cylEnc.length sphLen nG
  dsimp only [l107ChildCylCoreSpec]
  simp only [Assn.mul_iSup]
  refine Tri.exists_pre fun cylP => Tri.exists_pre fun sphP => Tri.exists_pre fun coreVP =>
    Tri.exists_pre fun coreEP => Tri.exists_pre fun regVP => Tri.exists_pre fun regEP =>
    Tri.exists_pre fun z2P => Tri.exists_pre fun sideP => Tri.exists_pre fun gapP =>
    Tri.exists_pre fun cutP => Tri.exists_pre fun joinP => Tri.exists_pre fun hp_1 => ?_
  refine Tri.conseq (P := fun ρ => ⌜args = [s.n, s.m, s.o.1, (s.d.rev s.o).toNat, cylP,
        cylEnc.length, sphP, sphLen, coreVP, coreEP, regVP, regEP, z2P, sideP,
        gapP, cutP, joinP, nG, hp_1] ∧
      s.S.graph.IsValid ∧
      cylP + cylEnc.length < 2 ^ w ∧ sphP + sphLen < 2 ^ w ∧
      coreVP + nV < 2 ^ w ∧ coreEP + nE < 2 ^ w ∧
      regVP + nV < 2 ^ w ∧ regEP + nE < 2 ^ w ∧
      z2P + nV < 2 ^ w ∧ sideP + nV < 2 ^ w ∧
      gapP + nG < 2 ^ w ∧ cutP + nG < 2 ^ w ∧ joinP + nG < 2 ^ w ∧
      hp_1 + space < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ *
       Assn.list cylP cylEnc * Assn.list sphP B.words *
       Assn.list coreVP (setMask nV B.coreV) * Assn.list coreEP (setMask nE B.coreE) *
       Assn.list regVP (setMask nV (s.d.regV s.m)) * Assn.list regEP (setMask nE (s.d.regE s.m)) *
       Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) * Assn.list sideP (sideWords nV s.side) *
       Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
       Assn.list cutP (List.ofFn fun k => s.d.cut s.o k) *
       Assn.list joinP (List.ofFn fun k => s.d.join s.o k) *
       Assn.free hp_1 space * $ (cost : ℤ)))
    ?_ (fun ρ => le_trans (le_of_eq (by simp only [mul_assoc]; exact mul_left_comm _ _ _)) (Assn.le_mul_gc _))
    (fun _ _ => Assn.le_mul_gc _)
  refine Tri.pure_pre fun hPre => ?_
  rcases hPre with ⟨hargs, hGv, hcylP, hsphP, hcoreVP, hcoreEP, hregVP, hregEP, hz2P, hsideP,
    hgapP, hcutP, hjoinP, hhp⟩
  have hκ : s.κ.openings ≤ 2 := by cases s.κ <;> simp [BandKind.openings]
  have hnV_le : nV ≤ cylEnc.length := l107CylCore_graph_n_le s.hR s.arcChoice s.hN s.P
  have hnE_le : 2 + 2 * nE ≤ cylEnc.length :=
    BandSphereData.cylEnc_graph_m_le (T := s.T) (hR := s.hR) (arcChoice := s.arcChoice)
      (hN := s.hN) (P := s.P)
  obtain ⟨hw2, h3nW, hκW, hnVW, hnEW, hcapW, h40W, hsumW, hhpOutW,
      hbLoadW, hbPeelW, hbSetsW, hbRayW, hbMapsW, hsp⟩ :=
    core_arith_bounds hκ hm hnV_le hnE_le hhp
  obtain ⟨_, hcyl2, _, _, hcylV, hcylE, _, hcylP1Le⟩ :=
    l107_cyl_meta_get s.T s.hR s.arcChoice s.hN s.P
  have hcylLen3 : 2 < cylEnc.length := by
    have : 1 < (cylParts s.T s.hR s.arcChoice s.hN s.P).length := by rw [cylParts_length]; wr_omega
    unfold cylEnc encodeCylinder encParts; simp [partStarts_length]; wr_omega
  have hvList_le : vList.length ≤ nV := (List.length_filter_le _ _).trans (by simp)
  have heList_le : eList.length ≤ nE := (List.length_filter_le _ _).trans (by simp)
  have houtLen_le : s.outWords.length ≤ l107CylOutCap s.n cylEnc.length sphLen nG :=
    l107ChildCyl_length_le_parts s.d s.hP s.hgap s.hmq s.hA s.o s.chData
  have hcost_le : l107ChildCylStage1Cost sphLen +
      l107ChildCylStage2Cost nV nE sphLen +
      l107ChildCylStage3Cost s.n cylEnc.length sphLen +
      l107ChildCylStage4Cost sphLen +
      l107ChildCylStage5Cost s.n cylEnc.length sphLen nG +
      l107ChildCylStage6Cost s.n cylEnc.length sphLen nG + 2000 ≤ cost :=
    l107ChildCylStages_cost_le hnV_le (by wr_omega)
  let P := corePlainOf s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1
  have hS1' := core_s1_plain s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1
    hS1 hw2 hsphP hbLoadW hbPeelW
  have hS2' := core_s2_plain s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1
    hS2 hGv hw2 hκW hnVW hnEW hcylP hsphP hregVP hregEP hcoreVP hcoreEP hz2P hsideP hbPeelW hbSetsW hhpOutW
  have hS3' := core_s3_plain s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1
    hS3 hw2 h3nW hcylP hsphP hgapP hcutP hbSetsW hbRayW hhpOutW
  have hS4' := core_s4_plain s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1
    hS4 hw2 hnVW hcapW hsphP hbLoadW hbPeelW hbSetsW hbMapsW
  have hS5' := core_s5_plain s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1
    hS5 hGv hw2 h3nW hcylP hsphP hbLoadW hbPeelW hbSetsW hbMapsW hhpOutW
  have hS6' := core_s6_plain s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1
    hS6 hGv hw2 h3nW hcylP hsphP hgapP hjoinP hbLoadW hbPeelW hbSetsW hbRayW hbMapsW hhpOutW
  let outReg := s.outReg
  let tail := hp_1 + 8 + outReg + l107CylSzLoad sphLen + l107CylSzPeel sphLen +
    l107CylSzSets sphLen nV nE + l107CylSzRay s.n s.m sphLen nE + l107CylSzMaps sphLen
  let A_tail : Assn := Assn.free tail (space - (8 + outReg + l107CylScrTotal s.n s.m sphLen nV nE))
  have hcore := (corePlain_meets P hp hS1' hS2' hS3' hS4' hS5' hS6').tri hp () args
  refine (hcore.frame A_tail).conseq (fun ρ => ?_) (fun o _ => ?_)
  · rw [l107_split_core_top hp_1 s.n s.m cylEnc.length sphLen nG nV nE hsp]
    refine le_trans ?_ (Assn.le_mul_gc _)
    dsimp only [corePlainSpec]
    have hpreFact :
        args = [P.n, P.m, P.o, P.rev, P.cylP, P.cylW.length, P.sphP, P.sphLen,
                P.coreVP, P.coreEP, P.regVP, P.regEP, P.z2P, P.sideP,
                P.gapP, P.cutP, P.joinP, P.nG, P.hp] ∧
        P.outCap = 40 * (P.n + 1) * (P.cylW.length + P.sphLen + P.nG + 1) ∧
        P.outReg = P.nV + P.nE + P.nG + P.outCap ∧
        P.bLoad = P.hp + 8 + P.outReg ∧
        P.bPeel = P.bLoad + 6 * P.sphLen + 6 ∧
        P.bSets = P.bPeel + 17 * P.sphLen + 3 ∧
        P.szSets = 4 * P.nV + 4 * P.nE + 2 * P.sphLen + 5 + 32 * (P.nV + P.nE + P.sphLen + 1) ∧
        P.bRay = P.bSets + P.szSets ∧
        P.szRay = (3 * P.n - P.m) * P.nE + 32 * (P.sphLen + P.nE + 1) ∧
        P.bMaps = P.bRay + P.szRay ∧
        P.szMaps = 6 * P.sphLen + 4 * (3 * P.sphLen + 4) + 2 ∧
        2 < P.cylW.length ∧ P.cylW.getD 2 0 = P.p1 ∧
        P.p1 + 1 < P.cylW.length ∧ P.cylW.getD P.p1 0 = P.nV ∧ P.cylW.getD (P.p1 + 1) 0 = P.nE ∧
        P.m ≤ 3 * P.n ∧ 3 * P.n < 2 ^ w ∧
        40 * (P.n + 1) < 2 ^ w ∧ P.cylW.length + P.sphLen + P.nG + 1 < 2 ^ w ∧
        P.cylP + P.cylW.length < 2 ^ w ∧
        P.bMaps + P.szMaps < 2 ^ w ∧
        P.vLen ≤ P.nV ∧ P.eLen ≤ P.nE ∧ P.outLen ≤ P.outCap ∧
        P.c1 + P.c2 + P.c3 + P.c4 + P.c5 + P.c6 + 2000 ≤ P.budget :=
      ⟨hargs, rfl, rfl, rfl, by dsimp only [P, corePlainOf, l107CylSzLoad]; wr_omega,
        by dsimp only [P, corePlainOf, l107CylSzPeel]; wr_omega,
        rfl, rfl, rfl, rfl, rfl,
        hcylLen3, hcyl2, by exact Nat.lt_of_lt_of_le (by dsimp only [P, corePlainOf]; wr_omega) hcylP1Le,
        hcylV, hcylE, hm, h3nW, h40W, hsumW, hcylP, hbMapsW, hvList_le, heList_le, houtLen_le, hcost_le⟩
    have hmulA : ∀ a b c : Assn, (a * b) * c = a * (b * c) := mul_assoc
    simp only [hmulA]
    refine le_trans ?_ (Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul hpreFact le_rfl))
    dsimp only [A_tail, P, corePlainOf, tail, outReg]
    exact le_of_eq (core_pre_ac ..)
  · exact core_post_entail s cylP sphP coreVP coreEP regVP regEP z2P sideP gapP cutP joinP hp_1
      args o hargs hvList_le heList_le houtLen_le hsp

end MinorDecomp
