module

public import MinorDecomp.Nest.L107ChildCylEmitHead
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Child Cylinder `encParts` Assembly Emitters, Part II (`L107ChildCylEmitTail`)

Straight-line Word-RAM assembly procedures completing the `encParts` emission of a child cylinder:
1. `l107EmitCylP4To8`: emits parts `4..8` (traced map, outer/center flags, shrunk faces, zero
   arc-choice array) together with their 5 part-end offsets at `outP + 6 .. outP + 10`.
2. `l107EmitCylTail`: emits the 6 variable-count part families (`ringsV`, `ringsE`, `raysV`,
   `raysE`, `masks`, `chords`) together with their `3*q + 2*nG + 1 + nSurv` part-end offsets.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 3. `l107EmitCylP4To8`: parts 4..8 -/

@[expose] public section

/-- Emit parts `4..8` (traced map `T_c.map`, `[outerF, ctrF]`, shrunk faces `sf.1`/`sf.2`,
and zero arc-choice array `p8`) together with their 5 part-end offsets at `outP + 6 .. outP + 10`,
returning the updated body cursor. -/
wram_def l107EmitCylP4To8 (nodeMapP shrunkP : ℕ)
    (nCells, nSurv, Fc, Ftr, outerF, ctrF, sphP, survKsP, isIntP, otnP,
      trT0P, trT1P, trT2P, trLabP, outP, cur0) {
  cur := cur0
  -- Part 4: traced map T_c.map
  tmp := nodeMapP(Ftr, trT0P, trT1P, trT2P, trLabP, outP + cur)
  cur := cur + 1 + 4 * Ftr
  mem[outP + 6] := cur
  -- Part 5: [outerF, ctrF]
  mem[outP + cur] := outerF
  mem[outP + cur + 1] := ctrF
  cur := cur + 2
  mem[outP + 7] := cur
  -- Parts 6 & 7: shrunk faces sf.1 and sf.2
  tmp := shrunkP(sphP, nCells, survKsP, isIntP, nSurv, otnP, Fc, ctrF,
    outP + cur, outP + cur + 1 + nSurv)
  cur := cur + 1 + nSurv
  mem[outP + 8] := cur
  cur := cur + 1 + nSurv
  mem[outP + 9] := cur
  -- Part 8: List.replicate (1 + nSurv) 0 (already zeroed in Assn.free)
  cur := cur + 1 + nSurv
  mem[outP + 10] := cur
  return cur
}

structure L107EmitP4To8Input where
  sphW : List ℕ
  nCells : ℕ
  survKs : List ℕ
  isIntW : List ℕ
  otn : List ℕ
  Fc : ℕ
  outerF : ℕ
  ctrF : ℕ
  trT0 : List ℕ
  trT1 : List ℕ
  trT2 : List ℕ
  trLab : List ℕ
  cur0 : ℕ
  cap : ℕ

/-- The 5 parts `[p4, p5, sf.1, sf.2, p8]` emitted by `l107EmitCylP4To8`. -/
def l107CylP4To8Parts (s : L107EmitP4To8Input) : List (List ℕ) :=
  let p4 := s.trT0.length :: (s.trT0 ++ s.trT1 ++ s.trT2 ++ s.trLab)
  let p5 := [s.outerF, s.ctrF]
  let sf := l107ShrunkFacesLists s.sphW s.nCells s.survKs s.isIntW s.otn s.Fc s.ctrF
  let p8 := List.replicate (1 + s.survKs.length) 0
  [p4, p5, sf.1, sf.2, p8]

def l107EmitCylP4To8Cost (Ftr nSurv : ℕ) : ℕ := 80 * Ftr + 150 * nSurv + 300

def l107EmitCylP4To8Spec (w : ℕ) : Spec L107EmitP4To8Input where
  pre := fun s args =>
    let nSurv := s.survKs.length
    let ps := l107CylP4To8Parts s
    ⨆ (sphP : ℕ) (survKsP : ℕ) (isIntP : ℕ) (otnP : ℕ)
      (trT0P : ℕ) (trT1P : ℕ) (trT2P : ℕ) (trLabP : ℕ) (outP : ℕ),
      ⌜args = [s.nCells, nSurv, s.Fc, s.trT0.length, s.outerF, s.ctrF,
          sphP, survKsP, isIntP, otnP, trT0P, trT1P, trT2P, trLabP, outP, s.cur0] ∧
        1 < 2 ^ w ∧
        s.isIntW.length = nSurv ∧
        s.trT1.length = s.trT0.length ∧ s.trT2.length = s.trT0.length ∧
        s.trLab.length = s.trT0.length ∧
        s.Fc + 4 * nSurv + 2 < 2 ^ w ∧
        ps.flatten.length ≤ s.cap ∧
        (∀ j < nSurv, s.isIntW.getD j 0 = 1 →
          let k := s.survKs.getD j 0
          4 + s.nCells + k < s.sphW.length ∧
          s.sphW.getD (4 + s.nCells + k) 0 + 1 < s.sphW.length ∧
          s.sphW.getD (s.sphW.getD (4 + s.nCells + k) 0) 0 < s.otn.length ∧
          s.sphW.getD (s.sphW.getD (4 + s.nCells + k) 0 + 1) 0 < s.otn.length) ∧
        sphP + s.sphW.length < 2 ^ w ∧ survKsP + nSurv < 2 ^ w ∧ isIntP + nSurv < 2 ^ w ∧
        otnP + s.otn.length < 2 ^ w ∧ outP + s.cur0 + s.cap < 2 ^ w ∧
        outP + 11 < 2 ^ w⌝ *
      Assn.list sphP s.sphW * Assn.list survKsP s.survKs * Assn.list isIntP s.isIntW *
      Assn.list otnP s.otn *
      Assn.list trT0P s.trT0 * Assn.list trT1P s.trT1 *
      Assn.list trT2P s.trT2 * Assn.list trLabP s.trLab *
      Assn.free (outP + 6) 5 * Assn.free (outP + s.cur0) s.cap
  post := fun s args ret =>
    let nSurv := s.survKs.length
    let ps := l107CylP4To8Parts s
    ⨆ (sphP : ℕ) (survKsP : ℕ) (isIntP : ℕ) (otnP : ℕ)
      (trT0P : ℕ) (trT1P : ℕ) (trT2P : ℕ) (trLabP : ℕ) (outP : ℕ),
      ⌜args = [s.nCells, nSurv, s.Fc, s.trT0.length, s.outerF, s.ctrF,
          sphP, survKsP, isIntP, otnP, trT0P, trT1P, trT2P, trLabP, outP, s.cur0] ∧
        ret = s.cur0 + ps.flatten.length⌝ *
      Assn.list sphP s.sphW * Assn.list survKsP s.survKs * Assn.list isIntP s.isIntW *
      Assn.list otnP s.otn *
      Assn.list trT0P s.trT0 * Assn.list trT1P s.trT1 *
      Assn.list trT2P s.trT2 * Assn.list trLabP s.trLab *
      Assn.list (outP + 6) (partEnds s.cur0 ps) *
      Assn.list (outP + s.cur0) ps.flatten *
      Assn.free (outP + s.cur0 + ps.flatten.length) (s.cap - ps.flatten.length)

end

private lemma l107_free5_pts (p : ℕ) :
    Assn.free p 5 =
      (p ↦ 0) * (p + 1 ↦ 0) * (p + 2 ↦ 0) * (p + 3 ↦ 0) * (p + 4 ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
    mul_one, ← mul_assoc]

public theorem l107EmitCylP4To8_meets {w : ℕ} {p : Program} {f nodeMapP shrunkP : ℕ}
    (hp : p.procs[f]? = some (l107EmitCylP4To8 nodeMapP shrunkP))
    (hmap : Meets w p nodeMapP ((l107EmitNodeMapSpec w).withCost fun s _ => l107EmitNodeMapCost s.t0.length))
    (hshrunk : Meets w p shrunkP ((l107EmitShrunkFacesSpec w).withCost fun s _ =>
      l107EmitShrunkFacesCost s.survKs.length)) :
    Meets w p f ((l107EmitCylP4To8Spec w).withCost fun s _ =>
      l107EmitCylP4To8Cost s.trT0.length s.survKs.length) := by
  sep_enter s with hw1 hisL ht1L ht2L hlbL hFcW hcap hdom hsphP hskP hisP hotnP houtP hout11
  rcases s with ⟨sphW, nCells, survKs, isIntW, otn, Fc, outerF, ctrF, trT0, trT1, trT2, trLab,
    cur0, cap⟩
  dsimp only [l107EmitCylP4To8Cost, l107EmitNodeMapCost, l107EmitShrunkFacesCost] at *
  let Ftr := trT0.length
  let nSurv := survKs.length
  let p4 := Ftr :: (trT0 ++ trT1 ++ trT2 ++ trLab)
  let p5 := [outerF, ctrF]
  let sf := l107ShrunkFacesLists sphW nCells survKs isIntW otn Fc ctrF
  let p8 := List.replicate (1 + nSurv) 0
  have hp4_len : p4.length = 4 * Ftr + 1 := by simp [p4, Ftr, ht1L, ht2L, hlbL]; wr_omega
  have hsf1_len : sf.1.length = 1 + nSurv := by simp [sf, l107ShrunkFacesLists, nSurv]; wr_omega
  have hsf2_len : sf.2.length = 1 + nSurv := by simp [sf, l107ShrunkFacesLists, nSurv]; wr_omega
  have hp8_len : p8.length = 1 + nSurv := List.length_replicate
  have hfl_len : [p4, p5, sf.1, sf.2, p8].flatten.length =
      (4 * Ftr + 1) + 2 + (1 + nSurv) + (1 + nSurv) + (1 + nSurv) := by
    simp [hp4_len, p5, hsf1_len, hsf2_len, hp8_len]; wr_omega
  have hfl_le : (4 * Ftr + 1) + 2 + (1 + nSurv) + (1 + nSurv) + (1 + nSurv) ≤ cap := by
    rw [← hfl_len]; exact hcap
  sep_apply (l107_free5_pts (outP + 6))
  sep_step
  -- Split cap into p4, p5, sf.1, sf.2, p8, tail
  let c4 := cur0 + 1 + 4 * Ftr
  let c5 := c4 + 2
  let c6 := c5 + 1 + nSurv
  let c7 := c6 + 1 + nSurv
  let c8 := c7 + 1 + nSurv
  sep_apply (show Assn.free (outP + cur0) cap =
      Assn.free (outP + cur0) (4 * Ftr + 1) *
      (outP + c4 ↦ 0) * (outP + c4 + 1 ↦ 0) *
      Assn.free (outP + c5) (1 + nSurv) *
      Assn.free (outP + c5 + 1 + nSurv) (1 + nSurv) *
      Assn.list (outP + c7) p8 *
      Assn.free (outP + c8) (cap - [p4, p5, sf.1, sf.2, p8].flatten.length) by
    let f41 := 4 * Ftr + 1
    let nS1 := 1 + nSurv
    have hfl' : [p4, p5, sf.1, sf.2, p8].flatten.length = f41 + 2 + nS1 + nS1 + nS1 := hfl_len
    rw [l107_free_split_sub (outP + cur0) [p4, p5, sf.1, sf.2, p8].flatten.length cap (by wr_omega),
      hfl', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
    have h2 : Assn.free (outP + cur0 + f41) 2 =
        (outP + c4 ↦ 0) * (outP + c4 + 1 ↦ 0) := by
      simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
        mul_one]
      congr 1 <;> (congr 1; wr_omega)
    rw [h2]
    simp only [← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl rfl) rfl)
      (congrArg (Assn.free · _) (by wr_omega)))
      (congrArg (Assn.free · _) (by wr_omega)))
      (by simp only [Assn.free, p8, nS1]; congr 1; wr_omega))
      (congrArg (Assn.free · _) (by wr_omega)))
  sep_step from (⟨trT0, trT1, trT2, trLab⟩ : L107EmitNodeMapInput)
  sep_step; (try subst cur); sep_step
  sep_step; sep_step; sep_step; (try subst cur); sep_step
  sep_step from (⟨sphW, nCells, survKs, isIntW, otn, Fc, ctrF⟩ : L107EmitShrunkInput)
  sep_step; (try subst cur); sep_step
  sep_step; (try subst cur); sep_step
  sep_step; (try subst cur); sep_step
  have hpe_eq : (outP + 6 ↦ c4) * (outP + 7 ↦ c5) * (outP + 8 ↦ c6) * (outP + 9 ↦ c7) *
      (outP + 10 ↦ c8) = Assn.list (outP + 6) (partEnds cur0 [p4, p5, sf.1, sf.2, p8]) := by
    simp only [partEnds, partStarts, List.tail_cons, Assn.list_cons, Assn.list_nil, mul_one,
      ← mul_assoc, hp4_len, p5, List.length_cons, List.length_nil, hsf1_len, hsf2_len, hp8_len]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg (outP + 6 ↦ ·) (by wr_omega))
      (congrArg₂ (· ↦ ·) (by wr_omega) (by wr_omega)))
      (congrArg₂ (· ↦ ·) (by wr_omega) (by wr_omega)))
      (congrArg₂ (· ↦ ·) (by wr_omega) (by wr_omega)))
      (congrArg₂ (· ↦ ·) (by wr_omega) (by wr_omega))
  have hbody_eq : Assn.list (outP + cur0) p4 * (outP + c4 ↦ outerF) * (outP + c4 + 1 ↦ ctrF) *
      Assn.list (outP + c5) sf.1 * Assn.list (outP + c5 + 1 + nSurv) sf.2 *
      Assn.list (outP + c7) p8 =
      Assn.list (outP + cur0) ([p4, p5, sf.1, sf.2, p8].flatten) := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Assn.list_append,
      p5, Assn.list_cons, Assn.list_nil, List.length_cons, List.length_nil,
      mul_one, mul_assoc, hp4_len, hsf1_len, hsf2_len]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
        (congrArg (Assn.list · _) (by wr_omega))))))
  have hrem_eq : Assn.free (outP + c8) (cap - [p4, p5, sf.1, sf.2, p8].flatten.length) =
      Assn.free (outP + cur0 + (l107CylP4To8Parts ⟨sphW, nCells, survKs, isIntW, otn, Fc, outerF,
          ctrF, trT0, trT1, trT2, trLab, cur0, cap⟩).flatten.length)
        (cap - (l107CylP4To8Parts ⟨sphW, nCells, survKs, isIntW, otn, Fc, outerF,
          ctrF, trT0, trT1, trT2, trLab, cur0, cap⟩).flatten.length) := by
    change Assn.free (outP + c8) (cap - [p4, p5, sf.1, sf.2, p8].flatten.length) =
      Assn.free (outP + cur0 + [p4, p5, sf.1, sf.2, p8].flatten.length)
        (cap - [p4, p5, sf.1, sf.2, p8].flatten.length)
    congr 1; wr_omega
  sep_apply hpe_eq
  sep_apply hbody_eq
  sep_apply hrem_eq
  sep_step
  change c8 = cur0 + [p4, p5, sf.1, sf.2, p8].flatten.length
  wr_omega

/-! ## 4. `l107EmitCylTail`: variable-count parts (`ringsV`, `ringsE`, `raysV`, `raysE`, `masks`,
`chords`) -/

@[expose] public section

/-- Emit the 6 variable-count part families (`ringsV`, `ringsE`, `raysV`, `raysE`, `masks`,
`chords`) together with their `3*q + 2*nG + 1 + nSurv` part-end offsets starting at `outP + 11`,
returning the final body cursor. -/
wram_def l107EmitCylTail (mappedRangeP raySlicesP fixedChunksP chordsP : ℕ)
    (n, m, q, s, K, nG, nCells, nSurv, eLen, Fc,
      cylP, sphP, vInvP, eInvP, survKsP, isIntP, otnP, gapP, joinP, rayEndsP, masksP,
      outP, cur0) {
  hdrP := outP + 11
  cur := mappedRangeP(sphP, 3 + 2 * nCells + m, q, vInvP, outP, hdrP, cur0)
  cur := mappedRangeP(sphP, 3 + 2 * nCells + (3 * n + 2) + m, q, eInvP, outP, hdrP + q, cur)
  cur := raySlicesP(cylP, 9 + 2 * s, gapP, joinP, rayEndsP, 1, nG, vInvP,
    outP, hdrP + 2 * q, cur)
  cur := raySlicesP(cylP, 9 + 2 * s + K, gapP, joinP, rayEndsP, 0, nG, eInvP,
    outP, hdrP + 2 * q + nG, cur)
  cur := fixedChunksP(masksP, q, eLen, outP, hdrP + 2 * q + 2 * nG, cur)
  cur := chordsP(sphP, nCells, survKsP, isIntP, nSurv, otnP, Fc,
    outP, hdrP + 3 * q + 2 * nG, cur)
  return cur
}

structure L107EmitTailInput where
  n : ℕ
  m : ℕ
  q : ℕ
  s : ℕ
  K : ℕ
  nCells : ℕ
  eLen : ℕ
  Fc : ℕ
  cylPartsL : List (List ℕ)
  sphParts : List (List ℕ)
  vInv : List ℕ
  eInv : List ℕ
  survKs : List ℕ
  isIntW : List ℕ
  otn : List ℕ
  gapL : List ℕ
  joinL : List ℕ
  rayEnds : List ℕ
  masks : List (List ℕ)
  cur0 : ℕ
  cap : ℕ

/-- The concatenated tail parts `ringsV ++ ringsE ++ raysV ++ raysE ++ masks ++ chords`. -/
def l107CylTailParts (s : L107EmitTailInput) : List (List ℕ) :=
  l107MappedRangeParts s.sphParts (3 + 2 * s.nCells + s.m) s.q s.vInv ++
  l107MappedRangeParts s.sphParts (3 + 2 * s.nCells + (3 * s.n + 2) + s.m) s.q s.eInv ++
  l107RaySlicesParts s.cylPartsL (9 + 2 * s.s) s.gapL s.joinL s.rayEnds 1 s.vInv ++
  l107RaySlicesParts s.cylPartsL (9 + 2 * s.s + s.K) s.gapL s.joinL s.rayEnds 0 s.eInv ++
  s.masks ++
  l107ChordPartsList s.sphParts s.nCells s.survKs s.isIntW s.otn s.Fc

def l107EmitCylTailCost (tailFlatLen q nG nSurv : ℕ) : ℕ :=
  140 * tailFlatLen + 260 * q + 280 * nG + 260 * nSurv + 400

def l107EmitCylTailSpec (w : ℕ) : Spec L107EmitTailInput where
  pre := fun x args =>
    let cylW := encParts x.cylPartsL
    let sphW := encParts x.sphParts
    let nG := x.gapL.length
    let nSurv := x.survKs.length
    let ps := l107CylTailParts x
    let hdrCnt := 3 * x.q + 2 * nG + (1 + nSurv)
    ⨆ (cylP : ℕ) (sphP : ℕ) (vInvP : ℕ) (eInvP : ℕ) (survKsP : ℕ) (isIntP : ℕ)
      (otnP : ℕ) (gapP : ℕ) (joinP : ℕ) (rayEndsP : ℕ) (masksP : ℕ) (outP : ℕ),
      ⌜args = [x.n, x.m, x.q, x.s, x.K, nG, x.nCells, nSurv, x.eLen, x.Fc,
          cylP, sphP, vInvP, eInvP, survKsP, isIntP, otnP, gapP, joinP, rayEndsP, masksP,
          outP, x.cur0] ∧
        1 < 2 ^ w ∧
        x.isIntW.length = nSurv ∧ x.joinL.length = nG ∧ x.rayEnds.length = nG ∧
        x.masks.length = x.q ∧ (∀ c ∈ x.masks, c.length = x.eLen) ∧
        ps.flatten.length ≤ x.cap ∧
        x.Fc + 4 * nSurv + 2 < 2 ^ w ∧
        3 + 2 * x.nCells + (3 * x.n + 2) + x.m + x.q ≤ x.sphParts.length ∧
        9 + 2 * x.s + x.K ≤ x.cylPartsL.length ∧
        (∀ i < x.q, ∀ v ∈ x.sphParts.getD (3 + 2 * x.nCells + x.m + i) [], v < x.vInv.length) ∧
        (∀ i < x.q, ∀ e ∈ x.sphParts.getD (3 + 2 * x.nCells + (3 * x.n + 2) + x.m + i) [],
          e < x.eInv.length) ∧
        (∀ k < nG,
          let g := x.gapL.getD k 0
          let rayV := x.cylPartsL.getD (9 + 2 * x.s + g) []
          let rayE := x.cylPartsL.getD (9 + 2 * x.s + x.K + g) []
          let lo := x.joinL.getD k 0
          let hi := x.rayEnds.getD k 0
          9 + 2 * x.s + x.K + g < x.cylPartsL.length ∧ lo ≤ hi ∧
          lo + (hi - lo + 1) ≤ rayV.length ∧
          lo + (hi - lo) ≤ rayE.length ∧
          (∀ v ∈ (rayV.drop lo).take (hi - lo + 1), v < x.vInv.length) ∧
          (∀ e ∈ (rayE.drop lo).take (hi - lo), e < x.eInv.length)) ∧
        (∀ j < nSurv, x.isIntW.getD j 0 = 1 →
          let k := x.survKs.getD j 0
          let cP := x.sphParts.getD (3 + k) []
          let rP := x.sphParts.getD (3 + x.nCells + k) []
          let d := cP.getD 0 0
          k < x.nCells ∧ 3 + x.nCells + k < x.sphParts.length ∧
          0 < cP.length ∧ 2 + d * d ≤ rP.length ∧
          rP.getD 0 0 < x.otn.length ∧
          ∀ r < d, ∀ c < d, c ≠ r → rP.getD (2 + r * d + c) 0 < x.otn.length) ∧
        cylP + cylW.length < 2 ^ w ∧ sphP + sphW.length < 2 ^ w ∧
        vInvP + x.vInv.length < 2 ^ w ∧ eInvP + x.eInv.length < 2 ^ w ∧
        survKsP + nSurv < 2 ^ w ∧ isIntP + nSurv < 2 ^ w ∧ otnP + x.otn.length < 2 ^ w ∧
        gapP + nG < 2 ^ w ∧ joinP + nG < 2 ^ w ∧ rayEndsP + nG < 2 ^ w ∧
        masksP + x.q * x.eLen < 2 ^ w ∧
        outP + x.cur0 + x.cap < 2 ^ w ∧ outP + 11 + hdrCnt < 2 ^ w⌝ *
      Assn.list cylP cylW * Assn.list sphP sphW *
      Assn.list vInvP x.vInv * Assn.list eInvP x.eInv *
      Assn.list survKsP x.survKs * Assn.list isIntP x.isIntW * Assn.list otnP x.otn *
      Assn.list gapP x.gapL * Assn.list joinP x.joinL * Assn.list rayEndsP x.rayEnds *
      Assn.list masksP x.masks.flatten *
      Assn.free (outP + 11) hdrCnt * Assn.free (outP + x.cur0) x.cap
  post := fun x args ret =>
    let cylW := encParts x.cylPartsL
    let sphW := encParts x.sphParts
    let nG := x.gapL.length
    let nSurv := x.survKs.length
    let ps := l107CylTailParts x
    ⨆ (cylP : ℕ) (sphP : ℕ) (vInvP : ℕ) (eInvP : ℕ) (survKsP : ℕ) (isIntP : ℕ)
      (otnP : ℕ) (gapP : ℕ) (joinP : ℕ) (rayEndsP : ℕ) (masksP : ℕ) (outP : ℕ),
      ⌜args = [x.n, x.m, x.q, x.s, x.K, nG, x.nCells, nSurv, x.eLen, x.Fc,
          cylP, sphP, vInvP, eInvP, survKsP, isIntP, otnP, gapP, joinP, rayEndsP, masksP,
          outP, x.cur0] ∧
        ret = x.cur0 + ps.flatten.length⌝ *
      Assn.list cylP cylW * Assn.list sphP sphW *
      Assn.list vInvP x.vInv * Assn.list eInvP x.eInv *
      Assn.list survKsP x.survKs * Assn.list isIntP x.isIntW * Assn.list otnP x.otn *
      Assn.list gapP x.gapL * Assn.list joinP x.joinL * Assn.list rayEndsP x.rayEnds *
      Assn.list masksP x.masks.flatten *
      Assn.list (outP + 11) (partEnds x.cur0 ps) *
      Assn.list (outP + x.cur0) ps.flatten *
      Assn.free (outP + x.cur0 + ps.flatten.length) (x.cap - ps.flatten.length)

end

private lemma masks_flatten_len (ms : List (List ℕ)) (L : ℕ) (h : ∀ c ∈ ms, c.length = L) :
    ms.flatten.length = ms.length * L := by
  induction ms with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h c List.mem_cons_self, ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    rw [Nat.succ_mul, Nat.add_comm]

set_option maxHeartbeats 1600000 in
public theorem l107EmitCylTail_meets {w : ℕ} {p : Program}
    {f mappedRangeP raySlicesP fixedChunksP chordsP : ℕ}
    (hp : p.procs[f]? = some (l107EmitCylTail mappedRangeP raySlicesP fixedChunksP chordsP))
    (hmr : Meets w p mappedRangeP ((l107EmitMappedRangeSpec w).withCost fun s _ =>
      l107EmitMappedRangeCost (l107MappedRangeParts s.srcParts s.p0 s.cnt s.tbl).flatten.length s.cnt))
    (hrs : Meets w p raySlicesP ((l107EmitRaySlicesSpec w).withCost fun s _ =>
      l107EmitRaySlicesCost
        (l107RaySlicesParts s.cylPartsL s.p0 s.gapL s.joinL s.endL s.addOne s.tbl).flatten.length
        s.gapL.length))
    (hfc : Meets w p fixedChunksP ((l107EmitFixedChunksSpec w).withCost fun s _ =>
      l107EmitFixedChunksCost s.chunks.length s.chunkLen))
    (hch : Meets w p chordsP ((l107EmitChordPartsSpec w).withCost fun s _ =>
      l107EmitChordPartsCost
        (l107ChordPartsList s.sphParts s.nCells s.survKs s.isIntW s.otn s.Fc).flatten.length
        s.survKs.length)) :
    Meets w p f ((l107EmitCylTailSpec w).withCost fun x _ =>
      l107EmitCylTailCost (l107CylTailParts x).flatten.length x.q x.gapL.length x.survKs.length) := by
  sep_enter x with hw1 hisL hjoinL hreL hmL hmCL hcap hFcW hsphEnd hcylEnd hrvD hreD hraysD hchD
    hcylP hsphP hvIP heIP hskP hisP hotnP hgapP hjoinP hreP hmasksP houtP hhdrP
  rcases x with ⟨n, m, q, s, K, nCells, eLen, Fc, cylPartsL, sphParts, vInv, eInv, survKs,
    isIntW, otn, gapL, joinL, rayEnds, masks, cur0, cap⟩
  dsimp only [l107EmitCylTailCost, l107EmitMappedRangeCost, l107EmitRaySlicesCost,
    l107EmitFixedChunksCost, l107EmitChordPartsCost] at *
  have hsphL : sphParts.length + 2 ≤ (encParts sphParts).length := by
    unfold encParts; simp [partStarts_length]
  have hcylL : cylPartsL.length + 2 ≤ (encParts cylPartsL).length := by
    unfold encParts; simp [partStarts_length]
  let nG := gapL.length
  let nSurv := survKs.length
  let ps1 := l107MappedRangeParts sphParts (3 + 2 * nCells + m) q vInv
  let ps2 := l107MappedRangeParts sphParts (3 + 2 * nCells + (3 * n + 2) + m) q eInv
  let ps3 := l107RaySlicesParts cylPartsL (9 + 2 * s) gapL joinL rayEnds 1 vInv
  let ps4 := l107RaySlicesParts cylPartsL (9 + 2 * s + K) gapL joinL rayEnds 0 eInv
  let ps5 := masks
  let ps6 := l107ChordPartsList sphParts nCells survKs isIntW otn Fc
  have hps_all : l107CylTailParts ⟨n, m, q, s, K, nCells, eLen, Fc, cylPartsL, sphParts, vInv, eInv,
      survKs, isIntW, otn, gapL, joinL, rayEnds, masks, cur0, cap⟩ =
      ps1 ++ ps2 ++ ps3 ++ ps4 ++ ps5 ++ ps6 := rfl
  have hfl_all : (ps1 ++ ps2 ++ ps3 ++ ps4 ++ ps5 ++ ps6).flatten.length =
      ps1.flatten.length + ps2.flatten.length + ps3.flatten.length +
      ps4.flatten.length + ps5.flatten.length + ps6.flatten.length := by
    simp [List.flatten_append, List.length_append]; wr_omega
  have hfl5 : ps5.flatten.length = q * eLen := by
    rw [masks_flatten_len masks eLen hmCL, hmL]
  have hcap_sum : ps1.flatten.length + ps2.flatten.length + ps3.flatten.length +
      ps4.flatten.length + ps5.flatten.length + ps6.flatten.length ≤ cap := by
    rw [← hfl_all, ← hps_all]; exact hcap
  have hle1 : (l107MappedRangeParts sphParts (3 + 2 * nCells + m) q vInv).flatten.length ≤ cap := by
    change ps1.flatten.length ≤ cap; wr_omega
  have hle2 : (l107MappedRangeParts sphParts (3 + 2 * nCells + (3 * n + 2) + m) q eInv).flatten.length ≤
      cap - ps1.flatten.length := by
    change ps2.flatten.length ≤ cap - ps1.flatten.length; wr_omega
  have hle3 : (l107RaySlicesParts cylPartsL (9 + 2 * s) gapL joinL rayEnds 1 vInv).flatten.length ≤
      cap - ps1.flatten.length - ps2.flatten.length := by
    change ps3.flatten.length ≤ cap - ps1.flatten.length - ps2.flatten.length; wr_omega
  have hle4 : (l107RaySlicesParts cylPartsL (9 + 2 * s + K) gapL joinL rayEnds 0 eInv).flatten.length ≤
      cap - ps1.flatten.length - ps2.flatten.length - ps3.flatten.length := by
    change ps4.flatten.length ≤ cap - ps1.flatten.length - ps2.flatten.length - ps3.flatten.length; wr_omega
  have hle5 : masks.length * eLen ≤
      cap - ps1.flatten.length - ps2.flatten.length - ps3.flatten.length - ps4.flatten.length := by
    rw [hmL, ← hfl5]; wr_omega
  have hle6 : (l107ChordPartsList sphParts nCells survKs isIntW otn Fc).flatten.length ≤
      cap - ps1.flatten.length - ps2.flatten.length - ps3.flatten.length - ps4.flatten.length -
        ps5.flatten.length := by
    change ps6.flatten.length ≤ _; wr_omega
  -- Split hdr free buffer into 6 slices: q, q, nG, nG, q, 1 + nSurv
  sep_apply (show Assn.free (outP + 11) (3 * q + 2 * nG + (1 + nSurv)) =
      Assn.free (outP + 11) q * Assn.free (outP + 11 + q) q *
      Assn.free (outP + 11 + 2 * q) nG * Assn.free (outP + 11 + 2 * q + nG) nG *
      Assn.free (outP + 11 + 2 * q + 2 * nG) q *
      Assn.free (outP + 11 + 3 * q + 2 * nG) (1 + nSurv) by
    let nS1 := 1 + nSurv
    have hsum : 3 * q + 2 * nG + nS1 = q + q + nG + nG + q + nS1 := by wr_omega
    change Assn.free (outP + 11) (3 * q + 2 * nG + nS1) = _
    rw [hsum, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
    simp only [mul_assoc]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl
      (congrArg₂ (· * ·) (congrArg (Assn.free · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.free · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.free · _) (by wr_omega))
        (congrArg (Assn.free · _) (by wr_omega)))))))
  sep_step
  -- 1. ringsV
  sep_step from (⟨sphParts, 3 + 2 * nCells + m, q, vInv, cur0, cap⟩ : L107EmitMappedRangeInput)
  -- 2. ringsE
  let c1 := cur0 + ps1.flatten.length
  let cap1 := cap - ps1.flatten.length
  have hc1W : outP + c1 + cap1 < 2 ^ w := by dsimp only [c1, cap1]; wr_omega
  sep_apply (show Assn.free (outP + cur0 + ps1.flatten.length) cap1 =
      Assn.free (outP + c1) cap1 by congr 1; wr_omega)
  sep_step from (⟨sphParts, 3 + 2 * nCells + (3 * n + 2) + m, q, eInv, c1, cap1⟩ :
    L107EmitMappedRangeInput)
  -- 3. raysV
  let c2 := c1 + ps2.flatten.length
  let cap2 := cap1 - ps2.flatten.length
  have hc2W : outP + c2 + cap2 < 2 ^ w := by dsimp only [c2, cap2]; wr_omega
  sep_apply (show Assn.free (outP + c1 + ps2.flatten.length) cap2 =
      Assn.free (outP + c2) cap2 by congr 1; wr_omega)
  have hraysV_dom : ∀ k < nG,
      let g := gapL.getD k 0
      let ray := cylPartsL.getD (9 + 2 * s + g) []
      let lo := joinL.getD k 0
      let hi := rayEnds.getD k 0
      9 + 2 * s + g < cylPartsL.length ∧ lo ≤ hi ∧
      lo + (hi - lo + 1) ≤ ray.length ∧
      ∀ v ∈ (ray.drop lo).take (hi - lo + 1), v < vInv.length := fun k hk => by
    obtain ⟨h1, h2, h3, _, h5, _⟩ := hraysD k hk
    exact ⟨by wr_omega, h2, h3, h5⟩
  sep_step from (⟨cylPartsL, 9 + 2 * s, gapL, joinL, rayEnds, 1, vInv, c2, cap2⟩ :
    L107EmitRaySlicesInput)
  -- 4. raysE
  let c3 := c2 + ps3.flatten.length
  let cap3 := cap2 - ps3.flatten.length
  have hc3W : outP + c3 + cap3 < 2 ^ w := by dsimp only [c3, cap3]; wr_omega
  sep_apply (show Assn.free (outP + c2 + ps3.flatten.length) cap3 =
      Assn.free (outP + c3) cap3 by congr 1; wr_omega)
  have hraysE_dom : ∀ k < nG,
      let g := gapL.getD k 0
      let ray := cylPartsL.getD (9 + 2 * s + K + g) []
      let lo := joinL.getD k 0
      let hi := rayEnds.getD k 0
      9 + 2 * s + K + g < cylPartsL.length ∧ lo ≤ hi ∧
      lo + (hi - lo + 0) ≤ ray.length ∧
      ∀ e ∈ (ray.drop lo).take (hi - lo + 0), e < eInv.length := fun k hk => by
    obtain ⟨h1, h2, _, h4, _, h6⟩ := hraysD k hk
    exact ⟨h1, h2, by simpa using h4, by simpa using h6⟩
  sep_step from (⟨cylPartsL, 9 + 2 * s + K, gapL, joinL, rayEnds, 0, eInv, c3, cap3⟩ :
    L107EmitRaySlicesInput)
  -- 5. masks
  let c4 := c3 + ps4.flatten.length
  let cap4 := cap3 - ps4.flatten.length
  have hc4W : outP + c4 + cap4 < 2 ^ w := by dsimp only [c4, cap4]; wr_omega
  sep_apply (show Assn.free (outP + c3 + ps4.flatten.length) cap4 =
      Assn.free (outP + c4) cap4 by congr 1; wr_omega)
  sep_step from (⟨masks, eLen, c4, cap4⟩ : L107EmitFixedChunksInput)
  -- 6. chords
  let c5 := c4 + ps5.flatten.length
  let cap5 := cap4 - ps5.flatten.length
  have hc5W : outP + c5 + cap5 < 2 ^ w := by dsimp only [c5, cap5]; wr_omega
  sep_apply (show Assn.free (outP + c4 + ps5.flatten.length) cap5 =
      Assn.free (outP + c5) cap5 by congr 1; wr_omega)
  sep_step from (⟨sphParts, nCells, survKs, isIntW, otn, Fc, c5, cap5⟩ :
    L107EmitChordPartsInput)
  -- Assemble all 6 partEnds and body slices
  have hpe_eq :
      Assn.list (outP + 11) (partEnds cur0 ps1) *
      Assn.list (outP + 11 + q) (partEnds c1 ps2) *
      Assn.list (outP + 11 + 2 * q) (partEnds c2 ps3) *
      Assn.list (outP + 11 + 2 * q + nG) (partEnds c3 ps4) *
      Assn.list (outP + 11 + 2 * q + 2 * nG) (partEnds c4 ps5) *
      Assn.list (outP + 11 + 3 * q + 2 * nG) (partEnds c5 ps6) =
      Assn.list (outP + 11) (partEnds cur0 (ps1 ++ ps2 ++ ps3 ++ ps4 ++ ps5 ++ ps6)) := by
    have hL1 : ps1.length = q := by simp [ps1, l107MappedRangeParts]
    have hL2 : ps2.length = q := by simp [ps2, l107MappedRangeParts]
    have hL3 : ps3.length = nG := by simp [ps3, l107RaySlicesParts, nG]
    have hL4 : ps4.length = nG := by simp [ps4, l107RaySlicesParts, nG]
    have hL5 : ps5.length = q := hmL
    simp only [partEnds_append, Assn.list_append, List.length_append, partEnds_length,
      ← List.length_flatten, List.flatten_append, hL1, hL2, hL3, hL4, hL5, mul_assoc]
    refine congrArg₂ (· * ·) rfl
      (congrArg₂ (· * ·) (congrArg₂ Assn.list rfl (congrArg (partEnds · ps2) (by wr_omega)))
      (congrArg₂ (· * ·) (congrArg₂ Assn.list (by wr_omega) (congrArg (partEnds · ps3) (by wr_omega)))
      (congrArg₂ (· * ·) (congrArg₂ Assn.list (by wr_omega) (congrArg (partEnds · ps4) (by wr_omega)))
      (congrArg₂ (· * ·) (congrArg₂ Assn.list (by wr_omega) (congrArg (partEnds · ps5) (by wr_omega)))
        (congrArg₂ Assn.list (by wr_omega) (congrArg (partEnds · ps6) (by wr_omega)))))))
  have hbody_eq :
      Assn.list (outP + cur0) ps1.flatten * Assn.list (outP + c1) ps2.flatten *
      Assn.list (outP + c2) ps3.flatten * Assn.list (outP + c3) ps4.flatten *
      Assn.list (outP + c4) ps5.flatten * Assn.list (outP + c5) ps6.flatten =
      Assn.list (outP + cur0) (ps1 ++ ps2 ++ ps3 ++ ps4 ++ ps5 ++ ps6).flatten := by
    simp only [List.flatten_append, Assn.list_append, List.length_append, mul_assoc]
    refine congrArg₂ (· * ·) rfl
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
        (congrArg (Assn.list · _) (by wr_omega))))))
  have hc5 : c5 + ps6.flatten.length = cur0 + (ps1.flatten.length + ps2.flatten.length +
      ps3.flatten.length + ps4.flatten.length + ps5.flatten.length + ps6.flatten.length) := by
    dsimp only [c5, c4, c3, c2, c1]; simp only [Nat.add_assoc]
  have hcap5 : cap5 - ps6.flatten.length = cap - (ps1.flatten.length + ps2.flatten.length +
      ps3.flatten.length + ps4.flatten.length + ps5.flatten.length + ps6.flatten.length) := by
    dsimp only [cap5, cap4, cap3, cap2, cap1]; simp only [Nat.sub_sub]
  have hrem_eq : Assn.free (outP + c5 + ps6.flatten.length) (cap5 - ps6.flatten.length) =
      Assn.free (outP + cur0 + (l107CylTailParts ⟨n, m, q, s, K, nCells, eLen, Fc, cylPartsL,
          sphParts, vInv, eInv, survKs, isIntW, otn, gapL, joinL, rayEnds, masks, cur0, cap⟩).flatten.length)
        (cap - (l107CylTailParts ⟨n, m, q, s, K, nCells, eLen, Fc, cylPartsL,
          sphParts, vInv, eInv, survKs, isIntW, otn, gapL, joinL, rayEnds, masks, cur0, cap⟩).flatten.length) := by
    rw [hps_all, hfl_all, ← hcap5]; congr 1; rw [Nat.add_assoc, hc5, ← Nat.add_assoc]
  sep_apply hpe_eq
  sep_apply hbody_eq
  sep_apply hrem_eq
  sep_step
  · rw [hps_all, hfl_all, hmL]
    change 0 ≤ (140 * (ps1.flatten.length + ps2.flatten.length + ps3.flatten.length +
        ps4.flatten.length + ps5.flatten.length + ps6.flatten.length) + 260 * q + 280 * nG +
        260 * nSurv + 400 : ℤ) - 5 - (55 * ps1.flatten.length + 100 * q + 40) - 15 -
        (55 * ps2.flatten.length + 100 * q + 40) - 23 - (55 * ps3.flatten.length + 140 * nG + 40) -
        21 - (55 * ps4.flatten.length + 140 * nG + 40) - 25 - (25 * ((q * eLen : ℕ) : ℤ) + 60 * q + 30) -
        16 - (135 * ps6.flatten.length + 260 * nSurv + 60) - 22
    rw [← hfl5]; wr_omega
  · rwa [hps_all, hfl_all, ← hc5]

end MinorDecomp
