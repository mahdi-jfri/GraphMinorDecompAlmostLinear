/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelB
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordJoin1W
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1f-i: Four Extra-Level Chord Paths Joiner (`lhRunSphChordJoin4W`)

4-call helper calling `lhRunSphChordJoin1W` four times to materialize the four extra-level chord
paths `pathW1..pathW4` tightly into a contiguous buffer `pBuf`, writing `[pV, lenV, pE]` for all 4
paths into `pOut12[0..11]` and returning `pBuf + used` with zero dropped cells.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphChordJoin4W`. -/
structure LhRunSphChordJoin4WInput where
  rads : List Path
  radVPtrs : List ℕ
  radEPtrs : List ℕ
  ax : List ℕ
  fs : List ℕ
  ar : Path × Path × Path × Path
  lenC : ℕ
  cap : ℕ

/-- The 4 joined extra-level chord paths `(pathW1, pathW2, pathW3, pathW4)`. -/
def lhRunSphChordPathsW4 (x : LhRunSphChordJoin4WInput) : Path × Path × Path × Path :=
  let r (j : ℕ) := x.rads.getD j ⟨[], []⟩
  let a (j : ℕ) := x.ax.getD j 0
  let f (j : ℕ) := x.fs.getD j 0
  (lcChordPathDet (r 2) (a 2) (f 2) x.ar.1 (r 1) (a 1) (f 1),
   lcChordPathDet (r 5) (a 5) (f 5) x.ar.2.1 (r 3) (a 3) (f 3),
   lcChordPathDet (r 7) (a 7) (f 7) x.ar.2.2.1 (r 4) (a 4) (f 4),
   lcChordPathDet (r 0) (a 0) (f 0) x.ar.2.2.2 (r 6) (a 6) (f 6))

/-- Words consumed in `pBuf` by the 4 joined chord paths. -/
def lhRunSphChordPathsWUsed (x : LhRunSphChordJoin4WInput) : ℕ :=
  let (w1, w2, w3, w4) := lhRunSphChordPathsW4 x
  (w1.verts.length + w1.edges.length) + (w2.verts.length + w2.edges.length) +
  (w3.verts.length + w3.edges.length) + (w4.verts.length + w4.edges.length)

/-- The 8-word pointer list `[pV1, pE1, pV2, pE2, pV3, pE3, pV4, pE4]` inside `pBuf`. -/
def lhRunSphChordPathsWPtrs (x : LhRunSphChordJoin4WInput) (pBuf : ℕ) : List ℕ :=
  let (w1, w2, w3, w4) := lhRunSphChordPathsW4 x
  let p1 := pBuf
  let p2 := p1 + (w1.verts.length + w1.edges.length)
  let p3 := p2 + (w2.verts.length + w2.edges.length)
  let p4 := p3 + (w3.verts.length + w3.edges.length)
  [p1, p1 + w1.verts.length, p2, p2 + w2.verts.length,
   p3, p3 + w3.verts.length, p4, p4 + w4.verts.length]

/-- The 12-word metadata `[pV, lenV, pE]` for all 4 joined chord paths written at `pOut12`. -/
def lhRunSphChordPathsWMeta12 (x : LhRunSphChordJoin4WInput) (pBuf : ℕ) : List ℕ :=
  let (w1, w2, w3, w4) := lhRunSphChordPathsW4 x
  let p1 := pBuf
  let p2 := p1 + (w1.verts.length + w1.edges.length)
  let p3 := p2 + (w2.verts.length + w2.edges.length)
  let p4 := p3 + (w3.verts.length + w3.edges.length)
  [p1, w1.verts.length, p1 + w1.verts.length,
   p2, w2.verts.length, p2 + w2.verts.length,
   p3, w3.verts.length, p3 + w3.verts.length,
   p4, w4.verts.length, p4 + w4.verts.length]

/-- Heap assertion for the 4 tightly packed chord paths at `pBuf`. -/
def lhRunSphChordPathsWAssn (x : LhRunSphChordJoin4WInput) (pBuf : ℕ) : Assn :=
  let (w1, w2, w3, w4) := lhRunSphChordPathsW4 x
  let p1 := pBuf
  let p2 := p1 + (w1.verts.length + w1.edges.length)
  let p3 := p2 + (w2.verts.length + w2.edges.length)
  let p4 := p3 + (w3.verts.length + w3.edges.length)
  Assn.list p1 w1.verts * Assn.list (p1 + w1.verts.length) w1.edges *
  Assn.list p2 w2.verts * Assn.list (p2 + w2.verts.length) w2.edges *
  Assn.list p3 w3.verts * Assn.list (p3 + w3.verts.length) w3.edges *
  Assn.list p4 w4.verts * Assn.list (p4 + w4.verts.length) w4.edges

/-- Linear cost bound for `lhRunSphChordJoin4W`. -/
def lhRunSphChordJoin4WCost (x : LhRunSphChordJoin4WInput) : ℕ :=
  let (w1, w2, w3, w4) := lhRunSphChordPathsW4 x
  140 * (w1.edges.length + w2.edges.length + w3.edges.length + w4.edges.length) + 3200

/-- Precondition bundle for `lhRunSphChordJoin4W`. -/
structure LhRunSphChordJoin4WValid (w : ℕ) (x : LhRunSphChordJoin4WInput)
    (pRadVP pRadEP pAx pF pArcBuf pArcLens pOut12 pBuf : ℕ) : Prop where
  hR8 : x.rads.length = 8
  hRP8 : x.radVPtrs.length = 8
  hEP8 : x.radEPtrs.length = 8
  hAx8 : x.ax.length = 8
  hF8 : x.fs.length = 8
  hLegs : ∀ j < 8, x.ax.getD j 0 ≤ x.fs.getD j 0 ∧
    x.fs.getD j 0 < (x.rads.getD j ⟨[], []⟩).verts.length ∧
    x.fs.getD j 0 ≤ (x.rads.getD j ⟨[], []⟩).edges.length
  hAr1 : x.ar.1.edges.length + 1 = x.ar.1.verts.length ∧ x.ar.1.edges.length ≤ x.lenC
  hAr2 : x.ar.2.1.edges.length + 1 = x.ar.2.1.verts.length ∧ x.ar.2.1.edges.length ≤ x.lenC
  hAr3 : x.ar.2.2.1.edges.length + 1 = x.ar.2.2.1.verts.length ∧ x.ar.2.2.1.edges.length ≤ x.lenC
  hAr4 : x.ar.2.2.2.edges.length + 1 = x.ar.2.2.2.verts.length ∧ x.ar.2.2.2.edges.length ≤ x.lenC
  hCap : lhRunSphChordPathsWUsed x ≤ x.cap
  hpRadVP : pRadVP + 8 < 2 ^ w
  hpRadEP : pRadEP + 8 < 2 ^ w
  hpAx : pAx + 8 < 2 ^ w
  hpF : pF + 8 < 2 ^ w
  hRadVFit : ∀ j < 8, x.radVPtrs.getD j 0 + (x.rads.getD j ⟨[], []⟩).verts.length < 2 ^ w
  hRadEFit : ∀ j < 8, x.radEPtrs.getD j 0 + (x.rads.getD j ⟨[], []⟩).edges.length < 2 ^ w
  hpArcBuf : pArcBuf + 4 * (2 * x.lenC + 1) < 2 ^ w
  hpArcLens : pArcLens + 4 < 2 ^ w
  hpOut12 : pOut12 + 12 < 2 ^ w
  hpBuf : pBuf + x.cap < 2 ^ w
  hw8 : 8 < 2 ^ w

/-- Join the 4 extra-level chord paths `pathW1..pathW4` tightly into `pBuf`, writing `[pV, lenV, pE]`
to `pOut12[0..11]` and returning `pBuf + used`. -/
wram_def lhRunSphChordJoin4W (join1P : ℕ)
    (pRadVP, pRadEP, pAx, pF, pArcBuf, lenC, pArcLens, pOut12, pBuf) {
  s := 2 * lenC + 1
  la0 := mem[pArcLens + 0]
  p1 := join1P(pRadVP, pRadEP, pAx, pF, 2, 1, pArcBuf, pArcBuf + lenC + 1, la0, pOut12, pBuf)
  la1 := mem[pArcLens + 1]
  p2 := join1P(pRadVP, pRadEP, pAx, pF, 5, 3, pArcBuf + s, pArcBuf + s + lenC + 1, la1, pOut12 + 3, p1)
  la2 := mem[pArcLens + 2]
  p3 := join1P(pRadVP, pRadEP, pAx, pF, 7, 4, pArcBuf + 2 * s, pArcBuf + 2 * s + lenC + 1, la2, pOut12 + 6, p2)
  la3 := mem[pArcLens + 3]
  p4 := join1P(pRadVP, pRadEP, pAx, pF, 0, 6, pArcBuf + 3 * s, pArcBuf + 3 * s + lenC + 1, la3, pOut12 + 9, p3)
  return p4
}

/-- Specification of `lhRunSphChordJoin4W`. -/
def lhRunSphChordJoin4WSpec (w : ℕ) : Spec LhRunSphChordJoin4WInput where
  pre := fun x args =>
    ⨆ (pRadVP : ℕ) (pRadEP : ℕ) (pAx : ℕ) (pF : ℕ) (pArcBuf : ℕ) (pArcLens : ℕ)
      (pOut12 : ℕ) (pBuf : ℕ),
      ⌜args = [pRadVP, pRadEP, pAx, pF, pArcBuf, x.lenC, pArcLens, pOut12, pBuf] ∧
        LhRunSphChordJoin4WValid w x pRadVP pRadEP pAx pF pArcBuf pArcLens pOut12 pBuf⌝ *
      Assn.list pRadVP x.radVPtrs *
      Assn.list pRadEP x.radEPtrs *
      Assn.list pAx x.ax *
      Assn.list pF x.fs *
      lhRunListArrAssn x.radVPtrs (x.rads.map Path.verts) *
      lhRunListArrAssn x.radEPtrs (x.rads.map Path.edges) *
      lhRunSphFourArcsAssn pArcBuf x.lenC x.ar *
      Assn.list pArcLens [x.ar.1.edges.length, x.ar.2.1.edges.length,
        x.ar.2.2.1.edges.length, x.ar.2.2.2.edges.length] *
      Assn.free pOut12 12 *
      Assn.free pBuf x.cap
  post := fun x args ret =>
    ⨆ (pRadVP : ℕ) (pRadEP : ℕ) (pAx : ℕ) (pF : ℕ) (pArcBuf : ℕ) (pArcLens : ℕ)
      (pOut12 : ℕ) (pBuf : ℕ),
      let used := lhRunSphChordPathsWUsed x
      ⌜args = [pRadVP, pRadEP, pAx, pF, pArcBuf, x.lenC, pArcLens, pOut12, pBuf] ∧
        ret = pBuf + used⌝ *
      Assn.list pRadVP x.radVPtrs *
      Assn.list pRadEP x.radEPtrs *
      Assn.list pAx x.ax *
      Assn.list pF x.fs *
      lhRunListArrAssn x.radVPtrs (x.rads.map Path.verts) *
      lhRunListArrAssn x.radEPtrs (x.rads.map Path.edges) *
      lhRunSphFourArcsAssn pArcBuf x.lenC x.ar *
      Assn.list pArcLens [x.ar.1.edges.length, x.ar.2.1.edges.length,
        x.ar.2.2.1.edges.length, x.ar.2.2.2.edges.length] *
      Assn.list pOut12 (lhRunSphChordPathsWMeta12 x pBuf) *
      lhRunSphChordPathsWAssn x pBuf *
      Assn.free (pBuf + used) (x.cap - used)

end

private def radPairAssn (radVP radEP : List ℕ) (rads : List Path) (i j : ℕ) : Assn :=
  Assn.list (radVP.getD i 0) (rads.getD i ⟨[], []⟩).verts *
  Assn.list (radEP.getD i 0) (rads.getD i ⟨[], []⟩).edges *
  Assn.list (radVP.getD j 0) (rads.getD j ⟨[], []⟩).verts *
  Assn.list (radEP.getD j 0) (rads.getD j ⟨[], []⟩).edges

private lemma listArr8_eq_j4 (ps : List ℕ) (ls : List (List ℕ))
    (hp : ps.length = 8) (hl : ls.length = 8) :
    lhRunListArrAssn ps ls =
      Assn.list (ps.getD 0 0) (ls.getD 0 []) * Assn.list (ps.getD 1 0) (ls.getD 1 []) *
      Assn.list (ps.getD 2 0) (ls.getD 2 []) * Assn.list (ps.getD 3 0) (ls.getD 3 []) *
      Assn.list (ps.getD 4 0) (ls.getD 4 []) * Assn.list (ps.getD 5 0) (ls.getD 5 []) *
      Assn.list (ps.getD 6 0) (ls.getD 6 []) * Assn.list (ps.getD 7 0) (ls.getD 7 []) := by
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hp
  rcases ls with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, _ | ⟨l5, _ | ⟨l6, _ | ⟨l7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  have hemp : Assn.emp = (1 : Assn) := rfl
  simp only [lhRunListArrAssn, List.getD_cons_zero, List.getD_cons_succ, hemp, mul_one, mul_assoc]

private lemma rads_to_4pairs (radVP radEP : List ℕ) (rads : List Path)
    (hpV : radVP.length = 8) (hpE : radEP.length = 8) (hR : rads.length = 8) :
    lhRunListArrAssn radVP (rads.map Path.verts) *
      lhRunListArrAssn radEP (rads.map Path.edges) =
    radPairAssn radVP radEP rads 2 1 * radPairAssn radVP radEP rads 5 3 *
      radPairAssn radVP radEP rads 7 4 * radPairAssn radVP radEP rads 0 6 := by
  rw [listArr8_eq_j4 radVP _ hpV (by simp [hR]), listArr8_eq_j4 radEP _ hpE (by simp [hR])]
  have hV : ∀ j < 8, (rads.map Path.verts).getD j [] = (rads.getD j ⟨[], []⟩).verts := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simp [hR]; wr_omega), List.getElem_map,
      List.getD_eq_getElem _ _ (by wr_omega)]
  have hE : ∀ j < 8, (rads.map Path.edges).getD j [] = (rads.getD j ⟨[], []⟩).edges := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simp [hR]; wr_omega), List.getElem_map,
      List.getD_eq_getElem _ _ (by wr_omega)]
  rw [hV 0 (by wr_omega), hV 1 (by wr_omega), hV 2 (by wr_omega), hV 3 (by wr_omega),
    hV 4 (by wr_omega), hV 5 (by wr_omega), hV 6 (by wr_omega), hV 7 (by wr_omega),
    hE 0 (by wr_omega), hE 1 (by wr_omega), hE 2 (by wr_omega), hE 3 (by wr_omega),
    hE 4 (by wr_omega), hE 5 (by wr_omega), hE 6 (by wr_omega), hE 7 (by wr_omega)]
  unfold radPairAssn
  ac_rfl

private lemma free12_split3333_j4 (p : ℕ) :
    Assn.free p 12 =
      Assn.free p 3 * Assn.free (p + 3) 3 * Assn.free (p + 6) 3 * Assn.free (p + 9) 3 := by
  rw [← Assn.free_add' p 3 3, Nat.add_assoc p 3 3,
    ← Assn.free_add' p 6 3, Nat.add_assoc p 6 3, ← Assn.free_add' p 9 3]

private lemma list_join3333_j4 (p a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : ℕ) :
    Assn.list p [a0, a1, a2] * Assn.list (p + 3) [b0, b1, b2] *
      Assn.list (p + 6) [c0, c1, c2] * Assn.list (p + 9) [d0, d1, d2] =
    Assn.list p [a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2] := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

public section

/-- Collapse the 4 joined chord paths and trailing free space back into `Assn.block pBuf x.cap`. -/
lemma lhRunSphChordPathsWAssn_le_block (x : LhRunSphChordJoin4WInput) (pBuf : ℕ)
    (hCap : lhRunSphChordPathsWUsed x ≤ x.cap) :
    lhRunSphChordPathsWAssn x pBuf *
      Assn.free (pBuf + lhRunSphChordPathsWUsed x) (x.cap - lhRunSphChordPathsWUsed x) ≤
    Assn.block pBuf x.cap := by
  unfold lhRunSphChordPathsWUsed lhRunSphChordPathsW4 at hCap
  unfold lhRunSphChordPathsWAssn lhRunSphChordPathsWUsed lhRunSphChordPathsW4
  dsimp only at hCap ⊢
  wr_set w1 := lcChordPathDet (x.rads.getD 2 ⟨[], []⟩) (x.ax.getD 2 0) (x.fs.getD 2 0)
    x.ar.1 (x.rads.getD 1 ⟨[], []⟩) (x.ax.getD 1 0) (x.fs.getD 1 0)
  wr_set w2 := lcChordPathDet (x.rads.getD 5 ⟨[], []⟩) (x.ax.getD 5 0) (x.fs.getD 5 0)
    x.ar.2.1 (x.rads.getD 3 ⟨[], []⟩) (x.ax.getD 3 0) (x.fs.getD 3 0)
  wr_set w3 := lcChordPathDet (x.rads.getD 7 ⟨[], []⟩) (x.ax.getD 7 0) (x.fs.getD 7 0)
    x.ar.2.2.1 (x.rads.getD 4 ⟨[], []⟩) (x.ax.getD 4 0) (x.fs.getD 4 0)
  wr_set w4 := lcChordPathDet (x.rads.getD 0 ⟨[], []⟩) (x.ax.getD 0 0) (x.fs.getD 0 0)
    x.ar.2.2.2 (x.rads.getD 6 ⟨[], []⟩) (x.ax.getD 6 0) (x.fs.getD 6 0)
  wr_set u1 := w1.verts.length + w1.edges.length
  wr_set u2 := w2.verts.length + w2.edges.length
  wr_set u3 := w3.verts.length + w3.edges.length
  wr_set u4 := w4.verts.length + w4.edges.length
  have hb1 : Assn.list pBuf w1.verts * Assn.list (pBuf + w1.verts.length) w1.edges ≤
      Assn.block pBuf u1 :=
    (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)).trans
      (le_of_eq (Assn.block_add pBuf w1.verts.length w1.edges.length).symm)
  have hb2 : Assn.list (pBuf + u1) w2.verts * Assn.list (pBuf + u1 + w2.verts.length) w2.edges ≤
      Assn.block (pBuf + u1) u2 :=
    (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)).trans
      (le_of_eq (Assn.block_add (pBuf + u1) w2.verts.length w2.edges.length).symm)
  have hb3 : Assn.list (pBuf + u1 + u2) w3.verts *
      Assn.list (pBuf + u1 + u2 + w3.verts.length) w3.edges ≤
      Assn.block (pBuf + u1 + u2) u3 :=
    (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)).trans
      (le_of_eq (Assn.block_add (pBuf + u1 + u2) w3.verts.length w3.edges.length).symm)
  have hb4 : Assn.list (pBuf + u1 + u2 + u3) w4.verts *
      Assn.list (pBuf + u1 + u2 + u3 + w4.verts.length) w4.edges ≤
      Assn.block (pBuf + u1 + u2 + u3) u4 :=
    (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)).trans
      (le_of_eq (Assn.block_add (pBuf + u1 + u2 + u3) w4.verts.length w4.edges.length).symm)
  have hbf := Assn.free_le_block (pBuf + (u1 + u2 + u3 + u4)) (x.cap - (u1 + u2 + u3 + u4))
  calc _ = (Assn.list pBuf w1.verts * Assn.list (pBuf + w1.verts.length) w1.edges) *
           (Assn.list (pBuf + u1) w2.verts * Assn.list (pBuf + u1 + w2.verts.length) w2.edges) *
           (Assn.list (pBuf + u1 + u2) w3.verts *
             Assn.list (pBuf + u1 + u2 + w3.verts.length) w3.edges) *
           (Assn.list (pBuf + u1 + u2 + u3) w4.verts *
             Assn.list (pBuf + u1 + u2 + u3 + w4.verts.length) w4.edges) *
           Assn.free (pBuf + (u1 + u2 + u3 + u4)) (x.cap - (u1 + u2 + u3 + u4)) := by ac_rfl
    _ ≤ Assn.block pBuf u1 * Assn.block (pBuf + u1) u2 * Assn.block (pBuf + u1 + u2) u3 *
        Assn.block (pBuf + u1 + u2 + u3) u4 *
        Assn.block (pBuf + (u1 + u2 + u3 + u4)) (x.cap - (u1 + u2 + u3 + u4)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le hb1 hb2) hb3) hb4) hbf
    _ = Assn.block pBuf x.cap := by
      rw [← Assn.block_add pBuf u1 u2, Nat.add_assoc pBuf u1 u2,
        ← Assn.block_add pBuf (u1 + u2) u3, Nat.add_assoc pBuf (u1 + u2) u3,
        ← Assn.block_add pBuf (u1 + u2 + u3) u4,
        ← Assn.block_add pBuf (u1 + u2 + u3 + u4) (x.cap - (u1 + u2 + u3 + u4)),
        Nat.add_sub_of_le hCap]

attribute [local irreducible] lhRunSphChordJoin1WCost

set_option maxHeartbeats 1200000 in
/-- Correctness and linear cost of `lhRunSphChordJoin4W`. -/
theorem lhRunSphChordJoin4W_meets {w : ℕ} {p : Program} {fn join1P : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphChordJoin4W join1P))
    (h1 : Meets w p join1P ((lhRunSphChordJoin1WSpec w).withCost fun x _ =>
      lhRunSphChordJoin1WCost x)) :
    Meets w p fn ((lhRunSphChordJoin4WSpec w).withCost fun x _ => lhRunSphChordJoin4WCost x) := by
  sep_enter x with hV
  rcases x with ⟨rads, radVP, radEP, ax, fs, ar, lenC, cap⟩
  rcases hV with ⟨hR8, hRP8, hEP8, hAx8, hF8, hLegs, hAr1, hAr2, hAr3, hAr4,
    hCap, hpRVP, hpREP, hpAx, hpF, hRVF, hREF, hpArcB, hpArcL, hpO, hpB, hw8⟩
  dsimp only [lhRunSphChordJoin4WCost, lhRunSphChordPathsWUsed, lhRunSphChordPathsW4] at *
  wr_set w1 := lcChordPathDet (rads.getD 2 ⟨[], []⟩) (ax.getD 2 0) (fs.getD 2 0) ar.1
    (rads.getD 1 ⟨[], []⟩) (ax.getD 1 0) (fs.getD 1 0)
  wr_set w2 := lcChordPathDet (rads.getD 5 ⟨[], []⟩) (ax.getD 5 0) (fs.getD 5 0) ar.2.1
    (rads.getD 3 ⟨[], []⟩) (ax.getD 3 0) (fs.getD 3 0)
  wr_set w3 := lcChordPathDet (rads.getD 7 ⟨[], []⟩) (ax.getD 7 0) (fs.getD 7 0) ar.2.2.1
    (rads.getD 4 ⟨[], []⟩) (ax.getD 4 0) (fs.getD 4 0)
  wr_set w4 := lcChordPathDet (rads.getD 0 ⟨[], []⟩) (ax.getD 0 0) (fs.getD 0 0) ar.2.2.2
    (rads.getD 6 ⟨[], []⟩) (ax.getD 6 0) (fs.getD 6 0)
  wr_set u1 := w1.verts.length + w1.edges.length
  wr_set u2 := w2.verts.length + w2.edges.length
  wr_set u3 := w3.verts.length + w3.edges.length
  wr_set u4 := w4.verts.length + w4.edges.length
  sep_apply rads_to_4pairs radVP radEP rads hRP8 hEP8 hR8
  sep_apply (show lhRunSphFourArcsAssn pArcBuf lenC ar =
      lhRunSphArcSlotAssn pArcBuf lenC ar.1 *
      lhRunSphArcSlotAssn (pArcBuf + (2 * lenC + 1)) lenC ar.2.1 *
      lhRunSphArcSlotAssn (pArcBuf + 2 * (2 * lenC + 1)) lenC ar.2.2.1 *
      lhRunSphArcSlotAssn (pArcBuf + 3 * (2 * lenC + 1)) lenC ar.2.2.2 from rfl)
  sep_apply free12_split3333_j4 pOut12
  sep_step -- s := 2 * lenC + 1
  rw [hs]
  -- Call 1: W1
  sep_step
  have hla0' : la0 = ar.1.edges.length := hla0
  rw [hla0']
  sep_apply (show radPairAssn radVP radEP rads 2 1 =
      Assn.list (radVP.getD 2 0) (rads.getD 2 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 2 0) (rads.getD 2 ⟨[], []⟩).edges *
      Assn.list (radVP.getD 1 0) (rads.getD 1 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 1 0) (rads.getD 1 ⟨[], []⟩).edges from rfl)
  sep_apply (show lhRunSphArcSlotAssn pArcBuf lenC ar.1 =
      Assn.list pArcBuf ar.1.verts * Assn.block (pArcBuf + ar.1.verts.length) (lenC + 1 - ar.1.verts.length) *
      Assn.list (pArcBuf + lenC + 1) ar.1.edges *
      Assn.block (pArcBuf + lenC + 1 + ar.1.edges.length) (lenC - ar.1.edges.length) from rfl)
  let in1 : LhRunSphChordJoin1WInput :=
    ⟨radVP, radEP, ax, fs, 2, 1, rads.getD 2 ⟨[], []⟩, rads.getD 1 ⟨[], []⟩, ar.1, cap⟩
  have hOut1 : lhRunSphChordJoin1WOut in1 = w1 := rfl
  have hV1 : LhRunSphChordJoin1WValid w in1
      pRadVP pRadEP pAx pF pArcBuf (pArcBuf + lenC + 1) pOut12 pBuf := by
    refine ⟨⟨by dsimp [in1]; wr_omega, by dsimp [in1]; wr_omega, by dsimp [in1]; wr_omega, by dsimp [in1]; wr_omega⟩,
      ⟨by dsimp [in1]; wr_omega, by dsimp [in1]; wr_omega, by dsimp [in1]; wr_omega, by dsimp [in1]; wr_omega⟩,
      hLegs 2 (by wr_omega), hLegs 1 (by wr_omega), hAr1.1, by rw [hOut1]; dsimp [in1]; wr_omega,
      by dsimp [in1]; wr_omega, by dsimp [in1]; wr_omega, by dsimp [in1]; wr_omega, by dsimp [in1]; wr_omega,
      hRVF 2 (by wr_omega), hREF 2 (by wr_omega), hRVF 1 (by wr_omega), hREF 1 (by wr_omega),
      by dsimp [in1]; wr_omega, by dsimp [in1]; wr_omega, by wr_omega, hpB, by wr_omega⟩
  sep_step from in1
  rw [hOut1] at *
  have hp1Eq : p1 = pBuf + u1 := hp1
  rw [hp1Eq]
  sep_apply (show Assn.list (radVP.getD 2 0) (rads.getD 2 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 2 0) (rads.getD 2 ⟨[], []⟩).edges *
      Assn.list (radVP.getD 1 0) (rads.getD 1 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 1 0) (rads.getD 1 ⟨[], []⟩).edges =
      radPairAssn radVP radEP rads 2 1 from rfl)
  sep_apply (show Assn.list pArcBuf ar.1.verts *
      Assn.block (pArcBuf + ar.1.verts.length) (lenC + 1 - ar.1.verts.length) *
      Assn.list (pArcBuf + lenC + 1) ar.1.edges *
      Assn.block (pArcBuf + lenC + 1 + ar.1.edges.length) (lenC - ar.1.edges.length) =
      lhRunSphArcSlotAssn pArcBuf lenC ar.1 from rfl)
  -- Call 2: W2
  sep_step
  have hla1' : la1 = ar.2.1.edges.length := hla1
  rw [hla1']
  sep_apply (show radPairAssn radVP radEP rads 5 3 =
      Assn.list (radVP.getD 5 0) (rads.getD 5 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 5 0) (rads.getD 5 ⟨[], []⟩).edges *
      Assn.list (radVP.getD 3 0) (rads.getD 3 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 3 0) (rads.getD 3 ⟨[], []⟩).edges from rfl)
  sep_apply (show lhRunSphArcSlotAssn (pArcBuf + (2 * lenC + 1)) lenC ar.2.1 =
      Assn.list (pArcBuf + (2 * lenC + 1)) ar.2.1.verts *
      Assn.block (pArcBuf + (2 * lenC + 1) + ar.2.1.verts.length) (lenC + 1 - ar.2.1.verts.length) *
      Assn.list (pArcBuf + (2 * lenC + 1) + lenC + 1) ar.2.1.edges *
      Assn.block (pArcBuf + (2 * lenC + 1) + lenC + 1 + ar.2.1.edges.length) (lenC - ar.2.1.edges.length) from rfl)
  let in2 : LhRunSphChordJoin1WInput :=
    ⟨radVP, radEP, ax, fs, 5, 3, rads.getD 5 ⟨[], []⟩, rads.getD 3 ⟨[], []⟩, ar.2.1, cap - u1⟩
  have hOut2 : lhRunSphChordJoin1WOut in2 = w2 := rfl
  have hV2 : LhRunSphChordJoin1WValid w in2
      pRadVP pRadEP pAx pF (pArcBuf + (2 * lenC + 1)) (pArcBuf + (2 * lenC + 1) + lenC + 1)
      (pOut12 + 3) (pBuf + u1) := by
    refine ⟨⟨by dsimp [in2]; wr_omega, by dsimp [in2]; wr_omega, by dsimp [in2]; wr_omega, by dsimp [in2]; wr_omega⟩,
      ⟨by dsimp [in2]; wr_omega, by dsimp [in2]; wr_omega, by dsimp [in2]; wr_omega, by dsimp [in2]; wr_omega⟩,
      hLegs 5 (by wr_omega), hLegs 3 (by wr_omega), hAr2.1, by rw [hOut2]; dsimp [in2]; wr_omega,
      by dsimp [in2]; wr_omega, by dsimp [in2]; wr_omega, by dsimp [in2]; wr_omega, by dsimp [in2]; wr_omega,
      hRVF 5 (by wr_omega), hREF 5 (by wr_omega), hRVF 3 (by wr_omega), hREF 3 (by wr_omega),
      by dsimp [in2]; wr_omega, by dsimp [in2]; wr_omega, by wr_omega, by dsimp [in2]; wr_omega, by wr_omega⟩
  sep_step from in2
  rw [hOut2] at *
  have hp2Eq : p2 = pBuf + u1 + u2 := hp2
  rw [hp2Eq]
  sep_apply (show Assn.list (radVP.getD 5 0) (rads.getD 5 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 5 0) (rads.getD 5 ⟨[], []⟩).edges *
      Assn.list (radVP.getD 3 0) (rads.getD 3 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 3 0) (rads.getD 3 ⟨[], []⟩).edges =
      radPairAssn radVP radEP rads 5 3 from rfl)
  sep_apply (show Assn.list (pArcBuf + (2 * lenC + 1)) ar.2.1.verts *
      Assn.block (pArcBuf + (2 * lenC + 1) + ar.2.1.verts.length) (lenC + 1 - ar.2.1.verts.length) *
      Assn.list (pArcBuf + (2 * lenC + 1) + lenC + 1) ar.2.1.edges *
      Assn.block (pArcBuf + (2 * lenC + 1) + lenC + 1 + ar.2.1.edges.length) (lenC - ar.2.1.edges.length) =
      lhRunSphArcSlotAssn (pArcBuf + (2 * lenC + 1)) lenC ar.2.1 from rfl)
  -- Call 3: W3
  sep_step
  have hla2' : la2 = ar.2.2.1.edges.length := hla2
  rw [hla2']
  sep_apply (show radPairAssn radVP radEP rads 7 4 =
      Assn.list (radVP.getD 7 0) (rads.getD 7 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 7 0) (rads.getD 7 ⟨[], []⟩).edges *
      Assn.list (radVP.getD 4 0) (rads.getD 4 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 4 0) (rads.getD 4 ⟨[], []⟩).edges from rfl)
  sep_apply (show lhRunSphArcSlotAssn (pArcBuf + 2 * (2 * lenC + 1)) lenC ar.2.2.1 =
      Assn.list (pArcBuf + 2 * (2 * lenC + 1)) ar.2.2.1.verts *
      Assn.block (pArcBuf + 2 * (2 * lenC + 1) + ar.2.2.1.verts.length) (lenC + 1 - ar.2.2.1.verts.length) *
      Assn.list (pArcBuf + 2 * (2 * lenC + 1) + lenC + 1) ar.2.2.1.edges *
      Assn.block (pArcBuf + 2 * (2 * lenC + 1) + lenC + 1 + ar.2.2.1.edges.length) (lenC - ar.2.2.1.edges.length) from rfl)
  let in3 : LhRunSphChordJoin1WInput :=
    ⟨radVP, radEP, ax, fs, 7, 4, rads.getD 7 ⟨[], []⟩, rads.getD 4 ⟨[], []⟩, ar.2.2.1, cap - u1 - u2⟩
  have hOut3 : lhRunSphChordJoin1WOut in3 = w3 := rfl
  have hV3 : LhRunSphChordJoin1WValid w in3
      pRadVP pRadEP pAx pF (pArcBuf + 2 * (2 * lenC + 1)) (pArcBuf + 2 * (2 * lenC + 1) + lenC + 1)
      (pOut12 + 6) (pBuf + u1 + u2) := by
    refine ⟨⟨by dsimp [in3]; wr_omega, by dsimp [in3]; wr_omega, by dsimp [in3]; wr_omega, by dsimp [in3]; wr_omega⟩,
      ⟨by dsimp [in3]; wr_omega, by dsimp [in3]; wr_omega, by dsimp [in3]; wr_omega, by dsimp [in3]; wr_omega⟩,
      hLegs 7 (by wr_omega), hLegs 4 (by wr_omega), hAr3.1, by rw [hOut3]; dsimp [in3]; wr_omega,
      by dsimp [in3]; wr_omega, by dsimp [in3]; wr_omega, by dsimp [in3]; wr_omega, by dsimp [in3]; wr_omega,
      hRVF 7 (by wr_omega), hREF 7 (by wr_omega), hRVF 4 (by wr_omega), hREF 4 (by wr_omega),
      by dsimp [in3]; wr_omega, by dsimp [in3]; wr_omega, by wr_omega, by dsimp [in3]; wr_omega, by wr_omega⟩
  sep_step from in3
  rw [hOut3] at *
  have hp3Eq : p3 = pBuf + u1 + u2 + u3 := hp3
  rw [hp3Eq]
  sep_apply (show Assn.list (radVP.getD 7 0) (rads.getD 7 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 7 0) (rads.getD 7 ⟨[], []⟩).edges *
      Assn.list (radVP.getD 4 0) (rads.getD 4 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 4 0) (rads.getD 4 ⟨[], []⟩).edges =
      radPairAssn radVP radEP rads 7 4 from rfl)
  sep_apply (show Assn.list (pArcBuf + 2 * (2 * lenC + 1)) ar.2.2.1.verts *
      Assn.block (pArcBuf + 2 * (2 * lenC + 1) + ar.2.2.1.verts.length) (lenC + 1 - ar.2.2.1.verts.length) *
      Assn.list (pArcBuf + 2 * (2 * lenC + 1) + lenC + 1) ar.2.2.1.edges *
      Assn.block (pArcBuf + 2 * (2 * lenC + 1) + lenC + 1 + ar.2.2.1.edges.length) (lenC - ar.2.2.1.edges.length) =
      lhRunSphArcSlotAssn (pArcBuf + 2 * (2 * lenC + 1)) lenC ar.2.2.1 from rfl)
  -- Call 4: W4
  sep_step
  have hla3' : la3 = ar.2.2.2.edges.length := hla3
  rw [hla3']
  sep_apply (show radPairAssn radVP radEP rads 0 6 =
      Assn.list (radVP.getD 0 0) (rads.getD 0 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 0 0) (rads.getD 0 ⟨[], []⟩).edges *
      Assn.list (radVP.getD 6 0) (rads.getD 6 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 6 0) (rads.getD 6 ⟨[], []⟩).edges from rfl)
  sep_apply (show lhRunSphArcSlotAssn (pArcBuf + 3 * (2 * lenC + 1)) lenC ar.2.2.2 =
      Assn.list (pArcBuf + 3 * (2 * lenC + 1)) ar.2.2.2.verts *
      Assn.block (pArcBuf + 3 * (2 * lenC + 1) + ar.2.2.2.verts.length) (lenC + 1 - ar.2.2.2.verts.length) *
      Assn.list (pArcBuf + 3 * (2 * lenC + 1) + lenC + 1) ar.2.2.2.edges *
      Assn.block (pArcBuf + 3 * (2 * lenC + 1) + lenC + 1 + ar.2.2.2.edges.length) (lenC - ar.2.2.2.edges.length) from rfl)
  let in4 : LhRunSphChordJoin1WInput :=
    ⟨radVP, radEP, ax, fs, 0, 6, rads.getD 0 ⟨[], []⟩, rads.getD 6 ⟨[], []⟩, ar.2.2.2, cap - u1 - u2 - u3⟩
  have hOut4 : lhRunSphChordJoin1WOut in4 = w4 := rfl
  have hV4 : LhRunSphChordJoin1WValid w in4
      pRadVP pRadEP pAx pF (pArcBuf + 3 * (2 * lenC + 1)) (pArcBuf + 3 * (2 * lenC + 1) + lenC + 1)
      (pOut12 + 9) (pBuf + u1 + u2 + u3) := by
    refine ⟨⟨by dsimp [in4]; wr_omega, by dsimp [in4]; wr_omega, by dsimp [in4]; wr_omega, by dsimp [in4]; wr_omega⟩,
      ⟨by dsimp [in4]; wr_omega, by dsimp [in4]; wr_omega, by dsimp [in4]; wr_omega, by dsimp [in4]; wr_omega⟩,
      hLegs 0 (by wr_omega), hLegs 6 (by wr_omega), hAr4.1, by rw [hOut4]; dsimp [in4]; wr_omega,
      by dsimp [in4]; wr_omega, by dsimp [in4]; wr_omega, by dsimp [in4]; wr_omega, by dsimp [in4]; wr_omega,
      hRVF 0 (by wr_omega), hREF 0 (by wr_omega), hRVF 6 (by wr_omega), hREF 6 (by wr_omega),
      by dsimp [in4]; wr_omega, by dsimp [in4]; wr_omega, by wr_omega, by dsimp [in4]; wr_omega, by wr_omega⟩
  sep_step from in4
  rw [hOut4] at *
  sep_apply (show Assn.list (radVP.getD 0 0) (rads.getD 0 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 0 0) (rads.getD 0 ⟨[], []⟩).edges *
      Assn.list (radVP.getD 6 0) (rads.getD 6 ⟨[], []⟩).verts *
      Assn.list (radEP.getD 6 0) (rads.getD 6 ⟨[], []⟩).edges =
      radPairAssn radVP radEP rads 0 6 from rfl)
  sep_apply (show Assn.list (pArcBuf + 3 * (2 * lenC + 1)) ar.2.2.2.verts *
      Assn.block (pArcBuf + 3 * (2 * lenC + 1) + ar.2.2.2.verts.length) (lenC + 1 - ar.2.2.2.verts.length) *
      Assn.list (pArcBuf + 3 * (2 * lenC + 1) + lenC + 1) ar.2.2.2.edges *
      Assn.block (pArcBuf + 3 * (2 * lenC + 1) + lenC + 1 + ar.2.2.2.edges.length) (lenC - ar.2.2.2.edges.length) =
      lhRunSphArcSlotAssn (pArcBuf + 3 * (2 * lenC + 1)) lenC ar.2.2.2 from rfl)
  -- Refold
  sep_apply (rads_to_4pairs radVP radEP rads hRP8 hEP8 hR8).symm
  sep_apply (show lhRunSphArcSlotAssn pArcBuf lenC ar.1 *
      lhRunSphArcSlotAssn (pArcBuf + (2 * lenC + 1)) lenC ar.2.1 *
      lhRunSphArcSlotAssn (pArcBuf + 2 * (2 * lenC + 1)) lenC ar.2.2.1 *
      lhRunSphArcSlotAssn (pArcBuf + 3 * (2 * lenC + 1)) lenC ar.2.2.2 =
      lhRunSphFourArcsAssn pArcBuf lenC ar from rfl)
  sep_apply list_join3333_j4 pOut12 pBuf w1.verts.length (pBuf + w1.verts.length)
    (pBuf + u1) w2.verts.length (pBuf + u1 + w2.verts.length)
    (pBuf + u1 + u2) w3.verts.length (pBuf + u1 + u2 + w3.verts.length)
    (pBuf + u1 + u2 + u3) w4.verts.length (pBuf + u1 + u2 + u3 + w4.verts.length)
  sep_apply (show Assn.free (pBuf + u1 + u2 + u3 + u4) (cap - u1 - u2 - u3 - u4) =
      Assn.free (pBuf + (u1 + u2 + u3 + u4)) (cap - (u1 + u2 + u3 + u4)) by congr 1 <;> wr_omega)
  have hCost1 : lhRunSphChordJoin1WCost in1 = 140 * w1.edges.length + 700 := by
    unfold lhRunSphChordJoin1WCost; rfl
  have hCost2 : lhRunSphChordJoin1WCost in2 = 140 * w2.edges.length + 700 := by
    unfold lhRunSphChordJoin1WCost; rfl
  have hCost3 : lhRunSphChordJoin1WCost in3 = 140 * w3.edges.length + 700 := by
    unfold lhRunSphChordJoin1WCost; rfl
  have hCost4 : lhRunSphChordJoin1WCost in4 = 140 * w4.edges.length + 700 := by
    unfold lhRunSphChordJoin1WCost; rfl
  refine SE.ret (v := pBuf + (u1 + u2 + u3 + u4)) (n := 2)
    ((EvalsTo.reg _).congr_val (by simp [argRegs]; wr_omega)) rfl rfl ?_
  sep_exists pRadVP, pRadEP, pAx, pF, pArcBuf, pArcLens, pOut12, pBuf
  dsimp only [lhRunSphChordPathsWMeta12, lhRunSphChordPathsWAssn, lhRunSphChordPathsWUsed,
    lhRunSphChordPathsW4]
  sep_entail

end

end MinorDecomp
