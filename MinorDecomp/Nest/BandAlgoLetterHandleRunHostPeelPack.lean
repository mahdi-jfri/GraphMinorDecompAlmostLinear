/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Nest.BandAlgoLayersMain
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (e) Far-Peel Chord CSR Packers (`BandAlgoLetterHandleRunHostPeelPack`)

Two compact procedures that pack chord `(i1, i2, Φ)` entries read from Stage (d)'s 48-word
chord descriptor table `pChD` into CSR arrays `(pI1, pI2, pPhiO, pPhiF)` for `lhRunHostPeelFar`:
1. `lhRunHostPackCh2` (2 calls to `layerCopyOff`): packs 2 chords at descriptor offsets `o0, o1`
   (used for `farR 0` at `(30, 24)` and `farR 1` at `(42, 36)`).
2. `lhRunHostPackCh4` (4 calls to `layerCopyOff`): packs the 4 annulus chords `W1..W4` at
   descriptor offsets `0, 6, 12, 18` (used for `farA`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunHostPackCh2` (2 calls) -/

/-- Input record for `lhRunHostPackCh2`. -/
structure LhRunHostPackCh2In where
  chD : List ℕ
  o0 : ℕ
  o1 : ℕ
  i10 : ℕ
  i20 : ℕ
  Φ0 : List ℕ
  i11 : ℕ
  i21 : ℕ
  Φ1 : List ℕ
  cap : ℕ
  pChD : ℕ
  pPhi0 : ℕ
  pPhi1 : ℕ
  pI1 : ℕ
  pI2 : ℕ
  pPhiO : ℕ
  pPhiF : ℕ

/-- The 2-chord list packed by `lhRunHostPackCh2`. -/
def LhRunHostPackCh2In.chs (x : LhRunHostPackCh2In) : List (ℕ × ℕ × List ℕ) :=
  [(x.i10, x.i20, x.Φ0), (x.i11, x.i21, x.Φ1)]

/-- Pack 2 chords from `pChD` at offsets `o0, o1` into `(pI1, pI2, pPhiO, pPhiF)`. Returns
`Φ0.length + Φ1.length`. -/
wram_def lhRunHostPackCh2 (copyOff : ℕ) (pChD, o0, o1, pI1, pI2, pPhiO, pPhiF) {
  a0 := mem[pChD + o0];       b0 := mem[pChD + (o0 + 1)]
  l0 := mem[pChD + (o0 + 2)]; p0 := mem[pChD + (o0 + 4)]
  a1 := mem[pChD + o1];       b1 := mem[pChD + (o1 + 1)]
  l1 := mem[pChD + (o1 + 2)]; p1 := mem[pChD + (o1 + 4)]
  mem[pI1 + 0] := a0; mem[pI1 + 1] := a1
  mem[pI2 + 0] := b0; mem[pI2 + 1] := b1
  mem[pPhiO + 0] := 0; mem[pPhiO + 1] := l0; mem[pPhiO + 2] := l0 + l1
  d := copyOff(p0, 0, pPhiF, 0, l0)
  d := copyOff(p1, 0, pPhiF + l0, 0, l1)
  return l0 + l1
}

/-- Linear cost of `lhRunHostPackCh2`. -/
def lhRunHostPackCh2Cost (x : LhRunHostPackCh2In) : ℕ :=
  45 * (x.Φ0.length + x.Φ1.length) + 300

/-- Preconditions for `lhRunHostPackCh2`. -/
def LhRunHostPackCh2In.Ok (x : LhRunHostPackCh2In) (w : ℕ) : Prop :=
  x.chD.length = 48 ∧ x.o0 + 6 ≤ 48 ∧ x.o1 + 6 ≤ 48 ∧
  x.chD.getD x.o0 0 = x.i10 ∧ x.chD.getD (x.o0 + 1) 0 = x.i20 ∧
  x.chD.getD (x.o0 + 2) 0 = x.Φ0.length ∧ x.chD.getD (x.o0 + 4) 0 = x.pPhi0 ∧
  x.chD.getD x.o1 0 = x.i11 ∧ x.chD.getD (x.o1 + 1) 0 = x.i21 ∧
  x.chD.getD (x.o1 + 2) 0 = x.Φ1.length ∧ x.chD.getD (x.o1 + 4) 0 = x.pPhi1 ∧
  x.Φ0.length + x.Φ1.length ≤ x.cap ∧
  x.pChD + 48 < 2 ^ w ∧
  x.pPhi0 + x.Φ0.length < 2 ^ w ∧ x.pPhi1 + x.Φ1.length < 2 ^ w ∧
  x.pI1 + 2 < 2 ^ w ∧ x.pI2 + 2 < 2 ^ w ∧ x.pPhiO + 3 < 2 ^ w ∧
  x.pPhiF + x.cap < 2 ^ w ∧ 48 < 2 ^ w

/-- Specification of `lhRunHostPackCh2`. -/
def lhRunHostPackCh2Spec (w : ℕ) : Spec LhRunHostPackCh2In where
  pre := fun x args =>
    ⌜args = [x.pChD, x.o0, x.o1, x.pI1, x.pI2, x.pPhiO, x.pPhiF] ∧ x.Ok w⌝ *
    Assn.list x.pChD x.chD * Assn.list x.pPhi0 x.Φ0 * Assn.list x.pPhi1 x.Φ1 *
    Assn.free x.pI1 2 * Assn.free x.pI2 2 * Assn.free x.pPhiO 3 * Assn.free x.pPhiF x.cap
  post := fun x args ret =>
    let phis := x.chs.map (·.2.2)
    ⌜args = [x.pChD, x.o0, x.o1, x.pI1, x.pI2, x.pPhiO, x.pPhiF] ∧
      ret = phis.flatten.length⌝ *
    Assn.list x.pChD x.chD * Assn.list x.pPhi0 x.Φ0 * Assn.list x.pPhi1 x.Φ1 *
    Assn.list x.pI1 (x.chs.map (·.1)) *
    Assn.list x.pI2 (x.chs.map (·.2.1)) *
    Assn.list x.pPhiO (csrListOffs phis) *
    Assn.list x.pPhiF phis.flatten *
    Assn.free (x.pPhiF + phis.flatten.length) (x.cap - phis.flatten.length)

/-! ## 2. `lhRunHostPackCh4` (4 calls) -/

/-- Input record for `lhRunHostPackCh4`. -/
structure LhRunHostPackCh4In where
  chD : List ℕ
  i10 : ℕ
  i20 : ℕ
  Φ0 : List ℕ
  i11 : ℕ
  i21 : ℕ
  Φ1 : List ℕ
  i12 : ℕ
  i22 : ℕ
  Φ2 : List ℕ
  i13 : ℕ
  i23 : ℕ
  Φ3 : List ℕ
  cap : ℕ
  pChD : ℕ
  pPhi0 : ℕ
  pPhi1 : ℕ
  pPhi2 : ℕ
  pPhi3 : ℕ
  pI1 : ℕ
  pI2 : ℕ
  pPhiO : ℕ
  pPhiF : ℕ

/-- The 4-chord list packed by `lhRunHostPackCh4`. -/
def LhRunHostPackCh4In.chs (x : LhRunHostPackCh4In) : List (ℕ × ℕ × List ℕ) :=
  [(x.i10, x.i20, x.Φ0), (x.i11, x.i21, x.Φ1), (x.i12, x.i22, x.Φ2), (x.i13, x.i23, x.Φ3)]

/-- Pack chords `0..3` (`W1..W4`) from `pChD` into `(pI1, pI2, pPhiO, pPhiF)`. Returns total
`Φ` length. -/
wram_def lhRunHostPackCh4 (copyOff : ℕ) (pChD, pI1, pI2, pPhiO, pPhiF) {
  a0 := mem[pChD + 0];  b0 := mem[pChD + 1];  l0 := mem[pChD + 2];  p0 := mem[pChD + 4]
  a1 := mem[pChD + 6];  b1 := mem[pChD + 7];  l1 := mem[pChD + 8];  p1 := mem[pChD + 10]
  a2 := mem[pChD + 12]; b2 := mem[pChD + 13]; l2 := mem[pChD + 14]; p2 := mem[pChD + 16]
  a3 := mem[pChD + 18]; b3 := mem[pChD + 19]; l3 := mem[pChD + 20]; p3 := mem[pChD + 22]
  mem[pI1 + 0] := a0; mem[pI1 + 1] := a1; mem[pI1 + 2] := a2; mem[pI1 + 3] := a3
  mem[pI2 + 0] := b0; mem[pI2 + 1] := b1; mem[pI2 + 2] := b2; mem[pI2 + 3] := b3
  pos := 0
  mem[pPhiO + 0] := 0
  d := copyOff(p0, 0, pPhiF, 0, l0)
  pos := l0
  mem[pPhiO + 1] := pos
  d := copyOff(p1, 0, pPhiF + pos, 0, l1)
  pos := pos + l1
  mem[pPhiO + 2] := pos
  d := copyOff(p2, 0, pPhiF + pos, 0, l2)
  pos := pos + l2
  mem[pPhiO + 3] := pos
  d := copyOff(p3, 0, pPhiF + pos, 0, l3)
  pos := pos + l3
  mem[pPhiO + 4] := pos
  return pos
}

/-- Linear cost of `lhRunHostPackCh4`. -/
def lhRunHostPackCh4Cost (x : LhRunHostPackCh4In) : ℕ :=
  45 * (x.Φ0.length + x.Φ1.length + x.Φ2.length + x.Φ3.length) + 550

/-- Preconditions for `lhRunHostPackCh4`. -/
def LhRunHostPackCh4In.Ok (x : LhRunHostPackCh4In) (w : ℕ) : Prop :=
  x.chD.length = 48 ∧
  x.chD.getD 0 0 = x.i10 ∧ x.chD.getD 1 0 = x.i20 ∧
  x.chD.getD 2 0 = x.Φ0.length ∧ x.chD.getD 4 0 = x.pPhi0 ∧
  x.chD.getD 6 0 = x.i11 ∧ x.chD.getD 7 0 = x.i21 ∧
  x.chD.getD 8 0 = x.Φ1.length ∧ x.chD.getD 10 0 = x.pPhi1 ∧
  x.chD.getD 12 0 = x.i12 ∧ x.chD.getD 13 0 = x.i22 ∧
  x.chD.getD 14 0 = x.Φ2.length ∧ x.chD.getD 16 0 = x.pPhi2 ∧
  x.chD.getD 18 0 = x.i13 ∧ x.chD.getD 19 0 = x.i23 ∧
  x.chD.getD 20 0 = x.Φ3.length ∧ x.chD.getD 22 0 = x.pPhi3 ∧
  x.Φ0.length + x.Φ1.length + x.Φ2.length + x.Φ3.length ≤ x.cap ∧
  x.pChD + 48 < 2 ^ w ∧
  x.pPhi0 + x.Φ0.length < 2 ^ w ∧ x.pPhi1 + x.Φ1.length < 2 ^ w ∧
  x.pPhi2 + x.Φ2.length < 2 ^ w ∧ x.pPhi3 + x.Φ3.length < 2 ^ w ∧
  x.pI1 + 4 < 2 ^ w ∧ x.pI2 + 4 < 2 ^ w ∧ x.pPhiO + 5 < 2 ^ w ∧
  x.pPhiF + x.cap < 2 ^ w ∧ 48 < 2 ^ w

/-- Specification of `lhRunHostPackCh4`. -/
def lhRunHostPackCh4Spec (w : ℕ) : Spec LhRunHostPackCh4In where
  pre := fun x args =>
    ⌜args = [x.pChD, x.pI1, x.pI2, x.pPhiO, x.pPhiF] ∧ x.Ok w⌝ *
    Assn.list x.pChD x.chD *
    Assn.list x.pPhi0 x.Φ0 * Assn.list x.pPhi1 x.Φ1 *
    Assn.list x.pPhi2 x.Φ2 * Assn.list x.pPhi3 x.Φ3 *
    Assn.free x.pI1 4 * Assn.free x.pI2 4 * Assn.free x.pPhiO 5 * Assn.free x.pPhiF x.cap
  post := fun x args ret =>
    let phis := x.chs.map (·.2.2)
    ⌜args = [x.pChD, x.pI1, x.pI2, x.pPhiO, x.pPhiF] ∧
      ret = phis.flatten.length⌝ *
    Assn.list x.pChD x.chD *
    Assn.list x.pPhi0 x.Φ0 * Assn.list x.pPhi1 x.Φ1 *
    Assn.list x.pPhi2 x.Φ2 * Assn.list x.pPhi3 x.Φ3 *
    Assn.list x.pI1 (x.chs.map (·.1)) *
    Assn.list x.pI2 (x.chs.map (·.2.1)) *
    Assn.list x.pPhiO (csrListOffs phis) *
    Assn.list x.pPhiF phis.flatten *
    Assn.free (x.pPhiF + phis.flatten.length) (x.cap - phis.flatten.length)

end

private lemma getElem_of_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length) (h : l.getD i 0 = v) :
    l[i]'hi = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private lemma copy_full_eq (S : List ℕ) :
    (List.replicate S.length 0).take 0 ++ (S.drop 0).take S.length ++
      (List.replicate S.length 0).drop (0 + S.length) = S := by
  simp

private lemma csrListOffs_two (a b : List ℕ) :
    csrListOffs [a, b] = [0, a.length, a.length + b.length] := by
  simp [csrListOffs, List.ofFn_succ]

private lemma csrListOffs_four (a b c d : List ℕ) :
    csrListOffs [a, b, c, d] =
      [0, a.length, a.length + b.length, a.length + b.length + c.length,
       a.length + b.length + c.length + d.length] := by
  simp [csrListOffs, List.ofFn_succ, Nat.add_assoc]

private lemma pack2_free_split (p l0 l1 cap : ℕ) (h : l0 + l1 ≤ cap) :
    Assn.free p cap =
    Assn.free p l0 * Assn.free (p + l0) l1 * Assn.free (p + (l0 + l1)) (cap - (l0 + l1)) := by
  rw [lhRunSph_free_peel_le p (l0 + l1) cap h, lhRunSph_free_peel p l0 l1]

private lemma pack4_free_split (p l0 l1 l2 l3 cap : ℕ) (h : l0 + l1 + l2 + l3 ≤ cap) :
    Assn.free p cap =
    Assn.free p l0 * Assn.free (p + l0) l1 * Assn.free (p + (l0 + l1)) l2 *
    Assn.free (p + (l0 + l1 + l2)) l3 *
    Assn.free (p + (l0 + l1 + l2 + l3)) (cap - (l0 + l1 + l2 + l3)) := by
  have h1 : l0 + l1 + l2 + l3 = l0 + (l1 + (l2 + l3)) := by wr_omega
  rw [lhRunSph_free_peel_le p (l0 + l1 + l2 + l3) cap h, h1,
    lhRunSph_free_peel p l0, lhRunSph_free_peel (p + l0) l1,
    show p + l0 + l1 = p + (l0 + l1) by wr_omega,
    lhRunSph_free_peel (p + (l0 + l1)) l2,
    show p + (l0 + l1) + l2 = p + (l0 + l1 + l2) by wr_omega]
  ac_rfl

private lemma pack2_join (p : ℕ) (a b : List ℕ) :
    Assn.list p a * Assn.list (p + a.length) b = Assn.list p (a ++ b) := by
  rw [Assn.list_append]

private lemma pack4_join (p : ℕ) (a b c d : List ℕ) :
    Assn.list p a * Assn.list (p + a.length) b *
    Assn.list (p + (a.length + b.length)) c *
    Assn.list (p + (a.length + b.length + c.length)) d =
    Assn.list p (a ++ b ++ c ++ d) := by
  rw [Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_append]

public section

/-- Verification of `lhRunHostPackCh2`. -/
theorem lhRunHostPackCh2_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostPackCh2 copyOff))
    (hCp : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lhRunHostPackCh2Spec w).withCost fun x _ => lhRunHostPackCh2Cost x) := by
  sep_enter x with hOk
  rcases hOk with ⟨hChL, ho0, ho1, ha0, hb0, hl0, hp0, ha1, hb1, hl1, hp1,
    hCap, hpCh, hpP0, hpP1, hpI1, hpI2, hpPO, hpPF, hw48⟩
  dsimp only [lhRunHostPackCh2Cost]
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hpFl0 : x.pPhiF + x.Φ0.length < 2 ^ w := by wr_omega
  have hpFl01 : x.pPhiF + x.Φ0.length + x.Φ1.length < 2 ^ w := by wr_omega
  have hl01w : x.Φ0.length + x.Φ1.length < 2 ^ w := by wr_omega
  have ha0' := getElem_of_getD (by wr_omega) ha0
  have hb0' := getElem_of_getD (by wr_omega) hb0
  have hl0' := getElem_of_getD (by wr_omega) hl0
  have hp0' := getElem_of_getD (by wr_omega) hp0
  have ha1' := getElem_of_getD (by wr_omega) ha1
  have hb1' := getElem_of_getD (by wr_omega) hb1
  have hl1' := getElem_of_getD (by wr_omega) hl1
  have hp1' := getElem_of_getD (by wr_omega) hp1
  sep_apply (show Assn.free x.pI1 2 = Assn.list x.pI1 [0, 0] from rfl)
  sep_apply (show Assn.free x.pI2 2 = Assn.list x.pI2 [0, 0] from rfl)
  sep_apply (show Assn.free x.pPhiO 3 = Assn.list x.pPhiO [0, 0, 0] from rfl)
  sep_apply pack2_free_split x.pPhiF x.Φ0.length x.Φ1.length x.cap hCap
  sep_apply (show Assn.free x.pPhiF x.Φ0.length = Assn.list x.pPhiF (List.replicate x.Φ0.length 0) from rfl)
  sep_apply (show Assn.free (x.pPhiF + x.Φ0.length) x.Φ1.length =
      Assn.list (x.pPhiF + x.Φ0.length) (List.replicate x.Φ1.length 0) from rfl)
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  rw [ha0'] at ha0_1; rw [hb0'] at hb0_1; rw [hl0'] at hl0_1; rw [hp0'] at hp0_1
  rw [ha1'] at ha1_1; rw [hb1'] at hb1_1; rw [hl1'] at hl1_1; rw [hp1'] at hp1_1
  subst a0 b0 l0 p0 a1 b1 l1 p1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (x.Φ0, 0, x.Φ0.length, List.replicate x.Φ0.length 0, 0)
  rw [copy_full_eq x.Φ0]
  sep_step from (x.Φ1, 0, x.Φ1.length, List.replicate x.Φ1.length 0, 0)
  rw [copy_full_eq x.Φ1]
  sep_apply pack2_join x.pPhiF x.Φ0 x.Φ1
  dsimp only [List.set, lhRunHostPackCh2Spec, LhRunHostPackCh2In.chs, Spec.withCost]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, csrListOffs_two]
  sep_run

/-- Verification of `lhRunHostPackCh4`. -/
theorem lhRunHostPackCh4_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostPackCh4 copyOff))
    (hCp : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lhRunHostPackCh4Spec w).withCost fun x _ => lhRunHostPackCh4Cost x) := by
  sep_enter x with hOk
  rcases hOk with ⟨hChL,
    ha0, hb0, hl0, hp0, ha1, hb1, hl1, hp1, ha2, hb2, hl2, hp2, ha3, hb3, hl3, hp3,
    hCap, hpCh, hpP0, hpP1, hpP2, hpP3, hpI1, hpI2, hpPO, hpPF, hw48⟩
  dsimp only [lhRunHostPackCh4Cost]
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hpF0 : x.pPhiF + x.Φ0.length < 2 ^ w := by wr_omega
  have hpF01 : x.pPhiF + x.Φ0.length + x.Φ1.length < 2 ^ w := by wr_omega
  have hpF012 : x.pPhiF + (x.Φ0.length + x.Φ1.length) + x.Φ2.length < 2 ^ w := by wr_omega
  have hpF0123 : x.pPhiF + (x.Φ0.length + x.Φ1.length + x.Φ2.length) + x.Φ3.length < 2 ^ w := by wr_omega
  have hl01 : x.Φ0.length + x.Φ1.length < 2 ^ w := by wr_omega
  have hl012 : x.Φ0.length + x.Φ1.length + x.Φ2.length < 2 ^ w := by wr_omega
  have hl0123 : x.Φ0.length + x.Φ1.length + x.Φ2.length + x.Φ3.length < 2 ^ w := by wr_omega
  have ha0' := getElem_of_getD (by rw [hChL]; decide) ha0
  have hb0' := getElem_of_getD (by rw [hChL]; decide) hb0
  have hl0' := getElem_of_getD (by rw [hChL]; decide) hl0
  have hp0' := getElem_of_getD (by rw [hChL]; decide) hp0
  have ha1' := getElem_of_getD (by rw [hChL]; decide) ha1
  have hb1' := getElem_of_getD (by rw [hChL]; decide) hb1
  have hl1' := getElem_of_getD (by rw [hChL]; decide) hl1
  have hp1' := getElem_of_getD (by rw [hChL]; decide) hp1
  have ha2' := getElem_of_getD (by rw [hChL]; decide) ha2
  have hb2' := getElem_of_getD (by rw [hChL]; decide) hb2
  have hl2' := getElem_of_getD (by rw [hChL]; decide) hl2
  have hp2' := getElem_of_getD (by rw [hChL]; decide) hp2
  have ha3' := getElem_of_getD (by rw [hChL]; decide) ha3
  have hb3' := getElem_of_getD (by rw [hChL]; decide) hb3
  have hl3' := getElem_of_getD (by rw [hChL]; decide) hl3
  have hp3' := getElem_of_getD (by rw [hChL]; decide) hp3
  sep_apply (show Assn.free x.pI1 4 = Assn.list x.pI1 [0, 0, 0, 0] from rfl)
  sep_apply (show Assn.free x.pI2 4 = Assn.list x.pI2 [0, 0, 0, 0] from rfl)
  sep_apply (show Assn.free x.pPhiO 5 = Assn.list x.pPhiO [0, 0, 0, 0, 0] from rfl)
  sep_apply pack4_free_split x.pPhiF x.Φ0.length x.Φ1.length x.Φ2.length x.Φ3.length x.cap hCap
  sep_apply (show Assn.free x.pPhiF x.Φ0.length = Assn.list x.pPhiF (List.replicate x.Φ0.length 0) from rfl)
  sep_apply (show Assn.free (x.pPhiF + x.Φ0.length) x.Φ1.length =
      Assn.list (x.pPhiF + x.Φ0.length) (List.replicate x.Φ1.length 0) from rfl)
  sep_apply (show Assn.free (x.pPhiF + (x.Φ0.length + x.Φ1.length)) x.Φ2.length =
      Assn.list (x.pPhiF + (x.Φ0.length + x.Φ1.length)) (List.replicate x.Φ2.length 0) from rfl)
  sep_apply (show Assn.free (x.pPhiF + (x.Φ0.length + x.Φ1.length + x.Φ2.length)) x.Φ3.length =
      Assn.list (x.pPhiF + (x.Φ0.length + x.Φ1.length + x.Φ2.length)) (List.replicate x.Φ3.length 0) from rfl)
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  rw [ha0'] at ha0_1; rw [hb0'] at hb0_1; rw [hl0'] at hl0_1; rw [hp0'] at hp0_1
  rw [ha1'] at ha1_1; rw [hb1'] at hb1_1; rw [hl1'] at hl1_1; rw [hp1'] at hp1_1
  rw [ha2'] at ha2_1; rw [hb2'] at hb2_1; rw [hl2'] at hl2_1; rw [hp2'] at hp2_1
  rw [ha3'] at ha3_1; rw [hb3'] at hb3_1; rw [hl3'] at hl3_1; rw [hp3'] at hp3_1
  subst a0 b0 l0 p0 a1 b1 l1 p1 a2 b2 l2 p2 a3 b3 l3 p3
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step
  sep_step from (x.Φ0, 0, x.Φ0.length, List.replicate x.Φ0.length 0, 0)
  rw [copy_full_eq x.Φ0]
  sep_step; sep_step
  sep_step from (x.Φ1, 0, x.Φ1.length, List.replicate x.Φ1.length 0, 0)
  rw [copy_full_eq x.Φ1]
  sep_step; subst pos; sep_step
  sep_step from (x.Φ2, 0, x.Φ2.length, List.replicate x.Φ2.length 0, 0)
  rw [copy_full_eq x.Φ2]
  sep_step; subst pos; sep_step
  sep_step from (x.Φ3, 0, x.Φ3.length, List.replicate x.Φ3.length 0, 0)
  rw [copy_full_eq x.Φ3]
  sep_step; subst pos; sep_step
  sep_apply pack4_join x.pPhiF x.Φ0 x.Φ1 x.Φ2 x.Φ3
  subst pos_1
  dsimp only [List.set, lhRunHostPackCh4Spec, LhRunHostPackCh4In.chs, Spec.withCost]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, List.append_assoc, Nat.add_assoc, csrListOffs_four]
  sep_run

end

end MinorDecomp
