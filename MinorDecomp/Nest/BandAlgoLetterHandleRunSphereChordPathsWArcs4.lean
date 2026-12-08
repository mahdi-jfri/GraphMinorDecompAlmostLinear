/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelB
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPathsWArc1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1f-b: Fast Four Extra-Level Avoiding Arcs (`lhRunSphChordPathsWArcs4`)

4-call helper calling `lhRunSphChordPathsWArc1` four times to compute the four avoiding arcs
`lhRunSphFourArcsOut C conts` in `640 * |C.verts| + 3600` steps from the precomputed cycle
indices `pos[0..7]` of the 8 contacts `conts[0..7]`. Emits the exact same `lhRunSphFourArcsAssn`
layout and `pLens[0..3]` as `lhRunSphFourArcs`, with zero dropped cells.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphChordPathsWArcs4`. -/
structure LhRunSphChordPathsWArcs4Input where
  C : Cycle
  conts : List ℕ
  pos : List ℕ

/-- Fast linear cost bound for `lhRunSphChordPathsWArcs4`: `640 * lenC + 3600`. -/
def lhRunSphChordPathsWArcs4Cost (lenC : ℕ) : ℕ :=
  640 * lenC + 3600

/-- Precondition bundle for `lhRunSphChordPathsWArcs4`. -/
structure LhRunSphChordPathsWArcs4Valid (w : ℕ) (x : LhRunSphChordPathsWArcs4Input)
    (pCV pCE pPos pAv pArcBuf pLens : ℕ) : Prop where
  hNodup : x.C.verts.Nodup
  hEL : x.C.edges.length = x.C.verts.length
  hPos : 0 < x.C.verts.length
  hC8 : x.conts.length = 8
  hP8 : x.pos.length = 8
  hPosLt : ∀ j < 8, x.pos.getD j 0 < x.C.verts.length
  hPosEq : ∀ j < 8, x.C.verts.getD (x.pos.getD j 0) 0 = x.conts.getD j 0
  hpCV : pCV + x.C.verts.length < 2 ^ w
  hpCE : pCE + x.C.verts.length < 2 ^ w
  hpPos : pPos + 8 < 2 ^ w
  hpAv : pAv + 6 < 2 ^ w
  hpArcBuf : pArcBuf + 4 * (2 * x.C.verts.length + 1) < 2 ^ w
  hpLens : pLens + 4 < 2 ^ w
  hw2L : 2 * x.C.verts.length + 2 < 2 ^ w
  hw6 : 6 < 2 ^ w

/-- Compute the 4 avoiding arcs along `C` into `pArcBuf` and their edge lengths into `pLens`
in `640 * lenC + 3600` steps. -/
wram_def lhRunSphChordPathsWArcs4 (arc1P : ℕ)
    (pCV, pCE, lenC, pPos, pAv, pArcBuf, pLens) {
  i0 := mem[pPos + 0]
  i1 := mem[pPos + 1]
  i2 := mem[pPos + 2]
  i3 := mem[pPos + 3]
  i4 := mem[pPos + 4]
  i5 := mem[pPos + 5]
  i6 := mem[pPos + 6]
  i7 := mem[pPos + 7]
  s := 2 * lenC + 1
  -- Arc 0: i1 -> i2 avoiding [i0, i3, i4, i5, i6, i7]
  mem[pAv + 0] := i0; mem[pAv + 1] := i3; mem[pAv + 2] := i4
  mem[pAv + 3] := i5; mem[pAv + 4] := i6; mem[pAv + 5] := i7
  l0 := arc1P(pCV, pCE, lenC, i1, i2, pAv, pArcBuf, pArcBuf + lenC + 1)
  mem[pLens + 0] := l0
  -- Arc 1: i3 -> i5 avoiding [i0, i1, i2, i4, i6, i7]
  mem[pAv + 1] := i1; mem[pAv + 2] := i2; mem[pAv + 3] := i4
  l1 := arc1P(pCV, pCE, lenC, i3, i5, pAv, pArcBuf + s, pArcBuf + s + lenC + 1)
  mem[pLens + 1] := l1
  -- Arc 2: i4 -> i7 avoiding [i0, i1, i2, i3, i5, i6]
  mem[pAv + 3] := i3; mem[pAv + 4] := i5; mem[pAv + 5] := i6
  l2 := arc1P(pCV, pCE, lenC, i4, i7, pAv, pArcBuf + 2 * s, pArcBuf + 2 * s + lenC + 1)
  mem[pLens + 2] := l2
  -- Arc 3: i6 -> i0 avoiding [i1, i2, i3, i4, i5, i7]
  mem[pAv + 0] := i1; mem[pAv + 1] := i2; mem[pAv + 2] := i3
  mem[pAv + 3] := i4; mem[pAv + 4] := i5; mem[pAv + 5] := i7
  l3 := arc1P(pCV, pCE, lenC, i6, i0, pAv, pArcBuf + 3 * s, pArcBuf + 3 * s + lenC + 1)
  mem[pLens + 3] := l3
  return 0
}

/-- Specification of `lhRunSphChordPathsWArcs4`. -/
def lhRunSphChordPathsWArcs4Spec (w : ℕ) : Spec LhRunSphChordPathsWArcs4Input where
  pre := fun x args =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pPos : ℕ) (pAv : ℕ) (pArcBuf : ℕ) (pLens : ℕ),
      let L := x.C.verts.length
      ⌜args = [pCV, pCE, L, pPos, pAv, pArcBuf, pLens] ∧
        LhRunSphChordPathsWArcs4Valid w x pCV pCE pPos pAv pArcBuf pLens⌝ *
      Assn.list pCV x.C.verts *
      Assn.list pCE x.C.edges *
      Assn.list pPos x.pos *
      Assn.free pAv 6 *
      Assn.free pArcBuf (4 * (2 * L + 1)) *
      Assn.free pLens 4
  post := fun x args ret =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pPos : ℕ) (pAv : ℕ) (pArcBuf : ℕ) (pLens : ℕ),
      let L := x.C.verts.length
      let ar := lhRunSphFourArcsOut x.C x.conts
      ⌜args = [pCV, pCE, L, pPos, pAv, pArcBuf, pLens] ∧ ret = 0 ∧
        ar.1.edges.length + 1 = ar.1.verts.length ∧ ar.1.edges.length ≤ L ∧
        ar.2.1.edges.length + 1 = ar.2.1.verts.length ∧ ar.2.1.edges.length ≤ L ∧
        ar.2.2.1.edges.length + 1 = ar.2.2.1.verts.length ∧ ar.2.2.1.edges.length ≤ L ∧
        ar.2.2.2.edges.length + 1 = ar.2.2.2.verts.length ∧ ar.2.2.2.edges.length ≤ L⌝ *
      Assn.list pCV x.C.verts *
      Assn.list pCE x.C.edges *
      Assn.list pPos x.pos *
      Assn.block pAv 6 *
      lhRunSphFourArcsAssn pArcBuf L ar *
      Assn.list pLens [ar.1.edges.length, ar.2.1.edges.length,
        ar.2.2.1.edges.length, ar.2.2.2.edges.length]

end

private lemma free_arcbuf_split_a4 (pArcBuf L : ℕ) :
    let s := 2 * L + 1
    Assn.free pArcBuf (4 * s) =
      Assn.free pArcBuf (L + 1) * Assn.free (pArcBuf + L + 1) L *
      Assn.free (pArcBuf + s) (L + 1) * Assn.free (pArcBuf + s + L + 1) L *
      Assn.free (pArcBuf + 2 * s) (L + 1) * Assn.free (pArcBuf + 2 * s + L + 1) L *
      Assn.free (pArcBuf + 3 * s) (L + 1) * Assn.free (pArcBuf + 3 * s + L + 1) L := by
  dsimp only
  wr_set s := 2 * L + 1
  have h1 : Assn.free pArcBuf (4 * s) =
      Assn.free pArcBuf s * Assn.free (pArcBuf + s) s *
      Assn.free (pArcBuf + 2 * s) s * Assn.free (pArcBuf + 3 * s) s := by
    have h2 : pArcBuf + 2 * s = pArcBuf + (s + s) := by wr_omega
    have h3 : pArcBuf + 3 * s = pArcBuf + (s + s + s) := by wr_omega
    rw [h3, h2, ← Assn.free_add' pArcBuf s s,
      ← Assn.free_add' pArcBuf (s + s) s,
      ← Assn.free_add' pArcBuf (s + s + s) s]
    congr 1; wr_omega
  have hslot : ∀ b, Assn.free b s = Assn.free b (L + 1) * Assn.free (b + L + 1) L := fun b => by
    rw [show s = (L + 1) + L by wr_omega, Assn.free_add', Nat.add_assoc]
  rw [h1, hslot pArcBuf, hslot (pArcBuf + s), hslot (pArcBuf + 2 * s), hslot (pArcBuf + 3 * s)]
  ac_rfl

private lemma free6_to_list_a4 (p : ℕ) :
    Assn.free p 6 = Assn.list p [0, 0, 0, 0, 0, 0] := rfl

private lemma free4_to_list_a4 (p : ℕ) :
    Assn.free p 4 = Assn.list p [0, 0, 0, 0] := rfl

public section

attribute [local irreducible] lhRunSphChordPathsWArc1Cost

set_option maxHeartbeats 1200000 in
/-- Correctness and fast linear cost (`640 * lenC + 3600`) of `lhRunSphChordPathsWArcs4`. -/
theorem lhRunSphChordPathsWArcs4_meets {w : ℕ} {p : Program} {fn arc1P : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphChordPathsWArcs4 arc1P))
    (h1 : Meets w p arc1P ((lhRunSphChordPathsWArc1Spec w).withCost fun x _ =>
      lhRunSphChordPathsWArc1Cost x.C.verts.length)) :
    Meets w p fn ((lhRunSphChordPathsWArcs4Spec w).withCost fun x _ =>
      lhRunSphChordPathsWArcs4Cost x.C.verts.length) := by
  sep_enter x with hV
  rcases x with ⟨C, conts, pos⟩
  rcases hV with ⟨hNodup, hEL, hPos, hC8, hP8, hPosLt, hPosEq,
    hpCV, hpCE, hpPos, hpAv, hpArcB, hpLens, hw2L, hw6⟩
  dsimp only [lhRunSphChordPathsWArcs4Cost] at *
  wr_set L := C.verts.length with hL
  wr_set ar := lhRunSphFourArcsOut C conts
  have hCost1 : lhRunSphChordPathsWArc1Cost L = 160 * L + 800 := by
    unfold lhRunSphChordPathsWArc1Cost; rfl
  sep_apply free6_to_list_a4 pAv
  sep_apply free4_to_list_a4 pLens
  sep_apply free_arcbuf_split_a4 pArcBuf L
  -- Load i0..i7 and compute s
  iterate 9 sep_step
  simp only [← List.getD_eq_getElem _ 0] at *
  rw [hs]
  -- Arc 0: i1 -> i2 avoiding [i0, i3, i4, i5, i6, i7]
  iterate 6 sep_step
  have hAr0 : lcCycleArcAvoiding C (C.verts.getD (pos.getD 1 0) 0) (C.verts.getD (pos.getD 2 0) 0)
      ([pos.getD 0 0, pos.getD 3 0, pos.getD 4 0, pos.getD 5 0, pos.getD 6 0, pos.getD 7 0].map
        fun k => C.verts.getD k 0) = ar.1 := by
    simp only [List.map_cons, List.map_nil, ar, lhRunSphFourArcsOut]
    rw [hPosEq 0 (by wr_omega), hPosEq 1 (by wr_omega), hPosEq 2 (by wr_omega), hPosEq 3 (by wr_omega),
      hPosEq 4 (by wr_omega), hPosEq 5 (by wr_omega), hPosEq 6 (by wr_omega), hPosEq 7 (by wr_omega)]
  have hV0 : LhRunSphChordPathsWArc1Valid w
      ⟨C, pos.getD 1 0, pos.getD 2 0,
       [pos.getD 0 0, pos.getD 3 0, pos.getD 4 0, pos.getD 5 0, pos.getD 6 0, pos.getD 7 0]⟩
      pCV pCE pAv pArcBuf (pArcBuf + L + 1) :=
    ⟨hNodup, hEL, hPos, hPosLt 1 (by wr_omega), hPosLt 2 (by wr_omega), rfl,
     by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPosLt 0 (by wr_omega)
        · exact hPosLt 3 (by wr_omega)
        · exact hPosLt 4 (by wr_omega)
        · exact hPosLt 5 (by wr_omega)
        · exact hPosLt 6 (by wr_omega)
        · exact hPosLt 7 (by wr_omega),
     hpCV, hpCE, hpAv, by dsimp only; wr_omega, by dsimp only; wr_omega, hw2L, hw6⟩
  sep_step from (⟨C, pos.getD 1 0, pos.getD 2 0,
    [pos.getD 0 0, pos.getD 3 0, pos.getD 4 0, pos.getD 5 0, pos.getD 6 0, pos.getD 7 0]⟩ :
    LhRunSphChordPathsWArc1Input)
  rw [hAr0] at *
  sep_step -- mem[pLens + 0] := l0
  -- Arc 1: i3 -> i5 avoiding [i0, i1, i2, i4, i6, i7]
  iterate 3 sep_step
  have hAr1 : lcCycleArcAvoiding C (C.verts.getD (pos.getD 3 0) 0) (C.verts.getD (pos.getD 5 0) 0)
      ([pos.getD 0 0, pos.getD 1 0, pos.getD 2 0, pos.getD 4 0, pos.getD 6 0, pos.getD 7 0].map
        fun k => C.verts.getD k 0) = ar.2.1 := by
    simp only [List.map_cons, List.map_nil, ar, lhRunSphFourArcsOut]
    rw [hPosEq 0 (by wr_omega), hPosEq 1 (by wr_omega), hPosEq 2 (by wr_omega), hPosEq 3 (by wr_omega),
      hPosEq 4 (by wr_omega), hPosEq 5 (by wr_omega), hPosEq 6 (by wr_omega), hPosEq 7 (by wr_omega)]
  have hV1 : LhRunSphChordPathsWArc1Valid w
      ⟨C, pos.getD 3 0, pos.getD 5 0,
       [pos.getD 0 0, pos.getD 1 0, pos.getD 2 0, pos.getD 4 0, pos.getD 6 0, pos.getD 7 0]⟩
      pCV pCE pAv (pArcBuf + (2 * L + 1)) (pArcBuf + (2 * L + 1) + L + 1) :=
    ⟨hNodup, hEL, hPos, hPosLt 3 (by wr_omega), hPosLt 5 (by wr_omega), rfl,
     by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPosLt 0 (by wr_omega)
        · exact hPosLt 1 (by wr_omega)
        · exact hPosLt 2 (by wr_omega)
        · exact hPosLt 4 (by wr_omega)
        · exact hPosLt 6 (by wr_omega)
        · exact hPosLt 7 (by wr_omega),
     hpCV, hpCE, hpAv, by dsimp only; wr_omega, by dsimp only; wr_omega, hw2L, hw6⟩
  sep_step from (⟨C, pos.getD 3 0, pos.getD 5 0,
    [pos.getD 0 0, pos.getD 1 0, pos.getD 2 0, pos.getD 4 0, pos.getD 6 0, pos.getD 7 0]⟩ :
    LhRunSphChordPathsWArc1Input)
  rw [hAr1] at *
  sep_step -- mem[pLens + 1] := l1
  -- Arc 2: i4 -> i7 avoiding [i0, i1, i2, i3, i5, i6]
  iterate 3 sep_step
  have hAr2 : lcCycleArcAvoiding C (C.verts.getD (pos.getD 4 0) 0) (C.verts.getD (pos.getD 7 0) 0)
      ([pos.getD 0 0, pos.getD 1 0, pos.getD 2 0, pos.getD 3 0, pos.getD 5 0, pos.getD 6 0].map
        fun k => C.verts.getD k 0) = ar.2.2.1 := by
    simp only [List.map_cons, List.map_nil, ar, lhRunSphFourArcsOut]
    rw [hPosEq 0 (by wr_omega), hPosEq 1 (by wr_omega), hPosEq 2 (by wr_omega), hPosEq 3 (by wr_omega),
      hPosEq 4 (by wr_omega), hPosEq 5 (by wr_omega), hPosEq 6 (by wr_omega), hPosEq 7 (by wr_omega)]
  have hV2 : LhRunSphChordPathsWArc1Valid w
      ⟨C, pos.getD 4 0, pos.getD 7 0,
       [pos.getD 0 0, pos.getD 1 0, pos.getD 2 0, pos.getD 3 0, pos.getD 5 0, pos.getD 6 0]⟩
      pCV pCE pAv (pArcBuf + 2 * (2 * L + 1)) (pArcBuf + 2 * (2 * L + 1) + L + 1) :=
    ⟨hNodup, hEL, hPos, hPosLt 4 (by wr_omega), hPosLt 7 (by wr_omega), rfl,
     by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPosLt 0 (by wr_omega)
        · exact hPosLt 1 (by wr_omega)
        · exact hPosLt 2 (by wr_omega)
        · exact hPosLt 3 (by wr_omega)
        · exact hPosLt 5 (by wr_omega)
        · exact hPosLt 6 (by wr_omega),
     hpCV, hpCE, hpAv, by dsimp only; wr_omega, by dsimp only; wr_omega, hw2L, hw6⟩
  sep_step from (⟨C, pos.getD 4 0, pos.getD 7 0,
    [pos.getD 0 0, pos.getD 1 0, pos.getD 2 0, pos.getD 3 0, pos.getD 5 0, pos.getD 6 0]⟩ :
    LhRunSphChordPathsWArc1Input)
  rw [hAr2] at *
  sep_step -- mem[pLens + 2] := l2
  -- Arc 3: i6 -> i0 avoiding [i1, i2, i3, i4, i5, i7]
  iterate 6 sep_step
  have hAr3 : lcCycleArcAvoiding C (C.verts.getD (pos.getD 6 0) 0) (C.verts.getD (pos.getD 0 0) 0)
      ([pos.getD 1 0, pos.getD 2 0, pos.getD 3 0, pos.getD 4 0, pos.getD 5 0, pos.getD 7 0].map
        fun k => C.verts.getD k 0) = ar.2.2.2 := by
    simp only [List.map_cons, List.map_nil, ar, lhRunSphFourArcsOut]
    rw [hPosEq 0 (by wr_omega), hPosEq 1 (by wr_omega), hPosEq 2 (by wr_omega), hPosEq 3 (by wr_omega),
      hPosEq 4 (by wr_omega), hPosEq 5 (by wr_omega), hPosEq 6 (by wr_omega), hPosEq 7 (by wr_omega)]
  have hV3 : LhRunSphChordPathsWArc1Valid w
      ⟨C, pos.getD 6 0, pos.getD 0 0,
       [pos.getD 1 0, pos.getD 2 0, pos.getD 3 0, pos.getD 4 0, pos.getD 5 0, pos.getD 7 0]⟩
      pCV pCE pAv (pArcBuf + 3 * (2 * L + 1)) (pArcBuf + 3 * (2 * L + 1) + L + 1) :=
    ⟨hNodup, hEL, hPos, hPosLt 6 (by wr_omega), hPosLt 0 (by wr_omega), rfl,
     by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPosLt 1 (by wr_omega)
        · exact hPosLt 2 (by wr_omega)
        · exact hPosLt 3 (by wr_omega)
        · exact hPosLt 4 (by wr_omega)
        · exact hPosLt 5 (by wr_omega)
        · exact hPosLt 7 (by wr_omega),
     hpCV, hpCE, hpAv, by dsimp only; wr_omega, by dsimp only; wr_omega, hw2L, hw6⟩
  sep_step from (⟨C, pos.getD 6 0, pos.getD 0 0,
    [pos.getD 1 0, pos.getD 2 0, pos.getD 3 0, pos.getD 4 0, pos.getD 5 0, pos.getD 7 0]⟩ :
    LhRunSphChordPathsWArc1Input)
  rw [hAr3] at *
  sep_step -- mem[pLens + 3] := l3
  -- Fold pAv into Assn.block pAv 6, return 0
  sep_apply (Assn.list_le_block rfl :
    Assn.list pAv [pos.getD 1 0, pos.getD 2 0, pos.getD 3 0,
      pos.getD 4 0, pos.getD 5 0, pos.getD 7 0] ≤ Assn.block pAv 6)
  sep_step
  all_goals try (rw [← hL, hCost1]; unfold lhRunSphFourArcsAssn lhRunSphArcSlotAssn; dsimp only [ar]; sep_entail)
  all_goals try (rw [hl0, hl1, hl2, hl3]; rfl)

end

end MinorDecomp
