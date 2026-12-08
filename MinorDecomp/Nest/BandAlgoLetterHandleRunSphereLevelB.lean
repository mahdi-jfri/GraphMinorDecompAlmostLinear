/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereArcs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 4b: Four Level Arcs (`lhRunSphFourArcs`)

Given cycle `Ci` and its 8 radial contact vertices `pCont = [xAa, xAb, xBa, xBb, yAa, yAb, yBa,
yBb]`, computes the 4 avoiding arcs matching `lhLevelArcsDet` (`ar.1, ar.2.1, ar.2.2.1, ar.2.2.2`)
via 4 calls to `lhRunCycleArc6` into a contiguous `4 * (2 * lenC + 1)`-word buffer `pArcBuf`,
storing their 4 edge lengths at `pLens[0..3]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphFourArcs`. -/
structure LhRunSphFourArcsInput where
  C : Cycle
  conts : List ℕ

/-- The 4 avoiding arcs computed from `C` and the 8 contacts `[xAa, xAb, xBa, xBb, yAa, yAb, yBa,
yBb]`, matching `lhLevelArcsDet`. -/
def lhRunSphFourArcsOut (C : Cycle) (conts : List ℕ) : Path × Path × Path × Path :=
  let xAa := conts.getD 0 0; let xAb := conts.getD 1 0
  let xBa := conts.getD 2 0; let xBb := conts.getD 3 0
  let yAa := conts.getD 4 0; let yAb := conts.getD 5 0
  let yBa := conts.getD 6 0; let yBb := conts.getD 7 0
  (lcCycleArcAvoiding C xAb xBa [xAa, xBb, yAa, yAb, yBa, yBb],
   lcCycleArcAvoiding C xBb yAb [xAa, xAb, xBa, yAa, yBa, yBb],
   lcCycleArcAvoiding C yAa yBb [xAa, xAb, xBa, xBb, yAb, yBa],
   lcCycleArcAvoiding C yBa xAa [xAb, xBa, xBb, yAa, yAb, yBb])

/-- Heap assertion for one arc stored in a `(lenC + 1) + lenC`-word slot at `base`. -/
def lhRunSphArcSlotAssn (base lenC : ℕ) (arc : Path) : Assn :=
  Assn.list base arc.verts *
  Assn.block (base + arc.verts.length) (lenC + 1 - arc.verts.length) *
  Assn.list (base + lenC + 1) arc.edges *
  Assn.block (base + lenC + 1 + arc.edges.length) (lenC - arc.edges.length)

/-- Heap assertion for all 4 arcs stored contiguously at `pArcBuf`. -/
def lhRunSphFourArcsAssn (pArcBuf lenC : ℕ) (ar : Path × Path × Path × Path) : Assn :=
  let s := 2 * lenC + 1
  lhRunSphArcSlotAssn pArcBuf lenC ar.1 *
  lhRunSphArcSlotAssn (pArcBuf + s) lenC ar.2.1 *
  lhRunSphArcSlotAssn (pArcBuf + 2 * s) lenC ar.2.2.1 *
  lhRunSphArcSlotAssn (pArcBuf + 3 * s) lenC ar.2.2.2

/-- Linear cost bound for `lhRunSphFourArcs`. -/
def lhRunSphFourArcsCost (lenC : ℕ) : ℕ :=
  3500 * lenC + 4000

/-- Precondition bundle for `lhRunSphFourArcs`. -/
structure LhRunSphFourArcsValid (w : ℕ) (x : LhRunSphFourArcsInput)
    (pCV pCE pCont pAv pArcBuf pLens : ℕ) : Prop where
  hEL : x.C.edges.length = x.C.verts.length
  hPos : 0 < x.C.verts.length
  hC8 : x.conts.length = 8
  hCMem : ∀ j < 8, x.conts.getD j 0 ∈ x.C.verts
  hCLt : ∀ j < 8, x.conts.getD j 0 < 2 ^ w
  hpCV : pCV + x.C.verts.length < 2 ^ w
  hpCE : pCE + x.C.verts.length < 2 ^ w
  hpCont : pCont + 8 < 2 ^ w
  hpAv : pAv + 6 < 2 ^ w
  hpArcBuf : pArcBuf + 4 * (2 * x.C.verts.length + 1) < 2 ^ w
  hpLens : pLens + 4 < 2 ^ w
  hw2L : 2 * x.C.verts.length + 2 < 2 ^ w

/-- Compute the 4 avoiding arcs along `Ci` into `pArcBuf` and their edge lengths into `pLens`. -/
wram_def lhRunSphFourArcs (arc6P : ℕ) (pCV, pCE, lenC, pCont, pAv, pArcBuf, pLens) {
  xAa := mem[pCont + 0]
  xAb := mem[pCont + 1]
  xBa := mem[pCont + 2]
  xBb := mem[pCont + 3]
  yAa := mem[pCont + 4]
  yAb := mem[pCont + 5]
  yBa := mem[pCont + 6]
  yBb := mem[pCont + 7]
  s := 2 * lenC + 1
  -- Arc 0: xAb -> xBa avoiding [xAa, xBb, yAa, yAb, yBa, yBb]
  mem[pAv + 0] := xAa
  mem[pAv + 1] := xBb
  mem[pAv + 2] := yAa
  mem[pAv + 3] := yAb
  mem[pAv + 4] := yBa
  mem[pAv + 5] := yBb
  l0 := arc6P(pCV, pCE, lenC, xAb, xBa, pAv, pArcBuf, pArcBuf + lenC + 1)
  mem[pLens + 0] := l0
  -- Arc 1: xBb -> yAb avoiding [xAa, xAb, xBa, yAa, yBa, yBb]
  mem[pAv + 1] := xAb
  mem[pAv + 2] := xBa
  mem[pAv + 3] := yAa
  l1 := arc6P(pCV, pCE, lenC, xBb, yAb, pAv, pArcBuf + s, pArcBuf + s + lenC + 1)
  mem[pLens + 1] := l1
  -- Arc 2: yAa -> yBb avoiding [xAa, xAb, xBa, xBb, yAb, yBa]
  mem[pAv + 3] := xBb
  mem[pAv + 4] := yAb
  mem[pAv + 5] := yBa
  l2 := arc6P(pCV, pCE, lenC, yAa, yBb, pAv, pArcBuf + 2 * s, pArcBuf + 2 * s + lenC + 1)
  mem[pLens + 2] := l2
  -- Arc 3: yBa -> xAa avoiding [xAb, xBa, xBb, yAa, yAb, yBb]
  mem[pAv + 0] := xAb
  mem[pAv + 1] := xBa
  mem[pAv + 2] := xBb
  mem[pAv + 3] := yAa
  mem[pAv + 4] := yAb
  mem[pAv + 5] := yBb
  l3 := arc6P(pCV, pCE, lenC, yBa, xAa, pAv, pArcBuf + 3 * s, pArcBuf + 3 * s + lenC + 1)
  mem[pLens + 3] := l3
  return 0
}

/-- Specification of `lhRunSphFourArcs`. -/
def lhRunSphFourArcsSpec (w : ℕ) : Spec LhRunSphFourArcsInput where
  pre := fun x args =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pCont : ℕ) (pAv : ℕ) (pArcBuf : ℕ) (pLens : ℕ),
      let L := x.C.verts.length
      ⌜args = [pCV, pCE, L, pCont, pAv, pArcBuf, pLens] ∧
        LhRunSphFourArcsValid w x pCV pCE pCont pAv pArcBuf pLens⌝ *
      Assn.list pCV x.C.verts *
      Assn.list pCE x.C.edges *
      Assn.list pCont x.conts *
      Assn.free pAv 6 *
      Assn.free pArcBuf (4 * (2 * L + 1)) *
      Assn.free pLens 4
  post := fun x args ret =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pCont : ℕ) (pAv : ℕ) (pArcBuf : ℕ) (pLens : ℕ),
      let L := x.C.verts.length
      let ar := lhRunSphFourArcsOut x.C x.conts
      ⌜args = [pCV, pCE, L, pCont, pAv, pArcBuf, pLens] ∧ ret = 0 ∧
        ar.1.edges.length + 1 = ar.1.verts.length ∧ ar.1.edges.length ≤ L ∧
        ar.2.1.edges.length + 1 = ar.2.1.verts.length ∧ ar.2.1.edges.length ≤ L ∧
        ar.2.2.1.edges.length + 1 = ar.2.2.1.verts.length ∧ ar.2.2.1.edges.length ≤ L ∧
        ar.2.2.2.edges.length + 1 = ar.2.2.2.verts.length ∧ ar.2.2.2.edges.length ≤ L⌝ *
      Assn.list pCV x.C.verts *
      Assn.list pCE x.C.edges *
      Assn.list pCont x.conts *
      Assn.block pAv 6 *
      lhRunSphFourArcsAssn pArcBuf L ar *
      Assn.list pLens [ar.1.edges.length, ar.2.1.edges.length,
        ar.2.2.1.edges.length, ar.2.2.2.edges.length]

end

public lemma lhRunSphArcSlotAssn_le_block (base lenC : ℕ) (arc : Path)
    (hV : arc.verts.length ≤ lenC + 1) (hE : arc.edges.length ≤ lenC) :
    lhRunSphArcSlotAssn base lenC arc ≤ Assn.block base (2 * lenC + 1) := by
  unfold lhRunSphArcSlotAssn
  have h1 : Assn.list base arc.verts ≤ Assn.block base arc.verts.length := Assn.list_le_block rfl
  have h2 : Assn.list (base + lenC + 1) arc.edges ≤ Assn.block (base + lenC + 1) arc.edges.length :=
    Assn.list_le_block rfl
  have hall : Assn.block base arc.verts.length *
      Assn.block (base + arc.verts.length) (lenC + 1 - arc.verts.length) *
      Assn.block (base + lenC + 1) arc.edges.length *
      Assn.block (base + lenC + 1 + arc.edges.length) (lenC - arc.edges.length) =
      Assn.block base (2 * lenC + 1) := by
    rw [lhRunSph_block_add_eq rfl,
      show arc.verts.length + (lenC + 1 - arc.verts.length) = lenC + 1 by wr_omega,
      lhRunSph_block_add_eq (by wr_omega),
      lhRunSph_block_add_eq (by wr_omega)]
    congr 1; wr_omega
  rw [← hall]; gcongr

public lemma lhRunSphFourArcsAssn_le_block (pArcBuf lenC : ℕ) (ar : Path × Path × Path × Path)
    (h1 : ar.1.verts.length ≤ lenC + 1 ∧ ar.1.edges.length ≤ lenC)
    (h2 : ar.2.1.verts.length ≤ lenC + 1 ∧ ar.2.1.edges.length ≤ lenC)
    (h3 : ar.2.2.1.verts.length ≤ lenC + 1 ∧ ar.2.2.1.edges.length ≤ lenC)
    (h4 : ar.2.2.2.verts.length ≤ lenC + 1 ∧ ar.2.2.2.edges.length ≤ lenC) :
    lhRunSphFourArcsAssn pArcBuf lenC ar ≤ Assn.block pArcBuf (4 * (2 * lenC + 1)) := by
  unfold lhRunSphFourArcsAssn
  wr_set s := 2 * lenC + 1
  have b1 := lhRunSphArcSlotAssn_le_block pArcBuf lenC ar.1 h1.1 h1.2
  have b2 := lhRunSphArcSlotAssn_le_block (pArcBuf + s) lenC ar.2.1 h2.1 h2.2
  have b3 := lhRunSphArcSlotAssn_le_block (pArcBuf + 2 * s) lenC ar.2.2.1 h3.1 h3.2
  have b4 := lhRunSphArcSlotAssn_le_block (pArcBuf + 3 * s) lenC ar.2.2.2 h4.1 h4.2
  have hall : Assn.block pArcBuf s * Assn.block (pArcBuf + s) s *
      Assn.block (pArcBuf + 2 * s) s * Assn.block (pArcBuf + 3 * s) s =
      Assn.block pArcBuf (4 * s) := by
    rw [lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
      lhRunSph_block_add_eq (by wr_omega)]
    congr 1; wr_omega
  rw [← hall]; dsimp only; gcongr

private lemma lhRunSph_free_split_arcs (pArcBuf L : ℕ) :
    let s := 2 * L + 1
    Assn.free pArcBuf (4 * s) =
      Assn.free pArcBuf (L + 1) * Assn.free (pArcBuf + L + 1) L *
      Assn.free (pArcBuf + s) (L + 1) * Assn.free (pArcBuf + s + L + 1) L *
      Assn.free (pArcBuf + 2 * s) (L + 1) * Assn.free (pArcBuf + 2 * s + L + 1) L *
      Assn.free (pArcBuf + 3 * s) (L + 1) * Assn.free (pArcBuf + 3 * s + L + 1) L := by
  intro s
  have hslot : ∀ base : ℕ, Assn.free base s = Assn.free base (L + 1) * Assn.free (base + L + 1) L := by
    intro base
    calc Assn.free base s = Assn.free base ((L + 1) + L) := by congr 1; dsimp only [s]; wr_omega
      _ = Assn.free base (L + 1) * Assn.free (base + (L + 1)) L := lhRunSph_free_peel base (L + 1) L
      _ = _ := by rw [Nat.add_assoc]
  calc Assn.free pArcBuf (4 * s)
      = Assn.free pArcBuf (s + (s + (s + s))) := by congr 1; wr_omega
    _ = Assn.free pArcBuf s * Assn.free (pArcBuf + s) s *
        Assn.free (pArcBuf + 2 * s) s * Assn.free (pArcBuf + 3 * s) s := by
          rw [lhRunSph_free_peel pArcBuf s, lhRunSph_free_peel (pArcBuf + s) s,
            show pArcBuf + s + s = pArcBuf + 2 * s by wr_omega,
            lhRunSph_free_peel (pArcBuf + 2 * s) s,
            show pArcBuf + 2 * s + s = pArcBuf + 3 * s by wr_omega]
          ac_rfl
    _ = _ := by rw [hslot pArcBuf, hslot (pArcBuf + s), hslot (pArcBuf + 2 * s),
        hslot (pArcBuf + 3 * s)]; ac_rfl

set_option maxHeartbeats 800000 in
/-- Verification of `lhRunSphFourArcs`. -/
public theorem lhRunSphFourArcs_meets {w : ℕ} {p : Program} {fn arc6P : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphFourArcs arc6P))
    (hArc : Meets w p arc6P ((lhRunCycleArc6Spec w).withCost fun x _ =>
      lhRunCycleArc6Cost x.C.verts.length)) :
    Meets w p fn ((lhRunSphFourArcsSpec w).withCost fun x _ =>
      lhRunSphFourArcsCost x.C.verts.length) := by
  sep_enter x with hVal
  rcases x with ⟨C, conts⟩
  obtain ⟨hEL, hPos, hC8, hCMem, hCLt, hpCV, hpCE, hpCont, hpAv, hpArcBuf, hpLens, hw2L⟩ := hVal
  change conts.length = 8 at hC8
  dsimp only [lhRunSphFourArcsCost] at *
  wr_set L := C.verts.length
  wr_set s := 2 * L + 1
  sep_apply lhRunSph_free_split_arcs pArcBuf L
  sep_apply (show Assn.free pAv 6 = Assn.list pAv [0, 0, 0, 0, 0, 0] by rfl)
  sep_apply (show Assn.free pLens 4 = Assn.list pLens [0, 0, 0, 0] by rfl)
  iterate 9 sep_step
  have hg : ∀ j (hj : j < 8), conts[j]'(by wr_omega) = conts.getD j 0 := fun j hj =>
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  simp only [hg 0 (by wr_omega), hg 1 (by wr_omega), hg 2 (by wr_omega), hg 3 (by wr_omega),
    hg 4 (by wr_omega), hg 5 (by wr_omega), hg 6 (by wr_omega), hg 7 (by wr_omega)] at *
  subst_vars
  wr_set xAa := conts.getD 0 0; wr_set xAb := conts.getD 1 0
  wr_set xBa := conts.getD 2 0; wr_set xBb := conts.getD 3 0
  wr_set yAa := conts.getD 4 0; wr_set yAb := conts.getD 5 0
  wr_set yBa := conts.getD 6 0; wr_set yBb := conts.getD 7 0
  have hxAaM : xAa ∈ C.verts := hCMem 0 (by wr_omega)
  have hxAbM : xAb ∈ C.verts := hCMem 1 (by wr_omega)
  have hxBaM : xBa ∈ C.verts := hCMem 2 (by wr_omega)
  have hxBbM : xBb ∈ C.verts := hCMem 3 (by wr_omega)
  have hyAaM : yAa ∈ C.verts := hCMem 4 (by wr_omega)
  have hyAbM : yAb ∈ C.verts := hCMem 5 (by wr_omega)
  have hyBaM : yBa ∈ C.verts := hCMem 6 (by wr_omega)
  have hyBbM : yBb ∈ C.verts := hCMem 7 (by wr_omega)
  -- Arc 0
  iterate 6 sep_step
  sep_apply (show Assn.list pAv _ = Assn.list pAv [xAa, xBb, yAa, yAb, yBa, yBb] by rfl)
  sep_step from (⟨C, xAb, xBa, [xAa, xBb, yAa, yAb, yBa, yBb]⟩ : LhRunCycleArc6Input)
  sep_step
  -- Arc 1
  iterate 3 sep_step
  sep_apply (show Assn.list pAv _ = Assn.list pAv [xAa, xAb, xBa, yAa, yBa, yBb] by rfl)
  sep_step from (⟨C, xBb, yAb, [xAa, xAb, xBa, yAa, yBa, yBb]⟩ : LhRunCycleArc6Input)
  sep_step
  -- Arc 2
  iterate 3 sep_step
  sep_apply (show Assn.list pAv _ = Assn.list pAv [xAa, xAb, xBa, xBb, yAb, yBa] by rfl)
  sep_step from (⟨C, yAa, yBb, [xAa, xAb, xBa, xBb, yAb, yBa]⟩ : LhRunCycleArc6Input)
  sep_step
  -- Arc 3
  iterate 6 sep_step
  sep_apply (show Assn.list pAv _ = Assn.list pAv [xAb, xBa, xBb, yAa, yAb, yBb] by rfl)
  sep_step from (⟨C, yBa, xAa, [xAb, xBa, xBb, yAa, yAb, yBb]⟩ : LhRunCycleArc6Input)
  sep_step
  sep_apply (Assn.list_le_block rfl :
    Assn.list pAv [xAb, xBa, xBb, yAa, yAb, yBb] ≤ Assn.block pAv 6)
  wr_set ar := lhRunSphFourArcsOut C conts
  let a0 := lcCycleArcAvoiding C xAb xBa [xAa, xBb, yAa, yAb, yBa, yBb]
  let a1 := lcCycleArcAvoiding C xBb yAb [xAa, xAb, xBa, yAa, yBa, yBb]
  let a2 := lcCycleArcAvoiding C yAa yBb [xAa, xAb, xBa, xBb, yAb, yBa]
  let a3 := lcCycleArcAvoiding C yBa xAa [xAb, xBa, xBb, yAa, yAb, yBb]
  sep_apply (show Assn.list pLens _ = Assn.list pLens
      [ar.1.edges.length, ar.2.1.edges.length, ar.2.2.1.edges.length, ar.2.2.2.edges.length] by
    rw [hl0, hl1, hl2, hl3]; rfl)
  sep_apply (show Assn.list pArcBuf a0.verts *
      Assn.block (pArcBuf + a0.verts.length) (L + 1 - a0.verts.length) *
      Assn.list (pArcBuf + L + 1) a0.edges *
      Assn.block (pArcBuf + L + 1 + a0.edges.length) (L - a0.edges.length) =
      lhRunSphArcSlotAssn pArcBuf L ar.1 from rfl)
  sep_apply (show Assn.list (pArcBuf + s) a1.verts *
      Assn.block (pArcBuf + s + a1.verts.length) (L + 1 - a1.verts.length) *
      Assn.list (pArcBuf + s + L + 1) a1.edges *
      Assn.block (pArcBuf + s + L + 1 + a1.edges.length) (L - a1.edges.length) =
      lhRunSphArcSlotAssn (pArcBuf + s) L ar.2.1 from rfl)
  sep_apply (show Assn.list (pArcBuf + 2 * s) a2.verts *
      Assn.block (pArcBuf + 2 * s + a2.verts.length) (L + 1 - a2.verts.length) *
      Assn.list (pArcBuf + 2 * s + L + 1) a2.edges *
      Assn.block (pArcBuf + 2 * s + L + 1 + a2.edges.length) (L - a2.edges.length) =
      lhRunSphArcSlotAssn (pArcBuf + 2 * s) L ar.2.2.1 from rfl)
  sep_apply (show Assn.list (pArcBuf + 3 * s) a3.verts *
      Assn.block (pArcBuf + 3 * s + a3.verts.length) (L + 1 - a3.verts.length) *
      Assn.list (pArcBuf + 3 * s + L + 1) a3.edges *
      Assn.block (pArcBuf + 3 * s + L + 1 + a3.edges.length) (L - a3.edges.length) =
      lhRunSphArcSlotAssn (pArcBuf + 3 * s) L ar.2.2.2 from rfl)
  sep_apply (show lhRunSphArcSlotAssn pArcBuf L ar.1 *
      lhRunSphArcSlotAssn (pArcBuf + s) L ar.2.1 *
      lhRunSphArcSlotAssn (pArcBuf + 2 * s) L ar.2.2.1 *
      lhRunSphArcSlotAssn (pArcBuf + 3 * s) L ar.2.2.2 =
      lhRunSphFourArcsAssn pArcBuf L ar from rfl)
  -- expose arc length facts for the unfolded output tuple
  have ha0e : (lhRunSphFourArcsOut C conts).1.edges.length + 1 =
      (lhRunSphFourArcsOut C conts).1.verts.length := by assumption
  have ha0l : (lhRunSphFourArcsOut C conts).1.edges.length ≤ C.verts.length := by assumption
  have ha1e : (lhRunSphFourArcsOut C conts).2.1.edges.length + 1 =
      (lhRunSphFourArcsOut C conts).2.1.verts.length := by assumption
  have ha1l : (lhRunSphFourArcsOut C conts).2.1.edges.length ≤ C.verts.length := by assumption
  have ha2e : (lhRunSphFourArcsOut C conts).2.2.1.edges.length + 1 =
      (lhRunSphFourArcsOut C conts).2.2.1.verts.length := by assumption
  have ha2l : (lhRunSphFourArcsOut C conts).2.2.1.edges.length ≤ C.verts.length := by assumption
  have ha3e : (lhRunSphFourArcsOut C conts).2.2.2.edges.length + 1 =
      (lhRunSphFourArcsOut C conts).2.2.2.verts.length := by assumption
  have ha3l : (lhRunSphFourArcsOut C conts).2.2.2.edges.length ≤ C.verts.length := by assumption
  sep_step
  dsimp only [lhRunCycleArc6Cost] at *; wr_omega

end MinorDecomp
