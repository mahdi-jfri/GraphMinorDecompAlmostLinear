module

public import MinorDecomp.Nest.L108CylRays
public import MinorDecomp.Nest.L108OutParts
public import MinorDecomp.Nest.Lemma108Prog
public import WordRAM.Std.Array
public import WordRAM.Module
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.PackAtom
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Output assembly for Lemma 10.8 (`l108Out`)

Word-RAM implementation and proof of the output assembly step of `splitEntry`:
given the parent state `encodeBankedCylinder I.cyl`, the Lemma 10.7 planar input `I107.enc`,
the drawing `d.words`, the assignment `encParts [Z₂l, sideWords n side]`, and the Lemma 10.7
children `bc.childrenWords`, writes the two child states (`l108State.rep` for
`dr.childCyl bc (toOp 0)` and `dr.childCyl bc (toOp 1)`) and the pasting glue (`l108GlueRep` for
`dr.pic.Z ∪ Z₂`, `bc.emb (toOp 0)`, `bc.emb (toOp 1)`, `bc.twoHoleDisk (dr.hole_ports bc)`) in
`splitEntrySpec`'s exact 6-word header + contiguous payload layout, in linear time and memory.

* `l108OutPlanarInput`: constructs the `Lemma107PlanarInput` corresponding to a `SplitInput.Drawn`.
* `l108OutKmap` / `l108OutKmap_meets`: builds the `x`-word child radial index arrays `dr.kmap opL`
  and `dr.kmap opR` from the gap arrays in `I107.enc`.
* `l108Out` / `l108OutSpec` / `l108Out_meets`: full output builder writing the 6-word header,
  the two child states (via `l108CylRaysW`), and the 6-part glue (via `l108OutGlue`).
* `l108OutMod` / `l108OutMod_meets`: self-contained `WordRAM.Module String` packaging all
  procedures.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram
open SplitInput (opL opR)
open SplitInput.Drawn (toOp)

@[expose] public section

/-! ## Bridging `SplitInput.Drawn` to `Lemma107PlanarInput` -/

/-- The `Lemma107PlanarInput` corresponding to a `SplitInput.Drawn`. -/
noncomputable def l108OutPlanarInput {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}
    (dr : I.Drawn D) : Lemma107PlanarInput where
  p := p
  n := x
  S := I.S
  R := I.cyl.R
  T := I.cyl.T
  hR := I.cyl.hR
  arcChoice := I.cyl.arcChoice
  s := I.t
  C := I.cyl.C
  hN := I.cyl.hN
  K := I.t
  P := I.rotRay dr.pc.shift
  c := I.cropC.1
  r := max (D p) p * x
  blk := dr.pc.blk
  L := dr.pc.bandL
  Gd := dr.pc.guardPaths
  gpairs := dr.pc.guardPairs
  nG := dr.pc.nG
  gap := dr.pc.gap

/-! ## Building the child radial index arrays `dr.kmap opL` and `dr.kmap opR` -/

/-- Build `List.ofFn (fun idx : Fin x => (dr.kmap opL idx).1)` at `f0P` and the `opR` array at
`f1P` from the gap parts `5` and `6` of `(l108OutPlanarInput dr).enc` at `in107P`. -/
wram_def l108OutKmap (matchP : ℕ) (in107P, t, x, shift, f0P, f1P) {
  g0S := mem[in107P + 6]
  g1S := mem[in107P + 7]
  g1E := mem[in107P + 8]
  nG0 := g1S - g0S
  nG1 := g1E - g1S
  h := x / 2
  half := t / 2
  z1 := matchP(in107P + g0S, nG0, half - x - shift, h, f0P)
  z2 := matchP(in107P + g0S, nG0, half - shift, h, f0P + h)
  z3 := matchP(in107P + g1S, nG1, t - shift, h, f1P)
  z4 := matchP(in107P + g1S, nG1, t - x - shift, h, f1P + h)
  return 0
}

/-- Logical index for `l108OutKmap`. -/
structure L108OutKmapIdx (D : ℕ → ℕ) where
  p : ℕ
  B : ℕ
  x : ℕ
  M : ℕ
  I : SplitInput p B x M
  dr : I.Drawn D

/-- Specification of `l108OutKmap`. -/
noncomputable def l108OutKmapSpec (w : ℕ) (D : ℕ → ℕ) : Spec (L108OutKmapIdx D) where
  pre := fun idx args => ⨆ (in107P : ℕ) (f0P : ℕ) (f1P : ℕ),
    let I107 := l108OutPlanarInput idx.dr
    ⌜args = [in107P, idx.I.t, idx.x, idx.dr.pc.shift, f0P, f1P] ∧ 1 < 2 ^ w ∧
      idx.I.t < 2 ^ w ∧
      in107P + I107.enc.length < 2 ^ w ∧ f0P + idx.x < 2 ^ w ∧ f1P + idx.x < 2 ^ w⌝ *
    Assn.list in107P I107.enc * Assn.free f0P idx.x * Assn.free f1P idx.x
  post := fun idx args v => ⨆ (in107P : ℕ) (f0P : ℕ) (f1P : ℕ),
    let I107 := l108OutPlanarInput idx.dr
    ⌜args = [in107P, idx.I.t, idx.x, idx.dr.pc.shift, f0P, f1P] ∧ v = 0⌝ *
    Assn.list in107P I107.enc *
    Assn.list f0P (List.ofFn (fun i : Fin idx.x => (idx.dr.kmap opL i).1)) *
    Assn.list f1P (List.ofFn (fun i : Fin idx.x => (idx.dr.kmap opR i).1))

/-- `l108OutKmap` meets `l108OutKmapSpec` in time `130 * (nG opL + nG opR) + 220`. -/
theorem l108OutKmap_meets {w : ℕ} {D : ℕ → ℕ} {p : Program} {f matchP : ℕ}
    (hp : p.procs[f]? = some (l108OutKmap matchP))
    (hmatch : Meets w p matchP ((l108OutMatchRangeSpec w).withCost fun I _ =>
      65 * I.G.length + 30)) :
    Meets w p f ((l108OutKmapSpec w D).withCost fun idx _ =>
      130 * (idx.dr.pc.nG opL + idx.dr.pc.nG opR) + 220) := by
  sep_enter idx with hw htW hin107 hf0 hf1
  let I107 := l108OutPlanarInput idx.dr
  let G0 : List ℕ := List.ofFn (fun k : Fin (idx.dr.pc.nG opL) => (idx.dr.pc.gap opL k).1)
  let G1 : List ℕ := List.ofFn (fun k : Fin (idx.dr.pc.nG opR) => (idx.dr.pc.gap opR k).1)
  have hlen7 : I107.parts.length = 7 := l108Out_i107Parts_length I107
  have hp5 : I107.parts.getD 5 [] = G0 := by rw [l108Out_i107Parts_eq]; rfl
  have hp6 : I107.parts.getD 6 [] = G1 := by rw [l108Out_i107Parts_eq]; rfl
  have hG0len : G0.length = idx.dr.pc.nG opL := List.length_ofFn
  have hG1len : G1.length = idx.dr.pc.nG opR := List.length_ofFn
  have hEncLen : I107.enc.length = 9 + I107.parts.flatten.length := by
    change (encParts I107.parts).length = _
    rw [encParts_length, hlen7, List.length_flatten]
  have hEncLen2 : (l108OutPlanarInput idx.dr).enc.length = 9 + I107.parts.flatten.length := hEncLen
  have hEncLen3 : (encParts I107.parts).length = 9 + I107.parts.flatten.length := hEncLen
  have hs5 : (l108OutPlanarInput idx.dr).enc[6]'(by wr_omega) = partStart I107.parts 5 := by
    change (encParts I107.parts)[6]'(by wr_omega) = _
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I107.parts (by wr_omega)
  have hs6 : (l108OutPlanarInput idx.dr).enc[7]'(by wr_omega) = partStart I107.parts 6 := by
    change (encParts I107.parts)[7]'(by wr_omega) = _
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I107.parts (by wr_omega)
  have hs7 : (l108OutPlanarInput idx.dr).enc[8]'(by wr_omega) = partStart I107.parts 7 := by
    change (encParts I107.parts)[8]'(by wr_omega) = _
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I107.parts (by wr_omega)
  have hsucc5 : partStart I107.parts 6 = partStart I107.parts 5 + idx.dr.pc.nG opL := by
    rw [partStart_succ I107.parts (by wr_omega), hp5, hG0len]
  have hsucc6 : partStart I107.parts 7 = partStart I107.parts 6 + idx.dr.pc.nG opR := by
    rw [partStart_succ I107.parts (by wr_omega), hp6, hG1len]
  have hle7 : partStart I107.parts 7 ≤ I107.enc.length := by
    change partStart I107.parts 7 ≤ (encParts I107.parts).length
    rw [← hlen7]; exact (partStart_length I107.parts).le
  have hx128 : 128 ≤ idx.x := idx.I.x_ge
  have hxEven : 2 ∣ idx.x := idx.I.hx_even
  have hxHalf : idx.x = idx.x / 2 + idx.x / 2 := by wr_omega
  have htGe : 128 * idx.x ≤ idx.I.t := idx.I.t_ge
  have hsh : idx.dr.pc.shift + idx.x ≤ idx.I.t / 2 := l108Out_shift_le_half_sub_x (dr := idx.dr)
  -- Check `I.t - shift + x / 2 ≤ I.t` from the last red gap of `opR`
  have hR1End : idx.I.t - idx.dr.pc.shift + idx.x / 2 ≤ idx.I.t := by
    have hpos : 0 < idx.x / 2 := by wr_omega
    let last : Fin (idx.x / 2) := ⟨idx.x / 2 - 1, by wr_omega⟩
    have hv := l108Out_cRed_gap_val1 (dr := idx.dr) last
    have hlt := (idx.dr.pc.gap opR (idx.dr.cRed opR last)).2
    have hlast : last.1 = idx.x / 2 - 1 := rfl
    wr_omega
  -- Build the 4 `L108OutMatchIdx` targets
  let m0R : L108OutMatchIdx :=
    ⟨G0, idx.I.t / 2 - idx.x - idx.dr.pc.shift, idx.x / 2,
      fun i => ⟨(idx.dr.cRed opL i).1, by rw [hG0len]; exact (idx.dr.cRed opL i).2⟩⟩
  let m0B : L108OutMatchIdx :=
    ⟨G0, idx.I.t / 2 - idx.dr.pc.shift, idx.x / 2,
      fun j => ⟨(idx.dr.cBlue opL j).1, by rw [hG0len]; exact (idx.dr.cBlue opL j).2⟩⟩
  let m1R : L108OutMatchIdx :=
    ⟨G1, idx.I.t - idx.dr.pc.shift, idx.x / 2,
      fun i => ⟨(idx.dr.cRed opR i).1, by rw [hG1len]; exact (idx.dr.cRed opR i).2⟩⟩
  let m1B : L108OutMatchIdx :=
    ⟨G1, idx.I.t - idx.x - idx.dr.pc.shift, idx.x / 2,
      fun j => ⟨(idx.dr.cBlue opR j).1, by rw [hG1len]; exact (idx.dr.cBlue opR j).2⟩⟩
  have hG0inj : ∀ k₁ k₂ : Fin G0.length, G0[k₁.1]'k₁.2 = G0[k₂.1]'k₂.2 → k₁ = k₂ := by
    intro k₁ k₂ heq
    have h1 : k₁.1 < idx.dr.pc.nG opL := hG0len ▸ k₁.2
    have h2 : k₂.1 < idx.dr.pc.nG opL := hG0len ▸ k₂.2
    simp only [G0, List.getElem_ofFn] at heq
    have := l108Out_gap_unique (dr := idx.dr) opL (k₁ := ⟨k₁.1, h1⟩) (k₂ := ⟨k₂.1, h2⟩) heq
    exact Fin.ext (Fin.mk.inj_iff.mp this)
  have hG1inj : ∀ k₁ k₂ : Fin G1.length, G1[k₁.1]'k₁.2 = G1[k₂.1]'k₂.2 → k₁ = k₂ := by
    intro k₁ k₂ heq
    have h1 : k₁.1 < idx.dr.pc.nG opR := hG1len ▸ k₁.2
    have h2 : k₂.1 < idx.dr.pc.nG opR := hG1len ▸ k₂.2
    simp only [G1, List.getElem_ofFn] at heq
    have := l108Out_gap_unique (dr := idx.dr) opR (k₁ := ⟨k₁.1, h1⟩) (k₂ := ⟨k₂.1, h2⟩) heq
    exact Fin.ext (Fin.mk.inj_iff.mp this)
  have hm0R_hit : ∀ j : Fin m0R.cnt, m0R.G[(m0R.tgt j).1]'(m0R.tgt j).2 = m0R.lo + j.1 := by
    intro j; simp only [m0R, G0, List.getElem_ofFn]; exact l108Out_cRed_gap_val0 (dr := idx.dr) j
  have hm0B_hit : ∀ j : Fin m0B.cnt, m0B.G[(m0B.tgt j).1]'(m0B.tgt j).2 = m0B.lo + j.1 := by
    intro j; simp only [m0B, G0, List.getElem_ofFn]; exact l108Out_cBlue_gap_val0 (dr := idx.dr) j
  have hm1R_hit : ∀ j : Fin m1R.cnt, m1R.G[(m1R.tgt j).1]'(m1R.tgt j).2 = m1R.lo + j.1 := by
    intro j; simp only [m1R, G1, List.getElem_ofFn]; exact l108Out_cRed_gap_val1 (dr := idx.dr) j
  have hm1B_hit : ∀ j : Fin m1B.cnt, m1B.G[(m1B.tgt j).1]'(m1B.tgt j).2 = m1B.lo + j.1 := by
    intro j; simp only [m1B, G1, List.getElem_ofFn]; exact l108Out_cBlue_gap_val1 (dr := idx.dr) j
  have hm0R_G : m0R.G.length = idx.dr.pc.nG opL := hG0len
  have hm0B_G : m0B.G.length = idx.dr.pc.nG opL := hG0len
  have hm1R_G : m1R.G.length = idx.dr.pc.nG opR := hG1len
  have hm1B_G : m1B.G.length = idx.dr.pc.nG opR := hG1len
  have hm0R_c : m0R.cnt = idx.x / 2 := rfl
  have hm0B_c : m0B.cnt = idx.x / 2 := rfl
  have hm1R_c : m1R.cnt = idx.x / 2 := rfl
  have hm1B_c : m1B.cnt = idx.x / 2 := rfl
  have hm0R_lo : m0R.lo = idx.I.t / 2 - idx.x - idx.dr.pc.shift := rfl
  have hm0B_lo : m0B.lo = idx.I.t / 2 - idx.dr.pc.shift := rfl
  have hm1R_lo : m1R.lo = idx.I.t - idx.dr.pc.shift := rfl
  have hm1B_lo : m1B.lo = idx.I.t - idx.x - idx.dr.pc.shift := rfl
  have hm0R_w : m0R.lo + m0R.cnt < 2 ^ w := by wr_omega
  have hm0B_w : m0B.lo + m0B.cnt < 2 ^ w := by wr_omega
  have hm1R_w : m1R.lo + m1R.cnt < 2 ^ w := by wr_omega
  have hm1B_w : m1B.lo + m1B.cnt < 2 ^ w := by wr_omega
  -- Split `f0P` and `f1P` free buffers in half
  sep_apply (show Assn.free f0P idx.x =
      Assn.free f0P (idx.x / 2) * Assn.free (f0P + idx.x / 2) (idx.x / 2) by
    conv_lhs => rw [hxHalf, Assn.free_add'])
  sep_apply (show Assn.free f1P idx.x =
      Assn.free f1P (idx.x / 2) * Assn.free (f1P + idx.x / 2) (idx.x / 2) by
    conv_lhs => rw [hxHalf, Assn.free_add'])
  -- Read `g0S, g1S, g1E, nG0, nG1, h, half`
  sep_step; obtain rfl : g0S = partStart I107.parts 5 := by rw [hg0S, hs5]
  sep_step; obtain rfl : g1S = partStart I107.parts 6 := by rw [hg1S, hs6]
  sep_step; obtain rfl : g1E = partStart I107.parts 7 := by rw [hg1E, hs7]
  sep_step; obtain rfl : nG0 = idx.dr.pc.nG opL := by rw [hnG0, hsucc5]; wr_omega
  sep_step; obtain rfl : nG1 = idx.dr.pc.nG opR := by rw [hnG1, hsucc6]; wr_omega
  sep_step; subst hh
  sep_step; subst hhalf
  -- Opening 0 (`opL`): expose part 5 of `I107.enc`
  sep_apply (l108Out_assn_split_part in107P I107.parts (i := 5) (by wr_omega))
  sep_apply (show Assn.list (in107P + partStart I107.parts 5) (I107.parts.getD 5 []) =
      Assn.list (in107P + partStart I107.parts 5) G0 by rw [hp5])
  sep_step from m0R
  sep_step from m0B
  sep_apply (show Assn.list (in107P + partStart I107.parts 5) G0 =
      Assn.list (in107P + partStart I107.parts 5) (I107.parts.getD 5 []) by rw [hp5])
  sep_apply (l108Out_assn_split_part in107P I107.parts (i := 5) (by wr_omega)).symm
  -- Opening 1 (`opR`): expose part 6 of `I107.enc`
  sep_apply (l108Out_assn_split_part in107P I107.parts (i := 6) (by wr_omega))
  sep_apply (show Assn.list (in107P + partStart I107.parts 6) (I107.parts.getD 6 []) =
      Assn.list (in107P + partStart I107.parts 6) G1 by rw [hp6])
  sep_step from m1R
  sep_step from m1B
  sep_apply (show Assn.list (in107P + partStart I107.parts 6) G1 =
      Assn.list (in107P + partStart I107.parts 6) (I107.parts.getD 6 []) by rw [hp6])
  sep_apply (l108Out_assn_split_part in107P I107.parts (i := 6) (by wr_omega)).symm
  -- Join `f0P` and `f1P` halves into full `dr.kmap` word arrays
  sep_apply (show Assn.list f0P (List.ofFn (fun j : Fin m0R.cnt => (m0R.tgt j).1)) *
      Assn.list (f0P + idx.x / 2) (List.ofFn (fun j : Fin m0B.cnt => (m0B.tgt j).1)) =
      Assn.list f0P (List.ofFn (fun i : Fin idx.x => (idx.dr.kmap opL i).1)) by
    rw [l108Out_kmapWords_split (dr := idx.dr) opL, Assn.list_append]
    conv_rhs => rw [List.length_ofFn])
  sep_apply (show Assn.list f1P (List.ofFn (fun j : Fin m1R.cnt => (m1R.tgt j).1)) *
      Assn.list (f1P + idx.x / 2) (List.ofFn (fun j : Fin m1B.cnt => (m1B.tgt j).1)) =
      Assn.list f1P (List.ofFn (fun i : Fin idx.x => (idx.dr.kmap opR i).1)) by
    rw [l108Out_kmapWords_split (dr := idx.dr) opR, Assn.list_append]
    conv_rhs => rw [List.length_ofFn])
  sep_step

/-! ## Top-level output builder `l108Out` -/

/-- Memory bound for `l108Out`: total free words required at `hp` (excluding caller's `rem`). -/
def l108OutMem (stLen drLen bcLen : ℕ) : ℕ :=
  2 * drLen + 4 * stLen + 2 * bcLen + 27

/-- Time bound for `l108Out`: linear in the sum of input encoding lengths. -/
def l108OutCost (stLen in107Len drLen asgLen bcLen : ℕ) : ℕ :=
  500 * (stLen + in107Len + drLen + asgLen + bcLen + 6)

/-- Write the two child states (`l108State.rep`) and the 6-part pasting glue (`l108GlueRep`)
starting at `hp + 6` with a 6-word header `(st1Ptr, st1Len, st2Ptr, st2Len, gluePtr, glueLen)`
at `hp .. hp + 5`, returning the end of used memory `v`. -/
wram_def l108Out (kmapP raysWP glueP : ℕ) (stP, in107P, drP, asgP, bcP, t, x, shift, hp) {
  mS := mem[drP + 1]
  mE := mem[drP + 2]
  n := mE - mS
  sS := mem[stP + 3]
  sE := mem[stP + 4]
  sitesL := sE - sS
  bcLen := mem[bcP + 11]
  outB := n + 2 * sitesL + 2 * bcLen + 21
  scr := hp + 6 + outB
  f0P := scr
  f1P := scr + x
  mskP := f1P + x
  zk := kmapP(in107P, t, x, shift, f0P, f1P)
  c0S := mem[bcP + 7]
  c1S := mem[bcP + 8]
  st1P := hp + 6
  st1L := raysWP(bcP + c0S, f0P, x, st1P)
  st2P := st1P + st1L
  st2L := raysWP(bcP + c1S, f1P, x, st2P)
  glP := st2P + st2L
  glL := glueP(stP, drP, asgP, bcP, mskP, glP)
  mem[hp] := st1P
  mem[hp + 1] := st1L
  mem[hp + 2] := st2P
  mem[hp + 3] := st2L
  mem[hp + 4] := glP
  mem[hp + 5] := glL
  return mskP + n
}

/-- Logical index for `l108Out`. -/
structure L108OutIdx (D : ℕ → ℕ) where
  p : ℕ
  B : ℕ
  x : ℕ
  M : ℕ
  I : SplitInput p B x M
  dr : I.Drawn D
  d : (l108OutPlanarInput dr).Drawing D
  hZeq : dr.pic.Z = d.Z
  Z₂ : Finset ℕ
  Z₂l : List ℕ
  hZ₂ : Z₂l.toFinset = Z₂
  hZ₂lt : ∀ z ∈ Z₂l, z < I.S.graph.n
  side : ℕ → Option (Fin BandKind.planar.openings)
  bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side
  rem : ℕ

/-- Specification of `l108Out` in `splitEntrySpec`'s exact output layout:
6-word header at `hp .. hp + 5`, contiguous `st1Enc`, `st2Enc`, `glueEnc` at `hp + 6`,
scratch folded into `Assn.block (gluePtr + glueEnc.length) (v - (gluePtr + glueEnc.length))`,
and remaining free memory `Assn.free v idx.rem`. -/
noncomputable def l108OutSpec (w : ℕ) (D : ℕ → ℕ) : Spec (L108OutIdx D) where
  pre := fun idx args => ⨆ (stP : ℕ) (in107P : ℕ) (drP : ℕ) (asgP : ℕ) (bcP : ℕ) (hp : ℕ),
    let stEnc := encodeBankedCylinder idx.I.cyl
    let I107 := l108OutPlanarInput idx.dr
    let asgEnc := encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]
    let memNeed := l108OutMem stEnc.length idx.d.words.length idx.bc.childrenWords.length
    ⌜args = [stP, in107P, drP, asgP, bcP, idx.I.t, idx.x, idx.dr.pc.shift, hp] ∧ 1 < 2 ^ w ∧
      stP + stEnc.length < 2 ^ w ∧
      in107P + I107.enc.length < 2 ^ w ∧
      drP + idx.d.words.length < 2 ^ w ∧
      asgP + asgEnc.length < 2 ^ w ∧
      bcP + idx.bc.childrenWords.length < 2 ^ w ∧
      hp + memNeed + idx.rem < 2 ^ w⌝ *
    Assn.list stP stEnc *
    Assn.list in107P I107.enc *
    Assn.list drP idx.d.words *
    Assn.list asgP asgEnc *
    Assn.list bcP idx.bc.childrenWords *
    Assn.free hp (memNeed + idx.rem)
  post := fun idx args v =>
    ⨆ (stP : ℕ) (in107P : ℕ) (drP : ℕ) (asgP : ℕ) (bcP : ℕ) (hp : ℕ)
      (st1Enc : List ℕ) (st2Enc : List ℕ) (glueEnc : List ℕ),
    let stEnc := encodeBankedCylinder idx.I.cyl
    let I107 := l108OutPlanarInput idx.dr
    let asgEnc := encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]
    let memNeed := l108OutMem stEnc.length idx.d.words.length idx.bc.childrenWords.length
    let st1Ptr := hp + 6
    let st2Ptr := st1Ptr + st1Enc.length
    let gluePtr := st2Ptr + st2Enc.length
    ⌜args = [stP, in107P, drP, asgP, bcP, idx.I.t, idx.x, idx.dr.pc.shift, hp] ∧
      gluePtr + glueEnc.length ≤ v ∧
      v ≤ hp + memNeed ∧
      l108State.rep idx.p idx.B idx.x (idx.bc.S' (toOp 0)) (idx.dr.childCyl idx.bc (toOp 0)) st1Enc ∧
      l108State.rep idx.p idx.B idx.x (idx.bc.S' (toOp 1)) (idx.dr.childCyl idx.bc (toOp 1)) st2Enc ∧
      l108GlueRep idx.I.S (idx.bc.S' (toOp 0)) (idx.bc.S' (toOp 1)) (idx.dr.pic.Z ∪ idx.Z₂)
        (idx.bc.emb (toOp 0)) (idx.bc.emb (toOp 1))
        (idx.bc.twoHoleDisk (idx.dr.hole_ports idx.bc)) glueEnc⌝ *
    Assn.list stP stEnc *
    Assn.list in107P I107.enc *
    Assn.list drP idx.d.words *
    Assn.list asgP asgEnc *
    Assn.list bcP idx.bc.childrenWords *
    (hp ↦ st1Ptr) * (hp + 1 ↦ st1Enc.length) *
    (hp + 2 ↦ st2Ptr) * (hp + 3 ↦ st2Enc.length) *
    (hp + 4 ↦ gluePtr) * (hp + 5 ↦ glueEnc.length) *
    Assn.list st1Ptr st1Enc *
    Assn.list st2Ptr st2Enc *
    Assn.list gluePtr glueEnc *
    Assn.block (gluePtr + glueEnc.length) (v - (gluePtr + glueEnc.length)) *
    Assn.free v idx.rem

/-- Fold padding and the 3 scratch arrays (`f0`, `f1`, `msk`) into a single `Assn.block`. -/
private theorem l108Out_fold_scratch {a pad x n : ℕ} {f0 f1 msk : List ℕ}
    (hf0 : f0.length = x) (hf1 : f1.length = x) (hmsk : msk.length = n) :
    Assn.free a pad * Assn.list (a + pad) f0 * Assn.list (a + pad + x) f1 *
        Assn.list (a + pad + x + x) msk ≤
      Assn.block a (pad + x + x + n) := by
  calc Assn.free a pad * Assn.list (a + pad) f0 * Assn.list (a + pad + x) f1 *
        Assn.list (a + pad + x + x) msk
      ≤ Assn.block a pad * Assn.block (a + pad) x * Assn.block (a + pad + x) x *
          Assn.block (a + pad + x + x) n := by
        apply Assn.mul_le_mul_of_le
        · apply Assn.mul_le_mul_of_le
          · apply Assn.mul_le_mul_of_le (Assn.free_le_block _ _) (Assn.list_le_block hf0)
          · exact Assn.list_le_block hf1
        · exact Assn.list_le_block hmsk
    _ = Assn.block a (pad + x + x + n) := by
        rw [Assn.block_add, Assn.block_add, Assn.block_add]
        simp only [Nat.add_assoc]

private theorem se_heap_eq {w : ℕ} {p : Program} {names : List String}
    {l : List ℕ} {c : ℤ} {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hh : Hs.prod = Hs'.prod) (hse : SE w p names l c Hs' s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at hse ⊢; rwa [hh]

private theorem perm_tail_hdr {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Assn} :
    a0 * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * (a8 * (a9 * (a10 * (a11 * (a12 * (a13 * a14))))))))))))) =
    a5 * ((a9 * a0 * a10 * a11 * a12) * (a1 * a2 * a14) * (a6 * a3 * a4 * a13) * a7 * a8) := by
  simp only [mul_left_comm, mul_comm]

private theorem perm_pre_tail {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Assn} :
    a0 * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * (a8 * (a9 * (a10 * (a11 * (a12 * (a13 * a14))))))))))))) =
    a11 * (a13 * (a14 * (a4 * (a5 * (a0 * a12 * a1 * a2 * a3 * a6 * a7 * a8 * a9 * a10))))) := by
  simp only [mul_left_comm, mul_comm]

private theorem perm_l108Out_post {H S B F blk r0 r1 : Assn}
    (hfold : F ≤ blk) :
    H * (S * B * F * r0 * r1) ≤ (S * H * B * blk * r0) * r1 := by
  calc H * (S * B * F * r0 * r1)
      = (S * H * B) * F * (r0 * r1) := by ac_rfl
    _ ≤ (S * H * B) * blk * (r0 * r1) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hfold) le_rfl
    _ = (S * H * B * blk * r0) * r1 := by ac_rfl

private theorem assoc_l108Out_post {s0 s1 s2 s3 s4 h0 h1 h2 h3 h4 h5 b0 b1 b2 blk r0 : Assn} :
    (s0 * s1 * s2 * s3 * s4) * (h0 * h1 * h2 * h3 * h4 * h5) * (b0 * b1 * b2) * blk * r0 =
    s0 * s1 * s2 * s3 * s4 * h0 * h1 * h2 * h3 * h4 * h5 * b0 * b1 * b2 * blk * r0 := by
  simp only [mul_assoc]

private theorem list6_eq_pts (a v0 v1 v2 v3 v4 v5 : ℕ) :
    Assn.list a [v0, v1, v2, v3, v4, v5] =
      (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) * (a + 3 ↦ v3) * (a + 4 ↦ v4) * (a + 5 ↦ v5) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl

private theorem l108Out_free_split_hdr (hp l1 l2 l3 pad x n rem slack : ℕ) :
    Assn.free hp (6 + (l1 + l2 + l3 + pad) + x + x + n + rem + slack) =
      Assn.free hp 6 *
      Assn.free (hp + 6) l1 *
      Assn.free (hp + 6 + l1) l2 *
      Assn.free (hp + 6 + l1 + l2) l3 *
      Assn.free (hp + 6 + l1 + l2 + l3) pad *
      Assn.free (hp + 6 + (l1 + l2 + l3 + pad)) x *
      Assn.free (hp + 6 + (l1 + l2 + l3 + pad) + x) x *
      Assn.free (hp + 6 + (l1 + l2 + l3 + pad) + x + x) n *
      Assn.free (hp + 6 + (l1 + l2 + l3 + pad) + x + x + n) rem *
      Assn.free (hp + 6 + (l1 + l2 + l3 + pad) + x + x + n + rem) slack := by
  rw [free_split_eq (b := 6) (c := l1 + l2 + l3 + pad + x + x + n + rem + slack) (by omega),
      free_split_eq (a := hp + 6) (b := l1) (c := l2 + l3 + pad + x + x + n + rem + slack) (by omega),
      free_split_eq (a := hp + 6 + l1) (b := l2) (c := l3 + pad + x + x + n + rem + slack) (by omega),
      free_split_eq (a := hp + 6 + l1 + l2) (b := l3) (c := pad + x + x + n + rem + slack) (by omega),
      free_split_eq (a := hp + 6 + l1 + l2 + l3) (b := pad) (c := x + x + n + rem + slack) (by omega),
      show hp + 6 + l1 + l2 + l3 + pad = hp + 6 + (l1 + l2 + l3 + pad) by omega,
      free_split_eq (a := hp + 6 + (l1 + l2 + l3 + pad)) (b := x) (c := x + n + rem + slack) (by omega),
      free_split_eq (a := hp + 6 + (l1 + l2 + l3 + pad) + x) (b := x) (c := n + rem + slack) (by omega),
      free_split_eq (a := hp + 6 + (l1 + l2 + l3 + pad) + x + x) (b := n) (c := rem + slack) (by omega),
      free_split_eq (a := hp + 6 + (l1 + l2 + l3 + pad) + x + x + n) (b := rem) (c := slack) (by omega)]
  ac_rfl

attribute [local irreducible] cylParts BandChildren.childrenParts
  Lemma107PlanarInput.parts BandSphereData.parts l108GlueRend l108OutZl l108OutMask
  sideWords l108OutVl l108OutEl SplitInput.Drawn.childCyl SplitInput.Drawn.kmap
  BandChildren.twoHoleDisk

/-- Unpack `l108Out`'s tail starting right after `zk := kmapP(...)`. -/
private theorem l108Out_tail {w : ℕ} {D : ℕ → ℕ} {p : Program} {raysWP glueP : ℕ}
    (hraysW : Meets w p raysWP ((l108CylRaysWSpec w).withCost fun I _ =>
      l108CylRaysWCost I.outEnc.length))
    (hglue : Meets w p glueP ((l108OutGlueSpec w).withCost fun I _ => l108OutGlueCost I))
    (idx : L108OutIdx D)
    {stP in107P drP asgP bcP hp : ℕ}
    {mS mE sS sE zk : ℕ}
    {c : ℤ} {Q : Outcome → Regs → Assn}
    (hw : 1 < 2 ^ w)
    (hstP : stP + (encodeBankedCylinder idx.I.cyl).length < 2 ^ w)
    (_hin107P : in107P + (l108OutPlanarInput idx.dr).enc.length < 2 ^ w)
    (hdrP : drP + idx.d.words.length < 2 ^ w)
    (hasgP : asgP + (encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]).length < 2 ^ w)
    (hbcP : bcP + idx.bc.childrenWords.length < 2 ^ w)
    (hhp : hp + l108OutMem (encodeBankedCylinder idx.I.cyl).length idx.d.words.length
        idx.bc.childrenWords.length + idx.rem < 2 ^ w)
    (hCost :
      (110 + l108CylRaysWCost (encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 0))).length +
        l108CylRaysWCost (encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 1))).length +
        l108OutGlueCost
          ⟨cylParts idx.I.cyl.T idx.I.cyl.hR idx.I.cyl.arcChoice idx.I.cyl.hN idx.I.cyl.allRadials,
            ⟨idx.d.parts, [idx.Z₂l, sideWords idx.I.S.graph.n idx.side], idx.I.S.graph.n,
              idx.dr.pic.Z, idx.Z₂l⟩,
            ⟨idx.I.S.sites, idx.bc.B, (idx.bc.holes opL).1, (idx.bc.holes opR).1,
              (idx.bc.holes opL).2, (idx.bc.holes opR).2,
              l108OutVl idx.bc opL, l108OutEl idx.bc opL,
              l108OutVl idx.bc opR, l108OutEl idx.bc opR, idx.bc.childrenParts⟩⟩ : ℕ) ≤ c)
    (hQ : ∀ (st1Enc st2Enc glueEnc : List ℕ) (v : ℕ),
      let st1Ptr := hp + 6
      let st2Ptr := st1Ptr + st1Enc.length
      let gluePtr := st2Ptr + st2Enc.length
      gluePtr + glueEnc.length ≤ v →
      v ≤ hp + l108OutMem (encodeBankedCylinder idx.I.cyl).length idx.d.words.length
          idx.bc.childrenWords.length →
      l108State.rep idx.p idx.B idx.x (idx.bc.S' (toOp 0)) (idx.dr.childCyl idx.bc (toOp 0)) st1Enc →
      l108State.rep idx.p idx.B idx.x (idx.bc.S' (toOp 1)) (idx.dr.childCyl idx.bc (toOp 1)) st2Enc →
      l108GlueRep idx.I.S (idx.bc.S' (toOp 0)) (idx.bc.S' (toOp 1)) (idx.dr.pic.Z ∪ idx.Z₂)
        (idx.bc.emb (toOp 0)) (idx.bc.emb (toOp 1))
        (idx.bc.twoHoleDisk (idx.dr.hole_ports idx.bc)) glueEnc →
      ∀ r,
      Assn.list stP (encodeBankedCylinder idx.I.cyl) *
      Assn.list in107P (l108OutPlanarInput idx.dr).enc *
      Assn.list drP idx.d.words *
      Assn.list asgP (encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]) *
      Assn.list bcP idx.bc.childrenWords *
      (hp ↦ st1Ptr) * (hp + 1 ↦ st1Enc.length) *
      (hp + 2 ↦ st2Ptr) * (hp + 3 ↦ st2Enc.length) *
      (hp + 4 ↦ gluePtr) * (hp + 5 ↦ glueEnc.length) *
      Assn.list st1Ptr st1Enc *
      Assn.list st2Ptr st2Enc *
      Assn.list gluePtr glueEnc *
      Assn.block (gluePtr + glueEnc.length) (v - (gluePtr + glueEnc.length)) *
      Assn.free v idx.rem ≤ Q (.returned v) r) :
    let stEnc := encodeBankedCylinder idx.I.cyl
    let I107 := l108OutPlanarInput idx.dr
    let asgEnc := encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]
    let n := idx.I.S.graph.n
    let sitesL := idx.I.S.sites.length
    let bcLen := idx.bc.childrenWords.length
    let outB := n + 2 * sitesL + 2 * bcLen + 21
    let scr := hp + 6 + outB
    let f0P := scr
    let f1P := scr + idx.x
    let mskP := f1P + idx.x
    let st1Enc := encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 0))
    let st2Enc := encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 1))
    let glIdx : L108OutGlueIdx :=
      ⟨cylParts idx.I.cyl.T idx.I.cyl.hR idx.I.cyl.arcChoice idx.I.cyl.hN idx.I.cyl.allRadials,
        ⟨idx.d.parts, [idx.Z₂l, sideWords idx.I.S.graph.n idx.side], n, idx.dr.pic.Z, idx.Z₂l⟩,
        ⟨idx.I.S.sites, idx.bc.B, (idx.bc.holes opL).1, (idx.bc.holes opR).1,
          (idx.bc.holes opL).2, (idx.bc.holes opR).2,
          l108OutVl idx.bc opL, l108OutEl idx.bc opL,
          l108OutVl idx.bc opR, l108OutEl idx.bc opR, idx.bc.childrenParts⟩⟩
    let glueEnc := glIdx.glueWords
    let pad := outB - (st1Enc.length + st2Enc.length + glueEnc.length)
    let slack := l108OutMem stEnc.length idx.d.words.length bcLen - (6 + outB + idx.x + idx.x + n)
    SE w p
      ["stP", "in107P", "drP", "asgP", "bcP", "t", "x", "shift", "hp",
       "mS", "mE", "n", "sS", "sE", "sitesL", "bcLen", "outB", "scr", "f0P", "f1P", "mskP",
       "zk", "c0S", "c1S", "st1P", "st1L", "st2P", "st2L", "glP", "glL"]
      [stP, in107P, drP, asgP, bcP, idx.I.t, idx.x, idx.dr.pc.shift, hp,
       mS, mE, n, sS, sE, sitesL, bcLen, outB, scr, f0P, f1P, mskP,
       zk, 0, 0, 0, 0, 0, 0, 0, 0]
      c
      [Assn.list bcP idx.bc.childrenWords,
       Assn.list f0P (List.ofFn (fun i : Fin idx.x => (idx.dr.kmap opL i).1)),
       Assn.list f1P (List.ofFn (fun i : Fin idx.x => (idx.dr.kmap opR i).1)),
       Assn.free (hp + 6) st1Enc.length,
       Assn.free (hp + 6 + st1Enc.length) st2Enc.length,
       packAssn (Assn.list stP stEnc * Assn.list in107P I107.enc * Assn.list drP idx.d.words *
         Assn.list asgP asgEnc * Assn.free hp 6 *
         Assn.free (hp + 6 + st1Enc.length + st2Enc.length) glueEnc.length *
         Assn.free (hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length) pad *
         Assn.free mskP n * Assn.free (mskP + n) idx.rem *
         Assn.free (mskP + n + idx.rem) slack)]
      (Stmt.seq (.assign 22 (.load (.bin .add (.reg 4) (.const 7))))
       (Stmt.seq (.assign 23 (.load (.bin .add (.reg 4) (.const 8))))
        (Stmt.seq (.assign 24 (.bin .add (.reg 8) (.const 6)))
         (Stmt.seq (.call 25 raysWP [.bin .add (.reg 4) (.reg 22), .reg 18, .reg 6, .reg 24])
          (Stmt.seq (.assign 26 (.bin .add (.reg 24) (.reg 25)))
           (Stmt.seq (.call 27 raysWP [.bin .add (.reg 4) (.reg 23), .reg 19, .reg 6, .reg 26])
            (Stmt.seq (.assign 28 (.bin .add (.reg 26) (.reg 27)))
             (Stmt.seq (.call 29 glueP [.reg 0, .reg 2, .reg 3, .reg 4, .reg 20, .reg 28])
              (storeHdrStmt 8 0 [24, 25, 26, 27, 28, 29]
                (.ret (.bin .add (.reg 20) (.reg 11))))))))))))
      Q := by
  dsimp only
  let stParts := cylParts idx.I.cyl.T idx.I.cyl.hR idx.I.cyl.arcChoice idx.I.cyl.hN idx.I.cyl.allRadials
  let stEnc := encodeBankedCylinder idx.I.cyl
  let I107 := l108OutPlanarInput idx.dr
  let asgParts : List (List ℕ) := [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]
  let asgEnc := encParts asgParts
  let bcParts := idx.bc.childrenParts
  let n := idx.I.S.graph.n
  let sitesL := idx.I.S.sites.length
  let bcLen := idx.bc.childrenWords.length
  let outB := n + 2 * sitesL + 2 * bcLen + 21
  let r0Idx : L108CylRaysIdx :=
    ⟨idx.bc.S' opL, idx.bc.R' opL, idx.bc.T' opL, idx.bc.hR' opL, idx.bc.arcChoice' opL,
      idx.x, idx.bc.C' opL, idx.bc.hN' opL, idx.dr.pc.nG opL, idx.bc.P' opL,
      idx.x, idx.dr.kmap opL⟩
  let r1Idx : L108CylRaysIdx :=
    ⟨idx.bc.S' opR, idx.bc.R' opR, idx.bc.T' opR, idx.bc.hR' opR, idx.bc.arcChoice' opR,
      idx.x, idx.bc.C' opR, idx.bc.hN' opR, idx.dr.pc.nG opR, idx.bc.P' opR,
      idx.x, idx.dr.kmap opR⟩
  let vl₁ := l108OutVl idx.bc opL
  let el₁ := l108OutEl idx.bc opL
  let vl₂ := l108OutVl idx.bc opR
  let el₂ := l108OutEl idx.bc opR
  let zlIdx : L108OutZlIdx := ⟨idx.d.parts, asgParts, n, idx.dr.pic.Z, idx.Z₂l⟩
  let grIdx : L108OutGlueRendIdx :=
    ⟨idx.I.S.sites, idx.bc.B, (idx.bc.holes opL).1, (idx.bc.holes opR).1,
      (idx.bc.holes opL).2, (idx.bc.holes opR).2, vl₁, el₁, vl₂, el₂, bcParts⟩
  let glIdx : L108OutGlueIdx := ⟨stParts, zlIdx, grIdx⟩
  let st1Enc := encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 0))
  let st2Enc := encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 1))
  let glueEnc := glIdx.glueWords
  have hst1Eq : r0Idx.outEnc = st1Enc := (l108Out_childCyl_encode (dr := idx.dr) idx.bc opL).symm
  have hst2Eq : r1Idx.outEnc = st2Enc := (l108Out_childCyl_encode (dr := idx.dr) idx.bc opR).symm
  have hst1Le : st1Enc.length ≤ r0Idx.inEnc.length := l108Out_childCyl_length_le (dr := idx.dr) idx.bc opL
  have hst2Le : st2Enc.length ≤ r1Idx.inEnc.length := l108Out_childCyl_length_le (dr := idx.dr) idx.bc opR
  have hgrWords : grIdx.outWords =
      (l108GlueRend (idx.bc.twoHoleDisk (idx.dr.hole_ports idx.bc)) vl₁ el₁ vl₂ el₂).words := by
    dsimp only [grIdx, L108OutGlueRendIdx.outWords]
    rw [l108Out_glueRend_words_eq idx.bc (idx.dr.hole_ports idx.bc) vl₁ el₁ vl₂ el₂]; rfl
  have hstPartsLen : stParts.length = 9 + 3 * idx.I.t + 2 * idx.I.t + idx.I.cyl.R.cells.length :=
    cylParts_length _ _ _ _ _
  have hstLen : stEnc.length = stParts.length + 2 + stParts.flatten.length := by
    change (encParts stParts).length = _; rw [encParts_length, List.length_flatten]
  have hstSites : stParts.getD 2 [] = idx.I.S.sites := cylParts_getD_sites _ _ _ _ _
  have hd0 : idx.d.parts.getD 0 [] = setMask n (idx.dr.pic.Z : Set ℕ) ∧ 1 ≤ idx.d.parts.length := by
    have ⟨h1, h2⟩ := l108Out_dParts_getD_0 idx.d; rw [← idx.hZeq] at h1; exact ⟨h1, h2⟩
  have hnLeDr : n ≤ idx.d.words.length := by
    have h1 := partStart_mono idx.d.parts (show 1 ≤ idx.d.parts.length by wr_omega)
    have h2 := partStart_length idx.d.parts
    have h3 : partStart idx.d.parts 1 = partStart idx.d.parts 0 + n := by
      rw [partStart_succ idx.d.parts (by wr_omega), hd0.1]; simp [setMask]
    change partStart idx.d.parts idx.d.parts.length = idx.d.words.length at h2; wr_omega
  have hsitesLeSt : sitesL ≤ stEnc.length := by
    have h1 := partStart_mono stParts (show 3 ≤ stParts.length by wr_omega)
    have h2 := partStart_length stParts
    have h3 : partStart stParts 3 = partStart stParts 2 + sitesL := by
      rw [partStart_succ stParts (by wr_omega), hstSites]
    change partStart stParts stParts.length = stEnc.length at h2; wr_omega
  have hxLeSt : idx.x ≤ stEnc.length := by have := idx.I.t_ge; wr_omega
  have hbc10 : bcParts.length = 10 := l108Out_childrenParts_length idx.bc
  have hbcLenDef : bcLen = 12 + bcParts.flatten.length := by
    change (encParts bcParts).length = _; rw [encParts_length, hbc10, List.length_flatten]
  have hbcLen1 : idx.bc.childrenWords.length = 12 + bcParts.flatten.length := hbcLenDef
  have hbcLen2 : (encParts bcParts).length = 12 + bcParts.flatten.length := hbcLenDef
  have hstLen1 : (encodeBankedCylinder idx.I.cyl).length = stEnc.length := rfl
  have hstLen2 : (encParts stParts).length = stEnc.length := rfl
  have hdLen2 : (encParts idx.d.parts).length = idx.d.words.length := rfl
  have hasgLen2 : (encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]).length = asgEnc.length := rfl
  have hin107Len2 : (l108OutPlanarInput idx.dr).enc.length = I107.enc.length := rfl
  have hbcLenEq : idx.bc.childrenWords.length = bcLen := rfl
  have hmemDef : l108OutMem (encodeBankedCylinder idx.I.cyl).length idx.d.words.length
      idx.bc.childrenWords.length = l108OutMem stEnc.length idx.d.words.length bcLen := rfl
  have hbc0 : bcParts.getD 0 [] = idx.bc.B.encode := by
    change idx.bc.childrenParts.getD 0 [] = _; rw [l108Out_childrenParts_eq]; rfl
  have hbc1 : bcParts.getD 1 [] = [(idx.bc.holes opL).1, (idx.bc.holes opR).1] := by
    change idx.bc.childrenParts.getD 1 [] = _; rw [l108Out_childrenParts_eq]; rfl
  have hbc2 : bcParts.getD 2 [] = vl₁ := by
    change idx.bc.childrenParts.getD 2 [] = _; rw [l108Out_childrenParts_eq]; rfl
  have hbc3 : bcParts.getD 3 [] = vl₂ := by
    change idx.bc.childrenParts.getD 3 [] = _; rw [l108Out_childrenParts_eq]; rfl
  have hbc4 : bcParts.getD 4 [] = el₁ := by
    change idx.bc.childrenParts.getD 4 [] = _; rw [l108Out_childrenParts_eq]; rfl
  have hbc5 : bcParts.getD 5 [] = el₂ := by
    change idx.bc.childrenParts.getD 5 [] = _; rw [l108Out_childrenParts_eq]; rfl
  have hbc6 : bcParts.getD 6 [] = r0Idx.inEnc := by
    change idx.bc.childrenParts.getD 6 [] = _; rw [l108Out_childrenParts_eq]; rfl
  have hbc7 : bcParts.getD 7 [] = r1Idx.inEnc := by
    change idx.bc.childrenParts.getD 7 [] = _; rw [l108Out_childrenParts_eq]; rfl
  have h_c0S : idx.bc.childrenWords[7]'(by wr_omega) = partStart bcParts 6 := by
    change (encParts bcParts)[7]'(by wr_omega) = _
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start bcParts (by wr_omega)
  have h_c1S : idx.bc.childrenWords[8]'(by wr_omega) = partStart bcParts 7 := by
    change (encParts bcParts)[8]'(by wr_omega) = _
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start bcParts (by wr_omega)
  have hbcS6 : partStart bcParts 7 = partStart bcParts 6 + r0Idx.inEnc.length := by
    rw [partStart_succ bcParts (by wr_omega), hbc6]
  have hbcS7 : partStart bcParts 8 = partStart bcParts 7 + r1Idx.inEnc.length := by
    rw [partStart_succ bcParts (by wr_omega), hbc7]
  have hbcEnd8 : partStart bcParts 8 ≤ bcLen := by
    change partStart bcParts 8 ≤ (encParts bcParts).length
    exact le_trans (partStart_mono bcParts (by wr_omega)) (partStart_length bcParts).le
  have hZlLe : (l108OutZl n idx.dr.pic.Z idx.Z₂l).length ≤ n :=
    l108OutZl_length_le n idx.dr.pic.Z idx.Z₂l
  have hTotLe : st1Enc.length + st2Enc.length + glueEnc.length ≤ outB := by
    have h := l108Out_total_length_le idx.bc (idx.dr.hole_ports idx.bc)
      (l108OutZl n idx.dr.pic.Z idx.Z₂l) hZlLe hst1Le hst2Le
    dsimp only [] at h
    have hglEq : glueEnc = encParts [l108OutZl n idx.dr.pic.Z idx.Z₂l,
        (l108GlueRend (idx.bc.twoHoleDisk (idx.dr.hole_ports idx.bc)) vl₁ el₁ vl₂ el₂).words,
        vl₁, el₁, vl₂, el₂] := by
      dsimp only [glueEnc, glIdx, L108OutGlueIdx.glueWords, zlIdx]; rw [hgrWords]
    rw [hglEq]; exact h
  have hUsedLeMem : 6 + outB + idx.x + idx.x + n ≤
      l108OutMem stEnc.length idx.d.words.length bcLen := by
    dsimp only [l108OutMem, outB]; wr_omega
  -- Pack the untouched bundle into an opaque free variable `F0` during `c0S, c1S, st1P, raysWP × 2`!
  obtain ⟨F0, hF0⟩ := pack_exists
    (Assn.list stP stEnc * Assn.list in107P I107.enc * Assn.list drP idx.d.words *
      Assn.list asgP asgEnc * Assn.free hp 6 *
      Assn.free (hp + 6 + st1Enc.length + st2Enc.length) glueEnc.length *
      Assn.free (hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length)
        (outB - (st1Enc.length + st2Enc.length + glueEnc.length)) *
      Assn.free (hp + 6 + outB + idx.x + idx.x) n *
      Assn.free (hp + 6 + outB + idx.x + idx.x + n) idx.rem *
      Assn.free (hp + 6 + outB + idx.x + idx.x + n + idx.rem)
        (l108OutMem stEnc.length idx.d.words.length bcLen - (6 + outB + idx.x + idx.x + n)))
  sep_apply (show packAssn _ = packAssn F0 by rw [packAssn_eq, hF0])
  -- Read `c0S`, `c1S`, compute `st1P`
  sep_step; obtain rfl : c0S = partStart bcParts 6 := by rw [hc0S, h_c0S]
  sep_step; obtain rfl : c1S = partStart bcParts 7 := by rw [hc1S, h_c1S]
  sep_step
  -- Child 0 via `raysWP`
  have hr0k' : r0Idx.k' = idx.x := rfl
  have hr1k' : r1Idx.k' = idx.x := rfl
  have hOut1Len : r0Idx.outEnc.length = st1Enc.length := congrArg List.length hst1Eq
  have hOut2Len : r1Idx.outEnc.length = st2Enc.length := congrArg List.length hst2Eq
  sep_apply (l108Out_assn_split_part bcP bcParts (i := 6) (by wr_omega))
  sep_apply (show Assn.list (bcP + partStart bcParts 6) (bcParts.getD 6 []) =
      Assn.list (bcP + partStart bcParts 6) r0Idx.inEnc by rw [hbc6])
  sep_apply (show Assn.free (hp + 6) st1Enc.length = Assn.free (hp + 6) r0Idx.outEnc.length by rw [hst1Eq])
  sep_step from r0Idx
  sep_apply (show Assn.list (hp + 6) r0Idx.outEnc = Assn.list (hp + 6) st1Enc by rw [hst1Eq])
  sep_apply (show Assn.list (bcP + partStart bcParts 6) r0Idx.inEnc =
      Assn.list (bcP + partStart bcParts 6) (bcParts.getD 6 []) by rw [hbc6])
  sep_apply (l108Out_assn_split_part bcP bcParts (i := 6) (by wr_omega)).symm
  obtain rfl : st1L = st1Enc.length := by rw [hst1L, hst1Eq]
  -- Child 1 via `raysWP`
  sep_step; subst hst2P
  sep_apply (l108Out_assn_split_part bcP bcParts (i := 7) (by wr_omega))
  sep_apply (show Assn.list (bcP + partStart bcParts 7) (bcParts.getD 7 []) =
      Assn.list (bcP + partStart bcParts 7) r1Idx.inEnc by rw [hbc7])
  sep_apply (show Assn.free (hp + 6 + st1Enc.length) st2Enc.length =
      Assn.free (hp + 6 + st1Enc.length) r1Idx.outEnc.length by rw [hst2Eq])
  sep_step from r1Idx
  sep_apply (show Assn.list (hp + 6 + st1Enc.length) r1Idx.outEnc =
      Assn.list (hp + 6 + st1Enc.length) st2Enc by rw [hst2Eq])
  sep_apply (show Assn.list (bcP + partStart bcParts 7) r1Idx.inEnc =
      Assn.list (bcP + partStart bcParts 7) (bcParts.getD 7 []) by rw [hbc7])
  sep_apply (l108Out_assn_split_part bcP bcParts (i := 7) (by wr_omega)).symm
  obtain rfl : st2L = st2Enc.length := by rw [hst2L, hst2Eq]
  -- Compute `glP`, unpack `F0`, repack untouched atoms for `glueP`
  sep_step; subst hglP
  sep_apply hF0.symm
  obtain ⟨F1, hF1⟩ := pack_exists
    (Assn.list in107P I107.enc * Assn.list (hp + 6) st1Enc *
      Assn.list (hp + 6 + st1Enc.length) st2Enc *
      Assn.list (hp + 6 + outB) r0Idx.fWords *
      Assn.list (hp + 6 + outB + idx.x) r1Idx.fWords *
      Assn.free hp 6 *
      Assn.free (hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length)
        (outB - (st1Enc.length + st2Enc.length + glueEnc.length)) *
      Assn.free (hp + 6 + outB + idx.x + idx.x + n) idx.rem *
      Assn.free (hp + 6 + outB + idx.x + idx.x + n + idx.rem)
        (l108OutMem stEnc.length idx.d.words.length bcLen - (6 + outB + idx.x + idx.x + n)))
  sep_apply hF1
  -- Call `glueP`
  have hgl_st3 : 3 ≤ glIdx.stParts.length := by change 3 ≤ stParts.length; wr_omega
  have hgl_st2 : glIdx.stParts.getD 2 [] = glIdx.gr.sites := hstSites
  have hgl_dr1 : 1 ≤ glIdx.zl.drParts.length := hd0.2
  have hgl_dr0 : glIdx.zl.drParts.getD 0 [] = setMask glIdx.zl.n (glIdx.zl.Z₁ : Set ℕ) := hd0.1
  have hgl_a1 : 1 ≤ glIdx.zl.asgParts.length := by simp [glIdx, zlIdx, asgParts]
  have hgl_a0 : glIdx.zl.asgParts.getD 0 [] = glIdx.zl.Z₂l := rfl
  have hgl_zlt : ∀ z ∈ glIdx.zl.Z₂l, z < glIdx.zl.n := idx.hZ₂lt
  have hgl_bc10 : glIdx.gr.bcParts.length = 10 := hbc10
  have hgl_bc0 : glIdx.gr.bcParts.getD 0 [] = glIdx.gr.R.encode := hbc0
  have hgl_bc1 : glIdx.gr.bcParts.getD 1 [] = [glIdx.gr.h0, glIdx.gr.h1] := hbc1
  have hgl_bc2 : glIdx.gr.bcParts.getD 2 [] = glIdx.gr.vl₁ := hbc2
  have hgl_bc3 : glIdx.gr.bcParts.getD 3 [] = glIdx.gr.vl₂ := hbc3
  have hgl_bc4 : glIdx.gr.bcParts.getD 4 [] = glIdx.gr.el₁ := hbc4
  have hgl_bc5 : glIdx.gr.bcParts.getD 5 [] = glIdx.gr.el₂ := hbc5
  have hgl_stL : (encParts glIdx.stParts).length = stEnc.length := rfl
  have hgl_drL : (encParts glIdx.zl.drParts).length = idx.d.words.length := rfl
  have hgl_aL : (encParts glIdx.zl.asgParts).length = asgEnc.length := rfl
  have hgl_bcL : (encParts glIdx.gr.bcParts).length = bcLen := rfl
  have hgl_n : glIdx.zl.n = n := rfl
  have hgl_wL : glIdx.glueWords.length = glueEnc.length := rfl
  sep_step from glIdx
  obtain rfl : glL = glueEnc.length := hglL
  -- Unpack `F1`, fold scratch into `Assn.block`, store 6-word header via `se_store_hdr` in 1 step, and return!
  sep_apply hF1.symm
  -- Move `Assn.free hp 6` to the head of the heap list for `se_store_hdr`
  refine se_heap_eq
    (Hs' := Assn.free hp 6 ::
      [(Assn.list stP stEnc * Assn.list in107P I107.enc * Assn.list drP idx.d.words *
        Assn.list asgP asgEnc * Assn.list bcP idx.bc.childrenWords) *
       (Assn.list (hp + 6) st1Enc * Assn.list (hp + 6 + st1Enc.length) st2Enc *
        Assn.list (hp + 6 + st1Enc.length + st2Enc.length) glueEnc) *
       (Assn.free (hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length)
          (outB - (st1Enc.length + st2Enc.length + glueEnc.length)) *
        Assn.list (hp + 6 + outB) r0Idx.fWords *
        Assn.list (hp + 6 + outB + idx.x) r1Idx.fWords *
        Assn.list (hp + 6 + outB + idx.x + idx.x) (l108OutMask glIdx.zl.n glIdx.zl.Z₁ glIdx.zl.Z₂l)) *
       Assn.free (hp + 6 + outB + idx.x + idx.x + n) idx.rem *
       Assn.free (hp + 6 + outB + idx.x + idx.x + n + idx.rem)
         (l108OutMem stEnc.length idx.d.words.length bcLen - (6 + outB + idx.x + idx.x + n))])
    (by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact perm_tail_hdr) ?_
  refine se_store_hdr (rBase := 8) (h := hp) (off := 0) (rs := [24, 25, 26, 27, 28, 29]) rfl
    (by simp only [List.length_cons, List.length_nil]; wr_omega) ?_
  -- Return `mskP + n` directly via `SE.ret`!
  refine SE.ret (v := hp + 6 + outB + idx.x + idx.x + n)
    (EvalsTo.add (EvalsTo.reg 20) (EvalsTo.reg 11) (by wr_omega))
    (n := 4) rfl (c' := c - (91 + l108CylRaysWCost st1Enc.length +
      l108CylRaysWCost st2Enc.length + l108OutGlueCost glIdx : ℕ))
    (by
      rw [hOut1Len, hOut2Len]
      simp only [List.length_cons, List.length_nil]
      push_cast; ring) ?_
  have hc_nonneg : (0 : ℤ) ≤ c - (91 + l108CylRaysWCost st1Enc.length +
      l108CylRaysWCost st2Enc.length + l108OutGlueCost glIdx : ℕ) := by
    have hC : ((110 + l108CylRaysWCost st1Enc.length + l108CylRaysWCost st2Enc.length +
        l108OutGlueCost glIdx : ℕ) : ℤ) ≤ c := hCost
    push_cast at hC ⊢; linarith
  have hGlueRep : l108GlueRep idx.I.S (idx.bc.S' (toOp 0)) (idx.bc.S' (toOp 1))
      (idx.dr.pic.Z ∪ idx.Z₂) (idx.bc.emb (toOp 0)) (idx.bc.emb (toOp 1))
      (idx.bc.twoHoleDisk (idx.dr.hole_ports idx.bc)) glueEnc := by
    refine ⟨idx.I.hS, l108OutZl n idx.dr.pic.Z idx.Z₂l, vl₁, el₁, vl₂, el₂,
      l108OutZl_nodup n idx.dr.pic.Z idx.Z₂l, ?_, l108Out_isListedBy idx.bc opL,
      l108Out_isListedBy idx.bc opR, ?_⟩
    · rw [l108OutZl_toFinset (fun z hz => (idx.dr.pic.Z_nonsociety z hz).1) idx.hZ₂lt, idx.hZ₂]
    · dsimp only [glueEnc, glIdx, L108OutGlueIdx.glueWords, zlIdx]; rw [hgrWords]; rfl
  have hFold := l108Out_fold_scratch (a := hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length)
    (pad := outB - (st1Enc.length + st2Enc.length + glueEnc.length)) (x := idx.x) (n := n)
    (f0 := r0Idx.fWords) (f1 := r1Idx.fWords) (msk := l108OutMask glIdx.zl.n glIdx.zl.Z₁ glIdx.zl.Z₂l)
    List.length_ofFn List.length_ofFn (l108OutMask_length n idx.dr.pic.Z idx.Z₂l)
  have hPadAdd1 : hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length +
      (outB - (st1Enc.length + st2Enc.length + glueEnc.length)) = hp + 6 + outB := by wr_omega
  have hPadTotal : (outB - (st1Enc.length + st2Enc.length + glueEnc.length)) + idx.x + idx.x + n =
      (hp + 6 + outB + idx.x + idx.x + n) -
        (hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length) := by wr_omega
  rw [hPadAdd1, hPadTotal] at hFold
  refine finish_with_gc_free (a := hp + 6 + outB + idx.x + idx.x + n + idx.rem)
    (n := l108OutMem stEnc.length idx.d.words.length bcLen - (6 + outB + idx.x + idx.x + n)) ?_ hc_nonneg
  simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, list6_eq_pts]
  refine le_trans (perm_l108Out_post hFold) ?_
  rw [assoc_l108Out_post]
  exact Assn.mul_le_mul_of_le
    (hQ st1Enc st2Enc glueEnc (hp + 6 + outB + idx.x + idx.x + n)
      (by wr_omega) (by wr_omega) rfl rfl hGlueRep _) le_rfl

/-- `l108Out` meets `l108OutSpec` in time `l108OutCost stLen in107Len drLen asgLen bcLen`. -/
theorem l108Out_meets {w : ℕ} {D : ℕ → ℕ} {p : Program} {f kmapP raysWP glueP : ℕ}
    (hproc : p.procs[f]? = some (l108Out kmapP raysWP glueP))
    (hkmap : Meets w p kmapP ((l108OutKmapSpec w D).withCost fun idx _ =>
      130 * (idx.dr.pc.nG opL + idx.dr.pc.nG opR) + 220))
    (hraysW : Meets w p raysWP ((l108CylRaysWSpec w).withCost fun I _ =>
      l108CylRaysWCost I.outEnc.length))
    (hglue : Meets w p glueP ((l108OutGlueSpec w).withCost fun I _ => l108OutGlueCost I)) :
    Meets w p f ((l108OutSpec w D).withCost fun idx _ =>
      l108OutCost (encodeBankedCylinder idx.I.cyl).length
        (l108OutPlanarInput idx.dr).enc.length
        idx.d.words.length
        (encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]).length
        idx.bc.childrenWords.length) := by
  sep_enter idx with hw hstP hin107P hdrP hasgP hbcP hhp
  let stParts := cylParts idx.I.cyl.T idx.I.cyl.hR idx.I.cyl.arcChoice idx.I.cyl.hN idx.I.cyl.allRadials
  let stEnc := encodeBankedCylinder idx.I.cyl
  let I107 := l108OutPlanarInput idx.dr
  let asgParts : List (List ℕ) := [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]
  let asgEnc := encParts asgParts
  let bcParts := idx.bc.childrenParts
  let n := idx.I.S.graph.n
  let sitesL := idx.I.S.sites.length
  let bcLen := idx.bc.childrenWords.length
  let outB := n + 2 * sitesL + 2 * bcLen + 21
  let kmapIdx : L108OutKmapIdx D := ⟨idx.p, idx.B, idx.x, idx.M, idx.I, idx.dr⟩
  let vl₁ := l108OutVl idx.bc opL
  let el₁ := l108OutEl idx.bc opL
  let vl₂ := l108OutVl idx.bc opR
  let el₂ := l108OutEl idx.bc opR
  let glIdx : L108OutGlueIdx :=
    ⟨stParts, ⟨idx.d.parts, asgParts, n, idx.dr.pic.Z, idx.Z₂l⟩,
      ⟨idx.I.S.sites, idx.bc.B, (idx.bc.holes opL).1, (idx.bc.holes opR).1,
        (idx.bc.holes opL).2, (idx.bc.holes opR).2, vl₁, el₁, vl₂, el₂, bcParts⟩⟩
  let st1Enc := encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 0))
  let st2Enc := encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 1))
  let glueEnc := glIdx.glueWords
  have hstPartsLen : stParts.length = 9 + 3 * idx.I.t + 2 * idx.I.t + idx.I.cyl.R.cells.length :=
    cylParts_length _ _ _ _ _
  have hstLen : stEnc.length = stParts.length + 2 + stParts.flatten.length := by
    change (encParts stParts).length = _; rw [encParts_length, List.length_flatten]
  have hstSites : stParts.getD 2 [] = idx.I.S.sites := cylParts_getD_sites _ _ _ _ _
  have hd0 : idx.d.parts.getD 0 [] = setMask n (idx.dr.pic.Z : Set ℕ) ∧ 1 ≤ idx.d.parts.length := by
    have ⟨h1, h2⟩ := l108Out_dParts_getD_0 idx.d; rw [← idx.hZeq] at h1; exact ⟨h1, h2⟩
  have hdLen : idx.d.words.length = idx.d.parts.length + 2 + idx.d.parts.flatten.length := by
    change (encParts idx.d.parts).length = _; rw [encParts_length, List.length_flatten]
  have hasgLen : asgEnc.length = 4 + asgParts.flatten.length := by
    change (encParts asgParts).length = _; rw [encParts_length, List.length_flatten]; rfl
  have hbc10 : bcParts.length = 10 := l108Out_childrenParts_length idx.bc
  have hbcLenDef : bcLen = 12 + bcParts.flatten.length := by
    change (encParts bcParts).length = _; rw [encParts_length, hbc10, List.length_flatten]
  have hbcLen1 : idx.bc.childrenWords.length = 12 + bcParts.flatten.length := hbcLenDef
  have hbcLen2 : (encParts bcParts).length = 12 + bcParts.flatten.length := hbcLenDef
  have hstLen1 : (encodeBankedCylinder idx.I.cyl).length = stEnc.length := rfl
  have hstLen2 : (encParts stParts).length = stEnc.length := rfl
  have hdLen2 : (encParts idx.d.parts).length = idx.d.words.length := rfl
  have hasgLen2 : (encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]).length = asgEnc.length := rfl
  have hin107Len2 : (l108OutPlanarInput idx.dr).enc.length = I107.enc.length := rfl
  have hbcLenEq : idx.bc.childrenWords.length = bcLen := rfl
  have hmemDef : l108OutMem (encodeBankedCylinder idx.I.cyl).length idx.d.words.length
      idx.bc.childrenWords.length = l108OutMem stEnc.length idx.d.words.length bcLen := rfl
  have h_mS : idx.d.words[1]'(by wr_omega) = partStart idx.d.parts 0 := by
    change (encParts idx.d.parts)[1]'(by wr_omega) = _
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start idx.d.parts (by wr_omega)
  have h_mE : idx.d.words[2]'(by wr_omega) = partStart idx.d.parts 1 := by
    change (encParts idx.d.parts)[2]'(by wr_omega) = _
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start idx.d.parts (by wr_omega)
  have hdSucc : partStart idx.d.parts 1 = partStart idx.d.parts 0 + n := by
    rw [partStart_succ idx.d.parts (by wr_omega), hd0.1]; simp [setMask]
  have hnLeDr : n ≤ idx.d.words.length := by
    have h1 := partStart_mono idx.d.parts (show 1 ≤ idx.d.parts.length by wr_omega)
    have h2 := partStart_length idx.d.parts
    change partStart idx.d.parts idx.d.parts.length = idx.d.words.length at h2; wr_omega
  have h_sS : stEnc[3]'(by wr_omega) = partStart stParts 2 := by
    change (encParts stParts)[3]'(by wr_omega) = _
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start stParts (by wr_omega)
  have h_sE : stEnc[4]'(by wr_omega) = partStart stParts 3 := by
    change (encParts stParts)[4]'(by wr_omega) = _
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start stParts (by wr_omega)
  have hstSucc : partStart stParts 3 = partStart stParts 2 + sitesL := by
    rw [partStart_succ stParts (by wr_omega), hstSites]
  have hsitesLeSt : sitesL ≤ stEnc.length := by
    have h1 := partStart_mono stParts (show 3 ≤ stParts.length by wr_omega)
    have h2 := partStart_length stParts
    change partStart stParts stParts.length = stEnc.length at h2; wr_omega
  have htLeSt : idx.I.t ≤ stEnc.length := by wr_omega
  have hxLeT : idx.x ≤ idx.I.t := by have := idx.I.t_ge; wr_omega
  have h_bcLen : idx.bc.childrenWords[11]'(by wr_omega) = bcLen := by
    change (encParts bcParts)[11]'(by wr_omega) = _
    rw [← List.getD_eq_getElem _ 0, encParts_getD_start bcParts (by wr_omega), ← hbc10, partStart_length bcParts]; rfl
  have hZlLe : (l108OutZl n idx.dr.pic.Z idx.Z₂l).length ≤ n :=
    l108OutZl_length_le n idx.dr.pic.Z idx.Z₂l
  have hTotLe : st1Enc.length + st2Enc.length + glueEnc.length ≤ outB := by
    have h := l108Out_total_length_le idx.bc (idx.dr.hole_ports idx.bc)
      (l108OutZl n idx.dr.pic.Z idx.Z₂l) hZlLe
      (l108Out_childCyl_length_le (dr := idx.dr) idx.bc opL)
      (l108Out_childCyl_length_le (dr := idx.dr) idx.bc opR)
    dsimp only [] at h
    have hglEq : glueEnc = encParts [l108OutZl n idx.dr.pic.Z idx.Z₂l,
        (l108GlueRend (idx.bc.twoHoleDisk (idx.dr.hole_ports idx.bc)) vl₁ el₁ vl₂ el₂).words,
        vl₁, el₁, vl₂, el₂] := by
      dsimp only [glueEnc, glIdx, L108OutGlueIdx.glueWords, L108OutGlueRendIdx.outWords]
      rw [l108Out_glueRend_words_eq idx.bc (idx.dr.hole_ports idx.bc) vl₁ el₁ vl₂ el₂]; rfl
    rw [hglEq]; exact h
  have hUsedLeMem : 6 + outB + idx.x + idx.x + n ≤
      l108OutMem stEnc.length idx.d.words.length bcLen := by
    dsimp only [l108OutMem, outB]; wr_omega
  have hZ₂LeAsg : idx.Z₂l.length ≤ asgEnc.length := by
    have : asgParts.flatten.length = idx.Z₂l.length + (sideWords idx.I.S.graph.n idx.side).length := by
      simp [asgParts]
    wr_omega
  have hnGLeIn107 : idx.dr.pc.nG opL + idx.dr.pc.nG opR ≤ I107.enc.length := by
    have hl7 := l108Out_i107Parts_length I107
    have h5 : partStart I107.parts 6 = partStart I107.parts 5 + idx.dr.pc.nG opL := by
      rw [partStart_succ I107.parts (by wr_omega), l108Out_i107Parts_eq]; simp; rfl
    have h6 : partStart I107.parts 7 = partStart I107.parts 6 + idx.dr.pc.nG opR := by
      rw [partStart_succ I107.parts (by wr_omega), l108Out_i107Parts_eq]; simp; rfl
    have h7 : partStart I107.parts 7 = I107.enc.length := by
      change partStart I107.parts 7 = (encParts I107.parts).length
      rw [← hl7]; exact partStart_length I107.parts
    wr_omega
  have hBcSum := l108Out_childrenParts_sum_le idx.bc
  let pad := outB - (st1Enc.length + st2Enc.length + glueEnc.length)
  let slack := l108OutMem stEnc.length idx.d.words.length bcLen - (6 + outB + idx.x + idx.x + n)
  have hOutBDecomp : st1Enc.length + st2Enc.length + glueEnc.length + pad = outB := by wr_omega
  have hMemDecomp : l108OutMem stEnc.length idx.d.words.length bcLen + idx.rem =
      6 + (st1Enc.length + st2Enc.length + glueEnc.length + pad) +
        idx.x + idx.x + n + idx.rem + slack := by wr_omega
  sep_apply (show Assn.free hp (l108OutMem stEnc.length idx.d.words.length bcLen + idx.rem) =
      Assn.free hp (6 + (st1Enc.length + st2Enc.length + glueEnc.length + pad) +
        idx.x + idx.x + n + idx.rem + slack) by rw [hMemDecomp])
  sep_apply (l108Out_free_split_hdr hp st1Enc.length st2Enc.length glueEnc.length pad idx.x n
    idx.rem slack)
  rw [hOutBDecomp]
  -- Pack ALL unused buffers during the header-read + `kmapP` phase into ONE `packAssn F_pre`!
  obtain ⟨F_pre, hF_pre⟩ := pack_exists
    (Assn.list asgP asgEnc * Assn.free hp 6 *
      Assn.free (hp + 6) st1Enc.length *
      Assn.free (hp + 6 + st1Enc.length) st2Enc.length *
      Assn.free (hp + 6 + st1Enc.length + st2Enc.length) glueEnc.length *
      Assn.free (hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length) pad *
      Assn.free (hp + 6 + outB + idx.x + idx.x) n *
      Assn.free (hp + 6 + outB + idx.x + idx.x + n) idx.rem *
      Assn.free (hp + 6 + outB + idx.x + idx.x + n + idx.rem) slack)
  sep_apply hF_pre
  sep_step; obtain rfl : mS = partStart idx.d.parts 0 := by rw [hmS, h_mS]
  sep_step; obtain rfl : mE = partStart idx.d.parts 1 := by rw [hmE, h_mE]
  sep_step; obtain rfl : n_1 = n := by rw [hn_1, hdSucc]; wr_omega
  sep_step; obtain rfl : sS = partStart stParts 2 := by rw [hsS, h_sS]
  sep_step; obtain rfl : sE = partStart stParts 3 := by rw [hsE, h_sE]
  sep_step; obtain rfl : sitesL_1 = sitesL := by rw [hsitesL_1, hstSucc]; wr_omega
  sep_step; obtain rfl : bcLen_1 = bcLen := by rw [hbcLen_1, h_bcLen]
  sep_step; obtain rfl : outB_1 = outB := by rw [houtB_1]
  sep_step; subst hscr
  sep_step; subst hf0P
  sep_step; subst hf1P
  sep_step; subst hmskP
  have hkmapT : kmapIdx.I.t = idx.I.t := rfl
  have hkmapX : kmapIdx.x = idx.x := rfl
  have hkmapSh : kmapIdx.dr.pc.shift = idx.dr.pc.shift := rfl
  have hkmapIn : (l108OutPlanarInput kmapIdx.dr).enc.length = I107.enc.length := rfl
  sep_step from kmapIdx
  -- Unpack `F_pre` and delegate the rest to `l108Out_tail`!
  sep_apply hF_pre.symm
  refine se_heap_eq
    (by
      simp only [List.prod_cons, List.prod_nil, mul_one, packAssn_eq]
      exact perm_pre_tail)
    (l108Out_tail hraysW hglue idx hw hstP hin107P hdrP hasgP hbcP hhp ?_ ?_)
  · have hCostOk :
        200 + (130 * (idx.dr.pc.nG opL + idx.dr.pc.nG opR) + 220) +
          l108CylRaysWCost st1Enc.length + l108CylRaysWCost st2Enc.length +
          l108OutGlueCost glIdx ≤
        l108OutCost stEnc.length I107.enc.length idx.d.words.length asgEnc.length bcLen := by
      have h1 : (encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 0))).length ≤
          (encodeCylinder (idx.bc.T' opL) (idx.bc.hR' opL) (idx.bc.arcChoice' opL)
            (idx.bc.hN' opL) (idx.bc.P' opL)).length :=
        l108Out_childCyl_length_le (dr := idx.dr) idx.bc opL
      have h2 : (encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 1))).length ≤
          (encodeCylinder (idx.bc.T' opR) (idx.bc.hR' opR) (idx.bc.arcChoice' opR)
            (idx.bc.hN' opR) (idx.bc.P' opR)).length :=
        l108Out_childCyl_length_le (dr := idx.dr) idx.bc opR
      dsimp only [l108OutCost, l108CylRaysWCost, l108OutGlueCost, l108OutGlueRendCost, glIdx,
        st1Enc, st2Enc, vl₁, el₁, vl₂, el₂, bcLen]
      clear * - hnLeDr hsitesLeSt hZ₂LeAsg hnGLeIn107 hBcSum h1 h2
      wr_omega
    have hCostOk' :
        (200 + (130 * (idx.dr.pc.nG opL + idx.dr.pc.nG opR) + 220) +
          l108CylRaysWCost (encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 0))).length +
          l108CylRaysWCost (encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 1))).length +
          l108OutGlueCost glIdx : ℕ) ≤
        l108OutCost (encodeBankedCylinder idx.I.cyl).length (l108OutPlanarInput idx.dr).enc.length
          idx.d.words.length (encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]).length
          idx.bc.childrenWords.length := hCostOk
    have hCostZ : ((200 + (130 * (idx.dr.pc.nG opL + idx.dr.pc.nG opR) + 220) +
          l108CylRaysWCost (encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 0))).length +
          l108CylRaysWCost (encodeBankedCylinder (idx.dr.childCyl idx.bc (toOp 1))).length +
          l108OutGlueCost glIdx : ℕ) : ℤ) ≤
        l108OutCost (encodeBankedCylinder idx.I.cyl).length (l108OutPlanarInput idx.dr).enc.length
          idx.d.words.length (encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]).length
          idx.bc.childrenWords.length := by exact_mod_cast hCostOk'
    change _ ≤ _
    push_cast at hCostZ ⊢
    linarith
  · intro st1E st2E glE v _ _ _ hv1 hv2 hr1 hr2 hgl r
    dsimp only [Spec.withCost, l108OutSpec, Outcome.value]
    refine Assn.le_iSup_of stP ?_
    refine Assn.le_iSup_of in107P ?_
    refine Assn.le_iSup_of drP ?_
    refine Assn.le_iSup_of asgP ?_
    refine Assn.le_iSup_of bcP ?_
    refine Assn.le_iSup_of hp ?_
    refine Assn.le_iSup_of st1E ?_
    refine Assn.le_iSup_of st2E ?_
    refine Assn.le_iSup_of glE ?_
    rw [Assn.pure_of_holds ⟨rfl, hv1, hv2, hr1, hr2, hgl⟩, one_mul]

/-! ## Self-contained Word-RAM module `l108OutMod` -/

/-- Self-contained Word-RAM module for the output step (`l108Out`), with its radial path and glue
helpers under `"l108o:*"` names. -/
def l108OutMod : Module String :=
  ⟨[("l108o:entry", fun i => l108Out (i "l108o:kmap") (i "l108o:raysW") (i "l108o:glue")),
    ("l108o:kmap", fun i => l108OutKmap (i "l108o:match")),
    ("l108o:match", fun _ => l108OutMatchRange),
    ("l108o:raysW", fun i => l108CylRaysW (i "l108o:copy") (i "l108o:raysShift") (i "l108o:raysCopy")),
    ("l108o:raysShift", fun _ => l108CylRaysShift),
    ("l108o:raysCopy", fun i => l108CylRaysCopy (i "l108o:copy")),
    ("l108o:glue", fun i => l108OutGlue (i "l108o:copy") (i "l108o:buildZl") (i "l108o:glueRend")),
    ("l108o:buildZl", fun i => l108OutBuildZl (i "l108o:copy") (i "l108o:mark") (i "l108o:collect")),
    ("l108o:mark", fun _ => l108OutMarkList),
    ("l108o:collect", fun _ => l108OutCollectMask),
    ("l108o:glueRend", fun i => l108OutGlueRend (i "l108o:copy") (i "l108o:findHole")
      (i "l108o:outerCell") (i "l108o:holeCell") (i "l108o:copyOrd")),
    ("l108o:findHole", fun _ => l108OutFindHole),
    ("l108o:outerCell", fun i => l108OutWriteOuterCell (i "l108o:copy")),
    ("l108o:holeCell", fun i => l108OutWriteHoleCell (i "l108o:copy")),
    ("l108o:copyOrd", fun i => l108OutCopyOrdCells (i "l108o:copy")),
    ("l108o:copy", fun _ => copySlice)]⟩

theorem l108OutMod_noRand : l108OutMod.NoRand := by
  unfold l108OutMod; wram_no_rand

theorem l108OutMod_names_nodup : l108OutMod.names.Nodup := by
  fast_names_nodup

/-- When `l108OutMod` is placed in `p`, `"l108o:entry"` meets `l108OutSpec` in time `l108OutCost`.
-/
theorem l108OutMod_meets {w : ℕ} {D : ℕ → ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l108OutMod.Placed p idx) :
    Meets w p (idx "l108o:entry")
      ((l108OutSpec w D).withCost fun I _ =>
        l108OutCost (encodeBankedCylinder I.I.cyl).length
          (l108OutPlanarInput I.dr).enc.length
          I.d.words.length
          (encParts [I.Z₂l, sideWords I.I.S.graph.n I.side]).length
          I.bc.childrenWords.length) := by
  have hcopy := copySlice_meets (w := w) (get_proc hpl "l108o:copy")
  have hmatch := l108OutMatchRange_meets (w := w) (get_proc hpl "l108o:match")
  have hkmap := l108OutKmap_meets (w := w) (D := D) (get_proc hpl "l108o:kmap") hmatch
  have hrShift := l108CylRaysShift_meets (w := w) (get_proc hpl "l108o:raysShift")
  have hrCopy := l108CylRaysCopy_meets (get_proc hpl "l108o:raysCopy") hcopy
  have hraysW := l108CylRaysW_meets (get_proc hpl "l108o:raysW") hcopy hrShift hrCopy
  have hmark := l108OutMarkList_meets (w := w) (get_proc hpl "l108o:mark")
  have hcoll := l108OutCollectMask_meets (w := w) (get_proc hpl "l108o:collect")
  have hzl := l108OutBuildZl_meets (get_proc hpl "l108o:buildZl") hcopy hmark hcoll
  have hfind := l108OutFindHole_meets (w := w) (get_proc hpl "l108o:findHole")
  have houter := l108OutWriteOuterCell_meets (get_proc hpl "l108o:outerCell") hcopy
  have hhole := l108OutWriteHoleCell_meets (get_proc hpl "l108o:holeCell") hcopy
  have hord := l108OutCopyOrdCells_meets (get_proc hpl "l108o:copyOrd") hcopy
  have hgr := l108OutGlueRend_meets (get_proc hpl "l108o:glueRend") hcopy hfind houter hhole hord
  have hglue := l108OutGlue_meets (get_proc hpl "l108o:glue") hcopy hzl hgr
  exact l108Out_meets (get_proc hpl "l108o:entry") hkmap hraysW hglue

end

end MinorDecomp
