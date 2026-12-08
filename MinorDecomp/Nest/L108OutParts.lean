module

public import MinorDecomp.Nest.L108OutGlue
public import MinorDecomp.Nest.Lemma108PasteProg
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue rendition and glue packet builders for `splitEntry`

This file composes the low-level helpers of `L108OutGlue.lean` into three medium-sized Word-RAM
procedures that construct the glue packet `l108GlueRep` in linear time:

* `l108OutBuildZl` (`l108OutBuildZl_meets`): copies `setMask n Z₁` from part `0` of `d.words` into
  scratch `mskP`, marks every vertex of `Z₂l` from part `0` of `asgEnc`, and collects
  `l108OutZl n Z₁ Z₂l`.
* `l108OutGlueRend` (`l108OutGlueRend_meets`): writes the surface rendition words of `l108GlueRend`
  from `S.sites` and `bc.childrenWords`.
* `l108OutGlue` (`l108OutGlue_meets`): writes the 6-part glue packet
  `encParts [Zl, rendW, vl₁, el₁, vl₂, el₂]` directly into `Assn.free dst glueEnc.length`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## Splitting `bc.childrenWords` to expose parts `0 .. 5` simultaneously -/

/-- Expose the first six parts `0 .. 5` of a 10-part `encParts ls` as disjoint `Assn.list` chunks. -/
theorem l108Out_bc_split6 (bcP : ℕ) (ls : List (List ℕ)) (hlen : ls.length = 10) :
    Assn.list bcP (encParts ls) =
      Assn.list bcP ((encParts ls).take (partStart ls 0)) *
      Assn.list (bcP + partStart ls 0) (ls.getD 0 []) *
      Assn.list (bcP + partStart ls 1) (ls.getD 1 []) *
      Assn.list (bcP + partStart ls 2) (ls.getD 2 []) *
      Assn.list (bcP + partStart ls 3) (ls.getD 3 []) *
      Assn.list (bcP + partStart ls 4) (ls.getD 4 []) *
      Assn.list (bcP + partStart ls 5) (ls.getD 5 []) *
      Assn.list (bcP + partStart ls 6) ((encParts ls).drop (partStart ls 6)) := by
  have step : ∀ i, i < ls.length →
      Assn.list (bcP + partStart ls i) ((encParts ls).drop (partStart ls i)) =
        Assn.list (bcP + partStart ls i) (ls.getD i []) *
        Assn.list (bcP + partStart ls (i + 1)) ((encParts ls).drop (partStart ls (i + 1))) := by
    intro i hi
    have hsucc := partStart_succ ls hi
    have hpart : ((encParts ls).drop (partStart ls i)).take (ls.getD i []).length = ls.getD i [] := by
      have h := encParts_part ls hi
      rw [hsucc, Nat.add_sub_cancel_left] at h
      exact h
    conv_lhs => rw [← List.take_append_drop (ls.getD i []).length ((encParts ls).drop (partStart ls i))]
    rw [hpart, List.drop_drop, ← hsucc, Assn.list_append, Nat.add_assoc, ← hsucc]
  have hle0 : partStart ls 0 ≤ (encParts ls).length :=
    le_trans (partStart_mono ls (by wr_omega)) (partStart_length ls).le
  conv_lhs => rw [← List.take_append_drop (partStart ls 0) (encParts ls)]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hle0,
    step 0 (by wr_omega), step 1 (by wr_omega), step 2 (by wr_omega),
    step 3 (by wr_omega), step 4 (by wr_omega), step 5 (by wr_omega)]
  ac_rfl

/-! ## Building `l108OutZl` from `d.words` and `asgEnc` -/

/-- Build `l108OutZl n Z₁ Z₂l` into `dst` using `mskP` (length `n`) as scratch, returning its
length. -/
wram_def l108OutBuildZl (copyP markP collP : ℕ) (drP, asgP, mskP, dst) {
  mS := mem[drP + 1]
  mE := mem[drP + 2]
  n := mE - mS
  z1 := copyP(drP, mS, mskP, 0, n)
  zS := mem[asgP + 1]
  zE := mem[asgP + 2]
  zL := zE - zS
  z2 := markP(asgP + zS, zL, mskP)
  cnt := collP(mskP, n, dst)
  return cnt
}

/-- Logical index for `l108OutBuildZl`. -/
structure L108OutZlIdx where
  drParts : List (List ℕ)
  asgParts : List (List ℕ)
  n : ℕ
  Z₁ : Finset ℕ
  Z₂l : List ℕ

/-- Specification of `l108OutBuildZl`. -/
def l108OutBuildZlSpec (w : ℕ) : Spec L108OutZlIdx where
  pre := fun I args => ⨆ (drP : ℕ) (asgP : ℕ) (mskP : ℕ) (dst : ℕ),
    ⌜args = [drP, asgP, mskP, dst] ∧ 1 < 2 ^ w ∧
      1 ≤ I.drParts.length ∧ I.drParts.getD 0 [] = setMask I.n (I.Z₁ : Set ℕ) ∧
      1 ≤ I.asgParts.length ∧ I.asgParts.getD 0 [] = I.Z₂l ∧
      (∀ z ∈ I.Z₂l, z < I.n) ∧
      drP + (encParts I.drParts).length < 2 ^ w ∧
      asgP + (encParts I.asgParts).length < 2 ^ w ∧
      mskP + I.n < 2 ^ w ∧
      dst + (l108OutZl I.n I.Z₁ I.Z₂l).length < 2 ^ w⌝ *
    Assn.list drP (encParts I.drParts) * Assn.list asgP (encParts I.asgParts) *
    Assn.free mskP I.n * Assn.free dst (l108OutZl I.n I.Z₁ I.Z₂l).length
  post := fun I args v => ⨆ (drP : ℕ) (asgP : ℕ) (mskP : ℕ) (dst : ℕ),
    ⌜args = [drP, asgP, mskP, dst] ∧ v = (l108OutZl I.n I.Z₁ I.Z₂l).length⌝ *
    Assn.list drP (encParts I.drParts) * Assn.list asgP (encParts I.asgParts) *
    Assn.list mskP (l108OutMask I.n I.Z₁ I.Z₂l) * Assn.list dst (l108OutZl I.n I.Z₁ I.Z₂l)

/-- `l108OutBuildZl` meets `l108OutBuildZlSpec` in time `100 * I.n + 60 * I.Z₂l.length + 180`. -/
theorem l108OutBuildZl_meets {w : ℕ} {p : Program} {f copyP markP collP : ℕ}
    (hp : p.procs[f]? = some (l108OutBuildZl copyP markP collP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hmark : Meets w p markP ((l108OutMarkListSpec w).withCost fun ⟨_, _, Z₂l⟩ _ =>
      50 * Z₂l.length + 25))
    (hcoll : Meets w p collP ((l108OutCollectMaskSpec w).withCost fun ⟨n, _, _⟩ _ =>
      60 * n + 25)) :
    Meets w p f ((l108OutBuildZlSpec w).withCost fun I _ =>
      100 * I.n + 60 * I.Z₂l.length + 180) := by
  sep_enter I with hw hdr1 hdr0 hasg1 hasg0 hZlt hdrP hasgP hmskP hdst
  have hdLen : (encParts I.drParts).length = I.drParts.length + 2 + I.drParts.flatten.length := by
    rw [encParts_length, List.length_flatten]
  have haLen : (encParts I.asgParts).length = I.asgParts.length + 2 + I.asgParts.flatten.length := by
    rw [encParts_length, List.length_flatten]
  have hmaskLen : (setMask I.n (I.Z₁ : Set ℕ)).length = I.n := by simp [setMask]
  have h_mS : (encParts I.drParts)[1]'(by wr_omega) = partStart I.drParts 0 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.drParts (by wr_omega)
  have h_mE : (encParts I.drParts)[2]'(by wr_omega) = partStart I.drParts 1 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.drParts (by wr_omega)
  have hdSucc : partStart I.drParts 1 = partStart I.drParts 0 + I.n := by
    rw [partStart_succ I.drParts (by wr_omega), hdr0, hmaskLen]
  have hdEndLe : partStart I.drParts 0 + I.n ≤ (encParts I.drParts).length := by
    rw [← hdSucc]
    exact le_trans (partStart_mono I.drParts (by wr_omega)) (partStart_length I.drParts).le
  have hdSlice : ((encParts I.drParts).drop (partStart I.drParts 0)).take I.n =
      setMask I.n (I.Z₁ : Set ℕ) := by
    have h := encParts_part I.drParts (i := 0) (by wr_omega)
    rw [hdSucc, Nat.add_sub_cancel_left, hdr0] at h
    exact h
  have h_zS : (encParts I.asgParts)[1]'(by wr_omega) = partStart I.asgParts 0 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.asgParts (by wr_omega)
  have h_zE : (encParts I.asgParts)[2]'(by wr_omega) = partStart I.asgParts 1 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.asgParts (by wr_omega)
  have haSucc : partStart I.asgParts 1 = partStart I.asgParts 0 + I.Z₂l.length := by
    rw [partStart_succ I.asgParts (by wr_omega), hasg0]
  have haEndLe : partStart I.asgParts 0 + I.Z₂l.length ≤ (encParts I.asgParts).length := by
    rw [← haSucc]
    exact le_trans (partStart_mono I.asgParts (by wr_omega)) (partStart_length I.asgParts).le
  sep_step
  obtain rfl : mS = partStart I.drParts 0 := by rw [hmS, h_mS]
  sep_step
  obtain rfl : mE = partStart I.drParts 1 := by rw [hmE, h_mE]
  sep_step
  obtain rfl : n = I.n := by rw [hn, hdSucc]; wr_omega
  sep_apply (show Assn.free mskP I.n = Assn.list mskP (List.replicate I.n 0) from rfl)
  sep_step from (encParts I.drParts, List.replicate I.n 0, partStart I.drParts 0, 0, I.n)
  rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil, hdSlice]
  sep_step
  obtain rfl : zS = partStart I.asgParts 0 := by rw [hzS, h_zS]
  sep_step
  obtain rfl : zE = partStart I.asgParts 1 := by rw [hzE, h_zE]
  sep_step
  obtain rfl : zL = I.Z₂l.length := by rw [hzL, haSucc]; wr_omega
  sep_apply (l108Out_assn_split_part asgP I.asgParts (i := 0) (by wr_omega))
  sep_apply (show Assn.list (asgP + partStart I.asgParts 0) (I.asgParts.getD 0 []) =
      Assn.list (asgP + partStart I.asgParts 0) I.Z₂l by rw [hasg0])
  sep_step from (I.n, I.Z₁, I.Z₂l)
  sep_apply (show Assn.list (asgP + partStart I.asgParts 0) I.Z₂l =
      Assn.list (asgP + partStart I.asgParts 0) (I.asgParts.getD 0 []) by rw [hasg0])
  sep_apply (l108Out_assn_split_part asgP I.asgParts (i := 0) (by wr_omega)).symm
  sep_step from (I.n, I.Z₁, I.Z₂l)
  sep_step

/-! ## Building `(l108GlueRend ...).words` -/

/-- Write the glue surface rendition words at `dst` from `S.sites` at `sitesP` (length `sL`) and
`bc.childrenWords` at `bcP`, returning the total words written. -/
wram_def l108OutGlueRend (copyP findHoleP outerCellP holeCellP copyOrdP : ℕ)
    (sitesP, sL, bcP, dst) {
  bS := mem[bcP + 1]
  hS := mem[bcP + 2]
  v1S := mem[bcP + 3]
  v2S := mem[bcP + 4]
  e1S := mem[bcP + 5]
  e2S := mem[bcP + 6]
  e2E := mem[bcP + 7]
  h0 := mem[bcP + hS]
  h1 := mem[bcP + hS + 1]
  bP := bcP + bS
  nF := mem[bP]
  mL := 1 + 4 * nF
  outerF := mem[bP + mL]
  nc := mem[bP + mL + 1]
  cOff := mL + 2
  z1 := copyP(bP, 0, dst, 0, mL)
  mem[dst + mL] := nc + 1
  cur := mL + 1
  d0 := outerCellP(sitesP, sL, outerF, dst + cur)
  cur := cur + d0
  off1 := findHoleP(bP, cOff, h1)
  d1 := holeCellP(bP, off1, bcP + v2S, e1S - v2S, bcP + e2S, e2E - e2S, dst + cur)
  cur := cur + d1
  off0 := findHoleP(bP, cOff, h0)
  d2 := holeCellP(bP, off0, bcP + v1S, v2S - v1S, bcP + e1S, e2S - e1S, dst + cur)
  cur := cur + d2
  d3 := copyOrdP(bP, cOff, nc, h0, h1, dst + cur)
  cur := cur + d3
  return cur
}

/-- Logical index for `l108OutGlueRend`. -/
structure L108OutGlueRendIdx where
  sites : List ℕ
  R : Rendition
  h0 : ℕ
  h1 : ℕ
  hh0 : h0 < R.cells.length
  hh1 : h1 < R.cells.length
  vl₁ : List ℕ
  el₁ : List ℕ
  vl₂ : List ℕ
  el₂ : List ℕ
  bcParts : List (List ℕ)

/-- Output word list produced by `l108OutGlueRend`. -/
def L108OutGlueRendIdx.outWords (I : L108OutGlueRendIdx) : List ℕ :=
  I.R.map.encode ++ [I.R.cells.length + 1] ++
  (l108OuterCell I.sites I.R.outer).encode ++
  (Cell.mk (I.R.cells[I.h1]'I.hh1).ports I.vl₂ I.el₂ (I.R.cells[I.h1]'I.hh1).face).encode ++
  (Cell.mk (I.R.cells[I.h0]'I.hh0).ports I.vl₁ I.el₁ (I.R.cells[I.h0]'I.hh0).face).encode ++
  (l108OutOrdCellsOf I.R.cells I.h0 I.h1).flatMap Cell.encode

/-- Time bound for `l108OutGlueRend`. -/
def l108OutGlueRendCost (I : L108OutGlueRendIdx) : ℕ :=
  160 * (I.R.encode.length + I.sites.length + I.vl₁.length + I.el₁.length +
    I.vl₂.length + I.el₂.length) + 900

/-- Specification of `l108OutGlueRend`. -/
def l108OutGlueRendSpec (w : ℕ) : Spec L108OutGlueRendIdx where
  pre := fun I args => ⨆ (sitesP : ℕ) (bcP : ℕ) (dst : ℕ),
    ⌜args = [sitesP, I.sites.length, bcP, dst] ∧ 1 < 2 ^ w ∧
      I.bcParts.length = 10 ∧
      I.bcParts.getD 0 [] = I.R.encode ∧
      I.bcParts.getD 1 [] = [I.h0, I.h1] ∧
      I.bcParts.getD 2 [] = I.vl₁ ∧
      I.bcParts.getD 3 [] = I.vl₂ ∧
      I.bcParts.getD 4 [] = I.el₁ ∧
      I.bcParts.getD 5 [] = I.el₂ ∧
      sitesP + I.sites.length < 2 ^ w ∧
      bcP + (encParts I.bcParts).length < 2 ^ w ∧
      dst + I.outWords.length < 2 ^ w⌝ *
    Assn.list sitesP I.sites * Assn.list bcP (encParts I.bcParts) *
    Assn.free dst I.outWords.length
  post := fun I args v => ⨆ (sitesP : ℕ) (bcP : ℕ) (dst : ℕ),
    ⌜args = [sitesP, I.sites.length, bcP, dst] ∧ v = I.outWords.length⌝ *
    Assn.list sitesP I.sites * Assn.list bcP (encParts I.bcParts) *
    Assn.list dst I.outWords

/-- Split the output free buffer of `l108OutGlueRend` into its 6 contiguous chunks. -/
private theorem l108Out_glueRend_free_split (dst : ℕ) (mL c0L c1L c2L ordL : ℕ) :
    Assn.free dst (mL + 1 + c0L + c1L + c2L + ordL) =
      Assn.list dst (List.replicate mL 0) *
      (dst + mL ↦ 0) *
      Assn.free (dst + (mL + 1)) c0L *
      Assn.free (dst + (mL + 1 + c0L)) c1L *
      Assn.free (dst + (mL + 1 + c0L + c1L)) c2L *
      Assn.free (dst + (mL + 1 + c0L + c1L + c2L)) ordL := by
  have e1 : ∀ a, Assn.free a 1 = (a ↦ 0) := fun a => by simp [Assn.free]
  rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', e1]
  rfl

/-- Join the 6 written chunks back into `Assn.list dst`. -/
private theorem l108Out_glueRend_list_join (dst : ℕ) (mW c0 c1 c2 ordW : List ℕ) (nc1 : ℕ) :
    Assn.list dst mW * (dst + mW.length ↦ nc1) *
      Assn.list (dst + (mW.length + 1)) c0 *
      Assn.list (dst + (mW.length + 1 + c0.length)) c1 *
      Assn.list (dst + (mW.length + 1 + c0.length + c1.length)) c2 *
      Assn.list (dst + (mW.length + 1 + c0.length + c1.length + c2.length)) ordW =
    Assn.list dst (mW ++ [nc1] ++ c0 ++ c1 ++ c2 ++ ordW) := by
  simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, List.length_append,
    List.length_cons, List.length_nil, mul_one, Nat.zero_add, Nat.add_assoc]

/-- `4 * R.cells.length ≤ R.encode.length` because every cell has encoded length at least 4. -/
private theorem l108Out_four_mul_cells_le (R : Rendition) :
    4 * R.cells.length ≤ R.encode.length := by
  have hlen := l108Out_rend_encode_length R
  have hsum : 4 * R.cells.length ≤ (R.cells.flatMap Cell.encode).length := by
    induction R.cells with
    | nil => simp
    | cons c tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := l108Out_cell_encode_length c
      wr_omega
  wr_omega

/-- The flattened non-vortex cells are no longer than `R.encode`. -/
private theorem l108Out_ordFlat_le_rend (R : Rendition) (h0 h1 : ℕ) :
    ((l108OutOrdCellsOf R.cells h0 h1).flatMap Cell.encode).length ≤ R.encode.length := by
  have hlen := l108Out_rend_encode_length R
  have hsub : ((l108OutOrdCellsOf R.cells h0 h1).flatMap Cell.encode).length ≤
      (R.cells.flatMap Cell.encode).length := by
    unfold l108OutOrdCellsOf
    have hmap : ∀ l : List ℕ,
        ((l.filter (fun k => decide (k ≠ h0 ∧ k ≠ h1))).map
          (fun k => R.cells.getD k ⟨[], [], [], 0⟩) |>.flatMap Cell.encode).length ≤
        (l.map (fun k => R.cells.getD k ⟨[], [], [], 0⟩) |>.flatMap Cell.encode).length := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.filter_cons, List.map_cons, List.flatMap_cons, List.length_append]
        split_ifs
        · simp only [List.map_cons, List.flatMap_cons, List.length_append]; wr_omega
        · wr_omega
    have hfull : (List.range R.cells.length).map (fun k => R.cells.getD k ⟨[], [], [], 0⟩) =
        R.cells := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [List.getElem?_eq_getElem h2]
    have h1 := hmap (List.range R.cells.length)
    rw [hfull] at h1
    exact h1
  wr_omega

/-- Each cell's terminal list has length at most `R.encode.length`. -/
private theorem l108Out_cell_ports_le_rend (R : Rendition) {h : ℕ} (hh : h < R.cells.length) :
    (R.cells[h]'hh).ports.length ≤ R.encode.length := by
  have hf := l108Out_rend_cell_fields R hh
  have hc := l108Out_cell_encode_length (R.cells[h]'hh)
  dsimp only [] at hf
  wr_omega

set_option maxHeartbeats 2000000 in
/-- `l108OutGlueRend` meets `l108OutGlueRendSpec` in time `l108OutGlueRendCost I`. -/
theorem l108OutGlueRend_meets {w : ℕ} {p : Program}
    {f copyP findHoleP outerCellP holeCellP copyOrdP : ℕ}
    (hp : p.procs[f]? = some (l108OutGlueRend copyP findHoleP outerCellP holeCellP copyOrdP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hfind : Meets w p findHoleP ((l108OutFindHoleSpec w).withCost fun ⟨_, h⟩ _ => 70 * h + 25))
    (houter : Meets w p outerCellP ((l108OutWriteOuterCellSpec w).withCost fun ⟨sites, _⟩ _ =>
      42 * sites.length + 120))
    (hhole : Meets w p holeCellP ((l108OutWriteHoleCellSpec w).withCost fun I _ =>
      21 * I.cell.encode.length + 180))
    (hord : Meets w p copyOrdP ((l108OutCopyOrdCellsSpec w).withCost fun ⟨R, h0, h1⟩ _ =>
      21 * ((l108OutOrdCellsOf R.cells h0 h1).flatMap Cell.encode).length +
        120 * R.cells.length + 35)) :
    Meets w p f ((l108OutGlueRendSpec w).withCost fun I _ => l108OutGlueRendCost I) := by
  sep_enter I with hw hbc10 hp0 hp1 hp2 hp3 hp4 hp5 hsites hbcP hdst
  let mL := 1 + 4 * I.R.map.F
  let idxH1 : L108OutHoleCellIdx := ⟨I.R, I.h1, I.hh1, I.vl₂, I.el₂⟩
  let idxH0 : L108OutHoleCellIdx := ⟨I.R, I.h0, I.hh0, I.vl₁, I.el₁⟩
  let c0 := (l108OuterCell I.sites I.R.outer).encode
  let c1 := idxH1.cell.encode
  let c2 := idxH0.cell.encode
  let ordW := (l108OutOrdCellsOf I.R.cells I.h0 I.h1).flatMap Cell.encode
  have hh0lt : I.h0 < I.R.cells.length := I.hh0
  have hh1lt : I.h1 < I.R.cells.length := I.hh1
  have hbcLen : (encParts I.bcParts).length = 12 + I.bcParts.flatten.length := by
    rw [encParts_length, hbc10, List.length_flatten]
  have hmLen : I.R.map.encode.length = mL := surf_encode_length I.R.map
  have hOutEq : I.outWords = I.R.map.encode ++ [I.R.cells.length + 1] ++ c0 ++ c1 ++ c2 ++ ordW := rfl
  have hOutLen : I.outWords.length = mL + 1 + c0.length + c1.length + c2.length + ordW.length := by
    rw [hOutEq]
    simp only [List.length_append, List.length_cons, List.length_nil, hmLen]
  have hc0Def : (l108OuterCell I.sites I.R.outer).encode.length = c0.length := rfl
  have hc1Def : idxH1.cell.encode.length = c1.length := rfl
  have hc2Def : idxH0.cell.encode.length = c2.length := rfl
  have hordDef : ((l108OutOrdCellsOf I.R.cells I.h0 I.h1).flatMap Cell.encode).length = ordW.length := rfl
  have hidx1vl : idxH1.vl.length = I.vl₂.length := rfl
  have hidx1el : idxH1.el.length = I.el₂.length := rfl
  have hidx0vl : idxH0.vl.length = I.vl₁.length := rfl
  have hidx0el : idxH0.el.length = I.el₁.length := rfl
  have hidx1R : idxH1.R.encode.length = I.R.encode.length := rfl
  have hidx0R : idxH0.R.encode.length = I.R.encode.length := rfl
  -- Read header starts of `encParts I.bcParts`
  have hs0 : (encParts I.bcParts)[1]'(by wr_omega) = partStart I.bcParts 0 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.bcParts (by wr_omega)
  have hs1 : (encParts I.bcParts)[2]'(by wr_omega) = partStart I.bcParts 1 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.bcParts (by wr_omega)
  have hs2 : (encParts I.bcParts)[3]'(by wr_omega) = partStart I.bcParts 2 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.bcParts (by wr_omega)
  have hs3 : (encParts I.bcParts)[4]'(by wr_omega) = partStart I.bcParts 3 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.bcParts (by wr_omega)
  have hs4 : (encParts I.bcParts)[5]'(by wr_omega) = partStart I.bcParts 4 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.bcParts (by wr_omega)
  have hs5 : (encParts I.bcParts)[6]'(by wr_omega) = partStart I.bcParts 5 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.bcParts (by wr_omega)
  have hs6 : (encParts I.bcParts)[7]'(by wr_omega) = partStart I.bcParts 6 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.bcParts (by wr_omega)
  have hsucc0 : partStart I.bcParts 1 = partStart I.bcParts 0 + I.R.encode.length := by
    rw [partStart_succ I.bcParts (by wr_omega), hp0]
  have hsucc1 : partStart I.bcParts 2 = partStart I.bcParts 1 + 2 := by
    rw [partStart_succ I.bcParts (by wr_omega), hp1]; rfl
  have hsucc2 : partStart I.bcParts 3 = partStart I.bcParts 2 + I.vl₁.length := by
    rw [partStart_succ I.bcParts (by wr_omega), hp2]
  have hsucc3 : partStart I.bcParts 4 = partStart I.bcParts 3 + I.vl₂.length := by
    rw [partStart_succ I.bcParts (by wr_omega), hp3]
  have hsucc4 : partStart I.bcParts 5 = partStart I.bcParts 4 + I.el₁.length := by
    rw [partStart_succ I.bcParts (by wr_omega), hp4]
  have hsucc5 : partStart I.bcParts 6 = partStart I.bcParts 5 + I.el₂.length := by
    rw [partStart_succ I.bcParts (by wr_omega), hp5]
  have hle6 : partStart I.bcParts 6 ≤ (encParts I.bcParts).length :=
    le_trans (partStart_mono I.bcParts (by wr_omega)) (partStart_length I.bcParts).le
  have hhdr := l108Out_rend_header I.R
  have hFread : I.R.encode[0]'(by rw [l108Out_rend_encode_length]; wr_omega) = I.R.map.F :=
    l108Out_rend_encode_getElem_F I.R
  have hRlen := l108Out_rend_encode_length I.R
  have h4nc := l108Out_four_mul_cells_le I.R
  have hordLe := l108Out_ordFlat_le_rend I.R I.h0 I.h1
  have hpL1 := l108Out_cell_ports_le_rend I.R I.hh1
  have hpL0 := l108Out_cell_ports_le_rend I.R I.hh0
  have hc1Len : c1.length = 4 + (I.R.cells[I.h1]'I.hh1).ports.length + I.vl₂.length + I.el₂.length :=
    l108Out_cell_encode_length idxH1.cell
  have hc2Len : c2.length = 4 + (I.R.cells[I.h0]'I.hh0).ports.length + I.vl₁.length + I.el₁.length :=
    l108Out_cell_encode_length idxH0.cell
  have hc0Len : c0.length = 4 + I.sites.length + I.sites.length := by
    dsimp only [c0]; rw [l108Out_cell_encode_length]; simp [l108OuterCell]
  -- Step 1: read all 7 part starts from `encParts I.bcParts`
  sep_step; obtain rfl : bS = partStart I.bcParts 0 := by rw [hbS, hs0]
  sep_step; obtain rfl : hS = partStart I.bcParts 1 := by rw [hhS, hs1]
  sep_step; obtain rfl : v1S = partStart I.bcParts 2 := by rw [hv1S, hs2]
  sep_step; obtain rfl : v2S = partStart I.bcParts 3 := by rw [hv2S, hs3]
  sep_step; obtain rfl : e1S = partStart I.bcParts 4 := by rw [he1S, hs4]
  sep_step; obtain rfl : e2S = partStart I.bcParts 5 := by rw [he2S, hs5]
  sep_step; obtain rfl : e2E = partStart I.bcParts 6 := by rw [he2E, hs6]
  -- Expose parts 0 .. 5 of `bcE`
  sep_apply (l108Out_bc_split6 bcP I.bcParts hbc10)
  rw [hp0, hp1, hp2, hp3, hp4, hp5]
  -- Read h0, h1, bP, nF, mL, outerF, nc, cOff
  sep_step
  obtain rfl : h0 = I.h0 := hh0
  sep_step
  obtain rfl : h1 = I.h1 := hh1
  sep_step
  sep_step
  obtain rfl : nF = I.R.map.F := by rw [hnF]; exact hFread
  sep_step
  sep_step
  obtain rfl : outerF = I.R.outer := by rw [houterF]; convert hhdr.2.1 using 2; wr_omega
  sep_step
  obtain rfl : nc = I.R.cells.length := by rw [hnc]; convert hhdr.2.2 using 2; wr_omega
  sep_step
  -- Split output free buffer into the 6 chunks
  sep_apply (show Assn.free dst I.outWords.length =
      Assn.free dst (mL + 1 + c0.length + c1.length + c2.length + ordW.length) by rw [hOutLen])
  sep_apply (l108Out_glueRend_free_split dst mL c0.length c1.length c2.length ordW.length)
  -- Copy map
  have hmL_def : mL = 1 + 4 * I.R.map.F := rfl
  sep_step from (I.R.encode, List.replicate mL 0, 0, 0, mL)
  rw [List.take_zero, List.nil_append, List.drop_zero, Nat.zero_add, List.drop_replicate,
    Nat.sub_self, List.replicate_zero, List.append_nil, hhdr.1]
  sep_step
  sep_step
  -- Outer cell
  sep_step from (I.sites, I.R.outer)
  sep_step
  obtain rfl : cur = mL + 1 + c0.length := by rw [hcur]; wr_omega
  -- Hole 2 (h1, vl₂, el₂)
  sep_step from (I.R, I.h1)
  sep_step from idxH1
  sep_step
  obtain rfl : cur = mL + 1 + c0.length + c1.length := by rw [hcur_1]; wr_omega
  -- Hole 1 (h0, vl₁, el₁)
  sep_step from (I.R, I.h0)
  sep_step from idxH0
  sep_step
  obtain rfl : cur = mL + 1 + c0.length + c1.length + c2.length := by rw [hcur_2]; wr_omega
  -- Non-vortex cells
  sep_step from (I.R, I.h0, I.h1)
  sep_step
  -- Rejoin output chunks & `encParts I.bcParts`
  have hJoin := l108Out_glueRend_list_join dst I.R.map.encode c0 c1 c2 ordW (I.R.cells.length + 1)
  rw [hmLen, ← hOutEq] at hJoin
  sep_apply hJoin
  subst hbP
  sep_apply (congrArg (Assn.list (bcP + partStart I.bcParts 0)) hp0.symm :
      Assn.list (bcP + partStart I.bcParts 0) I.R.encode =
      Assn.list (bcP + partStart I.bcParts 0) (I.bcParts.getD 0 []))
  sep_apply (congrArg (Assn.list (bcP + partStart I.bcParts 1)) hp1.symm :
      Assn.list (bcP + partStart I.bcParts 1) [I.h0, I.h1] =
      Assn.list (bcP + partStart I.bcParts 1) (I.bcParts.getD 1 []))
  sep_apply (congrArg (Assn.list (bcP + partStart I.bcParts 2)) hp2.symm :
      Assn.list (bcP + partStart I.bcParts 2) idxH0.vl =
      Assn.list (bcP + partStart I.bcParts 2) (I.bcParts.getD 2 []))
  sep_apply (congrArg (Assn.list (bcP + partStart I.bcParts 3)) hp3.symm :
      Assn.list (bcP + partStart I.bcParts 3) idxH1.vl =
      Assn.list (bcP + partStart I.bcParts 3) (I.bcParts.getD 3 []))
  sep_apply (congrArg (Assn.list (bcP + partStart I.bcParts 4)) hp4.symm :
      Assn.list (bcP + partStart I.bcParts 4) idxH0.el =
      Assn.list (bcP + partStart I.bcParts 4) (I.bcParts.getD 4 []))
  sep_apply (congrArg (Assn.list (bcP + partStart I.bcParts 5)) hp5.symm :
      Assn.list (bcP + partStart I.bcParts 5) idxH1.el =
      Assn.list (bcP + partStart I.bcParts 5) (I.bcParts.getD 5 []))
  sep_apply (l108Out_bc_split6 bcP I.bcParts hbc10).symm
  sep_step
  -- Cost bound
  dsimp only [l108OutGlueRendCost]
  clear * - hRlen h4nc hordLe hpL1 hpL0 hc1Len hc2Len hc1Def hc2Def hh0lt hh1lt hmL_def
  wr_omega

/-! ## Building the 6-part glue packet `encParts [Zl, rendW, vl₁, el₁, vl₂, el₂]` -/

/-- Write the 6-part glue `encParts [Zl, rendW, vl₁, el₁, vl₂, el₂]` at `dst`, using `mskP`
(length `n`) as scratch, returning the total glue length. -/
wram_def l108OutGlue (copyP buildZlP glueRendP : ℕ) (stP, drP, asgP, bcP, mskP, dst) {
  mem[dst] := 6
  mem[dst + 1] := 8
  cur := 8
  zL := buildZlP(drP, asgP, mskP, dst + cur)
  cur := cur + zL
  mem[dst + 2] := cur
  sS := mem[stP + 3]
  sE := mem[stP + 4]
  rL := glueRendP(stP + sS, sE - sS, bcP, dst + cur)
  cur := cur + rL
  mem[dst + 3] := cur
  v1S := mem[bcP + 3]
  v2S := mem[bcP + 4]
  e1S := mem[bcP + 5]
  e2S := mem[bcP + 6]
  e2E := mem[bcP + 7]
  v1L := v2S - v1S
  z1 := copyP(bcP, v1S, dst + cur, 0, v1L)
  cur := cur + v1L
  mem[dst + 4] := cur
  e1L := e2S - e1S
  z2 := copyP(bcP, e1S, dst + cur, 0, e1L)
  cur := cur + e1L
  mem[dst + 5] := cur
  v2L := e1S - v2S
  z3 := copyP(bcP, v2S, dst + cur, 0, v2L)
  cur := cur + v2L
  mem[dst + 6] := cur
  e2L := e2E - e2S
  z4 := copyP(bcP, e2S, dst + cur, 0, e2L)
  cur := cur + e2L
  mem[dst + 7] := cur
  return cur
}

/-- Logical index for `l108OutGlue`. -/
structure L108OutGlueIdx where
  stParts : List (List ℕ)
  zl : L108OutZlIdx
  gr : L108OutGlueRendIdx

/-- Output 6-part glue packet written by `l108OutGlue`. -/
def L108OutGlueIdx.glueWords (I : L108OutGlueIdx) : List ℕ :=
  encParts [l108OutZl I.zl.n I.zl.Z₁ I.zl.Z₂l, I.gr.outWords, I.gr.vl₁, I.gr.el₁, I.gr.vl₂, I.gr.el₂]

/-- Time bound for `l108OutGlue`. -/
def l108OutGlueCost (I : L108OutGlueIdx) : ℕ :=
  100 * I.zl.n + 60 * I.zl.Z₂l.length + l108OutGlueRendCost I.gr +
    21 * (I.gr.vl₁.length + I.gr.el₁.length + I.gr.vl₂.length + I.gr.el₂.length) + 450

/-- Specification of `l108OutGlue`. -/
def l108OutGlueSpec (w : ℕ) : Spec L108OutGlueIdx where
  pre := fun I args => ⨆ (stP : ℕ) (drP : ℕ) (asgP : ℕ) (bcP : ℕ) (mskP : ℕ) (dst : ℕ),
    ⌜args = [stP, drP, asgP, bcP, mskP, dst] ∧ 1 < 2 ^ w ∧
      3 ≤ I.stParts.length ∧ I.stParts.getD 2 [] = I.gr.sites ∧
      1 ≤ I.zl.drParts.length ∧ I.zl.drParts.getD 0 [] = setMask I.zl.n (I.zl.Z₁ : Set ℕ) ∧
      1 ≤ I.zl.asgParts.length ∧ I.zl.asgParts.getD 0 [] = I.zl.Z₂l ∧
      (∀ z ∈ I.zl.Z₂l, z < I.zl.n) ∧
      I.gr.bcParts.length = 10 ∧
      I.gr.bcParts.getD 0 [] = I.gr.R.encode ∧
      I.gr.bcParts.getD 1 [] = [I.gr.h0, I.gr.h1] ∧
      I.gr.bcParts.getD 2 [] = I.gr.vl₁ ∧
      I.gr.bcParts.getD 3 [] = I.gr.vl₂ ∧
      I.gr.bcParts.getD 4 [] = I.gr.el₁ ∧
      I.gr.bcParts.getD 5 [] = I.gr.el₂ ∧
      stP + (encParts I.stParts).length < 2 ^ w ∧
      drP + (encParts I.zl.drParts).length < 2 ^ w ∧
      asgP + (encParts I.zl.asgParts).length < 2 ^ w ∧
      bcP + (encParts I.gr.bcParts).length < 2 ^ w ∧
      mskP + I.zl.n < 2 ^ w ∧
      dst + I.glueWords.length < 2 ^ w⌝ *
    Assn.list stP (encParts I.stParts) *
    Assn.list drP (encParts I.zl.drParts) *
    Assn.list asgP (encParts I.zl.asgParts) *
    Assn.list bcP (encParts I.gr.bcParts) *
    Assn.free mskP I.zl.n *
    Assn.free dst I.glueWords.length
  post := fun I args v => ⨆ (stP : ℕ) (drP : ℕ) (asgP : ℕ) (bcP : ℕ) (mskP : ℕ) (dst : ℕ),
    ⌜args = [stP, drP, asgP, bcP, mskP, dst] ∧ v = I.glueWords.length⌝ *
    Assn.list stP (encParts I.stParts) *
    Assn.list drP (encParts I.zl.drParts) *
    Assn.list asgP (encParts I.zl.asgParts) *
    Assn.list bcP (encParts I.gr.bcParts) *
    Assn.list mskP (l108OutMask I.zl.n I.zl.Z₁ I.zl.Z₂l) *
    Assn.list dst I.glueWords

/-- Split the output free buffer of `l108OutGlue` into its 8 header cells and 6 part buffers. -/
private theorem l108Out_glue_free_split (dst l0 l1 l2 l3 l4 l5 : ℕ) :
    Assn.free dst (8 + l0 + l1 + l2 + l3 + l4 + l5) =
      (dst ↦ 0) * (dst + 1 ↦ 0) * (dst + 2 ↦ 0) * (dst + 3 ↦ 0) *
      (dst + 4 ↦ 0) * (dst + 5 ↦ 0) * (dst + 6 ↦ 0) * (dst + 7 ↦ 0) *
      Assn.free (dst + 8) l0 *
      Assn.free (dst + (8 + l0)) l1 *
      Assn.list (dst + (8 + l0 + l1)) (List.replicate l2 0) *
      Assn.list (dst + (8 + l0 + l1 + l2)) (List.replicate l3 0) *
      Assn.list (dst + (8 + l0 + l1 + l2 + l3)) (List.replicate l4 0) *
      Assn.list (dst + (8 + l0 + l1 + l2 + l3 + l4)) (List.replicate l5 0) := by
  have e1 : ∀ a, Assn.free a 1 = (a ↦ 0) := fun a => by simp [Assn.free]
  rw [show 8 + l0 + l1 + l2 + l3 + l4 + l5 =
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + l0 + l1 + l2 + l3 + l4 + l5 by wr_omega]
  simp only [Assn.free_add', e1]
  simp only [show dst + (1 + 1) = dst + 2 by wr_omega,
    show dst + (1 + 1 + 1) = dst + 3 by wr_omega,
    show dst + (1 + 1 + 1 + 1) = dst + 4 by wr_omega,
    show dst + (1 + 1 + 1 + 1 + 1) = dst + 5 by wr_omega,
    show dst + (1 + 1 + 1 + 1 + 1 + 1) = dst + 6 by wr_omega,
    show dst + (1 + 1 + 1 + 1 + 1 + 1 + 1) = dst + 7 by wr_omega,
    show dst + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = dst + 8 by wr_omega,
    show dst + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + l0) = dst + (8 + l0) by wr_omega,
    show dst + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + l0 + l1) = dst + (8 + l0 + l1) by wr_omega,
    show dst + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + l0 + l1 + l2) = dst + (8 + l0 + l1 + l2) by wr_omega,
    show dst + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + l0 + l1 + l2 + l3) =
      dst + (8 + l0 + l1 + l2 + l3) by wr_omega,
    show dst + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + l0 + l1 + l2 + l3 + l4) =
      dst + (8 + l0 + l1 + l2 + l3 + l4) by wr_omega]
  rfl

/-- Rejoin the 8 header cells and 6 parts into `Assn.list dst (encParts [a, b, c, d, e, f])`. -/
private theorem l108Out_glue_list_join (dst : ℕ) (a b c d e f : List ℕ) :
    (dst ↦ 6) * (dst + 1 ↦ 8) * (dst + 2 ↦ 8 + a.length) *
      (dst + 3 ↦ 8 + a.length + b.length) *
      (dst + 4 ↦ 8 + a.length + b.length + c.length) *
      (dst + 5 ↦ 8 + a.length + b.length + c.length + d.length) *
      (dst + 6 ↦ 8 + a.length + b.length + c.length + d.length + e.length) *
      (dst + 7 ↦ 8 + a.length + b.length + c.length + d.length + e.length + f.length) *
      Assn.list (dst + 8) a *
      Assn.list (dst + (8 + a.length)) b *
      Assn.list (dst + (8 + a.length + b.length)) c *
      Assn.list (dst + (8 + a.length + b.length + c.length)) d *
      Assn.list (dst + (8 + a.length + b.length + c.length + d.length)) e *
      Assn.list (dst + (8 + a.length + b.length + c.length + d.length + e.length)) f =
    Assn.list dst (encParts [a, b, c, d, e, f]) := by
  rw [l108_encParts6]
  simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, List.length_cons, List.length_nil,
    mul_one, Nat.zero_add]
  have e2 : dst + 1 + 1 = dst + 2 := by wr_omega
  have e3 : dst + 1 + 1 + 1 = dst + 3 := by wr_omega
  have e4 : dst + 1 + 1 + 1 + 1 = dst + 4 := by wr_omega
  have e5 : dst + 1 + 1 + 1 + 1 + 1 = dst + 5 := by wr_omega
  have e6 : dst + 1 + 1 + 1 + 1 + 1 + 1 = dst + 6 := by wr_omega
  have e7 : dst + 1 + 1 + 1 + 1 + 1 + 1 + 1 = dst + 7 := by wr_omega
  have e8 : dst + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = dst + 8 := by wr_omega
  rw [e2, e3, e4, e5, e6, e7, e8]
  simp only [Nat.add_assoc]
  ac_rfl

set_option maxHeartbeats 2000000 in
/-- `l108OutGlue` meets `l108OutGlueSpec` in time `l108OutGlueCost I`. -/
theorem l108OutGlue_meets {w : ℕ} {p : Program} {f copyP buildZlP glueRendP : ℕ}
    (hp : p.procs[f]? = some (l108OutGlue copyP buildZlP glueRendP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hzl : Meets w p buildZlP ((l108OutBuildZlSpec w).withCost fun I _ =>
      100 * I.n + 60 * I.Z₂l.length + 180))
    (hgr : Meets w p glueRendP ((l108OutGlueRendSpec w).withCost fun I _ =>
      l108OutGlueRendCost I)) :
    Meets w p f ((l108OutGlueSpec w).withCost fun I _ => l108OutGlueCost I) := by
  sep_enter I with hw hst3 hst2 hdr1 hdr0 hasg1 hasg0 hZlt hbc10 hp0 hp1 hp2 hp3 hp4 hp5
    hstP hdrP hasgP hbcP hmskP hdst
  let Zl := l108OutZl I.zl.n I.zl.Z₁ I.zl.Z₂l
  let RW := I.gr.outWords
  have hstLen : (encParts I.stParts).length = I.stParts.length + 2 + I.stParts.flatten.length := by
    rw [encParts_length, List.length_flatten]
  have hbcLen : (encParts I.gr.bcParts).length = 12 + I.gr.bcParts.flatten.length := by
    rw [encParts_length, hbc10, List.length_flatten]
  have hglLen : I.glueWords.length =
      8 + Zl.length + RW.length + I.gr.vl₁.length + I.gr.el₁.length +
        I.gr.vl₂.length + I.gr.el₂.length := by
    dsimp only [L108OutGlueIdx.glueWords, Zl, RW]
    rw [encParts_length]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    wr_omega
  have hZlLen : (l108OutZl I.zl.n I.zl.Z₁ I.zl.Z₂l).length = Zl.length := rfl
  have hRWLen : I.gr.outWords.length = RW.length := rfl
  -- Read `S.sites` bounds in `encParts I.stParts`
  have h_sS : (encParts I.stParts)[3]'(by wr_omega) = partStart I.stParts 2 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.stParts (by wr_omega)
  have h_sE : (encParts I.stParts)[4]'(by wr_omega) = partStart I.stParts 3 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.stParts (by wr_omega)
  have hstSucc : partStart I.stParts 3 = partStart I.stParts 2 + I.gr.sites.length := by
    rw [partStart_succ I.stParts (by wr_omega), hst2]
  have hstEndLe : partStart I.stParts 2 + I.gr.sites.length ≤ (encParts I.stParts).length := by
    rw [← hstSucc]
    exact le_trans (partStart_mono I.stParts (by wr_omega)) (partStart_length I.stParts).le
  -- Read `vl₁, vl₂, el₁, el₂` starts in `encParts I.gr.bcParts`
  have h_v1S : (encParts I.gr.bcParts)[3]'(by wr_omega) = partStart I.gr.bcParts 2 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.gr.bcParts (by wr_omega)
  have h_v2S : (encParts I.gr.bcParts)[4]'(by wr_omega) = partStart I.gr.bcParts 3 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.gr.bcParts (by wr_omega)
  have h_e1S : (encParts I.gr.bcParts)[5]'(by wr_omega) = partStart I.gr.bcParts 4 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.gr.bcParts (by wr_omega)
  have h_e2S : (encParts I.gr.bcParts)[6]'(by wr_omega) = partStart I.gr.bcParts 5 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.gr.bcParts (by wr_omega)
  have h_e2E : (encParts I.gr.bcParts)[7]'(by wr_omega) = partStart I.gr.bcParts 6 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start I.gr.bcParts (by wr_omega)
  have hbcS2 : partStart I.gr.bcParts 3 = partStart I.gr.bcParts 2 + I.gr.vl₁.length := by
    rw [partStart_succ I.gr.bcParts (by wr_omega), hp2]
  have hbcS3 : partStart I.gr.bcParts 4 = partStart I.gr.bcParts 3 + I.gr.vl₂.length := by
    rw [partStart_succ I.gr.bcParts (by wr_omega), hp3]
  have hbcS4 : partStart I.gr.bcParts 5 = partStart I.gr.bcParts 4 + I.gr.el₁.length := by
    rw [partStart_succ I.gr.bcParts (by wr_omega), hp4]
  have hbcS5 : partStart I.gr.bcParts 6 = partStart I.gr.bcParts 5 + I.gr.el₂.length := by
    rw [partStart_succ I.gr.bcParts (by wr_omega), hp5]
  have hbcEnd6 : partStart I.gr.bcParts 6 ≤ (encParts I.gr.bcParts).length :=
    le_trans (partStart_mono I.gr.bcParts (by wr_omega)) (partStart_length I.gr.bcParts).le
  have hSl2 : ((encParts I.gr.bcParts).drop (partStart I.gr.bcParts 2)).take I.gr.vl₁.length = I.gr.vl₁ := by
    have h := encParts_part I.gr.bcParts (i := 2) (by wr_omega)
    rw [hbcS2, Nat.add_sub_cancel_left, hp2] at h; exact h
  have hSl3 : ((encParts I.gr.bcParts).drop (partStart I.gr.bcParts 3)).take I.gr.vl₂.length = I.gr.vl₂ := by
    have h := encParts_part I.gr.bcParts (i := 3) (by wr_omega)
    rw [hbcS3, Nat.add_sub_cancel_left, hp3] at h; exact h
  have hSl4 : ((encParts I.gr.bcParts).drop (partStart I.gr.bcParts 4)).take I.gr.el₁.length = I.gr.el₁ := by
    have h := encParts_part I.gr.bcParts (i := 4) (by wr_omega)
    rw [hbcS4, Nat.add_sub_cancel_left, hp4] at h; exact h
  have hSl5 : ((encParts I.gr.bcParts).drop (partStart I.gr.bcParts 5)).take I.gr.el₂.length = I.gr.el₂ := by
    have h := encParts_part I.gr.bcParts (i := 5) (by wr_omega)
    rw [hbcS5, Nat.add_sub_cancel_left, hp5] at h; exact h
  -- Split output buffer
  sep_apply (show Assn.free dst I.glueWords.length =
      Assn.free dst (8 + Zl.length + RW.length + I.gr.vl₁.length + I.gr.el₁.length +
        I.gr.vl₂.length + I.gr.el₂.length) by rw [hglLen])
  sep_apply (l108Out_glue_free_split dst Zl.length RW.length I.gr.vl₁.length I.gr.el₁.length
    I.gr.vl₂.length I.gr.el₂.length)
  -- Header words 0, 1 + part 0 (Zl)
  sep_step
  sep_step
  sep_step
  sep_step from I.zl
  subst hzL
  sep_step
  obtain rfl : cur = 8 + Zl.length := by rw [hcur]
  sep_step
  -- Part 1 (glueRend)
  sep_step; obtain rfl : sS = partStart I.stParts 2 := by rw [hsS, h_sS]
  sep_step; obtain rfl : sE = partStart I.stParts 3 := by rw [hsE, h_sE]
  sep_apply (l108Out_assn_split_part stP I.stParts (i := 2) (by wr_omega))
  sep_apply (show Assn.list (stP + partStart I.stParts 2) (I.stParts.getD 2 []) =
      Assn.list (stP + partStart I.stParts 2) I.gr.sites by rw [hst2])
  sep_step from I.gr
  subst hrL
  sep_apply (show Assn.list (stP + partStart I.stParts 2) I.gr.sites =
      Assn.list (stP + partStart I.stParts 2) (I.stParts.getD 2 []) by rw [hst2])
  sep_apply (l108Out_assn_split_part stP I.stParts (i := 2) (by wr_omega)).symm
  sep_step
  obtain rfl : cur = 8 + Zl.length + RW.length := by rw [hcur_1]
  sep_step
  -- Read `encParts I.gr.bcParts` part starts for parts 2..5
  sep_step; obtain rfl : v1S = partStart I.gr.bcParts 2 := by rw [hv1S, h_v1S]
  sep_step; obtain rfl : v2S = partStart I.gr.bcParts 3 := by rw [hv2S, h_v2S]
  sep_step; obtain rfl : e1S = partStart I.gr.bcParts 4 := by rw [he1S, h_e1S]
  sep_step; obtain rfl : e2S = partStart I.gr.bcParts 5 := by rw [he2S, h_e2S]
  sep_step; obtain rfl : e2E = partStart I.gr.bcParts 6 := by rw [he2E, h_e2E]
  -- Part 2 (`vl₁`)
  sep_step
  obtain rfl : v1L = I.gr.vl₁.length := by rw [hv1L, hbcS2]; wr_omega
  sep_step from (encParts I.gr.bcParts, List.replicate I.gr.vl₁.length 0,
    partStart I.gr.bcParts 2, 0, I.gr.vl₁.length)
  rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil, hSl2]
  sep_step
  obtain rfl : cur = 8 + Zl.length + RW.length + I.gr.vl₁.length := by rw [hcur_2]
  sep_step
  -- Part 3 (`el₁`)
  sep_step
  obtain rfl : e1L = I.gr.el₁.length := by rw [he1L, hbcS4]; wr_omega
  sep_step from (encParts I.gr.bcParts, List.replicate I.gr.el₁.length 0,
    partStart I.gr.bcParts 4, 0, I.gr.el₁.length)
  rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil, hSl4]
  sep_step
  obtain rfl : cur = 8 + Zl.length + RW.length + I.gr.vl₁.length + I.gr.el₁.length := by
    rw [hcur_3]
  sep_step
  -- Part 4 (`vl₂`)
  sep_step
  obtain rfl : v2L = I.gr.vl₂.length := by rw [hv2L, hbcS3]; wr_omega
  sep_step from (encParts I.gr.bcParts, List.replicate I.gr.vl₂.length 0,
    partStart I.gr.bcParts 3, 0, I.gr.vl₂.length)
  rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil, hSl3]
  sep_step
  obtain rfl : cur = 8 + Zl.length + RW.length + I.gr.vl₁.length + I.gr.el₁.length +
      I.gr.vl₂.length := by rw [hcur_4]
  sep_step
  -- Part 5 (`el₂`)
  sep_step
  obtain rfl : e2L = I.gr.el₂.length := by rw [he2L, hbcS5]; wr_omega
  sep_step from (encParts I.gr.bcParts, List.replicate I.gr.el₂.length 0,
    partStart I.gr.bcParts 5, 0, I.gr.el₂.length)
  rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil, hSl5]
  sep_step
  obtain rfl : cur = 8 + Zl.length + RW.length + I.gr.vl₁.length + I.gr.el₁.length +
      I.gr.vl₂.length + I.gr.el₂.length := by rw [hcur_5]
  sep_step
  -- Rejoin all 8 header cells + 6 parts into `Assn.list dst I.glueWords`
  sep_apply (l108Out_glue_list_join dst Zl RW I.gr.vl₁ I.gr.el₁ I.gr.vl₂ I.gr.el₂)
  sep_step
  dsimp only [l108OutGlueCost]
  wr_omega

end

end MinorDecomp
