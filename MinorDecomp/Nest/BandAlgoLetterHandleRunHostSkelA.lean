/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPrims
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSize
public import MinorDecomp.Nest.BandAlgoPasteTwo
import MinorDecomp.Nest.BandAlgoGlueHostLists
import MinorDecomp.Nest.BandAlgoLetterCrossRunHostSkel
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Handle Skeleton Endpoint Extractor and Map Builder (`BandAlgoLetterHandleRunHostSkelA`)

Two small Stage (e) procedures for the handle host skeleton `B_host`:
1. `lhRunHostEnds8` (2 calls to `lhRunHostEnds4`): reads the 8 chord `(pNds, lNds)` entries from
   the 48-word chord descriptor table `pChD` and writes the 16 chord endpoints into `pEnds[0..15]`.
2. `lhRunHostSkelMap` (3 calls: `lhRunHostWriteT1`, `lhRunHostWriteVCls`, `bandBuildSkelMain`):
   builds the encoded handle host skeleton `B_host.encode` at `pBOut`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunHostEnds8` (2 calls) -/

/-- Input record for `lhRunHostEnds8`. -/
structure LhRunHostEnds8In where
  chD : List ℕ
  w1Nds : List ℕ
  w2Nds : List ℕ
  w3Nds : List ℕ
  w4Nds : List ℕ
  sa1Nds : List ℕ
  sa2Nds : List ℕ
  sb1Nds : List ℕ
  sb2Nds : List ℕ
  pChD : ℕ
  pW1N : ℕ
  pW2N : ℕ
  pW3N : ℕ
  pW4N : ℕ
  pSA1N : ℕ
  pSA2N : ℕ
  pSB1N : ℕ
  pSB2N : ℕ
  pEnds : ℕ

/-- The 16-word endpoint list extracted by `lhRunHostEnds8`. -/
def LhRunHostEnds8In.ends (x : LhRunHostEnds8In) : List ℕ :=
  [x.w1Nds.getD 0 0, x.w1Nds.getLastD 0, x.w2Nds.getD 0 0, x.w2Nds.getLastD 0,
   x.w3Nds.getD 0 0, x.w3Nds.getLastD 0, x.w4Nds.getD 0 0, x.w4Nds.getLastD 0,
   x.sa1Nds.getD 0 0, x.sa1Nds.getLastD 0, x.sa2Nds.getD 0 0, x.sa2Nds.getLastD 0,
   x.sb1Nds.getD 0 0, x.sb1Nds.getLastD 0, x.sb2Nds.getD 0 0, x.sb2Nds.getLastD 0]

/-- Descriptor agreement for `lhRunHostEnds8`. -/
def LhRunHostEnds8In.ChDOk (x : LhRunHostEnds8In) : Prop :=
  x.chD.length = 48 ∧
  x.chD.getD 3 0 = x.w1Nds.length ∧ x.chD.getD 5 0 = x.pW1N ∧
  x.chD.getD 9 0 = x.w2Nds.length ∧ x.chD.getD 11 0 = x.pW2N ∧
  x.chD.getD 15 0 = x.w3Nds.length ∧ x.chD.getD 17 0 = x.pW3N ∧
  x.chD.getD 21 0 = x.w4Nds.length ∧ x.chD.getD 23 0 = x.pW4N ∧
  x.chD.getD 27 0 = x.sa1Nds.length ∧ x.chD.getD 29 0 = x.pSA1N ∧
  x.chD.getD 33 0 = x.sa2Nds.length ∧ x.chD.getD 35 0 = x.pSA2N ∧
  x.chD.getD 39 0 = x.sb1Nds.length ∧ x.chD.getD 41 0 = x.pSB1N ∧
  x.chD.getD 45 0 = x.sb2Nds.length ∧ x.chD.getD 47 0 = x.pSB2N

/-- Read the 8 chord `(pNds, lNds)` entries from `pChD` and write their 16 endpoints to `pEnds`. -/
wram_def lhRunHostEnds8 (ends4 : ℕ) (pChD, pEnds) {
  l1 := mem[pChD + 3];  p1 := mem[pChD + 5]
  l2 := mem[pChD + 9];  p2 := mem[pChD + 11]
  l3 := mem[pChD + 15]; p3 := mem[pChD + 17]
  l4 := mem[pChD + 21]; p4 := mem[pChD + 23]
  d := ends4(p1, l1, p2, l2, p3, l3, p4, l4, pEnds)
  l1 := mem[pChD + 27]; p1 := mem[pChD + 29]
  l2 := mem[pChD + 33]; p2 := mem[pChD + 35]
  l3 := mem[pChD + 39]; p3 := mem[pChD + 41]
  l4 := mem[pChD + 45]; p4 := mem[pChD + 47]
  d := ends4(p1, l1, p2, l2, p3, l3, p4, l4, pEnds + 8)
  return 0
}

/-- Constant cost of `lhRunHostEnds8`. -/
def lhRunHostEnds8Cost : ℕ := 400

/-- Specification of `lhRunHostEnds8`. -/
def lhRunHostEnds8Spec (w : ℕ) : Spec LhRunHostEnds8In where
  pre := fun x args =>
    ⌜args = [x.pChD, x.pEnds] ∧
      x.ChDOk ∧
      0 < x.w1Nds.length ∧ 0 < x.w2Nds.length ∧ 0 < x.w3Nds.length ∧ 0 < x.w4Nds.length ∧
      0 < x.sa1Nds.length ∧ 0 < x.sa2Nds.length ∧ 0 < x.sb1Nds.length ∧ 0 < x.sb2Nds.length ∧
      x.pChD + 48 < 2 ^ w ∧
      x.pW1N + x.w1Nds.length < 2 ^ w ∧ x.pW2N + x.w2Nds.length < 2 ^ w ∧
      x.pW3N + x.w3Nds.length < 2 ^ w ∧ x.pW4N + x.w4Nds.length < 2 ^ w ∧
      x.pSA1N + x.sa1Nds.length < 2 ^ w ∧ x.pSA2N + x.sa2Nds.length < 2 ^ w ∧
      x.pSB1N + x.sb1Nds.length < 2 ^ w ∧ x.pSB2N + x.sb2Nds.length < 2 ^ w ∧
      x.pEnds + 16 < 2 ^ w ∧ 48 < 2 ^ w⌝ *
    Assn.list x.pChD x.chD *
    Assn.list x.pW1N x.w1Nds * Assn.list x.pW2N x.w2Nds *
    Assn.list x.pW3N x.w3Nds * Assn.list x.pW4N x.w4Nds *
    Assn.list x.pSA1N x.sa1Nds * Assn.list x.pSA2N x.sa2Nds *
    Assn.list x.pSB1N x.sb1Nds * Assn.list x.pSB2N x.sb2Nds *
    Assn.free x.pEnds 16
  post := fun x args ret =>
    ⌜args = [x.pChD, x.pEnds] ∧ ret = 0⌝ *
    Assn.list x.pChD x.chD *
    Assn.list x.pW1N x.w1Nds * Assn.list x.pW2N x.w2Nds *
    Assn.list x.pW3N x.w3Nds * Assn.list x.pW4N x.w4Nds *
    Assn.list x.pSA1N x.sa1Nds * Assn.list x.pSA2N x.sa2Nds *
    Assn.list x.pSB1N x.sb1Nds * Assn.list x.pSB2N x.sb2Nds *
    Assn.list x.pEnds x.ends

/-! ## 2. `lhRunHostSkelMap` (3 calls) -/

/-- Input record for `lhRunHostSkelMap`. -/
structure LhRunHostSkelMapIn where
  corners : List ℕ
  edges : List (List ℕ)
  capF : ℕ
  pCorners : ℕ
  pOffs : ℕ
  pFlat : ℕ
  pBOut : ℕ
  pScr : ℕ

/-- The handle host skeleton `NodeMap` built by `lhRunHostSkelMap`. -/
def LhRunHostSkelMapIn.B (x : LhRunHostSkelMapIn) (hE : x.edges.length = 12) : NodeMap :=
  mkBandSkelDet handleBaseMap handleBaseVCls x.corners x.edges (by simp [hE])

/-- Write `handleBaseT1` and `handleBaseVCls` in `pScr[0..95]`, allocate the 4 `capF`-word
scratch tables in `pScr[96..96+4*capF)`, and run `bandBuildSkelMain` to write `B_host.encode`
at `pBOut`. Returns `B_host.encode.length`. -/
wram_def lhRunHostSkelMap (writeT1 writeVCls buildSkel : ℕ)
    (pCorners, pOffs, pFlat, pBOut, pScr, capF) {
  pBT1 := pScr
  pBVCls := pScr + 48
  d := writeT1(pBT1)
  d := writeVCls(pBVCls)
  pT0 := pBVCls + 48
  pT1 := pT0 + capF
  pT2 := pT1 + capF
  pLb := pT2 + capF
  len := buildSkel(12, pBT1, pBVCls, pCorners, pOffs, pFlat, pT0, pT1, pT2, pLb, pBOut)
  return len
}

/-- Linear cost of `lhRunHostSkelMap`. -/
def lhRunHostSkelMapCost (flatLen : ℕ) : ℕ :=
  900 * flatLen + 17000

/-- Specification of `lhRunHostSkelMap`: consumes `Assn.free pBOut (1 + 4 * capF)` and
`Assn.free pScr (96 + 4 * capF)`, writes `B_host.encode` at `pBOut` with trailing free space,
and returns `B_host.encode.length`. -/
def lhRunHostSkelMapSpec (w : ℕ) : Spec LhRunHostSkelMapIn where
  pre := fun x args =>
    ⌜args = [x.pCorners, x.pOffs, x.pFlat, x.pBOut, x.pScr, x.capF] ∧
      x.corners.length = 8 ∧
      x.edges.length = 12 ∧
      48 + 4 * x.edges.flatten.length ≤ x.capF ∧
      x.capF + 4 < 2 ^ w ∧
      (∀ c ∈ x.corners, c + 1 < 2 ^ w) ∧
      (∀ u ∈ x.edges.flatten, u + 1 < 2 ^ w) ∧
      x.pCorners + 8 < 2 ^ w ∧
      x.pOffs + 13 < 2 ^ w ∧
      x.pFlat + x.edges.flatten.length < 2 ^ w ∧
      x.pBOut + (1 + 4 * x.capF) < 2 ^ w ∧
      x.pScr + (96 + 4 * x.capF) < 2 ^ w ∧
      48 < 2 ^ w⌝ *
    Assn.list x.pCorners x.corners *
    Assn.list x.pOffs (csrListOffs x.edges) *
    Assn.list x.pFlat x.edges.flatten *
    Assn.free x.pBOut (1 + 4 * x.capF) *
    Assn.free x.pScr (96 + 4 * x.capF)
  post := fun x args ret =>
    ⌜args = [x.pCorners, x.pOffs, x.pFlat, x.pBOut, x.pScr, x.capF] ∧
      ∃ hE : x.edges.length = 12, ret = (x.B hE).encode.length⌝ *
    Assn.list x.pCorners x.corners *
    Assn.list x.pOffs (csrListOffs x.edges) *
    Assn.list x.pFlat x.edges.flatten *
    (if hE : x.edges.length = 12 then
      Assn.list x.pBOut (x.B hE).encode *
      Assn.free (x.pBOut + (x.B hE).encode.length) (1 + 4 * x.capF - (x.B hE).encode.length)
    else Assn.emp) *
    Assn.block x.pScr (96 + 4 * x.capF)

end

/-! ## 3. Proofs -/

private lemma handleBaseVCls_lt : ∀ z < 48, handleBaseVCls.getD z 0 < 8 := by
  intro z hz
  have : ∀ i : Fin 48, handleBaseVCls.getD i.1 0 < 8 := by decide
  exact this ⟨z, hz⟩

private lemma csrListOffs_getD_eq (es : List (List ℕ)) {i : ℕ} (hi : i ≤ es.length) :
    (csrListOffs es).getD i 0 = (es.take i).flatten.length := by
  rw [← glue_tab_csrListOffs, List.getD_eq_getElem _ _ (by simp [tab]; wr_omega)]
  simp [tab]

private lemma csrEdgeLists_csrListOffs (es : List (List ℕ)) :
    csrEdgeLists es.length (csrListOffs es) es.flatten = es := by
  apply List.ext_getElem (by simp [csrEdgeLists])
  intro i hi1 hi2
  have hi : i < es.length := hi2
  simp only [csrEdgeLists, List.getElem_ofFn,
    csrListOffs_getD_eq es (le_of_lt hi), csrListOffs_getD_eq es (Nat.succ_le_of_lt hi)]
  have htake : es.take (i + 1) = es.take i ++ [es[i]] := List.take_succ_eq_append_getElem hi
  have hfl : es.flatten = (es.take i).flatten ++ (es[i] ++ (es.drop (i + 1)).flatten) := by
    have h1 : es = es.take i ++ es[i] :: es.drop (i + 1) := by
      have h2 := List.take_append_drop i es
      rw [List.drop_eq_getElem_cons hi] at h2
      exact h2.symm
    conv_lhs => rw [h1]
    simp only [List.flatten_append, List.flatten_cons]
  rw [show i.succ = i + 1 from rfl, htake, hfl]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, Nat.add_sub_cancel_left, List.drop_left, List.take_left]

private lemma csrListOffs_props (es : List (List ℕ)) (hL : es.length = 12) :
    (csrListOffs es).length = 13 ∧
    (csrListOffs es).getD 0 0 = 0 ∧
    (csrListOffs es).getD 12 0 = es.flatten.length ∧
    (∀ e < 12, (csrListOffs es).getD e 0 ≤ (csrListOffs es).getD (e + 1) 0) := by
  refine ⟨by simp [csrListOffs, hL], ?_, ?_, ?_⟩
  · rw [csrListOffs_getD_eq es (Nat.zero_le _)]; simp
  · rw [csrListOffs_getD_eq es (by wr_omega), show 12 = es.length from hL.symm, List.take_length]
  · intro e he
    rw [csrListOffs_getD_eq es (by wr_omega), csrListOffs_getD_eq es (by wr_omega),
      List.take_succ_eq_append_getElem (by wr_omega), List.flatten_append, List.length_append]
    wr_omega

private lemma csrEdgeLists_eq_self (es : List (List ℕ)) (hL : es.length = 12) :
    csrEdgeLists 12 (csrListOffs es) es.flatten = es := by
  rw [← hL]; exact csrEdgeLists_csrListOffs es

private lemma ends_join (p : ℕ) (x : LhRunHostEnds8In) :
    Assn.list p
        [x.w1Nds.getD 0 0, x.w1Nds.getLastD 0, x.w2Nds.getD 0 0, x.w2Nds.getLastD 0,
         x.w3Nds.getD 0 0, x.w3Nds.getLastD 0, x.w4Nds.getD 0 0, x.w4Nds.getLastD 0] *
      Assn.list (p + 8)
        [x.sa1Nds.getD 0 0, x.sa1Nds.getLastD 0, x.sa2Nds.getD 0 0, x.sa2Nds.getLastD 0,
         x.sb1Nds.getD 0 0, x.sb1Nds.getLastD 0, x.sb2Nds.getD 0 0, x.sb2Nds.getLastD 0] =
      Assn.list p x.ends := by
  have hlen : ([x.w1Nds.getD 0 0, x.w1Nds.getLastD 0, x.w2Nds.getD 0 0, x.w2Nds.getLastD 0,
      x.w3Nds.getD 0 0, x.w3Nds.getLastD 0, x.w4Nds.getD 0 0, x.w4Nds.getLastD 0]).length = 8 := rfl
  rw [← hlen, ← Assn.list_append]; rfl

private lemma scr_split_map (p capF : ℕ) :
    Assn.free p (96 + 4 * capF) =
    Assn.free p 48 * Assn.free (p + 48) 48 *
    Assn.free (p + 48 + 48) capF *
    Assn.free (p + 48 + 48 + capF) capF *
    Assn.free (p + 48 + 48 + capF + capF) capF *
    Assn.free (p + 48 + 48 + capF + capF + capF) capF := by
  have h1 : 96 + 4 * capF = 48 + (48 + (capF + (capF + (capF + capF)))) := by wr_omega
  rw [h1, lhRunSph_free_peel, lhRunSph_free_peel, lhRunSph_free_peel,
    lhRunSph_free_peel, lhRunSph_free_peel]
  simp only [Nat.add_assoc]
  ac_rfl

private lemma block_merge_map (p capF : ℕ) :
    Assn.block p 48 * Assn.block (p + 48) 48 *
    Assn.block (p + 48 + 48) capF *
    Assn.block (p + 48 + 48 + capF) capF *
    Assn.block (p + 48 + 48 + capF + capF) capF *
    Assn.block (p + 48 + 48 + capF + capF + capF) capF =
    Assn.block p (96 + 4 * capF) := by
  rw [lhRunSph_block_add_eq rfl, lhRunSph_block_add_eq (by wr_omega),
    lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
    lhRunSph_block_add_eq (by wr_omega)]
  congr 1; wr_omega

public section

theorem lhRunHostEnds8_meets {w : ℕ} {p : Program} {fn ends4 : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostEnds8 ends4))
    (hE4 : Meets w p ends4 ((lhRunHostEnds4Spec w).withCost fun _ _ => lhRunHostEnds4Cost)) :
    Meets w p fn ((lhRunHostEnds8Spec w).withCost fun _ _ => lhRunHostEnds8Cost) := by
  sep_enter x with hChD hw1 hw2 hw3 hw4 hsa1 hsa2 hsb1 hsb2 hpChD
    hpW1 hpW2 hpW3 hpW4 hpSA1 hpSA2 hpSB1 hpSB2 hpEnds hw48
  rcases hChD with ⟨hChL, h3, h5, h9, h11, h15, h17, h21, h23,
    h27, h29, h33, h35, h39, h41, h45, h47⟩
  dsimp only [lhRunHostEnds8Cost]
  have hw8 : 8 < 2 ^ w := by wr_omega
  have hpE8 : x.pEnds + 8 < 2 ^ w := by wr_omega
  have hpE88 : x.pEnds + 8 + 8 < 2 ^ w := by wr_omega
  sep_apply lhRunSph_free_peel x.pEnds 8 8
  have h3' : x.chD[3]'(by wr_omega) = x.w1Nds.length := by
    rw [← List.getD_eq_getElem _ 0]; exact h3
  have h5' : x.chD[5]'(by wr_omega) = x.pW1N := by
    rw [← List.getD_eq_getElem _ 0]; exact h5
  have h9' : x.chD[9]'(by wr_omega) = x.w2Nds.length := by
    rw [← List.getD_eq_getElem _ 0]; exact h9
  have h11' : x.chD[11]'(by wr_omega) = x.pW2N := by
    rw [← List.getD_eq_getElem _ 0]; exact h11
  have h15' : x.chD[15]'(by wr_omega) = x.w3Nds.length := by
    rw [← List.getD_eq_getElem _ 0]; exact h15
  have h17' : x.chD[17]'(by wr_omega) = x.pW3N := by
    rw [← List.getD_eq_getElem _ 0]; exact h17
  have h21' : x.chD[21]'(by wr_omega) = x.w4Nds.length := by
    rw [← List.getD_eq_getElem _ 0]; exact h21
  have h23' : x.chD[23]'(by wr_omega) = x.pW4N := by
    rw [← List.getD_eq_getElem _ 0]; exact h23
  have h27' : x.chD[27]'(by wr_omega) = x.sa1Nds.length := by
    rw [← List.getD_eq_getElem _ 0]; exact h27
  have h29' : x.chD[29]'(by wr_omega) = x.pSA1N := by
    rw [← List.getD_eq_getElem _ 0]; exact h29
  have h33' : x.chD[33]'(by wr_omega) = x.sa2Nds.length := by
    rw [← List.getD_eq_getElem _ 0]; exact h33
  have h35' : x.chD[35]'(by wr_omega) = x.pSA2N := by
    rw [← List.getD_eq_getElem _ 0]; exact h35
  have h39' : x.chD[39]'(by wr_omega) = x.sb1Nds.length := by
    rw [← List.getD_eq_getElem _ 0]; exact h39
  have h41' : x.chD[41]'(by wr_omega) = x.pSB1N := by
    rw [← List.getD_eq_getElem _ 0]; exact h41
  have h45' : x.chD[45]'(by wr_omega) = x.sb2Nds.length := by
    rw [← List.getD_eq_getElem _ 0]; exact h45
  have h47' : x.chD[47]'(by wr_omega) = x.pSB2N := by
    rw [← List.getD_eq_getElem _ 0]; exact h47
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [h3', h5', h9', h11', h15', h17', h21', h23'] at *
  sep_step from (x.w1Nds, x.w2Nds, x.w3Nds, x.w4Nds)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [h27', h29', h33', h35', h39', h41', h45', h47'] at *
  sep_step from (x.sa1Nds, x.sa2Nds, x.sb1Nds, x.sb2Nds)
  sep_apply ends_join x.pEnds x
  dsimp only [lhRunHostEnds4Cost]
  sep_run

theorem lhRunHostSkelMap_meets {w : ℕ} {p : Program} {fn writeT1 writeVCls buildSkel : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostSkelMap writeT1 writeVCls buildSkel))
    (hT1 : Meets w p writeT1 ((lhRunHostWriteT1Spec w).withCost fun _ _ => lhRunHostWriteT1Cost))
    (hVC : Meets w p writeVCls ((lhRunHostWriteVClsSpec w).withCost fun _ _ => lhRunHostWriteVClsCost))
    (hSk : Meets w p buildSkel ((bandBuildSkelMainSpec w).withCost fun x _ =>
      1100 * x.2.1 + 900 * x.2.2.2.2.2.2.2.length + 200)) :
    Meets w p fn ((lhRunHostSkelMapSpec w).withCost fun x _ =>
      lhRunHostSkelMapCost x.edges.flatten.length) := by
  sep_enter x with hCoL hEL hCap hCapW hCoW hFlW hpCo hpOf hpFl hpBO hpScr hw48
  dsimp only [lhRunHostSkelMapCost]
  obtain ⟨hOfL, hOf0, hOf12, hOfMono⟩ := csrListOffs_props x.edges hEL
  have hB_eq : x.B hEL =
      mkBandSkelDet handleBaseMap handleBaseVCls x.corners
        (csrEdgeLists 12 (csrListOffs x.edges) x.edges.flatten) (by simp [csrEdgeLists]) := by
    unfold LhRunHostSkelMapIn.B
    congr 1; exact (csrEdgeLists_eq_self x.edges hEL).symm
  have hBF : (x.B hEL).F = 48 + 4 * x.edges.flatten.length := by
    unfold LhRunHostSkelMapIn.B
    exact lcRun_mkBandSkelDet_F handleBaseMap handleBaseVCls x.corners x.edges (by simp [hEL])
  have hBEncL : (x.B hEL).encode.length = 1 + 4 * (48 + 4 * x.edges.flatten.length) := by
    rw [← hBF]; simp [NodeMap.encode, Map.encode]; wr_omega
  have hCan := handleBaseMap_canonical
  have hT1L : handleBaseT1.length = 48 := rfl
  have hVCL : handleBaseVCls.length = 48 := rfl
  have hT1Eq := handleBaseT1_eq
  have hVCLt : ∀ z < 4 * 12, handleBaseVCls.getD z 0 < x.corners.length := fun z hz => by
    rw [hCoL]; exact handleBaseVCls_lt z hz
  have hpS48 : x.pScr + 48 < 2 ^ w := by wr_omega
  have hpS96 : x.pScr + 48 + 48 < 2 ^ w := by wr_omega
  have hpB1 : x.pBOut + 1 + 4 * (4 * 12 + 4 * x.edges.flatten.length) < 2 ^ w := by wr_omega
  have hpCo' : x.pCorners + x.corners.length < 2 ^ w := by wr_omega
  have hpOf' : x.pOffs + (csrListOffs x.edges).length < 2 ^ w := by wr_omega
  sep_apply scr_split_map x.pScr x.capF
  sep_apply lhRunSph_free_peel_le x.pBOut (1 + 4 * (4 * 12 + 4 * x.edges.flatten.length))
    (1 + 4 * x.capF) (by wr_omega)
  sep_step; sep_step
  sep_step from ()
  sep_step from ()
  sep_step; sep_step; sep_step; sep_step
  sep_step from (handleBaseMap, 12, x.capF, handleBaseT1, handleBaseVCls,
    x.corners, csrListOffs x.edges, x.edges.flatten)
  rcases h with ⟨hB', hlen⟩
  have hBeq' : mkBandSkelDet handleBaseMap handleBaseVCls x.corners
      (csrEdgeLists 12 (csrListOffs x.edges) x.edges.flatten) hB' = x.B hEL := hB_eq.symm
  rw [hBeq', hBF, ← hBEncL] at hlen
  sep_apply (show
      (if hB : 4 * (csrEdgeLists 12 (csrListOffs x.edges) x.edges.flatten).length ≤ 48 then
        Assn.list (pBVCls + 48) (tab x.capF (mkBandSkelDet handleBaseMap handleBaseVCls x.corners
            (csrEdgeLists 12 (csrListOffs x.edges) x.edges.flatten) hB).t0N) *
        Assn.list pT1 (tab x.capF (mkBandSkelDet handleBaseMap handleBaseVCls x.corners
            (csrEdgeLists 12 (csrListOffs x.edges) x.edges.flatten) hB).t1N) *
        Assn.list pT2 (tab x.capF (mkBandSkelDet handleBaseMap handleBaseVCls x.corners
            (csrEdgeLists 12 (csrListOffs x.edges) x.edges.flatten) hB).t2N) *
        Assn.list pLb (tab x.capF (mkBandSkelDet handleBaseMap handleBaseVCls x.corners
            (csrEdgeLists 12 (csrListOffs x.edges) x.edges.flatten) hB).labN) *
        Assn.list x.pBOut (mkBandSkelDet handleBaseMap handleBaseVCls x.corners
            (csrEdgeLists 12 (csrListOffs x.edges) x.edges.flatten) hB).encode
      else Assn.emp) =
      Assn.list (pBVCls + 48) (tab x.capF (x.B hEL).t0N) *
      Assn.list pT1 (tab x.capF (x.B hEL).t1N) *
      Assn.list pT2 (tab x.capF (x.B hEL).t2N) *
      Assn.list pLb (tab x.capF (x.B hEL).labN) *
      Assn.list x.pBOut (x.B hEL).encode by
    rw [dite_eq_left hB', hBeq'])
  have hEncEq : 1 + 4 * (4 * 12 + 4 * x.edges.flatten.length) = (x.B hEL).encode.length := by
    rw [hBEncL]
  sep_apply (show Assn.free (x.pBOut + (1 + 4 * (4 * 12 + 4 * x.edges.flatten.length)))
        (1 + 4 * x.capF - (1 + 4 * (4 * 12 + 4 * x.edges.flatten.length))) =
      Assn.free (x.pBOut + (x.B hEL).encode.length) (1 + 4 * x.capF - (x.B hEL).encode.length) by
    rw [hEncEq])
  sep_apply (Assn.list_le_block (a := x.pScr) (l := handleBaseT1) (n := 48) hT1L)
  sep_apply (Assn.list_le_block (a := pBVCls) (l := handleBaseVCls) (n := 48) hVCL)
  sep_apply (Assn.list_le_block (a := pBVCls + 48) (l := tab x.capF (x.B hEL).t0N) (n := x.capF) (surf_length_tab _ _))
  sep_apply (Assn.list_le_block (a := pT1) (l := tab x.capF (x.B hEL).t1N) (n := x.capF) (surf_length_tab _ _))
  sep_apply (Assn.list_le_block (a := pT2) (l := tab x.capF (x.B hEL).t2N) (n := x.capF) (surf_length_tab _ _))
  sep_apply (Assn.list_le_block (a := pLb) (l := tab x.capF (x.B hEL).labN) (n := x.capF) (surf_length_tab _ _))
  sep_apply (show Assn.block x.pScr 48 * Assn.block pBVCls 48 *
        Assn.block (pBVCls + 48) x.capF * Assn.block pT1 x.capF *
        Assn.block pT2 x.capF * Assn.block pLb x.capF =
      Assn.block x.pScr (96 + 4 * x.capF) by
    rw [hpLb, hpT2, hpT1, hpBVCls]; exact block_merge_map x.pScr x.capF)
  dsimp only [lhRunHostWriteT1Cost, lhRunHostWriteVClsCost, lhRunHostSkelMapSpec, Spec.withCost]
  rw [dite_eq_left hEL]
  sep_run
  exact ⟨hEL, hlen⟩

end

end MinorDecomp
