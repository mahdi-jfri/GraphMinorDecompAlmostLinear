/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 1b: Cycle-8 Sphere Skeleton Builder (`lhRunSphereSkelA`)

First half of `lhRunSphereSkelPaste` (2 calls):
1. `lhRunWriteRing8Base` writes the 96-word cycle-8 base tables,
2. `bandBuildSkelMain` constructs the encoded skeleton `lhRunSphSkelMap corners edges` on the bump
   heap, writing its pointer to `mem[pSkelOut]` and returning the updated bump pointer `hp`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Canonical cycle-8 skeleton map built from 16 corners and 24 CSR edge lists. -/
def lhRunSphSkelMap (corners : List ℕ) (edges : List (List ℕ)) : NodeMap :=
  mkBandSkelDet letterRing8BaseMap letterRing8BaseVCls corners
    (csrEdgeLists 24 (csrListOffs edges) edges.flatten) (by simp [csrEdgeLists])

/-- Input index for `lhRunSphereSkelA`. -/
structure LhRunSphSkelAInput where
  corners : List ℕ
  edges : List (List ℕ)
  rem : ℕ

/-- Bump space consumed by `lhRunSphereSkelA` (`961 + 32 * flatLen`). -/
def lhRunSphSkelASpace (flatLen : ℕ) : ℕ :=
  961 + 32 * flatLen

/-- Linear cost bound of `lhRunSphereSkelA`. -/
def lhRunSphSkelACost (flatLen : ℕ) : ℕ :=
  900 * flatLen + 30000

/-- Precondition bundle for `lhRunSphereSkelA`. -/
def LhRunSphSkelAValid (w : ℕ) (x : LhRunSphSkelAInput)
    (pCorners pOffs pFlat hp pSkelOut : ℕ) : Prop :=
  x.corners.length = 16 ∧ x.edges.length = 24 ∧
  (∀ c ∈ x.corners, c + 1 < 2 ^ w) ∧ (∀ u ∈ x.edges.flatten, u + 1 < 2 ^ w) ∧
  pCorners + 16 < 2 ^ w ∧ pOffs + 25 < 2 ^ w ∧ pFlat + x.edges.flatten.length < 2 ^ w ∧
  hp + lhRunSphSkelASpace x.edges.flatten.length + x.rem < 2 ^ w ∧
  pSkelOut + 1 < 2 ^ w ∧ 128 < 2 ^ w

/-- Build the encoded cycle-8 skeleton on the bump heap, storing its pointer at `pSkelOut`. -/
wram_def lhRunSphereSkelA (writeBaseP buildSkelP : ℕ)
    (pCorners, pOffs, pFlat, flatLen, hp, pSkelOut) {
  pBaseT1 := hp
  pBaseVCls := pBaseT1 + 96
  hp := pBaseVCls + 96
  d0 := writeBaseP(pBaseT1, pBaseVCls)
  cap := 96 + 4 * flatLen
  t0 := hp
  t1 := t0 + cap
  t2 := t1 + cap
  lb := t2 + cap
  pSkelEnc := lb + cap
  hp := pSkelEnc + 1 + 4 * cap
  d1 := buildSkelP(24, pBaseT1, pBaseVCls, pCorners, pOffs, pFlat, t0, t1, t2, lb, pSkelEnc)
  mem[pSkelOut] := pSkelEnc
  return hp
}

/-- Specification of `lhRunSphereSkelA`. -/
def lhRunSphereSkelASpec (w : ℕ) : Spec LhRunSphSkelAInput where
  pre := fun x args =>
    ⨆ (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ) (hp : ℕ) (pSkelOut : ℕ),
      let space := lhRunSphSkelASpace x.edges.flatten.length
      ⌜args = [pCorners, pOffs, pFlat, x.edges.flatten.length, hp, pSkelOut] ∧
        LhRunSphSkelAValid w x pCorners pOffs pFlat hp pSkelOut⌝ *
      Assn.list pCorners x.corners *
      Assn.list pOffs (csrListOffs x.edges) *
      Assn.list pFlat x.edges.flatten *
      Assn.free hp (space + x.rem) *
      Assn.free pSkelOut 1
  post := fun x args ret =>
    ⨆ (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ) (hp : ℕ) (pSkelOut : ℕ)
      (pSkelEnc : ℕ),
      let B := lhRunSphSkelMap x.corners x.edges
      let space := lhRunSphSkelASpace x.edges.flatten.length
      ⌜args = [pCorners, pOffs, pFlat, x.edges.flatten.length, hp, pSkelOut] ∧
        ret = hp + space ∧
        hp ≤ pSkelEnc ∧ pSkelEnc + B.encode.length = ret ∧
        Assn.block hp (pSkelEnc - hp) * Assn.list pSkelEnc B.encode ≤ Assn.block hp (ret - hp)⌝ *
      Assn.list pCorners x.corners *
      Assn.list pOffs (csrListOffs x.edges) *
      Assn.list pFlat x.edges.flatten *
      Assn.block hp (pSkelEnc - hp) *
      Assn.list pSkelEnc B.encode *
      Assn.free ret x.rem *
      Assn.list pSkelOut [pSkelEnc]

end

private lemma lhRun_subdivideEdgeSeq_F (M : NodeMap) (x : Fin M.F) (vs : List ℕ) :
    (M.subdivideEdgeSeq x vs).F = M.F + 4 * vs.length := by
  induction vs generalizing M with
  | nil => simp [NodeMap.subdivideEdgeSeq]
  | cons u rest ih =>
    simp only [NodeMap.subdivideEdgeSeq, List.length_cons]
    rw [ih]; show M.F + 4 + 4 * rest.length = M.F + 4 * (rest.length + 1); wr_omega

private lemma lhRun_subdivideEdgeList_F (M : NodeMap) (x : Fin M.F) (vs : List ℕ) :
    (M.subdivideEdgeList x vs).F = M.F + 4 * vs.length := by
  unfold NodeMap.subdivideEdgeList; rw [lhRun_subdivideEdgeSeq_F, List.length_reverse]

private lemma lhRun_subEdgesDet_F (M0 : NodeMap) (es : List (Fin M0.F × List ℕ)) :
    (subEdgesDet M0 es).1.F = M0.F + 4 * (es.map fun p => p.2.length).sum := by
  induction es using List.reverseRecOn with
  | nil => simp [subEdgesDet]
  | append_singleton es p ih =>
    unfold subEdgesDet at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [lhRun_subdivideEdgeList_F, ih]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; wr_omega

public theorem lhRunSphSkelMap_F (corners : List ℕ) (edges : List (List ℕ))
    (h24 : edges.length = 24) :
    (lhRunSphSkelMap corners edges).F = 96 + 4 * edges.flatten.length := by
  unfold lhRunSphSkelMap mkBandSkelDet
  rw [lhRun_subEdgesDet_F]
  have hcsr : csrEdgeLists 24 (csrListOffs edges) edges.flatten = edges := by
    apply List.ext_getElem (by simp [csrEdgeLists, h24])
    intro e h1 h2
    have he : e < edges.length := by wr_omega
    simp only [csrEdgeLists, List.getElem_ofFn]
    have hget : ∀ k ≤ 24, (csrListOffs edges).getD k 0 = (edges.take k).flatten.length := fun k hk => by
      rw [List.getD_eq_getElem _ _ (by simp [csrListOffs, h24]; wr_omega)]
      unfold csrListOffs; rw [List.getElem_ofFn]
    rw [hget e (by wr_omega), hget (e + 1) (by wr_omega)]
    have hsum : (edges.take e).flatten.length + (edges[e]'he).length =
        (edges.take (e + 1)).flatten.length := by
      rw [List.take_succ_eq_append_getElem he, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.length_append]
    rw [← hsum, Nat.add_sub_cancel_left]
    have h1' : edges = edges.take e ++ [edges[e]'he] ++ edges.drop (e + 1) := by
      have ha := (List.take_append_drop e edges).symm
      rw [List.drop_eq_getElem_cons he] at ha
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ha
    have hsp := congrArg List.flatten h1'
    rw [List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hsp
    rw [hsp, List.append_assoc, List.drop_left, List.take_left]
  have hmap : ((mkEdgeSubList (mkBaseNodeMapDet letterRing8BaseMap letterRing8BaseVCls corners)
        (csrEdgeLists 24 (csrListOffs edges) edges.flatten) (by simp [csrEdgeLists])).map
        fun p => p.2.length) = edges.map List.length := by
    apply List.ext_getElem (by simp [mkEdgeSubList, csrEdgeLists, h24])
    intro j h1 h2
    have hj24 : j < 24 := by simpa [h24] using h2
    simp only [mkEdgeSubList, List.getElem_map, List.getElem_ofFn]
    exact congrArg List.length (List.getElem_of_eq hcsr (by simp [csrEdgeLists]; wr_omega))
  rw [hmap, ← List.length_flatten]

private lemma ring8VCls_lt_16 : ∀ z : Fin 96, letterRing8BaseVCls.getD z.1 0 < 16 := by decide
private lemma ring8T1_len_eq : letterRing8BaseT1.length = 4 * 24 := by decide
private lemma ring8VCls_len_eq : letterRing8BaseVCls.length = 4 * 24 := by decide

private lemma csrListOffs_get0 (ls : List (List ℕ)) : (csrListOffs ls).getD 0 0 = 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [csrListOffs])]; unfold csrListOffs; simp

private lemma csrListOffs_getEnd (ls : List (List ℕ)) :
    (csrListOffs ls).getD ls.length 0 = ls.flatten.length := by
  rw [List.getD_eq_getElem _ _ (by simp [csrListOffs])]
  unfold csrListOffs; rw [List.getElem_ofFn]; dsimp only; rw [List.take_of_length_le (le_refl _)]

private lemma csrListOffs_mono (ls : List (List ℕ)) {e : ℕ} (he : e < ls.length) :
    (csrListOffs ls).getD e 0 ≤ (csrListOffs ls).getD (e + 1) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [csrListOffs]; wr_omega),
    List.getD_eq_getElem _ _ (by simp [csrListOffs]; wr_omega)]
  unfold csrListOffs; rw [List.getElem_ofFn, List.getElem_ofFn]; dsimp only
  rw [List.take_succ_eq_append_getElem he, List.flatten_append, List.length_append]; wr_omega

set_option maxHeartbeats 400000 in
/-- Verification of `lhRunSphereSkelA`. -/
public theorem lhRunSphereSkelA_meets {w : ℕ} {p : Program} {fn writeBaseP buildSkelP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereSkelA writeBaseP buildSkelP))
    (hBase : Meets w p writeBaseP ((lhRunWriteRing8BaseSpec w).withCost fun _ _ =>
      lhRunWriteRing8BaseCost))
    (hSkel : Meets w p buildSkelP ((bandBuildSkelMainSpec w).withCost fun x _ =>
      1100 * x.2.1 + 900 * x.2.2.2.2.2.2.2.length + 200)) :
    Meets w p fn ((lhRunSphereSkelASpec w).withCost fun x _ =>
      lhRunSphSkelACost x.edges.flatten.length) := by
  sep_enter x with hVal
  rcases x with ⟨corners, edges, rem⟩
  obtain ⟨hC16, hE24, hCLt, hELt, hpC, hpO, hpFl, hhpFit, hpOut, hw128⟩ := hVal
  dsimp only [lhRunSphSkelACost, lhRunSphSkelASpace] at *
  wr_set flatLen := edges.flatten.length
  wr_set cap := 96 + 4 * flatLen
  wr_set a1 := 1 + 4 * cap
  wr_set space := 961 + 32 * flatLen
  have hsp_eq : space = 96 + 96 + cap + cap + cap + cap + a1 := by dsimp only [space, cap, a1]; wr_omega
  sep_apply (show Assn.free hp (space + rem) =
      Assn.free hp 96 * Assn.free (hp + 96) 96 *
      Assn.free (hp + 192) cap * Assn.free (hp + 192 + cap) cap *
      Assn.free (hp + 192 + 2 * cap) cap * Assn.free (hp + 192 + 3 * cap) cap *
      Assn.free (hp + 192 + 4 * cap) a1 *
      Assn.free (hp + space) rem by
    rw [lhRunSph_free_peel, hsp_eq]
    have e0 : hp + (96 + 96 + cap + cap + cap + cap + a1) = hp + space := by rw [← hsp_eq]
    rw [e0]; repeat rw [lhRunSph_free_peel]
    have e1 : hp + (96 + 96) = hp + 192 := by wr_omega
    have e2 : hp + (96 + 96 + cap) = hp + 192 + cap := by wr_omega
    have e3 : hp + (96 + 96 + cap + cap) = hp + 192 + 2 * cap := by wr_omega
    have e4 : hp + (96 + 96 + cap + cap + cap) = hp + 192 + 3 * cap := by wr_omega
    have e5 : hp + (96 + 96 + cap + cap + cap + cap) = hp + 192 + 4 * cap := by wr_omega
    rw [e1, e2, e3, e4, e5])
  sep_step; sep_step; sep_step
  sep_step from ()
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hOffs0 : (csrListOffs edges).getD 0 0 = 0 := csrListOffs_get0 edges
  have hOffs24 : (csrListOffs edges).getD 24 0 = flatLen := by rw [← hE24]; exact csrListOffs_getEnd edges
  have hOffsMono : ∀ e < 24, (csrListOffs edges).getD e 0 ≤ (csrListOffs edges).getD (e + 1) 0 :=
    fun e he => csrListOffs_mono edges (by wr_omega)
  have hVClsLt : ∀ z < 4 * 24, letterRing8BaseVCls.getD z 0 < corners.length := fun z hz => by
    rw [hC16]; exact ring8VCls_lt_16 ⟨z, hz⟩
  have hT1Eq : ∀ z < 4 * 24, letterRing8BaseT1.getD z 0 = letterRing8BaseMap.t1N z :=
    fun z hz => letterRing8BaseT1_eq z (by wr_omega)
  have hCan := letterRing8BaseMap_canonical
  have hT1L := ring8T1_len_eq
  have hVCL := ring8VCls_len_eq
  have hOffsL : (csrListOffs edges).length = 24 + 1 := by simp [csrListOffs, hE24]
  sep_step from (letterRing8BaseMap, 24, cap, letterRing8BaseT1, letterRing8BaseVCls,
    corners, csrListOffs edges, edges.flatten)
  have hB_le : 4 * (csrEdgeLists 24 (csrListOffs edges) edges.flatten).length ≤
      letterRing8BaseMap.F := by simp [csrEdgeLists]
  simp only [hB_le, ↓reduceDIte]
  wr_set B := lhRunSphSkelMap corners edges
  have hBF : B.F = cap := lhRunSphSkelMap_F corners edges hE24
  have hBDef : mkBandSkelDet letterRing8BaseMap letterRing8BaseVCls corners
      (csrEdgeLists 24 (csrListOffs edges) edges.flatten) hB_le = B := rfl
  simp only [hBDef]
  have hpSkelEq : pSkelEnc = hp + 192 + 4 * cap := by wr_omega
  have hhp2Eq : hp_2 = hp + space := by dsimp only [space, cap]; wr_omega
  have hEncEnd : pSkelEnc + B.encode.length = hp_2 := by
    rw [hpSkelEq, hhp2Eq, nodeMap_encode_length, hBF]; dsimp only [space, cap]; wr_omega
  have hPreBlk : Assn.list hp letterRing8BaseT1 * Assn.list (hp + 96) letterRing8BaseVCls *
      Assn.list (hp + 192) (tab cap B.t0N) * Assn.list (hp + 192 + cap) (tab cap B.t1N) *
      Assn.list (hp + 192 + 2 * cap) (tab cap B.t2N) * Assn.list (hp + 192 + 3 * cap) (tab cap B.labN) ≤
      Assn.block hp (pSkelEnc - hp) := by
    have h1 : Assn.list hp letterRing8BaseT1 ≤ Assn.block hp 96 := Assn.list_le_block ring8T1_len_eq
    have h2 : Assn.list (hp + 96) letterRing8BaseVCls ≤ Assn.block (hp + 96) 96 := Assn.list_le_block ring8VCls_len_eq
    have h3 : Assn.list (hp + 192) (tab cap B.t0N) ≤ Assn.block (hp + 192) cap := Assn.list_le_block (by simp [tab])
    have h4 : Assn.list (hp + 192 + cap) (tab cap B.t1N) ≤ Assn.block (hp + 192 + cap) cap := Assn.list_le_block (by simp [tab])
    have h5 : Assn.list (hp + 192 + 2 * cap) (tab cap B.t2N) ≤ Assn.block (hp + 192 + 2 * cap) cap := Assn.list_le_block (by simp [tab])
    have h6 : Assn.list (hp + 192 + 3 * cap) (tab cap B.labN) ≤ Assn.block (hp + 192 + 3 * cap) cap := Assn.list_le_block (by simp [tab])
    have hall : Assn.block hp 96 * Assn.block (hp + 96) 96 *
        Assn.block (hp + 192) cap * Assn.block (hp + 192 + cap) cap *
        Assn.block (hp + 192 + 2 * cap) cap * Assn.block (hp + 192 + 3 * cap) cap =
        Assn.block hp (pSkelEnc - hp) := by
      rw [lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega)]
      congr 1; wr_omega
    rw [← hall]; gcongr
  have hTotBlk : Assn.block hp (pSkelEnc - hp) * Assn.list pSkelEnc B.encode ≤
      Assn.block hp (hp_2 - hp) := by
    have h7 : Assn.list pSkelEnc B.encode ≤ Assn.block pSkelEnc a1 :=
      Assn.list_le_block (by rw [nodeMap_encode_length, hBF])
    have hall : Assn.block hp (pSkelEnc - hp) * Assn.block pSkelEnc a1 =
        Assn.block hp (hp_2 - hp) := by
      rw [lhRunSph_block_add_eq (by wr_omega)]
      congr 1; dsimp only [space, cap, a1] at *; wr_omega
    rw [← hall]; gcongr
  sep_apply hPreBlk
  sep_apply (show Assn.list (hp + 192 + 4 * cap) B.encode = Assn.list pSkelEnc B.encode by
    rw [hpSkelEq])
  sep_apply (show Assn.free (hp + space) rem = Assn.free hp_2 rem by rw [hhp2Eq])
  sep_apply (show Assn.free pSkelOut 1 = Assn.list pSkelOut [0] by rfl)
  sep_step
  sep_apply (show Assn.list pSkelOut ([0].set 0 pSkelEnc) = Assn.list pSkelOut [pSkelEnc] by rfl)
  -- provide folded space equality for return postcondition
  have hhp2Space : hp_2 = hp + lhRunSphSkelASpace edges.flatten.length := hhp2Eq
  sep_step
  dsimp only [lhRunWriteRing8BaseCost, lhRunSphSkelACost, lhRunSphSkelASpace,
    space, cap, flatLen]
  wr_omega

end MinorDecomp
