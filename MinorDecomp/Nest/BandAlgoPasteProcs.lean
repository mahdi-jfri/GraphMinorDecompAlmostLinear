/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPasteSkelMath
public import MinorDecomp.Surface.PasteMaps
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Word-RAM Skeleton Builder and Map Serializer (Lemma 10.7)

Provides the verified deterministic linear-time Word-RAM procedures that construct all five band
and prism skeletons (`planarBandSkelDet`, `crosscapBandSkelDet`, `handleBandSkelDet`,
`letterRing4SkelDet`, `letterRing8SkelDet`) uniformly from their constant base flag tables and
CSR-packed edge-interior vertex lists:

1. `bandSubdivideOne` / `bandSubdivideOne_meets`: `O(1)` in-place `NodeMap.subdivideEdge`.
2. `bandSubdivideEdge` / `bandSubdivideEdge_meets`: `O(|vs|)` in-place `NodeMap.subdivideEdgeList`.
3. `bandInitBase` / `bandInitBase_meets`: `O(F₀)` canonical base map initialization (`mkBaseNodeMapDet`).
4. `bandBuildSkelTables` / `bandBuildSkelTables_meets`: `O(F₀ + ∑ |edgeLabs[e]|)` full skeleton table builder.
5. `bandEmitEncodedMap` / `bandEmitEncodedMap_meets`: `O(F)` serialization of `tab cap` tables into
   `NodeMap.encode`.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Table-Update Lemmas for `NodeMap.subdivideEdge` -/

section SubdivideTables

public section

theorem band_tab_subOne_t0 (M : Map) (x : Fin M.F) (cap : ℕ) :
    ((((((((tab cap M.t0N).set (M.t0 (M.t2 x)).1 (M.F + 3)).set (M.t2 x).1 (M.F + 2)).set
      (M.t0 x).1 (M.F + 1)).set x.1 M.F).set M.F x.1).set (M.F + 1) (M.t0 x).1).set
      (M.F + 2) (M.t2 x).1).set (M.F + 3) (M.t0 (M.t2 x)).1 =
      tab cap (M.subdivideEdge x).t0N := by
  simp only [surf_tab_set]
  apply surf_tab_congr
  intro z _
  have hx := x.2
  have ht0 := (M.t0 x).2
  have ht2 := (M.t2 x).2
  have ht02 := (M.t0 (M.t2 x)).2
  rw [subdivideEdge_t0N]
  simp only [Function.update_apply]
  by_cases h : z < M.F
  · rw [ite_eq_left h]
    simp only [show z ≠ M.F + 3 by wr_omega, show z ≠ M.F + 2 by wr_omega, show z ≠ M.F + 1 by wr_omega,
      show z ≠ M.F by wr_omega, ite_false]
  · rw [ite_eq_right h]
    simp only [show z ≠ x.1 by wr_omega, show z ≠ (M.t0 x).1 by wr_omega,
      show z ≠ (M.t2 x).1 by wr_omega, show z ≠ (M.t0 (M.t2 x)).1 by wr_omega, ite_false]
    split_ifs <;> first | rfl | wr_omega | (rw [surf_t0N_of_le _ (by wr_omega)])

theorem band_tab_subOne_t1 (M : Map) (x : Fin M.F) (cap : ℕ) :
    ((((tab cap M.t1N).set M.F (M.F + 1)).set (M.F + 1) M.F).set (M.F + 2) (M.F + 3)).set
      (M.F + 3) (M.F + 2) = tab cap (M.subdivideEdge x).t1N := by
  simp only [surf_tab_set]
  apply surf_tab_congr
  intro z _
  rw [subdivideEdge_t1N]
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | wr_omega | (rw [surf_t1N_of_le _ (by wr_omega)])

theorem band_tab_subOne_t2 (M : Map) (x : Fin M.F) (cap : ℕ) :
    ((((tab cap M.t2N).set M.F (M.F + 2)).set (M.F + 1) (M.F + 3)).set (M.F + 2) M.F).set
      (M.F + 3) (M.F + 1) = tab cap (M.subdivideEdge x).t2N := by
  simp only [surf_tab_set]
  apply surf_tab_congr
  intro z _
  rw [subdivideEdge_t2N]
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | wr_omega | (rw [surf_t2N_of_le _ (by wr_omega)])

theorem band_tab_subOne_lab (M : NodeMap) (x : Fin M.F) (v cap : ℕ) :
    ((((tab cap M.labN).set M.F (v + 1)).set (M.F + 1) (v + 1)).set (M.F + 2) (v + 1)).set
      (M.F + 3) (v + 1) = tab cap (M.subdivideEdge x (some v)).labN := by
  simp only [surf_tab_set]
  apply surf_tab_congr
  intro z _
  rw [subdivideEdge_labN]
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | wr_omega | (rw [surf_labN_of_le _ (by wr_omega)])

theorem subdivideEdgeSeq_append_singleton (M : NodeMap) (x : Fin M.F) (vs : List ℕ) (v : ℕ) :
    M.subdivideEdgeSeq x (vs ++ [v]) =
      (M.subdivideEdgeSeq x vs).subdivideEdge
        ⟨x.1, by rw [subdivideEdgeSeq_F]; wr_omega⟩ (some v) := by
  induction vs generalizing M with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.cons_append, NodeMap.subdivideEdgeSeq]
    exact ih (M.subdivideEdge x (some u)) ⟨x.1, by change x.1 < M.F + 4; wr_omega⟩

end

end SubdivideTables

/-! ## 2. `bandSubdivideOne` and `bandSubdivideEdge` -/

@[expose] public section

/-- Subdivide the edge of flag `x` with one new interior vertex `v`, updating `(t0, t1, t2, lb)`
in place and returning the new flag count `fc + 4`. -/
wram_def bandSubdivideOne (t0, t1, t2, lb, x, v, fc) {
  t0x := mem[t0 + x]
  t2x := mem[t2 + x]
  t02x := mem[t0 + t2x]
  mem[t0 + t02x] := fc + 3
  mem[t0 + t2x] := fc + 2
  mem[t0 + t0x] := fc + 1
  mem[t0 + x] := fc
  mem[t0 + fc] := x
  mem[t0 + fc + 1] := t0x
  mem[t0 + fc + 2] := t2x
  mem[t0 + fc + 3] := t02x
  mem[t1 + fc] := fc + 1
  mem[t1 + fc + 1] := fc
  mem[t1 + fc + 2] := fc + 3
  mem[t1 + fc + 3] := fc + 2
  mem[t2 + fc] := fc + 2
  mem[t2 + fc + 1] := fc + 3
  mem[t2 + fc + 2] := fc
  mem[t2 + fc + 3] := fc + 1
  lv := v + 1
  mem[lb + fc] := lv
  mem[lb + fc + 1] := lv
  mem[lb + fc + 2] := lv
  mem[lb + fc + 3] := lv
  return fc + 4
}

/-- Specification of `bandSubdivideOne`. -/
def bandSubdivideOneSpec (w : ℕ) : Spec ((M : NodeMap) × ℕ × Fin M.F × ℕ) where
  pre := fun ⟨M, cap, x, v⟩ args => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ),
    ⌜args = [t0, t1, t2, lb, x.1, v, M.F] ∧ M.F + 4 ≤ cap ∧ cap + 4 < 2 ^ w ∧ v + 1 < 2 ^ w⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) *
    Assn.list t2 (tab cap M.t2N) * Assn.list lb (tab cap M.labN)
  post := fun ⟨M, cap, x, v⟩ args ret => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ),
    ⌜args = [t0, t1, t2, lb, x.1, v, M.F] ∧ ret = M.F + 4⌝ *
    Assn.list t0 (tab cap (M.subdivideEdge x (some v)).t0N) *
    Assn.list t1 (tab cap (M.subdivideEdge x (some v)).t1N) *
    Assn.list t2 (tab cap (M.subdivideEdge x (some v)).t2N) *
    Assn.list lb (tab cap (M.subdivideEdge x (some v)).labN)

/-- Subdivide the edge of flag `x` by the slice `flat[off .. off + len)` in reverse order
(matching `NodeMap.subdivideEdgeList`), returning the updated flag count. -/
wram_def bandSubdivideEdge (subOne : ℕ) (t0, t1, t2, lb, x, flat, off, len, fc) {
  for j in 0 .. len {
    idx := off + len - 1 - j
    v := mem[flat + idx]
    fc := subOne(t0, t1, t2, lb, x, v, fc)
  }
  return fc
}

/-- Specification of `bandSubdivideEdge`. -/
def bandSubdivideEdgeSpec (w : ℕ) : Spec ((M : NodeMap) × ℕ × Fin M.F × List ℕ × ℕ × ℕ) where
  pre := fun ⟨M, cap, x, flatL, off, len⟩ args => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (flat : ℕ),
    ⌜args = [t0, t1, t2, lb, x.1, flat, off, len, M.F] ∧
      off + len ≤ flatL.length ∧ M.F + 4 * len ≤ cap ∧ cap + 4 < 2 ^ w ∧
      flat + flatL.length < 2 ^ w ∧ (∀ u ∈ (flatL.drop off).take len, u + 1 < 2 ^ w)⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) *
    Assn.list t2 (tab cap M.t2N) * Assn.list lb (tab cap M.labN) * Assn.list flat flatL
  post := fun ⟨M, cap, x, flatL, off, len⟩ args ret => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (flat : ℕ),
    let vs := (flatL.drop off).take len
    ⌜args = [t0, t1, t2, lb, x.1, flat, off, len, M.F] ∧ ret = (M.subdivideEdgeList x vs).F⌝ *
    Assn.list t0 (tab cap (M.subdivideEdgeList x vs).t0N) *
    Assn.list t1 (tab cap (M.subdivideEdgeList x vs).t1N) *
    Assn.list t2 (tab cap (M.subdivideEdgeList x vs).t2N) *
    Assn.list lb (tab cap (M.subdivideEdgeList x vs).labN) * Assn.list flat flatL

end

public theorem bandSubdivideOne_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bandSubdivideOne) :
    Meets w p f ((bandSubdivideOneSpec w).withCost fun _ _ => 220) := by
  sep_enter ⟨M, cap, x, v⟩ with hcap hw hv
  have hx := x.2
  have ht0 := (M.t0 x).2
  have ht2 := (M.t2 x).2
  have ht02 := (M.t0 (M.t2 x)).2
  sep_step
  obtain rfl : t0x = (M.t0 x).1 := by rw [ht0x]; simp [Map.t0N_val]
  sep_step
  obtain rfl : t2x = (M.t2 x).1 := by rw [ht2x]; simp [Map.t2N_val]
  sep_step
  obtain rfl : t02x = (M.t0 (M.t2 x)).1 := by rw [ht02x]; simp [Map.t0N_val]
  sep_run
  · exact band_tab_subOne_t0 M.toMap x cap
  · exact band_tab_subOne_t1 M.toMap x cap
  · exact band_tab_subOne_t2 M.toMap x cap
  · exact band_tab_subOne_lab M x v cap

public theorem bandSubdivideEdge_meets {w : ℕ} {p : Program} {f subOne : ℕ}
    (hp : p.procs[f]? = some (bandSubdivideEdge subOne))
    (hsub : Meets w p subOne ((bandSubdivideOneSpec w).withCost fun _ _ => 220)) :
    Meets w p f ((bandSubdivideEdgeSpec w).withCost fun x _ => 280 * x.2.2.2.2.2 + 30) := by
  sep_enter ⟨M, cap, x, flatL, off, len⟩ with hoff hcap hw hflat hvals
  wr_set vs := (flatL.drop off).take len with hvs
  have hvslen : vs.length = len := by simp [hvs]; wr_omega
  let subAt (j : ℕ) : NodeMap := M.subdivideEdgeSeq x (vs.reverse.take j)
  have hsubAt0 : subAt 0 = M := rfl
  have hsubAtF : ∀ j ≤ len, (subAt j).F = M.F + 4 * j := fun j hj => by
    simp [subAt, subdivideEdgeSeq_F, hvslen]; wr_omega
  sep_for (fun j (st : ℕ × ℕ) =>
    ⟨[t0, t1, t2, lb, x.1, flat, off, len, (subAt j).F, j, st.1, st.2],
     j ≤ len, 260 * (len - j) + 5,
     [Assn.list t0 (tab cap (subAt j).t0N), Assn.list t1 (tab cap (subAt j).t1N),
      Assn.list t2 (tab cap (subAt j).t2N), Assn.list lb (tab cap (subAt j).labN),
      Assn.list flat flatL]⟩) with ⟨idx0, v0⟩
  · have hjlt : j < len := by wr_omega
    have hidx_lt : off + len - 1 - j < flatL.length := by wr_omega
    have hFj := hsubAtF j (by wr_omega)
    have hFj1 := hsubAtF (j + 1) (by wr_omega)
    have hrev_idx : j < vs.reverse.length := by simp [hvslen]; wr_omega
    have hrev_get : vs.reverse[j]'hrev_idx = flatL[off + len - 1 - j]'hidx_lt := by
      rw [List.getElem_reverse]
      have hlen_td : ((flatL.drop off).take len).length = len := hvslen
      simp only [hvs, List.getElem_take, List.getElem_drop]
      congr 1; wr_omega
    have hv_mem : flatL[off + len - 1 - j]'hidx_lt ∈ vs := by
      rw [← hrev_get]; exact List.mem_reverse.mp (List.getElem_mem hrev_idx)
    have hv_lt : flatL[off + len - 1 - j]'hidx_lt + 1 < 2 ^ w := hvals _ hv_mem
    have hstep : subAt (j + 1) =
        (subAt j).subdivideEdge ⟨x.1, by rw [hFj]; wr_omega⟩
          (some (flatL[off + len - 1 - j]'hidx_lt)) := by
      change M.subdivideEdgeSeq x (vs.reverse.take (j + 1)) = _
      rw [List.take_succ_eq_append_getElem hrev_idx, hrev_get]
      exact subdivideEdgeSeq_append_singleton M x (vs.reverse.take j) _
    sep_step
    sep_step
    sep_step from ⟨subAt j, cap, ⟨x.1, by rw [hFj]; wr_omega⟩, flatL[off + len - 1 - j]'hidx_lt⟩
  · have hfin : subAt len = M.subdivideEdgeList x vs := by
      change M.subdivideEdgeSeq x (vs.reverse.take len) = M.subdivideEdgeSeq x vs.reverse
      rw [List.take_of_length_le (by simp [hvslen])]
    sep_run

/-! ## 3. Canonical Base Map Initialization (`bandInitBase`) -/

public section

/-- Predicate stating that `M` has `4 * E0` flags with canonical `mkBaseMap` `t0` and `t2`
tables (`4e ↔ 4e+1`, `4e+2 ↔ 4e+3` under `t0`, and `4e ↔ 4e+2`, `4e+1 ↔ 4e+3` under `t2`). -/
@[expose] def IsCanonicalBaseMap (M : Map) (E0 : ℕ) : Prop :=
  M.F = 4 * E0 ∧
  (∀ e < E0, M.t0N (4 * e) = 4 * e + 1 ∧ M.t0N (4 * e + 1) = 4 * e ∧
    M.t0N (4 * e + 2) = 4 * e + 3 ∧ M.t0N (4 * e + 3) = 4 * e + 2) ∧
  (∀ e < E0, M.t2N (4 * e) = 4 * e + 2 ∧ M.t2N (4 * e + 1) = 4 * e + 3 ∧
    M.t2N (4 * e + 2) = 4 * e ∧ M.t2N (4 * e + 3) = 4 * e + 1)

theorem planarBaseMap_canonical : IsCanonicalBaseMap planarBaseMap 6 := by
  refine ⟨rfl, fun e he => ?_, fun e he => ?_⟩ <;>
    (have : e < 6 := he; interval_cases e <;> decide)

theorem crosscapBaseMap_canonical : IsCanonicalBaseMap crosscapBaseMap 6 := by
  refine ⟨rfl, fun e he => ?_, fun e he => ?_⟩ <;>
    (have : e < 6 := he; interval_cases e <;> decide)

theorem handleBaseMap_canonical : IsCanonicalBaseMap handleBaseMap 12 := by
  refine ⟨rfl, fun e he => ?_, fun e he => ?_⟩ <;>
    (have : e < 12 := he; interval_cases e <;> decide)

theorem letterRing4BaseMap_canonical : IsCanonicalBaseMap letterRing4BaseMap 12 := by
  refine ⟨rfl, fun e he => ?_, fun e he => ?_⟩ <;>
    (have : e < 12 := he; interval_cases e <;> decide)

theorem letterRing8BaseMap_canonical : IsCanonicalBaseMap letterRing8BaseMap 24 := by
  refine ⟨rfl, fun e he => ?_, fun e he => ?_⟩ <;>
    (have : e < 24 := he; interval_cases e <;> decide)

theorem planarBaseT1_eq : ∀ z < 24, planarBaseT1.getD z 0 = planarBaseMap.t1N z := by
  intro z hz; interval_cases z <;> decide

theorem crosscapBaseT1_eq : ∀ z < 24, crosscapBaseT1.getD z 0 = crosscapBaseMap.t1N z := by
  intro z hz; interval_cases z <;> decide

theorem handleBaseT1_eq : ∀ z < 48, handleBaseT1.getD z 0 = handleBaseMap.t1N z := by
  intro z hz; interval_cases z <;> decide

theorem letterRing4BaseT1_eq : ∀ z < 48, letterRing4BaseT1.getD z 0 = letterRing4BaseMap.t1N z := by
  intro z hz; interval_cases z <;> decide

theorem letterRing8BaseT1_eq : ∀ z < 96, letterRing8BaseT1.getD z 0 = letterRing8BaseMap.t1N z := by
  intro z hz; interval_cases z <;> decide

end

@[expose] public section

/-- Initialize the four tables `(t0, t1, t2, lb)` of `mkBaseNodeMapDet M_base baseVCls corners`
from the canonical `E0`-edge structure, `baseT1`, `baseVCls`, and `corners`. -/
wram_def bandInitBase (E0, baseT1, baseVCls, corners, t0, t1, t2, lb) {
  for e in 0 .. E0 {
    z := 4 * e
    mem[t0 + z] := z + 1
    mem[t0 + z + 1] := z
    mem[t0 + z + 2] := z + 3
    mem[t0 + z + 3] := z + 2
    mem[t2 + z] := z + 2
    mem[t2 + z + 1] := z + 3
    mem[t2 + z + 2] := z
    mem[t2 + z + 3] := z + 1
  }
  F0 := 4 * E0
  for u in 0 .. F0 {
    v1 := mem[baseT1 + u]
    mem[t1 + u] := v1
    cls := mem[baseVCls + u]
    cv := mem[corners + cls]
    mem[lb + u] := cv + 1
  }
  return F0
}

/-- Specification of `bandInitBase`. -/
def bandInitBaseSpec (w : ℕ) : Spec (Map × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (M, E0, cap, t1L, vClsL, cornersL) args =>
    ⨆ (baseT1 : ℕ) (baseVCls : ℕ) (corners : ℕ) (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ),
      ⌜args = [E0, baseT1, baseVCls, corners, t0, t1, t2, lb] ∧
        IsCanonicalBaseMap M E0 ∧ 4 * E0 ≤ cap ∧ cap + 4 < 2 ^ w ∧
        t1L.length = 4 * E0 ∧ vClsL.length = 4 * E0 ∧
        (∀ z < 4 * E0, t1L.getD z 0 = M.t1N z) ∧
        (∀ z < 4 * E0, vClsL.getD z 0 < cornersL.length) ∧
        (∀ c ∈ cornersL, c + 1 < 2 ^ w) ∧
        baseT1 + t1L.length < 2 ^ w ∧ baseVCls + vClsL.length < 2 ^ w ∧
        corners + cornersL.length < 2 ^ w⌝ *
      Assn.list baseT1 t1L * Assn.list baseVCls vClsL * Assn.list corners cornersL *
      Assn.free t0 cap * Assn.free t1 cap * Assn.free t2 cap * Assn.free lb cap
  post := fun (M, E0, cap, t1L, vClsL, cornersL) args ret =>
    ⨆ (baseT1 : ℕ) (baseVCls : ℕ) (corners : ℕ) (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ),
      let M0 := mkBaseNodeMapDet M vClsL cornersL
      ⌜args = [E0, baseT1, baseVCls, corners, t0, t1, t2, lb] ∧ ret = 4 * E0⌝ *
      Assn.list baseT1 t1L * Assn.list baseVCls vClsL * Assn.list corners cornersL *
      Assn.list t0 (tab cap M0.t0N) * Assn.list t1 (tab cap M0.t1N) *
      Assn.list t2 (tab cap M0.t2N) * Assn.list lb (tab cap M0.labN)

end

set_option maxHeartbeats 400000 in
public theorem bandInitBase_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bandInitBase) :
    Meets w p f ((bandInitBaseSpec w).withCost fun x _ => 420 * x.2.1 + 60) := by
  sep_enter ⟨M, E0, cap, t1L, vClsL, cornersL⟩ with hcan hcap hw ht1len hvlen ht1eq hvlt hclt hbt hbv hco
  rcases hcan with ⟨hMF, ht0c, ht2c⟩
  let M0 := mkBaseNodeMapDet M vClsL cornersL
  have hM0F : M0.F = 4 * E0 := hMF
  have hf0 : Assn.free t0 cap = Assn.list t0 (tab cap fun u => if u < 4 * 0 then M0.t0N u else 0) := by
    simp [Assn.free, surf_replicate_eq_tab]
  have hf2 : Assn.free t2 cap = Assn.list t2 (tab cap fun u => if u < 4 * 0 then M0.t2N u else 0) := by
    simp [Assn.free, surf_replicate_eq_tab]
  have hf1 : Assn.free t1 cap = Assn.list t1 (tab cap fun u => if u < 0 then M0.t1N u else 0) := by
    simp [Assn.free, surf_replicate_eq_tab]
  have hfl : Assn.free lb cap = Assn.list lb (tab cap fun u => if u < 0 then M0.labN u else 0) := by
    simp [Assn.free, surf_replicate_eq_tab]
  sep_apply hf0; sep_apply hf2; sep_apply hf1; sep_apply hfl
  sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[E0, baseT1, baseVCls, corners, t0, t1, t2, lb, e,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     e ≤ E0, 120 * (E0 - e) + 260 * E0 + 30,
     [Assn.list baseT1 t1L, Assn.list baseVCls vClsL, Assn.list corners cornersL,
      Assn.list t0 (tab cap fun u => if u < 4 * e then M0.t0N u else 0),
      Assn.list t1 (tab cap fun u => if u < 0 then M0.t1N u else 0),
      Assn.list t2 (tab cap fun u => if u < 4 * e then M0.t2N u else 0),
      Assn.list lb (tab cap fun u => if u < 0 then M0.labN u else 0)]⟩)
    with ⟨z0, F00, u0, v10, cls0, cv0⟩
  · have hel : e < E0 := by wr_omega
    obtain ⟨h00, h01, h02, h03⟩ := ht0c e hel
    obtain ⟨h20, h21, h22, h23⟩ := ht2c e hel
    have hset0 : ((((tab cap fun u => if u < 4 * e then M0.t0N u else 0).set (4 * e) (4 * e + 1)).set
        (4 * e + 1) (4 * e)).set (4 * e + 2) (4 * e + 3)).set (4 * e + 3) (4 * e + 2) =
        tab cap fun u => if u < 4 * (e + 1) then M0.t0N u else 0 := by
      simp only [surf_tab_set]
      refine surf_tab_congr fun u _ => ?_
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | wr_omega | (subst_vars; change _ = M.t0N _; wr_omega)
    have hset2 : ((((tab cap fun u => if u < 4 * e then M0.t2N u else 0).set (4 * e) (4 * e + 2)).set
        (4 * e + 1) (4 * e + 3)).set (4 * e + 2) (4 * e)).set (4 * e + 3) (4 * e + 1) =
        tab cap fun u => if u < 4 * (e + 1) then M0.t2N u else 0 := by
      simp only [surf_tab_set]
      refine surf_tab_congr fun u _ => ?_
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | wr_omega | (subst_vars; change _ = M.t2N _; wr_omega)
    sep_run
  · have ht0_fin : (tab cap fun u => if u < 4 * E0 then M0.t0N u else 0) = tab cap M0.t0N :=
      surf_tab_congr fun u _ => by
        split_ifs with hu
        · rfl
        · exact (surf_t0N_of_le M0.toMap (by wr_omega)).symm
    have ht2_fin : (tab cap fun u => if u < 4 * E0 then M0.t2N u else 0) = tab cap M0.t2N :=
      surf_tab_congr fun u _ => by
        split_ifs with hu
        · rfl
        · exact (surf_t2N_of_le M0.toMap (by wr_omega)).symm
    rw [ht0_fin, ht2_fin]
    sep_step
    sep_for (fun u (st : ℕ × ℕ × ℕ) =>
      ⟨[E0, baseT1, baseVCls, corners, t0, t1, t2, lb, E0, z0, 4 * E0, u, st.1, st.2.1, st.2.2],
       u ≤ 4 * E0, 50 * (4 * E0 - u) + 6,
       [Assn.list baseT1 t1L, Assn.list baseVCls vClsL, Assn.list corners cornersL,
        Assn.list t0 (tab cap M0.t0N),
        Assn.list t1 (tab cap fun k => if k < u then M0.t1N k else 0),
        Assn.list t2 (tab cap M0.t2N),
        Assn.list lb (tab cap fun k => if k < u then M0.labN k else 0)]⟩) with ⟨v10, cls0, cv0⟩
    · have hu : u < 4 * E0 := by wr_omega
      have ht1u : t1L[u]'(by wr_omega) = M0.t1N u := by
        have := ht1eq u hu
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
        exact this
      have hclsu : vClsL[u]'(by wr_omega) < cornersL.length := by
        have := hvlt u hu
        rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
      have hcv_lt : cornersL[vClsL[u]'(by wr_omega)]'hclsu + 1 < 2 ^ w :=
        hclt _ (List.getElem_mem hclsu)
      have hlabu : cornersL[vClsL[u]'(by wr_omega)]'hclsu + 1 = M0.labN u := by
        have huM : u < M0.F := by wr_omega
        simp only [NodeMap.labN, huM, dite_true, M0, mkBaseNodeMapDet, labCode]
        rw [List.getD_eq_getElem vClsL 0 (by wr_omega), List.getD_eq_getElem cornersL 0 hclsu]
      have hset1 : (tab cap fun k => if k < u then M0.t1N k else 0).set u (M0.t1N u) =
          tab cap fun k => if k < u + 1 then M0.t1N k else 0 := by
        rw [surf_tab_set]; refine surf_tab_congr fun k _ => ?_
        rw [Function.update_apply]; split_ifs with h1 <;> first | rfl | wr_omega | (rw [h1])
      have hsetL : (tab cap fun k => if k < u then M0.labN k else 0).set u (M0.labN u) =
          tab cap fun k => if k < u + 1 then M0.labN k else 0 := by
        rw [surf_tab_set]; refine surf_tab_congr fun k _ => ?_
        rw [Function.update_apply]; split_ifs with h1 <;> first | rfl | wr_omega | (rw [h1])
      sep_run
    · have ht1_fin : (tab cap fun u => if u < 4 * E0 then M0.t1N u else 0) = tab cap M0.t1N :=
        surf_tab_congr fun u _ => by
          split_ifs with hu
          · rfl
          · exact (surf_t1N_of_le M0.toMap (by wr_omega)).symm
      have hlb_fin : (tab cap fun u => if u < 4 * E0 then M0.labN u else 0) = tab cap M0.labN :=
        surf_tab_congr fun u _ => by
          split_ifs with hu
          · rfl
          · exact (surf_labN_of_le M0 (by wr_omega)).symm
      rw [ht1_fin, hlb_fin]
      sep_run

/-! ## 4. Full Skeleton Table Builder (`bandBuildSkelTables`) and Serializer (`bandEmitEncodedMap`) -/

@[expose] public section

/-- Extract the CSR-packed edge-interior vertex lists from `(offs, flat)`. -/
def csrEdgeLists (E0 : ℕ) (offs flat : List ℕ) : List (List ℕ) :=
  List.ofFn fun i : Fin E0 =>
    let st := offs.getD i.1 0
    let en := offs.getD (i.1 + 1) 0
    (flat.drop st).take (en - st)

/-- Build the four flag tables `(t0, t1, t2, lb)` of `mkBandSkelDet` for ANY canonical base map
(`planarBaseMap`, `crosscapBaseMap`, `handleBaseMap`, `letterRing4BaseMap`, `letterRing8BaseMap`)
from `(E0, baseT1, baseVCls, corners)` and CSR-packed edge-interior vertex lists `(offs, flat)`,
returning the total flag count `B.F`. -/
wram_def bandBuildSkelTables (initBase subEdge : ℕ)
    (E0, baseT1, baseVCls, corners, offs, flat, t0, t1, t2, lb) {
  fc := initBase(E0, baseT1, baseVCls, corners, t0, t1, t2, lb)
  for e in 0 .. E0 {
    st := mem[offs + e]
    en := mem[offs + e + 1]
    len := en - st
    fc := subEdge(t0, t1, t2, lb, 4 * e, flat, st, len, fc)
  }
  return fc
}

/-- Specification of `bandBuildSkelTables`. -/
def bandBuildSkelTablesSpec (w : ℕ) :
    Spec (Map × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (M, E0, cap, t1L, vClsL, cornersL, offsL, flatL) args =>
    ⨆ (baseT1 : ℕ) (baseVCls : ℕ) (corners : ℕ) (offs : ℕ) (flat : ℕ)
      (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ),
      ⌜args = [E0, baseT1, baseVCls, corners, offs, flat, t0, t1, t2, lb] ∧
        IsCanonicalBaseMap M E0 ∧ 4 * E0 + 4 * flatL.length ≤ cap ∧ cap + 4 < 2 ^ w ∧
        t1L.length = 4 * E0 ∧ vClsL.length = 4 * E0 ∧
        (∀ z < 4 * E0, t1L.getD z 0 = M.t1N z) ∧
        (∀ z < 4 * E0, vClsL.getD z 0 < cornersL.length) ∧
        (∀ c ∈ cornersL, c + 1 < 2 ^ w) ∧
        offsL.length = E0 + 1 ∧ offsL.getD 0 0 = 0 ∧ offsL.getD E0 0 = flatL.length ∧
        (∀ e < E0, offsL.getD e 0 ≤ offsL.getD (e + 1) 0) ∧
        (∀ u ∈ flatL, u + 1 < 2 ^ w) ∧
        baseT1 + t1L.length < 2 ^ w ∧ baseVCls + vClsL.length < 2 ^ w ∧
        corners + cornersL.length < 2 ^ w ∧ offs + offsL.length < 2 ^ w ∧
        flat + flatL.length < 2 ^ w⌝ *
      Assn.list baseT1 t1L * Assn.list baseVCls vClsL * Assn.list corners cornersL *
      Assn.list offs offsL * Assn.list flat flatL *
      Assn.free t0 cap * Assn.free t1 cap * Assn.free t2 cap * Assn.free lb cap
  post := fun (M, E0, cap, t1L, vClsL, cornersL, offsL, flatL) args ret =>
    ⨆ (baseT1 : ℕ) (baseVCls : ℕ) (corners : ℕ) (offs : ℕ) (flat : ℕ)
      (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ),
      ⌜args = [E0, baseT1, baseVCls, corners, offs, flat, t0, t1, t2, lb] ∧
        ∃ hB : 4 * (csrEdgeLists E0 offsL flatL).length ≤ M.F,
          let B := mkBandSkelDet M vClsL cornersL (csrEdgeLists E0 offsL flatL) hB
          ret = B.F⌝ *
      Assn.list baseT1 t1L * Assn.list baseVCls vClsL * Assn.list corners cornersL *
      Assn.list offs offsL * Assn.list flat flatL *
      (if hB : 4 * (csrEdgeLists E0 offsL flatL).length ≤ M.F then
        let B := mkBandSkelDet M vClsL cornersL (csrEdgeLists E0 offsL flatL) hB
        Assn.list t0 (tab cap B.t0N) * Assn.list t1 (tab cap B.t1N) *
        Assn.list t2 (tab cap B.t2N) * Assn.list lb (tab cap B.labN)
      else Assn.emp)

/-- Serialize `tab cap` tables of an `F`-flag `NodeMap` into its flat `NodeMap.encode` buffer
`[F] ++ t0[0..F] ++ t1[0..F] ++ t2[0..F] ++ lb[0..F]`, returning the number of words written
(`1 + 4 * F`). -/
wram_def bandEmitEncodedMap (t0, t1, t2, lb, F, out) {
  mem[out + 0] := F
  off1 := 1 + F
  off2 := off1 + F
  off3 := off2 + F
  for z in 0 .. F {
    v0 := mem[t0 + z]
    mem[out + 1 + z] := v0
    v1 := mem[t1 + z]
    mem[out + off1 + z] := v1
    v2 := mem[t2 + z]
    mem[out + off2 + z] := v2
    vl := mem[lb + z]
    mem[out + off3 + z] := vl
  }
  return 1 + 4 * F
}

/-- Specification of `bandEmitEncodedMap`. -/
def bandEmitEncodedMapSpec (w : ℕ) : Spec (NodeMap × ℕ) where
  pre := fun (M, cap) args => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (out : ℕ),
    ⌜args = [t0, t1, t2, lb, M.F, out] ∧ M.F ≤ cap ∧ cap + 4 < 2 ^ w ∧
      out + 1 + 4 * M.F < 2 ^ w⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) *
    Assn.list t2 (tab cap M.t2N) * Assn.list lb (tab cap M.labN) *
    Assn.free out (1 + 4 * M.F)
  post := fun (M, cap) args ret => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (out : ℕ),
    ⌜args = [t0, t1, t2, lb, M.F, out] ∧ ret = 1 + 4 * M.F⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) *
    Assn.list t2 (tab cap M.t2N) * Assn.list lb (tab cap M.labN) *
    Assn.list out M.encode

end

private lemma csr_offs_le_flat {E0 : ℕ} {offsL flatL : List ℕ}
    (hmono : ∀ e < E0, offsL.getD e 0 ≤ offsL.getD (e + 1) 0)
    (hend : offsL.getD E0 0 = flatL.length) :
    ∀ e ≤ E0, offsL.getD e 0 ≤ flatL.length := by
  suffices ∀ d e, e + d = E0 → offsL.getD e 0 ≤ offsL.getD E0 0 by
    intro e he; exact (this (E0 - e) e (by wr_omega)).trans (le_of_eq hend)
  intro d
  induction d with
  | zero =>
    intro e h
    have he : e = E0 := by wr_omega
    rw [he]
  | succ d ih =>
    intro e h
    exact (hmono e (by wr_omega)).trans (ih (e + 1) (by wr_omega))

private lemma csr_prefix_len {E0 : ℕ} {offsL flatL : List ℕ}
    (h0 : offsL.getD 0 0 = 0)
    (hmono : ∀ e < E0, offsL.getD e 0 ≤ offsL.getD (e + 1) 0)
    (hend : offsL.getD E0 0 = flatL.length)
    (e : ℕ) (he : e ≤ E0) :
    (((csrEdgeLists E0 offsL flatL).take e).flatMap id).length = offsL.getD e 0 := by
  induction e with
  | zero => exact h0.symm
  | succ e ih =>
    have hel : e < E0 := by wr_omega
    have hlen_csr : (csrEdgeLists E0 offsL flatL).length = E0 := by simp [csrEdgeLists]
    rw [List.take_succ_eq_append_getElem (by wr_omega), List.flatMap_append, List.length_append,
      ih (by wr_omega), List.flatMap_cons, List.flatMap_nil, List.append_nil, id_eq]
    have hle1 := hmono e hel
    have hle2 := csr_offs_le_flat hmono hend (e + 1) he
    simp only [csrEdgeLists, List.getElem_ofFn, List.length_take, List.length_drop]
    wr_omega

set_option maxHeartbeats 600000 in
public theorem bandBuildSkelTables_meets {w : ℕ} {p : Program} {f initBase subEdge : ℕ}
    (hp : p.procs[f]? = some (bandBuildSkelTables initBase subEdge))
    (hinit : Meets w p initBase ((bandInitBaseSpec w).withCost fun x _ => 420 * x.2.1 + 60))
    (hsub : Meets w p subEdge ((bandSubdivideEdgeSpec w).withCost fun x _ => 280 * x.2.2.2.2.2 + 30)) :
    Meets w p f ((bandBuildSkelTablesSpec w).withCost fun x _ =>
      500 * x.2.1 + 280 * x.2.2.2.2.2.2.2.length + 100) := by
  sep_enter ⟨M, E0, cap, t1L, vClsL, cornersL, offsL, flatL⟩ with
    hcan hcap hw ht1len hvlen ht1eq hvlt hclt hofflen hoff0 hoffE hmono hflatv hbt hbv hco hof hfl
  have hMF : M.F = 4 * E0 := hcan.1
  let M0 := mkBaseNodeMapDet M vClsL cornersL
  have hM0F : M0.F = 4 * E0 := hMF
  let edgeLs := csrEdgeLists E0 offsL flatL
  have hB_le : 4 * edgeLs.length ≤ M.F := by simp [edgeLs, csrEdgeLists, hMF]
  let edges := mkEdgeSubList M0 edgeLs hB_le
  have hedges_len : edges.length = E0 := by simp [edges, mkEdgeSubList, edgeLs, csrEdgeLists]
  let stepAt (e : ℕ) := subEdgesDet M0 (edges.take e)
  have hstepAt0 : (stepAt 0).1 = M0 := rfl
  have hstepAtF : ∀ e ≤ E0, (stepAt e).1.F = 4 * E0 + 4 * offsL.getD e 0 := by
    intro e he
    have hmap : (edges.take e).map Prod.snd = edgeLs.take e := by
      apply List.ext_getElem
      · simp [hedges_len, edgeLs, csrEdgeLists]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_take, edges, mkEdgeSubList, List.getElem_ofFn]
        rfl
    have hfl_eq : ((edges.take e).flatMap Prod.snd).length =
        ((edgeLs.take e).flatMap id).length := by
      rw [← hmap, List.flatMap_map]; rfl
    rw [subEdgesDet_F, hfl_eq, csr_prefix_len hoff0 hmono hoffE e he, hM0F]
  sep_step from (M, E0, cap, t1L, vClsL, cornersL)
  sep_for (fun e (st : ℕ × ℕ × ℕ) =>
    ⟨[E0, baseT1, baseVCls, corners, offs, flat, t0, t1, t2, lb,
      (stepAt e).1.F, e, st.1, st.2.1, st.2.2],
     e ≤ E0, 70 * (E0 - e) + 280 * (flatL.length - offsL.getD e 0) + 5,
     [Assn.list baseT1 t1L, Assn.list baseVCls vClsL, Assn.list corners cornersL,
      Assn.list offs offsL, Assn.list flat flatL,
      Assn.list t0 (tab cap (stepAt e).1.t0N), Assn.list t1 (tab cap (stepAt e).1.t1N),
      Assn.list t2 (tab cap (stepAt e).1.t2N), Assn.list lb (tab cap (stepAt e).1.labN)]⟩)
    with ⟨st0, en0, len0⟩
  · have hel : e < E0 := by wr_omega
    have hFe := hstepAtF e (by wr_omega)
    have hFe1 := hstepAtF (e + 1) (by wr_omega)
    have hst_le : offsL.getD e 0 ≤ offsL.getD (e + 1) 0 := hmono e hel
    have hen_le : offsL.getD (e + 1) 0 ≤ flatL.length := csr_offs_le_flat hmono hoffE (e + 1) (by wr_omega)
    have hst_get : offsL[e]'(by wr_omega) = offsL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hen_get : offsL[e + 1]'(by wr_omega) = offsL.getD (e + 1) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hstep_eq : (stepAt (e + 1)).1 =
        (stepAt e).1.subdivideEdgeList ⟨4 * e, by rw [hFe]; wr_omega⟩
          ((flatL.drop (offsL.getD e 0)).take (offsL.getD (e + 1) 0 - offsL.getD e 0)) := by
      have htke : edges.take (e + 1) = edges.take e ++ [edges[e]'(by wr_omega)] :=
        List.take_succ_eq_append_getElem (by wr_omega)
      change (subEdgesDet M0 (edges.take (e + 1))).1 = _
      rw [htke]
      unfold subEdgesDet
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      have hemb_eq : (stepAt e).2 (edges[e]'(by wr_omega)).1 = ⟨4 * e, by rw [hFe]; wr_omega⟩ := by
        apply Fin.ext
        rw [subEdgesDet_emb_val]
        simp [edges, mkEdgeSubList]
      change (stepAt e).1.subdivideEdgeList ((stepAt e).2 (edges[e]'(by wr_omega)).1) _ = _
      rw [hemb_eq]
      congr 1
      simp only [edges, mkEdgeSubList, edgeLs, csrEdgeLists, Fin.getElem_fin, List.getElem_ofFn]; rfl
    have hsub_vals : ∀ u ∈ (flatL.drop (offsL.getD e 0)).take (offsL.getD (e + 1) 0 - offsL.getD e 0),
        u + 1 < 2 ^ w := fun u hu => hflatv u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
    sep_step
    sep_step
    sep_step
    sep_step from ⟨(stepAt e).1, cap, ⟨4 * e, by rw [hFe]; wr_omega⟩, flatL, offsL.getD e 0,
      offsL.getD (e + 1) 0 - offsL.getD e 0⟩
    all_goals try rw [hstep_eq]
    all_goals try assumption
  · have hfin : (stepAt E0).1 = mkBandSkelDet M vClsL cornersL edgeLs hB_le := by
      change (subEdgesDet M0 (edges.take E0)).1 = (subEdgesDet M0 edges).1
      rw [List.take_of_length_le (le_of_eq hedges_len)]
    have hdif : (if hB : 4 * (csrEdgeLists E0 offsL flatL).length ≤ M.F then
        let B := mkBandSkelDet M vClsL cornersL (csrEdgeLists E0 offsL flatL) hB
        Assn.list t0 (tab cap B.t0N) * Assn.list t1 (tab cap B.t1N) *
        Assn.list t2 (tab cap B.t2N) * Assn.list lb (tab cap B.labN)
      else Assn.emp) =
        Assn.list t0 (tab cap (stepAt E0).1.t0N) * Assn.list t1 (tab cap (stepAt E0).1.t1N) *
        Assn.list t2 (tab cap (stepAt E0).1.t2N) * Assn.list lb (tab cap (stepAt E0).1.labN) := by
      rw [dite_eq_left hB_le, ← hfin]
    sep_run
    · rw [hdif]
      sep_entail
    · exact ⟨hB_le, by rw [hfin]⟩

set_option maxHeartbeats 400000 in
public theorem bandEmitEncodedMap_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bandEmitEncodedMap) :
    Meets w p f ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50) := by
  sep_enter ⟨M, cap⟩ with hcap hw hout
  let F := M.F
  have hEncLen : M.encode.length = 1 + 4 * F := by
    simp [NodeMap.encode, Map.encode, F]; wr_omega
  have hEncGet : ∀ (i : ℕ) (hi : i < 1 + 4 * F),
      M.encode[i]'(hEncLen ▸ hi) =
        if i = 0 then F
        else if i < 1 + F then M.t0N (i - 1)
        else if i < 1 + 2 * F then M.t1N (i - 1 - F)
        else if i < 1 + 3 * F then M.t2N (i - 1 - 2 * F)
        else M.labN (i - 1 - 3 * F) := by
    intro i hi
    simp only [NodeMap.encode, Map.encode, List.cons_append]
    rcases i with _ | j
    · simp [F]
    · simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hlen0 : (List.ofFn fun z : Fin M.F => (M.t0 z).1).length = F := by simp [F]
      have hlen1 : (List.ofFn fun z : Fin M.F => (M.t1 z).1).length = F := by simp [F]
      have hlen2 : (List.ofFn fun z : Fin M.F => (M.t2 z).1).length = F := by simp [F]
      by_cases h0 : j < F
      · rw [ite_eq_left (by wr_omega)]
        rw [List.getElem_append_left (by simp [hlen0, hlen1, hlen2]; wr_omega),
            List.getElem_append_left (by simp [hlen0, hlen1]; wr_omega),
            List.getElem_append_left (by rw [hlen0]; exact h0)]
        simp [Map.t0N, h0, F]
      · rw [ite_eq_right (by wr_omega)]
        by_cases h1 : j < 2 * F
        · rw [ite_eq_left (by wr_omega)]
          rw [List.getElem_append_left (by simp [hlen0, hlen1, hlen2]; wr_omega),
              List.getElem_append_left (by simp [hlen0, hlen1]; wr_omega),
              List.getElem_append_right (by rw [hlen0]; wr_omega)]
          simp [Map.t1N, hlen0, show j - F < M.F by wr_omega, F]
        · rw [ite_eq_right (by wr_omega)]
          by_cases h2 : j < 3 * F
          · rw [ite_eq_left (by wr_omega)]
            rw [List.getElem_append_left (by simp [hlen0, hlen1, hlen2]; wr_omega),
                List.getElem_append_right (by simp [hlen0, hlen1]; wr_omega)]
            simp only [List.length_append, hlen0, hlen1, List.getElem_ofFn, Map.t2N,
              show j - 2 * F < M.F by wr_omega, dite_true]
            congr 2; ext; dsimp [F]; wr_omega
          · rw [ite_eq_right (by wr_omega)]
            rw [List.getElem_append_right (by simp [hlen0, hlen1, hlen2]; wr_omega)]
            simp only [List.length_append, hlen0, hlen1, hlen2, List.getElem_ofFn, NodeMap.labN,
              show j - 3 * F < M.F by wr_omega, dite_true]
            congr 2; ext; dsimp [F]; wr_omega
  let bufAt (z : ℕ) : List ℕ := tab (1 + 4 * F) fun i =>
    if i = 0 then F
    else if 1 ≤ i ∧ i < 1 + z then M.t0N (i - 1)
    else if 1 + F ≤ i ∧ i < 1 + F + z then M.t1N (i - 1 - F)
    else if 1 + 2 * F ≤ i ∧ i < 1 + 2 * F + z then M.t2N (i - 1 - 2 * F)
    else if 1 + 3 * F ≤ i ∧ i < 1 + 3 * F + z then M.labN (i - 1 - 3 * F)
    else 0
  have hfree : Assn.free out (1 + 4 * F) = Assn.list out (tab (1 + 4 * F) fun _ => 0) := by
    simp [Assn.free, surf_replicate_eq_tab]
  sep_apply hfree
  sep_step
  have hset_hdr : (tab (1 + 4 * F) fun _ => 0).set 0 F = bufAt 0 := by
    rw [surf_tab_set]; refine surf_tab_congr fun i _ => ?_
    simp only [Function.update_apply]; split_ifs <;> first | rfl | wr_omega
  rw [hset_hdr]
  sep_step; sep_step; sep_step
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[t0, t1, t2, lb, F, out, 1 + F, 1 + F + F, 1 + F + F + F, z, st.1, st.2.1, st.2.2.1, st.2.2.2],
     z ≤ F, 120 * (F - z) + 12,
     [Assn.list t0 (tab cap M.t0N), Assn.list t1 (tab cap M.t1N),
      Assn.list t2 (tab cap M.t2N), Assn.list lb (tab cap M.labN),
      Assn.list out (bufAt z)]⟩) with ⟨v00, v10, v20, vl0⟩
  · have hz : z < F := by wr_omega
    have hbufLen : (bufAt z).length = 1 + 4 * F := surf_length_tab _ _
    have hset_step : ((((bufAt z).set (z + 1) (M.t0N z)).set (F + z + 1) (M.t1N z)).set
        (F + F + z + 1) (M.t2N z)).set (F + F + F + z + 1) (M.labN z) = bufAt (z + 1) := by
      simp only [bufAt, surf_tab_set]
      refine surf_tab_congr fun i _ => ?_
      simp only [Function.update_apply]
      by_cases h3 : i = F + F + F + z + 1
      · subst h3; rw [ite_eq_left rfl, ite_eq_right (by wr_omega), ite_eq_right (by wr_omega),
          ite_eq_right (by wr_omega), ite_eq_right (by wr_omega), ite_eq_left (by wr_omega)]
        congr 1; wr_omega
      · rw [ite_eq_right h3]
        by_cases h2 : i = F + F + z + 1
        · subst h2; rw [ite_eq_left rfl, ite_eq_right (by wr_omega), ite_eq_right (by wr_omega),
            ite_eq_right (by wr_omega), ite_eq_left (by wr_omega)]
          congr 1; wr_omega
        · rw [ite_eq_right h2]
          by_cases h1 : i = F + z + 1
          · subst h1; rw [ite_eq_left rfl, ite_eq_right (by wr_omega), ite_eq_right (by wr_omega),
              ite_eq_left (by wr_omega)]
            congr 1; wr_omega
          · rw [ite_eq_right h1]
            by_cases h0 : i = z + 1
            · subst h0; rw [ite_eq_left rfl, ite_eq_right (by wr_omega), ite_eq_left (by wr_omega)]
              rfl
            · rw [ite_eq_right h0]
              split_ifs <;> first | rfl | wr_omega
    sep_step; obtain rfl : v0 = M.t0N z := hv0.trans (surf_getElem_tab _ _ _ _)
    sep_step
    sep_step; obtain rfl : v1 = M.t1N z := hv1.trans (surf_getElem_tab _ _ _ _)
    sep_step
    sep_step; obtain rfl : v2 = M.t2N z := hv2.trans (surf_getElem_tab _ _ _ _)
    sep_step
    sep_step; obtain rfl : vl = M.labN z := hvl.trans (surf_getElem_tab _ _ _ _)
    sep_run
  · have hbuf_eq : bufAt F = M.encode := by
      apply List.ext_getElem
      · simp [bufAt, hEncLen]
      · intro i h1 h2
        have hi : i < 1 + 4 * F := by simpa [bufAt] using h1
        rw [hEncGet i hi]
        simp only [bufAt, surf_getElem_tab]
        split_ifs <;> first | rfl | wr_omega
    rw [hbuf_eq]
    sep_run

end MinorDecomp
