/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
public import MinorDecomp.Nest.BandAlgoGlueOuter
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Helpers and Size Bounds for Handle Lemma 10.7 (`BandAlgoLetterHandleRunCropMath`)

Re-exports the 23 band-kind-independent Stage (a) framing, table/trace bridge, and cylinder size
bound lemmas from `BandAlgoLetterCrossRunCropMath`, adds the offset-generalized transaction
pullback helpers (`lhRun_vInv_agree_cropTx`, `lhRun_cropTx_encode_le`), and defines the explicit
linear space/time bounds (`lhRunCropSpace`, `lhRunCropCost`) for `lhRunCrop`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Re-exported Kind-Independent Stage (a) Lemmas -/

public section

alias lhRun_free_split := lcRun_free_split
alias lhRun_free_split_add := lcRun_free_split_add
alias lhRun_list_pad_split := lcRun_list_pad_split
alias lhRun_encParts_split1 := lcRun_encParts_split1
alias lhRun_encParts_split2 := lcRun_encParts_split2
alias lhRun_tab_t0_merge := lcRun_tab_t0_merge
alias lhRun_tab_t1_merge := lcRun_tab_t1_merge
alias lhRun_tab_t2_merge := lcRun_tab_t2_merge
alias lhRun_tab_lab_merge := lcRun_tab_lab_merge
alias lhRun_nodeMask_01 := lcRun_nodeMask_01
alias lhRun_nodeMask_length := lcRun_nodeMask_length
alias lhRun_isNode_eq := lcRun_isNode_eq
alias lhRun_edgeCellTab_length := lcRun_edgeCellTab_length
alias lhRun_edgeCellTab_lt := lcRun_edgeCellTab_lt
alias lhRun_traceCycle_cyl_eq := lcRun_traceCycle_cyl_eq
alias lhRun_peel_labN_map := lcRun_peel_labN_map
alias lhRun_part_len_le_encParts := lcRun_part_len_le_encParts
alias lhRun_n_le_rend := lcRun_n_le_rend
alias lhRun_cells_flat_le_rend := lcRun_cells_flat_le_rend
alias lhRun_cyl_sum_rays_le := lcRun_cyl_sum_rays_le
alias lhRun_vInv_agree_list := lcRun_vInv_agree_list

/-! ## 2. Offset-Generalized Transaction Pullback Helpers -/

theorem lhRun_vInv_agree_cropTx {n m s r : ℕ} {vMask eMask bA bB vInv eInv : List ℕ}
    {Ps : List Path}
    (hvInv : ∀ v < n, vMask.getD v 0 ≠ 0 → vInv.getD v 0 = (ascCompactList n vMask).idxOf v)
    (heInv : ∀ e < m, eMask.getD e 0 ≠ 0 → eInv.getD e 0 = (ascCompactList m eMask).idxOf e)
    (hPs : ∀ j < r,
      let Q := Ps.getD (s + j) ⟨[], []⟩
      let ba := bA.getD j 0
      let bb := bB.getD j 0
      Q.edges.length + 1 = Q.verts.length ∧ ba + bb + 1 < Q.verts.length ∧
      (∀ v ∈ Q.verts, v < n) ∧ (∀ e ∈ Q.edges, e < m) ∧
      (∀ v ∈ (Q.verts.drop ba).take (Q.verts.length - bb - ba), vMask.getD v 0 ≠ 0) ∧
      (∀ e ∈ (Q.edges.drop ba).take (Q.verts.length - bb - ba - 1), eMask.getD e 0 ≠ 0)) :
    lcCropTxDet Ps s r bA bB vInv eInv =
      ⟨(List.range r).map fun j =>
        cropLinkagePathDet (bA.getD j 0) (bB.getD j 0)
          (ascInvTable n (ascCompactList n vMask)) (ascInvTable m (ascCompactList m eMask))
          (Ps.getD (s + j) ⟨[], []⟩)⟩ := by
  simp only [lcCropTxDet, Transaction.mk.injEq]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  obtain ⟨hE, hba, hvlt, helt, hvm, hem⟩ := hPs j hj
  wr_set Q := Ps.getD (s + j) ⟨[], []⟩
  wr_set ba := bA.getD j 0
  wr_set bb := bB.getD j 0
  have hv1 := lcCropPath_verts ba bb vInv eInv Q (by wr_omega)
  have hv2 := lcCropPath_verts ba bb (ascInvTable n (ascCompactList n vMask))
    (ascInvTable m (ascCompactList m eMask)) Q (by wr_omega)
  have he1 := lcCropPath_edges ba bb vInv eInv Q hE (by wr_omega)
  have he2 := lcCropPath_edges ba bb (ascInvTable n (ascCompactList n vMask))
    (ascInvTable m (ascCompactList m eMask)) Q hE (by wr_omega)
  cases h1 : cropLinkagePathDet ba bb vInv eInv Q with
  | mk vs1 es1 =>
    cases h2 : cropLinkagePathDet ba bb (ascInvTable n (ascCompactList n vMask))
        (ascInvTable m (ascCompactList m eMask)) Q with
    | mk vs2 es2 =>
      rw [h1] at hv1 he1; rw [h2] at hv2 he2
      dsimp only at hv1 he1 hv2 he2
      rw [Path.mk.injEq]
      constructor
      · rw [hv1, hv2]
        apply List.map_congr_left
        intro v hv
        have hlt := hvlt v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
        rw [hvInv v hlt (hvm v hv), List.getD_eq_getElem _ _ (by simp [ascInvTable, hlt])]
        simp [ascInvTable]
      · rw [he1, he2]
        apply List.map_congr_left
        intro e he
        have hlt := helt e (List.mem_of_mem_drop (List.mem_of_mem_take he))
        rw [heInv e hlt (hem e he), List.getD_eq_getElem _ _ (by simp [ascInvTable, hlt])]
        simp [ascInvTable]

theorem lhRun_cropTx_encode_le {s r : ℕ} {bA bB vInv eInv : List ℕ} {Ps : List Path}
    (hsr : s + r ≤ Ps.length)
    (hPs : ∀ j < r,
      let Q := Ps.getD (s + j) ⟨[], []⟩
      Q.edges.length + 1 = Q.verts.length ∧ bA.getD j 0 + bB.getD j 0 + 1 < Q.verts.length) :
    (lcCropTxDet Ps s r bA bB vInv eInv).encode.length ≤ (Transaction.mk Ps).encode.length := by
  simp only [Transaction.encode, List.length_cons, lcCropTxDet]
  have hle : (((List.range r).map fun j =>
      cropLinkagePathDet (bA.getD j 0) (bB.getD j 0) vInv eInv (Ps.getD (s + j) ⟨[], []⟩)).flatMap
      Path.encode).length ≤ (Ps.flatMap Path.encode).length := by
    have hsplit : (Ps.flatMap Path.encode).length =
        ((Ps.take s).flatMap Path.encode).length +
        (((Ps.drop s).take r).flatMap Path.encode).length +
        ((Ps.drop (s + r)).flatMap Path.encode).length := by
      have h1 : Ps = Ps.take s ++ (Ps.drop s).take r ++ Ps.drop (s + r) := by
        conv_lhs => rw [← List.take_append_drop s Ps]
        rw [List.append_assoc]; congr 1
        conv_lhs => rw [← List.take_append_drop r (Ps.drop s)]
        rw [List.drop_drop]
      conv_lhs => rw [h1]
      rw [List.flatMap_append, List.flatMap_append, List.length_append, List.length_append]
    suffices (((List.range r).map fun j =>
        cropLinkagePathDet (bA.getD j 0) (bB.getD j 0) vInv eInv (Ps.getD (s + j) ⟨[], []⟩)).flatMap
        Path.encode).length ≤ (((Ps.drop s).take r).flatMap Path.encode).length by wr_omega
    clear hsplit
    induction r with
    | zero => simp
    | succ k ih =>
      have hk : k < (Ps.drop s).length := by simp; wr_omega
      have hsk : s + k < Ps.length := by wr_omega
      have ih' := ih (by wr_omega) (fun j hj => hPs j (by wr_omega))
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_singleton, List.length_append,
        List.take_succ_eq_append_getElem hk, List.flatMap_append, List.flatMap_singleton,
        List.length_append]
      obtain ⟨hE, hba⟩ := hPs k (by wr_omega)
      rw [List.getD_eq_getElem _ _ hsk] at hE hba ⊢
      have hdrop_eq : (Ps.drop s)[k]'hk = Ps[s + k]'hsk := List.getElem_drop
      rw [hdrop_eq]
      have hlv := lcCropPath_verts_length (bA.getD k 0) (bB.getD k 0) vInv eInv Ps[s + k] (by wr_omega)
      have hle' := lcCropPath_edges_length (bA.getD k 0) (bB.getD k 0) vInv eInv Ps[s + k] hE (by wr_omega)
      have hPenc : Ps[s + k].encode.length = 2 + Ps[s + k].verts.length + Ps[s + k].edges.length :=
        (glue_path_encode_fields Ps[s + k]).2.2.1
      have hCenc : (cropLinkagePathDet (bA.getD k 0) (bB.getD k 0) vInv eInv Ps[s + k]).encode.length =
          2 + (cropLinkagePathDet (bA.getD k 0) (bB.getD k 0) vInv eInv Ps[s + k]).verts.length +
            (cropLinkagePathDet (bA.getD k 0) (bB.getD k 0) vInv eInv Ps[s + k]).edges.length :=
        (glue_path_encode_fields _).2.2.1
      wr_omega
  wr_omega

end

/-! ## 3. Explicit Linear Space and Cost Bounds for Stage (a) -/

@[expose] public section

/-- Explicit linear heap space (in words) consumed by Stage (a) (`lhRunCrop`). -/
def lhRunCropSpace (cylLen linkLen : ℕ) : ℕ :=
  200 * cylLen + 4 * linkLen + 300

/-- Explicit linear time cost (with numeral constant) of Stage (a) (`lhRunCrop`). -/
def lhRunCropCost (cylLen linkLen : ℕ) : ℕ :=
  24000 * cylLen + 800 * linkLen + 15000

end

end MinorDecomp
