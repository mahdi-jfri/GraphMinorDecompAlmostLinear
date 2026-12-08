module

public import MinorDecomp.Dyn.WramPrefixEngine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Height-Based Single-Edge Placement (`WramPlaceEdgeH`)

Implements and verifies `tdPlaceEdgeH`: a drop-in replacement for `tdPlaceEdge`
(`MinorDecomp/Dyn/WramPrefixEngine.lean`) that reads `pHeight` instead of `pDep`, so dynamic
treewidth drivers need not maintain exact node depths in steady state.

On a single root-to-node path, every proper ancestor has strictly larger `height` than its
descendant (`height_lt_of_proper_ancestor`). Hence when `topNode u` and `topNode v` are
ancestor-comparable (as holds whenever `{u, v}` shares a bag), the deeper of the two is the one
with the smaller height (`if hList[tv] < hList[tu] then tv else tu`), matching
`RootedTD.topEdgeNode`.

Main declarations:
* `tdPlaceEdgeH (idxOfP : ℕ)` (`args = [pTop, pHeight, pBagLen, pBag, pEdges, B, u, v]`):
  deterministic `O(B + 1)` Word-RAM procedure placing `{u, v}` into `edges[x]`.
* `TdPlaceEdgeHIn`, `tdPlaceEdgeHNode`, `tdPlaceEdgeHSpec`, `tdPlaceEdgeH_meets`.
* `depth_lt_of_proper_ancestor`, `height_lt_of_proper_ancestor`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section PlaceEdgeH

private lemma depth_eq_of_step_iter {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) : ∀ j (x y : V), T.step^[j] (some x) = some y → T.depth x = T.depth y + j
  | 0, x, y, h => by rw [Function.iterate_zero_apply] at h; rw [Option.some.inj h]; rfl
  | j + 1, x, y, h => by
    rw [Function.iterate_succ_apply] at h
    cases hp : T.parent x with
    | none =>
      rw [show T.step (some x) = none from hp] at h
      have hnone : ∀ r, T.step^[r] none = none := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply]; exact ihr
      rw [hnone] at h; cases h
    | some p =>
      rw [show T.step (some x) = some p from hp] at h
      have := T.depth_eq_succ_of_parent hp
      have := depth_eq_of_step_iter T j p y h
      wr_omega

/-- On a rooted tree, every proper ancestor has strictly smaller depth than its descendant. -/
lemma depth_lt_of_proper_ancestor {V : Type*} [Fintype V] [DecidableEq V]
    {T : RootedTree V} {a b : V} (hanc : T.Ancestor a b) (hne : a ≠ b) :
    T.depth a < T.depth b := by
  rcases hanc with ⟨k, hk⟩
  cases k with
  | zero => exact absurd (Option.some.inj hk).symm hne
  | succ k' =>
    have := depth_eq_of_step_iter T (k' + 1) b a hk
    wr_omega

/-- On a rooted tree, every proper ancestor has strictly larger height than its descendant. -/
lemma height_lt_of_proper_ancestor {V : Type*} [Fintype V] [DecidableEq V]
    {T : RootedTree V} {a b : V} (hanc : T.Ancestor a b) (hne : a ≠ b) :
    T.height b < T.height a := by
  have hd_lt := depth_lt_of_proper_ancestor hanc hne
  unfold RootedTree.height
  obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _ ⟨b, T.self_mem_subtree b⟩
    (fun q => T.depth q - T.depth b + 1)
  rw [hqe]
  have hanc_bq : T.Ancestor b q := (T.mem_subtree_iff).mp hq
  have hq_a : q ∈ T.subtree a := (T.mem_subtree_iff).mpr (T.ancestor_trans hanc hanc_bq)
  have hdq := T.depth_le_of_ancestor hanc_bq
  have hle_sup := Finset.le_sup (f := fun q => T.depth q - T.depth a + 1) hq_a
  wr_omega

/-- Places a single undirected edge `(u, v)` into `edgeMat[x]` where `x` is the deeper of
`top[u]` and `top[v]` (selected by smaller `height`: `if height[tv] < height[tu] then tv else tu`),
in `O(B + 1)` time. -/
wram_def tdPlaceEdgeH (idxOfP : ℕ) (pTop, pHeight, pBagLen, pBag, pEdges, B, u, v) {
  tu := mem[pTop + u]
  tv := mem[pTop + v]
  hu := mem[pHeight + tu]
  hv := mem[pHeight + tv]
  c := hv < hu
  x := c * tv + (1 - c) * tu
  lx := mem[pBagLen + x]
  px := pBag + x * B
  i := idxOfP(px, lx, u)
  j := idxOfP(px, lx, v)
  pe := pEdges + x * (B * B)
  mem[pe + i * B + j] := 1
  mem[pe + j * B + i] := 1
  return x
}

/-- Input bundle for `tdPlaceEdgeHSpec`. -/
structure TdPlaceEdgeHIn where
  cap : ℕ
  n : ℕ
  B : ℕ
  u : ℕ
  v : ℕ
  topList : List ℕ
  heightList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  H : FinGraph

/-- Node slot chosen by `tdPlaceEdgeH`: the one with strictly smaller height, breaking ties to
`top[u]`. -/
def tdPlaceEdgeHNode (d : TdPlaceEdgeHIn) : ℕ :=
  let tu := d.topList.getD d.u 0
  let tv := d.topList.getD d.v 0
  if d.heightList.getD tv 0 < d.heightList.getD tu 0 then tv else tu

/-- Specification of `tdPlaceEdgeH` (`args = [pTop, pHeight, pBagLen, pBag, pEdges, B, u, v]`). -/
def tdPlaceEdgeHSpec (ws : ℕ) : Spec TdPlaceEdgeHIn where
  pre := fun d args =>
    ⨆ (pTop : ℕ) (pHeight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      let x := tdPlaceEdgeHNode d
      let tu := d.topList.getD d.u 0
      let tv := d.topList.getD d.v 0
      ⌜args = [pTop, pHeight, pBagLen, pBag, pEdges, d.B, d.u, d.v] ∧
        d.u < d.n ∧ d.v < d.n ∧ d.u ≠ d.v ∧
        d.topList.length = d.n ∧ d.heightList.length = d.cap ∧ d.blList.length = d.cap ∧
        d.bagFlat.length = d.cap * d.B ∧ d.edgesFlat.length = d.cap * (d.B * d.B) ∧
        tu < d.cap ∧ tv < d.cap ∧
        d.H.IsCanonical ∧ d.H.verts.card ≤ d.B ∧ d.u ∈ d.H.verts ∧ d.v ∈ d.H.verts ∧
        d.blList.getD x 0 = d.H.verts.card ∧
        flatRow d.bagFlat d.B x = encodeBagRow d.B d.H.verts ∧
        flatRow d.edgesFlat (d.B * d.B) x = encodeClAdj d.B d.H ∧
        d.cap * (d.B * d.B) + d.n + 32 < 2 ^ ws⌝ *
      Assn.list pTop d.topList * Assn.list pHeight d.heightList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat
  post := fun d args xOut =>
    ⨆ (pTop : ℕ) (pHeight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      let x := tdPlaceEdgeHNode d
      let H' : FinGraph := ⟨d.H.verts, insert s(d.u, d.v) d.H.edges⟩
      ⌜args = [pTop, pHeight, pBagLen, pBag, pEdges, d.B, d.u, d.v] ∧ xOut = x⌝ *
      Assn.list pTop d.topList * Assn.list pHeight d.heightList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat *
      Assn.list pEdges (flatSetRow d.edgesFlat (d.B * d.B) x (encodeClAdj d.B H'))

/-- Verification of `tdPlaceEdgeH` in `O(B + 1)` time. -/
theorem tdPlaceEdgeH_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ}
    {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (tdPlaceEdgeH idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Tidx xs.length))
    (hidx_mono : ∀ a b, a ≤ b → Tidx a ≤ Tidx b) :
    Meets ws prog f ((tdPlaceEdgeHSpec ws).withCost fun d _ => 2 * Tidx d.B + 120) := by
  sep_enter d with hu hv huv htlen hhlen hbllen hbaglen hedgelen htu_cap htv_cap
    hHcan hHcard huH hvH hblx hbagx hedgex hws
  sep_words
  wr_set tu := d.topList.getD d.u 0
  wr_set tv := d.topList.getD d.v 0
  wr_set x := tdPlaceEdgeHNode d
  have htu_get : d.topList[d.u]'(by wr_omega) = tu := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have htv_get : d.topList[d.v]'(by wr_omega) = tv := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hhu_get : d.heightList[tu]'(by wr_omega) = d.heightList.getD tu 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hhv_get : d.heightList[tv]'(by wr_omega) = d.heightList.getD tv 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hx_cap : x < d.cap := by dsimp only [x, tdPlaceEdgeHNode]; split_ifs <;> assumption
  have hB_pos : 0 < d.B := by
    have : 0 < d.H.verts.card := Finset.card_pos.mpr ⟨d.u, huH⟩; wr_omega
  have hB_le_BB : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
  have hcapB_le : d.cap * d.B ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_left d.cap hB_le_BB
  have hcap_le_capBB : d.cap ≤ d.cap * (d.B * d.B) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hB_pos hB_pos)
  have hBB_le_capBB : d.B * d.B ≤ d.cap * (d.B * d.B) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hpT_u : pTop + d.u < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpT_v : pTop + d.v < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpH_u : pHeight + tu < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpH_v : pHeight + tv < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_x : pBagLen + x < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hxB_ws : x * d.B < 2 ^ ws := by have := Nat.mul_lt_mul_of_pos_right hx_cap hB_pos; wr_omega
  have hBB_ws : d.B * d.B < 2 ^ ws := by wr_omega
  have hxBB_ws : x * (d.B * d.B) < 2 ^ ws := by
    have := Nat.mul_lt_mul_of_pos_right hx_cap (Nat.mul_pos hB_pos hB_pos); wr_omega
  have hpx_ws : pBag + x * d.B < 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) hB_pos))
    have : x * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right hx_cap hB_pos; wr_omega
  have hpe_end : pEdges + x * (d.B * d.B) + d.B * d.B ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos)))
    have : (x + 1) * (d.B * d.B) ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_right _ hx_cap
    have : x * (d.B * d.B) + d.B * d.B = (x + 1) * (d.B * d.B) := by ring
    wr_omega
  wr_set vs := d.H.verts.sort (· ≤ ·)
  wr_set i := vs.idxOf d.u
  wr_set j := vs.idxOf d.v
  have hi_lt : i < vs.length := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr huH)
  have hj_lt : j < vs.length := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr hvH)
  have hvs_len : vs.length = d.H.verts.card := Finset.length_sort _
  have hvs_len' : d.H.verts.card = vs.length := hvs_len.symm
  have hvs_ws : vs.length + 2 < 2 ^ ws := by wr_omega
  have hi_B : i < d.B := by wr_omega
  have hj_B : j < d.B := by wr_omega
  have hiB_lt : i * d.B + j < d.B * d.B := by
    have : (i + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B hi_B
    have : i * d.B + d.B = (i + 1) * d.B := by ring
    wr_omega
  have hjB_lt : j * d.B + i < d.B * d.B := by
    have : (j + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B hj_B
    have : j * d.B + d.B = (j + 1) * d.B := by ring
    wr_omega
  have hTidx_le : (Tidx vs.length : ℤ) ≤ Tidx d.B := Nat.cast_le.mpr (hidx_mono _ _ (by wr_omega))
  have hset_eq : setSymAdj d.B (encodeClAdj d.B d.H) i j =
      encodeClAdj d.B ⟨d.H.verts, insert s(d.u, d.v) d.H.edges⟩ :=
    setSymAdj_encodeClAdj hHcan hHcard huH hvH huv
  have hlen_adj : (encodeClAdj d.B d.H).length = d.B * d.B := encodeClAdj_length d.B d.H
  have hiB_len : i * d.B + j < (encodeClAdj d.B d.H).length := by wr_omega
  have hjB_len : j * d.B + i < ((encodeClAdj d.B d.H).set (i * d.B + j) 1).length := by rw [List.length_set]; wr_omega
  have hiB_ws : i * d.B < 2 ^ ws := by wr_omega
  have hjB_ws : j * d.B < 2 ^ ws := by wr_omega
  have hpe1_ws : pEdges + x * (d.B * d.B) + i * d.B < 2 ^ ws := by wr_omega
  have hpe2_ws : pEdges + x * (d.B * d.B) + i * d.B + j < 2 ^ ws := by wr_omega
  have hpe3_ws : pEdges + x * (d.B * d.B) + j * d.B < 2 ^ ws := by wr_omega
  have hpe4_ws : pEdges + x * (d.B * d.B) + j * d.B + i < 2 ^ ws := by wr_omega
  wr_set cVal := if d.heightList.getD tv 0 < d.heightList.getD tu 0 then 1 else 0
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hc_le : cVal ≤ 1 := by dsimp only [cVal]; split_ifs <;> wr_omega
  have h1c_ws : 1 - cVal < 2 ^ ws := by wr_omega
  have hsel_eq : cVal * tv + (1 - cVal) * tu = x := by
    dsimp only [cVal, x, tdPlaceEdgeHNode]
    change (if d.heightList.getD tv 0 < d.heightList.getD tu 0 then 1 else 0) * tv +
      (1 - if d.heightList.getD tv 0 < d.heightList.getD tu 0 then 1 else 0) * tu =
      if d.heightList.getD tv 0 < d.heightList.getD tu 0 then tv else tu
    split_ifs <;> simp
  have hctv_ws : cVal * tv < 2 ^ ws := by dsimp only [cVal]; split_ifs <;> (simp; try wr_omega)
  have h1ctu_ws : (1 - cVal) * tu < 2 ^ ws := by dsimp only [cVal]; split_ifs <;> (simp; try wr_omega)
  have hsel_ws : cVal * tv + (1 - cVal) * tu < 2 ^ ws := by rw [hsel_eq]; wr_omega
  sep_step -- tu := mem[pTop + u]
  have htu1 : tu_1 = tu := by rw [htu_1, htu_get]
  subst htu1
  sep_step -- tv := mem[pTop + v]
  have htv1 : tv_1 = tv := by rw [htv_1, htv_get]
  subst htv1
  sep_step -- hu := mem[pHeight + tu]
  have hhu1 : hu_1 = d.heightList.getD tu 0 := by rw [hhu_1, hhu_get]
  subst hhu1
  sep_step -- hv := mem[pHeight + tv]
  have hhv1 : hv_1 = d.heightList.getD tv 0 := by rw [hhv_1, hhv_get]
  subst hhv1
  sep_step -- c := hv < hu
  have hc1 : c = cVal := hc
  subst hc1
  sep_step -- x := c * tv + (1 - c) * tu
  have hx1 : x_1 = x := by rw [hx_1, hsel_eq]
  subst hx1
  sep_step -- lx := mem[pBagLen + x]
  have hlx' : lx = d.H.verts.card := by
    rw [hlx, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblx
  subst hlx'
  sep_step -- px := pBag + x * B
  subst px
  sep_apply (assn_flat_split_row pBag hbaglen hx_cap)
  sep_apply (show Assn.list (pBag + x * d.B) (flatRow d.bagFlat d.B x) =
    Assn.list (pBag + x * d.B) vs *
    Assn.list (pBag + x * d.B + d.H.verts.card) (List.replicate (d.B - d.H.verts.card) 0) from by
    rw [hbagx, assn_encodeBagRow_split])
  sep_step from (vs, d.u)
  have hi1 : i_1 = i := hi_1; subst hi1
  sep_step from (vs, d.v)
  have hj1 : j_1 = j := hj_1; subst hj1
  sep_apply (show Assn.list (pBag + x * d.B) vs *
      Assn.list (pBag + x * d.B + d.H.verts.card) (List.replicate (d.B - d.H.verts.card) 0) =
    Assn.list (pBag + x * d.B) (flatRow d.bagFlat d.B x) from by rw [hbagx, assn_encodeBagRow_split])
  sep_apply (assn_flat_split_row pBag hbaglen hx_cap).symm
  sep_step -- pe := pEdges + x * (B * B)
  subst pe
  sep_apply (assn_flat_split_row pEdges hedgelen hx_cap)
  sep_apply (show Assn.list (pEdges + x * (d.B * d.B)) (flatRow d.edgesFlat (d.B * d.B) x) =
    Assn.list (pEdges + x * (d.B * d.B)) (encodeClAdj d.B d.H) from congrArg _ hedgex)
  sep_step -- mem[pe + i * B + j] := 1
  sep_step -- mem[pe + j * B + i] := 1
  sep_apply (show Assn.list (pEdges + x * (d.B * d.B))
      (((encodeClAdj d.B d.H).set (i * d.B + j) 1).set (j * d.B + i) 1) =
    Assn.list (pEdges + x * (d.B * d.B))
      (encodeClAdj d.B ⟨d.H.verts, insert s(d.u, d.v) d.H.edges⟩) from by
    change Assn.list _ (setSymAdj d.B (encodeClAdj d.B d.H) i j) = _; rw [hset_eq])
  sep_apply (assn_flat_set_row pEdges hedgelen (encodeClAdj_length d.B _) hx_cap).symm
  sep_step -- return x

end PlaceEdgeH

end MinorDecomp.Dyn
