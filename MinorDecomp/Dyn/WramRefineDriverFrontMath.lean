module

public import MinorDecomp.Dyn.WramRefineDriverPrefPhase
public import MinorDecomp.Dyn.WramRefineDriverTorsoPhase
public import MinorDecomp.Dyn.WramRefineDriverTorso
public import MinorDecomp.Dyn.WramRefineDriverClosure

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# The facts that join the first three phases of `refRefine`

The front of `refRefine` (`refRefineFront`) runs the closure phase, the torso phase and the
prefix phase. This file proves the facts that pass from one phase to the next.

* `refBagLen_le`: every bag length in the arrays of the dynamic structure is at most `B`, the
  live ones by the width and the free ones since they are `0`.
* `refBag_sub_lambdaVerts`: a bag of the prefix lies in the closure `X`.
* `refFront_prefMap`: the vertices of the bags of the prefix have indices in `X` below `|X|`.
* `refFront_rowValid`: the rows of the prefix phase are valid profile rows. This is the fact the
  blockage search uses.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

section RefFrontMath

variable {M k numColors m : ℕ} {φ : MSO2Formula numColors} {h : DynHdr} {a : DynTDArrays}
  {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ} {W : Finset (Fin m)}

/-- **Every bag length is at most `B = dynEllAut k + 1`.** A slot with a node holds the size of
its bag, which is at most `dynEllAut k + 1` by the width. A free slot holds `0`. -/
lemma refBagLen_le (hv : RefDynValid M k φ h a s D nid W) :
    ∀ x < h.cap, a.bagLen.getD x 0 ≤ dynEllAut k + 1 := by
  intro x hx
  by_cases hex : ∃ v : Fin m, nid v = x
  · obtain ⟨v, rfl⟩ := hex
    have h1 : a.bagLen.getD (nid v) 0 = (D.bag v).card := hv.clRep.bagLen_eq v
    rw [h1]
    exact hv.width_all v
  · push Not at hex
    rw [(hv.retired_zero x hx hex).1]
    wr_omega

/-- The prefix has at most `cap` nodes, since their names are distinct and below `cap`. -/
lemma refWl_length_le (hv : RefDynValid M k φ h a s D nid W) {Wl : List (Fin m)}
    (hnd : Wl.Nodup) : Wl.length ≤ h.cap := by
  have hR := hv.clRep
  have hnd' : (Wl.map nid).Nodup := hnd.map hR.nid_inj
  have hsub : (Wl.map nid).toFinset ⊆ Finset.range h.cap := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    exact Finset.mem_range.mpr (hR.nid_lt v)
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd', List.length_map, Finset.card_range] at this

/-- A bag of a node of the prefix lies in the vertex set `lambdaVerts` of the chosen pieces. -/
lemma refBag_sub_lambdaVerts {lam : Fin m → ℕ × FinGraph} {v : Fin m} (hv : v ∈ W) :
    D.bag v ⊆ lambdaVerts D W lam := fun _ hx =>
  Finset.mem_union_left _ ((RootedTD.mem_bags_iff _).mpr ⟨v, hv, hx⟩)

/-- An entry `j < |S|` of a bag row `encodeBagRow B S` is a vertex of `S`. -/
lemma refBagEntry_mem {bag : List ℕ} {B x j : ℕ} {S : Finset ℕ}
    (hrow : flatRow bag B x = encodeBagRow B S) (hS : S.card ≤ B)
    (hlen : x * B + B ≤ bag.length) (hj : j < S.card) :
    bag.getD (x * B + j) 0 ∈ S := by
  have hjB : j < B := lt_of_lt_of_le hj hS
  have hfl : j < (flatRow bag B x).length := by
    rw [flatRow, List.length_take, List.length_drop]; wr_omega
  have hget := refFlatRow_getElem hjB hlen hfl
  rw [List.getD_eq_getElem _ 0 (by wr_omega), ← hget]
  have hsort : j < (S.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hj
  have he : (flatRow bag B x)[j]'hfl = (S.sort (· ≤ ·))[j]'hsort := by
    have h2 : (flatRow bag B x).take S.card = S.sort (· ≤ ·) := by
      rw [hrow]; exact encodeBagRow_take_card hS
    have h3 := congrArg (fun l => l[j]?) h2
    simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_eq_getElem hfl,
      List.getElem?_eq_getElem hsort, Option.some.injEq] at h3
    exact h3
  rw [he]
  exact (Finset.mem_sort _).mp (List.getElem_mem hsort)

/-- **The bags of the prefix in the indices of `X`.** For a node `x` of `W` and `j` below its
bag length, the entry `j` of its bag is a vertex of `X` (`refBag_sub_lambdaVerts`), so it is
below `n = |vToX|`, and its index `vToX` is below `|X| = |xToV|` (`refVToX_mem`). -/
lemma refFront_prefMap (hv : RefDynValid M k φ h a s D nid W) {Wl : List (Fin m)}
    (hWl : Wl.toFinset = W) {inX xToV vToX : List ℕ} {X : Finset ℕ}
    (hmark : MarkSetRep s.n inX xToV vToX X) (hsub : ∀ v ∈ W, D.bag v ⊆ X) :
    ∀ x ∈ Wl.map nid, ∀ j < a.bagLen.getD x 0,
      a.bag.getD (x * (dynEllAut k + 1) + j) 0 < vToX.length ∧
      vToX.getD (a.bag.getD (x * (dynEllAut k + 1) + j) 0) 0 < xToV.length := by
  intro x hx j hj
  obtain ⟨v, hvW, rfl⟩ := List.mem_map.mp hx
  have hvW' : v ∈ W := by rw [← hWl]; exact List.mem_toFinset.mpr hvW
  have hR := hv.clRep
  have hbl : a.bagLen.getD (nid v) 0 = (D.bag v).card := hR.bagLen_eq v
  have hrow : flatRow a.bag (dynEllAut k + 1) (nid v) =
      encodeBagRow (dynEllAut k + 1) (D.bag v) := hR.bag_eq v
  have hWS := hR.wellSized
  unfold FlatTD.WellSized at hWS
  obtain ⟨-, -, -, -, -, hbagL, -⟩ := hWS
  have hbagL' : a.bag.length = h.cap * (dynEllAut k + 1) := hbagL
  have hlen : nid v * (dynEllAut k + 1) + (dynEllAut k + 1) ≤ a.bag.length := by
    have hlt : nid v < h.cap := hR.nid_lt v
    have := Nat.mul_le_mul_right (dynEllAut k + 1) hlt
    rw [Nat.succ_mul] at this
    wr_omega
  rw [hbl] at hj
  have hmem := refBagEntry_mem hrow (hv.width_all v) hlen hj
  have hX := hsub v hvW' hmem
  refine ⟨?_, (refVToX_mem hmark hX).1⟩
  rw [hmark.2.1]
  exact Finset.mem_range.mp (hv.isAnn.1.1 v hmem)

/-- **The rows of the prefix phase are valid profile rows.** Let `pd` be the input of the prefix
phase with the arrays of the dynamic structure, and let the lookup graph `pd.H` be a copy of the
torso of `X` through `xToV`. Then for each node `v` of `W`, a row that starts with
`refPrefRow pd (nid v)` is a valid profile row of `v` (`refPrefProf_rowValid`). -/
lemma refFront_rowValid (hv : RefDynValid M k φ h a s D nid W) {Wl : List (Fin m)}
    (hWl : Wl.toFinset = W) {inX xToV vToX : List ℕ} {X : Finset ℕ}
    (hmark : MarkSetRep s.n inX xToV vToX X) (hsub : ∀ v ∈ W, D.bag v ⊆ X)
    {pd : RefPrefPhaseIn} (hW : pd.W = Wl.map nid) (hbl : pd.blList = a.bagLen)
    (hbag : pd.bagFlat = a.bag) (hvx : pd.vToX = vToX) (hB : pd.B = dynEllAut k + 1)
    (hH : ∀ i < xToV.length, ∀ j < xToV.length,
      pd.H.Adj i j ↔ (torso s.adj (Finset.range s.n) X).Adj (xToV.getD i 0) (xToV.getD j 0))
    {profF : List ℕ}
    (hrows : ∀ x ∈ pd.W, (flatRow profF (pd.B * pd.B) x).take
      (pd.blList.getD x 0 * pd.blList.getD x 0) = refPrefRow pd x) :
    ∀ v ∈ W, ProfRowValid s.adj (Finset.range s.n) X D (dynEllAut k + 1) profF nid v := by
  intro v hvW
  have hR := hv.clRep
  have hvW' : v ∈ Wl := by rw [← hWl] at hvW; exact List.mem_toFinset.mp hvW
  have hrow := hrows (nid v) (by rw [hW]; exact List.mem_map_of_mem hvW')
  have hres := refPrefProf_rowValid (d := pd) (hsub v hvW)
    (by rw [hB]; exact hv.width_all v) (by rw [hbl]; exact hR.bagLen_eq v)
    (by rw [hbag, hB]; exact hR.bag_eq v) (by rw [hvx]; exact refVToX_adj hmark hH) hrow
  rwa [hB] at hres

/-- **The closure has at most `Mv` vertices for each node of `W` and each appendix.** The bags
of `W` have at most `ell + 1 ≤ Mv` vertices each, and the chosen piece of an appendix is one of
its representatives, which has at most `Mv = clMaxVerts c ell` vertices
(`clEntryValid_card_le`). -/
lemma refX_card_le {V : Type*} [Fintype V] [DecidableEq V] {ws : ℕ} {tc : ZetaTraceCtx V}
    {lamIdx : List ℕ} (htc : tc.Valid ws)
    (hlam : ∀ a ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref,
      lamIdx.getD (tc.ctx.nid a) 0 < (tc.qsOf a).length) :
    (lambdaVerts tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx)).card ≤
      (tc.ctx.Tpref.card + (tc.ctx.AT.tree.appendices tc.ctx.Tpref).card) *
        clMaxVerts tc.ctx.c tc.ctx.ell := by
  have hW := tc.ctx.hW
  have hbag : ∀ v, (tc.ctx.AT.bag v).card ≤ clMaxVerts tc.ctx.c tc.ctx.ell := fun v => by
    have := hW v
    unfold clMaxVerts
    wr_omega
  have hpiece : ∀ a ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref,
      (decodeLamEntry tc lamIdx a).2.verts.card ≤ clMaxVerts tc.ctx.c tc.ctx.ell := by
    intro a ha
    obtain ⟨-, hmem⟩ := refLam_mem (hlam a ha)
    have hrep := (htc.2.2.2.2.1 a ha).1
    exact clEntryValid_card_le
      (le_trans (Finset.card_le_card (RootedTD.adhesion_subset_bag _ a)) (hW a))
      (hrep.2.2 _ hmem)
  have h1 : (tc.ctx.AT.bags tc.ctx.Tpref).card ≤
      tc.ctx.Tpref.card * clMaxVerts tc.ctx.c tc.ctx.ell := by
    unfold RootedTD.bags
    refine le_trans Finset.card_biUnion_le ?_
    have := Finset.sum_le_card_nsmul tc.ctx.Tpref (fun v => (tc.ctx.AT.bag v).card)
      (clMaxVerts tc.ctx.c tc.ctx.ell) fun v _ => hbag v
    simpa using this
  have h2 : ((tc.ctx.AT.tree.appendices tc.ctx.Tpref).biUnion
      fun a => (decodeLamEntry tc lamIdx a).2.verts).card ≤
      (tc.ctx.AT.tree.appendices tc.ctx.Tpref).card * clMaxVerts tc.ctx.c tc.ctx.ell := by
    refine le_trans Finset.card_biUnion_le ?_
    have := Finset.sum_le_card_nsmul (tc.ctx.AT.tree.appendices tc.ctx.Tpref)
      (fun a => (decodeLamEntry tc lamIdx a).2.verts.card)
      (clMaxVerts tc.ctx.c tc.ctx.ell) hpiece
    simpa using this
  unfold lambdaVerts
  refine le_trans (Finset.card_union_le _ _) ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

end RefFrontMath

end MinorDecomp.Dyn
