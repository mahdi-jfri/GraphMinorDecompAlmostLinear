module

public import MinorDecomp.Lean.TubrAlgoSmallEnum
public import MinorDecomp.Lean.TubrAlgoIntConn
public import MinorDecomp.Lean.TubrAlgoMath

import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Smallchip Packing Helpers for Lemma 13.7

This file provides the mathematical invariants, maximality lemma, and low-level helper
procedures for the greedy smallchip packing phase of Korhonen's Lemma 13.7
(`lem:tubrtoubrremovesmallchipsalg`):

1. `PackCsrInv` and `packCsr_append`: CSR invariant for the emitted pairwise-disjoint
   `(s, h, k)`-smallchips.
2. `tubrCheckDisj`: checks whether all edges in `pEdges[lo .. hi - 1]` have `used[e] == 0`.
3. `tubrCopySlice`: copies `src[lo .. hi - 1]` into `dst[pos .. pos + (hi - lo) - 1]`.
4. `tubrMarkEdgeVerts`: marks newly seen vertices of a hyperedge `e` in `vMark` and appends
   them to `vList`.
5. `tubrAccumPrechip`: appends a prechip slice `pEdges[lo .. hi - 1]` to `accBuf`, marks its
   edges `used[e] := 2`, and records all newly visited vertices via `tubrMarkEdgeVerts`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep Finset HGraph

/-! ## Math helpers for greedy smallchip packing -/

/-- CSR invariant for the emitted pairwise-disjoint family of `(s, h, k)`-smallchips
stored in `(off, edges)` with `numParts` parts, total edge count `pos`, and edge-used
indicator `used` (`1` on emitted edges, `0` elsewhere). -/
structure PackCsrInv (G : HGraph ℕ ℕ) (s h k d : ℕ)
    (off edges used : List ℕ) (numParts pos : ℕ) : Prop where
  num_le : numParts ≤ pos
  pos_le : pos ≤ d
  len_off : numParts + 1 ≤ off.length
  len_edges : d ≤ edges.length
  len_used : used.length = d
  off_0 : off.getD 0 0 = 0
  off_num : off.getD numParts 0 = pos
  off_strict : ∀ t < numParts, off.getD t 0 < off.getD (t + 1) 0
  off_le : ∀ t ≤ numParts, off.getD t 0 ≤ pos
  edges_nd : (edges.take pos).Nodup
  edges_lt : ∀ e ∈ edges.take pos, e < d
  used_vals : ∀ e < d, used.getD e 0 = if e ∈ edges.take pos then 1 else 0
  parts_ok : ∀ t < numParts,
    let P := prechipSlice edges off t
    P.Nodup ∧ G.IsSmallChip s h k P.toFinset

/-- Every edge in `edges.take pos` belongs to some emitted part `t < numParts`. -/
lemma PackCsrInv.exists_part_of_mem_take {G : HGraph ℕ ℕ} {s h k d numParts pos e : ℕ}
    {off edges used : List ℕ}
    (hP : PackCsrInv G s h k d off edges used numParts pos)
    (he : e ∈ edges.take pos) :
    ∃ t < numParts, e ∈ prechipSlice edges off t := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
  have hidx_pos : idx < pos := by rw [List.length_take] at hidx; wr_omega
  have hidx_e : idx < edges.length := by have := hP.pos_le; have := hP.len_edges; wr_omega
  -- Find the unique `t < numParts` with `off[t] ≤ idx < off[t + 1]` by induction on `numParts`.
  have hex : ∀ m ≤ numParts, idx < off.getD m 0 →
      ∃ t < m, off.getD t 0 ≤ idx ∧ idx < off.getD (t + 1) 0 := by
    intro m hm
    induction m with
    | zero => intro h; rw [hP.off_0] at h; wr_omega
    | succ m ih =>
      intro hlt
      by_cases hle : off.getD m 0 ≤ idx
      · exact ⟨m, Nat.lt_succ_self m, hle, hlt⟩
      · obtain ⟨t, ht, h1, h2⟩ := ih (by wr_omega) (by wr_omega)
        exact ⟨t, by wr_omega, h1, h2⟩
  obtain ⟨t, ht, h1, h2⟩ := hex numParts (le_refl numParts) (by rwa [hP.off_num])
  refine ⟨t, ht, ?_⟩
  unfold prechipSlice
  have hlen_sl : idx - off.getD t 0 <
      ((edges.drop (off.getD t 0)).take (off.getD (t + 1) 0 - off.getD t 0)).length := by
    rw [List.length_take, List.length_drop]; wr_omega
  have hget : ((edges.drop (off.getD t 0)).take (off.getD (t + 1) 0 - off.getD t 0))[idx - off.getD t 0]'hlen_sl =
      (edges.take pos)[idx]'hidx := by
    rw [List.getElem_take, List.getElem_drop, List.getElem_take]
    congr 1; wr_omega
  rw [← hget]
  exact List.getElem_mem hlen_sl

/-- Appending a nonempty smallchip `C` (nodup, `< d`, disjoint from `edges.take pos`) to the CSR
preserves `PackCsrInv`. -/
lemma packCsr_append {G : HGraph ℕ ℕ} {s h k d numParts pos : ℕ}
    {off edges used edges' used' C : List ℕ}
    (hP : PackCsrInv G s h k d off edges used numParts pos)
    (hC_ne : 0 < C.length) (hC_nd : C.Nodup)
    (hC_lt : ∀ e ∈ C, e < d)
    (hC_disj : ∀ e ∈ C, e ∉ edges.take pos)
    (hC_small : G.IsSmallChip s h k C.toFinset)
    (hoff_cap : numParts + 2 ≤ off.length)
    (hedges'_len : edges'.length = edges.length)
    (hedges'_pref : edges'.take pos = edges.take pos)
    (hedges'_new : (edges'.drop pos).take C.length = C)
    (hused'_len : used'.length = d)
    (hused'_vals : ∀ e < d, used'.getD e 0 = if e ∈ C then 1 else used.getD e 0) :
    PackCsrInv G s h k d (off.set (numParts + 1) (pos + C.length)) edges' used'
      (numParts + 1) (pos + C.length) ∧
    (edges'.take (pos + C.length) = edges.take pos ++ C) ∧
    (∀ t < numParts, prechipSlice edges' (off.set (numParts + 1) (pos + C.length)) t =
      prechipSlice edges off t) ∧
    prechipSlice edges' (off.set (numParts + 1) (pos + C.length)) numParts = C := by
  have hnd_app : (edges.take pos ++ C).Nodup :=
    List.nodup_append.mpr ⟨hP.edges_nd, hC_nd, fun a ha b hb heq => hC_disj b hb (heq ▸ ha)⟩
  have hpos_add_le : pos + C.length ≤ d := by
    have hsub : (edges.take pos ++ C).toFinset ⊆ Finset.range d := by
      intro e he
      rw [List.mem_toFinset, List.mem_append] at he
      rw [Finset.mem_range]
      rcases he with h1 | h2
      · exact hP.edges_lt e h1
      · exact hC_lt e h2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd_app, List.length_append,
      List.length_take, Nat.min_eq_left (by have := hP.pos_le; have := hP.len_edges; wr_omega)] at hcard
    exact hcard
  have htake_new : edges'.take (pos + C.length) = edges.take pos ++ C := by
    have h1 : edges'.take (pos + C.length) = edges'.take pos ++ (edges'.drop pos).take C.length := by
      rw [List.take_add]
    rw [h1, hedges'_pref, hedges'_new]
  wr_set off' := off.set (numParts + 1) (pos + C.length)
  have hoff'_pref : off'.take (numParts + 1) = off.take (numParts + 1) :=
    List.take_set_of_le (le_refl (numParts + 1))
  have hkeep : ∀ t < numParts, prechipSlice edges' off' t = prechipSlice edges off t := fun t ht =>
    prechipSlice_eq_of_prefix ht (le_of_lt (hP.off_strict t ht)) (hP.off_le (t + 1) (by wr_omega))
      hedges'_pref hoff'_pref
  have hoff_lt : ∀ t ≤ numParts, off'.getD t 0 = off.getD t 0 := fun t ht =>
    hg_getD_set_ne (by wr_omega)
  have hoff_num1 : off'.getD (numParts + 1) 0 = pos + C.length :=
    hg_getD_set_self (by wr_omega)
  have hslice_new : prechipSlice edges' off' numParts = C := by
    unfold prechipSlice
    rw [hoff_lt numParts (le_refl numParts), hP.off_num, hoff_num1,
      show pos + C.length - pos = C.length by wr_omega, hedges'_new]
  refine ⟨⟨by have := hP.num_le; wr_omega, hpos_add_le, by simp [off', hoff_cap],
    by rw [hedges'_len]; exact hP.len_edges, hused'_len,
    by rw [hoff_lt 0 (Nat.zero_le _), hP.off_0], hoff_num1, ?_, ?_,
    by rw [htake_new]; exact hnd_app, ?_, ?_, ?_⟩, htake_new, hkeep, hslice_new⟩
  · intro t ht
    by_cases htn : t < numParts
    · rw [hoff_lt t (by wr_omega), hoff_lt (t + 1) (by wr_omega)]; exact hP.off_strict t htn
    · have hteq : t = numParts := by wr_omega
      subst hteq
      rw [hoff_lt t (le_refl t), hP.off_num, hoff_num1]; wr_omega
  · intro t ht
    by_cases htn : t ≤ numParts
    · rw [hoff_lt t htn]; exact le_trans (hP.off_le t htn) (Nat.le_add_right _ _)
    · have hteq : t = numParts + 1 := by wr_omega
      subst hteq; rw [hoff_num1]
  · intro e he
    rw [htake_new, List.mem_append] at he
    rcases he with h1 | h2
    · exact hP.edges_lt e h1
    · exact hC_lt e h2
  · intro e he
    rw [hused'_vals e he, htake_new]
    by_cases hC : e ∈ C
    · rw [ite_eq_left hC, ite_eq_left (List.mem_append_right _ hC)]
    · rw [ite_eq_right hC, hP.used_vals e he]
      by_cases hE : e ∈ edges.take pos
      · rw [ite_eq_left hE, ite_eq_left (List.mem_append_left _ hE)]
      · rw [ite_eq_right hE, ite_eq_right (fun h => (List.mem_append.mp h).elim hE hC)]
  · intro t ht
    by_cases htn : t < numParts
    · dsimp only; rw [hkeep t htn]; exact hP.parts_ok t htn
    · have hteq : t = numParts := by wr_omega
      subst hteq; dsimp only; rw [hslice_new]; exact ⟨hC_nd, hC_small⟩

/-- Every `(h, k)`-prechip `K` with `|V(K)| ≥ s` is already an `(s, h, k)`-smallchip. -/
lemma isSmallChip_of_preChip_ge {G : HGraph ℕ ℕ} {s h k : ℕ} {C : Finset ℕ}
    (hpre : G.IsPreChip h k C) (hlo : s ≤ (G.edgeVerts C).card) :
    G.IsSmallChip s h k C := by
  have h1 := isSmallChip_of_preChip_union (G := G) (s := s) (h := h) (k := k) (X := G.bd C)
    (𝒞 := {C}) (Finset.singleton_nonempty C)
    (fun K hK => by rw [Finset.mem_singleton] at hK; subst hK; exact ⟨hpre, rfl⟩)
    (by simpa using hlo) (by simpa using hpre.2.1)
  simpa using h1

/-- Pure-math maximality step for a single boundary class `X`: if every `(h, k)`-prechip `K`
with `bd(K) = X` either meets `emitted` or is contained in `accFinal` (which satisfies
`|V(accFinal)| < s`), then NO `(s, h, k)`-smallchip `D` with `bd(D) = X` is disjoint from
`emitted`. -/
lemma smallChip_intersects_emitted_of_run {G : HGraph ℕ ℕ} {s h k : ℕ}
    {X : Finset ℕ} {emitted accFinal : Finset ℕ}
    (hacc_lt : (G.edgeVerts accFinal).card < s)
    (hcov : ∀ K, G.IsPreChip h k K → G.bd K = X →
      (K ∩ emitted).Nonempty ∨ K ⊆ accFinal)
    {D : Finset ℕ} (hD : G.IsSmallChip s h k D) (hDbd : G.bd D = X) :
    (D ∩ emitted).Nonempty := by
  by_contra hnot
  have hdisj : Disjoint D emitted := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    exact hnot (Finset.nonempty_iff_ne_empty.mpr hne)
  have hDsub : D ⊆ accFinal := by
    intro e heD
    have hKic : G.IsInternalComponent D (G.intComp D e) :=
      G.intComp_isInternalComponent hD.1 heD
    have hKpre : G.IsPreChip h k (G.intComp D e) := hD.internalComponent_isPreChip hKic
    have hKbd : G.bd (G.intComp D e) = X := (hD.2.2.2.2.1 _ hKic).trans hDbd
    rcases hcov _ hKpre hKbd with ⟨x, hx⟩ | hsub
    · exfalso
      rw [Finset.mem_inter] at hx
      exact Finset.disjoint_left.mp hdisj (hKic.1 hx.1) hx.2
    · exact hsub (G.mem_intComp_self heD)
  have hle : (G.edgeVerts D).card ≤ (G.edgeVerts accFinal).card :=
    Finset.card_le_card (G.edgeVerts_mono hDsub)
  have hDlo : s ≤ (G.edgeVerts D).card := hD.2.2.1
  wr_omega

/-! ## Procedure 1: `tubrCheckDisj` -/

/-- Returns `1` iff every edge `e ∈ pEdges[lo .. hi - 1]` has `used[e] == 0`, else `0`. -/
wram_def tubrCheckDisj (usedP, pEdgesP, lo, hi) {
  ok := 1
  p := lo
  while p < hi {
    e := mem[pEdgesP + p]
    u := mem[usedP + e]
    if u == 0 {
      ok := ok
    } else {
      ok := 0
    }
    p := p + 1
  }
  return ok
}

private structure CheckDisjInv (used pEdges : List ℕ) (lo hi p ok : ℕ) : Prop where
  hlo : lo ≤ p
  hhi : p ≤ hi
  hok : ok = 0 ∨ ok = 1
  hiff : ok = 1 ↔ ∀ e ∈ (pEdges.drop lo).take (p - lo), used.getD e 0 = 0

/-- Specification of `tubrCheckDisj`. -/
def tubrCheckDisjSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨used, pEdges, lo, hi⟩ args => ⨆ (usedP : ℕ) (pEdgesP : ℕ),
    ⌜args = [usedP, pEdgesP, lo, hi] ∧
      lo ≤ hi ∧ hi ≤ pEdges.length ∧
      (∀ e ∈ (pEdges.drop lo).take (hi - lo), e < used.length) ∧
      usedP + used.length < 2 ^ w ∧ pEdgesP + pEdges.length < 2 ^ w ∧
      hi < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list usedP used * Assn.list pEdgesP pEdges
  post := fun ⟨used, pEdges, lo, hi⟩ args r => ⨆ (usedP : ℕ) (pEdgesP : ℕ),
    ⌜args = [usedP, pEdgesP, lo, hi] ∧
      (r = 0 ∨ r = 1) ∧
      (r = 1 ↔ ∀ e ∈ (pEdges.drop lo).take (hi - lo), used.getD e 0 = 0)⌝ *
    Assn.list usedP used * Assn.list pEdgesP pEdges

theorem tubrCheckDisj_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrCheckDisj) :
    Meets w p f ((tubrCheckDisjSpec w).withCost fun x _ => 45 * (x.2.2.2 - x.2.2.1) + 30) := by
  sep_enter ⟨used, pEdges, lo, hi⟩ with hlo_hi hhi_le hlt husedP hpeP hhiW h1W
  sep_step; sep_step
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ) =>
    (⟨[usedP, pEdgesP, lo, hi, q.2.1, q.1, q.2.2.1, q.2.2.2],
      CheckDisjInv used pEdges lo hi q.1 q.2.1,
      45 * (hi - q.1) + 15,
      [Assn.list usedP used, Assn.list pEdgesP pEdges]⟩ : SInv))
    (fun q => hi - q.1)
    from (lo, 1, 0, 0)
    with ⟨cur, ok, eO, uO⟩
  · have hcur_lt : cur < hi := hcond
    have hlo_c := hinv.hlo
    have hcur_pe : cur < pEdges.length := by wr_omega
    have he_mem_full : pEdges[cur]'hcur_pe ∈ (pEdges.drop lo).take (hi - lo) := by
      have hidx : cur - lo < ((pEdges.drop lo).take (hi - lo)).length := by
        rw [List.length_take, List.length_drop]; wr_omega
      have hget : ((pEdges.drop lo).take (hi - lo))[cur - lo]'hidx = pEdges[cur]'hcur_pe := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; wr_omega
      rw [← hget]; exact List.getElem_mem hidx
    have he_lt : pEdges[cur]'hcur_pe < used.length := hlt _ he_mem_full
    sep_step
    have hu_g : used[pEdges[cur]'hcur_pe]'he_lt = used.getD (pEdges[cur]'hcur_pe) 0 :=
      (List.getD_eq_getElem _ _ he_lt).symm
    sep_step; rw [hu_g] at hu; subst hu
    have htake_step : (pEdges.drop lo).take (cur + 1 - lo) =
        (pEdges.drop lo).take (cur - lo) ++ [pEdges[cur]'hcur_pe] := by
      rw [show cur + 1 - lo = (cur - lo) + 1 by wr_omega,
        List.take_succ_eq_append_getElem (by rw [List.length_drop]; wr_omega), List.getElem_drop]
      simp only [show lo + (cur - lo) = cur by wr_omega]
    sep_step
    · sep_step; sep_step
      refine ⟨by wr_omega, by wr_omega, hinv.hok, ?_⟩
      rw [hinv.hiff, htake_step]
      constructor
      · intro hall x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with h | rfl
        · exact hall x h
        · exact hcond_1
      · intro hall x hx; exact hall x (List.mem_append_left _ hx)
    · sep_step; sep_step
      refine ⟨by wr_omega, by wr_omega, Or.inl rfl, ?_⟩
      constructor
      · intro h; wr_omega
      · intro hall
        have hmem : pEdges[cur]'hcur_pe ∈ (pEdges.drop lo).take (cur + 1 - lo) := by
          rw [htake_step]; exact List.mem_append_right _ (List.mem_singleton_self _)
        exact (hcond_1 (hall _ hmem)).elim
  · have hcur_eq : cur = hi := by have := hinv.hhi; wr_omega
    have hiff : ok = 1 ↔ ∀ e ∈ (pEdges.drop lo).take (hi - lo), used.getD e 0 = 0 := by
      have := hinv.hiff; rwa [hcur_eq] at this
    have hok := hinv.hok
    sep_run
  · exact ⟨le_refl lo, hlo_hi, Or.inr rfl, by simp⟩

/-! ## Procedure 2: `tubrCopySlice` -/

/-- Copy `src[lo .. hi - 1]` into `dst[pos .. pos + (hi - lo) - 1]`. Returns `pos + (hi - lo)`. -/
wram_def tubrCopySlice (srcP, lo, hi, dstP, pos) {
  p := lo
  while p < hi {
    x := mem[srcP + p]
    mem[dstP + pos] := x
    pos := pos + 1
    p := p + 1
  }
  return pos
}

private structure CopySliceInv (src dst dstC : List ℕ) (lo hi pos cur : ℕ) : Prop where
  hlo : lo ≤ cur
  hhi : cur ≤ hi
  len : dstC.length = dst.length
  pref : dstC.take pos = dst.take pos
  copied : (dstC.drop pos).take (cur - lo) = (src.drop lo).take (cur - lo)

/-- Specification of `tubrCopySlice`. -/
def tubrCopySliceSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun ⟨src, dst, lo, hi, pos⟩ args => ⨆ (srcP : ℕ) (dstP : ℕ),
    ⌜args = [srcP, lo, hi, dstP, pos] ∧
      lo ≤ hi ∧ hi ≤ src.length ∧ pos + (hi - lo) ≤ dst.length ∧
      srcP + src.length < 2 ^ w ∧ dstP + dst.length < 2 ^ w ∧
      hi < 2 ^ w ∧ pos + (hi - lo) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list srcP src * Assn.list dstP dst
  post := fun ⟨src, dst, lo, hi, pos⟩ args r => ⨆ (srcP : ℕ) (dstP : ℕ) (dst' : List ℕ),
    ⌜args = [srcP, lo, hi, dstP, pos] ∧
      r = pos + (hi - lo) ∧
      dst'.length = dst.length ∧
      dst'.take pos = dst.take pos ∧
      (dst'.drop pos).take (hi - lo) = (src.drop lo).take (hi - lo)⌝ *
    Assn.list srcP src * Assn.list dstP dst'

theorem tubrCopySlice_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrCopySlice) :
    Meets w p f ((tubrCopySliceSpec w).withCost fun x _ => 40 * (x.2.2.2.1 - x.2.2.1) + 25) := by
  sep_enter ⟨src, dst, lo, hi, pos⟩ with hlo_hi hhi_le hpos_le hsrcP hdstP hhiW hposW h1W
  sep_step
  sep_while (fun (q : ℕ × List ℕ × ℕ) =>
    (⟨[srcP, lo, hi, dstP, pos + (q.1 - lo), q.1, q.2.2],
      CopySliceInv src dst q.2.1 lo hi pos q.1,
      40 * (hi - q.1) + 15,
      [Assn.list srcP src, Assn.list dstP q.2.1]⟩ : SInv))
    (fun q => hi - q.1)
    from (lo, dst, 0)
    with ⟨cur, dstC, xO⟩
  · have hcur_lt : cur < hi := hcond
    have hlo_c := hinv.hlo; have hlen_d := hinv.len
    have hcur_src : cur < src.length := by wr_omega
    have hpos_d : pos + (cur - lo) < dstC.length := by wr_omega
    have hdstP' : dstP + dstC.length < 2 ^ w := by rw [hlen_d]; exact hdstP
    sep_step; sep_step; sep_step; sep_step
    refine ⟨by wr_omega, by wr_omega, by rw [List.length_set, hlen_d],
      by rw [List.take_set_of_le (Nat.le_add_right pos (cur - lo)), hinv.pref], ?_⟩
    have hset_drop : (dstC.set (pos + (cur - lo)) (src[cur]'hcur_src)).drop pos =
        (dstC.drop pos).set (cur - lo) (src[cur]'hcur_src) := by
      rw [List.drop_set]; split_ifs with h
      · wr_omega
      · congr 1; wr_omega
    rw [hset_drop, show cur + 1 - lo = (cur - lo) + 1 by wr_omega,
      List.take_succ_eq_append_getElem (by rw [List.length_set, List.length_drop, hlen_d]; wr_omega),
      List.take_set_of_le (le_refl (cur - lo)), hinv.copied, List.getElem_set_self,
      List.take_succ_eq_append_getElem (by rw [List.length_drop]; wr_omega), List.getElem_drop]
    simp only [show lo + (cur - lo) = cur by wr_omega]
  · have hcur_eq : cur = hi := by have := hinv.hhi; wr_omega
    subst hcur_eq
    have hlen := hinv.len; have hpref := hinv.pref; have hcop := hinv.copied
    sep_run
  · exact ⟨le_refl lo, hlo_hi, rfl, rfl, by simp⟩

/-! ## Procedure 3: `tubrMarkEdgeVerts` -/

/-- Scan edge `e`'s incidence list `eIncHead[e]` via `eiNext`; for each vertex `v` with
`vMark[v] == 0`, set `vMark[v] := 1`, write `vList[vCnt] := v`, and increment `vCnt`.
Returns the updated `vCnt`. -/
wram_def tubrMarkEdgeVerts (eIncHP, incVP, eiNextP, vMarkP, vListP, e, vCnt) {
  s := mem[eIncHP + e]
  while 0 < s {
    v := mem[incVP + s]
    mk := mem[vMarkP + v]
    if mk == 0 {
      mem[vMarkP + v] := 1
      mem[vListP + vCnt] := v
      vCnt := vCnt + 1
    } else {
      vCnt := vCnt
    }
    s := mem[eiNextP + s]
  }
  return vCnt
}

/-- Input bundle for `tubrMarkEdgeVertsSpec`. -/
structure MarkEdgeVertsIn where
  S : HGState
  vMark : List ℕ
  vList : List ℕ
  e : ℕ
  vCnt : ℕ

/-- Postcondition of `tubrMarkEdgeVertsSpec`. -/
structure MarkEdgeVertsPost (I : MarkEdgeVertsIn) (vCnt' : ℕ) (vMark' vList' : List ℕ) : Prop where
  le_vCnt : I.vCnt ≤ vCnt'
  vCnt_le : vCnt' ≤ I.vCnt + (I.S.toHGraph.inc I.e).card
  len_vm : vMark'.length = I.S.capV
  len_vl : vList'.length = I.vList.length
  vl_pref : vList'.take I.vCnt = I.vList.take I.vCnt
  vl_nd : (vList'.take vCnt').Nodup
  vl_set : (vList'.take vCnt').toFinset = (I.vList.take I.vCnt).toFinset ∪ I.S.toHGraph.inc I.e
  vm_vals : ∀ v < I.S.capV, vMark'.getD v 0 = if v ∈ vList'.take vCnt' then 1 else 0

/-- Specification of `tubrMarkEdgeVerts`. -/
def tubrMarkEdgeVertsSpec (w : ℕ) : Spec MarkEdgeVertsIn where
  pre := fun I args => ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (vMarkP : ℕ) (vListP : ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, vMarkP, vListP, I.e, I.vCnt] ∧
      I.S.Valid ∧ I.e ∈ I.S.toHGraph.edges ∧
      I.vMark.length = I.S.capV ∧
      I.vCnt + (I.S.toHGraph.inc I.e).card ≤ I.vList.length ∧
      (I.vList.take I.vCnt).Nodup ∧
      (∀ v ∈ I.vList.take I.vCnt, v < I.S.capV) ∧
      (∀ v < I.S.capV, I.vMark.getD v 0 = if v ∈ I.vList.take I.vCnt then 1 else 0) ∧
      eIncHP + I.S.capE < 2 ^ w ∧ incVP + I.S.capI < 2 ^ w ∧
      eiNextP + I.S.capI < 2 ^ w ∧ vMarkP + I.S.capV < 2 ^ w ∧
      vListP + I.vList.length < 2 ^ w ∧
      I.vCnt + (I.S.toHGraph.inc I.e).card < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV *
    Assn.list eiNextP I.S.eiNext * Assn.list vMarkP I.vMark * Assn.list vListP I.vList
  post := fun I args vCnt' => ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (vMarkP : ℕ) (vListP : ℕ)
      (vMark' : List ℕ) (vList' : List ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, vMarkP, vListP, I.e, I.vCnt] ∧
      MarkEdgeVertsPost I vCnt' vMark' vList'⌝ *
    Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV *
    Assn.list eiNextP I.S.eiNext * Assn.list vMarkP vMark' * Assn.list vListP vList'

private structure MarkVertsLoopInv (I : MarkEdgeVertsIn) (rem : List ℕ) (s vCntC : ℕ)
    (vmC vlC : List ℕ) : Prop where
  hsll : ValidSLL s I.S.eiNext I.S.incNext rem
  hdrop : ∃ pref, pref ++ rem = I.S.eSlots I.e ∧
    vCntC ≤ I.vCnt + pref.length ∧
    (vlC.take vCntC).toFinset =
      (I.vList.take I.vCnt).toFinset ∪ (pref.map fun sl => I.S.incV.getD sl 0).toFinset
  le_vCnt : I.vCnt ≤ vCntC
  len_vm : vmC.length = I.S.capV
  len_vl : vlC.length = I.vList.length
  vl_pref : vlC.take I.vCnt = I.vList.take I.vCnt
  vl_nd : (vlC.take vCntC).Nodup
  vm_vals : ∀ v < I.S.capV, vmC.getD v 0 = if v ∈ vlC.take vCntC then 1 else 0

private lemma pack_validSLL_cons_tail {s incNext : ℕ} {nxt slots : List ℕ}
    (hsll : ValidSLL s nxt incNext slots) (hs : 0 < s) :
    ∃ rem', slots = s :: rem' ∧ s < incNext ∧ ValidSLL (nxt.getD s 0) nxt incNext rem' := by
  cases slots with
  | nil =>
    have h0 := hsll.head_eq; simp at h0; wr_omega
  | cons a rem' =>
    have ha : a = s := by simpa using hsll.head_eq.symm
    subst ha
    refine ⟨rem', rfl, (hsll.bounds a (List.mem_cons_self ..)).2, ?_⟩
    refine ⟨(List.nodup_cons.mp hsll.nodup).2,
      fun x hx => hsll.bounds x (List.mem_cons_of_mem _ hx), ?_, ?_, ?_⟩
    · cases rem' with
      | nil => simpa using hsll.last_zero (List.cons_ne_nil a [])
      | cons b bs => simpa using hsll.step 0 (by simp)
    · intro i hi
      have hst := hsll.step (i + 1) (by simpa using Nat.succ_lt_succ hi)
      simpa using hst
    · intro hne
      have := hsll.last_zero (List.cons_ne_nil a rem')
      simpa [List.getLast_cons hne] using this

private lemma pack_validSLL_zero_eq_nil {incNext : ℕ} {nxt slots : List ℕ}
    (hsll : ValidSLL 0 nxt incNext slots) : slots = [] := by
  cases slots with
  | nil => rfl
  | cons a rem' =>
    have ha : a = 0 := by simpa using hsll.head_eq.symm
    have h1 := (hsll.bounds a (List.mem_cons_self ..)).1
    wr_omega

set_option maxHeartbeats 600000 in
theorem tubrMarkEdgeVerts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrMarkEdgeVerts) :
    Meets w p f ((tubrMarkEdgeVertsSpec w).withCost fun I _ =>
      65 * (I.S.toHGraph.inc I.e).card + 35) := by
  sep_enter I with hV heG hvmL hvlCap hvlNd hvlLt hvmVals heIH hincV heiN hvmP hvlP hvCntW h1W
  have he_lt : I.e < I.S.edgeNext := (hV.mem_edges_iff.mp heG).1
  have he_act : I.S.eActive.getD I.e 0 = 1 := (hV.mem_edges_iff.mp heG).2
  have he_cap : I.e < I.S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have hSLL := (hV.eSLL I.e he_cap).1 he_act
  have hlen_eIH : I.S.eIncHead.length = I.S.capE := hV.len_eIncHead
  have hlen_incV : I.S.incV.length = I.S.capI := hV.len_incV
  have hlen_eiN : I.S.eiNext.length = I.S.capI := hV.len_eiNext
  have hcard_eSlots : (I.S.eSlots I.e).length = (I.S.toHGraph.inc I.e).card := by
    have : I.S.toHGraph.inc I.e = ((I.S.eSlots I.e).map fun sl => I.S.incV.getD sl 0).toFinset := rfl
    rw [this, List.toFinset_card_of_nodup hSLL.2.2.1, List.length_map]
  have hs0_g : I.S.eIncHead[I.e]'(by wr_omega) = I.S.eIncHead.getD I.e 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step; rw [hs0_g] at hs; subst hs
  sep_while (fun (q : ℕ × List ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[eIncHP, incVP, eiNextP, vMarkP, vListP, I.e, q.2.2.1, q.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2],
      MarkVertsLoopInv I q.2.1 q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      65 * q.2.1.length + 20,
      [Assn.list eIncHP I.S.eIncHead, Assn.list incVP I.S.incV, Assn.list eiNextP I.S.eiNext,
       Assn.list vMarkP q.2.2.2.1, Assn.list vListP q.2.2.2.2.1]⟩ : SInv))
    (fun q => q.2.1.length)
    from (I.S.eIncHead.getD I.e 0, I.S.eSlots I.e, I.vCnt, I.vMark, I.vList, 0, 0)
    with ⟨s, rem, vCntC, vmC, vlC, vO, mkO⟩
  · have hs_pos : 0 < s := hcond
    rcases pack_validSLL_cons_tail hinv.hsll hs_pos with ⟨rem', rfl, hs_lt_iN, hsll'⟩
    have hs_capI : s < I.S.capI := lt_of_lt_of_le hs_lt_iN hV.incNext_le
    obtain ⟨pref, hpref_eq, hpref_cnt, hpref_set⟩ := hinv.hdrop
    have hs_in_eS : s ∈ I.S.eSlots I.e := by rw [← hpref_eq]; simp
    have hv_cap : I.S.incV.getD s 0 < I.S.capV := (hSLL.2.2.2 s hs_in_eS).2
    have hlen_vm := hinv.len_vm; have hlen_vl := hinv.len_vl
    have hvmP' : vMarkP + vmC.length < 2 ^ w := by rw [hlen_vm]; exact hvmP
    have hvlP' : vListP + vlC.length < 2 ^ w := by rw [hlen_vl]; exact hvlP
    have hv_g : I.S.incV[s]'(by wr_omega) = I.S.incV.getD s 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step; rw [hv_g] at hv; subst hv
    wr_set v := I.S.incV.getD s 0
    have hmk_g : vmC[v]'(by wr_omega) = vmC.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step; rw [hmk_g] at *
    have hpref_len_lt : pref.length < (I.S.toHGraph.inc I.e).card := by
      have := congrArg List.length hpref_eq
      simp only [List.length_append, List.length_cons] at this; wr_omega
    sep_step -- if mk == 0
    · -- `vmC[v] = 0`: `v ∉ vlC.take vCntC`, so add `v`!
      have hv_notIn : v ∉ vlC.take vCntC := by
        intro hm; have := hinv.vm_vals v hv_cap; rw [ite_eq_left hm] at this; wr_omega
      have hvCnt_lt_vl : vCntC < vlC.length := by wr_omega
      sep_step; sep_step; sep_step; sep_step; sep_step
      have heiN_g : I.S.eiNext[s]'(by wr_omega) = I.S.eiNext.getD s 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; rw [heiN_g]
      have htake_new : (vlC.set vCntC v).take (vCntC + 1) = vlC.take vCntC ++ [v] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hvCnt_lt_vl),
          List.take_set_of_le (le_refl vCntC), List.getElem_set_self]
      sep_exists (I.S.eiNext.getD s 0, rem', vCntC + 1, vmC.set v 1, vlC.set vCntC v, v, vmC.getD v 0)
      have hle_vc := hinv.le_vCnt
      refine ⟨hsll', ⟨pref ++ [s], by rw [List.append_assoc]; simpa using hpref_eq,
        by simp; wr_omega, ?_⟩,
        by wr_omega, by rw [List.length_set, hlen_vm], by rw [List.length_set, hlen_vl],
        by rw [List.take_set_of_le hinv.le_vCnt, hinv.vl_pref],
        by rw [htake_new, List.nodup_append]; exact ⟨hinv.vl_nd, List.nodup_singleton v,
          fun a ha b hb heq => by simp at hb; subst hb; subst heq; exact hv_notIn ha⟩,
        fun u hu => ?_⟩
      · rw [htake_new, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, hpref_set,
          List.map_append, List.map_singleton, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.union_assoc]
      · by_cases huv : u = v
        · subst huv
          have hmem : v ∈ (vlC.set vCntC v).take (vCntC + 1) := by
            rw [htake_new]; exact List.mem_append_right _ (List.mem_singleton_self _)
          rw [hg_getD_set_self (by wr_omega), ite_eq_left hmem]
        · rw [hg_getD_set_ne (Ne.symm huv), hinv.vm_vals u hu]
          have hiff : u ∈ (vlC.set vCntC v).take (vCntC + 1) ↔ u ∈ vlC.take vCntC := by
            rw [htake_new, List.mem_append, List.mem_singleton]
            exact ⟨fun h => h.resolve_right huv, Or.inl⟩
          by_cases hm : u ∈ vlC.take vCntC
          · rw [ite_eq_left hm, ite_eq_left (hiff.mpr hm)]
          · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hiff.mp h))]
    · -- `vmC[v] ≠ 0`: `v` is already in `vlC.take vCntC`!
      have hv_in : v ∈ vlC.take vCntC := by
        by_contra hnot
        have := hinv.vm_vals v hv_cap; rw [ite_eq_right hnot] at this; exact hcond_1 this
      sep_step
      have heiN_g : I.S.eiNext[s]'(by wr_omega) = I.S.eiNext.getD s 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; rw [heiN_g]
      sep_exists (I.S.eiNext.getD s 0, rem', vCntC, vmC, vlC, v, vmC.getD v 0)
      refine ⟨hsll', ⟨pref ++ [s], by rw [List.append_assoc]; simpa using hpref_eq,
        by simp; wr_omega, ?_⟩,
        hinv.le_vCnt, hlen_vm, hlen_vl, hinv.vl_pref, hinv.vl_nd, hinv.vm_vals⟩
      rw [hpref_set, List.map_append, List.map_singleton, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
      constructor
      · intro h; rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
      · intro h
        rcases h with h1 | h2 | rfl
        · exact Or.inl h1
        · exact Or.inr h2
        · have := List.mem_toFinset.mpr hv_in
          rw [hpref_set, Finset.mem_union] at this; exact this
  · have hs0 : s = 0 := by wr_omega
    have hrem_nil : rem = [] := pack_validSLL_zero_eq_nil (hs0 ▸ hinv.hsll)
    obtain ⟨pref, hpref_eq, hpref_cnt, hpref_set⟩ := hinv.hdrop
    rw [hrem_nil, List.append_nil] at hpref_eq
    subst hpref_eq
    have hset_eq : (vlC.take vCntC).toFinset = (I.vList.take I.vCnt).toFinset ∪ I.S.toHGraph.inc I.e := by
      rw [hpref_set]; rfl
    have hPost : MarkEdgeVertsPost I vCntC vmC vlC :=
      ⟨hinv.le_vCnt, by wr_omega, hinv.len_vm, hinv.len_vl, hinv.vl_pref, hinv.vl_nd, hset_eq, hinv.vm_vals⟩
    sep_run
  · exact ⟨hSLL.1, ⟨[], rfl, by simp, by simp⟩, le_refl _, hvmL, rfl, rfl, hvlNd, hvmVals⟩

/-! ## Procedure 4: `tubrAccumPrechip` -/

/-- Append `pEdges[lo .. hi - 1]` to `accBuf[accLen ..]`, mark each edge `used[e] := 2`,
and record all newly visited incident vertices in `(vMark, vList)` via `markVertsP`.
Returns the updated `vCnt`. -/
wram_def tubrAccumPrechip (markVertsP : ℕ)
    (eIncHP, incVP, eiNextP, vMarkP, usedP, pEdgesP, lo, hi, vListP, vCnt, accBufP, accLen) {
  p := lo
  while p < hi {
    e := mem[pEdgesP + p]
    mem[usedP + e] := 2
    mem[accBufP + accLen] := e
    accLen := accLen + 1
    vCnt := markVertsP(eIncHP, incVP, eiNextP, vMarkP, vListP, e, vCnt)
    p := p + 1
  }
  return vCnt
}

/-- Input bundle for `tubrAccumPrechipSpec`. -/
structure AccumPrechipIn where
  S : HGState
  r : ℕ
  vMark : List ℕ
  used : List ℕ
  pEdges : List ℕ
  lo : ℕ
  hi : ℕ
  vList : List ℕ
  vCnt : ℕ
  accBuf : List ℕ
  accLen : ℕ

/-- Postcondition of `tubrAccumPrechipSpec`. -/
structure AccumPrechipPost (I : AccumPrechipIn) (vCnt' : ℕ)
    (vMark' used' vList' accBuf' : List ℕ) : Prop where
  le_vCnt : I.vCnt ≤ vCnt'
  vCnt_le : vCnt' ≤ I.vCnt + I.r * (I.hi - I.lo)
  len_vm : vMark'.length = I.S.capV
  len_used : used'.length = I.used.length
  len_vl : vList'.length = I.vList.length
  len_acc : accBuf'.length = I.accBuf.length
  vl_pref : vList'.take I.vCnt = I.vList.take I.vCnt
  vl_nd : (vList'.take vCnt').Nodup
  vl_set : (vList'.take vCnt').toFinset =
    (I.vList.take I.vCnt).toFinset ∪
      I.S.toHGraph.edgeVerts ((I.pEdges.drop I.lo).take (I.hi - I.lo)).toFinset
  vm_vals : ∀ v < I.S.capV, vMark'.getD v 0 = if v ∈ vList'.take vCnt' then 1 else 0
  used_vals : ∀ e < I.used.length, used'.getD e 0 =
    if e ∈ (I.pEdges.drop I.lo).take (I.hi - I.lo) then 2 else I.used.getD e 0
  acc_pref : accBuf'.take I.accLen = I.accBuf.take I.accLen
  acc_new : (accBuf'.drop I.accLen).take (I.hi - I.lo) = (I.pEdges.drop I.lo).take (I.hi - I.lo)

/-- Specification of `tubrAccumPrechip`. -/
def tubrAccumPrechipSpec (w : ℕ) : Spec AccumPrechipIn where
  pre := fun I args => ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (vMarkP : ℕ)
      (usedP : ℕ) (pEdgesP : ℕ) (vListP : ℕ) (accBufP : ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, vMarkP, usedP, pEdgesP, I.lo, I.hi,
        vListP, I.vCnt, accBufP, I.accLen] ∧
      I.S.Valid ∧ I.S.toHGraph.rank ≤ I.r ∧
      I.lo ≤ I.hi ∧ I.hi ≤ I.pEdges.length ∧
      (∀ e ∈ (I.pEdges.drop I.lo).take (I.hi - I.lo), e ∈ I.S.toHGraph.edges ∧ e < I.used.length) ∧
      I.vMark.length = I.S.capV ∧
      I.vCnt + I.r * (I.hi - I.lo) ≤ I.vList.length ∧
      I.accLen + (I.hi - I.lo) ≤ I.accBuf.length ∧
      (I.vList.take I.vCnt).Nodup ∧
      (∀ v ∈ I.vList.take I.vCnt, v < I.S.capV) ∧
      (∀ v < I.S.capV, I.vMark.getD v 0 = if v ∈ I.vList.take I.vCnt then 1 else 0) ∧
      eIncHP + I.S.capE < 2 ^ w ∧ incVP + I.S.capI < 2 ^ w ∧
      eiNextP + I.S.capI < 2 ^ w ∧ vMarkP + I.S.capV < 2 ^ w ∧
      usedP + I.used.length < 2 ^ w ∧ pEdgesP + I.pEdges.length < 2 ^ w ∧
      vListP + I.vList.length < 2 ^ w ∧ accBufP + I.accBuf.length < 2 ^ w ∧
      I.hi < 2 ^ w ∧ I.vCnt + I.r * (I.hi - I.lo) < 2 ^ w ∧
      I.accLen + (I.hi - I.lo) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV *
    Assn.list eiNextP I.S.eiNext * Assn.list vMarkP I.vMark *
    Assn.list usedP I.used * Assn.list pEdgesP I.pEdges *
    Assn.list vListP I.vList * Assn.list accBufP I.accBuf
  post := fun I args vCnt' => ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (vMarkP : ℕ)
      (usedP : ℕ) (pEdgesP : ℕ) (vListP : ℕ) (accBufP : ℕ)
      (vMark' : List ℕ) (used' : List ℕ) (vList' : List ℕ) (accBuf' : List ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, vMarkP, usedP, pEdgesP, I.lo, I.hi,
        vListP, I.vCnt, accBufP, I.accLen] ∧
      AccumPrechipPost I vCnt' vMark' used' vList' accBuf'⌝ *
    Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV *
    Assn.list eiNextP I.S.eiNext * Assn.list vMarkP vMark' *
    Assn.list usedP used' * Assn.list pEdgesP I.pEdges *
    Assn.list vListP vList' * Assn.list accBufP accBuf'

private structure AccumLoopInv (I : AccumPrechipIn) (cur vCntC : ℕ)
    (vmC usedC vlC accC : List ℕ) : Prop where
  hlo : I.lo ≤ cur
  hhi : cur ≤ I.hi
  le_vCnt : I.vCnt ≤ vCntC
  vCnt_le : vCntC ≤ I.vCnt + I.r * (cur - I.lo)
  len_vm : vmC.length = I.S.capV
  len_used : usedC.length = I.used.length
  len_vl : vlC.length = I.vList.length
  len_acc : accC.length = I.accBuf.length
  vl_pref : vlC.take I.vCnt = I.vList.take I.vCnt
  vl_nd : (vlC.take vCntC).Nodup
  vl_lt : ∀ v ∈ vlC.take vCntC, v < I.S.capV
  vl_set : (vlC.take vCntC).toFinset =
    (I.vList.take I.vCnt).toFinset ∪
      I.S.toHGraph.edgeVerts ((I.pEdges.drop I.lo).take (cur - I.lo)).toFinset
  vm_vals : ∀ v < I.S.capV, vmC.getD v 0 = if v ∈ vlC.take vCntC then 1 else 0
  used_vals : ∀ e < I.used.length, usedC.getD e 0 =
    if e ∈ (I.pEdges.drop I.lo).take (cur - I.lo) then 2 else I.used.getD e 0
  acc_pref : accC.take I.accLen = I.accBuf.take I.accLen
  acc_new : (accC.drop I.accLen).take (cur - I.lo) = (I.pEdges.drop I.lo).take (cur - I.lo)

set_option maxHeartbeats 600000 in
theorem tubrAccumPrechip_meets {w : ℕ} {p : Program} {f markVertsP : ℕ}
    (hp : p.procs[f]? = some (tubrAccumPrechip markVertsP))
    (hMV : Meets w p markVertsP ((tubrMarkEdgeVertsSpec w).withCost fun I _ =>
      65 * (I.S.toHGraph.inc I.e).card + 35)) :
    Meets w p f ((tubrAccumPrechipSpec w).withCost fun I _ =>
      (65 * I.r + 90) * (I.hi - I.lo) + 35) := by
  sep_enter I with hV hrk hlo_hi hhi_le hsub hvmL hvlCap haccCap hvlNd hvlLt hvmVals
    heIH hincV heiN hvmP husedP hpeP hvlP haccP hhiW hvCntW haccW h2W
  have h1W : 1 < 2 ^ w := by wr_omega
  sep_step
  sep_while (fun (q : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) =>
    (⟨[eIncHP, incVP, eiNextP, vMarkP, usedP, pEdgesP, I.lo, I.hi,
       vListP, q.2.1, accBufP, I.accLen + (q.1 - I.lo), q.1, q.2.2.2.2.2.2],
      AccumLoopInv I q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1,
      (65 * I.r + 90) * (I.hi - q.1) + 20,
      [Assn.list eIncHP I.S.eIncHead, Assn.list incVP I.S.incV, Assn.list eiNextP I.S.eiNext,
       Assn.list vMarkP q.2.2.1, Assn.list usedP q.2.2.2.1, Assn.list pEdgesP I.pEdges,
       Assn.list vListP q.2.2.2.2.1, Assn.list accBufP q.2.2.2.2.2.1]⟩ : SInv))
    (fun q => I.hi - q.1)
    from (I.lo, I.vCnt, I.vMark, I.used, I.vList, I.accBuf, 0)
    with ⟨cur, vCntC, vmC, usedC, vlC, accC, eO⟩
  · have hcur_lt : cur < I.hi := hcond
    have hlo_c := hinv.hlo; have hlen_vm := hinv.len_vm; have hlen_u := hinv.len_used
    have hlen_vl := hinv.len_vl; have hlen_acc := hinv.len_acc
    have hcur_pe : cur < I.pEdges.length := by wr_omega
    have he_mem : I.pEdges[cur]'hcur_pe ∈ (I.pEdges.drop I.lo).take (I.hi - I.lo) := by
      have hidx : cur - I.lo < ((I.pEdges.drop I.lo).take (I.hi - I.lo)).length := by
        rw [List.length_take, List.length_drop]; wr_omega
      have hget : ((I.pEdges.drop I.lo).take (I.hi - I.lo))[cur - I.lo]'hidx = I.pEdges[cur]'hcur_pe := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; wr_omega
      rw [← hget]; exact List.getElem_mem hidx
    obtain ⟨heG, heU⟩ := hsub _ he_mem
    have hcard_le_r : (I.S.toHGraph.inc (I.pEdges[cur]'hcur_pe)).card ≤ I.r :=
      card_inc_le_of_rank hrk heG
    have husedP' : usedP + usedC.length < 2 ^ w := by rw [hlen_u]; exact husedP
    have haccP' : accBufP + accC.length < 2 ^ w := by rw [hlen_acc]; exact haccP
    have hvlP' : vListP + vlC.length < 2 ^ w := by rw [hlen_vl]; exact hvlP
    have he_lt_uC : I.pEdges[cur]'hcur_pe < usedC.length := by wr_omega
    have hacc_idx : I.accLen + (cur - I.lo) < accC.length := by wr_omega
    sep_step; subst he -- e := mem[pEdgesP + p]
    sep_step -- mem[usedP + e] := 2
    sep_step -- mem[accBufP + accLen] := e
    sep_step; subst haccLen -- accLen := accLen + 1
    have hvCnt_step : I.r * (cur - I.lo) + I.r = I.r * (cur + 1 - I.lo) := by
      rw [show cur + 1 - I.lo = (cur - I.lo) + 1 by wr_omega, Nat.mul_succ]
    have hvCnt_le_hi : I.r * (cur + 1 - I.lo) ≤ I.r * (I.hi - I.lo) :=
      Nat.mul_le_mul_left I.r (by wr_omega)
    have hvlCap' : vCntC + (I.S.toHGraph.inc (I.pEdges[cur]'hcur_pe)).card ≤ vlC.length := by
      have := hinv.vCnt_le; wr_omega
    have hvCntW' : vCntC + (I.S.toHGraph.inc (I.pEdges[cur]'hcur_pe)).card < 2 ^ w := by
      have := hinv.vCnt_le; wr_omega
    have hvlNd' := hinv.vl_nd; have hvlLt' := hinv.vl_lt; have hvmVals' := hinv.vm_vals
    sep_step from (MarkEdgeVertsIn.mk I.S vmC vlC (I.pEdges[cur]'hcur_pe) vCntC)
    have hMVp : MarkEdgeVertsPost (MarkEdgeVertsIn.mk I.S vmC vlC (I.pEdges[cur]'hcur_pe) vCntC)
        vCnt vMark' vList' := by assumption
    have hstep_z : (↑(65 * I.r + 90) : ℤ) * (↑I.hi - ↑cur) =
        ↑(65 * I.r + 90) * (↑I.hi - ↑(cur + 1)) + ↑(65 * I.r + 90) := by push_cast; ring
    have h65_le : 65 * (I.S.toHGraph.inc (I.pEdges[cur]'hcur_pe)).card ≤ 65 * I.r :=
      Nat.mul_le_mul_left 65 hcard_le_r
    sep_step -- p := p + 1
    have htake_step : (I.pEdges.drop I.lo).take (cur + 1 - I.lo) =
        (I.pEdges.drop I.lo).take (cur - I.lo) ++ [I.pEdges[cur]'hcur_pe] := by
      rw [show cur + 1 - I.lo = (cur - I.lo) + 1 by wr_omega,
        List.take_succ_eq_append_getElem (by rw [List.length_drop]; wr_omega), List.getElem_drop]
      simp only [show I.lo + (cur - I.lo) = cur by wr_omega]
    have hvl_pref_new : vList'.take I.vCnt = I.vList.take I.vCnt := by
      have h1 : (vList'.take vCntC).take I.vCnt = vList'.take I.vCnt := by
        rw [List.take_take, Nat.min_eq_left hinv.le_vCnt]
      have h2 : (vlC.take vCntC).take I.vCnt = vlC.take I.vCnt := by
        rw [List.take_take, Nat.min_eq_left hinv.le_vCnt]
      rw [← h1, hMVp.vl_pref, h2, hinv.vl_pref]
    have hvl_set_new : (vList'.take vCnt).toFinset =
        (I.vList.take I.vCnt).toFinset ∪
          I.S.toHGraph.edgeVerts ((I.pEdges.drop I.lo).take (cur + 1 - I.lo)).toFinset := by
      rw [hMVp.vl_set, hinv.vl_set, htake_step, List.toFinset_append, List.toFinset_cons,
        List.toFinset_nil, show insert (I.pEdges[cur]'hcur_pe) (∅ : Finset ℕ) = {I.pEdges[cur]'hcur_pe} from rfl,
        HGraph.edgeVerts_union, HGraph.edgeVerts_singleton, Finset.union_assoc]
    have hvl_lt_new : ∀ v ∈ vList'.take vCnt, v < I.S.capV := fun v hv => by
      have hvfs := List.mem_toFinset.mpr hv
      rw [hMVp.vl_set, Finset.mem_union] at hvfs
      rcases hvfs with h1 | h2
      · exact hinv.vl_lt v (List.mem_toFinset.mp h1)
      · obtain ⟨sl, hsl, hvs⟩ := List.mem_map.mp (List.mem_toFinset.mp (show v ∈ _ from h2))
        have hSLL := (hV.eSLL _ (lt_of_lt_of_le (hV.mem_edges_iff.mp heG).1 hV.edgeNext_le)).1
          (hV.mem_edges_iff.mp heG).2
        rw [← hvs]; exact (hSLL.2.2.2 sl hsl).2
    have hle_vCnt' : vCntC ≤ vCnt := hMVp.le_vCnt
    have hvCnt_le' : vCnt ≤ vCntC + (I.S.toHGraph.inc (I.pEdges[cur]'hcur_pe)).card := hMVp.vCnt_le
    have hinv_vc := hinv.vCnt_le; have hinv_le := hinv.le_vCnt
    refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, hMVp.len_vm,
      by rw [List.length_set, hlen_u], hMVp.len_vl.trans hlen_vl, by rw [List.length_set, hlen_acc],
      hvl_pref_new, hMVp.vl_nd, hvl_lt_new, hvl_set_new, hMVp.vm_vals, ?_, ?_, ?_⟩
    · intro e he
      by_cases hee : e = I.pEdges[cur]'hcur_pe
      · subst hee
        have hm : I.pEdges[cur]'hcur_pe ∈ (I.pEdges.drop I.lo).take (cur + 1 - I.lo) := by
          rw [htake_step]; exact List.mem_append_right _ (List.mem_singleton_self _)
        rw [hg_getD_set_self he_lt_uC, ite_eq_left hm]
      · rw [hg_getD_set_ne (Ne.symm hee), hinv.used_vals e he]
        have hiff : e ∈ (I.pEdges.drop I.lo).take (cur + 1 - I.lo) ↔
            e ∈ (I.pEdges.drop I.lo).take (cur - I.lo) := by
          rw [htake_step, List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.resolve_right hee, Or.inl⟩
        by_cases hm : e ∈ (I.pEdges.drop I.lo).take (cur - I.lo)
        · rw [ite_eq_left hm, ite_eq_left (hiff.mpr hm)]
        · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hiff.mp h))]
    · rw [List.take_set_of_le (Nat.le_add_right I.accLen (cur - I.lo)), hinv.acc_pref]
    · have hset_drop : (accC.set (I.accLen + (cur - I.lo)) (I.pEdges[cur]'hcur_pe)).drop I.accLen =
          (accC.drop I.accLen).set (cur - I.lo) (I.pEdges[cur]'hcur_pe) := by
        rw [List.drop_set]; split_ifs with h
        · wr_omega
        · congr 1; wr_omega
      rw [hset_drop, htake_step, show cur + 1 - I.lo = (cur - I.lo) + 1 by wr_omega,
        List.take_succ_eq_append_getElem (by rw [List.length_set, List.length_drop, hlen_acc]; wr_omega),
        List.take_set_of_le (le_refl (cur - I.lo)), hinv.acc_new, List.getElem_set_self]
  · have hcur_eq : cur = I.hi := by have := hinv.hhi; wr_omega
    subst hcur_eq
    have hPost : AccumPrechipPost I vCntC vmC usedC vlC accC :=
      ⟨hinv.le_vCnt, hinv.vCnt_le, hinv.len_vm, hinv.len_used, hinv.len_vl, hinv.len_acc,
       hinv.vl_pref, hinv.vl_nd, hinv.vl_set, hinv.vm_vals, hinv.used_vals,
       hinv.acc_pref, hinv.acc_new⟩
    sep_run
  · exact ⟨le_refl I.lo, hlo_hi, le_refl I.vCnt, by simp, hvmL, rfl, rfl, rfl,
      rfl, hvlNd, hvlLt, by simp, hvmVals, fun e he => by simp, rfl, by simp⟩

end MinorDecomp
