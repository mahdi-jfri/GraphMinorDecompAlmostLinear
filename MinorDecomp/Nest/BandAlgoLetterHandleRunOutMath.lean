/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunOutSpec
public import MinorDecomp.Nest.BandAlgoLayersOutProcs
import MinorDecomp.Nest.BandAlgoLetterHandleCertChild
import MinorDecomp.Nest.BandAlgoLetterHandleCertifies
import MinorDecomp.Nest.BandAlgoLetterHandleCertRectMask
import MinorDecomp.Nest.BandAlgoGluePlanarSphere
import MinorDecomp.Nest.BandAlgoLetterBuildProcs
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Facts and Encoding Helpers for Handle Stage (f) (`BandAlgoLetterHandleRunOutMath`)

Collects all pure mathematical facts and encoding helpers required by the Stage (f) (`lhRunOut`)
procedures and their verification:

- `lhRunOut_graphEncode_get`: extracts `(G.edge e).1` and `(G.edge e).2` from `G.encode`.
- `lhRunOut_cyl_part1_graph`, `lhRunOut_cyl_rayVerts`, `lhRunOut_gapRays_sum_le`: cylinder part
  lookup and gap radial path total length bound on `idx.cylEnc`.
- `lhRunOut_markListMask_foldl`, `lhRunOut_markListMask_step`: relates `layerMarkSlice` / loop
  marking to `markListMask`.
- `lhRunOut_fillHost_len_le`: `(letterFillHostDet H holeIdx.1 Vh Eh).encode.length ≤ H.encode.length + Vh.length + Eh.length`.
- `lhRunOut_opening_eq`: expresses `(lhOutD idx st).opening` as four `bandOpeningDet` quarters.
- `lhRunOut_answerWords_eq`: `(letterHandleDet idx st).answerWords = encParts [(rc 0).Zl, B.encode, Vh, Eh, out.cyl']`.
- `LhRunOutFacts` and `lhRunOut_facts`: bundles all pure lengths, bounds, and vertex/flag limits
  for handle Stage (f) from `Lemma107Pre wallBandStepD idx`, `idx.ℓ = .handle`, and
  `lhRunStripPost idx st`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Encoding, Cylinder-Part, Mask, and Host-Fill Helpers -/

public section

lemma lhRunOut_encPairs_get (ps : List (ℕ × ℕ)) {e : ℕ} (he : e < ps.length) :
    (encPairs ps)[1 + 2 * e]'(by rw [encPairs_length]; wr_omega) = (ps[e]'he).1 ∧
    (encPairs ps)[2 + 2 * e]'(by rw [encPairs_length]; wr_omega) = (ps[e]'he).2 := by
  induction ps generalizing e with
  | nil => simp at he
  | cons p tl ih =>
    cases e with
    | zero => simp [encPairs]
    | succ e' =>
      have he' : e' < tl.length := by simpa using he
      obtain ⟨h1, h2⟩ := ih he'
      have hexp : encPairs (p :: tl) = (tl.length + 1) :: p.1 :: p.2 :: (encPairs tl).tail := by
        simp [encPairs]
      have htail : ∀ j (hj : j < (encPairs tl).tail.length),
          (encPairs tl).tail[j]'hj = (encPairs tl)[j + 1]'(by
            have : (encPairs tl).length = 1 + 2 * tl.length := encPairs_length tl
            simp only [List.length_tail] at hj; wr_omega) :=
        fun j hj => List.getElem_tail (h := hj)
      constructor
      · simp only [hexp]
        have hlen : 2 * e' < (encPairs tl).tail.length := by
          rw [List.length_tail, encPairs_length]; wr_omega
        calc ((tl.length + 1) :: p.1 :: p.2 :: (encPairs tl).tail)[1 + 2 * (e' + 1)]'_
            = (encPairs tl).tail[2 * e']'hlen := by
              simp only [show 1 + 2 * (e' + 1) = ((2 * e' + 1) + 1) + 1 by wr_omega,
                List.getElem_cons_succ]
          _ = (encPairs tl)[1 + 2 * e']'(by rw [encPairs_length]; wr_omega) := by
              convert htail (2 * e') hlen using 2; wr_omega
          _ = (tl[e']'he').1 := h1
          _ = ((p :: tl)[e' + 1]'he).1 := rfl
      · simp only [hexp]
        have hlen : 1 + 2 * e' < (encPairs tl).tail.length := by
          rw [List.length_tail, encPairs_length]; wr_omega
        calc ((tl.length + 1) :: p.1 :: p.2 :: (encPairs tl).tail)[2 + 2 * (e' + 1)]'_
            = (encPairs tl).tail[1 + 2 * e']'hlen := by
              simp only [show 2 + 2 * (e' + 1) = (((1 + 2 * e') + 1) + 1) + 1 by wr_omega,
                List.getElem_cons_succ]
          _ = (encPairs tl)[2 + 2 * e']'(by rw [encPairs_length]; wr_omega) := by
              convert htail (1 + 2 * e') hlen using 2; wr_omega
          _ = (tl[e']'he').2 := h2
          _ = ((p :: tl)[e' + 1]'he).2 := rfl

lemma lhRunOut_graphEncode_get (G : Graph) {e : ℕ} (he : e < G.m) :
    G.encode[2 + 2 * e]'(by rw [graph_encode_length]; wr_omega) = (G.edge ⟨e, he⟩).1 ∧
    G.encode[3 + 2 * e]'(by rw [graph_encode_length]; wr_omega) = (G.edge ⟨e, he⟩).2 := by
  have he' : e < G.edges.length := he
  obtain ⟨h1, h2⟩ := lhRunOut_encPairs_get G.edges he'
  constructor
  · change (G.n :: encPairs G.edges)[2 + 2 * e]'_ = (G.edges[e]'he').1
    simp only [show 2 + 2 * e = (1 + 2 * e) + 1 by wr_omega, List.getElem_cons_succ]
    exact h1
  · change (G.n :: encPairs G.edges)[3 + 2 * e]'_ = (G.edges[e]'he').2
    simp only [show 3 + 2 * e = (2 + 2 * e) + 1 by wr_omega, List.getElem_cons_succ]
    exact h2

lemma lhRunOut_markListMask_zero (N : ℕ) :
    markListMask N [] = List.replicate N 0 := by
  apply List.ext_getElem (by simp [markListMask])
  intro i h1 h2; simp [markListMask]

lemma lhRunOut_markListMask_append_singleton (N : ℕ) (xs : List ℕ) (v : ℕ) :
    (if v < (markListMask N xs).length then (markListMask N xs).set v 1 else markListMask N xs) =
      markListMask N (xs ++ [v]) := by
  have hL : (markListMask N xs).length = N := by simp [markListMask]
  rw [hL]
  split_ifs with hv
  · apply List.ext_getElem (by simp [markListMask])
    intro i h1 h2
    have hi : i < N := by simpa [markListMask] using h2
    by_cases hiv : i = v
    · subst hiv; simp [markListMask, List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hiv)]; simp [markListMask, hiv]
  · apply List.ext_getElem (by simp [markListMask])
    intro i h1 h2
    have hi : i < N := by simpa [markListMask] using h2
    have hne : i ≠ v := by wr_omega
    simp [markListMask, hne]

lemma lhRunOut_markListMask_foldl (N : ℕ) (xs : List ℕ) :
    xs.foldl (fun a v => if v < a.length then a.set v 1 else a) (List.replicate N 0) =
      markListMask N xs := by
  suffices ∀ (pref suf : List ℕ),
      suf.foldl (fun a v => if v < a.length then a.set v 1 else a) (markListMask N pref) =
        markListMask N (pref ++ suf) by
    simpa [lhRunOut_markListMask_zero] using this [] xs
  intro pref suf
  induction suf generalizing pref with
  | nil => simp
  | cons v tl ih =>
    simp only [List.foldl_cons]
    rw [lhRunOut_markListMask_append_singleton, ih (pref ++ [v]), List.append_assoc]
    rfl

lemma lhRunOut_fillHost_len_le (H : Rendition) (holeIdx : Fin H.cells.length)
    (Vh Eh : List ℕ) :
    (letterFillHostDet H holeIdx.1 Vh Eh).encode.length ≤
      H.encode.length + Vh.length + Eh.length := by
  have hcell : ∀ c : Cell, c.encode.length = c.ports.length + c.verts.length + c.edges.length + 4 := by
    intro c; simp [Cell.encode, encList]; wr_omega
  have hset : H.cells.set holeIdx.1 ⟨H.cells[holeIdx].ports, Vh, Eh, H.cells[holeIdx].face⟩ =
      H.cells.take holeIdx.1 ++ [⟨H.cells[holeIdx].ports, Vh, Eh, H.cells[holeIdx].face⟩] ++
        H.cells.drop (holeIdx.1 + 1) := by
    rw [List.set_eq_take_cons_drop _ holeIdx.2]; simp [List.append_assoc]
  have horig : H.cells = H.cells.take holeIdx.1 ++ [H.cells[holeIdx]] ++
      H.cells.drop (holeIdx.1 + 1) := by
    have hdrop : H.cells.drop holeIdx.1 = H.cells[holeIdx] :: H.cells.drop (holeIdx.1 + 1) :=
      List.drop_eq_getElem_cons holeIdx.2
    conv_lhs => rw [← List.take_append_drop holeIdx.1 H.cells, hdrop]
    simp
  have hget : H.cells.getD holeIdx.1 ⟨[], [], [], 0⟩ = H.cells[holeIdx] :=
    List.getD_eq_getElem _ _ holeIdx.2
  unfold letterFillHostDet Rendition.encode
  dsimp only
  rw [hget, List.length_set, hset]
  simp only [List.length_append, List.length_cons, List.length_nil, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, hcell]
  have hOrigLen : (H.cells.flatMap Cell.encode).length =
      ((H.cells.take holeIdx.1).flatMap Cell.encode).length +
      (H.cells[holeIdx].ports.length + H.cells[holeIdx].verts.length +
        H.cells[holeIdx].edges.length + 4) +
      ((H.cells.drop (holeIdx.1 + 1)).flatMap Cell.encode).length := by
    conv_lhs => rw [horig]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, hcell]
  wr_omega

lemma lhRunOut_ascCompact_len_le (N : ℕ) (mask : List ℕ) :
    (ascCompactList N mask).length ≤ N := by
  unfold ascCompactList
  exact (List.length_filter_le _ _).trans (by simp)

lemma lhRunOut_cylParts_len (idx : Lemma107Idx) :
    (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).length =
      9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := by
  unfold cylParts
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  wr_omega

lemma lhRunOut_cyl_part1_graph (idx : Lemma107Idx) :
    let ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let s1 := partStart ps 1
    2 < idx.cylEnc.length ∧
    idx.cylEnc[2]'(by
      have h1 := encParts_length ps
      have h2 : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lhRunOut_cylParts_len idx
      change 2 < (encParts ps).length; wr_omega) = s1 ∧
    s1 + idx.S.graph.encode.length ≤ idx.cylEnc.length ∧
    (idx.cylEnc.drop s1).take idx.S.graph.encode.length = idx.S.graph.encode := by
  dsimp only
  wr_set ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hpsL : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    lhRunOut_cylParts_len idx
  have hp1 : ps.getD 1 [] = idx.S.graph.encode := by simp [ps, cylParts]
  have h2 : partStart ps 2 = partStart ps 1 + idx.S.graph.encode.length := by
    rw [partStart_succ ps (by wr_omega), hp1]
  have hle : partStart ps 2 ≤ (encParts ps).length := partStart_le_encParts ps 2
  refine ⟨by change 2 < (encParts ps).length; rw [encParts_length]; wr_omega, ?_,
    by change partStart ps 1 + idx.S.graph.encode.length ≤ (encParts ps).length; wr_omega, ?_⟩
  · have h := encParts_getD_start ps (i := 1) (by wr_omega)
    rw [List.getD_eq_getElem _ _ (by rw [encParts_length]; wr_omega)] at h
    exact h
  · have h := encParts_drop_take ps (i := 1) (by wr_omega)
    rw [hp1] at h
    exact h

lemma lhRunOut_cyl_rayVerts (idx : Lemma107Idx) {rIdx : ℕ} (hr : rIdx < idx.K) :
    let ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let pid := 9 + 2 * idx.s + rIdx
    let sR := partStart ps pid
    let eR := partStart ps (pid + 1)
    pid + 2 < idx.cylEnc.length ∧
    idx.cylEnc[pid + 1]'(by
      have h1 := encParts_length ps
      have h2 : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lhRunOut_cylParts_len idx
      change pid + 1 < (encParts ps).length; wr_omega) = sR ∧
    idx.cylEnc[pid + 2]'(by
      have h1 := encParts_length ps
      have h2 : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lhRunOut_cylParts_len idx
      change pid + 2 < (encParts ps).length; wr_omega) = eR ∧
    eR = sR + (idx.P ⟨rIdx, hr⟩).verts.length ∧
    eR ≤ idx.cylEnc.length ∧
    (idx.cylEnc.drop sR).take (idx.P ⟨rIdx, hr⟩).verts.length = (idx.P ⟨rIdx, hr⟩).verts := by
  dsimp only
  wr_set ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  wr_set pid := 9 + 2 * idx.s + rIdx
  have hpsL : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    lhRunOut_cylParts_len idx
  have hpid : pid < ps.length := by wr_omega
  have hget : ps.getD pid [] = (idx.P ⟨rIdx, hr⟩).verts := by
    unfold ps cylParts
    simp only [List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by simp [pid]; wr_omega)]
    simp only [List.length_cons, List.length_nil]
    rw [List.getD_append_right _ _ _ _ (by simp [pid]; wr_omega)]
    simp only [List.length_ofFn]
    rw [List.getD_append_right _ _ _ _ (by simp [pid]; wr_omega)]
    simp only [List.length_ofFn, show pid - 9 - idx.s - idx.s = rIdx by wr_omega]
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by simp [hr]),
      List.getElem_ofFn]
  have heR : partStart ps (pid + 1) = partStart ps pid + (idx.P ⟨rIdx, hr⟩).verts.length := by
    rw [partStart_succ ps hpid, hget]
  have hle : partStart ps (pid + 1) ≤ (encParts ps).length := partStart_le_encParts ps (pid + 1)
  refine ⟨by change pid + 2 < (encParts ps).length; rw [encParts_length]; wr_omega, ?_, ?_, heR, hle, ?_⟩
  · have h := encParts_getD_start ps (i := pid) (by wr_omega)
    rw [List.getD_eq_getElem _ _ (by rw [encParts_length]; wr_omega)] at h
    exact h
  · have h := encParts_getD_start ps (i := pid + 1) (by wr_omega)
    rw [List.getD_eq_getElem _ _ (by rw [encParts_length]; wr_omega)] at h
    exact h
  · have h := encParts_drop_take ps hpid
    rw [hget] at h
    exact h

private lemma lhRunOut_sum_sub_fin_le {N : ℕ} (f : Fin N → ℕ) {n : ℕ} (g : Fin n → Fin N)
    (hg : Function.Injective g) :
    (List.finRange n).foldl (fun acc k => acc + f (g k)) 0 ≤
      (List.finRange N).foldl (fun acc i => acc + f i) 0 := by
  have hfold : ∀ (α : Type) (l : List α) (h : α → ℕ) (a : ℕ),
      l.foldl (fun acc x => acc + h x) a = a + (l.map h).sum := by
    intro α l h a
    induction l generalizing a with
    | nil => simp
    | cons x tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; wr_omega
  rw [hfold, hfold, Nat.zero_add, Nat.zero_add]
  have hL : ((List.finRange n).map (fun k => f (g k))).sum =
      ∑ k : Fin n, f (g k) := (Fin.sum_univ_def _).symm
  have hR : ((List.finRange N).map f).sum = ∑ i : Fin N, f i :=
    (Fin.sum_univ_def _).symm
  rw [hL, hR]
  calc ∑ k : Fin n, f (g k)
      = ∑ i ∈ Finset.univ.image g, f i := (Finset.sum_image (fun a _ b _ h => hg h)).symm
    _ ≤ ∑ i : Fin N, f i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

lemma lhRunOut_gapRays_sum_le (idx : Lemma107Idx) (hgap : StrictMono idx.gap) :
    ((List.finRange idx.n).map fun k => (idx.P (idx.gap k)).verts.length).sum ≤
      idx.cylEnc.length := by
  have hsum_fold : ∀ (α : Type) (l : List α) (h : α → ℕ),
      l.foldl (fun acc x => acc + h x) 0 = (l.map h).sum := by
    intro α l h
    have aux : ∀ a, l.foldl (fun acc x => acc + h x) a = a + (l.map h).sum := by
      induction l with
      | nil => intro a; simp
      | cons x tl ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; wr_omega
    simpa using aux 0
  have h1 : ((List.finRange idx.n).map fun k => (idx.P (idx.gap k)).verts.length).sum ≤
      ((List.finRange idx.K).map fun r => (idx.P r).verts.length).sum := by
    rw [← hsum_fold, ← hsum_fold]
    exact lhRunOut_sum_sub_fin_le (fun r => (idx.P r).verts.length) idx.gap hgap.injective
  have h2 : ((List.finRange idx.K).map fun r => (idx.P r).verts.length).sum ≤
      idx.cylEnc.length := by
    change _ ≤ (encParts (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P)).length
    rw [encParts_length]
    have hflat : (List.ofFn fun k : Fin idx.K => (idx.P k).verts).flatten.length =
        ((List.finRange idx.K).map fun r => (idx.P r).verts.length).sum := by
      rw [List.length_flatten, List.ofFn_eq_map, List.map_map]; rfl
    have hsub : (List.ofFn fun k : Fin idx.K => (idx.P k).verts).flatten.length ≤
        (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).flatten.length := by
      unfold cylParts
      simp only [List.flatten_append, List.length_append]
      wr_omega
    rw [← List.length_flatten]
    wr_omega
  exact h1.trans h2

/-! ## 2. Handle Stage (f) Identities and Pure Facts (`LhRunOutFacts`, `lhRunOut_facts`) -/

lemma lhRunOut_opening_eq (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    (lhOutD idx st).opening =
      bandOpeningDet (rc 0).xR (rc 1).x1 sp.inG1 (rc 1).inL ++
      bandOpeningDet (rc 1).y1 (rc 0).x1 sp.inG4 (rc 0).inL ++
      bandOpeningDet (rc 0).y1 (rc 1).yR sp.inG3 (rc 1).inR ++
      bandOpeningDet (rc 1).xR (rc 0).yR sp.inG2 (rc 0).inR := by
  simp [lhOutD, letterHandleOutDet, bandOpeningDet, List.append_assoc]

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleHostDet letterHandleOutDet in
lemma lhRunOut_answerWords_eq (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := lhRfA idx
    let rfR := lhRfR idx st
    let sp := lhSpD idx st
    let hs := letterHandleHostDet cr rc rfA rfR sp
    let out := lhOutD idx st
    let Vh := ascCompactList idx.S.graph.n out.holeVMask
    let Eh := ascCompactList idx.S.graph.m out.holeEMask
    let B := letterFillHostDet hs.H hs.holeIdx.1 Vh Eh
    (letterHandleDet idx st).answerWords = encParts [(rc 0).Zl, B.encode, Vh, Eh, out.cyl'] := by
  have hsp : (letterHandleDet idx st).split.G = idx.S.graph ∧
      (letterHandleDet idx st).split.vMask = (lhOutD idx st).holeVMask ∧
      (letterHandleDet idx st).split.eMask = (lhOutD idx st).holeEMask :=
    letterHandleDet_split
  unfold BandLetterBuildInput.answerWords BandLetterBuildInput.filledHost lemma107Words
  rw [hsp.1, hsp.2.1, hsp.2.2]
  rfl

lemma lhRunOut_out_lens (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    (lhOutD idx st).voutMask.length = idx.S.graph.n ∧
    (lhOutD idx st).eoutMask.length = idx.S.graph.m ∧
    (lhOutD idx st).holeVMask.length = idx.S.graph.n ∧
    (lhOutD idx st).holeEMask.length = idx.S.graph.m ∧
    (lhOutD idx st).cut.length = idx.n ∧
    (lhOutD idx st).join.length = idx.n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [lhOutD, letterHandleOutDet, bandVoutMaskDet]
  · simp [lhOutD, letterHandleOutDet, bandEoutMaskDet]
  · exact orMasks_length _ _ _
  · exact orMasks_length _ _ _
  · simp [lhOutD, letterHandleOutDet]
  · simp [lhOutD, letterHandleOutDet]

/-- Bundled pure facts needed by the handle Stage (f) procedures. -/
structure LhRunOutFacts (idx : Lemma107Idx) (st : LetterHandleStripOut) : Prop where
  hn10 : 10 ≤ idx.n
  hG_edges : ∀ e : Fin idx.S.graph.m,
    (idx.S.graph.edge e).1 < idx.S.graph.n ∧ (idx.S.graph.edge e).2 < idx.S.graph.n
  hGn_le : idx.S.graph.n ≤ idx.cylEnc.length
  hGm_le : idx.S.graph.m ≤ idx.cylEnc.length
  hOp_lt : ∀ v ∈ (lhOutD idx st).opening, v < idx.S.graph.n
  hOp_len : (lhOutD idx st).opening.length ≤ idx.S.graph.n
  hvMask_len : (letterHandleCropDet idx).ring.vMask_g.length = idx.S.graph.n
  heMask_len : (letterHandleCropDet idx).ring.eMask_g.length = idx.S.graph.m
  hrectV0_len : (lhRcD idx st 0).rectVMask.length = idx.S.graph.n
  hrectE0_len : (lhRcD idx st 0).rectEMask.length = idx.S.graph.m
  hrectV1_len : (lhRcD idx st 1).rectVMask.length = idx.S.graph.n
  hrectE1_len : (lhRcD idx st 1).rectEMask.length = idx.S.graph.m
  hcoreV_len : (lhSpD idx st).lv.coreVTop.length = idx.S.graph.n
  hcoreE_len : (lhSpD idx st).lv.coreETop.length = idx.S.graph.m
  hselAll_len : 4 * idx.n + 4 ≤ (lhRcD idx st 0).selAll.length
  hSel_len : (lhOutD idx st).sel.length = idx.n
  hZl_len : (lhRcD idx st 0).Zl.length ≤ idx.S.graph.n
  hD_len : (lhSpD idx st).D.length = 3 * idx.n + 2
  hGam_len : (lhSpD idx st).lv.Γ.length = 3 * idx.n + 2
  hDTop_lt : ∀ v ∈ ((lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts, v < idx.S.graph.n
  hGamTop_lt : ∀ f ∈ (lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) [],
    f < (lhSpD idx st).A_sph.F ∧ (lhSpD idx st).A_sph.labN f - 1 < idx.S.graph.n
  hDTop_len_le : ((lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts.length ≤
    (lpSphereWords (lhSphRec (idx := idx) (lhSpD idx st) (lhOutD idx st).opening)).length
  hGamTop_len_le : ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) []).length ≤
    (lpSphereWords (lhSphRec (idx := idx) (lhSpD idx st) (lhOutD idx st).opening)).length
  hGap_mono : StrictMono idx.gap
  hRay_lt : ∀ k : Fin idx.n, ∀ v ∈ (idx.P (idx.gap k)).verts, v < idx.S.graph.n

end

section FactsProof

private lemma lhRunOut_list_mem_le_flatten {α : Type} {xs : List α} {ls : List (List α)}
    (h : xs ∈ ls) : xs.length ≤ ls.flatten.length := by
  induction ls with
  | nil => simp at h
  | cons a tl ih =>
    simp only [List.mem_cons] at h
    simp only [List.flatten_cons, List.length_append]
    rcases h with rfl | h
    · wr_omega
    · have := ih h; wr_omega

private lemma lhRunOut_bandSphere_top_facts {G : Graph} {n : ℕ} (sph : BandSphere G n)
    (sp : PlanarSphereDet) (hW : sph.words = lpSphereWords sp)
    (hDL : sp.D.length = 3 * n + 2) (hGL : sp.Γ.length = 3 * n + 2) :
    (∀ v ∈ sp.ports, v < G.n) ∧
    sp.ports.length ≤ G.n ∧
    (∀ v ∈ (sp.D.getD (3 * n + 1) ⟨[], []⟩).verts, v < G.n) ∧
    (∀ f ∈ sp.Γ.getD (3 * n + 1) [], f < sp.M.F ∧ sp.M.labN f - 1 < G.n) := by
  have hLenParts : (lpSphereParts sp).length = sph.parts.length := by
    have h0 := congrArg (fun ws => ws.getD 0 0) hW
    dsimp only [BandSphere.words, lpSphereWords, encParts] at h0
    simpa using h0.symm
  have hSphPartsLen : sph.parts.length = 3 + 2 * sph.cells.length + 9 * n + 6 := by
    unfold BandSphere.parts
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
    wr_omega
  have hUnp : ∀ i < sph.parts.length, (lpSphereParts sp).getD i [] = sph.parts.getD i [] := fun i hi => by
    have h1 := congrArg (fun ws => unpackPart ws i) hW
    dsimp only [BandSphere.words, lpSphereWords] at h1
    rw [unpackPart_encParts _ hi, unpackPart_encParts _ (hLenParts.symm ▸ hi)] at h1
    exact h1.symm
  have hMenc : sp.M.encode = sph.M.encode := by
    have h0 := hUnp 0 (by wr_omega)
    dsimp only [lpSphereParts, BandSphere.parts] at h0
    simpa using h0
  have hMF : sp.M.F = sph.M.F := by
    have := congrArg (fun ws => ws.getD 0 0) hMenc
    simpa [NodeMap.encode, Map.encode] using this
  have hMlab : ∀ f (hf : f < sp.M.F), sp.M.labN f = sph.M.labN f := by
    intro f hf
    have h4 : (sp.M.encode).getD (1 + 3 * sp.M.F + f) 0 = (sph.M.encode).getD (1 + 3 * sph.M.F + f) 0 := by
      rw [hMenc, hMF]
    have hL : (sp.M.encode).getD (1 + 3 * sp.M.F + f) 0 = sp.M.labN f := by
      unfold NodeMap.encode Map.encode
      simp only [List.cons_append, List.append_assoc]
      rw [show 1 + 3 * sp.M.F + f = (3 * sp.M.F + f) + 1 by wr_omega, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_ofFn]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_ofFn]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_ofFn, show 3 * sp.M.F + f - sp.M.F - sp.M.F - sp.M.F = f by wr_omega]
      rw [List.getD_eq_getElem _ _ (by simp [hf]), List.getElem_ofFn]
      simp [NodeMap.labN, hf]
    have hR : (sph.M.encode).getD (1 + 3 * sph.M.F + f) 0 = sph.M.labN f := by
      have hf' : f < sph.M.F := hMF ▸ hf
      unfold NodeMap.encode Map.encode
      simp only [List.cons_append, List.append_assoc]
      rw [show 1 + 3 * sph.M.F + f = (3 * sph.M.F + f) + 1 by wr_omega, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_ofFn]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_ofFn]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_ofFn, show 3 * sph.M.F + f - sph.M.F - sph.M.F - sph.M.F = f by wr_omega]
      rw [List.getD_eq_getElem _ _ (by simp [hf']), List.getElem_ofFn]
      simp [NodeMap.labN, hf']
    rw [← hL, ← hR, h4]
  have hPorts : sp.ports = sph.ports := by
    have h2 := hUnp 2 (by wr_omega)
    dsimp only [lpSphereParts, BandSphere.parts] at h2
    simpa using h2
  have hPortsLt : ∀ v ∈ sp.ports, v < G.n := fun v hv => by
    rw [hPorts] at hv
    obtain ⟨x, _, pos, _, _, hlab⟩ := sph.ports_app
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact sph.nodes_lt _ ⟨_, hlab ⟨i, hi⟩⟩
  have hPortsLen : sp.ports.length ≤ G.n := by
    have hsub : sp.ports.toFinset ⊆ Finset.range G.n := fun v hv =>
      Finset.mem_range.mpr (hPortsLt v (List.mem_toFinset.mp hv))
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hPorts ▸ sph.ports_nodup), Finset.card_range] at hc
    exact hc
  have hCellsLen : sp.cells.length = sph.cells.length := by
    have h1 := hUnp 1 (by wr_omega)
    dsimp only [lpSphereParts, BandSphere.parts] at h1
    have hm : [sp.fOpen, sp.fOut, sp.cells.length] = [sph.fOpen.1, sph.fOut.1, sph.cells.length] := by
      simpa using h1
    injection hm with _ hr1; injection hr1 with _ hr2; injection hr2
  wr_set top := 3 * n + 1
  have hDTopEq : (sp.D.getD top ⟨[], []⟩).verts = (sph.D ⟨top, by wr_omega⟩).verts := by
    have hidx := hUnp (3 + 2 * sp.cells.length + top) (by wr_omega)
    have hL : (lpSphereParts sp).getD (3 + 2 * sp.cells.length + top) [] =
        (sp.D.getD top ⟨[], []⟩).verts := by
      unfold lpSphereParts
      simp only [List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_cons, List.length_nil]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_map]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_map, List.length_range,
        show 3 + 2 * sp.cells.length + top - 3 - sp.cells.length - sp.cells.length = top by wr_omega]
      rw [List.getD_eq_getElem _ _ (by simp [hDL]; wr_omega),
        List.getElem_append_left (by simp [hDL]; wr_omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by wr_omega)]
    have hR : sph.parts.getD (3 + 2 * sp.cells.length + top) [] =
        (sph.D ⟨top, by wr_omega⟩).verts := by
      unfold BandSphere.parts
      simp only [List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_cons, List.length_nil]
      rw [List.getD_append_right _ _ _ _ (by simp [hCellsLen]; wr_omega)]
      simp only [List.length_ofFn]
      rw [List.getD_append_right _ _ _ _ (by simp [hCellsLen]; wr_omega)]
      simp only [List.length_ofFn,
        show 3 + 2 * sp.cells.length + top - 3 - sph.cells.length - sph.cells.length = top by wr_omega]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_append_left (by simp; wr_omega), List.getElem_ofFn]
    rw [← hL, ← hR, hidx]
  have hGamTopEq : sp.Γ.getD top [] = (sph.Γ ⟨top, by wr_omega⟩).map Fin.val := by
    have hidx := hUnp (3 + 2 * sp.cells.length + 2 * (3 * n + 2) + top) (by wr_omega)
    have hL : (lpSphereParts sp).getD (3 + 2 * sp.cells.length + 2 * (3 * n + 2) + top) [] =
        sp.Γ.getD top [] := by
      have h := lpSphereParts_getD_gamma sp (i := top) (by wr_omega)
      rw [hDL] at h
      rw [h, List.getD_eq_getElem _ _ (by wr_omega)]
    have hR : sph.parts.getD (3 + 2 * sp.cells.length + 2 * (3 * n + 2) + top) [] =
        (sph.Γ ⟨top, by wr_omega⟩).map Fin.val := by
      unfold BandSphere.parts
      simp only [List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
      simp only [List.length_cons, List.length_nil]
      rw [List.getD_append_right _ _ _ _ (by simp [hCellsLen]; wr_omega)]
      simp only [List.length_ofFn]
      rw [List.getD_append_right _ _ _ _ (by simp [hCellsLen]; wr_omega)]
      simp only [List.length_ofFn]
      rw [List.getD_append_right _ _ _ _ (by simp [hCellsLen]; wr_omega)]
      simp only [List.length_ofFn]
      rw [List.getD_append_right _ _ _ _ (by simp [hCellsLen]; wr_omega)]
      simp only [List.length_ofFn,
        show 3 + 2 * sp.cells.length + 2 * (3 * n + 2) + top - 3 - sph.cells.length -
          sph.cells.length - (3 * n + 2) - (3 * n + 2) = top by wr_omega]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_ofFn]
    rw [← hL, ← hR, hidx]
  have hDTopLt : ∀ v ∈ (sp.D.getD top ⟨[], []⟩).verts, v < G.n := fun v hv => by
    rw [hDTopEq] at hv
    exact (sph.D_cyc ⟨top, by wr_omega⟩).2.2.2.2.1 v hv
  have hGamTopLt : ∀ f ∈ sp.Γ.getD top [], f < sp.M.F ∧ sp.M.labN f - 1 < G.n := fun f hf => by
    rw [hGamTopEq, List.mem_map] at hf
    obtain ⟨z, hz, rfl⟩ := hf
    refine ⟨hMF.symm ▸ z.2, ?_⟩
    rw [hMlab z.1 (hMF.symm ▸ z.2)]
    unfold NodeMap.labN
    simp only [z.2, ↓reduceDIte]
    obtain ⟨⟨v, _, hlab⟩, _⟩ := sph.Γ_lab ⟨top, by wr_omega⟩ z hz
    rw [hlab]
    simp only [labCode, Nat.add_sub_cancel]
    exact sph.nodes_lt v ⟨z, hlab⟩
  exact ⟨hPortsLt, hPortsLen, hDTopLt, hGamTopLt⟩

private lemma lhRunOut_crop_mask_lens (idx : Lemma107Idx) :
    (letterHandleCropDet idx).ring.vMask_g.length = idx.S.graph.n ∧
    (letterHandleCropDet idx).ring.eMask_g.length = idx.S.graph.m ∧
    (letterHandleCropDet idx).ring.S_g.graph.n ≤ idx.S.graph.n := by
  unfold letterHandleCropDet letterRingCropDet; dsimp only
  refine ⟨by simp [innerSideVertMask, markListMask],
    by simp [innerSideEdgeMask, markListMask], ?_⟩
  change (ascCompactList idx.S.graph.n _).length ≤ idx.S.graph.n
  exact lhRunOut_ascCompact_len_le _ _

private lemma lhRunOut_rect_lens (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (st : LetterHandleStripOut) (φ : Fin 2) (hng : cr.ring.S_g.graph.n ≤ idx.S.graph.n) :
    (letterHandleRectDet idx cr st φ).selAll.length = 8 * idx.n ∧
    (letterHandleRectDet idx cr st φ).Zl.length ≤ idx.S.graph.n := by
  unfold letterHandleRectDet letterStripRectDet; dsimp only
  have h1 : (ascCompactList cr.ring.S_g.graph.n st.M_Z).length ≤ cr.ring.S_g.graph.n :=
    lhRunOut_ascCompact_len_le _ _
  split_ifs <;> exact ⟨by simp, by simp only [List.length_map]; wr_omega⟩

private lemma lhRunOut_sel_eq (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    (lhOutD idx st).sel = bandSelDet (lhRcD idx st 0).selAll idx.n := rfl

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleHostDet letterHandleOutDet

public section

/-- Extract all pure facts needed by handle Stage (f) (`lhRunOut`) from `Lemma107Pre`,
`idx.ℓ = .handle`, and `lhRunStripPost idx st`. -/
theorem lhRunOut_facts (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx)
    (hst : lhRunStripPost idx st) :
    LhRunOutFacts idx st := by
  have ⟨_, hn10, hSval, _, _, _, _, hP, _, _, _, _, hGapMono, _⟩ := hpre
  obtain ⟨H, cc, M_CI0, rem0, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  obtain ⟨pc⟩ := lhPasteCert_nonempty hrun
  obtain ⟨G, hG, -, -⟩ := lhGivenW_exists pc
  obtain ⟨hWords, -, -, hCoreV, hCoreE, -, -, -⟩ := letterHandleDet_childParts G pc hG
  have hCB := lhRunMain_crop_bounds (fun _ => 0) idx hℓ hpre
  have hGnLe : idx.S.graph.n ≤ idx.cylEnc.length := hCB.2.1
  have hGmLe : idx.S.graph.m ≤ idx.cylEnc.length := hCB.2.2.1
  obtain ⟨hVM, hEM, hngLe⟩ := lhRunOut_crop_mask_lens idx
  obtain ⟨hSelL0, hZlL⟩ := lhRunOut_rect_lens idx (letterHandleCropDet idx) st 0 hngLe
  have hRV0 : (lhRcD idx st 0).rectVMask.length = idx.S.graph.n := by
    rw [(lhRcD_masks hrun 0).1]; simp [markListMask]
  have hRE0 : (lhRcD idx st 0).rectEMask.length = idx.S.graph.m := by
    rw [(lhRcD_masks hrun 0).2]; simp [markListMask]
  have hRV1 : (lhRcD idx st 1).rectVMask.length = idx.S.graph.n := by
    rw [(lhRcD_masks hrun 1).1]; simp [markListMask]
  have hRE1 : (lhRcD idx st 1).rectEMask.length = idx.S.graph.m := by
    rw [(lhRcD_masks hrun 1).2]; simp [markListMask]
  have hDL : (lhSpD idx st).D.length = 3 * idx.n + 2 := lhSpD_D_length
  have hGL : (lhSpD idx st).lv.Γ.length = 3 * idx.n + 2 := lhSpD_lvΓ_length
  wr_set sphRec := lhSphRec (idx := idx) (lhSpD idx st) (lhOutD idx st).opening
  obtain ⟨hOpLt, hOpLen, hDTopLt, hGamTopLt⟩ :=
    lhRunOut_bandSphere_top_facts ((lhData G).sph ⟨0, Nat.one_pos⟩) sphRec hWords hDL hGL
  have hCoreVL : (lhSpD idx st).lv.coreVTop.length = idx.S.graph.n := by
    rw [hCoreV]; simp [setMask]
  have hCoreEL : (lhSpD idx st).lv.coreETop.length = idx.S.graph.m := by
    rw [hCoreE]; simp [setMask]
  have hWdecomp := lpSphereWords_length_decomp sphRec
  have hDTopLenLe : ((lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts.length ≤
      (lpSphereWords sphRec).length := by
    have hmem : ((lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts ∈
        (lhSpD idx st).D.map Cycle.verts := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.mem_map_of_mem (List.getElem_mem (by wr_omega))
    have hle := lhRunOut_list_mem_le_flatten hmem
    rw [hWdecomp]
    change ((lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts.length ≤
      _ + _ + _ + _ + _ + _ + _ + ((lhSpD idx st).D.map Cycle.verts).flatten.length + _ + _
    wr_omega
  have hGamTopLenLe : ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) []).length ≤
      (lpSphereWords sphRec).length := by
    have hmem : (lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) [] ∈ (lhSpD idx st).lv.Γ := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem (by wr_omega)
    have hle := lhRunOut_list_mem_le_flatten hmem
    rw [hWdecomp]
    change ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) []).length ≤
      _ + _ + _ + _ + _ + _ + _ + _ + _ + (lhSpD idx st).lv.Γ.flatten.length
    wr_omega
  have hSelAll4 : 4 * idx.n + 4 ≤ (lhRcD idx st 0).selAll.length := by
    change 4 * idx.n + 4 ≤ (letterHandleRectDet idx (letterHandleCropDet idx) st 0).selAll.length
    wr_omega
  have hSelL : (lhOutD idx st).sel.length = idx.n := by
    rw [lhRunOut_sel_eq]
    simp only [bandSelDet, List.length_take, List.length_drop]
    wr_omega
  have hRayLt : ∀ k : Fin idx.n, ∀ v ∈ (idx.P (idx.gap k)).verts, v < idx.S.graph.n := fun k v hv =>
    (hP.1 (idx.gap k)).1.1.2.2.2.1 v hv
  have hGEdges : ∀ e : Fin idx.S.graph.m,
      (idx.S.graph.edge e).1 < idx.S.graph.n ∧ (idx.S.graph.edge e).2 < idx.S.graph.n := fun e =>
    hSval.1 (idx.S.graph.edge e) (List.getElem_mem e.2)
  exact ⟨hn10, hGEdges, hGnLe, hGmLe, hOpLt, hOpLen, hVM, hEM, hRV0, hRE0, hRV1, hRE1,
    hCoreVL, hCoreEL, hSelAll4, hSelL, hZlL, hDL, hGL, hDTopLt, hGamTopLt,
    hDTopLenLe, hGamTopLenLe, hGapMono, hRayLt⟩

end

end FactsProof

end MinorDecomp
