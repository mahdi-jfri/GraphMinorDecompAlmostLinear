/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutFootprint
public import MinorDecomp.Nest.BandAlgoLayersOutProcs
import MinorDecomp.Nest.BandAlgoLetterCrossCert
import MinorDecomp.Nest.BandAlgoLetterCrossCertRect
import MinorDecomp.Nest.BandAlgoGluePlanarSphere
import MinorDecomp.Nest.BandAlgoLetterBuildProcs
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Facts and Size/Encoding Helpers for Crosscap Stage (f) (`BandAlgoLetterCrossRunOutMath`)

Collects all pure mathematical facts required by the Stage (f) (`lcRunOut`) procedures and their
verification, together with shared generic helpers (graph encoding unpack, cylinder part lookup,
gap radial path total length bound, `markListMask` step lemma, and `letterFillHostDet` length bound)
reused by the handle Stage (f) program:

- `lcRunOut_graphEncode_get`: extracts `G.n`, `G.m`, `(G.edge e).1`, `(G.edge e).2` from
  `G.encode`.
- `lcRunOut_cyl_part0`, `lcRunOut_cyl_part1`, `lcRunOut_cyl_rayVerts`,
  `lcRunOut_cyl_gapRays_sum_le`: part-offset and length lemmas on `idx.cylEnc`.
- `lcRunOut_markListMask_step`: single-step update lemma for `markListMask`.
- `lcRunOut_fillHost_len_le`: `B.encode.length ≤ H.encode.length + Vh.length + Eh.length`.
- `lcRunOut_opening_eq`: simplifies `out.opening` to the 8-part concatenation written by
  `lcRunOutOpening`.
- `lcRunOut_facts`: bundles all pure lengths, vertex/flag bounds, and `answerWords` identity for
  crosscap Stage (f) from `Lemma107Pre wallBandStepD idx`, `idx.ℓ = .crosscap`, and
  `LcRunValidStrip idx st`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Shared Pure Helpers (Graph Encoding, Cylinder Parts, `markListMask`, Host Fill) -/

public section

lemma lcRunOut_encPairs_get (ps : List (ℕ × ℕ)) {e : ℕ} (he : e < ps.length) :
    (encPairs ps)[1 + 2 * e]'(by rw [encPairs_length]; wr_omega) = (ps[e]'he).1 ∧
    (encPairs ps)[2 + 2 * e]'(by rw [encPairs_length]; wr_omega) = (ps[e]'he).2 := by
  induction ps generalizing e with
  | nil => simp at he
  | cons p tl ih =>
    cases e with
    | zero =>
      simp [encPairs]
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

lemma lcRunOut_graphEncode_get (G : Graph) {e : ℕ} (he : e < G.m) :
    G.encode[2 + 2 * e]'(by rw [graph_encode_length]; wr_omega) = (G.edge ⟨e, he⟩).1 ∧
    G.encode[3 + 2 * e]'(by rw [graph_encode_length]; wr_omega) = (G.edge ⟨e, he⟩).2 := by
  have he' : e < G.edges.length := he
  obtain ⟨h1, h2⟩ := lcRunOut_encPairs_get G.edges he'
  constructor
  · change (G.n :: encPairs G.edges)[2 + 2 * e]'_ = (G.edges[e]'he').1
    simp only [show 2 + 2 * e = (1 + 2 * e) + 1 by wr_omega, List.getElem_cons_succ]
    exact h1
  · change (G.n :: encPairs G.edges)[3 + 2 * e]'_ = (G.edges[e]'he').2
    simp only [show 3 + 2 * e = (2 + 2 * e) + 1 by wr_omega, List.getElem_cons_succ]
    exact h2

lemma lcRunOut_markListMask_zero (N : ℕ) :
    markListMask N [] = List.replicate N 0 := by
  apply List.ext_getElem (by simp [markListMask])
  intro i h1 h2; simp [markListMask]

lemma lcRunOut_markListMask_append_singleton (N : ℕ) (xs : List ℕ) {v : ℕ} (hv : v < N) :
    (markListMask N xs).set v 1 = markListMask N (xs ++ [v]) := by
  apply List.ext_getElem (by simp [markListMask])
  intro i h1 h2
  have hi : i < N := by simpa [markListMask] using h2
  by_cases hiv : i = v
  · subst hiv
    simp [markListMask, List.getElem_set_self]
  · rw [List.getElem_set_ne (Ne.symm hiv)]
    simp [markListMask, hiv]

lemma lcRunOut_fillHost_len_le (H : Rendition) (holeIdx : Fin H.cells.length)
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

lemma lcRunOut_ascCompact_len_le (N : ℕ) (mask : List ℕ) :
    (ascCompactList N mask).length ≤ N := by
  unfold ascCompactList
  exact (List.length_filter_le _ _).trans (by simp)

lemma lcRunOut_cylParts_len (idx : Lemma107Idx) :
    (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).length =
      9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := by
  unfold cylParts
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  wr_omega

lemma lcRunOut_cyl_part0 (idx : Lemma107Idx) :
    let ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let s0 := partStart ps 0
    1 < idx.cylEnc.length ∧
    idx.cylEnc[1]'(by
      have h1 := encParts_length ps
      have h2 : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lcRunOut_cylParts_len idx
      change 1 < (encParts ps).length; wr_omega) = s0 ∧
    s0 + 3 ≤ idx.cylEnc.length ∧
    idx.cylEnc[s0]'(by
      have h1 : partStart ps 1 ≤ (encParts ps).length := partStart_le_encParts ps 1
      have h2 : partStart ps 1 = s0 + 3 := by
        rw [partStart_succ ps (by rw [lcRunOut_cylParts_len]; wr_omega)]; simp [ps, s0, cylParts]
      change s0 < (encParts ps).length; wr_omega) = idx.s ∧
    idx.cylEnc[s0 + 1]'(by
      have h1 : partStart ps 1 ≤ (encParts ps).length := partStart_le_encParts ps 1
      have h2 : partStart ps 1 = s0 + 3 := by
        rw [partStart_succ ps (by rw [lcRunOut_cylParts_len]; wr_omega)]; simp [ps, s0, cylParts]
      change s0 + 1 < (encParts ps).length; wr_omega) = idx.K := by
  dsimp only
  wr_set ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hpsL : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    lcRunOut_cylParts_len idx
  have hlen : idx.cylEnc.length = (encParts ps).length := rfl
  have h1 : partStart ps 1 ≤ (encParts ps).length := partStart_le_encParts ps 1
  have h2 : partStart ps 1 = partStart ps 0 + 3 := by
    rw [partStart_succ ps (by wr_omega)]; simp [ps, cylParts]
  have hp0 : ps.getD 0 [] = [idx.s, idx.K, idx.R.cells.length] := by simp [ps, cylParts]
  refine ⟨by rw [hlen, encParts_length]; wr_omega, ?_,
    by change partStart ps 0 + 3 ≤ (encParts ps).length; wr_omega, ?_, ?_⟩
  · have h := encParts_getD_start ps (i := 0) (by wr_omega)
    rw [List.getD_eq_getElem _ _ (by rw [encParts_length]; wr_omega)] at h
    exact h
  · have h := encParts_getD_part ps (i := 0) (j := 0) (by wr_omega) (by rw [hp0]; simp)
    rw [List.getD_eq_getElem _ _ (by wr_omega), hp0] at h
    exact h
  · have h := encParts_getD_part ps (i := 0) (j := 1) (by wr_omega) (by rw [hp0]; simp)
    rw [List.getD_eq_getElem _ _ (by wr_omega), hp0] at h
    exact h

lemma lcRunOut_cyl_part1_graph (idx : Lemma107Idx) :
    let ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let s1 := partStart ps 1
    2 < idx.cylEnc.length ∧
    idx.cylEnc[2]'(by
      have h1 := encParts_length ps
      have h2 : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lcRunOut_cylParts_len idx
      change 2 < (encParts ps).length; wr_omega) = s1 ∧
    s1 + idx.S.graph.encode.length ≤ idx.cylEnc.length ∧
    (idx.cylEnc.drop s1).take idx.S.graph.encode.length = idx.S.graph.encode := by
  dsimp only
  wr_set ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hpsL : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    lcRunOut_cylParts_len idx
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

lemma lcRunOut_cyl_rayVerts (idx : Lemma107Idx) {rIdx : ℕ} (hr : rIdx < idx.K) :
    let ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let pid := 9 + 2 * idx.s + rIdx
    let sR := partStart ps pid
    let eR := partStart ps (pid + 1)
    pid + 2 < idx.cylEnc.length ∧
    idx.cylEnc[pid + 1]'(by
      have h1 := encParts_length ps
      have h2 : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lcRunOut_cylParts_len idx
      change pid + 1 < (encParts ps).length; wr_omega) = sR ∧
    idx.cylEnc[pid + 2]'(by
      have h1 := encParts_length ps
      have h2 : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lcRunOut_cylParts_len idx
      change pid + 2 < (encParts ps).length; wr_omega) = eR ∧
    eR = sR + (idx.P ⟨rIdx, hr⟩).verts.length ∧
    eR ≤ idx.cylEnc.length ∧
    (idx.cylEnc.drop sR).take (idx.P ⟨rIdx, hr⟩).verts.length = (idx.P ⟨rIdx, hr⟩).verts := by
  dsimp only
  wr_set ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  wr_set pid := 9 + 2 * idx.s + rIdx
  have hpsL : ps.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    lcRunOut_cylParts_len idx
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

private lemma sum_sub_fin_le {N : ℕ} (f : Fin N → ℕ) {n : ℕ} (g : Fin n → Fin N)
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

lemma lcRunOut_gapRays_sum_le (idx : Lemma107Idx) (hgap : StrictMono idx.gap) :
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
    exact sum_sub_fin_le (fun r => (idx.P r).verts.length) idx.gap hgap.injective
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

/-! ## 2. Crosscap Stage (f) Pure Facts (`lcRunOut_opening_eq`, `lcRunOut_facts`) -/

lemma lcRunOut_opening_eq (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let out := letterCrossOutDet idx cr rc2 sp
    out.opening =
      [rc2.xR] ++ sp.inG1 ++ [rc2.y1] ++ rc2.inL ++
      [rc2.x1] ++ sp.inG2.reverse ++ [rc2.yR] ++ rc2.inR.reverse := by
  simp [letterCrossOutDet, bandOpeningDet, List.append_assoc]

lemma lcRunOut_answerWords_eq (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    let out := letterCrossOutDet idx cr rc2 sp
    let Vh := ascCompactList idx.S.graph.n out.holeVMask
    let Eh := ascCompactList idx.S.graph.m out.holeEMask
    let B := letterFillHostDet hs.H hs.holeIdx.1 Vh Eh
    (letterCrossDet idx st).answerWords = encParts [rc2.Zl, B.encode, Vh, Eh, out.cyl'] := by
  unfold letterCrossDet BandLetterBuildInput.answerWords BandLetterBuildInput.filledHost lemma107Words
  dsimp only
  split_ifs <;> rfl

/-- Bundled pure facts needed by the crosscap Stage (f) procedures. -/
structure LcRunOutFacts (idx : Lemma107Idx) (st : LetterCrossStripOut) : Prop where
  hn10 : 10 ≤ idx.n
  hG_edges : ∀ e : Fin idx.S.graph.m,
    (idx.S.graph.edge e).1 < idx.S.graph.n ∧ (idx.S.graph.edge e).2 < idx.S.graph.n
  hGn_le : idx.S.graph.n ≤ idx.cylEnc.length
  hGm_le : idx.S.graph.m ≤ idx.cylEnc.length
  hOp_lt : ∀ v ∈ (letterCrossOutDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)))).opening, v < idx.S.graph.n
  hOp_len : (letterCrossOutDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)))).opening.length ≤ idx.S.graph.n
  hvMask_len : (letterCrossCropDet idx).vMask_g.length = idx.S.graph.n
  heMask_len : (letterCrossCropDet idx).eMask_g.length = idx.S.graph.m
  hrectV_len : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectVMask.length = idx.S.graph.n
  hrectE_len : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectEMask.length = idx.S.graph.m
  hcoreV_len : (letterCrossSphereDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))).coreVTop.length = idx.S.graph.n
  hcoreE_len : (letterCrossSphereDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))).coreETop.length = idx.S.graph.m
  hselAll_len : 4 * idx.n + 4 ≤ (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.length
  hZl_len : (letterCrossRectDet idx (letterCrossCropDet idx) st).Zl.length ≤ idx.S.graph.n
  hD_len : (letterCrossSphereDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))).D.length = 3 * idx.n + 2
  hGam_len : (letterCrossSphereDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.length = 3 * idx.n + 2
  hDTop_lt : ∀ v ∈ ((letterCrossSphereDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts,
    v < idx.S.graph.n
  hGamTop_lt : ∀ f ∈ (letterCrossSphereDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.getD (3 * idx.n + 1) [],
    let sp := letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))
    f < sp.A_sph.F ∧ sp.A_sph.labN f - 1 < idx.S.graph.n
  hDTop_len_le : ((letterCrossSphereDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts.length ≤
    (lpSphereWords (lcSphRec idx.n
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)))
      (letterCrossOutDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossSphereDet idx (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)
          (letterCrossRefineDet (letterCrossCropDet idx)
            (letterCrossRectDet idx (letterCrossCropDet idx) st)))).opening)).length
  hGamTop_len_le : ((letterCrossSphereDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.getD (3 * idx.n + 1) []).length ≤
    (lpSphereWords (lcSphRec idx.n
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)))
      (letterCrossOutDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossSphereDet idx (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)
          (letterCrossRefineDet (letterCrossCropDet idx)
            (letterCrossRectDet idx (letterCrossCropDet idx) st)))).opening)).length
  hGap_mono : StrictMono idx.gap
  hRay_lt : ∀ k : Fin idx.n, ∀ v ∈ (idx.P (idx.gap k)).verts, v < idx.S.graph.n

end

section FactsProof

private lemma lcRunOut_d_len_and_gam_len (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet) :
    (letterCrossSphereDet idx cr rc2 rf).D.length = 3 * idx.n + 2 ∧
    (letterCrossSphereDet idx cr rc2 rf).Γ.length = 3 * idx.n + 2 := by
  unfold letterCrossSphereDet; dsimp only; simp

private lemma lcRunOut_rect_lens (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (st : LetterCrossStripOut) (hng : cr.S_g.graph.n ≤ idx.S.graph.n) :
    (letterCrossRectDet idx cr st).selAll.length = 8 * idx.n ∧
    (letterCrossRectDet idx cr st).Zl.length ≤ idx.S.graph.n := by
  unfold letterCrossRectDet; dsimp only
  have h1 : (ascCompactList cr.S_g.graph.n st.M_Z).length ≤ cr.S_g.graph.n :=
    lcRunOut_ascCompact_len_le _ _
  split_ifs <;> exact ⟨by simp, by simp only [List.length_map]; wr_omega⟩

private lemma lcRunOut_crop_mask_lens (idx : Lemma107Idx) :
    (letterCrossCropDet idx).vMask_g.length = idx.S.graph.n ∧
    (letterCrossCropDet idx).eMask_g.length = idx.S.graph.m ∧
    (letterCrossCropDet idx).S_g.graph.n ≤ idx.S.graph.n := by
  unfold letterCrossCropDet; dsimp only
  refine ⟨by simp [innerSideVertMask, markListMask],
    by simp [innerSideEdgeMask, markListMask], ?_⟩
  change (ascCompactList idx.S.graph.n _).length ≤ idx.S.graph.n
  exact lcRunOut_ascCompact_len_le _ _

private lemma list_mem_length_le_flatten {α : Type} {xs : List α} {ls : List (List α)}
    (h : xs ∈ ls) : xs.length ≤ ls.flatten.length := by
  induction ls with
  | nil => simp at h
  | cons a tl ih =>
    simp only [List.mem_cons] at h
    simp only [List.flatten_cons, List.length_append]
    rcases h with rfl | h
    · wr_omega
    · have := ih h; wr_omega

public lemma bandSphere_words_top_facts {G : Graph} {n : ℕ} (sph : BandSphere G n)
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

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet letterCrossOutDet

public section

/-- Extract all pure facts needed by crosscap Stage (f) (`lcRunOut`) from `Lemma107Pre`,
`idx.ℓ = .crosscap`, and `LcRunValidStrip idx st`. -/
theorem lcRunOut_facts (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hℓ : idx.ℓ = .crosscap) (hpre : Lemma107Pre wallBandStepD idx)
    (hval : LcRunValidStrip idx st) :
    LcRunOutFacts idx st := by
  have ⟨_, hn10, hSval, _, _, hs0, hc0, hP, _, _, _, _, hGapMono, _⟩ := hpre
  obtain ⟨hn, hs, hc_room, hK, cc, hValid⟩ := hval
  obtain ⟨d, hA, hWords, _, _, hCoreV, hCoreE, -⟩ :=
    letterCrossDet_childParts idx hℓ hpre cc st hValid
  have hCB := lcRunMain_crop_bounds (fun _ => 0) idx hℓ hpre
  have hGnLe : idx.S.graph.n ≤ idx.cylEnc.length := hCB.2.1
  have hGmLe : idx.S.graph.m ≤ idx.cylEnc.length := hCB.2.2.1
  obtain ⟨sc⟩ := letterCrossStrip_cert idx hn hs hc_room hK cc st hValid
  obtain ⟨rc⟩ := letterCrossRect_cert idx hℓ hpre hn hs hc_room hK cc st hValid sc
  have hRV := rc.hrectVMask_len
  have hRE := rc.hrectEMask_len
  obtain ⟨hVM, hEM, hngLe⟩ := lcRunOut_crop_mask_lens idx
  obtain ⟨hSelL, hZlL⟩ := lcRunOut_rect_lens idx (letterCrossCropDet idx) st hngLe
  obtain ⟨hDL, hGL⟩ := lcRunOut_d_len_and_gam_len idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set out := letterCrossOutDet idx cr rc2 sp
  wr_set sphRec := lcSphRec idx.n sp out.opening
  obtain ⟨hOpLt, hOpLen, hDTopLt, hGamTopLt⟩ :=
    bandSphere_words_top_facts (d.sph ⟨0, Nat.one_pos⟩) sphRec hWords hDL hGL
  have hCoreVL : sp.coreVTop.length = idx.S.graph.n := by
    change (letterCrossStage4 idx st).coreVTop.length = idx.S.graph.n
    rw [← hCoreV]; simp [setMask]
  have hCoreEL : sp.coreETop.length = idx.S.graph.m := by
    change (letterCrossStage4 idx st).coreETop.length = idx.S.graph.m
    rw [← hCoreE]; simp [setMask]
  have hWdecomp := lpSphereWords_length_decomp sphRec
  have hDTopLenLe : (sp.D.getD (3 * idx.n + 1) ⟨[], []⟩).verts.length ≤
      (lpSphereWords sphRec).length := by
    have hmem : (sp.D.getD (3 * idx.n + 1) ⟨[], []⟩).verts ∈ sp.D.map Cycle.verts := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.mem_map_of_mem (List.getElem_mem (by wr_omega))
    have hle := list_mem_length_le_flatten hmem
    change _ ≤ (lpSphereWords sphRec).length
    rw [hWdecomp]
    change (sp.D.getD (3 * idx.n + 1) ⟨[], []⟩).verts.length ≤
      _ + _ + _ + _ + _ + _ + _ + (sp.D.map Cycle.verts).flatten.length + _ + _
    wr_omega
  have hGamTopLenLe : (sp.Γ.getD (3 * idx.n + 1) []).length ≤
      (lpSphereWords sphRec).length := by
    have hmem : sp.Γ.getD (3 * idx.n + 1) [] ∈ sp.Γ := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem (by wr_omega)
    have hle := list_mem_length_le_flatten hmem
    rw [hWdecomp]
    change (sp.Γ.getD (3 * idx.n + 1) []).length ≤
      _ + _ + _ + _ + _ + _ + _ + _ + _ + sp.Γ.flatten.length
    wr_omega
  have hRayLt : ∀ k : Fin idx.n, ∀ v ∈ (idx.P (idx.gap k)).verts, v < idx.S.graph.n := fun k v hv =>
    (hP.1 (idx.gap k)).1.1.2.2.2.1 v hv
  have hGEdges : ∀ e : Fin idx.S.graph.m,
      (idx.S.graph.edge e).1 < idx.S.graph.n ∧ (idx.S.graph.edge e).2 < idx.S.graph.n := fun e =>
    hSval.1 (idx.S.graph.edge e) (List.getElem_mem e.2)
  exact ⟨hn10, hGEdges, hGnLe, hGmLe, hOpLt, hOpLen, hVM, hEM, hRV, hRE, hCoreVL, hCoreEL,
    by rw [hSelL]; wr_omega, hZlL, hDL, hGL, hDTopLt, hGamTopLt, hDTopLenLe, hGamTopLenLe,
    hGapMono, hRayLt⟩

end

end FactsProof

end MinorDecomp
