/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunBase
public import MinorDecomp.Nest.BandAlgoGlueChordTab
public import MinorDecomp.Nest.BandAlgoGlueAlign
public import MinorDecomp.Nest.BandAlgoGlueOuter
public import MinorDecomp.Wall.StripCutsAlgoSingle
import all MinorDecomp.Nest.InnerCrop
import all MinorDecomp.Nest.InnerCropRing
import all MinorDecomp.Nest.BandAlgoLetterKindLemmas
import all MinorDecomp.Nest.Claim10A
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Trace Alignment and `PlanarCropRunFacts` (`BandAlgoPlanarRunCropMath`)

Defines `lpCropTrace_ring_eq` (aligning `layerTraceCycle`'s deterministic table lookups with
`traceCycleDet` and `TracedMap.fullTrace`), the bundled record `PlanarCropRunFacts I` of all pure
mathematical preconditions and postcondition bridges for Stage (a) (`lpCropStage`) and Call 11
(`stripCutsSingleSpec`), and the cycle/outer-side bridge helper `lpCropCycleAndSide_facts`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

/-! ## 1. Small Helper Lemmas -/

private lemma lcNodeMaskDet_len_bits (M : NodeMap) (n : ℕ) :
    (lcNodeMaskDet M n).length = n ∧
    ∀ v < n, (lcNodeMaskDet M n).getD v 0 = 0 ∨ (lcNodeMaskDet M n).getD v 0 = 1 := by
  suffices ∀ (zs : List ℕ) (acc : List ℕ),
      acc.length = n → (∀ v < n, acc.getD v 0 = 0 ∨ acc.getD v 0 = 1) →
      let out := zs.foldl (fun a z =>
        let c := M.labN z
        if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a) acc
      out.length = n ∧ ∀ v < n, out.getD v 0 = 0 ∨ out.getD v 0 = 1 by
    exact this (List.range M.F) (List.replicate n 0) List.length_replicate fun v hv => by
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]; exact Or.inl rfl
  intro zs
  induction zs with
  | nil => intro acc hlen hbits; exact ⟨hlen, hbits⟩
  | cons z rest ih =>
    intro acc hlen hbits
    simp only [List.foldl_cons]
    refine ih _ ?_ ?_
    · split_ifs <;> simp [hlen]
    · intro v hv
      by_cases h0 : M.labN z = 0
      · rw [ite_eq_left h0]; exact hbits v hv
      · rw [ite_eq_right h0]
        by_cases hlt : M.labN z - 1 < acc.length
        · rw [ite_eq_left hlt, List.getD_eq_getElem _ _ (by simp [hlen, hv]), List.getElem_set]
          by_cases heq : M.labN z - 1 = v
          · rw [ite_eq_left heq]; exact Or.inr rfl
          · rw [ite_eq_right heq, ← List.getD_eq_getElem acc 0 (by wr_omega)]; exact hbits v hv
        · rw [ite_eq_right hlt]; exact hbits v hv

private lemma lcEdgeCellTabDet_len (cells : List Cell) (m : ℕ) :
    (lcEdgeCellTabDet cells m).length = m := by
  have h1 : ∀ (es : List ℕ) (k : ℕ) (acc : List ℕ),
      (es.foldl (fun a e => if e < a.length then a.set e k else a) acc).length = acc.length := by
    intro es k
    induction es with
    | nil => intro acc; rfl
    | cons e rest ih => intro acc; simp only [List.foldl_cons, ih]; split_ifs <;> simp
  have h2 : ∀ (ks : List ℕ) (acc : List ℕ),
      (ks.foldl (fun a k => (cells.getD k emptyCell).edges.foldl
        (fun b e => if e < b.length then b.set e k else b) a) acc).length = acc.length := by
    intro ks
    induction ks with
    | nil => intro acc; rfl
    | cons k rest ih => intro acc; simp only [List.foldl_cons, ih, h1]
  unfold lcEdgeCellTabDet
  rw [h2, List.length_replicate]

private lemma keptFlagsBySide_congr {M : Map} {s₁ s₂ : List ℕ}
    (h : ∀ z : Fin M.F, s₁.getD z.1 0 = 1 ↔ s₂.getD z.1 0 = 1) :
    keptFlagsBySide M s₁ = keptFlagsBySide M s₂ := by
  unfold keptFlagsBySide
  refine List.filter_congr fun z _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, h z, h (M.t2 z)]

private lemma oldToNewTable_congr {M : Map} {s₁ s₂ : List ℕ}
    (h : ∀ z : Fin M.F, s₁.getD z.1 0 = 1 ↔ s₂.getD z.1 0 = 1) :
    oldToNewTable M s₁ = oldToNewTable M s₂ := by
  have hkept_pref : ∀ k ≤ M.F, keptFlagsPrefix M s₁ k = keptFlagsPrefix M s₂ k := fun k _ => by
    unfold keptFlagsPrefix
    refine List.filter_congr fun z _ => ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq, h z, h (M.t2 z)]
  suffices ∀ k ≤ M.F, oldToNewPrefix M s₁ k = oldToNewPrefix M s₂ k from this M.F le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < M.F := by wr_omega
    simp only [oldToNewPrefix, ih (by wr_omega), hlt, ↓reduceDIte]
    have hk_eq : ((s₁.getD k 0 == 1) || (s₁.getD (M.t2 ⟨k, hlt⟩).1 0 == 1)) =
        ((s₂.getD k 0 == 1) || (s₂.getD (M.t2 ⟨k, hlt⟩).1 0 == 1)) := by
      rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq, h ⟨k, hlt⟩, h (M.t2 ⟨k, hlt⟩)]
    rw [hk_eq, hkept_pref k (by wr_omega)]

/-! ## 2. Cycle Trace Alignment for `layerTraceCycle` -/

public section

theorem lpCropTrace_ring_eq (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD) (i : Fin I.s) :
    let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
    let isNodeTab := lcNodeMaskDet I.T.map I.S.graph.n
    let edgeCellTab := lcEdgeCellTabDet I.R.cells I.S.graph.m
    let chordTab := lcChordTabDet I.R.cells fun k =>
      cylPs.getD (9 + 3 * I.s + 2 * I.K + k) []
    let chordT (k a b : ℕ) : ℕ :=
      if hk : k < I.R.cells.length then
        if hc : k = I.R.center then 0 else ((I.T.cellData ⟨k, hk⟩ hc).chord a b).1
      else 0
    (I.C i).edges.length = (I.C i).verts.length ∧
    (∀ v ∈ (I.C i).verts, v < isNodeTab.length) ∧
    (∀ e ∈ (I.C i).edges, e < edgeCellTab.length ∧
      10 * edgeCellTab.getD e 0 + 10 ≤ chordTab.length) ∧
    traceCycleDet (I.C i) (fun v => decide (isNodeTab.getD v 0 ≠ 0))
      (fun e => edgeCellTab.getD e 0) (chordLookup10 chordTab) =
      traceCycleDet (I.C i) (lcIsNodeFn I.T.map I.S.graph.n)
        (lcEdgeCellFn I.R.cells I.S.graph.m) chordT ∧
    traceCycleDet (I.C i) (lcIsNodeFn I.T.map I.S.graph.n)
        (lcEdgeCellFn I.R.cells I.S.graph.m) chordT =
      (I.T.fullTrace I.hR (I.hN.grounded i) (I.hN.avoids_center i)).map Fin.val := by
  classical
  have ⟨_, _, _, _, hCyl, _, _, _, _⟩ := hpre
  intro cylPs isNodeTab edgeCellTab chordTab chordT
  have hGnd := I.hN.grounded i
  have hAv := I.hN.avoids_center i
  have hCyc := hGnd.1
  have hEL : (I.C i).edges.length = (I.C i).verts.length := hCyc.2.1
  obtain ⟨hNlen, hNbits⟩ := lcNodeMaskDet_len_bits I.T.map I.S.graph.n
  have hElen : edgeCellTab.length = I.S.graph.m := lcEdgeCellTabDet_len I.R.cells I.S.graph.m
  have hClen : chordTab.length = 10 * I.R.cells.length := by
    simp [chordTab, lcChordTabDet]
  have hvlt : ∀ v ∈ (I.C i).verts, v < isNodeTab.length := fun v hv => by
    rw [hNlen]; exact hCyc.2.2.2.2.1 v hv
  have helt : ∀ e ∈ (I.C i).edges, e < edgeCellTab.length ∧
      10 * edgeCellTab.getD e 0 + 10 ≤ chordTab.length := fun e he => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have he_m : (I.C i).edges[j]'hj < I.S.graph.m := hCyc.edge_lt ⟨j, hj⟩
    have hec : edgeCellTab.getD (I.C i).edges[j] 0 = (Rendition.cellOfEdge I.hR he_m).1 := by
      simpa [lcEdgeCellFn_eq_tabDet, edgeCellTab] using lcEdgeCellFn_rendition I.hR he_m
    rw [hElen, hClen, hec]
    exact ⟨he_m, by have := (Rendition.cellOfEdge I.hR he_m).2; wr_omega⟩
  have hisNode_eq : (fun v => decide (isNodeTab.getD v 0 ≠ 0)) = lcIsNodeFn I.T.map I.S.graph.n := by
    funext v
    rw [lcIsNodeFn_eq_maskDet]
    change decide (isNodeTab.getD v 0 ≠ 0) = (isNodeTab.getD v 0 == 1)
    by_cases hv : v < I.S.graph.n
    · rcases hNbits v hv with h0 | h1
      · rw [show isNodeTab.getD v 0 = 0 from h0]; rfl
      · rw [show isNodeTab.getD v 0 = 1 from h1]; rfl
    · have h0 : isNodeTab.getD v 0 = 0 := List.getD_eq_default _ _ (by dsimp [isNodeTab]; wr_omega)
      rw [h0]; simp
  have hps : ((List.range (I.C i).verts.length).filter fun idx =>
      lcIsNodeFn I.T.map I.S.graph.n ((I.C i).verts.getD idx 0)) =
      (nodePositions I.R (I.C i)).map Fin.val := by
    unfold nodePositions
    have hr : List.range (I.C i).verts.length = (List.finRange (I.C i).verts.length).map Fin.val := by
      apply List.ext_getElem (by simp); intro j _ _; simp
    rw [hr, List.filter_map]
    congr 1
    apply List.filter_congr
    intro j _
    simp only [Function.comp_apply, List.getD_eq_getElem _ _ j.2]
    have hv_lt : (I.C i).verts[j.1]'j.2 < I.S.graph.n := hCyc.2.2.2.2.1 _ (List.getElem_mem j.2)
    rw [Bool.eq_iff_iff, lcIsNodeFn_spec I.T.map I.S.graph.n hv_lt, decide_eq_true_eq,
      I.T.isNode_iff]
  have htr_eq_of : ∀ (ch : ℕ → ℕ → ℕ → ℕ),
      (∀ (c : Fin I.R.cells.length) (hc : c.1 ≠ I.R.center) {a b : ℕ},
        a ∈ I.R.cells[c].ports → b ∈ I.R.cells[c].ports → a ≠ b →
        ch c.1 a b = ((I.T.cellData c hc).chord a b).1) →
      traceCycleDet (I.C i) (lcIsNodeFn I.T.map I.S.graph.n)
        (lcEdgeCellFn I.R.cells I.S.graph.m) ch =
      (I.T.fullTrace I.hR hGnd hAv).map Fin.val := by
    intro ch hch
    unfold traceCycleDet traceCycleNodeIdxs TracedMap.fullTrace
    rw [hps]
    wr_set ps := nodePositions I.R (I.C i)
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < ps.length := by simpa using h1
    have hj1 : (j + 1) % ps.length < ps.length := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
    have hgj : (ps.map Fin.val).getD j 0 = (ps[j]'hj).1 := by
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
    have hgj1 : (ps.map Fin.val).getD ((j + 1) % ps.length) 0 = (ps[(j + 1) % ps.length]'hj1).1 := by
      rw [List.getD_eq_getElem _ _ (by simp [hj1]), List.getElem_map]
    simp only [List.length_map, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hgj, hgj1]
    have ha_lt : (ps[j]'hj).1 < (I.C i).verts.length := (ps[j]'hj).2
    have hb_lt : (ps[(j + 1) % ps.length]'hj1).1 < (I.C i).verts.length := (ps[(j + 1) % ps.length]'hj1).2
    have he_lt : (ps[j]'hj).1 < (I.C i).edges.length := hEL.symm ▸ ha_lt
    rw [List.getD_eq_getElem _ _ he_lt, List.getD_eq_getElem _ _ ha_lt,
      List.getD_eq_getElem _ _ hb_lt]
    have hedge_lt : (I.C i).edges[(ps[j]'hj).1]'he_lt < I.S.graph.m := hCyc.edge_lt ⟨(ps[j]'hj).1, he_lt⟩
    rw [lcEdgeCellFn_rendition I.hR hedge_lt]
    have hci : Rendition.cellOfEdge I.hR hedge_lt = Rendition.cycleCellAt I.hR hCyc (ps[j]'hj).1 :=
      (Rendition.cycleCellAt_eq_of_lt I.hR hCyc ha_lt).symm
    have hne : (Rendition.cycleCellAt I.hR hCyc (ps[j]'hj).1).1 ≠ I.R.center := by
      intro hctr
      have hlt : I.R.center < I.R.cells.length := hctr ▸ (Rendition.cycleCellAt I.hR hCyc (ps[j]'hj).1).2
      have hfin : Rendition.cycleCellAt I.hR hCyc (ps[j]'hj).1 = ⟨I.R.center, hlt⟩ := Fin.ext hctr
      have hm := Rendition.cellOfEdge_mem I.hR hedge_lt
      simp only [hci, hfin] at hm
      exact hAv hlt _ (List.getElem_mem he_lt) hm
    rw [hci]
    have hps2 : 2 ≤ ps.length := by
      have := hGnd.cycleNodes_length_ge_two I.hR
      rwa [← nodePositions_map_verts I.R (I.C i), List.length_map] at this
    have hnb := no_pred_between_consecutive hCyc.1
      (fun k : Fin (I.C i).verts.length => I.R.map.IsNode ((I.C i).verts[k.1]'k.2))
      ps (nodePositions_strictMono I.R (I.C i))
      (fun k hk => (mem_nodePositions_iff I.R (I.C i) k).mpr hk) j hj hps2
    have ha_node : I.R.map.IsNode ((I.C i).verts[(ps[j]'hj).1]'ha_lt) :=
      (mem_nodePositions_iff I.R (I.C i) _).mp (List.getElem_mem hj)
    have hb_node : I.R.map.IsNode ((I.C i).verts[(ps[(j + 1) % ps.length]'hj1).1]'hb_lt) :=
      (mem_nodePositions_iff I.R (I.C i) _).mp (List.getElem_mem hj1)
    have ⟨_, hvne, ha_p, hb_p, _⟩ := segment_cell_ports I.hR hGnd hAv hnb.1 ha_node hb_node
      (fun d hd0 hdlt ht => hnb.2 d hd0 hdlt (Rendition.isTransitionPos_isNode I.hR hCyc ht))
    exact hch _ hne ha_p hb_p hvne
  have htr_chordT : traceCycleDet (I.C i) (lcIsNodeFn I.T.map I.S.graph.n)
      (lcEdgeCellFn I.R.cells I.S.graph.m) chordT =
      (I.T.fullTrace I.hR hGnd hAv).map Fin.val :=
    htr_eq_of chordT fun c hc _ _ _ _ _ => by simp only [chordT, c.2, ↓reduceDIte, hc, Fin.eta]
  have htr_tab : traceCycleDet (I.C i) (lcIsNodeFn I.T.map I.S.graph.n)
      (lcEdgeCellFn I.R.cells I.S.graph.m) (chordLookup10 chordTab) =
      (I.T.fullTrace I.hR hGnd hAv).map Fin.val :=
    htr_eq_of (chordLookup10 chordTab) fun c hc _ _ ha hb hab =>
      lcChordTabDet_cylParts_lookup I.T I.hR I.arcChoice I.hN I.P c hc (hCyl.2 c hc) ha hb hab
  refine ⟨hEL, hvlt, helt, ?_, htr_chordT⟩
  have hedge_eq : (fun e => edgeCellTab.getD e 0) = lcEdgeCellFn I.R.cells I.S.graph.m :=
    (lcEdgeCellFn_eq_tabDet I.R.cells I.S.graph.m).symm
  rw [hisNode_eq, hedge_eq, htr_tab, ← htr_chordT]

/-! ## 3. Bundled Stage (a) Pure Facts (`PlanarCropRunFacts`) -/

/-- All pure mathematical preconditions and postcondition-alignment facts needed by Stage (a)
(`lpCropStage`) and Call 11 (`stripCutsSingleSpec`). -/
structure PlanarCropRunFacts (I : Lemma107PlanarInput) where
  cc : PlanarCropCert I
  hg_lt : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0_lt : I.c + 1 < I.s
  hM_valid : I.T.map.IsValid
  hM_sph : I.T.map.eulerChar = 2
  hrawG_cyc : I.T.map.toMap.IsCycle
    (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg_lt⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg_lt⟩))
  hrawR0_cyc : I.T.map.toMap.IsCycle
    (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0_lt⟩)
      (I.hN.avoids_center ⟨I.c + 1, hr0_lt⟩))
  hrawG_len : (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg_lt⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg_lt⟩)).length ≤ I.T.map.F
  hrawR0_len : (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0_lt⟩)
      (I.hN.avoids_center ⟨I.c + 1, hr0_lt⟩)).length ≤ I.T.map.F
  hΓg_cyc : I.T.map.toMap.IsCycle (lcFlagsFin I.T.map (planarCropDet I).Γ_gFlags)
  hΓg_val : (lcFlagsFin I.T.map (planarCropDet I).Γ_gFlags).map Fin.val = (planarCropDet I).Γ_gFlags
  hΓg_len : (planarCropDet I).Γ_gFlags.length ≤ I.T.map.F
  hΩg_len : (planarCropDet I).Ω_g.length = (planarCropDet I).Γ_gFlags.length
  hbank_ord :
    let cr := planarCropDet I
    let L := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)
    L.idxOf cr.xLast < L.idxOf cr.yFirst ∧
    L.idxOf cr.yFirst < L.idxOf cr.yLast ∧
    L.idxOf cr.yLast < L.length
  hkeptE_ok :
    let cr := planarCropDet I
    ∀ e ∈ ascCompactList I.S.graph.m cr.eMask_g, ∃ h : e < I.S.graph.m,
      (I.S.graph.edge ⟨e, h⟩).1 < I.S.graph.n ∧ (I.S.graph.edge ⟨e, h⟩).2 < I.S.graph.n ∧
      cr.vMask_g.getD (I.S.graph.edge ⟨e, h⟩).1 0 ≠ 0 ∧
      cr.vMask_g.getD (I.S.graph.edge ⟨e, h⟩).2 0 ≠ 0
  hΩg_ok :
    let cr := planarCropDet I
    ∀ v ∈ cr.Ω_g, v < I.S.graph.n ∧ cr.vMask_g.getD v 0 ≠ 0
  hL_len : I.r ≤ I.L.length
  hgpairs_len : I.gpairs.length = I.Gd.length
  hgpairs_lt : ∀ j < I.Gd.length, (I.gpairs.getD j (0, 0)).1 < I.K ∧ (I.gpairs.getD j (0, 0)).2 < I.K
  hL_cropOk : ∀ (vInv eInv : List ℕ), vInv.length = I.S.graph.n → eInv.length = I.S.graph.m →
    ∀ j < I.r, CropPathOk ((planarCropDet I).bX0.getD j 0) ((planarCropDet I).bY0.getD j 0)
      vInv eInv (I.L.getD j ⟨[], []⟩)
  hGd_cropOk : ∀ (vInv eInv : List ℕ), vInv.length = I.S.graph.n → eInv.length = I.S.graph.m →
    ∀ j < I.Gd.length,
      let pr := I.gpairs.getD j (0, 0)
      CropPathOk ((planarCropDet I).bRay.getD pr.1 0) ((planarCropDet I).bRay.getD pr.2 0)
        vInv eInv (I.Gd.getD j ⟨[], []⟩)
  hP_crop_eq : ∀ (vInv eInv : List ℕ),
    vInv.length = I.S.graph.n → eInv.length = I.S.graph.m →
    (∀ v < I.S.graph.n, (planarCropDet I).vMask_g.getD v 0 ≠ 0 →
      vInv.getD v 0 = (ascCompactList I.S.graph.n (planarCropDet I).vMask_g).idxOf v) →
    (∀ e < I.S.graph.m, (planarCropDet I).eMask_g.getD e 0 ≠ 0 →
      eInv.getD e 0 = (ascCompactList I.S.graph.m (planarCropDet I).eMask_g).idxOf e) →
    lcCropTxDet I.L 0 I.r (planarCropDet I).bX0 (planarCropDet I).bY0 vInv eInv =
      (planarCropDet I).P_crop
  hGd_crop_eq : ∀ (vInv eInv : List ℕ),
    vInv.length = I.S.graph.n → eInv.length = I.S.graph.m →
    (∀ v < I.S.graph.n, (planarCropDet I).vMask_g.getD v 0 ≠ 0 →
      vInv.getD v 0 = (ascCompactList I.S.graph.n (planarCropDet I).vMask_g).idxOf v) →
    (∀ e < I.S.graph.m, (planarCropDet I).eMask_g.getD e 0 ≠ 0 →
      eInv.getD e 0 = (ascCompactList I.S.graph.m (planarCropDet I).eMask_g).idxOf e) →
    let bGdA := (List.range I.Gd.length).map fun j => (planarCropDet I).bRay.getD (I.gpairs.getD j (0, 0)).1 0
    let bGdB := (List.range I.Gd.length).map fun j => (planarCropDet I).bRay.getD (I.gpairs.getD j (0, 0)).2 0
    lcCropTxDet I.Gd 0 I.Gd.length bGdA bGdB vInv eInv = (planarCropDet I).Gd_crop
  hP_crop_enc_le : (planarCropDet I).P_crop.encode.length ≤ (Transaction.mk I.L).encode.length
  hGd_crop_enc_le : (planarCropDet I).Gd_crop.encode.length ≤ (Transaction.mk I.Gd).encode.length
  hsideOut_bridge : ∀ (side : List ℕ),
    let cr := planarCropDet I
    let Γg := lcFlagsFin I.T.map cr.Γ_gFlags
    let shrunk := List.ofFn fun i : Fin I.R.cells.length => (I.T.shrunkFace I.arcChoice i).1
    side.length = I.T.map.F →
    (∀ z : Fin I.T.map.F, side.getD z.1 0 = 1 ↔ I.T.map.toMap.SameFaceSide Γg I.T.outerFlag z) →
    keptFlagsBySide I.T.map.toMap side = keptFlagsBySide I.T.map.toMap cr.sideOut_g ∧
    oldToNewTable I.T.map.toMap side = oldToNewTable I.T.map.toMap cr.sideOut_g ∧
    concretePeelMap I.T.map (I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag)
      (keptFlagsBySide I.T.map.toMap side) = cr.M_out ∧
    cropOuterCellsDet I.R.cells shrunk I.T.map.toMap side = cr.outerCells ∧
    (oldToNewTable I.T.map.toMap side).getD I.T.outerFlag.1 0 = cr.outer_out ∧
    (oldToNewTable I.T.map.toMap side).getD
      (I.T.map.t2 ((I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag).getD 0 I.T.outerFlag)).1 0 =
      cr.hole_out
  hMout_labN :
    let cr := planarCropDet I
    (keptFlagsBySide I.T.map.toMap cr.sideOut_g).map (fun z => I.T.map.labN z.1) =
      tab cr.M_out.F cr.M_out.labN
  hr0Verts_eq : ∀ (vInv : List ℕ) (rem : ℕ),
    vInv.length = I.S.graph.n →
    (∀ v < I.S.graph.n, (planarCropDet I).vMask_g.getD v 0 ≠ 0 →
      vInv.getD v 0 = (ascCompactList I.S.graph.n (planarCropDet I).vMask_g).idxOf v) →
    (I.C ⟨I.c + 1, hr0_lt⟩).verts.map (fun v => vInv.getD v 0) =
      ((planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem).C
        ⟨0, by simp [Wall.lemma106L]⟩).verts
  hstrip_pre : ∀ rem : ℕ,
    StripCutsSinglePre (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem)

/-! ## 4. Cycle and Outer-Side Bridge Lemma -/

theorem lpCropCycleAndSide_facts (I : Lemma107PlanarInput)
    (hg_lt : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0_lt : I.c + 1 < I.s) :
    let g_fin : Fin I.s := ⟨I.c + Wall.lemma106L I.p + 1, hg_lt⟩
    let r0_fin : Fin I.s := ⟨I.c + 1, hr0_lt⟩
    let F_g := I.T.fullTrace I.hR (I.hN.grounded g_fin) (I.hN.avoids_center g_fin)
    let F_r0 := I.T.fullTrace I.hR (I.hN.grounded r0_fin) (I.hN.avoids_center r0_fin)
    let cr := planarCropDet I
    I.T.map.toMap.IsCycle F_g ∧
    I.T.map.toMap.IsCycle F_r0 ∧
    F_g.length ≤ I.T.map.F ∧
    F_r0.length ≤ I.T.map.F ∧
    I.T.map.toMap.IsCycle (lcFlagsFin I.T.map cr.Γ_gFlags) ∧
    (lcFlagsFin I.T.map cr.Γ_gFlags).map Fin.val = cr.Γ_gFlags ∧
    cr.Γ_gFlags.length ≤ I.T.map.F ∧
    cr.Ω_g.length = cr.Γ_gFlags.length ∧
    (∀ (side : List ℕ),
      let Γg := lcFlagsFin I.T.map cr.Γ_gFlags
      let shrunk := List.ofFn fun i : Fin I.R.cells.length => (I.T.shrunkFace I.arcChoice i).1
      side.length = I.T.map.F →
      (∀ z : Fin I.T.map.F, side.getD z.1 0 = 1 ↔ I.T.map.toMap.SameFaceSide Γg I.T.outerFlag z) →
      keptFlagsBySide I.T.map.toMap side = keptFlagsBySide I.T.map.toMap cr.sideOut_g ∧
      oldToNewTable I.T.map.toMap side = oldToNewTable I.T.map.toMap cr.sideOut_g ∧
      concretePeelMap I.T.map (I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag)
        (keptFlagsBySide I.T.map.toMap side) = cr.M_out ∧
      cropOuterCellsDet I.R.cells shrunk I.T.map.toMap side = cr.outerCells ∧
      (oldToNewTable I.T.map.toMap side).getD I.T.outerFlag.1 0 = cr.outer_out ∧
      (oldToNewTable I.T.map.toMap side).getD
        (I.T.map.t2 ((I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag).getD 0 I.T.outerFlag)).1 0 =
        cr.hole_out) ∧
    (keptFlagsBySide I.T.map.toMap cr.sideOut_g).map (fun z => I.T.map.labN z.1) =
      tab cr.M_out.F cr.M_out.labN := by
  classical
  intro g_fin r0_fin F_g F_r0 cr
  have hFg_cyc : I.T.map.toMap.IsCycle F_g :=
    I.T.fullTrace_isCycle I.hR (I.hN.grounded g_fin) (I.hN.avoids_center g_fin)
  have hFr0_cyc : I.T.map.toMap.IsCycle F_r0 :=
    I.T.fullTrace_isCycle I.hR (I.hN.grounded r0_fin) (I.hN.avoids_center r0_fin)
  have hcyc_nodup : ∀ {L : List (Fin I.T.map.F)}, I.T.map.toMap.IsCycle L → L.Nodup := fun {L} hL =>
    List.nodup_iff_injective_getElem.mpr fun i j heq => by
      by_contra hne
      have heq' : L[i] = L[j] := heq
      exact hL.2.1 i j hne (by rw [heq']; exact I.T.map.toMap.sameVertex_refl _)
  have hFg_len : F_g.length ≤ I.T.map.F := by simpa using (hcyc_nodup hFg_cyc).length_le_card
  have hFr0_len : F_r0.length ≤ I.T.map.F := by simpa using (hcyc_nodup hFr0_cyc).length_le_card
  have hrawFin_eq : lcFlagsFin I.T.map (traceCycleDet (lpRing I (I.c + Wall.lemma106L I.p + 1))
      (lcIsNodeFn I.T.map I.S.graph.n) (lcEdgeCellFn I.R.cells I.S.graph.m)
      (fun k a b => if hk : k < I.R.cells.length then
        if hc : k = I.R.center then 0 else ((I.T.cellData ⟨k, hk⟩ hc).chord a b).1 else 0)) = F_g := by
    rw [lpRing, dite_eq_left hg_lt]
    exact traceCycleDet_eq_fullTrace I.T I.hR (I.hN.grounded g_fin) (I.hN.avoids_center g_fin)
  have hΓg_is_align : ∃ (Γd : List (Fin I.T.map.F)),
      (Γd = F_g ∨ Γd = I.T.map.toMap.reverseCycle F_g) ∧
      let Γf := alignCycleBySideDet I.T.map.toMap Γd cr.sideIn_g
      cr.Γ_gFlags = Γf.map Fin.val ∧ cr.Ω_g = Γf.map (fun z => I.T.map.labN z.1 - 1) := by
    dsimp only [cr, planarCropDet]
    rw [hrawFin_eq]
    split_ifs with htest
    · exact ⟨F_g, Or.inl rfl, rfl, rfl⟩
    · exact ⟨I.T.map.toMap.reverseCycle F_g, Or.inr rfl, rfl, rfl⟩
  obtain ⟨Γd, hΓd_or, hΓg_map, hΩg_map⟩ := hΓg_is_align
  let Γf := alignCycleBySideDet I.T.map.toMap Γd cr.sideIn_g
  have hΓf_eq : lcFlagsFin I.T.map cr.Γ_gFlags = Γf := by
    rw [hΓg_map]; exact lcFlagsFin_map_val I.T.map Γf
  have hΓd_cyc : I.T.map.toMap.IsCycle Γd := by
    rcases hΓd_or with rfl | rfl
    · exact hFg_cyc
    · exact Map.reverseCycle_isCycle I.T.valid.1 hFg_cyc
  have hsideIn_eq : cr.sideIn_g = lcSideMaskDet I.T.map.toMap F_g I.T.centerFlag := by
    dsimp only [cr, planarCropDet]; rw [hrawFin_eq]
  have hsideOut_eq : cr.sideOut_g = lcSideMaskDet I.T.map.toMap F_g I.T.outerFlag := by
    dsimp only [cr, planarCropDet]; rw [hrawFin_eq]
  have hsideIn_iff : ∀ z : Fin I.T.map.F,
      cr.sideIn_g.getD z.1 0 = 1 ↔ I.T.map.toMap.SameFaceSide Γd I.T.centerFlag z := fun z => by
    rw [hsideIn_eq, lcSideMaskDet_getD_eq_one]
    rcases hΓd_or with rfl | rfl
    · rfl
    · exact (Map.reverseCycle_sameFaceSide_iff I.T.map.toMap F_g I.T.centerFlag z).symm
  have hΓf_alignToSide : Γf = I.T.map.toMap.alignCycleToSide Γd I.T.centerFlag := by
    dsimp only [Γf]; unfold alignCycleBySideDet Map.alignCycleToSide
    apply List.map_congr_left; intro c _
    by_cases h : I.T.map.toMap.SameFaceSide Γd I.T.centerFlag c
    · rw [ite_eq_left ((hsideIn_iff c).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((hsideIn_iff c).mp h')), ite_eq_right h]
  have hΓf_cyc : I.T.map.toMap.IsCycle Γf := by
    rw [hΓf_alignToSide]
    exact Map.alignCycleToSide_isCycle I.T.valid.1 hΓd_cyc I.T.centerFlag
  have hΓg_len : cr.Γ_gFlags.length ≤ I.T.map.F := by
    rw [hΓg_map, List.length_map]
    simpa using (hcyc_nodup hΓf_cyc).length_le_card
  have hΩg_len : cr.Ω_g.length = cr.Γ_gFlags.length := by
    rw [hΩg_map, hΓg_map, List.length_map, List.length_map]
  have hsideOut_iff : ∀ z : Fin I.T.map.F,
      cr.sideOut_g.getD z.1 0 = 1 ↔ I.T.map.toMap.SameFaceSide Γf I.T.outerFlag z := fun z => by
    rw [hsideOut_eq, lcSideMaskDet_getD_eq_one, hΓf_alignToSide,
      Map.alignCycleToSide_sameFaceSide_iff]
    rcases hΓd_or with rfl | rfl
    · rfl
    · exact (Map.reverseCycle_sameFaceSide_iff I.T.map.toMap F_g I.T.outerFlag z).symm
  have hsideOut_bridge : ∀ (side : List ℕ),
      let Γg := lcFlagsFin I.T.map cr.Γ_gFlags
      let shrunk := List.ofFn fun i : Fin I.R.cells.length => (I.T.shrunkFace I.arcChoice i).1
      side.length = I.T.map.F →
      (∀ z : Fin I.T.map.F, side.getD z.1 0 = 1 ↔ I.T.map.toMap.SameFaceSide Γg I.T.outerFlag z) →
      keptFlagsBySide I.T.map.toMap side = keptFlagsBySide I.T.map.toMap cr.sideOut_g ∧
      oldToNewTable I.T.map.toMap side = oldToNewTable I.T.map.toMap cr.sideOut_g ∧
      concretePeelMap I.T.map (I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag)
        (keptFlagsBySide I.T.map.toMap side) = cr.M_out ∧
      cropOuterCellsDet I.R.cells shrunk I.T.map.toMap side = cr.outerCells ∧
      (oldToNewTable I.T.map.toMap side).getD I.T.outerFlag.1 0 = cr.outer_out ∧
      (oldToNewTable I.T.map.toMap side).getD
        (I.T.map.t2 ((I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag).getD 0 I.T.outerFlag)).1 0 =
        cr.hole_out := by
    intro side Γg shrunk _ hs_iff
    have hΓg_eq : Γg = Γf := hΓf_eq
    have hiff : ∀ z : Fin I.T.map.F, side.getD z.1 0 = 1 ↔ cr.sideOut_g.getD z.1 0 = 1 := fun z =>
      (hs_iff z).trans (by rw [hΓg_eq]; exact (hsideOut_iff z).symm)
    have hkept : keptFlagsBySide I.T.map.toMap side = keptFlagsBySide I.T.map.toMap cr.sideOut_g :=
      keptFlagsBySide_congr hiff
    have hotn : oldToNewTable I.T.map.toMap side = oldToNewTable I.T.map.toMap cr.sideOut_g :=
      oldToNewTable_congr hiff
    have halign : I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag =
        alignCycleBySide I.T.map.toMap Γf cr.sideOut_g := by
      rw [hΓg_eq]; unfold Map.alignCycleToSide alignCycleBySide
      apply List.map_congr_left; intro c _
      by_cases h : I.T.map.toMap.SameFaceSide Γf I.T.outerFlag c
      · rw [ite_eq_left h, ite_eq_left (beq_iff_eq.mpr ((hsideOut_iff c).mpr h))]
      · rw [ite_eq_right h, ite_eq_right fun hb => h ((hsideOut_iff c).mp (beq_iff_eq.mp hb))]
    have hMout_def : cr.M_out = cropOuterMapDet I.T.map Γf cr.sideOut_g := by
      have h1 : lcFlagsFin I.T.map cr.Γ_gFlags = Γf := hΓf_eq
      dsimp only [cr, planarCropDet] at h1 ⊢
      rw [lcFlagsFin_map_val] at h1
      rw [h1]
    have hMout : concretePeelMap I.T.map (I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag)
        (keptFlagsBySide I.T.map.toMap side) = cr.M_out := by
      rw [hkept, halign, hMout_def]; rfl
    have hcells : cropOuterCellsDet I.R.cells shrunk I.T.map.toMap side = cr.outerCells := by
      change cropOuterCellsDet I.R.cells shrunk I.T.map.toMap side =
        cropOuterCellsDet I.R.cells shrunk I.T.map.toMap cr.sideOut_g
      unfold cropOuterCellsDet
      rw [hkept]
      apply List.filterMap_congr
      intro k _
      have hsf_lt : shrunk.getD k 0 < I.T.map.F := by
        by_cases hk : k < I.R.cells.length
        · rw [List.getD_eq_getElem _ _ (by simp [shrunk, hk])]; simp [shrunk]
        · rw [List.getD_eq_default _ _ (by simp [shrunk]; wr_omega)]
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) I.T.outerFlag.2
      have hb : (side.getD (shrunk.getD k 0) 0 == 1) = (cr.sideOut_g.getD (shrunk.getD k 0) 0 == 1) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact hiff ⟨shrunk.getD k 0, hsf_lt⟩
      dsimp only; rw [hb]
    have hotn_idx : ∀ z : Fin I.T.map.F,
        z ∈ keptFlagsBySide I.T.map.toMap cr.sideOut_g →
        (oldToNewTable I.T.map.toMap cr.sideOut_g).getD z.1 0 =
          (keptFlagsBySide I.T.map.toMap cr.sideOut_g).idxOf z :=
      oldToNewTable_getD_eq I.T.map.toMap cr.sideOut_g
    have houter_mem : I.T.outerFlag ∈ keptFlagsBySide I.T.map.toMap cr.sideOut_g := by
      unfold keptFlagsBySide
      rw [List.mem_filter]
      refine ⟨List.mem_finRange _, ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq]
      left; exact (hsideOut_iff I.T.outerFlag).mpr (Relation.EqvGen.refl _)
    have houter_out : (oldToNewTable I.T.map.toMap side).getD I.T.outerFlag.1 0 = cr.outer_out := by
      rw [hotn, hotn_idx I.T.outerFlag houter_mem]; rfl
    have hhole_out : (oldToNewTable I.T.map.toMap side).getD
        (I.T.map.t2 ((I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag).getD 0 I.T.outerFlag)).1 0 =
        cr.hole_out := by
      rw [hotn, halign]
      let f0 := (alignCycleBySide I.T.map.toMap Γf cr.sideOut_g).getD 0 I.T.outerFlag
      have hf0_in : cr.sideOut_g.getD f0.1 0 = 1 := by
        by_cases hne : (alignCycleBySide I.T.map.toMap Γf cr.sideOut_g).length = 0
        · have h0 : f0 = I.T.outerFlag := List.getD_eq_default _ _ (by wr_omega)
          rw [h0]; exact (hsideOut_iff I.T.outerFlag).mpr (Relation.EqvGen.refl _)
        · have hpos : 0 < (alignCycleBySide I.T.map.toMap Γf cr.sideOut_g).length := Nat.pos_of_ne_zero hne
          have hmem : f0 ∈ alignCycleBySide I.T.map.toMap Γf cr.sideOut_g := by
            dsimp only [f0]; rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
          rw [← halign, hΓg_eq] at hmem
          obtain ⟨c, hc, hf0_eq⟩ := List.mem_map.mp hmem
          have hs' : I.T.map.toMap.SameFaceSide Γf I.T.outerFlag
              (if I.T.map.toMap.SameFaceSide Γf I.T.outerFlag c then c else I.T.map.t2 c) := by
            by_cases hcs : I.T.map.toMap.SameFaceSide Γf I.T.outerFlag c
            · rw [ite_eq_left hcs]; exact hcs
            · rw [ite_eq_right hcs]
              obtain ⟨_, _, hcov⟩ := I.T.map.toMap.cycle_two_sides I.T.valid.1 I.T.sphere hΓf_cyc
              rcases hcov c hc I.T.outerFlag with h1 | h2
              · exact absurd h1 hcs
              · exact h2
          rw [← hf0_eq]; exact (hsideOut_iff _).mpr hs'
      have ht2_mem : I.T.map.t2 f0 ∈ keptFlagsBySide I.T.map.toMap cr.sideOut_g := by
        unfold keptFlagsBySide
        rw [List.mem_filter]
        refine ⟨List.mem_finRange _, ?_⟩
        simp only [Bool.or_eq_true, beq_iff_eq, I.T.valid.1.t2_t2]
        right; exact hf0_in
      rw [hotn_idx _ ht2_mem]
      have hΓ_match : alignCycleBySide I.T.map.toMap Γf cr.sideOut_g =
          alignCycleBySide I.T.map.toMap (lcFlagsFin I.T.map cr.Γ_gFlags) cr.sideOut_g := by
        rw [hΓf_eq]
      dsimp only [f0]; rw [hΓ_match]
      have h2 : lcFlagsFin I.T.map cr.Γ_gFlags = Γf := hΓf_eq
      dsimp only [cr, planarCropDet] at h2 ⊢
      rw [lcFlagsFin_map_val] at h2
      rw [h2, lcFlagsFin_map_val]
    exact ⟨hkept, hotn, hMout, hcells, houter_out, hhole_out⟩
  have hMout_labN :
      (keptFlagsBySide I.T.map.toMap cr.sideOut_g).map (fun z => I.T.map.labN z.1) =
        tab cr.M_out.F cr.M_out.labN := by
    have hsideOut_len : cr.sideOut_g.length = I.T.map.F := by
      rw [hsideOut_eq]; simp [lcSideMaskDet]
    have hMout_eq : concretePeelMap I.T.map
        (I.T.map.toMap.alignCycleToSide (lcFlagsFin I.T.map cr.Γ_gFlags) I.T.outerFlag)
        (keptFlagsBySide I.T.map.toMap cr.sideOut_g) = cr.M_out :=
      (hsideOut_bridge cr.sideOut_g hsideOut_len fun z => by
        rw [hΓf_eq]; exact hsideOut_iff z).2.2.1
    rw [← hMout_eq]
    apply List.ext_getElem (by simp [concretePeelMap, tab])
    intro j h1' h2'
    have hj : j < (keptFlagsBySide I.T.map.toMap cr.sideOut_g).length := by simpa using h1'
    simp only [List.getElem_map, tab, List.getElem_range]
    simp only [NodeMap.labN, concretePeelMap, hj, ↓reduceDIte, Fin.getElem_fin]
    have hlt := ((keptFlagsBySide I.T.map.toMap cr.sideOut_g)[j]'hj).2
    simp only [hlt, ↓reduceDIte]
  exact ⟨hFg_cyc, hFr0_cyc, hFg_len, hFr0_len,
    by rw [hΓf_eq]; exact hΓf_cyc,
    by rw [hΓf_eq]; exact hΓg_map.symm,
    hΓg_len, hΩg_len, hsideOut_bridge, hMout_labN⟩

end

end MinorDecomp
