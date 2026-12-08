/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertCrop
public import MinorDecomp.Nest.BandAlgoLetterHandleStrip
public import MinorDecomp.Nest.Lemma107LetterHandleRun
public import MinorDecomp.Wall.StripCutsAlgoMain
import all MinorDecomp.Nest.CropFamily
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# The two strips of a handle from the output of the strip program

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time*, in the handle case, calls Lemma 10.6 (`lem:strip-cuts`) on the
two cut families and uses the two strips it returns, with the facts `LetterHandleStripPost`. The
program calls the strip program `stripCutsTwo` and reads its output: the deletions `M_Z`, and for
each family the surviving paths `Q_orig`, the boundaries `XQ`, `YQ`, the edge mask `M_E` and the
drawing `R_st`. Here we build the two drawn strips from this output (`drawnIsolatedStrip_of_hit`)
and show that they meet `LetterHandleStripPost` (`letterHandleStripPost_of_hit`).

The choices `sel₁`, `sel₂` of the surviving paths come from `matchSurvivingStripPaths`:
the paths start on the boundary `XQ` in order, and the paths of each family start on its boundary
`X` in order, so the paths are the chosen paths in order.
-/

namespace MinorDecomp

open MinorDecomp.Wall MinorDecomp.Wram

public section

/-- The masks and the drawing of one strip, as the strip program returns them in
`flatBlockHitOut`: `M_V` and `M_E` mark the vertices and the edges of the strip (an edge of `S`
is marked when it misses `Z` and its edge in `S - Z` lies in the strip), `R_st` is an ordinary
drawing of the renumbered strip society, and `R_st` read in `S.graph` is an vortex-free drawing of
the strip on `XQ ++ YQ` whose edges are those marked in `M_E`. -/
structure StripHitFacts (S : Society) (Z : Finset ℕ) (Q : Transaction) (XQ YQ : List ℕ)
    (M_V M_E : List ℕ) (R_st : Rendition) : Prop where
  hM_V_len : M_V.length = S.graph.n
  hM_E_len : M_E.length = S.graph.m
  hM_V : ∀ v < S.graph.n,
    M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts
  hM_E : ∀ e < S.graph.m, M_E.getD e 0 ≠ 0 ↔ ∃ (_ : edgeMissesZ S.graph Z e = true),
    delEdgeNewId S.graph Z e ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).edges
  hR_st : R_st.IsRendition (stripRenumberedSociety S.graph M_V M_E XQ YQ)
  hR_st_ord : R_st.IsOrdinary
  hR_rend : (liftRendition (subOrigV S.graph.n (markPred M_V)) (maskOrigE S.graph M_E)
    R_st).IsRenditionOn S.graph (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts
    {e | e < S.graph.m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ)
  hR_ord : (liftRendition (subOrigV S.graph.n (markPred M_V)) (maskOrigE S.graph M_E)
    R_st).IsOrdinary

/-- The deletion set of the strip program: the vertices of `S` marked in `M_Z`. -/
abbrev stripZ (S : Society) (M_Z : List ℕ) : Finset ℕ :=
  (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0

/-- **The two strips of the strip program meet `LetterHandleStripPost`.** Let `x` be an input of
`stripCutsTwo` on a valid society whose two families are orthogonal planar transactions, whose
paths end on the boundary `Y` and start on the boundary `X` in order. Let its output meet
`StripCutsTwoPost`, with the masks and drawings of `flatBlockHitOut`. Then the drawn strips
with the boundaries, paths, edges, vertices and drawings of the output (`drawnIsolatedStrip_of_hit`,
which uses the trimmed boundaries of the post), with the choices of `matchSurvivingStripPaths`, meet
`LetterHandleStripPost`. -/
theorem letterHandleStripPost_of_hit (x : StripCutsTwoInput) (hS : x.S.IsValid)
    (hOT₁ : IsOrthogonalPlanarTransaction x.T x.hR x.arcChoice (by simp [lemma106L]) x.hN x.P₁ x.X₁
      x.Y₁)
    (hOT₂ : IsOrthogonalPlanarTransaction x.T x.hR x.arcChoice (by simp [lemma106L]) x.hN x.P₂ x.X₂
      x.Y₂)
    (hP₁_last : ∀ i : Fin x.P₁.paths.length, x.P₁.paths[i].last ∈ x.Y₁)
    (hP₁_Xsub : (List.ofFn fun i : Fin x.P₁.paths.length => x.P₁.paths[i].first).Sublist x.X₁)
    (hP₂_last : ∀ i : Fin x.P₂.paths.length, x.P₂.paths[i].last ∈ x.Y₂)
    (hP₂_Xsub : (List.ofFn fun i : Fin x.P₂.paths.length => x.P₂.paths[i].first).Sublist x.X₂)
    {M_Z : List ℕ} {Q₁_orig Q₂_orig : Transaction} {XQ₁ YQ₁ XQ₂ YQ₂ : List ℕ}
    (hpost : StripCutsTwoPost x M_Z Q₁_orig XQ₁ YQ₁ Q₂_orig XQ₂ YQ₂)
    {M_V₁ M_E₁ M_V₂ M_E₂ : List ℕ} {R₁ R₂ : Rendition}
    (hit₁ : StripHitFacts x.S (stripZ x.S M_Z) (canonicalLiftTx x.S.graph (stripZ x.S M_Z) Q₁_orig)
      XQ₁ YQ₁ M_V₁ M_E₁ R₁)
    (hit₂ : StripHitFacts x.S (stripZ x.S M_Z) (canonicalLiftTx x.S.graph (stripZ x.S M_Z) Q₂_orig)
      XQ₂ YQ₂ M_V₂ M_E₂ R₂)
    (hn : 2 ≤ x.nTarget) :
    ∃ (sel₁ : Fin x.nTarget → Fin x.P₁.paths.length) (sel₂ : Fin x.nTarget → Fin x.P₂.paths.length)
      (st₁ st₂ : DrawnIsolatedStrip x.S (stripZ x.S M_Z) x.nTarget hn),
      (∀ i : Fin x.nTarget, st₁.rails i = stripRail x.S.graph (stripZ x.S M_Z)
        (canonicalLiftTx x.S.graph (stripZ x.S M_Z) Q₁_orig) XQ₁ i.1) ∧
      st₁.X' = XQ₁ ∧ st₁.Y' = YQ₁ ∧ st₁.E_st = {e | e < x.S.graph.m ∧ M_E₁.getD e 0 ≠ 0} ∧
      (∀ v, v ∈ st₁.V_st ↔ v < x.S.graph.n ∧ M_V₁.getD v 0 ≠ 0) ∧
      st₁.R_st = liftRendition (subOrigV x.S.graph.n (markPred M_V₁)) (maskOrigE x.S.graph M_E₁)
        R₁ ∧
      (∀ i : Fin x.nTarget, st₂.rails i = stripRail x.S.graph (stripZ x.S M_Z)
        (canonicalLiftTx x.S.graph (stripZ x.S M_Z) Q₂_orig) XQ₂ i.1) ∧
      st₂.X' = XQ₂ ∧ st₂.Y' = YQ₂ ∧ st₂.E_st = {e | e < x.S.graph.m ∧ M_E₂.getD e 0 ≠ 0} ∧
      (∀ v, v ∈ st₂.V_st ↔ v < x.S.graph.n ∧ M_V₂.getD v 0 ≠ 0) ∧
      st₂.R_st = liftRendition (subOrigV x.S.graph.n (markPred M_V₂)) (maskOrigE x.S.graph M_E₂)
        R₂ ∧
      LetterHandleStripPost x.T x.hR x.arcChoice hn x.hN x.P₁ x.P₂ x.X₁ x.Y₁ x.X₂ x.Y₂
        (stripZ x.S M_Z) sel₁ sel₂ st₁ st₂ := by
  obtain ⟨-, -, hZcard, hZmiss, -, -, -, -, -, -, hQ1len, hQ2len, hQ1orig, hQ2orig, hXQ1, hYQ1, hXQ2,
    hYQ2, htrim₁, htrim₂, hPl1, hIso1, hFlat1, hPl2, hIso2, hFlat2, hdisj⟩ := hpost.holds
  have hZ : ∀ z ∈ stripZ x.S M_Z, z < x.S.graph.n ∧ z ∉ x.S.sites := fun z hz =>
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hz).1, (hZmiss z hz).1⟩
  obtain ⟨st₁, hr1, hX1, hY1, hV1, hE1, hR1, hp1, hv1⟩ := drawnIsolatedStrip_of_hit hS _ hZ hn
    hQ1len hPl1 hIso1 hFlat1 htrim₁ hit₁.hM_E hit₁.hR_rend hit₁.hR_ord
  obtain ⟨st₂, hr2, hX2, hY2, hV2, hE2, hR2, hp2, hv2⟩ := drawnIsolatedStrip_of_hit hS _ hZ hn
    hQ2len hPl2 hIso2 hFlat2 htrim₂ hit₂.hM_E hit₂.hR_rend hit₂.hR_ord
  have horig1 : ∀ i : Fin x.nTarget, ∃ p₀ ∈ x.P₁.paths,
      (st₁.rails i).verts = p₀.verts ∨ (st₁.rails i).verts = p₀.verts.reverse := by
    intro i
    have hiQ := lt_of_lt_of_eq i.2 hQ1len.symm
    obtain ⟨p₀, hp₀, hv0⟩ := hQ1orig _ (List.getElem_mem hiQ)
    refine ⟨p₀, hp₀, ?_⟩
    rcases hv1 i with h1 | h1 <;> rcases hv0 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr (h1.trans (congrArg List.reverse h2))
    · exact Or.inl (h1.trans ((congrArg List.reverse h2).trans (List.reverse_reverse _)))
  have horig2 : ∀ i : Fin x.nTarget, ∃ p₀ ∈ x.P₂.paths,
      (st₂.rails i).verts = p₀.verts ∨ (st₂.rails i).verts = p₀.verts.reverse := by
    intro i
    have hiQ := lt_of_lt_of_eq i.2 hQ2len.symm
    obtain ⟨p₀, hp₀, hv0⟩ := hQ2orig _ (List.getElem_mem hiQ)
    refine ⟨p₀, hp₀, ?_⟩
    rcases hv2 i with h1 | h1 <;> rcases hv0 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr (h1.trans (congrArg List.reverse h2))
    · exact Or.inl (h1.trans ((congrArg List.reverse h2).trans (List.reverse_reverse _)))
  obtain ⟨sel₁, hmono1, hends1⟩ := matchSurvivingStripPaths hn
    (isSegmentList_nodup hS.2.1 hOT₁.1.2.2.1) hOT₁.1.2.2.2.2.1
    (fun i => (hOT₁.1.1.1 _ (List.getElem_mem i.2)).1.1) hP₁_last hP₁_Xsub st₁
    (hX1 ▸ hXQ1) horig1
  obtain ⟨sel₂, hmono2, hends2⟩ := matchSurvivingStripPaths hn
    (isSegmentList_nodup hS.2.1 hOT₂.1.2.2.1) hOT₂.1.2.2.2.2.1
    (fun i => (hOT₂.1.1.1 _ (List.getElem_mem i.2)).1.1) hP₂_last hP₂_Xsub st₂
    (hX2 ▸ hXQ2) horig2
  have hV_disj : Disjoint st₁.V_st st₂.V_st := by
    rw [hV1, hV2]; exact hdisj
  have hE_disj : Disjoint st₁.E_st st₂.E_st := by
    rw [Set.disjoint_left]
    intro e he1 he2
    obtain ⟨_, h1, _⟩ := st₁.hE_ends e he1
    obtain ⟨_, h2, _⟩ := st₂.hE_ends e he2
    exact Set.disjoint_left.mp hV_disj h1 h2
  have hVm1 : ∀ v, v ∈ st₁.V_st ↔ v < x.S.graph.n ∧ M_V₁.getD v 0 ≠ 0 := fun v =>
    ⟨fun hv => ⟨(st₁.hV_sub hv).1, (hit₁.hM_V v (st₁.hV_sub hv).1).mpr (by rw [← hV1]; exact hv)⟩,
      fun ⟨hvn, hM⟩ => by rw [hV1]; exact (hit₁.hM_V v hvn).mp hM⟩
  have hVm2 : ∀ v, v ∈ st₂.V_st ↔ v < x.S.graph.n ∧ M_V₂.getD v 0 ≠ 0 := fun v =>
    ⟨fun hv => ⟨(st₂.hV_sub hv).1, (hit₂.hM_V v (st₂.hV_sub hv).1).mpr (by rw [← hV2]; exact hv)⟩,
      fun ⟨hvn, hM⟩ => by rw [hV2]; exact (hit₂.hM_V v hvn).mp hM⟩
  exact ⟨sel₁, sel₂, st₁, st₂, hr1, hX1, hY1, hE1, hVm1, hR1, hr2, hX2, hY2, hE2, hVm2, hR2,
    { card := hZcard
      miss := fun z hz => ⟨(hZ z hz).1, hZmiss z hz⟩
      mono₁ := hmono1
      mono₂ := hmono2
      paths₁ := hp1
      paths₂ := hp2
      orig₁ := hends1
      orig₂ := hends2
      X'₁_sub := hX1 ▸ hXQ1
      Y'₁_sub := hY1 ▸ hYQ1
      X'₂_sub := hX2 ▸ hXQ2
      Y'₂_sub := hY2 ▸ hYQ2
      V_disj := hV_disj
      E_disj := hE_disj }⟩


/-! ## The strips of a handle band -/

/-- The cut transaction of family `φ` of a handle band, at the restriction of a restriction
certificate. -/
abbrev lhCropTx {idx : Lemma107Idx} {H : LetterHandlePre idx} (cc : LetterHandleCropCert H)
    (φ : Fin 2) : Transaction :=
  letterCropTx cc.ring.rc (lhPaths idx φ) (fun j => lhB0 idx cc.ring.rc.Ω_g (lhRadX idx H.hK φ j))
    (fun j => lhB0 idx cc.ring.rc.Ω_g (lhRadY idx H.hK φ j))

/-- The boundary `X` of family `φ` of a handle band in `S_g`. -/
abbrev lhBankX {idx : Lemma107Idx} {H : LetterHandlePre idx} (cc : LetterHandleCropCert H)
    (φ : Fin 2) : List ℕ :=
  (letterPlanarX cc.ring.rc cc.lcr.hmP2 (lhRadX idx H.hK φ)
    (fun j => lhB0 idx cc.ring.rc.Ω_g (lhRadX idx H.hK φ j)) (cc.lcr.hbX0 φ)).map cc.ring.rc.vInv

/-- The boundary `Y` of family `φ` of a handle band in `S_g`. -/
abbrev lhBankY {idx : Lemma107Idx} {H : LetterHandlePre idx} (cc : LetterHandleCropCert H)
    (φ : Fin 2) : List ℕ :=
  (letterPlanarY cc.ring.rc cc.lcr.hmP2 (lhRadX idx H.hK φ) (lhRadY idx H.hK φ)
    (fun j => lhB0 idx cc.ring.rc.Ω_g (lhRadX idx H.hK φ j))
    (fun j => lhB0 idx cc.ring.rc.Ω_g (lhRadY idx H.hK φ j)) (cc.lcr.hbX0 φ)
    (cc.lcr.hbY0 φ)).map cc.ring.rc.vInv

/-- **The input of the strip program for a handle band**: the restricted society `S_g` with its
cylinder, the cycles `C_{c+1}, …, C_{c+L}` of the restricted graph, `8n` paths, and for each family
its cut transaction and its boundaries in `S_g`. The data `OrthTransData` of the two families is
ghost data, chosen from their orthogonality (`hOT` of the math's restriction). The mask `M_CI0` and
the free space `rem` are those of the call. -/
noncomputable def letterHandleStripInput {idx : Lemma107Idx} {H : LetterHandlePre idx}
    (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ) : StripCutsTwoInput where
  S := cc.ring.rc.S_g
  R := cc.ring.rc.R_g
  T := cc.ring.rc.T_g
  hR := cc.ring.rc.hR_g
  arcChoice := cc.ring.rc.arcChoice_g
  p := idx.p
  nTarget := 8 * idx.n
  C := letterBandRings H.hn H.hc_room cc.ring.rc
  hN := letterBandRings_isNest H.hn H.hc_room cc.ring.rc
  P₁ := lhCropTx cc 0
  X₁ := lhBankX cc 0
  Y₁ := lhBankY cc 0
  D₁ := OrthTransData.build cc.ring.rc.T_g cc.ring.rc.hS_g cc.ring.rc.hR_g cc.ring.rc.hCyl_g
    cc.ring.rc.arcChoice_g _ _ (cc.lcr.hOT 0)
  P₂ := lhCropTx cc 1
  X₂ := lhBankX cc 1
  Y₂ := lhBankY cc 1
  D₂ := OrthTransData.build cc.ring.rc.T_g cc.ring.rc.hS_g cc.ring.rc.hR_g cc.ring.rc.hCyl_g
    cc.ring.rc.arcChoice_g _ _ (cc.lcr.hOT 1)
  M_CI0 := M_CI0
  rem := rem

/-- The rendition of strip `φ` of the strip program, read in `S_g`. -/
abbrev lhStripRend (G : Graph) (sp : LetterStripPart) : Rendition :=
  liftRendition (subOrigV G.n (markPred sp.M_V)) (maskOrigE G sp.M_E) sp.R_st

/-- **The output of the strip program for a handle band**, as `stripCutsTwoSpec` and
`flatBlockHitOut` give it: the post of `stripCutsTwo` holds, and each strip has the masks and the
drawing of `flatBlockHitOut`. -/
structure LetterHandleStripHyp (x : StripCutsTwoInput) (st : LetterHandleStripOut) : Prop where
  post : StripCutsTwoPost x st.M_Z st.st₁.Q_orig st.st₁.XQ st.st₁.YQ st.st₂.Q_orig st.st₂.XQ
    st.st₂.YQ
  hit : ∀ φ : Fin 2, StripHitFacts x.S (stripZ x.S st.M_Z)
    (canonicalLiftTx x.S.graph (stripZ x.S st.M_Z) (st.part φ).Q_orig) (st.part φ).XQ
    (st.part φ).YQ (st.part φ).M_V (st.part φ).M_E (st.part φ).R_st

/-- **The run of the handle case read from the programs.** The run `run` has the restriction of the
restriction certificate `cc` and the deletions of the strip output `st`. For each family it has the
paths, boundaries, edges, vertices (those marked in `M_V`) and drawing of `st` (with the drawing of
the renumbered strip society), and path `k` starts where the cut path `run.sel φ k` starts. The
restriction indices, the cut paths and the tables of the computed restriction are those of the run.
-/
structure LetterHandleRunHit {idx : Lemma107Idx} {H : LetterHandlePre idx}
    (cc : LetterHandleCropCert H) (st : LetterHandleStripOut)
    (run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
      (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)) : Prop where
  hrc : run.rc = cc.ring.rc
  hZ : run.Z_g = stripZ run.rc.S_g st.M_Z
  hrails : ∀ φ (k : Fin (8 * idx.n)), (run.st φ).rails k = stripRail run.rc.S_g.graph
    (stripZ run.rc.S_g st.M_Z)
    (canonicalLiftTx run.rc.S_g.graph (stripZ run.rc.S_g st.M_Z) (st.part φ).Q_orig)
    (st.part φ).XQ k.1
  hX' : ∀ φ, (run.st φ).X' = (st.part φ).XQ
  hY' : ∀ φ, (run.st φ).Y' = (st.part φ).YQ
  hE : ∀ φ, (run.st φ).E_st = {e | e < run.rc.S_g.graph.m ∧ (st.part φ).M_E.getD e 0 ≠ 0}
  hV : ∀ φ v, v ∈ (run.st φ).V_st ↔ v < run.rc.S_g.graph.n ∧ (st.part φ).M_V.getD v 0 ≠ 0
  hR : ∀ φ, (run.st φ).R_st = lhStripRend run.rc.S_g.graph (st.part φ)
  hsub : ∀ φ, (st.part φ).R_st.IsRendition (stripRenumberedSociety run.rc.S_g.graph
    (st.part φ).M_V (st.part φ).M_E (st.part φ).XQ (st.part φ).YQ)
  hsub_ord : ∀ φ, (st.part φ).R_st.IsOrdinary
  hsel : ∀ φ (k : Fin (8 * idx.n)),
    ((lhCropTx cc φ).paths.map Path.first).idxOf ((run.st φ).rails k).first = (run.sel φ k).1
  hbX0 : ∀ φ (j : Fin idx.r), (letterHandleCropDet idx).bX0 φ j.1 = run.bX0 φ j
  hbY0 : ∀ φ (j : Fin idx.r), (letterHandleCropDet idx).bY0 φ j.1 = run.bY0 φ j
  hP_crop : ∀ φ, (letterHandleCropDet idx).P_crop φ = lhCropTx cc φ
  hS_g : (letterHandleCropDet idx).ring.S_g = run.rc.S_g
  hkeptV : ∀ u < run.rc.S_g.graph.n,
    (letterHandleCropDet idx).ring.keptV.getD u 0 = run.rc.emb.vEmb u
  hkeptE : ∀ i < run.rc.S_g.graph.m,
    (letterHandleCropDet idx).ring.keptE.getD i 0 = run.rc.emb.eEmb i
  hg : (letterHandleCropDet idx).ring.g = idx.c + Wall.lemma106L idx.p + 1

/-- Path `k` of a strip starts where the cut path `sel k` starts, and the starts of the cut paths
are distinct, so `sel k` is the place of the start of path `k` among them. -/
private theorem lh_idxOf_first {P : Transaction} (hnd : (P.paths.map Path.first).Nodup)
    {Q : Path} (j : Fin P.paths.length) (hQ : Q.first = P.paths[j].first) :
    (P.paths.map Path.first).idxOf Q.first = j.1 := by
  have h := hnd.idxOf_getElem j.1 (by simp)
  rw [List.getElem_map] at h
  rw [hQ]
  exact h

/-- **The run of the handle case with the strips of the strip program**. From
the restriction certificate `cc` and the output `st` of the strip program, the math's run
`LetterHandleRun.ofStrips` has the restriction of `cc`, the deletions of `st`, and for each family
the drawn strip with the paths, boundaries, edges and drawing of `st`
(`letterHandleStripPost_of_hit`). The starts of the cut paths of a family are distinct, since they
lie in order on its boundary `X` (`hP_Xsub`), whose society vertices are distinct. -/
theorem letterHandleRun_of_hit {idx : Lemma107Idx} {H : LetterHandlePre idx}
    (cc : LetterHandleCropCert H) {M_CI0 : List ℕ} {rem : ℕ} {st : LetterHandleStripOut}
    (hst : LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st) :
    ∃ run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
        (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx),
      LetterHandleRunHit cc st run := by
  have hn8 := bandStep_8n_ge2 H.hn
  obtain ⟨sel₁, sel₂, st₁, st₂, hr1, hX1, hY1, hE1, hV1, hR1, hr2, hX2, hY2, hE2, hV2, hR2,
      hpost⟩ :=
    letterHandleStripPost_of_hit (letterHandleStripInput cc M_CI0 rem) cc.ring.rc.hS_g
      (cc.lcr.hOT 0) (cc.lcr.hOT 1) (cc.lcr.hP_last 0) (cc.lcr.hP_Xsub 0) (cc.lcr.hP_last 1)
      (cc.lcr.hP_Xsub 1) hst.post (hst.hit 0) (hst.hit 1) hn8
  have hnd : ∀ φ, ((lhCropTx cc φ).paths.map Path.first).Nodup := fun φ => by
    rw [← List.ofFn_getElem_eq_map]
    exact (cc.lcr.hP_Xsub φ).nodup
      (isSegmentList_nodup cc.ring.rc.hS_g.2.1 (cc.lcr.hOT φ).1.2.2.1)
  have hring := cc.hring
  refine ⟨LetterHandleRun.ofStrips cc.lcr cc.ring.hM_out_node cc.ring.hrings hpost,
    { hrc := rfl, hZ := rfl
      hrails := Fin.forall_fin_two.mpr ⟨hr1, hr2⟩
      hX' := Fin.forall_fin_two.mpr ⟨hX1, hX2⟩
      hY' := Fin.forall_fin_two.mpr ⟨hY1, hY2⟩
      hE := Fin.forall_fin_two.mpr ⟨hE1, hE2⟩
      hV := Fin.forall_fin_two.mpr ⟨hV1, hV2⟩
      hR := Fin.forall_fin_two.mpr ⟨hR1, hR2⟩
      hsub := fun φ => (hst.hit φ).hR_st
      hsub_ord := fun φ => (hst.hit φ).hR_st_ord
      hsel := Fin.forall_fin_two.mpr ⟨fun k => lh_idxOf_first (hnd 0) (sel₁ k) (hpost.orig₁ k).2.1,
        fun k => lh_idxOf_first (hnd 1) (sel₂ k) (hpost.orig₂ k).2.1⟩
      hbX0 := cc.hbX0_eq
      hbY0 := cc.hbY0_eq
      hP_crop := cc.hP_crop_eq
      hS_g := by rw [hring]; exact cc.ring.hS_g_eq
      hkeptV := by rw [hring]; exact cc.ring.hkeptV_getD
      hkeptE := by rw [hring]; exact cc.ring.hkeptE_getD
      hg := by rw [hring]; exact cc.ring.hg_eq }⟩

end

end MinorDecomp
