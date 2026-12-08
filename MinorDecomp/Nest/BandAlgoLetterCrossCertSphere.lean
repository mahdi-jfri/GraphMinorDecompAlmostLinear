/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereMap
public import MinorDecomp.Nest.BandAlgoLetterHostCertCrossCells
import all MinorDecomp.Nest.BandAlgoLetterSphereCert
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereUnpack
import MinorDecomp.Nest.Lemma107LetterCrossSphere
import MinorDecomp.Nest.Lemma107LetterCrossEnc
import MinorDecomp.Nest.Lemma107LetterCrossRail
import MinorDecomp.Nest.LetterCrossInputGraph
import MinorDecomp.Nest.BandAlgoLayersMaskMath
import all MinorDecomp.Nest.InnerCrop
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 4c-2 and Stage 5 Certification for Crosscap Lemma 10.7 (`BandAlgoLetterCrossCertSphere`)

Certifies the traced child sphere, closed-inside/vortex masks, and 1-hole host rendition of
`letterCrossSphereDet` and `letterCrossHostDet`:

1. From `LetterCrossSphereMapData` (`X : ch.PieceRing`, `e : sp.A_sph ≃ X.toChordRing.toRing.fin.A`),
   calls `letterCrossSphere`, transports along `e.symm`, and replaces the traces with the program's
   `traceCycleDet` traces via `BandSphere.withDetTraces`.
2. Certifies `sp.Γ`, `sp.insideV`, `sp.insideE`, `sp.coreVTop`, and `sp.coreETop` via
   `BandAlgoLayersMaskMath` (`bandInsideVertMaskDet_spec`, `bandInsideEdgeMaskDet_spec`,
   `bandCoreVertMaskDet_spec`, `bandCoreEdgeMaskDet_spec`).
3. Builds `I : LetterCrossHostInput` on `sph.transportIso e` (using `letterCrossEnclose_of_rail
   letterCrossRail` and `CrossInput`), constructs `hm : LetterCrossHostMatch I cr rc2 rf sp`, and
   invokes `CrossHostCert.letterCrossHostDet_isHost I hm` to obtain `H : LetterHost` matching
   `(letterCrossHostDet cr rc2 rf sp).H` with `H.hole.1 = 0`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
  MinorDecomp.CrossHostCert MinorDecomp.CrossInput

/-! ## 1. Helper Lemmas (Private) -/

private theorem iso_symm_apply {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (z : Fin M₁.F) :
    φ.symm.e (φ.e z) = z :=
  φ.toMapIso.equiv.symm_apply_apply z

private theorem cellRefinement_symm_cancel {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) {c : Cell}
    (r : CellRefinement M₂ c) :
    φ.cellRefinement (φ.symm.cellRefinement r) = r := by
  cases r
  unfold NodeMapIso.cellRefinement
  have hinv : ∀ z : Fin M₂.F, φ.e (φ.symm.e z) = z := fun z =>
    φ.toMapIso.equiv.apply_symm_apply z
  simp only [hinv]

private theorem ofEq_trans_e_val {M₁ M₂ M₃ : NodeMap} (hM : M₁ = M₂) (φ : NodeMapIso M₂ M₃)
    (z : Fin M₁.F) (w : Fin M₂.F) (hw : HEq z w) :
    (((NodeMapIso.ofEq hM).trans φ).e z).1 = (φ.e w).1 := by
  subst hM; rw [eq_of_heq hw]; rfl

private theorem ofEq_symm_trans_e {M₁ M₂ M₃ : NodeMap} (hM : M₁ = M₂) (φ : NodeMapIso M₁ M₃)
    (z : Fin M₂.F) :
    ((NodeMapIso.ofEq hM.symm).trans φ).e z = φ.e (hM ▸ z) := by
  subst hM; rfl

private theorem ofEq_symm_trans_cellRefs {M₁ M₂ M₃ : NodeMap} (hM : M₁ = M₂)
    (φ : NodeMapIso M₁ M₃) {cs : List Cell}
    (refs : (k : Fin cs.length) → CellRefinement M₂ cs[k]) :
    HEq (fun k : Fin cs.length => ((NodeMapIso.ofEq hM.symm).trans φ).cellRefinement (refs k))
      (fun k : Fin cs.length => φ.cellRefinement (hM ▸ refs k)) := by
  subst hM; exact HEq.rfl

private theorem ofEq_trans_cellRef {M₁ M₂ M₃ : NodeMap} (hM : M₁ = M₂) (cs₁ cs₂ : List Cell)
    (hcs : cs₁ = cs₂) (refs₁ : (k : Fin cs₁.length) → CellRefinement M₁ cs₁[k])
    (refs₂ : (k : Fin cs₂.length) → CellRefinement M₂ cs₂[k])
    (hrefs : HEq refs₁ refs₂) (φ : NodeMapIso M₂ M₃) (k : Fin cs₁.length) :
    let k' : Fin cs₂.length := ⟨k.1, hcs ▸ k.2⟩
    (((NodeMapIso.ofEq hM).trans φ).cellRefinement (refs₁ k)).faceA = φ.e (refs₂ k').faceA ∧
    (((NodeMapIso.ofEq hM).trans φ).cellRefinement (refs₁ k)).faceB = φ.e (refs₂ k').faceB ∧
    ∀ a b, (((NodeMapIso.ofEq hM).trans φ).cellRefinement (refs₁ k)).chord a b =
      φ.e ((refs₂ k').chord a b) := by
  subst hM hcs
  cases eq_of_heq hrefs
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem cellRef_transport_roundtrip {M₁ M₂ M₃ : NodeMap} (hM : M₁ = M₂)
    {cs₁ cs₂ : List Cell} (hcs : cs₁ = cs₂)
    {refs₁ : (k : Fin cs₁.length) → CellRefinement M₁ cs₁[k]}
    {refs₂ : (k : Fin cs₂.length) → CellRefinement M₂ cs₂[k]}
    (hrefs : HEq refs₁ refs₂) (φ : NodeMapIso M₃ M₂) :
    HEq (fun k : Fin cs₁.length =>
      φ.cellRefinement (((NodeMapIso.ofEq hM).trans φ.symm).cellRefinement (refs₁ k))) refs₂ := by
  subst hM hcs
  cases eq_of_heq hrefs
  apply heq_of_eq
  funext k
  exact cellRefinement_symm_cancel φ (refs₁ k)

private theorem getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(h ▸ hi) := by
  subst h; rfl

private theorem list_eq_of_getD {α : Type*} [Inhabited α] (l : List α) {n : ℕ}
    (hlen : l.length = n) (f : Fin n → α) (h : ∀ k : Fin n, l.getD k.1 default = f k) :
    l = (List.finRange n).map f := by
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  have hi : i < n := by wr_omega
  have hg := h ⟨i, hi⟩
  rw [List.getD_eq_getElem _ _ hi1] at hg
  simp only [List.getElem_map, List.getElem_finRange]
  exact hg

private theorem sideMask_eq_onChosenSide {M₁ M₂ : NodeMap} (hM : M₁ = M₂)
    (Γ : List (Fin M₂.F)) (fOpen : ℕ) (hf : fOpen < M₁.F) (fO : Fin M₂.F) (hfO : fOpen = fO.1)
    (z : Fin M₂.F) :
    (lcSideMaskDet M₁.toMap (lcFlagsFin M₁ (Γ.map Fin.val)) ⟨fOpen, hf⟩).getD z.1 0 = 1 ↔
      onChosenSide M₂.toMap Γ fO z := by
  subst hM
  rw [lcFlagsFin_map_val M₁ Γ, lcSideMaskDet_getD_eq_one,
    show (⟨fOpen, hf⟩ : Fin M₁.F) = fO from Fin.ext hfO]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

private theorem onCycleMask_eq_onCycle {M₁ M₂ : NodeMap} (hM : M₁ = M₂)
    (Γ : List (Fin M₂.F)) (z : Fin M₂.F) :
    (lcOnCycleMaskDet M₁.toMap (lcFlagsFin M₁ (Γ.map Fin.val))).getD z.1 0 = 1 ↔
      M₂.OnCycle Γ z := by
  subst hM
  rw [lcFlagsFin_map_val M₁ Γ, lcOnCycleMaskDet_getD_eq_one]

private theorem insideV_mask_spec {G : Graph} {n : ℕ} (sph : BandSphere G n)
    (i : Fin (3 * n + 2)) {M : NodeMap} (hM : M = sph.M)
    (side : List ℕ) {cs : List Cell} (hcs : cs = sph.cells) (faceAs : List ℕ)
    {D : Cycle} (hD : D = sph.D i)
    (hside : ∀ z : Fin sph.M.F, side.getD z.1 0 = 1 ↔ onChosenSide sph.M.toMap (sph.Γ i) sph.fOpen z)
    (hfaceAs : ∀ t : Fin sph.cells.length, faceAs.getD t.1 0 = (sph.refs t).faceA.1) :
    (bandInsideVertMaskDet G.n M side cs faceAs D).length = G.n ∧
      ∀ v < G.n, (bandInsideVertMaskDet G.n M side cs faceAs D).getD v 0 = 1 ↔ v ∈ sph.insideV i := by
  subst hM hcs hD
  exact bandInsideVertMaskDet_spec sph i side faceAs hside hfaceAs

private theorem coreV_mask_spec {G : Graph} {n : ℕ} (sph : BandSphere G n)
    {M : NodeMap} (hM : M = sph.M) (side onC : List ℕ) {cs : List Cell} (hcs : cs = sph.cells)
    (faceAs : List ℕ)
    (hside : ∀ z : Fin sph.M.F,
      side.getD z.1 0 = 1 ↔ onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOpen z)
    (honC : ∀ z : Fin sph.M.F, onC.getD z.1 0 = 1 ↔ sph.M.OnCycle (sph.Γ (BandSphere.top n)) z)
    (hfaceAs : ∀ t : Fin sph.cells.length, faceAs.getD t.1 0 = (sph.refs t).faceA.1) :
    (bandCoreVertMaskDet G.n M side onC cs faceAs).length = G.n ∧
      ∀ v < G.n, (bandCoreVertMaskDet G.n M side onC cs faceAs).getD v 0 = 1 ↔ v ∈ sph.coreV := by
  subst hM hcs
  exact bandCoreVertMaskDet_spec sph side onC faceAs hside honC hfaceAs

private noncomputable def build_crossHostInput
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsfo : HEq sph.fOpen X.toChordRing.toRing.fo)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hsrefs : HEq sph.refs X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = su.openPorts)
    (hsites : ∀ v ∈ S.sites, v ∉ sph.insideV (BandSphere.top n)) :
    LetterCrossHostInput S su.Zs su.Vout su.Eout sph where
  Ma := Ma su
  fa := su.fa
  fsite := letterOuter su.ext.rc su.msA
  Ωa := su.Ωc
  fa_simple := fa_simple su
  fa_labs := su.hole_labs
  fsite_sites := (letterAnnulus_props su.ext.rc su.msA).2.2.2.2.2.2.1
  fa_fsite := fa_fsite su
  Ma_off := Ma_off su
  Mr := Mr su
  fr := su.fr
  Ωr := su.Λ
  fr_simple := (letterRect_props su.ext.rc su.prep.rect su.msR).2.2.2.2.1
  fr_labs := su.cap_labs
  Mr_off := Mr_off su
  x1 := su.x1'
  xR := su.xR'
  y1 := su.y1'
  yR := su.yR'
  inX := su.inX'
  inY := su.inY'
  inR := su.Rs
  inL := su.Ls
  G1 := su.prep.inG1
  G2 := su.prep.inG2
  shift := 0
  Ωa_eq := Ωa_eq su
  Ωr_eq := su.Λ_eq
  Ωa_nd := su.Ωc_nodup
  Ωr_nd := su.Λ_nodup
  shared := shared su
  shared_edges := shared_edges su
  W1 := ch.W1
  S1 := ch.S1
  W2 := ch.W2
  S2 := ch.S2
  W1_cells := ch.W1_cells
  S1_cells := ch.S1_cells
  W2_cells := ch.W2_cells
  S2_cells := ch.S2_cells
  W1_ends := W1_ends su ch
  S1_ends := S1_ends su ch
  W2_ends := W2_ends su ch
  S2_ends := S2_ends su ch
  order_X := order_X su ch
  order_Y := order_Y su ch
  W_disj := W_disj su ch
  S_disj := S_disj su ch
  far_W1 := far_W1 su ch
  far_W2 := far_W2 su ch
  X := X.toChordRing
  X_Ms := rfl
  X_Ω := rfl
  X_f := HEq.rfl
  X_ch := HEq.rfl
  X_cs := rfl
  X_refs := HEq.rfl
  sph_M := hsM
  sph_fo := hsfo
  sph_ft := hsft
  sph_cells := hscs
  sph_refs := hsrefs
  ft_labs := ft_labs su ch X sph hsM hsft hscs
  ft_top := ft_top su ch sph hD
  ports_src := ports_src su sph hports
  ports_top := ports_top su sph hD hports
  src_Z := src_Z su
  src_Eout := src_Eout su
  Vout_src := Vout_src su sph hports
  Vout_sph := Vout_sph su ch X sph hsM hsft hscs hports
  cover_V := cover_V su
  cover_E := cover_E su
  sites_out := fun v hv => ⟨sites_not_Vout su v hv, hsites v hv⟩

/-! ## 2. Stage 4c-2 + Stage 5 Certificate Structure (FVar-Parameterized) -/

public section

/-- Certificate data for Stages 4c-2 and 5: the traced child sphere `sph` on `sp.A_sph` with the
program's exact traces, certified closed-inside and vortex masks, and the 1-hole host `H` matching
`(letterCrossHostDet cr rc2 rf sp).H` with `H.hole.1 = 0`. -/
structure LetterCrossSphereHostData
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) (sp : LetterCrossSphereDet) (hst : LetterCrossHostDet) where
  X : ch.PieceRing
  sph : BandSphere S.graph n
  e : NodeMapIso sph.M X.toChordRing.toRing.fin.A
  hM : sp.A_sph = sph.M
  hfOpen : sp.fOpen = sph.fOpen.1
  hfOut : sp.fOut = sph.fOut.1
  hfo : e.e sph.fOpen = X.toChordRing.toRing.fo
  hft : e.e sph.fOut = X.toChordRing.toRing.ft
  hcells : sph.cells = X.toChordRing.cells
  hsphCells : sp.sphCells = sph.cells
  hrefs : HEq (fun k : Fin sph.cells.length => e.cellRefinement (sph.refs k))
    X.toChordRing.cellRefs
  hfaceAs_len : sp.sphFaceAs.length = sph.cells.length
  hfaceAs : ∀ t : Fin sph.cells.length, sp.sphFaceAs.getD t.1 0 = (sph.refs t).faceA.1
  hfaceBs_len : sp.sphFaceBs.length = sph.cells.length
  hfaceBs : ∀ t : Fin sph.cells.length, sp.sphFaceBs.getD t.1 0 = (sph.refs t).faceB.1
  hchord : ∀ (t : Fin sph.cells.length) (a b : ℕ),
    a ∈ (sph.cells[t.1]'t.2).ports → b ∈ (sph.cells[t.1]'t.2).ports → a ≠ b →
    sp.sphChord t.1 a b = ((sph.refs t).chord a b).1
  hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩
  hD_len : sp.D.length = 3 * n + 2
  hD_det : ∀ i : Fin (3 * n + 2), sp.D.getD i.1 ⟨[], []⟩ = sph.D i
  hports : sph.ports = su.openPorts
  hΓ_len : sp.Γ.length = 3 * n + 2
  hΓ : ∀ i : Fin (3 * n + 2), sp.Γ.getD i.1 [] = (sph.Γ i).map Fin.val
  htop : ∀ w : Fin g2 → ℕ,
    (∀ k, w k ∈ ((radG2 k).subpath 0 (su.cyc.fg2 k)).verts ∧
      w k ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts ∧ sph.M.IsNode (w k)) →
    (List.ofFn w).Sublist sph.topList
  hinsideV_len : sp.insideV.length = 3 * n + 2
  hinsideV : ∀ i : Fin (3 * n + 2),
    (sp.insideV.getD i.1 []).length = S.graph.n ∧
    ∀ v < S.graph.n, (sp.insideV.getD i.1 []).getD v 0 = 1 ↔ v ∈ sph.insideV i
  hinsideE_len : sp.insideE.length = 3 * n + 2
  hinsideE : ∀ i : Fin (3 * n + 2),
    (sp.insideE.getD i.1 []).length = S.graph.m ∧
    ∀ ed < S.graph.m, (sp.insideE.getD i.1 []).getD ed 0 = 1 ↔ ed ∈ sph.insideE i
  hcoreVTop : sp.coreVTop.length = S.graph.n ∧
    ∀ v < S.graph.n, sp.coreVTop.getD v 0 = 1 ↔ v ∈ sph.coreV
  hcoreETop : sp.coreETop.length = S.graph.m ∧
    ∀ ed < S.graph.m, sp.coreETop.getD ed 0 = 1 ↔ ed ∈ sph.coreE
  H : LetterHost S su.Zs su.Vout su.Eout sph .crosscap
  hH_eq : H.host = hst.H
  hH_hole : H.hole.1 = 0

end

/-! ## 3. FVar-Parameterized Proof -/

private structure DetSphereData
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) (sp : LetterCrossSphereDet) where
  X : ch.PieceRing
  sph : BandSphere S.graph n
  e : NodeMapIso sph.M X.toChordRing.toRing.fin.A
  hM : sp.A_sph = sph.M
  hfOpen_lt : sp.fOpen < sp.A_sph.F
  hfOpen : sp.fOpen = sph.fOpen.1
  hfOut : sp.fOut = sph.fOut.1
  hfo : e.e sph.fOpen = X.toChordRing.toRing.fo
  hft : e.e sph.fOut = X.toChordRing.toRing.ft
  hcells : sph.cells = X.toChordRing.cells
  hsphCells : sp.sphCells = sph.cells
  hrefs : HEq (fun k : Fin sph.cells.length => e.cellRefinement (sph.refs k))
    X.toChordRing.cellRefs
  hfaceAs_len : sp.sphFaceAs.length = sph.cells.length
  hfaceAs : ∀ t : Fin sph.cells.length, sp.sphFaceAs.getD t.1 0 = (sph.refs t).faceA.1
  hfaceBs_len : sp.sphFaceBs.length = sph.cells.length
  hfaceBs : ∀ t : Fin sph.cells.length, sp.sphFaceBs.getD t.1 0 = (sph.refs t).faceB.1
  hchord : ∀ (t : Fin sph.cells.length) (a b : ℕ),
    a ∈ (sph.cells[t.1]'t.2).ports → b ∈ (sph.cells[t.1]'t.2).ports → a ≠ b →
    sp.sphChord t.1 a b = ((sph.refs t).chord a b).1
  hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩
  hD_det : ∀ i : Fin (3 * n + 2), sp.D.getD i.1 ⟨[], []⟩ = sph.D i
  hports : sph.ports = su.openPorts
  hΓ_len : sp.Γ.length = 3 * n + 2
  hΓ : ∀ i : Fin (3 * n + 2), sp.Γ.getD i.1 [] = (sph.Γ i).map Fin.val
  htop : ∀ w : Fin g2 → ℕ,
    (∀ k, w k ∈ ((radG2 k).subpath 0 (su.cyc.fg2 k)).verts ∧
      w k ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts ∧ sph.M.IsNode (w k)) →
    (List.ofFn w).Sublist sph.topList

private theorem build_detSphere_generic {G : Graph} {n : ℕ}
    (M_t : NodeMap) (fo_t ft_t : Fin M_t.F) (cs_t : List Cell)
    (refs_t : (k : Fin cs_t.length) → CellRefinement M_t cs_t[k])
    (sph0 : BandSphere G n)
    (hM0 : sph0.M = M_t) (hfo0 : HEq sph0.fOpen fo_t) (hft0 : HEq sph0.fOut ft_t)
    (hcells0 : sph0.cells = cs_t) (hrefs0 : HEq sph0.refs refs_t)
    (sp : LetterCrossSphereDet) (e : NodeMapIso sp.A_sph M_t)
    (hfOpen_lt : sp.fOpen < sp.A_sph.F) (hfOut_lt : sp.fOut < sp.A_sph.F)
    (hfo_smap : e.e ⟨sp.fOpen, hfOpen_lt⟩ = fo_t)
    (hft_smap : e.e ⟨sp.fOut, hfOut_lt⟩ = ft_t)
    (hsphCells_smap : sp.sphCells = cs_t)
    (hsphFaceAs_len_smap : sp.sphFaceAs.length = cs_t.length)
    (hsphFaceAs_smap : ∀ t : Fin cs_t.length, sp.sphFaceAs.getD t.1 0 = (e.symm.e (refs_t t).faceA).1)
    (hsphFaceBs_len_smap : sp.sphFaceBs.length = cs_t.length)
    (hsphFaceBs_smap : ∀ t : Fin cs_t.length, sp.sphFaceBs.getD t.1 0 = (e.symm.e (refs_t t).faceB).1)
    (hsphChord_smap : ∀ (t : Fin cs_t.length) (a b : ℕ),
      a ∈ (cs_t[t.1]'t.2).ports → b ∈ (cs_t[t.1]'t.2).ports → a ≠ b →
      sp.sphChord t.1 a b = (e.symm.e ((refs_t t).chord a b)).1)
    (hD_len : sp.D.length = 3 * n + 2)
    (hD_eq : ∀ i : Fin (3 * n + 2), sp.D.getD i.1 ⟨[], []⟩ = sph0.D i)
    (hΓ_def : sp.Γ = sp.D.map (fun D => traceCycleDet D (lcIsNodeFn sp.A_sph G.n)
      (lcEdgeCellFn sp.sphCells G.m) sp.sphChord)) :
    ∃ (sph : BandSphere G n) (hM : sp.A_sph = sph.M),
      sp.fOpen = sph.fOpen.1 ∧ sp.fOut = sph.fOut.1 ∧
      e.e (hM ▸ sph.fOpen) = fo_t ∧ e.e (hM ▸ sph.fOut) = ft_t ∧
      sph.cells = cs_t ∧ sp.sphCells = sph.cells ∧
      HEq (fun k : Fin sph.cells.length => e.cellRefinement (hM ▸ sph.refs k)) refs_t ∧
      sp.sphFaceAs.length = sph.cells.length ∧
      (∀ t : Fin sph.cells.length, sp.sphFaceAs.getD t.1 0 = (sph.refs t).faceA.1) ∧
      sp.sphFaceBs.length = sph.cells.length ∧
      (∀ t : Fin sph.cells.length, sp.sphFaceBs.getD t.1 0 = (sph.refs t).faceB.1) ∧
      (∀ (t : Fin sph.cells.length) (a b : ℕ),
        a ∈ (sph.cells[t.1]'t.2).ports → b ∈ (sph.cells[t.1]'t.2).ports → a ≠ b →
        sp.sphChord t.1 a b = ((sph.refs t).chord a b).1) ∧
      (∀ i : Fin (3 * n + 2), sph.D i = sph0.D i) ∧
      (∀ i : Fin (3 * n + 2), sp.D.getD i.1 ⟨[], []⟩ = sph.D i) ∧
      sph.ports = sph0.ports ∧
      sp.Γ.length = 3 * n + 2 ∧
      (∀ i : Fin (3 * n + 2), sp.Γ.getD i.1 [] = (sph.Γ i).map Fin.val) ∧
      (∀ l : List ℕ, l.Sublist (sph0.D (BandSphere.top n)).verts →
        (∀ v ∈ l, sph.M.IsNode v) → l.Sublist sph.topList) := by
  let eBack : NodeMapIso sph0.M sp.A_sph := (NodeMapIso.ofEq hM0).trans e.symm
  let sph1 : BandSphere G n := sph0.transportIso eBack
  have hs1_cells : sph1.cells = cs_t := hcells0
  have hs1_fOpen : sph1.fOpen = ⟨sp.fOpen, hfOpen_lt⟩ := by
    refine Fin.ext ?_
    have h1 := ofEq_trans_e_val hM0 e.symm sph0.fOpen fo_t hfo0
    change (eBack.e sph0.fOpen).1 = sp.fOpen
    rw [h1, ← hfo_smap, iso_symm_apply e]
  have hs1_fOut : sph1.fOut = ⟨sp.fOut, hfOut_lt⟩ := by
    refine Fin.ext ?_
    have h1 := ofEq_trans_e_val hM0 e.symm sph0.fOut ft_t hft0
    change (eBack.e sph0.fOut).1 = sp.fOut
    rw [h1, ← hft_smap, iso_symm_apply e]
  have hs1_refs_val : ∀ k : Fin sph1.cells.length,
      let k' : Fin cs_t.length := ⟨k.1, hs1_cells ▸ k.2⟩
      (sph1.refs k).faceA = e.symm.e (refs_t k').faceA ∧
      (sph1.refs k).faceB = e.symm.e (refs_t k').faceB ∧
      ∀ a b, (sph1.refs k).chord a b = e.symm.e ((refs_t k').chord a b) := fun k =>
    ofEq_trans_cellRef hM0 sph0.cells cs_t hcells0 sph0.refs refs_t hrefs0 e.symm k
  have hisNode : ∀ v < G.n, lcIsNodeFn sp.A_sph G.n v = true ↔ sph1.M.IsNode v :=
    fun v hv => lcIsNodeFn_spec sp.A_sph G.n hv
  have hedgeCell : ∀ (k : Fin sph1.cells.length), ∀ ed ∈ sph1.cells[k].edges,
      lcEdgeCellFn sp.sphCells G.m ed = k.1 := by
    intro k ed hed
    have hed_lt : ed < G.m := (sph1.cell_edges _ (List.getElem_mem k.2) ed hed).1
    have hsc : sp.sphCells = sph1.cells := hsphCells_smap.trans hs1_cells.symm
    rw [hsc]
    exact lcEdgeCellFn_eq sph1.cells G.m hed_lt hed fun k' hk' => by
      by_contra hne
      exact sph1.cell_edisj k' k hne ed hk' hed
  have hchordFn : ∀ (k : Fin sph1.cells.length), ∀ a ∈ sph1.cells[k].ports,
      ∀ b ∈ sph1.cells[k].ports, a ≠ b → sp.sphChord k.1 a b = ((sph1.refs k).chord a b).1 := by
    intro k a ha b hb hab
    have hsc : sph1.cells[k.1]'k.2 = cs_t[k.1]'(hs1_cells ▸ k.2) :=
      getElem_eq_of_list_eq hs1_cells k.2
    rw [Fin.getElem_fin, hsc] at ha hb
    rw [hsphChord_smap ⟨k.1, hs1_cells ▸ k.2⟩ a b ha hb hab, (hs1_refs_val k).2.2 a b]
  let sph : BandSphere G n :=
    sph1.withDetTraces (lcIsNodeFn sp.A_sph G.n) (lcEdgeCellFn sp.sphCells G.m)
      sp.sphChord hisNode hedgeCell hchordFn
  have hD_det : ∀ i : Fin (3 * n + 2), sp.D.getD i.1 ⟨[], []⟩ = sph.D i := hD_eq
  have hΓ_len : sp.Γ.length = 3 * n + 2 := by rw [hΓ_def, List.length_map, hD_len]
  have hΓ_eq : ∀ i : Fin (3 * n + 2), sp.Γ.getD i.1 [] = (sph.Γ i).map Fin.val := fun i => by
    rw [hΓ_def, List.getD_eq_getElem _ _ (by rw [List.length_map, hD_len]; exact i.2),
      List.getElem_map]
    have hDi : sp.D[i.1]'(hD_len.symm ▸ i.2) = sph.D i := by
      rw [← List.getD_eq_getElem _ ⟨[], []⟩ (hD_len.symm ▸ i.2)]; exact hD_det i
    rw [hDi]
    exact (sph1.withDetTraces_Γ _ _ _ hisNode hedgeCell hchordFn i).symm
  refine ⟨sph, rfl, (congrArg Fin.val hs1_fOpen).symm, (congrArg Fin.val hs1_fOut).symm,
    ?_, ?_, hs1_cells, hsphCells_smap.trans hs1_cells.symm,
    cellRef_transport_roundtrip hM0 hcells0 hrefs0 e,
    hsphFaceAs_len_smap.trans (congrArg List.length hs1_cells.symm),
    fun t => (hsphFaceAs_smap ⟨t.1, hs1_cells ▸ t.2⟩).trans (congrArg Fin.val (hs1_refs_val t).1.symm),
    hsphFaceBs_len_smap.trans (congrArg List.length hs1_cells.symm),
    fun t => (hsphFaceBs_smap ⟨t.1, hs1_cells ▸ t.2⟩).trans (congrArg Fin.val (hs1_refs_val t).2.1.symm),
    fun t a b ha hb hab => hchordFn t a ha b hb hab,
    fun _ => rfl, hD_det, rfl, hΓ_len, hΓ_eq,
    fun l hl hnd => sph1.withDetTraces_topList _ _ _ hisNode hedgeCell hchordFn hl hnd⟩
  · change e.e sph1.fOpen = fo_t; rw [hs1_fOpen]; exact hfo_smap
  · change e.e sph1.fOut = ft_t; rw [hs1_fOut]; exact hft_smap

private theorem build_detSphere
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) (sp : LetterCrossSphereDet)
    (smap : LetterCrossSphereMapData su ch sp)
    (hD_len : sp.D.length = 3 * n + 2)
    (hD_eq : ∀ i : Fin (3 * n + 2), sp.D.getD i.1 ⟨[], []⟩ = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hΓ_def : sp.Γ = sp.D.map (fun D => traceCycleDet D (lcIsNodeFn sp.A_sph S.graph.n)
      (lcEdgeCellFn sp.sphCells S.graph.m) sp.sphChord)) :
    Nonempty (DetSphereData su ch sp) := by
  rcases smap with ⟨X, e, hfOpen_lt, hfOut_lt, hfo_smap, hft_smap, hsphCells_smap,
    hsphFaceAs_len_smap, hsphFaceAs_smap, hsphFaceBs_len_smap, hsphFaceBs_smap, hsphChord_smap⟩
  obtain ⟨sph0, hM0, hfo0, hft0, hcells0, hrefs0, hD0, hports0, -⟩ :=
    letterCrossSphere T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 su ch X
  obtain ⟨sph, hM, hfOpen, hfOut, hfo, hft, hcells, hsphCells, hrefs,
    hfaceAs_len, hfaceAs, hfaceBs_len, hfaceBs, hchord, hD_sph, hD_det, hports, hΓ_len, hΓ_eq,
    htop_gen⟩ :=
    build_detSphere_generic X.toChordRing.toRing.fin.A X.toChordRing.toRing.fo
      X.toChordRing.toRing.ft X.toChordRing.cells X.toChordRing.cellRefs
      sph0 hM0 hfo0 hft0 hcells0 hrefs0 sp e hfOpen_lt hfOut_lt hfo_smap hft_smap
      hsphCells_smap hsphFaceAs_len_smap hsphFaceAs_smap hsphFaceBs_len_smap hsphFaceBs_smap
      hsphChord_smap hD_len (fun i => (hD_eq i).trans (hD0 i).symm) hΓ_def
  refine ⟨{
    X := X, sph := sph, e := (NodeMapIso.ofEq hM.symm).trans e, hM := hM, hfOpen_lt := hfOpen_lt
    hfOpen := hfOpen, hfOut := hfOut
    hfo := (ofEq_symm_trans_e hM e sph.fOpen).trans hfo
    hft := (ofEq_symm_trans_e hM e sph.fOut).trans hft
    hcells := hcells, hsphCells := hsphCells
    hrefs := (ofEq_symm_trans_cellRefs hM e sph.refs).trans hrefs
    hfaceAs_len := hfaceAs_len, hfaceAs := hfaceAs
    hfaceBs_len := hfaceBs_len, hfaceBs := hfaceBs
    hchord := hchord
    hD := fun i => (hD_sph i).trans (hD0 i)
    hD_det := hD_det
    hports := hports.trans hports0
    hΓ_len := hΓ_len, hΓ := hΓ_eq
    htop := fun w hw => by
      refine htop_gen (List.ofFn w) ?_ fun v hv => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv; exact (hw k).2.2
      rw [hD0 (BandSphere.top n)]
      exact su.gap_sublist ⟨3 * n + 1, by wr_omega⟩ w fun k => ⟨(hw k).1, (hw k).2.1⟩
  }⟩

private theorem letterCrossSphereHost_of
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet)
    (smap : LetterCrossSphereMapData su ch sp)
    (hMa : rf.M_A = su.msA.M'.toNodeMap)
    (hfa : sp.fa = su.fa.1)
    (hΩc : sp.Ωc = su.Ωc)
    (hMaCells : cr.outerCells = su.ext.rc.outerCells)
    (hMaFaceAs : rf.faceAs_A = (List.finRange su.ext.rc.outerCells.length).map fun k => (su.msA.refs k).faceA.1)
    (hMaFaceBs : rf.faceBs_A = (List.finRange su.ext.rc.outerCells.length).map fun k => (su.msA.refs k).faceB.1)
    (hfsite : cr.outer_out = su.ext.rc.outer_out.1)
    (hMr : rf.M_R = su.msR.M'.toNodeMap)
    (hfr : rc2.f_rect = su.fr.1)
    (hΛ : sp.Λ = su.Λ)
    (hMrCells : rc2.rectCells = liftRectCells su.ext.rc su.prep.rect)
    (hMrFaceAs : rf.faceAs_R = (List.finRange (liftRectCells su.ext.rc su.prep.rect).length).map fun k => (su.msR.refs k).faceA.1)
    (hMrFaceBs : rf.faceBs_R = (List.finRange (liftRectCells su.ext.rc su.prep.rect).length).map fun k => (su.msR.refs k).faceB.1)
    (hW1 : sp.W1.Matches ch.W1) (hW2 : sp.W2.Matches ch.W2)
    (hS1 : sp.S1.Matches ch.S1) (hS2 : sp.S2.Matches ch.S2)
    (hXb : sp.Xb = su.Xb)
    (hinX : rc2.inX = su.inX') (hinY : rc2.inY = su.inY')
    (hyR : rc2.yR = su.yR') (hy1 : rc2.y1 = su.y1')
    (hD_len : sp.D.length = 3 * n + 2)
    (hD_eq : ∀ i : Fin (3 * n + 2), sp.D.getD i.1 ⟨[], []⟩ = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hlayers : LetterCrossLayersSpec S.graph n sp) :
    Nonempty (LetterCrossSphereHostData su ch sp (letterCrossHostDet cr rc2 rf sp)) := by
  obtain ⟨⟨X, sph, e, hM, hfOpen_lt, hfOpen, hfOut, hfo, hft, hcells, hsphCells, hrefs,
    hfaceAs_len, hfaceAs, hfaceBs_len, hfaceBs, hchord, hD_sph, hD_det, hports, hΓ_len,
    hΓ_eq, htop⟩⟩ := build_detSphere su ch sp smap hD_len hD_eq hlayers.1
  -- 1. Certify side masks, `insideV`, `insideE`, `coreVTop`, and `coreETop`.
  let mkSide (Γ_raw : List ℕ) : List ℕ :=
    if h : sp.fOpen < sp.A_sph.F then
      lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ_raw) ⟨sp.fOpen, h⟩ else []
  have hmkSide_spec : ∀ (i : Fin (3 * n + 2)) (z : Fin sph.M.F),
      ((sp.Γ.map mkSide).getD i.1 []).getD z.1 0 = 1 ↔
        onChosenSide sph.M.toMap (sph.Γ i) sph.fOpen z := by
    intro i z
    rw [List.getD_eq_getElem (sp.Γ.map mkSide) [] (by rw [List.length_map, hΓ_len]; exact i.2),
      List.getElem_map]
    have hΓi : sp.Γ[i.1]'(hΓ_len.symm ▸ i.2) = (sph.Γ i).map Fin.val := by
      rw [← List.getD_eq_getElem _ [] (hΓ_len.symm ▸ i.2)]; exact hΓ_eq i
    simp only [mkSide, dite_eq_left hfOpen_lt, hΓi]
    exact sideMask_eq_onChosenSide hM (sph.Γ i) sp.fOpen hfOpen_lt sph.fOpen hfOpen z
  have hinsideV_len : sp.insideV.length = 3 * n + 2 := by rw [hlayers.2.2.2.1]; simp
  have hinsideV : ∀ i : Fin (3 * n + 2),
      (sp.insideV.getD i.1 []).length = S.graph.n ∧
      ∀ v < S.graph.n, (sp.insideV.getD i.1 []).getD v 0 = 1 ↔ v ∈ sph.insideV i := fun i => by
    rw [hlayers.2.2.2.1, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map, List.getElem_range]
    exact insideV_mask_spec sph i hM ((sp.Γ.map mkSide).getD i.1 []) hsphCells sp.sphFaceAs
      (hD_det i) (hmkSide_spec i) hfaceAs
  have hinsideE_len : sp.insideE.length = 3 * n + 2 := by rw [hlayers.2.2.2.2.1]; simp
  have hinsideE : ∀ i : Fin (3 * n + 2),
      (sp.insideE.getD i.1 []).length = S.graph.m ∧
      ∀ ed < S.graph.m, (sp.insideE.getD i.1 []).getD ed 0 = 1 ↔ ed ∈ sph.insideE i := fun i => by
    rw [hlayers.2.2.2.2.1, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map, List.getElem_range,
      hD_det i, hsphCells]
    exact bandInsideEdgeMaskDet_spec sph i ((sp.Γ.map mkSide).getD i.1 []) sp.sphFaceAs
      (hmkSide_spec i) hfaceAs
  have htop_val : 3 * n + 1 = (BandSphere.top n).1 := rfl
  have honCTop_spec : ∀ z : Fin sph.M.F,
      sp.onCTop.getD z.1 0 = 1 ↔ sph.M.OnCycle (sph.Γ (BandSphere.top n)) z := fun z => by
    rw [hlayers.2.2.1, htop_val, hΓ_eq (BandSphere.top n)]
    exact onCycleMask_eq_onCycle hM (sph.Γ (BandSphere.top n)) z
  have hcoreVTop : sp.coreVTop.length = S.graph.n ∧
      ∀ v < S.graph.n, sp.coreVTop.getD v 0 = 1 ↔ v ∈ sph.coreV := by
    rw [hlayers.2.2.2.2.2.2.1]
    exact coreV_mask_spec sph hM sp.sideTop sp.onCTop hsphCells sp.sphFaceAs
      (fun z => hlayers.2.1 ▸ hmkSide_spec (BandSphere.top n) z) honCTop_spec hfaceAs
  have hcoreETop : sp.coreETop.length = S.graph.m ∧
      ∀ ed < S.graph.m, sp.coreETop.getD ed 0 = 1 ↔ ed ∈ sph.coreE := by
    rw [hlayers.2.2.2.2.2.2.2, hlayers.2.2.2.2.2.1,
      List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, hsphCells]
    exact bandCoreEdgeMaskDet_spec sph ((sp.Γ.map mkSide).getD (3 * n + 1) []) sp.sphFaceAs
      (hmkSide_spec (BandSphere.top n)) hfaceAs
  -- 2. Stage 5: build `I : LetterCrossHostInput` on `sph.transportIso e` and certify `H`.
  let sph' : BandSphere S.graph n := sph.transportIso e
  have hEnc := letterCrossEnclose_of_rail letterCrossRail T hR arcChoice hn hs hN hc_room
    P_paths radX₀ radY₀ radG1 radG2 su ch X sph' rfl (heq_of_eq hfo) (heq_of_eq hft)
    hcells hrefs hD_sph hports
  let I := build_crossHostInput su ch X sph' rfl (heq_of_eq hfo) (heq_of_eq hft)
    hcells hrefs hD_sph hports hEnc.2.1
  have hm : LetterCrossHostMatch I cr rc2 rf sp := {
    hMa := hMa, hfa := hfa, hΩc := congrArg List.length hΩc
    hMaCells := hMaCells, hMaFaceAs := hMaFaceAs, hMaFaceBs := hMaFaceBs
    hfsite := hfsite, hMr := hMr, hfr := hfr, hΛ := congrArg List.length hΛ
    hMrCells := hMrCells, hMrFaceAs := hMrFaceAs, hMrFaceBs := hMrFaceBs
    hW1 := hW1, hW2 := hW2, hS1 := hS1, hS2 := hS2
    hXb := hXb, hinX := hinX, hinY := hinY, hyR := hyR, hy1 := hy1
    hsM := hM, hfOut := hfOut
    hΓ := by rw [hΓ_len]; exact hΓ_eq (BandSphere.top n)
    hsCells := hsphCells
    hsFaceAs := list_eq_of_getD sp.sphFaceAs hfaceAs_len (fun k => (sph.refs k).faceA.1) hfaceAs
  }
  obtain ⟨H, hH_eq, hH_hole⟩ := letterCrossHostDet_isHost hm
  exact ⟨{
    X := X, sph := sph, e := e, hM := hM
    hfOpen := hfOpen, hfOut := hfOut, hfo := hfo, hft := hft, hcells := hcells
    hsphCells := hsphCells, hrefs := hrefs
    hfaceAs_len := hfaceAs_len, hfaceAs := hfaceAs
    hfaceBs_len := hfaceBs_len, hfaceBs := hfaceBs
    hchord := hchord, hD := hD_sph, hD_len := hD_len, hD_det := hD_det
    hports := hports, hΓ_len := hΓ_len, hΓ := hΓ_eq, htop := htop
    hinsideV_len := hinsideV_len, hinsideV := hinsideV
    hinsideE_len := hinsideE_len, hinsideE := hinsideE
    hcoreVTop := hcoreVTop, hcoreETop := hcoreETop
    H := H, hH_eq := hH_eq, hH_hole := hH_hole
  }⟩

/-! ## 4. Main Stage 4c-2 + Stage 5 Certification Theorem -/

public section

/-- Stage 5 deterministic host output of the crosscap pipeline. -/
noncomputable abbrev letterCrossStage5 (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    LetterCrossHostDet :=
  letterCrossHostDet (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossStage4 idx st)

/-- **Stage 4c-2 and Stage 5 certification (`letterCrossSphereHost_cert`):** certifies the traced
child sphere, its closed-inside/vortex masks, and the 1-hole host rendition of
`letterCrossStage4 idx st` and `letterCrossStage5 idx st`. -/
theorem letterCrossSphereHost_cert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc)
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc)
    (cycC : LetterCrossCyclesCert idx hn hs hc_room hK cc st sc rc rfc)
    (chc : LetterCrossChordsCert idx hn hs hc_room hK cc st sc rc rfc)
    (smap : LetterCrossSphereMapData rfc.toSetup chc.ch (letterCrossStage4 idx st)) :
    Nonempty (LetterCrossSphereHostData rfc.toSetup chc.ch (letterCrossStage4 idx st)
      (letterCrossStage5 idx st)) :=
  letterCrossSphereHost_of rfc.toSetup chc.ch
    (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossStage4 idx st)
    smap
    rfc.hM_A cycC.hfa cycC.hΩc
    (by change (letterCrossCropDet idx).outerCells = sc.ext.rc.outerCells; rw [cc.houterCells_eq, sc.hrc])
    rfc.hfaceAs_A rfc.hfaceBs_A
    (by change (letterCrossCropDet idx).outer_out = sc.ext.rc.outer_out.1; rw [cc.houter_out_eq, sc.hrc])
    rfc.hM_R rc.hf_rect cycC.hΛ rc.hrectCells rfc.hfaceAs_R rfc.hfaceBs_R
    chc.hW1_m chc.hW2_m chc.hS1_m chc.hS2_m
    cycC.hXb rc.hinX rc.hinY rc.hyR rc.hy1
    cycC.hD_len cycC.hD
    (letterCrossSphereDet_layers_unpack idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)))

end

end MinorDecomp
