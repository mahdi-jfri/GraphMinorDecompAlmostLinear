/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts3
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropA
import MinorDecomp.Nest.BandAlgoLetterCrossRunRefineFacts
import MinorDecomp.Nest.BandAlgoGlueAlign
import MinorDecomp.Nest.BandAlgoGlueChords
import MinorDecomp.Nest.BandAlgoGlueMap
import MinorDecomp.Nest.L107ChildPeelLabN
import all MinorDecomp.Nest.BandAlgoLetterCrossDet
import all MinorDecomp.Nest.BandAlgoCropMath
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Front-End, Bound, and Congruence Helpers (`BandAlgoLetterCrossRunSphereFacts4`)

Pure helper lemmas supporting `lcRunSphereFacts_of_valid` (`BandAlgoLetterCrossRunSphereFacts5`):
- single-pass front-end unpack of `letterCrossSphereDet`,
- cylinder/transaction path-length bounds,
- rotated-boundary split bounds,
- chord-piece properties (`lcBuildChordPiece` / `LetterChord`),
- cycle-4 edge-list length and vertex-range bounds,
- `IsFaceSideArray` to `lcSideMaskDet` bridge.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
open MinorDecomp.LetterHostCert

public section

/-- Single-pass front-end unpack of `letterCrossSphereDet` over FVars `(cr, rc2, rf)`. -/
theorem lcRunSphereDet_front_unpack (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet) :
    let G := idx.S.graph; let omMask := markListMask G.n cr.Ω_g
    let radX (k : ℕ) : Path := let j := rc2.selAll.getD k 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩
    let radY (k : ℕ) : Path := let j := rc2.selAll.getD k 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩
    let bx (k : ℕ) : ℕ := cr.bX0.getD (rc2.selAll.getD k 0) 0; let by_ (k : ℕ) : ℕ := cr.bY0.getD (rc2.selAll.getD k 0) 0
    let fX (k : ℕ) : ℕ := bandCutDet (radX k) omMask; let fY (k : ℕ) : ℕ := bandCutDet (radY k) omMask
    let ringAt (i : ℕ) : Cycle := if h : cr.g + 1 + i < idx.s then idx.C ⟨cr.g + 1 + i, h⟩ else ⟨[], []⟩
    let ax (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radX k).verts
    let ay (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radY k).verts
    let L_Ω := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0); let a0 := L_Ω.idxOf rc2.x1; let b0 := L_Ω.idxOf rc2.y1
    let Xb := [rc2.x1] ++ rc2.inX ++ [rc2.xR]; let Yb := [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR]
    let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
    let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
    let Ωc := Xb ++ inG1 ++ Yb ++ inG2; let Λ := Xb ++ rc2.inR ++ Yb.reverse ++ rc2.inL
    let fa := if h : cr.hole_out < rf.M_A.F then (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, h⟩).1 else 0
    let mkArcs (i : ℕ) : Path × Path :=
      let rA := 2 + i; let rB := 8 * idx.n - 3 - i; let Ci := ringAt i
      let uA := (radX rA).verts.getD (ax i rA) 0; let vA := (radY rA).verts.getD (ay i rA) 0
      let uB := (radX rB).verts.getD (ax i rB) 0; let vB := (radY rB).verts.getD (ay i rB) 0
      (lcCycleArcAvoiding Ci uB vA [uA, vB], lcCycleArcAvoiding Ci vB uA [uB, vA])
    let ex := 3 * idx.n + 2; let aS := 2 + ex; let bS := 8 * idx.n - 3 - ex
    let pathW1 := lcChordPathDet (radY aS) (ay ex aS) (fY aS) (mkArcs ex).1 (radX bS) (ax ex bS) (fX bS)
    let pathW2 := lcChordPathDet (radX aS) (ax ex aS) (fX aS) (mkArcs ex).2 (radY bS) (ay ex bS) (fY bS)
    let trW1 := tracePathDet pathW1 (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA
    let trW2 := tracePathDet pathW2 (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA
    let trS1 := tracePathDet (rc2.rails_S.getD aS ⟨[], []⟩) (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR
    let trS2 := tracePathDet (rc2.rails_S.getD bS ⟨[], []⟩).reverse (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR
    let Ds := (List.range (3 * idx.n + 2)).map fun i =>
      let rA := 2 + i; let rB := 8 * idx.n - 3 - i
      let midA := lcMidPath (radX rA) (ax i rA) (bx rA) (rc2.rails_S.getD rA ⟨[], []⟩) (radY rA) (ay i rA) (by_ rA)
      let midB := lcMidPath (radX rB) (ax i rB) (bx rB) (rc2.rails_S.getD rB ⟨[], []⟩) (radY rB) (ay i rB) (by_ rB)
      gluePathsToCycle [midA, (mkArcs i).1.reverse, midB, (mkArcs i).2]
    let sp := letterCrossSphereDet idx cr rc2 rf
    sp.Xb = Xb ∧ sp.Yb = Yb ∧ sp.inG1 = inG1 ∧ sp.inG2 = inG2 ∧ sp.Ωc = Ωc ∧ sp.Λ = Λ ∧ sp.fa = fa ∧
    sp.W1 = lcBuildChordPiece rf.M_A fa Ωc trW1.1 trW1.2 ∧
    sp.W2 = lcBuildChordPiece rf.M_A fa Ωc trW2.1 trW2.2 ∧
    sp.S1 = lcBuildChordPiece rf.M_R rc2.f_rect Λ trS1.1 trS1.2 ∧
    sp.S2 = lcBuildChordPiece rf.M_R rc2.f_rect Λ trS2.1 trS2.2 ∧
    sp.D = Ds := by
  intro G omMask radX radY bx by_ fX fY ringAt ax ay L_Ω a0 b0 Xb Yb inG1 inG2 Ωc Λ fa mkArcs
    ex aS bS pathW1 pathW2 trW1 trW2 trS1 trS2 Ds sp
  dsimp only [sp, letterCrossSphereDet, lcChordPathDet, spliceCycleDet]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma part_mem_le_cylEnc (idx : Lemma107Idx) {l : List ℕ}
    (hl : l ∈ cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) :
    l.length ≤ idx.cylEnc.length := by
  have h1 : l.length ≤ ((cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hl)
  change l.length ≤ (encParts (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P)).length
  rw [encParts_length]; wr_omega

theorem lcRun_ring_verts_le_cylEnc (idx : Lemma107Idx) (m : Fin idx.s) :
    (idx.C m).verts.length ≤ idx.cylEnc.length :=
  part_mem_le_cylEnc idx (by unfold cylParts; simp)

theorem lcRun_ray_verts_le_cylEnc (idx : Lemma107Idx) (k : Fin idx.K) :
    (idx.P k).verts.length ≤ idx.cylEnc.length :=
  part_mem_le_cylEnc idx (by unfold cylParts; simp)

theorem lcRun_path_verts_le_txEncode {Ps : List Path} {R : Path} (hR : R ∈ Ps) :
    R.verts.length ≤ (Transaction.mk Ps).encode.length := by
  have h1 : R.verts.length ≤ R.encode.length := by
    simp [Path.encode, encList]; wr_omega
  have h2 : R.encode.length ≤ (Ps.flatMap Path.encode).length := by
    induction Ps with
    | nil => simp at hR
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp hR with rfl | hmem
      · wr_omega
      · have := ih hmem; wr_omega
  have h3 : (Transaction.mk Ps).encode.length = (Ps.flatMap Path.encode).length + 1 := by
    simp [Transaction.encode]
  wr_omega

theorem lcRun_rotate_split_bounds {Ω : List ℕ} (hnd : Ω.Nodup) {shift x1 y1 x0 : ℕ}
    {Xb_tail inG1 Yb_tail inG2 : List ℕ}
    (hrot : Ω.rotate shift = (x1 :: Xb_tail) ++ inG1 ++ (y1 :: Yb_tail) ++ inG2)
    (hx0 : x0 ∈ inG2) :
    let L := Ω.rotate (Ω.idxOf x0)
    let a0 := L.idxOf x1
    let b0 := L.idxOf y1
    a0 + (Xb_tail.length + 1) ≤ b0 ∧ b0 + (Yb_tail.length + 1) ≤ Ω.length := by
  intro L a0 b0
  let Xb := x1 :: Xb_tail; let Yb := y1 :: Yb_tail
  have hpos : 0 < Ω.length := by
    have := congrArg List.length hrot; simp at this; wr_omega
  obtain ⟨g2a, g2b, hg2⟩ := List.mem_iff_append.mp hx0
  have hS : Ω.rotate shift = (Xb ++ inG1 ++ Yb ++ g2a) ++ (x0 :: g2b) := by
    rw [hrot, hg2]; simp [Xb, Yb, List.append_assoc]
  wr_set k := (Xb ++ inG1 ++ Yb ++ g2a).length
  have hSk : Ω.rotate (shift + k) = (x0 :: g2b) ++ (Xb ++ inG1 ++ Yb ++ g2a) := by
    rw [← List.rotate_rotate, hS, List.rotate_append_length_eq]
  have hget_x0 : (Ω.rotate (shift + k))[0]'(by rw [List.length_rotate]; exact hpos) = x0 := by
    simp [hSk]
  rw [List.getElem_rotate, Nat.zero_add] at hget_x0
  have hx0_mem : x0 ∈ Ω := hget_x0 ▸ List.getElem_mem (Nat.mod_lt (shift + k) hpos)
  have hix0_lt : Ω.idxOf x0 < Ω.length := List.idxOf_lt_length_iff.mpr hx0_mem
  have hmod_x0 : (shift + k) % Ω.length = Ω.idxOf x0 :=
    hnd.getElem_inj_iff.mp (hget_x0.trans (List.getElem_idxOf hix0_lt).symm)
  have hL : L = (x0 :: g2b) ++ Xb ++ inG1 ++ Yb ++ g2a := by
    dsimp only [L]
    rw [← hmod_x0, List.rotate_mod, hSk]
    simp [List.append_assoc]
  have hL_nd : L.Nodup := List.nodup_rotate.mpr hnd
  have ha0 : a0 = (x0 :: g2b).length := by
    have hL1 : L = (x0 :: g2b) ++ (x1 :: (Xb_tail ++ inG1 ++ Yb ++ g2a)) := by
      rw [hL]; simp [Xb, List.append_assoc]
    have hlt : (x0 :: g2b).length < L.length := by rw [hL1]; simp
    have hget : L[(x0 :: g2b).length]'hlt = x1 := by simp [hL1]
    have := List.Nodup.idxOf_getElem hL_nd (x0 :: g2b).length hlt
    rwa [hget] at this
  have hb0 : b0 = (x0 :: g2b).length + Xb.length + inG1.length := by
    have hL2 : L = ((x0 :: g2b) ++ Xb ++ inG1) ++ (y1 :: (Yb_tail ++ g2a)) := by
      rw [hL]; simp [Yb, List.append_assoc]
    have hlen : ((x0 :: g2b) ++ Xb ++ inG1).length = (x0 :: g2b).length + Xb.length + inG1.length := by
      simp [List.length_append]; wr_omega
    have hlt : ((x0 :: g2b) ++ Xb ++ inG1).length < L.length := by rw [hL2]; simp
    have hget : L[((x0 :: g2b) ++ Xb ++ inG1).length]'hlt = y1 := by simp [hL2]
    have := List.Nodup.idxOf_getElem hL_nd ((x0 :: g2b) ++ Xb ++ inG1).length hlt
    rwa [hget, hlen] at this
  have hL_len : Ω.length = (x0 :: g2b).length + Xb.length + inG1.length + Yb.length + g2a.length := by
    have := congrArg List.length hL
    simp only [L, List.length_rotate, List.length_append] at this
    wr_omega
  have hXb_len : Xb.length = Xb_tail.length + 1 := rfl
  have hYb_len : Yb.length = Yb_tail.length + 1 := rfl
  wr_omega

theorem lcRun_chord_piece_props {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) {pc : LetterCrossChordDet} {trΦ trNds : List ℕ}
    (hpc : pc = lcBuildChordPiece M f.1 Ω trΦ trNds)
    (hm : pc.Matches ch)
    (ψ : NodeMapIso ch.piece pc.piece)
    (hbdry : (ψ.e (M.toMap.splitBdryFlag ch.hM.1 ch.hχ ch.C ch.isCycle ch.side)).1 = pc.bdry) :
    M.toMap.IsCycle (lcChordCycleDet M f Ω.length pc.i1 pc.i2 pc.Φ).1 ∧
    0 < Ω.length ∧ pc.i1 < Ω.length ∧ pc.i2 < Ω.length ∧
    (∀ z ∈ pc.Φ, z < M.F) ∧
    pc.bdry < pc.piece.F ∧ pc.piece.F ≤ M.F ∧
    pc.otn.length = M.F ∧ (∀ z ∈ pc.otn, z < pc.piece.F) ∧ pc.side.length = M.F ∧
    2 ≤ pc.nds.length := by
  have hΦ_eq : trΦ = ch.Φ.map Fin.val := by
    have h1 := congrArg LetterCrossChordDet.Φ hpc
    dsimp only [lcBuildChordPiece] at h1
    rw [dite_eq_left f.2] at h1
    exact h1.symm.trans hm.1
  have hnds_eq : trNds = ch.nds := by
    have h1 := congrArg LetterCrossChordDet.nds hpc
    dsimp only [lcBuildChordPiece] at h1
    rw [dite_eq_left f.2] at h1
    exact h1.symm.trans hm.2.1
  have hpc' : pc = lcBuildChordPiece M f.1 Ω (ch.Φ.map Fin.val) ch.nds := by
    rw [hpc, hΦ_eq, hnds_eq]
  have hi1 : Ω.idxOf (ch.nds.getD 0 0) = ch.i₁ := by
    rw [List.getD_eq_getElem _ _ (by have := ch.hlen; wr_omega), ch.hfirst]
    exact List.Nodup.idxOf_getElem ch.hΩnd ch.i₁ ch.hi₁
  have hi2 : Ω.idxOf (ch.nds.getLastD 0) = ch.i₂ := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ch.hlen,
      show ch.Φ.length + 1 - 1 = ch.Φ.length by wr_omega,
      List.getElem?_eq_getElem (by rw [ch.hlen]; wr_omega), Option.getD_some, ch.hlast]
    exact List.Nodup.idxOf_getElem ch.hΩnd ch.i₂ ch.hi₂
  have hpl : pc.piece = (lcPeelDet M ch.C ch.side).1 ∧
      pc.side = (lcPeelDet M ch.C ch.side).2.1 ∧
      pc.otn = (lcPeelDet M ch.C ch.side).2.2.1 := by
    rw [hpc']; dsimp only [lcBuildChordPiece]
    rw [dite_eq_left f.2, hi1, hi2, lcChordCycleDet_eq ch]
    exact ⟨rfl, rfl, rfl⟩
  have hbdry_lt : pc.bdry < pc.piece.F := by rw [← hbdry]; exact (ψ.e _).2
  have hside_len : pc.side.length = M.F := by
    rw [hpl.2.1]; unfold lcPeelDet; dsimp only; simp [lcSideMaskDet]
  have hotn_len : pc.otn.length = M.F := by
    rw [hpl.2.2]; unfold lcPeelDet oldToNewTable; dsimp only; exact oldToNewPrefix_length _ _ _
  have hF_eq : pc.piece.F = (keptFlagsBySide M.toMap (lcSideMaskDet M.toMap ch.C ch.side)).length := by
    rw [hpl.1]; unfold lcPeelDet concretePeelMap; rfl
  have hF_le : pc.piece.F ≤ M.F := by
    rw [hF_eq]; unfold keptFlagsBySide
    exact (List.length_filter_le _ _).trans (by simp)
  have hotn_lt : ∀ z ∈ pc.otn, z < pc.piece.F := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hpos : 0 < (keptFlagsBySide M.toMap (lcSideMaskDet M.toMap ch.C ch.side)).length := by
      wr_omega
    have hget : pc.otn[k]'hk = pc.otn.getD k 0 := (List.getD_eq_getElem _ _ hk).symm
    rw [hget, hpl.2.2, hF_eq]
    exact oldToNewTable_lt hpos k
  have hcyc : M.toMap.IsCycle (lcChordCycleDet M f Ω.length pc.i1 pc.i2 pc.Φ).1 := by
    rw [hm.1, hm.2.2.1, hm.2.2.2, lcChordCycleDet_eq ch]
    exact ch.isCycle
  have hΦ_lt : ∀ z ∈ pc.Φ, z < M.F := by
    intro z hz; rw [hm.1] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact w.2
  have hnds_ge2 : 2 ≤ pc.nds.length := by
    rw [hm.2.1, ch.hlen]; have := ch.hΦ; wr_omega
  exact ⟨hcyc, by have := ch.hi₁; wr_omega, hm.2.2.1 ▸ ch.hi₁, hm.2.2.2 ▸ ch.hi₂,
    hΦ_lt, hbdry_lt, hF_le, hotn_len, hotn_lt, hside_len, hnds_ge2⟩

theorem lcRun_nodup_faceLabs_length_le_F {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (hΩ : M.faceLabs f = Ω.map some) (hΩnd : Ω.Nodup) : Ω.length ≤ M.F := by
  have hnd_labs : ((M.faceFlags f).map M.lab).Nodup := by
    change (M.faceLabs f).Nodup
    rw [hΩ]
    exact hΩnd.map (Option.some_injective ℕ)
  have hnd : (M.faceFlags f).Nodup := List.Nodup.of_map M.lab hnd_labs
  have hle : (M.faceFlags f).length ≤ Fintype.card (Fin M.F) := hnd.length_le_card
  have hlen : (M.faceFlags f).length = Ω.length := by
    have := congrArg List.length hΩ
    simpa [NodeMap.faceLabs] using this
  simpa [hlen] using hle

theorem lcRun_map_isCycle_length_le_F {M : Map} {C : List (Fin M.F)} (hC : M.IsCycle C) :
    C.length ≤ M.F := by
  have hnd : C.Nodup := List.nodup_iff_injective_getElem.mpr fun i j hij => by
    by_contra hne
    dsimp only at hij
    exact hC.2.2.1 i j hne (by simp only [Fin.getElem_fin]; rw [hij]; exact M.sameEdge_refl _)
  have hle : C.length ≤ Fintype.card (Fin M.F) := hnd.length_le_card
  simpa using hle

theorem lcRun_nodup_subset_length_le {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  calc l₁.length = l₁.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ l₂.toFinset.card := Finset.card_le_card (fun x hx =>
        List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
    _ ≤ l₂.length := List.toFinset_card_le l₂

theorem lcRun_midPath_edges_le (radX : Path) (ax bx : ℕ) (mid : Path) (radY : Path) (ay by_ : ℕ)
    (hax : ax ≤ bx) (hbx : bx ≤ radX.edges.length) (hay : ay ≤ by_) (hby : by_ ≤ radY.edges.length) :
    (lcMidPath radX ax bx mid radY ay by_).edges.length ≤
      radX.edges.length + mid.edges.length + radY.edges.length := by
  simp only [lcMidPath, Path.append, Path.reverse, List.length_append, List.length_reverse,
    Path.subpath_edges_length]
  wr_omega

theorem lcRun_midPath_verts_pos (radX : Path) (ax bx : ℕ) (mid : Path) (radY : Path) (ay by_ : ℕ)
    (hmid : mid.edges.length + 1 = mid.verts.length) :
    1 ≤ (lcMidPath radX ax bx mid radY ay by_).verts.length ∧
    (lcMidPath radX ax bx mid radY ay by_).edges.length =
      (lcMidPath radX ax bx mid radY ay by_).verts.length - 1 := by
  simp only [lcMidPath, Path.append, Path.reverse, List.length_append, List.length_tail,
    List.length_reverse, Path.subpath_verts_length, Path.subpath_edges_length]
  wr_omega

theorem lcRun_gluePathsToCycle_lengths (segs : List Path)
    (h : ∀ P ∈ segs, 1 ≤ P.verts.length ∧ P.edges.length = P.verts.length - 1) :
    (gluePathsToCycle segs).edges.length = (gluePathsToCycle segs).verts.length ∧
    (gluePathsToCycle segs).verts.length = (segs.map fun P => P.edges.length).sum := by
  have h1 : (segs.flatMap fun P => P.verts.dropLast).length =
      (segs.map fun P => P.edges.length).sum := by
    induction segs with
    | nil => simp
    | cons P Ps ih =>
      have hP := h P List.mem_cons_self
      have hPs := ih (fun Q hQ => h Q (List.mem_cons_of_mem P hQ))
      simp only [List.flatMap_cons, List.length_append, List.length_dropLast, List.map_cons,
        List.sum_cons]
      wr_omega
  have h2 : (segs.flatMap fun P => P.edges).length =
      (segs.map fun P => P.edges.length).sum := by
    clear h h1
    induction segs with
    | nil => simp
    | cons P Ps ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
  unfold gluePathsToCycle
  dsimp only
  wr_omega

theorem lcRun_markListMask_getD_iff (N : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < N) :
    (markListMask N ls).getD i 0 = 1 ↔ i ∈ ls := by
  rw [List.getD_eq_getElem _ _ (by simp [markListMask, hi])]
  simp only [markListMask, List.getElem_map, List.getElem_range]
  split_ifs with h <;> simp [h]

theorem lcRun_ring4_bounds {G : Graph} {M_A M_R : NodeMap}
    {xR y1 x1 yR : ℕ} {Xb Yb inG1 inG2 inR inL w1n s1n w2n s2n : List ℕ}
    {S_sz : ℕ}
    (hMA_S : M_A.F ≤ S_sz) (hMR_S : M_R.F ≤ S_sz)
    (hΩc_le : Xb.length + inG1.length + Yb.length + inG2.length ≤ M_A.F)
    (hΛ_le : Xb.length + inR.length + Yb.length + inL.length ≤ M_R.F)
    (hw1_le : w1n.tail.dropLast.length ≤ M_A.F) (hs1_le : s1n.tail.dropLast.length ≤ M_R.F)
    (hw2_le : w2n.tail.dropLast.length ≤ M_A.F) (hs2_le : s2n.tail.dropLast.length ≤ M_R.F)
    (hc : xR < G.n ∧ y1 < G.n ∧ x1 < G.n ∧ yR < G.n)
    (hXb : ∀ v ∈ Xb, v < G.n) (hYb : ∀ v ∈ Yb, v < G.n)
    (hg1 : ∀ v ∈ inG1, v < G.n) (hg2 : ∀ v ∈ inG2, v < G.n)
    (hr : ∀ v ∈ inR, v < G.n) (hl : ∀ v ∈ inL, v < G.n)
    (hw1 : ∀ v ∈ w1n, v < G.n) (hs1 : ∀ v ∈ s1n, v < G.n)
    (hw2 : ∀ v ∈ w2n, v < G.n) (hs2 : ∀ v ∈ s2n, v < G.n)
    (hXpos : 0 < Xb.length) (hYpos : 0 < Yb.length) :
    let rIn : CrossRing4ListsInput :=
      ⟨xR, y1, x1, yR, Xb, Yb, inG1, inG2, inR, inL, w1n, s1n, w2n, s2n, 20 * S_sz⟩
    (lcCrossRing4Edges rIn).flatten.length ≤ 20 * S_sz ∧
    (∀ c ∈ lcCrossRing4Corners rIn, c < G.n) ∧
    (∀ u ∈ (lcCrossRing4Edges rIn).flatten, u < G.n) := by
  intro rIn
  have hslX : ∀ lo hi, (lcSlice Xb lo hi).length ≤ Xb.length := fun lo hi =>
    lcRun_slice_length_le Xb lo hi
  have hslY : ∀ lo hi, (lcSlice Yb lo hi).length ≤ Yb.length := fun lo hi =>
    lcRun_slice_length_le Yb lo hi
  refine ⟨?_, ?_, ?_⟩
  · unfold lcCrossRing4Edges
    dsimp only [rIn]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      List.length_reverse]
    have h1 := hslY (min (Yb.idxOf (w1n.getD 0 0)) (Yb.idxOf (s1n.getLastD 0)) + 1) (Yb.idxOf (w1n.getD 0 0) + 1)
    have h2 := hslX (Xb.idxOf (w1n.getLastD 0)) (max (Xb.idxOf (w1n.getLastD 0)) (Xb.idxOf (s2n.getLastD 0)))
    have h3 := hslX (min (Xb.idxOf (w2n.getD 0 0)) (Xb.idxOf (s1n.getD 0 0)) + 1) (Xb.idxOf (s1n.getD 0 0) + 1)
    have h4 := hslY (min (Yb.idxOf (w1n.getD 0 0)) (Yb.idxOf (s1n.getLastD 0)) + 1) (Yb.idxOf (s1n.getLastD 0) + 1)
    have h5 := hslX (min (Xb.idxOf (w2n.getD 0 0)) (Xb.idxOf (s1n.getD 0 0)) + 1) (Xb.idxOf (w2n.getD 0 0) + 1)
    have h6 := hslY (Yb.idxOf (w2n.getLastD 0)) (max (Yb.idxOf (w2n.getLastD 0)) (Yb.idxOf (s2n.getD 0 0)))
    have h7 := hslX (Xb.idxOf (s2n.getLastD 0)) (max (Xb.idxOf (w1n.getLastD 0)) (Xb.idxOf (s2n.getLastD 0)))
    have h8 := hslY (Yb.idxOf (s2n.getD 0 0)) (max (Yb.idxOf (w2n.getLastD 0)) (Yb.idxOf (s2n.getD 0 0)))
    have h9 := hslX (max (Xb.idxOf (w1n.getLastD 0)) (Xb.idxOf (s2n.getLastD 0)) + 1) (Xb.length - 1)
    have h10 := hslY 1 (min (Yb.idxOf (w1n.getD 0 0)) (Yb.idxOf (s1n.getLastD 0)))
    have h11 := hslX 1 (min (Xb.idxOf (w2n.getD 0 0)) (Xb.idxOf (s1n.getD 0 0)))
    have h12 := hslY (max (Yb.idxOf (w2n.getLastD 0)) (Yb.idxOf (s2n.getD 0 0)) + 1) (Yb.length - 1)
    wr_omega
  · intro c hc_mem
    unfold lcCrossRing4Corners at hc_mem
    dsimp only [rIn] at hc_mem
    have hgetX : ∀ i, Xb.getD i 0 < G.n := fun i => by
      by_cases hi : i < Xb.length
      · rw [List.getD_eq_getElem _ _ hi]; exact hXb _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
        have := hXb _ (List.getElem_mem hXpos); wr_omega
    have hgetY : ∀ i, Yb.getD i 0 < G.n := fun i => by
      by_cases hi : i < Yb.length
      · rw [List.getD_eq_getElem _ _ hi]; exact hYb _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
        have := hYb _ (List.getElem_mem hYpos); wr_omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_mem
    rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
    · exact hgetX _
    · exact hgetY _
    · exact hgetX _
    · exact hgetY _
  · intro u hu
    unfold lcCrossRing4Edges at hu
    dsimp only [rIn] at hu
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
      List.mem_reverse] at hu
    rcases hu with h | h | h | h | ((h | h) | h) | ((h | h) | h) | ((h | h) | h) | ((h | h) | h) |
      h | h | h | h
    · exact hg1 u h
    · exact hl u h
    · exact hg2 u h
    · exact hr u h
    · exact hYb u (lcRun_slice_mem h)
    · exact hw1 u (lcRun_tail_dropLast_mem h)
    · exact hXb u (lcRun_slice_mem h)
    · exact hXb u (lcRun_slice_mem h)
    · exact hs1 u (lcRun_tail_dropLast_mem h)
    · exact hYb u (lcRun_slice_mem h)
    · exact hXb u (lcRun_slice_mem h)
    · exact hw2 u (lcRun_tail_dropLast_mem h)
    · exact hYb u (lcRun_slice_mem h)
    · exact hXb u (lcRun_slice_mem h)
    · exact hs2 u (lcRun_tail_dropLast_mem h)
    · exact hYb u (lcRun_slice_mem h)
    · exact hXb u (lcRun_slice_mem h)
    · exact hYb u (lcRun_slice_mem h)
    · exact hXb u (lcRun_slice_mem h)
    · exact hYb u (lcRun_slice_mem h)

theorem lcRun_side_eq_of_isFaceSideArray {M : NodeMap} (hM : M.IsValid)
    (Γ : List ℕ) {fOpen : ℕ} (hfO : fOpen < M.F) {side : List ℕ}
    (hside : IsFaceSideArray M.F (mapT0Table M.toMap) (mapT1Table M.toMap)
      (mapT2Table M.toMap) (cycleMarkArray M.toMap (lcFlagsFin M Γ)) fOpen side) :
    side = lcSideMaskDet M.toMap (lcFlagsFin M Γ) ⟨fOpen, hfO⟩ := by
  have hL : side.length = M.F := hside.1
  have h01 : ∀ z < M.F, side.getD z 0 = 0 ∨ side.getD z 0 = 1 := hside.2.1
  have hiff : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔
      M.toMap.SameFaceSide (lcFlagsFin M Γ) ⟨fOpen, hfO⟩ z :=
    isFaceSideArray_iff_sameFaceSide hM.1 (lcFlagsFin M Γ) ⟨fOpen, hfO⟩
      (fun z => mapT0Table_getD M.toMap z) (fun z => mapT1Table_getD M.toMap z)
      (fun z => mapT2Table_getD M.toMap z)
      (fun z => ((cycleMarkArray_spec hM.1 (lcFlagsFin M Γ)).2 z).1) hside
  exact lcSideMaskDet_of_scan hL hiff h01

theorem lcRun_refineDet_chords (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) :
    let rf := letterCrossRefineDet cr rc2
    rf.chordA = lcRefineChordFn cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length ∧
    rf.chordR = lcRefineChordFn rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length :=
  ⟨rfl, rfl⟩

theorem lcRun_cycle_edges_lt {G : Graph} {C : Cycle} (hC : C.IsCycleIn G) :
    ∀ e ∈ C.edges, e < G.m := fun e he => by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  exact (hC.2.2.2.2.2 ⟨j, hj⟩).1

theorem lcRun_refineChordTab_transport {M0 M' M'' : NodeMap} {cs cs' : List Cell}
    (hM : M' = M'') (hcs_eq : cs = cs')
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M0.F, M0.AppearsAround ⟨c.face, h⟩ c.ports)
    (refs : ∀ k : Fin cs'.length, CellRefinement M'' cs'[k])
    (hF_le : M0.F ≤ M'.F) (hF_pos : 0 < M'.F)
    (hchord : ∀ k : Fin cs'.length, ∀ a ∈ cs'[k].ports, ∀ b ∈ cs'[k].ports, a ≠ b →
      lcRefineChordFn M0.F M' cs cs.length k.1 a b = ((refs k).chord a b).1) :
    let ch := lcRefineChordTabDet M0.F M' cs cs.length
    (∀ k < cs.length, ∀ s, 4 ≤ s → s < 10 → ch.getD (10 * k + s) 0 < M'.F) ∧
    (∀ k < cs.length, ∀ a ∈ (cs.getD k emptyCell).ports,
      ∀ b ∈ (cs.getD k emptyCell).ports, a ≠ b →
      chordLookup10 ch k a b = lcRefineChordFn M0.F M' cs cs.length k a b ∧
      lcRefineChordFn M0.F M' cs cs.length k a b < M'.F) := by
  subst hM hcs_eq
  have h := lcRun_refineChordTab_slots_and_lookup hcs refs hF_le hF_pos hchord
  refine ⟨h.1, fun k hk a ha b hb hab => ?_⟩
  rw [List.getD_eq_getElem _ _ hk] at ha hb
  exact ⟨h.2 ⟨k, hk⟩ a ha b hb hab, by rw [hchord ⟨k, hk⟩ a ha b hb hab]; exact ((refs ⟨k, hk⟩).chord a b).2⟩

theorem lcRun_traceA_congr {idx : Lemma107Idx} {hn10 : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    {cc : LetterCrossCropCert idx hn10 hs hc_room hK} {st : LetterCrossStripOut}
    {sc : LetterCrossStripCert idx hn10 hs hc_room hK cc st}
    {rc : LetterCrossRectCert idx hn10 hs hc_room hK cc st sc}
    {rfc : LetterCrossRefineCert idx hn10 hs hc_room hK cc st sc rc}
    (cr : LetterCrossCropDet) (rf : LetterCrossRefineDet)
    (hM_A : rf.M_A = rfc.msA.M'.toNodeMap)
    (houterCells_eq : cr.outerCells = sc.ext.rc.outerCells)
    (hchA_lookup :
      let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
      ∀ k < cr.outerCells.length, ∀ a ∈ (cr.outerCells.getD k emptyCell).ports,
        ∀ b ∈ (cr.outerCells.getD k emptyCell).ports, a ≠ b →
        chordLookup10 chA k a b = rf.chordA k a b ∧ rf.chordA k a b < rf.M_A.F)
    {Q : Path} (hQ : Q.IsPathIn idx.S.graph {v | v < idx.S.graph.n} {e | e < idx.S.graph.m})
    (hQ_edges : ∀ e ∈ Q.edges, ∃ c ∈ sc.ext.rc.outerCells, e ∈ c.edges) :
    let G := idx.S.graph
    let inA := lcNodeMaskDet rf.M_A G.n; let ecA := lcEdgeCellTabDet cr.outerCells G.m
    let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
    tracePathDet Q (fun v => decide (inA.getD v 0 ≠ 0))
      (fun e => ecA.getD e 0) (chordLookup10 chA) =
    tracePathDet Q (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA := by
  have hCA := letterAnnulus_cells sc.ext.rc rfc.msA
  refine lcRun_tracePathDet_chord_congr (M := rf.M_A) (cs := cr.outerCells)
    (hcells_edges := fun c hc e he => hCA.1 c (houterCells_eq ▸ hc) e he)
    (hcells_edisj := fun i j hij e hei hej => by
      have hi' : i.1 < sc.ext.rc.outerCells.length := houterCells_eq ▸ i.2
      have hj' : j.1 < sc.ext.rc.outerCells.length := houterCells_eq ▸ j.2
      have hei' : e ∈ (sc.ext.rc.outerCells[i.1]'hi').edges := by simpa [houterCells_eq] using hei
      have hej' : e ∈ (sc.ext.rc.outerCells[j.1]'hj').edges := by simpa [houterCells_eq] using hej
      obtain ⟨k, _, huniq⟩ := hCA.2.1 e ⟨_, List.getElem_mem hi', hei'⟩
      have h1 := huniq ⟨i.1, hi'⟩ hei'; have h2 := huniq ⟨j.1, hj'⟩ hej'
      exact hij (Fin.ext (Fin.mk.inj (h1.trans h2.symm))))
    (hcells_np := fun c hc v hv hn => hCA.2.2.1 c (houterCells_eq ▸ hc) v hv (hM_A ▸ hn))
    (hcells_sh := fun i j hij v hvi hvj => by
      rw [hM_A]
      have hi' : i.1 < sc.ext.rc.outerCells.length := houterCells_eq ▸ i.2
      have hj' : j.1 < sc.ext.rc.outerCells.length := houterCells_eq ▸ j.2
      have hne : (⟨i.1, hi'⟩ : Fin _) ≠ ⟨j.1, hj'⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
      have hvi' : v ∈ (sc.ext.rc.outerCells[i.1]'hi').verts := by simpa [houterCells_eq] using hvi
      have hvj' : v ∈ (sc.ext.rc.outerCells[j.1]'hj').verts := by simpa [houterCells_eq] using hvj
      exact hCA.2.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne v hvi' hvj')
    (hQ := hQ) (hQ_edges := fun e he => by rw [houterCells_eq]; exact hQ_edges e he)
    (hch := fun k a ha b hb hab => by
      have ha' : a ∈ (cr.outerCells.getD k.1 emptyCell).ports := by
        rw [List.getD_eq_getElem _ _ k.2]; exact ha
      have hb' : b ∈ (cr.outerCells.getD k.1 emptyCell).ports := by
        rw [List.getD_eq_getElem _ _ k.2]; exact hb
      exact (hchA_lookup k.1 k.2 a ha' b hb' hab).1)

theorem lcRun_traceR_congr {idx : Lemma107Idx} {hn10 : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    {cc : LetterCrossCropCert idx hn10 hs hc_room hK} {st : LetterCrossStripOut}
    {sc : LetterCrossStripCert idx hn10 hs hc_room hK cc st}
    {rc : LetterCrossRectCert idx hn10 hs hc_room hK cc st sc}
    {rfc : LetterCrossRefineCert idx hn10 hs hc_room hK cc st sc rc}
    (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (hM_R : rf.M_R = rfc.msR.M'.toNodeMap)
    (hrcCells : rc2.rectCells = liftRectCells sc.ext.rc rc.prep.rect)
    (hchR_lookup :
      let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
      ∀ k < rc2.rectCells.length, ∀ a ∈ (rc2.rectCells.getD k emptyCell).ports,
        ∀ b ∈ (rc2.rectCells.getD k emptyCell).ports, a ≠ b →
        chordLookup10 chR k a b = rf.chordR k a b ∧ rf.chordR k a b < rf.M_R.F)
    {Q : Path} (hQ : Q.IsPathIn idx.S.graph {v | v < idx.S.graph.n} {e | e < idx.S.graph.m})
    (hQ_edges : ∀ e ∈ Q.edges, ∃ c ∈ liftRectCells sc.ext.rc rc.prep.rect, e ∈ c.edges) :
    let G := idx.S.graph
    let inR := lcNodeMaskDet rf.M_R G.n; let ecR := lcEdgeCellTabDet rc2.rectCells G.m
    let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
    tracePathDet Q (fun v => decide (inR.getD v 0 ≠ 0))
      (fun e => ecR.getD e 0) (chordLookup10 chR) =
    tracePathDet Q (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR := by
  have hCR := letterRect_cells sc.ext.rc rc.prep.rect rfc.msR
  refine lcRun_tracePathDet_chord_congr (M := rf.M_R) (cs := rc2.rectCells)
    (hcells_edges := fun c hc e he => hCR.1 c (hrcCells ▸ hc) e he)
    (hcells_edisj := fun i j hij e hei hej => by
      have hi' : i.1 < (liftRectCells sc.ext.rc rc.prep.rect).length := hrcCells ▸ i.2
      have hj' : j.1 < (liftRectCells sc.ext.rc rc.prep.rect).length := hrcCells ▸ j.2
      have hei' : e ∈ ((liftRectCells sc.ext.rc rc.prep.rect)[i.1]'hi').edges := by simpa [hrcCells] using hei
      have hej' : e ∈ ((liftRectCells sc.ext.rc rc.prep.rect)[j.1]'hj').edges := by simpa [hrcCells] using hej
      obtain ⟨k, _, huniq⟩ := hCR.2.1 e ⟨_, List.getElem_mem hi', hei'⟩
      have h1 := huniq ⟨i.1, hi'⟩ hei'; have h2 := huniq ⟨j.1, hj'⟩ hej'
      exact hij (Fin.ext (Fin.mk.inj (h1.trans h2.symm))))
    (hcells_np := fun c hc v hv hn => hCR.2.2.1 c (hrcCells ▸ hc) v hv (hM_R ▸ hn))
    (hcells_sh := fun i j hij v hvi hvj => by
      rw [hM_R]
      have hi' : i.1 < (liftRectCells sc.ext.rc rc.prep.rect).length := hrcCells ▸ i.2
      have hj' : j.1 < (liftRectCells sc.ext.rc rc.prep.rect).length := hrcCells ▸ j.2
      have hne : (⟨i.1, hi'⟩ : Fin _) ≠ ⟨j.1, hj'⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
      have hvi' : v ∈ ((liftRectCells sc.ext.rc rc.prep.rect)[i.1]'hi').verts := by simpa [hrcCells] using hvi
      have hvj' : v ∈ ((liftRectCells sc.ext.rc rc.prep.rect)[j.1]'hj').verts := by simpa [hrcCells] using hvj
      exact hCR.2.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne v hvi' hvj')
    (hQ := hQ) (hQ_edges := fun e he => by rw [hrcCells]; exact hQ_edges e he)
    (hch := fun k a ha b hb hab => by
      have ha' : a ∈ (rc2.rectCells.getD k.1 emptyCell).ports := by
        rw [List.getD_eq_getElem _ _ k.2]; exact ha
      have hb' : b ∈ (rc2.rectCells.getD k.1 emptyCell).ports := by
        rw [List.getD_eq_getElem _ _ k.2]; exact hb
      exact (hchR_lookup k.1 k.2 a ha' b hb' hab).1)

theorem lcRun_banks_fvar {idx : Lemma107Idx} {hn10 : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    {cc : LetterCrossCropCert idx hn10 hs hc_room hK} {st : LetterCrossStripOut}
    {sc : LetterCrossStripCert idx hn10 hs hc_room hK cc st}
    {rc : LetterCrossRectCert idx hn10 hs hc_room hK cc st sc}
    {rfc : LetterCrossRefineCert idx hn10 hs hc_room hK cc st sc rc}
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (sp : LetterCrossSphereDet)
    (hOmG_lt : ∀ v ∈ cr.Ω_g, v < idx.S.graph.n)
    (hΩ_g_eq : cr.Ω_g = rfc.toSetup.ext.rc.Ω_g)
    (hx0_inG2 : cr.x0 ∈ rfc.toSetup.prep.inG2)
    (hx1 : rc2.x1 = rfc.toSetup.ext.rc.emb.vEmb rfc.toSetup.prep.rect.x1)
    (hy1 : rc2.y1 = rfc.toSetup.ext.rc.emb.vEmb rfc.toSetup.prep.rect.y1)
    (hinX : rc2.inX = rfc.toSetup.prep.rect.inX.map rfc.toSetup.ext.rc.emb.vEmb)
    (hinY : rc2.inY = rfc.toSetup.prep.rect.inY.map rfc.toSetup.ext.rc.emb.vEmb)
    (hhole_lt : cr.hole_out < rf.M_A.F)
    (hΩc_su : sp.Ωc = rfc.toSetup.Ωc)
    (hXb : sp.Xb = [rc2.x1] ++ rc2.inX ++ [rc2.xR])
    (hYb : sp.Yb = [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR])
    (hinG1 : sp.inG1 = ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).drop
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1 + sp.Xb.length)).take
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 -
        ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1 + sp.Xb.length)))
    (hinG2 : sp.inG2 = ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).drop
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 + sp.Yb.length)) ++
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).take ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1)))
    (hΩc : sp.Ωc = sp.Xb ++ sp.inG1 ++ sp.Yb ++ sp.inG2)
    (hΛ : sp.Λ = sp.Xb ++ rc2.inR ++ sp.Yb.reverse ++ rc2.inL)
    (hfa_if : sp.fa = if h : cr.hole_out < rf.M_A.F then
      (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, h⟩).1 else 0) :
    let L_Ω := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)
    let a0 := L_Ω.idxOf rc2.x1; let b0 := L_Ω.idxOf rc2.y1
    a0 + (rc2.inX.length + 2) ≤ b0 ∧ b0 + (rc2.inY.length + 2) ≤ cr.Ω_g.length ∧
    cr.x0 < idx.S.graph.n ∧ rc2.x1 < idx.S.graph.n ∧ rc2.xR < idx.S.graph.n ∧
    rc2.y1 < idx.S.graph.n ∧ rc2.yR < idx.S.graph.n ∧
    sp.Xb = [rc2.x1] ++ rc2.inX ++ [rc2.xR] ∧
    sp.Yb = [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR] ∧
    sp.inG1 = (L_Ω.drop (a0 + sp.Xb.length)).take (b0 - (a0 + sp.Xb.length)) ∧
    sp.inG2 = (L_Ω.drop (b0 + sp.Yb.length)) ++ (L_Ω.take a0) ∧
    sp.Ωc = sp.Xb ++ sp.inG1 ++ sp.Yb ++ sp.inG2 ∧
    sp.Λ = sp.Xb ++ rc2.inR ++ sp.Yb.reverse ++ rc2.inL ∧
    sp.fa = (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, hhole_lt⟩).1 ∧
    sp.fa < rf.M_A.F := by
  let su := rfc.toSetup
  have hrot' : su.ext.rc.Ω_g.rotate su.prep.shift =
      (su.ext.rc.emb.vEmb su.prep.rect.x1 ::
        (su.prep.rect.inX.map su.ext.rc.emb.vEmb ++ [su.ext.rc.emb.vEmb su.prep.rect.xR])) ++
      su.prep.inG1 ++
      (su.ext.rc.emb.vEmb su.prep.rect.y1 ::
        (su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb ++ [su.ext.rc.emb.vEmb su.prep.rect.yR])) ++
      su.prep.inG2 := by simpa [List.append_assoc] using su.prep.hrot
  obtain ⟨hab, hb_le⟩ := lcRun_rotate_split_bounds su.ext.rc.hΩ_nd hrot' hx0_inG2
  have hlenX : (su.prep.rect.inX.map su.ext.rc.emb.vEmb ++ [su.ext.rc.emb.vEmb su.prep.rect.xR]).length =
      rc2.inX.length + 1 := by
    have : rc2.inX = su.prep.rect.inX.map su.ext.rc.emb.vEmb := hinX
    rw [this]; simp
  have hlenY : (su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb ++ [su.ext.rc.emb.vEmb su.prep.rect.yR]).length =
      rc2.inY.length + 1 := by
    have : rc2.inY = su.prep.rect.inY.map su.ext.rc.emb.vEmb := hinY
    rw [this]; simp
  have hΩc_sub : ∀ v ∈ sp.Ωc, v < idx.S.graph.n := fun v hv => by
    have hv' : v ∈ su.Ωc := hΩc_su ▸ hv
    have hv_g : v ∈ cr.Ω_g := by rw [hΩ_g_eq]; exact su.mem_Ωc.mp hv'
    exact hOmG_lt v hv_g
  have hfa_eq : sp.fa = (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, hhole_lt⟩).1 := by
    rw [hfa_if, dite_eq_left hhole_lt]
  have hfa_lt : sp.fa < rf.M_A.F := by
    rw [hfa_eq]; exact (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, hhole_lt⟩).2
  have h1 : (cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1 + (rc2.inX.length + 2) ≤
      (cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 := by
    rw [hΩ_g_eq, hx1, hy1]; dsimp only [su] at hab hlenX; wr_omega
  have h2 : (cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 + (rc2.inY.length + 2) ≤
      cr.Ω_g.length := by
    rw [hΩ_g_eq, hy1]; dsimp only [su] at hb_le hlenY; wr_omega
  exact ⟨h1, h2,
    hΩc_sub _ (by rw [hΩc_su, su.Ωc_eq]; exact List.mem_append_right _ hx0_inG2),
    hΩc_sub _ (by rw [hΩc, hXb]; simp),
    hΩc_sub _ (by rw [hΩc, hXb]; simp),
    hΩc_sub _ (by rw [hΩc, hYb]; simp),
    hΩc_sub _ (by rw [hΩc, hYb]; simp),
    hXb, hYb, hinG1, hinG2, hΩc, hΛ, hfa_eq, hfa_lt⟩

end

end MinorDecomp
