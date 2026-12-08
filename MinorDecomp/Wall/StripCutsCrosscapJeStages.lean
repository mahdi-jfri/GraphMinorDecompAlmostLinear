module

public import MinorDecomp.Wall.FlatTransAlgoJumpElimStages
public import MinorDecomp.Wall.StripCutsCrosscapPrep
public import MinorDecomp.Wall.StripCutsCrosscapJePre
public import MinorDecomp.Wall.StripCutsCrosscapJePost
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap specs for `flatJumpElimStage1` and `flatJumpElimStage2`

Proves that the existing Word-RAM procedures `flatJumpElimStage1` and `flatJumpElimStage2`
(from `FlatTransAlgoJumpElimStages.lean`) also satisfy the two-stage jump-elimination
contracts for crosscap transactions (`CrosscapOrthTransData`), reusing all existing memory
layouts and cost functions verbatim.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Input record for crosscap two-pass jump elimination. -/
structure CcFlatJumpElimInput extends CcFlatPrepInput where
  p : ℕ
  w' : ℕ
  M_CI0 : List ℕ

/-- Bundled graph-theoretic preconditions of crosscap `flatJumpElim` (opaque `structure` so
`isDefEq` never unfolds `TracedMap`/`CrosscapOrthTransData` when matching `< 2 ^ w` side conditions). -/
structure CcFlatJePre (x : CcFlatJumpElimInput) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    x.S.IsValid ∧ x.R.IsCylindrical ∧ IsCrosscapWithSegments x.S x.P x.X x.Y ∧
      5 ≤ x.p ∧ 2 ≤ x.w' ∧ x.p < x.s ∧
      97 * x.p ^ 3 * (x.w' + 40) ≤ x.P.paths.length ∧
      (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
      x.M_CI0.length = x.S.graph.n ∧
      (∀ v < x.S.graph.n, x.M_CI0.getD v 0 ≠ 0 ↔ v ∈ CI0.verts)

/-- Bundled Stage 1→2 pure postcondition (Pass 1 forest guarantees) for crosscap. -/
structure CcFlatJeStage1Post (x : CcFlatJumpElimInput)
    (next1 : FlatForestState (inducedGraph x.S.graph x.M_CI0) x.P.paths.length)
    (mask1 : List ℕ) : Prop where
  holds : FlatJeStage1PostBody x.S.graph x.M_CI0 x.P.paths.length x.p
    x.D.innerHVerts x.D.ccStripInnerColumnLabels next1 mask1

/-- Bundled final pure postcondition of crosscap `flatJumpElim`. -/
structure CcFlatJeFinalPost (x : CcFlatJumpElimInput) (M_Z starts : List ℕ)
    (𝒴 : Finset (Fin x.P.paths.length)) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    FlatJeFinalPostBody x.S.graph CI0.verts x.P.paths.length x.p x.w'
      x.D.innerHVerts x.D.pO M_Z starts 𝒴

/-! ### Stage 1 spec and proof -/

/-- Bundled word-size fit conditions for Stage 1 (crosscap). -/
abbrev CcFlatJeStage1Fit (w : ℕ) (x : CcFlatJumpElimInput) :=
  FlatJeStage1CoreFit w x.S.graph x.P x.X (x.C ⟨0, x.hs⟩).verts

def ccStripJumpElimStage1Spec (w : ℕ) : Spec CcFlatJumpElimInput where
  pre := fun x =>
    (flatJumpElimStage1CoreSpec w x.S.graph x.P x.X (x.C ⟨0, x.hs⟩).verts x.M_CI0
      (Transaction.encode ⟨List.ofFn x.D.pO⟩) x.D.ccStripInnerColumnLabels
      (CcFlatJePre x) (CcFlatJeStage1Post x)).pre ()
  post := fun x =>
    (flatJumpElimStage1CoreSpec w x.S.graph x.P x.X (x.C ⟨0, x.hs⟩).verts x.M_CI0
      (Transaction.encode ⟨List.ofFn x.D.pO⟩) x.D.ccStripInnerColumnLabels
      (CcFlatJePre x) (CcFlatJeStage1Post x)).post ()

theorem ccStripJumpElimStage1_meets {w : ℕ} {prog : Program}
    {f prepP forestPassP diffP survMapP remapP : ℕ}
    (hp : prog.procs[f]? = some (flatJumpElimStage1 prepP forestPassP diffP survMapP remapP))
    (hprep : Meets w prog prepP ((ccStripPrepareInnerLabelsSpec w).withCost fun x _ =>
      flatPrepCost x.S.graph.n x.X.length (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length))
    (hforestPass : ∀ (G : Graph) (cols q : ℕ) (origLab M_U : List ℕ)
      (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)),
      Meets w prog forestPassP ((flatRunForestPassSpec w G cols q origLab M_U parts 𝒜).withCost fun _ _ =>
        flatForestPassCost q G.n G.m))
    (hdiff : Meets w prog diffP ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hsurv : Meets w prog survMapP ((flatSurvColMapSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hremap : Meets w prog remapP ((flatRemapLabelsSpec w).withCost fun x _ => 65 * x.1.length + 40)) :
    Meets w prog f ((ccStripJumpElimStage1Spec w).withCost fun x _ =>
      flatJumpElimStage1Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length) := by
  refine ⟨_, hp, fun x args => ?_⟩
  let r0 : Fin x.s := ⟨0, x.hs⟩
  have hprep' : Meets w prog prepP
      ((flatJePrepCallSpec w x.S.graph.n x.P x.X (x.C r0).verts
        (Transaction.encode ⟨List.ofFn x.D.pO⟩) x.D.ccStripInnerColumnLabels (CcFlatJePre x)).withCost
        fun _ _ => flatPrepCost x.S.graph.n x.X.length (x.C r0).verts.length x.P.encode.length) :=
    flatJe_meets_unit_of x.toCcFlatPrepInput
      (fun a => by
        dsimp only [Spec.withCost, flatJePrepCallSpec, ccStripPrepareInnerLabelsSpec, r0]
        refine Assn.mul_le_mul_of_le (iSup_le fun tx => iSup_le fun xPtr => iSup_le fun r0Ptr =>
          iSup_le fun labOut => iSup_le fun hp => Assn.le_iSup_of tx (Assn.le_iSup_of xPtr
            (Assn.le_iSup_of r0Ptr (Assn.le_iSup_of labOut (Assn.le_iSup_of hp ?_))))) le_rfl
        repeat refine Assn.mul_le_mul_of_le ?_ le_rfl
        exact flatJe_pure_mono fun ⟨ha, hPre, hfit⟩ => by
          obtain ⟨hS, _, hcc, hp5, hw'2, _, hord, _, _, _⟩ := hPre.holds
          have hp3 : x.p ^ 3 = x.p * x.p * x.p := by simp [pow_succ]
          have hp3_pos : 125 ≤ x.p ^ 3 := by wr_nlinarith
          have hpw3 : 3 ≤ x.P.paths.length := by
            have : 97 * x.p ^ 3 * 1 ≤ 97 * x.p ^ 3 * (x.w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
            wr_omega
          exact ⟨ha, ⟨hS, hcc⟩, hpw3, hfit⟩)
      (fun _ _ => le_rfl) hprep
  have hhyp : FlatJeStage1CoreHyp x.S.graph x.P x.M_CI0 x.D.ccStripInnerColumnLabels x.p x.w'
      x.D.innerHVerts (CcFlatJePre x) (CcFlatJeStage1Post x) :=
    ⟨fun hPre => by
        obtain ⟨hS, _, _, hp5, hw'2, _, hord, _, hMlen, _⟩ := hPre.holds
        exact ⟨hS.1, hp5, hw'2, hord, hMlen, x.D.ccStripInnerColumnLabels_length,
          fun v hv => x.D.ccStripInnerColumnLabels_le hv⟩,
      fun hPre hpw2 lab1 hlen hval => by
        obtain ⟨hS, hCyl, _, hp5, _, hps, _, hnoKp, _, hMCI0⟩ := hPre.holds
        exact ccStripPass1_pre hS hCyl x.D hp5 hps hpw2 hnoKp x.M_CI0 lab1 hMCI0 hlen hval,
      fun _ _ _ h => ⟨h⟩⟩
  exact flatJe_tri_of_unit_meets x args hp le_rfl (fun _ => le_rfl)
    (flatJumpElimStage1_meets_core hp hprep' hforestPass hdiff hsurv hremap hhyp)

/-! ### Stage 2 spec and proof -/

structure CcFlatJumpElimStage2Input extends CcFlatJumpElimInput where
  next1 : FlatForestState (inducedGraph S.graph M_CI0) P.paths.length
  mask1 : List ℕ

/-- Bundled word-size fit conditions for Stage 2 (crosscap). -/
abbrev CcFlatJeStage2Fit (w : ℕ) (x : CcFlatJumpElimStage2Input) :=
  FlatJeStage2CoreFit w x.S.graph x.P.paths.length x.p x.M_CI0 x.next1

def ccStripJumpElimStage2Spec (w : ℕ) : Spec CcFlatJumpElimStage2Input where
  pre := fun x =>
    (flatJumpElimStage2CoreSpec w x.S.graph x.P.paths.length x.p x.w'
      x.M_CI0 x.D.ccStripInnerColumnLabels x.next1 x.mask1
      (CcFlatJePre x.toCcFlatJumpElimInput) (CcFlatJeStage1Post x.toCcFlatJumpElimInput x.next1 x.mask1)
      (CcFlatJeFinalPost x.toCcFlatJumpElimInput)).pre ()
  post := fun x =>
    (flatJumpElimStage2CoreSpec w x.S.graph x.P.paths.length x.p x.w'
      x.M_CI0 x.D.ccStripInnerColumnLabels x.next1 x.mask1
      (CcFlatJePre x.toCcFlatJumpElimInput) (CcFlatJeStage1Post x.toCcFlatJumpElimInput x.next1 x.mask1)
      (CcFlatJeFinalPost x.toCcFlatJumpElimInput)).post ()

theorem ccStripJumpElimStage2_meets {w : ℕ} {prog : Program}
    {f forestPassP unionP diffP pass3P extractP : ℕ}
    (hp : prog.procs[f]? = some (flatJumpElimStage2 forestPassP unionP diffP pass3P extractP))
    (hforestPass : ∀ (G : Graph) (cols q : ℕ) (origLab M_U : List ℕ)
      (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)),
      Meets w prog forestPassP ((flatRunForestPassSpec w G cols q origLab M_U parts 𝒜).withCost fun _ _ =>
        flatForestPassCost q G.n G.m))
    (hunion : Meets w prog unionP ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hdiff : Meets w prog diffP ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hpass3 : ∀ G : Graph, Meets w prog pass3P ((flatRunPass3Spec w G).withCost fun x _ =>
      flatPass3Cost G.n G.m x.2.2.1.length))
    (hextract : Meets w prog extractP ((flatExtractCleanBlocksSpec w).withCost fun x _ =>
      (x.2.2.1 + x.2.2.2.1) * (30 * x.2.1 + 140) + 100)) :
    Meets w prog f ((ccStripJumpElimStage2Spec w).withCost fun x _ =>
      flatJumpElimStage2Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.w') := by
  refine ⟨_, hp, fun x args => ?_⟩
  let r0 : Fin x.s := ⟨0, x.hs⟩
  let CI0Verts := (x.T.closedInnerSubgraph x.arcChoice
    (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)).verts
  have hhyp : FlatJeStage2CoreHyp x.S.graph CI0Verts x.P.paths.length x.p x.w'
      x.M_CI0 x.D.ccStripInnerColumnLabels x.D.innerHVerts x.D.pO x.next1 x.mask1
      (CcFlatJePre x.toCcFlatJumpElimInput) (CcFlatJeStage1Post x.toCcFlatJumpElimInput x.next1 x.mask1)
      (CcFlatJeFinalPost x.toCcFlatJumpElimInput) :=
    ⟨fun hPre => by
        obtain ⟨hS, _, _, hp5, hw'2, _, hord, _, hMlen, hMCI0⟩ := hPre.holds
        exact ⟨hS.1, hp5, hw'2, hord, hMlen, hMCI0, x.D.ccStripInnerColumnLabels_length,
          fun v hv => x.D.ccStripInnerColumnLabels_le hv⟩,
      fun hPost1 => hPost1.holds,
      fun i j hne => Set.disjoint_left.mpr fun v hvi hvj => (cc_ft_innerHVerts_disj_col x.D i j hne v hvi).2 hvj,
      fun i v hv => cc_ft_innerHVerts_sub_CI0 x.D i v hv,
      fun hPre M_2 lab2 hM2_sub hw_sub2 f₁ hf₁_mono hf₁_map hkeep hlen hval => by
        obtain ⟨hS, hCyl, _, hp5, _, hps, _, hnoKp, _, _⟩ := hPre.holds
        exact ccStripPass2_pre hS hCyl x.D hp5 hps hnoKp M_2 x.next1.columns lab2 hM2_sub hw_sub2
          rfl f₁ hf₁_mono hf₁_map hkeep hlen hval,
      fun hPre hPost1 hpw_ge M_Z₁ M_2 hMZ1 hM2 w_sub hw_sub f₁ hf₁_mono hf₁_z hf₁_map hf₁_surj
          next₂ mask₂ hrep₂ hleaf₂ hmask₂Len hmask₂Set hcut₂Card hblk₂Card hhit₂
          M_Z₂ M_Z M_3 lab3 hMZ2 hMZ hM3 hlab3_len hlab3_val numComp L_comp N_comp hCO₃
          blockedAll hblkAll_fin => by
        obtain ⟨hS, hCyl, _, hp5, _, _, _, _, _, hMCI0⟩ := hPre.holds
        obtain ⟨hrep₁, hfamLeaf₁, hmask₁Len, hmask₁Set, hcut₁Card, hblk₁Card, hhit₁⟩ := hPost1.holds
        have hpw2 : 2 ≤ x.P.paths.length := by
          have _hp3 : x.p ^ 3 = x.p * x.p * x.p := by simp [pow_succ]
          wr_nlinarith
        have hw_sub2 : 2 ≤ w_sub := by
          have := flatSurvCount_add_blocked x.next1.columns x.P.paths.length
          wr_omega
        exact ccStripJumpElim_post hS hCyl x.D hp5 hpw_ge x.M_CI0 hMCI0
          x.next1 x.mask1 hrep₁ (hfamLeaf₁ hpw2) hmask₁Len hmask₁Set hcut₁Card hblk₁Card (hhit₁ hpw2)
          M_Z₁ hMZ1 M_2 hM2 w_sub hw_sub f₁ hf₁_mono hf₁_z hf₁_map hf₁_surj
          next₂ mask₂ hrep₂ (hleaf₂ hw_sub2) hmask₂Len hmask₂Set hcut₂Card hblk₂Card (hhit₂ hw_sub2)
          M_Z₂ hMZ2 M_Z hMZ M_3 hM3 lab3 hlab3_len hlab3_val
          numComp L_comp N_comp hCO₃ blockedAll hblkAll_fin,
      fun _ _ _ h => ⟨h⟩⟩
  exact flatJe_tri_of_unit_meets x args hp le_rfl (fun _ => le_rfl)
    (flatJumpElimStage2_meets_core hp hforestPass hunion hdiff hpass3 hextract hhyp)

end

end MinorDecomp.Wall
