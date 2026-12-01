module

public import MinorDecomp.Dyn.WramRefineGraftModStage2

/-!
# The outputs of Phase 3 behind one definition

The post of Phase 3 (`refGraftPhase3Spec`) names its outputs by fields of the models of
`RefGraftPhase3In` (`RefGraftPhase3In.stF`, `RefGraftPhase3In.bfs`, ...). `refGraftP3Res` puts
them behind one irreducible definition, and `refGraftPhase3_resSpec` states Phase 3 with it, so
that the steps after the call of Phase 3 in `refGraftStage3` see atoms that do not unfold.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

/-- The outputs of Phase 3 that the later stages read: the state after the weighted trees, the
work arrays of the search, the marks, the target leaves and the lists of the leaves. -/
structure RefGraftP3Res where
  /-- The state after the weighted trees are built. -/
  st : RefGraftLeafBuildState
  /-- The queue of the search. -/
  queue : List ℕ
  /-- The depths of the search. -/
  depS : List ℕ
  /-- The marks of the vertices. -/
  mapV : List ℕ
  /-- The target leaves. -/
  tl : List ℕ
  /-- The heads of the lists of the leaves. -/
  leafHead : List ℕ
  /-- The links of the lists of the leaves. -/
  leafNext : List ℕ
  /-- The counts of the leaves. -/
  leafCount : List ℕ

/-- The outputs of Phase 3 behind one irreducible definition, so that the steps after a call of
Phase 3 see atoms that do not unfold. -/
irreducible_def refGraftP3Res (d : RefGraftPhase3In) : RefGraftP3Res :=
  ⟨d.stF, d.bfs.2.1, d.bfs.2.2.1, d.mapV2, d.tl, d.grp.1, d.grp.2.1, d.grp.2.2⟩

/-- The field `st` of `refGraftP3Res`. -/
lemma refGraftP3Res_st (d : RefGraftPhase3In) : (refGraftP3Res d).st = d.stF := by
  rw [refGraftP3Res_def]

/-- The field `queue` of `refGraftP3Res`. -/
lemma refGraftP3Res_queue (d : RefGraftPhase3In) : (refGraftP3Res d).queue = d.bfs.2.1 := by
  rw [refGraftP3Res_def]

/-- The field `depS` of `refGraftP3Res`. -/
lemma refGraftP3Res_depS (d : RefGraftPhase3In) : (refGraftP3Res d).depS = d.bfs.2.2.1 := by
  rw [refGraftP3Res_def]

/-- The field `mapV` of `refGraftP3Res`. -/
lemma refGraftP3Res_mapV (d : RefGraftPhase3In) : (refGraftP3Res d).mapV = d.mapV2 := by
  rw [refGraftP3Res_def]

/-- The field `tl` of `refGraftP3Res`. -/
lemma refGraftP3Res_tl (d : RefGraftPhase3In) : (refGraftP3Res d).tl = d.tl := by
  rw [refGraftP3Res_def]

/-- The field `leafHead` of `refGraftP3Res`. -/
lemma refGraftP3Res_leafHead (d : RefGraftPhase3In) : (refGraftP3Res d).leafHead = d.grp.1 := by
  rw [refGraftP3Res_def]

/-- The field `leafNext` of `refGraftP3Res`. -/
lemma refGraftP3Res_leafNext (d : RefGraftPhase3In) :
    (refGraftP3Res d).leafNext = d.grp.2.1 := by
  rw [refGraftP3Res_def]

/-- The field `leafCount` of `refGraftP3Res`. -/
lemma refGraftP3Res_leafCount (d : RefGraftPhase3In) :
    (refGraftP3Res d).leafCount = d.grp.2.2 := by
  rw [refGraftP3Res_def]

/-- `refGraftPhase3Spec` with the outputs named by `refGraftP3Res`. -/
def refGraftPhase3ResSpec (ws : ℕ) : Spec RefGraftPhase3In where
  pre := (refGraftPhase3Spec ws).pre
  post := fun d args o =>
    ⨆ (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ) (pLocPar : ℕ)
      (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ) (pQueue : ℕ) (pDepS : ℕ)
      (pMapV : ℕ) (pIfaceLen : ℕ) (pIface : ℕ) (pTargetLeaf : ℕ) (pLeafHead : ℕ)
      (pLeafNext : ℕ) (pLeafCount : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ)
      (pOut3 : ℕ) (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ) (pBItems : ℕ) (pBRoots : ℕ),
      ⌜args = [d.mX, d.capX, d.localCap, d.BX, d.B, d.ms, d.rootX, d.numComps, d.nLog, d.nf0,
          d.cap, pXPar, pXLeft, pXRight, pXBL, pXBag, pLocPar, pLocLeft, pLocRight, pLocBL,
          pLocBag, pQueue, pDepS, pMapV, pIfaceLen, pIface, pTargetLeaf, pLeafHead, pLeafNext,
          pLeafCount, pUnitWeight, pUnitRoot, pLogTbl, pOut3, pBCount, pBOff, pBCur, pBItems,
          pBRoots] ∧
        o = (refGraftP3Res d).st.nextFree⌝ *
      Assn.list pXPar d.xPar * Assn.list pXLeft d.xLeft * Assn.list pXRight d.xRight *
      Assn.list pXBL d.xBL * Assn.list pXBag d.xBag *
      Assn.list pLocPar (refGraftP3Res d).st.locPar *
      Assn.list pLocLeft (refGraftP3Res d).st.locLeft *
      Assn.list pLocRight (refGraftP3Res d).st.locRight *
      Assn.list pLocBL (refGraftP3Res d).st.locBL *
      Assn.list pLocBag (refGraftP3Res d).st.locBag *
      Assn.list pQueue (refGraftP3Res d).queue * Assn.list pDepS (refGraftP3Res d).depS *
      Assn.list pMapV (refGraftP3Res d).mapV *
      Assn.list pIfaceLen d.ifaceLen * Assn.list pIface d.ifaceFlat *
      Assn.list pTargetLeaf (refGraftP3Res d).tl *
      Assn.list pLeafHead (refGraftP3Res d).leafHead *
      Assn.list pLeafNext (refGraftP3Res d).leafNext *
      Assn.list pLeafCount (refGraftP3Res d).leafCount * Assn.list pUnitWeight d.unitWeight *
      Assn.list pUnitRoot d.unitRoot * Assn.list pLogTbl (refGraftLogTblList d.nLog) *
      Assn.block pOut3 3 *
      Assn.list pBCount (refGraftP3Res d).st.bCount *
      Assn.list pBOff (refGraftP3Res d).st.bOff *
      Assn.list pBCur (refGraftP3Res d).st.bCur *
      Assn.list pBItems (refGraftP3Res d).st.bItems *
      Assn.list pBRoots (refGraftP3Res d).st.bRoots

/-- A procedure that meets `refGraftPhase3Spec` meets `refGraftPhase3ResSpec`: the posts are the
same once `refGraftP3Res` is unfolded. -/
theorem refGraftPhase3_resSpec {ws : ℕ} {prog : Program} {f : ℕ}
    {T : RefGraftPhase3In → List ℕ → ℕ}
    (h : Meets ws prog f ((refGraftPhase3Spec ws).withCost T)) :
    Meets ws prog f ((refGraftPhase3ResSpec ws).withCost T) :=
  refGraftMod_weaken h (fun _ _ => le_rfl) fun _ _ _ => by
    have e : refGraftP3Res = fun d : RefGraftPhase3In =>
        (⟨d.stF, d.bfs.2.1, d.bfs.2.2.1, d.mapV2, d.tl, d.grp.1, d.grp.2.1, d.grp.2.2⟩ :
          RefGraftP3Res) := funext refGraftP3Res_def
    unfold refGraftPhase3ResSpec
    rw [e]
    exact le_rfl

end MinorDecomp.Dyn
