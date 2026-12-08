module

public import MinorDecomp.Nest.L107ChildCylCoreMod1
public import MinorDecomp.Nest.L107ChildPrepAlgo2
import MinorDecomp.Nest.L107ChildCylStage3
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 3 Sub-Module of `l107ChildCylCore` (`L107ChildCylCoreMod3`)

Packages Stage 3 (`"l107ChildCylStage3"`) together with its Stage 3-specific callees down to
leaf procedures (`l107ChildRayEndsAndInner`, `l107FindRayEnds`, `l107FindOneRayEnd`,
`l107BuildOneInnerMask`, `l107InitInnerRow`, `l107ScanSurvInnerRow`, `l107MarkMappedSlice`,
`l107ZeroBlock`) into a deterministic `WordRAM.Module String`.

Reuses `"l107c:copySlice"`, `"l107c:markCycleFlags"`, and `"l107c:traceSideScan"` from
`l107ChildCylCoreMod1`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

@[expose] public section

/-- Stage 3 sub-module of `l107ChildCylCore`: Stage 3 and its non-shared callees (9 procedures). -/
def l107ChildCylCoreMod3 : Module String :=
  ⟨[("l107c:findOneRayEnd", fun _ => l107FindOneRayEnd),
    ("l107c:findRayEnds", fun i => l107FindRayEnds (i "l107c:findOneRayEnd")),
    ("l107c:initInnerRow", fun _ => l107InitInnerRow),
    ("l107c:markMappedSlice", fun _ => l107MarkMappedSlice),
    ("l107c:scanSurvInnerRow", fun i => l107ScanSurvInnerRow (i "l107c:markMappedSlice")),
    ("l107c:zeroBlock", fun _ => l107ZeroBlock),
    ("l107c:buildOneInnerMask", fun i => l107BuildOneInnerMask
      (i "l107c:copySlice") (i "l107c:markCycleFlags") (i "l107c:traceSideScan")
      (i "l107c:initInnerRow") (i "l107c:scanSurvInnerRow") (i "l107c:zeroBlock")),
    ("l107c:rayEndsAndInner", fun i => l107ChildRayEndsAndInner
      (i "l107c:findRayEnds") (i "l107c:copySlice") (i "l107c:buildOneInnerMask")),
    ("l107ChildCylStage3", fun i => l107ChildCylStage3 (i "l107c:rayEndsAndInner"))]⟩

/-- Procedure names in `l107ChildCylCoreMod3`. -/
def l107ChildCylCoreMod3Names : List String :=
  ["l107c:findOneRayEnd", "l107c:findRayEnds", "l107c:initInnerRow", "l107c:markMappedSlice",
   "l107c:scanSurvInnerRow", "l107c:zeroBlock", "l107c:buildOneInnerMask",
   "l107c:rayEndsAndInner", "l107ChildCylStage3"]

end

public section

theorem l107ChildCylCoreMod3_names_nodup : l107ChildCylCoreMod3.names.Nodup :=
  nodup_of_check (by decide)

theorem l107ChildCylCoreMod3_noRand : l107ChildCylCoreMod3.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- In every placement of `l107ChildCylCoreMod1` and `l107ChildCylCoreMod3`,
`"l107ChildCylStage3"` meets `l107ChildCylStage3Spec w` with cost `l107ChildCylStage3Cost`. -/
theorem l107ChildCylCoreMod3_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h1 : l107ChildCylCoreMod1.Placed p idx)
    (h3 : l107ChildCylCoreMod3.Placed p idx) :
    Meets w p (idx "l107ChildCylStage3") ((l107ChildCylStage3Spec w).withCost fun s _ =>
      l107ChildCylStage3Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length) := by
  by_cases hw2 : 2 < 2 ^ w
  · have hw1 : 1 < 2 ^ w := by wr_omega
    have hCopy := l107ChildCylCoreMod1_copySlice_meets (w := w) h1
    have hMark := l107ChildCylCoreMod1_markCycleFlags_meets hw2 h1
    have hScan := l107ChildCylCoreMod1_traceSideScan_meets hw1 h1
    have hFindOne := l107FindOneRayEnd_meets (w := w)
      (h3.get (n := "l107c:findOneRayEnd") (by simp [l107ChildCylCoreMod3]; rfl))
    have hFindRays := l107FindRayEnds_meets
      (h3.get (n := "l107c:findRayEnds") (by simp [l107ChildCylCoreMod3]; rfl)) hFindOne
    have hInitRow := l107InitInnerRow_meets (w := w)
      (h3.get (n := "l107c:initInnerRow") (by simp [l107ChildCylCoreMod3]; rfl))
    have hMarkMap := l107MarkMappedSlice_meets (w := w)
      (h3.get (n := "l107c:markMappedSlice") (by simp [l107ChildCylCoreMod3]; rfl))
    have hScanRow := l107ScanSurvInnerRow_meets
      (h3.get (n := "l107c:scanSurvInnerRow") (by simp [l107ChildCylCoreMod3]; rfl)) hMarkMap
    have hZero := l107ZeroBlock_meets (w := w)
      (h3.get (n := "l107c:zeroBlock") (by simp [l107ChildCylCoreMod3]; rfl))
    have hOneInner := l107BuildOneInnerMask_meets
      (h3.get (n := "l107c:buildOneInnerMask") (by simp [l107ChildCylCoreMod3]; rfl))
      hCopy hMark hScan hInitRow hScanRow hZero
    have hRayInner := l107ChildRayEndsAndInner_meets
      (h3.get (n := "l107c:rayEndsAndInner") (by simp [l107ChildCylCoreMod3]; rfl))
      hFindRays hCopy hOneInner
    exact l107ChildCylStage3_meets
      (h3.get (n := "l107ChildCylStage3") (by simp [l107ChildCylCoreMod3]; rfl)) hRayInner
  · refine ⟨_, h3.get (n := "l107ChildCylStage3") (by simp [l107ChildCylCoreMod3]; rfl),
      fun s args => ?_⟩
    dsimp only [Spec.withCost, l107ChildCylStage3Spec]
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    refine Tri.exists_pre fun _ => Tri.exists_pre fun _ => Tri.exists_pre fun _ =>
      Tri.exists_pre fun _ => Tri.exists_pre fun _ => Tri.exists_pre fun _ =>
      Tri.exists_pre fun _ => ?_
    refine (Tri.pure_pre (P := fun _ => ⊤) (Q := fun o _ =>
        ((l107ChildCylStage3Spec w).withCost fun s _ =>
          l107ChildCylStage3Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
            (s.d.sph s.o).words.length).post s args o.value)
        (fun h : 2 < 2 ^ w => absurd h hw2)).conseq (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [mul_assoc]
    exact Assn.pure_mul_le.mpr fun _ => Assn.pure_mul_le.mpr fun h =>
      Assn.le_pure_mul h.2.1 le_top

end

end MinorDecomp
