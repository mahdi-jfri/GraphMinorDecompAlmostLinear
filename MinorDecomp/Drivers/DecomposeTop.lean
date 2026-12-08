module

public import MinorDecomp.Drivers.DecomposeMain
public import MinorDecomp.Drivers.DecomposeSmall
public import MinorDecomp.Wram.DepthRules
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Top-level entry procedure `decomposeTop` and full program linking for Theorem 2.1

This file defines procedure `0` (`decomposeTop`) of the Theorem 2.1 program `Decompose(G, H)`:
```
x := main(len)
if x { return x } else { y := small(len); return y }
```
It verifies `decomposeTop_meets` against `decomposeEntrySpec` using `decomposeMainSpec`
(`DecomposeMain.lean`) and `decomposeSmallSpec` (`DecomposeSmall.lean`), and links the complete
deterministic program `decomposeProg` combining `decomposeMod`, `smallMinorMod`,
`smallMinorCheckMod`, `growForestModules` (including `arrayMod`), `planarTargetModules`, and the
contract modules `mRM`, `mWT`, `mSp`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Planarity MinorDecomp.Wram
open scoped Classical

/-! ## Top-level entry procedure `decomposeTop` -/

/-- Procedure `0` of `Decompose(G, H)`: runs `decomposeMain`; if it returns `0` (the threshold
tests failed), delegates directly to `decomposeSmall`. -/
wram_def decomposeTop (mainP smallP : ℕ) (len) {
  x := mainP(len)
  if x {
    return x
  } else {
    y := smallP(len)
    return y
  }
}

/-- Combined step budget for `decomposeTop`: `decomposeMainTime` plus `decomposeSmallTime` only when
the threshold tests fail, plus constant dispatch overhead. -/
noncomputable def decomposeTopTime
    (E dF_wt : ℕ)
    (R L : List ℕ → ℕ)
    (θ_rm : ℕ × ℕ → ℕ) (T_rm T_frm : ℕ × ℕ → ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (T_fwt : ℕ → ℕ → ℕ)
    (θ_sp : List ℕ → ℕ) (T_fsp T_bsp : List ℕ → ℕ → ℕ)
    (splitTimeCoeff : ℕ) (H G : Graph) : ℕ :=
  decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp splitTimeCoeff H G +
    (if DecomposeThresholdFails θ_rm θ_wt θ_sp H G then decomposeSmallTime H.size G.size else 0) + 50

/-- Branch-aware output-length bound for `decomposeTop`, using `smallMinorFallbackSpace H.size G.size`
below the threshold and `decomposeMainOutBound` above it. -/
noncomputable def decomposeOutBound
    (R L : List ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ) (H G : Graph) : ℕ :=
  if DecomposeThresholdFails θ_rm θ_wt θ_sp H G then
    smallMinorFallbackSpace H.size G.size
  else
    decomposeMainOutBound R L θ_rm C_wt θ_wt θ_sp H G

/-- Word-size and scratch-size side condition for `decomposeTop_meets`. -/
def DecomposeTopFit (w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff : ℕ)
    (R : List ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ) (T_sp T_bsp : List ℕ → ℕ → ℕ)
    (H G : Graph) : Prop :=
  DecomposeMainFit w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff
    R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp H G ∧
  6 < 2 ^ w ∧
  (H.encode ++ G.encode).length + smallMinorFallbackSpace H.size G.size + 1 < 2 ^ w

/-- Verification of `decomposeTop` against `decomposeEntrySpec`. -/
theorem decomposeTop_meets
    {w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff : ℕ}
    {p : Program} {f mainP smallP : ℕ}
    {R β_sp L : List ℕ → ℕ}
    {θ_rm : ℕ × ℕ → ℕ} {T_rm T_frm : ℕ × ℕ → ℕ → ℕ}
    {C_wt θ_wt : ℕ → ℕ} {T_fwt : ℕ → ℕ → ℕ}
    {θ_sp : List ℕ → ℕ} {T_sp T_fsp T_bsp : List ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (decomposeTop mainP smallP))
    (hmain : Meets w p mainP
      (decomposeMainSpec w (decomposeBeta R β_sp (decomposeThreshold θ_rm θ_wt θ_sp))
        (DecomposeMainFit w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff
          R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp)
        (DecomposeThresholdFails θ_rm θ_wt θ_sp)
        (decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp splitTimeCoeff)
        (decomposeMainOutBound R L θ_rm C_wt θ_wt θ_sp)))
    (hsmall : Meets w p smallP (decomposeSmallSpec w)) :
    Meets w p f
      (decomposeEntrySpec w (decomposeBeta R β_sp (decomposeThreshold θ_rm θ_wt θ_sp))
        (DecomposeTopFit w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff
          R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp)
        (decomposeTopTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp splitTimeCoeff)
        (decomposeOutBound R L θ_rm C_wt θ_wt θ_sp)) := by
  sep_enter ⟨H, G⟩ with hH hG hFit
  obtain ⟨hMainFit, hw6, hSmallFit⟩ := hFit
  sep_step from (H, G)
  cases res with
  | some out =>
    sep_apply (show decomposeMainPost w (decomposeBeta R β_sp (decomposeThreshold θ_rm θ_wt θ_sp))
        (DecomposeThresholdFails θ_rm θ_wt θ_sp)
        (decomposeMainOutBound R L θ_rm C_wt θ_wt θ_sp) H G x (some out) =
        ⌜x = out.length ∧ 1 ≤ x ∧ ¬ DecomposeThresholdFails θ_rm θ_wt θ_sp H G ∧
          out.length ≤ decomposeMainOutBound R L θ_rm C_wt θ_wt θ_sp H G ∧
          IsDecompositionAnswer H G
            (decomposeBeta R β_sp (decomposeThreshold θ_rm θ_wt θ_sp) H.encode) out⌝ *
        Assn.list 0 out from rfl)
    have hx_eq : x = out.length := by assumption
    have hx_pos : 1 ≤ x := by assumption
    have hnot_fail : ¬ DecomposeThresholdFails θ_rm θ_wt θ_sp H G := by assumption
    have hout_main : out.length ≤ decomposeMainOutBound R L θ_rm C_wt θ_wt θ_sp H G := by assumption
    have hans : IsDecompositionAnswer H G
        (decomposeBeta R β_sp (decomposeThreshold θ_rm θ_wt θ_sp) H.encode) out := by assumption
    sep_step
    have hout_bd : out.length ≤ decomposeOutBound R L θ_rm C_wt θ_wt θ_sp H G := by
      unfold decomposeOutBound
      rw [ite_eq_right hnot_fail]
      exact hout_main
    rw [hx_eq]
    sep_run
    unfold decomposeTopTime
    rw [ite_eq_right hnot_fail]
    push_cast; wr_omega
  | none =>
    sep_apply (show decomposeMainPost w (decomposeBeta R β_sp (decomposeThreshold θ_rm θ_wt θ_sp))
        (DecomposeThresholdFails θ_rm θ_wt θ_sp)
        (decomposeMainOutBound R L θ_rm C_wt θ_wt θ_sp) H G x none =
        ⌜x = 0 ∧ DecomposeThresholdFails θ_rm θ_wt θ_sp H G⌝ *
        Assn.list 0 (H.encode ++ G.encode) *
        Assn.block (H.encode ++ G.encode).length (2 ^ w - (H.encode ++ G.encode).length) from rfl)
    have hx0 : x = 0 := by assumption
    have hFails : DecomposeThresholdFails θ_rm θ_wt θ_sp H G := by assumption
    sep_step
    have hGlt : G.size < decomposeThreshold θ_rm θ_wt θ_sp H.encode :=
      graph_size_lt_decomposeThreshold_of_fails hFails
    have hGn_le_β : G.n ≤ decomposeBeta R β_sp (decomposeThreshold θ_rm θ_wt θ_sp) H.encode := by
      have h1 : G.n ≤ G.size := Nat.le_add_right G.n G.m
      have h2 : decomposeThreshold θ_rm θ_wt θ_sp H.encode ≤
          decomposeBeta R β_sp (decomposeThreshold θ_rm θ_wt θ_sp) H.encode := by
        unfold decomposeBeta
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      wr_omega
    sep_step from (H, G, decomposeBeta R β_sp (decomposeThreshold θ_rm θ_wt θ_sp) H.encode)
    have hout_fb : out.length ≤ smallMinorFallbackSpace H.size G.size := by assumption
    have hans : IsDecompositionAnswer H G
        (decomposeBeta R β_sp (decomposeThreshold θ_rm θ_wt θ_sp) H.encode) out := by assumption
    have hout_bd : out.length ≤ decomposeOutBound R L θ_rm C_wt θ_wt θ_sp H G := by
      unfold decomposeOutBound
      rw [ite_eq_left hFails]
      exact hout_fb
    sep_run
    unfold decomposeTopTime
    rw [ite_eq_left hFails]
    push_cast; wr_omega

/-! ## Linking the single deterministic program `Decompose(G, H)` -/

/-- Driver module for `Decompose(G, H)` with `"decompose"` (`decomposeTop`) at position `0`,
calling `"dec:main"` (`decomposeMain`) and `"dec:small"` (`decomposeSmall`). -/
def decomposeMod (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits _spEntry spFits spBound : String) : Module String :=
  ⟨[("decompose", fun i => decomposeTop (i "dec:main") (i "dec:small")),
    ("dec:main", fun i => decomposeMain (i "dec:powE") (i "dec:powWtFits")
      (i "pl:targetPlanarity") (i ("rm:" ++ rmFits)) (i "dec:planWidthFits")
      (i ("sp:" ++ spFits)) (i "dec:query") (i "dec:writeMinor") (i "dec:planDecomp")
      (i ("sp:" ++ spBound)) (i "growForest") (i "dec:copy")),
    ("dec:small", fun i => decomposeSmall (i "sm:fallback") (i "dec:copy")),
    ("dec:powE", fun _ => powConst E),
    ("dec:powWtFits", fun _ => powConst (dF_wt + 1)),
    ("dec:copy", fun _ => WordRAM.Std.copy),
    ("dec:forcingPow", fun _ => forcingMulPow),
    ("dec:forcingBound", fun i => cappedForcingBound (i "dec:forcingPow")),
    ("dec:planWidthFits", fun i => fittingPlanarWidth (i "dec:forcingBound") (i ("wt:" ++ wtFits))),
    ("dec:prepareUnrooted", fun i => prepareUnrooted (i "dec:copy")),
    ("dec:testUnrooted", fun i => testUnrooted (i "dec:prepareUnrooted") (i ("rm:" ++ rmQuery))),
    ("dec:query", fun i => decomposeQuery (i "dec:testUnrooted")),
    ("dec:skipLists", fun i => skipEncodedLists (i "dec:skipLists")),
    ("dec:writeMinor", fun i => writeUnrootedAnswer (i "dec:skipLists") (i "dec:copy")),
    ("dec:writePlanar", fun i => writePlanarAnswer (i "dec:copy")),
    ("dec:planDecomp", fun i => decomposePlanar (i ("wt:" ++ wtEntry)) (i "dec:writePlanar"))]⟩

theorem decomposeMod_noRand (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String) :
    (decomposeMod E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound).NoRand := by
  unfold decomposeMod
  wram_no_rand

/-- Complete linked module list of `Decompose(G, H)`: `"decompose"` is procedure `0`, and the
small-input fallback uses `smallMinorMod`, `smallMinorCheckMod`, and `arrayMod` (already in
`growForestModules`) directly without linking `SmallDecompositionContract`. -/
def decomposeMods (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String)
    (mRM mWT mSp : Module String) : List (Module String) :=
  decomposeMod E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound ::
  smallMinorMod ::
  smallMinorCheckMod ::
  growForestModules ("sp:" ++ spEntry) ++
  planarTargetModules.map (renameModule ("pl:" ++ ·)) ++
  [renameModule ("rm:" ++ ·) mRM,
   renameModule ("wt:" ++ ·) mWT,
   renameModule ("sp:" ++ ·) mSp]

/-- The single deterministic word-RAM program `Decompose(G, H)`. -/
def decomposeProg (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String)
    (mRM mWT mSp : Module String) : Program :=
  link (decomposeMods E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound mRM mWT mSp)

private lemma str_prefix_injective (p : String) : Function.Injective (p ++ ·) := by
  intro a b h
  have hl : (p ++ a).toList = (p ++ b).toList := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private lemma str_prefix_ne_two {p q : String} (hpq : p.toList.take 2 ≠ q.toList.take 2)
    (hp2 : p.toList.length ≥ 2) (hq2 : q.toList.length ≥ 2)
    (a b : String) : p ++ a ≠ q ++ b := by
  intro h
  have hl := congrArg (fun s => s.toList.take 2) h
  rw [String.toList_append, String.toList_append, List.take_append_of_le_length hp2,
    List.take_append_of_le_length hq2] at hl
  exact hpq hl

private lemma linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  unfold linkNames
  induction ms₁ with
  | nil => simp [linkProcs]
  | cons m ms ih =>
    simp only [List.cons_append, linkProcs_cons, List.map_append, List.append_assoc, ih]

private lemma linkNames_map_rename (f : String → String) (ms : List (Module String)) :
    linkNames (ms.map (renameModule f)) = (linkNames ms).map f := by
  unfold linkNames
  induction ms with
  | nil => simp [linkProcs]
  | cons m ms ih =>
    simp only [List.map_cons, linkProcs_cons, List.map_append, ih]
    congr 1
    exact renameModule_names f m

private lemma mem_prefixed_of_ne_take3 {l l' : List String} {p : String}
    (hp : p.toList.length = 3)
    (h : ∀ s ∈ l, s.toList.take 3 ≠ p.toList) :
    ∀ x ∈ l, ∀ y ∈ List.map (p ++ ·) l', x ≠ y := by
  intro x hx y hy heq
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
  have h1 := h x hx
  rw [heq, String.toList_append, List.take_append_of_le_length (by wr_omega),
    List.take_of_length_le (by wr_omega)] at h1
  exact h1 rfl

theorem decomposeMods_names_nodup (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String)
    {mRM mWT mSp : Module String}
    (hRM : mRM.names.Nodup) (hWT : mWT.names.Nodup) (hSp : mSp.names.Nodup) :
    (linkNames (decomposeMods E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound
      mRM mWT mSp)).Nodup := by
  let baseMods :=
    decomposeMod E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound ::
    smallMinorMod :: smallMinorCheckMod :: growForestModules ("sp:" ++ spEntry)
  have hbase_names : linkNames baseMods =
      ["decompose", "dec:main", "dec:small", "dec:powE", "dec:powWtFits", "dec:copy",
        "dec:forcingPow", "dec:forcingBound", "dec:planWidthFits", "dec:prepareUnrooted",
        "dec:testUnrooted", "dec:query", "dec:skipLists", "dec:writeMinor", "dec:writePlanar",
        "dec:planDecomp"] ++
      smallMinorMod.names ++ smallMinorCheckMod.names ++
      linkNames (growForestModules ("sp:" ++ spEntry)) := by
    simp [baseMods, linkNames, linkProcs_cons, decomposeMod, Module.names, List.append_assoc]
  have hbase_eq : linkNames baseMods =
      ["decompose", "dec:main", "dec:small", "dec:powE", "dec:powWtFits", "dec:copy",
        "dec:forcingPow", "dec:forcingBound", "dec:planWidthFits", "dec:prepareUnrooted",
        "dec:testUnrooted", "dec:query", "dec:skipLists", "dec:writeMinor", "dec:writePlanar",
        "dec:planDecomp"] ++
      smallMinorMod.names ++ smallMinorCheckMod.names ++
      growForestModule.names ++
      ["grow", "grow.splitSetup", "grow.split", "grow.weights", "grow.setup",
        "grow.mark", "grow.markList", "grow.buckets", "grow.bucket",
        "grow.vertexPairs", "grow.edgePairs", "grow.emit", "grow.saveRecord",
        "grow.appendRecord", "grow.openFrame", "grow.scan", "grow.traverseAt"] ++
      growTraversalModule.names ++ growChildModule.names ++ growNodeModule.names ++
      growDrawingModule.names ++ incMod.names ++ compOffMod.names ++ adjMod.names ++
      arrayMod.names := by
    rw [hbase_names, growForestModules_names]
    simp only [List.append_assoc]
  have hbase_nd : (linkNames baseMods).Nodup := by
    rw [hbase_eq, growChildModule_names, growNodeModule_names, growDrawingModule_names]
    exact nodup_of_check (by decide)
  have hbase_no_pref : ∀ p ∈ (["pl:", "rm:", "wt:", "sp:"] : List String),
      ∀ s ∈ linkNames baseMods, s.toList.take 3 ≠ p.toList := by
    have hsm_ok : ∀ p ∈ (["pl:", "rm:", "wt:", "sp:"] : List String),
        ∀ s ∈ smallMinorMod.names ++ smallMinorCheckMod.names, s.toList.take 3 ≠ p.toList := by
      decide
    have hdec_ok : ∀ p ∈ (["pl:", "rm:", "wt:", "sp:"] : List String),
        ∀ s ∈ (["decompose", "dec:main", "dec:small", "dec:powE", "dec:powWtFits", "dec:copy",
          "dec:forcingPow", "dec:forcingBound", "dec:planWidthFits", "dec:prepareUnrooted",
          "dec:testUnrooted", "dec:query", "dec:skipLists", "dec:writeMinor", "dec:writePlanar",
          "dec:planDecomp"] : List String), s.toList.take 3 ≠ p.toList := by
      decide
    have hgr_ok : ∀ p ∈ (["pl:", "rm:", "wt:", "sp:"] : List String),
        ∀ s ∈ linkNames (growForestModules ("sp:" ++ spEntry)), s.toList.take 3 ≠ p.toList := by
      rw [growForestModules_names, growChildModule_names, growNodeModule_names,
        growDrawingModule_names]
      decide
    intro p hp s hs
    rw [hbase_names] at hs
    simp only [List.mem_append] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · exact hdec_ok p hp s hs
    · exact hsm_ok p hp s (List.mem_append_left _ hs)
    · exact hsm_ok p hp s (List.mem_append_right _ hs)
    · exact hgr_ok p hp s hs
  have hln : linkNames (decomposeMods E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound
      mRM mWT mSp) =
      linkNames baseMods ++
      ((linkNames planarTargetModules).map ("pl:" ++ ·) ++
       (mRM.names.map ("rm:" ++ ·) ++
        (mWT.names.map ("wt:" ++ ·) ++ mSp.names.map ("sp:" ++ ·)))) := by
    have hmods_eq : decomposeMods E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound
        mRM mWT mSp =
        baseMods ++ (planarTargetModules.map (renameModule ("pl:" ++ ·)) ++
        [renameModule ("rm:" ++ ·) mRM, renameModule ("wt:" ++ ·) mWT,
         renameModule ("sp:" ++ ·) mSp]) := by
      simp only [decomposeMods, baseMods, List.cons_append, List.append_assoc]
    rw [hmods_eq, linkNames_append, linkNames_append, linkNames_map_rename]
    congr 2
    simp [linkNames, linkProcs_cons, linkProcs_nil, renameModule, Module.names, List.map_map]
    rfl
  rw [hln]
  have hpl_nd : ((linkNames planarTargetModules).map ("pl:" ++ ·)).Nodup :=
    planarTargetModules_names_nodup.map (str_prefix_injective "pl:")
  have hrm_nd : (mRM.names.map ("rm:" ++ ·)).Nodup := hRM.map (str_prefix_injective "rm:")
  have hwt_nd : (mWT.names.map ("wt:" ++ ·)).Nodup := hWT.map (str_prefix_injective "wt:")
  have hsp_nd : (mSp.names.map ("sp:" ++ ·)).Nodup := hSp.map (str_prefix_injective "sp:")
  have hwt_sp : (mWT.names.map ("wt:" ++ ·) ++ mSp.names.map ("sp:" ++ ·)).Nodup :=
    List.nodup_append.mpr ⟨hwt_nd, hsp_nd, fun x hx y hy => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact str_prefix_ne_two (by decide) (by decide) (by decide) a b⟩
  have hrm_rest : (mRM.names.map ("rm:" ++ ·) ++
      (mWT.names.map ("wt:" ++ ·) ++ mSp.names.map ("sp:" ++ ·))).Nodup :=
    List.nodup_append.mpr ⟨hrm_nd, hwt_sp, fun x hx y hy => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      · exact str_prefix_ne_two (by decide) (by decide) (by decide) a b
      · exact str_prefix_ne_two (by decide) (by decide) (by decide) a b⟩
  have hpl_rest : ((linkNames planarTargetModules).map ("pl:" ++ ·) ++
      (mRM.names.map ("rm:" ++ ·) ++
       (mWT.names.map ("wt:" ++ ·) ++ mSp.names.map ("sp:" ++ ·)))).Nodup :=
    List.nodup_append.mpr ⟨hpl_nd, hrm_rest, fun x hx y hy => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        exact str_prefix_ne_two (by decide) (by decide) (by decide) a b
      · rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        · exact str_prefix_ne_two (by decide) (by decide) (by decide) a b
        · exact str_prefix_ne_two (by decide) (by decide) (by decide) a b⟩
  refine List.nodup_append.mpr ⟨hbase_nd, hpl_rest, fun x hx y hy => ?_⟩
  rcases List.mem_append.mp hy with hy | hy
  · exact mem_prefixed_of_ne_take3 (p := "pl:") (by decide) (hbase_no_pref "pl:" (by simp)) x hx y hy
  · rcases List.mem_append.mp hy with hy | hy
    · exact mem_prefixed_of_ne_take3 (p := "rm:") (by decide) (hbase_no_pref "rm:" (by simp)) x hx y hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact mem_prefixed_of_ne_take3 (p := "wt:") (by decide) (hbase_no_pref "wt:" (by simp)) x hx y hy
      · exact mem_prefixed_of_ne_take3 (p := "sp:") (by decide) (hbase_no_pref "sp:" (by simp)) x hx y hy

theorem decomposeProg_isDeterministic (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String)
    {mRM mWT mSp : Module String}
    (hRM : mRM.NoRand) (hWT : mWT.NoRand) (hSp : mSp.NoRand) :
    (decomposeProg E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound
      mRM mWT mSp).IsDeterministic := by
  refine link_isDeterministic fun m hm => ?_
  unfold decomposeMods at hm
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hm
  rcases hm with (((rfl | rfl | rfl | hm) | ⟨m₀, hm₀, rfl⟩) | (rfl | rfl | rfl))
  · exact decomposeMod_noRand E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound
  · exact smallMinorMod_noRand
  · exact smallMinorCheckMod_noRand
  · exact growForestModules_noRand ("sp:" ++ spEntry) m hm
  · refine renameModule_noRand ("pl:" ++ ·) ?_
    simp only [planarTargetModules, planarityModules, List.mem_cons, List.not_mem_nil, or_false] at hm₀
    rcases hm₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (unfold planarTargetModule; wram_no_rand)
            | (unfold adjMod; wram_no_rand)
            | (unfold planarityEntryMod; wram_no_rand)
            | (unfold arrayMod; wram_no_rand)
            | (unfold bucketMod; wram_no_rand)
            | (unfold dfsOrientMod; wram_no_rand)
            | (unfold lowptMod; wram_no_rand)
            | (unfold solverMod; wram_no_rand)
            | (unfold embedMod; wram_no_rand)
  · exact renameModule_noRand ("rm:" ++ ·) hRM
  · exact renameModule_noRand ("wt:" ++ ·) hWT
  · exact renameModule_noRand ("sp:" ++ ·) hSp

/-! ## Acyclic call graph for the small-input branch and compositional depth bound -/

/-- The two concrete procedures of `decomposeMod` reachable from the small-input fallback. -/
def decomposeSmallPartMod : Module String :=
  ⟨[("dec:small", fun i => decomposeSmall (i "sm:fallback") (i "dec:copy")),
    ("dec:copy", fun _ => WordRAM.Std.copy)]⟩

/-- Concrete modules holding every procedure reachable by calls from `"dec:small"`. -/
def decomposeSmallModules : List (Module String) :=
  [decomposeSmallPartMod, smallMinorMod, smallMinorCheckMod, arrayMod]

/-- Topological order of the 18 procedures reachable by calls from `"dec:small"` in
`decomposeProg`: every procedure calls only strictly later names in this list. -/
def decomposeSmallCallOrder : List String :=
  ["dec:small", "sm:fallback", "sm:hasMinor", "sm:scanFirst", "sm:scanDepth",
   "sm:checkCand", "sm:checkMinor", "sm:parseBranches", "sm:checkConn",
   "sm:checkReach", "sm:checkEdges", "sm:scanBranch", "sm:relaxBranch",
   "sm:pairMatch", "sm:advanceDigit", "fill", "sm:writeTriv", "dec:copy"]

theorem decomposeSmallPartMod_placed {E dF_wt : ℕ}
    {rmQuery rmFits wtEntry wtFits spEntry spFits spBound : String}
    {P : Program} {idx : String → ℕ}
    (hpl : (decomposeMod E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound).Placed P idx) :
    decomposeSmallPartMod.Placed P idx := by
  intro n b hmem
  simp only [decomposeSmallPartMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h
  · injection h with hn hb; subst hn; subst hb
    exact hpl "dec:small" (fun i => decomposeSmall (i "sm:fallback") (i "dec:copy"))
      (by first | mem_step | simp [decomposeMod])
  · injection h with hn hb; subst hn; subst hb
    exact hpl "dec:copy" (fun _ => WordRAM.Std.copy) (by first | mem_step | simp [decomposeMod])

/-- Every procedure reachable from `"dec:small"` only calls procedures strictly later in
`decomposeSmallCallOrder`, so the small-input branch has no cycle of calls. -/
theorem decomposeSmall_callsForward :
    CallsForward decomposeSmallModules decomposeSmallCallOrder := by
  unfold decomposeSmallModules decomposeSmallCallOrder
  wram_calls_forward [decomposeSmall, smallMinorFallback, hasMinorSearch, scanFirstAnswer,
    scanDepthCandidates, checkMinorCand, checkTaggedMinor, parseMinorBranches,
    checkMinorConnectivity, checkBranchReach, checkMinorEdges, scanBranchVerts,
    relaxBranchOnce, pairMatches, advanceDigitArray, WordRAM.Std.fill,
    writeTrivialDecomp, WordRAM.Std.copy]

/-- Any call to `"dec:small"` in a program placing `decomposeSmallModules` nests at most 18
call-stack frames. -/
theorem decomposeSmall_depthOk {w : ℕ} {P : Program} {ω : ℕ → Bool} {idx : String → ℕ}
    (hpl_part : decomposeSmallPartMod.Placed P idx)
    (hpl_sm : smallMinorMod.Placed P idx)
    (hpl_chk : smallMinorCheckMod.Placed P idx)
    (hpl_arr : arrayMod.Placed P idx)
    (r : ℕ) (args : List Expr) (st : State) :
    DepthOk w P ω 18 (.call r (idx "dec:small") args) st := by
  have hpl : ∀ m ∈ decomposeSmallModules, m.Placed P idx := by
    intro m hm
    simp only [decomposeSmallModules, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hpl_part
    · exact hpl_sm
    · exact hpl_chk
    · exact hpl_arr
  exact decomposeSmall_callsForward.depthOk hpl "dec:small" (by decide) r args st

/-- Compositional call-stack depth bound for `decomposeTop` at procedure `0`: if `"dec:main"`
halts from the entry state in at most `mainTime + 2` steps and the small-input modules are placed
in `P`, then any halting run of `P` on `inp` uses at most `mainTime + 19` frames. -/
theorem decomposeProg_runsToD {w : ℕ} {P : Program} {idx : String → ℕ}
    {inp : List ℕ} {ω : ℕ → Bool} {out : List ℕ} {cost mainTime cMain : ℕ}
    {bodyMain : Stmt} {oMain : Outcome} {stMain : State}
    (hp0 : P.procs[0]? = some (decomposeTop (idx "dec:main") (idx "dec:small")))
    (hmain_proc : P.procs[idx "dec:main"]? = some bodyMain)
    (hmain_run : Runs w P ω bodyMain (startState [inp.length] (initMem inp) 0) oMain stMain cMain)
    (hcMain : cMain ≤ mainTime + 2)
    (hpl_part : decomposeSmallPartMod.Placed P idx)
    (hpl_sm : smallMinorMod.Placed P idx)
    (hpl_chk : smallMinorCheckMod.Placed P idx)
    (hpl_arr : arrayMod.Placed P idx)
    (hrun : RunsTo w P inp ω out cost) :
    RunsToD w P (mainTime + 19) inp ω out cost := by
  refine runsToD_of_depthOk (D := mainTime + 18) hp0 ?_ hrun
  unfold decomposeTop
  refine DepthOk.seq ?_ fun st' _ _ => ?_
  · refine (DepthOk.call fun vs body hargs hproc => ?_).mono (by omega : (mainTime + 2) + 1 ≤ mainTime + 18)
    simp only [evalArgs, Expr.eval, Option.some.injEq] at hargs
    subst hargs
    rw [hmain_proc, Option.some.injEq] at hproc
    subst hproc
    have hst : { startState [inp.length] (initMem inp) 0 with
        regs := fun i => [(startState [inp.length] (initMem inp) 0).regs 0].getD i 0 } =
        startState [inp.length] (initMem inp) 0 := by
      simp [startState]
    rw [hst]
    exact DepthOk.of_runs hmain_run hcMain
  · refine DepthOk.cond fun v _ => ?_
    split_ifs
    · refine DepthOk.seq ?_ fun _ _ _ => DepthOk.of_noCalls (by simp [Stmt.Calls])
      exact (decomposeSmall_depthOk hpl_part hpl_sm hpl_chk hpl_arr _ _ _).mono (by omega)
    · exact DepthOk.of_noCalls (by simp [Stmt.Calls])

end MinorDecomp
