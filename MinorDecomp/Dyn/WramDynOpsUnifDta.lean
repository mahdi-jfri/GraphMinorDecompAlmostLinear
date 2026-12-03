module

public import MinorDecomp.Dyn.WramFormulaCompile
public import MinorDecomp.Dyn.WramDynInitCalc
public import WordRAM.Std.Array

import Mathlib.Computability.Primrec.Basic

/-!
# Uniform DTA Compiler Linking and `dynInit` Computability Helpers

Provides:
* `dtaCompileCoreMod`: the procedures of `dtaCompileMod` excluding `"fill"` and `"copy"` (so it
  links disjointly with `WordRAM.Std.arrayMod`).
* `dtaCompile_meets_unif`: uniform-constant verification of `"compileWitnessDTA"` for every
  `(ws, prog, idx)` placing `arrayMod` and `dtaCompileCoreMod`, with exact linear fill/copy costs
  `Tfill x = 14 * x + 10` and `Tcopy x = 17 * x + 10`.
* `dynInitKref`: the concrete computable cost function for `dynComputeRefScrFac`, together with
  `computable_dynInitKref : Computable dynInitKref`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section DtaCompileUnif

/-- All procedures of `dtaCompileMod` except `"fill"` and `"copy"`, which are supplied by
`WordRAM.Std.arrayMod` when linking `dynOpsMod`. -/
def dtaCompileCoreMod : Module String :=
  ⟨dtaCompileMod.procs.filter fun p => p.1 != "fill" && p.1 != "copy"⟩

theorem dtaCompileCoreMod_noRand : dtaCompileCoreMod.NoRand := by
  intro p hp
  dsimp only [dtaCompileCoreMod] at hp
  exact dtaCompileMod_noRand p (List.mem_of_mem_filter hp)

theorem dtaCompileCoreMod_names_nodup : dtaCompileCoreMod.names.Nodup := by
  decide

/-- Concrete linear cost of `WordRAM.Std.fill` from `fill_meets`. -/
def dynFillCost (x : ℕ) : ℕ := 14 * x + 10

/-- Concrete linear cost of `WordRAM.Std.copy` from `copy_meets`. -/
def dynCopyCost (x : ℕ) : ℕ := 17 * x + 10

lemma dynFillCost_le (x : ℕ) : dynFillCost x ≤ 17 * (x + 1) := by
  unfold dynFillCost; wr_omega

lemma dynCopyCost_le (x : ℕ) : dynCopyCost x ≤ 17 * (x + 1) := by
  unfold dynCopyCost; wr_omega

/-- Uniform verification of `"compileWitnessDTA"` whenever `arrayMod` and `dtaCompileCoreMod` are
placed in `prog` via `idx`. -/
theorem dtaCompile_meets_unif {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed prog idx)
    (hd : dtaCompileCoreMod.Placed prog idx) :
    Meets ws prog (idx "compileWitnessDTA")
      ((compileWitnessDTASpec ws).withCost fun ⟨numColors, ℓ, φ, _⟩ _ =>
        compileWitTimeNeed dynFillCost dynCopyCost ℓ numColors φ) := by
  have hfill : Meets ws prog (idx "fill") ((fillSpec ws).withCost fun x _ => dynFillCost x.1.length) :=
    fill_meets (ha "fill" (fun _ => fill) (by simp [arrayMod]))
  have hcopy : Meets ws prog (idx "copy") ((copySpec ws).withCost fun x _ => dynCopyCost x.1.length) :=
    copy_meets (ha "copy" (fun _ => copy) (by simp [arrayMod]))
  have hpow := dtaPow_meets (ws := ws)
    (hd "dtaPow" (fun _ => dtaPow) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hevalP := dtaEvalPred_meets (ws := ws)
    (hd "dtaEvalPred" (fun _ => dtaEvalPred) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hfillP := dtaFillPred_meets
    (hd "dtaFillPred" (fun i => dtaFillPred (i "dtaEvalPred"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hevalP
  have hbotB := dtaBuildBot_meets
    (hd "dtaBuildBot" (fun i => dtaBuildBot (i "fill"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hfill
  have hsubB := dtaBuildSub_meets (ws := ws)
    (hd "dtaBuildSub" (fun _ => dtaBuildSub) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hlabB := dtaBuildLabPred_meets (ws := ws)
    (hd "dtaBuildLabPred" (fun _ => dtaBuildLabPred) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hsingB := dtaBuildIsSingleton_meets (ws := ws)
    (hd "dtaBuildIsSingleton" (fun _ => dtaBuildIsSingleton) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hchStep := dtaChildStep_meets (ws := ws)
    (hd "dtaChildStep" (fun _ => dtaChildStep) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hchB := dtaBuildChildRel_meets
    (hd "dtaBuildChildRel" (fun i => dtaBuildChildRel (i "dtaChildStep"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hchStep
  have hnegB := dtaBuildNeg_meets
    (hd "dtaBuildNeg" (fun i => dtaBuildNeg (i "copy"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hcopy
  have handAcc := dtaBuildAndAccFlat_meets (ws := ws)
    (hd "dtaBuildAndAccFlat" (fun _ => dtaBuildAndAccFlat) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have handDel := dtaBuildAndDelta_meets (ws := ws)
    (hd "dtaBuildAndDelta" (fun _ => dtaBuildAndDelta) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hmask := dtaMaskAccepts_meets (ws := ws)
    (hd "dtaMaskAccepts" (fun _ => dtaMaskAccepts) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hprojAcc := dtaBuildProjAcc_meets
    (hd "dtaBuildProjAcc" (fun i => dtaBuildProjAcc (i "dtaMaskAccepts"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hmask
  have hmark := dtaProjMarkRow_meets (ws := ws)
    (hd "dtaProjMarkRow" (fun _ => dtaProjMarkRow) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hpack := dtaPackAndClearHit_meets (ws := ws)
    (hd "dtaPackAndClearHit" (fun _ => dtaPackAndClearHit) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hpstep := dtaProjStep_meets
    (hd "dtaProjStep" (fun i => dtaProjStep (i "dtaProjMarkRow") (i "dtaPackAndClearHit"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hmark hpack
  have hprojDel := dtaBuildProjDelta_meets
    (hd "dtaBuildProjDelta" (fun i => dtaBuildProjDelta (i "dtaProjStep"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hpstep
  have haBot := dtaAllocBot_meets
    (hd "dtaAllocBot" (fun i => dtaAllocBot (i "dtaBuildBot"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hbotB
  have haSub := dtaAllocSub_meets
    (hd "dtaAllocSub" (fun i => dtaAllocSub (i "dtaPow") (i "dtaBuildSub"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hpow hsubB
  have haLab := dtaAllocLabPred_meets
    (hd "dtaAllocLabPred" (fun i => dtaAllocLabPred (i "dtaPow") (i "dtaFillPred") (i "dtaBuildLabPred"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hpow hfillP hlabB
  have haSing := dtaAllocIsSingleton_meets
    (hd "dtaAllocIsSingleton" (fun i => dtaAllocIsSingleton (i "dtaPow") (i "dtaBuildIsSingleton"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hpow hsingB
  have haChild := dtaAllocChildRel_meets
    (hd "dtaAllocChildRel" (fun i => dtaAllocChildRel (i "dtaPow") (i "dtaBuildChildRel"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hpow hchB
  have haNeg := dtaAllocNeg_meets
    (hd "dtaAllocNeg" (fun i => dtaAllocNeg (i "dtaBuildNeg"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hnegB
  have haAnd := dtaAllocAnd_meets
    (hd "dtaAllocAnd" (fun i => dtaAllocAnd (i "dtaBuildAndAccFlat") (i "dtaBuildAndDelta"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) handAcc
    (handDel.withCost_mono fun ⟨_, _, _, _⟩ _ => by dsimp only; wr_omega)
  have haProj := dtaAllocProject_meets
    (hd "dtaAllocProject" (fun i => dtaAllocProject (i "dtaPow") (i "dtaBuildProjAcc") (i "dtaBuildProjDelta"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hpow hprojAcc hprojDel
  have htfAtom := dtaCompileTFAtom_meets (Tcopy := dynCopyCost)
    (hd "dtaCompileTFAtom" (fun i => dtaCompileTFAtom
      (i "dtaAllocBot") (i "dtaAllocSub") (i "dtaAllocLabPred")
      (i "dtaAllocIsSingleton") (i "dtaAllocChildRel"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) haBot haSub haLab haSing haChild
  have htf := dtaCompileTF_meets
    (hd "dtaCompileTF" (fun i => dtaCompileTF
      (i "dtaCompileTF") (i "dtaCompileTFAtom")
      (i "dtaAllocNeg") (i "dtaAllocAnd") (i "dtaAllocProject"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) htfAtom haNeg haAnd haProj
  have he1 := emit1_meets (ws := ws)
    (hd "emit1" (fun _ => emit1) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have he2 := emit2_meets (ws := ws)
    (hd "emit2" (fun _ => emit2) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have he3 := emit3_meets (ws := ws)
    (hd "emit3" (fun _ => emit3) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have he4 := emit4_meets (ws := ws)
    (hd "emit4" (fun _ => emit4) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hobA := emitOwnerBagA_meets
    (hd "emitOwnerBagA" (fun i => emitOwnerBagA (i "emit4"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) he4
  have hobB := emitOwnerBagB_meets
    (hd "emitOwnerBagB" (fun i => emitOwnerBagB (i "emit4"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) he4
  have hob := emitOwnerBag_meets
    (hd "emitOwnerBag" (fun i => emitOwnerBag (i "emitOwnerBagA") (i "emitOwnerBagB"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hobA hobB
  have hbaA := emitBagAliveA_meets
    (hd "emitBagAliveA" (fun i => emitBagAliveA (i "emit4"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) he4
  have hbaB := emitBagAliveB_meets
    (hd "emitBagAliveB" (fun i => emitBagAliveB (i "emit4"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) he4
  have hbaC := emitBagAliveC_meets
    (hd "emitBagAliveC" (fun i => emitBagAliveC (i "emit3") (i "emit4"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) he3 he4
  have hba := emitBagAlive_meets
    (hd "emitBagAlive" (fun i => emitBagAlive (i "emitBagAliveA") (i "emitBagAliveB") (i "emitBagAliveC"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hbaA hbaB hbaC
  have hih := emitIncHdr_meets
    (hd "emitIncHdr" (fun i => emitIncHdr (i "emit2") (i "emit4"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) he2 he4
  have hib := emitIncBranch_meets
    (hd "emitIncBranch" (fun i => emitIncBranch
      (i "emitIncHdr") (i "emit1") (i "emit3") (i "emit4") (i "emitOwnerBag") (i "emitBagAlive"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hih he1 he3 he4 hob hba
  have hinc := emitInc_meets
    (hd "emitInc" (fun i => emitInc (i "emit1") (i "emitIncBranch"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) he1 hib
  have hcol := emitCol_meets
    (hd "emitCol" (fun i => emitCol (i "emit1") (i "emit4") (i "dtaPow"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) he1 he4 hpow
  have hlk := dtaStkLookup_meets (ws := ws)
    (hd "dtaStkLookup" (fun _ => dtaStkLookup) (by simp [dtaCompileCoreMod, dtaCompileMod]))
  have hma := emitMSO2Atom_meets
    (hd "emitMSO2Atom" (fun i => emitMSO2Atom
      (i "emit1") (i "emit3") (i "emitInc") (i "emitCol") (i "dtaStkLookup"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) he1 he3 hinc hcol hlk
  have hmr := emitMSO2Rec_meets
    (hd "emitMSO2Rec" (fun i => emitMSO2Rec
      (i "emitMSO2Rec") (i "emitMSO2Atom") (i "emit1") (i "emit2") (i "emit4"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hma he1 he2 he4
  have hmq := emitQuery_meets
    (hd "emitQuery" (fun i => emitQuery (i "emit3") (i "emit4") (i "emitMSO2Rec"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) he3 he4 hmr
  have hprep := compileWitPrep_meets
    (hd "compileWitPrep" (fun i => compileWitPrep (i "emitQuery"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hmq
  exact compileWitnessDTA_meets
    (hd "compileWitnessDTA" (fun i => compileWitnessDTA
      (i "dtaPow") (i "compileWitPrep") (i "dtaCompileTF"))
      (by simp [dtaCompileCoreMod, dtaCompileMod])) hpow hprep htf

/-- Concrete computable cost function `Kref` for `dynComputeRefScrFac` (with `Kpow = 40`, `Keval = 80`). -/
def dynInitKref (k : ℕ) : ℕ :=
  dynRefScrFacCost 40 (dynRefTabCost 40 80 k) k

theorem computable_dynInitKref : Computable dynInitKref := by
  have hid : Primrec (fun k : ℕ => k) := Primrec.id
  have hc : ∀ c : ℕ, Primrec (fun _ : ℕ => c) := fun c => Primrec.const c
  have hadd : ∀ {f g : ℕ → ℕ}, Primrec f → Primrec g → Primrec (fun k => f k + g k) :=
    fun hf hg => Primrec.nat_add.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ}, Primrec f → Primrec g → Primrec (fun k => f k * g k) :=
    fun hf hg => Primrec.nat_mul.comp hf hg
  have hsq : ∀ {f : ℕ → ℕ}, Primrec f → Primrec (fun k => f k ^ 2) :=
    fun hf => Primrec.of_eq (hmul hf hf) (fun k => by simp [pow_succ])
  have hpow4 : ∀ {f : ℕ → ℕ}, Primrec f → Primrec (fun k => f k ^ 4) :=
    fun hf => Primrec.of_eq (hsq (hsq hf)) (fun k => by simp [pow_succ, Nat.mul_assoc])
  have hw : Primrec leanDynWidth := by
    change Primrec (fun k => 18 * k + 17)
    exact hadd (hmul (hc 18) hid) (hc 17)
  have hell : Primrec dynEllAut := hadd hw (hc 1)
  have hB : Primrec dynBagCap := hadd hell (hc 1)
  have hcCl : Primrec leanSmallClosureC := by
    change Primrec (fun k => 8 * (leanDynWidth k + 2) ^ 4)
    exact hmul (hc 8) (hpow4 (hadd hw (hc 2)))
  have hW : Primrec (fun k => leanSmallClosureC k + dynEllAut k) := hadd hcCl hell
  have hmN : Primrec (fun k => bkMaxNodes (leanSmallClosureC k + dynEllAut k)) := by
    change Primrec (fun k => 2 * (leanSmallClosureC k + dynEllAut k + 1) ^ 2 +
      7 * (leanSmallClosureC k + dynEllAut k + 1))
    exact hadd (hmul (hc 2) (hsq (hadd hW (hc 1)))) (hmul (hc 7) (hadd hW (hc 1)))
  have htw : Primrec (fun k => 2 * k + 1) := hadd (hmul (hc 2) hid) (hc 1)
  have htab : Primrec (fun k => dynRefTabCost 40 80 k) := by
    change Primrec (fun k =>
      40 * ((leanSmallClosureC k + dynEllAut k + 1) + (2 * (2 * k + 1) + 4) +
        bkMaxNodes (leanSmallClosureC k + dynEllAut k) + dynBagCap k * dynBagCap k + 4) + 80 + 160)
    exact hadd (hadd (hmul (hc 40)
      (hadd (hadd (hadd (hadd (hadd hW (hc 1)) (hadd (hmul (hc 2) htw) (hc 4))) hmN)
        (hmul hB hB)) (hc 4))) (hc 80)) (hc 160)
  have href : Primrec dynInitKref := by
    change Primrec (fun k => dynRefTabCost 40 80 k + 40 * ((dynBagCap k + 4) + 6 + 2) + 160)
    exact hadd (hadd htab (hmul (hc 40) (hadd (hadd (hadd hB (hc 4)) (hc 6)) (hc 2)))) (hc 160)
  exact href.to_comp

end DtaCompileUnif

end MinorDecomp.Dyn
