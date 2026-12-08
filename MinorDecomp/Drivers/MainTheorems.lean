/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Statement.Main
public import MinorDecomp.Dyn.Contract
public import MinorDecomp.Surface.Lemma101Contracts
public import MinorDecomp.Nest.Lemma107Full
public import MinorDecomp.Nest.Lemma107Letter
public import MinorDecomp.Nest.Lemma107PlanarData
public import MinorDecomp.Nest.Lemma108Contract

import MinorDecomp.Drivers.DecomposeNonRec
import MinorDecomp.Drivers.SocietyNonRec
import MinorDecomp.Drivers.SplitModule
import MinorDecomp.Dyn.DynMSO2ContractProof
import MinorDecomp.Drivers.WidthModule
import MinorDecomp.Crooked.MainAlgo
import MinorDecomp.Surface.Contract
import MinorDecomp.Lean.TubrAlgoLeanContract
import MinorDecomp.Mso.Runtime
import MinorDecomp.Folio.KPS613Bridge
import MinorDecomp.Folio.RocContract
import MinorDecomp.Folio.RootedMinorMainAlgo
import MinorDecomp.Rim.RimModule
import MinorDecomp.Society.CylAlgo
import MinorDecomp.Nest.Lemma108Discharge
import MinorDecomp.Nest.Lemma108Module
import MinorDecomp.Wall.Lemma131ContractProof
import MinorDecomp.Nest.Lemma107PlanarContractProof
import MinorDecomp.Wram.FastArithHook

/-!
# Theorems 2.1 and 2.2 from the Module Contracts

This file composes the verified reduction chain so that **Theorem 2.2** (`SocietyStatement`,
`MinorDecomp/Statement/Main.lean`) is proved with no hypothesis, and **Theorem 2.1**
(`DecompositionStatement`, same file) is proved from one hypothesis, the letter case of Lemma 10.7.
That hypothesis is proved by `lemma107Contract` (`MinorDecomp/Nest/Lemma107ContractProof.lean`), and
`Comparator/Solution.lean` applies `theorem_2_1_of_lemma107` to it. Both theorems give one
deterministic word-RAM program without recursion (`Program.IsNonRecursive`, `WordRAM/Space.lean`).
`Dyn.DynMSO2Contract` is discharged in place by `Dyn.dynMSO2Contract`
(`Dyn/DynMSO2ContractProof.lean`).

* `theorem_2_2_of_modules`: composes `theorem_2_2_of_contracts` (`Drivers/SocietyNonRec.lean`),
  `crookedPathsContract_of_contracts` (`Crooked/MainAlgo.lean`), `cylinderContract_of_contracts`
  (`Society/CylAlgo.lean`, which discharges `DiskContract` via `diskContract_of_leanContract`),
  `findRimContract_of_contracts` (`Rim/RimModule.lean`), `rootedMinorContract_of_contracts`
  (`Folio/RootedMinorMainAlgo.lean`), and `rowsOrCliqueContract_of_dyn` (`Folio/RocContract.lean`,
  which discharges `TableOpsContract` via `tableOpsContract`), discharging `LeanContract`,
  `WidthTestContract`, `BagQueryContract`, `KPSLemma613Statement`, `TableOpsContract`, and
  `SmallSocietyContract` internally, and `Dyn.DynMSO2Contract` by `Dyn.dynMSO2Contract`. It has no
  hypotheses.
* `theorem_2_1_of_lemma107`: composes `theorem_2_1_of_contracts` (`Drivers/DecomposeNonRec.lean`),
  `splitContract_of_contracts` (`Drivers/SplitModule.lean`), `surfaceContract_of_contracts`
  (`Surface/Contract.lean`), `Wall.lemma131Contract` (`Wall/Lemma131ContractProof.lean`),
  `Lemma107Hyp.ofLetters` (`Nest/Lemma107Full.lean`) applied to `lemma107Letter`
  (`Nest/Lemma107Letter.lean`), `diskSplitHyp_of_lemma107` (`Nest/Lemma108Discharge.lean`) and
  `diskSplitContract_of_contracts` (`Nest/Lemma108Module.lean`) applied to `lemma107Planar`
  (`Nest/Lemma107PlanarData.lean`) and `lemma107PlanarContract`
  (`Nest/Lemma107PlanarContractProof.lean`), together with the same reductions of
  `RootedMinorContract` and `CylinderContract` to `Dyn.DynMSO2Contract`, which
  `Dyn.dynMSO2Contract` discharges.

## The hypothesis of `theorem_2_1_of_lemma107`

`theorem_2_2_of_modules` has no hypothesis. `theorem_2_1_of_lemma107` has one:

| Lean name and file | Paper result | Proof |
| --- | --- | --- |
| `Lemma107Contract (Lemma107Hyp.ofLetters lemma107Letter)`
(`MinorDecomp/Surface/Lemma101Contracts.lean`) | Lemma 10.7 (one handle or crosscap, program) |
`lemma107Contract` (`MinorDecomp/Nest/Lemma107ContractProof.lean`) |

Every intermediate contract (`RowsOrCliqueContract`, `RootedMinorContract`, `FindRimContract`,
`CylinderContract`, `CrookedPathsContract`, `FolioApexContract`, `DiskSplitContract`,
`SurfaceContract`, `SplitContract`) is composed directly into `theorem_2_1_of_lemma107` and
`theorem_2_2_of_modules`.

(Proved results used here: `Dyn.dynMSO2Contract` (`MinorDecomp/Dyn/DynMSO2ContractProof.lean`,
`[Dyn2023, Lemma 3.9]` with `[KPS, Thm 4.4 / App. B]`), `leanContract`,
`widthTestContract_of_leanContract`, `bagQueryContract_holds`, `diskContract_of_leanContract`,
`stripCutsContract_of_diskContract`, `stripCutsCrosscapContract_of_diskContract`, `claim13A_algo`,
`apexGrid_contract`, `tableOpsContract` (`MinorDecomp/Folio/RocTableOpsContract.lean`),
`cellPasteContract`, `l131CollapseMod`, `Wall.lemma131Contract`
(`MinorDecomp/Wall/Lemma131ContractProof.lean`), `kpsLemma613Statement`
(`MinorDecomp/Folio/KPS613Bridge.lean`), `exists_surfaceFits_of_computable`,
`exists_dynFits_of_computable` (`MinorDecomp/Drivers/CappedFitsDyn.lean`),
`exists_bandConst_of_computable` (`MinorDecomp/Drivers/BandConst.lean`), `lemma107Letter`
(`MinorDecomp/Nest/Lemma107Letter.lean`), `lemma107Planar`
(`MinorDecomp/Nest/Lemma107PlanarData.lean`), and `lemma107PlanarContract`
(`MinorDecomp/Nest/Lemma107PlanarContractProof.lean`, the planar case of Lemma 10.7).)
-/

namespace MinorDecomp

/-- **Theorem 2.2 (Almost-linear algorithm for societies)**, with no hypothesis:
composes `theorem_2_2_of_contracts` (`Drivers/SocietyNonRec.lean`), `crookedPathsContract_of_contracts`
(`Crooked/MainAlgo.lean`), `cylinderContract_of_contracts` (`Society/CylAlgo.lean`),
`findRimContract_of_contracts` (`Rim/RimModule.lean`), `rootedMinorContract_of_contracts`
(`Folio/RootedMinorMainAlgo.lean`), and `rowsOrCliqueContract_of_dyn` (`Folio/RocContract.lean`),
with `Dyn.dynMSO2Contract` (`Dyn/DynMSO2ContractProof.lean`) for the dynamic MSO₂ contract. -/
public theorem theorem_2_2_of_modules :
    SocietyStatement :=
  let hDyn : Dyn.DynMSO2Contract := Dyn.dynMSO2Contract
  let hRM : RootedMinorContract :=
    rootedMinorContract_of_contracts (rowsOrCliqueContract_of_dyn hDyn)
      leanContract kpsLemma613Statement
  let hCyl : CylinderContract :=
    cylinderContract_of_contracts leanContract hRM
      (findRimContract_of_contracts hDyn (widthTestContract_of_leanContract leanContract)
        Mso.bagQueryContract_holds)
  theorem_2_2_of_contracts (crookedPathsContract_of_contracts hRM) hCyl

/-- **Theorem 2.1 (Almost-linear graph minor decomposition)** from the letter case of Lemma 10.7
(`h107c`, proved by `lemma107Contract` in `Nest/Lemma107ContractProof.lean`): composes
`theorem_2_1_of_contracts` (`Drivers/DecomposeNonRec.lean`), `splitContract_of_contracts`
(`Drivers/SplitModule.lean`), `surfaceContract_of_contracts` (`Surface/Contract.lean`),
`leanContract` (`Lean/TubrAlgoLeanContract.lean`),
`Wall.lemma131Contract` (`Wall/Lemma131ContractProof.lean`),
`Lemma107Hyp.ofLetters` (`Nest/Lemma107Full.lean`) applied to `lemma107Letter`
(`Nest/Lemma107Letter.lean`), `diskSplitHyp_of_lemma107` (`Nest/Lemma108Discharge.lean`) and
`diskSplitContract_of_contracts` (`Nest/Lemma108Module.lean`) applied to `lemma107Planar`
(`Nest/Lemma107PlanarData.lean`) and `lemma107PlanarContract`
(`Nest/Lemma107PlanarContractProof.lean`), `cylinderContract_of_contracts` (`Society/CylAlgo.lean`),
`findRimContract_of_contracts` (`Rim/RimModule.lean`), `rootedMinorContract_of_contracts`
(`Folio/RootedMinorMainAlgo.lean`), and `rowsOrCliqueContract_of_dyn` (`Folio/RocContract.lean`),
with `Dyn.dynMSO2Contract` (`Dyn/DynMSO2ContractProof.lean`) for the dynamic MSO₂ contract. -/
public theorem theorem_2_1_of_lemma107
    (h107c : Lemma107Contract (Lemma107Hyp.ofLetters lemma107Letter)) :
    DecompositionStatement :=
  let hDyn : Dyn.DynMSO2Contract := Dyn.dynMSO2Contract
  let hRM : RootedMinorContract :=
    rootedMinorContract_of_contracts (rowsOrCliqueContract_of_dyn hDyn)
      leanContract kpsLemma613Statement
  let hCyl : CylinderContract :=
    cylinderContract_of_contracts leanContract hRM
      (findRimContract_of_contracts hDyn (widthTestContract_of_leanContract leanContract)
        Mso.bagQueryContract_holds)
  theorem_2_1_of_contracts
    (splitContract_of_contracts leanContract hRM
      (surfaceContract_of_contracts Wall.lemma131Contract (Lemma107Hyp.ofLetters lemma107Letter) h107c
        (diskSplitHyp_of_lemma107 lemma107Planar)
        (diskSplitContract_of_contracts lemma107Planar lemma107PlanarContract) hCyl hRM))
    hRM leanContract

end MinorDecomp
