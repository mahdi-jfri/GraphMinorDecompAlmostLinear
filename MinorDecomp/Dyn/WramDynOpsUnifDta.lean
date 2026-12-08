module

public import MinorDecomp.Dyn.WramFormulaCompile
public import MinorDecomp.Dyn.WramDynInitCalc
public import WordRAM.Std.Array

import Mathlib.Computability.Primrec.Basic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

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
  fast_names_nodup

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
  have hcopy : Meets ws prog (idx "copy") ((copySpec ws).withCost fun x _ => dynCopyCost x.1.length) :=
    copy_meets (ha "copy" (fun _ => copy) (by first | mem_step | simp [arrayMod]))
  have hmem_core : ∀ q ∈ dtaCompileMod.procs, q.1 ≠ "fill" → q.1 ≠ "copy" →
      q ∈ dtaCompileCoreMod.procs := by
    intro q hq hf hc
    dsimp only [dtaCompileCoreMod]
    rw [List.mem_filter]
    exact ⟨hq, by simp [hf, hc]⟩
  have hpow := dtaPow_meets (ws := ws)
    (hd "dtaPow" (fun _ => dtaPow) (hmem_core _ (by simp [dtaCompileMod]) (by decide) (by decide)))
  have hlk := emitMsoLookup_meets (ws := ws)
    (hd "emitMsoLookup" (fun _ => emitMsoLookup) (hmem_core _ (by simp [dtaCompileMod]) (by decide) (by decide)))
  have hcol := emitMsoCol_meets
    (hd "emitMsoCol" (fun i => emitMsoCol (i "dtaPow")) (hmem_core _ (by simp [dtaCompileMod]) (by decide) (by decide)))
    hpow
  have hbin := emitMsoBinAtom_meets
    (hd "emitMsoBinAtom" (fun i => emitMsoBinAtom (i "emitMsoLookup"))
      (hmem_core _ (by simp [dtaCompileMod]) (by decide) (by decide)))
    hlk
  have hatom := emitMsoAtom_meets
    (hd "emitMsoAtom" (fun i => emitMsoAtom (i "emitMsoLookup") (i "emitMsoCol") (i "emitMsoBinAtom"))
      (hmem_core _ (by simp [dtaCompileMod]) (by decide) (by decide)))
    hlk hcol hbin
  have hrec := emitMsoRec_meets
    (hd "emitMsoRec" (fun i => emitMsoRec (i "emitMsoRec") (i "emitMsoAtom"))
      (hmem_core _ (by simp [dtaCompileMod]) (by decide) (by decide)))
    hatom
  have hemitQ := emitMsoQuery_meets
    (hd "emitMsoQuery" (fun i => emitMsoQuery (i "emitMsoRec"))
      (hmem_core _ (by simp [dtaCompileMod]) (by decide) (by decide)))
    hrec
  have hrpnP : Mso.rpnCompileMod.Placed prog idx :=
    Mso.placed_sub hd fun q hq => hmem_core q (by simp [dtaCompileMod, hq])
      (by intro h; have : "fill" ∈ Mso.rpnCompileMod.names := h ▸ List.mem_map_of_mem hq; exact absurd this (by decide))
      (by intro h; have : "copy" ∈ Mso.rpnCompileMod.names := h ▸ List.mem_map_of_mem hq; exact absurd this (by decide))
  have hdtaP : Mso.dtaCompileMod.Placed prog idx :=
    Mso.placed_sub hd fun q hq => hmem_core q (by simp [dtaCompileMod, hq])
      (by intro h; have : "fill" ∈ Mso.dtaCompileMod.names := h ▸ List.mem_map_of_mem hq; exact absurd this (by decide))
      (by intro h; have : "copy" ∈ Mso.dtaCompileMod.names := h ▸ List.mem_map_of_mem hq; exact absurd this (by decide))
  have hRpn := Mso.rpnCompileMod_placed_meets (w := ws) hrpnP
  obtain ⟨hPow3, hEval⟩ := Mso.dtaCompileMod_placed_meets (w := ws) hdtaP
  have hcompDta := Mso.bagQueryCompileDta_meets
    (hd "bagQueryCompileDta" (fun i => Mso.bagQueryCompileDta (i "pow3Proc") (i "formulaToRpn") (i "evalRpnWram"))
      (hmem_core _ (by simp [dtaCompileMod]) (by decide) (by decide)))
    hPow3 hRpn hEval
  exact compileWitnessDTA_meets (Tfill := dynFillCost)
    (hd "compileWitnessDTA" (fun i => compileWitnessDTA
      (i "dtaPow") (i "emitMsoQuery") (i "bagQueryCompileDta") (i "copy"))
      (hmem_core _ (by simp [dtaCompileMod]) (by decide) (by decide)))
    hpow hemitQ hcompDta hcopy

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
