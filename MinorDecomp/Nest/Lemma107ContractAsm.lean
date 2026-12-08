/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107Letter
public import MinorDecomp.Surface.Lemma101Contracts
import MinorDecomp.Drivers.BandConst
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Assembly of `Lemma107Contract` from the Two Letter Programs

This file assembles the Word-RAM contract `Lemma107Contract (Lemma107Hyp.ofLetters lemma107Letter)`
for **Lemma 10.7** (`lem:band-step` of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)) from separate programs
for the crosscap and handle letters.

1. `lemma107OfLetters_D`: `(Lemma107Hyp.ofLetters lemma107Letter).D = wallBandStepD`.
2. `lemma107LetterSpec`: the specialization of `lemma107Spec` to one fixed letter `ℓ`, and
   monotonicity in the cost function `c` (`lemma107LetterSpec_mono`).
3. `bandLetterRun` and `bandLetterRun_meets`: the entry dispatching on `SurfaceLetter.code`
   between the crosscap and handle procedures.
4. `lemma107AsmMod` and `lemma107Contract_of_letters`: the assembled deterministic module and
   contract `Lemma107Contract (Lemma107Hyp.ofLetters lemma107Letter)` from two letter modules and
   `exists_bandConst_of_computable`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-- The constant `(Lemma107Hyp.ofLetters lemma107Letter).D` equals `wallBandStepD`
(the maximum of two copies of `wallBandStepD`). -/
theorem lemma107OfLetters_D :
    (Lemma107Hyp.ofLetters lemma107Letter).D = wallBandStepD :=
  funext letterLemma107Hyp_D

/-- Word-RAM specification of the program of Lemma 10.7 (`lem:band-step`)
restricted to a single fixed letter `ℓ` (crosscap or handle): `lemma107Spec w D c` with the
extra pure fact `idx.ℓ = ℓ` in its precondition. -/
noncomputable def lemma107LetterSpec (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ) (ℓ : SurfaceLetter) :
    Spec Lemma107Idx where
  pre := fun idx args => ⨆ (cylPtr : ℕ) (linkPtr : ℕ) (gapPtr : ℕ) (hp : ℕ),
    ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, cylPtr, idx.cylEnc.length, linkPtr,
        idx.linkEnc.length, gapPtr, hp] ∧
      idx.ℓ = ℓ ∧ Lemma107Pre D idx ∧
      cylPtr + idx.cylEnc.length < 2 ^ w ∧ linkPtr + idx.linkEnc.length < 2 ^ w ∧
      gapPtr + idx.n < 2 ^ w ∧ hp + lemma107Cost c idx + idx.rem < 2 ^ w⌝ *
    Assn.list cylPtr idx.cylEnc * Assn.list linkPtr idx.linkEnc * Assn.list gapPtr idx.gapEnc *
    Assn.free hp (lemma107Cost c idx + idx.rem) * $ (lemma107Cost c idx : ℤ)
  post := (lemma107Spec w D c).post

private lemma lemma107Idx_withRem_cylEnc (idx : Lemma107Idx) (r : ℕ) :
    ({ idx with rem := r } : Lemma107Idx).cylEnc = idx.cylEnc := rfl

private lemma lemma107Idx_withRem_linkEnc (idx : Lemma107Idx) (r : ℕ) :
    ({ idx with rem := r } : Lemma107Idx).linkEnc = idx.linkEnc := rfl

private lemma lemma107Idx_withRem_gapEnc (idx : Lemma107Idx) (r : ℕ) :
    ({ idx with rem := r } : Lemma107Idx).gapEnc = idx.gapEnc := rfl

private lemma lemma107Idx_withRem_pre (D : ℕ → ℕ) (idx : Lemma107Idx) (r : ℕ) :
    Lemma107Pre D { idx with rem := r } = Lemma107Pre D idx := rfl

private lemma lemma107Idx_withRem_ans (D : ℕ → ℕ) (idx : Lemma107Idx) (r : ℕ) (out : List ℕ) :
    IsLemma107Answer D { idx with rem := r } out = IsLemma107Answer D idx out := rfl

private lemma lemma107Idx_withRem_cost (c : ℕ × ℕ → ℕ) (idx : Lemma107Idx) (r : ℕ) :
    lemma107Cost c { idx with rem := r } = lemma107Cost c idx := rfl

private lemma lemma107Cost_mono {c c' : ℕ × ℕ → ℕ} (hle : ∀ x, c x ≤ c' x) (idx : Lemma107Idx) :
    lemma107Cost c idx ≤ lemma107Cost c' idx :=
  Nat.mul_le_mul_right _ (hle (idx.p, idx.n))

section Mono

attribute [local irreducible] Lemma107Idx.cylEnc Lemma107Idx.linkEnc Lemma107Idx.gapEnc
  Lemma107Pre IsLemma107Answer lemma107Cost

private lemma lemma107LetterSpec_pre_eq (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ)
    (ℓ : SurfaceLetter) (idx : Lemma107Idx) (args : List ℕ) :
    (lemma107LetterSpec w D c ℓ).pre idx args =
      ⌜idx.ℓ = ℓ⌝ * (lemma107Spec w D c).pre idx args := by
  simp only [lemma107LetterSpec, lemma107Spec, Assn.mul_iSup]
  congr 1; funext cylPtr; congr 1; funext linkPtr; congr 1; funext gapPtr; congr 1; funext hp
  simp only [← mul_assoc]
  congr 4
  rw [← Assn.pure_and]
  congr 1
  exact congrArg Assn.pure (propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩,
    fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩)

private lemma lemma107LetterSpec_post_eq (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ)
    (ℓ : SurfaceLetter) (idx : Lemma107Idx) (args : List ℕ) (v : ℕ) :
    (lemma107LetterSpec w D c ℓ).post idx args v = (lemma107Spec w D c).post idx args v := rfl

private lemma lemma107Spec_post_mono {w : ℕ} {D : ℕ → ℕ} {c c' : ℕ × ℕ → ℕ}
    (idx : Lemma107Idx) (δ : ℕ) (hcost : lemma107Cost c idx ≤ lemma107Cost c' idx)
    (args : List ℕ) (v : ℕ) :
    (lemma107Spec w D c).post { idx with rem := idx.rem + δ } args v ≤
      (lemma107Spec w D c').post idx args v * Assn.gc := by
  simp only [lemma107Spec, lemma107Idx_withRem_cylEnc, lemma107Idx_withRem_linkEnc,
    lemma107Idx_withRem_gapEnc, lemma107Idx_withRem_cost, lemma107Idx_withRem_ans]
  refine iSup_le fun cylPtr => iSup_le fun linkPtr => iSup_le fun gapPtr => iSup_le fun hp =>
    iSup_le fun outPtr => iSup_le fun out => ?_
  rw [Assn.iSup_mul]; refine le_iSup_of_le cylPtr ?_
  rw [Assn.iSup_mul]; refine le_iSup_of_le linkPtr ?_
  rw [Assn.iSup_mul]; refine le_iSup_of_le gapPtr ?_
  rw [Assn.iSup_mul]; refine le_iSup_of_le hp ?_
  rw [Assn.iSup_mul]; refine le_iSup_of_le outPtr ?_
  rw [Assn.iSup_mul]; refine le_iSup_of_le out ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hargs, hout1, hout2, hv, hans⟩ => ?_
  have hv' : v ≤ hp + lemma107Cost c' idx := le_trans hv (Nat.add_le_add_left hcost hp)
  refine Assn.le_pure_mul ⟨hargs, hout1, hout2, hv', hans⟩ ?_
  simp only [← mul_assoc]
  rw [mul_assoc _ (Assn.free v idx.rem) Assn.gc]
  refine Assn.mul_le_mul_of_le le_rfl ?_
  rw [Assn.free_add']
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free (v + idx.rem) δ)

private lemma lemma107Spec_pre_mono {w : ℕ} {D : ℕ → ℕ} {c c' : ℕ × ℕ → ℕ}
    (idx : Lemma107Idx) (δ : ℕ) (hsum : lemma107Cost c idx + δ = lemma107Cost c' idx)
    (args : List ℕ) :
    (lemma107Spec w D c').pre idx args ≤
      (lemma107Spec w D c).pre { idx with rem := idx.rem + δ } args * Assn.gc := by
  simp only [lemma107Spec, lemma107Idx_withRem_cylEnc, lemma107Idx_withRem_linkEnc,
    lemma107Idx_withRem_gapEnc, lemma107Idx_withRem_pre, lemma107Idx_withRem_cost]
  refine iSup_le fun cylPtr => iSup_le fun linkPtr => iSup_le fun gapPtr => iSup_le fun hp => ?_
  rw [Assn.iSup_mul]; refine le_iSup_of_le cylPtr ?_
  rw [Assn.iSup_mul]; refine le_iSup_of_le linkPtr ?_
  rw [Assn.iSup_mul]; refine le_iSup_of_le gapPtr ?_
  rw [Assn.iSup_mul]; refine le_iSup_of_le hp ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hargs, hpre, hcyl, hlink, hgap, hhp⟩ => ?_
  have hhp' : hp + lemma107Cost c idx + (idx.rem + δ) < 2 ^ w := by wr_omega
  refine Assn.le_pure_mul ⟨hargs, hpre, hcyl, hlink, hgap, hhp'⟩ ?_
  simp only [← mul_assoc]
  have hrem : lemma107Cost c' idx + idx.rem = lemma107Cost c idx + (idx.rem + δ) := by wr_omega
  rw [hrem, mul_assoc _ ($ (lemma107Cost c idx : ℤ)) Assn.gc]
  refine Assn.mul_le_mul_of_le le_rfl ?_
  have hcz : (lemma107Cost c' idx : ℤ) = (lemma107Cost c idx : ℤ) + (δ : ℤ) := by wr_omega
  rw [hcz, Assn.credits_add]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (Nat.cast_nonneg δ))

/-- **Monotonicity of `lemma107LetterSpec` in the cost factor `c`.** The letter `ℓ` stays
fixed. -/
theorem lemma107LetterSpec_mono {w : ℕ} {p : Program} {f : ℕ} {D : ℕ → ℕ} {c c' : ℕ × ℕ → ℕ}
    {ℓ : SurfaceLetter} (hle : ∀ x, c x ≤ c' x)
    (h : Meets w p f (lemma107LetterSpec w D c ℓ)) :
    Meets w p f (lemma107LetterSpec w D c' ℓ) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun idx args => ?_⟩
  have hcost : lemma107Cost c idx ≤ lemma107Cost c' idx := lemma107Cost_mono hle idx
  let δ : ℕ := lemma107Cost c' idx - lemma107Cost c idx
  have hsum : lemma107Cost c idx + δ = lemma107Cost c' idx := Nat.add_sub_of_le hcost
  refine (ht { idx with rem := idx.rem + δ } args).conseq (fun ρ => ?_) (fun o _ => ?_)
  · rw [lemma107LetterSpec_pre_eq, lemma107LetterSpec_pre_eq]
    change ⌜ρ = argRegs args⌝ * (⌜idx.ℓ = ℓ⌝ * (lemma107Spec w D c').pre idx args) ≤
      (⌜ρ = argRegs args⌝ * (⌜idx.ℓ = ℓ⌝ * (lemma107Spec w D c).pre { idx with rem := idx.rem + δ } args)) * Assn.gc
    rw [mul_assoc, mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
      (lemma107Spec_pre_mono idx δ hsum args))
  · rw [lemma107LetterSpec_post_eq, lemma107LetterSpec_post_eq]
    exact lemma107Spec_post_mono idx δ hcost args o.value

end Mono

/-! ## Entry dispatching on the surface letter -/

/-- Entry procedure of the program of Lemma 10.7 (`lem:band-step`) for one
letter: inspects `code` and dispatches to `crossP` if `code = SurfaceLetter.crosscap.code`
(`1`) or `handleP` otherwise (`0`), returning the result. -/
wram_def bandLetterRun (crossP handleP : ℕ)
    (p, n, c, code, r, cylPtr, cylLen, linkPtr, linkLen, gapPtr, hp) {
  if code == {SurfaceLetter.crosscap.code} {
    res := crossP(p, n, c, code, r, cylPtr, cylLen, linkPtr, linkLen, gapPtr, hp)
    return res
  } else {
    res := handleP(p, n, c, code, r, cylPtr, cylLen, linkPtr, linkLen, gapPtr, hp)
    return res
  }
}

/-- `bandLetterRun` is deterministic (`Stmt.NoRand`). -/
theorem bandLetterRun_noRand (crossP handleP : ℕ) :
    (bandLetterRun crossP handleP).NoRand := by
  unfold bandLetterRun; simp [Stmt.NoRand]

private lemma lemma107Cost_add_const (c : ℕ × ℕ → ℕ) (k : ℕ) (idx : Lemma107Idx) :
    lemma107Cost (fun pn => c pn + k) idx =
      lemma107Cost c idx + k * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
  simp only [lemma107Cost, Nat.add_mul]

private lemma lemma107Pre_n_ge (D : ℕ → ℕ) (idx : Lemma107Idx) (h : Lemma107Pre D idx) :
    10 ≤ idx.n :=
  h.2.1

private lemma surfaceLetter_eq_crosscap_of_code {ℓ : SurfaceLetter}
    (h : ℓ.code = SurfaceLetter.crosscap.code) : ℓ = .crosscap := by
  cases ℓ <;> simp [SurfaceLetter.code] at h ⊢

private lemma surfaceLetter_eq_handle_of_code_ne {ℓ : SurfaceLetter}
    (h : ℓ.code ≠ SurfaceLetter.crosscap.code) : ℓ = .handle := by
  cases ℓ <;> simp [SurfaceLetter.code] at h ⊢

section Dispatch

attribute [local irreducible] encodeCylinder Lemma107Pre IsLemma107Answer

/-- **Correctness and time bound of `bandLetterRun`.** Given procedures `crossP` and `handleP`
meeting `lemma107LetterSpec w D c .crosscap` and `lemma107LetterSpec w D c .handle`,
`bandLetterRun crossP handleP` meets `lemma107Spec w D (fun pn => c pn + 20)`. -/
theorem bandLetterRun_meets {w : ℕ} {prog : Program} {f crossP handleP : ℕ}
    {D : ℕ → ℕ} {c : ℕ × ℕ → ℕ}
    (hf : prog.procs[f]? = some (bandLetterRun crossP handleP))
    (hCross : Meets w prog crossP (lemma107LetterSpec w D c .crosscap))
    (hHandle : Meets w prog handleP (lemma107LetterSpec w D c .handle)) :
    Meets w prog f (lemma107Spec w D (fun pn => c pn + 20)) := by
  sep_enter idx with hpre hcyl hlink hgap hhp
  have hn10 : 10 ≤ idx.n := lemma107Pre_n_ge D idx hpre
  have hcodeLt : SurfaceLetter.crosscap.code < 2 ^ w := by
    change 1 < 2 ^ w; wr_omega
  wr_set δ : ℕ := 20 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)
  have hcostEq : lemma107Cost (fun pn => c pn + 20) idx = lemma107Cost c idx + δ :=
    lemma107Cost_add_const c 20 idx
  have hδ20 : 20 ≤ δ := by dsimp only [δ]; wr_omega
  let idx' : Lemma107Idx := { idx with rem := idx.rem + δ }
  have hcostIdx' : lemma107Cost c idx' = lemma107Cost c idx := rfl
  have hpre' : Lemma107Pre D idx' := (lemma107Idx_withRem_pre D idx (idx.rem + δ)).mpr hpre
  have hhp' : hp + lemma107Cost c idx' + idx'.rem < 2 ^ w := by
    change hp + lemma107Cost c idx + (idx.rem + δ) < 2 ^ w; wr_omega
  -- the cylinder and link encodings fit in a word under `idx'`
  have hcyl' : cylPtr + idx'.cylEnc.length < 2 ^ w := hcyl
  have hlink' : linkPtr + idx'.linkEnc.length < 2 ^ w := hlink
  have hfreeEq : lemma107Cost (fun pn => c pn + 20) idx + idx.rem =
      lemma107Cost c idx' + idx'.rem := by
    change lemma107Cost (fun pn => c pn + 20) idx + idx.rem =
      lemma107Cost c idx + (idx.rem + δ)
    wr_omega
  rw [hfreeEq]
  sep_step -- if code == SurfaceLetter.crosscap.code
  · have hℓ : idx'.ℓ = .crosscap := surfaceLetter_eq_crosscap_of_code ‹_›
    sep_step from idx' with _ _ hres1 hres2 hres3 hans
    have hres3' : res ≤ hp + lemma107Cost (fun pn => c pn + 20) idx := by wr_omega
    have hans' : IsLemma107Answer D idx out :=
      (lemma107Idx_withRem_ans D idx (idx.rem + δ) out).mp hans
    sep_apply Assn.free_add' res idx.rem δ
    sep_step -- return res
  · have hℓ : idx'.ℓ = .handle := surfaceLetter_eq_handle_of_code_ne ‹_›
    sep_step from idx' with _ _ hres1 hres2 hres3 hans
    have hres3' : res ≤ hp + lemma107Cost (fun pn => c pn + 20) idx := by wr_omega
    have hans' : IsLemma107Answer D idx out :=
      (lemma107Idx_withRem_ans D idx (idx.rem + δ) out).mp hans
    sep_apply Assn.free_add' res idx.rem δ
    sep_step -- return res

end Dispatch

/-! ## Assembled module and contract from two letter modules -/

/-- The assembled module of Lemma 10.7 for one letter: the dispatcher `"bandLetterRun"`, the
crosscap module `mCross` prefixed with `"l107c:"`, the handle module `mHandle` prefixed with
`"l107h:"`, and the constant-evaluator module `mConst` prefixed with `"l107d:"`. -/
def lemma107AsmMod (eCross eHandle : String) (mCross mHandle mConst : Module String) :
    Module String :=
  ⟨("bandLetterRun",
      fun idx => bandLetterRun (idx ("l107c:" ++ eCross)) (idx ("l107h:" ++ eHandle))) ::
    ((renameModule ("l107c:" ++ ·) mCross).procs ++
     (renameModule ("l107h:" ++ ·) mHandle).procs ++
     (renameModule ("l107d:" ++ ·) mConst).procs)⟩

theorem lemma107AsmMod_names (eCross eHandle : String) (mCross mHandle mConst : Module String) :
    (lemma107AsmMod eCross eHandle mCross mHandle mConst).names =
      "bandLetterRun" ::
        ((renameModule ("l107c:" ++ ·) mCross).names ++
         (renameModule ("l107h:" ++ ·) mHandle).names ++
         (renameModule ("l107d:" ++ ·) mConst).names) := by
  simp [lemma107AsmMod, Module.names, List.map_append]

private theorem lemma107Asm_prefix_inj (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem lemma107Asm_rename_pref {pfx : String} (hpfx : pfx.toList.length = 6)
    (m : Module String) :
    ∀ y ∈ (renameModule (pfx ++ ·) m).names, y.toList.take 6 = pfx.toList := by
  intro y hy
  rw [renameModule_names, List.mem_map] at hy
  obtain ⟨s, -, rfl⟩ := hy
  rw [String.toList_append]
  exact List.take_left' hpfx

private theorem lemma107Asm_nodup_append {pfx : String} {l r : List String}
    (hl : l.Nodup) (hr : r.Nodup)
    (hla : ∀ y ∈ l, y.toList.take 6 = pfx.toList)
    (hra : ∀ y ∈ r, y.toList.take 6 ≠ pfx.toList) : (l ++ r).Nodup := by
  rw [List.nodup_append]
  refine ⟨hl, hr, fun x hx y hy hxy => ?_⟩
  subst hxy
  exact hra x hy (hla x hx)

private theorem lemma107Asm_ne_of_pref {a b : String} {l : List String}
    (hl : ∀ y ∈ l, y.toList.take 6 = b.toList) (hab : b.toList ≠ a.toList) :
    ∀ y ∈ l, y.toList.take 6 ≠ a.toList :=
  fun y hy h => hab ((hl y hy).symm.trans h)

theorem lemma107AsmMod_names_nodup (eCross eHandle : String)
    {mCross mHandle mConst : Module String}
    (hCross : mCross.names.Nodup) (hHandle : mHandle.names.Nodup) (hConst : mConst.names.Nodup) :
    (lemma107AsmMod eCross eHandle mCross mHandle mConst).names.Nodup := by
  have pC := lemma107Asm_rename_pref (pfx := "l107c:") (by decide) mCross
  have pH := lemma107Asm_rename_pref (pfx := "l107h:") (by decide) mHandle
  have pD := lemma107Asm_rename_pref (pfx := "l107d:") (by decide) mConst
  have nC := renameModule_names_nodup (lemma107Asm_prefix_inj "l107c:") hCross
  have nH := renameModule_names_nodup (lemma107Asm_prefix_inj "l107h:") hHandle
  have nD := renameModule_names_nodup (lemma107Asm_prefix_inj "l107d:") hConst
  have hHD : ((renameModule ("l107h:" ++ ·) mHandle).names ++
      (renameModule ("l107d:" ++ ·) mConst).names).Nodup :=
    lemma107Asm_nodup_append nH nD pH (lemma107Asm_ne_of_pref pD (by decide))
  have hCHD : ((renameModule ("l107c:" ++ ·) mCross).names ++
      ((renameModule ("l107h:" ++ ·) mHandle).names ++
        (renameModule ("l107d:" ++ ·) mConst).names)).Nodup := by
    refine lemma107Asm_nodup_append nC hHD pC fun y hy => ?_
    rcases List.mem_append.mp hy with hy | hy
    · exact lemma107Asm_ne_of_pref pH (by decide) y hy
    · exact lemma107Asm_ne_of_pref pD (by decide) y hy
  rw [lemma107AsmMod_names, List.append_assoc, List.nodup_cons]
  refine ⟨fun hmem => ?_, hCHD⟩
  rcases List.mem_append.mp hmem with hy | hy
  · have h5 := pC _ hy; revert h5; decide
  · rcases List.mem_append.mp hy with hy | hy
    · have h5 := pH _ hy; revert h5; decide
    · have h5 := pD _ hy; revert h5; decide

theorem lemma107AsmMod_noRand (eCross eHandle : String) {mCross mHandle mConst : Module String}
    (hCross : mCross.NoRand) (hHandle : mHandle.NoRand) (hConst : mConst.NoRand) :
    (lemma107AsmMod eCross eHandle mCross mHandle mConst).NoRand := by
  intro q hq idx
  simp only [lemma107AsmMod, List.mem_cons, List.mem_append] at hq
  rcases hq with rfl | (hq | hq) | hq
  · exact bandLetterRun_noRand _ _
  · exact renameModule_noRand _ hCross q hq idx
  · exact renameModule_noRand _ hHandle q hq idx
  · exact renameModule_noRand _ hConst q hq idx

/-- **Word-RAM contract `Lemma107Contract (Lemma107Hyp.ofLetters lemma107Letter)` from two letter
modules** (Lemma 10.7, `lem:band-step`).

Given deterministic modules `mCross` and `mHandle` whose entries `eCross` and `eHandle` meet
`lemma107LetterSpec w wallBandStepD cCross .crosscap` and
`lemma107LetterSpec w wallBandStepD cHandle .handle` for computable cost factors `cCross` and
`cHandle`, assembles one deterministic module with entry `"bandLetterRun"` and constant entry
`"l107d:" ++ eConst` (from `exists_bandConst_of_computable wallBandStepD_computable`) meeting
`Lemma107Contract (Lemma107Hyp.ofLetters lemma107Letter)`. Because each sub-module is prefixed
via `renameModule`, no name-disjointness hypothesis between `mCross`, `mHandle`, and the
constant module is needed. -/
theorem lemma107Contract_of_letters
    {cCross cHandle : ℕ × ℕ → ℕ} (hcCross : Computable cCross) (hcHandle : Computable cHandle)
    {mCross mHandle : Module String} {eCross eHandle : String}
    (hCrossNR : mCross.NoRand) (hCrossND : mCross.names.Nodup) (_heCross : eCross ∈ mCross.names)
    (hCrossM : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mCross.Placed p idx →
      Meets w p (idx eCross) (lemma107LetterSpec w wallBandStepD cCross .crosscap))
    (hHandleNR : mHandle.NoRand) (hHandleND : mHandle.names.Nodup)
    (_heHandle : eHandle ∈ mHandle.names)
    (hHandleM : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mHandle.Placed p idx →
      Meets w p (idx eHandle) (lemma107LetterSpec w wallBandStepD cHandle .handle)) :
    Lemma107Contract (Lemma107Hyp.ofLetters lemma107Letter) := by
  obtain ⟨T_D, hTD, mConst, eConst, hConstNR, hConstND, heConst, hConstM⟩ :=
    exists_bandConst_of_computable wallBandStepD_computable
  let cMax : ℕ × ℕ → ℕ := fun pn => max (cCross pn) (cHandle pn)
  have hcMax : Computable cMax := Primrec.nat_max.to_comp.comp hcCross hcHandle
  let cAll : ℕ × ℕ → ℕ := fun pn => cMax pn + 20
  have hcAll : Computable cAll := Primrec.nat_add.to_comp.comp hcMax (Computable.const 20)
  refine ⟨cAll, T_D, hcAll, hTD, lemma107AsmMod eCross eHandle mCross mHandle mConst,
    "bandLetterRun", "l107d:" ++ eConst,
    lemma107AsmMod_noRand eCross eHandle hCrossNR hHandleNR hConstNR,
    lemma107AsmMod_names_nodup eCross eHandle hCrossND hHandleND hConstND,
    by rw [lemma107AsmMod_names]; exact List.mem_cons_self .., ?_, fun w p idx hpl => ?_⟩
  · rw [lemma107AsmMod_names]
    refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
    rw [renameModule_names]
    exact List.mem_map_of_mem heConst
  · rw [lemma107OfLetters_D]
    have hpEntry : p.procs[idx "bandLetterRun"]? =
        some (bandLetterRun (idx ("l107c:" ++ eCross)) (idx ("l107h:" ++ eHandle))) :=
      hpl.get (n := "bandLetterRun")
        (b := fun i => bandLetterRun (i ("l107c:" ++ eCross)) (i ("l107h:" ++ eHandle)))
        (by first | mem_step | simp [lemma107AsmMod])
    have hpCross : mCross.Placed p (idx ∘ ("l107c:" ++ ·)) :=
      placed_of_renameModule (fun n b hq => hpl n b (by first | mem_step | simp [lemma107AsmMod, hq]))
    have hpHandle : mHandle.Placed p (idx ∘ ("l107h:" ++ ·)) :=
      placed_of_renameModule (fun n b hq => hpl n b (by first | mem_step | simp [lemma107AsmMod, hq]))
    have hpConst : mConst.Placed p (idx ∘ ("l107d:" ++ ·)) :=
      placed_of_renameModule (fun n b hq => hpl n b (by first | mem_step | simp [lemma107AsmMod, hq]))
    have hCM : Meets w p (idx ("l107c:" ++ eCross))
        (lemma107LetterSpec w wallBandStepD cMax .crosscap) :=
      lemma107LetterSpec_mono (fun pn => le_max_left _ _) (hCrossM w p _ hpCross)
    have hHM : Meets w p (idx ("l107h:" ++ eHandle))
        (lemma107LetterSpec w wallBandStepD cMax .handle) :=
      lemma107LetterSpec_mono (fun pn => le_max_right _ _) (hHandleM w p _ hpHandle)
    exact ⟨bandLetterRun_meets hpEntry hCM hHM, hConstM w p _ hpConst⟩

end

end MinorDecomp
