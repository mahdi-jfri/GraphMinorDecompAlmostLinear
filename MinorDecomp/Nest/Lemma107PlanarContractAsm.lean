/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107PlanarData
public import MinorDecomp.Nest.Lemma108Contract
import MinorDecomp.Drivers.BandConst
import all MinorDecomp.Nest.Lemma107BandResult
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Assembly of `Lemma107PlanarContract` from the Picture and Children Entries

This file assembles the Word-RAM contract `Lemma107PlanarContract lemma107Planar` for **Lemma 10.7**
in the planar case `AA^R` (`lem:band-step` of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)) from separate
modules for the drawing entry (`planarPictureSpec`) and the children entry (`planarChildrenSpec`).

1. `lemma107Planar_D`: `lemma107Planar.D = wallBandStepD`.
2. `planarPictureSpec_mono` and `planarChildrenSpec_mono`: monotonicity of `planarPictureSpec`
   and `planarChildrenSpec` in the cost factor `c`.
3. `lemma107PlanarAsmMod` and `lemma107PlanarContract_of_entries`: the assembled deterministic
   module and contract `Lemma107PlanarContract lemma107Planar` from the two entry modules and
   `exists_bandConst_of_computable`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

private theorem lemma107Planar_D_aux : lemma107Planar.D = wallBandStepD := rfl

/-- The constant `lemma107Planar.D` equals `wallBandStepD` (definitionally `lemma107PlanarD`). -/
theorem lemma107Planar_D : lemma107Planar.D = wallBandStepD := lemma107Planar_D_aux

private lemma planarPictureCost_mono {c c' : ℕ × ℕ → ℕ} (hle : ∀ x, c x ≤ c' x)
    (I : Lemma107PlanarInput) :
    planarPictureCost c I ≤ planarPictureCost c' I :=
  Nat.mul_le_mul_right _ (hle (I.p, I.n))

private lemma planarChildrenIdx_withRem_drEnc {D : ℕ → ℕ} (idx : PlanarChildrenIdx D) (r : ℕ) :
    ({ idx with rem := r } : PlanarChildrenIdx D).drEnc = idx.drEnc := rfl

private lemma planarChildrenIdx_withRem_asgEnc {D : ℕ → ℕ} (idx : PlanarChildrenIdx D) (r : ℕ) :
    ({ idx with rem := r } : PlanarChildrenIdx D).asgEnc = idx.asgEnc := rfl

private lemma planarChildrenIdx_withRem_pre {D : ℕ → ℕ} (idx : PlanarChildrenIdx D) (r : ℕ) :
    ({ idx with rem := r } : PlanarChildrenIdx D).Pre = idx.Pre := rfl

private lemma planarChildrenIdx_withRem_cost {D : ℕ → ℕ} (c : ℕ × ℕ → ℕ)
    (idx : PlanarChildrenIdx D) (r : ℕ) :
    ({ idx with rem := r } : PlanarChildrenIdx D).cost c = idx.cost c := rfl

private lemma planarChildrenIdx_withRem_ans {D : ℕ → ℕ} (idx : PlanarChildrenIdx D) (r : ℕ)
    (out : List ℕ) :
    IsPlanarChildrenAnswer { idx with rem := r } out = IsPlanarChildrenAnswer idx out := rfl

private lemma planarChildrenCost_mono {D : ℕ → ℕ} {c c' : ℕ × ℕ → ℕ} (hle : ∀ x, c x ≤ c' x)
    (idx : PlanarChildrenIdx D) :
    idx.cost c ≤ idx.cost c' :=
  Nat.mul_le_mul_right _ (hle (idx.I.p, idx.I.n))

section PlanarMono

attribute [local irreducible] Lemma107PlanarInput.enc Lemma107PlanarInput.Pre
  IsPlanarPictureAnswer planarPictureCost
  PlanarChildrenIdx.drEnc PlanarChildrenIdx.asgEnc PlanarChildrenIdx.Pre
  PlanarChildrenIdx.cost IsPlanarChildrenAnswer

/-- **Monotonicity of `planarPictureSpec` in the cost factor `c`.** If a procedure meets
`planarPictureSpec w D c` and `c ≤ c'` pointwise, then it also meets `planarPictureSpec w D c'`:
the extra free memory `planarPictureCost c' I - planarPictureCost c I` is folded into the
caller's `rem` and dropped to `Assn.gc` on return, and the extra credits are dropped to
`Assn.gc`. -/
theorem planarPictureSpec_mono {w : ℕ} {p : Program} {f : ℕ} {D : ℕ → ℕ} {c c' : ℕ × ℕ → ℕ}
    (hle : ∀ x, c x ≤ c' x) (h : Meets w p f (planarPictureSpec w D c)) :
    Meets w p f (planarPictureSpec w D c') := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨I, rem⟩ args => ?_⟩
  have hcost : planarPictureCost c I ≤ planarPictureCost c' I := planarPictureCost_mono hle I
  let δ : ℕ := planarPictureCost c' I - planarPictureCost c I
  have hsum : planarPictureCost c I + δ = planarPictureCost c' I := Nat.add_sub_of_le hcost
  refine (ht (I, rem + δ) args).conseq (fun ρ => ?_) (fun o _ => ?_)
  · rw [mul_assoc]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    simp only [planarPictureSpec]
    refine iSup_le fun inPtr => iSup_le fun hp => ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le inPtr ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le hp ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hpre, hin, hhp⟩ => ?_
    have hhp' : hp + planarPictureCost c I + (rem + δ) < 2 ^ w := by wr_omega
    refine Assn.le_pure_mul ⟨hargs, hpre, hin, hhp'⟩ ?_
    simp only [← mul_assoc]
    have hrem : planarPictureCost c' I + rem = planarPictureCost c I + (rem + δ) := by wr_omega
    rw [hrem, mul_assoc _ ($ (planarPictureCost c I : ℤ)) Assn.gc]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    have hcz : (planarPictureCost c' I : ℤ) = (planarPictureCost c I : ℤ) + (δ : ℤ) := by wr_omega
    rw [hcz, Assn.credits_add]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (Nat.cast_nonneg δ))
  · simp only [planarPictureSpec]
    refine iSup_le fun inPtr => iSup_le fun hp => iSup_le fun outPtr => iSup_le fun out => ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le inPtr ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le hp ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le outPtr ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le out ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hout1, hout2, hv, hans⟩ => ?_
    have hv' : o.value ≤ hp + planarPictureCost c' I :=
      le_trans hv (Nat.add_le_add_left hcost hp)
    refine Assn.le_pure_mul ⟨hargs, hout1, hout2, hv', hans⟩ ?_
    simp only [← mul_assoc]
    rw [mul_assoc _ (Assn.free o.value rem) Assn.gc]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    rw [Assn.free_add']
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free (o.value + rem) δ)

/-- **Monotonicity of `planarChildrenSpec` in the cost factor `c`.** If a procedure meets
`planarChildrenSpec w D c` and `c ≤ c'` pointwise, then it also meets
`planarChildrenSpec w D c'`: the extra free memory `idx.cost c' - idx.cost c` is folded into
`idx.rem` and dropped to `Assn.gc` on return, and the extra credits are dropped to `Assn.gc`. -/
theorem planarChildrenSpec_mono {w : ℕ} {p : Program} {f : ℕ} {D : ℕ → ℕ} {c c' : ℕ × ℕ → ℕ}
    (hle : ∀ x, c x ≤ c' x) (h : Meets w p f (planarChildrenSpec w D c)) :
    Meets w p f (planarChildrenSpec w D c') := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun idx args => ?_⟩
  have hcost : idx.cost c ≤ idx.cost c' := planarChildrenCost_mono hle idx
  let δ : ℕ := idx.cost c' - idx.cost c
  have hsum : idx.cost c + δ = idx.cost c' := Nat.add_sub_of_le hcost
  refine (ht { idx with rem := idx.rem + δ } args).conseq (fun ρ => ?_) (fun o _ => ?_)
  · rw [mul_assoc]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    simp only [planarChildrenSpec, planarChildrenIdx_withRem_drEnc,
      planarChildrenIdx_withRem_asgEnc, planarChildrenIdx_withRem_pre,
      planarChildrenIdx_withRem_cost]
    refine iSup_le fun inPtr => iSup_le fun drPtr => iSup_le fun asgPtr => iSup_le fun hp => ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le inPtr ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le drPtr ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le asgPtr ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le hp ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hpre, hin, hdr, hasg, hhp⟩ => ?_
    have hhp' : hp + idx.cost c + (idx.rem + δ) < 2 ^ w := by wr_omega
    refine Assn.le_pure_mul ⟨hargs, hpre, hin, hdr, hasg, hhp'⟩ ?_
    simp only [← mul_assoc]
    have hrem : idx.cost c' + idx.rem = idx.cost c + (idx.rem + δ) := by wr_omega
    rw [hrem, mul_assoc _ ($ (idx.cost c : ℤ)) Assn.gc]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    have hcz : (idx.cost c' : ℤ) = (idx.cost c : ℤ) + (δ : ℤ) := by wr_omega
    rw [hcz, Assn.credits_add]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (Nat.cast_nonneg δ))
  · simp only [planarChildrenSpec, planarChildrenIdx_withRem_drEnc,
      planarChildrenIdx_withRem_asgEnc, planarChildrenIdx_withRem_cost,
      planarChildrenIdx_withRem_ans]
    refine iSup_le fun inPtr => iSup_le fun drPtr => iSup_le fun asgPtr => iSup_le fun hp =>
      iSup_le fun outPtr => iSup_le fun out => ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le inPtr ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le drPtr ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le asgPtr ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le hp ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le outPtr ?_
    rw [Assn.iSup_mul]; refine le_iSup_of_le out ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hout1, hout2, hv, hans⟩ => ?_
    have hv' : o.value ≤ hp + idx.cost c' := le_trans hv (Nat.add_le_add_left hcost hp)
    refine Assn.le_pure_mul ⟨hargs, hout1, hout2, hv', hans⟩ ?_
    simp only [← mul_assoc]
    rw [mul_assoc _ (Assn.free o.value idx.rem) Assn.gc]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    rw [Assn.free_add']
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free (o.value + idx.rem) δ)

end PlanarMono

/-! ## Assembled module and contract from picture and children entries -/

/-- The assembled module of Lemma 10.7 for the planar kind: the picture module `mP` prefixed
with `"l107p:"`, the children module `mC` prefixed with `"l107c:"`, and the constant-evaluator
module `mConst` prefixed with `"l107d:"`. -/
def lemma107PlanarAsmMod (mP mC mConst : Module String) : Module String :=
  ⟨(renameModule ("l107p:" ++ ·) mP).procs ++
   (renameModule ("l107c:" ++ ·) mC).procs ++
   (renameModule ("l107d:" ++ ·) mConst).procs⟩

theorem lemma107PlanarAsmMod_names (mP mC mConst : Module String) :
    (lemma107PlanarAsmMod mP mC mConst).names =
      (renameModule ("l107p:" ++ ·) mP).names ++
      (renameModule ("l107c:" ++ ·) mC).names ++
      (renameModule ("l107d:" ++ ·) mConst).names := by
  simp [lemma107PlanarAsmMod, Module.names, List.map_append]

private theorem lemma107PlanarAsm_prefix_inj (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem lemma107PlanarAsm_rename_pref {pfx : String} (hpfx : pfx.toList.length = 6)
    (m : Module String) :
    ∀ y ∈ (renameModule (pfx ++ ·) m).names, y.toList.take 6 = pfx.toList := by
  intro y hy
  rw [renameModule_names, List.mem_map] at hy
  obtain ⟨s, -, rfl⟩ := hy
  rw [String.toList_append]
  exact List.take_left' hpfx

private theorem lemma107PlanarAsm_nodup_append {pfx : String} {l r : List String}
    (hl : l.Nodup) (hr : r.Nodup)
    (hla : ∀ y ∈ l, y.toList.take 6 = pfx.toList)
    (hra : ∀ y ∈ r, y.toList.take 6 ≠ pfx.toList) : (l ++ r).Nodup := by
  rw [List.nodup_append]
  refine ⟨hl, hr, fun x hx y hy hxy => ?_⟩
  subst hxy
  exact hra x hy (hla x hx)

private theorem lemma107PlanarAsm_ne_of_pref {a b : String} {l : List String}
    (hl : ∀ y ∈ l, y.toList.take 6 = b.toList) (hab : b.toList ≠ a.toList) :
    ∀ y ∈ l, y.toList.take 6 ≠ a.toList :=
  fun y hy h => hab ((hl y hy).symm.trans h)

theorem lemma107PlanarAsmMod_names_nodup {mP mC mConst : Module String}
    (hP : mP.names.Nodup) (hC : mC.names.Nodup) (hConst : mConst.names.Nodup) :
    (lemma107PlanarAsmMod mP mC mConst).names.Nodup := by
  have pP := lemma107PlanarAsm_rename_pref (pfx := "l107p:") (by decide) mP
  have pC := lemma107PlanarAsm_rename_pref (pfx := "l107c:") (by decide) mC
  have pD := lemma107PlanarAsm_rename_pref (pfx := "l107d:") (by decide) mConst
  have nP := renameModule_names_nodup (lemma107PlanarAsm_prefix_inj "l107p:") hP
  have nC := renameModule_names_nodup (lemma107PlanarAsm_prefix_inj "l107c:") hC
  have nD := renameModule_names_nodup (lemma107PlanarAsm_prefix_inj "l107d:") hConst
  have hCD : ((renameModule ("l107c:" ++ ·) mC).names ++
      (renameModule ("l107d:" ++ ·) mConst).names).Nodup :=
    lemma107PlanarAsm_nodup_append nC nD pC (lemma107PlanarAsm_ne_of_pref pD (by decide))
  rw [lemma107PlanarAsmMod_names, List.append_assoc]
  refine lemma107PlanarAsm_nodup_append nP hCD pP fun y hy => ?_
  rcases List.mem_append.mp hy with hy | hy
  · exact lemma107PlanarAsm_ne_of_pref pC (by decide) y hy
  · exact lemma107PlanarAsm_ne_of_pref pD (by decide) y hy

theorem lemma107PlanarAsmMod_noRand {mP mC mConst : Module String}
    (hP : mP.NoRand) (hC : mC.NoRand) (hConst : mConst.NoRand) :
    (lemma107PlanarAsmMod mP mC mConst).NoRand := by
  intro q hq idx
  simp only [lemma107PlanarAsmMod, List.mem_append] at hq
  rcases hq with (hq | hq) | hq
  · exact renameModule_noRand _ hP q hq idx
  · exact renameModule_noRand _ hC q hq idx
  · exact renameModule_noRand _ hConst q hq idx

/-- **Word-RAM contract `Lemma107PlanarContract lemma107Planar` from picture and children entry
modules** (Lemma 10.7, `lem:band-step`, planar case `AA^R`).

Given deterministic modules `mP` and `mC` whose entries `eP` and `eC` meet
`planarPictureSpec w wallBandStepD cP` and `planarChildrenSpec w wallBandStepD cC` for
computable cost factors `cP` and `cC`, assembles one deterministic module with entries
`"l107p:" ++ eP`, `"l107c:" ++ eC`, and `"l107d:" ++ eConst` (from
`exists_bandConst_of_computable wallBandStepD_computable`) meeting
`Lemma107PlanarContract lemma107Planar` with cost factor `fun x => max (cP x) (cC x)`. -/
theorem lemma107PlanarContract_of_entries
    {cP cC : ℕ × ℕ → ℕ} (hcP : Computable cP) (hcC : Computable cC)
    {mP mC : Module String} {eP eC : String}
    (hPNR : mP.NoRand) (hPND : mP.names.Nodup) (heP : eP ∈ mP.names)
    (hPM : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mP.Placed p idx →
      Meets w p (idx eP) (planarPictureSpec w wallBandStepD cP))
    (hCNR : mC.NoRand) (hCND : mC.names.Nodup) (heC : eC ∈ mC.names)
    (hCM : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mC.Placed p idx →
      Meets w p (idx eC) (planarChildrenSpec w wallBandStepD cC)) :
    Lemma107PlanarContract lemma107Planar := by
  obtain ⟨T_D, hTD, mConst, eConst, hConstNR, hConstND, heConst, hConstM⟩ :=
    exists_bandConst_of_computable wallBandStepD_computable
  let cMax : ℕ × ℕ → ℕ := fun x => max (cP x) (cC x)
  have hcMax : Computable cMax := Primrec.nat_max.to_comp.comp hcP hcC
  refine ⟨cMax, T_D, hcMax, hTD, lemma107PlanarAsmMod mP mC mConst,
    "l107p:" ++ eP, "l107c:" ++ eC, "l107d:" ++ eConst,
    lemma107PlanarAsmMod_noRand hPNR hCNR hConstNR,
    lemma107PlanarAsmMod_names_nodup hPND hCND hConstND,
    ?_, ?_, ?_, fun w p idx hpl => ?_⟩
  · rw [lemma107PlanarAsmMod_names]
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [renameModule_names]
    exact List.mem_map_of_mem heP
  · rw [lemma107PlanarAsmMod_names]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [renameModule_names]
    exact List.mem_map_of_mem heC
  · rw [lemma107PlanarAsmMod_names]
    refine List.mem_append_right _ ?_
    rw [renameModule_names]
    exact List.mem_map_of_mem heConst
  · rw [lemma107Planar_D]
    have hpP : mP.Placed p (idx ∘ ("l107p:" ++ ·)) :=
      placed_of_renameModule (fun n b hq => hpl n b (by first | mem_step | simp [lemma107PlanarAsmMod, hq]))
    have hpC : mC.Placed p (idx ∘ ("l107c:" ++ ·)) :=
      placed_of_renameModule (fun n b hq => hpl n b (by first | mem_step | simp [lemma107PlanarAsmMod, hq]))
    have hpConst : mConst.Placed p (idx ∘ ("l107d:" ++ ·)) :=
      placed_of_renameModule (fun n b hq => hpl n b (by first | mem_step | simp [lemma107PlanarAsmMod, hq]))
    exact ⟨planarPictureSpec_mono (fun x => le_max_left _ _) (hPM w p _ hpP),
      planarChildrenSpec_mono (fun x => le_max_right _ _) (hCM w p _ hpC),
      hConstM w p _ hpConst⟩

end

end MinorDecomp
