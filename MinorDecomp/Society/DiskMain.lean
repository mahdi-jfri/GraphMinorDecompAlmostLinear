module

public import MinorDecomp.Society.DiskSupplied
public import MinorDecomp.Society.LinkedBagAlgo
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`) — Top-level unsupplied-`B` procedure

Implements `diskMain` and proves `diskMain_meets`, meeting `diskSpec w (diskBudget tLb)` for
**Lemma 8.3 (A vortex-free disk test)** (`lem:r5s-rural`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*:

* When `|Ω| < 4`, invokes `emitSmallDisk` (`DiskAlgoParts1.lean`) to return `B = Ω` and the
  one-cell vortex-free disk rendition `smallDiskRendition S`.
* When `4 ≤ |Ω|`, invokes `lemma_8_2_a_algo` at `k = 4` to obtain a 4-linked bag `B ⊇ Ω`
  (satisfying `DiskBagGuarantees S B` by `lemma_8_2_c`), then invokes `diskSuppliedMain` on
  `(S, B)` and writes the 4-word header `[flag, bPtr, outPtr, outLen]` at `hp..hp+3`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Every 4-linked bag `B ⊇ Ω` satisfies `DiskBagGuarantees S B` by Lemma 8.2(c). -/
theorem diskBagGuarantees_of_linkedBag {S : Society} {B : Finset ℕ}
    (hS : S.IsValid) (hB : IsLinkedBag S.graph S.sites.toFinset B 4) :
    DiskBagGuarantees S B :=
  ⟨hB, fun _ hUne hUB hUΩ => lemma_8_2_c hS.1 hB.1 hB.2.1 hB.2.2.2 hUne hUB hUΩ⟩

/-- Any supplied-`B` result for `4 ≤ |Ω|` implies `DiskResult S B res`. -/
theorem diskResult_of_supplied {S : Society} {B : Finset ℕ} {res : Option Rendition}
    (hΩ4 : 4 ≤ S.sites.length) (hres : DiskSuppliedResult S B res) :
    DiskResult S B res := by
  cases res with
  | none => exact hres
  | some R =>
    obtain ⟨hR, hOrd, hCells, hMap⟩ := hres
    exact ⟨hR, hOrd, hCells.1, fun hle => absurd hle (by wr_omega), fun _ => ⟨hCells, hMap⟩⟩

/-- Monotonicity of `diskSuppliedSpec w C` in the linear budget constant `C`. -/
theorem diskSuppliedSpec_mono {w C₁ C₂ : ℕ} {p : Program} {f : ℕ}
    (hle : C₁ ≤ C₂) (h : Meets w p f (diskSuppliedSpec w C₁)) :
    Meets w p f (diskSuppliedSpec w C₂) := by
  obtain ⟨body, hbody, htri⟩ := h
  refine ⟨body, hbody, fun ⟨S, B, M_B, r⟩ args => ?_⟩
  wr_set δ := (C₂ - C₁) * (S.size + 1)
  have hCeq : C₁ * (S.size + 1) + δ = C₂ * (S.size + 1) := by
    dsimp only [δ]; rw [← Nat.add_mul, Nat.add_sub_of_le hle]
  refine (htri (S, B, M_B, δ + r) args).conseq ?_ ?_
  · intro ρ
    have hpre : (diskSuppliedSpec w C₂).pre (S, B, M_B, r) args ≤
        (diskSuppliedSpec w C₁).pre (S, B, M_B, δ + r) args * Assn.gc := by
      dsimp only [diskSuppliedSpec]
      refine iSup_le fun a => iSup_le fun mbPtr => iSup_le fun hp0 => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hpure => ?_
      obtain ⟨hargs, hS, hΩ4, hMlen, hMset, hB, haFit, hmbFit, hhpFit⟩ := hpure
      have hcred_split : ($ (C₂ * (S.size + 1) : ℤ) : Assn) =
          $ (C₁ * (S.size + 1) : ℤ) * $ (δ : ℤ) := by
        rw [← Assn.credits_add]; congr 1
        zify at hCeq; wr_linarith only [hCeq]
      have hcred_gc : ($ (δ : ℤ) : Assn) ≤ Assn.gc := fun _ _ ⟨_, hc⟩ => hc ▸ Int.natCast_nonneg δ
      have hfree_eq : Assn.free hp0 (C₂ * (S.size + 1) + r) =
          Assn.free hp0 (C₁ * (S.size + 1) + (δ + r)) := congrArg (Assn.free hp0) (by wr_omega)
      rw [hfree_eq, hcred_split]
      have hstep : Assn.list a S.encode * (Assn.list mbPtr M_B *
              (Assn.free hp0 (C₁ * (S.size + 1) + (δ + r)) * ($ (C₁ * (S.size + 1) : ℤ) * $ (δ : ℤ)))) ≤
          (⌜args = [a, S.encode.length, mbPtr, hp0] ∧ S.IsValid ∧ 4 ≤ S.sites.length ∧
            M_B.length = S.graph.n ∧ Wram.markSet M_B = (B : Set ℕ) ∧
            IsLinkedBag S.graph S.sites.toFinset B 4 ∧
            a + S.encode.length < 2 ^ w ∧ mbPtr + M_B.length < 2 ^ w ∧
            hp0 + C₁ * (S.size + 1) + (δ + r) < 2 ^ w⌝ *
            Assn.list a S.encode * Assn.list mbPtr M_B *
            Assn.free hp0 (C₁ * (S.size + 1) + (δ + r)) * $ (C₁ * (S.size + 1) : ℤ)) * Assn.gc := by
        rw [Assn.pure_of_holds ⟨hargs, hS, hΩ4, hMlen, hMset, hB, haFit, hmbFit, by wr_omega⟩, one_mul]
        calc _ = (Assn.list a S.encode * Assn.list mbPtr M_B *
                  Assn.free hp0 (C₁ * (S.size + 1) + (δ + r)) * $ (C₁ * (S.size + 1) : ℤ)) * $ (δ : ℤ) := by
                  ac_rfl
          _ ≤ _ := Assn.mul_le_mul_of_le le_rfl hcred_gc
      refine le_trans hstep (Assn.mul_le_mul_of_le ?_ le_rfl)
      exact Assn.le_iSup_of a (Assn.le_iSup_of mbPtr (Assn.le_iSup_of hp0 (le_of_eq (by ac_rfl))))
    calc ⌜ρ = argRegs args⌝ * (diskSuppliedSpec w C₂).pre (S, B, M_B, r) args
        ≤ ⌜ρ = argRegs args⌝ * ((diskSuppliedSpec w C₁).pre (S, B, M_B, δ + r) args * Assn.gc) :=
          Assn.mul_le_mul_of_le le_rfl hpre
      _ = _ := (mul_assoc _ _ _).symm
  · intro o _
    dsimp only [diskSuppliedSpec]
    refine iSup_le fun a => iSup_le fun mbPtr => iSup_le fun hp0 =>
      iSup_le fun outPtr => iSup_le fun res => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hpure => ?_
    obtain ⟨hargs, hhp3, hout, hv_le, hres⟩ := hpure
    have hfree_drop : Assn.free o.value (δ + r) ≤ Assn.free o.value r * Assn.gc := by
      rw [Nat.add_comm, free_split]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    have hstep : Assn.list a S.encode * (Assn.list mbPtr M_B * ((hp0 ↦ diskFlag res) * ((hp0 + 1 ↦ outPtr) *
            ((hp0 + 2 ↦ (diskWords res).length) * (Assn.block (hp0 + 3) (outPtr - (hp0 + 3)) *
              (Assn.list outPtr (diskWords res) *
                (Assn.block (outPtr + (diskWords res).length) (o.value - (outPtr + (diskWords res).length)) *
                  Assn.free o.value (δ + r)))))))) ≤
        (⌜args = [a, S.encode.length, mbPtr, hp0] ∧ hp0 + 3 ≤ outPtr ∧
          outPtr + (diskWords res).length ≤ o.value ∧ o.value ≤ hp0 + C₂ * (S.size + 1) ∧
          DiskSuppliedResult S B res⌝ *
          Assn.list a S.encode * Assn.list mbPtr M_B *
          (hp0 ↦ diskFlag res) * (hp0 + 1 ↦ outPtr) * (hp0 + 2 ↦ (diskWords res).length) *
          Assn.block (hp0 + 3) (outPtr - (hp0 + 3)) *
          Assn.list outPtr (diskWords res) *
          Assn.block (outPtr + (diskWords res).length) (o.value - (outPtr + (diskWords res).length)) *
          Assn.free o.value r) * Assn.gc := by
      rw [Assn.pure_of_holds ⟨hargs, hhp3, hout, by wr_omega, hres⟩, one_mul]
      calc _ ≤ Assn.list a S.encode * (Assn.list mbPtr M_B * ((hp0 ↦ diskFlag res) * ((hp0 + 1 ↦ outPtr) *
              ((hp0 + 2 ↦ (diskWords res).length) * (Assn.block (hp0 + 3) (outPtr - (hp0 + 3)) *
                (Assn.list outPtr (diskWords res) *
                  (Assn.block (outPtr + (diskWords res).length) (o.value - (outPtr + (diskWords res).length)) *
                    (Assn.free o.value r * Assn.gc)))))))) := by gcongr
        _ = _ := by ac_rfl
    refine le_trans hstep (Assn.mul_le_mul_of_le ?_ le_rfl)
    exact Assn.le_iSup_of a (Assn.le_iSup_of mbPtr (Assn.le_iSup_of hp0
      (Assn.le_iSup_of outPtr (Assn.le_iSup_of res (le_of_eq (by ac_rfl))))))

/-- Linear time and space constant for `diskMain` given `tLb` from `lemma_8_2_a_algo`. -/
def diskBudget (tLb : ℕ → ℕ) : ℕ :=
  max smallDiskBudget (tLb 4 + diskSuppliedBudget + 200)

/-- Top-level unsupplied-`B` `Disk` procedure (Lemma 8.3), branching on
`|Ω| < 4` (`emitSmallDisk`) vs `4 ≤ |Ω|` (`linkedBag` at `k = 4` followed by `diskSuppliedMain`). -/
wram_def diskMain (smallP lbP supP : ℕ) (a, len, hp) {
  m := mem[a + 1]
  omLen := mem[a + 2 + m + m]
  if omLen < 4 {
    v := smallP(a, hp)
    return v
  } else {
    omPtr := a + 2 + m + m + 1
    lbEnd := lbP(4, a, omPtr, omLen, hp + 4)
    bPtr := mem[hp + 4]
    supEnd := supP(a, len, bPtr, lbEnd)
    flag := mem[lbEnd]
    outPtr := mem[lbEnd + 1]
    outLen := mem[lbEnd + 2]
    mem[hp] := flag
    mem[hp + 1] := bPtr
    mem[hp + 2] := outPtr
    mem[hp + 3] := outLen
    return supEnd
  }
}

private abbrev diskMainNames : List String :=
  ["a", "len", "hp", "m", "omLen", "v", "omPtr", "lbEnd", "bPtr", "supEnd", "flag", "outPtr", "outLen"]

private lemma diskMain_free4 {hp total r : ℕ} (h4 : 4 ≤ total) :
    Assn.free hp (total + r) =
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) *
      Assn.free (hp + 4) ((total - 4) + r) := by
  have h1 : total + r = 4 + ((total - 4) + r) := by wr_omega
  rw [h1, free_split]
  have h4f : Assn.free hp 4 = (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) := by
    change Assn.list hp [0, 0, 0, 0] = _
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl
  rw [h4f]

private lemma diskMain_merge_lb_hdr {hp bPtr n : ℕ} (hle : hp + 4 + 2 ≤ bPtr) :
    (hp + 4 ↦ bPtr) * (hp + 4 + 1 ↦ n) * Assn.block (hp + 4 + 2) (bPtr - (hp + 4 + 2)) ≤
    Assn.block (hp + 4) (bPtr - (hp + 4)) := by
  have hpt0 : (hp + 4 ↦ bPtr) ≤ Assn.block (hp + 4) 1 := by
    simpa using (Assn.list_le_block (a := hp + 4) (l := [bPtr]) rfl)
  have hpt1 : (hp + 4 + 1 ↦ n) ≤ Assn.block (hp + 4 + 1) 1 := by
    simpa using (Assn.list_le_block (a := hp + 4 + 1) (l := [n]) rfl)
  calc _ ≤ Assn.block (hp + 4) 1 * Assn.block (hp + 4 + 1) 1 *
           Assn.block (hp + 4 + 2) (bPtr - (hp + 4 + 2)) := by gcongr
    _ = Assn.block (hp + 4) (bPtr - (hp + 4)) := by
        rw [block_merge_eq rfl, block_merge_eq (by wr_omega)]
        exact congrArg (Assn.block (hp + 4)) (by wr_omega)

private lemma diskMain_merge_mid_blk {bPtr n lbEnd outPtr flag outLen : ℕ}
    (h1 : bPtr + n ≤ lbEnd) (h2 : lbEnd + 3 ≤ outPtr) :
    Assn.block (bPtr + n) (lbEnd - (bPtr + n)) *
    (lbEnd ↦ flag) * (lbEnd + 1 ↦ outPtr) * (lbEnd + 2 ↦ outLen) *
    Assn.block (lbEnd + 3) (outPtr - (lbEnd + 3)) ≤
    Assn.block (bPtr + n) (outPtr - (bPtr + n)) := by
  have hp0 : (lbEnd ↦ flag) ≤ Assn.block lbEnd 1 := by
    simpa using (Assn.list_le_block (a := lbEnd) (l := [flag]) rfl)
  have hp1 : (lbEnd + 1 ↦ outPtr) ≤ Assn.block (lbEnd + 1) 1 := by
    simpa using (Assn.list_le_block (a := lbEnd + 1) (l := [outPtr]) rfl)
  have hp2 : (lbEnd + 2 ↦ outLen) ≤ Assn.block (lbEnd + 2) 1 := by
    simpa using (Assn.list_le_block (a := lbEnd + 2) (l := [outLen]) rfl)
  calc _ ≤ Assn.block (bPtr + n) (lbEnd - (bPtr + n)) *
           Assn.block lbEnd 1 * Assn.block (lbEnd + 1) 1 * Assn.block (lbEnd + 2) 1 *
           Assn.block (lbEnd + 3) (outPtr - (lbEnd + 3)) := by gcongr
    _ = Assn.block (bPtr + n) (outPtr - (bPtr + n)) := by
        rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
        exact congrArg (Assn.block (bPtr + n)) (by wr_omega)

private lemma diskMain_budget_mul {C tLb4 k : ℕ}
    (hbig : tLb4 + diskSuppliedBudget + 200 ≤ C) :
    tLb4 * (k + 1) + diskSuppliedBudget * (k + 1) + 200 * (k + 1) ≤ C * (k + 1) := by
  have h1 := Nat.mul_le_mul_right (k + 1) hbig
  have h2 : (tLb4 + diskSuppliedBudget + 200) * (k + 1) =
      tLb4 * (k + 1) + diskSuppliedBudget * (k + 1) + 200 * (k + 1) := by ring
  wr_omega

private lemma diskMain_small_rem {C k r : ℕ} (hle : smallDiskBudget ≤ C) :
    C * (k + 1) + r = smallDiskBudget * (k + 1) + ((C - smallDiskBudget) * (k + 1) + r) := by
  have h1 : smallDiskBudget * (k + 1) + (C - smallDiskBudget) * (k + 1) = C * (k + 1) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hle]
  wr_omega

private lemma diskMain_small_cost {C k : ℕ} (hbig : diskSuppliedBudget + 200 ≤ C) :
    smallDiskBudget * (k + 1) + 100 ≤ C * (k + 1) := by
  have hsb : smallDiskBudget = 1200 := rfl
  have hdb : diskSuppliedBudget = 250000 := rfl
  have h1 : (smallDiskBudget + 100) * (k + 1) ≤ C * (k + 1) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have h2 : smallDiskBudget * (k + 1) + 100 ≤ (smallDiskBudget + 100) * (k + 1) := by
    rw [Nat.add_mul]; wr_omega
  wr_omega

private lemma diskMain_pos_mul {C k : ℕ} (hbig : diskSuppliedBudget + 200 ≤ C) :
    250000 ≤ diskSuppliedBudget * (k + 1) ∧ 250200 ≤ C * (k + 1) := by
  have hdb : diskSuppliedBudget = 250000 := rfl
  have h1 : 250000 ≤ diskSuppliedBudget * (k + 1) := by
    rw [hdb]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : 250200 ≤ C * (k + 1) := by
    have : 250200 ≤ 250200 * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have : 250200 * (k + 1) ≤ C * (k + 1) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  exact ⟨h1, h2⟩

private theorem diskMain_small {w C : ℕ} {p : Program} {smallP : ℕ}
    {S : Society} {r a hp : ℕ} {c0 : ℤ}
    (hw1 : 1 < 2 ^ w) (hS : S.IsValid) (hΩ3 : S.sites.length ≤ 3)
    (haFit : a + S.encode.length < 2 ^ w) (hhpFit : hp + C * (S.size + 1) + r < 2 ^ w)
    (hC_small : smallDiskBudget ≤ C) (hC_big : diskSuppliedBudget + 200 ≤ C)
    (hsmall : Meets w p smallP ((emitSmallDiskSpec w).withCost fun x _ => smallDiskBudget * (x.1.size + 1)))
    (hc0 : (smallDiskBudget * (S.size + 1) + 50 : ℤ) ≤ c0) :
    SE w p diskMainNames
      [a, S.encode.length, hp, S.graph.m, S.sites.length, 0, 0, 0, 0, 0, 0, 0, 0]
      c0
      [Assn.list a S.graph.encode,
       (a + 2 + S.graph.m + S.graph.m ↦ S.sites.length),
       Assn.list (a + 2 + S.graph.m + S.graph.m + 1) S.sites,
       Assn.free hp (C * (S.size + 1) + r)]
      (Stmt.seq (Stmt.call 5 smallP [.reg 0, .reg 2]) (Stmt.ret (.reg 5)))
      (fun o _ => (diskSpec w C).post (S, r) [a, S.encode.length, hp] o.value) := by
  have _ := hw1
  have _ := hC_big
  sep_apply (diskSociety_encode_split a S).symm
  have hrem_eq := diskMain_small_rem (k := S.size) (r := r) hC_small
  sep_apply (congrArg (Assn.free hp) hrem_eq)
  have hhp_sm : hp + smallDiskBudget * (S.size + 1) + ((C - smallDiskBudget) * (S.size + 1) + r) < 2 ^ w := by
    wr_linarith only [hhpFit, hrem_eq]
  sep_step from (S, (C - smallDiskBudget) * (S.size + 1) + r)
    with hbPtr houtPtr hv_ge hv_le hMlen hMset
  clear hsmall hhp_sm
  have hdrop : Assn.free v ((C - smallDiskBudget) * (S.size + 1) + r) ≤ Assn.free v r * Assn.gc := by
    rw [Nat.add_comm, free_split]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
  sep_apply hdrop; clear hdrop
  have hbag := smallDisk_bagGuarantees hS hΩ3
  have hres := smallDiskRendition_result hS hΩ3
  have hv_leC : v ≤ hp + C * (S.size + 1) := by
    have : smallDiskBudget * (S.size + 1) ≤ C * (S.size + 1) := Nat.mul_le_mul_right _ hC_small
    wr_omega
  have hout_le_v : outPtr + (diskWords (some (smallDiskRendition S))).length ≤ v := by
    simp only [diskWords]; wr_omega
  sep_step -- return v
  sep_exists a, hp, bPtr, outPtr, S.sites.toFinset, M_B, (some (smallDiskRendition S) : Option Rendition)
  simp only [diskFlag, diskWords]
  sep_entail
  push_cast; wr_linarith only [hc0]

private theorem diskMain_large {w C : ℕ} {p : Program} {lbP supP : ℕ} {tLb : ℕ → ℕ}
    {S : Society} {r a hp : ℕ} {c0 : ℤ}
    (hw1 : 1 < 2 ^ w) (hS : S.IsValid) (hΩ4 : 4 ≤ S.sites.length)
    (haFit : a + S.encode.length < 2 ^ w) (hhpFit : hp + C * (S.size + 1) + r < 2 ^ w)
    (hC_big : tLb 4 + diskSuppliedBudget + 200 ≤ C)
    (hlb : Meets w p lbP (linkedBagSpec w tLb))
    (hsup : Meets w p supP (diskSuppliedSpec w diskSuppliedBudget))
    (hc0 : (tLb 4 * (S.size + 1) + diskSuppliedBudget * (S.size + 1) + 120 : ℤ) ≤ c0) :
    SE w p diskMainNames
      [a, S.encode.length, hp, S.graph.m, S.sites.length, 0, 0, 0, 0, 0, 0, 0, 0]
      c0
      [Assn.list a S.graph.encode,
       (a + 2 + S.graph.m + S.graph.m ↦ S.sites.length),
       Assn.list (a + 2 + S.graph.m + S.graph.m + 1) S.sites,
       Assn.free hp (C * (S.size + 1) + r)]
      (Stmt.seq
        (Stmt.assign 6 (.bin .add (.bin .add (.bin .add (.bin .add (.reg 0) (.const 2)) (.reg 3)) (.reg 3)) (.const 1)))
        (Stmt.seq
          (Stmt.call 7 lbP [.const 4, .reg 0, .reg 6, .reg 4, .bin .add (.reg 2) (.const 4)])
          (Stmt.seq
            (Stmt.assign 8 (.load (.bin .add (.reg 2) (.const 4))))
            (Stmt.seq
              (Stmt.call 9 supP [.reg 0, .reg 1, .reg 8, .reg 7])
              (Stmt.seq
                (Stmt.assign 10 (.load (.reg 7)))
                (Stmt.seq
                  (Stmt.assign 11 (.load (.bin .add (.reg 7) (.const 1))))
                  (Stmt.seq
                    (Stmt.assign 12 (.load (.bin .add (.reg 7) (.const 2))))
                    (Stmt.seq
                      (Stmt.store (.reg 2) (.reg 10))
                      (Stmt.seq
                        (Stmt.store (.bin .add (.reg 2) (.const 1)) (.reg 8))
                        (Stmt.seq
                          (Stmt.store (.bin .add (.reg 2) (.const 2)) (.reg 11))
                          (Stmt.seq
                            (Stmt.store (.bin .add (.reg 2) (.const 3)) (.reg 12))
                            (Stmt.ret (.reg 9)))))))))))))
      (fun o _ => (diskSpec w C).post (S, r) [a, S.encode.length, hp] o.value) := by
  have _ := hw1
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (diskSpec w C).post (S, r) [a, S.encode.length, hp] o.value) = postFn
  have hC_mul := diskMain_budget_mul (k := S.size) hC_big
  obtain ⟨hdb_pos, hC_pos⟩ := diskMain_pos_mul (C := C) (k := S.size) (by wr_omega)
  have hGsz : S.graph.size = S.size := rfl
  have hSenc_len : S.encode.length = 2 + 2 * S.graph.m + 1 + S.sites.length := by
    simp [Society.encode, graph_encode_length, encList]; wr_omega
  have hw6 : 6 < 2 ^ w := by wr_linarith only [hhpFit, hC_pos]
  have ha2m1 : a + 2 + S.graph.m + S.graph.m + 1 < 2 ^ w := by wr_linarith only [haFit, hSenc_len, hΩ4]
  sep_step
  obtain ⟨omPtrV, homPtrV⟩ : ∃ x, x = a + 2 + S.graph.m + S.graph.m + 1 := ⟨_, rfl⟩
  have homP_eq : omPtr = omPtrV := by wr_linarith only [homPtr, homPtrV]
  subst homP_eq; clear homPtr ha2m1
  sep_apply (congrArg (fun x => Assn.list x S.sites) homPtrV.symm)
  have h4_le : 4 ≤ C * (S.size + 1) := by wr_linarith only [hC_pos]
  have hsum : 4 + tLb 4 * (S.size + 1) + diskSuppliedBudget * (S.size + 1) ≤ C * (S.size + 1) := by
    wr_linarith only [hC_mul]
  sep_apply (diskMain_free4 (hp := hp) (total := C * (S.size + 1)) (r := r) h4_le)
  obtain ⟨rem, hrem_def⟩ : ∃ x, x = C * (S.size + 1) - 4 - tLb 4 * (S.size + 1) - diskSuppliedBudget * (S.size + 1) := ⟨_, rfl⟩
  have hrem_sum : 4 + tLb 4 * (S.size + 1) + diskSuppliedBudget * (S.size + 1) + rem = C * (S.size + 1) := by
    wr_omega
  have hfree_lb : Assn.free (hp + 4) ((C * (S.size + 1) - 4) + r) =
      Assn.free (hp + 4) (tLb 4 * (S.graph.size + 1) + (diskSuppliedBudget * (S.size + 1) + rem + r)) :=
    congrArg (Assn.free (hp + 4)) (by rw [hGsz]; wr_omega)
  sep_apply hfree_lb; clear hfree_lb
  have hg_fit : a + S.graph.encode.length < 2 ^ w := by
    have : S.graph.encode.length = 2 + 2 * S.graph.m := graph_encode_length S.graph
    wr_linarith only [haFit, hSenc_len, this]
  have hom_fit : omPtr + S.sites.length < 2 ^ w := by wr_linarith only [haFit, hSenc_len, homPtrV]
  have hlb_fit : hp + 4 + tLb 4 * (S.graph.size + 1) +
      (diskSuppliedBudget * (S.size + 1) + rem + r) < 2 ^ w := by
    rw [hGsz]; wr_linarith only [hhpFit, hrem_sum]
  have hhp4_w : hp + 4 < 2 ^ w := by wr_linarith only [hhpFit, h4_le]
  have hS1 := hS.1; have hS21 := hS.2.1; have hS22 := hS.2.2
  sep_step from (4, S.graph, S.sites, diskSuppliedBudget * (S.size + 1) + rem + r)
    with hbPtr_lo hbPtr_hi hlbEnd_le hMlen hMset hB
  clear hlb hg_fit hom_fit hlb_fit hS1 hS21 hS22
  sep_step -- bPtr := mem[hp + 4]
  sep_apply (diskMain_merge_lb_hdr hbPtr_lo)
  sep_apply (congrArg (fun x => Assn.list x S.sites) homPtrV)
  sep_apply (diskSociety_encode_split a S).symm
  sep_apply (congrArg (Assn.free lbEnd) (Nat.add_assoc _ _ _))
  have hmb_fit : mPtr + M.length < 2 ^ w := by
    rw [hMlen]; rw [hGsz] at hlbEnd_le; wr_linarith only [hbPtr_hi, hlbEnd_le, hsum, hhpFit, hdb_pos]
  have hsup_fit : lbEnd + diskSuppliedBudget * (S.size + 1) + (rem + r) < 2 ^ w := by
    rw [hGsz] at hlbEnd_le; wr_linarith only [hlbEnd_le, hrem_sum, hhpFit]
  sep_step from (S, R, M, rem + r) with hout_lo hout_hi hsup_le hsup_res
  clear hsup hmb_fit hsup_fit
  have hlb2_w : lbEnd + 2 < 2 ^ w := by
    rw [hGsz] at hlbEnd_le; wr_linarith only [hlbEnd_le, hsum, hhpFit, hdb_pos]
  sep_step; sep_step; sep_step
  sep_apply (diskMain_merge_mid_blk hbPtr_hi hout_lo)
  sep_apply (show Assn.block (mPtr + S.graph.n) (outPtr - (mPtr + S.graph.n)) =
      Assn.block (mPtr + M.length) (outPtr - (mPtr + M.length)) by rw [hMlen])
  sep_step; sep_step; sep_step; sep_step
  have hdrop : Assn.free supEnd (rem + r) ≤ Assn.free supEnd r * Assn.gc := by
    rw [Nat.add_comm, free_split]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
  sep_apply hdrop; clear hdrop
  have hbag := diskBagGuarantees_of_linkedBag hS hB
  have hres := diskResult_of_supplied hΩ4 hsup_res
  have hsup_leC : supEnd ≤ hp + C * (S.size + 1) := by
    rw [hGsz] at hlbEnd_le; wr_linarith only [hsup_le, hlbEnd_le, hsum]
  subst hPost
  sep_step -- return supEnd
  sep_exists a, hp, mPtr, outPtr, R, M, res
  rw [hGsz]; push_cast; wr_linarith only [hc0]

theorem diskMain_meets_of_bound {w C : ℕ} {p : Program} {f smallP lbP supP : ℕ} {tLb : ℕ → ℕ}
    (hproc : p.procs[f]? = some (diskMain smallP lbP supP))
    (hC_small : smallDiskBudget ≤ C)
    (hC_big : tLb 4 + diskSuppliedBudget + 200 ≤ C)
    (hsmall : Meets w p smallP ((emitSmallDiskSpec w).withCost fun x _ => smallDiskBudget * (x.1.size + 1)))
    (hlb : Meets w p lbP (linkedBagSpec w tLb))
    (hsup : Meets w p supP (diskSuppliedSpec w diskSuppliedBudget)) :
    Meets w p f (diskSpec w C) := by
  sep_enter ⟨S, r⟩ with hS haFit hhpFit
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (diskSpec w C).post (S, r) [a, S.encode.length, hp] o.value) = postFn
  have hC_mul := diskMain_budget_mul (k := S.size) hC_big
  obtain ⟨_, hC_pos⟩ := diskMain_pos_mul (C := C) (k := S.size) (by wr_omega)
  have hSenc_len : S.encode.length = 2 + 2 * S.graph.m + 1 + S.sites.length := by
    simp [Society.encode, graph_encode_length, encList]; wr_omega
  have hw6 : 6 < 2 ^ w := by wr_linarith only [hhpFit, hC_pos]
  sep_apply (diskSociety_encode_split a S)
  sep_apply (Wram.list_encode_eq a S.graph)
  sep_step; subst hm
  sep_apply (Wram.list_encode_eq a S.graph).symm
  have ha2m : a + 2 + S.graph.m + S.graph.m < 2 ^ w := by wr_linarith only [haFit, hSenc_len]
  sep_step; subst homLen
  sep_step
  · clear hlb hsup
    subst hPost
    refine diskMain_small (by wr_omega) hS (by wr_omega) haFit hhpFit hC_small (by wr_omega) hsmall ?_
    have hcost := diskMain_small_cost (k := S.size) (by wr_omega : diskSuppliedBudget + 200 ≤ C)
    zify at hcost; wr_linarith only [hcost]
  · clear hsmall
    subst hPost
    refine diskMain_large (by wr_omega) hS (by wr_omega) haFit hhpFit hC_big hlb hsup ?_
    have hcost : tLb 4 * (S.size + 1) + diskSuppliedBudget * (S.size + 1) + 150 ≤ C * (S.size + 1) := by
      wr_linarith only [hC_mul]
    zify at hcost; wr_linarith only [hcost]

theorem diskMain_meets {w : ℕ} {p : Program} {f smallP lbP supP : ℕ} {tLb : ℕ → ℕ}
    (hproc : p.procs[f]? = some (diskMain smallP lbP supP))
    (hsmall : Meets w p smallP ((emitSmallDiskSpec w).withCost fun x _ => smallDiskBudget * (x.1.size + 1)))
    (hlb : Meets w p lbP (linkedBagSpec w tLb))
    (hsup : Meets w p supP (diskSuppliedSpec w diskSuppliedBudget)) :
    Meets w p f (diskSpec w (diskBudget tLb)) :=
  diskMain_meets_of_bound hproc (le_max_left _ _) (le_max_right _ _) hsmall hlb hsup

end MinorDecomp
