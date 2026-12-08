/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Dyn.Contract
import MinorDecomp.Folio.PartrecEntries
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Computability.Primrec.List
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Capped-Evaluation Threshold Tester for `Dyn.dynFitsSpec`

Provides `exists_dynFits_of_computable` for every computable threshold `θ : ℕ × ℕ × List ℕ → ℕ`
via the shared universal evaluator `MinorDecomp/Wram/PartrecEval.lean` and the list-encoding /
post-encoding capped check helpers in `MinorDecomp/Folio/PartrecEntries.lean`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep Nat.Partrec

private def encodeDynParam (q : ℕ × ℕ × List ℕ) : ℕ :=
  Nat.pair q.1 (Nat.pair q.2.1 (Encodable.encode q.2.2))

private def decodeDynParam (z : ℕ) : Option (ℕ × ℕ × List ℕ) :=
  let a := z.unpair
  let b := a.2.unpair
  (Encodable.decode (α := List ℕ) b.2).map fun l => (a.1, b.1, l)

private lemma decodeDynParam_encodeDynParam (q : ℕ × ℕ × List ℕ) :
    decodeDynParam (encodeDynParam q) = some q := by
  rcases q with ⟨k, numColors, code⟩
  simp [decodeDynParam, encodeDynParam, Nat.unpair_pair]

private lemma list_le_foldr_max_cfd (xs : List ℕ) : ∀ x ∈ xs, x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih x hx) (le_max_right _ _)

wram_def cappedFitsDynProc (shrP encListP pairCapP afterEncP : ℕ)
    (k, numColors, phiAddr, codeLen, N, hp) {
  q := shrP(N)
  if q == 0 {
    mem[hp] := 0
    return hp + 1
  }
  if N < k {
    mem[hp] := 0
    return hp + 1
  }
  if N < numColors {
    mem[hp] := 0
    return hp + 1
  }
  l := encListP(phiAddr, codeLen, N)
  if N < l {
    mem[hp] := 0
    return hp + 1
  }
  p := pairCapP(numColors, l, N)
  if N < p {
    mem[hp] := 0
    return hp + 1
  }
  x := pairCapP(k, p, N)
  if N < x {
    mem[hp] := 0
    return hp + 1
  }
  vEnd := afterEncP(x, N, hp)
  return vEnd
}

/-- **Capped-evaluation threshold tester for the dynamic MSO₂ contract (`Dyn.dynFitsSpec`).**

For every computable threshold `θ : ℕ × ℕ × List ℕ → ℕ`, there exist a computable threshold
`θ' : ℕ × ℕ × List ℕ → ℕ` dominating `θ`, fixed exponents `dFits` and `dT`, an `AlmostLinear` time
bound `T_f : ℕ × ℕ × List ℕ → ℕ → ℕ`, and one deterministic linkable `Module String` with entry
`fitsEntry` meeting `Dyn.dynFitsSpec w θ' dFits T_f` at every word size `w`. -/
public theorem exists_dynFits_of_computable {θ : ℕ × ℕ × List ℕ → ℕ} (hθ : Computable θ) :
    ∃ (θ' : ℕ × ℕ × List ℕ → ℕ) (dFits dT : ℕ) (T_f : ℕ × ℕ × List ℕ → ℕ → ℕ)
      (m : Module String) (fitsEntry : String),
      Computable θ' ∧ (∀ q, θ q ≤ θ' q) ∧ AlmostLinear T_f ∧
      (∀ k numColors code N, T_f (k, numColors, code) N ≤ Dyn.dynFitsSpace dT k numColors code.length N) ∧
      m.NoRand ∧ m.names.Nodup ∧ fitsEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx fitsEntry) (Dyn.dynFitsSpec w θ' dFits T_f) := by
  let f : ℕ → ℕ := fun z => ((decodeDynParam z).map θ).getD 0
  have hf_comp : Computable f := by
    have hunp : Computable (fun z : ℕ => z.unpair) := Primrec.unpair.to_comp
    have hdec : Computable (fun z : ℕ => Encodable.decode (α := List ℕ) z.unpair.2.unpair.2) :=
      Computable.decode.comp (Computable.snd.comp (hunp.comp (Computable.snd.comp hunp)))
    have hbody : Computable₂ (fun (z : ℕ) (l : List ℕ) => θ (z.unpair.1, z.unpair.2.unpair.1, l)) :=
      hθ.comp (Computable.pair (Computable.fst.comp (hunp.comp Computable.fst))
        (Computable.pair (Computable.fst.comp (hunp.comp (Computable.snd.comp (hunp.comp Computable.fst))))
          Computable.snd))
    refine (Computable.option_getD (Computable.option_map hdec hbody) (Computable.const 0)).of_eq fun z => ?_
    simp only [f, decodeDynParam, Option.map_map, Function.comp_def]
  have henc_comp : Computable encodeDynParam := by
    have hpair : Primrec (fun q : ℕ × ℕ => Nat.pair q.1 q.2) :=
      Primrec₂.unpaired'.1 (Nat.Primrec.pair Nat.Primrec.left Nat.Primrec.right)
    have hinner : Primrec (fun q : ℕ × ℕ × List ℕ => Nat.pair q.2.1 (Encodable.encode q.2.2)) :=
      hpair.comp ((Primrec.fst.comp Primrec.snd).pair (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))
    exact (hpair.comp (Primrec.fst.pair hinner)).to_comp.of_eq fun _ => rfl
  obtain ⟨c, hcf⟩ := exists_code_of_computable hf_comp
  let tbl := compileCode c
  let kRaw := max 10 (max tbl.length (tbl.foldr max 0 + 1))
  let kBits := Nat.log 2 kRaw + 1
  let kPow := 2 ^ kBits
  have hkRaw_lt : kRaw < kPow := Nat.lt_pow_succ_log_self (by wr_omega) kRaw
  have hkPow_ge : 10 < kPow := lt_of_le_of_lt (le_max_left _ _) hkRaw_lt
  have htbl_len_lt : tbl.length < kPow :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hkRaw_lt
  have htbl_vals_lt : ∀ y ∈ tbl, y < kPow := fun y hy =>
    lt_of_le_of_lt (le_trans (Nat.le_succ_of_le (list_le_foldr_max_cfd tbl y hy))
      (le_trans (le_max_right _ _) (le_max_right _ _))) hkRaw_lt
  let htot : ∀ z, ∃ v, v ∈ c.eval z := fun z => ⟨f z, by rw [hcf]; exact Part.mem_some _⟩
  let θ' : ℕ × ℕ × List ℕ → ℕ := fun q =>
    max kPow (max (encodeDynParam q) (max (θ q) (codeCap c htot (encodeDynParam q))))
  have hθ'_comp : Computable θ' := by
    have hmax {g1 g2 : ℕ × ℕ × List ℕ → ℕ} (h1 : Computable g1) (h2 : Computable g2) :
        Computable (fun q => max (g1 q) (g2 q)) := by
      have heq : (fun q => max (g1 q) (g2 q)) = fun q => g1 q + (g2 q - g1 q) := by funext q; wr_omega
      rw [heq]; exact Primrec.nat_add.to_comp.comp h1 (Primrec.nat_sub.to_comp.comp h2 h1)
    exact hmax (Computable.const kPow)
      (hmax henc_comp (hmax hθ ((computable_codeCap c htot).comp henc_comp)))
  have hθ_le : ∀ q, θ q ≤ θ' q := fun q =>
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let T_f : ℕ × ℕ × List ℕ → ℕ → ℕ := fun q N =>
    prRunCappedCost N + 160 * q.2.2.length + 5 * kBits + 6 * tbl.length + 2 * prPairCapCost + 600
  have hTf_al : AlmostLinear T_f := by
    have h1 : AlmostLinear (fun (_ : ℕ × ℕ × List ℕ) N => 1400 * (N + 1) * (Nat.log 2 (N + 2) + 1) +
        (5 * kBits + 6 * tbl.length + 2 * prPairCapCost + 2000)) :=
      AlmostLinear.linear_log 1400 (5 * kBits + 6 * tbl.length + 2 * prPairCapCost + 2000)
    have h2 : AlmostLinear (fun (q : ℕ × ℕ × List ℕ) (_ : ℕ) => 160 * q.2.2.length) :=
      AlmostLinear.of_computable_const (Primrec.nat_mul.to_comp.comp (Computable.const 160)
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd)))
    refine (h1.add h2).of_le fun q N => ?_
    dsimp only [T_f]; unfold prRunCappedCost prStepCost prUnpairCost prSqrtCost prPairCapCost
    have hlog1 : 1 ≤ Nat.log 2 (N + 2) + 1 := by wr_omega
    have hstep1 : (N + 1) * (60 * (Nat.log 2 (N + 2) + 1) + 60 + 60 + 2 * 80 + 350 + 80) ≤
        700 * (N + 1) * (Nat.log 2 (N + 2) + 1) + 700 * (N + 1) := by wr_nlinarith
    have hstep2 : 700 * (N + 1) ≤ 700 * (N + 1) * (Nat.log 2 (N + 2) + 1) := by wr_nlinarith
    wr_nlinarith
  let B := 5 * kBits + 6 * tbl.length + 2 * prPairCapCost + 3600
  let dT := Nat.log 2 B + 2
  have hdT : ∀ k numColors code N,
      T_f (k, numColors, code) N ≤ Dyn.dynFitsSpace dT k numColors code.length N := fun k numColors code N => by
    have hlog_le : Nat.log 2 (N + 2) + 1 ≤ N + 2 := by
      by_cases h0 : Nat.log 2 (N + 2) = 0
      · wr_omega
      · have hlt : Nat.log 2 (N + 2) < 2 ^ Nat.log 2 (N + 2) := Nat.lt_two_pow_self
        have hpow : 2 ^ Nat.log 2 (N + 2) ≤ N + 2 := Nat.pow_log_le_self 2 (by wr_omega)
        wr_omega
    have hTf_le : T_f (k, numColors, code) N ≤ B * (k + numColors + code.length + N + 2) ^ 2 := by
      dsimp only [T_f, B]; unfold prRunCappedCost prStepCost prUnpairCost prSqrtCost prPairCapCost
      have hsq1 : (N + 2) * (N + 2) ≤ (k + numColors + code.length + N + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
      have h1 : (N + 1) * (60 * (Nat.log 2 (N + 2) + 1) + 60 + 60 + 2 * 80 + 350 + 80) ≤
          (N + 2) * (770 * (N + 2)) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      have h2 : (N + 2) * (770 * (N + 2)) = 770 * ((N + 2) * (N + 2)) := by ring
      have h3 : 160 * code.length ≤ 160 * (k + numColors + code.length + N + 2) ^ 2 := by
        have : code.length ≤ (k + numColors + code.length + N + 2) ^ 2 := by rw [sq]; wr_nlinarith
        wr_omega
      have h4 : 1 ≤ (k + numColors + code.length + N + 2) ^ 2 := Nat.one_le_pow 2 _ (by wr_omega)
      wr_nlinarith
    have hB_lt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by wr_omega) B
    have h2_le : 2 ^ (Nat.log 2 B + 1) ≤ (k + numColors + code.length + N + 2) ^ (Nat.log 2 B + 1) :=
      Nat.pow_le_pow_left (by wr_omega) _
    unfold Dyn.dynFitsSpace
    calc T_f (k, numColors, code) N ≤ B * (k + numColors + code.length + N + 2) ^ 2 := hTf_le
      _ ≤ (k + numColors + code.length + N + 2) ^ (Nat.log 2 B + 1) *
            (k + numColors + code.length + N + 2) ^ 2 :=
          Nat.mul_le_mul_right _ (le_trans (le_of_lt hB_lt) h2_le)
      _ = (k + numColors + code.length + N + 2) ^ (dT + 1) := by rw [← pow_add]
  let fitsMod : Module String :=
    ⟨partrecCoreMod.procs ++
      [("cfdShr", fun _ => shrPow2Proc kBits),
       ("cfdEncList", fun idx => prEncodeListCap (idx "prPairCap")),
       ("cfdTbl", fun _ => partrecEmitConstProc tbl),
       ("cfdAfter", fun idx => prFitsAfterEnc (idx "cfdTbl") (idx "prRunCapped") tbl.length),
       ("cfdFitsDyn", fun idx =>
         cappedFitsDynProc (idx "cfdShr") (idx "cfdEncList") (idx "prPairCap") (idx "cfdAfter"))]⟩
  refine ⟨θ', 2, dT, T_f, fitsMod, "cfdFitsDyn", hθ'_comp, hθ_le, hTf_al, hdT, ?_, ?_, ?_, ?_⟩
  · intro q hq idx
    simp only [fitsMod, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl | rfl | rfl | rfl | rfl
    · exact partrecCoreMod_noRand q hq idx
    · exact shrPow2Proc_noRand _
    · unfold prEncodeListCap; wram_no_rand
    · exact partrecEmitConstProc_noRand _
    · unfold prFitsAfterEnc; wram_no_rand
    · unfold cappedFitsDynProc; wram_no_rand
  · simp only [fitsMod, Module.names, partrecCoreMod, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    exact nodup_of_check (by decide)
  · simp [fitsMod, Module.names, partrecCoreMod]
  · intro w prog idx hpl
    have hcore := partrecCoreMod_meets (w := w) (fun n b hq => hpl n b (by first | mem_step | simp [fitsMod, hq]))
    have hpair := hcore.2.1
    have hshr := shrPow2Proc_meets (w := w) kBits
      (hpl "cfdShr" (fun _ => shrPow2Proc kBits) (by first | mem_step | simp [fitsMod]))
    have henc := prEncodeListCap_meets (w := w)
      (hpl "cfdEncList" (fun i => prEncodeListCap (i "prPairCap")) (by first | mem_step | simp [fitsMod]))
      hcore.2.1
    have hemit := partrecEmitConstProc_meets (w := w)
      (hp := hpl "cfdTbl" (fun _ => partrecEmitConstProc tbl) (by first | mem_step | simp [fitsMod]))
    have hafter := prFitsAfterEnc_meets (w := w) c hcf
      (hpl "cfdAfter" (fun i => prFitsAfterEnc (i "cfdTbl") (i "prRunCapped") tbl.length) (by first | mem_step | simp [fitsMod]))
      hemit hcore.2.2.2.2.2.1
    have hproc := hpl "cfdFitsDyn"
      (fun i => cappedFitsDynProc (i "cfdShr") (i "cfdEncList") (i "prPairCap") (i "cfdAfter"))
      (by first | mem_step | simp [fitsMod])
    sep_enter ⟨k, numColors, code, N, r⟩ with hphi_fit hfit
    wr_set big := Dyn.dynFitsSpace 2 k numColors code.length N
    have hbig_ge8 : 8 ≤ big := by
      dsimp only [big, Dyn.dynFitsSpace]
      have : 2 ^ (2 + 1) ≤ (k + numColors + code.length + N + 2) ^ (2 + 1) := Nat.pow_le_pow_left (by wr_omega) (2 + 1)
      wr_omega
    have h3N_lt_big : 3 * N + 10 < big ∨ N < 10 := by
      by_cases h10 : 10 ≤ N
      · left; dsimp only [big, Dyn.dynFitsSpace]
        have h1 : (N + 2) ^ (2 + 1) ≤ (k + numColors + code.length + N + 2) ^ (2 + 1) := Nat.pow_le_pow_left (by wr_omega) (2 + 1)
        have h2 : (N + 2) ^ (2 + 1) = (N + 2) * (N + 2) * (N + 2) := by ring
        wr_nlinarith
      · right; wr_omega
    have hN_lt_big : N < big := by
      dsimp only [big, Dyn.dynFitsSpace]
      have : (N + 2) ^ 1 ≤ (k + numColors + code.length + N + 2) ^ (2 + 1) :=
        le_trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)) (Nat.pow_le_pow_left (by wr_omega) (2 + 1))
      rw [pow_one] at this; wr_omega
    have hhp1_split : Assn.free h (big + r) = (h ↦ 0) * Assn.free (h + 1) (big - 1 + r) := by
      rw [show big + r = (big - 1 + r) + 1 by wr_omega, Assn.free_succ]
    have hret0 : ∀ (hgt : ¬ θ' (k, numColors, code) ≤ N),
        (h ↦ 0) * Assn.free (h + 1) (big - 1 + r) ≤
          (h ↦ (if θ' (k, numColors, code) ≤ N then 1 else 0)) * Assn.block (h + 1) (h + 1 - (h + 1)) *
          Assn.free (h + 1) r * Assn.gc := by
      intro hgt
      rw [ite_eq_right hgt, Nat.sub_self, Assn.block_zero, mul_one,
        show big - 1 + r = r + (big - 1) by wr_omega, Assn.free_add']
      calc (h ↦ 0) * (Assn.free (h + 1) r * Assn.free (h + 1 + r) (big - 1))
          ≤ (h ↦ 0) * (Assn.free (h + 1) r * Assn.gc) :=
            Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc)
        _ = (h ↦ 0) * Assn.free (h + 1) r * Assn.gc := by ac_rfl
    have hEnc_le_θ : encodeDynParam (k, numColors, code) ≤ θ' (k, numColors, code) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hk_le_enc : k ≤ encodeDynParam (k, numColors, code) := Nat.left_le_pair _ _
    have hp_le_enc : Nat.pair numColors (Encodable.encode code) ≤ encodeDynParam (k, numColors, code) :=
      Nat.right_le_pair _ _
    have hnc_le_p : numColors ≤ Nat.pair numColors (Encodable.encode code) := Nat.left_le_pair _ _
    have hl_le_p : Encodable.encode code ≤ Nat.pair numColors (Encodable.encode code) := Nat.right_le_pair _ _
    sep_step from N -- q := shrP(N)
    subst q
    sep_step with hq0 -- if q == 0
    · have hN_lt_kPow : N < kPow := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos kBits)).mp hq0
      have hgt : ¬ θ' (k, numColors, code) ≤ N := by
        have : kPow ≤ θ' (k, numColors, code) := le_max_left _ _; wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0 hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    have hkPow_le_N : kPow ≤ N := by
      by_contra hlt; exact hq0 ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos kBits)).mpr (by wr_omega))
    have hsp_big : 6 + tbl.length + 4 * N < big := by
      dsimp only [big, Dyn.dynFitsSpace]
      have h1 : (N + 2) ^ (2 + 1) ≤ (k + numColors + code.length + N + 2) ^ (2 + 1) := Nat.pow_le_pow_left (by wr_omega) (2 + 1)
      have h2 : (N + 2) ^ (2 + 1) = (N + 2) * (N + 2) * (N + 2) := by ring
      wr_nlinarith
    have h3N : 3 * N + 10 < 2 ^ w := by rcases h3N_lt_big with h1 | h1 <;> wr_omega
    sep_step with hNk -- if N < k
    · have hgt : ¬ θ' (k, numColors, code) ≤ N := by wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0 hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    sep_step with hNnc -- if N < numColors
    · have hgt : ¬ θ' (k, numColors, code) ≤ N := by wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0 hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    sep_step from (code, N) -- l := encListP(phiAddr, codeLen, N)
    subst l
    sep_step with hNl -- if N < l
    · have hl_gt : ¬ Encodable.encode code ≤ N := by split_ifs at hNl <;> wr_omega
      have hgt : ¬ θ' (k, numColors, code) ≤ N := by wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0 hgt); sep_step
      · dsimp only [T_f]; unfold prEncodeListCapCost; push_cast; wr_omega
    sep_step
    have hl_le : Encodable.encode code ≤ N := by split_ifs at hNl <;> wr_omega
    have hl_eq : (if Encodable.encode code ≤ N then Encodable.encode code else N + 1) = Encodable.encode code :=
      ite_eq_left hl_le
    rw [hl_eq]
    sep_step from (numColors, Encodable.encode code, N) -- p := pairCapP(numColors, l, N)
    subst p
    sep_step with hNp -- if N < p
    · have hp_gt : ¬ Nat.pair numColors (Encodable.encode code) ≤ N := by split_ifs at hNp <;> wr_omega
      have hgt : ¬ θ' (k, numColors, code) ≤ N := by wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0 hgt); sep_step
      · dsimp only [T_f]; unfold prEncodeListCapCost prPairCapCost; push_cast; wr_omega
    sep_step
    have hp_le : Nat.pair numColors (Encodable.encode code) ≤ N := by split_ifs at hNp <;> wr_omega
    have hp_eq : (if Nat.pair numColors (Encodable.encode code) ≤ N then Nat.pair numColors (Encodable.encode code) else N + 1) =
        Nat.pair numColors (Encodable.encode code) := ite_eq_left hp_le
    rw [hp_eq]
    sep_step from (k, Nat.pair numColors (Encodable.encode code), N) -- x := pairCapP(k, p, N)
    subst x
    sep_step with hNx -- if N < x
    · have hx_gt : ¬ encodeDynParam (k, numColors, code) ≤ N := by
        simp only [encodeDynParam]; split_ifs at hNx <;> wr_omega
      have hgt : ¬ θ' (k, numColors, code) ≤ N := by wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0 hgt); sep_step
      · dsimp only [T_f]; unfold prEncodeListCapCost prPairCapCost; push_cast; wr_omega
    sep_step
    have hx_le : encodeDynParam (k, numColors, code) ≤ N := by
      simp only [encodeDynParam]; split_ifs at hNx <;> wr_omega
    have hx_eq : (if Nat.pair k (Nat.pair numColors (Encodable.encode code)) ≤ N then
        Nat.pair k (Nat.pair numColors (Encodable.encode code)) else N + 1) =
        encodeDynParam (k, numColors, code) := ite_eq_left hx_le
    rw [hx_eq]
    have htbl_vals_w : ∀ y ∈ tbl, y < 2 ^ w := fun y hy => lt_of_lt_of_le (htbl_vals_lt y hy) (by wr_omega)
    have hfree_split : Assn.free h (big + r) =
        Assn.free h (6 + tbl.length + 4 * N + (big - (6 + tbl.length + 4 * N) + r)) := by
      congr 1; wr_omega
    have htbl_eq : (compileCode c).length = tbl.length := rfl
    sep_apply hfree_split
    sep_step from (encodeDynParam (k, numColors, code), N, big - (6 + tbl.length + 4 * N) + r)
    have hf_eq : f (encodeDynParam (k, numColors, code)) = θ (k, numColors, code) := by
      simp [f, decodeDynParam_encodeDynParam]
    have hiff : (f (encodeDynParam (k, numColors, code)) ≤ N ∧
        codeCap c htot (encodeDynParam (k, numColors, code)) ≤ N) ↔ θ' (k, numColors, code) ≤ N := by
      rw [hf_eq]; dsimp only [θ']; constructor
      · rintro ⟨h1, h2⟩; exact max_le hkPow_le_N (max_le hx_le (max_le h1 h2))
      · intro hle
        exact ⟨le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hle,
          le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hle⟩
    rw [if_congr hiff rfl rfl]
    have hdrop_end : Assn.free vEnd (big - (6 + tbl.length + 4 * N) + r) ≤ Assn.free vEnd r * Assn.gc := by
      rw [show big - (6 + tbl.length + 4 * N) + r = r + (big - (6 + tbl.length + 4 * N)) by wr_omega,
        Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    sep_apply hdrop_end
    sep_step -- return vEnd
    · dsimp only [T_f]; unfold prEncodeListCapCost prPairCapCost; push_cast; wr_omega

end MinorDecomp
