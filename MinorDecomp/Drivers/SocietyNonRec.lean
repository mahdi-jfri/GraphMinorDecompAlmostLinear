module

public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Drivers.SmallSocietyModule
import MinorDecomp.Drivers.Society
import MinorDecomp.Wram.DerecDet
import WordRAM.Entry
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 2.2 from module contracts (without recursion)

This file proves **Theorem 2.2** (`SocietyStatement`, `MinorDecomp/Statement/Main.lean`) from
`CrookedPathsContract` and `CylinderContract` in `theorem_2_2_of_contracts` (deriving
`SmallSocietyContract` via `smallSocietyContract_of_contracts` and calling
`theorem_2_2_nonRec_of_parts`). The program is deterministic and has no recursion
(`Program.IsNonRecursive`, `WordRAM/Space.lean`).

The proof applies the deterministic derecursion compiler `Wram.derec_wordSize_det`
(`MinorDecomp/Wram/DerecDet.lean`) to the linked program `P` of `society_run_of_parts`
(`MinorDecomp/Drivers/Society.lean`):

* On every input `inp = q :: S.encode` with `M = inp.length + inp.foldr max 0 + 2`, the call-stack
  depth of `P` is at most `societyMainBudget θ₁ θ₂ T_f1 T_f2 T₁ T₂ q S.size + E`.
* Using the polynomial bounds on the two threshold testers (`T_f1`, `T_f2`) and the above-threshold
  bounds on `T₁` and `T₂`, this depth is bounded by `238 * M ^ d₀ + E` for a fixed exponent `d₀`
  independent of `q`.
* Choosing one fixed word-size constant `c'` with `c₀ ≤ c'`, `c + 1 ≤ c'`, `2 ≤ c'`, and
  `2 * F * (238 + E) + d₀ ≤ c'` guarantees that `P` runs at word size `wordSize c' inp - 1` with
  `F * D ≤ 2 ^ (wordSize c' inp - 1)`, so the compiled deterministic program `H` without recursion
  runs at word size `wordSize c' inp` with the same output and linear overhead in `cost`,
  `inp.length`, and `out.length`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep Filter Topology

private theorem society_input_length_le {q : ℕ} {S : Society} (hS : S.IsValid) :
    (q :: S.encode).length ≤ 2 * S.size + 4 := by
  have hsites : S.sites.length ≤ S.graph.n := by
    have hsub : S.sites.toFinset ⊆ Finset.range S.graph.n := by
      intro v hv
      exact Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
    calc S.sites.length = S.sites.toFinset.card := (List.toFinset_card_of_nodup hS.2.1).symm
      _ ≤ (Finset.range S.graph.n).card := Finset.card_le_card hsub
      _ = S.graph.n := Finset.card_range S.graph.n
  have henc := society_encode_length S
  simp only [List.length_cons, Society.size, Graph.size]
  omega

private theorem wordSize_le_sub_one {a b : ℕ} (h : a + 1 ≤ b) (x : List ℕ) :
    wordSize a x ≤ wordSize b x - 1 := by
  unfold wordSize
  have hpos : 1 ≤ Nat.log 2 (x.length + x.foldr max 0 + 2) + 1 := Nat.succ_pos _
  have hmul : (a + 1) * (Nat.log 2 (x.length + x.foldr max 0 + 2) + 1) ≤
      b * (Nat.log 2 (x.length + x.foldr max 0 + 2) + 1) :=
    Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem societyMainBudget_poly
    {θ₁ θ₂ : ℕ → ℕ} {d₁ d₂ dT₁ dT₂ : ℕ} {T_f1 T_f2 T₁ T₂ : ℕ → ℕ → ℕ}
    (hT₁_poly : ∀ q N, 4 ≤ q → θ₁ q ≤ N → T₁ q N ≤ (N + 2) ^ d₁)
    (hT₂_poly : ∀ u N, 4 ≤ u → θ₂ u ≤ N → T₂ u N ≤ (N + 2) ^ d₂)
    (hTf1_poly : ∀ p N, T_f1 p N ≤ fitsSpace dT₁ p N)
    (hTf2_poly : ∀ p N, T_f2 p N ≤ fitsSpace dT₂ p N)
    {q : ℕ} (hq : 4 ≤ q) (S : Society) :
    societyMainBudget θ₁ θ₂ T_f1 T_f2 T₁ T₂ q S.size ≤
      238 * ((q :: S.encode).length + (q :: S.encode).foldr max 0 + 2) ^
        max (2 * (dT₁ + 1)) (max (2 * (dT₂ + 1)) (max d₁ d₂)) := by
  let inp : List ℕ := q :: S.encode
  let M : ℕ := inp.length + inp.foldr max 0 + 2
  let d₀ : ℕ := max (2 * (dT₁ + 1)) (max (2 * (dT₂ + 1)) (max d₁ d₂))
  have hM_ge6 : 6 ≤ M := by
    have hlenS := society_encode_length S
    have hlen_inp : inp.length = S.encode.length + 1 := rfl
    omega
  have hq_le : q ≤ inp.foldr max 0 := le_max_left _ _
  have hS_le : S.size + 2 ≤ M := by
    have h1 := society_size_add_two_le S
    have h2 : S.encode.foldr max 0 ≤ inp.foldr max 0 := le_max_right _ _
    have h3 : S.encode.length ≤ inp.length := by simp [inp]
    omega
  have hqS_le : q + S.size + 2 ≤ M ^ 2 := by
    have h1 : q + S.size + 2 ≤ 2 * M := by omega
    have h2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
    simpa [sq] using le_trans h1 h2
  have huS_le : (2 * q - 2) + S.size + 2 ≤ M ^ 2 := by
    have h1 : (2 * q - 2) + S.size + 2 ≤ 3 * M := by omega
    have h2 : 3 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
    simpa [sq] using le_trans h1 h2
  have htf1_le : T_f1 q S.size ≤ M ^ d₀ := by
    have h1 : fitsSpace dT₁ q S.size ≤ (M ^ 2) ^ (dT₁ + 1) :=
      Nat.pow_le_pow_left hqS_le (dT₁ + 1)
    rw [← pow_mul] at h1
    exact le_trans (hTf1_poly q S.size)
      (le_trans h1 (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have htf2_le : T_f2 (2 * q - 2) S.size ≤ M ^ d₀ := by
    have h1 : fitsSpace dT₂ (2 * q - 2) S.size ≤ (M ^ 2) ^ (dT₂ + 1) :=
      Nat.pow_le_pow_left huS_le (dT₂ + 1)
    rw [← pow_mul] at h1
    exact le_trans (hTf2_poly (2 * q - 2) S.size)
      (le_trans h1 (Nat.pow_le_pow_right (by omega)
        (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hmt_le : societyMainTime θ₁ θ₂ T₁ T₂ q S.size ≤ 36 * M ^ d₀ := by
    unfold societyMainTime
    split_ifs with hthr
    · have h1 : T₁ q S.size ≤ M ^ d₀ :=
        le_trans (hT₁_poly q S.size hq hthr.1)
          (le_trans (Nat.pow_le_pow_left hS_le d₁)
            (Nat.pow_le_pow_right (by omega)
              (le_trans (le_max_left _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _)))))
      have h2 : T₂ (2 * q - 2) S.size ≤ M ^ d₀ :=
        le_trans (hT₂_poly (2 * q - 2) S.size (by omega) hthr.2)
          (le_trans (Nat.pow_le_pow_left hS_le d₂)
            (Nat.pow_le_pow_right (by omega)
              (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _)))))
      omega
    · exact Nat.zero_le _
  have h1_le : 1 ≤ M ^ d₀ := Nat.one_le_pow d₀ M (by omega)
  unfold societyMainBudget
  change T_f1 q S.size + T_f2 (2 * q - 2) S.size + societyMainTime θ₁ θ₂ T₁ T₂ q S.size + 200 ≤
    238 * M ^ d₀
  omega

/-- **Theorem 2.2 with a non-recursive program**, from the unpacked components of
`CrookedPathsContract` and `CylinderContract`, `SmallSocietyContract`, and polynomial time bounds
for the two threshold testers (`T_f1`, `T_f2`). -/
theorem theorem_2_2_nonRec_of_parts
    {T₁ : ℕ → ℕ → ℕ} {θ₁ : ℕ → ℕ} {d₁ dF₁ : ℕ} {T_f1 : ℕ → ℕ → ℕ}
    (hT₁_al : AlmostLinear T₁) (hθ₁_comp : Computable θ₁) (hTf1_al : AlmostLinear T_f1)
    (hT₁_poly : ∀ q N, 4 ≤ q → θ₁ q ≤ N → T₁ q N ≤ (N + 2) ^ d₁)
    {mCP : Module String} {entryCP fitsCP : String}
    (hCP_nr : mCP.NoRand) (hCP_nd : mCP.names.Nodup)
    (hCP_meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mCP.Placed p idx →
      Meets w p (idx entryCP) (crookedPathsSpec w T₁) ∧
      Meets w p (idx fitsCP) (thresholdFitsSpec w θ₁ dF₁ T_f1))
    {T₂ : ℕ → ℕ → ℕ} {θ₂ : ℕ → ℕ} {d₂ dF₂ : ℕ} {T_f2 : ℕ → ℕ → ℕ}
    (hT₂_al : AlmostLinear T₂) (hθ₂_comp : Computable θ₂) (hTf2_al : AlmostLinear T_f2)
    (hT₂_poly : ∀ u N, 4 ≤ u → θ₂ u ≤ N → T₂ u N ≤ (N + 2) ^ d₂)
    {mCyl : Module String} {entryCyl fitsCyl : String}
    (hCyl_nr : mCyl.NoRand) (hCyl_nd : mCyl.names.Nodup)
    (hCyl_meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mCyl.Placed p idx →
      Meets w p (idx entryCyl) (cylinderSpec w T₂) ∧
      Meets w p (idx fitsCyl) (thresholdFitsSpec w θ₂ dF₂ T_f2))
    (hSmall : SmallSocietyContract)
    {dT₁ dT₂ : ℕ}
    (hTf1_poly : ∀ p N, T_f1 p N ≤ fitsSpace dT₁ p N)
    (hTf2_poly : ∀ p N, T_f2 p N ≤ fitsSpace dT₂ p N) :
    SocietyStatement := by
  obtain ⟨c, E, T_tot, P, hT_tot_al, hP_det, hrun_all⟩ :=
    society_run_of_parts hT₁_al hθ₁_comp hTf1_al hT₁_poly hCP_nr hCP_nd hCP_meets
      hT₂_al hθ₂_comp hTf2_al hT₂_poly hCyl_nr hCyl_nd hCyl_meets hSmall
  obtain ⟨H, hH_nr, hH_det, A, B, C₀, F, c₀, hsim⟩ := Wram.derec_wordSize_det P hP_det
  let d₀ : ℕ := max (2 * (dT₁ + 1)) (max (2 * (dT₂ + 1)) (max d₁ d₂))
  let k_F : ℕ := 2 * F * (238 + E)
  let c' : ℕ := max c₀ (max (c + 1) (max 2 (k_F + d₀)))
  let T' : ℕ → ℕ → ℕ := fun q N => (A + B) * T_tot q N + (2 * B * N + (4 * B + C₀))
  have hT'_al : AlmostLinear T' :=
    (hT_tot_al.const_mul (A + B)).add (AlmostLinear.linear_nat (2 * B) (4 * B + C₀))
  have ⟨C', hC'_comp, hC'_bound⟩ := hT'_al
  refine ⟨c', C', hC'_comp, H, hH_det, hH_nr, fun q hq => ?_⟩
  obtain ⟨K', ε', hε'_tendsto, hK'_bound⟩ := hT'_al.exists_tendsto q
  refine ⟨K', ε', hε'_tendsto, fun S hS ω => ?_⟩
  let inp : List ℕ := q :: S.encode
  let M : ℕ := inp.length + inp.foldr max 0 + 2
  have hc₀_le : c₀ ≤ c' := le_max_left _ _
  have hc_succ_le : c + 1 ≤ c' := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2_le : 2 ≤ c' :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hkFd₀_le : k_F + d₀ ≤ c' :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hw_ge : wordSize c inp ≤ wordSize c' inp - 1 :=
    wordSize_le_sub_one hc_succ_le inp
  have hw1_ge : wordSize 1 inp ≤ wordSize c' inp - 1 :=
    wordSize_le_sub_one h2_le inp
  have hw_pos : 1 ≤ wordSize c' inp := by
    have : 1 ≤ wordSize 1 inp := by
      unfold wordSize
      exact Nat.one_mul _ ▸ Nat.succ_pos _
    omega
  have hwords : ∀ v ∈ inp, v < 2 ^ (wordSize c' inp - 1) := fun v hv =>
    lt_of_lt_of_le (lt_two_pow_wordSize_of_mem le_rfl hv)
      (Nat.pow_le_pow_right (by omega) hw1_ge)
  obtain ⟨out, cost, -, hrunD, hans, hcost_le, hout_le⟩ :=
    hrun_all q hq S hS ω (wordSize c' inp - 1) hw_ge
  -- Bound `F * (societyMainBudget … + E) ≤ 2 ^ (wordSize c' inp - 1)`.
  have hM_ge6 : 6 ≤ M := by
    have hlenS := society_encode_length S
    have hlen_inp : inp.length = S.encode.length + 1 := rfl
    omega
  have hD_le : societyMainBudget θ₁ θ₂ T_f1 T_f2 T₁ T₂ q S.size + E ≤ (238 + E) * M ^ d₀ := by
    have hmb := societyMainBudget_poly hT₁_poly hT₂_poly hTf1_poly hTf2_poly hq S
    have h1_le : 1 ≤ M ^ d₀ := Nat.one_le_pow d₀ M (by omega)
    have hE_le : E ≤ E * M ^ d₀ := Nat.le_mul_of_pos_right E h1_le
    calc societyMainBudget θ₁ θ₂ T_f1 T_f2 T₁ T₂ q S.size + E
        ≤ 238 * M ^ d₀ + E * M ^ d₀ := Nat.add_le_add hmb hE_le
      _ = (238 + E) * M ^ d₀ := (Nat.add_mul 238 E (M ^ d₀)).symm
  have hFD_le : F * (societyMainBudget θ₁ θ₂ T_f1 T_f2 T₁ T₂ q S.size + E) ≤
      2 ^ (wordSize c' inp - 1) := by
    have h2FD : 2 * (F * (societyMainBudget θ₁ θ₂ T_f1 T_f2 T₁ T₂ q S.size + E)) ≤
        k_F * M ^ d₀ := by
      calc 2 * (F * (societyMainBudget θ₁ θ₂ T_f1 T_f2 T₁ T₂ q S.size + E))
          ≤ 2 * (F * ((238 + E) * M ^ d₀)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left F hD_le)
        _ = k_F * M ^ d₀ := by dsimp only [k_F]; ring
    have hkF_le : k_F ≤ M ^ k_F :=
      le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega : 2 ≤ M) k_F)
    have hpow_lt : M ^ c' < 2 ^ wordSize c' inp := pow_lt_two_pow_wordSize (by omega) inp
    have h2pow : 2 ^ wordSize c' inp = 2 * 2 ^ (wordSize c' inp - 1) := by
      have hsucc : wordSize c' inp - 1 + 1 = wordSize c' inp := by omega
      conv_lhs => rw [← hsucc, pow_succ']
    have hchain : k_F * M ^ d₀ < 2 * 2 ^ (wordSize c' inp - 1) := by
      calc k_F * M ^ d₀ ≤ M ^ k_F * M ^ d₀ := Nat.mul_le_mul_right _ hkF_le
        _ = M ^ (k_F + d₀) := (pow_add M k_F d₀).symm
        _ ≤ M ^ c' := Nat.pow_le_pow_right (by omega) hkFd₀_le
        _ < 2 ^ wordSize c' inp := hpow_lt
        _ = 2 * 2 ^ (wordSize c' inp - 1) := h2pow
    omega
  obtain ⟨cost', hrunH, hcost'_le⟩ := hsim c' hc₀_le inp hwords _ hFD_le ω out cost hrunD
  have hcost'_T' : cost' ≤ T' q S.size := by
    have hlen_le : inp.length ≤ 2 * S.size + 4 := society_input_length_le hS
    have h1 : A * cost ≤ A * T_tot q S.size := Nat.mul_le_mul_left A hcost_le
    have h2 : B * (inp.length + out.length) ≤ B * (2 * S.size + 4 + T_tot q S.size) :=
      Nat.mul_le_mul_left B (Nat.add_le_add hlen_le hout_le)
    have h3 : A * T_tot q S.size + B * (2 * S.size + 4 + T_tot q S.size) + C₀ = T' q S.size := by
      dsimp only [T']; ring
    omega
  refine ⟨out, cost', hrunH, hans, ?_, fun k => ?_⟩
  · exact le_trans (Nat.cast_le.mpr hcost'_T') (hK'_bound S.size)
  · exact le_trans (Nat.cast_le.mpr hcost'_T') (hC'_bound q S.size k)

/-- **Theorem 2.2 from module contracts** (Section 2):
given `CrookedPathsContract` and `CylinderContract`, the single deterministic program without
recursion (using `smallSocietyContract_of_contracts` below the thresholds) proves
`SocietyStatement` with one fixed word-size constant `c` independent of `q`. -/
theorem theorem_2_2_of_contracts
    (hCP : CrookedPathsContract)
    (hCyl : CylinderContract) :
    SocietyStatement := by
  have hSmall : SmallSocietyContract := smallSocietyContract_of_contracts hCP hCyl
  obtain ⟨T₁, θ₁, d₁, dF₁, dT₁, T_f1, hT₁_al, hθ₁_comp, hTf1_al, hTf1_poly, hT₁_poly,
    mCP, entryCP, fitsCP, hCP_nr, hCP_nd, _, _, hCP_meets⟩ := hCP
  obtain ⟨T₂, θ₂, d₂, dF₂, dT₂, T_f2, hT₂_al, hθ₂_comp, hTf2_al, hTf2_poly, hT₂_poly,
    mCyl, entryCyl, fitsCyl, hCyl_nr, hCyl_nd, _, _, hCyl_meets⟩ := hCyl
  exact theorem_2_2_nonRec_of_parts
    hT₁_al hθ₁_comp hTf1_al hT₁_poly hCP_nr hCP_nd hCP_meets
    hT₂_al hθ₂_comp hTf2_al hT₂_poly hCyl_nr hCyl_nd hCyl_meets
    hSmall hTf1_poly hTf2_poly

end MinorDecomp
