module

public import MinorDecomp.Nest.LetterCrossHostNodes
import MinorDecomp.Wram.FastArithHook

/-!
# Paste node-disjointness for the crosscap host (Lemma 10.7)

Continuing from `LetterCrossHostNodes`, this file proves the node-disjointness side conditions
required for the three face pastes (`paste1_disj`, `paste2_disj`, `paste3_disj`).
-/

namespace MinorDecomp

@[expose] public section

namespace LetterCrossHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterCrossHostInput S Z Vout Eout sph)

private theorem idxOf_Ωa_rot_inX {v : ℕ} (hv : v ∈ I.inX) :
    (I.Ωa.rotate I.shift).idxOf v = 1 + I.inX.idxOf v := by
  have hnd' : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  have hlt := List.idxOf_lt_length_of_mem hv
  have hlen : 1 + I.inX.idxOf v < (I.Ωa.rotate I.shift).length := by rw [I.Ωa_eq]; simp; wr_omega
  have hget : (I.Ωa.rotate I.shift)[1 + I.inX.idxOf v]'hlen = v := by
    have h1 : I.Ωa.rotate I.shift =
        ([I.x1] ++ I.inX) ++ ([I.xR] ++ I.G1 ++ [I.y1] ++ I.inY.reverse ++ [I.yR] ++ I.G2) := by
      rw [I.Ωa_eq]; simp [List.append_assoc]
    rw [List.getElem_of_eq h1 hlen, List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_right (by simp)]
    simp only [List.length_singleton, Nat.add_sub_cancel_left]
    exact List.getElem_idxOf hlt
  have hi := hnd'.idxOf_getElem (1 + I.inX.idxOf v) hlen
  rw [hget] at hi; exact hi

private theorem idxOf_Ωa_rot_inY {v : ℕ} (hv : v ∈ I.inY) :
    (I.Ωa.rotate I.shift).idxOf v =
      3 + I.inX.length + I.G1.length + (I.inY.length - 1 - I.inY.idxOf v) := by
  have hnd' : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  have hlt := List.idxOf_lt_length_of_mem hv
  have hlen : 3 + I.inX.length + I.G1.length + (I.inY.length - 1 - I.inY.idxOf v) <
      (I.Ωa.rotate I.shift).length := by rw [I.Ωa_eq]; simp; wr_omega
  have hget : (I.Ωa.rotate I.shift)[3 + I.inX.length + I.G1.length +
      (I.inY.length - 1 - I.inY.idxOf v)]'hlen = v := by
    have h1 : I.Ωa.rotate I.shift =
        (([I.x1] ++ I.inX ++ [I.xR] ++ I.G1 ++ [I.y1]) ++ I.inY.reverse) ++ ([I.yR] ++ I.G2) := by
      rw [I.Ωa_eq]; simp [List.append_assoc]
    rw [List.getElem_of_eq h1 hlen, List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_right (by simp; wr_omega), List.getElem_reverse]
    refine (?_ : _ = I.inY[I.inY.idxOf v]'hlt).trans (List.getElem_idxOf hlt)
    congr 1; simp; wr_omega
  have hi := hnd'.idxOf_getElem _ hlen
  rw [hget] at hi; exact hi

private theorem idxOf_Ωr_inX {v : ℕ} (hv : v ∈ I.inX) : I.Ωr.idxOf v = 1 + I.inX.idxOf v := by
  have hlt := List.idxOf_lt_length_of_mem hv
  have hlen : 1 + I.inX.idxOf v < I.Ωr.length := by rw [I.Ωr_eq]; simp; wr_omega
  have hget : I.Ωr[1 + I.inX.idxOf v]'hlen = v := by
    have h1 : I.Ωr = ([I.x1] ++ I.inX) ++ ([I.xR] ++ I.inR ++ [I.yR] ++ I.inY ++ [I.y1] ++ I.inL) := by
      rw [I.Ωr_eq]; simp [List.append_assoc]
    rw [List.getElem_of_eq h1 hlen, List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_right (by simp)]
    simp only [List.length_singleton, Nat.add_sub_cancel_left]
    exact List.getElem_idxOf hlt
  have hi := I.Ωr_nd.idxOf_getElem (1 + I.inX.idxOf v) hlen
  rw [hget] at hi; exact hi

private theorem idxOf_Ωr_inY {v : ℕ} (hv : v ∈ I.inY) :
    I.Ωr.idxOf v = 3 + I.inX.length + I.inR.length + I.inY.idxOf v := by
  have hlt := List.idxOf_lt_length_of_mem hv
  have hlen : 3 + I.inX.length + I.inR.length + I.inY.idxOf v < I.Ωr.length := by
    rw [I.Ωr_eq]; simp; wr_omega
  have hget : I.Ωr[3 + I.inX.length + I.inR.length + I.inY.idxOf v]'hlen = v := by
    have h1 : I.Ωr = (([I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR]) ++ I.inY) ++ ([I.y1] ++ I.inL) := by
      rw [I.Ωr_eq]; simp [List.append_assoc]
    rw [List.getElem_of_eq h1 hlen, List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_right (by simp; wr_omega)]
    refine (?_ : _ = I.inY[I.inY.idxOf v]'hlt).trans (List.getElem_idxOf hlt)
    congr 1; simp; wr_omega
  have hi := I.Ωr_nd.idxOf_getElem _ hlen
  rw [hget] at hi; exact hi

private theorem mem_W1_ν_bounds {v : ℕ} (hv : v ∈ I.W1.ν) :
    (v ∈ I.inX → I.inX.idxOf I.W1.endLab ≤ I.inX.idxOf v) ∧
    (v ∈ I.inY → I.inY.idxOf I.W1.startLab ≤ I.inY.idxOf v) := by
  have hrot_nd : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  have hrot_len : (I.Ωa.rotate I.shift).length = I.Ωa.length := by simp
  have hlen : I.Ωa.length = 4 + I.inX.length + I.G1.length + I.inY.length + I.G2.length := by
    rw [← hrot_len, I.Ωa_eq]; simp; wr_omega
  obtain ⟨_, hW1e, hW1s, _⟩ := I.Ωa_rot_positions
  have hlt1 := List.idxOf_lt_length_of_mem I.W1_ends.2
  have hlt2 := List.idxOf_lt_length_of_mem I.W1_ends.1
  have hW1_steps : I.W1.steps =
      (I.Ωa.rotate I.shift).idxOf I.W1.startLab - (I.Ωa.rotate I.shift).idxOf I.W1.endLab := by
    rw [show I.W1.steps = letterSteps I.Ωa.length I.W1.i₁ I.W1.i₂ from rfl,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W1.hi₁ I.W1.hi₂]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) ((I.Ωa.rotate I.shift).idxOf I.W1.endLab) = _
    rw [hW1e, hW1s, hrot_len, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
    constructor <;> intro hmem
    · by_cases hk0 : k = 0
      · subst hk0; rw [I.W1.hfirst] at hmem; exact absurd I.W1_ends.1 (I.inX_disj_inY hmem)
      by_cases hkl : k = I.W1.Φ.length
      · subst hkl; rw [I.W1.hlast]; exact le_rfl
      · exact absurd (I.mem_Ωa_of_banks (by simp [Xb, hmem]))
          (I.W1.hinner k (by wr_omega) (by have := I.W1.hlen; wr_omega))
    · by_cases hk0 : k = 0
      · subst hk0; rw [I.W1.hfirst]; exact le_rfl
      by_cases hkl : k = I.W1.Φ.length
      · subst hkl; rw [I.W1.hlast] at hmem; exact absurd hmem (I.inX_disj_inY I.W1_ends.2)
      · exact absurd (I.mem_Ωa_of_banks (by simp [Yb, hmem]))
          (I.W1.hinner k (by wr_omega) (by have := I.W1.hlen; wr_omega))
  · rw [arcLabs_rotate I.Ωa_nd I.shift I.W1.i₂ I.W1.steps I.W1.hi₂] at h
    obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp h
    rw [List.mem_range] at hd
    have hidx : (I.Ωa.rotate I.shift).idxOf v =
        ((I.Ωa.rotate I.shift).idxOf I.W1.endLab + d) % (I.Ωa.rotate I.shift).length := by
      have hpos : 0 < (I.Ωa.rotate I.shift).length := by wr_omega
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)] at hdeq
      rw [← hdeq]
      exact hrot_nd.idxOf_getElem _ _
    have hmod : ((I.Ωa.rotate I.shift).idxOf I.W1.endLab + d) % (I.Ωa.rotate I.shift).length =
        (I.Ωa.rotate I.shift).idxOf I.W1.endLab + d := Nat.mod_eq_of_lt (by wr_omega)
    rw [hmod] at hidx
    constructor <;> intro hmem
    · rw [I.idxOf_Ωa_rot_inX hmem] at hidx; wr_omega
    · rw [I.idxOf_Ωa_rot_inY hmem] at hidx
      have := List.idxOf_lt_length_of_mem hmem; wr_omega

private theorem mem_W2_ν_bounds {v : ℕ} (hv : v ∈ I.W2.ν) :
    (v ∈ I.inX → I.inX.idxOf v ≤ I.inX.idxOf I.W2.startLab) ∧
    (v ∈ I.inY → I.inY.idxOf v ≤ I.inY.idxOf I.W2.endLab) := by
  have hrot_nd : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  have hrot_len : (I.Ωa.rotate I.shift).length = I.Ωa.length := by simp
  have hlen : I.Ωa.length = 4 + I.inX.length + I.G1.length + I.inY.length + I.G2.length := by
    rw [← hrot_len, I.Ωa_eq]; simp; wr_omega
  obtain ⟨hW2s, _, _, hW2e⟩ := I.Ωa_rot_positions
  have hlt1 := List.idxOf_lt_length_of_mem I.W2_ends.1
  have hlt2 := List.idxOf_lt_length_of_mem I.W2_ends.2
  have hW2_steps : I.W2.steps =
      (I.Ωa.rotate I.shift).idxOf I.W2.startLab + I.Ωa.length -
        (I.Ωa.rotate I.shift).idxOf I.W2.endLab := by
    rw [show I.W2.steps = letterSteps I.Ωa.length I.W2.i₁ I.W2.i₂ from rfl,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W2.hi₁ I.W2.hi₂]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) ((I.Ωa.rotate I.shift).idxOf I.W2.endLab) = _
    rw [hW2e, hW2s, hrot_len, crossHostSteps_of_gt (by wr_omega) (by wr_omega)]
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
    constructor <;> intro hmem
    · by_cases hk0 : k = 0
      · subst hk0; rw [I.W2.hfirst]; exact le_rfl
      by_cases hkl : k = I.W2.Φ.length
      · subst hkl; rw [I.W2.hlast] at hmem; exact absurd I.W2_ends.2 (I.inX_disj_inY hmem)
      · exact absurd (I.mem_Ωa_of_banks (by simp [Xb, hmem]))
          (I.W2.hinner k (by wr_omega) (by have := I.W2.hlen; wr_omega))
    · by_cases hk0 : k = 0
      · subst hk0; rw [I.W2.hfirst] at hmem; exact absurd hmem (I.inX_disj_inY I.W2_ends.1)
      by_cases hkl : k = I.W2.Φ.length
      · subst hkl; rw [I.W2.hlast]; exact le_rfl
      · exact absurd (I.mem_Ωa_of_banks (by simp [Yb, hmem]))
          (I.W2.hinner k (by wr_omega) (by have := I.W2.hlen; wr_omega))
  · rw [arcLabs_rotate I.Ωa_nd I.shift I.W2.i₂ I.W2.steps I.W2.hi₂] at h
    obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp h
    rw [List.mem_range] at hd
    have hidx : (I.Ωa.rotate I.shift).idxOf v =
        ((I.Ωa.rotate I.shift).idxOf I.W2.endLab + d) % (I.Ωa.rotate I.shift).length := by
      have hpos : 0 < (I.Ωa.rotate I.shift).length := by wr_omega
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)] at hdeq
      rw [← hdeq]
      exact hrot_nd.idxOf_getElem _ _
    have hcases : (I.Ωa.rotate I.shift).idxOf I.W2.endLab ≤ (I.Ωa.rotate I.shift).idxOf v ∨
        (I.Ωa.rotate I.shift).idxOf v < (I.Ωa.rotate I.shift).idxOf I.W2.startLab := by
      by_cases hwrap : (I.Ωa.rotate I.shift).idxOf I.W2.endLab + d < (I.Ωa.rotate I.shift).length
      · left; rw [hidx, Nat.mod_eq_of_lt hwrap]; wr_omega
      · right
        have hsub : ((I.Ωa.rotate I.shift).idxOf I.W2.endLab + d) % (I.Ωa.rotate I.shift).length =
            (I.Ωa.rotate I.shift).idxOf I.W2.endLab + d - (I.Ωa.rotate I.shift).length := by
          rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
        rw [hidx, hsub]; wr_omega
    constructor <;> intro hmem
    · rw [I.idxOf_Ωa_rot_inX hmem] at hcases
      have := List.idxOf_lt_length_of_mem hmem; wr_omega
    · rw [I.idxOf_Ωa_rot_inY hmem] at hcases
      have := List.idxOf_lt_length_of_mem hmem; wr_omega

private theorem mem_S1_ν_bounds {v : ℕ} (hv : v ∈ I.S1.ν) :
    (v ∈ I.inX → I.inX.idxOf v ≤ I.inX.idxOf I.S1.startLab) ∧
    (v ∈ I.inY → I.inY.idxOf I.S1.endLab ≤ I.inY.idxOf v) := by
  have hlen : I.Ωr.length = 4 + I.inX.length + I.inR.length + I.inY.length + I.inL.length := by
    rw [I.Ωr_eq]; simp; wr_omega
  obtain ⟨hS1s, _, _, hS1e⟩ := I.Ωr_positions
  have hlt1 := List.idxOf_lt_length_of_mem I.S1_ends.1
  have hlt2 := List.idxOf_lt_length_of_mem I.S1_ends.2
  have hi1 : I.S1.i₁ = I.Ωr.idxOf I.S1.startLab := (I.Ωr_nd.idxOf_getElem _ I.S1.hi₁).symm
  have hi2 : I.S1.i₂ = I.Ωr.idxOf I.S1.endLab := (I.Ωr_nd.idxOf_getElem _ I.S1.hi₂).symm
  have hS1_steps : I.S1.steps = I.Ωr.idxOf I.S1.startLab + I.Ωr.length - I.Ωr.idxOf I.S1.endLab := by
    change letterSteps I.Ωr.length I.S1.i₁ I.S1.i₂ = _
    rw [hi1, hi2, hS1e, hS1s, crossHostSteps_of_gt (by wr_omega) (by wr_omega)]
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
    constructor <;> intro hmem
    · by_cases hk0 : k = 0
      · subst hk0; rw [I.S1.hfirst]; exact le_rfl
      by_cases hkl : k = I.S1.Φ.length
      · subst hkl; rw [I.S1.hlast] at hmem; exact absurd I.S1_ends.2 (I.inX_disj_inY hmem)
      · exact absurd (I.mem_Ωr_of_banks (by simp [Xb, hmem]))
          (I.S1.hinner k (by wr_omega) (by have := I.S1.hlen; wr_omega))
    · by_cases hk0 : k = 0
      · subst hk0; rw [I.S1.hfirst] at hmem; exact absurd hmem (I.inX_disj_inY I.S1_ends.1)
      by_cases hkl : k = I.S1.Φ.length
      · subst hkl; rw [I.S1.hlast]; exact le_rfl
      · exact absurd (I.mem_Ωr_of_banks (by simp [Yb, hmem]))
          (I.S1.hinner k (by wr_omega) (by have := I.S1.hlen; wr_omega))
  · obtain ⟨d, hd, hdeq⟩ := I.farR.mem_arcLabs.mp h
    have hidx : I.Ωr.idxOf v = (I.Ωr.idxOf I.S1.endLab + d) % I.Ωr.length := by
      rw [← hdeq, hi2, I.Ωr_nd.idxOf_getElem]
    have hcases : I.Ωr.idxOf I.S1.endLab ≤ I.Ωr.idxOf v ∨ I.Ωr.idxOf v < I.Ωr.idxOf I.S1.startLab := by
      by_cases hwrap : I.Ωr.idxOf I.S1.endLab + d < I.Ωr.length
      · left; rw [hidx, Nat.mod_eq_of_lt hwrap]; wr_omega
      · right
        have hsub : (I.Ωr.idxOf I.S1.endLab + d) % I.Ωr.length =
            I.Ωr.idxOf I.S1.endLab + d - I.Ωr.length := by
          rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
        rw [hidx, hsub]; wr_omega
    constructor <;> intro hmem
    · rw [I.idxOf_Ωr_inX hmem] at hcases
      have := List.idxOf_lt_length_of_mem hmem; wr_omega
    · rw [I.idxOf_Ωr_inY hmem] at hcases
      have := List.idxOf_lt_length_of_mem hmem; wr_omega

private theorem mem_S2_ν_bounds {v : ℕ} (hv : v ∈ I.S2.ν) :
    (v ∈ I.inX → I.inX.idxOf I.S2.endLab ≤ I.inX.idxOf v) ∧
    (v ∈ I.inY → I.inY.idxOf v ≤ I.inY.idxOf I.S2.startLab) := by
  have hlen : I.Ωr.length = 4 + I.inX.length + I.inR.length + I.inY.length + I.inL.length := by
    rw [I.Ωr_eq]; simp; wr_omega
  obtain ⟨_, hS2e, hS2s, _⟩ := I.Ωr_positions
  have hlt1 := List.idxOf_lt_length_of_mem I.S2_ends.2
  have hlt2 := List.idxOf_lt_length_of_mem I.S2_ends.1
  have hi1 : I.S2.i₁ = I.Ωr.idxOf I.S2.startLab := (I.Ωr_nd.idxOf_getElem _ I.S2.hi₁).symm
  have hi2 : I.S2.i₂ = I.Ωr.idxOf I.S2.endLab := (I.Ωr_nd.idxOf_getElem _ I.S2.hi₂).symm
  have hS2_steps : I.S2.steps = I.Ωr.idxOf I.S2.startLab - I.Ωr.idxOf I.S2.endLab := by
    change letterSteps I.Ωr.length I.S2.i₁ I.S2.i₂ = _
    rw [hi1, hi2, hS2e, hS2s, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
    constructor <;> intro hmem
    · by_cases hk0 : k = 0
      · subst hk0; rw [I.S2.hfirst] at hmem; exact absurd I.S2_ends.1 (I.inX_disj_inY hmem)
      by_cases hkl : k = I.S2.Φ.length
      · subst hkl; rw [I.S2.hlast]; exact le_rfl
      · exact absurd (I.mem_Ωr_of_banks (by simp [Xb, hmem]))
          (I.S2.hinner k (by wr_omega) (by have := I.S2.hlen; wr_omega))
    · by_cases hk0 : k = 0
      · subst hk0; rw [I.S2.hfirst]; exact le_rfl
      by_cases hkl : k = I.S2.Φ.length
      · subst hkl; rw [I.S2.hlast] at hmem; exact absurd hmem (I.inX_disj_inY I.S2_ends.2)
      · exact absurd (I.mem_Ωr_of_banks (by simp [Yb, hmem]))
          (I.S2.hinner k (by wr_omega) (by have := I.S2.hlen; wr_omega))
  · obtain ⟨d, hd, hdeq⟩ := I.farR.mem_arcLabs.mp h
    have hidx : I.Ωr.idxOf v = I.Ωr.idxOf I.S2.endLab + d := by
      rw [← hdeq, hi2, I.Ωr_nd.idxOf_getElem, Nat.mod_eq_of_lt (by wr_omega)]
    constructor <;> intro hmem
    · rw [I.idxOf_Ωr_inX hmem] at hidx; wr_omega
    · rw [I.idxOf_Ωr_inY hmem] at hidx; wr_omega

private theorem mem_seg_or_end {bank : List ℕ} (hnd : bank.Nodup) {p q v : ℕ}
    (hp : p ∈ bank) (hq : q ∈ bank) (hv : v ∈ bank)
    (h1 : (bank.idxOf p ≤ bank.idxOf v ∧ bank.idxOf v ≤ bank.idxOf q) ∨
          (bank.idxOf q ≤ bank.idxOf v ∧ bank.idxOf v ≤ bank.idxOf p)) :
    v ∈ letterSeg bank p q ∨ v = p ∨ v = q := by
  by_cases hvp : v = p
  · exact Or.inr (Or.inl hvp)
  by_cases hvq : v = q
  · exact Or.inr (Or.inr hvq)
  left
  rw [mem_letterSeg_iff hnd hp hq]
  have hne_p : bank.idxOf v ≠ bank.idxOf p := fun h => hvp (by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)]; congr 1)
  have hne_q : bank.idxOf v ≠ bank.idxOf q := fun h => hvq (by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hq)]; congr 1)
  refine ⟨hv, ?_⟩
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨le_trans ha hb, ha, lt_of_le_of_ne hb hne_q⟩
  · exact Or.inr ⟨by wr_omega, lt_of_le_of_ne ha (Ne.symm hne_q), hb⟩

/-- Node-disjointness for Paste 1 (`B` + `I.farA.farMap` along `f_outer`). -/
theorem paste1_disj {v : ℕ} (hB : v ∈ I.skelLabs) (hA : I.farA.farMap.IsNode v) :
    v ∈ I.fOuterLabs := by
  rcases I.mem_skelLabs_imp_far hB with h | h
  · exact h
  · have hvR : v ∈ I.farR.ν := I.mem_fRectLabs_iff.mp h
    have hsh := I.shared v (Or.inl (I.farA.farMap_isNode_imp hA)) (Or.inl (I.mem_farR_ν_isNode hvR))
    have hΩa : v ∈ I.Ωa := I.mem_Ωa_of_banks (by simpa [Xb, Yb, List.append_assoc] using hsh)
    by_contra hnot
    exact I.farA.not_farMap_isNode_of_mem_Ω hΩa (fun hν => hnot (I.mem_fOuterLabs_iff.mpr hν)) hA

/-- Node-disjointness for Paste 2 (`P1` + `I.farR.farMap` along `f_rect`). -/
theorem paste2_disj {v : ℕ} (h1 : v ∈ I.skelLabs ∨ I.farA.farMap.IsNode v)
    (hR : I.farR.farMap.IsNode v) : v ∈ I.fRectLabs := by
  have hfromA : I.farA.farMap.IsNode v → v ∈ I.fRectLabs := fun hA => by
    have hsh := I.shared v (Or.inl (I.farA.farMap_isNode_imp hA)) (Or.inl (I.farR.farMap_isNode_imp hR))
    have hΩr : v ∈ I.Ωr := I.mem_Ωr_of_banks (by simpa [Xb, Yb, List.append_assoc] using hsh)
    by_contra hnot
    exact I.farR.not_farMap_isNode_of_mem_Ω hΩr (fun hν => hnot (I.mem_fRectLabs_iff.mpr hν)) hR
  rcases h1 with hB | hA
  · rcases I.mem_skelLabs_imp_far hB with hO | hRe
    · exact hfromA (I.farA_isNode_of_mem_ν (I.mem_fOuterLabs_iff.mp hO))
    · exact hRe
  · exact hfromA hA

/-- Node-disjointness for Paste 3 (`P2` + `M_near` along `f_open`). -/
theorem paste3_disj {v : ℕ}
    (h2 : v ∈ I.skelLabs ∨ I.farA.farMap.IsNode v ∨ I.farR.farMap.IsNode v)
    (hsph : sph.M.IsNode v) : v ∈ I.fOpenLabs := by
  rw [I.mem_fOpenLabs_iff]
  have hfar : I.farA.farMap.IsNode v ∨ I.farR.farMap.IsNode v := by
    rcases h2 with hB | hA | hR
    · rcases I.mem_skelLabs_imp_far hB with hO | hRe
      · exact Or.inl (I.farA_isNode_of_mem_ν (I.mem_fOuterLabs_iff.mp hO))
      · exact Or.inr (I.farR_isNode_of_mem_ν (I.mem_fRectLabs_iff.mp hRe))
    · exact Or.inl hA
    · exact Or.inr hR
  have hnds := I.mem_ft_of_nds
  have hW1s_ft := hnds.1 _ (I.W1.hfirst ▸ List.getElem_mem _)
  have hW1e_ft := hnds.1 _ (I.W1.hlast ▸ List.getElem_mem _)
  have hS1s_ft := hnds.2.1 _ (I.S1.hfirst ▸ List.getElem_mem _)
  have hS1e_ft := hnds.2.1 _ (I.S1.hlast ▸ List.getElem_mem _)
  have hW2s_ft := hnds.2.2.1 _ (I.W2.hfirst ▸ List.getElem_mem _)
  have hW2e_ft := hnds.2.2.1 _ (I.W2.hlast ▸ List.getElem_mem _)
  have hS2s_ft := hnds.2.2.2 _ (I.S2.hfirst ▸ List.getElem_mem _)
  have hS2e_ft := hnds.2.2.2 _ (I.S2.hlast ▸ List.getElem_mem _)
  have hX_S1_W2 : ∀ u ∈ I.inX,
      (I.inX.idxOf I.W2.startLab ≤ I.inX.idxOf u ∧ I.inX.idxOf u ≤ I.inX.idxOf I.S1.startLab) ∨
      (I.inX.idxOf I.S1.startLab ≤ I.inX.idxOf u ∧ I.inX.idxOf u ≤ I.inX.idxOf I.W2.startLab) →
      u ∈ I.ft := fun u hu h => by
    rcases mem_seg_or_end I.Ωr_sub_inX_nd I.S1_ends.1 I.W2_ends.1 hu h.symm with hm | rfl | rfl
    · unfold ft letterCrossFt
      rw [show letterSeg I.Xb I.S1.startLab I.W2.startLab =
          letterSeg I.inX I.S1.startLab I.W2.startLab from
            letterSeg_pad I.Xb_nd I.S1_ends.1 I.W2_ends.1]
      simp [hm]
    · exact hS1s_ft
    · exact hW2s_ft
  have hX_S2_W1 : ∀ u ∈ I.inX,
      (I.inX.idxOf I.S2.endLab ≤ I.inX.idxOf u ∧ I.inX.idxOf u ≤ I.inX.idxOf I.W1.endLab) ∨
      (I.inX.idxOf I.W1.endLab ≤ I.inX.idxOf u ∧ I.inX.idxOf u ≤ I.inX.idxOf I.S2.endLab) →
      u ∈ I.ft := fun u hu h => by
    rcases mem_seg_or_end I.Ωr_sub_inX_nd I.S2_ends.2 I.W1_ends.2 hu h with hm | rfl | rfl
    · unfold ft letterCrossFt
      rw [show letterSeg I.Xb I.S2.endLab I.W1.endLab =
          letterSeg I.inX I.S2.endLab I.W1.endLab from
            letterSeg_pad I.Xb_nd I.S2_ends.2 I.W1_ends.2]
      simp [hm]
    · exact hS2e_ft
    · exact hW1e_ft
  have hY_W1_S1 : ∀ u ∈ I.inY,
      (I.inY.idxOf I.S1.endLab ≤ I.inY.idxOf u ∧ I.inY.idxOf u ≤ I.inY.idxOf I.W1.startLab) ∨
      (I.inY.idxOf I.W1.startLab ≤ I.inY.idxOf u ∧ I.inY.idxOf u ≤ I.inY.idxOf I.S1.endLab) →
      u ∈ I.ft := fun u hu h => by
    rcases mem_seg_or_end I.Ωr_sub_inY_nd I.W1_ends.1 I.S1_ends.2 hu h.symm with hm | rfl | rfl
    · unfold ft letterCrossFt
      rw [show letterSeg I.Yb I.W1.startLab I.S1.endLab =
          letterSeg I.inY I.W1.startLab I.S1.endLab from
            letterSeg_pad I.Yb_nd I.W1_ends.1 I.S1_ends.2]
      simp [hm]
    · exact hW1s_ft
    · exact hS1e_ft
  have hY_W2_S2 : ∀ u ∈ I.inY,
      (I.inY.idxOf I.W2.endLab ≤ I.inY.idxOf u ∧ I.inY.idxOf u ≤ I.inY.idxOf I.S2.startLab) ∨
      (I.inY.idxOf I.S2.startLab ≤ I.inY.idxOf u ∧ I.inY.idxOf u ≤ I.inY.idxOf I.W2.endLab) →
      u ∈ I.ft := fun u hu h => by
    rcases mem_seg_or_end I.Ωr_sub_inY_nd I.W2_ends.2 I.S2_ends.1 hu h with hm | rfl | rfl
    · unfold ft letterCrossFt
      rw [show letterSeg I.Yb I.W2.endLab I.S2.startLab =
          letterSeg I.inY I.W2.endLab I.S2.startLab from
            letterSeg_pad I.Yb_nd I.W2_ends.2 I.S2_ends.1]
      simp [hm]
    · exact hW2e_ft
    · exact hS2s_ft
  rcases hfar with hA | hR <;> rcases I.sph_isNode_imp hsph with hW1 | hS1 | hW2 | hS2
  · exact hnds.1 v (I.farA.mem_ch1_nds_of_far_and_piece hA hW1)
  · have hMr : I.Mr.M.IsNode v := by
      obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.S1.hM I.S1.hχ I.S1.isCycle v).mp hS1
      exact ⟨z, hl⟩
    have hsh : v ∈ I.Xb ++ I.Yb := by
      simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inl (I.farA.farMap_isNode_imp hA)) (Or.inl hMr)
    have hvA : v ∈ I.farA.ν := by
      by_contra hn; exact I.farA.not_farMap_isNode_of_mem_Ω (I.mem_Ωa_of_banks hsh) hn hA
    have hvS1 : v ∈ I.S1.ν := I.farR.mem_ch2_ν_of_piece_node (I.mem_Ωr_of_banks hsh) hS1
    rcases I.mem_farA_ν_banks hvA hsh with ⟨hx, hx1, _⟩ | ⟨hy, _, hy2⟩
    · exact hX_S1_W2 v hx (Or.inl ⟨hx1, (I.mem_S1_ν_bounds hvS1).1 hx⟩)
    · exact hY_W1_S1 v hy (Or.inl ⟨(I.mem_S1_ν_bounds hvS1).2 hy, hy2⟩)
  · exact hnds.2.2.1 v (I.farA.mem_ch2_nds_of_far_and_piece hA hW2)
  · have hMr : I.Mr.M.IsNode v := by
      obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.S2.hM I.S2.hχ I.S2.isCycle v).mp hS2
      exact ⟨z, hl⟩
    have hsh : v ∈ I.Xb ++ I.Yb := by
      simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inl (I.farA.farMap_isNode_imp hA)) (Or.inl hMr)
    have hvA : v ∈ I.farA.ν := by
      by_contra hn; exact I.farA.not_farMap_isNode_of_mem_Ω (I.mem_Ωa_of_banks hsh) hn hA
    have hvS2 : v ∈ I.S2.ν := I.farR.mem_ch1_ν_of_piece_node (I.mem_Ωr_of_banks hsh) hS2
    rcases I.mem_farA_ν_banks hvA hsh with ⟨hx, _, hx2⟩ | ⟨hy, hy1, _⟩
    · exact hX_S2_W1 v hx (Or.inl ⟨(I.mem_S2_ν_bounds hvS2).1 hx, hx2⟩)
    · exact hY_W2_S2 v hy (Or.inl ⟨hy1, (I.mem_S2_ν_bounds hvS2).2 hy⟩)
  · have hMa : I.Ma.M.IsNode v := by
      obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp hW1
      exact ⟨z, hl⟩
    have hsh : v ∈ I.Xb ++ I.Yb := by
      simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inl hMa) (Or.inl (I.farR.farMap_isNode_imp hR))
    have hvR : v ∈ I.farR.ν := by
      by_contra hn; exact I.farR.not_farMap_isNode_of_mem_Ω (I.mem_Ωr_of_banks hsh) hn hR
    have hvW1 : v ∈ I.W1.ν := I.farA.mem_ch1_ν_of_piece_node (I.mem_Ωa_of_banks hsh) hW1
    rcases I.mem_farR_ν_banks hvR hsh with ⟨hx, _, hx2⟩ | ⟨hy, _, hy2⟩
    · exact hX_S2_W1 v hx (Or.inr ⟨(I.mem_W1_ν_bounds hvW1).1 hx, hx2⟩)
    · exact hY_W1_S1 v hy (Or.inr ⟨(I.mem_W1_ν_bounds hvW1).2 hy, hy2⟩)
  · exact hnds.2.1 v (I.farR.mem_ch2_nds_of_far_and_piece hR hS1)
  · have hMa : I.Ma.M.IsNode v := by
      obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp hW2
      exact ⟨z, hl⟩
    have hsh : v ∈ I.Xb ++ I.Yb := by
      simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inl hMa) (Or.inl (I.farR.farMap_isNode_imp hR))
    have hvR : v ∈ I.farR.ν := by
      by_contra hn; exact I.farR.not_farMap_isNode_of_mem_Ω (I.mem_Ωr_of_banks hsh) hn hR
    have hvW2 : v ∈ I.W2.ν := I.farA.mem_ch2_ν_of_piece_node (I.mem_Ωa_of_banks hsh) hW2
    rcases I.mem_farR_ν_banks hvR hsh with ⟨hx, hx1, _⟩ | ⟨hy, hy1, _⟩
    · exact hX_S1_W2 v hx (Or.inr ⟨hx1, (I.mem_W2_ν_bounds hvW2).1 hx⟩)
    · exact hY_W2_S2 v hy (Or.inr ⟨hy1, (I.mem_W2_ν_bounds hvW2).2 hy⟩)
  · exact hnds.2.2.2 v (I.farR.mem_ch1_nds_of_far_and_piece hR hS2)

end LetterCrossHostInput

end

end MinorDecomp
