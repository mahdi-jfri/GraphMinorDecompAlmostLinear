module

public import MinorDecomp.Wall.FlatTransAlgoColumnLabels
public import WordRAM.Std.Array
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Aligning the outer cycle `C 0` to `OrthTransData`'s cyclic contact order

In GSW Lemma 7.1, `C 0` may be stored in an arbitrary starting rotation and orientation,
whereas `flatBuildColumnLabels` scans `(D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)` starting
at `cLo ⟨0, hs⟩ 0 = 0` so that each gap between contacts is assigned to its preceding arc.

This file proves:
1. `cycle_verts_rot_or_rev`: any two valid simple cycles in a graph with the same vertex and edge
   sets and length `≥ 3` have vertex lists equal up to cyclic rotation and reversal.
2. `flatAlignRing` (`flatAlignRingMod`): given `ringIn` equal to a rotation of `target` or
   `target.reverse`, three ordered witnesses `v0, v1, v2` of `target`, and a mark array `x0Mark`
   identifying a proper nonempty prefix of `target`, produces `target` in `O(|target| + 1)` time.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## Pure cycle-alignment lemmas -/

private lemma mod_succ_or_pred_step {L : ℕ} (_hL : 3 ≤ L) {a b c : ℕ}
    (ha : a < L) (_hb : b < L) (hc : c < L) (hne : c ≠ a)
    (h1 : b = (a + 1) % L) (h2 : c = (b + 1) % L ∨ b = (c + 1) % L) :
    c = (b + 1) % L := by
  rcases h2 with h | h
  · exact h
  · exfalso
    apply hne
    by_cases ha1 : a + 1 < L
    · rw [Nat.mod_eq_of_lt ha1] at h1
      by_cases hc1 : c + 1 < L
      · rw [Nat.mod_eq_of_lt hc1] at h; wr_omega
      · have : c + 1 = L := by wr_omega
        rw [this, Nat.mod_self] at h; wr_omega
    · have : a + 1 = L := by wr_omega
      rw [this, Nat.mod_self] at h1
      by_cases hc1 : c + 1 < L
      · rw [Nat.mod_eq_of_lt hc1] at h; wr_omega
      · wr_omega

private lemma mod_pred_step {L : ℕ} {a b c : ℕ}
    (hne : c ≠ a)
    (h1 : a = (b + 1) % L) (h2 : c = (b + 1) % L ∨ b = (c + 1) % L) :
    b = (c + 1) % L := by
  rcases h2 with h | h
  · exact absurd (h.trans h1.symm) hne
  · exact h

/-- Two simple cycles of length `≥ 3` in a graph with the same vertex set and edge set have
vertex lists equal up to cyclic rotation and reversal. -/
theorem cycle_verts_rot_or_rev {G : Graph} {C₁ C₂ : Cycle}
    (hC₁ : C₁.IsCycleIn G) (hC₂ : C₂.IsCycleIn G) (hL3 : 3 ≤ C₁.verts.length)
    (hV : ∀ v, v ∈ C₁.verts ↔ v ∈ C₂.verts)
    (hE : ∀ e, e ∈ C₁.edges ↔ e ∈ C₂.edges) :
    ∃ k : ℕ, C₂.verts = C₁.verts.rotate k ∨ C₂.verts = C₁.verts.reverse.rotate k := by
  have hlen : C₂.verts.length = C₁.verts.length := by
    have h1 := List.Perm.length_eq (List.perm_ext_iff_of_nodup hC₂.2.2.1 hC₁.2.2.1 |>.mpr
      fun x => (hV x).symm)
    exact h1
  wr_set L := C₁.verts.length
  have hLpos : 0 < L := by wr_omega
  let f : ℕ → ℕ := fun i => C₁.verts.idxOf (C₂.verts.getD i 0)
  have hf_lt : ∀ i < L, f i < L := fun i hi => by
    have hmem : C₂.verts.getD i 0 ∈ C₁.verts := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), hV]; exact List.getElem_mem _
    exact List.idxOf_lt_length_iff.mpr hmem
  have hf_get : ∀ i (hi : i < L), C₁.verts[f i]'(hf_lt i hi) = C₂.verts[i]'(by wr_omega) := fun i hi => by
    have hmem : C₂.verts.getD i 0 ∈ C₁.verts := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), hV]; exact List.getElem_mem _
    rw [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem), List.getD_eq_getElem _ _ (by wr_omega)]
  have hf_inj : ∀ i j, i < L → j < L → f i = f j → i = j := by
    intro i j hi hj heq
    have h1 := hf_get i hi
    have h2 := hf_get j hj
    have h3 : C₂.verts[i]'(by wr_omega) = C₂.verts[j]'(by wr_omega) := by
      rw [← h1, ← h2]; congr 1
    exact (hC₂.2.2.1.getElem_inj_iff).mp h3
  have hf_step : ∀ i < L, f ((i + 1) % L) = (f i + 1) % L ∨ f i = (f ((i + 1) % L) + 1) % L := by
    intro i hi
    have hi2 : i < C₂.edges.length := by have := hC₂.2.1; wr_omega
    have hj2 := hC₂.edge_joins ⟨i, hi2⟩
    have he_mem : C₂.edges[i]'hi2 ∈ C₁.edges := (hE _).mpr (List.getElem_mem hi2)
    rcases List.mem_iff_getElem.mp he_mem with ⟨j, hj, hjeq⟩
    have hj1 := hC₁.edge_joins ⟨j, hj⟩
    have hlt2 := hC₂.edge_lt ⟨i, hi2⟩
    have hlt1 := hC₁.edge_lt ⟨j, hj⟩
    simp only [Fin.getElem_fin] at hj1 hj2 hlt1 hlt2
    have hedge_eq : G.edge ⟨C₁.edges[j]'hj, hlt1⟩ = G.edge ⟨C₂.edges[i]'hi2, hlt2⟩ := by
      congr 1; exact Fin.ext hjeq
    rw [hedge_eq] at hj1
    have hnext_lt : (i + 1) % L < L := Nat.mod_lt _ hLpos
    have hfi := hf_get i hi
    have hfi1 := hf_get ((i + 1) % L) hnext_lt
    have hj_lt : j < L := by have := hC₁.2.1; wr_omega
    have hj1_lt : (j + 1) % L < L := Nat.mod_lt _ hLpos
    have hC2_v1 : C₂.verts[i]'(by wr_omega) = C₁.verts[f i]'(hf_lt i hi) := hfi.symm
    have hC2_v2 : C₂.verts[(i + 1) % C₂.verts.length]'(Nat.mod_lt _ hC₂.1) =
        C₁.verts[f ((i + 1) % L)]'(hf_lt _ hnext_lt) := by
      rw [hfi1]; congr 1; rw [hlen]
    rw [hC2_v1, hC2_v2] at hj2
    have hsame : (C₁.verts[f i]'(hf_lt i hi) = C₁.verts[j]'hj_lt ∧
        C₁.verts[f ((i + 1) % L)]'(hf_lt _ hnext_lt) = C₁.verts[(j + 1) % L]'hj1_lt) ∨
        (C₁.verts[f i]'(hf_lt i hi) = C₁.verts[(j + 1) % L]'hj1_lt ∧
        C₁.verts[f ((i + 1) % L)]'(hf_lt _ hnext_lt) = C₁.verts[j]'hj_lt) := by
      rcases hj1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hj2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact Or.inl ⟨ha2.symm.trans ha1, hb2.symm.trans hb1⟩
      · exact Or.inr ⟨hb2.symm.trans hb1, ha2.symm.trans ha1⟩
      · exact Or.inr ⟨ha2.symm.trans ha1, hb2.symm.trans hb1⟩
      · exact Or.inl ⟨hb2.symm.trans hb1, ha2.symm.trans ha1⟩
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have e1 : f i = j := (hC₁.2.2.1.getElem_inj_iff).mp h1
      have e2 : f ((i + 1) % L) = (j + 1) % L := (hC₁.2.2.1.getElem_inj_iff).mp h2
      rw [e1, e2]
    · right
      have e1 : f i = (j + 1) % L := (hC₁.2.2.1.getElem_inj_iff).mp h1
      have e2 : f ((i + 1) % L) = j := (hC₁.2.2.1.getElem_inj_iff).mp h2
      rw [e1, e2]
  have hstep0 := hf_step 0 hLpos
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega : 1 < L)] at hstep0
  rcases hstep0 with hfwd | hbwd
  · refine ⟨f 0, Or.inl ?_⟩
    have hall : ∀ i < L, f i = (f 0 + i) % L := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i with
        | 0 => rw [Nat.add_zero, Nat.mod_eq_of_lt (hf_lt 0 hLpos)]
        | 1 => exact hfwd
        | k + 2 =>
          have hk0 := ih k (by wr_omega) (by wr_omega)
          have hk1 := ih (k + 1) (by wr_omega) (by wr_omega)
          have hst := hf_step (k + 1) (by wr_omega)
          rw [Nat.mod_eq_of_lt hi] at hst
          have hne : f (k + 2) ≠ f k := fun h => by
            have := hf_inj (k + 2) k hi (by wr_omega) h; wr_omega
          have h1 : f (k + 1) = (f k + 1) % L := by
            rw [hk0, hk1, Nat.mod_add_mod, Nat.add_assoc]
          have h2 := mod_succ_or_pred_step hL3 (hf_lt k (by wr_omega)) (hf_lt (k + 1) (by wr_omega))
            (hf_lt (k + 2) hi) hne h1 hst
          rw [h2, hk1, Nat.mod_add_mod, Nat.add_assoc]
    refine List.ext_getElem (by rw [List.length_rotate]; exact hlen) fun i hi1 hi2 => ?_
    rw [List.getElem_rotate, ← hf_get i (by wr_omega)]
    congr 1
    have h1 := hall i (by wr_omega)
    rw [h1]; congr 1; wr_omega
  · refine ⟨L - 1 - f 0, Or.inr ?_⟩
    have hall : ∀ i < L, (f i + i) % L = f 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i with
        | 0 => rw [Nat.add_zero, Nat.mod_eq_of_lt (hf_lt 0 hLpos)]
        | 1 => exact hbwd.symm
        | k + 2 =>
          have hk0 := ih k (by wr_omega) (by wr_omega)
          have hk1 := ih (k + 1) (by wr_omega) (by wr_omega)
          have hst := hf_step (k + 1) (by wr_omega)
          rw [Nat.mod_eq_of_lt hi] at hst
          have hne : f (k + 2) ≠ f k := fun h => by
            have := hf_inj (k + 2) k hi (by wr_omega) h; wr_omega
          have h1 : f k = (f (k + 1) + 1) % L := by
            have hlt1 := hf_lt k (by wr_omega)
            have hlt2 := hf_lt (k + 1) (by wr_omega)
            have hadd : (f k + k) % L = ((f (k + 1) + 1) + k) % L := by
              rw [hk0, ← hk1]; congr 1; wr_omega
            have hm1 := Nat.mod_lt (f (k + 1) + 1) hLpos
            have : (f k + k) % L = ((f (k + 1) + 1) % L + k) % L := by
              rw [hadd, Nat.mod_add_mod]
            have hmod_inj : ∀ a b : ℕ, a < L → b < L → (a + k) % L = (b + k) % L → a = b := by
              intro a b ha' hb' heq
              have hkm := Nat.mod_lt k hLpos
              have h1' : (a + k % L) % L = (b + k % L) % L := by
                rw [Nat.add_mod_mod, Nat.add_mod_mod]; exact heq
              have hA : (a + k % L) % L = if a + k % L < L then a + k % L else a + k % L - L := by
                split_ifs with h <;> [exact Nat.mod_eq_of_lt h;
                  (rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)])]
              have hB : (b + k % L) % L = if b + k % L < L then b + k % L else b + k % L - L := by
                split_ifs with h <;> [exact Nat.mod_eq_of_lt h;
                  (rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)])]
              rw [hA, hB] at h1'; split_ifs at h1' <;> wr_omega
            exact hmod_inj _ _ hlt1 hm1 this
          have h2 := mod_pred_step hne h1 hst
          rw [show f (k + 2) + (k + 2) = (f (k + 2) + 1) + (k + 1) by wr_omega,
            ← Nat.mod_add_mod, ← h2, hk1]
    refine List.ext_getElem (by rw [List.length_rotate, List.length_reverse]; exact hlen) fun i hi1 hi2 => ?_
    rw [List.getElem_rotate, List.getElem_reverse, ← hf_get i (by wr_omega)]
    congr 1
    have hfi := hf_lt i (by wr_omega)
    have hf0 := hf_lt 0 hLpos
    have hsum := hall i (by wr_omega)
    have hrev_len : C₁.verts.reverse.length = L := List.length_reverse
    rw [hrev_len]
    have hidx_eq : L - 1 - (i + (L - 1 - f 0)) % L = f i := by
      have hm := Nat.mod_lt (i + (L - 1 - f 0)) hLpos
      have hadd : (L - 1 - (i + (L - 1 - f 0)) % L + i) % L = f 0 := by
        by_cases hlt : i + (L - 1 - f 0) < L
        · rw [Nat.mod_eq_of_lt hlt]
          have : L - 1 - (i + (L - 1 - f 0)) + i = f 0 := by wr_omega
          rw [this, Nat.mod_eq_of_lt hf0]
        · have hinner : (i + (L - 1 - f 0)) % L = i + (L - 1 - f 0) - L := by
            rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
          rw [hinner]
          have : L - 1 - (i + (L - 1 - f 0) - L) + i = L + f 0 := by wr_omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hf0]
      have hmod_inj : ∀ a b : ℕ, a < L → b < L → (a + i) % L = (b + i) % L → a = b := by
        intro a b ha' hb' heq
        have hA : (a + i) % L = if a + i < L then a + i else a + i - L := by
          split_ifs with h <;> [exact Nat.mod_eq_of_lt h;
            (rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)])]
        have hB : (b + i) % L = if b + i < L then b + i else b + i - L := by
          split_ifs with h <;> [exact Nat.mod_eq_of_lt h;
            (rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)])]
        rw [hA, hB] at heq; split_ifs at heq <;> wr_omega
      exact hmod_inj _ _ (by wr_omega) hfi (hadd.trans hsum.symm)
    exact hidx_eq.symm

/-! ## Pure model of cyclic-order test and start-of-prefix scan -/

/-- Test whether `(p0, p1, p2)` appear in cyclic order along `0 .. L - 1`. -/
def flatCyclicOrd3 (p0 p1 p2 : ℕ) : ℕ :=
  if p0 < p2 then
    if p0 < p1 ∧ p1 < p2 then 1 else 0
  else
    if p0 < p1 ∨ p1 < p2 then 1 else 0

/-- If `xs` is a cyclic rotation of a nodup list `target` and `idxOf v0 < idxOf v1 < idxOf v2` in
`target`, then `flatCyclicOrd3 (xs.idxOf v0) (xs.idxOf v1) (xs.idxOf v2) = 1`. -/
theorem flatCyclicOrd3_rotate {target : List ℕ} (hnd : target.Nodup) {k : ℕ}
    {v0 v1 v2 : ℕ} (hv0 : v0 ∈ target) (hv1 : v1 ∈ target) (hv2 : v2 ∈ target)
    (h01 : target.idxOf v0 < target.idxOf v1) (h12 : target.idxOf v1 < target.idxOf v2) :
    flatCyclicOrd3 ((target.rotate k).idxOf v0) ((target.rotate k).idxOf v1)
      ((target.rotate k).idxOf v2) = 1 := by
  wr_set L := target.length
  have hLpos : 0 < L := List.length_pos_of_ne_nil (List.ne_nil_of_mem hv0)
  have hidx_rot : ∀ v ∈ target, (target.rotate k).idxOf v = (target.idxOf v + L - k % L) % L := by
    intro v hv
    have hlt := List.idxOf_lt_length_iff.mpr hv
    have hm := Nat.mod_lt k hLpos
    let p := (target.idxOf v + L - k % L) % L
    have hp : p < (target.rotate k).length := by rw [List.length_rotate]; exact Nat.mod_lt _ hLpos
    have hget : (target.rotate k)[p]'hp = v := by
      rw [List.getElem_rotate]
      have heq : (p + k) % L = target.idxOf v := by
        dsimp only [p]
        have hd := Nat.div_add_mod k L
        rw [Nat.mod_add_mod,
          show target.idxOf v + L - k % L + k = target.idxOf v + L * (k / L + 1) by
            rw [Nat.mul_add, Nat.mul_one]; wr_omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      simp only [show (p + k) % target.length = target.idxOf v from heq, List.getElem_idxOf]
    have hnd_rot : (target.rotate k).Nodup := List.nodup_rotate.mpr hnd
    have := (hnd_rot.getElem_inj_iff).mp ((List.getElem_idxOf
      (List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hv))).trans hget.symm)
    exact this
  rw [hidx_rot v0 hv0, hidx_rot v1 hv1, hidx_rot v2 hv2]
  have hi0 := List.idxOf_lt_length_iff.mpr hv0
  have hi1 := List.idxOf_lt_length_iff.mpr hv1
  have hi2 := List.idxOf_lt_length_iff.mpr hv2
  have hm := Nat.mod_lt k hLpos
  unfold flatCyclicOrd3
  by_cases c0 : k % L ≤ target.idxOf v0 <;>
  by_cases c1 : k % L ≤ target.idxOf v1 <;>
  by_cases c2 : k % L ≤ target.idxOf v2
  · have e0 : (target.idxOf v0 + L - k % L) % L = target.idxOf v0 - k % L := by
      rw [show target.idxOf v0 + L - k % L = (target.idxOf v0 - k % L) + L by wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    have e1 : (target.idxOf v1 + L - k % L) % L = target.idxOf v1 - k % L := by
      rw [show target.idxOf v1 + L - k % L = (target.idxOf v1 - k % L) + L by wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    have e2 : (target.idxOf v2 + L - k % L) % L = target.idxOf v2 - k % L := by
      rw [show target.idxOf v2 + L - k % L = (target.idxOf v2 - k % L) + L by wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    rw [e0, e1, e2]; split_ifs <;> wr_omega
  · wr_omega
  · wr_omega
  · wr_omega
  · have e0 : (target.idxOf v0 + L - k % L) % L = target.idxOf v0 + L - k % L :=
      Nat.mod_eq_of_lt (by wr_omega)
    have e1 : (target.idxOf v1 + L - k % L) % L = target.idxOf v1 - k % L := by
      rw [show target.idxOf v1 + L - k % L = (target.idxOf v1 - k % L) + L by wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    have e2 : (target.idxOf v2 + L - k % L) % L = target.idxOf v2 - k % L := by
      rw [show target.idxOf v2 + L - k % L = (target.idxOf v2 - k % L) + L by wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    rw [e0, e1, e2]; split_ifs <;> wr_omega
  · wr_omega
  · have e0 : (target.idxOf v0 + L - k % L) % L = target.idxOf v0 + L - k % L :=
      Nat.mod_eq_of_lt (by wr_omega)
    have e1 : (target.idxOf v1 + L - k % L) % L = target.idxOf v1 + L - k % L :=
      Nat.mod_eq_of_lt (by wr_omega)
    have e2 : (target.idxOf v2 + L - k % L) % L = target.idxOf v2 - k % L := by
      rw [show target.idxOf v2 + L - k % L = (target.idxOf v2 - k % L) + L by wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    rw [e0, e1, e2]; split_ifs <;> wr_omega
  · have e0 : (target.idxOf v0 + L - k % L) % L = target.idxOf v0 + L - k % L :=
      Nat.mod_eq_of_lt (by wr_omega)
    have e1 : (target.idxOf v1 + L - k % L) % L = target.idxOf v1 + L - k % L :=
      Nat.mod_eq_of_lt (by wr_omega)
    have e2 : (target.idxOf v2 + L - k % L) % L = target.idxOf v2 + L - k % L :=
      Nat.mod_eq_of_lt (by wr_omega)
    rw [e0, e1, e2]; split_ifs <;> wr_omega

/-- On a rotation of `target.reverse`, the triple `(v0, v1, v2)` is in reverse cyclic order, so
`flatCyclicOrd3` returns `0`. -/
theorem flatCyclicOrd3_reverse_rotate {target : List ℕ} (hnd : target.Nodup) {k : ℕ}
    {v0 v1 v2 : ℕ} (hv0 : v0 ∈ target) (hv1 : v1 ∈ target) (hv2 : v2 ∈ target)
    (h01 : target.idxOf v0 < target.idxOf v1) (h12 : target.idxOf v1 < target.idxOf v2) :
    flatCyclicOrd3 ((target.reverse.rotate k).idxOf v0) ((target.reverse.rotate k).idxOf v1)
      ((target.reverse.rotate k).idxOf v2) = 0 := by
  have hrev_idx : ∀ v ∈ target, target.reverse.idxOf v = target.length - 1 - target.idxOf v := by
    intro v hv
    have hlt := List.idxOf_lt_length_iff.mpr hv
    have hnd_r : target.reverse.Nodup := List.nodup_reverse.mpr hnd
    have hget : target.reverse[target.length - 1 - target.idxOf v]'(by simp; wr_omega) = v := by
      rw [List.getElem_reverse]
      have : target.length - 1 - (target.length - 1 - target.idxOf v) = target.idxOf v := by wr_omega
      simp only [this, List.getElem_idxOf hlt]
    exact (hnd_r.getElem_inj_iff).mp ((List.getElem_idxOf
      (List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hv))).trans hget.symm)
  have h21 : target.reverse.idxOf v2 < target.reverse.idxOf v1 := by
    rw [hrev_idx v2 hv2, hrev_idx v1 hv1]
    have := List.idxOf_lt_length_iff.mpr hv2; wr_omega
  have h10 : target.reverse.idxOf v1 < target.reverse.idxOf v0 := by
    rw [hrev_idx v1 hv1, hrev_idx v0 hv0]
    have := List.idxOf_lt_length_iff.mpr hv1; wr_omega
  have h1 := flatCyclicOrd3_rotate (List.nodup_reverse.mpr hnd) (k := k)
    (List.mem_reverse.mpr hv2) (List.mem_reverse.mpr hv1) (List.mem_reverse.mpr hv0) h21 h10
  have hnd_rr : (target.reverse.rotate k).Nodup :=
    List.nodup_rotate.mpr (List.nodup_reverse.mpr hnd)
  have hidx_inj : ∀ a b, a ∈ target → b ∈ target →
      (target.reverse.rotate k).idxOf a = (target.reverse.rotate k).idxOf b → a = b := by
    intro a b ha hb h
    have ha' : a ∈ target.reverse.rotate k := List.mem_rotate.mpr (List.mem_reverse.mpr ha)
    have hb' : b ∈ target.reverse.rotate k := List.mem_rotate.mpr (List.mem_reverse.mpr hb)
    have h0' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha')
    have h1' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb')
    rw [← h0', ← h1']; congr 1
  have hne01 : (target.reverse.rotate k).idxOf v0 ≠ (target.reverse.rotate k).idxOf v1 := fun h => by
    have := hidx_inj v0 v1 hv0 hv1 h; rw [this] at h01; wr_omega
  have hne12 : (target.reverse.rotate k).idxOf v1 ≠ (target.reverse.rotate k).idxOf v2 := fun h => by
    have := hidx_inj v1 v2 hv1 hv2 h; rw [this] at h12; wr_omega
  have hne02 : (target.reverse.rotate k).idxOf v0 ≠ (target.reverse.rotate k).idxOf v2 := fun h => by
    have := hidx_inj v0 v2 hv0 hv2 h; rw [this] at h01; wr_omega
  unfold flatCyclicOrd3 at h1 ⊢
  split_ifs at h1 ⊢ <;> wr_omega

/-- Reversing a rotation of `target.reverse` yields a rotation of `target`. -/
theorem reverse_rotate_reverse {target : List ℕ} (k : ℕ) :
    ∃ k' : ℕ, (target.reverse.rotate k).reverse = target.rotate k' := by
  by_cases hL : target.length = 0
  · cases target with | nil => exact ⟨0, rfl⟩ | cons _ _ => simp at hL
  · wr_set L := target.length
    have hLpos : 0 < L := by wr_omega
    refine ⟨(L - k % L) % L, List.ext_getElem (by simp) fun i hi1 hi2 => ?_⟩
    rw [List.getElem_reverse, List.getElem_rotate, List.getElem_reverse, List.getElem_rotate]
    simp only [List.length_rotate, List.length_reverse]
    congr 1
    have hi : i < L := by simpa [L] using hi1
    have hm := Nat.mod_lt k hLpos
    have h1 : (L - 1 - i + k) % L = (L - 1 - i + k % L) % L := (Nat.add_mod_mod _ _ _).symm
    have h2 : (i + (L - k % L) % L) % L = (i + (L - k % L)) % L := Nat.add_mod_mod _ _ _
    change L - 1 - (L - 1 - i + k) % L = (i + (L - k % L) % L) % L
    rw [h1, h2]
    have hrhs : (i + (L - k % L)) % L = if i + (L - k % L) < L then i + (L - k % L) else i + (L - k % L) - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
    have hlhs : (L - 1 - i + k % L) % L = if L - 1 - i + k % L < L then L - 1 - i + k % L else L - 1 - i + k % L - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
    rw [hrhs, hlhs]
    split_ifs <;> wr_omega

/-- Pure scan finding the position of `v` in `xs` (matching `xs.idxOf v` when `xs.Nodup` and
`v ∈ xs`). -/
def flatFindPosPrefix (xs : List ℕ) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if xs.getD i 0 = v then i else flatFindPosPrefix xs v i

theorem flatFindPosPrefix_eq_idxOf {xs : List ℕ} (hnd : xs.Nodup) {v : ℕ} (hv : v ∈ xs) :
    flatFindPosPrefix xs v xs.length = xs.idxOf v := by
  have haux : ∀ k ≤ xs.length,
      (xs.idxOf v < k → flatFindPosPrefix xs v k = xs.idxOf v) := by
    intro k
    induction k with
    | zero => intro _ h; wr_omega
    | succ k ih =>
      intro hk hlt
      simp only [flatFindPosPrefix]
      by_cases heq : xs.getD k 0 = v
      · rw [ite_eq_left heq]
        have hklt : k < xs.length := by wr_omega
        rw [List.getD_eq_getElem _ _ hklt] at heq
        exact ((hnd.getElem_inj_iff).mp (heq.trans
          (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)).symm))
      · rw [ite_eq_right heq]
        have hne : xs.idxOf v ≠ k := by
          intro h; apply heq
          rw [← h, List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hv), List.getElem_idxOf]
        exact ih (by wr_omega) (by wr_omega)
  exact haux xs.length le_rfl (List.idxOf_lt_length_iff.mpr hv)

/-- Pure scan finding the unique index `i < L` where `x0Mark[xs[i]] ≠ 0` and
`x0Mark[xs[(i + L - 1) % L]] = 0`. -/
def flatFindPrefixStart (xs x0Mark : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let prev := if i = 0 then xs.length - 1 else i - 1
    if x0Mark.getD (xs.getD i 0) 0 ≠ 0 ∧ x0Mark.getD (xs.getD prev 0) 0 = 0 then i
    else flatFindPrefixStart xs x0Mark i

/-- If `xs = target.rotate k` and `x0Mark` marks a proper nonempty prefix `0 .. hi` (`hi + 1 < L`)
of `target`, then rotating `xs` by `flatFindPrefixStart xs x0Mark xs.length` recovers `target`. -/
theorem rotate_flatFindPrefixStart_eq {target x0Mark : List ℕ} {k hi : ℕ}
    (hhi : hi + 1 < target.length)
    (hmark : ∀ t (ht : t < target.length),
      x0Mark.getD (target[t]'ht) 0 ≠ 0 ↔ t ≤ hi) :
    let xs := target.rotate k
    let rot := flatFindPrefixStart xs x0Mark xs.length
    rot < xs.length ∧ xs.rotate rot = target := by
  intro xs rot
  wr_set L := target.length
  have hLpos : 0 < L := by wr_omega
  have hxsLen : xs.length = L := List.length_rotate _ _
  have hm := Nat.mod_lt k hLpos
  let r0 : ℕ := (L - k % L) % L
  have hr0_lt : r0 < L := Nat.mod_lt _ hLpos
  have hxs_get : ∀ i (hi' : i < L),
      xs.getD i 0 = target[(i + k) % L]'(Nat.mod_lt _ hLpos) := fun i hi' => by
    rw [List.getD_eq_getElem _ _ (hxsLen.symm ▸ hi'), List.getElem_rotate]
  have hxs_mark : ∀ i (hi' : i < L),
      x0Mark.getD (xs.getD i 0) 0 ≠ 0 ↔ (i + k) % L ≤ hi := fun i hi' => by
    rw [hxs_get i hi', hmark _ (Nat.mod_lt _ hLpos)]
  have hcond_iff : ∀ i < L,
      let prev := if i = 0 then L - 1 else i - 1
      (x0Mark.getD (xs.getD i 0) 0 ≠ 0 ∧ x0Mark.getD (xs.getD prev 0) 0 = 0) ↔ i = r0 := by
    intro i hi' prev
    have hprev_lt : prev < L := by dsimp only [prev]; split_ifs <;> wr_omega
    have hprev_zero : x0Mark.getD (xs.getD prev 0) 0 = 0 ↔ ¬ (prev + k) % L ≤ hi := by
      rw [← not_ne_iff, hxs_mark prev hprev_lt]
    rw [hxs_mark i hi', hprev_zero]
    have hprev_mod : (prev + k) % L = ((i + k) % L + L - 1) % L := by
      dsimp only [prev]
      split_ifs with h0
      · subst h0
        rw [Nat.zero_add, Nat.add_mod (L - 1) k, Nat.mod_eq_of_lt (by wr_omega : L - 1 < L)]
        congr 1; wr_omega
      · have h2 : ((i - 1 + k) % L + 1) % L = (i + k) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; wr_omega
        have hm1 := Nat.mod_lt (i - 1 + k) hLpos
        by_cases hlast : (i - 1 + k) % L + 1 < L
        · have heq : (i + k) % L = (i - 1 + k) % L + 1 := by
            rw [← h2, Nat.mod_eq_of_lt hlast]
          rw [heq, show (i - 1 + k) % L + 1 + L - 1 = (i - 1 + k) % L + L by wr_omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hm1]
        · have heq1 : (i - 1 + k) % L = L - 1 := by wr_omega
          have heq2 : (i + k) % L = 0 := by
            rw [← h2, show (i - 1 + k) % L + 1 = L by wr_omega, Nat.mod_self]
          rw [heq1, heq2, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega)]
    have hr0_iff : (i + k) % L = 0 ↔ i = r0 := by
      dsimp only [r0]
      constructor
      · intro hz
        by_cases hk0 : k % L = 0
        · rw [hk0, Nat.sub_zero, Nat.mod_self]
          rw [Nat.add_mod, hk0, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi'] at hz
          exact hz
        · rw [Nat.mod_eq_of_lt (by wr_omega)]
          rw [Nat.add_mod, Nat.mod_eq_of_lt hi'] at hz
          by_cases hsum : i + k % L < L
          · rw [Nat.mod_eq_of_lt hsum] at hz; wr_omega
          · rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)] at hz; wr_omega
      · intro heq; subst heq
        have hk := Nat.div_add_mod k L
        rw [Nat.mod_add_mod,
          show L - k % L + k = L * (k / L + 1) by rw [Nat.mul_add, Nat.mul_one]; wr_omega,
          Nat.mul_mod_right]
    rw [hprev_mod]
    constructor
    · rintro ⟨h1, h2⟩
      apply hr0_iff.mp
      by_contra hnz
      have hpos : 0 < (i + k) % L := Nat.pos_of_ne_zero hnz
      have : ((i + k) % L + L - 1) % L = (i + k) % L - 1 := by
        rw [show (i + k) % L + L - 1 = ((i + k) % L - 1) + L by wr_omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      rw [this] at h2; wr_omega
    · intro heq
      have hz := hr0_iff.mpr heq
      rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega)]
      exact ⟨Nat.zero_le _, by wr_omega⟩
  have hrot_eq : rot = r0 := by
    have haux : ∀ m ≤ L, r0 < m → flatFindPrefixStart xs x0Mark m = r0 := by
      intro m
      induction m with
      | zero => intro _ h; wr_omega
      | succ m ih =>
        intro hm hlt
        simp only [flatFindPrefixStart, hxsLen]
        have hc := hcond_iff m (by wr_omega)
        by_cases hmr : m = r0
        · rw [ite_eq_left (hc.mpr hmr)]; exact hmr
        · rw [ite_eq_right (fun h => hmr (hc.mp h))]
          exact ih (by wr_omega) (by wr_omega)
    dsimp only [rot]; rw [hxsLen]; exact haux L le_rfl hr0_lt
  refine ⟨by rw [hrot_eq, hxsLen]; exact hr0_lt, ?_⟩
  rw [hrot_eq]
  dsimp only [xs, r0]
  rw [List.rotate_rotate]
  have h0 : (k + (L - k % L) % L) % L = 0 := by
    have hk := Nat.div_add_mod k L
    rw [Nat.add_mod_mod,
      show k + (L - k % L) = L * (k / L + 1) by rw [Nat.mul_add, Nat.mul_one]; wr_omega,
      Nat.mul_mod_right]
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  rw [List.getElem_rotate]
  congr 1
  rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi2]

/-! ## Word-RAM procedures for cycle alignment -/

/-- Scan `xs[0 .. L - 1]` to find the position of `v`. -/
wram_def flatFindPos (a, L, v) {
  pos := 0
  for i in 0 .. L {
    if mem[a + i] == v {
      pos := i
    }
  }
  return pos
}

def flatFindPosSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, v) args => ⨆ a : ℕ,
    ⌜args = [a, xs.length, v] ∧ 1 < 2 ^ w⌝ * Assn.list a xs
  post := fun (xs, v) args ret => ⨆ a : ℕ,
    ⌜args = [a, xs.length, v] ∧ ret = flatFindPosPrefix xs v xs.length⌝ * Assn.list a xs

theorem flatFindPos_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatFindPos) :
    Meets w p f ((flatFindPosSpec w).withCost fun x _ => 40 * x.1.length + 25) := by
  sep_enter ⟨xs, v⟩ with hw
  sep_run
  sep_for fun i => ⟨[a, xs.length, v, flatFindPosPrefix xs v i, i], i ≤ xs.length,
    25 * (xs.length - i) + 5, [Assn.list a xs]⟩
  · have hget : xs[i]'hhi = xs.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step
    · sep_step
      simp only [flatFindPosPrefix]
      rw [← hget, ite_eq_left hcond]
    · have hs : flatFindPosPrefix xs v i = flatFindPosPrefix xs v (i + 1) := by
        simp only [flatFindPosPrefix]
        rw [← hget, ite_eq_right hcond]
      rw [hs]; sep_run
  · sep_run

/-- Scan `xs[0 .. L - 1]` to find the start of the `x0Mark` prefix. -/
wram_def flatScanPrefixStart (a, L, mx) {
  rot := 0
  prev := 0
  u := 0
  pv := 0
  for i in 0 .. L {
    u := mem[a + i]
    if mem[mx + u] {
      if i == 0 { prev := L - 1 } else { prev := i - 1 }
      pv := mem[a + prev]
      if mem[mx + pv] == 0 {
        rot := i
      }
    }
    prev := 0
    u := 0
    pv := 0
  }
  return rot
}

def flatScanPrefixStartSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, x0Mark) args => ⨆ (a : ℕ) (mx : ℕ),
    ⌜args = [a, xs.length, mx] ∧ 1 < 2 ^ w ∧ (∀ u ∈ xs, u < x0Mark.length)⌝ *
      Assn.list a xs * Assn.list mx x0Mark
  post := fun (xs, x0Mark) args ret => ⨆ (a : ℕ) (mx : ℕ),
    ⌜args = [a, xs.length, mx] ∧ ret = flatFindPrefixStart xs x0Mark xs.length⌝ *
      Assn.list a xs * Assn.list mx x0Mark

theorem flatScanPrefixStart_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatScanPrefixStart) :
    Meets w p f ((flatScanPrefixStartSpec w).withCost fun x _ => 90 * x.1.length + 40) := by
  sep_enter ⟨xs, x0Mark⟩ with hw hbound
  sep_run
  sep_for fun i => ⟨[a, xs.length, mx, flatFindPrefixStart xs x0Mark i, 0, 0, 0, i], i ≤ xs.length,
    75 * (xs.length - i) + 10, [Assn.list a xs, Assn.list mx x0Mark]⟩
  · have hu_lt : xs[i]'hhi < x0Mark.length := hbound _ (List.getElem_mem hhi)
    have hget_i : xs[i]'hhi = xs.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hget_m1 : x0Mark[xs[i]'hhi]'hu_lt = x0Mark.getD (xs.getD i 0) 0 := by
      rw [← hget_i]; exact (List.getD_eq_getElem _ _ _).symm
    sep_step -- u := mem[a + i]
    sep_step -- if mem[mx + u]
    · sep_step -- seq_assoc
      sep_step -- if i == 0
      · sep_step -- prev := L - 1
        subst hprev
        have hprev_eq : xs[xs.length - 1]'(by wr_omega) = xs.getD (if i = 0 then xs.length - 1 else i - 1) 0 := by
          simp only [hcond_1, ↓reduceIte]; exact (List.getD_eq_getElem _ _ _).symm
        have hpv_lt' : xs[xs.length - 1]'(by wr_omega) < x0Mark.length := hbound _ (List.getElem_mem _)
        have hget_m2 : x0Mark[xs[xs.length - 1]'(by wr_omega)]'hpv_lt' =
            x0Mark.getD (xs.getD (if i = 0 then xs.length - 1 else i - 1) 0) 0 := by
          rw [← hprev_eq]; exact (List.getD_eq_getElem _ _ _).symm
        sep_run
        · subst hpv
          simp only [flatFindPrefixStart]
          rw [← hget_m1, ← hget_m2, ite_eq_left ⟨hcond, hcond_2⟩]
        · subst hpv
          simp only [flatFindPrefixStart]
          rw [← hget_m1, ← hget_m2, ite_eq_right (fun h => hcond_2 h.2)]
      · sep_step -- prev := i - 1
        have hprev_eq : xs[i - 1]'(by wr_omega) = xs.getD (if i = 0 then xs.length - 1 else i - 1) 0 := by
          simp only [hcond_1, ↓reduceIte]; exact (List.getD_eq_getElem _ _ _).symm
        have hpv_lt' : xs[i - 1]'(by wr_omega) < x0Mark.length := hbound _ (List.getElem_mem _)
        have hget_m2 : x0Mark[xs[i - 1]'(by wr_omega)]'hpv_lt' =
            x0Mark.getD (xs.getD (if i = 0 then xs.length - 1 else i - 1) 0) 0 := by
          rw [← hprev_eq]; exact (List.getD_eq_getElem _ _ _).symm
        sep_run
        · subst hpv
          simp only [flatFindPrefixStart]
          rw [← hget_m1, ← hget_m2, ite_eq_left ⟨hcond, hcond_2⟩]
        · subst hpv
          simp only [flatFindPrefixStart]
          rw [← hget_m1, ← hget_m2, ite_eq_right (fun h => hcond_2 h.2)]
    · sep_run
      simp only [flatFindPrefixStart]
      rw [← hget_m1, ite_eq_right (fun h => h.1 hcond)]
  · sep_run

/-- Test whether `(p0, p1, p2)` appear in cyclic order (`flatCyclicOrd3`). -/
wram_def flatIsCyclicOrd3 (p0, p1, p2) {
  if p0 < p2 {
    if p0 < p1 {
      if p1 < p2 { return 1 }
    }
    return 0
  } else {
    if p0 < p1 { return 1 }
    if p1 < p2 { return 1 }
    return 0
  }
}

def flatIsCyclicOrd3Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (p0, p1, p2) args => ⌜args = [p0, p1, p2] ∧ 1 < 2 ^ w⌝
  post := fun (p0, p1, p2) args ret =>
    ⌜args = [p0, p1, p2] ∧ ret = flatCyclicOrd3 p0 p1 p2⌝

theorem flatIsCyclicOrd3_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatIsCyclicOrd3) :
    Meets w p f ((flatIsCyclicOrd3Spec w).withCost fun _ _ => 40) := by
  sep_enter ⟨p0, p1, p2⟩ with hw
  sep_run
  all_goals (unfold flatCyclicOrd3; split_ifs <;> wr_omega)

private lemma copySlice_rotate_eq {xs oldDst : List ℕ} {rot : ℕ}
    (hrot : rot < xs.length) (hdst : oldDst.length = xs.length) :
    let dst1 := oldDst.take 0 ++ ((xs.drop rot).take (xs.length - rot) ++ oldDst.drop (0 + (xs.length - rot)))
    dst1.take (xs.length - rot) ++ ((xs.drop 0).take rot ++ dst1.drop (xs.length - rot + rot)) =
      xs.rotate rot := by
  dsimp only
  have h1 : (xs.drop rot).take (xs.length - rot) = xs.drop rot :=
    List.take_of_length_le (by simp)
  have hlen1 : (xs.drop rot).length = xs.length - rot := by simp
  have hd1 : oldDst.take 0 ++ ((xs.drop rot).take (xs.length - rot) ++ oldDst.drop (0 + (xs.length - rot))) =
      xs.drop rot ++ oldDst.drop (xs.length - rot) := by
    simp [h1]
  rw [hd1]
  have hd1_len : (xs.drop rot ++ oldDst.drop (xs.length - rot)).length = xs.length := by
    simp only [List.length_append, List.length_drop, hdst]; wr_omega
  have ht : (xs.drop rot ++ oldDst.drop (xs.length - rot)).take (xs.length - rot) = xs.drop rot := by
    rw [List.take_append_of_le_length (le_of_eq hlen1.symm), List.take_of_length_le (le_of_eq hlen1)]
  have hd : (xs.drop rot ++ oldDst.drop (xs.length - rot)).drop (xs.length - rot + rot) = [] :=
    List.drop_of_length_le (by rw [hd1_len]; wr_omega)
  rw [ht, hd, List.drop_zero, List.append_nil, List.rotate_eq_drop_append_take (by wr_omega)]

/-- Align `ringIn` (a rotation of `target` or `target.reverse`) into `dst = target` using three
ordered witnesses `v0, v1, v2` and a prefix mark array `x0Mark`. -/
wram_def flatAlignRing (copyP findP ordP revP scanP copySliceP : ℕ)
    (rIn, L, v0, v1, v2, mx, tmp, dst) {
  unused := copyP(rIn, tmp, L)
  p0 := findP(tmp, L, v0)
  p1 := findP(tmp, L, v1)
  p2 := findP(tmp, L, v2)
  ok := ordP(p0, p1, p2)
  if ok == 0 {
    unused := revP(tmp, L)
  }
  rot := scanP(tmp, L, mx)
  len1 := L - rot
  unused := copySliceP(tmp, rot, dst, 0, len1)
  unused := copySliceP(tmp, 0, dst, len1, rot)
  return 0
}

def flatAlignRingSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (ringIn, target, v0, v1, v2, x0Mark, oldTmp, oldDst) args =>
    ⨆ (rIn : ℕ) (mx : ℕ) (tmp : ℕ) (dst : ℕ),
    ⌜args = [rIn, ringIn.length, v0, v1, v2, mx, tmp, dst] ∧ 1 < 2 ^ w ∧
      target.Nodup ∧ 3 ≤ target.length ∧
      (∃ k, ringIn = target.rotate k ∨ ringIn = target.reverse.rotate k) ∧
      v0 ∈ target ∧ v1 ∈ target ∧ v2 ∈ target ∧
      target.idxOf v0 < target.idxOf v1 ∧ target.idxOf v1 < target.idxOf v2 ∧
      (∀ u ∈ target, u < x0Mark.length) ∧
      (∃ hi, hi + 1 < target.length ∧
        ∀ t (ht : t < target.length), x0Mark.getD (target[t]'ht) 0 ≠ 0 ↔ t ≤ hi) ∧
      oldTmp.length = ringIn.length ∧ oldDst.length = ringIn.length⌝ *
      Assn.list rIn ringIn * Assn.list mx x0Mark * Assn.list tmp oldTmp * Assn.list dst oldDst
  post := fun (ringIn, target, v0, v1, v2, x0Mark, _oldTmp, _oldDst) args ret =>
    ⨆ (rIn : ℕ) (mx : ℕ) (tmp : ℕ) (dst : ℕ),
    ⌜args = [rIn, ringIn.length, v0, v1, v2, mx, tmp, dst] ∧ ret = 0⌝ *
      Assn.list rIn ringIn * Assn.list mx x0Mark *
      Assn.block tmp ringIn.length * Assn.list dst target

theorem flatAlignRing_meets {w : ℕ} {p : Program}
    {f copyP findP ordP revP scanP copySliceP : ℕ}
    (hp : p.procs[f]? = some (flatAlignRing copyP findP ordP revP scanP copySliceP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hfind : Meets w p findP ((flatFindPosSpec w).withCost fun x _ => 40 * x.1.length + 25))
    (hord : Meets w p ordP ((flatIsCyclicOrd3Spec w).withCost fun _ _ => 40))
    (hrev : Meets w p revP ((reverseSpec w).withCost fun x _ => 21 * x.length + 20))
    (hscan : Meets w p scanP ((flatScanPrefixStartSpec w).withCost fun x _ => 90 * x.1.length + 40))
    (hslice : Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((flatAlignRingSpec w).withCost fun x _ => 300 * x.1.length + 350) := by
  sep_enter ⟨ringIn, target, v0, v1, v2, x0Mark, oldTmp, oldDst⟩ with
    hw hnd hL3 hrot hv0 hv1 hv2 h01 h12 hmx hhi_ex htmpLen hdstLen
  rcases hhi_ex with ⟨hi, hhi, hmark⟩
  have hringLen : ringIn.length = target.length := by
    rcases hrot with ⟨k, rfl | rfl⟩ <;> simp
  have hringNd : ringIn.Nodup := by
    rcases hrot with ⟨k, rfl | rfl⟩
    · exact List.nodup_rotate.mpr hnd
    · exact List.nodup_rotate.mpr (List.nodup_reverse.mpr hnd)
  have hmem_in : ∀ u ∈ target, u ∈ ringIn := fun u hu => by
    rcases hrot with ⟨k, rfl | rfl⟩
    · exact List.mem_rotate.mpr hu
    · exact List.mem_rotate.mpr (List.mem_reverse.mpr hu)
  sep_step from (ringIn, oldTmp)
  sep_step from (ringIn, v0)
  sep_step from (ringIn, v1)
  sep_step from (ringIn, v2)
  rw [flatFindPosPrefix_eq_idxOf hringNd (hmem_in v0 hv0)] at hp0
  rw [flatFindPosPrefix_eq_idxOf hringNd (hmem_in v1 hv1)] at hp1
  rw [flatFindPosPrefix_eq_idxOf hringNd (hmem_in v2 hv2)] at hp2
  subst hp0 hp1 hp2
  sep_step from (ringIn.idxOf v0, ringIn.idxOf v1, ringIn.idxOf v2)
  rcases hrot with ⟨k, rfl | rfl⟩
  · have hord1 := flatCyclicOrd3_rotate hnd (k := k) hv0 hv1 hv2 h01 h12
    rw [hord1] at hok; subst hok
    have hscan_bound : ∀ u ∈ target.rotate k, u < x0Mark.length :=
      fun u hu => hmx u (List.mem_rotate.mp hu)
    obtain ⟨hrot_lt, hrot_eq⟩ := rotate_flatFindPrefixStart_eq (k := k) hhi hmark
    wr_set xs := target.rotate k
    wr_set rot := flatFindPrefixStart xs x0Mark xs.length
    have hslice_eq := (copySlice_rotate_eq hrot_lt hdstLen).trans hrot_eq
    sep_step -- if 1 == 0 (pruned true branch!)
    sep_step -- nop
    sep_step from (xs, x0Mark)
    sep_step -- len1 := L - rot
    sep_step from (xs, oldDst, rot, 0, xs.length - rot)
    sep_step from (xs, oldDst.take 0 ++ ((xs.drop rot).take (xs.length - rot) ++ oldDst.drop (0 + (xs.length - rot))), 0, xs.length - rot, rot)
    rw [hslice_eq]
    sep_apply (Assn.list_le_block (a := tmp) (l := xs) rfl)
    sep_run
  · have hord0 := flatCyclicOrd3_reverse_rotate hnd (k := k) hv0 hv1 hv2 h01 h12
    rw [hord0] at hok; subst hok
    obtain ⟨k', hk'⟩ := reverse_rotate_reverse (target := target) k
    wr_set xs := (target.reverse.rotate k).reverse
    have hxs_eq : xs = target.rotate k' := hk'
    have hxs_len : xs.length = (target.reverse.rotate k).length := by simp [xs]
    have hscan_bound : ∀ u ∈ xs, u < x0Mark.length := fun u hu =>
      hmx u (List.mem_rotate.mp (hxs_eq ▸ hu))
    obtain ⟨hrot_lt, hrot_eq⟩ := rotate_flatFindPrefixStart_eq (k := k') hhi hmark
    rw [← hxs_eq] at hrot_lt hrot_eq
    wr_set rot := flatFindPrefixStart xs x0Mark xs.length
    have hslice_eq := (copySlice_rotate_eq hrot_lt (hdstLen.trans hxs_len.symm)).trans hrot_eq
    sep_step -- if 0 == 0 (pruned false branch!)
    sep_step from (target.reverse.rotate k)
    sep_step from (xs, x0Mark)
    sep_step -- len1 := L - rot
    sep_step from (xs, oldDst, rot, 0, xs.length - rot)
    sep_step from (xs, oldDst.take 0 ++ ((xs.drop rot).take (xs.length - rot) ++ oldDst.drop (0 + (xs.length - rot))), 0, xs.length - rot, rot)
    rw [hslice_eq]
    sep_apply (Assn.list_le_block (a := tmp) (l := xs) hxs_len)
    sep_run

/-- One deterministic module aligns an arbitrary orientation/rotation of `C 0`. -/
def flatAlignRingMod : Module String :=
  ⟨[("flat_align_ring", fun idx => flatAlignRing
      (idx "flat_align_copy") (idx "flat_find_pos") (idx "flat_is_cyclic_ord3")
      (idx "flat_align_reverse") (idx "flat_scan_prefix_start") (idx "flat_align_copy_slice")),
    ("flat_align_copy", fun _ => copy),
    ("flat_find_pos", fun _ => flatFindPos),
    ("flat_is_cyclic_ord3", fun _ => flatIsCyclicOrd3),
    ("flat_align_reverse", fun _ => reverse),
    ("flat_scan_prefix_start", fun _ => flatScanPrefixStart),
    ("flat_align_copy_slice", fun _ => copySlice)]⟩

theorem flatAlignRingMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatAlignRingMod.Placed p idx) :
    Meets w p (idx "flat_align_ring")
      ((flatAlignRingSpec w).withCost fun x _ => 300 * x.1.length + 350) := by
  apply flatAlignRing_meets
  · exact hp.get (n := "flat_align_ring") (b := fun idx => flatAlignRing
      (idx "flat_align_copy") (idx "flat_find_pos") (idx "flat_is_cyclic_ord3")
      (idx "flat_align_reverse") (idx "flat_scan_prefix_start") (idx "flat_align_copy_slice"))
      (by first | mem_step | simp [flatAlignRingMod])
  · exact copy_meets (hp.get (n := "flat_align_copy") (b := fun _ => copy)
      (by first | mem_step | simp [flatAlignRingMod]))
  · exact flatFindPos_meets (hp.get (n := "flat_find_pos") (b := fun _ => flatFindPos)
      (by first | mem_step | simp [flatAlignRingMod]))
  · exact flatIsCyclicOrd3_meets (hp.get (n := "flat_is_cyclic_ord3")
      (b := fun _ => flatIsCyclicOrd3) (by first | mem_step | simp [flatAlignRingMod]))
  · exact reverse_meets (hp.get (n := "flat_align_reverse") (b := fun _ => reverse)
      (by first | mem_step | simp [flatAlignRingMod]))
  · exact flatScanPrefixStart_meets (hp.get (n := "flat_scan_prefix_start")
      (b := fun _ => flatScanPrefixStart) (by first | mem_step | simp [flatAlignRingMod]))
  · exact copySlice_meets (hp.get (n := "flat_align_copy_slice") (b := fun _ => copySlice)
      (by first | mem_step | simp [flatAlignRingMod]))

theorem flatAlignRingMod_deterministic :
    flatAlignRingMod.NoRand ∧ flatAlignRingMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatAlignRingMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [flatAlignRing, copy, flatFindPos, flatIsCyclicOrd3, reverse, flatScanPrefixStart,
        copySlice, forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall
