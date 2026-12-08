module

public import MinorDecomp.Crooked.Bijection
public import MinorDecomp.Nest.PathOps
public import MinorDecomp.Bridge.Menger
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import MinorDecomp.Wram.FastArithHook

/-!
# Crooked transaction exchange lemmas (`[KTW, Lemmas 3.2, 3.4, 3.5]`)

This file proves the combinatorial crooked-transaction lemmas needed for `[KTW, Lemma 4.5]`
(`KTW45.lean`) and Lemma 10.4 (`Lemma104.lean`), following Kawarabayashi, Thomas, and Wollan,
*Quickly Excluding a Non-Planar Graph* (`arXiv:2010.12397v2`, Section 3, pp. 15–17; originally
Robertson–Seymour IX, `(3.2)` and `(3.3)`):

1. **`ktw_lemma_3_2`** (`[KTW, Lemma 3.2]`): deleting one path from a crooked transaction of order
   at least `5` leaves a crooked transaction; corollaries `ktw_lemma_3_2_reduce` (reduce order `≥ r`
   to exact order `r` for `r ≥ 4`), `crooked_order_ge_two`, and `crooked_exists_cross`.
2. **`ktw_lemma_3_4`** (`[KTW, Lemma 3.4]` / `[RS9, (3.2)]`): if a single proper attachment `Q`
   from `w ∈ S.sites` to `P ∈ T` cannot replace either end piece of `P` while preserving
   crookedness, then `3 ≤ |T|`, `P` crosses every other member of `T`, and `T` admits two
   witnesses `S₁, S₂ ∈ T - P` satisfying (i)–(iii).
3. **`ktw_lemma_3_5`** (`[KTW, Lemma 3.5]` / `[RS9, (3.3)]`): given two vertex-disjoint proper
   attachments `Q₁, Q₂` from `S.sites` to a crooked transaction `T`, one of
   `(T - P) ∪ {R₁ ∪ Q₁}`, `(T - P) ∪ {R₂ ∪ Q₂}`, or `(T - P) ∪ {R₁ ∪ Q₁, R₂ ∪ Q₂}` is a crooked
   transaction; moreover when `|T| = 2` one of the first two outcomes holds.
4. **Residual-digraph Menger augmentation (`ResArc`, `IsResPath`, `exists_residual_augmenting_path`,
   `resPath_zero_hits_to_path`, `resPath_first_hit_switch`)**: vertex-splitting residual digraph for
   a linkage `J` of order `m` when every `(X, Y)`-separator has size `≥ m + 1`, together with the
   one-step hook-switch lemma reducing the count of `V(J)`-vertices on the residual path.
-/

namespace MinorDecomp

/-! ## 1. Block-split crookedness criterion -/

/-- A block-split criterion for `IsCrookedPairing`: if a rotation `Ω' = Ω.rotate r` has a
threshold `t ≤ Ω.length` separating every pair of `pairs'` across `< t` and `≥ t`, with minimum
and maximum indices `lmin, lmax` on the left (`< t`) and `rmin, rmax` on the right (`≥ t`), and
neither gap pair `{lmin, rmax}` nor `{lmax, rmin}` belongs to `pairs'`, then
`IsCrookedPairing Ω pairs'`. -/
private theorem isCrookedPairing_of_split {Ω : List ℕ} (hΩ : Ω.Nodup) {r : ℕ}
    {Ω' : List ℕ} (hΩ'eq : Ω' = Ω.rotate r) (t : ℕ)
    (ht : t ≤ Ω.length) {pairs' : List (ℕ × ℕ)} (hnd : (pairEnds pairs').Nodup)
    (lmin lmax rmin rmax : ℕ)
    (hsplit : ∀ p ∈ pairs',
      (p.1 ∈ Ω' ∧ Ω'.idxOf p.1 < t ∧ p.2 ∈ Ω' ∧ t ≤ Ω'.idxOf p.2) ∨
      (p.2 ∈ Ω' ∧ Ω'.idxOf p.2 < t ∧ p.1 ∈ Ω' ∧ t ≤ Ω'.idxOf p.1))
    (hlmin_mem : lmin ∈ pairEnds pairs') (hlmin_lt : Ω'.idxOf lmin < t)
    (hlmin_le : ∀ u ∈ pairEnds pairs', Ω'.idxOf u < t → Ω'.idxOf lmin ≤ Ω'.idxOf u)
    (hlmax_mem : lmax ∈ pairEnds pairs') (hlmax_lt : Ω'.idxOf lmax < t)
    (hlmax_ge : ∀ u ∈ pairEnds pairs', Ω'.idxOf u < t → Ω'.idxOf u ≤ Ω'.idxOf lmax)
    (hrmin_mem : rmin ∈ pairEnds pairs') (hrmin_ge : t ≤ Ω'.idxOf rmin)
    (hrmin_le : ∀ v ∈ pairEnds pairs', t ≤ Ω'.idxOf v → Ω'.idxOf rmin ≤ Ω'.idxOf v)
    (hrmax_mem : rmax ∈ pairEnds pairs') (hrmax_ge : t ≤ Ω'.idxOf rmax)
    (hrmax_ge_all : ∀ v ∈ pairEnds pairs', t ≤ Ω'.idxOf v → Ω'.idxOf v ≤ Ω'.idxOf rmax)
    (hgap1 : ∀ p ∈ pairs', s(p.1, p.2) ≠ s(lmin, rmax))
    (hgap2 : ∀ p ∈ pairs', s(p.1, p.2) ≠ s(lmax, rmin)) :
    IsCrookedPairing Ω pairs' := by
  classical
  subst hΩ'eq
  set Ω' := Ω.rotate r
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hlenΩ' : Ω'.length = Ω.length := List.length_rotate Ω r
  have hmemΩ' : ∀ v ∈ pairEnds pairs', v ∈ Ω' := by
    intro v hv
    rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
    · rcases hsplit p hp with ⟨h1, _, _, _⟩ | ⟨_, _, h1, _⟩ <;> exact h1
    · rcases hsplit p hp with ⟨_, _, h2, _⟩ | ⟨h2, _, _, _⟩ <;> exact h2
  let L := (Ω'.take t).filter fun v => decide (v ∈ pairEnds pairs')
  let R := (Ω'.drop t).filter fun v => decide (v ∈ pairEnds pairs')
  have hLR_sub : (L ++ R).Sublist Ω' := by
    rw [← List.take_append_drop t Ω']
    exact List.filter_sublist.append List.filter_sublist
  have hLR_cyc : CyclicSublist (L ++ R) Ω := ⟨r, hLR_sub⟩
  have hLR_nodup : (L ++ R).Nodup := hLR_cyc.nodup hΩ
  have hL_mem : ∀ v, v ∈ L ↔ v ∈ pairEnds pairs' ∧ Ω'.idxOf v < t := by
    intro v
    simp only [L, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hvtake, hvpe⟩
      refine ⟨hvpe, ?_⟩
      rcases List.mem_iff_getElem.mp hvtake with ⟨j, hj, rfl⟩
      have hjt : j < t := by
        have : (Ω'.take t).length = t := by rw [List.length_take, hlenΩ']; omega
        omega
      have hj' : j < Ω'.length := by omega
      rw [List.getElem_take, List.Nodup.idxOf_getElem hΩ' j hj']
      exact hjt
    · rintro ⟨hvpe, hvlt⟩
      refine ⟨?_, hvpe⟩
      have hvΩ' := hmemΩ' v hvpe
      have hjt : Ω'.idxOf v < (Ω'.take t).length := by
        rw [List.length_take, hlenΩ']; omega
      have hget : (Ω'.take t)[Ω'.idxOf v]'hjt = v := by
        rw [List.getElem_take, List.getElem_idxOf]
      exact hget ▸ List.getElem_mem hjt
  have hR_mem : ∀ v, v ∈ R ↔ v ∈ pairEnds pairs' ∧ t ≤ Ω'.idxOf v := by
    intro v
    simp only [R, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hvdrop, hvpe⟩
      refine ⟨hvpe, ?_⟩
      rcases List.mem_iff_getElem.mp hvdrop with ⟨j, hj, rfl⟩
      have hj' : t + j < Ω'.length := by rw [List.length_drop] at hj; omega
      rw [List.getElem_drop, List.Nodup.idxOf_getElem hΩ' (t + j) hj']
      omega
    · rintro ⟨hvpe, hvge⟩
      refine ⟨?_, hvpe⟩
      have hvΩ' := hmemΩ' v hvpe
      have hvi : Ω'.idxOf v < Ω'.length := List.idxOf_lt_length_iff.mpr hvΩ'
      have hj : Ω'.idxOf v - t < (Ω'.drop t).length := by rw [List.length_drop]; omega
      have hget : (Ω'.drop t)[Ω'.idxOf v - t]'hj = v := by
        rw [List.getElem_drop]
        have hadd : t + (Ω'.idxOf v - t) = Ω'.idxOf v := by omega
        simp only [hadd, List.getElem_idxOf]
      exact hget ▸ List.getElem_mem hj
  have hLR_ends : ∀ z, z ∈ pairEnds pairs' ↔ z ∈ L ++ R := by
    intro z; rw [List.mem_append, hL_mem, hR_mem]
    by_cases hlt : Ω'.idxOf z < t
    · simp [hlt, show ¬ t ≤ Ω'.idxOf z by omega]
    · simp [hlt, show t ≤ Ω'.idxOf z by omega]
  have htb : IsTwoBankPairing Ω pairs' := by
    rcases hLR_cyc.exists_disjoint_segments hΩ with ⟨A, B, hA, hB, hdisj, hmemA, hmemB⟩
    refine ⟨hnd, A, B, hA, hB, hdisj, fun p hp => ?_⟩
    have hp1 : p.1 ∈ pairEnds pairs' := mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩
    have hp2 : p.2 ∈ pairEnds pairs' := mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩
    rcases hsplit p hp with ⟨_, h1lt, _, h2ge⟩ | ⟨_, h2lt, _, h1ge⟩
    · left; exact ⟨hmemA _ ((hL_mem _).mpr ⟨hp1, h1lt⟩), hmemB _ ((hR_mem _).mpr ⟨hp2, h2ge⟩)⟩
    · right; exact ⟨hmemB _ ((hR_mem _).mpr ⟨hp1, h1ge⟩), hmemA _ ((hL_mem _).mpr ⟨hp2, h2lt⟩)⟩
  refine ⟨htb, fun p hp hcon => ?_⟩
  have hp1 : p.1 ∈ L ++ R := (hLR_ends p.1).mp (mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩)
  have hp2 : p.2 ∈ L ++ R := (hLR_ends p.2).mp (mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩)
  have hne : p.1 ≠ p.2 := htb.fst_ne_snd hp
  rw [hLR_cyc.consecutiveIn_iff hΩ hLR_ends hp1 hp2, consecutiveIn_self_iff hLR_nodup hp1 hp2 hne] at hcon
  have hmono := CyclicSublist.sublist_idxOf_strictMono hLR_sub hΩ'
  have hL_pos : 0 < L.length := List.length_pos_of_mem ((hL_mem lmin).mpr ⟨hlmin_mem, hlmin_lt⟩)
  have hR_pos : 0 < R.length := List.length_pos_of_mem ((hR_mem rmin).mpr ⟨hrmin_mem, hrmin_ge⟩)
  have hLR_len : (L ++ R).length = L.length + R.length := List.length_append
  have hidx_L : ∀ x, x ∈ L → (L ++ R).idxOf x < L.length := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have hj' : j < (L ++ R).length := by omega
    have hget : (L ++ R)[j]'hj' = L[j]'hj := List.getElem_append_left hj
    rw [← hget, List.Nodup.idxOf_getElem hLR_nodup j hj']; exact hj
  have hidx_R : ∀ x, x ∈ R → L.length ≤ (L ++ R).idxOf x ∧ (L ++ R).idxOf x < L.length + R.length := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have hj' : L.length + j < (L ++ R).length := by omega
    have hget : (L ++ R)[L.length + j]'hj' = R[j]'hj := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    rw [← hget, List.Nodup.idxOf_getElem hLR_nodup (L.length + j) hj']; omega
  have hget_0 : (L ++ R)[0]'(by omega) = lmin := by
    have hmem0 : (L ++ R)[0]'(by omega) ∈ L := by
      rw [List.getElem_append_left hL_pos]; exact List.getElem_mem hL_pos
    have hle1 := hlmin_le _ ((hL_mem _).mp hmem0).1 ((hL_mem _).mp hmem0).2
    have hi_lmin := List.idxOf_lt_length_iff.mpr ((hLR_ends lmin).mp hlmin_mem)
    by_cases h0 : (L ++ R).idxOf lmin = 0
    · have := List.getElem_idxOf hi_lmin; simp only [h0] at this; exact this
    · have hlt := hmono 0 ((L ++ R).idxOf lmin) (by omega) hi_lmin (by omega)
      rw [List.getElem_idxOf hi_lmin] at hlt; omega
  have hget_L1 : (L ++ R)[L.length - 1]'(by omega) = lmax := by
    have hmem1 : (L ++ R)[L.length - 1]'(by omega) ∈ L := by
      rw [List.getElem_append_left (by omega : L.length - 1 < L.length)]; exact List.getElem_mem _
    have hge1 := hlmax_ge _ ((hL_mem _).mp hmem1).1 ((hL_mem _).mp hmem1).2
    have hi_lmax := hidx_L lmax ((hL_mem lmax).mpr ⟨hlmax_mem, hlmax_lt⟩)
    by_cases heq : (L ++ R).idxOf lmax = L.length - 1
    · have := List.getElem_idxOf (show (L ++ R).idxOf lmax < (L ++ R).length by omega)
      simp only [heq] at this; exact this
    · have hlt := hmono ((L ++ R).idxOf lmax) (L.length - 1) (by omega) (by omega) (by omega)
      rw [List.getElem_idxOf (show (L ++ R).idxOf lmax < (L ++ R).length by omega)] at hlt; omega
  have hget_R0 : (L ++ R)[L.length]'(by omega) = rmin := by
    have hmem0 : (L ++ R)[L.length]'(by omega) ∈ R := by
      rw [List.getElem_append_right (le_refl _)]; simp [List.getElem_mem hR_pos]
    have hle1 := hrmin_le _ ((hR_mem _).mp hmem0).1 ((hR_mem _).mp hmem0).2
    have hi_rmin := hidx_R rmin ((hR_mem rmin).mpr ⟨hrmin_mem, hrmin_ge⟩)
    by_cases heq : (L ++ R).idxOf rmin = L.length
    · have := List.getElem_idxOf (show (L ++ R).idxOf rmin < (L ++ R).length by omega)
      simp only [heq] at this; exact this
    · have hlt := hmono L.length ((L ++ R).idxOf rmin) (by omega) (by omega) (by omega)
      rw [List.getElem_idxOf (show (L ++ R).idxOf rmin < (L ++ R).length by omega)] at hlt; omega
  have hget_R1 : (L ++ R)[L.length + R.length - 1]'(by omega) = rmax := by
    have hmem1 : (L ++ R)[L.length + R.length - 1]'(by omega) ∈ R := by
      rw [List.getElem_append_right (by omega : L.length ≤ L.length + R.length - 1)]
      exact List.getElem_mem (by omega)
    have hge1 := hrmax_ge_all _ ((hR_mem _).mp hmem1).1 ((hR_mem _).mp hmem1).2
    have hi_rmax := hidx_R rmax ((hR_mem rmax).mpr ⟨hrmax_mem, hrmax_ge⟩)
    by_cases heq : (L ++ R).idxOf rmax = L.length + R.length - 1
    · have := List.getElem_idxOf (show (L ++ R).idxOf rmax < (L ++ R).length by omega)
      simp only [heq] at this; exact this
    · have hlt := hmono ((L ++ R).idxOf rmax) (L.length + R.length - 1) (by omega) (by omega) (by omega)
      rw [List.getElem_idxOf (show (L ++ R).idxOf rmax < (L ++ R).length by omega)] at hlt; omega
  have hcheck : ∀ x y : ℕ, x ∈ L → y ∈ R →
      ((L ++ R).idxOf x + 1) % (L ++ R).length = (L ++ R).idxOf y ∨
      ((L ++ R).idxOf y + 1) % (L ++ R).length = (L ++ R).idxOf x →
      (x = lmax ∧ y = rmin) ∨ (x = lmin ∧ y = rmax) := by
    intro x y hxL hyR hstep
    have hix := hidx_L x hxL
    have hiy := hidx_R y hyR
    rw [hLR_len] at hstep
    rcases hstep with h1 | h2
    · rw [Nat.mod_eq_of_lt (by omega)] at h1
      left
      have hxe : (L ++ R).idxOf x = L.length - 1 := by omega
      have hye : (L ++ R).idxOf y = L.length := by omega
      refine ⟨?_, ?_⟩
      · have := List.getElem_idxOf (show (L ++ R).idxOf x < (L ++ R).length by omega)
        simp only [hxe] at this; rw [hget_L1] at this; exact this.symm
      · have := List.getElem_idxOf (show (L ++ R).idxOf y < (L ++ R).length by omega)
        simp only [hye] at this; rw [hget_R0] at this; exact this.symm
    · right
      by_cases hy_last : (L ++ R).idxOf y + 1 = L.length + R.length
      · rw [hy_last, Nat.mod_self] at h2
        have hxe : (L ++ R).idxOf x = 0 := h2.symm
        have hye : (L ++ R).idxOf y = L.length + R.length - 1 := by omega
        refine ⟨?_, ?_⟩
        · have := List.getElem_idxOf (show (L ++ R).idxOf x < (L ++ R).length by omega)
          simp only [hxe] at this; rw [hget_0] at this; exact this.symm
        · have := List.getElem_idxOf (show (L ++ R).idxOf y < (L ++ R).length by omega)
          simp only [hye] at this; rw [hget_R1] at this; exact this.symm
      · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
  have hp1_pe : p.1 ∈ pairEnds pairs' := mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩
  have hp2_pe : p.2 ∈ pairEnds pairs' := mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩
  rcases hsplit p hp with ⟨_, h1lt, _, h2ge⟩ | ⟨_, h2lt, _, h1ge⟩
  · rcases hcheck p.1 p.2 ((hL_mem _).mpr ⟨hp1_pe, h1lt⟩) ((hR_mem _).mpr ⟨hp2_pe, h2ge⟩) hcon with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hgap2 p hp rfl
    · exact hgap1 p hp rfl
  · rcases hcheck p.2 p.1 ((hL_mem _).mpr ⟨hp2_pe, h2lt⟩) ((hR_mem _).mpr ⟨hp1_pe, h1ge⟩) hcon.symm with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hgap2 p hp (Sym2.eq_swap)
    · exact hgap1 p hp (Sym2.eq_swap)

/-! ## 2. `[KTW, Lemma 3.2]`: Deleting a path from a crooked transaction -/

private theorem eq_of_idxOf_eq {L : List ℕ} {x y : ℕ} (hx : x ∈ L) (hy : y ∈ L)
    (h : L.idxOf x = L.idxOf y) : x = y := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
  rw [← h1, ← h2]; simp only [h]

private theorem list_map_eraseIdx {α β : Type*} (f : α → β) (l : List α) (k : ℕ) :
    (l.eraseIdx k).map f = (l.map f).eraseIdx k := by
  induction l generalizing k with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k' => simp [ih]

/-- Helper: unordered-pair permutation between `pairs` and `bijectionPairs a b π` from
`IsTwoBankPairing.exists_banks_perm`. -/
private theorem sym2_perm_bijectionPairs {m : ℕ} {pairs : List (ℕ × ℕ)} (hlen : pairs.length = m)
    (a b : Fin m → ℕ) (π : Equiv.Perm (Fin m)) (e : Fin m ≃ Fin m)
    (hmatch : ∀ k : Fin m,
      (pairs[k.1]'(by omega)).1 = a (e k) ∧ (pairs[k.1]'(by omega)).2 = b (π (e k)) ∨
      (pairs[k.1]'(by omega)).1 = b (π (e k)) ∧ (pairs[k.1]'(by omega)).2 = a (e k)) :
    (pairs.map fun p => s(p.1, p.2)).Perm ((bijectionPairs a b π).map fun p => s(p.1, p.2)) := by
  have h1 : pairs.map (fun p => s(p.1, p.2)) = List.ofFn fun k : Fin m => s(a (e k), b (π (e k))) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    have hi' : i < m := by simpa using hi2
    simp only [List.getElem_map, List.getElem_ofFn]
    rcases hmatch ⟨i, hi'⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact Sym2.eq_swap
  have h2 : (bijectionPairs a b π).map (fun p => s(p.1, p.2)) =
      List.ofFn fun i : Fin m => s(a i, b (π i)) := by
    apply List.ext_getElem (by simp [bijectionPairs])
    intro i hi1 hi2
    simp [bijectionPairs]
  rw [h1, h2]
  exact Equiv.Perm.ofFn_comp_perm e (fun i : Fin m => s(a i, b (π i)))

/-- Helper: extract canonical rotation `Ω'` and strictly increasing boundary indices from
`IsCrookedPairing Ω pairs`. -/
private theorem crooked_banks_rotated {Ω : List ℕ} (hΩ : Ω.Nodup) {pairs : List (ℕ × ℕ)}
    (hm : 2 ≤ pairs.length) (h : IsCrookedPairing Ω pairs) :
    ∃ (r : ℕ) (a b : Fin pairs.length → ℕ) (π : Equiv.Perm (Fin pairs.length))
      (e : Fin pairs.length ≃ Fin pairs.length),
      let Ω' := Ω.rotate r
      (∀ i, a i ∈ Ω') ∧ (∀ j, b j ∈ Ω') ∧
      Ω'.idxOf (a ⟨0, by omega⟩) = 0 ∧
      (∀ i j : Fin pairs.length, i < j → Ω'.idxOf (a i) < Ω'.idxOf (a j)) ∧
      Ω'.idxOf (a ⟨pairs.length - 1, by omega⟩) < Ω'.idxOf (b ⟨0, by omega⟩) ∧
      (∀ i j : Fin pairs.length, i < j → Ω'.idxOf (b i) < Ω'.idxOf (b j)) ∧
      π ⟨0, by omega⟩ ≠ ⟨pairs.length - 1, by omega⟩ ∧
      π ⟨pairs.length - 1, by omega⟩ ≠ ⟨0, by omega⟩ ∧
      CyclicSublist (List.ofFn a ++ List.ofFn b) Ω ∧
      (∀ k : Fin pairs.length,
        (pairs[k].1 = a (e k) ∧ pairs[k].2 = b (π (e k))) ∨
        (pairs[k].1 = b (π (e k)) ∧ pairs[k].2 = a (e k))) := by
  rcases h.1.exists_banks_perm hΩ with ⟨a, b, π, e, hord, hmatch⟩
  have hperm := sym2_perm_bijectionPairs rfl a b π e hmatch
  have hcr := (crooked_bijection_iff hm hΩ a b hord π).mp
    ((IsCrookedPairs.of_unordered_perm hperm).mp h.2)
  rcases hord with ⟨r0, hsub0⟩
  have hΩ0 : (Ω.rotate r0).Nodup := List.nodup_rotate.mpr hΩ
  have hmem0 : a ⟨0, by omega⟩ ∈ Ω.rotate r0 :=
    hsub0.subset (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩))
  let d := (Ω.rotate r0).idxOf (a ⟨0, by omega⟩)
  let r := r0 + d
  have hrot_eq : Ω.rotate r = (Ω.rotate r0).rotate d := by rw [List.rotate_rotate]
  have hsub : (List.ofFn a ++ List.ofFn b).Sublist (Ω.rotate r) := by
    rw [hrot_eq, List.rotate_eq_drop_append_take (le_of_lt (List.idxOf_lt_length_iff.mpr hmem0))]
    -- Since `a 0` is the first element of `List.ofFn a ++ List.ofFn b`, every element appears at index ≥ d in `Ω.rotate r0`.
    have htake_drop : Ω.rotate r0 = (Ω.rotate r0).take d ++ (Ω.rotate r0).drop d :=
      (List.take_append_drop d (Ω.rotate r0)).symm
    have ha0_head : ∃ rest, List.ofFn a ++ List.ofFn b = a ⟨0, by omega⟩ :: rest := by
      have hlen : 0 < (List.ofFn a ++ List.ofFn b).length := by simp; omega
      cases hxs : List.ofFn a ++ List.ofFn b with
      | nil => simp [hxs] at hlen
      | cons x xs =>
        have hlen_a : 0 < (List.ofFn a).length := by simp; omega
        have h0_eq : (List.ofFn a ++ List.ofFn b)[0]'(by simp; omega) = a ⟨0, by omega⟩ := by
          simp [List.getElem_append_left hlen_a]
        have hx0 : x = a ⟨0, by omega⟩ := by rw [← h0_eq]; simp [hxs]
        exact ⟨xs, hx0 ▸ rfl⟩
    rcases ha0_head with ⟨rest, hhead⟩
    have hnot_take : a ⟨0, by omega⟩ ∉ (Ω.rotate r0).take d := by
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hj_eq⟩
      have hjd : j < d := by
        have := List.length_take_le d (Ω.rotate r0); omega
      have hjL : j < (Ω.rotate r0).length := lt_trans hjd (List.idxOf_lt_length_iff.mpr hmem0)
      rw [List.getElem_take] at hj_eq
      have := List.Nodup.idxOf_getElem hΩ0 j hjL
      rw [hj_eq] at this; omega
    have hsub_drop : (List.ofFn a ++ List.ofFn b).Sublist ((Ω.rotate r0).drop d) := by
      rw [htake_drop] at hsub0
      have haux : ∀ (l₁ l₂ : List ℕ), a ⟨0, by omega⟩ ∉ l₁ →
          (a ⟨0, by omega⟩ :: rest).Sublist (l₁ ++ l₂) → (a ⟨0, by omega⟩ :: rest).Sublist l₂ := by
        intro l₁ l₂ hnot hs
        induction l₁ with
        | nil => simpa using hs
        | cons z zs ih =>
          cases hs with
          | cons _ hs' => exact ih (fun h => hnot (List.mem_cons_of_mem _ h)) hs'
          | cons_cons _ _ => exact (hnot (List.mem_cons_self ..)).elim
      rw [hhead] at hsub0 ⊢
      exact haux _ _ hnot_take hsub0
    exact hsub_drop.trans (List.sublist_append_left _ _)
  have hΩ' : (Ω.rotate r).Nodup := List.nodup_rotate.mpr hΩ
  have hmono := CyclicSublist.sublist_idxOf_strictMono hsub hΩ'
  have hlen_ab : (List.ofFn a ++ List.ofFn b).length = pairs.length + pairs.length := by simp
  have hget_a : ∀ i : Fin pairs.length, (List.ofFn a ++ List.ofFn b)[i.1]'(by omega) = a i := by
    intro i; simp [List.getElem_append_left (show i.1 < (List.ofFn a).length by simp)]
  have hget_b : ∀ j : Fin pairs.length,
      (List.ofFn a ++ List.ofFn b)[pairs.length + j.1]'(by omega) = b j := by
    intro j; simp [List.getElem_append_right (show (List.ofFn a).length ≤ pairs.length + j.1 by simp)]
  have ha0_idx : (Ω.rotate r).idxOf (a ⟨0, by omega⟩) = 0 := by
    rw [hrot_eq, CyclicSublist.idxOf_rotate hΩ0 d hmem0]
    have hd_lt : d < (Ω.rotate r0).length := List.idxOf_lt_length_iff.mpr hmem0
    rw [Nat.mod_eq_of_lt hd_lt, show d + ((Ω.rotate r0).length - d) = (Ω.rotate r0).length by omega,
      Nat.mod_self]
  refine ⟨r, a, b, π, e, ?_, ?_, ha0_idx, ?_, ?_, ?_, hcr.1, hcr.2, ⟨r0, hsub0⟩, hmatch⟩
  · intro i; exact hsub.subset (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · intro j; exact hsub.subset (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  · intro i j hij
    have := hmono i.1 j.1 (by omega) (by omega) hij
    rwa [hget_a i, hget_a j] at this
  · have := hmono (pairs.length - 1) pairs.length (by omega) (by omega) (by omega)
    rw [hget_a ⟨pairs.length - 1, by omega⟩] at this
    have hb0 : (List.ofFn a ++ List.ofFn b)[pairs.length]'(by omega) = b ⟨0, by omega⟩ := by
      simpa using hget_b ⟨0, by omega⟩
    rwa [hb0] at this
  · intro i j hij
    have := hmono (pairs.length + i.1) (pairs.length + j.1) (by omega) (by omega) (by omega)
    rwa [hget_b i, hget_b j] at this

public section

/-- Pairing-level `[KTW, Lemma 3.2]`: any crooked two-boundary pairing of order `≥ 5` has a pair
whose deletion leaves a crooked two-boundary pairing. -/
theorem IsCrookedPairing.exists_eraseIdx {Ω : List ℕ} (hΩ : Ω.Nodup) {pairs : List (ℕ × ℕ)}
    (h5 : 5 ≤ pairs.length) (h : IsCrookedPairing Ω pairs) :
    ∃ d : Fin pairs.length, IsCrookedPairing Ω (pairs.eraseIdx d.1) := by
  classical
  rcases crooked_banks_rotated hΩ (by omega) h with
    ⟨r, a, b, π, e, haΩ, hbΩ, _, ha_mono, hab_lt, hb_mono, hπ0, hπm, _, hmatch⟩
  let m := pairs.length
  set Ω' := Ω.rotate r
  let forbid : Finset (Fin pairs.length) :=
    {⟨0, by omega⟩, ⟨pairs.length - 1, by omega⟩, π.symm ⟨0, by omega⟩, π.symm ⟨pairs.length - 1, by omega⟩}
  have hcard_forbid : forbid.card ≤ 4 := by
    have h1 := Finset.card_insert_le (⟨0, by omega⟩ : Fin pairs.length)
      ({⟨pairs.length - 1, by omega⟩, π.symm ⟨0, by omega⟩, π.symm ⟨pairs.length - 1, by omega⟩} : Finset (Fin pairs.length))
    have h2 := Finset.card_insert_le (⟨pairs.length - 1, by omega⟩ : Fin pairs.length)
      ({π.symm ⟨0, by omega⟩, π.symm ⟨pairs.length - 1, by omega⟩} : Finset (Fin pairs.length))
    have h3 := Finset.card_insert_le (π.symm ⟨0, by omega⟩)
      ({π.symm ⟨pairs.length - 1, by omega⟩} : Finset (Fin pairs.length))
    have h4 : ({π.symm ⟨pairs.length - 1, by omega⟩} : Finset (Fin pairs.length)).card = 1 := Finset.card_singleton _
    dsimp only [forbid]; omega
  have hex : ∃ i : Fin pairs.length, i ∉ forbid := by
    by_contra hall; push Not at hall
    have : Finset.univ ⊆ forbid := fun x _ => hall x
    have := Finset.card_le_card this
    simp at this; omega
  rcases hex with ⟨i, hi_not⟩
  simp only [forbid, Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
  rcases hi_not with ⟨hi0, him, hπi0, hπim⟩
  have hπi0' : π i ≠ ⟨0, by omega⟩ := fun hc => hπi0 (by rw [← hc, π.symm_apply_apply])
  have hπim' : π i ≠ ⟨pairs.length - 1, by omega⟩ := fun hc => hπim (by rw [← hc, π.symm_apply_apply])
  let d : Fin pairs.length := e.symm i
  refine ⟨d, ?_⟩
  let pairs' := pairs.eraseIdx d.1
  have hsub_p : pairs'.Sublist pairs := List.eraseIdx_sublist pairs d.1
  have hpe_sub : (pairEnds pairs').Sublist (pairEnds pairs) := hsub_p.flatMap _
  have hnd' : (pairEnds pairs').Nodup := hpe_sub.nodup h.1.1
  have hmem_other : ∀ k : Fin pairs.length, k ≠ d → pairs[k] ∈ pairs' := by
    intro k hkd
    have hlen_p : pairs'.length = pairs.length - 1 := List.length_eraseIdx_of_lt d.2
    by_cases hlt : k.1 < d.1
    · have hk' : k.1 < pairs'.length := by omega
      have hget : pairs'[k.1]'hk' = pairs[k.1]'k.2 := by
        change (pairs.eraseIdx d.1)[k.1]'hk' = pairs[k.1]'k.2
        rw [List.getElem_eraseIdx, dite_eq_left hlt]
      exact hget ▸ List.getElem_mem hk'
    · have hkgt : d.1 < k.1 := by have := Fin.val_ne_of_ne hkd; omega
      have hk' : k.1 - 1 < pairs'.length := by omega
      have hget : pairs'[k.1 - 1]'hk' = pairs[k.1]'k.2 := by
        change (pairs.eraseIdx d.1)[k.1 - 1]'hk' = pairs[k.1]'k.2
        rw [List.getElem_eraseIdx, dite_eq_right (by omega)]
        congr 1; omega
      exact hget ▸ List.getElem_mem hk'
  have hne_d : ∀ j : Fin pairs.length, e j ≠ i → j ≠ d := fun j hne heq => hne (by rw [heq, Equiv.apply_symm_apply])
  have ha_mem_pe : ∀ u : Fin pairs.length, u ≠ i → a u ∈ pairEnds pairs' := by
    intro u hui
    have hm' := hmem_other (e.symm u) (hne_d (e.symm u) (by simpa using hui))
    have hmu := hmatch (e.symm u)
    rw [Equiv.apply_symm_apply] at hmu
    rcases hmu with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm u], hm', Or.inl h1.symm⟩
    · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm u], hm', Or.inr h2.symm⟩
  have hb_mem_pe : ∀ v : Fin pairs.length, v ≠ π i → b v ∈ pairEnds pairs' := by
    intro v hvi
    have hui : π.symm v ≠ i := fun hc => hvi (by rw [← hc, π.apply_symm_apply])
    have hm' := hmem_other (e.symm (π.symm v)) (hne_d _ (by simpa using hui))
    have hmu := hmatch (e.symm (π.symm v))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hmu
    rcases hmu with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm (π.symm v)], hm', Or.inr h2.symm⟩
    · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm (π.symm v)], hm', Or.inl h1.symm⟩
  have hmem_pairs_iff : ∀ p ∈ pairs', ∃ k : Fin pairs.length, p = pairs[k] := fun p hp => by
    rcases List.mem_iff_getElem.mp (hsub_p.subset hp) with ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
  let t := Ω'.idxOf (b ⟨0, by omega⟩)
  have ht_le : t ≤ Ω.length := by
    have h1 := List.idxOf_lt_length_iff.mpr (hbΩ ⟨0, by omega⟩)
    rw [List.length_rotate] at h1; exact le_of_lt h1
  have ha_lt_t : ∀ u : Fin pairs.length, Ω'.idxOf (a u) < t := fun u => by
    by_cases hu : u = ⟨pairs.length - 1, by omega⟩
    · rw [hu]; exact hab_lt
    · exact lt_trans (ha_mono u ⟨pairs.length - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (show u.1 < pairs.length - 1 by have := u.2; have h := Fin.val_ne_of_ne hu; dsimp only at h; omega))) hab_lt
  have hb_ge_t : ∀ v : Fin pairs.length, t ≤ Ω'.idxOf (b v) := fun v => by
    by_cases hv : v = ⟨0, by omega⟩
    · rw [hv]
    · exact le_of_lt (hb_mono ⟨0, by omega⟩ v
        (Fin.mk_lt_mk.mpr (show 0 < v.1 by have h := Fin.val_ne_of_ne hv; dsimp only at h; omega)))
  have hpe_class : ∀ u ∈ pairEnds pairs', (∃ idx : Fin pairs.length, u = a idx) ∨ (∃ idx : Fin pairs.length, u = b idx) := by
    intro u hu
    rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
    · rcases hmem_pairs_iff p hp with ⟨k, rfl⟩
      rcases hmatch k with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl ⟨e k, h1⟩
      · exact Or.inr ⟨π (e k), h1⟩
    · rcases hmem_pairs_iff p hp with ⟨k, rfl⟩
      rcases hmatch k with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr ⟨π (e k), h2⟩
      · exact Or.inl ⟨e k, h2⟩
  refine isCrookedPairing_of_split hΩ (Ω' := Ω') rfl t ht_le hnd'
    (a ⟨0, by omega⟩) (a ⟨pairs.length - 1, by omega⟩) (b ⟨0, by omega⟩) (b ⟨pairs.length - 1, by omega⟩)
    ?split ?hlmin_m ?hlmin_lt ?hlmin_le ?hlmax_m ?hlmax_lt ?hlmax_ge
    ?hrmin_m ?hrmin_ge ?hrmin_le ?hrmax_m ?hrmax_ge ?hrmax_ge_all ?hgap1 ?hgap2
  case split =>
    intro p hp; rcases hmem_pairs_iff p hp with ⟨k, rfl⟩
    rcases hmatch k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact ⟨haΩ _, ha_lt_t _, hbΩ _, hb_ge_t _⟩
    · right; rw [h1, h2]; exact ⟨haΩ _, ha_lt_t _, hbΩ _, hb_ge_t _⟩
  case hlmin_m => exact ha_mem_pe ⟨0, by omega⟩ (Ne.symm hi0)
  case hlmin_lt => exact ha_lt_t _
  case hlmin_le =>
    intro u hu hlt
    rcases hpe_class u hu with ⟨idx, rfl⟩ | ⟨idx, rfl⟩
    · by_cases h0 : idx = ⟨0, by omega⟩
      · rw [h0]
      · exact le_of_lt (ha_mono ⟨0, by omega⟩ idx (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne h0; dsimp only at hne_v ⊢; omega)))
    · have := hb_ge_t idx; omega
  case hlmax_m => exact ha_mem_pe ⟨m - 1, by omega⟩ (Ne.symm him)
  case hlmax_lt => exact ha_lt_t _
  case hlmax_ge =>
    intro u hu hlt
    rcases hpe_class u hu with ⟨idx, rfl⟩ | ⟨idx, rfl⟩
    · by_cases h1 : idx = ⟨m - 1, by omega⟩
      · rw [h1]
      · exact le_of_lt (ha_mono idx ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := idx.2; have hne_v := Fin.val_ne_of_ne h1; dsimp only at hne_v ⊢; omega)))
    · have := hb_ge_t idx; omega
  case hrmin_m => exact hb_mem_pe ⟨0, by omega⟩ (Ne.symm hπi0')
  case hrmin_ge => exact hb_ge_t _
  case hrmin_le =>
    intro v hv hge
    rcases hpe_class v hv with ⟨idx, rfl⟩ | ⟨idx, rfl⟩
    · have := ha_lt_t idx; omega
    · by_cases h0 : idx = ⟨0, by omega⟩
      · rw [h0]
      · exact le_of_lt (hb_mono ⟨0, by omega⟩ idx (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne h0; dsimp only at hne_v ⊢; omega)))
  case hrmax_m => exact hb_mem_pe ⟨m - 1, by omega⟩ (Ne.symm hπim')
  case hrmax_ge => exact hb_ge_t _
  case hrmax_ge_all =>
    intro v hv hge
    rcases hpe_class v hv with ⟨idx, rfl⟩ | ⟨idx, rfl⟩
    · have := ha_lt_t idx; omega
    · by_cases h1 : idx = ⟨m - 1, by omega⟩
      · rw [h1]
      · exact le_of_lt (hb_mono idx ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := idx.2; have hne_v := Fin.val_ne_of_ne h1; dsimp only at hne_v ⊢; omega)))
  case hgap1 =>
    intro p hp heq; rcases hmem_pairs_iff p hp with ⟨k, rfl⟩
    have ha_inj : Function.Injective a := fun u v huv => by
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact absurd (congrArg Ω'.idxOf huv) (ne_of_lt (ha_mono u v hlt))
      · rfl
      · exact absurd (congrArg Ω'.idxOf huv.symm) (ne_of_lt (ha_mono v u hgt))
    have hb_inj : Function.Injective b := fun u v huv => by
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact absurd (congrArg Ω'.idxOf huv) (ne_of_lt (hb_mono u v hlt))
      · rfl
      · exact absurd (congrArg Ω'.idxOf huv.symm) (ne_of_lt (hb_mono v u hgt))
    have hab_ne : ∀ u v, a u ≠ b v := fun u v h => by
      have h1 := ha_lt_t u; have h2 := hb_ge_t v; rw [h] at h1; omega
    rw [Sym2.eq_iff] at heq
    rcases hmatch k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at heq <;> rcases heq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · exact hπ0 (by rw [← ha_inj ha1]; exact hb_inj hb1)
    · exact hab_ne _ _ ha1
    · exact hab_ne _ _ ha1.symm
    · exact hπ0 (by rw [← ha_inj hb1]; exact hb_inj ha1)
  case hgap2 =>
    intro p hp heq; rcases hmem_pairs_iff p hp with ⟨k, rfl⟩
    have ha_inj : Function.Injective a := fun u v huv => by
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact absurd (congrArg Ω'.idxOf huv) (ne_of_lt (ha_mono u v hlt))
      · rfl
      · exact absurd (congrArg Ω'.idxOf huv.symm) (ne_of_lt (ha_mono v u hgt))
    have hb_inj : Function.Injective b := fun u v huv => by
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact absurd (congrArg Ω'.idxOf huv) (ne_of_lt (hb_mono u v hlt))
      · rfl
      · exact absurd (congrArg Ω'.idxOf huv.symm) (ne_of_lt (hb_mono v u hgt))
    have hab_ne : ∀ u v, a u ≠ b v := fun u v h => by
      have h1 := ha_lt_t u; have h2 := hb_ge_t v; rw [h] at h1; omega
    rw [Sym2.eq_iff] at heq
    rcases hmatch k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at heq <;> rcases heq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · exact hπm (by rw [← ha_inj ha1]; exact hb_inj hb1)
    · exact hab_ne _ _ ha1
    · exact hab_ne _ _ ha1.symm
    · exact hπm (by rw [← ha_inj hb1]; exact hb_inj ha1)

/-- **`[KTW, Lemma 3.2]`** (pp. 15–16): every crooked transaction `T` of order at least `5` in a
valid society `S` has a path `T.paths[d]` whose deletion leaves a crooked transaction of order
`T.paths.length - 1`. -/
theorem ktw_lemma_3_2 {S : Society} (hS : S.IsValid) {T : Transaction}
    (hT : T.IsTransaction S) (hC : T.IsCrooked S.sites) (h5 : 5 ≤ T.paths.length) :
    ∃ d : Fin T.paths.length,
      let T' : Transaction := ⟨T.paths.eraseIdx d.1⟩
      T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧ T'.paths.length = T.paths.length - 1 := by
  have hcp := hT.isCrookedPairing hC
  have hlen : (T.paths.map fun P => (P.first, P.last)).length = T.paths.length := List.length_map _
  obtain ⟨d0, hd0⟩ := hcp.exists_eraseIdx hS.2.1 (by omega)
  let d : Fin T.paths.length := ⟨d0.1, by omega⟩
  refine ⟨d, ?_, ?_, List.length_eraseIdx_of_lt d.2⟩
  · rcases hT with ⟨hpaths, hdisj, A, B, hA, hB, hAB_disj, hAB⟩
    have hsub := List.eraseIdx_sublist T.paths d.1
    refine ⟨fun P hP => hpaths P (hsub.subset hP), ?_, A, B, hA, hB, hAB_disj,
      fun P hP => hAB P (hsub.subset hP)⟩
    intro i j hij v hvi hvj
    have hlen' : (T.paths.eraseIdx d.1).length = T.paths.length - 1 := List.length_eraseIdx_of_lt d.2
    let lift : Fin (T.paths.eraseIdx d.1).length → Fin T.paths.length := fun k =>
      if hk : k.1 < d.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
    have hlift_get : ∀ k : Fin (T.paths.eraseIdx d.1).length,
        (T.paths.eraseIdx d.1)[k] = T.paths[lift k] := fun k => by
      change (T.paths.eraseIdx d.1)[k.1]'k.2 = T.paths[(lift k).1]'(lift k).2
      by_cases hk : k.1 < d.1
      · simp only [lift, hk, ↓reduceDIte]
        rw [List.getElem_eraseIdx, dite_eq_left hk]
      · simp only [lift, hk, ↓reduceDIte]
        rw [List.getElem_eraseIdx, dite_eq_right hk]
    have hlift_ne : lift i ≠ lift j := by
      intro heq; apply hij; apply Fin.ext
      have hv := congrArg Fin.val heq; dsimp only [lift] at hv
      split_ifs at hv <;> (dsimp only at hv; omega)
    rw [hlift_get i] at hvi; rw [hlift_get j] at hvj
    exact hdisj (lift i) (lift j) hlift_ne v hvi hvj
  · rw [Transaction.isCrooked_iff_isCrookedPairs]
    have hmap : (T.paths.eraseIdx d.1).map (fun P => (P.first, P.last)) =
        (T.paths.map fun P => (P.first, P.last)).eraseIdx d0.1 :=
      list_map_eraseIdx _ _ _
    rw [hmap]; exact hd0.2

/-- Corollary of `[KTW, Lemma 3.2]`: for `r ≥ 4`, any crooked transaction `T` of order `≥ r`
contains a crooked sub-transaction `T'` of exact order `r`. -/
theorem ktw_lemma_3_2_reduce {S : Society} (hS : S.IsValid) {r : ℕ} (hr : 4 ≤ r)
    {T : Transaction} (hT : T.IsTransaction S) (hC : T.IsCrooked S.sites)
    (hle : r ≤ T.paths.length) :
    ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧
      T'.paths.length = r ∧ ∀ P ∈ T'.paths, P ∈ T.paths := by
  suffices h : ∀ k (T : Transaction), T.IsTransaction S → T.IsCrooked S.sites →
      T.paths.length = r + k →
      ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧
        T'.paths.length = r ∧ ∀ P ∈ T'.paths, P ∈ T.paths from
    h (T.paths.length - r) T hT hC (by omega)
  intro k
  induction k with
  | zero => intro T hT hC hlen; exact ⟨T, hT, hC, by omega, fun _ h => h⟩
  | succ k ih =>
    intro T hT hC hlen
    obtain ⟨d, hT1, hC1, hlen1⟩ := ktw_lemma_3_2 hS hT hC (by omega)
    obtain ⟨T', hT', hC', hlen', hsub'⟩ := ih ⟨T.paths.eraseIdx d.1⟩ hT1 hC1 (by omega)
    exact ⟨T', hT', hC', hlen', fun P hP => (List.eraseIdx_sublist T.paths d.1).subset (hsub' P hP)⟩

/-- Every nonempty crooked transaction has order at least `2`. -/
theorem crooked_order_ge_two {S : Society} {T : Transaction}
    (hT : T.IsTransaction S) (hC : T.IsCrooked S.sites) (hpos : 1 ≤ T.paths.length) :
    2 ≤ T.paths.length := by
  by_contra hlt
  have h1 : T.paths.length = 1 := by omega
  rcases List.length_eq_one_iff.mp h1 with ⟨P, hPeq⟩
  have hmem : P ∈ T.paths := by rw [hPeq]; exact List.mem_cons_self ..
  apply hC P hmem
  left
  intro z hz
  have hz' : z = P.first ∨ z = P.last := by
    simp [Transaction.ends, hPeq] at hz; exact hz
  rcases hz' with rfl | rfl
  · exact cyclicBetween_irrefl_left
  · exact cyclicBetween_irrefl_right

/-- Every nonempty crooked transaction contains two paths forming a crooked transaction of order `2`
(a cross). -/
theorem crooked_exists_cross {S : Society} (hS : S.IsValid) {T : Transaction}
    (hT : T.IsTransaction S) (hC : T.IsCrooked S.sites) (hpos : 1 ≤ T.paths.length) :
    ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧
      T'.paths.length = 2 ∧ ∀ P ∈ T'.paths, P ∈ T.paths := by
  have hm2 : 2 ≤ T.paths.length := crooked_order_ge_two hT hC hpos
  have hcp := hT.isCrookedPairing hC
  let pairs := T.paths.map fun P => (P.first, P.last)
  have hlen_map : pairs.length = T.paths.length := List.length_map _
  rcases crooked_banks_rotated hS.2.1 (by omega : 2 ≤ pairs.length) hcp with
    ⟨r, a, b, π, e, haΩ, hbΩ, _, ha_mono, hab_lt, hb_mono, hπ0, _, _, hmatch⟩
  let i₁ : Fin pairs.length := ⟨0, by omega⟩
  let i₂ : Fin pairs.length := π.symm ⟨pairs.length - 1, by omega⟩
  have hi12 : i₁ ≠ i₂ := fun heq => hπ0 (by rw [show (⟨0, by omega⟩ : Fin pairs.length) = i₁ from rfl, heq, π.apply_symm_apply])
  have hk12 : e.symm i₁ ≠ e.symm i₂ := fun h => hi12 (e.symm.injective h)
  let k₁ : Fin T.paths.length := ⟨(e.symm i₁).1, by have := (e.symm i₁).2; omega⟩
  let k₂ : Fin T.paths.length := ⟨(e.symm i₂).1, by have := (e.symm i₂).2; omega⟩
  have hk12' : k₁ ≠ k₂ := fun h => hk12 (Fin.ext (by have := congrArg Fin.val h; exact this))
  let T' : Transaction := ⟨[T.paths[k₁], T.paths[k₂]]⟩
  have hT'_tx : T'.IsTransaction S := by
    rcases hT with ⟨hpaths, hdisj, A, B, hA, hB, hAB_disj, hAB⟩
    refine ⟨fun P hP => ?_, ?_, A, B, hA, hB, hAB_disj, fun P hP => ?_⟩
    · simp only [T', List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> exact hpaths _ (List.getElem_mem _)
    · intro x y hxy v hvx hvy
      fin_cases x <;> fin_cases y
      · exact (hxy rfl).elim
      · exact hdisj k₁ k₂ hk12' v hvx hvy
      · exact hdisj k₂ k₁ hk12'.symm v hvx hvy
      · exact (hxy rfl).elim
    · simp only [T', List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> exact hAB _ (List.getElem_mem _)
  refine ⟨T', hT'_tx, ?_, rfl, fun P hP => ?_⟩
  · rw [Transaction.isCrooked_iff_isCrookedPairs]
    set Ω' := S.sites.rotate r
    let t := Ω'.idxOf (b ⟨0, by omega⟩)
    have ht_le : t ≤ S.sites.length := by
      have h1 := List.idxOf_lt_length_iff.mpr (hbΩ ⟨0, by omega⟩)
      rw [List.length_rotate] at h1; exact le_of_lt h1
    have hmk1 := hmatch (e.symm i₁)
    have hmk2 := hmatch (e.symm i₂)
    rw [Equiv.apply_symm_apply] at hmk1 hmk2
    have hpair1 : (T.paths[k₁].first = a i₁ ∧ T.paths[k₁].last = b (π i₁)) ∨
        (T.paths[k₁].first = b (π i₁) ∧ T.paths[k₁].last = a i₁) := by
      simpa [k₁, pairs] using hmk1
    have hpair2 : (T.paths[k₂].first = a i₂ ∧ T.paths[k₂].last = b ⟨pairs.length - 1, by omega⟩) ∨
        (T.paths[k₂].first = b ⟨pairs.length - 1, by omega⟩ ∧ T.paths[k₂].last = a i₂) := by
      have hπ2 : π i₂ = ⟨pairs.length - 1, by omega⟩ := π.apply_symm_apply _
      simpa [k₂, pairs, hπ2] using hmk2
    have ha_lt_t : ∀ u : Fin pairs.length, Ω'.idxOf (a u) < t := fun u => by
      by_cases hu : u = ⟨pairs.length - 1, by omega⟩
      · rw [hu]; exact hab_lt
      · exact lt_trans (ha_mono u ⟨pairs.length - 1, by omega⟩
          (Fin.mk_lt_mk.mpr (show u.1 < pairs.length - 1 by have := u.2; have h := Fin.val_ne_of_ne hu; dsimp only at h; omega))) hab_lt
    have hb_ge_t : ∀ v : Fin pairs.length, t ≤ Ω'.idxOf (b v) := fun v => by
      by_cases hv : v = ⟨0, by omega⟩
      · rw [hv]
      · exact le_of_lt (hb_mono ⟨0, by omega⟩ v
          (Fin.mk_lt_mk.mpr (show 0 < v.1 by have h := Fin.val_ne_of_ne hv; dsimp only at h; omega)))
    have ha12 : Ω'.idxOf (a i₁) < Ω'.idxOf (a i₂) :=
      ha_mono i₁ i₂ (Fin.mk_lt_mk.mpr (show i₁.1 < i₂.1 by have h := Fin.val_ne_of_ne hi12; dsimp only [i₁] at h ⊢; omega))
    have hb12 : Ω'.idxOf (b (π i₁)) < Ω'.idxOf (b ⟨pairs.length - 1, by omega⟩) :=
      hb_mono (π i₁) ⟨pairs.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (show (π i₁).1 < pairs.length - 1 by
        have hne : (π i₁).1 ≠ pairs.length - 1 := fun h => hπ0 (Fin.ext h)
        have := (π i₁).2; omega))
    have hcr_p := isCrookedPairing_of_split hS.2.1 (Ω' := Ω') rfl t ht_le hT'_tx.isTwoBankPairing.1
      (a i₁) (a i₂) (b (π i₁)) (b ⟨pairs.length - 1, by omega⟩)
      (by
        intro p hp
        simp only [T', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rcases hpair1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [h1, h2]; exact ⟨haΩ _, ha_lt_t _, hbΩ _, hb_ge_t _⟩
          · right; rw [h1, h2]; exact ⟨haΩ _, ha_lt_t _, hbΩ _, hb_ge_t _⟩
        · rcases hpair2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [h1, h2]; exact ⟨haΩ _, ha_lt_t _, hbΩ _, hb_ge_t _⟩
          · right; rw [h1, h2]; exact ⟨haΩ _, ha_lt_t _, hbΩ _, hb_ge_t _⟩)
      (by
        simp only [T', pairEnds, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
        rcases hpair1 with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inl h1.symm))
      (ha_lt_t _)
      (by
        intro u hu hlt
        have h1t := ha_lt_t i₁; have h2t := ha_lt_t i₂
        have hb1t := hb_ge_t (π i₁); have hb2t := hb_ge_t ⟨pairs.length - 1, by omega⟩
        rcases hpair1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hpair2 with ⟨h21, h22⟩ | ⟨h21, h22⟩ <;>
          (simp only [T', pairEnds, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
            h11, h12, h21, h22] at hu; rcases hu with rfl | rfl | rfl | rfl <;> omega))
      (by
        simp only [T', pairEnds, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
        rcases hpair2 with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact Or.inr (Or.inr (Or.inl h1.symm))
        · exact Or.inr (Or.inr (Or.inr h1.symm)))
      (ha_lt_t _)
      (by
        intro u hu hlt
        have h1t := ha_lt_t i₁; have h2t := ha_lt_t i₂
        have hb1t := hb_ge_t (π i₁); have hb2t := hb_ge_t ⟨pairs.length - 1, by omega⟩
        rcases hpair1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hpair2 with ⟨h21, h22⟩ | ⟨h21, h22⟩ <;>
          (simp only [T', pairEnds, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
            h11, h12, h21, h22] at hu; rcases hu with rfl | rfl | rfl | rfl <;> omega))
      (by
        simp only [T', pairEnds, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
        rcases hpair1 with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inl h1.symm)
      (hb_ge_t _)
      (by
        intro v hv hge
        have h1t := ha_lt_t i₁; have h2t := ha_lt_t i₂
        have hb1t := hb_ge_t (π i₁); have hb2t := hb_ge_t ⟨pairs.length - 1, by omega⟩
        rcases hpair1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hpair2 with ⟨h21, h22⟩ | ⟨h21, h22⟩ <;>
          (simp only [T', pairEnds, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
            h11, h12, h21, h22] at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega))
      (by
        simp only [T', pairEnds, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
        rcases hpair2 with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inr (Or.inr h1.symm))
        · exact Or.inr (Or.inr (Or.inl h1.symm)))
      (hb_ge_t _)
      (by
        intro v hv hge
        have h1t := ha_lt_t i₁; have h2t := ha_lt_t i₂
        have hb1t := hb_ge_t (π i₁); have hb2t := hb_ge_t ⟨pairs.length - 1, by omega⟩
        rcases hpair1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hpair2 with ⟨h21, h22⟩ | ⟨h21, h22⟩ <;>
          (simp only [T', pairEnds, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
            h11, h12, h21, h22] at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega))
      (by
        intro p hp heq
        simp only [T', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [Sym2.eq_iff] at heq
        rcases hp with rfl | rfl
        · dsimp only at heq
          rcases hpair1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at heq <;> rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · have := congrArg Ω'.idxOf e2; omega
          · have := congrArg Ω'.idxOf e1; have := ha_lt_t i₁; have := hb_ge_t ⟨pairs.length - 1, by omega⟩; omega
          · have := congrArg Ω'.idxOf e1; have := ha_lt_t i₁; have := hb_ge_t (π i₁); omega
          · have := congrArg Ω'.idxOf e1; omega
        · dsimp only at heq
          rcases hpair2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at heq <;> rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · have := congrArg Ω'.idxOf e1; omega
          · have := congrArg Ω'.idxOf e1; have := ha_lt_t i₂; have := hb_ge_t ⟨pairs.length - 1, by omega⟩; omega
          · have := congrArg Ω'.idxOf e1; have := ha_lt_t i₁; have := hb_ge_t ⟨pairs.length - 1, by omega⟩; omega
          · have := congrArg Ω'.idxOf e2; omega)
      (by
        intro p hp heq
        simp only [T', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [Sym2.eq_iff] at heq
        rcases hp with rfl | rfl
        · dsimp only at heq
          rcases hpair1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at heq <;> rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · have := congrArg Ω'.idxOf e1; omega
          · have := congrArg Ω'.idxOf e1; have := ha_lt_t i₁; have := hb_ge_t (π i₁); omega
          · have := congrArg Ω'.idxOf e1; have := ha_lt_t i₂; have := hb_ge_t (π i₁); omega
          · have := congrArg Ω'.idxOf e2; omega
        · dsimp only at heq
          rcases hpair2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at heq <;> rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · have := congrArg Ω'.idxOf e2; omega
          · have := congrArg Ω'.idxOf e1; have := ha_lt_t i₂; have := hb_ge_t (π i₁); omega
          · have := congrArg Ω'.idxOf e1; have := ha_lt_t i₂; have := hb_ge_t ⟨pairs.length - 1, by omega⟩; omega
          · have := congrArg Ω'.idxOf e1; omega)
    exact hcr_p.2
  · simp only [T', List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> exact List.getElem_mem _

end

/-! ## 3. `[KTW, Lemmas 3.4 & 3.5]` (Crooked exchange properties) -/

/-- Helper: `pairEnds (pairs.set i q)` is `Nodup` when `q` replaces one endpoint of `pairs[i]`
by a fresh vertex `w ∉ pairEnds pairs`. -/
private theorem pairEnds_set_nodup {pairs : List (ℕ × ℕ)} (hnd : (pairEnds pairs).Nodup)
    (i : Fin pairs.length) {w : ℕ} (hw : w ∉ pairEnds pairs) (keepFirst : Bool) :
    let q := if keepFirst then (pairs[i].1, w) else (w, pairs[i].2)
    (pairEnds (pairs.set i.1 q)).Nodup := by
  intro q
  have hmem_other : ∀ (j : Fin pairs.length), j ≠ i →
      pairs[j].1 ≠ pairs[i].1 ∧ pairs[j].1 ≠ pairs[i].2 ∧
      pairs[j].2 ≠ pairs[i].1 ∧ pairs[j].2 ≠ pairs[i].2 := by
    intro j hji
    have hpw := (List.nodup_flatMap.mp hnd).2
    rw [List.pairwise_iff_getElem] at hpw
    have hlt_step : ∀ (a b : Fin pairs.length), a.1 < b.1 →
        pairs[a].1 ≠ pairs[b].1 ∧ pairs[a].1 ≠ pairs[b].2 ∧
        pairs[a].2 ≠ pairs[b].1 ∧ pairs[a].2 ≠ pairs[b].2 := fun a b hab => by
      have hd := hpw a.1 b.1 a.2 b.2 hab
      exact ⟨fun h => hd (a := pairs[a].1) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inl h),
             fun h => hd (a := pairs[a].1) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr h),
             fun h => hd (a := pairs[a].2) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inl h),
             fun h => hd (a := pairs[a].2) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr h)⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
    · exact hlt_step j i hlt
    · have := hlt_step i j hgt
      exact ⟨this.1.symm, this.2.2.1.symm, this.2.1.symm, this.2.2.2.symm⟩
  have hne_w : ∀ p ∈ pairs, w ≠ p.1 ∧ w ≠ p.2 := fun p hp =>
    ⟨fun h => hw (mem_pairEnds_iff.mpr ⟨p, hp, Or.inl h⟩),
     fun h => hw (mem_pairEnds_iff.mpr ⟨p, hp, Or.inr h⟩)⟩
  have hnd_p := (List.nodup_flatMap.mp hnd).1
  have hpw_p := (List.nodup_flatMap.mp hnd).2
  rw [pairEnds, List.nodup_flatMap]
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
    have hj' : j < pairs.length := by simpa using hj
    by_cases hji : j = i.1
    · subst hji; rw [List.getElem_set_self]
      dsimp only [q]; split_ifs
      · simp [(hne_w _ (List.getElem_mem i.2)).1.symm]
      · simp [(hne_w _ (List.getElem_mem i.2)).2]
    · rw [List.getElem_set_ne (Ne.symm hji)]; exact hnd_p _ (List.getElem_mem hj')
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab x hxa hxb
    have ha' : a < pairs.length := by simpa using ha
    have hb' : b < pairs.length := by simpa using hb
    by_cases hai : a = i.1
    · subst hai
      have hbi : b ≠ i.1 := by omega
      rw [List.getElem_set_self] at hxa
      rw [List.getElem_set_ne (Ne.symm hbi)] at hxb
      have hd := hmem_other ⟨b, hb'⟩ (fun h => hbi (congrArg Fin.val h))
      have hw_b := hne_w _ (List.getElem_mem hb')
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
      dsimp only [q] at hxa
      split_ifs at hxa <;> rcases hxa with rfl | rfl <;> rcases hxb with h | h
      · exact hd.1 h.symm
      · exact hd.2.2.1 h.symm
      · exact hw_b.1 h
      · exact hw_b.2 h
      · exact hw_b.1 h
      · exact hw_b.2 h
      · exact hd.2.1 h.symm
      · exact hd.2.2.2 h.symm
    · by_cases hbi : b = i.1
      · subst hbi
        rw [List.getElem_set_ne (Ne.symm hai)] at hxa
        rw [List.getElem_set_self] at hxb
        have hd := hmem_other ⟨a, ha'⟩ (fun h => hai (congrArg Fin.val h))
        have hw_a := hne_w _ (List.getElem_mem ha')
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
        dsimp only [q] at hxb
        split_ifs at hxb <;> rcases hxa with rfl | rfl <;> rcases hxb with h | h
        · exact hd.1 h
        · exact hw_a.1 h.symm
        · exact hd.2.2.1 h
        · exact hw_a.2 h.symm
        · exact hw_a.1 h.symm
        · exact hd.2.1 h
        · exact hw_a.2 h.symm
        · exact hd.2.2.2 h
      · rw [List.getElem_set_ne (Ne.symm hai)] at hxa
        rw [List.getElem_set_ne (Ne.symm hbi)] at hxb
        rw [List.pairwise_iff_getElem] at hpw_p
        exact hpw_p a b ha' hb' hab hxa hxb

/-- Core classification of an obstructed single restriction on the `B`-side (`idx(b_0) < idx(w)`):
given rotated consecutive boundaries `a, b : Fin m → ℕ` (`m ≥ 2`), bijection `π` with `π 0 ≠ m - 1`
and `π (m - 1) ≠ 0`, an index `k : Fin m`, and a fresh society vertex `w ∈ Ω'` with
`idx(b_0) < idx(w)` and `w ∉ {a_i, b_j}`, if neither replacing `(a_k, b_{π k})` by `(a_k, w)` nor by
`(b_{π k}, w)` gives a crooked pairing, then `m ≥ 3` and EITHER:
* `k = 0 ∧ π 0 = 0 ∧ π (m - 1) = 1 ∧ π 1 = m - 1 ∧ idx(b_1) < idx(w) ∧ idx(w) < idx(b_{m-1})`, OR
* `k = m - 1 ∧ π (m - 1) = m - 1 ∧ π 0 = m - 2 ∧ π (m - 2) = 0 ∧ idx(b_0) < idx(w) ∧ idx(w) < idx(b_{m-2})`. -/
private theorem obstructed_b_side_classify {Ω : List ℕ} (hΩ : Ω.Nodup) {r m : ℕ} (hm : 2 ≤ m)
    (a b : Fin m → ℕ) (π : Equiv.Perm (Fin m))
    (haΩ : ∀ i, a i ∈ Ω.rotate r) (hbΩ : ∀ j, b j ∈ Ω.rotate r)
    (ha0 : (Ω.rotate r).idxOf (a ⟨0, by omega⟩) = 0)
    (ha_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (a j))
    (hab_lt : (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩) < (Ω.rotate r).idxOf (b ⟨0, by omega⟩))
    (hb_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (b i) < (Ω.rotate r).idxOf (b j))
    (hπ0 : π ⟨0, by omega⟩ ≠ ⟨m - 1, by omega⟩)
    (hπm : π ⟨m - 1, by omega⟩ ≠ ⟨0, by omega⟩)
    (k : Fin m) {w : ℕ} (hwΩ : w ∈ Ω.rotate r)
    (hw_notA : ∀ i, w ≠ a i) (hw_notB : ∀ j, w ≠ b j)
    (hw_gt : (Ω.rotate r).idxOf (b ⟨0, by omega⟩) < (Ω.rotate r).idxOf w)
    (hno1 : ¬ IsCrookedPairing Ω ((bijectionPairs a b π).set k.1 (a k, w)))
    (hno2 : ¬ IsCrookedPairing Ω ((bijectionPairs a b π).set k.1 (w, b (π k)))) :
    3 ≤ m ∧
    ((k.1 = 0 ∧ (π ⟨0, by omega⟩).1 = 0 ∧ (π ⟨m - 1, by omega⟩).1 = 1 ∧
        (π ⟨1, by omega⟩).1 = m - 1 ∧
        (Ω.rotate r).idxOf (b ⟨1, by omega⟩) < (Ω.rotate r).idxOf w ∧
        (Ω.rotate r).idxOf w < (Ω.rotate r).idxOf (b ⟨m - 1, by omega⟩)) ∨
     (k.1 = m - 1 ∧ (π ⟨m - 1, by omega⟩).1 = m - 1 ∧ (π ⟨0, by omega⟩).1 = m - 2 ∧
        (π ⟨m - 2, by omega⟩).1 = 0 ∧
        (Ω.rotate r).idxOf (b ⟨0, by omega⟩) < (Ω.rotate r).idxOf w ∧
        (Ω.rotate r).idxOf w < (Ω.rotate r).idxOf (b ⟨m - 2, by omega⟩))) := by
  set Ω' := Ω.rotate r
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hlenΩ' : Ω'.length = Ω.length := List.length_rotate Ω r
  let bp := bijectionPairs a b π
  have hbp_len : bp.length = m := by simp [bp, bijectionPairs]
  have hbp_get : ∀ i : Fin m, bp[i.1]'(by omega) = (a i, b (π i)) := fun i => by simp [bp, bijectionPairs]
  have ha_inj : Function.Injective a := fun u v h => by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact absurd (congrArg Ω'.idxOf h) (ne_of_lt (ha_mono u v hlt))
    · rfl
    · exact absurd (congrArg Ω'.idxOf h.symm) (ne_of_lt (ha_mono v u hgt))
  have hb_inj : Function.Injective b := fun u v h => by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact absurd (congrArg Ω'.idxOf h) (ne_of_lt (hb_mono u v hlt))
    · rfl
    · exact absurd (congrArg Ω'.idxOf h.symm) (ne_of_lt (hb_mono v u hgt))
  have ha_lt_b0 : ∀ i : Fin m, Ω'.idxOf (a i) < Ω'.idxOf (b ⟨0, by omega⟩) := fun i => by
    by_cases hi : i = ⟨m - 1, by omega⟩
    · rw [hi]; exact hab_lt
    · exact lt_trans (ha_mono i ⟨m - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (show i.1 < m - 1 by have := i.2; have h := Fin.val_ne_of_ne hi; dsimp only at h; omega))) hab_lt
  have hb_ge_b0 : ∀ j : Fin m, Ω'.idxOf (b ⟨0, by omega⟩) ≤ Ω'.idxOf (b j) := fun j => by
    by_cases hj : j = ⟨0, by omega⟩
    · rw [hj]
    · exact le_of_lt (hb_mono ⟨0, by omega⟩ j
        (Fin.mk_lt_mk.mpr (show 0 < j.1 by have h := Fin.val_ne_of_ne hj; dsimp only at h; omega)))
  have hab_ne : ∀ i j, a i ≠ b j := fun i j h => by
    have h1 := ha_lt_b0 i; have h2 := hb_ge_b0 j; rw [h] at h1; omega
  have hbp_nd : (pairEnds bp).Nodup := by
    rw [pairEnds, List.nodup_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; simp [hab_ne i (π i)]
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hxi hxj
      have hi' : i < m := by simpa [bp, bijectionPairs] using hi
      have hj' : j < m := by simpa [bp, bijectionPairs] using hj
      simp only [bp, bijectionPairs, List.getElem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with h | h
      · exact (Nat.ne_of_lt hij) (congrArg Fin.val (ha_inj h))
      · exact hab_ne _ _ h
      · exact hab_ne _ _ h.symm
      · exact (Nat.ne_of_lt hij) (congrArg Fin.val (π.injective (hb_inj h)))
  have hw_not_bp : w ∉ pairEnds bp := fun h => by
    rcases mem_pairEnds_iff.mp h with ⟨p, hp, h1 | h2⟩
    · rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; exact hw_notA i h1
    · rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; exact hw_notB (π i) h2
  have hnd1 : (pairEnds (bp.set k.1 (a k, w))).Nodup := by
    have h := pairEnds_set_nodup hbp_nd ⟨k.1, by omega⟩ hw_not_bp true
    simpa [hbp_get k] using h
  have hnd2 : (pairEnds (bp.set k.1 (w, b (π k)))).Nodup := by
    have h := pairEnds_set_nodup hbp_nd ⟨k.1, by omega⟩ hw_not_bp false
    simpa [hbp_get k] using h
  have hbp_len : bp.length = m := List.length_ofFn
  have hmem_set_iff : ∀ (q : ℕ × ℕ) (p : ℕ × ℕ), p ∈ bp.set k.1 q ↔
      p = q ∨ ∃ i : Fin m, i ≠ k ∧ p = (a i, b (π i)) := by
    intro q p; constructor
    · intro hp; rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      have hj' : j < m := by simpa [bp, bijectionPairs] using hj
      by_cases hjk : j = k.1
      · left; subst hjk; exact List.getElem_set_self _
      · right; refine ⟨⟨j, hj'⟩, fun h => hjk (congrArg Fin.val h), ?_⟩
        rw [List.getElem_set_ne (Ne.symm hjk)]; exact hbp_get ⟨j, hj'⟩
    · rintro (hp | ⟨i, hik, hp⟩)
      · have hmem : (bp.set k.1 q)[k.1]'(by rw [List.length_set, hbp_len]; exact k.2) ∈ bp.set k.1 q :=
          List.getElem_mem _
        rw [List.getElem_set_self] at hmem; rwa [hp]
      · have hmem : (bp.set k.1 q)[i.1]'(by rw [List.length_set, hbp_len]; exact i.2) ∈ bp.set k.1 q :=
          List.getElem_mem _
        rw [List.getElem_set_ne (by intro h; exact hik (Fin.ext h.symm)), hbp_get i] at hmem; rwa [hp]
  -- Step 1: Analyze `pairs1 := bp.set k (a k, w)` with split `t = idxOf (b 0)`.
  -- It has left boundary `A = {a 0, ..., a (m-1)}` (`lmin = a 0`, `lmax = a (m-1)`) and right
  -- boundary `B' = (B \ {b (π k)}) ∪ {w}`.
  -- Let `rmin` and `rmax` be the min and max of `B'` in `Ω'`.
  let t0 := Ω'.idxOf (b ⟨0, by omega⟩)
  have ht0_def : t0 = Ω'.idxOf (b ⟨0, by omega⟩) := rfl
  have ht0_le : t0 ≤ Ω.length := by
    have := List.idxOf_lt_length_iff.mpr (hbΩ ⟨0, by omega⟩); omega
  let rmin1 : ℕ := if (π k).1 ≠ 0 then b ⟨0, by omega⟩
    else if Ω'.idxOf w < Ω'.idxOf (b ⟨1, by omega⟩) then w else b ⟨1, by omega⟩
  let rmax1 : ℕ := if (π k).1 ≠ m - 1 then
      (if Ω'.idxOf (b ⟨m - 1, by omega⟩) < Ω'.idxOf w then w else b ⟨m - 1, by omega⟩)
    else (if Ω'.idxOf (b ⟨m - 2, by omega⟩) < Ω'.idxOf w then w else b ⟨m - 2, by omega⟩)
  -- Since `pairs1` is NOT crooked, one of the two gap pairs `(a 0, rmax1)` or `(a (m-1), rmin1)` MUST belong to `pairs1`!
  have h1_gap : (∃ p ∈ bp.set k.1 (a k, w), s(p.1, p.2) = s(a ⟨0, by omega⟩, rmax1)) ∨
      (∃ p ∈ bp.set k.1 (a k, w), s(p.1, p.2) = s(a ⟨m - 1, by omega⟩, rmin1)) := by
    by_contra hnot; push Not at hnot
    have ha_mem1 : ∀ i : Fin m, a i ∈ pairEnds (bp.set k.1 (a k, w)) := fun i => by
      by_cases hik : i = k
      · subst hik; exact mem_pairEnds_iff.mpr ⟨(a i, w), (hmem_set_iff _ _).mpr (Or.inl rfl), Or.inl rfl⟩
      · exact mem_pairEnds_iff.mpr ⟨(a i, b (π i)), (hmem_set_iff _ _).mpr (Or.inr ⟨i, hik, rfl⟩), Or.inl rfl⟩
    have hb_mem1 : ∀ j : Fin m, j ≠ π k → b j ∈ pairEnds (bp.set k.1 (a k, w)) := fun j hjk => by
      have hik : π.symm j ≠ k := fun h => hjk (by rw [← h, π.apply_symm_apply])
      have hmem := (hmem_set_iff (a k, w) (a (π.symm j), b j)).mpr
        (Or.inr ⟨π.symm j, hik, by rw [π.apply_symm_apply]⟩)
      exact mem_pairEnds_iff.mpr ⟨_, hmem, Or.inr rfl⟩
    have hw_mem1 : w ∈ pairEnds (bp.set k.1 (a k, w)) :=
      mem_pairEnds_iff.mpr ⟨(a k, w), (hmem_set_iff _ _).mpr (Or.inl rfl), Or.inr rfl⟩
    have hpe1 : ∀ z ∈ pairEnds (bp.set k.1 (a k, w)),
        (∃ i : Fin m, z = a i) ∨ z = w ∨ (∃ j : Fin m, j ≠ π k ∧ z = b j) := by
      intro z hz; rcases mem_pairEnds_iff.mp hz with ⟨p, hp, rfl | rfl⟩
      · rcases (hmem_set_iff _ _).mp hp with rfl | ⟨i, _, rfl⟩
        · exact Or.inl ⟨k, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
      · rcases (hmem_set_iff _ _).mp hp with rfl | ⟨i, hik, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨π i, fun h => hik (π.injective h), rfl⟩)
    apply hno1
    refine isCrookedPairing_of_split hΩ (Ω' := Ω') rfl t0 ht0_le hnd1
      (a ⟨0, by omega⟩) (a ⟨m - 1, by omega⟩) rmin1 rmax1
      (fun p hp => by
        rcases (hmem_set_iff _ _).mp hp with rfl | ⟨i, _, rfl⟩
        · left; exact ⟨haΩ k, ha_lt_b0 k, hwΩ, le_of_lt hw_gt⟩
        · left; exact ⟨haΩ i, ha_lt_b0 i, hbΩ (π i), hb_ge_b0 (π i)⟩)
      (ha_mem1 ⟨0, by omega⟩) (ha_lt_b0 _)
      (fun u hu hlt => by
        rcases hpe1 u hu with ⟨i, rfl⟩ | rfl | ⟨j, _, rfl⟩
        · by_cases hi : i = ⟨0, by omega⟩
          · rw [hi]
          · exact le_of_lt (ha_mono ⟨0, by omega⟩ i (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne hi; dsimp only at hne_v ⊢; omega)))
        · omega
        · have := hb_ge_b0 j; omega)
      (ha_mem1 ⟨m - 1, by omega⟩) (ha_lt_b0 _)
      (fun u hu hlt => by
        rcases hpe1 u hu with ⟨i, rfl⟩ | rfl | ⟨j, _, rfl⟩
        · by_cases hi : i = ⟨m - 1, by omega⟩
          · rw [hi]
          · exact le_of_lt (ha_mono i ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := i.2; have hne_v := Fin.val_ne_of_ne hi; dsimp only at hne_v ⊢; omega)))
        · omega
        · have := hb_ge_b0 j; omega)
      (by
        dsimp only [rmin1]; split_ifs with h0 h1
        · exact hb_mem1 ⟨0, by omega⟩ (fun hc => h0 (congrArg Fin.val hc).symm)
        · exact hw_mem1
        · exact hb_mem1 ⟨1, by omega⟩ (fun hc => by have := congrArg Fin.val hc; dsimp only at this; omega))
      (by
        dsimp only [rmin1]; split_ifs
        · exact le_refl _
        · exact le_of_lt hw_gt
        · exact hb_ge_b0 _)
      (fun v hv hge => by
        rcases hpe1 v hv with ⟨i, rfl⟩ | rfl | ⟨j, hjk, rfl⟩
        · have := ha_lt_b0 i; omega
        · dsimp only [rmin1]; split_ifs with h0 h1
          · exact le_of_lt hw_gt
          · exact le_refl _
          · omega
        · dsimp only [rmin1]; split_ifs with h0 h1
          · exact hb_ge_b0 j
          · have hj1 : 1 ≤ j.1 := by
              have hne : j.1 ≠ 0 := fun hj0 => hjk (Fin.ext (by omega))
              omega
            by_cases hj_eq : j = ⟨1, by omega⟩
            · rw [hj_eq]; exact le_of_lt h1
            · exact le_of_lt (lt_trans h1 (hb_mono ⟨1, by omega⟩ j (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne hj_eq; dsimp only at hne_v ⊢; omega))))
          · have hj1 : 1 ≤ j.1 := by
              have hne : j.1 ≠ 0 := fun hj0 => hjk (Fin.ext (by omega))
              omega
            by_cases hj_eq : j = ⟨1, by omega⟩
            · rw [hj_eq]
            · exact le_of_lt (hb_mono ⟨1, by omega⟩ j (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne hj_eq; dsimp only at hne_v ⊢; omega))))
      (by
        dsimp only [rmax1]; split_ifs with h1 h2 h3
        · exact hw_mem1
        · exact hb_mem1 ⟨m - 1, by omega⟩ (fun hc => h1 (congrArg Fin.val hc).symm)
        · exact hw_mem1
        · exact hb_mem1 ⟨m - 2, by omega⟩ (fun hc => by have := congrArg Fin.val hc; dsimp only at this; omega))
      (by
        dsimp only [rmax1]; split_ifs
        · exact le_of_lt hw_gt
        · exact hb_ge_b0 _
        · exact le_of_lt hw_gt
        · exact hb_ge_b0 _)
      (fun v hv hge => by
        rcases hpe1 v hv with ⟨i, rfl⟩ | rfl | ⟨j, hjk, rfl⟩
        · have := ha_lt_b0 i; omega
        · dsimp only [rmax1]; split_ifs <;> omega
        · dsimp only [rmax1]; split_ifs with h1 h2 h3
          · by_cases hje : j = ⟨m - 1, by omega⟩
            · rw [hje]; exact le_of_lt h2
            · exact le_of_lt (lt_trans (hb_mono j ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; have hne_v := Fin.val_ne_of_ne hje; dsimp only at hne_v ⊢; omega))) h2)
          · by_cases hje : j = ⟨m - 1, by omega⟩
            · rw [hje]
            · exact le_of_lt (hb_mono j ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; have hne_v := Fin.val_ne_of_ne hje; dsimp only at hne_v ⊢; omega)))
          · have hjle : j.1 ≤ m - 2 := by
              have hne : j.1 ≠ m - 1 := fun hjm => hjk (Fin.ext (by omega))
              have := j.2; omega
            by_cases hje : j = ⟨m - 2, by omega⟩
            · rw [hje]; exact le_of_lt h3
            · exact le_of_lt (lt_trans (hb_mono j ⟨m - 2, by omega⟩ (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne hje; dsimp only at hne_v ⊢; omega))) h3)
          · have hjle : j.1 ≤ m - 2 := by
              have hne : j.1 ≠ m - 1 := fun hjm => hjk (Fin.ext (by omega))
              have := j.2; omega
            by_cases hje : j = ⟨m - 2, by omega⟩
            · rw [hje]
            · exact le_of_lt (hb_mono j ⟨m - 2, by omega⟩ (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne hje; dsimp only at hne_v ⊢; omega))))
      hnot.1 hnot.2
  -- Step 2: Analyze the two cases of `h1_gap` and test `pairs2 := bp.set k (w, b (π k))`!
  rcases h1_gap with ⟨p, hp, hpeq⟩ | ⟨p, hp, hpeq⟩
  · -- Case (β): `p ∈ pairs1` equals `s(a 0, rmax1)`.
    rw [Sym2.eq_iff] at hpeq
    rcases (hmem_set_iff _ _).mp hp with rfl | ⟨i, hik, rfl⟩
    · -- Subcase (β1): `p = (a k, w)`, so `k = 0` and `rmax1 = w`.
      have hk0 : k = ⟨0, by omega⟩ := by
        rcases hpeq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha_inj h1
        · exact (hw_notA _ h2).elim
      have hrmax_w : rmax1 = w := by
        rcases hpeq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm
        · exact (hw_notA _ h2).elim
      have hπk_ne : (π k).1 ≠ m - 1 := fun h => hπ0 (hk0 ▸ Fin.ext h)
      have hw_gt_bm : Ω'.idxOf (b ⟨m - 1, by omega⟩) < Ω'.idxOf w := by
        dsimp only [rmax1] at hrmax_w
        simp only [hπk_ne, ne_eq, not_false_eq_true, ↓reduceIte] at hrmax_w
        split_ifs at hrmax_w with hlt
        · exact hlt
        · exact (hw_notB _ hrmax_w.symm).elim
      -- Show `pairs2 = bp.set 0 (w, b (π 0))` IS crooked, contradiction!
      -- Rotate `Ω'` by `d := Ω'.idxOf w` so `w` is at index 0, `a 1..a (m-1)` are `< t2`, `b 0..b (m-1)` are `≥ t2`!
      exfalso; apply hno2
      let d := Ω'.idxOf w
      have hd_def : d = Ω'.idxOf w := rfl
      have hd_lt : d < Ω'.length := List.idxOf_lt_length_iff.mpr hwΩ
      let Ω2 := Ω.rotate (r + d)
      have hΩ2_eq : Ω2 = Ω'.rotate d := by rw [List.rotate_rotate]
      have hidx2 : ∀ z ∈ Ω', Ω2.idxOf z = if d ≤ Ω'.idxOf z then Ω'.idxOf z - d else Ω'.idxOf z + Ω'.length - d := by
        intro z hz
        rw [hΩ2_eq, CyclicSublist.idxOf_rotate hΩ' d hz, Nat.mod_eq_of_lt hd_lt]
        have hzi := List.idxOf_lt_length_iff.mpr hz
        split_ifs with hle
        · have h1 : Ω'.idxOf z + (Ω'.length - d) = (Ω'.idxOf z - d) + Ω'.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have h1 : Ω'.idxOf z + (Ω'.length - d) = Ω'.idxOf z + Ω'.length - d := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hw2 : Ω2.idxOf w = 0 := by rw [hidx2 w hwΩ]; simp [d]
      have ha2 : ∀ i : Fin m, Ω2.idxOf (a i) = Ω'.idxOf (a i) + Ω'.length - d := fun i => by
        rw [hidx2 (a i) (haΩ i)]
        have := ha_lt_b0 i; simp only [show ¬ d ≤ Ω'.idxOf (a i) by omega, ↓reduceIte]
      have hb2 : ∀ j : Fin m, Ω2.idxOf (b j) = Ω'.idxOf (b j) + Ω'.length - d := fun j => by
        rw [hidx2 (b j) (hbΩ j)]
        have hle : Ω'.idxOf (b j) ≤ Ω'.idxOf (b ⟨m - 1, by omega⟩) := by
          by_cases hj : j = ⟨m - 1, by omega⟩
          · rw [hj]
          · exact le_of_lt (hb_mono j ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; have hne_v := Fin.val_ne_of_ne hj; dsimp only at hne_v ⊢; omega)))
        simp only [show ¬ d ≤ Ω'.idxOf (b j) by omega, ↓reduceIte]
      let t2 := Ω2.idxOf (b ⟨0, by omega⟩)
      have ht2_def : t2 = Ω2.idxOf (b ⟨0, by omega⟩) := rfl
      have ht2_le : t2 ≤ Ω.length := by
        have := List.idxOf_lt_length_iff.mpr (show b ⟨0, by omega⟩ ∈ Ω2 from (by rw [hΩ2_eq]; exact List.mem_rotate.mpr (hbΩ _)))
        rw [List.length_rotate] at this; omega
      have hpe2 : ∀ z ∈ pairEnds (bp.set k.1 (w, b (π k))),
          z = w ∨ (∃ i : Fin m, i ≠ k ∧ z = a i) ∨ (∃ j : Fin m, z = b j) := by
        intro z hz; rcases mem_pairEnds_iff.mp hz with ⟨p', hp', rfl | rfl⟩
        · rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨i, hik', rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨i, hik', rfl⟩)
        · rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨i, _, rfl⟩
          · exact Or.inr (Or.inr ⟨π k, rfl⟩)
          · exact Or.inr (Or.inr ⟨π i, rfl⟩)
      have hmem_b2 : ∀ j : Fin m, b j ∈ pairEnds (bp.set k.1 (w, b (π k))) := fun j => by
        by_cases hj : j = π k
        · subst hj; exact mem_pairEnds_iff.mpr ⟨(w, b (π k)), (hmem_set_iff _ _).mpr (Or.inl rfl), Or.inr rfl⟩
        · have hik' : π.symm j ≠ k := fun h => hj (by rw [← h, π.apply_symm_apply])
          exact mem_pairEnds_iff.mpr ⟨(a (π.symm j), b j),
            (hmem_set_iff _ _).mpr (Or.inr ⟨π.symm j, hik', by rw [π.apply_symm_apply]⟩), Or.inr rfl⟩
      have hmem_am2 : a ⟨m - 1, by omega⟩ ∈ pairEnds (bp.set k.1 (w, b (π k))) := by
        have hne : (⟨m - 1, by omega⟩ : Fin m) ≠ k := fun h => by rw [hk0] at h; have := congrArg Fin.val h; dsimp only at this; omega
        exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 1, by omega⟩, b (π ⟨m - 1, by omega⟩)),
          (hmem_set_iff _ _).mpr (Or.inr ⟨_, hne, rfl⟩), Or.inl rfl⟩
      have hw_mem2 : w ∈ pairEnds (bp.set k.1 (w, b (π k))) :=
        mem_pairEnds_iff.mpr ⟨(w, b (π k)), (hmem_set_iff _ _).mpr (Or.inl rfl), Or.inl rfl⟩
      refine isCrookedPairing_of_split hΩ (Ω' := Ω2) rfl t2 ht2_le hnd2
        w (a ⟨m - 1, by omega⟩) (b ⟨0, by omega⟩) (b ⟨m - 1, by omega⟩)
        (fun p' hp' => by
          rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨i, _, rfl⟩
          · left; refine ⟨(by rw [hΩ2_eq]; exact List.mem_rotate.mpr hwΩ), ?_, (by rw [hΩ2_eq]; exact List.mem_rotate.mpr (hbΩ _)), ?_⟩
            · rw [hw2]; dsimp only [t2]; rw [hb2]; omega
            · dsimp only [t2]; rw [hb2, hb2]; have := hb_ge_b0 (π k); omega
          · left; refine ⟨(by rw [hΩ2_eq]; exact List.mem_rotate.mpr (haΩ i)), ?_, (by rw [hΩ2_eq]; exact List.mem_rotate.mpr (hbΩ _)), ?_⟩
            · dsimp only [t2]; rw [ha2, hb2]; have := ha_lt_b0 i; omega
            · dsimp only [t2]; rw [hb2, hb2]; have := hb_ge_b0 (π i); omega)
        hw_mem2 (by rw [hw2]; dsimp only [t2]; rw [hb2]; omega)
        (fun _ _ _ => by rw [hw2]; exact Nat.zero_le _)
        hmem_am2 (by dsimp only [t2]; rw [ha2, hb2]; omega)
        (fun u hu hlt => by
          rcases hpe2 u hu with rfl | ⟨i, _, rfl⟩ | ⟨j, rfl⟩
          · rw [hw2]; exact Nat.zero_le _
          · rw [ha2, ha2]
            by_cases hi : i = ⟨m - 1, by omega⟩
            · rw [hi]
            · have := ha_mono i ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := i.2; have hne_v := Fin.val_ne_of_ne hi; dsimp only at hne_v ⊢; omega)); omega
          · dsimp only [t2] at hlt; rw [hb2, hb2] at hlt; have := hb_ge_b0 j; omega)
        (hmem_b2 ⟨0, by omega⟩) (le_refl _)
        (fun v hv hge => by
          rcases hpe2 v hv with rfl | ⟨i, _, rfl⟩ | ⟨j, rfl⟩
          · rw [hw2] at hge; dsimp only [t2] at hge; rw [hb2] at hge; omega
          · dsimp only [t2] at hge; rw [ha2, hb2] at hge; have := ha_lt_b0 i; omega
          · rw [hb2, hb2]; have := hb_ge_b0 j; omega)
        (hmem_b2 ⟨m - 1, by omega⟩) (by dsimp only [t2]; rw [hb2, hb2]; have := hb_ge_b0 ⟨m - 1, by omega⟩; omega)
        (fun v hv hge => by
          rcases hpe2 v hv with rfl | ⟨i, _, rfl⟩ | ⟨j, rfl⟩
          · rw [hw2] at hge; dsimp only [t2] at hge; rw [hb2] at hge; omega
          · dsimp only [t2] at hge; rw [ha2, hb2] at hge; have := ha_lt_b0 i; omega
          · rw [hb2, hb2]
            by_cases hj : j = ⟨m - 1, by omega⟩
            · rw [hj]
            · have := hb_mono j ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; have hne_v := Fin.val_ne_of_ne hj; dsimp only at hne_v ⊢; omega)); omega)
        (fun p' hp' heq => by
          rw [Sym2.eq_iff] at heq
          rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨i, _, rfl⟩
          · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hπk_ne (congrArg Fin.val (hb_inj h2))
            · exact hw_notB _ h1
          · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hw_notA _ h1.symm
            · exact hw_notB _ h2.symm)
        (fun p' hp' heq => by
          rw [Sym2.eq_iff] at heq
          rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨i, _, rfl⟩
          · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hw_notA _ h1
            · exact hw_notB _ h1
          · rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact hπm (by rw [← ha_inj h1]; exact hb_inj h2)
            · exact hab_ne _ _ h1)
    · -- Subcase (β2): `p = (a i, b (π i))` (`i ≠ k`) equals `s(a 0, rmax1)`!
      have hi0 : i = ⟨0, by omega⟩ := by
        rcases hpeq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha_inj h1
        · exact (hab_ne _ _ h2.symm).elim
      have hrmax_eq : rmax1 = b (π ⟨0, by omega⟩) := by
        rcases hpeq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hi0 ▸ h2.symm
        · exact (hab_ne _ _ h2.symm).elim
      -- Since `π 0 ≠ m - 1`, `rmax1 = b (π 0)` forces `(π k).1 = m - 1`, `w < b (m - 2)`, and `π 0 = m - 2`!
      have hπk_m : (π k).1 = m - 1 := by
        by_contra hne
        dsimp only [rmax1] at hrmax_eq; simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hrmax_eq
        split_ifs at hrmax_eq
        · exact hw_notB _ hrmax_eq
        · exact hπ0 (hb_inj hrmax_eq.symm)
      have hw_lt_bm2 : Ω'.idxOf w < Ω'.idxOf (b ⟨m - 2, by omega⟩) := by
        dsimp only [rmax1] at hrmax_eq; simp only [hπk_m, ne_eq, not_true_eq_false, ↓reduceIte] at hrmax_eq
        split_ifs at hrmax_eq with hgt
        · exact (hw_notB _ hrmax_eq).elim
        · by_contra hge
          have heq : Ω'.idxOf w = Ω'.idxOf (b ⟨m - 2, by omega⟩) := by omega
          exact hw_notB ⟨m - 2, by omega⟩ (eq_of_idxOf_eq hwΩ (hbΩ ⟨m - 2, by omega⟩) heq)
      have hπ0_m2 : (π ⟨0, by omega⟩).1 = m - 2 := by
        dsimp only [rmax1] at hrmax_eq
        simp only [hπk_m, ne_eq, not_true_eq_false, ↓reduceIte,
          show ¬ Ω'.idxOf (b ⟨m - 2, by omega⟩) < Ω'.idxOf w by omega] at hrmax_eq
        exact (congrArg Fin.val (hb_inj hrmax_eq)).symm
      have hm3 : 3 ≤ m := by
        by_contra hlt; have hm2 : m = 2 := by omega
        have hb_eq : b ⟨0, by omega⟩ = b ⟨m - 2, by omega⟩ := congrArg b (Fin.ext (show (0 : ℕ) = m - 2 by omega))
        rw [← hb_eq] at hw_lt_bm2; omega
      -- Now test `pairs2 = bp.set k (w, b (m - 1))` rotated to start at `b (m - 1)`!
      -- Left boundary = `{b (m - 1)} ∪ (A \ {a k})`, Right boundary = `(B \ {b (m - 1)}) ∪ {w}`
      -- (`rmin = b 0`, `rmax = b (m - 2)`).
      -- Since `pairs2` is NOT crooked, the ONLY possible gap pair is `(max (A \ {a k}), b 0)`!
      -- Since `π (m - 1) ≠ 0`, `max (A \ {a k})` CANNOT be `a (m - 1)`, so `k = m - 1` and `π (m - 2) = 0`!
      have hk_m : k.1 = m - 1 ∧ (π ⟨m - 2, by omega⟩).1 = 0 := by
        by_contra hnot_km
        apply hno2
        let d := Ω'.idxOf (b ⟨m - 1, by omega⟩)
        have hd_def : d = Ω'.idxOf (b ⟨m - 1, by omega⟩) := rfl
        have hd_lt : d < Ω'.length := List.idxOf_lt_length_iff.mpr (hbΩ _)
        let Ω2 := Ω.rotate (r + d)
        have hΩ2_eq : Ω2 = Ω'.rotate d := by rw [List.rotate_rotate]
        have hidx2 : ∀ z ∈ Ω', Ω2.idxOf z = if d ≤ Ω'.idxOf z then Ω'.idxOf z - d else Ω'.idxOf z + Ω'.length - d := by
          intro z hz
          rw [hΩ2_eq, CyclicSublist.idxOf_rotate hΩ' d hz, Nat.mod_eq_of_lt hd_lt]
          have hzi := List.idxOf_lt_length_iff.mpr hz
          split_ifs with hle
          · have h1 : Ω'.idxOf z + (Ω'.length - d) = (Ω'.idxOf z - d) + Ω'.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have h1 : Ω'.idxOf z + (Ω'.length - d) = Ω'.idxOf z + Ω'.length - d := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
        have hbm_lt : ∀ j : Fin m, j.1 < m - 1 → Ω'.idxOf (b j) < d := fun j hj =>
          hb_mono j ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr hj)
        have hbm2 : Ω2.idxOf (b ⟨m - 1, by omega⟩) = 0 := by rw [hidx2 _ (hbΩ _)]; simp [d]
        have ha2 : ∀ u : Fin m, Ω2.idxOf (a u) = Ω'.idxOf (a u) + Ω'.length - d := fun u => by
          rw [hidx2 _ (haΩ u)]
          have h1 := ha_lt_b0 u; have h2 := hbm_lt ⟨0, by omega⟩ (show 0 < m - 1 by omega)
          simp only [show ¬ d ≤ Ω'.idxOf (a u) by omega, ↓reduceIte]
        have hb2 : ∀ j : Fin m, j.1 < m - 1 → Ω2.idxOf (b j) = Ω'.idxOf (b j) + Ω'.length - d := fun j hj => by
          rw [hidx2 _ (hbΩ j)]
          have h1 := hbm_lt j hj; simp only [show ¬ d ≤ Ω'.idxOf (b j) by omega, ↓reduceIte]
        have hb0_2 : Ω2.idxOf (b ⟨0, by omega⟩) = Ω'.idxOf (b ⟨0, by omega⟩) + Ω'.length - d :=
          hb2 ⟨0, by omega⟩ (show 0 < m - 1 by omega)
        have hbm2_2 : Ω2.idxOf (b ⟨m - 2, by omega⟩) = Ω'.idxOf (b ⟨m - 2, by omega⟩) + Ω'.length - d :=
          hb2 ⟨m - 2, by omega⟩ (show m - 2 < m - 1 by omega)
        have hw2 : Ω2.idxOf w = Ω'.idxOf w + Ω'.length - d := by
          rw [hidx2 _ hwΩ]
          have h1 := hbm_lt ⟨m - 2, by omega⟩ (show m - 2 < m - 1 by omega)
          simp only [show ¬ d ≤ Ω'.idxOf w by omega, ↓reduceIte]
        let t2 := Ω2.idxOf (b ⟨0, by omega⟩)
        have ht2_def : t2 = Ω2.idxOf (b ⟨0, by omega⟩) := rfl
        have ht2_le : t2 ≤ Ω.length := by
          have := List.idxOf_lt_length_iff.mpr (show b ⟨0, by omega⟩ ∈ Ω2 from (by rw [hΩ2_eq]; exact List.mem_rotate.mpr (hbΩ _)))
          rw [List.length_rotate] at this; omega
        let lmax2 : Fin m := if k.1 = m - 1 then ⟨m - 2, by omega⟩ else ⟨m - 1, by omega⟩
        have hlmax2_ne : lmax2 ≠ k := by
          dsimp only [lmax2]; split_ifs with hkm <;> intro hc <;>
            (have := congrArg Fin.val hc; dsimp only at this; omega)
        have hπ_lmax_ne0 : π lmax2 ≠ ⟨0, by omega⟩ := by
          dsimp only [lmax2]; split_ifs with hkm
          · intro hc; exact hnot_km ⟨hkm, congrArg Fin.val hc⟩
          · exact hπm
        have hpe2 : ∀ z ∈ pairEnds (bp.set k.1 (w, b (π k))),
            z = b ⟨m - 1, by omega⟩ ∨ z = w ∨
            (∃ u : Fin m, u ≠ k ∧ z = a u) ∨ (∃ j : Fin m, j.1 < m - 1 ∧ z = b j) := by
          intro z hz; rcases mem_pairEnds_iff.mp hz with ⟨p', hp', rfl | rfl⟩
          · rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨u, huk, rfl⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl ⟨u, huk, rfl⟩))
          · rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨u, huk, rfl⟩
            · exact Or.inl (congrArg b (Fin.ext hπk_m))
            · have hlt : (π u).1 < m - 1 := by
                have hne : π u ≠ π k := fun h => huk (π.injective h)
                have hne' : (π u).1 ≠ m - 1 := fun h => hne (Fin.ext (by omega))
                have := (π u).2; omega
              exact Or.inr (Or.inr (Or.inr ⟨π u, hlt, rfl⟩))
        have hbm_mem2 : b ⟨m - 1, by omega⟩ ∈ pairEnds (bp.set k.1 (w, b (π k))) := by
          have heq : b (π k) = b ⟨m - 1, by omega⟩ := by congr 1; exact Fin.ext hπk_m
          exact heq ▸ mem_pairEnds_iff.mpr ⟨(w, b (π k)), (hmem_set_iff _ _).mpr (Or.inl rfl), Or.inr rfl⟩
        have hb_mem2 : ∀ j : Fin m, j.1 < m - 1 → b j ∈ pairEnds (bp.set k.1 (w, b (π k))) := fun j hj => by
          have hik' : π.symm j ≠ k := fun h => by
            have := congrArg (fun x => (π x).1) h; simp [hπk_m] at this; omega
          exact mem_pairEnds_iff.mpr ⟨(a (π.symm j), b j),
            (hmem_set_iff _ _).mpr (Or.inr ⟨π.symm j, hik', by rw [π.apply_symm_apply]⟩), Or.inr rfl⟩
        have hlmax_mem2 : a lmax2 ∈ pairEnds (bp.set k.1 (w, b (π k))) :=
          mem_pairEnds_iff.mpr ⟨(a lmax2, b (π lmax2)),
            (hmem_set_iff _ _).mpr (Or.inr ⟨lmax2, hlmax2_ne, rfl⟩), Or.inl rfl⟩
        refine isCrookedPairing_of_split hΩ (Ω' := Ω2) rfl t2 ht2_le hnd2
          (b ⟨m - 1, by omega⟩) (a lmax2) (b ⟨0, by omega⟩) (b ⟨m - 2, by omega⟩)
          (fun p' hp' => by
            rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨u, huk, rfl⟩
            · right
              have heq : b (π k) = b ⟨m - 1, by omega⟩ := by congr 1; exact Fin.ext hπk_m
              refine ⟨(by rw [hΩ2_eq]; exact List.mem_rotate.mpr (hbΩ _)), ?_, (by rw [hΩ2_eq]; exact List.mem_rotate.mpr hwΩ), ?_⟩
              · rw [heq, hbm2]; dsimp only [t2]; rw [hb0_2]; omega
              · dsimp only [t2]; rw [hw2, hb0_2]; omega
            · left
              have hlt : (π u).1 < m - 1 := by
                have hne : π u ≠ π k := fun h => huk (π.injective h)
                have hne' : (π u).1 ≠ m - 1 := fun h => hne (Fin.ext (by omega))
                have := (π u).2; omega
              refine ⟨(by rw [hΩ2_eq]; exact List.mem_rotate.mpr (haΩ u)), ?_, (by rw [hΩ2_eq]; exact List.mem_rotate.mpr (hbΩ _)), ?_⟩
              · dsimp only [t2]; rw [ha2, hb0_2]; have := ha_lt_b0 u; omega
              · dsimp only [t2]; rw [hb2 _ hlt, hb0_2]; have := hb_ge_b0 (π u); omega)
          hbm_mem2 (by rw [hbm2]; dsimp only [t2]; rw [hb0_2]; omega)
          (fun _ _ _ => by rw [hbm2]; exact Nat.zero_le _)
          hlmax_mem2 (by dsimp only [t2]; rw [ha2, hb0_2]; have := ha_lt_b0 lmax2; omega)
          (fun z hz hlt => by
            rcases hpe2 z hz with rfl | rfl | ⟨u, huk, rfl⟩ | ⟨j, hj, rfl⟩
            · rw [hbm2]; exact Nat.zero_le _
            · dsimp only [t2] at hlt; rw [hw2, hb0_2] at hlt; omega
            · rw [ha2, ha2]
              have hule : u.1 ≤ lmax2.1 := by
                dsimp only [lmax2]; split_ifs with hkm
                · have hne : u.1 ≠ m - 1 := fun h => huk (Fin.ext (by omega))
                  have := u.2; dsimp only; omega
                · have := u.2; dsimp only; omega
              by_cases hu : u = lmax2
              · rw [hu]
              · have := ha_mono u lmax2 (Fin.mk_lt_mk.mpr (show u.1 < lmax2.1 by have hne_v := Fin.val_ne_of_ne hu; omega)); omega
            · dsimp only [t2] at hlt; rw [hb2 _ hj, hb0_2] at hlt; have := hb_ge_b0 j; omega)
          (hb_mem2 ⟨0, by omega⟩ (show 0 < m - 1 by omega)) (le_refl _)
          (fun z hz hge => by
            rcases hpe2 z hz with rfl | rfl | ⟨u, _, rfl⟩ | ⟨j, hj, rfl⟩
            · rw [hbm2] at hge; dsimp only [t2] at hge; rw [hb0_2] at hge; omega
            · rw [hw2, hb0_2]; omega
            · dsimp only [t2] at hge; rw [ha2, hb0_2] at hge; have := ha_lt_b0 u; omega
            · rw [hb2 _ hj, hb0_2]; have := hb_ge_b0 j; omega)
          (hb_mem2 ⟨m - 2, by omega⟩ (show m - 2 < m - 1 by omega))
          (by dsimp only [t2]; rw [hbm2_2, hb0_2]; have := hb_ge_b0 ⟨m - 2, by omega⟩; omega)
          (fun z hz hge => by
            rcases hpe2 z hz with rfl | rfl | ⟨u, _, rfl⟩ | ⟨j, hj, rfl⟩
            · rw [hbm2] at hge; dsimp only [t2] at hge; rw [hb0_2] at hge; omega
            · rw [hw2, hbm2_2]; omega
            · dsimp only [t2] at hge; rw [ha2, hb0_2] at hge; have := ha_lt_b0 u; omega
            · rw [hb2 _ hj, hbm2_2]
              by_cases hje : j = ⟨m - 2, by omega⟩
              · rw [hje]
              · have := hb_mono j ⟨m - 2, by omega⟩ (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne hje; dsimp only at hne_v ⊢; omega)); omega)
          (fun p' hp' heq => by
            rw [Sym2.eq_iff] at heq
            rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨u, huk, rfl⟩
            · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hw_notB _ h1
              · exact hw_notB _ h1
            · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hab_ne _ _ h1
              · exact hab_ne _ _ h1)
          (fun p' hp' heq => by
            rw [Sym2.eq_iff] at heq
            rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨u, _, rfl⟩
            · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hw_notA _ h1
              · exact hw_notB _ h1
            · rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
              · exact hπ_lmax_ne0 (by rw [← ha_inj h1]; exact hb_inj h2)
              · exact hab_ne _ _ h1)
      have hπm_m : (π ⟨m - 1, by omega⟩).1 = m - 1 := by
        have hk_eq : k = ⟨m - 1, by omega⟩ := Fin.ext hk_m.1
        rwa [hk_eq] at hπk_m
      exact ⟨hm3, Or.inr ⟨hk_m.1, hπm_m, hπ0_m2, hk_m.2, hw_gt, hw_lt_bm2⟩⟩
  · -- Case (α): `p ∈ pairs1` equals `s(a (m - 1), rmin1)`.
    rw [Sym2.eq_iff] at hpeq
    rcases (hmem_set_iff _ _).mp hp with rfl | ⟨i, hik, rfl⟩
    · -- Subcase (α1): `p = (a k, w)`, so `k = m - 1` and `rmin1 = w` → forces `π (m - 1) = 0`, contradiction!
      exfalso
      have hkm : k = ⟨m - 1, by omega⟩ := by
        rcases hpeq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha_inj h1
        · exact (hw_notA _ h2).elim
      have hrmin_w : rmin1 = w := by
        rcases hpeq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm
        · exact (hw_notA _ h2).elim
      dsimp only [rmin1] at hrmin_w
      split_ifs at hrmin_w with h0 h1
      · exact hw_notB _ hrmin_w.symm
      · have h0' : (π k).1 = 0 := not_ne_iff.mp h0
        exact hπm (hkm ▸ Fin.ext h0')
      · exact hw_notB _ hrmin_w.symm
    · -- Subcase (α2): `p = (a i, b (π i))` (`i ≠ k`) equals `s(a (m - 1), rmin1)`.
      have him : i = ⟨m - 1, by omega⟩ := by
        rcases hpeq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha_inj h1
        · exact (hab_ne _ _ h2.symm).elim
      have hrmin_eq : rmin1 = b (π ⟨m - 1, by omega⟩) := by
        rcases hpeq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact him ▸ h2.symm
        · exact (hab_ne _ _ h2.symm).elim
      have hπk_0 : (π k).1 = 0 := by
        by_contra hne
        dsimp only [rmin1] at hrmin_eq; simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hrmin_eq
        exact hπm (hb_inj hrmin_eq.symm)
      have hw_gt_b1 : Ω'.idxOf (b ⟨1, by omega⟩) < Ω'.idxOf w := by
        dsimp only [rmin1] at hrmin_eq; simp only [hπk_0, ne_eq, not_true_eq_false, ↓reduceIte] at hrmin_eq
        split_ifs at hrmin_eq with hlt
        · exact (hw_notB _ hrmin_eq).elim
        · by_contra hle
          have heq : Ω'.idxOf w = Ω'.idxOf (b ⟨1, by omega⟩) := by omega
          exact hw_notB ⟨1, by omega⟩ (eq_of_idxOf_eq hwΩ (hbΩ ⟨1, by omega⟩) heq)
      have hπm_1 : (π ⟨m - 1, by omega⟩).1 = 1 := by
        dsimp only [rmin1] at hrmin_eq
        simp only [hπk_0, ne_eq, not_true_eq_false, ↓reduceIte,
          show ¬ Ω'.idxOf w < Ω'.idxOf (b ⟨1, by omega⟩) by omega] at hrmin_eq
        exact (congrArg Fin.val (hb_inj hrmin_eq)).symm
      -- Test `pairs2 = bp.set k (w, b 0)` with split `t = idxOf (b 1)` in `Ω'`!
      -- Left boundary = `(A \ {a k}) ∪ {b 0}`, Right boundary = `(B \ {b 0}) ∪ {w}`.
      -- `lmax = b 0`, `rmin = b 1`, `lmin = if k = 0 then a 1 else a 0`, `rmax = if w > b (m-1) then w else b (m-1)`.
      -- Since `pairs2` is NOT crooked, `(lmin, rmax)` must be an untouched pair → forces `k = 0`, `w < b (m-1)`, `π 1 = m - 1`, and `m ≥ 3`!
      have hm3_and : 3 ≤ m ∧ k.1 = 0 ∧ (π ⟨1, by omega⟩).1 = m - 1 ∧
          Ω'.idxOf w < Ω'.idxOf (b ⟨m - 1, by omega⟩) := by
        by_contra hnot_res
        apply hno2
        let t2 := Ω'.idxOf (b ⟨1, by omega⟩)
        have ht2_def : t2 = Ω'.idxOf (b ⟨1, by omega⟩) := rfl
        have ht2_le : t2 ≤ Ω.length := by
          have := List.idxOf_lt_length_iff.mpr (hbΩ ⟨1, by omega⟩); rw [List.length_rotate] at this; omega
        let lmin2 : Fin m := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hlmin2_ne : lmin2 ≠ k := by
          dsimp only [lmin2]; split_ifs with hk0 <;> intro hc <;>
            (have := congrArg Fin.val hc; dsimp only at this; omega)
        let rmax2 : ℕ := if Ω'.idxOf (b ⟨m - 1, by omega⟩) < Ω'.idxOf w then w else b ⟨m - 1, by omega⟩
        have hpe2 : ∀ z ∈ pairEnds (bp.set k.1 (w, b (π k))),
            z = b ⟨0, by omega⟩ ∨ z = w ∨
            (∃ u : Fin m, u ≠ k ∧ z = a u) ∨ (∃ j : Fin m, 1 ≤ j.1 ∧ z = b j) := by
          intro z hz; rcases mem_pairEnds_iff.mp hz with ⟨p', hp', rfl | rfl⟩
          · rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨u, huk, rfl⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl ⟨u, huk, rfl⟩))
          · rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨u, huk, rfl⟩
            · exact Or.inl (congrArg b (Fin.ext hπk_0))
            · have hge : 1 ≤ (π u).1 := by
                have hne : π u ≠ π k := fun h => huk (π.injective h)
                have hne' : (π u).1 ≠ 0 := fun h => hne (Fin.ext (by omega))
                omega
              exact Or.inr (Or.inr (Or.inr ⟨π u, hge, rfl⟩))
        have hb0_mem2 : b ⟨0, by omega⟩ ∈ pairEnds (bp.set k.1 (w, b (π k))) := by
          have heq : b (π k) = b ⟨0, by omega⟩ := by congr 1; exact Fin.ext hπk_0
          exact heq ▸ mem_pairEnds_iff.mpr ⟨(w, b (π k)), (hmem_set_iff _ _).mpr (Or.inl rfl), Or.inr rfl⟩
        have hw_mem2 : w ∈ pairEnds (bp.set k.1 (w, b (π k))) :=
          mem_pairEnds_iff.mpr ⟨(w, b (π k)), (hmem_set_iff _ _).mpr (Or.inl rfl), Or.inl rfl⟩
        have hb_mem2 : ∀ j : Fin m, 1 ≤ j.1 → b j ∈ pairEnds (bp.set k.1 (w, b (π k))) := fun j hj => by
          have hik' : π.symm j ≠ k := fun h => by
            have := congrArg (fun x => (π x).1) h; simp [hπk_0] at this; omega
          exact mem_pairEnds_iff.mpr ⟨(a (π.symm j), b j),
            (hmem_set_iff _ _).mpr (Or.inr ⟨π.symm j, hik', by rw [π.apply_symm_apply]⟩), Or.inr rfl⟩
        have hlmin_mem2 : a lmin2 ∈ pairEnds (bp.set k.1 (w, b (π k))) :=
          mem_pairEnds_iff.mpr ⟨(a lmin2, b (π lmin2)),
            (hmem_set_iff _ _).mpr (Or.inr ⟨lmin2, hlmin2_ne, rfl⟩), Or.inl rfl⟩
        have hb0_lt_t2 : Ω'.idxOf (b ⟨0, by omega⟩) < t2 :=
          hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hb_ge_t2 : ∀ j : Fin m, 1 ≤ j.1 → t2 ≤ Ω'.idxOf (b j) := fun j hj => by
          by_cases hj1 : j = ⟨1, by omega⟩
          · rw [hj1]
          · exact le_of_lt (hb_mono ⟨1, by omega⟩ j (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne hj1; dsimp only at hne_v ⊢; omega)))
        refine isCrookedPairing_of_split hΩ (Ω' := Ω') rfl t2 ht2_le hnd2
          (a lmin2) (b ⟨0, by omega⟩) (b ⟨1, by omega⟩) rmax2
          (fun p' hp' => by
            rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨u, huk, rfl⟩
            · right
              have heq : b (π k) = b ⟨0, by omega⟩ := by congr 1; exact Fin.ext hπk_0
              exact ⟨hbΩ _, heq ▸ hb0_lt_t2, hwΩ, le_of_lt hw_gt_b1⟩
            · left
              have hge : 1 ≤ (π u).1 := by
                have hne : π u ≠ π k := fun h => huk (π.injective h)
                have hne' : (π u).1 ≠ 0 := fun h => hne (Fin.ext (by omega))
                omega
              exact ⟨haΩ u, lt_trans (ha_lt_b0 u) hb0_lt_t2, hbΩ _, hb_ge_t2 _ hge⟩)
          hlmin_mem2 (lt_trans (ha_lt_b0 lmin2) hb0_lt_t2)
          (fun z hz hlt => by
            rcases hpe2 z hz with rfl | rfl | ⟨u, huk, rfl⟩ | ⟨j, hj, rfl⟩
            · exact le_of_lt (ha_lt_b0 lmin2)
            · omega
            · have hle : lmin2.1 ≤ u.1 := by
                dsimp only [lmin2]; split_ifs with hk0
                · have hne : u.1 ≠ 0 := fun h => huk (Fin.ext (by omega)); dsimp only; omega
                · exact Nat.zero_le _
              by_cases hu : u = lmin2
              · rw [hu]
              · exact le_of_lt (ha_mono lmin2 u (Fin.mk_lt_mk.mpr (show lmin2.1 < u.1 by have hne_v := Fin.val_ne_of_ne hu; omega)))
            · have := hb_ge_t2 j hj; omega)
          hb0_mem2 hb0_lt_t2
          (fun z hz hlt => by
            rcases hpe2 z hz with rfl | rfl | ⟨u, _, rfl⟩ | ⟨j, hj, rfl⟩
            · exact le_refl _
            · omega
            · exact le_of_lt (ha_lt_b0 u)
            · have := hb_ge_t2 j hj; omega)
          (hb_mem2 ⟨1, by omega⟩ (le_refl _)) (le_refl _)
          (fun z hz hge => by
            rcases hpe2 z hz with rfl | rfl | ⟨u, _, rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · exact le_of_lt hw_gt_b1
            · have := ha_lt_b0 u; omega
            · exact hb_ge_t2 j hj)
          (by dsimp only [rmax2]; split_ifs; exact hw_mem2; exact hb_mem2 ⟨m - 1, by omega⟩ (show 1 ≤ m - 1 by omega))
          (by dsimp only [rmax2]; split_ifs; exact le_of_lt hw_gt_b1; exact hb_ge_t2 ⟨m - 1, by omega⟩ (show 1 ≤ m - 1 by omega))
          (fun z hz hge => by
            rcases hpe2 z hz with rfl | rfl | ⟨u, _, rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · dsimp only [rmax2]; split_ifs <;> omega
            · have := ha_lt_b0 u; omega
            · dsimp only [rmax2]; split_ifs with hgt
              · by_cases hje : j = ⟨m - 1, by omega⟩
                · rw [hje]; exact le_of_lt hgt
                · exact le_of_lt (lt_trans (hb_mono j ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; have hne_v := Fin.val_ne_of_ne hje; dsimp only at hne_v ⊢; omega))) hgt)
              · by_cases hje : j = ⟨m - 1, by omega⟩
                · rw [hje]
                · exact le_of_lt (hb_mono j ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; have hne_v := Fin.val_ne_of_ne hje; dsimp only at hne_v ⊢; omega))))
          (fun p' hp' heq => by
            rw [Sym2.eq_iff] at heq
            rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨u, _, rfl⟩
            · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hw_notA _ h1
              · exact hab_ne _ _ h2.symm
            · rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
              · have hu_eq : u = lmin2 := ha_inj h1
                dsimp only [rmax2] at h2
                split_ifs at h2 with hgt
                · exact hw_notB _ h2.symm
                · have hπl : π lmin2 = ⟨m - 1, by omega⟩ := hu_eq ▸ hb_inj h2
                  have hw_lt_bm : Ω'.idxOf w < Ω'.idxOf (b ⟨m - 1, by omega⟩) := by
                    by_contra hge
                    have heq' : Ω'.idxOf w = Ω'.idxOf (b ⟨m - 1, by omega⟩) := by omega
                    exact hw_notB ⟨m - 1, by omega⟩ (eq_of_idxOf_eq hwΩ (hbΩ ⟨m - 1, by omega⟩) heq')
                  dsimp only [lmin2] at hπl
                  split_ifs at hπl with hk0
                  · have hm3 : 3 ≤ m := by
                      by_contra hlt; have hm2 : m = 2 := by omega
                      have hb_eq : b ⟨1, by omega⟩ = b ⟨m - 1, by omega⟩ := congrArg b (Fin.ext (show (1 : ℕ) = m - 1 by omega))
                      rw [← hb_eq] at hw_lt_bm; omega
                    exact hnot_res ⟨hm3, hk0, congrArg Fin.val hπl, hw_lt_bm⟩
                  · exact hπ0 hπl
              · dsimp only [rmax2] at h1; split_ifs at h1
                · exact hw_notA _ h1.symm
                · exact hab_ne _ _ h1)
          (fun p' hp' heq => by
            rw [Sym2.eq_iff] at heq
            rcases (hmem_set_iff _ _).mp hp' with rfl | ⟨u, _, rfl⟩
            · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hw_notB _ h1
              · exact hw_notB _ h1
            · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hab_ne _ _ h1
              · exact hab_ne _ _ h1)
      have hπ0_0 : (π ⟨0, by omega⟩).1 = 0 := by
        have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hm3_and.2.1
        rwa [hk_eq] at hπk_0
      exact ⟨hm3_and.1, Or.inl ⟨hm3_and.2.1, hπ0_0, hπm_1, hm3_and.2.2.1, hw_gt_b1, hm3_and.2.2.2⟩⟩

/-- Full classification of an obstructed single restriction on EITHER side (`w ∈ Ω' \ {a_i, b_j}`):
returns `3 ≤ m` and either Type 0 (`k = 0, π 0 = 0, π (m-1) = 1, π 1 = m-1` with
`w ∈ (a_1, a_{m-1}) ∪ (b_1, b_{m-1})`) or Type 1 (`k = m-1, π (m-1) = m-1, π 0 = m-2, π (m-2) = 0`
with `w ∈ (a_0, a_{m-2}) ∪ (b_0, b_{m-2})`). -/
private theorem obstructed_full_classify {Ω : List ℕ} (hΩ : Ω.Nodup) {r m : ℕ} (hm : 2 ≤ m)
    (a b : Fin m → ℕ) (π : Equiv.Perm (Fin m))
    (haΩ : ∀ i, a i ∈ Ω.rotate r) (hbΩ : ∀ j, b j ∈ Ω.rotate r)
    (ha0 : (Ω.rotate r).idxOf (a ⟨0, by omega⟩) = 0)
    (ha_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (a j))
    (hab_lt : (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩) < (Ω.rotate r).idxOf (b ⟨0, by omega⟩))
    (hb_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (b i) < (Ω.rotate r).idxOf (b j))
    (hπ0 : π ⟨0, by omega⟩ ≠ ⟨m - 1, by omega⟩)
    (hπm : π ⟨m - 1, by omega⟩ ≠ ⟨0, by omega⟩)
    (k : Fin m) {w : ℕ} (hwΩ : w ∈ Ω.rotate r)
    (hw_notA : ∀ i, w ≠ a i) (hw_notB : ∀ j, w ≠ b j)
    (hno1 : ¬ IsCrookedPairing Ω ((bijectionPairs a b π).set k.1 (a k, w)))
    (hno2 : ¬ IsCrookedPairing Ω ((bijectionPairs a b π).set k.1 (w, b (π k)))) :
    3 ≤ m ∧
    ((k.1 = 0 ∧ (π ⟨0, by omega⟩).1 = 0 ∧ (π ⟨m - 1, by omega⟩).1 = 1 ∧
        (π ⟨1, by omega⟩).1 = m - 1 ∧
        (((Ω.rotate r).idxOf (a ⟨1, by omega⟩) < (Ω.rotate r).idxOf w ∧
          (Ω.rotate r).idxOf w < (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩)) ∨
         ((Ω.rotate r).idxOf (b ⟨1, by omega⟩) < (Ω.rotate r).idxOf w ∧
          (Ω.rotate r).idxOf w < (Ω.rotate r).idxOf (b ⟨m - 1, by omega⟩)))) ∨
     (k.1 = m - 1 ∧ (π ⟨m - 1, by omega⟩).1 = m - 1 ∧ (π ⟨0, by omega⟩).1 = m - 2 ∧
        (π ⟨m - 2, by omega⟩).1 = 0 ∧
        (((Ω.rotate r).idxOf (a ⟨0, by omega⟩) < (Ω.rotate r).idxOf w ∧
          (Ω.rotate r).idxOf w < (Ω.rotate r).idxOf (a ⟨m - 2, by omega⟩)) ∨
         ((Ω.rotate r).idxOf (b ⟨0, by omega⟩) < (Ω.rotate r).idxOf w ∧
          (Ω.rotate r).idxOf w < (Ω.rotate r).idxOf (b ⟨m - 2, by omega⟩))))) := by
  set Ω' := Ω.rotate r
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  by_cases hgt : Ω'.idxOf (b ⟨0, by omega⟩) < Ω'.idxOf w
  · rcases obstructed_b_side_classify hΩ hm a b π haΩ hbΩ ha0 ha_mono hab_lt hb_mono hπ0 hπm k
        hwΩ hw_notA hw_notB hgt hno1 hno2 with ⟨hm3, h0 | h1⟩
    · exact ⟨hm3, Or.inl ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, Or.inr h0.2.2.2.2⟩⟩
    · exact ⟨hm3, Or.inr ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, Or.inr h1.2.2.2.2⟩⟩
  · -- Otherwise `0 < Ω'.idxOf w < Ω'.idxOf (b 0)`! Swap boundaries `(a, b, π) ↦ (b, a, π.symm)` by
    -- rotating to `b 0`!
    have hw_lt_b0 : Ω'.idxOf w < Ω'.idxOf (b ⟨0, by omega⟩) := by
      by_contra hge
      have heq : Ω'.idxOf w = Ω'.idxOf (b ⟨0, by omega⟩) := by omega
      exact hw_notB ⟨0, by omega⟩ (eq_of_idxOf_eq hwΩ (hbΩ ⟨0, by omega⟩) heq)
    have hw_gt_a0 : 0 < Ω'.idxOf w := by
      by_contra h0
      have heq : Ω'.idxOf w = Ω'.idxOf (a ⟨0, by omega⟩) := by omega
      exact hw_notA ⟨0, by omega⟩ (eq_of_idxOf_eq hwΩ (haΩ ⟨0, by omega⟩) heq)
    let d := Ω'.idxOf (b ⟨0, by omega⟩)
    have hd_def : d = Ω'.idxOf (b ⟨0, by omega⟩) := rfl
    have hd_lt : d < Ω'.length := List.idxOf_lt_length_iff.mpr (hbΩ _)
    let Ω2 := Ω.rotate (r + d)
    have hΩ2_eq : Ω2 = Ω'.rotate d := by rw [List.rotate_rotate]
    have hidx2 : ∀ z ∈ Ω', Ω2.idxOf z = if d ≤ Ω'.idxOf z then Ω'.idxOf z - d else Ω'.idxOf z + Ω'.length - d := by
      intro z hz
      rw [hΩ2_eq, CyclicSublist.idxOf_rotate hΩ' d hz, Nat.mod_eq_of_lt hd_lt]
      have hzi := List.idxOf_lt_length_iff.mpr hz
      split_ifs with hle
      · have h1 : Ω'.idxOf z + (Ω'.length - d) = (Ω'.idxOf z - d) + Ω'.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have h1 : Ω'.idxOf z + (Ω'.length - d) = Ω'.idxOf z + Ω'.length - d := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
    have ha_lt_d : ∀ i : Fin m, Ω'.idxOf (a i) < d := fun i => by
      by_cases hi : i = ⟨m - 1, by omega⟩
      · rw [hi]; exact hab_lt
      · exact lt_trans (ha_mono i ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := i.2; have hne_v := Fin.val_ne_of_ne hi; dsimp only at hne_v ⊢; omega))) hab_lt
    have hb_ge_d : ∀ j : Fin m, d ≤ Ω'.idxOf (b j) := fun j => by
      by_cases hj : j = ⟨0, by omega⟩
      · rw [hj]
      · exact le_of_lt (hb_mono ⟨0, by omega⟩ j (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne hj; dsimp only at hne_v ⊢; omega)))
    have ha2 : ∀ i : Fin m, Ω2.idxOf (a i) = Ω'.idxOf (a i) + Ω'.length - d := fun i => by
      rw [hidx2 _ (haΩ i)]; have := ha_lt_d i; simp only [show ¬ d ≤ Ω'.idxOf (a i) by omega, ↓reduceIte]
    have hb2 : ∀ j : Fin m, Ω2.idxOf (b j) = Ω'.idxOf (b j) - d := fun j => by
      rw [hidx2 _ (hbΩ j)]; simp only [hb_ge_d j, ↓reduceIte]
    have hw2 : Ω2.idxOf w = Ω'.idxOf w + Ω'.length - d := by
      rw [hidx2 _ hwΩ]; simp only [show ¬ d ≤ Ω'.idxOf w by omega, ↓reduceIte]
    -- Transfer `hno1`, `hno2` to `bijectionPairs b a π.symm` via unordered permutation!
    have hperm_swap : ∀ (q1 q2 : ℕ × ℕ), s(q1.1, q1.2) = s(q2.1, q2.2) →
        (((bijectionPairs a b π).set k.1 q1).map fun p => s(p.1, p.2)).Perm
          (((bijectionPairs b a π.symm).set (π k).1 q2).map fun p => s(p.1, p.2)) := by
      intro q1 q2 hq
      have hl : (((bijectionPairs a b π).set k.1 q1).map fun p => s(p.1, p.2)) =
          List.ofFn fun i : Fin m => if i = k then s(q1.1, q1.2) else s(a i, b (π i)) := by
        apply List.ext_getElem (by simp [bijectionPairs])
        intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_ofFn]
        by_cases hjk : j = k.1
        · subst hjk; simp [List.getElem_set_self]
        · have hne : (⟨j, by simpa [bijectionPairs] using hj1⟩ : Fin m) ≠ k := fun h => hjk (congrArg Fin.val h)
          rw [List.getElem_set_ne (Ne.symm hjk)]; simp [bijectionPairs, hne]
      have hr : (((bijectionPairs b a π.symm).set (π k).1 q2).map fun p => s(p.1, p.2)) =
          List.ofFn fun j : Fin m => if j = π k then s(q2.1, q2.2) else s(b j, a (π.symm j)) := by
        apply List.ext_getElem (by simp [bijectionPairs])
        intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_ofFn]
        by_cases hjk : j = (π k).1
        · subst hjk; simp [List.getElem_set_self]
        · have hne : (⟨j, by simpa [bijectionPairs] using hj1⟩ : Fin m) ≠ π k := fun h => hjk (congrArg Fin.val h)
          rw [List.getElem_set_ne (Ne.symm hjk)]; simp [bijectionPairs, hne]
      rw [hl, hr]
      have hcomp : (fun i : Fin m => if i = k then s(q1.1, q1.2) else s(a i, b (π i))) =
          (fun j : Fin m => if j = π k then s(q2.1, q2.2) else s(b j, a (π.symm j))) ∘ π := by
        funext i; simp only [Function.comp_apply, π.symm_apply_apply]
        by_cases hik : i = k
        · subst hik; simp [hq]
        · have hne : π i ≠ π k := fun h => hik (π.injective h)
          simp [hik, hne, Sym2.eq_swap]
      rw [hcomp]
      exact Equiv.Perm.ofFn_comp_perm π _
    have hno1' : ¬ IsCrookedPairing Ω ((bijectionPairs b a π.symm).set (π k).1 (b (π k), w)) := fun hc =>
      hno2 ((IsCrookedPairing.of_unordered_perm (hperm_swap (w, b (π k)) (b (π k), w) Sym2.eq_swap)).mpr hc)
    have hno2' : ¬ IsCrookedPairing Ω ((bijectionPairs b a π.symm).set (π k).1 (w, a (π.symm (π k)))) := fun hc => by
      rw [π.symm_apply_apply] at hc
      exact hno1 ((IsCrookedPairing.of_unordered_perm (hperm_swap (a k, w) (w, a k) Sym2.eq_swap)).mpr hc)
    have hπs0 : π.symm ⟨0, by omega⟩ ≠ ⟨m - 1, by omega⟩ := fun hc =>
      hπm (by rw [← hc, π.apply_symm_apply])
    have hπsm : π.symm ⟨m - 1, by omega⟩ ≠ ⟨0, by omega⟩ := fun hc =>
      hπ0 (by rw [← hc, π.apply_symm_apply])
    rcases obstructed_b_side_classify hΩ (r := r + d) hm b a π.symm
        (fun j => (by rw [← List.rotate_rotate]; exact List.mem_rotate.mpr (hbΩ j)))
        (fun i => (by rw [← List.rotate_rotate]; exact List.mem_rotate.mpr (haΩ i)))
        (by rw [hb2]; dsimp only [d]; omega)
        (fun i j hij => by rw [hb2, hb2]; have h1 := hb_mono i j hij; have h2 := hb_ge_d i; omega)
        (by rw [hb2, ha2]; have h1 := List.idxOf_lt_length_iff.mpr (hbΩ ⟨m - 1, by omega⟩); have h2 := hb_ge_d ⟨m - 1, by omega⟩; omega)
        (fun i j hij => by rw [ha2, ha2]; have := ha_mono i j hij; omega)
        hπs0 hπsm (π k) ((by rw [← List.rotate_rotate]; exact List.mem_rotate.mpr hwΩ)) hw_notB hw_notA
        (by rw [ha2, hw2]; omega) hno1' hno2' with ⟨hm3, h0 | h1⟩
    · rcases h0 with ⟨hπk0, hs0, hsm1, hs1m, hwa1, hwam⟩
      rw [ha2, hw2] at hwa1; rw [hw2, ha2] at hwam
      have h0_eq : (π ⟨0, by omega⟩).1 = 0 := by
        have h := congrArg π (Fin.ext hs0 : π.symm ⟨0, by omega⟩ = ⟨0, by omega⟩)
        rw [π.apply_symm_apply] at h; exact (congrArg Fin.val h).symm
      have hk0 : k.1 = 0 := by
        have hk_eq : π k = π ⟨0, by omega⟩ := Fin.ext (by omega)
        exact congrArg Fin.val (π.injective hk_eq)
      have hπ1m : (π ⟨1, by omega⟩).1 = m - 1 := by
        have h := congrArg π (Fin.ext hsm1 : π.symm ⟨m - 1, by omega⟩ = ⟨1, by omega⟩)
        rw [π.apply_symm_apply] at h; exact (congrArg Fin.val h).symm
      have hπm1 : (π ⟨m - 1, by omega⟩).1 = 1 := by
        have h := congrArg π (Fin.ext hs1m : π.symm ⟨1, by omega⟩ = ⟨m - 1, by omega⟩)
        rw [π.apply_symm_apply] at h; exact (congrArg Fin.val h).symm
      exact ⟨hm3, Or.inl ⟨hk0, h0_eq, hπm1, hπ1m, Or.inl ⟨by omega, by omega⟩⟩⟩
    · rcases h1 with ⟨hπkm, hsm, hs0m2, hsm20, hwa0, hwam2⟩
      rw [ha2, hw2] at hwa0; rw [hw2, ha2] at hwam2
      have hm_eq : (π ⟨m - 1, by omega⟩).1 = m - 1 := by
        have h := congrArg π (Fin.ext hsm : π.symm ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩)
        rw [π.apply_symm_apply] at h; exact (congrArg Fin.val h).symm
      have hkm : k.1 = m - 1 := by
        have hk_eq : π k = π ⟨m - 1, by omega⟩ := Fin.ext (by omega)
        exact congrArg Fin.val (π.injective hk_eq)
      have hπm20 : (π ⟨m - 2, by omega⟩).1 = 0 := by
        have h := congrArg π (Fin.ext hs0m2 : π.symm ⟨0, by omega⟩ = ⟨m - 2, by omega⟩)
        rw [π.apply_symm_apply] at h; exact (congrArg Fin.val h).symm
      have hπ0m2 : (π ⟨0, by omega⟩).1 = m - 2 := by
        have h := congrArg π (Fin.ext hsm20 : π.symm ⟨m - 2, by omega⟩ = ⟨0, by omega⟩)
        rw [π.apply_symm_apply] at h; exact (congrArg Fin.val h).symm
      exact ⟨hm3, Or.inr ⟨hkm, hm_eq, hπ0m2, hπm20, Or.inl ⟨by omega, by omega⟩⟩⟩

/-- Double-restriction crookedness for Type 0 (`k = 0, π 0 = 0`, `m ≥ 3`, `w₁ ≠ w₂` both in
`(a_1, a_{m-1}) ∪ (b_1, b_{m-1})`): replacing `(a_0, b_0)` by BOTH `(a_0, w₁)` and `(w₂, b_0)`
yields a crooked two-boundary pairing of order `m + 1`. -/
private theorem double_crop_type0 {Ω : List ℕ} (hΩ : Ω.Nodup) {r m : ℕ} (hm3 : 3 ≤ m)
    (a b : Fin m → ℕ) (π : Equiv.Perm (Fin m))
    (haΩ : ∀ i, a i ∈ Ω.rotate r) (hbΩ : ∀ j, b j ∈ Ω.rotate r)
    (ha0 : (Ω.rotate r).idxOf (a ⟨0, by omega⟩) = 0)
    (ha_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (a j))
    (hab_lt : (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩) < (Ω.rotate r).idxOf (b ⟨0, by omega⟩))
    (hb_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (b i) < (Ω.rotate r).idxOf (b j))
    (hπ0 : (π ⟨0, by omega⟩).1 = 0)
    {w₁ w₂ : ℕ} (hw1Ω : w₁ ∈ Ω.rotate r) (hw2Ω : w₂ ∈ Ω.rotate r)
    (hw1_notA : ∀ i, w₁ ≠ a i) (hw1_notB : ∀ j, w₁ ≠ b j)
    (hw2_notA : ∀ i, w₂ ≠ a i) (hw2_notB : ∀ j, w₂ ≠ b j)
    (hw12 : w₁ ≠ w₂)
    (hw1_loc : ((Ω.rotate r).idxOf (a ⟨1, by omega⟩) < (Ω.rotate r).idxOf w₁ ∧
                (Ω.rotate r).idxOf w₁ < (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩)) ∨
               ((Ω.rotate r).idxOf (b ⟨1, by omega⟩) < (Ω.rotate r).idxOf w₁ ∧
                (Ω.rotate r).idxOf w₁ < (Ω.rotate r).idxOf (b ⟨m - 1, by omega⟩)))
    (hw2_loc : ((Ω.rotate r).idxOf (a ⟨1, by omega⟩) < (Ω.rotate r).idxOf w₂ ∧
                (Ω.rotate r).idxOf w₂ < (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩)) ∨
               ((Ω.rotate r).idxOf (b ⟨1, by omega⟩) < (Ω.rotate r).idxOf w₂ ∧
                (Ω.rotate r).idxOf w₂ < (Ω.rotate r).idxOf (b ⟨m - 1, by omega⟩))) :
    IsCrookedPairing Ω (((bijectionPairs a b π).eraseIdx 0) ++ [(a ⟨0, by omega⟩, w₁), (w₂, b ⟨0, by omega⟩)]) := by
  set Ω' := Ω.rotate r
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  let bp := bijectionPairs a b π
  let pairs' := bp.eraseIdx 0 ++ [(a ⟨0, by omega⟩, w₁), (w₂, b ⟨0, by omega⟩)]
  have ha_inj : Function.Injective a := fun u v h => by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact absurd (congrArg Ω'.idxOf h) (ne_of_lt (ha_mono u v hlt))
    · rfl
    · exact absurd (congrArg Ω'.idxOf h.symm) (ne_of_lt (ha_mono v u hgt))
  have hb_inj : Function.Injective b := fun u v h => by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact absurd (congrArg Ω'.idxOf h) (ne_of_lt (hb_mono u v hlt))
    · rfl
    · exact absurd (congrArg Ω'.idxOf h.symm) (ne_of_lt (hb_mono v u hgt))
  have ha_lt_b0 : ∀ i : Fin m, Ω'.idxOf (a i) < Ω'.idxOf (b ⟨0, by omega⟩) := fun i => by
    by_cases hi : i = ⟨m - 1, by omega⟩
    · rw [hi]; exact hab_lt
    · exact lt_trans (ha_mono i ⟨m - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (show i.1 < m - 1 by have := i.2; have h := Fin.val_ne_of_ne hi; dsimp only at h; omega))) hab_lt
  have hb_ge_b0 : ∀ j : Fin m, Ω'.idxOf (b ⟨0, by omega⟩) ≤ Ω'.idxOf (b j) := fun j => by
    by_cases hj : j = ⟨0, by omega⟩
    · rw [hj]
    · exact le_of_lt (hb_mono ⟨0, by omega⟩ j
        (Fin.mk_lt_mk.mpr (show 0 < j.1 by have h := Fin.val_ne_of_ne hj; dsimp only at h; omega)))
  have hab_ne : ∀ i j, a i ≠ b j := fun i j h => by
    have h1 := ha_lt_b0 i; have h2 := hb_ge_b0 j; rw [h] at h1; omega
  have hmem_iff : ∀ p, p ∈ pairs' ↔
      p = (a ⟨0, by omega⟩, w₁) ∨ p = (w₂, b ⟨0, by omega⟩) ∨
      ∃ i : Fin m, 1 ≤ i.1 ∧ p = (a i, b (π i)) := by
    intro p; simp only [pairs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h)
      · rcases List.mem_iff_getElem.mp h with ⟨j, hj, rfl⟩
        have hj' : j + 1 < m := by
          have : (bp.eraseIdx 0).length = m - 1 := by
            rw [List.length_eraseIdx_of_lt (by simp [bp, bijectionPairs]; omega)]; simp [bp, bijectionPairs]
          omega
        rw [List.getElem_eraseIdx, dite_eq_right (Nat.not_lt_zero _)]
        right; right; refine ⟨⟨j + 1, hj'⟩, show 1 ≤ j + 1 by omega, ?_⟩
        simp [bp, bijectionPairs]
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · left
        have hj : i.1 - 1 < (bp.eraseIdx 0).length := by
          rw [List.length_eraseIdx_of_lt (by simp [bp, bijectionPairs]; omega)]; simp [bp, bijectionPairs]; omega
        have hget : (bp.eraseIdx 0)[i.1 - 1]'hj = (a i, b (π i)) := by
          rw [List.getElem_eraseIdx, dite_eq_right (Nat.not_lt_zero _)]
          simp only [bp, bijectionPairs, List.getElem_ofFn]
          have : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (show i.1 - 1 + 1 = i.1 by omega)
          rw [this]
        exact hget ▸ List.getElem_mem hj
  have hnd' : (pairEnds pairs').Nodup := by
    have hbp_nd : (pairEnds bp).Nodup := by
      rw [pairEnds, List.nodup_flatMap]
      refine ⟨fun p hp => by rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; simp [hab_ne i (π i)], ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hxi hxj
      have hi' : i < m := by simpa [bp, bijectionPairs] using hi
      have hj' : j < m := by simpa [bp, bijectionPairs] using hj
      simp only [bp, bijectionPairs, List.getElem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with h | h
      · exact (Nat.ne_of_lt hij) (congrArg Fin.val (ha_inj h))
      · exact hab_ne _ _ h
      · exact hab_ne _ _ h.symm
      · exact (Nat.ne_of_lt hij) (congrArg Fin.val (π.injective (hb_inj h)))
    have hrest_nd : (pairEnds (bp.eraseIdx 0)).Nodup := ((List.eraseIdx_sublist bp 0).flatMap _).nodup hbp_nd
    rw [show pairEnds pairs' = pairEnds (bp.eraseIdx 0) ++ [a ⟨0, by omega⟩, w₁, w₂, b ⟨0, by omega⟩] by
      simp [pairs', pairEnds]]
    rw [List.nodup_append]
    refine ⟨hrest_nd, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨(hw1_notA _).symm, (hw2_notA _).symm, hab_ne _ _⟩, ⟨hw12, hw1_notB _⟩, hw2_notB _, not_false⟩
    · intro x hx y hy heq; subst heq
      rcases mem_pairEnds_iff.mp hx with ⟨p, hp, hpx⟩
      rcases (hmem_iff p).mp (List.mem_append_left _ hp) with hp0 | hp1 | ⟨i, hi, rfl⟩
      · -- impossible since `p ∈ bp.eraseIdx 0`
        have : (a ⟨0, by omega⟩, w₁) ∈ bp := hp0 ▸ (List.eraseIdx_sublist bp 0).subset hp
        rcases List.mem_ofFn.mp this with ⟨j, hj⟩
        exact hw1_notB (π j) (congrArg Prod.snd hj).symm
      · have : (w₂, b ⟨0, by omega⟩) ∈ bp := hp1 ▸ (List.eraseIdx_sublist bp 0).subset hp
        rcases List.mem_ofFn.mp this with ⟨j, hj⟩
        exact hw2_notA j (congrArg Prod.fst hj).symm
      · have hπi_ge : 1 ≤ (π i).1 := by
          have hne : π i ≠ π ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val (π.injective h); dsimp only at this; omega
          have : (π i).1 ≠ 0 := fun h => hne (Fin.ext (by omega)); omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hpx with rfl | rfl <;> rcases hy with h | h | h | h
        · have := congrArg Fin.val (ha_inj h); dsimp only at this; omega
        · exact hw1_notA i h.symm
        · exact hw2_notA i h.symm
        · exact hab_ne _ _ h
        · exact hab_ne _ _ h.symm
        · exact hw1_notB _ h.symm
        · exact hw2_notB _ h.symm
        · have := congrArg Fin.val (hb_inj h); dsimp only at this; omega
  have hpe_class : ∀ z ∈ pairEnds pairs', z = a ⟨0, by omega⟩ ∨ z = b ⟨0, by omega⟩ ∨ z = w₁ ∨ z = w₂ ∨
      (∃ i : Fin m, 1 ≤ i.1 ∧ z = a i) ∨ (∃ j : Fin m, 1 ≤ j.1 ∧ z = b j) := by
    intro z hz; rcases mem_pairEnds_iff.mp hz with ⟨p, hp, rfl | rfl⟩
    · rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
    · rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · have hπi : 1 ≤ (π i).1 := by
          have hne : π i ≠ π ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val (π.injective h); dsimp only at this; omega
          have : (π i).1 ≠ 0 := fun h => hne (Fin.ext (by omega)); omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨π i, hπi, rfl⟩))))
  have ha_mem : ∀ i : Fin m, a i ∈ pairEnds pairs' := fun i => by
    by_cases hi : i.1 = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [this]; exact mem_pairEnds_iff.mpr ⟨(a ⟨0, by omega⟩, w₁), (hmem_iff _).mpr (Or.inl rfl), Or.inl rfl⟩
    · exact mem_pairEnds_iff.mpr ⟨(a i, b (π i)), (hmem_iff _).mpr (Or.inr (Or.inr ⟨i, by omega, rfl⟩)), Or.inl rfl⟩
  have hb_mem : ∀ j : Fin m, b j ∈ pairEnds pairs' := fun j => by
    by_cases hj : j.1 = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [this]; exact mem_pairEnds_iff.mpr ⟨(w₂, b ⟨0, by omega⟩), (hmem_iff _).mpr (Or.inr (Or.inl rfl)), Or.inr rfl⟩
    · have h1 : 1 ≤ (π.symm j).1 := by
        by_contra h0; have h0e : π.symm j = ⟨0, by omega⟩ := Fin.ext (show (π.symm j).1 = 0 by omega)
        have h' := congrArg π h0e; rw [π.apply_symm_apply] at h'
        have := congrArg Fin.val h'; omega
      exact mem_pairEnds_iff.mpr ⟨(a (π.symm j), b j),
        (hmem_iff _).mpr (Or.inr (Or.inr ⟨π.symm j, h1, by rw [π.apply_symm_apply]⟩)), Or.inr rfl⟩
  have ha_ge1 : ∀ i : Fin m, 1 ≤ i.1 → Ω'.idxOf (a ⟨1, by omega⟩) ≤ Ω'.idxOf (a i) := fun i hi => by
    by_cases h1 : i = ⟨1, by omega⟩; rw [h1]
    exact le_of_lt (ha_mono ⟨1, by omega⟩ i (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne h1; dsimp only at hne_v ⊢; omega)))
  have ha_le_m1 : ∀ i : Fin m, Ω'.idxOf (a i) ≤ Ω'.idxOf (a ⟨m - 1, by omega⟩) := fun i => by
    by_cases h1 : i = ⟨m - 1, by omega⟩; rw [h1]
    exact le_of_lt (ha_mono i ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := i.2; have hne_v := Fin.val_ne_of_ne h1; dsimp only at hne_v ⊢; omega)))
  have hb_ge1 : ∀ j : Fin m, 1 ≤ j.1 → Ω'.idxOf (b ⟨1, by omega⟩) ≤ Ω'.idxOf (b j) := fun j hj => by
    by_cases h1 : j = ⟨1, by omega⟩; rw [h1]
    exact le_of_lt (hb_mono ⟨1, by omega⟩ j (Fin.mk_lt_mk.mpr (by have hne_v := Fin.val_ne_of_ne h1; dsimp only at hne_v ⊢; omega)))
  have hb_le_m1 : ∀ j : Fin m, Ω'.idxOf (b j) ≤ Ω'.idxOf (b ⟨m - 1, by omega⟩) := fun j => by
    by_cases h1 : j = ⟨m - 1, by omega⟩; rw [h1]
    exact le_of_lt (hb_mono j ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; have hne_v := Fin.val_ne_of_ne h1; dsimp only at hne_v ⊢; omega)))
  have ha01 : Ω'.idxOf (a ⟨0, by omega⟩) < Ω'.idxOf (a ⟨1, by omega⟩) :=
    ha_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  have hb01 : Ω'.idxOf (b ⟨0, by omega⟩) < Ω'.idxOf (b ⟨1, by omega⟩) :=
    hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  -- Four cases on `(w₁ ∈ I_A vs I_B) × (w₂ ∈ I_A vs I_B)`!
  rcases hw1_loc with ⟨hw1_lo, hw1_hi⟩ | ⟨hw1_lo, hw1_hi⟩ <;>
    rcases hw2_loc with ⟨hw2_lo, hw2_hi⟩ | ⟨hw2_lo, hw2_hi⟩
  · -- Case 4: `w₁, w₂ ∈ (a 1, a (m-1))`! Rotate to start at `a 1`, split at `t = idx2 (b 0)`.
    -- Left = `[a 1, a (m-1)]` (`lmin = a 1`, `lmax = a (m-1)`), Right = `[b 0, a 0]` (`rmin = b 0`, `rmax = a 0`).
    let d := Ω'.idxOf (a ⟨1, by omega⟩)
    have hd_def : d = Ω'.idxOf (a ⟨1, by omega⟩) := rfl
    have hd_lt : d < Ω'.length := List.idxOf_lt_length_iff.mpr (haΩ _)
    let Ω2 := Ω.rotate (r + d)
    have hΩ2_eq : Ω2 = Ω'.rotate d := by rw [List.rotate_rotate]
    have hidx2 : ∀ z ∈ Ω', Ω2.idxOf z = if d ≤ Ω'.idxOf z then Ω'.idxOf z - d else Ω'.idxOf z + Ω'.length - d := by
      intro z hz
      rw [hΩ2_eq, CyclicSublist.idxOf_rotate hΩ' d hz, Nat.mod_eq_of_lt hd_lt]
      have hzi := List.idxOf_lt_length_iff.mpr hz
      split_ifs with hle
      · have h1 : Ω'.idxOf z + (Ω'.length - d) = (Ω'.idxOf z - d) + Ω'.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have h1 : Ω'.idxOf z + (Ω'.length - d) = Ω'.idxOf z + Ω'.length - d := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
    have ha0_2 : Ω2.idxOf (a ⟨0, by omega⟩) = Ω'.length - d := by
      rw [hidx2 _ (haΩ _)]; simp only [ha0, show ¬ d ≤ 0 by omega, ↓reduceIte, Nat.zero_add]
    have ha_2 : ∀ i : Fin m, 1 ≤ i.1 → Ω2.idxOf (a i) = Ω'.idxOf (a i) - d := fun i hi => by
      rw [hidx2 _ (haΩ i)]; simp only [hd_def, ha_ge1 i hi, ↓reduceIte]
    have hb_2 : ∀ j : Fin m, Ω2.idxOf (b j) = Ω'.idxOf (b j) - d := fun j => by
      rw [hidx2 _ (hbΩ j)]; have h1 := ha_lt_b0 ⟨1, by omega⟩; have h2 := hb_ge_b0 j
      simp only [show d ≤ Ω'.idxOf (b j) by omega, ↓reduceIte]
    have hw1_2 : Ω2.idxOf w₁ = Ω'.idxOf w₁ - d := by rw [hidx2 _ hw1Ω]; simp only [show d ≤ Ω'.idxOf w₁ by omega, ↓reduceIte]
    have hw2_2 : Ω2.idxOf w₂ = Ω'.idxOf w₂ - d := by rw [hidx2 _ hw2Ω]; simp only [show d ≤ Ω'.idxOf w₂ by omega, ↓reduceIte]
    let t := Ω2.idxOf (b ⟨0, by omega⟩)
    have ht_def : t = Ω2.idxOf (b ⟨0, by omega⟩) := rfl
    have ht_le : t ≤ Ω.length := by
      have := List.idxOf_lt_length_iff.mpr (show b ⟨0, by omega⟩ ∈ Ω2 from (by rw [hΩ2_eq]; exact List.mem_rotate.mpr (hbΩ _)))
      rw [List.length_rotate] at this; omega
    have hmem2 : ∀ z ∈ Ω', z ∈ Ω2 := fun z hz => (by rw [hΩ2_eq]; exact List.mem_rotate.mpr hz)
    have hlt_len : ∀ j : Fin m, Ω'.idxOf (b j) < Ω'.length := fun j => List.idxOf_lt_length_iff.mpr (hbΩ j)
    have ham1_2 : Ω2.idxOf (a ⟨m - 1, by omega⟩) = Ω'.idxOf (a ⟨m - 1, by omega⟩) - d :=
      ha_2 ⟨m - 1, by omega⟩ (show 1 ≤ m - 1 by omega)
    have hd_le_am1 : d ≤ Ω'.idxOf (a ⟨m - 1, by omega⟩) := ha_ge1 ⟨m - 1, by omega⟩ (show 1 ≤ m - 1 by omega)
    refine isCrookedPairing_of_split hΩ (Ω' := Ω2) rfl t ht_le hnd'
      (a ⟨1, by omega⟩) (a ⟨m - 1, by omega⟩) (b ⟨0, by omega⟩) (a ⟨0, by omega⟩)
      (fun p hp => by
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
        · right; refine ⟨hmem2 _ hw1Ω, ?_, hmem2 _ (haΩ _), ?_⟩
          · dsimp only [t]; rw [hw1_2, hb_2]; omega
          · dsimp only [t]; rw [ha0_2, hb_2]; have := hlt_len ⟨0, by omega⟩; omega
        · left; refine ⟨hmem2 _ hw2Ω, ?_, hmem2 _ (hbΩ _), le_refl _⟩
          dsimp only [t]; rw [hw2_2, hb_2]; omega
        · left; refine ⟨hmem2 _ (haΩ i), ?_, hmem2 _ (hbΩ _), ?_⟩
          · dsimp only [t]; rw [ha_2 i hi, hb_2]; have := ha_lt_b0 i; omega
          · dsimp only [t]; rw [hb_2, hb_2]; have := hb_ge_b0 (π i); omega)
      (ha_mem ⟨1, by omega⟩) (by dsimp only [t]; rw [ha_2 _ (le_refl _), hb_2]; have := ha_lt_b0 ⟨1, by omega⟩; omega)
      (fun z hz _ => by rw [ha_2 _ (le_refl _)]; dsimp only [d]; omega)
      (ha_mem ⟨m - 1, by omega⟩) (by dsimp only [t]; rw [ham1_2, hb_2]; omega)
      (fun z hz hlt => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, _, rfl⟩
        · dsimp only [t] at hlt; rw [ha0_2, hb_2] at hlt; have := hlt_len ⟨0, by omega⟩; omega
        · dsimp only [t] at hlt; omega
        · rw [hw1_2, ham1_2]; omega
        · rw [hw2_2, ham1_2]; omega
        · rw [ha_2 i hi, ham1_2]; have := ha_le_m1 i; omega
        · dsimp only [t] at hlt; rw [hb_2, hb_2] at hlt; have := hb_ge_b0 j; omega)
      (hb_mem ⟨0, by omega⟩) (le_refl _)
      (fun z hz hge => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, _, rfl⟩
        · rw [ha0_2, hb_2]; have := hlt_len ⟨0, by omega⟩; omega
        · exact le_refl _
        · dsimp only [t] at hge; rw [hw1_2, hb_2] at hge; omega
        · dsimp only [t] at hge; rw [hw2_2, hb_2] at hge; omega
        · dsimp only [t] at hge; rw [ha_2 i hi, hb_2] at hge; have := ha_lt_b0 i; omega
        · rw [hb_2, hb_2]; have := hb_ge_b0 j; omega)
      (ha_mem ⟨0, by omega⟩) (by dsimp only [t]; rw [ha0_2, hb_2]; have := hlt_len ⟨0, by omega⟩; omega)
      (fun z hz hge => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, _, rfl⟩
        · exact le_refl _
        · rw [ha0_2, hb_2]; have := hlt_len ⟨0, by omega⟩; omega
        · dsimp only [t] at hge; rw [hw1_2, hb_2] at hge; omega
        · dsimp only [t] at hge; rw [hw2_2, hb_2] at hge; omega
        · dsimp only [t] at hge; rw [ha_2 i hi, hb_2] at hge; have := ha_lt_b0 i; omega
        · rw [ha0_2, hb_2]; have := hlt_len j; omega)
      (fun p hp heq => by
        rw [Sym2.eq_iff] at heq
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := congrArg Fin.val (ha_inj h1); dsimp only at this; omega
          · exact hw1_notA _ h2
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw2_notA _ h1
          · exact hw2_notA _ h1
        · rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hab_ne _ _ h2.symm
          · exact hab_ne _ _ h2.symm)
      (fun p hp heq => by
        rw [Sym2.eq_iff] at heq
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := congrArg Fin.val (ha_inj h1); dsimp only at this; omega
          · exact hw1_notA _ h2
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw2_notA _ h1
          · exact hw2_notB _ h1
        · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · have h1' := congrArg Fin.val (hb_inj h2); dsimp only at h1'
            have hne : π i ≠ π ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val (π.injective h); dsimp only at this; omega
            exact hne (Fin.ext (by omega))
          · exact hab_ne _ _ h1)
  · -- Case 2: `w₁ ∈ (a 1, a (m-1))` and `w₂ ∈ (b 1, b (m-1))`!
    -- Rotate to start at `a 1`, split at `t = idx2 (b 1)`.
    -- Left = `[a 1, b 0]` (`lmin = a 1`, `lmax = b 0`), Right = `[b 1, a 0]` (`rmin = b 1`, `rmax = a 0`).
    let d := Ω'.idxOf (a ⟨1, by omega⟩)
    have hd_def : d = Ω'.idxOf (a ⟨1, by omega⟩) := rfl
    have hd_lt : d < Ω'.length := List.idxOf_lt_length_iff.mpr (haΩ _)
    let Ω2 := Ω.rotate (r + d)
    have hΩ2_eq : Ω2 = Ω'.rotate d := by rw [List.rotate_rotate]
    have hidx2 : ∀ z ∈ Ω', Ω2.idxOf z = if d ≤ Ω'.idxOf z then Ω'.idxOf z - d else Ω'.idxOf z + Ω'.length - d := by
      intro z hz
      rw [hΩ2_eq, CyclicSublist.idxOf_rotate hΩ' d hz, Nat.mod_eq_of_lt hd_lt]
      have hzi := List.idxOf_lt_length_iff.mpr hz
      split_ifs with hle
      · have h1 : Ω'.idxOf z + (Ω'.length - d) = (Ω'.idxOf z - d) + Ω'.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have h1 : Ω'.idxOf z + (Ω'.length - d) = Ω'.idxOf z + Ω'.length - d := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
    have ha0_2 : Ω2.idxOf (a ⟨0, by omega⟩) = Ω'.length - d := by
      rw [hidx2 _ (haΩ _)]; simp only [ha0, show ¬ d ≤ 0 by omega, ↓reduceIte, Nat.zero_add]
    have ha_2 : ∀ i : Fin m, 1 ≤ i.1 → Ω2.idxOf (a i) = Ω'.idxOf (a i) - d := fun i hi => by
      rw [hidx2 _ (haΩ i)]; simp only [hd_def, ha_ge1 i hi, ↓reduceIte]
    have hb_2 : ∀ j : Fin m, Ω2.idxOf (b j) = Ω'.idxOf (b j) - d := fun j => by
      rw [hidx2 _ (hbΩ j)]; have h1 := ha_lt_b0 ⟨1, by omega⟩; have h2 := hb_ge_b0 j
      simp only [show d ≤ Ω'.idxOf (b j) by omega, ↓reduceIte]
    have hw1_2 : Ω2.idxOf w₁ = Ω'.idxOf w₁ - d := by rw [hidx2 _ hw1Ω]; simp only [show d ≤ Ω'.idxOf w₁ by omega, ↓reduceIte]
    have hw2_2 : Ω2.idxOf w₂ = Ω'.idxOf w₂ - d := by
      rw [hidx2 _ hw2Ω]; have h1 := ha_lt_b0 ⟨1, by omega⟩; simp only [show d ≤ Ω'.idxOf w₂ by omega, ↓reduceIte]
    let t := Ω2.idxOf (b ⟨1, by omega⟩)
    have ht_def : t = Ω2.idxOf (b ⟨1, by omega⟩) := rfl
    have ht_le : t ≤ Ω.length := by
      have := List.idxOf_lt_length_iff.mpr (show b ⟨1, by omega⟩ ∈ Ω2 from (by rw [hΩ2_eq]; exact List.mem_rotate.mpr (hbΩ _)))
      rw [List.length_rotate] at this; omega
    have hmem2 : ∀ z ∈ Ω', z ∈ Ω2 := fun z hz => (by rw [hΩ2_eq]; exact List.mem_rotate.mpr hz)
    have hlt_len : ∀ j : Fin m, Ω'.idxOf (b j) < Ω'.length := fun j => List.idxOf_lt_length_iff.mpr (hbΩ j)
    refine isCrookedPairing_of_split hΩ (Ω' := Ω2) rfl t ht_le hnd'
      (a ⟨1, by omega⟩) (b ⟨0, by omega⟩) (b ⟨1, by omega⟩) (a ⟨0, by omega⟩)
      (fun p hp => by
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
        · right; refine ⟨hmem2 _ hw1Ω, ?_, hmem2 _ (haΩ _), ?_⟩
          · dsimp only [t]; rw [hw1_2, hb_2]; omega
          · dsimp only [t]; rw [ha0_2, hb_2]; have := hlt_len ⟨1, by omega⟩; omega
        · right; refine ⟨hmem2 _ (hbΩ _), ?_, hmem2 _ hw2Ω, ?_⟩
          · dsimp only [t]; rw [hb_2, hb_2]; omega
          · dsimp only [t]; rw [hw2_2, hb_2]; omega
        · left
          have hπi : 1 ≤ (π i).1 := by
            have hne : π i ≠ π ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val (π.injective h); dsimp only at this; omega
            have : (π i).1 ≠ 0 := fun h => hne (Fin.ext (by omega)); omega
          refine ⟨hmem2 _ (haΩ i), ?_, hmem2 _ (hbΩ _), ?_⟩
          · dsimp only [t]; rw [ha_2 i hi, hb_2]; have := ha_lt_b0 i; omega
          · dsimp only [t]; rw [hb_2, hb_2]; have := hb_ge1 (π i) hπi; omega)
      (ha_mem ⟨1, by omega⟩) (by dsimp only [t]; rw [ha_2 _ (le_refl _), hb_2]; have := ha_lt_b0 ⟨1, by omega⟩; omega)
      (fun _ _ _ => by rw [ha_2 _ (le_refl _)]; dsimp only [d]; omega)
      (hb_mem ⟨0, by omega⟩) (by dsimp only [t]; rw [hb_2, hb_2]; omega)
      (fun z hz hlt => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · dsimp only [t] at hlt; rw [ha0_2, hb_2] at hlt; have := hlt_len ⟨1, by omega⟩; omega
        · exact le_refl _
        · rw [hw1_2, hb_2]; omega
        · dsimp only [t] at hlt; rw [hw2_2, hb_2] at hlt; omega
        · rw [ha_2 i hi, hb_2]; have := ha_lt_b0 i; omega
        · dsimp only [t] at hlt; rw [hb_2, hb_2] at hlt; have := hb_ge1 j hj; omega)
      (hb_mem ⟨1, by omega⟩) (le_refl _)
      (fun z hz hge => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · rw [ha0_2, hb_2]; have := hlt_len ⟨1, by omega⟩; omega
        · dsimp only [t] at hge; rw [hb_2, hb_2] at hge; omega
        · dsimp only [t] at hge; rw [hw1_2, hb_2] at hge; omega
        · rw [hw2_2, hb_2]; omega
        · dsimp only [t] at hge; rw [ha_2 i hi, hb_2] at hge; have := ha_lt_b0 i; omega
        · rw [hb_2, hb_2]; have := hb_ge1 j hj; omega)
      (ha_mem ⟨0, by omega⟩) (by dsimp only [t]; rw [ha0_2, hb_2]; have := hlt_len ⟨1, by omega⟩; omega)
      (fun z hz hge => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · exact le_refl _
        · dsimp only [t] at hge; rw [hb_2, hb_2] at hge; omega
        · dsimp only [t] at hge; rw [hw1_2, hb_2] at hge; omega
        · rw [ha0_2, hw2_2]; have := List.idxOf_lt_length_iff.mpr hw2Ω; omega
        · dsimp only [t] at hge; rw [ha_2 i hi, hb_2] at hge; have := ha_lt_b0 i; omega
        · rw [ha0_2, hb_2]; have := hlt_len j; omega)
      (fun p hp heq => by
        rw [Sym2.eq_iff] at heq
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := congrArg Fin.val (ha_inj h1); dsimp only at this; omega
          · exact hw1_notA _ h2
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw2_notA _ h1
          · exact hw2_notA _ h1
        · rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hab_ne _ _ h2.symm
          · exact hab_ne _ _ h2.symm)
      (fun p hp heq => by
        rw [Sym2.eq_iff] at heq
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hab_ne _ _ h1
          · exact hab_ne _ _ h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw2_notB _ h1
          · exact hw2_notB _ h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hab_ne _ _ h1
          · exact hab_ne _ _ h1)
  · -- Case 1: `w₁ ∈ (b 1, b (m-1))` and `w₂ ∈ (a 1, a (m-1))`!
    -- Split directly in `Ω'` at `t = idxOf (b 0)`:
    -- Left = `A ∪ {w₂}` (`lmin = a 0`, `lmax = a (m-1)`), Right = `B ∪ {w₁}` (`rmin = b 0`, `rmax = b (m-1)`).
    let t := Ω'.idxOf (b ⟨0, by omega⟩)
    have ht_def : t = Ω'.idxOf (b ⟨0, by omega⟩) := rfl
    have ht_le : t ≤ Ω.length := by
      have := List.idxOf_lt_length_iff.mpr (hbΩ ⟨0, by omega⟩); rw [List.length_rotate] at this; omega
    refine isCrookedPairing_of_split hΩ (Ω' := Ω') rfl t ht_le hnd'
      (a ⟨0, by omega⟩) (a ⟨m - 1, by omega⟩) (b ⟨0, by omega⟩) (b ⟨m - 1, by omega⟩)
      (fun p hp => by
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, _, rfl⟩
        · left; exact ⟨haΩ _, ha_lt_b0 _, hw1Ω, by dsimp only [t]; omega⟩
        · left; exact ⟨hw2Ω, by dsimp only [t]; omega, hbΩ _, le_refl _⟩
        · left; exact ⟨haΩ i, ha_lt_b0 i, hbΩ _, hb_ge_b0 _⟩)
      (ha_mem ⟨0, by omega⟩) (ha_lt_b0 _)
      (fun _ _ _ => by rw [ha0]; exact Nat.zero_le _)
      (ha_mem ⟨m - 1, by omega⟩) (ha_lt_b0 _)
      (fun z hz hlt => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
        · exact ha_le_m1 _
        · dsimp only [t] at hlt; omega
        · dsimp only [t] at hlt; omega
        · omega
        · exact ha_le_m1 i
        · have := hb_ge_b0 j; dsimp only [t] at hlt; omega)
      (hb_mem ⟨0, by omega⟩) (le_refl _)
      (fun z hz hge => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
        · have := ha_lt_b0 ⟨0, by omega⟩; dsimp only [t] at hge; omega
        · exact le_refl _
        · omega
        · dsimp only [t] at hge; omega
        · have := ha_lt_b0 i; dsimp only [t] at hge; omega
        · exact hb_ge_b0 j)
      (hb_mem ⟨m - 1, by omega⟩) (hb_ge_b0 _)
      (fun z hz hge => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
        · have := ha_lt_b0 ⟨0, by omega⟩; dsimp only [t] at hge; omega
        · exact hb_le_m1 _
        · omega
        · dsimp only [t] at hge; omega
        · have := ha_lt_b0 i; dsimp only [t] at hge; omega
        · exact hb_le_m1 j)
      (fun p hp heq => by
        rw [Sym2.eq_iff] at heq
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hw1_notB _ h2
          · exact hab_ne _ _ h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw2_notA _ h1
          · exact hw2_notB _ h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val (ha_inj h1); dsimp only at this; omega
          · exact hab_ne _ _ h1)
      (fun p hp heq => by
        rw [Sym2.eq_iff] at heq
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val (ha_inj h1); dsimp only at this; omega
          · exact hab_ne _ _ h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw2_notA _ h1
          · exact hw2_notB _ h1
        · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · have h1' := congrArg Fin.val (hb_inj h2); dsimp only at h1'
            have hne : π i ≠ π ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val (π.injective h); dsimp only at this; omega
            exact hne (Fin.ext (by omega))
          · exact hab_ne _ _ h1)
  · -- Case 3: `w₁, w₂ ∈ (b 1, b (m-1))`!
    -- Split directly in `Ω'` at `t = idxOf (b 1)`:
    -- Left = `A ∪ {b 0}` (`lmin = a 0`, `lmax = b 0`), Right = `(B \ {b 0}) ∪ {w₁, w₂}` (`rmin = b 1`, `rmax = b (m-1)`).
    let t := Ω'.idxOf (b ⟨1, by omega⟩)
    have ht_def : t = Ω'.idxOf (b ⟨1, by omega⟩) := rfl
    have ht_le : t ≤ Ω.length := by
      have := List.idxOf_lt_length_iff.mpr (hbΩ ⟨1, by omega⟩); rw [List.length_rotate] at this; omega
    refine isCrookedPairing_of_split hΩ (Ω' := Ω') rfl t ht_le hnd'
      (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) (b ⟨1, by omega⟩) (b ⟨m - 1, by omega⟩)
      (fun p hp => by
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
        · left; exact ⟨haΩ _, lt_trans (ha_lt_b0 _) hb01, hw1Ω, le_of_lt hw1_lo⟩
        · right; exact ⟨hbΩ _, hb01, hw2Ω, le_of_lt hw2_lo⟩
        · left
          have hπi : 1 ≤ (π i).1 := by
            have hne : π i ≠ π ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val (π.injective h); dsimp only at this; omega
            have : (π i).1 ≠ 0 := fun h => hne (Fin.ext (by omega)); omega
          exact ⟨haΩ i, lt_trans (ha_lt_b0 i) hb01, hbΩ _, hb_ge1 (π i) hπi⟩)
      (ha_mem ⟨0, by omega⟩) (lt_trans (ha_lt_b0 _) hb01)
      (fun _ _ _ => by rw [ha0]; exact Nat.zero_le _)
      (hb_mem ⟨0, by omega⟩) hb01
      (fun z hz hlt => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩
        · exact le_of_lt (ha_lt_b0 _)
        · exact le_refl _
        · dsimp only [t] at hlt; omega
        · dsimp only [t] at hlt; omega
        · exact le_of_lt (ha_lt_b0 i)
        · have := hb_ge1 j hj; dsimp only [t] at hlt; omega)
      (hb_mem ⟨1, by omega⟩) (le_refl _)
      (fun z hz hge => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩
        · have := lt_trans (ha_lt_b0 ⟨0, by omega⟩) hb01; dsimp only [t] at hge; omega
        · dsimp only [t] at hge; omega
        · exact le_of_lt hw1_lo
        · exact le_of_lt hw2_lo
        · have := lt_trans (ha_lt_b0 i) hb01; dsimp only [t] at hge; omega
        · exact hb_ge1 j hj)
      (hb_mem ⟨m - 1, by omega⟩) (hb_ge1 ⟨m - 1, by omega⟩ (show 1 ≤ m - 1 by omega))
      (fun z hz hge => by
        rcases hpe_class z hz with rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
        · have := lt_trans (ha_lt_b0 ⟨0, by omega⟩) hb01; dsimp only [t] at hge; omega
        · dsimp only [t] at hge; omega
        · exact le_of_lt hw1_hi
        · exact le_of_lt hw2_hi
        · have := lt_trans (ha_lt_b0 i) hb01; dsimp only [t] at hge; omega
        · exact hb_le_m1 j)
      (fun p hp heq => by
        rw [Sym2.eq_iff] at heq
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hw1_notB _ h2
          · exact hab_ne _ _ h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw2_notA _ h1
          · exact hw2_notB _ h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val (ha_inj h1); dsimp only at this; omega
          · exact hab_ne _ _ h1)
      (fun p hp heq => by
        rw [Sym2.eq_iff] at heq
        rcases (hmem_iff p).mp hp with rfl | rfl | ⟨i, _, rfl⟩
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hab_ne _ _ h1
          · exact hab_ne _ _ h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hw2_notB _ h1
          · exact hw2_notB _ h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hab_ne _ _ h1
          · exact hab_ne _ _ h1)

/-- Double-restriction crookedness for Type 1 (`k = m - 1, π (m - 1) = m - 1`, `m ≥ 3`, `w₁ ≠ w₂`
both in `(a_0, a_{m-2}) ∪ (b_0, b_{m-2})`), derived from `double_crop_type0` by reversing `Ω`! -/
private theorem double_crop_type1 {Ω : List ℕ} (hΩ : Ω.Nodup) {r m : ℕ} (hm3 : 3 ≤ m)
    (a b : Fin m → ℕ) (π : Equiv.Perm (Fin m))
    (haΩ : ∀ i, a i ∈ Ω.rotate r) (hbΩ : ∀ j, b j ∈ Ω.rotate r)
    (ha_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (a j))
    (hab_lt : (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩) < (Ω.rotate r).idxOf (b ⟨0, by omega⟩))
    (hb_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (b i) < (Ω.rotate r).idxOf (b j))
    (hπm : (π ⟨m - 1, by omega⟩).1 = m - 1)
    {w₁ w₂ : ℕ} (hw1Ω : w₁ ∈ Ω.rotate r) (hw2Ω : w₂ ∈ Ω.rotate r)
    (hw1_notA : ∀ i, w₁ ≠ a i) (hw1_notB : ∀ j, w₁ ≠ b j)
    (hw2_notA : ∀ i, w₂ ≠ a i) (hw2_notB : ∀ j, w₂ ≠ b j)
    (hw12 : w₁ ≠ w₂)
    (hw1_loc : ((Ω.rotate r).idxOf (a ⟨0, by omega⟩) < (Ω.rotate r).idxOf w₁ ∧
                (Ω.rotate r).idxOf w₁ < (Ω.rotate r).idxOf (a ⟨m - 2, by omega⟩)) ∨
               ((Ω.rotate r).idxOf (b ⟨0, by omega⟩) < (Ω.rotate r).idxOf w₁ ∧
                (Ω.rotate r).idxOf w₁ < (Ω.rotate r).idxOf (b ⟨m - 2, by omega⟩)))
    (hw2_loc : ((Ω.rotate r).idxOf (a ⟨0, by omega⟩) < (Ω.rotate r).idxOf w₂ ∧
                (Ω.rotate r).idxOf w₂ < (Ω.rotate r).idxOf (a ⟨m - 2, by omega⟩)) ∨
               ((Ω.rotate r).idxOf (b ⟨0, by omega⟩) < (Ω.rotate r).idxOf w₂ ∧
                (Ω.rotate r).idxOf w₂ < (Ω.rotate r).idxOf (b ⟨m - 2, by omega⟩))) :
    IsCrookedPairing Ω (((bijectionPairs a b π).eraseIdx (m - 1)) ++ [(a ⟨m - 1, by omega⟩, w₁), (w₂, b ⟨m - 1, by omega⟩)]) := by
  set Ω' := Ω.rotate r
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hΩr : Ω.reverse.Nodup := List.nodup_reverse.mpr hΩ
  -- Reverse `Ω'`: `Ω'.reverse = Ω.reverse.rotate r'`, then rotate so `b (m - 1)` is at index 0!
  let revFin : Fin m ≃ Fin m :=
    { toFun := fun i => ⟨m - 1 - i.1, by omega⟩
      invFun := fun i => ⟨m - 1 - i.1, by omega⟩
      left_inv := fun i => Fin.ext (show m - 1 - (m - 1 - i.1) = i.1 by omega)
      right_inv := fun i => Fin.ext (show m - 1 - (m - 1 - i.1) = i.1 by omega) }
  let a' : Fin m → ℕ := fun i => b (revFin i)
  let b' : Fin m → ℕ := fun j => a (revFin j)
  let π' : Equiv.Perm (Fin m) := (revFin.trans π.symm).trans revFin
  have hΩ'_rev : ∃ r1, Ω.reverse.rotate r1 = Ω'.reverse := by
    rcases Nat.eq_zero_or_pos Ω.length with h0 | hpos
    · have := List.eq_nil_of_length_eq_zero h0; subst this; exact ⟨0, by simp [Ω']⟩
    · refine ⟨Ω.length - r % Ω.length, ?_⟩
      dsimp only [Ω']
      rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod]
      rw [List.length_reverse]
      have hmod : (Ω.length - r % Ω.length) % Ω.length = if r % Ω.length = 0 then 0 else Ω.length - r % Ω.length := by
        split_ifs with h0
        · rw [h0, Nat.sub_zero, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      split_ifs with h0
      · simp [h0]
      · rw [List.reverse_append, List.reverse_take, List.reverse_drop]
  rcases hΩ'_rev with ⟨r1, hr1⟩
  have hidx_rev : ∀ z ∈ Ω', Ω'.reverse.idxOf z = Ω'.length - 1 - Ω'.idxOf z := by
    intro z hz
    have hi := List.idxOf_lt_length_iff.mpr hz
    have hidx : Ω'.length - 1 - Ω'.idxOf z < Ω'.reverse.length := by rw [List.length_reverse]; omega
    have hget : Ω'.reverse[Ω'.length - 1 - Ω'.idxOf z]'hidx = z := by
      rw [List.getElem_reverse]
      have : Ω'.length - 1 - (Ω'.length - 1 - Ω'.idxOf z) = Ω'.idxOf z := by omega
      simp only [this, List.getElem_idxOf]
    have h := List.Nodup.idxOf_getElem (List.nodup_reverse.mpr hΩ') _ hidx
    rwa [hget] at h
  let d := Ω'.reverse.idxOf (a' ⟨0, by omega⟩)
  have ha'0_mem : a' ⟨0, by omega⟩ ∈ Ω'.reverse := List.mem_reverse.mpr (hbΩ _)
  have hd_lt : d < Ω'.reverse.length := List.idxOf_lt_length_iff.mpr ha'0_mem
  let Ω2 := Ω.reverse.rotate (r1 + d)
  have hΩ2_eq : Ω2 = Ω'.reverse.rotate d := by dsimp only [Ω2]; rw [← List.rotate_rotate, hr1]
  have hidx2 : ∀ z ∈ Ω', Ω'.reverse.idxOf (a' ⟨0, by omega⟩) ≤ Ω'.reverse.idxOf z →
      Ω2.idxOf z = Ω'.reverse.idxOf z - d := by
    intro z hz hle
    have hzr : z ∈ Ω'.reverse := List.mem_reverse.mpr hz
    rw [hΩ2_eq, CyclicSublist.idxOf_rotate (List.nodup_reverse.mpr hΩ') d hzr, Nat.mod_eq_of_lt hd_lt]
    have hzi := List.idxOf_lt_length_iff.mpr hzr
    have h1 : Ω'.reverse.idxOf z + (Ω'.reverse.length - d) = (Ω'.reverse.idxOf z - d) + Ω'.reverse.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hle_bm : ∀ z ∈ Ω', Ω'.idxOf z ≤ Ω'.idxOf (b ⟨m - 1, by omega⟩) →
      Ω'.reverse.idxOf (a' ⟨0, by omega⟩) ≤ Ω'.reverse.idxOf z := by
    intro z hz hle
    have h0 : revFin ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := Fin.ext (show m - 1 - 0 = m - 1 by omega)
    change Ω'.reverse.idxOf (b (revFin ⟨0, by omega⟩)) ≤ _
    rw [h0, hidx_rev z hz, hidx_rev _ (hbΩ _)]; omega
  have hmem2 : ∀ z ∈ Ω', z ∈ Ω2 := fun z hz => (by rw [hΩ2_eq]; exact List.mem_rotate.mpr (List.mem_reverse.mpr hz))
  have ha_le_bm : ∀ i : Fin m, Ω'.idxOf (a i) ≤ Ω'.idxOf (b ⟨m - 1, by omega⟩) := fun i => by
    have h1 : Ω'.idxOf (a i) ≤ Ω'.idxOf (a ⟨m - 1, by omega⟩) := by
      by_cases hi : i = ⟨m - 1, by omega⟩; rw [hi]
      exact le_of_lt (ha_mono i ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := i.2; have hne_v := Fin.val_ne_of_ne hi; dsimp only at hne_v ⊢; omega)))
    have h2 : Ω'.idxOf (b ⟨0, by omega⟩) ≤ Ω'.idxOf (b ⟨m - 1, by omega⟩) :=
      le_of_lt (hb_mono ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    omega
  have hb_le_bm : ∀ j : Fin m, Ω'.idxOf (b j) ≤ Ω'.idxOf (b ⟨m - 1, by omega⟩) := fun j => by
    by_cases hj : j = ⟨m - 1, by omega⟩; rw [hj]
    exact le_of_lt (hb_mono j ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; have hne_v := Fin.val_ne_of_ne hj; dsimp only at hne_v ⊢; omega)))
  have hw_le_bm : ∀ w, w ∈ Ω' →
      ((Ω'.idxOf (a ⟨0, by omega⟩) < Ω'.idxOf w ∧ Ω'.idxOf w < Ω'.idxOf (a ⟨m - 2, by omega⟩)) ∨
       (Ω'.idxOf (b ⟨0, by omega⟩) < Ω'.idxOf w ∧ Ω'.idxOf w < Ω'.idxOf (b ⟨m - 2, by omega⟩))) →
      Ω'.idxOf w ≤ Ω'.idxOf (b ⟨m - 1, by omega⟩) := fun w _ hloc => by
    rcases hloc with ⟨_, hhi⟩ | ⟨_, hhi⟩
    · have := ha_le_bm ⟨m - 2, by omega⟩; omega
    · have := hb_le_bm ⟨m - 2, by omega⟩; omega
  have hrev_idx : ∀ z ∈ Ω', Ω'.idxOf z ≤ Ω'.idxOf (b ⟨m - 1, by omega⟩) →
      Ω2.idxOf z = Ω'.idxOf (b ⟨m - 1, by omega⟩) - Ω'.idxOf z := by
    intro z hz hle
    rw [hidx2 z hz (hle_bm z hz hle)]
    dsimp only [d, a']
    have h0 : revFin ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := Fin.ext (show m - 1 - 0 = m - 1 by omega)
    rw [h0, hidx_rev z hz, hidx_rev _ (hbΩ _)]
    have hbm := List.idxOf_lt_length_iff.mpr (hbΩ ⟨m - 1, by omega⟩)
    omega
  have hπ'0 : (π' ⟨0, by omega⟩).1 = 0 := by
    change (revFin (π.symm (revFin ⟨0, by omega⟩))).1 = 0
    have h0 : revFin ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := Fin.ext (show m - 1 - 0 = m - 1 by omega)
    have hs : π.symm ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
      apply π.injective; rw [π.apply_symm_apply]; exact Fin.ext (show m - 1 = (π ⟨m - 1, by omega⟩).1 by omega)
    rw [h0, hs]; show m - 1 - (m - 1) = 0; omega
  have hcr_rev := double_crop_type0 hΩr (r := r1 + d) hm3 a' b' π'
    (fun i => hmem2 _ (hbΩ _)) (fun j => hmem2 _ (haΩ _))
    (by
      change Ω2.idxOf (b (revFin ⟨0, by omega⟩)) = 0
      rw [hrev_idx _ (hbΩ _) (hb_le_bm _)]
      have h0 : revFin ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := Fin.ext (show m - 1 - 0 = m - 1 by omega)
      rw [h0, Nat.sub_self])
    (fun i j hij => by
      change Ω2.idxOf (b (revFin i)) < Ω2.idxOf (b (revFin j))
      rw [hrev_idx _ (hbΩ _) (hb_le_bm _), hrev_idx _ (hbΩ _) (hb_le_bm _)]
      have h1 := hb_mono (revFin j) (revFin i) (Fin.mk_lt_mk.mpr (show m - 1 - j.1 < m - 1 - i.1 by omega))
      have h2 := hb_le_bm (revFin i); omega)
    (by
      change Ω2.idxOf (b (revFin ⟨m - 1, by omega⟩)) < Ω2.idxOf (a (revFin ⟨0, by omega⟩))
      rw [hrev_idx _ (hbΩ _) (hb_le_bm _), hrev_idx _ (haΩ _) (ha_le_bm _)]
      have h1 : revFin ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (show m - 1 - (m - 1) = 0 by omega)
      have h2 : revFin ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := Fin.ext (show m - 1 - 0 = m - 1 by omega)
      rw [h1, h2]; have := hb_le_bm ⟨0, by omega⟩; omega)
    (fun i j hij => by
      change Ω2.idxOf (a (revFin i)) < Ω2.idxOf (a (revFin j))
      rw [hrev_idx _ (haΩ _) (ha_le_bm _), hrev_idx _ (haΩ _) (ha_le_bm _)]
      have h1 := ha_mono (revFin j) (revFin i) (Fin.mk_lt_mk.mpr (show m - 1 - j.1 < m - 1 - i.1 by omega))
      have h2 := ha_le_bm (revFin i); omega)
    hπ'0
    (hmem2 _ hw2Ω) (hmem2 _ hw1Ω)
    (fun i => hw2_notB _) (fun j => hw2_notA _)
    (fun i => hw1_notB _) (fun j => hw1_notA _)
    hw12.symm
    (by
      rcases hw2_loc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · right
        change Ω2.idxOf (a (revFin ⟨1, by omega⟩)) < Ω2.idxOf w₂ ∧ Ω2.idxOf w₂ < Ω2.idxOf (a (revFin ⟨m - 1, by omega⟩))
        rw [hrev_idx _ (haΩ _) (ha_le_bm _), hrev_idx _ hw2Ω (hw_le_bm w₂ hw2Ω (Or.inl ⟨hlo, hhi⟩)),
            hrev_idx _ (haΩ _) (ha_le_bm _)]
        have h1 : revFin ⟨1, by omega⟩ = ⟨m - 2, by omega⟩ := Fin.ext (show m - 1 - 1 = m - 2 by omega)
        have h2 : revFin ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (show m - 1 - (m - 1) = 0 by omega)
        rw [h1, h2]; have := ha_le_bm ⟨m - 2, by omega⟩; omega
      · left
        change Ω2.idxOf (b (revFin ⟨1, by omega⟩)) < Ω2.idxOf w₂ ∧ Ω2.idxOf w₂ < Ω2.idxOf (b (revFin ⟨m - 1, by omega⟩))
        rw [hrev_idx _ (hbΩ _) (hb_le_bm _), hrev_idx _ hw2Ω (hw_le_bm w₂ hw2Ω (Or.inr ⟨hlo, hhi⟩)),
            hrev_idx _ (hbΩ _) (hb_le_bm _)]
        have h1 : revFin ⟨1, by omega⟩ = ⟨m - 2, by omega⟩ := Fin.ext (show m - 1 - 1 = m - 2 by omega)
        have h2 : revFin ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (show m - 1 - (m - 1) = 0 by omega)
        rw [h1, h2]; have := hb_le_bm ⟨m - 2, by omega⟩; omega)
    (by
      rcases hw1_loc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · right
        change Ω2.idxOf (a (revFin ⟨1, by omega⟩)) < Ω2.idxOf w₁ ∧ Ω2.idxOf w₁ < Ω2.idxOf (a (revFin ⟨m - 1, by omega⟩))
        rw [hrev_idx _ (haΩ _) (ha_le_bm _), hrev_idx _ hw1Ω (hw_le_bm w₁ hw1Ω (Or.inl ⟨hlo, hhi⟩)),
            hrev_idx _ (haΩ _) (ha_le_bm _)]
        have h1 : revFin ⟨1, by omega⟩ = ⟨m - 2, by omega⟩ := Fin.ext (show m - 1 - 1 = m - 2 by omega)
        have h2 : revFin ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (show m - 1 - (m - 1) = 0 by omega)
        rw [h1, h2]; have := ha_le_bm ⟨m - 2, by omega⟩; omega
      · left
        change Ω2.idxOf (b (revFin ⟨1, by omega⟩)) < Ω2.idxOf w₁ ∧ Ω2.idxOf w₁ < Ω2.idxOf (b (revFin ⟨m - 1, by omega⟩))
        rw [hrev_idx _ (hbΩ _) (hb_le_bm _), hrev_idx _ hw1Ω (hw_le_bm w₁ hw1Ω (Or.inr ⟨hlo, hhi⟩)),
            hrev_idx _ (hbΩ _) (hb_le_bm _)]
        have h1 : revFin ⟨1, by omega⟩ = ⟨m - 2, by omega⟩ := Fin.ext (show m - 1 - 1 = m - 2 by omega)
        have h2 : revFin ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (show m - 1 - (m - 1) = 0 by omega)
        rw [h1, h2]; have := hb_le_bm ⟨m - 2, by omega⟩; omega)
  rw [IsCrookedPairing.reverse_iff hΩ] at hcr_rev
  -- Show unordered-pair permutation between the two double-restricted lists!
  have hperm : ((((bijectionPairs a' b' π').eraseIdx 0) ++ [(a' ⟨0, by omega⟩, w₂), (w₁, b' ⟨0, by omega⟩)]).map
      fun p => s(p.1, p.2)).Perm
      ((((bijectionPairs a b π).eraseIdx (m - 1)) ++ [(a ⟨m - 1, by omega⟩, w₁), (w₂, b ⟨m - 1, by omega⟩)]).map
      fun p => s(p.1, p.2)) := by
    simp only [List.map_append, List.map_cons, List.map_nil]
    apply List.Perm.append
    · -- Permutation of the `m - 1` untouched pairs!
      have hl : ((bijectionPairs a' b' π').eraseIdx 0).map (fun p => s(p.1, p.2)) =
          List.ofFn fun i : Fin (m - 1) => s(b (revFin ⟨i.1 + 1, by omega⟩), a (π.symm (revFin ⟨i.1 + 1, by omega⟩))) := by
        apply List.ext_getElem
        · rw [List.length_map, List.length_eraseIdx_of_lt (by simp [bijectionPairs]; omega)]; simp [bijectionPairs]
        · intro j hj1 hj2
          rw [List.getElem_map, List.getElem_eraseIdx, dite_eq_right (Nat.not_lt_zero _)]
          simp only [bijectionPairs, List.getElem_ofFn, a', b', π', Equiv.trans_apply]
          have hrr : ∀ x, revFin (revFin x) = x := fun x => revFin.left_inv x
          rw [hrr]
      have hr : ((bijectionPairs a b π).eraseIdx (m - 1)).map (fun p => s(p.1, p.2)) =
          List.ofFn fun i : Fin (m - 1) => s(a ⟨i.1, by omega⟩, b (π ⟨i.1, by omega⟩)) := by
        apply List.ext_getElem
        · rw [List.length_map, List.length_eraseIdx_of_lt (by simp [bijectionPairs]; omega)]; simp [bijectionPairs]
        · intro j hj1 hj2
          have hj' : j < m - 1 := by simpa using hj2
          rw [List.getElem_map, List.getElem_eraseIdx, dite_eq_left hj']
          simp [bijectionPairs]
      rw [hl, hr]
      -- Construct bijection `σ : Fin (m - 1) ≃ Fin (m - 1)` sending `i ↦ π.symm (revFin (i + 1))`!
      have hlt_m1 : ∀ i : Fin (m - 1), (π.symm (revFin ⟨i.1 + 1, by omega⟩)).1 < m - 1 := by
        intro i; by_contra hge
        have heq : π.symm (revFin ⟨i.1 + 1, by omega⟩) = ⟨m - 1, by omega⟩ :=
          Fin.ext (show (π.symm (revFin ⟨i.1 + 1, by omega⟩)).1 = m - 1 by
            have := (π.symm (revFin ⟨i.1 + 1, by omega⟩)).2; omega)
        have h' := congrArg π heq; rw [π.apply_symm_apply] at h'
        have hv := congrArg Fin.val h'; rw [hπm] at hv; simp only [revFin, Equiv.coe_fn_mk] at hv; have := i.2; omega
      let σFun : Fin (m - 1) → Fin (m - 1) := fun i => ⟨(π.symm (revFin ⟨i.1 + 1, by omega⟩)).1, hlt_m1 i⟩
      have hσ_inj : Function.Injective σFun := fun i j hij => by
        have hv0 : (σFun i).1 = (σFun j).1 := congrArg Fin.val hij
        dsimp only [σFun] at hv0
        have h1 : π.symm (revFin ⟨i.1 + 1, by omega⟩) = π.symm (revFin ⟨j.1 + 1, by omega⟩) := Fin.ext hv0
        have h2 := revFin.injective (π.symm.injective h1)
        have hv := congrArg Fin.val h2; dsimp only at hv; exact Fin.ext (show i.1 = j.1 by omega)
      let σ : Equiv.Perm (Fin (m - 1)) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
      have hcomp : (fun i : Fin (m - 1) => s(b (revFin ⟨i.1 + 1, by omega⟩), a (π.symm (revFin ⟨i.1 + 1, by omega⟩)))) =
          (fun j : Fin (m - 1) => s(a ⟨j.1, by omega⟩, b (π ⟨j.1, by omega⟩))) ∘ σ := by
        funext i; simp only [Function.comp_apply, σ, Equiv.ofBijective_apply, σFun]
        have hπ_back : π ⟨(π.symm (revFin ⟨i.1 + 1, by omega⟩)).1, (π.symm (revFin ⟨i.1 + 1, by omega⟩)).2⟩ =
            revFin ⟨i.1 + 1, by omega⟩ := π.apply_symm_apply _
        rw [hπ_back, Sym2.eq_swap]
      rw [hcomp]
      exact Equiv.Perm.ofFn_comp_perm σ _
    · have h0 : revFin ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := Fin.ext (show m - 1 - 0 = m - 1 by omega)
      change [s(b (revFin ⟨0, by omega⟩), w₂), s(w₁, a (revFin ⟨0, by omega⟩))].Perm _
      rw [h0]
      have hsw1 : s(b ⟨m - 1, by omega⟩, w₂) = s(w₂, b ⟨m - 1, by omega⟩) := Sym2.eq_swap
      have hsw2 : s(w₁, a ⟨m - 1, by omega⟩) = s(a ⟨m - 1, by omega⟩, w₁) := Sym2.eq_swap
      rw [hsw1, hsw2]
      exact List.Perm.swap _ _ []
  exact (IsCrookedPairing.of_unordered_perm hperm).mp hcr_rev

public section

/-- **`[KTW, Lemma 3.4]`** (`[RS9, (3.2)]`, pairing form): if a single fresh society vertex
`w ∈ Ω \ pairEnds pairs` cannot replace either endpoint of `pairs[idx]` while preserving
`IsCrookedPairing Ω`, then `3 ≤ pairs.length` and `pairs[idx]` crosses every other pair in `pairs`.
-/
theorem ktw_lemma_3_4_pairing {Ω : List ℕ} (hΩ : Ω.Nodup) {pairs : List (ℕ × ℕ)}
    (h : IsCrookedPairing Ω pairs) (idx : Fin pairs.length) {w : ℕ}
    (hwΩ : w ∈ Ω) (hw_not : w ∉ pairEnds pairs)
    (hno1 : ¬ IsCrookedPairing Ω (pairs.set idx.1 (pairs[idx].1, w)))
    (hno2 : ¬ IsCrookedPairing Ω (pairs.set idx.1 (w, pairs[idx].2))) :
    3 ≤ pairs.length ∧
    ∀ j : Fin pairs.length, j ≠ idx →
      Crosses Ω pairs[idx].1 pairs[idx].2 pairs[j].1 pairs[j].2 := by
  have hm2 : 2 ≤ pairs.length := by
    by_contra hlt
    have hm1 : pairs.length = 1 := by have := idx.2; omega
    rcases List.length_eq_one_iff.mp hm1 with ⟨p, hpeq⟩
    have hp : p ∈ pairs := by rw [hpeq]; exact List.mem_cons_self ..
    apply h.2 p hp
    left; intro z hz; simp [pairEnds, hpeq] at hz
    rcases hz with rfl | rfl; exact cyclicBetween_irrefl_left; exact cyclicBetween_irrefl_right
  rcases crooked_banks_rotated hΩ hm2 h with
    ⟨r, a, b, π, e, haΩ, hbΩ, ha0, ha_mono, hab_lt, hb_mono, hπ0, hπm, hord, hmatch⟩
  have hperm_set : ∀ (q : ℕ × ℕ),
      ((pairs.set idx.1 q).map fun p => s(p.1, p.2)).Perm
        (((bijectionPairs a b π).set (e idx).1 q).map fun p => s(p.1, p.2)) := by
    intro q
    have hl : (pairs.set idx.1 q).map (fun p => s(p.1, p.2)) =
        List.ofFn fun k : Fin pairs.length => if k = idx then s(q.1, q.2) else s(a (e k), b (π (e k))) := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2; simp only [List.getElem_map, List.getElem_ofFn]
      by_cases hji : j = idx.1
      · subst hji; simp [List.getElem_set_self]
      · have hne : (⟨j, by simpa using hj1⟩ : Fin pairs.length) ≠ idx := fun h => hji (congrArg Fin.val h)
        rw [List.getElem_set_ne (Ne.symm hji)]; simp only [hne, ↓reduceIte]
        change s(pairs[(⟨j, by simpa using hj1⟩ : Fin pairs.length)].1, pairs[(⟨j, by simpa using hj1⟩ : Fin pairs.length)].2) = _
        rcases hmatch ⟨j, by simpa using hj1⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
    have hr : ((bijectionPairs a b π).set (e idx).1 q).map (fun p => s(p.1, p.2)) =
        List.ofFn fun i : Fin pairs.length => if i = e idx then s(q.1, q.2) else s(a i, b (π i)) := by
      apply List.ext_getElem (by simp [bijectionPairs])
      intro j hj1 hj2; simp only [List.getElem_map, List.getElem_ofFn]
      by_cases hji : j = (e idx).1
      · subst hji; simp [List.getElem_set_self]
      · have hne : (⟨j, by simpa [bijectionPairs] using hj1⟩ : Fin pairs.length) ≠ e idx := fun h => hji (congrArg Fin.val h)
        rw [List.getElem_set_ne (Ne.symm hji)]; simp [bijectionPairs, hne]
    rw [hl, hr]
    have hcomp : (fun k : Fin pairs.length => if k = idx then s(q.1, q.2) else s(a (e k), b (π (e k)))) =
        (fun i : Fin pairs.length => if i = e idx then s(q.1, q.2) else s(a i, b (π i))) ∘ e := by
      funext k; simp only [Function.comp_apply, e.injective.eq_iff]
    rw [hcomp]
    exact Equiv.Perm.ofFn_comp_perm e _
  have hw_notA : ∀ i, w ≠ a i := fun i heq => hw_not (by
    have hmi := hmatch (e.symm i); rw [e.apply_symm_apply] at hmi
    rcases hmi with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm i], List.getElem_mem _, Or.inl (heq.trans h1.symm)⟩
    · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm i], List.getElem_mem _, Or.inr (heq.trans h2.symm)⟩)
  have hw_notB : ∀ j, w ≠ b j := fun j heq => hw_not (by
    have hmi := hmatch (e.symm (π.symm j)); rw [e.apply_symm_apply, π.apply_symm_apply] at hmi
    rcases hmi with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm (π.symm j)], List.getElem_mem _, Or.inr (heq.trans h2.symm)⟩
    · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm (π.symm j)], List.getElem_mem _, Or.inl (heq.trans h1.symm)⟩)
  have hno_bp : ¬ IsCrookedPairing Ω ((bijectionPairs a b π).set (e idx).1 (a (e idx), w)) ∧
      ¬ IsCrookedPairing Ω ((bijectionPairs a b π).set (e idx).1 (w, b (π (e idx)))) := by
    rcases hmatch idx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun hc => hno1 (by rw [h1]; exact (IsCrookedPairing.of_unordered_perm (hperm_set _)).mpr hc),
             fun hc => hno2 (by rw [h2]; exact (IsCrookedPairing.of_unordered_perm (hperm_set _)).mpr hc)⟩
    · refine ⟨fun hc => hno2 ?_, fun hc => hno1 ?_⟩
      · have hsw : (((bijectionPairs a b π).set (e idx).1 (a (e idx), w)).map fun p => s(p.1, p.2)).Perm
            (((bijectionPairs a b π).set (e idx).1 (w, a (e idx))).map fun p => s(p.1, p.2)) := by
          have : (((bijectionPairs a b π).set (e idx).1 (a (e idx), w)).map fun p => s(p.1, p.2)) =
              (((bijectionPairs a b π).set (e idx).1 (w, a (e idx))).map fun p => s(p.1, p.2)) := by
            apply List.ext_getElem (by simp)
            intro j hj1 hj2; simp only [List.getElem_map]
            by_cases hji : j = (e idx).1
            · subst hji; simp [List.getElem_set_self, Sym2.eq_swap]
            · simp [List.getElem_set_ne (Ne.symm hji)]
          rw [this]
        rw [h2]; exact (IsCrookedPairing.of_unordered_perm ((hperm_set _).trans hsw.symm)).mpr hc
      · have hsw : (((bijectionPairs a b π).set (e idx).1 (w, b (π (e idx)))).map fun p => s(p.1, p.2)).Perm
            (((bijectionPairs a b π).set (e idx).1 (b (π (e idx)), w)).map fun p => s(p.1, p.2)) := by
          have : (((bijectionPairs a b π).set (e idx).1 (w, b (π (e idx)))).map fun p => s(p.1, p.2)) =
              (((bijectionPairs a b π).set (e idx).1 (b (π (e idx)), w)).map fun p => s(p.1, p.2)) := by
            apply List.ext_getElem (by simp)
            intro j hj1 hj2; simp only [List.getElem_map]
            by_cases hji : j = (e idx).1
            · subst hji; simp [List.getElem_set_self, Sym2.eq_swap]
            · simp [List.getElem_set_ne (Ne.symm hji)]
          rw [this]
        rw [h1]; exact (IsCrookedPairing.of_unordered_perm ((hperm_set _).trans hsw.symm)).mpr hc
  rcases obstructed_full_classify hΩ hm2 a b π haΩ hbΩ ha0 ha_mono hab_lt hb_mono hπ0 hπm (e idx)
      (List.mem_rotate.mpr hwΩ) hw_notA hw_notB hno_bp.1 hno_bp.2 with ⟨hm3, h0 | h1⟩
  · refine ⟨hm3, fun j hji => ?_⟩
    have hene : e idx ≠ e j := fun hc => hji (e.injective hc).symm
    have hπne : π (e idx) ≠ π (e j) := fun hc => hene (π.injective hc)
    have hcr : Crosses Ω (a (e idx)) (b (π (e idx))) (a (e j)) (b (π (e j))) := by
      rw [Crosses.two_banks_iff hΩ a b hord hene hπne]
      left
      have he0 : e idx = ⟨0, by omega⟩ := Fin.ext h0.1
      have hπ0' : (π (e idx)).1 = 0 := by rw [he0]; exact h0.2.1
      exact ⟨Fin.mk_lt_mk.mpr (show (e idx).1 < (e j).1 by have hne_v := Fin.val_ne_of_ne hene; omega),
             Fin.mk_lt_mk.mpr (show (π (e idx)).1 < (π (e j)).1 by have hne_v := Fin.val_ne_of_ne hπne; omega)⟩
    rcases hmatch idx with ⟨i1, i2⟩ | ⟨i1, i2⟩ <;> rcases hmatch j with ⟨j1, j2⟩ | ⟨j1, j2⟩ <;>
      rw [i1, i2, j1, j2]
    · exact hcr
    · exact hcr.symm_right
    · exact hcr.symm_left
    · exact hcr.symm_left.symm_right
  · refine ⟨hm3, fun j hji => ?_⟩
    have hene : e idx ≠ e j := fun hc => hji (e.injective hc).symm
    have hπne : π (e idx) ≠ π (e j) := fun hc => hene (π.injective hc)
    have hcr : Crosses Ω (a (e idx)) (b (π (e idx))) (a (e j)) (b (π (e j))) := by
      rw [Crosses.two_banks_iff hΩ a b hord hene hπne]
      right
      have hem : e idx = ⟨pairs.length - 1, by omega⟩ := Fin.ext h1.1
      have hπm' : (π (e idx)).1 = pairs.length - 1 := by rw [hem]; exact h1.2.1
      exact ⟨Fin.mk_lt_mk.mpr (show (e j).1 < (e idx).1 by have h1' := (e j).2; have h2' := Fin.val_ne_of_ne hene; omega),
             Fin.mk_lt_mk.mpr (show (π (e j)).1 < (π (e idx)).1 by have h1' := (π (e j)).2; have h2' := Fin.val_ne_of_ne hπne; omega)⟩
    rcases hmatch idx with ⟨i1, i2⟩ | ⟨i1, i2⟩ <;> rcases hmatch j with ⟨j1, j2⟩ | ⟨j1, j2⟩ <;>
      rw [i1, i2, j1, j2]
    · exact hcr
    · exact hcr.symm_right
    · exact hcr.symm_left
    · exact hcr.symm_left.symm_right

/-- **`[KTW, Lemma 3.5]`** (`[RS9, (3.3)]`, pairing form): given a crooked pairing `pairs` on `Ω`
and two fresh distinct society vertices `w₁, w₂ ∈ Ω \ pairEnds pairs` attached to indices
`idx₁, idx₂`, either one of the four single restrictions at `(idx₁, w₁)` or `(idx₂, w₂)` is crooked,
OR `3 ≤ pairs.length`, `idx₁ = idx₂`, and replacing `pairs[idx₁]` by BOTH `(pairs[idx₁].1, w₁)` and
`(w₂, pairs[idx₁].2)` yields a crooked pairing of order `pairs.length + 1`. -/
theorem ktw_lemma_3_5_pairing {Ω : List ℕ} (hΩ : Ω.Nodup) {pairs : List (ℕ × ℕ)}
    (h : IsCrookedPairing Ω pairs) (idx₁ idx₂ : Fin pairs.length) {w₁ w₂ : ℕ}
    (hw1Ω : w₁ ∈ Ω) (hw2Ω : w₂ ∈ Ω) (hw1_not : w₁ ∉ pairEnds pairs) (hw2_not : w₂ ∉ pairEnds pairs)
    (hw12 : w₁ ≠ w₂) :
    IsCrookedPairing Ω (pairs.set idx₁.1 (pairs[idx₁].1, w₁)) ∨
    IsCrookedPairing Ω (pairs.set idx₁.1 (w₁, pairs[idx₁].2)) ∨
    IsCrookedPairing Ω (pairs.set idx₂.1 (pairs[idx₂].1, w₂)) ∨
    IsCrookedPairing Ω (pairs.set idx₂.1 (w₂, pairs[idx₂].2)) ∨
    (3 ≤ pairs.length ∧ idx₁ = idx₂ ∧
      IsCrookedPairing Ω (pairs.eraseIdx idx₁.1 ++ [(pairs[idx₁].1, w₁), (w₂, pairs[idx₁].2)])) := by
  by_cases hc1 : IsCrookedPairing Ω (pairs.set idx₁.1 (pairs[idx₁].1, w₁)); exact Or.inl hc1
  by_cases hc2 : IsCrookedPairing Ω (pairs.set idx₁.1 (w₁, pairs[idx₁].2)); exact Or.inr (Or.inl hc2)
  by_cases hc3 : IsCrookedPairing Ω (pairs.set idx₂.1 (pairs[idx₂].1, w₂)); exact Or.inr (Or.inr (Or.inl hc3))
  by_cases hc4 : IsCrookedPairing Ω (pairs.set idx₂.1 (w₂, pairs[idx₂].2)); exact Or.inr (Or.inr (Or.inr (Or.inl hc4)))
  right; right; right; right
  have hm2 : 2 ≤ pairs.length := by
    have := (ktw_lemma_3_4_pairing hΩ h idx₁ hw1Ω hw1_not hc1 hc2).1; omega
  rcases crooked_banks_rotated hΩ hm2 h with
    ⟨r, a, b, π, e, haΩ, hbΩ, ha0, ha_mono, hab_lt, hb_mono, hπ0, hπm, _, hmatch⟩
  have hperm_set : ∀ (idx : Fin pairs.length) (q : ℕ × ℕ),
      ((pairs.set idx.1 q).map fun p => s(p.1, p.2)).Perm
        (((bijectionPairs a b π).set (e idx).1 q).map fun p => s(p.1, p.2)) := by
    intro idx q
    have hl : (pairs.set idx.1 q).map (fun p => s(p.1, p.2)) =
        List.ofFn fun k : Fin pairs.length => if k = idx then s(q.1, q.2) else s(a (e k), b (π (e k))) := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2; simp only [List.getElem_map, List.getElem_ofFn]
      by_cases hji : j = idx.1
      · subst hji; simp [List.getElem_set_self]
      · have hne : (⟨j, by simpa using hj1⟩ : Fin pairs.length) ≠ idx := fun h => hji (congrArg Fin.val h)
        rw [List.getElem_set_ne (Ne.symm hji)]; simp only [hne, ↓reduceIte]
        change s(pairs[(⟨j, by simpa using hj1⟩ : Fin pairs.length)].1, pairs[(⟨j, by simpa using hj1⟩ : Fin pairs.length)].2) = _
        rcases hmatch ⟨j, by simpa using hj1⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
    have hr : ((bijectionPairs a b π).set (e idx).1 q).map (fun p => s(p.1, p.2)) =
        List.ofFn fun i : Fin pairs.length => if i = e idx then s(q.1, q.2) else s(a i, b (π i)) := by
      apply List.ext_getElem (by simp [bijectionPairs])
      intro j hj1 hj2; simp only [List.getElem_map, List.getElem_ofFn]
      by_cases hji : j = (e idx).1
      · subst hji; simp [List.getElem_set_self]
      · have hne : (⟨j, by simpa [bijectionPairs] using hj1⟩ : Fin pairs.length) ≠ e idx := fun h => hji (congrArg Fin.val h)
        rw [List.getElem_set_ne (Ne.symm hji)]; simp [bijectionPairs, hne]
    rw [hl, hr]
    have hcomp : (fun k : Fin pairs.length => if k = idx then s(q.1, q.2) else s(a (e k), b (π (e k)))) =
        (fun i : Fin pairs.length => if i = e idx then s(q.1, q.2) else s(a i, b (π i))) ∘ e := by
      funext k; simp only [Function.comp_apply, e.injective.eq_iff]
    rw [hcomp]
    exact Equiv.Perm.ofFn_comp_perm e _
  have hnot_ab : ∀ w, w ∉ pairEnds pairs → (∀ i, w ≠ a i) ∧ (∀ j, w ≠ b j) := fun w hwn =>
    ⟨fun i heq => hwn (by
        have hmi := hmatch (e.symm i); rw [e.apply_symm_apply] at hmi
        rcases hmi with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm i], List.getElem_mem _, Or.inl (heq.trans h1.symm)⟩
        · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm i], List.getElem_mem _, Or.inr (heq.trans h2.symm)⟩),
     fun j heq => hwn (by
        have hmi := hmatch (e.symm (π.symm j)); rw [e.apply_symm_apply, π.apply_symm_apply] at hmi
        rcases hmi with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm (π.symm j)], List.getElem_mem _, Or.inr (heq.trans h2.symm)⟩
        · exact mem_pairEnds_iff.mpr ⟨pairs[e.symm (π.symm j)], List.getElem_mem _, Or.inl (heq.trans h1.symm)⟩)⟩
  have htransfer_no : ∀ (idx : Fin pairs.length) (w : ℕ),
      ¬ IsCrookedPairing Ω (pairs.set idx.1 (pairs[idx].1, w)) →
      ¬ IsCrookedPairing Ω (pairs.set idx.1 (w, pairs[idx].2)) →
      ¬ IsCrookedPairing Ω ((bijectionPairs a b π).set (e idx).1 (a (e idx), w)) ∧
      ¬ IsCrookedPairing Ω ((bijectionPairs a b π).set (e idx).1 (w, b (π (e idx)))) := by
    intro idx w hn1 hn2
    have hsw : ∀ (u v : ℕ),
        (((bijectionPairs a b π).set (e idx).1 (u, v)).map fun p => s(p.1, p.2)).Perm
          (((bijectionPairs a b π).set (e idx).1 (v, u)).map fun p => s(p.1, p.2)) := fun u v => by
      have : (((bijectionPairs a b π).set (e idx).1 (u, v)).map fun p => s(p.1, p.2)) =
          (((bijectionPairs a b π).set (e idx).1 (v, u)).map fun p => s(p.1, p.2)) := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2; simp only [List.getElem_map]
        by_cases hji : j = (e idx).1
        · subst hji; simp [List.getElem_set_self, Sym2.eq_swap]
        · simp [List.getElem_set_ne (Ne.symm hji)]
      rw [this]
    rcases hmatch idx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun hc => hn1 (by rw [h1]; exact (IsCrookedPairing.of_unordered_perm (hperm_set idx _)).mpr hc),
             fun hc => hn2 (by rw [h2]; exact (IsCrookedPairing.of_unordered_perm (hperm_set idx _)).mpr hc)⟩
    · exact ⟨fun hc => hn2 (by rw [h2]; exact (IsCrookedPairing.of_unordered_perm ((hperm_set idx _).trans (hsw _ _).symm)).mpr hc),
             fun hc => hn1 (by rw [h1]; exact (IsCrookedPairing.of_unordered_perm ((hperm_set idx _).trans (hsw _ _).symm)).mpr hc)⟩
  have hbp1 := htransfer_no idx₁ w₁ hc1 hc2
  have hbp2 := htransfer_no idx₂ w₂ hc3 hc4
  have hcls1 := obstructed_full_classify hΩ hm2 a b π haΩ hbΩ ha0 ha_mono hab_lt hb_mono hπ0 hπm (e idx₁)
    (List.mem_rotate.mpr hw1Ω) (hnot_ab w₁ hw1_not).1 (hnot_ab w₁ hw1_not).2 hbp1.1 hbp1.2
  have hcls2 := obstructed_full_classify hΩ hm2 a b π haΩ hbΩ ha0 ha_mono hab_lt hb_mono hπ0 hπm (e idx₂)
    (List.mem_rotate.mpr hw2Ω) (hnot_ab w₂ hw2_not).1 (hnot_ab w₂ hw2_not).2 hbp2.1 hbp2.2
  have hperm_cons_erase : ∀ {α : Type} (l : List α) (i : ℕ) (hi : i < l.length),
      (l[i]'hi :: l.eraseIdx i).Perm l := by
    intro α l
    induction l with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi
      cases i with
      | zero => exact List.Perm.refl _
      | succ i' =>
        simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
        exact (List.Perm.swap x _ _).trans ((ih i' (by simpa using hi)).cons x)
  have hperm_erase : ∀ (idx : Fin pairs.length),
      ((pairs.eraseIdx idx.1).map fun p => s(p.1, p.2)).Perm
        (((bijectionPairs a b π).eraseIdx (e idx).1).map fun p => s(p.1, p.2)) := by
    intro idx
    have hbase := sym2_perm_bijectionPairs rfl a b π e hmatch
    have hmid1 : (pairs.map fun p => s(p.1, p.2)).Perm
        (s(pairs[idx].1, pairs[idx].2) :: (pairs.eraseIdx idx.1).map fun p => s(p.1, p.2)) := by
      have h1 := hperm_cons_erase pairs idx.1 idx.2
      exact (List.Perm.map _ h1).symm
    have hmid2 : ((bijectionPairs a b π).map fun p => s(p.1, p.2)).Perm
        (s(a (e idx), b (π (e idx))) :: ((bijectionPairs a b π).eraseIdx (e idx).1).map fun p => s(p.1, p.2)) := by
      have h1 := hperm_cons_erase (bijectionPairs a b π) (e idx).1 (by simp [bijectionPairs])
      have hget : (bijectionPairs a b π)[(e idx).1]'(by simp [bijectionPairs]) = (a (e idx), b (π (e idx))) := by
        simp [bijectionPairs]
      simpa [hget] using (List.Perm.map _ h1).symm
    have hseq : s(pairs[idx].1, pairs[idx].2) = s(a (e idx), b (π (e idx))) := by
      rcases hmatch idx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      exact Sym2.eq_swap
    rw [hseq] at hmid1
    exact (List.perm_cons _).mp ((hmid1.symm.trans hbase).trans hmid2)
  rcases hcls1 with ⟨hm3, h1_0 | h1_1⟩ <;> rcases hcls2 with ⟨_, h2_0 | h2_1⟩
  · -- Both Type 0: `e idx₁ = 0 = e idx₂`!
    have hidx_eq : idx₁ = idx₂ := e.injective (Fin.ext (by omega))
    refine ⟨hm3, hidx_eq, ?_⟩
    have he1 : (e idx₁).1 = 0 := h1_0.1
    -- Dispatch on `hmatch idx₁`: either `(a 0, b 0)` (use `(w₁, w₂)`) or `(b 0, a 0)` (use `(w₂, w₁)`)!
    have he0 : e idx₁ = ⟨0, by omega⟩ := Fin.ext he1
    have hπ0' : π (e idx₁) = ⟨0, by omega⟩ := by rw [he0]; exact Fin.ext h1_0.2.1
    rcases hmatch idx₁ with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [he0] at ha'; rw [hπ0'] at hb'
      have hdc := double_crop_type0 hΩ hm3 a b π haΩ hbΩ ha0 ha_mono hab_lt hb_mono h1_0.2.1
        (List.mem_rotate.mpr hw1Ω) (List.mem_rotate.mpr hw2Ω)
        (hnot_ab w₁ hw1_not).1 (hnot_ab w₁ hw1_not).2 (hnot_ab w₂ hw2_not).1 (hnot_ab w₂ hw2_not).2
        hw12 h1_0.2.2.2.2 h2_0.2.2.2.2
      have hp' : (((bijectionPairs a b π).eraseIdx 0 ++ [(a ⟨0, by omega⟩, w₁), (w₂, b ⟨0, by omega⟩)]).map
          fun p => s(p.1, p.2)).Perm
          ((pairs.eraseIdx idx₁.1 ++ [(pairs[idx₁].1, w₁), (w₂, pairs[idx₁].2)]).map fun p => s(p.1, p.2)) := by
        simp only [List.map_append, List.map_cons, List.map_nil, ha', hb']
        exact (he1 ▸ (hperm_erase idx₁).symm).append (List.Perm.refl _)
      exact (IsCrookedPairing.of_unordered_perm hp').mp hdc
    · rw [hπ0'] at ha'; rw [he0] at hb'
      have hdc := double_crop_type0 hΩ hm3 a b π haΩ hbΩ ha0 ha_mono hab_lt hb_mono h1_0.2.1
        (List.mem_rotate.mpr hw2Ω) (List.mem_rotate.mpr hw1Ω)
        (hnot_ab w₂ hw2_not).1 (hnot_ab w₂ hw2_not).2 (hnot_ab w₁ hw1_not).1 (hnot_ab w₁ hw1_not).2
        hw12.symm h2_0.2.2.2.2 h1_0.2.2.2.2
      have hp' : (((bijectionPairs a b π).eraseIdx 0 ++ [(a ⟨0, by omega⟩, w₂), (w₁, b ⟨0, by omega⟩)]).map
          fun p => s(p.1, p.2)).Perm
          ((pairs.eraseIdx idx₁.1 ++ [(pairs[idx₁].1, w₁), (w₂, pairs[idx₁].2)]).map fun p => s(p.1, p.2)) := by
        simp only [List.map_append, List.map_cons, List.map_nil, ha', hb']
        apply List.Perm.append (he1 ▸ (hperm_erase idx₁).symm)
        rw [Sym2.eq_swap (a := a ⟨0, by omega⟩), Sym2.eq_swap (a := w₁)]
        exact List.Perm.swap _ _ []
      exact (IsCrookedPairing.of_unordered_perm hp').mp hdc
  · -- Type 0 and Type 1 simultaneously: impossible since `(π 0).1 = 0` vs `m - 2 ≥ 1`!
    exfalso; omega
  · -- Type 1 and Type 0 simultaneously: impossible!
    exfalso; omega
  · -- Both Type 1: `e idx₁ = m - 1 = e idx₂`!
    have hidx_eq : idx₁ = idx₂ := e.injective (Fin.ext (by omega))
    refine ⟨hm3, hidx_eq, ?_⟩
    have he1 : (e idx₁).1 = pairs.length - 1 := h1_1.1
    have hem : e idx₁ = ⟨pairs.length - 1, by omega⟩ := Fin.ext he1
    have hπm' : π (e idx₁) = ⟨pairs.length - 1, by omega⟩ := by rw [hem]; exact Fin.ext h1_1.2.1
    rcases hmatch idx₁ with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [hem] at ha'; rw [hπm'] at hb'
      have hdc := double_crop_type1 hΩ hm3 a b π haΩ hbΩ ha_mono hab_lt hb_mono h1_1.2.1
        (List.mem_rotate.mpr hw1Ω) (List.mem_rotate.mpr hw2Ω)
        (hnot_ab w₁ hw1_not).1 (hnot_ab w₁ hw1_not).2 (hnot_ab w₂ hw2_not).1 (hnot_ab w₂ hw2_not).2
        hw12 h1_1.2.2.2.2 h2_1.2.2.2.2
      have hp' : (((bijectionPairs a b π).eraseIdx (pairs.length - 1) ++
            [(a ⟨pairs.length - 1, by omega⟩, w₁), (w₂, b ⟨pairs.length - 1, by omega⟩)]).map
          fun p => s(p.1, p.2)).Perm
          ((pairs.eraseIdx idx₁.1 ++ [(pairs[idx₁].1, w₁), (w₂, pairs[idx₁].2)]).map fun p => s(p.1, p.2)) := by
        simp only [List.map_append, List.map_cons, List.map_nil, ha', hb']
        exact (he1 ▸ (hperm_erase idx₁).symm).append (List.Perm.refl _)
      exact (IsCrookedPairing.of_unordered_perm hp').mp hdc
    · rw [hπm'] at ha'; rw [hem] at hb'
      have hdc := double_crop_type1 hΩ hm3 a b π haΩ hbΩ ha_mono hab_lt hb_mono h1_1.2.1
        (List.mem_rotate.mpr hw2Ω) (List.mem_rotate.mpr hw1Ω)
        (hnot_ab w₂ hw2_not).1 (hnot_ab w₂ hw2_not).2 (hnot_ab w₁ hw1_not).1 (hnot_ab w₁ hw1_not).2
        hw12.symm h2_1.2.2.2.2 h1_1.2.2.2.2
      have hp' : (((bijectionPairs a b π).eraseIdx (pairs.length - 1) ++
            [(a ⟨pairs.length - 1, by omega⟩, w₂), (w₁, b ⟨pairs.length - 1, by omega⟩)]).map
          fun p => s(p.1, p.2)).Perm
          ((pairs.eraseIdx idx₁.1 ++ [(pairs[idx₁].1, w₁), (w₂, pairs[idx₁].2)]).map fun p => s(p.1, p.2)) := by
        simp only [List.map_append, List.map_cons, List.map_nil, ha', hb']
        apply List.Perm.append (he1 ▸ (hperm_erase idx₁).symm)
        rw [Sym2.eq_swap (a := a ⟨pairs.length - 1, by omega⟩), Sym2.eq_swap (a := w₁)]
        exact List.Perm.swap _ _ []
      exact (IsCrookedPairing.of_unordered_perm hp').mp hdc

/-- Helper: build a `Transaction.IsTransaction S` and `Transaction.IsCrooked S.sites` from a list
of pairwise vertex-disjoint proper `S`-paths whose endpoint pairs satisfy `IsCrookedPairing`. -/
theorem transaction_of_crookedPairing {S : Society} {Ps : List Path}
    (hpaths : ∀ P ∈ Ps, P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ∀ v ∈ P.inner, v ∉ S.sites)
    (hdisj : ∀ i j : Fin Ps.length, i ≠ j → ∀ v ∈ Ps[i].verts, v ∉ Ps[j].verts)
    (hcp : IsCrookedPairing S.sites (Ps.map fun P => (P.first, P.last))) :
    (⟨Ps⟩ : Transaction).IsTransaction S ∧ (⟨Ps⟩ : Transaction).IsCrooked S.sites := by
  rcases hcp.1 with ⟨_, A, B, hA, hB, hAB_disj, hAB⟩
  refine ⟨⟨hpaths, hdisj, A, B, hA, hB, hAB_disj, fun P hP =>
      hAB (P.first, P.last) (List.mem_map.mpr ⟨P, hP, rfl⟩)⟩, ?_⟩
  rw [Transaction.isCrooked_iff_isCrookedPairs]
  exact hcp.2

private theorem ktw_single_crop_surgery {S : Society} {T : Transaction}
    (hT : T.IsTransaction S) (idx : Fin T.paths.length) (Q : Path)
    (hQ_p : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ_pr : ∀ v ∈ Q.verts, v ≠ Q.first → v ∉ S.sites)
    (pos : ℕ) (hpg : 0 < pos) (hpl : pos + 1 < T.paths[idx].verts.length)
    (hQ_l : Q.last = T.paths[idx].verts[pos]'(by omega))
    (hQ_m : ∀ j : Fin T.paths.length, ∀ v ∈ Q.verts, v ∈ T.paths[j].verts → v = Q.last)
    (keepFirst : Bool)
    (hcp' : IsCrookedPairing S.sites ((T.paths.map fun P => (P.first, P.last)).set idx.1
      (if keepFirst then (T.paths[idx].first, Q.first) else (Q.first, T.paths[idx].last)))) :
    ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧
      T'.paths.length = T.paths.length ∧
      ∃ (dIdx : ℕ) (hdIdx : dIdx < T.paths[idx].edges.length),
        (dIdx = pos ∨ dIdx + 1 = pos) ∧
        T.paths[idx].edges[dIdx]'hdIdx ∉ (unionPaths T'.paths).edges ∧
        ∀ P' ∈ T'.paths, P' ∈ T.paths ∨
          P' = (if keepFirst then (T.paths[idx].subpath 0 pos).append Q.reverse
                else Q.append (T.paths[idx].subpath pos (T.paths[idx].verts.length - 1))) := by
  let P := T.paths[idx]
  let P_new := if keepFirst then (P.subpath 0 pos).append Q.reverse
               else Q.append (P.subpath pos (P.verts.length - 1))
  let Ps := T.paths.set idx.1 P_new
  have hpl' : pos + 1 < P.verts.length := hpl
  have hP_prop := hT.1 P (List.getElem_mem idx.2)
  have hP_p := hP_prop.1
  have hEL := hP_p.2.2.1
  have hsub1 := Path.subpath_isPathIn hP_p (Nat.zero_le pos) (by omega)
  have hsub2 := Path.subpath_isPathIn hP_p (show pos ≤ P.verts.length - 1 by omega) (by omega)
  have hQr := Path.reverse_isPathIn hQ_p
  have hPnew_path : P_new.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ∀ v ∈ P_new.inner, v ∉ S.sites := by
    dsimp only [P_new]; split_ifs with hkf
    · have hj : (P.subpath 0 pos).last = Q.reverse.first := by
        rw [Path.subpath_last (Nat.zero_le _) (by omega), Path.reverse_first hQ_p.1, hQ_l]
      have hp_new := Path.append_isPathIn hsub1 hQr hj (fun v hv1 hv2 => by
        have hvP : v ∈ P.verts := by
          rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) v).mp hv1 with ⟨_, _, _, hql, rfl⟩
          exact List.getElem_mem hql
        rw [Path.subpath_last (Nat.zero_le _) (by omega), ← hQ_l]
        exact hQ_m idx v (List.mem_reverse.mp hv2) hvP)
      refine ⟨hp_new, fun v hv hsite => ?_⟩
      rcases (Path.mem_inner_iff hp_new.2.1 hp_new.1 v).mp hv with ⟨hvm, hnf, hnl⟩
      rw [Path.append_first hsub1.1, Path.subpath_first (Nat.zero_le _) (by omega)] at hnf
      rw [Path.append_last hsub1.1 hQr.1 hj, Path.reverse_last hQ_p.1] at hnl
      rcases (Path.mem_append_verts_iff hsub1.1 hQr.1 hj v).mp hvm with h1 | h2
      · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) v).mp h1 with ⟨t, _, ht2, htl, rfl⟩
        have ht_pos : 0 < t := by
          by_contra h0; have ht0 : t = 0 := (by omega); exact hnf (by congr 1)
        have hinner : P.verts[t]'htl ∈ P.inner := by
          rw [Path.mem_inner_iff hP_p.2.1 hP_p.1]
          refine ⟨List.getElem_mem htl, ?_, ?_⟩
          · intro h; unfold Path.first at h
            rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
            have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp h; omega
          · intro h; unfold Path.last at h
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
            have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp h; omega
        exact hP_prop.2 _ hinner hsite
      · exact hQ_pr v (List.mem_reverse.mp h2) hnl hsite
    · have hj : Q.last = (P.subpath pos (P.verts.length - 1)).first := by
        rw [Path.subpath_first (by omega) (by omega), hQ_l]
      have hp_new := Path.append_isPathIn hQ_p hsub2 hj (fun v hv1 hv2 => by
        have hvP : v ∈ P.verts := by
          rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv2 with ⟨_, _, _, hql, rfl⟩
          exact List.getElem_mem hql
        exact hQ_m idx v hv1 hvP)
      refine ⟨hp_new, fun v hv hsite => ?_⟩
      rcases (Path.mem_inner_iff hp_new.2.1 hp_new.1 v).mp hv with ⟨hvm, hnf, hnl⟩
      rw [Path.append_first hQ_p.1] at hnf
      rw [Path.append_last hQ_p.1 hsub2.1 hj, Path.subpath_last (by omega) (by omega)] at hnl
      rcases (Path.mem_append_verts_iff hQ_p.1 hsub2.1 hj v).mp hvm with h1 | h2
      · exact hQ_pr v h1 hnf hsite
      · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp h2 with ⟨t, ht1, _, htl, rfl⟩
        have ht_lt : t < P.verts.length - 1 := by
          by_contra hge; have hte : t = P.verts.length - 1 := (by omega); exact hnl (by congr 1)
        have hinner : P.verts[t]'htl ∈ P.inner := by
          rw [Path.mem_inner_iff hP_p.2.1 hP_p.1]
          refine ⟨List.getElem_mem htl, ?_, ?_⟩
          · intro h; unfold Path.first at h
            rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
            have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp h; omega
          · intro h; unfold Path.last at h
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
            have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp h; omega
        exact hP_prop.2 _ hinner hsite
  have hPnew_verts : ∀ v ∈ P_new.verts, v ∈ P.verts ∨ v ∈ Q.verts := by
    intro v hv; dsimp only [P_new] at hv; split_ifs at hv
    · have hj : (P.subpath 0 pos).last = Q.reverse.first := by
        rw [Path.subpath_last (Nat.zero_le _) (by omega), Path.reverse_first hQ_p.1, hQ_l]
      rcases (Path.mem_append_verts_iff hsub1.1 hQr.1 hj v).mp hv with h1 | h2
      · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) v).mp h1 with ⟨_, _, _, hql, rfl⟩
        exact Or.inl (List.getElem_mem hql)
      · exact Or.inr (List.mem_reverse.mp h2)
    · have hj : Q.last = (P.subpath pos (P.verts.length - 1)).first := by
        rw [Path.subpath_first (by omega) (by omega), hQ_l]
      rcases (Path.mem_append_verts_iff hQ_p.1 hsub2.1 hj v).mp hv with h1 | h2
      · exact Or.inr h1
      · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp h2 with ⟨_, _, _, hql, rfl⟩
        exact Or.inl (List.getElem_mem hql)
  have hPnew_ends : (P_new.first, P_new.last) = if keepFirst then (P.first, Q.first) else (Q.first, P.last) := by
    dsimp only [P_new]; split_ifs
    · have hj : (P.subpath 0 pos).last = Q.reverse.first := by
        rw [Path.subpath_last (Nat.zero_le _) (by omega), Path.reverse_first hQ_p.1, hQ_l]
      rw [Path.append_first hsub1.1, Path.subpath_first (Nat.zero_le _) (by omega),
          Path.append_last hsub1.1 hQr.1 hj, Path.reverse_last hQ_p.1]
      congr 1; unfold Path.first
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    · have hj : Q.last = (P.subpath pos (P.verts.length - 1)).first := by
        rw [Path.subpath_first (by omega) (by omega), hQ_l]
      rw [Path.append_first hQ_p.1, Path.append_last hQ_p.1 hsub2.1 hj, Path.subpath_last (by omega) (by omega)]
      congr 1; unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  have hPs_disj : ∀ i j : Fin Ps.length, i ≠ j → ∀ v ∈ Ps[i].verts, v ∉ Ps[j].verts := by
    have hdisj_one : ∀ (j : Fin T.paths.length), j ≠ idx → ∀ v ∈ P_new.verts, v ∉ T.paths[j].verts := by
      intro j hji v hv1 hv2
      rcases hPnew_verts v hv1 with hvP | hvQ
      · exact hT.2.1 idx j hji.symm v hvP hv2
      · have heq := hQ_m j v hvQ hv2
        exact hT.2.1 idx j hji.symm v (heq ▸ hQ_l ▸ List.getElem_mem _) hv2
    intro i j hij v hvi hvj
    have hi' : i.1 < T.paths.length := by simpa [Ps] using i.2
    have hj' : j.1 < T.paths.length := by simpa [Ps] using j.2
    by_cases hii : i.1 = idx.1
    · have hji : j.1 ≠ idx.1 := fun h => hij (Fin.ext (by omega))
      rw [show Ps[i] = P_new by simp [Ps, hii]] at hvi
      rw [show Ps[j] = T.paths[j.1]'hj' by simp [Ps, List.getElem_set_ne (Ne.symm hji)]] at hvj
      exact hdisj_one ⟨j.1, hj'⟩ (fun h => hji (congrArg Fin.val h)) v hvi hvj
    · by_cases hji : j.1 = idx.1
      · rw [show Ps[i] = T.paths[i.1]'hi' by simp [Ps, List.getElem_set_ne (Ne.symm hii)]] at hvi
        rw [show Ps[j] = P_new by simp [Ps, hji]] at hvj
        exact hdisj_one ⟨i.1, hi'⟩ (fun h => hii (congrArg Fin.val h)) v hvj hvi
      · rw [show Ps[i] = T.paths[i.1]'hi' by simp [Ps, List.getElem_set_ne (Ne.symm hii)]] at hvi
        rw [show Ps[j] = T.paths[j.1]'hj' by simp [Ps, List.getElem_set_ne (Ne.symm hji)]] at hvj
        exact hT.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (show i.1 = j.1 from congrArg (Fin.val : Fin T.paths.length → ℕ) h))) v hvi hvj
  have hmap_eq : Ps.map (fun R => (R.first, R.last)) =
      (T.paths.map fun P => (P.first, P.last)).set idx.1
        (if keepFirst then (P.first, Q.first) else (Q.first, P.last)) := by
    simp only [Ps, List.map_set, hPnew_ends]
  obtain ⟨hTx', hCr'⟩ := transaction_of_crookedPairing (Ps := Ps)
    (fun R hR => by
      rcases List.mem_iff_getElem.mp hR with ⟨j, hj, rfl⟩
      have hj' : j < T.paths.length := by simpa [Ps] using hj
      by_cases hji : j = idx.1
      · subst hji; simpa [Ps] using hPnew_path
      · rw [show Ps[j]'hj = T.paths[j]'hj' by simp [Ps, List.getElem_set_ne (Ne.symm hji)]]
        exact hT.1 _ (List.getElem_mem hj'))
    hPs_disj (hmap_eq ▸ hcp')
  let dIdx : ℕ := if keepFirst then pos else pos - 1
  have hdIdx : dIdx < P.edges.length := by dsimp only [dIdx]; split_ifs <;> omega
  have hdrop_not : P.edges[dIdx]'hdIdx ∉ (unionPaths Ps).edges := by
    rintro ⟨R, hR, heR⟩
    rcases List.mem_iff_getElem.mp hR with ⟨j, hj, rfl⟩
    have hj' : j < T.paths.length := by simpa [Ps] using hj
    have hJp := (hP_p.2.2.2.2 ⟨dIdx, hdIdx⟩).2.2
    rw [List.getD_eq_getElem _ _ (by omega : dIdx < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : dIdx + 1 < P.verts.length)] at hJp
    have hend_in_R : ∀ (R' : Path), R'.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
        P.edges[dIdx]'hdIdx ∈ R'.edges →
        P.verts[dIdx]'(by omega) ∈ R'.verts ∧ P.verts[dIdx + 1]'(by omega) ∈ R'.verts := by
      intro R' hR' he'
      rcases List.mem_iff_getElem.mp he' with ⟨t, ht, hteq⟩
      have hEL' := hR'.2.2.1
      have hJt := (hR'.2.2.2.2 ⟨t, ht⟩).2.2
      rw [List.getD_eq_getElem _ _ (by omega : t < R'.verts.length),
          List.getD_eq_getElem _ _ (by omega : t + 1 < R'.verts.length)] at hJt
      have heq_e : S.graph.edge ⟨R'.edges[t]'ht, (hR'.2.2.2.2 ⟨t, ht⟩).1⟩ =
          S.graph.edge ⟨P.edges[dIdx]'hdIdx, (hP_p.2.2.2.2 ⟨dIdx, hdIdx⟩).1⟩ := by
        congr 1; exact Fin.ext hteq
      simp only [Fin.getElem_fin] at hJp hJt
      rw [heq_e] at hJt
      rcases hJp with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hJt with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact ⟨(a1.symm.trans b1) ▸ List.getElem_mem _, (a2.symm.trans b2) ▸ List.getElem_mem _⟩
      · exact ⟨(a1.symm.trans b1) ▸ List.getElem_mem _, (a2.symm.trans b2) ▸ List.getElem_mem _⟩
      · exact ⟨(a2.symm.trans b2) ▸ List.getElem_mem _, (a1.symm.trans b1) ▸ List.getElem_mem _⟩
      · exact ⟨(a2.symm.trans b2) ▸ List.getElem_mem _, (a1.symm.trans b1) ▸ List.getElem_mem _⟩
    by_cases hji : j = idx.1
    · subst hji
      rw [show Ps[idx.1]'hj = P_new by simp [Ps]] at heR
      obtain ⟨hv0, hv1⟩ := hend_in_R P_new hPnew_path.1 heR
      dsimp only [P_new, dIdx] at hv0 hv1; split_ifs at hv0 hv1 with hkf
      · have hj1 : (P.subpath 0 pos).last = Q.reverse.first := by
          rw [Path.subpath_last (Nat.zero_le _) (by omega), Path.reverse_first hQ_p.1, hQ_l]
        rcases (Path.mem_append_verts_iff hsub1.1 hQr.1 hj1 _).mp hv1 with h1 | h2
        · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) _).mp h1 with ⟨t, _, ht2, _, hteq⟩
          have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp hteq; omega
        · have heq := hQ_m idx _ (List.mem_reverse.mp h2) (List.getElem_mem _)
          rw [hQ_l] at heq
          have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp heq; omega
      · have hj2 : Q.last = (P.subpath pos (P.verts.length - 1)).first := by
          rw [Path.subpath_first (by omega) (by omega), hQ_l]
        rcases (Path.mem_append_verts_iff hQ_p.1 hsub2.1 hj2 _).mp hv0 with h1 | h2
        · have heq := hQ_m idx _ h1 (List.getElem_mem _)
          rw [hQ_l] at heq
          have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp heq; omega
        · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp h2 with ⟨t, ht1, _, _, hteq⟩
          have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp hteq; omega
    · rw [show Ps[j]'hj = T.paths[j]'hj' by simp [Ps, List.getElem_set_ne (Ne.symm hji)]] at heR
      obtain ⟨hv0, _⟩ := hend_in_R (T.paths[j]'hj') (hT.1 _ (List.getElem_mem hj')).1 heR
      exact hT.2.1 idx ⟨j, hj'⟩ (fun h => hji (congrArg Fin.val h).symm) _ (List.getElem_mem _) hv0
  refine ⟨⟨Ps⟩, hTx', hCr', by simp [Ps], dIdx, hdIdx,
    by dsimp only [dIdx]; split_ifs <;> omega, hdrop_not, ?_⟩
  intro R hR
  rcases List.mem_iff_getElem.mp hR with ⟨j, hj, rfl⟩
  have hj' : j < T.paths.length := by simpa [Ps] using hj
  by_cases hji : j = idx.1
  · subst hji; right; rw [show Ps[idx.1]'hj = P_new by simp [Ps]]
  · left; rw [show Ps[j]'hj = T.paths[j]'hj' by simp [Ps, List.getElem_set_ne (Ne.symm hji)]]
    exact List.getElem_mem hj'

private theorem ktw_double_crop_surgery {S : Society} {T : Transaction}
    (hT : T.IsTransaction S) (idx₁ : Fin T.paths.length) (Qa Qb : Path) (pa pb : ℕ)
    (hQa : Qa.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQb : Qb.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQap : ∀ v ∈ Qa.verts, v ≠ Qa.first → v ∉ S.sites)
    (hQbp : ∀ v ∈ Qb.verts, v ≠ Qb.first → v ∉ S.sites)
    (hQab : ∀ v ∈ Qa.verts, v ∉ Qb.verts)
    (hpa : 0 < pa) (hlt : pa < pb) (hpb : pb + 1 < T.paths[idx₁].verts.length)
    (hQal : Qa.last = T.paths[idx₁].verts[pa]'(by omega))
    (hQbl : Qb.last = T.paths[idx₁].verts[pb]'(by omega))
    (hQam : ∀ j : Fin T.paths.length, ∀ v ∈ Qa.verts, v ∈ T.paths[j].verts → v = Qa.last)
    (hQbm : ∀ j : Fin T.paths.length, ∀ v ∈ Qb.verts, v ∈ T.paths[j].verts → v = Qb.last)
    (hcpD : IsCrookedPairing S.sites ((T.paths.map fun P => (P.first, P.last)).eraseIdx idx₁.1 ++
      [(T.paths[idx₁].first, Qa.first), (Qb.first, T.paths[idx₁].last)])) :
    ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧
      T'.paths.length = T.paths.length + 1 ∧
      ∃ (hpa_e : pa < T.paths[idx₁].edges.length),
        T.paths[idx₁].edges[pa]'hpa_e ∉ (unionPaths T'.paths).edges ∧
        ∀ P' ∈ T'.paths, P' ∈ T.paths ∨
          P' = (T.paths[idx₁].subpath 0 pa).append Qa.reverse ∨
          P' = Qb.append (T.paths[idx₁].subpath pb (T.paths[idx₁].verts.length - 1)) := by
  let P := T.paths[idx₁]
  have hpb' : pb + 1 < P.verts.length := hpb
  have hP_prop := hT.1 P (List.getElem_mem idx₁.2)
  have hP_p := hP_prop.1
  have hEL := hP_p.2.2.1
  let Pa := (P.subpath 0 pa).append Qa.reverse
  let Pb := Qb.append (P.subpath pb (P.verts.length - 1))
  have hsubA := Path.subpath_isPathIn hP_p (Nat.zero_le pa) (by omega)
  have hsubB := Path.subpath_isPathIn hP_p (show pb ≤ P.verts.length - 1 by omega) (by omega)
  have hQar := Path.reverse_isPathIn hQa
  have hjA : (P.subpath 0 pa).last = Qa.reverse.first := by
    rw [Path.subpath_last (Nat.zero_le _) (by omega), Path.reverse_first hQa.1, hQal]
  have hjB : Qb.last = (P.subpath pb (P.verts.length - 1)).first := by
    rw [Path.subpath_first (by omega) (by omega), hQbl]
  have hPa_p := Path.append_isPathIn hsubA hQar hjA (fun v hv1 hv2 => by
    have hvP : v ∈ P.verts := by
      rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) v).mp hv1 with ⟨_, _, _, hql, rfl⟩
      exact List.getElem_mem hql
    rw [Path.subpath_last (Nat.zero_le _) (by omega), ← hQal]
    exact hQam idx₁ v (List.mem_reverse.mp hv2) hvP)
  have hPb_p := Path.append_isPathIn hQb hsubB hjB (fun v hv1 hv2 => by
    have hvP : v ∈ P.verts := by
      rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv2 with ⟨_, _, _, hql, rfl⟩
      exact List.getElem_mem hql
    exact hQbm idx₁ v hv1 hvP)
  have hPa_proper : ∀ v ∈ Pa.inner, v ∉ S.sites := by
    intro v hv hsite
    rcases (Path.mem_inner_iff hPa_p.2.1 hPa_p.1 v).mp hv with ⟨hvm, hnf, hnl⟩
    rw [Path.append_first hsubA.1, Path.subpath_first (Nat.zero_le _) (by omega)] at hnf
    rw [Path.append_last hsubA.1 hQar.1 hjA, Path.reverse_last hQa.1] at hnl
    rcases (Path.mem_append_verts_iff hsubA.1 hQar.1 hjA v).mp hvm with h1 | h2
    · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) v).mp h1 with ⟨t, _, ht2, htl, rfl⟩
      have ht0 : 0 < t := by by_contra h0; have ht0e : t = 0 := (by omega); exact hnf (by congr 1)
      exact hP_prop.2 _ ((Path.mem_inner_iff hP_p.2.1 hP_p.1 _).mpr ⟨List.getElem_mem htl,
        fun h => by unfold Path.first at h; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
                    have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp h; omega,
        fun h => by unfold Path.last at h; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
                    have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp h; omega⟩) hsite
    · exact hQap v (List.mem_reverse.mp h2) hnl hsite
  have hPb_proper : ∀ v ∈ Pb.inner, v ∉ S.sites := by
    intro v hv hsite
    rcases (Path.mem_inner_iff hPb_p.2.1 hPb_p.1 v).mp hv with ⟨hvm, hnf, hnl⟩
    rw [Path.append_first hQb.1] at hnf
    rw [Path.append_last hQb.1 hsubB.1 hjB, Path.subpath_last (by omega) (by omega)] at hnl
    rcases (Path.mem_append_verts_iff hQb.1 hsubB.1 hjB v).mp hvm with h1 | h2
    · exact hQbp v h1 hnf hsite
    · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp h2 with ⟨t, ht1, _, htl, rfl⟩
      have htl' : t < P.verts.length - 1 := by by_contra hge; have hte : t = P.verts.length - 1 := (by omega); exact hnl (by congr 1)
      exact hP_prop.2 _ ((Path.mem_inner_iff hP_p.2.1 hP_p.1 _).mpr ⟨List.getElem_mem htl,
        fun h => by unfold Path.first at h; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
                    have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp h; omega,
        fun h => by unfold Path.last at h; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
                    have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp h; omega⟩) hsite
  have hPa_disj_Pb : ∀ v ∈ Pa.verts, v ∉ Pb.verts := by
    intro v hvA hvB
    rcases (Path.mem_append_verts_iff hsubA.1 hQar.1 hjA v).mp hvA with hA1 | hA2 <;>
      rcases (Path.mem_append_verts_iff hQb.1 hsubB.1 hjB v).mp hvB with hB1 | hB2
    · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) v).mp hA1 with ⟨t, _, ht2, htl, rfl⟩
      have heq := hQbm idx₁ _ hB1 (List.getElem_mem htl); rw [hQbl] at heq
      have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp heq; omega
    · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) v).mp hA1 with ⟨t1, _, ht1, _, rfl⟩
      rcases (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp hB2 with ⟨t2, ht2, _, _, hteq⟩
      have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp hteq; omega
    · exact hQab v (List.mem_reverse.mp hA2) hB1
    · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hB2 with ⟨t, ht1, _, htl, rfl⟩
      have heq := hQam idx₁ _ (List.mem_reverse.mp hA2) (List.getElem_mem htl); rw [hQal] at heq
      have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp heq; omega
  let Ps := T.paths.eraseIdx idx₁.1 ++ [Pa, Pb]
  have hlen_er : (T.paths.eraseIdx idx₁.1).length = T.paths.length - 1 := List.length_eraseIdx_of_lt idx₁.2
  have hlen_Ps : Ps.length = T.paths.length + 1 := by simp [Ps, hlen_er]; have := idx₁.2; omega
  have hget_er : ∀ (k : ℕ) (hk : k < (T.paths.eraseIdx idx₁.1).length),
      (T.paths.eraseIdx idx₁.1)[k]'hk = T.paths[if k < idx₁.1 then k else k + 1]'(by split_ifs <;> omega) := by
    intro k hk
    rw [List.getElem_eraseIdx]; split_ifs <;> rfl
  have hdisj_er : ∀ (j : Fin (T.paths.eraseIdx idx₁.1).length),
      (∀ v ∈ Pa.verts, v ∉ (T.paths.eraseIdx idx₁.1)[j].verts) ∧
      (∀ v ∈ Pb.verts, v ∉ (T.paths.eraseIdx idx₁.1)[j].verts) := by
    intro j
    let lift : Fin T.paths.length := ⟨if j.1 < idx₁.1 then j.1 else j.1 + 1, by split_ifs <;> omega⟩
    have hget : (T.paths.eraseIdx idx₁.1)[j] = T.paths[lift] := hget_er j.1 j.2
    have hne : lift ≠ idx₁ := by
      intro h; have hv := congrArg Fin.val h; dsimp only [lift] at hv; split_ifs at hv <;> omega
    rw [hget]
    refine ⟨fun v hvA hvJ => ?_, fun v hvB hvJ => ?_⟩
    · rcases (Path.mem_append_verts_iff hsubA.1 hQar.1 hjA v).mp hvA with h1 | h2
      · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) v).mp h1 with ⟨_, _, _, hql, rfl⟩
        exact hT.2.1 idx₁ lift hne.symm _ (List.getElem_mem hql) hvJ
      · have heq := hQam lift v (List.mem_reverse.mp h2) hvJ
        exact hT.2.1 idx₁ lift hne.symm v (heq ▸ hQal ▸ List.getElem_mem _) hvJ
    · rcases (Path.mem_append_verts_iff hQb.1 hsubB.1 hjB v).mp hvB with h1 | h2
      · have heq := hQbm lift v h1 hvJ
        exact hT.2.1 idx₁ lift hne.symm v (heq ▸ hQbl ▸ List.getElem_mem _) hvJ
      · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp h2 with ⟨_, _, _, hql, rfl⟩
        exact hT.2.1 idx₁ lift hne.symm _ (List.getElem_mem hql) hvJ
  have hPs_disj : ∀ i j : Fin Ps.length, i ≠ j → ∀ v ∈ Ps[i].verts, v ∉ Ps[j].verts := by
    intro i j hij v hvi hvj
    by_cases hi : i.1 < (T.paths.eraseIdx idx₁.1).length <;> by_cases hj : j.1 < (T.paths.eraseIdx idx₁.1).length
    · rw [show Ps[i] = (T.paths.eraseIdx idx₁.1)[i.1]'hi from List.getElem_append_left hi] at hvi
      rw [show Ps[j] = (T.paths.eraseIdx idx₁.1)[j.1]'hj from List.getElem_append_left hj] at hvj
      let liftI : Fin T.paths.length := ⟨if i.1 < idx₁.1 then i.1 else i.1 + 1, by split_ifs <;> omega⟩
      let liftJ : Fin T.paths.length := ⟨if j.1 < idx₁.1 then j.1 else j.1 + 1, by split_ifs <;> omega⟩
      have hgi : (T.paths.eraseIdx idx₁.1)[i.1]'hi = T.paths[liftI] := hget_er i.1 hi
      have hgj : (T.paths.eraseIdx idx₁.1)[j.1]'hj = T.paths[liftJ] := hget_er j.1 hj
      have hne : liftI ≠ liftJ := fun h => hij (Fin.ext (by
        have hv := congrArg Fin.val h; dsimp only [liftI, liftJ] at hv; split_ifs at hv <;> omega))
      rw [hgi] at hvi; rw [hgj] at hvj; exact hT.2.1 liftI liftJ hne v hvi hvj
    · rw [show Ps[i] = (T.paths.eraseIdx idx₁.1)[i.1]'hi from List.getElem_append_left hi] at hvi
      rw [show Ps[j] = ([Pa, Pb])[j.1 - (T.paths.eraseIdx idx₁.1).length]'(by simp; omega) from
        List.getElem_append_right (by omega)] at hvj
      have hcases : j.1 - (T.paths.eraseIdx idx₁.1).length = 0 ∨ j.1 - (T.paths.eraseIdx idx₁.1).length = 1 := by omega
      rcases hcases with h0 | h1
      · simp only [h0, List.getElem_cons_zero] at hvj; exact (hdisj_er ⟨i.1, hi⟩).1 v hvj hvi
      · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero] at hvj; exact (hdisj_er ⟨i.1, hi⟩).2 v hvj hvi
    · rw [show Ps[i] = ([Pa, Pb])[i.1 - (T.paths.eraseIdx idx₁.1).length]'(by simp; omega) from
        List.getElem_append_right (by omega)] at hvi
      rw [show Ps[j] = (T.paths.eraseIdx idx₁.1)[j.1]'hj from List.getElem_append_left hj] at hvj
      have hcases : i.1 - (T.paths.eraseIdx idx₁.1).length = 0 ∨ i.1 - (T.paths.eraseIdx idx₁.1).length = 1 := by omega
      rcases hcases with h0 | h1
      · simp only [h0, List.getElem_cons_zero] at hvi; exact (hdisj_er ⟨j.1, hj⟩).1 v hvi hvj
      · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero] at hvi; exact (hdisj_er ⟨j.1, hj⟩).2 v hvi hvj
    · rw [show Ps[i] = ([Pa, Pb])[i.1 - (T.paths.eraseIdx idx₁.1).length]'(by simp; omega) from
        List.getElem_append_right (by omega)] at hvi
      rw [show Ps[j] = ([Pa, Pb])[j.1 - (T.paths.eraseIdx idx₁.1).length]'(by simp; omega) from
        List.getElem_append_right (by omega)] at hvj
      have hci : i.1 - (T.paths.eraseIdx idx₁.1).length = 0 ∨ i.1 - (T.paths.eraseIdx idx₁.1).length = 1 := by omega
      have hcj : j.1 - (T.paths.eraseIdx idx₁.1).length = 0 ∨ j.1 - (T.paths.eraseIdx idx₁.1).length = 1 := by omega
      rcases hci with h0 | h1 <;> rcases hcj with g0 | g1
      · exact (hij (Fin.ext (by omega))).elim
      · simp only [h0, List.getElem_cons_zero] at hvi; simp only [g1, List.getElem_cons_succ, List.getElem_cons_zero] at hvj
        exact hPa_disj_Pb v hvi hvj
      · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero] at hvi; simp only [g0, List.getElem_cons_zero] at hvj
        exact hPa_disj_Pb v hvj hvi
      · exact (hij (Fin.ext (by omega))).elim
  have hPa_ends : (Pa.first, Pa.last) = (P.first, Qa.first) := by
    rw [Path.append_first hsubA.1, Path.subpath_first (Nat.zero_le _) (by omega),
        Path.append_last hsubA.1 hQar.1 hjA, Path.reverse_last hQa.1]
    congr 1; unfold Path.first
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  have hPb_ends : (Pb.first, Pb.last) = (Qb.first, P.last) := by
    rw [Path.append_first hQb.1, Path.append_last hQb.1 hsubB.1 hjB, Path.subpath_last (by omega) (by omega)]
    congr 1; unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  have hmap_Ps : Ps.map (fun R => (R.first, R.last)) =
      (T.paths.map fun P => (P.first, P.last)).eraseIdx idx₁.1 ++ [(P.first, Qa.first), (Qb.first, P.last)] := by
    simp only [Ps, List.map_append, List.map_cons, List.map_nil, list_map_eraseIdx, hPa_ends, hPb_ends]
  obtain ⟨hTx', hCr'⟩ := transaction_of_crookedPairing (Ps := Ps)
    (fun R hR => by
      simp only [Ps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with h | rfl | rfl
      · exact hT.1 R ((List.eraseIdx_sublist T.paths idx₁.1).subset h)
      · exact ⟨hPa_p, hPa_proper⟩
      · exact ⟨hPb_p, hPb_proper⟩)
    hPs_disj (hmap_Ps ▸ hcpD)
  have hpa_e : pa < P.edges.length := by omega
  have hdrop_not : P.edges[pa]'hpa_e ∉ (unionPaths Ps).edges := by
    rintro ⟨R, hR, heR⟩
    have hJp := (hP_p.2.2.2.2 ⟨pa, hpa_e⟩).2.2
    rw [List.getD_eq_getElem _ _ (by omega : pa < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : pa + 1 < P.verts.length)] at hJp
    have hend_in : ∀ (R' : Path), R'.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
        P.edges[pa]'hpa_e ∈ R'.edges →
        P.verts[pa]'(by omega) ∈ R'.verts ∧ P.verts[pa + 1]'(by omega) ∈ R'.verts := by
      intro R' hR' he'
      rcases List.mem_iff_getElem.mp he' with ⟨t, ht, hteq⟩
      have hEL' := hR'.2.2.1
      have hJt := (hR'.2.2.2.2 ⟨t, ht⟩).2.2
      rw [List.getD_eq_getElem _ _ (by omega : t < R'.verts.length),
          List.getD_eq_getElem _ _ (by omega : t + 1 < R'.verts.length)] at hJt
      have heq_e : S.graph.edge ⟨R'.edges[t]'ht, (hR'.2.2.2.2 ⟨t, ht⟩).1⟩ =
          S.graph.edge ⟨P.edges[pa]'hpa_e, (hP_p.2.2.2.2 ⟨pa, hpa_e⟩).1⟩ := by
        congr 1; exact Fin.ext hteq
      simp only [Fin.getElem_fin] at hJp hJt
      rw [heq_e] at hJt
      rcases hJp with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hJt with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact ⟨(a1.symm.trans b1) ▸ List.getElem_mem _, (a2.symm.trans b2) ▸ List.getElem_mem _⟩
      · exact ⟨(a1.symm.trans b1) ▸ List.getElem_mem _, (a2.symm.trans b2) ▸ List.getElem_mem _⟩
      · exact ⟨(a2.symm.trans b2) ▸ List.getElem_mem _, (a1.symm.trans b1) ▸ List.getElem_mem _⟩
      · exact ⟨(a2.symm.trans b2) ▸ List.getElem_mem _, (a1.symm.trans b1) ▸ List.getElem_mem _⟩
    simp only [Ps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with h | rfl | rfl
    · rcases List.mem_iff_getElem.mp h with ⟨j, hj, rfl⟩
      let lift : Fin T.paths.length := ⟨if j < idx₁.1 then j else j + 1, by split_ifs <;> omega⟩
      have hget : (T.paths.eraseIdx idx₁.1)[j]'hj = T.paths[lift] := hget_er j hj
      have hne : lift ≠ idx₁ := fun hc => by have hv := congrArg Fin.val hc; dsimp only [lift] at hv; split_ifs at hv <;> omega
      rw [hget] at heR
      obtain ⟨hv0, _⟩ := hend_in T.paths[lift] (hT.1 _ (List.getElem_mem _)).1 heR
      exact hT.2.1 idx₁ lift hne.symm _ (List.getElem_mem _) hv0
    · obtain ⟨_, hv1⟩ := hend_in Pa hPa_p heR
      rcases (Path.mem_append_verts_iff hsubA.1 hQar.1 hjA _).mp hv1 with h1 | h2
      · rcases (Path.mem_subpath_verts_iff (Nat.zero_le _) (by omega) _).mp h1 with ⟨t, _, ht2, _, hteq⟩
        have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp hteq; omega
      · have heq := hQam idx₁ _ (List.mem_reverse.mp h2) (List.getElem_mem _)
        rw [hQal] at heq; have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp heq; omega
    · obtain ⟨hv0, _⟩ := hend_in Pb hPb_p heR
      rcases (Path.mem_append_verts_iff hQb.1 hsubB.1 hjB _).mp hv0 with h1 | h2
      · have heq := hQbm idx₁ _ h1 (List.getElem_mem _)
        rw [hQbl] at heq; have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp heq; omega
      · rcases (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp h2 with ⟨t, ht1, _, _, hteq⟩
        have := (List.Nodup.getElem_inj_iff hP_p.2.1).mp hteq; omega
  refine ⟨⟨Ps⟩, hTx', hCr', hlen_Ps, hpa_e, hdrop_not, ?_⟩
  intro R hR
  simp only [Ps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with h | rfl | rfl
  · exact Or.inl ((List.eraseIdx_sublist T.paths idx₁.1).subset h)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- **`[KTW, Lemma 3.5]`** (`[RS9, (3.3)]`, transaction form): given a crooked transaction `T` in a
valid society `S` and two pairwise vertex-disjoint proper paths `Q₁, Q₂` in `S.graph`, each
starting at a fresh society vertex `Qᵢ.first ∈ S.sites \ V(T)` and ending at an internal vertex
`Qᵢ.last ∈ T.paths[idxᵢ].inner` (with no other vertex in `V(T)`), there exists a crooked
transaction `T'` in `S` obtained by either:
* **(i)** replacing `T.paths[idx₁]` by `P₁_prefix ++ Q₁.reverse` or `Q₁ ++ P₁_suffix` (order `|T|`),
* **(ii)** replacing `T.paths[idx₂]` by `P₂_prefix ++ Q₂.reverse` or `Q₂ ++ P₂_suffix` (order `|T|`), or
* **(iii)** (only when `3 ≤ |T|` and `idx₁ = idx₂`) replacing `T.paths[idx₁]` by two disjoint paths
  combining the two disjoint end-pieces of `T.paths[idx₁]` with `Q₁` and `Q₂` (order `|T| + 1`).
In every case we return the exact index `idx`, the explicit subpaths, and the path-edge inclusion. -/
theorem ktw_lemma_3_5 {S : Society} (hS : S.IsValid) {T : Transaction}
    (hT : T.IsTransaction S) (hC : T.IsCrooked S.sites)
    (idx₁ idx₂ : Fin T.paths.length) (Q₁ Q₂ : Path)
    (hQ1_path : Q₁.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ2_path : Q₂.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ1_site : Q₁.first ∈ S.sites) (hQ2_site : Q₂.first ∈ S.sites)
    (hQ1_proper : ∀ v ∈ Q₁.verts, v ≠ Q₁.first → v ∉ S.sites)
    (hQ2_proper : ∀ v ∈ Q₂.verts, v ≠ Q₂.first → v ∉ S.sites)
    (hQ12_disj : ∀ v ∈ Q₁.verts, v ∉ Q₂.verts)
    (pos₁ : ℕ) (hpos1_gt : 0 < pos₁) (hpos1_lt : pos₁ + 1 < T.paths[idx₁].verts.length)
    (hQ1_last : Q₁.last = T.paths[idx₁].verts[pos₁]'(by omega))
    (hQ1_meet : ∀ j : Fin T.paths.length, ∀ v ∈ Q₁.verts, v ∈ T.paths[j].verts → v = Q₁.last)
    (pos₂ : ℕ) (hpos2_gt : 0 < pos₂) (hpos2_lt : pos₂ + 1 < T.paths[idx₂].verts.length)
    (hQ2_last : Q₂.last = T.paths[idx₂].verts[pos₂]'(by omega))
    (hQ2_meet : ∀ j : Fin T.paths.length, ∀ v ∈ Q₂.verts, v ∈ T.paths[j].verts → v = Q₂.last) :
    ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧
      (T'.paths.length = T.paths.length ∨ (3 ≤ T.paths.length ∧ T'.paths.length = T.paths.length + 1)) ∧
      ∃ (idx : Fin T.paths.length) (dIdx : ℕ) (hdIdx : dIdx < T.paths[idx].edges.length),
        ((idx = idx₁ ∧ (dIdx = pos₁ ∨ dIdx + 1 = pos₁)) ∨
         (idx = idx₂ ∧ (dIdx = pos₂ ∨ dIdx + 1 = pos₂))) ∧
        T.paths[idx].edges[dIdx]'hdIdx ∉ (unionPaths T'.paths).edges ∧
        ∀ P' ∈ T'.paths, P' ∈ T.paths ∨
          P' = (T.paths[idx₁].subpath 0 pos₁).append Q₁.reverse ∨
          P' = Q₁.append (T.paths[idx₁].subpath pos₁ (T.paths[idx₁].verts.length - 1)) ∨
          P' = (T.paths[idx₂].subpath 0 pos₂).append Q₂.reverse ∨
          P' = Q₂.append (T.paths[idx₂].subpath pos₂ (T.paths[idx₂].verts.length - 1)) := by
  have hcp := hT.isCrookedPairing hC
  let pairs := T.paths.map fun P => (P.first, P.last)
  have hlen_p : pairs.length = T.paths.length := List.length_map _
  have hfirst_mem : ∀ j : Fin T.paths.length, T.paths[j].first ∈ T.paths[j].verts := fun j => by
    have hp := List.length_pos_of_ne_nil (hT.1 T.paths[j] (List.getElem_mem j.2)).1.1
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]
    exact List.getElem_mem _
  have hlast_mem : ∀ j : Fin T.paths.length, T.paths[j].last ∈ T.paths[j].verts := fun j => by
    have hp := List.length_pos_of_ne_nil (hT.1 T.paths[j] (List.getElem_mem j.2)).1.1
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (Nat.sub_lt hp Nat.one_pos)]
    exact List.getElem_mem _
  have hQ_first_mem : ∀ Q : Path, Q.verts ≠ [] → Q.first ∈ Q.verts := fun Q hne => by
    have hp := List.length_pos_of_ne_nil hne
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]
    exact List.getElem_mem _
  have hQ_last_mem : ∀ Q : Path, Q.verts ≠ [] → Q.last ∈ Q.verts := fun Q hne => by
    have hp := List.length_pos_of_ne_nil hne
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (Nat.sub_lt hp Nat.one_pos)]
    exact List.getElem_mem _
  have hQ1_ne_last : Q₁.first ≠ Q₁.last := fun heq => by
    have h1 := hQ1_last ▸ heq.symm
    have hinner : T.paths[idx₁].verts[pos₁]'(by omega) ∈ T.paths[idx₁].inner := by
      have hp := (hT.1 T.paths[idx₁] (List.getElem_mem idx₁.2)).1
      rw [Path.mem_inner_iff hp.2.1 hp.1]
      refine ⟨List.getElem_mem _, ?_, ?_⟩
      · intro h; unfold Path.first at h
        rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
        have := (List.Nodup.getElem_inj_iff hp.2.1).mp h; omega
      · intro h; unfold Path.last at h
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
        have := (List.Nodup.getElem_inj_iff hp.2.1).mp h; omega
    exact (hT.1 T.paths[idx₁] (List.getElem_mem idx₁.2)).2 _ hinner (h1 ▸ hQ1_site)
  have hQ2_ne_last : Q₂.first ≠ Q₂.last := fun heq => by
    have h1 := hQ2_last ▸ heq.symm
    have hinner : T.paths[idx₂].verts[pos₂]'(by omega) ∈ T.paths[idx₂].inner := by
      have hp := (hT.1 T.paths[idx₂] (List.getElem_mem idx₂.2)).1
      rw [Path.mem_inner_iff hp.2.1 hp.1]
      refine ⟨List.getElem_mem _, ?_, ?_⟩
      · intro h; unfold Path.first at h
        rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
        have := (List.Nodup.getElem_inj_iff hp.2.1).mp h; omega
      · intro h; unfold Path.last at h
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
        have := (List.Nodup.getElem_inj_iff hp.2.1).mp h; omega
    exact (hT.1 T.paths[idx₂] (List.getElem_mem idx₂.2)).2 _ hinner (h1 ▸ hQ2_site)
  have hw1_not : Q₁.first ∉ pairEnds pairs := fun hmem => by
    rcases mem_pairEnds_iff.mp hmem with ⟨p, hp, h1 | h2⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      have hj' : j < T.paths.length := by simpa [pairs] using hj
      have hm : Q₁.first ∈ T.paths[j].verts := by
        simp only [pairs, List.getElem_map] at h1; exact h1 ▸ hfirst_mem ⟨j, hj'⟩
      exact hQ1_ne_last (hQ1_meet ⟨j, hj'⟩ _ (hQ_first_mem Q₁ hQ1_path.1) hm)
    · rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      have hj' : j < T.paths.length := by simpa [pairs] using hj
      have hm : Q₁.first ∈ T.paths[j].verts := by
        simp only [pairs, List.getElem_map] at h2; exact h2 ▸ hlast_mem ⟨j, hj'⟩
      exact hQ1_ne_last (hQ1_meet ⟨j, hj'⟩ _ (hQ_first_mem Q₁ hQ1_path.1) hm)
  have hw2_not : Q₂.first ∉ pairEnds pairs := fun hmem => by
    rcases mem_pairEnds_iff.mp hmem with ⟨p, hp, h1 | h2⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      have hj' : j < T.paths.length := by simpa [pairs] using hj
      have hm : Q₂.first ∈ T.paths[j].verts := by
        simp only [pairs, List.getElem_map] at h1; exact h1 ▸ hfirst_mem ⟨j, hj'⟩
      exact hQ2_ne_last (hQ2_meet ⟨j, hj'⟩ _ (hQ_first_mem Q₂ hQ2_path.1) hm)
    · rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      have hj' : j < T.paths.length := by simpa [pairs] using hj
      have hm : Q₂.first ∈ T.paths[j].verts := by
        simp only [pairs, List.getElem_map] at h2; exact h2 ▸ hlast_mem ⟨j, hj'⟩
      exact hQ2_ne_last (hQ2_meet ⟨j, hj'⟩ _ (hQ_first_mem Q₂ hQ2_path.1) hm)
  have hw12 : Q₁.first ≠ Q₂.first := fun heq =>
    hQ12_disj Q₁.first (hQ_first_mem Q₁ hQ1_path.1) (heq ▸ hQ_first_mem Q₂ hQ2_path.1)
  -- Now apply `ktw_lemma_3_5_pairing`!
  have h5 := ktw_lemma_3_5_pairing hS.2.1 hcp
    ⟨idx₁.1, by rw [hlen_p]; exact idx₁.2⟩ ⟨idx₂.1, by rw [hlen_p]; exact idx₂.2⟩
    hQ1_site hQ2_site hw1_not hw2_not hw12
  rcases h5 with hc1 | hc2 | hc3 | hc4 | ⟨hm3, hidx_eq, hdouble⟩
  · obtain ⟨T', h1, h2, h3, d, hd, hdp, hdn, hmem⟩ :=
      ktw_single_crop_surgery hT idx₁ Q₁ hQ1_path hQ1_proper pos₁ hpos1_gt hpos1_lt hQ1_last hQ1_meet true
        (by simpa only [Fin.getElem_fin, List.getElem_map, ↓reduceIte] using hc1)
    exact ⟨T', h1, h2, Or.inl h3, idx₁, d, hd, Or.inl ⟨rfl, hdp⟩, hdn,
      fun R hR => by rcases hmem R hR with h | h; exact Or.inl h; exact Or.inr (Or.inl (by simpa using h))⟩
  · obtain ⟨T', h1, h2, h3, d, hd, hdp, hdn, hmem⟩ :=
      ktw_single_crop_surgery hT idx₁ Q₁ hQ1_path hQ1_proper pos₁ hpos1_gt hpos1_lt hQ1_last hQ1_meet false
        (by simpa only [Fin.getElem_fin, List.getElem_map, Bool.false_eq_true, ↓reduceIte] using hc2)
    exact ⟨T', h1, h2, Or.inl h3, idx₁, d, hd, Or.inl ⟨rfl, hdp⟩, hdn,
      fun R hR => by rcases hmem R hR with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl (by simpa using h)))⟩
  · obtain ⟨T', h1, h2, h3, d, hd, hdp, hdn, hmem⟩ :=
      ktw_single_crop_surgery hT idx₂ Q₂ hQ2_path hQ2_proper pos₂ hpos2_gt hpos2_lt hQ2_last hQ2_meet true
        (by simpa only [Fin.getElem_fin, List.getElem_map, ↓reduceIte] using hc3)
    exact ⟨T', h1, h2, Or.inl h3, idx₂, d, hd, Or.inr ⟨rfl, hdp⟩, hdn,
      fun R hR => by rcases hmem R hR with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using h))))⟩
  · obtain ⟨T', h1, h2, h3, d, hd, hdp, hdn, hmem⟩ :=
      ktw_single_crop_surgery hT idx₂ Q₂ hQ2_path hQ2_proper pos₂ hpos2_gt hpos2_lt hQ2_last hQ2_meet false
        (by simpa only [Fin.getElem_fin, List.getElem_map, Bool.false_eq_true, ↓reduceIte] using hc4)
    exact ⟨T', h1, h2, Or.inl h3, idx₂, d, hd, Or.inr ⟨rfl, hdp⟩, hdn,
      fun R hR => by rcases hmem R hR with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa using h))))⟩
  · -- Double restriction on `idx₁ = idx₂`!
    rw [hlen_p] at hm3
    have hidx12 : idx₁ = idx₂ := Fin.ext (congrArg (fun x : Fin pairs.length => x.1) hidx_eq)
    subst hidx12
    have hpos_ne : pos₁ ≠ pos₂ := fun heq => by
      subst heq
      exact hQ12_disj Q₁.last (hQ_last_mem Q₁ hQ1_path.1)
        ((hQ1_last.trans hQ2_last.symm) ▸ hQ_last_mem Q₂ hQ2_path.1)
    rcases lt_or_gt_of_ne hpos_ne with h12 | h21
    · obtain ⟨T', h1, h2, h3, hpa_e, hdn, hmem⟩ :=
        ktw_double_crop_surgery hT idx₁ Q₁ Q₂ pos₁ pos₂ hQ1_path hQ2_path hQ1_proper hQ2_proper hQ12_disj
          hpos1_gt h12 hpos2_lt hQ1_last hQ2_last hQ1_meet hQ2_meet
          (by simpa only [Fin.getElem_fin, List.getElem_map] using hdouble)
      exact ⟨T', h1, h2, Or.inr ⟨hm3, h3⟩, idx₁, pos₁, hpa_e, Or.inl ⟨rfl, Or.inl rfl⟩, hdn,
        fun R hR => by
          rcases hmem R hR with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
    · have h5' := ktw_lemma_3_5_pairing hS.2.1 hcp
        ⟨idx₁.1, by rw [hlen_p]; exact idx₁.2⟩ ⟨idx₁.1, by rw [hlen_p]; exact idx₁.2⟩
        hQ2_site hQ1_site hw2_not hw1_not hw12.symm
      rcases h5' with hc1' | hc2' | hc3' | hc4' | ⟨_, _, hdouble'⟩
      · obtain ⟨T', h1, h2, h3, d, hd, hdp, hdn, hmem⟩ :=
          ktw_single_crop_surgery hT idx₁ Q₂ hQ2_path hQ2_proper pos₂ hpos2_gt hpos2_lt hQ2_last hQ2_meet true
            (by simpa only [Fin.getElem_fin, List.getElem_map, ↓reduceIte] using hc1')
        exact ⟨T', h1, h2, Or.inl h3, idx₁, d, hd, Or.inr ⟨rfl, hdp⟩, hdn,
          fun R hR => by rcases hmem R hR with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using h))))⟩
      · obtain ⟨T', h1, h2, h3, d, hd, hdp, hdn, hmem⟩ :=
          ktw_single_crop_surgery hT idx₁ Q₂ hQ2_path hQ2_proper pos₂ hpos2_gt hpos2_lt hQ2_last hQ2_meet false
            (by simpa only [Fin.getElem_fin, List.getElem_map, Bool.false_eq_true, ↓reduceIte] using hc2')
        exact ⟨T', h1, h2, Or.inl h3, idx₁, d, hd, Or.inr ⟨rfl, hdp⟩, hdn,
          fun R hR => by rcases hmem R hR with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa using h))))⟩
      · obtain ⟨T', h1, h2, h3, d, hd, hdp, hdn, hmem⟩ :=
          ktw_single_crop_surgery hT idx₁ Q₁ hQ1_path hQ1_proper pos₁ hpos1_gt hpos1_lt hQ1_last hQ1_meet true
            (by simpa only [Fin.getElem_fin, List.getElem_map, ↓reduceIte] using hc3')
        exact ⟨T', h1, h2, Or.inl h3, idx₁, d, hd, Or.inl ⟨rfl, hdp⟩, hdn,
          fun R hR => by rcases hmem R hR with h | h; exact Or.inl h; exact Or.inr (Or.inl (by simpa using h))⟩
      · obtain ⟨T', h1, h2, h3, d, hd, hdp, hdn, hmem⟩ :=
          ktw_single_crop_surgery hT idx₁ Q₁ hQ1_path hQ1_proper pos₁ hpos1_gt hpos1_lt hQ1_last hQ1_meet false
            (by simpa only [Fin.getElem_fin, List.getElem_map, Bool.false_eq_true, ↓reduceIte] using hc4')
        exact ⟨T', h1, h2, Or.inl h3, idx₁, d, hd, Or.inl ⟨rfl, hdp⟩, hdn,
          fun R hR => by rcases hmem R hR with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl (by simpa using h)))⟩
      · obtain ⟨T', h1, h2, h3, hpb_e, hdn, hmem⟩ :=
          ktw_double_crop_surgery hT idx₁ Q₂ Q₁ pos₂ pos₁ hQ2_path hQ1_path hQ2_proper hQ1_proper
            (fun v hv2 hv1 => hQ12_disj v hv1 hv2)
            hpos2_gt h21 hpos1_lt hQ2_last hQ1_last hQ2_meet hQ1_meet
            (by simpa only [Fin.getElem_fin, List.getElem_map] using hdouble')
        exact ⟨T', h1, h2, Or.inr ⟨hm3, h3⟩, idx₁, pos₂, hpb_e, Or.inr ⟨rfl, Or.inl rfl⟩, hdn,
          fun R hR => by
            rcases hmem R hR with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inl h))⟩

end

end MinorDecomp
