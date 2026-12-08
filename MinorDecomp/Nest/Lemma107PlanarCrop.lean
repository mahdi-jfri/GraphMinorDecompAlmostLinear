module

public import MinorDecomp.Nest.CropFamily
public import MinorDecomp.Nest.StripRect
public import MinorDecomp.Nest.Lemma107Layers
public import MinorDecomp.Nest.InnerCropRing
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Band Restricting, Strip Extraction, and Rectangle Cutting (`AA^R`, Lemma 10.7)

Provides the reusable cyclic-order, two-segment splitting, and mixed-edge prefix helpers, plus the
two-stage restricting pipeline (`runPlanarCropStage1` and `runPlanarCropStage`) that restrictions a
planar linkage and guards at `C_g`, runs `wall_lemma_10_6_single_strip`, cuts the retained rectangle
`rect`, splits `rc.Ω_g` into `inG1` and `inG2`, and proves guard avoidance of `rect`.
-/

namespace MinorDecomp

/-! ## 1. Reusable cyclic-order and two-segment splitting helpers -/

public section

/-- If `A` and `B` are both `CyclicSublist`s of a duplicate-free list `C`, and every element of `A`
lies in `B`, then `CyclicSublist A B`. -/
theorem cyclicSublist_of_subset {A B C : List ℕ} (hC : C.Nodup)
    (hAC : CyclicSublist A C) (hBC : CyclicSublist B C) (hsub : ∀ x ∈ A, x ∈ B) :
    CyclicSublist A B := by
  classical
  obtain ⟨rB, hrB⟩ := hBC
  obtain ⟨rA, hrA⟩ := hAC
  let C' := C.rotate rB
  have hC'_nd : C'.Nodup := List.nodup_rotate.mpr hC
  have hfilter_eq : ∀ {L M : List ℕ}, L.Sublist M → M.Nodup → M.filter (fun x => decide (x ∈ L)) = L := by
    intro L M hLM
    induction hLM with
    | slnil => intro _; simp
    | cons a h12 ih =>
      intro hnd
      have hnd' := (List.nodup_cons.mp hnd).2
      have ha_not : a ∉ _ := fun ha => (List.nodup_cons.mp hnd).1 (h12.subset ha)
      simp only [List.filter_cons, decide_eq_true_eq, ha_not, ↓reduceIte]
      exact ih hnd'
    | @cons_cons l1 l2 a h12 ih =>
      intro hnd
      have hnd' := (List.nodup_cons.mp hnd).2
      have ha_not : a ∉ l2 := (List.nodup_cons.mp hnd).1
      simp only [List.filter_cons, List.mem_cons, true_or, decide_true, ↓reduceIte]
      congr 1
      have hcongr : l2.filter (fun x => decide (x = a ∨ x ∈ l1)) = l2.filter (fun x => decide (x ∈ l1)) := by
        apply List.filter_congr; intro x hx
        have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
        simp [hxa]
      rw [hcongr]; exact ih hnd'
  have hB_flt : C'.filter (fun x => decide (x ∈ B)) = B := hfilter_eq hrB hC'_nd
  have hA_rot : ∃ r', A.Sublist (C'.rotate r') := by
    refine ⟨(rA + C.length - rB % C.length) % C.length, ?_⟩
    by_cases h0 : C.length = 0
    · have hC0 : C = [] := List.eq_nil_of_length_eq_zero h0
      subst hC0; simpa [C'] using hrA
    · have hpos : 0 < C.length := Nat.pos_of_ne_zero h0
      have hr : C'.rotate ((rA + C.length - rB % C.length) % C.length) = C.rotate rA := by
        dsimp only [C']
        rw [List.rotate_rotate, ← List.rotate_mod C (rB + _), ← List.rotate_mod C rA]
        congr 1
        have hlt := Nat.mod_lt rB hpos
        have h1 : (rB + (rA + C.length - rB % C.length) % C.length) % C.length =
            (rB % C.length + (rA + C.length - rB % C.length)) % C.length := by
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [h1, show rB % C.length + (rA + C.length - rB % C.length) = rA + C.length by omega,
            Nat.add_mod_right]
      rwa [hr]
  obtain ⟨r', hr'⟩ := hA_rot
  have hsub_flt : ∀ {L M : List ℕ} (p : ℕ → Bool), L.Sublist M → (∀ x ∈ L, p x = true) → L.Sublist (M.filter p) := by
    intro L M p hLM
    induction hLM with
    | slnil => intro _; exact List.Sublist.slnil
    | cons a _ ih =>
      intro hp
      simp only [List.filter_cons]
      split_ifs
      · exact List.Sublist.cons a (ih hp)
      · exact ih hp
    | cons_cons a _ ih =>
      intro hp
      have hpa : p a = true := hp a List.mem_cons_self
      simp only [List.filter_cons, hpa, ↓reduceIte]
      exact List.Sublist.cons_cons a (ih fun x hx => hp x (List.mem_cons_of_mem a hx))
  have hA_flt : A.Sublist ((C'.rotate r').filter (fun x => decide (x ∈ B))) :=
    hsub_flt _ hr' (fun x hx => decide_eq_true (hsub x hx))
  have hflt_rot : ∀ (L : List ℕ) (p : ℕ → Bool) (r : ℕ),
      (L.rotate r).filter p = (L.filter p).rotate ((L.take (r % L.length)).filter p).length := by
    intro L p r
    by_cases h0 : L.length = 0
    · have hL0 : L = [] := List.eq_nil_of_length_eq_zero h0; subst hL0; simp
    · have hpos : 0 < L.length := Nat.pos_of_ne_zero h0
      have hlt : r % L.length < L.length := Nat.mod_lt r hpos
      rw [← List.rotate_mod L r, List.rotate_eq_drop_append_take (le_of_lt hlt), List.filter_append]
      have hsplit : L.filter p = (L.take (r % L.length)).filter p ++ (L.drop (r % L.length)).filter p := by
        rw [← List.filter_append, List.take_append_drop]
      conv_rhs => rw [hsplit]
      rw [List.rotate_append_length_eq]
  rw [hflt_rot C' _ r', hB_flt] at hA_flt
  exact ⟨_, hA_flt⟩

/-- If `CyclicSublist (a :: tl) Ω` with `Ω.Nodup`, then rotating `Ω` by `Ω.idxOf a` places `a` at
head and makes `a :: tl` a plain `Sublist` of `Ω.rotate (Ω.idxOf a)`. -/
theorem cyclicSublist_rotate_head {a : ℕ} {tl Ω : List ℕ} (hΩ : Ω.Nodup)
    (hcyc : CyclicSublist (a :: tl) Ω) :
    (a :: tl).Sublist (Ω.rotate (Ω.idxOf a)) ∧ (Ω.rotate (Ω.idxOf a)).head? = some a := by
  obtain ⟨r, hr⟩ := hcyc
  have ha_mem : a ∈ Ω := List.mem_rotate.mp (hr.subset List.mem_cons_self)
  have hpos : 0 < Ω.length := List.length_pos_of_mem ha_mem
  have hidx_lt : Ω.idxOf a < Ω.length := List.idxOf_lt_length_iff.mpr ha_mem
  have hhd : (Ω.rotate (Ω.idxOf a)).head? = some a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_rotate]; exact hpos)]
    simp [List.getElem_rotate, Nat.mod_eq_of_lt hidx_lt]
  have hr_mod : (a :: tl).Sublist (Ω.rotate (r % Ω.length)) := by rwa [List.rotate_mod]
  let M := Ω.rotate (r % Ω.length)
  have hM_nd : M.Nodup := List.nodup_rotate.mpr hΩ
  have ha_M : a ∈ M := hr_mod.subset List.mem_cons_self
  let k := M.idxOf a
  have hk_lt : k < M.length := List.idxOf_lt_length_iff.mpr ha_M
  have hMk : M[k]'hk_lt = a := List.getElem_idxOf hk_lt
  have hsub_drop : (a :: tl).Sublist (M.drop k) := by
    have hrM : (a :: tl).Sublist M := hr_mod
    have hsplit : M = M.take k ++ M.drop k := (List.take_append_drop k M).symm
    rw [hsplit] at hrM
    have h1 : ∀ {L1 L2 : List ℕ}, (a :: tl).Sublist (L1 ++ L2) → a ∉ L1 → (a :: tl).Sublist L2 := by
      intro L1 L2 hs hnot
      induction L1 with
      | nil => simpa using hs
      | cons x xs ih =>
        cases hs with
        | cons _ hs' => exact ih hs' (fun h => hnot (List.mem_cons_of_mem _ h))
        | cons_cons _ _ => exact (hnot List.mem_cons_self).elim
    refine h1 hrM (fun hmem => ?_)
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take] at hj
    have hj_lt : j < M.length := lt_of_lt_of_le (lt_of_lt_of_le hj (Nat.min_le_left _ _)) (le_of_lt hk_lt)
    rw [List.getElem_take] at hget
    have hj_eq : j = k := (List.Nodup.getElem_inj_iff hM_nd).mp (hget.trans hMk.symm)
    omega
  have hrot_eq : M.rotate k = Ω.rotate (Ω.idxOf a) := by
    have hMrot_hd : (M.rotate k)[0]'(by rw [List.length_rotate]; exact List.length_pos_of_mem ha_M) = a := by
      simp [List.getElem_rotate, Nat.mod_eq_of_lt hk_lt, hMk]
    have hrot_add : M.rotate k = Ω.rotate ((r % Ω.length + k) % Ω.length) := by
      dsimp only [M]; rw [List.rotate_rotate, List.rotate_mod]
    have hidx_eq : (r % Ω.length + k) % Ω.length = Ω.idxOf a := by
      have hlt' : (r % Ω.length + k) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      have hget : Ω[(r % Ω.length + k) % Ω.length]'hlt' = a := by
        have h0 : (Ω.rotate ((r % Ω.length + k) % Ω.length))[0]'(by rw [List.length_rotate]; exact hpos) = a := by
          have := congrArg (fun L : List ℕ => L.getD 0 0) hrot_add
          rw [List.getD_eq_getElem _ _ (by rw [List.length_rotate]; exact List.length_pos_of_mem ha_M),
              List.getD_eq_getElem _ _ (by rw [List.length_rotate]; exact hpos)] at this
          exact this.symm.trans hMrot_hd
        simpa [List.getElem_rotate] using h0
      exact (List.Nodup.getElem_inj_iff hΩ).mp (hget.trans (List.getElem_idxOf hidx_lt).symm)
    rw [hrot_add, hidx_eq]
  have hsub_rot : (a :: tl).Sublist (M.rotate k) := by
    rw [List.rotate_eq_drop_append_take (le_of_lt hk_lt)]
    exact hsub_drop.trans (List.sublist_append_left _ _)
  exact ⟨hrot_eq ▸ hsub_rot, hhd⟩

/-- If `L` is `Nodup`, `X.Sublist L`, `Wall.IsSegmentList L X`, and `1 ≤ X.length`, then `X` is a
contiguous slice `(L.drop i0).take X.length` with `i0 + X.length ≤ L.length`. -/
theorem segment_sublist_is_slice {L X : List ℕ} (hL : L.Nodup) (hsub : X.Sublist L)
    (hseg : Wall.IsSegmentList L X) (hX_len : 1 ≤ X.length) :
    let i0 := L.idxOf (X[0]'(by omega))
    let i1 := L.idxOf (X[X.length - 1]'(by omega))
    i0 ≤ i1 ∧ i1 < L.length ∧ i1 - i0 + 1 = X.length ∧
    (L.drop i0).take X.length = X := by
  intro i0 i1
  obtain ⟨r, hr_pref⟩ := hseg
  have hX_mem : ∀ v ∈ X, v ∈ L := fun v hv => hsub.subset hv
  have hposL : 0 < L.length := List.length_pos_of_mem (hX_mem _ (List.getElem_mem (by omega : 0 < X.length)))
  have hi0_lt : i0 < L.length := List.idxOf_lt_length_iff.mpr (hX_mem _ (List.getElem_mem (by omega : 0 < X.length)))
  have hi1_lt : i1 < L.length := List.idxOf_lt_length_iff.mpr (hX_mem _ (List.getElem_mem (by omega : X.length - 1 < X.length)))
  have hsub_idx : ∀ a b : ℕ, (ha : a < X.length) → (hb : b < X.length) → a < b →
      L.idxOf (X[a]'ha) < L.idxOf (X[b]'hb) := fun a b ha hb hab =>
    Wall.sublist_idxOf_lt hsub hL ha hb hab
  have hi01 : i0 ≤ i1 := by
    by_cases h1 : X.length = 1
    · have : X[0]'(by omega) = X[X.length - 1]'(by omega) := by congr 1; omega
      simp [i0, i1, this]
    · exact le_of_lt (hsub_idx 0 (X.length - 1) (by omega) (by omega) (by omega))
  have hgetX : ∀ k (hk : k < X.length), X[k]'hk = L[(k + r) % L.length]'(Nat.mod_lt _ hposL) := by
    intro k hk
    have h1 := hr_pref.getElem hk
    rw [List.getElem_rotate] at h1
    exact h1
  have hr_mod : r % L.length = i0 := by
    have h0 := hgetX 0 (by omega); simp only [Nat.zero_add] at h0
    exact (List.Nodup.getElem_inj_iff hL).mp (h0.symm.trans (List.getElem_idxOf hi0_lt).symm)
  have hno_wrap : i0 + X.length ≤ L.length := by
    by_cases hi0 : i0 = 0
    · simpa [hi0] using hsub.length_le
    · by_contra hgt; push Not at hgt
      have hd_lt : L.length - i0 < X.length := by omega
      have hd_pos : 0 < L.length - i0 := by omega
      have hwrap_val : X[L.length - i0]'hd_lt = L[0]'hposL := by
        rw [hgetX (L.length - i0) hd_lt]
        have hmod : (L.length - i0 + r) % L.length = 0 := by
          rw [Nat.add_mod, hr_mod, Nat.mod_eq_of_lt (by omega : L.length - i0 < L.length),
              show L.length - i0 + i0 = L.length by omega, Nat.mod_self]
        congr 1
      have hlt0 := hsub_idx 0 (L.length - i0) (by omega) hd_lt hd_pos
      rw [hwrap_val, List.Nodup.idxOf_getElem hL 0 hposL] at hlt0
      omega
  have hi1_eq : i1 = i0 + (X.length - 1) := by
    have hlast := hgetX (X.length - 1) (by omega)
    have hmod : (X.length - 1 + r) % L.length = i0 + (X.length - 1) := by
      rw [Nat.add_mod, hr_mod, Nat.mod_eq_of_lt (by omega : X.length - 1 < L.length),
          Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
    have hlast' : X[X.length - 1]'(by omega) = L[i0 + (X.length - 1)]'(by omega) := hlast.trans (by congr 1)
    exact (List.Nodup.getElem_inj_iff hL).mp ((List.getElem_idxOf hi1_lt).trans hlast')
  refine ⟨hi01, hi1_lt, by omega, ?_⟩
  apply List.ext_getElem (by simp; omega)
  intro k hk1 hk2
  rw [List.getElem_take, List.getElem_drop, hgetX k hk2]
  have hmod : (k + r) % L.length = i0 + k := by
    rw [Nat.add_mod, hr_mod, Nat.mod_eq_of_lt (by omega : k < L.length),
        Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
  congr 1; exact hmod.symm

/-- A contiguous segment `Y'` of length `≥ 3` that is a sublist of a forward segment `Y` of a
duplicate-free list `Ω` must itself be a forward segment of `Ω`. -/
theorem segment_forward_of_sublist_forward {Ω Y Y' : List ℕ} (hΩ : Ω.Nodup)
    (hY : Wall.IsSegmentList Ω Y) (hsub : Y'.Sublist Y) (h3 : 3 ≤ Y'.length)
    (hor : Wall.IsSegmentList Ω Y' ∨ Wall.IsSegmentList Ω Y'.reverse) :
    Wall.IsSegmentList Ω Y' := by
  rcases hor with hfwd | hrev
  · exact hfwd
  · exfalso
    obtain ⟨rY, hrY⟩ := hY
    let L := Ω.rotate rY
    have hL_nd : L.Nodup := List.nodup_rotate.mpr hΩ
    have hY'_sub_L : Y'.Sublist L := hsub.trans hrY.sublist
    have hpos : 0 < L.length := List.length_pos_of_mem (hY'_sub_L.subset (List.getElem_mem (by omega : 0 < Y'.length)))
    obtain ⟨r', hr'⟩ := hrev
    have hr'_L : Y'.reverse <+: L.rotate ((r' + Ω.length - rY % Ω.length) % Ω.length) := by
      have hposΩ : 0 < Ω.length := by simpa [L] using hpos
      have hrot : L.rotate ((r' + Ω.length - rY % Ω.length) % Ω.length) = Ω.rotate r' := by
        dsimp only [L]
        rw [List.rotate_rotate, ← List.rotate_mod Ω (rY + _), ← List.rotate_mod Ω r']
        congr 1; have := Nat.mod_lt rY hposΩ
        have h1 : (rY + (r' + Ω.length - rY % Ω.length) % Ω.length) % Ω.length =
            (rY % Ω.length + (r' + Ω.length - rY % Ω.length)) % Ω.length := by
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [h1, show rY % Ω.length + (r' + Ω.length - rY % Ω.length) = r' + Ω.length by omega,
            Nat.add_mod_right]
      rwa [hrot]
    let rr := (r' + Ω.length - rY % Ω.length) % Ω.length
    have hgetR : ∀ k (hk : k < Y'.length), Y'[Y'.length - 1 - k]'(by omega) = L[(k + rr) % L.length]'(Nat.mod_lt _ hpos) := by
      intro k hk
      have h := hr'_L.getElem (by rw [List.length_reverse]; exact hk)
      rw [List.getElem_reverse, List.getElem_rotate] at h
      exact h
    have h01 := Wall.sublist_idxOf_lt hY'_sub_L hL_nd (i := 0) (j := 1) (by omega) (by omega) (by omega)
    have h12 := Wall.sublist_idxOf_lt hY'_sub_L hL_nd (i := 1) (j := 2) (by omega) (by omega) (by omega)
    have h2_eq : L.idxOf (Y'[2]'(by omega)) = ((Y'.length - 3) + rr) % L.length := by
      have h := hgetR (Y'.length - 3) (by omega)
      have hidx : Y'.length - 1 - (Y'.length - 3) = 2 := by omega
      simp only [hidx] at h; rw [h, List.Nodup.idxOf_getElem hL_nd]
    have h1_eq : L.idxOf (Y'[1]'(by omega)) = ((Y'.length - 2) + rr) % L.length := by
      have h := hgetR (Y'.length - 2) (by omega)
      have hidx : Y'.length - 1 - (Y'.length - 2) = 1 := by omega
      simp only [hidx] at h; rw [h, List.Nodup.idxOf_getElem hL_nd]
    have h0_eq : L.idxOf (Y'[0]'(by omega)) = ((Y'.length - 1) + rr) % L.length := by
      have h := hgetR (Y'.length - 1) (by omega)
      have hidx : Y'.length - 1 - (Y'.length - 1) = 0 := by omega
      simp only [hidx] at h; rw [h, List.Nodup.idxOf_getElem hL_nd]
    rw [h0_eq, h1_eq] at h01
    rw [h1_eq, h2_eq] at h12
    set p := ((Y'.length - 3) + rr) % L.length
    have hp_lt : p < L.length := Nat.mod_lt _ hpos
    have hL3 : 3 ≤ L.length := le_trans h3 hY'_sub_L.length_le
    have h1m : ((Y'.length - 2) + rr) % L.length = (p + 1) % L.length := by
      rw [show (Y'.length - 2) + rr = ((Y'.length - 3) + rr) + 1 by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L.length)]
    have h0m : ((Y'.length - 1) + rr) % L.length = (p + 2) % L.length := by
      rw [show (Y'.length - 1) + rr = ((Y'.length - 3) + rr) + 2 by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < L.length)]
    rw [h1m, h0m] at h01
    rw [h1m] at h12
    by_cases h1 : p + 1 < L.length
    · rw [Nat.mod_eq_of_lt h1] at h12; omega
    · have hp_end : p = L.length - 1 := by omega
      rw [hp_end, show L.length - 1 + 1 = L.length by omega, Nat.mod_self,
          show L.length - 1 + 2 = L.length + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h01
      omega

/-- Splitting a duplicate-free list `L` around two disjoint non-overlapping slices `A = (L.drop a0).take la`
and `B = (L.drop b0).take lb` (`a0 + la ≤ b0`, `b0 + lb ≤ L.length`) by rotating `L` by `a0`. -/
theorem rotate_split_two_slices {L : List ℕ} {a0 la b0 lb : ℕ}
    (hab : a0 + la ≤ b0) (hb : b0 + lb ≤ L.length) :
    let A := (L.drop a0).take la
    let B := (L.drop b0).take lb
    let G1 := (L.drop (a0 + la)).take (b0 - (a0 + la))
    let G2 := L.drop (b0 + lb) ++ L.take a0
    L.rotate a0 = A ++ G1 ++ B ++ G2 ∧
    (∀ q (hq : q < L.length), a0 + la ≤ q → q < b0 → L[q]'hq ∈ G1) ∧
    (∀ q (hq : q < L.length), (b0 + lb ≤ q ∨ q < a0) → L[q]'hq ∈ G2) := by
  intro A B G1 G2
  have h1 : L.drop a0 = A ++ G1 ++ B ++ L.drop (b0 + lb) := by
    have hs1 : L.drop a0 = A ++ L.drop (a0 + la) := by
      dsimp only [A]; rw [← List.drop_drop, List.take_append_drop]
    have hs2 : L.drop (a0 + la) = G1 ++ L.drop b0 := by
      dsimp only [G1]
      have hdrop : (L.drop (a0 + la)).drop (b0 - (a0 + la)) = L.drop b0 := by
        rw [List.drop_drop, show a0 + la + (b0 - (a0 + la)) = b0 by omega]
      rw [← hdrop, List.take_append_drop]
    have hs3 : L.drop b0 = B ++ L.drop (b0 + lb) := by
      dsimp only [B]; rw [← List.drop_drop, List.take_append_drop]
    rw [hs1, hs2, hs3, List.append_assoc, List.append_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.rotate_eq_drop_append_take (by omega : a0 ≤ L.length), h1]
    simp [G2, List.append_assoc]
  · intro q hq hq1 hq2
    have hidx : q - (a0 + la) < G1.length := by
      dsimp only [G1]; rw [List.length_take, List.length_drop]; omega
    have hget : G1[q - (a0 + la)]'hidx = L[q]'hq := by
      dsimp only [G1]; rw [List.getElem_take, List.getElem_drop]; congr 1; omega
    rw [← hget]; exact List.getElem_mem hidx
  · intro q hq hor
    dsimp only [G2]; rw [List.mem_append]
    rcases hor with hge | hlt
    · left
      have hidx : q - (b0 + lb) < (L.drop (b0 + lb)).length := by rw [List.length_drop]; omega
      have hget : (L.drop (b0 + lb))[q - (b0 + lb)]'hidx = L[q]'hq := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hget]; exact List.getElem_mem hidx
    · right
      have hidx : q < (L.take a0).length := by rw [List.length_take]; omega
      have hget : (L.take a0)[q]'hidx = L[q]'hq := by rw [List.getElem_take]
      rw [← hget]; exact List.getElem_mem hidx

/-- Helper arithmetic bounds used in the signature of `PlanarBandStepOutput`
so no `by omega` runs inside large dependent telescopes. -/
theorem bandStep_g_lt {s p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s) :
    c + Wall.lemma106L p + 1 < s := by
  have h1 := bandStepD_ring_budget (a := Wall.lemma106A) (L := Wall.lemma106L) (p := p) (c := c)
    (wall_lemma106A_pos p) hn
  unfold wallBandStepD at hc_room; omega

theorem bandStep_g_room {s p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s) :
    (c + Wall.lemma106L p + 1) + 3 * n + 3 < s := by
  have h1 := bandStepD_ring_budget (a := Wall.lemma106A) (L := Wall.lemma106L) (p := p) (c := c)
    (wall_lemma106A_pos p) hn
  unfold wallBandStepD at hc_room; omega

theorem bandStep_c_lt {s p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s) :
    c < s := by
  have := bandStep_g_lt hn hc_room; omega

theorem bandStep_8n_ge4 {n : ℕ} (hn : 10 ≤ n) : 4 ≤ 8 * n := by omega

theorem bandStep_8n_ge2 {n : ℕ} (hn : 10 ≤ n) : 2 ≤ 8 * n := by omega

theorem bandStep_rpen_lt {s p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s) :
    c + 1 + (p + 17) < s := by
  have h1 := bandStep_g_lt hn hc_room
  unfold Wall.lemma106L at h1; omega

end

public section BandStepHelpers

/-- Any prefix `P[0..b]` of an orthogonal radial path with `P.verts[b] ∈ C g` avoids `Z1` whenever
`Z1` misses `O(C r_pen)` (`r_pen < g`). -/
theorem rad_prefix_miss_Z1 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {r_pen g : Fin s} (hrg : r_pen < g)
    {Z1 : Finset ℕ}
    (hZ1_miss_O : ∀ z ∈ Z1, z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen))).verts)
    {P : Path}
    (hP : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C P)
    {b : ℕ} (hb : b < P.verts.length) (hb_Cg : P.verts[b]'hb ∈ (C g).verts) :
    ∀ t (ht : t ≤ b), P.verts[t]'(by omega) ∉ Z1 := by
  have hΓg := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
  have htr_g := T.trackNodes_fullTrace_subset hR (hN.grounded g) (hN.avoids_center g)
  have hlast_g : P.last ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ g from Nat.zero_le g.1)).1 hP.1.2.2.1
  obtain ⟨a0, a1, _, _, hCgV, _, hprefO, _, _, _, _, _, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓg (hN.separates g) htr_g hP.1.1 hP.1.2.1 hlast_g (hP.2 g)
  have hb_le : b ≤ a1 := ((hCgV ⟨b, hb⟩).mp hb_Cg).2
  have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hrg
  have hΓr := T.fullTrace_isCycle hR (hN.grounded r_pen) (hN.avoids_center r_pen)
  obtain ⟨_, _, _, hIO_v, _, _, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓr (hN.separates r_pen)
  intro t ht hz
  by_cases hta0 : t < a0
  · have hvOg : P.verts[t]'(by omega) ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts :=
      hprefO t (le_of_lt hta0)
    have hnot_cl : P.verts[t]'(by omega) ∉ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen)) (C r_pen)).verts :=
      fun hc => Set.disjoint_left.mp hpart.1 hc (Or.inl hvOg)
    have hlt_n : P.verts[t]'(by omega) ∈ {v | v < S.graph.n} := hP.1.1.2.2.2.1 _ (List.getElem_mem (by omega))
    rw [← hIO_v] at hlt_n
    rcases hlt_n with hin | hout
    · exact hnot_cl (Or.inl hin)
    · exact hZ1_miss_O _ hz hout
  · have hvCg : P.verts[t]'(by omega) ∈ (C g).verts :=
      (hCgV ⟨t, by omega⟩).mpr ⟨by dsimp only; omega, le_trans ht hb_le⟩
    have hnot_cl : P.verts[t]'(by omega) ∉ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen)) (C r_pen)).verts :=
      fun hc => Set.disjoint_left.mp hpart.1 hc (Or.inr hvCg)
    have hlt_n : P.verts[t]'(by omega) ∈ {v | v < S.graph.n} := hP.1.1.2.2.2.1 _ (List.getElem_mem (by omega))
    rw [← hIO_v] at hlt_n
    rcases hlt_n with hin | hout
    · exact hnot_cl (Or.inl hin)
    · exact hZ1_miss_O _ hz hout

/-- Forward-induction mixed-edge criterion (Lemma 10.7): if a prefix `P[0..b]` of
an orthogonal radial path avoids `Z1`, stays off the two long rectangle sides
`[x1, xR, inR, yR, y1, inL]` at all `t < b`, and every `rc.Ω_g`-vertex at `t < b` lies in
`rc.emb.vEmb '' rect.V_rect`, then every edge of `P.subpath 0 b` lies in
`O(Γ_g).edges ∪ rc.emb.eEmb '' rect.E_rect`. -/
theorem rad_prefix_edges_in_mixed {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    {P : Path}
    (hP : T.IsOrthogonal arcChoice hs (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C P)
    {b : ℕ} (hb : b < P.verts.length)
    (hnoZ : ∀ t (ht : t ≤ b), P.verts[t]'(by omega) ∉ Z_g.image rc.emb.vEmb)
    (hoff_sides : ∀ t (ht : t < b), ∀ u ∈ [rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL,
      P.verts[t]'(by omega) ≠ rc.emb.vEmb u)
    (hΩ_in : ∀ t (ht : t < b), P.verts[t]'(by omega) ∈ rc.Ω_g → P.verts[t]'(by omega) ∈ rc.emb.vEmb '' rect.V_rect) :
    ∀ e ∈ (P.subpath 0 b).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect := by
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨hI_sub, hO_sub, hIO_inter, _, _, hIO_e, hsites_O, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hEL := hP.1.1.2.2.1
  have hinv : ∀ t (ht : t ≤ b),
      (P.verts[t]'(by omega) ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨
        P.verts[t]'(by omega) ∈ rc.emb.vEmb '' rect.V_rect) ∧
      (∀ j (hj : j < t), P.edges[j]'(by omega) ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨
        P.edges[j]'(by omega) ∈ rc.emb.eEmb '' rect.E_rect) := by
    intro t; induction t with
    | zero =>
      intro _
      refine ⟨Or.inl ?_, fun j hj => by omega⟩
      have h0 : P.verts[0]'(by omega) = P.first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
      rw [h0]; exact hsites_O _ hP.1.2.1
    | succ t ih =>
      intro ht
      obtain ⟨hu_or, hprev⟩ := ih (by omega)
      have he_lt : t < P.edges.length := by omega
      obtain ⟨hem, _, hJ⟩ := hP.1.1.2.2.2.2 ⟨t, he_lt⟩
      rw [List.getD_eq_getElem _ _ (by omega : t < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : t + 1 < P.verts.length)] at hJ
      have he_or : P.edges[t]'he_lt ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∨
          P.edges[t]'he_lt ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
        have h : P.edges[t]'he_lt ∈ {e | e < S.graph.m} := hem
        rwa [← hIO_e] at h
      have hstep : (P.verts[t + 1]'(by omega) ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨
          P.verts[t + 1]'(by omega) ∈ rc.emb.vEmb '' rect.V_rect) ∧
          (P.edges[t]'he_lt ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨
            P.edges[t]'he_lt ∈ rc.emb.eEmb '' rect.E_rect) := by
        rcases he_or with heI | heO
        · obtain ⟨_, h1I, h2I⟩ := hI_sub.2 _ heI
          have huI : P.verts[t]'(by omega) ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
            rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ h1I; exact h2 ▸ h2I
          have hvI : P.verts[t + 1]'(by omega) ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
            rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ h2I; exact h1 ▸ h1I
          have hu_rect : P.verts[t]'(by omega) ∈ rc.emb.vEmb '' rect.V_rect := by
            rcases hu_or with huO | huR
            · have htr : P.verts[t]'(by omega) ∈ T.trackNodes rc.Γ_g := hIO_inter ▸ Set.mem_inter huI huO
              exact hΩ_in t (by omega) ((rc.hΩ_track _).mpr htr)
            · exact huR
          obtain ⟨u0, hu0_rect, hu0_eq⟩ := hu_rect
          obtain ⟨hv0_eq, hv0_lt⟩ := rc.hv_right _ hvI
          obtain ⟨hj0_eq, hj0_lt⟩ := rc.he_right _ heI
          have hu0_lt : u0 < rc.S_g.graph.n := (st.hV_sub (rect.hV_sub_st hu0_rect)).1
          have hJ_sub : Joins (rc.S_g.graph.edge ⟨rc.eInv (P.edges[t]'he_lt), hj0_lt⟩) u0 (rc.vInv (P.verts[t + 1]'(by omega))) := by
            have hends := rc.emb.he_ends _ hj0_lt
            have hfin : (⟨rc.emb.eEmb (rc.eInv (P.edges[t]'he_lt)), rc.emb.he_lt _ hj0_lt⟩ : Fin S.graph.m) =
                ⟨P.edges[t]'he_lt, hem⟩ := Fin.ext hj0_eq
            rw [hfin] at hends
            have h1lt := (rc.hS_g.1 _ (List.getElem_mem hj0_lt)).1
            have h2lt := (rc.hS_g.1 _ (List.getElem_mem hj0_lt)).2
            rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              exact ⟨rc.emb.hv_inj h1lt hu0_lt ((congrArg Prod.fst hends).symm.trans (h1.trans hu0_eq.symm)),
                     rc.emb.hv_inj h2lt hv0_lt ((congrArg Prod.snd hends).symm.trans (h2.trans hv0_eq.symm))⟩
            · right
              exact ⟨rc.emb.hv_inj h1lt hv0_lt ((congrArg Prod.fst hends).symm.trans (h1.trans hv0_eq.symm)),
                     rc.emb.hv_inj h2lt hu0_lt ((congrArg Prod.snd hends).symm.trans (h2.trans hu0_eq.symm))⟩
          have hu0_noZ : u0 ∉ Z_g := fun h => hnoZ t (by omega) (hu0_eq ▸ Finset.mem_image_of_mem rc.emb.vEmb h)
          have hv0_noZ : rc.vInv (P.verts[t + 1]'(by omega)) ∉ Z_g := fun h =>
            hnoZ (t + 1) ht (hv0_eq ▸ Finset.mem_image_of_mem rc.emb.vEmb h)
          have hu0_off : u0 ∉ ([rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL) := fun h =>
            hoff_sides t (by omega) u0 h hu0_eq.symm
          obtain ⟨hv0_rect, hj0_rect⟩ := rect.hisolated ⟨rc.eInv (P.edges[t]'he_lt), hj0_lt⟩ u0 _ hJ_sub hu0_noZ hv0_noZ hu0_rect hu0_off
          exact ⟨Or.inr ⟨_, hv0_rect, hv0_eq⟩, Or.inr ⟨_, hj0_rect, hj0_eq⟩⟩
        · obtain ⟨_, h1O, h2O⟩ := hO_sub.2 _ heO
          have hvO : P.verts[t + 1]'(by omega) ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
            rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ h2O; exact h1 ▸ h1O
          exact ⟨Or.inl hvO, Or.inl heO⟩
      refine ⟨hstep.1, fun j hj => ?_⟩
      by_cases hjt : j = t
      · subst hjt; exact hstep.2
      · exact hprev j (by omega)
  intro e he
  obtain ⟨q, _, hq2, hq_lt, rfl⟩ := (Path.mem_subpath_edges_iff (Nat.zero_le b) (by omega) e).mp he
  exact (hinv b le_rfl).2 q hq2

/-- Guard-prefix avoidance of `rc.emb.vEmb '' rect.V_rect` (Lemma 10.7): if a prefix
`P[0..b]` avoids `Z1`, avoids the two long rectangle sides, and has no `rc.Ω_g`-vertex in
`rc.emb.vEmb '' rect.V_rect` (and `P.verts[b] ∉ rc.emb.vEmb '' rect.V_rect`), then NO vertex of
`P.subpath 0 b` lies in `rc.emb.vEmb '' rect.V_rect`. -/
theorem rad_prefix_miss_rect {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    {P : Path}
    (hP : T.IsOrthogonal arcChoice hs (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C P)
    {b : ℕ} (hb : b < P.verts.length)
    (hb_miss : P.verts[b]'hb ∉ rc.emb.vEmb '' rect.V_rect)
    (hnoZ : ∀ t (ht : t ≤ b), P.verts[t]'(by omega) ∉ Z_g.image rc.emb.vEmb)
    (hoff_sides : ∀ t (ht : t ≤ b), ∀ u ∈ [rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL,
      P.verts[t]'(by omega) ≠ rc.emb.vEmb u)
    (hΩ_miss : ∀ t (ht : t ≤ b), P.verts[t]'(by omega) ∈ rc.Ω_g → P.verts[t]'(by omega) ∉ rc.emb.vEmb '' rect.V_rect) :
    ∀ t (ht : t ≤ b), P.verts[t]'(by omega) ∉ rc.emb.vEmb '' rect.V_rect := by
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨hI_sub, hO_sub, hIO_inter, _, _, hIO_e, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hEL := hP.1.1.2.2.1
  -- Backward induction from `b` down to `0` (`d = b - t`):
  have hback : ∀ d (hd : d ≤ b), P.verts[b - d]'(by omega) ∉ rc.emb.vEmb '' rect.V_rect := by
    intro d; induction d with
    | zero => intro _; simpa using hb_miss
    | succ d ih =>
      intro hd hmem
      have hnext_miss : P.verts[b - d]'(by omega) ∉ rc.emb.vEmb '' rect.V_rect := ih (by omega)
      let t := b - (d + 1)
      have ht_lt : t < b := by dsimp only [t]; omega
      have ht1 : t + 1 = b - d := by dsimp only [t]; omega
      have he_lt : t < P.edges.length := by omega
      obtain ⟨hem, _, hJ⟩ := hP.1.1.2.2.2.2 ⟨t, he_lt⟩
      rw [List.getD_eq_getElem _ _ (by omega : t < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : t + 1 < P.verts.length)] at hJ
      obtain ⟨u0, hu0_rect, hu0_eq⟩ := hmem
      have hu0_lt : u0 < rc.S_g.graph.n := (st.hV_sub (rect.hV_sub_st hu0_rect)).1
      have huI : P.verts[t]'(by omega) ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
        (rc.emb.hv_img _).mpr ⟨u0, hu0_lt, hu0_eq⟩
      have he_or : P.edges[t]'he_lt ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∨
          P.edges[t]'he_lt ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
        have h : P.edges[t]'he_lt ∈ {e | e < S.graph.m} := hem; rwa [← hIO_e] at h
      rcases he_or with heI | heO
      · obtain ⟨_, h1I, h2I⟩ := hI_sub.2 _ heI
        have hvI : P.verts[t + 1]'(by omega) ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
          rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ h2I; exact h1 ▸ h1I
        obtain ⟨hv0_eq, hv0_lt⟩ := rc.hv_right _ hvI
        obtain ⟨hj0_eq, hj0_lt⟩ := rc.he_right _ heI
        have hJ_sub : Joins (rc.S_g.graph.edge ⟨rc.eInv (P.edges[t]'he_lt), hj0_lt⟩) u0 (rc.vInv (P.verts[t + 1]'(by omega))) := by
          have hends := rc.emb.he_ends _ hj0_lt
          have hfin : (⟨rc.emb.eEmb (rc.eInv (P.edges[t]'he_lt)), rc.emb.he_lt _ hj0_lt⟩ : Fin S.graph.m) =
              ⟨P.edges[t]'he_lt, hem⟩ := Fin.ext hj0_eq
          rw [hfin] at hends
          have h1lt := (rc.hS_g.1 _ (List.getElem_mem hj0_lt)).1
          have h2lt := (rc.hS_g.1 _ (List.getElem_mem hj0_lt)).2
          rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            exact ⟨rc.emb.hv_inj h1lt hu0_lt ((congrArg Prod.fst hends).symm.trans (h1.trans hu0_eq.symm)),
                   rc.emb.hv_inj h2lt hv0_lt ((congrArg Prod.snd hends).symm.trans (h2.trans hv0_eq.symm))⟩
          · right
            exact ⟨rc.emb.hv_inj h1lt hv0_lt ((congrArg Prod.fst hends).symm.trans (h1.trans hv0_eq.symm)),
                   rc.emb.hv_inj h2lt hu0_lt ((congrArg Prod.snd hends).symm.trans (h2.trans hu0_eq.symm))⟩
        have hu0_noZ : u0 ∉ Z_g := fun h => hnoZ t (le_of_lt ht_lt) (hu0_eq ▸ Finset.mem_image_of_mem rc.emb.vEmb h)
        have hv0_noZ : rc.vInv (P.verts[t + 1]'(by omega)) ∉ Z_g := fun h =>
          hnoZ (t + 1) (by omega) (hv0_eq ▸ Finset.mem_image_of_mem rc.emb.vEmb h)
        have hu0_off : u0 ∉ ([rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL) := fun h =>
          hoff_sides t (le_of_lt ht_lt) u0 h hu0_eq.symm
        obtain ⟨hv0_rect, _⟩ := rect.hisolated ⟨rc.eInv (P.edges[t]'he_lt), hj0_lt⟩ u0 _ hJ_sub hu0_noZ hv0_noZ hu0_rect hu0_off
        have hv_mem : P.verts[b - d]'(by omega) ∈ rc.emb.vEmb '' rect.V_rect := by
          have : P.verts[t + 1]'(by omega) = P.verts[b - d]'(by omega) := by congr 1
          exact this ▸ ⟨_, hv0_rect, hv0_eq⟩
        exact hnext_miss hv_mem
      · obtain ⟨_, h1O, h2O⟩ := hO_sub.2 _ heO
        have huO : P.verts[t]'(by omega) ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
          rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ h1O; exact h2 ▸ h2O
        have htr : P.verts[t]'(by omega) ∈ T.trackNodes rc.Γ_g := hIO_inter ▸ Set.mem_inter huI huO
        exact hΩ_miss t (le_of_lt ht_lt) ((rc.hΩ_track _).mpr htr) ⟨u0, hu0_rect, hu0_eq⟩
  intro t ht
  have h1 := hback (b - t) (by omega)
  have heq : b - (b - t) = t := by omega
  simpa [heq] using h1

/-- Find the least index `t ≤ b` satisfying `Q (P.verts[t])`, given `Q (P.verts[b])`. -/
lemma first_contact_le {P : Path} {b : ℕ} (hb : b < P.verts.length)
    (Q : ℕ → Prop) (hbQ : Q (P.verts[b]'hb)) :
    ∃ (t : ℕ) (ht : t ≤ b), Q (P.verts[t]'(by omega)) ∧ ∀ j (hj : j < t), ¬ Q (P.verts[j]'(by omega)) := by
  classical
  have hex : ∃ t, ∃ ht : t < P.verts.length, Q (P.verts[t]'ht) := ⟨b, hb, hbQ⟩
  let t0 := Nat.find hex
  obtain ⟨ht0_lt, ht0_Q⟩ := Nat.find_spec hex
  exact ⟨t0, Nat.find_min' hex ⟨hb, hbQ⟩, ht0_Q, fun j hj hQ => Nat.find_min hex hj ⟨by omega, hQ⟩⟩

/-- Every node on `T.posTrace Γ` is a node on `Γ`. -/
theorem trackNodes_posTrace_subset {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) :
    T.trackNodes (T.posTrace Γ) ⊆ T.trackNodes Γ := by
  intro v ⟨c, hc, hlc⟩
  have hon : T.map.OnCycle Γ c := (T.posTrace_onCycle_iff Γ c).mp ⟨c, hc, T.map.sameEdge_refl c⟩
  obtain ⟨d, hd, hse⟩ := hon
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
  have hlab_sv : ∀ {a b : Fin T.map.F}, T.map.SameVertex a b → T.map.lab a = T.map.lab b := fun h => by
    have hgen : ∀ u w : Fin T.map.F, Relation.EqvGen T.map.vStep u w → T.map.lab u = T.map.lab w := by
      intro u w hr; induction hr with
      | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel u w huw => rcases huw with rfl | rfl; exact (T.valid.2.1 u).1.symm; exact (T.valid.2.1 u).2.symm
    exact hgen _ _ (Map.sameVertex_iff_eqvGen.mp h)
  rcases (T.map.sameEdge_iff T.valid.1).mp hse with h | h | h | h
  · exact ⟨Γ[idx]'hidx, List.getElem_mem hidx, h ▸ hlc⟩
  · exact ⟨Γ[(idx + 1) % Γ.length]'(Nat.mod_lt _ hΓ.1), List.getElem_mem _, (hlab_sv (hΓ.2.2.2 ⟨idx, hidx⟩)).symm.trans (h ▸ hlc)⟩
  · exact ⟨Γ[idx]'hidx, List.getElem_mem hidx, ((T.valid.2.1 _).2.symm.trans (h ▸ hlc))⟩
  · have hsv : T.map.SameVertex (T.map.t0 (T.map.t2 Γ[idx])) (Γ[(idx + 1) % Γ.length]'(Nat.mod_lt _ hΓ.1)) := by
      rw [T.valid.1.t0_t2]; exact (T.map.sameVertex_t2 _).symm.trans (hΓ.2.2.2 ⟨idx, hidx⟩)
    exact ⟨Γ[(idx + 1) % Γ.length]'(Nat.mod_lt _ hΓ.1), List.getElem_mem _, (hlab_sv hsv).symm.trans (h ▸ hlc)⟩

/-- If an orthogonal radial path `Q` is vertex-disjoint from `rX0, rXM, rYM, rY0` and its society
vertex `Q.first` lies in either gap of `[rX0.first, rXM.first, rYM.first, rY0.first]` around
`S.sites`, then every `rc.Ω_g`-vertex of `Q` lies strictly outside the two boundary slices
`X_g, Y_g` in `L_Ω`. -/
theorem radial_omega_outside_XY {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    {rX0 rXM rYM rY0 Q : Path}
    (hrX0 : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rX0)
    (hrXM : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rXM)
    (hrYM : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rYM)
    (hrY0 : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rY0)
    (hQ : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C Q)
    (hdisj5 : let L5 : List Path := [rX0, rXM, rYM, rY0, Q]
      ∀ a b : Fin 5, a ≠ b → Disjoint {v | v ∈ L5[a.1].verts} {v | v ∈ L5[b.1].verts})
    (hgap_cyc : CyclicSublist [rX0.first, rXM.first, Q.first, rYM.first, rY0.first] S.sites ∨
      CyclicSublist [rX0.first, rXM.first, rYM.first, rY0.first, Q.first] S.sites)
    {x0_v xM_v yM_v y0_v : ℕ}
    (hx0 : x0_v ∈ rX0.verts ∧ x0_v ∈ rc.Ω_g) (hxM : xM_v ∈ rXM.verts ∧ xM_v ∈ rc.Ω_g)
    (hyM : yM_v ∈ rYM.verts ∧ yM_v ∈ rc.Ω_g) (hy0 : y0_v ∈ rY0.verts ∧ y0_v ∈ rc.Ω_g)
    {v : ℕ} (hvQ : v ∈ Q.verts) (hvΩ : v ∈ rc.Ω_g) :
    let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
    (L_Ω.idxOf xM_v < L_Ω.idxOf v ∧ L_Ω.idxOf v < L_Ω.idxOf yM_v) ∨ L_Ω.idxOf y0_v < L_Ω.idxOf v := by
  intro L_Ω
  have hLΩ_nd : L_Ω.Nodup := List.nodup_rotate.mpr rc.hΩ_nd
  let Cori_g := T.orientedVerts hR (hN.grounded g) (hN.avoids_center g)
  have hCori_eq : (T.orientedCycle hR (hN.grounded g) (hN.avoids_center g)).verts = Cori_g :=
    T.orientedCycle_verts hR (hN.grounded g) (hN.avoids_center g)
  have hCori_nd : Cori_g.Nodup := hCori_eq ▸ (T.orientedCycle_isCycleIn hR (hN.grounded g) (hN.avoids_center g)).2.2.1
  have htr_sub : T.trackNodes rc.Γ_g ⊆ {w | w ∈ (C g).verts} := fun w hw =>
    T.trackNodes_fullTrace_subset hR (hN.grounded g) (hN.avoids_center g)
      (trackNodes_posTrace_subset T (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)) (rc.hΓ_eq ▸ hw))
  have h5_sub : ∀ (Rs : Fin 5 → Path) (vs : Fin 5 → ℕ),
      (∀ a, T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (Rs a)) →
      (∀ a b : Fin 5, a ≠ b → Disjoint {w | w ∈ (Rs a).verts} {w | w ∈ (Rs b).verts}) →
      CyclicSublist (List.ofFn fun a => (Rs a).first) S.sites →
      (∀ a, vs a ∈ (Rs a).verts ∧ vs a ∈ rc.Ω_g) →
      vs 0 = x0_v →
      (List.ofFn vs).Sublist L_Ω := by
    intro Rs vs hRo hRd hRc hvm hv0
    obtain ⟨⟨rot, lo, hi, _, _, hhi, hcont⟩, _⟩ :=
      T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN (by omega : 0 < 5) Rs hRo hRd hRc g
    have hpos : ∀ a : Fin 5, ∃ q, lo a ≤ q ∧ q ≤ hi a ∧
        ∃ hq : q < (Cori_g.rotate rot).length, (Cori_g.rotate rot)[q]'hq = vs a := fun a => by
      have h := (hcont a (vs a)).mp ⟨(hvm a).1, htr_sub ((rc.hΩ_track _).mp (hvm a).2)⟩
      rwa [hCori_eq] at h
    choose qv hlo hhi_q hlt heq using hpos
    have hsub_cori : (List.ofFn vs).Sublist (Cori_g.rotate rot) := by
      have hq01 : qv 0 < qv 1 := lt_of_le_of_lt (hhi_q 0) (lt_of_lt_of_le (hhi 0 1 (by decide)) (hlo 1))
      have hq12 : qv 1 < qv 2 := lt_of_le_of_lt (hhi_q 1) (lt_of_lt_of_le (hhi 1 2 (by decide)) (hlo 2))
      have hq23 : qv 2 < qv 3 := lt_of_le_of_lt (hhi_q 2) (lt_of_lt_of_le (hhi 2 3 (by decide)) (hlo 3))
      have hq34 : qv 3 < qv 4 := lt_of_le_of_lt (hhi_q 3) (lt_of_lt_of_le (hhi 3 4 (by decide)) (hlo 4))
      have hstep : ∀ {L : List ℕ} {a b c d e : ℕ} {i0 i1 i2 i3 i4 : ℕ}
          (h0 : i0 < L.length) (h1 : i1 < L.length) (h2 : i2 < L.length) (h3 : i3 < L.length) (h4 : i4 < L.length),
          i0 < i1 → i1 < i2 → i2 < i3 → i3 < i4 →
          L[i0]'h0 = a → L[i1]'h1 = b → L[i2]'h2 = c → L[i3]'h3 = d → L[i4]'h4 = e →
          [a, b, c, d, e].Sublist L := by
        intro L a b c d e i0 i1 i2 i3 i4 h0 h1 h2 h3 h4 l01 l12 l23 l34 e0 e1 e2 e3 e4
        have h1d : ∀ {M : List ℕ} {x : ℕ} {k : ℕ} (hk : k < M.length), M[k]'hk = x →
            ∀ {tl : List ℕ}, tl.Sublist (M.drop (k + 1)) → (x :: tl).Sublist M := fun {M} {x} {k} hk hMx {tl} htl => by
          have hsp : M = M.take k ++ x :: M.drop (k + 1) := by
            rw [← hMx, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
          rw [hsp]; exact (List.Sublist.cons_cons x htl).trans (List.sublist_append_right _ _)
        refine h1d h0 e0 (h1d (k := i1 - (i0 + 1)) (by simp; omega) (by simp; convert e1 using 2; omega) ?_)
        rw [List.drop_drop]
        refine h1d (k := i2 - (i1 + 1)) (by simp; omega) (by simp; convert e2 using 2; omega) ?_
        rw [List.drop_drop]
        refine h1d (k := i3 - (i2 + 1)) (by simp; omega) (by simp; convert e3 using 2; omega) ?_
        rw [List.drop_drop]
        exact h1d (k := i4 - (i3 + 1)) (by simp; omega) (by simp; convert e4 using 2; omega) (List.nil_sublist _)
      simpa [List.ofFn_succ] using hstep (hlt 0) (hlt 1) (hlt 2) (hlt 3) (hlt 4) hq01 hq12 hq23 hq34
        (heq 0) (heq 1) (heq 2) (heq 3) (heq 4)
    have hcyc := cyclicSublist_of_subset hCori_nd ⟨rot, hsub_cori⟩ rc.hΩ_cyc
      (fun w hw => let ⟨a, ha⟩ := List.mem_ofFn.mp hw; ha ▸ (hvm a).2)
    have hcons : List.ofFn vs = x0_v :: [vs 1, vs 2, vs 3, vs 4] := by
      simp [List.ofFn_succ, hv0]
    rw [hcons] at hcyc ⊢
    exact (cyclicSublist_rotate_head rc.hΩ_nd hcyc).1
  rcases hgap_cyc with hg1 | hg2
  · left
    let Rs : Fin 5 → Path := fun a => match a with | ⟨0, _⟩ => rX0 | ⟨1, _⟩ => rXM | ⟨2, _⟩ => Q | ⟨3, _⟩ => rYM | ⟨4, _⟩ => rY0
    let vs : Fin 5 → ℕ := fun a => match a with | ⟨0, _⟩ => x0_v | ⟨1, _⟩ => xM_v | ⟨2, _⟩ => v | ⟨3, _⟩ => yM_v | ⟨4, _⟩ => y0_v
    let perm : Fin 5 → Fin 5 := fun a => match a with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨3, by decide⟩
    have hsub := h5_sub Rs vs
      (by rintro ⟨a, ha⟩; match a with | 0 => exact hrX0 | 1 => exact hrXM | 2 => exact hQ | 3 => exact hrYM | 4 => exact hrY0)
      (by intro a b hab
          have hpeq : ∀ c : Fin 5, Rs c = ([rX0, rXM, rYM, rY0, Q] : List Path)[(perm c).1] := by
            rintro ⟨c, hc⟩; match c with | 0 | 1 | 2 | 3 | 4 => rfl
          have hpinj : perm a ≠ perm b := fun h => hab (by
            rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
            match a, b with
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
            | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 4, 0 | 4, 1 | 4, 2 | 4, 3 => simp [perm] at h)
          rw [hpeq a, hpeq b]; exact hdisj5 (perm a) (perm b) hpinj)
      (by simpa [Rs, List.ofFn_succ] using hg1)
      (by rintro ⟨a, ha⟩; match a with | 0 => exact hx0 | 1 => exact hxM | 2 => exact ⟨hvQ, hvΩ⟩ | 3 => exact hyM | 4 => exact hy0) rfl
    have h12 := Wall.sublist_idxOf_lt hsub hLΩ_nd (i := 1) (j := 2) (by simp) (by simp) (by omega)
    have h23 := Wall.sublist_idxOf_lt hsub hLΩ_nd (i := 2) (j := 3) (by simp) (by simp) (by omega)
    simpa [vs] using And.intro h12 h23
  · right
    let Rs : Fin 5 → Path := fun a => match a with | ⟨0, _⟩ => rX0 | ⟨1, _⟩ => rXM | ⟨2, _⟩ => rYM | ⟨3, _⟩ => rY0 | ⟨4, _⟩ => Q
    let vs : Fin 5 → ℕ := fun a => match a with | ⟨0, _⟩ => x0_v | ⟨1, _⟩ => xM_v | ⟨2, _⟩ => yM_v | ⟨3, _⟩ => y0_v | ⟨4, _⟩ => v
    have hsub := h5_sub Rs vs
      (by rintro ⟨a, ha⟩; match a with | 0 => exact hrX0 | 1 => exact hrXM | 2 => exact hrYM | 3 => exact hrY0 | 4 => exact hQ)
      (by intro a b hab
          have hpeq : ∀ c : Fin 5, Rs c = ([rX0, rXM, rYM, rY0, Q] : List Path)[c.1] := by
            rintro ⟨c, hc⟩; match c with | 0 | 1 | 2 | 3 | 4 => rfl
          rw [hpeq a, hpeq b]; exact hdisj5 a b hab)
      (by simpa [Rs, List.ofFn_succ] using hg2)
      (by rintro ⟨a, ha⟩; match a with | 0 => exact hx0 | 1 => exact hxM | 2 => exact hyM | 3 => exact hy0 | 4 => exact ⟨hvQ, hvΩ⟩) rfl
    have h34 := Wall.sublist_idxOf_lt hsub hLΩ_nd (i := 3) (j := 4) (by simp) (by simp) (by omega)
    simpa [vs] using h34

/-- Push a minor model across a `SocietyEmbed`. -/
theorem societyEmbed_hasMinor {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) {H : Graph} (hM : H.HasMinor S_c.graph) : H.HasMinor G := by
  obtain ⟨M, hbl, hel, hlt, hconn, hdisj, hedge⟩ := hM
  refine ⟨⟨M.branch.map (List.map emb.vEmb), M.edge.map emb.eEmb⟩, by simp [hbl], by simp [hel], ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    have hx' : x < M.branch.length := hbl ▸ hx
    have hv' : v ∈ (M.branch[x]'hx').map emb.vEmb := by
      have h0 : v ∈ (M.branch.map (List.map emb.vEmb)).getD x [] := hv
      rw [List.getD_eq_getElem _ _ (by simp [hx']), List.getElem_map] at h0; exact h0
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
    exact emb.hv_lt u (hlt x hx u (by change u ∈ M.branch.getD x []; rw [List.getD_eq_getElem _ _ hx']; exact hu))
  · intro x hx
    have hx' : x < M.branch.length := hbl ▸ hx
    have hcx := hconn x hx
    have hmap_set : ∀ w, w ∈ ({v | v ∈ (M.branch.map (List.map emb.vEmb)).getD x []} : Set ℕ) ↔
        ∃ u ∈ M.branchSet x, emb.vEmb u = w := fun w => by
      change w ∈ (M.branch.map (List.map emb.vEmb)).getD x [] ↔ _
      rw [List.getD_eq_getElem _ _ (by simp [hx']), List.getElem_map, List.mem_map]
      simp only [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hx']
    have hpre : (G.adj.induce {v | v ∈ (M.branch.map (List.map emb.vEmb)).getD x []}).Preconnected := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨ua, hua, rfl⟩ := (hmap_set a).mp ha
      obtain ⟨ub, hub, rfl⟩ := (hmap_set b).mp hb
      have hreach : (S_c.graph.adj.induce (M.branchSet x)).Reachable ⟨ua, hua⟩ ⟨ub, hub⟩ := hcx.preconnected ⟨ua, hua⟩ ⟨ub, hub⟩
      obtain ⟨w⟩ := hreach
      have hwalk : ∀ {p q : M.branchSet x}, (S_c.graph.adj.induce (M.branchSet x)).Walk p q →
          (G.adj.induce {v | v ∈ (M.branch.map (List.map emb.vEmb)).getD x []}).Reachable
            ⟨emb.vEmb p.1, (hmap_set _).mpr ⟨p.1, p.2, rfl⟩⟩ ⟨emb.vEmb q.1, (hmap_set _).mpr ⟨q.1, q.2, rfl⟩⟩ := by
        intro p q wk; induction wk with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u v w' huv _ ih =>
          refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
          obtain ⟨hne, e, he, hJ⟩ := huv
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
          have hends := emb.he_ends k hk
          refine ⟨fun h => hne (emb.hv_inj (hlt x hx u.1 u.2) (hlt x hx v.1 v.2) h),
            G.edge ⟨emb.eEmb k, emb.he_lt k hk⟩, List.getElem_mem _, ?_⟩
          have he_eq : S_c.graph.edge ⟨k, hk⟩ = e := hget
          rw [he_eq] at hends
          rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(congrArg Prod.fst hends).trans (congrArg emb.vEmb h1), (congrArg Prod.snd hends).trans (congrArg emb.vEmb h2)⟩
          · exact Or.inr ⟨(congrArg Prod.fst hends).trans (congrArg emb.vEmb h1), (congrArg Prod.snd hends).trans (congrArg emb.vEmb h2)⟩
      exact hwalk w
    obtain ⟨⟨u, hu⟩⟩ := hcx.nonempty
    exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨emb.vEmb u, (hmap_set _).mpr ⟨u, hu, rfl⟩⟩⟩
  · intro x hx y hy hxy
    have hx' : x < M.branch.length := hbl ▸ hx
    have hy' : y < M.branch.length := hbl ▸ hy
    rw [Set.disjoint_left]; intro v hvx hvy
    have hvx' : v ∈ (M.branch[x]'hx').map emb.vEmb := by
      have h0 : v ∈ (M.branch.map (List.map emb.vEmb)).getD x [] := hvx
      rw [List.getD_eq_getElem _ _ (by simp [hx']), List.getElem_map] at h0; exact h0
    have hvy' : v ∈ (M.branch[y]'hy').map emb.vEmb := by
      have h0 : v ∈ (M.branch.map (List.map emb.vEmb)).getD y [] := hvy
      rw [List.getD_eq_getElem _ _ (by simp [hy']), List.getElem_map] at h0; exact h0
    obtain ⟨ux, hux, rfl⟩ := List.mem_map.mp hvx'
    obtain ⟨uy, huy, heq⟩ := List.mem_map.mp hvy'
    have hux' : ux ∈ M.branchSet x := by change ux ∈ M.branch.getD x []; rw [List.getD_eq_getElem _ _ hx']; exact hux
    have huy' : uy ∈ M.branchSet y := by change uy ∈ M.branch.getD y []; rw [List.getD_eq_getElem _ _ hy']; exact huy
    have huxy := emb.hv_inj (hlt y hy uy huy') (hlt x hx ux hux') heq
    exact Set.disjoint_left.mp (hdisj x hx y hy hxy) hux' (huxy ▸ huy')
  · intro j
    obtain ⟨hj, a, ha, b, hb, hJ⟩ := hedge j
    have hgj : (M.edge.map emb.eEmb).getD j.1 0 = emb.eEmb (M.edge.getD j.1 0) := by
      rw [List.getD_eq_getElem _ _ (by simp [hel]), List.getD_eq_getElem _ _ (by omega : j.1 < M.edge.length), List.getElem_map]
    refine ⟨by rw [hgj]; exact emb.he_lt _ hj, emb.vEmb a, ?_, emb.vEmb b, ?_, ?_⟩
    · simp only [MinorModel.branchSet, Set.mem_ofPred_eq] at ha ⊢
      have h1 : (H.edge j).1 < M.branch.length := by
        by_contra hge
        have hnil : M.branch.getD (H.edge j).1 [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hnil] at ha; exact List.not_mem_nil ha
      rw [List.getD_eq_getElem _ _ (by simp [h1]), List.getElem_map]
      rw [List.getD_eq_getElem _ _ h1] at ha; exact List.mem_map_of_mem ha
    · simp only [MinorModel.branchSet, Set.mem_ofPred_eq] at hb ⊢
      have h2 : (H.edge j).2 < M.branch.length := by
        by_contra hge
        have hnil : M.branch.getD (H.edge j).2 [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hnil] at hb; exact List.not_mem_nil hb
      rw [List.getD_eq_getElem _ _ (by simp [h2]), List.getElem_map]
      rw [List.getD_eq_getElem _ _ h2] at hb; exact List.mem_map_of_mem hb
    · have hends := emb.he_ends (M.edge.getD j.1 0) hj
      have hfin : (⟨(M.edge.map emb.eEmb).getD j.1 0, by rw [hgj]; exact emb.he_lt _ hj⟩ : Fin G.m) =
          ⟨emb.eEmb (M.edge.getD j.1 0), emb.he_lt _ hj⟩ := Fin.ext hgj
      rw [hfin]
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(congrArg Prod.fst hends).trans (congrArg emb.vEmb h1), (congrArg Prod.snd hends).trans (congrArg emb.vEmb h2)⟩
      · exact Or.inr ⟨(congrArg Prod.fst hends).trans (congrArg emb.vEmb h1), (congrArg Prod.snd hends).trans (congrArg emb.vEmb h2)⟩

end BandStepHelpers

public section StripExtract

/-- Output of Stage 1 of the planar band step (`AA^R`, Lemma 10.7): restricts at `C_g`, builds the
restricted orthogonal planar transaction `P_tx` and restricted guards `guards_sub`, and runs
unconditional `wall_lemma_10_6_single_strip`. -/
structure PlanarStripExtract {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (R_crop : Fin kR → Path) (guards : List Path) where
  rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  bR : Fin kR → ℕ
  hbR : ∀ r, bR r < (R_crop r).verts.length
  hbR_Ω : ∀ r, (R_crop r).verts[bR r]'(hbR r) ∈ rc.Ω_g
  hbR_Cg : ∀ r, (R_crop r).verts[bR r]'(hbR r) ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  bX0 : Fin mP → ℕ
  bY0 : Fin mP → ℕ
  hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length
  hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length
  hbX0_Ω : ∀ i, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ rc.Ω_g
  hbY0_Ω : ∀ i, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ rc.Ω_g
  hbX0_Cg : ∀ i, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  hbY0_Cg : ∀ i, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  hcrop_P : ∀ i : Fin mP,
    bX0 i + bY0 i + 1 < (P_paths i).verts.length ∧
    (∀ m (hm : m ≤ bX0 i), ∃ hqm : m < (P_paths i).verts.length, (P_paths i).verts[m]'hqm = (radX₀ i).verts[m]'(by have := hbX0 i; omega)) ∧
    (∀ m (hm : m ≤ bY0 i), ∃ hqm : m < (P_paths i).verts.length,
      (P_paths i).verts[(P_paths i).verts.length - 1 - m]'(by omega) = (radY₀ i).verts[m]'(by have := hbY0 i; omega)) ∧
    (let Q_mid := (P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i)
     let Q_sub := pullPath rc.vInv rc.eInv Q_mid
     Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
     (∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites) ∧
     rc.emb.vEmb Q_sub.first = (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∧
     rc.emb.vEmb Q_sub.last = (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∧
     rc.emb.pushPath Q_sub = Q_mid)
  rot_g : ℕ
  lo_g : Fin (mP + g1 + mP + g2) → ℕ
  hi_g : Fin (mP + g1 + mP + g2) → ℕ
  hhi_g : ∀ t₁ t₂ : Fin (mP + g1 + mP + g2), t₁ < t₂ → hi_g t₁ < lo_g t₂
  hcont_g :
    let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
    let Cori_g := T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
      (hN.avoids_center ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    ∀ (t : Fin (mP + g1 + mP + g2)) (v : ℕ),
      (v ∈ (all[t.1]'(by simp [all]; omega)).verts ∧ v ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts) ↔
      ∃ q, lo_g t ≤ q ∧ q ≤ hi_g t ∧ ∃ hq : q < (Cori_g.rotate rot_g).length, (Cori_g.rotate rot_g)[q]'hq = v
  x0_v : ℕ
  hmP_pos : 0 < mP
  hx0_v : x0_v = (radX₀ ⟨0, hmP_pos⟩).verts[bX0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨0, hmP_pos⟩))
  X_g : List ℕ
  Y_g : List ℕ
  hXg_eq : X_g = (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).take
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radX₀ ⟨mP - 1, by omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))) + 1)
  hYg_eq : Y_g = ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).drop
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨mP - 1, by omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))))).take
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))) -
     (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨mP - 1, by omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) + 1)
  hidx_xy :
    let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
    L_Ω.idxOf ((radX₀ ⟨mP - 1, by omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))) <
      L_Ω.idxOf ((radY₀ ⟨mP - 1, by omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) ∧
    L_Ω.idxOf ((radY₀ ⟨mP - 1, by omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) <
      L_Ω.idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))) ∧
    L_Ω.idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))) < L_Ω.length
  hY_seg : Wall.IsSegmentList rc.S_g.sites (Y_g.map rc.vInv)
  hXY_sub_LΩ : (X_g ++ Y_g).Sublist (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v))
  Z_g : Finset ℕ
  sel : Fin (8 * n) → Fin mP
  hsel_mono : StrictMono sel
  st : DrawnIsolatedStrip rc.S_g Z_g (8 * n) (bandStep_8n_ge2 hn)
  hZg_card : Z_g.card ≤ Wall.lemma106A p
  hZg_props : ∀ z ∈ Z_g, z < rc.S_g.graph.n ∧ z ∉ rc.S_g.sites ∧
    z ∉ (rc.C_sub ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩).verts ∧
    z ∉ (rc.T_g.outerSubgraph rc.arcChoice_g
      (rc.T_g.fullTrace rc.hR_g
        (rc.hN_g.grounded ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩)
        (rc.hN_g.avoids_center ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩))).verts
  hst_paths : ∀ k : Fin (8 * n), (st.rails k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m}
  hst_orig : ∀ k : Fin (8 * n),
    let Q_sub := pullPath rc.vInv rc.eInv ((P_paths (sel k)).subpath (bX0 (sel k)) ((P_paths (sel k)).verts.length - 1 - bY0 (sel k)))
    (st.rails k).verts = Q_sub.verts ∧ (st.rails k).first = Q_sub.first ∧ (st.rails k).last = Q_sub.last
  hst_disj : ∀ a b : Fin (8 * n), a ≠ b → Disjoint {u | u ∈ (st.rails a).verts} {u | u ∈ (st.rails b).verts}
  hst_proper : ∀ k : Fin (8 * n), ∀ v ∈ (st.rails k).inner, v ∉ rc.S_g.sites
  hX'_sub_X : st.X'.Sublist (X_g.map rc.vInv)
  hY'_sub_Y : st.Y'.Sublist (Y_g.map rc.vInv)
  gA : Fin guards.length → Fin kR
  gB : Fin guards.length → Fin kR
  gSub : Fin guards.length → Path
  hgLen : ∀ j : Fin guards.length, bR (gA j) + bR (gB j) + 1 < (guards[j]).verts.length
  hgPref : ∀ j : Fin guards.length, ∀ m (hm : m ≤ bR (gA j)), ∃ hqm : m < (guards[j]).verts.length,
    (guards[j]).verts[m]'hqm = (R_crop (gA j)).verts[m]'(by have := hbR (gA j); omega)
  hgSuff : ∀ j : Fin guards.length, ∀ m (hm : m ≤ bR (gB j)), ∃ hqm : m < (guards[j]).verts.length,
    (guards[j]).verts[(guards[j]).verts.length - 1 - m]'(by omega) = (R_crop (gB j)).verts[m]'(by have := hbR (gB j); omega)
  hgSub_p : ∀ j : Fin guards.length, (gSub j).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m}
  hgSub_push : ∀ j : Fin guards.length, rc.emb.pushPath (gSub j) = (guards[j]).subpath (bR (gA j)) ((guards[j]).verts.length - 1 - bR (gB j))
  hgA_out : ∀ j : Fin guards.length, ∀ v ∈ (R_crop (gA j)).verts, v ∈ rc.Ω_g → v ∉ X_g ∧ v ∉ Y_g
  hgB_out : ∀ j : Fin guards.length, ∀ v ∈ (R_crop (gB j)).verts, v ∈ rc.Ω_g → v ∉ X_g ∧ v ∉ Y_g
  hguards_miss_st : ∀ j : Fin guards.length, ∀ u ∈ (gSub j).verts, u ∉ st.V_st

end StripExtract

private theorem planar_build_XY_segs {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s mP g1 g2 : ℕ} (hs : 0 < s) (hmP_pos : 0 < mP) (hmP_ge2 : 2 ≤ mP)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX₀ radY₀ : Fin mP → Path) (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    (bX0 bY0 : Fin mP → ℕ)
    (hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length)
    (hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length)
    (hbX0_Ω : ∀ i, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ rc.Ω_g)
    (hbY0_Ω : ∀ i, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ rc.Ω_g) :
    let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
    let Cori_g := T.orientedVerts hR (hN.grounded g) (hN.avoids_center g)
    let x0_v := (radX₀ ⟨0, hmP_pos⟩).verts[bX0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨0, hmP_pos⟩))
    let xM_v := (radX₀ ⟨mP - 1, by omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))
    let yM_v := (radY₀ ⟨mP - 1, by omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))
    let y0_v := (radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))
    let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
    let X_g := L_Ω.take (L_Ω.idxOf xM_v + 1)
    let Y_g := (L_Ω.drop (L_Ω.idxOf yM_v)).take (L_Ω.idxOf y0_v - L_Ω.idxOf yM_v + 1)
    let xs0_Ω := List.ofFn fun i : Fin mP => (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i))
    let ys0_Ω := List.ofFn fun i : Fin mP => (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i))
    (∃ (rot_g : ℕ) (lo_g hi_g : Fin (mP + g1 + mP + g2) → ℕ),
      (∀ t₁ t₂ : Fin (mP + g1 + mP + g2), t₁ < t₂ → hi_g t₁ < lo_g t₂) ∧
      ∀ (t : Fin (mP + g1 + mP + g2)) (v : ℕ),
        (v ∈ (all[t.1]'(by simp [all]; omega)).verts ∧ v ∈ (C g).verts) ↔
        ∃ q, lo_g t ≤ q ∧ q ≤ hi_g t ∧ ∃ hq : q < (Cori_g.rotate rot_g).length, (Cori_g.rotate rot_g)[q]'hq = v) ∧
    (L_Ω.idxOf xM_v < L_Ω.idxOf yM_v ∧ L_Ω.idxOf yM_v < L_Ω.idxOf y0_v ∧ L_Ω.idxOf y0_v < L_Ω.length) ∧
    Wall.IsSegmentList rc.S_g.sites (X_g.map rc.vInv) ∧
    Wall.IsSegmentList rc.S_g.sites (Y_g.map rc.vInv) ∧
    Disjoint {v | v ∈ X_g.map rc.vInv} {v | v ∈ Y_g.map rc.vInv} ∧
    (X_g ++ Y_g).Sublist L_Ω ∧
    CyclicSublist (X_g.map rc.vInv ++ Y_g.map rc.vInv) rc.S_g.sites ∧
    xs0_Ω.Sublist X_g ∧
    ys0_Ω.reverse.Sublist Y_g := by
  intro allList Cori_g x0_v xM_v yM_v y0_v L_Ω X_g Y_g xs0_Ω ys0_Ω
  let K_all : ℕ := mP + g1 + mP + g2
  have hall_len : allList.length = K_all := by simp [allList, K_all]; omega
  have hK_pos : 0 < K_all := by omega
  let R_all : Fin K_all → Path := fun t => allList[t.1]'(hall_len.symm ▸ t.2)
  let iX0 : Fin mP → Fin K_all := fun i => ⟨i.1, by omega⟩
  let iG1 : Fin g1 → Fin K_all := fun j => ⟨mP + j.1, by omega⟩
  let iY0 : Fin mP → Fin K_all := fun i => ⟨mP + g1 + (mP - 1 - i.1), by omega⟩
  let iG2 : Fin g2 → Fin K_all := fun j => ⟨mP + g1 + mP + j.1, by omega⟩
  have hRa_X : ∀ i : Fin mP, R_all (iX0 i) = radX₀ i := fun i => by
    simp only [R_all, allList, iX0]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp)]; simp
  have hRa_G1 : ∀ j : Fin g1, R_all (iG1 j) = radG1 j := fun j => by
    simp only [R_all, allList, iG1]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp),
        List.getElem_append_right (by simp)]
    simp
  have hRa_Y : ∀ i : Fin mP, R_all (iY0 i) = radY₀ i := fun i => by
    simp only [R_all, allList, iY0]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_reverse]
    simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
    congr 1; exact Fin.ext (by dsimp; have := i.2; omega)
  have hRa_G2 : ∀ j : Fin g2, R_all (iG2 j) = radG2 j := fun j => by
    simp only [R_all, allList, iG2]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_reverse, List.length_ofFn, List.getElem_ofFn]
    congr 1; exact Fin.ext (by dsimp; have := j.2; omega)
  have hRa_orth : ∀ t : Fin K_all, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_all t) := by
    intro t
    by_cases h1 : t.1 < mP
    · have heq : t = iX0 ⟨t.1, h1⟩ := Fin.ext rfl
      rw [heq, hRa_X]; exact hRadX₀_orth _
    · by_cases h2 : t.1 < mP + g1
      · have heq : t = iG1 ⟨t.1 - mP, by omega⟩ := Fin.ext (by dsimp [iG1]; omega)
        rw [heq, hRa_G1]; exact hG1_orth _
      · by_cases h3 : t.1 < mP + g1 + mP
        · have heq : t = iY0 ⟨mP - 1 - (t.1 - (mP + g1)), by omega⟩ := Fin.ext (by dsimp [iY0]; omega)
          rw [heq, hRa_Y]; exact hRadY₀_orth _
        · have heq : t = iG2 ⟨t.1 - (mP + g1 + mP), by omega⟩ := Fin.ext (by dsimp [iG2]; omega)
          rw [heq, hRa_G2]; exact hG2_orth _
  have hRa_disj : ∀ a b : Fin K_all, a ≠ b → Disjoint {v | v ∈ (R_all a).verts} {v | v ∈ (R_all b).verts} := fun a b hab =>
    hAll_disj ⟨a.1, hall_len.symm ▸ a.2⟩ ⟨b.1, hall_len.symm ▸ b.2⟩ (fun h => hab (Fin.ext (congrArg (fun x : Fin allList.length => x.1) h)))
  have hRa_cyc : CyclicSublist (List.ofFn fun t => (R_all t).first) S.sites := by
    have heq : (List.ofFn fun t => (R_all t).first) = allList.map Path.first := by
      apply List.ext_getElem (by simp [hall_len]); intro k hk1 hk2; simp [R_all]
    rw [heq]; exact hAll_cyc
  obtain ⟨⟨rot_g, lo_g, hi_g, _, _, hhi_g, hcont_g⟩, _⟩ :=
    T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN hK_pos R_all hRa_orth hRa_disj hRa_cyc g
  have hCori_eq : (T.orientedCycle hR (hN.grounded g) (hN.avoids_center g)).verts = Cori_g :=
    T.orientedCycle_verts hR (hN.grounded g) (hN.avoids_center g)
  have hCori_g_nd : Cori_g.Nodup := hCori_eq ▸ (T.orientedCycle_isCycleIn hR (hN.grounded g) (hN.avoids_center g)).2.2.1
  have hLΩ_nd : L_Ω.Nodup := List.nodup_rotate.mpr rc.hΩ_nd
  have hLΩ_mem : ∀ v, v ∈ L_Ω ↔ v ∈ rc.Ω_g := fun _ => List.mem_rotate
  have hsub_LΩ : ∀ (ts : List (Fin K_all)) (vs : List ℕ) (hlen : ts.length = vs.length),
      (∀ r₁ r₂ (hr₁ : r₁ < ts.length) (hr₂ : r₂ < ts.length), r₁ < r₂ → ts[r₁]'hr₁ < ts[r₂]'hr₂) →
      (∀ r (hr : r < ts.length), vs[r]'(hlen ▸ hr) ∈ (R_all (ts[r]'hr)).verts ∧ vs[r]'(hlen ▸ hr) ∈ rc.Ω_g) →
      (∃ hne : 0 < vs.length, vs[0]'hne = x0_v) →
      vs.Sublist L_Ω := by
    intro ts vs hlen hts_mono hvs_mem ⟨hne, hvs0⟩
    have htr_sub : T.trackNodes rc.Γ_g ⊆ {v | v ∈ (C g).verts} := fun v hv =>
      T.trackNodes_fullTrace_subset hR (hN.grounded g) (hN.avoids_center g)
        (trackNodes_posTrace_subset T (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)) (rc.hΓ_eq ▸ hv))
    have hpos_vs : ∀ r (hr : r < vs.length), ∃ q, lo_g (ts[r]'(hlen.symm ▸ hr)) ≤ q ∧ q ≤ hi_g (ts[r]'(hlen.symm ▸ hr)) ∧
        ∃ hq : q < (Cori_g.rotate rot_g).length, (Cori_g.rotate rot_g)[q]'hq = vs[r]'hr := fun r hr => by
      have h := (hcont_g (ts[r]'(hlen.symm ▸ hr)) (vs[r]'hr)).mp
        ⟨(hvs_mem r (hlen.symm ▸ hr)).1, htr_sub ((rc.hΩ_track _).mp (hvs_mem r (hlen.symm ▸ hr)).2)⟩
      rwa [hCori_eq] at h
    choose qv hqv_lo hqv_hi hqv_lt hqv_eq using hpos_vs
    have hvs_sub_cori : vs.Sublist (Cori_g.rotate rot_g) := by
      have haux : ∀ (W L : List ℕ) (idx : Fin W.length → ℕ),
          (∀ r : Fin W.length, ∃ h : idx r < L.length, L[idx r]'h = W[r]) →
          (∀ r₁ r₂ : Fin W.length, r₁ < r₂ → idx r₁ < idx r₂) →
          W.Sublist L := by
        intro W; induction W with
        | nil => intro _ _ _ _; exact List.nil_sublist _
        | cons a tl ih =>
          intro L idx hget hinc
          obtain ⟨h0, hL0⟩ := hget ⟨0, Nat.zero_lt_succ _⟩
          simp only [Fin.getElem_fin, List.getElem_cons_zero] at hL0
          have hsplit : L = L.take (idx ⟨0, Nat.zero_lt_succ _⟩) ++ a :: L.drop (idx ⟨0, Nat.zero_lt_succ _⟩ + 1) := by
            rw [← hL0, ← List.drop_eq_getElem_cons h0, List.take_append_drop]
          rw [hsplit]
          refine (List.Sublist.cons_cons a ?_).trans (List.sublist_append_right _ _)
          refine ih (L.drop (idx ⟨0, Nat.zero_lt_succ _⟩ + 1))
            (fun r => idx ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ - (idx ⟨0, Nat.zero_lt_succ _⟩ + 1)) ?_ ?_
          · intro r
            obtain ⟨hr, hLr⟩ := hget ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
            simp only [Fin.getElem_fin, List.getElem_cons_succ] at hLr
            have hlt0 := hinc ⟨0, Nat.zero_lt_succ _⟩ ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _))
            refine ⟨by rw [List.length_drop]; omega, ?_⟩
            rw [List.getElem_drop]
            have hadd : idx ⟨0, Nat.zero_lt_succ _⟩ + 1 + (idx ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ - (idx ⟨0, Nat.zero_lt_succ _⟩ + 1)) =
                idx ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ := by omega
            have hEq : L[idx ⟨0, Nat.zero_lt_succ _⟩ + 1 + (idx ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ - (idx ⟨0, Nat.zero_lt_succ _⟩ + 1))]'(by omega) =
                L[idx ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩]'hr := by congr 1
            exact hEq.trans hLr
          · intro r₁ r₂ hr12
            have h1 := hinc ⟨0, Nat.zero_lt_succ _⟩ ⟨r₁.1 + 1, Nat.succ_lt_succ r₁.2⟩ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _))
            have h2 := hinc ⟨r₁.1 + 1, Nat.succ_lt_succ r₁.2⟩ ⟨r₂.1 + 1, Nat.succ_lt_succ r₂.2⟩ (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hr12))
            omega
      exact haux vs (Cori_g.rotate rot_g) (fun r => qv r.1 r.2) (fun r => ⟨hqv_lt r.1 r.2, hqv_eq r.1 r.2⟩)
        (fun r₁ r₂ hr12 => lt_of_le_of_lt (hqv_hi r₁.1 r₁.2) (lt_of_lt_of_le (hhi_g _ _ (hts_mono r₁.1 r₂.1 (hlen.symm ▸ r₁.2) (hlen.symm ▸ r₂.2) hr12)) (hqv_lo r₂.1 r₂.2)))
    have hcyc_Ω : CyclicSublist vs rc.Ω_g :=
      cyclicSublist_of_subset hCori_g_nd ⟨rot_g, hvs_sub_cori⟩ rc.hΩ_cyc
        (fun v hv => let ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hv; hget ▸ (hvs_mem r (hlen.symm ▸ hr)).2)
    cases hvs_eq : vs with
    | nil => simp [hvs_eq] at hne
    | cons a tl =>
      have ha_eq : a = x0_v := by simpa [hvs_eq] using hvs0
      subst ha_eq
      exact (cyclicSublist_rotate_head rc.hΩ_nd (hvs_eq ▸ hcyc_Ω)).1
  have hxy0_sub_LΩ : (xs0_Ω ++ ys0_Ω.reverse).Sublist L_Ω := by
    let ts : List (Fin K_all) := List.ofFn iX0 ++ (List.ofFn iY0).reverse
    refine hsub_LΩ ts (xs0_Ω ++ ys0_Ω.reverse) (by simp [ts, xs0_Ω, ys0_Ω]) ?_ ?_ ⟨by simp [xs0_Ω]; omega, by simp [xs0_Ω, x0_v]; rw [List.getElem_append_left (by simp; exact hmP_pos)]; simp⟩
    · intro r₁ r₂ hr₁ hr₂ hr12
      simp only [ts, List.length_append, List.length_ofFn, List.length_reverse] at hr₁ hr₂
      by_cases h1 : r₁ < mP <;> by_cases h2 : r₂ < mP
      · dsimp only [ts]; rw [List.getElem_append_left (by simp; exact h1), List.getElem_append_left (by simp; exact h2), List.getElem_ofFn, List.getElem_ofFn]
        exact Fin.mk_lt_mk.mpr hr12
      · dsimp only [ts]; rw [List.getElem_append_left (by simp; exact h1), List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
        exact Fin.mk_lt_mk.mpr (by dsimp [iX0, iY0]; omega)
      · omega
      · dsimp only [ts]; rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega), List.getElem_reverse, List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
        exact Fin.mk_lt_mk.mpr (by dsimp [iY0]; simp only [List.length_ofFn]; omega)
    · intro r hr
      simp only [ts, List.length_append, List.length_ofFn, List.length_reverse] at hr
      by_cases h1 : r < mP
      · dsimp only [ts, xs0_Ω]; rw [List.getElem_append_left (by simp; exact h1), List.getElem_append_left (by simp; exact h1), List.getElem_ofFn, List.getElem_ofFn, hRa_X]
        exact ⟨List.getElem_mem _, hbX0_Ω ⟨r, h1⟩⟩
      · dsimp only [ts, xs0_Ω, ys0_Ω]
        rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_reverse, List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn, hRa_Y]
        simp only [List.length_ofFn]
        exact ⟨List.getElem_mem _, hbY0_Ω _⟩
  have hy0_LΩ : y0_v ∈ L_Ω := hxy0_sub_LΩ.subset (List.mem_append_right _ (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨0, hmP_pos⟩, rfl⟩)))
  have hyrev_get : ∀ k (hk : k < mP),
      ys0_Ω.reverse[k]'(by simp [ys0_Ω]; exact hk) = (radY₀ ⟨mP - 1 - k, by omega⟩).verts[bY0 ⟨mP - 1 - k, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 _)) := fun k hk => by
    rw [List.getElem_reverse]; simp only [ys0_Ω, List.length_ofFn, List.getElem_ofFn]
  have hidx_xy : L_Ω.idxOf xM_v < L_Ω.idxOf yM_v ∧ L_Ω.idxOf yM_v < L_Ω.idxOf y0_v ∧ L_Ω.idxOf y0_v < L_Ω.length := by
    have h1 := Wall.sublist_idxOf_lt hxy0_sub_LΩ hLΩ_nd (i := mP - 1) (j := mP)
      (by simp [xs0_Ω, ys0_Ω]; omega) (by simp [xs0_Ω, ys0_Ω]; omega) (by omega)
    have h2 := Wall.sublist_idxOf_lt hxy0_sub_LΩ hLΩ_nd (i := mP) (j := mP + mP - 1)
      (by simp [xs0_Ω, ys0_Ω]; omega) (by simp [xs0_Ω, ys0_Ω]; omega) (by omega)
    have he1 : (xs0_Ω ++ ys0_Ω.reverse)[mP - 1]'(by simp [xs0_Ω, ys0_Ω]; omega) = xM_v := by
      rw [List.getElem_append_left (by simp [xs0_Ω]; omega)]; simp [xs0_Ω, xM_v]
    have he2 : (xs0_Ω ++ ys0_Ω.reverse)[mP]'(by simp [xs0_Ω, ys0_Ω]; omega) = yM_v := by
      rw [List.getElem_append_right (by simp [xs0_Ω])]
      have hidx0 : mP - xs0_Ω.length = 0 := by simp [xs0_Ω]
      have hEq : ys0_Ω.reverse[mP - xs0_Ω.length]'(by simp [xs0_Ω, ys0_Ω]; omega) = ys0_Ω.reverse[0]'(by simp [ys0_Ω]; omega) := by congr 1
      rw [hEq, hyrev_get 0 hmP_pos]
      have hf : (⟨mP - 1 - 0, by omega⟩ : Fin mP) = ⟨mP - 1, by omega⟩ := Fin.ext rfl
      simp only [hf, yM_v]
    have he3 : (xs0_Ω ++ ys0_Ω.reverse)[mP + mP - 1]'(by simp [xs0_Ω, ys0_Ω]; omega) = y0_v := by
      rw [List.getElem_append_right (by simp [xs0_Ω]; omega)]
      have hidx1 : mP + mP - 1 - xs0_Ω.length = mP - 1 := by simp [xs0_Ω]; omega
      have hEq : ys0_Ω.reverse[mP + mP - 1 - xs0_Ω.length]'(by simp [xs0_Ω, ys0_Ω]; omega) = ys0_Ω.reverse[mP - 1]'(by simp [ys0_Ω]; omega) := by congr 1
      rw [hEq, hyrev_get (mP - 1) (by omega)]
      have hf : (⟨mP - 1 - (mP - 1), by omega⟩ : Fin mP) = ⟨0, hmP_pos⟩ := Fin.ext (by dsimp; omega)
      simp only [hf, y0_v]
    rw [he1, he2] at h1; rw [he2, he3] at h2
    exact ⟨h1, h2, List.idxOf_lt_length_iff.mpr hy0_LΩ⟩
  have hsites_map_inv : rc.Ω_g.map rc.vInv = rc.S_g.sites := by
    rw [← rc.emb.hsites, List.map_map]; apply List.ext_getElem (by simp)
    intro k hk1 hk2; simp only [List.getElem_map, Function.comp_apply]
    exact rc.hv_left _ (rc.hS_g.2.2 _ (List.getElem_mem hk2))
  have hLΩ_map_inv : L_Ω.map rc.vInv = rc.S_g.sites.rotate (rc.Ω_g.idxOf x0_v) := by
    rw [← hsites_map_inv]; exact (List.map_rotate rc.vInv rc.Ω_g _)
  have hX_seg : Wall.IsSegmentList rc.S_g.sites (X_g.map rc.vInv) := by
    refine ⟨rc.Ω_g.idxOf x0_v, ?_⟩
    rw [← hLΩ_map_inv]; exact (List.take_prefix _ _).map _
  have hY_seg : Wall.IsSegmentList rc.S_g.sites (Y_g.map rc.vInv) := by
    refine ⟨rc.Ω_g.idxOf x0_v + L_Ω.idxOf yM_v, ?_⟩
    rw [← List.rotate_rotate, ← hLΩ_map_inv, ← List.map_rotate]
    have hpref : Y_g <+: L_Ω.rotate (L_Ω.idxOf yM_v) := by
      rw [List.rotate_eq_drop_append_take (le_of_lt (lt_trans hidx_xy.2.1 hidx_xy.2.2))]
      exact (List.take_prefix _ _).trans (List.prefix_append _ _)
    exact hpref.map _
  have hXY_disj_g : Disjoint {v | v ∈ X_g} {v | v ∈ Y_g} := by
    rw [Set.disjoint_left]; intro v hvX hvY
    obtain ⟨j1, hj1, rfl⟩ := List.mem_iff_getElem.mp hvX
    obtain ⟨j2, hj2, hget2⟩ := List.mem_iff_getElem.mp hvY
    simp only [X_g, List.length_take] at hj1; simp only [Y_g, List.length_take, List.length_drop] at hj2
    have h1 : X_g[j1]'(by simp [X_g]; omega) = L_Ω[j1]'(by omega) := List.getElem_take
    have h2 : Y_g[j2]'(by simp [Y_g]; omega) = L_Ω[L_Ω.idxOf yM_v + j2]'(by omega) := by simp [Y_g]
    have heq := (List.Nodup.getElem_inj_iff hLΩ_nd).mp (h1.symm.trans (hget2.symm.trans h2)); omega
  have hXY_disj_sub : Disjoint {v | v ∈ X_g.map rc.vInv} {v | v ∈ Y_g.map rc.vInv} := by
    rw [Set.disjoint_left]; intro u huX huY
    obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp huX; obtain ⟨v2, hv2, hv2eq⟩ := List.mem_map.mp huY
    have hv1I : v1 ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
      (rc.emb.hv_img v1).mpr (by have hm : v1 ∈ rc.Ω_g := (hLΩ_mem _).mp (List.mem_of_mem_take hv1); rw [← rc.emb.hsites] at hm; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact ⟨w, rc.hS_g.2.2 w hw, rfl⟩)
    have hv2I : v2 ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
      (rc.emb.hv_img v2).mpr (by have hm : v2 ∈ rc.Ω_g := (hLΩ_mem _).mp (List.mem_of_mem_drop (List.mem_of_mem_take hv2)); rw [← rc.emb.hsites] at hm; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact ⟨w, rc.hS_g.2.2 w hw, rfl⟩)
    have hveq : v1 = v2 := by rw [← (rc.hv_right v1 hv1I).1, ← (rc.hv_right v2 hv2I).1, hv2eq]
    exact Set.disjoint_left.mp hXY_disj_g hv1 (hveq ▸ hv2)
  have hXY_sub_LΩ : (X_g ++ Y_g).Sublist L_Ω := by
    have hsplit : L_Ω = X_g ++ (L_Ω.drop (L_Ω.idxOf xM_v + 1)).take (L_Ω.idxOf yM_v - (L_Ω.idxOf xM_v + 1)) ++
        Y_g ++ L_Ω.drop (L_Ω.idxOf y0_v + 1) := by
      have h1 := (rotate_split_two_slices (L := L_Ω) (a0 := 0) (la := L_Ω.idxOf xM_v + 1)
        (b0 := L_Ω.idxOf yM_v) (lb := L_Ω.idxOf y0_v - L_Ω.idxOf yM_v + 1) (by omega) (by omega)).1
      simpa [X_g, Y_g, show L_Ω.idxOf yM_v + (L_Ω.idxOf y0_v - L_Ω.idxOf yM_v + 1) = L_Ω.idxOf y0_v + 1 by omega] using h1
    conv_rhs => rw [hsplit]
    have hs1 : (X_g ++ Y_g).Sublist (X_g ++ (L_Ω.drop (L_Ω.idxOf xM_v + 1)).take (L_Ω.idxOf yM_v - (L_Ω.idxOf xM_v + 1)) ++ Y_g) := by
      rw [List.append_assoc]; exact List.Sublist.append_left (List.sublist_append_right _ _) _
    exact hs1.trans (List.sublist_append_left _ _)
  have hXY_cyc_sub : CyclicSublist (X_g.map rc.vInv ++ Y_g.map rc.vInv) rc.S_g.sites := by
    refine ⟨rc.Ω_g.idxOf x0_v, ?_⟩
    rw [← hLΩ_map_inv, ← List.map_append]; exact hXY_sub_LΩ.map _
  have hsub_slice : ∀ {A S' : List ℕ}, A.Sublist L_Ω → S'.Sublist L_Ω → (∀ x ∈ A, x ∈ S') → A.Sublist S' := by
    intro A S' hAL hSL hmem
    have haux : ∀ {A S' M : List ℕ}, M.Nodup → A.Sublist M → S'.Sublist M → (∀ x ∈ A, x ∈ S') → A.Sublist S' := by
      intro A S' M hnd hA hS'' hm
      induction M generalizing A S' with
      | nil => cases hA; exact List.nil_sublist _
      | cons a l ih =>
        obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
        cases hA with
        | cons _ hA' =>
          cases hS'' with
          | cons _ hS''' => exact ih hnd' hA' hS''' hm
          | cons_cons _ hS''' => exact List.Sublist.cons a (ih hnd' hA' hS''' fun x hx =>
              (List.mem_cons.mp (hm x hx)).resolve_left fun hxa => hanot (hxa ▸ hA'.subset hx))
        | cons_cons _ hA' =>
          cases hS'' with
          | cons _ hS''' => exact (hanot (hS'''.subset (hm a List.mem_cons_self))).elim
          | cons_cons _ hS''' => exact List.Sublist.cons_cons a (ih hnd' hA' hS''' fun x hx =>
              (List.mem_cons.mp (hm x (List.mem_cons_of_mem a hx))).resolve_left fun hxa => hanot (hxa ▸ hA'.subset hx))
    exact haux hLΩ_nd hAL hSL hmem
  have hxs0_sub_Xg : xs0_Ω.Sublist X_g := by
    refine hsub_slice ((List.sublist_append_left xs0_Ω _).trans hxy0_sub_LΩ) (List.take_prefix _ _).sublist fun v hv => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    have hj_idx : L_Ω.idxOf (xs0_Ω[j.1]'(by simp [xs0_Ω])) ≤ L_Ω.idxOf xM_v := by
      by_cases hlast : j.1 = mP - 1
      · have heq : xs0_Ω[j.1]'(by simp [xs0_Ω]) = xM_v := by simp [xs0_Ω, xM_v, hlast]
        rw [heq]
      · have hlt := Wall.sublist_idxOf_lt hxy0_sub_LΩ hLΩ_nd (i := j.1) (j := mP - 1)
          (by simp [xs0_Ω]; omega) (by simp [xs0_Ω]; omega) (by omega)
        have he1 : (xs0_Ω ++ ys0_Ω.reverse)[j.1]'(by simp [xs0_Ω]; omega) = xs0_Ω[j.1]'(by simp [xs0_Ω]) := List.getElem_append_left (by simp [xs0_Ω])
        have he2 : (xs0_Ω ++ ys0_Ω.reverse)[mP - 1]'(by simp [xs0_Ω]; omega) = xM_v := by rw [List.getElem_append_left (by simp [xs0_Ω]; omega)]; simp [xs0_Ω, xM_v]
        rw [he1, he2] at hlt; exact le_of_lt hlt
    have hlt_len : L_Ω.idxOf (xs0_Ω[j.1]'(by simp [xs0_Ω])) < X_g.length := by simp only [X_g, List.length_take]; omega
    have hget : X_g[L_Ω.idxOf (xs0_Ω[j.1]'(by simp [xs0_Ω]))]'hlt_len = xs0_Ω[j.1]'(by simp [xs0_Ω]) := by
      simp only [X_g, List.getElem_take]
      exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hxy0_sub_LΩ.subset (List.mem_append_left _ (List.getElem_mem _))))
    have hmem' : xs0_Ω[j.1]'(by simp [xs0_Ω]) ∈ X_g := hget ▸ List.getElem_mem hlt_len
    simpa [xs0_Ω] using hmem'
  have hys0_sub_Yg : ys0_Ω.reverse.Sublist Y_g := by
    refine hsub_slice ((List.sublist_append_right _ _).trans hxy0_sub_LΩ) ((List.sublist_append_right _ _).trans hXY_sub_LΩ) fun v hv => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hj_lo : L_Ω.idxOf yM_v ≤ L_Ω.idxOf (ys0_Ω.reverse[j]'hj) := by
      by_cases h0 : j = 0
      · subst h0
        have he0 : ys0_Ω.reverse[0]'hj = yM_v := by
          rw [hyrev_get 0 hmP_pos]
          have hf : (⟨mP - 1 - 0, by omega⟩ : Fin mP) = ⟨mP - 1, by omega⟩ := Fin.ext rfl
          simp only [hf, yM_v]
        rw [he0]
      · have hlt := Wall.sublist_idxOf_lt hxy0_sub_LΩ hLΩ_nd (i := mP) (j := mP + j)
          (by simp [xs0_Ω, ys0_Ω] at hj ⊢; omega) (by simp [xs0_Ω, ys0_Ω] at hj ⊢; omega) (by omega)
        have he1 : (xs0_Ω ++ ys0_Ω.reverse)[mP]'(by simp [xs0_Ω, ys0_Ω]; omega) = yM_v := by
          rw [List.getElem_append_right (by simp [xs0_Ω])]
          have hidx0 : mP - xs0_Ω.length = 0 := by simp [xs0_Ω]
          have hEq : ys0_Ω.reverse[mP - xs0_Ω.length]'(by simp [xs0_Ω, ys0_Ω]; omega) = ys0_Ω.reverse[0]'(by simp [ys0_Ω]; omega) := by congr 1
          rw [hEq, hyrev_get 0 hmP_pos]
          have hf : (⟨mP - 1 - 0, by omega⟩ : Fin mP) = ⟨mP - 1, by omega⟩ := Fin.ext rfl
          simp only [hf, yM_v]
        have he2 : (xs0_Ω ++ ys0_Ω.reverse)[mP + j]'(by simp [xs0_Ω, ys0_Ω] at hj ⊢; omega) = ys0_Ω.reverse[j]'hj := by
          rw [List.getElem_append_right (by simp [xs0_Ω])]; simp [xs0_Ω]
        rw [he1, he2] at hlt; exact le_of_lt hlt
    have hj_hi : L_Ω.idxOf (ys0_Ω.reverse[j]'hj) ≤ L_Ω.idxOf y0_v := by
      have hlen_y : ys0_Ω.reverse.length = mP := by simp [ys0_Ω]
      by_cases hl : j = mP - 1
      · have hel : ys0_Ω.reverse[j]'hj = y0_v := by
          have hEq : ys0_Ω.reverse[j]'hj = ys0_Ω.reverse[mP - 1]'(by omega) := by congr 1
          rw [hEq, hyrev_get (mP - 1) (by omega)]
          have hf : (⟨mP - 1 - (mP - 1), by omega⟩ : Fin mP) = ⟨0, hmP_pos⟩ := Fin.ext (by dsimp; omega)
          simp only [hf, y0_v]
        rw [hel]
      · have hlt := Wall.sublist_idxOf_lt hxy0_sub_LΩ hLΩ_nd (i := mP + j) (j := mP + mP - 1)
          (by simp [xs0_Ω, ys0_Ω] at hj ⊢; omega) (by simp [xs0_Ω, ys0_Ω] at hj ⊢; omega) (by omega)
        have he1 : (xs0_Ω ++ ys0_Ω.reverse)[mP + j]'(by simp [xs0_Ω, ys0_Ω] at hj ⊢; omega) = ys0_Ω.reverse[j]'hj := by
          rw [List.getElem_append_right (by simp [xs0_Ω])]; simp [xs0_Ω]
        have he2 : (xs0_Ω ++ ys0_Ω.reverse)[mP + mP - 1]'(by simp [xs0_Ω, ys0_Ω]; omega) = y0_v := by
          rw [List.getElem_append_right (by simp [xs0_Ω]; omega)]
          have hidx1 : mP + mP - 1 - xs0_Ω.length = mP - 1 := by simp [xs0_Ω]; omega
          have hEq : ys0_Ω.reverse[mP + mP - 1 - xs0_Ω.length]'(by simp [xs0_Ω, ys0_Ω]; omega) = ys0_Ω.reverse[mP - 1]'(by simp [ys0_Ω]; omega) := by congr 1
          rw [hEq, hyrev_get (mP - 1) (by omega)]
          have hf : (⟨mP - 1 - (mP - 1), by omega⟩ : Fin mP) = ⟨0, hmP_pos⟩ := Fin.ext (by dsimp; omega)
          simp only [hf, y0_v]
        rw [he1, he2] at hlt; exact le_of_lt hlt
    have hlt_len : L_Ω.idxOf (ys0_Ω.reverse[j]'hj) - L_Ω.idxOf yM_v < Y_g.length := by simp only [Y_g, List.length_take, List.length_drop]; omega
    have hget : Y_g[L_Ω.idxOf (ys0_Ω.reverse[j]'hj) - L_Ω.idxOf yM_v]'hlt_len = ys0_Ω.reverse[j]'hj := by
      simp only [Y_g, List.getElem_take, List.getElem_drop]
      have hidx_lt := List.idxOf_lt_length_iff.mpr (hxy0_sub_LΩ.subset (List.mem_append_right _ (List.getElem_mem hj)))
      convert List.getElem_idxOf hidx_lt using 2; omega
    exact hget ▸ List.getElem_mem hlt_len
  have hcont_g' : ∀ (t : Fin (mP + g1 + mP + g2)) (v : ℕ),
      (v ∈ (allList[t.1]'(by simp [allList]; omega)).verts ∧ v ∈ (C g).verts) ↔
      ∃ q, lo_g t ≤ q ∧ q ≤ hi_g t ∧ ∃ hq : q < (Cori_g.rotate rot_g).length, (Cori_g.rotate rot_g)[q]'hq = v := fun t v => by
    have h := hcont_g t v; rw [hCori_eq] at h; exact h
  exact ⟨⟨rot_g, lo_g, hi_g, hhi_g, hcont_g'⟩,
    hidx_xy, hX_seg, hY_seg, hXY_disj_sub, hXY_sub_LΩ, hXY_cyc_sub, hxs0_sub_Xg, hys0_sub_Yg⟩

private theorem planar_guard_ray_out_XY {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    {rX0 rXM rYM rY0 Q : Path}
    (hrX0 : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rX0)
    (hrXM : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rXM)
    (hrYM : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rYM)
    (hrY0 : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rY0)
    (hQ : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C Q)
    (hXY4_disj :
      let L4 : List Path := [rX0, rXM, rYM, rY0]
      ∀ a b : Fin 4, a ≠ b → Disjoint {w | w ∈ L4[a.1].verts} {w | w ∈ L4[b.1].verts})
    (hQ_disj4 : Disjoint {w | w ∈ Q.verts} {w | w ∈ rX0.verts} ∧
      Disjoint {w | w ∈ Q.verts} {w | w ∈ rXM.verts} ∧
      Disjoint {w | w ∈ Q.verts} {w | w ∈ rYM.verts} ∧
      Disjoint {w | w ∈ Q.verts} {w | w ∈ rY0.verts})
    (hgap : CyclicSublist [rX0.first, rXM.first, Q.first, rYM.first, rY0.first] S.sites ∨
      CyclicSublist [rX0.first, rXM.first, rYM.first, rY0.first, Q.first] S.sites)
    {x0_v xM_v yM_v y0_v : ℕ}
    (hx0 : x0_v ∈ rX0.verts ∧ x0_v ∈ rc.Ω_g)
    (hxM : xM_v ∈ rXM.verts ∧ xM_v ∈ rc.Ω_g)
    (hyM : yM_v ∈ rYM.verts ∧ yM_v ∈ rc.Ω_g)
    (hy0 : y0_v ∈ rY0.verts ∧ y0_v ∈ rc.Ω_g)
    (hidx_xy :
      let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
      L_Ω.idxOf xM_v < L_Ω.idxOf yM_v ∧ L_Ω.idxOf yM_v < L_Ω.idxOf y0_v ∧ L_Ω.idxOf y0_v < L_Ω.length) :
    let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
    let X_g := L_Ω.take (L_Ω.idxOf xM_v + 1)
    let Y_g := (L_Ω.drop (L_Ω.idxOf yM_v)).take (L_Ω.idxOf y0_v - L_Ω.idxOf yM_v + 1)
    ∀ v ∈ Q.verts, v ∈ rc.Ω_g → v ∉ X_g ∧ v ∉ Y_g := by
  intro L_Ω X_g Y_g v hvQ hvΩ
  have hLΩ_nd : L_Ω.Nodup := List.nodup_rotate.mpr rc.hΩ_nd
  have hdisj5 : let L5 : List Path := [rX0, rXM, rYM, rY0, Q]
      ∀ c₁ c₂ : Fin 5, c₁ ≠ c₂ → Disjoint {w | w ∈ L5[c₁.1].verts} {w | w ∈ L5[c₂.1].verts} := by
    intro L5 c₁ c₂ hne
    let L4 : List Path := [rX0, rXM, rYM, rY0]
    have h45 : ∀ p : Fin 4, L5[p.1]'(by simp [L5]; omega) = L4[p.1] := fun p => by fin_cases p <;> rfl
    have hQ4 : ∀ p : Fin 4, Disjoint {w | w ∈ Q.verts} {w | w ∈ (L5[p.1]'(by simp [L5]; omega)).verts} := fun p => by
      fin_cases p; exact hQ_disj4.1; exact hQ_disj4.2.1; exact hQ_disj4.2.2.1; exact hQ_disj4.2.2.2
    by_cases h1 : c₁.1 < 4 <;> by_cases h2 : c₂.1 < 4
    · rw [h45 ⟨c₁.1, h1⟩, h45 ⟨c₂.1, h2⟩]
      exact hXY4_disj ⟨c₁.1, h1⟩ ⟨c₂.1, h2⟩ fun h => hne (Fin.ext (congrArg (fun x : Fin 4 => x.1) h))
    · have h2eq : c₂.1 = 4 := by omega
      have hL5_4v : L5[c₂.1] = Q := by simp only [h2eq, L5]; rfl
      rw [hL5_4v]; exact (hQ4 ⟨c₁.1, h1⟩).symm
    · have h1eq : c₁.1 = 4 := by omega
      have hL5_4v : L5[c₁.1] = Q := by simp only [h1eq, L5]; rfl
      rw [hL5_4v]; exact hQ4 ⟨c₂.1, h2⟩
    · exact (hne (Fin.ext (by omega))).elim
  have hpos := radial_omega_outside_XY T hS hR hCyl arcChoice hs hN rc hrX0 hrXM hrYM hrY0 hQ hdisj5 hgap
    hx0 hxM hyM hy0 hvQ hvΩ
  refine ⟨fun hvX => ?_, fun hvY => ?_⟩
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hvX
    simp only [X_g, List.length_take, List.getElem_take] at hk hget
    have hidx : L_Ω.idxOf v = k := by rw [← hget]; exact List.Nodup.idxOf_getElem hLΩ_nd k (by omega)
    rcases hpos with ⟨h1, _⟩ | h2
    · change L_Ω.idxOf xM_v < L_Ω.idxOf v at h1; omega
    · change L_Ω.idxOf y0_v < L_Ω.idxOf v at h2
      have hxy1 : L_Ω.idxOf xM_v < L_Ω.idxOf yM_v := hidx_xy.1
      have hxy2 : L_Ω.idxOf yM_v < L_Ω.idxOf y0_v := hidx_xy.2.1
      omega
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hvY
    simp only [Y_g, List.length_take, List.length_drop, List.getElem_take, List.getElem_drop] at hk hget
    have hidx : L_Ω.idxOf v = L_Ω.idxOf yM_v + k := by rw [← hget]; exact List.Nodup.idxOf_getElem hLΩ_nd _ (by omega)
    rcases hpos with ⟨_, h1⟩ | h2
    · change L_Ω.idxOf v < L_Ω.idxOf yM_v at h1; omega
    · change L_Ω.idxOf y0_v < L_Ω.idxOf v at h2
      have hxy2 : L_Ω.idxOf yM_v < L_Ω.idxOf y0_v := hidx_xy.2.1
      omega

private theorem planar_crop_guard_one {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s c kR : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hcg : c < g.1)
    (rc : RingCropData T hR arcChoice hN g)
    {rX0 rXM rYM rY0 : Path}
    (hrX0 : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rX0)
    (hrXM : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rXM)
    (hrYM : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rYM)
    (hrY0 : T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C rY0)
    (hXY4_disj :
      let L4 : List Path := [rX0, rXM, rYM, rY0]
      ∀ a b : Fin 4, a ≠ b → Disjoint {w | w ∈ L4[a.1].verts} {w | w ∈ L4[b.1].verts})
    {x0_v xM_v yM_v y0_v : ℕ}
    (hx0 : x0_v ∈ rX0.verts ∧ x0_v ∈ rc.Ω_g)
    (hxM : xM_v ∈ rXM.verts ∧ xM_v ∈ rc.Ω_g)
    (hyM : yM_v ∈ rYM.verts ∧ yM_v ∈ rc.Ω_g)
    (hy0 : y0_v ∈ rY0.verts ∧ y0_v ∈ rc.Ω_g)
    (hidx_xy :
      let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
      L_Ω.idxOf xM_v < L_Ω.idxOf yM_v ∧ L_Ω.idxOf yM_v < L_Ω.idxOf y0_v ∧ L_Ω.idxOf y0_v < L_Ω.length)
    (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ i j : Fin L_crop.length, i ≠ j → Disjoint {v | v ∈ L_crop[i].verts} {v | v ∈ L_crop[j].verts})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ → Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop r₂).verts})
    (hcot : IsCoterminal L_crop (List.ofFn R_crop)
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨c, lt_trans hcg g.2⟩) (hN.avoids_center ⟨c, lt_trans hcg g.2⟩))))
    (bR : Fin kR → ℕ) (hbR : ∀ r, bR r < (R_crop r).verts.length)
    (hbR_Ω : ∀ r, (R_crop r).verts[bR r]'(hbR r) ∈ rc.Ω_g)
    (hbR_Cg : ∀ r, (R_crop r).verts[bR r]'(hbR r) ∈ (C g).verts)
    (hbR_suf : ∀ r k (hk : k < (R_crop r).verts.length), bR r < k → (R_crop r).verts[k]'hk ∉ rc.Ω_g)
    (q : Path) (hqL : q ∈ L_crop) {a b : Fin kR} (hab : a ≠ b)
    (hqf : q.first = (R_crop a).first) (hql : q.last = (R_crop b).first)
    (ha_disj4 : Disjoint {w | w ∈ (R_crop a).verts} {w | w ∈ rX0.verts} ∧
      Disjoint {w | w ∈ (R_crop a).verts} {w | w ∈ rXM.verts} ∧
      Disjoint {w | w ∈ (R_crop a).verts} {w | w ∈ rYM.verts} ∧
      Disjoint {w | w ∈ (R_crop a).verts} {w | w ∈ rY0.verts})
    (hb_disj4 : Disjoint {w | w ∈ (R_crop b).verts} {w | w ∈ rX0.verts} ∧
      Disjoint {w | w ∈ (R_crop b).verts} {w | w ∈ rXM.verts} ∧
      Disjoint {w | w ∈ (R_crop b).verts} {w | w ∈ rYM.verts} ∧
      Disjoint {w | w ∈ (R_crop b).verts} {w | w ∈ rY0.verts})
    (hgap_a : CyclicSublist [rX0.first, rXM.first, (R_crop a).first, rYM.first, rY0.first] S.sites ∨
      CyclicSublist [rX0.first, rXM.first, rYM.first, rY0.first, (R_crop a).first] S.sites)
    (hgap_b : CyclicSublist [rX0.first, rXM.first, (R_crop b).first, rYM.first, rY0.first] S.sites ∨
      CyclicSublist [rX0.first, rXM.first, rYM.first, rY0.first, (R_crop b).first] S.sites) :
    let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
    let X_g := L_Ω.take (L_Ω.idxOf xM_v + 1)
    let Y_g := (L_Ω.drop (L_Ω.idxOf yM_v)).take (L_Ω.idxOf y0_v - L_Ω.idxOf yM_v + 1)
    ∃ q_sub : Path,
      bR a + bR b + 1 < q.verts.length ∧
      (∀ m (hm : m ≤ bR a), ∃ hqm : m < q.verts.length, q.verts[m]'hqm = (R_crop a).verts[m]'(by have := hbR a; omega)) ∧
      (∀ m (hm : m ≤ bR b), ∃ hqm : m < q.verts.length,
        q.verts[q.verts.length - 1 - m]'(by omega) = (R_crop b).verts[m]'(by have := hbR b; omega)) ∧
      q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
      q_sub.first ∈ rc.S_g.sites ∧ q_sub.last ∈ rc.S_g.sites ∧
      (∀ v ∈ q_sub.inner, v ∉ rc.S_g.sites) ∧
      rc.emb.pushPath q_sub = q.subpath (bR a) (q.verts.length - 1 - bR b) ∧
      q_sub.first ∉ X_g.map rc.vInv ∧ q_sub.first ∉ Y_g.map rc.vInv ∧
      q_sub.last ∉ X_g.map rc.vInv ∧ q_sub.last ∉ Y_g.map rc.vInv ∧
      (∀ v ∈ (R_crop a).verts, v ∈ rc.Ω_g → v ∉ X_g ∧ v ∉ Y_g) ∧
      (∀ v ∈ (R_crop b).verts, v ∈ rc.Ω_g → v ∉ X_g ∧ v ∉ Y_g) := by
  intro L_Ω X_g Y_g
  have hLΩ_mem : ∀ v, v ∈ L_Ω ↔ v ∈ rc.Ω_g := fun _ => List.mem_rotate
  obtain ⟨hcr_len, hcr_pref, _, hcr_suf, _, hcr_p, hcr_inn, hcr_f, hcr_l, hcr_push⟩ :=
    cropLinkagePathAtRing T hR hCyl arcChoice hs hN g hcg rc R_crop hR_orth hR_disj hL_path hL_disj hcot hab hqL
      hqf hql (hbR a) (hbR b) (hbR_Cg a) (hbR_Cg b) (hbR_Ω a) (hbR_Ω b) (hbR_suf a) (hbR_suf b)
  let q_sub := pullPath rc.vInv rc.eInv (q.subpath (bR a) (q.verts.length - 1 - bR b))
  have hq_site : ∀ (u : ℕ), u < rc.S_g.graph.n → rc.emb.vEmb u ∈ rc.Ω_g → u ∈ rc.S_g.sites := fun u hu hΩ => by
    have hΩ' : rc.emb.vEmb u ∈ rc.S_g.sites.map rc.emb.vEmb := rc.emb.hsites.symm ▸ hΩ
    obtain ⟨w, hw, hwe⟩ := List.mem_map.mp hΩ'
    exact (rc.emb.hv_inj (rc.hS_g.2.2 w hw) hu hwe) ▸ hw
  have hq_f_lt : q_sub.first < rc.S_g.graph.n := hcr_p.2.2.2.1 _ (by
    have hne := List.length_pos_of_ne_nil hcr_p.1
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hne]; exact List.getElem_mem hne)
  have hq_l_lt : q_sub.last < rc.S_g.graph.n := hcr_p.2.2.2.1 _ (by
    have hne := List.length_pos_of_ne_nil hcr_p.1
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hne Nat.zero_lt_one)]
    exact List.getElem_mem (Nat.sub_lt hne Nat.zero_lt_one))
  have ha_out := planar_guard_ray_out_XY T hS hR hCyl arcChoice hs hN rc
    hrX0 hrXM hrYM hrY0 (hR_orth a) hXY4_disj ha_disj4 hgap_a hx0 hxM hyM hy0 hidx_xy
  have hb_out := planar_guard_ray_out_XY T hS hR hCyl arcChoice hs hN rc
    hrX0 hrXM hrYM hrY0 (hR_orth b) hXY4_disj hb_disj4 hgap_b hx0 hxM hyM hy0 hidx_xy
  have hnot_sub : ∀ {u : ℕ} {S_g : List ℕ}, u < rc.S_g.graph.n → (∀ w ∈ S_g, w ∈ rc.Ω_g) →
      rc.emb.vEmb u ∉ S_g → u ∉ S_g.map rc.vInv := by
    intro u S_g hu hSΩ hnot hmem
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hmem
    have hwI : w ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
      have hm := hSΩ w hw; rw [← rc.emb.hsites] at hm
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hm; exact (rc.emb.hv_img _).mpr ⟨u', rc.hS_g.2.2 _ hu', rfl⟩
    have hinv : rc.emb.vEmb (rc.vInv w) = w := (rc.hv_right w hwI).1
    exact hnot (by rw [← hweq, hinv]; exact hw)
  have hXg_Ω : ∀ w ∈ X_g, w ∈ rc.Ω_g := fun w hw => (hLΩ_mem w).mp (List.mem_of_mem_take hw)
  have hYg_Ω : ∀ w ∈ Y_g, w ∈ rc.Ω_g := fun w hw => (hLΩ_mem w).mp (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  have hqf_site : q_sub.first ∈ rc.S_g.sites := hq_site _ hq_f_lt (by rw [hcr_f]; exact hbR_Ω a)
  have hql_site : q_sub.last ∈ rc.S_g.sites := hq_site _ hq_l_lt (by rw [hcr_l]; exact hbR_Ω b)
  have hqf_nX : q_sub.first ∉ X_g.map rc.vInv := hnot_sub hq_f_lt hXg_Ω (by rw [hcr_f]; exact (ha_out _ (List.getElem_mem _) (hbR_Ω a)).1)
  have hqf_nY : q_sub.first ∉ Y_g.map rc.vInv := hnot_sub hq_f_lt hYg_Ω (by rw [hcr_f]; exact (ha_out _ (List.getElem_mem _) (hbR_Ω a)).2)
  have hql_nX : q_sub.last ∉ X_g.map rc.vInv := hnot_sub hq_l_lt hXg_Ω (by rw [hcr_l]; exact (hb_out _ (List.getElem_mem _) (hbR_Ω b)).1)
  have hql_nY : q_sub.last ∉ Y_g.map rc.vInv := hnot_sub hq_l_lt hYg_Ω (by rw [hcr_l]; exact (hb_out _ (List.getElem_mem _) (hbR_Ω b)).2)
  exact ⟨q_sub, hcr_len, hcr_pref, hcr_suf, hcr_p, hqf_site, hql_site, hcr_inn, hcr_push,
    hqf_nX, hqf_nY, hql_nX, hql_nY, ha_out, hb_out⟩

private lemma xy4_disj_of_all {mP g1 g2 : ℕ} (hmP_pos : 0 < mP) (hmP_ge2 : 2 ≤ mP)
    (radX₀ radY₀ : Fin mP → Path) (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts}) :
    let L4 : List Path := [radX₀ ⟨0, hmP_pos⟩, radX₀ ⟨mP - 1, by omega⟩, radY₀ ⟨mP - 1, by omega⟩, radY₀ ⟨0, hmP_pos⟩]
    ∀ a b : Fin 4, a ≠ b → Disjoint {w | w ∈ L4[a.1].verts} {w | w ∈ L4[b.1].verts} := by
  intro L4 a b hab
  let allList : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
  have hlen : allList.length = mP + g1 + mP + g2 := by simp [allList]; omega
  let f : Fin 4 → ℕ := fun p => match p.1 with
    | 0 => 0
    | 1 => mP - 1
    | 2 => mP + g1
    | _ => mP + g1 + mP - 1
  have hf_lt : ∀ p : Fin 4, f p < allList.length := fun p => by
    rw [hlen]; fin_cases p <;> simp [f] <;> omega
  have hL4_eq : ∀ p : Fin 4, L4[p.1] = allList[f p]'(hf_lt p) := fun p => by
    fin_cases p
    · change radX₀ ⟨0, hmP_pos⟩ = allList[0]'(hf_lt 0)
      dsimp only [allList]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_ofFn]
    · change radX₀ ⟨mP - 1, by omega⟩ = allList[mP - 1]'(hf_lt 1)
      dsimp only [allList]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_ofFn]
    · change radY₀ ⟨mP - 1, by omega⟩ = allList[mP + g1]'(hf_lt 2)
      dsimp only [allList]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
          List.getElem_reverse]
      simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
      congr 1; exact Fin.ext (by dsimp; omega)
    · change radY₀ ⟨0, hmP_pos⟩ = allList[mP + g1 + mP - 1]'(hf_lt 3)
      dsimp only [allList]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_reverse]
      simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
      congr 1; exact Fin.ext (by dsimp; omega)
  rw [hL4_eq a, hL4_eq b]
  exact hAll_disj ⟨f a, hf_lt a⟩ ⟨f b, hf_lt b⟩ fun h => hab (by
    have hv : f a = f b := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> simp [f] at hv ⊢ <;> omega)

public section StripExtract

/-- Pre-Lemma-8.6 restricted data on a given `rc : RingCropData`: unique last-contact indices
`bR, bX0, bY0`, restricted linkage paths `P_sub`, boundaries `X_g, Y_g`, restricted guards `gSub`,
and the exact orthogonal planar transaction hypothesis `hOT` ready for Lemma 10.6
(`wall_lemma_10_6_single_strip` or `StripCutsContract.singleEntry`). -/
structure PlanarCropPreStrip {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ}
    (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (R_crop : Fin kR → Path) (guards : List Path)
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩) where
  bR : Fin kR → ℕ
  hbR : ∀ r : Fin kR, bR r < (R_crop r).verts.length
  hbR_Ω : ∀ r : Fin kR, (R_crop r).verts[bR r]'(hbR r) ∈ rc.Ω_g
  hbR_Cg : ∀ r : Fin kR, (R_crop r).verts[bR r]'(hbR r) ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  hbR_suf : ∀ r : Fin kR, ∀ k (hk : k < (R_crop r).verts.length), bR r < k → (R_crop r).verts[k]'hk ∉ rc.Ω_g
  bX0 : Fin mP → ℕ
  bY0 : Fin mP → ℕ
  hbX0 : ∀ i : Fin mP, bX0 i + 1 < (radX₀ i).verts.length
  hbY0 : ∀ i : Fin mP, bY0 i + 1 < (radY₀ i).verts.length
  hbX0_Ω : ∀ i : Fin mP, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ rc.Ω_g
  hbY0_Ω : ∀ i : Fin mP, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ rc.Ω_g
  hbX0_Cg : ∀ i : Fin mP, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  hbY0_Cg : ∀ i : Fin mP, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  hbX0_suf : ∀ i : Fin mP, ∀ k (hk : k < (radX₀ i).verts.length), bX0 i < k → (radX₀ i).verts[k]'hk ∉ rc.Ω_g
  hbY0_suf : ∀ i : Fin mP, ∀ k (hk : k < (radY₀ i).verts.length), bY0 i < k → (radY₀ i).verts[k]'hk ∉ rc.Ω_g
  hcrop_P : ∀ i : Fin mP,
    bX0 i + bY0 i + 1 < (P_paths i).verts.length ∧
    (∀ m (hm : m ≤ bX0 i), ∃ hqm : m < (P_paths i).verts.length, (P_paths i).verts[m]'hqm = (radX₀ i).verts[m]'(by have := hbX0 i; omega)) ∧
    (∀ m (hm : m ≤ bY0 i), ∃ hqm : m < (P_paths i).verts.length,
      (P_paths i).verts[(P_paths i).verts.length - 1 - m]'(by omega) = (radY₀ i).verts[m]'(by have := hbY0 i; omega)) ∧
    (let Q_mid := (P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i)
     let Q_sub := pullPath rc.vInv rc.eInv Q_mid
     Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
     (∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites) ∧
     rc.emb.vEmb Q_sub.first = (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∧
     rc.emb.vEmb Q_sub.last = (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∧
     rc.emb.pushPath Q_sub = Q_mid)
  rot_g : ℕ
  lo_g : Fin (mP + g1 + mP + g2) → ℕ
  hi_g : Fin (mP + g1 + mP + g2) → ℕ
  hhi_g : ∀ t₁ t₂ : Fin (mP + g1 + mP + g2), t₁ < t₂ → hi_g t₁ < lo_g t₂
  hcont_g :
    let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
    let Cori_g := T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
      (hN.avoids_center ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    ∀ (t : Fin (mP + g1 + mP + g2)) (v : ℕ),
      (v ∈ (all[t.1]'(by simp [all]; omega)).verts ∧ v ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts) ↔
      ∃ q, lo_g t ≤ q ∧ q ≤ hi_g t ∧ ∃ hq : q < (Cori_g.rotate rot_g).length, (Cori_g.rotate rot_g)[q]'hq = v
  x0_v : ℕ
  hmP_pos : 0 < mP
  hx0_v : x0_v = (radX₀ ⟨0, hmP_pos⟩).verts[bX0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨0, hmP_pos⟩))
  X_g : List ℕ
  Y_g : List ℕ
  hXg_eq : X_g = (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).take
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radX₀ ⟨mP - 1, by omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))) + 1)
  hYg_eq : Y_g = ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).drop
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨mP - 1, by omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))))).take
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))) -
     (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨mP - 1, by omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) + 1)
  hidx_xy :
    let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
    L_Ω.idxOf ((radX₀ ⟨mP - 1, by omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))) <
      L_Ω.idxOf ((radY₀ ⟨mP - 1, by omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) ∧
    L_Ω.idxOf ((radY₀ ⟨mP - 1, by omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) <
      L_Ω.idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))) ∧
    L_Ω.idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))) < L_Ω.length
  hY_seg : Wall.IsSegmentList rc.S_g.sites (Y_g.map rc.vInv)
  hXY_sub_LΩ : (X_g ++ Y_g).Sublist (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v))
  hN_off : rc.T_g.IsNest rc.hR_g (fun j : Fin (Wall.lemma106L p) =>
    rc.C_sub ⟨c + 1 + j.1, by have := j.2; dsimp; omega⟩)
  hOT : Wall.IsOrthogonalPlanarTransaction rc.T_g rc.hR_g rc.arcChoice_g (by simp [Wall.lemma106L]) hN_off
    ⟨List.ofFn fun i : Fin mP =>
      pullPath rc.vInv rc.eInv ((P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i))⟩
    (X_g.map rc.vInv) (Y_g.map rc.vInv)
  hPtx_first : ∀ i : Fin mP,
    (pullPath rc.vInv rc.eInv ((P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i))).first ∈ X_g.map rc.vInv
  hPtx_last : ∀ i : Fin mP,
    (pullPath rc.vInv rc.eInv ((P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i))).last ∈ Y_g.map rc.vInv
  hPtx_Xsub : (List.ofFn fun i : Fin mP =>
    (pullPath rc.vInv rc.eInv ((P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i))).first).Sublist (X_g.map rc.vInv)
  gA : Fin guards.length → Fin kR
  gB : Fin guards.length → Fin kR
  gSub : Fin guards.length → Path
  hgLen : ∀ j : Fin guards.length, bR (gA j) + bR (gB j) + 1 < guards[j].verts.length
  hgPref : ∀ j : Fin guards.length, ∀ m (hm : m ≤ bR (gA j)),
    ∃ hqm : m < guards[j].verts.length, guards[j].verts[m]'hqm = (R_crop (gA j)).verts[m]'(by have := hbR (gA j); omega)
  hgSuff : ∀ j : Fin guards.length, ∀ m (hm : m ≤ bR (gB j)),
    ∃ hqm : m < guards[j].verts.length,
      guards[j].verts[guards[j].verts.length - 1 - m]'(by omega) = (R_crop (gB j)).verts[m]'(by have := hbR (gB j); omega)
  hgSub_p : ∀ j : Fin guards.length, (gSub j).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m}
  hgSub_f : ∀ j : Fin guards.length, (gSub j).first ∈ rc.S_g.sites
  hgSub_l : ∀ j : Fin guards.length, (gSub j).last ∈ rc.S_g.sites
  hgSub_in : ∀ j : Fin guards.length, ∀ v ∈ (gSub j).inner, v ∉ rc.S_g.sites
  hgSub_push : ∀ j : Fin guards.length,
    rc.emb.pushPath (gSub j) = guards[j].subpath (bR (gA j)) (guards[j].verts.length - 1 - bR (gB j))
  hgSub_nXf : ∀ j : Fin guards.length, (gSub j).first ∉ X_g.map rc.vInv
  hgSub_nYf : ∀ j : Fin guards.length, (gSub j).first ∉ Y_g.map rc.vInv
  hgSub_nXl : ∀ j : Fin guards.length, (gSub j).last ∉ X_g.map rc.vInv
  hgSub_nYl : ∀ j : Fin guards.length, (gSub j).last ∉ Y_g.map rc.vInv
  hgA_out : ∀ j : Fin guards.length, ∀ v ∈ (R_crop (gA j)).verts, v ∈ rc.Ω_g → v ∉ X_g ∧ v ∉ Y_g
  hgB_out : ∀ j : Fin guards.length, ∀ v ∈ (R_crop (gB j)).verts, v ∈ rc.Ω_g → v ∉ X_g ∧ v ∉ Y_g
  hguards_sub_disj : ∀ j₁ j₂ : Fin guards.length, j₁ ≠ j₂ → ∀ u ∈ (gSub j₁).verts, u ∉ (gSub j₂).verts
  hguards_sub_miss_P : ∀ j : Fin guards.length, ∀ i : Fin mP,
    Disjoint {u | u ∈ (gSub j).verts}
      {u | u ∈ (pullPath rc.vInv rc.eInv ((P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i))).verts}

/-- Unique last-contact characterization: any last contact of `R_crop r` with `rc.Ω_g`
(such as `lastIdxInMask`) equals `pre.bR r`. -/
theorem PlanarCropPreStrip.bR_eq_of_last {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 kR : ℕ}
    {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    {R_crop : Fin kR → Path} {guards : List Path}
    {rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩}
    (pre : PlanarCropPreStrip T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards rc)
    (r : Fin kR) {b : ℕ} (hb : b < (R_crop r).verts.length)
    (hbΩ : (R_crop r).verts[b]'hb ∈ rc.Ω_g)
    (hsuf : ∀ k (hk : k < (R_crop r).verts.length), b < k → (R_crop r).verts[k]'hk ∉ rc.Ω_g) :
    b = pre.bR r := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hsuf (pre.bR r) (pre.hbR r) hlt (pre.hbR_Ω r)
  · exact pre.hbR_suf r b hb hgt hbΩ

/-- Stage 1a of the planar band step: given any `rc : RingCropData`, restrict the linkage, radial
paths, boundaries, and guards at `C_g`, producing the exact Lemma 10.6 input data
`PlanarCropPreStrip`. -/
theorem planarCrop_prepare {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (hmP : wallBandStepD p * n ≤ mP)
    (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ i j : Fin L_crop.length, i ≠ j → Disjoint {v | v ∈ L_crop[i].verts} {v | v ∈ L_crop[j].verts})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ → Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop r₂).verts})
    (hcot : IsCoterminal L_crop (List.ofFn R_crop)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, bandStep_c_lt hn hc_room⟩) (hN.avoids_center ⟨c, bandStep_c_lt hn hc_room⟩))))
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (guards : List Path)
    (hguards_disj : ∀ i j : Fin guards.length, i ≠ j → ∀ v ∈ guards[i].verts, v ∉ guards[j].verts)
    (hguards_miss_P : ∀ q ∈ guards, ∀ i : Fin mP, Disjoint {v | v ∈ q.verts} {v | v ∈ (P_paths i).verts})
    (hguards_in_crop : ∀ q ∈ guards, q ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ q.first = (R_crop a).first ∧ q.last = (R_crop b).first ∧
        (∀ i : Fin mP, Disjoint {v | v ∈ (R_crop a).verts} {v | v ∈ (radX₀ i).verts} ∧
          Disjoint {v | v ∈ (R_crop a).verts} {v | v ∈ (radY₀ i).verts}) ∧
        (∀ i : Fin mP, Disjoint {v | v ∈ (R_crop b).verts} {v | v ∈ (radX₀ i).verts} ∧
          Disjoint {v | v ∈ (R_crop b).verts} {v | v ∈ (radY₀ i).verts}) ∧
        (∀ hm0 : 0 < mP,
          (CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first, (R_crop a).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
          CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (R_crop a).first] S.sites) ∧
          (CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first, (R_crop b).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
          CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (R_crop b).first] S.sites)))
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩) :
    Nonempty (PlanarCropPreStrip T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards rc) := by
  classical
  let g : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  have hg_pos : 0 < g.1 := by dsimp only [g]; omega
  have hcg : c < g.1 := by dsimp only [g]; omega
  have hmP_ge : 8 * Wall.lemma106A p * n ≤ mP := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L p
    have h2 : (8 * Wall.lemma106A p) * n ≤ wallBandStepD p * n := Nat.mul_le_mul_right n h1
    omega
  have hmP_ge80 : 80 ≤ mP := by
    have h80 : 8 * 1 * 10 ≤ 8 * Wall.lemma106A p * n := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (wall_lemma106A_pos p)) hn
    omega
  have hmP_pos : 0 < mP := by omega
  have hmP_ge2 : 2 ≤ mP := by omega
  -- 1. Restrict every `R_crop r`, `radX₀ i`, `radY₀ i`:
  have hcrop_R : ∀ r : Fin kR, ∃ (b : ℕ) (hb : b < (R_crop r).verts.length),
      (R_crop r).verts[b]'hb ∈ rc.Ω_g ∧ (R_crop r).verts[b]'hb ∈ (C g).verts ∧
      (∀ k (hk : k < (R_crop r).verts.length), b < k → (R_crop r).verts[k]'hk ∉ rc.Ω_g) ∧
      (∀ (j : Fin g.1), ∀ k (hk : k ≤ b), (R_crop r).verts[k]'(by omega) ∉ (C ⟨j.1, lt_trans j.2 g.2⟩).verts) := fun r =>
    let ⟨b, hb, h1, h2, h3, _, h5, _⟩ := cropOrthogonalRadialAtRing T hR hCyl arcChoice hs hN g hg_pos rc (hR_orth r)
    ⟨b, hb, h1, h2, fun k hk hlt => (h3 k hk hlt).2, h5⟩
  choose bR hbR hbR_Ω hbR_Cg hbR_suf hbR_miss using hcrop_R
  have hlast_not_Cg : ∀ {P : Path},
      T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C P →
      P.last ∉ (C g).verts := fun hP hc => by
    have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨0, hs⟩ : Fin s) < g from Fin.mk_lt_mk.mpr hg_pos)
    exact Set.disjoint_left.mp hpart.1 (Or.inl hP.1.2.2.1) (Or.inr hc)
  have hcrop_X0 : ∀ i : Fin mP, ∃ (b : ℕ) (hb : b + 1 < (radX₀ i).verts.length),
      (radX₀ i).verts[b]'(Nat.lt_of_succ_lt hb) ∈ rc.Ω_g ∧ (radX₀ i).verts[b]'(Nat.lt_of_succ_lt hb) ∈ (C g).verts ∧
      (∀ k (hk : k < (radX₀ i).verts.length), b < k → (radX₀ i).verts[k]'hk ∉ rc.Ω_g) := by
    intro i
    obtain ⟨b, hb, hbΩ, hbCg, hsuf, _, _, _⟩ := cropOrthogonalRadialAtRing T hR hCyl arcChoice hs hN g hg_pos rc (hRadX₀_orth i)
    have hb1 : b + 1 < (radX₀ i).verts.length := by
      by_contra hge; have hbeq : b = (radX₀ i).verts.length - 1 := by omega
      have hl : (radX₀ i).verts[b]'hb = (radX₀ i).last := by
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; simp [hbeq]
      exact hlast_not_Cg (hRadX₀_orth i) (hl ▸ hbCg)
    exact ⟨b, hb1, hbΩ, hbCg, fun k hk hlt => (hsuf k hk hlt).2⟩
  choose bX0 hbX0 hbX0_Ω hbX0_Cg hbX0_suf using hcrop_X0
  have hcrop_Y0 : ∀ i : Fin mP, ∃ (b : ℕ) (hb : b + 1 < (radY₀ i).verts.length),
      (radY₀ i).verts[b]'(Nat.lt_of_succ_lt hb) ∈ rc.Ω_g ∧ (radY₀ i).verts[b]'(Nat.lt_of_succ_lt hb) ∈ (C g).verts ∧
      (∀ k (hk : k < (radY₀ i).verts.length), b < k → (radY₀ i).verts[k]'hk ∉ rc.Ω_g) := by
    intro i
    obtain ⟨b, hb, hbΩ, hbCg, hsuf, _, _, _⟩ := cropOrthogonalRadialAtRing T hR hCyl arcChoice hs hN g hg_pos rc (hRadY₀_orth i)
    have hb1 : b + 1 < (radY₀ i).verts.length := by
      by_contra hge; have hbeq : b = (radY₀ i).verts.length - 1 := by omega
      have hl : (radY₀ i).verts[b]'hb = (radY₀ i).last := by
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; simp [hbeq]
      exact hlast_not_Cg (hRadY₀_orth i) (hl ▸ hbCg)
    exact ⟨b, hb1, hbΩ, hbCg, fun k hk hlt => (hsuf k hk hlt).2⟩
  choose bY0 hbY0 hbY0_Ω hbY0_Cg hbY0_suf using hcrop_Y0
  have hb_eq_of_eq : ∀ {P : Path} {b₁ b₂ : ℕ} (h1 : b₁ < P.verts.length) (h2 : b₂ < P.verts.length),
      P.verts[b₁]'h1 ∈ rc.Ω_g → P.verts[b₂]'h2 ∈ rc.Ω_g →
      (∀ k (hk : k < P.verts.length), b₁ < k → P.verts[k]'hk ∉ rc.Ω_g) →
      (∀ k (hk : k < P.verts.length), b₂ < k → P.verts[k]'hk ∉ rc.Ω_g) → b₁ = b₂ := by
    intro P b₁ b₂ h1 h2 h1Ω h2Ω hs1 hs2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs1 b₂ h2 hlt h2Ω
    · exact hs2 b₁ h1 hgt h1Ω
  -- 2. Restriction `P_paths i` at `C_g` and prove `Wall.IsOrthogonalTransactionPath`:
  let C_off : Fin (Wall.lemma106L p) → Cycle := fun j => rc.C_sub ⟨c + 1 + j.1, by dsimp [g]; have := j.2; omega⟩
  have hL_pos : 0 < Wall.lemma106L p := by simp [Wall.lemma106L]
  have hN_off : rc.T_g.IsNest rc.hR_g C_off :=
    ⟨fun j => rc.hN_g.grounded _, fun j => rc.hN_g.avoids_center _,
     fun i j hij => rc.hN_g.disjoint _ _ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))),
     fun j => rc.hN_g.separates _,
     fun i j hij => rc.hN_g.nested _ _ (Fin.mk_lt_mk.mpr (by change i.1 < j.1 at hij; omega))⟩
  have hcrop_P : ∀ i : Fin mP,
      bX0 i + bY0 i + 1 < (P_paths i).verts.length ∧
      (∀ m (hm : m ≤ bX0 i), ∃ hqm : m < (P_paths i).verts.length, (P_paths i).verts[m]'hqm = (radX₀ i).verts[m]'(by have := hbX0 i; omega)) ∧
      (∀ m (hm : m ≤ bY0 i), ∃ hqm : m < (P_paths i).verts.length,
        (P_paths i).verts[(P_paths i).verts.length - 1 - m]'(by omega) = (radY₀ i).verts[m]'(by have := hbY0 i; omega)) ∧
      (let Q_mid := (P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i)
       let Q_sub := pullPath rc.vInv rc.eInv Q_mid
       Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
       (∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites) ∧
       rc.emb.vEmb Q_sub.first = (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∧
       rc.emb.vEmb Q_sub.last = (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∧
       rc.emb.pushPath Q_sub = Q_mid ∧
       Wall.IsOrthogonalTransactionPath rc.T_g rc.hR_g rc.arcChoice_g hL_pos hN_off Q_sub) := by
    intro i
    obtain ⟨hPinL, a, b, hab, hRa, hRb, hPf, hPl⟩ := hP_in_crop i
    have hba_eq : bR a = bX0 i := by
      have h1 : (R_crop a).verts[bX0 i]'(hRa.symm ▸ Nat.lt_of_succ_lt (hbX0 i)) ∈ rc.Ω_g := by
        simpa [hRa] using hbX0_Ω i
      have h2 : ∀ k (hk : k < (R_crop a).verts.length), bX0 i < k → (R_crop a).verts[k]'hk ∉ rc.Ω_g := by
        intro k hk hlt; simpa [hRa] using hbX0_suf i k (hRa ▸ hk) hlt
      exact hb_eq_of_eq (hbR a) (hRa.symm ▸ Nat.lt_of_succ_lt (hbX0 i)) (hbR_Ω a) h1 (hbR_suf a) h2
    have hbb_eq : bR b = bY0 i := by
      have h1 : (R_crop b).verts[bY0 i]'(hRb.symm ▸ Nat.lt_of_succ_lt (hbY0 i)) ∈ rc.Ω_g := by
        simpa [hRb] using hbY0_Ω i
      have h2 : ∀ k (hk : k < (R_crop b).verts.length), bY0 i < k → (R_crop b).verts[k]'hk ∉ rc.Ω_g := by
        intro k hk hlt; simpa [hRb] using hbY0_suf i k (hRb ▸ hk) hlt
      exact hb_eq_of_eq (hbR b) (hRb.symm ▸ Nat.lt_of_succ_lt (hbY0 i)) (hbR_Ω b) h1 (hbR_suf b) h2
    have hcr := cropLinkagePathAtRing T hR hCyl arcChoice hs hN g hcg rc R_crop hR_orth hR_disj hL_path hL_disj hcot hab hPinL
      (hPf.trans (congrArg Path.first hRa.symm)) (hPl.trans (congrArg Path.first hRb.symm))
      (hbR a) (hbR b) (hbR_Cg a) (hbR_Cg b) (hbR_Ω a) (hbR_Ω b) (hbR_suf a) (hbR_suf b)
    have horth := cropPath_isOrthogonalTransactionPath T hR hCyl arcChoice hs hN hL_pos g (by dsimp [g]; omega) rc C_off (fun _ => rfl) hN_off
      R_crop hR_orth hR_disj hL_path hcot hab hPinL (hPf.trans (congrArg Path.first hRa.symm)) (hPl.trans (congrArg Path.first hRb.symm))
      (hbR a) (hbR b) (hbR_Cg a) (hbR_Cg b) (hbR_Ω a) (hbR_Ω b) (hbR_suf a) (hbR_suf b)
      (hbR_miss a) (hbR_miss b) hcr.1 hcr.2.2.2.2.2.1 hcr.2.2.2.2.2.2.1 hcr.2.2.2.2.2.2.2.2.2
    have hmid_eq : (P_paths i).subpath (bR a) ((P_paths i).verts.length - 1 - bR b) =
        (P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i) := by rw [hba_eq, hbb_eq]
    have hsub_eq : pullPath rc.vInv rc.eInv ((P_paths i).subpath (bR a) ((P_paths i).verts.length - 1 - bR b)) =
        pullPath rc.vInv rc.eInv ((P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i)) :=
      congrArg (pullPath rc.vInv rc.eInv) hmid_eq
    refine ⟨by rw [← hba_eq, ← hbb_eq]; exact hcr.1,
      fun m hm => let ⟨hqm, heq⟩ := hcr.2.1 m (hba_eq.symm ▸ hm); ⟨hqm, heq.trans (by simp [hRa])⟩,
      fun m hm => let ⟨hqm, heq⟩ := hcr.2.2.2.1 m (hbb_eq.symm ▸ hm); ⟨hqm, heq.trans (by simp [hRb])⟩,
      hsub_eq ▸ hcr.2.2.2.2.2.1, hsub_eq ▸ hcr.2.2.2.2.2.2.1,
      (hsub_eq ▸ hcr.2.2.2.2.2.2.2.1).trans (by simp [hRa, hba_eq]),
      (hsub_eq ▸ hcr.2.2.2.2.2.2.2.2.1).trans (by simp [hRb, hbb_eq]),
      by rw [← hsub_eq, ← hmid_eq]; exact hcr.2.2.2.2.2.2.2.2.2, hsub_eq ▸ horth⟩
  let P_sub (i : Fin mP) : Path :=
    pullPath rc.vInv rc.eInv ((P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i))
  -- 3. Order all `R_all` contacts on `C_g` and define `X_g, Y_g, X_sub, Y_sub`:
  obtain ⟨⟨rot_g, lo_g, hi_g, hhi_g, hcont_g⟩, hidx_xy, hX_seg, hY_seg, hXY_disj_sub, hXY_sub_LΩ,
      hXY_cyc_sub, hxs0_sub_Xg, hys0_sub_Yg⟩ :=
    planar_build_XY_segs T hS hR hCyl arcChoice hs hmP_pos hmP_ge2 hN g rc
      radX₀ radY₀ radG1 radG2 hRadX₀_orth hRadY₀_orth hG1_orth hG2_orth hAll_disj hAll_cyc
      bX0 bY0 hbX0 hbY0 hbX0_Ω hbY0_Ω
  let x0_v := (radX₀ ⟨0, hmP_pos⟩).verts[bX0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨0, hmP_pos⟩))
  let xM_v := (radX₀ ⟨mP - 1, by omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))
  let yM_v := (radY₀ ⟨mP - 1, by omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))
  let y0_v := (radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))
  let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
  let X_g : List ℕ := L_Ω.take (L_Ω.idxOf xM_v + 1)
  let Y_g : List ℕ := (L_Ω.drop (L_Ω.idxOf yM_v)).take (L_Ω.idxOf y0_v - L_Ω.idxOf yM_v + 1)
  let X_sub : List ℕ := X_g.map rc.vInv
  let Y_sub : List ℕ := Y_g.map rc.vInv
  let xs0_Ω : List ℕ := List.ofFn fun i : Fin mP => (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i))
  let ys0_Ω : List ℕ := List.ofFn fun i : Fin mP => (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i))
  -- 4. Build `P_tx : Transaction` in `rc.S_g` and restricted `guards_sub`:
  let P_tx : Transaction := ⟨List.ofFn P_sub⟩
  have hPsub_ends : ∀ i : Fin mP, (P_sub i).first = rc.vInv ((radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i))) ∧
      (P_sub i).last = rc.vInv ((radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i))) := fun i => by
    have hp := (hcrop_P i).2.2.2
    have hf_lt : (P_sub i).first < rc.S_g.graph.n := hp.1.2.2.2.1 _ (by
      have hne := List.length_pos_of_ne_nil hp.1.1
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hne]; exact List.getElem_mem hne)
    have hl_lt : (P_sub i).last < rc.S_g.graph.n := hp.1.2.2.2.1 _ (by
      have hne : 0 < (P_sub i).verts.length := List.length_pos_of_ne_nil hp.1.1
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hne Nat.zero_lt_one)]; exact List.getElem_mem _)
    exact ⟨by rw [← rc.hv_left _ hf_lt, hp.2.2.1], by rw [← rc.hv_left _ hl_lt, hp.2.2.2.1]⟩
  have hisSeg_of_list : ∀ {Ω S_l : List ℕ}, Wall.IsSegmentList Ω S_l → IsSegment Ω {v | v ∈ S_l} := by
    intro Ω S_l ⟨r, hr⟩
    refine ⟨r, S_l.length, by have := hr.length_le; simpa using this, ?_⟩
    ext v; simp only [Set.mem_ofPred_eq]
    by_cases h0 : Ω.length = 0
    · have hΩ0 : Ω = [] := List.eq_nil_of_length_eq_zero h0
      subst hΩ0
      have hlen : S_l.length ≤ 0 := by have := hr.length_le; simpa using this
      have hS0 : S_l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hS0; simp
    · have hpos : 0 < Ω.length := Nat.pos_of_ne_zero h0
      constructor
      · intro hv; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        refine ⟨j, hj, ?_⟩
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
        have hget : S_l[j]'hj = Ω[(j + r) % Ω.length]'(Nat.mod_lt _ hpos) := by
          simpa [List.getElem_rotate] using hr.getElem hj
        rw [hget]; congr 1; rw [Nat.add_comm]
      · rintro ⟨j, hj, rfl⟩
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
        have hget : S_l[j]'hj = Ω[(r + j) % Ω.length]'(Nat.mod_lt _ hpos) := by
          have h := hr.getElem hj
          rw [List.getElem_rotate, Nat.add_comm j r] at h
          exact h
        exact hget ▸ List.getElem_mem hj
  have hPtx_isTx : P_tx.IsTransaction rc.S_g := by
    refine ⟨fun q hq => ?_, fun a b hab u hu1 hu2 => ?_, {v | v ∈ X_sub}, {v | v ∈ Y_sub},
      hisSeg_of_list hX_seg, hisSeg_of_list hY_seg, hXY_disj_sub, fun q hq => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨(hcrop_P i).2.2.2.1, (hcrop_P i).2.2.2.2.1⟩
    · have ha : a.1 < mP := by simpa [P_tx] using a.2
      have hb : b.1 < mP := by simpa [P_tx] using b.2
      have hu1' : rc.emb.vEmb u ∈ (P_paths ⟨a.1, ha⟩).verts := by
        have h1 : rc.emb.vEmb u ∈ (rc.emb.pushPath (P_sub ⟨a.1, ha⟩)).verts := List.mem_map_of_mem (by simpa [P_tx] using hu1)
        rw [(hcrop_P ⟨a.1, ha⟩).2.2.2.2.2.2.2.1] at h1
        have hlen1 := (hcrop_P ⟨a.1, ha⟩).1
        obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp h1
        exact heq ▸ List.getElem_mem hq
      have hu2' : rc.emb.vEmb u ∈ (P_paths ⟨b.1, hb⟩).verts := by
        have h2 : rc.emb.vEmb u ∈ (rc.emb.pushPath (P_sub ⟨b.1, hb⟩)).verts := List.mem_map_of_mem (by simpa [P_tx] using hu2)
        rw [(hcrop_P ⟨b.1, hb⟩).2.2.2.2.2.2.2.1] at h2
        have hlen2 := (hcrop_P ⟨b.1, hb⟩).1
        obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp h2
        exact heq ▸ List.getElem_mem hq
      have hne_ab : (⟨a.1, ha⟩ : Fin mP) ≠ ⟨b.1, hb⟩ := fun h => hab (Fin.ext (congrArg (fun x : Fin mP => x.1) h))
      exact Set.disjoint_left.mp (hP_disj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hne_ab) hu1' hu2'
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      left; constructor
      · exact (hxs0_sub_Xg.map rc.vInv).subset (by rw [(hPsub_ends i).1]; exact List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))
      · exact (hys0_sub_Yg.map rc.vInv).subset (by rw [(hPsub_ends i).2]; exact List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  have hxs_eq : xs0_Ω.map rc.vInv = List.ofFn fun i : Fin mP => (P_sub i).first := by
    apply List.ext_getElem (by simp [xs0_Ω]); intro k hk1 hk2
    simp only [xs0_Ω, List.getElem_map, List.getElem_ofFn]; exact (hPsub_ends ⟨k, by simpa [xs0_Ω] using hk1⟩).1.symm
  have hys_eq : ys0_Ω.map rc.vInv = List.ofFn fun i : Fin mP => (P_sub i).last := by
    apply List.ext_getElem (by simp [ys0_Ω]); intro k hk1 hk2
    simp only [ys0_Ω, List.getElem_map, List.getElem_ofFn]; exact (hPsub_ends ⟨k, by simpa [ys0_Ω] using hk1⟩).2.symm
  have hOT : Wall.IsOrthogonalPlanarTransaction rc.T_g rc.hR_g rc.arcChoice_g hL_pos hN_off P_tx X_sub Y_sub := by
    refine ⟨⟨hPtx_isTx, by simp [P_tx]; exact hmP_pos, hX_seg, hY_seg, hXY_disj_sub, Or.inl hXY_cyc_sub,
      xs0_Ω.map rc.vInv, ys0_Ω.map rc.vInv, by simp [P_tx, xs0_Ω], by simp [P_tx, ys0_Ω], ?_,
      hxs0_sub_Xg.map rc.vInv, by rw [← List.map_reverse]; exact hys0_sub_Yg.map rc.vInv⟩, ?_⟩
    · intro i; left; simp only [P_tx, Fin.getElem_fin, List.getElem_ofFn, xs0_Ω, ys0_Ω, List.getElem_map]
      exact hPsub_ends ⟨i.1, by simpa [P_tx] using i.2⟩
    · intro q hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq; exact (hcrop_P i).2.2.2.2.2.2.2.2
  -- Restrict each guard `q ∈ guards` at `C_g`:
  have hXY4_disj := xy4_disj_of_all hmP_pos hmP_ge2 radX₀ radY₀ radG1 radG2 hAll_disj
  have hcrop_guard : ∀ j : Fin guards.length, ∃ (a b : Fin kR) (q_sub : Path),
      bR a + bR b + 1 < (guards[j]).verts.length ∧
      (∀ m (hm : m ≤ bR a), ∃ hqm : m < (guards[j]).verts.length, (guards[j]).verts[m]'hqm = (R_crop a).verts[m]'(by have := hbR a; omega)) ∧
      (∀ m (hm : m ≤ bR b), ∃ hqm : m < (guards[j]).verts.length,
        (guards[j]).verts[(guards[j]).verts.length - 1 - m]'(by omega) = (R_crop b).verts[m]'(by have := hbR b; omega)) ∧
      q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
      q_sub.first ∈ rc.S_g.sites ∧ q_sub.last ∈ rc.S_g.sites ∧
      (∀ v ∈ q_sub.inner, v ∉ rc.S_g.sites) ∧
      rc.emb.pushPath q_sub = (guards[j]).subpath (bR a) ((guards[j]).verts.length - 1 - bR b) ∧
      q_sub.first ∉ X_sub ∧ q_sub.first ∉ Y_sub ∧ q_sub.last ∉ X_sub ∧ q_sub.last ∉ Y_sub ∧
      (∀ v ∈ (R_crop a).verts, v ∈ rc.Ω_g → v ∉ X_g ∧ v ∉ Y_g) ∧
      (∀ v ∈ (R_crop b).verts, v ∈ rc.Ω_g → v ∉ X_g ∧ v ∉ Y_g) := fun j => by
    obtain ⟨hqL, a, b, hab, hqf, hql, ha_disj, hb_disj, hgap_ab⟩ := hguards_in_crop guards[j] (List.getElem_mem j.2)
    obtain ⟨hgap_a, hgap_b⟩ := hgap_ab hmP_pos
    obtain ⟨q_sub, hrest⟩ := planar_crop_guard_one T hS hR hCyl arcChoice hs hN hcg rc
      (hRadX₀_orth ⟨0, hmP_pos⟩) (hRadX₀_orth ⟨mP - 1, by omega⟩) (hRadY₀_orth ⟨mP - 1, by omega⟩) (hRadY₀_orth ⟨0, hmP_pos⟩)
      hXY4_disj ⟨List.getElem_mem _, hbX0_Ω _⟩ ⟨List.getElem_mem _, hbX0_Ω _⟩ ⟨List.getElem_mem _, hbY0_Ω _⟩ ⟨List.getElem_mem _, hbY0_Ω _⟩
      hidx_xy L_crop R_crop hL_path hL_disj hR_orth hR_disj hcot bR hbR hbR_Ω hbR_Cg hbR_suf
      guards[j] hqL hab hqf hql
      ⟨(ha_disj ⟨0, hmP_pos⟩).1, (ha_disj ⟨mP - 1, by omega⟩).1, (ha_disj ⟨mP - 1, by omega⟩).2, (ha_disj ⟨0, hmP_pos⟩).2⟩
      ⟨(hb_disj ⟨0, hmP_pos⟩).1, (hb_disj ⟨mP - 1, by omega⟩).1, (hb_disj ⟨mP - 1, by omega⟩).2, (hb_disj ⟨0, hmP_pos⟩).2⟩
      hgap_a hgap_b
    exact ⟨a, b, q_sub, hrest⟩
  choose gA gB gSub hgLen hgPref hgSuff hgSub_p hgSub_f hgSub_l hgSub_in
    hgSub_push hgSub_nXf hgSub_nYf hgSub_nXl hgSub_nYl hgA_out hgB_out using hcrop_guard
  let guards_sub : List Path := List.ofFn gSub
  -- 5. Package `PlanarCropPreStrip`:
  have hPtx_first : ∀ i : Fin mP, (P_sub i).first ∈ X_sub := fun i => by
    have hmem : (P_sub i).first ∈ xs0_Ω.map rc.vInv := by
      rw [hxs_eq]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
    exact (hxs0_sub_Xg.map rc.vInv).subset hmem
  have hPtx_last : ∀ i : Fin mP, (P_sub i).last ∈ Y_sub := fun i => by
    have hmem : (P_sub i).last ∈ ys0_Ω.reverse.map rc.vInv := by
      rw [List.map_reverse, hys_eq]; exact List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact (hys0_sub_Yg.map rc.vInv).subset hmem
  have hPtx_Xsub : (List.ofFn fun i : Fin mP => (P_sub i).first).Sublist X_sub := by
    rw [← hxs_eq]; exact hxs0_sub_Xg.map rc.vInv
  have hguards_sub_disj : ∀ j₁ j₂ : Fin guards.length, j₁ ≠ j₂ → ∀ u ∈ (gSub j₁).verts, u ∉ (gSub j₂).verts := by
    intro j₁ j₂ hj u hu1 hu2
    have hu1' : rc.emb.vEmb u ∈ guards[j₁].verts := by
      have hm : rc.emb.vEmb u ∈ (rc.emb.pushPath (gSub j₁)).verts := List.mem_map_of_mem hu1
      rw [hgSub_push] at hm
      obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by have := hgLen j₁; omega) (by have := hgLen j₁; omega) _).mp hm
      exact heq ▸ List.getElem_mem hq
    have hu2' : rc.emb.vEmb u ∈ guards[j₂].verts := by
      have hm : rc.emb.vEmb u ∈ (rc.emb.pushPath (gSub j₂)).verts := List.mem_map_of_mem hu2
      rw [hgSub_push] at hm
      obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by have := hgLen j₂; omega) (by have := hgLen j₂; omega) _).mp hm
      exact heq ▸ List.getElem_mem hq
    exact hguards_disj j₁ j₂ hj _ hu1' hu2'
  have hguards_sub_miss_P : ∀ j : Fin guards.length, ∀ i : Fin mP,
      Disjoint {u | u ∈ (gSub j).verts} {u | u ∈ (P_sub i).verts} := by
    intro j i
    rw [Set.disjoint_left]; intro u huq hup
    have hu1 : rc.emb.vEmb u ∈ guards[j].verts := by
      have hm : rc.emb.vEmb u ∈ (rc.emb.pushPath (gSub j)).verts := List.mem_map_of_mem huq
      rw [hgSub_push] at hm
      obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by have := hgLen j; omega) (by have := hgLen j; omega) _).mp hm
      exact heq ▸ List.getElem_mem hq
    have hu2 : rc.emb.vEmb u ∈ (P_paths i).verts := by
      have hm : rc.emb.vEmb u ∈ (rc.emb.pushPath (P_sub i)).verts := List.mem_map_of_mem hup
      rw [(hcrop_P i).2.2.2.2.2.2.2.1] at hm
      obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by have := (hcrop_P i).1; omega) (by have := (hcrop_P i).1; omega) _).mp hm
      exact heq ▸ List.getElem_mem hq
    exact Set.disjoint_left.mp (hguards_miss_P guards[j] (List.getElem_mem j.2) i) hu1 hu2
  exact ⟨{
    bR := bR, hbR := hbR, hbR_Ω := hbR_Ω, hbR_Cg := hbR_Cg, hbR_suf := hbR_suf
    bX0 := bX0, bY0 := bY0, hbX0 := hbX0, hbY0 := hbY0
    hbX0_Ω := hbX0_Ω, hbY0_Ω := hbY0_Ω, hbX0_Cg := hbX0_Cg, hbY0_Cg := hbY0_Cg
    hbX0_suf := hbX0_suf, hbY0_suf := hbY0_suf
    hcrop_P := fun i => ⟨(hcrop_P i).1, (hcrop_P i).2.1, (hcrop_P i).2.2.1,
      (hcrop_P i).2.2.2.1, (hcrop_P i).2.2.2.2.1, (hcrop_P i).2.2.2.2.2.1,
      (hcrop_P i).2.2.2.2.2.2.1, (hcrop_P i).2.2.2.2.2.2.2.1⟩
    rot_g := rot_g, lo_g := lo_g, hi_g := hi_g, hhi_g := hhi_g
    hcont_g := fun t v => hcont_g t v
    x0_v := x0_v, hmP_pos := hmP_pos, hx0_v := rfl
    X_g := X_g, Y_g := Y_g, hXg_eq := rfl, hYg_eq := rfl, hidx_xy := hidx_xy
    hY_seg := hY_seg, hXY_sub_LΩ := hXY_sub_LΩ
    hN_off := hN_off, hOT := hOT
    hPtx_first := hPtx_first, hPtx_last := hPtx_last, hPtx_Xsub := hPtx_Xsub
    gA := gA, gB := gB, gSub := gSub, hgLen := hgLen, hgPref := hgPref, hgSuff := hgSuff
    hgSub_p := hgSub_p, hgSub_f := hgSub_f, hgSub_l := hgSub_l, hgSub_in := hgSub_in
    hgSub_push := hgSub_push
    hgSub_nXf := hgSub_nXf, hgSub_nYf := hgSub_nYf, hgSub_nXl := hgSub_nXl, hgSub_nYl := hgSub_nYl
    hgA_out := hgA_out, hgB_out := hgB_out
    hguards_sub_disj := hguards_sub_disj, hguards_sub_miss_P := hguards_sub_miss_P }⟩

/-- Assemble a `PlanarStripExtract` from any `rc : RingCropData`, its `PlanarCropPreStrip` `pre`,
and any Lemma 10.6 strip `(Z_g, sel, st)` (for example returned by `StripCutsContract.singleEntry`).
Its fields `rc`, `Z_g`, `sel`, `st`, `bR`, `bX0`, `bY0` are literally those arguments. -/
@[expose] def planarStripExtract_of_strip {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ}
    (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (R_crop : Fin kR → Path) (guards : List Path)
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    (pre : PlanarCropPreStrip T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards rc)
    (Z_g : Finset ℕ) (sel : Fin (8 * n) → Fin mP)
    (st : DrawnIsolatedStrip rc.S_g Z_g (8 * n) (bandStep_8n_ge2 hn))
    (hZg_card : Z_g.card ≤ Wall.lemma106A p)
    (hZg_props : ∀ z ∈ Z_g, z < rc.S_g.graph.n ∧ z ∉ rc.S_g.sites ∧
      z ∉ (rc.C_sub ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩).verts ∧
      z ∉ (rc.T_g.outerSubgraph rc.arcChoice_g
        (rc.T_g.fullTrace rc.hR_g (rc.hN_g.grounded ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩)
          (rc.hN_g.avoids_center ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩))).verts)
    (hsel_mono : StrictMono sel)
    (hst_paths : ∀ k : Fin (8 * n),
      (st.rails k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m})
    (hst_orig : ∀ k : Fin (8 * n),
      let P_sub_k := pullPath rc.vInv rc.eInv
        ((P_paths (sel k)).subpath (pre.bX0 (sel k)) ((P_paths (sel k)).verts.length - 1 - pre.bY0 (sel k)))
      (st.rails k).verts = P_sub_k.verts ∧ (st.rails k).first = P_sub_k.first ∧ (st.rails k).last = P_sub_k.last)
    (hX'_sub_X : st.X'.Sublist (pre.X_g.map rc.vInv))
    (hY'_sub_Y : st.Y'.Sublist (pre.Y_g.map rc.vInv))
    (hguards_miss_st : ∀ j : Fin guards.length, ∀ u ∈ (pre.gSub j).verts, u ∉ st.V_st) :
    PlanarStripExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards :=
  { rc := rc, bR := pre.bR, hbR := pre.hbR, hbR_Ω := pre.hbR_Ω, hbR_Cg := pre.hbR_Cg
    bX0 := pre.bX0, bY0 := pre.bY0, hbX0 := pre.hbX0, hbY0 := pre.hbY0
    hbX0_Ω := pre.hbX0_Ω, hbY0_Ω := pre.hbY0_Ω, hbX0_Cg := pre.hbX0_Cg, hbY0_Cg := pre.hbY0_Cg
    hcrop_P := pre.hcrop_P
    rot_g := pre.rot_g, lo_g := pre.lo_g, hi_g := pre.hi_g, hhi_g := pre.hhi_g
    hcont_g := pre.hcont_g
    x0_v := pre.x0_v, hmP_pos := pre.hmP_pos, hx0_v := pre.hx0_v
    X_g := pre.X_g, Y_g := pre.Y_g, hXg_eq := pre.hXg_eq, hYg_eq := pre.hYg_eq, hidx_xy := pre.hidx_xy
    hY_seg := pre.hY_seg, hXY_sub_LΩ := pre.hXY_sub_LΩ
    Z_g := Z_g, sel := sel, hsel_mono := hsel_mono, st := st
    hZg_card := hZg_card, hZg_props := hZg_props
    hst_paths := hst_paths, hst_orig := hst_orig
    hst_disj := fun a b hab => Set.disjoint_left.mpr fun u ha hb => by
      rw [(hst_orig a).1] at ha; rw [(hst_orig b).1] at hb
      let P_tx : Transaction := ⟨List.ofFn fun i : Fin mP =>
        pullPath rc.vInv rc.eInv ((P_paths i).subpath (pre.bX0 i) ((P_paths i).verts.length - 1 - pre.bY0 i))⟩
      have hne_ab : (⟨(sel a).1, by simp [P_tx]⟩ : Fin P_tx.paths.length) ≠ ⟨(sel b).1, by simp [P_tx]⟩ :=
        fun h => hab (hsel_mono.injective (Fin.ext (congrArg (fun x : Fin P_tx.paths.length => x.1) h)))
      exact pre.hOT.1.1.2.1 ⟨(sel a).1, by simp⟩ ⟨(sel b).1, by simp⟩ hne_ab u
        (by simpa [P_tx] using ha) (by simpa [P_tx] using hb)
    hst_proper := fun k v hv => by
      rw [Path.mem_inner_iff (hst_paths k).2.1 (hst_paths k).1] at hv
      exact (pre.hcrop_P (sel k)).2.2.2.2.1 v
        ((Path.mem_inner_iff (pre.hcrop_P (sel k)).2.2.2.1.2.1 (pre.hcrop_P (sel k)).2.2.2.1.1 v).mpr
          ⟨(hst_orig k).1 ▸ hv.1, (hst_orig k).2.1 ▸ hv.2.1, (hst_orig k).2.2 ▸ hv.2.2⟩)
    hX'_sub_X := hX'_sub_X, hY'_sub_Y := hY'_sub_Y
    gA := pre.gA, gB := pre.gB, gSub := pre.gSub, hgLen := pre.hgLen
    hgPref := pre.hgPref, hgSuff := pre.hgSuff
    hgSub_p := pre.hgSub_p, hgSub_push := pre.hgSub_push
    hgA_out := pre.hgA_out, hgB_out := pre.hgB_out
    hguards_miss_st := hguards_miss_st }

/-- Stage 1 of the planar band step given an arbitrary `rc : RingCropData`: prepares the restricted
orthogonal planar transaction on `rc.S_g` and runs `wall_lemma_10_6_single_strip`. -/
theorem runPlanarStripExtract_given_rc {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hp : 5 ≤ p) (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    {mP g1 g2 : ℕ} (hmP : wallBandStepD p * n ≤ mP)
    (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ i j : Fin L_crop.length, i ≠ j → Disjoint {v | v ∈ L_crop[i].verts} {v | v ∈ L_crop[j].verts})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ → Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop r₂).verts})
    (hcot : IsCoterminal L_crop (List.ofFn R_crop)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, bandStep_c_lt hn hc_room⟩) (hN.avoids_center ⟨c, bandStep_c_lt hn hc_room⟩))))
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (guards : List Path)
    (hguards_disj : ∀ i j : Fin guards.length, i ≠ j → ∀ v ∈ guards[i].verts, v ∉ guards[j].verts)
    (hguards_miss_P : ∀ q ∈ guards, ∀ i : Fin mP, Disjoint {v | v ∈ q.verts} {v | v ∈ (P_paths i).verts})
    (hguards_in_crop : ∀ q ∈ guards, q ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ q.first = (R_crop a).first ∧ q.last = (R_crop b).first ∧
        (∀ i : Fin mP, Disjoint {v | v ∈ (R_crop a).verts} {v | v ∈ (radX₀ i).verts} ∧
          Disjoint {v | v ∈ (R_crop a).verts} {v | v ∈ (radY₀ i).verts}) ∧
        (∀ i : Fin mP, Disjoint {v | v ∈ (R_crop b).verts} {v | v ∈ (radX₀ i).verts} ∧
          Disjoint {v | v ∈ (R_crop b).verts} {v | v ∈ (radY₀ i).verts}) ∧
        (∀ hm0 : 0 < mP,
          (CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first, (R_crop a).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
          CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (R_crop a).first] S.sites) ∧
          (CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first, (R_crop b).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
          CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (R_crop b).first] S.sites)))
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩) :
    ∃ ext : PlanarStripExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards,
      ext.rc = rc := by
  obtain ⟨pre⟩ := planarCrop_prepare T hS hR hCyl arcChoice hn hs hN hc_room hmP
    P_paths radX₀ radY₀ radG1 radG2 hRadX₀_orth hRadY₀_orth hG1_orth hG2_orth hAll_disj hAll_cyc
    L_crop R_crop hL_path hL_disj hR_orth hR_disj hcot hP_in_crop hP_disj
    guards hguards_disj hguards_miss_P hguards_in_crop rc
  have hmP_ge : 8 * Wall.lemma106A p * n ≤ mP := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L p
    have h2 : (8 * Wall.lemma106A p) * n ≤ wallBandStepD p * n := Nat.mul_le_mul_right n h1
    omega
  have hnoKp_g : ¬ (completeGraph p).HasMinor rc.S_g.graph := fun hm => hnoKp (societyEmbed_hasMinor rc.emb hm)
  let P_tx : Transaction := ⟨List.ofFn fun i : Fin mP =>
    pullPath rc.vInv rc.eInv ((P_paths i).subpath (pre.bX0 i) ((P_paths i).verts.length - 1 - pre.bY0 i))⟩
  let guards_sub : List Path := List.ofFn pre.gSub
  obtain ⟨Z_g, sel0, st, hZg_card, hZg_props, hsel0_mono, hst_paths, hst_orig, hX'_sub_X, hY'_sub_Y, hguards_miss_st⟩ :=
    wall_lemma_10_6_single_strip rc.T_g rc.hS_g rc.hR_g rc.hCyl_g rc.arcChoice_g hp (bandStep_8n_ge2 hn) pre.hN_off
      pre.hOT (by simp only [List.length_ofFn]; rw [Nat.mul_left_comm, ← Nat.mul_assoc]; exact hmP_ge)
      (fun i => by simpa [P_tx] using pre.hPtx_first ⟨i.1, by simpa [P_tx] using i.2⟩)
      (fun i => by simpa [P_tx] using pre.hPtx_last ⟨i.1, by simpa [P_tx] using i.2⟩)
      (by
        have heq : (List.ofFn fun i : Fin P_tx.paths.length => P_tx.paths[i].first) =
            List.ofFn fun i : Fin mP =>
              (pullPath rc.vInv rc.eInv ((P_paths i).subpath (pre.bX0 i) ((P_paths i).verts.length - 1 - pre.bY0 i))).first := by
          apply List.ext_getElem (by simp [P_tx]); intro k hk1 hk2; simp [P_tx]
        rw [heq]; exact pre.hPtx_Xsub)
      hnoKp_g guards_sub
      (fun q hq => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq; exact ⟨pre.hgSub_p j, pre.hgSub_f j, pre.hgSub_l j, pre.hgSub_in j⟩)
      (fun j₁ j₂ hj u hu1 hu2 => by
        have hj1 : j₁.1 < guards.length := by simpa [guards_sub] using j₁.2
        have hj2 : j₂.1 < guards.length := by simpa [guards_sub] using j₂.2
        have hne12 : (⟨j₁.1, hj1⟩ : Fin guards.length) ≠ ⟨j₂.1, hj2⟩ :=
          fun h => hj (Fin.ext (congrArg (fun x : Fin guards.length => x.1) h))
        exact pre.hguards_sub_disj ⟨j₁.1, hj1⟩ ⟨j₂.1, hj2⟩ hne12 u
          (by simpa [guards_sub] using hu1) (by simpa [guards_sub] using hu2))
      (fun q hq p_in hp_in => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp_in
        exact pre.hguards_sub_miss_P j i)
      (fun q hq => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq; exact ⟨pre.hgSub_nXf j, pre.hgSub_nYf j, pre.hgSub_nXl j, pre.hgSub_nYl j⟩)
  let sel : Fin (8 * n) → Fin mP := fun k => ⟨(sel0 k).1, by simpa [P_tx] using (sel0 k).2⟩
  exact ⟨planarStripExtract_of_strip T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards
    rc pre Z_g sel st hZg_card hZg_props
    (fun a b hab => Fin.mk_lt_mk.mpr (hsel0_mono hab)) hst_paths
    (fun k => by simpa [P_tx, sel] using hst_orig k)
    hX'_sub_X hY'_sub_Y (fun j u hu => hguards_miss_st (pre.gSub j) (List.mem_ofFn.mpr ⟨j, rfl⟩) u hu), rfl⟩

/-- **Stage 1 of the planar band step**: restricts the family at a cycle and draws its strip with
Lemma 10.6. It also gives the `R.map.IsNode` equivalence on `O(Γ_g)` and `RingCropOuterRings` on
`ext.rc`. -/
theorem runPlanarStripExtract_full {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hp : 5 ≤ p) (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    {mP g1 g2 : ℕ} (hmP : wallBandStepD p * n ≤ mP)
    (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ i j : Fin L_crop.length, i ≠ j → Disjoint {v | v ∈ L_crop[i].verts} {v | v ∈ L_crop[j].verts})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ → Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop r₂).verts})
    (hcot : IsCoterminal L_crop (List.ofFn R_crop)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, bandStep_c_lt hn hc_room⟩) (hN.avoids_center ⟨c, bandStep_c_lt hn hc_room⟩))))
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (guards : List Path)
    (hguards_disj : ∀ i j : Fin guards.length, i ≠ j → ∀ v ∈ guards[i].verts, v ∉ guards[j].verts)
    (hguards_miss_P : ∀ q ∈ guards, ∀ i : Fin mP, Disjoint {v | v ∈ q.verts} {v | v ∈ (P_paths i).verts})
    (hguards_in_crop : ∀ q ∈ guards, q ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ q.first = (R_crop a).first ∧ q.last = (R_crop b).first ∧
        (∀ i : Fin mP, Disjoint {v | v ∈ (R_crop a).verts} {v | v ∈ (radX₀ i).verts} ∧
          Disjoint {v | v ∈ (R_crop a).verts} {v | v ∈ (radY₀ i).verts}) ∧
        (∀ i : Fin mP, Disjoint {v | v ∈ (R_crop b).verts} {v | v ∈ (radX₀ i).verts} ∧
          Disjoint {v | v ∈ (R_crop b).verts} {v | v ∈ (radY₀ i).verts}) ∧
        (∀ hm0 : 0 < mP,
          (CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first, (R_crop a).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
          CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (R_crop a).first] S.sites) ∧
          (CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first, (R_crop b).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
          CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (R_crop b).first] S.sites))) :
    ∃ ext : PlanarStripExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards,
      (∀ v ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).verts, ext.rc.M_out.IsNode v ↔ R.map.IsNode v) ∧
      RingCropOuterRings T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩ ext.rc := by
  obtain ⟨rc, hnode, hrings⟩ := cropAtRing_exists_full T hR hCyl arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  obtain ⟨ext, hrc⟩ := runPlanarStripExtract_given_rc T hS hR hCyl arcChoice hp hn hs hN hc_room hnoKp hmP
    P_paths radX₀ radY₀ radG1 radG2 hRadX₀_orth hRadY₀_orth hG1_orth hG2_orth hAll_disj hAll_cyc
    L_crop R_crop hL_path hL_disj hR_orth hR_disj hcot hP_in_crop hP_disj
    guards hguards_disj hguards_miss_P hguards_in_crop rc
  exact ⟨ext, hrc.symm ▸ hnode, hrc.symm ▸ hrings⟩

end StripExtract

end MinorDecomp
