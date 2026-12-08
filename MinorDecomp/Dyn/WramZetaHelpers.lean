module

public import MinorDecomp.Dyn.WramClosureDP
public import MinorDecomp.Dyn.WramPrefixData
public import MinorDecomp.Dyn.WramClosureTorso

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Deterministic Word-RAM Helpers for `zetaNodeStep` & `zetaTraceback`

Provides the parameter-free deterministic Word-RAM subroutines shared by the concrete per-node
`zetaDP` transition (`zetaNodeStep`) and top-down traceback (`zetaTraceback`) of
`[Dyn2023, Lemma 4.23, App. A.3]`:

* `zetaSubInd` (`O(W + |B| · (|S| + 1) + 1)`): builds `subIndicator W B S` for `bkEval`.
* `zetaReadForb` / `zetaAddAdjCell` / `zetaAddAdjRow` / `zetaAddAdjMat`
  (`O(|V_src|² · (|V_dst| + 1) + 1)`): projects edges from any row-major `Msrc × Msrc` adjacency
  matrix on `V_src` into a target `Mdst × Mdst` matrix on `V_dst`, optionally skipping edges with
  both endpoints in a forbidden subset `Forb`.
* `zetaInsertBatch` (`O(|qs| · T_zetaInsert + 1)`): folds `zetaInsert` over all BK states
  produced by `bkEval` for a single candidate `(s, d, W)`.
* `zetaFindBKState` (`O(|qs| · T_bkCharIso + 1)`): checks whether a target BK state is
  characteristic-isomorphic to any state in a `bkEval` output list (used in top-down traceback).
* Composed deterministic module `zetaHelpersMod` (`zetaHelpersMod_noRand`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Pure Models & Matrix-Encoding Bridges -/

section ZetaHelperModels

/-- Prefix model of `zetaSubInd` after processing the first `i ≤ B.card` elements of `B.sort (· ≤ ·)`. -/
def subIndPrefix (W : ℕ) (B S : Finset ℕ) (i : ℕ) : List ℕ :=
  (List.range (W + 1)).map fun k =>
    if h : k < i ∧ k < (B.sort (· ≤ ·)).length then
      if (B.sort (· ≤ ·))[k]'h.2 ∈ S then 1 else 0
    else 0

lemma subIndPrefix_length (W : ℕ) (B S : Finset ℕ) (i : ℕ) :
    (subIndPrefix W B S i).length = W + 1 := by
  simp [subIndPrefix]

lemma subIndPrefix_zero (W : ℕ) (B S : Finset ℕ) :
    subIndPrefix W B S 0 = List.replicate (W + 1) 0 := by
  apply List.ext_getElem
  · simp [subIndPrefix_length]
  · intro idx h1 h2; simp [subIndPrefix]

lemma subIndPrefix_full {W : ℕ} {B S : Finset ℕ} (_hB : B.card ≤ W + 1) :
    subIndPrefix W B S B.card = subIndicator W B S := by
  apply List.ext_getElem
  · simp [subIndPrefix_length, subIndicator_length]
  · intro idx h1 h2
    have hidx : idx < W + 1 := by simpa [subIndPrefix_length] using h1
    rw [subIndicator_getElem W B S hidx]
    simp only [subIndPrefix, List.getElem_map, List.getElem_range, encodeBnd, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.length_sort]
    by_cases hlt : idx < B.card
    · simp only [hlt, and_self, ↓reduceDIte, exists_true_left]
    · simp [hlt]

lemma subIndPrefix_set_succ {W : ℕ} {B S : Finset ℕ} {i : ℕ}
    (_hB : B.card ≤ W + 1) (hi : i < B.card) :
    (subIndPrefix W B S i).set i
      (if (B.sort (· ≤ ·))[i]'(by rw [Finset.length_sort]; exact hi) ∈ S then 1 else 0) =
      subIndPrefix W B S (i + 1) := by
  apply List.ext_getElem
  · simp [subIndPrefix_length]
  · intro idx h1 h2
    have hidx : idx < W + 1 := by simpa [subIndPrefix_length] using h2
    by_cases heq : idx = i
    · subst heq
      rw [List.getElem_set_self]
      simp [subIndPrefix, hi]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      simp only [subIndPrefix, List.getElem_map, List.getElem_range]
      by_cases hlt : idx < i
      · have hlt' : idx < i + 1 := by wr_omega
        simp [hlt, hlt']
      · have hnot' : ¬ idx < i + 1 := by wr_omega
        simp [hlt, hnot']

/-- Relation after projecting row `r` (columns `< c`) of `Esrc` on `Vsrc` into `Mdst × Mdst`
matrix `R0` indexed by `Vdst`, skipping pairs in `Forb` when `useForb = true`. -/
noncomputable def addAdjRowRel (Vsrc Vdst Forb : Finset ℕ) (Esrc : Finset (Sym2 ℕ))
    (useForb : Bool) (R0 : ℕ → ℕ → Bool) (r c : ℕ) (i j : ℕ) : Bool :=
  let vs := Vsrc.sort (· ≤ ·)
  let vd := Vdst.sort (· ≤ ·)
  R0 i j || decide (∃ col < c, col ≠ r ∧
    r < vs.length ∧ col < vs.length ∧
    i < vd.length ∧ j < vd.length ∧ i ≠ j ∧
    vd.getD i 0 = vs.getD r 0 ∧ vd.getD j 0 = vs.getD col 0 ∧
    s(vs.getD r 0, vs.getD col 0) ∈ Esrc ∧
    (useForb = false ∨ ¬ (vd.getD i 0 ∈ Forb ∧ vd.getD j 0 ∈ Forb)))

/-- Relation after projecting rows `< r` of `Esrc` on `Vsrc` into `R0` on `Vdst`. -/
noncomputable def addAdjMatRel (Vsrc Vdst Forb : Finset ℕ) (Esrc : Finset (Sym2 ℕ))
    (useForb : Bool) (R0 : ℕ → ℕ → Bool) (r : ℕ) (i j : ℕ) : Bool :=
  let vs := Vsrc.sort (· ≤ ·)
  let vd := Vdst.sort (· ≤ ·)
  R0 i j || decide (∃ row < r, ∃ col < vs.length, col ≠ row ∧
    row < vs.length ∧
    i < vd.length ∧ j < vd.length ∧ i ≠ j ∧
    vd.getD i 0 = vs.getD row 0 ∧ vd.getD j 0 = vs.getD col 0 ∧
    s(vs.getD row 0, vs.getD col 0) ∈ Esrc ∧
    (useForb = false ∨ ¬ (vd.getD i 0 ∈ Forb ∧ vd.getD j 0 ∈ Forb)))

lemma addAdjMatRel_zero (Vsrc Vdst Forb : Finset ℕ) (Esrc : Finset (Sym2 ℕ))
    (useForb : Bool) (R0 : ℕ → ℕ → Bool) :
    addAdjMatRel Vsrc Vdst Forb Esrc useForb R0 0 = R0 := by
  funext i j; simp [addAdjMatRel]

lemma addAdjMatRel_succ (Vsrc Vdst Forb : Finset ℕ) (Esrc : Finset (Sym2 ℕ))
    (useForb : Bool) (R0 : ℕ → ℕ → Bool) (r : ℕ) :
    addAdjRowRel Vsrc Vdst Forb Esrc useForb
      (addAdjMatRel Vsrc Vdst Forb Esrc useForb R0 r) r Vsrc.card =
    addAdjMatRel Vsrc Vdst Forb Esrc useForb R0 (r + 1) := by
  funext i j
  simp only [addAdjRowRel, addAdjMatRel, Bool.or_assoc, Finset.length_sort]
  congr 1; rw [← Bool.decide_or, decide_eq_decide]
  constructor
  · rintro (⟨row, hrow, col, hcol, hne, hrow', rest⟩ | ⟨col, hcol, hne, hr', _, rest⟩)
    · exact ⟨row, by wr_omega, col, hcol, hne, hrow', rest⟩
    · exact ⟨r, by wr_omega, col, hcol, hne, hr', rest⟩
  · rintro ⟨row, hrow, col, hcol, hne, hrow', rest⟩
    by_cases heq : row = r
    · subst heq; exact Or.inr ⟨col, hcol, hne, hrow', hcol, rest⟩
    · exact Or.inl ⟨row, by wr_omega, col, hcol, hne, hrow', rest⟩

lemma addAdjMatRel_full_iff {Vsrc Vdst Forb : Finset ℕ} {Esrc : Finset (Sym2 ℕ)}
    (useForb : Bool) (R0 : ℕ → ℕ → Bool) {i j : ℕ} (hi : i < Vdst.card) (hj : j < Vdst.card) :
    let vd := Vdst.sort (· ≤ ·)
    addAdjMatRel Vsrc Vdst Forb Esrc useForb R0 Vsrc.card i j =
      (R0 i j || decide (i ≠ j ∧ vd.getD i 0 ∈ Vsrc ∧ vd.getD j 0 ∈ Vsrc ∧
        s(vd.getD i 0, vd.getD j 0) ∈ Esrc ∧
        (useForb = false ∨ ¬ (vd.getD i 0 ∈ Forb ∧ vd.getD j 0 ∈ Forb)))) := by
  intro vd
  unfold addAdjMatRel; dsimp only
  wr_set vs := Vsrc.sort (· ≤ ·)
  have hvs_len : vs.length = Vsrc.card := Finset.length_sort _
  have hvd_len : vd.length = Vdst.card := Finset.length_sort _
  congr 1; rw [decide_eq_decide]
  constructor
  · rintro ⟨row, _, col, hcol, _, hrow', _, _, hne, hri, hcj, he, hfb⟩
    have hmem_i : vd.getD i 0 ∈ Vsrc := by
      rw [hri, List.getD_eq_getElem _ _ hrow']
      exact (Finset.mem_sort _).mp (List.getElem_mem hrow')
    have hmem_j : vd.getD j 0 ∈ Vsrc := by
      rw [hcj, List.getD_eq_getElem _ _ hcol]
      exact (Finset.mem_sort _).mp (List.getElem_mem hcol)
    exact ⟨hne, hmem_i, hmem_j, by rwa [hri, hcj], hfb⟩
  · rintro ⟨hne, hmi, hmj, he, hfb⟩
    have hmi_l : vd.getD i 0 ∈ vs := (Finset.mem_sort _).mpr hmi
    have hmj_l : vd.getD j 0 ∈ vs := (Finset.mem_sort _).mpr hmj
    let row := vs.idxOf (vd.getD i 0)
    let col := vs.idxOf (vd.getD j 0)
    have hrow : row < vs.length := List.idxOf_lt_length_iff.mpr hmi_l
    have hcol : col < vs.length := List.idxOf_lt_length_iff.mpr hmj_l
    have hgr : vs.getD row 0 = vd.getD i 0 := by
      rw [List.getD_eq_getElem _ _ hrow]; exact List.getElem_idxOf hrow
    have hgc : vs.getD col 0 = vd.getD j 0 := by
      rw [List.getD_eq_getElem _ _ hcol]; exact List.getElem_idxOf hcol
    have hne_rc : col ≠ row := by
      intro heq
      have hv_eq : vd.getD j 0 = vd.getD i 0 := by rw [← hgc, heq, hgr]
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hv_eq
      exact hne ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp hv_eq).symm
    exact ⟨row, by wr_omega, col, hcol, hne_rc, hrow, hvd_len.symm ▸ hi, hvd_len.symm ▸ hj, hne,
      hgr.symm, hgc.symm, by rwa [hgr, hgc], hfb⟩

lemma encodeBndAdj_eq_encodeBoolMat (B : Finset ℕ) (J : Finset (Sym2 ℕ)) :
    encodeBndAdj B J = encodeBoolMat B.card (fun i j =>
      decide (i < B.card ∧ j < B.card ∧ i ≠ j ∧
        s((B.sort (· ≤ ·)).getD i 0, (B.sort (· ≤ ·)).getD j 0) ∈ J)) := by
  apply List.ext_getElem
  · simp [encodeBndAdj_length, encodeBoolMat_length]
  · intro idx h1 h2
    have hidx : idx < B.card * B.card := by simpa [encodeBndAdj_length] using h1
    have hB : 0 < B.card := by
      rcases Nat.eq_zero_or_pos B.card with h0 | hp
      · simp [h0] at hidx
      · exact hp
    have hu : idx / B.card < B.card := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
    have hv : idx % B.card < B.card := Nat.mod_lt _ hB
    simp only [encodeBndAdj, encodeBoolMat, List.getElem_map, List.getElem_range, hu, hv,
      true_and, ↓reduceDIte]
    have hlen : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    split_ifs <;> simp_all

/-- Pure fold of `zetaInsertModel` over a list `qs` of BK states sharing `(s, d, W_e)`. -/
noncomputable def zetaInsertBatchModel {tw W : ℕ} (s d : ℕ) (W_e : Finset (Sym2 ℕ))
    (es : List (ZetaEntry tw W)) : List (BKState tw W) → List (ZetaEntry tw W)
  | [] => es
  | q :: qs => zetaInsertBatchModel s d W_e (zetaInsertModel es (s, d, W_e, q)) qs

lemma zetaInsertBatchModel_append {tw W : ℕ} (s d : ℕ) (W_e : Finset (Sym2 ℕ))
    (es : List (ZetaEntry tw W)) (qs1 qs2 : List (BKState tw W)) :
    zetaInsertBatchModel s d W_e es (qs1 ++ qs2) =
      zetaInsertBatchModel s d W_e (zetaInsertBatchModel s d W_e es qs1) qs2 := by
  induction qs1 generalizing es with
  | nil => rfl
  | cons q rest ih => exact ih (zetaInsertModel es (s, d, W_e, q))

lemma zetaInsertBatchModel_edges_sub {tw W : ℕ} {adh : Finset ℕ} {s d : ℕ} {W_e : Finset (Sym2 ℕ)}
    {es : List (ZetaEntry tw W)} (hW : W_e ⊆ pairFinset adh)
    (hes : ∀ e ∈ es, e.2.2.1 ⊆ pairFinset adh) (qs : List (BKState tw W)) :
    ∀ e ∈ zetaInsertBatchModel s d W_e es qs, e.2.2.1 ⊆ pairFinset adh := by
  induction qs generalizing es with
  | nil => exact hes
  | cons q rest ih =>
    apply ih
    intro e he
    unfold zetaInsertModel at he
    split_ifs at he
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      have := zetaUpdateOne_key (s, d, W_e, q) e0
      rw [congrArg Prod.fst this]; exact hes e0 he0
    · rcases List.mem_append.mp he with h1 | h2
      · exact hes e h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hW

/-- Pure fold of `zetaFnUpdate` matching `zetaInsertBatchModel`. -/
noncomputable def zetaFnUpdateBatch {tw W : ℕ} (s d : ℕ) (W_e : Finset (Sym2 ℕ))
    (zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal) :
    List (BKState tw W) → BKState tw W → Finset (Sym2 ℕ) → DPVal
  | [] => zetaFn
  | q :: qs => zetaFnUpdateBatch s d W_e (zetaFnUpdate zetaFn (s, d, W_e, q)) qs

lemma zetaFnUpdate_iso_inv {tw W : ℕ} {zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal}
    (hinv : ∀ q₁ q₂ W_e, BKCharIso q₁ q₂ → zetaFn q₁ W_e = zetaFn q₂ W_e)
    (cand : ZetaEntry tw W) :
    ∀ q₁ q₂ W_e, BKCharIso q₁ q₂ → zetaFnUpdate zetaFn cand q₁ W_e = zetaFnUpdate zetaFn cand q₂ W_e := by
  intro q₁ q₂ W_e hiso
  unfold zetaFnUpdate
  have hiff : (W_e = cand.2.2.1 ∧ BKCharIso q₁ cand.2.2.2) ↔
      (W_e = cand.2.2.1 ∧ BKCharIso q₂ cand.2.2.2) :=
    ⟨fun ⟨h1, h2⟩ => ⟨h1, bkCharIso_trans (bkCharIso_symm hiso) h2⟩,
     fun ⟨h1, h2⟩ => ⟨h1, bkCharIso_trans hiso h2⟩⟩
  by_cases h : W_e = cand.2.2.1 ∧ BKCharIso q₁ cand.2.2.2
  · have h2 := hiff.mp h
    rw [ite_eq_left_iff.mpr fun hc => absurd h hc, ite_eq_left_iff.mpr fun hc => absurd h2 hc,
      hinv q₁ q₂ W_e hiso]
  · have h2 : ¬ (W_e = cand.2.2.1 ∧ BKCharIso q₂ cand.2.2.2) := fun hc => h (hiff.mpr hc)
    rw [ite_eq_right_iff.mpr fun hc => absurd hc h, ite_eq_right_iff.mpr fun hc => absurd hc h2,
      hinv q₁ q₂ W_e hiso]

lemma zetaInsertBatchModel_rep {tw W : ℕ} {adh : Finset ℕ} {s d : ℕ} {W_e : Finset (Sym2 ℕ)}
    {es : List (ZetaEntry tw W)} {zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal}
    (hinv : ∀ q₁ q₂ W', BKCharIso q₁ q₂ → zetaFn q₁ W' = zetaFn q₂ W')
    (hrep : ZetaTableRep tw W adh es zetaFn)
    (hW : W_e ⊆ pairFinset adh) (qs : List (BKState tw W)) :
    ZetaTableRep tw W adh (zetaInsertBatchModel s d W_e es qs)
      (zetaFnUpdateBatch s d W_e zetaFn qs) := by
  induction qs generalizing es zetaFn with
  | nil => exact hrep
  | cons q rest ih =>
    exact ih (zetaFnUpdate_iso_inv hinv (s, d, W_e, q))
      (zetaInsertModel_spec hinv hrep hW)

lemma zetaFnUpdateBatch_eq {tw W : ℕ} (s d : ℕ) (W_e : Finset (Sym2 ℕ))
    (zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal) (qs : List (BKState tw W))
    (q : BKState tw W) (W' : Finset (Sym2 ℕ)) :
    zetaFnUpdateBatch s d W_e zetaFn qs q W' =
      if W' = W_e ∧ ∃ q' ∈ qs, BKCharIso q q' then
        min (zetaFn q W') (dpVal s d)
      else zetaFn q W' := by
  induction qs generalizing zetaFn with
  | nil => simp [zetaFnUpdateBatch]
  | cons q0 rest ih =>
    dsimp only [zetaFnUpdateBatch]
    rw [ih (zetaFnUpdate zetaFn (s, d, W_e, q0))]
    unfold zetaFnUpdate
    dsimp only
    by_cases hW : W' = W_e
    · subst hW
      by_cases h0 : BKCharIso q q0 <;> by_cases hr : ∃ q' ∈ rest, BKCharIso q q'
      · simp [h0, hr]
      · simp [h0, hr]
      · simp [h0, hr]
      · simp [h0, hr]
    · simp [hW]

end ZetaHelperModels

/-! ## Section 2: `zetaSubInd` (`subIndicator W B S`) -/

section ZetaSubInd

/-- Fills `pOut[0..W+1)` with `subIndicator W B S` (`O(W + kB * (kS + 1) + 1)`). -/
wram_def zetaSubInd (fillP idxOfP : ℕ) (W, pB, kB, pS, kS, pOut) {
  w1 := W + 1
  _f := fillP(pOut, w1, 0)
  i := 0
  while i < kB {
    v := mem[pB + i]
    pos := idxOfP(pS, kS, v)
    if pos < kS {
      mem[pOut + i] := 1
    }
    i := i + 1
  }
  return 0
}

def zetaSubIndSpec (ws : ℕ) : Spec (ℕ × Finset ℕ × Finset ℕ) where
  pre := fun (W, B, S) args =>
    ⨆ (pB : ℕ) (pS : ℕ) (pOut : ℕ),
      ⌜args = [W, pB, B.card, pS, S.card, pOut] ∧
        B.card ≤ W + 1 ∧
        W + B.card + S.card + 32 < 2 ^ ws⌝ *
      Assn.list pB (B.sort (· ≤ ·)) *
      Assn.list pS (S.sort (· ≤ ·)) *
      Assn.block pOut (W + 1)
  post := fun (W, B, S) args _ =>
    ⨆ (pB : ℕ) (pS : ℕ) (pOut : ℕ),
      ⌜args = [W, pB, B.card, pS, S.card, pOut]⌝ *
      Assn.list pB (B.sort (· ≤ ·)) *
      Assn.list pS (S.sort (· ≤ ·)) *
      Assn.list pOut (subIndicator W B S)

theorem zetaSubInd_meets {ws : ℕ} {prog : Program} {f fillP idxOfP : ℕ} {Kfill Kidx : ℕ}
    (hf : prog.procs[f]? = some (zetaSubInd fillP idxOfP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Kfill * (xs.length + 1)))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Kidx * (xs.length + 1))) :
    Meets ws prog f ((zetaSubIndSpec ws).withCost fun (W, B, S) _ =>
      Kfill * (W + 2) + B.card * (Kidx * (S.card + 1) + 70) + 60) := by
  sep_enter ⟨W, B, S⟩ with hBW hws
  sep_apply (show Assn.block pOut (W + 1) =
    ⨆ initO : List ℕ, ⌜initO.length = W + 1⌝ * Assn.list pOut initO from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hBlen : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
  have hSlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  have hpB_end : 0 < B.card → pB + B.card ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpOut_end : pOut + (W + 1) ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- w1 := W + 1
  sep_step from (initO, 0) -- fillP
  sep_apply (show Assn.list pOut (List.replicate initO.length 0) =
      Assn.list pOut (subIndPrefix W B S 0) from by rw [h, subIndPrefix_zero])
  sep_step -- i := 0
  wr_set stepC := Kidx * (S.card + 1) + 70
  rw [h]
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[W, pB, B.card, pS, S.card, pOut, W + 1, 0, st.1, st.2.1, st.2.2],
      st.1 ≤ B.card,
      (B.card - st.1) * stepC + 16,
      [Assn.list pB (B.sort (· ≤ ·)), Assn.list pS (S.sort (· ≤ ·)),
       Assn.list pOut (subIndPrefix W B S st.1)]⟩ : SInv))
    (fun st => B.card - st.1)
    from (0, 0, 0) with st
  · rcases st with ⟨i, v0, pos0⟩; dsimp only at hinv hcond ⊢
    have hi_lt : i < B.card := by wr_omega
    have hi_len : i < (B.sort (· ≤ ·)).length := by wr_omega
    have hpB_i : pB + i < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
    have hpOut_i : pOut + i < 2 ^ ws := by wr_omega
    have hstep_split : ((B.card : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((B.card : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    have hlen_p : (subIndPrefix W B S i).length = W + 1 := subIndPrefix_length W B S i
    have hi_p : i < (subIndPrefix W B S i).length := by wr_omega
    sep_step -- v := mem[pB + i]
    sep_step from (S.sort (· ≤ ·), (B.sort (· ≤ ·))[i]'hi_len) -- idxOfP
    subst hpos
    sep_step -- if pos < kS
    · have hmem : (B.sort (· ≤ ·))[i]'hi_len ∈ S := by
        have hm : (B.sort (· ≤ ·))[i]'hi_len ∈ S.sort (· ≤ ·) :=
          List.idxOf_lt_length_iff.mp (by rw [hSlen]; exact hcond_1)
        exact (Finset.mem_sort _).mp hm
      have hset := subIndPrefix_set_succ (W := W) (S := S) hBW hi_lt
      simp only [hmem, ↓reduceIte] at hset
      sep_step -- mem[pOut + i] := 1
      rw [hset]
      sep_step -- i := i + 1
      rw [hSlen]; dsimp only [stepC] at *; wr_omega
    · have hnmem : (B.sort (· ≤ ·))[i]'hi_len ∉ S := fun h => by
        have hm : (B.sort (· ≤ ·))[i]'hi_len ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr h
        have hlt := List.idxOf_lt_length_iff.mpr hm
        rw [hSlen] at hlt; wr_omega
      have hset := subIndPrefix_set_succ (W := W) (S := S) hBW hi_lt
      simp only [hnmem, ↓reduceIte] at hset
      have hget0 : (subIndPrefix W B S i)[i]'(by wr_omega) = 0 := by simp [subIndPrefix]
      have hunch : subIndPrefix W B S i = subIndPrefix W B S (i + 1) := by
        rw [← hset, ← hget0, List.set_getElem_self]
      sep_step -- skip
      rw [hunch]
      sep_step -- i := i + 1
      rw [hSlen]; dsimp only [stepC] at *; wr_omega
  · rcases st with ⟨i, v0, pos0⟩; dsimp only at hinv hcond ⊢
    have hi_eq : i = B.card := by wr_omega
    subst hi_eq
    rw [subIndPrefix_full hBW]
    sep_step -- return 0

end ZetaSubInd

/-! ## Section 3: `zetaReadForb`, `zetaAddAdjCell`, `zetaAddAdjRow`, `zetaAddAdjMat` -/

section ZetaAddAdj

/-- Conditional indicator read: returns `mem[pForb + idx]` if `useForb == 1`, else `0` (`O(1)`). -/
wram_def zetaReadForb (pForb, useForb, idx) {
  if useForb == 1 {
    v := mem[pForb + idx]
    return v
  } else {
    return 0
  }
}

def zetaReadForbSpec (ws : ℕ) : Spec (List ℕ × Bool × ℕ) where
  pre := fun (forbList, useForb, idx) args =>
    ⨆ (pForb : ℕ),
      ⌜args = [pForb, if useForb then 1 else 0, idx] ∧
        (useForb = true → idx < forbList.length) ∧
        1 < 2 ^ ws⌝ *
      Assn.list pForb forbList
  post := fun (forbList, useForb, idx) args r =>
    ⨆ (pForb : ℕ),
      ⌜args = [pForb, if useForb then 1 else 0, idx] ∧
        r = if useForb then forbList.getD idx 0 else 0⌝ *
      Assn.list pForb forbList

theorem zetaReadForb_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some zetaReadForb) :
    Meets ws prog f ((zetaReadForbSpec ws).withCost fun _ _ => 30) := by
  sep_enter ⟨forbList, useForb, idx⟩ with hlt h1_ws
  sep_words
  sep_step -- if useForb == 1
  · have hu : useForb = true := by cases useForb <;> simp at hcond ⊢
    have hidx : idx < forbList.length := hlt hu
    have hp_end : pForb + forbList.length ≤ 2 ^ ws := hwords (List.ne_nil_of_length_pos (by wr_omega))
    have hget : forbList[idx]'hidx = forbList.getD idx 0 := (List.getD_eq_getElem _ _ hidx).symm
    sep_step -- v := mem[pForb + idx]
    simp only [hu, ↓reduceIte, hget]
    sep_step -- return v
  · have hu : useForb = false := by cases useForb <;> simp at hcond ⊢
    simp only [hu, Bool.false_eq_true, ↓reduceIte]
    sep_step -- return 0

/-- Single-cell projection step of `zetaAddAdjRow` (`O(kD + 1)`). -/
wram_def zetaAddAdjCell (idxOfP readForbP : ℕ)
    (pSrc, pAdjSrc, Msrc, pDst, kD, pAdjDst, Mdst, pForb, useForb, r, ia, fa, c) {
  if c == r {
    return 0
  }
  e := mem[pAdjSrc + r * Msrc + c]
  if e == 1 {
    uc := mem[pSrc + c]
    ib := idxOfP(pDst, kD, uc)
    if ib < kD {
      if ib == ia {
        return 0
      }
      fb := readForbP(pForb, useForb, ib)
      prod := fa * fb
      if prod == 0 {
        mem[pAdjDst + ia * Mdst + ib] := 1
      }
    }
  }
  return 0
}

def ZetaAddAdjPre (ws : ℕ) (Vsrc Vdst Forb : Finset ℕ) (Esrc : Finset (Sym2 ℕ))
    (Msrc Mdst : ℕ) (useForb : Bool) (forbList : List ℕ) (Rsrc : ℕ → ℕ → Bool) : Prop :=
  Vsrc.card ≤ Msrc ∧ Vdst.card ≤ Mdst ∧
  (∀ i < Vsrc.card, ∀ j < Vsrc.card, i ≠ j →
    (Rsrc i j = true ↔ s((Vsrc.sort (· ≤ ·)).getD i 0, (Vsrc.sort (· ≤ ·)).getD j 0) ∈ Esrc)) ∧
  (useForb = true → Vdst.card ≤ forbList.length ∧
    ∀ i < Vdst.card, forbList.getD i 0 = if (Vdst.sort (· ≤ ·)).getD i 0 ∈ Forb then 1 else 0) ∧
  Msrc * Msrc + Mdst * Mdst + forbList.length + 64 < 2 ^ ws

structure ZetaAddAdjCellIn where
  Vsrc : Finset ℕ
  Vdst : Finset ℕ
  Forb : Finset ℕ
  Esrc : Finset (Sym2 ℕ)
  Msrc : ℕ
  Mdst : ℕ
  useForb : Bool
  forbList : List ℕ
  Rsrc : ℕ → ℕ → Bool
  R0 : ℕ → ℕ → Bool
  r : ℕ
  ia : ℕ
  c : ℕ

def zetaAddAdjCellSpec (ws : ℕ) : Spec ZetaAddAdjCellIn where
  pre := fun d args =>
    ⨆ (pSrc : ℕ) (pAdjSrc : ℕ) (pDst : ℕ) (pAdjDst : ℕ) (pForb : ℕ),
      let fa := if d.useForb then d.forbList.getD d.ia 0 else 0
      ⌜args = [pSrc, pAdjSrc, d.Msrc, pDst, d.Vdst.card, pAdjDst, d.Mdst,
          pForb, if d.useForb then 1 else 0, d.r, d.ia, fa, d.c] ∧
        d.r < d.Vsrc.card ∧ d.c < d.Vsrc.card ∧ d.ia < d.Vdst.card ∧
        (d.Vdst.sort (· ≤ ·)).getD d.ia 0 = (d.Vsrc.sort (· ≤ ·)).getD d.r 0 ∧
        ZetaAddAdjPre ws d.Vsrc d.Vdst d.Forb d.Esrc d.Msrc d.Mdst d.useForb d.forbList d.Rsrc ∧
        (∀ i < d.Mdst, ∀ j < d.Mdst,
          d.R0 i j = addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r 0 i j)⌝ *
      Assn.list pSrc (d.Vsrc.sort (· ≤ ·)) *
      Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc) *
      Assn.list pDst (d.Vdst.sort (· ≤ ·)) *
      Assn.list pAdjDst (encodeBoolMat d.Mdst d.R0) *
      Assn.list pForb d.forbList
  post := fun d args _ =>
    ⨆ (pSrc : ℕ) (pAdjSrc : ℕ) (pDst : ℕ) (pAdjDst : ℕ) (pForb : ℕ),
      let fa := if d.useForb then d.forbList.getD d.ia 0 else 0
      ⌜args = [pSrc, pAdjSrc, d.Msrc, pDst, d.Vdst.card, pAdjDst, d.Mdst,
          pForb, if d.useForb then 1 else 0, d.r, d.ia, fa, d.c]⌝ *
      Assn.list pSrc (d.Vsrc.sort (· ≤ ·)) *
      Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc) *
      Assn.list pDst (d.Vdst.sort (· ≤ ·)) *
      Assn.list pAdjDst (encodeBoolMat d.Mdst (fun i j =>
        d.R0 i j || decide (d.c ≠ d.r ∧
          i = d.ia ∧ j < d.Vdst.card ∧ j ≠ d.ia ∧
          (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
          s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
          (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
            (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb))))) *
      Assn.list pForb d.forbList

theorem zetaAddAdjCell_meets {ws : ℕ} {prog : Program} {f idxOfP readForbP : ℕ} {Kidx : ℕ}
    (hf : prog.procs[f]? = some (zetaAddAdjCell idxOfP readForbP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Kidx * (xs.length + 1)))
    (hrf : Meets ws prog readForbP ((zetaReadForbSpec ws).withCost fun _ _ => 30)) :
    Meets ws prog f ((zetaAddAdjCellSpec ws).withCost fun d _ => Kidx * (d.Vdst.card + 1) + 120) := by
  sep_enter d with hr hc hia hri hpre _
  rcases hpre with ⟨hSM, hDM, hRsrc, hForb, hws⟩
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hSlen : (d.Vsrc.sort (· ≤ ·)).length = d.Vsrc.card := Finset.length_sort _
  have hDlen : (d.Vdst.sort (· ≤ ·)).length = d.Vdst.card := Finset.length_sort _
  have hMsrc_pos : 0 < d.Msrc := by wr_omega
  have hMdst_pos : 0 < d.Mdst := by wr_omega
  have hrM_lt : d.r * d.Msrc + d.c < d.Msrc * d.Msrc := by
    have : (d.r + 1) * d.Msrc ≤ d.Msrc * d.Msrc := Nat.mul_le_mul_right _ (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  have hiaM_le : d.ia * d.Mdst + d.Mdst ≤ d.Mdst * d.Mdst := by
    have : (d.ia + 1) * d.Mdst ≤ d.Mdst * d.Mdst := Nat.mul_le_mul_right _ (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hpSrc_end : pSrc + d.Vsrc.card ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpAdjS_end : pAdjSrc + d.Msrc * d.Msrc ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [encodeBoolMat_length]; exact Nat.mul_pos hMsrc_pos hMsrc_pos))
    rw [encodeBoolMat_length] at this; exact this
  have hpAdjD_end : pAdjDst + d.Mdst * d.Mdst ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [encodeBoolMat_length]; exact Nat.mul_pos hMdst_pos hMdst_pos))
    rw [encodeBoolMat_length] at this; exact this
  have hno_chg : ∀ (hno : ¬ (d.c ≠ d.r ∧
      ∃ j < d.Vdst.card, j ≠ d.ia ∧
        (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
        s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
        (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
          (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb)))),
      encodeBoolMat d.Mdst d.R0 = encodeBoolMat d.Mdst (fun i j =>
        d.R0 i j || decide (d.c ≠ d.r ∧
          i = d.ia ∧ j < d.Vdst.card ∧ j ≠ d.ia ∧
          (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
          s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
          (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
            (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb)))) := fun hno =>
    encodeBoolMat_congr fun i _ j _ => by
      have hf : ¬ (d.c ≠ d.r ∧ i = d.ia ∧ j < d.Vdst.card ∧ j ≠ d.ia ∧
          (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
          s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
          (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
            (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb))) := fun ⟨a, _, b, c1, c2, c3, c4⟩ =>
        hno ⟨a, j, b, c1, c2, c3, c4⟩
      simp only [hf, decide_false, Bool.or_false]
  sep_step -- if c == r
  · have hno : ¬ (d.c ≠ d.r ∧ ∃ j < d.Vdst.card, j ≠ d.ia ∧
        (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
        s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
        (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
          (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb))) := fun ⟨hne, _⟩ => hne hcond
    rw [hno_chg hno]
    sep_step -- return 0
  · sep_step -- skip
    have hcr : d.c ≠ d.r := hcond
    have hlen_S : (encodeBoolMat d.Msrc d.Rsrc).length = d.Msrc * d.Msrc := encodeBoolMat_length _ _
    have he_val : (encodeBoolMat d.Msrc d.Rsrc)[d.r * d.Msrc + d.c]'(by rw [hlen_S]; exact hrM_lt) =
        if d.Rsrc d.r d.c then 1 else 0 := encodeBoolMat_getElem (by wr_omega) (by wr_omega) d.Rsrc
    sep_step -- e := mem[pAdjSrc + r * Msrc + c]
    sep_step -- seq
    sep_step -- if e == 1
    · have hR_true : d.Rsrc d.r d.c = true := by
        rw [he, he_val] at hcond_1; cases h : d.Rsrc d.r d.c <;> simp [h] at hcond_1; rfl
      have hedge : s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc :=
        (hRsrc d.r hr d.c hc hcr.symm).mp hR_true
      have hc_len : d.c < (d.Vsrc.sort (· ≤ ·)).length := by wr_omega
      have hMdst_le : d.Mdst ≤ d.Mdst * d.Mdst := Nat.le_mul_self d.Mdst
      have hD2_ws : (d.Vdst.sort (· ≤ ·)).length + 2 < 2 ^ ws := by wr_omega
      sep_step -- uc := mem[pSrc + c]
      sep_step -- seq_assoc
      sep_step from (d.Vdst.sort (· ≤ ·), (d.Vsrc.sort (· ≤ ·))[d.c]'hc_len) -- idxOfP
      subst hib
      have hcr_idx : Kidx * ((d.Vdst.sort (· ≤ ·)).length + 1) = Kidx * (d.Vdst.card + 1) := by rw [hDlen]
      sep_step -- if ib < kD
      · wr_set ib := (d.Vdst.sort (· ≤ ·)).idxOf ((d.Vsrc.sort (· ≤ ·))[d.c]'hc_len)
        have hib_lt : ib < d.Vdst.card := by simpa [ib] using hcond_2
        have hib_len : ib < (d.Vdst.sort (· ≤ ·)).length := by wr_omega
        have hcj : (d.Vdst.sort (· ≤ ·)).getD ib 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 := by
          rw [List.getD_eq_getElem _ _ hib_len, List.getD_eq_getElem _ _ hc_len]
          exact List.getElem_idxOf hib_len
        have hib_forb : d.useForb = true → ib < d.forbList.length := fun h => by
          have := (hForb h).1; wr_omega
        sep_step -- seq_assoc
        sep_step -- if ib == ia
        · have hno : ¬ (d.c ≠ d.r ∧ ∃ j < d.Vdst.card, j ≠ d.ia ∧
              (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
              s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
              (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
                (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb))) := by
            rintro ⟨_, j, hj, hjne, hgj, _, _⟩
            have hj_eq : j = ib := by
              have h := hgj.trans hcj.symm
              rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hib_len] at h
              exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h
            exact hjne (hj_eq.trans (by simpa [ib] using hcond_3))
          rw [hno_chg hno]
          sep_step -- return 0
        · sep_step -- skip
          have hib_ne : ib ≠ d.ia := by simpa [ib] using hcond_3
          sep_step -- seq_assoc
          sep_step from (d.forbList, d.useForb, ib) -- readForbP
          subst hfb
          have hfa_le : (if d.useForb then d.forbList.getD d.ia 0 else 0) ≤ 1 := by
            cases hu : d.useForb
            · simp
            · simp only [↓reduceIte]; rw [(hForb hu).2 d.ia hia]; split_ifs <;> wr_omega
          have hfb_le : (if d.useForb then d.forbList.getD ib 0 else 0) ≤ 1 := by
            cases hu : d.useForb
            · simp
            · simp only [↓reduceIte]; rw [(hForb hu).2 ib hib_lt]; split_ifs <;> wr_omega
          have hprod_ws : (if d.useForb then d.forbList.getD d.ia 0 else 0) *
              (if d.useForb then d.forbList.getD ib 0 else 0) < 2 ^ ws := by
            have : (if d.useForb then d.forbList.getD d.ia 0 else 0) *
                (if d.useForb then d.forbList.getD ib 0 else 0) ≤ 1 * 1 := Nat.mul_le_mul hfa_le hfb_le
            wr_omega
          sep_step -- seq
          sep_step -- prod := fa * fb
          subst hprod
          sep_step -- if prod == 0
          · have hfb_ok : d.useForb = false ∨
                ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧ (d.Vdst.sort (· ≤ ·)).getD ib 0 ∈ d.Forb) := by
              cases hu : d.useForb
              · exact Or.inl rfl
              · right; rintro ⟨haF, hbF⟩
                simp only [hu, ↓reduceIte, (hForb hu).2 d.ia hia, (hForb hu).2 ib hib_lt, haF, hbF] at hcond_4
                wr_omega
            have hset_eq : (encodeBoolMat d.Mdst d.R0).set (d.ia * d.Mdst + ib) 1 =
                encodeBoolMat d.Mdst (fun i j =>
                  d.R0 i j || decide (d.c ≠ d.r ∧
                    i = d.ia ∧ j < d.Vdst.card ∧ j ≠ d.ia ∧
                    (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
                    s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
                    (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
                      (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb)))) := by
              rw [show (1 : ℕ) = if true then 1 else 0 from rfl, encodeBoolMat_set (by wr_omega) (by wr_omega)]
              refine encodeBoolMat_congr fun i _ j _ => ?_
              by_cases hij : i = d.ia ∧ j = ib
              · rcases hij with ⟨rfl, rfl⟩
                have hdec : decide (d.c ≠ d.r ∧ d.ia = d.ia ∧ ib < d.Vdst.card ∧ ib ≠ d.ia ∧
                    (d.Vdst.sort (· ≤ ·)).getD ib 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
                    s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
                    (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
                      (d.Vdst.sort (· ≤ ·)).getD ib 0 ∈ d.Forb))) = true :=
                  decide_eq_true ⟨hcr, rfl, hib_lt, hib_ne, hcj, hedge, hfb_ok⟩
                rw [hdec, Bool.or_true]; simp only [and_self, ↓reduceIte]
              · simp only [hij, ↓reduceIte]
                have hf : ¬ (d.c ≠ d.r ∧ i = d.ia ∧ j < d.Vdst.card ∧ j ≠ d.ia ∧
                    (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
                    s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
                    (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
                      (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb))) := by
                  rintro ⟨_, rfl, hj, _, hgj, _, _⟩
                  have hj_eq : j = ib := by
                    have h := hgj.trans hcj.symm
                    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hib_len] at h
                    exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h
                  exact hij ⟨rfl, hj_eq⟩
                simp only [hf, decide_false, Bool.or_false]
            have hlen_D : (encodeBoolMat d.Mdst d.R0).length = d.Mdst * d.Mdst := encodeBoolMat_length _ _
            sep_step -- mem[pAdjDst + ia * Mdst + ib] := 1
            rw [hset_eq]
            sep_step -- return 0
          · have hno : ¬ (d.c ≠ d.r ∧ ∃ j < d.Vdst.card, j ≠ d.ia ∧
                (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
                s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
                (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
                  (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb))) := by
              rintro ⟨_, j, hj, _, hgj, _, hok⟩
              have hj_eq : j = ib := by
                have h := hgj.trans hcj.symm
                rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hib_len] at h
                exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h
              subst hj_eq
              cases hu : d.useForb
              · simp [hu] at hcond_4
              · rcases hok with hf | hnot
                · simp [hu] at hf
                · simp only [hu, ↓reduceIte, (hForb hu).2 d.ia hia, (hForb hu).2 ib hib_lt] at hcond_4
                  by_cases haF : (d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb
                  · by_cases hbF : (d.Vdst.sort (· ≤ ·)).getD ib 0 ∈ d.Forb
                    · exact hnot ⟨haF, hbF⟩
                    · simp only [hbF, ↓reduceIte, mul_zero] at hcond_4; exact hcond_4 rfl
                  · simp only [haF, ↓reduceIte, zero_mul] at hcond_4; exact hcond_4 rfl
            sep_step -- skip
            rw [hno_chg hno]
            sep_step -- return 0
      · have hno : ¬ (d.c ≠ d.r ∧ ∃ j < d.Vdst.card, j ≠ d.ia ∧
            (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
            s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
            (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
              (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb))) := by
          rintro ⟨_, j, hj, _, hgj, _, _⟩
          have hmem : (d.Vsrc.sort (· ≤ ·))[d.c]'hc_len ∈ d.Vdst.sort (· ≤ ·) := by
            rw [← List.getD_eq_getElem _ _ hc_len, ← hgj, List.getD_eq_getElem _ _ (by wr_omega)]
            exact List.getElem_mem _
          have := List.idxOf_lt_length_iff.mpr hmem; rw [hDlen] at this; wr_omega
        sep_step -- skip
        rw [hno_chg hno]
        sep_step -- return 0
    · have hno : ¬ (d.c ≠ d.r ∧ ∃ j < d.Vdst.card, j ≠ d.ia ∧
          (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD d.c 0 ∧
          s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD d.c 0) ∈ d.Esrc ∧
          (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD d.ia 0 ∈ d.Forb ∧
            (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb))) := by
        rintro ⟨_, _, _, _, _, he_mem, _⟩
        have htr := (hRsrc d.r hr d.c hc hcr.symm).mpr he_mem
        rw [he, he_val, htr] at hcond_1; simp at hcond_1
      sep_step -- skip
      rw [hno_chg hno]
      sep_step -- return 0

/-- Row loop of `zetaAddAdjMat` (`O(kS * (kD + 1) + 1)`). -/
wram_def zetaAddAdjRow (idxOfP readForbP cellP : ℕ)
    (pSrc, kS, pAdjSrc, Msrc, pDst, kD, pAdjDst, Mdst, pForb, useForb, r) {
  ur := mem[pSrc + r]
  ia := idxOfP(pDst, kD, ur)
  if ia < kD {
    fa := readForbP(pForb, useForb, ia)
    c := 0
    while c < kS {
      _x := cellP(pSrc, pAdjSrc, Msrc, pDst, kD, pAdjDst, Mdst, pForb, useForb, r, ia, fa, c)
      c := c + 1
    }
  }
  return 0
}

structure ZetaAddAdjRowIn where
  Vsrc : Finset ℕ
  Vdst : Finset ℕ
  Forb : Finset ℕ
  Esrc : Finset (Sym2 ℕ)
  Msrc : ℕ
  Mdst : ℕ
  useForb : Bool
  forbList : List ℕ
  Rsrc : ℕ → ℕ → Bool
  R0 : ℕ → ℕ → Bool
  r : ℕ

def zetaAddAdjRowSpec (ws : ℕ) : Spec ZetaAddAdjRowIn where
  pre := fun d args =>
    ⨆ (pSrc : ℕ) (pAdjSrc : ℕ) (pDst : ℕ) (pAdjDst : ℕ) (pForb : ℕ),
      ⌜args = [pSrc, d.Vsrc.card, pAdjSrc, d.Msrc, pDst, d.Vdst.card, pAdjDst, d.Mdst,
          pForb, if d.useForb then 1 else 0, d.r] ∧
        d.r < d.Vsrc.card ∧
        ZetaAddAdjPre ws d.Vsrc d.Vdst d.Forb d.Esrc d.Msrc d.Mdst d.useForb d.forbList d.Rsrc⌝ *
      Assn.list pSrc (d.Vsrc.sort (· ≤ ·)) *
      Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc) *
      Assn.list pDst (d.Vdst.sort (· ≤ ·)) *
      Assn.list pAdjDst (encodeBoolMat d.Mdst d.R0) *
      Assn.list pForb d.forbList
  post := fun d args _ =>
    ⨆ (pSrc : ℕ) (pAdjSrc : ℕ) (pDst : ℕ) (pAdjDst : ℕ) (pForb : ℕ),
      ⌜args = [pSrc, d.Vsrc.card, pAdjSrc, d.Msrc, pDst, d.Vdst.card, pAdjDst, d.Mdst,
          pForb, if d.useForb then 1 else 0, d.r]⌝ *
      Assn.list pSrc (d.Vsrc.sort (· ≤ ·)) *
      Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc) *
      Assn.list pDst (d.Vdst.sort (· ≤ ·)) *
      Assn.list pAdjDst (encodeBoolMat d.Mdst
        (addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r d.Vsrc.card)) *
      Assn.list pForb d.forbList

private lemma addAdjRowRel_no_ia {d : ZetaAddAdjRowIn}
    (hnot : (d.Vsrc.sort (· ≤ ·)).getD d.r 0 ∉ d.Vdst.sort (· ≤ ·)) (i j : ℕ) :
    addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r d.Vsrc.card i j = d.R0 i j := by
  unfold addAdjRowRel; dsimp only
  suffices h : ¬ ∃ col < d.Vsrc.card, col ≠ d.r ∧
      d.r < (d.Vsrc.sort (· ≤ ·)).length ∧ col < (d.Vsrc.sort (· ≤ ·)).length ∧
      i < (d.Vdst.sort (· ≤ ·)).length ∧ j < (d.Vdst.sort (· ≤ ·)).length ∧ i ≠ j ∧
      (d.Vdst.sort (· ≤ ·)).getD i 0 = (d.Vsrc.sort (· ≤ ·)).getD d.r 0 ∧
      (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD col 0 ∧
      s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD col 0) ∈ d.Esrc ∧
      (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD i 0 ∈ d.Forb ∧
        (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb)) by
    simp only [h, decide_false, Bool.or_false]
  rintro ⟨_, _, _, _, _, hi, _, _, hri, _, _, _⟩
  apply hnot; rw [← hri, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

private lemma addAdjRowRel_step_cell {d : ZetaAddAdjRowIn} {ia c : ℕ}
    (hr : d.r < d.Vsrc.card) (hc : c < d.Vsrc.card) (hia : ia < d.Vdst.card)
    (hri : (d.Vdst.sort (· ≤ ·)).getD ia 0 = (d.Vsrc.sort (· ≤ ·)).getD d.r 0)
    (i j : ℕ) :
    (addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r c i j ||
      decide (c ≠ d.r ∧ i = ia ∧ j < d.Vdst.card ∧ j ≠ ia ∧
        (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD c 0 ∧
        s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD c 0) ∈ d.Esrc ∧
        (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD ia 0 ∈ d.Forb ∧
          (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb)))) =
      addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r (c + 1) i j := by
  simp only [addAdjRowRel, Bool.or_assoc, Finset.length_sort]
  congr 1; rw [← Bool.decide_or, decide_eq_decide]
  constructor
  · rintro (⟨col, hcol, rest⟩ | ⟨hcr, rfl, hj, hjne, hgj, he, hfb⟩)
    · exact ⟨col, by wr_omega, rest⟩
    · exact ⟨c, by wr_omega, hcr, hr, hc, hia, hj, hjne.symm, hri, hgj, he, hfb⟩
  · rintro ⟨col, hcol, hcr, _, _, hi, hj, hne, hri', hgj, he, hfb⟩
    by_cases heq : col = c
    · subst heq
      have hi_eq : i = ia := by
        have h := hri'.trans hri.symm
        rw [List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; exact hi),
            List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; exact hia)] at h
        exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h
      subst hi_eq
      exact Or.inr ⟨hcr, rfl, hj, hne.symm, hgj, he, hfb⟩
    · exact Or.inl ⟨col, by wr_omega, hcr, hr, by wr_omega, hi, hj, hne, hri', hgj, he, hfb⟩

theorem zetaAddAdjRow_meets {ws : ℕ} {prog : Program} {f idxOfP readForbP cellP : ℕ} {Kidx : ℕ}
    (hf : prog.procs[f]? = some (zetaAddAdjRow idxOfP readForbP cellP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Kidx * (xs.length + 1)))
    (hrf : Meets ws prog readForbP ((zetaReadForbSpec ws).withCost fun _ _ => 30))
    (hcell : Meets ws prog cellP ((zetaAddAdjCellSpec ws).withCost fun d _ => Kidx * (d.Vdst.card + 1) + 120)) :
    Meets ws prog f ((zetaAddAdjRowSpec ws).withCost fun d _ =>
      (d.Vsrc.card + 1) * (Kidx * (d.Vdst.card + 1) + 170) + 120) := by
  sep_enter d with hr hpre
  have ⟨hSM, hDM, hRsrc, hForb, hws⟩ := hpre
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hSlen : (d.Vsrc.sort (· ≤ ·)).length = d.Vsrc.card := Finset.length_sort _
  have hDlen : (d.Vdst.sort (· ≤ ·)).length = d.Vdst.card := Finset.length_sort _
  have hpSrc_end : pSrc + d.Vsrc.card ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hr_len : d.r < (d.Vsrc.sort (· ≤ ·)).length := by wr_omega
  have hMdst_le : d.Mdst ≤ d.Mdst * d.Mdst := Nat.le_mul_self d.Mdst
  have hD2_ws : (d.Vdst.sort (· ≤ ·)).length + 2 < 2 ^ ws := by wr_omega
  sep_step -- ur := mem[pSrc + r]
  sep_step from (d.Vdst.sort (· ≤ ·), (d.Vsrc.sort (· ≤ ·))[d.r]'hr_len) -- idxOfP
  sep_step -- seq
  sep_step -- if ia < kD
  · subst hia
    wr_set ia := (d.Vdst.sort (· ≤ ·)).idxOf ((d.Vsrc.sort (· ≤ ·))[d.r]'hr_len)
    have hia_lt : ia < d.Vdst.card := hcond
    have hia_len : ia < (d.Vdst.sort (· ≤ ·)).length := by wr_omega
    have hri : (d.Vdst.sort (· ≤ ·)).getD ia 0 = (d.Vsrc.sort (· ≤ ·)).getD d.r 0 := by
      rw [List.getD_eq_getElem _ _ hia_len, List.getD_eq_getElem _ _ hr_len]
      exact List.getElem_idxOf hia_len
    have hia_forb : d.useForb = true → ia < d.forbList.length := fun h => by
      have := (hForb h).1; wr_omega
    sep_step from (d.forbList, d.useForb, ia) -- readForbP
    wr_set fa := if d.useForb then d.forbList.getD ia 0 else 0
    have hR0_eq : encodeBoolMat d.Mdst d.R0 =
        encodeBoolMat d.Mdst (addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r 0) :=
      encodeBoolMat_congr fun i _ j _ => by simp [addAdjRowRel]
    sep_apply (show Assn.list pAdjDst (encodeBoolMat d.Mdst d.R0) =
      Assn.list pAdjDst (encodeBoolMat d.Mdst (addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r 0)) from
      congrArg _ hR0_eq)
    sep_step -- c := 0
    sep_step -- seq_assoc
    wr_set stepC := Kidx * (d.Vdst.card + 1) + 170
    have h1_step_z : (((d.Vsrc.card + 1) * stepC : ℕ) : ℤ) =
        ((d.Vsrc.card : ℤ) - ((0 : ℕ) : ℤ)) * (stepC : ℤ) + ((Kidx * (d.Vdst.card + 1) : ℕ) : ℤ) + 170 := by
      dsimp only [stepC]; push_cast; ring
    rw [hDlen]
    sep_while (fun st : ℕ × ℕ =>
      (⟨[pSrc, d.Vsrc.card, pAdjSrc, d.Msrc, pDst, d.Vdst.card, pAdjDst, d.Mdst,
          pForb, if d.useForb then 1 else 0, d.r, (d.Vsrc.sort (· ≤ ·))[d.r]'hr_len, ia, fa, st.1, st.2],
        st.1 ≤ d.Vsrc.card,
        (d.Vsrc.card - st.1) * stepC + 16,
        [Assn.list pSrc (d.Vsrc.sort (· ≤ ·)), Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc),
         Assn.list pDst (d.Vdst.sort (· ≤ ·)),
         Assn.list pAdjDst (encodeBoolMat d.Mdst
           (addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r st.1)),
         Assn.list pForb d.forbList]⟩ : SInv))
      (fun st => d.Vsrc.card - st.1)
      from (0, 0) with st
    · rcases st with ⟨c, x0⟩; dsimp only at hinv hcond_1 ⊢
      have hc_lt : c < d.Vsrc.card := by wr_omega
      have hstep_split : ((d.Vsrc.card : ℤ) - (c : ℤ)) * (stepC : ℤ) =
          ((d.Vsrc.card : ℤ) - ((c + 1 : ℕ) : ℤ)) * (stepC : ℤ) +
          ((Kidx * (d.Vdst.card + 1) + 120 : ℕ) : ℤ) + 50 := by
        dsimp only [stepC]; push_cast; ring
      have hzero_id : ∀ i < d.Mdst, ∀ j < d.Mdst,
          addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r c i j =
          addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb
            (addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r c) d.r 0 i j := by
        intro i _ j _; simp [addAdjRowRel]
      sep_step from (⟨d.Vsrc, d.Vdst, d.Forb, d.Esrc, d.Msrc, d.Mdst, d.useForb, d.forbList,
        d.Rsrc, addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r c, d.r, ia, c⟩ : ZetaAddAdjCellIn)
      have hstep_eq : encodeBoolMat d.Mdst (fun i j =>
          addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r c i j ||
          decide (c ≠ d.r ∧ i = ia ∧ j < d.Vdst.card ∧ j ≠ ia ∧
            (d.Vdst.sort (· ≤ ·)).getD j 0 = (d.Vsrc.sort (· ≤ ·)).getD c 0 ∧
            s((d.Vsrc.sort (· ≤ ·)).getD d.r 0, (d.Vsrc.sort (· ≤ ·)).getD c 0) ∈ d.Esrc ∧
            (d.useForb = false ∨ ¬ ((d.Vdst.sort (· ≤ ·)).getD ia 0 ∈ d.Forb ∧
              (d.Vdst.sort (· ≤ ·)).getD j 0 ∈ d.Forb)))) =
          encodeBoolMat d.Mdst (addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r (c + 1)) :=
        encodeBoolMat_congr fun i _ j _ => addAdjRowRel_step_cell hr hc_lt hia_lt hri i j
      rw [hstep_eq]
      sep_step -- c := c + 1
    · rcases st with ⟨c, x0⟩; dsimp only at hinv hcond_1 ⊢
      have hc_eq : c = d.Vsrc.card := by wr_omega
      subst hc_eq
      sep_step -- return 0
  · have hnot : (d.Vsrc.sort (· ≤ ·)).getD d.r 0 ∉ d.Vdst.sort (· ≤ ·) := by
      rw [List.getD_eq_getElem _ _ hr_len]
      intro hm; have := List.idxOf_lt_length_iff.mpr hm; rw [hDlen] at this; wr_omega
    have hcongr : encodeBoolMat d.Mdst d.R0 =
        encodeBoolMat d.Mdst (addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r d.Vsrc.card) :=
      encodeBoolMat_congr fun i _ j _ => (addAdjRowRel_no_ia hnot i j).symm
    sep_step -- skip
    sep_apply (show Assn.list pAdjDst (encodeBoolMat d.Mdst d.R0) =
      Assn.list pAdjDst (encodeBoolMat d.Mdst
        (addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.r d.Vsrc.card)) from congrArg _ hcongr)
    sep_step -- return 0
    have h1 : Kidx * (d.Vdst.card + 1) + 170 ≤ (d.Vsrc.card + 1) * (Kidx * (d.Vdst.card + 1) + 170) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [hDlen]; wr_omega

/-- Full matrix projection loop (`O(kS * (kS + 1) * (kD + 1) + 1)`). -/
wram_def zetaAddAdjMat (rowP : ℕ)
    (pSrc, kS, pAdjSrc, Msrc, pDst, kD, pAdjDst, Mdst, pForb, useForb) {
  r := 0
  while r < kS {
    _x := rowP(pSrc, kS, pAdjSrc, Msrc, pDst, kD, pAdjDst, Mdst, pForb, useForb, r)
    r := r + 1
  }
  return 0
}

structure ZetaAddAdjMatIn where
  Vsrc : Finset ℕ
  Vdst : Finset ℕ
  Forb : Finset ℕ
  Esrc : Finset (Sym2 ℕ)
  Msrc : ℕ
  Mdst : ℕ
  useForb : Bool
  forbList : List ℕ
  Rsrc : ℕ → ℕ → Bool
  R0 : ℕ → ℕ → Bool

def zetaAddAdjMatSpec (ws : ℕ) : Spec ZetaAddAdjMatIn where
  pre := fun d args =>
    ⨆ (pSrc : ℕ) (pAdjSrc : ℕ) (pDst : ℕ) (pAdjDst : ℕ) (pForb : ℕ),
      ⌜args = [pSrc, d.Vsrc.card, pAdjSrc, d.Msrc, pDst, d.Vdst.card, pAdjDst, d.Mdst,
          pForb, if d.useForb then 1 else 0] ∧
        ZetaAddAdjPre ws d.Vsrc d.Vdst d.Forb d.Esrc d.Msrc d.Mdst d.useForb d.forbList d.Rsrc⌝ *
      Assn.list pSrc (d.Vsrc.sort (· ≤ ·)) *
      Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc) *
      Assn.list pDst (d.Vdst.sort (· ≤ ·)) *
      Assn.list pAdjDst (encodeBoolMat d.Mdst d.R0) *
      Assn.list pForb d.forbList
  post := fun d args _ =>
    ⨆ (pSrc : ℕ) (pAdjSrc : ℕ) (pDst : ℕ) (pAdjDst : ℕ) (pForb : ℕ),
      ⌜args = [pSrc, d.Vsrc.card, pAdjSrc, d.Msrc, pDst, d.Vdst.card, pAdjDst, d.Mdst,
          pForb, if d.useForb then 1 else 0]⌝ *
      Assn.list pSrc (d.Vsrc.sort (· ≤ ·)) *
      Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc) *
      Assn.list pDst (d.Vdst.sort (· ≤ ·)) *
      Assn.list pAdjDst (encodeBoolMat d.Mdst
        (addAdjMatRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 d.Vsrc.card)) *
      Assn.list pForb d.forbList

theorem zetaAddAdjMat_meets {ws : ℕ} {prog : Program} {f rowP : ℕ} {Kidx : ℕ}
    (hf : prog.procs[f]? = some (zetaAddAdjMat rowP))
    (hrow : Meets ws prog rowP ((zetaAddAdjRowSpec ws).withCost fun d _ =>
      (d.Vsrc.card + 1) * (Kidx * (d.Vdst.card + 1) + 170) + 120)) :
    Meets ws prog f ((zetaAddAdjMatSpec ws).withCost fun d _ =>
      d.Vsrc.card * ((d.Vsrc.card + 1) * (Kidx * (d.Vdst.card + 1) + 170) + 170) + 40) := by
  sep_enter d with hpre
  sep_words
  have h1_ws : 1 < 2 ^ ws := by rcases hpre with ⟨_, _, _, _, hws⟩; wr_omega
  sep_apply (show Assn.list pAdjDst (encodeBoolMat d.Mdst d.R0) =
    Assn.list pAdjDst (encodeBoolMat d.Mdst (addAdjMatRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 0)) from by
    rw [addAdjMatRel_zero])
  sep_step -- r := 0
  wr_set stepC := (d.Vsrc.card + 1) * (Kidx * (d.Vdst.card + 1) + 170) + 170
  sep_while (fun st : ℕ × ℕ =>
    (⟨[pSrc, d.Vsrc.card, pAdjSrc, d.Msrc, pDst, d.Vdst.card, pAdjDst, d.Mdst,
        pForb, if d.useForb then 1 else 0, st.1, st.2],
      st.1 ≤ d.Vsrc.card,
      (d.Vsrc.card - st.1) * stepC + 16,
      [Assn.list pSrc (d.Vsrc.sort (· ≤ ·)), Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc),
       Assn.list pDst (d.Vdst.sort (· ≤ ·)),
       Assn.list pAdjDst (encodeBoolMat d.Mdst
         (addAdjMatRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 st.1)),
       Assn.list pForb d.forbList]⟩ : SInv))
    (fun st => d.Vsrc.card - st.1)
    from (0, 0) with st
  · rcases st with ⟨r, x0⟩; dsimp only at hinv hcond ⊢
    have hr_lt : r < d.Vsrc.card := by wr_omega
    have hstep_split : ((d.Vsrc.card : ℤ) - (r : ℤ)) * (stepC : ℤ) =
        ((d.Vsrc.card : ℤ) - ((r + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    have hcr_r : ((d.Vsrc.card + 1) * (Kidx * (d.Vdst.card + 1) + 170) + 120) + 50 = stepC := rfl
    sep_step from (⟨d.Vsrc, d.Vdst, d.Forb, d.Esrc, d.Msrc, d.Mdst, d.useForb, d.forbList,
      d.Rsrc, addAdjMatRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 r, r⟩ : ZetaAddAdjRowIn)
    sep_apply (show Assn.list pAdjDst (encodeBoolMat d.Mdst (addAdjRowRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb
        (addAdjMatRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 r) r d.Vsrc.card)) =
      Assn.list pAdjDst (encodeBoolMat d.Mdst (addAdjMatRel d.Vsrc d.Vdst d.Forb d.Esrc d.useForb d.R0 (r + 1))) from by
      rw [addAdjMatRel_succ])
    sep_step -- r := r + 1
  · rcases st with ⟨r, x0⟩; dsimp only at hinv hcond ⊢
    have hr_eq : r = d.Vsrc.card := by wr_omega
    subst hr_eq
    sep_step -- return 0

end ZetaAddAdj

/-! ## Section 4: `zetaInsertBatch` & `zetaFindBKState` -/

section ZetaBatchAndFind

/-- Loops over `lenQ` BK states at `pQOut`, assembling `[s, d] ++ W_mat ++ q_r` in `pCand` and
inserting into `pTab` via `zetaInsert`, returning the new table length. -/
wram_def zetaInsertBatch (copyP insP : ℕ)
    (pTab, len0, s, dh, dl, pW, pQOut, lenQ, tw, W, ell, qWords, pCand, pScrIns) {
  wWords := (ell + 1) * (ell + 1)
  mem[pCand] := s
  mem[pCand + 1] := dh
  mem[pCand + 2] := dl
  _c1 := copyP(pW, pCand + 3, wWords)
  pCandQ := pCand + 3 + wWords
  len := len0
  r := 0
  while r < lenQ {
    _c2 := copyP(pQOut + r * qWords, pCandQ, qWords)
    len := insP(pTab, len, pCand, tw, W, ell, pScrIns)
    r := r + 1
  }
  return len
}

structure ZetaInsertBatchIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  adh : Finset ℕ
  cap : ℕ
  es0 : List (ZetaEntry tw W)
  s : ℕ
  dVal : ℕ
  W_e : Finset (Sym2 ℕ)
  qs : List (BKState tw W)
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaInsertBatchSpec (ws : ℕ) : Spec ZetaInsertBatchIn where
  pre := fun d args =>
    ⨆ (pTab : ℕ) (pW : ℕ) (pQOut : ℕ) (pCand : ℕ) (pScrIns : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let qW := bkStateWords d.tw d.W
      ⌜args =
          [pTab, d.es0.length, d.s, d.dVal / d.L, d.dVal % d.L, pW, pQOut, d.qs.length, d.tw, d.W,
          d.ell, qW, pCand, pScrIns] ∧
        d.adh.card ≤ d.ell + 1 ∧
        (∀ e ∈ d.es0, e.2.2.1 ⊆ pairFinset d.adh) ∧
        d.W_e ⊆ pairFinset d.adh ∧
        d.es0.length ≤ d.cap ∧
        (∀ i ≤ d.qs.length, (zetaInsertBatchModel d.s d.dVal d.W_e d.es0 (d.qs.take i)).length ≤ d.cap) ∧
        d.cap * Z + d.qs.length * qW + Z + zetaInsScrWords d.tw d.W + 128 < 2 ^ ws⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.adh d.es0) *
      Assn.block (pTab + d.es0.length * Z) ((d.cap - d.es0.length) * Z) *
      Assn.list pW (encodeClAdj (d.ell + 1) ⟨d.adh, d.W_e⟩) *
      Assn.list pQOut (encodeBKStateList d.tw d.W d.qs) *
      Assn.block pCand Z *
      Assn.block pScrIns (zetaInsScrWords d.tw d.W)
  post := fun d args newLen =>
    ⨆ (pTab : ℕ) (pW : ℕ) (pQOut : ℕ) (pCand : ℕ) (pScrIns : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let qW := bkStateWords d.tw d.W
      let esF := zetaInsertBatchModel d.s d.dVal d.W_e d.es0 d.qs
      ⌜args =
          [pTab, d.es0.length, d.s, d.dVal / d.L, d.dVal % d.L, pW, pQOut, d.qs.length, d.tw, d.W,
          d.ell, qW, pCand, pScrIns] ∧
        newLen = esF.length⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.adh esF) *
      Assn.block (pTab + esF.length * Z) ((d.cap - esF.length) * Z) *
      Assn.list pW (encodeClAdj (d.ell + 1) ⟨d.adh, d.W_e⟩) *
      Assn.list pQOut (encodeBKStateList d.tw d.W d.qs) *
      Assn.block pCand Z *
      Assn.block pScrIns (zetaInsScrWords d.tw d.W)

private lemma block_split_cand (pCand wWords qWords : ℕ) :
    Assn.block pCand (3 + wWords + qWords) =
      (⨆ a : ℕ, ⨆ b : ℕ, ⨆ c : ℕ, Assn.list pCand [a, b, c]) *
      Assn.block (pCand + 3) wWords *
      Assn.block (pCand + 3 + wWords) qWords := by
  rw [show 3 + wWords + qWords = 3 + (wWords + qWords) by wr_omega,
      Assn.block_add, Assn.block_add]
  have h3 : Assn.block pCand 3 = (⨆ a : ℕ, ⨆ b : ℕ, ⨆ c : ℕ, Assn.list pCand [a, b, c]) := by
    simp only [Assn.block]
    apply le_antisymm
    · rw [iSup_le_iff]; intro l
      by_cases hl : l.length = 3
      · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hl
        simp only [List.length_cons, List.length_nil, Assn.pure_true, one_mul]
        exact le_trans (le_iSup (fun c' => Assn.list pCand [a, b, c']) c)
          (le_trans (le_iSup (fun b' => ⨆ c', Assn.list pCand [a, b', c']) b)
            (le_iSup (fun a' => ⨆ b', ⨆ c', Assn.list pCand [a', b', c']) a))
      · simp only [hl, Assn.pure_false_mul]; exact bot_le
    · rw [iSup_le_iff]; intro a; rw [iSup_le_iff]; intro b; rw [iSup_le_iff]; intro c
      exact le_trans (by simp)
        (le_iSup (fun l : List ℕ => ⌜l.length = 3⌝ * Assn.list pCand l) [a, b, c])
  rw [h3, mul_assoc, Nat.add_assoc]

private lemma list_split_bkState_at {tw W : ℕ} (p : ℕ) (qs : List (BKState tw W))
    {r : ℕ} (hr : r < qs.length) :
    let qW := bkStateWords tw W
    Assn.list p (encodeBKStateList tw W qs) =
      Assn.list p (encodeBKStateList tw W (qs.take r)) *
      Assn.list (p + r * qW) (encodeBKState tw W (qs[r]'hr)) *
      Assn.list (p + (r + 1) * qW) (encodeBKStateList tw W (qs.drop (r + 1))) := by
  intro qW
  have hqs : qs = qs.take r ++ [qs[r]'hr] ++ qs.drop (r + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hr, List.take_append_drop]
  conv_lhs => rw [hqs]
  simp only [encodeBKStateList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Assn.list_append, Assn.list_append]
  have h1 : ((qs.take r).flatMap (encodeBKState tw W)).length = r * qW := by
    change (encodeBKStateList tw W (qs.take r)).length = r * qW
    rw [encodeBKStateList_length, List.length_take, Nat.min_eq_left (le_of_lt hr)]
  have h2 : (encodeBKState tw W (qs[r]'hr)).length = qW := encodeBKState_length tw W _
  rw [List.length_append, h1, h2, show r * qW + qW = (r + 1) * qW by ring]

private lemma zetaInsertBatch_cost_step (Kcopy Kins cap tw W ell : ℕ) :
    Kcopy * (bkStateWords tw W + 1) +
      Kins * ((cap + 1) * (zetaIsoCost tw W + (ell + 1) * (ell + 1) + bkStateWords tw W)) + 80 ≤
      (Kcopy + Kins + 80) * ((cap + 1) * (zetaIsoCost tw W + (ell + 1) * (ell + 1) + bkStateWords tw W + 1)) := by
  wr_set U := zetaIsoCost tw W + (ell + 1) * (ell + 1) + bkStateWords tw W + 1
  have h1 : bkStateWords tw W + 1 ≤ (cap + 1) * U := by
    have : bkStateWords tw W + 1 ≤ U := by wr_omega
    exact le_trans this (Nat.le_mul_of_pos_left U (Nat.succ_pos cap))
  have h2 : (cap + 1) * (zetaIsoCost tw W + (ell + 1) * (ell + 1) + bkStateWords tw W) ≤ (cap + 1) * U :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h3 : 1 ≤ (cap + 1) * U := Nat.mul_pos (Nat.succ_pos cap) (by wr_omega)
  have hc := Nat.mul_le_mul_left Kcopy h1
  have hi := Nat.mul_le_mul_left Kins h2
  have h80 := Nat.mul_le_mul_left 80 h3
  have hdist : (Kcopy + Kins + 80) * ((cap + 1) * U) =
      Kcopy * ((cap + 1) * U) + Kins * ((cap + 1) * U) + 80 * ((cap + 1) * U) := by ring
  wr_omega

theorem zetaInsertBatch_meets {ws : ℕ} {prog : Program} {f copyP insP : ℕ} {Kcopy Kins : ℕ}
    (hf : prog.procs[f]? = some (zetaInsertBatch copyP insP))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun (xs, _) _ => Kcopy * (xs.length + 1)))
    (hins : Meets ws prog insP ((zetaInsertSpec ws).withCost fun d _ =>
      Kins * ((d.es.length + 1) * (zetaIsoCost d.tw d.W + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W)))) :
    Meets ws prog f ((zetaInsertBatchSpec ws).withCost fun d _ =>
      Kcopy * ((d.ell + 1) * (d.ell + 1) + 1) +
        d.qs.length * ((Kcopy + Kins + 100) * ((d.cap + 1) *
          (zetaIsoCost d.tw d.W + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W + 1))) + 100) := by
  sep_enter d with hadh hes0W hW hlen0 hcaps hws
  wr_set Z := zetaEntryWords d.tw d.W d.ell
  wr_set qW := bkStateWords d.tw d.W
  wr_set wW := (d.ell + 1) * (d.ell + 1)
  have hZ_eq : Z = 3 + wW + qW := rfl
  sep_apply (show Assn.block pCand Z = Assn.block pCand (3 + wW + qW) from rfl)
  sep_apply (block_split_cand pCand wW qW)
  sep_apply (show Assn.block (pCand + 3) wW =
    ⨆ initW : List ℕ, ⌜initW.length = wW⌝ * Assn.list (pCand + 3) initW from rfl)
  sep_apply (show Assn.block (pCand + 3 + wW) qW =
    ⨆ initQ : List ℕ, ⌜initQ.length = qW⌝ * Assn.list (pCand + 3 + wW) initQ from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hqW_pos : 1 ≤ qW := by dsimp only [qW, bkStateWords]; wr_omega
  have hW_len : (encodeClAdj (d.ell + 1) ⟨d.adh, d.W_e⟩).length = wW := encodeClAdj_length _ _
  have hpCand_end : pCand + Z ≤ 2 ^ ws := by
    have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpQ_end : 0 < d.qs.length → pQOut + d.qs.length * qW ≤ 2 ^ ws := fun h => by
    have hlen : (encodeBKStateList d.tw d.W d.qs).length = d.qs.length * qW := encodeBKStateList_length d.tw d.W d.qs
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos h hqW_pos))
    rwa [hlen] at this
  have h_ell1_ws : d.ell + 1 < 2 ^ ws := by
    have : d.ell + 1 ≤ wW := Nat.le_mul_self (d.ell + 1); wr_omega
  sep_step -- wWords := (ell + 1) * (ell + 1)
  try subst hwWords
  sep_step -- mem[pCand] := s
  sep_step -- mem[pCand + 1] := dh
  sep_step -- mem[pCand + 2] := dl
  sep_step from (encodeClAdj (d.ell + 1) ⟨d.adh, d.W_e⟩, initW) -- copyP
  sep_step -- pCandQ := pCand + 3 + wWords
  try subst hpCandQ
  sep_step -- len := len0
  try subst hlen
  sep_step -- r := 0
  sep_apply (Assn.list_le_block (a := pCand + 3 + wW) (l := initQ) (n := qW) (by assumption))
  wr_set stepC := (Kcopy + Kins + 100) * ((d.cap + 1) * (zetaIsoCost d.tw d.W + wW + qW + 1))
  have htake0 : zetaInsertBatchModel d.s d.dVal d.W_e d.es0 (d.qs.take 0) = d.es0 := rfl
  rw [hW_len]
  sep_while (fun st : ℕ × ℕ =>
    let esCur := zetaInsertBatchModel d.s d.dVal d.W_e d.es0 (d.qs.take st.1)
    (⟨[pTab, d.es0.length, d.s, d.dVal / d.L, d.dVal % d.L, pW, pQOut, d.qs.length, d.tw, d.W,
        d.ell, qW, pCand, pScrIns, wW, 0, pCand + 3 + wW, esCur.length, st.1, st.2],
      st.1 ≤ d.qs.length,
      (d.qs.length - st.1) * stepC + 16,
      [Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.adh esCur),
       Assn.block (pTab + esCur.length * Z) ((d.cap - esCur.length) * Z),
       Assn.list pW (encodeClAdj (d.ell + 1) ⟨d.adh, d.W_e⟩),
       Assn.list pQOut (encodeBKStateList d.tw d.W d.qs),
       Assn.list pCand [d.s, d.dVal / d.L, d.dVal % d.L],
       Assn.list (pCand + 3) (encodeClAdj (d.ell + 1) ⟨d.adh, d.W_e⟩),
       Assn.block (pCand + 3 + wW) qW,
       Assn.block pScrIns (zetaInsScrWords d.tw d.W)]⟩ : SInv))
    (fun st => d.qs.length - st.1)
    from (0, 0) with st
  · rcases st with ⟨r, c20⟩; dsimp only at hinv hcond ⊢
    have hr_lt : r < d.qs.length := by wr_omega
    wr_set esCur := zetaInsertBatchModel d.s d.dVal d.W_e d.es0 (d.qs.take r)
    have htake_succ : d.qs.take (r + 1) = d.qs.take r ++ [d.qs[r]'hr_lt] := List.take_succ_eq_append_getElem hr_lt
    have hes_next : zetaInsertBatchModel d.s d.dVal d.W_e d.es0 (d.qs.take (r + 1)) =
        zetaInsertModel esCur (d.s, d.dVal, d.W_e, d.qs[r]'hr_lt) := by
      rw [htake_succ, zetaInsertBatchModel_append]; rfl
    have hes_cap : esCur.length ≤ d.cap := hcaps r (by wr_omega)
    have hes'_cap : (zetaInsertModel esCur (d.s, d.dVal, d.W_e, d.qs[r]'hr_lt)).length ≤ d.cap := by
      rw [← hes_next]; exact hcaps (r + 1) (by wr_omega)
    have hes_W : ∀ e ∈ esCur, e.2.2.1 ⊆ pairFinset d.adh :=
      zetaInsertBatchModel_edges_sub hW hes0W (d.qs.take r)
    have hrq_lt : r * qW + qW ≤ d.qs.length * qW := by
      have : (r + 1) * qW ≤ d.qs.length * qW := Nat.mul_le_mul_right _ hr_lt
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hpQr_ws : pQOut + r * qW < 2 ^ ws := by have := hpQ_end (by wr_omega); wr_omega
    have hstep_split : ((d.qs.length : ℤ) - (r : ℤ)) * (stepC : ℤ) =
        ((d.qs.length : ℤ) - ((r + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_apply (show Assn.block (pCand + 3 + wW) qW =
      ⨆ bufQ : List ℕ, ⌜bufQ.length = qW⌝ * Assn.list (pCand + 3 + wW) bufQ from rfl)
    sep_apply (list_split_bkState_at pQOut d.qs hr_lt)
    have hq_len : (encodeBKState d.tw d.W (d.qs[r]'hr_lt)).length = qW := encodeBKState_length d.tw d.W _
    sep_step from (encodeBKState d.tw d.W (d.qs[r]'hr_lt), initQ_1) -- copyP
    sep_apply (list_split_bkState_at pQOut d.qs hr_lt).symm
    sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
      (adh := d.adh) (e := ((d.s, d.dVal, d.W_e, d.qs[r]'hr_lt) : ZetaEntry d.tw d.W)) pCand).symm
    have hws_ins : d.cap * zetaEntryWords d.tw d.W d.ell + zetaEntryWords d.tw d.W d.ell +
        zetaInsScrWords d.tw d.W + 64 < 2 ^ ws := by dsimp only [Z, qW] at hws; wr_omega
    sep_step from (⟨d.tw, d.W, d.ell, d.adh, esCur, (d.s, d.dVal, d.W_e, d.qs[r]'hr_lt), d.cap,
      d.L⟩ : ZetaInsertIn)
    sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
      (adh := d.adh) (e := ((d.s, d.dVal, d.W_e, d.qs[r]'hr_lt) : ZetaEntry d.tw d.W)) pCand)
    sep_apply (Assn.list_le_block (a := pCand + 3 + wW) hq_len)
    rw [← hes_next] at hlen ⊢
    subst hlen
    have hcost_le : Kcopy * (qW + 1) +
        Kins * ((esCur.length + 1) * (zetaIsoCost d.tw d.W + wW + qW)) + 100 ≤ stepC := by
      have h1 : (esCur.length + 1) * (zetaIsoCost d.tw d.W + wW + qW) ≤
          (d.cap + 1) * (zetaIsoCost d.tw d.W + wW + qW) := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 := Nat.mul_le_mul_left Kins h1
      have h3 := zetaInsertBatch_cost_step Kcopy Kins d.cap d.tw d.W d.ell
      have hU : 1 ≤ (d.cap + 1) * (zetaIsoCost d.tw d.W + wW + qW + 1) := Nat.mul_pos (Nat.succ_pos _) (by wr_omega)
      have h20 : 20 ≤ 20 * ((d.cap + 1) * (zetaIsoCost d.tw d.W + wW + qW + 1)) := Nat.le_mul_of_pos_right 20 hU
      have hdist : stepC = (Kcopy + Kins + 80) * ((d.cap + 1) * (zetaIsoCost d.tw d.W + wW + qW + 1)) +
          20 * ((d.cap + 1) * (zetaIsoCost d.tw d.W + wW + qW + 1)) := by dsimp only [stepC, wW, qW]; ring
      dsimp only [stepC, wW, qW] at h1 h2 h3 hU h20 hdist ⊢; wr_omega
    sep_step -- r := r + 1
    rw [hq_len]; dsimp only [Z, wW, qW] at *; wr_omega
  · rcases st with ⟨r, c20⟩; dsimp only at hinv hcond ⊢
    have hr_eq : r = d.qs.length := by wr_omega
    subst hr_eq
    rw [List.take_of_length_le le_rfl]
    sep_apply (show Assn.list pCand [d.s, d.dVal / d.L, d.dVal % d.L] *
        Assn.list (pCand + 3) (encodeClAdj (d.ell + 1) ⟨d.adh, d.W_e⟩) *
        Assn.block (pCand + 3 + wW) qW ≤ Assn.block pCand Z from by
      have h1 := Assn.list_le_block (a := pCand) (l := [d.s, d.dVal / d.L, d.dVal % d.L]) (n := 3)
        rfl
      have h2 := Assn.list_le_block (a := pCand + 3) hW_len
      refine le_trans (mul_le_mul' (mul_le_mul' h1 h2) le_rfl) ?_
      rw [hZ_eq, show 3 + wW + qW = 3 + (wW + qW) by wr_omega, Assn.block_add, Assn.block_add,
        mul_assoc, Nat.add_assoc])
    sep_step -- return len
  · simp only [List.take_zero, zetaInsertBatchModel, Nat.cast_zero, sub_zero]
    refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) le_rfl)
      (le_of_eq (mul_comm _ _))

/-- Checks whether `pQTarget` is characteristic-isomorphic to any of the `lenQ` BK states at `pQOut`,
returning `1` if found and `0` otherwise (`O(lenQ * T_iso + 1)`). -/
wram_def zetaFindBKState (isoP : ℕ) (pQOut, lenQ, pQTarget, tw, W, qWords, pScrIso) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  t3 := 2 * tw + 3
  pperm := pScrIso
  pbounds := pperm + M
  pseen := pbounds + M
  pseq1 := pseen + M
  pseq2 := pseq1 + t3
  pdp := pseq2 + t3
  found := 0
  r := 0
  while r < lenQ {
    if found == 0 {
      eq := isoP(pQOut + r * qWords, pQTarget, tw, W, pperm, pbounds, pseen, pseq1, pseq2, pdp)
      if eq == 1 {
        found := 1
      }
    }
    r := r + 1
  }
  return found
}

def zetaFindBKStateSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, List (BKState tw W) × BKState tw W) where
  pre := fun ⟨tw, W, qs, qT⟩ args =>
    ⨆ (pQOut : ℕ) (pQTarget : ℕ) (pScrIso : ℕ),
      ⌜args = [pQOut, qs.length, pQTarget, tw, W, bkStateWords tw W, pScrIso] ∧
        pScrIso + zetaInsScrWords tw W < 2 ^ ws ∧
        qs.length * bkStateWords tw W + bkStateWords tw W + zetaInsScrWords tw W + 64 < 2 ^ ws⌝ *
      Assn.list pQOut (encodeBKStateList tw W qs) *
      Assn.list pQTarget (encodeBKState tw W qT) *
      Assn.block pScrIso (zetaInsScrWords tw W)
  post := fun ⟨tw, W, qs, qT⟩ args ans =>
    ⨆ (pQOut : ℕ) (pQTarget : ℕ) (pScrIso : ℕ),
      ⌜args = [pQOut, qs.length, pQTarget, tw, W, bkStateWords tw W, pScrIso] ∧
        ans = if ∃ q ∈ qs, BKCharIso q qT then 1 else 0⌝ *
      Assn.list pQOut (encodeBKStateList tw W qs) *
      Assn.list pQTarget (encodeBKState tw W qT) *
      Assn.block pScrIso (zetaInsScrWords tw W)

private lemma block_add_6 (p a b c d e f : ℕ) :
    Assn.block p (a + (b + (c + (d + (e + f))))) =
      Assn.block p a * Assn.block (p + a) b * Assn.block (p + a + b) c *
      Assn.block (p + a + b + c) d * Assn.block (p + a + b + c + d) e *
      Assn.block (p + a + b + c + d + e) f := by
  rw [Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [Nat.add_assoc, mul_assoc]

private lemma split_iso_scr (pScr tw W : ℕ) :
    let M := bkMaxNodes W
    let t3 := 2 * tw + 3
    Assn.block pScr (zetaInsScrWords tw W) =
      Assn.block pScr M * Assn.block (pScr + M) M * Assn.block (pScr + M + M) M *
      Assn.block (pScr + M + M + M) t3 * Assn.block (pScr + M + M + M + t3) t3 *
      Assn.block (pScr + M + M + M + t3 + t3) (t3 * t3) := by
  dsimp only
  have hsum : zetaInsScrWords tw W =
      bkMaxNodes W + (bkMaxNodes W + (bkMaxNodes W + ((2 * tw + 3) + ((2 * tw + 3) + (2 * tw + 3) * (2 * tw + 3))))) := by
    unfold zetaInsScrWords; wr_omega
  rw [hsum]
  exact block_add_6 pScr (bkMaxNodes W) (bkMaxNodes W) (bkMaxNodes W) (2 * tw + 3) (2 * tw + 3) ((2 * tw + 3) * (2 * tw + 3))

private irreducible_def FindBKInv {tw W : ℕ} (qs : List (BKState tw W)) (qT : BKState tw W)
    (r fnd : ℕ) : Prop :=
  r ≤ qs.length ∧ fnd = if ∃ q ∈ qs.take r, BKCharIso q qT then 1 else 0

theorem zetaFindBKState_meets {ws : ℕ} {prog : Program} {f isoP : ℕ} {Kiso : ℕ}
    (hf : prog.procs[f]? = some (zetaFindBKState isoP))
    (hiso : Meets ws prog isoP ((bkCharModeSpec ws 0).withCost fun (buf1, _, tw, W) _ =>
      Kiso * (let m := buf1.getD 0 0; m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1))) :
    Meets ws prog f ((zetaFindBKStateSpec ws).withCost fun ⟨tw, W, qs, _⟩ _ =>
      qs.length * (Kiso * zetaIsoCost tw W + 80) + 120) := by
  sep_enter ⟨tw, W, qs, qT⟩ with hpScr_ws hws
  sep_words
  wr_set M := bkMaxNodes W
  wr_set t3 := 2 * tw + 3
  wr_set qW := bkStateWords tw W
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hqW_pos : 1 ≤ qW := by dsimp only [qW, bkStateWords]; wr_omega
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M := by dsimp only [M, bkMaxNodes]; ring
  have hM_le : M ≤ zetaInsScrWords tw W := by dsimp only [M, zetaInsScrWords]; wr_omega
  have ht3_le : t3 ≤ zetaInsScrWords tw W := by dsimp only [t3, zetaInsScrWords]; wr_omega
  have hW1_le : W + 1 ≤ M := by dsimp only [M, bkMaxNodes]; wr_omega
  have h2W1_le : 2 * (W + 1) ≤ M := by dsimp only [M, bkMaxNodes]; wr_omega
  have h2W1sq_le : 2 * (W + 1) * (W + 1) ≤ M := by
    have hsq : (W + 1) ^ 2 = (W + 1) * (W + 1) := sq (W + 1)
    have hdef : M = 2 * (W + 1) ^ 2 + 7 * (W + 1) := rfl
    rw [hdef, hsq]; wr_omega
  have h7W1_le : 7 * (W + 1) ≤ M := by dsimp only [M, bkMaxNodes]; wr_omega
  have hpScr_end : pScrIso + M + M + M + t3 + t3 + t3 * t3 < 2 ^ ws := by
    have hsum : M + M + M + t3 + t3 + t3 * t3 = zetaInsScrWords tw W := by
      dsimp only [M, t3, zetaInsScrWords]; wr_omega
    wr_omega
  have hpQ_end : 0 < qs.length → pQOut + qs.length * qW ≤ 2 ^ ws := fun h => by
    have hlen : (encodeBKStateList tw W qs).length = qs.length * qW := encodeBKStateList_length tw W qs
    have := hwords (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos h hqW_pos))
    rwa [hlen] at this
  sep_step -- M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  rw [hM_eq] at hM_1; subst M_1
  sep_step -- t3 := 2 * tw + 3
  sep_step -- pperm := pScrIso
  sep_step -- pbounds := pperm + M
  sep_step -- pseen := pbounds + M
  sep_step -- pseq1 := pseen + M
  sep_step -- pseq2 := pseq1 + t3
  sep_step -- pdp := pseq2 + t3
  sep_step -- found := 0
  sep_step -- r := 0
  wr_set stepC := Kiso * zetaIsoCost tw W + 80
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[pQOut, qs.length, pQTarget, tw, W, qW, pScrIso, M, t3,
        pScrIso, pScrIso + M, pScrIso + M + M, pScrIso + M + M + M,
        pScrIso + M + M + M + t3, pScrIso + M + M + M + t3 + t3, st.2.1, st.1, st.2.2],
      FindBKInv qs qT st.1 st.2.1,
      (qs.length - st.1) * stepC + 16,
      [Assn.list pQOut (encodeBKStateList tw W qs),
       Assn.list pQTarget (encodeBKState tw W qT),
       Assn.block pScrIso (zetaInsScrWords tw W)]⟩ : SInv))
    (fun st => qs.length - st.1)
    from (0, 0, 0) with st
  · rcases st with ⟨r, fnd, eq0⟩; dsimp only at hinv hcond ⊢
    rw [FindBKInv_def] at hinv; rcases hinv with ⟨hr_le, hfnd_eq⟩
    have hr_lt : r < qs.length := by wr_omega
    have htake_succ : qs.take (r + 1) = qs.take r ++ [qs[r]'hr_lt] := List.take_succ_eq_append_getElem hr_lt
    have hstep_split : ((qs.length : ℤ) - (r : ℤ)) * (stepC : ℤ) =
        ((qs.length : ℤ) - ((r + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- seq
    sep_step -- if found == 0
    · have hno_prev : ¬ ∃ q ∈ qs.take r, BKCharIso q qT := by
        intro h; simp only [h, ↓reduceIte] at hfnd_eq; wr_omega
      have hrq_lt : r * qW + qW ≤ qs.length * qW := by
        have : (r + 1) * qW ≤ qs.length * qW := Nat.mul_le_mul_right _ hr_lt
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      have hpQr_ws : pQOut + r * qW < 2 ^ ws := by have := hpQ_end (by wr_omega); wr_omega
      wr_set qr := qs[r]'hr_lt
      wr_set m1 := (encodeBKState tw W qr).getD 0 0
      have hm1_eq : m1 = qr.1.1 := encodeBKState_getD_zero tw W qr
      have hm1_le : m1 ≤ M := by rw [hm1_eq]; exact Nat.lt_succ_iff.mp qr.1.2
      have hm2_le : (encodeBKState tw W qT).getD 0 0 ≤ M := by
        rw [encodeBKState_getD_zero]; exact Nat.lt_succ_iff.mp qT.1.2
      have hlen1 : (encodeBKState tw W qr).length = qW := encodeBKState_length tw W qr
      have hlen2 : (encodeBKState tw W qT).length = qW := encodeBKState_length tw W qT
      have hseq1 : ∀ k < m1, (encodeBKState tw W qr).getD (1 + k * bkNodeWords tw W + W + 2) 0 ≤ t3 :=
        fun k hk => encodeBKState_seqLen_le tw W qr (hm1_eq ▸ hk)
      have hseq2 : ∀ k < (encodeBKState tw W qT).getD 0 0,
          (encodeBKState tw W qT).getD (1 + k * bkNodeWords tw W + W + 2) 0 ≤ t3 :=
        fun k hk => encodeBKState_seqLen_le tw W qT (encodeBKState_getD_zero tw W qT ▸ hk)
      have hws_iso : qW + t3 * t3 + 16 < 2 ^ ws := by
        dsimp only [qW, t3, zetaInsScrWords] at hws ⊢; wr_omega
      have hiso_cost_le : m1 ^ m1 * (m1 * (W + (tw + 1) * (tw + 1) + 1) + 1) + m1 + 1 ≤
          zetaIsoCost tw W := by
        unfold zetaIsoCost
        have hpow : m1 ^ m1 ≤ M ^ M := le_trans (Nat.pow_le_pow_left hm1_le m1)
          (Nat.pow_le_pow_right (by dsimp only [M, bkMaxNodes]; wr_omega) hm1_le)
        have hmul1 : m1 * (W + (tw + 1) * (tw + 1) + 1) ≤ M * (W + (tw + 1) * (tw + 1) + 1) :=
          Nat.mul_le_mul_right _ hm1_le
        have hmul2 := Nat.mul_le_mul hpow (Nat.add_le_add_right hmul1 1)
        dsimp only [M] at *; wr_omega
      have hKiso_le : Kiso * (let m := (encodeBKState tw W qr).getD 0 0;
          m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1) + 80 ≤ stepC := by
        have h1 : Kiso * (m1 ^ m1 * (m1 * (W + (tw + 1) * (tw + 1) + 1) + 1) + m1 + 1) ≤
            Kiso * zetaIsoCost tw W := Nat.mul_le_mul_left Kiso hiso_cost_le
        dsimp only [m1, stepC] at h1 ⊢; wr_omega
      have hsplit_m : ∀ p : ℕ, Assn.block p M = Assn.block p m1 * Assn.block (p + m1) (M - m1) := fun p => by
        rw [← Assn.block_add, Nat.add_sub_of_le hm1_le]
      sep_apply (split_iso_scr pScrIso tw W)
      sep_apply (list_split_bkState_at pQOut qs hr_lt)
      sep_apply (hsplit_m pScrIso)
      sep_apply (hsplit_m (pScrIso + M))
      sep_apply (hsplit_m (pScrIso + M + M))
      sep_step from (encodeBKState tw W qr, encodeBKState tw W qT, tw, W)
      sep_apply (hsplit_m pScrIso).symm
      sep_apply (hsplit_m (pScrIso + M)).symm
      sep_apply (hsplit_m (pScrIso + M + M)).symm
      sep_apply (list_split_bkState_at pQOut qs hr_lt).symm
      sep_apply (split_iso_scr pScrIso tw W).symm
      sep_step -- if eq == 1
      · have hiso_r : BKCharIso qr qT := by
          rw [heq] at hcond_2
          exact (bufCharRel_encodeBKState_iso_iff qr qT).mp (by simpa using hcond_2)
        have hinv' : FindBKInv qs qT (r + 1) 1 := by
          rw [FindBKInv_def]; refine ⟨by wr_omega, ?_⟩
          have hex : ∃ q ∈ qs.take (r + 1), BKCharIso q qT :=
            ⟨qr, by rw [htake_succ]; exact List.mem_append_right _ List.mem_cons_self, hiso_r⟩
          simp only [hex, ↓reduceIte]
        sep_step -- found := 1
        sep_step -- r := r + 1
      · have hniso_r : ¬ BKCharIso qr qT := fun h => by
          rw [heq] at hcond_2
          have hb := (bufCharRel_encodeBKState_iso_iff qr qT).mpr h
          simp [hb] at hcond_2
        have hinv' : FindBKInv qs qT (r + 1) fnd := by
          rw [FindBKInv_def]; refine ⟨by wr_omega, ?_⟩
          have hnot : ¬ ∃ q ∈ qs.take (r + 1), BKCharIso q qT := by
            rw [htake_succ]; rintro ⟨q, hq, hi⟩
            rcases List.mem_append.mp hq with h1 | h2
            · exact hno_prev ⟨q, h1, hi⟩
            · simp only [List.mem_singleton] at h2; subst h2; exact hniso_r hi
          simp only [hnot, ↓reduceIte]; exact hcond_1
        sep_step -- skip
        sep_step -- r := r + 1
    · have hex_prev : ∃ q ∈ qs.take r, BKCharIso q qT := by
        by_contra h; simp only [h, ↓reduceIte] at hfnd_eq; exact hcond_1 hfnd_eq
      have hinv' : FindBKInv qs qT (r + 1) fnd := by
        rw [FindBKInv_def]; refine ⟨by wr_omega, ?_⟩
        obtain ⟨q, hq, hi⟩ := hex_prev
        have hmem : ∃ q ∈ qs.take (r + 1), BKCharIso q qT :=
          ⟨q, by rw [htake_succ]; exact List.mem_append_left _ hq, hi⟩
        simp only [hmem, ↓reduceIte]
        have hprev : ∃ q ∈ qs.take r, BKCharIso q qT := ⟨q, hq, hi⟩
        simp only [hprev, ↓reduceIte] at hfnd_eq
        exact hfnd_eq
      sep_step -- skip
      sep_step -- r := r + 1
  · rcases st with ⟨r, fnd, eq0⟩; dsimp only at hinv hcond ⊢
    rw [FindBKInv_def] at hinv; rcases hinv with ⟨hr_le, hfnd_eq⟩
    have hr_eq : r = qs.length := by wr_omega
    subst hr_eq
    rw [List.take_of_length_le le_rfl] at hfnd_eq
    sep_step -- return found

/-- Parameter-free deterministic module for `zetaNodeStep` & `zetaTraceback` helpers. -/
def zetaHelpersMod : Module String :=
  ⟨[
    ("zetaSubInd", fun i => zetaSubInd (i "fill") (i "clIdxOf")),
    ("zetaReadForb", fun _ => zetaReadForb),
    ("zetaAddAdjCell", fun i => zetaAddAdjCell (i "clIdxOf") (i "zetaReadForb")),
    ("zetaAddAdjRow", fun i => zetaAddAdjRow (i "clIdxOf") (i "zetaReadForb") (i "zetaAddAdjCell")),
    ("zetaAddAdjMat", fun i => zetaAddAdjMat (i "zetaAddAdjRow")),
    ("zetaInsertBatch", fun i => zetaInsertBatch (i "copy") (i "zetaInsert")),
    ("zetaFindBKState", fun i => zetaFindBKState (i "bkCharIso"))
  ]⟩

theorem zetaHelpersMod_noRand : zetaHelpersMod.NoRand := by
  unfold zetaHelpersMod; wram_no_rand

end ZetaBatchAndFind

end MinorDecomp.Dyn
