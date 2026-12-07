module

public import MinorDecomp.Folio.RocRowQueryLoop
public import MinorDecomp.Folio.RocRowQueryCtx
import WordRAM.Module

/-!
# Top-level runtime MSO₂ folio query driver and module (`RocRowQueryFolio`)

Implements and verifies `rocQueryFolio` (factored via `rocCalcOutCap` and `rocQueryFolioSetup`)
and links all sub-modules into `rocQueryFolio_of_bagQuery`, serving all `(mode, b, |S|, d')` at
run time in linear time and space from `Mso.BagQueryContract`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Opaque wrappers, capacity calculator, and pure space/time bounds -/

@[irreducible] private def rocFolioSpecs (a d' : ℕ) : List (RowSpec a d') :=
  dedupCanonSpecs a d'

private theorem rocFolioSpecs_eq (a d' : ℕ) : rocFolioSpecs a d' = dedupCanonSpecs a d' := by
  unfold rocFolioSpecs; rfl

@[irreducible] private def rocFolioBody (a d' : ℕ) : List ℕ :=
  (dedupCanonSpecs a d').flatMap (rocQueryEntry a d')

private theorem rocFolioBody_eq (a d' : ℕ) :
    rocFolioBody a d' = (dedupCanonSpecs a d').flatMap (rocQueryEntry a d') := by
  unfold rocFolioBody; rfl

@[irreducible] private def rocFolioQt (a d' : ℕ) : List ℕ :=
  rocQueryTable a d'

private theorem rocFolioQt_eq (a d' : ℕ) : rocFolioQt a d' = rocQueryTable a d' := by
  unfold rocFolioQt; rfl

@[irreducible] private def rocFolioTotSp (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz : ℕ) : ℕ :=
  ((dedupCanonSpecs a d').map (rocQueryRowSpace C_bq b a d' n' m' dSz)).sum

private theorem rocFolioTotSp_eq (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz : ℕ) :
    rocFolioTotSp C_bq b a d' n' m' dSz =
      ((dedupCanonSpecs a d').map (rocQueryRowSpace C_bq b a d' n' m' dSz)).sum := by
  unfold rocFolioTotSp; rfl

@[irreducible] private def rocFolioTotTm (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz : ℕ) : ℕ :=
  ((dedupCanonSpecs a d').map fun s => rocQueryRowTime C_bq b a d' n' m' dSz s + 75).sum + 80

private theorem rocFolioTotTm_eq (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz : ℕ) :
    rocFolioTotTm C_bq b a d' n' m' dSz =
      ((dedupCanonSpecs a d').map fun s => rocQueryRowTime C_bq b a d' n' m' dSz s + 75).sum + 80 := by
  unfold rocFolioTotTm; rfl

@[irreducible] private def rocFolioConstOp (C_bq : ℕ × List ℕ → ℕ) (T_qt : ℕ × ℕ → ℕ)
    (q : ℕ × ℕ × ℕ) : ℕ :=
  rocQueryFolioConst C_bq T_qt q.1 q.2.1 q.2.2

private theorem rocFolioConstOp_eq (C_bq : ℕ × List ℕ → ℕ) (T_qt : ℕ × ℕ → ℕ) :
    rocFolioConstOp C_bq T_qt = fun q => rocQueryFolioConst C_bq T_qt q.1 q.2.1 q.2.2 := by
  funext q; unfold rocFolioConstOp; rfl

@[irreducible] private def rocFolioBud (C_bq : ℕ × List ℕ → ℕ) (T_qt : ℕ × ℕ → ℕ)
    (b a d' S_in : ℕ) : ℕ :=
  rocFolioConstOp C_bq T_qt (b, a, d') * S_in

private theorem rocFolioBud_eq (C_bq : ℕ × List ℕ → ℕ) (T_qt : ℕ × ℕ → ℕ) (b a d' S_in : ℕ) :
    rocFolioBud C_bq T_qt b a d' S_in = rocFolioConstOp C_bq T_qt (b, a, d') * S_in := by
  unfold rocFolioBud; rfl

private theorem rocFolioBud_unfold (C_bq : ℕ × List ℕ → ℕ) (T_qt : ℕ × ℕ → ℕ) (b a d' S_in : ℕ) :
    rocFolioBud C_bq T_qt b a d' S_in = rocQueryFolioConst C_bq T_qt b a d' * S_in := by
  unfold rocFolioBud rocFolioConstOp; rfl

@[irreducible] private def rocFolioPerRowW (a d' n' : ℕ) : ℕ :=
  3 + (a + d') + (a + d') + (a + d') * (a + d') + n' + n'

private theorem rocFolioPerRowW_eq (a d' n' : ℕ) :
    rocFolioPerRowW a d' n' = 3 + (a + d') + (a + d') + (a + d') * (a + d') + n' + n' := by
  unfold rocFolioPerRowW; rfl

@[irreducible] private def rocFolioOutCap (a d' n' : ℕ) : ℕ :=
  1 + (rocFolioQt a d').length + (rocFolioSpecs a d').length * rocFolioPerRowW a d' n'

private theorem rocFolioOutCap_eq (a d' n' : ℕ) :
    rocFolioOutCap a d' n' =
      1 + (rocFolioQt a d').length + (rocFolioSpecs a d').length * rocFolioPerRowW a d' n' := by
  unfold rocFolioOutCap; rfl

/-- Pure arithmetic helper computing `outCap = 1 + qtLen + numRows * (3 + 2*(a+d') + (a+d')^2 + 2*n')`. -/
wram_def rocCalcOutCap (a, d', n', qtLen, numRows) {
  ad := a + d'
  perRowW := 3 + ad + ad + ad * ad + n' + n'
  outCap := 1 + qtLen + numRows * perRowW
  return outCap
}

private def rocCalcOutCapSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, d', n', qtLen, numRows) args =>
    let cap := 1 + qtLen + numRows * rocFolioPerRowW a d' n'
    ⌜args = [a, d', n', qtLen, numRows] ∧
      1 ≤ numRows ∧
      cap < 2 ^ w⌝ *
    $ (40 : ℤ)
  post := fun (a, d', n', qtLen, numRows) args v =>
    ⌜args = [a, d', n', qtLen, numRows] ∧
      v = 1 + qtLen + numRows * rocFolioPerRowW a d' n'⌝

private theorem rocCalcOutCap_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocCalcOutCap) :
    Meets w p f (rocCalcOutCapSpec w) := by
  sep_enter ⟨a, d', n', qtLen, numRows⟩ with hnum hcapW
  have hper_le : rocFolioPerRowW a d' n' ≤ 1 + qtLen + numRows * rocFolioPerRowW a d' n' := by
    have := Nat.le_mul_of_pos_left (rocFolioPerRowW a d' n') hnum
    wr_omega
  have hperW : 3 + (a + d') + (a + d') + (a + d') * (a + d') + n' + n' < 2 ^ w := by
    rw [← rocFolioPerRowW_eq]; wr_omega
  have hmulW : (a + d') * (a + d') < 2 ^ w := by wr_omega
  have hprodW : numRows * (3 + (a + d') + (a + d') + (a + d') * (a + d') + n' + n') < 2 ^ w := by
    rw [← rocFolioPerRowW_eq]; wr_omega
  sep_step -- ad := a + d'
  sep_step -- perRowW := ...
  have hper_eq : perRowW = rocFolioPerRowW a d' n' := by rw [hperRowW, rocFolioPerRowW_eq]
  rw [hper_eq] at *
  sep_step -- outCap := ...
  sep_step -- return outCap

private theorem rocFolio_specs_pos (a d' : ℕ) : 1 ≤ (rocFolioSpecs a d').length := by
  rw [rocFolioSpecs_eq]
  let S := List.range a
  let R : Row S.toFinset := ⟨0, ⊥, Fin.elim0, fun v => v.elim0, fun u => u.elim0⟩
  have hdet : RowClass.detail (⟦R⟧ : RowClass S.toFinset) ≤ d' := by
    change R.detail ≤ d'; simp [R, Row.detail]
  obtain ⟨s, hs, _⟩ := dedupCanonSpecs_complete (List.length_range (n := a)) List.nodup_range ⟦R⟧ hdet
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem hs)

private theorem rocFolio_outCap_ok (a d' n' : ℕ) :
    1 + ((dedupCanonSpecs a d').map (rocQueryRowOutCap a d' n')).sum ≤ rocFolioOutCap a d' n' := by
  rw [rocFolioOutCap_eq, rocFolioQt_eq, rocFolioSpecs_eq, rocFolioPerRowW_eq]
  simpa [two_mul, Nat.add_assoc] using sum_outCap_le_formula a d' n'

private theorem rocFolio_ad_lt_outCap (a d' n' : ℕ) :
    (a + d') + 1 ≤ rocFolioOutCap a d' n' := by
  rw [rocFolioOutCap_eq]
  have hmul : rocFolioPerRowW a d' n' ≤ (rocFolioSpecs a d').length * rocFolioPerRowW a d' n' :=
    Nat.le_mul_of_pos_left _ (rocFolio_specs_pos a d')
  have h1 : (a + d') + 1 ≤ rocFolioPerRowW a d' n' := by rw [rocFolioPerRowW_eq]; wr_omega
  wr_omega

private theorem rocFolio_specs_le_outCap (a d' n' : ℕ) :
    (rocFolioSpecs a d').length ≤ rocFolioOutCap a d' n' := by
  rw [rocFolioOutCap_eq]
  have hper : 1 ≤ rocFolioPerRowW a d' n' := by rw [rocFolioPerRowW_eq]; wr_omega
  have hmul := Nat.le_mul_of_pos_right (rocFolioSpecs a d').length hper
  wr_omega

private theorem rocFolio_gn_le_outCap (a d' n' : ℕ) :
    n' ≤ rocFolioOutCap a d' n' := by
  rw [rocFolioOutCap_eq]
  have hmul : rocFolioPerRowW a d' n' ≤ (rocFolioSpecs a d').length * rocFolioPerRowW a d' n' :=
    Nat.le_mul_of_pos_left _ (rocFolio_specs_pos a d')
  have h1 : n' ≤ rocFolioPerRowW a d' n' := by rw [rocFolioPerRowW_eq]; wr_omega
  wr_omega

private theorem rocFolio_bud_lo (C_bq : ℕ × List ℕ → ℕ) (T_qt : ℕ × ℕ → ℕ)
    {b a d' S_in : ℕ} (hS : 1 ≤ S_in) :
    2000 ≤ rocFolioBud C_bq T_qt b a d' S_in := by
  rw [rocFolioBud_unfold]
  have hC : 2000 ≤ rocQueryFolioConst C_bq T_qt b a d' := by
    dsimp only [rocQueryFolioConst]; wr_omega
  have := Nat.mul_le_mul hC hS; wr_omega

private theorem rocFolio_space_le {C_bq : ℕ × List ℕ → ℕ} {T_qt : ℕ × ℕ → ℕ}
    {b a d' n' m' dSz preSp S_in : ℕ}
    (hn : n' ≤ S_in) (hm : m' ≤ S_in) (hd : n' + m' + dSz + 1 ≤ S_in)
    (hpre : preSp ≤ 30 * S_in) (hS : 1 ≤ S_in) :
    2 + T_qt (a, d') + preSp + rocFolioOutCap a d' n' + rocFolioTotSp C_bq b a d' n' m' dSz ≤
      rocFolioBud C_bq T_qt b a d' S_in := by
  rw [rocFolioOutCap_eq, rocFolioPerRowW_eq, rocFolioQt_eq, rocFolioSpecs_eq, rocFolioTotSp_eq, rocFolioBud_unfold]
  wr_set specs := dedupCanonSpecs a d'
  wr_set qt := rocQueryTable a d'
  wr_set ad := a + d'
  wr_set perRowW := 3 + ad + ad + ad * ad + n' + n'
  wr_set outCap := 1 + qt.length + specs.length * perRowW
  wr_set totSp := (specs.map (rocQueryRowSpace C_bq b a d' n' m' dSz)).sum
  wr_set C_rq := rocQueryFolioConst C_bq T_qt b a d'
  have htotSp_le : totSp ≤
      ((specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
        specs.length * (ad * ad + 4 * ad + 10)) * S_in :=
    sum_rowSpace_le hn hm hd hS
  have houtCap_le : outCap ≤ (qt.length + specs.length * (ad * ad + 2 * ad + 5) + 1) * S_in := by
    have hper : perRowW ≤ (ad * ad + 2 * ad + 5) * S_in := by
      have hconst : 3 + ad + ad + ad * ad ≤ (ad * ad + 2 * ad + 3) * S_in := by
        calc 3 + ad + ad + ad * ad = ad * ad + 2 * ad + 3 := by wr_omega
          _ ≤ (ad * ad + 2 * ad + 3) * S_in := Nat.le_mul_of_pos_right _ hS
      have hgn : n' + n' ≤ 2 * S_in := by wr_omega
      have hdist : (ad * ad + 2 * ad + 3) * S_in + 2 * S_in = (ad * ad + 2 * ad + 5) * S_in := by ring
      dsimp only [perRowW]; wr_omega
    have hmul : specs.length * perRowW ≤ specs.length * (ad * ad + 2 * ad + 5) * S_in := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hper
    have hq1 : 1 + qt.length ≤ (qt.length + 1) * S_in := by
      calc 1 + qt.length = qt.length + 1 := by wr_omega
        _ ≤ (qt.length + 1) * S_in := Nat.le_mul_of_pos_right _ hS
    have hdist2 : (qt.length + 1) * S_in + specs.length * (ad * ad + 2 * ad + 5) * S_in =
        (qt.length + specs.length * (ad * ad + 2 * ad + 5) + 1) * S_in := by ring
    dsimp only [outCap]; wr_omega
  have hTqt_le : T_qt (a, d') ≤ T_qt (a, d') * S_in := Nat.le_mul_of_pos_right _ hS
  have h2S : 2 ≤ 2 * S_in := by wr_omega
  have hspCoeff : specs.length * (ad * ad + 2 * ad + 5) + specs.length * (ad * ad + 4 * ad + 10) ≤
      600 * specs.length * (ad * ad + ad + 5) := by
    have h1 : ad * ad + 2 * ad + 5 + (ad * ad + 4 * ad + 10) ≤ 600 * (ad * ad + ad + 5) := by wr_omega
    have h2 := Nat.mul_le_mul_left specs.length h1
    have hlhs : specs.length * (ad * ad + 2 * ad + 5 + (ad * ad + 4 * ad + 10)) =
        specs.length * (ad * ad + 2 * ad + 5) + specs.length * (ad * ad + 4 * ad + 10) := by ring
    have hrhs : specs.length * (600 * (ad * ad + ad + 5)) =
        600 * specs.length * (ad * ad + ad + 5) := by ring
    wr_omega
  have hC_ge : (T_qt (a, d') + 33 + qt.length +
      (specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
      specs.length * (ad * ad + 2 * ad + 5) + specs.length * (ad * ad + 4 * ad + 10)) ≤ C_rq := by
    dsimp only [C_rq, rocQueryFolioConst, specs, qt, ad] at hspCoeff ⊢; wr_omega
  have hmul := Nat.mul_le_mul_right S_in hC_ge
  have hexp : (T_qt (a, d') + 33 + qt.length +
      (specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
      specs.length * (ad * ad + 2 * ad + 5) + specs.length * (ad * ad + 4 * ad + 10)) * S_in =
      T_qt (a, d') * S_in + 2 * S_in + 30 * S_in +
      (qt.length + specs.length * (ad * ad + 2 * ad + 5) + 1) * S_in +
      ((specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
        specs.length * (ad * ad + 4 * ad + 10)) * S_in := by ring
  calc 2 + T_qt (a, d') + preSp + outCap + totSp
      ≤ T_qt (a, d') * S_in + 2 * S_in + 30 * S_in +
          (qt.length + specs.length * (ad * ad + 2 * ad + 5) + 1) * S_in +
          ((specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
            specs.length * (ad * ad + 4 * ad + 10)) * S_in := by wr_omega
    _ = (T_qt (a, d') + 33 + qt.length +
          (specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
          specs.length * (ad * ad + 2 * ad + 5) + specs.length * (ad * ad + 4 * ad + 10)) * S_in := hexp.symm
    _ ≤ C_rq * S_in := hmul

private theorem rocFolio_time_le {C_bq : ℕ × List ℕ → ℕ} {T_qt : ℕ × ℕ → ℕ}
    {b a d' n' m' dSz S_in : ℕ}
    (hn : n' ≤ S_in) (hm : m' ≤ S_in) (hd : n' + m' + dSz + 1 ≤ S_in)
    (ha : a ≤ S_in) (hS : 1 ≤ S_in) :
    T_qt (a, d') + rocFolioTotTm C_bq b a d' n' m' dSz + 500 * S_in + 30 * a + 1000 ≤
      rocFolioBud C_bq T_qt b a d' S_in := by
  rw [rocFolioTotTm_eq, rocFolioBud_unfold]
  wr_set specs := dedupCanonSpecs a d'
  wr_set qt := rocQueryTable a d'
  wr_set ad := a + d'
  wr_set totTm := (specs.map fun s => rocQueryRowTime C_bq b a d' n' m' dSz s + 75).sum + 80
  wr_set C_rq := rocQueryFolioConst C_bq T_qt b a d'
  have htotTm_le : totTm ≤
      ((specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
        specs.length * (300 * ad * ad + 450 * ad + 1675)) * S_in + 17 * qt.length + 80 := by
    have h1 := sum_rowTime_le (C_bq := C_bq) (b := b) (a := a) (d' := d') (n' := n') (m' := m')
      (dSz := dSz) (S_in := S_in) hn hm hd hS
    dsimp only at h1
    have hsplit : ∀ (ls : List (RowSpec a d')),
        (ls.map fun s => rocQueryRowTime C_bq b a d' n' m' dSz s + 75).sum =
        (ls.map (rocQueryRowTime C_bq b a d' n' m' dSz)).sum + 75 * ls.length := by
      intro ls; induction ls with
      | nil => simp
      | cons s rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; wr_omega
    have h75 : 75 * specs.length ≤ (75 * specs.length) * S_in := Nat.le_mul_of_pos_right _ hS
    have hmul_eq :
        ((specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
          specs.length * (300 * ad * ad + 450 * ad + 1600)) * S_in + (75 * specs.length) * S_in =
        ((specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
          specs.length * (300 * ad * ad + 450 * ad + 1675)) * S_in := by ring
    dsimp only [totTm, specs, ad, qt] at *
    rw [hsplit (dedupCanonSpecs a d')]
    wr_omega
  have hTqt_le : T_qt (a, d') ≤ T_qt (a, d') * S_in := Nat.le_mul_of_pos_right _ hS
  have hqt_le : qt.length ≤ qt.length * S_in := Nat.le_mul_of_pos_right _ hS
  have htmCoeff : specs.length * (300 * ad * ad + 450 * ad + 1675) ≤
      600 * specs.length * (ad * ad + ad + 5) := by
    have hassoc : 300 * ad * ad = 300 * (ad * ad) := by ring
    have h1 : 300 * ad * ad + 450 * ad + 1675 ≤ 600 * (ad * ad + ad + 5) := by rw [hassoc]; wr_omega
    have h2 := Nat.mul_le_mul_left specs.length h1
    have hrhs : specs.length * (600 * (ad * ad + ad + 5)) =
        600 * specs.length * (ad * ad + ad + 5) := by ring
    wr_omega
  have hC_ge : (T_qt (a, d') +
      (specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
      specs.length * (300 * ad * ad + 450 * ad + 1675) + 17 * qt.length + 1610) ≤ C_rq := by
    dsimp only [C_rq, rocQueryFolioConst, specs, qt, ad] at htmCoeff ⊢; wr_omega
  have hmul := Nat.mul_le_mul_right S_in hC_ge
  have hexp : (T_qt (a, d') +
      (specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
      specs.length * (300 * ad * ad + 450 * ad + 1675) + 17 * qt.length + 1610) * S_in =
      T_qt (a, d') * S_in +
      ((specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
        specs.length * (300 * ad * ad + 450 * ad + 1675)) * S_in +
      17 * (qt.length * S_in) + 1610 * S_in := by ring
  have hsum_le : T_qt (a, d') + totTm + 500 * S_in + 30 * a + 1000 ≤
      T_qt (a, d') * S_in +
        ((specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
          specs.length * (300 * ad * ad + 450 * ad + 1675)) * S_in +
        17 * (qt.length * S_in) + 1610 * S_in := by
    have h1 : 30 * a ≤ 30 * S_in := Nat.mul_le_mul_left 30 ha
    have h2 : 17 * qt.length ≤ 17 * (qt.length * S_in) := Nat.mul_le_mul_left 17 hqt_le
    have h3 : 1080 ≤ 1080 * S_in := Nat.le_mul_of_pos_right 1080 hS
    wr_omega
  calc T_qt (a, d') + totTm + 500 * S_in + 30 * a + 1000
      ≤ T_qt (a, d') * S_in +
          ((specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
            specs.length * (300 * ad * ad + 450 * ad + 1675)) * S_in +
          17 * (qt.length * S_in) + 1610 * S_in := hsum_le
    _ = (T_qt (a, d') +
          (specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
          specs.length * (300 * ad * ad + 450 * ad + 1675) + 17 * qt.length + 1610) * S_in := hexp.symm
    _ ≤ C_rq * S_in := hmul

private theorem rocFolio_qt_cons (outPtr a d' : ℕ) :
    Assn.list outPtr (rocFolioQt a d') =
      (outPtr ↦ (rocFolioSpecs a d').length) *
      Assn.list (outPtr + 1) (rocFolioBody a d') := by
  rw [rocFolioQt_eq, rocFolioSpecs_eq, rocFolioBody_eq]
  unfold rocQueryTable
  rw [Assn.list_cons]

private theorem rocFolio_qt_hdr_block {hp outPtr : ℕ} (qtLen : ℕ)
    (h1 : hp + 2 + 2 ≤ outPtr) :
    ((hp + 2) ↦ outPtr) * ((hp + 2 + 1) ↦ qtLen) *
    Assn.block (hp + 2 + 2) (outPtr - (hp + 2 + 2)) ≤
    Assn.block (hp + 2) (outPtr - (hp + 2)) := by
  calc _ ≤ Assn.block (hp + 2) 1 * Assn.block (hp + 2 + 1) 1 *
        Assn.block (hp + 2 + 2) (outPtr - (hp + 2 + 2)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (roc_pt_le_block _ _) (roc_pt_le_block _ _)) le_rfl
    _ = Assn.block (hp + 2) (outPtr - (hp + 2)) := by
      rw [roc_block_merge2 (show 1 + 1 = 2 from rfl),
        roc_block_merge2 (show 2 + (outPtr - (hp + 2 + 2)) = outPtr - (hp + 2) by wr_omega)]

private theorem rocFolio_qt_retire {hp outPtr cur : ℕ} {qt : List ℕ}
    (h1 : hp + 2 ≤ outPtr) (h2 : outPtr + qt.length ≤ cur) :
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr qt *
    Assn.block (outPtr + qt.length) (cur - (outPtr + qt.length)) ≤
    Assn.block (hp + 2) (cur - (hp + 2)) := by
  calc _ ≤ Assn.block (hp + 2) (outPtr - (hp + 2)) *
        Assn.block outPtr qt.length *
        Assn.block (outPtr + qt.length) (cur - (outPtr + qt.length)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (list_le_block_of_len rfl)) le_rfl
    _ = Assn.block (hp + 2) (cur - (hp + 2)) := by
      rw [block_chain (show outPtr = (hp + 2) + (outPtr - (hp + 2)) by wr_omega)
          (show (outPtr - (hp + 2)) + qt.length = outPtr + qt.length - (hp + 2) by wr_omega),
        block_chain (show outPtr + qt.length = (hp + 2) + (outPtr + qt.length - (hp + 2)) by wr_omega)
          (show (outPtr + qt.length - (hp + 2)) + (cur - (outPtr + qt.length)) = cur - (hp + 2) by wr_omega)]

private theorem rocEmitQt_meets_opaque {w : ℕ} {p : Program} {emitQtP : ℕ} {T_qt : ℕ × ℕ → ℕ}
    (h : Meets w p emitQtP (partrecEmitList2Spec w (fun q => rocQueryTable q.1 q.2) T_qt)) :
    Meets w p emitQtP (partrecEmitList2Spec w (fun q => rocFolioQt q.1 q.2) T_qt) := by
  have heq : (fun q : ℕ × ℕ => rocFolioQt q.1 q.2) = fun q => rocQueryTable q.1 q.2 := by
    funext q; exact rocFolioQt_eq q.1 q.2
  rw [heq]; exact h

private def rocQueryLoopOpaqueSpec (w : ℕ) (C_bq : ℕ × List ℕ → ℕ) :
    Spec (ℕ × RocQueryCtx × ℕ × ℕ) where
  pre := fun (mode, c, outCap, remHp) args =>
    ⨆ (ctx : ℕ) (qtPtr : ℕ) (outBuf : ℕ) (hp0 : ℕ) (resPtr : ℕ) (res0 : List ℕ),
    let G' := inducedSubgraph c.J c.U
    let D' := renumberInducedTD c.U c.D
    let totSp := rocFolioTotSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D')
    let totTm := rocFolioTotTm C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D')
    ⌜args = [mode, ctx, qtPtr, outBuf, hp0, resPtr] ∧
      rocQueryCtxValid w c ∧
      folioOn c.J c.U c.S.toFinset c.d' = folio c.J c.S.toFinset c.d' ∧
      res0.length = 4 ∧
      outCap = rocFolioOutCap c.a c.d' G'.n ∧
      qtPtr + (rocFolioQt c.a c.d').length < 2 ^ w ∧
      outBuf + outCap < 2 ^ w ∧
      hp0 + totSp + remHp < 2 ^ w ∧
      resPtr + 4 < 2 ^ w ∧
      G'.n < 2 ^ w ∧ (c.a + c.d') + 1 < 2 ^ w ∧ (rocFolioSpecs c.a c.d').length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    rocQueryCtxAssn c ctx *
    Assn.list qtPtr (rocFolioQt c.a c.d') *
    Assn.free outBuf outCap *
    Assn.free hp0 (totSp + remHp) *
    Assn.list resPtr res0 *
    $ (totTm : ℤ)
  post := fun (mode, c, outCap, remHp) args endHp =>
    ⨆ (ctx : ℕ) (qtPtr : ℕ) (outBuf : ℕ) (hp0 : ℕ) (resPtr : ℕ)
      (out : List ℕ) (r2 : ℕ) (r3 : ℕ),
    let G' := inducedSubgraph c.J c.U
    let D' := renumberInducedTD c.U c.D
    let totSp := rocFolioTotSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D')
    ⌜args = [mode, ctx, qtPtr, outBuf, hp0, resPtr] ∧
      hp0 ≤ endHp ∧ endHp ≤ hp0 + totSp ∧
      out.length ≤ outCap ∧
      IsRocQueryOutput mode c.J c.S c.d' out⌝ *
    rocQueryCtxAssn c ctx *
    Assn.list qtPtr (rocFolioQt c.a c.d') *
    Assn.list outBuf out *
    Assn.free (outBuf + out.length) (outCap - out.length) *
    Assn.block hp0 (endHp - hp0) *
    Assn.free endHp remHp *
    Assn.list resPtr [out.length, endHp, r2, r3]

private theorem rocQueryLoop_meets_opaque {w : ℕ} {p : Program} {loopP : ℕ}
    {C_bq : ℕ × List ℕ → ℕ}
    (h : Meets w p loopP (rocQueryLoopSpec w C_bq)) :
    Meets w p loopP (rocQueryLoopOpaqueSpec w C_bq) := by
  obtain ⟨body, hbody, htri⟩ := h
  refine ⟨body, hbody, fun ⟨mode, c, outCap, remHp⟩ args => ?_⟩
  have hbase := htri (mode, c, outCap, remHp) args
  refine Tri.mono_post (Tri.mono_pre hbase ?_) ?_
  · intro ρ
    dsimp only [rocQueryLoopOpaqueSpec, rocQueryLoopSpec]
    refine Assn.mul_le_mul_of_le le_rfl (iSup_le fun ctx => iSup_le fun qtPtr =>
      iSup_le fun outBuf => iSup_le fun hp0 => iSup_le fun resPtr => iSup_le fun res0 => ?_)
    refine le_iSup_of_le ctx (le_iSup_of_le qtPtr (le_iSup_of_le outBuf
      (le_iSup_of_le hp0 (le_iSup_of_le resPtr (le_iSup_of_le res0 ?_)))))
    rw [rocFolioTotSp_eq, rocFolioTotTm_eq, rocFolioQt_eq, rocFolioSpecs_eq]
    refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (fun _ _ hst => ⟨⟨hst.1.1, hst.1.2.1, hst.1.2.2.1, hst.1.2.2.2.1,
          hst.1.2.2.2.2.1 ▸ rocFolio_outCap_ok c.a c.d' (inducedSubgraph c.J c.U).n,
          hst.1.2.2.2.2.2⟩, hst.2⟩) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
  · intro o ρ
    dsimp only [rocQueryLoopOpaqueSpec, rocQueryLoopSpec]
    simp only [rocFolioTotSp_eq, rocFolioQt_eq]
    exact le_rfl

/-! ## Section 2: Setup phase (`rocQueryFolioSetup`) and top-level driver (`rocQueryFolio`) -/

/-- Setup phase of `rocQueryFolio`: emits `rocQueryTable a d'` at `hp + 2`, builds the query
context via `buildCtxP`, computes `outCap` via `calcCapP`, stores `[qtPtr, outCap]` into
`ctx + 15, ctx + 16`, and returns `ctx`. -/
wram_def rocQueryFolioSetup (emitQtP buildCtxP calcCapP : ℕ)
    (b, d', jPtr, sPtr, a, udPtr, udLen, hp) {
  qtHdr := hp + 2
  cur := emitQtP(a, d', qtHdr)
  qtPtr := mem[qtHdr]
  qtLen := mem[qtHdr + 1]
  numRows := mem[qtPtr]
  ctx := buildCtxP(b, jPtr, sPtr, a, udPtr, udLen, cur)
  n' := mem[ctx + 1]
  outCap := calcCapP(a, d', n', qtLen, numRows)
  resPtr := ctx + 15
  mem[resPtr] := qtPtr
  mem[resPtr + 1] := outCap
  return ctx
}

/-- Named input for `rocQueryFolioSetupSpec` (pinned pointers). -/
private structure RocQueryFolioSetupInput where
  b : ℕ
  d' : ℕ
  J : Graph
  S : List ℕ
  U : List ℕ
  D : TreeDecomp
  jPtr : ℕ
  sPtr : ℕ
  udPtr : ℕ
  hp : ℕ
  rem : ℕ

private def rocQueryFolioSetupSpec (w : ℕ) (T_qt : ℕ × ℕ → ℕ) :
    Spec RocQueryFolioSetupInput where
  pre := fun inp args =>
    let ud := encList inp.U ++ inp.D.encode
    let G' := inducedSubgraph inp.J inp.U.toFinset
    let preSp0 := rocPreSp inp.J G' inp.D.encode.length
    let spNeed := T_qt (inp.S.length, inp.d') + preSp0 + 4
    let cost := T_qt (inp.S.length, inp.d') +
      400 * (inp.J.size + ud.length + 1) + 30 * inp.S.length + 860
    ⌜args = [inp.b, inp.d', inp.jPtr, inp.sPtr, inp.S.length, inp.udPtr, ud.length, inp.hp] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧ inp.U.Nodup ∧
      (∀ v ∈ inp.U, v < inp.J.n) ∧ inp.S.toFinset ⊆ inp.U.toFinset ∧
      inp.D.IsInducedTreeDecomp inp.J inp.U.toFinset ∧
      inp.D.WidthAtMost inp.b ∧
      inp.jPtr + inp.J.encode.length < 2 ^ w ∧
      inp.sPtr + inp.S.length < 2 ^ w ∧
      inp.udPtr + ud.length < 2 ^ w ∧
      inp.b < 2 ^ w ∧ inp.d' < 2 ^ w ∧
      rocFolioOutCap inp.S.length inp.d' G'.n < 2 ^ w ∧
      inp.hp + 2 + spNeed + inp.rem < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.sPtr inp.S *
    Assn.list inp.udPtr ud *
    Assn.free (inp.hp + 2) (spNeed + inp.rem) *
    $ (cost : ℤ)
  post := fun inp args v =>
    ⨆ (cur : ℕ) (qtPtr : ℕ),
    let ud := encList inp.U ++ inp.D.encode
    let G' := inducedSubgraph inp.J inp.U.toFinset
    let preSp0 := rocPreSp inp.J G' inp.D.encode.length
    let outCap := rocFolioOutCap inp.S.length inp.d' G'.n
    let c := rocQueryCtxOf inp.J inp.U.toFinset inp.S inp.D inp.b inp.S.length inp.d' cur
    ⌜args = [inp.b, inp.d', inp.jPtr, inp.sPtr, inp.S.length, inp.udPtr, ud.length, inp.hp] ∧
      inp.hp + 2 ≤ qtPtr ∧ qtPtr + (rocFolioQt inp.S.length inp.d').length ≤ cur ∧
      cur ≤ inp.hp + 2 + T_qt (inp.S.length, inp.d') ∧
      v = cur + preSp0 - 15 ∧
      rocQueryCtxValid w c⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.sPtr inp.S *
    Assn.list inp.udPtr ud *
    Assn.block (inp.hp + 2) (qtPtr - (inp.hp + 2)) *
    Assn.list qtPtr (rocFolioQt inp.S.length inp.d') *
    Assn.block (qtPtr + (rocFolioQt inp.S.length inp.d').length)
      (cur - (qtPtr + (rocFolioQt inp.S.length inp.d').length)) *
    rocQueryCtxAssn c v *
    rocQueryScratchAssn c cur *
    Assn.list (cur + preSp0) [qtPtr, outCap, 0, 0] *
    Assn.free (cur + preSp0 + 4) inp.rem

private theorem rocQueryFolioSetup_meets {w : ℕ} {p : Program}
    {f emitQtP buildCtxP calcCapP : ℕ} {T_qt : ℕ × ℕ → ℕ}
    (hproc : p.procs[f]? = some (rocQueryFolioSetup emitQtP buildCtxP calcCapP))
    (hemitQt : Meets w p emitQtP (partrecEmitList2Spec w (fun q => rocFolioQt q.1 q.2) T_qt))
    (hbuildCtx : Meets w p buildCtxP (rocQueryBuildCtxSpec w))
    (hcalcCap : Meets w p calcCapP (rocCalcOutCapSpec w)) :
    Meets w p f (rocQueryFolioSetupSpec w T_qt) := by
  sep_enter ⟨b, d', J, S, U, D, jPtr, sPtr, udPtr, hp, rem⟩
    with hJ hSnd hUnd hUlt hSU hD hDw hjW hsW hudW hbW hdW houtCapW hhpW hw1
  wr_set a := S.length
  wr_set ud := encList U ++ D.encode
  wr_set G' := inducedSubgraph J U.toFinset
  wr_set qt := rocFolioQt a d'
  wr_set nRows := (rocFolioSpecs a d').length
  wr_set outCap := rocFolioOutCap a d' G'.n
  wr_set preSp0 := rocPreSp J G' D.encode.length
  have hpreSp_ge : 15 ≤ preSp0 := by dsimp only [preSp0, rocPreSp]; wr_omega
  have hnRows_pos : 1 ≤ nRows := rocFolio_specs_pos a d'
  -- Step 1: Call `emitQtP`
  have hfree_emit : Assn.free (hp + 2) (T_qt (a, d') + preSp0 + 4 + rem) =
      Assn.free (hp + 2) (T_qt (a, d') + (preSp0 + 4 + rem)) := by
    rw [show T_qt (a, d') + preSp0 + 4 + rem = T_qt (a, d') + (preSp0 + 4 + rem) by wr_omega]
  sep_apply hfree_emit
  sep_step -- qtHdr := hp + 2
  sep_step from (a, d', preSp0 + 4 + rem) with hqtLo hqtHi hcurHi -- cur := emitQtP(...)
  sep_apply (rocFolio_qt_cons outPtr a d')
  sep_step -- qtPtr := mem[qtHdr]
  sep_step -- qtLen := mem[qtHdr + 1]
  sep_step -- numRows := mem[qtPtr]
  sep_apply (rocFolio_qt_cons outPtr a d').symm
  sep_apply (rocFolio_qt_hdr_block qt.length hqtLo)
  -- Split `Assn.free cur (preSp0 + 4 + rem)` into `preSp0`, 4-word `resPtr`, and `rem`
  have hfree_split : Assn.free cur (preSp0 + 4 + rem) =
      Assn.free cur preSp0 *
      ((cur + preSp0) ↦ 0) * ((cur + preSp0 + 1) ↦ 0) *
      Assn.list (cur + preSp0 + 2) [0, 0] *
      Assn.free (cur + preSp0 + 4) rem := by
    rw [show preSp0 + 4 + rem = preSp0 + (4 + rem) by wr_omega,
      Assn.free_add', Assn.free_add',
      show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl,
      Assn.free_succ, Assn.free_succ, Assn.free_succ, Assn.free_succ, Assn.free_zero,
      show cur + preSp0 + (0 + 1 + 1 + 1 + 1) = cur + preSp0 + 4 by wr_omega,
      show cur + preSp0 + 1 + 1 = cur + preSp0 + 2 by wr_omega]
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hfree_split
  -- Step 2: Call `buildCtxP`
  sep_step from (⟨b, d', J, S, U, D⟩ : RocQueryBuildCtxInput) with hctxV hctx_eq -- ctx := buildCtxP(...)
  have hctx_eq' : ctx = cur + preSp0 - 15 := hctx_eq
  rw [hctx_eq'] at *
  wr_set c := rocQueryCtxOf J U.toFinset S D b a d' cur
  have hctx_len : (rocCtxWords c).length = 15 := rfl
  sep_apply (rocQueryCtxAssn_eq_list_mul_body c (cur + preSp0 - 15))
  sep_step -- n' := mem[ctx + 1]
  have hn'_eq : n' = G'.n := by rw [hn']; rfl
  rw [hn'_eq] at *
  sep_apply (rocQueryCtxAssn_eq_list_mul_body c (cur + preSp0 - 15)).symm
  -- Step 3: Call `calcCapP` and store `[qtPtr, outCap]` into `resPtr[0..1]`
  have houtCap_w : 1 + qt.length + nRows * rocFolioPerRowW a d' G'.n < 2 ^ w := by
    rw [← rocFolioOutCap_eq a d' G'.n]; exact houtCapW
  sep_step from (a, d', G'.n, qt.length, nRows) -- outCap := calcCapP(...)
  have houtCap_eq : outCap_1 = outCap := by
    rw [houtCap_1]; exact (rocFolioOutCap_eq a d' G'.n).symm
  rw [houtCap_eq] at *
  clear houtCap_w houtCap_1 houtCap_eq
  sep_step -- resPtr := ctx + 15
  have hresPtr_eq : resPtr = cur + preSp0 := by rw [hresPtr]; wr_omega
  rw [hresPtr_eq] at *
  sep_step -- mem[resPtr] := qtPtr
  sep_step -- mem[resPtr + 1] := outCap
  have hres_fold : ((cur + preSp0) ↦ outPtr) * ((cur + preSp0 + 1) ↦ outCap) *
      Assn.list (cur + preSp0 + 2) [0, 0] =
      Assn.list (cur + preSp0) [outPtr, outCap, 0, 0] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc,
      show cur + preSp0 + 1 + 1 = cur + preSp0 + 2 by wr_omega]
  sep_apply hres_fold
  have hqtLo' : hp + 2 ≤ outPtr := by wr_omega
  sep_step -- return ctx
  dsimp only [ud] at *
  push_cast; wr_omega

/-- Full runtime MSO₂ folio query procedure:
given `[mode, b, d', jPtr, sPtr, a, udPtr, udLen, hp]`, runs `setupP` and `loopP`, writes
`(outPtr, outLen)` at `hp, hp + 1`, and returns `endHp`. -/
wram_def rocQueryFolio (setupP loopP : ℕ)
    (mode, b, d', jPtr, sPtr, a, udPtr, udLen, hp) {
  ctx := setupP(b, d', jPtr, sPtr, a, udPtr, udLen, hp)
  resPtr := ctx + 15
  qtPtr := mem[resPtr]
  outCap := mem[resPtr + 1]
  outBuf := resPtr + 4
  loopHp := outBuf + outCap
  endHp := loopP(mode, ctx, qtPtr, outBuf, loopHp, resPtr)
  outLen := mem[resPtr]
  mem[hp] := outBuf
  mem[hp + 1] := outLen
  return endHp
}

/-- Named input for `rocQueryFolioSpec`. -/
structure RocQueryFolioInput where
  mode : ℕ
  b : ℕ
  d' : ℕ
  J : Graph
  S : List ℕ
  U : List ℕ
  D : TreeDecomp
  r : ℕ

/-- Word-RAM specification of `rocQueryFolio` at machine word size `w`, parameterized by the
computable multiplier `C_rq : ℕ × ℕ × ℕ → ℕ`.

* **Arguments:** `[mode, b, d', jPtr, sPtr, S.length, udPtr, (encList U ++ D.encode).length, hp]`.
* **Budget:** `C_rq (b, S.length, d') * (J.size + (encList U ++ D.encode).length + 1)`.
* **Output:** 2-word header `(outPtr, out.length)` at `hp, hp + 1`, with `Assn.list outPtr out`
  satisfying `IsRocQueryOutput mode J S d' out` inside `[hp + 2, v)`, `v ≤ hp + bud`, preserving
  all inputs and `Assn.free v r`. -/
def rocQueryFolioSpec (w : ℕ) (C_rq : ℕ × ℕ × ℕ → ℕ) : Spec RocQueryFolioInput where
  pre := fun inp args =>
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (udPtr : ℕ) (hp : ℕ),
    let ud := encList inp.U ++ inp.D.encode
    let bud := C_rq (inp.b, inp.S.length, inp.d') * (inp.J.size + ud.length + 1)
    ⌜args = [inp.mode, inp.b, inp.d', jPtr, sPtr, inp.S.length, udPtr, ud.length, hp] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧ inp.U.Nodup ∧
      (∀ v ∈ inp.U, v < inp.J.n) ∧ inp.S.toFinset ⊆ inp.U.toFinset ∧
      inp.D.IsInducedTreeDecomp inp.J inp.U.toFinset ∧
      inp.D.WidthAtMost inp.b ∧
      folioOn inp.J inp.U.toFinset inp.S.toFinset inp.d' = folio inp.J inp.S.toFinset inp.d' ∧
      jPtr + inp.J.encode.length < 2 ^ w ∧
      sPtr + inp.S.length < 2 ^ w ∧
      udPtr + ud.length < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.b < 2 ^ w ∧ inp.d' < 2 ^ w ∧
      hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.list udPtr ud *
    Assn.free hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v =>
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (udPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    let ud := encList inp.U ++ inp.D.encode
    let bud := C_rq (inp.b, inp.S.length, inp.d') * (inp.J.size + ud.length + 1)
    ⌜args = [inp.mode, inp.b, inp.d', jPtr, sPtr, inp.S.length, udPtr, ud.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + bud ∧
      IsRocQueryOutput inp.mode inp.J inp.S inp.d' out⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.list udPtr ud *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v inp.r

private theorem rocQueryFolio_meets {w : ℕ} {p : Program}
    {f setupP loopP : ℕ}
    {C_bq : ℕ × List ℕ → ℕ} {T_qt : ℕ × ℕ → ℕ}
    (hproc : p.procs[f]? = some (rocQueryFolio setupP loopP))
    (hsetup : Meets w p setupP (rocQueryFolioSetupSpec w T_qt))
    (hloop : Meets w p loopP (rocQueryLoopOpaqueSpec w C_bq)) :
    Meets w p f (rocQueryFolioSpec w (rocFolioConstOp C_bq T_qt)) := by
  sep_enter ⟨mode, b, d', J, S, U, D, r⟩
    with hJ hSnd hUnd hUlt hSU hD hDw hfol hjW hsW hudW hmodeW hbW hdW hhpW
  wr_set a := S.length
  wr_set ud := encList U ++ D.encode
  wr_set S_in := J.size + ud.length + 1
  rw [← rocFolioBud_eq C_bq T_qt b a d' S_in] at hhpW ⊢
  wr_set bud := rocFolioBud C_bq T_qt b a d' S_in
  wr_set G' := inducedSubgraph J U.toFinset
  wr_set D' := renumberInducedTD U.toFinset D
  have hS_pos : 1 ≤ S_in := by dsimp only [S_in]; wr_omega
  have hbud_lo : 2000 ≤ bud := rocFolio_bud_lo C_bq T_qt hS_pos
  have hG'n_le : G'.n ≤ J.n := Wram.subOrigV_length_le J.n _
  have hG'm_le : G'.m ≤ J.m := by
    rw [show G'.m = (Wram.subOrigE J (fun e => decide (e.1 ∈ U.toFinset ∧ e.2 ∈ U.toFinset))).length from Wram.subGraph_m J _ _]
    exact Wram.subOrigE_length_le J _
  have hud_len : ud.length = 1 + U.length + D.encode.length := by
    unfold ud encList; simp [List.length_append]; wr_omega
  have hD_enc_len := td_encode_length_eq D
  have hD'sz : Mso.decompSize D' = Mso.decompSize D := renumberInducedTD_decompSize U.toFinset D
  have hbqSize_le : G'.n + G'.m + Mso.decompSize D' + 1 ≤ S_in := by
    dsimp only [S_in, Graph.size] at *; wr_omega
  have ha_le_S : a ≤ S_in := by
    have h1 : S.length = S.toFinset.card := (List.toFinset_card_of_nodup hSnd).symm
    have h2 : S.toFinset.card ≤ U.toFinset.card := Finset.card_le_card hSU
    have h3 : U.toFinset.card = U.length := List.toFinset_card_of_nodup hUnd
    dsimp only [a, S_in]; wr_omega
  wr_set outCap := rocFolioOutCap a d' G'.n
  wr_set totSp := rocFolioTotSp C_bq b a d' G'.n G'.m (Mso.decompSize D')
  wr_set totTm := rocFolioTotTm C_bq b a d' G'.n G'.m (Mso.decompSize D')
  wr_set preSp0 := rocPreSp J G' D.encode.length
  wr_set preSp := preSp0 + 4
  have hpreSp_le : preSp ≤ 30 * S_in := by
    dsimp only [preSp, preSp0, rocPreSp, S_in, Graph.size]; wr_omega
  have hSpace_tot : 2 + T_qt (a, d') + preSp + outCap + totSp ≤ bud :=
    rocFolio_space_le (by wr_omega) (by wr_omega) hbqSize_le hpreSp_le hS_pos
  have hTime_tot : T_qt (a, d') + totTm + 500 * S_in + 30 * a + 1000 ≤ bud :=
    rocFolio_time_le (by wr_omega) (by wr_omega) hbqSize_le ha_le_S hS_pos
  have hpreSp_ge : 15 ≤ preSp0 := by dsimp only [preSp0, rocPreSp]; wr_omega
  have had_le : (a + d') + 1 ≤ outCap := rocFolio_ad_lt_outCap a d' G'.n
  have hsp_le : (rocFolioSpecs a d').length ≤ outCap := rocFolio_specs_le_outCap a d' G'.n
  have hgn_le : G'.n ≤ outCap := rocFolio_gn_le_outCap a d' G'.n
  clear hS_pos hG'n_le hG'm_le hud_len hD_enc_len hD'sz hbqSize_le ha_le_S hpreSp_le
  -- Step 1: Split `hp, hp + 1` header and call `setupP`
  wr_set remAfter := bud - (2 + T_qt (a, d') + preSp + outCap + totSp)
  wr_set remSetup := outCap + totSp + remAfter + r
  have hhp_hdr : Assn.free hp (bud + r) =
      (hp ↦ 0) * ((hp + 1) ↦ 0) *
      Assn.free (hp + 2) (T_qt (a, d') + preSp0 + 4 + remSetup) := by
    have hsum : bud + r = ((T_qt (a, d') + preSp0 + 4 + remSetup) + 1) + 1 := by
      dsimp only [remSetup, remAfter, preSp]; wr_omega
    rw [hsum, Assn.free_succ, Assn.free_succ, mul_assoc]
  sep_apply hhp_hdr
  have hw1 : 1 < 2 ^ w := by wr_omega
  have houtCapW : rocFolioOutCap S.length d' (inducedSubgraph J U.toFinset).n < 2 ^ w := by
    change outCap < 2 ^ w; wr_omega
  have hsetupW : hp + 2 + (T_qt (S.length, d') + rocPreSp J (inducedSubgraph J U.toFinset) D.encode.length + 4) + remSetup < 2 ^ w := by
    change hp + 2 + (T_qt (a, d') + preSp0 + 4) + remSetup < 2 ^ w
    dsimp only [remSetup, remAfter, preSp]; wr_omega
  sep_step from (⟨b, d', J, S, U, D, jPtr, sPtr, udPtr, hp, remSetup⟩ : RocQueryFolioSetupInput)
    with hqtLo hqtHi hcurHi hctxV hctx_eq -- ctx := setupP(...)
  clear houtCapW hsetupW
  have hctx_eq' : ctx = cur + preSp0 - 15 := hctx_eq
  have hcurHi' : cur ≤ hp + 2 + T_qt (a, d') := hcurHi
  have hqtHi' : qtPtr + (rocFolioQt a d').length ≤ cur := hqtHi
  rw [hctx_eq'] at *
  wr_set c := rocQueryCtxOf J U.toFinset S D b a d' cur
  sep_step -- resPtr := ctx + 15
  have hresPtr_eq : resPtr = cur + preSp0 := by rw [hresPtr]; wr_omega
  rw [hresPtr_eq] at *
  sep_step -- qtPtr := mem[resPtr]
  sep_step -- outCap := mem[resPtr + 1]
  have hqtPtr_eq : qtPtr_1 = qtPtr := by rw [hqtPtr_1]; rfl
  have houtCap_eq : outCap_1 = outCap := by rw [houtCap_1]; rfl
  rw [hqtPtr_eq, houtCap_eq] at *
  sep_step -- outBuf := resPtr + 4
  have houtBuf_eq : outBuf = cur + preSp := by dsimp only [preSp]; wr_omega
  rw [houtBuf_eq] at *
  sep_step -- loopHp := outBuf + outCap
  have hloopHp_eq : loopHp = cur + preSp + outCap := by rw [hloopHp]
  rw [hloopHp_eq] at *
  -- Step 2: Split `Assn.free (cur + preSp) remSetup` and call `loopP`
  have hfree_loop : Assn.free (cur + preSp0 + 4) remSetup =
      Assn.free (cur + preSp) outCap *
      Assn.free (cur + preSp + outCap)
        (rocFolioTotSp C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n (inducedSubgraph c.J c.U).m
          (Mso.decompSize (renumberInducedTD c.U c.D)) + (remAfter + r)) := by
    have hsum : remSetup = outCap + (totSp + (remAfter + r)) := by dsimp only [remSetup]; wr_omega
    rw [hsum, Assn.free_add', show cur + preSp0 + 4 = cur + preSp by dsimp only [preSp]; wr_omega]
    rfl
  sep_apply hfree_loop
  sep_apply (show Assn.list qtPtr (rocFolioQt a d') = Assn.list qtPtr (rocFolioQt c.a c.d') from rfl)
  have hloopFol : folioOn c.J c.U c.S.toFinset c.d' = folio c.J c.S.toFinset c.d' := hfol
  have hloopResLen : [qtPtr, outCap, 0, 0].length = 4 := rfl
  have hloopCap : outCap = rocFolioOutCap c.a c.d' (inducedSubgraph c.J c.U).n := rfl
  have hloopQtW : qtPtr + (rocFolioQt c.a c.d').length < 2 ^ w := by
    change qtPtr + (rocFolioQt a d').length < 2 ^ w; wr_omega
  have hloopOutW : cur + preSp + outCap < 2 ^ w := by wr_omega
  have hloopHpW : cur + preSp + outCap +
      rocFolioTotSp C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n (inducedSubgraph c.J c.U).m
        (Mso.decompSize (renumberInducedTD c.U c.D)) + (remAfter + r) < 2 ^ w := by
    change cur + preSp + outCap + totSp + (remAfter + r) < 2 ^ w
    dsimp only [remAfter]; wr_omega
  have hloopResW : cur + preSp0 + 4 < 2 ^ w := by wr_omega
  have hloopGnW : (inducedSubgraph c.J c.U).n < 2 ^ w := by change G'.n < 2 ^ w; wr_omega
  have hloopAdW : (c.a + c.d') + 1 < 2 ^ w := by change (a + d') + 1 < 2 ^ w; wr_omega
  have hloopSpW : (rocFolioSpecs c.a c.d').length < 2 ^ w := by
    change (rocFolioSpecs a d').length < 2 ^ w; wr_omega
  sep_step from (mode, c, outCap, remAfter + r) with hloopLo hloopHi houtLe hout_ok -- endHp := loopP(...)
  clear hloopFol hloopResLen hloopCap hloopQtW hloopOutW hloopHpW hloopResW hloopGnW hloopAdW hloopSpW
  sep_apply (show Assn.list qtPtr (rocFolioQt c.a c.d') = Assn.list qtPtr (rocFolioQt a d') from rfl)
  sep_step -- outLen := mem[resPtr]
  have houtLen_eq : outLen = out.length := by rw [houtLen]; rfl
  rw [houtLen_eq] at *
  sep_step -- mem[hp] := outBuf
  sep_step -- mem[hp + 1] := outLen
  -- Step 3: Collapse scratch blocks around `Assn.list (cur + preSp) out`
  sep_apply (rocFolio_qt_retire hqtLo hqtHi')
  sep_apply (rocQueryCtx_mul_scratch_le_block J U.toFinset S D b a d' cur hJ)
  sep_apply (list_le_block_of_len (show [out.length, endHp, r2, r3].length = 4 from rfl))
  have hblk_out_tail : Assn.free (cur + preSp + out.length) (outCap - out.length) *
      Assn.block (cur + preSp + outCap) (endHp - (cur + preSp + outCap)) ≤
      Assn.block (cur + preSp + out.length) (endHp - (cur + preSp + out.length)) := by
    calc _ ≤ Assn.block (cur + preSp + out.length) (outCap - out.length) *
          Assn.block (cur + preSp + outCap) (endHp - (cur + preSp + outCap)) :=
        Assn.mul_le_mul_of_le (Assn.free_le_block _ _) le_rfl
      _ = Assn.block (cur + preSp + out.length) (endHp - (cur + preSp + out.length)) := by
        rw [show cur + preSp + outCap = (cur + preSp + out.length) + (outCap - out.length) by wr_omega]
        exact roc_block_merge2 (by wr_omega)
  have hfree_fin : Assn.free endHp (remAfter + r) ≤ Assn.free endHp r * Assn.gc := by
    rw [show remAfter + r = r + remAfter by wr_omega, Assn.free_add']
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
  have hblk_left : Assn.block (hp + 2) (cur - (hp + 2)) *
      Assn.block cur preSp0 *
      Assn.block (cur + preSp0) 4 =
      Assn.block (hp + 2) (cur + preSp - (hp + 2)) := by
    rw [block_chain (show cur = (hp + 2) + (cur - (hp + 2)) by wr_omega)
        (show cur - (hp + 2) + preSp0 = cur + preSp0 - (hp + 2) by wr_omega),
      block_chain (show cur + preSp0 = (hp + 2) + (cur + preSp0 - (hp + 2)) by wr_omega)
        (show cur + preSp0 - (hp + 2) + 4 = cur + preSp - (hp + 2) by dsimp only [preSp]; wr_omega)]
  sep_apply hblk_out_tail
  sep_apply hfree_fin
  sep_apply hblk_left
  have hpost1 : hp + 2 ≤ cur + preSp := by wr_omega
  have hpost2 : cur + preSp + out.length ≤ endHp := by wr_omega
  have hpost3 : endHp ≤ hp + rocFolioConstOp C_bq T_qt (b, a, d') * S_in := by
    rw [← rocFolioBud_eq]
    have hend_le : endHp ≤ cur + preSp + outCap + totSp := hloopHi
    wr_omega
  sep_step -- return endHp
  dsimp only [c, rocQueryCtxOf, a, ud, G', D', S_in, totTm] at hTime_tot ⊢
  push_cast; wr_omega

/-! ## Section 3: Existential module theorem `rocQueryFolio_of_bagQuery` -/

/-- **Runtime MSO₂ folio query module from `Mso.BagQueryContract`**:
links `rocEmitQueryTable_exists`, `WordRAM.Std.arrayMod`, `Wram.inducedMod`, `Wram.incMod`,
`rocRowPrepMod`, and `Mso.BagQueryContract` into a single deterministic `Module String` serving
all `(mode, b, |S|, d')` at run time in linear time and space `C_rq (b, |S|, d') * (J.size + udLen + 1)`. -/
theorem rocQueryFolio_of_bagQuery (hBQ : Mso.BagQueryContract) :
    ∃ (C_rq : ℕ × ℕ × ℕ → ℕ), Computable C_rq ∧
      ∃ (mod : Module String) (entry : String),
        mod.NoRand ∧ mod.names.Nodup ∧ entry ∈ mod.names ∧
        ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
          Meets w prog (idx entry) (rocQueryFolioSpec w C_rq) := by
  obtain ⟨C_bq, _, _, _, _, _, hCbq, _, _, _, _, bqMod, bqEntry, _, hbqNR, hbqND, _, _, hbqMeets⟩ := hBQ
  obtain ⟨T_qt, qtMod, qtEntry, hTqt, hqtNR, hqtND, _, hqtMeets⟩ := rocEmitQueryTable_exists
  let rqTop : Module String :=
    ⟨[("rq.extractWit", fun idx => rocQueryExtractWitness
        (idx "rocParseVLists") (idx "rocRunBranchBfs") (idx "rocEmitWitness")),
      ("rq.runBq", fun idx => rocQueryRunBq (idx ("bq." ++ bqEntry))),
      ("rq.emitHit", fun idx => rocQueryEmitHit (idx "copy") (idx "rq.extractWit")),
      ("rq.stepRow", fun idx => rocQueryStepRow (idx "rq.runBq") (idx "rq.emitHit")),
      ("rq.oneRow", fun idx => rocQueryOneRow (idx "rq.stepRow")),
      ("rq.loop", fun idx => rocQueryLoop (idx "rq.oneRow")),
      ("rq.pack5", fun _ => rocQueryPack5),
      ("rq.packCtx", fun idx => rocQueryPackCtx (idx "rq.pack5")),
      ("rq.buildInd", fun idx => rocQueryBuildInduced
        (idx "rocMarkVal") (idx "inducedSubgraph") (idx "rocBuildNewId") (idx "rocBuildVLabel")),
      ("rq.buildTdInc", fun idx => rocQueryBuildTdInc
        (idx "rocUnpackMappedTD") (idx "incBuild")),
      ("rq.buildCtx", fun idx => rocQueryBuildCtx
        (idx "rq.buildInd") (idx "rq.buildTdInc") (idx "rq.packCtx")),
      ("rq.calcCap", fun _ => rocCalcOutCap),
      ("rq.setup", fun idx => rocQueryFolioSetup
        (idx ("qt." ++ qtEntry)) (idx "rq.buildCtx") (idx "rq.calcCap")),
      ("rq.folio", fun idx => rocQueryFolio (idx "rq.setup") (idx "rq.loop"))]⟩
  let baseMod : Module String :=
    ⟨WordRAM.Std.arrayMod.procs ++ Wram.inducedMod.procs ++ Wram.incMod.procs ++
      rocRowPrepMod.procs ++ rqTop.procs⟩
  let mod : Module String :=
    ⟨(renameModule ("bq." ++ ·) bqMod).procs ++
      (renameModule ("qt." ++ ·) qtMod).procs ++ baseMod.procs⟩
  have hbaseNames : baseMod.names =
      ["copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice",
       "inducedSubgraph", "growEdgeKeep", "growSubgraph",
       "incCount", "incFill", "incBuild",
       "rocMarkVal", "rocMapCopy", "rocBuildNewId", "rocBuildVLabel", "rocUnpackMappedTD",
       "rocParseVLists", "gfBranchBfsOne", "rocRunBranchBfs", "rocEmitWitness",
       "rq.extractWit", "rq.runBq", "rq.emitHit", "rq.stepRow", "rq.oneRow", "rq.loop",
       "rq.pack5", "rq.packCtx", "rq.buildInd", "rq.buildTdInc", "rq.buildCtx",
       "rq.calcCap", "rq.setup", "rq.folio"] := by
    simp [baseMod, rqTop, Module.names, WordRAM.Std.arrayMod, Wram.inducedMod, Wram.incMod,
      rocRowPrepMod]
  have hbaseND : baseMod.names.Nodup := by
    rw [hbaseNames]; decide
  have hne_pref : ∀ (p s t : String), s.toList.take p.toList.length ≠ p.toList → s ≠ p ++ t := by
    intro p s t h hEq
    exact h (by rw [hEq, String.toList_append, List.take_left])
  have hbaseNoBq : ∀ s ∈ baseMod.names, s.toList.take 3 ≠ "bq.".toList := by
    rw [hbaseNames]; decide
  have hbaseNoQt : ∀ s ∈ baseMod.names, s.toList.take 3 ≠ "qt.".toList := by
    rw [hbaseNames]; decide
  have hbq_inj : Function.Injective ("bq." ++ ·) := fun a b h => by simpa using h
  have hqt_inj : Function.Injective ("qt." ++ ·) := fun a b h => by simpa using h
  have hmodNR : mod.NoRand := by
    intro q hq idx
    simp only [mod, baseMod, List.mem_append] at hq
    rcases hq with ((hq | hq) | (((hq | hq) | hq) | hq) | hq)
    · exact renameModule_noRand ("bq." ++ ·) hbqNR q hq idx
    · exact renameModule_noRand ("qt." ++ ·) hqtNR q hq idx
    · have : WordRAM.Std.arrayMod.NoRand := by unfold WordRAM.Std.arrayMod; wram_no_rand
      exact this q hq idx
    · exact Wram.inducedMod_noRand q hq idx
    · exact Wram.incMod_noRand q hq idx
    · exact rocRowPrepMod_noRand q hq idx
    · have : rqTop.NoRand := by unfold rqTop; wram_no_rand
      exact this q hq idx
  have hmodND : mod.names.Nodup := by
    have hnames : mod.names =
        (renameModule ("bq." ++ ·) bqMod).names ++
        (renameModule ("qt." ++ ·) qtMod).names ++ baseMod.names := by
      simp [mod, Module.names]
    rw [hnames, List.nodup_append, List.nodup_append]
    refine ⟨⟨renameModule_names_nodup hbq_inj hbqND, renameModule_names_nodup hqt_inj hqtND, ?_⟩,
      hbaseND, ?_⟩
    · intro x hx y hy hEq
      rw [renameModule_names, List.mem_map] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, rfl⟩ := hy
      have htake := congrArg (fun s => s.toList.take 3) hEq
      simp [String.toList_append] at htake
    · intro x hx y hy hEq
      subst hEq
      rw [List.mem_append, renameModule_names, renameModule_names, List.mem_map, List.mem_map] at hx
      rcases hx with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
      · exact hne_pref "bq." _ a (hbaseNoBq _ hy) rfl
      · exact hne_pref "qt." _ a (hbaseNoQt _ hy) rfl
  refine ⟨fun q => rocQueryFolioConst C_bq T_qt q.1 q.2.1 q.2.2,
    computable_rocQueryFolioConst hCbq hTqt, mod, "rq.folio", hmodNR, hmodND, ?_, ?_⟩
  · simp [mod, baseMod, rqTop, Module.names]
  · intro w prog idx hpl
    have hpl_bq : bqMod.Placed prog (idx ∘ ("bq." ++ ·)) :=
      placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
    have hpl_qt : qtMod.Placed prog (idx ∘ ("qt." ++ ·)) :=
      placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
    have hpl_arr : WordRAM.Std.arrayMod.Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    have hpl_ind : Wram.inducedMod.Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    have hpl_inc : Wram.incMod.Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    have hpl_prep : rocRowPrepMod.Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    have hpl_top : rqTop.Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    -- Instantiate every callee's `Meets` theorem
    have hbq_m := (hbqMeets w prog (idx ∘ ("bq." ++ ·)) hpl_bq).1
    have hqt_m := rocEmitQt_meets_opaque (hqtMeets w prog (idx ∘ ("qt." ++ ·)) hpl_qt)
    have hcopy_m : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10) :=
      copy_meets (WordRAM.Std.arrayMod_get hpl_arr (n := "copy") (s := WordRAM.Std.copy) (by simp [WordRAM.Std.arrayMod]))
    have hmark_m := rocMarkVal_meets (w := w) (hpl_prep.get (n := "rocMarkVal") (b := fun _ => rocMarkVal) (by simp [rocRowPrepMod]))
    have hmap_m := rocMapCopy_meets (w := w) (hpl_prep.get (n := "rocMapCopy") (b := fun _ => rocMapCopy) (by simp [rocRowPrepMod]))
    have hnid_m := rocBuildNewId_meets (w := w) (hpl_prep.get (n := "rocBuildNewId") (b := fun _ => rocBuildNewId) (by simp [rocRowPrepMod]))
    have hvl_m := rocBuildVLabel_meets (w := w) (hpl_prep.get (n := "rocBuildVLabel") (b := fun _ => rocBuildVLabel) (by simp [rocRowPrepMod]))
    have htd_m := rocUnpackMappedTD_meets (w := w)
      (hpl_prep.get (n := "rocUnpackMappedTD") (b := fun i => rocUnpackMappedTD (i "rocMapCopy") (i "copy")) (by simp [rocRowPrepMod]))
      hmap_m hcopy_m
    have hparse_m := rocParseVLists_meets (w := w)
      (hpl_prep.get (n := "rocParseVLists") (b := fun i => rocParseVLists (i "rocMarkVal")) (by simp [rocRowPrepMod]))
      hmark_m
    have hbfs1_m := gfBranchBfsOne_meets (w := w)
      (hpl_prep.get (n := "gfBranchBfsOne") (b := fun _ => gfBranchBfsOne) (by simp [rocRowPrepMod]))
    have hbfs_m := rocRunBranchBfs_meets (w := w)
      (hpl_prep.get (n := "rocRunBranchBfs") (b := fun i => rocRunBranchBfs (i "gfBranchBfsOne")) (by simp [rocRowPrepMod]))
      hbfs1_m
    have hemit_m := rocEmitWitness_meets (w := w)
      (hpl_prep.get (n := "rocEmitWitness") (b := fun i => rocEmitWitness (i "rocMapCopy")) (by simp [rocRowPrepMod]))
      hmap_m
    have hind_m : 1 < 2 ^ w → Meets w prog (idx "inducedSubgraph")
        ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m) := fun hw1 =>
      Wram.inducedSubgraph_meets hw1
        (hpl_ind.get (n := "inducedSubgraph") (b := fun _ => Wram.inducedSubgraph) (by simp [Wram.inducedMod]))
    have hinc_m : 1 < 2 ^ w → Meets w prog (idx "incBuild")
        ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m) := fun hw1 =>
      Wram.incBuild_meets hw1
        (hpl_inc.get (n := "incBuild") (b := fun i => Wram.incBuild (i "incCount") (i "prefixSums") (i "incFill")) (by simp [Wram.incMod]))
        (Wram.incCount_meets hw1 (hpl_inc.get (n := "incCount") (b := fun _ => Wram.incCount) (by simp [Wram.incMod])))
        (WordRAM.Std.prefixSums_meets (WordRAM.Std.arrayMod_get hpl_arr (n := "prefixSums") (s := WordRAM.Std.prefixSums) (by simp [WordRAM.Std.arrayMod])))
        (Wram.incFill_meets hw1 (hpl_inc.get (n := "incFill") (b := fun _ => Wram.incFill) (by simp [Wram.incMod])))
    have hextract_m := rocQueryExtractWitness_meets (w := w)
      (hpl_top.get (n := "rq.extractWit") (b := fun i => rocQueryExtractWitness
        (i "rocParseVLists") (i "rocRunBranchBfs") (i "rocEmitWitness")) (by simp [rqTop]))
      hparse_m hbfs_m hemit_m
    have hrunBq_m := rocQueryRunBq_meets (w := w)
      (hpl_top.get (n := "rq.runBq") (b := fun i => rocQueryRunBq (i ("bq." ++ bqEntry))) (by simp [rqTop]))
      hbq_m
    have hemitHit_m := rocQueryEmitHit_meets (w := w)
      (hpl_top.get (n := "rq.emitHit") (b := fun i => rocQueryEmitHit (i "copy") (i "rq.extractWit")) (by simp [rqTop]))
      hcopy_m hextract_m
    have hstepRow_m := rocQueryStepRow_meets (w := w)
      (hpl_top.get (n := "rq.stepRow") (b := fun i => rocQueryStepRow (i "rq.runBq") (i "rq.emitHit")) (by simp [rqTop]))
      hrunBq_m hemitHit_m
    have hone_m := rocQueryOneRow_meets (w := w)
      (hpl_top.get (n := "rq.oneRow") (b := fun i => rocQueryOneRow (i "rq.stepRow")) (by simp [rqTop]))
      hstepRow_m
    have hloop_m := rocQueryLoop_meets_opaque (rocQueryLoop_meets (w := w)
      (hpl_top.get (n := "rq.loop") (b := fun i => rocQueryLoop (i "rq.oneRow")) (by simp [rqTop]))
      hone_m)
    have hpack5_m := rocQueryPack5_meets (w := w)
      (hpl_top.get (n := "rq.pack5") (b := fun _ => rocQueryPack5) (by simp [rqTop]))
    have hpackCtx_m := rocQueryPackCtx_meets (w := w)
      (hpl_top.get (n := "rq.packCtx") (b := fun i => rocQueryPackCtx (i "rq.pack5")) (by simp [rqTop]))
      hpack5_m
    have hbuildInd_m := rocQueryBuildInduced_meets (w := w)
      (hpl_top.get (n := "rq.buildInd") (b := fun i => rocQueryBuildInduced
        (i "rocMarkVal") (i "inducedSubgraph") (i "rocBuildNewId") (i "rocBuildVLabel")) (by simp [rqTop]))
      hmark_m hind_m hnid_m hvl_m
    have hbuildTdInc_m := rocQueryBuildTdInc_meets (w := w)
      (hpl_top.get (n := "rq.buildTdInc") (b := fun i => rocQueryBuildTdInc
        (i "rocUnpackMappedTD") (i "incBuild")) (by simp [rqTop]))
      htd_m hinc_m
    have hbuildCtx_m := rocQueryBuildCtx_meets (w := w)
      (hpl_top.get (n := "rq.buildCtx") (b := fun i => rocQueryBuildCtx
        (i "rq.buildInd") (i "rq.buildTdInc") (i "rq.packCtx")) (by simp [rqTop]))
      hbuildInd_m hbuildTdInc_m hpackCtx_m
    have hcalcCap_m := rocCalcOutCap_meets (w := w)
      (hpl_top.get (n := "rq.calcCap") (b := fun _ => rocCalcOutCap) (by simp [rqTop]))
    have hsetup_m := rocQueryFolioSetup_meets (w := w)
      (hpl_top.get (n := "rq.setup") (b := fun i => rocQueryFolioSetup
        (i ("qt." ++ qtEntry)) (i "rq.buildCtx") (i "rq.calcCap")) (by simp [rqTop]))
      hqt_m hbuildCtx_m hcalcCap_m
    rw [← rocFolioConstOp_eq C_bq T_qt]
    exact rocQueryFolio_meets (w := w)
      (hpl_top.get (n := "rq.folio") (b := fun i => rocQueryFolio
        (i "rq.setup") (i "rq.loop")) (by simp [rqTop]))
      hsetup_m hloop_m

end MinorDecomp
