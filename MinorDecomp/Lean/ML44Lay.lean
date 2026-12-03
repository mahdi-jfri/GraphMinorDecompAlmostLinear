module

public import MinorDecomp.Lean.ML44Mod

/-!
# The work areas of Main Lemma 4.4 in the scratch area

The program `upMain` of Main Lemma 4.4 needs its work areas laid out (`UpWd`): a descriptor of
43 words, and about 35 arrays whose sizes depend on `k` and on the bound `s' = upBound s k` of
the torsos, and two arrays of `E` zeros. The stage spec of Main Lemma 4.4 gives a scratch area
of zero words instead. This file lays out the work areas at the start of the scratch area:

* `ml44Wd k s E sc` is the bundle, with the descriptor at `sc`, the cell `frP` at `sc + 43`, and
  the arrays from `sc + 44` on, one after the other;
* the program `ml44Lay` computes the sizes and writes the descriptor (`ml44Lay_meets`);
* zero words are a valid content of the arrays (`ml44_areas`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState DownWL HGraph

/-! ## The sizes -/

/-- `2^{2k}`, the bound on the parts of Lemma 10.1. -/
def ml44L (k : ℕ) : ℕ := 2 ^ (2 * k)

/-- `T = 3 s'^{2k}`. -/
def ml44T (k s : ℕ) : ℕ := 3 * upBound s k ^ (2 * k)

/-- `2^{2k} T`. -/
def ml44LT (k s : ℕ) : ℕ := ml44L k * ml44T k s

/-- `1 + 2^{2k} T`. -/
def ml44AM (k s : ℕ) : ℕ := 1 + ml44LT k s

/-- The size of the arrays of the boundaries of Lemma 7.4. -/
def ml44nrS (k s : ℕ) : ℕ := 2 * k * ml44AM k s + k

/-- The size of the array of the indices of Lemma 7.4. -/
def ml44niS (k s : ℕ) : ℕ := ml44AM k s + 2 * ml44T k s + 1

/-- The size of the arrays of the vertices. -/
def ml44nvS (k s : ℕ) : ℕ := 2 * k * ml44niS k s

/-- The size of the output array of Lemma 7.4. -/
def ml44noS (k s : ℕ) : ℕ :=
  (2 * Nat.choose (upBound s k + k + 1) (k + 1) - 1) * (ml44T k s + 1)

/-- `sI = r T`. -/
def ml44sI (k s : ℕ) : ℕ := 2 * k * ml44T k s

/-- `sQ = r² T`. -/
def ml44sQ (k s : ℕ) : ℕ := 2 * k * ml44sI k s

/-- The tank of one class. -/
def ml44bsz (k s : ℕ) : ℕ := 2 * ml44L k * (23 * ml44sI k s + 6 * ml44sQ k s + 10)

/-- The tank of one call of Lemma 10.1. -/
def ml44tk (k s : ℕ) : ℕ := ml44L k * ml44bsz k s

/-- **The work areas of Main Lemma 4.4** for `k` and `s`, with arrays of `E` zeros for the
hyperedges, laid out from `sc` on. -/
def ml44Wd (k s E sc : ℕ) : UpWd :=
  let L := ml44L k
  let T := ml44T k s
  let LT := ml44LT k s
  let AM := ml44AM k s
  let nrS := ml44nrS k s
  let niS := ml44niS k s
  let nvS := ml44nvS k s
  let noS := ml44noS k s
  let s1 := upBound s k
  let aP := sc + 44
  let bdAP := aP + (1 + LT + T)
  let dP := bdAP + nrS
  let xsP := dP + nrS
  let zP := xsP + nrS
  let emAP := zP + nrS
  let iP := emAP + E
  let emP := iP + niS
  let vOutP := emP + E
  let bdOutP := vOutP + nvS
  let hdrP := bdOutP + nvS
  let cP := hdrP + 2
  let cntP := cP + (T + 1)
  let mP := cntP + (s1 + 1)
  let qP := mP + 4
  let outP := qP + (T + 1)
  let posP := outP + noS
  let bestP := posP + 1
  let resP := bestP + T
  let enP := resP + 2
  let offP := enP + L
  let fP := offP + (2 + LT)
  let tP := fP + T
  let stP := tP + T
  let hP := stP + T
  let nodeOutP := hP + 4
  let gbP := nodeOutP + L
  let tcP := gbP + nvS
  let mo1P := tcP + 2 * nvS
  let mo2P := mo1P + AM
  let ohP := mo2P + AM
  let o2P := ohP + 2
  let om2P := o2P + 2
  ⟨s1, k, 2 * k, T, ml44sI k s, ml44sQ k s, ml44bsz k s, ml44tk k s, L + 2, sc + 43, aP, bdAP,
    dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP,
    enP, offP, fP, tP, stP, hP, nodeOutP, gbP, tcP, mo1P, mo2P, ohP, o2P, om2P⟩

/-- The number of words of the arrays. -/
def ml44AS (k s E : ℕ) : ℕ :=
  (1 + ml44LT k s + ml44T k s) + 4 * ml44nrS k s + 2 * E + ml44niS k s + 5 * ml44nvS k s +
    24 + 6 * ml44T k s + upBound s k + ml44noS k s + 2 * ml44L k + ml44LT k s + 2 * ml44AM k s

/-- The arrays end at `sc + 44 + ml44AS k s E`. -/
lemma ml44Wd_end (k s E sc : ℕ) : (ml44Wd k s E sc).om2P + 2 = sc + 44 + ml44AS k s E := by
  simp only [ml44Wd, ml44AS]
  wr_omega

/-! ## Zero words fill the arrays -/

lemma ml44_free_next (a n r b : ℕ) (hb : b = a + n) :
    Assn.free a (n + r) = Assn.free a n * Assn.free b r := by
  rw [Assn.free_add', hb]

lemma ml44_free_one (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  simp [Assn.free, Assn.list]

lemma ml44_free_two (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, List.replicate]

lemma ml44_free_four (a : ℕ) :
    Assn.free a 4 = (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) := by
  simp [Assn.free, Assn.list, List.replicate, Nat.add_assoc, mul_assoc]

lemma ml44_free_two_add (a n : ℕ) :
    Assn.free a (2 + n) = (a ↦ 0) * (a + 1 ↦ 0) * Assn.list (a + 2) (List.replicate n 0) := by
  rw [Assn.free_add', ml44_free_two]; rfl

set_option maxHeartbeats 2000000 in
/-- **Zero words are a valid content of the work areas**: the `ml44AS k s E` zero words from
`sc + 44` on hold the arrays of `ml44Wd k s E sc`. -/
lemma ml44_areas (k s E sc : ℕ) :
    Assn.free (sc + 44) (ml44AS k s E) ≤ (ml44Wd k s E sc).areas E := by
  wr_set wd := ml44Wd k s E sc with hwd
  wr_set L := ml44L k with hL
  wr_set T := ml44T k s with hT
  wr_set LT := ml44LT k s with hLT
  wr_set AM := ml44AM k s with hAM
  wr_set nrS := ml44nrS k s with hnrS
  wr_set niS := ml44niS k s with hniS
  wr_set nvS := ml44nvS k s with hnvS
  wr_set noS := ml44noS k s with hnoS
  have hs1 : wd.s1 = upBound s k := rfl
  have e : ml44AS k s E = 1 + ((LT + T) + (nrS + (nrS + (nrS + (nrS + (E + (niS + (E + (nvS + (nvS + (2 + ((T + 1)
      + ((wd.s1 + 1) + (4 + ((T + 1) + (noS + (1 + (T + (2 + (L + ((2 + LT) + (T + (T + (T +
      (4 + (L + (nvS + (2 * nvS + (AM + (AM + (2 + (2 + (2))))))))))))))))))))))))))))))))) := by
    unfold ml44AS; rw [hs1]; wr_omega
  rw [e]
  rw [show sc + 44 = wd.aP from rfl]
  rw [ml44_free_next wd.aP 1 _ (wd.aP + 1) rfl,
    ml44_free_next (wd.aP + 1) (LT + T) _ wd.bdAP (by simp only [hwd, ml44Wd]; wr_omega),
    ml44_free_next wd.bdAP nrS _ wd.dP rfl, ml44_free_next wd.dP nrS _ wd.xsP rfl,
    ml44_free_next wd.xsP nrS _ wd.zP rfl, ml44_free_next wd.zP nrS _ wd.emAP rfl,
    ml44_free_next wd.emAP E _ wd.iP rfl, ml44_free_next wd.iP niS _ wd.emP rfl,
    ml44_free_next wd.emP E _ wd.vOutP rfl, ml44_free_next wd.vOutP nvS _ wd.bdOutP rfl,
    ml44_free_next wd.bdOutP nvS _ wd.hdrP rfl, ml44_free_next wd.hdrP 2 _ wd.cP rfl,
    ml44_free_next wd.cP (T + 1) _ wd.cntP rfl, ml44_free_next wd.cntP (wd.s1 + 1) _ wd.mP rfl,
    ml44_free_next wd.mP 4 _ wd.qP rfl, ml44_free_next wd.qP (T + 1) _ wd.outP rfl,
    ml44_free_next wd.outP noS _ wd.posP rfl, ml44_free_next wd.posP 1 _ wd.bestP rfl,
    ml44_free_next wd.bestP T _ wd.resP rfl, ml44_free_next wd.resP 2 _ wd.enP rfl,
    ml44_free_next wd.enP L _ wd.offP rfl, ml44_free_next wd.offP (2 + LT) _ wd.fP rfl,
    ml44_free_next wd.fP T _ wd.tP rfl, ml44_free_next wd.tP T _ wd.stP rfl,
    ml44_free_next wd.stP T _ wd.hP rfl, ml44_free_next wd.hP 4 _ wd.nodeOutP rfl,
    ml44_free_next wd.nodeOutP L _ wd.gbP rfl, ml44_free_next wd.gbP nvS _ wd.tcP rfl,
    ml44_free_next wd.tcP (2 * nvS) _ wd.mo1P rfl, ml44_free_next wd.mo1P AM _ wd.mo2P rfl,
    ml44_free_next wd.mo2P AM _ wd.ohP rfl, ml44_free_next wd.ohP 2 _ wd.o2P rfl,
    ml44_free_next wd.o2P 2 _ wd.om2P rfl]
  rw [ml44_free_one wd.aP, ml44_free_two wd.hdrP, ml44_free_one wd.posP, ml44_free_two wd.resP,
    ml44_free_two_add wd.offP LT, ml44_free_four wd.hP, ml44_free_two wd.ohP,
    ml44_free_two wd.o2P, ml44_free_two wd.om2P]
  refine le_trans ?_ (wd.le_areas (E := E) (a0 := 0) (la := List.replicate (LT + T) 0)
    (lm := List.replicate 4 0) (o0 := 0) (o1 := 0) (lf := List.replicate LT 0)
    ⟨by simp only [List.length_replicate]; rfl, by simp, by simp only [List.length_replicate]; rfl⟩)
  refine le_trans ?_ (wd.le_areasK (E := E) (a0 := 0) (la := List.replicate (LT + T) 0)
    (lm := List.replicate 4 0) (o0 := 0) (o1 := 0) (lf := List.replicate LT 0)
    (wbdA := List.replicate nrS 0) (wdbuf := List.replicate nrS 0)
    (wxbuf := List.replicate nrS 0) (wzbuf := List.replicate nrS 0)
    (wibuf := List.replicate niS 0) (wvOut := List.replicate nvS 0)
    (wbdOut := List.replicate nvS 0) (wcb := List.replicate (T + 1) 0)
    (wqb := List.replicate (T + 1) 0) (wout := List.replicate noS 0)
    (wbest := List.replicate T 0) (wen := List.replicate L 0) (wF := List.replicate T 0)
    (wTw := List.replicate T 0) (wstk := List.replicate T 0) (wnodeOut := List.replicate L 0)
    (wgb := List.replicate nvS 0) (wtc := List.replicate (2 * nvS) 0)
    (wmo1 := List.replicate AM 0) (wmo2 := List.replicate AM 0) (wh0 := 0) (wh1 := 0)
    (wz0 := 0) (wb0 := 0) (wb1 := 0) (ws0 := 0) (ws1 := 0) (ws2 := 0) (ws3 := 0) (wc0 := 0)
    (wc1 := 0) (wd0 := 0) (wd1 := 0) (wg0 := 0) (wg1 := 0) ?_)
  · apply le_of_eq
    simp only [Assn.free]
    ac_rfl
  · simp only [List.length_replicate]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩

/-! ## The program -/

/-- A bound on all sizes and parameters (`UpWd.big`). -/
def ml44Big (k s : ℕ) : ℕ :=
  ml44AM k s + ml44T k s + ml44nrS k s + ml44niS k s + 2 * ml44nvS k s + ml44noS k s +
    ml44sI k s + ml44sQ k s + upBound s k + ml44L k + k + 2 * k

lemma ml44Wd_big (k s E sc : ℕ) : (ml44Wd k s E sc).big = ml44Big k s := rfl

/-- The word bounds that `ml44Lay` needs: the sizes, the tank of one call of Lemma 10.1, the
binomial coefficient of the output array of Lemma 7.4, and the end of the arrays fit below
`2 ^ w`. -/
def ml44Fits (w k s E sc : ℕ) : Prop :=
  2 * ml44Big k s + 30 < 2 ^ w ∧ ml44tk k s < 2 ^ w ∧
    (upBound s k + k + 1 + 1) * Nat.choose (upBound s k + k + 1) (k + 1) < 2 ^ w ∧
    sc + 44 + ml44AS k s E < 2 ^ w

/-- **The layout of the work areas of Main Lemma 4.4.** It computes the sizes from `k` and `s`
and writes the descriptor of `ml44Wd k s E sc` at `sc`, and returns the end of the arrays. -/
wram_def ml44Lay (powP chooseP : ℕ) (k, s, E, sc) {
  L := 1 <<< (2 * k)
  r := 2 * k
  s1 := r * (L + 1)
  s1 := s + s1
  T := powP(3, s1, r)
  sI := r * T
  sQ := r * sI
  b := (23 * sI + 6 * sQ) + 10
  bsz := (2 * L) * b
  tk := L * bsz
  LT := L * T
  AM := 1 + LT
  nrS := r * AM + k
  niS := (AM + 2 * T) + 1
  nvS := r * niS
  ch := chooseP((s1 + k) + 1, k + 1)
  noS := (2 * ch - 1) * (T + 1)
  mem[sc] := s1
  mem[sc + 1] := k
  mem[sc + 2] := r
  mem[sc + 3] := T
  mem[sc + 4] := sI
  mem[sc + 5] := sQ
  mem[sc + 6] := bsz
  mem[sc + 7] := tk
  mem[sc + 8] := L + 2
  mem[sc + 9] := sc + 43
  p := sc + 44
  mem[sc + 10] := p
  p := p + ((1 + LT) + T)
  mem[sc + 11] := p
  p := p + nrS
  mem[sc + 12] := p
  p := p + nrS
  mem[sc + 13] := p
  p := p + nrS
  mem[sc + 14] := p
  p := p + nrS
  mem[sc + 15] := p
  p := p + E
  mem[sc + 16] := p
  p := p + niS
  mem[sc + 17] := p
  p := p + E
  mem[sc + 18] := p
  p := p + nvS
  mem[sc + 19] := p
  p := p + nvS
  mem[sc + 20] := p
  p := p + 2
  mem[sc + 21] := p
  p := p + (T + 1)
  mem[sc + 22] := p
  p := p + (s1 + 1)
  mem[sc + 23] := p
  p := p + 4
  mem[sc + 24] := p
  p := p + (T + 1)
  mem[sc + 25] := p
  p := p + noS
  mem[sc + 26] := p
  p := p + 1
  mem[sc + 27] := p
  p := p + T
  mem[sc + 28] := p
  p := p + 2
  mem[sc + 29] := p
  p := p + L
  mem[sc + 30] := p
  p := p + (2 + LT)
  mem[sc + 31] := p
  p := p + T
  mem[sc + 32] := p
  p := p + T
  mem[sc + 33] := p
  p := p + T
  mem[sc + 34] := p
  p := p + 4
  mem[sc + 35] := p
  p := p + L
  mem[sc + 36] := p
  p := p + nvS
  mem[sc + 37] := p
  p := p + 2 * nvS
  mem[sc + 38] := p
  p := p + AM
  mem[sc + 39] := p
  p := p + AM
  mem[sc + 40] := p
  p := p + 2
  mem[sc + 41] := p
  p := p + 2
  mem[sc + 42] := p
  p := p + 2
  return p
}

/-- The spec of `ml44Lay`: from 43 zero words at `sc`, the descriptor of `ml44Wd k s E sc`. -/
def ml44LaySpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (k, s, E, sc) args => ⌜args = [k, s, E, sc] ∧ 1 ≤ k ∧ ml44Fits w k s E sc⌝ *
    Assn.free sc 43
  post := fun (k, s, E, sc) args r => ⌜args = [k, s, E, sc] ∧ r = sc + 44 + ml44AS k s E⌝ *
    Assn.list sc (ml44Wd k s E sc).desc

/-- The 43 zero words as the descriptor of the bundle of zeros. -/
lemma ml44_free_desc (sc : ℕ) :
    Assn.free sc 43 = Assn.list sc (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : UpWd).desc := rfl

set_option maxHeartbeats 2000000 in
theorem ml44Lay_meets {w : ℕ} {p : Program} {f powP chooseP : ℕ}
    (hp : p.procs[f]? = some (ml44Lay powP chooseP))
    (hpow : Meets w p powP ((lcPowSpec w).withCost fun x _ => 20 * x.2.2 + 20))
    (hch : Meets w p chooseP ((connChipChooseSpec w).withCost fun x _ => 30 * x.2 + 30)) :
    Meets w p f ((ml44LaySpec w).withCost fun x _ => 100 * x.1 + 700) := by
  sep_enter ⟨k, s, E, sc⟩ with hk hfit
  obtain ⟨hbig, htk, hch1, htop⟩ := hfit
  sep_apply (ml44_free_desc sc).le
  sep_apply (UpWd.desc_eq _ sc).le
  have dBig : ml44Big k s = ml44AM k s + ml44T k s + ml44nrS k s + ml44niS k s +
      2 * ml44nvS k s + ml44noS k s + ml44sI k s + ml44sQ k s + upBound s k + ml44L k + k +
      2 * k := rfl
  have dUp : upBound s k = s + 2 * k * (ml44L k + 1) := rfl
  have dAM : ml44AM k s = 1 + ml44LT k s := rfl
  have dLT : ml44LT k s = ml44L k * ml44T k s := rfl
  have dnrS : ml44nrS k s = 2 * k * ml44AM k s + k := rfl
  have dniS : ml44niS k s = ml44AM k s + 2 * ml44T k s + 1 := rfl
  have dnvS : ml44nvS k s = 2 * k * ml44niS k s := rfl
  have dsI : ml44sI k s = 2 * k * ml44T k s := rfl
  have dsQ : ml44sQ k s = 2 * k * ml44sI k s := rfl
  have dbsz : ml44bsz k s = 2 * ml44L k * (23 * ml44sI k s + 6 * ml44sQ k s + 10) := rfl
  have dtk : ml44tk k s = ml44L k * ml44bsz k s := rfl
  have dnoS : ml44noS k s = (2 * Nat.choose (upBound s k + k + 1) (k + 1) - 1) *
      (ml44T k s + 1) := rfl
  have dAS := ml44Wd_end k s E sc
  have hL1 : 1 ≤ ml44L k := Nat.one_le_two_pow
  have hb1 : 23 * ml44sI k s + 6 * ml44sQ k s + 10 ≤ ml44bsz k s := by
    rw [dbsz]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
  have hb2 : 2 * ml44L k ≤ ml44bsz k s := by
    rw [dbsz]; exact Nat.le_mul_of_pos_right _ (by wr_omega)
  have hb3 : ml44bsz k s ≤ ml44tk k s := by
    rw [dtk]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
  have hch0 : 1 ≤ Nat.choose (upBound s k + k + 1) (k + 1) := Nat.choose_pos (by wr_omega)
  have hch2 : 2 * Nat.choose (upBound s k + k + 1) (k + 1) ≤
      (upBound s k + k + 1 + 1) * Nat.choose (upBound s k + k + 1) (k + 1) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have hno1 : 2 * Nat.choose (upBound s k + k + 1) (k + 1) - 1 ≤ ml44noS k s := by
    rw [dnoS]; exact Nat.le_mul_of_pos_right _ (by wr_omega)
  have hno2 : ml44T k s + 1 ≤ ml44noS k s := by
    rw [dnoS]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
  have hku : 2 * k ≤ upBound s k := by
    rw [dUp]; have := Nat.le_mul_of_pos_right (2 * k) (show 0 < ml44L k + 1 by wr_omega); wr_omega
  have hLw : 1 <<< (2 * k) < 2 ^ w := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact lt_of_le_of_lt (show ml44L k ≤ ml44Big k s by rw [dBig]; wr_omega) (by wr_omega)
  sep_step
  have eL : L = ml44L k := by rw [hL, Nat.shiftLeft_eq, one_mul]; rfl
  subst eL
  sep_step
  sep_step
  sep_step
  subst hs1
  rw [show s + 2 * k * (ml44L k + 1) = upBound s k from rfl]
  have hT0 : 3 * upBound s k ^ (2 * k) ≤ ml44Big k s := by
    rw [dBig, show 3 * upBound s k ^ (2 * k) = ml44T k s from rfl]; wr_omega
  have hs0 : 1 ≤ upBound s k := by rw [dUp]; have := Nat.le_mul_of_pos_right (2 * k) (show 0 < ml44L k + 1 by wr_omega); wr_omega
  sep_step from ((3, upBound s k, 2 * k) : ℕ × ℕ × ℕ)
  have fT : 3 * upBound s k ^ (2 * k) = ml44T k s := rfl
  have fsI : 2 * k * ml44T k s = ml44sI k s := rfl
  have fsQ : 2 * k * ml44sI k s = ml44sQ k s := rfl
  have fbsz : 2 * ml44L k * (23 * ml44sI k s + 6 * ml44sQ k s + 10) = ml44bsz k s := rfl
  have ftk : ml44L k * ml44bsz k s = ml44tk k s := rfl
  have fLT : ml44L k * ml44T k s = ml44LT k s := rfl
  have fAM : 1 + ml44LT k s = ml44AM k s := rfl
  have fnrS : 2 * k * ml44AM k s + k = ml44nrS k s := rfl
  have fniS : ml44AM k s + 2 * ml44T k s + 1 = ml44niS k s := rfl
  have fnvS : 2 * k * ml44niS k s = ml44nvS k s := rfl
  have fnoS : (2 * Nat.choose (upBound s k + k + 1) (k + 1) - 1) * (ml44T k s + 1) =
      ml44noS k s := rfl
  subst_vars
  simp only [fT]
  iterate 10 sep_step
  subst_vars
  simp only [fsI, fsQ, fbsz, ftk, fLT, fAM, fnrS, fniS, fnvS]
  sep_step from ((upBound s k + k + 1, k + 1) : ℕ × ℕ)
  sep_step
  subst_vars
  simp only [fnoS]
  have dAS' := dAS
  simp only [ml44Wd] at dAS'
  have hL2 : ml44L k + 2 < 2 ^ w := by wr_omega
  clear dBig dUp dAM dLT dnrS dniS dnvS dsI dsQ dbsz dtk dnoS hb1 hb2 hb3 hch0 hch2 hno1 hno2
    fT fsI fsQ fbsz ftk fLT fAM fnrS fniS fnvS fnoS hT0 hs0 hL1 hL hpow hch hbig htk hch1 dAS
    hLw hku
  iterate 78 sep_step
  · subst_vars
    rw [UpWd.desc_eq]
    simp only [ml44Wd]
    refine le_trans (le_of_eq (mul_comm _ _)) ?_
    refine le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))) (le_of_eq ?_)
    simp only [mul_assoc]
  all_goals (try subst_vars); (try simp only [fsI, fsQ, fbsz, fLT, fAM, fnrS, fniS,
    fnvS]); wr_omega

end MinorDecomp
