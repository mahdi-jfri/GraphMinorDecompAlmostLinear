module

public import MinorDecomp.Nest.L107ChildEmitC
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Child Cylinder Emitters — Part D (`L107ChildEmitD`)

Emits all `1 + nSurv` chord-word parts into `encParts` via:
1. `l107EmitChordRow`: one row `r` (`d` words) of an interior cell chord matrix.
2. `l107EmitOneIntChord`: all `d * d` chord words of one interior surviving cell.
3. `l107EmitChordParts`: all `1 + nSurv` chord-word parts (`[]`, interior chords, boundary
   4-tuples).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

private lemma list_set_pref_at_ed {α : Type*} {A D : List α} {k : ℕ} {v : α}
    (hA : A.length = k) (hk : k < D.length) :
    (A ++ D.drop k).set k v = (A ++ [v]) ++ D.drop (k + 1) := by
  have hdrop : D.drop k = D[k]'hk :: D.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop, List.set_append, ite_eq_right (by wr_omega), hA, Nat.sub_self, List.set_cons_zero,
    List.append_assoc, List.singleton_append]

private lemma filter_range_succ_ed (p : ℕ → Bool) (j : ℕ) :
    (List.range (j + 1)).filter p =
      (List.range j).filter p ++ if p j then [j] else [] := by
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]
/-! ## 3. `l107EmitChordRow`, `l107EmitOneIntChord`, `l107EmitChordParts` -/

@[expose] public section

/-- Emit one row `r` (`d` words) of an interior cell's chord matrix from `refP` into `dst`. -/
wram_def l107EmitChordRow (refP, d, r, fANew, otnP, dst) {
  base := 2 + r * d
  for c in 0 .. d {
    if c == r {
      mem[dst + c] := fANew
    } else {
      x := mem[refP + base + c]
      y := mem[otnP + x]
      mem[dst + c] := y
    }
  }
  return 0
}

def l107EmitChordRowCost (d : ℕ) : ℕ := 65 * d + 35

/-- Pure row `r` of length `d` emitted by `l107EmitChordRow`. -/
def l107ChordRowList (refW : List ℕ) (d r : ℕ) (otn : List ℕ) : List ℕ :=
  (List.range d).map fun c =>
    if c = r then otn.getD (refW.getD 0 0) 0
    else otn.getD (refW.getD (2 + r * d + c) 0) 0

structure L107EmitChordRowInput where
  refW : List ℕ
  d : ℕ
  r : ℕ
  otn : List ℕ

def l107EmitChordRowSpec (w : ℕ) : Spec L107EmitChordRowInput where
  pre := fun s args =>
    let fANew := s.otn.getD (s.refW.getD 0 0) 0
    ⨆ (refP : ℕ) (otnP : ℕ) (dst : ℕ),
      ⌜args = [refP, s.d, s.r, fANew, otnP, dst] ∧ 1 < 2 ^ w ∧
        2 + s.r * s.d + s.d ≤ s.refW.length ∧
        (∀ c < s.d, c ≠ s.r → s.refW.getD (2 + s.r * s.d + c) 0 < s.otn.length) ∧
        refP + s.refW.length < 2 ^ w ∧ otnP + s.otn.length < 2 ^ w ∧ dst + s.d < 2 ^ w⌝ *
      Assn.list refP s.refW * Assn.list otnP s.otn * Assn.free dst s.d
  post := fun s args ret =>
    let fANew := s.otn.getD (s.refW.getD 0 0) 0
    ⨆ (refP : ℕ) (otnP : ℕ) (dst : ℕ),
      ⌜args = [refP, s.d, s.r, fANew, otnP, dst] ∧ ret = 0⌝ *
      Assn.list refP s.refW * Assn.list otnP s.otn *
      Assn.list dst (l107ChordRowList s.refW s.d s.r s.otn)

/-- Emit all `d * d` chord words of one interior surviving cell from `refP` into `dst`. -/
wram_def l107EmitOneIntChord (rowP : ℕ) (refP, d, otnP, dst) {
  fA := mem[refP]
  fANew := mem[otnP + fA]
  for r in 0 .. d {
    tmp := rowP(refP, d, r, fANew, otnP, dst + r * d)
    tmp := 0
  }
  return d * d
}

def l107EmitOneIntChordCost (d : ℕ) : ℕ := 70 * (d * d) + 60 * d + 50

/-- Pure flattened `d * d` chord-word list emitted by `l107EmitOneIntChord`. -/
def l107OneIntChordList (refW : List ℕ) (d : ℕ) (otn : List ℕ) : List ℕ :=
  (List.range d).flatMap fun r => l107ChordRowList refW d r otn

structure L107EmitOneIntChordInput where
  refW : List ℕ
  d : ℕ
  otn : List ℕ

def l107EmitOneIntChordSpec (w : ℕ) : Spec L107EmitOneIntChordInput where
  pre := fun s args => ⨆ (refP : ℕ) (otnP : ℕ) (dst : ℕ),
    ⌜args = [refP, s.d, otnP, dst] ∧ 1 < 2 ^ w ∧
      2 + s.d * s.d ≤ s.refW.length ∧
      s.refW.getD 0 0 < s.otn.length ∧
      (∀ r < s.d, ∀ c < s.d, c ≠ r → s.refW.getD (2 + r * s.d + c) 0 < s.otn.length) ∧
      refP + s.refW.length < 2 ^ w ∧ otnP + s.otn.length < 2 ^ w ∧
      dst + s.d * s.d < 2 ^ w⌝ *
    Assn.list refP s.refW * Assn.list otnP s.otn * Assn.free dst (s.d * s.d)
  post := fun s args ret => ⨆ (refP : ℕ) (otnP : ℕ) (dst : ℕ),
    ⌜args = [refP, s.d, otnP, dst] ∧ ret = s.d * s.d⌝ *
    Assn.list refP s.refW * Assn.list otnP s.otn *
    Assn.list dst (l107OneIntChordList s.refW s.d s.otn)

/-- Emit all `1 + nSurv` chord-word parts into `outP + cur`, writing `1 + nSurv` end offsets at
`hdrP .. hdrP + nSurv`. Returns the updated `cur`. -/
wram_def l107EmitChordParts (oneIntP : ℕ)
    (sphP, nCells, survKsP, isIntP, nSurv, otnP, Fc, outP, hdrP, cur0) {
  cur := cur0
  mem[hdrP] := cur
  bp := 0
  for j in 0 .. nSurv {
    ii := mem[isIntP + j]
    if ii == 1 {
      k := mem[survKsP + j]
      cS := mem[sphP + 4 + k]
      d := mem[sphP + cS]
      refS := mem[sphP + 4 + nCells + k]
      len := oneIntP(sphP + refS, d, otnP, outP + cur)
      cur := cur + len
      mem[hdrP + 1 + j] := cur
    } else {
      a := Fc + 4 * bp
      mem[outP + cur] := a
      mem[outP + cur + 1] := a
      mem[outP + cur + 2] := a + 1
      mem[outP + cur + 3] := a + 1
      cur := cur + 4
      bp := bp + 1
      mem[hdrP + 1 + j] := cur
    }
  }
  return cur
}

def l107EmitChordPartsCost (flatLen nSurv : ℕ) : ℕ := 135 * flatLen + 260 * nSurv + 60

/-- Expected `1 + nSurv` chord-word parts emitted by `l107EmitChordParts`. -/
def l107ChordPartsList (sphParts : List (List ℕ)) (nCells : ℕ) (survKs isIntW otn : List ℕ)
    (Fc : ℕ) : List (List ℕ) :=
  let bdryCnt := fun j => ((List.range j).filter fun i => isIntW.getD i 0 != 1).length
  [] :: List.ofFn fun j : Fin survKs.length =>
    if isIntW.getD j.1 0 = 1 then
      let k := survKs.getD j.1 0
      let d := (sphParts.getD (3 + k) []).getD 0 0
      l107OneIntChordList (sphParts.getD (3 + nCells + k) []) d otn
    else
      l107ChildBdryChordWords Fc (bdryCnt j.1)

structure L107EmitChordPartsInput where
  sphParts : List (List ℕ)
  nCells : ℕ
  survKs : List ℕ
  isIntW : List ℕ
  otn : List ℕ
  Fc : ℕ
  cur0 : ℕ
  cap : ℕ

def l107EmitChordPartsSpec (w : ℕ) : Spec L107EmitChordPartsInput where
  pre := fun s args =>
    let sphW := encParts s.sphParts
    let nSurv := s.survKs.length
    let ps := l107ChordPartsList s.sphParts s.nCells s.survKs s.isIntW s.otn s.Fc
    ⨆ (sphP : ℕ) (survKsP : ℕ) (isIntP : ℕ) (otnP : ℕ) (outP : ℕ) (hdrP : ℕ),
      ⌜args = [sphP, s.nCells, survKsP, isIntP, nSurv, otnP, s.Fc, outP, hdrP, s.cur0] ∧
        1 < 2 ^ w ∧ s.isIntW.length = nSurv ∧ ps.flatten.length ≤ s.cap ∧
        s.Fc + 4 * nSurv + 2 < 2 ^ w ∧
        (∀ j < nSurv, s.isIntW.getD j 0 = 1 →
          let k := s.survKs.getD j 0
          let cP := s.sphParts.getD (3 + k) []
          let rP := s.sphParts.getD (3 + s.nCells + k) []
          let d := cP.getD 0 0
          k < s.nCells ∧ 3 + s.nCells + k < s.sphParts.length ∧
          0 < cP.length ∧ 2 + d * d ≤ rP.length ∧
          rP.getD 0 0 < s.otn.length ∧
          ∀ r < d, ∀ c < d, c ≠ r → rP.getD (2 + r * d + c) 0 < s.otn.length) ∧
        sphP + sphW.length < 2 ^ w ∧ survKsP + nSurv < 2 ^ w ∧ isIntP + nSurv < 2 ^ w ∧
        otnP + s.otn.length < 2 ^ w ∧
        outP + s.cur0 + s.cap < 2 ^ w ∧ hdrP + (1 + nSurv) < 2 ^ w⌝ *
      Assn.list sphP sphW * Assn.list survKsP s.survKs * Assn.list isIntP s.isIntW *
      Assn.list otnP s.otn * Assn.free (outP + s.cur0) s.cap * Assn.free hdrP (1 + nSurv)
  post := fun s args ret =>
    let sphW := encParts s.sphParts
    let nSurv := s.survKs.length
    let ps := l107ChordPartsList s.sphParts s.nCells s.survKs s.isIntW s.otn s.Fc
    ⨆ (sphP : ℕ) (survKsP : ℕ) (isIntP : ℕ) (otnP : ℕ) (outP : ℕ) (hdrP : ℕ),
      ⌜args = [sphP, s.nCells, survKsP, isIntP, nSurv, otnP, s.Fc, outP, hdrP, s.cur0] ∧
        ret = s.cur0 + ps.flatten.length⌝ *
      Assn.list sphP sphW * Assn.list survKsP s.survKs * Assn.list isIntP s.isIntW *
      Assn.list otnP s.otn *
      Assn.list (outP + s.cur0) ps.flatten *
      Assn.free (outP + s.cur0 + ps.flatten.length) (s.cap - ps.flatten.length) *
      Assn.list hdrP (partEnds s.cur0 ps)

end

public theorem l107EmitChordRow_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107EmitChordRow) :
    Meets w p f ((l107EmitChordRowSpec w).withCost fun s _ => l107EmitChordRowCost s.d) := by
  sep_enter s with hw1 hlen hdom hrefP hotnP hdst
  rcases s with ⟨refW, d, r, otn⟩
  dsimp only [l107EmitChordRowCost, l107ChordRowList] at *
  let fANew := otn.getD (refW.getD 0 0) 0
  let g := fun c => if c = r then fANew else otn.getD (refW.getD (2 + r * d + c) 0) 0
  let D := List.replicate d 0
  have hDlen : D.length = d := List.length_replicate
  have hinitD : Assn.free dst d = Assn.list dst ((List.range 0).map g ++ D.drop 0) := by
    simp [Assn.free, D]
  sep_apply hinitD
  sep_step
  sep_for (fun c (st : ℕ × ℕ) =>
    ⟨[refP, d, r, fANew, otnP, dst, 2 + r * d, c, st.1, st.2],
     c ≤ d,
     50 * (d - c) + 12,
     [Assn.list refP refW, Assn.list otnP otn,
      Assn.list dst ((List.range c).map g ++ D.drop c)]⟩) with st
  · have hc : c < d := by wr_omega
    sep_step
    · have hgc : fANew = g c := by simp [g, *]
      have hset : ((List.range c).map g ++ D.drop c).set c (g c) =
          (List.range (c + 1)).map g ++ D.drop (c + 1) := by
        rw [list_set_pref_at_ed (by simp) (by rw [hDlen]; exact hc),
          List.range_succ, List.map_append, List.map_singleton]
      sep_step; rw [hgc, hset]
    · have hne : c ≠ r := by wr_omega
      have hidx : r * d + c + 2 < refW.length := by wr_omega
      have hidx2 : 2 + r * d + c = r * d + c + 2 := by wr_omega
      have hx_lt : refW[r * d + c + 2]'hidx < otn.length := by
        have := hdom c hc hne; rw [hidx2, List.getD_eq_getElem refW 0 hidx] at this; exact this
      have hgc : otn[refW[r * d + c + 2]'hidx]'hx_lt = g c := by
        simp only [g, ite_eq_right hne, hidx2]
        rw [← List.getD_eq_getElem otn 0 hx_lt, ← List.getD_eq_getElem refW 0 hidx]
      have hset : ((List.range c).map g ++ D.drop c).set c (g c) =
          (List.range (c + 1)).map g ++ D.drop (c + 1) := by
        rw [list_set_pref_at_ed (by simp) (by rw [hDlen]; exact hc),
          List.range_succ, List.map_append, List.map_singleton]
      sep_step; (try subst x)
      sep_step; (try subst y)
      sep_step
  · simp only [D, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_step

private lemma oneIntChord_take_len (refW : List ℕ) (d : ℕ) (otn : List ℕ) (r : ℕ) :
    ((List.range r).flatMap fun i => l107ChordRowList refW d i otn).length = r * d := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
    simp only [l107ChordRowList, List.length_map, List.length_range, Nat.succ_mul]

public theorem l107EmitOneIntChord_meets {w : ℕ} {p : Program} {f rowP : ℕ}
    (hp : p.procs[f]? = some (l107EmitOneIntChord rowP))
    (hrow : Meets w p rowP ((l107EmitChordRowSpec w).withCost fun s _ => l107EmitChordRowCost s.d)) :
    Meets w p f ((l107EmitOneIntChordSpec w).withCost fun s _ => l107EmitOneIntChordCost s.d) := by
  sep_enter s with hw1 hlen hfA hdom hrefP hotnP hdst
  rcases s with ⟨refW, d, otn⟩
  dsimp only [l107EmitOneIntChordCost, l107EmitChordRowCost] at *
  let pref := fun r => (List.range r).flatMap fun i => l107ChordRowList refW d i otn
  have hprefL : ∀ r, (pref r).length = r * d := oneIntChord_take_len refW d otn
  have hfA0_lt : 0 < refW.length := by wr_omega
  have hfA_eq : refW[0]'hfA0_lt = refW.getD 0 0 := (List.getD_eq_getElem refW 0 hfA0_lt).symm
  have hfANew_eq : otn[refW.getD 0 0]'hfA = otn.getD (refW.getD 0 0) 0 :=
    (List.getD_eq_getElem otn 0 hfA).symm
  have hinitD : Assn.free dst (d * d) =
      Assn.list dst (pref 0) * Assn.free (dst + 0 * d) (d * d - 0 * d) := by
    simp [pref]
  sep_apply hinitD
  sep_step; rw [hfA_eq]
  sep_step; (try subst fANew); rw [hfANew_eq]
  sep_for (fun r (tmp : ℕ) =>
    ⟨[refP, d, otnP, dst, refW.getD 0 0, otn.getD (refW.getD 0 0) 0, r, tmp],
     r ≤ d,
     70 * ((d - r) * d) + 45 * (d - r) + 12,
     [Assn.list refP refW, Assn.list otnP otn,
      Assn.list dst (pref r), Assn.free (dst + r * d) (d * d - r * d)]⟩) with tmp
  · have hr : r < d := by wr_omega
    have hr1_le : (r + 1) * d ≤ d * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hr)
    have hrow_le : 2 + r * d + d ≤ refW.length := by
      have : r * d + d = (r + 1) * d := by rw [Nat.succ_mul]
      wr_omega
    have hfree_sp : Assn.free (dst + r * d) (d * d - r * d) =
        Assn.free (dst + r * d) d * Assn.free (dst + (r + 1) * d) (d * d - (r + 1) * d) := by
      have h1 : dst + r * d + d = dst + (r + 1) * d := by rw [Nat.succ_mul]; wr_omega
      rw [← h1, ← l107_free_split (dst + r * d) d (d * d - (r + 1) * d)]
      congr 1; rw [Nat.succ_mul]; wr_omega
    have hcost_step : (d - r) * d = (d - (r + 1)) * d + d := by
      have : d - r = (d - (r + 1)) + 1 := by wr_omega
      rw [this, Nat.succ_mul]
    have hdst_r : dst + r * d + d < 2 ^ w := by
      have : r * d + d = (r + 1) * d := by rw [Nat.succ_mul]
      wr_omega
    have hdom_r := hdom r hr
    have hmerge : Assn.list dst (pref r) * Assn.list (dst + r * d) (l107ChordRowList refW d r otn) =
        Assn.list dst (pref (r + 1)) := by
      dsimp only [pref]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append,
        oneIntChord_take_len]
    sep_apply hfree_sp
    sep_step from (⟨refW, d, r, otn⟩ : L107EmitChordRowInput)
    sep_apply hmerge
    sep_step
  · have hf0 : Assn.free (dst + d * d) (d * d - d * d) = Assn.emp := by
      rw [Nat.sub_self]; rfl
    sep_apply hf0
    sep_step

public theorem l107EmitChordParts_meets {w : ℕ} {p : Program} {f oneIntP : ℕ}
    (hp : p.procs[f]? = some (l107EmitChordParts oneIntP))
    (hone : Meets w p oneIntP ((l107EmitOneIntChordSpec w).withCost fun s _ =>
      l107EmitOneIntChordCost s.d)) :
    Meets w p f ((l107EmitChordPartsSpec w).withCost fun s _ =>
      l107EmitChordPartsCost
        (l107ChordPartsList s.sphParts s.nCells s.survKs s.isIntW s.otn s.Fc).flatten.length
        s.survKs.length) := by
  sep_enter s with hw1 hisL hcap hFcB hdom hsphP hskP hisP hotnP houtP hhdrP
  rcases s with ⟨sphParts, nCells, survKs, isIntW, otn, Fc, cur0, cap⟩
  dsimp only [l107EmitChordPartsCost, l107EmitOneIntChordCost] at *
  let sphW := encParts sphParts
  let nSurv := survKs.length
  let bdryCnt := fun j => ((List.range j).filter fun i => isIntW.getD i 0 != 1).length
  let tailPs : List (List ℕ) := List.ofFn fun j : Fin nSurv =>
    if isIntW.getD j.1 0 = 1 then
      let k := survKs.getD j.1 0
      let d := (sphParts.getD (3 + k) []).getD 0 0
      l107OneIntChordList (sphParts.getD (3 + nCells + k) []) d otn
    else l107ChildBdryChordWords Fc (bdryCnt j.1)
  have htL : tailPs.length = nSurv := List.length_ofFn
  have hps_eq : l107ChordPartsList sphParts nCells survKs isIntW otn Fc = [] :: tailPs := rfl
  have hflat_eq : (l107ChordPartsList sphParts nCells survKs isIntW otn Fc).flatten =
      tailPs.flatten := by simp [hps_eq]
  have hcap' : tailPs.flatten.length ≤ cap := by rwa [hflat_eq] at hcap
  rw [hflat_eq]
  let pref := fun j => (tailPs.take j).flatten
  have hpref0 : (pref 0).length = 0 := by simp [pref]
  have hpref_le : ∀ j ≤ nSurv, (pref j).length ≤ tailPs.flatten.length := by
    intro j hj
    have hsp : tailPs = tailPs.take j ++ tailPs.drop j := (List.take_append_drop j tailPs).symm
    conv_rhs => rw [hsp, List.flatten_append]
    simp only [List.length_append]; dsimp only [pref]; wr_omega
  have hbc_le : ∀ j ≤ nSurv, bdryCnt j ≤ j := fun j _ => by
    simpa [bdryCnt] using List.length_filter_le (fun i => isIntW.getD i 0 != 1) (List.range j)
  let D := List.replicate nSurv 0
  have hDlen : D.length = nSurv := List.length_replicate
  have hinitO : Assn.free (outP + cur0) cap =
      Assn.list (outP + cur0) (pref 0) * Assn.free (outP + cur0 + (pref 0).length) (cap - (pref 0).length) := by
    have h0 : pref 0 = [] := by simp [pref]
    rw [h0, List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil, one_mul]
  have hinitH : Assn.free hdrP (1 + nSurv) =
      (hdrP ↦ 0) * Assn.list (hdrP + 1) (partEnds cur0 (tailPs.take 0) ++ D.drop 0) := by
    rw [l107_free_split hdrP 1 nSurv]; simp [Assn.free, partEnds_nil, D]
  sep_apply hinitO; sep_apply hinitH
  sep_step; sep_step; sep_step
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[sphP, nCells, survKsP, isIntP, nSurv, otnP, Fc, outP, hdrP, cur0,
      cur0 + (pref j).length, bdryCnt j, j,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
     j ≤ nSurv,
     135 * (tailPs.flatten.length - (pref j).length) + 245 * (nSurv - j) + 12,
     [Assn.list sphP sphW, Assn.list survKsP survKs, Assn.list isIntP isIntW,
      Assn.list otnP otn, hdrP ↦ cur0,
      Assn.list (outP + cur0) (pref j),
      Assn.free (outP + cur0 + (pref j).length) (cap - (pref j).length),
      Assn.list (hdrP + 1) (partEnds cur0 (tailPs.take j) ++ D.drop j)]⟩) with st
  · have hj : j < nSurv := by wr_omega
    have hbc_j : bdryCnt j ≤ j := hbc_le j (by wr_omega)
    have hhdrL : (partEnds cur0 (tailPs.take j) ++ D.drop j).length = nSurv := by
      rw [List.length_append, partEnds_length, List.length_take, htL, List.length_drop, hDlen]; wr_omega
    sep_step
    sep_step
    · have h1 : isIntW.getD j 0 = 1 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hbc_succ : bdryCnt (j + 1) = bdryCnt j := by
        have hbn : (isIntW.getD j 0 != 1) = false := bne_eq_false_iff_eq.mpr h1
        dsimp only [bdryCnt]; rw [filter_range_succ_ed, hbn]; simp
      obtain ⟨hk_nC, href_lt, hc_pos, hr_len, hr0_lt, hr_dom⟩ := hdom j hj h1
      let k0 := survKs.getD j 0
      let cP := sphParts.getD (3 + k0) []
      let rP := sphParts.getD (3 + nCells + k0) []
      let d0 := cP.getD 0 0
      let chList := l107OneIntChordList rP d0 otn
      have hchL : chList.length = d0 * d0 := oneIntChord_take_len rP d0 otn d0
      have hk_eq : survKs[j]'hj = k0 := (List.getD_eq_getElem _ _ hj).symm
      have hc_lt : 3 + k0 < sphParts.length := by wr_omega
      have hcS_idx : k0 + 4 < sphW.length := by
        have := parts_length_le_encParts sphParts; dsimp only [sphW]; wr_omega
      have hcS_val : sphW[k0 + 4]'hcS_idx = partStart sphParts (3 + k0) := by
        rw [← List.getD_eq_getElem sphW 0 hcS_idx]
        have : k0 + 4 = (3 + k0) + 1 := by wr_omega
        rw [this]; exact encParts_getD_start sphParts (by wr_omega)
      have hc0_lt : partStart sphParts (3 + k0) < sphW.length := by
        have h1' := partStart_add_le sphParts hc_lt
        have hc_pos' : 0 < (sphParts.getD (3 + k0) []).length := hc_pos
        dsimp only [sphW]; wr_omega
      have hc0_val : sphW[partStart sphParts (3 + k0)]'hc0_lt = d0 := by
        rw [← List.getD_eq_getElem sphW 0 hc0_lt]
        simpa [d0, cP] using encParts_getD_part sphParts hc_lt hc_pos
      have hrefS_idx : nCells + k0 + 4 < sphW.length := by
        have := parts_length_le_encParts sphParts; dsimp only [sphW]; wr_omega
      have hrefS_val : sphW[nCells + k0 + 4]'hrefS_idx = partStart sphParts (3 + nCells + k0) := by
        rw [← List.getD_eq_getElem sphW 0 hrefS_idx]
        have : nCells + k0 + 4 = (3 + nCells + k0) + 1 := by wr_omega
        rw [this]; exact encParts_getD_start sphParts (by wr_omega)
      have htj : tailPs[j]'(htL.symm ▸ hj) = chList := by
        simp only [tailPs, List.getElem_ofFn, h1, ↓reduceIte, chList, rP, d0, cP, k0]
      have htake_succ : tailPs.take (j + 1) = tailPs.take j ++ [chList] := by
        rw [List.take_succ_eq_append_getElem (htL.symm ▸ hj), htj]
      have hpref_succ : pref (j + 1) = pref j ++ chList := by
        simp [pref, htake_succ, List.flatten_append]
      have hpref_add : (pref (j + 1)).length = (pref j).length + d0 * d0 := by
        rw [hpref_succ, List.length_append, hchL]
      have hpref_le1 : (pref (j + 1)).length ≤ tailPs.flatten.length := hpref_le (j + 1) (by wr_omega)
      have hfocus := assn_list_encParts_focus sphP sphParts href_lt
      have hfree_sp : Assn.free (outP + cur0 + (pref j).length) (cap - (pref j).length) =
          Assn.free (outP + (cur0 + (pref j).length)) (d0 * d0) *
          Assn.free (outP + cur0 + (pref (j + 1)).length) (cap - (pref (j + 1)).length) := by
        have h1' : outP + cur0 + (pref j).length = outP + (cur0 + (pref j).length) := by wr_omega
        have h2' : outP + (cur0 + (pref j).length) + d0 * d0 = outP + cur0 + (pref (j + 1)).length := by wr_omega
        rw [h1', ← h2', ← l107_free_split (outP + (cur0 + (pref j).length)) (d0 * d0) (cap - (pref (j + 1)).length)]
        congr 1; wr_omega
      have hsetH : (partEnds cur0 (tailPs.take j) ++ D.drop j).set j (cur0 + (pref (j + 1)).length) =
          partEnds cur0 (tailPs.take (j + 1)) ++ D.drop (j + 1) := by
        rw [list_set_pref_at_ed (by rw [partEnds_length, List.length_take, htL]; wr_omega)
            (by rw [hDlen]; exact hj),
          htake_succ, partEnds_snoc]
        congr 2; congr 1
        have hfl : ((tailPs.take j).map List.length).sum = (pref j).length := by
          dsimp only [pref]; rw [List.length_flatten]
        rw [hpref_add, hchL, hfl]; wr_omega
      have hd_le_dd : d0 ≤ d0 * d0 := Nat.le_mul_self d0
      sep_step; rw [hk_eq]
      sep_step; (try subst cS); rw [hcS_val]
      sep_step; (try subst d); rw [hc0_val]
      sep_step; (try subst refS); rw [hrefS_val]
      sep_apply hfocus
      sep_apply hfree_sp
      have hrP_b : sphP + partStart sphParts (3 + nCells + k0) + rP.length < 2 ^ w := by
        have h1' := partStart_add_le sphParts href_lt
        change partStart sphParts (3 + nCells + k0) + rP.length ≤ (encParts sphParts).length at h1'
        wr_omega
      sep_step from (⟨rP, d0, otn⟩ : L107EmitOneIntChordInput)
      sep_apply hfocus.symm
      have hmerge : Assn.list (outP + cur0) (pref j) *
          Assn.list (outP + (cur0 + (pref j).length)) chList =
          Assn.list (outP + cur0) (pref (j + 1)) := by
        rw [hpref_succ, Assn.list_append, show outP + cur0 + (pref j).length =
          outP + (cur0 + (pref j).length) by wr_omega]
      sep_apply hmerge
      sep_step
      sep_step
      · subst cur
        rw [show cur0 + (pref j).length + d0 * d0 = cur0 + (pref (j + 1)).length by wr_omega]
        exact hsetH
    · have hne1 : isIntW.getD j 0 ≠ 1 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hbc_succ : bdryCnt (j + 1) = bdryCnt j + 1 := by
        have hbn : (isIntW.getD j 0 != 1) = true := bne_iff_ne.mpr hne1
        dsimp only [bdryCnt]; rw [filter_range_succ_ed, hbn]; simp
      let a0 := Fc + 4 * bdryCnt j
      let chList := l107ChildBdryChordWords Fc (bdryCnt j)
      have htj : tailPs[j]'(htL.symm ▸ hj) = chList := by
        simp only [tailPs, List.getElem_ofFn, ite_eq_right hne1, chList]
      have htake_succ : tailPs.take (j + 1) = tailPs.take j ++ [chList] := by
        rw [List.take_succ_eq_append_getElem (htL.symm ▸ hj), htj]
      have hpref_succ : pref (j + 1) = pref j ++ chList := by
        simp [pref, htake_succ, List.flatten_append]
      have hpref_add : (pref (j + 1)).length = (pref j).length + 4 := by
        rw [hpref_succ, List.length_append]; simp [chList, l107ChildBdryChordWords]
      have hpref_le1 : (pref (j + 1)).length ≤ tailPs.flatten.length := hpref_le (j + 1) (by wr_omega)
      have hfree_sp : Assn.free (outP + cur0 + (pref j).length) (cap - (pref j).length) =
          (outP + (cur0 + (pref j).length) ↦ 0) *
          (outP + (cur0 + (pref j).length) + 1 ↦ 0) *
          (outP + (cur0 + (pref j).length) + 2 ↦ 0) *
          (outP + (cur0 + (pref j).length) + 3 ↦ 0) *
          Assn.free (outP + cur0 + (pref (j + 1)).length) (cap - (pref (j + 1)).length) := by
        have h1' : outP + cur0 + (pref j).length = outP + (cur0 + (pref j).length) := by wr_omega
        have h4 : cap - (pref j).length = 1 + (1 + (1 + (1 + (cap - (pref (j + 1)).length)))) := by wr_omega
        rw [h1', h4, l107_free_split _ 1, l107_free_split _ 1, l107_free_split _ 1, l107_free_split _ 1]
        simp only [Assn.free, List.replicate_one, Assn.list_singleton, ← mul_assoc]
        have ha2 : outP + (cur0 + (pref j).length) + 1 + 1 = outP + (cur0 + (pref j).length) + 2 := by wr_omega
        have ha3 : outP + (cur0 + (pref j).length) + 1 + 1 + 1 = outP + (cur0 + (pref j).length) + 3 := by wr_omega
        have ha4 : outP + (cur0 + (pref j).length) + 1 + 1 + 1 + 1 = outP + cur0 + (pref (j + 1)).length := by wr_omega
        rw [ha2, ha3, ha4]
      have hsetH : (partEnds cur0 (tailPs.take j) ++ D.drop j).set j (cur0 + (pref (j + 1)).length) =
          partEnds cur0 (tailPs.take (j + 1)) ++ D.drop (j + 1) := by
        rw [list_set_pref_at_ed (by rw [partEnds_length, List.length_take, htL]; wr_omega)
            (by rw [hDlen]; exact hj),
          htake_succ, partEnds_snoc]
        congr 2; congr 1
        have hfl : ((tailPs.take j).map List.length).sum = (pref j).length := by
          dsimp only [pref]; rw [List.length_flatten]
        rw [hpref_add, hfl]; simp [chList, l107ChildBdryChordWords]; wr_omega
      sep_apply hfree_sp
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      have hmerge : Assn.list (outP + cur0) (pref j) *
          (outP + (cur0 + (pref j).length) ↦ Fc + 4 * bdryCnt j) *
          (outP + (cur0 + (pref j).length) + 1 ↦ Fc + 4 * bdryCnt j) *
          (outP + (cur0 + (pref j).length) + 2 ↦ Fc + 4 * bdryCnt j + 1) *
          (outP + (cur0 + (pref j).length) + 3 ↦ Fc + 4 * bdryCnt j + 1) =
          Assn.list (outP + cur0) (pref (j + 1)) := by
        rw [hpref_succ, Assn.list_append]
        simp only [chList, l107ChildBdryChordWords, Assn.list_cons, Assn.list_nil, mul_one, ← mul_assoc]
        have hb0 : outP + cur0 + (pref j).length = outP + (cur0 + (pref j).length) := by wr_omega
        have hb1 : outP + (cur0 + (pref j).length) + 1 + 1 = outP + (cur0 + (pref j).length) + 2 := by wr_omega
        have hb2 : outP + (cur0 + (pref j).length) + 1 + 1 + 1 = outP + (cur0 + (pref j).length) + 3 := by wr_omega
        rw [hb0, hb1, hb2]
      sep_apply hmerge
      sep_step
      sep_step
      sep_step
      · subst cur
        rw [show cur0 + (pref j).length + 4 = cur0 + (pref (j + 1)).length by wr_omega]
        exact hsetH
  · have htake_all : tailPs.take nSurv = tailPs := List.take_of_length_le (le_of_eq htL)
    have hD0 : D.drop nSurv = [] := by simp [D]
    have hpref_all : pref nSurv = tailPs.flatten := by simp [pref, htake_all]
    have hhdr_join : (hdrP ↦ cur0) *
        Assn.list (hdrP + 1) (partEnds cur0 (tailPs.take nSurv) ++ D.drop nSurv) =
        Assn.list hdrP (partEnds cur0 ([] :: tailPs)) := by
      rw [htake_all, hD0, List.append_nil, ← Assn.list_cons, cons_partEnds]
      simp [partEnds, partStarts]
    sep_apply hhdr_join
    rw [hpref_all, ← hflat_eq, ← hps_eq]
    sep_step

end MinorDecomp
