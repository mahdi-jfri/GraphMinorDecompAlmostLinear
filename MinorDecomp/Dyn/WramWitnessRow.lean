module

public import MinorDecomp.Dyn.WramWitnessLocal2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Witness Row Updaters (`witUpdateBorn`, `witUpdateChild1`, `witUpdateChild2`)

Bridges the pure `WitnessAutomaton` formulas (`runChain`, `runChainMark`, `witnessInitOf`,
`witnessTransOrderedOf`) to the flat Horner Word-RAM witness row `pWitRow[0..Q)` and verifies
three small deterministic Word-RAM loops:
* `witUpdateBorn` (`O(nBorn * (nItems + 1) + 1)`): folds born-vertex witness candidates into
  `pWitRow[0..Q)` via `witRunChain` + `witMinUpdate`;
* `witUpdateChild1` (`O(Q + 1)`): folds child-1 witness candidates (`arity = 1` or `arity = 2`)
  into `pWitRow[0..Q)`;
* `witUpdateChild2` (`O(Q + 1)`): folds child-2 witness candidates (`arity = 2`) into
  `pWitRow[0..Q)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

/-! ## Section 1: Pure Chain & Witness-Row Fold Correspondences -/

section PureWitnessRow

/-- `encodeWitDelta A` entries are all `< A.numStates`. -/
lemma encodeWitDelta_lt {σ : ℕ} (A : Mso.DTA (Fin σ × (Fin 1 → Bool))) :
    ∀ v ∈ encodeWitDelta A, v < A.numStates := by
  intro v hv
  unfold encodeWitDelta at hv
  rw [List.mem_map] at hv
  rcases hv with ⟨idx, _, rfl⟩
  dsimp only
  split_ifs
  · exact (A.delta _ _ _).2
  · exact A.init.pos
  · exact A.init.pos
  · exact A.init.pos

/-- Exact correspondence between `witChainModel` (unmarked, `markIdx = items.length`) and `runChain`. -/
lemma witChainModel_eq_runChain {σ : ℕ} (A : Mso.DTA (Fin σ × (Fin 1 → Bool)))
    (items : List (Option ℕ × Fin σ)) :
    ∀ k ≤ items.length,
      witChainModel (items.map fun p => p.2.1) (encodeWitDelta A) A.numStates A.init.1 items.length k =
        (runChain A ((items.drop k).map fun p => (p.2, fun _ => false))).1 := by
  intro k hk
  induction d : items.length - k generalizing k with
  | zero =>
    have hkeq : k = items.length := by wr_omega
    subst hkeq
    rw [witChainModel_ge_len _ _ _ _ _ _ (by simp), List.drop_of_length_le le_rfl]
    rfl
  | succ d ih =>
    have hk_lt : k < items.length := by wr_omega
    have hdrop : items.drop k = items[k]'hk_lt :: items.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    rw [witChainModel_lt _ _ _ _ _ _ (by simpa using hk_lt), hdrop, List.map_cons, runChain]
    have hrec := ih (k + 1) (by wr_omega) (by wr_omega)
    rw [hrec]
    have hne : k ≠ items.length := by wr_omega
    simp only [hne, ↓reduceIte]
    have hgetC : (items.map fun p => p.2.1).getD k 0 = (items[k]'hk_lt).2.1 := by
      rw [List.getD_eq_getElem _ 0 (by simpa using hk_lt), List.getElem_map]
    rw [hgetC]
    wr_set qL := runChain A ((items.drop (k + 1)).map fun p => (p.2, fun _ => false))
    have hidx_lt : dtaDeltaIdx A.numStates (items[k]'hk_lt).2.1 0 qL.1 A.init.1 < (encodeWitDelta A).length := by
      rw [encodeWitDelta_length]
      exact dtaDeltaIdx_lt (items[k]'hk_lt).2.2 (by wr_omega) qL.2 A.init.2
    rw [List.getD_eq_getElem _ 0 hidx_lt]
    simpa using encodeWitDelta_getElem A (items[k]'hk_lt).2 false qL A.init

/-- Exact correspondence between `witChainModel` (marked at `markIdx`) and `runChainMark` when
`markIdx` is the unique index in `items` tagged with `some a`. -/
lemma witChainModel_eq_runChainMark {σ : ℕ} (A : Mso.DTA (Fin σ × (Fin 1 → Bool)))
    (items : List (Option ℕ × Fin σ)) (a markIdx : ℕ)
    (huniq : ∀ i (hi : i < items.length), (items[i]'hi).1 = some a ↔ i = markIdx) :
    ∀ k ≤ items.length,
      witChainModel (items.map fun p => p.2.1) (encodeWitDelta A) A.numStates A.init.1 markIdx k =
        (runChainMark A a (items.drop k)).1 := by
  intro k hk
  induction d : items.length - k generalizing k with
  | zero =>
    have hkeq : k = items.length := by wr_omega
    subst hkeq
    rw [witChainModel_ge_len _ _ _ _ _ _ (by simp), List.drop_of_length_le le_rfl]
    rfl
  | succ d ih =>
    have hk_lt : k < items.length := by wr_omega
    have hdrop : items.drop k = items[k]'hk_lt :: items.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    rw [witChainModel_lt _ _ _ _ _ _ (by simpa using hk_lt), hdrop]
    have hrec := ih (k + 1) (by wr_omega) (by wr_omega)
    rw [hrec]
    rcases hitem : items[k]'hk_lt with ⟨tag, c⟩
    dsimp only [runChainMark]
    have hgetC : (items.map fun p => p.2.1).getD k 0 = c.1 := by
      rw [List.getD_eq_getElem _ 0 (by simpa using hk_lt), List.getElem_map, hitem]
    rw [hgetC]
    have hiff : tag = some a ↔ k = markIdx := by
      have := huniq k hk_lt; rwa [hitem] at this
    wr_set qL := runChainMark A a (items.drop (k + 1))
    by_cases hkm : k = markIdx
    · have htag : tag = some a := hiff.mpr hkm
      simp only [hkm, ↓reduceIte, htag, decide_true]
      have hidx_lt : dtaDeltaIdx A.numStates c.1 1 qL.1 A.init.1 < (encodeWitDelta A).length := by
        rw [encodeWitDelta_length]; exact dtaDeltaIdx_lt c.2 (by wr_omega) qL.2 A.init.2
      rw [List.getD_eq_getElem _ 0 hidx_lt]
      simpa using encodeWitDelta_getElem A c true qL A.init
    · have htag : tag ≠ some a := fun h => hkm (hiff.mp h)
      simp only [hkm, ↓reduceIte, htag, decide_false]
      have hidx_lt : dtaDeltaIdx A.numStates c.1 0 qL.1 A.init.1 < (encodeWitDelta A).length := by
        rw [encodeWitDelta_length]; exact dtaDeltaIdx_lt c.2 (by wr_omega) qL.2 A.init.2
      rw [List.getD_eq_getElem _ 0 hidx_lt]
      simpa using encodeWitDelta_getElem A c false qL A.init

/-- Every born vertex `born[j]` appears uniquely at position `j` in `localAttachCodes`. -/
lemma localAttachCodes_unique_born (ℓ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (B_bag X : Finset ℕ) (J : Finset (Sym2 ℕ)) (colMap : ℕ → Fin (ℓ + 1))
    {j : ℕ} (hj : j < ((B_bag \ X).sort (· ≤ ·)).length) :
    let born := (B_bag \ X).sort (· ≤ ·)
    let items := localAttachCodes ℓ numColors vcol B_bag X J colMap
    ∀ i (hi : i < items.length), (items[i]'hi).1 = some (born[j]'hj) ↔ i = j := by
  intro born items i hi
  have hnd : born.Nodup := Finset.sort_nodup (B_bag \ X) (· ≤ ·)
  unfold items localAttachCodes at hi ⊢
  by_cases hib : i < born.length
  · rw [List.getElem_append_left (by simpa [born] using hib), List.getElem_map]
    dsimp only
    constructor
    · intro h
      have hval : born[i]'hib = born[j]'hj := Option.some.inj h
      exact (List.Nodup.getElem_inj_iff hnd).mp hval
    · rintro rfl; rfl
  · rw [List.getElem_append_right (by simpa [born] using Nat.le_of_not_lt hib), List.getElem_map]
    dsimp only
    constructor
    · intro h; cases h
    · intro h; have : j < born.length := hj; wr_omega

/-- Helper: `encodeOptWit n (optMin x y) = min (encodeOptWit n x) (encodeOptWit n y)`
whenever both options contain values `< n`. -/
lemma encodeOptWit_optMin {n : ℕ} {x y : Option ℕ}
    (hx : ∀ a, x = some a → a < n) (hy : ∀ b, y = some b → b < n) :
    encodeOptWit n (optMin x y) = min (encodeOptWit n x) (encodeOptWit n y) := by
  cases x with
  | none =>
    cases y with
    | none => simp [optMin, encodeOptWit]
    | some b =>
      have hb := hy b rfl
      simp [optMin, encodeOptWit, Nat.min_eq_right (le_of_lt hb)]
  | some a =>
    cases y with
    | none =>
      have ha := hx a rfl
      simp [optMin, encodeOptWit, Nat.min_eq_left (le_of_lt ha)]
    | some b =>
      simp [optMin, encodeOptWit]

/-- Fold `min` over a list of `(tgt, cand)` updates into a `Q`-element witness row. -/
def applyWitUpdates : List ℕ → List (ℕ × ℕ) → List ℕ
  | row, [] => row
  | row, (tgt, cand) :: rest =>
      applyWitUpdates (row.set tgt (min (row.getD tgt 0) cand)) rest

lemma applyWitUpdates_length (row : List ℕ) (upds : List (ℕ × ℕ)) :
    (applyWitUpdates row upds).length = row.length := by
  induction upds generalizing row with
  | nil => rfl
  | cons u rest ih =>
    rcases u with ⟨tgt, cand⟩
    simp [applyWitUpdates, ih]

lemma applyWitUpdates_append (row : List ℕ) (u1 u2 : List (ℕ × ℕ)) :
    applyWitUpdates row (u1 ++ u2) = applyWitUpdates (applyWitUpdates row u1) u2 := by
  induction u1 generalizing row with
  | nil => rfl
  | cons u rest ih =>
    rcases u with ⟨tgt, cand⟩
    simp [applyWitUpdates, ih]

lemma applyWitUpdates_getElem (row : List ℕ) (upds : List (ℕ × ℕ))
    {s : ℕ} (hs : s < row.length) :
    (applyWitUpdates row upds)[s]'(by rw [applyWitUpdates_length]; exact hs) =
      upds.foldl (fun acc u => if u.1 = s then min acc u.2 else acc) (row[s]'hs) := by
  induction upds generalizing row with
  | nil => rfl
  | cons u rest ih =>
    rcases u with ⟨tgt, cand⟩
    simp only [applyWitUpdates, List.foldl_cons]
    rw [ih (row.set tgt (min (row.getD tgt 0) cand)) (by simpa using hs)]
    congr 1
    rw [List.getElem_set]
    by_cases heq : tgt = s
    · subst heq
      simp only [↓reduceIte, List.getD_eq_getElem row 0 hs]
    · simp only [heq, ↓reduceIte]

/-- Folding `min` over `(tgt, cand)` pairs starting from `acc` equals `encodeOptWit n` of
`optMinList` over the matching optional witnesses! -/
lemma foldl_min_eq_encodeOptWit_optMinList (n : ℕ) (s : ℕ)
    (init : Option ℕ) (hinit : ∀ a, init = some a → a < n)
    (upds : List (ℕ × Option ℕ)) (hupds : ∀ u ∈ upds, ∀ a, u.2 = some a → a < n) :
    let flatUpds := upds.filterMap fun u => u.2.map fun c => (u.1, c)
    let optCands := upds.map fun u => if u.1 = s then u.2 else none
    flatUpds.foldl (fun acc u => if u.1 = s then min acc u.2 else acc) (encodeOptWit n init) =
      encodeOptWit n (optMin init (optMinList optCands)) := by
  induction upds generalizing init with
  | nil =>
    simp only [List.filterMap_nil, List.foldl_nil, List.map_nil, optMinList]
    cases init <;> simp [optMin]
  | cons u rest ih =>
    rcases u with ⟨tgt, copt⟩
    have hrest : ∀ x ∈ rest, ∀ a, x.2 = some a → a < n :=
      fun x hx => hupds x (List.mem_cons_of_mem _ hx)
    have hcur : ∀ a, copt = some a → a < n :=
      hupds (tgt, copt) List.mem_cons_self
    cases copt with
    | none =>
      simp only [List.filterMap_cons, Option.map_none, List.map_cons, optMinList, ite_self]
      have hmin_none : optMin none (optMinList (rest.map fun u => if u.1 = s then u.2 else none)) =
          optMinList (rest.map fun u => if u.1 = s then u.2 else none) := by
        cases optMinList _ <;> rfl
      rw [hmin_none]
      exact ih init hinit hrest
    | some c =>
      have hc_lt : c < n := hcur c rfl
      simp only [List.filterMap_cons, Option.map_some, List.foldl_cons, List.map_cons, optMinList]
      by_cases hts : tgt = s
      · subst hts
        simp only [↓reduceIte]
        have hinit' : ∀ a, optMin init (some c) = some a → a < n := by
          intro a ha
          cases init with
          | none => simp [optMin] at ha; wr_omega
          | some b =>
            have hb := hinit b rfl
            simp [optMin] at ha; subst ha; wr_omega
        have heq_enc : min (encodeOptWit n init) c = encodeOptWit n (optMin init (some c)) :=
          (encodeOptWit_optMin hinit hcur).symm
        rw [heq_enc, ih (optMin init (some c)) hinit' hrest]
        congr 1
        cases init with
        | none => cases optMinList _ <;> rfl
        | some b =>
          cases optMinList _ with
          | none => simp [optMin]
          | some d => simp [optMin, Nat.min_assoc]
      · simp only [hts, ↓reduceIte]
        have hmin_none : optMin none (optMinList (rest.map fun u => if u.1 = s then u.2 else none)) =
            optMinList (rest.map fun u => if u.1 = s then u.2 else none) := by
          cases optMinList _ <;> rfl
        rw [hmin_none]
        exact ih init hinit hrest

lemma optMinList_lt {n : ℕ} (xs : List (Option ℕ))
    (hxs : ∀ x ∈ xs, ∀ a, x = some a → a < n) :
    ∀ a, optMinList xs = some a → a < n := by
  induction xs with
  | nil => intro a h; simp [optMinList] at h
  | cons x rest ih =>
    intro a h
    simp only [optMinList] at h
    have hx := hxs x List.mem_cons_self
    have hrest := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    cases x with
    | none =>
      cases hr : optMinList rest with
      | none => rw [hr] at h; cases h
      | some b => rw [hr] at h; simp [optMin] at h; subst h; exact hrest b hr
    | some c =>
      cases hr : optMinList rest with
      | none => rw [hr] at h; simp [optMin] at h; subst h; exact hx c rfl
      | some b =>
        rw [hr] at h; simp [optMin] at h; subst h
        have hc := hx c rfl; have hb := hrest b hr; wr_omega

lemma optMin_none_left (x : Option ℕ) : optMin none x = x := by
  cases x <;> rfl

lemma optMin_assoc (x y z : Option ℕ) : optMin (optMin x y) z = optMin x (optMin y z) := by
  cases x <;> cases y <;> cases z <;> simp [optMin, Nat.min_assoc]

end PureWitnessRow

/-! ## Section 2: Verified `witUpdateBorn` (`O(nBorn * (nItems + 1) + 1)`) -/

section WramWitUpdateBorn

/-- Updates `pWitRow[0..Q)` with all born-vertex witness candidates `j = 0 .. nBorn - 1`. -/
wram_def witUpdateBorn (runChainP minUpdP : ℕ)
    (pBornVerts, nBorn, pCodes, nItems, pDelta, Q, qInit, bagCode, qR0, pWitRow) {
  j := 0
  while j < nBorn {
    qLj := runChainP(pCodes, nItems, pDelta, Q, qInit, j)
    idx := ((bagCode * 2) * Q + qLj) * Q + qR0
    tgt := mem[pDelta + idx]
    v := mem[pBornVerts + j]
    _r := minUpdP(pWitRow, tgt, v)
    j := j + 1
  }
  return 0
}

/-- Pure list of `(tgt, v)` updates emitted by `witUpdateBorn` for `j < k`. -/
def bornUpdList (born codes delta : List ℕ) (Q qInit bagCode qR0 k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).map fun j =>
    let qLj := witChainModel codes delta Q qInit j 0
    let tgt := delta.getD (dtaDeltaIdx Q bagCode 0 qLj qR0) 0
    (tgt, born.getD j 0)

structure WitUpdBornIn where
  σ : ℕ
  Q : ℕ
  qInit : ℕ
  bagCode : ℕ
  qR0 : ℕ
  born : List ℕ
  codes : List ℕ
  delta : List ℕ
  initRow : List ℕ

def witUpdateBornSpec (ws : ℕ) : Spec WitUpdBornIn where
  pre := fun d args =>
    ⨆ (pBornVerts : ℕ) (pCodes : ℕ) (pDelta : ℕ) (pWitRow : ℕ),
      ⌜args = [pBornVerts, d.born.length, pCodes, d.codes.length, pDelta, d.Q, d.qInit,
          d.bagCode, d.qR0, pWitRow] ∧
        d.delta.length = d.σ * 2 * d.Q * d.Q ∧
        d.initRow.length = d.Q ∧
        d.qInit < d.Q ∧ d.bagCode < d.σ ∧ d.qR0 < d.Q ∧
        (∀ c ∈ d.codes, c < d.σ) ∧
        (∀ v ∈ d.delta, v < d.Q) ∧
        d.born.length + d.codes.length + d.σ * 2 * d.Q * d.Q + 32 < 2 ^ ws⌝ *
      Assn.list pBornVerts d.born *
      Assn.list pCodes d.codes *
      Assn.list pDelta d.delta *
      Assn.list pWitRow d.initRow
  post := fun d args o =>
    ⨆ (pBornVerts : ℕ) (pCodes : ℕ) (pDelta : ℕ) (pWitRow : ℕ),
      ⌜args = [pBornVerts, d.born.length, pCodes, d.codes.length, pDelta, d.Q, d.qInit,
          d.bagCode, d.qR0, pWitRow] ∧
        o = 0⌝ *
      Assn.list pBornVerts d.born *
      Assn.list pCodes d.codes *
      Assn.list pDelta d.delta *
      Assn.list pWitRow (applyWitUpdates d.initRow
        (bornUpdList d.born d.codes d.delta d.Q d.qInit d.bagCode d.qR0 d.born.length))

private def cRunChain (d : WitRunChainIn) : ℕ := 80 * d.codes.length + 30
private def cMinUpd (_ : List ℕ × ℕ × ℕ) : ℕ := 35

set_option maxHeartbeats 1200000 in
theorem witUpdateBorn_meets {ws : ℕ} {prog : Program} {f runChainP minUpdP : ℕ}
    (hp_proc : prog.procs[f]? = some (witUpdateBorn runChainP minUpdP))
    (hrc : Meets ws prog runChainP ((witRunChainSpec ws).withCost fun d _ => 80 * d.codes.length + 30))
    (hmu : Meets ws prog minUpdP ((witMinUpdateSpec ws).withCost fun _ _ => 35)) :
    Meets ws prog f ((witUpdateBornSpec ws).withCost fun d _ =>
      d.born.length * (80 * d.codes.length + 150) + 60) := by
  change Meets ws prog runChainP ((witRunChainSpec ws).withCost fun d _ => cRunChain d) at hrc
  change Meets ws prog minUpdP ((witMinUpdateSpec ws).withCost fun d _ => cMinUpd d) at hmu
  sep_enter d with hdel_len hrow_len hqInit hbag hqR0 hcodes hdel_lt hws
  sep_words
  have hQ_pos : 0 < d.Q := by wr_omega
  have hσ_pos : 0 < d.σ := by wr_omega
  have hpB_end : 0 < d.born.length → pBornVerts + d.born.length ≤ 2 ^ ws := fun hpos =>
    hwords (List.ne_nil_of_length_pos hpos)
  have hpD_end : pDelta + d.σ * 2 * d.Q * d.Q ≤ 2 ^ ws := by
    have hpos : 0 < d.delta.length := by rw [hdel_len]; positivity
    have := hwords_3 (List.ne_nil_of_length_pos hpos); wr_omega
  have hpW_end : pWitRow + d.Q ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hσ2Q_le : d.σ * 2 * d.Q ≤ d.σ * 2 * d.Q * d.Q := Nat.le_mul_of_pos_right _ hQ_pos
  have hσ2_le : d.σ * 2 ≤ d.σ * 2 * d.Q := Nat.le_mul_of_pos_right _ hQ_pos
  have h1 : 1 < 2 ^ ws := by wr_omega
  sep_step -- j := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    let k := st.1
    let row := applyWitUpdates d.initRow
      (bornUpdList d.born d.codes d.delta d.Q d.qInit d.bagCode d.qR0 k)
    (⟨[pBornVerts, d.born.length, pCodes, d.codes.length, pDelta, d.Q, d.qInit,
        d.bagCode, d.qR0, pWitRow, k, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      k ≤ d.born.length,
      (d.born.length - k) * (80 * d.codes.length + 150) + 30,
      [Assn.list pBornVerts d.born, Assn.list pCodes d.codes,
       Assn.list pDelta d.delta, Assn.list pWitRow row]⟩ : SInv))
    (fun st => d.born.length - st.1)
    from (0, 0, 0, 0, 0, 0) with st
  · rcases st with ⟨k, _, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < d.born.length := by wr_omega
    have hstep_cost : ((d.born.length : ℤ) - (k : ℤ)) * (80 * (d.codes.length : ℤ) + 150) -
        ((d.born.length : ℤ) - ((k + 1 : ℕ) : ℤ)) * (80 * (d.codes.length : ℤ) + 150) =
        80 * (d.codes.length : ℤ) + 150 := by push_cast; ring
    have hstep_cost' : ((d.born.length - k : ℕ) : ℤ) * (80 * (d.codes.length : ℤ) + 150) -
        ((d.born.length - (k + 1) : ℕ) : ℤ) * (80 * (d.codes.length : ℤ) + 150) =
        80 * (d.codes.length : ℤ) + 150 := by
      rw [Nat.cast_sub (by wr_omega), Nat.cast_sub (by wr_omega)]; exact hstep_cost
    have hcRC : cRunChain ⟨d.σ, d.Q, d.qInit, k, d.codes, d.delta⟩ = 80 * d.codes.length + 30 := rfl
    sep_step from ⟨d.σ, d.Q, d.qInit, k, d.codes, d.delta⟩
    wr_set qLj := witChainModel d.codes d.delta d.Q d.qInit k 0
    have hqLj_lt : qLj < d.Q :=
      witChainModel_lt_Q ⟨d.σ, d.Q, d.qInit, k, d.codes, d.delta⟩ hqInit hdel_len hcodes hdel_lt 0
    have hmul1 : d.bagCode * 2 < d.σ * 2 := by wr_omega
    have hmul2 : (d.bagCode * 2) * d.Q + qLj < d.σ * 2 * d.Q := by
      have h1' : (d.bagCode * 2 + 1) * d.Q ≤ d.σ * 2 * d.Q := Nat.mul_le_mul_right d.Q hmul1
      have h2' : (d.bagCode * 2) * d.Q + d.Q = (d.bagCode * 2 + 1) * d.Q := by ring
      wr_omega
    have hidx_lt : ((d.bagCode * 2) * d.Q + qLj) * d.Q + d.qR0 < d.σ * 2 * d.Q * d.Q := by
      simpa [dtaDeltaIdx] using dtaDeltaIdx_lt (σ := d.σ) hbag (by wr_omega : 0 < 2) hqLj_lt hqR0
    have hidx_dlen : ((d.bagCode * 2) * d.Q + qLj) * d.Q + d.qR0 < d.delta.length := by
      rw [hdel_len]; exact hidx_lt
    have hmul1_ws : d.bagCode * 2 < 2 ^ ws := by wr_omega
    have hmul2a_ws : (d.bagCode * 2) * d.Q < 2 ^ ws := by wr_omega
    have hmul2_ws : (d.bagCode * 2) * d.Q + qLj < 2 ^ ws := by wr_omega
    have hmul3_ws : ((d.bagCode * 2) * d.Q + qLj) * d.Q < 2 ^ ws := by wr_omega
    have hidx_ws : ((d.bagCode * 2) * d.Q + qLj) * d.Q + d.qR0 < 2 ^ ws := by wr_omega
    sep_step -- idx := ...
    sep_step -- tgt := mem[pDelta + idx]
    sep_step -- v := mem[pBornVerts + j]
    wr_set curRow := applyWitUpdates d.initRow
      (bornUpdList d.born d.codes d.delta d.Q d.qInit d.bagCode d.qR0 k)
    have hcur_len : curRow.length = d.Q := by rw [applyWitUpdates_length, hrow_len]
    have htgt_lt : d.delta[((d.bagCode * 2) * d.Q + qLj) * d.Q + d.qR0]'hidx_dlen < curRow.length := by
      rw [hcur_len]; exact hdel_lt _ (List.getElem_mem hidx_dlen)
    have hv_ws : d.born[k]'hk_lt < 2 ^ ws := hwords_1 _ (List.getElem_mem hk_lt)
    have hcMU : cMinUpd (curRow, d.delta[((d.bagCode * 2) * d.Q + qLj) * d.Q + d.qR0]'hidx_dlen,
        d.born[k]'hk_lt) = 35 := rfl
    sep_step from (curRow, d.delta[((d.bagCode * 2) * d.Q + qLj) * d.Q + d.qR0]'hidx_dlen, d.born[k]'hk_lt)
    have hborn_succ : bornUpdList d.born d.codes d.delta d.Q d.qInit d.bagCode d.qR0 (k + 1) =
        bornUpdList d.born d.codes d.delta d.Q d.qInit d.bagCode d.qR0 k ++
          [(d.delta[((d.bagCode * 2) * d.Q + qLj) * d.Q + d.qR0]'hidx_dlen, d.born[k]'hk_lt)] := by
      unfold bornUpdList
      rw [List.range_succ, List.map_append, List.map_singleton]
      congr 1; congr 1
      dsimp only [dtaDeltaIdx, Nat.add_zero]
      rw [List.getD_eq_getElem d.delta 0 hidx_dlen, List.getD_eq_getElem d.born 0 hk_lt]
    have hrow_succ : curRow.set (d.delta[((d.bagCode * 2) * d.Q + qLj) * d.Q + d.qR0]'hidx_dlen)
          (min (curRow.getD (d.delta[((d.bagCode * 2) * d.Q + qLj) * d.Q + d.qR0]'hidx_dlen) 0)
            (d.born[k]'hk_lt)) =
        applyWitUpdates d.initRow
          (bornUpdList d.born d.codes d.delta d.Q d.qInit d.bagCode d.qR0 (k + 1)) := by
      rw [hborn_succ, applyWitUpdates_append]; rfl
    sep_apply (congrArg (Assn.list pWitRow) hrow_succ)
    sep_step -- j := j + 1
  · rcases st with ⟨k, _, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = d.born.length := by wr_omega
    subst hk_eq
    sep_step -- return 0

end WramWitUpdateBorn

/-! ## Section 3: Verified `witUpdateChild1` and `witUpdateChild2` (`O(Q + 1)`) -/

section WramWitUpdateChildren

/-- Folds child-1 witnesses `pWitChild1[0..Q)` into `pWitRow[0..Q)` for `arity = 1` or `arity = 2`. -/
wram_def witUpdateChild1 (minUpdP : ℕ)
    (arity, pWitChild1, pDelta, Q, pow3, bagCode, qL0, qB2, n, pWitRow) {
  s1 := 0
  while s1 < Q {
    cand := mem[pWitChild1 + s1]
    if cand < n {
      if arity == 1 {
        qR1 := s1
      } else {
        idx1 := ((pow3 * 2) * Q + s1) * Q + qB2
        qR1 := mem[pDelta + idx1]
      }
      idx2 := ((bagCode * 2) * Q + qL0) * Q + qR1
      tgt := mem[pDelta + idx2]
      _r := minUpdP(pWitRow, tgt, cand)
    }
    s1 := s1 + 1
  }
  return 0
}

/-- Pure list of `(tgt, cand)` updates emitted by `witUpdateChild1` for `s1 < k`. -/
def child1UpdList (arity : ℕ) (witC1 delta : List ℕ) (Q pow3 bagCode qL0 qB2 n k : ℕ) :
    List (ℕ × ℕ) :=
  (List.range k).filterMap fun s1 =>
    let cand := witC1.getD s1 n
    if cand < n then
      let qR1 := if arity = 1 then s1 else delta.getD (dtaDeltaIdx Q pow3 0 s1 qB2) 0
      let tgt := delta.getD (dtaDeltaIdx Q bagCode 0 qL0 qR1) 0
      some (tgt, cand)
    else none

structure WitUpdChild1In where
  arity : ℕ
  σ : ℕ
  Q : ℕ
  pow3 : ℕ
  bagCode : ℕ
  qL0 : ℕ
  qB2 : ℕ
  n : ℕ
  witC1 : List ℕ
  delta : List ℕ
  initRow : List ℕ

def witUpdateChild1Spec (ws : ℕ) : Spec WitUpdChild1In where
  pre := fun d args =>
    ⨆ (pWitChild1 : ℕ) (pDelta : ℕ) (pWitRow : ℕ),
      ⌜args = [d.arity, pWitChild1, pDelta, d.Q, d.pow3, d.bagCode, d.qL0, d.qB2, d.n, pWitRow] ∧
        (d.arity = 1 ∨ d.arity = 2) ∧
        d.witC1.length = d.Q ∧
        d.delta.length = d.σ * 2 * d.Q * d.Q ∧
        d.initRow.length = d.Q ∧
        d.pow3 < d.σ ∧ d.bagCode < d.σ ∧ d.qL0 < d.Q ∧ d.qB2 < d.Q ∧
        (∀ v ∈ d.delta, v < d.Q) ∧
        d.n + d.σ * 2 * d.Q * d.Q + 32 < 2 ^ ws⌝ *
      Assn.list pWitChild1 d.witC1 *
      Assn.list pDelta d.delta *
      Assn.list pWitRow d.initRow
  post := fun d args o =>
    ⨆ (pWitChild1 : ℕ) (pDelta : ℕ) (pWitRow : ℕ),
      ⌜args = [d.arity, pWitChild1, pDelta, d.Q, d.pow3, d.bagCode, d.qL0, d.qB2, d.n, pWitRow] ∧
        o = 0⌝ *
      Assn.list pWitChild1 d.witC1 *
      Assn.list pDelta d.delta *
      Assn.list pWitRow (applyWitUpdates d.initRow
        (child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n d.Q))

set_option maxHeartbeats 1400000 in
theorem witUpdateChild1_meets {ws : ℕ} {prog : Program} {f minUpdP : ℕ}
    (hp_proc : prog.procs[f]? = some (witUpdateChild1 minUpdP))
    (hmu : Meets ws prog minUpdP ((witMinUpdateSpec ws).withCost fun _ _ => 35)) :
    Meets ws prog f ((witUpdateChild1Spec ws).withCost fun d _ => 170 * d.Q + 60) := by
  change Meets ws prog minUpdP ((witMinUpdateSpec ws).withCost fun d _ => cMinUpd d) at hmu
  sep_enter d with har hc1_len hdel_len hrow_len hpow3 hbag hqL0 hqB2 hdel_lt hws
  sep_words
  have hQ_pos : 0 < d.Q := by wr_omega
  have hσ_pos : 0 < d.σ := by wr_omega
  have hpC_end : pWitChild1 + d.Q ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpD_end : pDelta + d.σ * 2 * d.Q * d.Q ≤ 2 ^ ws := by
    have hpos : 0 < d.delta.length := by rw [hdel_len]; positivity
    have := hwords_2 (List.ne_nil_of_length_pos hpos); wr_omega
  have hpW_end : pWitRow + d.Q ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hσ2Q_le : d.σ * 2 * d.Q ≤ d.σ * 2 * d.Q * d.Q := Nat.le_mul_of_pos_right _ hQ_pos
  have hσ2_le : d.σ * 2 ≤ d.σ * 2 * d.Q := Nat.le_mul_of_pos_right _ hQ_pos
  have h1 : 1 < 2 ^ ws := by wr_omega
  sep_step -- s1 := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    let k := st.1
    let row := applyWitUpdates d.initRow
      (child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n k)
    (⟨[d.arity, pWitChild1, pDelta, d.Q, d.pow3, d.bagCode, d.qL0, d.qB2, d.n, pWitRow,
        k, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      k ≤ d.Q,
      170 * (d.Q - k) + 30,
      [Assn.list pWitChild1 d.witC1, Assn.list pDelta d.delta, Assn.list pWitRow row]⟩ : SInv))
    (fun st => d.Q - st.1)
    from (0, 0, 0, 0, 0, 0, 0) with st
  · rcases st with ⟨k, _, _, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < d.Q := by wr_omega
    have hk_c1 : k < d.witC1.length := by rw [hc1_len]; exact hk_lt
    wr_set curRow := applyWitUpdates d.initRow
      (child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n k)
    have hcur_len : curRow.length = d.Q := by rw [applyWitUpdates_length, hrow_len]
    have hcand_ws : d.witC1[k]'hk_c1 < 2 ^ ws := hwords_1 _ (List.getElem_mem hk_c1)
    sep_step -- cand := mem[pWitChild1 + s1]
    sep_step -- if cand < n
    · have hcand_lt : d.witC1[k]'hk_c1 < d.n := by wr_omega
      have hbag2 : d.bagCode * 2 < d.σ * 2 := by wr_omega
      have hbag2Q : (d.bagCode * 2) * d.Q + d.qL0 < d.σ * 2 * d.Q := by
        have h1' : (d.bagCode * 2 + 1) * d.Q ≤ d.σ * 2 * d.Q := Nat.mul_le_mul_right d.Q hbag2
        have h2' : (d.bagCode * 2) * d.Q + d.Q = (d.bagCode * 2 + 1) * d.Q := by ring
        wr_omega
      have hbag2_ws : d.bagCode * 2 < 2 ^ ws := by wr_omega
      have hbag2Qa_ws : (d.bagCode * 2) * d.Q < 2 ^ ws := by wr_omega
      have hbag2Q_ws : (d.bagCode * 2) * d.Q + d.qL0 < 2 ^ ws := by wr_omega
      have hbag2Q2_ws : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q < 2 ^ ws := by
        have h1' : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q ≤ d.σ * 2 * d.Q * d.Q :=
          Nat.mul_le_mul_right d.Q (le_of_lt hbag2Q)
        wr_omega
      sep_step; sep_step -- seq_assoc, if arity == 1
      · have har1 : d.arity = 1 := hcond_2
        have hidx2_lt : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q + k < d.σ * 2 * d.Q * d.Q := by
          simpa [dtaDeltaIdx] using dtaDeltaIdx_lt (σ := d.σ) hbag (by wr_omega : 0 < 2) hqL0 hk_lt
        have hidx2_dlen : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q + k < d.delta.length := by
          rw [hdel_len]; exact hidx2_lt
        have hidx2_ws : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q + k < 2 ^ ws := by wr_omega
        sep_step -- qR1 := s1
        sep_step -- seq_assoc
        sep_step -- idx2 := ...
        sep_step -- seq_assoc
        sep_step -- tgt := mem[pDelta + idx2]
        try subst idx2; try subst tgt; try subst cand
        have htgt_lt : d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + k]'hidx2_dlen < curRow.length := by
          rw [hcur_len]; exact hdel_lt _ (List.getElem_mem hidx2_dlen)
        have hcMU : cMinUpd (curRow, d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + k]'hidx2_dlen,
            d.witC1[k]'hk_c1) = 35 := rfl
        sep_step from (curRow, d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + k]'hidx2_dlen, d.witC1[k]'hk_c1)
        have hupd_succ : child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n (k + 1) =
            child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n k ++
              [(d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + k]'hidx2_dlen, d.witC1[k]'hk_c1)] := by
          unfold child1UpdList
          rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
          congr 1; dsimp only
          rw [List.getD_eq_getElem d.witC1 d.n hk_c1]
          simp only [hcand_lt, har1, ↓reduceIte, dtaDeltaIdx, Nat.add_zero]
          rw [List.getD_eq_getElem d.delta 0 hidx2_dlen]
        have hrow_succ : curRow.set (d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + k]'hidx2_dlen)
              (min (curRow.getD (d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + k]'hidx2_dlen) 0)
                (d.witC1[k]'hk_c1)) =
            applyWitUpdates d.initRow
              (child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n (k + 1)) := by
          rw [hupd_succ, applyWitUpdates_append]; rfl
        sep_apply (congrArg (Assn.list pWitRow) hrow_succ)
        sep_step -- s1 := s1 + 1
      · have harne : d.arity ≠ 1 := hcond_2
        have hp3_2 : d.pow3 * 2 < d.σ * 2 := by wr_omega
        have hp3_2Q : (d.pow3 * 2) * d.Q + k < d.σ * 2 * d.Q := by
          have h1' : (d.pow3 * 2 + 1) * d.Q ≤ d.σ * 2 * d.Q := Nat.mul_le_mul_right d.Q hp3_2
          have h2' : (d.pow3 * 2) * d.Q + d.Q = (d.pow3 * 2 + 1) * d.Q := by ring
          wr_omega
        have hidx1_lt : ((d.pow3 * 2) * d.Q + k) * d.Q + d.qB2 < d.σ * 2 * d.Q * d.Q := by
          simpa [dtaDeltaIdx] using dtaDeltaIdx_lt (σ := d.σ) hpow3 (by wr_omega : 0 < 2) hk_lt hqB2
        have hidx1_dlen : ((d.pow3 * 2) * d.Q + k) * d.Q + d.qB2 < d.delta.length := by
          rw [hdel_len]; exact hidx1_lt
        have hp3_2_ws : d.pow3 * 2 < 2 ^ ws := by wr_omega
        have hp3_2Qa_ws : (d.pow3 * 2) * d.Q < 2 ^ ws := by wr_omega
        have hp3_2Q_ws : (d.pow3 * 2) * d.Q + k < 2 ^ ws := by wr_omega
        have hp3_2Q2_ws : ((d.pow3 * 2) * d.Q + k) * d.Q < 2 ^ ws := by wr_omega
        have hidx1_ws : ((d.pow3 * 2) * d.Q + k) * d.Q + d.qB2 < 2 ^ ws := by wr_omega
        wr_set qR1v := d.delta[((d.pow3 * 2) * d.Q + k) * d.Q + d.qB2]'hidx1_dlen
        have hqR1_lt : qR1v < d.Q := hdel_lt _ (List.getElem_mem hidx1_dlen)
        have hidx2_lt : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR1v < d.σ * 2 * d.Q * d.Q := by
          simpa [dtaDeltaIdx] using dtaDeltaIdx_lt (σ := d.σ) hbag (by wr_omega : 0 < 2) hqL0 hqR1_lt
        have hidx2_dlen : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR1v < d.delta.length := by
          rw [hdel_len]; exact hidx2_lt
        have hbag2 : d.bagCode * 2 < d.σ * 2 := by wr_omega
        have hbag2Q : (d.bagCode * 2) * d.Q + d.qL0 < d.σ * 2 * d.Q := by
          have h1' : (d.bagCode * 2 + 1) * d.Q ≤ d.σ * 2 * d.Q := Nat.mul_le_mul_right d.Q hbag2
          have h2' : (d.bagCode * 2) * d.Q + d.Q = (d.bagCode * 2 + 1) * d.Q := by ring
          wr_omega
        have hbag2_ws : d.bagCode * 2 < 2 ^ ws := by wr_omega
        have hbag2Qa_ws : (d.bagCode * 2) * d.Q < 2 ^ ws := by wr_omega
        have hbag2Q_ws : (d.bagCode * 2) * d.Q + d.qL0 < 2 ^ ws := by wr_omega
        have hbag2Q2_ws : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q < 2 ^ ws := by wr_omega
        have hidx2_ws : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR1v < 2 ^ ws := by wr_omega
        sep_step; sep_step -- seq_assoc, idx1 := ...
        sep_step -- qR1 := mem[pDelta + idx1]
        sep_step -- seq_assoc
        sep_step -- idx2 := ...
        sep_step -- seq_assoc
        sep_step -- tgt := mem[pDelta + idx2]
        try subst idx1; try subst qR1; try subst idx2; try subst tgt; try subst cand
        have htgt_lt : d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR1v]'hidx2_dlen < curRow.length := by
          rw [hcur_len]; exact hdel_lt _ (List.getElem_mem hidx2_dlen)
        have hcMU : cMinUpd (curRow, d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR1v]'hidx2_dlen,
            d.witC1[k]'hk_c1) = 35 := rfl
        sep_step from (curRow, d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR1v]'hidx2_dlen, d.witC1[k]'hk_c1)
        have hupd_succ : child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n (k + 1) =
            child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n k ++
              [(d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR1v]'hidx2_dlen, d.witC1[k]'hk_c1)] := by
          unfold child1UpdList
          rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
          congr 1; dsimp only
          rw [List.getD_eq_getElem d.witC1 d.n hk_c1]
          simp only [hcand_lt, harne, ↓reduceIte, dtaDeltaIdx, Nat.add_zero]
          rw [List.getD_eq_getElem d.delta 0 hidx1_dlen]
          change [((d.delta.getD (((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR1v) 0), d.witC1[k]'hk_c1)] = _
          rw [List.getD_eq_getElem d.delta 0 hidx2_dlen]
        have hrow_succ : curRow.set (d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR1v]'hidx2_dlen)
              (min (curRow.getD (d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR1v]'hidx2_dlen) 0)
                (d.witC1[k]'hk_c1)) =
            applyWitUpdates d.initRow
              (child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n (k + 1)) := by
          rw [hupd_succ, applyWitUpdates_append]; rfl
        sep_apply (congrArg (Assn.list pWitRow) hrow_succ)
        sep_step -- s1 := s1 + 1
    · have hcand_ge : ¬ d.witC1[k]'hk_c1 < d.n := by wr_omega
      have hupd_succ : child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n (k + 1) =
          child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n k := by
        unfold child1UpdList
        rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        dsimp only
        rw [List.getD_eq_getElem d.witC1 d.n hk_c1]
        simp only [hcand_ge, ↓reduceIte, List.append_nil]
      sep_step -- skip
      sep_apply (show Assn.list pWitRow curRow =
          Assn.list pWitRow (applyWitUpdates d.initRow
            (child1UpdList d.arity d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n (k + 1))) by
        rw [hupd_succ])
      sep_step -- s1 := s1 + 1
  · rcases st with ⟨k, _, _, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = d.Q := by wr_omega
    subst hk_eq
    sep_step -- return 0

/-- Folds child-2 witnesses `pWitChild2[0..Q)` into `pWitRow[0..Q)` for `arity = 2`. -/
wram_def witUpdateChild2 (minUpdP : ℕ)
    (pWitChild2, pDelta, Q, pow3, bagCode, qL0, qB1, n, pWitRow) {
  s2 := 0
  while s2 < Q {
    cand := mem[pWitChild2 + s2]
    if cand < n {
      idx1 := ((pow3 * 2) * Q + qB1) * Q + s2
      qR2 := mem[pDelta + idx1]
      idx2 := ((bagCode * 2) * Q + qL0) * Q + qR2
      tgt := mem[pDelta + idx2]
      _r := minUpdP(pWitRow, tgt, cand)
    }
    s2 := s2 + 1
  }
  return 0
}

/-- Pure list of `(tgt, cand)` updates emitted by `witUpdateChild2` for `s2 < k`. -/
def child2UpdList (witC2 delta : List ℕ) (Q pow3 bagCode qL0 qB1 n k : ℕ) :
    List (ℕ × ℕ) :=
  (List.range k).filterMap fun s2 =>
    let cand := witC2.getD s2 n
    if cand < n then
      let qR2 := delta.getD (dtaDeltaIdx Q pow3 0 qB1 s2) 0
      let tgt := delta.getD (dtaDeltaIdx Q bagCode 0 qL0 qR2) 0
      some (tgt, cand)
    else none

structure WitUpdChild2In where
  σ : ℕ
  Q : ℕ
  pow3 : ℕ
  bagCode : ℕ
  qL0 : ℕ
  qB1 : ℕ
  n : ℕ
  witC2 : List ℕ
  delta : List ℕ
  initRow : List ℕ

def witUpdateChild2Spec (ws : ℕ) : Spec WitUpdChild2In where
  pre := fun d args =>
    ⨆ (pWitChild2 : ℕ) (pDelta : ℕ) (pWitRow : ℕ),
      ⌜args = [pWitChild2, pDelta, d.Q, d.pow3, d.bagCode, d.qL0, d.qB1, d.n, pWitRow] ∧
        d.witC2.length = d.Q ∧
        d.delta.length = d.σ * 2 * d.Q * d.Q ∧
        d.initRow.length = d.Q ∧
        d.pow3 < d.σ ∧ d.bagCode < d.σ ∧ d.qL0 < d.Q ∧ d.qB1 < d.Q ∧
        (∀ v ∈ d.delta, v < d.Q) ∧
        d.n + d.σ * 2 * d.Q * d.Q + 32 < 2 ^ ws⌝ *
      Assn.list pWitChild2 d.witC2 *
      Assn.list pDelta d.delta *
      Assn.list pWitRow d.initRow
  post := fun d args o =>
    ⨆ (pWitChild2 : ℕ) (pDelta : ℕ) (pWitRow : ℕ),
      ⌜args = [pWitChild2, pDelta, d.Q, d.pow3, d.bagCode, d.qL0, d.qB1, d.n, pWitRow] ∧
        o = 0⌝ *
      Assn.list pWitChild2 d.witC2 *
      Assn.list pDelta d.delta *
      Assn.list pWitRow (applyWitUpdates d.initRow
        (child2UpdList d.witC2 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB1 d.n d.Q))

set_option maxHeartbeats 1200000 in
theorem witUpdateChild2_meets {ws : ℕ} {prog : Program} {f minUpdP : ℕ}
    (hp_proc : prog.procs[f]? = some (witUpdateChild2 minUpdP))
    (hmu : Meets ws prog minUpdP ((witMinUpdateSpec ws).withCost fun _ _ => 35)) :
    Meets ws prog f ((witUpdateChild2Spec ws).withCost fun d _ => 160 * d.Q + 60) := by
  change Meets ws prog minUpdP ((witMinUpdateSpec ws).withCost fun d _ => cMinUpd d) at hmu
  sep_enter d with hc2_len hdel_len hrow_len hpow3 hbag hqL0 hqB1 hdel_lt hws
  sep_words
  have hQ_pos : 0 < d.Q := by wr_omega
  have hσ_pos : 0 < d.σ := by wr_omega
  have hpC_end : pWitChild2 + d.Q ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpD_end : pDelta + d.σ * 2 * d.Q * d.Q ≤ 2 ^ ws := by
    have hpos : 0 < d.delta.length := by rw [hdel_len]; positivity
    have := hwords_2 (List.ne_nil_of_length_pos hpos); wr_omega
  have hpW_end : pWitRow + d.Q ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hσ2Q_le : d.σ * 2 * d.Q ≤ d.σ * 2 * d.Q * d.Q := Nat.le_mul_of_pos_right _ hQ_pos
  have hσ2_le : d.σ * 2 ≤ d.σ * 2 * d.Q := Nat.le_mul_of_pos_right _ hQ_pos
  have h1 : 1 < 2 ^ ws := by wr_omega
  sep_step -- s2 := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    let k := st.1
    let row := applyWitUpdates d.initRow
      (child2UpdList d.witC2 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB1 d.n k)
    (⟨[pWitChild2, pDelta, d.Q, d.pow3, d.bagCode, d.qL0, d.qB1, d.n, pWitRow,
        k, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      k ≤ d.Q,
      160 * (d.Q - k) + 30,
      [Assn.list pWitChild2 d.witC2, Assn.list pDelta d.delta, Assn.list pWitRow row]⟩ : SInv))
    (fun st => d.Q - st.1)
    from (0, 0, 0, 0, 0, 0, 0) with st
  · rcases st with ⟨k, _, _, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < d.Q := by wr_omega
    have hk_c2 : k < d.witC2.length := by rw [hc2_len]; exact hk_lt
    wr_set curRow := applyWitUpdates d.initRow
      (child2UpdList d.witC2 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB1 d.n k)
    have hcur_len : curRow.length = d.Q := by rw [applyWitUpdates_length, hrow_len]
    have hcand_ws : d.witC2[k]'hk_c2 < 2 ^ ws := hwords_1 _ (List.getElem_mem hk_c2)
    sep_step -- cand := mem[pWitChild2 + s2]
    sep_step -- if cand < n
    · have hcand_lt : d.witC2[k]'hk_c2 < d.n := by wr_omega
      have hp3_2 : d.pow3 * 2 < d.σ * 2 := by wr_omega
      have hp3_2Q : (d.pow3 * 2) * d.Q + d.qB1 < d.σ * 2 * d.Q := by
        have h1' : (d.pow3 * 2 + 1) * d.Q ≤ d.σ * 2 * d.Q := Nat.mul_le_mul_right d.Q hp3_2
        have h2' : (d.pow3 * 2) * d.Q + d.Q = (d.pow3 * 2 + 1) * d.Q := by ring
        wr_omega
      have hidx1_lt : ((d.pow3 * 2) * d.Q + d.qB1) * d.Q + k < d.σ * 2 * d.Q * d.Q := by
        simpa [dtaDeltaIdx] using dtaDeltaIdx_lt (σ := d.σ) hpow3 (by wr_omega : 0 < 2) hqB1 hk_lt
      have hidx1_dlen : ((d.pow3 * 2) * d.Q + d.qB1) * d.Q + k < d.delta.length := by
        rw [hdel_len]; exact hidx1_lt
      have hp3_2_ws : d.pow3 * 2 < 2 ^ ws := by wr_omega
      have hp3_2Qa_ws : (d.pow3 * 2) * d.Q < 2 ^ ws := by wr_omega
      have hp3_2Q_ws : (d.pow3 * 2) * d.Q + d.qB1 < 2 ^ ws := by wr_omega
      have hp3_2Q2_ws : ((d.pow3 * 2) * d.Q + d.qB1) * d.Q < 2 ^ ws := by wr_omega
      have hidx1_ws : ((d.pow3 * 2) * d.Q + d.qB1) * d.Q + k < 2 ^ ws := by wr_omega
      wr_set qR2v := d.delta[((d.pow3 * 2) * d.Q + d.qB1) * d.Q + k]'hidx1_dlen
      have hqR2_lt : qR2v < d.Q := hdel_lt _ (List.getElem_mem hidx1_dlen)
      have hbag2 : d.bagCode * 2 < d.σ * 2 := by wr_omega
      have hbag2Q : (d.bagCode * 2) * d.Q + d.qL0 < d.σ * 2 * d.Q := by
        have h1' : (d.bagCode * 2 + 1) * d.Q ≤ d.σ * 2 * d.Q := Nat.mul_le_mul_right d.Q hbag2
        have h2' : (d.bagCode * 2) * d.Q + d.Q = (d.bagCode * 2 + 1) * d.Q := by ring
        wr_omega
      have hidx2_lt : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR2v < d.σ * 2 * d.Q * d.Q := by
        simpa [dtaDeltaIdx] using dtaDeltaIdx_lt (σ := d.σ) hbag (by wr_omega : 0 < 2) hqL0 hqR2_lt
      have hidx2_dlen : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR2v < d.delta.length := by
        rw [hdel_len]; exact hidx2_lt
      have hbag2_ws : d.bagCode * 2 < 2 ^ ws := by wr_omega
      have hbag2Qa_ws : (d.bagCode * 2) * d.Q < 2 ^ ws := by wr_omega
      have hbag2Q_ws : (d.bagCode * 2) * d.Q + d.qL0 < 2 ^ ws := by wr_omega
      have hbag2Q2_ws : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q < 2 ^ ws := by wr_omega
      have hidx2_ws : ((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR2v < 2 ^ ws := by wr_omega
      sep_step; sep_step -- seq_assoc, idx1 := ...
      sep_step; sep_step -- seq_assoc, qR2 := mem[pDelta + idx1]
      sep_step; sep_step -- seq_assoc, idx2 := ...
      sep_step; sep_step -- seq_assoc, tgt := mem[pDelta + idx2]
      try subst idx1; try subst qR2; try subst idx2; try subst tgt; try subst cand
      have htgt_lt : d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR2v]'hidx2_dlen < curRow.length := by
        rw [hcur_len]; exact hdel_lt _ (List.getElem_mem hidx2_dlen)
      have hcMU : cMinUpd (curRow, d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR2v]'hidx2_dlen,
          d.witC2[k]'hk_c2) = 35 := rfl
      sep_step from (curRow, d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR2v]'hidx2_dlen, d.witC2[k]'hk_c2)
      have hupd_succ : child2UpdList d.witC2 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB1 d.n (k + 1) =
          child2UpdList d.witC2 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB1 d.n k ++
            [(d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR2v]'hidx2_dlen, d.witC2[k]'hk_c2)] := by
        unfold child2UpdList
        rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        congr 1; dsimp only
        rw [List.getD_eq_getElem d.witC2 d.n hk_c2]
        simp only [hcand_lt, ↓reduceIte, dtaDeltaIdx, Nat.add_zero]
        rw [List.getD_eq_getElem d.delta 0 hidx1_dlen]
        change [((d.delta.getD (((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR2v) 0), d.witC2[k]'hk_c2)] = _
        rw [List.getD_eq_getElem d.delta 0 hidx2_dlen]
      have hrow_succ : curRow.set (d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR2v]'hidx2_dlen)
            (min (curRow.getD (d.delta[((d.bagCode * 2) * d.Q + d.qL0) * d.Q + qR2v]'hidx2_dlen) 0)
              (d.witC2[k]'hk_c2)) =
          applyWitUpdates d.initRow
            (child2UpdList d.witC2 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB1 d.n (k + 1)) := by
        rw [hupd_succ, applyWitUpdates_append]; rfl
      sep_apply (congrArg (Assn.list pWitRow) hrow_succ)
      sep_step -- s2 := s2 + 1
    · have hcand_ge : ¬ d.witC2[k]'hk_c2 < d.n := by wr_omega
      have hupd_succ : child2UpdList d.witC2 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB1 d.n (k + 1) =
          child2UpdList d.witC2 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB1 d.n k := by
        unfold child2UpdList
        rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        dsimp only
        rw [List.getD_eq_getElem d.witC2 d.n hk_c2]
        simp only [hcand_ge, ↓reduceIte, List.append_nil]
      sep_step -- skip
      sep_apply (show Assn.list pWitRow curRow =
          Assn.list pWitRow (applyWitUpdates d.initRow
            (child2UpdList d.witC2 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB1 d.n (k + 1))) by
        rw [hupd_succ])
      sep_step -- s2 := s2 + 1
  · rcases st with ⟨k, _, _, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = d.Q := by wr_omega
    subst hk_eq
    sep_step -- return 0

end WramWitUpdateChildren

end MinorDecomp.Dyn
