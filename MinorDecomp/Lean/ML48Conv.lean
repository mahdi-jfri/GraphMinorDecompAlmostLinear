module

public import MinorDecomp.Lean.ML48One
import MinorDecomp.Wram.FastArithHook

/-!
# All records of Main Lemma 4.8 in the form of `combineMain`

The loop `ml48Conv` runs `ml48One` (`ML48One.lean`) on the record of each internal node
`t < nodeNext`, and writes the second forms one after the other from `hp`. It also writes the
table of the descriptors that `combineMain` reads: the address of the descriptor of node `t`, or
`0` if `t` is not internal. The records and their table are not changed.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

/-! ## The second forms of all records -/

/-- The words that `ml48One` writes for the internal nodes among `0, …, m - 1`. -/
def ml48Sum (S : SBDState) (tds : ℕ → TorsoLean) : ℕ → ℕ
  | 0 => 0
  | m + 1 => ml48Sum S tds m + (if S.IsIntNode m then ml48Area (tds m) else 0)

lemma ml48Sum_mono (S : SBDState) (tds : ℕ → TorsoLean) {a b : ℕ} (h : a ≤ b) :
    ml48Sum S tds a ≤ ml48Sum S tds b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp h with rfl | h'
    · exact le_rfl
    · have := ih h'; rw [ml48Sum]; wr_omega

/-- An empty second form, for the nodes that are not internal. -/
def ml48TD0 : TorsoTDData := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, []⟩, ⟨[], []⟩, fun _ => [], []⟩

/-- The second forms of all records, written one after the other from `hp`. -/
def ml48TDs (S : SBDState) (tds : ℕ → TorsoLean) (hp t : ℕ) : TorsoTDData :=
  if S.IsIntNode t then ml48TD (tds t) (hp + ml48Sum S tds t) else ml48TD0

lemma ml48_isInt (S : SBDState) (t : ℕ) : combineIsInt S t = true ↔ S.IsIntNode t := by
  rw [combineIsInt_eq_true]; rfl

lemma ml48_prefix_int (S : SBDState) (tds : ℕ → TorsoLean) (hp : ℕ) {i : ℕ}
    (hint : S.IsIntNode i) :
    torsoTDPrefixAssn S (ml48TDs S tds hp) i * torsoTDAssn (ml48TD (tds i) (hp + ml48Sum S tds i)) =
      torsoTDPrefixAssn S (ml48TDs S tds hp) (i + 1) := by
  rw [torsoTDPrefixAssn, ite_eq_left ((ml48_isInt S i).mpr hint), ml48TDs, ite_eq_left hint]

lemma ml48_prefix_not (S : SBDState) (tds : ℕ → TorsoLean) (hp : ℕ) {i : ℕ}
    (hint : ¬ S.IsIntNode i) :
    torsoTDPrefixAssn S (ml48TDs S tds hp) i = torsoTDPrefixAssn S (ml48TDs S tds hp) (i + 1) := by
  rw [torsoTDPrefixAssn, ite_eq_right (fun h => hint ((ml48_isInt S i).mp h)), mul_one]

/-- The table of the descriptors after `i` steps. -/
def ml48DescPre (S : SBDState) (tds : ℕ → TorsoLean) (hp i nn : ℕ) : List ℕ :=
  (List.range i).map (fun t => (ml48TDs S tds hp t).layout.descP) ++ List.replicate (nn - i) 0

lemma ml48_length_descPre (S : SBDState) (tds : ℕ → TorsoLean) (hp : ℕ) {i nn : ℕ}
    (h : i ≤ nn) : (ml48DescPre S tds hp i nn).length = nn := by
  simp [ml48DescPre]; wr_omega

lemma ml48_descPre_step (S : SBDState) (tds : ℕ → TorsoLean) (hp : ℕ) {i nn : ℕ} (h : i < nn)
    (v : ℕ) (hv : (ml48TDs S tds hp i).layout.descP = v) :
    (ml48DescPre S tds hp i nn).set i v = ml48DescPre S tds hp (i + 1) nn := by
  unfold ml48DescPre
  rw [List.set_append_right _ _ (by simp), List.length_map, List.length_range, Nat.sub_self,
    show nn - i = (nn - (i + 1)) + 1 by wr_omega, List.replicate_succ, List.set_cons_zero,
    List.range_succ, List.map_append, List.append_assoc, ← hv]
  rfl

lemma ml48_descPre_end (S : SBDState) (tds : ℕ → TorsoLean) (hp : ℕ) :
    ml48DescPre S tds hp S.nodeNext S.nodeNext = combineTDDescList S (ml48TDs S tds hp) := by
  simp [ml48DescPre, combineTDDescList]

/-! ## One record out of all -/

/-- The words of the records of the internal nodes among `0, …, m - 1` other than `i`. -/
def tlExcept (S : SBDState) (tds : ℕ → TorsoLean) (i : ℕ) : ℕ → Assn
  | 0 => Assn.emp
  | m + 1 => tlExcept S tds i m * (if m ≠ i ∧ S.IsIntNode m then (tds m).assn else Assn.emp)

lemma tlAssn_split (S : SBDState) (tds : ℕ → TorsoLean) {i m : ℕ} (him : i < m)
    (hint : S.IsIntNode i) : tlAssn S tds m = (tds i).assn * tlExcept S tds i m := by
  induction m with
  | zero => wr_omega
  | succ m ih =>
    simp only [tlAssn, tlExcept]
    rcases Nat.lt_succ_iff_lt_or_eq.mp him with hlt | rfl
    · have hne : m ≠ i := by wr_omega
      rw [ih hlt]
      by_cases hm : S.IsIntNode m
      · rw [ite_eq_left hm, ite_eq_left ⟨hne, hm⟩]; ac_rfl
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.2), ← Assn.one_def, mul_one, mul_one]
    · have heq : ∀ k ≤ i, tlAssn S tds k = tlExcept S tds i k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [tlAssn, tlExcept, ihk (by wr_omega)]
          have hne : k ≠ i := by wr_omega
          by_cases hk' : S.IsIntNode k
          · rw [ite_eq_left hk', ite_eq_left ⟨hne, hk'⟩]
          · rw [ite_eq_right hk', ite_eq_right (fun h => hk' h.2)]
      rw [heq i le_rfl, ite_eq_left hint, ite_eq_right (fun h => h.1 rfl), ← Assn.one_def, mul_one]
      ac_rfl

lemma ml48_tlTable_succ (S : SBDState) (tds : ℕ → TorsoLean) (m : ℕ) :
    tlTable S tds (m + 1) = tlTable S tds m ++ tlRow S tds m := by
  simp [tlTable, List.range_succ, List.flatMap_append]

lemma ml48_length_tlRow (S : SBDState) (tds : ℕ → TorsoLean) (t : ℕ) :
    (tlRow S tds t).length = 4 := by
  unfold tlRow; split_ifs <;> rfl

lemma ml48_length_tlTable (S : SBDState) (tds : ℕ → TorsoLean) (m : ℕ) :
    (tlTable S tds m).length = 4 * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ml48_tlTable_succ, List.length_append, ih, ml48_length_tlRow]; ring

/-- Word `j` of row `i` of the table. -/
lemma ml48_table_get (S : SBDState) (tds : ℕ → TorsoLean) {i m j : ℕ} (him : i < m) (hj : j < 4) :
    (tlTable S tds m)[4 * i + j]'(by rw [ml48_length_tlTable]; wr_omega) =
      (tlRow S tds i)[j]'(by rw [ml48_length_tlRow]; exact hj) := by
  induction m with
  | zero => wr_omega
  | succ m ih =>
    simp only [ml48_tlTable_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp him with hlt | rfl
    · rw [List.getElem_append_left (by rw [ml48_length_tlTable]; wr_omega)]
      exact ih hlt
    · rw [List.getElem_append_right (by rw [ml48_length_tlTable]; wr_omega)]
      simp only [ml48_length_tlTable, Nat.add_sub_cancel_left]

/-! ## The loop -/

/-- Run `ml48One` (`oneP`) on the record of each internal node `t < nn`, from `hp` on, and write
the address of the second form of node `t` at `tdP + t` (`0` if `t` is not internal). The
result is the first word after the second forms. -/
wram_def ml48Conv (oneP : ℕ) (nActP, nLeafP, nn, tP, tdP, hp) {
  t := 0
  while t < nn {
    act := mem[nActP + t]
    if act == 1 {
      lf := mem[nLeafP + t]
      if lf == 0 {
        n := mem[tP + 4 * t]
        vP := mem[(tP + 4 * t) + 1]
        bP := mem[(tP + 4 * t) + 2]
        eP := mem[(tP + 4 * t) + 3]
        mem[tdP + t] := hp
        hp := oneP(n, vP, bP, eP, hp)
      } else {
        mem[tdP + t] := 0
      }
    } else {
      mem[tdP + t] := 0
    }
    act := 0
    lf := 0
    n := 0
    vP := 0
    bP := 0
    eP := 0
    t := t + 1
  }
  return hp
}

/-- The conditions on a record that `ml48One` needs. -/
def ML48RecOk (w : ℕ) (T : TorsoLean) : Prop :=
  T.vMap.length = T.Pt.n ∧
    (∀ e ∈ T.D.treeEdges, e.1 < T.D.bags.length ∧ e.2 < T.D.bags.length) ∧ T.AddrsOk w

/-- The input of `ml48Conv`: the layout and the store, the records, and the words of the tank
that are left after the second forms. -/
structure ML48ConvIn where
  L : SBDLayout
  S : SBDState
  tds : ℕ → TorsoLean
  r : ℕ

/-- `ml48Conv`: the store, the records and their table are kept; the table at `tdP` and the
second forms `ml48TDs` at `hp` are written, and the result is the first word after them. -/
def ml48ConvSpec (w : ℕ) : Spec ML48ConvIn where
  pre := fun x args => ⨆ (tP : ℕ) (tdP : ℕ) (h0 : ℕ),
    ⌜args = [x.L.nActiveP, x.L.nIsLeafP, x.S.nodeNext, tP, tdP, h0] ∧
      x.S.nActive.length = x.S.capN ∧ x.S.nIsLeaf.length = x.S.capN ∧
      x.S.nodeNext ≤ x.S.capN ∧
      (∀ t < x.S.nodeNext, x.S.IsIntNode t → ML48RecOk w (x.tds t)) ∧
      x.L.nActiveP + x.S.capN < 2 ^ w ∧ x.L.nIsLeafP + x.S.capN < 2 ^ w ∧
      tP + 4 * x.S.capN < 2 ^ w ∧ tdP + x.S.nodeNext < 2 ^ w ∧
      h0 + ml48Sum x.S x.tds x.S.nodeNext + x.r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list tP (tlTable x.S x.tds x.S.capN) * tlAssn x.S x.tds x.S.capN *
      Assn.list tdP (List.replicate x.S.nodeNext 0) *
      Assn.tank h0 (ml48Sum x.S x.tds x.S.nodeNext + x.r)
  post := fun x args v => ⨆ (tP : ℕ) (tdP : ℕ) (h0 : ℕ),
    ⌜args = [x.L.nActiveP, x.L.nIsLeafP, x.S.nodeNext, tP, tdP, h0] ∧
      v = h0 + ml48Sum x.S x.tds x.S.nodeNext⌝ *
    sbdAssn x.L x.S * Assn.list tP (tlTable x.S x.tds x.S.capN) * tlAssn x.S x.tds x.S.capN *
      Assn.list tdP (combineTDDescList x.S (ml48TDs x.S x.tds h0)) *
      torsoTDPrefixAssn x.S (ml48TDs x.S x.tds h0) x.S.nodeNext *
      Assn.tank (h0 + ml48Sum x.S x.tds x.S.nodeNext) x.r * Assn.gc

theorem ml48Conv_meets {w : ℕ} {p : Program} {f oneP : ℕ}
    (hp : p.procs[f]? = some (ml48Conv oneP))
    (hone : Meets w p oneP ((ml48OneSpec w).withCost fun x _ => 300 * ml48Area x.1)) :
    Meets w p f ((ml48ConvSpec w).withCost fun x _ =>
      300 * ml48Sum x.S x.tds x.S.nodeNext + 120 * x.S.nodeNext + 40) := by
  sep_enter ⟨L, S, tds, r⟩ with hlA hlL hnc hok hwA hwL htP htd hh0 hw
  sep_apply (show Assn.list tdP (List.replicate S.nodeNext 0) =
      Assn.list tdP (ml48DescPre S tds h0 0 S.nodeNext) *
        torsoTDPrefixAssn S (ml48TDs S tds h0) 0 by
    simp [ml48DescPre, torsoTDPrefixAssn])
  sep_apply (Assn.le_mul_gc (sbdAssn L S))
  have h00 : ml48Sum S tds 0 = 0 := rfl
  sep_step
  sep_while (fun (i : ℕ) =>
    (⟨[L.nActiveP, L.nIsLeafP, S.nodeNext, tP, tdP, h0 + ml48Sum S tds i, i, 0, 0, 0, 0, 0, 0],
      i ≤ S.nodeNext,
      300 * (ml48Sum S tds S.nodeNext - ml48Sum S tds i) + 120 * (S.nodeNext - i) + 20,
      [sbdAssn L S, Assn.list tP (tlTable S tds S.capN), tlAssn S tds S.capN,
        Assn.list tdP (ml48DescPre S tds h0 i S.nodeNext),
        torsoTDPrefixAssn S (ml48TDs S tds h0) i,
        Assn.tank (h0 + ml48Sum S tds i) (ml48Sum S tds S.nodeNext - ml48Sum S tds i + r),
        Assn.gc]⟩ : SInv))
    (fun i => S.nodeNext - i)
    from 0
    with i
  · have hSm := ml48Sum_mono S tds (show i + 1 ≤ S.nodeNext by wr_omega)
    have hlD := ml48_length_descPre S tds h0 (show i ≤ S.nodeNext by wr_omega)
    have hlT := ml48_length_tlTable S tds S.capN
    -- The nodes that are not internal: nothing is written but a `0` in the table.
    have hnot : ∀ (hnint : ¬ S.IsIntNode i),
        ml48Sum S tds (i + 1) = ml48Sum S tds i ∧
        (ml48TDs S tds h0 i).layout.descP = 0 := by
      intro hnint
      refine ⟨by rw [ml48Sum, ite_eq_right hnint, Nat.add_zero], ?_⟩
      rw [ml48TDs, ite_eq_right hnint]; rfl
    sep_apply (sbdAssn_unfold L S)
    sep_apply (sbdNodeAssn_unfold L S)
    sep_step
    sep_step
    · sep_step
      sep_step
      sep_step
      · -- An internal node: `ml48One` writes the second form of its record.
        have hint : S.IsIntNode i := by
          unfold SBDState.IsIntNode
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
          exact ⟨by rw [← hact]; exact hcond_1, by rw [← hlf]; exact hcond_2⟩
        obtain ⟨hvl, hE, hAd⟩ := hok i hcond hint
        have hr : ∀ j (hj : j < 4), (tlTable S tds S.capN)[4 * i + j]'(by wr_omega) =
            [(tds i).Pt.n, (tds i).vP, (tds i).bP, (tds i).eP][j]'(by simpa using hj) := by
          intro j hj
          rw [ml48_table_get S tds (by wr_omega) hj]
          simp [tlRow, hint]
        have hr0 := hr 0 (by norm_num)
        have hr1 := hr 1 (by norm_num)
        have hr2 := hr 2 (by norm_num)
        have hr3 := hr 3 (by norm_num)
        simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hr0 hr1 hr2 hr3
        have hS1 : ml48Sum S tds (i + 1) = ml48Sum S tds i + ml48Area (tds i) := by
          rw [ml48Sum, ite_eq_left hint]
        iterate 8 sep_step
        rw [hr0] at hn
        rw [hr1] at hvP
        rw [hr2] at hbP
        rw [hr3] at heP
        subst hn hvP hbP heP
        sep_step
        sep_step
        rw [ml48_descPre_step S tds h0 hcond _ (by simp [ml48TDs, hint, ml48TD])]
        sep_apply (tlAssn_split S tds (m := S.capN) (by wr_omega) hint)
        sep_step from ((tds i, ml48Sum S tds S.nodeNext - ml48Sum S tds (i + 1) + r) :
          TorsoLean × ℕ)
        sep_apply (tlAssn_split S tds (m := S.capN) (by wr_omega) hint).symm
        sep_apply (ml48_prefix_int S tds h0 hint)
        sep_apply (sbdNodeAssn_unfold L S).symm
        sep_apply (sbdAssn_unfold L S).symm
        iterate 7 sep_step
      · -- A leaf: only a `0` in the table.
        have hnint : ¬ S.IsIntNode i := by
          unfold SBDState.IsIntNode
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
          intro h; apply ‹lf ≠ 0›; rw [hlf]; exact h.2
        obtain ⟨e1, e2⟩ := hnot hnint
        sep_step
        rw [ml48_descPre_step S tds h0 hcond 0 e2]
        sep_apply (ml48_prefix_not S tds h0 hnint)
        sep_apply (sbdNodeAssn_unfold L S).symm
        sep_apply (sbdAssn_unfold L S).symm
        iterate 7 sep_step
    · -- A node that is not active: only a `0` in the table.
      have hnint : ¬ S.IsIntNode i := by
        unfold SBDState.IsIntNode
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        intro h; apply ‹act ≠ 1›; rw [hact]; exact h.1
      obtain ⟨e1, e2⟩ := hnot hnint
      sep_step
      rw [ml48_descPre_step S tds h0 hcond 0 e2]
      sep_apply (ml48_prefix_not S tds h0 hnint)
      sep_apply (sbdNodeAssn_unfold L S).symm
      sep_apply (sbdAssn_unfold L S).symm
      iterate 7 sep_step
  · have hi : i = S.nodeNext := by wr_omega
    subst hi
    rw [ml48_descPre_end]
    sep_run

end MinorDecomp
