module

public import MinorDecomp.Dyn.WramBK
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM State Checks for the Bodlaender–Kloks Treewidth Automaton (`[Dyn2023, Lemma A.3]`)

This file implements and verifies the state-level checking procedures for the Bodlaender–Kloks
treewidth automaton `bkAutomatonDet w W` (`MinorDecomp/Dyn/BKAutomaton.lean`), taking the width
parameters `tw` and `W` at run time (never baking `tw`, `W`, or any table into the program) and
building directly on `typSeqMod` (`WramTypicalSeq.lean`) and `bkCoreMod` (`WramBK.lean`):

* **Permutation and relation checks (`bkCheckBij`, `bkCheckPermNode`, `bkCheckPerm`, `bkCharRel`,
  `bkCharIso`, `bkCharLe`):** decides `BKCharIso q₁ q₂` (`mode = 0`) and `BKCharLe q₁ q₂`
  (`mode = 1`) on flat-encoded `BKState tw W` buffers by enumerating trunk bijections via `odoNext`.
* **Same-trunk join check (`bkAlphaCard`, `bkJoinNode`, `bkJoinSame`):** decides the same-trunk
  `BKJoin` relation (`bkJoin_iff_same_trunk`) using `bkSameTrunk` and `inTypSums`.
* **State validity check (`bkCheckValidNode`, `bkCheckValidBnd`, `bkCheckValid`):** decides
  whether a flat buffer (with zero-padded tail) encodes a valid `BKState tw W` for boundary size
  `b` (`q.IsValid b`), using `bkAncMat`, `typSeq`, and the unique-top-node characterization of
  nonempty ancestor-convex subsets of a rooted tree (`unique_top_iff_top_and_convex`).
* **Composed deterministic module (`bkChecksMod`, `bkChecksMod_noRand`).**
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

namespace MinorDecomp.Dyn

/-! ## Section 1: Pure Separation Helpers and Buffer-Level Predicates -/

section BKChecksMath

/-- Split `Assn.block p cap` into a length-`m` list at `p` plus the trailing block. -/
lemma block_split_list {p m cap : ℕ} (hle : m ≤ cap) :
    Assn.block p cap =
      ⨆ (D : List ℕ), ⌜D.length = m⌝ * Assn.list p D * Assn.block (p + m) (cap - m) := by
  have hcap : cap = m + (cap - m) := (Nat.add_sub_of_le hle).symm
  conv_lhs => rw [hcap, Assn.block_add]; arg 1; unfold Assn.block
  rw [Assn.iSup_mul]

/-- Merge a length-`m` list at `p` with the trailing `Assn.block (p + m) (cap - m)`. -/
lemma list_block_le_block {p m cap : ℕ} {xs : List ℕ} (hlen : xs.length = m) (hle : m ≤ cap) :
    Assn.list p xs * Assn.block (p + m) (cap - m) ≤ Assn.block p cap := by
  have hcap : cap = m + (cap - m) := (Nat.add_sub_of_le hle).symm
  conv_rhs => rw [hcap, Assn.block_add]
  exact Assn.mul_le_mul_of_le (Assn.list_le_block hlen) le_rfl

/-- Merge two adjacent blocks `m` and `cap - m` into `Assn.block p cap`. -/
lemma block_merge_le {p m cap : ℕ} (hle : m ≤ cap) :
    Assn.block p m * Assn.block (p + m) (cap - m) ≤ Assn.block p cap := by
  have hcap : cap = m + (cap - m) := (Nat.add_sub_of_le hle).symm
  conv_rhs => rw [hcap, Assn.block_add]

/-- Helper for `copySlice` into a buffer of exact length `m` at offset `0`. -/
lemma copySlice_zero_eq {A D : List ℕ} {i m : ℕ} (hD : D.length = m) :
    D.take 0 ++ ((A.drop i).take m ++ D.drop (0 + m)) = (A.drop i).take m := by
  simp [List.drop_eq_nil_of_le (le_of_eq hD)]

/-- Helper: `W + 2 * tw + 6 < 2 ^ ws` from `bkStateWords tw W + 16 < 2 ^ ws`. -/
lemma bkNodeWords_lt_of_stateWords {tw W ws : ℕ} (h : bkStateWords tw W + 16 < 2 ^ ws) :
    W + 2 * tw + 6 < 2 ^ ws := by
  have hM1 : 1 ≤ bkMaxNodes W := by unfold bkMaxNodes; wr_nlinarith
  have hmul : bkNodeWords tw W ≤ bkMaxNodes W * bkNodeWords tw W :=
    Nat.le_mul_of_pos_left _ hM1
  unfold bkStateWords bkNodeWords at h hmul; wr_omega

/-- Helper: `bkMaxNodes W ≤ bkStateWords tw W`. -/
lemma bkMaxNodes_le_stateWords (tw W : ℕ) : bkMaxNodes W ≤ bkStateWords tw W := by
  unfold bkStateWords bkNodeWords
  have : bkMaxNodes W * 1 ≤ bkMaxNodes W * (W + 2 * tw + 6) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

/-- Helper: node `i < bkMaxNodes W` fits inside `bkStateWords tw W`. -/
lemma bkNode_end_le_stateWords {tw W i : ℕ} (hi : i < bkMaxNodes W) :
    1 + i * bkNodeWords tw W + bkNodeWords tw W ≤ bkStateWords tw W := by
  unfold bkStateWords
  have : (i + 1) * bkNodeWords tw W ≤ bkMaxNodes W * bkNodeWords tw W :=
    Nat.mul_le_mul_right _ (by wr_omega)
  rw [Nat.add_mul, Nat.one_mul] at this; wr_omega

/-- `perm` represents a bijection `Fin m ≃ Fin m`. -/
def IsPermList (perm : List ℕ) (m : ℕ) : Prop :=
  perm.length = m ∧ (∀ i < m, perm.getD i 0 < m) ∧
    (∀ i j, i < m → j < m → perm.getD i 0 = perm.getD j 0 → i = j)

/-- Convert a valid `IsPermList` into `Fin m ≃ Fin m`. -/
noncomputable def equivOfPermList {perm : List ℕ} {m : ℕ} (hp : IsPermList perm m) :
    Fin m ≃ Fin m :=
  Equiv.ofBijective (fun i : Fin m => ⟨perm.getD i.1 0, hp.2.1 i.1 i.2⟩)
    ((Finite.injective_iff_bijective).mp fun i j hij =>
      Fin.ext (hp.2.2 i.1 j.1 i.2 j.2 (congrArg Fin.val hij)))

/-- Convert an `Equiv` `Fin m ≃ Fin m` into a `List ℕ` satisfying `IsPermList`. -/
def permListOfEquiv {m : ℕ} (e : Fin m ≃ Fin m) : List ℕ :=
  (List.finRange m).map fun i => (e i).1

lemma permListOfEquiv_isPermList {m : ℕ} (e : Fin m ≃ Fin m) :
    IsPermList (permListOfEquiv e) m := by
  refine ⟨by simp [permListOfEquiv], fun i hi => ?_, fun i j hi hj heq => ?_⟩
  · rw [List.getD_eq_getElem _ _ (by simp [permListOfEquiv]; wr_omega)]
    simp only [permListOfEquiv, List.getElem_map, List.getElem_finRange]
    exact (e ⟨i, hi⟩).2
  · rw [List.getD_eq_getElem _ _ (by simp [permListOfEquiv]; wr_omega),
        List.getD_eq_getElem _ _ (by simp [permListOfEquiv]; wr_omega)] at heq
    simp only [permListOfEquiv, List.getElem_map, List.getElem_finRange] at heq
    exact congrArg Fin.val (e.injective (Fin.ext heq))

lemma permListOfEquiv_getD {m : ℕ} (e : Fin m ≃ Fin m) {i : ℕ} (hi : i < m) :
    (permListOfEquiv e).getD i 0 = (e ⟨i, hi⟩).1 := by
  rw [List.getD_eq_getElem _ _ (by simp [permListOfEquiv]; wr_omega)]
  simp [permListOfEquiv]

/-- Buffer-level per-node permutation check for `mode = 0` (`BKCharIso`) or `mode ≠ 0` (`BKCharLe`). -/
def BufCheckPermNode (buf1 buf2 : List ℕ) (tw W mode : ℕ) (perm : List ℕ) (i : ℕ) : Prop :=
  let stride := bkNodeWords tw W
  let m := buf1.getD 0 0
  let j := perm.getD i 0
  let p1 := buf1.getD (1 + i * stride) 0
  let p2 := buf2.getD (1 + j * stride) 0
  let l1 := buf1.getD (1 + i * stride + W + 2) 0
  let l2 := buf2.getD (1 + j * stride + W + 2) 0
  let s1 := (buf1.drop (1 + i * stride + W + 3)).take l1
  let s2 := (buf2.drop (1 + j * stride + W + 3)).take l2
  (if p1 = 0 then p2 = 0 else p1 - 1 < m ∧ p2 = perm.getD (p1 - 1) 0 + 1) ∧
  (buf1.drop (1 + i * stride + 1)).take (W + 1) = (buf2.drop (1 + j * stride + 1)).take (W + 1) ∧
  (if mode = 0 then l1 = l2 ∧ s1 = s2 else ExtLe s1 s2)

/-- Buffer-level full permutation check. -/
def BufCheckPerm (buf1 buf2 : List ℕ) (tw W mode : ℕ) (perm : List ℕ) : Prop :=
  let m := buf1.getD 0 0
  buf1.getD 0 0 = buf2.getD 0 0 ∧ IsPermList perm m ∧
    ∀ i < m, BufCheckPermNode buf1 buf2 tw W mode perm i

/-- Buffer-level relation (`mode = 0` → `BKCharIso`, `mode ≠ 0` → `BKCharLe`). -/
def BufCharRel (buf1 buf2 : List ℕ) (tw W mode : ℕ) : Prop :=
  ∃ perm, BufCheckPerm buf1 buf2 tw W mode perm

private lemma equivOfPermList_trans_cast_apply {m1 m2 : ℕ} {perm : List ℕ}
    (hp : IsPermList perm m1) (hm : m1 = m2) {i : ℕ} (hi : i < m1) :
    ((equivOfPermList hp).trans (Equiv.cast (congrArg Fin hm))) ⟨i, hi⟩ =
      ⟨perm.getD i 0, hm ▸ hp.2.1 i hi⟩ := by
  cases hm; rfl

private lemma equivOfPermList_permListOfEquiv_cast {m1 m2 : ℕ} (e : Fin m1 ≃ Fin m2)
    (hm : m1 = m2) :
    let e0 : Fin m1 ≃ Fin m1 := e.trans (Equiv.cast (congrArg Fin hm.symm))
    ((equivOfPermList (permListOfEquiv_isPermList e0)).trans (Equiv.cast (congrArg Fin hm))) = e := by
  cases hm
  ext ⟨i, hi⟩
  exact permListOfEquiv_getD e hi

lemma bufCheckPerm_encodeBKState_iff {tw W mode : ℕ} (q1 q2 : BKState tw W) (perm : List ℕ) :
    BufCheckPerm (encodeBKState tw W q1) (encodeBKState tw W q2) tw W mode perm ↔
      ∃ (hm : q1.1.1 = q2.1.1) (hp : IsPermList perm q1.1.1),
        let e : Fin q1.1.1 ≃ Fin q2.1.1 :=
          (equivOfPermList hp).trans (Equiv.cast (congrArg Fin hm))
        (∀ i, q2.2.parent (e i) = (q1.2.parent i).map e) ∧
        (∀ i, q2.2.alpha (e i) = q1.2.alpha i) ∧
        (∀ i, if mode = 0 then q2.2.seq (e i) = q1.2.seq i
              else ExtLe (q1.2.seq i).1 (q2.2.seq (e i)).1) := by
  have hlen1 := encodeBKState_length tw W q1
  have hlen2 := encodeBKState_length tw W q2
  have h01 : (encodeBKState tw W q1).getD 0 0 = q1.1.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen1]; unfold bkStateWords; wr_omega)]
    exact encodeBKState_getElem_zero tw W q1
  have h02 : (encodeBKState tw W q2).getD 0 0 = q2.1.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen2]; unfold bkStateWords; wr_omega)]
    exact encodeBKState_getElem_zero tw W q2
  unfold BufCheckPerm BufCheckPermNode
  simp only [h01, h02]
  constructor
  · rintro ⟨hm, hp, hnode⟩
    refine ⟨hm, hp, ?_, ?_, ?_⟩
    · intro ⟨i, hi⟩
      obtain ⟨hpar, _, _⟩ := hnode i hi
      have hj : perm.getD i 0 < q2.1.1 := hm ▸ hp.2.1 i hi
      have hp1 : (encodeBKState tw W q1).getD (1 + i * bkNodeWords tw W) 0 =
          match q1.2.parent ⟨i, hi⟩ with | none => 0 | some p => p.1 + 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen1]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q1.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_par tw W q1 hi
      have hp2 : (encodeBKState tw W q2).getD (1 + perm.getD i 0 * bkNodeWords tw W) 0 =
          match q2.2.parent ⟨perm.getD i 0, hj⟩ with | none => 0 | some p => p.1 + 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen2]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := perm.getD i 0) (by have := q2.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_par tw W q2 hj
      rw [equivOfPermList_trans_cast_apply hp hm hi]
      cases hq1p : q1.2.parent ⟨i, hi⟩ with
      | none =>
        rw [hq1p] at hp1; change (encodeBKState tw W q1).getD (1 + i * bkNodeWords tw W) 0 = 0 at hp1
        rw [hp1] at hpar
        simp only [↓reduceIte, Option.map_none] at hpar ⊢
        cases hq2p : q2.2.parent ⟨perm.getD i 0, hj⟩ with
        | none => rfl
        | some p =>
          rw [hq2p] at hp2; change (encodeBKState tw W q2).getD (1 + perm.getD i 0 * bkNodeWords tw W) 0 = p.1 + 1 at hp2
          rw [hp2] at hpar; exfalso; wr_omega
      | some p =>
        rw [hq1p] at hp1; change (encodeBKState tw W q1).getD (1 + i * bkNodeWords tw W) 0 = p.1 + 1 at hp1
        rw [hp1] at hpar
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Option.map_some] at hpar ⊢
        cases hq2p : q2.2.parent ⟨perm.getD i 0, hj⟩ with
        | none =>
          rw [hq2p] at hp2; change (encodeBKState tw W q2).getD (1 + perm.getD i 0 * bkNodeWords tw W) 0 = 0 at hp2
          rw [hp2] at hpar; exfalso; wr_omega
        | some p2 =>
          rw [hq2p] at hp2; change (encodeBKState tw W q2).getD (1 + perm.getD i 0 * bkNodeWords tw W) 0 = p2.1 + 1 at hp2
          rw [hp2] at hpar
          congr 1; apply Fin.ext
          rw [equivOfPermList_trans_cast_apply hp hm p.2]
          dsimp only; wr_omega
    · intro ⟨i, hi⟩
      obtain ⟨_, halpha, _⟩ := hnode i hi
      have hj : perm.getD i 0 < q2.1.1 := hm ▸ hp.2.1 i hi
      rw [equivOfPermList_trans_cast_apply hp hm hi]
      rw [encodeBKState_slice_alpha tw W q1 hi, encodeBKState_slice_alpha tw W q2 hj] at halpha
      ext ⟨k, hk⟩
      have hg := congrArg (fun l => l.getD k 0) halpha
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_map, List.getElem_map, List.getElem_finRange] at hg
      by_cases h1 : (⟨k, hk⟩ : Fin (W + 1)) ∈ q1.2.alpha ⟨i, hi⟩ <;>
        by_cases h2 : (⟨k, hk⟩ : Fin (W + 1)) ∈ q2.2.alpha ⟨perm.getD i 0, hj⟩ <;>
        simp_all
    · intro ⟨i, hi⟩
      obtain ⟨_, _, hseq⟩ := hnode i hi
      have hj : perm.getD i 0 < q2.1.1 := hm ▸ hp.2.1 i hi
      rw [equivOfPermList_trans_cast_apply hp hm hi]
      have hl1 : (encodeBKState tw W q1).getD (1 + i * bkNodeWords tw W + W + 2) 0 = (q1.2.seq ⟨i, hi⟩).1.length := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen1]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q1.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_seqLen tw W q1 hi
      have hl2 : (encodeBKState tw W q2).getD (1 + perm.getD i 0 * bkNodeWords tw W + W + 2) 0 = (q2.2.seq ⟨perm.getD i 0, hj⟩).1.length := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen2]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := perm.getD i 0) (by have := q2.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_seqLen tw W q2 hj
      rw [hl1, hl2, encodeBKState_slice_seq tw W q1 hi, encodeBKState_slice_seq tw W q2 hj] at hseq
      split_ifs at hseq ⊢
      · exact Subtype.ext hseq.2.symm
      · exact hseq
  · rintro ⟨hm, hp, hpar, halpha, hseq⟩
    refine ⟨hm, hp, fun i hi => ?_⟩
    have hj : perm.getD i 0 < q2.1.1 := hm ▸ hp.2.1 i hi
    have heval := equivOfPermList_trans_cast_apply hp hm hi
    refine ⟨?_, ?_, ?_⟩
    · have hp1 : (encodeBKState tw W q1).getD (1 + i * bkNodeWords tw W) 0 =
          match q1.2.parent ⟨i, hi⟩ with | none => 0 | some p => p.1 + 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen1]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q1.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_par tw W q1 hi
      have hp2 : (encodeBKState tw W q2).getD (1 + perm.getD i 0 * bkNodeWords tw W) 0 =
          match q2.2.parent ⟨perm.getD i 0, hj⟩ with | none => 0 | some p => p.1 + 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen2]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := perm.getD i 0) (by have := q2.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_par tw W q2 hj
      rw [hp1, hp2]
      have hpi := hpar ⟨i, hi⟩
      rw [heval] at hpi
      cases hq1p : q1.2.parent ⟨i, hi⟩ with
      | none =>
        rw [hq1p, Option.map_none] at hpi
        rw [hpi]; simp
      | some p =>
        rw [hq1p, Option.map_some] at hpi
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        refine ⟨p.2, ?_⟩
        rw [hpi, equivOfPermList_trans_cast_apply hp hm p.2]
    · rw [encodeBKState_slice_alpha tw W q1 hi, encodeBKState_slice_alpha tw W q2 hj]
      have hai := halpha ⟨i, hi⟩
      rw [heval] at hai
      rw [hai]
    · have hl1 : (encodeBKState tw W q1).getD (1 + i * bkNodeWords tw W + W + 2) 0 = (q1.2.seq ⟨i, hi⟩).1.length := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen1]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q1.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_seqLen tw W q1 hi
      have hl2 : (encodeBKState tw W q2).getD (1 + perm.getD i 0 * bkNodeWords tw W + W + 2) 0 = (q2.2.seq ⟨perm.getD i 0, hj⟩).1.length := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen2]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := perm.getD i 0) (by have := q2.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
        exact encodeBKState_getElem_seqLen tw W q2 hj
      rw [hl1, hl2, encodeBKState_slice_seq tw W q1 hi, encodeBKState_slice_seq tw W q2 hj]
      have hsi := hseq ⟨i, hi⟩
      rw [heval] at hsi
      split_ifs at hsi ⊢
      · rw [hsi]; exact ⟨rfl, rfl⟩
      · exact hsi

theorem bufCharRel_encodeBKState_iso_iff {tw W : ℕ} (q1 q2 : BKState tw W) :
    BufCharRel (encodeBKState tw W q1) (encodeBKState tw W q2) tw W 0 ↔ BKCharIso q1 q2 := by
  constructor
  · rintro ⟨perm, hperm⟩
    obtain ⟨hm, hp, hpar, halpha, hseq⟩ := (bufCheckPerm_encodeBKState_iff q1 q2 perm).mp hperm
    exact ⟨(equivOfPermList hp).trans (Equiv.cast (congrArg Fin hm)), hpar, halpha,
      fun i => by simpa using hseq i⟩
  · rintro ⟨e, hpar, halpha, hseq⟩
    have hm : q1.1.1 = q2.1.1 := by simpa using Fintype.card_congr e
    let e0 : Fin q1.1.1 ≃ Fin q1.1.1 := e.trans (Equiv.cast (congrArg Fin hm.symm))
    have he := equivOfPermList_permListOfEquiv_cast e hm
    refine ⟨permListOfEquiv e0, (bufCheckPerm_encodeBKState_iff q1 q2 _).mpr ⟨hm, permListOfEquiv_isPermList e0, ?_, ?_, ?_⟩⟩
    · rw [he]; exact hpar
    · rw [he]; exact halpha
    · rw [he]; intro i; simp [hseq i]

theorem bufCharRel_encodeBKState_le_iff {tw W : ℕ} (q1 q2 : BKState tw W) :
    BufCharRel (encodeBKState tw W q1) (encodeBKState tw W q2) tw W 1 ↔ BKCharLe q1 q2 := by
  constructor
  · rintro ⟨perm, hperm⟩
    obtain ⟨hm, hp, hpar, halpha, hseq⟩ := (bufCheckPerm_encodeBKState_iff q1 q2 perm).mp hperm
    exact ⟨(equivOfPermList hp).trans (Equiv.cast (congrArg Fin hm)), hpar, halpha,
      fun i => by simpa using hseq i⟩
  · rintro ⟨e, hpar, halpha, hseq⟩
    have hm : q1.1.1 = q2.1.1 := by simpa using Fintype.card_congr e
    let e0 : Fin q1.1.1 ≃ Fin q1.1.1 := e.trans (Equiv.cast (congrArg Fin hm.symm))
    have he := equivOfPermList_permListOfEquiv_cast e hm
    refine ⟨permListOfEquiv e0, (bufCheckPerm_encodeBKState_iff q1 q2 _).mpr ⟨hm, permListOfEquiv_isPermList e0, ?_, ?_, ?_⟩⟩
    · rw [he]; exact hpar
    · rw [he]; exact halpha
    · rw [he]; intro i; simp [hseq i]

/-- Sum of `alpha` indicator entries of node `i` in `buf`. -/
def bufAlphaCard (buf : List ℕ) (tw W i : ℕ) : ℕ :=
  ((buf.drop (1 + i * bkNodeWords tw W + 1)).take (W + 1)).sum

lemma bufAlphaCard_encodeBKState {tw W : ℕ} (q : BKState tw W) {i : ℕ} (hi : i < q.1.1) :
    bufAlphaCard (encodeBKState tw W q) tw W i = (q.2.alpha ⟨i, hi⟩).card := by
  unfold bufAlphaCard
  rw [encodeBKState_slice_alpha tw W q hi]
  have h1 : ((List.finRange (W + 1)).map (fun k => if k ∈ q.2.alpha ⟨i, hi⟩ then 1 else 0)).sum =
      ∑ k : Fin (W + 1), if k ∈ q.2.alpha ⟨i, hi⟩ then 1 else 0 := by
    rw [← Fin.sum_univ_def]
  rw [h1, Finset.sum_boole]
  simp

/-- Buffer-level per-node same-trunk join check. -/
def BufJoinNode (bufY bufZ bufB : List ℕ) (tw W i : ℕ) : Prop :=
  let stride := bkNodeWords tw W
  let ac := bufAlphaCard bufB tw W i
  let lY := bufY.getD (1 + i * stride + W + 2) 0
  let lZ := bufZ.getD (1 + i * stride + W + 2) 0
  let lB := bufB.getD (1 + i * stride + W + 2) 0
  let sY := (bufY.drop (1 + i * stride + W + 3)).take lY
  let sZ := (bufZ.drop (1 + i * stride + W + 3)).take lZ
  let sB := (bufB.drop (1 + i * stride + W + 3)).take lB
  ac ≤ tw + 1 ∧ sB ∈ typicalSums sY sZ (tw + 1 - ac)

/-- Buffer-level full same-trunk join check. -/
def BufJoinSame (bufY bufZ bufB : List ℕ) (tw W : ℕ) : Prop :=
  BufSameTrunk bufY bufB tw W ∧ BufSameTrunk bufZ bufB tw W ∧
    ∀ i < bufB.getD 0 0, BufJoinNode bufY bufZ bufB tw W i

theorem bufJoinSame_encodeBKState_iff {tw W : ℕ} (qY qZ qB : BKState tw W)
    (hcard : ∀ i : Fin qB.1.1, (qB.2.alpha i).card ≤ tw + 1) :
    BufJoinSame (encodeBKState tw W qY) (encodeBKState tw W qZ) (encodeBKState tw W qB) tw W ↔
      ∃ (hY : qY.1 = qB.1) (hZ : qZ.1 = qB.1),
        (∀ i, (qY.2.parent i).map (Fin.cast (congrArg Fin.val hY)) = qB.2.parent (i.cast (congrArg Fin.val hY))) ∧
        (∀ i, qY.2.alpha i = qB.2.alpha (i.cast (congrArg Fin.val hY))) ∧
        (∀ i, (qZ.2.parent i).map (Fin.cast (congrArg Fin.val hZ)) = qB.2.parent (i.cast (congrArg Fin.val hZ))) ∧
        (∀ i, qZ.2.alpha i = qB.2.alpha (i.cast (congrArg Fin.val hZ))) ∧
        ∀ i : Fin qB.1.1,
          (qB.2.seq i).1 ∈ typicalSums
            (qY.2.seq (i.cast (congrArg Fin.val hY.symm))).1
            (qZ.2.seq (i.cast (congrArg Fin.val hZ.symm))).1
            (tw + 1 - (qB.2.alpha i).card) := by
  have hlenY := encodeBKState_length tw W qY
  have hlenZ := encodeBKState_length tw W qZ
  have hlenB := encodeBKState_length tw W qB
  have h0B : (encodeBKState tw W qB).getD 0 0 = qB.1.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlenB]; unfold bkStateWords; wr_omega)]
    exact encodeBKState_getElem_zero tw W qB
  unfold BufJoinSame BufJoinNode
  rw [bufSameTrunk_encodeBKState_iff, bufSameTrunk_encodeBKState_iff, h0B]
  constructor
  · rintro ⟨⟨hY, hpY, haY⟩, ⟨hZ, hpZ, haZ⟩, hnodes⟩
    refine ⟨hY, hZ, hpY, haY, hpZ, haZ, fun ⟨i, hi⟩ => ?_⟩
    have hn := hnodes i hi
    have hiY : i < qY.1.1 := congrArg Fin.val hY ▸ hi
    have hiZ : i < qZ.1.1 := congrArg Fin.val hZ ▸ hi
    rw [bufAlphaCard_encodeBKState qB hi] at hn
    have hlY : (encodeBKState tw W qY).getD (1 + i * bkNodeWords tw W + W + 2) 0 = (qY.2.seq ⟨i, hiY⟩).1.length := by
      rw [List.getD_eq_getElem _ _ (by rw [hlenY]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := qY.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_seqLen tw W qY hiY
    have hlZ : (encodeBKState tw W qZ).getD (1 + i * bkNodeWords tw W + W + 2) 0 = (qZ.2.seq ⟨i, hiZ⟩).1.length := by
      rw [List.getD_eq_getElem _ _ (by rw [hlenZ]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := qZ.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_seqLen tw W qZ hiZ
    have hlB : (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + W + 2) 0 = (qB.2.seq ⟨i, hi⟩).1.length := by
      rw [List.getD_eq_getElem _ _ (by rw [hlenB]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := qB.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_seqLen tw W qB hi
    dsimp only at hn
    rw [hlY, hlZ, hlB, encodeBKState_slice_seq tw W qY hiY, encodeBKState_slice_seq tw W qZ hiZ,
      encodeBKState_slice_seq tw W qB hi] at hn
    exact hn.2
  · rintro ⟨hY, hZ, hpY, haY, hpZ, haZ, hnodes⟩
    refine ⟨⟨hY, hpY, haY⟩, ⟨hZ, hpZ, haZ⟩, fun i hi => ?_⟩
    have hiY : i < qY.1.1 := congrArg Fin.val hY ▸ hi
    have hiZ : i < qZ.1.1 := congrArg Fin.val hZ ▸ hi
    dsimp only
    rw [bufAlphaCard_encodeBKState qB hi]
    have hlY : (encodeBKState tw W qY).getD (1 + i * bkNodeWords tw W + W + 2) 0 = (qY.2.seq ⟨i, hiY⟩).1.length := by
      rw [List.getD_eq_getElem _ _ (by rw [hlenY]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := qY.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_seqLen tw W qY hiY
    have hlZ : (encodeBKState tw W qZ).getD (1 + i * bkNodeWords tw W + W + 2) 0 = (qZ.2.seq ⟨i, hiZ⟩).1.length := by
      rw [List.getD_eq_getElem _ _ (by rw [hlenZ]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := qZ.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_seqLen tw W qZ hiZ
    have hlB : (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + W + 2) 0 = (qB.2.seq ⟨i, hi⟩).1.length := by
      rw [List.getD_eq_getElem _ _ (by rw [hlenB]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := qB.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_seqLen tw W qB hi
    rw [hlY, hlZ, hlB, encodeBKState_slice_seq tw W qY hiY, encodeBKState_slice_seq tw W qZ hiZ,
      encodeBKState_slice_seq tw W qB hi]
    exact ⟨hcard ⟨i, hi⟩, hnodes ⟨i, hi⟩⟩

/-- **Unique-top-node characterization:** in any rooted tree `(rootedTreeOfParent hm par hpar)`,
a predicate `P : Fin m → Prop` has a top node and is ancestor-path convex iff there exists a
unique node `t : Fin m` satisfying `P t ∧ ∀ p, par t = some p → ¬ P p`. -/
theorem unique_top_iff_top_and_convex {m : ℕ} (hm : 0 < m) (par : Fin m → Option (Fin m))
    (hpar : IsRootedParent hm par) (P : Fin m → Prop) :
    (∃! t : Fin m, P t ∧ ∀ p, par t = some p → ¬ P p) ↔
      ((∃ t : Fin m, P t ∧ ∀ u, P u → (rootedTreeOfParent hm par hpar).Ancestor t u) ∧
       (∀ a b c : Fin m, (rootedTreeOfParent hm par hpar).Ancestor a b →
         (rootedTreeOfParent hm par hpar).Ancestor b c → P a → P c → P b)) := by
  let T := rootedTreeOfParent hm par hpar
  constructor
  · rintro ⟨t, ⟨htP, htPar⟩, huniq⟩
    -- Helper: every `u` with `P u` climbs along `par` staying in `P` until reaching `t`.
    have hanc : ∀ u, P u → T.Ancestor t u := by
      intro u hu
      suffices h : ∀ d : ℕ, ∀ x : Fin m, T.depth x = d → P x → T.Ancestor t x from
        h (T.depth u) u rfl hu
      intro d
      induction d with
      | zero =>
        intro x hdx hxP
        have hxr : x = ⟨0, hm⟩ := (T.depth_eq_zero_iff).mp hdx
        have hxPar : ∀ p, par x = some p → ¬ P p := by
          intro p hp; rw [hxr, hpar.1] at hp; cases hp
        have hxt : x = t := huniq x ⟨hxP, hxPar⟩
        rw [hxt]; exact T.ancestor_refl t
      | succ d ih =>
        intro x hdx hxP
        cases hp : par x with
        | none =>
          have hxr : x = T.root := hpar.eq_zero_of_parent_none x hp
          rw [hxr, T.depth_root] at hdx; wr_omega
        | some p =>
          by_cases hpP : P p
          · have hdp : T.depth p = d := by have := T.depth_eq_succ_of_parent hp; wr_omega
            exact T.ancestor_trans (ih p hdp hpP) (T.ancestor_of_parent hp)
          · have hxPar : ∀ p', par x = some p' → ¬ P p' := by
              intro p' hp'; rw [hp, Option.some.injEq] at hp'; exact hp' ▸ hpP
            have hxt : x = t := huniq x ⟨hxP, hxPar⟩
            rw [hxt]; exact T.ancestor_refl t
    refine ⟨⟨t, htP, hanc⟩, (parent_convex_iff hm par hpar P t htP hanc).mpr fun u p hne hp hu => ?_⟩
    by_contra hpP
    have huPar : ∀ p', par u = some p' → ¬ P p' := by
      intro p' hp'; rw [hp, Option.some.injEq] at hp'; exact hp' ▸ hpP
    exact hne (huniq u ⟨hu, huPar⟩)
  · rintro ⟨⟨t, htP, htop⟩, hconv⟩
    have htPar : ∀ p, par t = some p → ¬ P p := by
      intro p hp hpP
      have htp := htop p hpP
      have hd1 := T.depth_le_of_ancestor htp
      have hd2 := T.depth_eq_succ_of_parent hp
      wr_omega
    refine ⟨t, ⟨htP, htPar⟩, fun u ⟨huP, huPar⟩ => ?_⟩
    by_contra hne
    cases hp : par u with
    | none =>
      have hur : u = T.root := hpar.eq_zero_of_parent_none u hp
      have htu := htop u huP
      have hd := T.depth_le_of_ancestor htu
      rw [hur, T.depth_root] at hd
      have hdeq : T.depth t = T.depth u := by rw [hur, T.depth_root]; wr_omega
      exact hne (T.eq_of_ancestor_of_depth_eq htu hdeq).symm
    | some p =>
      have hup := ((parent_convex_iff hm par hpar P t htP htop).mp hconv) u p hne hp huP
      exact huPar p hp hup

/-- Buffer-level per-node validity predicate (canonical typical sequence + alpha bounds + zero padding). -/
def BufValidNode (buf : List ℕ) (tw W b i : ℕ) : Prop :=
  let stride := bkNodeWords tw W
  let ac := bufAlphaCard buf tw W i
  let slen := buf.getD (1 + i * stride + W + 2) 0
  let s := (buf.drop (1 + i * stride + W + 3)).take slen
  (∀ k < W + 1, buf.getD (1 + i * stride + 1 + k) 0 ≤ 1) ∧
  (∀ k < W + 1, b ≤ k → buf.getD (1 + i * stride + 1 + k) 0 = 0) ∧
  1 ≤ slen ∧ slen ≤ 2 * tw + 3 ∧
  (∀ j < 2 * tw + 3, slen ≤ j → buf.getD (1 + i * stride + W + 3 + j) 0 = 0) ∧
  (∀ j < slen, ac + buf.getD (1 + i * stride + W + 3 + j) 0 ≤ tw + 1) ∧
  typicalSeq s = s

/-- Buffer-level per-boundary-vertex unique-top predicate. -/
def BufIsTop (buf : List ℕ) (tw W k u : ℕ) : Prop :=
  let stride := bkNodeWords tw W
  let p := buf.getD (1 + u * stride) 0
  buf.getD (1 + u * stride + 1 + k) 0 = 1 ∧
    (p = 0 ∨ buf.getD (1 + (p - 1) * stride + 1 + k) 0 = 0)

def BufValidBnd (buf : List ℕ) (tw W k : ℕ) : Prop :=
  ∃! u : Fin (buf.getD 0 0), BufIsTop buf tw W k u.1

/-- Buffer-level zero tail for unused nodes `i ≥ m`. -/
def BufZeroTail (buf : List ℕ) (tw W : ℕ) : Prop :=
  buf.length = bkStateWords tw W ∧
  ∀ i < bkMaxNodes W, buf.getD 0 0 ≤ i →
    ∀ r < bkNodeWords tw W, buf.getD (1 + i * bkNodeWords tw W + r) 0 = 0

/-- Full buffer-level validity predicate for boundary size `b`. -/
def BufValid (buf : List ℕ) (tw W b : ℕ) : Prop :=
  b ≤ W + 1 ∧
  if b = 0 then buf.getD 0 0 = 0
  else BufIsRooted buf tw W ∧
    (∀ i < buf.getD 0 0, BufValidNode buf tw W b i) ∧
    (∀ k < b, BufValidBnd buf tw W k)

private lemma flatMap_range_getElem_local {k : ℕ} (f : ℕ → List ℕ) (hf : ∀ i, (f i).length = k) :
    ∀ (n i r : ℕ) (hi : i < n) (hr : r < k),
      ((List.range n).flatMap f)[i * k + r]'(by
        have hlen : ((List.range n).flatMap f).length = n * k := by
          clear hi hr
          induction n with
          | zero => simp
          | succ n' ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.length_append, ih, hf n']
            ring
        rw [hlen]
        have : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) = (f i)[r]'(by rw [hf]; exact hr) := by
  intro n
  induction n with
  | zero => intro _ _ hi; wr_omega
  | succ n' ih =>
    intro i r hi hr
    have hlen_prev : ((List.range n').flatMap f).length = n' * k := by
      clear ih hi hr
      induction n' with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, ihm, hf m]
        ring
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hlt : i < n'
    · have hidx : i * k + r < ((List.range n').flatMap f).length := by
        rw [hlen_prev]
        have : (i + 1) * k ≤ n' * k := Nat.mul_le_mul_right k (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      rw [List.getElem_append_left hidx]
      exact ih i r hlt hr
    · have heq : i = n' := by wr_omega
      subst heq
      have hge : ((List.range i).flatMap f).length ≤ i * k + r := by rw [hlen_prev]; wr_omega
      rw [List.getElem_append_right hge]
      have hsub : i * k + r - ((List.range i).flatMap f).length = r := by rw [hlen_prev]; wr_omega
      simp only [hsub]

private lemma encodeBKState_getElem_tail (tw W : ℕ) (q : BKState tw W) {i r : ℕ}
    (hiM : i < bkMaxNodes W) (him : ¬ i < q.1.1) (hr : r < bkNodeWords tw W) :
    (encodeBKState tw W q)[1 + i * bkNodeWords tw W + r]'(by
      rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; wr_omega) = 0 := by
  simp only [encodeBKState]
  rw [List.getElem_append_right (by simp; wr_omega)]
  have hsub : 1 + i * bkNodeWords tw W + r - [q.1.1].length = i * bkNodeWords tw W + r := by simp; wr_omega
  simp only [hsub]
  have hf : ∀ j : ℕ, (if hj : j < q.1.1 then
      encodeBKNode tw W ((q.2.parent ⟨j, hj⟩).map Fin.val) (q.2.alpha ⟨j, hj⟩) (q.2.seq ⟨j, hj⟩).1
    else zeroBKNode tw W).length = bkNodeWords tw W := fun j => by
    split_ifs
    · exact encodeBKNode_length _ _ _ _ _
    · simp [zeroBKNode]
  have hfm := flatMap_range_getElem_local _ hf (bkMaxNodes W) i r hiM hr
  simp only [him, ↓reduceDIte, zeroBKNode, List.getElem_replicate] at hfm
  exact hfm

/-- **Exact bridge for `BufValid`:** a zero-tailed buffer satisfies `BufValid buf tw W b` iff it
is `encodeBKState tw W q` for a valid `q : BKState tw W` (`q.IsValid b`). -/
theorem bufValid_iff_exists_encodeBKState {buf : List ℕ} {tw W b : ℕ}
    (htail : BufZeroTail buf tw W) :
    BufValid buf tw W b ↔ ∃ q : BKState tw W, buf = encodeBKState tw W q ∧ q.IsValid b := by
  constructor
  · rintro ⟨hb_le, hbody⟩
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte] at hbody
      refine ⟨emptyBKState tw W, ?_, hb_le, by simp [hb0, emptyBKState]⟩
      apply List.ext_getElem (by rw [htail.1, encodeBKState_length])
      intro idx h1 h2
      by_cases hidx0 : idx = 0
      · subst hidx0
        rw [encodeBKState_getElem_zero, ← List.getD_eq_getElem _ _ h1, hbody]; rfl
      · have hstride_pos : 0 < bkNodeWords tw W := by unfold bkNodeWords; wr_omega
        let i := (idx - 1) / bkNodeWords tw W
        let r := (idx - 1) % bkNodeWords tw W
        have hidx_eq : idx = 1 + i * bkNodeWords tw W + r := by
          have := Nat.div_add_mod (idx - 1) (bkNodeWords tw W)
          dsimp only [i, r]; rw [Nat.mul_comm]; wr_omega
        have hiM : i < bkMaxNodes W := by
          rw [htail.1] at h1; unfold bkStateWords at h1
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; wr_omega)
        have hr : r < bkNodeWords tw W := Nat.mod_lt _ hstride_pos
        have hlhs : buf[idx]'h1 = 0 := by
          rw [← List.getD_eq_getElem _ _ h1, hidx_eq]
          exact htail.2 i hiM (by rw [hbody]; exact Nat.zero_le _) r hr
        have hrhs : (encodeBKState tw W (emptyBKState tw W))[idx]'h2 = 0 := by
          have h := encodeBKState_getElem_tail tw W (emptyBKState tw W) hiM (by simp [emptyBKState]) hr
          simpa [hidx_eq] using h
        rw [hlhs, hrhs]
    · simp only [hb0, ↓reduceIte] at hbody
      obtain ⟨⟨hm_pos, hmM, hpb, hroot⟩, hnodes, hbnds⟩ := hbody
      wr_set m := buf.getD 0 0 with hm_def
      let par : Fin m → Option (Fin m) := bufParFn buf (bkNodeWords tw W) m hpb
      let alpha : Fin m → Finset (Fin (W + 1)) := fun i =>
        Finset.univ.filter fun k => buf.getD (1 + i.1 * bkNodeWords tw W + 1 + k.1) 0 = 1
      have hcard_alpha : ∀ i : Fin m, (alpha i).card = bufAlphaCard buf tw W i.1 := by
        intro ⟨i, hi⟩
        obtain ⟨h01, _, _, _, _, _, _⟩ := hnodes i hi
        unfold bufAlphaCard
        have hlen_sl : ((buf.drop (1 + i * bkNodeWords tw W + 1)).take (W + 1)).length = W + 1 := by
          rw [List.length_take, List.length_drop, htail.1]
          have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by wr_omega)
          unfold bkNodeWords at this ⊢; exact Nat.min_eq_left (by wr_omega)
        have hsum_eq : ((buf.drop (1 + i * bkNodeWords tw W + 1)).take (W + 1)).sum =
            ∑ k : Fin (W + 1), if buf.getD (1 + i * bkNodeWords tw W + 1 + k.1) 0 = 1 then 1 else 0 := by
          rw [Fin.sum_univ_def]
          congr 1
          apply List.ext_getElem (by simp [hlen_sl])
          intro k hk1 hk2
          have hkW : k < W + 1 := by simp at hk2; wr_omega
          rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_finRange]
          have hget : buf[1 + i * bkNodeWords tw W + 1 + k]'(by
              rw [htail.1]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by wr_omega)
              unfold bkNodeWords at this ⊢; wr_omega) = buf.getD (1 + i * bkNodeWords tw W + 1 + k) 0 :=
            (List.getD_eq_getElem _ _ _).symm
          rw [hget]
          have hle1 := h01 k hkW
          change buf.getD (1 + i * bkNodeWords tw W + 1 + k) 0 =
            if buf.getD (1 + i * bkNodeWords tw W + 1 + k) 0 = 1 then 1 else 0
          split_ifs <;> wr_omega
        rw [hsum_eq, Finset.sum_boole]
        simp [alpha]
      let seqFn : Fin m → BKTypicalSeq tw := fun ⟨i, hi⟩ =>
        let slen := buf.getD (1 + i * bkNodeWords tw W + W + 2) 0
        let s := (buf.drop (1 + i * bkNodeWords tw W + W + 3)).take slen
        ⟨s, mem_bkTypicalSeq_iff.mpr (by
          obtain ⟨_, _, hsl1, hsl2, _, hbd, hfix⟩ := hnodes i hi
          have hslen_eq : s.length = slen := by
            rw [List.length_take, List.length_drop, htail.1]
            have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by wr_omega)
            unfold bkNodeWords at this ⊢; exact Nat.min_eq_left (by wr_omega)
          refine ⟨hslen_eq ▸ hsl1, hslen_eq ▸ hsl2, ?_, hfix⟩
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          rw [List.getElem_take, List.getElem_drop]
          have hj' : j < slen := by wr_omega
          have hget : buf[1 + i * bkNodeWords tw W + W + 3 + j]'(by
              rw [htail.1]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by wr_omega)
              unfold bkNodeWords at this ⊢; wr_omega) = buf.getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 :=
            (List.getD_eq_getElem _ _ _).symm
          rw [hget]
          have := hbd j hj'; wr_omega)⟩
      let q : BKState tw W := ⟨⟨m, Nat.lt_succ_of_le hmM⟩, ⟨par, alpha, seqFn⟩⟩
      refine ⟨q, ?_, hb_le, ?_⟩
      · -- Show `buf = encodeBKState tw W q`
        apply List.ext_getElem (by rw [htail.1, encodeBKState_length])
        intro idx h1 h2
        by_cases hidx0 : idx = 0
        · subst hidx0
          rw [encodeBKState_getElem_zero, ← List.getD_eq_getElem _ _ h1]
        · have hstride_pos : 0 < bkNodeWords tw W := by unfold bkNodeWords; wr_omega
          wr_set i := (idx - 1) / bkNodeWords tw W
          wr_set r := (idx - 1) % bkNodeWords tw W
          have hidx_eq : idx = 1 + i * bkNodeWords tw W + r := by
            have hdm := Nat.div_add_mod (idx - 1) (bkNodeWords tw W)
            have hmul : bkNodeWords tw W * i = i * bkNodeWords tw W := Nat.mul_comm _ _
            change bkNodeWords tw W * i + r = idx - 1 at hdm
            wr_omega
          have hiM : i < bkMaxNodes W := by
            rw [htail.1] at h1; unfold bkStateWords at h1
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; wr_omega)
          have hr : r < bkNodeWords tw W := Nat.mod_lt _ hstride_pos
          by_cases him : i < m
          · have hqget := encodeBKState_getElem_node tw W q him hr
            have hlhs : buf[idx]'h1 = buf.getD (1 + i * bkNodeWords tw W + r) 0 := by
              rw [← List.getD_eq_getElem _ _ h1, hidx_eq]
            rw [hlhs]
            have hrhs : (encodeBKState tw W q)[idx]'h2 =
                (encodeBKNode tw W ((q.2.parent ⟨i, him⟩).map Fin.val) (q.2.alpha ⟨i, him⟩) (q.2.seq ⟨i, him⟩).1)[r]'(by
                  rw [encodeBKNode_length]; exact hr) := by
              simpa [hidx_eq] using hqget
            rw [hrhs]
            obtain ⟨h01, _, hsl1, hsl2, hpad, _, _⟩ := hnodes i him
            by_cases hr0 : r = 0
            · have hget0 : (encodeBKNode tw W ((q.2.parent ⟨i, him⟩).map Fin.val) (q.2.alpha ⟨i, him⟩)
                  (q.2.seq ⟨i, him⟩).1)[r]'(by rw [encodeBKNode_length]; exact hr) =
                  match q.2.parent ⟨i, him⟩ with | none => 0 | some p => p.1 + 1 := by
                have h := encodeBKState_getElem_par tw W q him
                have hidx0 : (encodeBKState tw W q)[1 + i * bkNodeWords tw W + r]'(by
                    rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; wr_omega) =
                    (encodeBKState tw W q)[1 + i * bkNodeWords tw W]'(by
                    rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; unfold bkNodeWords at this ⊢; wr_omega) := by
                  congr 1; wr_omega
                rw [← hqget, hidx0]; exact h
              rw [hget0, hr0, Nat.add_zero]
              dsimp only [q, par, bufParFn]
              split_ifs with hp0
              · exact hp0
              · simp only; rcases Nat.eq_zero_or_pos i with hi0 | hi1
                · exfalso; rw [hi0, Nat.zero_mul, Nat.add_zero] at hp0; exact hp0 hpb.2.1
                · exact (Nat.sub_add_cancel (hpb.2.2 i hi1 him).1).symm
            · by_cases hr1 : r < W + 2
              · let k := r - 1
                have hk : k < W + 1 := by wr_omega
                have hget_a : (encodeBKNode tw W ((q.2.parent ⟨i, him⟩).map Fin.val) (q.2.alpha ⟨i, him⟩)
                    (q.2.seq ⟨i, him⟩).1)[r]'(by rw [encodeBKNode_length]; exact hr) =
                    if ⟨k, hk⟩ ∈ alpha ⟨i, him⟩ then 1 else 0 := by
                  have h := encodeBKState_getElem_alpha tw W q him hk
                  have hidxa : (encodeBKState tw W q)[1 + i * bkNodeWords tw W + r]'(by
                      rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; wr_omega) =
                      (encodeBKState tw W q)[1 + i * bkNodeWords tw W + 1 + k]'(by
                      rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; unfold bkNodeWords at this ⊢; wr_omega) := by
                    congr 1; wr_omega
                  rw [← hqget, hidxa]; exact h
                rw [hget_a]
                have hle1 := h01 k hk
                have hadd : 1 + i * bkNodeWords tw W + r = 1 + i * bkNodeWords tw W + 1 + k := by wr_omega
                rw [hadd]
                simp only [alpha, Finset.mem_filter, Finset.mem_univ, true_and]
                split_ifs <;> wr_omega
              · by_cases hr2 : r = W + 2
                · have hget_l : (encodeBKNode tw W ((q.2.parent ⟨i, him⟩).map Fin.val) (q.2.alpha ⟨i, him⟩)
                      (q.2.seq ⟨i, him⟩).1)[r]'(by rw [encodeBKNode_length]; exact hr) =
                      (seqFn ⟨i, him⟩).1.length := by
                    have h := encodeBKState_getElem_seqLen tw W q him
                    have hidxl : (encodeBKState tw W q)[1 + i * bkNodeWords tw W + r]'(by
                        rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; wr_omega) =
                        (encodeBKState tw W q)[1 + i * bkNodeWords tw W + W + 2]'(by
                        rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; unfold bkNodeWords at this ⊢; wr_omega) := by
                      congr 1; wr_omega
                    rw [← hqget, hidxl]; exact h
                  rw [hget_l]
                  dsimp only [seqFn]
                  rw [List.length_take, List.length_drop, htail.1]
                  have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) hiM
                  unfold bkNodeWords at this hsl2 ⊢
                  have hmin := Nat.min_eq_left (show buf.getD (1 + i * (W + 2 * tw + 6) + W + 2) 0 ≤
                    bkStateWords tw W - (1 + i * (W + 2 * tw + 6) + W + 3) by wr_omega)
                  have hadd : 1 + i * (W + 2 * tw + 6) + r = 1 + i * (W + 2 * tw + 6) + W + 2 := by wr_omega
                  rw [hadd, hmin]
                · let j := r - (W + 3)
                  have hj : j < 2 * tw + 3 := by unfold bkNodeWords at hr; wr_omega
                  have hget_s : (encodeBKNode tw W ((q.2.parent ⟨i, him⟩).map Fin.val) (q.2.alpha ⟨i, him⟩)
                      (q.2.seq ⟨i, him⟩).1)[r]'(by rw [encodeBKNode_length]; exact hr) =
                      (seqFn ⟨i, him⟩).1.getD j 0 := by
                    have h := encodeBKState_getElem_seq tw W q him hj
                    have hidxs : (encodeBKState tw W q)[1 + i * bkNodeWords tw W + r]'(by
                        rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; wr_omega) =
                        (encodeBKState tw W q)[1 + i * bkNodeWords tw W + W + 3 + j]'(by
                        rw [encodeBKState_length]; have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; unfold bkNodeWords at this ⊢; wr_omega) := by
                      congr 1; wr_omega
                    rw [← hqget, hidxs]; exact h
                  rw [hget_s]
                  have hadd : 1 + i * bkNodeWords tw W + r = 1 + i * bkNodeWords tw W + W + 3 + j := by wr_omega
                  rw [hadd]
                  dsimp only [seqFn]
                  by_cases hjl : j < buf.getD (1 + i * bkNodeWords tw W + W + 2) 0
                  · have hjlen : j < ((buf.drop (1 + i * bkNodeWords tw W + W + 3)).take
                        (buf.getD (1 + i * bkNodeWords tw W + W + 2) 0)).length := by
                      rw [List.length_take, List.length_drop, htail.1]
                      have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) hiM
                      unfold bkNodeWords at this hsl2 ⊢
                      have hmin := Nat.min_eq_left (show buf.getD (1 + i * (W + 2 * tw + 6) + W + 2) 0 ≤
                        bkStateWords tw W - (1 + i * (W + 2 * tw + 6) + W + 3) by wr_omega)
                      rw [hmin]; exact hjl
                    rw [List.getD_eq_getElem _ _ hjlen, List.getElem_take, List.getElem_drop,
                      ← List.getD_eq_getElem]
                  · have hjlen : ((buf.drop (1 + i * bkNodeWords tw W + W + 3)).take
                        (buf.getD (1 + i * bkNodeWords tw W + W + 2) 0)).length ≤ j := by
                      rw [List.length_take]; wr_omega
                    rw [List.getD_eq_default _ _ hjlen]
                    exact hpad j hj (by wr_omega)
          · have hlhs : buf[idx]'h1 = 0 := by
              rw [← List.getD_eq_getElem _ _ h1, hidx_eq]
              exact htail.2 i hiM (by wr_omega) r hr
            have hrhs : (encodeBKState tw W q)[idx]'h2 = 0 := by
              have h := encodeBKState_getElem_tail tw W q hiM him hr
              simpa [hidx_eq] using h
            rw [hlhs, hrhs]
      · -- Show `q.IsValid b`
        simp only [hb0, ↓reduceDIte]
        have htop_iff : ∀ k (hk : k < b), ∀ u : Fin m, BufIsTop buf tw W k u.1 ↔
            (⟨k, by wr_omega⟩ ∈ alpha u ∧ ∀ p, par u = some p → ⟨k, by wr_omega⟩ ∉ alpha p) := by
          intro k hk ⟨u, hu⟩
          simp only [BufIsTop, alpha, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hu1, hp0 | hp1⟩
            · refine ⟨hu1, fun p hp => ?_⟩
              dsimp only [par, bufParFn] at hp
              rw [dite_eq_left hp0] at hp; cases hp
            · refine ⟨hu1, fun p hp hpm => ?_⟩
              dsimp only [par, bufParFn] at hp
              by_cases hz : buf.getD (1 + u * bkNodeWords tw W) 0 = 0
              · rw [dite_eq_left hz] at hp; cases hp
              · rw [dite_eq_right hz, Option.some.injEq] at hp
                have hval : p.1 = buf.getD (1 + u * bkNodeWords tw W) 0 - 1 := by rw [← hp]
                rw [hval] at hpm; wr_omega
          · rintro ⟨hu1, hnp⟩
            refine ⟨hu1, ?_⟩
            by_cases hp0 : buf.getD (1 + u * bkNodeWords tw W) 0 = 0
            · exact Or.inl hp0
            · right
              have hp_lt : buf.getD (1 + u * bkNodeWords tw W) 0 - 1 < m := by
                by_cases hu0 : u = 0
                · exfalso; rw [hu0, Nat.zero_mul, Nat.add_zero] at hp0; exact hp0 hpb.2.1
                · have := hpb.2.2 u (by wr_omega) hu; wr_omega
              have hpar_eq : par ⟨u, hu⟩ = some ⟨buf.getD (1 + u * bkNodeWords tw W) 0 - 1, hp_lt⟩ := by
                dsimp only [par, bufParFn]; rw [dite_eq_right hp0]
              have hnot1 := hnp _ hpar_eq
              simp only [alpha, Finset.mem_filter, Finset.mem_univ, true_and] at hnot1
              have hle1 := (hnodes _ hp_lt).1 k (by wr_omega)
              wr_omega
        refine ⟨hm_pos, hroot, ?_, ?_, ?_⟩
        · intro ⟨i, hi⟩
          obtain ⟨h01, hhi0, hsl1, hsl2, _, hbd, _⟩ := hnodes i hi
          refine ⟨fun ⟨k, hk⟩ hmem => ?_, ?_, ?_⟩
          · simp only [q, alpha, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            by_contra hge
            dsimp only at hge
            have := hhi0 k hk (by wr_omega); wr_omega
          · intro hnil
            have hlen := congrArg List.length hnil
            dsimp only [q, seqFn] at hlen
            rw [List.length_take, List.length_drop, htail.1] at hlen
            have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by wr_omega)
            unfold bkNodeWords at this hlen hsl1 hsl2; simp only [List.length_nil] at hlen; wr_omega
          · intro c hc
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
            dsimp only [q, seqFn] at hj ⊢
            rw [List.getElem_take, List.getElem_drop]
            have hj' : j < buf.getD (1 + i * bkNodeWords tw W + W + 2) 0 := by
              rw [List.length_take] at hj; wr_omega
            rw [hcard_alpha ⟨i, hi⟩, ← List.getD_eq_getElem]
            exact hbd j hj'
        · intro ⟨k, hk⟩
          obtain ⟨t, ht, hu⟩ := hbnds k hk
          have huniq : ∃! t : Fin m, (⟨k, by wr_omega⟩ ∈ alpha t ∧ ∀ p, par t = some p → ⟨k, by wr_omega⟩ ∉ alpha p) :=
            ⟨t, (htop_iff k hk t).mp ht, fun u hu' => hu u ((htop_iff k hk u).mpr hu')⟩
          exact ((unique_top_iff_top_and_convex hm_pos par hroot _).mp huniq).1
        · intro ⟨k, hk⟩
          obtain ⟨t, ht, hu⟩ := hbnds k hk
          have huniq : ∃! t : Fin m, (⟨k, by wr_omega⟩ ∈ alpha t ∧ ∀ p, par t = some p → ⟨k, by wr_omega⟩ ∉ alpha p) :=
            ⟨t, (htop_iff k hk t).mp ht, fun u hu' => hu u ((htop_iff k hk u).mpr hu')⟩
          exact ((unique_top_iff_top_and_convex hm_pos par hroot _).mp huniq).2
  · -- Reverse direction: `buf = encodeBKState tw W q` with `q.IsValid b` implies `BufValid`.
    rintro ⟨q, rfl, hb_le, hq2⟩
    have hlen := encodeBKState_length tw W q
    have h0 : (encodeBKState tw W q).getD 0 0 = q.1.1 := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; unfold bkStateWords; wr_omega)]
      exact encodeBKState_getElem_zero tw W q
    refine ⟨hb_le, ?_⟩
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceDIte] at hq2
      simp only [hb0, ↓reduceIte, h0]; exact hq2
    · simp only [hb0, ↓reduceDIte] at hq2
      simp only [hb0, ↓reduceIte]
      obtain ⟨hm_pos, hroot, hnd, htop, hconv⟩ := hq2
      have hpb : BufParBounds (encodeBKState tw W q) (bkNodeWords tw W) q.1.1 := by
        refine ⟨hm_pos, ?_, fun i hi1 him => ?_⟩
        · have h00 := encodeBKState_getElem_par tw W q hm_pos
          simp only [Nat.zero_mul, Nat.add_zero] at h00
          rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := 0) (by have := q.1.2; wr_omega); unfold bkNodeWords at this; wr_omega),
            h00, hroot.1]
        · rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega),
            encodeBKState_getElem_par tw W q him]
          cases hp : q.2.parent ⟨i, him⟩ with
          | none =>
            exfalso
            have := hroot.eq_zero_of_parent_none ⟨i, him⟩ hp
            have h0i : i = 0 := congrArg Fin.val this
            wr_omega
          | some p => simp only; have := p.2; wr_omega
      have hpar_eq : bufParFn (encodeBKState tw W q) (bkNodeWords tw W) q.1.1 hpb = q.2.parent := by
        funext ⟨i, hi⟩
        dsimp only [bufParFn]
        have hg : (encodeBKState tw W q).getD (1 + i * bkNodeWords tw W) 0 =
            match q.2.parent ⟨i, hi⟩ with | none => 0 | some p => p.1 + 1 := by
          rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
          exact encodeBKState_getElem_par tw W q hi
        cases hp : q.2.parent ⟨i, hi⟩ with
        | none =>
          rw [hp] at hg; change (encodeBKState tw W q).getD (1 + i * bkNodeWords tw W) 0 = 0 at hg
          rw [dite_eq_left hg]
        | some p =>
          rw [hp] at hg; change (encodeBKState tw W q).getD (1 + i * bkNodeWords tw W) 0 = p.1 + 1 at hg
          rw [dite_eq_right (by rw [hg]; wr_omega)]
          congr 1; apply Fin.ext; dsimp only; rw [hg]; wr_omega
      have hrooted : BufIsRooted (encodeBKState tw W q) tw W := by
        unfold BufIsRooted
        have hmM : q.1.1 ≤ bkMaxNodes W := by have := q.1.2; wr_omega
        generalize h0g : (encodeBKState tw W q).getD 0 0 = m'
        have hm' : m' = q.1.1 := h0g ▸ h0
        subst hm'
        exact ⟨hm_pos, hmM, hpb, hpar_eq.symm ▸ hroot⟩
      refine ⟨hrooted, ?_, ?_⟩
      · intro i hi
        rw [h0] at hi
        obtain ⟨ha_lt, hne, hbd⟩ := hnd ⟨i, hi⟩
        have hcan := mem_bkTypicalSeq_iff.mp (q.2.seq ⟨i, hi⟩).2
        have hslen : (encodeBKState tw W q).getD (1 + i * bkNodeWords tw W + W + 2) 0 = (q.2.seq ⟨i, hi⟩).1.length := by
          rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
          exact encodeBKState_getElem_seqLen tw W q hi
        refine ⟨fun k hk => ?_, fun k hk hkb => ?_, hslen ▸ hcan.1, hslen ▸ hcan.2.1, fun j hj hjl => ?_, fun j hj => ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
          rw [encodeBKState_getElem_alpha tw W q hi hk]; split_ifs <;> wr_omega
        · rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
          rw [encodeBKState_getElem_alpha tw W q hi hk]
          rw [ite_eq_right (fun hm => by have := ha_lt ⟨k, hk⟩ hm; dsimp only at this; wr_omega)]
        · rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
          rw [encodeBKState_getElem_seq tw W q hi hj, List.getD_eq_default _ _ (by wr_omega)]
        · rw [hslen] at hj
          rw [bufAlphaCard_encodeBKState q hi,
            List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; have := hcan.2.1; wr_omega),
            encodeBKState_getElem_seq tw W q hi (by have := hcan.2.1; wr_omega),
            List.getD_eq_getElem _ _ hj]
          exact hbd _ (List.getElem_mem _)
        · rw [hslen, encodeBKState_slice_seq tw W q hi]; exact hcan.2.2.2
      · intro k hk
        have huniq := (unique_top_iff_top_and_convex hm_pos q.2.parent hroot
          (fun u => ⟨k, by wr_omega⟩ ∈ q.2.alpha u)).mpr ⟨htop ⟨k, hk⟩, hconv ⟨k, hk⟩⟩
        have hiff : ∀ u : Fin q.1.1, BufIsTop (encodeBKState tw W q) tw W k u.1 ↔
            (⟨k, by wr_omega⟩ ∈ q.2.alpha u ∧ ∀ p, q.2.parent u = some p → ⟨k, by wr_omega⟩ ∉ q.2.alpha p) := by
          intro ⟨u, hu⟩
          unfold BufIsTop
          dsimp only
          have hga : (encodeBKState tw W q).getD (1 + u * bkNodeWords tw W + 1 + k) 0 =
              if ⟨k, by wr_omega⟩ ∈ q.2.alpha ⟨u, hu⟩ then 1 else 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := u) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
            exact encodeBKState_getElem_alpha tw W q hu (by wr_omega)
          have hgp : (encodeBKState tw W q).getD (1 + u * bkNodeWords tw W) 0 =
              match q.2.parent ⟨u, hu⟩ with | none => 0 | some p => p.1 + 1 := by
            rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := u) (by have := q.1.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
            exact encodeBKState_getElem_par tw W q hu
          rw [hga, hgp]
          cases hp : q.2.parent ⟨u, hu⟩ with
          | none =>
            by_cases hm : (⟨k, by wr_omega⟩ : Fin (W + 1)) ∈ q.2.alpha ⟨u, hu⟩ <;> simp [hm]
          | some p =>
            have hgpa : (encodeBKState tw W q).getD (1 + p.1 * bkNodeWords tw W + 1 + k) 0 =
                if ⟨k, by wr_omega⟩ ∈ q.2.alpha p then 1 else 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [hlen]; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := p.1) (by have := q.1.2; have := p.2; wr_omega); unfold bkNodeWords at this ⊢; wr_omega)]
              exact encodeBKState_getElem_alpha tw W q p.2 (by wr_omega)
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.add_sub_cancel, hgpa]
            by_cases hm : (⟨k, by wr_omega⟩ : Fin (W + 1)) ∈ q.2.alpha ⟨u, hu⟩ <;>
              by_cases hmp : (⟨k, by wr_omega⟩ : Fin (W + 1)) ∈ q.2.alpha p <;> simp [hm, hmp]
        unfold BufValidBnd
        obtain ⟨t, ht, hu⟩ := huniq
        refine ⟨⟨t.1, by rw [h0]; exact t.2⟩, (hiff t).mpr ht, fun v hv => ?_⟩
        apply Fin.ext
        exact congrArg Fin.val (hu ⟨v.1, by rw [← h0]; exact v.2⟩ ((hiff ⟨v.1, by rw [← h0]; exact v.2⟩).mp hv))

end BKChecksMath

/-! ## Section 2: Permutation Checks, `bkCharIso`, and `bkCharLe` -/

section WramBKPerm

/-- Checks whether `perm[0..m-1]` is a bijection on `{0, …, m-1}` using scratch `seen[0..m-1]`. -/
wram_def bkCheckBij (fillP : ℕ) (pperm, m, pseen) {
  _r := fillP(pseen, m, 0)
  for i in 0 .. m {
    v := mem[pperm + i]
    if m < v + 1 {
      return 0
    }
    if mem[pseen + v] == 1 {
      return 0
    }
    mem[pseen + v] := 1
  }
  return 1
}

def bkCheckBijSpec (ws : ℕ) : Spec (List ℕ) where
  pre := fun perm args =>
    ⨆ (pperm : ℕ) (pseen : ℕ),
      ⌜args = [pperm, perm.length, pseen] ∧ perm.length + 4 < 2 ^ ws ∧
        (∀ x ∈ perm, x + 1 < 2 ^ ws)⌝ *
        Assn.list pperm perm * Assn.block pseen perm.length
  post := fun perm args r =>
    ⨆ (pperm : ℕ) (pseen : ℕ),
      ⌜args = [pperm, perm.length, pseen] ∧
        r = if IsPermList perm perm.length then 1 else 0⌝ *
        Assn.list pperm perm * Assn.block pseen perm.length

private def seenArr (perm : List ℕ) (i : ℕ) : List ℕ :=
  (List.range perm.length).map fun x =>
    if ∃ j < i, perm.getD j 0 = x then 1 else 0

private lemma seenArr_length (perm : List ℕ) (i : ℕ) : (seenArr perm i).length = perm.length := by
  simp [seenArr]

private lemma seenArr_zero (perm : List ℕ) : seenArr perm 0 = List.replicate perm.length 0 := by
  apply List.ext_getElem (by simp [seenArr])
  intro x hx1 hx2
  simp [seenArr]

private lemma seenArr_getElem (perm : List ℕ) (i x : ℕ) (hx : x < perm.length) :
    (seenArr perm i)[x]'(by rw [seenArr_length]; exact hx) =
      if ∃ j < i, perm.getD j 0 = x then 1 else 0 := by
  simp [seenArr]

private lemma seenArr_set_succ (perm : List ℕ) {i : ℕ} (hi : i < perm.length)
    (hlt : perm[i]'hi < perm.length) :
    (seenArr perm i).set (perm[i]'hi) 1 = seenArr perm (i + 1) := by
  apply List.ext_getElem (by simp [seenArr_length])
  intro x hx1 hx2
  rw [seenArr_length] at hx2
  by_cases hxv : x = perm[i]'hi
  · subst hxv
    rw [List.getElem_set_self, seenArr_getElem perm (i + 1) _ hlt,
      ite_eq_left ⟨i, Nat.lt_succ_self i, List.getD_eq_getElem _ _ hi⟩]
  · rw [List.getElem_set_ne (Ne.symm hxv), seenArr_getElem perm i x hx2, seenArr_getElem perm (i + 1) x hx2]
    have hiff : (∃ j < i, perm.getD j 0 = x) ↔ (∃ j < i + 1, perm.getD j 0 = x) := by
      constructor
      · rintro ⟨j, hj, heq⟩; exact ⟨j, by wr_omega, heq⟩
      · rintro ⟨j, hj, heq⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt' | rfl
        · exact ⟨j, hlt', heq⟩
        · rw [List.getD_eq_getElem _ _ hi] at heq; exact absurd heq.symm hxv
    by_cases h : ∃ j < i, perm.getD j 0 = x
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

theorem bkCheckBij_meets {ws : ℕ} {prog : Program} {f fillP : ℕ} {Tfill : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckBij fillP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length)) :
    Meets ws prog f ((bkCheckBijSpec ws).withCost fun perm _ =>
      Tfill perm.length + 50 * perm.length + 30) := by
  sep_enter perm with hws hperm_w
  sep_words
  sep_apply (show Assn.block pseen perm.length =
    ⨆ l : List ℕ, ⌜l.length = perm.length⌝ * Assn.list pseen l from rfl)
  sep_step
  have hrep_eq : List.replicate l.length 0 = seenArr perm 0 := by rw [h, seenArr_zero]
  rw [hrep_eq]
  sep_for (fun i (v0 : ℕ) =>
    ⟨[pperm, perm.length, pseen, 0, i, v0],
     i ≤ perm.length ∧
     (∀ j < i, perm.getD j 0 < perm.length) ∧
     (∀ j₁ j₂, j₁ < i → j₂ < i → perm.getD j₁ 0 = perm.getD j₂ 0 → j₁ = j₂),
     35 * (perm.length - i) + 4,
     [Assn.list pperm perm, Assn.list pseen (seenArr perm i)]⟩) with v0
  · have hpi_w : perm[i]'hhi + 1 < 2 ^ ws := hperm_w _ (List.getElem_mem hhi)
    have hseen_len : (seenArr perm i).length = perm.length := seenArr_length perm i
    sep_step; sep_step
    · have hge : perm.length ≤ perm.getD i 0 := by
        rw [List.getD_eq_getElem _ _ hhi]; wr_omega
      have hnot : ¬ IsPermList perm perm.length := fun hp' => by
        have := hp'.2.1 i hhi; wr_omega
      sep_run
      · rw [mul_comm]
        exact Assn.mul_le_mul_of_le (Assn.list_le_block hseen_len) (Assn.credits_le_gc (by wr_omega))
      · simp [hnot]
    · have hlt : perm[i]'hhi < perm.length := by wr_omega
      have hseen_get := seenArr_getElem perm i (perm[i]'hhi) hlt
      sep_step -- skip
      sep_step
      · have hmem : ∃ j < i, perm.getD j 0 = perm[i]'hhi := by
          rw [hseen_get] at hcond_1
          by_contra hno; rw [ite_eq_right hno] at hcond_1; cases hcond_1
        obtain ⟨j, hj, hjeq⟩ := hmem
        have hnot : ¬ IsPermList perm perm.length := fun hp' => by
          have := hp'.2.2 j i (by wr_omega) hhi (by rw [hjeq, List.getD_eq_getElem _ _ hhi])
          wr_omega
        sep_run
        · rw [mul_comm]
          exact Assn.mul_le_mul_of_le (Assn.list_le_block hseen_len) (Assn.credits_le_gc (by wr_omega))
        · simp [hnot]
      · have hnot_seen : ¬ ∃ j < i, perm.getD j 0 = perm[i]'hhi := by
          intro hex; rw [hseen_get, ite_eq_left hex] at hcond_1; exact hcond_1 rfl
        sep_step -- skip
        sep_step -- mem[pseen + v] := 1
        rw [seenArr_set_succ perm hhi hlt]
        sep_run
        · intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt' | rfl
          · exact hinv_1 j hlt'
          · rw [List.getD_eq_getElem _ _ hhi]; exact hlt
        · intro j₁ j₂ hj₁ hj₂ heq
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj₁) with h1 | rfl <;>
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj₂) with h2 | rfl
          · exact hinv_2 j₁ j₂ h1 h2 heq
          · rw [List.getD_eq_getElem _ _ hhi] at heq
            exact absurd ⟨j₁, h1, heq⟩ hnot_seen
          · rw [List.getD_eq_getElem _ _ hhi] at heq
            exact absurd ⟨j₂, h2, heq.symm⟩ hnot_seen
          · rfl
  · have hok : IsPermList perm perm.length := ⟨rfl, hinv_1, hinv_2⟩
    sep_run
    · rw [mul_comm]
      exact Assn.mul_le_mul_of_le (Assn.list_le_block (seenArr_length perm perm.length))
        (Assn.credits_le_gc (by wr_omega))
    · simp [hok]
  · rw [h]; simp only [Nat.sub_zero]; push_cast; wr_linarith

/-- Helper predicate: parent preservation of node `i` under `perm`. -/
def BufCheckParNode (buf1 buf2 : List ℕ) (tw W : ℕ) (perm : List ℕ) (i : ℕ) : Prop :=
  let stride := bkNodeWords tw W
  let m := buf1.getD 0 0
  let j := perm.getD i 0
  let p1 := buf1.getD (1 + i * stride) 0
  let p2 := buf2.getD (1 + j * stride) 0
  if p1 = 0 then p2 = 0 else p1 - 1 < m ∧ p2 = perm.getD (p1 - 1) 0 + 1

/-- Straight-line parent-preservation check for node `i` under `perm`. -/
wram_def bkCheckParNode (pq1, pq2, tw, W, pperm, i) {
  m := mem[pq1]
  stride := W + 2 * tw + 6
  j := mem[pperm + i]
  o1 := 1 + i * stride
  o2 := 1 + j * stride
  p1 := mem[pq1 + o1]
  p2 := mem[pq2 + o2]
  if p1 == 0 {
    if p2 == 0 { return 1 } else { return 0 }
  } else {
    if m < p1 { return 0 }
    exp2 := mem[pperm + (p1 - 1)] + 1
    if p2 == exp2 { return 1 } else { return 0 }
  }
}

noncomputable def bkCheckParNodeSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (buf1, buf2, tw, W, perm, i) args =>
    ⨆ (pq1 : ℕ) (pq2 : ℕ) (pperm : ℕ),
      ⌜args = [pq1, pq2, tw, W, pperm, i] ∧
        buf1.length = bkStateWords tw W ∧ buf2.length = bkStateWords tw W ∧
        buf1.getD 0 0 ≤ bkMaxNodes W ∧ buf2.getD 0 0 = buf1.getD 0 0 ∧
        IsPermList perm (buf1.getD 0 0) ∧ i < buf1.getD 0 0 ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2 * Assn.list pperm perm
  post := fun (buf1, buf2, tw, W, perm, i) args r =>
    ⨆ (pq1 : ℕ) (pq2 : ℕ) (pperm : ℕ),
      ⌜args = [pq1, pq2, tw, W, pperm, i] ∧
        r = if BufCheckParNode buf1 buf2 tw W perm i then 1 else 0⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2 * Assn.list pperm perm

theorem bkCheckParNode_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkCheckParNode) :
    Meets ws prog f ((bkCheckParNodeSpec ws).withCost fun _ _ => 80) := by
  sep_enter ⟨buf1, buf2, tw, W, perm, i⟩ with hlen1 hlen2 hmM hmeq hperm hi hws
  sep_words
  have hlen1_pos : 0 < buf1.length := by rw [hlen1]; unfold bkStateWords; wr_omega
  have hget0 : buf1[0]'hlen1_pos = buf1.getD 0 0 := (List.getD_eq_getElem _ _ hlen1_pos).symm
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hM_le : bkMaxNodes W ≤ bkStateWords tw W := bkMaxNodes_le_stateWords tw W
  have hi_perm : i < perm.length := by rw [hperm.1]; exact hi
  have hj_lt : perm[i]'hi_perm < buf1.getD 0 0 := by
    have := hperm.2.1 i hi; rwa [List.getD_eq_getElem _ _ hi_perm] at this
  have hj_getD : perm.getD i 0 = perm[i]'hi_perm := List.getD_eq_getElem _ _ hi_perm
  have ho1_end : 1 + i * bkNodeWords tw W + bkNodeWords tw W ≤ buf1.length := by
    rw [hlen1]; exact bkNode_end_le_stateWords (by wr_omega)
  have ho2_end : 1 + perm[i]'hi_perm * bkNodeWords tw W + bkNodeWords tw W ≤ buf2.length := by
    rw [hlen2]; exact bkNode_end_le_stateWords (by wr_omega)
  have ho1_lt : 1 + i * (W + 2 * tw + 6) < buf1.length := by unfold bkNodeWords at ho1_end; wr_omega
  have ho2_lt : 1 + perm[i]'hi_perm * (W + 2 * tw + 6) < buf2.length := by unfold bkNodeWords at ho2_end; wr_omega
  sep_step; sep_step; subst hstride
  sep_step; sep_step; subst ho1
  sep_step; subst ho2
  sep_step; sep_step
  have hp1_getD : p1 = buf1.getD (1 + i * bkNodeWords tw W) 0 := by
    rw [hp1, ← List.getD_eq_getElem]; rfl
  have hp2_getD : p2 = buf2.getD (1 + perm.getD i 0 * bkNodeWords tw W) 0 := by
    rw [hp2, ← List.getD_eq_getElem, hj_getD]; rfl
  sep_step
  · sep_step
    · have hok : BufCheckParNode buf1 buf2 tw W perm i := by
        unfold BufCheckParNode; dsimp only; rw [← hp1_getD, ← hp2_getD, hcond, ite_eq_left rfl]; exact hcond_1
      sep_run
    · have hnot : ¬ BufCheckParNode buf1 buf2 tw W perm i := by
        unfold BufCheckParNode; dsimp only; rw [← hp1_getD, ← hp2_getD, hcond, ite_eq_left rfl]; exact hcond_1
      sep_run
  · sep_step
    · have hnot : ¬ BufCheckParNode buf1 buf2 tw W perm i := by
        unfold BufCheckParNode; dsimp only; rw [← hp1_getD, ite_eq_right hcond]
        intro hn; rw [hget0] at hcond_1; wr_omega
      sep_run
    · have hp1_lt : p1 - 1 < perm.length := by
        rw [hperm.1, ← hget0]; wr_omega
      have hexp2_w : perm[p1 - 1]'hp1_lt + 1 < 2 ^ ws := by
        have := hperm.2.1 (p1 - 1) (by rw [← hget0]; wr_omega)
        rw [List.getD_eq_getElem _ _ hp1_lt] at this; wr_omega
      sep_step -- skip
      sep_step; sep_step
      · have hok : BufCheckParNode buf1 buf2 tw W perm i := by
          unfold BufCheckParNode; dsimp only; rw [← hp1_getD, ← hp2_getD, ite_eq_right hcond]
          refine ⟨by rw [← hget0]; wr_omega, ?_⟩
          rw [List.getD_eq_getElem _ _ hp1_lt]; wr_omega
        sep_run
      · have hnot : ¬ BufCheckParNode buf1 buf2 tw W perm i := by
          unfold BufCheckParNode; dsimp only; rw [← hp1_getD, ← hp2_getD, ite_eq_right hcond]
          intro hn; rw [List.getD_eq_getElem _ _ hp1_lt] at hn; wr_omega
        sep_run

/-- Checks node `i` under permutation `perm` for `mode = 0` (`BKCharIso`) or `mode ≠ 0` (`BKCharLe`). -/
wram_def bkCheckPermNode (parP seqP copySliceP extLeP : ℕ)
    (pq1, pq2, tw, W, mode, pperm, i, pseq1, pseq2, pdp) {
  ok := parP(pq1, pq2, tw, W, pperm, i)
  if ok == 0 { return 0 }
  stride := W + 2 * tw + 6
  j := mem[pperm + i]
  o1 := 1 + i * stride
  o2 := 1 + j * stride
  ok := seqP(pq1, o1 + 1, pq2, o2 + 1, W + 1)
  if ok == 0 { return 0 }
  l1 := mem[pq1 + o1 + W + 2]
  l2 := mem[pq2 + o2 + W + 2]
  if mode == 0 {
    if l1 == l2 {
      ok := seqP(pq1, o1 + W + 3, pq2, o2 + W + 3, l1)
      return ok
    } else {
      return 0
    }
  } else {
    _r := copySliceP(pq1, o1 + W + 3, pseq1, 0, l1)
    _r := copySliceP(pq2, o2 + W + 3, pseq2, 0, l2)
    ok := extLeP(pseq1, l1, pseq2, l2, pdp)
    return ok
  }
}

noncomputable def bkCheckPermNodeSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (buf1, buf2, tw, W, mode, perm, i) args =>
    ⨆ (pq1 : ℕ) (pq2 : ℕ) (pperm : ℕ) (pseq1 : ℕ) (pseq2 : ℕ) (pdp : ℕ),
      ⌜args = [pq1, pq2, tw, W, mode, pperm, i, pseq1, pseq2, pdp] ∧
        buf1.length = bkStateWords tw W ∧ buf2.length = bkStateWords tw W ∧
        buf1.getD 0 0 ≤ bkMaxNodes W ∧ buf2.getD 0 0 = buf1.getD 0 0 ∧
        IsPermList perm (buf1.getD 0 0) ∧ i < buf1.getD 0 0 ∧
        buf1.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 ∧
        buf2.getD (1 + perm.getD i 0 * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 ∧
        bkStateWords tw W + (2 * tw + 3) * (2 * tw + 3) + 16 < 2 ^ ws⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2 * Assn.list pperm perm *
        Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
        Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))
  post := fun (buf1, buf2, tw, W, mode, perm, i) args r =>
    ⨆ (pq1 : ℕ) (pq2 : ℕ) (pperm : ℕ) (pseq1 : ℕ) (pseq2 : ℕ) (pdp : ℕ),
      ⌜args = [pq1, pq2, tw, W, mode, pperm, i, pseq1, pseq2, pdp] ∧
        r = if BufCheckPermNode buf1 buf2 tw W mode perm i then 1 else 0⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2 * Assn.list pperm perm *
        Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
        Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))

theorem bkCheckPermNode_meets {ws : ℕ} {prog : Program} {f parP seqP copySliceP extLeP : ℕ}
    {Tpar : ℕ} {Tseq Tcopy : ℕ → ℕ} {Text : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckPermNode parP seqP copySliceP extLeP))
    (hpar : Meets ws prog parP ((bkCheckParNodeSpec ws).withCost fun _ _ => Tpar))
    (hseq : Meets ws prog seqP ((sliceEqualSpec ws).withCost fun x _ => Tseq x.2.2.2.2))
    (hcopy : Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => Tcopy x.2.2.2.2))
    (hext : Meets ws prog extLeP ((extLeSpec ws).withCost fun x _ => Text x.1.length x.2.length))
    (hseq_mono : ∀ a b, a ≤ b → Tseq a ≤ Tseq b)
    (hcopy_mono : ∀ a b, a ≤ b → Tcopy a ≤ Tcopy b)
    (hext_mono : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → Text a1 b1 ≤ Text a2 b2) :
    Meets ws prog f ((bkCheckPermNodeSpec ws).withCost fun (_, _, tw, W, _, _, _) _ =>
      Tpar + Tseq (W + 1) + Tseq (2 * tw + 3) + 2 * Tcopy (2 * tw + 3) +
        Text (2 * tw + 3) (2 * tw + 3) + 120) := by
  sep_enter ⟨buf1, buf2, tw, W, mode, perm, i⟩ with hlen1 hlen2 hmM hmeq hperm hi hl1_le hl2_le hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hi_perm : i < perm.length := by rw [hperm.1]; exact hi
  have hj_lt : perm[i]'hi_perm < buf1.getD 0 0 := by
    have := hperm.2.1 i hi; rwa [List.getD_eq_getElem _ _ hi_perm] at this
  have hj_getD : perm.getD i 0 = perm[i]'hi_perm := List.getD_eq_getElem _ _ hi_perm
  have ho1_end : 1 + i * bkNodeWords tw W + bkNodeWords tw W ≤ buf1.length := by
    rw [hlen1]; exact bkNode_end_le_stateWords (by wr_omega)
  have ho2_end : 1 + perm[i]'hi_perm * bkNodeWords tw W + bkNodeWords tw W ≤ buf2.length := by
    rw [hlen2]; exact bkNode_end_le_stateWords (by wr_omega)
  have ho1_a_end : 1 + i * (W + 2 * tw + 6) + 1 + (W + 1) ≤ buf1.length := by unfold bkNodeWords at ho1_end; wr_omega
  have ho2_a_end : 1 + perm[i]'hi_perm * (W + 2 * tw + 6) + 1 + (W + 1) ≤ buf2.length := by unfold bkNodeWords at ho2_end; wr_omega
  sep_step
  sep_step
  · rw [hok] at hcond
    have hno : ¬ BufCheckParNode buf1 buf2 tw W perm i := fun hp' => by simp [hp'] at hcond
    have hnot : ¬ BufCheckPermNode buf1 buf2 tw W mode perm i := fun hn => hno hn.1
    sep_run
  · rw [hok] at hcond
    have hpar_ok : BufCheckParNode buf1 buf2 tw W perm i := by
      by_contra hno; rw [ite_eq_right hno] at hcond; exact hcond rfl
    sep_step -- skip
    sep_step; subst hstride
    sep_step; sep_step; subst ho1
    sep_step; subst ho2
    sep_step
    sep_step
    · rw [hok] at hcond_1
      have hne_a : (buf1.drop (1 + i * bkNodeWords tw W + 1)).take (W + 1) ≠
          (buf2.drop (1 + perm.getD i 0 * bkNodeWords tw W + 1)).take (W + 1) := by
        intro heq; rw [hj_getD] at heq; unfold bkNodeWords at heq; simp [heq] at hcond_1
      have hnot : ¬ BufCheckPermNode buf1 buf2 tw W mode perm i := fun hn => hne_a hn.2.1
      sep_run
    · rw [hok] at hcond_1
      have heq_a : (buf1.drop (1 + i * bkNodeWords tw W + 1)).take (W + 1) =
          (buf2.drop (1 + perm.getD i 0 * bkNodeWords tw W + 1)).take (W + 1) := by
        by_contra hne; rw [hj_getD] at hne; unfold bkNodeWords at hne
        rw [ite_eq_right hne] at hcond_1; exact hcond_1 rfl
      have hl1_idx : 1 + i * (W + 2 * tw + 6) + W + 2 < buf1.length := by unfold bkNodeWords at ho1_end; wr_omega
      have hl2_idx : 1 + perm[i]'hi_perm * (W + 2 * tw + 6) + W + 2 < buf2.length := by unfold bkNodeWords at ho2_end; wr_omega
      sep_step -- skip
      sep_step; sep_step
      have hl1_getD : l1 = buf1.getD (1 + i * bkNodeWords tw W + W + 2) 0 := by
        rw [hl1, ← List.getD_eq_getElem]; congr 1; unfold bkNodeWords; wr_omega
      have hl2_getD : l2 = buf2.getD (1 + perm.getD i 0 * bkNodeWords tw W + W + 2) 0 := by
        rw [hl2, ← List.getD_eq_getElem, hj_getD]; congr 1; unfold bkNodeWords; wr_omega
      have hl1_le' : l1 ≤ 2 * tw + 3 := by rw [hl1_getD]; exact hl1_le
      have hl2_le' : l2 ≤ 2 * tw + 3 := by rw [hl2_getD]; exact hl2_le
      sep_step
      · -- `mode = 0`
        sep_step
        · have hs1_end : 1 + i * (W + 2 * tw + 6) + W + 3 + l1 ≤ buf1.length := by unfold bkNodeWords at ho1_end; wr_omega
          have hs2_end : 1 + perm[i]'hi_perm * (W + 2 * tw + 6) + W + 3 + l1 ≤ buf2.length := by unfold bkNodeWords at ho2_end; wr_omega
          have hTseq_le := hseq_mono _ _ hl1_le'
          sep_step
          sep_run
          have hiff : BufCheckPermNode buf1 buf2 tw W mode perm i ↔
              (buf1.drop (1 + i * (W + 2 * tw + 6) + W + 3)).take l1 =
                (buf2.drop (1 + perm[i]'hi_perm * (W + 2 * tw + 6) + W + 3)).take l1 := by
            unfold BufCheckPermNode
            dsimp only
            constructor
            · intro hn
              have h3 := hn.2.2
              rw [← hl1_getD, ← hl2_getD, ← hcond_3, hj_getD] at h3
              simp only [hcond_2, ↓reduceIte, bkNodeWords] at h3
              exact h3.2
            · intro hse
              refine ⟨hpar_ok, heq_a, ?_⟩
              rw [← hl1_getD, ← hl2_getD, ← hcond_3, hj_getD]
              simp only [hcond_2, ↓reduceIte, bkNodeWords]
              exact ⟨trivial, hse⟩
          rw [hok]
          by_cases hse : (buf1.drop (1 + i * (W + 2 * tw + 6) + W + 3)).take l1 =
              (buf2.drop (1 + perm[i]'hi_perm * (W + 2 * tw + 6) + W + 3)).take l1
          · rw [ite_eq_left hse, ite_eq_left (hiff.mpr hse)]
          · rw [ite_eq_right hse, ite_eq_right (mt hiff.mp hse)]
        · have hnot : ¬ BufCheckPermNode buf1 buf2 tw W mode perm i := by
            unfold BufCheckPermNode
            simp only [hcond_2, ↓reduceIte, ← hl1_getD, ← hl2_getD]
            intro hn; exact hcond_3 hn.2.2.1
          sep_run
          simp [hnot]
      · -- `mode ≠ 0`
        sep_apply (block_split_list (p := pseq1) hl1_le')
        sep_apply (block_split_list (p := pseq2) hl2_le')
        have hprod_le : l1 * l2 ≤ (2 * tw + 3) * (2 * tw + 3) := Nat.mul_le_mul hl1_le' hl2_le'
        sep_apply (block_split_list (p := pdp) hprod_le)
        have hcopy1_le := hcopy_mono _ _ hl1_le'
        have hcopy2_le := hcopy_mono _ _ hl2_le'
        have hext_le := hext_mono _ _ _ _ hl1_le' hl2_le'
        have hs1_end : 1 + i * (W + 2 * tw + 6) + W + 3 + l1 ≤ buf1.length := by unfold bkNodeWords at ho1_end; wr_omega
        have hs2_end : 1 + perm[i]'hi_perm * (W + 2 * tw + 6) + W + 3 + l2 ≤ buf2.length := by unfold bkNodeWords at ho2_end; wr_omega
        sep_step
        rw [copySlice_zero_eq h]
        sep_step
        rw [copySlice_zero_eq h_1]
        wr_set s1 := (buf1.drop (1 + i * (W + 2 * tw + 6) + W + 3)).take l1
        wr_set s2 := (buf2.drop (1 + perm[i]'hi_perm * (W + 2 * tw + 6) + W + 3)).take l2
        have hs1_len : s1.length = l1 := by rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by wr_omega)
        have hs2_len : s2.length = l2 := by rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by wr_omega)
        have hs_prod_w : s1.length * s2.length < 2 ^ ws := by rw [hs1_len, hs2_len]; wr_omega
        sep_step
        sep_apply (list_block_le_block hs1_len hl1_le')
        sep_apply (list_block_le_block hs2_len hl2_le')
        have hbm : Assn.block pdp (s1.length * s2.length) * Assn.block (pdp + l1 * l2) ((2 * tw + 3) * (2 * tw + 3) - l1 * l2) ≤
            Assn.block pdp ((2 * tw + 3) * (2 * tw + 3)) := by
          rw [hs1_len, hs2_len]; exact block_merge_le (p := pdp) hprod_le
        sep_apply hbm
        sep_run
        · rw [hs1_len, hs2_len]
          zify at hcopy1_le hcopy2_le hext_le
          wr_omega
        · have hiff : BufCheckPermNode buf1 buf2 tw W mode perm i ↔ ExtLe s1 s2 := by
            unfold BufCheckPermNode
            dsimp only
            constructor
            · intro hn
              have h3 := hn.2.2
              rw [← hl1_getD, ← hl2_getD, hj_getD] at h3
              simp only [hcond_2, ↓reduceIte, bkNodeWords] at h3
              exact h3
            · intro hex
              refine ⟨hpar_ok, heq_a, ?_⟩
              rw [← hl1_getD, ← hl2_getD, hj_getD]
              simp only [hcond_2, ↓reduceIte, bkNodeWords]
              exact hex
          rw [hok]
          by_cases hex : ExtLe s1 s2
          · simp only [decide_eq_true_eq, hex, ↓reduceIte, hiff.mpr hex]
          · simp only [decide_eq_true_eq, hex, ↓reduceIte, mt hiff.mp hex]

/-- Checks `BufCheckPerm buf1 buf2 tw W mode perm` using `bkCheckBij` and `bkCheckPermNode`. -/
wram_def bkCheckPerm (bijP nodeP : ℕ) (pq1, pq2, tw, W, mode, pperm, pseen, pseq1, pseq2, pdp) {
  m1 := mem[pq1]
  m2 := mem[pq2]
  if m1 == m2 {
    ok := bijP(pperm, m1, pseen)
    if ok == 0 { return 0 }
    for i in 0 .. m1 {
      ok := nodeP(pq1, pq2, tw, W, mode, pperm, i, pseq1, pseq2, pdp)
      if ok == 0 { return 0 }
    }
    return 1
  } else {
    return 0
  }
}

noncomputable def bkCheckPermSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (buf1, buf2, tw, W, mode, perm) args =>
    ⨆ (pq1 : ℕ) (pq2 : ℕ) (pperm : ℕ) (pseen : ℕ) (pseq1 : ℕ) (pseq2 : ℕ) (pdp : ℕ),
      ⌜args = [pq1, pq2, tw, W, mode, pperm, pseen, pseq1, pseq2, pdp] ∧
        buf1.length = bkStateWords tw W ∧ buf2.length = bkStateWords tw W ∧
        buf1.getD 0 0 ≤ bkMaxNodes W ∧ buf2.getD 0 0 ≤ bkMaxNodes W ∧
        perm.length = buf1.getD 0 0 ∧ (∀ x ∈ perm, x + 1 < 2 ^ ws) ∧
        (∀ i < buf1.getD 0 0, buf1.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3) ∧
        (∀ i < buf2.getD 0 0, buf2.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3) ∧
        bkStateWords tw W + (2 * tw + 3) * (2 * tw + 3) + 16 < 2 ^ ws⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2 * Assn.list pperm perm *
        Assn.block pseen (buf1.getD 0 0) *
        Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
        Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))
  post := fun (buf1, buf2, tw, W, mode, perm) args r =>
    ⨆ (pq1 : ℕ) (pq2 : ℕ) (pperm : ℕ) (pseen : ℕ) (pseq1 : ℕ) (pseq2 : ℕ) (pdp : ℕ),
      ⌜args = [pq1, pq2, tw, W, mode, pperm, pseen, pseq1, pseq2, pdp] ∧
        r = if BufCheckPerm buf1 buf2 tw W mode perm then 1 else 0⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2 * Assn.list pperm perm *
        Assn.block pseen (buf1.getD 0 0) *
        Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
        Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))

theorem bkCheckPerm_meets {ws : ℕ} {prog : Program} {f bijP nodeP : ℕ}
    {Tbij : ℕ → ℕ} {Tnode : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckPerm bijP nodeP))
    (hbij : Meets ws prog bijP ((bkCheckBijSpec ws).withCost fun x _ => Tbij x.length))
    (hnode : Meets ws prog nodeP ((bkCheckPermNodeSpec ws).withCost fun x _ => Tnode x.2.2.1 x.2.2.2.1)) :
    Meets ws prog f ((bkCheckPermSpec ws).withCost fun (buf1, _, tw, W, _, _) _ =>
      Tbij (buf1.getD 0 0) + buf1.getD 0 0 * (Tnode tw W + 36) + 45) := by
  sep_enter ⟨buf1, buf2, tw, W, mode, perm⟩
  sep_words
  have hlen1_pos : 0 < buf1.length := by rw [h]; unfold bkStateWords; wr_omega
  have hlen2_pos : 0 < buf2.length := by rw [h_1]; unfold bkStateWords; wr_omega
  have hget1 : buf1[0]'hlen1_pos = buf1.getD 0 0 := (List.getD_eq_getElem _ _ hlen1_pos).symm
  have hget2 : buf2[0]'hlen2_pos = buf2.getD 0 0 := (List.getD_eq_getElem _ _ hlen2_pos).symm
  have hM_le : bkMaxNodes W ≤ bkStateWords tw W := bkMaxNodes_le_stateWords tw W
  sep_step; sep_step
  sep_step
  · have hm_eq : buf1.getD 0 0 = buf2.getD 0 0 := by rw [← hget1, ← hget2]; exact hcond
    sep_step
    sep_step
    · rw [hok] at hcond_1
      have hnot_p : ¬ IsPermList perm (buf1.getD 0 0) := by
        intro hp'; rw [← h_4] at hp'; simp [hp'] at hcond_1
      have hnot : ¬ BufCheckPerm buf1 buf2 tw W mode perm := fun hc => hnot_p hc.2.1
      sep_run
      rw [h_4]; wr_omega
    · rw [hok] at hcond_1
      have hp_ok : IsPermList perm (buf1.getD 0 0) := by
        by_contra hno; rw [← h_4] at hno; rw [ite_eq_right hno] at hcond_1; exact hcond_1 rfl
      sep_step -- skip
      sep_for (fun i (ok0 : ℕ) =>
        ⟨[pq1, pq2, tw, W, mode, pperm, pseen, pseq1, pseq2, pdp, buf1[0]'hlen1_pos, buf2[0]'hlen2_pos, ok0, i],
         i ≤ buf1.getD 0 0 ∧ ∀ j < i, BufCheckPermNode buf1 buf2 tw W mode perm j,
         (buf1.getD 0 0 - i) * (Tnode tw W + 22) + 4,
         [Assn.list pq1 buf1, Assn.list pq2 buf2, Assn.list pperm perm,
          Assn.block pseen (buf1.getD 0 0), Assn.block pseq1 (2 * tw + 3),
          Assn.block pseq2 (2 * tw + 3), Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))]⟩) with ok0
      · have hhi' : i < buf1.getD 0 0 := hget1 ▸ hhi
        have hl1_i := h_6 i hhi'
        have hl2_j := h_7 (perm.getD i 0) (hm_eq ▸ hp_ok.2.1 i hhi')
        have hmul_c : (buf1.getD 0 0 - i) * (Tnode tw W + 22) =
            (Tnode tw W + 22) + (buf1.getD 0 0 - (i + 1)) * (Tnode tw W + 22) := by
          conv_lhs => rw [show buf1.getD 0 0 - i = 1 + (buf1.getD 0 0 - (i + 1)) by wr_omega]
          rw [Nat.add_mul, Nat.one_mul]
        sep_step
        sep_step
        · rw [hok] at hcond_2
          have hnot_i : ¬ BufCheckPermNode buf1 buf2 tw W mode perm i := by
            intro hi'; simp [hi'] at hcond_2
          have hnot : ¬ BufCheckPerm buf1 buf2 tw W mode perm := fun hc => hnot_i (hc.2.2 i hhi')
          sep_run
          have h1 : (1 : ℤ) ≤ (buf1.getD 0 0 : ℤ) - (i : ℤ) := by wr_omega
          have h2 : (0 : ℤ) ≤ (Tnode tw W : ℤ) + 22 := by positivity
          have hmul_z := Int.mul_le_mul_of_nonneg_right h1 h2
          wr_linarith only [hmul_z]
        · rw [hok] at hcond_2
          have hi_ok : BufCheckPermNode buf1 buf2 tw W mode perm i := by
            by_contra hno; rw [ite_eq_right hno] at hcond_2; exact hcond_2 rfl
          sep_run
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hinv_1 j hlt
          · exact hi_ok
      · have hok_all : BufCheckPerm buf1 buf2 tw W mode perm := ⟨hm_eq, hp_ok, fun j hj => hinv_1 j (hget1 ▸ hj)⟩
        sep_run
      · rw [hget1, h_4]; simp only [Nat.sub_zero]; push_cast; wr_linarith
  · have hm_ne : buf1.getD 0 0 ≠ buf2.getD 0 0 := by rw [← hget1, ← hget2]; exact hcond
    have hnot : ¬ BufCheckPerm buf1 buf2 tw W mode perm := fun hc => hm_ne hc.1
    sep_run

/-- Enumerates all `perm ∈ [0..m-1]^m` via `odoNext` to decide `BufCharRel buf1 buf2 tw W mode`. -/
wram_def bkCharRel (fillP odoP checkPermP : ℕ)
    (pq1, pq2, tw, W, mode, pperm, pbounds, pseen, pseq1, pseq2, pdp) {
  m1 := mem[pq1]
  m2 := mem[pq2]
  if m1 == m2 {
    if m1 == 0 {
      return 1
    }
    _r := fillP(pperm, m1, 0)
    _r := fillP(pbounds, m1, m1)
    running := 1
    while running {
      ok := checkPermP(pq1, pq2, tw, W, mode, pperm, pseen, pseq1, pseq2, pdp)
      if ok == 1 {
        return 1
      }
      running := odoP(pperm, pbounds, m1)
      skip
    }
    return 0
  } else {
    return 0
  }
}

noncomputable def bkCharRelSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf1, buf2, tw, W, mode) args =>
    let m := buf1.getD 0 0
    ⨆ (pq1 : ℕ) (pq2 : ℕ) (pperm : ℕ) (pbounds : ℕ) (pseen : ℕ) (pseq1 : ℕ) (pseq2 : ℕ) (pdp : ℕ),
      ⌜args = [pq1, pq2, tw, W, mode, pperm, pbounds, pseen, pseq1, pseq2, pdp] ∧
        buf1.length = bkStateWords tw W ∧ buf2.length = bkStateWords tw W ∧
        m ≤ bkMaxNodes W ∧ buf2.getD 0 0 ≤ bkMaxNodes W ∧
        (∀ i < m, buf1.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3) ∧
        (∀ i < buf2.getD 0 0, buf2.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3) ∧
        bkStateWords tw W + (2 * tw + 3) * (2 * tw + 3) + 16 < 2 ^ ws⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2 *
        Assn.block pperm m * Assn.block pbounds m * Assn.block pseen m *
        Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
        Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))
  post := fun (buf1, buf2, tw, W, mode) args r =>
    let m := buf1.getD 0 0
    ⨆ (pq1 : ℕ) (pq2 : ℕ) (pperm : ℕ) (pbounds : ℕ) (pseen : ℕ) (pseq1 : ℕ) (pseq2 : ℕ) (pdp : ℕ),
      ⌜args = [pq1, pq2, tw, W, mode, pperm, pbounds, pseen, pseq1, pseq2, pdp] ∧
        r = if BufCharRel buf1 buf2 tw W mode then 1 else 0⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2 *
        Assn.block pperm m * Assn.block pbounds m * Assn.block pseen m *
        Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
        Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))

theorem bkCharRel_meets {ws : ℕ} {prog : Program} {f fillP odoP checkPermP : ℕ}
    {Tfill Todo : ℕ → ℕ} {Tchk : ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCharRel fillP odoP checkPermP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hodo : Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => Todo x.1.length))
    (hchk : Meets ws prog checkPermP ((bkCheckPermSpec ws).withCost fun x _ => Tchk (x.1.getD 0 0) x.2.2.1 x.2.2.2.1)) :
    Meets ws prog f ((bkCharRelSpec ws).withCost fun (buf1, _, tw, W, _) _ =>
      let m := buf1.getD 0 0
      2 * Tfill m + m ^ m * (Tchk m tw W + Todo m + 50) + 60) := by
  sep_enter ⟨buf1, buf2, tw, W, mode⟩
  sep_words
  wr_set m := buf1.getD 0 0 with hm_def
  have hlen1_pos : 0 < buf1.length := by rw [h]; unfold bkStateWords; wr_omega
  have hlen2_pos : 0 < buf2.length := by rw [h_1]; unfold bkStateWords; wr_omega
  have hget1 : buf1[0]'hlen1_pos = m := (List.getD_eq_getElem _ _ hlen1_pos).symm
  have hget2 : buf2[0]'hlen2_pos = buf2.getD 0 0 := (List.getD_eq_getElem _ _ hlen2_pos).symm
  have hM_le : bkMaxNodes W ≤ bkStateWords tw W := bkMaxNodes_le_stateWords tw W
  sep_step; sep_step
  sep_step
  · have hm_eq : m = buf2.getD 0 0 := by rw [← hget1, ← hget2]; exact hcond
    sep_step
    · have hm0 : buf1.getD 0 0 = 0 := by rw [← hm_def, ← hget1]; exact hcond_1
      have hrel : BufCharRel buf1 buf2 tw W mode :=
        ⟨[], hm_eq, ⟨by simp [List.length_nil]; exact hm0.symm, fun _ hi => by wr_omega, fun _ _ hi => by wr_omega⟩, fun _ hi => by wr_omega⟩
      sep_run
    · have hm_pos : 0 < m := by rw [← hget1]; exact Nat.pos_of_ne_zero hcond_1
      sep_apply (show Assn.block pperm m = ⨆ l1 : List ℕ, ⌜l1.length = m⌝ * Assn.list pperm l1 from rfl)
      sep_apply (show Assn.block pbounds m = ⨆ l2 : List ℕ, ⌜l2.length = m⌝ * Assn.list pbounds l2 from rfl)
      sep_step -- skip
      sep_step; sep_step; sep_step
      let bs : List ℕ := List.replicate m m
      have hbs_pos : ∀ b ∈ bs, 0 < b := fun b hb => by
        simp only [bs, List.mem_replicate] at hb; wr_omega
      have hbs_prod : bs.prod = m ^ m := by simp [bs, List.prod_replicate]
      have h0_valid : OdoValid (List.replicate m 0) bs :=
        ⟨by simp [bs], fun i hi => by simp [bs, hm_pos]⟩
      have h0_val : odoVal (List.replicate m 0) bs = 0 := by
        have hz : ∀ n, ∀ bs' : List ℕ, bs'.length = n → odoVal (List.replicate n 0) bs' = 0 := by
          intro n; induction n with
          | zero => intro bs' hbs'; cases bs' <;> simp [odoVal] at hbs' ⊢
          | succ n' ih =>
            intro bs' hbs'; cases bs' with
            | nil => simp at hbs'
            | cons b bs'' =>
              simp only [List.replicate_succ, odoVal, Nat.zero_mul, Nat.zero_add]
              exact ih bs'' (by simpa using hbs')
        exact hz m bs (by simp [bs])
      let stepCost : ℕ := Tchk m tw W + Todo m + 50
      sep_while (fun st : ℕ × List ℕ × ℕ =>
        let running := st.1
        let cur := st.2.1
        let ok0 := st.2.2
        ⟨[pq1, pq2, tw, W, mode, pperm, pbounds, pseen, pseq1, pseq2, pdp,
          buf1[0]'hlen1_pos, buf2[0]'hlen2_pos, 0, running, ok0],
         OdoValid cur bs ∧ (running = 0 ∨ running = 1) ∧
         (running = 1 → ∀ v < odoVal cur bs, ¬ BufCheckPerm buf1 buf2 tw W mode (odoDecode v bs)) ∧
         (running = 0 → ∀ v < m ^ m, ¬ BufCheckPerm buf1 buf2 tw W mode (odoDecode v bs)),
         (if running = 1 then (m ^ m - odoVal cur bs) * stepCost else 0) + 12,
         [Assn.list pq1 buf1, Assn.list pq2 buf2, Assn.list pperm cur, Assn.list pbounds bs,
          Assn.block pseen m, Assn.block pseq1 (2 * tw + 3), Assn.block pseq2 (2 * tw + 3),
          Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))]⟩)
        (fun st => if st.1 = 1 then m ^ m - odoVal st.2.1 bs else 0)
        from (1, List.replicate m 0, 0) with ⟨running, cur, ok0⟩
      · have hrun1 : running = 1 := by wr_omega
        have hcur_len : cur.length = m := by simpa [bs] using hinv.1
        have hcur_lt_pow : odoVal cur bs < m ^ m := hbs_prod ▸ odoVal_lt_prod hinv
        have hcur_w : ∀ x ∈ cur, x + 1 < 2 ^ ws := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have := hinv.2 j hj
          simp only [bs, List.getElem_replicate] at this; wr_omega
        have hmul_step : (m ^ m - odoVal cur bs) * stepCost =
            stepCost + (m ^ m - (odoVal cur bs + 1)) * stepCost := by
          conv_lhs => rw [show m ^ m - odoVal cur bs = 1 + (m ^ m - (odoVal cur bs + 1)) by wr_omega]
          rw [Nat.add_mul, Nat.one_mul]
        sep_step
        sep_step
        · -- Found matching `perm = cur`!
          rw [hok] at hcond_3
          have hcur_ok : BufCheckPerm buf1 buf2 tw W mode cur := by
            by_contra hno; rw [ite_eq_right hno] at hcond_3; exact absurd hcond_3 (by decide)
          have hrel : BufCharRel buf1 buf2 tw W mode := ⟨cur, hcur_ok⟩
          have hbl : Assn.list pbounds bs * Assn.list pperm cur ≤ Assn.block pperm m * Assn.block pbounds m := by
            rw [mul_comm (Assn.list pbounds bs)]
            exact Assn.mul_le_mul_of_le (Assn.list_le_block hcur_len) (Assn.list_le_block (by simp [bs]))
          sep_run
          rw [mul_comm]
          refine Assn.mul_le_mul_of_le hbl (Assn.credits_le_gc ?_)
          have hrem_nn : (0 : ℤ) ≤ ((m ^ m - (odoVal cur bs + 1) : ℕ) : ℤ) * (stepCost : ℤ) := by positivity
          simp only [hrun1, ↓reduceIte, stepCost] at hmul_step hrem_nn ⊢
          have hmul_z : ((m ^ m - odoVal cur bs : ℕ) : ℤ) * (Tchk m tw W + Todo m + 50 : ℤ) =
              (Tchk m tw W + Todo m + 50 : ℤ) +
                ((m ^ m - (odoVal cur bs + 1) : ℕ) : ℤ) * (Tchk m tw W + Todo m + 50 : ℤ) := by
            exact_mod_cast hmul_step
          have hrem_z : (0 : ℤ) ≤ ((m ^ m - (odoVal cur bs + 1) : ℕ) : ℤ) * (Tchk m tw W + Todo m + 50 : ℤ) := by
            exact_mod_cast (Nat.zero_le _)
          rw [← hm_def]; push_cast; wr_linarith only [hmul_z, hrem_z]
        · -- `cur` did not match; step odometer!
          rw [hok] at hcond_3
          have hcur_no : ¬ BufCheckPerm buf1 buf2 tw W mode cur := by
            intro hok'; simp [hok'] at hcond_3
          have hodo_s := odoNextModel_spec hinv
          sep_step -- skip
          sep_step -- odoP
          subst hrunning_1
          sep_step -- skip (exits while body)
          all_goals first
            | (simp only [hrun1, ↓reduceIte]; cases h1 : (odoNextModel cur bs).1
               · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]; wr_omega
               · simp only [↓reduceIte]; rw [hodo_s.2.2.1 h1]; wr_omega)
            | exact hodo_s.1
            | (split_ifs <;> wr_omega)
            | (intro h1 v hv
               have ht : (odoNextModel cur bs).1 = true := by
                 cases h : (odoNextModel cur bs).1 <;> simp [h] at h1 ⊢
               rw [hodo_s.2.2.1 ht] at hv
               rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hlt | rfl
               · exact hinv_2 hrun1 v hlt
               · have hd := odoDecode_valid hbs_pos (odoVal_lt_prod hinv)
                 have heq := odoVal_injective hd hinv (odoVal_odoDecode hbs_pos (odoVal_lt_prod hinv))
                 rw [heq]; exact hcur_no)
            | (intro h0 v hv
               have hf : (odoNextModel cur bs).1 = false := by
                 cases h : (odoNextModel cur bs).1 <;> simp [h] at h0 ⊢
               have hlast := (hodo_s.2.2.2 hf).2
               rw [hbs_prod] at hlast
               rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (show v < odoVal cur bs + 1 by wr_omega)) with hlt | rfl
               · exact hinv_2 hrun1 v hlt
               · have hd := odoDecode_valid hbs_pos (odoVal_lt_prod hinv)
                 have heq := odoVal_injective hd hinv (odoVal_odoDecode hbs_pos (odoVal_lt_prod hinv))
                 rw [heq]; exact hcur_no)
            | (simp only [hrun1, ↓reduceIte, stepCost] at hmul_step ⊢
               have hmul_z : ((m ^ m - odoVal cur bs : ℕ) : ℤ) * (Tchk m tw W + Todo m + 50 : ℤ) =
                   (Tchk m tw W + Todo m + 50 : ℤ) +
                     ((m ^ m - (odoVal cur bs + 1) : ℕ) : ℤ) * (Tchk m tw W + Todo m + 50 : ℤ) := by
                 exact_mod_cast hmul_step
               rw [← hm_def]
               cases ht : (odoNextModel cur bs).1
               · simp only [Bool.false_eq_true, ↓reduceIte, hcur_len]
                 have hrem_nn : (0 : ℤ) ≤ ((m ^ m - (odoVal cur bs + 1) : ℕ) : ℤ) * (Tchk m tw W + Todo m + 50 : ℤ) := by positivity
                 push_cast; wr_linarith only [hmul_z, hrem_nn]
               · simp only [↓reduceIte, hcur_len, hodo_s.2.2.1 ht]
                 push_cast; wr_linarith only [hmul_z])
            | exact hget1
            | assumption
      · -- Loop exit (`running = 0`): no valid permutation matched!
        have hnot : ¬ BufCharRel buf1 buf2 tw W mode := by
          rintro ⟨perm, hperm⟩
          have hpv : OdoValid perm bs :=
            ⟨by rw [hperm.2.1.1, ← hm_def]; simp [bs], fun j hj => by
              simp only [bs, List.getElem_replicate]
              have := hperm.2.1.2.1 j (by rw [← hperm.2.1.1]; exact hj)
              rwa [List.getD_eq_getElem _ _ hj, ← hm_def] at this⟩
          have hv_lt : odoVal perm bs < m ^ m := hbs_prod ▸ odoVal_lt_prod hpv
          have hd := odoDecode_valid hbs_pos (hbs_prod ▸ hv_lt)
          have hdec := odoVal_injective hd hpv (odoVal_odoDecode hbs_pos (hbs_prod ▸ hv_lt))
          exact hinv_3 rfl (odoVal perm bs) hv_lt (hdec.symm ▸ hperm)
        have hcur_len : cur.length = m := by simpa [bs] using hinv.1
        have hbl : Assn.list pperm cur * Assn.list pbounds bs ≤ Assn.block pperm m * Assn.block pbounds m :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hcur_len) (Assn.list_le_block (by simp [bs]))
        sep_run
        rw [mul_comm]
        exact Assn.mul_le_mul_of_le hbl (Assn.credits_le_gc (by wr_omega))
      · rw [h_8, hget1]
      · rw [h_7, h_8, h0_val]; simp only [Nat.sub_zero, ↓reduceIte, stepCost]; push_cast; wr_linarith
  · have hm_ne : m ≠ buf2.getD 0 0 := by rw [← hget1, ← hget2]; exact hcond
    have hnot : ¬ BufCharRel buf1 buf2 tw W mode := fun ⟨_, hc⟩ => hm_ne hc.1
    sep_run

/-- Wrapper `bkCharIso`: decides `BufCharRel buf1 buf2 tw W 0` (`BKCharIso`). -/
wram_def bkCharIso (relP : ℕ) (pq1, pq2, tw, W, pperm, pbounds, pseen, pseq1, pseq2, pdp) {
  r := relP(pq1, pq2, tw, W, 0, pperm, pbounds, pseen, pseq1, pseq2, pdp)
  return r
}

/-- Wrapper `bkCharLe`: decides `BufCharRel buf1 buf2 tw W 1` (`BKCharLe`). -/
wram_def bkCharLe (relP : ℕ) (pq1, pq2, tw, W, pperm, pbounds, pseen, pseq1, pseq2, pdp) {
  r := relP(pq1, pq2, tw, W, 1, pperm, pbounds, pseen, pseq1, pseq2, pdp)
  return r
}

noncomputable def bkCharModeSpec (ws mode : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (buf1, buf2, tw, W) args =>
    let m := buf1.getD 0 0
    ⨆ (pq1 : ℕ) (pq2 : ℕ) (pperm : ℕ) (pbounds : ℕ) (pseen : ℕ) (pseq1 : ℕ) (pseq2 : ℕ) (pdp : ℕ),
      ⌜args = [pq1, pq2, tw, W, pperm, pbounds, pseen, pseq1, pseq2, pdp] ∧
        buf1.length = bkStateWords tw W ∧ buf2.length = bkStateWords tw W ∧
        m ≤ bkMaxNodes W ∧ buf2.getD 0 0 ≤ bkMaxNodes W ∧
        (∀ i < m, buf1.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3) ∧
        (∀ i < buf2.getD 0 0, buf2.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3) ∧
        bkStateWords tw W + (2 * tw + 3) * (2 * tw + 3) + 16 < 2 ^ ws⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2 *
        Assn.block pperm m * Assn.block pbounds m * Assn.block pseen m *
        Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
        Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))
  post := fun (buf1, buf2, tw, W) args r =>
    let m := buf1.getD 0 0
    ⨆ (pq1 : ℕ) (pq2 : ℕ) (pperm : ℕ) (pbounds : ℕ) (pseen : ℕ) (pseq1 : ℕ) (pseq2 : ℕ) (pdp : ℕ),
      ⌜args = [pq1, pq2, tw, W, pperm, pbounds, pseen, pseq1, pseq2, pdp] ∧
        r = if BufCharRel buf1 buf2 tw W mode then 1 else 0⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2 *
        Assn.block pperm m * Assn.block pbounds m * Assn.block pseen m *
        Assn.block pseq1 (2 * tw + 3) * Assn.block pseq2 (2 * tw + 3) *
        Assn.block pdp ((2 * tw + 3) * (2 * tw + 3))

end WramBKPerm

/-! ## Section 3: Same-Trunk Join Check (`bkAlphaCard`, `bkJoinNode`, `bkJoinSame`) -/

section WramBKJoin

/-- Computes `bufAlphaCard buf tw W i` in a single loop over `k ∈ [0, W + 1)`. -/
wram_def bkAlphaCard (pq, tw, W, i) {
  stride := W + 2 * tw + 6
  base := 1 + i * stride + 1
  acc := 0
  for k in 0 .. W + 1 {
    acc := acc + mem[pq + base + k]
  }
  return acc
}

noncomputable def bkAlphaCardSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, tw, W, i) args =>
    ⨆ pq : ℕ,
      ⌜args = [pq, tw, W, i] ∧ buf.length = bkStateWords tw W ∧ i < bkMaxNodes W ∧
        bufAlphaCard buf tw W i < 2 ^ ws ∧ bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf
  post := fun (buf, tw, W, i) args r =>
    ⨆ pq : ℕ,
      ⌜args = [pq, tw, W, i] ∧ r = bufAlphaCard buf tw W i⌝ *
        Assn.list pq buf

private lemma sum_take_succ_slice {buf : List ℕ} {base n k : ℕ}
    (hk : k < n) (hfit : base + n ≤ buf.length) :
    ((buf.drop base).take (k + 1)).sum = ((buf.drop base).take k).sum + buf[base + k]'(by wr_omega) := by
  have hlt : k < (buf.drop base).length := by rw [List.length_drop]; wr_omega
  rw [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton, List.getElem_drop]

private lemma sum_take_le_slice {buf : List ℕ} {base n k : ℕ} (hk : k ≤ n) :
    ((buf.drop base).take k).sum ≤ ((buf.drop base).take n).sum := by
  have htake : (buf.drop base).take n = (buf.drop base).take k ++ ((buf.drop base).drop k).take (n - k) := by
    have := List.take_add (l := buf.drop base) (i := k) (j := n - k)
    rwa [Nat.add_sub_of_le hk] at this
  rw [htake, List.sum_append]; wr_omega

theorem bkAlphaCard_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkAlphaCard) :
    Meets ws prog f ((bkAlphaCardSpec ws).withCost fun (_, _, W, _) _ => 32 * (W + 1) + 40) := by
  sep_enter ⟨buf, tw, W, i⟩
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hend : 1 + i * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
    rw [h]; exact bkNode_end_le_stateWords h_1
  have hbase_end : 1 + i * (W + 2 * tw + 6) + 1 + (W + 1) ≤ buf.length := by
    unfold bkNodeWords at hend; wr_omega
  sep_step; subst hstride
  sep_step; subst hbase
  sep_step
  sep_for (fun k =>
    ⟨[pq, tw, W, i, W + 2 * tw + 6, 1 + i * (W + 2 * tw + 6) + 1,
      ((buf.drop (1 + i * (W + 2 * tw + 6) + 1)).take k).sum, k],
     k ≤ W + 1,
     18 * (W + 1 - k) + 4,
     [Assn.list pq buf]⟩)
  · have hsum_next := sum_take_succ_slice (buf := buf) (base := 1 + i * (W + 2 * tw + 6) + 1) hhi hbase_end
    have hsum_le := sum_take_le_slice (buf := buf) (base := 1 + i * (W + 2 * tw + 6) + 1) (n := W + 1) (k := k + 1) (by wr_omega)
    have hidx_eq : i * (W + 2 * tw + 6) + k + 2 = 1 + i * (W + 2 * tw + 6) + 1 + k := by wr_omega
    have hget_eq : buf[i * (W + 2 * tw + 6) + k + 2]'(by wr_omega) =
        buf[1 + i * (W + 2 * tw + 6) + 1 + k]'(by wr_omega) := by congr 1
    have hsum_w : ((buf.drop (1 + i * (W + 2 * tw + 6) + 1)).take k).sum +
        buf[i * (W + 2 * tw + 6) + k + 2]'(by wr_omega) < 2 ^ ws := by
      rw [hget_eq, ← hsum_next]; exact lt_of_le_of_lt hsum_le h_2
    sep_run
  · sep_run

/-- Checks `BufJoinNode bufY bufZ bufB tw W i` using `bkAlphaCard`, `copySlice`, and `inTypSums`. -/
wram_def bkJoinNode (acP copySliceP inTypP : ℕ)
    (pqY, pqZ, pqB, tw, W, i, pseqY, pseqZ, pseqB, psteps, pbounds, praw, ptmp, ptyp) {
  ac := acP(pqB, tw, W, i)
  if tw + 1 < ac { return 0 }
  bound := tw + 1 - ac
  stride := W + 2 * tw + 6
  off := 1 + i * stride + W + 2
  lY := mem[pqY + off]
  lZ := mem[pqZ + off]
  lB := mem[pqB + off]
  _r := copySliceP(pqY, off + 1, pseqY, 0, lY)
  _r := copySliceP(pqZ, off + 1, pseqZ, 0, lZ)
  _r := copySliceP(pqB, off + 1, pseqB, 0, lB)
  ok := inTypP(pseqY, lY, pseqZ, lZ, pseqB, lB, bound, psteps, pbounds, praw, ptmp, ptyp)
  return ok
}

noncomputable def bkJoinNodeSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (bufY, bufZ, bufB, tw, W, i) args =>
    let S := 2 * tw + 3
    let N := 4 * tw + 4
    ⨆ (pqY : ℕ) (pqZ : ℕ) (pqB : ℕ) (pseqY : ℕ) (pseqZ : ℕ) (pseqB : ℕ)
      (psteps : ℕ) (pbounds : ℕ) (praw : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pqY, pqZ, pqB, tw, W, i, pseqY, pseqZ, pseqB, psteps, pbounds, praw, ptmp, ptyp] ∧
        bufY.length = bkStateWords tw W ∧ bufZ.length = bkStateWords tw W ∧
        bufB.length = bkStateWords tw W ∧ i < bkMaxNodes W ∧
        bufAlphaCard bufB tw W i ≤ W + 1 ∧
        bufY.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ S ∧
        bufZ.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ S ∧
        bufB.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ S ∧
        (∀ j < bufY.getD (1 + i * bkNodeWords tw W + W + 2) 0,
          bufY.getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1) ∧
        (∀ j < bufZ.getD (1 + i * bkNodeWords tw W + W + 2) 0,
          bufZ.getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1) ∧
        bkStateWords tw W + N + 16 < 2 ^ ws⌝ *
        Assn.list pqY bufY * Assn.list pqZ bufZ * Assn.list pqB bufB *
        Assn.block pseqY S * Assn.block pseqZ S * Assn.block pseqB S *
        Assn.block psteps N * Assn.block pbounds N *
        Assn.block praw (N + 1) * Assn.block ptmp (N + 1) * Assn.block ptyp (N + 3)
  post := fun (bufY, bufZ, bufB, tw, W, i) args r =>
    let S := 2 * tw + 3
    let N := 4 * tw + 4
    ⨆ (pqY : ℕ) (pqZ : ℕ) (pqB : ℕ) (pseqY : ℕ) (pseqZ : ℕ) (pseqB : ℕ)
      (psteps : ℕ) (pbounds : ℕ) (praw : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pqY, pqZ, pqB, tw, W, i, pseqY, pseqZ, pseqB, psteps, pbounds, praw, ptmp, ptyp] ∧
        r = if BufJoinNode bufY bufZ bufB tw W i then 1 else 0⌝ *
        Assn.list pqY bufY * Assn.list pqZ bufZ * Assn.list pqB bufB *
        Assn.block pseqY S * Assn.block pseqZ S * Assn.block pseqB S *
        Assn.block psteps N * Assn.block pbounds N *
        Assn.block praw (N + 1) * Assn.block ptmp (N + 1) * Assn.block ptyp (N + 3)

theorem bkJoinNode_meets {ws : ℕ} {prog : Program} {f acP copySliceP inTypP : ℕ}
    {Tac Tcopy : ℕ → ℕ} {Tin : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkJoinNode acP copySliceP inTypP))
    (hac : Meets ws prog acP ((bkAlphaCardSpec ws).withCost fun x _ => Tac x.2.2.1))
    (hcopy : Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => Tcopy x.2.2.2.2))
    (hin : Meets ws prog inTypP ((inTypSumsSpec ws).withCost fun x _ => Tin x.1.length x.2.1.length))
    (hcopy_mono : ∀ a b, a ≤ b → Tcopy a ≤ Tcopy b)
    (hin_mono : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → Tin a1 b1 ≤ Tin a2 b2) :
    Meets ws prog f ((bkJoinNodeSpec ws).withCost fun (_, _, _, tw, W, _) _ =>
      Tac W + 3 * Tcopy (2 * tw + 3) + Tin (2 * tw + 3) (2 * tw + 3) + 140) := by
  sep_enter ⟨bufY, bufZ, bufB, tw, W, i⟩ with hlenY hlenZ hlenB hiM hac_le hlY_le hlZ_le hlB_le hbY hbZ hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hac_w : bufAlphaCard bufB tw W i < 2 ^ ws := by
    have h1 : W + 1 ≤ bkNodeWords tw W := by unfold bkNodeWords; wr_omega
    wr_omega
  have hendY : 1 + i * bkNodeWords tw W + bkNodeWords tw W ≤ bufY.length := by rw [hlenY]; exact bkNode_end_le_stateWords hiM
  have hendZ : 1 + i * bkNodeWords tw W + bkNodeWords tw W ≤ bufZ.length := by rw [hlenZ]; exact bkNode_end_le_stateWords hiM
  have hendB : 1 + i * bkNodeWords tw W + bkNodeWords tw W ≤ bufB.length := by rw [hlenB]; exact bkNode_end_le_stateWords hiM
  have hoff_ltY : 1 + i * (W + 2 * tw + 6) + W + 2 < bufY.length := by unfold bkNodeWords at hendY; wr_omega
  have hoff_ltZ : 1 + i * (W + 2 * tw + 6) + W + 2 < bufZ.length := by unfold bkNodeWords at hendZ; wr_omega
  have hoff_ltB : 1 + i * (W + 2 * tw + 6) + W + 2 < bufB.length := by unfold bkNodeWords at hendB; wr_omega
  sep_step
  sep_step
  · have hnot : ¬ BufJoinNode bufY bufZ bufB tw W i := fun hn => by
      have := hn.1; wr_omega
    sep_run
  · have hac_le_tw : bufAlphaCard bufB tw W i ≤ tw + 1 := by wr_omega
    sep_step -- skip
    sep_step; subst hbound
    sep_step; subst hstride
    sep_step; subst hoff
    sep_step; sep_step; sep_step
    have hlY_getD : lY = bufY.getD (1 + i * bkNodeWords tw W + W + 2) 0 := by
      rw [hlY, ← List.getD_eq_getElem]; congr 1
    have hlZ_getD : lZ = bufZ.getD (1 + i * bkNodeWords tw W + W + 2) 0 := by
      rw [hlZ, ← List.getD_eq_getElem]; congr 1
    have hlB_getD : lB = bufB.getD (1 + i * bkNodeWords tw W + W + 2) 0 := by
      rw [hlB, ← List.getD_eq_getElem]; congr 1
    have hlY_le' : lY ≤ 2 * tw + 3 := by rw [hlY_getD]; exact hlY_le
    have hlZ_le' : lZ ≤ 2 * tw + 3 := by rw [hlZ_getD]; exact hlZ_le
    have hlB_le' : lB ≤ 2 * tw + 3 := by rw [hlB_getD]; exact hlB_le
    have hsY_end : 1 + i * (W + 2 * tw + 6) + W + 2 + 1 + lY ≤ bufY.length := by unfold bkNodeWords at hendY; wr_omega
    have hsZ_end : 1 + i * (W + 2 * tw + 6) + W + 2 + 1 + lZ ≤ bufZ.length := by unfold bkNodeWords at hendZ; wr_omega
    have hsB_end : 1 + i * (W + 2 * tw + 6) + W + 2 + 1 + lB ≤ bufB.length := by unfold bkNodeWords at hendB; wr_omega
    sep_apply (block_split_list (p := pseqY) hlY_le')
    sep_apply (block_split_list (p := pseqZ) hlZ_le')
    sep_apply (block_split_list (p := pseqB) hlB_le')
    sep_step
    rw [copySlice_zero_eq h]
    sep_step
    rw [copySlice_zero_eq h_1]
    sep_step
    rw [copySlice_zero_eq h_2]
    wr_set sY := (bufY.drop (1 + i * (W + 2 * tw + 6) + W + 2 + 1)).take lY
    wr_set sZ := (bufZ.drop (1 + i * (W + 2 * tw + 6) + W + 2 + 1)).take lZ
    wr_set sB := (bufB.drop (1 + i * (W + 2 * tw + 6) + W + 2 + 1)).take lB
    have hsY_len : sY.length = lY := by rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by wr_omega)
    have hsZ_len : sZ.length = lZ := by rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by wr_omega)
    have hsB_len : sB.length = lB := by rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by wr_omega)
    have hnSteps_le : sY.length + sZ.length - 2 ≤ 4 * tw + 4 := by wr_omega
    have hnSteps1_le : sY.length + sZ.length - 2 + 1 ≤ 4 * tw + 4 + 1 := by wr_omega
    have hnSteps3_le : sY.length + sZ.length - 2 + 3 ≤ 4 * tw + 4 + 3 := by wr_omega
    have hsum_w : ∀ x ∈ sY, ∀ y ∈ sZ, x + y < 2 ^ ws := by
      intro x hx y hy
      obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨jy, hjy, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0]
      rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0]
      have hx_eq : 1 + i * (W + 2 * tw + 6) + W + 2 + 1 + jx = 1 + i * bkNodeWords tw W + W + 3 + jx := by
        unfold bkNodeWords; wr_omega
      have hy_eq : 1 + i * (W + 2 * tw + 6) + W + 2 + 1 + jy = 1 + i * bkNodeWords tw W + W + 3 + jy := by
        unfold bkNodeWords; wr_omega
      rw [hx_eq, hy_eq]
      have hx_le := hbY jx (by rw [← hlY_getD]; wr_omega)
      have hy_le := hbZ jy (by rw [← hlZ_getD]; wr_omega)
      wr_omega
    sep_apply (show Assn.block psteps (4 * tw + 4) =
      Assn.block psteps (sY.length + sZ.length - 2) *
        Assn.block (psteps + (sY.length + sZ.length - 2)) (4 * tw + 4 - (sY.length + sZ.length - 2)) from by
      conv_lhs => rw [show 4 * tw + 4 = (sY.length + sZ.length - 2) + (4 * tw + 4 - (sY.length + sZ.length - 2)) by wr_omega, Assn.block_add])
    sep_apply (show Assn.block pbounds (4 * tw + 4) =
      Assn.block pbounds (sY.length + sZ.length - 2) *
        Assn.block (pbounds + (sY.length + sZ.length - 2)) (4 * tw + 4 - (sY.length + sZ.length - 2)) from by
      conv_lhs => rw [show 4 * tw + 4 = (sY.length + sZ.length - 2) + (4 * tw + 4 - (sY.length + sZ.length - 2)) by wr_omega, Assn.block_add])
    sep_apply (show Assn.block praw (4 * tw + 4 + 1) =
      Assn.block praw (sY.length + sZ.length - 2 + 1) *
        Assn.block (praw + (sY.length + sZ.length - 2 + 1)) (4 * tw + 4 + 1 - (sY.length + sZ.length - 2 + 1)) from by
      conv_lhs => rw [show 4 * tw + 4 + 1 = (sY.length + sZ.length - 2 + 1) + (4 * tw + 4 + 1 - (sY.length + sZ.length - 2 + 1)) by wr_omega, Assn.block_add])
    sep_apply (show Assn.block ptmp (4 * tw + 4 + 1) =
      Assn.block ptmp (sY.length + sZ.length - 2 + 1) *
        Assn.block (ptmp + (sY.length + sZ.length - 2 + 1)) (4 * tw + 4 + 1 - (sY.length + sZ.length - 2 + 1)) from by
      conv_lhs => rw [show 4 * tw + 4 + 1 = (sY.length + sZ.length - 2 + 1) + (4 * tw + 4 + 1 - (sY.length + sZ.length - 2 + 1)) by wr_omega, Assn.block_add])
    sep_apply (show Assn.block ptyp (4 * tw + 4 + 3) =
      Assn.block ptyp (sY.length + sZ.length - 2 + 3) *
        Assn.block (ptyp + (sY.length + sZ.length - 2 + 3)) (4 * tw + 4 + 3 - (sY.length + sZ.length - 2 + 3)) from by
      conv_lhs => rw [show 4 * tw + 4 + 3 = (sY.length + sZ.length - 2 + 3) + (4 * tw + 4 + 3 - (sY.length + sZ.length - 2 + 3)) by wr_omega, Assn.block_add])
    have hcY := hcopy_mono _ _ hlY_le'
    have hcZ := hcopy_mono _ _ hlZ_le'
    have hcB := hcopy_mono _ _ hlB_le'
    have hin_le := hin_mono _ _ _ _ (hsY_len ▸ hlY_le') (hsZ_len ▸ hlZ_le')
    sep_step
    sep_apply (list_block_le_block hsY_len hlY_le')
    sep_apply (list_block_le_block hsZ_len hlZ_le')
    sep_apply (list_block_le_block hsB_len hlB_le')
    sep_apply (block_merge_le (p := psteps) hnSteps_le)
    sep_apply (block_merge_le (p := pbounds) hnSteps_le)
    sep_apply (block_merge_le (p := praw) hnSteps1_le)
    sep_apply (block_merge_le (p := ptmp) hnSteps1_le)
    sep_apply (block_merge_le (p := ptyp) hnSteps3_le)
    sep_run
    have hiff : BufJoinNode bufY bufZ bufB tw W i ↔ sB ∈ typicalSums sY sZ (tw + 1 - bufAlphaCard bufB tw W i) := by
      unfold BufJoinNode
      have hadd : 1 + i * bkNodeWords tw W + W + 3 = 1 + i * (W + 2 * tw + 6) + W + 2 + 1 := by
        unfold bkNodeWords; wr_omega
      simp only [hac_le_tw, true_and, ← hlY_getD, ← hlZ_getD, ← hlB_getD, hadd]
      rfl
    rw [hok]
    by_cases hm : sB ∈ typicalSums sY sZ (tw + 1 - bufAlphaCard bufB tw W i)
    · rw [ite_eq_left hm, ite_eq_left (hiff.mpr hm)]
    · rw [ite_eq_right hm, ite_eq_right (mt hiff.mp hm)]

/-- Checks `BufJoinSame bufY bufZ bufB tw W` using `bkSameTrunk` and `bkJoinNode`. -/
wram_def bkJoinSame (sameTrunkP joinNodeP : ℕ)
    (pqY, pqZ, pqB, tw, W, pseqY, pseqZ, pseqB, psteps, pbounds, praw, ptmp, ptyp) {
  ok := sameTrunkP(pqY, pqB, tw, W)
  if ok == 0 { return 0 }
  ok := sameTrunkP(pqZ, pqB, tw, W)
  if ok == 0 { return 0 }
  m := mem[pqB]
  for i in 0 .. m {
    ok := joinNodeP(pqY, pqZ, pqB, tw, W, i, pseqY, pseqZ, pseqB, psteps, pbounds, praw, ptmp, ptyp)
    if ok == 0 { return 0 }
  }
  return 1
}

noncomputable def bkJoinSameSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (bufY, bufZ, bufB, tw, W) args =>
    let S := 2 * tw + 3
    let N := 4 * tw + 4
    ⨆ (pqY : ℕ) (pqZ : ℕ) (pqB : ℕ) (pseqY : ℕ) (pseqZ : ℕ) (pseqB : ℕ)
      (psteps : ℕ) (pbounds : ℕ) (praw : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pqY, pqZ, pqB, tw, W, pseqY, pseqZ, pseqB, psteps, pbounds, praw, ptmp, ptyp] ∧
        bufY.length = bkStateWords tw W ∧ bufZ.length = bkStateWords tw W ∧
        bufB.length = bkStateWords tw W ∧
        bufY.getD 0 0 ≤ bkMaxNodes W ∧ bufZ.getD 0 0 ≤ bkMaxNodes W ∧ bufB.getD 0 0 ≤ bkMaxNodes W ∧
        (∀ i < bufB.getD 0 0, bufAlphaCard bufB tw W i ≤ W + 1) ∧
        (∀ i < bufY.getD 0 0, bufY.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ S ∧
          ∀ j < bufY.getD (1 + i * bkNodeWords tw W + W + 2) 0,
            bufY.getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1) ∧
        (∀ i < bufZ.getD 0 0, bufZ.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ S ∧
          ∀ j < bufZ.getD (1 + i * bkNodeWords tw W + W + 2) 0,
            bufZ.getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1) ∧
        (∀ i < bufB.getD 0 0, bufB.getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ S) ∧
        bkStateWords tw W + N + 16 < 2 ^ ws⌝ *
        Assn.list pqY bufY * Assn.list pqZ bufZ * Assn.list pqB bufB *
        Assn.block pseqY S * Assn.block pseqZ S * Assn.block pseqB S *
        Assn.block psteps N * Assn.block pbounds N *
        Assn.block praw (N + 1) * Assn.block ptmp (N + 1) * Assn.block ptyp (N + 3)
  post := fun (bufY, bufZ, bufB, tw, W) args r =>
    let S := 2 * tw + 3
    let N := 4 * tw + 4
    ⨆ (pqY : ℕ) (pqZ : ℕ) (pqB : ℕ) (pseqY : ℕ) (pseqZ : ℕ) (pseqB : ℕ)
      (psteps : ℕ) (pbounds : ℕ) (praw : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pqY, pqZ, pqB, tw, W, pseqY, pseqZ, pseqB, psteps, pbounds, praw, ptmp, ptyp] ∧
        r = if BufJoinSame bufY bufZ bufB tw W then 1 else 0⌝ *
        Assn.list pqY bufY * Assn.list pqZ bufZ * Assn.list pqB bufB *
        Assn.block pseqY S * Assn.block pseqZ S * Assn.block pseqB S *
        Assn.block psteps N * Assn.block pbounds N *
        Assn.block praw (N + 1) * Assn.block ptmp (N + 1) * Assn.block ptyp (N + 3)

theorem bkJoinSame_meets {ws : ℕ} {prog : Program} {f sameTrunkP joinNodeP : ℕ}
    {Tst : ℕ → ℕ → ℕ} {Tjn : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkJoinSame sameTrunkP joinNodeP))
    (hst : Meets ws prog sameTrunkP ((bkSameTrunkSpec ws).withCost fun x _ => Tst (x.1.getD 0 0) x.2.2.2))
    (hjn : Meets ws prog joinNodeP ((bkJoinNodeSpec ws).withCost fun x _ => Tjn x.2.2.2.1 x.2.2.2.2.1)) :
    Meets ws prog f ((bkJoinSameSpec ws).withCost fun (bufY, bufZ, bufB, tw, W) _ =>
      Tst (bufY.getD 0 0) W + Tst (bufZ.getD 0 0) W + bufB.getD 0 0 * (Tjn tw W + 38) + 55) := by
  sep_enter ⟨bufY, bufZ, bufB, tw, W⟩ with hlenY hlenZ hlenB hmY hmZ hmB hac hY hZ hB hws
  sep_words
  have hlenB_pos : 0 < bufB.length := by rw [hlenB]; unfold bkStateWords; wr_omega
  have hgetB : bufB[0]'hlenB_pos = bufB.getD 0 0 := (List.getD_eq_getElem _ _ hlenB_pos).symm
  sep_step
  sep_step
  · rw [hok] at hcond
    have hno : ¬ BufSameTrunk bufY bufB tw W := fun hs => by simp [hs] at hcond
    have hnot : ¬ BufJoinSame bufY bufZ bufB tw W := fun hj => hno hj.1
    sep_run
  · rw [hok] at hcond
    have hstY : BufSameTrunk bufY bufB tw W := by
      by_contra hno; rw [ite_eq_right hno] at hcond; exact hcond rfl
    sep_step -- skip
    sep_step
    sep_step
    · rw [hok] at hcond_1
      have hno : ¬ BufSameTrunk bufZ bufB tw W := fun hs => by simp [hs] at hcond_1
      have hnot : ¬ BufJoinSame bufY bufZ bufB tw W := fun hj => hno hj.2.1
      sep_run
    · rw [hok] at hcond_1
      have hstZ : BufSameTrunk bufZ bufB tw W := by
        by_contra hno; rw [ite_eq_right hno] at hcond_1; exact hcond_1 rfl
      sep_step -- skip
      sep_step
      sep_for (fun i (ok0 : ℕ) =>
        ⟨[pqY, pqZ, pqB, tw, W, pseqY, pseqZ, pseqB, psteps, pbounds, praw, ptmp, ptyp, ok0,
          bufB[0]'hlenB_pos, i],
         i ≤ bufB.getD 0 0 ∧ ∀ j < i, BufJoinNode bufY bufZ bufB tw W j,
         (bufB.getD 0 0 - i) * (Tjn tw W + 24) + 4,
         [Assn.list pqY bufY, Assn.list pqZ bufZ, Assn.list pqB bufB,
          Assn.block pseqY (2 * tw + 3), Assn.block pseqZ (2 * tw + 3), Assn.block pseqB (2 * tw + 3),
          Assn.block psteps (4 * tw + 4), Assn.block pbounds (4 * tw + 4),
          Assn.block praw (4 * tw + 4 + 1), Assn.block ptmp (4 * tw + 4 + 1),
          Assn.block ptyp (4 * tw + 4 + 3)]⟩) with ok0
      · have hhi' : i < bufB.getD 0 0 := hgetB ▸ hhi
        have hiM : i < bkMaxNodes W := by wr_omega
        have hiY : i < bufY.getD 0 0 := by have := hstY.1; wr_omega
        have hiZ : i < bufZ.getD 0 0 := by have := hstZ.1; wr_omega
        have hmul_c : (bufB.getD 0 0 - i) * (Tjn tw W + 24) =
            (Tjn tw W + 24) + (bufB.getD 0 0 - (i + 1)) * (Tjn tw W + 24) := by
          conv_lhs => rw [show bufB.getD 0 0 - i = 1 + (bufB.getD 0 0 - (i + 1)) by wr_omega]
          rw [Nat.add_mul, Nat.one_mul]
        have hac_i := hac i hhi'
        have hY_i1 := (hY i hiY).1
        have hY_i2 := (hY i hiY).2
        have hZ_i1 := (hZ i hiZ).1
        have hZ_i2 := (hZ i hiZ).2
        have hB_i := hB i hhi'
        sep_step
        sep_step
        · rw [hok] at hcond_2
          have hno : ¬ BufJoinNode bufY bufZ bufB tw W i := fun hj => by simp [hj] at hcond_2
          have hnot : ¬ BufJoinSame bufY bufZ bufB tw W := fun hj => hno (hj.2.2 i hhi')
          sep_run
          have h1 : (1 : ℤ) ≤ (bufB.getD 0 0 : ℤ) - (i : ℤ) := by wr_omega
          have h2 : (0 : ℤ) ≤ (Tjn tw W : ℤ) + 24 := by positivity
          have hmul_z := Int.mul_le_mul_of_nonneg_right h1 h2
          wr_linarith only [hmul_z]
        · rw [hok] at hcond_2
          have hok_i : BufJoinNode bufY bufZ bufB tw W i := by
            by_contra hno; rw [ite_eq_right hno] at hcond_2; exact hcond_2 rfl
          sep_run
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hinv_1 j hlt
          · exact hok_i
      · have hok_all : BufJoinSame bufY bufZ bufB tw W := ⟨hstY, hstZ, fun j hj => hinv_1 j (hgetB ▸ hj)⟩
        sep_run

end WramBKJoin

/-! ## Section 4: State Validity Check (`bkCheckNodeAlpha`, `bkCheckNodeSeq`, `bkCheckValidNode`,
`bkCheckValidBnd`, `bkCheckValid`) -/

section WramBKValid

/-- Checks `alpha` entries of node `i`: every entry `≤ 1` and `k ≥ b → 0`. Returns `ac + 1` on
success or `0` on failure. -/
wram_def bkCheckNodeAlpha (pq, tw, W, b, i) {
  stride := W + 2 * tw + 6
  base := 1 + i * stride + 1
  ac := 0
  for k in 0 .. W + 1 {
    v := mem[pq + base + k]
    if 1 < v { return 0 }
    if b < k + 1 {
      if 0 < v { return 0 }
    }
    ac := ac + v
  }
  return ac + 1
}

def BufNodeAlphaOk (buf : List ℕ) (tw W b i : ℕ) : Prop :=
  (∀ k < W + 1, buf.getD (1 + i * bkNodeWords tw W + 1 + k) 0 ≤ 1) ∧
  (∀ k < W + 1, b ≤ k → buf.getD (1 + i * bkNodeWords tw W + 1 + k) 0 = 0)

noncomputable def bkCheckNodeAlphaSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, tw, W, b, i) args =>
    ⨆ pq : ℕ,
      ⌜args = [pq, tw, W, b, i] ∧ buf.length = bkStateWords tw W ∧ i < bkMaxNodes W ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf
  post := fun (buf, tw, W, b, i) args r =>
    ⨆ pq : ℕ,
      ⌜args = [pq, tw, W, b, i] ∧
        r = if BufNodeAlphaOk buf tw W b i then bufAlphaCard buf tw W i + 1 else 0⌝ *
        Assn.list pq buf

theorem bkCheckNodeAlpha_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkCheckNodeAlpha) :
    Meets ws prog f ((bkCheckNodeAlphaSpec ws).withCost fun (_, _, W, _, _) _ => 55 * (W + 1) + 45) := by
  sep_enter ⟨buf, tw, W, b, i⟩ with hlen hiM hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hend : 1 + i * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by rw [hlen]; exact bkNode_end_le_stateWords hiM
  have hbase_end : 1 + i * (W + 2 * tw + 6) + 1 + (W + 1) ≤ buf.length := by unfold bkNodeWords at hend; wr_omega
  have hW2_lt : W + 2 < 2 ^ ws := by unfold bkNodeWords at hstride_lt; wr_omega
  sep_step; subst hstride
  sep_step; subst hbase
  sep_step
  sep_for (fun k (v0 : ℕ) =>
    ⟨[pq, tw, W, b, i, W + 2 * tw + 6, 1 + i * (W + 2 * tw + 6) + 1,
      ((buf.drop (1 + i * (W + 2 * tw + 6) + 1)).take k).sum, k, v0],
     k ≤ W + 1 ∧ ((buf.drop (1 + i * (W + 2 * tw + 6) + 1)).take k).sum ≤ k ∧
     (∀ j < k, buf.getD (1 + i * bkNodeWords tw W + 1 + j) 0 ≤ 1) ∧
     (∀ j < k, b ≤ j → buf.getD (1 + i * bkNodeWords tw W + 1 + j) 0 = 0),
     38 * (W + 1 - k) + 8,
     [Assn.list pq buf]⟩) with v0
  · have hidx : 1 + i * (W + 2 * tw + 6) + 1 + k < buf.length := by wr_omega
    have hsum_next := sum_take_succ_slice (buf := buf) (base := 1 + i * (W + 2 * tw + 6) + 1) hhi hbase_end
    sep_step
    have hv_eq : v = buf[1 + i * (W + 2 * tw + 6) + 1 + k]'hidx := by rw [hv]; congr 1; wr_omega
    have hv_getD : v = buf.getD (1 + i * bkNodeWords tw W + 1 + k) 0 := by
      rw [hv_eq, ← List.getD_eq_getElem]; rfl
    sep_step
    · have hnot : ¬ BufNodeAlphaOk buf tw W b i := fun hok => by
        have := hok.1 k hhi; rw [← hv_getD] at this; wr_omega
      sep_run
    · have hv1 : v ≤ 1 := by wr_omega
      sep_step -- skip
      sep_step
      · sep_step
        · have hnot : ¬ BufNodeAlphaOk buf tw W b i := fun hok => by
            have := hok.2 k hhi (by wr_omega); rw [← hv_getD] at this; wr_omega
          sep_run
        · sep_run
          · intro j hj
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · exact hinv_2 j hlt
            · rw [← hv_getD]; exact hv1
          · intro j hj hbj
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · exact hinv_3 j hlt hbj
            · rw [← hv_getD]; wr_omega
      · sep_run
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hinv_2 j hlt
        · rw [← hv_getD]; exact hv1
  · have hok : BufNodeAlphaOk buf tw W b i := ⟨hinv_2, hinv_3⟩
    sep_run
    rw [ite_eq_left hok]; rfl

/-- Checks sequence entry bounds (`j < slen → ac + x ≤ tw + 1`) and zero padding (`j ≥ slen → x = 0`). -/
wram_def bkCheckNodeSeq (pq, tw, W, i, ac, slen) {
  stride := W + 2 * tw + 6
  base := 1 + i * stride + W + 3
  for j in 0 .. 2 * tw + 3 {
    x := mem[pq + base + j]
    if j < slen {
      if tw + 1 < x { return 0 }
      if tw + 1 < ac + x { return 0 }
    } else {
      if 0 < x { return 0 }
    }
  }
  return 1
}

def BufNodeSeqOk (buf : List ℕ) (tw W i ac slen : ℕ) : Prop :=
  (∀ j < 2 * tw + 3, j < slen → ac + buf.getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1) ∧
  (∀ j < 2 * tw + 3, slen ≤ j → buf.getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 = 0)

noncomputable def bkCheckNodeSeqSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, tw, W, i, ac, slen) args =>
    ⨆ pq : ℕ,
      ⌜args = [pq, tw, W, i, ac, slen] ∧ buf.length = bkStateWords tw W ∧ i < bkMaxNodes W ∧
        ac ≤ W + 1 ∧ bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf
  post := fun (buf, tw, W, i, ac, slen) args r =>
    ⨆ pq : ℕ,
      ⌜args = [pq, tw, W, i, ac, slen] ∧
        r = if BufNodeSeqOk buf tw W i ac slen then 1 else 0⌝ *
        Assn.list pq buf

theorem bkCheckNodeSeq_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkCheckNodeSeq) :
    Meets ws prog f ((bkCheckNodeSeqSpec ws).withCost fun (_, tw, _, _, _, _) _ => 55 * (2 * tw + 3) + 45) := by
  sep_enter ⟨buf, tw, W, i, ac, slen⟩ with hlen hiM hac hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hend : 1 + i * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by rw [hlen]; exact bkNode_end_le_stateWords hiM
  have hbase_end : 1 + i * (W + 2 * tw + 6) + W + 3 + (2 * tw + 3) ≤ buf.length := by unfold bkNodeWords at hend; wr_omega
  sep_step; subst hstride
  sep_step; subst hbase
  sep_for (fun j (x0 : ℕ) =>
    ⟨[pq, tw, W, i, ac, slen, W + 2 * tw + 6, 1 + i * (W + 2 * tw + 6) + W + 3, j, x0],
     j ≤ 2 * tw + 3 ∧
     (∀ t < j, t < slen → ac + buf.getD (1 + i * bkNodeWords tw W + W + 3 + t) 0 ≤ tw + 1) ∧
     (∀ t < j, slen ≤ t → buf.getD (1 + i * bkNodeWords tw W + W + 3 + t) 0 = 0),
     36 * (2 * tw + 3 - j) + 4,
     [Assn.list pq buf]⟩) with x0
  · have hidx : 1 + i * (W + 2 * tw + 6) + W + 3 + j < buf.length := by wr_omega
    sep_step
    have hx_getD : x = buf.getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 := by
      rw [hx, ← List.getD_eq_getElem]; congr 1; unfold bkNodeWords; wr_omega
    sep_step
    · -- `j < slen`
      sep_step
      · have hnot : ¬ BufNodeSeqOk buf tw W i ac slen := fun hok => by
          have := hok.1 j hhi hcond; rw [← hx_getD] at this; wr_omega
        sep_run
      · have hac_x_w : ac + x < 2 ^ ws := by
          unfold bkNodeWords at hstride_lt; wr_omega
        sep_step -- skip
        sep_step
        · have hnot : ¬ BufNodeSeqOk buf tw W i ac slen := fun hok => by
            have := hok.1 j hhi hcond; rw [← hx_getD] at this; wr_omega
          sep_run
        · sep_run
          intro t ht hts
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
          · exact hinv_1 t hlt hts
          · rw [← hx_getD]; wr_omega
    · -- `slen ≤ j`
      sep_step
      · have hnot : ¬ BufNodeSeqOk buf tw W i ac slen := fun hok => by
          have := hok.2 j hhi (by wr_omega); rw [← hx_getD] at this; wr_omega
        sep_run
      · sep_run
        · intro t ht hts
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
          · exact hinv_1 t hlt hts
          · wr_omega
        · intro t ht hst
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
          · exact hinv_2 t hlt hst
          · rw [← hx_getD]; wr_omega
  · have hok : BufNodeSeqOk buf tw W i ac slen := ⟨hinv_1, hinv_2⟩
    sep_run

/-- Checks `BufValidNode buf tw W b i`: alpha flags, sequence bounds/padding, and `typicalSeq s = s`. -/
wram_def bkCheckValidNode (alphaP seqP copySliceP typSeqP eqP : ℕ)
    (pq, tw, W, b, i, pseq, ptmp, ptyp) {
  ac1 := alphaP(pq, tw, W, b, i)
  if ac1 == 0 { return 0 }
  ac := ac1 - 1
  stride := W + 2 * tw + 6
  off := 1 + i * stride + W + 2
  slen := mem[pq + off]
  if slen == 0 { return 0 }
  if 2 * tw + 3 < slen { return 0 }
  ok := seqP(pq, tw, W, i, ac, slen)
  if ok == 0 { return 0 }
  _r := copySliceP(pq, off + 1, pseq, 0, slen)
  m := typSeqP(pseq, slen, ptmp, ptyp)
  if m == slen {
    ok := eqP(pseq, ptyp, slen)
    return ok
  } else {
    return 0
  }
}

noncomputable def bkCheckValidNodeSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, tw, W, b, i) args =>
    let S := 2 * tw + 3
    ⨆ (pq : ℕ) (pseq : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pq, tw, W, b, i, pseq, ptmp, ptyp] ∧ buf.length = bkStateWords tw W ∧
        i < bkMaxNodes W ∧ bkStateWords tw W + S + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.block pseq S * Assn.block ptmp S * Assn.block ptyp (S + 2)
  post := fun (buf, tw, W, b, i) args r =>
    let S := 2 * tw + 3
    ⨆ (pq : ℕ) (pseq : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pq, tw, W, b, i, pseq, ptmp, ptyp] ∧
        r = if BufValidNode buf tw W b i then 1 else 0⌝ *
        Assn.list pq buf * Assn.block pseq S * Assn.block ptmp S * Assn.block ptyp (S + 2)

private lemma bufAlphaCard_le_of_alphaOk {buf : List ℕ} {tw W b i : ℕ}
    (hlen : buf.length = bkStateWords tw W) (hiM : i < bkMaxNodes W)
    (hok : BufNodeAlphaOk buf tw W b i) : bufAlphaCard buf tw W i ≤ W + 1 := by
  unfold bufAlphaCard
  have hend := bkNode_end_le_stateWords (tw := tw) (W := W) hiM
  have hbase_end : 1 + i * bkNodeWords tw W + 1 + (W + 1) ≤ buf.length := by
    rw [hlen]; unfold bkNodeWords at hend ⊢; wr_omega
  suffices ∀ k ≤ W + 1, ((buf.drop (1 + i * bkNodeWords tw W + 1)).take k).sum ≤ k from this _ le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [sum_take_succ_slice (by wr_omega) hbase_end]
    have h1 := hok.1 k' (by wr_omega)
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1
    have := ih (by wr_omega); wr_omega

theorem bkCheckValidNode_meets {ws : ℕ} {prog : Program} {f alphaP seqP copySliceP typSeqP eqP : ℕ}
    {Tal Tsq Tcopy Ttyp Teq : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckValidNode alphaP seqP copySliceP typSeqP eqP))
    (hal : Meets ws prog alphaP ((bkCheckNodeAlphaSpec ws).withCost fun x _ => Tal x.2.2.1))
    (hsq : Meets ws prog seqP ((bkCheckNodeSeqSpec ws).withCost fun x _ => Tsq x.2.1))
    (hcopy : Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => Tcopy x.2.2.2.2))
    (htyp : Meets ws prog typSeqP ((typSeqSpec ws).withCost fun x _ => Ttyp x.1.length))
    (heq : Meets ws prog eqP ((equalSpec ws).withCost fun x _ => Teq x.1.length))
    (hcopy_mono : ∀ a b, a ≤ b → Tcopy a ≤ Tcopy b)
    (htyp_mono : ∀ a b, a ≤ b → Ttyp a ≤ Ttyp b)
    (heq_mono : ∀ a b, a ≤ b → Teq a ≤ Teq b) :
    Meets ws prog f ((bkCheckValidNodeSpec ws).withCost fun (_, tw, W, _, _) _ =>
      Tal W + Tsq tw + Tcopy (2 * tw + 3) + Ttyp (2 * tw + 3) + Teq (2 * tw + 3) + 120) := by
  sep_enter ⟨buf, tw, W, b, i⟩ with hlen hiM hws
  sep_words
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hend : 1 + i * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by rw [hlen]; exact bkNode_end_le_stateWords hiM
  have hoff_lt : 1 + i * (W + 2 * tw + 6) + W + 2 < buf.length := by unfold bkNodeWords at hend; wr_omega
  sep_step
  sep_step
  · rw [hac1] at hcond
    have hno : ¬ BufNodeAlphaOk buf tw W b i := fun hok => by simp [hok] at hcond
    have hnot : ¬ BufValidNode buf tw W b i := fun hv => hno ⟨hv.1, hv.2.1⟩
    sep_run
  · rw [hac1] at hcond
    have hal_ok : BufNodeAlphaOk buf tw W b i := by
      by_contra hno; rw [ite_eq_right hno] at hcond; exact hcond rfl
    have hac_eq : ac1 - 1 = bufAlphaCard buf tw W i := by rw [hac1, ite_eq_left hal_ok]; wr_omega
    have hac_le : bufAlphaCard buf tw W i ≤ W + 1 := bufAlphaCard_le_of_alphaOk hlen hiM hal_ok
    sep_step -- skip
    sep_step; rw [hac_eq]
    sep_step; subst hstride
    sep_step; subst hoff
    sep_step
    have hslen_getD : slen = buf.getD (1 + i * bkNodeWords tw W + W + 2) 0 := by
      rw [hslen, ← List.getD_eq_getElem]; congr 1
    sep_step
    · have hnot : ¬ BufValidNode buf tw W b i := fun hv => by have := hv.2.2.1; rw [← hslen_getD] at this; wr_omega
      sep_run
    · sep_step -- skip
      sep_step
      · have hnot : ¬ BufValidNode buf tw W b i := fun hv => by have := hv.2.2.2.1; rw [← hslen_getD] at this; wr_omega
        sep_run
      · have hslen_pos : 1 ≤ slen := by wr_omega
        have hslen_le : slen ≤ 2 * tw + 3 := by wr_omega
        sep_step -- skip
        sep_step
        sep_step
        · rw [hok] at hcond_3
          have hno : ¬ BufNodeSeqOk buf tw W i (bufAlphaCard buf tw W i) slen := fun hs => by simp [hs] at hcond_3
          have hnot : ¬ BufValidNode buf tw W b i := fun hv =>
            hno ⟨fun j _ hjs => hv.2.2.2.2.2.1 j (by rw [← hslen_getD]; exact hjs),
              fun j hj hsj => hv.2.2.2.2.1 j hj (by rw [← hslen_getD]; exact hsj)⟩
          sep_run
        · rw [hok] at hcond_3
          have hsq_ok : BufNodeSeqOk buf tw W i (bufAlphaCard buf tw W i) slen := by
            by_contra hno; rw [ite_eq_right hno] at hcond_3; exact hcond_3 rfl
          have hs_end : 1 + i * (W + 2 * tw + 6) + W + 2 + 1 + slen ≤ buf.length := by
            unfold bkNodeWords at hend; wr_omega
          sep_apply (block_split_list (p := pseq) hslen_le)
          sep_step -- skip
          sep_step
          rw [copySlice_zero_eq h]
          wr_set s := (buf.drop (1 + i * (W + 2 * tw + 6) + W + 2 + 1)).take slen
          have hs_len : s.length = slen := by rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by wr_omega)
          have hcopy_le := hcopy_mono _ _ hslen_le
          have htyp_le := htyp_mono _ _ (hs_len ▸ hslen_le)
          have heq_le := heq_mono _ _ (hs_len ▸ hslen_le)
          sep_step
          sep_step
          · -- `(typicalSeq s).length = slen`: compare via `eqP`!
            have hts_len : (typicalSeq s).length = s.length := by wr_omega
            sep_step
            sep_apply (list_block_le_block hs_len hslen_le)
            sep_apply (list_block_le_block (m := (typicalSeq s).length) (cap := 2 * tw + 3 + 2) rfl (by wr_omega))
            sep_run
            have hiff : BufValidNode buf tw W b i ↔ s = typicalSeq s := by
              have hadd : 1 + i * bkNodeWords tw W + W + 3 = 1 + i * (W + 2 * tw + 6) + W + 2 + 1 := by
                unfold bkNodeWords; wr_omega
              unfold BufValidNode
              refine ⟨fun hv => ?_, fun heq_s =>
                ⟨hal_ok.1, hal_ok.2, hslen_getD ▸ hslen_pos, hslen_getD ▸ hslen_le,
                 fun j hj hlj => hsq_ok.2 j hj (hslen_getD ▸ hlj),
                 fun j hj => hsq_ok.1 j (by rw [← hslen_getD] at hj; wr_omega) (hslen_getD ▸ hj),
                 by rw [hadd, ← hslen_getD]; exact heq_s.symm⟩⟩
              have hfix := hv.2.2.2.2.2.2
              rw [hadd, ← hslen_getD] at hfix
              exact hfix.symm
            rw [hok]
            by_cases hs_eq : s = typicalSeq s
            · rw [ite_eq_left hs_eq, ite_eq_left (hiff.mpr hs_eq)]
            · rw [ite_eq_right hs_eq, ite_eq_right (mt hiff.mp hs_eq)]
          · -- `(typicalSeq s).length ≠ slen`: cannot be fixed point!
            have hne_s : typicalSeq s ≠ s := fun heq_s => hcond_4 (by rw [hm, heq_s, hs_len])
            have hnot : ¬ BufValidNode buf tw W b i := fun hv => hne_s (by
              have hadd : 1 + i * bkNodeWords tw W + W + 3 = 1 + i * (W + 2 * tw + 6) + W + 2 + 1 := by
                unfold bkNodeWords; wr_omega
              have hfix := hv.2.2.2.2.2.2
              rw [hadd, ← hslen_getD] at hfix; exact hfix)
            sep_apply (list_block_le_block hs_len hslen_le)
            sep_apply (list_block_le_block (m := (typicalSeq s).length) (cap := 2 * tw + 3 + 2) rfl (by wr_omega))
            sep_run

/-- Counts nodes `u < m` satisfying `BufIsTop buf tw W k u` and returns `1` iff the count is `1`. -/
wram_def bkCheckValidBnd (pq, tw, W, k) {
  m := mem[pq]
  stride := W + 2 * tw + 6
  cnt := 0
  for u in 0 .. m {
    a := mem[pq + 1 + u * stride + 1 + k]
    if a == 1 {
      p := mem[pq + 1 + u * stride]
      if p == 0 {
        cnt := cnt + 1
      } else {
        pa := mem[pq + 1 + (p - 1) * stride + 1 + k]
        if pa == 0 {
          cnt := cnt + 1
        }
      }
    }
  }
  if cnt == 1 { return 1 } else { return 0 }
}

noncomputable def bkCheckValidBndSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, tw, W, k) args =>
    ⨆ pq : ℕ,
      ⌜args = [pq, tw, W, k] ∧ buf.length = bkStateWords tw W ∧
        buf.getD 0 0 ≤ bkMaxNodes W ∧ BufParBounds buf (bkNodeWords tw W) (buf.getD 0 0) ∧
        k < W + 1 ∧ bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf
  post := fun (buf, tw, W, k) args r =>
    ⨆ pq : ℕ,
      ⌜args = [pq, tw, W, k] ∧ r = if BufValidBnd buf tw W k then 1 else 0⌝ *
        Assn.list pq buf

private lemma count_range_eq_one_iff {m : ℕ} (P : ℕ → Prop) :
    ((List.range m).filter (fun u => @decide (P u) (Classical.propDecidable _))).length = 1 ↔
      ∃! u : Fin m, P u.1 := by
  have hmem : ∀ x, x ∈ (List.range m).filter (fun u => @decide (P u) (Classical.propDecidable _)) ↔
      x < m ∧ P x := by
    intro x; simp [List.mem_filter, List.mem_range]
  have hnd := (List.nodup_range (n := m)).filter (fun u => @decide (P u) (Classical.propDecidable _))
  constructor
  · intro hlen
    obtain ⟨t, ht_eq⟩ := List.length_eq_one_iff.mp hlen
    have ht : t < m ∧ P t := (hmem t).mp (by rw [ht_eq]; exact List.mem_cons_self)
    refine ⟨⟨t, ht.1⟩, ht.2, fun ⟨u, hu⟩ hPu => ?_⟩
    have hum := (hmem u).mpr ⟨hu, hPu⟩
    rw [ht_eq, List.mem_singleton] at hum
    exact Fin.ext hum
  · rintro ⟨⟨t, ht⟩, hPt, huniq⟩
    have heq : (List.range m).filter (fun u => @decide (P u) (Classical.propDecidable _)) = [t] := by
      cases hL : (List.range m).filter (fun u => @decide (P u) (Classical.propDecidable _)) with
      | nil =>
        have hm := (hmem t).mpr ⟨ht, hPt⟩; rw [hL] at hm; cases hm
      | cons a as =>
        have ha : a < m ∧ P a := (hmem a).mp (by rw [hL]; exact List.mem_cons_self)
        have hat : a = t := congrArg Fin.val (huniq ⟨a, ha.1⟩ ha.2)
        subst hat
        cases as with
        | nil => rfl
        | cons b bs =>
          have hb : b < m ∧ P b := (hmem b).mp (by rw [hL]; simp)
          have hbt : b = a := congrArg Fin.val (huniq ⟨b, hb.1⟩ hb.2)
          rw [hL, hbt] at hnd
          simp at hnd
    rw [heq]; rfl

theorem bkCheckValidBnd_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkCheckValidBnd) :
    Meets ws prog f ((bkCheckValidBndSpec ws).withCost fun (buf, _, _, _) _ =>
      80 * buf.getD 0 0 + 50) := by
  sep_enter ⟨buf, tw, W, k⟩ with hlen hmM hpb hk hws
  sep_words
  have hlen_pos : 0 < buf.length := by rw [hlen]; unfold bkStateWords; wr_omega
  have hget0 : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem _ _ hlen_pos).symm
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hM_le : bkMaxNodes W ≤ bkStateWords tw W := bkMaxNodes_le_stateWords tw W
  sep_step; sep_step; subst hstride; sep_step
  let topCnt : ℕ → ℕ := fun u =>
    ((List.range u).filter (fun x => @decide (BufIsTop buf tw W k x) (Classical.propDecidable _))).length
  have htopCnt_le : ∀ u, topCnt u ≤ u := fun u => by
    dsimp only [topCnt]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have htopCnt_succ : ∀ u, topCnt (u + 1) = topCnt u + if BufIsTop buf tw W k u then 1 else 0 := fun u => by
    dsimp only [topCnt]
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all
  sep_for (fun u (t : ℕ × ℕ × ℕ) =>
    ⟨[pq, tw, W, k, buf[0]'hlen_pos, W + 2 * tw + 6, topCnt u, u, t.1, t.2.1, t.2.2],
     u ≤ buf.getD 0 0,
     64 * (buf.getD 0 0 - u) + 12,
     [Assn.list pq buf]⟩) with ⟨a0, p0, pa0⟩
  · have hhi' : u < buf.getD 0 0 := hget0 ▸ hhi
    have hend : 1 + u * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
      rw [hlen]; exact bkNode_end_le_stateWords (by wr_omega)
    have ha_idx : 1 + u * (W + 2 * tw + 6) + 1 + k < buf.length := by unfold bkNodeWords at hend; wr_omega
    have hp_idx : 1 + u * (W + 2 * tw + 6) < buf.length := by unfold bkNodeWords at hend; wr_omega
    have hcnt_w : topCnt u + 1 < 2 ^ ws := by have := htopCnt_le u; wr_omega
    have hsucc := htopCnt_succ u
    sep_step
    have ha_getD : a = buf.getD (1 + u * bkNodeWords tw W + 1 + k) 0 := by
      rw [ha, ← List.getD_eq_getElem]; congr 1; unfold bkNodeWords; wr_omega
    sep_step
    · -- `a = 1`
      sep_step
      have hp_getD : p = buf.getD (1 + u * bkNodeWords tw W) 0 := by
        rw [hp_1, ← List.getD_eq_getElem]; congr 1; unfold bkNodeWords; wr_omega
      sep_step
      · -- `p = 0`: `BufIsTop` holds!
        have htop : BufIsTop buf tw W k u := ⟨by rw [← ha_getD]; exact hcond, Or.inl (by rw [← hp_getD]; exact hcond_1)⟩
        have hcnt_next : topCnt (u + 1) = topCnt u + 1 := by rw [hsucc, ite_eq_left htop]
        sep_run
      · -- `p > 0`: check parent's alpha
        have hp_le : p ≤ buf.getD 0 0 := by
          rw [hp_getD]
          by_cases hu0 : u = 0
          · exfalso; rw [hu0, Nat.zero_mul, Nat.add_zero] at hp_getD; rw [hpb.2.1] at hp_getD; exact hcond_1 hp_getD
          · exact (hpb.2.2 u (by wr_omega) hhi').2
        have hendP : 1 + (p - 1) * bkNodeWords tw W + bkNodeWords tw W ≤ buf.length := by
          rw [hlen]; exact bkNode_end_le_stateWords (by wr_omega)
        have hpa_idx : 1 + (p - 1) * (W + 2 * tw + 6) + 1 + k < buf.length := by
          unfold bkNodeWords at hendP; wr_omega
        sep_step
        have hpa_getD : pa =
            buf.getD (1 + (buf.getD (1 + u * bkNodeWords tw W) 0 - 1) * bkNodeWords tw W + 1 + k) 0 := by
          rw [hpa, ← hp_getD, ← List.getD_eq_getElem]; congr 1; unfold bkNodeWords; wr_omega
        sep_step
        · have htop : BufIsTop buf tw W k u := ⟨by rw [← ha_getD]; exact hcond,
            Or.inr (by rw [← hpa_getD]; exact hcond_2)⟩
          have hcnt_next : topCnt (u + 1) = topCnt u + 1 := by rw [hsucc, ite_eq_left htop]
          sep_run
        · have hnot : ¬ BufIsTop buf tw W k u := by
            rintro ⟨_, hp0 | hpa0⟩
            · rw [← hp_getD] at hp0; exact hcond_1 hp0
            · rw [← hpa_getD] at hpa0; exact hcond_2 hpa0
          have hcnt_next : topCnt (u + 1) = topCnt u := by rw [hsucc, ite_eq_right hnot, Nat.add_zero]
          sep_run
    · -- `a ≠ 1`
      have hnot : ¬ BufIsTop buf tw W k u := fun ht => by
        have ht1 := ht.1; rw [← ha_getD] at ht1; exact hcond ht1
      have hcnt_next : topCnt (u + 1) = topCnt u := by rw [hsucc, ite_eq_right hnot, Nat.add_zero]
      sep_run
  · -- Loop exit (`u = m`): compare `topCnt m == 1`!
    have hiff : topCnt (buf.getD 0 0) = 1 ↔ BufValidBnd buf tw W k :=
      count_range_eq_one_iff (BufIsTop buf tw W k)
    sep_step
    · have hv : BufValidBnd buf tw W k := hiff.mp (hget0 ▸ hcond)
      sep_run
    · have hnv : ¬ BufValidBnd buf tw W k := fun hv => hcond (hget0.symm ▸ hiff.mpr hv)
      sep_run

/-- Full buffer validity check `bkCheckValid`: decides `BufValid buf tw W b` using `bkAncMat`,
`bkCheckValidNode`, and `bkCheckValidBnd`. -/
wram_def bkCheckValid (ancMatP validNodeP validBndP : ℕ)
    (pq, tw, W, b, panc, pseq, ptmp, ptyp) {
  if W + 1 < b { return 0 }
  m := mem[pq]
  if b == 0 {
    if m == 0 { return 1 } else { return 0 }
  }
  ok := ancMatP(pq, tw, W, panc)
  if ok == 0 { return 0 }
  for i in 0 .. m {
    ok := validNodeP(pq, tw, W, b, i, pseq, ptmp, ptyp)
    if ok == 0 { return 0 }
  }
  for k in 0 .. b {
    ok := validBndP(pq, tw, W, k)
    if ok == 0 { return 0 }
  }
  return 1
}

noncomputable def bkCheckValidSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, tw, W, b) args =>
    let S := 2 * tw + 3
    ⨆ (pq : ℕ) (panc : ℕ) (pseq : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pq, tw, W, b, panc, pseq, ptmp, ptyp] ∧ buf.length = bkStateWords tw W ∧
        bkStateWords tw W + bkMaxNodes W * bkMaxNodes W + S + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.block panc (buf.getD 0 0 * buf.getD 0 0) *
        Assn.block pseq S * Assn.block ptmp S * Assn.block ptyp (S + 2)
  post := fun (buf, tw, W, b) args r =>
    let S := 2 * tw + 3
    ⨆ (pq : ℕ) (panc : ℕ) (pseq : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [pq, tw, W, b, panc, pseq, ptmp, ptyp] ∧
        r = if BufValid buf tw W b then 1 else 0⌝ *
        Assn.list pq buf * Assn.block panc (buf.getD 0 0 * buf.getD 0 0) *
        Assn.block pseq S * Assn.block ptmp S * Assn.block ptyp (S + 2)

theorem bkCheckValid_meets {ws : ℕ} {prog : Program} {f ancMatP validNodeP validBndP : ℕ}
    {Tanc : ℕ → ℕ} {Tvn : ℕ → ℕ → ℕ} {Tvb : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckValid ancMatP validNodeP validBndP))
    (hanc : Meets ws prog ancMatP ((bkAncMatSpec ws).withCost fun x _ => Tanc (x.1.getD 0 0)))
    (hvn : Meets ws prog validNodeP ((bkCheckValidNodeSpec ws).withCost fun x _ => Tvn x.2.1 x.2.2.1))
    (hvb : Meets ws prog validBndP ((bkCheckValidBndSpec ws).withCost fun x _ => Tvb (x.1.getD 0 0))) :
    Meets ws prog f ((bkCheckValidSpec ws).withCost fun (buf, tw, W, b) _ =>
      let m := buf.getD 0 0
      Tanc m + m * (Tvn tw W + 36) + b * (Tvb m + 36) + 80) := by
  sep_enter ⟨buf, tw, W, b⟩ with hlen hws
  sep_words
  have hlen_pos : 0 < buf.length := by rw [hlen]; unfold bkStateWords; wr_omega
  have hget0 : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem _ _ hlen_pos).symm
  have hW1_lt : W + 1 < 2 ^ ws := by
    have := bkNodeWords_lt_of_stateWords (tw := tw) (W := W) (ws := ws) (by wr_omega)
    unfold bkNodeWords at this; wr_omega
  sep_step
  · have hnot : ¬ BufValid buf tw W b := fun hv => by have := hv.1; wr_omega
    sep_run
  · have hb_le : b ≤ W + 1 := by wr_omega
    sep_step -- skip
    sep_step; sep_step
    · -- `b = 0`
      sep_step
      · have hm0 : buf.getD 0 0 = 0 := hget0 ▸ hcond_2
        have hok : BufValid buf tw W b := ⟨hb_le, by simp only [hcond_1, ↓reduceIte]; exact hm0⟩
        sep_run
        rw [ite_eq_left hok]
      · have hne0 : buf.getD 0 0 ≠ 0 := by rw [← hget0]; exact hcond_2
        have hnot : ¬ BufValid buf tw W b := fun hv => by
          have := hv.2; simp only [hcond_1, ↓reduceIte] at this; exact hne0 this
        sep_run
        rw [ite_eq_right hnot]
    · -- `b ≠ 0`: call `ancMatP`, then validate nodes and boundary vertices!
      sep_step -- skip
      sep_step
      sep_step
      · rw [hok] at hcond_2
        have hno : ¬ BufIsRooted buf tw W := fun hr => by simp [hr] at hcond_2
        have hnot : ¬ BufValid buf tw W b := fun hv => by
          have := hv.2; simp only [hcond_1, ↓reduceIte] at this; exact hno this.1
        sep_run
        rw [ite_eq_right (by wr_omega : ¬ (if BufIsRooted buf tw W then 1 else 0) = 1)]
        rw [mul_comm]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
      · rw [hok] at hcond_2
        have hroot : BufIsRooted buf tw W := by
          by_contra hno; rw [ite_eq_right hno] at hcond_2; exact hcond_2 rfl
        have hanc_eq1 : (if BufIsRooted buf tw W then 1 else 0) = 1 := ite_eq_left hroot
        have hanc_len : (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) (buf.getD 0 0)
            (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0)).2.length =
            buf.getD 0 0 * buf.getD 0 0 := by
          rw [ancMatLoop_length, List.length_replicate]
        sep_apply (show (if (if BufIsRooted buf tw W then 1 else 0) = 1 then
            Assn.list panc (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) (buf.getD 0 0)
              (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0)).2
          else Assn.block panc (buf.getD 0 0 * buf.getD 0 0)) ≤
            Assn.block panc (buf.getD 0 0 * buf.getD 0 0) from by
          rw [hanc_eq1, ite_eq_left rfl]; exact Assn.list_le_block hanc_len)
        obtain ⟨hm_pos, hmM, hpb, hroot_p⟩ := hroot
        sep_step -- skip
        sep_for (fun i (ok0 : ℕ) =>
          ⟨[pq, tw, W, b, panc, pseq, ptmp, ptyp, buf[0]'hlen_pos, ok0, i, 0],
           i ≤ buf.getD 0 0 ∧ ∀ j < i, BufValidNode buf tw W b j,
           (buf.getD 0 0 - i) * (Tvn tw W + 22) + b * (Tvb (buf.getD 0 0) + 36) + 20,
           [Assn.list pq buf, Assn.block panc (buf.getD 0 0 * buf.getD 0 0),
            Assn.block pseq (2 * tw + 3), Assn.block ptmp (2 * tw + 3),
            Assn.block ptyp (2 * tw + 3 + 2)]⟩) with ok0
        · have hhi' : i < buf.getD 0 0 := hget0 ▸ hhi
          have hiM : i < bkMaxNodes W := by wr_omega
          have hmul_c : (buf.getD 0 0 - i) * (Tvn tw W + 22) =
              (Tvn tw W + 22) + (buf.getD 0 0 - (i + 1)) * (Tvn tw W + 22) := by
            conv_lhs => rw [show buf.getD 0 0 - i = 1 + (buf.getD 0 0 - (i + 1)) by wr_omega]
            rw [Nat.add_mul, Nat.one_mul]
          sep_step
          sep_step
          · rw [hok] at hcond_3
            have hno : ¬ BufValidNode buf tw W b i := fun hv => by simp [hv] at hcond_3
            have hnot : ¬ BufValid buf tw W b := fun hv => by
              have := hv.2; simp only [hcond_1, ↓reduceIte] at this; exact hno (this.2.1 i hhi')
            sep_run
            have h1 : (1 : ℤ) ≤ (buf.getD 0 0 : ℤ) - (i : ℤ) := by wr_omega
            have h2 : (0 : ℤ) ≤ (Tvn tw W : ℤ) + 22 := by positivity
            have h3 : (0 : ℤ) ≤ (b : ℤ) * ((Tvb (buf.getD 0 0) : ℤ) + 36) := by positivity
            have hmul_z := Int.mul_le_mul_of_nonneg_right h1 h2
            wr_linarith only [hmul_z, h3]
          · rw [hok] at hcond_3
            have hi_ok : BufValidNode buf tw W b i := by
              by_contra hno; rw [ite_eq_right hno] at hcond_3; exact hcond_3 rfl
            sep_run
            intro j hj
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · exact hinv_1 j hlt
            · exact hi_ok
        · -- Second loop: `for k in 0 .. b` checking `BufValidBnd`
          have hnodes_all : ∀ j < buf.getD 0 0, BufValidNode buf tw W b j :=
            fun j hj => hinv_1 j (hget0 ▸ hj)
          clear hinv hinv_1
          sep_for (fun k (ok1 : ℕ) =>
            ⟨[pq, tw, W, b, panc, pseq, ptmp, ptyp, buf[0]'hlen_pos, ok1, buf[0]'hlen_pos, k],
             k ≤ b ∧ ∀ j < k, BufValidBnd buf tw W j,
             (b - k) * (Tvb (buf.getD 0 0) + 22) + 4,
             [Assn.list pq buf, Assn.block panc (buf.getD 0 0 * buf.getD 0 0),
              Assn.block pseq (2 * tw + 3), Assn.block ptmp (2 * tw + 3),
              Assn.block ptyp (2 * tw + 3 + 2)]⟩) with ok1
          · have hkW : k < W + 1 := by wr_omega
            have hmul_c : (b - k) * (Tvb (buf.getD 0 0) + 22) =
                (Tvb (buf.getD 0 0) + 22) + (b - (k + 1)) * (Tvb (buf.getD 0 0) + 22) := by
              conv_lhs => rw [show b - k = 1 + (b - (k + 1)) by wr_omega]
              rw [Nat.add_mul, Nat.one_mul]
            sep_step
            sep_step
            · rw [hok] at hcond_3
              have hno : ¬ BufValidBnd buf tw W k := fun hv => by simp [hv] at hcond_3
              have hnot : ¬ BufValid buf tw W b := fun hv => by
                have := hv.2; simp only [hcond_1, ↓reduceIte] at this; exact hno (this.2.2 k hhi)
              sep_run
              have h1 : (1 : ℤ) ≤ (b : ℤ) - (k : ℤ) := by wr_omega
              have h2 : (0 : ℤ) ≤ (Tvb (buf.getD 0 0) : ℤ) + 22 := by positivity
              have hmul_z := Int.mul_le_mul_of_nonneg_right h1 h2
              wr_linarith only [hmul_z]
            · rw [hok] at hcond_3
              have hk_ok : BufValidBnd buf tw W k := by
                by_contra hno; rw [ite_eq_right hno] at hcond_3; exact hcond_3 rfl
              sep_run
              intro j hj
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
              · exact hinv_1 j hlt
              · exact hk_ok
          · have hok_all : BufValid buf tw W b :=
              ⟨hb_le, by simp only [hcond_1, ↓reduceIte]; exact ⟨⟨hm_pos, hmM, hpb, hroot_p⟩, hnodes_all, hinv_1⟩⟩
            sep_run
          · rw [hget0]; simp only [Nat.sub_zero]; push_cast; wr_linarith

end WramBKValid

/-! ## Section 5: Composed Deterministic Module `bkChecksMod` -/

section BKChecksModule

/-- Composed deterministic Word-RAM module providing `bkCheckPerm`, `bkCharIso`, `bkCharLe`,
`bkJoinSame`, and `bkCheckValid` (and their helpers), linking with `arrayMod`, `typSeqMod`, and
`bkCoreMod`. -/
def bkChecksMod : Module String :=
  ⟨[
    ("bkCheckBij", fun i => bkCheckBij (i "fill")),
    ("bkCheckParNode", fun _ => bkCheckParNode),
    ("bkCheckPermNode", fun i => bkCheckPermNode (i "bkCheckParNode") (i "sliceEqual") (i "copySlice") (i "extLe")),
    ("bkCheckPerm", fun i => bkCheckPerm (i "bkCheckBij") (i "bkCheckPermNode")),
    ("bkCharRel", fun i => bkCharRel (i "fill") (i "odoNext") (i "bkCheckPerm")),
    ("bkCharIso", fun i => bkCharIso (i "bkCharRel")),
    ("bkCharLe", fun i => bkCharLe (i "bkCharRel")),
    ("bkAlphaCard", fun _ => bkAlphaCard),
    ("bkJoinNode", fun i => bkJoinNode (i "bkAlphaCard") (i "copySlice") (i "inTypSums")),
    ("bkJoinSame", fun i => bkJoinSame (i "bkSameTrunk") (i "bkJoinNode")),
    ("bkCheckNodeAlpha", fun _ => bkCheckNodeAlpha),
    ("bkCheckNodeSeq", fun _ => bkCheckNodeSeq),
    ("bkCheckValidNode", fun i => bkCheckValidNode (i "bkCheckNodeAlpha") (i "bkCheckNodeSeq")
      (i "copySlice") (i "typSeq") (i "equal")),
    ("bkCheckValidBnd", fun _ => bkCheckValidBnd),
    ("bkCheckValid", fun i => bkCheckValid (i "bkAncMat") (i "bkCheckValidNode") (i "bkCheckValidBnd"))
  ]⟩

theorem bkChecksMod_noRand : bkChecksMod.NoRand := by
  wram_no_rand

end BKChecksModule

end MinorDecomp.Dyn
