module

public import MinorDecomp.Dyn.WramBKSet
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Math, Scratch Wrappers, and Cost Helpers for `WramBKTrans`

Provides the mathematical bridge for `bkAutomatonDet` transitions (`BKTransMath`),
shared scratch wrappers (`bkCheckValidWrap`, `bkJoinSameWrap`), flat-buffer load helpers,
and cost definitions used by `WramBKCheckZ`, `WramBKCheckYZ`, and `WramBKTrans`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Mathematical Bridge for `bkAutomatonDet` Transitions -/

section BKTransMath

/-- Edge set of a boundaried graph `BG` restricted to `BG.verts`. -/
noncomputable def bgEdgeFinset (BG : BoundariedGraph) : Finset (Sym2 ℕ) :=
  ((BG.verts ×ˢ BG.verts).image fun p => s(p.1, p.2)).filter fun e =>
    e.lift ⟨fun u v => BG.G.Adj u v, fun _ _ => propext (SimpleGraph.adj_comm _ _ _)⟩

lemma mem_bgEdgeFinset_iff {BG : BoundariedGraph} {u v : ℕ}
    (hu : u ∈ BG.verts) (hv : v ∈ BG.verts) :
    s(u, v) ∈ bgEdgeFinset BG ↔ BG.G.Adj u v := by
  simp only [bgEdgeFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Sym2.lift_mk]
  exact ⟨fun h => h.2, fun h => ⟨⟨(u, v), ⟨hu, hv⟩, rfl⟩, h⟩⟩

lemma bkEdgesCovered_bgEdgeFinset_iff {tw W : ℕ} {BG : BoundariedGraph} {qB : BKState tw W} :
    BKEdgesCovered BG.verts (bgEdgeFinset BG) qB ↔
      ∀ u ∈ BG.verts, ∀ v ∈ BG.verts, BG.G.Adj u v →
        ∃ i : Fin qB.1.1, u ∈ decodeBnd BG.verts (qB.2.alpha i) ∧ v ∈ decodeBnd BG.verts (qB.2.alpha i) := by
  constructor
  · intro hcov u hu v hv hadj
    exact hcov u v ((mem_bgEdgeFinset_iff hu hv).mpr hadj) hadj.ne hu hv
  · intro h u v he _ hu hv
    exact h u hu v hv ((mem_bgEdgeFinset_iff hu hv).mp he)

lemma bkState_alpha_card_le_of_isValid {tw W b : ℕ} {q : BKState tw W} (hq : q.IsValid b)
    (i : Fin q.1.1) : (q.2.alpha i).card ≤ tw + 1 := by
  by_cases hb0 : b = 0
  · have h2 := hq.2; simp only [hb0, ↓reduceDIte] at h2; have := i.2; wr_omega
  · have h2 := hq.2; simp only [hb0, ↓reduceDIte] at h2
    have hnode := h2.choose_spec.choose_spec.1 i
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hnode.2.1
    have := hnode.2.2 c hc
    wr_omega

lemma encodeBKState_join_preconds {tw W b : ℕ} {q : BKState tw W} (hq : q.IsValid b) :
    (∀ i < (encodeBKState tw W q).getD 0 0, bufAlphaCard (encodeBKState tw W q) tw W i ≤ W + 1) ∧
    (∀ i < (encodeBKState tw W q).getD 0 0,
      (encodeBKState tw W q).getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 ∧
      ∀ j < (encodeBKState tw W q).getD (1 + i * bkNodeWords tw W + W + 2) 0,
        (encodeBKState tw W q).getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 ≤ tw + 1) := by
  rw [encodeBKState_getD_zero]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [bufAlphaCard_encodeBKState q hi]
    exact le_trans (Finset.card_le_univ _) (by simp)
  · have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
    have hslen : (encodeBKState tw W q).getD (1 + i * bkNodeWords tw W + W + 2) 0 =
        (q.2.seq ⟨i, hi⟩).1.length := by
      rw [List.getD_eq_getElem _ _ (by
        rw [encodeBKState_length]
        have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM
        unfold bkNodeWords at this ⊢; wr_omega)]
      exact encodeBKState_getElem_seqLen tw W q hi
    have hlen_le : (q.2.seq ⟨i, hi⟩).1.length ≤ 2 * tw + 3 :=
      (mem_bkTypicalSeq_iff.mp (q.2.seq ⟨i, hi⟩).2).2.1
    refine ⟨by wr_omega, fun j hj => ?_⟩
    rw [hslen] at hj
    have hval : (encodeBKState tw W q).getD (1 + i * bkNodeWords tw W + W + 3 + j) 0 =
        (q.2.seq ⟨i, hi⟩).1[j]'hj := by
      rw [List.getD_eq_getElem _ _ (by
        rw [encodeBKState_length]
        have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM
        unfold bkNodeWords at this ⊢; wr_omega),
        encodeBKState_getElem_seq tw W q hi (by wr_omega), List.getD_eq_getElem _ _ hj]
    rw [hval]
    by_cases hb0 : b = 0
    · have h2 := hq.2; simp only [hb0, ↓reduceDIte] at h2; wr_omega
    · have h2 := hq.2; simp only [hb0, ↓reduceDIte] at h2
      have := (h2.choose_spec.choose_spec.1 ⟨i, hi⟩).2.2 _ (List.getElem_mem hj); wr_omega

/-- Same-trunk join predicate for `qB` and fixed `qY` (with `qY.1 = qB.1`). -/
def BKHasJoinZ {tw W : ℕ} (B Z : Finset ℕ) (S₂ : Finset (BKState tw W)) (hZ : Z ⊆ B)
    (qB qY : BKState tw W) : Prop :=
  ∃ (seqZ : Fin qB.1.1 → BKTypicalSeq tw),
    let qzB : BKState tw W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩
    ∃ (hqzB : qzB.IsValid B.card),
      BufJoinSame (encodeBKState tw W qY) (encodeBKState tw W qzB) (encodeBKState tw W qB) tw W ∧
      ∃ q₂ ∈ S₂, BKCharLe q₂ (projectChar tw W false qzB B Z hZ hqzB)

/-- Same-trunk join predicate for `qB`. -/
def BKHasJoinYZ {tw W : ℕ} (B Y Z : Finset ℕ) (S₁ S₂ : Finset (BKState tw W))
    (hY : Y ⊆ B) (hZ : Z ⊆ B) (qB : BKState tw W) : Prop :=
  ∃ (seqY : Fin qB.1.1 → BKTypicalSeq tw),
    let qyB : BKState tw W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩
    ∃ (hqyB : qyB.IsValid B.card),
      (∃ q₁ ∈ S₁, BKCharLe q₁ (projectChar tw W false qyB B Y hY hqyB)) ∧
      BKHasJoinZ B Z S₂ hZ qB qyB

/-- Candidate predicate on a valid `qB : BKState tw W` for `arity ∈ {0, 1, 2}`. -/
def BKCandPred {tw W : ℕ} (arity : ℕ) (B Y Z : Finset ℕ) (J : Finset (Sym2 ℕ))
    (S₁ S₂ : Finset (BKState tw W)) (hY : Y ⊆ B) (hZ : Z ⊆ B)
    (qB : BKState tw W) (hqB : qB.IsValid B.card) : Prop :=
  BKEdgesCovered B J qB ∧
  if arity = 0 then True
  else if arity = 1 then
    ∃ q₁ ∈ S₁, BKCharLe q₁ (projectChar tw W false qB B Y hY hqB)
  else
    BKHasJoinYZ B Y Z S₁ S₂ hY hZ qB

/-- Unified target state set of `bkAutomatonDet tw W` for `arity ∈ {0, 1, 2}`. -/
noncomputable def bkTargetSet {tw W : ℕ} (arity : ℕ) (B X Y Z : Finset ℕ) (J : Finset (Sym2 ℕ))
    (S₁ S₂ : Finset (BKState tw W)) (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B) :
    Finset (BKState tw W) :=
  Finset.univ.filter fun q =>
    ∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
      BKCandPred arity B Y Z J S₁ S₂ hY hZ qB hqB ∧
      q = projectChar tw W true qB B X hX hqB

/-- `arity = 0` matches `(bkAutomatonDet tw W).init BG`. -/
theorem bkTargetSet_zero_eq_init {tw W : ℕ} (BG : BoundariedGraph) (hX : BG.bnd ⊆ BG.verts) :
    bkTargetSet (tw := tw) (W := W) 0 BG.verts BG.bnd ∅ ∅ (bgEdgeFinset BG) ∅ ∅
      hX (Finset.empty_subset _) (Finset.empty_subset _) =
      (bkAutomatonDet tw W).init BG := by
  ext q
  simp only [bkTargetSet, bkAutomatonDet, NondetTDAutomaton.determinize,
    Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [bkAutomaton, BKCandPred]
  simp only [↓reduceIte, and_true]
  constructor
  · rintro ⟨qB, hqB, hcov, rfl⟩
    exact ⟨hX, qB, hqB, bkEdgesCovered_bgEdgeFinset_iff.mp hcov, rfl⟩
  · rintro ⟨_, qB, hqB, hcov, rfl⟩
    exact ⟨qB, hqB, bkEdgesCovered_bgEdgeFinset_iff.mpr hcov, rfl⟩

/-- `arity = 1` matches `(bkAutomatonDet tw W).trans B X Y Z J S₁ none`. -/
theorem bkTargetSet_one_eq_trans1 {tw W : ℕ} {B X Y Z : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {S₁ : Finset (BKState tw W)} (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B) :
    bkTargetSet (tw := tw) (W := W) 1 B X Y Z J S₁ ∅ hX hY hZ =
      (bkAutomatonDet tw W).trans B X Y Z J S₁ none := by
  ext q
  simp only [bkTargetSet, bkAutomatonDet, NondetTDAutomaton.determinize,
    Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [bkAutomaton, BKCandPred]
  simp only [↓reduceIte]
  constructor
  · rintro ⟨qB, hqB, ⟨hcov, q₁, hq₁S, hle⟩, rfl⟩
    exact ⟨q₁, hq₁S, hX, hY, qB, hqB, hcov, hle, rfl⟩
  · rintro ⟨q₁, hq₁S, _, _, qB, hqB, hcov, hle, rfl⟩
    exact ⟨qB, hqB, ⟨hcov, q₁, hq₁S, hle⟩, rfl⟩

/-- `arity = 2` matches `(bkAutomatonDet tw W).trans B X Y Z J S₁ (some S₂)` (using symmetry
`bkAutomaton_isSymmetric` and same-trunk reduction `bkJoin_iff_same_trunk`). -/
theorem bkTargetSet_two_eq_trans2 {tw W : ℕ} {B X Y Z : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {S₁ S₂ : Finset (BKState tw W)} (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B) :
    bkTargetSet (tw := tw) (W := W) 2 B X Y Z J S₁ S₂ hX hY hZ =
      (bkAutomatonDet tw W).trans B X Y Z J S₁ (some S₂) := by
  ext q
  simp only [bkTargetSet, bkAutomatonDet, NondetTDAutomaton.determinize,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨qB, hqB, hcand, rfl⟩
    obtain ⟨hcov, hbody⟩ := hcand
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hbody
    rcases hbody with ⟨seqY, hqyB, ⟨q₁, hq₁S, hle1⟩, seqZ, hqzB, hjs, q₂, hq₂S, hle2⟩
    let qyB : BKState tw W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩
    let qzB : BKState tw W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩
    have hcard := bkState_alpha_card_le_of_isValid hqB
    have hjs' := (bufJoinSame_encodeBKState_iff qyB qzB qB hcard).mp hjs
    rcases hjs' with ⟨_, _, _, _, _, _, hsums⟩
    have hjoin := (bkJoin_iff_same_trunk hY hZ hqB).mpr ⟨seqY, seqZ, hqyB, hqzB, hle1, hle2, hsums⟩
    rcases hjoin with ⟨qyB', qzB', hqyB', hqzB', hle1', hle2', hJ⟩
    exact ⟨q₁, hq₁S, q₂, hq₂S, Or.inl ⟨hX, hY, hZ, qyB', qzB', qB, hqyB', hqzB', hqB, hcov, hle1', hle2', hJ, rfl⟩⟩
  · rintro ⟨q₁, hq₁S, q₂, hq₂S, htrans⟩
    have htrans1 : (bkAutomaton tw W).trans B X Y Z J q₁ (some q₂) q := by
      rcases htrans with h | h
      · exact h
      · exact (bkAutomaton_isSymmetric tw W B X Y Z J q₁ q₂ q).mpr h
    rcases htrans1 with ⟨_, _, _, qyB, qzB, qB, hqyB, hqzB, hqB, hcov, hle1, hle2, hJ, rfl⟩
    have hsame := (bkJoin_iff_same_trunk hY hZ hqB).mp ⟨qyB, qzB, hqyB, hqzB, hle1, hle2, hJ⟩
    rcases hsame with ⟨seqY, seqZ, hqyB', hqzB', hle1', hle2', hsums⟩
    let qyB' : BKState tw W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩
    let qzB' : BKState tw W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩
    have hcard := bkState_alpha_card_le_of_isValid hqB
    have hjs : BufJoinSame (encodeBKState tw W qyB') (encodeBKState tw W qzB') (encodeBKState tw W qB) tw W :=
      (bufJoinSame_encodeBKState_iff qyB' qzB' qB hcard).mpr
        ⟨rfl, rfl, fun i => by simp [qyB'], fun _ => rfl, fun i => by simp [qzB'], fun _ => rfl, hsums⟩
    refine ⟨qB, hqB, ⟨hcov, ?_⟩, rfl⟩
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    exact ⟨seqY, hqyB', ⟨q₁, hq₁S, hle1'⟩, seqZ, hqzB', hjs, q₂, hq₂S, hle2'⟩

/-- Partial target set restricted to candidates `qB` of size `< mLim`. -/
noncomputable def bkTargetSetLt {tw W : ℕ} (arity : ℕ) (B X Y Z : Finset ℕ) (J : Finset (Sym2 ℕ))
    (S₁ S₂ : Finset (BKState tw W)) (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B) (mLim : ℕ) :
    Finset (BKState tw W) :=
  Finset.univ.filter fun q =>
    ∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
      qB.1.1 < mLim ∧
      BKCandPred arity B Y Z J S₁ S₂ hY hZ qB hqB ∧
      q = projectChar tw W true qB B X hX hqB

/-- Partial target set adding candidates `qB` of size `m` with odometer rank `< v`. -/
noncomputable def bkTargetSetStep {tw W : ℕ} (arity : ℕ) (B X Y Z : Finset ℕ) (J : Finset (Sym2 ℕ))
    (S₁ S₂ : Finset (BKState tw W)) (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B) (m v : ℕ) :
    Finset (BKState tw W) :=
  Finset.univ.filter fun q =>
    ∃ (qB : BKState tw W) (hqB : qB.IsValid B.card),
      (qB.1.1 < m ∨ (qB.1.1 = m ∧ odoVal (bkActiveSlice tw W qB) (bkOdoBounds tw W B.card m) < v)) ∧
      BKCandPred arity B Y Z J S₁ S₂ hY hZ qB hqB ∧
      q = projectChar tw W true qB B X hX hqB

lemma bkTargetSetLt_zero {tw W : ℕ} (arity : ℕ) (B X Y Z : Finset ℕ) (J : Finset (Sym2 ℕ))
    (S₁ S₂ : Finset (BKState tw W)) (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B) :
    bkTargetSetLt arity B X Y Z J S₁ S₂ hX hY hZ 0 = ∅ := by
  ext q; simp [bkTargetSetLt]

lemma bkTargetSetLt_full {tw W : ℕ} (arity : ℕ) (B X Y Z : Finset ℕ) (J : Finset (Sym2 ℕ))
    (S₁ S₂ : Finset (BKState tw W)) (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B) :
    bkTargetSetLt arity B X Y Z J S₁ S₂ hX hY hZ (bkMaxNodes W + 1) =
      bkTargetSet arity B X Y Z J S₁ S₂ hX hY hZ := by
  ext q
  simp only [bkTargetSetLt, bkTargetSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨qB, hqB, _, hcand, rfl⟩; exact ⟨qB, hqB, hcand, rfl⟩
  · rintro ⟨qB, hqB, hcand, rfl⟩; exact ⟨qB, hqB, qB.1.2, hcand, rfl⟩

lemma bkTargetSetStep_zero {tw W : ℕ} (arity : ℕ) (B X Y Z : Finset ℕ) (J : Finset (Sym2 ℕ))
    (S₁ S₂ : Finset (BKState tw W)) (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B) (m : ℕ) :
    bkTargetSetStep arity B X Y Z J S₁ S₂ hX hY hZ m 0 =
      bkTargetSetLt arity B X Y Z J S₁ S₂ hX hY hZ m := by
  ext q; simp [bkTargetSetStep, bkTargetSetLt]

lemma bkTargetSetStep_full {tw W : ℕ} (arity : ℕ) (B X Y Z : Finset ℕ) (J : Finset (Sym2 ℕ))
    (S₁ S₂ : Finset (BKState tw W)) (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B) (m : ℕ) :
    bkTargetSetStep arity B X Y Z J S₁ S₂ hX hY hZ m (bkOdoBounds tw W B.card m).prod =
      bkTargetSetLt arity B X Y Z J S₁ S₂ hX hY hZ (m + 1) := by
  ext q
  simp only [bkTargetSetStep, bkTargetSetLt, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨qB, hqB, hord, hcand, rfl⟩
    refine ⟨qB, hqB, ?_, hcand, rfl⟩
    rcases hord with hlt | ⟨heq, _⟩ <;> wr_omega
  · rintro ⟨qB, hqB, hlt, hcand, rfl⟩
    refine ⟨qB, hqB, ?_, hcand, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
    · exact Or.inl hlt'
    · refine Or.inr ⟨heq, ?_⟩
      have hodo := (encodeBKState_active_odoValid hqB).1
      rw [heq] at hodo
      exact odoVal_lt_prod hodo

/-- Advancing the odometer rank from `v` to `v + 1` at tuple `cur` (with `odoVal cur bs = v`):
if `cur` encodes a valid `qB` satisfying `BKCandPred`, the target set gains `projectChar true qB`;
otherwise the target set is unchanged! -/
lemma bkTargetSetStep_succ_hit {tw W : ℕ} {arity : ℕ} {B X Y Z : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {S₁ S₂ : Finset (BKState tw W)} {hX : X ⊆ B} {hY : Y ⊆ B} {hZ : Z ⊆ B}
    {m : ℕ} {cur : List ℕ} {qB : BKState tw W} (hqB : qB.IsValid B.card)
    (hcur_odo : OdoValid cur (bkOdoBounds tw W B.card m))
    (hbuf_eq : bkBufOfActive tw W m cur = encodeBKState tw W qB)
    (hcand : BKCandPred arity B Y Z J S₁ S₂ hY hZ qB hqB) :
    bkTargetSetStep arity B X Y Z J S₁ S₂ hX hY hZ m (odoVal cur (bkOdoBounds tw W B.card m) + 1) =
      insert (projectChar tw W true qB B X hX hqB)
        (bkTargetSetStep arity B X Y Z J S₁ S₂ hX hY hZ m (odoVal cur (bkOdoBounds tw W B.card m))) := by
  have hm_eq : qB.1.1 = m := by
    have h0 := congrArg (fun l => l.getD 0 0) hbuf_eq
    rw [bkBufOfActive_getD_zero, encodeBKState_getD_zero] at h0; exact h0.symm
  have hact_eq : bkActiveSlice tw W qB = cur := by
    unfold bkActiveSlice
    rw [← hbuf_eq, hm_eq]
    unfold bkBufOfActive
    have hlen_cur : cur.length = m * bkNodeWords tw W := by rw [hcur_odo.1, bkOdoBounds_length]
    simp [hlen_cur]
  ext q
  simp only [bkTargetSetStep, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨qB', hqB', hord, hcand', rfl⟩
    rcases hord with hlt | ⟨heq, hv_lt⟩
    · exact Or.inr ⟨qB', hqB', Or.inl hlt, hcand', rfl⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv_lt) with hv' | hv_eq
      · exact Or.inr ⟨qB', hqB', Or.inr ⟨heq, hv'⟩, hcand', rfl⟩
      · left
        have hodo' := (encodeBKState_active_odoValid hqB').1
        rw [heq] at hodo'
        have hact' : bkActiveSlice tw W qB' = cur := odoVal_injective hodo' hcur_odo hv_eq
        have henc' : encodeBKState tw W qB' = encodeBKState tw W qB := by
          rw [← (encodeBKState_active_odoValid hqB').2, heq, hact', hbuf_eq]
        have hqeq : qB' = qB := encodeBKState_injective tw W henc'
        subst hqeq; rfl
  · rintro (rfl | ⟨qB', hqB', hord, hcand', rfl⟩)
    · exact ⟨qB, hqB, Or.inr ⟨hm_eq, by rw [hact_eq]; wr_omega⟩, hcand, rfl⟩
    · exact ⟨qB', hqB', by rcases hord with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨h1, by wr_omega⟩, hcand', rfl⟩

lemma bkTargetSetStep_succ_miss {tw W : ℕ} {arity : ℕ} {B X Y Z : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {S₁ S₂ : Finset (BKState tw W)} {hX : X ⊆ B} {hY : Y ⊆ B} {hZ : Z ⊆ B}
    {m : ℕ} {cur : List ℕ}
    (hcur_odo : OdoValid cur (bkOdoBounds tw W B.card m))
    (hmiss : ∀ (qB : BKState tw W) (hqB : qB.IsValid B.card),
      bkBufOfActive tw W m cur = encodeBKState tw W qB →
      ¬ BKCandPred arity B Y Z J S₁ S₂ hY hZ qB hqB) :
    bkTargetSetStep arity B X Y Z J S₁ S₂ hX hY hZ m (odoVal cur (bkOdoBounds tw W B.card m) + 1) =
      bkTargetSetStep arity B X Y Z J S₁ S₂ hX hY hZ m (odoVal cur (bkOdoBounds tw W B.card m)) := by
  ext q
  simp only [bkTargetSetStep, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨qB', hqB', hord, hcand', rfl⟩
    rcases hord with hlt | ⟨heq, hv_lt⟩
    · exact ⟨qB', hqB', Or.inl hlt, hcand', rfl⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv_lt) with hv' | hv_eq
      · exact ⟨qB', hqB', Or.inr ⟨heq, hv'⟩, hcand', rfl⟩
      · exfalso
        have hodo' := (encodeBKState_active_odoValid hqB').1
        rw [heq] at hodo'
        have hact' : bkActiveSlice tw W qB' = cur := odoVal_injective hodo' hcur_odo hv_eq
        have henc' : bkBufOfActive tw W m cur = encodeBKState tw W qB' := by
          rw [← hact', ← heq, (encodeBKState_active_odoValid hqB').2]
        exact hmiss qB' hqB' henc' hcand'
  · rintro ⟨qB', hqB', hord, hcand', rfl⟩
    exact ⟨qB', hqB', by rcases hord with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨h1, by wr_omega⟩, hcand', rfl⟩

/-- Representation invariant after `bkSetInsert` of `qProj = projectCharModel true qB` (which is
isomorphic to `projectChar true qB`). -/
lemma bkStateSetRep_insert_projectModel {tw W : ℕ} {qs : List (BKState tw W)} {S : Finset (BKState tw W)}
    {B X : Finset ℕ} (hX : X ⊆ B) {qB : BKState tw W} (hqB : qB.IsValid B.card)
    (hrep : BKStateSetRep qs S) :
    let qP := projectCharModel tw W true qB B X hX hqB
    let qs' := if ∃ q ∈ qs, BKCharIso q qP then qs else qs ++ [qP]
    BKStateSetRep qs' (insert (projectChar tw W true qB B X hX hqB) S) := by
  dsimp only
  wr_set qP := projectCharModel tw W true qB B X hX hqB
  wr_set qC := projectChar tw W true qB B X hX hqB
  have hiso : BKCharIso qP qC := projectCharModel_iso tw W true qB B X hX hqB
  have hrep1 : BKStateSetRep (if ∃ q ∈ qs, BKCharIso q qP then qs else qs ++ [qP]) (insert qP S) := by
    by_cases hhit : ∃ q ∈ qs, BKCharIso q qP
    · rw [ite_eq_left hhit]; exact bkStateSetRep_insert_hit hrep hhit
    · rw [ite_eq_right hhit]; exact bkStateSetRep_insert_miss hrep hhit
  refine ⟨fun q hq => ?_, fun q' hq' => ?_, hrep1.2.2⟩
  · obtain ⟨q', hq'S, hq_iso⟩ := hrep1.1 q hq
    rcases Finset.mem_insert.mp hq'S with rfl | hq'S'
    · exact ⟨qC, Finset.mem_insert_self _ _, bkCharIso_trans hq_iso hiso⟩
    · exact ⟨q', Finset.mem_insert_of_mem hq'S', hq_iso⟩
  · rcases Finset.mem_insert.mp hq' with rfl | hq'S'
    · obtain ⟨q, hq_mem, hq_iso⟩ := hrep1.2.1 qP (Finset.mem_insert_self _ _)
      exact ⟨q, hq_mem, bkCharIso_trans hq_iso hiso⟩
    · exact hrep1.2.1 q' (Finset.mem_insert_of_mem hq'S')

end BKTransMath

/-! ## Section 2: Shared Working Scratch Wrappers (`bkCheckValidWrap`, `bkJoinSameWrap`) -/

section BKScratchWrappers

/-- Scratch size for `bkCheckValid`. -/
def bkValidScrWords (tw W : ℕ) : ℕ :=
  bkMaxNodes W * bkMaxNodes W + 3 * (2 * tw + 3) + 2

/-- Scratch size for `bkJoinSame`. -/
def bkJoinScrWords (tw : ℕ) : ℕ :=
  3 * (2 * tw + 3) + 5 * (4 * tw + 4) + 5

/-- Unified working scratch size shared sequentially across `bkCheckValid`, `bkJoinSame`,
`bkProject`, `bkSetHasLe`, `bkSetInsert`. -/
def bkWorkScrWords (tw W : ℕ) : ℕ :=
  bkProjScratchWords tw W + bkCharScrWords tw W + bkJoinScrWords tw + bkValidScrWords tw W

/-- Prefix-split lemma for a shared scratch buffer `Assn.block p total`. -/
lemma block_prefix_split (p a b : ℕ) (h : a ≤ b) :
    Assn.block p b = Assn.block p a * Assn.block (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by wr_omega, Assn.block_add]

/-- 0-loop wrapper around `bkCheckValid` taking a single shared `pwork` buffer. -/
wram_def bkCheckValidWrap (validP : ℕ) (pq, tw, W, b, pwork) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  m := mem[pq]
  if M < m { return 0 }
  S := 2 * tw + 3
  panc := pwork
  pseq := panc + M * M
  ptmp := pseq + S
  ptyp := ptmp + S
  ok := validP(pq, tw, W, b, panc, pseq, ptmp, ptyp)
  return ok
}

noncomputable def bkCheckValidWrapSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, tw, W, b) args =>
    ⨆ (pq : ℕ) (pwork : ℕ),
      ⌜args = [pq, tw, W, b, pwork] ∧ buf.length = bkStateWords tw W ∧
        bkStateWords tw W + bkWorkScrWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.block pwork (bkWorkScrWords tw W)
  post := fun (buf, tw, W, b) args r =>
    ⨆ (pq : ℕ) (pwork : ℕ),
      ⌜args = [pq, tw, W, b, pwork] ∧ r = if BufValid buf tw W b then 1 else 0⌝ *
        Assn.list pq buf * Assn.block pwork (bkWorkScrWords tw W)

theorem bkCheckValidWrap_meets {ws : ℕ} {prog : Program} {f validP : ℕ}
    {Tv : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkCheckValidWrap validP))
    (hv : Meets ws prog validP ((bkCheckValidSpec ws).withCost fun (buf, tw, W, b) _ =>
      Tv (buf.getD 0 0) tw W b))
    (hv_mono : ∀ m1 m2 tw W b, m1 ≤ m2 → Tv m1 tw W b ≤ Tv m2 tw W b) :
    Meets ws prog f ((bkCheckValidWrapSpec ws).withCost fun (_, tw, W, b) _ =>
      Tv (bkMaxNodes W) tw W b + 80) := by
  sep_enter ⟨buf, tw, W, b⟩ with hlen hws
  sep_apply (show Assn.block pwork (bkWorkScrWords tw W) =
    ⨆ initW : List ℕ, ⌜initW.length = bkWorkScrWords tw W⌝ * Assn.list pwork initW from rfl)
  sep_words
  have hwk_pos : 0 < bkWorkScrWords tw W := by
    unfold bkWorkScrWords bkValidScrWords; wr_omega
  have hwk_end : pwork + bkWorkScrWords tw W ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [h]; exact hwk_pos)); wr_omega
  sep_apply (Assn.list_le_block (a := pwork) h)
  generalize hM0_def : bkMaxNodes W = M0
  generalize hS0_def : 2 * tw + 3 = S0
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by rw [← hM0_def]; unfold bkMaxNodes; ring
  have hM_le_stW : M0 ≤ bkStateWords tw W := by rw [← hM0_def]; exact bkMaxNodes_le_stateWords tw W
  have hM2_le_wk : M0 * M0 + 3 * S0 + 2 ≤ bkWorkScrWords tw W := by
    unfold bkWorkScrWords bkValidScrWords; rw [hM0_def, hS0_def]; wr_omega
  have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_nlinarith
  have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  have hlen_pos : 0 < buf.length := by rw [hlen]; unfold bkStateWords; wr_omega
  have h0_getD : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem buf 0 hlen_pos).symm
  sep_step; rw [hM_eq] at hM; subst M
  sep_step -- m := mem[pq]
  rw [h0_getD]
  sep_step -- if M < m
  · have hnot : ¬ BufValid buf tw W b := by
      intro hval
      rcases hval with ⟨_, hbody⟩
      by_cases hb0 : b = 0
      · simp only [hb0, ↓reduceIte] at hbody; wr_omega
      · simp only [hb0, ↓reduceIte] at hbody
        have hm_le : buf.getD 0 0 ≤ bkMaxNodes W := hbody.1.2.1
        rw [hM0_def] at hm_le; wr_omega
    sep_run
  · have hmM : buf.getD 0 0 ≤ M0 := by wr_omega
    have hm2 : buf.getD 0 0 * buf.getD 0 0 ≤ M0 * M0 := Nat.mul_le_mul hmM hmM
    have hS0_lt : S0 < 2 ^ ws := by wr_omega
    have hM2_lt : M0 * M0 < 2 ^ ws := by wr_omega
    have hws_v : bkStateWords tw W + bkMaxNodes W * bkMaxNodes W + (2 * tw + 3) + 16 < 2 ^ ws := by
      rw [hM0_def]; wr_omega
    have hv_le := hv_mono (buf.getD 0 0) M0 tw W b hmM
    sep_step -- skip
    sep_step; rw [hS0_def] at hS; subst S
    sep_step -- panc := pwork
    sep_step -- pseq := pwork + M0 * M0
    sep_step -- ptmp := pseq + S0
    sep_step -- ptyp := ptmp + S0
    have hsplit : Assn.block pwork (bkWorkScrWords tw W) =
        Assn.block pwork (buf.getD 0 0 * buf.getD 0 0) *
        Assn.block (pwork + buf.getD 0 0 * buf.getD 0 0) (M0 * M0 - buf.getD 0 0 * buf.getD 0 0) *
        Assn.block pseq (2 * tw + 3) *
        Assn.block (pseq + S0) (2 * tw + 3) *
        Assn.block ptyp (2 * tw + 3 + 2) *
        Assn.block (pwork + (M0 * M0 + 3 * S0 + 2)) (bkWorkScrWords tw W - (M0 * M0 + 3 * S0 + 2)) := by
      rw [block_prefix_split pwork (M0 * M0 + 3 * S0 + 2) (bkWorkScrWords tw W) hM2_le_wk]
      congr 1
      have htot : M0 * M0 + 3 * S0 + 2 = M0 * M0 + (S0 + (S0 + (S0 + 2))) := by wr_omega
      conv_lhs =>
        rw [htot, Assn.block_add, Assn.block_add, Assn.block_add]
        rw [block_prefix_split pwork (buf.getD 0 0 * buf.getD 0 0) (M0 * M0) hm2]
      rw [← hpseq, ← hptyp, ← hS0_def]
      ac_rfl
    sep_apply hsplit
    sep_step -- ok := validP(...)
    sep_apply hsplit.symm
    sep_run

/-- 0-loop wrapper around `bkJoinSame` taking a single shared `pwork` buffer. -/
wram_def bkJoinSameWrap (joinP : ℕ) (pqY, pqZ, pqB, tw, W, pwork) {
  S := 2 * tw + 3
  N := 4 * tw + 4
  pseqY := pwork
  pseqZ := pseqY + S
  pseqB := pseqZ + S
  psteps := pseqB + S
  pbounds := psteps + N
  praw := pbounds + N
  ptmp := praw + N + 1
  ptyp := ptmp + N + 1
  ok := joinP(pqY, pqZ, pqB, tw, W, pseqY, pseqZ, pseqB, psteps, pbounds, praw, ptmp, ptyp)
  return ok
}

noncomputable def bkJoinSameWrapSpec (ws : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (bufY, bufZ, bufB, tw, W) args =>
    let S := 2 * tw + 3
    ⨆ (pqY : ℕ) (pqZ : ℕ) (pqB : ℕ) (pwork : ℕ),
      ⌜args = [pqY, pqZ, pqB, tw, W, pwork] ∧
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
        bkStateWords tw W + bkWorkScrWords tw W + 64 < 2 ^ ws⌝ *
        Assn.list pqY bufY * Assn.list pqZ bufZ * Assn.list pqB bufB *
        Assn.block pwork (bkWorkScrWords tw W)
  post := fun (bufY, bufZ, bufB, tw, W) args r =>
    ⨆ (pqY : ℕ) (pqZ : ℕ) (pqB : ℕ) (pwork : ℕ),
      ⌜args = [pqY, pqZ, pqB, tw, W, pwork] ∧ r = if BufJoinSame bufY bufZ bufB tw W then 1 else 0⌝ *
        Assn.list pqY bufY * Assn.list pqZ bufZ * Assn.list pqB bufB *
        Assn.block pwork (bkWorkScrWords tw W)

theorem bkJoinSameWrap_meets {ws : ℕ} {prog : Program} {f joinP : ℕ}
    {Tj : ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkJoinSameWrap joinP))
    (hj : Meets ws prog joinP ((bkJoinSameSpec ws).withCost fun (bufY, bufZ, bufB, tw, W) _ =>
      Tj (bufY.getD 0 0 + bufZ.getD 0 0 + bufB.getD 0 0) tw W))
    (hj_mono : ∀ m1 m2 tw W, m1 ≤ m2 → Tj m1 tw W ≤ Tj m2 tw W) :
    Meets ws prog f ((bkJoinSameWrapSpec ws).withCost fun (_, _, _, tw, W) _ =>
      Tj (3 * bkMaxNodes W) tw W + 90) := by
  sep_enter ⟨bufY, bufZ, bufB, tw, W⟩ with hYlen hZlen hBlen hYm hZm hBm hBac hYs hZs hBs hws
  sep_apply (show Assn.block pwork (bkWorkScrWords tw W) =
    ⨆ initW : List ℕ, ⌜initW.length = bkWorkScrWords tw W⌝ * Assn.list pwork initW from rfl)
  sep_words
  have hwk_pos : 0 < bkWorkScrWords tw W := by unfold bkWorkScrWords bkJoinScrWords; wr_omega
  have hwk_end : pwork + bkWorkScrWords tw W ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [h]; exact hwk_pos)); wr_omega
  sep_apply (Assn.list_le_block (a := pwork) h)
  generalize hS0_def : 2 * tw + 3 = S0
  generalize hN0_def : 4 * tw + 4 = N0
  have hjn_le_wk : 3 * S0 + 5 * N0 + 5 ≤ bkWorkScrWords tw W := by
    unfold bkWorkScrWords bkJoinScrWords; rw [hS0_def, hN0_def]; wr_omega
  have hS0_lt : S0 < 2 ^ ws := by wr_omega
  have hN0_lt : N0 < 2 ^ ws := by wr_omega
  have hws_j : bkStateWords tw W + (4 * tw + 4) + 16 < 2 ^ ws := by rw [hN0_def]; wr_omega
  have hj_le := hj_mono (bufY.getD 0 0 + bufZ.getD 0 0 + bufB.getD 0 0) (3 * bkMaxNodes W) tw W (by wr_omega)
  sep_step; rw [hS0_def] at hS; subst S
  sep_step; rw [hN0_def] at hN; subst N
  sep_step -- pseqY := pwork
  sep_step -- pseqZ := pwork + S0
  sep_step -- pseqB := pseqZ + S0
  sep_step -- psteps := pseqB + S0
  sep_step -- pbounds := psteps + N0
  sep_step -- praw := pbounds + N0
  sep_step -- ptmp := praw + N0 + 1
  sep_step -- ptyp := ptmp + N0 + 1
  have hsplit : Assn.block pwork (bkWorkScrWords tw W) =
      Assn.block pwork (2 * tw + 3) *
      Assn.block (pwork + S0) (2 * tw + 3) *
      Assn.block pseqB (2 * tw + 3) *
      Assn.block (pseqB + S0) (4 * tw + 4) *
      Assn.block pbounds (4 * tw + 4) *
      Assn.block (pbounds + N0) (4 * tw + 4 + 1) *
      Assn.block ptmp (4 * tw + 4 + 1) *
      Assn.block ptyp (4 * tw + 4 + 3) *
      Assn.block (pwork + (3 * S0 + 5 * N0 + 5)) (bkWorkScrWords tw W - (3 * S0 + 5 * N0 + 5)) := by
    rw [block_prefix_split pwork (3 * S0 + 5 * N0 + 5) (bkWorkScrWords tw W) hjn_le_wk]
    congr 1
    have htot : 3 * S0 + 5 * N0 + 5 = ((((((S0 + S0) + S0) + N0) + N0) + (N0 + 1)) + (N0 + 1)) + (N0 + 3) := by wr_omega
    conv_lhs =>
      rw [htot, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add,
        Assn.block_add, Assn.block_add, Assn.block_add]
    have ha1 : pwork + (S0 + S0) = pseqB := by wr_omega
    have ha2 : pwork + (S0 + S0 + S0) = pseqB + S0 := by wr_omega
    have ha3 : pwork + (S0 + S0 + S0 + N0) = pbounds := by wr_omega
    have ha4 : pwork + (S0 + S0 + S0 + N0 + N0) = pbounds + N0 := by wr_omega
    have ha5 : pwork + (S0 + S0 + S0 + N0 + N0 + (N0 + 1)) = ptmp := by wr_omega
    have ha6 : pwork + (S0 + S0 + S0 + N0 + N0 + (N0 + 1) + (N0 + 1)) = ptyp := by wr_omega
    rw [ha1, ha2, ha3, ha4, ha5, ha6, ← hS0_def, ← hN0_def]
  sep_apply hsplit
  sep_step -- ok := joinP(...)
  sep_apply hsplit.symm
  sep_run

end BKScratchWrappers

/-! ## Section 3: Same-Trunk Join Search (`bkCheckZ`, `bkCheckYZ`) and `bkCheckCand` -/

section BKCheckCand

/-- Scratch size for `bkCheckZ` (`pqZ`, `pqProj`, `pseqZ`, `pseqZB`, `pwork`). -/
def bkCheckZScrWords (tw W : ℕ) : ℕ :=
  2 * bkStateWords tw W + 2 * bkMaxNodes W * (2 * tw + 4) + bkWorkScrWords tw W

/-- Scratch size for `bkCheckYZ` (`pqY`, `pseqY`, `pseqYB`, `pscrZ`). -/
def bkCheckYZScrWords (tw W : ℕ) : ℕ :=
  bkStateWords tw W + 2 * bkMaxNodes W * (2 * tw + 4) + bkCheckZScrWords tw W

/-- Scratch size for `bkEval` (`pqB`, `pbounds`, `pscrYZ`). -/
def bkEvalScrWords (tw W : ℕ) : ℕ :=
  bkStateWords tw W + bkMaxNodes W * bkNodeWords tw W + bkCheckYZScrWords tw W

/-- Helper: extract a `Fin qB.1.1 → BKTypicalSeq tw` from `qZ` when `BufJoinSame qY qZ qB`. -/
lemma exists_seqZ_of_bufJoinSame {tw W b : ℕ} {qB qY qZ : BKState tw W}
    (hqB : qB.IsValid b) (hqZ : qZ.IsValid b)
    (hjs : BufJoinSame (encodeBKState tw W qY) (encodeBKState tw W qZ) (encodeBKState tw W qB) tw W) :
    ∃ (seqZ : Fin qB.1.1 → BKTypicalSeq tw),
      qZ = ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ := by
  have hcard := bkState_alpha_card_le_of_isValid hqB
  rcases (bufJoinSame_encodeBKState_iff qY qZ qB hcard).mp hjs with ⟨_, hZ_eq, _, _, hpZ, haZ, _⟩
  rcases qZ with ⟨mZ, rZ⟩
  rcases qB with ⟨mB, rB⟩
  dsimp only at hZ_eq hpZ haZ ⊢
  subst hZ_eq
  refine ⟨rZ.seq, ?_⟩
  rcases rZ with ⟨parZ, alpZ, seqZ⟩
  rcases rB with ⟨parB, alpB, seqB⟩
  dsimp only at hpZ haZ ⊢
  congr 1
  have hpar : parZ = parB := by
    funext i; simpa using hpZ i
  have halp : alpZ = alpB := by
    funext i; exact haZ i
  subst hpar; subst halp; rfl

/-- Helper: `bkLoadSeqsLoop` preserves the parent and alpha prefix (`r < W + 2`) of every active node. -/
lemma bkLoadSeqsLoop_pres_prefix {tw W m : ℕ} {bufZ cur : List ℕ}
    (hbuf_len : bufZ.length = bkStateWords tw W) (hmM : m ≤ bkMaxNodes W)
    (hcur_len : cur.length = m * (2 * tw + 4))
    (i : ℕ) (hi : i < m) (r : ℕ) (hr : r < W + 2) :
    (bkLoadSeqsLoop bufZ cur tw W m).getD (1 + i * bkNodeWords tw W + r) 0 =
      bufZ.getD (1 + i * bkNodeWords tw W + r) 0 := by
  have hkeep : ∀ k ≤ m, ∀ idx (h1 : idx < (bkLoadSeqsLoop bufZ cur tw W k).length) (h2 : idx < bufZ.length),
      idx = 1 + i * bkNodeWords tw W + r →
      (bkLoadSeqsLoop bufZ cur tw W k)[idx]'h1 = bufZ[idx]'h2 := by
    intro k hk; induction k with
    | zero => intro idx _ _ _; rfl
    | succ k' ih =>
      intro idx h1 h2 hidx
      have hlen' := bkLoadSeqsLoop_length hbuf_len hmM hcur_len k' (by wr_omega)
      have h1' : idx < (bkLoadSeqsLoop bufZ cur tw W k').length := by rw [hlen', ← hbuf_len]; exact h2
      have hhs' : (k' + 1) * (2 * tw + 4) ≤ cur.length := by rw [hcur_len]; exact Nat.mul_le_mul_right _ hk
      have hk'M : k' < bkMaxNodes W := by wr_omega
      simp only [bkLoadSeqsLoop] at h1 ⊢
      by_cases hlt : i ≤ k'
      · have hlt_idx : idx < 1 + k' * bkNodeWords tw W + W + 2 := by
          have := Nat.mul_le_mul_right (bkNodeWords tw W) hlt; wr_omega
        rw [show (bkLoadSeqsStep (bkLoadSeqsLoop bufZ cur tw W k') cur tw W k')[idx]'h1 =
            (bkLoadSeqsLoop bufZ cur tw W k')[idx]'h1' from by
          dsimp only [bkLoadSeqsStep] at h1 ⊢
          rw [List.getElem_append_left (by rw [List.length_take]; wr_omega), List.getElem_take]]
        exact ih (by wr_omega) idx h1' h2 hidx
      · have hge_idx : 1 + k' * bkNodeWords tw W + W + 2 + (2 * tw + 4) ≤ idx := by
          have h1' : k' + 1 ≤ i := by wr_omega
          have hmul := Nat.mul_le_mul_right (bkNodeWords tw W) h1'
          rw [Nat.add_mul, Nat.one_mul] at hmul; unfold bkNodeWords at hmul hidx ⊢; wr_omega
        have hend := bkNode_end_le_stateWords (tw := tw) (W := W) hk'M
        have hoff : 1 + k' * bkNodeWords tw W + W + 2 + (2 * tw + 4) ≤ (bkLoadSeqsLoop bufZ cur tw W k').length := by
          rw [hlen']; unfold bkNodeWords at hend ⊢; wr_omega
        have ht1 : ((bkLoadSeqsLoop bufZ cur tw W k').take (1 + k' * bkNodeWords tw W + W + 2)).length =
            1 + k' * bkNodeWords tw W + W + 2 := List.length_take_of_le (by wr_omega)
        have ht2 : ((cur.drop (k' * (2 * tw + 4))).take (2 * tw + 4)).length = 2 * tw + 4 := by
          rw [List.length_take, List.length_drop]; rw [Nat.add_mul, Nat.one_mul] at hhs'; wr_omega
        rw [show (bkLoadSeqsStep (bkLoadSeqsLoop bufZ cur tw W k') cur tw W k')[idx]'h1 =
            (bkLoadSeqsLoop bufZ cur tw W k')[idx]'h1' from by
          dsimp only [bkLoadSeqsStep] at h1 ⊢
          rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega), List.getElem_drop]
          congr 1; wr_omega]
        exact ih (by wr_omega) idx h1' h2 hidx
  have hiM : i < bkMaxNodes W := by wr_omega
  have hend := bkNode_end_le_stateWords (tw := tw) (W := W) hiM
  have hlen_m := bkLoadSeqsLoop_length hbuf_len hmM hcur_len m le_rfl
  have hlt1 : 1 + i * bkNodeWords tw W + r < (bkLoadSeqsLoop bufZ cur tw W m).length := by
    rw [hlen_m]; unfold bkNodeWords at hend ⊢; wr_omega
  have hlt2 : 1 + i * bkNodeWords tw W + r < bufZ.length := by rw [hbuf_len, ← hlen_m]; exact hlt1
  rw [List.getD_eq_getElem _ 0 hlt1, hkeep m le_rfl _ hlt1 hlt2 rfl, ← List.getD_eq_getElem _ 0 hlt2]

/-- Helper: if `bufZ` shares `qB`'s header/prefix/zero-tail and `cur = bkFlatSeqs seqZ`, then
`bkLoadSeqsLoop bufZ cur tw W qB.1.1 = encodeBKState tw W ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩`. -/
lemma bkLoadSeqsLoop_eq_encode_of_flat {tw W b : ℕ} {qB : BKState tw W}
    {bufZ cur : List ℕ}
    (hbuf_zt : BufZeroTail bufZ tw W) (hbuf_0 : bufZ.getD 0 0 = qB.1.1)
    (hbuf_pres : ∀ i < qB.1.1, ∀ r < W + 2,
      bufZ.getD (1 + i * bkNodeWords tw W + r) 0 =
        (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + r) 0)
    (hcur_len : cur.length = qB.1.1 * (2 * tw + 4))
    (seqZ : Fin qB.1.1 → BKTypicalSeq tw) (hcur_f : cur = bkFlatSeqs seqZ)
    (hqzB : BKState.IsValid (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W) b) :
    bkLoadSeqsLoop bufZ cur tw W qB.1.1 =
      encodeBKState tw W ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ := by
  have hmM : qB.1.1 ≤ bkMaxNodes W := Nat.lt_succ_iff.mp qB.1.2
  have hzt_next := bkLoadSeqsLoop_zeroTail hbuf_zt hbuf_0 hmM hcur_len
  have hload := (bkFlatSeqs_odoValid_and_load qB seqZ hqzB).2
  apply List.ext_getElem (by rw [hzt_next.1.1, encodeBKState_length])
  intro idx h1 h2
  by_cases h0 : idx = 0
  · subst h0
    rw [← List.getD_eq_getElem _ 0 h1, hzt_next.2, encodeBKState_getElem_zero]
  · have hnw_pos : 0 < bkNodeWords tw W := by unfold bkNodeWords; wr_omega
    by_cases hlt : idx < 1 + qB.1.1 * bkNodeWords tw W
    · generalize hi_d : (idx - 1) / bkNodeWords tw W = i
      generalize hr_d : (idx - 1) % bkNodeWords tw W = r
      have hi : i < qB.1.1 := by
        rw [← hi_d]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; wr_omega)
      have hr : r < bkNodeWords tw W := by rw [← hr_d]; exact Nat.mod_lt _ hnw_pos
      have hidx_eq : idx = 1 + i * bkNodeWords tw W + r := by
        have := Nat.div_add_mod (idx - 1) (bkNodeWords tw W); rw [hi_d, hr_d, Nat.mul_comm] at this; wr_omega
      rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, hidx_eq]
      by_cases hr2 : r < W + 2
      · rw [bkLoadSeqsLoop_pres_prefix hbuf_zt.1 hmM hcur_len i hi r hr2, hbuf_pres i hi r hr2]
        have hltB : 1 + i * bkNodeWords tw W + r < (encodeBKState tw W qB).length := by
          rw [encodeBKState_length, ← encodeBKState_length tw W ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩, ← hidx_eq]; exact h2
        have hltZ : 1 + i * bkNodeWords tw W + r < (encodeBKState tw W (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W)).length :=
          hidx_eq ▸ h2
        rw [List.getD_eq_getElem _ 0 hltB, List.getD_eq_getElem _ 0 hltZ]
        by_cases hr0 : r = 0
        · subst hr0; simp only [Nat.add_zero]
          rw [encodeBKState_getElem_par tw W qB hi,
            encodeBKState_getElem_par tw W (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W) hi]
          dsimp only; cases qB.2.parent ⟨i, hi⟩ <;> rfl
        · have hk : r - 1 < W + 1 := by wr_omega
          have haB := encodeBKState_getElem_alpha tw W qB hi hk
          have haZ := encodeBKState_getElem_alpha tw W (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W) hi hk
          have h1B : (encodeBKState tw W qB)[1 + i * bkNodeWords tw W + r]'hltB =
              if ⟨r - 1, hk⟩ ∈ qB.2.alpha ⟨i, hi⟩ then 1 else 0 := by convert haB using 2; wr_omega
          have h1Z : (encodeBKState tw W (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W))[1 + i * bkNodeWords tw W + r]'hltZ =
              if ⟨r - 1, hk⟩ ∈ qB.2.alpha ⟨i, hi⟩ then 1 else 0 := by convert haZ using 2; wr_omega
          rw [h1B, h1Z]
      · rw [← hload, ← hcur_f]
        have hsame_seq : ∀ (b1 b2 : List ℕ) (hb1 : b1.length = bkStateWords tw W) (hb2 : b2.length = bkStateWords tw W)
            (k : ℕ) (hk : i < k) (hkm : k ≤ qB.1.1)
            (ha : 1 + i * bkNodeWords tw W + r < (bkLoadSeqsLoop b1 cur tw W k).length)
            (hb : 1 + i * bkNodeWords tw W + r < (bkLoadSeqsLoop b2 cur tw W k).length),
            (bkLoadSeqsLoop b1 cur tw W k)[1 + i * bkNodeWords tw W + r]'ha =
            (bkLoadSeqsLoop b2 cur tw W k)[1 + i * bkNodeWords tw W + r]'hb := by
          intro b1 b2 hb1 hb2 k hk hkm
          induction k with
          | zero => wr_omega
          | succ k' ih =>
            intro ha hb
            have hl1' := bkLoadSeqsLoop_length hb1 hmM hcur_len k' (by wr_omega)
            have hl2' := bkLoadSeqsLoop_length hb2 hmM hcur_len k' (by wr_omega)
            have hhs' : (k' + 1) * (2 * tw + 4) ≤ cur.length := by rw [hcur_len]; exact Nat.mul_le_mul_right _ hkm
            have hk'M : k' < bkMaxNodes W := by wr_omega
            by_cases hik : i = k'
            · subst hik
              have hr' : r - (W + 2) < 2 * tw + 4 := by unfold bkNodeWords at hr; wr_omega
              have hidx_r : 1 + i * bkNodeWords tw W + r = 1 + i * bkNodeWords tw W + W + 2 + (r - (W + 2)) := by wr_omega
              have hsr : i * (2 * tw + 4) + (r - (W + 2)) < cur.length := by
                rw [hcur_len]; have := Nat.mul_le_mul_right (2 * tw + 4) hkm; rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
              have ht1 : ((bkLoadSeqsLoop b1 cur tw W i).take (1 + i * bkNodeWords tw W + W + 2)).length =
                  1 + i * bkNodeWords tw W + W + 2 := List.length_take_of_le (by
                    rw [hl1']; have := bkNode_end_le_stateWords (tw := tw) (W := W) hk'M; unfold bkNodeWords at this ⊢; wr_omega)
              have ht2 : ((bkLoadSeqsLoop b2 cur tw W i).take (1 + i * bkNodeWords tw W + W + 2)).length =
                  1 + i * bkNodeWords tw W + W + 2 := List.length_take_of_le (by
                    rw [hl2']; have := bkNode_end_le_stateWords (tw := tw) (W := W) hk'M; unfold bkNodeWords at this ⊢; wr_omega)
              have htc : ((cur.drop (i * (2 * tw + 4))).take (2 * tw + 4)).length = 2 * tw + 4 := by
                rw [List.length_take, List.length_drop]; rw [Nat.add_mul, Nat.one_mul] at hhs'; wr_omega
              simp only [bkLoadSeqsLoop] at ha hb ⊢
              dsimp only [bkLoadSeqsStep] at ha hb ⊢
              rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by wr_omega),
                List.getElem_append_right (by wr_omega), List.getElem_append_left (by wr_omega),
                List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop]
              congr 1; wr_omega
            · have hlt' : i < k' := by wr_omega
              have hlt_idx : 1 + i * bkNodeWords tw W + r < 1 + k' * bkNodeWords tw W + W + 2 := by
                have := Nat.mul_le_mul_right (bkNodeWords tw W) (show i + 1 ≤ k' by wr_omega)
                rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
              have ha' : 1 + i * bkNodeWords tw W + r < (bkLoadSeqsLoop b1 cur tw W k').length := by
                rw [hl1']; have := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by wr_omega); wr_omega
              have hb' : 1 + i * bkNodeWords tw W + r < (bkLoadSeqsLoop b2 cur tw W k').length := by
                rw [hl2', ← hl1']; exact ha'
              simp only [bkLoadSeqsLoop] at ha hb ⊢
              dsimp only [bkLoadSeqsStep] at ha hb ⊢
              rw [List.getElem_append_left (by rw [List.length_take]; wr_omega),
                List.getElem_append_left (by rw [List.length_take]; wr_omega),
                List.getElem_take, List.getElem_take]
              exact ih hlt' (by wr_omega) ha' hb'
        have h1' : 1 + i * bkNodeWords tw W + r < (bkLoadSeqsLoop bufZ cur tw W qB.1.1).length := hidx_eq ▸ h1
        have h2' : 1 + i * bkNodeWords tw W + r < (bkLoadSeqsLoop (encodeBKState tw W qB) cur tw W qB.1.1).length := by
          rw [hcur_f, hload, ← hidx_eq]; exact h2
        rw [List.getD_eq_getElem _ 0 h1', List.getD_eq_getElem _ 0 h2']
        exact hsame_seq bufZ (encodeBKState tw W qB) hbuf_zt.1 (encodeBKState_length tw W qB) qB.1.1 hi le_rfl h1' h2'
    · have hiM : (idx - 1) / bkNodeWords tw W < bkMaxNodes W := by
        rw [encodeBKState_length] at h2; unfold bkStateWords at h2
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; wr_omega)
      have him : qB.1.1 ≤ (idx - 1) / bkNodeWords tw W := by
        have hdm := Nat.div_add_mod (idx - 1) (bkNodeWords tw W)
        have hmod := Nat.mod_lt (idx - 1) hnw_pos
        by_contra hlt'; push Not at hlt'
        have hmul : ((idx - 1) / bkNodeWords tw W + 1) * bkNodeWords tw W ≤ qB.1.1 * bkNodeWords tw W :=
          Nat.mul_le_mul_right _ (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; rw [Nat.mul_comm] at hdm; wr_omega
      have hidx_eq : idx = 1 + ((idx - 1) / bkNodeWords tw W) * bkNodeWords tw W + (idx - 1) % bkNodeWords tw W := by
        have := Nat.div_add_mod (idx - 1) (bkNodeWords tw W); rw [Nat.mul_comm] at this; wr_omega
      rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, hidx_eq]
      rw [hzt_next.1.2 _ hiM (by rw [hzt_next.2]; exact him) _ (Nat.mod_lt _ hnw_pos),
        (encodeBKState_zeroTail tw W _).2 _ hiM (by rw [encodeBKState_getD_zero]; exact him) _ (Nat.mod_lt _ hnw_pos)]

/-- Bundled `while`-loop invariant for `bkCheckZ` (marked `irreducible_def` so `sep_entail`
does not unfold `projectChar` or `BufJoinSame` during `whnf`/`isDefEq`). -/
irreducible_def BKCheckZInv {tw W : ℕ} (qB qY : BKState tw W) (B Z : Finset ℕ) (S2 : Finset (BKState tw W))
    (hZ : Z ⊆ B) (bs : List ℕ) (more : ℕ) (cur bufZ : List ℕ) : Prop :=
  more ≤ 1 ∧ OdoValid cur bs ∧ bufZ.length = bkStateWords tw W ∧
  BufZeroTail bufZ tw W ∧ bufZ.getD 0 0 = qB.1.1 ∧
  (∀ i < qB.1.1, ∀ r < W + 2,
    bufZ.getD (1 + i * bkNodeWords tw W + r) 0 =
      (encodeBKState tw W qB).getD (1 + i * bkNodeWords tw W + r) 0) ∧
  (more = 1 → ∀ (seqZ : Fin qB.1.1 → BKTypicalSeq tw)
    (hqzB : BKState.IsValid (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W) B.card),
      odoVal (bkFlatSeqs seqZ) bs < odoVal cur bs →
      ¬ (BufJoinSame (encodeBKState tw W qY)
          (encodeBKState tw W (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W))
          (encodeBKState tw W qB) tw W ∧
        ∃ q₂ ∈ S2, BKCharLe q₂
          (projectChar tw W false (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩ : BKState tw W) B Z hZ hqzB))) ∧
  (more = 0 → ¬ BKHasJoinZ B Z S2 hZ qB qY)


def bkCheckZStepCost (tw W b len2 : ℕ) : ℕ :=
  let M := bkMaxNodes W
  let R := M * (2 * tw + 3)
  (len2 + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) +
  M * (R + 1) * (R + 1) +
  M * (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1) +
  M * M + b * (M + 1) + bkStateWords tw W + 1

/-- Total cost upper bound of `bkCheckZ`. -/
def bkCheckZCost (tw W b len2 : ℕ) : ℕ :=
  ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ bkMaxNodes W * bkCheckZStepCost tw W b len2

/-- Total cost upper bound of `bkCheckYZ`. -/
def bkCheckYZCost (tw W b len1 len2 : ℕ) : ℕ :=
  ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ bkMaxNodes W *
    (bkCheckZCost tw W b len2 + bkCheckZStepCost tw W b len1)

/-- Total cost upper bound of `bkCheckCand`. -/
def bkCheckCandCost (tw W b len1 len2 : ℕ) : ℕ :=
  bkCheckYZCost tw W b len1 len2 + b * b * (bkMaxNodes W + 1)

lemma bkMaxNodes_mul_seq_le_stateWords (tw W : ℕ) :
    bkMaxNodes W * (2 * tw + 4) ≤ bkStateWords tw W := by
  unfold bkStateWords bkNodeWords
  have := Nat.mul_le_mul_left (bkMaxNodes W) (show 2 * tw + 4 ≤ W + 2 * tw + 6 by wr_omega)
  wr_omega

lemma bkMaxNodes_mul_tw1_le_stateWords (tw W : ℕ) :
    bkMaxNodes W * (tw + 1) ≤ bkStateWords tw W := by
  unfold bkStateWords bkNodeWords
  have := Nat.mul_le_mul_left (bkMaxNodes W) (show tw + 1 ≤ W + 2 * tw + 6 by wr_omega)
  wr_omega

lemma bkCheckValid_le_stepCost (tw W b len : ℕ) :
    let M := bkMaxNodes W
    M * M + M * (W + (tw + 1) * (tw + 1) + 1) + b * (M + 1) + 1 ≤
      bkCheckZStepCost tw W b len := by
  dsimp only [bkCheckZStepCost]
  wr_set M := bkMaxNodes W
  have hpow : 1 ≤ M ^ M := Nat.one_le_pow M M (by unfold M bkMaxNodes; positivity)
  have h1 : M * (W + (tw + 1) * (tw + 1) + 1) + 1 ≤
      M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) :=
    Nat.le_mul_of_pos_left _ hpow
  have h2 : M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1 ≤
      (len + 1) * (M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos len)
  wr_omega


end BKCheckCand

end MinorDecomp.Dyn
