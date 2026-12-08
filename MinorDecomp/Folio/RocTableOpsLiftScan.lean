module

public import MinorDecomp.Folio.RocTableOpsLiftMath
public import MinorDecomp.Folio.LiftAlgoApply
public import MinorDecomp.Folio.LiftAlgoPhase1
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1 Scanning Procedures for `liftBagStep` (`RocTableOpsLiftScan`)

Implements and verifies the Word-RAM scanning procedures for Phase 1 of `liftBagStep`
(streaming `ctxV`, `ctxE`, `ctxJ` directly into the contiguous output buffer via `pushPairProg`,
marking used children via `markUsedProg`, filling `gBrOf`, and collecting `(childIdx, eid)` and
`(childIdx, joinIdx)` pairs for CSR bucketing via `buildCSRFromBlockProg`):

1. `rocScanOneBranchProg` / `rocScanAllBranchesProg`: scans `W_J.branches`, writes `gBrOf[v] := u`,
   emits `(brIds[u], B[v])` for bag vertices `v < |B|` when `brIds[u] < numBr`, and marks private
   vertex owners `vOwner[v] - 1`.
2. `rocScanOneTreeProg` / `rocScanAllTreesProg`: scans `W_J.branchTrees`, emits
   `(brIds[u], ownedE[eid])` for owned edges `eSup[eid] == 0` when `brIds[u] < numBr`, and
   marks/collects `(eSup[eid] - 1, eid)` for child-supplied tree edges.
3. `rocScanJoinsProg`: scans `W_J.joinEdges`, emits `(jnIds[e], ownedE[eid])` for owned join edges
   when `jnIds[e] < numJn`, and marks/collects `(eSup[eid] - 1, e)` for child-supplied join edges.
4. `rocBag_phase1_scannedData`: pure mathematical bridge establishing all exact capacity bounds
   (without runtime deduplication) and `RocBagScannedData` + CSR bounds from the 3 folds.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure Folds & Encoding Helpers -/

private lemma roc_list_getD_set_ite {l : List ℕ} {i j x d : ℕ} (hi : i < l.length) :
    (l.set i x).getD j d = if i = j then x else l.getD j d := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_set]
  · have hne : i ≠ j := by wr_omega
    simp only [hne, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

private lemma roc_encLists_split (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
    encLists ls =
      (ls.length :: (ls.take u).flatMap encList) ++
      encList (ls[u]'hu) ++
      (ls.drop (u + 1)).flatMap encList := by
  have hsplit : ls = ls.take u ++ (ls[u]'hu) :: ls.drop (u + 1) := by
    conv_lhs => rw [← List.take_append_drop u ls]
    congr 1; exact List.drop_eq_getElem_cons hu
  unfold encLists
  simp only [List.cons_append, List.append_assoc]
  congr 1
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons]

/-- Pure fold for `rocScanOneBranchProg` over a single branch vertex list `bv`. -/
def rocScanVertsFold (u g numBr bLen : ℕ) (bArr vOwner : List ℕ) :
    List ℕ → List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) →
    List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)
  | [], st => st
  | v :: vs, (gBrOf, uMark, uList, ctxV) =>
    let gBrOf' := gBrOf.set v u
    if v < bLen then
      let ctxV' := if g < numBr then ctxV ++ [(g, bArr.getD v 0)] else ctxV
      rocScanVertsFold u g numBr bLen bArr vOwner vs (gBrOf', uMark, uList, ctxV')
    else
      let pi := vOwner.getD v 0 - 1
      let (uMark', uList') := markUsedStep pi uMark uList
      rocScanVertsFold u g numBr bLen bArr vOwner vs (gBrOf', uMark', uList', ctxV)

theorem rocScanVertsFold_append (u g numBr bLen : ℕ) (bArr vOwner l₁ l₂ : List ℕ) (st) :
    rocScanVertsFold u g numBr bLen bArr vOwner (l₁ ++ l₂) st =
      rocScanVertsFold u g numBr bLen bArr vOwner l₂
        (rocScanVertsFold u g numBr bLen bArr vOwner l₁ st) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.cons_append, rocScanVertsFold]
    split_ifs <;> exact ih _

theorem rocScanVertsFold_preserves {jn deg u g numBr bLen : ℕ}
    {bArr vOwner bv gBrOf uMark uList : List ℕ} {ctxV : List (ℕ × ℕ)}
    (hvOwn : ∀ v < jn, bLen ≤ v → 0 < vOwner.getD v 0 ∧ vOwner.getD v 0 - 1 < deg)
    (hbv : ∀ v ∈ bv, v < jn)
    (hgLen : gBrOf.length = jn)
    (hused : UsedStateValid deg uMark uList) :
    let res := rocScanVertsFold u g numBr bLen bArr vOwner bv (gBrOf, uMark, uList, ctxV)
    res.1.length = jn ∧
    UsedStateValid deg res.2.1 res.2.2.1 ∧
    (∀ d, ∀ v ∈ bv, res.1.getD v d = u) ∧
    (∀ d, ∀ v < jn, v ∉ bv → res.1.getD v d = gBrOf.getD v d) ∧
    res.2.2.2 = ctxV ++ (if g < numBr then
      (bv.filter fun v => decide (v < bLen)).map fun v => (g, bArr.getD v 0) else []) ∧
    (∀ i, i ∈ res.2.2.1 ↔ i ∈ uList ∨ ∃ v ∈ bv, bLen ≤ v ∧ i = vOwner.getD v 0 - 1) := by
  induction bv generalizing gBrOf uMark uList ctxV with
  | nil =>
    refine ⟨hgLen, hused, fun _ _ h => by simp at h, fun _ _ _ _ => rfl, ?_, fun _ => by simp [rocScanVertsFold]⟩
    simp [rocScanVertsFold]
  | cons v vs ih =>
    have hv_lt : v < jn := hbv v (List.mem_cons_self ..)
    have hvs_lt : ∀ x ∈ vs, x < jn := fun x hx => hbv x (List.mem_cons_of_mem v hx)
    have hgLen' : (gBrOf.set v u).length = jn := by simp [hgLen]
    simp only [rocScanVertsFold]
    by_cases hvb : v < bLen
    · simp only [hvb, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hvs_lt hgLen' hused (ctxV := if g < numBr then ctxV ++ [(g, bArr.getD v 0)] else ctxV)
      refine ⟨h1, h2, fun d x hx => ?_, fun d x hx hnot => ?_, ?_, fun i => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxs
        · by_cases hxv : x ∈ vs
          · exact h3 d x hxv
          · rw [h4 d x hv_lt hxv, roc_list_getD_set_ite (by wr_omega)]; simp
        · exact h3 d x hxs
      · have hne : v ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
        have hnot' : x ∉ vs := fun h => hnot (List.mem_cons_of_mem v h)
        rw [h4 d x hx hnot', roc_list_getD_set_ite (by wr_omega)]
        simp [hne]
      · rw [h5]
        by_cases hgn : g < numBr
        · simp only [hgn, ↓reduceIte, List.filter_cons, decide_eq_true hvb, List.map_cons,
            List.append_assoc, List.singleton_append]
        · simp only [hgn, ↓reduceIte, List.append_nil]
      · rw [h6 i]; constructor
        · rintro (h | ⟨x, hxs, hxb, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, List.mem_cons_of_mem v hxs, hxb, rfl⟩
        · rintro (h | ⟨x, hx, hxb, rfl⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hx with rfl | hxs
            · wr_omega
            · exact Or.inr ⟨x, hxs, hxb, rfl⟩
    · simp only [hvb, ↓reduceIte]
      have hv_ge : bLen ≤ v := by wr_omega
      obtain ⟨_, hpi_lt⟩ := hvOwn v hv_lt hv_ge
      obtain ⟨hused', hused_mem⟩ := markUsedStep_valid hused hpi_lt
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hvs_lt hgLen' hused' (ctxV := ctxV)
      refine ⟨h1, h2, fun d x hx => ?_, fun d x hx hnot => ?_, ?_, fun i => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxs
        · by_cases hxv : x ∈ vs
          · exact h3 d x hxv
          · rw [h4 d x hv_lt hxv, roc_list_getD_set_ite (by wr_omega)]; simp
        · exact h3 d x hxs
      · have hne : v ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
        have hnot' : x ∉ vs := fun h => hnot (List.mem_cons_of_mem v h)
        rw [h4 d x hx hnot', roc_list_getD_set_ite (by wr_omega)]
        simp [hne]
      · rw [h5]
        by_cases hgn : g < numBr
        · simp only [hgn, ↓reduceIte, List.filter_cons, decide_eq_false hvb, Bool.false_eq_true]
        · simp only [hgn, ↓reduceIte]
      · rw [h6 i, hused_mem i]; constructor
        · rintro ((rfl | h) | ⟨x, hxs, hxb, rfl⟩)
          · exact Or.inr ⟨v, List.mem_cons_self .., hv_ge, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, List.mem_cons_of_mem v hxs, hxb, rfl⟩
        · rintro (h | ⟨x, hx, hxb, rfl⟩)
          · exact Or.inl (Or.inr h)
          · rcases List.mem_cons.mp hx with rfl | hxs
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨x, hxs, hxb, rfl⟩

/-- Iterated `rocScanVertsFold` over the first `k` branches of `branches`. -/
def rocScanAllVertsFold (numBr bLen : ℕ) (brIds bArr vOwner : List ℕ) (branches : List (List ℕ)) :
    ℕ → List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) →
    List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)
  | 0, st => st
  | u + 1, st =>
    rocScanVertsFold u (brIds.getD u numBr) numBr bLen bArr vOwner (branches.getD u [])
      (rocScanAllVertsFold numBr bLen brIds bArr vOwner branches u st)

theorem rocScanAllVertsFold_preserves {jn deg numBr bLen : ℕ}
    {brIds bArr vOwner : List ℕ} {branches : List (List ℕ)}
    {gBrOf uMark uList : List ℕ} {ctxV : List (ℕ × ℕ)}
    (hvOwn : ∀ v < jn, bLen ≤ v → 0 < vOwner.getD v 0 ∧ vOwner.getD v 0 - 1 < deg)
    (hbr : ∀ u < branches.length, ∀ v ∈ branches.getD u [], v < jn)
    (hdisj : ∀ u₁ < branches.length, ∀ u₂ < branches.length, u₁ ≠ u₂ →
      Disjoint (branches.getD u₁ []).toFinset (branches.getD u₂ []).toFinset)
    (hgLen : gBrOf.length = jn)
    (hused : UsedStateValid deg uMark uList) :
    ∀ k ≤ branches.length,
      let res := rocScanAllVertsFold numBr bLen brIds bArr vOwner branches k (gBrOf, uMark, uList, ctxV)
      res.1.length = jn ∧
      UsedStateValid deg res.2.1 res.2.2.1 ∧
      (∀ d, ∀ u < k, ∀ v ∈ branches.getD u [], res.1.getD v d = u) ∧
      (∀ d, ∀ v < jn, (∀ u < k, v ∉ branches.getD u []) → res.1.getD v d = gBrOf.getD v d) ∧
      res.2.2.2 = ctxV ++ (List.range k).flatMap (fun u =>
        if brIds.getD u numBr < numBr then
          ((branches.getD u []).filter fun v => decide (v < bLen)).map fun v => (brIds.getD u numBr, bArr.getD v 0)
        else []) ∧
      (∀ i, i ∈ res.2.2.1 ↔ i ∈ uList ∨ ∃ u < k, ∃ v ∈ branches.getD u [], bLen ≤ v ∧ i = vOwner.getD v 0 - 1) := by
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨hgLen, hused, fun _ _ h => by wr_omega, fun _ _ _ _ => rfl, by simp [rocScanAllVertsFold],
      fun _ => by simp [rocScanAllVertsFold]⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (by wr_omega)
    wr_set st := rocScanAllVertsFold numBr bLen brIds bArr vOwner branches k (gBrOf, uMark, uList, ctxV)
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := rocScanVertsFold_preserves (u := k) (g := brIds.getD k numBr)
      (numBr := numBr) (bLen := bLen) (bArr := bArr) hvOwn (hbr k (by wr_omega)) h1 h2 (ctxV := st.2.2.2)
    refine ⟨s1, s2, fun d u hu v hv => ?_, fun d v hv hnot => ?_, ?_, fun i => ?_⟩
    · by_cases huk : u = k
      · subst huk; exact s3 d v hv
      · have hnot_k : v ∉ branches.getD k [] := fun hvk =>
          Finset.disjoint_left.mp (hdisj u (by wr_omega) k (by wr_omega) huk)
            (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hvk)
        simp only [rocScanAllVertsFold]
        rw [s4 d v (hbr u (by wr_omega) v hv) hnot_k]
        exact h3 d u (by wr_omega) v hv
    · simp only [rocScanAllVertsFold]
      rw [s4 d v hv (hnot k (by wr_omega))]
      exact h4 d v hv fun u hu => hnot u (by wr_omega)
    · simp only [rocScanAllVertsFold]
      rw [s5, h5, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · simp only [rocScanAllVertsFold]
      rw [s6 i, h6 i]; constructor
      · rintro ((h | ⟨u, hu, v, hv, hvb, rfl⟩) | ⟨v, hv, hvb, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, by wr_omega, v, hv, hvb, rfl⟩
        · exact Or.inr ⟨k, by wr_omega, v, hv, hvb, rfl⟩
      · rintro (h | ⟨u, hu, v, hv, hvb, rfl⟩)
        · exact Or.inl (Or.inl h)
        · by_cases huk : u = k
          · subst huk; exact Or.inr ⟨v, hv, hvb, rfl⟩
          · exact Or.inl (Or.inr ⟨u, by wr_omega, v, hv, hvb, rfl⟩)

/-- Pure fold for `rocScanOneTreeProg` over a single branch tree edge list `te`. -/
def rocScanTreesFold (g numBr : ℕ) (oeArr eSup : List ℕ) :
    List ℕ → List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) →
    List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
  | [], st => st
  | eid :: es, (uMark, uList, ctxE, trPairs) =>
    let sup := eSup.getD eid 0
    if sup == 0 then
      let ctxE' := if g < numBr then ctxE ++ [(g, oeArr.getD eid 0)] else ctxE
      rocScanTreesFold g numBr oeArr eSup es (uMark, uList, ctxE', trPairs)
    else
      let pi := sup - 1
      let (uMark', uList') := markUsedStep pi uMark uList
      rocScanTreesFold g numBr oeArr eSup es (uMark', uList', ctxE, trPairs ++ [(pi, eid)])

theorem rocScanTreesFold_append (g numBr : ℕ) (oeArr eSup l₁ l₂ : List ℕ) (st) :
    rocScanTreesFold g numBr oeArr eSup (l₁ ++ l₂) st =
      rocScanTreesFold g numBr oeArr eSup l₂
        (rocScanTreesFold g numBr oeArr eSup l₁ st) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons eid es ih =>
    simp only [List.cons_append, rocScanTreesFold]
    split_ifs <;> exact ih _

theorem rocScanTreesFold_preserves {deg jm g numBr : ℕ}
    {oeArr eSup te uMark uList : List ℕ} {ctxE trPairs : List (ℕ × ℕ)}
    (hsLt : ∀ eid < jm, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < deg)
    (hte : ∀ eid ∈ te, eid < jm)
    (hused : UsedStateValid deg uMark uList) :
    let res := rocScanTreesFold g numBr oeArr eSup te (uMark, uList, ctxE, trPairs)
    UsedStateValid deg res.1 res.2.1 ∧
    res.2.2.1 = ctxE ++ (if g < numBr then
      (te.filter fun eid => eSup.getD eid 0 == 0).map fun eid => (g, oeArr.getD eid 0) else []) ∧
    res.2.2.2 = trPairs ++ ((te.filter fun eid => eSup.getD eid 0 != 0).map fun eid => (eSup.getD eid 0 - 1, eid)) ∧
    (∀ i, i ∈ res.2.1 ↔ i ∈ uList ∨ ∃ eid ∈ te, eSup.getD eid 0 ≠ 0 ∧ i = eSup.getD eid 0 - 1) := by
  induction te generalizing uMark uList ctxE trPairs with
  | nil =>
    refine ⟨hused, by simp [rocScanTreesFold], by simp [rocScanTreesFold], fun _ => by simp [rocScanTreesFold]⟩
  | cons eid es ih =>
    have heid_lt : eid < jm := hte eid (List.mem_cons_self ..)
    have hes_lt : ∀ x ∈ es, x < jm := fun x hx => hte x (List.mem_cons_of_mem eid hx)
    simp only [rocScanTreesFold]
    by_cases hs0 : eSup.getD eid 0 = 0
    · simp only [hs0, beq_self_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih hes_lt hused (ctxE := if g < numBr then ctxE ++ [(g, oeArr.getD eid 0)] else ctxE)
      refine ⟨h1, ?_, ?_, fun i => ?_⟩
      · rw [h2]
        by_cases hgn : g < numBr
        · simp only [hgn, ↓reduceIte, List.filter_cons, hs0, beq_self_eq_true, List.map_cons,
            List.append_assoc, List.singleton_append]
        · simp only [hgn, ↓reduceIte, List.append_nil]
      · rw [h3]; simp only [List.filter_cons, hs0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      · rw [h4 i]; constructor
        · rintro (h | ⟨x, hxs, hx0, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, List.mem_cons_of_mem eid hxs, hx0, rfl⟩
        · rintro (h | ⟨x, hx, hx0, rfl⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hx with rfl | hxs
            · exact absurd hs0 hx0
            · exact Or.inr ⟨x, hxs, hx0, rfl⟩
    · have hne_b : (eSup.getD eid 0 == 0) = false := beq_false_of_ne hs0
      have hne_b2 : (eSup.getD eid 0 != 0) = true := bne_iff_ne.mpr hs0
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hused', hused_mem⟩ := markUsedStep_valid hused (hsLt eid heid_lt hs0)
      obtain ⟨h1, h2, h3, h4⟩ := ih hes_lt hused' (ctxE := ctxE) (trPairs := trPairs ++ [(eSup.getD eid 0 - 1, eid)])
      refine ⟨h1, ?_, ?_, fun i => ?_⟩
      · rw [h2]
        by_cases hgn : g < numBr
        · simp only [hgn, ↓reduceIte, List.filter_cons, hne_b, Bool.false_eq_true]
        · simp only [hgn, ↓reduceIte]
      · rw [h3]; simp only [List.filter_cons, hne_b2, ↓reduceIte, List.map_cons, List.append_assoc, List.singleton_append]
      · rw [h4 i, hused_mem i]; constructor
        · rintro ((rfl | h) | ⟨x, hxs, hx0, rfl⟩)
          · exact Or.inr ⟨eid, List.mem_cons_self .., hs0, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, List.mem_cons_of_mem eid hxs, hx0, rfl⟩
        · rintro (h | ⟨x, hx, hx0, rfl⟩)
          · exact Or.inl (Or.inr h)
          · rcases List.mem_cons.mp hx with rfl | hxs
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨x, hxs, hx0, rfl⟩

/-- Iterated `rocScanTreesFold` over the first `k` branch trees. -/
def rocScanAllTreesFold (numBr : ℕ) (brIds oeArr eSup : List ℕ) (trees : List (List ℕ)) :
    ℕ → List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) →
    List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
  | 0, st => st
  | u + 1, st =>
    rocScanTreesFold (brIds.getD u numBr) numBr oeArr eSup (trees.getD u [])
      (rocScanAllTreesFold numBr brIds oeArr eSup trees u st)

theorem rocScanAllTreesFold_preserves {deg jm numBr : ℕ}
    {brIds oeArr eSup : List ℕ} {trees : List (List ℕ)}
    {uMark uList : List ℕ} {ctxE trPairs : List (ℕ × ℕ)}
    (hsLt : ∀ eid < jm, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < deg)
    (htr : ∀ u < trees.length, ∀ eid ∈ trees.getD u [], eid < jm)
    (hused : UsedStateValid deg uMark uList) :
    ∀ k ≤ trees.length,
      let res := rocScanAllTreesFold numBr brIds oeArr eSup trees k (uMark, uList, ctxE, trPairs)
      UsedStateValid deg res.1 res.2.1 ∧
      res.2.2.1 = ctxE ++ (List.range k).flatMap (fun u =>
        if brIds.getD u numBr < numBr then
          ((trees.getD u []).filter fun eid => eSup.getD eid 0 == 0).map fun eid => (brIds.getD u numBr, oeArr.getD eid 0)
        else []) ∧
      res.2.2.2 = trPairs ++ (List.range k).flatMap (fun u =>
        ((trees.getD u []).filter fun eid => eSup.getD eid 0 != 0).map fun eid => (eSup.getD eid 0 - 1, eid)) ∧
      (∀ i, i ∈ res.2.1 ↔ i ∈ uList ∨ ∃ u < k, ∃ eid ∈ trees.getD u [], eSup.getD eid 0 ≠ 0 ∧ i = eSup.getD eid 0 - 1) := by
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨hused, by simp [rocScanAllTreesFold], by simp [rocScanAllTreesFold],
      fun _ => by simp [rocScanAllTreesFold]⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4⟩ := ih (by wr_omega)
    wr_set st := rocScanAllTreesFold numBr brIds oeArr eSup trees k (uMark, uList, ctxE, trPairs)
    obtain ⟨s1, s2, s3, s4⟩ := rocScanTreesFold_preserves (g := brIds.getD k numBr) (numBr := numBr)
      (oeArr := oeArr) hsLt (htr k (by wr_omega)) h1 (ctxE := st.2.2.1) (trPairs := st.2.2.2)
    refine ⟨s1, ?_, ?_, fun i => ?_⟩
    · simp only [rocScanAllTreesFold]
      rw [s2, h2, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · simp only [rocScanAllTreesFold]
      rw [s3, h3, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · simp only [rocScanAllTreesFold]
      rw [s4 i, h4 i]; constructor
      · rintro ((h | ⟨u, hu, eid, heid, hne, rfl⟩) | ⟨eid, heid, hne, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, by wr_omega, eid, heid, hne, rfl⟩
        · exact Or.inr ⟨k, by wr_omega, eid, heid, hne, rfl⟩
      · rintro (h | ⟨u, hu, eid, heid, hne, rfl⟩)
        · exact Or.inl (Or.inl h)
        · by_cases huk : u = k
          · subst huk; exact Or.inr ⟨eid, heid, hne, rfl⟩
          · exact Or.inl (Or.inr ⟨u, by wr_omega, eid, heid, hne, rfl⟩)

/-- Pure fold for `rocScanJoinsProg` over the first `k` join edges `je`. -/
def rocScanJoinsFold (numJn : ℕ) (jnIds oeArr eSup je : List ℕ) :
    ℕ → List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) →
    List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
  | 0, st => st
  | e + 1, st =>
    let (uMark, uList, ctxJ, jnPairs) := rocScanJoinsFold numJn jnIds oeArr eSup je e st
    let eid := je.getD e 0
    let sup := eSup.getD eid 0
    if sup == 0 then
      let g := jnIds.getD e numJn
      let ctxJ' := if g < numJn then ctxJ ++ [(g, oeArr.getD eid 0)] else ctxJ
      (uMark, uList, ctxJ', jnPairs)
    else
      let pi := sup - 1
      let (uMark', uList') := markUsedStep pi uMark uList
      (uMark', uList', ctxJ, jnPairs ++ [(pi, e)])

theorem rocScanJoinsFold_preserves {deg jm numJn : ℕ}
    {jnIds oeArr eSup je uMark uList : List ℕ} {ctxJ jnPairs : List (ℕ × ℕ)}
    (hsLt : ∀ eid < jm, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < deg)
    (hje : ∀ e < je.length, je.getD e 0 < jm)
    (hused : UsedStateValid deg uMark uList) :
    ∀ k ≤ je.length,
      let res := rocScanJoinsFold numJn jnIds oeArr eSup je k (uMark, uList, ctxJ, jnPairs)
      UsedStateValid deg res.1 res.2.1 ∧
      res.2.2.1 = ctxJ ++ ((List.range k).filter (fun e =>
        eSup.getD (je.getD e 0) 0 == 0 && decide (jnIds.getD e numJn < numJn))).map
          (fun e => (jnIds.getD e numJn, oeArr.getD (je.getD e 0) 0)) ∧
      res.2.2.2 = jnPairs ++ ((List.range k).filter (fun e =>
        eSup.getD (je.getD e 0) 0 != 0)).map
          (fun e => (eSup.getD (je.getD e 0) 0 - 1, e)) ∧
      (∀ i, i ∈ res.2.1 ↔ i ∈ uList ∨ ∃ e < k, eSup.getD (je.getD e 0) 0 ≠ 0 ∧ i = eSup.getD (je.getD e 0) 0 - 1) := by
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨hused, by simp [rocScanJoinsFold], by simp [rocScanJoinsFold],
      fun _ => by simp [rocScanJoinsFold]⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4⟩ := ih (by wr_omega)
    wr_set st := rocScanJoinsFold numJn jnIds oeArr eSup je k (uMark, uList, ctxJ, jnPairs)
    wr_set eid := je.getD k 0
    have heid_lt : eid < jm := hje k (by wr_omega)
    simp only [rocScanJoinsFold]
    by_cases hs0 : eSup.getD eid 0 = 0
    · simp only [eid, hs0, beq_self_eq_true, ↓reduceIte]
      refine ⟨h1, ?_, ?_, fun i => ?_⟩
      · by_cases hgn : jnIds.getD k numJn < numJn
        · simp only [hgn, ↓reduceIte]
          rw [h2, List.range_succ, List.filter_append, List.map_append, List.append_assoc]
          congr 1
          simp only [List.filter_cons, List.filter_nil, eid, hs0, beq_self_eq_true,
            decide_eq_true hgn, Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil]
        · simp only [hgn, ↓reduceIte]
          rw [h2, List.range_succ, List.filter_append, List.map_append]
          simp only [List.filter_cons, List.filter_nil, eid, hs0, beq_self_eq_true,
            decide_eq_false hgn, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.append_nil]
      · rw [h3, List.range_succ, List.filter_append, List.map_append]
        simp only [List.filter_cons, List.filter_nil, eid, hs0, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, List.map_nil, List.append_nil]
      · rw [h4 i]; constructor
        · rintro (h | ⟨e, he, hne, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e, by wr_omega, hne, rfl⟩
        · rintro (h | ⟨e, he, hne, rfl⟩)
          · exact Or.inl h
          · by_cases hek : e = k
            · subst hek; exact absurd hs0 hne
            · exact Or.inr ⟨e, by wr_omega, hne, rfl⟩
    · have hne_b : (eSup.getD eid 0 == 0) = false := beq_false_of_ne hs0
      have hne_b2 : (eSup.getD eid 0 != 0) = true := bne_iff_ne.mpr hs0
      simp only [eid, hne_b, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hused', hused_mem⟩ := markUsedStep_valid h1 (hsLt eid heid_lt hs0)
      refine ⟨hused', ?_, ?_, fun i => ?_⟩
      · rw [h2, List.range_succ, List.filter_append, List.map_append]
        simp only [List.filter_cons, List.filter_nil, eid, hne_b, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, List.map_nil, List.append_nil]
      · rw [h3, List.range_succ, List.filter_append, List.map_append, List.append_assoc]
        simp only [List.filter_cons, List.filter_nil, eid, hne_b2, ↓reduceIte,
          List.map_cons, List.map_nil]
      · rw [hused_mem i, h4 i]; constructor
        · rintro (rfl | h | ⟨e, he, hne, rfl⟩)
          · exact Or.inr ⟨k, by wr_omega, hs0, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨e, by wr_omega, hne, rfl⟩
        · rintro (h | ⟨e, he, hne, rfl⟩)
          · exact Or.inr (Or.inl h)
          · by_cases hek : e = k
            · subst hek; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨e, by wr_omega, hne, rfl⟩)

/-! ## Section 2: Branch-Vertex Scanning Procedures -/

wram_def rocScanOneBranchProg (markUsedP pushPairP : ℕ)
    (u, g, numBr, bPtr, bLen, bArrPtr, vOwnerPtr, gBrOfPtr,
     usedMarkPtr, usedListPtr, cntCell, ctxVPairsPtr, ctxVLenCell) {
  len := mem[bPtr]
  p := bPtr + 1
  j := 0
  while j < len {
    v := mem[p]
    mem[gBrOfPtr + v] := u
    if v < bLen {
      if g < numBr {
        ov := mem[bArrPtr + v]
        tmp := pushPairP(g, ov, ctxVPairsPtr, ctxVLenCell)
      } else {
        skip
      }
    } else {
      own := mem[vOwnerPtr + v]
      pi := own - 1
      tmp := markUsedP(pi, usedMarkPtr, usedListPtr, cntCell)
    }
    p := p + 1
    j := j + 1
  }
  return p
}

structure RocScanOneBranchInput where
  jn : ℕ
  deg : ℕ
  vCap : ℕ
  u : ℕ
  g : ℕ
  numBr : ℕ
  bArr : List ℕ
  vOwner : List ℕ
  bv : List ℕ
  gBrOf : List ℕ
  uMark : List ℕ
  uList : List ℕ
  ctxV : List (ℕ × ℕ)
  bPtr : ℕ
  bArrPtr : ℕ
  vOwnerPtr : ℕ
  gBrOfPtr : ℕ
  usedMarkPtr : ℕ
  usedListPtr : ℕ
  cntCell : ℕ
  ctxVPairsPtr : ℕ
  ctxVLenCell : ℕ

def rocScanOneBranchSpec (w : ℕ) : Spec RocScanOneBranchInput where
  pre := fun x args =>
    ⌜args = [x.u, x.g, x.numBr, x.bPtr, x.bArr.length, x.bArrPtr, x.vOwnerPtr, x.gBrOfPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell, x.ctxVPairsPtr, x.ctxVLenCell] ∧
      x.vOwner.length = x.jn ∧
      (∀ v < x.jn, x.bArr.length ≤ v → 0 < x.vOwner.getD v 0 ∧ x.vOwner.getD v 0 - 1 < x.deg) ∧
      (∀ v ∈ x.bv, v < x.jn) ∧
      (∀ v ∈ x.bArr, v < 2 ^ w) ∧
      x.gBrOf.length = x.jn ∧
      UsedStateValid x.deg x.uMark x.uList ∧
      x.ctxV.length + (if x.g < x.numBr then (x.bv.filter fun v => decide (v < x.bArr.length)).length else 0) ≤ x.vCap ∧
      x.bPtr + (encList x.bv).length < 2 ^ w ∧
      x.bArrPtr + x.bArr.length < 2 ^ w ∧
      x.vOwnerPtr + x.jn < 2 ^ w ∧
      x.gBrOfPtr + x.jn < 2 ^ w ∧
      x.usedMarkPtr + x.deg < 2 ^ w ∧
      x.usedListPtr + x.deg < 2 ^ w ∧
      x.cntCell + 1 < 2 ^ w ∧
      x.ctxVPairsPtr + 2 * x.vCap < 2 ^ w ∧
      x.ctxVLenCell + 1 < 2 ^ w ∧
      2 * x.vCap + 2 < 2 ^ w ∧ x.deg + 2 < 2 ^ w ∧
      x.u < 2 ^ w ∧ x.g < 2 ^ w ∧ x.numBr < 2 ^ w ∧
      x.jn < 2 ^ w ∧ x.bArr.length < 2 ^ w ∧ x.bv.length + 2 < 2 ^ w⌝ *
    Assn.list x.bPtr (encList x.bv) *
    Assn.list x.bArrPtr x.bArr *
    Assn.list x.vOwnerPtr x.vOwner *
    Assn.list x.gBrOfPtr x.gBrOf *
    Assn.list x.usedMarkPtr x.uMark *
    Assn.list x.usedListPtr x.uList *
    Assn.block (x.usedListPtr + x.uList.length) (x.deg - x.uList.length) *
    (x.cntCell ↦ x.uList.length) *
    Assn.list x.ctxVPairsPtr (edgeCells x.ctxV) *
    Assn.block (x.ctxVPairsPtr + 2 * x.ctxV.length) (2 * x.vCap - 2 * x.ctxV.length) *
    (x.ctxVLenCell ↦ x.ctxV.length)
  post := fun x args endP =>
    let res := rocScanVertsFold x.u x.g x.numBr x.bArr.length x.bArr x.vOwner x.bv
      (x.gBrOf, x.uMark, x.uList, x.ctxV)
    ⌜args = [x.u, x.g, x.numBr, x.bPtr, x.bArr.length, x.bArrPtr, x.vOwnerPtr, x.gBrOfPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell, x.ctxVPairsPtr, x.ctxVLenCell] ∧
      endP = x.bPtr + (encList x.bv).length⌝ *
    Assn.list x.bPtr (encList x.bv) *
    Assn.list x.bArrPtr x.bArr *
    Assn.list x.vOwnerPtr x.vOwner *
    Assn.list x.gBrOfPtr res.1 *
    Assn.list x.usedMarkPtr res.2.1 *
    Assn.list x.usedListPtr res.2.2.1 *
    Assn.block (x.usedListPtr + res.2.2.1.length) (x.deg - res.2.2.1.length) *
    (x.cntCell ↦ res.2.2.1.length) *
    Assn.list x.ctxVPairsPtr (edgeCells res.2.2.2) *
    Assn.block (x.ctxVPairsPtr + 2 * res.2.2.2.length) (2 * x.vCap - 2 * res.2.2.2.length) *
    (x.ctxVLenCell ↦ res.2.2.2.length)

def rocScanOneBranchCost (len : ℕ) : ℕ :=
  len * (max pushPairCost markUsedCost + 70) + 90

set_option maxHeartbeats 800000 in
theorem rocScanOneBranch_meets {w : ℕ} {prog : Program} {f markUsedP pushPairP : ℕ}
    (hp : prog.procs[f]? = some (rocScanOneBranchProg markUsedP pushPairP))
    (hmark : Meets w prog markUsedP ((markUsedSpec w).withCost fun _ _ => markUsedCost))
    (hpush : Meets w prog pushPairP ((pushPairSpec w).withCost fun _ _ => pushPairCost)) :
    Meets w prog f ((rocScanOneBranchSpec w).withCost fun x _ => rocScanOneBranchCost x.bv.length) := by
  sep_enter x with hvLen hvOwn hbv hbArrW hgLen0 hused0 hvCap hbW hbaW hvoW hgW humW hulW hcW hcvW hclW h2vW hd2W huW hgNW hnbW hjnW hblW hbvW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList x.bv).length = 1 + x.bv.length := by simp [encList]; wr_omega
  sep_step -- len := mem[bPtr]
  have hlen_eq : len = x.bv.length := ‹len = _›
  subst hlen_eq
  sep_step -- p := bPtr + 1
  sep_step -- j := 0
  wr_set perStep := max pushPairCost markUsedCost + 70
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let j := st.1; let v_ := st.2.1; let ov_ := st.2.2.1; let tmp_ := st.2.2.2.1; let own_ := st.2.2.2.2.1; let pi_ := st.2.2.2.2.2
      let cur := rocScanVertsFold x.u x.g x.numBr x.bArr.length x.bArr x.vOwner (x.bv.take j)
        (x.gBrOf, x.uMark, x.uList, x.ctxV)
      ⟨[x.u, x.g, x.numBr, x.bPtr, x.bArr.length, x.bArrPtr, x.vOwnerPtr, x.gBrOfPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell, x.ctxVPairsPtr, x.ctxVLenCell,
        x.bv.length, x.bPtr + 1 + j, j, v_, ov_, tmp_, own_, pi_],
       j ≤ x.bv.length,
       (x.bv.length - j) * perStep + 25,
       [Assn.list x.bPtr (encList x.bv), Assn.list x.bArrPtr x.bArr, Assn.list x.vOwnerPtr x.vOwner,
        Assn.list x.gBrOfPtr cur.1, Assn.list x.usedMarkPtr cur.2.1, Assn.list x.usedListPtr cur.2.2.1,
        Assn.block (x.usedListPtr + cur.2.2.1.length) (x.deg - cur.2.2.1.length),
        x.cntCell ↦ cur.2.2.1.length,
        Assn.list x.ctxVPairsPtr (edgeCells cur.2.2.2),
        Assn.block (x.ctxVPairsPtr + 2 * cur.2.2.2.length) (2 * x.vCap - 2 * cur.2.2.2.length),
        x.ctxVLenCell ↦ cur.2.2.2.length]⟩)
    (fun st => x.bv.length - st.1)
    from (0, 0, 0, 0, 0, 0)
    with ⟨j, v_, ov_, tmp_, own_, pi_⟩
  · have hj_lt : j < x.bv.length := by wr_omega
    wr_set cur := rocScanVertsFold x.u x.g x.numBr x.bArr.length x.bArr x.vOwner (x.bv.take j)
      (x.gBrOf, x.uMark, x.uList, x.ctxV)
    have hcur_pr := rocScanVertsFold_preserves (u := x.u) (g := x.g) (numBr := x.numBr)
      (bLen := x.bArr.length) (bArr := x.bArr) (bv := x.bv.take j) hvOwn
      (fun z hz => hbv z (List.mem_of_mem_take hz)) hgLen0 hused0 (ctxV := x.ctxV)
    have hcur_gLen : cur.1.length = x.jn := hcur_pr.1
    have hcur_used : UsedStateValid x.deg cur.2.1 cur.2.2.1 := hcur_pr.2.1
    wr_set v := x.bv[j]'hj_lt
    have hv_lt : v < x.jn := hbv v (List.getElem_mem hj_lt)
    have henc_get : (encList x.bv)[j + 1]'(by simp [encList]; wr_omega) = v := rfl
    have htake_succ : x.bv.take (j + 1) = x.bv.take j ++ [v] := List.take_succ_eq_append_getElem hj_lt
    have hfold_succ : rocScanVertsFold x.u x.g x.numBr x.bArr.length x.bArr x.vOwner (x.bv.take (j + 1))
        (x.gBrOf, x.uMark, x.uList, x.ctxV) =
        rocScanVertsFold x.u x.g x.numBr x.bArr.length x.bArr x.vOwner [v] cur := by
      rw [htake_succ, rocScanVertsFold_append]
    have hmulZ : ((x.bv.length : ℤ) - (j : ℤ)) * (perStep : ℤ) =
        (perStep : ℤ) + ((x.bv.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (perStep : ℤ) := by
      push_cast; ring
    sep_step -- v := mem[p]
    have hv1_eq : v_1 = v := by rw [‹v_1 = _›]; exact henc_get
    subst hv1_eq
    sep_step -- mem[gBrOfPtr + v] := u
    sep_step -- if v < bLen
    · have hvb : v < x.bArr.length := ‹v < x.bArr.length›
      sep_step -- if g < numBr
      · have hgn : x.g < x.numBr := ‹x.g < x.numBr›
        have hov_get : x.bArr[v]'hvb = x.bArr.getD v 0 := (List.getD_eq_getElem _ _ hvb).symm
        have hov_W : x.bArr[v]'hvb < 2 ^ w := hbArrW _ (List.getElem_mem hvb)
        have hflt_lt : ((x.bv.take j).filter fun z => decide (z < x.bArr.length)).length <
            (x.bv.filter fun z => decide (z < x.bArr.length)).length := by
          have h1 : ((x.bv.take (j + 1)).filter fun z => decide (z < x.bArr.length)).length ≤
              (x.bv.filter fun z => decide (z < x.bArr.length)).length := by
            conv_rhs => rw [← List.take_append_drop (j + 1) x.bv]
            rw [List.filter_append, List.length_append]; wr_omega
          rw [htake_succ, List.filter_append, List.length_append] at h1
          simp only [List.filter_cons, List.filter_nil, decide_eq_true hvb, ↓reduceIte, List.length_singleton] at h1
          wr_omega
        have hcur_ctx_lt : cur.2.2.2.length < x.vCap := by
          have hcur_eq := hcur_pr.2.2.2.2.1
          simp only [hgn, ↓reduceIte] at hcur_eq hvCap
          rw [hcur_eq, List.length_append, List.length_map]
          wr_omega
        sep_step; sep_step -- ov := mem[bArrPtr + v]
        sep_step from (x.vCap, x.g, x.bArr[v]'hvb, cur.2.2.2) -- pushPairP
        sep_step -- p := p + 1
        sep_step -- j := j + 1
        all_goals
          try rw [hfold_succ]
          try rw [hov_get]
          try simp only [rocScanVertsFold, hvb, hgn, ↓reduceIte, List.length_append, List.length_singleton]
          try sep_entail
      · have hgn : ¬ x.g < x.numBr := by wr_omega
        sep_step -- skip
        sep_step -- p := p + 1
        sep_step -- j := j + 1
        all_goals
          try rw [hfold_succ]
          try simp only [rocScanVertsFold, hvb, hgn, ↓reduceIte]
          try sep_entail
    · have hv_ge : x.bArr.length ≤ v := by wr_omega
      have hvb_f : ¬ v < x.bArr.length := by wr_omega
      have hvo_get : x.vOwner[v]'(by wr_omega) = x.vOwner.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      obtain ⟨hown_pos, hpi_lt⟩ := hvOwn v hv_lt hv_ge
      sep_step; sep_step -- own := mem[vOwnerPtr + v]
      sep_step; sep_step -- pi := own - 1
      sep_step from (x.deg, x.vOwner[v]'(by wr_omega) - 1, cur.2.1, cur.2.2.1) -- markUsedP
      sep_step -- p := p + 1
      sep_step -- j := j + 1
      all_goals
        try rw [hfold_succ]
        try rw [hvo_get]
        try simp only [rocScanVertsFold, hvb_f, ↓reduceIte]
        try sep_entail
  · have hj_eq : j = x.bv.length := by wr_omega
    subst hj_eq
    sep_step -- return p
    · rw [List.take_length]; sep_entail
  · dsimp only [perStep]; unfold rocScanOneBranchCost pushPairCost markUsedCost
    simp only [List.take_zero, rocScanVertsFold]; push_cast; sep_entail

wram_def rocScanAllBranchesProg (scanOneBrP : ℕ)
    (bAllPtr, bLen, bArrPtr, vOwnerPtr, brIdsData, numBr, gBrOfPtr,
     usedMarkPtr, usedListPtr, cntCell, ctxVPairsPtr, ctxVLenCell) {
  rN := mem[bAllPtr]
  p := bAllPtr + 1
  u := 0
  while u < rN {
    g := mem[brIdsData + u]
    p := scanOneBrP(u, g, numBr, p, bLen, bArrPtr, vOwnerPtr, gBrOfPtr,
      usedMarkPtr, usedListPtr, cntCell, ctxVPairsPtr, ctxVLenCell)
    u := u + 1
  }
  return p
}

structure RocScanAllBranchesInput where
  jn : ℕ
  deg : ℕ
  vCap : ℕ
  numBr : ℕ
  brIds : List ℕ
  bArr : List ℕ
  vOwner : List ℕ
  branches : List (List ℕ)
  gBrOf : List ℕ
  uMark : List ℕ
  uList : List ℕ
  ctxV : List (ℕ × ℕ)
  bAllPtr : ℕ
  bArrPtr : ℕ
  vOwnerPtr : ℕ
  brIdsData : ℕ
  gBrOfPtr : ℕ
  usedMarkPtr : ℕ
  usedListPtr : ℕ
  cntCell : ℕ
  ctxVPairsPtr : ℕ
  ctxVLenCell : ℕ

def rocScanAllBranchesSpec (w : ℕ) : Spec RocScanAllBranchesInput where
  pre := fun x args =>
    ⌜args = [x.bAllPtr, x.bArr.length, x.bArrPtr, x.vOwnerPtr, x.brIdsData, x.numBr, x.gBrOfPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell, x.ctxVPairsPtr, x.ctxVLenCell] ∧
      x.brIds.length = x.branches.length ∧
      (∀ g ∈ x.brIds, g < 2 ^ w) ∧
      x.vOwner.length = x.jn ∧
      (∀ v < x.jn, x.bArr.length ≤ v → 0 < x.vOwner.getD v 0 ∧ x.vOwner.getD v 0 - 1 < x.deg) ∧
      (∀ u < x.branches.length, ∀ v ∈ x.branches.getD u [], v < x.jn) ∧
      (∀ u₁ < x.branches.length, ∀ u₂ < x.branches.length, u₁ ≠ u₂ →
        Disjoint (x.branches.getD u₁ []).toFinset (x.branches.getD u₂ []).toFinset) ∧
      (∀ v ∈ x.bArr, v < 2 ^ w) ∧
      x.gBrOf.length = x.jn ∧
      UsedStateValid x.deg x.uMark x.uList ∧
      x.ctxV.length + ((List.range x.branches.length).map fun u =>
        if x.brIds.getD u x.numBr < x.numBr then
          ((x.branches.getD u []).filter fun v => decide (v < x.bArr.length)).length
        else 0).sum ≤ x.vCap ∧
      x.bAllPtr + (encLists x.branches).length < 2 ^ w ∧
      x.bArrPtr + x.bArr.length < 2 ^ w ∧
      x.vOwnerPtr + x.jn < 2 ^ w ∧
      x.brIdsData + x.brIds.length < 2 ^ w ∧
      x.gBrOfPtr + x.jn < 2 ^ w ∧
      x.usedMarkPtr + x.deg < 2 ^ w ∧
      x.usedListPtr + x.deg < 2 ^ w ∧
      x.cntCell + 1 < 2 ^ w ∧
      x.ctxVPairsPtr + 2 * x.vCap < 2 ^ w ∧
      x.ctxVLenCell + 1 < 2 ^ w ∧
      2 * x.vCap + 2 < 2 ^ w ∧ x.deg + 2 < 2 ^ w ∧
      x.numBr < 2 ^ w ∧ x.jn < 2 ^ w ∧ x.bArr.length < 2 ^ w ∧
      (encLists x.branches).length + 2 < 2 ^ w⌝ *
    Assn.list x.bAllPtr (encLists x.branches) *
    Assn.list x.bArrPtr x.bArr *
    Assn.list x.vOwnerPtr x.vOwner *
    Assn.list x.brIdsData x.brIds *
    Assn.list x.gBrOfPtr x.gBrOf *
    Assn.list x.usedMarkPtr x.uMark *
    Assn.list x.usedListPtr x.uList *
    Assn.block (x.usedListPtr + x.uList.length) (x.deg - x.uList.length) *
    (x.cntCell ↦ x.uList.length) *
    Assn.list x.ctxVPairsPtr (edgeCells x.ctxV) *
    Assn.block (x.ctxVPairsPtr + 2 * x.ctxV.length) (2 * x.vCap - 2 * x.ctxV.length) *
    (x.ctxVLenCell ↦ x.ctxV.length)
  post := fun x args endP =>
    let res := rocScanAllVertsFold x.numBr x.bArr.length x.brIds x.bArr x.vOwner x.branches
      x.branches.length (x.gBrOf, x.uMark, x.uList, x.ctxV)
    ⌜args = [x.bAllPtr, x.bArr.length, x.bArrPtr, x.vOwnerPtr, x.brIdsData, x.numBr, x.gBrOfPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell, x.ctxVPairsPtr, x.ctxVLenCell] ∧
      endP = x.bAllPtr + (encLists x.branches).length⌝ *
    Assn.list x.bAllPtr (encLists x.branches) *
    Assn.list x.bArrPtr x.bArr *
    Assn.list x.vOwnerPtr x.vOwner *
    Assn.list x.brIdsData x.brIds *
    Assn.list x.gBrOfPtr res.1 *
    Assn.list x.usedMarkPtr res.2.1 *
    Assn.list x.usedListPtr res.2.2.1 *
    Assn.block (x.usedListPtr + res.2.2.1.length) (x.deg - res.2.2.1.length) *
    (x.cntCell ↦ res.2.2.1.length) *
    Assn.list x.ctxVPairsPtr (edgeCells res.2.2.2) *
    Assn.block (x.ctxVPairsPtr + 2 * res.2.2.2.length) (2 * x.vCap - 2 * res.2.2.2.length) *
    (x.ctxVLenCell ↦ res.2.2.2.length)

def rocScanAllBranchesCost (branches : List (List ℕ)) : ℕ :=
  (max pushPairCost markUsedCost + 135) * (encLists branches).length + 80

private lemma range_map_sum_mono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  induction b with
  | zero =>
    have ha : a = 0 := by wr_omega
    subst ha; simp
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; exact le_rfl
    · rw [List.range_succ, List.map_append, List.sum_append]
      exact le_trans (ih (by wr_omega)) (Nat.le_add_right _ _)

set_option maxHeartbeats 800000 in
theorem rocScanAllBranches_meets {w : ℕ} {prog : Program} {f scanOneBrP : ℕ}
    (hp : prog.procs[f]? = some (rocScanAllBranchesProg scanOneBrP))
    (hone : Meets w prog scanOneBrP ((rocScanOneBranchSpec w).withCost fun x _ =>
      rocScanOneBranchCost x.bv.length)) :
    Meets w prog f ((rocScanAllBranchesSpec w).withCost fun x _ =>
      rocScanAllBranchesCost x.branches) := by
  sep_enter x with hbrIdsLen hbrIdsW hvLen hvOwn hbr hdisj hbArrW hgLen0 hused0 hvCap hbAllW hbaW hvoW hbiW hgW humW hulW hcW hcvW hclW h2vW hd2W hnbW hjnW hblW hbeW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hrN_le_enc : x.branches.length + 1 ≤ (encLists x.branches).length := by
    unfold encLists; rw [List.length_cons]
    have : x.branches.length ≤ (x.branches.flatMap encList).length := by
      induction x.branches with | nil => simp | cons l t ih => simp [encList]; wr_omega
    wr_omega
  sep_step -- rN := mem[bAllPtr]
  have hrN_eq : rN = x.branches.length := ‹rN = _›
  subst hrN_eq
  sep_step -- p := bAllPtr + 1
  -- initial cursor equals the prefix offset at index 0
  have hp0 : p = x.bAllPtr + encListsPrefixLen x.branches 0 := by
    rw [‹p = _›]; simp [encListsPrefixLen]
  sep_step -- u := 0
  wr_set Kstep := max pushPairCost markUsedCost + 135
  wr_set cntF : ℕ → ℕ := fun u =>
    if x.brIds.getD u x.numBr < x.numBr then
      ((x.branches.getD u []).filter fun v => decide (v < x.bArr.length)).length
    else 0
  sep_while
    (fun (st : ℕ × ℕ) =>
      let u := st.1; let g_ := st.2
      let pLen := encListsPrefixLen x.branches u
      let cur := rocScanAllVertsFold x.numBr x.bArr.length x.brIds x.bArr x.vOwner x.branches u
        (x.gBrOf, x.uMark, x.uList, x.ctxV)
      ⟨[x.bAllPtr, x.bArr.length, x.bArrPtr, x.vOwnerPtr, x.brIdsData, x.numBr, x.gBrOfPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell, x.ctxVPairsPtr, x.ctxVLenCell,
        x.branches.length, x.bAllPtr + pLen, u, g_],
       u ≤ x.branches.length,
       Kstep * ((encLists x.branches).length - pLen) + 30,
       [Assn.list x.bAllPtr (encLists x.branches), Assn.list x.bArrPtr x.bArr,
        Assn.list x.vOwnerPtr x.vOwner, Assn.list x.brIdsData x.brIds,
        Assn.list x.gBrOfPtr cur.1, Assn.list x.usedMarkPtr cur.2.1, Assn.list x.usedListPtr cur.2.2.1,
        Assn.block (x.usedListPtr + cur.2.2.1.length) (x.deg - cur.2.2.1.length),
        x.cntCell ↦ cur.2.2.1.length,
        Assn.list x.ctxVPairsPtr (edgeCells cur.2.2.2),
        Assn.block (x.ctxVPairsPtr + 2 * cur.2.2.2.length) (2 * x.vCap - 2 * cur.2.2.2.length),
        x.ctxVLenCell ↦ cur.2.2.2.length]⟩)
    (fun st => x.branches.length - st.1)
    from (0, 0)
    with ⟨u, g_⟩
  · have hu_lt : u < x.branches.length := by wr_omega
    wr_set bv := x.branches[u]'hu_lt
    have hbv_eq : x.branches.getD u [] = bv := List.getD_eq_getElem _ _ hu_lt
    have hgi_eq : x.brIds[u]'(by wr_omega) = x.brIds.getD u x.numBr := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hgi_W : x.brIds.getD u x.numBr < 2 ^ w := by rw [← hgi_eq]; exact hbrIdsW _ (List.getElem_mem _)
    wr_set cur := rocScanAllVertsFold x.numBr x.bArr.length x.brIds x.bArr x.vOwner x.branches u
      (x.gBrOf, x.uMark, x.uList, x.ctxV)
    have hcur_pr := rocScanAllVertsFold_preserves (numBr := x.numBr) (bLen := x.bArr.length)
      (brIds := x.brIds) (bArr := x.bArr) hvOwn hbr hdisj hgLen0 hused0 u (by wr_omega) (ctxV := x.ctxV)
    have hsp := roc_encLists_split x.branches hu_lt
    wr_set bPre := x.branches.length :: (x.branches.take u).flatMap encList
    wr_set bSuf := (x.branches.drop (u + 1)).flatMap encList
    have hbPre_len : bPre.length = encListsPrefixLen x.branches u := by simp [bPre, encListsPrefixLen]; wr_omega
    have hb_rejoin : Assn.list x.bAllPtr bPre *
        Assn.list (x.bAllPtr + encListsPrefixLen x.branches u) (encList bv) *
        Assn.list (x.bAllPtr + encListsPrefixLen x.branches u + (encList bv).length) bSuf =
        Assn.list x.bAllPtr (encLists x.branches) := by
      rw [hsp, Assn.list_append, Assn.list_append, hbPre_len]
      simp only [List.length_append, hbPre_len, ← Nat.add_assoc]; rfl
    have hpLen_succ : encListsPrefixLen x.branches (u + 1) = encListsPrefixLen x.branches u + (encList bv).length := by
      have hts := List.take_succ_eq_append_getElem hu_lt
      simp only [encListsPrefixLen, hts, List.flatMap_append, List.flatMap_singleton, List.length_append, bv]
      wr_omega
    have hpLen_le : encListsPrefixLen x.branches (u + 1) ≤ (encLists x.branches).length := by
      have hlen : (encLists x.branches).length = bPre.length + (encList bv).length + bSuf.length := by
        rw [hsp, List.length_append, List.length_append]
      wr_omega
    have henc_bv_len : (encList bv).length = bv.length + 1 := by simp [encList]
    have hbv_lt : ∀ v ∈ bv, v < x.jn := fun v hv => hbr u hu_lt v (hbv_eq.symm ▸ hv)
    have hcur_gLen : cur.1.length = x.jn := hcur_pr.1
    have hcur_used : UsedStateValid x.deg cur.2.1 cur.2.2.1 := hcur_pr.2.1
    have hbv_ptr_W : x.bAllPtr + encListsPrefixLen x.branches u + (encList bv).length < 2 ^ w := by wr_omega
    have hbv_len_W : bv.length + 2 < 2 ^ w := by wr_omega
    have hcur_ctx_len : cur.2.2.2.length = x.ctxV.length + ((List.range u).map cntF).sum := by
      rw [hcur_pr.2.2.2.2.1, List.length_append, List.length_flatMap]
      congr 1; congr 1
      apply List.map_congr_left
      intro k _
      dsimp only [cntF]
      split_ifs <;> simp
    have hcap_u : cur.2.2.2.length + (if x.brIds.getD u x.numBr < x.numBr then
        (bv.filter fun v => decide (v < x.bArr.length)).length else 0) ≤ x.vCap := by
      rw [hcur_ctx_len]
      have hsum_succ : ((List.range u).map cntF).sum + cntF u = ((List.range (u + 1)).map cntF).sum := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hle_tot := range_map_sum_mono cntF (show u + 1 ≤ x.branches.length by wr_omega)
      have hcu : cntF u = if x.brIds.getD u x.numBr < x.numBr then
          (bv.filter fun v => decide (v < x.bArr.length)).length else 0 := by
        dsimp only [cntF]; rw [hbv_eq]
      wr_omega
    have hcost_eq : (Kstep : ℤ) * (((encLists x.branches).length : ℤ) - (encListsPrefixLen x.branches u : ℤ)) =
        (Kstep : ℤ) * ((encList bv).length : ℤ) +
        (Kstep : ℤ) * (((encLists x.branches).length : ℤ) - (encListsPrefixLen x.branches (u + 1) : ℤ)) := by
      rw [hpLen_succ]; push_cast; ring
    sep_step -- g := mem[brIdsData + u]
    have hg1_eq : g = x.brIds.getD u x.numBr := by rw [‹g = _›]; exact hgi_eq
    subst hg1_eq
    sep_apply hb_rejoin.symm
    let oneIn : RocScanOneBranchInput := {
      jn := x.jn, deg := x.deg, vCap := x.vCap, u := u, g := x.brIds.getD u x.numBr,
      numBr := x.numBr, bArr := x.bArr, vOwner := x.vOwner, bv := bv,
      gBrOf := cur.1, uMark := cur.2.1, uList := cur.2.2.1, ctxV := cur.2.2.2,
      bPtr := x.bAllPtr + encListsPrefixLen x.branches u, bArrPtr := x.bArrPtr,
      vOwnerPtr := x.vOwnerPtr, gBrOfPtr := x.gBrOfPtr,
      usedMarkPtr := x.usedMarkPtr, usedListPtr := x.usedListPtr, cntCell := x.cntCell,
      ctxVPairsPtr := x.ctxVPairsPtr, ctxVLenCell := x.ctxVLenCell
    }
    sep_step from oneIn -- scanOneBrP
    have hp_eq : p_1 = x.bAllPtr + encListsPrefixLen x.branches u + (encList bv).length := ‹p_1 = _›
    sep_apply hb_rejoin
    sep_step -- u := u + 1
    all_goals
      try (rw [hp_eq, hpLen_succ]; rfl)
      try (dsimp only [oneIn]; simp only [rocScanAllVertsFold, hbv_eq]; rfl)
      try (have hle_step : rocScanOneBranchCost bv.length + 45 ≤ Kstep * (encList bv).length := by
             dsimp only [Kstep]; unfold rocScanOneBranchCost pushPairCost markUsedCost
             have hmax : max 50 60 = 60 := by decide
             rw [hmax, henc_bv_len]
             have : (60 + 135) * (bv.length + 1) = (60 + 135) * bv.length + (60 + 135) := by ring
             wr_omega
           have hleZ : (rocScanOneBranchCost bv.length : ℤ) + 45 ≤ (Kstep : ℤ) * (encList bv).length := by
             exact_mod_cast hle_step
           dsimp only [oneIn]
           simp only [rocScanAllVertsFold, hbv_eq]
           sep_entail)
  · have hu_eq : u = x.branches.length := by wr_omega
    subst hu_eq
    have hpFull : encListsPrefixLen x.branches x.branches.length = (encLists x.branches).length := by
      simp [encListsPrefixLen, encLists]; wr_omega
    sep_step -- return p
    all_goals
      try rw [hpFull]
      try wr_omega
  · dsimp only [Kstep]; unfold rocScanAllBranchesCost
    have hp0 : encListsPrefixLen x.branches 0 = 1 := by simp [encListsPrefixLen]
    simp only [hp0, rocScanAllVertsFold]
    have hmul : (max pushPairCost markUsedCost + 135) * ((encLists x.branches).length - 1) ≤
        (max pushPairCost markUsedCost + 135) * (encLists x.branches).length :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    sep_entail

/-! ## Section 3: Branch-Tree Scanning Procedures -/

wram_def rocScanOneTreeProg (markUsedP pushPairP : ℕ)
    (g, numBr, tPtr, oeArrPtr, eSupPtr, usedMarkPtr, usedListPtr, cntCell,
     ctxEPairsPtr, ctxELenCell, trPairsPtr, trLenCell) {
  len := mem[tPtr]
  p := tPtr + 1
  j := 0
  while j < len {
    eid := mem[p]
    sup := mem[eSupPtr + eid]
    if sup == 0 {
      if g < numBr {
        oe := mem[oeArrPtr + eid]
        tmp := pushPairP(g, oe, ctxEPairsPtr, ctxELenCell)
      } else {
        skip
      }
    } else {
      pi := sup - 1
      tmp := markUsedP(pi, usedMarkPtr, usedListPtr, cntCell)
      tmp := pushPairP(pi, eid, trPairsPtr, trLenCell)
    }
    p := p + 1
    j := j + 1
  }
  return p
}

structure RocScanOneTreeInput where
  deg : ℕ
  jm : ℕ
  eCap : ℕ
  trCap : ℕ
  g : ℕ
  numBr : ℕ
  oeArr : List ℕ
  eSup : List ℕ
  te : List ℕ
  uMark : List ℕ
  uList : List ℕ
  ctxE : List (ℕ × ℕ)
  trPairs : List (ℕ × ℕ)
  tPtr : ℕ
  oeArrPtr : ℕ
  eSupPtr : ℕ
  usedMarkPtr : ℕ
  usedListPtr : ℕ
  cntCell : ℕ
  ctxEPairsPtr : ℕ
  ctxELenCell : ℕ
  trPairsPtr : ℕ
  trLenCell : ℕ

def rocScanOneTreeSpec (w : ℕ) : Spec RocScanOneTreeInput where
  pre := fun x args =>
    ⌜args = [x.g, x.numBr, x.tPtr, x.oeArrPtr, x.eSupPtr, x.usedMarkPtr, x.usedListPtr, x.cntCell,
        x.ctxEPairsPtr, x.ctxELenCell, x.trPairsPtr, x.trLenCell] ∧
      x.eSup.length = x.jm ∧
      (∀ eid < x.jm, x.eSup.getD eid 0 = 0 → eid < x.oeArr.length) ∧
      (∀ eid < x.jm, x.eSup.getD eid 0 ≠ 0 → x.eSup.getD eid 0 - 1 < x.deg) ∧
      (∀ eid ∈ x.te, eid < x.jm) ∧
      (∀ e ∈ x.oeArr, e < 2 ^ w) ∧
      UsedStateValid x.deg x.uMark x.uList ∧
      x.ctxE.length + (if x.g < x.numBr then (x.te.filter fun eid => x.eSup.getD eid 0 == 0).length else 0) ≤ x.eCap ∧
      x.trPairs.length + (x.te.filter fun eid => x.eSup.getD eid 0 != 0).length ≤ x.trCap ∧
      x.tPtr + (encList x.te).length < 2 ^ w ∧
      x.oeArrPtr + x.oeArr.length < 2 ^ w ∧
      x.eSupPtr + x.jm < 2 ^ w ∧
      x.usedMarkPtr + x.deg < 2 ^ w ∧
      x.usedListPtr + x.deg < 2 ^ w ∧
      x.cntCell + 1 < 2 ^ w ∧
      x.ctxEPairsPtr + 2 * x.eCap < 2 ^ w ∧
      x.ctxELenCell + 1 < 2 ^ w ∧
      x.trPairsPtr + 2 * x.trCap < 2 ^ w ∧
      x.trLenCell + 1 < 2 ^ w ∧
      2 * x.eCap + 2 < 2 ^ w ∧ 2 * x.trCap + 2 < 2 ^ w ∧
      x.deg + 2 < 2 ^ w ∧ x.g < 2 ^ w ∧ x.numBr < 2 ^ w ∧
      x.jm < 2 ^ w ∧ x.te.length + 2 < 2 ^ w⌝ *
    Assn.list x.tPtr (encList x.te) *
    Assn.list x.oeArrPtr x.oeArr *
    Assn.list x.eSupPtr x.eSup *
    Assn.list x.usedMarkPtr x.uMark *
    Assn.list x.usedListPtr x.uList *
    Assn.block (x.usedListPtr + x.uList.length) (x.deg - x.uList.length) *
    (x.cntCell ↦ x.uList.length) *
    Assn.list x.ctxEPairsPtr (edgeCells x.ctxE) *
    Assn.block (x.ctxEPairsPtr + 2 * x.ctxE.length) (2 * x.eCap - 2 * x.ctxE.length) *
    (x.ctxELenCell ↦ x.ctxE.length) *
    Assn.list x.trPairsPtr (edgeCells x.trPairs) *
    Assn.block (x.trPairsPtr + 2 * x.trPairs.length) (2 * x.trCap - 2 * x.trPairs.length) *
    (x.trLenCell ↦ x.trPairs.length)
  post := fun x args endP =>
    let res := rocScanTreesFold x.g x.numBr x.oeArr x.eSup x.te (x.uMark, x.uList, x.ctxE, x.trPairs)
    ⌜args = [x.g, x.numBr, x.tPtr, x.oeArrPtr, x.eSupPtr, x.usedMarkPtr, x.usedListPtr, x.cntCell,
        x.ctxEPairsPtr, x.ctxELenCell, x.trPairsPtr, x.trLenCell] ∧
      endP = x.tPtr + (encList x.te).length⌝ *
    Assn.list x.tPtr (encList x.te) *
    Assn.list x.oeArrPtr x.oeArr *
    Assn.list x.eSupPtr x.eSup *
    Assn.list x.usedMarkPtr res.1 *
    Assn.list x.usedListPtr res.2.1 *
    Assn.block (x.usedListPtr + res.2.1.length) (x.deg - res.2.1.length) *
    (x.cntCell ↦ res.2.1.length) *
    Assn.list x.ctxEPairsPtr (edgeCells res.2.2.1) *
    Assn.block (x.ctxEPairsPtr + 2 * res.2.2.1.length) (2 * x.eCap - 2 * res.2.2.1.length) *
    (x.ctxELenCell ↦ res.2.2.1.length) *
    Assn.list x.trPairsPtr (edgeCells res.2.2.2) *
    Assn.block (x.trPairsPtr + 2 * res.2.2.2.length) (2 * x.trCap - 2 * res.2.2.2.length) *
    (x.trLenCell ↦ res.2.2.2.length)

def rocScanOneTreeCost (len : ℕ) : ℕ :=
  len * (markUsedCost + pushPairCost + 70) + 90

set_option maxHeartbeats 800000 in
theorem rocScanOneTree_meets {w : ℕ} {prog : Program} {f markUsedP pushPairP : ℕ}
    (hp : prog.procs[f]? = some (rocScanOneTreeProg markUsedP pushPairP))
    (hmark : Meets w prog markUsedP ((markUsedSpec w).withCost fun _ _ => markUsedCost))
    (hpush : Meets w prog pushPairP ((pushPairSpec w).withCost fun _ _ => pushPairCost)) :
    Meets w prog f ((rocScanOneTreeSpec w).withCost fun x _ => rocScanOneTreeCost x.te.length) := by
  sep_enter x with hsLen hs0Lt hsLt hte hoeW hused0 heCap htrCap htW hoeW2 hsW humW hulW hcW hceW hcelW htrW htrlW h2eW h2tW hd2W hgW hnbW hjmW hteW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList x.te).length = 1 + x.te.length := by simp [encList]; wr_omega
  sep_step -- len := mem[tPtr]
  have hlen_eq : len = x.te.length := ‹len = _›
  subst hlen_eq
  sep_step -- p := tPtr + 1
  sep_step -- j := 0
  wr_set perStep := markUsedCost + pushPairCost + 70
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let j := st.1; let eid_ := st.2.1; let sup_ := st.2.2.1; let oe_ := st.2.2.2.1; let tmp_ := st.2.2.2.2.1; let pi_ := st.2.2.2.2.2
      let cur := rocScanTreesFold x.g x.numBr x.oeArr x.eSup (x.te.take j) (x.uMark, x.uList, x.ctxE, x.trPairs)
      ⟨[x.g, x.numBr, x.tPtr, x.oeArrPtr, x.eSupPtr, x.usedMarkPtr, x.usedListPtr, x.cntCell,
        x.ctxEPairsPtr, x.ctxELenCell, x.trPairsPtr, x.trLenCell,
        x.te.length, x.tPtr + 1 + j, j, eid_, sup_, oe_, tmp_, pi_],
       j ≤ x.te.length,
       (x.te.length - j) * perStep + 25,
       [Assn.list x.tPtr (encList x.te), Assn.list x.oeArrPtr x.oeArr, Assn.list x.eSupPtr x.eSup,
        Assn.list x.usedMarkPtr cur.1, Assn.list x.usedListPtr cur.2.1,
        Assn.block (x.usedListPtr + cur.2.1.length) (x.deg - cur.2.1.length),
        x.cntCell ↦ cur.2.1.length,
        Assn.list x.ctxEPairsPtr (edgeCells cur.2.2.1),
        Assn.block (x.ctxEPairsPtr + 2 * cur.2.2.1.length) (2 * x.eCap - 2 * cur.2.2.1.length),
        x.ctxELenCell ↦ cur.2.2.1.length,
        Assn.list x.trPairsPtr (edgeCells cur.2.2.2),
        Assn.block (x.trPairsPtr + 2 * cur.2.2.2.length) (2 * x.trCap - 2 * cur.2.2.2.length),
        x.trLenCell ↦ cur.2.2.2.length]⟩)
    (fun st => x.te.length - st.1)
    from (0, 0, 0, 0, 0, 0)
    with ⟨j, eid_, sup_, oe_, tmp_, pi_⟩
  · have hj_lt : j < x.te.length := by wr_omega
    wr_set cur := rocScanTreesFold x.g x.numBr x.oeArr x.eSup (x.te.take j) (x.uMark, x.uList, x.ctxE, x.trPairs)
    have hcur_pr := rocScanTreesFold_preserves (g := x.g) (numBr := x.numBr) (oeArr := x.oeArr)
      (te := x.te.take j) hsLt (fun z hz => hte z (List.mem_of_mem_take hz)) hused0 (ctxE := x.ctxE) (trPairs := x.trPairs)
    have hcur_used : UsedStateValid x.deg cur.1 cur.2.1 := hcur_pr.1
    wr_set eid := x.te[j]'hj_lt
    have heid_lt : eid < x.jm := hte eid (List.getElem_mem hj_lt)
    have henc_get : (encList x.te)[j + 1]'(by simp [encList]; wr_omega) = eid := rfl
    have hsup_get : x.eSup[eid]'(by wr_omega) = x.eSup.getD eid 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have htake_succ : x.te.take (j + 1) = x.te.take j ++ [eid] := List.take_succ_eq_append_getElem hj_lt
    have hfold_succ : rocScanTreesFold x.g x.numBr x.oeArr x.eSup (x.te.take (j + 1))
        (x.uMark, x.uList, x.ctxE, x.trPairs) =
        rocScanTreesFold x.g x.numBr x.oeArr x.eSup [eid] cur := by
      rw [htake_succ, rocScanTreesFold_append]
    have hmulZ : ((x.te.length : ℤ) - (j : ℤ)) * (perStep : ℤ) =
        (perStep : ℤ) + ((x.te.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (perStep : ℤ) := by
      push_cast; ring
    sep_step -- eid := mem[p]
    have heid1_eq : eid_1 = eid := by rw [‹eid_1 = _›]; exact henc_get
    subst heid1_eq
    sep_step -- sup := mem[eSupPtr + eid]
    sep_step -- if sup == 0
    · have hs0 : x.eSup.getD eid 0 = 0 := by rw [← hsup_get]; wr_omega
      have heid_oe : eid < x.oeArr.length := hs0Lt eid heid_lt hs0
      sep_step -- if g < numBr
      · have hgn : x.g < x.numBr := ‹x.g < x.numBr›
        have hoe_get : x.oeArr[eid]'heid_oe = x.oeArr.getD eid 0 := (List.getD_eq_getElem _ _ heid_oe).symm
        have hoe_val_W : x.oeArr[eid]'heid_oe < 2 ^ w := hoeW _ (List.getElem_mem heid_oe)
        have hflt_lt : ((x.te.take j).filter fun z => x.eSup.getD z 0 == 0).length <
            (x.te.filter fun z => x.eSup.getD z 0 == 0).length := by
          have h1 : ((x.te.take (j + 1)).filter fun z => x.eSup.getD z 0 == 0).length ≤
              (x.te.filter fun z => x.eSup.getD z 0 == 0).length := by
            conv_rhs => rw [← List.take_append_drop (j + 1) x.te]
            rw [List.filter_append, List.length_append]; wr_omega
          rw [htake_succ, List.filter_append, List.length_append] at h1
          simp only [List.filter_cons, List.filter_nil, hs0, beq_self_eq_true, ↓reduceIte, List.length_singleton] at h1
          wr_omega
        have hcur_e_lt : cur.2.2.1.length < x.eCap := by
          have hcur_eq := hcur_pr.2.1
          simp only [hgn, ↓reduceIte] at hcur_eq heCap
          rw [hcur_eq, List.length_append, List.length_map]
          wr_omega
        sep_step; sep_step -- oe := mem[oeArrPtr + eid]
        sep_step from (x.eCap, x.g, x.oeArr[eid]'heid_oe, cur.2.2.1) -- pushPairP
        sep_step -- p := p + 1
        sep_step -- j := j + 1
        all_goals
          try rw [hfold_succ]
          try rw [hoe_get]
          try simp only [rocScanTreesFold, hs0, beq_self_eq_true, hgn, ↓reduceIte, List.length_append, List.length_singleton]
          try sep_entail
      · have hgn : ¬ x.g < x.numBr := by wr_omega
        sep_step -- skip
        sep_step -- p := p + 1
        sep_step -- j := j + 1
        all_goals
          try rw [hfold_succ]
          try simp only [rocScanTreesFold, hs0, beq_self_eq_true, hgn, ↓reduceIte]
          try sep_entail
    · have hsne : x.eSup.getD eid 0 ≠ 0 := by rw [← hsup_get]; wr_omega
      have hpi_lt : x.eSup.getD eid 0 - 1 < x.deg := hsLt eid heid_lt hsne
      have hflt_lt : ((x.te.take j).filter fun z => x.eSup.getD z 0 != 0).length <
          (x.te.filter fun z => x.eSup.getD z 0 != 0).length := by
        have h1 : ((x.te.take (j + 1)).filter fun z => x.eSup.getD z 0 != 0).length ≤
            (x.te.filter fun z => x.eSup.getD z 0 != 0).length := by
          conv_rhs => rw [← List.take_append_drop (j + 1) x.te]
          rw [List.filter_append, List.length_append]; wr_omega
        rw [htake_succ, List.filter_append, List.length_append] at h1
        simp only [List.filter_cons, List.filter_nil, bne_iff_ne.mpr hsne, ↓reduceIte, List.length_singleton] at h1
        wr_omega
      have hcur_tr_lt : cur.2.2.2.length < x.trCap := by
        rw [hcur_pr.2.2.1, List.length_append, List.length_map]
        wr_omega
      sep_step; sep_step -- pi := sup - 1
      sep_step; sep_step from (x.deg, x.eSup[eid]'(by wr_omega) - 1, cur.1, cur.2.1) -- markUsedP
      sep_step from (x.trCap, x.eSup[eid]'(by wr_omega) - 1, eid, cur.2.2.2) -- pushPairP
      sep_step -- p := p + 1
      sep_step -- j := j + 1
      all_goals
        try rw [hfold_succ]
        try rw [hsup_get]
        try simp only [rocScanTreesFold, beq_false_of_ne hsne, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
        try sep_entail
  · have hj_eq : j = x.te.length := by wr_omega
    subst hj_eq
    sep_step -- return p
    · rw [List.take_length]; sep_entail
  · dsimp only [perStep]; unfold rocScanOneTreeCost markUsedCost pushPairCost
    simp only [List.take_zero, rocScanTreesFold]; push_cast; sep_entail

wram_def rocScanAllTreesProg (scanOneTrP : ℕ)
    (tAllPtr, brIdsData, numBr, oeArrPtr, eSupPtr, usedMarkPtr, usedListPtr, cntCell,
     ctxEPairsPtr, ctxELenCell, trPairsPtr, trLenCell) {
  rN := mem[tAllPtr]
  p := tAllPtr + 1
  u := 0
  while u < rN {
    g := mem[brIdsData + u]
    p := scanOneTrP(g, numBr, p, oeArrPtr, eSupPtr, usedMarkPtr, usedListPtr, cntCell,
      ctxEPairsPtr, ctxELenCell, trPairsPtr, trLenCell)
    u := u + 1
  }
  return p
}

structure RocScanAllTreesInput where
  deg : ℕ
  jm : ℕ
  eCap : ℕ
  trCap : ℕ
  numBr : ℕ
  brIds : List ℕ
  oeArr : List ℕ
  eSup : List ℕ
  trees : List (List ℕ)
  uMark : List ℕ
  uList : List ℕ
  ctxE : List (ℕ × ℕ)
  trPairs : List (ℕ × ℕ)
  tAllPtr : ℕ
  brIdsData : ℕ
  oeArrPtr : ℕ
  eSupPtr : ℕ
  usedMarkPtr : ℕ
  usedListPtr : ℕ
  cntCell : ℕ
  ctxEPairsPtr : ℕ
  ctxELenCell : ℕ
  trPairsPtr : ℕ
  trLenCell : ℕ

def rocScanAllTreesSpec (w : ℕ) : Spec RocScanAllTreesInput where
  pre := fun x args =>
    ⌜args = [x.tAllPtr, x.brIdsData, x.numBr, x.oeArrPtr, x.eSupPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell,
        x.ctxEPairsPtr, x.ctxELenCell, x.trPairsPtr, x.trLenCell] ∧
      x.brIds.length = x.trees.length ∧
      (∀ g ∈ x.brIds, g < 2 ^ w) ∧
      x.eSup.length = x.jm ∧
      (∀ eid < x.jm, x.eSup.getD eid 0 = 0 → eid < x.oeArr.length) ∧
      (∀ eid < x.jm, x.eSup.getD eid 0 ≠ 0 → x.eSup.getD eid 0 - 1 < x.deg) ∧
      (∀ u < x.trees.length, ∀ eid ∈ x.trees.getD u [], eid < x.jm) ∧
      (∀ e ∈ x.oeArr, e < 2 ^ w) ∧
      UsedStateValid x.deg x.uMark x.uList ∧
      x.ctxE.length + ((List.range x.trees.length).map fun u =>
        if x.brIds.getD u x.numBr < x.numBr then
          ((x.trees.getD u []).filter fun eid => x.eSup.getD eid 0 == 0).length
        else 0).sum ≤ x.eCap ∧
      x.trPairs.length + ((List.range x.trees.length).map fun u =>
        ((x.trees.getD u []).filter fun eid => x.eSup.getD eid 0 != 0).length).sum ≤ x.trCap ∧
      x.tAllPtr + (encLists x.trees).length < 2 ^ w ∧
      x.brIdsData + x.brIds.length < 2 ^ w ∧
      x.oeArrPtr + x.oeArr.length < 2 ^ w ∧
      x.eSupPtr + x.jm < 2 ^ w ∧
      x.usedMarkPtr + x.deg < 2 ^ w ∧
      x.usedListPtr + x.deg < 2 ^ w ∧
      x.cntCell + 1 < 2 ^ w ∧
      x.ctxEPairsPtr + 2 * x.eCap < 2 ^ w ∧
      x.ctxELenCell + 1 < 2 ^ w ∧
      x.trPairsPtr + 2 * x.trCap < 2 ^ w ∧
      x.trLenCell + 1 < 2 ^ w ∧
      2 * x.eCap + 2 < 2 ^ w ∧ 2 * x.trCap + 2 < 2 ^ w ∧
      x.deg + 2 < 2 ^ w ∧ x.numBr < 2 ^ w ∧ x.jm < 2 ^ w ∧
      (encLists x.trees).length + 2 < 2 ^ w⌝ *
    Assn.list x.tAllPtr (encLists x.trees) *
    Assn.list x.brIdsData x.brIds *
    Assn.list x.oeArrPtr x.oeArr *
    Assn.list x.eSupPtr x.eSup *
    Assn.list x.usedMarkPtr x.uMark *
    Assn.list x.usedListPtr x.uList *
    Assn.block (x.usedListPtr + x.uList.length) (x.deg - x.uList.length) *
    (x.cntCell ↦ x.uList.length) *
    Assn.list x.ctxEPairsPtr (edgeCells x.ctxE) *
    Assn.block (x.ctxEPairsPtr + 2 * x.ctxE.length) (2 * x.eCap - 2 * x.ctxE.length) *
    (x.ctxELenCell ↦ x.ctxE.length) *
    Assn.list x.trPairsPtr (edgeCells x.trPairs) *
    Assn.block (x.trPairsPtr + 2 * x.trPairs.length) (2 * x.trCap - 2 * x.trPairs.length) *
    (x.trLenCell ↦ x.trPairs.length)
  post := fun x args endP =>
    let res := rocScanAllTreesFold x.numBr x.brIds x.oeArr x.eSup x.trees x.trees.length
      (x.uMark, x.uList, x.ctxE, x.trPairs)
    ⌜args = [x.tAllPtr, x.brIdsData, x.numBr, x.oeArrPtr, x.eSupPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell,
        x.ctxEPairsPtr, x.ctxELenCell, x.trPairsPtr, x.trLenCell] ∧
      endP = x.tAllPtr + (encLists x.trees).length⌝ *
    Assn.list x.tAllPtr (encLists x.trees) *
    Assn.list x.brIdsData x.brIds *
    Assn.list x.oeArrPtr x.oeArr *
    Assn.list x.eSupPtr x.eSup *
    Assn.list x.usedMarkPtr res.1 *
    Assn.list x.usedListPtr res.2.1 *
    Assn.block (x.usedListPtr + res.2.1.length) (x.deg - res.2.1.length) *
    (x.cntCell ↦ res.2.1.length) *
    Assn.list x.ctxEPairsPtr (edgeCells res.2.2.1) *
    Assn.block (x.ctxEPairsPtr + 2 * res.2.2.1.length) (2 * x.eCap - 2 * res.2.2.1.length) *
    (x.ctxELenCell ↦ res.2.2.1.length) *
    Assn.list x.trPairsPtr (edgeCells res.2.2.2) *
    Assn.block (x.trPairsPtr + 2 * res.2.2.2.length) (2 * x.trCap - 2 * res.2.2.2.length) *
    (x.trLenCell ↦ res.2.2.2.length)

def rocScanAllTreesCost (trees : List (List ℕ)) : ℕ :=
  (markUsedCost + pushPairCost + 135) * (encLists trees).length + 80

set_option maxHeartbeats 800000 in
theorem rocScanAllTrees_meets {w : ℕ} {prog : Program} {f scanOneTrP : ℕ}
    (hp : prog.procs[f]? = some (rocScanAllTreesProg scanOneTrP))
    (hone : Meets w prog scanOneTrP ((rocScanOneTreeSpec w).withCost fun x _ =>
      rocScanOneTreeCost x.te.length)) :
    Meets w prog f ((rocScanAllTreesSpec w).withCost fun x _ =>
      rocScanAllTreesCost x.trees) := by
  sep_enter x with hbrIdsLen hbrIdsW hsLen hs0Lt hsLt htr hoeW hused0 heCap htrCap htAllW hbiW hoeW2 hsW humW hulW hcW hceW hcelW htrW htrlW h2eW h2tW hd2W hnbW hjmW hteW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hrN_le_enc : x.trees.length + 1 ≤ (encLists x.trees).length := by
    unfold encLists; rw [List.length_cons]
    have : x.trees.length ≤ (x.trees.flatMap encList).length := by
      induction x.trees with | nil => simp | cons l t ih => simp [encList]; wr_omega
    wr_omega
  sep_step -- rN := mem[tAllPtr]
  have hrN_eq : rN = x.trees.length := ‹rN = _›
  subst hrN_eq
  sep_step -- p := tAllPtr + 1
  -- initial cursor equals the prefix offset at index 0
  have hp0 : p = x.tAllPtr + encListsPrefixLen x.trees 0 := by
    rw [‹p = _›]; simp [encListsPrefixLen]
  sep_step -- u := 0
  wr_set Kstep := markUsedCost + pushPairCost + 135
  wr_set cntE : ℕ → ℕ := fun u =>
    if x.brIds.getD u x.numBr < x.numBr then
      ((x.trees.getD u []).filter fun eid => x.eSup.getD eid 0 == 0).length
    else 0
  wr_set cntTr : ℕ → ℕ := fun u =>
    ((x.trees.getD u []).filter fun eid => x.eSup.getD eid 0 != 0).length
  sep_while
    (fun (st : ℕ × ℕ) =>
      let u := st.1; let g_ := st.2
      let pLen := encListsPrefixLen x.trees u
      let cur := rocScanAllTreesFold x.numBr x.brIds x.oeArr x.eSup x.trees u
        (x.uMark, x.uList, x.ctxE, x.trPairs)
      ⟨[x.tAllPtr, x.brIdsData, x.numBr, x.oeArrPtr, x.eSupPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell,
        x.ctxEPairsPtr, x.ctxELenCell, x.trPairsPtr, x.trLenCell,
        x.trees.length, x.tAllPtr + pLen, u, g_],
       u ≤ x.trees.length,
       Kstep * ((encLists x.trees).length - pLen) + 30,
       [Assn.list x.tAllPtr (encLists x.trees), Assn.list x.brIdsData x.brIds,
        Assn.list x.oeArrPtr x.oeArr, Assn.list x.eSupPtr x.eSup,
        Assn.list x.usedMarkPtr cur.1, Assn.list x.usedListPtr cur.2.1,
        Assn.block (x.usedListPtr + cur.2.1.length) (x.deg - cur.2.1.length),
        x.cntCell ↦ cur.2.1.length,
        Assn.list x.ctxEPairsPtr (edgeCells cur.2.2.1),
        Assn.block (x.ctxEPairsPtr + 2 * cur.2.2.1.length) (2 * x.eCap - 2 * cur.2.2.1.length),
        x.ctxELenCell ↦ cur.2.2.1.length,
        Assn.list x.trPairsPtr (edgeCells cur.2.2.2),
        Assn.block (x.trPairsPtr + 2 * cur.2.2.2.length) (2 * x.trCap - 2 * cur.2.2.2.length),
        x.trLenCell ↦ cur.2.2.2.length]⟩)
    (fun st => x.trees.length - st.1)
    from (0, 0)
    with ⟨u, g_⟩
  · have hu_lt : u < x.trees.length := by wr_omega
    wr_set te := x.trees[u]'hu_lt
    have hte_eq : x.trees.getD u [] = te := List.getD_eq_getElem _ _ hu_lt
    have hgi_eq : x.brIds[u]'(by wr_omega) = x.brIds.getD u x.numBr := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hgi_W : x.brIds.getD u x.numBr < 2 ^ w := by rw [← hgi_eq]; exact hbrIdsW _ (List.getElem_mem _)
    wr_set cur := rocScanAllTreesFold x.numBr x.brIds x.oeArr x.eSup x.trees u
      (x.uMark, x.uList, x.ctxE, x.trPairs)
    have hcur_pr := rocScanAllTreesFold_preserves (numBr := x.numBr) (brIds := x.brIds) (oeArr := x.oeArr)
      hsLt htr hused0 u (by wr_omega) (ctxE := x.ctxE) (trPairs := x.trPairs)
    have hsp := roc_encLists_split x.trees hu_lt
    wr_set tPre := x.trees.length :: (x.trees.take u).flatMap encList
    wr_set tSuf := (x.trees.drop (u + 1)).flatMap encList
    have htPre_len : tPre.length = encListsPrefixLen x.trees u := by simp [tPre, encListsPrefixLen]; wr_omega
    have ht_rejoin : Assn.list x.tAllPtr tPre *
        Assn.list (x.tAllPtr + encListsPrefixLen x.trees u) (encList te) *
        Assn.list (x.tAllPtr + encListsPrefixLen x.trees u + (encList te).length) tSuf =
        Assn.list x.tAllPtr (encLists x.trees) := by
      rw [hsp, Assn.list_append, Assn.list_append, htPre_len]
      simp only [List.length_append, htPre_len, ← Nat.add_assoc]; rfl
    have hpLen_succ : encListsPrefixLen x.trees (u + 1) = encListsPrefixLen x.trees u + (encList te).length := by
      have hts := List.take_succ_eq_append_getElem hu_lt
      simp only [encListsPrefixLen, hts, List.flatMap_append, List.flatMap_singleton, List.length_append, te]
      wr_omega
    have hpLen_le : encListsPrefixLen x.trees (u + 1) ≤ (encLists x.trees).length := by
      have hlen : (encLists x.trees).length = tPre.length + (encList te).length + tSuf.length := by
        rw [hsp, List.length_append, List.length_append]
      wr_omega
    have henc_te_len : (encList te).length = te.length + 1 := by simp [encList]
    have hte_lt : ∀ eid ∈ te, eid < x.jm := fun eid heid => htr u hu_lt eid (hte_eq.symm ▸ heid)
    have hcur_used : UsedStateValid x.deg cur.1 cur.2.1 := hcur_pr.1
    have hte_ptr_W : x.tAllPtr + encListsPrefixLen x.trees u + (encList te).length < 2 ^ w := by wr_omega
    have hte_len_W : te.length + 2 < 2 ^ w := by wr_omega
    have hcur_e_len : cur.2.2.1.length = x.ctxE.length + ((List.range u).map cntE).sum := by
      rw [hcur_pr.2.1, List.length_append, List.length_flatMap]
      congr 1; congr 1
      apply List.map_congr_left
      intro k _; dsimp only [cntE]; split_ifs <;> simp
    have hcur_tr_len : cur.2.2.2.length = x.trPairs.length + ((List.range u).map cntTr).sum := by
      rw [hcur_pr.2.2.1, List.length_append, List.length_flatMap]
      congr 1; congr 1
      apply List.map_congr_left
      intro k _; dsimp only [cntTr]; simp
    have heCap_u : cur.2.2.1.length + (if x.brIds.getD u x.numBr < x.numBr then
        (te.filter fun eid => x.eSup.getD eid 0 == 0).length else 0) ≤ x.eCap := by
      rw [hcur_e_len]
      have hsum_succ : ((List.range u).map cntE).sum + cntE u = ((List.range (u + 1)).map cntE).sum := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hle_tot := range_map_sum_mono cntE (show u + 1 ≤ x.trees.length by wr_omega)
      have hcu : cntE u = if x.brIds.getD u x.numBr < x.numBr then
          (te.filter fun eid => x.eSup.getD eid 0 == 0).length else 0 := by
        dsimp only [cntE]; rw [hte_eq]
      wr_omega
    have htrCap_u : cur.2.2.2.length + (te.filter fun eid => x.eSup.getD eid 0 != 0).length ≤ x.trCap := by
      rw [hcur_tr_len]
      have hsum_succ : ((List.range u).map cntTr).sum + cntTr u = ((List.range (u + 1)).map cntTr).sum := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hle_tot := range_map_sum_mono cntTr (show u + 1 ≤ x.trees.length by wr_omega)
      have hcu : cntTr u = (te.filter fun eid => x.eSup.getD eid 0 != 0).length := by
        dsimp only [cntTr]; rw [hte_eq]
      wr_omega
    have hcost_eq : (Kstep : ℤ) * (((encLists x.trees).length : ℤ) - (encListsPrefixLen x.trees u : ℤ)) =
        (Kstep : ℤ) * ((encList te).length : ℤ) +
        (Kstep : ℤ) * (((encLists x.trees).length : ℤ) - (encListsPrefixLen x.trees (u + 1) : ℤ)) := by
      rw [hpLen_succ]; push_cast; ring
    sep_step -- g := mem[brIdsData + u]
    have hg1_eq : g = x.brIds.getD u x.numBr := by rw [‹g = _›]; exact hgi_eq
    subst hg1_eq
    sep_apply ht_rejoin.symm
    let oneIn : RocScanOneTreeInput := {
      deg := x.deg, jm := x.jm, eCap := x.eCap, trCap := x.trCap,
      g := x.brIds.getD u x.numBr, numBr := x.numBr,
      oeArr := x.oeArr, eSup := x.eSup, te := te,
      uMark := cur.1, uList := cur.2.1, ctxE := cur.2.2.1, trPairs := cur.2.2.2,
      tPtr := x.tAllPtr + encListsPrefixLen x.trees u,
      oeArrPtr := x.oeArrPtr, eSupPtr := x.eSupPtr,
      usedMarkPtr := x.usedMarkPtr, usedListPtr := x.usedListPtr, cntCell := x.cntCell,
      ctxEPairsPtr := x.ctxEPairsPtr, ctxELenCell := x.ctxELenCell,
      trPairsPtr := x.trPairsPtr, trLenCell := x.trLenCell
    }
    sep_step from oneIn -- scanOneTrP
    have hp_eq : p_1 = x.tAllPtr + encListsPrefixLen x.trees u + (encList te).length := ‹p_1 = _›
    sep_apply ht_rejoin
    sep_step -- u := u + 1
    all_goals
      try (rw [hp_eq, hpLen_succ]; rfl)
      try (dsimp only [oneIn]; simp only [rocScanAllTreesFold, hte_eq]; rfl)
      try (have hle_step : rocScanOneTreeCost te.length + 45 ≤ Kstep * (encList te).length := by
             dsimp only [Kstep]; unfold rocScanOneTreeCost markUsedCost pushPairCost
             rw [henc_te_len]
             have : (60 + 50 + 135) * (te.length + 1) = (60 + 50 + 135) * te.length + (60 + 50 + 135) := by ring
             wr_omega
           have hleZ : (rocScanOneTreeCost te.length : ℤ) + 45 ≤ (Kstep : ℤ) * (encList te).length := by
             exact_mod_cast hle_step
           dsimp only [oneIn]
           simp only [rocScanAllTreesFold, hte_eq]
           sep_entail)
  · have hu_eq : u = x.trees.length := by wr_omega
    subst hu_eq
    have hpFull : encListsPrefixLen x.trees x.trees.length = (encLists x.trees).length := by
      simp [encListsPrefixLen, encLists]; wr_omega
    sep_step -- return p
    all_goals
      try rw [hpFull]
      try wr_omega
  · dsimp only [Kstep]; unfold rocScanAllTreesCost
    have hp0 : encListsPrefixLen x.trees 0 = 1 := by simp [encListsPrefixLen]
    simp only [hp0, rocScanAllTreesFold]
    have hmul : (markUsedCost + pushPairCost + 135) * ((encLists x.trees).length - 1) ≤
        (markUsedCost + pushPairCost + 135) * (encLists x.trees).length :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    sep_entail

/-! ## Section 4: Join-Edge Scanning Procedure -/

wram_def rocScanJoinsProg (markUsedP pushPairP : ℕ)
    (jPtr, jnIdsData, numJn, oeArrPtr, eSupPtr, usedMarkPtr, usedListPtr, cntCell,
     ctxJPairsPtr, ctxJLenCell, jnPairsPtr, jnLenCell) {
  rM := mem[jPtr]
  p := jPtr + 1
  e := 0
  while e < rM {
    eid := mem[p]
    sup := mem[eSupPtr + eid]
    if sup == 0 {
      g := mem[jnIdsData + e]
      if g < numJn {
        oe := mem[oeArrPtr + eid]
        tmp := pushPairP(g, oe, ctxJPairsPtr, ctxJLenCell)
      } else {
        skip
      }
    } else {
      pi := sup - 1
      tmp := markUsedP(pi, usedMarkPtr, usedListPtr, cntCell)
      tmp := pushPairP(pi, e, jnPairsPtr, jnLenCell)
    }
    p := p + 1
    e := e + 1
  }
  return 0
}

structure RocScanJoinsInput where
  deg : ℕ
  jm : ℕ
  jCap : ℕ
  jnCap : ℕ
  numJn : ℕ
  jnIds : List ℕ
  oeArr : List ℕ
  eSup : List ℕ
  je : List ℕ
  uMark : List ℕ
  uList : List ℕ
  ctxJ : List (ℕ × ℕ)
  jnPairs : List (ℕ × ℕ)
  jPtr : ℕ
  jnIdsData : ℕ
  oeArrPtr : ℕ
  eSupPtr : ℕ
  usedMarkPtr : ℕ
  usedListPtr : ℕ
  cntCell : ℕ
  ctxJPairsPtr : ℕ
  ctxJLenCell : ℕ
  jnPairsPtr : ℕ
  jnLenCell : ℕ

def rocScanJoinsSpec (w : ℕ) : Spec RocScanJoinsInput where
  pre := fun x args =>
    ⌜args = [x.jPtr, x.jnIdsData, x.numJn, x.oeArrPtr, x.eSupPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell,
        x.ctxJPairsPtr, x.ctxJLenCell, x.jnPairsPtr, x.jnLenCell] ∧
      x.jnIds.length = x.je.length ∧
      (∀ g ∈ x.jnIds, g < 2 ^ w) ∧
      x.eSup.length = x.jm ∧
      (∀ eid < x.jm, x.eSup.getD eid 0 = 0 → eid < x.oeArr.length) ∧
      (∀ eid < x.jm, x.eSup.getD eid 0 ≠ 0 → x.eSup.getD eid 0 - 1 < x.deg) ∧
      (∀ e < x.je.length, x.je.getD e 0 < x.jm) ∧
      (∀ e ∈ x.oeArr, e < 2 ^ w) ∧
      UsedStateValid x.deg x.uMark x.uList ∧
      x.ctxJ.length + ((List.range x.je.length).filter fun e =>
        x.eSup.getD (x.je.getD e 0) 0 == 0 && decide (x.jnIds.getD e x.numJn < x.numJn)).length ≤ x.jCap ∧
      x.jnPairs.length + ((List.range x.je.length).filter fun e =>
        x.eSup.getD (x.je.getD e 0) 0 != 0).length ≤ x.jnCap ∧
      x.jPtr + (encList x.je).length < 2 ^ w ∧
      x.jnIdsData + x.jnIds.length < 2 ^ w ∧
      x.oeArrPtr + x.oeArr.length < 2 ^ w ∧
      x.eSupPtr + x.jm < 2 ^ w ∧
      x.usedMarkPtr + x.deg < 2 ^ w ∧
      x.usedListPtr + x.deg < 2 ^ w ∧
      x.cntCell + 1 < 2 ^ w ∧
      x.ctxJPairsPtr + 2 * x.jCap < 2 ^ w ∧
      x.ctxJLenCell + 1 < 2 ^ w ∧
      x.jnPairsPtr + 2 * x.jnCap < 2 ^ w ∧
      x.jnLenCell + 1 < 2 ^ w ∧
      2 * x.jCap + 2 < 2 ^ w ∧ 2 * x.jnCap + 2 < 2 ^ w ∧
      x.deg + 2 < 2 ^ w ∧ x.numJn < 2 ^ w ∧ x.jm < 2 ^ w ∧ x.je.length + 2 < 2 ^ w⌝ *
    Assn.list x.jPtr (encList x.je) *
    Assn.list x.jnIdsData x.jnIds *
    Assn.list x.oeArrPtr x.oeArr *
    Assn.list x.eSupPtr x.eSup *
    Assn.list x.usedMarkPtr x.uMark *
    Assn.list x.usedListPtr x.uList *
    Assn.block (x.usedListPtr + x.uList.length) (x.deg - x.uList.length) *
    (x.cntCell ↦ x.uList.length) *
    Assn.list x.ctxJPairsPtr (edgeCells x.ctxJ) *
    Assn.block (x.ctxJPairsPtr + 2 * x.ctxJ.length) (2 * x.jCap - 2 * x.ctxJ.length) *
    (x.ctxJLenCell ↦ x.ctxJ.length) *
    Assn.list x.jnPairsPtr (edgeCells x.jnPairs) *
    Assn.block (x.jnPairsPtr + 2 * x.jnPairs.length) (2 * x.jnCap - 2 * x.jnPairs.length) *
    (x.jnLenCell ↦ x.jnPairs.length)
  post := fun x args res =>
    let r := rocScanJoinsFold x.numJn x.jnIds x.oeArr x.eSup x.je x.je.length
      (x.uMark, x.uList, x.ctxJ, x.jnPairs)
    ⌜args = [x.jPtr, x.jnIdsData, x.numJn, x.oeArrPtr, x.eSupPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell,
        x.ctxJPairsPtr, x.ctxJLenCell, x.jnPairsPtr, x.jnLenCell] ∧
      res = 0⌝ *
    Assn.list x.jPtr (encList x.je) *
    Assn.list x.jnIdsData x.jnIds *
    Assn.list x.oeArrPtr x.oeArr *
    Assn.list x.eSupPtr x.eSup *
    Assn.list x.usedMarkPtr r.1 *
    Assn.list x.usedListPtr r.2.1 *
    Assn.block (x.usedListPtr + r.2.1.length) (x.deg - r.2.1.length) *
    (x.cntCell ↦ r.2.1.length) *
    Assn.list x.ctxJPairsPtr (edgeCells r.2.2.1) *
    Assn.block (x.ctxJPairsPtr + 2 * r.2.2.1.length) (2 * x.jCap - 2 * r.2.2.1.length) *
    (x.ctxJLenCell ↦ r.2.2.1.length) *
    Assn.list x.jnPairsPtr (edgeCells r.2.2.2) *
    Assn.block (x.jnPairsPtr + 2 * r.2.2.2.length) (2 * x.jnCap - 2 * r.2.2.2.length) *
    (x.jnLenCell ↦ r.2.2.2.length)

def rocScanJoinsCost (rM : ℕ) : ℕ :=
  rM * (markUsedCost + pushPairCost + 80) + 90

private lemma range_filter_lt {n k : ℕ} (P : ℕ → Bool) (hk : k < n) (hP : P k = true) :
    ((List.range k).filter P).length < ((List.range n).filter P).length := by
  have h1 : ((List.range (k + 1)).filter P).length ≤ ((List.range n).filter P).length := by
    have hsplit : List.range n = List.range (k + 1) ++ (List.range n).drop (k + 1) := by
      have htk : (List.range n).take (k + 1) = List.range (k + 1) := by
        refine List.ext_getElem (by simp; wr_omega) fun i hi _ => by simp
      conv_lhs => rw [← List.take_append_drop (k + 1) (List.range n), htk]
    rw [hsplit, List.filter_append, List.length_append]; wr_omega
  rw [List.range_succ, List.filter_append, List.length_append] at h1
  simp only [List.filter_cons, List.filter_nil, hP, ↓reduceIte, List.length_singleton] at h1
  wr_omega

set_option maxHeartbeats 800000 in
theorem rocScanJoins_meets {w : ℕ} {prog : Program} {f markUsedP pushPairP : ℕ}
    (hp : prog.procs[f]? = some (rocScanJoinsProg markUsedP pushPairP))
    (hmark : Meets w prog markUsedP ((markUsedSpec w).withCost fun _ _ => markUsedCost))
    (hpush : Meets w prog pushPairP ((pushPairSpec w).withCost fun _ _ => pushPairCost)) :
    Meets w prog f ((rocScanJoinsSpec w).withCost fun x _ => rocScanJoinsCost x.je.length) := by
  sep_enter x with hjnIdsLen hjnIdsW hsLen hs0Lt hsLt hje hoeW hused0 hjCap hjnCap hjW hjiW hoeW2 hsW humW hulW hcW hcjW hcjlW hjnW hjnlW h2jW h2jnW hd2W hnjW hjmW hjeW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList x.je).length = 1 + x.je.length := by simp [encList]; wr_omega
  sep_step -- rM := mem[jPtr]
  have hrM_eq : rM = x.je.length := ‹rM = _›
  subst hrM_eq
  sep_step -- p := jPtr + 1
  sep_step -- e := 0
  wr_set perStep := markUsedCost + pushPairCost + 80
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let e := st.1; let eid_ := st.2.1; let sup_ := st.2.2.1; let g_ := st.2.2.2.1
      let oe_ := st.2.2.2.2.1; let tmp_ := st.2.2.2.2.2.1; let pi_ := st.2.2.2.2.2.2
      let cur := rocScanJoinsFold x.numJn x.jnIds x.oeArr x.eSup x.je e (x.uMark, x.uList, x.ctxJ, x.jnPairs)
      ⟨[x.jPtr, x.jnIdsData, x.numJn, x.oeArrPtr, x.eSupPtr,
        x.usedMarkPtr, x.usedListPtr, x.cntCell,
        x.ctxJPairsPtr, x.ctxJLenCell, x.jnPairsPtr, x.jnLenCell,
        x.je.length, x.jPtr + 1 + e, e, eid_, sup_, g_, oe_, tmp_, pi_],
       e ≤ x.je.length,
       (x.je.length - e) * perStep + 25,
       [Assn.list x.jPtr (encList x.je), Assn.list x.jnIdsData x.jnIds,
        Assn.list x.oeArrPtr x.oeArr, Assn.list x.eSupPtr x.eSup,
        Assn.list x.usedMarkPtr cur.1, Assn.list x.usedListPtr cur.2.1,
        Assn.block (x.usedListPtr + cur.2.1.length) (x.deg - cur.2.1.length),
        x.cntCell ↦ cur.2.1.length,
        Assn.list x.ctxJPairsPtr (edgeCells cur.2.2.1),
        Assn.block (x.ctxJPairsPtr + 2 * cur.2.2.1.length) (2 * x.jCap - 2 * cur.2.2.1.length),
        x.ctxJLenCell ↦ cur.2.2.1.length,
        Assn.list x.jnPairsPtr (edgeCells cur.2.2.2),
        Assn.block (x.jnPairsPtr + 2 * cur.2.2.2.length) (2 * x.jnCap - 2 * cur.2.2.2.length),
        x.jnLenCell ↦ cur.2.2.2.length]⟩)
    (fun st => x.je.length - st.1)
    from (0, 0, 0, 0, 0, 0, 0)
    with ⟨e, eid_, sup_, g_, oe_, tmp_, pi_⟩
  · have he_lt : e < x.je.length := by wr_omega
    wr_set cur := rocScanJoinsFold x.numJn x.jnIds x.oeArr x.eSup x.je e (x.uMark, x.uList, x.ctxJ, x.jnPairs)
    have hcur_pr := rocScanJoinsFold_preserves (numJn := x.numJn) (jnIds := x.jnIds) (oeArr := x.oeArr)
      hsLt hje hused0 e (by wr_omega) (ctxJ := x.ctxJ) (jnPairs := x.jnPairs)
    have hcur_used : UsedStateValid x.deg cur.1 cur.2.1 := hcur_pr.1
    wr_set eid := x.je[e]'he_lt
    have heid_get : x.je.getD e 0 = eid := List.getD_eq_getElem _ _ he_lt
    have heid_lt : eid < x.jm := by rw [← heid_get]; exact hje e he_lt
    have henc_get : (encList x.je)[e + 1]'(by simp [encList]; wr_omega) = eid := rfl
    have hsup_get : x.eSup[eid]'(by wr_omega) = x.eSup.getD eid 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hmulZ : ((x.je.length : ℤ) - (e : ℤ)) * (perStep : ℤ) =
        (perStep : ℤ) + ((x.je.length : ℤ) - ((e + 1 : ℕ) : ℤ)) * (perStep : ℤ) := by
      push_cast; ring
    sep_step -- eid := mem[p]
    have heid1_eq : eid_1 = eid := by rw [‹eid_1 = _›]; exact henc_get
    subst heid1_eq
    sep_step -- sup := mem[eSupPtr + eid]
    sep_step -- if sup == 0
    · have hs0 : x.eSup.getD eid 0 = 0 := by rw [← hsup_get]; wr_omega
      have heid_oe : eid < x.oeArr.length := hs0Lt eid heid_lt hs0
      have hgi_get : x.jnIds[e]'(by wr_omega) = x.jnIds.getD e x.numJn := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hgi_W : x.jnIds[e]'(by wr_omega) < 2 ^ w := hjnIdsW _ (List.getElem_mem _)
      sep_step; sep_step -- g := mem[jnIdsData + e]
      sep_step -- if g < numJn
      · have hgn : x.jnIds.getD e x.numJn < x.numJn := by rw [← hgi_get]; wr_omega
        have hoe_get : x.oeArr[eid]'heid_oe = x.oeArr.getD eid 0 := (List.getD_eq_getElem _ _ heid_oe).symm
        have hoe_val_W : x.oeArr[eid]'heid_oe < 2 ^ w := hoeW _ (List.getElem_mem heid_oe)
        have hflt_lt := range_filter_lt
          (fun k => x.eSup.getD (x.je.getD k 0) 0 == 0 && decide (x.jnIds.getD k x.numJn < x.numJn))
          he_lt (by rw [heid_get, hs0, beq_self_eq_true, decide_eq_true hgn]; rfl)
        have hcur_j_lt : cur.2.2.1.length < x.jCap := by
          rw [hcur_pr.2.1, List.length_append, List.length_map]; wr_omega
        sep_step; sep_step -- oe := mem[oeArrPtr + eid]
        sep_step from (x.jCap, x.jnIds[e]'(by wr_omega), x.oeArr[eid]'heid_oe, cur.2.2.1) -- pushPairP
        sep_step -- p := p + 1
        sep_step -- e := e + 1
        all_goals
          try rw [hgi_get]
          try rw [hoe_get]
          try simp only [rocScanJoinsFold, heid_get, hs0, beq_self_eq_true, hgn, ↓reduceIte,
            List.length_append, List.length_singleton]
          try dsimp only [cur]
          try rfl
          try sep_entail
      · have hgn : ¬ x.jnIds.getD e x.numJn < x.numJn := by rw [← hgi_get]; wr_omega
        sep_step -- skip
        sep_step -- p := p + 1
        sep_step -- e := e + 1
        all_goals
          try simp only [rocScanJoinsFold, heid_get, hs0, beq_self_eq_true, hgn, ↓reduceIte]
          try dsimp only [cur]
          try rfl
          try sep_entail
    · have hsne : x.eSup.getD eid 0 ≠ 0 := by rw [← hsup_get]; wr_omega
      have hpi_lt : x.eSup.getD eid 0 - 1 < x.deg := hsLt eid heid_lt hsne
      have hpi_lt2 : x.eSup[eid]'(by wr_omega) - 1 < x.deg := by rw [hsup_get]; exact hpi_lt
      have hflt_lt := range_filter_lt
        (fun k => x.eSup.getD (x.je.getD k 0) 0 != 0)
        he_lt (by simp only [heid_get, bne_iff_ne.mpr hsne])
      have hcur_jn_lt : cur.2.2.2.length < x.jnCap := by
        rw [hcur_pr.2.2.1, List.length_append, List.length_map]; wr_omega
      sep_step; sep_step -- pi := sup - 1
      sep_step; sep_step from (x.deg, x.eSup[eid]'(by wr_omega) - 1, cur.1, cur.2.1) -- markUsedP
      sep_step from (x.jnCap, x.eSup[eid]'(by wr_omega) - 1, e, cur.2.2.2) -- pushPairP
      sep_step -- p := p + 1
      sep_step -- e := e + 1
      all_goals
        try rw [hsup_get]
        try simp only [rocScanJoinsFold, heid_get, beq_false_of_ne hsne, Bool.false_eq_true, ↓reduceIte,
          List.length_append, List.length_singleton]
        try dsimp only [cur]
        try sep_entail
  · have he_eq : e = x.je.length := by wr_omega
    subst he_eq
    sep_step -- return 0
  · dsimp only [perStep]; unfold rocScanJoinsCost markUsedCost pushPairCost
    simp only [rocScanJoinsFold]; push_cast; sep_entail

/-! ## Section 5: Pure Phase 1 Mathematical Bridge -/

/-- Sum of cardinalities of pairwise disjoint nodup subsets of `Finset.range B` is `≤ B`. -/
private lemma sum_disj_nodup_filter_le {B : ℕ} (ls : List (List ℕ)) (P : ℕ → Bool)
    (hnd : ∀ u < ls.length, (ls.getD u []).Nodup)
    (hdisj : ∀ u₁ < ls.length, ∀ u₂ < ls.length, u₁ ≠ u₂ →
      Disjoint (ls.getD u₁ []).toFinset (ls.getD u₂ []).toFinset)
    (hlt : ∀ u < ls.length, ∀ x ∈ ls.getD u [], P x = true → x < B) :
    ((List.range ls.length).map fun u => ((ls.getD u []).filter P).length).sum ≤ B := by
  have haux : ∀ k ≤ ls.length,
      (((List.range k).map fun u => ((ls.getD u []).filter P).length).sum =
        ((Finset.range k).biUnion fun u => ((ls.getD u []).filter P).toFinset).card) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert]
      have hdisj_k : Disjoint ((ls.getD k []).filter P).toFinset
          ((Finset.range k).biUnion fun u => ((ls.getD u []).filter P).toFinset) := by
        rw [Finset.disjoint_biUnion_right]
        intro u hu
        have hu_lt : u < k := Finset.mem_range.mp hu
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        have h1 : x ∈ (ls.getD k []).toFinset := List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx1)).1
        have h2 : x ∈ (ls.getD u []).toFinset := List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx2)).1
        exact Finset.disjoint_left.mp (hdisj k (by wr_omega) u (by wr_omega) (by wr_omega)) h1 h2
      rw [Finset.card_union_of_disjoint hdisj_k,
        List.toFinset_card_of_nodup ((hnd k (by wr_omega)).filter P)]
      wr_omega
  rw [haux ls.length le_rfl]
  have hsub : ((Finset.range ls.length).biUnion fun u => ((ls.getD u []).filter P).toFinset) ⊆ Finset.range B := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hx_m, hx_P⟩ := List.mem_filter.mp (List.mem_toFinset.mp hxu)
    exact Finset.mem_range.mpr (hlt u (Finset.mem_range.mp hu) x hx_m hx_P)
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Branch trees of a valid `RowWitness` are pairwise disjoint nodup lists of edges `< J.m`. -/
theorem rocBag_branchTrees_pairwise_disj {J : Graph} {X : List ℕ} {R : ConcreteRow} {W : RowWitness}
    (hW : W.IsValid J X R) :
    ∀ u₁ < W.branchTrees.length, ∀ u₂ < W.branchTrees.length, u₁ ≠ u₂ →
      Disjoint (W.branchTrees.getD u₁ []).toFinset (W.branchTrees.getD u₂ []).toFinset := by
  intro u₁ hu₁ u₂ hu₂ hne
  have htrLen : W.branchTrees.length = R.graph.n := hW.2.1
  refine Finset.disjoint_left.mpr fun eid he1 he2 => ?_
  have h1 := ((hW.2.2.2.1 u₁ (by wr_omega)).2.2.2.2.1 eid (List.mem_toFinset.mp he1)).2.1
  have h2 := ((hW.2.2.2.1 u₂ (by wr_omega)).2.2.2.2.1 eid (List.mem_toFinset.mp he2)).2.1
  exact Finset.disjoint_left.mp (hW.2.2.2.2.1 u₁ (by wr_omega) u₂ (by wr_omega) hne) h1 h2

/-- Pure Phase 1 bridge: given `V`, `req`, `W_J`, establishes all exact capacity bounds
(for `ctxV`, `ctxE`, `trPairs`, `ctxJ`, `jnPairs`) AND proves `RocBagScannedData` and CSR bounds
from the outputs of `rocScanAllVertsFold`, `rocScanAllTreesFold`, and `rocScanJoinsFold`. -/
theorem rocBag_phase1_scannedData {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)
    {req : LiftReq} {numBr numJn : ℕ} {W_J : RowWitness}
    (hR : req.row.IsValid V.S.length)
    (_hbrLen : req.brIds.length = req.row.graph.n)
    (_hjnLen : req.jnIds.length = req.row.graph.m)
    (hWJ : W_J.IsValid V.J (V.S.map V.B.idxOf) req.row) :
    let vOwner := rocBagVOwnerList V
    let eSup := rocBagESupList V
    let deg := V.chSeps.length
    let rN := req.row.graph.n
    let resV := rocScanAllVertsFold numBr V.B.length req.brIds V.B vOwner W_J.branches W_J.branches.length
      (List.replicate V.J.n rN, List.replicate deg 0, [], [])
    let resT := rocScanAllTreesFold numBr req.brIds V.ownedE eSup W_J.branchTrees W_J.branchTrees.length
      (resV.2.1, resV.2.2.1, [], [])
    let resJ := rocScanJoinsFold numJn req.jnIds V.ownedE eSup W_J.joinEdges W_J.joinEdges.length
      (resT.1, resT.2.1, [], [])
    -- Exact capacity bounds for Phase 1 calls:
    ((List.range W_J.branches.length).map fun u =>
      if req.brIds.getD u numBr < numBr then
        ((W_J.branches.getD u []).filter fun v => decide (v < V.B.length)).length
      else 0).sum ≤ V.B.length ∧
    ((List.range W_J.branchTrees.length).map fun u =>
      if req.brIds.getD u numBr < numBr then
        ((W_J.branchTrees.getD u []).filter fun eid => eSup.getD eid 0 == 0).length
      else 0).sum ≤ V.ownedE.length ∧
    ((List.range W_J.branchTrees.length).map fun u =>
      ((W_J.branchTrees.getD u []).filter fun eid => eSup.getD eid 0 != 0).length).sum ≤ V.J.m ∧
    ((List.range W_J.joinEdges.length).filter fun e =>
      eSup.getD (W_J.joinEdges.getD e 0) 0 == 0 && decide (req.jnIds.getD e numJn < numJn)).length ≤ V.ownedE.length ∧
    ((List.range W_J.joinEdges.length).filter fun e =>
      eSup.getD (W_J.joinEdges.getD e 0) 0 != 0).length ≤ V.J.m ∧
    -- CSR input invariants:
    resT.2.2.2.length ≤ V.J.m ∧
    (∀ p ∈ resT.2.2.2, p.1 < deg) ∧
    resJ.2.2.2.length ≤ V.J.m ∧
    (∀ p ∈ resJ.2.2.2, p.1 < deg) ∧
    -- Full Phase 1 postcondition `RocBagScannedData`:
    RocBagScannedData V req numBr numJn W_J resV.1 resJ.2.1
      (adjOf resT.2.2.2) (adjOf resJ.2.2.2)
      resV.2.2.2 resT.2.2.1 resJ.2.2.1 := by
  intro vOwner eSup deg rN resV resT resJ
  have hWJ_brLen : W_J.branches.length = rN := hWJ.1
  have hWJ_trLen : W_J.branchTrees.length = rN := hWJ.2.1
  have hWJ_jeLen : W_J.joinEdges.length = req.row.graph.m := hWJ.2.2.1
  have hvOwn_get : ∀ v < V.J.n, vOwner.getD v 0 = rocBagVOwner V v := fun v hv => by
    unfold vOwner rocBagVOwnerList
    rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp
  have heSup_get : ∀ eid < V.J.m, eSup.getD eid 0 = rocBagESup V eid := fun eid heid => by
    unfold eSup rocBagESupList
    rw [List.getD_eq_getElem _ _ (by simp [heid])]; simp
  have hvOwn_priv : ∀ v < V.J.n, V.B.length ≤ v → 0 < vOwner.getD v 0 ∧ vOwner.getD v 0 - 1 < deg := by
    intro v hv hge
    rw [hvOwn_get v hv]
    obtain ⟨i, hi_cg, h1, h2⟩ := rocBag_exists_priv_interval V hge hv
    have hvo := (rocBagVOwner_priv V hi_cg h1 h2).1
    have hi_deg : i < deg := by have := V.hchLen; wr_omega
    wr_omega
  have hs0Lt : ∀ eid < V.J.m, eSup.getD eid 0 = 0 → eid < V.ownedE.length := by
    intro eid heid h0
    rw [heSup_get eid heid] at h0
    exact (rocBagESup_eq_zero_iff V heid).mp h0
  have hsLt : ∀ eid < V.J.m, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < deg := by
    intro eid heid hne
    rw [heSup_get eid heid] at hne ⊢
    by_cases hoe : eid < V.ownedE.length
    · exact absurd (rocBagESup_ctx V hoe) hne
    · obtain ⟨i, hi_cg, h1, h2⟩ := rocBag_exists_edge_interval V (by wr_omega) heid
      have hsup := (rocBagESup_piece V hi_cg h1 h2).1
      have hi_deg : i < deg := by have := V.hchLen; wr_omega
      wr_omega
  have hbr_lt : ∀ u < W_J.branches.length, ∀ v ∈ W_J.branches.getD u [], v < V.J.n :=
    fun u hu v hv => (hWJ.2.2.2.1 u (by wr_omega)).2.1 v (List.mem_toFinset.mpr hv)
  have hbr_nd : ∀ u < W_J.branches.length, (W_J.branches.getD u []).Nodup :=
    fun u hu => (hWJ.2.2.2.1 u (by wr_omega)).1
  have hbr_disj : ∀ u₁ < W_J.branches.length, ∀ u₂ < W_J.branches.length, u₁ ≠ u₂ →
      Disjoint (W_J.branches.getD u₁ []).toFinset (W_J.branches.getD u₂ []).toFinset :=
    fun u₁ hu₁ u₂ hu₂ hne => hWJ.2.2.2.2.1 u₁ (by wr_omega) u₂ (by wr_omega) hne
  have htr_lt : ∀ u < W_J.branchTrees.length, ∀ eid ∈ W_J.branchTrees.getD u [], eid < V.J.m :=
    fun u hu eid heid => ((hWJ.2.2.2.1 u (by wr_omega)).2.2.2.2.1 eid heid).1
  have htr_nd : ∀ u < W_J.branchTrees.length, (W_J.branchTrees.getD u []).Nodup :=
    fun u hu => (hWJ.2.2.2.1 u (by wr_omega)).2.2.2.1
  have htr_disj := rocBag_branchTrees_pairwise_disj hWJ
  have hje_lt : ∀ e < W_J.joinEdges.length, W_J.joinEdges.getD e 0 < V.J.m :=
    fun e he => (hWJ.2.2.2.2.2 ⟨e, by wr_omega⟩).1
  -- Exact capacity bounds
  have hcapV : ((List.range W_J.branches.length).map fun u =>
      if req.brIds.getD u numBr < numBr then
        ((W_J.branches.getD u []).filter fun v => decide (v < V.B.length)).length
      else 0).sum ≤ V.B.length := by
    refine le_trans ?_ (sum_disj_nodup_filter_le (B := V.B.length) W_J.branches (fun v => decide (v < V.B.length))
      hbr_nd hbr_disj (fun _ _ _ _ h => of_decide_eq_true h))
    have hle : ∀ xs : List ℕ, (xs.map fun u =>
        if req.brIds.getD u numBr < numBr then ((W_J.branches.getD u []).filter fun v => decide (v < V.B.length)).length else 0).sum ≤
        (xs.map fun u => ((W_J.branches.getD u []).filter fun v => decide (v < V.B.length)).length).sum := fun xs => by
      induction xs with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> wr_omega
    exact hle _
  have hcapE : ((List.range W_J.branchTrees.length).map fun u =>
      if req.brIds.getD u numBr < numBr then
        ((W_J.branchTrees.getD u []).filter fun eid => eSup.getD eid 0 == 0).length
      else 0).sum ≤ V.ownedE.length := by
    refine le_trans ?_ (sum_disj_nodup_filter_le (B := V.ownedE.length) W_J.branchTrees
      (fun eid => eSup.getD eid 0 == 0) htr_nd htr_disj
      (fun u hu eid heid h0 => hs0Lt eid (htr_lt u hu eid heid) (beq_iff_eq.mp h0)))
    have hle : ∀ xs : List ℕ, (xs.map fun u =>
        if req.brIds.getD u numBr < numBr then ((W_J.branchTrees.getD u []).filter fun eid => eSup.getD eid 0 == 0).length else 0).sum ≤
        (xs.map fun u => ((W_J.branchTrees.getD u []).filter fun eid => eSup.getD eid 0 == 0).length).sum := fun xs => by
      induction xs with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> wr_omega
    exact hle _
  have hcapTr : ((List.range W_J.branchTrees.length).map fun u =>
      ((W_J.branchTrees.getD u []).filter fun eid => eSup.getD eid 0 != 0).length).sum ≤ V.J.m :=
    sum_disj_nodup_filter_le (B := V.J.m) W_J.branchTrees (fun eid => eSup.getD eid 0 != 0)
      htr_nd htr_disj (fun u hu eid heid _ => htr_lt u hu eid heid)
  have hje_inj : ∀ e₁ < W_J.joinEdges.length, ∀ e₂ < W_J.joinEdges.length,
      W_J.joinEdges.getD e₁ 0 = W_J.joinEdges.getD e₂ 0 → e₁ = e₂ := by
    intro e₁ he1 e₂ he2 hEq
    have := rocBag_joinEdges_injective (by simpa using hR) hWJ ⟨e₁, by wr_omega⟩ ⟨e₂, by wr_omega⟩ hEq
    exact congrArg Fin.val this
  have hcapJ : ((List.range W_J.joinEdges.length).filter fun e =>
      eSup.getD (W_J.joinEdges.getD e 0) 0 == 0 && decide (req.jnIds.getD e numJn < numJn)).length ≤ V.ownedE.length := by
    wr_set S := (List.range W_J.joinEdges.length).filter fun e =>
      eSup.getD (W_J.joinEdges.getD e 0) 0 == 0 && decide (req.jnIds.getD e numJn < numJn)
    have hndS : S.Nodup := List.nodup_range.filter _
    have hmap_nd : (S.map fun e => W_J.joinEdges.getD e 0).Nodup := by
      refine List.Nodup.map_on ?_ hndS
      intro e₁ he1 e₂ he2 hEq
      exact hje_inj e₁ (List.mem_range.mp (List.mem_filter.mp he1).1)
        e₂ (List.mem_range.mp (List.mem_filter.mp he2).1) hEq
    have hsub : (S.map fun e => W_J.joinEdges.getD e 0).toFinset ⊆ Finset.range V.ownedE.length := by
      intro eid heid
      obtain ⟨e, heS, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heid)
      obtain ⟨heR, heP⟩ := List.mem_filter.mp heS
      have h0 : eSup.getD (W_J.joinEdges.getD e 0) 0 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp heP).1
      exact Finset.mem_range.mpr (hs0Lt _ (hje_lt e (List.mem_range.mp heR)) h0)
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hmap_nd, List.length_map, Finset.card_range] at hc
    exact hc
  have hcapJn : ((List.range W_J.joinEdges.length).filter fun e =>
      eSup.getD (W_J.joinEdges.getD e 0) 0 != 0).length ≤ V.J.m := by
    have hrm_le : W_J.joinEdges.length ≤ V.J.m := by
      have hmap_nd : ((List.range W_J.joinEdges.length).map fun e => W_J.joinEdges.getD e 0).Nodup := by
        refine List.Nodup.map_on ?_ List.nodup_range
        intro e₁ he1 e₂ he2 hEq
        exact hje_inj e₁ (List.mem_range.mp he1) e₂ (List.mem_range.mp he2) hEq
      have hsub : ((List.range W_J.joinEdges.length).map fun e => W_J.joinEdges.getD e 0).toFinset ⊆ Finset.range V.J.m := by
        intro eid heid
        obtain ⟨e, heR, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heid)
        exact Finset.mem_range.mpr (hje_lt e (List.mem_range.mp heR))
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hmap_nd, List.length_map, List.length_range, Finset.card_range] at hc
      exact hc
    exact le_trans (List.length_filter_le _ _) (by simpa using hrm_le)
  -- Fold preservation results
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := rocScanAllVertsFold_preserves
    (numBr := numBr) (bLen := V.B.length) (brIds := req.brIds) (bArr := V.B)
    hvOwn_priv hbr_lt hbr_disj (List.length_replicate (n := V.J.n) (a := rN))
    (usedStateValid_nil deg) W_J.branches.length le_rfl (ctxV := [])
  obtain ⟨ht1, ht2, ht3, ht4⟩ := rocScanAllTreesFold_preserves
    (numBr := numBr) (brIds := req.brIds) (oeArr := V.ownedE)
    hsLt htr_lt hv2 W_J.branchTrees.length le_rfl (ctxE := []) (trPairs := [])
  obtain ⟨hj1, hj2, hj3, hj4⟩ := rocScanJoinsFold_preserves
    (numJn := numJn) (jnIds := req.jnIds) (oeArr := V.ownedE)
    hsLt hje_lt ht1 W_J.joinEdges.length le_rfl (ctxJ := []) (jnPairs := [])
  have htrPairs_len : resT.2.2.2.length ≤ V.J.m := by
    rw [ht3, List.nil_append, List.length_flatMap]
    refine le_trans ?_ hcapTr
    exact le_of_eq (congrArg List.sum (List.map_congr_left fun u _ => by simp))
  have htrPairs_lt : ∀ p ∈ resT.2.2.2, p.1 < deg := by
    intro p hp; rw [ht3, List.nil_append] at hp
    obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hp
    obtain ⟨eid, heid, rfl⟩ := List.mem_map.mp hmu
    obtain ⟨heid_m, hne⟩ := List.mem_filter.mp heid
    exact hsLt eid (htr_lt u (List.mem_range.mp hu) eid heid_m) (bne_iff_ne.mp hne)
  have hjnPairs_len : resJ.2.2.2.length ≤ V.J.m := by
    rw [hj3, List.nil_append, List.length_map]; exact hcapJn
  have hjnPairs_lt : ∀ p ∈ resJ.2.2.2, p.1 < deg := by
    intro p hp; rw [hj3, List.nil_append] at hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨heR, hne⟩ := List.mem_filter.mp he
    exact hsLt _ (hje_lt e (List.mem_range.mp heR)) (bne_iff_ne.mp hne)
  refine ⟨hcapV, hcapE, hcapTr, hcapJ, hcapJn, htrPairs_len, htrPairs_lt, hjnPairs_len, hjnPairs_lt, ?_⟩
  -- Build `RocBagScannedData`
  refine ⟨hv1, ?_, hj1.2.1, hj1.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- gBrOf_spec
    intro v hv
    by_cases hEx : ∃ u < rN, v ∈ W_J.branches.getD u []
    · obtain ⟨u₀, hu₀, hvu₀⟩ := hEx
      have hget : resV.1.getD v rN = u₀ := hv3 rN u₀ (by wr_omega) v hvu₀
      refine ⟨fun u hu => ?_, by change resV.1.getD v rN ≤ rN; rw [hget]; wr_omega⟩
      change resV.1.getD v rN = u ↔ _
      rw [hget]; constructor
      · rintro rfl; exact List.mem_toFinset.mpr hvu₀
      · intro hvu
        by_contra hne
        exact Finset.disjoint_left.mp (hWJ.2.2.2.2.1 u₀ hu₀ u hu hne)
          (List.mem_toFinset.mpr hvu₀) hvu
    · push Not at hEx
      have hget : resV.1.getD v rN = rN := by
        rw [hv4 rN v hv (fun u hu => hEx u (by wr_omega)),
          List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
      refine ⟨fun u hu => ?_, by change resV.1.getD v rN ≤ rN; rw [hget]⟩
      change resV.1.getD v rN = u ↔ _
      rw [hget]; constructor
      · intro h; wr_omega
      · intro h; exact absurd (List.mem_toFinset.mp h) (hEx u hu)
  · -- unused_ok
    intro i hi_not
    have hnot_v : ¬ ∃ u < W_J.branches.length, ∃ v ∈ W_J.branches.getD u [], V.B.length ≤ v ∧ i.1 = vOwner.getD v 0 - 1 := by
      intro h; exact hi_not ((hj4 i.1).mpr (Or.inl ((ht4 i.1).mpr (Or.inl ((hv6 i.1).mpr (Or.inr h))))))
    have hnot_t : ¬ ∃ u < W_J.branchTrees.length, ∃ eid ∈ W_J.branchTrees.getD u [], eSup.getD eid 0 ≠ 0 ∧ i.1 = eSup.getD eid 0 - 1 := by
      intro h; exact hi_not ((hj4 i.1).mpr (Or.inl ((ht4 i.1).mpr (Or.inr h))))
    have hnot_j : ¬ ∃ e < W_J.joinEdges.length, eSup.getD (W_J.joinEdges.getD e 0) 0 ≠ 0 ∧ i.1 = eSup.getD (W_J.joinEdges.getD e 0) 0 - 1 := by
      intro h; exact hi_not ((hj4 i.1).mpr (Or.inr h))
    refine ⟨?_, ?_, ?_⟩
    · intro w hw_ge hw_lt u hu hmem
      have hi_cg : i.1 < V.chGraphs.length := V.hchLen.symm ▸ i.2
      have hpriv : w - (V.chSeps.getD i.1 []).length < rocBagChPriv V i.1 := by
        unfold rocBagChPriv; wr_omega
      have hemb_eq : rocBagRepEmb V i w = rocBagBaseAt V i.1 + (w - (V.chSeps.getD i.1 []).length) := by
        unfold rocBagRepEmb; rw [ite_eq_right (fun h => by wr_omega), rocBagBaseAt_eq_chBases V hi_cg]
      have hemb_ge : V.B.length ≤ rocBagRepEmb V i w := by
        rw [hemb_eq]
        have := rocBagBaseAt_mono V (Nat.zero_le i.1)
        rw [rocBagBaseAt_zero] at this; wr_omega
      have hemb_lt : rocBagRepEmb V i w < V.J.n := by
        rw [hemb_eq]
        have h1 := rocBagBaseAt_succ V i.1
        have h2 := rocBagBaseAt_mono V (show i.1 + 1 ≤ V.chGraphs.length by wr_omega)
        rw [rocBagBaseAt_full] at h2; wr_omega
      have hown : vOwner.getD (rocBagRepEmb V i w) 0 = i.1 + 1 := by
        rw [hvOwn_get _ hemb_lt, hemb_eq]
        have hsucc := rocBagBaseAt_succ V i.1
        exact (rocBagVOwner_priv V hi_cg (by wr_omega) (by wr_omega)).1
      exact hnot_v ⟨u, by wr_omega, rocBagRepEmb V i w, List.mem_toFinset.mp hmem, hemb_ge, by wr_omega⟩
    · intro u hu eid heid hsup
      have heid_lt : eid < V.J.m := htr_lt u (by wr_omega) eid heid
      have hesup_eq : eSup.getD eid 0 = i.1 + 1 := by rw [heSup_get eid heid_lt]; exact hsup
      exact hnot_t ⟨u, by wr_omega, eid, heid, by wr_omega, by wr_omega⟩
    · intro e hsup
      have heid_lt : W_J.joinEdges.getD e.1 0 < V.J.m := hje_lt e.1 (by wr_omega)
      have hesup_eq : eSup.getD (W_J.joinEdges.getD e.1 0) 0 = i.1 + 1 := by rw [heSup_get _ heid_lt]; exact hsup
      exact hnot_j ⟨e.1, by wr_omega, by wr_omega, by wr_omega⟩
  · -- trFn_spec
    intro i hi eid
    simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rw [ht3, List.nil_append]
    constructor
    · rintro ⟨⟨pi, eid'⟩, ⟨hmem, hpi⟩, rfl⟩
      obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hmem
      obtain ⟨eid'', heid'', heq⟩ := List.mem_map.mp hmu
      obtain ⟨heid_m, hne⟩ := List.mem_filter.mp heid''
      have heid_lt : eid'' < V.J.m := htr_lt u (List.mem_range.mp hu) eid'' heid_m
      have h1 : pi = eSup.getD eid'' 0 - 1 ∧ eid' = eid'' := Prod.mk.inj heq.symm
      rcases h1 with ⟨rfl, rfl⟩
      have hsup_pos : eSup.getD eid' 0 ≠ 0 := bne_iff_ne.mp hne
      have hsup_eq : rocBagESup V eid' = i + 1 := by rw [← heSup_get eid' heid_lt]; wr_omega
      exact ⟨hsup_eq, u, by have := List.mem_range.mp hu; wr_omega, heid_m⟩
    · rintro ⟨hsup, u, hu, heid_m⟩
      have heid_lt : eid < V.J.m := htr_lt u (by wr_omega) eid heid_m
      have hesup_eq : eSup.getD eid 0 = i + 1 := by rw [heSup_get eid heid_lt]; exact hsup
      refine ⟨(i, eid), ⟨?_, rfl⟩, rfl⟩
      refine List.mem_flatMap.mpr ⟨u, List.mem_range.mpr (by wr_omega), ?_⟩
      refine List.mem_map.mpr ⟨eid, List.mem_filter.mpr ⟨heid_m, by rw [hesup_eq]; simp⟩, by rw [hesup_eq]; rfl⟩
  · -- jnFn_spec
    intro i hi e
    simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rw [hj3, List.nil_append]
    constructor
    · rintro ⟨⟨pi, e'⟩, ⟨hmem, hpi⟩, rfl⟩
      obtain ⟨e'', he'', heq⟩ := List.mem_map.mp hmem
      obtain ⟨heR, hne⟩ := List.mem_filter.mp he''
      have he_lt : e'' < W_J.joinEdges.length := List.mem_range.mp heR
      have h1 : pi = eSup.getD (W_J.joinEdges.getD e'' 0) 0 - 1 ∧ e' = e'' := Prod.mk.inj heq.symm
      rcases h1 with ⟨rfl, rfl⟩
      have hsup_pos : eSup.getD (W_J.joinEdges.getD e' 0) 0 ≠ 0 := bne_iff_ne.mp hne
      have hsup_eq : rocBagESup V (W_J.joinEdges.getD e' 0) = i + 1 := by
        rw [← heSup_get _ (hje_lt e' he_lt)]; wr_omega
      exact ⟨by wr_omega, hsup_eq⟩
    · rintro ⟨he_lt, hsup⟩
      have hesup_eq : eSup.getD (W_J.joinEdges.getD e 0) 0 = i + 1 := by
        rw [heSup_get _ (hje_lt e (by wr_omega))]; exact hsup
      refine ⟨(i, e), ⟨?_, rfl⟩, rfl⟩
      refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_range.mpr (by wr_omega), by rw [hesup_eq]; simp⟩,
        by rw [hesup_eq]; rfl⟩
  · -- ctxV_sub
    intro p hp; rw [hv5, List.nil_append] at hp
    obtain ⟨u, _, hmu⟩ := List.mem_flatMap.mp hp
    split_ifs at hmu with hgn
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmu
      have hvb : v < V.B.length := of_decide_eq_true (List.mem_filter.mp hv).2
      exact ⟨hgn, by rw [List.getD_eq_getElem _ _ hvb]; exact List.getElem_mem hvb⟩
    · simp at hmu
  · -- ctxV_len
    rw [hv5, List.nil_append, List.length_flatMap]
    refine le_trans ?_ hcapV
    exact le_of_eq (congrArg List.sum (List.map_congr_left fun u _ => by split_ifs <;> simp))
  · -- ctxV_iff
    intro g hg v
    rw [hv5, List.nil_append]
    constructor
    · intro hp
      obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hp
      have hu_lt : u < rN := by have := List.mem_range.mp hu; wr_omega
      split_ifs at hmu with hgn
      · obtain ⟨k, hk, heq⟩ := List.mem_map.mp hmu
        obtain ⟨hk_m, hk_b⟩ := List.mem_filter.mp hk
        rcases Prod.mk.inj heq with ⟨hg_eq, hv_eq⟩
        exact ⟨⟨u, hu_lt⟩, hg_eq, k, of_decide_eq_true hk_b, hk_m, hv_eq⟩
      · simp at hmu
    · rintro ⟨x, hbr_eq, k, hk_b, hk_m, rfl⟩
      refine List.mem_flatMap.mpr ⟨x.1, List.mem_range.mpr (by wr_omega), ?_⟩
      simp only [hbr_eq, hg, ↓reduceIte]
      exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨hk_m, decide_eq_true hk_b⟩, rfl⟩
  · -- ctxE_sub
    intro p hp; rw [ht2, List.nil_append] at hp
    obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hp
    split_ifs at hmu with hgn
    · obtain ⟨eid, heid, rfl⟩ := List.mem_map.mp hmu
      obtain ⟨heid_m, h0⟩ := List.mem_filter.mp heid
      have heid_oe : eid < V.ownedE.length := hs0Lt eid (htr_lt u (List.mem_range.mp hu) eid heid_m) (beq_iff_eq.mp h0)
      exact ⟨hgn, by rw [List.getD_eq_getElem _ _ heid_oe]; exact List.getElem_mem heid_oe⟩
    · simp at hmu
  · -- ctxE_len
    rw [ht2, List.nil_append, List.length_flatMap]
    refine le_trans ?_ hcapE
    exact le_of_eq (congrArg List.sum (List.map_congr_left fun u _ => by split_ifs <;> simp))
  · -- ctxE_iff
    intro g hg origE
    rw [ht2, List.nil_append]
    constructor
    · intro hp
      obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hp
      have hu_lt : u < rN := by have := List.mem_range.mp hu; wr_omega
      split_ifs at hmu with hgn
      · obtain ⟨eid, heid, heq⟩ := List.mem_map.mp hmu
        obtain ⟨heid_m, h0⟩ := List.mem_filter.mp heid
        have heid_oe : eid < V.ownedE.length := hs0Lt eid (htr_lt u (List.mem_range.mp hu) eid heid_m) (beq_iff_eq.mp h0)
        rcases Prod.mk.inj heq with ⟨hg_eq, hoe_eq⟩
        exact ⟨⟨u, hu_lt⟩, hg_eq, eid, heid_m, heid_oe, hoe_eq⟩
      · simp at hmu
    · rintro ⟨x, hbr_eq, eid, heid_m, heid_oe, rfl⟩
      have heid_lt : eid < V.J.m := htr_lt x.1 (by wr_omega) eid heid_m
      have h0 : eSup.getD eid 0 = 0 := by rw [heSup_get eid heid_lt]; exact rocBagESup_ctx V heid_oe
      refine List.mem_flatMap.mpr ⟨x.1, List.mem_range.mpr (by wr_omega), ?_⟩
      simp only [hbr_eq, hg, ↓reduceIte]
      exact List.mem_map.mpr ⟨eid, List.mem_filter.mpr ⟨heid_m, beq_iff_eq.mpr h0⟩, rfl⟩
  · -- ctxJ_sub
    intro p hp; rw [hj2, List.nil_append] at hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨heR, heP⟩ := List.mem_filter.mp he
    obtain ⟨h0, hgn⟩ := Bool.and_eq_true_iff.mp heP
    have heid_oe : W_J.joinEdges.getD e 0 < V.ownedE.length :=
      hs0Lt _ (hje_lt e (List.mem_range.mp heR)) (beq_iff_eq.mp h0)
    exact ⟨of_decide_eq_true hgn, by rw [List.getD_eq_getElem _ _ heid_oe]; exact List.getElem_mem heid_oe⟩
  · -- ctxJ_len
    rw [hj2, List.nil_append, List.length_map]; exact hcapJ
  · -- ctxJ_fwd
    intro e heid_oe hgn
    rw [hj2, List.nil_append]
    have h0 : eSup.getD (W_J.joinEdges.getD e.1 0) 0 = 0 := by
      rw [heSup_get _ (hje_lt e.1 (by wr_omega))]; exact rocBagESup_ctx V heid_oe
    exact List.mem_map.mpr ⟨e.1, List.mem_filter.mpr ⟨List.mem_range.mpr (by wr_omega),
      by rw [h0, beq_self_eq_true, decide_eq_true hgn]; rfl⟩, rfl⟩
  · -- ctxJ_bwd
    intro p hp; rw [hj2, List.nil_append] at hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨heR, heP⟩ := List.mem_filter.mp he
    obtain ⟨h0, hgn⟩ := Bool.and_eq_true_iff.mp heP
    have he_lt : e < req.row.graph.m := by have := List.mem_range.mp heR; wr_omega
    have heid_oe : W_J.joinEdges.getD e 0 < V.ownedE.length :=
      hs0Lt _ (hje_lt e (List.mem_range.mp heR)) (beq_iff_eq.mp h0)
    exact ⟨of_decide_eq_true hgn, ⟨e, he_lt⟩, rfl, heid_oe, rfl⟩

end MinorDecomp
