module

public import MinorDecomp.Lean.Thm12Torso
import MinorDecomp.Wram.FastArithHook

/-!
# The records of all internal nodes (for Theorem 1.2)

Main Lemma 4.8 needs, for each internal node `t` of the stored decomposition, a `k`-lean tree
decomposition of the primal graph of `torso(t)`. The program
`thTorsos` walks over the nodes `0, …, capN - 1` and runs `thTorso` on each internal node `t`. The
record of `t` goes to row `t` of a table at `tP`, which is the form that Main Lemma 4.8 reads.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

/-- Run `thTorso` on each internal node `t < capN`, with its record in row `t` of the table at
`tP`. The result is the first word after the records. -/
wram_def thTorsos (ttP : ℕ) (hgD, nHeadP, hNextP, hTorsoEP, vGlobP, nActP, nLeafP, nDegP, k, s,
    Q, capN, tP, cur) {
  t := 0
  while t < capN {
    act := mem[nActP + t]
    if act == 1 {
      lf := mem[nLeafP + t]
      if lf == 0 {
        a := mem[nDegP + t]
        cur := ttP(hgD, nHeadP, hNextP, hTorsoEP, vGlobP, k, s, Q, t, a, cur, tP + 4 * t)
      } else {
      }
    } else {
    }
    act := 0
    lf := 0
    a := 0
    t := t + 1
  }
  return cur
}

namespace SBDState

/-- The room that `thTorso` uses for the internal nodes among `0, …, m - 1`. -/
def ttArea (k Q : ℕ) (S : SBDState) : ℕ → ℕ
  | 0 => 0
  | m + 1 => ttArea k Q S m +
      (if S.IsIntNode m then thTorsoX k Q (S.nodeHalfEdges m).length else 0)

/-- The time that `thTorso` uses for the internal nodes among `0, …, m - 1`. -/
def ttCost (k Q Qc : ℕ) (S : SBDState) : ℕ → ℕ
  | 0 => 0
  | m + 1 => ttCost k Q Qc S m +
      (if S.IsIntNode m then thTorsoCost k Q Qc (S.nodeHalfEdges m).length else 0)

lemma ttArea_mono (k Q : ℕ) (S : SBDState) {m m' : ℕ} (h : m ≤ m') :
    ttArea k Q S m ≤ ttArea k Q S m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [ttArea]; wr_omega)

lemma ttCost_mono (k Q Qc : ℕ) (S : SBDState) {m m' : ℕ} (h : m ≤ m') :
    ttCost k Q Qc S m ≤ ttCost k Q Qc S m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [ttCost]; wr_omega)

end SBDState

lemma tlTable_succ (S : SBDState) (tds : ℕ → TorsoLean) (m : ℕ) :
    tlTable S tds (m + 1) = tlTable S tds m ++ tlRow S tds m := by
  simp [tlTable, List.range_succ, List.flatMap_append]

lemma length_tlRow (S : SBDState) (tds : ℕ → TorsoLean) (t : ℕ) : (tlRow S tds t).length = 4 := by
  unfold tlRow; split_ifs <;> rfl

lemma length_tlTable (S : SBDState) (tds : ℕ → TorsoLean) (m : ℕ) :
    (tlTable S tds m).length = 4 * m := by
  induction m with
  | zero => simp [tlTable]
  | succ m ih => rw [tlTable_succ, List.length_append, ih, length_tlRow]; ring

lemma tlTable_congr (S : SBDState) {tds tds' : ℕ → TorsoLean} {m : ℕ}
    (h : ∀ j < m, tds j = tds' j) : tlTable S tds m = tlTable S tds' m := by
  unfold tlTable
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hj
  simp [tlRow, h j hj]

lemma tlAssn_congr (S : SBDState) {tds tds' : ℕ → TorsoLean} {m : ℕ}
    (h : ∀ j < m, tds j = tds' j) : tlAssn S tds m = tlAssn S tds' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [tlAssn]
    rw [ih fun j hj => h j (by wr_omega), h m (by wr_omega)]

lemma tlSum_congr (S : SBDState) {tds tds' : ℕ → TorsoLean} {m : ℕ}
    (h : ∀ j < m, tds j = tds' j) : tlSum S tds m = tlSum S tds' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [tlSum]
    rw [ih fun j hj => h j (by wr_omega), h m (by wr_omega)]

/-- The input of `thTorsos`: the store after Main Lemma 4.7, and the numbers `k`, `s`, `Q` of
`thTorso`. -/
structure ThTorsosIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  s : ℕ
  Q : ℕ
  Qc : ℕ
  S : SBDState

/-- **The records of all internal nodes.** Pre: as for `thTorso`, for every internal node. Post:
the store is unchanged, and the table at `tP` holds the records `tds t`; for every internal node
`t`, `tds t` is right for `torso(t)` (`TorsoLean.Ok`) and fits below `2 ^ w`. -/
def thTorsosSpec (w : ℕ) : Spec ThTorsosIn where
  pre := fun x args => ⨆ (tP : ℕ) (cur : ℕ),
    ⌜args = [x.L.hgL.descP, x.L.nEdgeHeadP, x.L.hNextP, x.L.hTorsoEP, x.L.vGlobP, x.L.nActiveP,
        x.L.nIsLeafP, x.L.nDegP, x.k, x.s + x.k, x.Q, x.S.capN, tP, cur] ∧
      1 ≤ x.k ∧ 1 ≤ x.Q ∧ x.G.rank ≤ 2 ∧ Ml49Rate w (x.s + x.k) x.k x.Q x.Qc ∧
      ML47Post x.G x.k x.s x.S ∧ x.L.AddrsOk x.S w ∧
      cur + x.S.ttArea x.k x.Q x.S.capN < 2 ^ w ∧ tP + 4 * x.S.capN < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.free cur (x.S.ttArea x.k x.Q x.S.capN) *
      Assn.free tP (4 * x.S.capN)
  post := fun x args r => ⨆ (tP : ℕ) (cur : ℕ) (tds : ℕ → TorsoLean),
    ⌜args = [x.L.hgL.descP, x.L.nEdgeHeadP, x.L.hNextP, x.L.hTorsoEP, x.L.vGlobP, x.L.nActiveP,
        x.L.nIsLeafP, x.L.nDegP, x.k, x.s + x.k, x.Q, x.S.capN, tP, cur] ∧
      r = cur + x.S.ttArea x.k x.Q x.S.capN ∧
      (∀ (hVA : x.S.ValidAdh x.G) (tN : x.S.ActiveNode), 2 ≤ x.S.activeTree.degree tN →
        (tds tN.1).Ok (hVA.1.toSBD.torso tN) x.k) ∧
      (∀ t < x.S.capN, x.S.IsIntNode t → (tds t).AddrsOk w) ∧
      tlSum x.S tds x.S.capN ≤ x.S.ttArea x.k x.Q x.S.capN⌝ *
    sbdAssn x.L x.S * Assn.list tP (tlTable x.S tds x.S.capN) * tlAssn x.S tds x.S.capN *
      Assn.gc

/-- The table after a step at an internal node `i`. -/
lemma tlTable_step_int (S : SBDState) (tds : ℕ → TorsoLean) {i : ℕ} (T : TorsoLean)
    (hint : S.IsIntNode i) (tP : ℕ) :
    Assn.list tP (tlTable S tds i) * Assn.list (tP + 4 * i) [T.Pt.n, T.vP, T.bP, T.eP] =
      Assn.list tP (tlTable S (Function.update tds i T) (i + 1)) := by
  rw [tlTable_succ, Assn.list_append, length_tlTable,
    tlTable_congr S (tds' := Function.update tds i T) (m := i)
      (fun j hj => (Function.update_of_ne (by wr_omega) _ _).symm)]
  simp [tlRow, hint]

/-- The table after a step at a node `i` that is not internal. -/
lemma tlTable_step_not (S : SBDState) (tds : ℕ → TorsoLean) {i : ℕ} (hint : ¬ S.IsIntNode i)
    (tP : ℕ) :
    Assn.list tP (tlTable S tds i) * Assn.list (tP + 4 * i) [0, 0, 0, 0] =
      Assn.list tP (tlTable S tds (i + 1)) := by
  rw [tlTable_succ, Assn.list_append, length_tlTable]
  simp [tlRow, hint]

lemma tlAssn_step_int (S : SBDState) (tds : ℕ → TorsoLean) {i : ℕ} (T : TorsoLean)
    (hint : S.IsIntNode i) :
    tlAssn S tds i * T.assn = tlAssn S (Function.update tds i T) (i + 1) := by
  rw [tlAssn, ite_eq_left hint, Function.update_self]
  rw [tlAssn_congr S (tds' := Function.update tds i T) (m := i)
    (fun j hj => (Function.update_of_ne (by wr_omega) _ _).symm)]

lemma tlAssn_step_not (S : SBDState) (tds : ℕ → TorsoLean) {i : ℕ} (hint : ¬ S.IsIntNode i) :
    tlAssn S tds i = tlAssn S tds (i + 1) := by
  rw [tlAssn, ite_eq_right hint, ← Assn.one_def, mul_one]

lemma tlSum_step_int (S : SBDState) (tds : ℕ → TorsoLean) {i : ℕ} (T : TorsoLean)
    (hint : S.IsIntNode i) :
    tlSum S (Function.update tds i T) (i + 1) = tlSum S tds i + T.size := by
  rw [tlSum, ite_eq_left hint, Function.update_self]
  rw [tlSum_congr S (tds' := tds) (m := i) (fun j hj => Function.update_of_ne (by wr_omega) _ _)]

private lemma tts_carve_row (tP i n : ℕ) (h : i < n) :
    Assn.free (tP + 4 * i) (4 * (n - i)) =
      Assn.list (tP + 4 * i) [0, 0, 0, 0] * Assn.free (tP + 4 * (i + 1)) (4 * (n - (i + 1))) := by
  rw [show 4 * (n - i) = 4 + 4 * (n - (i + 1)) by wr_omega, Assn.free_add',
    show tP + 4 * i + 4 = tP + 4 * (i + 1) by ring]
  rfl

private lemma tts_carve_area (c x y z W : ℕ) (hy : y = x + z) (hW : y ≤ W) :
    Assn.free (c + x) (W - x) = Assn.free (c + x) z * Assn.free (c + y) (W - y) := by
  rw [show W - x = z + (W - y) by wr_omega, Assn.free_add', show c + x + z = c + y by wr_omega]

set_option maxHeartbeats 2000000 in
/-- **The loop over the nodes.** -/
theorem thTorsos_meets {w : ℕ} {p : Program} {f ttP : ℕ} (hp : p.procs[f]? = some (thTorsos ttP))
    (htt : Meets w p ttP ((thTorsoSpec w).withCost fun x _ =>
      thTorsoCost x.k x.Q x.Qc (x.S.nodeHalfEdges x.t).length)) :
    Meets w p f ((thTorsosSpec w).withCost fun x _ =>
      x.S.ttCost x.k x.Q x.Qc x.S.capN + 70 * x.S.capN + 40) := by
  sep_enter ⟨G, L, k, s, Q, Qc, S⟩ with hk hQ hr hrate hpost hAd hcur htP
  obtain ⟨hVA, -⟩ := id hpost
  have hV : S.Valid G := hVA.1
  have hlA := hV.len_nActive
  have hlL := hV.len_nIsLeaf
  have hlD := hV.len_nDeg
  let T0 : TorsoLean := ⟨⟨0, []⟩, [], ⟨[], []⟩, 0, 0, 0⟩
  sep_apply (show Assn.free tP (4 * S.capN) = Assn.list tP (tlTable S (fun _ => T0) 0) *
      Assn.free (tP + 4 * 0) (4 * (S.capN - 0)) * tlAssn S (fun _ => T0) 0 by
    simp [tlTable, tlAssn]; rw [← Assn.one_def, mul_one])
  sep_apply (show Assn.free cur (S.ttArea k Q S.capN) = Assn.free (cur + S.ttArea k Q 0)
      (S.ttArea k Q S.capN - S.ttArea k Q 0) by simp [SBDState.ttArea])
  sep_apply (Assn.le_mul_gc (sbdAssn L S))
  sep_step
  sep_while (fun (a : ℕ × (ℕ → TorsoLean)) =>
    (⟨[L.hgL.descP, L.nEdgeHeadP, L.hNextP, L.hTorsoEP, L.vGlobP, L.nActiveP, L.nIsLeafP, L.nDegP,
        k, s + k, Q, S.capN, tP, cur + S.ttArea k Q a.1, a.1, 0, 0, 0],
      a.1 ≤ S.capN ∧
        (∀ (hVA : S.ValidAdh G) (tN : S.ActiveNode), tN.1 < a.1 → 2 ≤ S.activeTree.degree tN →
          (a.2 tN.1).Ok (hVA.1.toSBD.torso tN) k) ∧
        (∀ t < a.1, S.IsIntNode t → (a.2 t).AddrsOk w) ∧
        tlSum S a.2 a.1 ≤ S.ttArea k Q a.1,
      S.ttCost k Q Qc S.capN - S.ttCost k Q Qc a.1 + 70 * (S.capN - a.1) + 20,
      [sbdAssn L S, Assn.list tP (tlTable S a.2 a.1),
        Assn.free (tP + 4 * a.1) (4 * (S.capN - a.1)), tlAssn S a.2 a.1,
        Assn.free (cur + S.ttArea k Q a.1) (S.ttArea k Q S.capN - S.ttArea k Q a.1),
        Assn.gc]⟩ : SInv))
    (fun a => S.capN - a.1)
    from (0, fun _ => T0)
    with ⟨i, tds⟩
  · sep_apply (sbdAssn_unfold L S)
    sep_apply (sbdNodeAssn_unfold L S)
    have hlf := hV.leaf_flag
    have hC2 : ttCost k Q Qc S (i + 1) ≤ ttCost k Q Qc S S.capN := ttCost_mono _ _ _ _ (by wr_omega)
    have hA2 : ttArea k Q S (i + 1) ≤ ttArea k Q S S.capN := ttArea_mono _ _ _ (by wr_omega)
    -- The nodes that are not internal: the record is four zeros.
    have hnot : ∀ (hnint : ¬ S.IsIntNode i),
        ttArea k Q S (i + 1) = ttArea k Q S i ∧ ttCost k Q Qc S (i + 1) = ttCost k Q Qc S i ∧
        (∀ (hVA : S.ValidAdh G) (tN : S.ActiveNode), tN.1 < i + 1 →
          2 ≤ S.activeTree.degree tN → (tds tN.1).Ok (hVA.1.toSBD.torso tN) k) ∧
        (∀ t < i + 1, S.IsIntNode t → (tds t).AddrsOk w) ∧
        tlSum S tds (i + 1) ≤ ttArea k Q S (i + 1) := by
      intro hnint
      have e1 : ttArea k Q S (i + 1) = ttArea k Q S i := by
        rw [SBDState.ttArea, ite_eq_right hnint, Nat.add_zero]
      refine ⟨e1, by rw [SBDState.ttCost, ite_eq_right hnint, Nat.add_zero], ?_, ?_, ?_⟩
      · intro hVA' tN h1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact hinv_1 hVA' tN h h2
        · exfalso; apply hnint
          refine ⟨h ▸ tN.2.2, ?_⟩
          rcases (hlf tN).2 with h0 | h0
          · rw [← h]; exact h0
          · have := ((hlf tN).1.mp h0); wr_omega
      · intro t ht hti
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
        · exact hinv_2 t h hti
        · exact absurd (h ▸ hti) hnint
      · rw [tlSum, ite_eq_right hnint, Nat.add_zero, e1]; exact hinv_3
    sep_step
    sep_step
    · sep_step
      sep_step
      sep_step
      · -- An internal node: `thTorso` writes its record.
        have hint : S.IsIntNode i := by
          unfold SBDState.IsIntNode
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
          exact ⟨by rw [← hact]; assumption, by rw [← hlf_1]; assumption⟩
        have hdll := (hV.node_dll i hcond hint.1).2.1
        sep_step
        sep_step
        sep_apply (sbdNodeAssn_unfold L S).symm
        sep_apply (sbdAssn_unfold L S).symm
        have hA1 : ttArea k Q S (i + 1) =
            ttArea k Q S i + thTorsoX k Q (S.nodeHalfEdges i).length := by
          rw [SBDState.ttArea, ite_eq_left hint]
        have hC1 : ttCost k Q Qc S (i + 1) =
            ttCost k Q Qc S i + thTorsoCost k Q Qc (S.nodeHalfEdges i).length := by
          rw [SBDState.ttCost, ite_eq_left hint]
        sep_apply (tts_carve_row tP i S.capN hcond)
        sep_apply (tts_carve_area cur (ttArea k Q S i) (ttArea k Q S (i + 1))
          (thTorsoX k Q (S.nodeHalfEdges i).length) (ttArea k Q S S.capN) hA1 hA2)
        have hdeg : S.nDeg[i]'(by wr_omega) = (S.nodeHalfEdges i).length := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at hdll; wr_omega
        sep_step from (⟨G, L, k, s, Q, Qc, S, i⟩ : ThTorsoIn)
        have hc1 : cur_1 = cur + ttArea k Q S (i + 1) := by rw [hcur_1, hA1]; wr_omega
        subst hc1
        sep_apply (tlTable_step_int S tds T hint tP)
        sep_apply (tlAssn_step_int S tds T hint)
        have hI1 : ∀ (hVA : S.ValidAdh G) (tN : S.ActiveNode), tN.1 < i + 1 →
            2 ≤ S.activeTree.degree tN →
            (Function.update tds i T tN.1).Ok (hVA.1.toSBD.torso tN) k := by
          intro hVA' tN h1 h2
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
          · rw [Function.update_of_ne (by wr_omega)]; exact hinv_1 hVA' tN h h2
          · rw [h, Function.update_self]; exact h_1 hVA' tN h h2
        have hI2 : ∀ t < i + 1, S.IsIntNode t → (Function.update tds i T t).AddrsOk w := by
          intro t ht hti
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
          · rw [Function.update_of_ne (by wr_omega)]; exact hinv_2 t h hti
          · rw [h, Function.update_self]; exact h_2
        have hI3 : tlSum S (Function.update tds i T) (i + 1) ≤ ttArea k Q S (i + 1) := by
          rw [tlSum_step_int S tds T hint, hA1]; wr_omega
        iterate 4 sep_step
      · -- A leaf.
        have hnint : ¬ S.IsIntNode i := by
          unfold SBDState.IsIntNode
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
          intro h; apply ‹lf ≠ 0›; rw [hlf_1]; exact h.2
        obtain ⟨e1, e2, hI1, hI2, hI3⟩ := hnot hnint
        sep_apply (sbdNodeAssn_unfold L S).symm
        sep_apply (sbdAssn_unfold L S).symm
        sep_apply (tts_carve_row tP i S.capN hcond)
        sep_apply (tlTable_step_not S tds hnint tP)
        sep_apply (tlAssn_step_not S tds hnint)
        rw [← e1]
        iterate 5 sep_step
    · -- A node that is not active.
      have hnint : ¬ S.IsIntNode i := by
        unfold SBDState.IsIntNode
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        intro h; apply ‹act ≠ 1›; rw [hact]; exact h.1
      obtain ⟨e1, e2, hI1, hI2, hI3⟩ := hnot hnint
      sep_apply (sbdNodeAssn_unfold L S).symm
      sep_apply (sbdAssn_unfold L S).symm
      sep_apply (tts_carve_row tP i S.capN hcond)
      sep_apply (tlTable_step_not S tds hnint tP)
      sep_apply (tlAssn_step_not S tds hnint)
      rw [← e1]
      iterate 5 sep_step
  · have hi : i = S.capN := by wr_omega
    subst hi
    have hI1 : ∀ (hVA : S.ValidAdh G) (tN : S.ActiveNode), 2 ≤ S.activeTree.degree tN →
        (tds tN.1).Ok (hVA.1.toSBD.torso tN) k :=
      fun hVA' tN h2 => hinv_1 hVA' tN tN.2.1 h2
    sep_run

end MinorDecomp
