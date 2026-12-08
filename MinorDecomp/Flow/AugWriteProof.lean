module

public import MinorDecomp.Flow.ProgramDefs
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Verification of augmentation and output-writing procedures

This file proves the WordRAM specifications and linear-time bounds for:

* `flowAugRemove` (`flowAugRemove_meets`) and `flowAugAdd` (`flowAugAdd_meets`): the two
  augmentation passes along the BFS parent chain, each running in `O(n + 1)` steps.
* `flowWriteOnePath` (`flowWriteOnePath_meets`): encodes one traced `A–B` path in
  `O(P.verts.length + 1)` steps.
* `flowWritePaths` (`flowWritePaths_meets`): encodes `0 :: k :: (extractPaths n A f).flatMap Path.encode`
  in `O(n + 1)` steps.
* `flowWriteSep` (`flowWriteSep_meets`): encodes `1 :: encList (cutList n V (visPred n vis))` in
  `O(n + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-! ## Parent-chain helper for `flowAugRemove` and `flowAugAdd` -/

/-- For any node `Qs[idx]` in `FlowBfsInv`, `parArcsRev` stabilizes as soon as `fuel > idx`. -/
private theorem parArcsRev_eq_of_gt {G : Graph} {V A B : Set ℕ} {f : FlowState} {n hd : ℕ}
    {Qs vis par parE : List ℕ} {found : ℕ}
    (hi : FlowBfsInv G V A B f n hd Qs vis par parE found) :
    ∀ (idx : ℕ) (hidx : idx < Qs.length) (f₁ f₂ : ℕ), idx < f₁ → idx < f₂ →
      parArcsRev n par parE f₁ (Qs[idx]'hidx) = parArcsRev n par parE f₂ (Qs[idx]'hidx) := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx f₁ f₂ hf₁ hf₂
    obtain ⟨k₁, rfl⟩ : ∃ k₁, f₁ = k₁ + 1 := ⟨f₁ - 1, by wr_omega⟩
    obtain ⟨k₂, rfl⟩ : ∃ k₂, f₂ = k₂ + 1 := ⟨f₂ - 1, by wr_omega⟩
    simp only [parArcsRev]
    rcases (hi.parent_ok idx hidx).2 with ⟨hp_end, _⟩ | ⟨j, hji, hp_eq, _⟩
    · rw [List.getD_eq_getElem?_getD] at hp_end; simp [hp_end]
    · have hj_lt : j < Qs.length := by wr_omega
      have hp_lt : Qs[j]'hj_lt < n + n := hi.lt _ (List.getElem_mem hj_lt)
      simp only [hp_eq, hp_lt, ↓reduceIte]
      congr 1
      exact ih j hji hj_lt k₁ k₂ (by wr_omega) (by wr_omega)

/-- Stepping from `Qs[idx]` to its parent `p < n + n` peels off the head arc of `parArcsRev`. -/
private theorem parArcsRev_step {G : Graph} {V A B : Set ℕ} {f : FlowState} {n hd : ℕ}
    {Qs vis par parE : List ℕ} {found : ℕ}
    (hi : FlowBfsInv G V A B f n hd Qs vis par parE found)
    {idx : ℕ} (hidx : idx < Qs.length) (hlt : par.getD (Qs[idx]'hidx) 0 < n + n) :
    ∃ (j : ℕ) (hji : j < idx),
      let x := Qs[idx]'hidx
      let p := Qs[j]'(by wr_omega)
      par.getD x 0 = p ∧
      ResStep G V A B f (SplitNode.ofNat n p) (SplitNode.ofNat n x)
        (if n ≤ p ∧ x < n ∧ p - n ≠ x then some (parE.getD x 0) else none) ∧
      parArcsRev n par parE (idx + 1) x =
        (SplitNode.ofNat n p, SplitNode.ofNat n x,
          if n ≤ p ∧ x < n ∧ p - n ≠ x then some (parE.getD x 0) else none) ::
        parArcsRev n par parE (j + 1) p := by
  rcases (hi.parent_ok idx hidx).2 with ⟨hp_end, _⟩ | ⟨j, hji, hp_eq, hstep⟩
  · wr_omega
  · refine ⟨j, hji, hp_eq, hstep, ?_⟩
    simp only [parArcsRev, hp_eq, show Qs[j]'(by wr_omega) < n + n from hi.lt _ (List.getElem_mem _),
      ↓reduceIte]
    congr 1
    exact parArcsRev_eq_of_gt hi j (by wr_omega) idx (j + 1) hji (by wr_omega)

/-! ## Verification of `flowAugRemove` and `flowAugAdd` -/

/-- **Correctness and cost of `flowAugRemove`**: Pass 1 along the BFS parent chain runs in
`120 * n + 30` steps. -/
theorem flowAugRemove_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some flowAugRemove) :
    Meets w p f ((flowAugRemoveSpec w).withCost fun x _ => 120 * x.G.n + 30) := by
  sep_enter ⟨G, V, A, B, fl, fCur, Qs, vis, par, parE, found⟩ with hV hbfs hflt hfmem hnnw
  obtain ⟨idx₀, hidx₀, hq₀⟩ := List.getElem_of_mem hfmem
  have hle_q := hbfs.length_le
  have hpar_len := hbfs.par_len
  have hinit_eq : removeBackward fCur (parArcsRev G.n par parE (idx₀ + 1) found) =
      removeBackward fCur (parArcsRev G.n par parE (G.n + G.n) found) := by
    rw [← hq₀, parArcsRev_eq_of_gt hbfs idx₀ hidx₀ (idx₀ + 1) (G.n + G.n) (by wr_omega) (by wr_omega)]
  sep_step
  sep_step
  sep_step
  have hpar0 : par[found]'(by wr_omega) = par.getD found 0 := (List.getD_eq_getElem _ _ _).symm
  sep_while
    (fun (st : ℕ × FlowState × ℕ × ℕ) =>
      let (idx, fSt, wr, ur) := st
      let cur := Qs.getD idx 0
      (⟨[G.n, usedA, nextVA, prevVA, parA, found, G.n + G.n, cur, par.getD cur 0, wr, ur],
        idx < Qs.length ∧
          removeBackward fSt (parArcsRev G.n par parE (idx + 1) cur) =
            removeBackward fCur (parArcsRev G.n par parE (G.n + G.n) found),
        60 * idx + 15,
        [Assn.list usedA (usedList G.n fSt), Assn.list nextVA (nextVList G.n fSt),
         Assn.list prevVA (prevVList G.n fSt), Assn.list parA par]⟩ : SInv))
    (fun st => st.1)
    from (idx₀, fCur, 0, 0)
    with ⟨idx, fSt, wr, ur⟩
  · -- Loop body: `par.getD cur 0 < G.n + G.n`
    have hidx_lt : idx < Qs.length := hinv
    have hrem_eq : removeBackward fSt (parArcsRev G.n par parE (idx + 1) (Qs.getD idx 0)) =
        removeBackward fCur (parArcsRev G.n par parE (G.n + G.n) found) := hinv_1
    have hget_cur : Qs.getD idx 0 = Qs[idx]'hidx_lt := List.getD_eq_getElem _ _ hidx_lt
    have hcur_lt : Qs[idx]'hidx_lt < G.n + G.n := hbfs.lt _ (List.getElem_mem hidx_lt)
    obtain ⟨j, hji, hp_eq, hstep, harcs_step⟩ :=
      parArcsRev_step hbfs hidx_lt (hget_cur ▸ hcond)
    wr_set cur := Qs[idx]'hidx_lt
    wr_set p_v := Qs[j]'(by wr_omega)
    have hget_j : Qs.getD j 0 = p_v := List.getD_eq_getElem _ _ (by wr_omega)
    have hp_lt : p_v < G.n + G.n := hbfs.lt _ (List.getElem_mem (by wr_omega))
    rw [hget_cur] at hrem_eq
    rw [harcs_step, removeBackward, List.foldl_cons] at hrem_eq
    change removeBackward (applyRemoveStep fSt _) (parArcsRev G.n par parE (j + 1) p_v) = _ at hrem_eq
    have hpar_j : par[p_v]'(by wr_omega) = par.getD p_v 0 := (List.getD_eq_getElem _ _ _).symm
    have hp_is_j : par.getD (Qs.getD idx 0) 0 = Qs.getD j 0 := by rw [hget_cur, hp_eq, hget_j]
    sep_step
    · -- `p_v < G.n`: `ofNat n p_v = inNode p_v`, so `cur ≥ G.n` (`ofNat n cur = outNode (cur - G.n)`)
      have hp_lt_n : p_v < G.n := by rw [hget_cur, hp_eq] at hcond_1; exact hcond_1
      have hof_p : SplitNode.ofNat G.n p_v = .inNode p_v := by simp [SplitNode.ofNat, hp_lt_n]
      have hcur_ge : G.n ≤ cur := by
        by_contra hlt
        have hof_c : SplitNode.ofNat G.n cur = .inNode cur := by simp [SplitNode.ofNat, show cur < G.n by wr_omega]
        rw [hof_p, hof_c] at hstep; cases hstep
      have hof_c : SplitNode.ofNat G.n cur = .outNode (cur - G.n) := by
        simp [SplitNode.ofNat, show ¬ (cur < G.n) by wr_omega]
      rw [hof_p, hof_c] at hrem_eq
      sep_step; sep_step
      subst hw_1
      sep_step
      · -- `cur - G.n = p_v`: skip!
        have heq_wp : cur - G.n = p_v := by rw [hget_cur, hp_eq] at hcond_2; exact hcond_2
        simp only [applyRemoveStep, heq_wp, ne_eq, not_true_eq_false, ↓reduceIte] at hrem_eq
        sep_run
        sep_exists (j, fSt, Qs.getD idx 0 - G.n, ur)
        rw [← List.getD_eq_getElem _ 0]; congr 1; wr_omega
      · -- `cur - G.n ≠ p_v`: clear `nextV[cur - n]` and `prevV[p_v]`!
        have hne_wp : cur - G.n ≠ p_v := by rw [hget_cur, hp_eq] at hcond_2; exact hcond_2
        dsimp only [applyRemoveStep] at hrem_eq
        rw [show (if cur - G.n ≠ p_v then _ else _) = _ by split_ifs; rfl] at hrem_eq
        wr_set fSt' : FlowState := { fSt with
          nextV := Function.update fSt.nextV (cur - G.n) none
          prevV := Function.update fSt.prevV p_v none }
        have hnext_s : (nextVList G.n fSt).set (Qs.getD idx 0 - G.n) G.n = nextVList G.n fSt' := by
          rw [hget_cur]; exact nextVList_set_none G.n fSt (cur - G.n)
        have hprev_s : (prevVList G.n fSt).set (par.getD (Qs.getD idx 0) 0) G.n = prevVList G.n fSt' := by
          rw [hget_cur, hp_eq]
          exact prevVList_set_none G.n { fSt with nextV := Function.update fSt.nextV (cur - G.n) none } p_v
        sep_run
        rw [hnext_s, hprev_s]
        sep_exists (j, fSt', Qs.getD idx 0 - G.n, ur)
        rw [← List.getD_eq_getElem _ 0]; congr 1; wr_omega
    · -- `p_v ≥ G.n`: `ofNat n p_v = outNode (p_v - G.n)`, so `cur < G.n` (`ofNat n cur = inNode cur`)
      have hp_ge : G.n ≤ p_v := by rw [hget_cur, hp_eq] at hcond_1; wr_omega
      have hof_p : SplitNode.ofNat G.n p_v = .outNode (p_v - G.n) := by
        simp [SplitNode.ofNat, show ¬ (p_v < G.n) by wr_omega]
      have hcur_lt_n : cur < G.n := by
        by_contra hge
        have hof_c : SplitNode.ofNat G.n cur = .outNode (cur - G.n) := by
          simp [SplitNode.ofNat, show ¬ (cur < G.n) by wr_omega]
        rw [hof_p, hof_c] at hstep; cases hstep
      have hof_c : SplitNode.ofNat G.n cur = .inNode cur := by simp [SplitNode.ofNat, hcur_lt_n]
      rw [hof_p, hof_c] at hrem_eq
      sep_step; sep_step
      subst hu
      sep_step
      · -- `p_v - G.n = cur`: clear `used[p_v - n]`!
        have heq_uc : p_v - G.n = cur := by rw [hget_cur, hp_eq] at hcond_2; exact hcond_2
        simp only [applyRemoveStep, heq_uc, ↓reduceIte] at hrem_eq
        wr_set fSt' : FlowState := { fSt with used := Function.update fSt.used cur false }
        have hused_s : (usedList G.n fSt).set (par.getD (Qs.getD idx 0) 0 - G.n) 0 = usedList G.n fSt' := by
          rw [hget_cur, hp_eq, heq_uc]; exact usedList_set G.n fSt cur false
        sep_run
        rw [hused_s]
        sep_exists (j, fSt', wr, par.getD (Qs.getD idx 0) 0 - G.n)
        rw [← List.getD_eq_getElem _ 0]; congr 1; wr_omega
      · -- `p_v - G.n ≠ cur`: skip!
        have hne_uc : p_v - G.n ≠ cur := by rw [hget_cur, hp_eq] at hcond_2; exact hcond_2
        simp only [applyRemoveStep, hne_uc, ↓reduceIte] at hrem_eq
        sep_run
        sep_exists (j, fSt, wr, par.getD (Qs.getD idx 0) 0 - G.n)
        rw [← List.getD_eq_getElem _ 0]; congr 1; wr_omega
  · -- Loop exit: `¬ (par.getD cur 0 < G.n + G.n)`
    have hrem_eq := hinv_1
    have hnil : parArcsRev G.n par parE (idx + 1) (Qs.getD idx 0) = [] := by
      simp only [parArcsRev]; split_ifs <;> [wr_omega; rfl]
    rw [hnil, removeBackward, List.foldl_nil] at hrem_eq
    rw [hrem_eq]
    sep_run
  · rw [List.getD_eq_getElem _ _ hidx₀, hq₀]; exact hpar0

/-- **Correctness and cost of `flowAugAdd`**: Pass 2 along the BFS parent chain runs in
`140 * n + 30` steps. -/
theorem flowAugAdd_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some flowAugAdd) :
    Meets w p f ((flowAugAddSpec w).withCost fun x _ => 140 * x.G.n + 30) := by
  sep_enter ⟨G, V, A, B, fl, fCur, Qs, vis, par, parE, found⟩ with hV hbfs hflt hfmem hnnw
  obtain ⟨idx₀, hidx₀, hq₀⟩ := List.getElem_of_mem hfmem
  have hle_q := hbfs.length_le
  have hpar_len := hbfs.par_len
  have hparE_len := hbfs.parE_len
  have hinit_eq : addForward fCur (parArcsRev G.n par parE (idx₀ + 1) found) =
      addForward fCur (parArcsRev G.n par parE (G.n + G.n) found) := by
    rw [← hq₀, parArcsRev_eq_of_gt hbfs idx₀ hidx₀ (idx₀ + 1) (G.n + G.n) (by wr_omega) (by wr_omega)]
  sep_step
  sep_step
  sep_step
  have hpar0 : par[found]'(by wr_omega) = par.getD found 0 := (List.getD_eq_getElem _ _ _).symm
  sep_while
    (fun (st : ℕ × FlowState × ℕ × ℕ) =>
      let (idx, fSt, wr, ur) := st
      let cur := Qs.getD idx 0
      (⟨[G.n, usedA, nextVA, nextEA, prevVA, parA, parEA, found, G.n + G.n, cur, par.getD cur 0, wr, ur],
        idx < Qs.length ∧
          addForward fSt (parArcsRev G.n par parE (idx + 1) cur) =
            addForward fCur (parArcsRev G.n par parE (G.n + G.n) found),
        70 * idx + 15,
        [Assn.list usedA (usedList G.n fSt), Assn.list nextVA (nextVList G.n fSt),
         Assn.list nextEA (nextEList G.n fSt), Assn.list prevVA (prevVList G.n fSt),
         Assn.list parA par, Assn.list parEA parE]⟩ : SInv))
    (fun st => st.1)
    from (idx₀, fCur, 0, 0)
    with ⟨idx, fSt, wr, ur⟩
  · have hidx_lt : idx < Qs.length := hinv
    have hadd_eq : addForward fSt (parArcsRev G.n par parE (idx + 1) (Qs.getD idx 0)) =
        addForward fCur (parArcsRev G.n par parE (G.n + G.n) found) := hinv_1
    have hget_cur : Qs.getD idx 0 = Qs[idx]'hidx_lt := List.getD_eq_getElem _ _ hidx_lt
    have hcur_lt : Qs[idx]'hidx_lt < G.n + G.n := hbfs.lt _ (List.getElem_mem hidx_lt)
    obtain ⟨j, hji, hp_eq, hstep, harcs_step⟩ :=
      parArcsRev_step hbfs hidx_lt (hget_cur ▸ hcond)
    wr_set cur := Qs[idx]'hidx_lt
    wr_set p_v := Qs[j]'(by wr_omega)
    have hget_j : Qs.getD j 0 = p_v := List.getD_eq_getElem _ _ (by wr_omega)
    have hp_lt : p_v < G.n + G.n := hbfs.lt _ (List.getElem_mem (by wr_omega))
    rw [hget_cur] at hadd_eq
    rw [harcs_step, addForward, List.foldl_cons] at hadd_eq
    change addForward (applyAddStep fSt _) (parArcsRev G.n par parE (j + 1) p_v) = _ at hadd_eq
    have hpar_j : par[p_v]'(by wr_omega) = par.getD p_v 0 := (List.getD_eq_getElem _ _ _).symm
    have hp_is_j : par.getD (Qs.getD idx 0) 0 = Qs.getD j 0 := by rw [hget_cur, hp_eq, hget_j]
    sep_step
    · -- `p_v < G.n`: `ofNat n p_v = inNode p_v`, `cur ≥ G.n`
      have hp_lt_n : p_v < G.n := by rw [hget_cur, hp_eq] at hcond_1; exact hcond_1
      have hof_p : SplitNode.ofNat G.n p_v = .inNode p_v := by simp [SplitNode.ofNat, hp_lt_n]
      have hcur_ge : G.n ≤ cur := by
        by_contra hlt
        have hof_c : SplitNode.ofNat G.n cur = .inNode cur := by simp [SplitNode.ofNat, show cur < G.n by wr_omega]
        rw [hof_p, hof_c] at hstep; cases hstep
      have hof_c : SplitNode.ofNat G.n cur = .outNode (cur - G.n) := by
        simp [SplitNode.ofNat, show ¬ (cur < G.n) by wr_omega]
      rw [hof_p, hof_c] at hadd_eq
      sep_step; sep_step
      subst hw_1
      sep_step
      · -- `cur - G.n = p_v`: set `used[p_v] := 1`!
        have heq_wp : cur - G.n = p_v := by rw [hget_cur, hp_eq] at hcond_2; exact hcond_2
        simp only [applyAddStep, heq_wp, ↓reduceIte] at hadd_eq
        wr_set fSt' : FlowState := { fSt with used := Function.update fSt.used p_v true }
        have hused_s : (usedList G.n fSt).set (par.getD (Qs.getD idx 0) 0) 1 = usedList G.n fSt' := by
          rw [hget_cur, hp_eq]; exact usedList_set G.n fSt p_v true
        sep_run
        rw [hused_s]
        sep_exists (j, fSt', Qs.getD idx 0 - G.n, ur)
        rw [← List.getD_eq_getElem _ 0]; congr 1; wr_omega
      · -- `cur - G.n ≠ p_v`: skip!
        have hne_wp : p_v ≠ cur - G.n := by rw [hget_cur, hp_eq] at hcond_2; exact Ne.symm hcond_2
        simp only [applyAddStep, hne_wp, ↓reduceIte] at hadd_eq
        sep_run
        sep_exists (j, fSt, Qs.getD idx 0 - G.n, ur)
        rw [← List.getD_eq_getElem _ 0]; congr 1; wr_omega
    · -- `p_v ≥ G.n`: `ofNat n p_v = outNode (p_v - G.n)`, `cur < G.n`
      have hp_ge : G.n ≤ p_v := by rw [hget_cur, hp_eq] at hcond_1; wr_omega
      have hof_p : SplitNode.ofNat G.n p_v = .outNode (p_v - G.n) := by
        simp [SplitNode.ofNat, show ¬ (p_v < G.n) by wr_omega]
      have hcur_lt_n : cur < G.n := by
        by_contra hge
        have hof_c : SplitNode.ofNat G.n cur = .outNode (cur - G.n) := by
          simp [SplitNode.ofNat, show ¬ (cur < G.n) by wr_omega]
        rw [hof_p, hof_c] at hstep; cases hstep
      have hof_c : SplitNode.ofNat G.n cur = .inNode cur := by simp [SplitNode.ofNat, hcur_lt_n]
      rw [hof_p, hof_c] at hadd_eq
      sep_step; sep_step
      subst hu
      sep_step
      · -- `p_v - G.n = cur`: skip!
        have heq_uc : p_v - G.n = cur := by rw [hget_cur, hp_eq] at hcond_2; exact hcond_2
        simp only [heq_uc, ne_eq, not_true_eq_false, and_false, ↓reduceIte, applyAddStep] at hadd_eq
        sep_run
        sep_exists (j, fSt, wr, par.getD (Qs.getD idx 0) 0 - G.n)
        rw [← List.getD_eq_getElem _ 0]; congr 1; wr_omega
      · -- `p_v - G.n ≠ cur`: set `nextV[u] := cur; nextE[u] := parE[cur]; prevV[cur] := u`!
        have hne_uc : p_v - G.n ≠ cur := by rw [hget_cur, hp_eq] at hcond_2; exact hcond_2
        have hcond_e : G.n ≤ p_v ∧ cur < G.n ∧ p_v - G.n ≠ cur := ⟨hp_ge, hcur_lt_n, hne_uc⟩
        rw [show (if G.n ≤ p_v ∧ cur < G.n ∧ p_v - G.n ≠ cur then some (parE.getD cur 0) else none) =
            some (parE.getD cur 0) by split_ifs; rfl] at hadd_eq
        dsimp only [applyAddStep] at hadd_eq
        rw [show (if p_v - G.n ≠ cur then _ else _) = _ by split_ifs; rfl] at hadd_eq
        have hparE_q : parE[Qs.getD idx 0]'(by rw [hget_cur]; wr_omega) = parE.getD cur 0 := by
          rw [← List.getD_eq_getElem _ 0, hget_cur]
        wr_set fSt' : FlowState := { fSt with
          nextV := Function.update fSt.nextV (p_v - G.n) (some cur)
          nextE := Function.update fSt.nextE (p_v - G.n) (parE.getD cur 0)
          prevV := Function.update fSt.prevV cur (some (p_v - G.n)) }
        have hnv_s : (nextVList G.n fSt).set (par.getD (Qs.getD idx 0) 0 - G.n) (Qs.getD idx 0) =
            nextVList G.n fSt' := by
          rw [hget_cur, hp_eq]; exact nextVList_set_some G.n fSt (p_v - G.n) cur
        have hne_s : (nextEList G.n fSt).set (par.getD (Qs.getD idx 0) 0 - G.n)
            (parE[Qs.getD idx 0]'(by rw [hget_cur]; wr_omega)) = nextEList G.n fSt' := by
          rw [hparE_q, hget_cur, hp_eq]
          exact nextEList_set G.n { fSt with nextV := Function.update fSt.nextV (p_v - G.n) (some cur) }
            (p_v - G.n) (parE.getD cur 0)
        have hpv_s : (prevVList G.n fSt).set (Qs.getD idx 0) (par.getD (Qs.getD idx 0) 0 - G.n) =
            prevVList G.n fSt' := by
          rw [hget_cur, hp_eq]
          exact prevVList_set_some G.n
            { fSt with
              nextV := Function.update fSt.nextV (p_v - G.n) (some cur)
              nextE := Function.update fSt.nextE (p_v - G.n) (parE.getD cur 0) }
            cur (p_v - G.n)
        sep_run
        rw [hnv_s, hne_s, hpv_s]
        sep_exists (j, fSt', wr, par.getD (Qs.getD idx 0) 0 - G.n)
        rw [← List.getD_eq_getElem _ 0]; congr 1; wr_omega
  · have hadd_eq := hinv_1
    have hnil : parArcsRev G.n par parE (idx + 1) (Qs.getD idx 0) = [] := by
      simp only [parArcsRev]; split_ifs <;> [wr_omega; rfl]
    rw [hnil, addForward, List.foldl_nil] at hadd_eq
    rw [hadd_eq]
    sep_run
  · rw [List.getD_eq_getElem _ _ hidx₀, hq₀]; exact hpar0

/-! ## Verification of `flowWriteOnePath` -/

private theorem block_split_path (pos lv le bufLen : ℕ) (h : (1 + lv) + (1 + le) ≤ bufLen) :
    Assn.block pos bufLen =
      (⨆ y₀, pos ↦ y₀) * Assn.block (pos + 1) lv *
      (⨆ y₁, pos + 1 + lv ↦ y₁) * Assn.block (pos + 1 + lv + 1) le *
      Assn.block (pos + ((1 + lv) + (1 + le))) (bufLen - ((1 + lv) + (1 + le))) := by
  have h1 : bufLen = (1 + lv) + ((1 + le) + (bufLen - ((1 + lv) + (1 + le)))) := by wr_omega
  conv_lhs => rw [h1, Assn.block_add pos (1 + lv), Assn.block_add (pos + (1 + lv)) (1 + le)]
  have h2 : Assn.block pos (1 + lv) = (⨆ y₀, pos ↦ y₀) * Assn.block (pos + 1) lv := by
    rw [show 1 + lv = lv + 1 by wr_omega, Assn.block_succ, Assn.iSup_mul]
  have h3 : Assn.block (pos + (1 + lv)) (1 + le) =
      (⨆ y₁, pos + 1 + lv ↦ y₁) * Assn.block (pos + 1 + lv + 1) le := by
    rw [show 1 + le = le + 1 by wr_omega, Assn.block_succ, Assn.iSup_mul,
      show pos + (1 + lv) = pos + 1 + lv by wr_omega]
  rw [h2, h3, show pos + (1 + lv) + (1 + le) = pos + ((1 + lv) + (1 + le)) by wr_omega]
  ac_rfl

private theorem list_append_pathEncode (pos : ℕ) (P : Path) :
    (pos ↦ P.verts.length) * Assn.list (pos + 1) P.verts *
      (pos + 1 + P.verts.length ↦ P.edges.length) *
      Assn.list (pos + 1 + P.verts.length + 1) P.edges =
    Assn.list pos (Path.encode P) := by
  simp only [Path.encode, encList, Assn.list_append, Assn.list_cons, List.length_cons, mul_assoc]
  rw [show pos + (P.verts.length + 1) = pos + 1 + P.verts.length by wr_omega]

private theorem tracePath_steps {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) {n a : ℕ} (hV : ∀ v ∈ V, v < n)
    (haU : f.used a = true) (haA : a ∈ A) :
    (tracePath n f a).verts ≠ [] ∧ (tracePath n f a).edges.length + 1 = (tracePath n f a).verts.length ∧
    (∀ v ∈ (tracePath n f a).verts, v < n) ∧
    (tracePath n f a).verts[0]'(List.length_pos_of_ne_nil (tracePath_isABPath hf hV haU haA).1.1.1) = a ∧
    (∀ i (hi : i < (tracePath n f a).edges.length),
      f.nextV ((tracePath n f a).verts[i]'(by have := (tracePath_isABPath hf hV haU haA).1.1.2.2.1; wr_omega)) =
        some ((tracePath n f a).verts[i + 1]'(by have := (tracePath_isABPath hf hV haU haA).1.1.2.2.1; wr_omega)) ∧
      (tracePath n f a).edges[i]'hi =
        f.nextE ((tracePath n f a).verts[i]'(by have := (tracePath_isABPath hf hV haU haA).1.1.2.2.1; wr_omega))) ∧
    f.nextV ((tracePath n f a).verts[(tracePath n f a).verts.length - 1]'(by
      have := List.length_pos_of_ne_nil (tracePath_isABPath hf hV haU haA).1.1.1; wr_omega)) = none := by
  have hP := tracePath_isABPath hf hV haU haA
  have hne := hP.1.1.1
  have hlen := hP.1.1.2.2.1
  have hfirst : (tracePath n f a).verts[0]'(List.length_pos_of_ne_nil hne) = a := by
    rw [← path_first_eq_getElem hne]; exact hP.2.1
  have hlast_none : f.nextV ((tracePath n f a).verts[(tracePath n f a).verts.length - 1]'(by
      have := List.length_pos_of_ne_nil hne; wr_omega)) = none := by
    rw [← path_last_eq_getElem hne]
    exact hf.nextV_eq_none_of_mem_B hP.1.2.2.1
  have hstep : ∀ i (hi : i < (tracePath n f a).edges.length),
      f.nextV ((tracePath n f a).verts[i]'(by wr_omega)) =
        some ((tracePath n f a).verts[i + 1]'(by wr_omega)) ∧
      (tracePath n f a).edges[i]'hi = f.nextE ((tracePath n f a).verts[i]'(by wr_omega)) := by
    have haux : ∀ fuel v,
        ∀ i (hi : i < (traceEdges f fuel v).length)
          (hlt : i + 1 < (traceVerts f fuel v).length),
          f.nextV ((traceVerts f fuel v)[i]'(by wr_omega)) =
            some ((traceVerts f fuel v)[i + 1]'hlt) ∧
          (traceEdges f fuel v)[i]'hi = f.nextE ((traceVerts f fuel v)[i]'(by wr_omega)) := by
      intro fuel
      induction fuel with
      | zero => intro v i hi; simp [traceEdges] at hi
      | succ fuel ih =>
        intro v i hi hlt
        cases hnv : f.nextV v with
        | none => simp [traceEdges, hnv] at hi
        | some w =>
          simp only [traceVerts, traceEdges, hnv] at hi hlt ⊢
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, and_true]
            cases fuel with
            | zero => simp [traceVerts] at hlt
            | succ fuel' =>
              cases hnw : f.nextV w <;> simp [traceVerts, hnw, hnv]
          | succ i =>
            exact ih w i (by simpa using hi) (by simpa using hlt)
    intro i hi
    exact haux n a i hi (by change i + 1 < (tracePath n f a).verts.length; wr_omega)
  exact ⟨hne, hlen, fun v hv => hV v (hP.1.1.2.2.2.1 v hv), hfirst, hstep, hlast_none⟩

/-- **Correctness and cost of `flowWriteOnePath`**: writes `Path.encode (tracePath G.n f a)` in
`80 * (tracePath G.n f a).verts.length + 50` steps. -/
theorem flowWriteOnePath_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flowWriteOnePath) :
    Meets w p f ((flowWriteOnePathSpec w).withCost fun x _ =>
      80 * (tracePath x.G.n x.f x.a).verts.length + 50) := by
  sep_enter ⟨G, V, A, B, fl, a, bufLen⟩ with hV hfl haU haA hbuf hposw
  wr_set P := tracePath G.n fl a
  obtain ⟨hne, hlen, hltV, hfirst, hstep, hlast_none⟩ := tracePath_steps hfl hV haU haA
  change P.verts ≠ [] at hne
  change P.edges.length + 1 = P.verts.length at hlen
  change ∀ v ∈ P.verts, v < G.n at hltV
  change P.verts[0]'_ = a at hfirst
  change ∀ i (hi : i < P.edges.length),
    fl.nextV (P.verts[i]'_) = some (P.verts[i + 1]'_) ∧ P.edges[i]'hi = fl.nextE (P.verts[i]'_) at hstep
  change fl.nextV (P.verts[P.verts.length - 1]'_) = none at hlast_none
  have hpos_v : 0 < P.verts.length := List.length_pos_of_ne_nil hne
  have ha_lt : a < G.n := hfirst ▸ hltV _ (List.getElem_mem hpos_v)
  have henc_len : (Path.encode P).length = (1 + P.verts.length) + (1 + P.edges.length) := by
    simp [Path.encode, encList]; wr_omega
  sep_apply block_split_path pos P.verts.length P.edges.length bufLen (henc_len ▸ hbuf)
  sep_step
  sep_step
  have htake0 : Assn.list (pos + 1) (P.verts.take 0) * Assn.block (pos + 1 + 0) (P.verts.length - 0) =
      Assn.block (pos + 1) P.verts.length := by simp
  sep_apply htake0.symm
  sep_while
    (fun (len : ℕ) =>
      (⟨[G.n, nextVA, nextEA, a, pos, len,
         if h : len < P.verts.length then P.verts[len]'h else G.n, 0],
        len ≤ P.verts.length,
        35 * (P.verts.length - len) + (35 * P.verts.length + 35),
        [Assn.list nextVA (nextVList G.n fl), Assn.list nextEA (nextEList G.n fl),
         pos ↦ y₀, Assn.list (pos + 1) (P.verts.take len),
         Assn.block (pos + 1 + len) (P.verts.length - len),
         pos + 1 + P.verts.length ↦ y₁,
         Assn.block (pos + 1 + P.verts.length + 1) P.edges.length,
         Assn.block (pos + ((1 + P.verts.length) + (1 + P.edges.length)))
           (bufLen - ((1 + P.verts.length) + (1 + P.edges.length)))]⟩ : SInv))
    (fun len => P.verts.length - len)
    from 0
    with len
  · -- First `while v < n` body
    have hlt : len < P.verts.length := by
      by_contra hge; simp only [hge, ↓reduceDIte] at hcond; wr_omega
    simp only [hlt, ↓reduceDIte] at hcond ⊢
    have hv_lt : P.verts[len]'hlt < G.n := hltV _ (List.getElem_mem hlt)
    sep_apply Assn.block_open (a := pos + 1 + len) (n := P.verts.length - len) (by wr_omega)
    sep_step
    have hlist_app : Assn.list (pos + 1) (P.verts.take len) * (pos + 1 + len ↦ P.verts[len]'hlt) =
        Assn.list (pos + 1) (P.verts.take (len + 1)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, Assn.list_concat,
        List.length_take, Nat.min_eq_left (by wr_omega)]
    sep_apply hlist_app
    sep_step
    sep_step
    have hnext_get : (nextVList G.n fl)[P.verts[len]'hlt]'(by rw [length_nextVList]; exact hv_lt) =
        (fl.nextV (P.verts[len]'hlt)).getD G.n := nextVList_getElem fl _
    have hnext_eq : (fl.nextV (P.verts[len]'hlt)).getD G.n =
        if h : len + 1 < P.verts.length then P.verts[len + 1]'h else G.n := by
      by_cases h1 : len + 1 < P.verts.length
      · have hiE : len < P.edges.length := by wr_omega
        rw [(hstep len hiE).1]; simp [h1]
      · have hle_last : len = P.verts.length - 1 := by wr_omega
        have heq_v : P.verts[len]'hlt = P.verts[P.verts.length - 1]'(by wr_omega) := by congr 1
        rw [heq_v, hlast_none]; simp [h1]
    rw [hnext_get, hnext_eq]
  · -- Exit first `while`: `len = P.verts.length`
    have hlen_eq : len = P.verts.length := by
      by_contra hne_l
      have hlt : len < P.verts.length := by wr_omega
      simp only [hlt, ↓reduceDIte] at hcond
      have := hltV _ (List.getElem_mem hlt); wr_omega
    subst hlen_eq
    simp only [lt_self_iff_false, ↓reduceDIte, List.take_length, Nat.sub_self, Assn.block_zero]
    have hnext0_get : (nextVList G.n fl)[a]'(by rw [length_nextVList]; exact ha_lt) =
        (fl.nextV a).getD G.n := nextVList_getElem fl _
    have hnext0_eq : (fl.nextV a).getD G.n =
        if h : 0 < P.edges.length then P.verts[1]'(by wr_omega) else G.n := by
      by_cases h0 : 0 < P.edges.length
      · have hs := (hstep 0 h0).1; rw [hfirst] at hs; rw [hs]; simp [h0]
      · have heq : (0 : ℕ) = P.verts.length - 1 := by wr_omega
        have heqv : P.verts[0]'hpos_v = P.verts[P.verts.length - 1]'(by wr_omega) := by congr 1
        have hl := hlast_none; rw [← heqv, hfirst] at hl; rw [hl]; simp [h0]
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    have hetake0 : Assn.list (pos + 1 + P.verts.length + 1) (P.edges.take 0) *
        Assn.block (pos + 1 + P.verts.length + 1 + 0) (P.edges.length - 0) =
        Assn.block (pos + 1 + P.verts.length + 1) P.edges.length := by simp
    sep_apply hetake0.symm
    sep_while
      (fun (idx : ℕ) =>
        (⟨[G.n, nextVA, nextEA, a, pos + 1 + P.verts.length + 1 + idx, P.verts.length,
           P.verts.getD idx 0,
           if h : idx < P.edges.length then P.verts[idx + 1]'(by wr_omega) else G.n],
          idx ≤ P.edges.length,
          35 * (P.edges.length - idx) + 10,
          [Assn.list nextVA (nextVList G.n fl), Assn.list nextEA (nextEList G.n fl),
           pos ↦ P.verts.length, Assn.list (pos + 1) P.verts,
           pos + 1 + P.verts.length ↦ P.verts.length - 1,
           Assn.list (pos + 1 + P.verts.length + 1) (P.edges.take idx),
           Assn.block (pos + 1 + P.verts.length + 1 + idx) (P.edges.length - idx),
           Assn.block (pos + ((1 + P.verts.length) + (1 + P.edges.length)))
             (bufLen - ((1 + P.verts.length) + (1 + P.edges.length)))]⟩ : SInv))
      (fun idx => P.edges.length - idx)
      from 0
      with idx
    · -- Second `while nv < n` body
      have hlt : idx < P.edges.length := by
        by_contra hge; simp only [hge, ↓reduceDIte] at hcond_1; wr_omega
      simp only [hlt, ↓reduceDIte] at hcond_1 ⊢
      have hget_idx : P.verts.getD idx 0 = P.verts[idx]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have hget_succ : P.verts.getD (idx + 1) 0 = P.verts[idx + 1]'(by wr_omega) :=
        List.getD_eq_getElem _ _ (by wr_omega)
      rw [hget_idx]
      have hv_lt : P.verts[idx]'(by wr_omega) < G.n := hltV _ (List.getElem_mem _)
      have hnv_lt : P.verts[idx + 1]'(by wr_omega) < G.n := hltV _ (List.getElem_mem _)
      have hne_get : (nextEList G.n fl)[P.verts[idx]'(by wr_omega)]'(by rw [length_nextEList]; exact hv_lt) =
          P.edges[idx]'hlt := by
        rw [nextEList_getElem, (hstep idx hlt).2]
      have hnv_get : (nextVList G.n fl)[P.verts[idx + 1]'(by wr_omega)]'(by rw [length_nextVList]; exact hnv_lt) =
          if h : idx + 1 < P.edges.length then P.verts[idx + 2]'(by wr_omega) else G.n := by
        rw [nextVList_getElem]
        by_cases h1 : idx + 1 < P.edges.length
        · rw [(hstep (idx + 1) h1).1]; simp [h1]
        · have heq : idx + 1 = P.verts.length - 1 := by wr_omega
          have heqv : P.verts[idx + 1]'(by wr_omega) = P.verts[P.verts.length - 1]'(by wr_omega) := by congr 1
          rw [heqv, hlast_none]; simp [h1]
      sep_apply Assn.block_open (a := pos + 1 + P.verts.length + 1 + idx)
        (n := P.edges.length - idx) (by wr_omega)
      sep_step
      rw [hne_get]
      have hlist_e : Assn.list (pos + 1 + P.verts.length + 1) (P.edges.take idx) *
          (pos + 1 + P.verts.length + 1 + idx ↦ P.edges[idx]'hlt) =
          Assn.list (pos + 1 + P.verts.length + 1) (P.edges.take (idx + 1)) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, Assn.list_concat,
          List.length_take, Nat.min_eq_left (by wr_omega)]
      sep_apply hlist_e
      sep_step
      sep_step
      sep_step
    · -- Exit second `while`: `idx = P.edges.length`
      have hidx_eq : idx = P.edges.length := by
        by_contra hne_i
        have hlt : idx < P.edges.length := by wr_omega
        simp only [hlt, ↓reduceDIte] at hcond_1
        have := hltV _ (List.getElem_mem (by wr_omega : idx + 1 < P.verts.length)); wr_omega
      subst hidx_eq
      simp only [List.take_length, Nat.sub_self, Assn.block_zero,
        show P.verts.length - 1 = P.edges.length by wr_omega]
      sep_apply list_append_pathEncode pos P
      sep_step
      rw [← henc_len]
      sep_entail
      change pos + 1 + P.verts.length + 1 + P.edges.length = pos + P.encode.length
      wr_omega

/-! ## Verification of `flowWritePaths` and `flowWriteSep` -/

open Classical in
private noncomputable def donePaths (n : ℕ) (A : Set ℕ) (f : FlowState) (a : ℕ) : List Path :=
  ((List.range a).filter fun v => f.used v && decide (v ∈ A)).map (tracePath n f)

open Classical in
private noncomputable def remPaths (n : ℕ) (A : Set ℕ) (f : FlowState) (a : ℕ) : List Path :=
  (((List.range n).drop a).filter fun v => f.used v && decide (v ∈ A)).map (tracePath n f)

private theorem donePaths_append_remPaths (n : ℕ) (A : Set ℕ) (f : FlowState) {a : ℕ} (ha : a ≤ n) :
    donePaths n A f a ++ remPaths n A f a = extractPaths n A f := by
  simp only [donePaths, remPaths, extractPaths, flowStarts, ← List.map_append, ← List.filter_append]
  congr 2
  have h1 : (List.range n).take a = List.range a := by rw [List.take_range, Nat.min_eq_left ha]
  rw [← h1, List.take_append_drop]

open Classical in
private theorem donePaths_succ (n : ℕ) (A : Set ℕ) (f : FlowState) (a : ℕ) :
    donePaths n A f (a + 1) =
      if f.used a = true ∧ a ∈ A then donePaths n A f a ++ [tracePath n f a] else donePaths n A f a := by
  simp only [donePaths, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
    List.map_append]
  by_cases h : f.used a = true ∧ a ∈ A
  · simp [h]
  · simp [h]

open Classical in
private theorem remPaths_succ (n : ℕ) (A : Set ℕ) (f : FlowState) {a : ℕ} (ha : a < n) :
    remPaths n A f a =
      if f.used a = true ∧ a ∈ A then tracePath n f a :: remPaths n A f (a + 1) else remPaths n A f (a + 1) := by
  have hdrop : (List.range n).drop a = a :: (List.range n).drop (a + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [ha]), List.getElem_range]
  simp only [remPaths, hdrop, List.filter_cons]
  by_cases h : f.used a = true ∧ a ∈ A
  · simp [h]
  · simp [h]

/-- **Correctness and cost of `flowWritePaths`**: writes `0 :: k :: (extractPaths n A f).flatMap Path.encode`
in `200 * n + 60` steps. -/
theorem flowWritePaths_meets {w : ℕ} {p : Program} {f writeOneP : ℕ}
    (hp : p.procs[f]? = some (flowWritePaths writeOneP))
    (hwo : Meets w p writeOneP ((flowWriteOnePathSpec w).withCost fun x _ =>
      80 * (tracePath x.G.n x.f x.a).verts.length + 50)) :
    Meets w p f ((flowWritePathsSpec w).withCost fun x _ => 200 * x.G.n + 60) := by
  sep_enter ⟨G, markA, markB, markV, fl, bufLen⟩ with hmA hmB hmV hfl hbuf houtw hw2
  wr_set ps := extractPaths G.n (markSet markA) fl
  have hV : ∀ v ∈ markSet markV, v < G.n := fun v hv => hmV ▸ hv.1
  have hdisj : IsDisjointABPaths G (markSet markV) (markSet markA) (markSet markB) ps :=
    extractPaths_isDisjointABPaths hfl hV
  have hlen_ps : ps.length = flowVal G.n (markSet markA) fl := length_extractPaths G.n _ fl
  have htot_le : (0 :: ps.length :: ps.flatMap Path.encode).length ≤ 3 * G.n + 2 :=
    length_encode_disjointABPaths_le hV hdisj
  have hsum_verts_all : (ps.map fun P => P.verts.length).sum ≤ G.n := by
    have hnd_all : (ps.flatMap Path.verts).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun P hP => (hdisj.1 P hP).1.2.1, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij v hvi hvj
      exact hdisj.2 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => by simp at h; wr_omega) v hvi hvj
    have hlt_all : ∀ v ∈ ps.flatMap Path.verts, v < G.n := by
      intro v hv
      obtain ⟨P, hP, hvP⟩ := List.mem_flatMap.mp hv
      exact hV v ((hdisj.1 P hP).1.2.2.2.1 v hvP)
    rw [← List.length_flatMap, ← List.toFinset_card_of_nodup hnd_all]
    calc (ps.flatMap Path.verts).toFinset.card ≤ (Finset.range G.n).card :=
          Finset.card_le_card fun v hv => Finset.mem_range.mpr (hlt_all v (List.mem_toFinset.mp hv))
      _ = G.n := Finset.card_range G.n
  have hopen2 : Assn.block outA bufLen =
      ⨆ (y₀ : ℕ) (y₁ : ℕ), (outA ↦ y₀) * (outA + 1 ↦ y₁) * Assn.block (outA + 2) (bufLen - 2) := by
    have h := block_open_two outA (bufLen - 2)
    rwa [show bufLen - 2 + 2 = bufLen by wr_omega] at h
  sep_apply hopen2
  sep_step
  sep_step
  sep_step
  have hd0 : (donePaths G.n (markSet markA) fl 0).flatMap Path.encode = [] := by
    simp [donePaths]
  have hnil : Assn.list (outA + 2) ((donePaths G.n (markSet markA) fl 0).flatMap Path.encode) *
      Assn.block (outA + 2 + ((donePaths G.n (markSet markA) fl 0).flatMap Path.encode).length)
        (bufLen - 2 - ((donePaths G.n (markSet markA) fl 0).flatMap Path.encode).length) =
      Assn.block (outA + 2) (bufLen - 2) := by simp [hd0]
  sep_apply hnil.symm
  sep_for fun a =>
    let encDone := (donePaths G.n (markSet markA) fl a).flatMap Path.encode
    let remV := ((remPaths G.n (markSet markA) fl a).map fun P => P.verts.length).sum
    ⟨[G.n, mA, usedA, nextVA, nextEA, outA, flowVal G.n (markSet markA) fl,
      outA + 2 + encDone.length, a],
     a ≤ G.n,
     80 * remV + 100 * (G.n - a) + 10,
     [Assn.list mA markA, Assn.list usedA (usedList G.n fl),
      Assn.list nextVA (nextVList G.n fl), Assn.list nextEA (nextEList G.n fl),
      outA ↦ 0, outA + 1 ↦ flowVal G.n (markSet markA) fl,
      Assn.list (outA + 2) encDone,
      Assn.block (outA + 2 + encDone.length) (bufLen - 2 - encDone.length)]⟩
  · -- Loop body `a < G.n`
    have hsplit := donePaths_append_remPaths G.n (markSet markA) fl (by wr_omega : a ≤ G.n)
    have hrem := remPaths_succ G.n (markSet markA) fl hhi
    have hdone := donePaths_succ G.n (markSet markA) fl a
    have hused_get : (usedList G.n fl)[a]'(by rw [length_usedList]; exact hhi) =
        if fl.used a then 1 else 0 := usedList_getElem fl _
    have hgetA : markA[a]'(by wr_omega) = markA.getD a 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step
    · -- `used[a] ≠ 0`: `fl.used a = true`
      have haU : fl.used a = true := by
        rw [hused_get] at hcond; cases h : fl.used a <;> simp [h] at hcond ⊢
      sep_step
      · -- `markA[a] ≠ 0`: `a ∈ markSet markA`, call `writeOneP`!
        have haA : a ∈ markSet markA := ⟨by wr_omega, hgetA ▸ hcond_1⟩
        simp only [haU, haA, and_self, ↓reduceIte] at hdone hrem
        have hall : (ps.flatMap Path.encode).length =
            ((donePaths G.n (markSet markA) fl a).flatMap Path.encode).length +
            ((remPaths G.n (markSet markA) fl a).flatMap Path.encode).length := by
          change ((extractPaths G.n (markSet markA) fl).flatMap Path.encode).length = _
          rw [← hsplit, List.flatMap_append, List.length_append]
        have htot_flat : (ps.flatMap Path.encode).length ≤ 3 * G.n := by
          simp only [List.length_cons] at htot_le; wr_omega
        have hlen_bound : (Path.encode (tracePath G.n fl a)).length ≤
            bufLen - 2 - ((donePaths G.n (markSet markA) fl a).flatMap Path.encode).length := by
          have hrem_ge : (Path.encode (tracePath G.n fl a)).length ≤
              ((remPaths G.n (markSet markA) fl a).flatMap Path.encode).length := by
            rw [hrem, List.flatMap_cons, List.length_append]; wr_omega
          wr_omega
        have hposw_a : outA + 2 + ((donePaths G.n (markSet markA) fl a).flatMap Path.encode).length +
            (bufLen - 2 - ((donePaths G.n (markSet markA) fl a).flatMap Path.encode).length) < 2 ^ w := by
          wr_omega
        sep_step from ⟨G, markSet markV, markSet markA, markSet markB, fl, a,
          bufLen - 2 - ((donePaths G.n (markSet markA) fl a).flatMap Path.encode).length⟩ with hpos
        have happ : Assn.list (outA + 2) ((donePaths G.n (markSet markA) fl a).flatMap Path.encode) *
            Assn.list (outA + 2 + ((donePaths G.n (markSet markA) fl a).flatMap Path.encode).length)
              (Path.encode (tracePath G.n fl a)) =
            Assn.list (outA + 2) ((donePaths G.n (markSet markA) fl (a + 1)).flatMap Path.encode) := by
          rw [← Assn.list_append, hdone, List.flatMap_append, List.flatMap_singleton]
        sep_apply happ
        sep_run
        · rw [hdone, hrem]
          simp only [List.flatMap_append, List.flatMap_singleton, List.length_append,
            List.map_cons, List.sum_cons,
            show outA + 2 + ((donePaths G.n (markSet markA) fl a).flatMap Path.encode).length +
              (Path.encode (tracePath G.n fl a)).length =
              outA + 2 + (((donePaths G.n (markSet markA) fl a).flatMap Path.encode).length +
              (Path.encode (tracePath G.n fl a)).length) by wr_omega,
            show bufLen - 2 - ((donePaths G.n (markSet markA) fl a).flatMap Path.encode).length -
              (Path.encode (tracePath G.n fl a)).length =
              bufLen - 2 - (((donePaths G.n (markSet markA) fl a).flatMap Path.encode).length +
              (Path.encode (tracePath G.n fl a)).length) by wr_omega]
          sep_entail
        · rw [hpos, hdone, List.flatMap_append, List.flatMap_singleton, List.length_append]; wr_omega
      · -- `markA[a] == 0`
        have hneg : ¬ (fl.used a = true ∧ a ∈ markSet markA) :=
          fun h => h.2.2 (hgetA.symm.trans hcond_1)
        simp only [hneg, ↓reduceIte] at hdone hrem
        rw [hdone, hrem]
        sep_run
    · -- `used[a] == 0`
      have haU : fl.used a = false := by
        rw [hused_get] at hcond; cases h : fl.used a <;> simp [h] at hcond ⊢
      have hneg : ¬ (fl.used a = true ∧ a ∈ markSet markA) := fun h => by simp [haU] at h
      simp only [hneg, ↓reduceIte] at hdone hrem
      rw [hdone, hrem]
      sep_run
  · -- After `for a in 0 .. n`
    have hdone_n : donePaths G.n (markSet markA) fl G.n = ps := rfl
    have hcomb : (outA ↦ 0) * (outA + 1 ↦ flowVal G.n (markSet markA) fl) *
        Assn.list (outA + 2) (ps.flatMap Path.encode) =
        Assn.list outA (0 :: ps.length :: ps.flatMap Path.encode) := by
      rw [← hlen_ps, Assn.list_cons, Assn.list_cons, show outA + 1 + 1 = outA + 2 by wr_omega, mul_assoc]
    rw [hdone_n]
    sep_apply hcomb
    sep_step
    simp only [
      show outA + 2 + (ps.flatMap Path.encode).length =
        outA + (0 :: ps.length :: ps.flatMap Path.encode).length by simp; wr_omega,
      show bufLen - 2 - (ps.flatMap Path.encode).length =
        bufLen - (0 :: ps.length :: ps.flatMap Path.encode).length by simp; wr_omega]
    sep_entail
    · rw [hlen_ps]
    · simp only [ps]; wr_omega
  · have hrem0 : remPaths G.n (markSet markA) fl 0 = ps := by
      simp [remPaths, ps, extractPaths, flowStarts]
    rw [hrem0]
    wr_omega

open Classical in
/-- Prefix of `cutList` up to vertex `v`. -/
private noncomputable def cutPrefix (n : ℕ) (markV vis : List ℕ) (v : ℕ) : List ℕ :=
  (List.range v).filter fun x => decide (x ∈ cutOfClosed (markSet markV) (visPred n vis))

open Classical in
private theorem cutPrefix_succ (n : ℕ) (markV vis : List ℕ) (v : ℕ) :
    cutPrefix n markV vis (v + 1) =
      if v ∈ cutOfClosed (markSet markV) (visPred n vis) then
        cutPrefix n markV vis v ++ [v]
      else cutPrefix n markV vis v := by
  simp only [cutPrefix, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : v ∈ cutOfClosed (markSet markV) (visPred n vis) <;> simp [h]

private theorem cutPrefix_length_le (n : ℕ) (markV vis : List ℕ) (v : ℕ) :
    (cutPrefix n markV vis v).length ≤ v := by
  unfold cutPrefix
  exact (List.length_filter_le _ _).trans (by simp)

open Classical in
/-- Prefix of `reachList` up to vertex `v`. -/
private noncomputable def reachPrefix (n : ℕ) (markV vis : List ℕ) (v : ℕ) : List ℕ :=
  (List.range v).filter fun x => decide (x ∈ reachOfClosed (markSet markV) (visPred n vis))

open Classical in
private theorem reachPrefix_succ (n : ℕ) (markV vis : List ℕ) (v : ℕ) :
    reachPrefix n markV vis (v + 1) =
      if v ∈ reachOfClosed (markSet markV) (visPred n vis) then
        reachPrefix n markV vis v ++ [v]
      else reachPrefix n markV vis v := by
  simp only [reachPrefix, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : v ∈ reachOfClosed (markSet markV) (visPred n vis) <;> simp [h]

private theorem reachPrefix_length_le (n : ℕ) (markV vis : List ℕ) (v : ℕ) :
    (reachPrefix n markV vis v).length ≤ v := by
  unfold reachPrefix
  exact (List.length_filter_le _ _).trans (by simp)

/-- **Correctness and cost of `flowWriteSep`**: writes
`1 :: encList (cutList n V (visPred n vis)) ++ encList (reachList n V (visPred n vis))` in
`120 * n + 60` steps. -/
theorem flowWriteSep_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some flowWriteSep) :
    Meets w p f ((flowWriteSepSpec w).withCost fun x _ => 120 * x.n + 60) := by
  sep_enter ⟨n, markV, vis, bufLen⟩ with hmV hvis hbuf houtw hw2
  have hopen2 : Assn.block outA bufLen =
      ⨆ (y₀ : ℕ) (y₁ : ℕ), (outA ↦ y₀) * (outA + 1 ↦ y₁) * Assn.block (outA + 2) (bufLen - 2) := by
    have h := block_open_two outA (bufLen - 2)
    rwa [show bufLen - 2 + 2 = bufLen by wr_omega] at h
  sep_apply hopen2
  sep_step
  sep_step
  have hnil : Assn.list (outA + 2) (cutPrefix n markV vis 0) *
      Assn.block (outA + 2 + (cutPrefix n markV vis 0).length)
        (bufLen - 2 - (cutPrefix n markV vis 0).length) =
      Assn.block (outA + 2) (bufLen - 2) := by simp [cutPrefix]
  sep_apply hnil.symm
  sep_for fun v =>
    let S := cutPrefix n markV vis v
    ⟨[n, mV, visA, outA, S.length, v, 0, 0],
     v ≤ n,
     50 * (n - v) + (50 * n + 45),
     [Assn.list mV markV, Assn.list visA vis,
      outA ↦ 1, outA + 1 ↦ y₁,
      Assn.list (outA + 2) S,
      Assn.block (outA + 2 + S.length) (bufLen - 2 - S.length)]⟩
  · have hcut_s := cutPrefix_succ n markV vis v
    have hlen_le := cutPrefix_length_le n markV vis v
    have hgetV : markV[v]'(by wr_omega) = markV.getD v 0 := (List.getD_eq_getElem _ _ _).symm
    have hgetVis0 : vis[v]'(by wr_omega) = vis.getD v 0 := (List.getD_eq_getElem _ _ _).symm
    have hgetVis1 : vis[v + n]'(by wr_omega) = vis.getD (v + n) 0 := (List.getD_eq_getElem _ _ _).symm
    have hmem_iff : v ∈ cutOfClosed (markSet markV) (visPred n vis) ↔
        markV.getD v 0 ≠ 0 ∧ vis.getD v 0 ≠ 0 ∧ vis.getD (v + n) 0 = 0 := by
      simp only [cutOfClosed, Set.mem_ofPred_eq, markSet, visPred, SplitNode.vertex,
        SplitNode.toNat, hmV, hhi, true_and, not_and, Classical.not_not]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3 trivial⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun _ => h3⟩
    sep_step
    · sep_step
      · sep_step
        · -- `v ∈ cutOfClosed`: write `v` at `outA + 2 + cnt`!
          have hin : v ∈ cutOfClosed (markSet markV) (visPred n vis) :=
            hmem_iff.mpr ⟨hgetV ▸ hcond, hgetVis0 ▸ hcond_1, hgetVis1 ▸ hcond_2⟩
          simp only [hin, ↓reduceIte] at hcut_s
          sep_apply Assn.block_open (a := outA + 2 + (cutPrefix n markV vis v).length)
            (n := bufLen - 2 - (cutPrefix n markV vis v).length) (by wr_omega)
          sep_step
          have happ : Assn.list (outA + 2) (cutPrefix n markV vis v) *
              (outA + 2 + (cutPrefix n markV vis v).length ↦ v) =
              Assn.list (outA + 2) (cutPrefix n markV vis (v + 1)) := by
            rw [← Assn.list_concat, hcut_s]
          sep_apply happ
          sep_step
          simp only [hcut_s, List.length_append, List.length_singleton,
            show outA + 2 + (cutPrefix n markV vis v).length + 1 =
              outA + 2 + ((cutPrefix n markV vis v).length + 1) by wr_omega,
            show bufLen - 2 - (cutPrefix n markV vis v).length - 1 =
              bufLen - 2 - ((cutPrefix n markV vis v).length + 1) by wr_omega]
          sep_entail
        · have hnin : v ∉ cutOfClosed (markSet markV) (visPred n vis) :=
            fun h => hcond_2 (hgetVis1.trans (hmem_iff.mp h).2.2)
          simp only [hnin, ↓reduceIte] at hcut_s
          rw [hcut_s]; sep_run
      · have hnin : v ∉ cutOfClosed (markSet markV) (visPred n vis) :=
          fun h => (hmem_iff.mp h).2.1 (hgetVis0.symm.trans hcond_1)
        simp only [hnin, ↓reduceIte] at hcut_s
        rw [hcut_s]; sep_run
    · have hnin : v ∉ cutOfClosed (markSet markV) (visPred n vis) :=
        fun h => (hmem_iff.mp h).1 (hgetV.symm.trans hcond)
      simp only [hnin, ↓reduceIte] at hcut_s
      rw [hcut_s]; sep_run
  · -- After first `for v in 0 .. n`: write `cnt`, initialize `posA, cntA`, run second loop
    have hcut_n : cutPrefix n markV vis n = cutList n (markSet markV) (visPred n vis) := rfl
    have hlenS_le : (cutList n (markSet markV) (visPred n vis)).length ≤ n :=
      cutPrefix_length_le n markV vis n
    rw [hcut_n]
    generalize hS_def : cutList n (markSet markV) (visPred n vis) = S at hlenS_le ⊢
    sep_step
    sep_step
    sep_step
    sep_apply Assn.block_open (a := outA + 2 + S.length) (n := bufLen - 2 - S.length) (by wr_omega)
    have hnilA : Assn.list (outA + 2 + S.length + 1) (reachPrefix n markV vis 0) *
        Assn.block (outA + 2 + S.length + 1 + (reachPrefix n markV vis 0).length)
          (bufLen - 2 - S.length - 1 - (reachPrefix n markV vis 0).length) =
        Assn.block (outA + 2 + S.length + 1) (bufLen - 2 - S.length - 1) := by
      simp [reachPrefix]
    sep_apply hnilA.symm
    sep_for fun v =>
      let A := reachPrefix n markV vis v
      ⟨[n, mV, visA, outA, S.length, v, outA + 2 + S.length, A.length],
       v ≤ n,
       35 * (n - v) + 20,
       [Assn.list mV markV, Assn.list visA vis,
        outA ↦ 1, outA + 1 ↦ S.length, Assn.list (outA + 2) S,
        outA + 2 + S.length ↦ y,
        Assn.list (outA + 2 + S.length + 1) A,
        Assn.block (outA + 2 + S.length + 1 + A.length)
          (bufLen - 2 - S.length - 1 - A.length)]⟩
    · have hreach_s := reachPrefix_succ n markV vis v
      have hlenA_le := reachPrefix_length_le n markV vis v
      have hgetV : markV[v]'(by wr_omega) = markV.getD v 0 := (List.getD_eq_getElem _ _ _).symm
      have hgetVis0 : vis[v]'(by wr_omega) = vis.getD v 0 := (List.getD_eq_getElem _ _ _).symm
      have hmem_iff : v ∈ reachOfClosed (markSet markV) (visPred n vis) ↔
          markV.getD v 0 ≠ 0 ∧ vis.getD v 0 ≠ 0 := by
        simp only [reachOfClosed, Set.mem_ofPred_eq, markSet, visPred, SplitNode.vertex,
          SplitNode.toNat, hmV, hhi, true_and]
      sep_step
      · sep_step
        · -- `v ∈ reachOfClosed`: write `v` at `posA + 1 + cntA`!
          have hin : v ∈ reachOfClosed (markSet markV) (visPred n vis) :=
            hmem_iff.mpr ⟨hgetV ▸ hcond, hgetVis0 ▸ hcond_1⟩
          simp only [hin, ↓reduceIte] at hreach_s
          sep_apply Assn.block_open
            (a := outA + 2 + S.length + 1 + (reachPrefix n markV vis v).length)
            (n := bufLen - 2 - S.length - 1 - (reachPrefix n markV vis v).length) (by wr_omega)
          sep_step
          have happ : Assn.list (outA + 2 + S.length + 1) (reachPrefix n markV vis v) *
              (outA + 2 + S.length + 1 + (reachPrefix n markV vis v).length ↦ v) =
              Assn.list (outA + 2 + S.length + 1) (reachPrefix n markV vis (v + 1)) := by
            rw [← Assn.list_concat, hreach_s]
          sep_apply happ
          sep_step
          simp only [hreach_s, List.length_append, List.length_singleton,
            show outA + 2 + S.length + 1 + (reachPrefix n markV vis v).length + 1 =
              outA + 2 + S.length + 1 + ((reachPrefix n markV vis v).length + 1) by wr_omega,
            show bufLen - 2 - S.length - 1 - (reachPrefix n markV vis v).length - 1 =
              bufLen - 2 - S.length - 1 - ((reachPrefix n markV vis v).length + 1) by wr_omega]
          sep_entail
        · have hnin : v ∉ reachOfClosed (markSet markV) (visPred n vis) :=
            fun h => (hmem_iff.mp h).2 (hgetVis0.symm.trans hcond_1)
          simp only [hnin, ↓reduceIte] at hreach_s
          rw [hreach_s]; sep_run
      · have hnin : v ∉ reachOfClosed (markSet markV) (visPred n vis) :=
          fun h => (hmem_iff.mp h).1 (hgetV.symm.trans hcond)
        simp only [hnin, ↓reduceIte] at hreach_s
        rw [hreach_s]; sep_run
    · -- After second `for v in 0 .. n`
      have hreach_n : reachPrefix n markV vis n = reachList n (markSet markV) (visPred n vis) := rfl
      have hlenA_le : (reachList n (markSet markV) (visPred n vis)).length ≤ n :=
        reachPrefix_length_le n markV vis n
      rw [hreach_n]
      generalize hA_def : reachList n (markSet markV) (visPred n vis) = A_side at hlenA_le ⊢
      have hcomb : (outA ↦ 1) * (outA + 1 ↦ S.length) * Assn.list (outA + 2) S *
          (outA + 2 + S.length ↦ A_side.length) * Assn.list (outA + 2 + S.length + 1) A_side =
          Assn.list outA (1 :: encList S ++ encList A_side) := by
        rw [encList, encList, Assn.list_append, Assn.list_cons, Assn.list_cons, Assn.list_cons]
        simp only [List.length_cons,
          show outA + 1 + 1 = outA + 2 by wr_omega,
          show outA + (S.length + 1 + 1) = outA + 2 + S.length by wr_omega]
        ac_rfl
      sep_step
      sep_apply hcomb
      sep_step
      simp only [
        show outA + 2 + S.length + 1 + A_side.length =
          outA + (1 :: encList S ++ encList A_side).length by
            simp [encList, List.length_append, List.length_cons]; wr_omega,
        show bufLen - 2 - S.length - 1 - A_side.length =
          bufLen - (1 :: encList S ++ encList A_side).length by
            simp [encList, List.length_append, List.length_cons]; wr_omega]
      sep_entail
      · rw [hS_def, hA_def]; sep_entail
      · rw [hS_def, hA_def]; simp only [encList, List.length_append, List.length_cons]; wr_omega
      · rw [hS_def, hA_def]; simp only [encList, List.length_append, List.length_cons]; wr_omega

end MinorDecomp.Flow
