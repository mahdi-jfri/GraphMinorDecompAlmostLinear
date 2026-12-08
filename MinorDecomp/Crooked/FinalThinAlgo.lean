module

public import MinorDecomp.Crooked.FinalMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM `touches4`, `prevMod2u`, and `finalizeThin` for Lemma 12.1
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Section 2: `touches4` and `finalizeThin` -/

/-- Register-only test returning `1` if `a ∈ {e0, e1, e2, e3} ∨ b ∈ {e0, e1, e2, e3}` else `0`. -/
wram_def touches4 (a, b, e0, e1, e2, e3) {
  if a == e0 { return 1 } else { skip }
  if a == e1 { return 1 } else { skip }
  if a == e2 { return 1 } else { skip }
  if a == e3 { return 1 } else { skip }
  if b == e0 { return 1 } else { skip }
  if b == e1 { return 1 } else { skip }
  if b == e2 { return 1 } else { skip }
  if b == e3 { return 1 } else { return 0 }
}

def touches4Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, b, e0, e1, e2, e3) args =>
    ⌜args = [a, b, e0, e1, e2, e3] ∧ a < 2 ^ w ∧ b < 2 ^ w ∧
      e0 < 2 ^ w ∧ e1 < 2 ^ w ∧ e2 < 2 ^ w ∧ e3 < 2 ^ w⌝
  post := fun (a, b, e0, e1, e2, e3) args ret =>
    ⌜args = [a, b, e0, e1, e2, e3] ∧ ret = if touches4Bool a b e0 e1 e2 e3 then 1 else 0⌝

def touches4Cost : ℕ := 50

theorem touches4_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some touches4) :
    Meets w p f ((touches4Spec w).withCost fun _ _ => touches4Cost) := by
  sep_enter ⟨a, b, e0, e1, e2, e3⟩ with ha hb h0 h1 h2 h3
  unfold touches4Cost
  sep_step; · sep_run; simp [touches4Bool, hcond]
  sep_step; sep_step; · sep_run; simp [touches4Bool, hcond_1]
  sep_step; sep_step; · sep_run; simp [touches4Bool, hcond_2]
  sep_step; sep_step; · sep_run; simp [touches4Bool, hcond_3]
  sep_step; sep_step; · sep_run; simp [touches4Bool, hcond_4]
  sep_step; sep_step; · sep_run; simp [touches4Bool, hcond_5]
  sep_step; sep_step; · sep_run; simp [touches4Bool, hcond_6]
  sep_step; sep_step
  · sep_run; simp [touches4Bool, hcond_7]
  · sep_run; simp [touches4Bool, hcond, hcond_1, hcond_2, hcond_3, hcond_4, hcond_5, hcond_6, hcond_7]

/-- Return `(s - 1) mod (2 * u)` without overflowing `2 * u`. -/
wram_def prevMod2u (s, u) {
  if s == 0 {
    return u + u - 1
  } else {
    return s - 1
  }
}

def prevMod2uSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (s, u) args => ⌜args = [s, u] ∧ 1 ≤ u ∧ s < 2 * u ∧ 2 * u < 2 ^ w⌝
  post := fun (s, u) args ret => ⌜args = [s, u] ∧ ret = if s = 0 then 2 * u - 1 else s - 1⌝

def prevMod2uCost : ℕ := 20

theorem prevMod2u_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some prevMod2u) :
    Meets w p f ((prevMod2uSpec w).withCost fun _ _ => prevMod2uCost) := by
  sep_enter ⟨s, u⟩ with hu1 hs h2u
  unfold prevMod2uCost
  sep_step
  · sep_run; simp [hcond]; wr_omega
  · sep_run

/-- Four-extremes thinning when `totalVisits slices = 0`: writes `q` valid unit segment indices to
`chosenPtr[0 .. q - 1]` in `O(u^2)` time. -/
wram_def finalizeThin (findP touchP prevP : ℕ) (q, u, slicesPtr, pairsPtr, ePtr, chosenPtr) {
  s := findP(u, pairsPtr, ePtr)
  e0 := mem[ePtr + s]
  e1 := mem[ePtr + (s + u - 1)]
  e2 := mem[ePtr + (s + u)]
  e3Idx := prevP(s, u)
  e3 := mem[ePtr + e3Idx]
  cnt := 0
  for k in 0 .. u {
    a := mem[pairsPtr + (k + k)]
    b := mem[pairsPtr + (k + k + 1)]
    t := touchP(a, b, e0, e1, e2, e3)
    if t == 1 {
      g := mem[slicesPtr + (k + k)]
      mem[chosenPtr + cnt] := g
      cnt := cnt + 1
    } else {
      skip
    }
  }
  for k in 0 .. u {
    if cnt < q {
      a := mem[pairsPtr + (k + k)]
      b := mem[pairsPtr + (k + k + 1)]
      t := touchP(a, b, e0, e1, e2, e3)
      if t == 0 {
        g := mem[slicesPtr + (k + k)]
        mem[chosenPtr + cnt] := g
        cnt := cnt + 1
      } else {
        skip
      }
    } else {
      skip
    }
  }
  return 0
}

structure FinalizeThinInput where
  S : Society
  q : ℕ
  Ps : List Path
  F : TrimmedSegFamily S (2 * q - 2) Ps
  segs : List PathSeg
  chainBase : Fin (2 * q - 2) → ℕ
  slices : List (ℕ × ℕ)
  initE : List ℕ
  initChosen : List ℕ

def finalizeThinSpec (w : ℕ) : Spec FinalizeThinInput where
  pre := fun inp args =>
    ⨆ (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ) (chosenPtr : ℕ),
      let u := 2 * inp.q - 2
      ⌜args = [inp.q, u, slicesPtr, pairsPtr, ePtr, chosenPtr] ∧
        inp.S.IsValid ∧ 4 ≤ inp.q ∧
        inp.Ps.length = u ∧
        (∀ k (hk : k < inp.Ps.length), (inp.Ps[k]'hk).verts.length = (inp.Ps[k]'hk).edges.length + 1) ∧
        inp.initE.length = 2 * u ∧ inp.initChosen.length = inp.q ∧
        (∀ p : Fin u, inp.chainBase p + (inp.F.chains p).length ≤ inp.segs.length) ∧
        (∀ p : Fin u, ∀ j (hj : j < (inp.F.chains p).length),
          inp.segs.getD (inp.chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (inp.F.chains p)[j]'hj) ∧
        VisitInv inp.S u inp.Ps inp.F inp.segs inp.chainBase inp.slices ∧
        totalVisits inp.slices = 0 ∧
        inp.segs.length < 2 ^ w ∧ inp.S.sites.length < 2 ^ w ∧
        slicesPtr + 2 * u < 2 ^ w ∧
        pairsPtr + 2 * u < 2 ^ w ∧
        ePtr + 2 * u < 2 ^ w ∧
        chosenPtr + inp.q < 2 ^ w⌝ *
      Assn.list slicesPtr (pairEnds inp.slices) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs inp.slices)) *
      Assn.list ePtr inp.initE *
      Assn.list chosenPtr inp.initChosen
  post := fun inp args ret =>
    ⨆ (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ) (chosenPtr : ℕ)
      (outE : List ℕ) (chosen : List ℕ),
      let u := 2 * inp.q - 2
      ⌜args = [inp.q, u, slicesPtr, pairsPtr, ePtr, chosenPtr] ∧ ret = 0 ∧
        outE.length = 2 * u ∧
        ChosenTxValid inp.S u inp.q inp.Ps inp.F inp.segs chosen⌝ *
      Assn.list slicesPtr (pairEnds inp.slices) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs inp.slices)) *
      Assn.list ePtr outE *
      Assn.list chosenPtr chosen

def finalizeThinCost (u : ℕ) : ℕ := findCrookedSplitCost u + 265 * u + 160

private def thinTouches (idxPairs : List (ℕ × ℕ)) (e0 e1 e2 e3 k : ℕ) : Bool :=
  let p := idxPairs.getD k (0, 0)
  touches4Bool p.1 p.2 e0 e1 e2 e3

set_option maxHeartbeats 1200000 in
theorem finalizeThin_meets {w : ℕ} {p : Program} {f findP touchP prevP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (finalizeThin findP touchP prevP))
    (hfind : Meets w p findP ((findCrookedSplitSpec w).withCost fun x _ => findCrookedSplitCost x.1.length))
    (htouch : Meets w p touchP ((touches4Spec w).withCost fun _ _ => touches4Cost))
    (hprev : Meets w p prevP ((prevMod2uSpec w).withCost fun _ _ => prevMod2uCost)) :
    Meets w p f ((finalizeThinSpec w).withCost fun inp _ => finalizeThinCost (2 * inp.q - 2)) := by
  sep_enter inp with hS hq hPs_len hPs_pe hElen hchlen hbase_le hbase_get hinv htv0
    hsegsfit hnfit hslptr hprptr heptr hchptr
  wr_set S := inp.S; wr_set q := inp.q; wr_set u := 2 * q - 2; wr_set Ps := inp.Ps; wr_set F := inp.F
  wr_set segs := inp.segs; wr_set chainBase := inp.chainBase; wr_set slices := inp.slices
  wr_set idxPairs := sliceIdxPairs segs slices
  have hlen : slices.length = u := hinv.1
  have hidx_len : idxPairs.length = u := by simp [idxPairs, sliceIdxPairs, hlen, u]
  have hidx_ge2 : 2 ≤ idxPairs.length := by rw [hidx_len]; dsimp only [u]; wr_omega
  have hpr_fit : ∀ x ∈ pairEnds idxPairs, x < 2 ^ w :=
    fun x hx => lt_trans (hinv.2.2.2.2.1 x hx) hnfit
  have hthin := finalizeThin_chosen_valid hS hq F hPs_len hPs_pe hbase_le hbase_get hinv htv0
  have ⟨hs_lt, hreq_le, hsum_ro, hvalid_ch⟩ := hthin
  wr_set s := findCrookedSplitIdx idxPairs
  wr_set E := insertionSort (pairEnds idxPairs)
  have hE_perm : E.Perm (pairEnds idxPairs) := insertionSort_perm _
  have hE_len : E.length = 2 * u := by rw [hE_perm.length_eq, length_pairEnds, hidx_len]
  have hE_fit : ∀ x ∈ E, x < 2 ^ w := fun x hx => hpr_fit x (hE_perm.subset hx)
  wr_set e0 := E.getD s 0; wr_set e1 := E.getD (s + u - 1) 0
  wr_set e2 := E.getD (s + u) 0; wr_set e3 := E.getD (if s = 0 then 2 * u - 1 else s - 1) 0
  have he0_eq : E[s]'(by wr_omega) = e0 := (List.getD_eq_getElem E 0 (by wr_omega)).symm
  have he1_eq : E[s + u - 1]'(by wr_omega) = e1 := (List.getD_eq_getElem E 0 (by wr_omega)).symm
  have he2_eq : E[s + u]'(by wr_omega) = e2 := (List.getD_eq_getElem E 0 (by wr_omega)).symm
  have he3_eq : E[if s = 0 then 2 * u - 1 else s - 1]'(by split_ifs <;> wr_omega) = e3 :=
    (List.getD_eq_getElem E 0 (by split_ifs <;> wr_omega)).symm
  have he0_fit : e0 < 2 ^ w := by rw [← he0_eq]; exact hE_fit _ (List.getElem_mem _)
  have he1_fit : e1 < 2 ^ w := by rw [← he1_eq]; exact hE_fit _ (List.getElem_mem _)
  have he2_fit : e2 < 2 ^ w := by rw [← he2_eq]; exact hE_fit _ (List.getElem_mem _)
  have he3_fit : e3 < 2 ^ w := by rw [← he3_eq]; exact hE_fit _ (List.getElem_mem _)
  let touches : ℕ → Bool := thinTouches idxPairs e0 e1 e2 e3
  wr_set req := (List.range u).filter touches
  wr_set opt := (List.range u).filter (fun k => !touches k)
  have hreq_le' : req.length ≤ 4 := hreq_le
  have hsum_ro' : req.length + opt.length = u := hsum_ro
  have hreq_mono : ∀ k, k ≤ u → ((List.range k).filter touches).length ≤ req.length := by
    intro k hk
    have hsub : List.range k <+: List.range u := by
      have : List.range u = List.range k ++ (List.range (u - k)).map (k + ·) := by
        have := List.range_add (n := k) (m := u - k); rwa [Nat.add_sub_of_le hk] at this
      exact ⟨_, this.symm⟩
    exact (hsub.sublist.filter touches).length_le
  have hE_len' : (insertionSort (pairEnds idxPairs)).length = 2 * u := hE_len
  have hs_lt' : findCrookedSplitIdx idxPairs < 2 * u := by wr_omega
  sep_step from (idxPairs, inp.initE)
  sep_step -- e0
  sep_step -- e1
  sep_step -- e2
  sep_step from (s, u) -- e3Idx := prevP(s, u)
  have he3Idx_lt : e3Idx < (insertionSort (pairEnds idxPairs)).length := by
    rw [he3Idx, hE_len']; split_ifs <;> wr_omega
  have hpe_sl_len : (pairEnds slices).length = 2 * u := by rw [length_pairEnds, hlen]
  have hpe_pr_len : (pairEnds idxPairs).length = 2 * u := by rw [length_pairEnds, hidx_len]
  sep_step -- e3 := mem[ePtr + e3Idx]
  sep_step -- cnt := 0
  have he3_loaded : e3_1 = e3 := by rw [he3_1, ← he3_eq]; congr 1
  sep_apply (show Assn.list chosenPtr inp.initChosen =
      Assn.list chosenPtr ((((List.range 0).filter touches).map fun k => (slices.getD k (0, 0)).1) ++
        inp.initChosen) by simp)
  -- Pass 1: collect all `k ∈ [0, u)` with `touches k = true`!
  sep_for (fun k (st : List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let pre := ((List.range k).filter touches).map fun j => (slices.getD j (0, 0)).1
    let cntK := ((List.range k).filter touches).length
    ⟨[q, u, slicesPtr, pairsPtr, ePtr, chosenPtr, s, e0, e1, e2,
      if s = 0 then 2 * u - 1 else s - 1, e3, cntK, k, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      k ≤ u ∧ cntK + st.1.length = q,
      115 * (u - k) + 125 * u + 45,
      [Assn.list slicesPtr (pairEnds slices),
       Assn.list pairsPtr (pairEnds idxPairs),
       Assn.list ePtr E,
       Assn.list chosenPtr (pre ++ st.1)]⟩)
    with ⟨pad, a_old, b_old, t_old, g_old⟩
  · have hget_p := pairEnds_getElem_pair (ps := idxPairs) (k := k) (by wr_omega)
    have ha_fit : (idxPairs[k]'(by wr_omega)).1 < 2 ^ w :=
      hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inl rfl⟩)
    have hb_fit : (idxPairs[k]'(by wr_omega)).2 < 2 ^ w :=
      hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inr rfl⟩)
    have hfilt_step := list_filter_range_step touches k
    have ht_eq : touches k = touches4Bool (idxPairs[k]'(by wr_omega)).1 (idxPairs[k]'(by wr_omega)).2 e0 e1 e2 e3 := by
      dsimp only [touches, thinTouches]; rw [List.getD_eq_getElem idxPairs (0, 0) (by wr_omega)]
    sep_step -- a
    sep_step -- b
    sep_step from ((idxPairs[k]'(by wr_omega)).1, (idxPairs[k]'(by wr_omega)).2, e0, e1, e2, e3)
    sep_step -- if t == 1
    · have htk : touches k = true := by
        rw [ht_eq]; cases h : touches4Bool (idxPairs[k]'(by wr_omega)).1 (idxPairs[k]'(by wr_omega)).2 e0 e1 e2 e3
        · rw [h] at ht; simp [ht] at hcond
        · rfl
      have hlen_lt : ((List.range k).filter touches).length < q := by
        have := hreq_mono (k + 1) (by wr_omega)
        rw [hfilt_step, htk] at this; simp at this; wr_omega
      have hpad_pos : 0 < pad.length := by wr_omega
      have hget_sl := (pairEnds_getElem_pair (ps := slices) (k := k) (by wr_omega)).1
      sep_step -- g := mem[slicesPtr + (k + k)]
      sep_step -- mem[chosenPtr + cnt] := g
      have hset_eq : ((((List.range k).filter touches).map fun j => (slices.getD j (0, 0)).1) ++ pad).set
          ((List.range k).filter touches).length
          ((pairEnds slices)[k + k]'(by wr_omega)) =
          (((List.range (k + 1)).filter touches).map fun j => (slices.getD j (0, 0)).1) ++ pad.tail := by
        have hlm : (((List.range k).filter touches).map fun j => (slices.getD j (0, 0)).1).length =
            ((List.range k).filter touches).length := List.length_map ..
        rw [← hlm, list_set_append_pad hpad_pos]; simp only [hfilt_step, htk, ↓reduceIte]
        rw [List.map_append, List.map_singleton, hget_sl, List.getD_eq_getElem slices (0, 0) (by wr_omega)]
      sep_apply (congrArg (Assn.list chosenPtr) hset_eq)
      sep_step -- cnt := cnt + 1
      all_goals first
        | (simp only [hfilt_step, htk, ↓reduceIte, List.length_append, List.length_singleton, List.length_tail]; try wr_omega)
        | (unfold touches4Cost; push_cast; wr_omega)
    · have htk : touches k = false := by
        rw [ht_eq]; cases h : touches4Bool (idxPairs[k]'(by wr_omega)).1 (idxPairs[k]'(by wr_omega)).2 e0 e1 e2 e3
        · rfl
        · rw [h] at ht; simp [ht] at hcond
      have hch_same : (((List.range k).filter touches).map fun j => (slices.getD j (0, 0)).1) ++ pad =
          (((List.range (k + 1)).filter touches).map fun j => (slices.getD j (0, 0)).1) ++ pad := by
        simp only [hfilt_step, htk, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      sep_apply (congrArg (Assn.list chosenPtr) hch_same)
      sep_step -- skip
      all_goals first
        | (simp only [hfilt_step, htk, Bool.false_eq_true, ↓reduceIte, List.append_nil]; try wr_omega)
        | (unfold touches4Cost; push_cast; wr_omega)
  · -- Pass 2: pad with non-touching slices up to `q`!
    wr_set reqCh := req.map fun j => (slices.getD j (0, 0)).1
    sep_apply (show Assn.list chosenPtr (reqCh ++ pad) =
        Assn.list chosenPtr ((req ++ ((List.range 0).filter fun j => !touches j).take (q - req.length)).map
          (fun j => (slices.getD j (0, 0)).1) ++ pad) by simp [reqCh])
    sep_for (fun k (st : List ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let optK := ((List.range k).filter fun j => !touches j).take (q - req.length)
      let pre := (req ++ optK).map fun j => (slices.getD j (0, 0)).1
      let cntK := req.length + optK.length
      ⟨[q, u, slicesPtr, pairsPtr, ePtr, chosenPtr, s, e0, e1, e2,
        if s = 0 then 2 * u - 1 else s - 1, e3, cntK, k, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
        k ≤ u ∧ cntK + st.1.length = q,
        115 * (u - k) + 25,
        [Assn.list slicesPtr (pairEnds slices),
         Assn.list pairsPtr (pairEnds idxPairs),
         Assn.list ePtr E,
         Assn.list chosenPtr (pre ++ st.1)]⟩)
      with ⟨pad2, a2_old, b2_old, t2_old, g2_old⟩
    · have hget_p := pairEnds_getElem_pair (ps := idxPairs) (k := k) (by wr_omega)
      have ha_fit : (idxPairs[k]'(by wr_omega)).1 < 2 ^ w :=
        hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inl rfl⟩)
      have hb_fit : (idxPairs[k]'(by wr_omega)).2 < 2 ^ w :=
        hpr_fit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inr rfl⟩)
      have hfilt_step := list_filter_range_step (fun j => !touches j) k
      have ht_eq : touches k = touches4Bool (idxPairs[k]'(by wr_omega)).1 (idxPairs[k]'(by wr_omega)).2 e0 e1 e2 e3 := by
        dsimp only [touches, thinTouches]; rw [List.getD_eq_getElem idxPairs (0, 0) (by wr_omega)]
      sep_step -- if cnt < q
      · have hopt_lt : ((List.range k).filter fun j => !touches j).length < q - req.length := by
          simp only [List.length_take] at hcond; wr_omega
        sep_step -- a
        sep_step -- b
        sep_step from ((idxPairs[k]'(by wr_omega)).1, (idxPairs[k]'(by wr_omega)).2, e0, e1, e2, e3)
        sep_step -- if t == 0
        · have htk : (!touches k) = true := by
            rw [ht_eq]; cases h : touches4Bool (idxPairs[k]'(by wr_omega)).1 (idxPairs[k]'(by wr_omega)).2 e0 e1 e2 e3
            · rfl
            · rw [h] at ht; simp [ht] at hcond_1
          have htake_step : (((List.range (k + 1)).filter fun j => !touches j).take (q - req.length)) =
              (((List.range k).filter fun j => !touches j).take (q - req.length)) ++ [k] := by
            simp only [hfilt_step, htk, ↓reduceIte]
            have hlen1 : ((List.range k).filter fun j => !touches j).length ≤ q - req.length := by wr_omega
            rw [List.take_append, List.take_of_length_le hlen1]
            congr 1; simp [show q - req.length - ((List.range k).filter fun j => !touches j).length ≥ 1 by wr_omega]
          have hpad_pos : 0 < pad2.length := by wr_omega
          have hget_sl := (pairEnds_getElem_pair (ps := slices) (k := k) (by wr_omega)).1
          sep_step -- g := mem[slicesPtr + (k + k)]
          sep_step -- mem[chosenPtr + cnt] := g
          have hset_eq : (((req ++ ((List.range k).filter fun j => !touches j).take (q - req.length)).map
                fun j => (slices.getD j (0, 0)).1) ++ pad2).set
              (req.length + (((List.range k).filter fun j => !touches j).take (q - req.length)).length)
              ((pairEnds slices)[k + k]'(by wr_omega)) =
              ((req ++ ((List.range (k + 1)).filter fun j => !touches j).take (q - req.length)).map
                fun j => (slices.getD j (0, 0)).1) ++ pad2.tail := by
            have hlm : ((req ++ ((List.range k).filter fun j => !touches j).take (q - req.length)).map
                  fun j => (slices.getD j (0, 0)).1).length =
                req.length + (((List.range k).filter fun j => !touches j).take (q - req.length)).length := by
              rw [List.length_map, List.length_append]
            rw [← hlm, list_set_append_pad hpad_pos, htake_step, hget_sl]
            simp only [List.map_append, List.map_singleton, List.append_assoc]
            rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)]
          sep_apply (congrArg (Assn.list chosenPtr) hset_eq)
          sep_step -- cnt := cnt + 1
          all_goals first
            | (simp only [htake_step, List.length_append, List.length_singleton, List.length_tail]; try wr_omega)
            | (unfold touches4Cost; push_cast; wr_omega)
        · have htk : (!touches k) = false := by
            rw [ht_eq]; cases h : touches4Bool (idxPairs[k]'(by wr_omega)).1 (idxPairs[k]'(by wr_omega)).2 e0 e1 e2 e3
            · rw [h] at ht; simp [ht] at hcond_1
            · rfl
          have hch_same : ((req ++ ((List.range k).filter fun j => !touches j).take (q - req.length)).map
                fun j => (slices.getD j (0, 0)).1) ++ pad2 =
              ((req ++ ((List.range (k + 1)).filter fun j => !touches j).take (q - req.length)).map
                fun j => (slices.getD j (0, 0)).1) ++ pad2 := by
            simp only [hfilt_step, htk, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          sep_apply (congrArg (Assn.list chosenPtr) hch_same)
          sep_step -- skip
          all_goals first
            | (simp only [hfilt_step, htk, Bool.false_eq_true, ↓reduceIte, List.append_nil]; try wr_omega)
            | (unfold touches4Cost; push_cast; wr_omega)
      · -- `cnt = q` already, so `q - req.length ≤ ((List.range k).filter (!touches ·)).length`!
        have hge : q - req.length ≤ ((List.range k).filter fun j => !touches j).length := by
          simp only [List.length_take] at hcond; wr_omega
        have htake_same : (((List.range (k + 1)).filter fun j => !touches j).take (q - req.length)) =
            (((List.range k).filter fun j => !touches j).take (q - req.length)) := by
          rw [hfilt_step, List.take_append_of_le_length hge]
        have hch_same : ((req ++ ((List.range k).filter fun j => !touches j).take (q - req.length)).map
              fun j => (slices.getD j (0, 0)).1) ++ pad2 =
            ((req ++ ((List.range (k + 1)).filter fun j => !touches j).take (q - req.length)).map
              fun j => (slices.getD j (0, 0)).1) ++ pad2 := by
          rw [htake_same]
        sep_apply (congrArg (Assn.list chosenPtr) hch_same)
        sep_step -- skip
        all_goals (rw [htake_same]; try wr_omega)
    · -- Exit of Pass 2 (`k = u`)!
      have hpad_nil : pad2 = [] := by
        have h1 : req.length + (opt.take (q - req.length)).length + pad2.length = q := by assumption
        have hlt_opt := List.length_take (i := q - req.length) (l := opt)
        have : pad2.length = 0 := by wr_omega
        exact List.eq_nil_of_length_eq_zero this
      subst hpad_nil
      sep_apply (show Assn.list chosenPtr (((req ++ opt.take (q - req.length)).map
            fun j => (slices.getD j (0, 0)).1) ++ []) =
          Assn.list chosenPtr ((req ++ opt.take (q - req.length)).map fun j => (slices.getD j (0, 0)).1) by
        simp)
      sep_step -- return 0
    -- Entry of Pass 2
    all_goals
      simp only [List.range_zero, List.filter_nil, List.take_nil, List.length_nil, Nat.add_zero]
      first | rfl | exact hinv_1_1
  -- Entry of Pass 1
  all_goals (first
    | (simp; done)
    | (unfold finalizeThinCost prevMod2uCost; rw [hidx_len]; simp only [Nat.sub_zero]; push_cast; wr_omega))


end MinorDecomp
