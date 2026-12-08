module

public import MinorDecomp.Folio.GenericToTableMath
public import MinorDecomp.Folio.TableQueryAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Generic-Folio Chunk Scanning (`GenericToTableScan`)

First stage of converting `IsGenericFolioOutput` into `IsFolioTable`:
1. `initXIdxProg`: fills `xIdx[X[p]] := p` on a `G.n`-word table initialized to `a = X.length`.
2. `scanOneChunkBranchProg`: scans one encoded branch list `encList bv`, sets `brOf[v] := u`
   for `v ∈ bv`, and emits `encList (chunkBranchLabel X bv)`.
3. `scanChunkBranchesProg`: scans all `rN` branch lists of `encLists W.branches`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Pure helper lemmas -/

private lemma list_getD_set_ite' {l : List ℕ} {i j x : ℕ} (hi : i < l.length) :
    (l.set i x).getD j 0 = if i = j then x else l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_set]
  · have hne : i ≠ j := by wr_omega
    simp only [hne, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-- Pure model of `initXIdxProg`: sets `xIdx[X[p]] := p` for `p = 0 .. k - 1`. -/
def initXIdxStep (X : List ℕ) (gn : ℕ) : ℕ → List ℕ
  | 0 => List.replicate gn X.length
  | k + 1 => (initXIdxStep X gn k).set (X.getD k 0) k

theorem initXIdxStep_length (X : List ℕ) (gn k : ℕ) :
    (initXIdxStep X gn k).length = gn := by
  induction k with
  | zero => simp [initXIdxStep]
  | succ k ih => simp [initXIdxStep, ih]

theorem initXIdxStep_getD {X : List ℕ} {gn : ℕ} (hnd : X.Nodup) (hX : ∀ v ∈ X, v < gn)
    {k : ℕ} (hk : k ≤ X.length) {v : ℕ} (hv : v < gn) :
    (initXIdxStep X gn k).getD v 0 =
      if v ∈ X.take k then X.idxOf v else X.length := by
  induction k with
  | zero =>
    simp only [initXIdxStep, List.take_zero, List.not_mem_nil, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
  | succ k ih =>
    have hk_lt : k < X.length := by wr_omega
    have hxk_lt : X.getD k 0 < gn := by
      rw [List.getD_eq_getElem _ _ hk_lt]; exact hX _ (List.getElem_mem hk_lt)
    simp only [initXIdxStep]
    rw [list_getD_set_ite' (by rw [initXIdxStep_length]; exact hxk_lt)]
    have htake : X.take (k + 1) = X.take k ++ [X[k]'hk_lt] := List.take_succ_eq_append_getElem hk_lt
    by_cases hveq : X.getD k 0 = v
    · subst hveq
      have hget : X.getD k 0 = X[k]'hk_lt := List.getD_eq_getElem _ _ hk_lt
      have hmem : X.getD k 0 ∈ X.take (k + 1) := by
        rw [hget, htake]; exact List.mem_append_right _ (List.mem_singleton_self _)
      have hidx : X.idxOf (X.getD k 0) = k := by
        rw [hget]; exact List.Nodup.idxOf_getElem hnd k hk_lt
      simp only [↓reduceIte, hmem, hidx]
    · simp only [hveq, ↓reduceIte]
      have hget : X.getD k 0 = X[k]'hk_lt := List.getD_eq_getElem _ _ hk_lt
      have hmem_iff : (v ∈ X.take (k + 1)) ↔ (v ∈ X.take k) := by
        rw [htake, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | rfl)
          · exact h
          · exact absurd hget hveq
        · exact Or.inl
      simp only [hmem_iff]
      exact ih (by wr_omega)

theorem initXIdx_full {X : List ℕ} {gn : ℕ} (hnd : X.Nodup) (hX : ∀ v ∈ X, v < gn)
    {v : ℕ} (hv : v < gn) :
    (initXIdxStep X gn X.length).getD v 0 = if v ∈ X then X.idxOf v else X.length := by
  simpa [List.take_length] using initXIdxStep_getD hnd hX le_rfl hv

/-- Pure fold updating `brOf[v] := u` for all `v ∈ bv`. -/
def setBranchOwner (u : ℕ) : List ℕ → List ℕ → List ℕ
  | [], brOf => brOf
  | v :: vs, brOf => setBranchOwner u vs (brOf.set v u)

theorem setBranchOwner_length (u : ℕ) (bv brOf : List ℕ) :
    (setBranchOwner u bv brOf).length = brOf.length := by
  induction bv generalizing brOf with
  | nil => rfl
  | cons v vs ih => simp [setBranchOwner, ih]

theorem setBranchOwner_append (u : ℕ) (l₁ l₂ brOf : List ℕ) :
    setBranchOwner u (l₁ ++ l₂) brOf = setBranchOwner u l₂ (setBranchOwner u l₁ brOf) := by
  induction l₁ generalizing brOf with
  | nil => rfl
  | cons v vs ih => exact ih _

theorem setBranchOwner_getD {u : ℕ} {bv brOf : List ℕ}
    (hbv : ∀ v ∈ bv, v < brOf.length) {w : ℕ} (hw : w < brOf.length) :
    (setBranchOwner u bv brOf).getD w 0 = if w ∈ bv then u else brOf.getD w 0 := by
  induction bv generalizing brOf with
  | nil => simp [setBranchOwner]
  | cons v vs ih =>
    have hv_lt : v < brOf.length := hbv v (List.mem_cons_self ..)
    have hvs_lt : ∀ x ∈ vs, x < (brOf.set v u).length := fun x hx => by
      rw [List.length_set]; exact hbv x (List.mem_cons_of_mem v hx)
    simp only [setBranchOwner]
    rw [ih hvs_lt (by simp [hw]), list_getD_set_ite' hv_lt]
    by_cases hws : w ∈ vs
    · simp [hws]
    · by_cases hvw : v = w
      · subst hvw; simp
      · have hne : w ≠ v := Ne.symm hvw; simp [hws, hvw, hne]

/-- Iterated `setBranchOwner` across the first `u` branch lists of `brVerts`. -/
def setAllBranchOwners (brVerts : List (List ℕ)) : ℕ → List ℕ → List ℕ
  | 0, brOf => brOf
  | u + 1, brOf => setBranchOwner u (brVerts.getD u []) (setAllBranchOwners brVerts u brOf)

theorem setAllBranchOwners_length (brVerts : List (List ℕ)) (k : ℕ) (brOf : List ℕ) :
    (setAllBranchOwners brVerts k brOf).length = brOf.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [setAllBranchOwners, setBranchOwner_length, ih]

theorem setAllBranchOwners_getD {brVerts : List (List ℕ)} {brOf : List ℕ}
    (hsub : ∀ u < brVerts.length, ∀ v ∈ brVerts.getD u [], v < brOf.length)
    (hdisj : ∀ u < brVerts.length, ∀ u' < brVerts.length, u ≠ u' →
      Disjoint (brVerts.getD u []).toFinset (brVerts.getD u' []).toFinset)
    {k : ℕ} (hk : k ≤ brVerts.length) {u v : ℕ} (hu : u < k) (hv : v ∈ brVerts.getD u []) :
    (setAllBranchOwners brVerts k brOf).getD v 0 = u := by
  induction k with
  | zero => wr_omega
  | succ k ih =>
    have hv_lt : v < brOf.length := hsub u (by wr_omega) v hv
    simp only [setAllBranchOwners]
    rw [setBranchOwner_getD (fun x hx => by rw [setAllBranchOwners_length]; exact hsub k (by wr_omega) x hx)
      (by rw [setAllBranchOwners_length]; exact hv_lt)]
    by_cases huk : u = k
    · subst huk; simp only [hv, ↓reduceIte]
    · have hnot : v ∉ brVerts.getD k [] := fun hmk =>
        Finset.disjoint_left.mp (hdisj u (by wr_omega) k (by wr_omega) huk)
          (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hmk)
      simp only [hnot, ↓reduceIte]
      exact ih (by wr_omega) (by wr_omega)

/-- Reconstructed label list for a single branch vertex list `bv`. -/
def chunkBranchLabel (X : List ℕ) (bv : List ℕ) : List ℕ :=
  bv.filterMap fun v => if v ∈ X then some (X.idxOf v) else none

theorem chunkBranchLabel_append (X l₁ l₂ : List ℕ) :
    chunkBranchLabel X (l₁ ++ l₂) = chunkBranchLabel X l₁ ++ chunkBranchLabel X l₂ := by
  simp [chunkBranchLabel]

/-! ## Section 1: `initXIdxProg` -/

wram_def initXIdxProg (a, xPtr, xIdxPtr) {
  for p in 0 .. a {
    v := mem[xPtr + p]
    mem[xIdxPtr + v] := p
    v := 0
  }
  return 0
}

def initXIdxSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (gn, X) args => ⨆ (xPtr : ℕ) (xIdxPtr : ℕ),
    ⌜args = [X.length, xPtr, xIdxPtr] ∧
      (∀ v ∈ X, v < gn) ∧
      xPtr + X.length < 2 ^ w ∧ xIdxPtr + gn < 2 ^ w ∧
      X.length + 2 < 2 ^ w ∧ gn < 2 ^ w⌝ *
    Assn.list xPtr X *
    Assn.list xIdxPtr (List.replicate gn X.length)
  post := fun (gn, X) args res => ⨆ (xPtr : ℕ) (xIdxPtr : ℕ),
    ⌜args = [X.length, xPtr, xIdxPtr] ∧ res = 0⌝ *
    Assn.list xPtr X *
    Assn.list xIdxPtr (initXIdxStep X gn X.length)

def initXIdxCost (a : ℕ) : ℕ := 45 * a + 35

theorem initXIdx_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some initXIdxProg) :
    Meets w prog f ((initXIdxSpec w).withCost fun x _ => initXIdxCost x.2.length) := by
  sep_enter ⟨gn, X⟩ with hX hxW hxiW haW hgnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_for fun p =>
    ⟨[X.length, xPtr, xIdxPtr, p, 0], p ≤ X.length, 30 * (X.length - p) + 5,
      [Assn.list xPtr X, Assn.list xIdxPtr (initXIdxStep X gn p)]⟩
  · have hlen := initXIdxStep_length X gn p
    have hvp : X[p]'hhi < gn := hX _ (List.getElem_mem hhi)
    sep_run
    simp only [initXIdxStep, List.getD_eq_getElem _ _ hhi]
  · sep_run
  · unfold initXIdxCost; push_cast; wr_omega

/-! ## Section 2: `scanOneChunkBranchProg` and `scanChunkBranchesProg` -/

wram_def scanOneChunkBranchProg (a, u, xIdxPtr, brOfPtr, bPtr, outPos, endOutCell) {
  len := mem[bPtr]
  p := bPtr + 1
  out := outPos + 1
  cnt := 0
  k := 0
  while k < len {
    v := mem[p]
    mem[brOfPtr + v] := u
    xi := mem[xIdxPtr + v]
    if xi < a {
      mem[out] := xi
      out := out + 1
      cnt := cnt + 1
    } else {
      skip
    }
    p := p + 1
    k := k + 1
  }
  mem[outPos] := cnt
  mem[endOutCell] := out
  return p
}

def scanOneChunkBranchSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (gn, u, X, xIdx, brOf, bv, cap) args =>
    ⨆ (xIdxPtr : ℕ) (brOfPtr : ℕ) (bPtr : ℕ) (outPos : ℕ) (endOutCell : ℕ),
    ⌜args = [X.length, u, xIdxPtr, brOfPtr, bPtr, outPos, endOutCell] ∧
      xIdx.length = gn ∧ brOf.length = gn ∧
      (∀ v < gn, xIdx.getD v 0 = if v ∈ X then X.idxOf v else X.length) ∧
      (∀ v ∈ bv, v < gn) ∧
      (encList (chunkBranchLabel X bv)).length ≤ cap ∧
      xIdxPtr + gn < 2 ^ w ∧ brOfPtr + gn < 2 ^ w ∧
      bPtr + (encList bv).length < 2 ^ w ∧
      outPos + cap < 2 ^ w ∧ endOutCell + 1 < 2 ^ w ∧
      bv.length + 2 < 2 ^ w ∧ u < 2 ^ w ∧ X.length + 2 < 2 ^ w⌝ *
    Assn.list xIdxPtr xIdx *
    Assn.list brOfPtr brOf *
    Assn.list bPtr (encList bv) *
    Assn.block outPos cap *
    Assn.block endOutCell 1
  post := fun (_gn, u, X, xIdx, brOf, bv, cap) args endP =>
    ⨆ (xIdxPtr : ℕ) (brOfPtr : ℕ) (bPtr : ℕ) (outPos : ℕ) (endOutCell : ℕ),
    ⌜args = [X.length, u, xIdxPtr, brOfPtr, bPtr, outPos, endOutCell] ∧
      endP = bPtr + (encList bv).length⌝ *
    Assn.list xIdxPtr xIdx *
    Assn.list brOfPtr (setBranchOwner u bv brOf) *
    Assn.list bPtr (encList bv) *
    Assn.list outPos (encList (chunkBranchLabel X bv)) *
    Assn.block (outPos + (encList (chunkBranchLabel X bv)).length)
      (cap - (encList (chunkBranchLabel X bv)).length) *
    (endOutCell ↦ outPos + (encList (chunkBranchLabel X bv)).length)

def scanOneChunkBranchCost (len : ℕ) : ℕ := 60 * len + 70

private lemma list_set_append_head_gt {xs ys : List ℕ} {v x : ℕ} :
    (xs ++ x :: ys).set xs.length v = xs ++ v :: ys := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem scanOneChunkBranch_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some scanOneChunkBranchProg) :
    Meets w prog f ((scanOneChunkBranchSpec w).withCost fun x _ =>
      scanOneChunkBranchCost x.2.2.2.2.2.1.length) := by
  sep_enter ⟨gn, u, X, xIdx, brOf0, bv, cap⟩ with hxiLen hbrLen hxiSpec hbv hcap hxiW hbrW hbW houtW heW hbvW huW haW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList bv).length = 1 + bv.length := by simp [encList]; wr_omega
  have hlbl_len : (encList (chunkBranchLabel X bv)).length = 1 + (chunkBranchLabel X bv).length := by
    simp [encList]; wr_omega
  have hcap_pos : 1 ≤ cap := by wr_omega
  refine se_unpack_block
    (pre := [Assn.list xIdxPtr xIdx, Assn.list brOfPtr brOf0, Assn.list bPtr (encList bv)])
    (post := [Assn.block endOutCell 1]) fun out0 hout0 => ?_
  simp only [List.cons_append, List.nil_append]
  refine se_unpack_block
    (pre := [Assn.list xIdxPtr xIdx, Assn.list brOfPtr brOf0, Assn.list bPtr (encList bv), Assn.list outPos out0])
    (post := []) fun ec0 hec0 => ?_
  simp only [List.cons_append, List.nil_append]
  rcases List.exists_cons_of_ne_nil (show out0 ≠ [] by intro h; rw [h] at hout0; simp at hout0; wr_omega) with ⟨hd0, rem0, hout_eq⟩
  subst hout_eq
  have hrem0_len : rem0.length = cap - 1 := by simp at hout0; wr_omega
  sep_step -- len := mem[bPtr]
  have hlen_eq : len = bv.length := ‹len = _›
  subst hlen_eq
  sep_step -- p := bPtr + 1
  sep_step -- out := outPos + 1
  sep_step -- cnt := 0
  sep_step -- k := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      let k := st.1; let v_ := st.2.1; let xi_ := st.2.2.1
      let rem := st.2.2.2.1; let pref := st.2.2.2.2.1; let brCur := st.2.2.2.2.2
      ⟨[X.length, u, xIdxPtr, brOfPtr, bPtr, outPos, endOutCell,
        bv.length, bPtr + 1 + k, outPos + 1 + pref.length, pref.length, k, v_, xi_],
       k ≤ bv.length ∧ 1 + pref.length + rem.length = cap ∧
         pref = chunkBranchLabel X (bv.take k) ∧ brCur = setBranchOwner u (bv.take k) brOf0,
       60 * (bv.length - k) + 25,
       [Assn.list xIdxPtr xIdx,
        Assn.list brOfPtr brCur,
        Assn.list bPtr (encList bv),
        Assn.list outPos ((hd0 :: pref) ++ rem),
        Assn.list endOutCell ec0]⟩)
    (fun st => bv.length - st.1)
    from (0, 0, 0, rem0, [], brOf0)
    with ⟨k, v_, xi_, rem, pref, brCur⟩
  · have hk_lt : k < bv.length := by wr_omega
    wr_set v := bv[k]'hk_lt
    have hv_lt : v < gn := hbv v (List.getElem_mem hk_lt)
    have hbr_cur_len : brCur.length = gn := by rw [hinv_3, setBranchOwner_length, hbrLen]
    have henc_get : (encList bv)[1 + k]'(by simp [encList]; wr_omega) = v := by
      rw [← List.getD_eq_getElem _ 0 (by simp [encList]; wr_omega)]
      have h1 : (encList bv).getD (1 + k) 0 = bv.getD k 0 := by rw [show 1 + k = k + 1 by wr_omega]; rfl
      rw [h1, List.getD_eq_getElem bv 0 hk_lt]
    have hxi_get : xIdx[v]'(by wr_omega) = xIdx.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have htake_succ : bv.take (k + 1) = bv.take k ++ [v] := List.take_succ_eq_append_getElem hk_lt
    have hset_succ : setBranchOwner u (bv.take (k + 1)) brOf0 = brCur.set v u := by
      rw [hinv_3, htake_succ, setBranchOwner_append]; rfl
    have hpref_le : (chunkBranchLabel X (bv.take (k + 1))).length ≤ (chunkBranchLabel X bv).length := by
      have hsp : bv = bv.take (k + 1) ++ bv.drop (k + 1) := (List.take_append_drop (k + 1) bv).symm
      conv_rhs => rw [hsp, chunkBranchLabel_append]
      rw [List.length_append]; wr_omega
    sep_step -- v := mem[p]
    have hv1_eq : v_1 = v := by rw [‹v_1 = _›]; convert henc_get using 1; congr 1; wr_omega
    subst hv1_eq
    sep_step -- mem[brOfPtr + v] := u
    sep_step -- xi := mem[xIdxPtr + v]
    sep_step -- if xi < a
    · have hvX : v ∈ X := by
        by_contra hnot
        have h1 := hxiSpec v hv_lt
        simp only [hnot, ↓reduceIte] at h1
        have hlt : xIdx.getD v 0 < X.length := by rw [← hxi_get]; exact ‹xIdx[v]'(by wr_omega) < X.length›
        wr_omega
      have hxi_val : xIdx.getD v 0 = X.idxOf v := by simpa [hvX] using hxiSpec v hv_lt
      have hpref_succ : chunkBranchLabel X (bv.take (k + 1)) = pref ++ [X.idxOf v] := by
        rw [hinv_2, htake_succ, chunkBranchLabel_append]; simp [chunkBranchLabel, hvX]
      have hrem_pos : 1 ≤ rem.length := by
        rw [hpref_succ, List.length_append, List.length_singleton] at hpref_le; wr_omega
      rcases List.exists_cons_of_ne_nil (show rem ≠ [] by intro h; rw [h] at hrem_pos; simp at hrem_pos) with ⟨c0, rem', rfl⟩
      sep_step -- reassoc / mem[out] := xi
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step -- p := p + 1
      wr_set prefNext := pref ++ [X.idxOf v]
      have hprefNext_eq : prefNext = chunkBranchLabel X (bv.take (k + 1)) := hpref_succ.symm
      have hprefNext_len : prefNext.length = pref.length + 1 := by simp [prefNext]
      have hset_out : ((hd0 :: pref) ++ c0 :: rem').set (pref.length + 1) (xIdx[v]'(by wr_omega)) =
          (hd0 :: prefNext) ++ rem' := by
        have hlen_l : (hd0 :: pref).length = pref.length + 1 := List.length_cons
        rw [← hlen_l, list_set_append_head_gt, hxi_get, hxi_val]
        simp [prefNext, List.cons_append]
      sep_apply (congrArg (Assn.list outPos) hset_out)
      clear_value prefNext
      sep_step -- k := k + 1
      all_goals first | wr_omega | exact hprefNext_eq | exact hset_succ.symm
    · have hvNotX : v ∉ X := by
        intro hmem
        have h1 := hxiSpec v hv_lt
        simp only [hmem, ↓reduceIte] at h1
        have hlt_idx : X.idxOf v < X.length := List.idxOf_lt_length_of_mem hmem
        have hge : ¬ xIdx.getD v 0 < X.length := by rw [← hxi_get]; wr_omega
        wr_omega
      have hpref_succ : pref = chunkBranchLabel X (bv.take (k + 1)) := by
        rw [hinv_2, htake_succ, chunkBranchLabel_append]; simp [chunkBranchLabel, hvNotX]
      sep_step -- skip
      sep_step -- p := p + 1
      sep_step -- k := k + 1
      all_goals first | wr_omega | exact hpref_succ | exact hset_succ.symm
  · have hkeq : k = bv.length := by wr_omega
    subst k
    have hpref_full : pref = chunkBranchLabel X bv := by simpa [List.take_length] using hinv_2
    have hbr_full : brCur = setBranchOwner u bv brOf0 := by simpa [List.take_length] using hinv_3
    subst hpref_full hbr_full
    sep_step -- mem[outPos] := cnt
    sep_step -- mem[endOutCell] := out
    have hset_hd : ((hd0 :: chunkBranchLabel X bv) ++ rem).set 0 (chunkBranchLabel X bv).length =
        encList (chunkBranchLabel X bv) ++ rem := by simp [encList]
    have hset_ec : ec0.set 0 (outPos + 1 + (chunkBranchLabel X bv).length) =
        [outPos + (encList (chunkBranchLabel X bv)).length] := by
      cases ec0 with | nil => simp at hec0 | cons _ t => cases t with
        | nil => simp [hlbl_len]; wr_omega | cons _ _ => simp at hec0
    sep_apply (show Assn.list outPos (((hd0 :: chunkBranchLabel X bv) ++ rem).set 0 (chunkBranchLabel X bv).length) ≤
        Assn.list outPos (encList (chunkBranchLabel X bv)) *
        Assn.block (outPos + (encList (chunkBranchLabel X bv)).length)
          (cap - (encList (chunkBranchLabel X bv)).length) by
      rw [hset_hd, Assn.list_append]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by wr_omega)))
    sep_apply (show Assn.list endOutCell (ec0.set 0 (outPos + 1 + (chunkBranchLabel X bv).length)) =
        (endOutCell ↦ outPos + (encList (chunkBranchLabel X bv)).length) by rw [hset_ec]; simp)
    sep_step -- return p
  · unfold scanOneChunkBranchCost; push_cast; wr_omega

/-- Scans all `rN` branch vertex lists of `encLists brVerts` at `bPtr`, filling `brOf` and emitting
`encLists (brVerts.map (chunkBranchLabel X))` at `lblOut`. Writes end of `lblOut` to `endLblCell`
and returns `bPtr + (encLists brVerts).length`. -/
wram_def scanChunkBranchesProg (oneBrP : ℕ) (a, xIdxPtr, brOfPtr, bPtr, lblOut, endLblCell) {
  rN := mem[bPtr]
  mem[lblOut] := rN
  p := bPtr + 1
  out := lblOut + 1
  u := 0
  while u < rN {
    p := oneBrP(a, u, xIdxPtr, brOfPtr, p, out, endLblCell)
    out := mem[endLblCell]
    u := u + 1
  }
  mem[endLblCell] := out
  return p
}

def scanChunkBranchesSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List (List ℕ) × ℕ) where
  pre := fun (gn, X, xIdx, brOf, brVerts, cap) args =>
    ⨆ (xIdxPtr : ℕ) (brOfPtr : ℕ) (bPtr : ℕ) (lblOut : ℕ) (endLblCell : ℕ),
    ⌜args = [X.length, xIdxPtr, brOfPtr, bPtr, lblOut, endLblCell] ∧
      xIdx.length = gn ∧ brOf.length = gn ∧
      (∀ v < gn, xIdx.getD v 0 = if v ∈ X then X.idxOf v else X.length) ∧
      (∀ u < brVerts.length, ∀ v ∈ brVerts.getD u [], v < gn) ∧
      (encLists (brVerts.map (chunkBranchLabel X))).length ≤ cap ∧
      xIdxPtr + gn < 2 ^ w ∧ brOfPtr + gn < 2 ^ w ∧
      bPtr + (encLists brVerts).length < 2 ^ w ∧
      lblOut + cap < 2 ^ w ∧ endLblCell + 1 < 2 ^ w ∧
      (encLists brVerts).length + 2 < 2 ^ w ∧ X.length + 2 < 2 ^ w⌝ *
    Assn.list xIdxPtr xIdx *
    Assn.list brOfPtr brOf *
    Assn.list bPtr (encLists brVerts) *
    Assn.block lblOut cap *
    Assn.block endLblCell 1
  post := fun (_gn, X, xIdx, brOf, brVerts, cap) args endP =>
    ⨆ (xIdxPtr : ℕ) (brOfPtr : ℕ) (bPtr : ℕ) (lblOut : ℕ) (endLblCell : ℕ),
    ⌜args = [X.length, xIdxPtr, brOfPtr, bPtr, lblOut, endLblCell] ∧
      endP = bPtr + (encLists brVerts).length⌝ *
    Assn.list xIdxPtr xIdx *
    Assn.list brOfPtr (setAllBranchOwners brVerts brVerts.length brOf) *
    Assn.list bPtr (encLists brVerts) *
    Assn.list lblOut (encLists (brVerts.map (chunkBranchLabel X))) *
    Assn.block (lblOut + (encLists (brVerts.map (chunkBranchLabel X))).length)
      (cap - (encLists (brVerts.map (chunkBranchLabel X))).length) *
    (endLblCell ↦ lblOut + (encLists (brVerts.map (chunkBranchLabel X))).length)

def scanChunkBranchesCost (brVerts : List (List ℕ)) : ℕ :=
  100 * (encLists brVerts).length + 90

private lemma encLists_split_at (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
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

theorem scanChunkBranches_meets {w : ℕ} {prog : Program} {f oneBrP : ℕ}
    (hp : prog.procs[f]? = some (scanChunkBranchesProg oneBrP))
    (hone : Meets w prog oneBrP ((scanOneChunkBranchSpec w).withCost fun x _ =>
      scanOneChunkBranchCost x.2.2.2.2.2.1.length)) :
    Meets w prog f ((scanChunkBranchesSpec w).withCost fun x _ =>
      scanChunkBranchesCost x.2.2.2.2.1) := by
  sep_enter ⟨gn, X, xIdx, brOf0, brVerts, cap⟩ with hxiLen hbrLen hxiSpec hbv hcap hxiW hbrW hbW hlW heW hb2W haW
  wr_set lbls := brVerts.map (chunkBranchLabel X)
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hcap_pos : 1 ≤ cap := by
    have : 1 ≤ (encLists lbls).length := by simp [encLists]
    wr_omega
  have hrN_le_enc : brVerts.length + 1 ≤ (encLists brVerts).length := by
    unfold encLists; rw [List.length_cons]
    have : brVerts.length ≤ (brVerts.flatMap encList).length := by
      induction brVerts with | nil => simp | cons l t ih => simp [encList]; wr_omega
    wr_omega
  sep_apply (show Assn.block lblOut cap = Assn.block lblOut 1 * Assn.block (lblOut + 1) (cap - 1) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  refine se_unpack_block
    (pre := [Assn.list xIdxPtr xIdx, Assn.list brOfPtr brOf0, Assn.list bPtr (encLists brVerts)])
    (post := [Assn.block (lblOut + 1) (cap - 1), Assn.block endLblCell 1]) fun hd0 hhd0 => ?_
  simp only [List.cons_append, List.nil_append]
  sep_step -- rN := mem[bPtr]
  have hrN_eq : rN = brVerts.length := ‹rN = _›
  subst hrN_eq
  sep_step -- mem[lblOut] := rN
  have hhd_eq : hd0.set 0 brVerts.length = [brVerts.length] := by
    cases hd0 with | nil => simp at hhd0 | cons _ t => cases t with | nil => simp | cons _ _ => simp at hhd0
  sep_apply (congrArg (Assn.list lblOut) hhd_eq)
  sep_step -- p := bPtr + 1
  sep_step -- out := lblOut + 1
  sep_step -- u := 0
  sep_while
    (fun (st : ℕ × List ℕ × List ℕ) =>
      let u := st.1; let lPref := st.2.1; let brCur := st.2.2
      let pLen := encListsPrefixLen brVerts u
      ⟨[X.length, xIdxPtr, brOfPtr, bPtr, lblOut, endLblCell,
        brVerts.length, bPtr + pLen, lblOut + lPref.length, u],
       u ≤ brVerts.length ∧ lPref = lbls.length :: ((lbls.take u).flatMap encList) ∧
         brCur = setAllBranchOwners brVerts u brOf0 ∧ lPref.length ≤ cap,
       100 * ((encLists brVerts).length - pLen) + 30,
       [Assn.list xIdxPtr xIdx,
        Assn.list brOfPtr brCur,
        Assn.list bPtr (encLists brVerts),
        Assn.list lblOut lPref,
        Assn.block (lblOut + lPref.length) (cap - lPref.length),
        Assn.block endLblCell 1]⟩)
    (fun st => brVerts.length - st.1)
    from (0, [brVerts.length], brOf0)
    with ⟨u, lPref, brCur⟩
  · have hu_lt : u < brVerts.length := by wr_omega
    have hu_lbl : u < lbls.length := by simp [lbls, hu_lt]
    wr_set bv := brVerts[u]'hu_lt
    have hbv_eq : brVerts.getD u [] = bv := List.getD_eq_getElem _ _ hu_lt
    have hbv_lt : ∀ v ∈ bv, v < gn := fun v hv => hbv u hu_lt v (hbv_eq.symm ▸ hv)
    have hsp := encLists_split_at brVerts hu_lt
    wr_set bPre := brVerts.length :: (brVerts.take u).flatMap encList
    wr_set bSuf := (brVerts.drop (u + 1)).flatMap encList
    have hbPre_len : bPre.length = encListsPrefixLen brVerts u := by simp [bPre, encListsPrefixLen]; wr_omega
    have hb_rejoin : Assn.list bPtr bPre *
        Assn.list (bPtr + encListsPrefixLen brVerts u) (encList bv) *
        Assn.list (bPtr + encListsPrefixLen brVerts u + (encList bv).length) bSuf =
        Assn.list bPtr (encLists brVerts) := by
      rw [hsp, Assn.list_append, Assn.list_append, hbPre_len]
      simp only [List.length_append, hbPre_len, ← Nat.add_assoc]; rfl
    have hb_len_eq : (encLists brVerts).length = encListsPrefixLen brVerts u + (encList bv).length + bSuf.length := by
      rw [hsp, List.length_append, List.length_append, hbPre_len]
    wr_set lPrefNext := lPref ++ encList (chunkBranchLabel X bv)
    have hlPref_next : lPrefNext = lbls.length :: ((lbls.take (u + 1)).flatMap encList) := by
      rw [List.take_succ_eq_append_getElem hu_lbl, List.flatMap_append, List.flatMap_singleton]
      simp [lPrefNext, hinv_1, lbls, bv]
    have hlPref_le : lPref.length + (encList (chunkBranchLabel X bv)).length ≤ cap := by
      have htot : (lbls.length :: ((lbls.take (u + 1)).flatMap encList)).length ≤ (encLists lbls).length := by
        unfold encLists; simp only [List.length_cons]
        have : lbls = lbls.take (u + 1) ++ lbls.drop (u + 1) := (List.take_append_drop (u + 1) lbls).symm
        conv_rhs => rw [this, List.flatMap_append, List.length_append]
        wr_omega
      rw [← hlPref_next] at htot; simp only [lPrefNext, List.length_append] at htot; wr_omega
    have hbr_cur_len : brCur.length = gn := by rw [hinv_2, setAllBranchOwners_length, hbrLen]
    have hbv_W : bv.length + 2 < 2 ^ w := by simp only [encList, List.length_cons] at hb_len_eq; wr_omega
    have hb_sliceW : bPtr + encListsPrefixLen brVerts u + (encList bv).length < 2 ^ w := by wr_omega
    have hl_sliceW : lblOut + lPref.length + (cap - lPref.length) < 2 ^ w := by wr_omega
    sep_apply hb_rejoin.symm
    sep_step from (gn, u, X, xIdx, brCur, bv, cap - lPref.length) -- p := oneBrP(...)
    sep_apply hb_rejoin
    sep_step -- out := mem[endLblCell]
    have hlPrefNext_len : lPrefNext.length = lPref.length + (encList (chunkBranchLabel X bv)).length := by
      simp [lPrefNext]
    sep_apply (show Assn.list lblOut lPref *
        Assn.list (lblOut + lPref.length) (encList (chunkBranchLabel X bv)) =
        Assn.list lblOut lPrefNext by rw [Assn.list_append])
    sep_apply (show Assn.block (lblOut + lPref.length + (encList (chunkBranchLabel X bv)).length)
        (cap - lPref.length - (encList (chunkBranchLabel X bv)).length) =
        Assn.block (lblOut + lPrefNext.length) (cap - lPrefNext.length) by
      rw [hlPrefNext_len]; congr 1 <;> wr_omega)
    sep_apply (show (endLblCell ↦ lblOut + lPref.length + (encList (chunkBranchLabel X bv)).length) ≤
        Assn.block endLblCell 1 by
      simpa using (Assn.list_le_block (a := endLblCell)
        (l := [lblOut + lPref.length + (encList (chunkBranchLabel X bv)).length]) (n := 1) rfl))
    have hbr_next : setBranchOwner u bv brCur = setAllBranchOwners brVerts (u + 1) brOf0 := by
      simp only [setAllBranchOwners, hbv_eq, hinv_2]
    have hp_next : encListsPrefixLen brVerts (u + 1) = encListsPrefixLen brVerts u + (encList bv).length := by
      rw [encListsPrefixLen_succ brVerts hu_lt, hbv_eq]; simp [encList]; wr_omega
    have hcost_one : (scanOneChunkBranchCost bv.length : ℤ) = 60 * (bv.length : ℤ) + 70 := by
      unfold scanOneChunkBranchCost; push_cast; ring
    have henc_bv_len : (encList bv).length = bv.length + 1 := by simp [encList]
    clear_value lPrefNext
    sep_step -- u := u + 1
  · have hueq : u = brVerts.length := by wr_omega
    subst u
    have hfull_lbl : lPref = encLists lbls := by
      rw [hinv_1]
      have : lbls.length = brVerts.length := by simp [lbls]
      rw [← this, List.take_length]; rfl
    have hfull_br : brCur = setAllBranchOwners brVerts brVerts.length brOf0 := hinv_2
    subst hfull_lbl hfull_br
    refine se_unpack_block
      (pre := [Assn.list xIdxPtr xIdx, Assn.list brOfPtr (setAllBranchOwners brVerts brVerts.length brOf0),
        Assn.list bPtr (encLists brVerts), Assn.list lblOut (encLists lbls),
        Assn.block (lblOut + (encLists lbls).length) (cap - (encLists lbls).length)])
      (post := []) fun ec0 hec0 => ?_
    simp only [List.cons_append, List.nil_append]
    sep_step -- mem[endLblCell] := out
    have hset_ec : ec0.set 0 (lblOut + (encLists lbls).length) = [lblOut + (encLists lbls).length] := by
      cases ec0 with | nil => simp at hec0 | cons _ t => cases t with
        | nil => simp | cons _ _ => simp at hec0
    sep_apply (show Assn.list endLblCell (ec0.set 0 (lblOut + (encLists lbls).length)) =
        (endLblCell ↦ lblOut + (encLists lbls).length) by rw [hset_ec]; simp)
    have hp_full := encListsPrefixLen_full brVerts
    sep_step -- return p
  · have : 1 ≤ (encLists brVerts).length := by simp [encLists]
    unfold scanChunkBranchesCost
    simp only [encListsPrefixLen_zero, List.length_singleton]
    push_cast
    sep_entail
  · simp [lbls]

end MinorDecomp
