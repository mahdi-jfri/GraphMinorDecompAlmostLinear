module

public import MinorDecomp.Society.DiskAlgoParts5
import MinorDecomp.Society.CompactAlgoLoop
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (A vortex-free disk test) — Record-sorting, expansion, and rendition emission

This file assembles the post-planarity pipeline of Lemma 8.3 (`lem:r5s-rural`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*, from the verified subroutines
in `DiskAlgoParts2`– `DiskAlgoParts5`:

1. `diskBuildRecs3`: runs `collectTriFaces`, `emitComp3Recs`, and `sortRecs3` to build
   `recs3Sorted`.
2. `diskBuildRecs2`: runs `emitDart2Recs`, `emitComp2Recs`, `emitEdge2Recs`, and `sortRecs2` to
   build `recs2Sorted`.
3. `diskBuildRecs10`: runs `emitComp0Recs`, `emitComp1Recs`, `emitLoop1Recs`, and `countSortRec`
   to build `recs10Sorted`.
4. `diskExpandAndMap`: runs `emitExpansionPairs`, three `adjBuild` passes, `buildExpandedRot`,
   `buildNextPrevOrig`, and `emitPosRotNodeMap`, and writes `diskOuterFlag`, returning the cursor
   right after `R.map.encode ++ [R.outer]` and collapsing all expansion scratch into `Assn.block`.
5. `diskEmitAllCells`: writes `R.cells.length`, runs `emitCells3`, `emitCells2`, `emitCells10`,
   and writes `R.center = 0`, completing `R.encode`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

/-! ## Pure helper lemmas -/

private lemma free_split_p (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  unfold Assn.free
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_split_1p (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  change Assn.list a [0] = _; simp [Assn.list_cons, Assn.list_nil]

private lemma block_merge_eq_p {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

/-- Exact equality between `scanC2Darts` and `(scanCells2 …).map Prod.snd`. -/
theorem scanC2Darts_eq_map_snd (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i curD : ℕ) :
    scanC2Darts recs i curD = (scanCells2 origV origE V E recs i curD).map Prod.snd := by
  unfold scanC2Darts scanCells2
  by_cases hi : i < recs.length
  · simp only [hi, ↓reduceDIte]
    split_ifs with h0
    · exact scanC2Darts_eq_map_snd origV origE V E recs (i + 1) ((recs.getD i []).getD 2 0 / 3)
    · have hgt := runEnd2_gt hi
      have _ : recs.length - runEnd2 recs i < recs.length - i := by wr_omega
      simp only [List.map_cons]
      exact congrArg (curD :: ·) (scanC2Darts_eq_map_snd origV origE V E recs (runEnd2 recs i) curD)
  · simp only [hi, ↓reduceDIte, List.map_nil]
termination_by recs.length - i

/-- Exact equality between `scanC10Anch` and `(scanCells10 …).map Prod.snd`. -/
theorem scanC10Anch_eq_map_snd (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i : ℕ) :
    scanC10Anch recs i = (scanCells10 origV origE V E recs i).map Prod.snd := by
  unfold scanC10Anch scanCells10
  by_cases hi : i < recs.length
  · simp only [hi, ↓reduceDIte, List.map_cons]
    have hgt := runEnd10_gt hi
    have _ : recs.length - runEnd10 recs i < recs.length - i := by wr_omega
    exact congrArg ((recs.getD i []).getD 0 0 :: ·) (scanC10Anch_eq_map_snd origV origE V E recs (runEnd10 recs i))
  · simp only [hi, ↓reduceDIte, List.map_nil]
termination_by recs.length - i

/-! ## Section 1: `diskBuildRecs3`, `diskBuildRecs2`, `diskBuildRecs10` -/

/-- Build `recs3Sorted` at `dst` (`8 * m0 + 4 * numC` words) using `scr` (`10 * m0 + 4 * numC + nB`
words), returning `n3 = recs3Sorted.length ≤ 2 * m0 + numC`. -/
wram_def diskBuildRecs3 (triP comp3P sort3P : ℕ)
    (p0Next, p0Orig, m0, d0, isEven, omLen, no, nl, numC, embR, nB, scr, dst) {
  isOut := scr
  buf3A := isOut + m0 + m0
  cnt := buf3A + 8 * m0 + 4 * numC
  nTri := triP(p0Next, p0Orig, m0, d0, isEven, omLen, isOut, buf3A)
  nC3 := comp3P(no, nl, numC, embR, buf3A + 4 * nTri)
  n3 := nTri + nC3
  x := sort3P(buf3A, dst, cnt, n3, nB)
  return n3
}

def diskRecs3ScrSpace (m0 numC nB : ℕ) : ℕ :=
  10 * m0 + 4 * numC + nB

def diskBuildRecs3Spec (w : ℕ) :
    Spec (PosRot × ℕ × Bool × ℕ × ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (P_0, d_0, isEven, omLen, numC, N, embR) args =>
    ⨆ (p0Next : ℕ) (p0Orig : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (scr : ℕ) (dst : ℕ),
    ⌜args = [p0Next, p0Orig, P_0.m, d_0, isEven.toNat, omLen, no, nl, numC, er, P_0.n, scr, dst] ∧
      P_0.IsValid ∧ d_0 < 2 * P_0.m ∧
      (∀ c < numC, ∀ x ∈ N c, x < embR.length ∧ embR.getD x 0 < P_0.n) ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      omLen < 2 ^ w ∧
      scr + diskRecs3ScrSpace P_0.m numC P_0.n + 4 < 2 ^ w ∧
      dst + (8 * P_0.m + 4 * numC) + 4 < 2 ^ w ∧
      8 * P_0.m + 4 * numC + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.free scr (diskRecs3ScrSpace P_0.m numC P_0.n) *
    Assn.free dst (8 * P_0.m + 4 * numC)
  post := fun (P_0, d_0, isEven, omLen, numC, N, embR) args v =>
    ⨆ (p0Next : ℕ) (p0Orig : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (scr : ℕ) (dst : ℕ),
    let isOutArr := outerMarkPrefix P_0 d_0 isEven omLen
    let triRecs := triFaceRecsPrefix P_0 isOutArr (2 * P_0.m)
    let recs3S := recs3Sorted P_0.n triRecs numC N embR
    ⌜args = [p0Next, p0Orig, P_0.m, d_0, isEven.toNat, omLen, no, nl, numC, er, P_0.n, scr, dst] ∧
      v = recs3S.length ∧ recs3S.length ≤ 2 * P_0.m + numC⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.block scr (diskRecs3ScrSpace P_0.m numC P_0.n) *
    Assn.list dst recs3S.flatten *
    Assn.block (dst + 4 * recs3S.length) (8 * P_0.m + 4 * numC - 4 * recs3S.length)

theorem diskBuildRecs3_meets {w : ℕ} {p : Program} {f triP comp3P sort3P : ℕ}
    (hproc : p.procs[f]? = some (diskBuildRecs3 triP comp3P sort3P))
    (htri : Meets w p triP ((collectTriFacesSpec w).withCost fun x _ => 620 * x.1.m + 60 * x.2.2.2 + 120))
    (hcomp3 : Meets w p comp3P ((emitComp3RecsSpec w).withCost fun x _ => 210 * x.1 + 40))
    (hsort3 : Meets w p sort3P ((sortRecs3Spec w).withCost fun x _ => 3 * countSortRecCost x.1 4 x.2.length + 50)) :
    Meets w p f ((diskBuildRecs3Spec w).withCost fun x _ =>
      1950 * x.1.m + 60 * x.2.2.2.1 + 900 * x.2.2.2.2.1 + 120 * x.1.n + 700) := by
  sep_enter ⟨P_0, d_0, isEven, omLen, numC, N, embR⟩ with
    hP0 hd0 hN hpN hpO homL hscr hdst hcap hw4
  have hscr' : scr + (10 * P_0.m + 4 * numC + P_0.n) + 4 < 2 ^ w := hscr
  have hscr_split : Assn.free scr (diskRecs3ScrSpace P_0.m numC P_0.n) =
      Assn.free scr (2 * P_0.m) *
      Assn.free (scr + 2 * P_0.m) (8 * P_0.m) *
      Assn.free (scr + 10 * P_0.m) (4 * numC) *
      Assn.free (scr + 10 * P_0.m + 4 * numC) P_0.n := by
    have h1 := free_split_p scr (2 * P_0.m) (8 * P_0.m + 4 * numC + P_0.n)
    have h2 := free_split_p (scr + 2 * P_0.m) (8 * P_0.m) (4 * numC + P_0.n)
    have h3 := free_split_p (scr + 10 * P_0.m) (4 * numC) P_0.n
    rw [show diskRecs3ScrSpace P_0.m numC P_0.n = 2 * P_0.m + (8 * P_0.m + 4 * numC + P_0.n) by
        unfold diskRecs3ScrSpace; wr_omega, h1,
      show 8 * P_0.m + 4 * numC + P_0.n = 8 * P_0.m + (4 * numC + P_0.n) by wr_omega, h2,
      show scr + 2 * P_0.m + 8 * P_0.m = scr + 10 * P_0.m by wr_omega, h3]
    ac_rfl
  sep_apply hscr_split
  sep_step -- isOut
  sep_step -- buf3A
  sep_step -- cnt
  subst hbuf3A; subst hcnt
  sep_step from (P_0, d_0, isEven, omLen) -- nTri := triP
  wr_set isOutArr := outerMarkPrefix P_0 d_0 isEven omLen
  wr_set triRecs := triFaceRecsPrefix P_0 isOutArr (2 * P_0.m)
  have htri_le : triRecs.length ≤ 2 * P_0.m := triFaceRecsPrefix_length_le P_0 isOutArr (2 * P_0.m)
  have htri_U : Uniform 4 triRecs := triFaceRecsPrefix_uniform P_0 isOutArr (2 * P_0.m)
  have htri_fl : triRecs.flatten.length = 4 * triRecs.length := by have := htri_U.length_flatten; wr_omega
  have hbuf_re :
      Assn.list (scr + P_0.m + P_0.m) (Wram.padList (8 * P_0.m) triRecs.flatten) *
      Assn.free (scr + 10 * P_0.m) (4 * numC) =
      Assn.list (scr + 2 * P_0.m) triRecs.flatten *
      Assn.free (scr + 2 * P_0.m + 4 * triRecs.length) (4 * numC) *
      Assn.free (scr + 2 * P_0.m + 4 * triRecs.length + 4 * numC) (8 * P_0.m - 4 * triRecs.length) := by
    rw [show scr + P_0.m + P_0.m = scr + 2 * P_0.m by wr_omega, Wram.padList, Assn.list_append, htri_fl]
    change Assn.list _ triRecs.flatten *
      Assn.free (scr + 2 * P_0.m + 4 * triRecs.length) (8 * P_0.m - 4 * triRecs.length) *
      Assn.free (scr + 10 * P_0.m) (4 * numC) = _
    have ha : scr + 2 * P_0.m + 4 * triRecs.length + (8 * P_0.m - 4 * triRecs.length) = scr + 10 * P_0.m := by wr_omega
    rw [mul_assoc, ← ha, ← free_split_p, Nat.add_comm _ (4 * numC), free_split_p, mul_assoc]
  sep_apply hbuf_re
  have hN_er : ∀ c < numC, ∀ x ∈ N c, x < embR.length := fun c hc x hx => (hN c hc x hx).1
  sep_step from (numC, N, embR) -- nC3 := comp3P
  wr_set c3Recs := comp3RecsPrefix N embR numC
  have hc3_le : c3Recs.length ≤ numC := length_comp3RecsPrefix_le N embR numC
  have hc3_U : Uniform 4 c3Recs := uniform_comp3RecsPrefix N embR numC
  have hc3_fl : c3Recs.flatten.length = 4 * c3Recs.length := by have := hc3_U.length_flatten; wr_omega
  wr_set raw3 := recs3Raw triRecs numC N embR
  have hraw3_len : raw3.length = triRecs.length + c3Recs.length := by simp [raw3, recs3Raw, c3Recs]
  have hraw3_U : Uniform 4 raw3 := fun r hr => by
    rcases List.mem_append.mp hr with h1 | h2
    · exact htri_U r h1
    · exact hc3_U r h2
  have hraw3_keys : ∀ r ∈ raw3, r.getD 0 0 < P_0.n ∧ r.getD 1 0 < P_0.n ∧ r.getD 2 0 < P_0.n := by
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · simp only [triRecs, triFaceRecsPrefix, List.mem_filterMap, List.mem_range] at h1
      obtain ⟨z, hz, hsome⟩ := h1; split_ifs at hsome; injection hsome with hr_eq
      obtain ⟨s0, s1, s2, hs, _, _, hset⟩ := sort3_spec (P_0.origin z)
        (P_0.origin (evenFaceNext P_0 z)) (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 z)))
      have ho0 : P_0.origin z < P_0.n := P_0.origin_lt hP0 hz
      have ho1 : P_0.origin (evenFaceNext P_0 z) < P_0.n := P_0.origin_lt hP0 (evenFaceNext_lt hP0 hz)
      have ho2 : P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 z)) < P_0.n :=
        P_0.origin_lt hP0 (evenFaceNext_lt hP0 (evenFaceNext_lt hP0 hz))
      have hlt : ∀ x ∈ ({s0, s1, s2} : Finset ℕ), x < P_0.n := fun x hx => by
        rw [hset] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      rw [← hr_eq, hs]; simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨hlt s0 (by simp), hlt s1 (by simp), hlt s2 (by simp)⟩
    · simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨c, hc, hce⟩ := h2; split_ifs at hce with h3
      · simp only [List.mem_singleton] at hce; subst hce
        obtain ⟨s0, s1, s2, hs, _, _, hset⟩ := sort3_spec
          (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0) (embR.getD ((N c).getD 2 0) 0)
        have hm : ∀ k < 3, embR.getD ((N c).getD k 0) 0 < P_0.n := fun k hk => by
          have hk' : k < (N c).length := by wr_omega
          have hmem : (N c).getD k 0 ∈ N c := by rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
          exact (hN c hc _ hmem).2
        have hlt : ∀ x ∈ ({s0, s1, s2} : Finset ℕ), x < P_0.n := fun x hx => by
          rw [hset] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hm 0 (by wr_omega)
          · exact hm 1 (by wr_omega)
          · exact hm 2 (by wr_omega)
        rw [hs]; simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨hlt s0 (by simp), hlt s1 (by simp), hlt s2 (by simp)⟩
      · simp at hce
  sep_step -- n3 := nTri + nC3
  have hcat_raw :
      Assn.list (scr + 2 * P_0.m) triRecs.flatten *
      Assn.list (scr + 2 * P_0.m + 4 * triRecs.length) c3Recs.flatten =
      Assn.list (scr + 2 * P_0.m) raw3.flatten := by
    rw [← htri_fl, ← Assn.list_append]; congr 1; simp [raw3, recs3Raw, c3Recs]
  have hfree_tailA :
      Assn.free (scr + 2 * P_0.m + 4 * triRecs.length + 4 * c3Recs.length) (4 * numC - 4 * c3Recs.length) *
      Assn.free (scr + 2 * P_0.m + 4 * triRecs.length + 4 * numC) (8 * P_0.m - 4 * triRecs.length) =
      Assn.free (scr + 2 * P_0.m + 4 * raw3.length) (8 * P_0.m + 4 * numC - 4 * raw3.length) := by
    have ha : scr + 2 * P_0.m + 4 * triRecs.length + 4 * c3Recs.length + (4 * numC - 4 * c3Recs.length) =
        scr + 2 * P_0.m + 4 * triRecs.length + 4 * numC := by wr_omega
    rw [← ha, ← free_split_p]
    rw [show scr + 2 * P_0.m + 4 * triRecs.length + 4 * c3Recs.length = scr + 2 * P_0.m + 4 * raw3.length by wr_omega,
      show 4 * numC - 4 * c3Recs.length + (8 * P_0.m - 4 * triRecs.length) =
        8 * P_0.m + 4 * numC - 4 * raw3.length by wr_omega]
  have hdst_split :
      Assn.free dst (8 * P_0.m + 4 * numC) =
      Assn.free dst (4 * raw3.length) *
      Assn.free (dst + 4 * raw3.length) (8 * P_0.m + 4 * numC - 4 * raw3.length) := by
    conv_lhs => rw [show 8 * P_0.m + 4 * numC = 4 * raw3.length + (8 * P_0.m + 4 * numC - 4 * raw3.length) by wr_omega]
    exact free_split_p ..
  sep_apply hcat_raw
  sep_apply hfree_tailA
  sep_apply hdst_split
  sep_step from (P_0.n, raw3) -- sort3P
  wr_set recs3S := recs3Sorted P_0.n triRecs numC N embR
  have hperm2 := countSortList_perm (B := P_0.n) (kf := 2) (fun r hr => (hraw3_keys r hr).2.2)
  have hperm1 := countSortList_perm (B := P_0.n) (kf := 1) (fun r hr => (hraw3_keys r (hperm2.mem_iff.mp hr)).2.1)
  have hperm0 := countSortList_perm (B := P_0.n) (kf := 0) (fun r hr => (hraw3_keys r (hperm2.mem_iff.mp (hperm1.mem_iff.mp hr))).1)
  have hlen3S : recs3S.length = raw3.length := (hperm0.trans (hperm1.trans hperm2)).length_eq
  have hscr_blk :
      Assn.list scr isOutArr *
      Assn.block (scr + 2 * P_0.m) (4 * raw3.length) *
      Assn.free (scr + 2 * P_0.m + 4 * raw3.length) (8 * P_0.m + 4 * numC - 4 * raw3.length) *
      Assn.block (scr + 10 * P_0.m + 4 * numC) P_0.n ≤
      Assn.block scr (diskRecs3ScrSpace P_0.m numC P_0.n) := by
    calc _ ≤ Assn.block scr (2 * P_0.m) *
             Assn.block (scr + 2 * P_0.m) (4 * raw3.length) *
             Assn.block (scr + 2 * P_0.m + 4 * raw3.length) (8 * P_0.m + 4 * numC - 4 * raw3.length) *
             Assn.block (scr + 10 * P_0.m + 4 * numC) P_0.n := by
          gcongr
          · exact Assn.list_le_block (length_outerMarkPrefix ..)
          · exact Assn.free_le_block _ _
      _ = Assn.block scr (diskRecs3ScrSpace P_0.m numC P_0.n) := by
          rw [block_merge_eq_p (by wr_omega), block_merge_eq_p (by wr_omega), block_merge_eq_p (by wr_omega)]
          exact congrArg (Assn.block scr) (by unfold diskRecs3ScrSpace; wr_omega)
  have hraw3_le : raw3.length ≤ 2 * P_0.m + numC := by wr_omega
  sep_apply hscr_blk
  sep_apply (Assn.free_le_block (dst + 4 * raw3.length) (8 * P_0.m + 4 * numC - 4 * raw3.length))
  sep_apply (show Assn.block (dst + 4 * raw3.length) (8 * P_0.m + 4 * numC - 4 * raw3.length) =
      Assn.block (dst + 4 * recs3S.length) (8 * P_0.m + 4 * numC - 4 * recs3S.length) by rw [hlen3S])
  sep_step -- return n3
  · rw [countSortRecCost]; wr_omega
  · rw [hlen3S]; wr_omega
  · rw [hlen3S]; exact hraw3_le

/-- Build `recs2Sorted` at `dst` (`6 * m0 + 3 * numC + 3 * mB` words) using `scr`
(`6 * m0 + 3 * numC + 3 * mB + nB` words), returning `n2 = recs2Sorted.length ≤ 2 * m0 + numC + mB`. -/
wram_def diskBuildRecs2 (dart2P comp2P edge2P sort2P : ℕ)
    (p0Orig, m0, cPtr, mB, no, nl, numC, embR, nB, scr, dst) {
  cnt := scr + 6 * m0 + 3 * numC + 3 * mB
  nD := dart2P(p0Orig, m0, dst)
  nC := comp2P(no, nl, numC, embR, dst + 3 * nD)
  nE := edge2P(cPtr, mB, dst + 3 * (nD + nC))
  n2 := nD + nC + nE
  x := sort2P(dst, scr, cnt, n2, nB)
  return n2
}

def diskRecs2Cap (m0 numC mB : ℕ) : ℕ :=
  6 * m0 + 3 * numC + 3 * mB

def diskBuildRecs2Spec (w : ℕ) :
    Spec (PosRot × Graph × ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (P_0, C_B, numC, N, embR) args =>
    ⨆ (p0Orig : ℕ) (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (scr : ℕ) (dst : ℕ),
    ⌜args = [p0Orig, P_0.m, cPtr, C_B.m, no, nl, numC, er, P_0.n, scr, dst] ∧
      P_0.IsValid ∧ C_B.IsValid ∧ C_B.n = P_0.n ∧
      (∀ c < numC, ∀ x ∈ N c, x < embR.length ∧ embR.getD x 0 < P_0.n) ∧
      p0Orig + 2 * P_0.m < 2 ^ w ∧ cPtr + 2 + 2 * C_B.m < 2 ^ w ∧
      scr + diskRecs2Cap P_0.m numC C_B.m + P_0.n + 3 < 2 ^ w ∧
      dst + diskRecs2Cap P_0.m numC C_B.m + 3 < 2 ^ w ∧
      diskRecs2Cap P_0.m numC C_B.m + 3 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    Assn.list p0Orig (posRotOrigList P_0) * Assn.list cPtr C_B.encode *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.free scr (diskRecs2Cap P_0.m numC C_B.m + P_0.n) *
    Assn.free dst (diskRecs2Cap P_0.m numC C_B.m)
  post := fun (P_0, C_B, numC, N, embR) args v =>
    ⨆ (p0Orig : ℕ) (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (scr : ℕ) (dst : ℕ),
    let recs2S := recs2Sorted P_0.n P_0 numC N embR C_B
    ⌜args = [p0Orig, P_0.m, cPtr, C_B.m, no, nl, numC, er, P_0.n, scr, dst] ∧
      v = recs2S.length ∧ recs2S.length ≤ 2 * P_0.m + numC + C_B.m⌝ *
    Assn.list p0Orig (posRotOrigList P_0) * Assn.list cPtr C_B.encode *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.block scr (diskRecs2Cap P_0.m numC C_B.m + P_0.n) *
    Assn.list dst recs2S.flatten *
    Assn.block (dst + 3 * recs2S.length) (diskRecs2Cap P_0.m numC C_B.m - 3 * recs2S.length)

set_option maxHeartbeats 400000 in
theorem diskBuildRecs2_meets {w : ℕ} {p : Program} {f dart2P comp2P edge2P sort2P : ℕ}
    (hproc : p.procs[f]? = some (diskBuildRecs2 dart2P comp2P edge2P sort2P))
    (hdart2 : Meets w p dart2P ((emitDart2RecsSpec w).withCost fun P_0 _ => 240 * P_0.m + 40))
    (hcomp2 : Meets w p comp2P ((emitComp2RecsSpec w).withCost fun x _ => 170 * x.1 + 40))
    (hedge2 : Meets w p edge2P ((emitEdge2RecsSpec w).withCost fun C_B _ => 140 * C_B.m + 40))
    (hsort2 : Meets w p sort2P ((sortRecs2Spec w).withCost fun x _ => 2 * countSortRecCost x.1 3 x.2.length + 40)) :
    Meets w p f ((diskBuildRecs2Spec w).withCost fun x _ =>
      1050 * x.1.m + 600 * x.2.2.1 + 550 * x.2.1.m + 80 * x.1.n + 500) := by
  sep_enter ⟨P_0, C_B, numC, N, embR⟩ with
    hP0 hCB hCBn hN hpO hcPtr hscr hdst hcap hw6
  have hscr' : scr + (6 * P_0.m + 3 * numC + 3 * C_B.m) + P_0.n + 3 < 2 ^ w := hscr
  have hdst' : dst + (6 * P_0.m + 3 * numC + 3 * C_B.m) + 3 < 2 ^ w := hdst
  have hcap' : 6 * P_0.m + 3 * numC + 3 * C_B.m + 3 < 2 ^ w := hcap
  have hdst_sp1 : Assn.free dst (diskRecs2Cap P_0.m numC C_B.m) =
      Assn.free dst (6 * P_0.m) * Assn.free (dst + 6 * P_0.m) (3 * numC + 3 * C_B.m) := by
    rw [show diskRecs2Cap P_0.m numC C_B.m = 6 * P_0.m + (3 * numC + 3 * C_B.m) by unfold diskRecs2Cap; wr_omega]
    exact free_split_p ..
  have hscr_sp : Assn.free scr (diskRecs2Cap P_0.m numC C_B.m + P_0.n) =
      Assn.free scr (diskRecs2Cap P_0.m numC C_B.m) *
      Assn.free (scr + diskRecs2Cap P_0.m numC C_B.m) P_0.n := free_split_p ..
  sep_apply hdst_sp1
  sep_apply hscr_sp
  sep_step; subst hcnt -- cnt
  sep_step from P_0 -- nD := dart2P
  wr_set dRecs := dart2RecsPrefix P_0 (2 * P_0.m)
  have hd_le : dRecs.length ≤ 2 * P_0.m := length_dart2RecsPrefix_le P_0 (2 * P_0.m)
  have hd_U : Uniform 3 dRecs := uniform_dart2RecsPrefix P_0 (2 * P_0.m)
  have hd_fl : dRecs.flatten.length = 3 * dRecs.length := by have := hd_U.length_flatten; wr_omega
  have hre1 :
      Assn.free (dst + 3 * dRecs.length) (6 * P_0.m - 3 * dRecs.length) *
      Assn.free (dst + 6 * P_0.m) (3 * numC + 3 * C_B.m) =
      Assn.free (dst + 3 * dRecs.length) (3 * numC) *
      Assn.free (dst + 3 * dRecs.length + 3 * numC) (6 * P_0.m - 3 * dRecs.length + 3 * C_B.m) := by
    have ha : dst + 3 * dRecs.length + (6 * P_0.m - 3 * dRecs.length) = dst + 6 * P_0.m := by wr_omega
    rw [← ha, ← free_split_p,
      show 6 * P_0.m - 3 * dRecs.length + (3 * numC + 3 * C_B.m) =
        3 * numC + (6 * P_0.m - 3 * dRecs.length + 3 * C_B.m) by wr_omega, free_split_p]
  sep_apply hre1
  have hN_er : ∀ c < numC, ∀ x ∈ N c, x < embR.length := fun c hc x hx => (hN c hc x hx).1
  sep_step from (numC, N, embR) -- nC := comp2P
  wr_set c2Recs := comp2RecsPrefix N embR numC
  have hc2_le : c2Recs.length ≤ numC := length_comp2RecsPrefix_le N embR numC
  have hc2_U : Uniform 3 c2Recs := uniform_comp2RecsPrefix N embR numC
  have hc2_fl : c2Recs.flatten.length = 3 * c2Recs.length := by have := hc2_U.length_flatten; wr_omega
  have hre2 :
      Assn.free (dst + 3 * dRecs.length + 3 * c2Recs.length) (3 * numC - 3 * c2Recs.length) *
      Assn.free (dst + 3 * dRecs.length + 3 * numC) (6 * P_0.m - 3 * dRecs.length + 3 * C_B.m) =
      Assn.free (dst + 3 * (dRecs.length + c2Recs.length)) (3 * C_B.m) *
      Assn.free (dst + 3 * (dRecs.length + c2Recs.length) + 3 * C_B.m)
        (6 * P_0.m + 3 * numC - 3 * (dRecs.length + c2Recs.length)) := by
    have ha : dst + 3 * dRecs.length + 3 * c2Recs.length + (3 * numC - 3 * c2Recs.length) =
        dst + 3 * dRecs.length + 3 * numC := by wr_omega
    rw [← ha, ← free_split_p,
      show dst + 3 * dRecs.length + 3 * c2Recs.length = dst + 3 * (dRecs.length + c2Recs.length) by wr_omega,
      show 3 * numC - 3 * c2Recs.length + (6 * P_0.m - 3 * dRecs.length + 3 * C_B.m) =
        3 * C_B.m + (6 * P_0.m + 3 * numC - 3 * (dRecs.length + c2Recs.length)) by wr_omega, free_split_p]
  sep_apply hre2
  sep_step from C_B -- nE := edge2P
  wr_set e2Recs := edge2RecsPrefix C_B C_B.m
  have he2_le : e2Recs.length ≤ C_B.m := length_edge2RecsPrefix_le C_B C_B.m
  have he2_U : Uniform 3 e2Recs := uniform_edge2RecsPrefix C_B C_B.m
  have he2_fl : e2Recs.flatten.length = 3 * e2Recs.length := by have := he2_U.length_flatten; wr_omega
  wr_set raw2 := recs2Raw P_0 numC N embR C_B
  have hraw2_len : raw2.length = dRecs.length + c2Recs.length + e2Recs.length := by
    simp [raw2, recs2Raw, dRecs, c2Recs, e2Recs]; wr_omega
  have hraw2_U : Uniform 3 raw2 := fun r hr => by
    rcases List.mem_append.mp hr with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hd_U r h1
      · exact hc2_U r h2
    · exact he2_U r h3
  have hraw2_keys : ∀ r ∈ raw2, r.getD 0 0 < P_0.n ∧ r.getD 1 0 < P_0.n := by
    intro r hr
    rcases List.mem_append.mp hr with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨d, hd, hde⟩ := h1; split_ifs at hde
        · simp only [List.mem_singleton] at hde; subst hde
          exact ⟨P_0.origin_lt hP0 hd, P_0.origin_lt hP0 (twin_lt hd)⟩
        · simp at hde
      · simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
        obtain ⟨c, hc, hce⟩ := h2; split_ifs at hce with h2l
        · have hm0 := (hN c hc ((N c).getD 0 0) (by rw [List.getD_eq_getElem _ _ (by wr_omega : 0 < (N c).length)]; exact List.getElem_mem _)).2
          have hm1 := (hN c hc ((N c).getD 1 0) (by rw [List.getD_eq_getElem _ _ (by wr_omega : 1 < (N c).length)]; exact List.getElem_mem _)).2
          simp only [List.mem_singleton] at hce; subst hce; exact ⟨hm1, hm0⟩
        · have hm0 := (hN c hc ((N c).getD 0 0) (by rw [List.getD_eq_getElem _ _ (by wr_omega : 0 < (N c).length)]; exact List.getElem_mem _)).2
          have hm1 := (hN c hc ((N c).getD 1 0) (by rw [List.getD_eq_getElem _ _ (by wr_omega : 1 < (N c).length)]; exact List.getElem_mem _)).2
          simp only [List.mem_singleton] at hce; subst hce; exact ⟨hm0, hm1⟩
        · simp at hce
    · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, hj, hje⟩ := h3
      have hmem : C_B.edges.getD j (0, 0) ∈ C_B.edges := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hev := hCB _ hmem
      split_ifs at hje
      · simp at hje
      · simp only [List.mem_singleton] at hje; subst hje; exact ⟨hCBn ▸ hev.2, hCBn ▸ hev.1⟩
      · simp only [List.mem_singleton] at hje; subst hje; exact ⟨hCBn ▸ hev.1, hCBn ▸ hev.2⟩
  sep_step; subst hn2 -- n2 := nD + nC + nE
  have hcat_raw :
      Assn.list dst dRecs.flatten *
      Assn.list (dst + 3 * dRecs.length) c2Recs.flatten *
      Assn.list (dst + 3 * (dRecs.length + c2Recs.length)) e2Recs.flatten =
      Assn.list dst raw2.flatten := by
    have h1 : Assn.list dst dRecs.flatten * Assn.list (dst + 3 * dRecs.length) c2Recs.flatten =
        Assn.list dst (dRecs.flatten ++ c2Recs.flatten) := by
      rw [← hd_fl, ← Assn.list_append]
    rw [h1, show 3 * (dRecs.length + c2Recs.length) = (dRecs.flatten ++ c2Recs.flatten).length by
      rw [List.length_append, hd_fl, hc2_fl]; wr_omega, ← Assn.list_append]
    congr 1; simp [raw2, recs2Raw, dRecs, c2Recs, e2Recs, List.append_assoc]
  have hdst_tail :
      Assn.free (dst + 3 * (dRecs.length + c2Recs.length) + 3 * e2Recs.length) (3 * C_B.m - 3 * e2Recs.length) *
      Assn.free (dst + 3 * (dRecs.length + c2Recs.length) + 3 * C_B.m)
        (6 * P_0.m + 3 * numC - 3 * (dRecs.length + c2Recs.length)) =
      Assn.free (dst + 3 * raw2.length) (diskRecs2Cap P_0.m numC C_B.m - 3 * raw2.length) := by
    have ha : dst + 3 * (dRecs.length + c2Recs.length) + 3 * e2Recs.length + (3 * C_B.m - 3 * e2Recs.length) =
        dst + 3 * (dRecs.length + c2Recs.length) + 3 * C_B.m := by wr_omega
    rw [← ha, ← free_split_p,
      show dst + 3 * (dRecs.length + c2Recs.length) + 3 * e2Recs.length = dst + 3 * raw2.length by wr_omega,
      show 3 * C_B.m - 3 * e2Recs.length + (6 * P_0.m + 3 * numC - 3 * (dRecs.length + c2Recs.length)) =
        diskRecs2Cap P_0.m numC C_B.m - 3 * raw2.length by unfold diskRecs2Cap; wr_omega]
  have hscr_split2 :
      Assn.free scr (diskRecs2Cap P_0.m numC C_B.m) =
      Assn.free scr (3 * raw2.length) *
      Assn.free (scr + 3 * raw2.length) (diskRecs2Cap P_0.m numC C_B.m - 3 * raw2.length) := by
    conv_lhs => rw [show diskRecs2Cap P_0.m numC C_B.m =
      3 * raw2.length + (diskRecs2Cap P_0.m numC C_B.m - 3 * raw2.length) by unfold diskRecs2Cap; wr_omega]
    exact free_split_p ..
  sep_apply hcat_raw
  sep_apply hdst_tail
  sep_apply hscr_split2
  sep_apply (show Assn.free (scr + diskRecs2Cap P_0.m numC C_B.m) P_0.n =
      Assn.free (scr + 6 * P_0.m + 3 * numC + 3 * C_B.m) P_0.n by
    congr 1; unfold diskRecs2Cap; wr_omega)
  sep_step from (P_0.n, raw2) -- sort2P
  wr_set recs2S := recs2Sorted P_0.n P_0 numC N embR C_B
  have hperm1 := countSortList_perm (B := P_0.n) (kf := 1) (fun r hr => (hraw2_keys r hr).2)
  have hperm0 := countSortList_perm (B := P_0.n) (kf := 0) (fun r hr => (hraw2_keys r (hperm1.mem_iff.mp hr)).1)
  have hlen2S : recs2S.length = raw2.length := (hperm0.trans hperm1).length_eq
  have hscr_blk :
      Assn.block scr (3 * raw2.length) *
      Assn.free (scr + 3 * raw2.length) (diskRecs2Cap P_0.m numC C_B.m - 3 * raw2.length) *
      Assn.block (scr + 6 * P_0.m + 3 * numC + 3 * C_B.m) P_0.n ≤
      Assn.block scr (diskRecs2Cap P_0.m numC C_B.m + P_0.n) := by
    calc _ ≤ Assn.block scr (3 * raw2.length) *
             Assn.block (scr + 3 * raw2.length) (diskRecs2Cap P_0.m numC C_B.m - 3 * raw2.length) *
             Assn.block (scr + 6 * P_0.m + 3 * numC + 3 * C_B.m) P_0.n := by
          gcongr; exact Assn.free_le_block _ _
      _ = Assn.block scr (diskRecs2Cap P_0.m numC C_B.m + P_0.n) := by
          rw [block_merge_eq_p (by wr_omega), block_merge_eq_p (by unfold diskRecs2Cap; wr_omega)]
          exact congrArg (Assn.block scr) (by unfold diskRecs2Cap; wr_omega)
  have hraw2_le : raw2.length ≤ 2 * P_0.m + numC + C_B.m := by wr_omega
  sep_apply hscr_blk
  sep_apply (Assn.free_le_block (dst + 3 * raw2.length) (diskRecs2Cap P_0.m numC C_B.m - 3 * raw2.length))
  sep_apply (show Assn.block (dst + 3 * raw2.length) (diskRecs2Cap P_0.m numC C_B.m - 3 * raw2.length) =
      Assn.block (dst + 3 * recs2S.length) (diskRecs2Cap P_0.m numC C_B.m - 3 * recs2S.length) by rw [hlen2S])
  sep_step -- return n2
  · rw [countSortRecCost]; wr_omega
  · rw [hlen2S]; wr_omega
  · rw [hlen2S]; exact hraw2_le

/-- Build `recs10Sorted` at `dst` (`4 * numC + 2 * mB` words) using `scr`
(`4 * numC + 2 * mB + nB` words), returning `n10 = recs10Sorted.length ≤ 2 * numC + mB`. -/
wram_def diskBuildRecs10 (comp0P comp1P loop1P csP : ℕ)
    (cPtr, mB, no, nl, numC, embR, nB, scr, dst) {
  cnt := scr + 4 * numC + 2 * mB
  n0 := comp0P(no, numC, scr)
  n1 := comp1P(no, nl, numC, embR, scr + n0 + n0)
  nL := loop1P(cPtr, mB, scr + 2 * (n0 + n1))
  n10 := n0 + n1 + nL
  x := csP(scr, n10, 2, 0, nB, cnt, dst)
  return n10
}

def diskRecs10Cap (numC mB : ℕ) : ℕ :=
  4 * numC + 2 * mB

def diskBuildRecs10Spec (w : ℕ) :
    Spec (Graph × ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (C_B, numC, N, embR) args =>
    ⨆ (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (scr : ℕ) (dst : ℕ),
    ⌜args = [cPtr, C_B.m, no, nl, numC, er, C_B.n, scr, dst] ∧
      C_B.IsValid ∧ 0 < C_B.n ∧
      (∀ c < numC, ∀ x ∈ N c, x < embR.length ∧ embR.getD x 0 < C_B.n) ∧
      cPtr + 2 + 2 * C_B.m < 2 ^ w ∧
      scr + diskRecs10Cap numC C_B.m + C_B.n + 2 < 2 ^ w ∧
      dst + diskRecs10Cap numC C_B.m + 2 < 2 ^ w ∧
      3 * numC + 3 < 2 ^ w ∧ 3 * C_B.m + 3 < 2 ^ w ∧
      diskRecs10Cap numC C_B.m + 2 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list cPtr C_B.encode * Assn.adj no nl numC N * Assn.list er embR *
    Assn.free scr (diskRecs10Cap numC C_B.m + C_B.n) *
    Assn.free dst (diskRecs10Cap numC C_B.m)
  post := fun (C_B, numC, N, embR) args v =>
    ⨆ (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (scr : ℕ) (dst : ℕ),
    let recs10S := recs10Sorted C_B.n numC N embR C_B
    ⌜args = [cPtr, C_B.m, no, nl, numC, er, C_B.n, scr, dst] ∧
      v = recs10S.length ∧ recs10S.length ≤ 2 * numC + C_B.m⌝ *
    Assn.list cPtr C_B.encode * Assn.adj no nl numC N * Assn.list er embR *
    Assn.block scr (diskRecs10Cap numC C_B.m + C_B.n) *
    Assn.list dst recs10S.flatten *
    Assn.block (dst + 2 * recs10S.length) (diskRecs10Cap numC C_B.m - 2 * recs10S.length)

theorem diskBuildRecs10_meets {w : ℕ} {p : Program} {f comp0P comp1P loop1P csP : ℕ}
    (hproc : p.procs[f]? = some (diskBuildRecs10 comp0P comp1P loop1P csP))
    (hcomp0 : Meets w p comp0P ((emitComp0RecsSpec w).withCost fun x _ => 110 * x.1 + 35))
    (hcomp1 : Meets w p comp1P ((emitComp1RecsSpec w).withCost fun x _ => 140 * x.1 + 35))
    (hloop1 : Meets w p loop1P ((emitLoop1RecsSpec w).withCost fun C_B _ => 115 * C_B.m + 35))
    (hcs : Meets w p csP ((countSortRecSpec w).withCost fun x _ =>
      countSortRecCost x.1 x.2.1 x.2.2.2.1.length)) :
    Meets w p f ((diskBuildRecs10Spec w).withCost fun x _ =>
      620 * x.2.1 + 310 * x.1.m + 50 * x.1.n + 400) := by
  sep_enter ⟨C_B, numC, N, embR⟩ with
    hCB hCBn_pos hN hcPtr hscr hdst h3n h3m hcap hw4
  have hscr' : scr + (4 * numC + 2 * C_B.m) + C_B.n + 2 < 2 ^ w := hscr
  have hdst' : dst + (4 * numC + 2 * C_B.m) + 2 < 2 ^ w := hdst
  have hcap' : 4 * numC + 2 * C_B.m + 2 < 2 ^ w := hcap
  have hscr_sp : Assn.free scr (diskRecs10Cap numC C_B.m + C_B.n) =
      Assn.free scr (2 * numC) *
      Assn.free (scr + 2 * numC) (2 * numC + 2 * C_B.m) *
      Assn.free (scr + diskRecs10Cap numC C_B.m) C_B.n := by
    have h1 := free_split_p scr (diskRecs10Cap numC C_B.m) C_B.n
    have h2 := free_split_p scr (2 * numC) (2 * numC + 2 * C_B.m)
    rw [h1, show diskRecs10Cap numC C_B.m = 2 * numC + (2 * numC + 2 * C_B.m) by unfold diskRecs10Cap; wr_omega, h2]
  sep_apply hscr_sp
  sep_step; subst hcnt -- cnt
  sep_apply (adj_eq no nl numC N).symm
  sep_step from (numC, N) -- n0 := comp0P
  sep_apply (adj_eq no nl numC N)
  wr_set c0Recs := comp0RecsPrefix N numC
  have hc0_le : c0Recs.length ≤ numC := length_comp0RecsPrefix_le N numC
  have hc0_U : Uniform 2 c0Recs := uniform_comp0RecsPrefix N numC
  have hc0_fl : c0Recs.flatten.length = 2 * c0Recs.length := by have := hc0_U.length_flatten; wr_omega
  have hre1 :
      Assn.free (scr + 2 * c0Recs.length) (2 * numC - 2 * c0Recs.length) *
      Assn.free (scr + 2 * numC) (2 * numC + 2 * C_B.m) =
      Assn.free (scr + 2 * c0Recs.length) (2 * numC) *
      Assn.free (scr + 2 * c0Recs.length + 2 * numC) (2 * numC - 2 * c0Recs.length + 2 * C_B.m) := by
    have ha : scr + 2 * c0Recs.length + (2 * numC - 2 * c0Recs.length) = scr + 2 * numC := by wr_omega
    rw [← ha, ← free_split_p,
      show 2 * numC - 2 * c0Recs.length + (2 * numC + 2 * C_B.m) =
        2 * numC + (2 * numC - 2 * c0Recs.length + 2 * C_B.m) by wr_omega, free_split_p]
  sep_apply hre1
  have hN_er : ∀ c < numC, ∀ x ∈ N c, x < embR.length := fun c hc x hx => (hN c hc x hx).1
  sep_step from (numC, N, embR) -- n1 := comp1P
  wr_set c1Recs := comp1RecsPrefix N embR numC
  have hc1_le : c1Recs.length ≤ numC := length_comp1RecsPrefix_le N embR numC
  have hc1_U : Uniform 2 c1Recs := uniform_comp1RecsPrefix N embR numC
  have hc1_fl : c1Recs.flatten.length = 2 * c1Recs.length := by have := hc1_U.length_flatten; wr_omega
  have hre2 :
      Assn.free (scr + 2 * c0Recs.length + 2 * c1Recs.length) (2 * numC - 2 * c1Recs.length) *
      Assn.free (scr + 2 * c0Recs.length + 2 * numC) (2 * numC - 2 * c0Recs.length + 2 * C_B.m) =
      Assn.free (scr + 2 * (c0Recs.length + c1Recs.length)) (2 * C_B.m) *
      Assn.free (scr + 2 * (c0Recs.length + c1Recs.length) + 2 * C_B.m)
        (4 * numC - 2 * (c0Recs.length + c1Recs.length)) := by
    have ha : scr + 2 * c0Recs.length + 2 * c1Recs.length + (2 * numC - 2 * c1Recs.length) =
        scr + 2 * c0Recs.length + 2 * numC := by wr_omega
    rw [← ha, ← free_split_p,
      show scr + 2 * c0Recs.length + 2 * c1Recs.length = scr + 2 * (c0Recs.length + c1Recs.length) by wr_omega,
      show 2 * numC - 2 * c1Recs.length + (2 * numC - 2 * c0Recs.length + 2 * C_B.m) =
        2 * C_B.m + (4 * numC - 2 * (c0Recs.length + c1Recs.length)) by wr_omega, free_split_p]
  sep_apply hre2
  sep_step from C_B -- nL := loop1P
  wr_set l1Recs := loop1RecsPrefix C_B C_B.m
  have hl1_le : l1Recs.length ≤ C_B.m := length_loop1RecsPrefix_le C_B C_B.m
  have hl1_U : Uniform 2 l1Recs := uniform_loop1RecsPrefix C_B C_B.m
  have hl1_fl : l1Recs.flatten.length = 2 * l1Recs.length := by have := hl1_U.length_flatten; wr_omega
  wr_set raw10 := recs10Raw numC N embR C_B
  have hraw10_len : raw10.length = c0Recs.length + c1Recs.length + l1Recs.length := by
    simp [raw10, recs10Raw, c0Recs, c1Recs, l1Recs, Nat.add_assoc]
  have hraw10_U : Uniform 2 raw10 := fun r hr => by
    rcases List.mem_append.mp hr with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · exact hc0_U r h0
      · exact hc1_U r h1
    · exact hl1_U r h2
  have hraw10_keys : ∀ r ∈ raw10, r.getD 0 0 < C_B.n := by
    intro r hr
    rcases List.mem_append.mp hr with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at h0
        obtain ⟨c, _, hce⟩ := h0; split_ifs at hce
        · simp only [List.mem_singleton] at hce; subst hce; exact hCBn_pos
        · simp at hce
      · simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨c, hc, hce⟩ := h1; split_ifs at hce with h1l
        · simp only [List.mem_singleton] at hce; subst hce
          exact (hN c hc _ (by rw [List.getD_eq_getElem _ _ (by wr_omega : 0 < (N c).length)]; exact List.getElem_mem _)).2
        · simp at hce
    · simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨j, hj, hje⟩ := h2
      have hmem : C_B.edges.getD j (0, 0) ∈ C_B.edges := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      split_ifs at hje
      · simp only [List.mem_singleton] at hje; subst hje; exact (hCB _ hmem).1
      · simp at hje
  sep_step; subst hn10 -- n10 := n0 + n1 + nL
  have hcat_raw :
      Assn.list scr c0Recs.flatten *
      Assn.list (scr + 2 * c0Recs.length) c1Recs.flatten *
      Assn.list (scr + 2 * (c0Recs.length + c1Recs.length)) l1Recs.flatten =
      Assn.list scr raw10.flatten := by
    have h1 : Assn.list scr c0Recs.flatten * Assn.list (scr + 2 * c0Recs.length) c1Recs.flatten =
        Assn.list scr (c0Recs.flatten ++ c1Recs.flatten) := by
      rw [← hc0_fl, ← Assn.list_append]
    rw [h1, show 2 * (c0Recs.length + c1Recs.length) = (c0Recs.flatten ++ c1Recs.flatten).length by
      rw [List.length_append, hc0_fl, hc1_fl]; wr_omega, ← Assn.list_append]
    congr 1; simp [raw10, recs10Raw, c0Recs, c1Recs, l1Recs, List.append_assoc]
  have hscr_tail :
      Assn.free (scr + 2 * (c0Recs.length + c1Recs.length) + 2 * l1Recs.length) (2 * C_B.m - 2 * l1Recs.length) *
      Assn.free (scr + 2 * (c0Recs.length + c1Recs.length) + 2 * C_B.m)
        (4 * numC - 2 * (c0Recs.length + c1Recs.length)) =
      Assn.free (scr + 2 * raw10.length) (diskRecs10Cap numC C_B.m - 2 * raw10.length) := by
    have ha : scr + 2 * (c0Recs.length + c1Recs.length) + 2 * l1Recs.length + (2 * C_B.m - 2 * l1Recs.length) =
        scr + 2 * (c0Recs.length + c1Recs.length) + 2 * C_B.m := by wr_omega
    rw [← ha, ← free_split_p,
      show scr + 2 * (c0Recs.length + c1Recs.length) + 2 * l1Recs.length = scr + 2 * raw10.length by wr_omega,
      show 2 * C_B.m - 2 * l1Recs.length + (4 * numC - 2 * (c0Recs.length + c1Recs.length)) =
        diskRecs10Cap numC C_B.m - 2 * raw10.length by unfold diskRecs10Cap; wr_omega]
  have hdst_split :
      Assn.free dst (diskRecs10Cap numC C_B.m) =
      Assn.list dst (List.replicate (2 * raw10.length) 0) *
      Assn.free (dst + 2 * raw10.length) (diskRecs10Cap numC C_B.m - 2 * raw10.length) := by
    conv_lhs => rw [show diskRecs10Cap numC C_B.m =
      2 * raw10.length + (diskRecs10Cap numC C_B.m - 2 * raw10.length) by unfold diskRecs10Cap; wr_omega]
    exact free_split_p ..
  sep_apply hcat_raw
  sep_apply hscr_tail
  sep_apply hdst_split
  sep_apply (show Assn.free (scr + diskRecs10Cap numC C_B.m) C_B.n =
      Assn.list (scr + 4 * numC + 2 * C_B.m) (List.replicate C_B.n 0) by
    rw [show scr + diskRecs10Cap numC C_B.m = scr + 4 * numC + 2 * C_B.m by unfold diskRecs10Cap; wr_omega]; rfl)
  sep_step from (C_B.n, 2, 0, raw10, List.replicate (2 * raw10.length) 0, List.replicate C_B.n 0) -- csP
  wr_set recs10S := recs10Sorted C_B.n numC N embR C_B
  have hperm0 := countSortList_perm (B := C_B.n) (kf := 0) hraw10_keys
  have hlen10S : recs10S.length = raw10.length := hperm0.length_eq
  have hraw10_fl : raw10.flatten.length = 2 * raw10.length := by have := hraw10_U.length_flatten; wr_omega
  have hscr_blk :
      Assn.list scr raw10.flatten *
      Assn.free (scr + 2 * raw10.length) (diskRecs10Cap numC C_B.m - 2 * raw10.length) *
      Assn.list (scr + 4 * numC + 2 * C_B.m) (csOffList C_B.n 0 raw10 0) ≤
      Assn.block scr (diskRecs10Cap numC C_B.m + C_B.n) := by
    calc _ ≤ Assn.block scr (2 * raw10.length) *
             Assn.block (scr + 2 * raw10.length) (diskRecs10Cap numC C_B.m - 2 * raw10.length) *
             Assn.block (scr + 4 * numC + 2 * C_B.m) C_B.n := by
          gcongr
          · exact Assn.list_le_block hraw10_fl
          · exact Assn.free_le_block _ _
          · exact Assn.list_le_block (length_csOffList ..)
      _ = Assn.block scr (diskRecs10Cap numC C_B.m + C_B.n) := by
          rw [block_merge_eq_p (by wr_omega), block_merge_eq_p (by unfold diskRecs10Cap; wr_omega)]
          exact congrArg (Assn.block scr) (by unfold diskRecs10Cap; wr_omega)
  have hraw10_le : raw10.length ≤ 2 * numC + C_B.m := by wr_omega
  sep_apply hscr_blk
  sep_apply (Assn.free_le_block (dst + 2 * raw10.length) (diskRecs10Cap numC C_B.m - 2 * raw10.length))
  sep_apply (show Assn.block (dst + 2 * raw10.length) (diskRecs10Cap numC C_B.m - 2 * raw10.length) =
      Assn.block (dst + 2 * recs10S.length) (diskRecs10Cap numC C_B.m - 2 * recs10S.length) by rw [hlen10S])
  sep_step -- return n10
  · rw [countSortRecCost]; wr_omega
  · rw [hlen10S]; wr_omega
  · rw [hlen10S]; wr_omega

/-! ## Section 2: `diskExpandAndMap` and `diskEmitAllCells` -/

/-- Scratch space (in words) used by `diskBuildExpAdj`. -/
def diskExpAdjSpace (m0 dsLen lsLen : ℕ) : ℕ :=
  6 * m0 + 6 * dsLen + 3 * lsLen + 3

/-- Scratch space (in words) used by `diskExpandAndMap`. -/
def diskExpandSpace (nB m0 dsLen lsLen : ℕ) : ℕ :=
  nB + 14 * m0 + 14 * dsLen + 11 * lsLen + 4

/-- Helper: emit expansion pairs and build the three CSR tables `(fBef, fLp, fAft)` at `scr`,
returning `pFinOff = scr + diskExpAdjSpace m0 dsLen lsLen`. -/
wram_def diskBuildExpAdj (expPairsP adjP : ℕ) (m0, dsPtr, dsLen, lsPtr, lsLen, scr) {
  m02 := m0 + m0
  pBef := scr
  pAft := pBef + dsLen + dsLen
  pLp := pAft + dsLen + dsLen
  bO := pLp + lsLen + lsLen
  x := expPairsP(dsPtr, dsLen, lsPtr, lsLen, m0, pBef, pAft, pLp)
  lO := adjP(pBef, m02, dsLen, bO)
  aO := adjP(pLp, m02, lsLen, lO)
  pFinOff := adjP(pAft, m02, dsLen, aO)
  return pFinOff
}

def diskBuildExpAdjSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (m0, ds, ls) args => ⨆ (dsPtr : ℕ) (lsPtr : ℕ) (scr : ℕ),
    ⌜args = [m0, dsPtr, ds.length, lsPtr, ls.length, scr] ∧
      (∀ d ∈ ds, d < 2 * m0) ∧ (∀ d ∈ ls, d < 2 * m0) ∧
      dsPtr + ds.length < 2 ^ w ∧ lsPtr + ls.length < 2 ^ w ∧
      scr + diskExpAdjSpace m0 ds.length ls.length < 2 ^ w ∧
      2 * (m0 + ds.length) + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list dsPtr ds * Assn.list lsPtr ls *
    Assn.free scr (diskExpAdjSpace m0 ds.length ls.length)
  post := fun (m0, ds, ls) args v => ⨆ (dsPtr : ℕ) (lsPtr : ℕ) (scr : ℕ),
    let bO := scr + 4 * ds.length + 2 * ls.length
    let lO := bO + (2 * m0 + 1 + ds.length)
    let aO := lO + (2 * m0 + 1 + ls.length)
    ⌜args = [m0, dsPtr, ds.length, lsPtr, ls.length, scr] ∧
      v = scr + diskExpAdjSpace m0 ds.length ls.length⌝ *
    Assn.list dsPtr ds * Assn.list lsPtr ls *
    Assn.block scr (4 * ds.length + 2 * ls.length) *
    Assn.adj bO (bO + 2 * m0 + 1) (2 * m0) (adjOf (parBeforePairs m0 ds ds.length)) *
    Assn.adj lO (lO + 2 * m0 + 1) (2 * m0) (adjOf (loopAfterPairs ls ls.length)) *
    Assn.adj aO (aO + 2 * m0 + 1) (2 * m0) (adjOf (parAfterPairs m0 ds ds.length))

theorem diskBuildExpAdj_meets {w : ℕ} {p : Program} {f expPairsP adjP : ℕ}
    (hproc : p.procs[f]? = some (diskBuildExpAdj expPairsP adjP))
    (hexpP : Meets w p expPairsP ((emitExpansionPairsSpec w).withCost fun x _ =>
      150 * x.2.1.length + 70 * x.2.2.length + 60))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)) :
    Meets w p f ((diskBuildExpAdjSpec w).withCost fun x _ =>
      2000 * x.1 + 1000 * x.2.1.length + 600 * x.2.2.length + 1500) := by
  sep_enter ⟨m0, ds, ls⟩ with hds hls hdsP hlsP hscr h2m hw2
  obtain ⟨pAftV, hpAftV⟩ : ∃ x, x = scr + 2 * ds.length := ⟨_, rfl⟩
  obtain ⟨pLpV, hpLpV⟩ : ∃ x, x = scr + 4 * ds.length := ⟨_, rfl⟩
  obtain ⟨bOV, hbOV⟩ : ∃ x, x = scr + 4 * ds.length + 2 * ls.length := ⟨_, rfl⟩
  obtain ⟨lOV, hlOV⟩ : ∃ x, x = bOV + (2 * m0 + 1 + ds.length) := ⟨_, rfl⟩
  obtain ⟨aOV, haOV⟩ : ∃ x, x = lOV + (2 * m0 + 1 + ls.length) := ⟨_, rfl⟩
  have hsp : Assn.free scr (diskExpAdjSpace m0 ds.length ls.length) =
      Assn.free scr (ds.length + ds.length) *
      Assn.free pAftV (ds.length + ds.length) *
      Assn.free pLpV (ls.length + ls.length) *
      Assn.free bOV (2 * m0 + 1 + ds.length) *
      Assn.free lOV (2 * m0 + 1 + ls.length) *
      Assn.free aOV (2 * m0 + 1 + ds.length) := by
    have h1 : diskExpAdjSpace m0 ds.length ls.length =
        (ds.length + ds.length) + ((ds.length + ds.length) + ((ls.length + ls.length) +
        ((2 * m0 + 1 + ds.length) + ((2 * m0 + 1 + ls.length) + (2 * m0 + 1 + ds.length))))) := by
      unfold diskExpAdjSpace; wr_omega
    rw [h1]; repeat rw [free_split_p]
    rw [show scr + (ds.length + ds.length) = pAftV by wr_omega,
        show pAftV + (ds.length + ds.length) = pLpV by wr_omega,
        show pLpV + (ls.length + ls.length) = bOV by wr_omega,
        ← hlOV, ← haOV]
    simp only [mul_assoc]
  have hscr' : scr + (6 * m0 + 6 * ds.length + 3 * ls.length + 3) < 2 ^ w := hscr
  sep_apply hsp
  sep_step -- m02
  sep_step -- pBef
  sep_step
  have hpAft_eq : pAft = pAftV := by wr_omega
  subst pAft
  sep_step
  have hpLp_eq : pLp = pLpV := by wr_omega
  subst pLp
  sep_step
  have hbO_eq : bO = bOV := by wr_omega
  subst bO
  sep_step from (m0, ds, ls) -- expPairsP
  have hbef_len : (parBeforePairs m0 ds ds.length).length = ds.length := by simp [parBeforePairs]
  have haft_len : (parAfterPairs m0 ds ds.length).length = ds.length := by simp [parAfterPairs]
  have hlp_len : (loopAfterPairs ls ls.length).length = ls.length := by simp [loopAfterPairs]
  have hbef_keys : ∀ x ∈ parBeforePairs m0 ds ds.length, x.1 < 2 * m0 := by
    intro x hx; simp only [parBeforePairs, List.take_length, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hmem : p.1 ∈ ds := by
      have := List.mem_zipIdx_iff_getElem?.mp hp; obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp this
      exact hget ▸ List.getElem_mem hlt
    exact twin_lt (hds p.1 hmem)
  have haft_keys : ∀ x ∈ parAfterPairs m0 ds ds.length, x.1 < 2 * m0 := by
    intro x hx; simp only [parAfterPairs, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx; dsimp only
    have hi : ds.length - 1 - t < ds.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hi]; exact hds _ (List.getElem_mem hi)
  have hlp_keys : ∀ x ∈ loopAfterPairs ls ls.length, x.1 < 2 * m0 := by
    intro x hx; simp only [loopAfterPairs, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx; dsimp only
    have hi : ls.length - 1 - t < ls.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hi]; exact hls _ (List.getElem_mem hi)
  apply SE.pull_free_to_tank (a := bOV) (n := 2 * m0 + 1 + ds.length)
  sep_apply (show Assn.tank bOV (2 * m0 + 1 + ds.length) =
      Assn.tank bOV (2 * m0 + 1 + (parBeforePairs m0 ds ds.length).length + 0) by rw [hbef_len]; simp)
  sep_step from (2 * m0, parBeforePairs m0 ds ds.length, 0) -- lO := adjP
  have hlO_eq : lO = lOV := by rw [hbef_len] at hlO; wr_omega
  subst lO
  apply SE.pull_free_to_tank (a := lOV) (n := 2 * m0 + 1 + ls.length)
  sep_apply (show Assn.tank lOV (2 * m0 + 1 + ls.length) =
      Assn.tank lOV (2 * m0 + 1 + (loopAfterPairs ls ls.length).length + 0) by rw [hlp_len]; simp)
  sep_step from (2 * m0, loopAfterPairs ls ls.length, 0) -- aO := adjP
  have haO_eq : aO = aOV := by rw [hlp_len] at haO; wr_omega
  subst aO
  apply SE.pull_free_to_tank (a := aOV) (n := 2 * m0 + 1 + ds.length)
  sep_apply (show Assn.tank aOV (2 * m0 + 1 + ds.length) =
      Assn.tank aOV (2 * m0 + 1 + (parAfterPairs m0 ds ds.length).length + 0) by rw [haft_len]; simp)
  sep_step from (2 * m0, parAfterPairs m0 ds ds.length, 0) -- pFinOff := adjP
  sep_apply (Assn.list_le_block (a := scr) (l := edgeCells (parBeforePairs m0 ds ds.length))
    (n := 2 * ds.length) (by rw [length_edgeCells, hbef_len]; wr_omega))
  sep_apply (Assn.list_le_block (a := pAftV) (l := edgeCells (parAfterPairs m0 ds ds.length))
    (n := 2 * ds.length) (by rw [length_edgeCells, haft_len]; wr_omega))
  sep_apply (Assn.list_le_block (a := pLpV) (l := edgeCells (loopAfterPairs ls ls.length))
    (n := 2 * ls.length) (by rw [length_edgeCells, hlp_len]; wr_omega))
  sep_apply (block_merge_eq_p (a := scr) (b := pAftV) (n := 2 * ds.length) (m := 2 * ds.length) (by wr_omega))
  sep_apply (block_merge_eq_p (a := scr) (b := pLpV) (n := 2 * ds.length + 2 * ds.length) (m := 2 * ls.length) (by wr_omega))
  sep_apply (congrArg (Assn.block scr) (show 2 * ds.length + 2 * ds.length + 2 * ls.length = 4 * ds.length + 2 * ls.length by wr_omega))
  sep_step -- return pFinOff
  · simp only [adjBuildCost, hbef_len, haft_len, hlp_len]; wr_omega
  · rw [hbef_len, haft_len, hlp_len] at hpFinOff; unfold diskExpAdjSpace; wr_omega

/-- Expand `P_0` by `(ds, ls)` into `P_fin`, emit `R.map.encode` and `R.outer` at `outPtr`,
collapse all expansion scratch into `Assn.block`, and return `outPtr + 1 + 16 * mFin + 1`. -/
wram_def diskExpandAndMap (expAdjP expRotP bldP emitMapP : ℕ)
    (p0Off, p0Rot, p0Next, nB, m0, d0, isEven, origV, dsPtr, dsLen, lsPtr, lsLen, parEnt, scr, outPtr) {
  mPar := m0 + dsLen
  mFin := mPar + lsLen
  m02 := m0 + m0
  bO := scr + 4 * dsLen + 2 * lsLen
  lO := bO + m02 + 1 + dsLen
  aO := lO + m02 + 1 + lsLen
  pFinOff := expAdjP(m0, dsPtr, dsLen, lsPtr, lsLen, scr)
  pFinRot := pFinOff + nB + 1
  pFinNext := pFinRot + mFin + mFin
  pFinPrev := pFinNext + mFin + mFin
  pFinOrig := pFinPrev + mFin + mFin
  x := expRotP(p0Off, p0Rot, nB, bO, bO + m02 + 1, lO, lO + m02 + 1, aO, aO + m02 + 1, mPar, pFinOff, pFinRot)
  x := bldP(pFinOff, pFinRot, nB, pFinNext, pFinPrev, pFinOrig)
  pOut := emitMapP(pFinNext, pFinPrev, pFinOrig, origV, mFin, outPtr)
  if isEven == 1 {
    pe := mem[parEnt + d0]
    mem[pOut] := pe + pe
  } else {
    dn := mem[p0Next + d0]
    pe := mem[parEnt + dn]
    pr := mem[pFinPrev + pe]
    mem[pOut] := pr + pr + 1
  }
  return pOut + 1
}

def diskExpandAndMapSpec (w : ℕ) :
    Spec (PosRot × List ℕ × List ℕ × PosRot × List ℕ × ℕ × Bool) where
  pre := fun (P_0, ds, ls, P_fin, origV, d_0, isEven) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (ovPtr : ℕ) (dsPtr : ℕ) (lsPtr : ℕ)
      (parEnt : ℕ) (scr : ℕ) (outPtr : ℕ),
    let mPar := P_0.m + ds.length
    let mFin := mPar + ls.length
    ⌜args = [p0Off, p0Rot, p0Next, P_0.n, P_0.m, d_0, isEven.toNat, ovPtr,
             dsPtr, ds.length, lsPtr, ls.length, parEnt, scr, outPtr] ∧
      P_0.IsValid ∧ P_fin.IsValid ∧ P_fin.n = P_0.n ∧ P_fin.m = mFin ∧
      P_0.n = origV.length ∧ d_0 < 2 * P_0.m ∧
      (∀ d ∈ ds, d < 2 * P_0.m) ∧ (∀ d ∈ ls, d < 2 * P_0.m) ∧
      (∀ u < P_0.n, P_fin.rot.getD u [] = (P_0.rot.getD u []).flatMap (dartExpList P_0.m ds ls)) ∧
      (∀ v ∈ origV, v + 1 < 2 ^ w) ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧ p0Next + 2 * P_0.m < 2 ^ w ∧
      ovPtr + origV.length < 2 ^ w ∧ dsPtr + ds.length < 2 ^ w ∧ lsPtr + ls.length < 2 ^ w ∧
      parEnt + 2 * P_0.m < 2 ^ w ∧
      scr + diskExpandSpace P_0.n P_0.m ds.length ls.length < 2 ^ w ∧
      outPtr + 2 + 16 * mFin < 2 ^ w ∧ 4 * mFin + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list ovPtr origV *
    Assn.list dsPtr ds * Assn.list lsPtr ls *
    Assn.list parEnt ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.free scr (diskExpandSpace P_0.n P_0.m ds.length ls.length) *
    Assn.free outPtr (2 + 16 * mFin)
  post := fun (P_0, ds, ls, P_fin, origV, d_0, isEven) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (ovPtr : ℕ) (dsPtr : ℕ) (lsPtr : ℕ)
      (parEnt : ℕ) (scr : ℕ) (outPtr : ℕ),
    let nm := P_fin.toNodeMap (fun u => if u < origV.length then some (origV.getD u 0) else none)
    let outerFl := if isEven then 2 * PosRot.parEnter P_0.m ds d_0
                   else 2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d_0)) + 1
    ⌜args = [p0Off, p0Rot, p0Next, P_0.n, P_0.m, d_0, isEven.toNat, ovPtr,
             dsPtr, ds.length, lsPtr, ls.length, parEnt, scr, outPtr] ∧
      v = outPtr + nm.encode.length + 1⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list ovPtr origV *
    Assn.list dsPtr ds * Assn.list lsPtr ls *
    Assn.list parEnt ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.block scr (diskExpandSpace P_0.n P_0.m ds.length ls.length) *
    Assn.list outPtr nm.encode *
    (outPtr + nm.encode.length ↦ outerFl)

private lemma parEnter_lt_two_mPar {m0 : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < 2 * m0)
    {z : ℕ} (hz : z < 2 * m0) :
    PosRot.parEnter m0 ds z < 2 * (m0 + ds.length) := by
  induction ds generalizing m0 z with
  | nil => simp [PosRot.parEnter]; exact hz
  | cons d tl ih =>
    unfold PosRot.parEnter
    have hd_lt : d < 2 * m0 := hds d List.mem_cons_self
    have htl : ∀ x ∈ tl, x < 2 * (m0 + 1) := fun x hx => by
      have := hds x (List.mem_cons_of_mem _ hx); wr_omega
    have h1 : (if z = twin d then 2 * m0 + 1 else z) < 2 * (m0 + 1) := by
      split_ifs <;> wr_omega
    have := ih htl h1
    simp only [List.length_cons]; wr_omega

set_option maxHeartbeats 600000 in
theorem diskExpandAndMap_meets {w : ℕ} {p : Program}
    {f expAdjP expRotP bldP emitMapP : ℕ}
    (hproc : p.procs[f]? = some (diskExpandAndMap expAdjP expRotP bldP emitMapP))
    (hexpA : Meets w p expAdjP ((diskBuildExpAdjSpec w).withCost fun x _ =>
      2000 * x.1 + 1000 * x.2.1.length + 600 * x.2.2.length + 1500))
    (hexpR : Meets w p expRotP ((buildExpandedRotSpec w).withCost fun x _ =>
      90 * x.1.n + 460 * x.1.m + 140 * x.2.2.2.m + 60))
    (hbld : Meets w p bldP ((buildNextPrevOrigSpec w).withCost fun P _ => 100 * P.n + 185 * P.m + 55))
    (hemitM : Meets w p emitMapP ((emitPosRotNodeMapSpec w).withCost fun x _ => 850 * x.1.m + 200)) :
    Meets w p f ((diskExpandAndMapSpec w).withCost fun x _ =>
      250 * x.1.n + 3800 * x.1.m + 2400 * x.2.1.length + 2000 * x.2.2.1.length + 2300) := by
  sep_enter ⟨P_0, ds, ls, P_fin, origV, d_0, isEven⟩ with
    hP0 hPfin hPn_fin hPm_fin hPn_ov hd0 hds hls hrot_fin hovW
    hp0Off hp0Rot hp0Next hovP hdsP hlsP hparE hscr hout h4mF hw4
  wr_set mPar := P_0.m + ds.length
  wr_set mFin := mPar + ls.length
  have hscr' : scr + (P_0.n + 14 * P_0.m + 14 * ds.length + 11 * ls.length + 4) < 2 ^ w := hscr
  obtain ⟨bOV, hbOV⟩ : ∃ x, x = scr + 4 * ds.length + 2 * ls.length := ⟨_, rfl⟩
  obtain ⟨lOV, hlOV⟩ : ∃ x, x = bOV + (2 * P_0.m + 1 + ds.length) := ⟨_, rfl⟩
  obtain ⟨aOV, haOV⟩ : ∃ x, x = lOV + (2 * P_0.m + 1 + ls.length) := ⟨_, rfl⟩
  obtain ⟨pFOV, hpFOV⟩ : ∃ x, x = scr + diskExpAdjSpace P_0.m ds.length ls.length := ⟨_, rfl⟩
  obtain ⟨pFRV, hpFRV⟩ : ∃ x, x = pFOV + (P_0.n + 1) := ⟨_, rfl⟩
  obtain ⟨pFNV, hpFNV⟩ : ∃ x, x = pFRV + 2 * mFin := ⟨_, rfl⟩
  obtain ⟨pFPV, hpFPV⟩ : ∃ x, x = pFNV + 2 * mFin := ⟨_, rfl⟩
  obtain ⟨pFGV, hpFGV⟩ : ∃ x, x = pFPV + 2 * mFin := ⟨_, rfl⟩
  have hpFOV_eq : pFOV = aOV + (2 * P_0.m + 1 + ds.length) := by unfold diskExpAdjSpace at hpFOV; wr_omega
  have hscr_split : Assn.free scr (diskExpandSpace P_0.n P_0.m ds.length ls.length) =
      Assn.free scr (diskExpAdjSpace P_0.m ds.length ls.length) *
      Assn.free pFOV (P_0.n + 1) *
      Assn.free pFRV (2 * mFin) *
      Assn.free pFNV (2 * mFin) *
      Assn.free pFPV (2 * mFin) *
      Assn.free pFGV (2 * mFin) := by
    have hsp : diskExpandSpace P_0.n P_0.m ds.length ls.length =
        diskExpAdjSpace P_0.m ds.length ls.length +
        ((P_0.n + 1) + (2 * mFin + (2 * mFin + (2 * mFin + 2 * mFin)))) := by
      unfold diskExpandSpace diskExpAdjSpace; dsimp only [mFin, mPar]; wr_omega
    rw [hsp]; repeat rw [free_split_p]
    rw [← hpFOV, ← hpFRV, ← hpFNV, ← hpFPV, ← hpFGV]; simp only [mul_assoc]
  have hout_split : Assn.free outPtr (2 + 16 * mFin) =
      Assn.free outPtr (1 + 16 * mFin) * (outPtr + (1 + 16 * mFin) ↦ 0) := by
    rw [show 2 + 16 * mFin = (1 + 16 * mFin) + 1 by wr_omega, free_split_p, free_split_1p]
  sep_apply hscr_split
  sep_apply hout_split
  sep_step; subst hmPar_1
  sep_step; subst hmFin_1
  sep_step; have hm02_eq : m02 = 2 * P_0.m := by wr_omega
  subst m02
  sep_step; have hbO_eq : bO = bOV := by wr_omega
  subst bO
  sep_step; have hlO_eq : lO = lOV := by wr_omega
  subst lO
  sep_step; have haO_eq : aO = aOV := by wr_omega
  subst aO
  sep_step from (P_0.m, ds, ls) -- pFinOff := expAdjP
  have hpFO_eq : pFinOff = pFOV := by wr_omega
  subst pFinOff
  sep_step; have hpFR_eq : pFinRot = pFRV := by wr_omega
  subst pFinRot
  sep_step; have hpFN_eq : pFinNext = pFNV := by dsimp only [mFin, mPar] at hpFNV; wr_omega
  subst pFinNext
  sep_step; have hpFP_eq : pFinPrev = pFPV := by dsimp only [mFin, mPar] at hpFPV; wr_omega
  subst pFinPrev
  sep_step; have hpFG_eq : pFinOrig = pFGV := by dsimp only [mFin, mPar] at hpFGV; wr_omega
  subst pFinOrig
  sep_apply (show Assn.adj (scr + 4 * ds.length + 2 * ls.length) (scr + 4 * ds.length + 2 * ls.length + 2 * P_0.m + 1)
      (2 * P_0.m) (adjOf (parBeforePairs P_0.m ds ds.length)) =
      Assn.adj bOV (bOV + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (parBeforePairs P_0.m ds ds.length)) by rw [← hbOV])
  sep_apply (show Assn.adj (scr + 4 * ds.length + 2 * ls.length + (2 * P_0.m + 1 + ds.length))
      (scr + 4 * ds.length + 2 * ls.length + (2 * P_0.m + 1 + ds.length) + 2 * P_0.m + 1)
      (2 * P_0.m) (adjOf (loopAfterPairs ls ls.length)) =
      Assn.adj lOV (lOV + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (loopAfterPairs ls ls.length)) by rw [← hbOV, ← hlOV])
  sep_apply (show Assn.adj (scr + 4 * ds.length + 2 * ls.length + (2 * P_0.m + 1 + ds.length) + (2 * P_0.m + 1 + ls.length))
      (scr + 4 * ds.length + 2 * ls.length + (2 * P_0.m + 1 + ds.length) + (2 * P_0.m + 1 + ls.length) + 2 * P_0.m + 1)
      (2 * P_0.m) (adjOf (parAfterPairs P_0.m ds ds.length)) =
      Assn.adj aOV (aOV + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (parAfterPairs P_0.m ds ds.length)) by rw [← hbOV, ← hlOV, ← haOV])
  sep_step from (P_0, ds, ls, P_fin) -- expRotP
  sep_step from P_fin -- bldP
  sep_step from (P_fin, origV) -- pOut := emitMapP
  have hpOut_eq : pOut = outPtr + (1 + 16 * mFin) := by rw [hPm_fin] at *; wr_omega
  have hnm_len : (P_fin.toNodeMap (fun u => if u < origV.length then some (origV.getD u 0) else none)).encode.length =
      1 + 16 * mFin := by rw [posRot_toNodeMap_encode_length, hPm_fin]
  subst pOut
  have hbef_len : (parBeforePairs P_0.m ds ds.length).length = ds.length := by simp [parBeforePairs]
  have haft_len : (parAfterPairs P_0.m ds ds.length).length = ds.length := by simp [parAfterPairs]
  have hlp_len : (loopAfterPairs ls ls.length).length = ls.length := by simp [loopAfterPairs]
  have hbef_keys : ∀ x ∈ parBeforePairs P_0.m ds ds.length, x.1 < 2 * P_0.m := by
    intro x hx; simp only [parBeforePairs, List.take_length, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hmem : p.1 ∈ ds := by
      have := List.mem_zipIdx_iff_getElem?.mp hp; obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp this
      exact hget ▸ List.getElem_mem hlt
    exact twin_lt (hds p.1 hmem)
  have haft_keys : ∀ x ∈ parAfterPairs P_0.m ds ds.length, x.1 < 2 * P_0.m := by
    intro x hx; simp only [parAfterPairs, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx; dsimp only
    have hi : ds.length - 1 - t < ds.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hi]; exact hds _ (List.getElem_mem hi)
  have hlp_keys : ∀ x ∈ loopAfterPairs ls ls.length, x.1 < 2 * P_0.m := by
    intro x hx; simp only [loopAfterPairs, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx; dsimp only
    have hi : ls.length - 1 - t < ls.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hi]; exact hls _ (List.getElem_mem hi)
  have hparEnt_len : ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)).length = 2 * P_0.m := by simp
  have hparEnt_get : ∀ z (hz : z < 2 * P_0.m),
      ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds))[z]'(by rw [hparEnt_len]; exact hz) =
        PosRot.parEnter P_0.m ds z := fun z hz => by simp
  have hlpPrev : (posRotPrevList P_fin).length = 2 * P_fin.m := by simp [posRotPrevList]
  have hlpNext0 : (posRotNextList P_0).length = 2 * P_0.m := by simp [posRotNextList]
  sep_apply (adj_le_block (o := bOV) (b := bOV + 2 * P_0.m + 1) (n := 2 * P_0.m)
    (G := adjOf (parBeforePairs P_0.m ds ds.length)) (tot := ds.length)
    (by wr_omega) (by rw [start_adjOf_eq hbef_keys, hbef_len]))
  sep_apply (adj_le_block (o := lOV) (b := lOV + 2 * P_0.m + 1) (n := 2 * P_0.m)
    (G := adjOf (loopAfterPairs ls ls.length)) (tot := ls.length)
    (by wr_omega) (by rw [start_adjOf_eq hlp_keys, hlp_len]))
  sep_apply (adj_le_block (o := aOV) (b := aOV + 2 * P_0.m + 1) (n := 2 * P_0.m)
    (G := adjOf (parAfterPairs P_0.m ds ds.length)) (tot := ds.length)
    (by wr_omega) (by rw [start_adjOf_eq haft_keys, haft_len]))
  sep_apply (Assn.list_le_block (a := pFOV) (l := posRotOffsets P_fin)
    (n := P_0.n + 1) (by rw [posRotOffsets, length_offsets, hPn_fin]))
  sep_apply (Assn.list_le_block (a := pFRV) (l := P_fin.rot.flatten)
    (n := 2 * mFin) (by rw [hPfin.rot_perm.length_eq, List.length_range, hPm_fin]))
  sep_apply (Assn.list_le_block (a := pFNV) (l := posRotNextList P_fin)
    (n := 2 * mFin) (by simp [posRotNextList, hPm_fin, mFin, mPar]))
  sep_apply (Assn.list_le_block (a := pFGV) (l := posRotOrigList P_fin)
    (n := 2 * mFin) (by simp [posRotOrigList, hPm_fin, mFin, mPar]))
  sep_apply (block_merge_eq_p (a := scr) (b := bOV) (n := 4 * ds.length + 2 * ls.length)
    (m := 2 * P_0.m + 1 + ds.length) (by wr_omega))
  sep_apply (block_merge_eq_p (a := scr) (b := lOV)
    (n := 4 * ds.length + 2 * ls.length + (2 * P_0.m + 1 + ds.length))
    (m := 2 * P_0.m + 1 + ls.length) (by wr_omega))
  sep_apply (block_merge_eq_p (a := scr) (b := aOV)
    (n := 4 * ds.length + 2 * ls.length + (2 * P_0.m + 1 + ds.length) + (2 * P_0.m + 1 + ls.length))
    (m := 2 * P_0.m + 1 + ds.length) (by wr_omega))
  sep_apply (block_merge_eq_p (a := scr) (b := pFOV)
    (n := 4 * ds.length + 2 * ls.length + (2 * P_0.m + 1 + ds.length) + (2 * P_0.m + 1 + ls.length) + (2 * P_0.m + 1 + ds.length))
    (m := P_0.n + 1) (by wr_omega))
  sep_apply (block_merge_eq_p (a := scr) (b := pFRV)
    (n := 4 * ds.length + 2 * ls.length + (2 * P_0.m + 1 + ds.length) + (2 * P_0.m + 1 + ls.length) + (2 * P_0.m + 1 + ds.length) + (P_0.n + 1))
    (m := 2 * mFin) (by wr_omega))
  sep_apply (block_merge_eq_p (a := scr) (b := pFNV)
    (n := 4 * ds.length + 2 * ls.length + (2 * P_0.m + 1 + ds.length) + (2 * P_0.m + 1 + ls.length) + (2 * P_0.m + 1 + ds.length) + (P_0.n + 1) + 2 * mFin)
    (m := 2 * mFin) (by wr_omega))
  have hpre_len : 4 * ds.length + 2 * ls.length + (2 * P_0.m + 1 + ds.length) +
      (2 * P_0.m + 1 + ls.length) + (2 * P_0.m + 1 + ds.length) + (P_0.n + 1) + 2 * mFin + 2 * mFin =
      pFPV - scr := by dsimp only [mFin, mPar]; wr_omega
  sep_apply (congrArg (Assn.block scr) hpre_len)
  cases isEven with
  | true =>
    have hpe_lt : PosRot.parEnter P_0.m ds d_0 < 2 * mPar := parEnter_lt_two_mPar hds hd0
    sep_apply (Assn.list_le_block (a := pFPV) (l := posRotPrevList P_fin)
      (n := 2 * mFin) (by simp [posRotPrevList, hPm_fin, mFin, mPar]))
    sep_apply (block_merge_eq_p (a := scr) (b := pFPV) (n := pFPV - scr) (m := 2 * mFin) (by wr_omega))
    sep_apply (block_merge_eq_p (a := scr) (b := pFGV) (n := pFPV - scr + 2 * mFin) (m := 2 * mFin) (by wr_omega))
    sep_apply (congrArg (Assn.block scr) (show pFPV - scr + 2 * mFin + 2 * mFin =
        diskExpandSpace P_0.n P_0.m ds.length ls.length by unfold diskExpandSpace; dsimp only [mFin, mPar]; wr_omega))
    sep_step -- if isEven == 1
    · sep_step; sep_step -- reassoc + pe
      rw [hparEnt_get d_0 hd0] at hpe; subst hpe
      sep_step -- mem[pOut] := pe + pe
      sep_step -- return pOut + 1
      · dsimp only [mFin, mPar] at hPm_fin hnm_len ⊢
        rw [hnm_len, ite_true,
          show PosRot.parEnter P_0.m ds d_0 + PosRot.parEnter P_0.m ds d_0 =
            2 * PosRot.parEnter P_0.m ds d_0 by wr_omega]
        sep_entail
    · simp at hcond
  | false =>
    have hdn_lt : P_0.nextDart d_0 < 2 * P_0.m := P_0.nextDart_lt hP0 hd0
    have hpe_lt : PosRot.parEnter P_0.m ds (P_0.nextDart d_0) < 2 * P_fin.m := by
      have := parEnter_lt_two_mPar hds hdn_lt; wr_omega
    have hpr_lt : P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d_0)) < 2 * P_fin.m :=
      P_fin.prevDart_lt hPfin hpe_lt
    have hdn_get : (posRotNextList P_0)[d_0]'(by wr_omega) = P_0.nextDart d_0 := by simp [posRotNextList]
    have hpr_get : (posRotPrevList P_fin)[PosRot.parEnter P_0.m ds (P_0.nextDart d_0)]'(by wr_omega) =
        P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d_0)) := by simp [posRotPrevList]
    sep_step -- if isEven == 1
    · simp at hcond
    · sep_step; sep_step -- reassoc + dn
      rw [hdn_get] at hdn; subst hdn
      sep_step; sep_step -- reassoc + pe
      rw [hparEnt_get _ hdn_lt] at hpe; subst hpe
      sep_step; sep_step -- reassoc + pr
      rw [hpr_get] at hpr; subst hpr
      sep_step -- mem[pOut] := pr + pr + 1
      sep_apply (Assn.list_le_block (a := pFPV) (l := posRotPrevList P_fin)
        (n := 2 * mFin) (by simp [posRotPrevList, hPm_fin, mFin, mPar]))
      sep_apply (block_merge_eq_p (a := scr) (b := pFPV) (n := pFPV - scr) (m := 2 * mFin) (by wr_omega))
      sep_apply (block_merge_eq_p (a := scr) (b := pFGV) (n := pFPV - scr + 2 * mFin) (m := 2 * mFin) (by wr_omega))
      sep_apply (congrArg (Assn.block scr) (show pFPV - scr + 2 * mFin + 2 * mFin =
          diskExpandSpace P_0.n P_0.m ds.length ls.length by unfold diskExpandSpace; dsimp only [mFin, mPar]; wr_omega))
      sep_step -- return pOut + 1
      · dsimp only [mFin, mPar] at hPm_fin hnm_len ⊢
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hnm_len,
          show P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d_0)) +
              P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d_0)) + 1 =
            2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d_0)) + 1 by wr_omega]
        sep_entail

/-- Write `R.cells.length`, emit all 3-terminal, 2-terminal, and 1/0-terminal cells, and write
`R.center = 0`, returning `cntPtr + 1 + cellsOut.length + 1`. -/
wram_def diskEmitAllCells (c3P c2P c10P : ℕ)
    (p0Next, p0Orig, m0, mPar, origV, origE, parEnt, vO, vL, eO, eL,
     rp3, n3, rp2, n2, rp10, n10, nC2, nC10, cntPtr) {
  mem[cntPtr] := nC2 + nC10
  d3 := c3P(rp3, n3, p0Next, p0Orig, origV, parEnt, vO, vL, eO, eL, cntPtr + 1, cntPtr)
  d2 := c2P(rp2, n2, origV, origE, vO, vL, eO, eL, m0, cntPtr + 1 + d3)
  d10 := c10P(rp10, n10, origV, origE, vO, vL, eO, eL, mPar, cntPtr + 1 + d3 + d2)
  mem[cntPtr + 1 + d3 + d2 + d10] := 0
  return cntPtr + 1 + d3 + d2 + d10 + 1
}

def diskEmitAllCellsSpec (w : ℕ) :
    Spec (PosRot × List ℕ × List ℕ × List ℕ × ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) ×
          List (List ℕ) × List (List ℕ) × List (List ℕ) × ℕ) where
  pre := fun (P_0, origV, origE, parEnt, numC, V, E, r3, r2, r10, mPar) args =>
    ⨆ (p0Next : ℕ) (p0Orig : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (pePtr : ℕ)
      (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (rp3 : ℕ) (rp2 : ℕ) (rp10 : ℕ) (cntPtr : ℕ),
    let c3 := (scanCells3 P_0 origV V E r3 0 0).map fun p => { p.1 with face := 2 * parEnt.getD p.2 0 }
    let c2 := (scanCells2 origV origE V E r2 0 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }
    let c10 := (scanCells10 origV origE V E r10 0).zipIdx.map fun p => { p.1.1 with face := 4 * (mPar + p.2) + 2 }
    let cells := c3 ++ c2 ++ c10
    let body := cells.flatMap Cell.encode
    ⌜args = [p0Next, p0Orig, P_0.m, mPar, ovPtr, oePtr, pePtr, vO, vL, eO, eL,
             rp3, r3.length, rp2, r2.length, rp10, r10.length, c2.length, c10.length, cntPtr] ∧
      P_0.IsValid ∧ P_0.n = origV.length ∧ parEnt.length = 2 * P_0.m ∧ 0 < 2 * P_0.m ∧
      Uniform 4 r3 ∧ Uniform 3 r2 ∧ Uniform 2 r10 ∧
      (∀ r ∈ r3, r.getD 3 0 % 2 = 1 → r.getD 3 0 / 2 < numC) ∧
      (∀ r ∈ r3, r.getD 3 0 % 2 = 0 → r.getD 3 0 / 2 < 2 * P_0.m) ∧
      (∀ x ∈ parEnt, 2 * x + 1 < 2 ^ w) ∧
      (∀ r ∈ r2, r.getD 0 0 < origV.length ∧ r.getD 1 0 < origV.length) ∧
      (∀ r ∈ r2, r.getD 2 0 % 3 = 1 → r.getD 2 0 / 3 < numC) ∧
      (∀ r ∈ r2, r.getD 2 0 % 3 = 2 → r.getD 2 0 / 3 < origE.length) ∧
      (∀ r ∈ r10, r.getD 0 0 < origV.length) ∧
      (∀ r ∈ r10, r.getD 1 0 % 3 = 0 ∨ r.getD 1 0 % 3 = 1 → r.getD 1 0 / 3 < numC) ∧
      (∀ r ∈ r10, r.getD 1 0 % 3 = 2 → r.getD 1 0 / 3 < origE.length) ∧
      rp3 + r3.length * 4 + 4 < 2 ^ w ∧ rp2 + r2.length * 3 + 3 < 2 ^ w ∧ rp10 + r10.length * 2 + 2 < 2 ^ w ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      ovPtr + origV.length < 2 ^ w ∧ oePtr + origE.length < 2 ^ w ∧ pePtr + 2 * P_0.m < 2 ^ w ∧
      vO + numC + 1 < 2 ^ w ∧ vL + start V numC < 2 ^ w ∧
      eO + numC + 1 < 2 ^ w ∧ eL + start E numC < 2 ^ w ∧
      cntPtr + 2 + body.length < 2 ^ w ∧
      c2.length + c10.length + r3.length + 1 < 2 ^ w ∧
      4 * (P_0.m + r2.length) + 4 < 2 ^ w ∧ 4 * (mPar + r10.length) + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list ovPtr origV * Assn.list oePtr origE * Assn.list pePtr parEnt *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E *
    Assn.list rp3 r3.flatten * Assn.list rp2 r2.flatten * Assn.list rp10 r10.flatten *
    Assn.free cntPtr (2 + body.length)
  post := fun (P_0, origV, origE, parEnt, numC, V, E, r3, r2, r10, mPar) args v =>
    ⨆ (p0Next : ℕ) (p0Orig : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (pePtr : ℕ)
      (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (rp3 : ℕ) (rp2 : ℕ) (rp10 : ℕ) (cntPtr : ℕ),
    let c3 := (scanCells3 P_0 origV V E r3 0 0).map fun p => { p.1 with face := 2 * parEnt.getD p.2 0 }
    let c2 := (scanCells2 origV origE V E r2 0 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }
    let c10 := (scanCells10 origV origE V E r10 0).zipIdx.map fun p => { p.1.1 with face := 4 * (mPar + p.2) + 2 }
    let cells := c3 ++ c2 ++ c10
    let body := cells.flatMap Cell.encode
    ⌜args = [p0Next, p0Orig, P_0.m, mPar, ovPtr, oePtr, pePtr, vO, vL, eO, eL,
             rp3, r3.length, rp2, r2.length, rp10, r10.length, c2.length, c10.length, cntPtr] ∧
      v = cntPtr + 2 + body.length⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list ovPtr origV * Assn.list oePtr origE * Assn.list pePtr parEnt *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E *
    Assn.list rp3 r3.flatten * Assn.list rp2 r2.flatten * Assn.list rp10 r10.flatten *
    Assn.list cntPtr (cells.length :: body ++ [0])

set_option maxHeartbeats 600000 in
theorem diskEmitAllCells_meets {w : ℕ} {p : Program} {f c3P c2P c10P : ℕ}
    (hproc : p.procs[f]? = some (diskEmitAllCells c3P c2P c10P))
    (hc3 : Meets w p c3P ((emitCells3Spec w).withCost fun x _ =>
      let (P_0, origV, parEnt, _, V, E, recs, _) := x
      let c3 := (scanCells3 P_0 origV V E recs 0 0).map fun p => { p.1 with face := 2 * parEnt.getD p.2 0 }
      950 * recs.length + 60 * (c3.flatMap Cell.encode).length + 50))
    (hc2 : Meets w p c2P ((emitCells2Spec w).withCost fun x _ =>
      let (origV, origE, _, V, E, recs, m0) := x
      let c2 := (scanCells2 origV origE V E recs 0 0).zipIdx.map fun p => { p.1.1 with face := 4 * (m0 + p.2) }
      900 * recs.length + 60 * (c2.flatMap Cell.encode).length + 50))
    (hc10 : Meets w p c10P ((emitCells10Spec w).withCost fun x _ =>
      let (origV, origE, _, V, E, recs, mPar) := x
      let c10 := (scanCells10 origV origE V E recs 0).zipIdx.map fun p => { p.1.1 with face := 4 * (mPar + p.2) + 2 }
      850 * recs.length + 60 * (c10.flatMap Cell.encode).length + 50)) :
    Meets w p f ((diskEmitAllCellsSpec w).withCost fun x _ =>
      let (P_0, origV, origE, parEnt, _, V, E, r3, r2, r10, mPar) := x
      let c3 := (scanCells3 P_0 origV V E r3 0 0).map fun p => { p.1 with face := 2 * parEnt.getD p.2 0 }
      let c2 := (scanCells2 origV origE V E r2 0 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }
      let c10 := (scanCells10 origV origE V E r10 0).zipIdx.map fun p => { p.1.1 with face := 4 * (mPar + p.2) + 2 }
      let body := (c3 ++ c2 ++ c10).flatMap Cell.encode
      950 * r3.length + 900 * r2.length + 850 * r10.length + 60 * body.length + 250) := by
  sep_enter ⟨P_0, origV, origE, parEnt, numC, V, E, r3, r2, r10, mPar⟩ with
    hP0 hPn hpeL hm0pos hU3 hU2 hU10 hr3o hr3e hpeW hr2k hr2_1 hr2_2 hr10k hr10_01 hr10_2
    hrp3 hrp2 hrp10 hpN hpO hov hoe hpe hvO hvL heO heL hcnt hcntW h4m2 h4m10 hw4
  wr_set c3 := (scanCells3 P_0 origV V E r3 0 0).map fun p => { p.1 with face := 2 * parEnt.getD p.2 0 }
  wr_set c2 := (scanCells2 origV origE V E r2 0 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }
  wr_set c10 := (scanCells10 origV origE V E r10 0).zipIdx.map fun p => { p.1.1 with face := 4 * (mPar + p.2) + 2 }
  wr_set b3 := c3.flatMap Cell.encode
  wr_set b2 := c2.flatMap Cell.encode
  wr_set b10 := c10.flatMap Cell.encode
  have hbody_eq : ((c3 ++ c2 ++ c10).flatMap Cell.encode) = b3 ++ b2 ++ b10 := by
    simp [b3, b2, b10, List.flatMap_append]
  have hbody_len : ((c3 ++ c2 ++ c10).flatMap Cell.encode).length = b3.length + b2.length + b10.length := by
    rw [hbody_eq, List.length_append, List.length_append]
  have hcnt' : cntPtr + 2 + (b3.length + b2.length + b10.length) < 2 ^ w := by rw [← hbody_len]; exact hcnt
  have hb3_def : (List.flatMap Cell.encode (List.map (fun p =>
      Cell.mk p.1.ports p.1.verts p.1.edges (2 * parEnt.getD p.2 0)) (scanCells3 P_0 origV V E r3 0 0))).length = b3.length := rfl
  have hb2_def : (List.flatMap Cell.encode (List.map (fun p =>
      Cell.mk p.1.1.ports p.1.1.verts p.1.1.edges (4 * (P_0.m + p.2))) (scanCells2 origV origE V E r2 0 0).zipIdx)).length = b2.length := rfl
  have hb10_def : (List.flatMap Cell.encode (List.map (fun p =>
      Cell.mk p.1.1.ports p.1.1.verts p.1.1.edges (4 * (mPar + p.2) + 2)) (scanCells10 origV origE V E r10 0).zipIdx)).length = b10.length := rfl
  have hsp :
      Assn.free cntPtr (2 + ((c3 ++ c2 ++ c10).flatMap Cell.encode).length) =
      (cntPtr ↦ 0) *
      Assn.free (cntPtr + 1) b3.length *
      Assn.free (cntPtr + 1 + b3.length) b2.length *
      Assn.free (cntPtr + 1 + b3.length + b2.length) b10.length *
      (cntPtr + 1 + b3.length + b2.length + b10.length ↦ 0) := by
    rw [hbody_len, show 2 + (b3.length + b2.length + b10.length) = 1 + (b3.length + (b2.length + (b10.length + 1))) by wr_omega]
    repeat rw [free_split_p]
    rw [free_split_1p, free_split_1p]; ac_rfl
  sep_apply hsp
  sep_step -- mem[cntPtr] := nC2 + nC10
  sep_step from (P_0, origV, parEnt, numC, V, E, r3, c2.length + c10.length) -- d3 := c3P
  subst hd3
  sep_step from (origV, origE, numC, V, E, r2, P_0.m) -- d2 := c2P
  subst hd2
  sep_step from (origV, origE, numC, V, E, r10, mPar) -- d10 := c10P
  subst hd10
  sep_step -- mem[cntPtr + 1 + d3 + d2 + d10] := 0
  have hmerge :
      (cntPtr ↦ c2.length + c10.length + c3.length) *
      Assn.list (cntPtr + 1) b3 *
      Assn.list (cntPtr + 1 + b3.length) b2 *
      Assn.list (cntPtr + 1 + b3.length + b2.length) b10 *
      (cntPtr + 1 + b3.length + b2.length + b10.length ↦ 0) =
      Assn.list cntPtr ((c3 ++ c2 ++ c10).length :: (c3 ++ c2 ++ c10).flatMap Cell.encode ++ [0]) := by
    have hclen : c2.length + c10.length + c3.length = (c3 ++ c2 ++ c10).length := by simp; wr_omega
    rw [hclen, hbody_eq, List.cons_append, Assn.list_cons, Assn.list_append, Assn.list_append, Assn.list_append,
      Assn.list_cons, Assn.list_nil, mul_one]
    simp only [List.length_append]
    rw [show cntPtr + 1 + (b3.length + b2.length) = cntPtr + 1 + b3.length + b2.length by wr_omega,
      show cntPtr + 1 + (b3.length + b2.length + b10.length) = cntPtr + 1 + b3.length + b2.length + b10.length by wr_omega]
    ac_rfl
  sep_apply hmerge
  sep_step -- return
  rw [hbody_len]; wr_omega

end MinorDecomp
