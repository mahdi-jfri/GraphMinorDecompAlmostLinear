module

public import MinorDecomp.Society.DiskAlgoPlan
public import MinorDecomp.Society.DiskGroupValid
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`) — Plan-building and rendition-emission driver

This file assembles the record-sorting, batch-expansion, and cell-emission stages of **Lemma 8.3
(A vortex-free disk test)** (`lem:r5s-rural`) from `DiskAlgoPlan.lean` and
connects them directly to `diskGroupPlan_valid` (`DiskGroupValid.lean`) and
`diskGroupPlan_encode_length_le` (`DiskAlgoParts5.lean`):

1. `diskBuildTables`: runs `diskBuildRecs3`, `diskBuildRecs2`, and `diskBuildRecs10`, writing
   `[n3, n2, n10]` at `metaPtr..metaPtr+2`.
2. `diskBuildExpLists`: runs `extractC2Darts`, `appendBufDarts`, `extractC10Loops`, and
   `computeParEnter`, writing `[nC2, nC10]` at `metaPtr+3..metaPtr+4`.
3. `diskPlanEmit`: invokes `diskBuildTables`, `diskBuildExpLists`, `diskExpandAndMap`, and
   `diskEmitAllCells`, collapsing all scratch into `Assn.block` and producing
   `Assn.list outPtr R.encode` for an vortex-free disk rendition `R` satisfying
   `DiskSuppliedResult S B (some R)` and `R.encode.length ≤ 160 * S.graph.n + 70 * S.graph.m + 10`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open MinorDecomp.Planarity

namespace MinorDecomp

private lemma free_split_e (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  change Assn.list a (List.replicate (m + n) 0) =
    Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate n 0)
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma block_merge_e {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

/-! ## Pure helper lemmas on `scanC2Darts`, `scanC10Anch`, `scanCells3`, and `bufDart` -/

private lemma bufDart_lt_two_m {P_0 : PosRot} (hP0 : P_0.IsValid) {u : ℕ} (hu : u < P_0.n) :
    bufDart P_0 u < 2 * P_0.m := by
  have hpos := hP0.deg_pos u hu
  have hmem : bufDart P_0 u ∈ P_0.rot.getD u [] := by
    unfold bufDart; rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
  exact (hP0.rot_mem u hu _ hmem).1

private lemma scanC2Darts_lt {recs : List (List ℕ)} {lim : ℕ}
    (h0 : ∀ r ∈ recs, r.getD 2 0 % 3 = 0 → r.getD 2 0 / 3 < lim)
    (i curD : ℕ) (hcur : curD < lim) :
    ∀ d ∈ scanC2Darts recs i curD, d < lim := by
  unfold scanC2Darts
  by_cases hi : i < recs.length
  · simp only [hi, ↓reduceDIte]
    split_ifs with hmod
    · have hri : recs.getD i [] ∈ recs := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact scanC2Darts_lt h0 (i + 1) ((recs.getD i []).getD 2 0 / 3) (h0 _ hri hmod)
    · intro d hd
      have hgt := runEnd2_gt hi
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hcur
      · exact scanC2Darts_lt h0 (runEnd2 recs i) curD hcur d hd'
  · simp only [hi, ↓reduceDIte]; intro d hd; simp at hd
termination_by recs.length - i

private lemma scanC10Anch_lt {recs : List (List ℕ)} {lim : ℕ}
    (hk : ∀ r ∈ recs, r.getD 0 0 < lim) (i : ℕ) :
    ∀ u ∈ scanC10Anch recs i, u < lim := by
  unfold scanC10Anch
  by_cases hi : i < recs.length
  · simp only [hi, ↓reduceDIte]
    intro u hu
    have hgt := runEnd10_gt hi
    rcases List.mem_cons.mp hu with rfl | hu'
    · have hri : recs.getD i [] ∈ recs := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact hk _ hri
    · exact scanC10Anch_lt hk (runEnd10 recs i) u hu'
  · simp only [hi, ↓reduceDIte]; intro u hu; simp at hu
termination_by recs.length - i

private lemma scanCells3_snd_lt {P_0 : PosRot} {origV : List ℕ} {V E : ℕ → List ℕ}
    {recs : List (List ℕ)} {lim : ℕ}
    (h0 : ∀ r ∈ recs, r.getD 3 0 % 2 = 0 → r.getD 3 0 / 2 < lim)
    (i curZ : ℕ) (hcur : curZ < lim) :
    ∀ p ∈ scanCells3 P_0 origV V E recs i curZ, p.2 < lim := by
  unfold scanCells3
  by_cases hi : i < recs.length
  · simp only [hi, ↓reduceDIte]
    by_cases hodd : (recs.getD i []).getD 3 0 % 2 = 1
    · simp only [hodd, ↓reduceDIte]
      intro p hp
      have hgt := runEnd3_gt hi hodd
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hcur
      · exact scanCells3_snd_lt h0 (runEnd3 recs i) curZ hcur p hp'
    · simp only [hodd, ↓reduceDIte]
      have hri : recs.getD i [] ∈ recs := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact scanCells3_snd_lt h0 (i + 1) ((recs.getD i []).getD 3 0 / 2) (h0 _ hri (by wr_omega))
  · simp only [hi, ↓reduceDIte]; intro p hp; simp at hp
termination_by recs.length - i

/-! ## Section 1: `diskBuildTables` (builds `recs3Sorted`, `recs2Sorted`, `recs10Sorted`) -/

/-- Scratch + output space (in words) used by `diskBuildTables`. -/
def diskTablesSpace (nB m0 numC mB : ℕ) : ℕ :=
  3 * nB + 30 * m0 + 22 * numC + 10 * mB

/-- Unused scratch blocks produced by `diskBuildTables`, bundled into one opaque assertion. -/
def diskTablesScrAssn (scr nB m0 numC mB n3 n2 n10 : ℕ) : Assn :=
  let rp3 := scr + 10 * m0 + 4 * numC + nB
  let sRec2 := rp3 + 8 * m0 + 4 * numC
  let rp2 := sRec2 + 6 * m0 + 3 * numC + 3 * mB + nB
  let sRec10 := rp2 + 6 * m0 + 3 * numC + 3 * mB
  let rp10 := sRec10 + 4 * numC + 2 * mB + nB
  Assn.block scr (diskRecs3ScrSpace m0 numC nB) *
  Assn.block (rp3 + 4 * n3) (8 * m0 + 4 * numC - 4 * n3) *
  Assn.block sRec2 (diskRecs2Cap m0 numC mB + nB) *
  Assn.block (rp2 + 3 * n2) (diskRecs2Cap m0 numC mB - 3 * n2) *
  Assn.block sRec10 (diskRecs10Cap numC mB + nB) *
  Assn.block (rp10 + 2 * n10) (diskRecs10Cap numC mB - 2 * n10)

/-- Build the three sorted record tables (`rp3`, `rp2`, `rp10`) inside `scr`, writing
`[n3, n2, n10, rp3, rp2, rp10]` into `metaPtr..metaPtr+5` and returning
`scr + diskTablesSpace nB m0 numC mB`. -/
wram_def diskBuildTables (rec3P rec2P rec10P : ℕ)
    (p0Next, p0Orig, nB, m0, d0, isEven, omLen, cPtr, mB, no, nl, numC, embR, scr, metaPtr) {
  rp3 := scr + 10 * m0 + 4 * numC + nB
  sRec2 := rp3 + 8 * m0 + 4 * numC
  rp2 := sRec2 + 6 * m0 + 3 * numC + 3 * mB + nB
  sRec10 := rp2 + 6 * m0 + 3 * numC + 3 * mB
  rp10 := sRec10 + 4 * numC + 2 * mB + nB
  n3 := rec3P(p0Next, p0Orig, m0, d0, isEven, omLen, no, nl, numC, embR, nB, scr, rp3)
  n2 := rec2P(p0Orig, m0, cPtr, mB, no, nl, numC, embR, nB, sRec2, rp2)
  n10 := rec10P(cPtr, mB, no, nl, numC, embR, nB, sRec10, rp10)
  mem[metaPtr] := n3
  mem[metaPtr + 1] := n2
  mem[metaPtr + 2] := n10
  mem[metaPtr + 3] := rp3
  mem[metaPtr + 4] := rp2
  mem[metaPtr + 5] := rp10
  return rp10 + 4 * numC + 2 * mB
}

def diskBuildTablesSpec (w : ℕ) :
    Spec (PosRot × ℕ × Bool × ℕ × Graph × ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (P_0, d_0, isEven, omLen, C_B, numC, N, embR) args =>
    ⨆ (p0Next : ℕ) (p0Orig : ℕ) (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (scr : ℕ) (metaPtr : ℕ),
    ⌜args = [p0Next, p0Orig, P_0.n, P_0.m, d_0, isEven.toNat, omLen,
             cPtr, C_B.m, no, nl, numC, er, scr, metaPtr] ∧
      P_0.IsValid ∧ C_B.IsValid ∧ C_B.n = P_0.n ∧ 0 < P_0.n ∧ d_0 < 2 * P_0.m ∧
      (∀ c < numC, ∀ x ∈ N c, x < embR.length ∧ embR.getD x 0 < P_0.n) ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      cPtr + 2 + 2 * C_B.m < 2 ^ w ∧ omLen < 2 ^ w ∧
      scr + diskTablesSpace P_0.n P_0.m numC C_B.m + 4 < 2 ^ w ∧
      metaPtr + 6 < 2 ^ w ∧
      10 * P_0.m + 4 * numC + 4 * C_B.m + 2 * P_0.n + 8 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list cPtr C_B.encode * Assn.adj no nl numC N * Assn.list er embR *
    Assn.free scr (diskTablesSpace P_0.n P_0.m numC C_B.m) *
    Assn.free metaPtr 6
  post := fun (P_0, d_0, isEven, omLen, C_B, numC, N, embR) args v =>
    ⨆ (p0Next : ℕ) (p0Orig : ℕ) (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (scr : ℕ) (metaPtr : ℕ),
    let isOutArr := outerMarkPrefix P_0 d_0 isEven omLen
    let triRecs := triFaceRecsPrefix P_0 isOutArr (2 * P_0.m)
    let r3S := recs3Sorted P_0.n triRecs numC N embR
    let r2S := recs2Sorted P_0.n P_0 numC N embR C_B
    let r10S := recs10Sorted P_0.n numC N embR C_B
    let rp3 := scr + 10 * P_0.m + 4 * numC + P_0.n
    let sRec2 := rp3 + 8 * P_0.m + 4 * numC
    let rp2 := sRec2 + 6 * P_0.m + 3 * numC + 3 * C_B.m + P_0.n
    let sRec10 := rp2 + 6 * P_0.m + 3 * numC + 3 * C_B.m
    let rp10 := sRec10 + 4 * numC + 2 * C_B.m + P_0.n
    ⌜args = [p0Next, p0Orig, P_0.n, P_0.m, d_0, isEven.toNat, omLen,
             cPtr, C_B.m, no, nl, numC, er, scr, metaPtr] ∧
      v = scr + diskTablesSpace P_0.n P_0.m numC C_B.m ∧
      r3S.length ≤ 2 * P_0.m + numC ∧
      r2S.length ≤ 2 * P_0.m + numC + C_B.m ∧
      r10S.length ≤ 2 * numC + C_B.m⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list cPtr C_B.encode * Assn.adj no nl numC N * Assn.list er embR *
    diskTablesScrAssn scr P_0.n P_0.m numC C_B.m r3S.length r2S.length r10S.length *
    Assn.list rp3 r3S.flatten *
    Assn.list rp2 r2S.flatten *
    Assn.list rp10 r10S.flatten *
    Assn.list metaPtr [r3S.length, r2S.length, r10S.length, rp3, rp2, rp10]

set_option maxHeartbeats 400000 in
theorem diskBuildTables_meets {w : ℕ} {p : Program} {f rec3P rec2P rec10P : ℕ}
    (hproc : p.procs[f]? = some (diskBuildTables rec3P rec2P rec10P))
    (hrec3 : Meets w p rec3P ((diskBuildRecs3Spec w).withCost fun x _ =>
      1950 * x.1.m + 60 * x.2.2.2.1 + 900 * x.2.2.2.2.1 + 120 * x.1.n + 700))
    (hrec2 : Meets w p rec2P ((diskBuildRecs2Spec w).withCost fun x _ =>
      1050 * x.1.m + 600 * x.2.2.1 + 550 * x.2.1.m + 80 * x.1.n + 500))
    (hrec10 : Meets w p rec10P ((diskBuildRecs10Spec w).withCost fun x _ =>
      620 * x.2.1 + 310 * x.1.m + 50 * x.1.n + 400)) :
    Meets w p f ((diskBuildTablesSpec w).withCost fun x _ =>
      let (P_0, _, _, omLen, C_B, numC, _, _) := x
      3100 * P_0.m + 60 * omLen + 2200 * numC + 900 * C_B.m + 300 * P_0.n + 1800) := by
  sep_enter ⟨P_0, d_0, isEven, omLen, C_B, numC, N, embR⟩ with
    hP0 hCB hCBn hPn_pos hd0 hN hp0N hp0Og hcPtr homL hscr hmeta hcap hw6
  have hscr' : scr + (3 * P_0.n + 30 * P_0.m + 22 * numC + 10 * C_B.m) + 4 < 2 ^ w := hscr
  obtain ⟨rp3V, hrp3V⟩ : ∃ x, x = scr + 10 * P_0.m + 4 * numC + P_0.n := ⟨_, rfl⟩
  obtain ⟨sRec2V, hsRec2V⟩ : ∃ x, x = rp3V + 8 * P_0.m + 4 * numC := ⟨_, rfl⟩
  obtain ⟨rp2V, hrp2V⟩ : ∃ x, x = sRec2V + 6 * P_0.m + 3 * numC + 3 * C_B.m + P_0.n := ⟨_, rfl⟩
  obtain ⟨sRec10V, hsRec10V⟩ : ∃ x, x = rp2V + 6 * P_0.m + 3 * numC + 3 * C_B.m := ⟨_, rfl⟩
  obtain ⟨rp10V, hrp10V⟩ : ∃ x, x = sRec10V + 4 * numC + 2 * C_B.m + P_0.n := ⟨_, rfl⟩
  have hsp : Assn.free scr (diskTablesSpace P_0.n P_0.m numC C_B.m) =
      Assn.free scr (diskRecs3ScrSpace P_0.m numC P_0.n) *
      Assn.free rp3V (8 * P_0.m + 4 * numC) *
      Assn.free sRec2V (diskRecs2Cap P_0.m numC C_B.m + P_0.n) *
      Assn.free rp2V (diskRecs2Cap P_0.m numC C_B.m) *
      Assn.free sRec10V (diskRecs10Cap numC C_B.m + C_B.n) *
      Assn.free rp10V (diskRecs10Cap numC C_B.m) := by
    have h1 : diskTablesSpace P_0.n P_0.m numC C_B.m =
        diskRecs3ScrSpace P_0.m numC P_0.n +
        ((8 * P_0.m + 4 * numC) +
        ((diskRecs2Cap P_0.m numC C_B.m + P_0.n) +
        (diskRecs2Cap P_0.m numC C_B.m +
        ((diskRecs10Cap numC C_B.m + C_B.n) + diskRecs10Cap numC C_B.m)))) := by
      unfold diskTablesSpace diskRecs3ScrSpace diskRecs2Cap diskRecs10Cap; wr_linarith only [hCBn]
    rw [h1]; repeat rw [free_split_e]
    rw [show scr + diskRecs3ScrSpace P_0.m numC P_0.n = rp3V by unfold diskRecs3ScrSpace; wr_linarith only [hrp3V],
        show rp3V + (8 * P_0.m + 4 * numC) = sRec2V by wr_linarith only [hsRec2V],
        show sRec2V + (diskRecs2Cap P_0.m numC C_B.m + P_0.n) = rp2V by unfold diskRecs2Cap; wr_linarith only [hrp2V],
        show rp2V + diskRecs2Cap P_0.m numC C_B.m = sRec10V by unfold diskRecs2Cap; wr_linarith only [hsRec10V],
        show sRec10V + (diskRecs10Cap numC C_B.m + C_B.n) = rp10V by unfold diskRecs10Cap; wr_linarith only [hrp10V, hCBn]]
    simp only [mul_assoc]
  have hmeta_sp : Assn.free metaPtr 6 =
      (metaPtr ↦ 0) * (metaPtr + 1 ↦ 0) * (metaPtr + 2 ↦ 0) *
      (metaPtr + 3 ↦ 0) * (metaPtr + 4 ↦ 0) * (metaPtr + 5 ↦ 0) := by
    change Assn.list metaPtr [0, 0, 0, 0, 0, 0] = _
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl
  sep_apply hsp
  sep_apply hmeta_sp
  clear hsp hmeta_sp
  sep_step; have hrp3_eq : rp3 = rp3V := by wr_linarith only [hrp3, hrp3V]
  subst hrp3_eq; clear hrp3
  sep_step; have hsRec2_eq : sRec2 = sRec2V := by wr_linarith only [hsRec2, hsRec2V]
  subst hsRec2_eq; clear hsRec2
  sep_step; have hrp2_eq : rp2 = rp2V := by wr_linarith only [hrp2, hrp2V]
  subst hrp2_eq; clear hrp2
  sep_step; have hsRec10_eq : sRec10 = sRec10V := by wr_linarith only [hsRec10, hsRec10V]
  subst hsRec10_eq; clear hsRec10
  sep_step; have hrp10_eq : rp10 = rp10V := by wr_linarith only [hrp10, hrp10V]
  subst hrp10_eq; clear hrp10
  have h3_s : scr + diskRecs3ScrSpace P_0.m numC P_0.n + 4 < 2 ^ w := by
    unfold diskRecs3ScrSpace; wr_linarith only [hscr']
  have h3_d : rp3 + (8 * P_0.m + 4 * numC) + 4 < 2 ^ w := by wr_linarith only [hscr', hrp3V]
  sep_step from (P_0, d_0, isEven, omLen, numC, N, embR) -- n3 := rec3P
  clear h3_s h3_d
  have h2_s : sRec2 + (diskRecs2Cap P_0.m numC C_B.m + P_0.n) + 4 < 2 ^ w := by
    unfold diskRecs2Cap; wr_linarith only [hscr', hrp3V, hsRec2V]
  have h2_d : rp2 + diskRecs2Cap P_0.m numC C_B.m + 4 < 2 ^ w := by
    unfold diskRecs2Cap; wr_linarith only [hscr', hrp3V, hsRec2V, hrp2V]
  have h2_c : diskRecs2Cap P_0.m numC C_B.m + 4 < 2 ^ w := by
    unfold diskRecs2Cap; wr_linarith only [hcap]
  sep_step from (P_0, C_B, numC, N, embR) -- n2 := rec2P
  clear h2_s h2_d h2_c
  have hN_cb : ∀ c < numC, ∀ x ∈ N c, x < embR.length ∧ embR.getD x 0 < C_B.n := by
    rw [hCBn]; exact hN
  have h10_s : sRec10 + (diskRecs10Cap numC C_B.m + C_B.n) + 4 < 2 ^ w := by
    unfold diskRecs10Cap; wr_linarith only [hscr', hrp3V, hsRec2V, hrp2V, hsRec10V, hCBn]
  have h10_d : rp10 + diskRecs10Cap numC C_B.m + 4 < 2 ^ w := by
    unfold diskRecs10Cap; wr_linarith only [hscr', hrp3V, hsRec2V, hrp2V, hsRec10V, hrp10V]
  have h10_c : diskRecs10Cap numC C_B.m + 4 < 2 ^ w := by
    unfold diskRecs10Cap; wr_linarith only [hcap]
  sep_step from (C_B, numC, N, embR) with _ h10_le -- n10 := rec10P
  clear h10_s h10_d h10_c
  rw [hCBn] at h10_le
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- metaPtr[0..5]
  subst hn3; subst hn2
  sep_apply (show Assn.block sRec10 (diskRecs10Cap numC C_B.m + C_B.n) =
      Assn.block sRec10 (diskRecs10Cap numC C_B.m + P_0.n) by rw [hCBn])
  sep_apply (show Assn.list rp10 (recs10Sorted C_B.n numC N embR C_B).flatten =
      Assn.list rp10 (recs10Sorted P_0.n numC N embR C_B).flatten by rw [hCBn])
  sep_apply (show Assn.block (rp10 + 2 * (recs10Sorted C_B.n numC N embR C_B).length)
        (diskRecs10Cap numC C_B.m - 2 * (recs10Sorted C_B.n numC N embR C_B).length) =
      Assn.block (rp10 + 2 * (recs10Sorted P_0.n numC N embR C_B).length)
        (diskRecs10Cap numC C_B.m - 2 * (recs10Sorted P_0.n numC N embR C_B).length) by rw [hCBn])
  sep_apply (show (metaPtr + 2 ↦ (recs10Sorted C_B.n numC N embR C_B).length) =
      (metaPtr + 2 ↦ (recs10Sorted P_0.n numC N embR C_B).length) by rw [hCBn])
  dsimp only [diskBuildTablesSpec, Spec.withCost]
  generalize recs3Sorted P_0.n (triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven omLen) (2 * P_0.m)) numC N embR = r3S at *
  generalize recs2Sorted P_0.n P_0 numC N embR C_B = r2S at *
  generalize recs10Sorted P_0.n numC N embR C_B = r10S at *
  have hscr_pack :
      Assn.block scr (diskRecs3ScrSpace P_0.m numC P_0.n) *
      Assn.block (rp3 + 4 * r3S.length) (8 * P_0.m + 4 * numC - 4 * r3S.length) *
      Assn.block sRec2 (diskRecs2Cap P_0.m numC C_B.m + P_0.n) *
      Assn.block (rp2 + 3 * r2S.length) (diskRecs2Cap P_0.m numC C_B.m - 3 * r2S.length) *
      Assn.block sRec10 (diskRecs10Cap numC C_B.m + P_0.n) *
      Assn.block (rp10 + 2 * r10S.length) (diskRecs10Cap numC C_B.m - 2 * r10S.length) =
      diskTablesScrAssn scr P_0.n P_0.m numC C_B.m r3S.length r2S.length r10S.length := by
    unfold diskTablesScrAssn; dsimp only; rw [← hrp3V, ← hsRec2V, ← hrp2V, ← hsRec10V, ← hrp10V]
  sep_apply hscr_pack; clear hscr_pack
  have hmeta_merge :
      (metaPtr ↦ r3S.length) * (metaPtr + 1 ↦ r2S.length) * (metaPtr + 2 ↦ r10S.length) *
      (metaPtr + 3 ↦ rp3) * (metaPtr + 4 ↦ rp2) * (metaPtr + 5 ↦ rp10) =
      Assn.list metaPtr [r3S.length, r2S.length, r10S.length, rp3, rp2, rp10] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl
  sep_apply hmeta_merge; clear hmeta_merge
  subst hrp10V; subst hsRec10V; subst hrp2V; subst hsRec2V; subst hrp3V
  unfold diskTablesSpace at hscr
  sep_step -- return rp10 + 4 * numC + 2 * mB
  unfold diskTablesSpace; wr_omega

/-! ## Section 2: `diskBuildExpLists` (extracts `ds`, `ls`, and `parEnter`) -/

/-- Space (in words) used by `diskBuildExpLists`. -/
def diskExpListsSpace (nB m0 numC mB : ℕ) : ℕ :=
  nB + 4 * m0 + 3 * numC + 2 * mB

/-- Extract `ds` (`diskParDarts`), `ls` (`diskLoopDarts`), and `parEnter` into `dst`, writing
`[nC2, nC10, lsPtr, parEnt]` at `metaPtr..metaPtr+3` and returning
`dst + diskExpListsSpace nB m0 numC mB`. -/
wram_def diskBuildExpLists (ext2P bufP ext10P parEntP : ℕ)
    (p0Off, p0Rot, nB, m0, numC, mB, rp2, n2, rp10, n10, dst, metaPtr) {
  lsPtr := dst + 2 * m0 + numC + mB + nB
  parEnt := lsPtr + 2 * numC + mB
  nC2 := ext2P(rp2, n2, dst)
  x := bufP(p0Off, p0Rot, nB, dst + nC2)
  nC10 := ext10P(rp10, n10, p0Off, p0Rot, lsPtr)
  x := parEntP(dst, nC2 + nB, m0, parEnt)
  mem[metaPtr] := nC2
  mem[metaPtr + 1] := nC10
  mem[metaPtr + 2] := lsPtr
  mem[metaPtr + 3] := parEnt
  return parEnt + m0 + m0
}

def diskBuildExpListsSpec (w : ℕ) :
    Spec (PosRot × ℕ × ℕ × List (List ℕ) × List (List ℕ)) where
  pre := fun (P_0, numC, mB, r2, r10) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (rp2 : ℕ) (rp10 : ℕ) (dst : ℕ) (metaPtr : ℕ),
    ⌜args = [p0Off, p0Rot, P_0.n, P_0.m, numC, mB, rp2, r2.length, rp10, r10.length, dst, metaPtr] ∧
      P_0.IsValid ∧ 0 < 2 * P_0.m ∧
      Uniform 3 r2 ∧ Uniform 2 r10 ∧
      r2.length ≤ 2 * P_0.m + numC + mB ∧ r10.length ≤ 2 * numC + mB ∧
      (∀ r ∈ r2, r.getD 2 0 % 3 = 0 → r.getD 2 0 / 3 < 2 * P_0.m) ∧
      (∀ r ∈ r10, r.getD 0 0 < P_0.n) ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      rp2 + 3 * r2.length + 3 < 2 ^ w ∧ rp10 + 2 * r10.length + 2 < 2 ^ w ∧
      dst + diskExpListsSpace P_0.n P_0.m numC mB + 2 < 2 ^ w ∧
      metaPtr + 4 < 2 ^ w ∧
      6 * P_0.m + 2 * numC + 2 * mB + 2 * P_0.n + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list rp2 r2.flatten * Assn.list rp10 r10.flatten *
    Assn.free dst (diskExpListsSpace P_0.n P_0.m numC mB) *
    Assn.free metaPtr 4
  post := fun (P_0, numC, mB, r2, r10) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (rp2 : ℕ) (rp10 : ℕ) (dst : ℕ) (metaPtr : ℕ),
    let c2Ds := scanC2Darts r2 0 0
    let ds := c2Ds ++ (List.range P_0.n).map (bufDart P_0)
    let ls := (scanC10Anch r10 0).map (bufDart P_0)
    let lsPtr := dst + 2 * P_0.m + numC + mB + P_0.n
    let parEnt := lsPtr + 2 * numC + mB
    ⌜args = [p0Off, p0Rot, P_0.n, P_0.m, numC, mB, rp2, r2.length, rp10, r10.length, dst, metaPtr] ∧
      v = dst + diskExpListsSpace P_0.n P_0.m numC mB ∧
      c2Ds.length ≤ r2.length ∧ ls.length ≤ r10.length⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list rp2 r2.flatten * Assn.list rp10 r10.flatten *
    Assn.list dst ds *
    Assn.block (dst + ds.length) (2 * P_0.m + numC + mB + P_0.n - ds.length) *
    Assn.list lsPtr ls *
    Assn.block (lsPtr + ls.length) (2 * numC + mB - ls.length) *
    Assn.list parEnt ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.list metaPtr [c2Ds.length, ls.length, lsPtr, parEnt]

theorem diskBuildExpLists_meets {w : ℕ} {p : Program} {f ext2P bufP ext10P parEntP : ℕ}
    (hproc : p.procs[f]? = some (diskBuildExpLists ext2P bufP ext10P parEntP))
    (hext2 : Meets w p ext2P ((extractC2DartsSpec w).withCost fun recs _ => 330 * recs.length + 40))
    (hbuf : Meets w p bufP ((appendBufDartsSpec w).withCost fun P_0 _ => 70 * P_0.n + 30))
    (hext10 : Meets w p ext10P ((extractC10LoopsSpec w).withCost fun x _ => 280 * x.2.length + 40))
    (hparE : Meets w p parEntP ((computeParEnterSpec w).withCost fun x _ =>
      60 * x.1 + 70 * x.2.length + 50)) :
    Meets w p f ((diskBuildExpListsSpec w).withCost fun x _ =>
      let (P_0, numC, mB, _, _) := x
      900 * P_0.m + 1000 * numC + 700 * mB + 200 * P_0.n + 320) := by
  sep_enter ⟨P_0, numC, mB, r2, r10⟩ with
    hP0 hm0pos hU2 hU10 hr2le hr10le hr2d0 hr10k hp0O hp0R hrp2 hrp10 hdst hmeta hcap hw4
  have hdst' : dst + (P_0.n + 4 * P_0.m + 3 * numC + 2 * mB) + 2 < 2 ^ w := hdst
  obtain ⟨lsPtrV, hlsPtrV⟩ : ∃ x, x = dst + 2 * P_0.m + numC + mB + P_0.n := ⟨_, rfl⟩
  obtain ⟨parEntV, hparEntV⟩ : ∃ x, x = lsPtrV + 2 * numC + mB := ⟨_, rfl⟩
  have hsp : Assn.free dst (diskExpListsSpace P_0.n P_0.m numC mB) =
      Assn.free dst r2.length *
      Assn.free (dst + r2.length) (2 * P_0.m + numC + mB + P_0.n - r2.length) *
      Assn.free lsPtrV r10.length *
      Assn.free (lsPtrV + r10.length) (2 * numC + mB - r10.length) *
      Assn.free parEntV (2 * P_0.m) := by
    have h1 : diskExpListsSpace P_0.n P_0.m numC mB =
        r2.length + ((2 * P_0.m + numC + mB + P_0.n - r2.length) +
        (r10.length + ((2 * numC + mB - r10.length) + 2 * P_0.m))) := by
      unfold diskExpListsSpace; wr_omega
    rw [h1]; repeat rw [free_split_e]
    rw [show dst + r2.length + (2 * P_0.m + numC + mB + P_0.n - r2.length) = lsPtrV by wr_omega,
        show lsPtrV + r10.length + (2 * numC + mB - r10.length) = parEntV by wr_omega]
    simp only [mul_assoc]
  have hmeta_sp : Assn.free metaPtr 4 =
      (metaPtr ↦ 0) * (metaPtr + 1 ↦ 0) * (metaPtr + 2 ↦ 0) * (metaPtr + 3 ↦ 0) := by
    change Assn.list metaPtr [0, 0, 0, 0] = _
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl
  sep_apply hsp
  sep_apply hmeta_sp
  clear hsp hmeta_sp
  sep_step; have hls_eq : lsPtr = lsPtrV := by wr_linarith only [hlsPtr, hlsPtrV]
  subst hls_eq; clear hlsPtr
  sep_step; have hpe_eq : parEnt = parEntV := by wr_linarith only [hparEnt, hparEntV]
  subst hpe_eq; clear hparEnt
  sep_step from r2 -- nC2 := ext2P
  wr_set c2Ds := scanC2Darts r2 0 0
  have hds_re :
      Assn.free (dst + c2Ds.length) (r2.length - c2Ds.length) *
      Assn.free (dst + r2.length) (2 * P_0.m + numC + mB + P_0.n - r2.length) =
      Assn.free (dst + c2Ds.length) P_0.n *
      Assn.free (dst + c2Ds.length + P_0.n) (2 * P_0.m + numC + mB - c2Ds.length) := by
    have ha : dst + c2Ds.length + (r2.length - c2Ds.length) = dst + r2.length := by wr_omega
    rw [← ha, ← free_split_e,
      show r2.length - c2Ds.length + (2 * P_0.m + numC + mB + P_0.n - r2.length) =
        P_0.n + (2 * P_0.m + numC + mB - c2Ds.length) by wr_omega, free_split_e]
  sep_apply hds_re; clear hds_re
  sep_step from P_0 -- x := bufP
  wr_set ds := c2Ds ++ (List.range P_0.n).map (bufDart P_0)
  have hds_len : ds.length = c2Ds.length + P_0.n := by simp [ds]
  sep_apply (Assn.list_append dst c2Ds ((List.range P_0.n).map (bufDart P_0))).symm
  sep_step from (P_0, r10) -- nC10 := ext10P
  wr_set ls := (scanC10Anch r10 0).map (bufDart P_0)
  have hls_re :
      Assn.free (lsPtr + ls.length) (r10.length - ls.length) *
      Assn.free (lsPtr + r10.length) (2 * numC + mB - r10.length) =
      Assn.free (lsPtr + ls.length) (2 * numC + mB - ls.length) := by
    have ha : lsPtr + ls.length + (r10.length - ls.length) = lsPtr + r10.length := by wr_omega
    rw [← ha, ← free_split_e,
      show r10.length - ls.length + (2 * numC + mB - r10.length) = 2 * numC + mB - ls.length by wr_omega]
  sep_apply hls_re; clear hls_re
  have hds_lt : ∀ d ∈ ds, d < 2 * P_0.m := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact scanC2Darts_lt hr2d0 0 0 hm0pos d h1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      exact bufDart_lt_two_m hP0 (List.mem_range.mp hu)
  sep_step from (P_0.m, ds) -- x := parEntP
  sep_step; sep_step; sep_step; sep_step -- metaPtr[0..3]
  have hmeta_merge :
      (metaPtr ↦ c2Ds.length) * (metaPtr + 1 ↦ ls.length) *
      (metaPtr + 2 ↦ lsPtr) * (metaPtr + 3 ↦ parEnt) =
      Assn.list metaPtr [c2Ds.length, ls.length, lsPtr, parEnt] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl
  sep_apply hmeta_merge; clear hmeta_merge
  sep_apply (Assn.free_le_block (dst + c2Ds.length + P_0.n) (2 * P_0.m + numC + mB - c2Ds.length))
  sep_apply (show Assn.block (dst + c2Ds.length + P_0.n) (2 * P_0.m + numC + mB - c2Ds.length) =
      Assn.block (dst + ds.length) (2 * P_0.m + numC + mB + P_0.n - ds.length) by
    rw [hds_len, show dst + c2Ds.length + P_0.n = dst + (c2Ds.length + P_0.n) by wr_omega,
      show 2 * P_0.m + numC + mB - c2Ds.length = 2 * P_0.m + numC + mB + P_0.n - (c2Ds.length + P_0.n) by wr_omega])
  sep_apply (Assn.free_le_block (lsPtr + ls.length) (2 * numC + mB - ls.length))
  subst parEnt; subst lsPtr
  unfold diskExpListsSpace at hdst
  sep_step -- return parEnt + m0 + m0
  unfold diskExpListsSpace; wr_omega

/-! ## Section 3: `diskPlanEmit` (connects to `diskGroupPlan_valid` and `diskGroupPlan_encode_length_le`) -/

/-- Upper bound on `diskExpandSpace` in terms of `(nB, m0, numC, mB)`. -/
def diskExpMaxSpace (nB m0 numC mB : ℕ) : ℕ :=
  15 * nB + 42 * m0 + 36 * numC + 25 * mB + 4

/-- Stage-1 space (in words) used by `diskPlanStage1` (`11 + tables + expLists`). -/
def diskStage1Space (nB m0 numC mB : ℕ) : ℕ :=
  11 + diskTablesSpace nB m0 numC mB + diskExpListsSpace nB m0 numC mB

/-- Total scratch space (in words) used by `diskPlanEmit`. -/
def diskPlanScrSpace (nB m0 numC mB : ℕ) : ℕ :=
  diskStage1Space nB m0 numC mB + diskExpMaxSpace nB m0 numC mB

/-- Output buffer capacity (in words) required by `diskPlanEmit` (`160 * n + 70 * m + 10`). -/
def diskOutCap (n m : ℕ) : ℕ :=
  160 * n + 70 * m + 10

/-- Bundled tables + sorted record arrays from `diskBuildTables`. -/
def diskStage1TabsAssn (tabScr nB m0 numC mB : ℕ)
    (r3S r2S r10S : List (List ℕ)) : Assn :=
  let rp3 := tabScr + 10 * m0 + 4 * numC + nB
  let rp2 := rp3 + 8 * m0 + 4 * numC + 6 * m0 + 3 * numC + 3 * mB + nB
  let rp10 := rp2 + 6 * m0 + 3 * numC + 3 * mB + 4 * numC + 2 * mB + nB
  diskTablesScrAssn tabScr nB m0 numC mB r3S.length r2S.length r10S.length *
  Assn.list rp3 r3S.flatten *
  Assn.list rp2 r2S.flatten *
  Assn.list rp10 r10S.flatten

/-- Bundled expansion lists (`ds`, `ls`, `parEntL`) + tail blocks from `diskBuildExpLists`. -/
def diskStage1ListsAssn (dsPtr nB m0 numC mB : ℕ) (ds ls parEntL : List ℕ) : Assn :=
  let lsPtr := dsPtr + 2 * m0 + numC + mB + nB
  let parEnt := lsPtr + 2 * numC + mB
  Assn.list dsPtr ds *
  Assn.block (dsPtr + ds.length) (2 * m0 + numC + mB + nB - ds.length) *
  Assn.list lsPtr ls *
  Assn.block (lsPtr + ls.length) (2 * numC + mB - ls.length) *
  Assn.list parEnt parEntL

/-- Bundled heap output of `diskPlanStage1` inside `[scr, scr + diskStage1Space nB m0 numC mB)`. -/
def diskStage1OutAssn (scr nB m0 numC mB : ℕ)
    (r3S r2S r10S : List (List ℕ)) (c2Ds ds ls parEntL : List ℕ) : Assn :=
  let tabScr := scr + 11
  let rp3 := tabScr + 10 * m0 + 4 * numC + nB
  let rp2 := rp3 + 8 * m0 + 4 * numC + 6 * m0 + 3 * numC + 3 * mB + nB
  let rp10 := rp2 + 6 * m0 + 3 * numC + 3 * mB + 4 * numC + 2 * mB + nB
  let dsPtr := tabScr + diskTablesSpace nB m0 numC mB
  let lsPtr := dsPtr + 2 * m0 + numC + mB + nB
  let parEnt := lsPtr + 2 * numC + mB
  Assn.list scr [r3S.length, r2S.length, r10S.length, rp3, rp2, rp10,
                 c2Ds.length, ls.length, lsPtr, parEnt, dsPtr] *
  diskStage1TabsAssn tabScr nB m0 numC mB r3S r2S r10S *
  diskStage1ListsAssn dsPtr nB m0 numC mB ds ls parEntL

/-- Stage 1 of `diskPlanEmit`: run `diskBuildTables` and `diskBuildExpLists`, storing the 11-word
metadata header at `scr..scr+10` and returning `sExp = scr + diskStage1Space nB m0 numC mB`. -/
wram_def diskPlanStage1 (tablesP listsP : ℕ)
    (p0Off, p0Rot, p0Next, p0Orig, nB, m0, d0, isEven, omLen, cPtr, mB, no, nl, numC, embR, scr) {
  tabScr := scr + 11
  dsPtr := tablesP(p0Next, p0Orig, nB, m0, d0, isEven, omLen,
                   cPtr, mB, no, nl, numC, embR, tabScr, scr)
  n2 := mem[scr + 1]
  n10 := mem[scr + 2]
  rp2 := mem[scr + 4]
  rp10 := mem[scr + 5]
  sExp := listsP(p0Off, p0Rot, nB, m0, numC, mB, rp2, n2, rp10, n10, dsPtr, scr + 6)
  mem[scr + 10] := dsPtr
  return sExp
}

def diskPlanStage1Spec (w : ℕ) :
    Spec (PosRot × ℕ × Bool × ℕ × Graph × ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (P_0, d_0, isEven, omLen, C_B, numC, N, embR) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ)
      (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (scr : ℕ),
    let r2S := recs2Sorted P_0.n P_0 numC N embR C_B
    let r10S := recs10Sorted P_0.n numC N embR C_B
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, P_0.n, P_0.m, d_0, isEven.toNat, omLen,
             cPtr, C_B.m, no, nl, numC, er, scr] ∧
      P_0.IsValid ∧ C_B.IsValid ∧ C_B.n = P_0.n ∧ 0 < P_0.n ∧ d_0 < 2 * P_0.m ∧
      (∀ c < numC, ∀ x ∈ N c, x < embR.length ∧ embR.getD x 0 < P_0.n) ∧
      Uniform 3 r2S ∧ Uniform 2 r10S ∧
      (∀ r ∈ r2S, r.getD 2 0 % 3 = 0 → r.getD 2 0 / 3 < 2 * P_0.m) ∧
      (∀ r ∈ r10S, r.getD 0 0 < P_0.n) ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      cPtr + 2 + 2 * C_B.m < 2 ^ w ∧ omLen < 2 ^ w ∧
      scr + diskStage1Space P_0.n P_0.m numC C_B.m + 4 < 2 ^ w ∧
      10 * P_0.m + 4 * numC + 4 * C_B.m + 2 * P_0.n + 8 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list cPtr C_B.encode * Assn.adj no nl numC N * Assn.list er embR *
    Assn.free scr (diskStage1Space P_0.n P_0.m numC C_B.m)
  post := fun (P_0, d_0, isEven, omLen, C_B, numC, N, embR) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ)
      (cPtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ) (scr : ℕ),
    let triRecs := triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven omLen) (2 * P_0.m)
    let r3S := recs3Sorted P_0.n triRecs numC N embR
    let r2S := recs2Sorted P_0.n P_0 numC N embR C_B
    let r10S := recs10Sorted P_0.n numC N embR C_B
    let c2Ds := scanC2Darts r2S 0 0
    let ds := c2Ds ++ (List.range P_0.n).map (bufDart P_0)
    let ls := (scanC10Anch r10S 0).map (bufDart P_0)
    let parEntL := (List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, P_0.n, P_0.m, d_0, isEven.toNat, omLen,
             cPtr, C_B.m, no, nl, numC, er, scr] ∧
      v = scr + diskStage1Space P_0.n P_0.m numC C_B.m ∧
      r3S.length ≤ 2 * P_0.m + numC ∧
      r2S.length ≤ 2 * P_0.m + numC + C_B.m ∧
      r10S.length ≤ 2 * numC + C_B.m ∧
      c2Ds.length ≤ r2S.length ∧ ls.length ≤ r10S.length⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list cPtr C_B.encode * Assn.adj no nl numC N * Assn.list er embR *
    diskStage1OutAssn scr P_0.n P_0.m numC C_B.m r3S r2S r10S c2Ds ds ls parEntL

/-- Stage 2 of `diskPlanEmit`: load table/list pointers from `scr..scr+10`, run `diskExpandAndMap`
and `diskEmitAllCells`, collapse all scratch into `Assn.block`, and return `outEnd`. -/
wram_def diskPlanStage2 (expMapP emitCellsP : ℕ)
    (p0Off, p0Rot, p0Next, p0Orig, nB, m0, d0, isEven, origV, origE, vO, vL, eO, eL, scr, sExp, outPtr) {
  n3 := mem[scr]
  n2 := mem[scr + 1]
  n10 := mem[scr + 2]
  rp3 := mem[scr + 3]
  rp2 := mem[scr + 4]
  rp10 := mem[scr + 5]
  nC2 := mem[scr + 6]
  nC10 := mem[scr + 7]
  lsPtr := mem[scr + 8]
  parEnt := mem[scr + 9]
  dsPtr := mem[scr + 10]
  dsLen := nC2 + nB
  cntPtr := expMapP(p0Off, p0Rot, p0Next, nB, m0, d0, isEven, origV,
                    dsPtr, dsLen, lsPtr, nC10, parEnt, sExp, outPtr)
  outEnd := emitCellsP(p0Next, p0Orig, m0, m0 + dsLen, origV, origE, parEnt,
                       vO, vL, eO, eL, rp3, n3, rp2, n2, rp10, n10, nC2, nC10, cntPtr)
  return outEnd
}

/-- Pure mathematical invariants passed into `diskPlanStage2`, bundled into a single opaque `Prop`
so `sep_step` does not scan nested `scanCells` terms on every register/memory step. -/
structure DiskStage2Pure (P_0 P_fin : PosRot) (origV origE : List ℕ) (d_0 : ℕ) (isEven : Bool)
    (numC mB : ℕ) (V E : ℕ → List ℕ) (r3S r2S r10S : List (List ℕ))
    (c2Ds ds ls parEntL : List ℕ) (R : Rendition) (outCap : ℕ) : Prop where
  hP0 : P_0.IsValid
  hPfin : P_fin.IsValid
  hP0n : P_0.n = origV.length
  hPfinn : P_fin.n = origV.length
  hPfinm : P_fin.m = P_0.m + ds.length + ls.length
  hrot_fin : ∀ u < P_0.n, P_fin.rot.getD u [] = (P_0.rot.getD u []).flatMap (dartExpList P_0.m ds ls)
  hd0 : d_0 < 2 * P_0.m
  hds_lt : ∀ d ∈ ds, d < 2 * P_0.m
  hls_lt : ∀ d ∈ ls, d < 2 * P_0.m
  hdsLen : ds.length = c2Ds.length + P_0.n
  hr3_le : r3S.length ≤ 2 * P_0.m + numC
  hr2_le : r2S.length ≤ 2 * P_0.m + numC + mB
  hr10_le : r10S.length ≤ 2 * numC + mB
  hc2_le : c2Ds.length ≤ r2S.length
  hl_le : ls.length ≤ r10S.length
  hr3U : Uniform 4 r3S
  hr2U : Uniform 3 r2S
  hr10U : Uniform 2 r10S
  hr3_odd : ∀ r ∈ r3S, r.getD 3 0 % 2 = 1 → r.getD 3 0 / 2 < numC
  hr3_even : ∀ r ∈ r3S, r.getD 3 0 % 2 = 0 → r.getD 3 0 / 2 < 2 * P_0.m
  hr2_keys : ∀ r ∈ r2S, r.getD 0 0 < origV.length ∧ r.getD 1 0 < origV.length
  hr2_1 : ∀ r ∈ r2S, r.getD 2 0 % 3 = 1 → r.getD 2 0 / 3 < numC
  hr2_2 : ∀ r ∈ r2S, r.getD 2 0 % 3 = 2 → r.getD 2 0 / 3 < origE.length
  hr10_keys : ∀ r ∈ r10S, r.getD 0 0 < origV.length
  hr10_01 : ∀ r ∈ r10S, r.getD 1 0 % 3 = 0 ∨ r.getD 1 0 % 3 = 1 → r.getD 1 0 / 3 < numC
  hr10_2 : ∀ r ∈ r10S, r.getD 1 0 % 3 = 2 → r.getD 1 0 / 3 < origE.length
  hparEntL : parEntL = (List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)
  hnm : P_fin.toNodeMap (fun u => if u < origV.length then some (origV.getD u 0) else none) = R.map
  houter : (if isEven then 2 * PosRot.parEnter P_0.m ds d_0
            else 2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d_0)) + 1) = R.outer
  hcells : ((scanCells3 P_0 origV V E r3S 0 0).map fun p => { p.1 with face := 2 * parEntL.getD p.2 0 }) ++
      ((scanCells2 origV origE V E r2S 0 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }) ++
      ((scanCells10 origV origE V E r10S 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + ds.length + p.2) + 2 }) =
        R.cells
  hR_cen : R.center = 0
  hnc2 : c2Ds.length = ((scanCells2 origV origE V E r2S 0 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }).length
  hnc10 : ls.length = ((scanCells10 origV origE V E r10S 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + ds.length + p.2) + 2 }).length
  hR_len_le : R.encode.length ≤ outCap

def diskPlanStage2Spec (w : ℕ) :
    Spec (PosRot × PosRot × List ℕ × List ℕ × ℕ × Bool × ℕ × ℕ ×
          (ℕ → List ℕ) × (ℕ → List ℕ) ×
          List (List ℕ) × List (List ℕ) × List (List ℕ) ×
          List ℕ × List ℕ × List ℕ × List ℕ × Rendition × ℕ) where
  pre := fun (P_0, P_fin, origV, origE, d_0, isEven, numC, mB, V, E,
              r3S, r2S, r10S, c2Ds, ds, ls, parEntL, R, outCap) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ)
      (ovPtr : ℕ) (oePtr : ℕ) (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ)
      (scr : ℕ) (outPtr : ℕ),
    let sExp := scr + diskStage1Space P_0.n P_0.m numC mB
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, P_0.n, P_0.m, d_0, isEven.toNat,
             ovPtr, oePtr, vO, vL, eO, eL, scr, sExp, outPtr] ∧
      DiskStage2Pure P_0 P_fin origV origE d_0 isEven numC mB V E r3S r2S r10S c2Ds ds ls parEntL R outCap ∧
      (∀ x ∈ origV, x + 1 < 2 ^ w) ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      ovPtr + origV.length < 2 ^ w ∧ oePtr + origE.length < 2 ^ w ∧
      vO + numC + 1 < 2 ^ w ∧ vL + start V numC < 2 ^ w ∧
      eO + numC + 1 < 2 ^ w ∧ eL + start E numC < 2 ^ w ∧
      scr + diskPlanScrSpace P_0.n P_0.m numC mB + 4 < 2 ^ w ∧
      outPtr + outCap + 4 < 2 ^ w ∧ outCap + 4 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E *
    diskStage1OutAssn scr P_0.n P_0.m numC mB r3S r2S r10S c2Ds ds ls parEntL *
    Assn.free sExp (diskExpMaxSpace P_0.n P_0.m numC mB) *
    Assn.free outPtr outCap
  post := fun (P_0, _P_fin, origV, origE, d_0, isEven, numC, mB, V, E,
               _r3S, _r2S, _r10S, _c2Ds, _ds, _ls, _parEntL, R, outCap) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ)
      (ovPtr : ℕ) (oePtr : ℕ) (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ)
      (scr : ℕ) (outPtr : ℕ),
    let sExp := scr + diskStage1Space P_0.n P_0.m numC mB
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, P_0.n, P_0.m, d_0, isEven.toNat,
             ovPtr, oePtr, vO, vL, eO, eL, scr, sExp, outPtr] ∧
      v = outPtr + R.encode.length⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E *
    Assn.block scr (diskPlanScrSpace P_0.n P_0.m numC mB) *
    Assn.list outPtr R.encode *
    Assn.free (outPtr + R.encode.length) (outCap - R.encode.length)

/-- Run `diskPlanStage1` and `diskPlanStage2`, collapsing all scratch into `Assn.block` and
returning `outPtr + R.encode.length`. -/
wram_def diskPlanEmit (stage1P stage2P : ℕ)
    (p0Off, p0Rot, p0Next, p0Orig, nB, m0, d0, isEven, omLen,
     cPtr, mB, origV, origE, no, nl, numC, embR, vO, vL, eO, eL, scr, outPtr) {
  sExp := stage1P(p0Off, p0Rot, p0Next, p0Orig, nB, m0, d0, isEven, omLen,
                  cPtr, mB, no, nl, numC, embR, scr)
  outEnd := stage2P(p0Off, p0Rot, p0Next, p0Orig, nB, m0, d0, isEven,
                    origV, origE, vO, vL, eO, eL, scr, sExp, outPtr)
  return outEnd
}

def diskPlanEmitSpec (w : ℕ) :
    Spec (Society × Finset ℕ × List ℕ × ℕ × List ℕ × (ℕ → List ℕ) ×
          List ℕ × List ℕ × List ℕ × Graph × PosRot × ℕ × Bool) where
  pre := fun (S, B, M_B, numC, L, N, origV, origE, embR, C_B, P_0, d_0, isEven) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ)
      (cPtr : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ)
      (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (scr : ℕ) (outPtr : ℕ),
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, P_0.n, P_0.m, d_0, isEven.toNat, S.sites.length,
             cPtr, C_B.m, ovPtr, oePtr, no, nl, numC, er, vO, vL, eO, eL, scr, outPtr] ∧
      S.IsValid ∧ 4 ≤ S.sites.length ∧
      IsLinkedBag S.graph S.sites.toFinset B 4 ∧
      M_B.length = S.graph.n ∧ Wram.markSet M_B = (B : Set ℕ) ∧
      Wram.IsCompOff S.graph (B : Set ℕ) numC L N ∧
      origV = Wram.subOrigV S.graph.n (fun v => decide (M_B.getD v 0 ≠ 0)) ∧
      origE = Wram.subOrigE S.graph (fun e => decide (M_B.getD e.1 0 ≠ 0 ∧ M_B.getD e.2 0 ≠ 0)) ∧
      C_B = Wram.inducedGraph S.graph M_B ∧
      embR = embRListStep origV S.graph.n origV.length ∧
      P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.toMap.eulerChar = 2 ∧
      P_0.n = origV.length ∧ P_0.m ≤ S.graph.m + 5 * S.graph.n ∧
      (∀ e < P_0.m,
        (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
        ((S.graph.torso B).Adj (origV.getD (P_0.ends.getD e (0, 0)).1 0)
                               (origV.getD (P_0.ends.getD e (0, 0)).2 0) ∨
          ConsecutiveOnSites S.sites (origV.getD (P_0.ends.getD e (0, 0)).1 0)
                                     (origV.getD (P_0.ends.getD e (0, 0)).2 0))) ∧
      (∀ e₁ < P_0.m, ∀ e₂ < P_0.m,
        s((P_0.ends.getD e₁ (0, 0)).1, (P_0.ends.getD e₁ (0, 0)).2) =
        s((P_0.ends.getD e₂ (0, 0)).1, (P_0.ends.getD e₂ (0, 0)).2) → e₁ = e₂) ∧
      (∀ u < origV.length, ∀ v < origV.length,
        ((S.graph.torso B).Adj (origV.getD u 0) (origV.getD v 0) ∨
          ConsecutiveOnSites S.sites (origV.getD u 0) (origV.getD v 0)) →
        ∃ d < 2 * P_0.m, P_0.origin d = u ∧ P_0.target d = v) ∧
      (∃ hd0 : d_0 < 2 * P_0.m,
        let f_out0 : Fin P_0.toMap.F :=
          if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out0 = S.sites.length ∧
        ∀ i : Fin S.sites.length,
          origV.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out0).1 / 2)) 0 = S.sites[i]) ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      cPtr + 2 + 2 * C_B.m < 2 ^ w ∧ ovPtr + origV.length < 2 ^ w ∧ oePtr + origE.length < 2 ^ w ∧
      vO + numC + 1 < 2 ^ w ∧ vL + start V numC < 2 ^ w ∧
      eO + numC + 1 < 2 ^ w ∧ eL + start E numC < 2 ^ w ∧
      scr + diskPlanScrSpace P_0.n P_0.m numC C_B.m + 4 < 2 ^ w ∧
      outPtr + diskOutCap S.graph.n S.graph.m + 4 < 2 ^ w ∧
      diskOutCap S.graph.n S.graph.m + 4 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list cPtr C_B.encode * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E *
    Assn.free scr (diskPlanScrSpace P_0.n P_0.m numC C_B.m) *
    Assn.free outPtr (diskOutCap S.graph.n S.graph.m)
  post := fun (S, B, _M_B, numC, L, N, origV, origE, embR, C_B, P_0, d_0, isEven) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ)
      (cPtr : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ)
      (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (scr : ℕ) (outPtr : ℕ) (R : Rendition),
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, P_0.n, P_0.m, d_0, isEven.toNat, S.sites.length,
             cPtr, C_B.m, ovPtr, oePtr, no, nl, numC, er, vO, vL, eO, eL, scr, outPtr] ∧
      v = outPtr + R.encode.length ∧
      R.encode.length ≤ diskOutCap S.graph.n S.graph.m ∧
      DiskSuppliedResult S B (some R)⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list cPtr C_B.encode * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E *
    Assn.block scr (diskPlanScrSpace P_0.n P_0.m numC C_B.m) *
    Assn.list outPtr R.encode *
    Assn.free v (diskOutCap S.graph.n S.graph.m - R.encode.length)

private structure DiskPlanEmitPure (S : Society) (B : Finset ℕ) (M_B : List ℕ) (numC : ℕ)
    (L : List ℕ) (N : ℕ → List ℕ) (origV origE embR : List ℕ) (C_B : Graph) (P_0 : PosRot)
    (d_0 : ℕ) (isEven : Bool) : Prop where
  hCB_val : C_B.IsValid
  hCB_n : C_B.n = P_0.n
  hCB_m_le : C_B.m ≤ S.graph.m
  horigE_len : origE.length = C_B.m
  horigV_le : origV.length ≤ S.graph.n
  hnumC_le : numC ≤ S.graph.n
  hom_le : S.sites.length ≤ S.graph.n
  hPn_pos : 0 < P_0.n
  hN_ok : ∀ c < numC, ∀ x ∈ N c, x < embR.length ∧ embR.getD x 0 < P_0.n
  hR_val :
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let triRecs := triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)
    let plan := diskGroupPlan origV.length P_0 origV origE embR numC N V E C_B triRecs
    let R := diskOutputRendition origV.length (fun u => origV.getD u 0) P_0 plan isEven d_0
    DiskSuppliedResult S B (some R)
  hR_len_le :
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let triRecs := triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)
    let plan := diskGroupPlan origV.length P_0 origV origE embR numC N V E C_B triRecs
    let R := diskOutputRendition origV.length (fun u => origV.getD u 0) P_0 plan isEven d_0
    R.encode.length ≤ diskOutCap S.graph.n S.graph.m
  hPfin_val :
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let triRecs := triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)
    let plan := diskGroupPlan origV.length P_0 origV origE embR numC N V E C_B triRecs
    (diskFinalRot P_0 origV.length plan).IsValid
  hPfin_n :
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let triRecs := triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)
    let plan := diskGroupPlan origV.length P_0 origV origE embR numC N V E C_B triRecs
    (diskFinalRot P_0 origV.length plan).n = origV.length
  hPfin_m :
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let triRecs := triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)
    let plan := diskGroupPlan origV.length P_0 origV origE embR numC N V E C_B triRecs
    let ds := scanC2Darts (recs2Sorted P_0.n P_0 numC N embR C_B) 0 0 ++ (List.range P_0.n).map (bufDart P_0)
    let ls := (scanC10Anch (recs10Sorted P_0.n numC N embR C_B) 0).map (bufDart P_0)
    (diskFinalRot P_0 origV.length plan).m = P_0.m + ds.length + ls.length
  hPfin_rot :
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let triRecs := triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)
    let plan := diskGroupPlan origV.length P_0 origV origE embR numC N V E C_B triRecs
    let ds := scanC2Darts (recs2Sorted P_0.n P_0 numC N embR C_B) 0 0 ++ (List.range P_0.n).map (bufDart P_0)
    let ls := (scanC10Anch (recs10Sorted P_0.n numC N embR C_B) 0).map (bufDart P_0)
    ∀ u < P_0.n, (diskFinalRot P_0 origV.length plan).rot.getD u [] =
      (P_0.rot.getD u []).flatMap (dartExpList P_0.m ds ls)
  hds_eq :
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let triRecs := triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)
    let plan := diskGroupPlan origV.length P_0 origV origE embR numC N V E C_B triRecs
    scanC2Darts (recs2Sorted P_0.n P_0 numC N embR C_B) 0 0 ++ (List.range P_0.n).map (bufDart P_0) =
      diskParDarts P_0 origV.length plan
  hds_lt :
    ∀ d ∈ scanC2Darts (recs2Sorted P_0.n P_0 numC N embR C_B) 0 0 ++ (List.range P_0.n).map (bufDart P_0),
      d < 2 * P_0.m
  hls_lt :
    ∀ d ∈ (scanC10Anch (recs10Sorted P_0.n numC N embR C_B) 0).map (bufDart P_0), d < 2 * P_0.m
  hr3_U : Uniform 4 (recs3Sorted P_0.n (triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)) numC N embR)
  hr2_U : Uniform 3 (recs2Sorted P_0.n P_0 numC N embR C_B)
  hr10_U : Uniform 2 (recs10Sorted P_0.n numC N embR C_B)
  hr3_odd : ∀ r ∈ recs3Sorted P_0.n (triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)) numC N embR,
    r.getD 3 0 % 2 = 1 → r.getD 3 0 / 2 < numC
  hr3_even : ∀ r ∈ recs3Sorted P_0.n (triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)) numC N embR,
    r.getD 3 0 % 2 = 0 → r.getD 3 0 / 2 < 2 * P_0.m
  hr2_d0 : ∀ r ∈ recs2Sorted P_0.n P_0 numC N embR C_B, r.getD 2 0 % 3 = 0 → r.getD 2 0 / 3 < 2 * P_0.m
  hr2_keys : ∀ r ∈ recs2Sorted P_0.n P_0 numC N embR C_B, r.getD 0 0 < origV.length ∧ r.getD 1 0 < origV.length
  hr2_1 : ∀ r ∈ recs2Sorted P_0.n P_0 numC N embR C_B, r.getD 2 0 % 3 = 1 → r.getD 2 0 / 3 < numC
  hr2_2 : ∀ r ∈ recs2Sorted P_0.n P_0 numC N embR C_B, r.getD 2 0 % 3 = 2 → r.getD 2 0 / 3 < origE.length
  hr10_keys : ∀ r ∈ recs10Sorted P_0.n numC N embR C_B, r.getD 0 0 < origV.length
  hr10_01 : ∀ r ∈ recs10Sorted P_0.n numC N embR C_B, r.getD 1 0 % 3 = 0 ∨ r.getD 1 0 % 3 = 1 → r.getD 1 0 / 3 < numC
  hr10_2 : ∀ r ∈ recs10Sorted P_0.n numC N embR C_B, r.getD 1 0 % 3 = 2 → r.getD 1 0 / 3 < origE.length
  hcells_eq :
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let triRecs := triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)
    let r3S := recs3Sorted P_0.n triRecs numC N embR
    let r2S := recs2Sorted P_0.n P_0 numC N embR C_B
    let r10S := recs10Sorted P_0.n numC N embR C_B
    let ds := scanC2Darts r2S 0 0 ++ (List.range P_0.n).map (bufDart P_0)
    let parEntL := (List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)
    let plan := diskGroupPlan origV.length P_0 origV origE embR numC N V E C_B triRecs
    let R := diskOutputRendition origV.length (fun u => origV.getD u 0) P_0 plan isEven d_0
    ((scanCells3 P_0 origV V E r3S 0 0).map fun p => { p.1 with face := 2 * parEntL.getD p.2 0 }) ++
    ((scanCells2 origV origE V E r2S 0 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }) ++
    ((scanCells10 origV origE V E r10S 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + ds.length + p.2) + 2 }) =
    R.cells

private theorem mkDiskPlanEmitPure {S : Society} {B : Finset ℕ} {M_B : List ℕ} {numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} {origV origE embR : List ℕ} {C_B : Graph} {P_0 : PosRot}
    {d_0 : ℕ} {isEven : Bool}
    (hS : S.IsValid) (hΩ4 : 4 ≤ S.sites.length) (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    (hMB_len : M_B.length = S.graph.n) (hMB_set : Wram.markSet M_B = (B : Set ℕ))
    (hComp : Wram.IsCompOff S.graph (B : Set ℕ) numC L N)
    (horigV : origV = Wram.subOrigV S.graph.n (fun v => decide (M_B.getD v 0 ≠ 0)))
    (horigE : origE = Wram.subOrigE S.graph (fun e => decide (M_B.getD e.1 0 ≠ 0 ∧ M_B.getD e.2 0 ≠ 0)))
    (hCB : C_B = Wram.inducedGraph S.graph M_B)
    (hembR : embR = embRListStep origV S.graph.n origV.length)
    (hP0 : P_0.IsValid) (hCl0 : P_0.toMap.IsClosed) (hχ0 : P_0.toMap.eulerChar = 2)
    (hP0_n : P_0.n = origV.length) (hP0_m : P_0.m ≤ S.graph.m + 5 * S.graph.n)
    (hP0_edge : ∀ e < P_0.m,
      (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
      ((S.graph.torso B).Adj (origV.getD (P_0.ends.getD e (0, 0)).1 0)
                             (origV.getD (P_0.ends.getD e (0, 0)).2 0) ∨
        ConsecutiveOnSites S.sites (origV.getD (P_0.ends.getD e (0, 0)).1 0)
                                   (origV.getD (P_0.ends.getD e (0, 0)).2 0)))
    (hP0_simple : ∀ e₁ < P_0.m, ∀ e₂ < P_0.m,
      s((P_0.ends.getD e₁ (0, 0)).1, (P_0.ends.getD e₁ (0, 0)).2) =
      s((P_0.ends.getD e₂ (0, 0)).1, (P_0.ends.getD e₂ (0, 0)).2) → e₁ = e₂)
    (hP0_complete : ∀ u < origV.length, ∀ v < origV.length,
      ((S.graph.torso B).Adj (origV.getD u 0) (origV.getD v 0) ∨
        ConsecutiveOnSites S.sites (origV.getD u 0) (origV.getD v 0)) →
      ∃ d < 2 * P_0.m, P_0.origin d = u ∧ P_0.target d = v)
    (hd0 : d_0 < 2 * P_0.m)
    (hf_out0 :
      let f_out0 : Fin P_0.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_out0 = S.sites.length ∧
      ∀ i : Fin S.sites.length,
        origV.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out0).1 / 2)) 0 = S.sites[i]) :
    DiskPlanEmitPure S B M_B numC L N origV origE embR C_B P_0 d_0 isEven := by
  have hCB_val : C_B.IsValid := hCB ▸ Wram.inducedGraph_isValid hS.1 M_B
  have hCB_n : C_B.n = P_0.n := by rw [hCB, hP0_n, horigV]; rfl
  have hCB_m_le : C_B.m ≤ S.graph.m := by
    rw [hCB, Wram.inducedGraph, Wram.subGraph_m]; exact Wram.subOrigE_length_le S.graph _
  have horigE_len : origE.length = C_B.m := by rw [hCB, horigE, Wram.inducedGraph, Wram.subGraph_m]; rfl
  have horigV_le : origV.length ≤ S.graph.n := horigV ▸ Wram.subOrigV_length_le S.graph.n _
  have hnumC_le : numC ≤ S.graph.n := hComp.2.1
  have hom_le : S.sites.length ≤ S.graph.n := by
    have := Finset.card_le_card (show S.sites.toFinset ⊆ Finset.range S.graph.n from
      fun v hv => Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv)))
    rw [List.toFinset_card_of_nodup hS.2.1, Finset.card_range] at this; exact this
  have hctx := mkDiskGroupSetup hS hΩ4 hB hMB_len hMB_set hComp horigV horigE hCB hembR
    hP0 hCl0 hχ0 hP0_n hP0_edge hP0_simple hP0_complete hd0 hf_out0
  have hPn_pos : 0 < P_0.n := by
    have hv0 : S.sites[0]'(by wr_omega) ∈ B := hB.1 (List.mem_toFinset.mpr (List.getElem_mem (by wr_omega)))
    have := (hctx.hvOld_vNew _ hv0).1; wr_omega
  have hN_ok : ∀ c < numC, ∀ x ∈ N c, x < embR.length ∧ embR.getD x 0 < P_0.n := fun c hc x hx => by
    have hxB : x ∈ B := hctx.hNc_sub_B c hc x hx
    have hlt : x < S.graph.n := Finset.mem_range.mp (hB.2.1 hxB)
    have her_len : embR.length = S.graph.n := by rw [hembR]; exact length_embRListStep ..
    refine ⟨her_len ▸ hlt, ?_⟩
    rw [hctx.hembR_eq x hxB, hP0_n]; exact (hctx.hvOld_vNew x hxB).1
  wr_set V := pieceVerts L S.graph.n numC
  wr_set E := pieceEdgeIds S.graph L numC
  wr_set isOutArr := outerMarkPrefix P_0 d_0 isEven S.sites.length
  wr_set triRecs := triFaceRecsPrefix P_0 isOutArr (2 * P_0.m)
  wr_set plan := diskGroupPlan origV.length P_0 origV origE embR numC N V E C_B triRecs
  wr_set r3S := recs3Sorted P_0.n triRecs numC N embR
  wr_set r2S := recs2Sorted P_0.n P_0 numC N embR C_B
  wr_set r10S := recs10Sorted P_0.n numC N embR C_B
  wr_set ds := scanC2Darts r2S 0 0 ++ (List.range P_0.n).map (bufDart P_0)
  wr_set ls := (scanC10Anch r10S 0).map (bufDart P_0)
  have hds_eq : ds = diskParDarts P_0 origV.length plan := by
    simp only [ds, diskParDarts, plan, diskGroupPlan, r2S, hP0_n]
    rw [scanC2Darts_eq_map_snd]
  have hls_eq : ls = diskLoopDarts P_0 plan := by
    simp only [ls, diskLoopDarts, plan, diskGroupPlan, r10S, hP0_n]
    rw [scanC10Anch_eq_map_snd, List.map_map]; rfl
  have htri_even : ∀ r ∈ triRecs, r.getD 3 0 % 2 = 0 := by
    intro r hr
    simp only [triRecs, triFaceRecsPrefix, List.mem_filterMap, List.mem_range] at hr
    obtain ⟨z, _, hsome⟩ := hr; split_ifs at hsome; injection hsome with hr_eq
    rw [← hr_eq]
    have h3l := length_sort3 (P_0.origin z) (P_0.origin (evenFaceNext P_0 z))
      (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 z)))
    rw [List.getD_append_right _ _ _ _ (by wr_omega), h3l, Nat.sub_self, List.getD_cons_zero]; wr_omega
  have hr3_perm : r3S.Perm (recs3Raw triRecs numC N embR) := by
    have : r3S = recs3Sorted origV.length triRecs numC N embR := by simp only [r3S, hP0_n]
    rw [this]; exact hctx.hrecs3_perm
  have hr2_perm : r2S.Perm (recs2Raw P_0 numC N embR C_B) := by
    have : r2S = recs2Sorted origV.length P_0 numC N embR C_B := by simp only [r2S, hP0_n]
    rw [this]; exact hctx.hrecs2_perm
  have hr10_perm : r10S.Perm (recs10Raw numC N embR C_B) := by
    have : r10S = recs10Sorted origV.length numC N embR C_B := by simp only [r10S, hP0_n]
    rw [this]; exact hctx.hrecs10_perm
  have hr2_d0 : ∀ r ∈ r2S, r.getD 2 0 % 3 = 0 → r.getD 2 0 / 3 < 2 * P_0.m := by
    intro r hr hmod
    rcases List.mem_append.mp (hr2_perm.mem_iff.mp hr) with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨d, hd, hsome⟩ := h1; split_ifs at hsome
        · simp only [List.mem_singleton] at hsome; subst hsome
          simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega
        · simp only [List.not_mem_nil] at hsome
      · simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
        obtain ⟨c, _, hsome⟩ := h2
        split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
        · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at hmod; wr_omega
        · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at hmod; wr_omega
    · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, _, hsome⟩ := h3
      split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
      · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at hmod; wr_omega
      · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at hmod; wr_omega
  have hc2_lt : ∀ p ∈ plan.cells2, p.2 < 2 * P_0.m := by
    intro p hp
    have hmem : p.2 ∈ scanC2Darts r2S 0 0 := by
      rw [scanC2Darts_eq_map_snd (origV := origV) (origE := origE) (V := V) (E := E)]
      exact List.mem_map.mpr ⟨p, by simpa [plan, diskGroupPlan, r2S, hP0_n] using hp, rfl⟩
    exact scanC2Darts_lt hr2_d0 0 0 (by wr_omega) p.2 hmem
  have hr10_keys : ∀ r ∈ r10S, r.getD 0 0 < origV.length :=
    fun r hr => hctx.hrecs10_keys r (hr10_perm.mem_iff.mp hr)
  have hc10_lt : ∀ p ∈ plan.cells10, p.2 < origV.length := by
    intro p hp
    have hmem : p.2 ∈ scanC10Anch r10S 0 := by
      rw [scanC10Anch_eq_map_snd (origV := origV) (origE := origE) (V := V) (E := E)]
      exact List.mem_map.mpr ⟨p, by simpa [plan, diskGroupPlan, r10S, hP0_n] using hp, rfl⟩
    exact scanC10Anch_lt hr10_keys 0 p.2 hmem
  have hR_val : DiskSuppliedResult S B (some (diskOutputRendition origV.length (fun u => origV.getD u 0) P_0 plan isEven d_0)) :=
    diskGroupPlan_valid hS hΩ4 hB hMB_len hMB_set hComp horigV horigE hCB hembR
      hP0 hCl0 hχ0 hP0_n hP0_edge hP0_simple hP0_complete hd0 hf_out0
  have hR_len_le : (diskOutputRendition origV.length (fun u => origV.getD u 0) P_0 plan isEven d_0).encode.length ≤
      diskOutCap S.graph.n S.graph.m :=
    diskGroupPlan_encode_length_le hP0 hCl0 hP0_n (fun e he => (hP0_edge e he).1)
      horigV_le hnumC_le hCB_m_le hP0_m (hP0_n ▸ hr3_perm) (hP0_n ▸ hr2_perm) (hP0_n ▸ hr10_perm)
      htri_even hc2_lt hc10_lt
  have hfin := diskFinalRot_basic hP0 hCl0 hP0_n (fun e he => (hP0_edge e he).1) hc2_lt hc10_lt
  obtain ⟨hPfin_val, _, _, hPfin_n, hPfin_m, _, hPfin_rot⟩ := hfin
  have hds_lt : ∀ d ∈ ds, d < 2 * P_0.m := by
    rw [hds_eq]; intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1; exact hc2_lt p hp
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2; exact bufDart_lt_two_m hP0 (hP0_n ▸ List.mem_range.mp hu)
  have hls_lt : ∀ d ∈ ls, d < 2 * P_0.m := by
    rw [hls_eq]; intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact bufDart_lt_two_m hP0 (hP0_n ▸ hc10_lt p hp)
  have hr3_U : Uniform 4 r3S := fun r hr => by
    rcases List.mem_append.mp (hr3_perm.mem_iff.mp hr) with h1 | h2
    · exact triFaceRecsPrefix_uniform P_0 isOutArr (2 * P_0.m) r h1
    · exact uniform_comp3RecsPrefix N embR numC r h2
  have hr2_U : Uniform 3 r2S := fun r hr => by
    rcases List.mem_append.mp (hr2_perm.mem_iff.mp hr) with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact uniform_dart2RecsPrefix P_0 (2 * P_0.m) r h1
      · exact uniform_comp2RecsPrefix N embR numC r h2
    · exact uniform_edge2RecsPrefix C_B C_B.m r h3
  have hr10_U : Uniform 2 r10S := fun r hr => by
    rcases List.mem_append.mp (hr10_perm.mem_iff.mp hr) with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact uniform_comp0RecsPrefix N numC r h1
      · exact uniform_comp1RecsPrefix N embR numC r h2
    · exact uniform_loop1RecsPrefix C_B C_B.m r h3
  have hr3_odd : ∀ r ∈ r3S, r.getD 3 0 % 2 = 1 → r.getD 3 0 / 2 < numC := fun r hr hmod => by
    rcases List.mem_append.mp (hr3_perm.mem_iff.mp hr) with h1 | h2
    · exact absurd (htri_even r h1) (by wr_omega)
    · simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨c, hc, hsome⟩ := h2; split_ifs at hsome
      · simp only [List.mem_singleton] at hsome; subst hsome
        have h3l := length_sort3 (embR.getD ((N c).getD 0 0) 0)
          (embR.getD ((N c).getD 1 0) 0) (embR.getD ((N c).getD 2 0) 0)
        rw [List.getD_append_right _ _ _ _ (by wr_omega), h3l, Nat.sub_self, List.getD_cons_zero]; wr_omega
      · simp only [List.not_mem_nil] at hsome
  have hr3_even : ∀ r ∈ r3S, r.getD 3 0 % 2 = 0 → r.getD 3 0 / 2 < 2 * P_0.m := fun r hr hmod => by
    rcases List.mem_append.mp (hr3_perm.mem_iff.mp hr) with h1 | h2
    · simp only [triRecs, triFaceRecsPrefix, List.mem_filterMap, List.mem_range] at h1
      obtain ⟨z, hz, hsome⟩ := h1; split_ifs at hsome; injection hsome with hr_eq
      rw [← hr_eq]
      have h3l := length_sort3 (P_0.origin z) (P_0.origin (evenFaceNext P_0 z))
        (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 z)))
      rw [List.getD_append_right _ _ _ _ (by wr_omega), h3l, Nat.sub_self, List.getD_cons_zero]; wr_omega
    · simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨c, _, hsome⟩ := h2; split_ifs at hsome
      · simp only [List.mem_singleton] at hsome; subst hsome
        have h3l := length_sort3 (embR.getD ((N c).getD 0 0) 0)
          (embR.getD ((N c).getD 1 0) 0) (embR.getD ((N c).getD 2 0) 0)
        rw [List.getD_append_right _ _ _ _ (by wr_omega), h3l, Nat.sub_self, List.getD_cons_zero] at hmod; wr_omega
      · simp only [List.not_mem_nil] at hsome
  have hr2_keys : ∀ r ∈ r2S, r.getD 0 0 < origV.length ∧ r.getD 1 0 < origV.length := by
    intro r hr
    rcases List.mem_append.mp (hr2_perm.mem_iff.mp hr) with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨d, hd, hsome⟩ := h1; split_ifs at hsome
        · simp only [List.mem_singleton] at hsome; subst hsome
          exact ⟨hP0_n ▸ P_0.origin_lt hP0 hd, hP0_n ▸ P_0.origin_lt hP0 (twin_lt hd)⟩
        · simp only [List.not_mem_nil] at hsome
      · simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
        obtain ⟨c, hc, hsome⟩ := h2; split_ifs at hsome with hl2 hba
        · simp only [List.mem_singleton] at hsome; subst hsome
          have h0 := (hN_ok c hc ((N c).getD 0 0) (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)).2
          have h1 := (hN_ok c hc ((N c).getD 1 0) (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)).2
          exact ⟨hP0_n ▸ h1, hP0_n ▸ h0⟩
        · simp only [List.mem_singleton] at hsome; subst hsome
          have h0 := (hN_ok c hc ((N c).getD 0 0) (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)).2
          have h1 := (hN_ok c hc ((N c).getD 1 0) (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)).2
          exact ⟨hP0_n ▸ h0, hP0_n ▸ h1⟩
        · simp only [List.not_mem_nil] at hsome
    · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, hj, hsome⟩ := h3
      have hje := hCB_val _ (List.getElem_mem hj)
      rw [← List.getD_eq_getElem _ (0, 0) hj, hCB_n, hP0_n] at hje
      split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
      · subst hsome; exact ⟨hje.2, hje.1⟩
      · subst hsome; exact ⟨hje.1, hje.2⟩
  have hr2_1 : ∀ r ∈ r2S, r.getD 2 0 % 3 = 1 → r.getD 2 0 / 3 < numC := fun r hr hmod => by
    rcases List.mem_append.mp (hr2_perm.mem_iff.mp hr) with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨d, _, hsome⟩ := h1; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
        subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at hmod; wr_omega
      · simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
        obtain ⟨c, hc, hsome⟩ := h2; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
        · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega
        · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega
    · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, _, hsome⟩ := h3; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
      · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at hmod; wr_omega
      · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at hmod; wr_omega
  have hr2_2 : ∀ r ∈ r2S, r.getD 2 0 % 3 = 2 → r.getD 2 0 / 3 < origE.length := fun r hr hmod => by
    rcases List.mem_append.mp (hr2_perm.mem_iff.mp hr) with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨d, _, hsome⟩ := h1; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
        subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at hmod; wr_omega
      · simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
        obtain ⟨c, _, hsome⟩ := h2; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
        · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at hmod; wr_omega
        · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at hmod; wr_omega
    · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, hj, hsome⟩ := h3; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
      · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega
      · subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega
  have hr10_01 : ∀ r ∈ r10S, r.getD 1 0 % 3 = 0 ∨ r.getD 1 0 % 3 = 1 → r.getD 1 0 / 3 < numC := fun r hr h01 => by
    rcases List.mem_append.mp (hr10_perm.mem_iff.mp hr) with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨c, hc, hsome⟩ := h1; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
        subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega
      · simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at h2
        obtain ⟨c, hc, hsome⟩ := h2; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
        subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega
    · simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, _, hsome⟩ := h3; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
      subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at h01; wr_omega
  have hr10_2 : ∀ r ∈ r10S, r.getD 1 0 % 3 = 2 → r.getD 1 0 / 3 < origE.length := fun r hr h2 => by
    rcases List.mem_append.mp (hr10_perm.mem_iff.mp hr) with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2'
      · simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨c, _, hsome⟩ := h1; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
        subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at h2; wr_omega
      · simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at h2'
        obtain ⟨c, _, hsome⟩ := h2'; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
        subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ] at h2; wr_omega
    · simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, hj, hsome⟩ := h3; split_ifs at hsome <;> simp only [List.mem_singleton, List.not_mem_nil] at hsome
      subst hsome; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega
  have hcells_eq :
      let parEntL := (List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)
      ((scanCells3 P_0 origV V E r3S 0 0).map fun p => { p.1 with face := 2 * parEntL.getD p.2 0 }) ++
      ((scanCells2 origV origE V E r2S 0 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }) ++
      ((scanCells10 origV origE V E r10S 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + ds.length + p.2) + 2 }) =
      (diskOutputRendition origV.length (fun u => origV.getD u 0) P_0 plan isEven d_0).cells := by
    intro parEntL
    have hc3_eq :
        (scanCells3 P_0 origV V E r3S 0 0).map (fun p => { p.1 with face := 2 * parEntL.getD p.2 0 }) =
        plan.cells3.map (fun p => { p.1 with face := 2 * PosRot.parEnter P_0.m ds p.2 }) := by
      have hsc_eq : scanCells3 P_0 origV V E r3S 0 0 = plan.cells3 := by
        simp only [plan, diskGroupPlan, r3S, hP0_n]
      rw [hsc_eq]
      refine List.map_congr_left fun p hp => ?_
      have hp_lt : p.2 < 2 * P_0.m := scanCells3_snd_lt hr3_even 0 0 (by wr_omega) p (hsc_eq ▸ hp)
      have hgd : parEntL.getD p.2 0 = PosRot.parEnter P_0.m ds p.2 := by
        rw [List.getD_eq_getElem _ _ (by simp [parEntL, hp_lt])]; simp [parEntL]
      rw [hgd]
    have hc2_eq :
        (scanCells2 origV origE V E r2S 0 0).zipIdx.map (fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }) =
        plan.cells2.zipIdx.map (fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }) := by
      simp only [plan, diskGroupPlan, r2S, hP0_n]
    have hc10_eq :
        (scanCells10 origV origE V E r10S 0).zipIdx.map (fun p => { p.1.1 with face := 4 * (P_0.m + ds.length + p.2) + 2 }) =
        plan.cells10.zipIdx.map (fun p => { p.1.1 with face := 4 * (P_0.m + (diskParDarts P_0 origV.length plan).length + p.2) + 2 }) := by
      rw [← hds_eq]; simp only [plan, diskGroupPlan, r10S, hP0_n]
    rw [hc3_eq, hc2_eq, hc10_eq]; simp [diskOutputRendition, diskOutputCells, hds_eq]
  exact ⟨hCB_val, hCB_n, hCB_m_le, horigE_len, horigV_le, hnumC_le, hom_le, hPn_pos, hN_ok,
    hR_val, hR_len_le, hPfin_val, hPfin_n, by dsimp only; rw [hPfin_m, ← hds_eq, ← hls_eq],
    fun u hu => by
      rw [hPfin_rot u (hP0_n ▸ hu), ← hds_eq, ← hls_eq]
      congr 1,
    hds_eq, hds_lt, hls_lt, hr3_U, hr2_U, hr10_U, hr3_odd, hr3_even, hr2_d0, hr2_keys,
    hr2_1, hr2_2, hr10_keys, hr10_01, hr10_2, hcells_eq⟩

theorem diskPlanStage1_meets {w : ℕ} {p : Program} {f tablesP listsP : ℕ}
    (hproc : p.procs[f]? = some (diskPlanStage1 tablesP listsP))
    (htab : Meets w p tablesP ((diskBuildTablesSpec w).withCost fun x _ =>
      let (P_0, _, _, omLen, C_B, numC, _, _) := x
      3100 * P_0.m + 60 * omLen + 2200 * numC + 900 * C_B.m + 300 * P_0.n + 1800))
    (hlist : Meets w p listsP ((diskBuildExpListsSpec w).withCost fun x _ =>
      let (P_0, numC, mB, _, _) := x
      900 * P_0.m + 1000 * numC + 700 * mB + 200 * P_0.n + 320)) :
    Meets w p f ((diskPlanStage1Spec w).withCost fun x _ =>
      let (P_0, _, _, omLen, C_B, numC, _, _) := x
      4000 * P_0.m + 60 * omLen + 3200 * numC + 1600 * C_B.m + 500 * P_0.n + 2200) := by
  sep_enter ⟨P_0, d_0, isEven, omLen, C_B, numC, N, embR⟩ with
    hP0 hCB hCBn hPn_pos hd0 hN hr2U hr10U hr2_d0 hr10_k
    hp0O hp0R hp0N hp0Og hcPtr hom hscr hcap hw6
  obtain ⟨tabScrV, htabScrV⟩ : ∃ x, x = scr + 11 := ⟨_, rfl⟩
  obtain ⟨dsPtrV, hdsPtrV⟩ : ∃ x, x = tabScrV + diskTablesSpace P_0.n P_0.m numC C_B.m := ⟨_, rfl⟩
  obtain ⟨sExpV, hsExpV⟩ : ∃ x, x = dsPtrV + diskExpListsSpace P_0.n P_0.m numC C_B.m := ⟨_, rfl⟩
  have hscr' : scr + (11 + (3 * P_0.n + 30 * P_0.m + 22 * numC + 10 * C_B.m) +
      (P_0.n + 4 * P_0.m + 3 * numC + 2 * C_B.m)) + 4 < 2 ^ w := hscr
  have hscr_sp : Assn.free scr (diskStage1Space P_0.n P_0.m numC C_B.m) =
      Assn.free scr 6 * Assn.free (scr + 6) 4 * (scr + 10 ↦ 0) *
      Assn.free tabScrV (diskTablesSpace P_0.n P_0.m numC C_B.m) *
      Assn.free dsPtrV (diskExpListsSpace P_0.n P_0.m numC C_B.m) := by
    have h1 : diskStage1Space P_0.n P_0.m numC C_B.m =
        6 + (4 + (1 + (diskTablesSpace P_0.n P_0.m numC C_B.m +
        diskExpListsSpace P_0.n P_0.m numC C_B.m))) := by
      unfold diskStage1Space; ring
    rw [h1]; repeat rw [free_split_e]
    rw [show Assn.free (scr + 6 + 4) 1 = (scr + 10 ↦ 0) by
          change Assn.list (scr + 6 + 4) [0] = _
          simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc],
        show scr + 6 + 4 + 1 = tabScrV by wr_linarith only [htabScrV],
        show tabScrV + diskTablesSpace P_0.n P_0.m numC C_B.m = dsPtrV by wr_linarith only [hdsPtrV]]
    simp only [mul_assoc]
  sep_apply hscr_sp; clear hscr_sp
  have htab_scr : (scr + 11) + diskTablesSpace P_0.n P_0.m numC C_B.m + 4 < 2 ^ w := by
    unfold diskTablesSpace; wr_linarith only [hscr']
  sep_step -- tabScr := scr + 11
  sep_apply (congrArg (fun a => Assn.free a (diskTablesSpace P_0.n P_0.m numC C_B.m)) htabScrV)
  sep_step from (P_0, d_0, isEven, omLen, C_B, numC, N, embR) with hr3_le hr2_le hr10_le
  have hdsP_eq : dsPtr = dsPtrV := by wr_linarith only [hdsPtr, htabScrV, hdsPtrV]
  subst hdsP_eq; clear hdsPtr htab_scr hCB hCBn hPn_pos hN
  obtain ⟨r3S, hr3S_eq⟩ : ∃ x, x = recs3Sorted P_0.n (triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven omLen) (2 * P_0.m)) numC N embR := ⟨_, rfl⟩
  obtain ⟨r2S, hr2S_eq⟩ : ∃ x, x = recs2Sorted P_0.n P_0 numC N embR C_B := ⟨_, rfl⟩
  obtain ⟨r10S, hr10S_eq⟩ : ∃ x, x = recs10Sorted P_0.n numC N embR C_B := ⟨_, rfl⟩
  rw [← hr3S_eq] at hr3_le ⊢
  rw [← hr2S_eq] at hr2_le hr2U hr2_d0 ⊢
  rw [← hr10S_eq] at hr10_le hr10U hr10_k ⊢
  obtain ⟨rp3V, hrp3V⟩ : ∃ x, x = tabScrV + 10 * P_0.m + 4 * numC + P_0.n := ⟨_, rfl⟩
  obtain ⟨rp2V, hrp2V⟩ : ∃ x, x = rp3V + 8 * P_0.m + 4 * numC + 6 * P_0.m + 3 * numC + 3 * C_B.m + P_0.n := ⟨_, rfl⟩
  obtain ⟨rp10V, hrp10V⟩ : ∃ x, x = rp2V + 6 * P_0.m + 3 * numC + 3 * C_B.m + 4 * numC + 2 * C_B.m + P_0.n := ⟨_, rfl⟩
  rw [← htabScrV, ← hrp3V, ← hrp2V, ← hrp10V]
  sep_step; subst hn2
  sep_step; subst hn10
  sep_step; subst hrp2
  sep_step; subst hrp10
  have hlst_dst : dsPtr + diskExpListsSpace P_0.n P_0.m numC C_B.m + 2 < 2 ^ w := by
    unfold diskTablesSpace at hdsPtrV; unfold diskExpListsSpace; wr_linarith only [hscr', htabScrV, hdsPtrV]
  have hlst_cap : 6 * P_0.m + 2 * numC + 2 * C_B.m + 2 * P_0.n + 4 < 2 ^ w := by
    wr_linarith only [hcap]
  have hrp2_w : rp2 + 3 * r2S.length + 3 < 2 ^ w := by
    wr_linarith only [hscr', htabScrV, hrp3V, hrp2V, hr2_le]
  have hrp10_w : rp10 + 2 * r10S.length + 2 < 2 ^ w := by
    wr_linarith only [hscr', htabScrV, hrp3V, hrp2V, hrp10V, hr10_le]
  sep_step from (P_0, numC, C_B.m, r2S, r10S) with hc2_le hl_le
  clear hlst_dst hlst_cap hrp2_w hrp10_w hr2U hr10U hr2_d0 hr10_k
  have hsExp_eq : sExp = sExpV := by wr_linarith only [hsExp, hsExpV]
  subst hsExp_eq; clear hsExp
  obtain ⟨c2Ds, hc2Ds_eq⟩ : ∃ x, x = scanC2Darts r2S 0 0 := ⟨_, rfl⟩
  obtain ⟨ds, hds_def⟩ : ∃ x, x = c2Ds ++ (List.range P_0.n).map (bufDart P_0) := ⟨_, rfl⟩
  obtain ⟨ls, hls_def⟩ : ∃ x, x = (scanC10Anch r10S 0).map (bufDart P_0) := ⟨_, rfl⟩
  obtain ⟨parEntL, hparEntL_eq⟩ : ∃ x, x = (List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds) := ⟨_, rfl⟩
  rw [← hc2Ds_eq] at hc2_le ⊢
  rw [← hds_def]
  rw [← hls_def] at hl_le ⊢
  obtain ⟨lsPtrV, hlsPtrV⟩ : ∃ x, x = dsPtr + 2 * P_0.m + numC + C_B.m + P_0.n := ⟨_, rfl⟩
  obtain ⟨parEntV, hparEntV⟩ : ∃ x, x = lsPtrV + 2 * numC + C_B.m := ⟨_, rfl⟩
  rw [← hlsPtrV, ← hparEntV, ← hparEntL_eq]
  sep_step -- mem[scr + 10] := dsPtr
  have hmeta11 :
      Assn.list scr [r3S.length, r2S.length, r10S.length, rp3V, rp2, rp10] *
      Assn.list (scr + 6) [c2Ds.length, ls.length, lsPtrV, parEntV] *
      (scr + 10 ↦ dsPtr) =
      Assn.list scr [r3S.length, r2S.length, r10S.length, rp3V, rp2, rp10,
                     c2Ds.length, ls.length, lsPtrV, parEntV, dsPtr] := by
    have h1 : Assn.list scr [r3S.length, r2S.length, r10S.length, rp3V, rp2, rp10] *
        Assn.list (scr + 6) [c2Ds.length, ls.length, lsPtrV, parEntV] =
        Assn.list scr [r3S.length, r2S.length, r10S.length, rp3V, rp2, rp10,
                       c2Ds.length, ls.length, lsPtrV, parEntV] := by
      rw [show [r3S.length, r2S.length, r10S.length, rp3V, rp2, rp10,
                c2Ds.length, ls.length, lsPtrV, parEntV] =
          [r3S.length, r2S.length, r10S.length, rp3V, rp2, rp10] ++
          [c2Ds.length, ls.length, lsPtrV, parEntV] from rfl, Assn.list_append]; rfl
    rw [h1]
    rw [show [r3S.length, r2S.length, r10S.length, rp3V, rp2, rp10,
              c2Ds.length, ls.length, lsPtrV, parEntV, dsPtr] =
        [r3S.length, r2S.length, r10S.length, rp3V, rp2, rp10,
         c2Ds.length, ls.length, lsPtrV, parEntV] ++ [dsPtr] from rfl, Assn.list_append]
    simp only [Assn.list_cons, Assn.list_nil, mul_one]; rfl
  sep_apply hmeta11; clear hmeta11
  have hpack :
      Assn.list scr [r3S.length, r2S.length, r10S.length, rp3V, rp2, rp10,
                     c2Ds.length, ls.length, lsPtrV, parEntV, dsPtr] *
      diskTablesScrAssn tabScrV P_0.n P_0.m numC C_B.m r3S.length r2S.length r10S.length *
      Assn.list rp3V r3S.flatten * Assn.list rp2 r2S.flatten * Assn.list rp10 r10S.flatten *
      Assn.list dsPtr ds * Assn.block (dsPtr + ds.length) (2 * P_0.m + numC + C_B.m + P_0.n - ds.length) *
      Assn.list lsPtrV ls * Assn.block (lsPtrV + ls.length) (2 * numC + C_B.m - ls.length) *
      Assn.list parEntV parEntL =
      diskStage1OutAssn scr P_0.n P_0.m numC C_B.m r3S r2S r10S c2Ds ds ls parEntL := by
    unfold diskStage1OutAssn diskStage1TabsAssn diskStage1ListsAssn; dsimp only
    rw [← htabScrV, ← hrp3V, ← hrp2V, ← hrp10V, ← hdsPtrV, ← hlsPtrV, ← hparEntV]
    ac_rfl
  have hdsLen_eq : c2Ds.length + P_0.n = ds.length := by rw [hds_def]; simp
  sep_apply (show Assn.block (dsPtr + (c2Ds.length + P_0.n)) (2 * P_0.m + numC + C_B.m + P_0.n - (c2Ds.length + P_0.n)) =
      Assn.block (dsPtr + ds.length) (2 * P_0.m + numC + C_B.m + P_0.n - ds.length) by rw [hdsLen_eq])
  sep_apply hpack; clear hpack
  have hsExp_final : sExp = scr + diskStage1Space P_0.n P_0.m numC C_B.m := by
    unfold diskStage1Space; wr_linarith only [htabScrV, hdsPtrV, hsExpV]
  sep_step -- return sExp

private lemma collapse_planEmit_scratch
    {scr tabScrV rp3V rp2V rp10V dsPtrV lsPtrV parEntV sExpV : ℕ}
    {nB m0 numC mB n3 n2 n10 nC2 nC10 dsLen lsLen : ℕ}
    {r3F r2F r10F ds ls parEntL : List ℕ}
    (hr3F : r3F.length = 4 * n3) (hr2F : r2F.length = 3 * n2) (hr10F : r10F.length = 2 * n10)
    (hdsL : ds.length = dsLen) (hlsL : ls.length = lsLen) (hpeL : parEntL.length = 2 * m0)
    (hn3_le : 4 * n3 ≤ 8 * m0 + 4 * numC)
    (hn2_le : 3 * n2 ≤ diskRecs2Cap m0 numC mB)
    (hn10_le : 2 * n10 ≤ diskRecs10Cap numC mB)
    (hds_le : dsLen ≤ 2 * m0 + numC + mB + nB)
    (hls_le : lsLen ≤ 2 * numC + mB)
    (hexp_le : diskExpandSpace nB m0 dsLen lsLen ≤ diskExpMaxSpace nB m0 numC mB)
    (htab : tabScrV = scr + 11)
    (hrp3 : rp3V = tabScrV + 10 * m0 + 4 * numC + nB)
    (hrp2 : rp2V = rp3V + 8 * m0 + 4 * numC + 6 * m0 + 3 * numC + 3 * mB + nB)
    (hrp10 : rp10V = rp2V + 6 * m0 + 3 * numC + 3 * mB + 4 * numC + 2 * mB + nB)
    (hdsP : dsPtrV = tabScrV + diskTablesSpace nB m0 numC mB)
    (hlsP : lsPtrV = dsPtrV + 2 * m0 + numC + mB + nB)
    (hpeP : parEntV = lsPtrV + 2 * numC + mB)
    (hsE : sExpV = dsPtrV + diskExpListsSpace nB m0 numC mB) :
    Assn.list scr [n3, n2, n10, rp3V, rp2V, rp10V, nC2, nC10, lsPtrV, parEntV, dsPtrV] *
    diskTablesScrAssn tabScrV nB m0 numC mB n3 n2 n10 *
    Assn.list rp3V r3F *
    Assn.list rp2V r2F *
    Assn.list rp10V r10F *
    Assn.list dsPtrV ds *
    Assn.block (dsPtrV + dsLen) (2 * m0 + numC + mB + nB - dsLen) *
    Assn.list lsPtrV ls *
    Assn.block (lsPtrV + lsLen) (2 * numC + mB - lsLen) *
    Assn.list parEntV parEntL *
    Assn.block sExpV (diskExpandSpace nB m0 dsLen lsLen) *
    Assn.free (sExpV + diskExpandSpace nB m0 dsLen lsLen)
      (diskExpMaxSpace nB m0 numC mB - diskExpandSpace nB m0 dsLen lsLen) ≤
    Assn.block scr (diskPlanScrSpace nB m0 numC mB) := by
  have htab_blk :
      diskTablesScrAssn tabScrV nB m0 numC mB n3 n2 n10 *
      Assn.list rp3V r3F * Assn.list rp2V r2F * Assn.list rp10V r10F ≤
      Assn.block tabScrV (diskTablesSpace nB m0 numC mB) := by
    unfold diskTablesScrAssn; dsimp only
    rw [← hrp3, ← hrp2, ← hrp10]
    wr_set s2 := rp3V + 8 * m0 + 4 * numC
    wr_set s10 := rp2V + 6 * m0 + 3 * numC + 3 * mB
    calc
      _ = Assn.block tabScrV (diskRecs3ScrSpace m0 numC nB) *
          (Assn.list rp3V r3F * Assn.block (rp3V + 4 * n3) (8 * m0 + 4 * numC - 4 * n3)) *
          Assn.block s2 (diskRecs2Cap m0 numC mB + nB) *
          (Assn.list rp2V r2F * Assn.block (rp2V + 3 * n2) (diskRecs2Cap m0 numC mB - 3 * n2)) *
          Assn.block s10 (diskRecs10Cap numC mB + nB) *
          (Assn.list rp10V r10F * Assn.block (rp10V + 2 * n10) (diskRecs10Cap numC mB - 2 * n10)) := by
            ac_rfl
      _ ≤ Assn.block tabScrV (diskRecs3ScrSpace m0 numC nB) *
          (Assn.block rp3V (4 * n3) * Assn.block (rp3V + 4 * n3) (8 * m0 + 4 * numC - 4 * n3)) *
          Assn.block s2 (diskRecs2Cap m0 numC mB + nB) *
          (Assn.block rp2V (3 * n2) * Assn.block (rp2V + 3 * n2) (diskRecs2Cap m0 numC mB - 3 * n2)) *
          Assn.block s10 (diskRecs10Cap numC mB + nB) *
          (Assn.block rp10V (2 * n10) * Assn.block (rp10V + 2 * n10) (diskRecs10Cap numC mB - 2 * n10)) := by
            gcongr
            · exact Assn.list_le_block hr3F
            · exact Assn.list_le_block hr2F
            · exact Assn.list_le_block hr10F
      _ = Assn.block tabScrV (diskTablesSpace nB m0 numC mB) := by
            rw [block_merge_e rfl, block_merge_e rfl, block_merge_e rfl]
            unfold diskRecs3ScrSpace diskRecs2Cap diskRecs10Cap diskTablesSpace at *
            rw [block_merge_e (by wr_omega), block_merge_e (by wr_omega), block_merge_e (by wr_omega),
                block_merge_e (by wr_omega), block_merge_e (by wr_omega)]
            exact congrArg (Assn.block tabScrV) (by wr_omega)
  have hlst_blk :
      Assn.list dsPtrV ds * Assn.block (dsPtrV + dsLen) (2 * m0 + numC + mB + nB - dsLen) *
      Assn.list lsPtrV ls * Assn.block (lsPtrV + lsLen) (2 * numC + mB - lsLen) *
      Assn.list parEntV parEntL ≤
      Assn.block dsPtrV (diskExpListsSpace nB m0 numC mB) := by
    calc
      _ ≤ Assn.block dsPtrV dsLen * Assn.block (dsPtrV + dsLen) (2 * m0 + numC + mB + nB - dsLen) *
          Assn.block lsPtrV lsLen * Assn.block (lsPtrV + lsLen) (2 * numC + mB - lsLen) *
          Assn.block parEntV (2 * m0) := by
            gcongr
            · exact Assn.list_le_block hdsL
            · exact Assn.list_le_block hlsL
            · exact Assn.list_le_block hpeL
      _ = Assn.block dsPtrV (diskExpListsSpace nB m0 numC mB) := by
            unfold diskExpListsSpace at *
            rw [block_merge_e rfl, block_merge_e (by wr_omega), block_merge_e (by wr_omega),
                block_merge_e (by wr_omega)]
            exact congrArg (Assn.block dsPtrV) (by wr_omega)
  have hexp_blk :
      Assn.block sExpV (diskExpandSpace nB m0 dsLen lsLen) *
      Assn.free (sExpV + diskExpandSpace nB m0 dsLen lsLen)
        (diskExpMaxSpace nB m0 numC mB - diskExpandSpace nB m0 dsLen lsLen) ≤
      Assn.block sExpV (diskExpMaxSpace nB m0 numC mB) := by
    refine le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)) ?_
    rw [block_merge_e rfl]
    exact le_of_eq (congrArg (Assn.block sExpV) (Nat.add_sub_of_le hexp_le))
  calc
    _ = Assn.list scr [n3, n2, n10, rp3V, rp2V, rp10V, nC2, nC10, lsPtrV, parEntV, dsPtrV] *
        (diskTablesScrAssn tabScrV nB m0 numC mB n3 n2 n10 *
         Assn.list rp3V r3F * Assn.list rp2V r2F * Assn.list rp10V r10F) *
        (Assn.list dsPtrV ds * Assn.block (dsPtrV + dsLen) (2 * m0 + numC + mB + nB - dsLen) *
         Assn.list lsPtrV ls * Assn.block (lsPtrV + lsLen) (2 * numC + mB - lsLen) *
         Assn.list parEntV parEntL) *
        (Assn.block sExpV (diskExpandSpace nB m0 dsLen lsLen) *
         Assn.free (sExpV + diskExpandSpace nB m0 dsLen lsLen)
           (diskExpMaxSpace nB m0 numC mB - diskExpandSpace nB m0 dsLen lsLen)) := by ac_rfl
    _ ≤ Assn.block scr 11 *
        Assn.block tabScrV (diskTablesSpace nB m0 numC mB) *
        Assn.block dsPtrV (diskExpListsSpace nB m0 numC mB) *
        Assn.block sExpV (diskExpMaxSpace nB m0 numC mB) := by
          gcongr
          exact Assn.list_le_block rfl
    _ = Assn.block scr (diskPlanScrSpace nB m0 numC mB) := by
          unfold diskPlanScrSpace diskStage1Space
          rw [block_merge_e (by wr_omega), block_merge_e (by wr_omega), block_merge_e (by wr_omega)]

private lemma parEnter_lt_two_mPar' {m0 : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < 2 * m0)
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
theorem diskPlanStage2_meets {w : ℕ} {p : Program} {f expMapP emitCellsP : ℕ}
    (hproc : p.procs[f]? = some (diskPlanStage2 expMapP emitCellsP))
    (hexpM : Meets w p expMapP ((diskExpandAndMapSpec w).withCost fun x _ =>
      250 * x.1.n + 3800 * x.1.m + 2400 * x.2.1.length + 2000 * x.2.2.1.length + 2300))
    (hemitC : Meets w p emitCellsP ((diskEmitAllCellsSpec w).withCost fun x _ =>
      let (P_0, origV, origE, parEnt, _, V, E, r3, r2, r10, mPar) := x
      let c3 := (scanCells3 P_0 origV V E r3 0 0).map fun p => { p.1 with face := 2 * parEnt.getD p.2 0 }
      let c2 := (scanCells2 origV origE V E r2 0 0).zipIdx.map fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }
      let c10 := (scanCells10 origV origE V E r10 0).zipIdx.map fun p => { p.1.1 with face := 4 * (mPar + p.2) + 2 }
      let body := (c3 ++ c2 ++ c10).flatMap Cell.encode
      950 * r3.length + 900 * r2.length + 850 * r10.length + 60 * body.length + 250)) :
    Meets w p f ((diskPlanStage2Spec w).withCost fun x _ =>
      let (P_0, _, _, _, _, _, _, _, _, _, r3S, r2S, r10S, _, ds, ls, _, R, _) := x
      250 * P_0.n + 3800 * P_0.m + 2400 * ds.length + 2000 * ls.length +
      950 * r3S.length + 900 * r2S.length + 850 * r10S.length +
      60 * (R.cells.flatMap Cell.encode).length + 2750) := by
  sep_enter ⟨P_0, P_fin, origV, origE, d_0, isEven, numC, mB, V, E,
      r3S, r2S, r10S, c2Ds, ds, ls, parEntL, R, outCap⟩ with
    hpure hovW hp0O hp0R hp0N hp0Og hovP hoeP hvO hvL heO heL hscr hout houtCap hw6
  obtain ⟨tabScrV, htabScrV⟩ : ∃ x, x = scr + 11 := ⟨_, rfl⟩
  obtain ⟨rp3V, hrp3V⟩ : ∃ x, x = tabScrV + 10 * P_0.m + 4 * numC + P_0.n := ⟨_, rfl⟩
  obtain ⟨rp2V, hrp2V⟩ : ∃ x, x = rp3V + 8 * P_0.m + 4 * numC + 6 * P_0.m + 3 * numC + 3 * mB + P_0.n := ⟨_, rfl⟩
  obtain ⟨rp10V, hrp10V⟩ : ∃ x, x = rp2V + 6 * P_0.m + 3 * numC + 3 * mB + 4 * numC + 2 * mB + P_0.n := ⟨_, rfl⟩
  obtain ⟨dsPtrV, hdsPtrV⟩ : ∃ x, x = tabScrV + diskTablesSpace P_0.n P_0.m numC mB := ⟨_, rfl⟩
  obtain ⟨lsPtrV, hlsPtrV⟩ : ∃ x, x = dsPtrV + 2 * P_0.m + numC + mB + P_0.n := ⟨_, rfl⟩
  obtain ⟨parEntV, hparEntV⟩ : ∃ x, x = lsPtrV + 2 * numC + mB := ⟨_, rfl⟩
  obtain ⟨sExpV, hsExpV⟩ : ∃ x, x = dsPtrV + diskExpListsSpace P_0.n P_0.m numC mB := ⟨_, rfl⟩
  have hsExp_eq : scr + diskStage1Space P_0.n P_0.m numC mB = sExpV := by
    unfold diskStage1Space; wr_linarith only [htabScrV, hdsPtrV, hsExpV]
  rw [hsExp_eq]
  have hscr' : scr + ((11 + (3 * P_0.n + 30 * P_0.m + 22 * numC + 10 * mB) +
      (P_0.n + 4 * P_0.m + 3 * numC + 2 * mB)) +
      (15 * P_0.n + 42 * P_0.m + 36 * numC + 25 * mB + 4)) + 4 < 2 ^ w := hscr
  -- Unpack only the 11-word header, keeping tabs and lists opaque during the 11 loads.
  have hunpack_hdr : diskStage1OutAssn scr P_0.n P_0.m numC mB r3S r2S r10S c2Ds ds ls parEntL =
      Assn.list scr [r3S.length, r2S.length, r10S.length, rp3V, rp2V, rp10V,
                     c2Ds.length, ls.length, lsPtrV, parEntV, dsPtrV] *
      diskStage1TabsAssn tabScrV P_0.n P_0.m numC mB r3S r2S r10S *
      diskStage1ListsAssn dsPtrV P_0.n P_0.m numC mB ds ls parEntL := by
    unfold diskStage1OutAssn; dsimp only
    rw [← htabScrV, ← hrp3V, ← hrp2V, ← hrp10V, ← hdsPtrV, ← hlsPtrV, ← hparEntV]
  sep_apply hunpack_hdr; clear hunpack_hdr
  sep_step; simp only [List.getElem_cons_zero] at hn3; subst hn3
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn2; subst hn2
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn10; subst hn10
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hrp3; subst hrp3
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hrp2; subst hrp2
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hrp10; subst hrp10
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnC2; subst hnC2
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnC10; subst hnC10
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlsPtr; subst hlsPtr
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hparEnt; subst hparEnt
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hdsPtr; subst hdsPtr
  have hds_w0 : c2Ds.length + P_0.n < 2 ^ w := by wr_linarith only [hscr', hpure.hc2_le, hpure.hr2_le]
  sep_step -- dsLen := nC2 + nB
  clear hds_w0
  have hdsLen_eq : dsLen = ds.length := by wr_linarith only [hdsLen, hpure.hdsLen]
  subst hdsLen_eq; clear hdsLen
  -- Unpack `diskStage1ListsAssn` for `expMapP`, keeping `diskStage1TabsAssn` opaque.
  have hunpack_lst : diskStage1ListsAssn dsPtr P_0.n P_0.m numC mB ds ls parEntL =
      Assn.list dsPtr ds * Assn.block (dsPtr + ds.length) (2 * P_0.m + numC + mB + P_0.n - ds.length) *
      Assn.list lsPtr ls * Assn.block (lsPtr + ls.length) (2 * numC + mB - ls.length) *
      Assn.list parEnt ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) := by
    unfold diskStage1ListsAssn; dsimp only; rw [← hlsPtrV, ← hparEntV, ← hpure.hparEntL]
  sep_apply hunpack_lst; clear hunpack_lst
  have hds_le_cap : ds.length ≤ 2 * P_0.m + numC + mB + P_0.n := by
    wr_linarith only [hpure.hdsLen, hpure.hc2_le, hpure.hr2_le]
  have hls_le_cap : ls.length ≤ 2 * numC + mB := by wr_linarith only [hpure.hl_le, hpure.hr10_le]
  have hexp_le : diskExpandSpace P_0.n P_0.m ds.length ls.length ≤
      diskExpMaxSpace P_0.n P_0.m numC mB := by
    unfold diskExpandSpace diskExpMaxSpace; wr_linarith only [hds_le_cap, hls_le_cap]
  have hsExp_sp : Assn.free sExpV (diskExpMaxSpace P_0.n P_0.m numC mB) =
      Assn.free sExpV (diskExpandSpace P_0.n P_0.m ds.length ls.length) *
      Assn.free (sExpV + diskExpandSpace P_0.n P_0.m ds.length ls.length)
        (diskExpMaxSpace P_0.n P_0.m numC mB - diskExpandSpace P_0.n P_0.m ds.length ls.length) := by
    conv_lhs => rw [show diskExpMaxSpace P_0.n P_0.m numC mB =
      diskExpandSpace P_0.n P_0.m ds.length ls.length +
      (diskExpMaxSpace P_0.n P_0.m numC mB - diskExpandSpace P_0.n P_0.m ds.length ls.length) by
        exact (Nat.add_sub_of_le hexp_le).symm]
    exact free_split_e ..
  sep_apply hsExp_sp; clear hsExp_sp
  have hR_map_len : R.map.encode.length = 1 + 16 * P_fin.m := by
    rw [← hpure.hnm]; exact posRot_toNodeMap_encode_length ..
  have hR_enc_eq : R.encode = R.map.encode ++ [R.outer] ++ (R.cells.length :: R.cells.flatMap Cell.encode ++ [0]) := by
    simp [Rendition.encode, hpure.hR_cen, List.append_assoc]
  have hR_enc_len : R.encode.length = (2 + 16 * (P_0.m + ds.length + ls.length)) +
      (2 + (R.cells.flatMap Cell.encode).length) := by
    simp only [hR_enc_eq, List.length_append, List.length_cons, List.length_nil, hR_map_len, hpure.hPfinm]; ring
  have hout_sp : Assn.free outPtr outCap =
      Assn.free outPtr (2 + 16 * (P_0.m + ds.length + ls.length)) *
      Assn.free (outPtr + (2 + 16 * (P_0.m + ds.length + ls.length))) (2 + (R.cells.flatMap Cell.encode).length) *
      Assn.free (outPtr + R.encode.length) (outCap - R.encode.length) := by
    have h1 : outCap = (2 + 16 * (P_0.m + ds.length + ls.length)) +
        ((2 + (R.cells.flatMap Cell.encode).length) + (outCap - R.encode.length)) := by
      have := Nat.add_sub_of_le hpure.hR_len_le; wr_linarith only [this, hR_enc_len]
    conv_lhs =>
      rw [h1, free_split_e outPtr (2 + 16 * (P_0.m + ds.length + ls.length)),
        free_split_e (outPtr + (2 + 16 * (P_0.m + ds.length + ls.length))) (2 + (R.cells.flatMap Cell.encode).length)]
    rw [show outPtr + (2 + 16 * (P_0.m + ds.length + ls.length)) + (2 + (R.cells.flatMap Cell.encode).length) =
        outPtr + R.encode.length by wr_linarith only [hR_enc_len]]
    simp only [mul_assoc]
  sep_apply hout_sp; clear hout_sp
  have hP0 := hpure.hP0; have hPfin := hpure.hPfin; have hP0n := hpure.hP0n
  have hPfin_n0 : P_fin.n = P_0.n := hpure.hPfinn.trans hpure.hP0n.symm
  have hPfinm := hpure.hPfinm; have hrot_fin := hpure.hrot_fin
  have hd0 := hpure.hd0; have hds_lt := hpure.hds_lt; have hls_lt := hpure.hls_lt
  have hds_w : dsPtr + ds.length < 2 ^ w := by
    unfold diskTablesSpace at hdsPtrV; wr_linarith only [hscr', htabScrV, hdsPtrV, hds_le_cap]
  have hls_w : lsPtr + ls.length < 2 ^ w := by
    unfold diskTablesSpace at hdsPtrV; wr_linarith only [hscr', htabScrV, hdsPtrV, hlsPtrV, hls_le_cap]
  have hpe_w : parEnt + 2 * P_0.m < 2 ^ w := by
    unfold diskTablesSpace at hdsPtrV; wr_linarith only [hscr', htabScrV, hdsPtrV, hlsPtrV, hparEntV]
  have hexp_s : sExpV + diskExpandSpace P_0.n P_0.m ds.length ls.length < 2 ^ w := by
    unfold diskTablesSpace at hdsPtrV; unfold diskExpListsSpace at hsExpV
    unfold diskExpMaxSpace at hexp_le
    wr_linarith only [hscr', htabScrV, hdsPtrV, hsExpV, hexp_le]
  have hexp_o : outPtr + 2 + 16 * (P_0.m + ds.length + ls.length) < 2 ^ w := by
    wr_linarith only [hout, hpure.hR_len_le, hR_enc_len]
  have hexp_m : 4 * (P_0.m + ds.length + ls.length) + 4 < 2 ^ w := by
    wr_linarith only [houtCap, hpure.hR_len_le, hR_enc_len]
  sep_step from (P_0, ds, ls, P_fin, origV, d_0, isEven)
  clear hexp_s hexp_o hexp_m hds_w hls_w hPfin hPfin_n0 hrot_fin hls_lt
  sep_apply (show Assn.list parEnt ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) =
      Assn.list parEnt parEntL by rw [hpure.hparEntL])
  -- Unpack `diskStage1TabsAssn` for `emitCellsP`.
  have hunpack_tab : diskStage1TabsAssn tabScrV P_0.n P_0.m numC mB r3S r2S r10S =
      diskTablesScrAssn tabScrV P_0.n P_0.m numC mB r3S.length r2S.length r10S.length *
      Assn.list rp3 r3S.flatten * Assn.list rp2 r2S.flatten * Assn.list rp10 r10S.flatten := by
    unfold diskStage1TabsAssn; dsimp only; rw [← hrp3V, ← hrp2V, ← hrp10V]
  sep_apply hunpack_tab; clear hunpack_tab
  have hcnt_eq : cntPtr = outPtr + (2 + 16 * (P_0.m + ds.length + ls.length)) := by
    rw [hcntPtr, hpure.hnm, hR_map_len, hPfinm]; ring
  have hpeL : parEntL.length = 2 * P_0.m := by rw [hpure.hparEntL]; simp
  have hm0pos : 0 < 2 * P_0.m := by wr_linarith only [hd0]
  have hpeW : ∀ x ∈ parEntL, 2 * x + 1 < 2 ^ w := fun x hx => by
    rw [hpure.hparEntL] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have hlt := parEnter_lt_two_mPar' hds_lt (List.mem_range.mp hz)
    have h4m : 4 * (P_0.m + ds.length) + 1 < 2 ^ w := by
      have : 16 * (P_0.m + ds.length + ls.length) ≤ R.encode.length := by wr_linarith only [hR_enc_len]
      wr_linarith only [this, hpure.hR_len_le, houtCap]
    wr_linarith only [hlt, h4m]
  have hr3U := hpure.hr3U; have hr2U := hpure.hr2U; have hr10U := hpure.hr10U
  have hr3_odd := hpure.hr3_odd; have hr3_even := hpure.hr3_even
  have hr2_keys := hpure.hr2_keys; have hr2_1 := hpure.hr2_1; have hr2_2 := hpure.hr2_2
  have hr10_keys := hpure.hr10_keys; have hr10_01 := hpure.hr10_01; have hr10_2 := hpure.hr10_2
  have hnc2 := hpure.hnc2; have hnc10 := hpure.hnc10
  have hcells := hpure.hcells
  sep_apply (show Assn.free (outPtr + (2 + 16 * (P_0.m + ds.length + ls.length))) (2 + (R.cells.flatMap Cell.encode).length) =
      Assn.free cntPtr (2 + ((((scanCells3 P_0 origV V E r3S 0 0).map
        fun (q : Cell × ℕ) => { q.1 with face := 2 * parEntL.getD q.2 0 }) ++
        ((scanCells2 origV origE V E r2S 0 0).zipIdx.map
        fun (q : (Cell × ℕ) × ℕ) => { q.1.1 with face := 4 * (P_0.m + q.2) }) ++
        ((scanCells10 origV origE V E r10S 0).zipIdx.map
        fun (q : (Cell × ℕ) × ℕ) => { q.1.1 with face := 4 * (P_0.m + ds.length + q.2) + 2 })).flatMap Cell.encode).length) by
    rw [hcnt_eq, hcells])
  have hec_rp3 : rp3 + r3S.length * 4 + 4 < 2 ^ w := by wr_linarith only [hscr', htabScrV, hrp3V, hpure.hr3_le]
  have hec_rp2 : rp2 + r2S.length * 3 + 3 < 2 ^ w := by wr_linarith only [hscr', htabScrV, hrp3V, hrp2V, hpure.hr2_le]
  have hec_rp10 : rp10 + r10S.length * 2 + 2 < 2 ^ w := by wr_linarith only [hscr', htabScrV, hrp3V, hrp2V, hrp10V, hpure.hr10_le]
  have hec_dst : cntPtr + 2 + ((((scanCells3 P_0 origV V E r3S 0 0).map
        fun (q : Cell × ℕ) => { q.1 with face := 2 * parEntL.getD q.2 0 }) ++
        ((scanCells2 origV origE V E r2S 0 0).zipIdx.map
        fun (q : (Cell × ℕ) × ℕ) => { q.1.1 with face := 4 * (P_0.m + q.2) }) ++
        ((scanCells10 origV origE V E r10S 0).zipIdx.map
        fun (q : (Cell × ℕ) × ℕ) => { q.1.1 with face := 4 * (P_0.m + ds.length + q.2) + 2 })).flatMap Cell.encode).length < 2 ^ w := by
    rw [hcells]; wr_linarith only [hout, hpure.hR_len_le, hR_enc_len, hcnt_eq]
  have hec_cnt : ((scanCells2 origV origE V E r2S 0 0).zipIdx.map
        fun (q : (Cell × ℕ) × ℕ) => { q.1.1 with face := 4 * (P_0.m + q.2) }).length +
      ((scanCells10 origV origE V E r10S 0).zipIdx.map
        fun (q : (Cell × ℕ) × ℕ) => { q.1.1 with face := 4 * (P_0.m + ds.length + q.2) + 2 }).length +
      r3S.length + 1 < 2 ^ w := by
    rw [← hnc2, ← hnc10]
    wr_linarith only [hscr', hpure.hc2_le, hpure.hr2_le, hpure.hl_le, hpure.hr10_le, hpure.hr3_le]
  have hec_f2 : 4 * (P_0.m + r2S.length) + 4 < 2 ^ w := by
    wr_linarith only [hscr', hpure.hr2_le]
  have hec_f10 : 4 * (P_0.m + ds.length + r10S.length) + 4 < 2 ^ w := by
    wr_linarith only [hscr', hds_le_cap, hpure.hr10_le]
  sep_step from (P_0, origV, origE, parEntL, numC, V, E, r3S, r2S, r10S, P_0.m + ds.length)
  clear hec_rp3 hec_rp2 hec_rp10 hpe_w hec_dst hec_cnt hec_f2 hec_f10 hr3_odd hr3_even hr2_keys hr2_1 hr2_2 hr10_keys hr10_01 hr10_2 hpeW hnc2 hnc10 hovW hds_lt hm0pos
  have hout_merge :
      Assn.list outPtr (P_fin.toNodeMap fun u => if u < origV.length then some (origV.getD u 0) else none).encode *
      (outPtr + (P_fin.toNodeMap fun u => if u < origV.length then some (origV.getD u 0) else none).encode.length ↦
        if isEven then 2 * PosRot.parEnter P_0.m ds d_0
        else 2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d_0)) + 1) *
      Assn.list cntPtr ((((scanCells3 P_0 origV V E r3S 0 0).map
        fun (q : Cell × ℕ) => { q.1 with face := 2 * parEntL.getD q.2 0 }) ++
        ((scanCells2 origV origE V E r2S 0 0).zipIdx.map
        fun (q : (Cell × ℕ) × ℕ) => { q.1.1 with face := 4 * (P_0.m + q.2) }) ++
        ((scanCells10 origV origE V E r10S 0).zipIdx.map
        fun (q : (Cell × ℕ) × ℕ) => { q.1.1 with face := 4 * (P_0.m + ds.length + q.2) + 2 })).length ::
        (((scanCells3 P_0 origV V E r3S 0 0).map
        fun (q : Cell × ℕ) => { q.1 with face := 2 * parEntL.getD q.2 0 }) ++
        ((scanCells2 origV origE V E r2S 0 0).zipIdx.map
        fun (q : (Cell × ℕ) × ℕ) => { q.1.1 with face := 4 * (P_0.m + q.2) }) ++
        ((scanCells10 origV origE V E r10S 0).zipIdx.map
        fun (q : (Cell × ℕ) × ℕ) => { q.1.1 with face := 4 * (P_0.m + ds.length + q.2) + 2 })).flatMap Cell.encode ++ [0]) =
      Assn.list outPtr R.encode := by
    rw [hpure.hnm, hpure.houter, hcells, hR_enc_eq]
    conv_rhs => rw [Assn.list_append, Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
      List.length_append, List.length_singleton]
    rw [show cntPtr = outPtr + (R.map.encode.length + 1) by rw [hcntPtr, hpure.hnm, Nat.add_assoc]]
  sep_apply hout_merge; clear hout_merge hR_enc_eq hR_map_len hPfinm hcntPtr
  sep_apply (collapse_planEmit_scratch
    (by have := hr3U.length_flatten; wr_linarith only [this])
    (by have := hr2U.length_flatten; wr_linarith only [this])
    (by have := hr10U.length_flatten; wr_linarith only [this])
    rfl rfl hpeL
    (by wr_linarith only [hpure.hr3_le])
    (by unfold diskRecs2Cap; wr_linarith only [hpure.hr2_le])
    (by unfold diskRecs10Cap; wr_linarith only [hpure.hr10_le])
    hds_le_cap hls_le_cap hexp_le
    htabScrV hrp3V hrp2V hrp10V hdsPtrV hlsPtrV hparEntV hsExpV)
  have houtEnd_eq : outEnd = outPtr + R.encode.length := by
    rw [houtEnd, hcells, hcnt_eq, hR_enc_len]; ring
  rw [← hsExp_eq]
  sep_step -- return outEnd

theorem diskPlanEmit_meets {w : ℕ} {p : Program} {f stage1P stage2P : ℕ}
    (hproc : p.procs[f]? = some (diskPlanEmit stage1P stage2P))
    (hs1 : Meets w p stage1P ((diskPlanStage1Spec w).withCost fun x _ =>
      let (P_0, _, _, omLen, C_B, numC, _, _) := x
      4000 * P_0.m + 60 * omLen + 3200 * numC + 1600 * C_B.m + 500 * P_0.n + 2200))
    (hs2 : Meets w p stage2P ((diskPlanStage2Spec w).withCost fun x _ =>
      let (P_0, _, _, _, _, _, _, _, _, _, r3S, r2S, r10S, _, ds, ls, _, R, _) := x
      250 * P_0.n + 3800 * P_0.m + 2400 * ds.length + 2000 * ls.length +
      950 * r3S.length + 900 * r2S.length + 850 * r10S.length +
      60 * (R.cells.flatMap Cell.encode).length + 2750)) :
    Meets w p f ((diskPlanEmitSpec w).withCost fun x _ =>
      135000 * (x.1.size + 1)) := by
  sep_enter ⟨S, B, M_B, numC, L, N, origV, origE, embR, C_B, P_0, d_0, isEven⟩ with
    hS hΩ4 hB hMB_len hMB_set hComp horigV horigE hCB hembR hP0 hCl0 hχ0 hP0_n hP0_m
    hP0_edge hP0_simple hP0_complete hfout_ex
    hp0O hp0R hp0N hp0Og hcPtr hovP hoeP hvO hvL heO heL hscr hout houtCap hw6
  obtain ⟨hd0, hf_out0⟩ := hfout_ex
  have hpure := mkDiskPlanEmitPure hS hΩ4 hB hMB_len hMB_set hComp horigV horigE hCB hembR
    hP0 hCl0 hχ0 hP0_n hP0_m hP0_edge hP0_simple hP0_complete hd0 hf_out0
  clear hS hΩ4 hB hMB_len hMB_set hComp horigE hCB hembR hCl0 hχ0 hP0_edge hP0_simple hP0_complete hf_out0
  have hCB_val := hpure.hCB_val; have hCB_n := hpure.hCB_n; have hCB_m_le := hpure.hCB_m_le
  have horigV_le := hpure.horigV_le; have hnumC_le := hpure.hnumC_le; have hom_le := hpure.hom_le
  have hPn_pos := hpure.hPn_pos; have hN_ok := hpure.hN_ok
  have hscr_sp : Assn.free scr (diskPlanScrSpace P_0.n P_0.m numC C_B.m) =
      Assn.free scr (diskStage1Space P_0.n P_0.m numC C_B.m) *
      Assn.free (scr + diskStage1Space P_0.n P_0.m numC C_B.m) (diskExpMaxSpace P_0.n P_0.m numC C_B.m) := by
    unfold diskPlanScrSpace; exact free_split_e ..
  sep_apply hscr_sp; clear hscr_sp
  have hscr' : scr + ((11 + (3 * P_0.n + 30 * P_0.m + 22 * numC + 10 * C_B.m) +
      (P_0.n + 4 * P_0.m + 3 * numC + 2 * C_B.m)) +
      (15 * P_0.n + 42 * P_0.m + 36 * numC + 25 * C_B.m + 4)) + 4 < 2 ^ w := hscr
  have hs1_scr : scr + diskStage1Space P_0.n P_0.m numC C_B.m + 4 < 2 ^ w := by
    unfold diskStage1Space diskTablesSpace diskExpListsSpace; wr_linarith only [hscr']
  have hs1_cap : 10 * P_0.m + 4 * numC + 4 * C_B.m + 2 * P_0.n + 8 < 2 ^ w := by
    wr_linarith only [hscr']
  have hom_w : S.sites.length < 2 ^ w := by
    unfold diskOutCap at houtCap; wr_linarith only [hom_le, houtCap]
  have hr2U := hpure.hr2_U; have hr10U := hpure.hr10_U
  have hr2_d0 := hpure.hr2_d0; have hr10_k : ∀ r ∈ recs10Sorted P_0.n numC N embR C_B, r.getD 0 0 < P_0.n :=
    fun r hr => hP0_n ▸ hpure.hr10_keys r hr
  sep_step from (P_0, d_0, isEven, S.sites.length, C_B, numC, N, embR) with hr3_le hr2_le hr10_le hc2_le hl_le
  clear hs1_scr hs1_cap hom_w hCB_val hCB_n hPn_pos hN_ok hr2_d0 hr10_k
  obtain ⟨r3S, hr3S_eq⟩ : ∃ x, x = recs3Sorted P_0.n (triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)) numC N embR := ⟨_, rfl⟩
  obtain ⟨r2S, hr2S_eq⟩ : ∃ x, x = recs2Sorted P_0.n P_0 numC N embR C_B := ⟨_, rfl⟩
  obtain ⟨r10S, hr10S_eq⟩ : ∃ x, x = recs10Sorted P_0.n numC N embR C_B := ⟨_, rfl⟩
  obtain ⟨c2Ds, hc2Ds_eq⟩ : ∃ x, x = scanC2Darts r2S 0 0 := ⟨_, rfl⟩
  obtain ⟨ds, hds_def⟩ : ∃ x, x = c2Ds ++ (List.range P_0.n).map (bufDart P_0) := ⟨_, rfl⟩
  obtain ⟨ls, hls_def⟩ : ∃ x, x = (scanC10Anch r10S 0).map (bufDart P_0) := ⟨_, rfl⟩
  obtain ⟨parEntL, hparEntL_eq⟩ : ∃ x, x = (List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds) := ⟨_, rfl⟩
  obtain ⟨P_fin, hPfin_eq⟩ : ∃ x, x = diskFinalRot P_0 origV.length
    (diskGroupPlan origV.length P_0 origV origE embR numC N (pieceVerts L S.graph.n numC)
      (pieceEdgeIds S.graph L numC) C_B (triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m))) := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ x, x = diskOutputRendition origV.length (fun u => origV.getD u 0) P_0
    (diskGroupPlan origV.length P_0 origV origE embR numC N (pieceVerts L S.graph.n numC)
      (pieceEdgeIds S.graph L numC) C_B (triFaceRecsPrefix P_0 (outerMarkPrefix P_0 d_0 isEven S.sites.length) (2 * P_0.m)))
    isEven d_0 := ⟨_, rfl⟩
  rw [← hr3S_eq] at hr3_le ⊢
  rw [← hr2S_eq] at hr2_le hr2U hc2_le ⊢
  rw [← hr10S_eq] at hr10_le hr10U hl_le ⊢
  rw [← hc2Ds_eq] at hc2_le ⊢
  rw [← hds_def]
  rw [← hls_def] at hl_le ⊢
  rw [← hparEntL_eq]
  have hdsLen_eq : ds.length = c2Ds.length + P_0.n := by rw [hds_def]; simp
  have hR_val : DiskSuppliedResult S B (some R) := hR_def ▸ hpure.hR_val
  have hR_len_le : R.encode.length ≤ diskOutCap S.graph.n S.graph.m := hR_def ▸ hpure.hR_len_le
  have hpure2 : DiskStage2Pure P_0 P_fin origV origE d_0 isEven numC C_B.m
      (pieceVerts L S.graph.n numC) (pieceEdgeIds S.graph L numC)
      r3S r2S r10S c2Ds ds ls parEntL R (diskOutCap S.graph.n S.graph.m) := by
    have hds_eq := hpure.hds_eq; dsimp only at hds_eq
    rw [← hr2S_eq, ← hc2Ds_eq, ← hds_def] at hds_eq
    refine ⟨hP0, hPfin_eq ▸ hpure.hPfin_val, hP0_n, hPfin_eq ▸ hpure.hPfin_n, ?_, ?_, hd0,
      ?_, ?_, hdsLen_eq, hr3_le, hr2_le, hr10_le, hc2_le, hl_le,
      hr3S_eq ▸ hpure.hr3_U, hr2U, hr10U,
      hr3S_eq ▸ hpure.hr3_odd, hr3S_eq ▸ hpure.hr3_even,
      hr2S_eq ▸ hpure.hr2_keys, hr2S_eq ▸ hpure.hr2_1, hr2S_eq ▸ hpure.hr2_2,
      hr10S_eq ▸ hpure.hr10_keys, hr10S_eq ▸ hpure.hr10_01, hr10S_eq ▸ hpure.hr10_2,
      hparEntL_eq, by rw [hPfin_eq, hR_def]; rfl,
      by rw [hPfin_eq, hR_def]; simp only [diskOutputRendition, diskOuterFlag, hds_eq],
      ?_, by rw [hR_def]; rfl, ?_, ?_, hR_len_le⟩
    · have h := hpure.hPfin_m; dsimp only at h
      rw [← hr2S_eq, ← hr10S_eq, ← hc2Ds_eq, ← hds_def, ← hls_def, ← hPfin_eq] at h; exact h
    · have h := hpure.hPfin_rot; dsimp only at h
      rw [← hr2S_eq, ← hr10S_eq, ← hc2Ds_eq, ← hds_def, ← hls_def, ← hPfin_eq] at h; exact h
    · have h := hpure.hds_lt; rw [← hr2S_eq, ← hc2Ds_eq, ← hds_def] at h; exact h
    · have h := hpure.hls_lt; rw [← hr10S_eq, ← hls_def] at h; exact h
    · have h := hpure.hcells_eq; dsimp only at h
      rw [← hr3S_eq, ← hr2S_eq, ← hr10S_eq, ← hc2Ds_eq, ← hds_def, ← hparEntL_eq, ← hR_def] at h; exact h
    · rw [List.length_map, List.length_zipIdx, hc2Ds_eq]
      simpa using congrArg List.length (scanC2Darts_eq_map_snd (origV := origV) (origE := origE)
        (V := pieceVerts L S.graph.n numC) (E := pieceEdgeIds S.graph L numC) r2S 0 0)
    · rw [List.length_map, List.length_zipIdx, hls_def, List.length_map]
      simpa using congrArg List.length (scanC10Anch_eq_map_snd (origV := origV) (origE := origE)
        (V := pieceVerts L S.graph.n numC) (E := pieceEdgeIds S.graph L numC) r10S 0)
  have hovW : ∀ x ∈ origV, x + 1 < 2 ^ w := fun x hx => by
    have hxlt : x < S.graph.n := (Wram.mem_subOrigV_iff.mp (horigV ▸ hx)).1
    unfold diskOutCap at houtCap; wr_linarith only [hxlt, houtCap]
  clear hpure hr3S_eq hr2S_eq hr10S_eq hR_def hPfin_eq hr2U hr10U hc2Ds_eq hds_def hls_def hparEntL_eq hP0 hd0
  sep_step from (P_0, P_fin, origV, origE, d_0, isEven, numC, C_B.m,
    pieceVerts L S.graph.n numC, pieceEdgeIds S.graph L numC,
    r3S, r2S, r10S, c2Ds, ds, ls, parEntL, R, diskOutCap S.graph.n S.graph.m)
  have hbody_le : (R.cells.flatMap Cell.encode).length ≤ diskOutCap S.graph.n S.graph.m := by
    have hlen : (R.cells.flatMap Cell.encode).length ≤ R.encode.length := by
      simp only [Rendition.encode, List.length_append, List.length_cons, List.length_nil]; wr_omega
    wr_linarith only [hlen, hR_len_le]
  have hsz : S.size = S.graph.n + S.graph.m := rfl
  unfold diskOutCap at hbody_le
  sep_step -- return outEnd

end MinorDecomp
