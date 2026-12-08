module

public import MinorDecomp.Wall.Lemma131AlgoFin
import MinorDecomp.Wram.FastArithHook

/-!
# The top of the program of Lemma 13.1

The program of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
starts from the `20` words of its input (`L131TopInput.args`). It writes them to memory, cuts the
`Q × Q` wall `W₀` out of the input wall (`l131SliceWallToQ`), runs Claim 13.A
(`l131Phase1RunCA`), and then the second half `l131TopFin` (`Lemma131AlgoFin.lean`): stages 2 to 4C
on the first flat subwall that Claim 13.A found. This file proves that it meets `l131TopSpec`.

The memory, from `hp` on: the `23` words of the header, the `20` words of the input, the `10`
words of `W₀`'s pointers, `2` words for the output of Claim 13.A, the memory of the slice, then
Claim 13.A and the stages after it.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-- The whole program of Lemma 13.1: write the `20` input words, slice the wall, run Claim 13.A,
then stages 2 to 4C on the first flat subwall (`l131TopFin`). -/
wram_def l131TopMain (sliceP runCAP finP : ℕ)
    (g, pc, sg, hH, q, ct, cs, cj, bk, bl, oh, vh, ov, vv, ohe, he, ove, ve, bt, hp) {
  pIn := hp + 23
  mem[pIn + 0] := g; mem[pIn + 1] := pc; mem[pIn + 2] := sg; mem[pIn + 3] := hH
  mem[pIn + 4] := q; mem[pIn + 5] := ct; mem[pIn + 6] := cs; mem[pIn + 7] := cj
  mem[pIn + 8] := bk; mem[pIn + 9] := bl; mem[pIn + 10] := oh; mem[pIn + 11] := vh
  mem[pIn + 12] := ov; mem[pIn + 13] := vv; mem[pIn + 14] := ohe; mem[pIn + 15] := he
  mem[pIn + 16] := ove; mem[pIn + 17] := ve; mem[pIn + 18] := bt; mem[pIn + 19] := hp
  pW0 := pIn + 20; pOut := pW0 + 10; pBuf := pOut + 2
  tmp := sliceP(pIn, pBuf, pW0)
  vCA := runCAP(pIn, pW0, pOut)
  vEnd := finP(pIn, pW0, pOut, vCA, hp)
  return vEnd
}

end

private lemma c1m_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

/-- The memory before stage 2 fits in the budget: the header, the input, the pointers of `W₀`,
the output of Claim 13.A, the slice, and Claim 13.A. -/
private lemma c1m_budget_pre (C_disk p σ : ℕ) (G : Graph) :
    23 + 20 + 10 + 2 + l131SliceSpace (wallStateHeight p σ) G.n G.m + 19 +
      claim13ABudget C_disk p G ≤ lemma131Budget C_disk p σ G := by
  have h := lemma131_totalSpace_le C_disk p σ G.n G.m 0 0 0 0 0 0 0 0 0
    (by have := wallStateHeight_ge_three p σ; wr_omega) (Nat.zero_le _) (Nat.zero_le _) le_rfl
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl
  dsimp only at h
  unfold lemma131Budget lemma131BudgetNM claim13ABudget
  wr_omega

private lemma c1m_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

/-- The free memory of the program, cut into the header, the input words, the pointers of `W₀`,
the output of Claim 13.A, the memory of the slice, and the rest. -/
private lemma c1m_free_split6 (a sz r n : ℕ) (h : n = 55 + sz + r) :
    Assn.free a n = Assn.free a 23 * Assn.free (a + 23) 20 * Assn.free (a + 23 + 20) 10 *
      Assn.free (a + 23 + 20 + 10) 2 * Assn.free (a + 23 + 20 + 10 + 2) sz *
      Assn.free (a + 23 + 20 + 10 + 2 + sz) r := by
  subst h
  rw [show 55 + sz + r = 23 + (20 + (10 + (2 + (sz + r)))) by wr_omega, c1m_free_split a 23,
    c1m_free_split (a + 23) 20, c1m_free_split (a + 23 + 20) 10,
    c1m_free_split (a + 23 + 20 + 10) 2, c1m_free_split (a + 23 + 20 + 10 + 2) sz]
  simp only [mul_assoc]

/-- The wall of the input in memory, written out. -/
private lemma c1m_wallAssn (x : L131TopInput) : x.wallAssn =
    wallReadAssn x.oh x.vh x.ohe x.hE x.ov x.vv x.ove x.vE x.bt x.H
      (wallHorizVerts x.W) (wallHorizEdges x.W) (wallVertVerts x.W) (wallVertEdges x.W)
      (wallBranchTable x.W) := rfl

/-- Two equal lists in memory. -/
private lemma c1m_list_eq (a : ℕ) {l l' : List ℕ} (h : l = l') :
    Assn.list a l = Assn.list a l' := by rw [h]

/-- The `20` input words after the stores of `l131TopMain` are the input words of the slice. -/
private lemma c1m_inW_slice (G : Graph) (hG : G.IsValid) (pp σ H : ℕ)
    (hH : wallStateHeight pp σ ≤ H) (W : Wall G H H) (g oh vh ov vv ohe hE ove vE bt hp0 : ℕ) :
    ((((((((((((((((((((List.replicate 20 0).set 0 g).set 1 pp).set 2 σ).set 3 H).set 4
      (wallStateHeight pp σ)).set 5 (claim13AT pp)).set 6 (claim13AStep pp (6 * σ + 21))).set
      7 (claim13AJ0 pp (6 * σ + 21))).set 8 (GM13.theorem_9_3_boundK pp)).set 9
      (GM13.theorem_7_7_boundL pp)).set 10 oh).set 11 vh).set 12 ov).set 13 vv).set 14
      ohe).set 15 hE).set 16 ove).set 17 vE).set 18 bt).set 19 hp0 =
      L131SliceInput.inWords ⟨G, hG, pp, σ, H, hH, W, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt,
        hp0⟩ := by
  simp only [List.replicate_succ, List.replicate_zero, List.set_cons_zero, List.set_cons_succ]
  rfl


/-- The time of the slice and of Claim 13.A fits in the time of `lemma131TimeNM`. -/
private lemma c1m_time_pre (C_disk p σ : ℕ) (G : Graph) :
    l131SliceCost (wallStateHeight p σ) G.n G.m + (claim13ABudget C_disk p G + 700) ≤
      lemma131TimeNM C_disk p σ G.n G.m := by
  have h := lemma131_totalTime_le C_disk p σ G.n G.m 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (by wr_omega) (by wr_omega) (by wr_omega)
  dsimp only at h
  unfold claim13ABudget
  wr_omega

/-- The bounds of the words of `G` and of the wall in the pre of `l131TopSpec`, kept in one fact so
that `omega` does not see them at every step. -/
private def C1mWallFits (w : ℕ) {G : Graph} {H : ℕ} (W : Wall G H H)
    (g oh vh ov vv ohe hE ove vE bt : ℕ) : Prop :=
  g + G.encode.length < 2 ^ w ∧ H * (2 * H) + 2 * H < 2 ^ w ∧
  oh + H * (2 * H - 1) + 1 < 2 ^ w ∧ vh + start (wallHorizVerts W) (H * (2 * H - 1)) < 2 ^ w ∧
  ov + (H - 1) * (2 * H) + 1 < 2 ^ w ∧ vv + start (wallVertVerts W) ((H - 1) * (2 * H)) < 2 ^ w ∧
  ohe + H * (2 * H - 1) + 1 < 2 ^ w ∧ hE + start (wallHorizEdges W) (H * (2 * H - 1)) < 2 ^ w ∧
  ove + (H - 1) * (2 * H) + 1 < 2 ^ w ∧ vE + start (wallVertEdges W) ((H - 1) * (2 * H)) < 2 ^ w ∧
  bt + H * (2 * H) < 2 ^ w

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- `l131TopMain` meets `l131TopSpec`, given the slice, Claim 13.A and the second half `l131TopFin`.
The free memory at `hp` is cut into the header, the input words, the pointers of `W₀`, the output of
Claim 13.A, the memory of the slice, and the rest (`c1m_free_split6`). -/
public theorem l131TopMain_meets {w C_disk : ℕ} {p : Program} {f sliceP runCAP finP : ℕ}
    (hp : p.procs[f]? = some (l131TopMain sliceP runCAP finP))
    (hSl : Meets w p sliceP ((l131SliceWallToQSpec w).withCost fun (s, _, _, _) _ =>
      l131SliceCost (wallStateHeight s.p s.σ) s.G.n s.G.m))
    (hCA : Meets w p runCAP (l131Phase1RunCASpec w C_disk))
    (hFin : Meets w p finP (l131TopFinSpec w C_disk)) :
    Meets w p f (l131TopSpec w C_disk) := by
  sep_enter x with hNK hg hQ ht hl hHH h1 h2 h3 h4 h5 h6 h7 h8 h9 hB hw4
  sep_apply (c1m_wallAssn x)
  rcases x with ⟨G, hG, pp, hp5, σ, hσ, H, hH, W, rem, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt,
    hp0⟩
  dsimp only at hNK hg hQ ht hl hHH h1 h2 h3 h4 h5 h6 h7 h8 h9 hB hw4 ⊢
  apply c1m_hide_post; intro Q' hQ'
  have hpre := c1m_budget_pre C_disk pp σ G
  wr_set B := lemma131Budget C_disk pp σ G with hBdef
  wr_set sz := l131SliceSpace (wallStateHeight pp σ) G.n G.m with hsz
  wr_set BCA := claim13ABudget C_disk pp G with hBCA
  clear_value B sz BCA
  have hK : C1mWallFits w W g oh vh ov vv ohe hE ove vE bt :=
    ⟨hg, hHH, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  clear hg hHH h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨remAfter, hremAfter⟩ : ∃ r, B + rem = 74 + sz + BCA + r :=
    ⟨B + rem - (74 + sz + BCA), by wr_omega⟩
  sep_apply (c1m_free_split6 hp0 sz (19 + BCA + remAfter) (B + rem) (by wr_omega))
  sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (c1m_list_eq (hp0 + 23)
    (c1m_inW_slice G hG pp σ H hH W g oh vh ov vv ohe hE ove vE bt hp0))
  sep_step; sep_step; sep_step
  obtain ⟨hg, hHH, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hK
  sep_step from ((⟨G, hG, pp, σ, H, hH, W, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp0⟩ :
    L131SliceInput), hp0 + 23, hp0 + 23 + 20 + 10 + 2, hp0 + 23 + 20)
  have hK : C1mWallFits w W g oh vh ov vv ohe hE ove vE bt :=
    ⟨hg, hHH, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  clear hHH h1 h2 h3 h4 h5 h6 h7 h8 h9
  wr_set nH := wallStateHeight pp σ * (2 * wallStateHeight pp σ - 1) with hnH
  wr_set nV := (wallStateHeight pp σ - 1) * (2 * wallStateHeight pp σ) with hnV
  wr_set nB := wallStateHeight pp σ * (2 * wallStateHeight pp σ) with hnB
  wr_set dOH := hp0 + 23 + 20 + 10 + 2 + 18 with hdOH
  wr_set dVH := dOH + (nH + 1) with hdVH
  wr_set dOHE := dVH + (G.n + G.m + 2) with hdOHE
  wr_set dHE := dOHE + (nH + 1) with hdHE
  wr_set dBT := dHE + G.m with hdBT
  wr_set dOV := dBT + nB with hdOV
  wr_set dVV := dOV + (nV + 1) with hdVV
  wr_set dOVE := dVV + (G.n + G.m + 2) with hdOVE
  wr_set dVE := dOVE + (nV + 1) with hdVE
  wr_set pBufCA := hp0 + 23 + 20 + 10 + 2 + l131SliceSpace (wallStateHeight pp σ) G.n G.m
    with hpBufCA
  clear_value nH nV nB dOH dVH dOHE dHE dBT dOV dVV dOVE dVE pBufCA
  sep_step from (⟨G, hG, pp, σ, H, hσ, W.properSubwallAt (wallStateHeight_odd pp σ)
    (wallStateHeight_ge_three pp σ) hH, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp0, dOH, dVH,
    dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pBufCA, remAfter⟩ : L131RunCAInput)
  subst hpW0
  have hT := c1m_time_pre C_disk pp σ G
  have hBNM : B = lemma131SpaceNM C_disk pp σ G.n G.m + lemma131TimeNM C_disk pp σ G.n G.m +
      1000 := by rw [hBdef]; rfl
  have hFF : L131FinFacts w C_disk
      ⟨G, hG, pp, hp5, σ, hσ, H, hH, W, rem, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp0, dOH,
        dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pBufCA, remAfter⟩
      vCA zCnt pZList pMz flatCnt pOutTbl Z zList mz outTbl slots := by
    unfold L131FinFacts
    dsimp only
    exact ⟨hNK, hw4, hQ, by wr_omega, hpBufCA, by wr_omega, hg, by subst hnH; exact h_3,
      by subst hnH; exact h_4, by subst hnH; exact h_5, by subst hnH; exact h_6,
      by subst hnV; exact h_7, by subst hnV; exact h_8, by subst hnV; exact h_9,
      by subst hnV; exact h_10, by subst hnB; wr_omega, h, h_12, h_13, h_14, h_15, h_16, h_17, h_18,
      h_19, h_20, h_21, h_22, h_25, h_26⟩
  sep_step from (⟨G, hG, pp, hp5, σ, hσ, H, hH, W, rem, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt,
    hp0, dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pBufCA, remAfter⟩ : L131FinIn)
  subst hQ'
  sep_step

end MinorDecomp.Wall
