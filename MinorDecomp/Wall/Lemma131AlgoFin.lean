module

public import MinorDecomp.Wall.Lemma131AlgoRest
import MinorDecomp.Wram.FastArithHook

/-!
# The second half of the program of Lemma 13.1

The program of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
runs Claim 13.A on the `Q × Q` wall `W₀`, then stages 2 to 4C on the first flat subwall that
Claim 13.A found. This file proves the second half, `l131TopFin`: it reads the output of Claim 13.A
and runs stages 2 to 4C (`l131TopRest`, `Lemma131AlgoRest.lean`). Its post is the post of the whole
program (`l131TopSpec`). The first half is in `Lemma131Algo.lean`.

The proof is split in two halves only to keep each proof small.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-- Read the pointer of the output of Claim 13.A and the pointer of its table, then run stages 2
to 4C. -/
wram_def l131TopFin (restP : ℕ) (pIn, pW0, pOut, vCA, hp) {
  pCAHp := mem[pOut + 0]
  pOutTbl := mem[pCAHp + 4]
  vEnd := restP(pIn, pW0, pCAHp, pOutTbl, vCA, hp)
  return vEnd
}

/-- The input of `l131TopFin`: the input of the whole program, the pointers of `W₀` (`dOH` to
`dBT`), the start `pBufCA` of the memory of Claim 13.A, and the free memory `remAfter` after it. -/
structure L131FinIn where
  G : Graph
  hG : G.IsValid
  p : ℕ
  hp5 : 5 ≤ p
  σ : ℕ
  hσ : 10 ≤ σ
  H : ℕ
  hH : wallStateHeight p σ ≤ H
  W : Wall G H H
  (rem g oh vh ov vv ohe hE ove vE bt hp : ℕ)
  (dOH dVH dOHE dHE dOV dVV dOVE dVE dBT pBufCA remAfter : ℕ)

/-- The facts that the first half of the program knows after Claim 13.A: the facts of the pre of
`l131TopSpec` that the second half uses, where the memory of Claim 13.A starts, the bounds of the
pointers of `W₀`, and the post of Claim 13.A (`l131Phase1RunCASpec`). -/
def L131FinFacts (w C_disk : ℕ) (y : L131FinIn) (vCA zCnt pZList pMz flatCnt pOutTbl : ℕ)
    (Z : Finset ℕ) (zList mz outTbl : List ℕ) (slots : List FlatRendSlot) : Prop :=
  let Q := wallStateHeight y.p y.σ
  let W₀ := y.W.properSubwallAt (wallStateHeight_odd y.p y.σ) (wallStateHeight_ge_three y.p y.σ)
    y.hH
  let B := lemma131Budget C_disk y.p y.σ y.G
  ¬ (Wall.completeGraph y.p).HasMinor y.G ∧ 4 < 2 ^ w ∧ Q < 2 ^ w ∧
  y.hp + B + y.rem < 2 ^ w ∧
  y.pBufCA = y.hp + 23 + 20 + 10 + 2 + l131SliceSpace Q y.G.n y.G.m ∧
  B + y.rem = 74 + l131SliceSpace Q y.G.n y.G.m + claim13ABudget C_disk y.p y.G + y.remAfter ∧
  y.g + y.G.encode.length < 2 ^ w ∧
  y.dOH + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
  y.dVH + start (wallHorizVerts W₀) (Q * (2 * Q - 1)) < 2 ^ w ∧
  y.dOHE + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
  y.dHE + start (wallHorizEdges W₀) (Q * (2 * Q - 1)) < 2 ^ w ∧
  y.dOV + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
  y.dVV + start (wallVertVerts W₀) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
  y.dOVE + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
  y.dVE + start (wallVertEdges W₀) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
  y.dBT + Q * (2 * Q) < 2 ^ w ∧
  vCA ≤ y.pBufCA + 19 + claim13ABudget C_disk y.p y.G ∧
  pZList + zList.length < 2 ^ w ∧ pMz + y.G.n < 2 ^ w ∧ pOutTbl + outTbl.length < 2 ^ w ∧
  zCnt ≤ y.p.choose 2 ∧ Z.card = zCnt ∧ (∀ v ∈ Z, v < y.G.n) ∧
  zList.length = y.p.choose 2 ∧
  (∀ i : Fin zCnt, zList.getD i.1 0 ∈ Z) ∧
  Function.Injective (fun i : Fin zCnt => zList.getD i.1 0) ∧
  mz.length = y.G.n ∧ (∀ v < y.G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z) ∧
  outTbl.length = 4 * (y.p * y.p) ∧
  ∃ sel : Fin flatCnt → Fin (claim13AT y.p),
    StrictMono sel ∧
    FlatOutTblValid y.p (6 * y.σ + 21) flatCnt sel slots outTbl ∧
    (∀ (i : Fin flatCnt) (hi : i.1 < slots.length),
      ∃ hdz : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * y.σ + 21) W₀ (sel i)).verts
          (Z : Set ℕ),
        FlatRendSlotValid w C_disk (by wr_omega : 3 ≤ 6 * y.σ + 21) W₀ Z (sel i) hdz
          (slots[i.1]'hi)) ∧
    (¬ (Wall.completeGraph y.p).HasMinor y.G → flatCnt = y.p ^ 2)

/-- Word-RAM specification of `l131TopFin`.

* **Arguments:** `[hp + 23, hp + 43, hp + 53, vCA, hp]`: the `20` input words, the pointers of
  `W₀`, the output of Claim 13.A, the end of the memory of Claim 13.A, and `hp`.
* **Precondition:** the state of memory after Claim 13.A (the post of `l131Phase1RunCASpec`), the
  `23` free words of the header at `hp` and the input wall; the facts `L131FinFacts`; the credits
  of the time of `lemma131TimeNM` left after the slice and Claim 13.A.
* **Postcondition:** the post of the whole program (`l131TopSpec`). -/
def l131TopFinSpec (w C_disk : ℕ) : Spec L131FinIn where
  pre := fun y args =>
    let s : L131RunCAInput := ⟨y.G, y.hG, y.p, y.σ, y.H, y.hσ,
      y.W.properSubwallAt (wallStateHeight_odd y.p y.σ) (wallStateHeight_ge_three y.p y.σ) y.hH,
      y.g, y.oh, y.vh, y.ov, y.vv, y.ohe, y.hE, y.ove, y.vE, y.bt, y.hp, y.dOH, y.dVH, y.dOHE,
      y.dHE, y.dOV, y.dVV, y.dOVE, y.dVE, y.dBT, y.pBufCA, y.remAfter⟩
    let Q := wallStateHeight y.p y.σ
    ⨆ (vCA : ℕ) (zCnt : ℕ) (pZList : ℕ) (pMz : ℕ) (flatCnt : ℕ) (pOutTbl : ℕ) (Z : Finset ℕ)
      (zList : List ℕ) (mz : List ℕ) (outTbl : List ℕ) (slots : List FlatRendSlot),
      ⌜args = [y.hp + 23, y.hp + 23 + 20, y.hp + 23 + 20 + 10, vCA, y.hp] ∧
        L131FinFacts w C_disk y vCA zCnt pZList pMz flatCnt pOutTbl Z zList mz outTbl slots⌝ *
      Assn.free y.hp 23 *
      wallReadAssn y.oh y.vh y.ohe y.hE y.ov y.vv y.ove y.vE y.bt y.H
        (wallHorizVerts y.W) (wallHorizEdges y.W) (wallVertVerts y.W) (wallVertEdges y.W)
        (wallBranchTable y.W) *
      Assn.list (y.hp + 23) s.inWords * Assn.list (y.hp + 23 + 20) s.w0Words *
      Assn.list (y.hp + 23 + 20 + 10) [y.pBufCA + 19, vCA] *
      Assn.list y.g y.G.encode *
      wallReadAssn y.dOH y.dVH y.dOHE y.dHE y.dOV y.dVV y.dOVE y.dVE y.dBT Q
        (wallHorizVerts s.W₀) (wallHorizEdges s.W₀) (wallVertVerts s.W₀) (wallVertEdges s.W₀)
        (wallBranchTable s.W₀) *
      (y.pBufCA + 19 ↦ zCnt) * (y.pBufCA + 19 + 1 ↦ pZList) * (y.pBufCA + 19 + 2 ↦ pMz) *
      (y.pBufCA + 19 + 3 ↦ flatCnt) * (y.pBufCA + 19 + 4 ↦ pOutTbl) *
      Assn.list pZList zList * Assn.list pMz mz * Assn.list pOutTbl outTbl *
      flatRenditionsAssn (deleteVertsGraph y.G Z) slots *
      Assn.free vCA y.remAfter *
      $ ((lemma131TimeNM C_disk y.p y.σ y.G.n y.G.m - l131SliceCost Q y.G.n y.G.m -
        (claim13ABudget C_disk y.p y.G + 700) : ℕ) : ℤ)
  post := fun y _ v =>
    (l131TopSpec w C_disk).post ⟨y.G, y.hG, y.p, y.hp5, y.σ, y.hσ, y.H, y.hH, y.W, y.rem, y.g, y.oh,
      y.vh, y.ov, y.vv, y.ohe, y.hE, y.ove, y.vE, y.bt, y.hp⟩
      (L131TopInput.args ⟨y.G, y.hG, y.p, y.hp5, y.σ, y.hσ, y.H, y.hH, y.W, y.rem, y.g, y.oh,
        y.vh, y.ov, y.vv, y.ohe, y.hE, y.ove, y.vE, y.bt, y.hp⟩) v

end

private lemma c1f_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

/-- The memory of stages 2 to 4C is the memory after Claim 13.A in `lemma131_totalSpace_le`, at
the largest sizes. -/
private lemma c1f_restSpace_eq (u : L131Stage2Input) :
    l131RestSpace u = l131PostCASpace u.G.n u.G.m u.σ u.origE.length u.s₀.R.encode.length
      u.s₀.R.cells.length (4 * u.s₀.R.encode.length) (4 * u.s₀.R.encode.length) u.G.n u.G.n
      u.s₀.R.cells.length u.s₀.R.cells.length := by
  simp only [l131RestSpace, l131TailSpace, l131PostCASpace, l131Stage2Space, l131Stage2ASpace,
    l131Stage3ASpace, l131Stage3BSpace, l131Stage4ASpace, l131Stage4BSpace, l131S4CSpace]
  wr_omega

/-- The time of stages 2 to 4C is the time after Claim 13.A in `lemma131_totalTime_le`, at the
largest sizes, less `1000` steps. -/
private lemma c1f_restCost_le (u : L131Stage2Input) :
    l131RestCost u + 1000 ≤ l131PostCATime u.G.n u.G.m u.σ u.zCnt u.origE.length
      u.s₀.R.encode.length u.s₀.R.map.F u.s₀.R.cells.length u.M_fin.F
      (4 * u.s₀.R.encode.length) (4 * u.s₀.R.encode.length) u.G.n u.G.n u.s₀.R.cells.length
      u.s₀.R.encode.length u.s₀.R.encode.length u.s₀.R.cells.length u.s₀.R.encode.length
      u.s₀.R.encode.length u.G.n u.G.m u.G.m := by
  simp only [l131RestCost, l131TailCost, l131PostCATime, l131Stage2Cost, l131Stage2ACost, l131Stage2BCost,
    l131Stage3ACost, l131Stage3BCost, l131Stage3BHiCost, l131Stage4ACost, l131Stage4AHiCost,
    l131Stage4BCost, l131Stage4BHiCost, l131S4CCost]
  wr_omega

/-- The memory and the time of the whole program fit in the space and the time of
`lemma131BudgetNM`. -/
private lemma c1f_budget (C_disk : ℕ) {u : L131Stage2Input}
    (hF : u.M_fin.F ≤ 4 * u.s₀.R.encode.length)
    (hrB : u.s₀.R.encode.length ≤ flatTestCoreBudgetNM C_disk u.G.n u.G.m)
    (hz : u.zCnt ≤ u.p.choose 2) :
    74 + l131SliceSpace (wallStateHeight u.p u.σ) u.G.n u.G.m + claim13ABudget C_disk u.p u.G +
        l131RestSpace u ≤ lemma131SpaceNM C_disk u.p u.σ u.G.n u.G.m ∧
      l131SliceCost (wallStateHeight u.p u.σ) u.G.n u.G.m + (claim13ABudget C_disk u.p u.G + 700) +
        l131RestCost u + 1000 ≤ lemma131TimeNM C_disk u.p u.σ u.G.n u.G.m := by
  have hoe : u.origE.length ≤ u.G.m :=
    le_trans (subOrigE_length_le _ _) (List.length_filter_le _ _)
  have hnC := rendition_cells_le_enc u.s₀.R
  have hf0 := rendition_F_le_enc u.s₀.R
  have hS := lemma131_totalSpace_le C_disk u.p u.σ u.G.n u.G.m u.origE.length
    u.s₀.R.encode.length u.s₀.R.cells.length (4 * u.s₀.R.encode.length)
    (4 * u.s₀.R.encode.length) u.G.n u.G.n u.s₀.R.cells.length u.s₀.R.cells.length
    (by have := wallStateHeight_ge_three u.p u.σ; wr_omega) hrB hoe hnC le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl
  have hT := lemma131_totalTime_le C_disk u.p u.σ u.G.n u.G.m u.zCnt u.origE.length
    u.s₀.R.encode.length u.s₀.R.map.F u.s₀.R.cells.length u.M_fin.F
    (4 * u.s₀.R.encode.length) (4 * u.s₀.R.encode.length) u.G.n u.G.n u.s₀.R.cells.length
    u.s₀.R.encode.length u.s₀.R.encode.length u.s₀.R.cells.length u.s₀.R.encode.length
    u.s₀.R.encode.length u.G.n u.G.m u.G.m (le_trans hz (c1_p_choose_two_le_Q2 u.p u.σ)) hrB
    hoe (by wr_omega) hnC hF le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl
  have hRS := c1f_restSpace_eq u
  have hRC := c1f_restCost_le u
  dsimp only at hS hT
  unfold claim13ABudget
  wr_omega

/-- The traced map of stage 3A has at most `4` flags per word of the rendition. -/
private lemma c1f_MfinF (u : L131Stage2Input) : u.M_fin.F ≤ 4 * u.s₀.R.encode.length :=
  M_fin_F_le_four_enc (R_ind := u.s₀.R) (by
    have h1 : u.R0.map.F = u.s₀.R.map.F := rfl
    have h2 : u.R0.cells.length = u.s₀.R.cells.length := by
      simp [L131Stage2Input.R0, relabelRendToCompass]
    have h3 := (diskRefineFold_F_le u.M₀ u.R0.cells u.iCore u.R0.cells.length).2
    have h4 : u.M₀.F = u.R0.map.F := rfl
    have h5 : u.M_fin.F = (diskRefineFold u.M₀ u.R0.cells u.iCore u.R0.cells.length).F := rfl
    wr_omega)

/-- The height `6σ + 21` of the subwalls of Claim 13.A and the rows of a subwall are small next
to `Q`. -/
private lemma c1f_h_lt (p σ a : ℕ) (ha : a < claim13AT p) :
    4 * (6 * σ + 21) + 4 < wallStateHeight p σ ∧
      claim13AR0 p (6 * σ + 21) a + 2 + 4 * σ + 11 ≤ wallStateHeight p σ ∧
      2 * σ + 14 < wallStateHeight p σ := by
  have h1 := claim13AR0_add_le p (6 * σ + 21) a ha
  have h2 := claim13AHeight_sub_one_ge p (6 * σ + 21)
  have h3 : 4 * (6 * σ + 21) + 12 ≤ claim13AStep p (6 * σ + 21) := by unfold claim13AStep; wr_omega
  have h4 : claim13AStep p (6 * σ + 21) ≤ (claim13AT p + 1) * claim13AStep p (6 * σ + 21) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hQ : wallStateHeight p σ = claim13AHeight p (6 * σ + 21) := rfl
  wr_omega

/-- The pointers of `W₀` in memory, written out. -/
private lemma c1f_w0_assn (a : ℕ) (s : L131RunCAInput) : Assn.list a s.w0Words =
    Assn.list a [s.dOH, s.dVH, s.dOHE, s.dHE, s.dOV, s.dVV, s.dOVE, s.dVE, s.dBT, s.pBufCA] := rfl

/-- The first output of Claim 13.A, split off the others. -/
private lemma c1f_slots_cons (Gd : Graph) (s : FlatRendSlot) (ss : List FlatRendSlot) :
    flatRenditionsAssn Gd (s :: ss) = flatRenditionAssn Gd s * flatRenditionsAssn Gd ss := rfl

/-- The facts of the pre of stage 2 for the first flat subwall `a₀` that Claim 13.A found, from
the facts of the post of Claim 13.A and the bounds of the memory. -/
private lemma c1f_s2facts {w : ℕ} (G : Graph) (hG : G.IsValid) (pp σ H : ℕ) (hσ : 10 ≤ σ)
    (W₀ : Wall G (wallStateHeight pp σ) (wallStateHeight pp σ)) (Z : Finset ℕ)
    (a₀ : Fin (claim13AT pp))
    (hdz : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a₀).verts (Z : Set ℕ))
    (s₀ : FlatRendSlot)
    (hFT : FlatTestResult
      ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a₀).toDeleteVerts hdz)
      s₀.M_comp s₀.B (some s₀.R))
    (zCnt : ℕ) (zList mz outTbl : List ℕ)
    (g oh vh ov vv ohe hE ove vE bt hp0 dOH dVH dOHE dHE dOV dVV dOVE dVE dBT pBufCA remAfter
      pZList pMz pW0 pOutTbl vCA nH nV nB : ℕ)
    (hnH : nH = wallStateHeight pp σ * (2 * wallStateHeight pp σ - 1))
    (hnV : nV = (wallStateHeight pp σ - 1) * (2 * wallStateHeight pp σ))
    (hnB : nB = wallStateHeight pp σ * (2 * wallStateHeight pp σ))
    (hw : 1 < 2 ^ w) (hQ : wallStateHeight pp σ < 2 ^ w)
    (hh : 4 * (6 * σ + 21) + 4 < wallStateHeight pp σ)
    (h3 : dOH + nH + 1 < 2 ^ w) (h4 : dVH + start (wallHorizVerts W₀) nH < 2 ^ w)
    (h5 : dOHE + nH + 1 < 2 ^ w) (h6 : dHE + start (wallHorizEdges W₀) nH < 2 ^ w)
    (h7 : dOV + nV + 1 < 2 ^ w) (h8 : dVV + start (wallVertVerts W₀) nV < 2 ^ w)
    (h9 : dOVE + nV + 1 < 2 ^ w) (h10 : dVE + start (wallVertEdges W₀) nV < 2 ^ w)
    (hbt : dBT + nB < 2 ^ w) (hot0 : 4 ≤ outTbl.length)
    (hot1 : outTbl.getD 1 0 = claim13AR0 pp (6 * σ + 21) a₀.1 + 2)
    (hot2 : outTbl.getD 2 0 = claim13AJ0 pp (6 * σ + 21) + 2)
    (hot3 : outTbl.getD 3 0 = s₀.slotPtr)
    (hzL : zCnt ≤ zList.length) (hzmem : ∀ i : Fin zCnt, zList.getD i.1 0 ∈ Z)
    (hZlt : ∀ v ∈ Z, v < G.n) (hmzL : mz.length = G.n)
    (hmz : ∀ v < G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z)
    (hpIn : hp0 + 23 + 20 < 2 ^ w) (hpW0 : pW0 + 10 < 2 ^ w) (hpCA : pBufCA + 19 + 5 < 2 ^ w)
    (hpOT : pOutTbl + outTbl.length < 2 ^ w) (hs7 : s₀.slotPtr + 7 < 2 ^ w)
    (hsOut : s₀.outPtr + s₀.R.encode.length < 2 ^ w)
    (hsOV : s₀.ovPtr + (inducedOrigV (deleteVertsGraph G Z) s₀.M_comp).length < 2 ^ w)
    (hsOE : s₀.oePtr + (inducedOrigE (deleteVertsGraph G Z) s₀.M_comp).length < 2 ^ w)
    (hg : g + G.encode.length < 2 ^ w) (hpZ : pZList + zList.length < 2 ^ w)
    (hpMz : pMz + G.n < 2 ^ w) :
    L131S2Facts w ⟨G, hG, pp, σ, H, hσ, W₀, Z, a₀, hdz, s₀, hFT, zCnt, zList, mz, outTbl,
      L131RunCAInput.inWords ⟨G, hG, pp, σ, H, hσ, W₀, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp0,
        dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pBufCA, remAfter⟩,
      g, pZList, pMz, hp0 + 23, pW0, pBufCA + 19, pOutTbl, pBufCA, vCA,
      dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT⟩ := by
  subst hnH hnV hnB
  unfold L131S2Facts
  refine ⟨hw, rfl, rfl, rfl, rfl, hot0, hot1, hot2, hot3, hzL,
    fun t ht => hZlt _ (hzmem ⟨t, ht⟩), hmzL, hmz, ?_, hpIn, hpW0, hpCA, hpOT, hs7, hsOut, hsOV,
    hsOE, hg, hpZ, hpMz⟩
  unfold WallDesc.Fits L131Stage2Input.d
  dsimp only
  exact ⟨by have := wallStateHeight_ge_three pp σ; wr_omega, wallBranchTable_length W₀, by wr_omega,
    h3, h4, h5, h6, h7, h8, h9, h10, hbt⟩

/-- The output of stage 4C in memory, written out. -/
private lemma c1f_outAssn_eq (s : L131Stage3BInput) (o4 : L131Stage4AOut s) (hp : ℕ) {hW : ℕ}
    (C_work : Fin s.u.σ → Cycle) (P_work : Fin s.u.σ → Path)
    (rows : Fin (3 * s.u.σ + 4) → Fin hW)
    (pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork pRows : ℕ) :
    l131OutAssn s o4 hp C_work P_work rows pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork pRows =
      Assn.list s.u.pG s.u.G.encode * Assn.list s.u.pZList s.u.zList * Assn.list s.u.pMz s.u.mz *
      Assn.list hp (l131Header s.u.zCnt s.u.pZList s.u.pMz
        pRsph s.o.R_sph.encode.length pGws s.o.Γ_work_sph.length s.o.f_e.1 s.o.f_ext.1
        pSwork o4.S_work.encode.length pRwork o4.R_work.encode.length
        pVsW o4.vs_work.length pEW o4.edges_work.length
        pCwork (encodeCycles (List.ofFn C_work)).length
        pPwork (Transaction.encode ⟨List.ofFn P_work⟩).length pRows) *
      Assn.list pRsph s.o.R_sph.encode * Assn.list pGws (s.o.Γ_work_sph.map Fin.val) *
      Assn.list pSwork o4.S_work.encode * Assn.list pRwork o4.R_work.encode *
      Assn.list pVsW o4.vs_work * Assn.list pEW (o4.edges_work.map Fin.val) *
      Assn.list pCwork (encodeCycles (List.ofFn C_work)) *
      Assn.list pPwork (Transaction.encode ⟨List.ofFn P_work⟩) *
      Assn.list pRows (encList (List.ofFn fun m => (rows m).1)) := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- `l131TopFin` meets `l131TopFinSpec`. Claim 13.A found `p²` flat subwalls, since `K_p` is not a
minor of `G`. The proof takes the first one, `a₀ = sel 0`, with its rendition `s₀`, builds the
input of stage 2 for it, and runs stages 2 to 4C (`l131TopRest`). Their output is the output of the
whole program. -/
public theorem l131TopFin_meets {w C_disk : ℕ} {p : Program} {f restP : ℕ}
    (hp : p.procs[f]? = some (l131TopFin restP))
    (hRest : Meets w p restP ((l131RestSpec w).withCost fun x _ => l131RestCost x.u)) :
    Meets w p f (l131TopFinSpec w C_disk) := by
  sep_enter y with hF
  rcases y with ⟨G, hG, pp, hp5, σ, hσ, H, hH, W, rem, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt,
    hp0, dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pBufCA, remAfter⟩
  unfold L131FinFacts at hF
  dsimp only at hF ⊢
  obtain ⟨hNK, hw4, hQ, hB, hpBufCA, hremAfter, hg, h3, h4, h5, h6, h7, h8, h9, h10, hbt, hvCA,
    hpZ, hpMz, hpOT, hzc, hZcard, hZlt, hzl, hZmem, hZinj, hmzL, hmz, hotL, hsel⟩ := hF
  apply c1f_hide_post; intro Q' hQ'
  sep_step
  simp only [List.getElem_cons_zero] at hpCAHp
  subst hpCAHp
  sep_step
  obtain ⟨sel, -, ⟨hslLen, hOTi⟩, hSlots, hflat⟩ := hsel
  have h0 : 0 < flatCnt := by rw [hflat hNK]; exact Nat.pow_pos (by wr_omega)
  obtain ⟨s₀, rest, rfl⟩ : ∃ s₀ rest, slots = s₀ :: rest := by
    cases slots with
    | nil => simp only [List.length_nil] at hslLen; wr_omega
    | cons s₀ rest => exact ⟨s₀, rest, rfl⟩
  have hi0 : (⟨0, h0⟩ : Fin flatCnt).1 < (s₀ :: rest).length := by simp
  obtain ⟨hdz, hSV⟩ := hSlots ⟨0, h0⟩ hi0
  have hT0 := hOTi ⟨0, h0⟩ hi0
  simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add] at hSV hT0
  obtain ⟨-, -, hot1, hot2, hot3⟩ := hT0
  obtain ⟨-, fv1, fv2, fv3, fv4, fv5, fv6, hFT⟩ := hSV
  clear hSlots hOTi hflat
  have hdw : (diskWords (some s₀.R)).length = s₀.R.encode.length := rfl
  have hrB : s₀.R.encode.length ≤ flatTestCoreBudgetNM C_disk G.n G.m := by wr_omega
  obtain ⟨hhl1, hhl2, hhl3⟩ := c1f_h_lt pp σ (sel ⟨0, h0⟩).1 (sel ⟨0, h0⟩).2
  obtain ⟨hr0le, hr0sub⟩ := candSubwallInterior_rowVerts_subset_W hσ hH W (sel ⟨0, h0⟩)
  have hBCA : 100 ≤ claim13ABudget C_disk pp G := by
    unfold claim13ABudget claim13ABudgetNM; wr_omega
  have hBNM : lemma131Budget C_disk pp σ G = lemma131SpaceNM C_disk pp σ G.n G.m +
      lemma131TimeNM C_disk pp σ G.n G.m + 1000 := rfl
  have hS2 := c1f_s2facts (w := w) G hG pp σ H hσ (W.properSubwallAt (wallStateHeight_odd pp σ)
    (wallStateHeight_ge_three pp σ) hH) Z (sel ⟨0, h0⟩) hdz s₀ hFT zCnt zList mz outTbl g oh vh
    ov vv ohe hE ove vE bt hp0 dOH dVH dOHE dHE dOV dVV dOVE dVE dBT pBufCA remAfter pZList pMz
    (hp0 + 23 + 20) pOutTbl vCA _ _ _ rfl rfl rfl (by wr_omega) hQ hhl1 h3 h4 h5 h6 h7 h8 h9 h10 hbt
    (by rw [hotL]; have := Nat.mul_le_mul hp5 hp5; wr_omega) hot1 hot2 hot3 (by wr_omega)
    hZmem hZlt hmzL hmz (by wr_omega) (by wr_omega) (by wr_omega) hpOT (by wr_omega) (by wr_omega) (by wr_omega)
    (by wr_omega) hg hpZ hpMz
  have hMF := c1f_MfinF ⟨G, hG, pp, σ, H, hσ, W.properSubwallAt (wallStateHeight_odd pp σ)
      (wallStateHeight_ge_three pp σ) hH, Z, sel ⟨0, h0⟩, hdz, s₀, hFT, zCnt, zList, mz, outTbl,
      L131RunCAInput.inWords ⟨G, hG, pp, σ, H, hσ, W.properSubwallAt (wallStateHeight_odd pp σ)
      (wallStateHeight_ge_three pp σ) hH, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp0, dOH, dVH,
      dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pBufCA, remAfter⟩, g, pZList, pMz, hp0 + 23,
      hp0 + 23 + 20, pBufCA + 19, pOutTbl, pBufCA, vCA, dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE,
      dBT⟩
  obtain ⟨hbS, hbT⟩ := c1f_budget C_disk hMF hrB hzc
  dsimp only at hbS hbT
  have hsig : 2 * σ + 14 < 2 ^ w := by wr_omega
  have hrInt : claim13AR0 pp (6 * σ + 21) (sel ⟨0, h0⟩).1 + 2 + 4 * σ + 11 < 2 ^ w := by wr_omega
  have hEw : vCA + remAfter < 2 ^ w := by wr_omega
  have hRS : vCA + l131RestSpace ⟨G, hG, pp, σ, H, hσ, W.properSubwallAt (wallStateHeight_odd pp σ)
      (wallStateHeight_ge_three pp σ) hH, Z, sel ⟨0, h0⟩, hdz, s₀, hFT, zCnt, zList, mz, outTbl,
      L131RunCAInput.inWords ⟨G, hG, pp, σ, H, hσ, W.properSubwallAt (wallStateHeight_odd pp σ)
      (wallStateHeight_ge_three pp σ) hH, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp0, dOH, dVH,
      dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pBufCA, remAfter⟩, g, pZList, pMz, hp0 + 23,
      hp0 + 23 + 20, pBufCA + 19, pOutTbl, pBufCA, vCA, dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE,
      dBT⟩ ≤ vCA + remAfter := by wr_omega
  sep_apply (c1f_w0_assn (hp0 + 23 + 20) _)
  sep_apply (c1f_slots_cons (deleteVertsGraph G Z) s₀ rest)
  sep_step from (⟨⟨G, hG, pp, σ, H, hσ, W.properSubwallAt (wallStateHeight_odd pp σ)
      (wallStateHeight_ge_three pp σ) hH, Z, sel ⟨0, h0⟩, hdz, s₀, hFT, zCnt, zList, mz, outTbl,
      L131RunCAInput.inWords ⟨G, hG, pp, σ, H, hσ, W.properSubwallAt (wallStateHeight_odd pp σ)
      (wallStateHeight_ge_three pp σ) hH, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp0, dOH, dVH,
      dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pBufCA, remAfter⟩, g, pZList, pMz, hp0 + 23,
      hp0 + 23 + 20, pBufCA + 19, pOutTbl, pBufCA, vCA, dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE,
      dBT⟩, hp0, H, W, hr0le, hr0sub, vCA + remAfter⟩ : L131RestIn)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hAll⟩ :=
    (by assumption : L131OutFacts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  dsimp only at b1 b2 b3 b4 b5 b6 b7 b8 b9 hAll
  clear hS2 hMF hrInt hsig hRS h3 h4 h5 h6 h7 h8 h9 h10 hbt hot1 hot2 hot3 hmz
  sep_apply (c1f_outAssn_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  sep_apply (c1_free_cut vEnd rem (vCA + remAfter) (by wr_omega))
  simp only [l131TopFinSpec, l131TopSpec, L131TopInput.args, L131TopInput.wallAssn, l131TopOutAssn,
    L131TopRes.encC, L131TopRes.encP, L131TopRes.encR] at hQ'
  subst hQ'
  sep_step
  sep_exists (⟨Z, zCnt, zList, o.R_sph, o.Γ_work_sph, o.f_e, o.f_ext, o4.S_work, o4.R_work,
    o4.vs_work, o4.edges_work, C_work, P_work, rows, hZlt, hZcard, hzc, hZmem, hZinj, hAll⟩ :
    L131TopRes ⟨G, hG, pp, hp5, σ, hσ, H, hH, W, rem, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp0⟩),
    pZList, pMz, pRsph, pGws, pSwork, pRwork, pVsW, pEW, pCwork, pPwork, pRows
  · exact b2
  · exact hrInt

end MinorDecomp.Wall

