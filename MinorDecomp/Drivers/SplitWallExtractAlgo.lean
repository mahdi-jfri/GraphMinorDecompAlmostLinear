module

public import MinorDecomp.Drivers.SplitWallExtractStages
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Top-level wall extractor and module (`SplitWallExtractAlgo`)

Completes `extractWall_meets` (stages 1 & 2 plus address setup) and packages the complete
deterministic wall-extraction module `wallExtractMod` with `wallExtractMod_meets`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

private lemma ew_se_of_prod_eq' {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs₁ Hs₂ : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : Hs₁.prod = Hs₂.prod) (hse : SE w p names l c Hs₂ s Q) :
    SE w p names l c Hs₁ s Q := by
  unfold SE at *; rwa [h]

private lemma ew_reord_2_to_3 {A1 A2 A3 A4 A5 A6 : List Assn} :
    (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6).prod =
    (A4 ++ A1 ++ A5 ++ A2 ++ A6 ++ A3).prod := by
  simp only [List.prod_append]; ac_rfl

private lemma ew_reord_1_to_2 {A1 A2 A3 A4 A5 A6 A7 A8 A9 : List Assn} :
    (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7 ++ A8 ++ A9).prod =
    (A1 ++ A3 ++ A5 ++ A8 ++ A2 ++ A6 ++ A9 ++ A7 ++ A4).prod := by
  simp only [List.prod_append]; ac_rfl

private lemma ew_reord_0_to_1 {A1 A2 A3 : List Assn} :
    (A1 ++ A2 ++ A3).prod = (A1 ++ A3 ++ A2).prod := by
  simp only [List.prod_append]; ac_rfl

private lemma we_free_split_free (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  rw [Assn.free, Assn.free, Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

/-- One-shot split of `Assn.free h (wallExtractSpace n Q)` into all 19 scratch regions. -/
private lemma we_free_split19 (h n Q : ℕ) :
    let g2 := 4 * Q * Q; let nWall := 2 * Q * Q; let maxE := 3 * Q * Q
    let gLocSz := 2 + 2 * n; let incSz := 5 * n + nWall
    let bPtrs := h; let tPtrs := bPtrs + g2; let boP := tPtrs + g2
    let cntP := boP + n; let eP := cntP + nWall; let sdP := eP + 3 * nWall
    let cP := sdP + 3 * nWall; let joinIdsP := cP + 3 * nWall; let medP := joinIdsP + maxE
    let a1OffP := medP + nWall; let a1LenP := a1OffP + maxE; let a2OffP := a1LenP + maxE
    let a2LenP := a2OffP + maxE; let poolP := a2LenP + maxE; let locIdP := poolP + 6 * n
    let gLocP := locIdP + n; let bfsBase := gLocP + gLocSz; let curP := bfsBase + 8 * n
    let incTank0 := curP + 2
    Assn.free h (wallExtractSpace n Q) ≤
      Assn.list bPtrs (List.replicate g2 0) * Assn.list tPtrs (List.replicate g2 0) *
      Assn.list boP (List.replicate n 0) * Assn.list cntP (List.replicate nWall 0) *
      Assn.list eP (List.replicate (3 * nWall) 0) * Assn.list sdP (List.replicate (3 * nWall) 0) *
      Assn.list cP (List.replicate (3 * nWall) 0) * Assn.list joinIdsP (List.replicate maxE 0) *
      Assn.list medP (List.replicate nWall 0) *
      Assn.list a1OffP (List.replicate maxE 0) * Assn.list a1LenP (List.replicate maxE 0) *
      Assn.list a2OffP (List.replicate maxE 0) * Assn.list a2LenP (List.replicate maxE 0) *
      Assn.list poolP (List.replicate (6 * n) 0) * Assn.list locIdP (List.replicate n 0) *
      Assn.block gLocP gLocSz * Assn.block bfsBase (8 * n) *
      (curP ↦ 0) * (curP + 1 ↦ 0) * Assn.free incTank0 incSz := by
  intro g2 nWall maxE gLocSz incSz bPtrs tPtrs boP cntP eP sdP cP joinIdsP medP
    a1OffP a1LenP a2OffP a2LenP poolP locIdP gLocP bfsBase curP incTank0
  have hsp : wallExtractSpace n Q = g2 + (g2 + (n + (nWall + (3 * nWall + (3 * nWall + (3 * nWall + (maxE +
      (nWall + (maxE + (maxE + (maxE + (maxE + (6 * n + (n + (gLocSz + (8 * n + (2 + incSz))))))))))))))))) := by
    unfold wallExtractSpace g2 nWall maxE gLocSz incSz; ring
  rw [hsp]
  have hstep : ∀ (p a b : ℕ), Assn.free p (a + b) = Assn.list p (List.replicate a 0) * Assn.free (p + a) b :=
    fun p a b => Assn.free_add p a b
  iterate 18 rw [hstep]
  have h1 : Assn.list gLocP (List.replicate gLocSz 0) ≤ Assn.block gLocP gLocSz :=
    Assn.list_le_block List.length_replicate
  have h2 : Assn.list bfsBase (List.replicate (8 * n) 0) ≤ Assn.block bfsBase (8 * n) :=
    Assn.list_le_block List.length_replicate
  have h3 : Assn.list curP (List.replicate 2 0) = (curP ↦ 0) * (curP + 1 ↦ 0) := by
    simp [List.replicate, Assn.list_cons, Assn.list_nil]
  dsimp only [bPtrs, tPtrs, boP, cntP, eP, sdP, cP, joinIdsP, medP,
    a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP, incTank0] at h1 h2 h3 ⊢
  rw [h3]
  simp only [← mul_assoc]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) h2) le_rfl) le_rfl) le_rfl

/-- Stage 2 of `extractWall_meets`: runs `fillHP` and `fillVP`, initializes `curP`, converts
`incTank0` from `free` to `tank`, and hands off to `extractWall_stage3`. -/
private lemma extractWall_stage2 {w : ℕ} {p : Program} {fillHP fillVP procAllP emitWP Kinc : ℕ}
    (hfillH : Meets w p fillHP ((weFillHorizSpec w).withCost fun s _ => 1100 * (s.base.Q * s.base.Q) + 120))
    (hfillV : Meets w p fillVP ((weFillVertSpec w).withCost fun s _ => 1100 * (s.base.Q * s.base.Q) + 120))
    (hprocAll : Meets w p procAllP ((weProcessAllBranchesSpec w).withCost fun s _ =>
      (2 * Kinc + 1500) * s.J.n + (4 * Kinc + 6000) * (s.Q * s.Q) + 120))
    (hemitW : Meets w p emitWP ((weEmitWallSpec w).withCost fun s _ =>
      300 * s.J.n + 1250 * (s.Q * s.Q) + 120))
    {s : ExtractWallInput} {jPtr wrPtr wOutP h tmp : ℕ} {budget : ℤ} {boOut : List ℕ}
    (hJ : s.J.IsSimple) (hQ : 2 ≤ s.Q) (hRg : s.R.graph = grid (2 * s.Q) (2 * s.Q))
    (hRtop : ∀ c < 2 * s.Q, s.R.labels.getD c [] ≠ []) (hW : s.W_row.IsValid s.J s.Z s.R)
    (hboOutL : boOut.length = s.J.n)
    (hboIn : ∀ v < s.J.n, ∀ u < 2 * s.Q * s.Q, v ∈ s.W_row.branches.getD u [] → boOut.getD v 0 = u)
    (hboOut : ∀ v < s.J.n, (∀ u < 2 * s.Q * s.Q, v ∉ s.W_row.branches.getD u []) →
      boOut.getD v 0 = s.W_row.branches.length)
    (hjFit : jPtr + s.J.encode.length < 2 ^ w) (hspFit : h + wallExtractSpace s.J.n s.Q + s.r < 2 ^ w)
    (hcapF : wallOutCap s.J.n s.Q < 2 ^ w) (h6nF : 6 * s.J.n < 2 ^ w)
    (h8Q : 8 * s.Q * s.Q < 2 ^ w) (hn1F : s.J.n + 1 < 2 ^ w)
    (hbud : ((2 * Kinc + 1805) * s.J.n + (4 * Kinc + 9460) * (s.Q * s.Q) + 650 : ℤ) ≤ budget) :
    let n := s.J.n; let Q := s.Q; let g := 2 * Q; let g2 := 4 * Q * Q
    let nWall := 2 * Q * Q; let maxE := 3 * Q * Q; let gLocSz := 2 + 2 * n
    let incSz := 5 * n + nWall; let sp := wallExtractSpace n Q
    let bPtrs := h; let tPtrs := bPtrs + g2; let boP := tPtrs + g2
    let cntP := boP + n; let eP := cntP + nWall; let sdP := eP + 3 * nWall
    let cP := sdP + 3 * nWall; let joinIdsP := cP + 3 * nWall; let medP := joinIdsP + maxE
    let a1OffP := medP + nWall; let a1LenP := a1OffP + maxE; let a2OffP := a1LenP + maxE
    let a2LenP := a2OffP + maxE; let poolP := a2LenP + maxE; let locIdP := poolP + 6 * n
    let gLocP := locIdP + n; let bfsBase := gLocP + gLocSz; let curP := bfsBase + 8 * n
    let incTank0 := curP + 2
    let tStart := wrPtr + (encLists s.W_row.branches).length
    let jStart := tStart + (encLists s.W_row.branchTrees).length
    SE w p extractWallNames
      [jPtr, Q, wrPtr, wOutP, h, n, g, g2, nWall, maxE,
       bPtrs, tPtrs, boP, cntP, eP, sdP, cP, joinIdsP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase,
       curP, incTank0, tmp, tStart, jStart, jStart + 1, 0, 0, 0]
      budget
      [Assn.list jPtr s.J.encode,
       Assn.block wOutP (wallOutCap n Q), Assn.free (h + sp) s.r,
       Assn.list wrPtr (encLists s.W_row.branches),
       Assn.list tStart (encLists s.W_row.branchTrees),
       jStart ↦ s.W_row.joinEdges.length, Assn.list (jStart + 1) s.W_row.joinEdges,
       Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff wrPtr s.W_row.branches)),
       Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees)),
       Assn.list boP boOut,
       Assn.list cntP (List.replicate nWall 0), Assn.list eP (List.replicate (3 * nWall) 0),
       Assn.list sdP (List.replicate (3 * nWall) 0), Assn.list cP (List.replicate (3 * nWall) 0),
       Assn.list joinIdsP (List.replicate maxE 0), Assn.list medP (List.replicate nWall 0),
       Assn.list a1OffP (List.replicate maxE 0), Assn.list a1LenP (List.replicate maxE 0),
       Assn.list a2OffP (List.replicate maxE 0), Assn.list a2LenP (List.replicate maxE 0),
       Assn.list poolP (List.replicate (6 * n) 0), Assn.list locIdP (List.replicate n 0),
       Assn.block gLocP gLocSz, Assn.block bfsBase (8 * n),
       curP ↦ 0, curP + 1 ↦ 0, Assn.free incTank0 incSz]
      (Stmt.call 33 fillHP [Expr.reg 1, Expr.reg 0, Expr.reg 32, Expr.reg 12, Expr.reg 13, Expr.reg 14, Expr.reg 15, Expr.reg 16, Expr.reg 17] ;;
       Stmt.call 34 fillVP [Expr.reg 1, Expr.reg 33, Expr.reg 0, Expr.reg 32, Expr.reg 12, Expr.reg 13, Expr.reg 14, Expr.reg 15, Expr.reg 16, Expr.reg 17] ;;
       Stmt.store (Expr.reg 27) (Expr.const 0) ;;
       Stmt.store (Expr.bin BinOp.add (Expr.reg 27) (Expr.const 1)) (Expr.reg 28) ;;
       Stmt.call 29 procAllP
         [Expr.reg 8, Expr.reg 0, Expr.reg 10, Expr.reg 11, Expr.reg 13, Expr.reg 14,
          Expr.reg 15, Expr.reg 16, Expr.reg 18, Expr.reg 19, Expr.reg 20, Expr.reg 21,
          Expr.reg 22, Expr.reg 23, Expr.reg 24, Expr.reg 25, Expr.reg 26, Expr.reg 27] ;;
       Stmt.call 35 emitWP
         [Expr.reg 1, Expr.reg 34, Expr.reg 18, Expr.reg 17, Expr.reg 19, Expr.reg 20,
          Expr.reg 21, Expr.reg 22, Expr.reg 23, Expr.reg 3] ;;
       Stmt.ret (Expr.reg 35))
      (fun o _ =>
        ((extractWallSpec w).withCost fun s _ =>
          (2 * Kinc + 2000) * s.J.n + (4 * Kinc + 11000) * (s.Q * s.Q) + 1200).post s
          [jPtr, s.Q, wrPtr, wOutP, h] o.value) := by
  intro n Q g g2 nWall maxE gLocSz incSz sp bPtrs tPtrs boP cntP eP sdP cP joinIdsP
    medP a1OffP a1LenP a2OffP a2LenP poolP locIdP gLocP bfsBase curP incTank0 tStart jStart
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hbL : s.W_row.branches.length = g2 := by
    rw [hW.1, hRg]; simp [grid, g2, Q]; ring
  wr_set fBase : WeFillBase := ⟨s.J, s.Z, s.R, s.W_row, Q, boOut⟩
  have hfBase_val : fBase.Valid w := by
    refine ⟨hJ, hQ, hRg, hW, hboOutL, hboIn, ?_, h8Q⟩
    intro v hv hall; have := hboOut v hv hall; rwa [hbL] at this
  wr_set st0 : WeIncState :=
    ⟨List.replicate nWall 0, List.replicate (3 * nWall) 0,
     List.replicate (3 * nWall) 0, List.replicate (3 * nWall) 0⟩
  have hinv0 : WallEdgeRecInv s.J s.W_row Q 0 st0 (List.replicate maxE 0) (fun _ => 0) (fun _ => 0) := by
    refine ⟨Nat.zero_le _, by simp [st0, nWall], by simp [st0, nWall], by simp [st0, nWall],
      by simp [st0, nWall], by simp [maxE], fun u hu => ?_, fun u _ r hr => by simp [weIncList] at hr,
      fun idx hidx => by wr_omega⟩
    rw [we_getD_lt (by simp [st0, nWall]; exact hu), List.getElem_replicate]; rfl
  wr_set fhIn : WeFillAllInput := ⟨fBase, 0, st0, List.replicate maxE 0, fun _ => 0, fun _ => 0⟩
  dsimp only [extractWallNames]
  sep_step from fhIn with hexH
  subst hk
  rcases hexH with ⟨c1Of', c2Of', hinvH⟩
  wr_set fvIn : WeFillAllInput :=
    ⟨fBase, (elemWallHorizEdges Q).length, ⟨incCnt', incE', incSide', incC'⟩, joinIds', c1Of', c2Of'⟩
  sep_step from fvIn with hexV
  subst hnumE
  rcases hexV with ⟨c1Of'_1, c2Of'_1, hinvV⟩
  sep_step -- mem[curP] := 0
  sep_step -- mem[curP + 1] := incTank0
  have hfree_to_tank : ∀ (p k : ℕ), Assn.free p k ≤ Assn.tank p k * $ (-(k : ℤ)) := fun p k => by
    rw [Assn.tank, mul_assoc, ← Assn.credits_add]; simp
  sep_apply hfree_to_tank incTank0 incSz
  dsimp only [fhIn, fvIn, fBase]
  refine ew_se_of_prod_eq'
    (ew_reord_2_to_3
      (A1 := [Assn.block wOutP (wallOutCap n Q), Assn.free (h + sp) s.r,
              Assn.list wrPtr (encLists s.W_row.branches), Assn.list tStart (encLists s.W_row.branchTrees),
              jStart ↦ s.W_row.joinEdges.length])
      (A2 := [Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff wrPtr s.W_row.branches)),
              Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees))])
      (A3 := [Assn.list medP (List.replicate nWall 0),
              Assn.list a1OffP (List.replicate maxE 0), Assn.list a1LenP (List.replicate maxE 0),
              Assn.list a2OffP (List.replicate maxE 0), Assn.list a2LenP (List.replicate maxE 0),
              Assn.list poolP (List.replicate (6 * n) 0), Assn.list locIdP (List.replicate n 0),
              Assn.block gLocP gLocSz, Assn.block bfsBase (8 * n),
              curP ↦ 0, curP + 1 ↦ incTank0, Assn.tank incTank0 incSz])
      (A4 := [Assn.list jPtr s.J.encode])
      (A5 := [Assn.list (jStart + 1) s.W_row.joinEdges])
      (A6 := [Assn.list boP boOut, Assn.list cntP incCnt'_1, Assn.list eP incE'_1,
              Assn.list sdP incSide'_1, Assn.list cP incC'_1, Assn.list joinIdsP joinIds'_1]))
    (extractWall_stage3 hprocAll hemitW hJ hQ hRg hRtop hW hboOutL hinvV hjFit hspFit
      hcapF h6nF h8Q hn1F ?_)
  have hkn : (2 * (Kinc : ℤ) + 1805) * (s.J.n : ℤ) = (2 * (Kinc : ℤ) + 1800) * (s.J.n : ℤ) + 5 * (s.J.n : ℤ) := by ring
  have hkQ : (4 * (Kinc : ℤ) + 9460) * ((s.Q : ℤ) * (s.Q : ℤ)) =
      (4 * (Kinc : ℤ) + 7250) * ((s.Q : ℤ) * (s.Q : ℤ)) + 2210 * ((s.Q : ℤ) * (s.Q : ℤ)) := by ring
  have h2Q : (2 * (s.Q : ℤ) * (s.Q : ℤ)) = 2 * ((s.Q : ℤ) * (s.Q : ℤ)) := by ring
  have hQ2_nn : (0 : ℤ) ≤ (s.Q : ℤ) * (s.Q : ℤ) := mul_self_nonneg _
  dsimp only [n, Q, incSz, nWall]
  clear * - hbud hkn hkQ h2Q hQ2_nn; push_cast at hbud ⊢; wr_linarith

/-- Stage 1b of `extractWall_meets`: runs `scanTP`, sets `joinPtr := jStart + 1`,
reorders heap atoms, and hands off to `extractWall_stage2`. -/
private lemma extractWall_stage1b {w : ℕ} {p : Program}
    {scanTP fillHP fillVP procAllP emitWP Kinc : ℕ}
    (hscanT : Meets w p scanTP ((weScanTreesSpec w).withCost fun x _ => 45 * x.1.length + 40))
    (hfillH : Meets w p fillHP ((weFillHorizSpec w).withCost fun s _ => 1100 * (s.base.Q * s.base.Q) + 120))
    (hfillV : Meets w p fillVP ((weFillVertSpec w).withCost fun s _ => 1100 * (s.base.Q * s.base.Q) + 120))
    (hprocAll : Meets w p procAllP ((weProcessAllBranchesSpec w).withCost fun s _ =>
      (2 * Kinc + 1500) * s.J.n + (4 * Kinc + 6000) * (s.Q * s.Q) + 120))
    (hemitW : Meets w p emitWP ((weEmitWallSpec w).withCost fun s _ =>
      300 * s.J.n + 1250 * (s.Q * s.Q) + 120))
    {s : ExtractWallInput} {jPtr wrPtr wOutP h tmp : ℕ} {budget : ℤ} {boOut : List ℕ}
    (hJ : s.J.IsSimple) (hQ : 2 ≤ s.Q) (hRg : s.R.graph = grid (2 * s.Q) (2 * s.Q))
    (hRtop : ∀ c < 2 * s.Q, s.R.labels.getD c [] ≠ []) (hW : s.W_row.IsValid s.J s.Z s.R)
    (hboOutL : boOut.length = s.J.n)
    (hboIn : ∀ v < s.J.n, ∀ u < 2 * s.Q * s.Q, v ∈ s.W_row.branches.getD u [] → boOut.getD v 0 = u)
    (hboOut : ∀ v < s.J.n, (∀ u < 2 * s.Q * s.Q, v ∉ s.W_row.branches.getD u []) →
      boOut.getD v 0 = s.W_row.branches.length)
    (hjFit : jPtr + s.J.encode.length < 2 ^ w) (hwrFit : wrPtr + s.W_row.encode.length < 2 ^ w)
    (hspFit : h + wallExtractSpace s.J.n s.Q + s.r < 2 ^ w)
    (hcapF : wallOutCap s.J.n s.Q < 2 ^ w) (h6nF : 6 * s.J.n < 2 ^ w)
    (h8Q : 8 * s.Q * s.Q < 2 ^ w) (hn1F : s.J.n + 1 < 2 ^ w)
    (hbud : ((2 * Kinc + 1805) * s.J.n + (4 * Kinc + 9650) * (s.Q * s.Q) + 720 : ℤ) ≤ budget) :
    let n := s.J.n; let Q := s.Q; let g := 2 * Q; let g2 := 4 * Q * Q
    let nWall := 2 * Q * Q; let maxE := 3 * Q * Q; let gLocSz := 2 + 2 * n
    let incSz := 5 * n + nWall; let sp := wallExtractSpace n Q
    let bPtrs := h; let tPtrs := bPtrs + g2; let boP := tPtrs + g2
    let cntP := boP + n; let eP := cntP + nWall; let sdP := eP + 3 * nWall
    let cP := sdP + 3 * nWall; let joinIdsP := cP + 3 * nWall; let medP := joinIdsP + maxE
    let a1OffP := medP + nWall; let a1LenP := a1OffP + maxE; let a2OffP := a1LenP + maxE
    let a2LenP := a2OffP + maxE; let poolP := a2LenP + maxE; let locIdP := poolP + 6 * n
    let gLocP := locIdP + n; let bfsBase := gLocP + gLocSz; let curP := bfsBase + 8 * n
    let incTank0 := curP + 2
    let tStart := wrPtr + (encLists s.W_row.branches).length
    let jStart := tStart + (encLists s.W_row.branchTrees).length
    SE w p extractWallNames
      [jPtr, Q, wrPtr, wOutP, h, n, g, g2, nWall, maxE,
       bPtrs, tPtrs, boP, cntP, eP, sdP, cP, joinIdsP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase,
       curP, incTank0, tmp, tStart, 0, 0, 0, 0, 0]
      budget
      [Assn.list jPtr s.J.encode,
       Assn.list tStart (encLists s.W_row.branchTrees),
       jStart ↦ s.W_row.joinEdges.length,
       Assn.list (jStart + 1) s.W_row.joinEdges,
       Assn.block wOutP (wallOutCap n Q), Assn.free (h + sp) s.r,
       Assn.list tPtrs (List.replicate g2 0),
       Assn.list cntP (List.replicate nWall 0), Assn.list eP (List.replicate (3 * nWall) 0),
       Assn.list sdP (List.replicate (3 * nWall) 0), Assn.list cP (List.replicate (3 * nWall) 0),
       Assn.list joinIdsP (List.replicate maxE 0), Assn.list medP (List.replicate nWall 0),
       Assn.list a1OffP (List.replicate maxE 0), Assn.list a1LenP (List.replicate maxE 0),
       Assn.list a2OffP (List.replicate maxE 0), Assn.list a2LenP (List.replicate maxE 0),
       Assn.list poolP (List.replicate (6 * n) 0), Assn.list locIdP (List.replicate n 0),
       Assn.block gLocP gLocSz, Assn.block bfsBase (8 * n),
       curP ↦ 0, curP + 1 ↦ 0, Assn.free incTank0 incSz,
       Assn.list wrPtr (encLists s.W_row.branches),
       Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff wrPtr s.W_row.branches)),
       Assn.list boP boOut]
      (Stmt.call 31 scanTP [Expr.reg 30, Expr.reg 7, Expr.reg 11] ;;
       Stmt.assign 32 (Expr.bin BinOp.add (Expr.reg 31) (Expr.const 1)) ;;
       Stmt.call 33 fillHP [Expr.reg 1, Expr.reg 0, Expr.reg 32, Expr.reg 12, Expr.reg 13, Expr.reg 14, Expr.reg 15, Expr.reg 16, Expr.reg 17] ;;
       Stmt.call 34 fillVP [Expr.reg 1, Expr.reg 33, Expr.reg 0, Expr.reg 32, Expr.reg 12, Expr.reg 13, Expr.reg 14, Expr.reg 15, Expr.reg 16, Expr.reg 17] ;;
       Stmt.store (Expr.reg 27) (Expr.const 0) ;;
       Stmt.store (Expr.bin BinOp.add (Expr.reg 27) (Expr.const 1)) (Expr.reg 28) ;;
       Stmt.call 29 procAllP
         [Expr.reg 8, Expr.reg 0, Expr.reg 10, Expr.reg 11, Expr.reg 13, Expr.reg 14,
          Expr.reg 15, Expr.reg 16, Expr.reg 18, Expr.reg 19, Expr.reg 20, Expr.reg 21,
          Expr.reg 22, Expr.reg 23, Expr.reg 24, Expr.reg 25, Expr.reg 26, Expr.reg 27] ;;
       Stmt.call 35 emitWP
         [Expr.reg 1, Expr.reg 34, Expr.reg 18, Expr.reg 17, Expr.reg 19, Expr.reg 20,
          Expr.reg 21, Expr.reg 22, Expr.reg 23, Expr.reg 3] ;;
       Stmt.ret (Expr.reg 35))
      (fun o _ =>
        ((extractWallSpec w).withCost fun s _ =>
          (2 * Kinc + 2000) * s.J.n + (4 * Kinc + 11000) * (s.Q * s.Q) + 1200).post s
          [jPtr, s.Q, wrPtr, wOutP, h] o.value) := by
  intro n Q g g2 nWall maxE gLocSz incSz sp bPtrs tPtrs boP cntP eP sdP cP joinIdsP
    medP a1OffP a1LenP a2OffP a2LenP poolP locIdP gLocP bfsBase curP incTank0 tStart jStart
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hRn : s.R.graph.n = g2 := by rw [hRg]; simp [grid, g2, Q]; ring
  have htL : s.W_row.branchTrees.length = g2 := by rw [hW.2.1, hRn]
  have ht_encF : tStart + (encLists s.W_row.branchTrees).length < 2 ^ w := by
    have : (encLists s.W_row.branches).length + (encLists s.W_row.branchTrees).length ≤ s.W_row.encode.length := by
      simp [RowWitness.encode]
    dsimp only [tStart]; wr_omega
  have hj1_fit : tStart + (encLists s.W_row.branchTrees).length + 1 < 2 ^ w := by
    have : (encLists s.W_row.branches).length + (encLists s.W_row.branchTrees).length + 1 ≤ s.W_row.encode.length := by
      simp [RowWitness.encode, encList]
    dsimp only [tStart]; wr_omega
  dsimp only [extractWallNames]
  sep_step from (s.W_row.branchTrees, List.replicate g2 0) with _ hjStart
  subst hjStart
  sep_step -- joinPtr := jStart + 1
  try subst hjoinPtr
  have hq4 : 4 * Q * Q = 4 * (Q * Q) := by ring
  refine ew_se_of_prod_eq'
    (ew_reord_1_to_2
      (A1 := [Assn.list jPtr s.J.encode])
      (A2 := [jStart ↦ s.W_row.joinEdges.length, Assn.list (jStart + 1) s.W_row.joinEdges])
      (A3 := [Assn.block wOutP (wallOutCap n Q), Assn.free (h + sp) s.r])
      (A4 := [Assn.list cntP (List.replicate nWall 0), Assn.list eP (List.replicate (3 * nWall) 0),
              Assn.list sdP (List.replicate (3 * nWall) 0), Assn.list cP (List.replicate (3 * nWall) 0),
              Assn.list joinIdsP (List.replicate maxE 0), Assn.list medP (List.replicate nWall 0),
              Assn.list a1OffP (List.replicate maxE 0), Assn.list a1LenP (List.replicate maxE 0),
              Assn.list a2OffP (List.replicate maxE 0), Assn.list a2LenP (List.replicate maxE 0),
              Assn.list poolP (List.replicate (6 * n) 0), Assn.list locIdP (List.replicate n 0),
              Assn.block gLocP gLocSz, Assn.block bfsBase (8 * n),
              curP ↦ 0, curP + 1 ↦ 0, Assn.free incTank0 incSz])
      (A5 := [Assn.list wrPtr (encLists s.W_row.branches)])
      (A6 := [Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff wrPtr s.W_row.branches))])
      (A7 := [Assn.list boP boOut])
      (A8 := [Assn.list tStart (encLists s.W_row.branchTrees)])
      (A9 := [Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees))]))
    (extractWall_stage2 hfillH hfillV hprocAll hemitW hJ hQ hRg hRtop hW hboOutL hboIn hboOut
      hjFit hspFit hcapF h6nF h8Q hn1F ?_)
  have hkQ : (4 * (Kinc : ℤ) + 9650) * ((s.Q : ℤ) * (s.Q : ℤ)) =
      (4 * (Kinc : ℤ) + 9460) * ((s.Q : ℤ) * (s.Q : ℤ)) + 190 * ((s.Q : ℤ) * (s.Q : ℤ)) := by ring
  have hQ2_nn : (0 : ℤ) ≤ (s.Q : ℤ) * (s.Q : ℤ) := mul_self_nonneg _
  dsimp only [n, Q, g2] at htL hq4 ⊢
  clear * - hbud hkQ hQ2_nn htL hq4; push_cast at hbud htL hq4 ⊢; wr_linarith

/-- Stage 1 of `extractWall_meets`: runs `fillP` and `scanBP`, and hands off to `extractWall_stage1b`. -/
private lemma extractWall_stage1 {w : ℕ} {p : Program}
    {fillP scanBP scanTP fillHP fillVP procAllP emitWP Kinc : ℕ}
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hscanB : Meets w p scanBP ((weScanBranchesSpec w).withCost fun s _ => 95 * (encLists s.bs).length + 60))
    (hscanT : Meets w p scanTP ((weScanTreesSpec w).withCost fun x _ => 45 * x.1.length + 40))
    (hfillH : Meets w p fillHP ((weFillHorizSpec w).withCost fun s _ => 1100 * (s.base.Q * s.base.Q) + 120))
    (hfillV : Meets w p fillVP ((weFillVertSpec w).withCost fun s _ => 1100 * (s.base.Q * s.base.Q) + 120))
    (hprocAll : Meets w p procAllP ((weProcessAllBranchesSpec w).withCost fun s _ =>
      (2 * Kinc + 1500) * s.J.n + (4 * Kinc + 6000) * (s.Q * s.Q) + 120))
    (hemitW : Meets w p emitWP ((weEmitWallSpec w).withCost fun s _ =>
      300 * s.J.n + 1250 * (s.Q * s.Q) + 120))
    {s : ExtractWallInput} {jPtr wrPtr wOutP h : ℕ} {budget : ℤ}
    (hJ : s.J.IsSimple) (hQ : 2 ≤ s.Q) (hRg : s.R.graph = grid (2 * s.Q) (2 * s.Q))
    (hRtop : ∀ c < 2 * s.Q, s.R.labels.getD c [] ≠ []) (hW : s.W_row.IsValid s.J s.Z s.R)
    (hjFit : jPtr + s.J.encode.length < 2 ^ w) (hwrFit : wrPtr + s.W_row.encode.length < 2 ^ w)
    (hspFit : h + wallExtractSpace s.J.n s.Q + s.r < 2 ^ w)
    (hcapF : wallOutCap s.J.n s.Q < 2 ^ w) (h6nF : 6 * s.J.n < 2 ^ w)
    (h8Q : 8 * s.Q * s.Q < 2 ^ w) (hn1F : s.J.n + 1 < 2 ^ w)
    (hbud : ((2 * Kinc + 2000) * s.J.n + (4 * Kinc + 11000) * (s.Q * s.Q) + 1000 : ℤ) ≤ budget) :
    let n := s.J.n; let Q := s.Q; let g := 2 * Q; let g2 := 4 * Q * Q
    let nWall := 2 * Q * Q; let maxE := 3 * Q * Q; let gLocSz := 2 + 2 * n
    let incSz := 5 * n + nWall; let sp := wallExtractSpace n Q
    let bPtrs := h; let tPtrs := bPtrs + g2; let boP := tPtrs + g2
    let cntP := boP + n; let eP := cntP + nWall; let sdP := eP + 3 * nWall
    let cP := sdP + 3 * nWall; let joinIdsP := cP + 3 * nWall; let medP := joinIdsP + maxE
    let a1OffP := medP + nWall; let a1LenP := a1OffP + maxE; let a2OffP := a1LenP + maxE
    let a2LenP := a2OffP + maxE; let poolP := a2LenP + maxE; let locIdP := poolP + 6 * n
    let gLocP := locIdP + n; let bfsBase := gLocP + gLocSz; let curP := bfsBase + 8 * n
    let incTank0 := curP + 2
    SE w p extractWallNames
      [jPtr, Q, wrPtr, wOutP, h, n, g, g2, nWall, maxE,
       bPtrs, tPtrs, boP, cntP, eP, sdP, cP, joinIdsP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase,
       curP, incTank0, 0, 0, 0, 0, 0, 0, 0]
      budget
      [Assn.list jPtr s.J.encode, Assn.list wrPtr s.W_row.encode,
       Assn.block wOutP (wallOutCap n Q), Assn.free (h + sp) s.r,
       Assn.list bPtrs (List.replicate g2 0), Assn.list tPtrs (List.replicate g2 0),
       Assn.list boP (List.replicate n 0), Assn.list cntP (List.replicate nWall 0),
       Assn.list eP (List.replicate (3 * nWall) 0), Assn.list sdP (List.replicate (3 * nWall) 0),
       Assn.list cP (List.replicate (3 * nWall) 0), Assn.list joinIdsP (List.replicate maxE 0),
       Assn.list medP (List.replicate nWall 0),
       Assn.list a1OffP (List.replicate maxE 0), Assn.list a1LenP (List.replicate maxE 0),
       Assn.list a2OffP (List.replicate maxE 0), Assn.list a2LenP (List.replicate maxE 0),
       Assn.list poolP (List.replicate (6 * n) 0), Assn.list locIdP (List.replicate n 0),
       Assn.block gLocP gLocSz, Assn.block bfsBase (8 * n),
       curP ↦ 0, curP + 1 ↦ 0, Assn.free incTank0 incSz]
      (Stmt.call 29 fillP [Expr.reg 12, Expr.reg 5, Expr.reg 7] ;;
       Stmt.call 30 scanBP [Expr.reg 2, Expr.reg 7, Expr.reg 8, Expr.reg 10, Expr.reg 12] ;;
       Stmt.call 31 scanTP [Expr.reg 30, Expr.reg 7, Expr.reg 11] ;;
       Stmt.assign 32 (Expr.bin BinOp.add (Expr.reg 31) (Expr.const 1)) ;;
       Stmt.call 33 fillHP [Expr.reg 1, Expr.reg 0, Expr.reg 32, Expr.reg 12, Expr.reg 13, Expr.reg 14, Expr.reg 15, Expr.reg 16, Expr.reg 17] ;;
       Stmt.call 34 fillVP [Expr.reg 1, Expr.reg 33, Expr.reg 0, Expr.reg 32, Expr.reg 12, Expr.reg 13, Expr.reg 14, Expr.reg 15, Expr.reg 16, Expr.reg 17] ;;
       Stmt.store (Expr.reg 27) (Expr.const 0) ;;
       Stmt.store (Expr.bin BinOp.add (Expr.reg 27) (Expr.const 1)) (Expr.reg 28) ;;
       Stmt.call 29 procAllP
         [Expr.reg 8, Expr.reg 0, Expr.reg 10, Expr.reg 11, Expr.reg 13, Expr.reg 14,
          Expr.reg 15, Expr.reg 16, Expr.reg 18, Expr.reg 19, Expr.reg 20, Expr.reg 21,
          Expr.reg 22, Expr.reg 23, Expr.reg 24, Expr.reg 25, Expr.reg 26, Expr.reg 27] ;;
       Stmt.call 35 emitWP
         [Expr.reg 1, Expr.reg 34, Expr.reg 18, Expr.reg 17, Expr.reg 19, Expr.reg 20,
          Expr.reg 21, Expr.reg 22, Expr.reg 23, Expr.reg 3] ;;
       Stmt.ret (Expr.reg 35))
      (fun o _ =>
        ((extractWallSpec w).withCost fun s _ =>
          (2 * Kinc + 2000) * s.J.n + (4 * Kinc + 11000) * (s.Q * s.Q) + 1200).post s
          [jPtr, s.Q, wrPtr, wOutP, h] o.value) := by
  intro n Q g g2 nWall maxE gLocSz incSz sp bPtrs tPtrs boP cntP eP sdP cP joinIdsP
    medP a1OffP a1LenP a2OffP a2LenP poolP locIdP gLocP bfsBase curP incTank0
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hRn : s.R.graph.n = g2 := by rw [hRg]; simp [grid, g2, Q]; ring
  have hbL : s.W_row.branches.length = g2 := by rw [hW.1, hRn]
  dsimp only [extractWallNames]
  sep_step from (List.replicate n 0, g2)
  simp only [List.length_replicate]
  sep_apply we_rowWitness_encode_split wrPtr s.W_row
  have hb_encF : wrPtr + (encLists s.W_row.branches).length < 2 ^ w := by
    have : (encLists s.W_row.branches).length ≤ s.W_row.encode.length := by simp [RowWitness.encode]
    wr_omega
  wr_set sbIn : WeScanBranchesInput :=
    ⟨s.W_row.branches, n, nWall, List.replicate g2 0, List.replicate n g2⟩
  have hsb_b : sbIn.bPtr0.length = sbIn.bs.length := by simp [sbIn, hbL]
  have hsb_bo : sbIn.bo0.length = sbIn.n := by simp [sbIn]
  have hsb_nw : sbIn.nWall ≤ sbIn.bs.length := by
    dsimp only [sbIn]; rw [hbL]; dsimp only [nWall, g2]; wr_nlinarith only [hQ]
  have hsb_len : g2 = sbIn.bs.length := hbL.symm
  have hsb_lt : ∀ u < nWall, ∀ v ∈ s.W_row.branches.getD u [], v < n := fun u hu v hv =>
    (hW.2.2.2.1 u (by rw [hRn]; dsimp [nWall, g2] at *; wr_nlinarith only [hu, hQ])).2.1 v (List.mem_toFinset.mpr hv)
  have hsb_disj : ∀ u < nWall, ∀ v < nWall, u ≠ v →
      Disjoint (s.W_row.branches.getD u []).toFinset (s.W_row.branches.getD v []).toFinset :=
    fun u hu v hv hne => hW.2.2.2.2.1 u (by rw [hRn]; dsimp [nWall, g2] at *; wr_nlinarith only [hu, hQ])
      v (by rw [hRn]; dsimp [nWall, g2] at *; wr_nlinarith only [hv, hQ]) hne
  have hsb_bo0 : ∀ v < n, (List.replicate n g2).getD v 0 = s.W_row.branches.length := fun v hv => by
    rw [we_getD_lt (by simp [hv]), List.getElem_replicate, hbL]
  sep_step from sbIn with htStart hboOutL hboIn hboOut
  subst htStart
  dsimp only [sbIn] at hboOutL hboIn hboOut ⊢
  have hbEnc_le := rowWitness_encLists_branches_le hRg hW
  have hq4 : 4 * Q * Q = 4 * (Q * Q) := by ring
  refine extractWall_stage1b hscanT hfillH hfillV hprocAll hemitW hJ hQ hRg hRtop hW
    hboOutL hboIn hboOut hjFit hwrFit hspFit hcapF h6nF h8Q hn1F ?_
  have hkn : (2 * (Kinc : ℤ) + 2000) * (s.J.n : ℤ) = (2 * (Kinc : ℤ) + 1805) * (s.J.n : ℤ) + 195 * (s.J.n : ℤ) := by ring
  have hkQ : (4 * (Kinc : ℤ) + 11000) * ((s.Q : ℤ) * (s.Q : ℤ)) =
      (4 * (Kinc : ℤ) + 9650) * ((s.Q : ℤ) * (s.Q : ℤ)) + 1350 * ((s.Q : ℤ) * (s.Q : ℤ)) := by ring
  have hQ2_nn : (0 : ℤ) ≤ (s.Q : ℤ) * (s.Q : ℤ) := mul_self_nonneg _
  have hn_nn : (0 : ℤ) ≤ (s.J.n : ℤ) := Nat.cast_nonneg _
  dsimp only [n, Q, g2] at hbL hbEnc_le hq4 ⊢
  clear * - hbud hkn hkQ hQ2_nn hn_nn hbEnc_le hq4; push_cast at hbud hbEnc_le hq4 ⊢; wr_linarith

/-- Correctness and linear-in-`n + Q^2` time bound for `extractWall`. -/
theorem extractWall_meets {w : ℕ} {p : Program}
    {f fillP scanBP scanTP fillHP fillVP procAllP emitWP Kinc : ℕ}
    (hp : p.procs[f]? = some (extractWall fillP scanBP scanTP fillHP fillVP procAllP emitWP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hscanB : Meets w p scanBP ((weScanBranchesSpec w).withCost fun s _ => 95 * (encLists s.bs).length + 60))
    (hscanT : Meets w p scanTP ((weScanTreesSpec w).withCost fun x _ => 45 * x.1.length + 40))
    (hfillH : Meets w p fillHP ((weFillHorizSpec w).withCost fun s _ => 1100 * (s.base.Q * s.base.Q) + 120))
    (hfillV : Meets w p fillVP ((weFillVertSpec w).withCost fun s _ => 1100 * (s.base.Q * s.base.Q) + 120))
    (hprocAll : Meets w p procAllP ((weProcessAllBranchesSpec w).withCost fun s _ =>
      (2 * Kinc + 1500) * s.J.n + (4 * Kinc + 6000) * (s.Q * s.Q) + 120))
    (hemitW : Meets w p emitWP ((weEmitWallSpec w).withCost fun s _ =>
      300 * s.J.n + 1250 * (s.Q * s.Q) + 120)) :
    Meets w p f ((extractWallSpec w).withCost fun s _ =>
      (2 * Kinc + 2000) * s.J.n + (4 * Kinc + 11000) * (s.Q * s.Q) + 1200) := by
  sep_enter s with hJ hQ hRg hRtop hW hjFit hwrFit hwOutFit hspFit
  wr_set n := s.J.n
  wr_set Q := s.Q
  wr_set sp := wallExtractSpace n Q
  have hsp_eq : sp = 23 * n + 47 * Q * Q + 4 := rfl
  have hcapF : wallOutCap n Q < 2 ^ w := by wr_omega
  have h6nF : 6 * n < 2 ^ w := by wr_omega
  have h8Q : 8 * Q * Q < 2 ^ w := by wr_nlinarith only [hspFit, hsp_eq]
  have hn1F : n + 1 < 2 ^ w := by wr_omega
  have hQ2_pos : 4 ≤ Q * Q := by wr_nlinarith only [hQ]
  have hq4 : 4 * Q * Q = 4 * (Q * Q) := by ring
  have hq2 : 2 * Q * Q = 2 * (Q * Q) := by ring
  have hq3 : 3 * Q * Q = 3 * (Q * Q) := by ring
  have hq47 : 47 * Q * Q = 47 * (Q * Q) := by ring
  have h2Q_fit : 2 * Q < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have h3Q_fit : 3 * Q < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hg2_fit : 2 * Q * (2 * Q) < 2 ^ w := by wr_nlinarith only [h8Q]
  have hnW_fit : 2 * Q * Q < 2 ^ w := by wr_nlinarith only [h8Q]
  have hmE_fit : 3 * Q * Q < 2 ^ w := by wr_nlinarith only [h8Q]
  have hJ_split : Assn.list jPtr s.J.encode = (jPtr ↦ n) * Assn.list (jPtr + 1) (encPairs s.J.edges) := by
    simp [Graph.encode, Assn.list_cons, n]
  sep_apply hJ_split
  sep_step -- n := mem[jPtr]
  sep_apply hJ_split.symm
  sep_step -- g := Q + Q
  rw [show Q + Q = 2 * Q by wr_omega]
  sep_step with hg2_eq -- g2 := g * g
  have hg2_val : g2 = 4 * Q * Q := by rw [hg2_eq]; ring
  subst hg2_val
  sep_step with hnW_eq -- nWall
  subst hnW_eq
  sep_step with hmE_eq -- maxE
  subst hmE_eq
  sep_step -- bPtrs
  sep_step -- tPtrs
  sep_step -- boP
  sep_step -- cntP
  sep_step -- eP
  sep_step -- sdP
  sep_step -- cP
  sep_step -- joinIdsP
  sep_step -- medP
  sep_step -- a1OffP
  sep_step -- a1LenP
  sep_step -- a2OffP
  sep_step -- a2LenP
  sep_step -- poolP
  sep_step -- locIdP
  sep_step -- gLocP
  sep_step -- bfsBase
  sep_step -- curP
  sep_step -- incTank0
  sep_apply we_free_split_free h sp s.r
  sep_apply we_free_split19 h n Q
  subst htPtrs hboP heP hsdP hcP hjoinIdsP hmedP ha1OffP ha1LenP ha2OffP ha2LenP hpoolP hlocIdP hbfsBase hcurP
  have h_gloc : h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) +
      3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q +
      6 * n + n + 2 + 2 * n =
      h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) +
      3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q +
      6 * n + n + (2 + 2 * n) := by wr_omega
  rw [h_gloc]
  refine ew_se_of_prod_eq'
    (ew_reord_0_to_1
      (A1 := [Assn.list jPtr s.J.encode, Assn.list wrPtr s.W_row.encode, Assn.block wOutP (wallOutCap n Q)])
      (A2 := [Assn.list h (List.replicate (4 * Q * Q) 0),
              Assn.list (h + 4 * Q * Q) (List.replicate (4 * Q * Q) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q) (List.replicate n 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n) (List.replicate (2 * Q * Q) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q) (List.replicate (3 * (2 * Q * Q)) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q)) (List.replicate (3 * (2 * Q * Q)) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q)) (List.replicate (3 * (2 * Q * Q)) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q)) (List.replicate (3 * Q * Q) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q) (List.replicate (2 * Q * Q) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q) (List.replicate (3 * Q * Q) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q) (List.replicate (3 * Q * Q) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q) (List.replicate (3 * Q * Q) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q) (List.replicate (3 * Q * Q) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q) (List.replicate (6 * n) 0),
              Assn.list (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 6 * n) (List.replicate n 0),
              Assn.block (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 6 * n + n) (2 + 2 * n),
              Assn.block (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 6 * n + n + (2 + 2 * n)) (8 * n),
              h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 6 * n + n + (2 + 2 * n) + 8 * n ↦ 0,
              h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 6 * n + n + (2 + 2 * n) + 8 * n + 1 ↦ 0,
              Assn.free (h + 4 * Q * Q + 4 * Q * Q + n + 2 * Q * Q + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * (2 * Q * Q) + 3 * Q * Q + 2 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 3 * Q * Q + 6 * n + n + (2 + 2 * n) + 8 * n + 2) (5 * n + 2 * Q * Q)])
      (A3 := [Assn.free (h + sp) s.r]))
    (extractWall_stage1 hfill hscanB hscanT hfillH hfillV hprocAll hemitW
      hJ hQ hRg hRtop hW hjFit hwrFit hspFit hcapF h6nF h8Q hn1F (by dsimp only [n, Q]; push_cast; wr_omega))

/-- Complete deterministic Word-RAM module for wall-subdivision extraction (Lemma 5.1).
Depends on `arrayMod` (`"fill"`) and `wramGraphMod` (`"incBuild"`). -/
def wallExtractMod : WordRAM.Module String := ⟨[
  ("weMarkBranch", fun _ => weMarkBranch),
  ("weScanBranches", fun idx => weScanBranches (idx "weMarkBranch")),
  ("weScanTrees", fun _ => weScanTrees),
  ("weIsCorner", fun _ => weIsCorner),
  ("weRecordEdge", fun _ => weRecordEdge),
  ("weFillHorizRow", fun idx => weFillHorizRow (idx "weIsCorner") (idx "weRecordEdge")),
  ("weFillHoriz", fun idx => weFillHoriz (idx "weFillHorizRow")),
  ("weFillVertRow", fun idx => weFillVertRow (idx "weIsCorner") (idx "weRecordEdge")),
  ("weFillVert", fun idx => weFillVert (idx "weFillVertRow")),
  ("weBranchBuildLoc", fun _ => weBranchBuildLoc),
  ("weBranchClearLoc", fun _ => weBranchClearLoc),
  ("weBfsRelax", fun _ => weBfsRelax),
  ("weBranchBfs", fun idx => weBranchBfs (idx "weBfsRelax")),
  ("weTraceMark", fun _ => weTraceMark),
  ("weTraceToMark", fun _ => weTraceToMark),
  ("weTraceToVert", fun _ => weTraceToVert),
  ("weCopyArmFlat", fun _ => weCopyArmFlat),
  ("weStoreArm", fun idx => weStoreArm (idx "weCopyArmFlat")),
  ("weBranchDeg2", fun idx => weBranchDeg2 (idx "weTraceToVert") (idx "weStoreArm")),
  ("weBranchDeg3", fun idx => weBranchDeg3 (idx "fill") (idx "weTraceMark")
    (idx "weTraceToMark") (idx "weTraceToVert") (idx "weStoreArm")),
  ("weProcessBranchDeg23", fun idx => weProcessBranchDeg23 (idx "weBranchBuildLoc")
    (idx "incBuild") (idx "weBranchBfs") (idx "weBranchDeg2") (idx "weBranchDeg3")
    (idx "weBranchClearLoc")),
  ("weProcessOneBranch", fun idx => weProcessOneBranch (idx "weStoreArm")
    (idx "weProcessBranchDeg23")),
  ("weProcessAllBranches", fun idx => weProcessAllBranches (idx "weProcessOneBranch")),
  ("weEmitOnePath", fun _ => weEmitOnePath),
  ("weEmitWall", fun idx => weEmitWall (idx "weEmitOnePath")),
  ("extractWall", fun idx => extractWall (idx "fill") (idx "weScanBranches")
    (idx "weScanTrees") (idx "weFillHoriz") (idx "weFillVert")
    (idx "weProcessAllBranches") (idx "weEmitWall"))]⟩

theorem wallExtractMod_noRand : wallExtractMod.NoRand := by
  unfold wallExtractMod
  wram_no_rand

/-- Module theorem for `wallExtractMod`: in any program placing `wallExtractMod`,
`arrayMod`, and an `incBuild` procedure of linear cost `Kinc * (G.size + 1)`,
`idx "extractWall"` meets `extractWallSpec w` with explicit linear cost in `J.n + Q^2`. -/
theorem wallExtractMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} {Kinc : ℕ}
    (hwe : wallExtractMod.Placed p idx)
    (harr : arrayMod.Placed p idx)
    (hinc : Meets w p (idx "incBuild") ((Wram.incBuildSpec w).withCost fun x _ => Kinc * (x.1.size + 1))) :
    Meets w p (idx "extractWall") ((extractWallSpec w).withCost fun s _ =>
      (2 * Kinc + 2000) * s.J.n + (4 * Kinc + 11000) * (s.Q * s.Q) + 1200) := by
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by simp [arrayMod]))
  have hmark := weMarkBranch_meets (w := w)
    (hwe.get (n := "weMarkBranch") (b := fun _ => weMarkBranch) (by simp [wallExtractMod]))
  have hscanB := weScanBranches_meets
    (hwe.get (n := "weScanBranches") (b := fun idx => weScanBranches (idx "weMarkBranch"))
      (by simp [wallExtractMod])) hmark
  have hscanT := weScanTrees_meets (w := w)
    (hwe.get (n := "weScanTrees") (b := fun _ => weScanTrees) (by simp [wallExtractMod]))
  have hcorn := weIsCorner_meets (w := w)
    (hwe.get (n := "weIsCorner") (b := fun _ => weIsCorner) (by simp [wallExtractMod]))
  have hrec := weRecordEdge_meets (w := w)
    (hwe.get (n := "weRecordEdge") (b := fun _ => weRecordEdge) (by simp [wallExtractMod]))
  have hfhRow := weFillHorizRow_meets
    (hwe.get (n := "weFillHorizRow") (b := fun idx => weFillHorizRow (idx "weIsCorner")
      (idx "weRecordEdge")) (by simp [wallExtractMod])) hcorn hrec
  have hfh := weFillHoriz_meets
    (hwe.get (n := "weFillHoriz") (b := fun idx => weFillHoriz (idx "weFillHorizRow"))
      (by simp [wallExtractMod])) hfhRow
  have hfvRow := weFillVertRow_meets
    (hwe.get (n := "weFillVertRow") (b := fun idx => weFillVertRow (idx "weIsCorner")
      (idx "weRecordEdge")) (by simp [wallExtractMod])) hcorn hrec
  have hfv := weFillVert_meets
    (hwe.get (n := "weFillVert") (b := fun idx => weFillVert (idx "weFillVertRow"))
      (by simp [wallExtractMod])) hfvRow
  have hbl := weBranchBuildLoc_meets (w := w)
    (hwe.get (n := "weBranchBuildLoc") (b := fun _ => weBranchBuildLoc) (by simp [wallExtractMod]))
  have hcl := weBranchClearLoc_meets (w := w)
    (hwe.get (n := "weBranchClearLoc") (b := fun _ => weBranchClearLoc) (by simp [wallExtractMod]))
  have hrel := weBfsRelax_meets (w := w)
    (hwe.get (n := "weBfsRelax") (b := fun _ => weBfsRelax) (by simp [wallExtractMod]))
  have hbfs := weBranchBfs_meets
    (hwe.get (n := "weBranchBfs") (b := fun idx => weBranchBfs (idx "weBfsRelax"))
      (by simp [wallExtractMod])) hrel
  have htm := weTraceMark_meets (w := w)
    (hwe.get (n := "weTraceMark") (b := fun _ => weTraceMark) (by simp [wallExtractMod]))
  have httm := weTraceToMark_meets (w := w)
    (hwe.get (n := "weTraceToMark") (b := fun _ => weTraceToMark) (by simp [wallExtractMod]))
  have httv := weTraceToVert_meets (w := w)
    (hwe.get (n := "weTraceToVert") (b := fun _ => weTraceToVert) (by simp [wallExtractMod]))
  have hcopy := weCopyArmFlat_meets (w := w)
    (hwe.get (n := "weCopyArmFlat") (b := fun _ => weCopyArmFlat) (by simp [wallExtractMod]))
  have hstore := weStoreArm_meets
    (hwe.get (n := "weStoreArm") (b := fun idx => weStoreArm (idx "weCopyArmFlat"))
      (by simp [wallExtractMod])) hcopy
  have hdeg2 := weBranchDeg2_meets
    (hwe.get (n := "weBranchDeg2") (b := fun idx => weBranchDeg2 (idx "weTraceToVert")
      (idx "weStoreArm")) (by simp [wallExtractMod])) httv hstore
  have hdeg3 := weBranchDeg3_meets
    (hwe.get (n := "weBranchDeg3") (b := fun idx => weBranchDeg3 (idx "fill")
      (idx "weTraceMark") (idx "weTraceToMark") (idx "weTraceToVert") (idx "weStoreArm"))
      (by simp [wallExtractMod])) hfill htm httm httv hstore
  have hdeg23 := weProcessBranchDeg23_meets
    (hwe.get (n := "weProcessBranchDeg23") (b := fun idx => weProcessBranchDeg23
      (idx "weBranchBuildLoc") (idx "incBuild") (idx "weBranchBfs")
      (idx "weBranchDeg2") (idx "weBranchDeg3") (idx "weBranchClearLoc"))
      (by simp [wallExtractMod])) hbl hinc hbfs hdeg2 hdeg3 hcl
  have hone := weProcessOneBranch_meets
    (hwe.get (n := "weProcessOneBranch") (b := fun idx => weProcessOneBranch
      (idx "weStoreArm") (idx "weProcessBranchDeg23")) (by simp [wallExtractMod])) hstore hdeg23
  have hall := weProcessAllBranches_meets
    (hwe.get (n := "weProcessAllBranches") (b := fun idx => weProcessAllBranches
      (idx "weProcessOneBranch")) (by simp [wallExtractMod])) hone
  have hem1 := weEmitOnePath_meets (w := w)
    (hwe.get (n := "weEmitOnePath") (b := fun _ => weEmitOnePath) (by simp [wallExtractMod]))
  have hemW := weEmitWall_meets
    (hwe.get (n := "weEmitWall") (b := fun idx => weEmitWall (idx "weEmitOnePath"))
      (by simp [wallExtractMod])) hem1
  exact extractWall_meets
    (hwe.get (n := "extractWall") (b := fun idx => extractWall (idx "fill")
      (idx "weScanBranches") (idx "weScanTrees") (idx "weFillHoriz") (idx "weFillVert")
      (idx "weProcessAllBranches") (idx "weEmitWall")) (by simp [wallExtractMod]))
    hfill hscanB hscanT hfh hfv hall hemW

end MinorDecomp
