module

public import MinorDecomp.Wall.FlatTransAlgoJumpElimStages
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

/-!
# Top-level two-pass jump elimination composition `flatJumpElim` and module `flatJumpElimCoreMod`
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-! ### Top-level 2-stage composition `flatJumpElim_meets` -/

private lemma je_free_split_bundled (hp n m pw rLen p : ℕ) :
    let numBlk := 97 * p ^ 3
    let sPrep := flatPrepSpace n pw rLen
    let sFP := flatForestPassSpace n m
    let blk1 := hp + n
    let mZ1 := blk1 + pw
    let m2 := mZ1 + n
    let colMap := m2 + n
    let remapLab := colMap + pw
    let blk2 := remapLab + n
    let mZ2 := blk2 + pw
    let m3 := mZ2 + n
    let blkAll := m3 + n
    let flags := blkAll + pw
    let pPrep := flags + numBlk
    let pPass1 := pPrep + sPrep
    let pPass2 := pPass1 + sFP
    let pPass3 := pPass2 + sFP
    Assn.free hp (flatJumpElimSpace n m pw rLen p) =
      flatJeStage1Free hp blk1 mZ1 m2 colMap remapLab pPrep pPass1 n m pw rLen *
      Assn.free blk2 pw *
      flatJeStage2Free mZ2 m3 blkAll flags pPass2 pPass3 n m pw p := by
  dsimp only [flatJeStage1Free, flatJeStage2Free]
  have hsp : flatJumpElimSpace n m pw rLen p =
      n + pw + n + n + pw + n + pw + n + n + pw + 97 * p ^ 3 +
        flatPrepSpace n pw rLen + flatForestPassSpace n m + flatForestPassSpace n m +
        flatPass3Space n m := by
    simp only [flatJumpElimSpace]; wr_omega
  rw [hsp]
  rw [je_free_split, je_free_split, je_free_split, je_free_split, je_free_split, je_free_split,
    je_free_split, je_free_split, je_free_split, je_free_split, je_free_split, je_free_split,
    je_free_split, je_free_split]
  simp only [← Nat.add_assoc]
  ac_rfl

/-- Shared compact specification of `flatJumpElim` over plain free variables. -/
def flatJumpElimCompactCoreSpec (w : ℕ) (G : Graph) (P : Transaction)
    (X r0Verts M_CI0 pOEnc : List ℕ) (p w' : ℕ) (Pre : Prop)
    (FinPost : List ℕ → List ℕ → Finset (Fin P.paths.length) → Prop) : Spec Unit where
  pre := fun () args =>
    ⨆ (g : ℕ) (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (mci : ℕ) (mzOut : ℕ) (stOut : ℕ) (hp : ℕ),
    ⌜args = [g, tx, xPtr, X.length, r0Ptr, r0Verts.length, mci, p, w', mzOut, stOut, hp] ∧
      Pre ∧
      g + G.encode.length < 2 ^ w ∧ tx + P.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧ r0Ptr + r0Verts.length < 2 ^ w ∧
      mci + G.n < 2 ^ w ∧ mzOut + G.n < 2 ^ w ∧
      stOut + 97 * p ^ 3 < 2 ^ w ∧
      hp + flatJumpElimSpace G.n G.m P.paths.length r0Verts.length p < 2 ^ w ∧
      P.paths.length + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list tx P.encode *
      Assn.list xPtr X * Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 *
      Assn.free mzOut G.n * Assn.free stOut (97 * p ^ 3) *
      Assn.free hp (flatJumpElimSpace G.n G.m P.paths.length r0Verts.length p)
  post := fun () args ret =>
    let pw := P.paths.length
    ⨆ (g : ℕ) (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (mci : ℕ) (mzOut : ℕ) (stOut : ℕ) (hp : ℕ)
      (M_Z : List ℕ) (starts : List ℕ) (𝒴 : Finset (Fin pw)),
    ⌜args = [g, tx, xPtr, X.length, r0Ptr, r0Verts.length, mci, p, w', mzOut, stOut, hp] ∧
      ret = starts.length ∧
      FinPost M_Z starts 𝒴⌝ *
      Assn.list g G.encode * Assn.list tx pOEnc *
      Assn.list xPtr X * Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 *
      Assn.list mzOut M_Z *
      Assn.list stOut (starts ++ List.replicate (97 * p ^ 3 - starts.length) 0) *
      Assn.block hp (flatJumpElimSpace G.n G.m pw r0Verts.length p)

private structure BoxJeCoreStages (w : ℕ) (prog : Program) (stage1P stage2P : ℕ)
    (G : Graph) (P : Transaction) (X r0Verts M_CI0 pOEnc origLabL : List ℕ) (p w' : ℕ)
    (Pre : Prop)
    (Post1 : FlatForestState (inducedGraph G M_CI0) P.paths.length → List ℕ → Prop)
    (FinPost : List ℕ → List ℕ → Finset (Fin P.paths.length) → Prop) : Prop where
  s1 : Meets w prog stage1P
      ((flatJumpElimStage1CoreSpec w G P X r0Verts M_CI0 pOEnc origLabL Pre Post1).withCost
        fun _ _ => flatJumpElimStage1Cost p G.n G.m P.paths.length X.length r0Verts.length P.encode.length)
  s2 : ∀ next1 mask1, Meets w prog stage2P
      ((flatJumpElimStage2CoreSpec w G P.paths.length p w' M_CI0 origLabL next1 mask1
        Pre (Post1 next1 mask1) FinPost).withCost
        fun _ _ => flatJumpElimStage2Cost p G.n G.m P.paths.length w')

set_option maxHeartbeats 1200000 in
theorem flatJumpElim_compact_meets_core {w : ℕ} {prog : Program} {f stage1P stage2P : ℕ}
    {G : Graph} {P : Transaction} {X r0Verts M_CI0 pOEnc origLabL : List ℕ} {p w' : ℕ}
    {Pre : Prop}
    {Post1 : FlatForestState (inducedGraph G M_CI0) P.paths.length → List ℕ → Prop}
    {FinPost : List ℕ → List ℕ → Finset (Fin P.paths.length) → Prop}
    (hp : prog.procs[f]? = some (flatJumpElim stage1P stage2P))
    (hstage1 : Meets w prog stage1P
      ((flatJumpElimStage1CoreSpec w G P X r0Verts M_CI0 pOEnc origLabL Pre Post1).withCost
        fun _ _ => flatJumpElimStage1Cost p G.n G.m P.paths.length X.length r0Verts.length P.encode.length))
    (hstage2 : ∀ next1 mask1, Meets w prog stage2P
      ((flatJumpElimStage2CoreSpec w G P.paths.length p w' M_CI0 origLabL next1 mask1
        Pre (Post1 next1 mask1) FinPost).withCost
        fun _ _ => flatJumpElimStage2Cost p G.n G.m P.paths.length w'))
    (hbounds : Pre → 5 ≤ p ∧ 2 ≤ w' ∧ 97 * p ^ 3 * (w' + 40) ≤ P.paths.length) :
    Meets w prog f ((flatJumpElimCompactCoreSpec w G P X r0Verts M_CI0 pOEnc p w' Pre FinPost).withCost
      fun _ _ => flatJumpElimCost p G.n G.m P.paths.length X.length r0Verts.length P.encode.length w') := by
  have hbox : BoxJeCoreStages w prog stage1P stage2P G P X r0Verts M_CI0 pOEnc origLabL p w'
      Pre Post1 FinPost := ⟨hstage1, hstage2⟩
  clear hstage1 hstage2
  sep_enter _ with
    hJePre hgfit htxfit hxfit hr0fit hmcifit hmzfit hstfit hhpfit hpwfit hw3
  obtain ⟨hp5, hw'2, horder⟩ := hbounds hJePre
  let rLen := r0Verts.length
  let n := G.n
  let m := G.m
  let pw := P.paths.length
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_pos : 125 ≤ p ^ 3 := by
    calc 125 = 5 * 5 * 5 := rfl
      _ ≤ p * p * p := Nat.mul_le_mul (Nat.mul_le_mul hp5 hp5) hp5
      _ = p ^ 3 := hp3_eq.symm
  have hpw_ge : 97 * p ^ 3 ≤ pw := by
    have : 97 * p ^ 3 * 1 ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
    dsimp only [pw]; wr_omega
  let numBlk := 97 * p ^ 3
  let sPrep := flatPrepSpace n pw rLen
  let sFP := flatForestPassSpace n m
  let sP3 := flatPass3Space n m
  have hhpfit' := hhpfit
  simp only [flatJumpElimSpace, flatPrepSpace, flatForestPassSpace, flatPass3Space] at hhpfit'
  clear hhpfit
  sep_apply (je_graph_encode_split g G)
  sep_step -- n := mem[g]
  sep_step -- m := mem[g + 1]
  sep_apply (je_graph_encode_split g G).symm
  have htx_split : Assn.list tx P.encode = (tx ↦ P.paths.length) * Assn.list (tx + 1) (P.paths.flatMap Path.encode) := by
    simp [Transaction.encode, Assn.list_cons]
  sep_apply htx_split
  sep_step -- pw := mem[tx]
  subst hpw_1
  sep_apply htx_split.symm
  clear htx_split
  have hp2_lt : p * p < 2 ^ w := by
    have h1 : p * p ≤ p * p * p := Nat.le_mul_of_pos_right _ (by wr_omega)
    rw [← hp3_eq] at h1; wr_omega
  have hp3_lt : p * p * p < 2 ^ w := by rw [← hp3_eq]; wr_omega
  sep_step -- p2
  sep_step -- p3
  have hp3_rew : p3 = p ^ 3 := by rw [hp3_eq]; wr_omega
  subst hp3_rew
  sep_step -- numBlk
  subst hnumBlk_1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  let pPrep := flags + 97 * p ^ 3
  have hfit_ol : hp_1 + n < 2 ^ w := by dsimp only [n]; wr_omega
  have hfit_b1 : hp_1 + n + pw < 2 ^ w := by dsimp only [n, pw]; wr_omega
  have hfit_mz1 : mZ1 + n < 2 ^ w := by dsimp only [n]; wr_omega
  have hfit_m2 : mZ1 + n + n < 2 ^ w := by dsimp only [n]; wr_omega
  have hfit_cm : colMap + pw < 2 ^ w := by dsimp only [pw]; wr_omega
  have hfit_rm : colMap + pw + n < 2 ^ w := by dsimp only [n, pw]; wr_omega
  have hfit_b2 : blk2 + pw < 2 ^ w := by dsimp only [pw]; wr_omega
  have hfit_mz2 : blk2 + pw + n < 2 ^ w := by dsimp only [n, pw]; wr_omega
  have hfit_m3 : m3 + n < 2 ^ w := by dsimp only [n]; wr_omega
  have hfit_ba : m3 + n + pw < 2 ^ w := by dsimp only [n, pw]; wr_omega
  have hfit_fl : flags + 97 * p ^ 3 < 2 ^ w := by wr_omega
  have hfit_prep : pPrep + flatPrepSpace n pw rLen < 2 ^ w := by
    simp only [flatPrepSpace, n, pw, rLen]; wr_omega
  have hfit_p1 : pPass1 + flatForestPassSpace n m < 2 ^ w := by
    simp only [flatForestPassSpace, n, m]; wr_omega
  have hfit_p2 : pPass2 + flatForestPassSpace n m < 2 ^ w := by
    simp only [flatForestPassSpace, n, m]; wr_omega
  have hfit_p3 : pPass3 + flatPass3Space n m < 2 ^ w := by
    simp only [flatPass3Space, n, m]; wr_omega
  have hsplit_all : Assn.free hp_1 (flatJumpElimSpace n m pw rLen p) =
      flatJeStage1Free hp_1 (hp_1 + n) mZ1 (mZ1 + n) colMap (colMap + pw) pPrep pPass1 n m pw rLen *
      Assn.free blk2 pw *
      flatJeStage2Free (blk2 + pw) m3 (m3 + n) flags pPass2 pPass3 n m pw p := by
    rw [je_free_split_bundled hp_1 n m pw rLen p]
    have he1 : hp_1 + n + pw = mZ1 := by dsimp only [n, pw]; wr_omega
    have he3 : mZ1 + n + n = colMap := by dsimp only [n]; wr_omega
    have he4 : colMap + pw + n = blk2 := by dsimp only [n, pw]; wr_omega
    have he5 : blk2 + pw + n = m3 := by dsimp only [n, pw]; wr_omega
    have he6 : m3 + n + pw = flags := by dsimp only [n, pw]; wr_omega
    have he7 : flags + 97 * p ^ 3 = pPrep := by wr_omega
    have he8 : pPrep + flatPrepSpace n pw rLen = pPass1 := by simp only [flatPrepSpace, n, pw, rLen]; wr_omega
    have he9 : pPass1 + flatForestPassSpace n m = pPass2 := by simp only [flatForestPassSpace, n, m]; wr_omega
    have he10 : pPass2 + flatForestPassSpace n m = pPass3 := by simp only [flatForestPassSpace, n, m]; wr_omega
    rw [he1, he3, he4, he5, he6, he7, he8, he9, he10]
  sep_apply hsplit_all
  clear hsplit_all
  have hFit1 : FlatJeStage1CoreFit w G P X r0Verts
      g tx xPtr r0Ptr mci hp_1 (hp_1 + n) mZ1 (mZ1 + n) colMap (colMap + pw) pPrep pPass1 :=
    ⟨⟨hgfit, htxfit, hxfit, hr0fit, hmcifit, hfit_ol, hfit_b1, hfit_mz1, hfit_m2,
      hfit_cm, hfit_rm, hfit_prep, hfit_p1, hpwfit, hw3⟩⟩
  -- Call 1: stage1P
  have hstage1 := hbox.s1
  sep_step from () with hSt1Post
  clear hstage1
  -- Split `blk2` for Stage 2
  wr_set w_sub := flatSurvCount next1.columns pw
  have hw_sub_sum := flatSurvCount_add_blocked next1.columns pw
  have hw_sub_le : w_sub ≤ pw := by wr_omega
  have hfit_b2s : blk2 + w_sub < 2 ^ w := by wr_omega
  have hblk2_split : Assn.free blk2 pw =
      Assn.free blk2 w_sub * Assn.free (blk2 + w_sub) (pw - w_sub) := by
    rw [← je_free_split, Nat.add_sub_cancel' hw_sub_le]
  sep_apply hblk2_split
  clear hblk2_split
  have hFit2 : FlatJeStage2CoreFit w G pw p M_CI0 next1
      g mci hp_1 (hp_1 + n) mZ1 (mZ1 + n) colMap (colMap + pw) blk2 (blk2 + pw) mzOut m3 (m3 + n) flags stOut pPass2 pPass3 :=
    ⟨⟨hgfit, hmcifit, hfit_ol, hfit_b1, hfit_mz1, hfit_m2, hfit_cm, hfit_rm,
      hfit_b2s, hfit_mz2, hmzfit, hfit_m3, hfit_ba, hfit_fl, hstfit, hfit_p2, hfit_p3, hpwfit, hw3⟩⟩
  -- Call 2: stage2P
  have hstage2 := hbox.s2 next1 mask1
  sep_step from () with hFinPost
  clear hstage2 hbox
  have hws : flatJeStage2Blk hp_1 (hp_1 + n) mZ1 (mZ1 + n) colMap (colMap + pw) blk2 (blk2 + pw)
        m3 (m3 + n) flags pPass2 pPass3 n m pw w_sub p *
      Assn.free (blk2 + w_sub) (pw - w_sub) *
      Assn.block pPrep sPrep * Assn.block pPass1 sFP ≤
      Assn.block hp_1 (flatJumpElimSpace n m pw rLen p) := by
    unfold flatJeStage2Blk
    have he1 : mZ1 = hp_1 + n + pw := by dsimp only [n, pw]; wr_omega
    have he2 : mZ1 + n = hp_1 + n + pw + n := by dsimp only [n, pw]; wr_omega
    have he3 : colMap = hp_1 + n + pw + n + n := by dsimp only [n, pw]; wr_omega
    have he4 : colMap + pw = hp_1 + n + pw + n + n + pw := by dsimp only [n, pw]; wr_omega
    have he5 : blk2 = hp_1 + n + pw + n + n + pw + n := by dsimp only [n, pw]; wr_omega
    have he6 : blk2 + pw = hp_1 + n + pw + n + n + pw + n + pw := by dsimp only [n, pw]; wr_omega
    have he7 : m3 = hp_1 + n + pw + n + n + pw + n + pw + n := by dsimp only [n, pw]; wr_omega
    have he8 : m3 + n = hp_1 + n + pw + n + n + pw + n + pw + n + n := by dsimp only [n, pw]; wr_omega
    have he9 : flags = hp_1 + n + pw + n + n + pw + n + pw + n + n + pw := by dsimp only [n, pw]; wr_omega
    have he10 : pPrep = hp_1 + 6 * n + 4 * pw + 97 * p ^ 3 := by dsimp only [n, pw]; wr_omega
    have he11 : pPass1 = hp_1 + 6 * n + 4 * pw + 97 * p ^ 3 + flatPrepSpace n pw rLen := by
      simp only [flatPrepSpace, n, pw, rLen]; wr_omega
    have he12 : pPass2 = hp_1 + 6 * n + 4 * pw + 97 * p ^ 3 + flatPrepSpace n pw rLen +
        flatForestPassSpace n m := by
      simp only [flatPrepSpace, flatForestPassSpace, n, m, pw, rLen]; wr_omega
    have he13 : pPass3 = hp_1 + 6 * n + 4 * pw + 97 * p ^ 3 + flatPrepSpace n pw rLen +
        flatForestPassSpace n m + flatForestPassSpace n m := by
      simp only [flatPrepSpace, flatForestPassSpace, n, m, pw, rLen]; wr_omega
    rw [he2, he1, he4, he3, he6, he5, he8, he7, he9, he10, he11, he12, he13]
    have hre : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a14 a15 a7f a12 a13 : Assn),
        a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a14 * a15 * a7f * a12 * a13 =
        a1 * a2 * a3 * a4 * a5 * a6 * (a7 * a7f) * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by ac_rfl
    rw [hre]
    exact jumpElim_ws_collapse hw_sub_le
  sep_apply hws
  sep_run
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of g (Assn.le_iSup_of tx (Assn.le_iSup_of xPtr (Assn.le_iSup_of r0Ptr
      (Assn.le_iSup_of mci (Assn.le_iSup_of mzOut (Assn.le_iSup_of stOut (Assn.le_iSup_of hp_1
        (Assn.le_iSup_of M_Z (Assn.le_iSup_of starts (Assn.le_iSup_of 𝒴 le_rfl))))))))))) le_rfl)
  rw [Assn.pure_of_holds ⟨rfl, rfl, by assumption⟩, one_mul]
  have hFP2 : 2 * flatForestPassCost (p ^ 3) G.n G.m + 2000 * (G.n + G.m + 1) =
      (40000 * (4 * p ^ 3 + 1) + 4000) * (G.n + G.m + 1) := by
    simp only [flatForestPassCost]; ring
  refine je_drop_cred ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]; dsimp only [n, m, pw, rLen]; ac_rfl
  · simp only [flatJumpElimCost, flatJumpElimStage1Cost, flatJumpElimStage2Cost,
      flatPrepCost, flatPass3Cost]; wr_omega

/-- Compact version of `flatJumpElimSpec` using the opaque `FlatJePre` / `FlatJeFinalPost`
structures so `sep_step`/`sep_apply` never traverse `TracedMap` terms inside `Q`. -/
def flatJumpElimCompactSpec (w : ℕ) : Spec FlatJumpElimInput where
  pre := fun x =>
    (flatJumpElimCompactCoreSpec w x.S.graph x.P x.X (x.C ⟨0, x.hs⟩).verts x.M_CI0
      (Transaction.encode ⟨List.ofFn x.D.pO⟩) x.p x.w' (FlatJePre x) (FlatJeFinalPost x)).pre ()
  post := fun x =>
    (flatJumpElimCompactCoreSpec w x.S.graph x.P x.X (x.C ⟨0, x.hs⟩).verts x.M_CI0
      (Transaction.encode ⟨List.ofFn x.D.pO⟩) x.p x.w' (FlatJePre x) (FlatJeFinalPost x)).post ()

private lemma flatJePre_bounds {x : FlatJumpElimInput} (h : FlatJePre x) :
    5 ≤ x.p ∧ 2 ≤ x.w' ∧ 97 * x.p ^ 3 * (x.w' + 40) ≤ x.P.paths.length :=
  ⟨h.holds.2.2.2.1, h.holds.2.2.2.2.1, h.holds.2.2.2.2.2.2.1⟩

theorem flatJumpElim_compact_meets {w : ℕ} {prog : Program} {f stage1P stage2P : ℕ}
    (hp : prog.procs[f]? = some (flatJumpElim stage1P stage2P))
    (hstage1 : Meets w prog stage1P ((flatJumpElimStage1Spec w).withCost fun x _ =>
      flatJumpElimStage1Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length))
    (hstage2 : Meets w prog stage2P ((flatJumpElimStage2Spec w).withCost fun x _ =>
      flatJumpElimStage2Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.w')) :
    Meets w prog f ((flatJumpElimCompactSpec w).withCost fun x _ =>
      flatJumpElimCost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length x.w') := by
  refine ⟨_, hp, fun x args => flatJe_tri_of_unit_meets x args hp le_rfl (fun _ => le_rfl)
    (flatJumpElim_compact_meets_core hp
      (flatJe_meets_unit_of x (fun _ => le_rfl) (fun _ _ => le_rfl) hstage1)
      (fun next1 mask1 => flatJe_meets_unit_of ⟨x, next1, mask1⟩ (fun _ => le_rfl) (fun _ _ => le_rfl) hstage2)
      flatJePre_bounds)⟩

theorem flatJumpElim_meets {w : ℕ} {prog : Program} {f stage1P stage2P : ℕ}
    (hp : prog.procs[f]? = some (flatJumpElim stage1P stage2P))
    (hstage1 : Meets w prog stage1P ((flatJumpElimStage1Spec w).withCost fun x _ =>
      flatJumpElimStage1Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length))
    (hstage2 : Meets w prog stage2P ((flatJumpElimStage2Spec w).withCost fun x _ =>
      flatJumpElimStage2Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.w')) :
    Meets w prog f ((flatJumpElimSpec w).withCost fun x _ =>
      flatJumpElimCost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length x.w') := by
  refine (flatJumpElim_compact_meets hp hstage1 hstage2).conseq (fun x args => ?_) (fun x args v => ?_)
  · simp only [Spec.withCost, flatJumpElimSpec, flatJumpElimCompactSpec]
    refine le_trans (Assn.mul_le_mul_of_le (iSup_le fun g => iSup_le fun tx =>
      iSup_le fun xPtr => iSup_le fun r0Ptr => iSup_le fun mci =>
      iSup_le fun mzOut => iSup_le fun stOut => iSup_le fun hp =>
      le_trans ?_ (Assn.le_iSup_of g (Assn.le_iSup_of tx (Assn.le_iSup_of xPtr
        (Assn.le_iSup_of r0Ptr (Assn.le_iSup_of mci (Assn.le_iSup_of mzOut
          (Assn.le_iSup_of stOut (Assn.le_iSup_of hp le_rfl))))))))) le_rfl) (Assn.le_mul_gc _)
    refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le ?_ le_rfl) le_rfl) le_rfl) le_rfl)
      le_rfl) le_rfl) le_rfl) le_rfl
    intro h c hpure
    rcases hpure with ⟨⟨hargs, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', hfit⟩, h0⟩
    exact ⟨⟨hargs, ⟨⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩⟩, hfit⟩, h0⟩
  · simp only [Spec.withCost, flatJumpElimSpec, flatJumpElimCompactSpec]
    refine le_trans (iSup_le fun g => iSup_le fun tx =>
      iSup_le fun xPtr => iSup_le fun r0Ptr => iSup_le fun mci =>
      iSup_le fun mzOut => iSup_le fun stOut => iSup_le fun hp =>
      iSup_le fun M_Z => iSup_le fun starts => iSup_le fun 𝒴 =>
      le_trans ?_ (Assn.le_iSup_of g (Assn.le_iSup_of tx (Assn.le_iSup_of xPtr
        (Assn.le_iSup_of r0Ptr (Assn.le_iSup_of mci (Assn.le_iSup_of mzOut
          (Assn.le_iSup_of stOut (Assn.le_iSup_of hp (Assn.le_iSup_of M_Z
            (Assn.le_iSup_of starts (Assn.le_iSup_of 𝒴 le_rfl)))))))))))) (Assn.le_mul_gc _)
    refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le ?_ le_rfl) le_rfl) le_rfl) le_rfl)
      le_rfl) le_rfl) le_rfl) le_rfl
    intro h c hpure
    rcases hpure with ⟨⟨hargs, hret, hFin⟩, h0⟩
    exact ⟨⟨hargs, hret, hFin.holds⟩, h0⟩

/-! ## Bundled uniform deterministic module `flatJumpElimCoreMod` -/

def jeOTMod : Module String := renameModule (fun s => "je_ot_" ++ s) flatOrientTransactionMod
def jePRMod : Module String := renameModule (fun s => "je_pr_" ++ s) flatPrepareRingMod
def jeARMod : Module String := renameModule (fun s => "je_ar_" ++ s) flatAlignRingMod
def jeBLMod : Module String := renameModule (fun s => "je_bl_" ++ s) flatBuildColumnLabelsMod
def jeGLMod : Module String := renameModule (fun s => "je_gl_" ++ s) flatGatherLabelsMod
def jeFSMod : Module String := renameModule (fun s => "je_fs_" ++ s) flatForestSearchMod
def jeEBMod : Module String := renameModule (fun s => "je_eb_" ++ s) flatExtractBlocksMod
def jeHPMod : Module String := renameModule (fun s => "je_hp_" ++ s) flatJumpElimHelpersMod

def jeTopMod : Module String :=
  ⟨[("flat_je_prepare", fun idx => flatPrepareInnerLabels
      (idx "je_pr_flat_mark_ring")
      (idx "je_ot_flat_orient_transaction")
      (idx "je_pr_flat_prepare_ring")
      (idx "je_hp_flat_je_read_align_witnesses")
      (idx "je_ar_flat_align_ring")
      (idx "je_bl_flat_build_column_labels")),
    ("flat_je_forest_pass", fun idx => flatRunForestPass
      (idx "inducedSubgraph")
      (idx "incBuild")
      (idx "je_gl_flat_gather_labels")
      (idx "je_fs_flat_forest_search")
      (idx "je_hp_flat_je_lift_mask")),
    ("flat_je_pass3", fun idx => flatRunPass3CompOff
      (idx "je_hp_flat_je_merge_blocked12")
      (idx "inducedSubgraph")
      (idx "incBuild")
      (idx "je_gl_flat_gather_labels")
      (idx "je_hp_flat_je_unblocked_vert_mask")
      (idx "compOff")
      (idx "je_hp_flat_je_mark_hit_comps")
      (idx "je_hp_flat_je_mark_comp_nbr_cols")),
    ("flat_je_stage1", fun idx => flatJumpElimStage1
      (idx "flat_je_prepare")
      (idx "flat_je_forest_pass")
      (idx "je_hp_flat_je_diff_mask")
      (idx "je_hp_flat_je_surv_col_map")
      (idx "je_hp_flat_je_remap_labels")),
    ("flat_je_stage2", fun idx => flatJumpElimStage2
      (idx "flat_je_forest_pass")
      (idx "je_hp_flat_je_union_mask")
      (idx "je_hp_flat_je_diff_mask")
      (idx "flat_je_pass3")
      (idx "je_eb_flat_extract_clean_blocks")),
    ("flat_jump_elim", fun idx => flatJumpElim
      (idx "flat_je_stage1")
      (idx "flat_je_stage2"))]⟩

/-- One uniform deterministic module for the two-pass jump elimination + clean block extraction
step of `[GSW, Lemma 7.1]`, independent of `p, w'`. Expects `wramGraphMod` and `arrayMod`
to be linked alongside it. -/
def flatJumpElimCoreMod : Module String :=
  ⟨jeTopMod.procs ++ jeOTMod.procs ++ jePRMod.procs ++ jeARMod.procs ++
    jeBLMod.procs ++ jeGLMod.procs ++ jeFSMod.procs ++ jeEBMod.procs ++ jeHPMod.procs⟩

private theorem jeTopMod_noRand : jeTopMod.NoRand := by
  intro pair hmem idx
  simp only [jeTopMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [flatPrepareInnerLabels, flatRunForestPass, flatRunPass3CompOff,
      flatJumpElimStage1, flatJumpElimStage2, flatJumpElim, Stmt.NoRand]

theorem flatJumpElimCoreMod_noRand : flatJumpElimCoreMod.NoRand := by
  intro pair hmem idx
  simp only [flatJumpElimCoreMod, List.mem_append] at hmem
  rcases hmem with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact jeTopMod_noRand pair h idx
  · exact renameModule_noRand _ flatOrientTransactionMod_deterministic.1 pair h idx
  · exact renameModule_noRand _ flatPrepareRingMod_deterministic.1 pair h idx
  · exact renameModule_noRand _ flatAlignRingMod_deterministic.1 pair h idx
  · exact renameModule_noRand _ flatBuildColumnLabelsMod_deterministic.1 pair h idx
  · exact renameModule_noRand _ flatGatherLabelsMod_deterministic.1 pair h idx
  · exact renameModule_noRand _ flatForestSearchMod_deterministic.1 pair h idx
  · exact renameModule_noRand _ flatExtractBlocksMod_deterministic.1 pair h idx
  · exact renameModule_noRand _ flatJumpElimHelpersMod_deterministic.1 pair h idx

private lemma prefix_injective (p : String) : Function.Injective (fun s => p ++ s) := by
  intro a b h
  have := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at this
  exact String.ext_iff.mpr this

private lemma prefix_disj {p₁ p₂ : String} (h : p₁.length = p₂.length ∧ p₁ ≠ p₂) (a b : String) :
    p₁ ++ a ≠ p₂ ++ b := by
  intro heq
  have h1 := congrArg (fun s => s.toList.take p₁.toList.length) heq
  simp only [String.toList_append, List.take_left] at h1
  have hlen : p₁.toList.length = p₂.toList.length := by
    simpa [String.length_toList] using h.1
  rw [hlen, List.take_left] at h1
  exact h.2 (String.ext_iff.mpr h1)

private lemma mem_renameModule_names {f : String → String} {m : Module String} {s : String} :
    s ∈ (renameModule f m).names ↔ ∃ t ∈ m.names, f t = s := by
  simp [renameModule, Module.names]

private lemma renameModule_names_nodup (p : String) {m : Module String} (h : m.names.Nodup) :
    (renameModule (fun s => p ++ s) m).names.Nodup := by
  have : (renameModule (fun s => p ++ s) m).names = m.names.map (fun s => p ++ s) := by
    simp [renameModule, Module.names, List.map_map]
  rw [this]
  exact h.map (prefix_injective p)

private lemma nodup_append_of_disj {l₁ l₂ : List String}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, hd⟩

private lemma je_pref6_disj {p₁ p₂ : String} (h1 : p₁.length = 6) (h2 : p₂.length = 6)
    (hne : (p₁ == p₂) = false) (a b : String) : p₁ ++ a ≠ p₂ ++ b :=
  prefix_disj ⟨h1.trans h2.symm, fun heq => by subst heq; simp at hne⟩ a b

theorem flatJumpElimCoreMod_names_nodup : flatJumpElimCoreMod.names.Nodup := by
  have hnames : flatJumpElimCoreMod.names =
      jeTopMod.names ++ jeOTMod.names ++ jePRMod.names ++ jeARMod.names ++
      jeBLMod.names ++ jeGLMod.names ++ jeFSMod.names ++ jeEBMod.names ++ jeHPMod.names := by
    simp [flatJumpElimCoreMod, Module.names, List.map_append]
  rw [hnames]
  have hTop : jeTopMod.names =
      ["flat_je_prepare", "flat_je_forest_pass", "flat_je_pass3",
       "flat_je_stage1", "flat_je_stage2", "flat_jump_elim"] := rfl
  have hTop_nd : jeTopMod.names.Nodup := by rw [hTop]; decide
  have hTop_noje : ∀ x ∈ jeTopMod.names, ∀ p : String, p.toList.take 3 = "je_".toList → ∀ t, x ≠ p ++ t := by
    intro x hx p hp t heq
    have h3 := congrArg (fun s => s.toList.take 3) heq
    have hp3 : (p ++ t).toList.take 3 = "je_".toList := by
      rw [String.toList_append, List.take_append_of_le_length (by
        have := congrArg List.length hp; simp at this; wr_omega)]
      exact hp
    rw [hp3] at h3
    rw [hTop] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h3 (by decide)
  have hOT := renameModule_names_nodup "je_ot_" flatOrientTransactionMod_deterministic.2
  have hPR := renameModule_names_nodup "je_pr_" flatPrepareRingMod_deterministic.2
  have hAR := renameModule_names_nodup "je_ar_" flatAlignRingMod_deterministic.2
  have hBL := renameModule_names_nodup "je_bl_" flatBuildColumnLabelsMod_deterministic.2
  have hGL := renameModule_names_nodup "je_gl_" flatGatherLabelsMod_deterministic.2
  have hFS := renameModule_names_nodup "je_fs_" flatForestSearchMod_deterministic.2
  have hEB := renameModule_names_nodup "je_eb_" flatExtractBlocksMod_deterministic.2
  have hHP := renameModule_names_nodup "je_hp_" flatJumpElimHelpersMod_deterministic.2
  refine nodup_append_of_disj ?_ hHP ?_
  · refine nodup_append_of_disj ?_ hEB ?_
    · refine nodup_append_of_disj ?_ hFS ?_
      · refine nodup_append_of_disj ?_ hGL ?_
        · refine nodup_append_of_disj ?_ hBL ?_
          · refine nodup_append_of_disj ?_ hAR ?_
            · refine nodup_append_of_disj ?_ hPR ?_
              · refine nodup_append_of_disj hTop_nd hOT ?_
                · intro x hx y hy; rcases mem_renameModule_names.mp hy with ⟨t, _, rfl⟩
                  exact hTop_noje x hx "je_ot_" (by decide) t
              · intro x hx y hy; rcases mem_renameModule_names.mp hy with ⟨t, _, rfl⟩
                simp only [List.mem_append] at hx
                rcases hx with hx | hx
                · exact hTop_noje x hx "je_pr_" (by decide) t
                · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩
                  exact je_pref6_disj rfl rfl rfl t' t
            · intro x hx y hy; rcases mem_renameModule_names.mp hy with ⟨t, _, rfl⟩
              simp only [List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · exact hTop_noje x hx "je_ar_" (by decide) t
              · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
              · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
          · intro x hx y hy; rcases mem_renameModule_names.mp hy with ⟨t, _, rfl⟩
            simp only [List.mem_append] at hx
            rcases hx with ((hx | hx) | hx) | hx
            · exact hTop_noje x hx "je_bl_" (by decide) t
            · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
            · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
            · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
        · intro x hx y hy; rcases mem_renameModule_names.mp hy with ⟨t, _, rfl⟩
          simp only [List.mem_append] at hx
          rcases hx with (((hx | hx) | hx) | hx) | hx
          · exact hTop_noje x hx "je_gl_" (by decide) t
          · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
          · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
          · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
          · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
      · intro x hx y hy; rcases mem_renameModule_names.mp hy with ⟨t, _, rfl⟩
        simp only [List.mem_append] at hx
        rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · exact hTop_noje x hx "je_fs_" (by decide) t
        · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
        · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
        · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
        · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
        · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
    · intro x hx y hy; rcases mem_renameModule_names.mp hy with ⟨t, _, rfl⟩
      simp only [List.mem_append] at hx
      rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
      · exact hTop_noje x hx "je_eb_" (by decide) t
      · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
      · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
      · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
      · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
      · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
      · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
  · intro x hx y hy; rcases mem_renameModule_names.mp hy with ⟨t, _, rfl⟩
    simp only [List.mem_append] at hx
    rcases hx with ((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx
    · exact hTop_noje x hx "je_hp_" (by decide) t
    · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
    · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
    · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
    · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
    · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
    · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t
    · rcases mem_renameModule_names.mp hx with ⟨t', _, rfl⟩; exact je_pref6_disj rfl rfl rfl t' t

private lemma placed_app_l {m₁ m₂ : Module String} {p : Program} {idx : String → ℕ}
    (h : (⟨m₁.procs ++ m₂.procs⟩ : Module String).Placed p idx) : m₁.Placed p idx :=
  fun n b hb => h n b (List.mem_append_left _ hb)

private lemma placed_app_r {m₁ m₂ : Module String} {p : Program} {idx : String → ℕ}
    (h : (⟨m₁.procs ++ m₂.procs⟩ : Module String).Placed p idx) : m₂.Placed p idx :=
  fun n b hb => h n b (List.mem_append_right _ hb)

/-- Shared wired sub-procedure `Meets` extracted once from `flatJumpElimCoreMod` using `O(1)`
`get_proc` and `StdLink` lookups (reused by both planar and crosscap `CoreMod_meets`). -/
structure FlatJeCoreWired (w : ℕ) (prog : Program) (idx : String → ℕ) : Prop where
  hpTop : jeTopMod.Placed prog idx
  hMarkRing : Meets w prog (idx "je_pr_flat_mark_ring")
    ((flatMarkRingSpec w).withCost fun x _ => 14 * x.1.length + 50 * x.2.length + 80)
  hOrient : Meets w prog (idx "je_ot_flat_orient_transaction")
    ((flatOrientTransactionSpec w).withCost fun x _ => 300 * x.1.encode.length + 50)
  hPrepRing : Meets w prog (idx "je_pr_flat_prepare_ring")
    ((flatPrepareRingSpec w).withCost fun x _ =>
      14 * x.2.2.1.length + 50 * x.2.1.length + 600 * x.1.encode.length + 180)
  hReadWit : Meets w prog (idx "je_hp_flat_je_read_align_witnesses")
    ((flatReadAlignWitnessesSpec w).withCost fun x _ =>
      14 * x.2.1.length + 50 * x.1.encode.length + 450)
  hAlign : Meets w prog (idx "je_ar_flat_align_ring")
    ((flatAlignRingSpec w).withCost fun x _ => 300 * x.1.length + 350)
  hBuild : Meets w prog (idx "je_bl_flat_build_column_labels")
    ((flatBuildColumnLabelsSpec w).withCost fun (P, ring, old, _, _) _ =>
      40 * old.length + 60 * ring.length + 500 * P.encode.length + 300)
  hDiff : Meets w prog (idx "je_hp_flat_je_diff_mask")
    ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40)
  hUnion : Meets w prog (idx "je_hp_flat_je_union_mask")
    ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40)
  hSurv : Meets w prog (idx "je_hp_flat_je_surv_col_map")
    ((flatSurvColMapSpec w).withCost fun x _ => 60 * x.1.length + 40)
  hRemap : Meets w prog (idx "je_hp_flat_je_remap_labels")
    ((flatRemapLabelsSpec w).withCost fun x _ => 65 * x.1.length + 40)
  hExtract : Meets w prog (idx "je_eb_flat_extract_clean_blocks")
    ((flatExtractCleanBlocksSpec w).withCost fun x _ =>
      (x.2.2.1 + x.2.2.2.1) * (30 * x.2.1 + 140) + 100)
  hForestPass : ∀ (G : Graph) (cols q : ℕ) (origLab M_U : List ℕ)
    (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)),
    Meets w prog (idx "flat_je_forest_pass")
      ((flatRunForestPassSpec w G cols q origLab M_U parts 𝒜).withCost fun _ _ =>
        flatForestPassCost q G.n G.m)
  hPass3 : ∀ G : Graph, Meets w prog (idx "flat_je_pass3")
    ((flatRunPass3Spec w G).withCost fun x _ => flatPass3Cost G.n G.m x.2.2.1.length)

theorem flatJumpElimCoreMod_placed_top {prog : Program} {idx : String → ℕ}
    (hpCore : flatJumpElimCoreMod.Placed prog idx) : jeTopMod.Placed prog idx := by
  have h8 : (⟨jeTopMod.procs ++ jeOTMod.procs ++ jePRMod.procs ++ jeARMod.procs ++
    jeBLMod.procs ++ jeGLMod.procs ++ jeFSMod.procs ++ jeEBMod.procs⟩ : Module String).Placed prog idx :=
    placed_app_l hpCore
  exact placed_app_l (placed_app_l (placed_app_l (placed_app_l (placed_app_l (placed_app_l (placed_app_l h8))))))

theorem flatJumpElimCoreMod_wired {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w)
    (hpCore : flatJumpElimCoreMod.Placed prog idx)
    (hpWram : wramGraphMod.Placed prog idx)
    (hpArr : arrayMod.Placed prog idx) :
    FlatJeCoreWired w prog idx := by
  have hpHP : flatJumpElimHelpersMod.Placed prog (idx ∘ fun s => "je_hp_" ++ s) :=
    placed_of_renameModule (placed_app_r hpCore)
  have h8 := placed_app_l hpCore
  have hpEB : flatExtractBlocksMod.Placed prog (idx ∘ fun s => "je_eb_" ++ s) :=
    placed_of_renameModule (placed_app_r h8)
  have h7 := placed_app_l h8
  have hpFS : flatForestSearchMod.Placed prog (idx ∘ fun s => "je_fs_" ++ s) :=
    placed_of_renameModule (placed_app_r h7)
  have h6 := placed_app_l h7
  have hpGL : flatGatherLabelsMod.Placed prog (idx ∘ fun s => "je_gl_" ++ s) :=
    placed_of_renameModule (placed_app_r h6)
  have h5 := placed_app_l h6
  have hpBL : flatBuildColumnLabelsMod.Placed prog (idx ∘ fun s => "je_bl_" ++ s) :=
    placed_of_renameModule (placed_app_r h5)
  have h4 := placed_app_l h5
  have hpAR : flatAlignRingMod.Placed prog (idx ∘ fun s => "je_ar_" ++ s) :=
    placed_of_renameModule (placed_app_r h4)
  have h3 := placed_app_l h4
  have hpPR : flatPrepareRingMod.Placed prog (idx ∘ fun s => "je_pr_" ++ s) :=
    placed_of_renameModule (placed_app_r h3)
  have h2 := placed_app_l h3
  have hpOT : flatOrientTransactionMod.Placed prog (idx ∘ fun s => "je_ot_" ++ s) :=
    placed_of_renameModule (placed_app_r h2)
  have hpTop : jeTopMod.Placed prog idx := placed_app_l h2
  have hPR_mark : flatRingMarksMod.Placed prog (idx ∘ fun s => "je_pr_" ++ s) := fun n b hb =>
    hpPR n b (by change (n, b) ∈ [_] ++ flatRingMarksMod.procs ++ flatTransactionContactsMod.procs
                 exact List.mem_append_left _ (List.mem_append_right _ hb))
  have hGather := flatGatherLabelsMod_meets (w := w) hpGL
  have hJE_fill := fill_meets (w := w) (get_proc hpHP "flat_je_fill")
  have hJE_hdr := flatPathHeader_meets (w := w) (get_proc hpHP "flat_je_path_header")
  have hJE_lbl := flatLabelSlice_meets (w := w) (get_proc hpHP "flat_je_label_slice")
  have hReadWit := flatReadAlignWitnesses_meets (w := w) (get_proc hpHP "flat_je_read_align_witnesses")
    hJE_hdr hJE_fill hJE_lbl
  have hLift := flatLiftMaskProc_meets (w := w) (get_proc hpHP "flat_je_lift_mask") hJE_fill
  have hDiff := flatDiffMaskProc_meets (w := w) (get_proc hpHP "flat_je_diff_mask")
  have hUnion := flatUnionMaskProc_meets (w := w) (get_proc hpHP "flat_je_union_mask")
  have hSurv := flatSurvColMapProc_meets (w := w) (get_proc hpHP "flat_je_surv_col_map")
  have hRemap := flatRemapLabelsProc_meets (w := w) (get_proc hpHP "flat_je_remap_labels")
  have hUnblk := flatUnblockedVertMaskProc_meets (w := w) (get_proc hpHP "flat_je_unblocked_vert_mask")
  have hMerge12 := flatMergeBlocked12_meets (w := w) (get_proc hpHP "flat_je_merge_blocked12")
  have hMarkHit := flatMarkHitComps_meets (w := w) (get_proc hpHP "flat_je_mark_hit_comps") hJE_fill
  have hMarkNbr := flatMarkCompNbrCols_meets (w := w) (get_proc hpHP "flat_je_mark_comp_nbr_cols")
    (flatMarkNbrRange_meets (w := w) (get_proc hpHP "flat_je_mark_nbr_range"))
  have hInd := wramGraphMod_inducedSubgraph_meets hw1 hpWram
  have hInc := wramGraphMod_incBuild_meets hw1 hpArr hpWram
  have hCO := wramGraphMod_compOff_meets hw1 hpWram
  exact ⟨hpTop,
    flatRingMarksMod_meets (w := w) hPR_mark,
    flatOrientTransactionMod_meets (w := w) hpOT,
    flatPrepareRingMod_meets (w := w) hpPR,
    hReadWit,
    flatAlignRingMod_meets (w := w) hpAR,
    flatBuildColumnLabelsMod_meets (w := w) hpBL,
    hDiff, hUnion, hSurv, hRemap,
    flatExtractBlocksMod_meets (w := w) hpEB,
    fun G cols q origLab M_U parts 𝒜 =>
      flatRunForestPass_meets (get_proc hpTop "flat_je_forest_pass")
        G cols q origLab M_U parts 𝒜 hInd hInc hGather
        (flatForestSearchMod_meets hw1 hpFS (inducedGraph G M_U) cols q _ parts 𝒜) hLift,
    fun G =>
      flatRunPass3CompOff_meets (get_proc hpTop "flat_je_pass3")
        G hMerge12 hInd hInc hGather hUnblk hCO hMarkHit hMarkNbr⟩

theorem flatJumpElimCoreMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hpCore : flatJumpElimCoreMod.Placed prog idx)
    (hpWram : wramGraphMod.Placed prog idx)
    (hpArr : arrayMod.Placed prog idx) :
    Meets w prog (idx "flat_jump_elim") ((flatJumpElimSpec w).withCost fun x _ =>
      flatJumpElimCost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length x.w') := by
  by_cases hw1 : 1 < 2 ^ w
  · have W := flatJumpElimCoreMod_wired hw1 hpCore hpWram hpArr
    have hPrep := flatPrepareInnerLabels_meets (get_proc W.hpTop "flat_je_prepare")
      W.hMarkRing W.hOrient W.hPrepRing W.hReadWit W.hAlign W.hBuild
    have hStage1 := flatJumpElimStage1_meets (get_proc W.hpTop "flat_je_stage1")
      hPrep W.hForestPass W.hDiff W.hSurv W.hRemap
    have hStage2 := flatJumpElimStage2_meets (get_proc W.hpTop "flat_je_stage2")
      W.hForestPass W.hUnion W.hDiff W.hPass3 W.hExtract
    exact flatJumpElim_meets (get_proc W.hpTop "flat_jump_elim") hStage1 hStage2
  · have hproc := get_proc (flatJumpElimCoreMod_placed_top hpCore) "flat_jump_elim"
    sep_enter ⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩ with
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw3
    wr_omega

end

end MinorDecomp.Wall
