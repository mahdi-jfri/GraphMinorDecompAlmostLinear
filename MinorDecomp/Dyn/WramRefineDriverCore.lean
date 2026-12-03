module

public import MinorDecomp.Dyn.WramRefineDriverCoreCost
public import MinorDecomp.Dyn.WramRefineDriverDepth

import WordRAM.Sep.Tactic

/-!
# `refRefineCore` meets its specification

`refRefineCore` runs the four stages of the refinement step one after the other. The proof
`refRefineCore_meets` follows the program: each stage gets the arrays that its pre asks for from
the layout (`refCoreHeapPre`), and its pure pre from the posts of the stages before it
(`WramRefineDriverCoreMath`). At the end the arrays of the three parts of the fixed zone and of
the variable zone are blocks again (`refZone1_le`, `refZone2_le`, `refZone3_le`, `refVar_le`).

The credits pay for the stages when the constant `K` is at least `refCoreK` of the constants of
the stages (`refCore_cost_le`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp MinorDecomp.Mso

section RefCore

/-- The credits that are left at the end of `refRefineCore`, after the four stages and the loads,
are at least the credits of the post when the stages and `1000` more steps cost at most the
credits on entry. -/
lemma refCore_credits_close {Kc w f m b P : ℕ} (h : w + f + m + b + 1000 + P ≤ Kc) :
    (0 : ℤ) ≤ ↑(Kc - 400) - ↑(w + 30) - 9 - ↑f - 50 - ↑m - 40 - ↑b - 45 - ↑P := by
  wr_omega

-- The sizes of the expansion hold `2 ^ (dynEllAut k + 1)`, which is slow to unfold. The proof
-- never needs their values by unfolding, only by their equations.
attribute [local irreducible] refExpandSpace refExpandCap

set_option maxHeartbeats 2000000 in
/-- `refRefineCore` meets `refRefineCoreSpec`, for stages that meet their specifications with
the costs `Kf * refFrontCost`, `Km * refMidCost` and `refBackCost Kg K₁ K₂`, when `K` is at least
`refCoreK Kf Km Kg K₁ K₂`, so that the credits pay for the four stages (`refCore_cost_le`). -/
theorem refRefineCore_meets {ws : ℕ} {prog : Program} {f depthP frontP midP backP : ℕ}
    {C : ℕ → ℕ} {C' K Kf Km Kg K₁ K₂ : ℕ}
    (hf : prog.procs[f]? = some (refRefineCore depthP frontP midP backP))
    (hdepth : Meets ws prog depthP ((refDepthStageSpec ws).withCost fun d _ =>
      100 * d.Wl.length + 30))
    (hfront : Meets ws prog frontP ((refRefineFrontSpec ws C C').withCost fun d _ =>
      Kf * refFrontCost d))
    (hmid : Meets ws prog midP ((refRefineMidSpec ws).withCost fun d _ => Km * refMidCost d))
    (hback : Meets ws prog backP ((refRefineBackSpec ws).withCost fun d _ =>
      refBackCost Kg K₁ K₂ d)) (hK : refCoreK Kf Km Kg K₁ K₂ ≤ K) :
    Meets ws prog f ((refRefineCoreSpec ws C C' K).withCost fun d _ => K * d.credits - 400) := by
  sep_enter d with hv hW hm htw hM hws hL
  unfold refCoreHeapPre
  generalize hacc : acceptTableList (witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ) = acc
  obtain ⟨hPn, hPk, -, hPell, hPB, hPcCl, hPcap, -, -, -, hPScl, hPSwit, -, hPM⟩ := hv.params
  have hR := hv.activeRep
  -- The sizes, and the bounds on the word size of the front.
  have hmcap : d.m ≤ d.hdr.cap := by
    have := Fintype.card_le_of_injective (fun v : Fin d.m => (⟨nid v, hR.nid_lt v⟩ : Fin d.hdr.cap))
      (fun x y hxy => hR.nid_inj (congrArg Fin.val hxy))
    simpa using this
  have hWcap : d.W.length ≤ d.hdr.cap := refWl_length_le hv hW.nodup
  have hN0 := refRefineNeed_le (h := d.hdr) (m := d.m) (kW := d.W.length) (ms := 0) hPcap hmcap
    hWcap (by wr_omega)
  obtain ⟨hfF1, hfF2, hfF3, hfF4, hfF5⟩ := refCore_frontFits hL hws hPn hPcap hN0
  clear hN0
  -- The depths.
  have hroot : d.hdr.root = nid d.D.tree.root := hR.root_eq
  have hcs : RefChildSlots d.D.tree d.hdr.cap a.left a.right nid :=
    refChildSlots_of_children hR.children_eq
  have hinj : Function.Injective nid := hR.nid_inj
  have hlt : ∀ v, nid v < d.hdr.cap := hR.nid_lt
  have hlL : a.left.length = d.hdr.cap := hR.left_len
  have hrL : a.right.length = d.hdr.cap := hR.right_len
  have hdL : a.dep.length = d.hdr.cap := hR.dep_len
  have hpref : d.D.tree.IsPrefix d.W.toFinset := hW.isPrefix
  have hbu := hW.bottomUp
  sep_step from (⟨d.m, d.D.tree, nid, d.W, d.hdr.cap, a.left, a.right, a.dep⟩ : RefDepthIn)
  have hdepL : (RefDepthIn.out ⟨d.m, d.D.tree, nid, d.W, d.hdr.cap, a.left, a.right,
      a.dep⟩).length = d.hdr.cap := by
    rw [RefDepthIn.out_length]; exact hdL
  have hdep : ∀ v ∈ dpNodes d.D.tree d.W.toFinset,
      (RefDepthIn.out ⟨d.m, d.D.tree, nid, d.W, d.hdr.cap, a.left, a.right, a.dep⟩).getD
        (nid v) 0 = d.D.tree.depth v :=
    RefDepthIn.out_depth (d := ⟨d.m, d.D.tree, nid, d.W, d.hdr.cap, a.left, a.right, a.dep⟩)
      hinj hlt hdL hcs hpref hbu
  generalize RefDepthIn.out ⟨d.m, d.D.tree, nid, d.W, d.hdr.cap, a.left, a.right, a.dep⟩ =
    dep1 at hdepL hdep ⊢
  clear hcs hinj hlt hlL hrL hdL hbu hroot
  -- The front.
  have hv1 := hv.withDep hdepL
  have hCM : C (2 * d.k + 3) ≤ d.M := by wr_omega
  have hC'M : C' ≤ d.M :=
    le_trans (Nat.le_mul_of_pos_right C' (show 0 < 2 * d.k + 2 by wr_omega)) (by wr_omega)
  sep_step from (⟨d.numColors, d.φ, d.s, d.M, d.k, d.m, d.D, nid, d.W, d.hdr,
    { a with dep := dep1 }⟩ : RefClosurePhaseIn) with hFO
  -- The two counts of the front.
  rw [← hhp]
  sep_step -- nApp
  sep_step -- nX
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnApp hnX
  subst hnApp hnX
  -- The facts of the front, in the names of the middle.
  have hAnd : A.Nodup := hFO.app_nodup
  have hAmem : ∀ y, y ∈ A ↔ y ∈ d.D.tree.appendices d.W.toFinset := hFO.app_mem
  have hAlen : A.length ≤ 2 * d.W.length := hFO.app_len
  have hisL : isAppF.length = d.hdr.cap := hFO.isApp_len
  have hGn : G.n = xToVF.length := hFO.G_n
  have hsh : RefShallowTD (2 * d.k + 1) G K_1 rootOut ms capOut out := hFO.shallow
  have hrp : out.outPar.getD rootOut capOut = capOut := hFO.root_par
  have hpfL : profF.length = d.hdr.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1)) :=
    hFO.prof_len
  have hend0 : pOutPar + 4 * capOut + capOut * d.hdr.ell_aut ≤
      pTabs + refFrontVWords d.M d.k d.hdr d.s.n := hFO.end_le
  have hend := hend0
  rw [← hhp] at hend
  have htabs : pTabs ≤ pOutPar := hFO.tabs_le
  obtain ⟨hv', hW', esOf, qsOf, hZ, hGadj, hprof⟩ := hFO.zeta
  obtain ⟨lam, hlamE⟩ : ∃ lam, lam = decodeLamEntry (refFrontTC (⟨d.numColors, d.φ, d.s, d.M,
      d.k, d.m, d.D, nid, d.W, d.hdr, { a with dep := dep1 }⟩ : RefClosurePhaseIn) hv' hW' pIsApp
      isAppF A tabsF lensF esOf qsOf) lamIdxF := ⟨_, rfl⟩
  rw [← hlamE] at hGadj hprof
  obtain ⟨hmark0, hlamOn0, hmin, hXc⟩ := refFront_zeta hlamE hZ
  have hmark : MarkSetRep d.s.n inXF xToVF vToXF (lambdaVerts d.D d.W.toFinset lam) := hmark0
  have hlamOn : ∀ hAT : d.D.IsAnnotatedTD d.s.adj (Finset.range d.s.n),
      IsLambdaOn (leanSmallClosureC d.k) d.D hAT (d.D.tree.appendices d.W.toFinset) lam := hlamOn0
  have hprofV : ∀ v ∈ d.W.toFinset, ProfRowValid d.s.adj (Finset.range d.s.n)
      (lambdaVerts d.D d.W.toFinset lam) d.D (dynEllAut d.k + 1) profF nid v := hprof
  clear hmark0 hlamOn0 hprof
  -- The bounds on the word size of the middle.
  have hbs : dynEllAut d.k = 9 * (2 * d.k + 1) + 9 := by unfold dynEllAut leanDynWidth; ring
  have hxn : xToVF.length ≤ d.s.n := markSetRep_le_n hmark
  have hms : ms ≤ 14 * d.M * (d.s.n + 1) := by
    have h1 := refMs_le hFO.G_simple hFO.G_tw hM hFO.K_le hFO.ms_le hFO.capOut_le
    rw [hGn] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (by wr_omega))
  have hN := refRefineNeed_le (h := d.hdr) (m := d.m) (kW := d.W.length) hPcap hmcap hWcap hms
  obtain ⟨hfM1, hfM2, hfM3, hfM4, hfM5, hfM6, hfM7⟩ :=
    refCore_midFits hL hws hPn hPcap hPell hN hend0 hxn
  rw [← hhp] at hfM1
  -- The space of the expansion, at the end `hp` of the arrays of `D_s`.
  have hN' := hN
  unfold refRefineNeed at hN'
  sep_apply (refBlock_join (q := hp) (a := pTabs + refFrontVWords d.M d.k d.hdr d.s.n - hp)
    (q' := pTabs + refFrontVWords d.M d.k d.hdr d.s.n)
    (S := refRefineScrWords d.M d.k d.s.n - refFixedWords d.hdr.cap d.s.n (dynEllAut d.k + 1) -
      refFrontVWords d.M d.k d.hdr d.s.n) (by wr_omega))
  sep_apply (refBlock_split (q := hp) (a := refExpandSpace ms (dynEllAut d.k))
    (S := pTabs + refFrontVWords d.M d.k d.hdr d.s.n - hp +
      (refRefineScrWords d.M d.k d.s.n - refFixedWords d.hdr.cap d.s.n (dynEllAut d.k + 1) -
        refFrontVWords d.M d.k d.hdr d.s.n)) (by wr_omega))
  -- The middle.
  sep_step from (⟨(⟨d.numColors, d.φ, d.s, d.M, d.k, d.m, d.D, nid, d.W, d.hdr,
      { a with dep := dep1 }⟩ : RefClosurePhaseIn), A, lam, inXF, xToVF, vToXF, G, K_1, rootOut,
    ms, capOut, dynEllAut d.k, pOutPar, out, profF⟩ : RefMidIn)
  -- The count of the blockages.
  subst hnExp
  sep_step -- nBlk
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnBlk
  subst hnBlk
  -- The pre of the graft.
  have hmin' : IsWeightMinimal d.s.adj (Finset.range d.s.n) d.D.toRootedTD d.W.toFinset d.k
      (leanSmallClosureC d.k) (fun v => (d.D.toRootedTD.depthFun hv1.isAnn.1 v : ℤ))
      (lambdaVerts d.D d.W.toFinset lam) := hmin
  have hGadj' : ∀ i < xToVF.length, ∀ j < xToVF.length, G.adj.Adj i j ↔
      (torso d.s.adj (Finset.range d.s.n) (lambdaVerts d.D d.W.toFinset lam)).Adj
        (xToVF.getD i 0) (xToVF.getD j 0) := hGadj
  have hremap' := h_12
  have hexp' := h_13
  have hmXle' := h_11
  rw [hbs] at hremap' hexp' hmXle'
  obtain ⟨EV, BV, hnE, hnB, hGP⟩ := refGraftPre_of_stages hv1 hW hm hM hmin' hmark hGn
    hFO.G_simple hFO.G_tw hGadj' hFO.K_le hFO.ms_le hFO.capOut_le h_2 h_3 h_4 h_5 h_8 h_9 hrp
    hremap' hexp' h_10 hmXle' h_14 pInX pScr pInBlk pProf pMapV (pCfgG + 6) hp
  clear hremap' hexp' hmXle' hmin hGadj
  rw [hnE, hnB]
  -- The bounds of the back.
  have hES : refExpandSpace ms (dynEllAut d.k) =
      refDXWords ms (dynEllAut d.k) + 2 * (2 ^ (dynEllAut d.k + 1) - 1) := by
    unfold refExpandSpace refDXWords; ring
  have hEVc : EV.length ≤ d.hdr.cap := by
    have h1 : EV.length ≤ Fintype.card (Fin d.m) := hGP.EV_nodup.length_le_card
    rw [Fintype.card_fin] at h1
    exact le_trans h1 hmcap
  have hfB := refCore_backFits hL hws hPn hPcap hN (g := ⟨d.s.adj, d.s.n, d.M, d.k, d.m, d.D,
      nid, d.W, d.hdr, { a with dep := dep1 }, lambdaVerts d.D d.W.toFinset lam, inXF,
      refInFMarks d.hdr.cap (d.W.map nid) (EV.map nid) (BV.map nid), EV, BV, stF.dfs.explored,
      stF.dfs.blocks, stF.profFlat, ms, refMapTD Dsh (fun a => xToVF.getD a 0), rootOut,
      capOut, out.outPar, out.outLeft, out.outRight, out.outBL, bagF, mX, xPar, xLeft, xRight,
      xBL, xBag, subBase, pInX, pScr, pInBlk, pProf, pMapV, pCfgG + 6, hp⟩) rfl rfl rfl rfl hWcap
    hEVc h_11
  have hRest : refBackScrNeed d.k d.s.n d.hdr.cap ≤ refDXWords ms (dynEllAut d.k) +
      (2 * (2 ^ (dynEllAut d.k + 1) - 1) + (pTabs + refFrontVWords d.M d.k d.hdr d.s.n - hp +
      (refRefineScrWords d.M d.k d.s.n - refFixedWords d.hdr.cap d.s.n (dynEllAut d.k + 1) -
        refFrontVWords d.M d.k d.hdr d.s.n) - refExpandSpace ms (dynEllAut d.k))) := by
    clear * - hN' hend hES
    wr_omega
  have hCfgG : pCfgG + 6 < 2 ^ ws := by
    have h1 := hL.orderOut
    have h2 := hL.scrG
    have h3 := hL.tabs
    clear * - h1 h2 h3 hfF1
    wr_omega
  -- The memory of the back.
  sep_apply (refDXRest_join hp ms (dynEllAut d.k)
    (pTabs + refFrontVWords d.M d.k d.hdr d.s.n - hp +
      (refRefineScrWords d.M d.k d.s.n - refFixedWords d.hdr.cap d.s.n (dynEllAut d.k + 1) -
        refFrontVWords d.M d.k d.hdr d.s.n) - refExpandSpace ms (dynEllAut d.k)))
  sep_apply (show Assn.list hp xPar * Assn.list (hp + refExpandCap ms (dynEllAut d.k)) xLeft *
      Assn.list (hp + refExpandCap ms (dynEllAut d.k) + refExpandCap ms (dynEllAut d.k)) xRight *
      Assn.list (hp + refExpandCap ms (dynEllAut d.k) + refExpandCap ms (dynEllAut d.k) +
        refExpandCap ms (dynEllAut d.k)) xBL *
      Assn.list (hp + refExpandCap ms (dynEllAut d.k) + refExpandCap ms (dynEllAut d.k) +
        refExpandCap ms (dynEllAut d.k) + refExpandCap ms (dynEllAut d.k)) xBag *
      Assn.list (hp + refExpandCap ms (dynEllAut d.k) + refExpandCap ms (dynEllAut d.k) +
        refExpandCap ms (dynEllAut d.k) + refExpandCap ms (dynEllAut d.k) +
        refExpandCap ms (dynEllAut d.k) * (dynEllAut d.k)) subBase =
      refDXArrays ms (dynEllAut d.k) hp xPar xLeft xRight xBL xBag subBase from rfl)
  sep_apply (refCoreArrays_join_dep (s := d.s) (φ := d.φ) d.hdr a dep1)
  -- The back.
  sep_step from (⟨⟨d.s.adj, d.s.n, d.M, d.k, d.m, d.D, nid, d.W, d.hdr, { a with dep := dep1 },
      lambdaVerts d.D d.W.toFinset lam, inXF,
      refInFMarks d.hdr.cap (d.W.map nid) (EV.map nid) (BV.map nid), EV, BV, stF.dfs.explored,
      stF.dfs.blocks, stF.profFlat, ms, refMapTD Dsh (fun a => xToVF.getD a 0), rootOut,
      capOut, out.outPar, out.outLeft, out.outRight, out.outBL, bagF, mX, xPar, xLeft, xRight,
      xBL, xBag, subBase, pInX, pScr, pInBlk, pProf, pMapV, pCfgG + 6, hp⟩, d.numColors, d.φ, d.s,
    xToVF, vToXF,
    2 * (2 ^ (dynEllAut d.k + 1) - 1) + (pTabs + refFrontVWords d.M d.k d.hdr d.s.n - hp +
      (refRefineScrWords d.M d.k d.s.n - refFixedWords d.hdr.cap d.s.n (dynEllAut d.k + 1) -
        refFrontVWords d.M d.k d.hdr d.s.n) - refExpandSpace ms (dynEllAut d.k))⟩ : RefBackIn)
    with hBO
  -- The facts of the post.
  have hfix : h'.FixedEq d.hdr := hBO.fixed
  have hcore : DynTDCoreValid d.M d.k d.φ h' a' d.s D' nid' := hBO.core
  have hdrop : ∃ hD : d.D.toRootedTD.IsRootedTD d.s.adj (Finset.range d.s.n),
      RefPotentialDrop d.M d.k d.D.toRootedTD hD d.W.toFinset D'.toRootedTD := hBO.drop
  -- The three parts of the fixed zone, and the variable zone, as blocks.
  have hlamL : lamIdxF.length = d.hdr.cap := hZ.2.2.1
  have hvL : vToXF.length = d.s.n := hmark.2.1
  have hstk : stF.dfs.stack.length = d.hdr.cap := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, -⟩ := h_14
    exact h1
  have hpf : stF.profFlat.length = d.hdr.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1)) :=
    hGP.prof_len
  have hexL : stF.dfs.explored.length = d.hdr.cap := hGP.exp_len
  have hblL : stF.dfs.blocks.length = d.hdr.cap := hGP.blk_len
  obtain ⟨-, ho1, ho2, ho3, ho4, -⟩ := h_9
  have ho5 : bagF.length = capOut * d.hdr.ell_aut := by rw [hPell]; exact h_12.1
  have hAW : (A ++ d.W).length ≤ 3 * d.W.length := by rw [List.length_append]; wr_omega
  have hV : hp + (refDXWords ms (dynEllAut d.k) + (2 * (2 ^ (dynEllAut d.k + 1) - 1) +
      (pTabs + refFrontVWords d.M d.k d.hdr d.s.n - hp +
      (refRefineScrWords d.M d.k d.s.n - refFixedWords d.hdr.cap d.s.n (dynEllAut d.k + 1) -
        refFrontVWords d.M d.k d.hdr d.s.n) - refExpandSpace ms (dynEllAut d.k)))) = pTabs +
      (refRefineScrWords d.M d.k d.s.n - refFixedWords d.hdr.cap d.s.n (dynEllAut d.k + 1)) := by
    clear * - hN' hend hES
    wr_omega
  sep_apply (refZone1_le (q := pIsApp) hL.lens hL.selIdx hL.lamIdx hL.vToX hL.cBag hL.cfgZ rfl
    hisL hlamL hvL)
  sep_apply (refZone2_le (q := pOrder) (kW := d.W.length) hL.outHdr rfl hL.stack hL.resM rfl
    (by simp) hAW hWcap rfl hstk rfl)
  sep_apply (refZone3_le (q := pXToV) (Z := refBackGraftScr d.hdr.cap d.k) hL.prof hL.xHdr rfl
    hL.blk hL.cfgG rfl hL.orderOut hL.scrG rfl hxn hpf (by simp [refXHdrList]) hexL hblL)
  sep_apply (refVar_le (out := { out with outBag := bagF }) ho1 ho2 ho3 ho4 ho5 htabs hhp hV)
  subst hacc
  sep_apply (show Assn.list b h'.toList * refCoreArrays d.hdr a' d.s d.φ *
      Assn.list d.hdr.pWitAcc (acceptTableList (witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ)) *
      Assn.list pW (d.W.map nid) * Assn.list pScr (List.replicate d.hdr.cap 0) *
      Assn.list pInX (List.replicate d.s.n 0) * Assn.list pInBlk (List.replicate d.hdr.cap 0) *
      Assn.list pMapV (List.replicate d.s.n 0) *
      Assn.block pIsApp (refZone1 d.hdr.cap d.s.n (dynEllAut d.k + 1)) *
      Assn.block pOrder (refZone2 d.hdr.cap (dynEllAut d.k + 1)) *
      Assn.block pXToV (refZone3 d.hdr.cap d.s.n (dynEllAut d.k + 1)) *
      Assn.block pTabs (refRefineScrWords d.M d.k d.s.n -
        refFixedWords d.hdr.cap d.s.n (dynEllAut d.k + 1)) =
      refCoreHeapPost d.M d.k d.s d.φ d.hdr h' a' b pW pScr (d.W.map nid) pInX pInBlk pMapV
        pIsApp pOrder pXToV pTabs from rfl)
  sep_step -- return
  sep_exists b, pW, pScr, nid, pInX, pInBlk, pMapV, pIsApp, pLens, pSelIdx, pLamIdx, pVToX, pCBag,
    pCfgZ, pOrder, pOutHdr, pStack, pResM, pXToV, pProf, pXHdr, pBlk, pCfgG, pOrderOut, pScrG,
    pTabs, h', a', m', D', nid'
  -- The credits.
  have hWc : d.W.toFinset.card = d.W.length := List.toFinset_card_of_nodup hW.nodup
  obtain ⟨hEVl, hBVl, hRl⟩ := refGraftPre_card_le hGP
  have hx : xToVF.length ≤ 3 * d.W.length * refFrontMv d.k := by
    have hAs : A.toFinset = d.D.tree.appendices d.W.toFinset := by
      ext y
      rw [List.mem_toFinset, hAmem]
    have hAc : (d.D.tree.appendices d.W.toFinset).card = A.length := by
      rw [← hAs, List.toFinset_card_of_nodup hAnd]
    have h1 : (lambdaVerts d.D d.W.toFinset lam).card ≤ (d.W.toFinset.card +
        (d.D.tree.appendices d.W.toFinset).card) * refFrontMv d.k := hXc
    rw [markSetRep_card hmark]
    rw [hWc, hAc] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ (by wr_omega))
  have hmsx : ms ≤ 14 * d.M * (xToVF.length + 1) := by
    have h1 := refMs_le hFO.G_simple hFO.G_tw hM hFO.K_le hFO.ms_le hFO.capOut_le
    rwa [hGn] at h1
  refine refCore_credits_close ?_
  exact refCore_cost_le (x := xToVF.length) hK rfl rfl rfl rfl rfl rfl hAlen hRl hmsx hx rfl rfl
    hEVl hBVl h_11 rfl rfl hWc hBO.explored_le

end RefCore

end MinorDecomp.Dyn
