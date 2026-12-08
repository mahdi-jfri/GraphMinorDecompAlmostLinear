module

public import MinorDecomp.Lean.UpWLCase2Fin
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of Main Lemma 4.4 as a program

In Case 2 of the loop the node `t` has its parent `p` in `P`, and
`torso(p)` has at least `2^{2k} + 2` hyperedges. The program `upCase2` reads the hyperedge
`e_t = hTorsoE[parHalf t]` of `torso(p)` toward `t`, writes `A = {e_t}` at the front of the array
at `aP`, takes `tk` words from the tank, and calls Lemma 10.1 (`kpLemma101`) on `torso(p)` with
the multiplicity `3`, the unbreakability `s'` of the torsos of `P` (invariant 6) and the rank
bound `r = 2k`. Then `upC2Fin` runs the case that the result asks for.

The paper calls Lemma 10.1 with `p = 4`. Our Lemma 10.1 returns a
multiplicity-`p`-violator, which has `p + 1` hyperedges, so `p = 3` gives the four hyperedges
that Case 2.3 needs.

The time is that of Lemma 10.1 with `|A| = 1` and `λ(A) ≤ adhsize(𝒯) ≤ 2k`, and that of the
end (`upC2Cost`). Both are bounds in `k` and `s'` only.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState DownWL HGraph

/-- The time of Case 2: Lemma 10.1 with `|A| = 1` and `λ(A) ≤ 2k`, the end, and a constant. -/
@[expose] def upC2Cost (wd : UpWd) : ℕ :=
  kpLemma101Cost 1 (2 * wd.k) wd.s1 wd.k wd.r 3 wd.T + upFinCost wd + 400

/-- **The work areas fit Lemma 10.1.** For an input `x` of Lemma 7.4 with `A = {e}` of order at
most `2k`, multiplicity `3`, the numbers `s'`, `k` and `r = 2k` of the work areas, and the
lists of the work areas, the facts on the sizes in the pre of Lemma 10.1 hold. -/
lemma UpWd.Ok.kpBufs {wd : UpWd} {w k s wdP E : ℕ} (h : wd.Ok w k s wdP E) (hk : 1 ≤ k)
    {x : KwMainIn} (hA : x.A.length = 1) (hs : x.s = wd.s1) (hkx : x.k = wd.k)
    (hr : x.r = wd.r) (hp : x.p = 3) (hlam : x.S.toHGraph.lam x.A.toFinset ≤ 2 * k)
    (hbA : x.bdA.length = wd.nrS) (hdb : x.dbuf.length = wd.nrS) (hxb : x.xbuf.length = wd.nrS)
    (hzb : x.zbuf.length = wd.nrS) (hib : x.ibuf.length = wd.niS)
    (hvO : x.vOut.length = wd.nvS) (hbO : x.bdOut.length = wd.nvS)
    (hcb : x.cb.length = wd.T + 1) (hmb : x.mb.length = 4) (hqb : x.qb.length = wd.T + 1)
    (hout : x.out.length = wd.noS) (hbest : x.best.length = wd.T)
    (hla : x.arest.length = wd.L * wd.T + wd.T) :
    x.T = wd.T ∧ 2 ^ x.S.toHGraph.lam x.A.toFinset ≤ wd.L ∧ x.BufOk w ∧
      kpAMax x * x.r ≤ x.bdA.length ∧ kpAMax x * x.r ≤ x.dbuf.length ∧
      kpAMax x * x.r ≤ x.xbuf.length ∧ kpAMax x * x.r + x.k ≤ x.zbuf.length ∧
      kpAMax x + 2 * x.T + 1 ≤ x.ibuf.length ∧ kpAMax x * x.r + x.k + 4 < 2 ^ w ∧
      2 ^ x.S.toHGraph.lam x.A.toFinset * x.T + x.best.length ≤ x.arest.length := by
  have hT : x.T = wd.T := by
    show x.p * x.s ^ x.r = wd.T
    rw [hp, hs, hr, h.T_eq]
  have hL2 : 2 ^ x.S.toHGraph.lam x.A.toFinset ≤ wd.L := by
    unfold UpWd.L
    rw [h.k_eq]
    exact Nat.pow_le_pow_right (by norm_num) hlam
  have hLT : 2 ^ x.S.toHGraph.lam x.A.toFinset * x.T ≤ wd.L * wd.T := by
    rw [hT]; exact Nat.mul_le_mul_right _ hL2
  have hAM : kpAMax x ≤ wd.AM := by
    unfold kpAMax UpWd.AM
    rw [hA]; wr_omega
  have hAMr : kpAMax x * x.r ≤ wd.AM * wd.r := by
    rw [hr]; exact Nat.mul_le_mul_right _ hAM
  have hAM1 : 1 ≤ wd.AM := by unfold UpWd.AM; wr_omega
  have hr1 : wd.r ≤ wd.AM * wd.r := Nat.le_mul_of_pos_left _ hAM1
  have hnr : wd.nrS = wd.AM * wd.r + wd.k := by unfold UpWd.nrS; rw [Nat.mul_comm]
  have hnv : wd.nvS = wd.r * wd.niS := rfl
  have hni : wd.niS = wd.AM + 2 * wd.T + 1 := rfl
  have hno : wd.noS = HGraph.chipTreeMaxNodes wd.s1 wd.k * (wd.T + 1) := rfl
  have hAMe : wd.AM = 1 + wd.L * wd.T := rfl
  have hb := h.big
  unfold UpWd.big at hb
  have hs1 : 1 ≤ wd.s1 := by
    rw [h.s1_eq]
    unfold upBound
    have : 0 < 2 * k * (2 ^ (2 * k) + 1) := Nat.mul_pos (by wr_omega) (Nat.succ_pos _)
    wr_omega
  have hk1 : 1 ≤ wd.k := by rw [h.k_eq]; exact hk
  refine ⟨hT, hL2, ⟨by wr_omega, by wr_omega, ?_, ?_, ?_, ?_, ?_, by wr_omega, by wr_omega, ?_, ?_, by wr_omega,
    by wr_omega, by wr_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, ?_, ?_, ?_⟩
  · rw [hA, hr, hbA]; wr_omega
  · rw [hA, hr, hdb]; wr_omega
  · rw [hA, hr, hxb]; wr_omega
  · rw [hA, hr, hkx, hzb]; wr_omega
  · rw [hA, hT, hib]; wr_omega
  · rw [hr, hib, hvO, hnv]
  · rw [hr, hib, hbO, hnv]
  · rw [hs, hkx, hT, hout, hno]
  · rw [hA, hr, hkx]; wr_omega
  · rw [hib]; wr_omega
  · rw [hA, hla]; wr_omega
  · rw [hs]; wr_omega
  · rw [hout]; wr_omega
  · rw [hvO]; wr_omega
  · rw [hbO]; wr_omega
  · rw [hbest]; wr_omega
  · rw [hT, hib]; wr_omega
  · rw [hkx]; wr_omega
  · rw [hbest, hla]; wr_omega

wram_def upCase2 (kpP finP : ℕ) (sbdDescP, t, p, hp, psP, wdP) {
  hgD := mem[sbdDescP + 1]
  hNodeP := mem[sbdDescP + 12]
  hTP := mem[sbdDescP + 17]
  eToHP := mem[sbdDescP + 21]
  et := mem[hTP + hp]
  s1 := mem[wdP]
  k := mem[wdP + 1]
  r := mem[wdP + 2]
  tt := mem[wdP + 3]
  sI := mem[wdP + 4]
  sQ := mem[wdP + 5]
  bsz := mem[wdP + 6]
  tk := mem[wdP + 7]
  frP := mem[wdP + 9]
  aP := mem[wdP + 10]
  bdAP := mem[wdP + 11]
  dP := mem[wdP + 12]
  xsP := mem[wdP + 13]
  zP := mem[wdP + 14]
  emAP := mem[wdP + 15]
  iP := mem[wdP + 16]
  emP := mem[wdP + 17]
  vOutP := mem[wdP + 18]
  bdOutP := mem[wdP + 19]
  hdrP := mem[wdP + 20]
  cP := mem[wdP + 21]
  cntP := mem[wdP + 22]
  mP := mem[wdP + 23]
  qP := mem[wdP + 24]
  outP := mem[wdP + 25]
  posP := mem[wdP + 26]
  bestP := mem[wdP + 27]
  resP := mem[wdP + 28]
  enP := mem[wdP + 29]
  offP := mem[wdP + 30]
  fP := mem[wdP + 31]
  tP := mem[wdP + 32]
  stP := mem[wdP + 33]
  hP := mem[wdP + 34]
  foP := offP + 2
  mem[aP] := et
  blk := mem[frP]
  nb := blk + tk
  mem[frP] := nb
  v := kpP(hgD, aP, 1, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
    outP, posP, bestP, resP, s1, k, r, 3, eToHP, hNodeP, p, tt, enP, foP, fP, tP, stP, hP, sI, sQ,
    blk, bsz)
  z := finP(sbdDescP, t, p, v, psP, wdP)
  return 0
}

/-- The input of `upCase2`: the loop's data, the work areas with `E = capE`, the room `M`, and
the tank at `fr` of `R` words. -/
structure UpC2In where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  s : ℕ
  S0 : SBDState
  q : List ℕ
  i : ℕ
  S : SBDState
  ps : List ℕ
  wd : UpWd
  E : ℕ
  M : ℕ
  fr : ℕ
  R : ℕ

/-- **Case 2 of Main Lemma 4.4.** For `t = q[i]` with parent `p = parNode t` and the half-edge
`parHalf t` of `p`, with the facts of Case 2 (`UpC2Ctx`) and a tank of `R ≥ tk` words, `upCase2`
takes a step of the loop (`UpStepOk`) with at most `upRoom2` new entries in each array of the
store, and uses `tk` words of the tank. -/
@[expose] def upCase2Spec (w : ℕ) : Spec UpC2In where
  pre := fun x args => ⨆ (psP : ℕ) (wdP : ℕ),
    ⌜args = [x.L.descP, x.q.getD x.i 0, x.S.parNode (x.q.getD x.i 0),
        x.S.parHalf (x.q.getD x.i 0), psP, wdP] ∧
      UpC2Ctx w x.G x.L x.k x.s x.S0 x.q x.i x.S x.ps x.wd wdP x.E x.M psP ∧
      x.wd.tk ≤ x.R ∧ x.fr + x.R < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list psP x.ps * Assn.list wdP x.wd.desc * x.wd.areas x.E *
    (x.wd.frP ↦ x.fr) * Assn.tank x.fr x.R
  post := fun x args r => ⨆ (psP : ℕ) (wdP : ℕ) (S' : SBDState) (ps' : List ℕ),
    ⌜args = [x.L.descP, x.q.getD x.i 0, x.S.parNode (x.q.getD x.i 0),
        x.S.parHalf (x.q.getD x.i 0), psP, wdP] ∧ r = 0 ∧
      UpStepOk x.G x.k x.s x.S0 x.q x.i x.S x.ps S' ps' 0 ∧ DwRes x.L w x.S (upRoom2 x.wd) S' ∧
      ps'.length = x.ps.length⌝ *
    sbdAssn x.L S' * Assn.list psP ps' * Assn.list wdP x.wd.desc * x.wd.areas x.E *
    (x.wd.frP ↦ x.fr + x.wd.tk) * Assn.tank (x.fr + x.wd.tk) (x.R - x.wd.tk)

@[irreducible] private def c2Hold (A : Assn) : Assn := A
private lemma c2Hold_eq (A : Assn) : c2Hold A = A := by unfold c2Hold; rfl

private lemma SE.c2_repack {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs Hs' : List Assn} (heq : Hs.prod = Hs'.prod) {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l c Hs' s Q) : SE w p names l c Hs s Q := by
  unfold SE at h ⊢; rwa [heq]

private lemma c2_sbd_init (L : SBDLayout) (S : SBDState) :
    sbdAssn L S = Assn.list L.descP L.descList * Assn.list L.hTorsoEP S.hTorsoE *
      c2Hold (Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] * sbdNodeAssn L S *
        Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
        Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hNodeP S.hNode * Assn.list L.hOppP S.hOpp *
        Assn.list L.hEdgeP S.hEdge * Assn.list L.hPrevP S.hPrev * Assn.list L.hNextP S.hNext *
        sbdAdhAssn L S * sbdArenaAssn L S) := by
  rw [sbdAssn_unfold, sbdEdgeAssn_unfold, c2Hold_eq]; ac_rfl

private lemma c2_sbd_kp (L : SBDLayout) (S : SBDState) :
    sbdAssn L S = hgAssn L.hgL S.hg * Assn.list L.eToHP S.eToH * Assn.list L.hNodeP S.hNode *
      c2Hold (Assn.list L.descP L.descList * Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
        Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge *
        Assn.list L.hPrevP S.hPrev * Assn.list L.hNextP S.hNext * Assn.list L.hTorsoEP S.hTorsoE *
        sbdAdhAssn L S * Assn.list L.vGlobP S.vGlob * Assn.list L.gMarkP S.gMark) := by
  rw [sbdAssn_unfold, sbdEdgeAssn_unfold, sbdArenaAssn_unfold, c2Hold_eq]; ac_rfl

private lemma c2_rot6 (a1 a2 a3 a4 a5 a6 : Assn) :
    a1 * (a2 * (a3 * (a4 * (a5 * a6)))) = a3 * c2Hold (a1 * (a2 * (a4 * (a5 * a6)))) := by
  rw [c2Hold_eq]; ac_rfl

private lemma areasK_pack_kp (wd : UpWd) (E a0 : ℕ) (la lm : List ℕ) (o0 o1 : ℕ) (lf : List ℕ) :
    wd.areasK E a0 la lm o0 o1 lf =
      (wd.aP ↦ a0) * Assn.list (wd.aP + 1) la * Assn.list wd.mP lm * Assn.list (wd.offP + 2) lf *
      wd.sharedBufs * wd.kpOnlyBufs E *
      c2Hold ((wd.offP ↦ o0) * ((wd.offP + 1) ↦ o1) * wd.splitCommonBufs * wd.partOnlyBufs) := by
  rw [wd.areasK_parts, c2Hold_eq]; ac_rfl

private lemma wd_desc_len (wd : UpWd) : wd.desc.length = 43 := rfl
private lemma sbd_desc_len (L : SBDLayout) : L.descList.length = 23 := rfl

local macro "wd_load " v:ident ", " val:term : tactic =>
  `(tactic| (
    sep_step
    rename_i hEq
    change $v = $val at hEq
    subst hEq))

set_option maxHeartbeats 4000000 in
theorem upCase2_meets {w : ℕ} {pr : Program} {f kpP finP : ℕ}
    (hp : pr.procs[f]? = some (upCase2 kpP finP))
    (hkp : Meets w pr kpP ((kpLemma101Spec w).withCost fun x _ =>
      kpLemma101Cost x.z.y.x.A.length (x.z.y.x.S.toHGraph.lam x.z.y.x.A.toFinset) x.z.y.x.s
        x.z.y.x.k x.z.y.x.r x.z.y.x.p x.z.y.x.best.length))
    (hfin : Meets w pr finP ((upC2FinSpec w).withCost fun x _ => upFinCost x.wd)) :
    Meets w pr f ((upCase2Spec w).withCost fun x _ => upC2Cost x.wd) := by
  sep_enter ⟨G, L, k, s, S0, q, i, S, ps, wd, E, M, fr, R⟩ with hC htk hfrW
  have hC' := hC
  obtain ⟨hJ, hq, ⟨ht_lt, ht_act, ht_int, htP⟩, hbig, hk1, hOk, hE, hcap, hroom, hAd, hpsW⟩ := hC'
  subst hE
  have hV := hJ.va.1
  wr_set t := q.getD i 0 with ht_def
  let tN : S.ActiveNode := ⟨t, ht_lt, ht_act⟩
  have ht2 : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN ht_int
  have htr : t ≠ S.root := fun h => htP (h ▸ hJ.inv.root)
  have hpP : S.parNode t ∈ upP S0 S ps := hJ.par_mem hq ht_def.symm ht2 htP
  obtain ⟨hp_lt, hp_act⟩ := hJ.inv.act _ hpP
  let pN : S.ActiveNode := ⟨S.parNode t, hp_lt, hp_act⟩
  have hpd : 2 ≤ S.activeTree.degree pN := hJ.inv.int pN hpP
  have hhm : S.parHalf t ∈ S.nodeHalfEdges (S.parNode t) := (hV.parHalf_edge tN pN htr rfl hpd).1
  have hact : S.isActiveH (S.parHalf t) := (hV.parHalf_spec tN htr).2.2
  have hmem := hV.hTorsoE_mem_kpR pN hpd hhm
  have hlam : S.hg.toHGraph.lam [S.hTorsoE.getD (S.parHalf t) 0].toFinset ≤ 2 * k := by
    have h1 : S.hg.toHGraph.lam {S.hTorsoE.getD (S.parHalf t) 0} ≤ hJ.va.1.toSBD.adhSize :=
      arena_lam_singleton_le hJ.va hmem.1
    have h2 := hJ.inv.adh
    have e : [S.hTorsoE.getD (S.parHalf t) 0].toFinset = {S.hTorsoE.getD (S.parHalf t) 0} := rfl
    rw [e]; wr_omega
  have hph : S.parHalf t < S.hTorsoE.length := by
    rw [hV.len_hTorsoE]
    unfold SBDState.isActiveH SBDState.isActiveTE at hact
    obtain ⟨⟨-, h1, -⟩, h2⟩ := hact
    have := hV.teNext_le
    wr_omega
  have het_g : S.hTorsoE[S.parHalf t]'hph = S.hTorsoE.getD (S.parHalf t) 0 :=
    (List.getD_eq_getElem _ _ _).symm
  have hlamK : 2 ^ S.hg.toHGraph.lam [S.hTorsoE.getD (S.parHalf t) 0].toFinset ≤ 2 ^ (2 * k) :=
    Nat.pow_le_pow_right (by norm_num) hlam
  have hn : 2 ^ S.hg.toHGraph.lam [S.hTorsoE.getD (S.parHalf t) 0].toFinset *
      (2 * 2 ^ (2 * k) * pwBlk wd.sI wd.sQ) ≤ wd.tk := by
    rw [hOk.tk_eq, hOk.bsz_eq]
    exact Nat.mul_le_mul_right _ hlamK
  have hmono : kpLemma101Cost 1 (S.hg.toHGraph.lam [S.hTorsoE.getD (S.parHalf t) 0].toFinset)
      wd.s1 wd.k wd.r 3 wd.T ≤ kpLemma101Cost 1 (2 * wd.k) wd.s1 wd.k wd.r 3 wd.T :=
    kpLemma101Cost_mono (by rw [hOk.k_eq]; exact hlam)
  have hU : (hJ.va.1.toSBD.torso pN).IsUnbreakable wd.s1 wd.k := by
    rw [hOk.s1_eq, hOk.k_eq]
    exact hJ.va.1.toSBD.torso_isUnbreakable_of_set hpd (hJ.inv.unbrP pN hpP)
  have hLc : LcAddrs w L.hgL S.hg := by
    unfold LcAddrs
    exact ⟨hAd.hgDescP, hAd.hgVDegP, hAd.hgVIncHeadP, hAd.hgVMarkP, hAd.hgEIncHeadP, hAd.hgIncVP,
      hAd.hgIncEP, hAd.hgViNextP, hAd.hgEiNextP⟩
  have hbW := hOk.big
  unfold UpWd.big at hbW
  have hwdW := hOk.wdW; have hfrPW := hOk.frW; have haPW := hOk.aPW; have hbdAW := hOk.bdAPW
  have hdPW := hOk.dPW; have hxsW := hOk.xsPW; have hzPW := hOk.zPW; have hemAW := hOk.emAPW
  have hiPW := hOk.iPW; have hemPW := hOk.emPW; have hvOW := hOk.vOutPW
  have hbdOW := hOk.bdOutPW; have hhdrW := hOk.hdrPW; have hcPW := hOk.cPW
  have hcntW := hOk.cntPW; have hmPW := hOk.mPW; have hqPW := hOk.qPW; have houtW := hOk.outPW
  have hposW := hOk.posPW; have hbestW := hOk.bestPW; have hresW := hOk.resPW
  have henW := hOk.enPW; have hoffW := hOk.offPW; have hfPW := hOk.fPW; have htPW := hOk.tPW
  have hstW := hOk.stPW; have hhPW := hOk.hPW
  have hTe := hOk.T_eq; have hsIe := hOk.sI_eq; have hsQe := hOk.sQ_eq
  have hD := hAd.descP; have hTEP := hAd.hTorsoEP
  have hDL : L.descList.length = 23 := sbd_desc_len L
  have hWDL : wd.desc.length = 43 := wd_desc_len wd
  -- Step 1: Read 4 words from `L.descList` + `et` with ONLY 8 atoms in `Hs`!
  sep_apply (c2_sbd_init L S)
  sep_step; change hgD = L.hgL.descP at hhgD; subst hhgD
  sep_step; change hNodeP = L.hNodeP at hhNodeP; subst hhNodeP
  sep_step; change hTP = L.hTorsoEP at hhTP; subst hhTP
  sep_step; change eToHP = L.eToHP at heToHP; subst heToHP
  sep_step; rw [het_g] at *; try subst et
  sep_apply (c2_sbd_init L S).symm
  -- Step 2: Put `wd.desc` at index 0 with 2-atom `Hs` for all 34 descriptor loads!
  apply SE.c2_repack (Hs' :=
    [Assn.list wdP wd.desc,
     c2Hold (sbdAssn L S * (Assn.list psP ps * (wd.areas S.hg.capE * ((wd.frP ↦ fr) * Assn.tank fr R))))])
    (by simp only [List.prod_cons, List.prod_nil, mul_one]; exact c2_rot6 _ _ _ _ _ _)
  wd_load s1, wd.s1; wd_load k_1, wd.k; wd_load r, wd.r
  sep_step; change tt = wd.T at htt; rw [hTe] at htt; subst htt
  wd_load sI, wd.sI; wd_load sQ, wd.sQ
  sep_step; change bsz = wd.bsz at hbsz; rw [hOk.bsz_eq] at hbsz; subst hbsz
  wd_load tk, wd.tk
  wd_load frP, wd.frP; wd_load aP, wd.aP; wd_load bdAP, wd.bdAP; wd_load dP, wd.dP
  wd_load xsP, wd.xsP; wd_load zP, wd.zP; wd_load emAP, wd.emAP; wd_load iP, wd.iP
  wd_load emP, wd.emP; wd_load vOutP, wd.vOutP; wd_load bdOutP, wd.bdOutP; wd_load hdrP, wd.hdrP
  wd_load cP, wd.cP; wd_load cntP, wd.cntP; wd_load mP, wd.mP; wd_load qP, wd.qP
  wd_load outP, wd.outP; wd_load posP, wd.posP; wd_load bestP, wd.bestP; wd_load resP, wd.resP
  wd_load enP, wd.enP; wd_load offP, wd.offP; wd_load fP, wd.fP; wd_load tP, wd.tP
  wd_load stP, wd.stP; wd_load hP, wd.hP
  sep_step -- foP := offP + 2
  apply SE.c2_repack (Hs' :=
    [sbdAssn L S, Assn.list psP ps, Assn.list wdP wd.desc, wd.areas S.hg.capE, (wd.frP ↦ fr), Assn.tank fr R])
    (by simp only [List.prod_cons, List.prod_nil, mul_one]; exact (c2_rot6 _ _ _ _ _ _).symm)
  -- Step 3: Run `mem[aP] := et`, `blk := mem[frP]`, `nb := blk + tk`, `mem[frP] := nb` with ONLY 12 atoms!
  sep_apply (wd.areas_eq S.hg.capE)
  have hla : la.length = wd.L * wd.T + wd.T := by assumption
  have hlm : lm.length = 4 := by assumption
  have hlf : lf.length = wd.L * wd.T := by assumption
  sep_apply (areasK_pack_kp wd S.hg.capE a0 la lm o0 o1 lf)
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show (wd.aP ↦ S.hTorsoE.getD (S.parHalf t) 0) * Assn.list (wd.aP + 1) la =
    Assn.list wd.aP ([S.hTorsoE.getD (S.parHalf t) 0] ++ la) from rfl)
  sep_apply (tank_cut (h := fr) (R := R) hn htk)
  -- Now unpack ONLY the `kp101` arrays!
  sep_apply wd.sharedBufs_eq
  sep_apply (wd.kpOnlyBufs_eq S.hg.capE)
  have l1 : wbdA.length = wd.nrS := by assumption
  have l2 : wdbuf.length = wd.nrS := by assumption
  have l3 : wxbuf.length = wd.nrS := by assumption
  have l4 : wzbuf.length = wd.nrS := by assumption
  have l5 : wibuf.length = wd.niS := by assumption
  have l6 : wvOut.length = wd.nvS := by assumption
  have l7 : wbdOut.length = wd.nvS := by assumption
  have l8 : wcb.length = wd.T + 1 := by assumption
  have l9 : wqb.length = wd.T + 1 := by assumption
  have l10 : wout.length = wd.noS := by assumption
  have l11 : wbest.length = wd.T := by assumption
  have l12 : wen.length = wd.L := by assumption
  have l13 : wF.length = wd.T := by assumption
  have l14 : wTw.length = wd.T := by assumption
  have l15 : wstk.length = wd.T := by assumption
  obtain ⟨hTx, hL2, hBuf, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hOk.kpBufs (x := ⟨L.hgL, S.hg,
    [S.hTorsoE.getD (S.parHalf t) 0], la, wbdA, wdbuf, wxbuf, wzbuf, wibuf, wvOut, wbdOut, wcb, lm,
    wqb, wout, wbest, wd.s1, wd.k, wd.r, 3⟩) hk1 rfl rfl rfl rfl rfl hlam l1 l2 l3 l4 l5 l6 l7 l8
    hlm l9 l10 l11 hla
  obtain ⟨hOkOn, hEH, hne, -⟩ := hJ.va.kp101_pre pN hpd hhm (w := w) (x := ⟨L.hgL, S.hg,
    [S.hTorsoE.getD (S.parHalf t) 0], la, wbdA, wdbuf, wxbuf, wzbuf, wibuf, wvOut, wbdOut, wcb, lm,
    wqb, wout, wbest, wd.s1, wd.k, wd.r, 3⟩) rfl rfl hU
    (by show _ ≤ wd.r; rw [hOk.r_eq]; exact hJ.inv.adh) hBuf hLc
  have hL2' : 2 ^ S.hg.toHGraph.lam [S.hTorsoE.getD (S.parHalf t) 0].toFinset ≤ wd.L := hL2
  have hen : 2 ^ S.hg.toHGraph.lam [S.hTorsoE.getD (S.parHalf t) 0].toFinset ≤ wen.length := by
    wr_omega
  have hF : 3 * wd.s1 ^ wd.r ≤ wF.length := by wr_omega
  have hTw : 3 * wd.s1 ^ wd.r ≤ wTw.length := by wr_omega
  have hstk : 3 * wd.s1 ^ wd.r ≤ wstk.length := by wr_omega
  have hfo : 2 ^ S.hg.toHGraph.lam [S.hTorsoE.getD (S.parHalf t) 0].toFinset *
      (3 * wd.s1 ^ wd.r) ≤ lf.length := by
    rw [hlf, ← hTe]; exact Nat.mul_le_mul_right _ hL2'
  have hsI : wd.r * (3 * wd.s1 ^ wd.r) ≤ wd.sI := by rw [← hTe, hsIe]
  have hsQ : wd.r * wd.r * (3 * wd.s1 ^ wd.r) ≤ wd.sQ := by rw [← hTe, hsQe]
  have hTsI : 3 * wd.s1 ^ wd.r + wd.sI + 2 < 2 ^ w := by wr_omega
  have h23 : 23 < 2 ^ w := by wr_omega
  have hNB : 2 * 2 ^ S.hg.toHGraph.lam [S.hTorsoE.getD (S.parHalf t) 0].toFinset ≤
      2 * 2 ^ (2 * k) := by wr_omega
  have hblk : fr + 2 ^ S.hg.toHGraph.lam [S.hTorsoE.getD (S.parHalf t) 0].toFinset *
      (2 * 2 ^ (2 * k) * pwBlk wd.sI wd.sQ) < 2 ^ w := by wr_omega
  have hfoW : wd.offP + 2 + lf.length < 2 ^ w := by wr_omega
  have haW : wd.aP + ([S.hTorsoE.getD (S.parHalf t) 0].length + la.length) < 2 ^ w := by
    simp only [List.length_singleton]; wr_omega
  have hqW : wd.qP + (3 * wd.s1 ^ wd.r + 1) < 2 ^ w := by wr_omega
  sep_apply (c2_sbd_kp L S)
  sep_step from (⟨⟨⟨⟨L.hgL, S.hg, [S.hTorsoE.getD (S.parHalf t) 0], la, wbdA, wdbuf, wxbuf, wzbuf,
    wibuf, wvOut, wbdOut, wcb, lm, wqb, wout, wbest, wd.s1, wd.k, wd.r, 3⟩, S.eToH, S.hNode,
    S.parNode t⟩, wen⟩, lf, wF, wTw, wstk, 2 * 2 ^ (2 * k)⟩ : Kp101In)
  have hout : Kp101Out S.hg.toHGraph (kpR S.eToH S.hNode (S.parNode t)) wd.s1 k 3 wd.T
      [S.hTorsoE.getD (S.parHalf t) 0] v Es mb' := by
    rwa [← hOk.k_eq, hTe]
  have hfo' : v ≠ 1 → fo'.take Es.length = pwEnds 1 Es := by assumption
  have hal : ar.length + Es.flatten.length = wd.L * wd.T + wd.T := by
    have : ar.length + Es.flatten.length = la.length := by assumption
    wr_omega
  have hmb' : mb'.length = 4 := by
    have : mb'.length = lm.length := by assumption
    wr_omega
  have hfol : fo'.length = wd.L * wd.T := by
    have : fo'.length = lf.length := by assumption
    wr_omega
  sep_apply (show Assn.list wd.aP ([S.hTorsoE.getD (S.parHalf t) 0] ++ (Es.flatten ++ ar)) =
    (wd.aP ↦ S.hTorsoE.getD (S.parHalf t) 0) * Assn.list (wd.aP + 1) (Es.flatten ++ ar) from rfl)
  sep_apply (c2_sbd_kp L S).symm
  sep_apply (wd.le_sharedBufs (wvOut := vOut') (wbdOut := bdOut') ⟨by wr_omega, by wr_omega⟩)
  sep_apply (wd.le_kpOnlyBufs (E := S.hg.capE) (wbdA := bdA') (wdbuf := dbuf') (wxbuf := xbuf')
    (wzbuf := zbuf') (wibuf := ibuf') (wcb := cb') (wqb := qb') (wout := out') (wbest := best')
    (wen := en') (wF := F') (wTw := Tw') (wstk := stk')
    ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
     by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩)
  sep_apply (areasK_pack_kp wd S.hg.capE (S.hTorsoE.getD (S.parHalf t) 0) (Es.flatten ++ ar) mb' o0 o1 fo').symm
  sep_step from (⟨G, L, k, s, S0, q, i, S, ps, wd, S.hg.capE, M, v, Es, ar, mb', o0, o1, fo'⟩ :
    UpC2FIn)
  sep_run
  unfold upC2Cost
  simp only [List.length_singleton, l11]
  clear * - hmono
  wr_omega

end MinorDecomp
