module

public import MinorDecomp.Lean.UpWLCase1
public import MinorDecomp.Lean.UpWLCase2
import MinorDecomp.Wram.FastArithHook

/-!
# One turn of the loop of Main Lemma 4.4

The loop of Main Lemma 4.4 looks at the nodes `t` in a top-down order
`q`. This file gives the programs of one turn.

* `upParHalf` reads the half-edge `parHalf t` of the parent `p` of `t` toward `t`.
* `upTest` tells if `q[i]` is still to be done: an active internal node outside `P`.
* `upStep` does the step for such a node: Case 1 (`upCase1`) when `torso(p)` has at most
  `2^{2k} + 1` hyperedges, that is when `nDeg[p] < 2^{2k} + 2`, and Case 2 (`upCase2`) otherwise.

A step keeps the invariant of the loop and makes the measure `upMeas` smaller (`UpStepOk`).
Case 1 costs `O(‖torso(t)‖)`, which the drop of the potential `upPsi` pays for, and Case 2 costs
a number that depends on `k` and `s'` only.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState DownWL HGraph

/-! ## The half-edge of the parent toward a node -/

/-- The half-edge `parHalf t` of the parent of `t` toward `t`: of the two half-edges of the parent
edge of `t`, the one that is not at `t`. -/
wram_def upParHalf (sbdDescP, t) {
  nParP := mem[sbdDescP + 7]
  hNodeP := mem[sbdDescP + 12]
  te := mem[nParP + t]
  h0 := 2 * te
  a := mem[hNodeP + h0]
  if a == t {
    h1 := h0 + 1
    return h1
  }
  return h0
}

/-- The input of `upParHalf`. -/
structure UpPhIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  t : ℕ

/-- `upParHalf` returns `parHalf t` for an active node `t` other than the root. -/
@[expose] def upParHalfSpec (w : ℕ) : Spec UpPhIn where
  pre := fun x args => ⌜args = [x.L.descP, x.t] ∧ x.S.Valid x.G ∧ x.t < x.S.capN ∧
      x.S.nActive.getD x.t 0 = 1 ∧ x.t ≠ x.S.root ∧ x.L.AddrsOk x.S w⌝ * sbdAssn x.L x.S
  post := fun x args r => ⌜args = [x.L.descP, x.t] ∧ r = x.S.parHalf x.t⌝ * sbdAssn x.L x.S

set_option maxHeartbeats 1600000 in
theorem upParHalf_meets {w : ℕ} {pr : Program} {f : ℕ} (hp : pr.procs[f]? = some upParHalf) :
    Meets w pr f ((upParHalfSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨G, L, S, t⟩ with hV ht_lt ht_act htr hAd
  let tN : S.ActiveNode := ⟨t, ht_lt, ht_act⟩
  obtain ⟨pN, -, -, -, hte, -⟩ := hV.parNode_spec tN htr
  have hteN := hV.teNext_le
  have hte_lt : S.nParEdge.getD t 0 < S.teNext := hte.2.1
  have hlP := hV.len_nParEdge
  have hlN := hV.len_hNode
  have hte_g : S.nParEdge[t]'(by rw [hlP]; exact ht_lt) = S.nParEdge.getD t 0 :=
    (List.getD_eq_getElem _ _ _).symm
  have h0_g : S.hNode[2 * S.nParEdge.getD t 0]'(by rw [hlN]; wr_omega) =
      S.hNode.getD (2 * S.nParEdge.getD t 0) 0 := (List.getD_eq_getElem _ _ _).symm
  have hD := hAd.descP; have hHN := hAd.hNodeP; have hHP := hAd.nParEdgeP
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_step; rw [hte_g] at *; try subst te
  sep_step; try subst h0
  sep_step; rw [h0_g] at *; try subst a
  sep_step
  · have ha' : S.hNode.getD (2 * S.nParEdge.getD t 0) 0 = t := by simpa using hcond
    have hr : 2 * S.nParEdge.getD t 0 + 1 = S.parHalf t := by
      unfold SBDState.parHalf; rw [ite_eq_left ha']
    sep_step
    sep_apply (sbdEdgeAssn_unfold L S).symm
    sep_apply (sbdNodeAssn_unfold L S).symm
    sep_apply (sbdAssn_unfold L S).symm
    sep_run
  · have ha' : S.hNode.getD (2 * S.nParEdge.getD t 0) 0 ≠ t := by simpa using hcond
    have hr : 2 * S.nParEdge.getD t 0 = S.parHalf t := by
      unfold SBDState.parHalf; rw [ite_eq_right ha']
    sep_apply (sbdEdgeAssn_unfold L S).symm
    sep_apply (sbdNodeAssn_unfold L S).symm
    sep_apply (sbdAssn_unfold L S).symm
    sep_run

/-! ## The test of a turn -/

/-- `1` if `t` is an active internal node with `ps[t] = 0`, and `0` otherwise. -/
wram_def upTest (sbdDescP, t, psP) {
  nActP := mem[sbdDescP + 2]
  nLeafP := mem[sbdDescP + 3]
  a := mem[nActP + t]
  l := mem[nLeafP + t]
  m := mem[psP + t]
  if a == 1 {
    if l == 0 {
      if m == 0 {
        return 1
      }
    }
  }
  return 0
}

/-- The input of `upTest`. -/
structure UpTestIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  ps : List ℕ
  t : ℕ

/-- The fact that `upTest` tests. -/
@[expose] def UpTestFact (S : SBDState) (ps : List ℕ) (t : ℕ) : Prop :=
  S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0 ∧ ps.getD t 0 = 0

instance (S : SBDState) (ps : List ℕ) (t : ℕ) : Decidable (UpTestFact S ps t) := by
  unfold UpTestFact; infer_instance

/-- `upTest` returns `1` if `t` is an active internal node with `ps[t] = 0`, and `0` otherwise. -/
@[expose] def upTestSpec (w : ℕ) : Spec UpTestIn where
  pre := fun x args => ⨆ (psP : ℕ), ⌜args = [x.L.descP, x.t, psP] ∧ x.S.Valid x.G ∧
      x.t < x.S.capN ∧ x.ps.length = x.S.capN ∧ x.L.AddrsOk x.S w ∧
      psP + x.S.capN < 2 ^ w⌝ * sbdAssn x.L x.S * Assn.list psP x.ps
  post := fun x args r => ⨆ (psP : ℕ), ⌜args = [x.L.descP, x.t, psP] ∧
      r = if UpTestFact x.S x.ps x.t then 1 else 0⌝ * sbdAssn x.L x.S * Assn.list psP x.ps

set_option maxHeartbeats 1600000 in
theorem upTest_meets {w : ℕ} {pr : Program} {f : ℕ} (hp : pr.procs[f]? = some upTest) :
    Meets w pr f ((upTestSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨G, L, S, ps, t⟩ with hV ht_lt hpsl hAd hpsW
  have hlA := hV.len_nActive; have hlL := hV.len_nIsLeaf
  have hD := hAd.descP; have hAP := hAd.nActiveP; have hLP := hAd.nIsLeafP
  have ha_g : S.nActive[t]'(by wr_omega) = S.nActive.getD t 0 := (List.getD_eq_getElem _ _ _).symm
  have hl_g : S.nIsLeaf[t]'(by wr_omega) = S.nIsLeaf.getD t 0 := (List.getD_eq_getElem _ _ _).symm
  have hm_g : ps[t]'(by wr_omega) = ps.getD t 0 := (List.getD_eq_getElem _ _ _).symm
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_step; rw [ha_g] at ha; subst ha
  sep_step; rw [hl_g] at hl; subst hl
  sep_step
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_step
  · have h1 : S.nActive.getD t 0 = 1 := by simpa using hcond
    sep_step
    · have h2 : S.nIsLeaf.getD t 0 = 0 := by simpa using hcond_1
      sep_step
      · have h3 : ps.getD t 0 = 0 := by
          rw [← hm_g]; simpa using hcond_2
        have hr : (1 : ℕ) = if UpTestFact S ps t then 1 else 0 := by
          rw [ite_eq_left (show UpTestFact S ps t from ⟨h1, h2, h3⟩)]
        sep_run
      · have h3 : ps.getD t 0 ≠ 0 := by
          rw [← hm_g]; simpa using hcond_2
        have hr : (0 : ℕ) = if UpTestFact S ps t then 1 else 0 := by
          rw [ite_eq_right (show ¬ UpTestFact S ps t from fun h => h3 h.2.2)]
        sep_run
    · have h2 : S.nIsLeaf.getD t 0 ≠ 0 := by simpa using hcond_1
      have hr : (0 : ℕ) = if UpTestFact S ps t then 1 else 0 := by
        rw [ite_eq_right (show ¬ UpTestFact S ps t from fun h => h2 h.2.1)]
      sep_run
  · have h1 : S.nActive.getD t 0 ≠ 1 := by simpa using hcond
    have hr : (0 : ℕ) = if UpTestFact S ps t then 1 else 0 := by
      rw [ite_eq_right (show ¬ UpTestFact S ps t from fun h => h1 h.1)]
    sep_run

/-! ## The step -/

/-- The facts of a turn of the loop: the invariant of the loop for the turn of `t = q[i]`, the
node `t` still to be done, the work areas, and the room in the store. -/
structure UpStepCtx (w : ℕ) (G : HGraph ℕ ℕ) (L : SBDLayout) (k s : ℕ) (S0 : SBDState)
    (q : List ℕ) (i : ℕ) (S : SBDState) (ps : List ℕ) (wd : UpWd) (wdP E M psP : ℕ) : Prop where
  inv : UpLoopInv G k s S0 q i S ps
  top : S0.IsTopOrder q
  todo : UpNeedsStep S0 S ps (q.getD i 0)
  k1 : 1 ≤ k
  ok : wd.Ok w k s wdP E
  capE : S.hg.capE = E
  caps : DwCaps w S M
  room : saBound k G + upRoom2 wd ≤ M
  addrs : L.AddrsOk S w
  psW : psP + S.capN < 2 ^ w

/-- The drop of the potential `upPsi` in the step of `t`: the size of the torso of `t` in
Case 1, and `0` in Case 2. -/
@[expose] def upCp (S : SBDState) (t : ℕ) (wd : UpWd) : ℕ :=
  if S.nDeg.getD (S.parNode t) 0 < wd.lim then S.nSize.getD t 0 else 0

/-- The words of the tank that the step of `t` uses: `0` in Case 1, and `tk` in Case 2. -/
@[expose] def upCt (S : SBDState) (t : ℕ) (wd : UpWd) : ℕ :=
  if S.nDeg.getD (S.parNode t) 0 < wd.lim then 0 else wd.tk

/-- The part of the time of a step that does not depend on the torso of `t`. -/
@[expose] def upCK (wd : UpWd) : ℕ := upC2Cost wd + 1400

/-- **One step of the loop.** -/
wram_def upStep (phP c1P c2P : ℕ) (sbdDescP, t, psP, wdP, tcP, o2P) {
  nDegP := mem[sbdDescP + 5]
  hNodeP := mem[sbdDescP + 12]
  ph := phP(sbdDescP, t)
  p := mem[hNodeP + ph]
  d := mem[nDegP + p]
  lim := mem[wdP + 8]
  if d < lim {
    z := c1P(sbdDescP, t, tcP, o2P)
  } else {
    z := c2P(sbdDescP, t, p, ph, psP, wdP)
  }
  return 0
}

/-- The input of `upStep`: that of `upCase2`, and the scratch list `tc` of Case 1. -/
structure UpStepIn where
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
  tc : List ℕ

/-- **One step of the loop of Main Lemma 4.4.** For the node `t = q[i]`, still to be done,
`upStep` takes a step of the loop (`UpStepOk`) whose drop of the potential is `upCp`, with at
most `upCp + upRoom2` new entries in each array of the store, and uses `upCt ≤ tk` words of the
tank. -/
@[expose] def upStepSpec (w : ℕ) : Spec UpStepIn where
  pre := fun x args => ⨆ (psP : ℕ) (wdP : ℕ) (tcP : ℕ) (o2P : ℕ) (c0 : ℕ) (c1 : ℕ),
    ⌜args = [x.L.descP, x.q.getD x.i 0, psP, wdP, tcP, o2P] ∧
      UpStepCtx w x.G x.L x.k x.s x.S0 x.q x.i x.S x.ps x.wd wdP x.E x.M psP ∧
      x.wd.tk ≤ x.R ∧ x.fr + x.R < 2 ^ w ∧ saBound x.k x.G ≤ x.tc.length ∧
      tcP + x.tc.length < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list psP x.ps * Assn.list wdP x.wd.desc * x.wd.areas x.E *
    (x.wd.frP ↦ x.fr) * Assn.tank x.fr x.R * Assn.list tcP x.tc * (o2P ↦ c0) * (o2P + 1 ↦ c1)
  post := fun x args r => ⨆ (psP : ℕ) (wdP : ℕ) (tcP : ℕ) (o2P : ℕ) (S' : SBDState)
      (ps' : List ℕ) (tc' : List ℕ) (b0 : ℕ) (b1 : ℕ),
    ⌜args = [x.L.descP, x.q.getD x.i 0, psP, wdP, tcP, o2P] ∧ r = 0 ∧
      UpStepOk x.G x.k x.s x.S0 x.q x.i x.S x.ps S' ps' (upCp x.S (x.q.getD x.i 0) x.wd) ∧
      DwRes x.L w x.S (upCp x.S (x.q.getD x.i 0) x.wd + upRoom2 x.wd) S' ∧
      ps'.length = x.ps.length ∧ tc'.length = x.tc.length ∧
      upCt x.S (x.q.getD x.i 0) x.wd ≤ x.wd.tk⌝ *
    sbdAssn x.L S' * Assn.list psP ps' * Assn.list wdP x.wd.desc * x.wd.areas x.E *
    (x.wd.frP ↦ x.fr + upCt x.S (x.q.getD x.i 0) x.wd) *
    Assn.tank (x.fr + upCt x.S (x.q.getD x.i 0) x.wd) (x.R - upCt x.S (x.q.getD x.i 0) x.wd) *
    Assn.list tcP tc' * (o2P ↦ b0) * (o2P + 1 ↦ b1)

set_option maxHeartbeats 8000000 in
theorem upStep_meets {w : ℕ} {pr : Program} {f phP c1P c2P : ℕ}
    (hp : pr.procs[f]? = some (upStep phP c1P c2P))
    (hph : Meets w pr phP ((upParHalfSpec w).withCost fun _ _ => 60))
    (hc1 : Meets w pr c1P ((upCase1Spec w).withCost fun x _ => 700 * x.S.nSize.getD x.t 0 + 1200))
    (hc2 : Meets w pr c2P ((upCase2Spec w).withCost fun x _ => upC2Cost x.wd)) :
    Meets w pr f ((upStepSpec w).withCost fun x _ =>
      700 * upCp x.S (x.q.getD x.i 0) x.wd + upCK x.wd) := by
  sep_enter ⟨G, L, k, s, S0, q, i, S, ps, wd, E, M, fr, R, tc⟩ with hC htk hfrW htcl htcW ho2W
  obtain ⟨hJ, hq, ⟨ht_lt, ht_act, ht_int, htP⟩, hk1, hOk, hE, hcap, hroom, hAd, hpsW⟩ := hC
  subst hE
  have hVA := hJ.va
  have hV := hVA.1
  wr_set t := q.getD i 0 with ht_def
  let tN : S.ActiveNode := ⟨t, ht_lt, ht_act⟩
  have ht2 : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN ht_int
  have htr : t ≠ S.root := fun h => htP (h ▸ hJ.inv.root)
  have hpP : S.parNode t ∈ upP S0 S ps := hJ.par_mem hq ht_def.symm ht2 htP
  obtain ⟨hp_lt, hp_act⟩ := hJ.inv.act _ hpP
  let pN : S.ActiveNode := ⟨S.parNode t, hp_lt, hp_act⟩
  have hpd : 2 ≤ S.activeTree.degree pN := hJ.inv.int pN hpP
  have hp_int : S.nIsLeaf.getD (S.parNode t) 0 = 0 := (hV.two_le_degree_iff pN).mp hpd
  have hphn : S.hNode.getD (S.parHalf t) 0 = S.parNode t := (hV.parHalf_spec tN htr).1
  have hact : S.isActiveH (S.parHalf t) := (hV.parHalf_spec tN htr).2.2
  have hlN := hV.len_hNode
  have hph_lt : S.parHalf t < S.hNode.length := by
    rw [hlN]
    unfold SBDState.isActiveH SBDState.isActiveTE at hact
    obtain ⟨⟨-, h1, -⟩, h2⟩ := hact
    have := hV.teNext_le
    wr_omega
  have hp_g : S.hNode[S.parHalf t]'hph_lt = S.parNode t := by
    rw [← hphn]; exact (List.getD_eq_getElem _ _ _).symm
  have hd_g : S.nDeg[S.parNode t]'(by rw [hV.len_nDeg]; exact hp_lt) =
      S.nDeg.getD (S.parNode t) 0 := (List.getD_eq_getElem _ _ _).symm
  have hadh := hJ.inv.adh
  have hns : S.nSize.getD t 0 ≤ saBound k G := hVA.nSize_le ht_lt ht_act ht_int hadh
  have hnsp : S.nSize.getD (S.parNode t) 0 ≤ saBound k G :=
    hVA.nSize_le hp_lt hp_act hp_int hadh
  have hnd : S.nDeg.getD t 0 ≤ S.nSize.getD t 0 := SBDState.nDeg_le_nSize hV tN ht_int
  have hvdeg : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + S.nDeg.getD t 0 < 2 ^ w :=
    fun lv hlv => by
      have := vDeg_le_capI' hV.hg_valid hlv
      have := hcap.wI
      wr_omega
  have hcN := hcap.nCap; have hcTE := hcap.teCap; have hcA := hcap.aCap; have hcV := hcap.vCap
  have hcE := hcap.eCap; have hcI := hcap.iCap; have hwN := hcap.wN; have hwTE := hcap.wTE
  have hwA := hcap.wA; have hwV := hcap.wV; have hwNum := hcap.wNum; have hwTot := hcap.wTot
  have hwI := hcap.wI; have hwM := hcap.wM
  unfold upRoom2 at hroom
  have hwdW := hOk.wdW
  have hD := hAd.descP; have hHN := hAd.hNodeP; have hDP := hAd.nDegP
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_step from (⟨G, L, S, t⟩ : UpPhIn)
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  have hpdl : S.parNode t < S.nDeg.length := by rw [hV.len_nDeg]; exact hp_lt
  sep_step; obtain rfl : p = S.parNode t := by rw [‹p = _›]; exact hp_g
  sep_step; obtain rfl : d = S.nDeg.getD (S.parNode t) 0 := by rw [‹d = _›]; exact hd_g
  sep_apply (sbdEdgeAssn_unfold L S).symm
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_apply (wd.desc_eq wdP)
  sep_step
  sep_apply (wd.desc_eq wdP).symm
  sep_step
  · -- Case 1: `torso(p)` has at most `2^{2k} + 1` hyperedges.
    have hlt : S.nDeg.getD (S.parNode t) 0 < wd.lim := by simpa using hcond
    have hcp : upCp S t wd = S.nSize.getD t 0 := by unfold upCp; rw [ite_eq_left hlt]
    have hct : upCt S t wd = 0 := by unfold upCt; rw [ite_eq_left hlt]
    sep_step from (⟨G, L, S, t, tc⟩ : UpC1In)
    have hCS : IsContractedState S S' (S.nParEdge.getD t 0) t (S.parNode t) := by assumption
    have hVA' : S'.ValidAdh G := by assumption
    have hEc : (hJ.va.1.toSBD.torso pN).edges.card ≤ 2 ^ (2 * k) + 1 := by
      have h1 : (hJ.va.1.toSBD.torso pN).edges.card = S.nDeg.getD (S.parNode t) 0 := by
        rw [show S.nDeg.getD (S.parNode t) 0 = S.activeTree.degree pN from
          sbd_node_deg_eq hV pN]
        change (S.activeTree.neighborFinset pN).card = _
        rw [SimpleGraph.card_neighborFinset_eq_degree]
      have h2 := hOk.lim_eq
      wr_omega
    have hok := hJ.contract_ok hq (tN := tN) (pN := pN) ht_def.symm ht2 htP rfl hEc rfl hCS hVA'
    have hok' : UpStepOk G k s S0 q i S ps S' ps (upCp S t wd) := by rw [hcp]; exact hok
    have hRes : DwRes L w S (upCp S t wd + upRoom2 wd) S' := by
      rw [hcp]; unfold upRoom2
      have := hCS.nodeNext_eq; have := hCS.teNext_eq; have := hCS.adhNext_eq
      exact ⟨‹L.AddrsOk S' w›, hCS.capTE_eq, hCS.capA_eq, ‹_›, ‹_›, ‹_›, by wr_omega, by wr_omega,
        by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hCS.capN_eq⟩
    have hct' : upCt S t wd ≤ wd.tk := by wr_omega
    have hct0 : upCt S (q.getD i 0) wd = 0 := hct
    sep_run
    unfold upCK; wr_omega
  · -- Case 2: `torso(p)` has at least `2^{2k} + 2` hyperedges.
    have hge : wd.lim ≤ S.nDeg.getD (S.parNode t) 0 := by simpa using hcond
    have hlt : ¬ S.nDeg.getD (S.parNode t) 0 < wd.lim := by wr_omega
    have hcp : upCp S t wd = 0 := by unfold upCp; rw [ite_eq_right hlt]
    have hct : upCt S t wd = wd.tk := by unfold upCt; rw [ite_eq_right hlt]
    have hC2 : UpC2Ctx w G L k s S0 q i S ps wd wdP S.hg.capE M psP :=
      ⟨hJ, hq, ⟨ht_lt, ht_act, ht_int, htP⟩, hge, hk1, hOk, rfl, hcap, hroom, hAd, hpsW⟩
    sep_step from (⟨G, L, k, s, S0, q, i, S, ps, wd, S.hg.capE, M, fr, R⟩ : UpC2In)
    have hok : UpStepOk G k s S0 q i S ps S' ps' 0 := by assumption
    have hok' : UpStepOk G k s S0 q i S ps S' ps' (upCp S t wd) := by rw [hcp]; exact hok
    have hRes0 : DwRes L w S (upRoom2 wd) S' := by assumption
    have hRes : DwRes L w S (upCp S t wd + upRoom2 wd) S' := by rw [hcp, Nat.zero_add]; exact hRes0
    have hct' : upCt S t wd ≤ wd.tk := by wr_omega
    have hct0 : upCt S (q.getD i 0) wd = wd.tk := hct
    sep_run
    unfold upCK; wr_omega

end MinorDecomp
