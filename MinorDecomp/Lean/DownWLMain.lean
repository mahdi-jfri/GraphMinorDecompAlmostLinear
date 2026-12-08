module

public import MinorDecomp.Lean.DownWLLoop
public import MinorDecomp.Lean.SmallAdhesionBfs
import MinorDecomp.Lean.SmallAdhesionCost
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 9.9 as a program

**Korhonen, Lemma 9.9** (`lem:downwlalgfinallem`):

> There is an algorithm that, given a rooted superbranch decomposition `𝒯` of a hypergraph `G`
> and an integer `k ≥ 1` so that the multiplicity of each torso of `𝒯` is at most `3`, `𝒯` is
> downwards semi-internally connected, `𝒯` is `(2k, k)`-unbreakable, and `adhsize(𝒯) ≤ 2k`, in
> time `2^{O(k)} · ‖𝒯‖` outputs a rooted superbranch decomposition `𝒯'` of `G` so that `𝒯'` is
> downwards well-linked, `𝒯'` is `(2^{O(k)}, k)`-unbreakable, and `adhsize(𝒯') ≤ 2k`.

`dwMain_meets_gen` unifies Lemma 9.9 (`dwMain_meets`) and Lemma 9.2 (`scMain_meets`), keeping the
scratch work areas folded in `DwScr.assn`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Finset

namespace MinorDecomp

open DownWL

namespace SBDState

/-! ## The total budget -/

/-- The budget of a turn grows by the same amount at each step of its size. -/
lemma dwStepCost_succ (k s : ℕ) :
    dwStepCost k (s + 1) + dwStepCost k 0 = dwStepCost k s + dwStepCost k 1 := by
  unfold dwStepCost dwSplitCost pwPartCost pwTestCost pwWlBound pwBlk dwE
  ring

/-- The budget of a turn of size `s` is at most `dwStepCost k 0 + s · dwStepCost k 1`. -/
lemma dwStepCost_le (k s : ℕ) : dwStepCost k s ≤ dwStepCost k 0 + s * dwStepCost k 1 := by
  have h : dwStepCost k s + s * dwStepCost k 0 = dwStepCost k 0 + s * dwStepCost k 1 := by
    induction s with
    | zero => simp
    | succ s ih =>
      have := dwStepCost_succ k s
      rw [add_mul, add_mul, one_mul]
      wr_linarith
  generalize s * dwStepCost k 0 = a at h
  generalize s * dwStepCost k 1 = c at h ⊢
  wr_omega

/-- The total budget of Lemma 9.9: `dwStepCost k 0` for each of the at most `2 |E(G)|` nodes, and
`dwStepCost k 1` for each unit of the torso sizes, which sum to at most `3 (2k + 1) |E(G)|`. Both
`dwStepCost k 0` and `dwStepCost k 1` are `2^{O(k)}`. -/
def dwTotal (k : ℕ) (G : HGraph ℕ ℕ) : ℕ :=
  (2 * dwStepCost k 0 + 3 * (2 * k + 1) * dwStepCost k 1) * G.edges.card

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The budgets of a top-down order are the budgets of all the nodes. -/
private lemma IsTopOrder.dwSum_eq {k : ℕ} {q : List ℕ} (h : S.IsTopOrder q) :
    dwSum S k q = ∑ t ∈ S.activeSet, dwStepCost k (saF S t) := by
  unfold dwSum
  have hq : q.toFinset = S.activeSet := by
    ext t
    rw [List.mem_toFinset, h.mem_iff, mem_activeSet]
  rw [← hq, List.sum_toFinset _ h.nodup]

/-- **The potential is `2^{O(k)} · |E(G)|`.** -/
theorem dwSum_le_dwTotal {k : ℕ} {q : List ℕ} (hVA : S.ValidAdh G)
    (hadh : hVA.1.toSBD.adhSize ≤ 2 * k) (h : S.IsTopOrder q) : dwSum S k q ≤ dwTotal k G := by
  rw [h.dwSum_eq]
  have hc := hVA.1.card_active_le
  have hs : ∑ t ∈ S.activeSet, saF S t ≤ 3 * (2 * k + 1) * G.edges.card :=
    hVA.sum_saF_le.trans (by gcongr)
  calc ∑ t ∈ S.activeSet, dwStepCost k (saF S t)
      ≤ ∑ t ∈ S.activeSet, (dwStepCost k 0 + saF S t * dwStepCost k 1) :=
        sum_le_sum fun t _ => dwStepCost_le k _
    _ = S.activeSet.card * dwStepCost k 0 + (∑ t ∈ S.activeSet, saF S t) * dwStepCost k 1 := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_mul]
    _ ≤ (2 * G.edges.card) * dwStepCost k 0 +
          (3 * (2 * k + 1) * G.edges.card) * dwStepCost k 1 := by gcongr
    _ = dwTotal k G := by unfold dwTotal; ring

/-! ## The hypotheses and the room -/

/-- The hypotheses of Lemma 9.9 on the store `S₀`: `DwPre` without the order of the nodes. -/
structure DwHyp (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) : Prop where
  k_pos : 1 ≤ k
  va : S0.ValidAdh G
  adh : ∀ hV : S0.Valid G, hV.toSBD.adhSize ≤ 2 * k
  root_int : S0.nIsLeaf.getD S0.root 0 = 0
  mult : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → S0.nIsLeaf.getD x 0 = 0 →
    multOf G S0 x ≤ 3
  unbr : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → S0.nIsLeaf.getD x 0 = 0 →
    G.IsUnbreakableSet (2 * k) k (bagOf G S0 x)
  sic : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → x ≠ S0.root →
    G.IsSemiInternallyConnected (downSide G S0 x)

lemma DwHyp.pre {k : ℕ} {S0 : SBDState} {q : List ℕ} (h : DwHyp G k S0) (hq : S0.IsTopOrder q) :
    DwPre G k S0 q :=
  ⟨h.k_pos, h.va, h.adh, h.root_int, hq, h.mult, h.unbr, h.sic⟩

/-- The room in the arrays of the store and in the word size for `M` new entries. -/
structure DwCaps (w : ℕ) (S0 : SBDState) (M : ℕ) : Prop where
  nCap : S0.nodeNext + M ≤ S0.capN
  teCap : S0.teNext + M ≤ S0.capTE
  aCap : S0.adhNext + M ≤ S0.capA
  vCap : S0.vNext + M ≤ S0.hg.capV
  eCap : S0.hg.edgeNext + M ≤ S0.hg.capE
  iCap : S0.hg.incNext + M ≤ S0.hg.capI
  wN : S0.capN + 1 < 2 ^ w
  wTE : 2 * S0.capTE + 1 < 2 ^ w
  wA : S0.capA + 1 < 2 ^ w
  wV : S0.hg.capV + 1 < 2 ^ w
  wNum : S0.hg.numEdges + M + 4 < 2 ^ w
  wTot : S0.hg.totalInc + M < 2 ^ w
  wI : S0.hg.capI + 3 * M + 3 < 2 ^ w
  wM : 3 * M + 30 < 2 ^ w

lemma DwCaps.ctx {w k M : ℕ} {S0 : SBDState} {q : List ℕ} (h : DwCaps w S0 M)
    (hs : dwSum S0 k q ≤ M) : DwCtx w k S0 q M :=
  ⟨hs, h.nCap, h.teCap, h.aCap, h.vCap, h.eCap, h.iCap, h.wN, h.wTE, h.wA, h.wV, h.wNum, h.wTot,
    h.wI, h.wM⟩

end SBDState

/-! ## The program -/

/-- **Lemma 9.9.** List the nodes from the root down, then run the turns from the last node up. -/
wram_def dwMain (bfsP loopP : ℕ)
    (sbdDescP, qP, psP, bufP, kk, nb, hpP, aP, fP, tP, stP, outP, hP,
     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  hdrP := mem[sbdDescP]
  nParEdgeP := mem[sbdDescP + 7]
  nEdgeHeadP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  root := mem[hdrP + 4]
  n := bfsP(nParEdgeP, nEdgeHeadP, hNodeP, hOppP, hEdgeP, hNextP, root, qP)
  z := loopP(sbdDescP, qP, n, psP, bufP, kk, nb, hpP, aP, fP, tP, stP, outP, hP,
    nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
  return 0
}

namespace SBDState

/-- The input of `dwMain`: the store `S`, the tank at `b` of `R` words, a buffer `q0` for the
order of the nodes, and the scratch work areas `dw` (with size parameter `dw.M`). -/
structure DwMainIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S : SBDState
  b : ℕ
  R : ℕ
  q0 : List ℕ
  dw : DwScr

/-- Generic main specification shared by Lemma 9.9 (`dwMainSpec`) and Lemma 9.2 (`scMainSpec`). -/
def dwMainSpecGen (w : ℕ)
    (Hyp Out : HGraph ℕ ℕ → ℕ → SBDState → Prop) : Spec DwMainIn where
  pre := fun x args =>
    ⨆ (qP : ℕ) (psP : ℕ) (hpP : ℕ),
      ⌜args = [x.L.descP, qP, psP, x.dw.bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP,
          x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP, x.dw.nodeOutP, x.dw.vOutP,
          x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP, x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] ∧
        Hyp x.G x.k x.S ∧ DwCaps w x.S x.dw.M ∧ dwTotal x.k x.G ≤ x.dw.M ∧ x.L.AddrsOk x.S w ∧
        x.dw.M ≤ x.R ∧ x.b + x.R < 2 ^ w ∧ x.q0.length = x.S.capN ∧
        qP + x.S.capN < 2 ^ w ∧ psP + x.S.capN < 2 ^ w ∧ hpP < 2 ^ w ∧ x.dw.Ok w⌝ *
      sbdAssn x.L x.S * Assn.list qP x.q0 * Assn.list psP (List.replicate x.S.capN 0) *
      (hpP ↦ x.b) * Assn.tank x.b x.R * x.dw.assn
  post := fun x args r =>
    ⨆ (qP : ℕ) (psP : ℕ) (hpP : ℕ) (S' : SBDState) (q : List ℕ) (ps' : List ℕ)
      (b' : ℕ) (R' : ℕ),
      ⌜args = [x.L.descP, qP, psP, x.dw.bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP,
          x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP, x.dw.nodeOutP, x.dw.vOutP,
          x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP, x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] ∧
        r = 0 ∧ Out x.G x.k S' ∧ DwRes x.L w x.S x.dw.M S' ∧ b' + R' < 2 ^ w ∧
        q.length = x.S.capN ∧ ps'.length = x.S.capN⌝ *
      sbdAssn x.L S' * Assn.list qP q * Assn.list psP ps' *
      (hpP ↦ b') * Assn.tank b' R' * x.dw.assn

/-- **Lemma 9.9.** -/
abbrev dwMainSpec (w : ℕ) : Spec DwMainIn :=
  dwMainSpecGen w DwHyp DwOut

theorem dwMain_meets_gen {w : ℕ} {p : Program} {f bfsP loopP : ℕ}
    {Hyp Out : HGraph ℕ ℕ → ℕ → SBDState → Prop}
    {Pre : HGraph ℕ ℕ → ℕ → SBDState → List ℕ → Prop}
    (hp : p.procs[f]? = some (dwMain bfsP loopP))
    (hbfs : Meets w p bfsP ((saBfsSpec w).withCost fun x _ => 100 * bfsWork x.2.2.1 [] + 60))
    (hloop : Meets w p loopP ((dwLoopSpecGen w Pre Out).withCost fun x _ =>
      dwSum x.S0 x.k x.q + 100 * x.q.length + 30))
    (hHyp_va : ∀ {G k S}, Hyp G k S → S.ValidAdh G)
    (hHyp_adh : ∀ {G k S}, Hyp G k S → ∀ hV : S.Valid G, hV.toSBD.adhSize ≤ 2 * k)
    (hHyp_pre : ∀ {G k S q}, Hyp G k S → S.IsTopOrder q → Pre G k S q) :
    Meets w p f ((dwMainSpecGen w Hyp Out).withCost fun x _ =>
      dwTotal x.k x.G + 800 * x.G.edges.card + 200) := by
  sep_enter ⟨G, L, k, S, b, R, q0, dw⟩ with hH hcap hMT hAd hMR hbR hq0 hqP hpsP hhpP hdwOk
  have hVA := hHyp_va hH
  have hV : S.Valid G := hVA.1
  have hD := hAd.descP; have hH' := hAd.hdrP
  have hbw := hV.bfsWork_le
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (bfsAssn_unfold L S).symm
  sep_step from (G, L, S, q0)
  have hqlen : q.length = S.capN := by assumption
  have hnc : n ≤ S.capN := by assumption
  have htop : S.IsTopOrder (q.take n) := by assumption
  have hnE := htop.n_eq (by wr_omega)
  have hcard := hV.card_active_le
  have hsum := dwSum_le_dwTotal hVA (hHyp_adh hH hV) htop
  have hP := hHyp_pre hH htop
  have hC : DwCtx w k S (q.take n) dw.M := hcap.ctx (by wr_omega)
  have htl : (q.take n).length = n := by rw [List.length_take]; wr_omega
  have hqP1 : qP + (q.take n).length < 2 ^ w := by rw [htl]; wr_omega
  sep_apply (bfsAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S).symm
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_apply (list_split qP (xs := q) (h := n) (by wr_omega))
  sep_step from (⟨G, L, k, S, q.take n, b, R, dw⟩ : DwLoopIn)
  have hRes2 : DwRes L w S dw.M S' :=
    (‹DwRes L w S (dwSum S k (List.take n q)) S'›).mono (by wr_omega)
  sep_apply (list_join qP (xs := q.take n) (ys := q.drop n) htl)
  sep_run

theorem dwMain_meets {w : ℕ} {p : Program} {f bfsP loopP : ℕ}
    (hp : p.procs[f]? = some (dwMain bfsP loopP))
    (hbfs : Meets w p bfsP ((saBfsSpec w).withCost fun x _ => 100 * bfsWork x.2.2.1 [] + 60))
    (hloop : Meets w p loopP ((dwLoopSpec w).withCost fun x _ =>
      dwSum x.S0 x.k x.q + 100 * x.q.length + 30)) :
    Meets w p f ((dwMainSpec w).withCost fun x _ =>
      dwTotal x.k x.G + 800 * x.G.edges.card + 200) :=
  dwMain_meets_gen hp hbfs hloop (fun h => h.va) (fun h => h.adh) (fun h hq => h.pre hq)

end SBDState

end MinorDecomp
