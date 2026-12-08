module

public import MinorDecomp.Lean.UpWLRun
public import MinorDecomp.Lean.DownWLRoot
public import MinorDecomp.Lean.SmallAdhesionMain
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.4 as a program

Main Lemma 4.4 takes a superbranch decomposition that is
downwards well-linked, `(s, k)`-unbreakable and of adhesion size at most `2k`, and makes it
mixed-`k`-well-linked, with at most one side that is not well-linked toward each node, and
`(s', k)`-unbreakable with `s' = upBound s k = s + 2k (2^{2k} + 1)`.

The program `upMain`:

1. moves the root to its neighbor if the root is a leaf (`dwRoot`), so that the root is
   internal, as the loop starts with `P = {root}`;
2. lists the nodes from the root down (`saBfs`);
3. marks the root in `ps`, and runs the loop (`upLoop`).

The pre is `UpPre`, the input of Main Lemma 4.4 in the form of `ML44Pre`.
The post is `UpOutAt` with `s' = upBound s k`, which gives the form `MixedOut`
(`UpOutAt.mixedOut`). The cost is `upMainCost`, which is `C (|E(G)| + 1)` for a number
`C = upMainConst` that depends on `k` and `s` only (`upMainCost_le`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState DownWL HGraph

variable {G : HGraph ℕ ℕ}

/-! ## The input and the root -/

/-- **The input of Main Lemma 4.4**: the decomposition stored in `S`
has adhesion size at most `2k`, the side `ℒ(t⃗p)` of each node `t` other than the root toward
its parent `p` is well-linked, and the decomposition is `(s, k)`-unbreakable. -/
@[expose] def UpPre (G : HGraph ℕ ℕ) (k s : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G, hVA.1.toSBD.adhSize ≤ 2 * k ∧
    (∀ u : S.ActiveNode, u.1 ≠ S.root → G.IsWellLinked (downSide G S u.1)) ∧
    hVA.1.toSBD.IsUnbreakable s k

/-- The store after `dwRoot`: the same store if the root is internal, and the root moved to its
neighbor if the root is a leaf. -/
@[expose] def rootFix (S : SBDState) : SBDState :=
  if S.nIsLeaf.getD S.root 0 = 0 then S else S.reroot S.rootNbr

/-- Moving the root uses no new entries. -/
lemma rootFix_res {L : SBDLayout} {w : ℕ} {S : SBDState} (hA : L.AddrsOk S w) :
    DwRes L w S 0 (rootFix S) := by
  unfold rootFix
  split_ifs
  · exact DwRes.init hA
  · exact DwRes.reroot hA _

/-- **The input after the root is moved.** If the root is a leaf, it moves to its neighbor `p`.
The decomposition stays the same. The node `p` becomes the root, and the side of
the old root toward `p` is one hyperedge, so it is well-linked. The other nodes keep their parent
and their side. -/
theorem UpPre.rooted {k s : ℕ} {S : SBDState} (h : UpPre G k s S) (h3 : 3 ≤ G.edges.card) :
    UpPre G k s (MinorDecomp.rootFix S) ∧
      (MinorDecomp.rootFix S).nIsLeaf.getD (MinorDecomp.rootFix S).root 0 = 0 := by
  obtain ⟨hVA, hadh, hwl, hunbr⟩ := h
  have hV := hVA.1
  unfold MinorDecomp.rootFix
  split_ifs with hr
  · exact ⟨⟨hVA, hadh, hwl, hunbr⟩, hr⟩
  · have hrc : S.root < S.capN := lt_of_lt_of_le hV.root_lt hV.nodeNext_le
    have hrl : S.nIsLeaf.getD S.root 0 = 1 := by
      rcases (hV.leaf_flag ⟨S.root, hrc, hV.root_active⟩).2 with h0 | h1
      · exact absurd h0 hr
      · exact h1
    have hint := hV.exists_internal h3
    have hVA1 := hVA.reroot hrl hint
    obtain ⟨hpN, hpa, hpl, -⟩ := hV.rootNbr_spec hrl hint
    refine ⟨⟨hVA1, hadh, fun u hu => ?_, hunbr⟩, hpl⟩
    by_cases hu0 : u.1 = S.root
    · refine downSide_leaf_wl hVA1.1 u hu ?_
      show S.nIsLeaf.getD u.1 0 ≠ 0
      rw [hu0, hrl]
      wr_omega
    · have hu1 : u.1 ≠ S.rootNbr := hu
      have hpar : (S.reroot S.rootNbr).parNode u.1 = S.parNode u.1 := by
        unfold SBDState.parNode
        have e : (S.reroot S.rootNbr).nParEdge.getD u.1 0 = S.nParEdge.getD u.1 0 := by
          show ((S.nParEdge.set S.rootNbr 0).set S.root (S.nParEdge.getD S.rootNbr 0)).getD u.1 0 =
            S.nParEdge.getD u.1 0
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hu0),
            List.getElem?_set_ne (Ne.symm hu1), ← List.getD_eq_getElem?_getD]
        rw [e]
        rfl
      obtain ⟨pN, hpN', -⟩ := hV.parNode_spec ⟨u.1, u.2.1, u.2.2⟩ hu0
      have hpN'' : pN.1 = S.parNode u.1 := hpN'
      have hpa : S.parNode u.1 < S.capN ∧ S.nActive.getD (S.parNode u.1) 0 = 1 := by
        rw [← hpN'']; exact pN.2
      have h1 : downSide G (S.reroot S.rootNbr) u.1 =
          hVA1.1.toSBD.edgeSide u ⟨S.parNode u.1, hpa⟩ := by
        rw [downSide_def, hpar]; exact sideOf_eq hVA1.1 u ⟨S.parNode u.1, hpa⟩
      have h2 : downSide G S u.1 = hV.toSBD.edgeSide ⟨u.1, u.2.1, u.2.2⟩ ⟨S.parNode u.1, hpa⟩ := by
        rw [downSide_def]; exact sideOf_eq hV ⟨u.1, u.2.1, u.2.2⟩ ⟨S.parNode u.1, hpa⟩
      have h3 : G.IsWellLinked (downSide G S u.1) := hwl ⟨u.1, u.2.1, u.2.2⟩ hu0
      rw [h2] at h3
      rw [h1]
      exact h3

/-- The input of `dwRoot` for Main Lemma 4.4. -/
structure UpRtIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState

/-- **The root.** `dwRoot` moves a leaf root to its neighbor (`rootFix`). -/
@[expose] def dwRootUpSpec (w : ℕ) : Spec UpRtIn where
  pre := fun x args =>
    ⌜args = [x.L.descP] ∧ x.S.Valid x.G ∧ 3 ≤ x.G.edges.card ∧ x.L.AddrsOk x.S w⌝ *
      sbdAssn x.L x.S
  post := fun x args _ => ⨆ (S' : SBDState),
    ⌜args = [x.L.descP] ∧ S' = rootFix x.S⌝ * sbdAssn x.L S'

set_option maxHeartbeats 1600000 in
theorem dwRoot_meets_up {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some dwRoot) :
    Meets w p f ((dwRootUpSpec w).withCost fun _ _ => 150) := by
  sep_enter ⟨G, L, S⟩ with hV h3 hAd
  have hD := hAd.descP; have hH := hAd.hdrP
  have hrc : S.root < S.capN := lt_of_lt_of_le hV.root_lt hV.nodeNext_le
  have hrl : S.root < S.nIsLeaf.length := by rw [hV.len_nIsLeaf]; exact hrc
  have hlg : S.nIsLeaf[S.root]'hrl = S.nIsLeaf.getD S.root 0 :=
    (List.getD_eq_getElem _ _ _).symm
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbdNodeAssn_unfold L S)
  sep_step; rw [hlg] at *; subst lf
  sep_step; sep_step; sep_step; sep_step
  sep_step
  · -- The root is internal: nothing changes.
    have hroot : S.nIsLeaf.getD S.root 0 = 0 := by assumption
    have hfix : S = rootFix S := by unfold rootFix; rw [ite_eq_left hroot]
    sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
    sep_apply (sbd_list_23_eq L).symm
    sep_apply (sbdNodeAssn_unfold L S).symm
    sep_apply (sbdAssn_unfold L S).symm
    sep_run
  · -- The root is a leaf: move it to its neighbor.
    have h0 : S.nIsLeaf.getD S.root 0 ≠ 0 := by assumption
    have hrl1 : S.nIsLeaf.getD S.root 0 = 1 := by
      rcases (hV.leaf_flag ⟨S.root, hrc, hV.root_active⟩).2 with h | h
      · exact absurd h h0
      · exact h
    have hint := hV.exists_internal h3
    have hlf : isLeafNode S S.root := ⟨hV.root_lt, hV.root_active, hrl1⟩
    obtain ⟨hL1, hL2, hV1, hV2, -, -, -, -, hpN, -, -, -, -⟩ := leaf_opp_internal hV hint hlf
    have hTE := hV.teNext_le
    have hpc : S.rootNbr < S.capN := lt_of_lt_of_le hpN hV.nodeNext_le
    have hrh : S.root < S.nEdgeHead.length := by rw [hV.len_nEdgeHead]; exact hrc
    have hhg : S.nEdgeHead[S.root]'hrh = S.nEdgeHead.getD S.root 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hho : S.nEdgeHead.getD S.root 0 < S.hOpp.length := by rw [hV.len_hOpp]; wr_omega
    have hog : S.hOpp[S.nEdgeHead.getD S.root 0]'hho =
        S.hOpp.getD (S.nEdgeHead.getD S.root 0) 0 := (List.getD_eq_getElem _ _ _).symm
    have hon : S.hOpp.getD (S.nEdgeHead.getD S.root 0) 0 < S.hNode.length := by
      rw [hV.len_hNode]; wr_omega
    have hng : S.hNode[S.hOpp.getD (S.nEdgeHead.getD S.root 0) 0]'hon = S.rootNbr :=
      (List.getD_eq_getElem _ _ _).symm
    have hpp : S.rootNbr < S.nParEdge.length := by rw [hV.len_nParEdge]; exact hpc
    have hpg : S.nParEdge[S.rootNbr]'hpp = S.nParEdge.getD S.rootNbr 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hA_nP : L.nParEdgeP + S.nParEdge.length < 2 ^ w := by
      rw [hV.len_nParEdge]; exact hAd.nParEdgeP
    have hrp' : S.root < S.nParEdge.length := by rw [hV.len_nParEdge]; exact hrc
    sep_step
    sep_step; rw [hhg] at hhe; subst hhe
    sep_apply (sbdEdgeAssn_unfold L S)
    sep_step
    sep_step; rw [hog] at hop; subst hop
    sep_step
    sep_step; rw [hng] at hnb; subst hnb
    sep_step
    sep_step; rw [hpg] at hpe; subst hpe
    sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step
    wr_set S1 : SBDState := S.reroot S.rootNbr with hS1
    have hfix : S1 = rootFix S := by unfold rootFix; rw [ite_eq_right h0]
    sep_apply (sbdEdgeAssn_unfold L S).symm
    rw [show sbdEdgeAssn L S = sbdEdgeAssn L S1 from rfl,
      show sbdAdhAssn L S = sbdAdhAssn L S1 from rfl,
      show sbdArenaAssn L S = sbdArenaAssn L S1 from rfl]
    sep_apply (sbdNodeAssn_unfold L S1).symm
    sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.rootNbr).symm
    rw [show [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.rootNbr] =
      [S1.nodeNext, S1.teNext, S1.adhNext, S1.vNext, S1.root] from rfl]
    sep_apply (sbd_list_23_eq L).symm
    sep_apply (sbdAssn_unfold L S1).symm
    clear_value S1
    rw [← hfix]
    sep_entail

/-! ## The program and its spec -/

/-- The room that Main Lemma 4.4 needs in the store: the room potential at the start, at most
`(upRoom2 + 1) 4|E(G)| + saBound`, and the room of one step. -/
@[expose] def upRoomAll (k : ℕ) (G : HGraph ℕ ℕ) (wd : UpWd) : ℕ :=
  (upRoom2 wd + 1) * (4 * G.edges.card) + 2 * saBound k G + upRoom2 wd

/-- The time of Main Lemma 4.4: the time potential at the start, at most
`(upCK + 100) 4|E(G)| + 700 saBound`, the search from the root and the skips of the loop. -/
@[expose] def upMainCost (k : ℕ) (G : HGraph ℕ ℕ) (wd : UpWd) : ℕ :=
  (upCK wd + 100) * (4 * G.edges.card) + 700 * saBound k G + 800 * G.edges.card + 400

/-- **Main Lemma 4.4.** -/
wram_def upMain (rootP bfsP loopP : ℕ) (sbdDescP, qP, psP, wdP, tcP, o2P) {
  z := rootP(sbdDescP)
  hdrP := mem[sbdDescP]
  nParEdgeP := mem[sbdDescP + 7]
  nEdgeHeadP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  root := mem[hdrP + 4]
  n := bfsP(nParEdgeP, nEdgeHeadP, hNodeP, hOppP, hEdgeP, hNextP, root, qP)
  mem[psP + root] := 1
  z := loopP(sbdDescP, qP, n, psP, wdP, tcP, o2P)
  return 0
}

/-- The input of `upMain`: the store `S`, the parameters `k` and `s`, a buffer `q0` for the
order of the nodes, the work areas `wd`, the room `M`, the tank at `fr` of `R` words, and the
scratch list `tc` of Case 1. -/
structure UpMainIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  s : ℕ
  S : SBDState
  q0 : List ℕ
  wd : UpWd
  M : ℕ
  fr : ℕ
  R : ℕ
  tc : List ℕ

/-- **Main Lemma 4.4**. From a store with the input `UpPre` of
Main Lemma 4.4, `upMain` reaches a store with the output `UpOutAt` with `s' = upBound s k`, in
the same arrays, with at most `upRoomAll` new entries in each. It needs the work areas of
`UpWd`, a zero array `ps` of `capN` words, a tank of `tk (4|E(G)| + 1)` words, and a scratch list
of `saBound` words. -/
@[expose] def upMainSpec (w : ℕ) : Spec UpMainIn where
  pre := fun x args => ⨆ (qP : ℕ) (psP : ℕ) (wdP : ℕ) (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, qP, psP, wdP, tcP, o2P] ∧ 1 ≤ x.k ∧ 3 ≤ x.G.edges.card ∧
      UpPre x.G x.k x.s x.S ∧ x.L.AddrsOk x.S w ∧ x.wd.Ok w x.k x.s wdP x.S.hg.capE ∧
      DwCaps w x.S x.M ∧ upRoomAll x.k x.G x.wd ≤ x.M ∧
      x.wd.tk * (4 * x.G.edges.card + 1) ≤ x.R ∧ x.fr + x.R < 2 ^ w ∧
      x.q0.length = x.S.capN ∧ saBound x.k x.G ≤ x.tc.length ∧ qP + x.S.capN < 2 ^ w ∧
      psP + x.S.capN < 2 ^ w ∧ tcP + x.tc.length < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list qP x.q0 * Assn.list psP (List.replicate x.S.capN 0) *
    Assn.list wdP x.wd.desc * x.wd.areas x.S.hg.capE * (x.wd.frP ↦ x.fr) *
    Assn.tank x.fr x.R * Assn.list tcP x.tc * (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun x args r => ⨆ (qP : ℕ) (psP : ℕ) (wdP : ℕ) (tcP : ℕ) (o2P : ℕ) (S' : SBDState)
      (q : List ℕ) (ps : List ℕ) (tc' : List ℕ) (b0 : ℕ) (b1 : ℕ) (f : ℕ),
    ⌜args = [x.L.descP, qP, psP, wdP, tcP, o2P] ∧ r = 0 ∧
      (∃ hVA : S'.ValidAdh x.G, UpOutAt x.G x.k (upBound x.s x.k) S' hVA) ∧
      DwRes x.L w x.S (upRoomAll x.k x.G x.wd) S' ∧ q.length = x.S.capN ∧
      ps.length = x.S.capN ∧ tc'.length = x.tc.length⌝ *
    sbdAssn x.L S' * Assn.list qP q * Assn.list psP ps * Assn.list wdP x.wd.desc *
    x.wd.areas x.S.hg.capE * (x.wd.frP ↦ f) * Assn.list tcP tc' * (o2P ↦ b0) * (o2P + 1 ↦ b1)

set_option maxHeartbeats 8000000 in
theorem upMain_meets {w : ℕ} {pr : Program} {f rootP bfsP loopP : ℕ}
    (hp : pr.procs[f]? = some (upMain rootP bfsP loopP))
    (hroot : Meets w pr rootP ((dwRootUpSpec w).withCost fun _ _ => 150))
    (hbfs : Meets w pr bfsP ((saBfsSpec w).withCost fun x _ => 100 * bfsWork x.2.2.1 [] + 60))
    (hloop : Meets w pr loopP ((upLoopSpec w).withCost fun x _ =>
      upPhiT x.G x.S0 x.S0 x.ps0 x.wd + 100 * x.n + 50)) :
    Meets w pr f ((upMainSpec w).withCost fun x _ => upMainCost x.k x.G x.wd) := by
  sep_enter ⟨G, L, k, s, S, q0, wd, M, fr, R, tc⟩ with hk h3 hpre hAd hOk hcap hroom htk hfrW
    hq0 htc hqP hpsP htcP ho2P
  obtain ⟨hpre1, hroot0⟩ := hpre.rooted h3
  have hres0 : DwRes L w S 0 (rootFix S) := rootFix_res hAd
  have hV : S.Valid G := by obtain ⟨hVA, -⟩ := hpre; exact hVA.1
  sep_step from (⟨G, L, S⟩ : UpRtIn)
  have hS' : S' = rootFix S := by assumption
  subst hS'
  generalize hS1 : rootFix S = S1 at *
  obtain ⟨hVA1, hadh1, hwl1, hunbr1⟩ := hpre1
  have hV1 := hVA1.1
  have hA1 : L.AddrsOk S1 w := hres0.addrs
  have hcN1 : S1.capN = S.capN := hres0.capN
  have hcE1 : S1.hg.capE = S.hg.capE := hres0.capE
  have hcap1 : DwCaps w S1 M := DwCaps.of_res hcap hres0 (by wr_omega)
  have hD := hA1.descP; have hH := hA1.hdrP
  have hbw := hV1.bfsWork_le
  sep_apply (sbdAssn_unfold L S1)
  sep_apply (sbd_list_23_eq L)
  sep_apply (sbd_list_five_eq L.hdrP S1.nodeNext S1.teNext S1.adhNext S1.vNext S1.root)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_five_eq L.hdrP S1.nodeNext S1.teNext S1.adhNext S1.vNext S1.root).symm
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L S1)
  sep_apply (sbdEdgeAssn_unfold L S1)
  sep_apply (bfsAssn_unfold L S1).symm
  have hq0' : q0.length = S1.capN := by wr_omega
  have hqP' : qP + S1.capN < 2 ^ w := by wr_omega
  sep_step from (G, L, S1, q0)
  have hqlen : q.length = S1.capN := by assumption
  have hnc : n ≤ S1.capN := by assumption
  have htop : S1.IsTopOrder (q.take n) := by assumption
  sep_apply (bfsAssn_unfold L S1)
  sep_apply (sbdEdgeAssn_unfold L S1).symm
  sep_apply (sbdNodeAssn_unfold L S1).symm
  sep_apply (sbdAssn_unfold L S1).symm
  have hrc1 : S1.root < S1.capN := lt_of_lt_of_le hV1.root_lt hV1.nodeNext_le
  sep_step
  have hdeg1 : 2 ≤ S1.activeTree.degree hV1.rootN := (hV1.two_le_degree_iff hV1.rootN).mpr hroot0
  have hinit := upLoopInv_init (k := k) (s := s) hVA1 htop hadh1 hdeg1 hwl1 hunbr1
  rw [hcN1] at hinit
  have hmeas := upMeas_le hinit
  have hsum : ∑ u ∈ S1.activeSet, saF S1 u ≤ saBound k G := by
    unfold saBound
    calc _ ≤ 3 * (hVA1.1.toSBD.adhSize + 1) * G.edges.card := hVA1.sum_saF_le
      _ ≤ 3 * (2 * k + 1) * G.edges.card := by gcongr
  have hpsi : upPsi S1 S1 ((List.replicate S.capN 0).set S1.root 1) ≤ saBound k G :=
    upPsi_le_sum_saF.trans hsum
  have hphiR : upPhiR G S1 S1 ((List.replicate S.capN 0).set S1.root 1) wd ≤
      (upRoom2 wd + 1) * (4 * G.edges.card) + saBound k G := by
    unfold upPhiR
    have := Nat.mul_le_mul_left (upRoom2 wd + 1) hmeas
    wr_omega
  have hphiT : upPhiT G S1 S1 ((List.replicate S.capN 0).set S1.root 1) wd ≤
      (upCK wd + 100) * (4 * G.edges.card) + 700 * saBound k G := by
    unfold upPhiT
    have := Nat.mul_le_mul_left (upCK wd + 100) hmeas
    wr_omega
  have htk1 : wd.tk * (upMeas G S1 S1 ((List.replicate S.capN 0).set S1.root 1) + 1) ≤ R :=
    (Nat.mul_le_mul_left _ (by wr_omega)).trans htk
  have hnE : n ≤ 2 * G.edges.card := by
    have h1 := htop.n_eq (by wr_omega)
    have h2 := hV1.card_active_le
    wr_omega
  unfold upRoomAll at hroom
  have hC : UpRunCtx w G k s S1 q n ((List.replicate S.capN 0).set S1.root 1) wd wdP S.hg.capE M
      fr R psP tc.length tcP o2P qP :=
    ⟨hV1, htop, by wr_omega, hk, hOk, hcE1, hcap1, by wr_omega, htk1, hfrW, by wr_omega, htc, htcP, ho2P,
      by wr_omega⟩
  sep_step from (⟨G, L, k, s, S1, q, n, (List.replicate S.capN 0).set S1.root 1, wd, S.hg.capE,
    M, fr, R, tc⟩ : UpRunIn)
  have hJ : UpLoopInv G k s S1 (q.take n) n S' ps' := by assumption
  have hqn : (q.take n).length = n := by simp; wr_omega
  have hJ' : UpLoopInv G k s S1 (q.take n) (q.take n).length S' ps' := by rw [hqn]; exact hJ
  have hout : ∃ hVA : S'.ValidAdh G, UpOutAt G k (upBound s k) S' hVA := ⟨hJ'.va, hJ'.out⟩
  have hres2 : DwRes L w S1 (upPhiR G S1 S1 ((List.replicate S.capN 0).set S1.root 1) wd) S' := by
    assumption
  have hres : DwRes L w S (upRoomAll k G wd) S' := by
    unfold upRoomAll
    exact (hres0.trans hres2).mono (by wr_omega)
  have hpsl : ps'.length = S.capN := by rw [hJ.ps_len]; have := hres2.capN; wr_omega
  have hqlen' : q.length = S.capN := by wr_omega
  sep_run
  unfold upMainCost
  wr_omega

/-- **The output in the form `MixedOut`**: the output `UpOutAt` of Main
Lemma 4.4 with torsos `(s, k)`-unbreakable gives each part of `MixedOut G k s'' S` for every
`s'' ≥ s`. The torsos are `(s'', k)`-unbreakable as hypergraphs by
`SuperbranchDecomp.IsUnbreakable.hasUnbreakableTorsos`. -/
theorem SBDState.UpOutAt.mixedOut {k s s'' : ℕ} {S : SBDState} {hVA : S.ValidAdh G}
    (h : UpOutAt G k s S hVA) (hs : s ≤ s'') :
    ∃ hVA : S.ValidAdh G,
      (∀ x y : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj x y → 2 ≤ hVA.1.toSBD.tree.degree x →
        2 ≤ hVA.1.toSBD.tree.degree y → G.IsMixedKWellLinked k (hVA.1.toSBD.edgeSide x y)) ∧
      (∀ t v₁ v₂ : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj v₁ t → hVA.1.toSBD.tree.Adj v₂ t →
        ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₁ t) →
        ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₂ t) → v₁ = v₂) ∧
      hVA.1.toSBD.HasUnbreakableTorsos s'' k ∧
      hVA.1.toSBD.adhSize ≤ 2 * k := by
  have hU : hVA.1.toSBD.IsUnbreakable s'' k := fun t ht =>
    (h.unbr t ht).mono hs le_rfl (Finset.Subset.refl _)
  exact ⟨hVA, h.mix, h.one, hU.hasUnbreakableTorsos, h.adh⟩

/-- The cost of Main Lemma 4.4 is `C (|E(G)| + 1)` (`upMainCost_le`). The number `C = upMainConst`
depends only on `k` and on the sizes `s'`, `r`, `T` and `2^{2k}` of the work areas, which `UpWd.Ok`
sets from `k` and `s`. -/
@[expose] def upMainConst (k : ℕ) (wd : UpWd) : ℕ :=
  4 * (upCK wd + 100) + 2100 * (2 * k + 1) + 1200

lemma upMainCost_le (k : ℕ) (G : HGraph ℕ ℕ) (wd : UpWd) :
    upMainCost k G wd ≤ upMainConst k wd * (G.edges.card + 1) := by
  unfold upMainCost upMainConst saBound
  wr_nlinarith [Nat.zero_le (upCK wd), Nat.zero_le k, Nat.zero_le G.edges.card]

end MinorDecomp
