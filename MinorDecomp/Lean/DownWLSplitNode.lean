module

public import MinorDecomp.Lean.DownWLCollect
public import MinorDecomp.Lean.DownWLPart
public import MinorDecomp.Lean.DownWLSplitMath
public import MinorDecomp.Lean.DownWLTorso
import WordRAM.Std.Sort

/-!
# Case 3 of Lemma 9.9: split a node into well-linked parts

Let `y` be an internal node other than the root, whose children all have well-linked sides. Case
3 of Lemma 9.9 (`lem:downwlalgfinallem`) splits the hyperedges of `torso(y)` other than the one
of the parent edge into well-linked parts with Lemma 9.6, and then splits `y` by the parts of
size at least two with Lemma 8.3. The program `dwSplitNode` does this in three calls:

1. `dwCollect` writes the arena hyperedges of `y` below the parent into a buffer;
2. `pwPart` (Lemma 9.6) reorders them into parts `D` and writes the ends of the parts;
3. if there are at least two parts, a `0` before the ends makes them offsets of a family, and
   `sbdSplitFamily` (Lemma 8.3) splits `y` by this family.

It returns the number of parts. Its cost is that of Lemma 9.6, `2^{O(λ)} · r² · deg(y)`, plus
`O(∑ |V(e)| + deg(y))` for the rest.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

/-- Case 3 of Lemma 9.9 at the node `y`. -/
wram_def dwSplitNode (collectP partP famP : ℕ)
    (sbdDescP, y, kk, aP, fP, tP, stP, outP, hP, sI, sQ, blkP,
     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  hgDescP := mem[sbdDescP + 1]
  nParP := mem[sbdDescP + 7]
  nHeadP := mem[sbdDescP + 8]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  hTorsoEP := mem[sbdDescP + 17]
  n := collectP(nParP, nHeadP, hEdgeP, hNextP, hTorsoEP, y, aP)
  out1 := outP + 1
  h := partP(hgDescP, aP, n, kk, fP, tP, stP, out1, hP, sI, sQ, blkP)
  if 1 < h {
    mem[outP] := 0
    z := famP(sbdDescP, y, outP, aP, h, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P,
      om2P)
  } else {
  }
  return h
}

/-- `dwSplitNode` makes no random choice. -/
theorem dwSplitNode_noRand (collectP partP famP : ℕ) :
    (dwSplitNode collectP partP famP).NoRand := by
  wram_no_rand

namespace SBDState

/-- The capacities and word bounds that Lemma 8.3 needs to split `y` by at most `n` parts with
`n` hyperedges of `sumE` vertices in all. -/
structure DwFamCtx (w : ℕ) (S : SBDState) (y n sumE : ℕ) : Prop where
  nCap : S.nodeNext + n ≤ S.capN
  teCap : S.teNext + n ≤ S.capTE
  aCap : S.adhNext + sumE ≤ S.capA
  vCap : S.vNext + 2 * sumE ≤ S.hg.capV
  eCap : S.hg.edgeNext + n + 2 * n ≤ S.hg.capE
  iCap : S.hg.incNext + 3 * sumE ≤ S.hg.capI
  npW : n + 1 < 2 ^ w
  nW : S.nodeNext + n < 2 ^ w
  teW : 2 * (S.teNext + n) < 2 ^ w
  aW : S.adhNext + sumE < 2 ^ w
  vW : S.vNext + 2 * sumE + 1 < 2 ^ w
  sW : 2 * sumE + 1 < 2 ^ w
  numW : S.hg.numEdges + 2 * n + 4 < 2 ^ w
  totW : S.hg.totalInc + 3 * sumE < 2 ^ w
  degW : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + n + 2 * n + 3 < 2 ^ w
  szW : S.nSize.getD y 0 + sumE + 2 < 2 ^ w
  cW : n + 2 * sumE + 2 < 2 ^ w

/-- The input of `dwSplitNode`: the store `S`, the node `y`, the bound `kk` on the adhesion
size, the number `NB` of work areas of Lemma 9.6, and the buffers. -/
structure DwSplitIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  y : ℕ
  kk : ℕ
  NB : ℕ
  A0 : List ℕ
  F : List ℕ
  T : List ℕ
  stk : List ℕ
  o : List ℕ
  nodeOut : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ

/-- The family of Lemma 8.3 that `dwSplitNode` splits `y` by: the parts `D`. -/
@[expose] def dwFam (x : DwSplitIn) (D : List (List ℕ)) : SplitFamilyIn :=
  ⟨x.G, x.L, x.S, x.y, 0 :: pwEnds 0 D, D.flatten, D.length, x.nodeOut, x.vOut, x.bdOut,
    x.gBdOut, x.touched, x.mapOut⟩

/-- The cost of `dwSplitNode`. -/
@[expose] def dwSplitCost (β r n sumE : ℕ) : ℕ :=
  pwPartCost β r n + 1700 * sumE + 5800 * n + 2000

/-- **Case 3 of Lemma 9.9.** For an internal node `y` other than the root of a store of
adhesion size at most `kk`, `dwSplitNode` returns the number of parts `D` of Lemma 9.6 on the
hyperedges `A = childArena S y` of `torso(y)` below the parent. The parts list `A`, are
non-empty and well-linked, have order at most `λ(A)`, and there are at most `2^{λ(A)}` of them.
With at least two parts, the new store is `y` split by them (Lemma 8.3). Otherwise the store is
unchanged. -/
@[expose] def dwSplitNodeSpec (w : ℕ) : Spec DwSplitIn where
  pre := fun x args =>
    ⨆ (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ) (sI : ℕ) (sQ : ℕ) (blkP : ℕ)
      (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ)
      (o2P : ℕ) (om2P : ℕ) (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ) (a1 : ℕ)
      (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      let n := (x.S.childArena x.y).length
      let sumE := lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)
      ⌜args = [x.L.descP, x.y, x.kk, aP, fP, tP, stP, outP, hP, sI, sQ, blkP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        x.S.ValidAdh x.G ∧ x.y < x.S.capN ∧ x.S.nActive.getD x.y 0 = 1 ∧
        x.S.nIsLeaf.getD x.y 0 = 0 ∧ x.y ≠ x.S.root ∧
        (∀ hV : x.S.Valid x.G, hV.toSBD.adhSize ≤ x.kk) ∧
        2 * 2 ^ x.kk ≤ x.NB ∧ x.kk * n ≤ sI ∧ x.kk * x.kk * n ≤ sQ ∧
        (x.S.nodeHalfEdges x.y).length ≤ x.A0.length ∧
        x.F.length = n ∧ x.T.length = n ∧ x.stk.length = n ∧ x.o.length = n ∧
        DwFamCtx w x.S x.y n sumE ∧
        n ≤ x.nodeOut.length ∧ sumE ≤ x.vOut.length ∧ sumE ≤ x.bdOut.length ∧
        sumE ≤ x.gBdOut.length ∧ 2 * sumE ≤ x.touched.length ∧ n ≤ x.mapOut.length ∧
        x.L.AddrsOk x.S w ∧ n + sI + 2 < 2 ^ w ∧ 23 < 2 ^ w ∧
        aP + x.A0.length < 2 ^ w ∧ fP + n < 2 ^ w ∧ tP + n < 2 ^ w ∧ stP + n < 2 ^ w ∧
        outP + n + 1 < 2 ^ w ∧ hP + 3 < 2 ^ w ∧ blkP + x.NB * pwBlk sI sQ < 2 ^ w ∧
        nodeOutP + x.nodeOut.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
        bdOutP + x.bdOut.length < 2 ^ w ∧ gBdOutP + x.gBdOut.length < 2 ^ w ∧
        tcP + x.touched.length < 2 ^ w ∧ moP + x.mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn x.L x.S * Assn.list aP x.A0 * Assn.list fP x.F * Assn.list tP x.T *
      Assn.list stP x.stk * (outP ↦ o0) * Assn.list (outP + 1) x.o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.tank blkP (x.NB * pwBlk sI sQ) *
      Assn.list nodeOutP x.nodeOut * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
      Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched * Assn.list moP x.mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x args v =>
    ⨆ (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ) (sI : ℕ) (sQ : ℕ) (blkP : ℕ)
      (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ)
      (o2P : ℕ) (om2P : ℕ) (D : List (List ℕ)) (S' : SBDState) (A : List ℕ) (F : List ℕ)
      (T : List ℕ) (stk : List ℕ) (o : List ℕ) (nodeOut' : List ℕ) (vOut' : List ℕ)
      (bdOut' : List ℕ) (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ)
      (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ)
      (c0 : ℕ) (c1 : ℕ),
      let Ar := x.S.childArena x.y
      ⌜args = [x.L.descP, x.y, x.kk, aP, fP, tP, stP, outP, hP, sI, sQ, blkP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        v = D.length ∧ D.flatten.Perm Ar ∧ (∀ C ∈ D, C ≠ []) ∧
        (∀ C ∈ D, x.S.hg.toHGraph.IsWellLinked C.toFinset) ∧
        (∀ C ∈ D, x.S.hg.toHGraph.lam C.toFinset ≤ x.S.hg.toHGraph.lam Ar.toFinset) ∧
        D.length ≤ 2 ^ x.S.hg.toHGraph.lam Ar.toFinset ∧
        ((D.length ≤ 1 ∧ S' = x.S) ∨
          (2 ≤ D.length ∧ SplitFamilyPost (dwFam x D) S' nodeOut')) ∧
        x.L.AddrsOk S' w ∧
        A.take Ar.length = D.flatten ∧ A.length = x.A0.length ∧
        o.take D.length = pwEnds 0 D ∧
        F.length = Ar.length ∧ T.length = Ar.length ∧ stk.length = Ar.length ∧
        o.length = Ar.length ∧
        nodeOut'.length = x.nodeOut.length ∧ vOut'.length = x.vOut.length ∧
        bdOut'.length = x.bdOut.length ∧ gBdOut'.length = x.gBdOut.length ∧
        touched'.length = x.touched.length ∧ mapOut'.length = x.mapOut.length⌝ *
      sbdAssn x.L S' * Assn.list aP A * Assn.list fP F * Assn.list tP T *
      Assn.list stP stk * (outP ↦ o0) * Assn.list (outP + 1) o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP nodeOut' * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      Assn.list gBdOutP gBdOut' * Assn.list tcP touched' * Assn.list moP mapOut' *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)

private lemma dw_edgeSetWork_eq (H : HGraph ℕ ℕ) (C : List ℕ) :
    edgeSetWork H C = lsSumInc H C + C.length + 1 := by
  unfold edgeSetWork lsSumInc
  induction C with
  | nil => simp
  | cons e C ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; wr_omega

private lemma dw_length_le_flatten {D : List (List ℕ)} (hne : ∀ C ∈ D, C ≠ []) :
    D.length ≤ D.flatten.length := by
  induction D with
  | nil => simp
  | cons C D ih =>
    have h1 := List.length_pos_of_ne_nil (hne C (List.mem_cons_self ..))
    have h2 := ih fun C' h => hne C' (List.mem_cons_of_mem _ h)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    wr_omega

private lemma dw_off_fold (a : ℕ) {o E : List ℕ} {m : ℕ} (h : o.take m = E) :
    (a ↦ 0) * Assn.list (a + 1) (o.take m) = Assn.list a (0 :: E) := by
  rw [h, Assn.list_cons]

private lemma dw_off_unfold (a : ℕ) (E : List ℕ) :
    Assn.list a (0 :: E) = (a ↦ 0) * Assn.list (a + 1) E := Assn.list_cons a 0 E

private lemma dwFam_buf_unfold (x : DwSplitIn) (D : List (List ℕ))
    (offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (nodeOut' vOut' bdOut' gBdOut' touched' mapOut' : List ℕ)
    (a0' a1' b0' b1' c0' c1' : ℕ) :
    sbdSplitFamBufAssn (dwFam x D) offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P
        om2P nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1' =
      Assn.list offP (0 :: pwEnds 0 D) * Assn.list edgesP D.flatten * Assn.list nodeOutP nodeOut' *
      Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * Assn.list gBdOutP gBdOut' *
      Assn.list tcP touched' * Assn.list moP mapOut' *
      (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') *
      (om2P ↦ c0') * (om2P + 1 ↦ c1') := rfl

set_option maxHeartbeats 16000000 in
/-- **Korhonen, Lemma 9.9 (`lem:downwlalgfinallem`), Case 3**, the program. -/
theorem dwSplitNode_meets {w : ℕ} {p : Program} {f collectP partP famP : ℕ}
    (hp : p.procs[f]? = some (dwSplitNode collectP partP famP))
    (hcol : Meets w p collectP ((dwCollectSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.y).length + 30))
    (hpart : Meets w p partP ((pwPartSpec w).withCost fun x _ =>
      pwPartCost (x.S.toHGraph.lam x.A.toFinset) x.r x.A.length))
    (hfam : Meets w p famP ((sbdSplitFamilySpec w).withCost fun I _ =>
      1700 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 60)) :
    Meets w p f ((dwSplitNodeSpec w).withCost fun x _ =>
      dwSplitCost (x.S.hg.toHGraph.lam (x.S.childArena x.y).toFinset) x.kk
        (x.S.childArena x.y).length (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y))) := by
  sep_enter ⟨G, L, S, y, kk, NB, A0, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut, touched,
    mapOut⟩ with hVA hyc hya hyl hyr hadh hNB hsI hsQ hA0 hF hT hstk ho hFam hno hvo hbdo hgbdo
    htc hmo hAd hw1 hw2 haP hfP htP hstP houtP hhP hblkP hnoP hvOP hbdOP hgbdOP htcP hmoP hohP
    ho2P hom2P
  have hV := hVA.1
  wr_set yN : S.ActiveNode := ⟨y, hyc, hya⟩
  have ht : 2 ≤ S.activeTree.degree yN := by
    by_contra hlt
    have h1 := (hV.leaf_flag yN).1.mpr (by wr_omega)
    change S.nIsLeaf.getD y 0 = 1 at h1
    wr_omega
  obtain ⟨hpv, hp_in, hp_edge, hnd, hset, hpmem, hpar, hlen⟩ := hV.childArena_facts yN hyr ht
  have hlen' : (S.childArena y).length + 1 = (S.nodeHalfEdges y).length := hlen
  have hset' : (S.childArena y).toFinset = S.torsoEdgeSet y \ {S.hTorsoE.getD hpv 0} := hset
  have hnd' : (S.childArena y).Nodup := hnd
  have hdegL : (S.nodeHalfEdges y).length = S.activeTree.degree yN := by
    rw [(hV.node_dll y hyc hya).2.1]; exact sbd_node_deg_eq hV yN
  wr_set Ar := S.childArena y with hAr
  have hAne : Ar ≠ [] := by
    intro h0
    have : Ar.length = 0 := by rw [h0]; rfl
    wr_omega
  have hsubT : ∀ e ∈ Ar, e ∈ S.torsoEdgeSet y := by
    intro e he
    have : e ∈ Ar.toFinset := List.mem_toFinset.mpr he
    rw [hset'] at this; exact (Finset.mem_sdiff.mp this).1
  have hsub : ∀ e ∈ Ar, e ∈ S.hg.toHGraph.edges := by
    intro e he
    have heT := hsubT e he
    simp only [torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
    obtain ⟨h, hh, rfl⟩ := heT
    exact (hV.arena_edge_of_half yN ht h hh).1
  have hrank : ∀ e ∈ Ar, (S.hg.toHGraph.inc e).card ≤ kk := fun e he =>
    (arena_card_inc_le hVA ht (hsubT e he)).trans (hadh hV)
  have hlamA : S.hg.toHGraph.lam Ar.toFinset ≤ kk := by
    rw [hset']; exact (arena_lam_sdiff_le hVA ht hpmem).trans (hadh hV)
  have hsumI := lsSumInc_le_mul S.hg.toHGraph hrank
  have hsumQ := lsSumSq_le_mul S.hg.toHGraph hrank
  have hctx : PwCtx w L.hgL S.hg Ar kk sI sQ :=
    ⟨hV.hg_valid, hnd', hsub, hrank, by wr_omega, by wr_omega, hw1, hw2, hAd.hgDescP,
      hAd.hgVDegP, hAd.hgVMarkP, hAd.hgEIncHeadP, hAd.hgIncVP, hAd.hgEiNextP⟩
  have hNB' : 2 * 2 ^ S.hg.toHGraph.lam Ar.toFinset ≤ NB :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hlamA)) hNB
  have hD := hAd.descP
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (collectAssn_unfold L S).symm
  sep_step from (⟨G, L, S, y, A0⟩ : DwCollectIn)
  rw [← hAr] at h_1 hn
  subst hn hhgDescP
  sep_apply (collectAssn_unfold L S)
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdEdgeAssn_unfold L S).symm
  sep_apply (sbdArenaAssn_unfold L S)
  sep_apply (list_split aP (xs := A) (h := Ar.length) (by wr_omega))
  rw [h_1]
  have houtP' : outP + 1 + Ar.length < 2 ^ w := by wr_omega
  have haP' : aP + Ar.length < 2 ^ w := by wr_omega
  sep_step
  sep_step from (⟨L.hgL, S.hg, Ar, kk, NB⟩ : PwPartIn)
  have hwlD : ∀ C ∈ D, S.hg.toHGraph.IsWellLinked C.toFinset := fun C hC =>
    (h_6 C hC).isWellLinked_of_lam_le ((h_7 C hC).trans hlamA)
  have hDle := dw_length_le_flatten h_5
  have hDflat : D.flatten.length = Ar.length := h_4.length_eq
  have hsumE : (D.flatten.map fun e => (S.hg.toHGraph.inc e).card).sum =
      lsSumInc S.hg.toHGraph Ar := (h_4.map _).sum_eq
  have hwork : edgeSetWork S.hg.toHGraph D.flatten = lsSumInc S.hg.toHGraph Ar + Ar.length + 1 := by
    have h1 : lsSumInc S.hg.toHGraph D.flatten = lsSumInc S.hg.toHGraph Ar := hsumE
    rw [dw_edgeSetWork_eq, hDflat, h1]
  have hAj : (D.flatten ++ List.drop Ar.length A).take Ar.length = D.flatten := by
    rw [List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]
  have hAl : (D.flatten ++ List.drop Ar.length A).length = A0.length := by
    rw [List.length_append, List.length_drop]; wr_omega
  sep_apply (sbdArenaAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_step -- if 1 < h
  · -- At least two parts: split `y` by them.
    have hD2 : 2 ≤ D.length := by wr_omega
    sep_step
    sep_step -- mem[outP] := 0
    sep_apply (list_split (outP + 1) (xs := o_1) (h := D.length) (by wr_omega))
    sep_apply (dw_off_fold outP h_9)
    sep_apply (dwFam_buf_unfold ⟨G, L, S, y, kk, NB, A0, F, T, stk, o, nodeOut, vOut, bdOut,
      gBdOut, touched, mapOut⟩ D outP aP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
      nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1).symm
    have hCSR := validCSROff_pwEnds D
    have hEnd : D.flatten.Nodup := h_4.nodup_iff.mpr hnd'
    have hEsub : ∀ e ∈ D.flatten, e ∈ S.torsoEdgeSet y := fun e he => hsubT e (h_4.subset he)
    have hnDeg : S.nDeg.getD y 0 = D.flatten.length + 1 := by
      rw [← (hV.node_dll y hyc hya).2.1, ← hlen', hDflat]
    have hdeg3 := pw_split_deg D h_5 hD2 hnDeg
    have hF1 := hFam.nCap; have hF2 := hFam.teCap; have hF3 := hFam.aCap
    have hF4 := hFam.vCap; have hF5 := hFam.eCap; have hF6 := hFam.iCap
    have hF7 := hFam.npW; have hF8 := hFam.nW; have hF9 := hFam.teW; have hF10 := hFam.aW
    have hF11 := hFam.vW; have hF12 := hFam.sW; have hF13 := hFam.numW; have hF14 := hFam.totW
    have hF16 := hFam.szW; have hF17 := hFam.cW
    have hF15 : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + D.flatten.length + 2 * D.length + 3 <
        2 ^ w := fun lv hlv => by have := hFam.degW lv hlv; wr_omega
    have hoff : outP + (0 :: pwEnds 0 D).length < 2 ^ w := by simp; wr_omega
    have hedg : aP + D.flatten.length < 2 ^ w := by wr_omega
    sep_step from (dwFam ⟨G, L, S, y, kk, NB, A0, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut,
      touched, mapOut⟩ D)
    sep_apply (dwFam_buf_unfold ⟨G, L, S, y, kk, NB, A0, F, T, stk, o, nodeOut, vOut, bdOut,
      gBdOut, touched, mapOut⟩ D outP aP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
      nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1')
    sep_apply (dw_off_unfold outP (pwEnds 0 D))
    sep_apply (list_join (outP + 1) (xs := pwEnds 0 D) (ys := o_1.drop D.length)
      (length_pwEnds 0 D))
    sep_apply (list_join aP (xs := D.flatten) (ys := A.drop Ar.length) hDflat)
    have hoj : (pwEnds 0 D ++ o_1.drop D.length).take D.length = pwEnds 0 D := by simp
    have hol : (pwEnds 0 D ++ o_1.drop D.length).length = Ar.length := by simp; wr_omega
    sep_step
    all_goals (try (refine Or.inr ⟨hD2, ?_⟩; assumption))
    all_goals (try dsimp only [dwFam])
    all_goals (try rw [hwork])
    all_goals (try exact h_18.nodeOut_len)
    all_goals (try assumption)
    all_goals (try (unfold dwSplitCost))
    all_goals (try rw [hsumE])
    all_goals wr_omega
  · -- One part: nothing to split.
    sep_apply (list_join aP (xs := D.flatten) (ys := A.drop Ar.length) hDflat)
    sep_step
    sep_step
    all_goals (try (refine Or.inl ⟨hcond, ?_⟩; rfl))
    all_goals (try (unfold dwSplitCost))
    all_goals wr_omega

end SBDState

end MinorDecomp
