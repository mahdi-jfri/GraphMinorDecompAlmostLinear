module

public import MinorDecomp.Lean.DownMultChainProg
public import MinorDecomp.Lean.DownMultClass
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# One round of Lemma 9.4 as a program

One round of the fix of Lemma 9.4 (`lem:algdownwlsemiconmult`) at the node `t` lists the
hyperedges `A` of `t` below its parent (`dwCollect`), puts them into classes by vertex set
(`muCls`), clears the array `last`, and runs the chain of pair splits (`muChain`).

If `t` still has degree more than `3` at the end, then every vertex set that two hyperedges of
`t` below its parent share lies strictly inside one that two of them shared at the start
(`ChainExact.round_below`). So the bound on the shared vertex sets drops by one in each round.

The buffers of the round are carved once for the turn of `t`, with lengths given by the bounds
`s ≥ ‖torso(t)‖` and `d ≥ deg(t)` (`MuBuf`). The classes use at most `2s + 1` words of the tank.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

variable {G : HGraph ℕ ℕ}

/-! ## The classes give the start of a chain -/

/-- The vertex set of the class `c`: that of the first hyperedge of `A` with the label `c`. -/
noncomputable def muClsX (H : HGraph ℕ ℕ) (A cls : List ℕ) (c : ℕ) : Finset ℕ :=
  open Classical in
  if h : ∃ j, j < A.length ∧ cls.getD j 0 = c then H.inc (A.getD (Nat.find h) 0) else ∅

/-- Labels that are equal exactly for equal vertex sets give the start of a chain. -/
lemma chainStart_of_cls {S : SBDState} (hV : S.Valid G) {t : ℕ} (htc : t < S.capN)
    (hta : S.nActive.getD t 0 = 1) (htl : S.nIsLeaf.getD t 0 = 0) {cls : List ℕ}
    (hiff : ∀ i (hi : i < (S.childArena t).length) j (hj : j < (S.childArena t).length),
      cls.getD i 0 = cls.getD j 0 ↔
        S.hg.toHGraph.inc (S.childArena t)[i] = S.hg.toHGraph.inc (S.childArena t)[j]) :
    ChainStart S t (S.childArena t) cls (muClsX S.hg.toHGraph (S.childArena t) cls) := by
  classical
  wr_set A := S.childArena t with hA
  have hiff' : ∀ i < A.length, ∀ j < A.length, cls.getD i 0 = cls.getD j 0 ↔
      S.hg.toHGraph.inc (A.getD i 0) = S.hg.toHGraph.inc (A.getD j 0) := by
    intro i hi j hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact hiff i hi j hj
  have hinc : ∀ j < A.length, S.hg.toHGraph.inc (A.getD j 0) =
      muClsX S.hg.toHGraph A cls (cls.getD j 0) := by
    intro j hj
    have hex : ∃ j', j' < A.length ∧ cls.getD j' 0 = cls.getD j 0 := ⟨j, hj, rfl⟩
    unfold muClsX
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hs := Nat.find_spec hex
    exact ((hiff' _ hs.1 j hj).mp hs.2).symm
  refine ⟨childArena_nodup hV htc hta htl, fun e => Iff.rfl, hinc, ?_⟩
  intro j hj j' hj' hX
  rw [← hinc j hj, ← hinc j' hj'] at hX
  exact (hiff' j hj j' hj').mpr hX

/-- The hyperedges of `t` below its parent have at most `‖torso(t)‖` vertices in all. -/
lemma lsSumInc_childArena_le {S : SBDState} (hV : S.Valid G) {t : ℕ} (htc : t < S.capN)
    (hta : S.nActive.getD t 0 = 1) (htl : S.nIsLeaf.getD t 0 = 0) :
    lsSumInc S.hg.toHGraph (S.childArena t) ≤ S.nSize.getD t 0 := by
  let tN : S.ActiveNode := ⟨t, htc, hta⟩
  have ht := hV.two_le_degree' tN htl
  have e : S.nSize.getD t 0 = S.nDeg.getD t 0 +
      ((S.nodeHalfEdges t).map fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0).sum :=
    hV.node_size_eq tN ht
  rw [e]
  change ((S.dwSel t (S.nodeHalfEdges t)).map fun e => (S.hg.toHGraph.inc e).card).sum ≤ _
  unfold dwSel
  rw [List.map_map]
  have h1 : ((S.nodeHalfEdges t).filter fun h => S.hEdge.getD h 0 != S.nParEdge.getD t 0).map
      ((fun e => (S.hg.toHGraph.inc e).card) ∘ fun h => S.hTorsoE.getD h 0) =
      ((S.nodeHalfEdges t).filter fun h => S.hEdge.getD h 0 != S.nParEdge.getD t 0).map
      (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0) :=
    List.map_congr_left fun h hh =>
      arena_inc_card_eq_adhLen hV ht (List.mem_of_mem_filter hh)
  rw [h1]
  have h2 := ((List.filter_sublist (l := S.nodeHalfEdges t)
    (p := fun h => S.hEdge.getD h 0 != S.nParEdge.getD t 0)).map
    (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0)).sum_le_sum (fun _ _ => Nat.zero_le _)
  wr_omega

/-- An internal node has at most `deg(t)` hyperedges below its parent. -/
lemma childArena_length_le {S : SBDState} (hV : S.Valid G) {t : ℕ} (htc : t < S.capN)
    (hta : S.nActive.getD t 0 = 1) : (S.childArena t).length ≤ S.nDeg.getD t 0 := by
  rw [← (hV.node_dll t htc hta).2.1]
  unfold childArena dwSel
  rw [List.length_map]
  exact List.length_filter_le _ _

/-! ## The buffers of a round -/

/-- The buffers of the rounds at one node, for the bounds `s` on the torso size and `d` on the
degree: the hyperedges, the pairs of the numbering, the numbered vertices, the labels, the
buckets, the bucket chains, and the array `last`. -/
structure MuBuf where
  aP : ℕ
  pP : ℕ
  vbP : ℕ
  cbP : ℕ
  sbP : ℕ
  chP : ℕ
  lastP : ℕ
  s : ℕ
  d : ℕ

/-- The cells of the buffers. -/
def MuBuf.assn (bf : MuBuf) : Assn :=
  Assn.block bf.aP bf.d * Assn.block bf.pP (2 * bf.s) * Assn.block bf.vbP bf.s *
  Assn.block bf.cbP bf.d * Assn.block bf.sbP (bf.s + 1) * Assn.block bf.chP (bf.s + 1) *
  Assn.block bf.lastP (bf.s + 1)

lemma MuBuf.assn_eq (bf : MuBuf) : bf.assn =
    Assn.block bf.aP bf.d * Assn.block bf.pP (2 * bf.s) * Assn.block bf.vbP bf.s *
    Assn.block bf.cbP bf.d * Assn.block bf.sbP (bf.s + 1) * Assn.block bf.chP (bf.s + 1) *
    Assn.block bf.lastP (bf.s + 1) := rfl

/-- The word bounds of the buffers. -/
def MuBuf.Ok (w : ℕ) (bf : MuBuf) : Prop :=
  bf.aP + bf.d < 2 ^ w ∧ bf.pP + 2 * bf.s < 2 ^ w ∧ bf.vbP + bf.s < 2 ^ w ∧
  bf.cbP + bf.d < 2 ^ w ∧ bf.sbP + (bf.s + 1) < 2 ^ w ∧ bf.chP + (bf.s + 1) < 2 ^ w ∧
  bf.lastP + (bf.s + 1) < 2 ^ w

/-! ## The program -/

/-- One round at `t`. -/
wram_def muRound (collectP clsP chainP fillP : ℕ)
    (sbdDescP, t, s, d, hpP, aP, pP, vbP, cbP, sbP, chP, lastP,
     cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  hgDescP := mem[sbdDescP + 1]
  nParP := mem[sbdDescP + 7]
  nHeadP := mem[sbdDescP + 8]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  hTorsoEP := mem[sbdDescP + 17]
  n := collectP(nParP, nHeadP, hEdgeP, hNextP, hTorsoEP, t, aP)
  h := mem[hpP]
  c := clsP(hgDescP, aP, n, pP, 2 * s, vbP, cbP, d, sbP, chP, s + 1, hpP, h)
  z := fillP(lastP, s + 1, 0)
  z := chainP(sbdDescP, t, aP, cbP, n, lastP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P,
    om2P)
  return 0
}

/-- The steps of a round besides the splits. -/
def muRd (s d : ℕ) : ℕ := 510 * s + 270 * d + 700

/-- The input of a round: the facts `MuGlob` with their parameters, the start `S₀` with the room
`M` and the room `U` used so far, the store `S`, the node `t`, the scratch areas of the splits,
the buffers, and the tank at `b` of `R` words with its pointer at `hp`. -/
structure MuRdIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  N0 : ℕ
  Done : ℕ → Prop
  S0 : SBDState
  M : ℕ
  U : ℕ
  S : SBDState
  t : ℕ
  sc : MuScr
  bf : MuBuf
  hp : ℕ
  b : ℕ
  R : ℕ

/-- **One round.** It keeps `MuGlob`, and if `t` still has degree more than `3`, every bound on
the shared vertex sets of `t` drops by one. -/
def muRdSpec (w : ℕ) : Spec MuRdIn where
  pre := fun x args =>
    ⌜args = [x.L.descP, x.t, x.bf.s, x.bf.d, x.hp, x.bf.aP, x.bf.pP, x.bf.vbP, x.bf.cbP,
        x.bf.sbP, x.bf.chP, x.bf.lastP, x.sc.cP, x.sc.vOutP, x.sc.bdOutP, x.sc.gBdOutP, x.sc.tcP,
        x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      MuGlob x.G x.k x.N0 x.Done x.S ∧ ¬ x.Done x.t ∧ x.t < x.N0 ∧ x.N0 ≤ x.S.nodeNext ∧
      x.t < x.S.capN ∧ x.S.nActive.getD x.t 0 = 1 ∧ x.S.nIsLeaf.getD x.t 0 = 0 ∧
      x.S.nDeg.getD x.t 0 ≤ x.bf.d ∧ x.S.nSize.getD x.t 0 ≤ x.bf.s ∧
      DwCaps w x.S0 x.M ∧ DwRes x.L w x.S0 x.U x.S ∧ x.S.capN = x.S0.capN ∧
      x.U + (x.S.nDeg.getD x.t 0 - 3) * (3 * x.sc.K + 4) ≤ x.M ∧ x.S.nSize.getD x.t 0 ≤ x.M ∧
      4 * x.k ≤ x.sc.K ∧ MuScr.Ok w x.sc ∧ MuBuf.Ok w x.bf ∧ 2 * x.bf.s + 1 ≤ x.R ∧
      x.b + x.R < 2 ^ w⌝ *
    sbdAssn x.L x.S * x.sc.assn * x.bf.assn * (x.hp ↦ x.b) * Assn.tank x.b x.R
  post := fun x args _ => ⨆ (S' : SBDState) (b' : ℕ) (R' : ℕ),
    ⌜args = [x.L.descP, x.t, x.bf.s, x.bf.d, x.hp, x.bf.aP, x.bf.pP, x.bf.vbP, x.bf.cbP,
        x.bf.sbP, x.bf.chP, x.bf.lastP, x.sc.cP, x.sc.vOutP, x.sc.bdOutP, x.sc.gBdOutP, x.sc.tcP,
        x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      MuGlob x.G x.k x.N0 x.Done S' ∧ MuKeep x.N0 x.t x.S S' ∧
      DwRes x.L w x.S0
        (x.U + (x.S.nDeg.getD x.t 0 - S'.nDeg.getD x.t 0) * (3 * x.sc.K + 4)) S' ∧
      S'.capN = x.S0.capN ∧ S'.nDeg.getD x.t 0 ≤ x.S.nDeg.getD x.t 0 ∧
      3 ≤ S'.nDeg.getD x.t 0 ∧ S'.nSize.getD x.t 0 ≤ x.S.nSize.getD x.t 0 ∧
      (S'.nDeg.getD x.t 0 ≤ 3 ∨ ∀ m, MuBelow x.S x.t (m + 1) → MuBelow S' x.t m) ∧
      x.R ≤ R' + (2 * x.bf.s + 1) ∧ b' + R' < 2 ^ w⌝ *
    sbdAssn x.L S' * x.sc.assn * x.bf.assn * (x.hp ↦ b') * Assn.tank b' R' *
    $ ((muCr x.sc.K (S'.nDeg.getD x.t 0) : ℕ) : ℤ)

set_option maxHeartbeats 4000000 in
theorem muRound_meets {w : ℕ} {p : Program} {f collectP clsP chainP fillP : ℕ}
    (hp : p.procs[f]? = some (muRound collectP clsP chainP fillP))
    (hcol : Meets w p collectP ((dwCollectSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.y).length + 30))
    (hcls : Meets w p clsP ((muClsSpec w).withCost fun x _ =>
      30 * x.K + 15 * x.cb.length + 15 * x.sb.length + 450 * lsSumInc x.S.toHGraph x.A +
        150 * x.A.length + 400))
    (hchain : Meets w p chainP ((muChainSpec w).withCost fun x _ =>
      50 * x.A.length + muCr x.sc.K (x.S.nDeg.getD x.t 0) + 60))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((muRdSpec w).withCost fun x _ =>
      muRd x.bf.s x.bf.d + muCr x.sc.K (x.S.nDeg.getD x.t 0)) := by
  sep_enter ⟨G, L, k, N0, Done, S0, M, U, S, t, sc, bf, hpP, b, R⟩ with
    hG hDt htN hN htc hta htl hdd hss hcap hR hcN hU hsz hK hsc hbf hRs hbR
  obtain ⟨hbA, hbP, hbV, hbC, hbS, hbH, hbL⟩ := hbf
  have hV : S.Valid G := hG.va.1
  have hAd := hR.addrs
  have hD := hAd.descP
  have hdl : (S.nodeHalfEdges t).length = S.nDeg.getD t 0 := (hV.node_dll t htc hta).2.1
  have hAl := childArena_length_le hV htc hta
  have hsum := lsSumInc_childArena_le hV htc hta htl
  have hmu : muRd bf.s bf.d = 510 * bf.s + 270 * bf.d + 700 := rfl
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (collectAssn_unfold L S).symm
  sep_apply (MuBuf.assn_eq bf)
  sep_apply (block_eq_list bf.aP bf.d)
  sep_step from (⟨G, L, S, t, _⟩ : DwCollectIn)
  subst hn hhgDescP
  have hAt : A.take (S.childArena t).length = S.childArena t := by assumption
  have hAL : A.length = bf.d := by wr_omega
  sep_apply (list_split bf.aP (xs := A) (h := (S.childArena t).length) (by wr_omega))
  rw [hAt]
  sep_step
  -- The classes.
  have hEd : ∀ e ∈ S.childArena t, e ∈ S.hg.toHGraph.edges := by
    intro e he
    let tN : S.ActiveNode := ⟨t, htc, hta⟩
    exact hV.torsoEdge_mem tN (hV.two_le_degree' tN htl) (childArena_sub_torso he)
  have hwalk : HgWalkOk w L.hgL S.hg :=
    ⟨hAd.hgDescP, hAd.hgVMarkP, hAd.hgESizeP, hAd.hgEIncHeadP, hAd.hgIncVP, hAd.hgEiNextP⟩
  have hvM := hAd.hgVMarkP
  have hsumK : lsSumInc S.hg.toHGraph (S.childArena t) ≤ bf.s := hsum.trans hss
  have hAw : bf.aP + (S.childArena t).length < 2 ^ w := by wr_omega
  have hTk : Assn.tank b R = Assn.tank b (2 * bf.s + 1 + (R - (2 * bf.s + 1))) := by
    rw [show 2 * bf.s + 1 + (R - (2 * bf.s + 1)) = R by wr_omega]
  rw [hTk]
  sep_apply (block_eq_list bf.pP (2 * bf.s))
  sep_apply (block_eq_list bf.vbP bf.s)
  sep_apply (block_eq_list bf.cbP bf.d)
  sep_apply (block_eq_list bf.sbP (bf.s + 1))
  sep_apply (block_eq_list bf.chP (bf.s + 1))
  sep_apply (sbdArenaAssn_unfold L S)
  sep_step from (⟨L.hgL, S.hg, S.childArena t, bf.s, l_1, l_2, l_3, l_4, l_5,
    R - (2 * bf.s + 1)⟩ : ClsIn)
  · have hiffC := h_20
    have hcle := h_17
    have hclsl := h_8
    have hCS := chainStart_of_cls hV htc hta htl hiffC
    have hrep : ∀ c, (List.replicate (bf.s + 1) 0).getD c 0 = 0 := by
      intro c
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    have hlab : ∀ j < (S.childArena t).length,
        cls.getD j 0 < (List.replicate (bf.s + 1) 0).length := by
      intro j hj
      have := h_18 j hj
      rw [List.length_replicate]
      wr_omega
    sep_apply (block_eq_list bf.lastP (bf.s + 1))
    sep_step from ((l_6, 0) : List ℕ × ℕ)
    have hl6 : l_6.length = bf.s + 1 := by assumption
    rw [hl6]
    sep_apply (collectAssn_unfold L S)
    sep_apply (sbdArenaAssn_unfold L S).symm
    sep_apply (sbdEdgeAssn_unfold L S).symm
    sep_apply (sbdNodeAssn_unfold L S).symm
    sep_apply (sbdAssn_unfold L S).symm
    have hclsL : (S.childArena t).length ≤ cls.length := by wr_omega
    have hcw : bf.cbP + cls.length < 2 ^ w := by wr_omega
    have hlw : bf.lastP + (List.replicate (bf.s + 1) 0).length < 2 ^ w := by
      rw [List.length_replicate]; exact hbL
    have h3 := three_le_nDeg hV htc hta htl
    sep_step from (⟨G, L, k, N0, Done, S0, M, U, S, t, S.childArena t, S.childArena t, cls,
      muClsX S.hg.toHGraph (S.childArena t) cls, List.replicate (bf.s + 1) 0, sc⟩ : MuChainIn)
    have hI : MuChainInv w ⟨G, L, k, N0, Done, S0, M, U, S, t, S.childArena t, S.childArena t, cls,
        muClsX S.hg.toHGraph (S.childArena t) cls, List.replicate (bf.s + 1) 0, sc⟩
        (S.childArena t).length S' Lb' := by assumption
    have hglob : MuGlob G k N0 Done S' := hI.glob
    have hch : S'.nDeg.getD t 0 ≤ 3 ∨ ChainExact S' t (S.childArena t) cls
        (muClsX S.hg.toHGraph (S.childArena t) cls) (fun c => Lb'.getD c 0)
        (S.childArena t).length := hI.chain
    have hres : DwRes L w S0 (U + (S.nDeg.getD t 0 - S'.nDeg.getD t 0) * (3 * sc.K + 4)) S' :=
      hI.res
    have hcN' : S'.capN = S0.capN := hI.capN
    have hdeg : S'.nDeg.getD t 0 ≤ S.nDeg.getD t 0 := hI.deg
    have hdeg3 : 3 ≤ S'.nDeg.getD t 0 := hI.deg3
    have hsize : S'.nSize.getD t 0 ≤ S.nSize.getD t 0 := hI.size
    have hkeep : MuKeep N0 t S S' := hI.keep
    have hLbl : Lb'.length = bf.s + 1 := by rw [hI.len, List.length_replicate]
    have hround : S'.nDeg.getD t 0 ≤ 3 ∨ ∀ m, MuBelow S t (m + 1) → MuBelow S' t m :=
      hch.imp id (fun hE m hm => hE.round_below hCS hm)
    clear hI hch
    sep_apply (list_join bf.aP (xs := S.childArena t)
      (ys := List.drop (S.childArena t).length A) rfl)
    sep_apply (Assn.list_le_block (a := bf.aP) (n := bf.d)
      (l := S.childArena t ++ List.drop (S.childArena t).length A) (by simp; wr_omega))
    sep_apply (Assn.list_le_block (a := bf.pP) (n := 2 * bf.s) (l := pb') (by wr_omega))
    sep_apply (Assn.list_le_block (a := bf.vbP) (n := bf.s) (l := vb') (by wr_omega))
    sep_apply (Assn.list_le_block (a := bf.cbP) (n := bf.d) (l := cls) (by wr_omega))
    sep_apply (Assn.list_le_block (a := bf.sbP) (n := bf.s + 1) (l := sb') (by wr_omega))
    sep_apply (Assn.list_le_block (a := bf.chP) (n := bf.s + 1) (l := chb') (by wr_omega))
    sep_apply (Assn.list_le_block (a := bf.lastP) (n := bf.s + 1) (l := Lb') hLbl)
    sep_apply (MuBuf.assn_eq bf).symm
    sep_step
  · exact hV.hg_valid
