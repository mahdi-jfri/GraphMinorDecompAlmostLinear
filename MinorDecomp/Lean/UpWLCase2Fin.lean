module

public import MinorDecomp.Lean.UpWLCase2Math
public import MinorDecomp.Lean.UpWLWork
public import MinorDecomp.Lean.SBDSplitPartition
public import MinorDecomp.Lean.SmallAdhesionMain
public import MinorDecomp.Lean.DownWLMain
import MinorDecomp.Wram.FastArithHook

/-!
# The end of Case 2 of Main Lemma 4.4 as a program

After Lemma 10.1 on `torso(p)` with `A = {e_t}`, the program `upC2Fin`
reads its result `v` and runs one of the three cases:

* `v = 1`, a multiplicity-`3`-violator in the array at `mP` (Case 2.3): split `p` by its first
  two hyperedges (Lemma 8.2, `sbdSplit`);
* `v = 2`, no parts (Case 2.1): mark `t` in `ps`, so that it joins `P`;
* `v = |Es| + 2 ≥ 3` (Case 2.2): write the ends `0, 1` of the part `[e_t]` in front of the ends
  `pwEnds 1 Es` that Lemma 10.1 left after them, and run the implicit split of Lemma 8.4
  (`sbdSplitPartitionImplicit`) on `e_t :: Es.flatten`, which Lemma 10.1 left in the array at
  `aP`.

Each case is a step of the loop (`UpStepOk`, from `UpWLCase2Math.lean` and `UpWLStepMath.lean`).
The splits use at most `upRoom2` new entries of each array of the store, and their time is at
most `upFinCost`, a bound in `k` and `s'`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState DownWL HGraph

/-- The room in the store for the splits of Case 2: `6 r A + 2 A + 2·2^{2k} + 10` new entries,
with `A = 1 + 2^{2k} T` the bound on the listed hyperedges. -/
@[expose] def upRoom2 (wd : UpWd) : ℕ := 6 * (wd.AM * wd.r) + 2 * wd.AM + 2 * wd.L + 10

/-- The time of the end of Case 2: the larger of the two splits, and a constant. -/
@[expose] def upFinCost (wd : UpWd) : ℕ :=
  3400 * (wd.AM * (wd.r + 1) + 1) + 4000 * wd.L + 1700 * (2 * (wd.r + 1) + 1) + 8000

/-- The node `t` is active, internal, and outside `P`: the loop runs a step on it. -/
@[expose] def UpNeedsStep (S0 S : SBDState) (ps : List ℕ) (t : ℕ) : Prop :=
  t < S.capN ∧ S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0 ∧ t ∉ upP S0 S ps

/-- **The facts of Case 2** for the node `t = q[i]`: the invariant of the loop, `t` needs a step,
the torso of its parent has at least `2^{2k} + 2` hyperedges, the work areas at `wdP` with
`E = capE`, room `M` in the store with `M ≥ 3 (2k + 1) |E(G)| + upRoom2`, and the addresses. -/
structure UpC2Ctx (w : ℕ) (G : HGraph ℕ ℕ) (L : SBDLayout) (k s : ℕ) (S0 : SBDState)
    (q : List ℕ) (i : ℕ) (S : SBDState) (ps : List ℕ) (wd : UpWd) (wdP E M psP : ℕ) : Prop where
  inv : UpLoopInv G k s S0 q i S ps
  top : S0.IsTopOrder q
  todo : UpNeedsStep S0 S ps (q.getD i 0)
  big : wd.lim ≤ S.nDeg.getD (S.parNode (q.getD i 0)) 0
  k1 : 1 ≤ k
  ok : wd.Ok w k s wdP E
  capE : S.hg.capE = E
  caps : DwCaps w S M
  room : saBound k G + upRoom2 wd ≤ M
  addrs : L.AddrsOk S w
  psW : psP + S.capN < 2 ^ w

/-- The sizes of the work areas that the splits ask for. -/
lemma UpWd.Ok.sizes {wd : UpWd} {w k s wdP E : ℕ} (h : wd.Ok w k s wdP E) (hk : 1 ≤ k) :
    1 ≤ wd.T ∧ 4 ≤ wd.L ∧ wd.L ≤ wd.AM ∧ wd.AM * wd.r ≤ wd.nvS ∧ 2 * wd.r ≤ wd.AM * wd.r ∧
      wd.L * wd.T + 1 = wd.AM ∧ wd.r = 2 * k ∧ wd.lim = wd.L + 2 := by
  have hL : wd.L = 2 ^ (2 * k) := by unfold UpWd.L; rw [h.k_eq]
  have hL4 : 4 ≤ wd.L := by
    rw [hL]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
  have hs1 : 1 ≤ wd.s1 := by
    rw [h.s1_eq]; unfold upBound
    have : 1 ≤ 2 * k * (2 ^ (2 * k) + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    wr_omega
  have hT : 1 ≤ wd.T := by
    rw [h.T_eq]; have := Nat.one_le_pow wd.r wd.s1 hs1; wr_omega
  have hAM : wd.AM = 1 + wd.L * wd.T := rfl
  have hLT : wd.L ≤ wd.L * wd.T := Nat.le_mul_of_pos_right _ hT
  have hnv : wd.AM * wd.r ≤ wd.nvS := by
    unfold UpWd.nvS UpWd.niS
    rw [Nat.mul_comm wd.r]
    exact Nat.mul_le_mul_right _ (by wr_omega)
  have h2 : 2 * wd.r ≤ wd.AM * wd.r := Nat.mul_le_mul_right _ (by wr_omega)
  exact ⟨hT, hL4, by wr_omega, hnv, h2, by wr_omega, h.r_eq, by rw [h.lim_eq, hL]⟩

wram_def upC2Fin (splitP partP : ℕ) (sbdDescP, t, p, v, psP, wdP) {
  vOutP := mem[wdP + 18]
  bdOutP := mem[wdP + 19]
  gbP := mem[wdP + 36]
  tcP := mem[wdP + 37]
  mo1P := mem[wdP + 38]
  ohP := mem[wdP + 40]
  o2P := mem[wdP + 41]
  om2P := mem[wdP + 42]
  mP := mem[wdP + 23]
  aP := mem[wdP + 10]
  offP := mem[wdP + 30]
  nodeOutP := mem[wdP + 35]
  mo2P := mem[wdP + 39]
  if v == 1 {
    z := splitP(sbdDescP, p, mP, 2, vOutP, bdOutP, gbP, tcP, mo1P, ohP, o2P, om2P)
  } else {
    if v == 2 {
      mem[psP + t] := 1
    } else {
      mem[offP] := 0
      mem[offP + 1] := 1
      n := v - 1
      z := partP(sbdDescP, p, offP, aP, n, nodeOutP, vOutP, bdOutP, gbP, tcP, mo1P, mo2P, ohP,
        o2P, om2P)
    }
  }
  return 0
}

/-- The input of `upC2Fin`: the loop's data, the work areas, the room `M`, and the output of
Lemma 10.1: the result `v`, the parts `Es` with the rest `ar` of the array at `aP`, the array `mb`
of the violator, the two cells at `offP` and the array `fo` of the ends after them. -/
structure UpC2FIn where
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
  v : ℕ
  Es : List (List ℕ)
  ar : List ℕ
  mb : List ℕ
  o0 : ℕ
  o1 : ℕ
  fo : List ℕ

/-- **The end of Case 2.** From the output of Lemma 10.1 on `torso(p)` with `A = {e_t}`, for
`t = q[i]` and its parent `p`, `upC2Fin` takes a step of the loop (`UpStepOk`) with at most
`upRoom2` new entries in each array of the store. -/
@[expose] def upC2FinSpec (w : ℕ) : Spec UpC2FIn where
  pre := fun x args => ⨆ (psP : ℕ) (wdP : ℕ),
    ⌜args = [x.L.descP, x.q.getD x.i 0, x.S.parNode (x.q.getD x.i 0), x.v, psP, wdP] ∧
      UpC2Ctx w x.G x.L x.k x.s x.S0 x.q x.i x.S x.ps x.wd wdP x.E x.M psP ∧
      Kp101Out x.S.hg.toHGraph (kpR x.S.eToH x.S.hNode (x.S.parNode (x.q.getD x.i 0))) x.wd.s1
        x.k 3 x.wd.T [x.S.hTorsoE.getD (x.S.parHalf (x.q.getD x.i 0)) 0] x.v x.Es x.mb ∧
      (x.v ≠ 1 → x.fo.take x.Es.length = pwEnds 1 x.Es) ∧
      x.ar.length + x.Es.flatten.length = x.wd.L * x.wd.T + x.wd.T ∧ x.mb.length = 4 ∧
      x.fo.length = x.wd.L * x.wd.T⌝ *
    sbdAssn x.L x.S * Assn.list psP x.ps * Assn.list wdP x.wd.desc *
    x.wd.areasK x.E (x.S.hTorsoE.getD (x.S.parHalf (x.q.getD x.i 0)) 0) (x.Es.flatten ++ x.ar)
      x.mb x.o0 x.o1 x.fo
  post := fun x args r => ⨆ (psP : ℕ) (wdP : ℕ) (S' : SBDState) (ps' : List ℕ),
    ⌜args = [x.L.descP, x.q.getD x.i 0, x.S.parNode (x.q.getD x.i 0), x.v, psP, wdP] ∧ r = 0 ∧
      UpStepOk x.G x.k x.s x.S0 x.q x.i x.S x.ps S' ps' 0 ∧ DwRes x.L w x.S (upRoom2 x.wd) S' ∧
      ps'.length = x.ps.length⌝ *
    sbdAssn x.L S' * Assn.list psP ps' * Assn.list wdP x.wd.desc * x.wd.areas x.E

/-- A cell and the list after it, split after the first `l1.length + 1` words. -/
lemma cell_list_split (a x : ℕ) (l1 l2 : List ℕ) :
    (a ↦ x) * Assn.list (a + 1) (l1 ++ l2) =
      Assn.list a (x :: l1) * Assn.list (a + 1 + l1.length) l2 := by
  rw [Assn.list_append, Assn.list_cons, mul_assoc]

/-- Two cells and the list after them, split after the first `n + 2` words. -/
lemma cells_list_split (a x y : ℕ) (l : List ℕ) {n : ℕ} (hn : n ≤ l.length) :
    (a ↦ x) * (a + 1 ↦ y) * Assn.list (a + 2) l =
      Assn.list a (x :: y :: l.take n) * Assn.list (a + 2 + n) (l.drop n) := by
  have e : l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
  conv_lhs => rw [e]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]
  simp only [Assn.list_cons, mul_assoc, Nat.add_assoc]

/-- A list split after its first `n` words. -/
lemma list_take_drop_eq (a : ℕ) (l : List ℕ) {n : ℕ} (hn : n ≤ l.length) :
    Assn.list a l = Assn.list a (l.take n) * Assn.list (a + n) (l.drop n) := by
  have e : l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
  conv_lhs => rw [e]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

/-- The buffers of Lemma 8.4 as atoms. -/
lemma sbdSplitPartBufAssn_eq (I : SplitPartIn)
    (offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P mo2P ohP o2P om2P : ℕ)
    (nodeOut' vOut' bdOut' gBdOut' touched' mapOut1' mapOut2' : List ℕ)
    (a0' a1' b0' b1' c0' c1' : ℕ) :
    sbdSplitPartBufAssn I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P mo2P ohP o2P om2P
      nodeOut' vOut' bdOut' gBdOut' touched' mapOut1' mapOut2' a0' a1' b0' b1' c0' c1' =
    Assn.list offP I.off * Assn.list edgesP I.edges * Assn.list nodeOutP nodeOut' *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * Assn.list gBdOutP gBdOut' *
    Assn.list tcP touched' * Assn.list mo1P mapOut1' * Assn.list mo2P mapOut2' *
    (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') * (om2P ↦ c0') *
    (om2P + 1 ↦ c1') := rfl

@[irreducible] private def finHold (A : Assn) : Assn := A
private lemma finHold_eq (A : Assn) : finHold A = A := by unfold finHold; rfl

private lemma SE.fin_repack {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs Hs' : List Assn} (heq : Hs.prod = Hs'.prod) {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l c Hs' s Q) : SE w p names l c Hs s Q := by
  unfold SE at h ⊢; rwa [heq]

private lemma fin_rot4 (a1 a2 a3 a4 : Assn) :
    a1 * (a2 * (a3 * a4)) = a3 * finHold (a1 * (a2 * a4)) := by
  rw [finHold_eq]; ac_rfl

private lemma wd_desc_len (wd : UpWd) : wd.desc.length = 43 := rfl

local macro "wd_load " v:ident ", " val:term : tactic =>
  `(tactic| (
    sep_step
    rename_i hEq
    change $v = $val at hEq
    subst hEq))

private lemma areasK_pack_v1 (wd : UpWd) (E a0 : ℕ) (la lm : List ℕ) (o0 o1 : ℕ) (lf : List ℕ) :
    wd.areasK E a0 la lm o0 o1 lf =
      Assn.list wd.mP lm * wd.sharedBufs * wd.splitCommonBufs *
      finHold ((wd.aP ↦ a0) * Assn.list (wd.aP + 1) la * (wd.offP ↦ o0) * ((wd.offP + 1) ↦ o1) *
        Assn.list (wd.offP + 2) lf * wd.kpOnlyBufs E * wd.partOnlyBufs) := by
  rw [wd.areasK_parts, finHold_eq]; ac_rfl

private lemma areasK_pack_v3 (wd : UpWd) (E a0 : ℕ) (la lm : List ℕ) (o0 o1 : ℕ) (lf : List ℕ) :
    wd.areasK E a0 la lm o0 o1 lf =
      (wd.aP ↦ a0) * Assn.list (wd.aP + 1) la * (wd.offP ↦ o0) * ((wd.offP + 1) ↦ o1) *
      Assn.list (wd.offP + 2) lf * wd.sharedBufs * wd.splitCommonBufs * wd.partOnlyBufs *
      finHold (Assn.list wd.mP lm * wd.kpOnlyBufs E) := by
  rw [wd.areasK_parts, finHold_eq]; ac_rfl

set_option maxHeartbeats 1200000 in
theorem upC2Fin_meets {w : ℕ} {pr : Program} {f splitP partP : ℕ}
    (hp : pr.procs[f]? = some (upC2Fin splitP partP))
    (hsplit : Meets w pr splitP ((sbdSplitSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.2.2.1.hg.toHGraph x.2.2.2.2.1 + 2200))
    (hpart : Meets w pr partP ((sbdSplitPartitionImplicitSpec w).withCost fun I _ =>
      3400 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 2350)) :
    Meets w pr f ((upC2FinSpec w).withCost fun x _ => upFinCost x.wd) := by
  sep_enter ⟨G, L, k, s, S0, q, i, S, ps, wd, E, M, v, Es, ar, mb, o0, o1, fo⟩ with hC hkp hfo
    hal hmb hfol
  obtain ⟨hJ, hq, ⟨ht_lt, ht_act, ht_int, htP⟩, hbig, hk1, hOk, hE, hcap, hroom, hAd, hpsW⟩ := hC
  subst hE
  obtain ⟨hT1, hL4, hLAM, hnv, h2r, hAMe, hr, hlim⟩ := hOk.sizes hk1
  have hVA := hJ.va
  have hV := hVA.1
  have hpsl : ps.length = S.capN := hJ.ps_len
  wr_set t := q.getD i 0 with ht_def
  let tN : S.ActiveNode := ⟨t, ht_lt, ht_act⟩
  have ht2 : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN ht_int
  have htr : t ≠ S.root := fun h => htP (h ▸ hJ.inv.root)
  have hpP : S.parNode t ∈ upP S0 S ps := hJ.par_mem hq ht_def.symm ht2 htP
  obtain ⟨hp_lt, hp_act⟩ := hJ.inv.act _ hpP
  let pN : S.ActiveNode := ⟨S.parNode t, hp_lt, hp_act⟩
  have hpd : 2 ≤ S.activeTree.degree pN := hJ.inv.int pN hpP
  have hp_int : S.nIsLeaf.getD (S.parNode t) 0 = 0 := (hV.two_le_degree_iff pN).mp hpd
  obtain ⟨-, heT, -⟩ := hV.parHalf_edge tN pN htr rfl hpd
  have hadh := hJ.inv.adh
  have hrk : ∀ e ∈ S.hg.toHGraph.edges, (S.hg.toHGraph.inc e).card ≤ wd.r := fun e he =>
    (card_inc_le_of_rank (arena_rank_le hVA) he).trans (by wr_omega)
  have hR := hV.edgesIn_kpR_eq pN hpd
  have hTE : ∀ e ∈ S.torsoEdgeSet (S.parNode t), e ∈ S.hg.toHGraph.edges := fun e he => by
    rw [← hR] at he; exact (mem_edgesIn.mp he).1
  have hnsz : S.nSize.getD (S.parNode t) 0 ≤ saBound k G :=
    hVA.nSize_le hp_lt hp_act hp_int hadh
  have hvdeg : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 ≤ S.hg.capI := fun lv hlv =>
    vDeg_le_capI' hV.hg_valid hlv
  have hbW := hOk.big
  unfold UpWd.big at hbW
  have hcN := hcap.nCap; have hcTE := hcap.teCap; have hcA := hcap.aCap; have hcV := hcap.vCap
  have hcE := hcap.eCap; have hcI := hcap.iCap; have hwN := hcap.wN; have hwTE := hcap.wTE
  have hwA := hcap.wA; have hwV := hcap.wV; have hwNum := hcap.wNum; have hwTot := hcap.wTot
  have hwI := hcap.wI; have hwM := hcap.wM
  unfold upRoom2 at hroom
  have hwdW := hOk.wdW
  have hmPW := hOk.mPW; have haPW := hOk.aPW; have hoffW := hOk.offPW
  have hnoW := hOk.nodeOutPW; have hmo2W := hOk.mo2PW
  have hvOW := hOk.vOutPW; have hbdOW := hOk.bdOutPW; have hgbW := hOk.gbPW
  have htcW := hOk.tcPW; have hmo1W := hOk.mo1PW; have hohW := hOk.ohPW; have ho2W := hOk.o2PW
  have hom2W := hOk.om2PW
  have hWDL : wd.desc.length = 43 := wd_desc_len wd
  -- Read all 13 descriptor fields directly from `Assn.list wdP wd.desc` at index 0 (`Hs` = 2 atoms!)
  apply SE.fin_repack (Hs' :=
    [Assn.list wdP wd.desc,
     finHold (sbdAssn L S * (Assn.list psP ps *
       wd.areasK S.hg.capE (S.hTorsoE.getD (S.parHalf t) 0) (Es.flatten ++ ar) mb o0 o1 fo))])
    (by simp only [List.prod_cons, List.prod_nil, mul_one]; exact fin_rot4 _ _ _ _)
  wd_load vOutP, wd.vOutP; wd_load bdOutP, wd.bdOutP; wd_load gbP, wd.gbP
  wd_load tcP, wd.tcP; wd_load mo1P, wd.mo1P; wd_load ohP, wd.ohP
  wd_load o2P, wd.o2P; wd_load om2P, wd.om2P; wd_load mP, wd.mP
  wd_load aP, wd.aP; wd_load offP, wd.offP; wd_load nodeOutP, wd.nodeOutP
  wd_load mo2P, wd.mo2P
  apply SE.fin_repack (Hs' :=
    [sbdAssn L S, Assn.list psP ps, Assn.list wdP wd.desc,
     wd.areasK S.hg.capE (S.hTorsoE.getD (S.parHalf t) 0) (Es.flatten ++ ar) mb o0 o1 fo])
    (by simp only [List.prod_cons, List.prod_nil, mul_one]; exact (fin_rot4 _ _ _ _).symm)
  sep_step
  · -- `v = 1`: a violator (Case 2.3). Unpack ONLY the 12 `sbdSplit` atoms!
    have hv1 : v = 1 := by simpa using hcond
    obtain ⟨-, hnd, hviol, hmR⟩ : v = 1 ∧ mb.Nodup ∧ S.hg.toHGraph.IsMultViolator 3 mb.toFinset ∧
        ∀ e ∈ mb, e ∈ kpR S.eToH S.hNode (S.parNode t) := by
      rcases hkp with h | h
      · exact h
      · wr_omega
    sep_apply (areasK_pack_v1 wd S.hg.capE (S.hTorsoE.getD (S.parHalf t) 0) (Es.flatten ++ ar) mb o0 o1 fo)
    sep_apply wd.sharedBufs_eq
    sep_apply wd.splitCommonBufs_eq
    have l6 : wvOut.length = wd.nvS := by assumption
    have l7 : wbdOut.length = wd.nvS := by assumption
    have l17 : wgb.length = wd.nvS := by assumption
    have l18 : wtc.length = 2 * wd.nvS := by assumption
    have l19 : wmo1.length = wd.AM := by assumption
    have hmb2 : (mb.take 2).length = 2 := by simp [hmb]
    sep_apply (list_take_drop_eq wd.mP mb (n := 2) (by wr_omega))
    have hCe : ∀ e ∈ mb.take 2, e ∈ S.hg.toHGraph.edges := fun e he =>
      hviol.1 (List.mem_toFinset.mpr (List.mem_of_mem_take he))
    have hCT : ∀ e ∈ mb.take 2, e ∈ S.torsoEdgeSet (S.parNode t) := fun e he => by
      rw [← hR]; exact mem_edgesIn.mpr ⟨hCe e he, hmR e (List.mem_of_mem_take he)⟩
    have hCnd : (mb.take 2).Nodup := hnd.sublist (List.take_sublist _ _)
    have hsumC : ((mb.take 2).map fun e => (S.hg.toHGraph.inc e).card).sum ≤ 2 * wd.r := by
      have := sum_card_le_of_rank (fun e he => hrk e (hCe e he))
      rw [hmb2] at this; exact this
    have hlamC := lam_le_sumC S.hg.toHGraph hCe
    have hwk : edgeSetWork S.hg.toHGraph (mb.take 2) ≤ 2 * (wd.r + 1) + 1 := by
      have := edgeSetWork_le_of_rank (fun e he => hrk e (hCe e he)); rw [hmb2] at this; exact this
    have hvd2 : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + (mb.take 2).length + 3 < 2 ^ w :=
      fun lv hlv => by have := hvdeg lv hlv; wr_omega
    sep_step from (G, L, S, S.parNode t, mb.take 2, wvOut, wbdOut, wgb, wtc, wmo1)
    have hSp : IsSplitState S S' (S.parNode t) (mb.take 2) mapOut' := by assumption
    have hVA' : S'.ValidAdh G := by assumption
    have hok := hJ.chip_ok hq (tN := tN) (pN := pN) ht_def.symm ht2 htP rfl hpd hnd hviol hmR hSp
      hVA'
    have hRes : DwRes L w S (6 * (wd.AM * wd.r) + 2 * wd.AM + 2 * wd.L + 10) S' := by
      refine ⟨‹L.AddrsOk S' w›, hSp.capTE_eq, hSp.capA_eq, ‹_›, ‹_›, ‹_›, by wr_omega, by wr_omega,
        by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hSp.capN_eq⟩
    sep_apply (list_take_drop_eq wd.mP mb (n := 2) (by wr_omega)).symm
    sep_apply (wd.le_sharedBufs (wvOut := vOut') (wbdOut := bdOut') ⟨by wr_omega, by wr_omega⟩)
    sep_apply (wd.le_splitCommonBufs (wgb := gBdOut') (wtc := touched') (wmo1 := mapOut')
      (wc0 := a0') (wc1 := a1') (wd0 := b0') (wd1 := b1') (wg0 := c0') (wg1 := c1')
      ⟨by wr_omega, by wr_omega, by wr_omega⟩)
    sep_apply (areasK_pack_v1 wd S.hg.capE (S.hTorsoE.getD (S.parHalf t) 0) (Es.flatten ++ ar) mb o0 o1 fo).symm
    sep_apply (wd.le_areas (E := S.hg.capE) ⟨by simp only [List.length_append]; wr_omega, hmb,
      hfol⟩)
    sep_run
    unfold upFinCost; wr_omega
  · have hv1 : v ≠ 1 := by simpa using hcond
    obtain ⟨hv2, hK, hEs, hL⟩ : v = Es.length + 2 ∧
        KpInv S.hg.toHGraph (kpR S.eToH S.hNode (S.parNode t)) wd.s1 k wd.T
          [S.hTorsoE.getD (S.parHalf t) 0] Es ∧
        (∀ E ∈ Es, S.hg.toHGraph.IsKWellLinked k E.toFinset) ∧
        S.hg.toHGraph.IsKWellLinked k (kpLast S.hg.toHGraph (kpR S.eToH S.hNode (S.parNode t))
          [S.hTorsoE.getD (S.parHalf t) 0] Es) := by
      rcases hkp with h | h
      · wr_omega
      · exact h
    sep_step
    · -- `v = 2`: no parts (Case 2.1). `wd.areasK` stays COMPLETELY FOLDED! (`Hs` = 4 atoms!)
      have hv2' : v = 2 := by simpa using hcond_1
      have hEs0 : Es = [] := List.length_eq_zero_iff.mp (by wr_omega)
      subst hEs0
      have hok := hJ.kp_insert_ok hq (tN := tN) (pN := pN) ht_def.symm ht2 htP rfl hL
      have hRes : DwRes L w S (6 * (wd.AM * wd.r) + 2 * wd.AM + 2 * wd.L + 10) S :=
        (DwRes.init hAd).mono (Nat.zero_le _)
      sep_step
      sep_apply (wd.le_areas (E := S.hg.capE) ⟨by simp only [List.length_append]; wr_omega, hmb,
        hfol⟩)
      sep_run
      unfold upFinCost; wr_omega
    · -- `v ≥ 3`: the parts of Case 2.2. Unpack ONLY the 18 partition atoms!
      have hv3 : v ≠ 2 := by simpa using hcond_1
      have hEs1 : 1 ≤ Es.length := by wr_omega
      wr_set e_t := S.hTorsoE.getD (S.parHalf t) 0 with he_t
      have hlam : S.hg.toHGraph.lam [e_t].toFinset ≤ 2 * k := by
        have := arena_lam_singleton_le hVA (hTE e_t heT)
        have e : [e_t].toFinset = {e_t} := rfl
        rw [e]; wr_omega
      have hEsL : Es.length + 1 ≤ wd.L := by
        have h1 := hK.length_add_one_le
        have h2 : 2 ^ S.hg.toHGraph.lam [e_t].toFinset ≤ 2 ^ (2 * k) :=
          Nat.pow_le_pow_right (by norm_num) hlam
        have h3 : wd.L = 2 ^ (2 * k) := by unfold UpWd.L; rw [hOk.k_eq]
        wr_omega
      have hflat : Es.flatten.length ≤ wd.L * wd.T := by
        have h1 := hK.flatten_length_le
        have h2 : Es.length * wd.T ≤ wd.L * wd.T := Nat.mul_le_mul_right _ (by wr_omega)
        wr_omega
      have hEsLT : Es.length ≤ wd.L * wd.T := by
        have : wd.L ≤ wd.L * wd.T := Nat.le_mul_of_pos_right _ hT1
        wr_omega
      obtain ⟨hCSR, hnd, hsub, hsl, hlt⟩ := hV.kp_part_pre pN hpd heT hK
      have hedL : (e_t :: Es.flatten).length ≤ wd.AM := by simp only [List.length_cons]; wr_omega
      have hlt' : Es.flatten.length + 1 < S.nDeg.getD (S.parNode t) 0 := by
        simp only [List.length_cons] at hlt; exact hlt
      have hedE : ∀ e ∈ e_t :: Es.flatten, e ∈ S.hg.toHGraph.edges := fun e he => hTE e (hsub e he)
      have hsumE : ((e_t :: Es.flatten).map fun e => (S.hg.toHGraph.inc e).card).sum ≤
          wd.AM * wd.r := by
        have h1 := sum_card_le_of_rank (fun e he => hrk e (hedE e he))
        exact h1.trans (Nat.mul_le_mul_right _ hedL)
      have hwk : edgeSetWork S.hg.toHGraph (e_t :: Es.flatten) ≤ wd.AM * (wd.r + 1) + 1 := by
        have h1 := edgeSetWork_le_of_rank (fun e he => hrk e (hedE e he))
        exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hedL) _)
      have hfoT : fo.take Es.length = pwEnds 1 Es := hfo hv1
      sep_apply (areasK_pack_v3 wd S.hg.capE e_t (Es.flatten ++ ar) mb o0 o1 fo)
      sep_apply wd.sharedBufs_eq
      sep_apply wd.splitCommonBufs_eq
      sep_apply wd.partOnlyBufs_eq
      have l16 : wnodeOut.length = wd.L := by assumption
      have l6 : wvOut.length = wd.nvS := by assumption
      have l7 : wbdOut.length = wd.nvS := by assumption
      have l17 : wgb.length = wd.nvS := by assumption
      have l18 : wtc.length = 2 * wd.nvS := by assumption
      have l19 : wmo1.length = wd.AM := by assumption
      have l20 : wmo2.length = wd.AM := by assumption
      sep_step; sep_step; sep_step; sep_step; sep_step
      sep_apply (cell_list_split wd.aP e_t Es.flatten ar)
      sep_apply (cells_list_split wd.offP 0 1 fo (n := Es.length) (by wr_omega))
      rw [hfoT]
      sep_apply (sbdSplitPartBufAssn_eq ⟨G, L, S, S.parNode t, 0 :: 1 :: pwEnds 1 Es,
        e_t :: Es.flatten, Es.length + 1, wnodeOut, wvOut, wbdOut, wgb, wtc, wmo1, wmo2⟩ wd.offP
        wd.aP wd.nodeOutP wd.vOutP wd.bdOutP wd.gbP wd.tcP wd.mo1P wd.mo2P wd.ohP wd.o2P wd.om2P
        wnodeOut wvOut wbdOut wgb wtc wmo1 wmo2 wc0 wc1 wd0 wd1 wg0 wg1).symm
      have hn : v - 1 = Es.length + 1 := by wr_omega
      have hoffE : wd.offP + ((pwEnds 1 Es).length + 1 + 1) < 2 ^ w := by
        rw [length_pwEnds]; wr_omega
      have hAM1 : wd.L * wd.T + 1 = wd.AM := by unfold UpWd.AM; wr_omega
      have hvd3 : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + 2 * (Es.flatten.length + 1) +
          2 * (Es.length + 1 + 1) + 3 < 2 ^ w :=
        fun lv hlv => by have := hvdeg lv hlv; wr_omega
      sep_step
      rw [hn]
      sep_step from (⟨G, L, S, S.parNode t, 0 :: 1 :: pwEnds 1 Es, e_t :: Es.flatten,
        Es.length + 1, wnodeOut, wvOut, wbdOut, wgb, wtc, wmo1, wmo2⟩ : SplitPartIn)
      have hPost : SplitPartPost ⟨G, L, S, S.parNode t, 0 :: 1 :: pwEnds 1 Es, e_t :: Es.flatten,
          Es.length + 1, wnodeOut, wvOut, wbdOut, wgb, wtc, wmo1, wmo2⟩ S' nodeOut' z :=
        by assumption
      have hst := hPost.steps
      have hst' : (S.nDeg.getD (S.parNode t) 0 - (e_t :: Es.flatten).length = 1 ∧
          SplitChain G S (S.parNode t) (csrBigParts (0 :: 1 :: pwEnds 1 Es) (e_t :: Es.flatten)
            (Es.length + 1)) S') ∨
        ∃ (S1 : SBDState) (mapOut1 : List ℕ),
          IsSplitState S S1 (S.parNode t) (e_t :: Es.flatten) mapOut1 ∧ S1.ValidAdh G ∧
          (e_t :: Es.flatten).length ≤ mapOut1.length ∧
          SplitChain G S1 S.nodeNext
            (csrBigParts (0 :: 1 :: pwEnds 1 Es) (mapOut1.take (e_t :: Es.flatten).length)
              (Es.length + 1)) S' := by
        rcases hst with ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inl h
        · exact Or.inr h
      have hdeg3 : Es.length + 3 ≤ S.nDeg.getD (S.parNode t) 0 := by wr_omega
      have hok := hJ.kp_parts_ok hq (tN := tN) (pN := pN) ht_def.symm ht2 htP rfl rfl hK hEs hL
        hdeg3 hst' hPost.validAdh'
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := hPost.room
      have hRes : DwRes L w S (6 * (wd.AM * wd.r) + 2 * wd.AM + 2 * wd.L + 10) S' := by
        refine ⟨‹L.AddrsOk S' w›, r2, r3, r4, r5, r6, by simp only at r7 ⊢; wr_omega,
          by simp only at r8 ⊢; wr_omega, by simp only at r9 ⊢; wr_omega, by simp only at r10 ⊢; wr_omega,
          by simp only at r11 ⊢; wr_omega, by simp only at r12 ⊢; wr_omega,
          by simp only at r13 ⊢; wr_omega, by simp only at r14 ⊢; wr_omega, r1⟩
      sep_apply (sbdSplitPartBufAssn_eq ⟨G, L, S, S.parNode t, 0 :: 1 :: pwEnds 1 Es,
        e_t :: Es.flatten, Es.length + 1, wnodeOut, wvOut, wbdOut, wgb, wtc, wmo1, wmo2⟩ wd.offP
        wd.aP wd.nodeOutP wd.vOutP wd.bdOutP wd.gbP wd.tcP wd.mo1P wd.mo2P wd.ohP wd.o2P wd.om2P
        nodeOut' vOut' bdOut' gBdOut' touched' mapOut1' mapOut2' a0' a1' b0' b1' c0' c1')
      rw [← hfoT]
      sep_apply (cells_list_split wd.offP 0 1 fo (n := Es.length) (by wr_omega)).symm
      sep_apply (cell_list_split wd.aP e_t Es.flatten ar).symm
      sep_apply (wd.le_sharedBufs (wvOut := vOut') (wbdOut := bdOut') ⟨by wr_omega, by wr_omega⟩)
      sep_apply (wd.le_splitCommonBufs (wgb := gBdOut') (wtc := touched') (wmo1 := mapOut1')
        (wc0 := a0') (wc1 := a1') (wd0 := b0') (wd1 := b1') (wg0 := c0') (wg1 := c1')
        ⟨by wr_omega, by wr_omega, by wr_omega⟩)
      sep_apply (wd.le_partOnlyBufs (wnodeOut := nodeOut') (wmo2 := mapOut2')
        ⟨by have := hPost.nodeOut_len; simp only at this; wr_omega, by wr_omega⟩)
      sep_apply (areasK_pack_v3 wd S.hg.capE e_t (Es.flatten ++ ar) mb 0 1 fo).symm
      sep_apply (wd.le_areas (E := S.hg.capE) ⟨by simp only [List.length_append]; wr_omega, hmb,
        hfol⟩)
      sep_run
      unfold upFinCost; wr_omega

end MinorDecomp
