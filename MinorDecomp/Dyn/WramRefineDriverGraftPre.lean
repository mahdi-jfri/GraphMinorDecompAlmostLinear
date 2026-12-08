module

public import MinorDecomp.Dyn.WramRefineDriverMid
public import MinorDecomp.Dyn.WramRefineDriverGraft

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# The precondition of the graft, from the front and the middle of `refRefine`

Step 6 of `refRefine` calls the graft (`refGraftStage`), whose pre is `RefGraftPre`. This file
builds that pre from what the earlier steps give: the input facts of `refRefine`, the closure
`X` of the closure DP with its marks, the torso graph `G` with the shallow decomposition `D_s`
(`RefFrontOut`), and the expansion and the search (`refRefineMidSpec`).

* `refDs_flatInput`, `refDs_isRootedTD`: the decomposition that the graft reads is `D_s` with its
  bags mapped to the names of the vertices of the graph by `xToV`. The arrays of `D_s` hold it in
  the input format of the expansion, and it is a tree decomposition of the torso of `X`.
* `refMs_le`, `refDs_height_le`: `D_s` has at most `14 M (|X| + 1)` nodes and height at most
  `24 log (M (|X| + 1)) + 25`. Both come from the bound `leanBudget_linear_of_simple_tw` on the
  lean algorithm, since the torso graph is simple and has treewidth at most `2k + 1`.
* `refGraft_room`: the free slots have room for the new nodes, by the size of `dynCap`.
* `refGraftPre_of_stages`: the pre of the graft.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp
open scoped Classical

section RefGraftPreOf

/-- An entry of a list without repeats names its place: `getD` is one to one below the length. -/
lemma refGetD_inj {l : List ℕ} (hnd : l.Nodup) {a b : ℕ} (ha : a < l.length) (hb : b < l.length)
    (h : l.getD a 0 = l.getD b 0) : a = b := by
  rw [List.getD_eq_getElem _ 0 ha, List.getD_eq_getElem _ 0 hb] at h
  exact (hnd.getElem_inj_iff).mp h

/-- **The arrays of `D_s` hold the mapped decomposition in the input format of the expansion.**
The shallow stage writes `D_s` in the output format (`FlatOutTDMatches`), and the expansion stage
maps its bags by `xToV` in place (`RemapAllInv`). The links are the same in both formats, except
that the output format leaves the parent of the root out, which the shallow stage writes as
`capOut`. The sizes of the bags stay the same, since `xToV` has no repeats. -/
lemma refDs_flatInput {ms capOut B : ℕ} {D : RootedTD (Fin ms)} {out : RcOutTD}
    {bagF xToV : List ℕ} {H : SimpleGraph ℕ}
    (hD : D.IsRootedTD H (Finset.range xToV.length)) (hnd : xToV.Nodup)
    (hW : ∀ r : Fin ms, (D.bag r).card ≤ B)
    (hroot : out.outPar.getD D.tree.root.1 capOut = capOut)
    (hflat : FlatOutTDMatches D out capOut B)
    (hremap : RemapAllInv capOut B ms out.outBag bagF xToV (refBagOf D) ms) :
    FlatInputTDMatches (refMapTD D fun a => xToV.getD a 0) B capOut out.outPar out.outLeft
      out.outRight out.outBL bagF := by
  obtain ⟨hms, hparL, hleftL, hrightL, hblL, -, hnode⟩ := hflat
  obtain ⟨hbagL, hrows, -⟩ := hremap
  refine ⟨hms, hparL, hleftL, hrightL, hblL, hbagL, fun r => ?_⟩
  obtain ⟨hbl, -, hpar, hleft, hright, hch⟩ := hnode r
  have hinj : Set.InjOn (fun a => xToV.getD a 0) (D.bag r) := fun a ha b hb hab =>
    refGetD_inj hnd (Finset.mem_range.mp (hD.1 r ha)) (Finset.mem_range.mp (hD.1 r hb)) hab
  have hcard : ((D.bag r).image fun a => xToV.getD a 0).card = (D.bag r).card :=
    Finset.card_image_of_injOn hinj
  have hb : refBagOf D r.1 = D.bag r := by simp [refBagOf, r.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((D.bag r).image fun a => xToV.getD a 0).card ≤ B
    rw [hcard]; exact hW r
  · show out.outBL.getD r.1 0 = ((D.bag r).image fun a => xToV.getD a 0).card
    rw [hcard, hbl]
  · have := hrows r.1 r.2
    rw [hb] at this
    exact this
  · show (match D.tree.parent r with
      | none => out.outPar.getD r.1 capOut = capOut
      | some p => out.outPar.getD r.1 capOut = p.1)
    cases hp : D.tree.parent r with
    | none =>
      rw [show r = D.tree.root from (RootedTree.parent_eq_none_iff _).mp hp]
      exact hroot
    | some p =>
      have hne : r ≠ D.tree.root := fun h => by
        rw [h, D.tree.parent_root] at hp
        simp at hp
      exact hpar hne p hp
  · intro hl
    rcases hleft with h | ⟨h, hpc, -⟩
    · wr_omega
    · exact ⟨⟨_, h⟩, rfl, hpc⟩
  · intro hr
    rcases hright with h | ⟨h, hpc⟩
    · wr_omega
    · exact ⟨⟨_, h⟩, rfl, hpc⟩
  · exact fun c hc => (hch c hc).imp Eq.symm Eq.symm

/-- **The mapped decomposition is a tree decomposition of the torso of `X`**
(`refMapTD_isRootedTD`): `xToV` maps the vertices `range |X|` of the torso graph one to one onto
`X` and keeps adjacency. -/
lemma refDs_isRootedTD {ms n : ℕ} {D : RootedTD (Fin ms)} {G : Graph} {Gs : SimpleGraph ℕ}
    {X : Finset ℕ} {inX xToV vToX : List ℕ}
    (hD : D.IsRootedTD G.adj (Finset.range G.n)) (hGn : G.n = xToV.length)
    (hmark : MarkSetRep n inX xToV vToX X)
    (hadj : ∀ i < xToV.length, ∀ j < xToV.length,
      G.adj.Adj i j ↔ (torso Gs (Finset.range n) X).Adj (xToV.getD i 0) (xToV.getD j 0)) :
    (refMapTD D fun a => xToV.getD a 0).IsRootedTD (torso Gs (Finset.range n) X) X := by
  obtain ⟨-, -, -, -, hnd, hmem, -⟩ := hmark
  rw [hGn] at hD
  refine refMapTD_isRootedTD hD (fun a ha b hb hab => refGetD_inj hnd ha hb hab)
    (fun a ha => ?_) (fun x hx => ?_) hadj
  · rw [List.getD_eq_getElem _ 0 ha]
    exact (hmem _).mp (List.getElem_mem ha)
  · obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp ((hmem x).mpr hx)
    exact ⟨a, ha, List.getD_eq_getElem _ 0 ha⟩

/-- The budget of the lean algorithm on the torso graph is at most `M (|X| + 1)`, by
`leanBudget_linear_of_simple_tw`, since the graph is simple and has treewidth at most `2k + 1`,
and `M` covers the coefficient `C (2k + 3) + C' (2k + 2)`. -/
lemma refBudget_le {C : ℕ → ℕ} {C' M k : ℕ} {G : Graph} (hs : G.IsSimple)
    (htw : ¬ G.TreewidthGt (2 * k + 1)) (hM : C (2 * k + 3) + C' * (2 * k + 2) ≤ M) :
    leanBudget (C (2 * k + 3)) C' G ≤ M * (G.n + 1) := by
  have h := leanBudget_linear_of_simple_tw C C' hs htw
  rw [show 2 * k + 1 + 2 = 2 * k + 3 by ring, show 2 * k + 1 + 1 = 2 * k + 2 by ring] at h
  exact le_trans h (Nat.mul_le_mul_right _ hM)

/-- `D_s` has at most `14 M (|X| + 1)` nodes: `ms ≤ capOut ≤ 4 K` and `K` is at most the budget
of the lean algorithm (`refBudget_le`). -/
lemma refMs_le {C : ℕ → ℕ} {C' M k K ms capOut : ℕ} {G : Graph} (hs : G.IsSimple)
    (htw : ¬ G.TreewidthGt (2 * k + 1)) (hM : C (2 * k + 3) + C' * (2 * k + 2) ≤ M)
    (hK : K ≤ leanBudget (C (2 * k + 3)) C' G) (hms : ms ≤ capOut) (hcap : capOut ≤ 4 * K) :
    ms ≤ 14 * M * (G.n + 1) := by
  have h := le_trans hK (refBudget_le hs htw hM)
  have : 4 * (M * (G.n + 1)) ≤ 14 * M * (G.n + 1) := by
    rw [show 14 * M * (G.n + 1) = 14 * (M * (G.n + 1)) by ring]
    exact Nat.mul_le_mul_right _ (by wr_omega)
  wr_omega

/-- The height of `D_s` is at most `24 log (M (|X| + 1)) + 25`, from the bound
`24 log K + 25` of the shallow stage, since `K ≤ M (|X| + 1)` (`refBudget_le`). -/
lemma refDs_height_le {C : ℕ → ℕ} {C' M k K h : ℕ} {G : Graph} (hs : G.IsSimple)
    (htw : ¬ G.TreewidthGt (2 * k + 1)) (hM : C (2 * k + 3) + C' * (2 * k + 2) ≤ M)
    (hK : K ≤ leanBudget (C (2 * k + 3)) C' G) (hh : h ≤ 24 * Nat.log 2 K + 25) :
    h ≤ 24 * Nat.log 2 (M * (G.n + 1)) + 25 := by
  have := Nat.log_mono_right (b := 2) (le_trans hK (refBudget_le hs htw hM))
  wr_omega

/-- **The free slots have room for the new nodes.** With `B = dynBagCap k`, the closure has at
most `(B + 8 B⁴) |W| + 8 B⁴` vertices, `D_s` at most `14 M (|X| + 1)` nodes, and `D_X` at most
`2 ^ B + 1` nodes for each node of `D_s`. The lists `W` and `EV` and the live nodes number less
than `shrinkT`. The capacity `dynCap M k n` is `(2 ^ (B + 3) (4 M B⁵ + 4) + 16) shrinkT`, and its
first part covers `D_X` since `32 B ≥ 252`. -/
lemma refGraft_room {M k n m kW kEV nX ms mX : ℕ} (hm : m < leanShrinkThreshLin M k n)
    (hW : kW ≤ m) (hEV : kEV ≤ m)
    (hX : nX ≤ (leanDynWidth k + 1 + 1 + leanSmallClosureC k) * kW + leanSmallClosureC k)
    (hms : ms ≤ 14 * M * (nX + 1)) (hmX : mX ≤ (2 ^ dynBagCap k + 1) * ms) :
    m + mX + (2 * dynBagCap k + 2) * (kW + kEV) + 2 ≤ dynCap M k n := by
  unfold dynCap
  dsimp only
  wr_set B := dynBagCap k with hB
  wr_set T := leanShrinkThreshLin M k n
  wr_set P := 2 ^ B with hP
  have hB19 : 19 ≤ B := by rw [hB]; unfold dynBagCap dynEllAut leanDynWidth; wr_omega
  have hc : leanSmallClosureC k = 8 * B ^ 4 := by
    rw [hB]; unfold leanSmallClosureC dynBagCap dynEllAut; ring
  have hl : leanDynWidth k + 1 + 1 = B := by rw [hB]; unfold dynBagCap dynEllAut; ring
  rw [hc, hl] at hX
  have hB4 : B ≤ B ^ 4 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 4 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hT : m + 1 ≤ T := hm
  have hPB : B ≤ P := le_of_lt (Nat.lt_two_pow_self)
  -- The closure: `nX + 1 ≤ 9 B⁴ T`.
  have hX1 : nX + 1 ≤ 9 * B ^ 4 * T := by
    have h1 : (B + 8 * B ^ 4) * kW ≤ (B + 8 * B ^ 4) * (T - 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have h2 : (B + 8 * B ^ 4) * (T - 1) + 8 * B ^ 4 + 1 ≤ 9 * B ^ 4 * T := by
      have hT1 : 1 ≤ T := by wr_omega
      obtain ⟨t, ht⟩ : ∃ t, T = t + 1 := ⟨T - 1, by wr_omega⟩
      rw [ht, Nat.add_sub_cancel]
      wr_nlinarith
    wr_omega
  -- `D_s` and `D_X`.
  have hms' : ms ≤ 126 * (M * B ^ 4 * T) := by
    have := Nat.mul_le_mul_left (14 * M) hX1
    calc ms ≤ 14 * M * (nX + 1) := hms
      _ ≤ 14 * M * (9 * B ^ 4 * T) := this
      _ = 126 * (M * B ^ 4 * T) := by ring
  have hmX' : mX ≤ 252 * (P * (M * B ^ 4 * T)) := by
    have h1 : P + 1 ≤ 2 * P := by have : 1 ≤ P := Nat.one_le_two_pow; wr_omega
    calc mX ≤ (P + 1) * ms := hmX
      _ ≤ (2 * P) * (126 * (M * B ^ 4 * T)) := Nat.mul_le_mul h1 hms'
      _ = 252 * (P * (M * B ^ 4 * T)) := by ring
  have hbig : 252 * (P * (M * B ^ 4 * T)) ≤ P * 8 * (4 * M * B ^ 5) * T := by
    have : 252 * (P * (M * B ^ 4 * T)) ≤ 32 * B * (P * (M * B ^ 4 * T)) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    calc 252 * (P * (M * B ^ 4 * T)) ≤ 32 * B * (P * (M * B ^ 4 * T)) := this
      _ = P * 8 * (4 * M * B ^ 5) * T := by ring
  -- The rest: `m + (2 B + 2) (kW + kEV) + 2 ≤ (4 B + 7) T ≤ 32 P T`.
  have hrest : m + (2 * B + 2) * (kW + kEV) + 2 ≤ P * 8 * 4 * T := by
    have h1 : (2 * B + 2) * (kW + kEV) ≤ (2 * B + 2) * (2 * T) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have h2 : (4 * B + 7) * T ≤ P * 8 * 4 * T := Nat.mul_le_mul_right _ (by wr_omega)
    wr_nlinarith
  have hpow : 2 ^ (B + 3) = P * 8 := by rw [hP, pow_add]; norm_num
  rw [hpow]
  wr_nlinarith

/-- The capacity of `D_X` is `2 ^ B + 1` nodes for each node of `D_s`, with `B = dynBagCap k`. -/
lemma refExpandCap_eq (ms k : ℕ) :
    refExpandCap ms (dynEllAut k) = (2 ^ dynBagCap k + 1) * ms := by
  unfold refExpandCap
  have h1 : 1 ≤ 2 ^ dynBagCap k := Nat.one_le_two_pow
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ dynBagCap k = q + 1 := ⟨2 ^ dynBagCap k - 1, by wr_omega⟩
  rw [show dynEllAut k + 1 = dynBagCap k from rfl, hq, Nat.add_sub_cancel]
  ring

/-- **The pre of the graft**, from the facts of the earlier steps of `refRefine`: the input facts
(`RefDynValid`, `RefPrefixOk`, fewer than `shrinkT` nodes, and the bound `M` of the lean
algorithm), the closure `X` with its marks (from the closure DP), the torso graph `G` and its
shallow decomposition `D_s` (from the front), the expansion `D_X` and the search (from the middle
of `refRefine`). The lists `EV` and `BV` of the search are the ones that `RefDfsDone` names. The
decomposition that the graft reads is `D_s` with its bags in the names of the vertices of the
graph (`refDs_flatInput`, `refDs_isRootedTD`). -/
theorem refGraftPre_of_stages {numColors m M k : ℕ} {φ : MSO2Formula numColors} {h : DynHdr}
    {a : DynTDArrays} {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    {Wl : List (Fin m)} {C : ℕ → ℕ} {C' : ℕ}
    (hv : RefDynValid M k φ h a s D nid Wl.toFinset) (hW : RefPrefixOk D Wl)
    (hm : m < leanShrinkThreshLin M k s.n) (hM : C (2 * k + 3) + C' * (2 * k + 2) ≤ M)
    {X : Finset ℕ}
    (hmin : IsWeightMinimal s.adj (Finset.range s.n) D.toRootedTD Wl.toFinset k
      (leanSmallClosureC k) (fun v => (D.toRootedTD.depthFun hv.isAnn.1 v : ℤ)) X)
    {inXF xToVF vToXF : List ℕ} (hmark : MarkSetRep s.n inXF xToVF vToXF X)
    {G : Graph} (hGn : G.n = xToVF.length) (hGs : G.IsSimple)
    (hGtw : ¬ G.TreewidthGt (2 * k + 1))
    (hGadj : ∀ i < xToVF.length, ∀ j < xToVF.length, G.adj.Adj i j ↔
      (torso s.adj (Finset.range s.n) X).Adj (xToVF.getD i 0) (xToVF.getD j 0))
    {K ms capOut rootOut : ℕ} (hK : K ≤ leanBudget (C (2 * k + 3)) C' G) (hms : ms ≤ capOut)
    (hcapK : capOut ≤ 4 * K)
    {Dsh : RootedTD (Fin ms)} (hDsh : Dsh.IsRootedTD G.adj (Finset.range G.n))
    (hbinS : Dsh.tree.IsBinary) (hwS : Dsh.WidthAtMost (9 * (2 * k + 1) + 8))
    (hhS : Dsh.tree.height Dsh.tree.root ≤ 24 * Nat.log 2 K + 25)
    (hrootS : Dsh.tree.root.1 = rootOut) {out : RcOutTD}
    (hflat : FlatOutTDMatches Dsh out capOut (9 * (2 * k + 1) + 9))
    (hroot : out.outPar.getD rootOut capOut = capOut)
    {bagF xPar xLeft xRight xBL xBag subBase : List ℕ} {mX : ℕ}
    (hremap : RemapAllInv capOut (9 * (2 * k + 1) + 9) ms out.outBag bagF xToVF (refBagOf Dsh)
      ms)
    (hexp : ExpandAllInv ms (9 * (2 * k + 1) + 9) capOut (refExpandCap ms (9 * (2 * k + 1) + 9))
      out.outPar out.outLeft out.outRight out.outBL bagF xPar xLeft xRight xBL xBag subBase ms)
    (hmX : mX = expandSubBase out.outBL ms ms)
    (hmXle : mX ≤ refExpandCap ms (9 * (2 * k + 1) + 9))
    {stF : RefLazyDfsState}
    (hdone : RefDfsDone s.adj (Finset.range s.n) X D Wl.toFinset nid
      ⟨leanSmallClosureC k, dynEllAut k, h.cap, s.n, a.par, a.left, a.right, a.bagLen, a.bag,
        a.edges, a.clState, inXF⟩ stF)
    (pInX pInF pInBlk pProfFlat pMapV pCompBuf hpX : ℕ) :
    ∃ EV BV : List (Fin m), stF.dfs.nExp = EV.length ∧ stF.dfs.nBlk = BV.length ∧
      RefGraftPre ⟨s.adj, s.n, M, k, m, D, nid, Wl, h, a, X, inXF,
        refInFMarks h.cap (Wl.map nid) (EV.map nid) (BV.map nid), EV, BV, stF.dfs.explored,
        stF.dfs.blocks, stF.profFlat, ms, refMapTD Dsh (fun a => xToVF.getD a 0), rootOut,
        capOut, out.outPar, out.outLeft, out.outRight, out.outBL, bagF, mX, xPar, xLeft, xRight,
        xBL, xBag, subBase, pInX, pInF, pInBlk, pProfFlat, pMapV, pCompBuf, hpX⟩ := by
  obtain ⟨EV, BV, hEVnd, hBVnd, hEV, hBV, hnE, hnB, heT, hbT, -, heL, hbL, hpL, hprof⟩ := hdone
  refine ⟨EV, BV, hnE, hnB, ?_⟩
  obtain ⟨hn, -, -, hell, hBc, -, hcap, -⟩ := hv.params
  have hbs : 9 * (2 * k + 1) + 9 = dynEllAut k := by unfold dynEllAut leanDynWidth; ring
  rw [hbs] at hflat hremap hexp hmXle
  have hrep := hv.activeRep
  have hXsub : X ⊆ Finset.range s.n := fun v hv' => Finset.mem_range.mpr (hmark.2.2.1 v hv')
  have hne : Wl.toFinset.Nonempty := List.toFinset_nonempty_iff _ |>.mpr hW.ne
  have hXcard := card_le_of_isCSmall hv.isAnn.1 hv.isBin hv.width_all hW.isPrefix hne hXsub
    hmin.2.1
  have hXn : G.n = X.card := by rw [hGn]; exact markSetRep_card hmark
  have hEVmem : ∀ y, y ∈ EV ↔
      y ∈ (exploration s.adj (Finset.range s.n) D.toRootedTD Wl.toFinset X \ Wl.toFinset) ∪
        blockages s.adj (Finset.range s.n) D.toRootedTD Wl.toFinset X := fun y => by
    rw [hEV y, refDfsReach_eq]
  have hmsX : ms ≤ 14 * M * (X.card + 1) := by
    rw [← hXn]; exact refMs_le hGs hGtw hM hK hms hcapK
  have hWlen : Wl.length ≤ m := by
    have := hW.nodup.length_le_card; rwa [Fintype.card_fin] at this
  have hEVlen : EV.length ≤ m := by
    have := hEVnd.length_le_card; rwa [Fintype.card_fin] at this
  have hWc : Wl.toFinset.card = Wl.length := List.toFinset_card_of_nodup hW.nodup
  exact
    { n_eq := hn, ell_eq := hell, B_eq := hBc, one_le_M := hv.one_le_M, isAnn := hv.isAnn,
      isBin := hv.isBin, width_all := hv.width_all, width_out := hv.width_out, rep := hrep,
      pref := hW, closure := hmin, X_card := hXcard, inX_len := hmark.1,
      inX_eq := hmark.2.2.2.1, EV_nodup := hEVnd, EV_mem := hEVmem, BV_nodup := hBVnd,
      BV_mem := hBV, exp_len := heL, exp_take := heT, blk_len := hbL, blk_take := hbT,
      inF_len := by rw [refInFMarks_length],
      inF_eq := fun s hs => by convert refInFMarks_eq hrep.nid_inj hW.isPrefix hEVmem hBV s hs,
      prof_len := hpL,
      prof_ok := fun x hx => hprof x (hx.imp_left List.mem_toFinset.mpr),
      ds_in := refDs_flatInput (hGn ▸ hDsh) hmark.2.2.2.2.1
        (fun r => (hwS r).trans_eq (by unfold dynEllAut leanDynWidth; ring))
        (by rw [hrootS]; exact hroot) hflat hremap,
      ds_exp := hexp, mX_eq := hmX, mX_le := hmX ▸ hmXle, ds_root := hrootS,
      ds_td := refDs_isRootedTD hDsh hGn hmark hGadj, ds_bin := hbinS,
      ds_height := by
        have := refDs_height_le hGs hGtw hM hK hhS
        rw [hXn] at this
        exact this
      ms_le := hmsX
      room := by
        rw [hv.mLive_eq, hcap]
        rw [hWc] at hXcard
        refine refGraft_room hm hWlen hEVlen hXcard hmsX ?_
        rw [← refExpandCap_eq]; exact hmXle }

end RefGraftPreOf

end MinorDecomp.Dyn
