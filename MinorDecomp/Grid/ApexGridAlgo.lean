module

public import MinorDecomp.Grid.ApexGridEmit
public import MinorDecomp.Grid.ApexGridParams
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

/-!
# Top-level driver and linked Word-RAM module for `[KPS, Lemma 5.7]`

This file links runtime parameter computation (`MinorDecomp/Grid/ApexGridParams.lean`), Phase 1
(`MinorDecomp/Grid/ApexGridTree.lean`), and Phase 2 (`MinorDecomp/Grid/ApexGridEmit.lean`) into one
deterministic parameter-free `Module String` (`apexGridMod`)
for `[KPS, Lemma 5.7]` (`arXiv:2404.03958v1`, pp. 39–41; used in the rows-or-clique step of Lemma
14.1 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version
of November 27, 2026)).

Both parameters `h` and `p` are passed at run time; every derived constant (`apexGridOrder h p`,
margin, side length, spacing, `|Y|`, grid edge count, branching threshold, `p^4`, `p^2`, right
column boundary) is computed at run time by `agComputeParams`. The module proves `ApexGridContract`
(`apexGrid_contract`), with computable linear-time/space factor `apexGridTimeConst h p`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Parameter-free Phase 1+2 driver (`agEntryMain`) and top-level entry (`agEntry`) -/

/-- Parameter-free Phase 1 + Phase 2 driver (`h ≥ 2, p ≥ 1`): takes all derived parameters as
runtime register arguments and writes `IsApexGridOutput h p G out` to `outAddr`. -/
wram_def agEntryMain
    (incBuildP markApexP bfsP attachP pruneFindP collectStarP selectRowsP emitTopP : ℕ)
    (p, q, mgn, side, spc, numY, gm, d, p4, p2, c2,
     gAddr, brOff, brVerts, clEdges, scratch, outAddr) {
  n := mem[gAddr]
  m := mem[gAddr + 1]
  oG := scratch
  bG := oG + n + 1
  inApex := incBuildP(gAddr, oG)
  bfsOrd := inApex + n
  par := bfsOrd + n
  depth := par + n
  vis := depth + n
  leafDeg := vis + n
  childHas := leafDeg + n
  hasLeaf := childHas + n
  repLeaf := hasLeaf + n
  attach := repLeaf + n
  coordR := attach + numY
  coordC := coordR + numY
  starLeaf := coordC + numY
  starChild := starLeaf + p4
  rowWho := starChild + p4
  rowCnt := rowWho + q
  colWho := rowCnt + q
  selIdx := colWho + q
  selRows := selIdx + p2
  r0 := markApexP(brOff, brVerts, q * q, inApex)
  s := bfsP(oG, bG, inApex, r0, bfsOrd, par, depth, vis)
  tmp := attachP(gAddr, clEdges, inApex, mgn, side, spc, q, gm, attach, coordR, coordC, leafDeg, repLeaf)
  u := pruneFindP(bfsOrd, s, r0, par, leafDeg, childHas, hasLeaf, repLeaf, d, n)
  if u == n {
    mem[outAddr] := 0
    return 1
  } else {
    tmp := collectStarP(u, r0, bfsOrd, s, par, hasLeaf, repLeaf, attach, numY, p4, n, starLeaf, starChild)
    tr := selectRowsP(starLeaf, coordR, coordC, p4, p2, q, rowWho, rowCnt, colWho, selIdx, selRows)
    outLen := emitTopP(brOff, brVerts, clEdges, par, attach, starLeaf, starChild, selIdx, selRows,
                       p, q, mgn, c2, tr, n, u, outAddr)
    return outLen
  }
}

/-- Parameter-free top-level entry procedure for `[KPS, Lemma 5.7]` following the bump-allocator
contract convention: computes all derived parameters from `(h, p)` at run time, allocates output
and scratch inside `[hp + 2, v)`, writes the 2-word header `(outPtr, outLen)` at `hp, hp + 1`,
and returns `v ≤ hp + apexGridTimeConst h p * (G.size + 1)`. -/
wram_def agEntry (compP mainP : ℕ) (h, p, gAddr, brOff, brVerts, clEdges, hp) {
  x := compP(h, p, hp + 2)
  q := mem[hp + 2]
  mgn := mem[hp + 3]
  side := mem[hp + 4]
  spc := mem[hp + 5]
  numY := mem[hp + 6]
  gm := mem[hp + 7]
  d := mem[hp + 8]
  p4 := mem[hp + 9]
  p2 := mem[hp + 10]
  c2 := mem[hp + 11]
  n := mem[gAddr]
  m := mem[gAddr + 1]
  outPtr := hp + 12
  outCap := n + 3 * p2 + 10
  scratch := outPtr + outCap
  ws := (10 * n + 4 * m + 1) + (3 * numY + 2 * p4 + 3 * q + 2 * p2 + 20)
  v := scratch + ws
  outLen := 0
  if h < 2 {
    mem[outPtr] := 0
    outLen := 1
  } else {
    if p == 0 {
      st := mem[brOff + q * q]
      u := mem[brVerts + st]
      mem[outPtr] := 1
      mem[outPtr + 1] := u
      mem[outPtr + 2] := 0
      mem[outPtr + 3] := 0
      outLen := 4
    } else {
      outLen := mainP(p, q, mgn, side, spc, numY, gm, d, p4, p2, c2,
                      gAddr, brOff, brVerts, clEdges, scratch, outPtr)
    }
  }
  mem[hp] := outPtr
  mem[hp + 1] := outLen
  return v
}

/-! ### Scratch layout splitting & repacking helpers -/

private lemma ag_free_eq_tank_mul_debt (a sz : ℕ) :
    Assn.free a sz = Assn.tank a (sz + 0) * $ (-(sz : ℤ)) := by
  simp only [Assn.tank, Nat.add_zero, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

private lemma ag_block_mul_block {a a' n m : ℕ} (h : a' = a + n) :
    Assn.block a n * Assn.block a' m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma ag_incAssn_le_block {o b e : ℕ} {G : Graph} (hG : G.IsValid)
    (hb : b = o + (G.n + 1)) (he : e = b + (G.m + G.m)) :
    Wram.incAssn o b e G ≤ Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  unfold Wram.incAssn
  have h1 : Assn.list o (offsets G.n (Wram.incNbrList G)) ≤ Assn.block o (G.n + 1) :=
    Assn.list_le_block (length_offsets G.n _)
  have h2 : Assn.list b (targets G.n (Wram.incNbrList G)) ≤ Assn.block b (G.m + G.m) :=
    Assn.list_le_block (by rw [length_targets]; exact Wram.start_incNbrList_eq hG)
  have h3 : Assn.list e (targets G.n (Wram.incEidList G)) ≤ Assn.block e (G.m + G.m) :=
    Assn.list_le_block (by rw [length_targets, Wram.start_incEidList_eq G G.n]; exact Wram.start_incNbrList_eq hG)
  calc Assn.list o (offsets G.n (Wram.incNbrList G)) * Assn.list b (targets G.n (Wram.incNbrList G)) *
        Assn.list e (targets G.n (Wram.incEidList G))
      ≤ Assn.block o (G.n + 1) * Assn.block b (G.m + G.m) * Assn.block e (G.m + G.m) := by gcongr
    _ = Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
        rw [ag_block_mul_block hb, ag_block_mul_block (by wr_omega)]

private lemma ag_free_peel_eq {a b k r : ℕ} (hb : b = a + k) :
    Assn.free a (k + r) = Assn.list a (List.replicate k 0) * Assn.free b r := by
  subst hb; exact Assn.free_add a k r

private lemma ag_free_peel (a k r : ℕ) :
    Assn.free a (k + r) = Assn.list a (List.replicate k 0) * Assn.free (a + k) r :=
  Assn.free_add a k r

private lemma ag_block_append_list {a n b k : ℕ} {l : List ℕ} (hb : b = a + n) (hl : l.length = k) :
    Assn.block a n * Assn.list b l ≤ Assn.block a (n + k) := by
  subst hb
  exact (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block hl)).trans_eq (Assn.block_add a n k).symm

private lemma ag_list_append_list {a k1 b k2 : ℕ} {l1 l2 : List ℕ} (hb : b = a + k1)
    (h1 : l1.length = k1) (h2 : l2.length = k2) :
    Assn.list a l1 * Assn.list b l2 ≤ Assn.block a (k1 + k2) := by
  subst hb
  exact (Assn.mul_le_mul_of_le (Assn.list_le_block h1) (Assn.list_le_block h2)).trans_eq
    (Assn.block_add a k1 k2).symm

private lemma ag_block_append_free {a n b k : ℕ} (hb : b = a + n) :
    Assn.block a n * Assn.free b k ≤ Assn.block a (n + k) := by
  subst hb
  exact (Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block (a + n) k)).trans_eq
    (Assn.block_add a n k).symm

private lemma ag_n_ge_q2_plus_one {q : ℕ} {G : Graph} {M : MinorModel}
    (hM : M.IsModel (apexGrid q) G) : q * q + 1 ≤ G.n := by
  have hrep : ∀ y : Fin (q * q + 1), ∃ v < G.n, v ∈ M.branchSet y.1 := fun y => by
    obtain ⟨⟨v, hv⟩⟩ := (hM.2.2.2.1 y.1 y.2).nonempty
    exact ⟨v, hM.2.2.1 y.1 y.2 v hv, hv⟩
  choose f hf_lt hf_mem using hrep
  have hf_inj : Function.Injective f := fun a b hEq => by
    by_contra hne
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 a.1 a.2 b.1 b.2 (fun h => hne (Fin.ext h)))
      (hf_mem a) (hEq ▸ hf_mem b)
  have hsub : (Finset.univ.image f) ⊆ Finset.range G.n := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩; exact Finset.mem_range.mpr (hf_lt y)
  calc q * q + 1 = (Finset.univ : Finset (Fin (q * q + 1))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
    _ = G.n := Finset.card_range _

private lemma ag_targets_le_n {q : ℕ} {G : Graph} {M : MinorModel}
    (hM : M.IsModel (apexGrid q) G)
    (hM_nd : ∀ y < q * q + 1, (M.branch.getD y []).Nodup) :
    (targets (q * q + 1) fun y => M.branch.getD y []).length ≤ G.n := by
  rw [length_targets]
  have hflat : start (fun y => M.branch.getD y []) (q * q + 1) =
      ((List.range (q * q + 1)).flatMap fun y => M.branch.getD y []).length := by
    have hgo : ∀ k, start (fun y => M.branch.getD y []) k =
        ((List.range k).flatMap fun y => M.branch.getD y []).length := fun k => by
      induction k with
      | zero => simp [start]
      | succ k ih => rw [start_succ, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    exact hgo (q * q + 1)
  rw [hflat]
  have hnd : ((List.range (q * q + 1)).flatMap fun y => M.branch.getD y []).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun y hy => hM_nd y (List.mem_range.mp hy), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij v hv1 hv2
    simp only [List.length_range] at hi hj
    simp only [List.getElem_range] at hv1 hv2
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 i hi j hj (Nat.ne_of_lt hij)) hv1 hv2
  have hsub : ((List.range (q * q + 1)).flatMap fun y => M.branch.getD y []).toFinset ⊆ Finset.range G.n := by
    intro v hv
    rcases List.mem_flatMap.mp (List.mem_toFinset.mp hv) with ⟨y, hy, hvy⟩
    exact Finset.mem_range.mpr (hM.2.2.1 y (List.mem_range.mp hy) v hvy)
  rw [← List.toFinset_card_of_nodup hnd]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Step cost of `agEntryMain`: linear in `n + m + 1` at fixed `(h, p)`. -/
def agEntryMainCost (h p n m : ℕ) : ℕ :=
  (n + 1 + (m + m) + (m + m)) + Wram.incBuildCost n m + agMarkApexCost n +
    agApexBfsCost n m + agAttachCost h p + agPruneAndFindCost n +
    agCollectStarCost (agNumY h p) n + agSelectRowsCost p (apexGridOrder h p) +
    agEmitTopApexCost n p (apexGridOrder h p) + 250

private lemma ag_total_budget_le (h p n m : ℕ) (hge : apexGridOrder h p * apexGridOrder h p + 1 ≤ n) :
    agComputeParamsCost h p + agEntryMainCost h p n m + 300 ≤ apexGridTimeConst h p * (n + m + 1) ∧
    12 + apexGridOutCap p n + apexGridWorkSpace h p n m ≤ apexGridTimeConst h p * (n + m + 1) ∧
    4 * agNumY h p + 2 * apexGridOrder h p * apexGridOrder h p + 20 ≤ apexGridTimeConst h p * (n + m + 1) ∧
    (apexGrid (apexGridOrder h p)).m + agNumY h p + apexGridOrder h p * apexGridOrder h p + p ^ 4 + 20 ≤
      apexGridTimeConst h p * (n + m + 1) := by
  wr_set q := apexGridOrder h p
  wr_set numY := agNumY h p
  wr_set S := n + m + 1
  have hS_ge2 : 2 ≤ S := by wr_omega
  have hside_le : agSide h p ≤ numY := by
    unfold numY agNumY; exact Nat.le_mul_of_pos_right _ (agSide_pos h p)
  have hp_le_q : p ≤ q := by
    have : agMargin h p ≤ q := by dsimp only [q]; rw [apexGridOrder_eq]; wr_omega
    exact le_trans (le_max_left p _) this
  have hp2_le_q2 : p * p ≤ q * q := Nat.mul_le_mul hp_le_q hp_le_q
  have hq_le_q2 : q ≤ q * q := Nat.le_mul_of_pos_right _ (apexGridOrder_pos h p)
  have hq2_S : 2 * (q * q) ≤ (q * q) * S := by
    have := Nat.mul_le_mul_left (q * q) hS_ge2; wr_linarith
  have hnumY_S : 2 * numY ≤ numY * S := by
    have := Nat.mul_le_mul_left numY hS_ge2; wr_linarith
  have hp4_S : 2 * (p ^ 4) ≤ (p ^ 4) * S := by
    have := Nat.mul_le_mul_left (p ^ 4) hS_ge2; wr_linarith
  have hq2_n : q * q ≤ n := by wr_omega
  have hapex_m : (apexGrid q).m ≤ 3 * (q * q) := by
    have hm : (apexGrid q).m = (grid q q).m + q * q := by simp [apexGrid, Graph.m]
    rw [hm, grid_m_eq]
    have : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    wr_omega
  have h2q2 : 2 * q * q = 2 * (q * q) := by ring
  have h3p2 : 3 * p * p = 3 * (p * p) := by ring
  unfold agComputeParamsCost agEntryMainCost Wram.incBuildCost agMarkApexCost agApexBfsCost
    agAttachCost agPruneAndFindCost agCollectStarCost agSelectRowsCost agEmitTopApexCost
    apexGridOutCap apexGridWorkSpace apexGridTimeConst
  dsimp only
  dsimp only [q, numY] at hside_le hp_le_q hp2_le_q2 hq_le_q2 hq2_S hnumY_S hp4_S hq2_n hapex_m h2q2 ⊢
  have hexp : (200 * (apexGridOrder h p) * (apexGridOrder h p) + 200 * (agNumY h p) + 200 * (p ^ 4) + 2000) * S =
      200 * ((apexGridOrder h p * apexGridOrder h p) * S) + 200 * (agNumY h p * S) + 200 * ((p ^ 4) * S) + 2000 * S := by ring
  rw [hexp]
  have hlin : 2000 * S = 2000 * n + 2000 * m + 2000 := by dsimp only [S]; ring
  rw [hlin]
  exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma ag_hasMinor_complete_le_one {h : ℕ} {G : Graph} (hh : h ≤ 1) (hn : 0 < G.n) :
    (completeGraph h).HasMinor G := by
  have h_le1 : h = 0 ∨ h = 1 := by wr_omega
  rcases h_le1 with rfl | rfl
  · refine ⟨⟨[], []⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp [completeGraph] at hx
    · intro x hx; simp [completeGraph] at hx
    · intro x hx; simp [completeGraph] at hx
    · intro j; exact absurd j.2 (by simp [completeGraph, Graph.m])
  · refine ⟨⟨[[0]], []⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro x hx v hv
      have hx0 : x = 0 := by simp [completeGraph] at hx; wr_omega
      subst hx0; simp [MinorModel.branchSet] at hv; subst hv; exact hn
    · intro x hx
      have hx0 : x = 0 := by simp [completeGraph] at hx; wr_omega
      subst hx0
      have hset : ({v | v ∈ ([[0]] : List (List ℕ)).getD 0 []} : Set ℕ) = {0} := by ext v; simp
      change G.IsConnectedSet {v | v ∈ ([[0]] : List (List ℕ)).getD 0 []}
      rw [hset]
      exact { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
                simp at ha hb; subst ha; subst hb; exact SimpleGraph.Reachable.refl _,
              nonempty := ⟨⟨0, rfl⟩⟩ }
    · intro x hx y hy hne
      simp [completeGraph] at hx hy; wr_omega
    · intro j; exact absurd j.2 (by simp [completeGraph, Graph.m])

private lemma ag_isTopApexGrid_zero {G : Graph} {u : ℕ} (hu : u < G.n) :
    IsTopApexGrid G 0 u ⟨[], []⟩ := by
  refine ⟨hu, ⟨rfl, by simp [grid, Graph.m], ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx; simp [grid] at hx
  · intro x hx; simp [grid] at hx
  · intro x hx; simp [grid] at hx
  · intro j; exact absurd j.2 (by simp [grid, Graph.m])
  · intro x hx; wr_omega
  · intro x hx; wr_omega

private def agAttachSpecVars (w h p q mgn side spc numY gm : ℕ) :
    Spec (Graph × MinorModel × List ℕ) where
  pre := fun (G, M, inApex) args =>
    ⨆ (gAddr : ℕ) (clEdges : ℕ) (inApexA : ℕ) (attA : ℕ) (rA : ℕ) (cA : ℕ) (ldA : ℕ) (rlA : ℕ),
    ⌜args = [gAddr, clEdges, inApexA, mgn, side, spc, q, gm,
             attA, rA, cA, ldA, rlA] ∧
      G.IsValid ∧ M.IsModel (apexGrid q) G ∧
      inApex.length = G.n ∧
      (∀ v < G.n, inApex.getD v 0 = 1 ↔ v ∈ M.branch.getD (q * q) []) ∧
      gAddr + 2 + (G.m + G.m) < 2 ^ w ∧
      clEdges + (apexGrid q).m + 1 < 2 ^ w ∧
      (apexGrid q).m + numY + q * q + 10 < 2 ^ w ∧
      G.n + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list gAddr G.encode *
      Assn.list clEdges M.edge *
      Assn.list inApexA inApex *
      Assn.list attA (List.replicate numY 0) *
      Assn.list rA (List.replicate numY 0) *
      Assn.list cA (List.replicate numY 0) *
      Assn.list ldA (List.replicate G.n 0) *
      Assn.list rlA (List.replicate G.n 0)
  post := fun (G, M, inApex) args res =>
    ⨆ (gAddr : ℕ) (clEdges : ℕ) (inApexA : ℕ) (attA : ℕ) (rA : ℕ) (cA : ℕ) (ldA : ℕ) (rlA : ℕ)
      (attArr : List ℕ) (rArr : List ℕ) (cArr : List ℕ) (lDeg : List ℕ) (rLeaf : List ℕ),
    ⌜args = [gAddr, clEdges, inApexA, mgn, side, spc, q, gm,
             attA, rA, cA, ldA, rlA] ∧ res = 0 ∧
      AgAttachInv h p G M inApex attArr rArr cArr lDeg rLeaf numY⌝ *
      Assn.list gAddr G.encode *
      Assn.list clEdges M.edge *
      Assn.list inApexA inApex *
      Assn.list attA attArr *
      Assn.list rA rArr *
      Assn.list cA cArr *
      Assn.list ldA lDeg *
      Assn.list rlA rLeaf

private lemma agAttach_meets_vars {w h p q mgn side spc numY gm attCost : ℕ} {prog : Program} {attachP : ℕ}
    (hatt : Meets w prog attachP ((agAttachSpec w h p).withCost fun _ _ => agAttachCost h p))
    (hq : q = apexGridOrder h p) (hmgn : mgn = agMargin h p) (hside : side = agSide h p)
    (hspc : spc = agSpacing h) (hnumY : numY = agNumY h p) (hgm : gm = (grid q q).m)
    (hattC : attCost = agAttachCost h p) :
    Meets w prog attachP ((agAttachSpecVars w h p q mgn side spc numY gm).withCost fun _ _ => attCost) := by
  subst hq hmgn hside hspc hnumY hgm hattC; exact hatt

/-- Internal specification of `agEntryMain` with all parameters passed in `args`. -/
def agEntryMainSpecVars (w h p q mgn side spc numY gm d : ℕ) (ws : ℕ → ℕ → ℕ) :
    Spec (Graph × MinorModel) where
  pre := fun (G, M) args =>
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (scratch : ℕ) (outAddr : ℕ),
    ⌜args = [p, q, mgn, side, spc, numY, gm, d, p ^ 4, p * p, q - 1 - mgn,
             gAddr, brOff, brVerts, clEdges, scratch, outAddr] ∧
      G.IsValid ∧
      M.IsModel (apexGrid q) G ∧
      (∀ y < q * q + 1, (M.branch.getD y []).Nodup) ∧
      scratch + ws G.n G.m < 2 ^ w ∧
      outAddr + apexGridOutCap p G.n < 2 ^ w ∧
      gAddr + 2 + (G.m + G.m) < 2 ^ w ∧
      brOff + (q * q + 2) < 2 ^ w ∧
      brVerts + G.n + 1 < 2 ^ w ∧
      clEdges + (apexGrid q).m + 1 < 2 ^ w ∧
      (apexGrid q).m + numY + q * q + p ^ 4 + 20 < 2 ^ w ∧
      1 < 2 ^ w⌝ *
      Assn.list gAddr G.encode *
      minorModelAssn brOff brVerts clEdges (q * q + 1) M *
      Assn.free scratch (ws G.n G.m) *
      Assn.free outAddr (apexGridOutCap p G.n)
  post := fun (G, M) args outLen =>
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (scratch : ℕ) (outAddr : ℕ) (out : List ℕ),
    ⌜args = [p, q, mgn, side, spc, numY, gm, d, p ^ 4, p * p, q - 1 - mgn,
             gAddr, brOff, brVerts, clEdges, scratch, outAddr] ∧
      outLen = out.length ∧ out.length ≤ apexGridOutCap p G.n ∧
      IsApexGridOutput h p G out⌝ *
      Assn.list gAddr G.encode *
      minorModelAssn brOff brVerts clEdges (q * q + 1) M *
      Assn.block scratch (ws G.n G.m) *
      Assn.list outAddr out *
      Assn.block (outAddr + out.length) (apexGridOutCap p G.n - out.length)

private lemma ag_step_lt {a k r W : ℕ} (h : a + (k + r) < W) :
    a + k < W ∧ (a + k) + r < W := ⟨by wr_omega, by wr_omega⟩

private lemma ag_outCap_ge1 (p n : ℕ) : 1 ≤ apexGridOutCap p n := by
  unfold apexGridOutCap; wr_omega

private lemma ag_kh_from_lowDeg {h p q numY d : ℕ} {G : Graph} {M : MinorModel}
    {T₀ : RootedTree} {arr lDeg cHas : List ℕ} {attachFn : ℕ → ℕ}
    (hh2 : 2 ≤ h) (hp1 : 1 ≤ p)
    (hq_def : q = apexGridOrder h p) (hnumY_def : numY = agNumY h p) (hd_def : d = agDeg p)
    (hattach_def : attachFn = agAttachVert h p G M arr)
    (hG : G.IsValid) (hM : M.IsModel (apexGrid q) G)
    (hinLen : arr.length = G.n)
    (hinIff : ∀ v < G.n, arr.getD v 0 = 1 ↔ v ∈ M.branch.getD (q * q) [])
    (hT_nodes : T₀.nodes = (M.branch.getD (q * q) []).toFinset)
    (hT_sub : T₀.nodes ⊆ Finset.range G.n)
    (hT_adj : ∀ v ∈ T₀.nodes, v ≠ T₀.root → G.adj.Adj v (T₀.par v))
    (hlDegEq : ∀ v < G.n, lDeg.getD v 0 = ((Finset.range numY).filter fun idx => attachFn idx = v).card)
    (hcHasEq : ∀ v ∈ T₀.nodes, cHas.getD v 0 = ({c ∈ T₀.children v | ∃ idx < numY, T₀.isAnc c (attachFn idx)}).card)
    (hlow_raw : ∀ v ∈ T₀.nodes, lDeg.getD v 0 + cHas.getD v 0 < d) :
    (completeGraph h).HasMinor G := by
  subst hattach_def hq_def hnumY_def hd_def
  apply completeGraph_minor_of_lowDeg_apexTree hh2 hp1 hM T₀ hT_nodes hT_adj
    (fun idx => agAttachVert h p G M arr idx.1)
    (fun idx => (agAttachVert_spec hG hM hinLen hinIff idx.2).1)
    (fun idx => (agAttachVert_spec hG hM hinLen hinIff idx.2).2.2)
  intro v hv
  have h1 := hlow_raw v hv
  rw [hlDegEq v (Finset.mem_range.mp (hT_sub hv)), hcHasEq v hv] at h1
  have hc1 : ({c ∈ T₀.children v | ∃ idx : Fin (agNumY h p), T₀.isAnc c (agAttachVert h p G M arr idx.1)}).card =
      ({c ∈ T₀.children v | ∃ idx < agNumY h p, T₀.isAnc c (agAttachVert h p G M arr idx)}).card := by
    congr 1; ext c; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hc, ⟨idx, ha⟩⟩; exact ⟨hc, ⟨idx.1, idx.2, ha⟩⟩
    · rintro ⟨hc, ⟨idx, hi, ha⟩⟩; exact ⟨hc, ⟨⟨idx, hi⟩, ha⟩⟩
  have hc2 : (Finset.univ.filter fun idx : Fin (agNumY h p) => agAttachVert h p G M arr idx.1 = v).card =
      ((Finset.range (agNumY h p)).filter fun idx => agAttachVert h p G M arr idx = v).card := by
    refine Finset.card_bij (fun idx _ => idx.1) (fun idx hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr idx.2, hi⟩)
      (fun a _ b _ h => Fin.ext h) (fun idx hi => by
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        exact ⟨⟨idx, hi.1⟩, by simp [hi.2], rfl⟩)
  rw [hc1, hc2, Nat.add_comm]; exact h1

private lemma ag_topApex_from_phase1_vars {h p q mgn numY : ℕ} {G : Graph} {M : MinorModel}
    {T₀ : RootedTree} {arr attArr rArr cArr sLeaf sChild selIdx selRows : List ℕ} {u tr : ℕ}
    {attachFn : ℕ → ℕ}
    (hh2 : 2 ≤ h) (hp1 : 1 ≤ p)
    (hq_def : q = apexGridOrder h p) (hmgn_def : mgn = agMargin h p) (hnumY_def : numY = agNumY h p)
    (hattach_def : attachFn = agAttachVert h p G M arr)
    (hG : G.IsValid) (hM : M.IsModel (apexGrid q) G)
    (hMnd : ∀ y < q * q + 1, (M.branch.getD y []).Nodup)
    (hinLen : arr.length = G.n)
    (hinIff : ∀ v < G.n, arr.getD v 0 = 1 ↔ v ∈ M.branch.getD (q * q) [])
    (hT_nodes : T₀.nodes = (M.branch.getD (q * q) []).toFinset)
    (hT_adj : ∀ v ∈ T₀.nodes, v ≠ T₀.root → G.adj.Adj v (T₀.par v))
    (hu_mem : u ∈ T₀.nodes)
    (hattEq : ∀ idx < numY, attArr.getD idx 0 = attachFn idx ∧
      rArr.getD idx 0 = (agCoordY h p idx).1 ∧ cArr.getD idx 0 = (agCoordY h p idx).2)
    (hstarVal : ValidStarList T₀ G.n numY (p ^ 4) u attArr sLeaf sChild (p ^ 4))
    (hvalidR : ValidMarkedRows q p mgn (q - 1 - mgn) selRows)
    (hselOk : ∀ t < p * p, selIdx.getD t 0 < p ^ 4 ∧
      ((tr = 0 ∧ rArr.getD (sLeaf.getD (selIdx.getD t 0) 0) 0 = selRows.getD t 0) ∨
       (tr = 1 ∧ cArr.getD (sLeaf.getD (selIdx.getD t 0) 0) 0 = selRows.getD t 0)))
    (hselInj : ∀ a < p * p, ∀ b < p * p, a ≠ b → selIdx.getD a 0 ≠ selIdx.getD b 0) :
    let Mgrid := explicitGridModel q p mgn (q - 1 - mgn) tr selRows
    let star := agStarOf T₀ G.n p attArr sLeaf sChild selIdx
    let M' := explicitTopApexModel p M Mgrid star
    IsTopApexGrid G p u M' ∧
    (∀ x < p * p, (M'.branch.getD x []).Nodup) ∧
    M'.branch.flatten.length ≤ G.n ∧
    Mgrid.branch.flatten.length ≤ q * q := by
  subst hattach_def hq_def hmgn_def hnumY_def
  exact ag_explicitTopApex_from_phase1 hh2 hp1 hG hM hMnd hinLen hinIff
    hT_nodes hT_adj hu_mem hattEq hstarVal hvalidR hselOk hselInj

private lemma ag_star_box_inj {h p q mgn numY : ℕ} {T₀ : RootedTree} {n u : ℕ}
    {attArr rArr cArr sLeaf sChild : List ℕ} {attachFn : ℕ → ℕ}
    (hq_def : q = apexGridOrder h p) (hmgn_def : mgn = agMargin h p) (hnumY_def : numY = agNumY h p)
    (hattEq : ∀ idx < numY, attArr.getD idx 0 = attachFn idx ∧
      rArr.getD idx 0 = (agCoordY h p idx).1 ∧ cArr.getD idx 0 = (agCoordY h p idx).2)
    (hstarVal : ValidStarList T₀ n numY (p ^ 4) u attArr sLeaf sChild (p ^ 4)) :
    (∀ j < p ^ 4, sLeaf.getD j 0 < numY ∧
      mgn ≤ rArr.getD (sLeaf.getD j 0) 0 ∧ rArr.getD (sLeaf.getD j 0) 0 + mgn < q ∧
      mgn ≤ cArr.getD (sLeaf.getD j 0) 0 ∧ cArr.getD (sLeaf.getD j 0) 0 + mgn < q) ∧
    (∀ j₁ < p ^ 4, ∀ j₂ < p ^ 4, j₁ ≠ j₂ →
      rArr.getD (sLeaf.getD j₁ 0) 0 ≠ rArr.getD (sLeaf.getD j₂ 0) 0 ∨
      cArr.getD (sLeaf.getD j₁ 0) 0 ≠ cArr.getD (sLeaf.getD j₂ 0) 0) := by
  subst hq_def hmgn_def hnumY_def
  refine ⟨fun j hj => ?_, fun j₁ hj₁ j₂ hj₂ hne => ?_⟩
  · have hlf := (hstarVal.2.2.2.1 j hj).1
    have hb := agCoordY_box (h := h) (p := p) hlf
    rw [(hattEq _ hlf).2.1, (hattEq _ hlf).2.2]
    exact ⟨hlf, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩
  · have hl1 := (hstarVal.2.2.2.1 j₁ hj₁).1
    have hl2 := (hstarVal.2.2.2.1 j₂ hj₂).1
    have hne_l := (hstarVal.2.2.2.2 j₁ hj₁ j₂ hj₂ hne).1
    rw [(hattEq _ hl1).2.1, (hattEq _ hl2).2.1, (hattEq _ hl1).2.2, (hattEq _ hl2).2.2]
    by_contra hc; push Not at hc
    exact hne_l (agCoordY_inj (h := h) (p := p) hl1 hl2 (Prod.ext hc.1 hc.2))

set_option maxHeartbeats 1400000 in
private theorem agEntryMain_meets_vars {w h p q mgn side spc numY gm d attCost : ℕ}
    {ws : ℕ → ℕ → ℕ} {prog : Program}
    {f incBuildP markApexP bfsP attachP pruneFindP collectStarP selectRowsP emitTopP : ℕ}
    (hh2 : 2 ≤ h) (hp1 : 1 ≤ p)
    (hdefs : Unit → q = apexGridOrder h p ∧ mgn = agMargin h p ∧ numY = agNumY h p ∧ d = agDeg p)
    (hws_def : ∀ n m, ws n m = (10 * n + 4 * m + 1) + (3 * numY + 2 * p ^ 4 + 3 * q + 2 * (p * p) + 20))
    (hp_le_mgn : p ≤ mgn) (h2mgn_lt_q : 2 * mgn < q) (hd_le_numY : d ≤ numY) (hp4_le_d : p ^ 4 ≤ d)
    (hside_le : side ≤ numY) (_hspc_le : spc ≤ q) (hgm_le : gm ≤ (apexGrid q).m)
    (hp : prog.procs[f]? = some (agEntryMain
      incBuildP markApexP bfsP attachP pruneFindP collectStarP selectRowsP emitTopP))
    (hinc : Meets w prog incBuildP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hmark : Meets w prog markApexP ((agMarkApexSpec w).withCost fun x _ => agMarkApexCost x.1.n))
    (hbfs : Meets w prog bfsP ((agApexBfsSpec w).withCost fun x _ => agApexBfsCost x.1.n x.1.m))
    (hatt_v : Meets w prog attachP ((agAttachSpecVars w h p q mgn side spc numY gm).withCost fun _ _ => attCost))
    (hprune : Meets w prog pruneFindP ((agPruneAndFindSpec w).withCost fun x _ => agPruneAndFindCost x.2.1))
    (hstar : Meets w prog collectStarP ((agCollectStarSpec w).withCost fun x _ => agCollectStarCost x.2.2.1 x.2.1))
    (hsel : Meets w prog selectRowsP ((agSelectRowsSpec w).withCost fun x _ => agSelectRowsCost x.1 x.2.1))
    (hemit : Meets w prog emitTopP ((agEmitTopApexSpec w).withCost fun x _ => agEmitTopApexCost x.1.n x.1.p x.1.q)) :
    Meets w prog f ((agEntryMainSpecVars w h p q mgn side spc numY gm d ws).withCost fun x _ =>
      (x.1.n + 1 + (x.1.m + x.1.m) + (x.1.m + x.1.m)) + Wram.incBuildCost x.1.n x.1.m +
        agMarkApexCost x.1.n + agApexBfsCost x.1.n x.1.m + attCost +
        agPruneAndFindCost x.1.n + agCollectStarCost numY x.1.n +
        agSelectRowsCost p q + agEmitTopApexCost x.1.n p q + 250) := by
  sep_enter ⟨G, M⟩ with hG hM hMnd hscrFit houtFit hgFit hbrOffFit hbrVFit hclFit hqFit hw1
  wr_set p4 := p ^ 4
  wr_set p2 := p * p
  wr_set c2 := q - 1 - mgn
  wr_set incSz := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  have hn_ge_q2 : q * q + 1 ≤ G.n := ag_n_ge_q2_plus_one hM
  have htarg_le : (targets (q * q + 1) fun y => M.branch.getD y []).length ≤ G.n :=
    ag_targets_le_n hM hMnd
  have hscrFit' : scratch + ((10 * G.n + 4 * G.m + 1) +
      (3 * numY + 2 * p4 + 3 * q + 2 * p2 + 20)) < 2 ^ w := by
    rw [← hws_def G.n G.m]; exact hscrFit
  clear hscrFit
  have hsplit_top : Assn.free scratch (ws G.n G.m) =
      Assn.free scratch incSz * Assn.free (scratch + incSz) (9 * G.n + (3 * numY + 2 * p4 + 3 * q + 2 * p2 + 20)) := by
    have hsum : ws G.n G.m =
        incSz + (9 * G.n + (3 * numY + 2 * p4 + 3 * q + 2 * p2 + 20)) := by
      rw [hws_def G.n G.m]; dsimp only [incSz, p4, p2]; wr_omega
    rw [hsum, Assn.free_add]; rfl
  have hMM_unfold : minorModelAssn brOff brVerts clEdges (q * q + 1) M =
      Assn.list brOff (offsets (q * q + 1) fun y => M.branch.getD y []) *
      Assn.list brVerts (targets (q * q + 1) fun y => M.branch.getD y []) *
      Assn.list clEdges M.edge := rfl
  have hap_ne : (M.branch.getD (q * q) []).length ≥ 1 := by
    obtain ⟨⟨v, hv⟩⟩ := (hM.2.2.2.1 (q * q) (Nat.lt_succ_self _)).nonempty
    exact List.length_pos_of_mem hv
  have hap_lt : ∀ v ∈ M.branch.getD (q * q) [], v < G.n :=
    fun v hv => hM.2.2.1 (q * q) (Nat.lt_succ_self _) v hv
  sep_apply hsplit_top
  clear hsplit_top
  sep_apply Wram.list_encode_eq gAddr G
  sep_step -- n
  sep_step -- m
  sep_step -- oG
  sep_step; try subst bG
  sep_apply (Wram.list_encode_eq gAddr G).symm
  sep_apply ag_free_eq_tank_mul_debt scratch incSz
  sep_step from (G, 0) -- incBuildP
  try subst inApex
  have htank0 : Assn.tank (scratch + incSz) 0 = 1 := by simp [Assn.tank]
  sep_apply htank0
  clear htank0
  have hbase_eq : scratch + incSz = scratch + G.n + 1 + (G.m + G.m) + (G.m + G.m) := by
    dsimp only [incSz]; wr_omega
  rw [hbase_eq]
  clear hbase_eq
  wr_set base := scratch + G.n + 1 + (G.m + G.m) + (G.m + G.m) with hbase_def
  have hbase_fit : base + (9 * G.n + (3 * numY + 2 * p4 + 3 * q + 2 * p2 + 20)) < 2 ^ w := by
    dsimp only [base]; wr_omega
  clear hscrFit'
  clear_value base
  have hprune_w : numY + G.n + d + 2 < 2 ^ w := by wr_omega
  have hstar_w : numY + G.n + p4 + 2 < 2 ^ w := by wr_omega
  have hsel_w : p ^ 4 + q + numY + 2 < 2 ^ w := by wr_omega
  have hemit_w : q * q + numY + p ^ 4 + G.n + 10 < 2 ^ w := by wr_omega
  have hrem : base + (G.n + (G.n + (G.n + (G.n + (G.n + (G.n + (G.n + (G.n + (G.n +
      (numY + (numY + (numY + (p4 + (p4 + (q + (q + (q + (p2 + (p2 + 20))))))))))))))))))) < 2 ^ w := by
    wr_omega
  clear hbase_fit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hbfsOrd] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hpar] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hdepth] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hvis] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hleafDeg] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hchildHas] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hhasLeaf] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hrepLeaf] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hattach] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hcoordC] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hstarChild] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hrowCnt] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; rw [← hselIdx] at hrem; clear hfit
  obtain ⟨hfit, hrem⟩ := ag_step_lt hrem; sep_step; clear hfit hrem
  have hpCR : attach + numY = attach + numY := rfl
  have hpSLeaf : coordC + numY = coordC + numY := rfl
  have hpRWho : starChild + p4 = starChild + p4 := rfl
  have hpCWho : rowCnt + q = rowCnt + q := rfl
  have hpSRows : selIdx + p2 = selIdx + p2 := rfl
  wr_set tail3 := 2 * p4 + 3 * q + 2 * p2 + 20
  wr_set tail5 := 3 * q + 2 * p2 + 20
  -- Peel `inApex` only for Step 1 (`agMarkApex`)
  rw [show 9 * G.n + (3 * numY + 2 * p4 + 3 * q + 2 * p2 + 20) =
      G.n + (8 * G.n + (3 * numY + tail3)) by dsimp only [tail3]; wr_omega]
  sep_apply ag_free_peel_eq (r := 8 * G.n + (3 * numY + tail3)) hbfsOrd
  sep_apply hMM_unfold
  -- Step 1: `agMarkApex`
  have hMbrL : M.branch.length = q * q + 1 := hM.1
  have hap_nd : (M.branch.getD (q * q) []).Nodup := hMnd (q * q) (Nat.lt_succ_self _)
  sep_step from (G, q * q, M) with hinLen hinIff hin01 hr0_mem hr0_lt hr0_def
  -- Peel `bfsOrd, par, depth, vis` for Step 2 (`agApexBfs`)
  rw [show 8 * G.n + (3 * numY + tail3) = G.n + (G.n + (G.n + (G.n + (4 * G.n + (3 * numY + tail3))))) by wr_omega]
  sep_apply ag_free_peel_eq hpar
  sep_apply ag_free_peel_eq hdepth
  sep_apply ag_free_peel_eq hvis
  sep_apply ag_free_peel_eq hleafDeg
  -- Step 2: `agApexBfs`
  wr_set B_ap : Finset ℕ := (M.branch.getD (q * q) []).toFinset with hB_ap_def
  have hB_sub : B_ap ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (hap_lt v (List.mem_toFinset.mp hv))
  have hB_conn : G.IsConnectedSet (B_ap : Set ℕ) := by
    have hcoe : (B_ap : Set ℕ) = M.branchSet (q * q) := by ext v; simp [B_ap, MinorModel.branchSet]
    rw [hcoe]; exact hM.2.2.2.1 (q * q) (Nat.lt_succ_self _)
  have hr0_B : r0 ∈ B_ap := by rw [hr0_def]; exact List.mem_toFinset.mpr hr0_mem
  have hinIff_B : ∀ v < G.n, arr.getD v 0 = 1 ↔ v ∈ B_ap := fun v hv => by
    rw [hinIff v hv, List.mem_toFinset]
  clear_value B_ap
  sep_step from (G, B_ap, r0, arr, scratch + G.n + 1 + (G.m + G.m))
    with hQnd hQset hQ0 hparL hdepL hvisL hparR hdepR hparSpec hs_card hs_pos hmono
  -- Fold dead `inc` and `depth * vis` immediately after Step 2
  sep_apply ag_incAssn_le_block hG (o := scratch) (b := scratch + G.n + 1)
    (e := scratch + G.n + 1 + (G.m + G.m)) (by wr_omega) (by wr_omega)
  sep_apply ag_list_append_list (a := depth) (b := vis) hvis hdepL hvisL
  wr_set T₀ : RootedTree := {
    nodes := B_ap
    root := r0
    par := fun v => par_1.getD v 0
    depth := fun v => depth_1.getD v 0
    root_mem := hr0_B
    par_mem := fun v hv hne => (hparSpec v hv hne).1
    depth_par := fun v hv hne => by have := (hparSpec v hv hne).2.2; wr_omega
  } with hT₀_def
  have hT₀_nodes : T₀.nodes = B_ap := rfl
  have hT₀_root : r0 = T₀.root := rfl
  have hpar_T : ∀ v ∈ T₀.nodes, par_1.getD v 0 = T₀.par v := fun _ _ => rfl
  have hmono_T : ∀ a b, a < b → b < Q.length → T₀.depth (Q.getD a 0) ≤ T₀.depth (Q.getD b 0) := hmono
  have hQset_T : Q.toFinset = T₀.nodes := hQset
  have hT_sub : T₀.nodes ⊆ Finset.range G.n := hB_sub
  have hT₀_adj : ∀ v ∈ T₀.nodes, v ≠ T₀.root → G.adj.Adj v (T₀.par v) :=
    fun v hv hne => (hparSpec v hv hne).2.1
  clear hT₀_def hdepL hvisL hdepR
  clear_value T₀
  subst r0
  -- Peel `leafDeg`, keep `(childHas+hasLeaf)` as 1 free, peel `repLeaf, attach, coordR, coordC` for Step 3 (`agAttach`)
  rw [show 4 * G.n + (3 * numY + tail3) = G.n + ((G.n + G.n) + (G.n + (numY + (numY + (numY + tail3))))) by wr_omega]
  sep_apply ag_free_peel_eq hchildHas
  sep_apply Assn.free_add' childHas (G.n + G.n) _
  rw [show childHas + (G.n + G.n) = repLeaf by rw [hrepLeaf, hhasLeaf, Nat.add_assoc]]
  sep_apply ag_free_peel_eq hattach
  sep_apply ag_free_peel_eq hpCR
  sep_apply ag_free_peel_eq (show coordC = attach + numY + numY from hcoordC)
  sep_apply ag_free_peel_eq hpSLeaf
  -- Step 3: `agAttach`
  sep_step from (G, M, arr) with hattInv
  -- Fold dead `inApex` into `block scratch incSz` immediately after Step 3
  have hbase_s : base = scratch + incSz := by rw [hbase_def]; dsimp only [incSz]; simp only [Nat.add_assoc]
  sep_apply ag_block_append_list (a := scratch) (n := incSz) (b := base) hbase_s hinLen
  obtain ⟨hattL_raw, hrArrL_raw, hcArrL_raw, hlDegL, hrLeafL, hattEq, hlDegEq, hrLeafSpec⟩ := hattInv
  have hattL : attArr.length = numY := hattL_raw.trans (hdefs ()).2.2.1.symm
  have hrArrL : rArr.length = numY := hrArrL_raw.trans (hdefs ()).2.2.1.symm
  have hcArrL : cArr.length = numY := hcArrL_raw.trans (hdefs ()).2.2.1.symm
  clear hattL_raw hrArrL_raw hcArrL_raw
  wr_set attachFn : ℕ → ℕ := agAttachVert h p G M arr with hattachFn_def
  have hattMem_T : ∀ idx < numY, attachFn idx ∈ T₀.nodes := fun idx hidx => by
    obtain ⟨hq_def, _, hnumY_def, _⟩ := hdefs ()
    rw [hT₀_nodes, hB_ap_def, List.mem_toFinset]
    have hM' : M.IsModel (apexGrid (apexGridOrder h p)) G := hq_def ▸ hM
    have hinIff' : ∀ v < G.n, arr.getD v 0 = 1 ↔ v ∈ M.branch.getD (apexGridOrder h p * apexGridOrder h p) [] :=
      hq_def ▸ hinIff
    have hidx' : idx < agNumY h p := hnumY_def ▸ hidx
    have hspec := (agAttachVert_spec hG hM' hinLen hinIff' hidx').1
    exact hq_def.symm ▸ hspec
  change ∀ idx < numY, attArr.getD idx 0 = attachFn idx ∧
    rArr.getD idx 0 = (agCoordY h p idx).1 ∧ cArr.getD idx 0 = (agCoordY h p idx).2 at hattEq
  change ∀ v < G.n, lDeg.getD v 0 = ((Finset.range numY).filter fun idx => attachFn idx = v).card at hlDegEq
  change ∀ v < G.n, 0 < lDeg.getD v 0 →
    rLeaf.getD v 0 < numY ∧ attachFn (rLeaf.getD v 0) = v at hrLeafSpec
  clear_value attachFn
  have hlDeg_T : ∀ v ∈ T₀.nodes, lDeg.getD v 0 = ((Finset.range numY).filter fun idx => attachFn idx = v).card :=
    fun v hv => hlDegEq v (Finset.mem_range.mp (hT_sub hv))
  have hrLeaf_T : ∀ v ∈ T₀.nodes, 0 < lDeg.getD v 0 → rLeaf.getD v 0 < numY ∧ attachFn (rLeaf.getD v 0) = v :=
    fun v hv => hrLeafSpec v (Finset.mem_range.mp (hT_sub hv))
  -- Split `(childHas+hasLeaf)` for Step 4 (`agPruneAndFind`)
  sep_apply ag_free_peel_eq (r := G.n) hhasLeaf
  sep_apply (show Assn.free hasLeaf G.n = Assn.list hasLeaf (List.replicate G.n 0) from rfl)
  -- Step 4: `agPruneAndFind`
  sep_step from (T₀, G.n, numY, d, Q, attachFn, lDeg, rLeaf, par_1)
    with _ hcHasL hhLeafL hrLeaf2L htreeSpec huCases
  have hQlen_n : (Q ++ List.replicate (G.n - Q.length) 0).length = G.n := by
    have : Q.length ≤ G.n := by rw [← List.toFinset_card_of_nodup hQnd, hQset]; exact (Finset.card_le_card hB_sub).trans (by simp)
    rw [List.length_append, List.length_replicate]; exact Nat.add_sub_of_le this
  -- Fold dead `leafDeg` and `childHas` into `block depth (2n)` immediately after Step 4
  have hpLDeg_eq : leafDeg = depth + (G.n + G.n) := by rw [hleafDeg, hvis, Nat.add_assoc]
  have hpCHas_eq : childHas = depth + (G.n + G.n + G.n) := by rw [hchildHas, hpLDeg_eq, Nat.add_assoc]
  sep_apply ag_block_append_list (a := depth) (n := G.n + G.n) (b := leafDeg) hpLDeg_eq hlDegL
  sep_apply ag_block_append_list (a := depth) (n := G.n + G.n + G.n) (b := childHas) hpCHas_eq hcHasL
  have hcur_bfs : bfsOrd = scratch + (incSz + G.n) := by rw [hbfsOrd, hbase_s, Nat.add_assoc]
  have hcur_par : par = scratch + (incSz + G.n + G.n) := by rw [hpar, hcur_bfs, Nat.add_assoc]
  have hcur_dep : depth = scratch + (incSz + G.n + G.n + G.n) := by rw [hdepth, hcur_par, Nat.add_assoc]
  have hpHLeaf_d : hasLeaf = depth + (G.n + G.n + G.n + G.n) := by rw [hhasLeaf, hpCHas_eq, Nat.add_assoc]
  have hpRLeaf_d : repLeaf = depth + (G.n + G.n + G.n + G.n + G.n) := by rw [hrepLeaf, hpHLeaf_d, Nat.add_assoc]
  have hpAtt_d : attach = depth + (G.n + G.n + G.n + G.n + G.n + G.n) := by rw [hattach, hpRLeaf_d, Nat.add_assoc]
  sep_step -- if u == n
  · have hlow_raw : ∀ v ∈ T₀.nodes, lDeg.getD v 0 + cHas.getD v 0 < d := by
      rcases huCases with ⟨hlt, _, _⟩ | ⟨_, hlow⟩
      · exact absurd hcond (Nat.ne_of_lt hlt)
      · exact hlow
    have hKh : (completeGraph h).HasMinor G :=
      let ⟨hq_def, _, hnumY_def, hd_def⟩ := hdefs ()
      ag_kh_from_lowDeg hh2 hp1 hq_def hnumY_def hd_def hattachFn_def hG hM hinLen hinIff
        (hT₀_nodes.trans hB_ap_def) hT_sub hT₀_adj hlDegEq (fun v hv => (htreeSpec v hv).2.2.2) hlow_raw
    have hout_sp : Assn.free outAddr (apexGridOutCap p G.n) ≤
        (outAddr ↦ 0) * Assn.block (outAddr + 1) (apexGridOutCap p G.n - 1) := by
      have hk : apexGridOutCap p G.n = (apexGridOutCap p G.n - 1) + 1 :=
        (Nat.sub_add_cancel (ag_outCap_ge1 p G.n)).symm
      rw [hk, Assn.free_succ]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block (outAddr + 1) _)
    sep_apply hout_sp
    sep_step -- mem[outAddr] := 0
    have hpt0 : (outAddr ↦ 0) = Assn.list outAddr [0] := (Assn.list_singleton outAddr 0).symm
    sep_apply hpt0
    -- Merge remaining scratch atoms directly into `Assn.block scratch (ws G.n G.m)` (zero `wr_omega`!)
    sep_apply ag_block_append_list (a := scratch) (n := incSz + G.n) (b := bfsOrd) hcur_bfs hQlen_n
    sep_apply ag_block_append_list (a := scratch) (n := incSz + G.n + G.n) (b := par) hcur_par hparL
    sep_apply ag_block_mul_block (a := scratch) (n := incSz + G.n + G.n + G.n) (m := G.n + G.n + G.n + G.n) (a' := depth) hcur_dep
    have h1 : hasLeaf = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n)) := by rw [hpHLeaf_d, hcur_dep, Nat.add_assoc]
    have h2 : repLeaf = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n) + G.n) := by rw [hrepLeaf, h1, Nat.add_assoc]
    have h3 : attach = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n) + G.n + G.n) := by rw [hattach, h2, Nat.add_assoc]
    have h4 : attach + numY = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n) + G.n + G.n + numY) := by rw [h3, Nat.add_assoc]
    have h5 : coordC = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n) + G.n + G.n + numY + numY) := by rw [hcoordC, h4, Nat.add_assoc]
    have h6 : coordC + numY = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n) + G.n + G.n + numY + numY + numY) := by rw [h5, Nat.add_assoc]
    sep_apply ag_block_append_list (b := hasLeaf) h1 hhLeafL
    sep_apply ag_block_append_list (b := repLeaf) h2 hrLeaf2L
    sep_apply ag_block_append_list (b := attach) h3 hattL
    sep_apply ag_block_append_list (b := attach + numY) h4 hrArrL
    sep_apply ag_block_append_list (b := coordC) h5 hcArrL
    sep_apply ag_block_append_free (b := coordC + numY) (k := tail3) h6
    have hws_b1 : Assn.block scratch (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n) + G.n + G.n + numY + numY + numY + tail3) =
        Assn.block scratch (ws G.n G.m) := by
      congr 1; rw [hws_def G.n G.m]; dsimp only [incSz, tail3, p4, p2]; wr_omega
    sep_apply hws_b1
    refine SE.ret (EvalsTo.const (k := 1) hw1) (by rfl : (((Expr.const 1).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    unfold agEntryMainSpecVars; dsimp only [Spec.withCost]
    simp only [Assn.iSup_mul]
    refine Assn.le_iSup_of gAddr (Assn.le_iSup_of brOff (Assn.le_iSup_of brVerts (Assn.le_iSup_of clEdges
      (Assn.le_iSup_of scratch (Assn.le_iSup_of outAddr (Assn.le_iSup_of [0] ?_))))))
    simp only [mul_assoc]
    refine Assn.le_pure_mul ⟨rfl, rfl, by simp [apexGridOutCap], Or.inl ⟨rfl, hKh⟩⟩ ?_
    refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl) ?_
    · dsimp only [incSz]; push_cast; wr_omega
    · rw [hMM_unfold]; simp only [List.length_cons, List.length_nil, Nat.zero_add, List.prod_cons, List.prod_nil, mul_one]
      sep_entail
  · obtain ⟨hu_lt, hu_mem, hdeg_u⟩ : u < G.n ∧ u ∈ T₀.nodes ∧ d ≤ lDeg.getD u 0 + cHas.getD u 0 := by
      rcases huCases with h1 | ⟨heq, _⟩
      · exact h1
      · exact absurd heq hcond
    have hattMem_arr : ∀ idx < numY, attArr.getD idx 0 ∈ T₀.nodes := fun idx hidx => by
      rw [(hattEq idx hidx).1]; exact hattMem_T idx hidx
    have hhlSpec_arr : ∀ v ∈ T₀.nodes,
        (hLeaf.getD v 0 = 1 ↔ ∃ idx < numY, T₀.isAnc v (attArr.getD idx 0)) ∧
        (hLeaf.getD v 0 = 1 → rLeaf_1.getD v 0 < numY ∧ T₀.isAnc v (attArr.getD (rLeaf_1.getD v 0) 0)) := by
      intro v hv
      have h1 := htreeSpec v hv
      refine ⟨⟨fun h => by obtain ⟨idx, hi, ha⟩ := h1.1.mp h; exact ⟨idx, hi, by rw [(hattEq idx hi).1]; exact ha⟩,
               fun ⟨idx, hi, ha⟩ => h1.1.mpr ⟨idx, hi, by rw [← (hattEq idx hi).1]; exact ha⟩⟩,
              fun h => by obtain ⟨hi, ha⟩ := h1.2.2.1 h; exact ⟨hi, by rw [(hattEq _ hi).1]; exact ha⟩⟩
    have hp4_le_card : p4 ≤ ((Finset.range numY).filter fun idx => attArr.getD idx 0 = u).card +
        ({c ∈ T₀.children u | ∃ idx < numY, T₀.isAnc c (attArr.getD idx 0)}).card := by
      have h1 : lDeg.getD u 0 = ((Finset.range numY).filter fun idx => attArr.getD idx 0 = u).card := by
        rw [hlDegEq u hu_lt]; congr 1; ext idx; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hi, he⟩ => ⟨hi, by rw [(hattEq idx hi).1]; exact he⟩,
               fun ⟨hi, he⟩ => ⟨hi, by rw [← (hattEq idx hi).1]; exact he⟩⟩
      have h2 : cHas.getD u 0 = ({c ∈ T₀.children u | ∃ idx < numY, T₀.isAnc c (attArr.getD idx 0)}).card := by
        rw [(htreeSpec u hu_mem).2.2.2]; congr 1; ext c; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hc, idx, hi, ha⟩ => ⟨hc, idx, hi, by rw [(hattEq idx hi).1]; exact ha⟩,
               fun ⟨hc, idx, hi, ha⟩ => ⟨hc, idx, hi, by rw [← (hattEq idx hi).1]; exact ha⟩⟩
      rw [← h1, ← h2]; exact le_trans hp4_le_d hdeg_u
    -- Peel `starLeaf, starChild` for Step 5 (`agCollectStar`)
    rw [show tail3 = p4 + (p4 + tail5) by dsimp only [tail3, tail5]; wr_omega]
    sep_apply ag_free_peel_eq hstarChild
    sep_apply ag_free_peel_eq hpRWho
    sep_step from (T₀, G.n, numY, p4, u, Q, par_1, hLeaf, rLeaf_1, attArr) with _ hstarVal
    -- Fold dead `bfsOrd`, `hasLeaf`, `repLeaf` immediately after Step 5
    sep_apply ag_block_append_list (a := scratch) (n := incSz + G.n) (b := bfsOrd) hcur_bfs hQlen_n
    sep_apply ag_block_append_list (a := depth) (n := G.n + G.n + G.n + G.n) (b := hasLeaf) hpHLeaf_d hhLeafL
    sep_apply ag_block_append_list (a := depth) (n := G.n + G.n + G.n + G.n + G.n) (b := repLeaf) hpRLeaf_d hrLeaf2L
    have hsLeafL : sLeaf.length = p ^ 4 := hstarVal.1
    obtain ⟨hbox_star, hinj_star⟩ :=
      let ⟨hq_def, hmgn_def, hnumY_def, _⟩ := hdefs ()
      ag_star_box_inj (h := h) (p := p) (q := q) (mgn := mgn) (numY := numY)
        hq_def hmgn_def hnumY_def hattEq hstarVal
    -- Peel `rowWho, rowCnt, colWho, selIdx, selRows` for Step 6 (`agSelectRows`)
    rw [show tail5 = q + (q + (q + (p2 + (p2 + 20)))) by dsimp only [tail5]; wr_omega]
    sep_apply ag_free_peel_eq (show rowCnt = starChild + p4 + q from hrowCnt)
    sep_apply ag_free_peel_eq hpCWho
    sep_apply ag_free_peel_eq (show selIdx = rowCnt + q + q from hselIdx)
    sep_apply ag_free_peel_eq hpSRows
    sep_apply ag_free_peel (selIdx + p2) p2 20
    sep_step from (p, q, mgn, numY, sLeaf, rArr, cArr)
      with htr01 hrWhoL hrCntL hcWhoL hselIdxL hvalidR hselOk hselInj
    -- Fold dead `coordR * coordC` and `rowWho * rowCnt * colWho` immediately after Step 6
    sep_apply ag_list_append_list (a := attach + numY) (b := coordC) hcoordC hrArrL hcArrL
    sep_apply ag_list_append_list (a := starChild + p4) (b := rowCnt) hrowCnt hrWhoL hrCntL
    sep_apply ag_block_append_list (a := starChild + p4) (n := q + q) (b := rowCnt + q) (by rw [hrowCnt, Nat.add_assoc]) hcWhoL
    let ctx : AgEmitCtx := {
      M := M, T₀ := T₀, n := G.n, numY := numY, p := p, q := q,
      c1 := mgn, c2 := c2, tr := tr, par := par_1, attArr := attArr,
      sLeaf := sLeaf, sChild := sChild, selIdx := selIdx_1, selRows := selRows
    }
    have hctx_val : ctx.Valid w := by
      refine ⟨htr01, hvalidR, hT_sub, hparL, hpar_T, hattL, hstarVal.1, hstarVal.2.1, hselIdxL, ?_, ?_, hw1⟩
      · intro sl hsl
        have hsidx := (hselOk sl hsl).1
        have hst := hstarVal.2.2.2.1 _ hsidx
        refine ⟨hsidx, hst.1, ?_⟩
        rcases hst.2 with ⟨hch, _⟩ | ⟨hch_ch, hanc⟩
        · exact Or.inl hch
        · exact Or.inr ⟨hattMem_arr _ hst.1, ((T₀.mem_children_iff).mp hch_ch).1, hanc⟩
      · exact hemit_w
    obtain ⟨hTop, _, hflatV, hflatC⟩ :
        let Mgrid := explicitGridModel q p mgn c2 tr selRows
        let star := agStarOf T₀ G.n p attArr sLeaf sChild selIdx_1
        let M' := explicitTopApexModel p M Mgrid star
        IsTopApexGrid G p u M' ∧
        (∀ x < p * p, (M'.branch.getD x []).Nodup) ∧
        M'.branch.flatten.length ≤ G.n ∧
        Mgrid.branch.flatten.length ≤ q * q :=
      let ⟨hq_def, hmgn_def, hnumY_def, _⟩ := hdefs ()
      ag_topApex_from_phase1_vars (h := h) (p := p) (q := q) (mgn := mgn) (numY := numY)
        hh2 hp1 hq_def hmgn_def hnumY_def hattachFn_def hG hM hMnd
        hinLen hinIff (hT₀_nodes.trans hB_ap_def) hT₀_adj hu_mem hattEq hstarVal hvalidR hselOk hselInj
    wr_set Mgrid := explicitGridModel q p mgn c2 tr selRows
    wr_set star := agStarOf T₀ G.n p attArr sLeaf sChild selIdx_1
    wr_set M' := explicitTopApexModel p M Mgrid star
    have hmEdgeL : M.edge.length = (apexGrid q).m := hM.2.1
    have hout_len_le : (1 :: u :: M'.encode).length ≤ apexGridOutCap p G.n := by
      have h1 := explicitTopApexModel_encode_le (p := p) (G := G) (M := M) (Mgrid := Mgrid) (star := star)
        (by simp [explicitTopApexModel]) (by simpa [M', explicitTopApexModel] using hTop.2.1.2.1) hflatV
      simpa using h1
    have hout_fit : (1 :: u :: M'.encode).length ≤ (List.replicate (apexGridOutCap p G.n) 0).length := by
      rw [List.length_replicate]; exact hout_len_le
    have houtW : (List.replicate (apexGridOutCap p G.n) 0).length < 2 ^ w := by
      rw [List.length_replicate]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ outAddr) houtFit
    have hctx_m : (apexGrid ctx.q).m + ctx.q * ctx.q + 10 < 2 ^ w := by
      dsimp only [ctx]; wr_linarith only [hqFit]
    have hout_sp : Assn.free outAddr (apexGridOutCap p G.n) =
        Assn.list outAddr (List.replicate (apexGridOutCap p G.n) 0) := rfl
    sep_apply hout_sp
    sep_step from (ctx, u, List.replicate (apexGridOutCap p G.n) 0)
    wr_set out := 1 :: u :: M'.encode
    have hout_split : Assn.list outAddr (out ++ (List.replicate (apexGridOutCap p G.n) 0).drop out.length) ≤
        Assn.list outAddr out * Assn.block (outAddr + out.length) (apexGridOutCap p G.n - out.length) := by
      rw [Assn.list_append]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp))
    sep_apply hout_split
    -- Merge remaining 6 live scratch arrays + 4 blocks into `Assn.block scratch (ws G.n G.m)` (zero `wr_omega`!)
    sep_apply ag_block_append_list (a := scratch) (n := incSz + G.n + G.n) (b := par) hcur_par hparL
    sep_apply ag_block_mul_block (a := scratch) (n := incSz + G.n + G.n + G.n) (m := G.n + G.n + G.n + G.n + G.n + G.n) (a' := depth) hcur_dep
    have hm1 : attach = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n + G.n + G.n)) := by rw [hpAtt_d, hcur_dep, Nat.add_assoc]
    have hm2 : attach + numY = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n + G.n + G.n) + numY) := by rw [hm1, Nat.add_assoc]
    have hm3 : coordC + numY = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n + G.n + G.n) + numY + (numY + numY)) := by
      rw [hcoordC, hm2, Nat.add_assoc, Nat.add_assoc]
    have hm4 : starChild = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n + G.n + G.n) + numY + (numY + numY) + p4) := by rw [hstarChild, hm3, Nat.add_assoc]
    have hm5 : starChild + p4 = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n + G.n + G.n) + numY + (numY + numY) + p4 + p4) := by rw [hm4, Nat.add_assoc]
    have hm6 : selIdx = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n + G.n + G.n) + numY + (numY + numY) + p4 + p4 + (q + q + q)) := by
      rw [hselIdx, hrowCnt, hm5]; simp only [Nat.add_assoc]
    have hm7 : selIdx + p2 = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n + G.n + G.n) + numY + (numY + numY) + p4 + p4 + (q + q + q) + p2) := by
      rw [hm6, Nat.add_assoc]
    have hm8 : selIdx + p2 + p2 = scratch + (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n + G.n + G.n) + numY + (numY + numY) + p4 + p4 + (q + q + q) + p2 + p2) := by
      rw [hm7, Nat.add_assoc]
    sep_apply ag_block_append_list (b := attach) hm1 hattL
    sep_apply ag_block_mul_block (m := numY + numY) (a' := attach + numY) hm2
    sep_apply ag_block_append_list (b := coordC + numY) hm3 hstarVal.1
    sep_apply ag_block_append_list (b := starChild) hm4 hstarVal.2.1
    sep_apply ag_block_mul_block (m := q + q + q) (a' := starChild + p4) hm5
    sep_apply ag_block_append_list (b := selIdx) hm6 hselIdxL
    sep_apply ag_block_append_list (b := selIdx + p2) hm7 hvalidR.2.2.2.2.1
    sep_apply ag_block_append_free (b := selIdx + p2 + p2) (k := 20) hm8
    have hws_b2 : Assn.block scratch (incSz + G.n + G.n + G.n + (G.n + G.n + G.n + G.n + G.n + G.n) + numY + (numY + numY) + p4 + p4 + (q + q + q) + p2 + p2 + 20) =
        Assn.block scratch (ws G.n G.m) := by
      congr 1; rw [hws_def G.n G.m]; dsimp only [incSz, p4, p2]; wr_omega
    sep_apply hws_b2
    refine SE.ret (EvalsTo.reg 45) (by rfl : (((Expr.reg 45).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    unfold agEntryMainSpecVars; dsimp only [Spec.withCost]
    simp only [Assn.iSup_mul]
    refine Assn.le_iSup_of gAddr (Assn.le_iSup_of brOff (Assn.le_iSup_of brVerts (Assn.le_iSup_of clEdges
      (Assn.le_iSup_of scratch (Assn.le_iSup_of outAddr (Assn.le_iSup_of out ?_))))))
    simp only [mul_assoc]
    refine Assn.le_pure_mul ⟨rfl, by assumption, hout_len_le, Or.inr ⟨u, M', hTop, rfl⟩⟩ ?_
    refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl) ?_
    · dsimp only [incSz, ctx]; push_cast; wr_omega
    · rw [hMM_unfold]; simp only [List.prod_cons, List.prod_nil, mul_one]; sep_entail

theorem agEntryMain_meets {w h p : ℕ} {prog : Program}
    {f incBuildP markApexP bfsP attachP pruneFindP collectStarP selectRowsP emitTopP : ℕ}
    (hh2 : 2 ≤ h) (hp1 : 1 ≤ p)
    (hp : prog.procs[f]? = some (agEntryMain
      incBuildP markApexP bfsP attachP pruneFindP collectStarP selectRowsP emitTopP))
    (hinc : Meets w prog incBuildP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hmark : Meets w prog markApexP ((agMarkApexSpec w).withCost fun x _ => agMarkApexCost x.1.n))
    (hbfs : Meets w prog bfsP ((agApexBfsSpec w).withCost fun x _ => agApexBfsCost x.1.n x.1.m))
    (hatt : Meets w prog attachP ((agAttachSpec w h p).withCost fun _ _ => agAttachCost h p))
    (hprune : Meets w prog pruneFindP ((agPruneAndFindSpec w).withCost fun x _ => agPruneAndFindCost x.2.1))
    (hstar : Meets w prog collectStarP ((agCollectStarSpec w).withCost fun x _ => agCollectStarCost x.2.2.1 x.2.1))
    (hsel : Meets w prog selectRowsP ((agSelectRowsSpec w).withCost fun x _ => agSelectRowsCost x.1 x.2.1))
    (hemit : Meets w prog emitTopP ((agEmitTopApexSpec w).withCost fun x _ => agEmitTopApexCost x.1.n x.1.p x.1.q)) :
    Meets w prog f
      ((agEntryMainSpecVars w h p (apexGridOrder h p) (agMargin h p) (agSide h p)
        (agSpacing h) (agNumY h p) (grid (apexGridOrder h p) (apexGridOrder h p)).m
        (agDeg p) (apexGridWorkSpace h p)).withCost fun x _ => agEntryMainCost h p x.1.n x.1.m) := by
  have hp_le_mgn : p ≤ agMargin h p := le_max_left p _
  have h2mgn_lt_q : 2 * agMargin h p < apexGridOrder h p := by rw [apexGridOrder_eq]; wr_omega
  have hd_le_numY : agDeg p ≤ agNumY h p := by
    have hsq := agSide_sq_ge h p
    have hk : 1 ≤ ktw18MatchingBound (max 2 h) := by
      unfold ktw18MatchingBound; dsimp only
      have hr : 0 < max 1 (max 2 h * (max 2 h - 1) / 2) := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      exact Nat.succ_le_of_lt (by positivity)
    exact le_trans (Nat.le_mul_of_pos_right (agDeg p) hk) hsq
  have hside_le : agSide h p ≤ agNumY h p := by
    unfold agNumY; exact Nat.le_mul_of_pos_right _ (agSide_pos h p)
  have hspc_le : agSpacing h ≤ apexGridOrder h p := by
    rw [apexGridOrder_eq]
    have h1 : agSpacing h ≤ agSide h p * agSpacing h := Nat.le_mul_of_pos_left _ (agSide_pos h p)
    wr_omega
  have hgm_le : (grid (apexGridOrder h p) (apexGridOrder h p)).m ≤ (apexGrid (apexGridOrder h p)).m := by
    simp [apexGrid, Graph.m]
  have hatt_v := agAttach_meets_vars hatt rfl rfl rfl rfl rfl rfl rfl
  exact agEntryMain_meets_vars hh2 hp1 (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ => rfl)
    hp_le_mgn h2mgn_lt_q hd_le_numY (agDeg_ge_p4 p) hside_le hspc_le hgm_le
    hp hinc hmark hbfs hatt_v hprune hstar hsel hemit

/-! ## Section 2: Verification of parameter-free `agEntry` -/

private lemma free_split_agEntry (hp outCap ws bud r : ℕ) (hfit : 12 + outCap + ws ≤ bud) :
    Assn.free hp (bud + r) =
      (hp ↦ 0) * (hp + 1 ↦ 0) * Assn.free (hp + 2) 10 *
      Assn.free (hp + 12) outCap * Assn.free (hp + 12 + outCap) ws *
      Assn.free (hp + 12 + outCap + ws) r *
      Assn.free (hp + 12 + outCap + ws + r) (bud - (12 + outCap + ws)) := by
  have hsum : bud + r = 1 + (1 + (10 + (outCap + (ws + (r + (bud - (12 + outCap + ws))))))) := by wr_omega
  have h1 : ∀ a, Assn.list a (List.replicate 1 0) = (a ↦ 0) := fun a => by simp [Assn.list]
  rw [hsum, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add,
    h1, h1]
  change (hp ↦ 0) * ((hp + 1 ↦ 0) * (Assn.free (hp + 1 + 1) 10 *
    (Assn.free (hp + 1 + 1 + 10) outCap * (Assn.free (hp + 1 + 1 + 10 + outCap) ws *
      (Assn.free (hp + 1 + 1 + 10 + outCap + ws) r *
        Assn.free (hp + 1 + 1 + 10 + outCap + ws + r) (bud - (12 + outCap + ws))))))) = _
  rw [show hp + 1 + 1 = hp + 2 by wr_omega, show hp + 2 + 10 = hp + 12 by wr_omega]
  ac_rfl

private lemma graph_encode_len_eq (G : Graph) : G.encode.length = 2 + (G.m + G.m) := by
  have hgo : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun p => [p.1, p.2]).length = ps.length + ps.length := by
    intro ps; induction ps with
    | nil => simp
    | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; wr_omega
  simp only [Graph.encode, encPairs, Graph.m, List.length_cons, hgo]
  wr_omega

set_option maxHeartbeats 800000 in
theorem agEntry_meets {w : ℕ} {prog : Program} {f compP mainP : ℕ}
    (hp : prog.procs[f]? = some (agEntry compP mainP))
    (hcomp : Meets w prog compP ((agComputeParamsSpec w).withCost fun x _ => agComputeParamsCost x.1 x.2))
    (hmain : ∀ h p, 2 ≤ h → 1 ≤ p →
      Meets w prog mainP
        ((agEntryMainSpecVars w h p (apexGridOrder h p) (agMargin h p) (agSide h p)
          (agSpacing h) (agNumY h p) (grid (apexGridOrder h p) (apexGridOrder h p)).m
          (agDeg p) (apexGridWorkSpace h p)).withCost fun x _ => agEntryMainCost h p x.1.n x.1.m)) :
    Meets w prog f (apexGridSpec w fun x => apexGridTimeConst x.1 x.2) := by
  sep_enter inp with hG hM hMnd hgFit hbrOffFit hbrVFit hclFit hhpFit
  rcases inp with ⟨h, p, G, M, r⟩
  dsimp only at hG hM hMnd hgFit hbrOffFit hbrVFit hclFit hhpFit ⊢
  wr_set q := apexGridOrder h p
  wr_set mgn := agMargin h p
  wr_set side := agSide h p
  wr_set spc := agSpacing h
  wr_set numY := agNumY h p
  wr_set gm := (grid q q).m
  wr_set d := agDeg p
  wr_set p4 := p ^ 4
  wr_set p2 := p * p
  wr_set c2 := q - 1 - mgn
  wr_set outCap := apexGridOutCap p G.n
  wr_set wsFun : ℕ → ℕ → ℕ := apexGridWorkSpace h p
  wr_set ws := wsFun G.n G.m
  wr_set bud := apexGridTimeConst h p * (G.size + 1)
  wr_set compC := agComputeParamsCost h p
  wr_set mainCFun : ℕ → ℕ → ℕ := agEntryMainCost h p
  have hn_ge_q2 : q * q + 1 ≤ G.n := ag_n_ge_q2_plus_one hM
  have hbud_ge := ag_total_budget_le h p G.n G.m hn_ge_q2
  have hsz_eq : G.size + 1 = G.n + G.m + 1 := rfl
  have hcost_le : compC + mainCFun G.n G.m + 300 ≤ bud := by
    dsimp only [bud, compC, mainCFun]; rw [hsz_eq]; exact hbud_ge.1
  have hspace_le : 12 + outCap + ws ≤ bud := by
    dsimp only [bud, outCap, ws, wsFun]; rw [hsz_eq]; exact hbud_ge.2.1
  have hcomp_fit : 4 * agNumY h p + 2 * apexGridOrder h p * apexGridOrder h p + 20 < 2 ^ w := by
    have : 4 * numY + 2 * q * q + 20 ≤ bud := by
      dsimp only [bud, numY, q]; rw [hsz_eq]; exact hbud_ge.2.2.1
    change 4 * numY + 2 * q * q + 20 < 2 ^ w
    wr_omega
  have hqFit : (apexGrid q).m + numY + q * q + p4 + 20 < 2 ^ w := by
    have : (apexGrid q).m + numY + q * q + p4 + 20 ≤ bud := by
      dsimp only [bud, numY, q, p4]; rw [hsz_eq]; exact hbud_ge.2.2.2
    wr_omega
  have hgFit2 : gAddr + 2 + (G.m + G.m) < 2 ^ w := by
    rw [graph_encode_len_eq] at hgFit; wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have houtCap_eq : G.n + 3 * p2 + 10 = outCap := by
    unfold outCap apexGridOutCap; dsimp only [p2]; ring
  have hws_eq : (10 * G.n + 4 * G.m + 1) + (3 * numY + 2 * p4 + 3 * q + 2 * p2 + 20) = ws := rfl
  have hwsFun_eq : wsFun G.n G.m = ws := rfl
  have hhp12_w : hp_1 + 12 < 2 ^ w := by wr_omega
  have hscr_w : hp_1 + 12 + outCap < 2 ^ w := by wr_omega
  have hv_w : hp_1 + 12 + outCap + ws < 2 ^ w := by wr_omega
  have h10n_w : 10 * G.n + 4 * G.m + 1 < 2 ^ w := by
    have : 10 * G.n + 4 * G.m + 1 ≤ ws := by
      dsimp only [ws, wsFun, apexGridWorkSpace]; wr_omega
    wr_omega
  have hrest_w : 3 * numY + 2 * p4 + 3 * q + 2 * p2 + 20 < 2 ^ w := by
    have : 3 * numY + 2 * p4 + 3 * q + 2 * p2 + 20 ≤ ws := by
      dsimp only [ws, wsFun, apexGridWorkSpace]; wr_omega
    wr_omega
  have h3p2_w : 3 * p2 < 2 ^ w := by
    have h3 : 3 * p2 = 3 * p * p := by dsimp only [p2]; ring
    have : 3 * p2 ≤ outCap := by unfold outCap apexGridOutCap; wr_omega
    wr_omega
  have hout_ge1 : 1 ≤ outCap := ag_outCap_ge1 p G.n
  have hcap4 : 4 ≤ outCap := by unfold outCap apexGridOutCap; wr_omega
  have houtCap_def : apexGridOutCap p G.n = outCap := rfl
  have hq_def : apexGridOrder h p = q := rfl
  have hbud_def : apexGridTimeConst h p * (G.size + 1) = bud := rfl
  have hv_le_bud : hp_1 + 12 + outCap + ws ≤ hp_1 + apexGridTimeConst h p * (G.size + 1) := by
    rw [hbud_def]; wr_omega
  have hplist : agParamList h p = [q, mgn, side, spc, numY, gm, d, p4, p2, c2] := rfl
  have hcompC_eq : agComputeParamsCost h p = compC := rfl
  have hmain_v : 2 ≤ h → 1 ≤ p →
      Meets w prog mainP
        ((agEntryMainSpecVars w h p q mgn side spc numY gm d wsFun).withCost fun x _ =>
          mainCFun x.1.n x.1.m) := hmain h p
  clear hmain hbud_ge
  clear_value q mgn side spc numY gm d outCap wsFun ws bud compC mainCFun
  have hlen10 : ([q, mgn, side, spc, numY, gm, d, p4, p2, c2] : List ℕ).length = 10 := rfl
  sep_apply free_split_agEntry hp_1 outCap ws bud r hspace_le
  sep_step from (h, p) -- compP(h, p, hp + 2)
  sep_apply (congrArg (Assn.list (hp_1 + 2)) hplist)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step -- load 10 params
  rw [show q_1 = q from hq_1, show mgn_1 = mgn from hmgn_1, show side_1 = side from hside_1,
    show spc_1 = spc from hspc_1, show numY_1 = numY from hnumY_1, show gm_1 = gm from hgm_1,
    show d_1 = d from hd_1, show p4_1 = p4 from hp4_1, show p2_1 = p2 from hp2_1,
    show c2_1 = c2 from hc2_1]
  clear hq_1 q_1 hmgn_1 mgn_1 hside_1 side_1 hspc_1 spc_1 hnumY_1 numY_1
    hgm_1 gm_1 hd_1 d_1 hp4_1 p4_1 hp2_1 p2_1 hc2_1 c2_1
  sep_apply Wram.list_encode_eq gAddr G
  sep_step; sep_step -- n, m
  sep_apply (Wram.list_encode_eq gAddr G).symm
  sep_step -- outPtr := hp + 12
  sep_step -- outCap
  rw [houtCap_1.trans houtCap_eq]; clear houtCap_1 outCap_1
  sep_step -- scratch
  subst scratch
  sep_step -- ws
  rw [hws_1.trans hws_eq]; clear hws_1 ws_1
  sep_step -- v
  subst v
  sep_step -- outLen := 0
  sep_apply (Assn.list_le_block (a := hp_1 + 2) (n := 10) hlen10)
  sep_step -- if h < 2
  · -- Branch 1: `h ≤ 1`
    have hh1 : h ≤ 1 := by wr_omega
    have hn_pos : 0 < G.n := by wr_omega
    have hout_sp : Assn.free (hp_1 + 12) outCap =
        Assn.list (hp_1 + 12) (List.replicate outCap 0) := rfl
    sep_apply hout_sp
    sep_step -- mem[outPtr] := 0
    sep_step -- outLen := 1
    have hset0 : (List.replicate outCap 0).set 0 0 = [0] ++ List.replicate (outCap - 1) 0 := by
      cases hc : outCap with
      | zero => wr_omega
      | succ k => simp [List.replicate_succ]
    sep_apply (congrArg (Assn.list (hp_1 + 12)) hset0)
    have hsp1 : Assn.list (hp_1 + 12) ([0] ++ List.replicate (outCap - 1) 0) =
        Assn.list (hp_1 + 12) [0] * Assn.list (hp_1 + 12 + 1) (List.replicate (outCap - 1) 0) := by
      rw [Assn.list_append]; rfl
    sep_apply hsp1
    sep_apply (Assn.list_le_block (a := hp_1 + 12 + 1) (n := outCap - 1) List.length_replicate)
    sep_apply (Assn.free_le_block (hp_1 + 12 + outCap) ws)
    sep_apply (ag_block_mul_block (a := hp_1 + 12 + 1) (n := outCap - 1) (m := ws) (a' := hp_1 + 12 + outCap) (by wr_omega))
    sep_step -- mem[hp] := outPtr
    sep_step -- mem[hp + 1] := outLen
    sep_step -- finish seq before ret
    have hvalid_out : IsApexGridOutput h p G [0] := Or.inl ⟨rfl, ag_hasMinor_complete_le_one hh1 hn_pos⟩
    sep_apply (congrArg (fun x => minorModelAssn brOff brVerts clEdges (x * x + 1) M) hq_def.symm)
    sep_apply (congrArg (Assn.block (hp_1 + 2)) (show 10 = hp_1 + 12 - (hp_1 + 2) by wr_omega))
    sep_apply (congrArg (Assn.block (hp_1 + 12 + 1)) (show outCap - 1 + ws = hp_1 + 12 + outCap + ws - (hp_1 + 12 + 1) by wr_omega))
    refine SE.ret (EvalsTo.reg 24) (by rfl : (((Expr.reg 24).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    unfold apexGridSpec; dsimp only [Outcome.value, argRegs]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Assn.iSup_mul]
    refine Assn.le_iSup_of gAddr (Assn.le_iSup_of brOff (Assn.le_iSup_of brVerts (Assn.le_iSup_of clEdges
      (Assn.le_iSup_of hp_1 (Assn.le_iSup_of (hp_1 + 12) (Assn.le_iSup_of [0] ?_))))))
    simp only [mul_assoc]
    refine Assn.le_pure_mul ⟨trivial, by wr_omega, by simp only [List.length_cons, List.length_nil]; wr_omega, hv_le_bud, hvalid_out⟩ ?_
    wr_set mm := minorModelAssn brOff brVerts clEdges (apexGridOrder h p * apexGridOrder h p + 1) M
    wr_set gA := Assn.list gAddr G.encode
    clear_value mm gA
    have hgc1 : Assn.free (hp_1 + 12 + outCap + ws + r) (bud - (12 + outCap + ws)) ≤ Assn.gc :=
      (Assn.noDebt_list _ _).le_gc
    refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl) ?_
    · rw [hcompC_eq]; wr_linarith only [hcost_le]
    · simp only [List.length_cons, List.length_nil, Nat.zero_add, List.prod_cons, List.prod_nil, mul_one]
      sep_entail
  · -- `2 ≤ h`
    have hh2 : 2 ≤ h := by wr_omega
    sep_step -- if p == 0
    · -- Branch 2: `h ≥ 2, p = 0`
      have hp0 : p = 0 := by wr_omega
      have hMM_unfold : minorModelAssn brOff brVerts clEdges (q * q + 1) M =
          Assn.list brOff (offsets (q * q + 1) fun y => M.branch.getD y []) *
          Assn.list brVerts (targets (q * q + 1) fun y => M.branch.getD y []) *
          Assn.list clEdges M.edge := rfl
      sep_apply hMM_unfold
      wr_set fB : ℕ → List ℕ := fun y => M.branch.getD y []
      have hne_ap : (fB (q * q)).length ≥ 1 := by
        obtain ⟨⟨v, hv⟩⟩ := (hM.2.2.2.1 (q * q) (Nat.lt_succ_self _)).nonempty
        exact List.length_pos_of_mem hv
      have hoff_len : (offsets (q * q + 1) fB).length = q * q + 2 := length_offsets (q * q + 1) fB
      have htarg_le : (targets (q * q + 1) fB).length ≤ G.n := ag_targets_le_n hM hMnd
      have hO0 : (offsets (q * q + 1) fB)[q * q]'(by rw [length_offsets]; wr_omega) = start fB (q * q) := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD fB (by wr_omega)]
      have hst_lt : start fB (q * q) < (targets (q * q + 1) fB).length := by
        rw [length_targets]; have := start_succ fB (q * q); wr_omega
      have hu_get : (targets (q * q + 1) fB)[start fB (q * q)]'hst_lt = (fB (q * q))[0]'(by wr_omega) := by
        simpa using ag_targets_getElem_add fB (Nat.lt_succ_self (q * q)) (by wr_omega : 0 < (fB (q * q)).length)
      have hu_lt : (fB (q * q))[0]'(by wr_omega) < G.n :=
        hM.2.2.1 (q * q) (Nat.lt_succ_self _) _ (List.getElem_mem (by wr_omega))
      wr_set u0 := (fB (q * q))[0]'(by wr_omega)
      have hout_sp4 : Assn.free (hp_1 + 12) outCap =
          (hp_1 + 12 ↦ 0) * (hp_1 + 12 + 1 ↦ 0) * (hp_1 + 12 + 2 ↦ 0) * (hp_1 + 12 + 3 ↦ 0) *
          Assn.free (hp_1 + 12 + 4) (outCap - 4) := by
        have hsum : outCap = 1 + (1 + (1 + (1 + (outCap - 4)))) := by wr_omega
        have h1 : ∀ a, Assn.list a (List.replicate 1 0) = (a ↦ 0) := fun a => by simp [Assn.list]
        conv_lhs => rw [hsum]
        rw [Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, h1, h1, h1, h1]
        rw [show hp_1 + 12 + 1 + 1 = hp_1 + 12 + 2 by wr_omega,
          show hp_1 + 12 + 2 + 1 = hp_1 + 12 + 3 by wr_omega,
          show hp_1 + 12 + 3 + 1 = hp_1 + 12 + 4 by wr_omega]
        ac_rfl
      sep_apply hout_sp4
      have hlist_pt : ∀ (a : ℕ) (l : List ℕ) (i : ℕ) (hi : i < l.length),
          Assn.list a l = Assn.list a (l.take i) * (a + i ↦ l[i]'hi) * Assn.list (a + i + 1) (l.drop (i + 1)) := by
        intro a l i hi
        have hsp : l = l.take i ++ l[i]'hi :: l.drop (i + 1) := by
          rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
        conv_lhs => rw [hsp]
        rw [Assn.list_append, List.length_take_of_le (by wr_omega), Assn.list_cons, mul_assoc]
      have hbrOff_pt : Assn.list brOff (offsets (q * q + 1) fB) =
          Assn.list brOff ((offsets (q * q + 1) fB).take (q * q)) *
          (brOff + q * q ↦ start fB (q * q)) *
          Assn.list (brOff + q * q + 1) ((offsets (q * q + 1) fB).drop (q * q + 1)) := by
        rw [← hO0]; exact hlist_pt brOff _ (q * q) (by wr_omega)
      have hbrV_pt : Assn.list brVerts (targets (q * q + 1) fB) =
          Assn.list brVerts ((targets (q * q + 1) fB).take (start fB (q * q))) *
          (brVerts + start fB (q * q) ↦ u0) *
          Assn.list (brVerts + start fB (q * q) + 1) ((targets (q * q + 1) fB).drop (start fB (q * q) + 1)) := by
        rw [← hu_get]; exact hlist_pt brVerts _ (start fB (q * q)) hst_lt
      sep_apply hbrOff_pt
      sep_apply hbrV_pt
      sep_step; sep_step -- st := mem[brOff + q * q]
      sep_step; sep_step -- u := mem[brVerts + st]
      sep_apply hbrOff_pt.symm
      sep_apply hbrV_pt.symm
      sep_apply hMM_unfold.symm
      sep_step; sep_step -- mem[outPtr] := 1
      sep_step; sep_step -- mem[outPtr + 1] := u
      sep_step; sep_step -- mem[outPtr + 2] := 0
      sep_step; sep_step -- mem[outPtr + 3] := 0
      sep_step -- outLen := 4
      sep_step -- mem[hp] := outPtr
      sep_step -- mem[hp + 1] := outLen
      have hlist4 : (hp_1 + 12 ↦ 1) * (hp_1 + 12 + 1 ↦ u0) * (hp_1 + 12 + 2 ↦ 0) * (hp_1 + 12 + 3 ↦ 0) =
          Assn.list (hp_1 + 12) [1, u0, 0, 0] := by
        simp only [Assn.list, mul_one]
        rw [show hp_1 + 12 + 1 + 1 = hp_1 + 12 + 2 by wr_omega,
          show hp_1 + 12 + 2 + 1 = hp_1 + 12 + 3 by wr_omega]
        ac_rfl
      sep_apply hlist4
      sep_apply (Assn.free_le_block (hp_1 + 12 + 4) (outCap - 4))
      sep_apply (Assn.free_le_block (hp_1 + 12 + outCap) ws)
      sep_apply (ag_block_mul_block (a := hp_1 + 12 + 4) (n := outCap - 4) (m := ws) (a' := hp_1 + 12 + outCap) (by wr_omega))
      have hvalid_out : IsApexGridOutput h p G [1, u0, 0, 0] := by
        rw [hp0]
        exact Or.inr ⟨u0, ⟨[], []⟩, ag_isTopApexGrid_zero hu_lt, by simp [MinorModel.encode, encLists, encList]⟩
      sep_apply (congrArg (fun x => minorModelAssn brOff brVerts clEdges (x * x + 1) M) hq_def.symm)
      sep_apply (congrArg (Assn.block (hp_1 + 2)) (show 10 = hp_1 + 12 - (hp_1 + 2) by wr_omega))
      sep_apply (congrArg (Assn.block (hp_1 + 12 + 4)) (show outCap - 4 + ws = hp_1 + 12 + outCap + ws - (hp_1 + 12 + 4) by wr_omega))
      refine SE.ret (EvalsTo.reg 24) (by rfl : (((Expr.reg 24).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
      unfold apexGridSpec; dsimp only [Outcome.value, argRegs]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Assn.iSup_mul]
      refine Assn.le_iSup_of gAddr (Assn.le_iSup_of brOff (Assn.le_iSup_of brVerts (Assn.le_iSup_of clEdges
        (Assn.le_iSup_of hp_1 (Assn.le_iSup_of (hp_1 + 12) (Assn.le_iSup_of [1, u0, 0, 0] ?_))))))
      simp only [mul_assoc]
      refine Assn.le_pure_mul ⟨trivial, by wr_omega, by simp only [List.length_cons, List.length_nil]; wr_omega, hv_le_bud, hvalid_out⟩ ?_
      wr_set mm := minorModelAssn brOff brVerts clEdges (apexGridOrder h p * apexGridOrder h p + 1) M
      wr_set gA := Assn.list gAddr G.encode
      clear_value mm gA
      have hgc1 : Assn.free (hp_1 + 12 + outCap + ws + r) (bud - (12 + outCap + ws)) ≤ Assn.gc :=
        (Assn.noDebt_list _ _).le_gc
      refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl) ?_
      · rw [hcompC_eq]; wr_linarith only [hcost_le]
      · simp only [show ([1, u0, 0, 0] : List ℕ).length = 4 from rfl, List.prod_cons, List.prod_nil, mul_one]
        sep_entail
    · -- Branch 3: `h ≥ 2, p ≥ 1`
      have hp1 : 1 ≤ p := by wr_omega
      have hmain_hp := hmain_v hh2 hp1
      sep_apply (congrArg (Assn.free (hp_1 + 12)) houtCap_def.symm)
      sep_apply (congrArg (Assn.free (hp_1 + 12 + outCap)) hwsFun_eq.symm)
      sep_step from (G, M) with hout_le hvalid_out
      sep_apply (congrArg (fun x => Assn.block (hp_1 + 12 + out.length) (x - out.length)) houtCap_def)
      sep_apply (congrArg (Assn.block (hp_1 + 12 + outCap)) hwsFun_eq)
      sep_apply (ag_block_mul_block (a := hp_1 + 12 + out.length) (n := outCap - out.length) (m := ws)
        (a' := hp_1 + 12 + outCap) (by wr_omega))
      sep_step -- mem[hp] := outPtr
      sep_step -- mem[hp + 1] := outLen
      sep_step -- return v
      · rw [hq_def]
        have hgc1 : Assn.free (hp_1 + 12 + outCap + ws + r) (bud - (12 + outCap + ws)) ≤ Assn.gc :=
          (Assn.noDebt_list _ _).le_gc
        refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl) ?_
        · rw [hcompC_eq]; wr_linarith only [hcost_le]
        · sep_entail

/-! ## Section 3: One deterministic parameter-free module (`apexGridMod`) and contract -/

/-- Entry-point module for `[KPS, Lemma 5.7]` (independent of `h` and `p`). -/
def agMainMod : Module String :=
  ⟨[("apexGrid", fun idx => agEntry (idx "agComputeParams") (idx "agEntryMain")),
    ("agEntryMain", fun idx => agEntryMain (idx "incBuild") (idx "agMarkApex") (idx "agApexBfs")
      (idx "agAttach") (idx "agPruneAndFind") (idx "agCollectStar") (idx "agSelectRows")
      (idx "agEmitTopApex"))]⟩

/-- Complete list of sub-modules forming `apexGridMod` (independent of `h` and `p`). -/
def apexGridMods : List (Module String) :=
  [agMainMod, agParamsMod, agEmitMod, agTreeMod, Wram.incMod, arrayMod]

/-- One self-contained deterministic linkable `Module String` for `[KPS, Lemma 5.7]`,
independent of parameters `h` and `p`. Exports `"apexGrid"` and `"apexGridOrder"`. -/
def apexGridMod : Module String :=
  ⟨linkProcs apexGridMods⟩

theorem apexGridMod_names_nodup : apexGridMod.names.Nodup := by
  fast_names_nodup

theorem apexGridMod_noRand : apexGridMod.NoRand := by
  have hMain : agMainMod.NoRand := by unfold agMainMod; wram_no_rand
  have hParams : agParamsMod.NoRand := agParamsMod_noRand
  have hEmit : agEmitMod.NoRand := agEmitMod_noRand
  have hTree : agTreeMod.NoRand := agTreeMod_noRand
  have hInc : Wram.incMod.NoRand := Wram.incMod_noRand
  have hArr : arrayMod.NoRand := by unfold arrayMod; wram_no_rand
  intro q hq idx
  simp only [apexGridMod, apexGridMods, linkProcs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hq
  rcases hq with hq | hq | hq | hq | hq | hq
  · exact hMain q hq idx
  · exact hParams q hq idx
  · exact hEmit q hq idx
  · exact hTree q hq idx
  · exact hInc q hq idx
  · exact hArr q hq idx

private lemma placed_of_mem_apexGridMods {m : Module String} {prog : Program} {idx : String → ℕ}
    (hP : apexGridMod.Placed prog idx) (hm : m ∈ apexGridMods) : m.Placed prog idx :=
  fun n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-- **Module placement theorem for `"apexGridOrder"`**: in any program placing `apexGridMod` and
at any word size `w`, `"apexGridOrder"` evaluates `apexGridOrder h p` at run time. -/
theorem apexGridMod_order_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hP : apexGridMod.Placed prog idx) :
    Meets w prog (idx "apexGridOrder") (apexGridOrderSpec w fun x => apexGridOrderCost x.1 x.2) := by
  have hP_params : agParamsMod.Placed prog idx :=
    placed_of_mem_apexGridMods hP (by simp [apexGridMods])
  have hmax := agMax_meets (w := w) (get_proc hP_params "agMax")
  have hsqrt := agIntSqrt_meets (w := w) (get_proc hP_params "agIntSqrt")
  have hcomp := agComputeParams_meets (w := w) (get_proc hP_params "agComputeParams") hmax hsqrt
  exact agOrderEntry_meets (get_proc hP_params "apexGridOrder") hcomp

/-- **Module placement theorem for `"apexGrid"` (`[KPS, Lemma 5.7]`):** in any program placing
`apexGridMod` and at any word size `w`, `"apexGrid"` takes `(h, p)` at run time together with a
valid graph `G` and an `apexGrid (apexGridOrder h p)`-minor model `M`, and deterministically writes
either `[0]` certifying `(completeGraph h).HasMinor G` or `1 :: u :: M'.encode` certifying an
explicit top-apex grid `IsTopApexGrid G p u M'`, in time and space
`apexGridTimeConst h p * (G.size + 1)`. -/
theorem apexGridMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hP : apexGridMod.Placed prog idx) :
    Meets w prog (idx "apexGrid") (apexGridSpec w fun x => apexGridTimeConst x.1 x.2) := by
  have hP_main : agMainMod.Placed prog idx := placed_of_mem_apexGridMods hP (by simp [apexGridMods])
  have hP_params : agParamsMod.Placed prog idx := placed_of_mem_apexGridMods hP (by simp [apexGridMods])
  have hP_emit : agEmitMod.Placed prog idx := placed_of_mem_apexGridMods hP (by simp [apexGridMods])
  have hP_tree : agTreeMod.Placed prog idx := placed_of_mem_apexGridMods hP (by simp [apexGridMods])
  have hP_inc : Wram.incMod.Placed prog idx := placed_of_mem_apexGridMods hP (by simp [apexGridMods])
  have hP_arr : arrayMod.Placed prog idx := placed_of_mem_apexGridMods hP (by simp [apexGridMods])
  have hEntry := get_proc hP_main "apexGrid"
  by_cases hw1 : 1 < 2 ^ w
  · have hmax := agMax_meets (w := w) (get_proc hP_params "agMax")
    have hsqrt := agIntSqrt_meets (w := w) (get_proc hP_params "agIntSqrt")
    have hcomp := agComputeParams_meets (w := w) (get_proc hP_params "agComputeParams") hmax hsqrt
    have hcopy := Wram.arrayMod_copySlice_meets (w := w) hP_arr
    have hinc := Wram.incMod_incBuild_meets hw1 hP_arr hP_inc
    have hmark := agMarkApex_meets (w := w) (get_proc hP_tree "agMarkApex")
    have hbfs := agApexBfs_meets (w := w) (get_proc hP_tree "agApexBfs")
    have hprune := agPruneAndFind_meets (w := w) (get_proc hP_tree "agPruneAndFind")
    have hstar := agCollectStar_meets (w := w) (get_proc hP_tree "agCollectStar")
    have hsel := agSelectRows_meets (w := w) (get_proc hP_tree "agSelectRows")
    have happ := agAppendCell_meets (w := w) (get_proc hP_emit "agAppendCell") hcopy
    have hhSeg := agEmitHorizSeg_meets (w := w) (get_proc hP_emit "agEmitHorizSeg") happ
    have hvSeg := agEmitVertSeg_meets (w := w) (get_proc hP_emit "agEmitVertSeg") happ
    have hstem := agEmitStem_meets (w := w) (get_proc hP_emit "agEmitStem") hvSeg
    have huturn := agEmitUTurn_meets (w := w) (get_proc hP_emit "agEmitUTurn") hhSeg hvSeg
    have hstarP := agAppendStarPath_meets (w := w) (get_proc hP_emit "agAppendStarPath")
    have hbr := agEmitOneBranch_meets (w := w) (get_proc hP_emit "agEmitOneBranch") hhSeg hstem huturn hstarP
    have hed := agEmitEdges_meets (w := w) (get_proc hP_emit "agEmitEdges")
    have hemit := agEmitTopApex_meets (w := w) (get_proc hP_emit "agEmitTopApex") hbr hed
    have hmainP := get_proc hP_main "agEntryMain"
    have hatt_all : ∀ h p, Meets w prog (idx "agAttach") ((agAttachSpec w h p).withCost fun _ _ => agAttachCost h p) :=
      fun h p => agAttach_meets (w := w) (h := h) (p := p) (get_proc hP_tree "agAttach")
    exact agEntry_meets hEntry hcomp fun h p hh2 hp1 =>
      agEntryMain_meets hh2 hp1 hmainP hinc hmark hbfs (hatt_all h p) hprune hstar hsel hemit
  · sep_enter inp with _ _ _ _ _ _ _ hhpFit
    have hbud : 2000 ≤ apexGridTimeConst inp.h inp.p * (inp.G.size + 1) := by
      have h1 : 2000 ≤ apexGridTimeConst inp.h inp.p := by unfold apexGridTimeConst; wr_omega
      exact le_trans h1 (Nat.le_mul_of_pos_right _ (by wr_omega))
    wr_omega

/-- **`ApexGridContract` holds**: `apexGridMod` satisfies the module contract for `[KPS, Lemma 5.7]`
with computable linear-time/space factor `apexGridTimeConst` and runtime order evaluator
`apexGridOrder`. -/
theorem apexGrid_contract : ApexGridContract :=
  ⟨fun x => apexGridTimeConst x.1 x.2, fun x => apexGridOrderCost x.1 x.2,
   computable_apexGridTimeConst, computable_apexGridOrderCost,
   apexGridMod, "apexGrid", "apexGridOrder",
   apexGridMod_noRand, apexGridMod_names_nodup,
   by simp [apexGridMod, apexGridMods, agMainMod, linkProcs, Module.names],
   by simp [apexGridMod, apexGridMods, agParamsMod, agMainMod, linkProcs, Module.names],
   fun _ _ _ hP => ⟨apexGridMod_meets hP, apexGridMod_order_meets hP⟩⟩

end

end MinorDecomp
