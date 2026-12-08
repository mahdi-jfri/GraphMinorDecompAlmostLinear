module

public import MinorDecomp.Dyn.WramRefineGraftModFacts
public import MinorDecomp.Dyn.WramRefineGraftPhase1
public import MinorDecomp.Dyn.WramRefineGraftBridge2a
import MinorDecomp.Wram.FastArithHook

/-!
# The graft, step 1: the input and the output of Phase 1

The program of the graft runs `refGraftPhase1` (`Dyn/WramRefineGraftPhase1.lean`) on the active
arrays, the marks, the list of blockages and sixteen buffers of the scratch. This file defines
that input (`RefGraftRun.d1`) and proves the facts that the spec of `refGraftPhase1` asks for
(`RefGraftRun.valid1`). It also names the output of the pure phase spec of rs9 for this input
(`RefGraftRun.p1`, from `refGraft_phase1_spec`), and shows that its arrays are the models of
`d1` (`RefGraftRun.p1_eq`). The later phases read `p1`.

The buffers are `s 0`, …, `s 15`: the queue, the inverse of the numbering, the edges, the edges
of `H`, a row, the degrees, the heads, the cursors, the adjacency lists, the components, the
kinds of the units, their blockages, the queue of the search for components, and three words of
results.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

/-- An entry of a bag row below the bag size is a vertex of the bag. -/
lemma refGraftMod_encodeBagRow_getD_mem {B j : ℕ} {S : Finset ℕ} (hj : j < S.card) :
    (encodeBagRow B S).getD j 0 ∈ S := by
  unfold encodeBagRow
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  rw [List.getD_append _ _ _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
  exact (Finset.mem_sort _).mp (List.getElem_mem _)

/-- The first `|S|` entries of a bag row go up. -/
lemma refGraftMod_encodeBagRow_pairwise {B : ℕ} {S : Finset ℕ} :
    ((encodeBagRow B S).take S.card).Pairwise (· < ·) := by
  unfold encodeBagRow
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  rw [List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]
  exact ((Finset.pairwise_sort S (· ≤ ·)).and (Finset.sort_nodup S (· ≤ ·))).imp fun h =>
    lt_of_le_of_ne h.1 h.2

namespace RefGraftRun

variable {ws : ℕ} (R : RefGraftRun ws)

/-! ## The sizes -/

/-- The length of a buffer, written out. -/
lemma bufLen_eq : R.d.bufLen =
    4 * (R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k)) + 4 * R.d.nReach +
      4 * (R.d.mX * (dynBagCap R.d.k * dynBagCap R.d.k)) + 4 * R.d.mX +
      4 * (dynBagCap R.d.k * dynBagCap R.d.k) + 4 := by
  unfold RefGraftIn.bufLen RefGraftIn.size RefGraftIn.nReach
  ring

/-- The products that the bounds of the buffers use. -/
lemma size_prods :
    R.d.nTot * dynBagCap R.d.k ≤ R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k) ∧
    R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) ≤
      R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k) ∧
    R.d.BV.length * dynBagCap R.d.k ≤ R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k) ∧
    R.d.nReach * dynBagCap R.d.k ≤ R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k) ∧
    R.d.nTot ≤ R.d.nReach ∧ R.d.BV.length ≤ R.d.nReach := by
  have h1 := R.nTot_le
  have h2 : R.d.BV.length ≤ R.d.nReach := by
    have := R.nBlk_le; unfold RefGraftIn.nReach; wr_omega
  have hB : dynBagCap R.d.k ≤ dynBagCap R.d.k * dynBagCap R.d.k := Nat.le_mul_self _
  refine ⟨(Nat.mul_le_mul_right _ h1).trans (Nat.mul_le_mul_left _ hB),
    Nat.mul_le_mul_right _ h1, (Nat.mul_le_mul_right _ h2).trans (Nat.mul_le_mul_left _ hB),
    Nat.mul_le_mul_left _ hB, h1, h2⟩

/-- The length of buffer `i`. -/
lemma sL (i : ℕ) (hi : i < 53 := by wr_omega) : (R.s i).length = R.d.bufLen := R.hs i hi

/-! ## The input of Phase 1 -/

/-- The input of Phase 1. The root is the slot of the root of `D`, which the header holds
(`RefActiveRep.root_eq`). -/
noncomputable def d1 : RefGraftPhase1In where
  cap := R.d.h.cap
  n := R.d.n
  B := dynBagCap R.d.k
  nTot := R.d.nTot
  nBlk := R.d.BV.length
  root := R.d.nid R.d.D.tree.root
  g := R.d.a.toGeom
  inFL := R.d.inF
  inXL := R.d.inX
  blkL := R.d.blkL
  mapV0 := List.replicate R.d.n 0
  inBlk0 := List.replicate R.d.h.cap 0
  q0 := R.s 0
  vOf0 := R.s 1
  eU0 := R.s 2
  eV0 := R.s 3
  hxU0 := R.s 4
  hxV0 := R.s 5
  tmp0 := (R.s 6).take (dynBagCap R.d.k)
  deg0 := R.s 7
  head0 := R.s 8
  cur0 := R.s 9
  adj0 := R.s 10
  comp0 := R.s 11
  isUnb0 := R.s 12
  blkOf0 := R.s 13
  bfsQ0 := R.s 14
  res0 := (R.s 15).take 3

/-! ## The facts of the subroutines -/

/-- The search of the explored prefix (`refGraft_bfsPrefix_spec`), and the queue that it
leaves: its first `nTot` entries are the slots of the explored nodes. -/
lemma bfs_facts :
    (∀ k < R.d.nTot,
      k < (refGraftBfsPrefixIter R.d.h.cap R.d.a.left R.d.a.right R.d.inF k 0 1
        ((R.s 0).set 0 (R.d.nid R.d.D.tree.root))).2.1 ∧
      (refGraftBfsPrefixIter R.d.h.cap R.d.a.left R.d.a.right R.d.inF k 0 1
        ((R.s 0).set 0 (R.d.nid R.d.D.tree.root))).2.1 ≤ R.d.nTot ∧
      (refGraftBfsPrefixIter R.d.h.cap R.d.a.left R.d.a.right R.d.inF (k + 1) 0 1
        ((R.s 0).set 0 (R.d.nid R.d.D.tree.root))).2.1 ≤ R.d.nTot ∧
      (refGraftBfsPrefixIter R.d.h.cap R.d.a.left R.d.a.right R.d.inF k 0 1
        ((R.s 0).set 0 (R.d.nid R.d.D.tree.root))).2.2.getD k 0 < R.d.h.cap) ∧
    (refGraftBfsPrefixIter R.d.h.cap R.d.a.left R.d.a.right R.d.inF R.d.nTot 0 1
      ((R.s 0).set 0 (R.d.nid R.d.D.tree.root))).2.1 = R.d.nTot ∧
    (∀ i < R.d.nTot, ∃ x ∈ exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD
      R.d.W.toFinset R.d.X, R.d1.expOrd.getD i 0 = R.d.nid x) ∧
    (∀ x ∈ exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X,
      ∃ i < R.d.nTot, R.d1.expOrd.getD i 0 = R.d.nid x) := by
  have hFpref := exploration_isPrefix R.d.G (Finset.range R.d.n) R.d.D.toRootedTD
    R.d.W.toFinset R.d.X
  have hFne := R.hne.mono
    (pref_subset_exploration (G := R.d.G) (VG := Finset.range R.d.n) R.hpref R.d.X)
  have hrootF := R.d.D.tree.root_mem_of_isPrefix_nonempty hFpref hFne
  have hqL : R.d.nTot ≤ (R.s 0).length := by
    rw [R.hs 0 (by wr_omega), R.bufLen_eq]; have := R.nTot_le; wr_omega
  obtain ⟨h1, h2, -, h4, -⟩ := refGraft_bfsPrefix_spec (qInit := R.s 0) hFpref hrootF R.hinj
    R.hlt R.hleft R.hright R.hdisj R.hch R.hinF hqL
  have hexp : R.d1.expOrd = (refGraftBfsPrefixIter R.d.h.cap R.d.a.left R.d.a.right R.d.inF
      R.d.nTot 0 1 ((R.s 0).set 0 (R.d.nid R.d.D.tree.root))).2.2 := rfl
  have hexpL : R.d.nTot ≤ R.d1.expOrd.length := by
    rw [RefGraftPhase1In.expOrd_length]; exact hqL
  refine ⟨fun k hk => ?_, h2, fun i hi => ?_, fun x hx => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h1 k hk
    exact ⟨a1, a2, a3, a4⟩
  · have hmem : R.d1.expOrd.getD i 0 ∈ R.d1.expOrd.take R.d.nTot := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have hi' : i < (R.d1.expOrd.take R.d.nTot).length := by rw [List.length_take]; wr_omega
      rw [← List.getElem_take (j := R.d.nTot) (h := hi')]
      exact List.getElem_mem hi'
    rw [hexp] at hmem
    obtain ⟨x, hxF, hx⟩ := (h4 _).mp hmem
    exact ⟨x, hxF, hx.symm⟩
  · have hmem : R.d.nid x ∈ R.d1.expOrd.take R.d.nTot := by rw [hexp]; exact (h4 _).mpr ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take] at hi
    rw [List.getElem_take] at hval
    exact ⟨i, by wr_omega, by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hval⟩

/-- The numbering of the vertices (`refGraft_assignIds_spec`). -/
lemma ids_facts :
    R.d1.rIds.1 ≤ R.d.nTot * dynBagCap R.d.k ∧ R.d1.rIds.2.1.length = R.d.n ∧
    R.d1.rIds.2.2.length = (R.s 1).length ∧
    (∀ id < R.d1.rIds.1, R.d1.rIds.2.2.getD id 0 ∈
        R.d.D.toRootedTD.bags (exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD
          R.d.W.toFinset R.d.X) \ R.d.X ∧
      R.d1.rIds.2.2.getD id 0 < R.d.n ∧ R.d1.rIds.2.1.getD (R.d1.rIds.2.2.getD id 0) 0 = id + 1) ∧
    (∀ v < R.d.n, 0 < R.d1.rIds.2.1.getD v 0 ↔ v ∈ R.d.D.toRootedTD.bags
      (exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X) \ R.d.X) ∧
    (∀ v < R.d.n, 0 < R.d1.rIds.2.1.getD v 0 →
      R.d1.rIds.2.1.getD v 0 - 1 < R.d1.rIds.1 ∧
        R.d1.rIds.2.2.getD (R.d1.rIds.2.1.getD v 0 - 1) 0 = v) := by
  obtain ⟨-, -, hin, hsurj⟩ := R.bfs_facts
  have hv : R.d.nTot * dynBagCap R.d.k ≤ (R.s 1).length := by
    rw [R.hs 1 (by wr_omega), R.bufLen_eq]; have := R.size_prods; wr_omega
  exact refGraft_assignIds_spec R.hAT R.hinj R.hVGn R.hinX hin hsurj R.hbl R.hbag hv

/-- The edges of the explored bags (`refGraft_collectGEdges_spec`). -/
lemma edges_facts :
    R.d1.rG.1 ≤ R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) ∧
    R.d1.rG.2.1.length = (R.s 2).length ∧ R.d1.rG.2.2.length = (R.s 3).length ∧
    (∀ u v, (∃ e < R.d1.rG.1, R.d1.rG.2.1.getD e 0 = u ∧ R.d1.rG.2.2.getD e 0 = v) ↔
      u < v ∧ ∃ x ∈ exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X,
        s(u, v) ∈ R.d.D.edges x) := by
  obtain ⟨-, -, hin, hsurj⟩ := R.bfs_facts
  have hP := R.size_prods
  have hu : R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) ≤ (R.s 2).length := by
    rw [R.hs 2 (by wr_omega), R.bufLen_eq]; wr_omega
  have hv : R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) ≤ (R.s 3).length := by
    rw [R.hs 3 (by wr_omega), R.bufLen_eq]; wr_omega
  exact refGraft_collectGEdges_spec R.hAT R.hinj hin hsurj R.hbl R.hbag R.hedges hu hv

/-- The ends of an edge of an explored bag are vertices of `G`. -/
lemma edge_ends_lt {u v : ℕ}
    (h : ∃ x ∈ exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X,
      s(u, v) ∈ R.d.D.edges x) : u < R.d.n ∧ v < R.d.n := by
  obtain ⟨x, -, hxe⟩ := h
  obtain ⟨a, ha, b, hb, -, -, -, hEq, -⟩ := (R.hAT.2 x _).mp hxe
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Finset.mem_range.mp ha, Finset.mem_range.mp hb⟩
  · exact ⟨Finset.mem_range.mp hb, Finset.mem_range.mp ha⟩

/-- Each blockage is a node with a parent, and the blockages are the first `|BV|` entries of
`blkL`. -/
lemma blk_inV : ∀ bIdx < R.d.BV.length,
    ∃ b, R.d.blkL.getD bIdx 0 = R.d.nid b ∧ R.d.D.tree.parent b ≠ none := fun bIdx hb => by
  obtain ⟨b, hbB, hbe⟩ := R.hblk_get bIdx hb
  have hbApp : b ∈ R.d.D.tree.appendices
      (exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X) := by
    rwa [appendices_exploration_eq_blockages R.d.G (Finset.range R.d.n) R.hpref R.hne R.d.X]
  obtain ⟨-, p, -, hp⟩ := (R.d.D.tree.mem_appendices_iff).mp hbApp
  exact ⟨b, hbe, by rw [hp]; simp⟩

/-- The edges of `H` (`refGraft_emitHxEdges_spec`, `refGraft_addBlkEdges_spec`). Both ends of
each edge are vertices of `H`: numbered vertices or blockages. -/
lemma hx_facts :
    R.d1.rHx1.1 ≤ 2 * R.d1.rG.1 ∧
    R.d1.rHx2.1 ≤ R.d1.rHx1.1 + 2 * R.d.BV.length * dynBagCap R.d.k ∧
    R.d1.rHx2.2.1.length = R.d.h.cap ∧
    (∀ s < R.d.h.cap, (∀ bIdx < R.d.BV.length, R.d.blkL.getD bIdx 0 ≠ s) →
      R.d1.rHx2.2.1.getD s 0 = 0) ∧
    (∀ bIdx < R.d.BV.length, R.d1.rHx2.2.1.getD (R.d.blkL.getD bIdx 0) 0 = bIdx + 1) ∧
    (∀ e < R.d1.rHx2.1, R.d1.rHx2.2.2.1.getD e 0 < R.d1.NH ∧
      R.d1.rHx2.2.2.2.getD e 0 < R.d1.NH) := by
  obtain ⟨hIle, -, -, -, -, hIinv⟩ := R.ids_facts
  obtain ⟨hGle, -, -, hGiff⟩ := R.edges_facts
  have hP := R.size_prods
  have hm : 2 * R.d1.rG.1 ≤ 2 * R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) := by
    have : 2 * (R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k)) =
      2 * R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) := by ring
    wr_omega
  have hm2 : 2 * R.d.BV.length * dynBagCap R.d.k = 2 * (R.d.BV.length * dynBagCap R.d.k) := by
    ring
  have hxuL : (R.s 4).length = R.d.bufLen := R.hs 4 (by wr_omega)
  have hxvL : (R.s 5).length = R.d.bufLen := R.hs 5 (by wr_omega)
  have hbuf := R.bufLen_eq
  have hcU : 2 * R.d1.rG.1 ≤ (R.s 4).length := by rw [hxuL]; wr_omega
  have hcV : 2 * R.d1.rG.1 ≤ (R.s 5).length := by rw [hxvL]; wr_omega
  obtain ⟨hE1, hE2, hE3, hEiff⟩ := refGraft_emitHxEdges_spec (edgeU := R.d1.rG.2.1)
    (edgeV := R.d1.rG.2.2) (mapV := R.d1.rIds.2.1) hcU hcV
  change R.d1.rHx1.1 ≤ 2 * R.d1.rG.1 at hE1
  change R.d1.rHx1.2.1.length = (R.s 4).length at hE2
  change R.d1.rHx1.2.2.length = (R.s 5).length at hE3
  change ∀ a b, (∃ k < R.d1.rHx1.1, R.d1.rHx1.2.1.getD k 0 = a ∧ R.d1.rHx1.2.2.getD k 0 = b) ↔
    ∃ e < R.d1.rG.1, let mu := R.d1.rIds.2.1.getD (R.d1.rG.2.1.getD e 0) 0
      let mv := R.d1.rIds.2.1.getD (R.d1.rG.2.2.getD e 0) 0
      0 < mu ∧ 0 < mv ∧ ((a = mu - 1 ∧ b = mv - 1) ∨ (a = mv - 1 ∧ b = mu - 1)) at hEiff
  have hcU2 : R.d1.rHx1.1 + 2 * R.d.BV.length * dynBagCap R.d.k ≤ R.d1.rHx1.2.1.length := by
    rw [hE2, hxuL]; wr_omega
  have hcV2 : R.d1.rHx1.1 + 2 * R.d.BV.length * dynBagCap R.d.k ≤ R.d1.rHx1.2.2.length := by
    rw [hE3, hxvL]; wr_omega
  obtain ⟨hX1, hX2, hX3, -, -, hX6, hX7, hX8, hXiff⟩ := refGraft_addBlkEdges_spec
    (numV := R.d1.rIds.1) (mapV := R.d1.rIds.2.1) (inBlk0 := List.replicate R.d.h.cap 0)
    (parL := R.d.a.par) (blL := R.d.a.bagLen) (bagFlat := R.d.a.bag) R.hinj R.hlt rfl R.hblk_nd
    R.hblk_len R.blk_inV (fun x => by
      have hq := R.hp.rep.parent_eq x
      cases hpx : R.d.D.tree.parent x <;> simp only [hpx] at hq ⊢ <;> exact hq)
    R.hbl R.hbag hcU2 hcV2
  change R.d1.rHx2.1 ≤ R.d1.rHx1.1 + 2 * R.d.BV.length * dynBagCap R.d.k at hX1
  change R.d1.rHx1.1 ≤ R.d1.rHx2.1 at hX2
  change ∀ k < R.d1.rHx1.1, R.d1.rHx2.2.2.1.getD k 0 = R.d1.rHx1.2.1.getD k 0 ∧
    R.d1.rHx2.2.2.2.getD k 0 = R.d1.rHx1.2.2.getD k 0 at hX8
  change ∀ a b, (∃ k, R.d1.rHx1.1 ≤ k ∧ k < R.d1.rHx2.1 ∧ R.d1.rHx2.2.2.1.getD k 0 = a ∧
      R.d1.rHx2.2.2.2.getD k 0 = b) ↔
    ∃ bIdx < R.d.BV.length, ∃ blkV, R.d.blkL.getD bIdx 0 = R.d.nid blkV ∧
      ∃ v ∈ R.d.D.toRootedTD.adhesion blkV, 0 < R.d1.rIds.2.1.getD v 0 ∧
        ((a = R.d1.rIds.1 + bIdx ∧ b = R.d1.rIds.2.1.getD v 0 - 1) ∨
         (a = R.d1.rIds.2.1.getD v 0 - 1 ∧ b = R.d1.rIds.1 + bIdx)) at hXiff
  refine ⟨hE1, hX1, hX3, hX6, hX7, fun k hk => ?_⟩
  change R.d1.rHx2.2.2.1.getD k 0 < R.d1.rIds.1 + R.d.BV.length ∧
    R.d1.rHx2.2.2.2.getD k 0 < R.d1.rIds.1 + R.d.BV.length
  by_cases hk1 : k < R.d1.rHx1.1
  · rw [(hX8 k hk1).1, (hX8 k hk1).2]
    obtain ⟨e, he, hmu, hmv, hor⟩ := (hEiff _ _).mp ⟨k, hk1, rfl, rfl⟩
    obtain ⟨-, hex⟩ := (hGiff _ _).mp ⟨e, he, rfl, rfl⟩
    obtain ⟨hun, hvn⟩ := R.edge_ends_lt hex
    have h1 := (hIinv _ hun hmu).1
    have h2 := (hIinv _ hvn hmv).1
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> wr_omega
  · obtain ⟨bIdx, hbIdx, blkV, -, v, hvAdh, hmv, hor⟩ :=
      (hXiff _ _).mp ⟨k, by wr_omega, hk, rfl, rfl⟩
    have hvVG : v ∈ Finset.range R.d.n :=
      R.hAT.1.1 blkV (R.d.D.toRootedTD.adhesion_subset_bag blkV hvAdh)
    have h1 := (hIinv v (Finset.mem_range.mp hvVG) hmv).1
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> wr_omega

/-- The number of vertices of `H` is at most `nTot B + |BV|`. -/
lemma NH_le : R.d1.NH ≤ R.d.nTot * dynBagCap R.d.k + R.d.BV.length := by
  have := R.ids_facts.1
  change R.d1.rIds.1 + R.d.BV.length ≤ _
  wr_omega

/-! ## The facts that `refGraftPhase1` asks for -/

set_option maxHeartbeats 1000000 in
/-- **The pre of Phase 1 holds.** -/
theorem valid1 : RefGraftPhase1Valid ws R.d1 := by
  obtain ⟨hb1, hb2, hin, -⟩ := R.bfs_facts
  obtain ⟨hGle, -, -, hGiff⟩ := R.edges_facts
  obtain ⟨-, -, -, -, -, hHlt⟩ := R.hx_facts
  have hNH := R.NH_le
  have hP := R.size_prods
  have hbuf := R.bufLen_eq
  have hsL : ∀ i < 53, (R.s i).length = R.d.bufLen := R.hs
  have hrep := R.hp.rep
  have hW := R.hws
  unfold refGraftWordNeed refGraftScrWords at hW
  have e1 : 256 * (R.d.size + 1) * (dynBagCap R.d.k * dynBagCap R.d.k + 1) =
      64 * R.d.bufLen := by unfold RefGraftIn.bufLen; ring
  have e2 : 64 * (R.d.h.cap + R.d.n + refExpandCap R.d.ms (dynEllAut R.d.k) + 1) *
      (dynBagCap R.d.k * dynBagCap R.d.k + 1) =
    64 * (R.d.h.cap * (dynBagCap R.d.k * dynBagCap R.d.k)) + 64 * R.d.h.cap +
      64 * (R.d.n * (dynBagCap R.d.k * dynBagCap R.d.k)) + 64 * R.d.n +
      64 * (refExpandCap R.d.ms (dynEllAut R.d.k) * (dynBagCap R.d.k * dynBagCap R.d.k)) +
      64 * refExpandCap R.d.ms (dynEllAut R.d.k) + 64 * (dynBagCap R.d.k * dynBagCap R.d.k) +
      64 := by ring
  rw [e1, e2] at hW
  have hcapP : R.d.h.cap * dynBagCap R.d.k ≤ R.d.h.cap * (dynBagCap R.d.k * dynBagCap R.d.k) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_self _)
  have hB1 := R.B_pos
  have hBB : dynBagCap R.d.k ≤ dynBagCap R.d.k * dynBagCap R.d.k := Nat.le_mul_self _
  have hnT : 1 ≤ R.d.nTot := by
    have hFpref := exploration_isPrefix R.d.G (Finset.range R.d.n) R.d.D.toRootedTD
      R.d.W.toFinset R.d.X
    have hFne := R.hne.mono
      (pref_subset_exploration (G := R.d.G) (VG := Finset.range R.d.n) R.hpref R.d.X)
    exact Finset.card_pos.mpr hFne
  rw [RefGraftPhase1Valid_def]
  refine ⟨hB1, hnT, R.hlt _, hrep.par_len, hrep.left_len, hrep.right_len, hrep.bagLen_len,
    hrep.bag_len, hrep.edges_len, R.hp.inF_len, R.hp.inX_len, List.length_replicate,
    List.length_replicate, R.hblk_len, ?_,
    fun k hk => ⟨(hb1 k hk).1, (hb1 k hk).2.1, (hb1 k hk).2.2.2, (hb1 k hk).2.2.1⟩,
    hb2, ?_, fun i hi => ?_,
    by change (R.s 2).length = (R.s 3).length; rw [R.sL 2, R.sL 3], ?_, fun e he => ?_,
    by change (R.s 4).length = (R.s 5).length; rw [R.sL 4, R.sL 5], ?_, ?_, fun k hk => ?_, hHlt,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change R.d.nTot ≤ (R.s 0).length; rw [R.sL 0]; wr_omega
  · change R.d.nTot * dynBagCap R.d.k ≤ (R.s 1).length; rw [R.sL 1]; wr_omega
  · obtain ⟨x, -, hx⟩ := hin i hi
    change R.d1.expOrd.getD i 0 < R.d.h.cap ∧ R.d.a.bagLen.getD (R.d1.expOrd.getD i 0) 0 ≤
      dynBagCap R.d.k ∧ ∀ j < R.d.a.bagLen.getD (R.d1.expOrd.getD i 0) 0,
        (flatRow R.d.a.bag (dynBagCap R.d.k) (R.d1.expOrd.getD i 0)).getD j 0 < R.d.n
    rw [hx, (R.hbl x).1, R.hbag x]
    refine ⟨R.hlt x, (R.hbl x).2, fun j hj => ?_⟩
    exact Finset.mem_range.mp (R.hAT.1.1 x (refGraftMod_encodeBagRow_getD_mem hj))
  · change R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) ≤ (R.s 2).length
    rw [R.sL 2]; wr_omega
  · exact R.edge_ends_lt ((hGiff _ _).mp ⟨e, he, rfl, rfl⟩).2
  · change 2 * R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) +
      2 * R.d.BV.length * dynBagCap R.d.k ≤ (R.s 4).length
    rw [R.sL 4]
    have : 2 * R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) +
        2 * R.d.BV.length * dynBagCap R.d.k =
      2 * (R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k)) +
        2 * (R.d.BV.length * dynBagCap R.d.k) := by ring
    wr_omega
  · change ((R.s 6).take (dynBagCap R.d.k)).length = dynBagCap R.d.k
    rw [List.length_take, R.sL 6]; wr_omega
  · obtain ⟨b, hbB, hbe⟩ := R.hblk_get k hk
    have hbApp : b ∈ R.d.D.tree.appendices
        (exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X) := by
      rwa [appendices_exploration_eq_blockages R.d.G (Finset.range R.d.n) R.hpref R.hne R.d.X]
    obtain ⟨-, p, -, hpb⟩ := (R.d.D.tree.mem_appendices_iff).mp hbApp
    have hpar := R.hpar b
    rw [hpb] at hpar
    have hparL : R.d.nid b < R.d.a.par.length := by rw [hrep.par_len]; exact R.hlt b
    have hpar0 : R.d.a.par.getD (R.d.nid b) 0 = R.d.nid p := by
      rw [List.getD_eq_getElem _ _ hparL, ← hpar, List.getD_eq_getElem _ _ hparL]
    change let b := R.d.blkL.getD k 0
      let p := R.d.a.par.getD b 0
      b < R.d.h.cap ∧ p < R.d.h.cap ∧ b ≠ p ∧
      R.d.a.bagLen.getD b 0 ≤ dynBagCap R.d.k ∧ R.d.a.bagLen.getD p 0 ≤ dynBagCap R.d.k ∧
      (∀ j < R.d.a.bagLen.getD b 0, (flatRow R.d.a.bag (dynBagCap R.d.k) b).getD j 0 < R.d.n) ∧
      ((flatRow R.d.a.bag (dynBagCap R.d.k) b).take (R.d.a.bagLen.getD b 0)).Pairwise (· < ·) ∧
      ((flatRow R.d.a.bag (dynBagCap R.d.k) p).take (R.d.a.bagLen.getD p 0)).Pairwise (· < ·)
    dsimp only
    rw [hbe, hpar0, (R.hbl b).1, (R.hbl p).1, R.hbag b, R.hbag p]
    have hne : b ≠ p := fun h => R.d.D.tree.parent_ne_self b (h ▸ hpb)
    refine ⟨R.hlt b, R.hlt p, fun h => hne (R.hinj h), (R.hbl b).2, (R.hbl p).2,
      fun j hj => Finset.mem_range.mp (R.hAT.1.1 b (refGraftMod_encodeBagRow_getD_mem hj)),
      refGraftMod_encodeBagRow_pairwise, refGraftMod_encodeBagRow_pairwise⟩
  · change R.d1.NH ≤ (R.s 7).length; rw [R.sL 7]; wr_omega
  · change R.d1.NH + 1 ≤ (R.s 8).length; rw [R.sL 8]; wr_omega
  · change R.d1.NH ≤ (R.s 9).length; rw [R.sL 9]; wr_omega
  · change 2 * R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) +
      2 * R.d.BV.length * dynBagCap R.d.k ≤ (R.s 10).length
    rw [R.sL 10]
    have : 2 * R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) +
        2 * R.d.BV.length * dynBagCap R.d.k =
      2 * (R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k)) +
        2 * (R.d.BV.length * dynBagCap R.d.k) := by ring
    wr_omega
  · change R.d1.NH ≤ (R.s 11).length; rw [R.sL 11]; wr_omega
  · change R.d1.NH ≤ (R.s 12).length; rw [R.sL 12]; wr_omega
  · change R.d1.NH ≤ (R.s 13).length; rw [R.sL 13]; wr_omega
  · change R.d1.NH ≤ (R.s 14).length; rw [R.sL 14]; wr_omega
  · change ((R.s 15).take 3).length = 3
    rw [List.length_take, R.sL 15]; wr_omega
  · change R.d.h.cap * (dynBagCap R.d.k * dynBagCap R.d.k) + R.d.h.cap * dynBagCap R.d.k +
      R.d.h.cap + R.d.n + dynBagCap R.d.k * dynBagCap R.d.k + 3 * dynBagCap R.d.k +
      R.d.BV.length + (R.s 0).length + (R.s 1).length + (R.s 2).length + (R.s 3).length +
      2 * (R.s 4).length + (R.s 5).length + (R.s 10).length + (R.s 14).length + 64 < 2 ^ ws
    rw [R.sL 0, R.sL 1, R.sL 2, R.sL 3,
      R.sL 4, R.sL 5, R.sL 10, R.sL 14]
    have hsz : R.d.BV.length ≤ R.d.bufLen := by wr_omega
    wr_omega

/-! ## The output of the pure phase spec -/

/-- The sizes of the buffers that the pure phase spec asks for. -/
lemma p1_hyps :
    R.d.nTot ≤ (R.s 0).length ∧ R.d.nTot * dynBagCap R.d.k ≤ (R.s 1).length ∧
    R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) ≤ (R.s 2).length ∧
    R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) ≤ (R.s 3).length ∧
    2 * R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) + 2 * R.d.BV.length * dynBagCap R.d.k ≤
      (R.s 4).length ∧
    2 * R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) + 2 * R.d.BV.length * dynBagCap R.d.k ≤
      (R.s 5).length ∧
    ((R.s 8).take (R.d1.NH + 1)).length = R.d1.rIds.1 + R.d.BV.length + 1 ∧
    ((R.s 9).take R.d1.NH).length = R.d1.rIds.1 + R.d.BV.length ∧
    2 * R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) + 2 * R.d.BV.length * dynBagCap R.d.k ≤
      (R.s 10).length ∧
    ((R.s 12).take R.d1.NH).length = R.d1.rIds.1 + R.d.BV.length ∧
    ((R.s 13).take R.d1.NH).length = R.d1.rIds.1 + R.d.BV.length ∧
    R.d1.rIds.1 + R.d.BV.length ≤ (R.s 14).length := by
  have hNH := R.NH_le
  have hP := R.size_prods
  have hbuf := R.bufLen_eq
  have hsL : ∀ i < 53, (R.s i).length = R.d.bufLen := R.hs
  have hNHd : R.d1.NH = R.d1.rIds.1 + R.d.BV.length := rfl
  have hm : 2 * R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) +
      2 * R.d.BV.length * dynBagCap R.d.k =
    2 * (R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k)) +
      2 * (R.d.BV.length * dynBagCap R.d.k) := by ring
  rw [List.length_take, List.length_take, List.length_take, List.length_take]
  simp only [R.sL 0, R.sL 1, R.sL 2, R.sL 3,
    R.sL 4, R.sL 5, R.sL 8, R.sL 9, R.sL 10,
    R.sL 12, R.sL 13, R.sL 14]
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega⟩

/-- The pure phase spec of rs9 (`refGraft_phase1_spec`) on the input `d1`. -/
noncomputable def p1Sub :=
  refGraft_phase1_spec (qPref0 := R.s 0) (vOf0 := R.s 1) (eU0 := R.s 2) (eV0 := R.s 3)
    (hxU0 := R.s 4) (hxV0 := R.s 5) (head0 := (R.s 8).take (R.d1.NH + 1))
    (cur0 := (R.s 9).take R.d1.NH) (adj0 := R.s 10) (isUnb0 := (R.s 12).take R.d1.NH)
    (blkOf0 := (R.s 13).take R.d1.NH) (qBfs0 := R.s 14) (parL := R.d.a.par)
    R.hAT R.hpref R.hne R.hp.closure R.hinj
    R.hlt R.hVGn (fun x => by
      have hq := R.hp.rep.parent_eq x
      cases hpx : R.d.D.tree.parent x <;> simp only [hpx] at hq ⊢ <;> exact hq)
    R.hleft R.hright R.hdisj R.hch R.hbl R.hbag R.hedges R.hinF R.hinX rfl
    R.hblk_nd R.hblk_len R.hblk_mem R.p1_hyps.1 R.p1_hyps.2.1 R.p1_hyps.2.2.1 R.p1_hyps.2.2.2.1
    R.p1_hyps.2.2.2.2.1 R.p1_hyps.2.2.2.2.2.1 R.p1_hyps.2.2.2.2.2.2.1
    R.p1_hyps.2.2.2.2.2.2.2.1 R.p1_hyps.2.2.2.2.2.2.2.2.1 R.p1_hyps.2.2.2.2.2.2.2.2.2.1
    R.p1_hyps.2.2.2.2.2.2.2.2.2.2.1 R.p1_hyps.2.2.2.2.2.2.2.2.2.2.2

/-- The output of Phase 1, from the pure phase spec of rs9 on the input `d1`. -/
noncomputable def p1 : RefGraftPhase1Out R.d.G (Finset.range R.d.n) R.d.D R.d.W.toFinset R.d.X
    R.d.n (dynBagCap R.d.k) R.d.h.cap R.d.nTot R.d.BV.length R.d.nid R.d.blkL :=
  R.p1Sub.1

/-- The arrays of `p1` are the models of `d1`. -/
lemma p1_eq :
    R.p1.expOrd = R.d1.expOrd ∧ R.p1.numV = R.d1.rIds.1 ∧ R.p1.mapV = R.d1.rIds.2.1 ∧
    R.p1.vOf = R.d1.rIds.2.2 ∧ R.p1.nEdges = R.d1.rG.1 ∧ R.p1.edgeU = R.d1.rG.2.1 ∧
    R.p1.edgeV = R.d1.rG.2.2 ∧ R.p1.inBlk = R.d1.rHx2.2.1 ∧ R.p1.numComps = R.d1.rBfs.1 ∧
    R.p1.compId = R.d1.rBfs.2.1 ∧ R.p1.isUnb = R.d1.rBfs.2.2.1 ∧
    R.p1.blkOfCid = R.d1.rBfs.2.2.2.1 :=
  R.p1Sub.2

end RefGraftRun

end MinorDecomp.Dyn
