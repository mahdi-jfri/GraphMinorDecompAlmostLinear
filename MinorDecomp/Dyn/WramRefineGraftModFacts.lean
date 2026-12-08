module

public import MinorDecomp.Dyn.WramRefineGraftSpecBridge
public import MinorDecomp.Dyn.WramRefineGraftMath
import MinorDecomp.Wram.FastArithHook

/-!
# The facts of the input of the graft, in the form of the bridges

The program of the graft (`refGraftComponents`, `Dyn/WramRefineGraftMod.lean`) runs the four
phases of rs9 on the input of `refGraftComponentsSpec`. The pure bridges of rs9
(`refGraft_phase1_spec`, …, `refGraft_phase4b_spec`) state what each phase computes. Their
hypotheses are facts about the active arrays, the marks and the lists of the search, in the form
`∀ x, a.left.getD (nid x) cap < cap → …`. This file derives these facts from the pre of the spec
(`RefGraftPre`).

* `RefGraftIn.nReach`, `RefGraftIn.nTot`, `RefGraftIn.bufLen`, `RefGraftIn.maxNodes`,
  `RefGraftIn.sBase` and `RefGraftIn.localCap`: the sizes that the program uses. The scratch is
  cut into buffers of `bufLen` words each.
* `RefGraftRun`: the input, its pre, the contents of the buffers of the scratch on entry, and the
  word size. The later files define the inputs and outputs of the phases from it.
* The facts `RefGraftRun.hpar`, …, `RefGraftRun.hB_ge`: the hypotheses of the bridges.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

namespace RefGraftIn

variable (d : RefGraftIn)

/-- The number of reached nodes: the nodes of the prefix and the nodes of `EV`. It bounds the
number of explored nodes and the number of blockages. -/
def nReach : ℕ := d.W.length + d.EV.length

/-- The number of explored nodes. -/
noncomputable def nTot : ℕ :=
  (exploration d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X).card

/-- The length of each buffer of the scratch: `4 (size + 1) (B² + 1)` words. The scratch of the
spec has room for 64 of them. -/
def bufLen : ℕ := 4 * (d.size + 1) * (dynBagCap d.k * dynBagCap d.k + 1)

/-- The room for the chains of Phase 2: `B` entries for each reached node. -/
def maxNodes : ℕ := d.nReach * dynBagCap d.k

/-- The first local slot of the blockages. Below it lie the nodes of `D_X`, the nodes of the
chains and one node for each unit. -/
def sBase : ℕ := d.mX + 2 * (d.nReach * dynBagCap d.k) + d.nReach

/-- The number of local slots: the slots below `sBase` and one slot for each blockage. -/
def localCap : ℕ := d.sBase + d.BV.length

end RefGraftIn

/-- The input of the graft together with its pre, the contents `s i` of the buffers `i < 53` of
the scratch on entry, and the word size. -/
structure RefGraftRun (ws : ℕ) where
  d : RefGraftIn
  s : ℕ → List ℕ
  hp : RefGraftPre d
  hs : ∀ i < 53, (s i).length = d.bufLen
  hws : refGraftWordNeed d < 2 ^ ws

namespace RefGraftRun

variable {ws : ℕ} (R : RefGraftRun ws)

/-! ## The decomposition and the closure -/

lemma hAT : R.d.D.IsAnnotatedTD R.d.G (Finset.range R.d.n) := R.hp.isAnn

lemma hpref : R.d.D.tree.IsPrefix R.d.W.toFinset := R.hp.pref.isPrefix

lemma hne : R.d.W.toFinset.Nonempty := R.hp.W_ne

lemma hinj : Function.Injective R.d.nid := R.hp.rep.nid_inj

lemma hlt : ∀ x, R.d.nid x < R.d.h.cap := R.hp.rep.nid_lt

lemma hVGn : ∀ v ∈ Finset.range R.d.n, v < R.d.n := fun _ hv => Finset.mem_range.mp hv

lemma B_pos : 1 ≤ dynBagCap R.d.k := by unfold dynBagCap; wr_omega

/-! ## The active arrays -/

lemma hpar : ∀ x, match R.d.D.tree.parent x with
    | none => R.d.a.par.getD (R.d.nid x) R.d.h.cap = R.d.h.cap
    | some p => R.d.a.par.getD (R.d.nid x) R.d.h.cap = R.d.nid p := fun x => by
  have hq := R.hp.rep.parent_eq x
  cases hpx : R.d.D.tree.parent x <;> simp only [hpx] at hq ⊢ <;> exact hq

lemma hleft : ∀ x, R.d.a.left.getD (R.d.nid x) R.d.h.cap < R.d.h.cap →
    ∃ c, R.d.nid c = R.d.a.left.getD (R.d.nid x) R.d.h.cap ∧ R.d.D.tree.parent c = some x :=
  fun x => (R.hp.rep.child_links x).1

lemma hright : ∀ x, R.d.a.right.getD (R.d.nid x) R.d.h.cap < R.d.h.cap →
    ∃ c, R.d.nid c = R.d.a.right.getD (R.d.nid x) R.d.h.cap ∧ R.d.D.tree.parent c = some x :=
  fun x => (R.hp.rep.child_links x).2.1

lemma hdisj : ∀ x, R.d.a.left.getD (R.d.nid x) R.d.h.cap < R.d.h.cap →
    R.d.a.right.getD (R.d.nid x) R.d.h.cap < R.d.h.cap →
    R.d.a.left.getD (R.d.nid x) R.d.h.cap ≠ R.d.a.right.getD (R.d.nid x) R.d.h.cap :=
  fun x => (R.hp.rep.child_links x).2.2.1

lemma hch : ∀ x c, R.d.D.tree.parent c = some x →
    R.d.nid c = R.d.a.left.getD (R.d.nid x) R.d.h.cap ∨
      R.d.nid c = R.d.a.right.getD (R.d.nid x) R.d.h.cap :=
  fun x => (R.hp.rep.child_links x).2.2.2

lemma hlr : ∀ x, R.d.a.left.getD (R.d.nid x) R.d.h.cap ≤ R.d.h.cap ∧
    R.d.a.right.getD (R.d.nid x) R.d.h.cap ≤ R.d.h.cap :=
  fun x => ⟨(R.hp.rep.children_eq x).2.2.2.2.1, (R.hp.rep.children_eq x).2.2.2.2.2⟩

lemma hbl : ∀ x, R.d.a.bagLen.getD (R.d.nid x) 0 = (R.d.D.bag x).card ∧
    (R.d.D.bag x).card ≤ dynBagCap R.d.k :=
  fun x => ⟨R.hp.rep.bagLen_eq x, R.hp.rep.bag_card x⟩

lemma hbag : ∀ x, flatRow R.d.a.bag (dynBagCap R.d.k) (R.d.nid x) =
    encodeBagRow (dynBagCap R.d.k) (R.d.D.bag x) := R.hp.rep.bag_eq

lemma hedges : ∀ x, flatRow R.d.a.edges (dynBagCap R.d.k * dynBagCap R.d.k) (R.d.nid x) =
    encodeClAdj (dynBagCap R.d.k) (bagFinGraph (R.d.D.bag x) (R.d.D.edges x)) :=
  R.hp.rep.edgeMat_eq

lemma hheight : ∀ x, R.d.a.height.getD (R.d.nid x) 0 = R.d.D.tree.height x :=
  R.hp.rep.height_eq

/-- The active arrays hold `D` in the form of the bridges (`RefActiveRep.toRefGraftActiveTD`). -/
lemma hactive : RefGraftActiveTD R.d.G (Finset.range R.d.n) R.d.n (dynBagCap R.d.k) R.d.h.cap
    R.d.h.mLive R.d.h.root R.d.h.nFree R.d.a.toGeom R.d.a.dep R.d.a.height R.d.a.top
    R.d.a.freeStack R.d.D R.d.nid :=
  R.hp.rep.toRefGraftActiveTD R.hp.isAnn R.hp.isBin

/-! ## The marks -/

/-- The mark of the slot of a node is `1` when the node is explored. The pre states it for the
slots, and a slot names at most one node, since `nid` is injective. -/
lemma hinF : ∀ x, R.d.inF.getD (R.d.nid x) 0 =
    if x ∈ exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X
    then 1 else 0 := fun x => by
  rw [R.hp.inF_eq (R.d.nid x) (R.hlt x)]
  by_cases hx : x ∈ exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X
  · rw [ite_eq_left ⟨x, hx, rfl⟩, ite_eq_left hx]
  · rw [ite_eq_right hx, ite_eq_right]
    rintro ⟨y, hy, hyx⟩
    exact hx (R.hinj hyx ▸ hy)

lemma hinX : ∀ v < R.d.n, R.d.inX.getD v 0 = if v ∈ R.d.X then 1 else 0 := R.hp.inX_eq

/-! ## The blockages -/

lemma hblk_len : R.d.BV.length ≤ R.d.blkL.length := by
  have h1 := congrArg List.length R.hp.blk_take
  rw [List.length_take, List.length_map] at h1
  wr_omega

lemma hblk_nd : (R.d.blkL.take R.d.BV.length).Nodup := by
  rw [R.hp.blk_take]
  exact R.hp.BV_nodup.map R.hinj

lemma hblk_mem : ∀ s, s ∈ R.d.blkL.take R.d.BV.length ↔
    ∃ b ∈ blockages R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X,
      R.d.nid b = s := fun s => by
  rw [R.hp.blk_take, List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, (R.hp.BV_mem b).mp hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, (R.hp.BV_mem b).mpr hb, rfl⟩

/-- Each of the first `|BV|` entries of `blkL` is the slot of a blockage. -/
lemma hblk_get : ∀ bIdx < R.d.BV.length,
    ∃ b ∈ blockages R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X,
      R.d.blkL.getD bIdx 0 = R.d.nid b := fun bIdx hb => by
  have hlen := R.hblk_len
  have hmem : R.d.blkL.getD bIdx 0 ∈ R.d.blkL.take R.d.BV.length := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have hi : bIdx < (R.d.blkL.take R.d.BV.length).length := by rw [List.length_take]; wr_omega
    rw [← List.getElem_take (j := R.d.BV.length) (h := hi)]
    exact List.getElem_mem hi
  obtain ⟨b, hb, hbe⟩ := (R.hblk_mem _).mp hmem
  exact ⟨b, hb, hbe.symm⟩

/-- Each blockage has its slot among the first `|BV|` entries of `blkL`. -/
lemma hblk_surj :
    ∀ b ∈ blockages R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X,
    ∃ bIdx < R.d.BV.length, R.d.blkL.getD bIdx 0 = R.d.nid b := fun b hb => by
  have hlen := R.hblk_len
  obtain ⟨bIdx, hbIdx, hval⟩ :=
    List.mem_iff_getElem.mp ((R.hblk_mem (R.d.nid b)).mpr ⟨b, hb, rfl⟩)
  rw [List.length_take] at hbIdx
  rw [List.getElem_take] at hval
  exact ⟨bIdx, by wr_omega, by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hval⟩

/-! ## The sizes -/

/-- The explored nodes are the nodes of `W` and the explored nodes of `EV`. -/
lemma nTot_le : R.d.nTot ≤ R.d.nReach := by
  unfold RefGraftIn.nTot RefGraftIn.nReach
  have hsub : exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X ⊆
      R.d.W.toFinset ∪ R.d.EV.toFinset := by
    intro x hx
    by_cases hxW : x ∈ R.d.W.toFinset
    · exact Finset.mem_union_left _ hxW
    · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ((R.hp.EV_mem x).mpr ?_))
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)
  calc _ ≤ (R.d.W.toFinset ∪ R.d.EV.toFinset).card := Finset.card_le_card hsub
    _ ≤ R.d.W.toFinset.card + R.d.EV.toFinset.card := Finset.card_union_le _ _
    _ ≤ R.d.W.length + R.d.EV.length :=
      Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)

/-- The blockages are nodes of `EV`, and `BV` has no repeats. -/
lemma nBlk_le : R.d.BV.length ≤ R.d.EV.length := by
  have hsub : R.d.BV.toFinset ⊆ R.d.EV.toFinset := by
    intro b hb
    refine List.mem_toFinset.mpr ((R.hp.EV_mem b).mpr (Finset.mem_union_right _ ?_))
    exact (R.hp.BV_mem b).mp (List.mem_toFinset.mp hb)
  calc R.d.BV.length = R.d.BV.toFinset.card := (List.toFinset_card_of_nodup R.hp.BV_nodup).symm
    _ ≤ R.d.EV.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.d.EV.length := List.toFinset_card_le _

/-- The prefix is not empty, so there is a reached node. -/
lemma nReach_pos : 1 ≤ R.d.nReach := by
  unfold RefGraftIn.nReach
  have := R.hp.pref.ne
  have : 0 < R.d.W.length := List.length_pos_of_ne_nil this
  wr_omega

/-! ## The interfaces -/

/-- **The interface of a unit has at most `B` vertices.** It lies in `X` and is a clique of the
torso of `X` (`collInterface_clique_in_torso`, `refGraft_blocked_bag_inter_X_clique`), so a bag
of `Ds` holds it (`clique_subset_bag`), and the bags of `Ds` have at most `dynEllAut k` vertices
(`RefGraftPre.ds_in`). -/
theorem hB_ge :
    ∀ u ∈ refGraftUnits R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X,
    (refGraftUnitIface R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X u).card ≤
      dynBagCap R.d.k := by
  intro u hu
  have hcl : refGraftUnitIface R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X u
        ⊆ R.d.X ∧
      ∀ a ∈ refGraftUnitIface R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X u,
        ∀ b ∈ refGraftUnitIface R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X u,
          a ≠ b → (torso R.d.G (Finset.range R.d.n) R.d.X).Adj a b := by
    rcases Finset.mem_union.mp hu with hL | hR
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hL
      have hcol := (mem_collectedComps_iff R.hp.isAnn.1 R.hpref R.hne R.hp.closure).mp
        (Finset.mem_filter.mp hC).1
      dsimp only [refGraftUnitIface]
      have hsub := openNeigh_subset_collInterface R.hp.isAnn.1 R.hpref R.hne R.hp.closure hcol
      exact ⟨hsub.trans (collInterface_subset_X R.hp.isAnn.1 R.hpref R.hne R.hp.closure hcol),
        fun a ha b hb hab => collInterface_clique_in_torso R.hp.isAnn.1 R.hpref R.hne
          R.hp.closure hcol a (hsub ha) b (hsub hb) hab⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hR
      dsimp only [refGraftUnitIface]
      exact ⟨Finset.inter_subset_right,
        refGraft_blocked_bag_inter_X_clique R.hp.isAnn.1 (Finset.mem_filter.mp hb).1⟩
  obtain ⟨t, ht⟩ := clique_subset_bag R.hp.ds_td hcl.1 hcl.2
  have h1 := Finset.card_le_card ht
  have h2 := (R.hp.ds_in.2.2.2.2.2.2 t).1
  unfold dynBagCap
  wr_omega

end RefGraftRun

end MinorDecomp.Dyn
