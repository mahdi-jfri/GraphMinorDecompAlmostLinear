module

public import MinorDecomp.Dyn.WramShallowDriver
public import MinorDecomp.Dyn.WramTDBinarize
public import MinorDecomp.Dyn.LeanRefineMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Combinatorial Bridge for `tdLeanToShallow` (`[BH98, Lemma 2.2]` + `[Lean]`)

Proves the exact combinatorial invariants connecting:
1. `BTree` ↔ flat `RcOutTD` subtrees (`FlatOutSubtree`) with node-index monotonicity;
2. Geometric round-count height bound (`6 ^ r * alive ≤ 5 ^ r * m → r ≤ 4 * Nat.log 2 m + 3`);
3. Cluster invariant `RcClusterInv` for `rcRoundModel` (`WramShallowRound.lean`) when initialized
   with `botBL₀ := topBL`, `botBag₀ := topBag`, showing:
   * `RcClusterInv` implies `RcRoundPre` and `alive + 1 ≤ 6 * (alive - alive')` (via `rc_six_mul_elim_ge`);
   * `RcClusterInv` is preserved across every Rake-and-Compress round;
   * At termination (`alive ≤ 1`), the flat output arrays `(outPar, outLeft, outRight, outBL, outBag)`
     on `2 * m - 1` nodes encode a binary `RootedTD` of `(G, VG)` of width `≤ 3 * B0 - 1` and
     height `≤ 4 * Nat.log 2 m + 4 ≤ 24 * Nat.log 2 m + 25`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section BTreeHeightSum

/-- Sum of `t'` heights over all subtrees `t'` of `t : BTree` (upper-bounds `∑ x, t.toRootedTree.height x`). -/
def btreeHeightSum : BTree → ℕ
  | .leaf _ => 1
  | .unary B c => (BTree.unary B c).height + btreeHeightSum c
  | .binary B l r => (BTree.binary B l r).height + btreeHeightSum l + btreeHeightSum r

/-- When every bag of `t` has cardinality `≤ B3`, `t.potential ℓ ≤ gFun ℓ B3 * btreeHeightSum t`. -/
lemma btree_potential_le : ∀ {t : BTree} {B3 ℓ : ℕ},
    t.AllBags (fun S => S.card ≤ B3) →
    t.potential ℓ ≤ gFun ℓ B3 * btreeHeightSum t
  | .leaf _, _, ℓ, h => by
      simp only [BTree.potential, btreeHeightSum, mul_one]
      exact gFun_mono h
  | .unary B c, B3, ℓ, ⟨hB, hc⟩ => by
      have ih := btree_potential_le (ℓ := ℓ) hc
      simp only [BTree.potential, btreeHeightSum, BTree.height]
      have h1 := Nat.mul_le_mul_right (1 + c.height) (gFun_mono (ℓ := ℓ) hB)
      wr_nlinarith
  | .binary B l r, B3, ℓ, ⟨hB, hl, hr⟩ => by
      have ihl := btree_potential_le (ℓ := ℓ) hl
      have ihr := btree_potential_le (ℓ := ℓ) hr
      simp only [BTree.potential, btreeHeightSum, BTree.height]
      have h1 := Nat.mul_le_mul_right (1 + max l.height r.height) (gFun_mono (ℓ := ℓ) hB)
      wr_nlinarith

end BTreeHeightSum

section RoundHeightBound

/-- If `6 ^ r * alive ≤ 5 ^ r * m` with `1 ≤ alive` and `1 ≤ m`, then `r ≤ 4 * Nat.log 2 m + 3`.
Uses `2 * 5 ^ 4 = 1250 ≤ 1296 = 6 ^ 4`. -/
theorem rc_rounds_le_four_log {r alive m : ℕ} (hal : 1 ≤ alive) (hm : 1 ≤ m)
    (hgeo : 6 ^ r * alive ≤ 5 ^ r * m) :
    r ≤ 4 * Nat.log 2 m + 3 := by
  by_contra hgt
  have hr_ge : 4 * (Nat.log 2 m + 1) ≤ r := by wr_omega
  wr_set k := Nat.log 2 m + 1
  have hm_lt : m < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have h4 : 2 * 5 ^ 4 ≤ 6 ^ 4 := by decide
  have hpow : 2 ^ k * 5 ^ (4 * k) ≤ 6 ^ (4 * k) := by
    calc 2 ^ k * 5 ^ (4 * k) = 2 ^ k * (5 ^ 4) ^ k := by rw [pow_mul]
      _ = (2 * 5 ^ 4) ^ k := (Nat.mul_pow 2 (5 ^ 4) k).symm
      _ ≤ (6 ^ 4) ^ k := Nat.pow_le_pow_left h4 k
      _ = 6 ^ (4 * k) := (pow_mul 6 4 k).symm
  have h56 : 5 ^ (r - 4 * k) ≤ 6 ^ (r - 4 * k) := Nat.pow_le_pow_left (by decide) _
  have hfull : 2 ^ k * 5 ^ r ≤ 6 ^ r := by
    have hre : r = 4 * k + (r - 4 * k) := by wr_omega
    rw [hre, pow_add, pow_add]
    calc 2 ^ k * (5 ^ (4 * k) * 5 ^ (r - 4 * k))
        = (2 ^ k * 5 ^ (4 * k)) * 5 ^ (r - 4 * k) := by ring
      _ ≤ 6 ^ (4 * k) * 6 ^ (r - 4 * k) := Nat.mul_le_mul hpow h56
      _ = 6 ^ (4 * k + (r - 4 * k)) := (pow_add 6 _ _).symm
  have h5pos : 0 < 5 ^ r := Nat.pow_pos (by decide)
  have hstrict : 5 ^ r * m < 2 ^ k * 5 ^ r := by
    rw [Nat.mul_comm (5 ^ r) m]
    exact Nat.mul_lt_mul_of_pos_right hm_lt h5pos
  have hle : 6 ^ r ≤ 6 ^ r * alive := Nat.le_mul_of_pos_right _ hal
  wr_omega

lemma rc_geo_step {r alive alive' m : ℕ}
    (hgeo : 6 ^ r * alive ≤ 5 ^ r * m) (hstep : 6 * alive' ≤ 5 * alive) :
    6 ^ (r + 1) * alive' ≤ 5 ^ (r + 1) * m := by
  calc 6 ^ (r + 1) * alive' = 6 ^ r * (6 * alive') := by rw [pow_succ]; ring
    _ ≤ 6 ^ r * (5 * alive) := Nat.mul_le_mul_left _ hstep
    _ = 5 * (6 ^ r * alive) := by ring
    _ ≤ 5 * (5 ^ r * m) := Nat.mul_le_mul_left 5 hgeo
    _ = 5 ^ (r + 1) * m := by rw [pow_succ]; ring

end RoundHeightBound

section FlatOutSubtreeSection

/-- A `BTree` `t` is faithfully embedded inside `out : RcOutTD` (capacity `capOut`, row width `B3`)
rooted at index `x < used`, using only node indices in `nodes : Finset ℕ` (with `nodes ⊆ range used`),
where every node's bag row is sorted (`encodeBagRow B3`), and child pointers match `outLeft`/`outRight`/
`outPar`. Note that `outPar[x]` is NOT constrained, so attaching `x` under a fresh parent `z ≥ used`
preserves `FlatOutSubtree` for `x` and all disjoint roots. -/
inductive FlatOutSubtree (out : RcOutTD) (capOut B3 used : ℕ) :
    ℕ → Finset ℕ → BTree → Prop
  | leaf {x : ℕ} {B : Finset ℕ}
      (hx : x < used)
      (hcard : B.card ≤ B3)
      (hbl : out.outBL.getD x 0 = B.card)
      (hbag : flatRow out.outBag B3 x = encodeBagRow B3 B)
      (hl : out.outLeft.getD x capOut = capOut)
      (hr : out.outRight.getD x capOut = capOut) :
      FlatOutSubtree out capOut B3 used x {x} (.leaf B)
  | binary {x lx rx : ℕ} {B : Finset ℕ} {nl nr : Finset ℕ} {l r : BTree}
      (hx : x < used)
      (hcard : B.card ≤ B3)
      (hbl : out.outBL.getD x 0 = B.card)
      (hbag : flatRow out.outBag B3 x = encodeBagRow B3 B)
      (hlx : out.outLeft.getD x capOut = lx)
      (hrx : out.outRight.getD x capOut = rx)
      (hpl : out.outPar.getD lx capOut = x)
      (hpr : out.outPar.getD rx capOut = x)
      (hdisj : Disjoint nl nr)
      (hx_nl : x ∉ nl)
      (hx_nr : x ∉ nr)
      (hsubL : FlatOutSubtree out capOut B3 used lx nl l)
      (hsubR : FlatOutSubtree out capOut B3 used rx nr r) :
      FlatOutSubtree out capOut B3 used x (insert x (nl ∪ nr)) (.binary B l r)

lemma FlatOutSubtree.root_mem {out : RcOutTD} {capOut B3 used x : ℕ} {ns : Finset ℕ} {t : BTree}
    (h : FlatOutSubtree out capOut B3 used x ns t) : x ∈ ns := by
  cases h with
  | leaf => exact Finset.mem_singleton_self _
  | binary => exact Finset.mem_insert_self _ _

lemma FlatOutSubtree.nodes_lt {out : RcOutTD} {capOut B3 used x : ℕ} {ns : Finset ℕ} {t : BTree}
    (h : FlatOutSubtree out capOut B3 used x ns t) : ∀ y ∈ ns, y < used := by
  induction h with
  | leaf hx => intro y hy; rw [Finset.mem_singleton.mp hy]; exact hx
  | binary hx _ _ _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hx
    · rcases Finset.mem_union.mp hy' with hL | hR
      · exact ihL y hL
      · exact ihR y hR

/-- Preserving `FlatOutSubtree` when `out` is updated ONLY at `z ≥ used` and `outPar[nu], outPar[nv]`
where `nu, nv ∉ ns \ {x}` (i.e. `nu, nv` are never strict descendants of `x`). -/
lemma FlatOutSubtree.preserve_append {out out' : RcOutTD} {capOut B3 used used' x : ℕ}
    {ns : Finset ℕ} {t : BTree}
    (h : FlatOutSubtree out capOut B3 used x ns t)
    (hused : used ≤ used')
    (hbl : ∀ y ∈ ns, out'.outBL.getD y 0 = out.outBL.getD y 0)
    (hbag : ∀ y ∈ ns, flatRow out'.outBag B3 y = flatRow out.outBag B3 y)
    (hl : ∀ y ∈ ns, out'.outLeft.getD y capOut = out.outLeft.getD y capOut)
    (hr : ∀ y ∈ ns, out'.outRight.getD y capOut = out.outRight.getD y capOut)
    (hpar : ∀ y ∈ ns, y ≠ x → out'.outPar.getD y capOut = out.outPar.getD y capOut) :
    FlatOutSubtree out' capOut B3 used' x ns t := by
  induction h with
  | leaf hx hcard hbl0 hbag0 hl0 hr0 =>
    exact .leaf (lt_of_lt_of_le hx hused) hcard
      ((hbl _ (Finset.mem_singleton_self _)).trans hbl0)
      ((hbag _ (Finset.mem_singleton_self _)).trans hbag0)
      ((hl _ (Finset.mem_singleton_self _)).trans hl0)
      ((hr _ (Finset.mem_singleton_self _)).trans hr0)
  | @binary x lx rx B nl nr l r hx hcard hbl0 hbag0 hlx hrx hpl hpr hdisj hxL hxR hsubL hsubR ihL ihR =>
    have hx_mem : x ∈ insert x (nl ∪ nr) := Finset.mem_insert_self _ _
    have hnl_sub : ∀ y ∈ nl, y ∈ insert x (nl ∪ nr) := fun y hy => Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
    have hnr_sub : ∀ y ∈ nr, y ∈ insert x (nl ∪ nr) := fun y hy => Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)
    have hlx_mem : lx ∈ nl := hsubL.root_mem
    have hrx_mem : rx ∈ nr := hsubR.root_mem
    have hlx_ne : lx ≠ x := fun heq => hxL (heq ▸ hlx_mem)
    have hrx_ne : rx ≠ x := fun heq => hxR (heq ▸ hrx_mem)
    refine .binary (lt_of_lt_of_le hx hused) hcard
      ((hbl x hx_mem).trans hbl0)
      ((hbag x hx_mem).trans hbag0)
      ((hl x hx_mem).trans hlx)
      ((hr x hx_mem).trans hrx)
      ((hpar lx (hnl_sub lx hlx_mem) hlx_ne).trans hpl)
      ((hpar rx (hnr_sub rx hrx_mem) hrx_ne).trans hpr)
      hdisj hxL hxR ?_ ?_
    · exact ihL (fun y hy => hbl y (hnl_sub y hy)) (fun y hy => hbag y (hnl_sub y hy))
        (fun y hy => hl y (hnl_sub y hy)) (fun y hy => hr y (hnl_sub y hy))
        (fun y hy _ => hpar y (hnl_sub y hy) (fun heq => hxL (heq ▸ hy)))
    · exact ihR (fun y hy => hbl y (hnr_sub y hy)) (fun y hy => hbag y (hnr_sub y hy))
        (fun y hy => hl y (hnr_sub y hy)) (fun y hy => hr y (hnr_sub y hy))
        (fun y hy _ => hpar y (hnr_sub y hy) (fun heq => hxR (heq ▸ hy)))

lemma sortedUnion3_eq_finset_union {A B C : Finset ℕ} :
    sortedUnion (sortedUnion (A.sort (· ≤ ·)) (B.sort (· ≤ ·))) (C.sort (· ≤ ·)) =
      (A ∪ B ∪ C).sort (· ≤ ·) := by
  rw [sortedUnion_eq_finset_union, sortedUnion_eq_finset_union]

end FlatOutSubtreeSection

section BTreeClusterStep

/-- Pure cluster merge correctness for **Rake**: merging leaf cluster `(cov_u, bt_u, top_u)` into
parent cluster `(cov_p, bt_p, top_p, bot_p)` when `parent(top_u) = some bot_p` preserves
`ConnectedBags`, `allVerts`, `AllBags`, `ExistsBag`, and `top_p ∪ bot_p ⊆ rootBag`. -/
lemma rc_rake_btree_correct {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {B0 : ℕ} (hW : ∀ x : V, (D.bag x).card ≤ B0)
    {cov_p cov_u : Finset V} {top_p bot_p top_u : V} {bt_p bt_u : BTree}
    (hdisj : Disjoint cov_p cov_u)
    (hpar_u : D.tree.parent top_u = some bot_p)
    (hsub_u : ∀ x ∈ cov_u, D.tree.Ancestor top_u x)
    (hno_u : ∀ x ∈ cov_p, ¬ D.tree.Ancestor top_u x)
    (hbtp_conn : bt_p.ConnectedBags) (hbtu_conn : bt_u.ConnectedBags)
    (hbtp_verts : bt_p.allVerts = cov_p.biUnion D.bag)
    (hbtu_verts : bt_u.allVerts = cov_u.biUnion D.bag)
    (hbtp_root : D.bag top_p ∪ D.bag bot_p ⊆ bt_p.rootBag)
    (hbtu_root : D.bag top_u ⊆ bt_u.rootBag)
    (hbtp_all : bt_p.AllBags (fun S => S.card ≤ 3 * B0 ∧ S ⊆ VG))
    (hbtu_all : bt_u.AllBags (fun S => S.card ≤ 3 * B0 ∧ S ⊆ VG)) :
    let bagZ := D.bag top_p ∪ D.bag bot_p ∪ D.bag top_u
    let bt' := BTree.binary bagZ bt_p bt_u
    bt'.ConnectedBags ∧
    bt'.allVerts = (cov_p ∪ cov_u).biUnion D.bag ∧
    D.bag top_p ∪ D.bag bot_p ⊆ bt'.rootBag ∧
    bt'.AllBags (fun S => S.card ≤ 3 * B0 ∧ S ⊆ VG) ∧
    bt'.height = 1 + max bt_p.height bt_u.height := by
  intro bagZ bt'
  -- Key running-intersection fact: any vertex in both `cov_p` and `cov_u` lies in `D.bag bot_p ∩ D.bag top_u`.
  have hinter : ∀ v, v ∈ bt_p.allVerts → v ∈ bt_u.allVerts → v ∈ D.bag bot_p ∧ v ∈ D.bag top_u := by
    intro v hvp hvu
    rw [hbtp_verts, Finset.mem_biUnion] at hvp
    rw [hbtu_verts, Finset.mem_biUnion] at hvu
    obtain ⟨xp, hxp_mem, hv_xp⟩ := hvp
    obtain ⟨xu, hxu_mem, hv_xu⟩ := hvu
    have hv_VG : v ∈ VG := hD.1 xp hv_xp
    have hanc_u : D.tree.Ancestor top_u xu := hsub_u xu hxu_mem
    have hnot_anc : ¬ D.tree.Ancestor top_u xp := hno_u xp hxp_mem
    have htop_u : v ∈ D.bag top_u := by
      have htop_anc_xp := D.topNode_ancestor_of_mem_bag hD hv_VG hv_xp
      have htop_anc_xu := D.topNode_ancestor_of_mem_bag hD hv_VG hv_xu
      -- Since `topNode` is an ancestor of both `xp` (outside `subtree top_u`) and `xu` (inside `subtree top_u`),
      -- `topNode` must be a strict ancestor of `top_u`!
      rcases D.tree.ancestor_total htop_anc_xu hanc_u with h1 | h2
      · exact D.mem_bag_of_ancestor_of_mem_bag hD hv_VG h1 hanc_u hv_xu
      · exact absurd (D.tree.ancestor_trans h2 htop_anc_xp) hnot_anc
    have hbot_p : v ∈ D.bag bot_p := by
      have htop_anc_xp := D.topNode_ancestor_of_mem_bag hD hv_VG hv_xp
      have htop_anc_u := D.topNode_ancestor_of_mem_bag hD hv_VG htop_u
      have hne : D.topNode hD hv_VG ≠ top_u := fun heq => hnot_anc (heq ▸ htop_anc_xp)
      have hanc_bot := D.tree.ancestor_parent_of_ne htop_anc_u hne hpar_u
      exact D.mem_bag_of_ancestor_of_mem_bag hD hv_VG hanc_bot (D.tree.ancestor_of_parent hpar_u) htop_u
    exact ⟨hbot_p, htop_u⟩
  have hbagZ_card : bagZ.card ≤ 3 * B0 := by
    calc bagZ.card ≤ (D.bag top_p ∪ D.bag bot_p).card + (D.bag top_u).card := Finset.card_union_le _ _
      _ ≤ (D.bag top_p).card + (D.bag bot_p).card + (D.bag top_u).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ B0 + B0 + B0 := by have := hW top_p; have := hW bot_p; have := hW top_u; wr_omega
      _ = 3 * B0 := by ring
  have hbagZ_sub : bagZ ⊆ VG :=
    Finset.union_subset (Finset.union_subset (hD.1 top_p) (hD.1 bot_p)) (hD.1 top_u)
  refine ⟨?_, ?_, ?_, ⟨⟨hbagZ_card, hbagZ_sub⟩, hbtp_all, hbtu_all⟩, rfl⟩
  · refine ⟨hbtp_conn, hbtu_conn, ?_, ?_, ?_⟩
    · intro v hvZ hvp
      rcases Finset.mem_union.mp hvZ with hvpb | hvu
      · exact hbtp_root hvpb
      · have hvu_all : v ∈ bt_u.allVerts := bt_u.rootBag_subset_allVerts (hbtu_root hvu)
        exact hbtp_root (Finset.mem_union_right _ (hinter v hvp hvu_all).1)
    · intro v hvZ hvu
      rcases Finset.mem_union.mp hvZ with hvpb | hvu'
      · have hvp_all : v ∈ bt_p.allVerts := bt_p.rootBag_subset_allVerts (hbtp_root hvpb)
        exact hbtu_root (hinter v hvp_all hvu).2
      · exact hbtu_root hvu'
    · intro v hvp hvu
      exact Finset.mem_union_right _ (hinter v hvp hvu).2
  · simp only [bt', BTree.allVerts]
    rw [Finset.union_biUnion, ← hbtp_verts, ← hbtu_verts]
    have hsub : bagZ ⊆ bt_p.allVerts ∪ bt_u.allVerts := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvpb | hvu
      · exact Finset.mem_union_left _ (bt_p.rootBag_subset_allVerts (hbtp_root hvpb))
      · exact Finset.mem_union_right _ (bt_u.rootBag_subset_allVerts (hbtu_root hvu))
    ext v; simp only [Finset.mem_union]
    constructor
    · rintro ((hv | hv) | hv)
      · exact Finset.mem_union.mp (hsub hv)
      · exact Or.inl hv
      · exact Or.inr hv
    · rintro (hv | hv)
      · exact Or.inl (Or.inr hv)
      · exact Or.inr hv
  · exact Finset.subset_union_left

/-- Pure cluster merge correctness for **Compress**: merging `(cov_u, bt_u, top_u, bot_u)` with its
unique active child `(cov_v, bt_v, top_v, bot_v)` when `parent(top_v) = some bot_u` produces
`bagZ = D.bag top_u ∪ D.bag top_v ∪ D.bag bot_v` and preserves all cluster invariants with
new bottom portal `bot_v`! -/
lemma rc_comp_btree_correct {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {B0 : ℕ} (hW : ∀ x : V, (D.bag x).card ≤ B0)
    {cov_u cov_v : Finset V} {top_u bot_u top_v bot_v : V} {bt_u bt_v : BTree}
    (hpar_v : D.tree.parent top_v = some bot_u)
    (hsub_v : ∀ x ∈ cov_v, D.tree.Ancestor top_v x)
    (hno_v : ∀ x ∈ cov_u, ¬ D.tree.Ancestor top_v x)
    (hbtu_conn : bt_u.ConnectedBags) (hbtv_conn : bt_v.ConnectedBags)
    (hbtu_verts : bt_u.allVerts = cov_u.biUnion D.bag)
    (hbtv_verts : bt_v.allVerts = cov_v.biUnion D.bag)
    (hbtu_root : D.bag top_u ∪ D.bag bot_u ⊆ bt_u.rootBag)
    (hbtv_root : D.bag top_v ∪ D.bag bot_v ⊆ bt_v.rootBag)
    (hbtu_all : bt_u.AllBags (fun S => S.card ≤ 3 * B0 ∧ S ⊆ VG))
    (hbtv_all : bt_v.AllBags (fun S => S.card ≤ 3 * B0 ∧ S ⊆ VG)) :
    let bagZ := D.bag top_u ∪ D.bag top_v ∪ D.bag bot_v
    let bt' := BTree.binary bagZ bt_u bt_v
    bt'.ConnectedBags ∧
    bt'.allVerts = (cov_u ∪ cov_v).biUnion D.bag ∧
    D.bag top_u ∪ D.bag bot_v ⊆ bt'.rootBag ∧
    bt'.AllBags (fun S => S.card ≤ 3 * B0 ∧ S ⊆ VG) ∧
    bt'.height = 1 + max bt_u.height bt_v.height := by
  intro bagZ bt'
  have hinter : ∀ v, v ∈ bt_u.allVerts → v ∈ bt_v.allVerts → v ∈ D.bag bot_u ∧ v ∈ D.bag top_v := by
    intro v hvu hvv
    rw [hbtu_verts, Finset.mem_biUnion] at hvu
    rw [hbtv_verts, Finset.mem_biUnion] at hvv
    obtain ⟨xu, hxu_mem, hv_xu⟩ := hvu
    obtain ⟨xv, hxv_mem, hv_xv⟩ := hvv
    have hv_VG : v ∈ VG := hD.1 xu hv_xu
    have hanc_v : D.tree.Ancestor top_v xv := hsub_v xv hxv_mem
    have hnot_anc : ¬ D.tree.Ancestor top_v xu := hno_v xu hxu_mem
    have htop_v : v ∈ D.bag top_v := by
      have htop_anc_xu := D.topNode_ancestor_of_mem_bag hD hv_VG hv_xu
      have htop_anc_xv := D.topNode_ancestor_of_mem_bag hD hv_VG hv_xv
      rcases D.tree.ancestor_total htop_anc_xv hanc_v with h1 | h2
      · exact D.mem_bag_of_ancestor_of_mem_bag hD hv_VG h1 hanc_v hv_xv
      · exact absurd (D.tree.ancestor_trans h2 htop_anc_xu) hnot_anc
    have hbot_u : v ∈ D.bag bot_u := by
      have htop_anc_xu := D.topNode_ancestor_of_mem_bag hD hv_VG hv_xu
      have htop_anc_v := D.topNode_ancestor_of_mem_bag hD hv_VG htop_v
      have hne : D.topNode hD hv_VG ≠ top_v := fun heq => hnot_anc (heq ▸ htop_anc_xu)
      have hanc_bot := D.tree.ancestor_parent_of_ne htop_anc_v hne hpar_v
      exact D.mem_bag_of_ancestor_of_mem_bag hD hv_VG hanc_bot (D.tree.ancestor_of_parent hpar_v) htop_v
    exact ⟨hbot_u, htop_v⟩
  have hbagZ_card : bagZ.card ≤ 3 * B0 := by
    calc bagZ.card ≤ (D.bag top_u ∪ D.bag top_v).card + (D.bag bot_v).card := Finset.card_union_le _ _
      _ ≤ (D.bag top_u).card + (D.bag top_v).card + (D.bag bot_v).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ B0 + B0 + B0 := by have := hW top_u; have := hW top_v; have := hW bot_v; wr_omega
      _ = 3 * B0 := by ring
  have hbagZ_sub : bagZ ⊆ VG :=
    Finset.union_subset (Finset.union_subset (hD.1 top_u) (hD.1 top_v)) (hD.1 bot_v)
  refine ⟨?_, ?_, ?_, ⟨⟨hbagZ_card, hbagZ_sub⟩, hbtu_all, hbtv_all⟩, rfl⟩
  · refine ⟨hbtu_conn, hbtv_conn, ?_, ?_, ?_⟩
    · intro v hvZ hvu
      rcases Finset.mem_union.mp hvZ with hvut | hvbv
      · rcases Finset.mem_union.mp hvut with hvt_u | hvt_v
        · exact hbtu_root (Finset.mem_union_left _ hvt_u)
        · have hvv_all : v ∈ bt_v.allVerts := bt_v.rootBag_subset_allVerts (hbtv_root (Finset.mem_union_left _ hvt_v))
          exact hbtu_root (Finset.mem_union_right _ (hinter v hvu hvv_all).1)
      · have hvv_all : v ∈ bt_v.allVerts := bt_v.rootBag_subset_allVerts (hbtv_root (Finset.mem_union_right _ hvbv))
        exact hbtu_root (Finset.mem_union_right _ (hinter v hvu hvv_all).1)
    · intro v hvZ hvv
      rcases Finset.mem_union.mp hvZ with hvut | hvbv
      · rcases Finset.mem_union.mp hvut with hvt_u | hvt_v
        · have hvu_all : v ∈ bt_u.allVerts := bt_u.rootBag_subset_allVerts (hbtu_root (Finset.mem_union_left _ hvt_u))
          exact hbtv_root (Finset.mem_union_left _ (hinter v hvu_all hvv).2)
        · exact hbtv_root (Finset.mem_union_left _ hvt_v)
      · exact hbtv_root (Finset.mem_union_right _ hvbv)
    · intro v hvu hvv
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (hinter v hvu hvv).2)
  · simp only [bt', BTree.allVerts]
    rw [Finset.union_biUnion, ← hbtu_verts, ← hbtv_verts]
    have hsub : bagZ ⊆ bt_u.allVerts ∪ bt_v.allVerts := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvut | hvbv
      · rcases Finset.mem_union.mp hvut with hvt_u | hvt_v
        · exact Finset.mem_union_left _ (bt_u.rootBag_subset_allVerts (hbtu_root (Finset.mem_union_left _ hvt_u)))
        · exact Finset.mem_union_right _ (bt_v.rootBag_subset_allVerts (hbtv_root (Finset.mem_union_left _ hvt_v)))
      · exact Finset.mem_union_right _ (bt_v.rootBag_subset_allVerts (hbtv_root (Finset.mem_union_right _ hvbv)))
    ext v; simp only [Finset.mem_union]
    constructor
    · rintro ((hv | hv) | hv)
      · exact Finset.mem_union.mp (hsub hv)
      · exact Or.inl hv
      · exact Or.inr hv
    · rintro (hv | hv)
      · exact Or.inl (Or.inr hv)
      · exact Or.inr hv
  · intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_right _ h2

end BTreeClusterStep

end MinorDecomp.Dyn
