module

public import MinorDecomp.Dyn.WramRefineGraftTree2a
public import MinorDecomp.Dyn.WramRefine
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Component Grafting — Phase 3b-2 (Weighted Binary Tree Construction per Leaf)

Word-RAM subroutines and pure models for Phase 3b of `refGraftComponents`
(`[Dyn2023, Lemma 5.13]` via `refGraftWeightedLTree` from `WramRefineGraftLTree.lean` and
`ltBuildBalanced` / `refAttachChild` from `WramRefine.lean`):

1. `refGraftBuildBucketTrees`: for `b = 0 .. nB - 1` with `bCount[b] > 0`, calls `ltBuildBalanced`
   on the contiguous bucket slice `bItems[bOff[b] .. bOff[b] + bCount[b])`, allocates
   `bCount[b] - 1` fresh internal nodes, and records each bucket root in `bRoots[0..nNE)`.
2. `refGraftJoinSpineWram`: joins `bRoots[0..nNE)` (`1 ≤ nNE`) into a right-leaning binary spine
   matching `refGraftJoinSpine`, allocating `nNE - 1` fresh internal nodes starting at `spineBase`.
3. `refGraftBucketOneLeafModel`: the pure bucketing of one leaf (bucket counts, offsets, and the
   scatter of the unit roots into the buckets).
4. `refGraftBuildOneLeafModel`: the pure model of building the full capped-bucket weighted binary
   tree of one leaf `ℓ < mX` with `k ≥ 1` components. It fills all `k - 1` fresh internal bags
   with `locBag[ℓ]` and attaches the root to `ℓ` as `refAttachChild` does.
5. `refGraftLeafCountSum`: the number of units over the leaves `ℓ < n`.
-/

open WordRAM
open scoped WordRAM.Sep

namespace MinorDecomp.Dyn

@[expose] public section

/-! ### Helper Separation-Algebra Slice Lemmas -/

lemma refGraft_assn_split_slice (p : ℕ) {xs : List ℕ} {off len : ℕ}
    (h : off + len ≤ xs.length) :
    Assn.list p xs =
      Assn.list p (xs.take off) *
      Assn.list (p + off) ((xs.drop off).take len) *
      Assn.list (p + (off + len)) (xs.drop (off + len)) := by
  have h1 : xs = xs.take off ++ ((xs.drop off).take len ++ xs.drop (off + len)) := by
    have ha : (xs.drop off).take len ++ (xs.drop off).drop len = xs.drop off := List.take_append_drop ..
    rw [List.drop_drop] at ha
    rw [ha, List.take_append_drop]
  have htkL : (xs.take off).length = off := by rw [List.length_take]; wr_omega
  have hmidL : ((xs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; wr_omega
  conv_lhs => rw [h1]
  rw [Assn.list_append, htkL, Assn.list_append, hmidL, Nat.add_assoc]; ac_rfl

/-- Replaces rows `base .. base + nInt - 1` in a flat bag array `locBag` of shape `localCap × B`. -/
def refGraftReplaceBagBlock (locBag : List ℕ) (B base nInt : ℕ) (blk' : List ℕ) : List ℕ :=
  locBag.take (base * B) ++ blk' ++ locBag.drop ((base + nInt) * B)

lemma refGraftReplaceBagBlock_length {locBag blk' : List ℕ} {localCap B base nInt : ℕ}
    (hlen : locBag.length = localCap * B) (hblk : base + nInt ≤ localCap)
    (hblk'L : blk'.length = nInt * B) :
    (refGraftReplaceBagBlock locBag B base nInt blk').length = localCap * B := by
  unfold refGraftReplaceBagBlock
  have h1 : base * B ≤ localCap * B := Nat.mul_le_mul_right B (by wr_omega)
  have h2 : (base + nInt) * B ≤ localCap * B := Nat.mul_le_mul_right B hblk
  have h3 : (base + nInt) * B = base * B + nInt * B := Nat.add_mul base nInt B
  simp only [List.length_append, List.length_take, List.length_drop, hlen, hblk'L]
  wr_omega

lemma refGraft_locBag_split_leaf_and_block (p : ℕ) {locBag : List ℕ}
    {localCap B leaf base nInt : ℕ}
    (hlen : locBag.length = localCap * B)
    (hleaf : leaf < base) (hblk : base + nInt ≤ localCap) :
    Assn.list p locBag =
      Assn.list p (locBag.take (leaf * B)) *
      Assn.list (p + leaf * B) (flatRow locBag B leaf) *
      Assn.list (p + (leaf + 1) * B)
        ((locBag.drop ((leaf + 1) * B)).take ((base - (leaf + 1)) * B)) *
      Assn.list (p + base * B) ((locBag.drop (base * B)).take (nInt * B)) *
      Assn.list (p + (base + nInt) * B) (locBag.drop ((base + nInt) * B)) := by
  have hbB : base * B ≤ locBag.length := by rw [hlen]; exact Nat.mul_le_mul_right B (by wr_omega)
  have hbnB : (base + nInt) * B ≤ locBag.length := by rw [hlen]; exact Nat.mul_le_mul_right B hblk
  have hbn_eq : base * B + nInt * B = (base + nInt) * B := (Nat.add_mul base nInt B).symm
  have hl1B : (leaf + 1) * B ≤ base * B := Nat.mul_le_mul_right B hleaf
  have hl_eq : leaf * B + B = (leaf + 1) * B := by ring
  have hmid_eq : (leaf + 1) * B + (base - (leaf + 1)) * B = base * B := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hleaf]
  have hstep1 := refGraft_assn_split_slice p (xs := locBag) (off := base * B) (len := nInt * B) (by wr_omega)
  rw [hbn_eq] at hstep1
  have htake_len : (locBag.take (base * B)).length = base * B := by rw [List.length_take]; wr_omega
  have hstep2 := refGraft_assn_split_slice p (xs := locBag.take (base * B))
    (off := leaf * B) (len := B) (by wr_omega)
  rw [hl_eq] at hstep2
  have ht1 : (locBag.take (base * B)).take (leaf * B) = locBag.take (leaf * B) := by
    rw [List.take_take, Nat.min_eq_left (by
      have : leaf * B ≤ (leaf + 1) * B := Nat.mul_le_mul_right B (by wr_omega); wr_omega)]
  have ht2 : ((locBag.take (base * B)).drop (leaf * B)).take B = flatRow locBag B leaf := by
    unfold flatRow
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
  have ht3 : (locBag.take (base * B)).drop ((leaf + 1) * B) =
      (locBag.drop ((leaf + 1) * B)).take ((base - (leaf + 1)) * B) := by
    rw [List.drop_take]; congr 1; rw [Nat.sub_mul]
  rw [ht1, ht2, ht3] at hstep2
  rw [hstep1, hstep2]

lemma refGraft_locBag_join_leaf_and_block (p : ℕ) {locBag blk' : List ℕ}
    {localCap B leaf base nInt : ℕ}
    (hlen : locBag.length = localCap * B)
    (hleaf : leaf < base) (hblk : base + nInt ≤ localCap) (hblk'L : blk'.length = nInt * B) :
    Assn.list p (locBag.take (leaf * B)) *
      Assn.list (p + leaf * B) (flatRow locBag B leaf) *
      Assn.list (p + (leaf + 1) * B)
        ((locBag.drop ((leaf + 1) * B)).take ((base - (leaf + 1)) * B)) *
      Assn.list (p + base * B) blk' *
      Assn.list (p + (base + nInt) * B) (locBag.drop ((base + nInt) * B)) =
    Assn.list p (refGraftReplaceBagBlock locBag B base nInt blk') := by
  have hbB : base * B ≤ locBag.length := by rw [hlen]; exact Nat.mul_le_mul_right B (by wr_omega)
  have hl1B : (leaf + 1) * B ≤ base * B := Nat.mul_le_mul_right B hleaf
  have hl_eq : leaf * B + B = (leaf + 1) * B := by ring
  have hbn_eq : base * B + nInt * B = (base + nInt) * B := (Nat.add_mul base nInt B).symm
  have htake_len : (locBag.take (base * B)).length = base * B := by rw [List.length_take]; wr_omega
  have hstep2 := refGraft_assn_split_slice p (xs := locBag.take (base * B))
    (off := leaf * B) (len := B) (by wr_omega)
  rw [hl_eq] at hstep2
  have ht1 : (locBag.take (base * B)).take (leaf * B) = locBag.take (leaf * B) := by
    rw [List.take_take, Nat.min_eq_left (by
      have : leaf * B ≤ (leaf + 1) * B := Nat.mul_le_mul_right B (by wr_omega); wr_omega)]
  have ht2 : ((locBag.take (base * B)).drop (leaf * B)).take B = flatRow locBag B leaf := by
    unfold flatRow
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
  have ht3 : (locBag.take (base * B)).drop ((leaf + 1) * B) =
      (locBag.drop ((leaf + 1) * B)).take ((base - (leaf + 1)) * B) := by
    rw [List.drop_take]; congr 1; rw [Nat.sub_mul]
  rw [ht1, ht2, ht3] at hstep2
  rw [← hstep2]
  unfold refGraftReplaceBagBlock
  rw [Assn.list_append, Assn.list_append, htake_len, List.length_append, htake_len, hblk'L,
    hbn_eq]

/-! ### 1. `refGraftBuildBucketTrees` -/

/-- Pure one-bucket step for `ltBuildBalanced`. -/
def refGraftLtBalRes (leaves : List ℕ) (base localCap : ℕ)
    (parL leftL rightL : List ℕ) : ℕ × List ℕ × List ℕ × List ℕ :=
  if leaves.length < 2 then
    (leaves.getD 0 0, parL.set (leaves.getD 0 0) localCap, leftL, rightL)
  else
    let res := ltBalStep leaves base leaves.length (parL.set base localCap) leftL rightL (leaves.length - 1)
    (base, res.1, res.2.1, res.2.2)

lemma refGraftLtBalRes_lengths (leaves : List ℕ) (base localCap : ℕ)
    (parL leftL rightL : List ℕ) :
    let r := refGraftLtBalRes leaves base localCap parL leftL rightL
    r.2.1.length = parL.length ∧ r.2.2.1.length = leftL.length ∧ r.2.2.2.length = rightL.length := by
  unfold refGraftLtBalRes
  split_ifs
  · simp
  · have h := ltBalStep_lengths leaves base leaves.length (parL.set base localCap) leftL rightL (leaves.length - 1)
    simpa [List.length_set] using h

/-- Pure model of `refGraftBuildBucketTrees` after processing buckets `0 .. b - 1`. -/
def refGraftBuildBucketTreesModel (localCap : ℕ) (bCount bOff bItems : List ℕ) :
    ℕ → ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ →
      ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ
  | 0, st => st
  | b + 1, st =>
    let (nNE, nextFree, bRoots, locPar, locLeft, locRight) :=
      refGraftBuildBucketTreesModel localCap bCount bOff bItems b st
    let cnt := bCount.getD b 0
    if 0 < cnt then
      let off := bOff.getD b 0
      let leaves := (bItems.drop off).take cnt
      let (r, par', left', right') := refGraftLtBalRes leaves nextFree localCap locPar locLeft locRight
      (nNE + 1, nextFree + (cnt - 1), bRoots.set nNE r, par', left', right')
    else
      (nNE, nextFree, bRoots, locPar, locLeft, locRight)

lemma refGraftBuildBucketTreesModel_props (localCap : ℕ) (bCount bOff bItems : List ℕ)
    (nextFree0 : ℕ) (bRoots0 par0 left0 right0 : List ℕ) (b : ℕ) :
    let st := refGraftBuildBucketTreesModel localCap bCount bOff bItems b
      (0, nextFree0, bRoots0, par0, left0, right0)
    st.1 ≤ b ∧
    st.1 + (st.2.1 - nextFree0) = ((List.range b).map fun j => bCount.getD j 0).sum ∧
    nextFree0 ≤ st.2.1 ∧
    st.2.2.1.length = bRoots0.length ∧
    st.2.2.2.1.length = par0.length ∧
    st.2.2.2.2.1.length = left0.length ∧
    st.2.2.2.2.2.length = right0.length := by
  induction b with
  | zero => simp [refGraftBuildBucketTreesModel]
  | succ b ih =>
    dsimp only at ih ⊢
    dsimp only [refGraftBuildBucketTreesModel]
    generalize refGraftBuildBucketTreesModel localCap bCount bOff bItems b
      (0, nextFree0, bRoots0, par0, left0, right0) = st at ih ⊢
    rcases st with ⟨nNE, nf, bR, pL, lL, rL⟩
    dsimp only at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    split_ifs with hcnt
    · dsimp only
      have hL := refGraftLtBalRes_lengths ((bItems.drop (bOff.getD b 0)).take (bCount.getD b 0))
        nf localCap pL lL rL
      dsimp only at hL
      refine ⟨by wr_omega, by wr_omega, by wr_omega, by rw [List.length_set, ih.2.2.2.1],
        by rw [hL.1, ih.2.2.2.2.1], by rw [hL.2.1, ih.2.2.2.2.2.1],
        by rw [hL.2.2, ih.2.2.2.2.2.2]⟩
    · dsimp only
      have h0 : bCount.getD b 0 = 0 := by wr_omega
      refine ⟨by wr_omega, by wr_omega, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1,
        ih.2.2.2.2.2.2⟩

lemma refGraftBuildBucketTreesModel_nNE_pos {localCap nB : ℕ} {bCount bOff bItems : List ℕ}
    {nextFree0 : ℕ} {bRoots0 par0 left0 right0 : List ℕ}
    (hsum_pos : 0 < ((List.range nB).map fun j => bCount.getD j 0).sum) :
    0 < (refGraftBuildBucketTreesModel localCap bCount bOff bItems nB
      (0, nextFree0, bRoots0, par0, left0, right0)).1 := by
  induction nB with
  | zero => simp at hsum_pos
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] at hsum_pos
    dsimp only [refGraftBuildBucketTreesModel]
    split_ifs with hcnt
    · wr_omega
    · have h0 : bCount.getD b 0 = 0 := by wr_omega
      exact ih (by wr_omega)

lemma refGraftBuildBucketTreesModel_roots_lt {localCap nB : ℕ} {bCount bOff bItems : List ℕ}
    {nextFree0 : ℕ} {bRoots0 par0 left0 right0 : List ℕ}
    (hnB_rL : nB ≤ bRoots0.length)
    (hcap_fit : nextFree0 + (((List.range nB).map fun j => bCount.getD j 0).sum - 1) ≤ localCap)
    (hitems_lt : ∀ x ∈ bItems, x < localCap)
    (hslice_ok : ∀ b < nB, bOff.getD b 0 + bCount.getD b 0 ≤ bItems.length) :
    ∀ b ≤ nB,
      let st := refGraftBuildBucketTreesModel localCap bCount bOff bItems b
        (0, nextFree0, bRoots0, par0, left0, right0)
      ∀ j < st.1, st.2.2.1.getD j 0 < localCap := by
  have hsum_mono : ∀ {a b : ℕ}, a ≤ b →
      ((List.range a).map fun j => bCount.getD j 0).sum ≤
      ((List.range b).map fun j => bCount.getD j 0).sum := by
    intro a b hab
    induction b with
    | zero => have ha0 : a = 0 := (by wr_omega); subst ha0; exact le_rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · rw [List.range_succ, List.map_append, List.sum_append]; have := ih (by wr_omega); wr_omega
  intro b hb
  induction b with
  | zero =>
    dsimp only [refGraftBuildBucketTreesModel]; intro j hj; wr_omega
  | succ b ih =>
    have hprev := ih (by wr_omega)
    dsimp only at hprev ⊢
    dsimp only [refGraftBuildBucketTreesModel]
    have hP := refGraftBuildBucketTreesModel_props localCap bCount bOff bItems
      nextFree0 bRoots0 par0 left0 right0 b
    dsimp only at hP
    generalize refGraftBuildBucketTreesModel localCap bCount bOff bItems b
      (0, nextFree0, bRoots0, par0, left0, right0) = st at hprev hP ⊢
    rcases st with ⟨nNE, nf, bR, pL, lL, rL⟩
    dsimp only at hprev hP ⊢
    split_ifs with hcnt
    · dsimp only
      intro j hj
      have hj_rL : j < bR.length := by rw [hP.2.2.2.1]; wr_omega
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hj_rL), List.getElem_set]
      by_cases hjeq : nNE = j
      · subst j; simp only [↓reduceIte]
        wr_set leaves := (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0)
        have hleavesL : leaves.length = bCount.getD b 0 := by
          rw [List.length_take, List.length_drop]; have := hslice_ok b hb; wr_omega
        unfold refGraftLtBalRes
        split_ifs with hlt2
        · dsimp only
          have hmem : leaves.getD 0 0 ∈ leaves := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          exact hitems_lt _ (List.mem_of_mem_drop (List.mem_of_mem_take hmem))
        · dsimp only
          have hsum_le := hsum_mono hb
          rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero] at hsum_le
          wr_omega
      · simp only [hjeq, ↓reduceIte]
        rw [← List.getD_eq_getElem bR 0 hj_rL]
        exact hprev j (by wr_omega)
    · exact hprev

/-- Builds balanced binary trees for every nonempty bucket `b < nB` using `ltBuildBalanced`,
recording each bucket's root in `bRoots[0..nNE)` and returning `nNE`. -/
wram_def refGraftBuildBucketTrees (ltBuildBalP : ℕ)
    (nB, nextFree, localCap, pBCount, pBOff, pBItems, pBRoots, pLocPar, pLocLeft, pLocRight) {
  nNE := 0
  b := 0
  while b < nB {
    cnt := mem[pBCount + b]
    if 0 < cnt {
      off := mem[pBOff + b]
      r := ltBuildBalP(pLocPar, pLocLeft, pLocRight, pBItems + off, nextFree, cnt, localCap)
      mem[pBRoots + nNE] := r
      nNE := nNE + 1
      nextFree := nextFree + (cnt - 1)
    } else {
      nNE := nNE
    }
    b := b + 1
  }
  return nNE
}

structure RefGraftBuildBucketsIn where
  nB : ℕ
  nextFree0 : ℕ
  localCap : ℕ
  bCount : List ℕ
  bOff : List ℕ
  bItems : List ℕ
  bRoots0 : List ℕ
  locPar0 : List ℕ
  locLeft0 : List ℕ
  locRight0 : List ℕ

/-- Bundled validity predicate for `refGraftBuildBucketTrees`. -/
irreducible_def RefGraftBuildBucketsValid (ws : ℕ) (d : RefGraftBuildBucketsIn) : Prop :=
  d.nB ≤ d.bCount.length ∧
  d.nB ≤ d.bOff.length ∧
  d.nB ≤ d.bRoots0.length ∧
  d.locPar0.length = d.localCap ∧
  d.locLeft0.length = d.localCap ∧
  d.locRight0.length = d.localCap ∧
  (∀ b < d.nB, d.bOff.getD b 0 + d.bCount.getD b 0 ≤ d.bItems.length) ∧
  (∀ x ∈ d.bItems, x < d.localCap) ∧
  d.nextFree0 + (((List.range d.nB).map fun j => d.bCount.getD j 0).sum - 1) ≤ d.localCap ∧
  3 * d.localCap + d.bItems.length + d.nB + 64 < 2 ^ ws

def refGraftBuildBucketTreesSpec (ws : ℕ) : Spec RefGraftBuildBucketsIn where
  pre := fun d args =>
    ⨆ (pBCount : ℕ) (pBOff : ℕ) (pBItems : ℕ) (pBRoots : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ),
      ⌜args = [d.nB, d.nextFree0, d.localCap, pBCount, pBOff, pBItems, pBRoots,
          pLocPar, pLocLeft, pLocRight] ∧ RefGraftBuildBucketsValid ws d⌝ *
      Assn.list pBCount d.bCount * Assn.list pBOff d.bOff * Assn.list pBItems d.bItems *
      Assn.list pBRoots d.bRoots0 *
      Assn.list pLocPar d.locPar0 * Assn.list pLocLeft d.locLeft0 * Assn.list pLocRight d.locRight0
  post := fun d args o =>
    ⨆ (pBCount : ℕ) (pBOff : ℕ) (pBItems : ℕ) (pBRoots : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ),
      let res := refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems d.nB
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)
      ⌜args = [d.nB, d.nextFree0, d.localCap, pBCount, pBOff, pBItems, pBRoots,
          pLocPar, pLocLeft, pLocRight] ∧ o = res.1⌝ *
      Assn.list pBCount d.bCount * Assn.list pBOff d.bOff * Assn.list pBItems d.bItems *
      Assn.list pBRoots res.2.2.1 *
      Assn.list pLocPar res.2.2.2.1 * Assn.list pLocLeft res.2.2.2.2.1 *
      Assn.list pLocRight res.2.2.2.2.2

private def refGraftRemBucketSum (bCount : List ℕ) (nB b : ℕ) : ℕ :=
  ((List.range (nB - b)).map fun j => bCount.getD (b + j) 0).sum

private lemma refGraftRemBucketSum_step (bCount : List ℕ) {nB b : ℕ} (hb : b < nB) :
    refGraftRemBucketSum bCount nB b =
      bCount.getD b 0 + refGraftRemBucketSum bCount nB (b + 1) := by
  unfold refGraftRemBucketSum
  have hsub : nB - b = (nB - (b + 1)) + 1 := by wr_omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
  simp only [Nat.add_zero]
  congr 1; congr 1
  apply List.map_congr_left
  intro j _; dsimp only [Function.comp_apply]; congr 1; wr_omega

private lemma refGraftRemBucketSum_zero (bCount : List ℕ) (nB : ℕ) :
    refGraftRemBucketSum bCount nB 0 = ((List.range nB).map fun j => bCount.getD j 0).sum := by
  simp [refGraftRemBucketSum]

private irreducible_def RefGraftBuildBucketsInv (d : RefGraftBuildBucketsIn)
    (b nNE nextFree : ℕ) (bRoots parL leftL rightL : List ℕ) : Prop :=
  b ≤ d.nB ∧
  (nNE, nextFree, bRoots, parL, leftL, rightL) =
    refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems b
      (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)

set_option maxHeartbeats 800000 in
theorem refGraftBuildBucketTrees_meets {ws : ℕ} {prog : Program} {f ltBuildBalP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBuildBucketTrees ltBuildBalP))
    (hlt : Meets ws prog ltBuildBalP
      ((ltBuildBalancedSpec ws).withCost fun d _ => 110 * d.leaves.length + 50)) :
    Meets ws prog f ((refGraftBuildBucketTreesSpec ws).withCost fun d _ =>
      110 * ((List.range d.nB).map fun j => d.bCount.getD j 0).sum + 130 * d.nB + 35) := by
  sep_enter d with hvalid
  rw [RefGraftBuildBucketsValid_def] at hvalid
  rcases hvalid with ⟨hbcL, hboL, hbrL, hparL, hleftL, hrightL, hsliceOk, hitemsLt, hcapFit, hws⟩
  sep_words
  have hpC_end : 0 < d.bCount.length → pBCount + d.bCount.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpO_end : 0 < d.bOff.length → pBOff + d.bOff.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpI_end : 0 < d.bItems.length → pBItems + d.bItems.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  have hpR_end : 0 < d.bRoots0.length → pBRoots + d.bRoots0.length ≤ 2 ^ ws :=
    fun h => hwords_4 (List.ne_nil_of_length_pos h)
  have hsum_mono : ∀ {a b : ℕ}, a ≤ b →
      ((List.range a).map fun j => d.bCount.getD j 0).sum ≤
      ((List.range b).map fun j => d.bCount.getD j 0).sum := by
    intro a b hab
    induction b with
    | zero => have ha0 : a = 0 := (by wr_omega); subst ha0; exact le_rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · rw [List.range_succ, List.map_append, List.sum_append]; have := ih (by wr_omega); wr_omega
  sep_step -- nNE := 0
  sep_step -- b := 0
  sep_while (fun st : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.nB, st.1, d.localCap, pBCount, pBOff, pBItems, pBRoots, pLocPar, pLocLeft, pLocRight,
       st.2.1, st.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
      RefGraftBuildBucketsInv d st.2.2.1 st.2.1 st.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1
        st.2.2.2.2.2.2.1,
      110 * refGraftRemBucketSum d.bCount d.nB st.2.2.1 + 130 * (d.nB - st.2.2.1) + 12,
      [Assn.list pBCount d.bCount, Assn.list pBOff d.bOff, Assn.list pBItems d.bItems,
       Assn.list pBRoots st.2.2.2.1, Assn.list pLocPar st.2.2.2.2.1,
       Assn.list pLocLeft st.2.2.2.2.2.1, Assn.list pLocRight st.2.2.2.2.2.2.1]⟩ : SInv))
    (fun st => d.nB - st.2.2.1)
    from (d.nextFree0, 0, 0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0, 0, 0, 0)
    with ⟨nextFree, nNE, b, bRoots, parL, leftL, rightL, cnt0, off0, r0⟩
  · rw [RefGraftBuildBucketsInv_def] at hinv
    rcases hinv with ⟨hb_le, hst_eq⟩
    have hb_lt : b < d.nB := by wr_omega
    have hP := refGraftBuildBucketTreesModel_props d.localCap d.bCount d.bOff d.bItems
      d.nextFree0 d.bRoots0 d.locPar0 d.locLeft0 d.locRight0 b
    dsimp only at hP
    have h1 : nNE = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems b
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).1 :=
      congrArg Prod.fst hst_eq
    have h2 : nextFree = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems b
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).2.1 :=
      congrArg (fun p => p.2.1) hst_eq
    have h3 : bRoots = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems b
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).2.2.1 :=
      congrArg (fun p => p.2.2.1) hst_eq
    have h4 : parL = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems b
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).2.2.2.1 :=
      congrArg (fun p => p.2.2.2.1) hst_eq
    have h5 : leftL = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems b
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).2.2.2.2.1 :=
      congrArg (fun p => p.2.2.2.2.1) hst_eq
    have h6 : rightL = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems b
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).2.2.2.2.2 :=
      congrArg (fun p => p.2.2.2.2.2) hst_eq
    have hnNE_le : nNE ≤ b := by rw [h1]; exact hP.1
    have hnf_sum : nNE + (nextFree - d.nextFree0) = ((List.range b).map fun j => d.bCount.getD j 0).sum := by
      rw [h1, h2]; exact hP.2.1
    have hnf_ge : d.nextFree0 ≤ nextFree := by rw [h2]; exact hP.2.2.1
    have hbr_len : bRoots.length = d.bRoots0.length := by rw [h3, hP.2.2.2.1]
    have hpar_len : parL.length = d.localCap := by rw [h4, hP.2.2.2.2.1, hparL]
    have hleft_len : leftL.length = d.localCap := by rw [h5, hP.2.2.2.2.2.1, hleftL]
    have hright_len : rightL.length = d.localCap := by rw [h6, hP.2.2.2.2.2.2, hrightL]
    wr_set cntVal := d.bCount[b]'(by wr_omega)
    have hcnt_get : d.bCount.getD b 0 = cntVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hrem_step := refGraftRemBucketSum_step d.bCount hb_lt
    rw [hcnt_get] at hrem_step
    have hpC_b : pBCount + b < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    sep_step -- cnt := mem[pBCount + b]
    have hcnt1 : cnt = cntVal := hcnt; subst hcnt1
    sep_step -- if 0 < cnt
    · have hcnt_pos : 0 < cntVal := by wr_omega
      wr_set offVal := d.bOff[b]'(by wr_omega)
      have hoff_get : d.bOff.getD b 0 = offVal := List.getD_eq_getElem _ _ (by wr_omega)
      have hslice_b : offVal + cntVal ≤ d.bItems.length := by
        rw [← hoff_get, ← hcnt_get]; exact hsliceOk b hb_lt
      have hpO_b : pBOff + b < 2 ^ ws := by have := hpO_end (by wr_omega); wr_omega
      have hpI_off : pBItems + offVal < 2 ^ ws := by
        have := hpI_end (by wr_omega); wr_omega
      have hpR_n : pBRoots + nNE < 2 ^ ws := by have := hpR_end (by wr_omega); wr_omega
      have hsum_le : ((List.range (b + 1)).map fun j => d.bCount.getD j 0).sum ≤
          ((List.range d.nB).map fun j => d.bCount.getD j 0).sum := hsum_mono hb_lt
      rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, hcnt_get] at hsum_le
      have hnf_next_le : nextFree + (cntVal - 1) ≤ d.localCap := by wr_omega
      wr_set leaves := (d.bItems.drop offVal).take cntVal
      have hleaves_len : leaves.length = cntVal := by
        rw [List.length_take, List.length_drop]; wr_omega
      have hleaves_cap : ∀ x ∈ leaves, x < d.localCap := fun x hx =>
        hitemsLt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      sep_step -- seq_assoc
      sep_step -- off := mem[pBOff + b]
      have hoff1 : off = offVal := hoff; subst hoff1
      sep_step -- seq_assoc
      sep_apply (refGraft_assn_split_slice pBItems hslice_b)
      sep_step from ((⟨d.localCap, nextFree, leaves, parL, leftL, rightL⟩ : LTBuildBalIn))
      sep_apply (refGraft_assn_split_slice pBItems hslice_b).symm
      sep_step -- seq_assoc
      sep_step -- mem[pBRoots + nNE] := r
      sep_step -- seq_assoc
      sep_step -- nNE := nNE + 1
      sep_step -- nextFree := nextFree + (cnt - 1)
      have hinv' : RefGraftBuildBucketsInv d (b + 1) (nNE + 1) (nextFree + (cntVal - 1))
          (bRoots.set nNE (if leaves.length < 2 then leaves.getD 0 0 else nextFree))
          (if leaves.length < 2 then (parL.set (leaves.getD 0 0) d.localCap, leftL, rightL)
           else ltBalStep leaves nextFree leaves.length (parL.set nextFree d.localCap)
             leftL rightL (leaves.length - 1)).1
          (if leaves.length < 2 then (parL.set (leaves.getD 0 0) d.localCap, leftL, rightL)
           else ltBalStep leaves nextFree leaves.length (parL.set nextFree d.localCap)
             leftL rightL (leaves.length - 1)).2.1
          (if leaves.length < 2 then (parL.set (leaves.getD 0 0) d.localCap, leftL, rightL)
           else ltBalStep leaves nextFree leaves.length (parL.set nextFree d.localCap)
             leftL rightL (leaves.length - 1)).2.2 := by
        rw [RefGraftBuildBucketsInv_def]
        refine ⟨by wr_omega, ?_⟩
        dsimp only [refGraftBuildBucketTreesModel]
        rw [← hst_eq, hcnt_get, ite_eq_left_iff.mpr fun h => absurd hcnt_pos h, hoff_get]
        unfold refGraftLtBalRes
        split_ifs <;> rfl
      have hr1 : r = (if leaves.length < 2 then leaves.getD 0 0 else nextFree) := hr; subst hr1
      have hnf1 : nextFree_1 = nextFree + (cntVal - 1) := hnextFree_1; subst hnf1
      sep_step -- b := b + 1
    · have hcnt0 : cntVal = 0 := by wr_omega
      sep_step -- nNE := nNE
      have hinv' : RefGraftBuildBucketsInv d (b + 1) nNE nextFree bRoots parL leftL rightL := by
        rw [RefGraftBuildBucketsInv_def]
        refine ⟨by wr_omega, ?_⟩
        dsimp only [refGraftBuildBucketTreesModel]
        rw [← hst_eq, hcnt_get, ite_eq_right_iff.mpr fun h => by wr_omega]
      sep_step -- b := b + 1
  · rw [RefGraftBuildBucketsInv_def] at hinv
    rcases hinv with ⟨hb_le, hst_eq⟩
    have hb_eq : b = d.nB := by wr_omega
    subst b
    have h1 : nNE = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems d.nB
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).1 :=
      congrArg Prod.fst hst_eq
    have h3 : bRoots = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems d.nB
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).2.2.1 :=
      congrArg (fun p => p.2.2.1) hst_eq
    have h4 : parL = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems d.nB
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).2.2.2.1 :=
      congrArg (fun p => p.2.2.2.1) hst_eq
    have h5 : leftL = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems d.nB
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).2.2.2.2.1 :=
      congrArg (fun p => p.2.2.2.2.1) hst_eq
    have h6 : rightL = (refGraftBuildBucketTreesModel d.localCap d.bCount d.bOff d.bItems d.nB
        (0, d.nextFree0, d.bRoots0, d.locPar0, d.locLeft0, d.locRight0)).2.2.2.2.2 :=
      congrArg (fun p => p.2.2.2.2.2) hst_eq
    subst h1; subst h3; subst h4; subst h5; subst h6
    sep_step -- return nNE
  · rw [refGraftRemBucketSum_zero]; wr_omega
  · rw [RefGraftBuildBucketsInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 2. `refGraftJoinSpineWram` -/

/-- Pure spine-wiring step iterating `t = 0 .. nNE - 1` (`j = nNE - 1 - t`), matching
`refGraftJoinSpine` (`WramRefineGraftLTree.lean`). -/
def refGraftJoinSpineStep (bRoots : List ℕ) (spineBase nNE : ℕ) :
    ℕ → ℕ × List ℕ × List ℕ × List ℕ → ℕ × List ℕ × List ℕ × List ℕ
  | 0, st => st
  | t + 1, st =>
    let (cur, parL, leftL, rightL) := refGraftJoinSpineStep bRoots spineBase nNE t st
    let j := nNE - 2 - t
    let u := spineBase + j
    let lc := bRoots.getD j 0
    (u, (parL.set lc u).set cur u, leftL.set u lc, rightL.set u cur)

lemma refGraftJoinSpineStep_props (bRoots : List ℕ) (spineBase nNE : ℕ)
    (cur0 : ℕ) (par0 left0 right0 : List ℕ) :
    ∀ t, let st := refGraftJoinSpineStep bRoots spineBase nNE t (cur0, par0, left0, right0)
      st.2.1.length = par0.length ∧ st.2.2.1.length = left0.length ∧ st.2.2.2.length = right0.length ∧
      (t = 0 → st.1 = cur0) ∧
      (0 < t → st.1 = spineBase + (nNE - 1 - t)) := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun h => by wr_omega⟩
  | succ t ih =>
    dsimp only at ih ⊢
    dsimp only [refGraftJoinSpineStep]
    refine ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2.1], fun h => by wr_omega, fun _ => ?_⟩
    congr 1; wr_omega

/-- Full pure model of `refGraftJoinSpineWram`. -/
def refGraftJoinSpineModel (nNE spineBase localCap : ℕ)
    (bRoots par0 left0 right0 : List ℕ) : ℕ × List ℕ × List ℕ × List ℕ :=
  if nNE < 2 then
    let r := bRoots.getD 0 0
    (r, par0.set r localCap, left0, right0)
  else
    let st := refGraftJoinSpineStep bRoots spineBase nNE (nNE - 1)
      (bRoots.getD (nNE - 1) 0, par0, left0, right0)
    (spineBase, st.2.1.set spineBase localCap, st.2.2.1, st.2.2.2)

lemma refGraftJoinSpineModel_lengths (nNE spineBase localCap : ℕ)
    (bRoots par0 left0 right0 : List ℕ) :
    let res := refGraftJoinSpineModel nNE spineBase localCap bRoots par0 left0 right0
    res.2.1.length = par0.length ∧ res.2.2.1.length = left0.length ∧ res.2.2.2.length = right0.length := by
  unfold refGraftJoinSpineModel
  split_ifs
  · simp
  · have h := refGraftJoinSpineStep_props bRoots spineBase nNE (bRoots.getD (nNE - 1) 0)
      par0 left0 right0 (nNE - 1)
    dsimp only at h ⊢
    rw [List.length_set, h.1, h.2.1, h.2.2.1]
    exact ⟨rfl, rfl, rfl⟩

/-- Joins `nNE ≥ 1` bucket tree roots `bRoots[0..nNE)` into a right-leaning binary spine using
fresh internal nodes `spineBase .. spineBase + nNE - 2` in `O(nNE + 1)` time. Returns the root. -/
wram_def refGraftJoinSpineWram (nNE, spineBase, localCap, pBRoots, pLocPar, pLocLeft, pLocRight) {
  if nNE < 2 {
    r := mem[pBRoots + 0]
    mem[pLocPar + r] := localCap
    return r
  } else {
    j := nNE - 1
    cur := mem[pBRoots + j]
    while 0 < j {
      j := j - 1
      u := spineBase + j
      lc := mem[pBRoots + j]
      mem[pLocLeft + u] := lc
      mem[pLocRight + u] := cur
      mem[pLocPar + lc] := u
      mem[pLocPar + cur] := u
      cur := u
    }
    mem[pLocPar + spineBase] := localCap
    return spineBase
  }
}

structure RefGraftJoinSpineIn where
  nNE : ℕ
  spineBase : ℕ
  localCap : ℕ
  bRoots : List ℕ
  locPar0 : List ℕ
  locLeft0 : List ℕ
  locRight0 : List ℕ

def refGraftJoinSpineWramSpec (ws : ℕ) : Spec RefGraftJoinSpineIn where
  pre := fun d args =>
    ⨆ (pBRoots : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ),
      ⌜args = [d.nNE, d.spineBase, d.localCap, pBRoots, pLocPar, pLocLeft, pLocRight] ∧
        1 ≤ d.nNE ∧
        d.nNE ≤ d.bRoots.length ∧
        d.locPar0.length = d.localCap ∧
        d.locLeft0.length = d.localCap ∧
        d.locRight0.length = d.localCap ∧
        d.spineBase + (d.nNE - 1) ≤ d.localCap ∧
        (∀ j < d.nNE, d.bRoots.getD j 0 < d.localCap) ∧
        d.localCap + d.nNE + 32 < 2 ^ ws⌝ *
      Assn.list pBRoots d.bRoots *
      Assn.list pLocPar d.locPar0 * Assn.list pLocLeft d.locLeft0 * Assn.list pLocRight d.locRight0
  post := fun d args o =>
    ⨆ (pBRoots : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ),
      let res := refGraftJoinSpineModel d.nNE d.spineBase d.localCap d.bRoots
        d.locPar0 d.locLeft0 d.locRight0
      ⌜args = [d.nNE, d.spineBase, d.localCap, pBRoots, pLocPar, pLocLeft, pLocRight] ∧
        o = res.1⌝ *
      Assn.list pBRoots d.bRoots *
      Assn.list pLocPar res.2.1 * Assn.list pLocLeft res.2.2.1 * Assn.list pLocRight res.2.2.2

private irreducible_def RefGraftJoinSpineInv (d : RefGraftJoinSpineIn)
    (j cur : ℕ) (parL leftL rightL : List ℕ) : Prop :=
  j ≤ d.nNE - 1 ∧
  (cur, parL, leftL, rightL) =
    refGraftJoinSpineStep d.bRoots d.spineBase d.nNE (d.nNE - 1 - j)
      (d.bRoots.getD (d.nNE - 1) 0, d.locPar0, d.locLeft0, d.locRight0)

set_option maxHeartbeats 600000 in
theorem refGraftJoinSpineWram_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftJoinSpineWram) :
    Meets ws prog f ((refGraftJoinSpineWramSpec ws).withCost fun d _ => 80 * d.nNE + 45) := by
  sep_enter d with hn1 hbrL hparL hleftL hrightL hbase hrootsLt hws
  sep_words
  have hpR_end : pBRoots + d.bRoots.length ≤ 2 ^ ws := hwords (List.ne_nil_of_length_pos (by wr_omega))
  have hcap_pos : 0 < d.localCap := by
    have := hrootsLt 0 (by wr_omega); wr_omega
  have hpP_end : pLocPar + d.locPar0.length ≤ 2 ^ ws := hwords_2 (List.ne_nil_of_length_pos (by wr_omega))
  have hpL_end : pLocLeft + d.locLeft0.length ≤ 2 ^ ws := hwords_3 (List.ne_nil_of_length_pos (by wr_omega))
  have hpRi_end : pLocRight + d.locRight0.length ≤ 2 ^ ws := hwords_4 (List.ne_nil_of_length_pos (by wr_omega))
  sep_step -- if nNE < 2
  · have hlt2 : d.nNE < 2 := by wr_omega
    have hr0_lt : d.bRoots[0]'(by wr_omega) < d.localCap := by
      have := hrootsLt 0 (by wr_omega); rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hpR0 : pBRoots + 0 < 2 ^ ws := by wr_omega
    have hpP_r0 : pLocPar + d.bRoots[0]'(by wr_omega) < 2 ^ ws := by wr_omega
    sep_step -- r := mem[pBRoots + 0]
    sep_step -- mem[pLocPar + r] := localCap
    have hmod_eq : refGraftJoinSpineModel d.nNE d.spineBase d.localCap d.bRoots
        d.locPar0 d.locLeft0 d.locRight0 =
        (d.bRoots[0]'(by wr_omega), d.locPar0.set (d.bRoots[0]'(by wr_omega)) d.localCap,
         d.locLeft0, d.locRight0) := by
      unfold refGraftJoinSpineModel
      rw [ite_eq_left_iff.mpr fun h => absurd hlt2 h, List.getD_eq_getElem _ _ (by wr_omega)]
    rw [hmod_eq]
    sep_step -- return r
  · have hge2 : 2 ≤ d.nNE := by wr_omega
    have hnot2 : ¬ d.nNE < 2 := by wr_omega
    have hpR_last : pBRoots + (d.nNE - 1) < 2 ^ ws := by wr_omega
    have hlast_get : d.bRoots.getD (d.nNE - 1) 0 = d.bRoots[d.nNE - 1]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    sep_step -- j := nNE - 1
    sep_step -- cur := mem[pBRoots + j]
    sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ =>
      (⟨[d.nNE, d.spineBase, d.localCap, pBRoots, pLocPar, pLocLeft, pLocRight,
         0, st.1, st.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
        RefGraftJoinSpineInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1,
        80 * st.1 + 25,
        [Assn.list pBRoots d.bRoots, Assn.list pLocPar st.2.2.1,
         Assn.list pLocLeft st.2.2.2.1, Assn.list pLocRight st.2.2.2.2.1]⟩ : SInv))
      (fun st => st.1)
      from (d.nNE - 1, d.bRoots[d.nNE - 1]'(by wr_omega), d.locPar0, d.locLeft0, d.locRight0, 0, 0)
      with ⟨j, cur, parL, leftL, rightL, u0, lc0⟩
    · rw [RefGraftJoinSpineInv_def] at hinv
      rcases hinv with ⟨hj_le, hst_eq⟩
      have hj_pos : 0 < j := by wr_omega
      wr_set t := d.nNE - 1 - j
      have hP := refGraftJoinSpineStep_props d.bRoots d.spineBase d.nNE
        (d.bRoots.getD (d.nNE - 1) 0) d.locPar0 d.locLeft0 d.locRight0 t
      dsimp only at hP
      have hcur_eq : cur = (refGraftJoinSpineStep d.bRoots d.spineBase d.nNE t
          (d.bRoots.getD (d.nNE - 1) 0, d.locPar0, d.locLeft0, d.locRight0)).1 :=
        congrArg Prod.fst hst_eq
      have hpar_len : parL.length = d.localCap := by
        have h1 : parL = (refGraftJoinSpineStep d.bRoots d.spineBase d.nNE t
            (d.bRoots.getD (d.nNE - 1) 0, d.locPar0, d.locLeft0, d.locRight0)).2.1 :=
          congrArg (fun p => p.2.1) hst_eq
        rw [h1, hP.1, hparL]
      have hleft_len : leftL.length = d.localCap := by
        have h1 : leftL = (refGraftJoinSpineStep d.bRoots d.spineBase d.nNE t
            (d.bRoots.getD (d.nNE - 1) 0, d.locPar0, d.locLeft0, d.locRight0)).2.2.1 :=
          congrArg (fun p => p.2.2.1) hst_eq
        rw [h1, hP.2.1, hleftL]
      have hright_len : rightL.length = d.localCap := by
        have h1 : rightL = (refGraftJoinSpineStep d.bRoots d.spineBase d.nNE t
            (d.bRoots.getD (d.nNE - 1) 0, d.locPar0, d.locLeft0, d.locRight0)).2.2.2 :=
          congrArg (fun p => p.2.2.2) hst_eq
        rw [h1, hP.2.2.1, hrightL]
      have hcur_lt : cur < d.localCap := by
        by_cases ht0 : t = 0
        · rw [hcur_eq, hP.2.2.2.1 ht0]; exact hrootsLt (d.nNE - 1) (by wr_omega)
        · rw [hcur_eq, hP.2.2.2.2 (by wr_omega)]; wr_omega
      wr_set j' := j - 1
      wr_set uVal := d.spineBase + j'
      have hu_lt : uVal < d.localCap := by wr_omega
      wr_set lcVal := d.bRoots[j']'(by wr_omega)
      have hlc_get : d.bRoots.getD j' 0 = lcVal := List.getD_eq_getElem _ _ (by wr_omega)
      have hlc_lt : lcVal < d.localCap := by rw [← hlc_get]; exact hrootsLt j' (by wr_omega)
      have hpR_j' : pBRoots + j' < 2 ^ ws := by wr_omega
      have hpL_u : pLocLeft + uVal < 2 ^ ws := by wr_omega
      have hpRi_u : pLocRight + uVal < 2 ^ ws := by wr_omega
      have hpP_lc : pLocPar + lcVal < 2 ^ ws := by wr_omega
      have hpP_cur : pLocPar + cur < 2 ^ ws := by wr_omega
      sep_step -- j := j - 1
      sep_step -- u := spineBase + j
      have hu1 : u = uVal := hu; subst hu1
      sep_step -- lc := mem[pBRoots + j]
      have hlc1 : lc = lcVal := hlc; subst hlc1
      sep_step -- mem[pLocLeft + u] := lc
      sep_step -- mem[pLocRight + u] := cur
      sep_step -- mem[pLocPar + lc] := u
      sep_step -- mem[pLocPar + cur] := u
      have hinv' : RefGraftJoinSpineInv d j' uVal
          ((parL.set lcVal uVal).set cur uVal) (leftL.set uVal lcVal) (rightL.set uVal cur) := by
        rw [RefGraftJoinSpineInv_def]
        refine ⟨by wr_omega, ?_⟩
        have hstep_idx : d.nNE - 1 - j' = t + 1 := by wr_omega
        have hj'_eq : d.nNE - 2 - t = j' := by wr_omega
        rw [hstep_idx]
        dsimp only [refGraftJoinSpineStep]
        rw [← hst_eq, hj'_eq, hlc_get]
      sep_step -- cur := u
    · rw [RefGraftJoinSpineInv_def] at hinv
      rcases hinv with ⟨hj_le, hst_eq⟩
      have hj0 : j = 0 := by wr_omega
      subst j
      have hP := refGraftJoinSpineStep_props d.bRoots d.spineBase d.nNE
        (d.bRoots.getD (d.nNE - 1) 0) d.locPar0 d.locLeft0 d.locRight0 (d.nNE - 1)
      dsimp only at hP
      have hpar_len : parL.length = d.localCap := by
        have h1 : parL = (refGraftJoinSpineStep d.bRoots d.spineBase d.nNE (d.nNE - 1)
            (d.bRoots.getD (d.nNE - 1) 0, d.locPar0, d.locLeft0, d.locRight0)).2.1 :=
          congrArg (fun p => p.2.1) hst_eq
        rw [h1, hP.1, hparL]
      have hsp_lt : d.spineBase < d.localCap := by wr_omega
      have hpP_sp : pLocPar + d.spineBase < 2 ^ ws := by wr_omega
      sep_step -- mem[pLocPar + spineBase] := localCap
      have hmod_eq : refGraftJoinSpineModel d.nNE d.spineBase d.localCap d.bRoots
          d.locPar0 d.locLeft0 d.locRight0 =
          (d.spineBase, parL.set d.spineBase d.localCap, leftL, rightL) := by
        unfold refGraftJoinSpineModel
        rw [ite_eq_right_iff.mpr fun h => absurd h hnot2]
        have h1 : parL = (refGraftJoinSpineStep d.bRoots d.spineBase d.nNE (d.nNE - 1)
            (d.bRoots.getD (d.nNE - 1) 0, d.locPar0, d.locLeft0, d.locRight0)).2.1 :=
          congrArg (fun p => p.2.1) hst_eq
        have h2 : leftL = (refGraftJoinSpineStep d.bRoots d.spineBase d.nNE (d.nNE - 1)
            (d.bRoots.getD (d.nNE - 1) 0, d.locPar0, d.locLeft0, d.locRight0)).2.2.1 :=
          congrArg (fun p => p.2.2.1) hst_eq
        have h3 : rightL = (refGraftJoinSpineStep d.bRoots d.spineBase d.nNE (d.nNE - 1)
            (d.bRoots.getD (d.nNE - 1) 0, d.locPar0, d.locLeft0, d.locRight0)).2.2.2 :=
          congrArg (fun p => p.2.2.2) hst_eq
        rw [h1, h2, h3]
      rw [hmod_eq]
      sep_step -- return spineBase
    · rw [RefGraftJoinSpineInv_def]
      refine ⟨le_rfl, ?_⟩
      simp only [Nat.sub_self, refGraftJoinSpineStep, hlast_get]

/-! ### 3. Bucketing one leaf (`refGraftBucketOneLeafModel`) -/

/-- Pure bucketing result for one leaf `ℓ` with linked list `(head, k)`:
returns `(Ck, Q, bCount, bOff, bCur, bItems)`. -/
def refGraftBucketOneLeafModel (head k : ℕ)
    (leafNext unitWeight unitRoot bCount0 bOff0 bCur0 bItems0 : List ℕ) :
    ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  let Q := ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum
  let Ck := LTree.ceilLog2 k
  let bcZ := List.replicate (Ck + 1) 0 ++ bCount0.drop (Ck + 1)
  let bc := (refGraftBucketCountModel k Q leafNext unitWeight head bcZ k).2
  let (_, bo, bcurInit) := refGraftBucketPrefixModel bc (Ck + 1) (0, bOff0, bCur0)
  let (_, bcurFin, bItems) :=
    refGraftBucketScatterModel k Q leafNext unitWeight unitRoot head bcurInit bItems0 k
  (Ck, Q, bc, bo, bcurFin, bItems)

/-- Helper: sum of bucket counts `0 .. Ck` equals `k`. -/
lemma refGraftBucketCounts_sum_eq {k Q : ℕ} {leafNext unitWeight bCount0 : List ℕ} {head : ℕ}
    (hbcL : LTree.ceilLog2 k + 1 ≤ bCount0.length)
    (hbc0 : ∀ b ≤ LTree.ceilLog2 k, bCount0.getD b 0 = 0) :
    let bc := (refGraftBucketCountModel k Q leafNext unitWeight head bCount0 k).2
    ((List.range (LTree.ceilLog2 k + 1)).map fun j => bc.getD j 0).sum = k := by
  intro bc
  wr_set xs := refGraftWalkLeaf leafNext head k
  have hlen : xs.length = k := refGraftWalkLeaf_length leafNext head k
  have hspec := refGraftBucketCountModel_spec k Q leafNext unitWeight bCount0 head hbcL hbc0 k le_rfl
  have hcongr : (List.range (LTree.ceilLog2 k + 1)).map (fun j => bc.getD j 0) =
      (List.range (LTree.ceilLog2 k + 1)).map
        (fun j => (xs.filter fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = j)).length) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact hspec j (by wr_omega)
  rw [hcongr]
  have hpart : ∀ (l : List ℕ),
      ((List.range (LTree.ceilLog2 k + 1)).map
        fun j => (l.filter fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = j)).length).sum =
      l.length := by
    intro l
    induction l with
    | nil =>
      simp only [List.filter_nil, List.length_nil]
      rw [List.sum_eq_zero_iff]
      intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    | cons a rest ih =>
      simp only [List.length_cons]
      rw [← ih]
      wr_set b0 := refGraftCappedBucket k Q (unitWeight.getD a 0)
      have hb0 : b0 ≤ LTree.ceilLog2 k := refGraftCappedBucket_le k Q _
      have hmem : b0 ∈ List.range (LTree.ceilLog2 k + 1) := List.mem_range.mpr (by wr_omega)
      have hnd : (List.range (LTree.ceilLog2 k + 1)).Nodup := List.nodup_range
      generalize List.range (LTree.ceilLog2 k + 1) = L at hmem hnd
      induction L with
      | nil => cases hmem
      | cons j js ihj =>
        obtain ⟨hj_not, hjs_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | hjs
        · have h1 : ((a :: rest).filter fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b0)).length =
              (rest.filter fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b0)).length + 1 := by
            rw [List.filter_cons, decide_eq_true rfl]; simp
          have h2 : js.map (fun j => ((a :: rest).filter fun cid =>
                decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = j)).length) =
              js.map (fun j => (rest.filter fun cid =>
                decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = j)).length) := by
            apply List.map_congr_left
            intro j' hj'
            have hne : b0 ≠ j' := fun h => hj_not (h ▸ hj')
            rw [List.filter_cons, decide_eq_false hne]; rfl
          rw [h1, h2]; wr_omega
        · have hne : b0 ≠ j := fun h => hj_not (h ▸ hjs)
          have h1 : ((a :: rest).filter fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = j)).length =
              (rest.filter fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = j)).length := by
            rw [List.filter_cons, decide_eq_false hne]; rfl
          rw [h1, ihj hjs hjs_nd]; wr_omega
  rw [hpart xs, hlen]

/-- Helper: `refGraftBucketOneLeafModel` produces valid bucket counts, offsets, and contiguous
slices of `bItems` matching `refGraftWeightedLTree`'s bucket partition `G`. -/
lemma refGraftBucketOneLeafModel_props {head k localCap : ℕ}
    {leafNext unitWeight unitRoot bCount0 bOff0 bCur0 bItems0 : List ℕ}
    (_hk1 : 1 ≤ k)
    (hbcL : LTree.ceilLog2 k + 1 ≤ bCount0.length)
    (hboL : LTree.ceilLog2 k + 1 ≤ bOff0.length)
    (hbuL : LTree.ceilLog2 k + 1 ≤ bCur0.length)
    (hbiL : k ≤ bItems0.length)
    (hroots_lt : ∀ cid ∈ refGraftWalkLeaf leafNext head k, unitRoot.getD cid 0 < localCap) :
    let res := refGraftBucketOneLeafModel head k leafNext unitWeight unitRoot
      bCount0 bOff0 bCur0 bItems0
    let Ck := res.1
    let Q := res.2.1
    let bc := res.2.2.1
    let bo := res.2.2.2.1
    let bcur := res.2.2.2.2.1
    let bItems := res.2.2.2.2.2
    Ck = LTree.ceilLog2 k ∧
    bc.length = bCount0.length ∧
    bo.length = bOff0.length ∧
    bcur.length = bCur0.length ∧
    bItems.length = bItems0.length ∧
    ((List.range (Ck + 1)).map fun j => bc.getD j 0).sum = k ∧
    (∀ b ≤ Ck,
      let Gb := (refGraftWalkLeaf leafNext head k).filter
        fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b)
      bc.getD b 0 = Gb.length ∧
      bo.getD b 0 + bc.getD b 0 ≤ k ∧
      (bItems.drop (bo.getD b 0)).take (bc.getD b 0) = Gb.map (fun cid => unitRoot.getD cid 0)) ∧
    (∀ b ≤ Ck, ∀ x ∈ (bItems.drop (bo.getD b 0)).take (bc.getD b 0), x < localCap) := by
  dsimp only [refGraftBucketOneLeafModel]
  wr_set Q := ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum
  wr_set Ck := LTree.ceilLog2 k
  wr_set bcZ := List.replicate (Ck + 1) 0 ++ bCount0.drop (Ck + 1)
  have hbcZL : bcZ.length = bCount0.length := by
    simp only [bcZ, List.length_append, List.length_replicate, List.length_drop]; wr_omega
  have hbcZ0 : ∀ b ≤ Ck, bcZ.getD b 0 = 0 := fun b hb => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    dsimp only [bcZ]
    rw [List.getElem_append_left (by rw [List.length_replicate]; wr_omega), List.getElem_replicate]
  wr_set bc := (refGraftBucketCountModel k Q leafNext unitWeight head bcZ k).2
  have hbc_len : bc.length = bCount0.length := by
    rw [refGraftBucketCountModel_length, hbcZL]
  have hbc_spec := refGraftBucketCountModel_spec k Q leafNext unitWeight bcZ head
    (by wr_omega) hbcZ0 k le_rfl
  have hbc_sum : ((List.range (Ck + 1)).map fun j => bc.getD j 0).sum = k :=
    refGraftBucketCounts_sum_eq (by wr_omega) hbcZ0
  have hprefL := refGraftBucketPrefixModel_lengths bc bOff0 bCur0 (Ck + 1)
  have hprefGet := refGraftBucketPrefixModel_get (bCount := bc) (bOff0 := bOff0) (bCur0 := bCur0)
    hboL hbuL (Ck + 1) le_rfl
  wr_set bo := (refGraftBucketPrefixModel bc (Ck + 1) (0, bOff0, bCur0)).2.1
  wr_set bcurInit := (refGraftBucketPrefixModel bc (Ck + 1) (0, bOff0, bCur0)).2.2
  have hrange_split : ∀ {a b : ℕ}, a ≤ b →
      ((List.range a).map fun j => bc.getD j 0).sum +
        ((List.range (b - a)).map fun j => bc.getD (a + j) 0).sum =
      ((List.range b).map fun j => bc.getD j 0).sum := by
    intro a b hab
    have h1 : List.range b = List.range a ++ (List.range (b - a)).map (a + ·) := by
      induction b with
      | zero => have ha0 : a = 0 := (by wr_omega); subst ha0; simp
      | succ b ih =>
        by_cases h : a = b + 1
        · subst h; simp
        · have hab' : a ≤ b := by wr_omega
          have hsub : b + 1 - a = (b - a) + 1 := by wr_omega
          rw [List.range_succ, ih hab', hsub, List.range_succ, List.map_append,
            List.map_singleton, List.append_assoc]
          congr 2; congr 1; wr_omega
    conv_rhs => rw [h1, List.map_append, List.sum_append, List.map_map]
    rfl
  have hdisj : ∀ b ≤ Ck,
      let cntB := ((refGraftWalkLeaf leafNext head k).filter
        fun cid => decide (refGraftCappedBucket k Q (unitWeight.getD cid 0) = b)).length
      bo.getD b 0 + cntB ≤ k ∧
      ∀ b' ≤ Ck, b < b' → bo.getD b 0 + cntB ≤ bo.getD b' 0 := by
    intro b hb
    have hbo_b := (hprefGet b (by wr_omega)).1
    have hcnt_b := hbc_spec b hb
    have hsum_b1 : ((List.range b).map fun j => bc.getD j 0).sum + bc.getD b 0 =
        ((List.range (b + 1)).map fun j => bc.getD j 0).sum := by
      rw [List.range_succ, List.map_append, List.sum_append]; simp
    refine ⟨?_, fun b' hb' hlt => ?_⟩
    · have h1 := hrange_split (show b + 1 ≤ Ck + 1 by wr_omega)
      rw [hbo_b, ← hcnt_b, hsum_b1]; wr_omega
    · have hbo_b' := (hprefGet b' (by wr_omega)).1
      have h1 := hrange_split (show b + 1 ≤ b' by wr_omega)
      rw [hbo_b, hbo_b', ← hcnt_b, hsum_b1]; wr_omega
  have hbcur_eq : ∀ b ≤ Ck, bcurInit.getD b 0 = bo.getD b 0 := fun b hb => by
    rw [(hprefGet b (by wr_omega)).1, (hprefGet b (by wr_omega)).2]
  have hscL := refGraftBucketScatterModel_lengths k Q leafNext unitWeight unitRoot head bcurInit bItems0 k
  have hscSpec := refGraftBucketScatterModel_spec k Q leafNext unitWeight unitRoot bo bcurInit bItems0 head
    (by rw [hprefL.2]; exact hbuL) hbiL hbcur_eq hdisj k le_rfl
  dsimp only at hscL hscSpec
  refine ⟨rfl, hbc_len, hprefL.1, by rw [hscL.1, hprefL.2], hscL.2, hbc_sum, ?_, ?_⟩
  · intro b hb
    have h1 := hbc_spec b hb
    have h2 := (hdisj b hb).1
    have h3 := (hscSpec b hb).2
    exact ⟨h1, by rw [h1]; exact h2, by rw [h1]; exact h3⟩
  · intro b hb x hx
    have h1 := hbc_spec b hb
    have h3 := (hscSpec b hb).2
    rw [h1, h3, List.mem_map] at hx
    obtain ⟨cid, hcid, rfl⟩ := hx
    exact hroots_lt cid (List.mem_of_mem_filter hcid)

/-! ### 4. Building the tree of one leaf (`refGraftBuildOneLeafModel`) -/

/-- Bundled read-only leaf-graph arrays for building the tree of a leaf. -/
irreducible_def RefGraftLeafROAssn
    (pLeafNext pUnitWeight pUnitRoot pLogTbl : ℕ)
    (leafNext unitWeight unitRoot logTbl : List ℕ) : Assn :=
  Assn.list pLeafNext leafNext * Assn.list pUnitWeight unitWeight *
  Assn.list pUnitRoot unitRoot * Assn.list pLogTbl logTbl

/-- Bundled bucketing scratch arrays for building the tree of a leaf. -/
irreducible_def RefGraftBucketScrAssn
    (pBCount pBOff pBCur pBItems pBRoots : ℕ)
    (bCount bOff bCur bItems bRoots : List ℕ) : Assn :=
  Assn.list pBCount bCount * Assn.list pBOff bOff * Assn.list pBCur bCur *
  Assn.list pBItems bItems * Assn.list pBRoots bRoots

/-- Bundled local tree + bag arrays for building the tree of a leaf. -/
irreducible_def RefGraftLocTreeBagAssn
    (pLocPar pLocLeft pLocRight pLocBL pLocBag : ℕ)
    (locPar locLeft locRight locBL locBag : List ℕ) : Assn :=
  Assn.list pLocPar locPar * Assn.list pLocLeft locLeft * Assn.list pLocRight locRight *
  Assn.list pLocBL locBL * Assn.list pLocBag locBag

/-- Pure state of the mutable scratch + local tree/bag arrays threaded across leaves. -/
structure RefGraftLeafBuildState where
  nextFree : ℕ
  bCount : List ℕ
  bOff : List ℕ
  bCur : List ℕ
  bItems : List ℕ
  bRoots : List ℕ
  locPar : List ℕ
  locLeft : List ℕ
  locRight : List ℕ
  locBL : List ℕ
  locBag : List ℕ

/-- Pure model of building the capped-bucket weighted tree of one leaf `ell` with `k ≥ 1` units. -/
def refGraftBuildOneLeafModel (ell head k B localCap : ℕ)
    (leafNext unitWeight unitRoot : List ℕ)
    (st : RefGraftLeafBuildState) : RefGraftLeafBuildState :=
  let (Ck, _, bc, bo, bcur, bItems) :=
    refGraftBucketOneLeafModel head k leafNext unitWeight unitRoot
      st.bCount st.bOff st.bCur st.bItems
  let (nNE, _, bRoots', par1, left1, right1) :=
    refGraftBuildBucketTreesModel localCap bc bo bItems (Ck + 1)
      (0, st.nextFree, st.bRoots, st.locPar, st.locLeft, st.locRight)
  let spineBase := st.nextFree + (k - nNE)
  let (root, par2, left2, right2) :=
    refGraftJoinSpineModel nNE spineBase localCap bRoots' par1 left1 right1
  let (locBL', locBag') :=
    if 1 < k then
      let bl := st.locBL.getD ell 0
      let srcRow := flatRow st.locBag B ell
      let dstBlk := (st.locBag.drop (st.nextFree * B)).take ((k - 1) * B)
      let (bl', blk') := refGraftFillBagsModel bl st.nextFree B srcRow (k - 1) (st.locBL, dstBlk)
      (bl', refGraftReplaceBagBlock st.locBag B st.nextFree (k - 1) blk')
    else
      (st.locBL, st.locBag)
  let par3 := par2.set root ell
  let left3 := if left2.getD ell localCap = localCap then left2.set ell root else left2
  let right3 := if left2.getD ell localCap = localCap then right2 else right2.set ell root
  { nextFree := st.nextFree + (k - 1)
    bCount := bc
    bOff := bo
    bCur := bcur
    bItems := bItems
    bRoots := bRoots'
    locPar := par3
    locLeft := left3
    locRight := right3
    locBL := locBL'
    locBag := locBag' }

lemma refGraftBuildOneLeafModel_lengths {ell head k B localCap : ℕ}
    {leafNext unitWeight unitRoot : List ℕ} {st : RefGraftLeafBuildState}
    (_hk1 : 1 ≤ k)
    (hbcL : LTree.ceilLog2 k + 1 ≤ st.bCount.length)
    (_hboL : LTree.ceilLog2 k + 1 ≤ st.bOff.length)
    (_hbuL : LTree.ceilLog2 k + 1 ≤ st.bCur.length)
    (_hbiL : k ≤ st.bItems.length)
    (hbl_ell : st.locBL.getD ell 0 ≤ B)
    (hbagL : st.locBag.length = localCap * B)
    (hell_lt : ell < st.nextFree)
    (hcap : st.nextFree + (k - 1) ≤ localCap) :
    let st' := refGraftBuildOneLeafModel ell head k B localCap leafNext unitWeight unitRoot st
    st'.nextFree = st.nextFree + (k - 1) ∧
    st'.bCount.length = st.bCount.length ∧
    st'.bOff.length = st.bOff.length ∧
    st'.bCur.length = st.bCur.length ∧
    st'.bItems.length = st.bItems.length ∧
    st'.bRoots.length = st.bRoots.length ∧
    st'.locPar.length = st.locPar.length ∧
    st'.locLeft.length = st.locLeft.length ∧
    st'.locRight.length = st.locRight.length ∧
    st'.locBL.length = st.locBL.length ∧
    st'.locBag.length = localCap * B := by
  intro st'
  obtain ⟨bktR, hbkt⟩ : ∃ v, v = refGraftBucketOneLeafModel head k leafNext unitWeight unitRoot
      st.bCount st.bOff st.bCur st.bItems := ⟨_, rfl⟩
  obtain ⟨btR, hbt⟩ : ∃ v, v = refGraftBuildBucketTreesModel localCap bktR.2.2.1 bktR.2.2.2.1
      bktR.2.2.2.2.2 (bktR.1 + 1) (0, st.nextFree, st.bRoots, st.locPar, st.locLeft, st.locRight) := ⟨_, rfl⟩
  obtain ⟨spR, hsp⟩ : ∃ v, v = refGraftJoinSpineModel btR.1 (st.nextFree + (k - btR.1)) localCap
      btR.2.2.1 btR.2.2.2.1 btR.2.2.2.2.1 btR.2.2.2.2.2 := ⟨_, rfl⟩
  have hBktLen : bktR.2.2.1.length = st.bCount.length ∧ bktR.2.2.2.1.length = st.bOff.length ∧
      bktR.2.2.2.2.1.length = st.bCur.length ∧ bktR.2.2.2.2.2.length = st.bItems.length := by
    rw [hbkt]; dsimp only [refGraftBucketOneLeafModel]
    have hbcZL : (List.replicate (LTree.ceilLog2 k + 1) 0 ++ st.bCount.drop (LTree.ceilLog2 k + 1)).length =
        st.bCount.length := by
      simp only [List.length_append, List.length_replicate, List.length_drop]; wr_omega
    have hprefL := refGraftBucketPrefixModel_lengths
      (refGraftBucketCountModel k ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum
        leafNext unitWeight head (List.replicate (LTree.ceilLog2 k + 1) 0 ++ st.bCount.drop (LTree.ceilLog2 k + 1)) k).2
      st.bOff st.bCur (LTree.ceilLog2 k + 1)
    have hscL := refGraftBucketScatterModel_lengths k
      ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum
      leafNext unitWeight unitRoot head
      (refGraftBucketPrefixModel
        (refGraftBucketCountModel k ((refGraftWalkLeaf leafNext head k).map fun cid => unitWeight.getD cid 0).sum
          leafNext unitWeight head (List.replicate (LTree.ceilLog2 k + 1) 0 ++ st.bCount.drop (LTree.ceilLog2 k + 1)) k).2
        (LTree.ceilLog2 k + 1) (0, st.bOff, st.bCur)).2.2 st.bItems k
    dsimp only at hprefL hscL
    exact ⟨by rw [refGraftBucketCountModel_length, hbcZL], hprefL.1, by rw [hscL.1, hprefL.2], hscL.2⟩
  have hL1 := refGraftBuildBucketTreesModel_props localCap bktR.2.2.1 bktR.2.2.2.1 bktR.2.2.2.2.2
    st.nextFree st.bRoots st.locPar st.locLeft st.locRight (bktR.1 + 1)
  dsimp only at hL1; rw [← hbt] at hL1
  have hL2 := refGraftJoinSpineModel_lengths btR.1 (st.nextFree + (k - btR.1)) localCap
    btR.2.2.1 btR.2.2.2.1 btR.2.2.2.2.1 btR.2.2.2.2.2
  dsimp only at hL2; rw [← hsp] at hL2
  have hst'_eq : st'.nextFree = st.nextFree + (k - 1) ∧
      st'.bCount = bktR.2.2.1 ∧ st'.bOff = bktR.2.2.2.1 ∧
      st'.bCur = bktR.2.2.2.2.1 ∧ st'.bItems = bktR.2.2.2.2.2 ∧
      st'.bRoots = btR.2.2.1 ∧ st'.locPar = spR.2.1.set spR.1 ell ∧
      st'.locLeft = (if spR.2.2.1.getD ell localCap = localCap then spR.2.2.1.set ell spR.1 else spR.2.2.1) ∧
      st'.locRight = (if spR.2.2.1.getD ell localCap = localCap then spR.2.2.2 else spR.2.2.2.set ell spR.1) ∧
      st'.locBL = (if 1 < k then (refGraftFillBagsModel (st.locBL.getD ell 0) st.nextFree B
        (flatRow st.locBag B ell) (k - 1)
        (st.locBL, (st.locBag.drop (st.nextFree * B)).take ((k - 1) * B))).1 else st.locBL) ∧
      st'.locBag = (if 1 < k then refGraftReplaceBagBlock st.locBag B st.nextFree (k - 1)
        (refGraftFillBagsModel (st.locBL.getD ell 0) st.nextFree B
          (flatRow st.locBag B ell) (k - 1)
          (st.locBL, (st.locBag.drop (st.nextFree * B)).take ((k - 1) * B))).2 else st.locBag) := by
    subst hsp hbt hbkt
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only [st', refGraftBuildOneLeafModel]; split_ifs <;> rfl
    · dsimp only [st', refGraftBuildOneLeafModel]; split_ifs <;> rfl
  rw [hst'_eq.1, hst'_eq.2.1, hst'_eq.2.2.1, hst'_eq.2.2.2.1, hst'_eq.2.2.2.2.1,
    hst'_eq.2.2.2.2.2.1, hst'_eq.2.2.2.2.2.2.1, hst'_eq.2.2.2.2.2.2.2.1,
    hst'_eq.2.2.2.2.2.2.2.2.1, hst'_eq.2.2.2.2.2.2.2.2.2.1, hst'_eq.2.2.2.2.2.2.2.2.2.2]
  refine ⟨rfl, hBktLen.1, hBktLen.2.1, hBktLen.2.2.1, hBktLen.2.2.2, hL1.2.2.2.1,
    by rw [List.length_set, hL2.1, hL1.2.2.2.2.1], ?_, ?_, ?_, ?_⟩
  · split_ifs
    · rw [List.length_set, hL2.2.1, hL1.2.2.2.2.2.1]
    · rw [hL2.2.1, hL1.2.2.2.2.2.1]
  · split_ifs
    · rw [hL2.2.2, hL1.2.2.2.2.2.2]
    · rw [List.length_set, hL2.2.2, hL1.2.2.2.2.2.2]
  · split_ifs with h1k
    · exact refGraftFillBagsModel_bl_length ..
    · rfl
  · split_ifs with h1k
    · have hsrcL : (flatRow st.locBag B ell).length = B := flatRow_length hbagL (by wr_omega)
      have hdstL : ((st.locBag.drop (st.nextFree * B)).take ((k - 1) * B)).length = (k - 1) * B := by
        rw [List.length_take, List.length_drop, hbagL]
        have h1 : (st.nextFree + (k - 1)) * B ≤ localCap * B := Nat.mul_le_mul_right B hcap
        have h2 : (st.nextFree + (k - 1)) * B = st.nextFree * B + (k - 1) * B := Nat.add_mul ..
        wr_omega
      have hfL := refGraftFillBagsModel_lengths (st.locBL.getD ell 0) st.nextFree (k - 1) B
        (flatRow st.locBag B ell) st.locBL ((st.locBag.drop (st.nextFree * B)).take ((k - 1) * B))
        hbl_ell hsrcL hdstL (k - 1) le_rfl
      exact refGraftReplaceBagBlock_length hbagL hcap hfL.2
    · exact hbagL

/-! ### 5. The number of units over all leaves (`refGraftLeafCountSum`) -/

/-- Pure sum of `leafCount[ell]` over `ell < n`. -/
def refGraftLeafCountSum (leafCount : List ℕ) (n : ℕ) : ℕ :=
  ((List.range n).map fun j => leafCount.getD j 0).sum

end

end MinorDecomp.Dyn
