module

public import MinorDecomp.Dyn.WramRefineDFS2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Lazy Top-Down Profile Computation & Blockage DFS Driver (`WramRefineDFS3`)

Completes Step 2 of Lemma 4.23 (`[Dyn2023, §4.4 & App. A.3, Claims A.8 & A.10]`):
* `refProfInitParent`: copies `edges[y]` into `pProfFlat[y]` and ORs parent `profile(parent y)`
  restricted to `adh(y)`.
* `refProfChildrenFw`: ORs left/right child local torsos (`refOrChildTorso`), zeroes the diagonal
  (`refZeroDiag`), extracts `X ∩ bag(y)` (`cqFilterInX`), and runs `clFwAll` to produce exact
  `profile(y)` (`ProfRowValid`).
* `refComputeNodeProf`: composes `refProfInitParent` and `refProfChildrenFw` in
  `O(clMaxStates c ell * (M * B + 1) + B³ + 1)` time.
* `refLazyDfsStep` & `refLazyProfileDFS`: lazy top-down blockage DFS updating `pProfFlat` only on
  visited nodes in `O(maxSteps * (clMaxStates c ell * (M * B + 1) + B³ + 1) + 1)` time.
* Composed deterministic module `refineDfsMod` (`refineDfsMod_noRand`,
  `refineDfsMod_meetsO`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Pure Claim A.10 Composition Lemmas -/

section RefDfs3Math

/-- Dense prefix of `encodeClAdj B (bagFinGraph (AT.bag y) (AT.edges y))` equals `encodeBoolMat`
of `AT.edges y`. -/
lemma densePrefixMat_bagEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {B : ℕ} (y : V) (hB : (AT.bag y).card ≤ B) :
    let bs := (AT.bag y).sort (· ≤ ·)
    densePrefixMat (encodeClAdj B (bagFinGraph (AT.bag y) (AT.edges y))) B (AT.bag y).card =
      encodeBoolMat (AT.bag y).card (fun i j =>
        decide (i < bs.length ∧ j < bs.length ∧ s(bs.getD i 0, bs.getD j 0) ∈ AT.edges y)) := by
  intro bs
  have hbs_len : bs.length = (AT.bag y).card := Finset.length_sort _
  have hsub : ∀ e ∈ AT.edges y, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ AT.bag y := by
    intro e he
    obtain ⟨u, _, v, _, _, _, hadj, rfl, hte⟩ := (hAT.2 y e).mp he
    have hts := AT.toRootedTD.topEdgeNode_spec hAT.1 (by assumption) (by assumption) hadj
    rw [hte] at hts
    refine ⟨by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hadj, fun w hw => ?_⟩
    simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hts.1.1; exact hts.1.2
  apply List.ext_getElem (by rw [densePrefixMat_length, encodeBoolMat_length])
  intro idx h1 h2
  have hidx : idx < (AT.bag y).card * (AT.bag y).card := by simpa [encodeBoolMat_length] using h2
  have hk : 0 < (AT.bag y).card := by
    rcases Nat.eq_zero_or_pos (AT.bag y).card with h0 | h
    · rw [h0] at hidx; simp at hidx
    · exact h
  have hi : idx / (AT.bag y).card < (AT.bag y).card := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
  have hj : idx % (AT.bag y).card < (AT.bag y).card := Nat.mod_lt _ hk
  have hdm : idx / (AT.bag y).card * (AT.bag y).card + idx % (AT.bag y).card = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx _
  have h1' : (densePrefixMat (encodeClAdj B (bagFinGraph (AT.bag y) (AT.edges y))) B (AT.bag y).card)[idx]'h1 =
      (encodeClAdj B (bagFinGraph (AT.bag y) (AT.edges y))).getD
        ((idx / (AT.bag y).card) * B + (idx % (AT.bag y).card)) 0 := by
    simp [densePrefixMat]
  rw [h1', encodeClAdj_getD_lt hB hi hj]
  simp only [encodeBoolMat, List.getElem_map, List.getElem_range]
  have hi' : idx / (AT.bag y).card < bs.length := by wr_omega
  have hj' : idx % (AT.bag y).card < bs.length := by wr_omega
  have hmi : bs.getD (idx / (AT.bag y).card) 0 ∈ AT.bag y := by
    rw [List.getD_eq_getElem _ 0 hi']; exact (Finset.mem_sort _).mp (List.getElem_mem hi')
  have hmj : bs.getD (idx % (AT.bag y).card) 0 ∈ AT.bag y := by
    rw [List.getD_eq_getElem _ 0 hj']; exact (Finset.mem_sort _).mp (List.getElem_mem hj')
  apply if_congr _ rfl rfl
  simp only [bagFinGraph, FinGraph.toSimpleGraph, decide_eq_true_eq, hi', hj', true_and]
  constructor
  · intro h; exact (Finset.mem_filter.mp h.2.2.2).1
  · intro he
    have hnd := (hsub _ he).1
    refine ⟨by simpa [Sym2.mk_isDiag_iff] using hnd, hmi, hmj,
      Finset.mem_filter.mpr ⟨he, hnd, (hsub _ he).2⟩⟩

/-- Relation after copying `AT.edges y` and ORing `profile(x) ∩ pairFinset (AT.adhesion y)`. -/
noncomputable def parentProfInitRel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph ℕ) (VG X : Finset ℕ) (AT : AnnotatedTD V) (x y : V) (i j : ℕ) : Bool :=
  let bs := (AT.bag y).sort (· ≤ ·)
  decide (i < bs.length ∧ j < bs.length ∧
    (s(bs.getD i 0, bs.getD j 0) ∈ AT.edges y ∨
     s(bs.getD i 0, bs.getD j 0) ∈ profile G VG X AT x ∩ pairFinset (AT.adhesion y)))

lemma parentProf_or_eq_offdiag {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V}
    {x y : V} (hpy : AT.tree.parent y = some x) {B : ℕ} {profFlat : List ℕ} {nid : V → ℕ}
    (hpx : ProfRowValid G VG X AT B profFlat nid x) :
    let bs := (AT.bag y).sort (· ≤ ·)
    let bx := (AT.bag x).sort (· ≤ ·)
    let adhY := (AT.adhesion y).sort (· ≤ ·)
    let profX := (flatRow profFlat (B * B) (nid x)).take ((AT.bag x).card * (AT.bag x).card)
    let R0 : ℕ → ℕ → Bool := fun i j =>
      decide (i < bs.length ∧ j < bs.length ∧ s(bs.getD i 0, bs.getD j 0) ∈ AT.edges y)
    ∀ i < bs.length, ∀ j < bs.length, i ≠ j →
      orSubAdjRel adhY bx profX bs (AT.bag x).card R0 adhY.length i j =
        parentProfInitRel G VG X AT x y i j := by
  intro bs bx adhY profX R0 i hi j hj hne
  have hnd_bs : bs.Nodup := Finset.sort_nodup _ _
  have hnd_bx : bx.Nodup := Finset.sort_nodup _ _
  have hbx_len : bx.length = (AT.bag x).card := Finset.length_sort _
  have hadh_sub_y : AT.adhesion y ⊆ AT.bag y := AT.adhesion_subset_bag y
  have hadh_sub_x : AT.adhesion y ⊆ AT.bag x := AT.toRootedTD.adhesion_subset_parent_bag hpy
  unfold orSubAdjRel parentProfInitRel
  apply Bool.eq_iff_iff.mpr
  dsimp only [R0, bs] at hi hj ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq, hi, hj, true_and]
  constructor
  · rintro (he | ⟨a, ha, b, hb, hi_eq, hj_eq, h1⟩)
    · exact Or.inl he
    · right
      wr_set u := adhY.getD a 0
      wr_set v := adhY.getD b 0
      have hu_a : u ∈ AT.adhesion y := by
        rw [show u = adhY[a]'ha from List.getD_eq_getElem _ 0 ha]
        exact (Finset.mem_sort _).mp (List.getElem_mem ha)
      have hv_a : v ∈ AT.adhesion y := by
        rw [show v = adhY[b]'hb from List.getD_eq_getElem _ 0 hb]
        exact (Finset.mem_sort _).mp (List.getElem_mem hb)
      have hu_bs : u ∈ bs := (Finset.mem_sort _).mpr (hadh_sub_y hu_a)
      have hv_bs : v ∈ bs := (Finset.mem_sort _).mpr (hadh_sub_y hv_a)
      have hu_bx : u ∈ bx := (Finset.mem_sort _).mpr (hadh_sub_x hu_a)
      have hv_bx : v ∈ bx := (Finset.mem_sort _).mpr (hadh_sub_x hv_a)
      have hgi : bs.getD i 0 = u := by
        rw [hi_eq, List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hu_bs), List.getElem_idxOf]
      have hgj : bs.getD j 0 = v := by
        rw [hj_eq, List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hv_bs), List.getElem_idxOf]
      have huv_ne : u ≠ v := fun heq => hne (by rw [hi_eq, hj_eq, heq])
      have hix_lt : bx.idxOf u < (AT.bag x).card := by
        have := List.idxOf_lt_length_iff.mpr hu_bx; wr_omega
      have hjx_lt : bx.idxOf v < (AT.bag x).card := by
        have := List.idxOf_lt_length_iff.mpr hv_bx; wr_omega
      have hix_ne : bx.idxOf u ≠ bx.idxOf v := fun heq => by
        have h1' : bx[bx.idxOf u]'(by wr_omega) = u := List.getElem_idxOf _
        have h2' : bx[bx.idxOf v]'(by wr_omega) = v := List.getElem_idxOf _
        exact huv_ne (by rw [← h1', ← h2']; congr 1)
      have hprof_uv := (hpx.2.2 (bx.idxOf u) hix_lt (bx.idxOf v) hjx_lt hix_ne).mp h1
      have hgu : bx[bx.idxOf u]'(by wr_omega) = u := List.getElem_idxOf _
      have hgv : bx[bx.idxOf v]'(by wr_omega) = v := List.getElem_idxOf _
      rw [hgu, hgv] at hprof_uv
      rw [hgi, hgj]
      exact Finset.mem_inter.mpr ⟨hprof_uv, mem_pairFinset_iff.mpr ⟨huv_ne, hu_a, hv_a⟩⟩
  · rintro (he | hmem)
    · exact Or.inl he
    · right
      obtain ⟨hprof_uv, hpair⟩ := Finset.mem_inter.mp hmem
      obtain ⟨huv_ne, hu_a, hv_a⟩ := mem_pairFinset_iff.mp hpair
      wr_set u := bs.getD i 0
      wr_set v := bs.getD j 0
      obtain ⟨a, ha, hga⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hu_a)
      obtain ⟨b, hb, hgb⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hv_a)
      have hu_bx : u ∈ bx := (Finset.mem_sort _).mpr (hadh_sub_x hu_a)
      have hv_bx : v ∈ bx := (Finset.mem_sort _).mpr (hadh_sub_x hv_a)
      have hix_lt : bx.idxOf u < (AT.bag x).card := by
        have := List.idxOf_lt_length_iff.mpr hu_bx; wr_omega
      have hjx_lt : bx.idxOf v < (AT.bag x).card := by
        have := List.idxOf_lt_length_iff.mpr hv_bx; wr_omega
      have hix_ne : bx.idxOf u ≠ bx.idxOf v := fun heq => by
        have h1' : bx[bx.idxOf u]'(by wr_omega) = u := List.getElem_idxOf _
        have h2' : bx[bx.idxOf v]'(by wr_omega) = v := List.getElem_idxOf _
        exact huv_ne (by rw [← h1', ← h2']; congr 1)
      have hgu : bx[bx.idxOf u]'(by wr_omega) = u := List.getElem_idxOf _
      have hgv : bx[bx.idxOf v]'(by wr_omega) = v := List.getElem_idxOf _
      have h1 : profX.getD (bx.idxOf u * (AT.bag x).card + bx.idxOf v) 0 = 1 :=
        (hpx.2.2 (bx.idxOf u) hix_lt (bx.idxOf v) hjx_lt hix_ne).mpr (by rw [hgu, hgv]; exact hprof_uv)
      refine ⟨a, ha, b, hb, ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ 0 ha, hga, show u = bs[i]'hi from List.getD_eq_getElem _ 0 hi,
          List.Nodup.idxOf_getElem hnd_bs]
      · rw [List.getD_eq_getElem _ 0 hb, hgb, show v = bs[j]'hj from List.getD_eq_getElem _ 0 hj,
          List.Nodup.idxOf_getElem hnd_bs]
      · rw [List.getD_eq_getElem _ 0 ha, hga, List.getD_eq_getElem _ 0 hb, hgb]; exact h1

/-- After ORing `AT.edges y`, parent `profile(x)` on `adh(y)`, and all children's local torsos,
zeroing the diagonal yields the exact `fwRel (localProfileGraph X AT hAT x y) bagY (X ∩ bag y) 0`. -/
lemma localProfile_zeroDiag_eq_fwRel0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {x y : V} (R_base R_fin : ℕ → ℕ → Bool)
    (hbase : ∀ i < (AT.bag y).card, ∀ j < (AT.bag y).card, i ≠ j →
      R_base i j = parentProfInitRel G VG X AT x y i j)
    (hfin : ∀ i < (AT.bag y).card, ∀ j < (AT.bag y).card,
      R_fin i j = (R_base i j || decide (∃ z ∈ AT.tree.children y,
        let bs := (AT.bag y).sort (· ≤ ·)
        s(bs.getD i 0, bs.getD j 0) ∈ (childTargetTorso X AT hAT z).edges ∩ pairFinset (AT.adhesion z)))) :
    let bs := (AT.bag y).sort (· ≤ ·)
    encodeBoolMat bs.length (fun i j => if i = j then false else R_fin i j) =
      encodeBoolMat bs.length (fwRel (localProfileGraph X AT hAT x y) bs (X ∩ AT.bag y) 0) := by
  intro bs
  have hbs_len : bs.length = (AT.bag y).card := Finset.length_sort _
  have hnd_bs : bs.Nodup := Finset.sort_nodup _ _
  apply encodeBoolMat_congr; intro i hi j hj
  have hi_c : i < (AT.bag y).card := by wr_omega
  have hj_c : j < (AT.bag y).card := by wr_omega
  by_cases hij : i = j
  · subst hij; simp [fwRel]
  · simp only [hij, ↓reduceIte, hfin i hi_c j hj_c, hbase i hi_c j hj_c hij]
    have hne_val : bs.getD i 0 ≠ bs.getD j 0 := by
      rw [List.getD_eq_getElem _ 0 hi, List.getD_eq_getElem _ 0 hj]
      intro heq; exact hij ((List.Nodup.getElem_inj_iff hnd_bs).mp heq)
    apply Bool.eq_iff_iff.mpr
    dsimp only [bs] at hi hj hne_val ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    simp only [parentProfInitRel, fwRel, localProfileGraph, localProfileEdges, childTargetTorso,
      decide_eq_true_eq, hi, hj, true_and, hne_val, Finset.mem_union, Finset.mem_biUnion]
    tauto

/-- Update row `y` of `profFlat` while leaving distinct row `x` untouched. -/
lemma exists_frame_flat_two_rows_update (p : ℕ) {xs rowY : List ℕ} {cap stride x y : ℕ}
    (hlen : xs.length = cap * stride) (hrow : rowY.length = stride)
    (hx : x < cap) (hy : y < cap) (hne : x ≠ y) :
    ∃ F : Assn,
      Assn.list p xs =
        flatFrameAtom F * Assn.list (p + x * stride) (flatRow xs stride x) *
          Assn.list (p + y * stride) (flatRow xs stride y) ∧
      Assn.list p (flatSetRow xs stride y rowY) =
        flatFrameAtom F * Assn.list (p + x * stride) (flatRow xs stride x) *
          Assn.list (p + y * stride) rowY := by
  have hlen' := flatSetRow_length hlen hrow hy
  have hrx' := flatRow_flatSetRow_ne hlen hrow hy hx hne
  have hry' := flatRow_flatSetRow_self hlen hrow hy
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨Assn.list p (xs.take (x * stride)) *
      Assn.list (p + (x + 1) * stride) ((xs.drop ((x + 1) * stride)).take ((y - (x + 1)) * stride)) *
      Assn.list (p + (y + 1) * stride) (xs.drop ((y + 1) * stride)), ?_, ?_⟩
    · rw [flatFrameAtom_def, assn_flat_split_two_lt p hlen hlt hy]; ac_rfl
    · rw [flatFrameAtom_def, assn_flat_split_two_lt p hlen' hlt hy, hrx', hry']
      have ht1 : (flatSetRow xs stride y rowY).take (x * stride) = xs.take (x * stride) := by
        unfold flatSetRow
        have h1 : x * stride ≤ y * stride := Nat.mul_le_mul_right stride (le_of_lt hlt)
        have h2 : (xs.take (y * stride)).length = y * stride := by
          rw [List.length_take, hlen]; have := Nat.mul_le_mul_right stride (le_of_lt hy); wr_omega
        rw [List.append_assoc, List.take_append_of_le_length (by wr_omega), List.take_take, Nat.min_eq_left h1]
      have ht2 : ((flatSetRow xs stride y rowY).drop ((x + 1) * stride)).take ((y - (x + 1)) * stride) =
          (xs.drop ((x + 1) * stride)).take ((y - (x + 1)) * stride) := by
        unfold flatSetRow
        have h1 : (x + 1) * stride ≤ y * stride := Nat.mul_le_mul_right stride hlt
        have h2 : (xs.take (y * stride)).length = y * stride := by
          rw [List.length_take, hlen]; have := Nat.mul_le_mul_right stride (le_of_lt hy); wr_omega
        rw [List.append_assoc, List.drop_append_of_le_length (by wr_omega),
          List.take_append_of_le_length (by rw [List.length_drop, h2, ← Nat.sub_mul]),
          List.drop_take, List.take_take, Nat.sub_mul, Nat.min_self]
      have ht3 : (flatSetRow xs stride y rowY).drop ((y + 1) * stride) = xs.drop ((y + 1) * stride) := by
        unfold flatSetRow
        have h2 : (xs.take (y * stride) ++ rowY).length = (y + 1) * stride := by
          rw [List.length_append, List.length_take, hlen, hrow]
          have := Nat.mul_le_mul_right stride (le_of_lt hy)
          have hadd : y * stride + stride = (y + 1) * stride := by ring
          wr_omega
        rw [List.drop_append, h2, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq h2), List.nil_append]
      rw [ht1, ht2, ht3]; ac_rfl
  · refine ⟨Assn.list p (xs.take (y * stride)) *
      Assn.list (p + (y + 1) * stride) ((xs.drop ((y + 1) * stride)).take ((x - (y + 1)) * stride)) *
      Assn.list (p + (x + 1) * stride) (xs.drop ((x + 1) * stride)), ?_, ?_⟩
    · rw [flatFrameAtom_def, assn_flat_split_two_lt p hlen hgt hx]; ac_rfl
    · rw [flatFrameAtom_def, assn_flat_split_two_lt p hlen' hgt hx, hrx', hry']
      have ht1 : (flatSetRow xs stride y rowY).take (y * stride) = xs.take (y * stride) := by
        unfold flatSetRow
        have h2 : (xs.take (y * stride)).length = y * stride := by
          rw [List.length_take, hlen]; have := Nat.mul_le_mul_right stride (le_of_lt hy); wr_omega
        rw [List.append_assoc, List.take_append_of_le_length (by wr_omega), List.take_take, Nat.min_self]
      have ht2 : ((flatSetRow xs stride y rowY).drop ((y + 1) * stride)).take ((x - (y + 1)) * stride) =
          (xs.drop ((y + 1) * stride)).take ((x - (y + 1)) * stride) := by
        unfold flatSetRow
        have h2 : (xs.take (y * stride) ++ rowY).length = (y + 1) * stride := by
          rw [List.length_append, List.length_take, hlen, hrow]
          have := Nat.mul_le_mul_right stride (le_of_lt hy)
          have hadd : y * stride + stride = (y + 1) * stride := by ring
          wr_omega
        rw [List.drop_append, h2, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq h2), List.nil_append]
      have ht3 : (flatSetRow xs stride y rowY).drop ((x + 1) * stride) = xs.drop ((x + 1) * stride) := by
        unfold flatSetRow
        have h1 : (y + 1) * stride ≤ (x + 1) * stride := Nat.mul_le_mul_right stride (by wr_omega)
        have h2 : (xs.take (y * stride) ++ rowY).length = (y + 1) * stride := by
          rw [List.length_append, List.length_take, hlen, hrow]
          have := Nat.mul_le_mul_right stride (le_of_lt hy)
          have hadd : y * stride + stride = (y + 1) * stride := by ring
          wr_omega
        rw [List.drop_append, h2, List.drop_eq_nil_of_le (by wr_omega), List.nil_append, List.drop_drop]
        congr 1; wr_omega
      rw [ht1, ht2, ht3]; ac_rfl

end RefDfs3Math

/-! ## Section 2: `refProfInitParent`, `refProfChildrenFw`, and `refComputeNodeProf` -/

section RefComputeProf

/-- Stage 1a of Claim A.10 on `y`: copies `edges[y]` into `pProfY` (`O(B² + 1)`). -/
wram_def refProfCopyEdges (copyMatP : ℕ) (pCfg, y, pProfY) {
  B := mem[pCfg + 3]
  pBagLen := mem[pCfg + 10]
  pEdges := mem[pCfg + 12]
  kB := mem[pBagLen + y]
  _r := copyMatP(pEdges + y * (B * B), B, pProfY, kB)
  return 0
}

/-- Stage 1b inner worker: ORs parent `profile(par y)` on `adh(y)` into `pProfY` (`O(B³ + 1)`). -/
wram_def refProfOrParentInner (adhP orSubP : ℕ)
    (cap, B, pPar, pBagLen, pBag, pProfFlat, y, pProfY, pScr) {
  kB := mem[pBagLen + y]
  p := mem[pPar + y]
  kP := mem[pBagLen + p]
  kA := adhP(pPar, pBagLen, pBag, cap, B, y, pScr)
  _r := orSubP(pScr, kA, pBag + p * B, kP, pProfFlat + p * (B * B), kP, pBag + y * B, kB, pProfY)
  return 0
}

/-- Stage 1b of Claim A.10 on `y`: unpacks config and invokes `refProfOrParentInner` (`O(B³ + 1)`). -/
wram_def refProfOrParent (innerP : ℕ) (pCfg, y, pProfY, pScr) {
  cap := mem[pCfg + 2]
  B := mem[pCfg + 3]
  pPar := mem[pCfg + 7]
  pBagLen := mem[pCfg + 10]
  pBag := mem[pCfg + 11]
  pProfFlat := mem[pCfg + 15]
  _r := innerP(cap, B, pPar, pBagLen, pBag, pProfFlat, y, pProfY, pScr)
  return 0
}

/-- Stage 1 of Claim A.10 on `y`: copies `edges[y]` into `pProfY` and ORs parent `profile(par y)`
on `adh(y)` (`O(B³ + 1)`). -/
wram_def refProfInitParent (copyEdgesP orParP : ℕ) (pCfg, y, pProfY, pScr) {
  _r := copyEdgesP(pCfg, y, pProfY)
  _r := orParP(pCfg, y, pProfY, pScr)
  return 0
}

/-- Optional child-torso OR helper: if `z < cap`, invokes `orChildP` on `z`, else no-op. -/
wram_def refOrOptChild (orChildP : ℕ) (pCfg, pProfY, pBagY, kB, z, cap, pAdh) {
  if z < cap {
    _r := orChildP(pCfg, pProfY, pBagY, kB, z, pAdh)
    return 0
  } else {
    return 0
  }
}

/-- Stage 2 of Claim A.10 on `y`: ORs left and right child local torsos into `pProfY`, zeroes the
diagonal, filters `X ∩ bag(y)`, and runs `clFwAll` (`O(refOrChildCost c ell + B³ + 1)`). -/
wram_def refProfChildrenFw (optChP zeroDiagP filXP fwAllP : ℕ) (pCfg, y, pProfY, pScr) {
  cap := mem[pCfg + 2]
  B := mem[pCfg + 3]
  pLeft := mem[pCfg + 8]
  pRight := mem[pCfg + 9]
  pBagLen := mem[pCfg + 10]
  pBag := mem[pCfg + 11]
  pInX := mem[pCfg + 14]
  kB := mem[pBagLen + y]
  pBagY := pBag + y * B
  l := mem[pLeft + y]
  _r := optChP(pCfg, pProfY, pBagY, kB, l, cap, pScr)
  r := mem[pRight + y]
  _r := optChP(pCfg, pProfY, pBagY, kB, r, cap, pScr)
  _r := zeroDiagP(pProfY, kB)
  pXBag := pScr + B
  kX := filXP(pBagY, kB, pInX, pXBag)
  _r := fwAllP(pBagY, kB, pXBag, kX, pProfY)
  return 0
}

/-- Computes `profile(y)` directly into row `y` of `pProfFlat` using Claim A.10. -/
wram_def refComputeNodeProf (initParP chFwP : ℕ) (pCfg, y, pScr) {
  B := mem[pCfg + 3]
  pProfFlat := mem[pCfg + 15]
  pProfY := pProfFlat + y * (B * B)
  _r := initParP(pCfg, y, pProfY, pScr)
  _r := chFwP(pCfg, y, pProfY, pScr)
  return 0
}

/-- Combined per-node profile cost bound. -/
def refComputeProfCost (c ell : ℕ) : ℕ :=
  let B := ell + 1
  refOrChildCost c ell + B * (B * (B + 1) + 1) + 1

/-- Pure `profFlat` update setting row `y`'s `kB × kB` prefix to `profile(y)` (`fwRel ... kB`). -/
noncomputable def setNodeProfModel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (X : Finset ℕ) (AT : AnnotatedTD V)
    (hAT : AT.IsAnnotatedTD G VG) (B : ℕ) (nid : V → ℕ) (profFlat : List ℕ) (x y : V) : List ℕ :=
  let kB := (AT.bag y).card
  let bs := (AT.bag y).sort (· ≤ ·)
  let newMat := encodeBoolMat bs.length (fwRel (localProfileGraph X AT hAT x y) bs (X ∩ AT.bag y) bs.length)
  let tail := (flatRow profFlat (B * B) (nid y)).drop (kB * kB)
  flatSetRow profFlat (B * B) (nid y) (newMat ++ tail)

structure RefCompProfIn (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph ℕ
  VG : Finset ℕ
  X : Finset ℕ
  AT : AnnotatedTD V
  hAT : AT.IsAnnotatedTD G VG
  Tpref : Finset V
  hpref : AT.tree.IsPrefix Tpref
  repMap : V → ClosureState
  nid : V → ℕ
  qsOf : V → List (ℕ × FinGraph)
  ro : RefDfsROData
  addrs : RefDfsAddrs
  profFlat : List ℕ
  x : V
  y : V

def refComputeNodeProfSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (RefCompProfIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, d.nid d.y, pScr] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.profFlat.length = d.ro.cap * (d.ro.B * d.ro.B) ∧
        d.AT.tree.parent d.y = some d.x ∧ d.y ∉ d.Tpref ∧
        ProfRowValid d.G d.VG d.X d.AT d.ro.B d.profFlat d.nid d.x⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list d.addrs.pProfFlat d.profFlat *
      Assn.block pScr (2 * d.ro.B)
  post := fun d args r =>
    ⨆ (pCfg : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, d.nid d.y, pScr] ∧ r = 0⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list d.addrs.pProfFlat (setNodeProfModel d.X d.AT d.hAT d.ro.B d.nid d.profFlat d.x d.y) *
      Assn.block pScr (2 * d.ro.B)

/-- Specification for `refProfInitParent` (operating on pre-split `pProfY` and `pProfP`). -/
def refProfInitParentSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (RefCompProfIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pScr : ℕ),
      let kX := (d.AT.bag d.x).card
      let kY := (d.AT.bag d.y).card
      ⌜args = [pCfg, d.nid d.y, pProfY, pScr] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.profFlat.length = d.ro.cap * (d.ro.B * d.ro.B) ∧
        d.AT.tree.parent d.y = some d.x ∧
        ProfRowValid d.G d.VG d.X d.AT d.ro.B d.profFlat d.nid d.x ∧
        d.addrs.pProfFlat + d.nid d.x * (d.ro.B * d.ro.B) < 2 ^ ws⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list (d.addrs.pProfFlat + d.nid d.x * (d.ro.B * d.ro.B))
        ((flatRow d.profFlat (d.ro.B * d.ro.B) (d.nid d.x)).take (kX * kX)) *
      Assn.block pProfY (kY * kY) *
      Assn.block pScr d.ro.B
  post := fun d args r =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pScr : ℕ) (R1 : ℕ → ℕ → Bool),
      let kX := (d.AT.bag d.x).card
      let kY := (d.AT.bag d.y).card
      ⌜args = [pCfg, d.nid d.y, pProfY, pScr] ∧ r = 0 ∧
        (∀ i < kY, ∀ j < kY, i ≠ j → R1 i j = parentProfInitRel d.G d.VG d.X d.AT d.x d.y i j)⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list (d.addrs.pProfFlat + d.nid d.x * (d.ro.B * d.ro.B))
        ((flatRow d.profFlat (d.ro.B * d.ro.B) (d.nid d.x)).take (kX * kX)) *
      Assn.list pProfY (encodeBoolMat kY R1) *
      Assn.block pScr d.ro.B

/-- Specification for `refProfChildrenFw` (operating on `pProfY` holding `R1`). -/
def refProfChildrenFwSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (RefCompProfIn V × (ℕ → ℕ → Bool)) where
  pre := fun (d, R1) args =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pScr : ℕ),
      let kY := (d.AT.bag d.y).card
      ⌜args = [pCfg, d.nid d.y, pProfY, pScr] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.AT.tree.parent d.y = some d.x ∧ d.y ∉ d.Tpref ∧
        (∀ i < kY, ∀ j < kY, i ≠ j → R1 i j = parentProfInitRel d.G d.VG d.X d.AT d.x d.y i j)⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list pProfY (encodeBoolMat kY R1) *
      Assn.block pScr (2 * d.ro.B)
  post := fun (d, _) args r =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pScr : ℕ),
      let bs := (d.AT.bag d.y).sort (· ≤ ·)
      ⌜args = [pCfg, d.nid d.y, pProfY, pScr] ∧ r = 0⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list pProfY (encodeBoolMat bs.length
        (fwRel (localProfileGraph d.X d.AT d.hAT d.x d.y) bs (d.X ∩ d.AT.bag d.y) bs.length)) *
      Assn.block pScr (2 * d.ro.B)

structure RefInitParCoreIn where
  ro : RefDfsROData
  addrs : RefDfsAddrs
  xIdx : ℕ
  yIdx : ℕ
  bagX : Finset ℕ
  bagY : Finset ℕ
  profX : List ℕ
  R0 : ℕ → ℕ → Bool

private def refProfInitParentCoreSpec (ws : ℕ) : Spec RefInitParCoreIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pScr : ℕ),
      let B := d.ro.B
      ⌜args = [pCfg, d.yIdx, pProfY, pScr] ∧
        1 ≤ B ∧ d.xIdx < d.ro.cap ∧ d.yIdx < d.ro.cap ∧ d.yIdx ≠ d.xIdx ∧
        d.ro.parList.length = d.ro.cap ∧ d.ro.blList.length = d.ro.cap ∧
        d.ro.bagFlat.length = d.ro.cap * B ∧ d.ro.edgesFlat.length = d.ro.cap * (B * B) ∧
        d.ro.parList.getD d.yIdx d.ro.cap = d.xIdx ∧
        d.bagX.card ≤ B ∧ d.bagY.card ≤ B ∧
        d.ro.blList.getD d.xIdx 0 = d.bagX.card ∧ d.ro.blList.getD d.yIdx 0 = d.bagY.card ∧
        flatRow d.ro.bagFlat B d.xIdx = encodeBagRow B d.bagX ∧
        flatRow d.ro.bagFlat B d.yIdx = encodeBagRow B d.bagY ∧
        densePrefixMat (flatRow d.ro.edgesFlat (B * B) d.yIdx) B d.bagY.card =
          encodeBoolMat (d.bagY.sort (· ≤ ·)).length d.R0 ∧
        d.profX.length = d.bagX.card * d.bagX.card ∧
        d.addrs.pProfFlat + d.xIdx * (B * B) < 2 ^ ws ∧
        d.ro.cap * (B * B) + 2 * B + 128 < 2 ^ ws⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list (d.addrs.pProfFlat + d.xIdx * (B * B)) d.profX *
      Assn.block pProfY (d.bagY.card * d.bagY.card) *
      Assn.block pScr B
  post := fun d args r =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pScr : ℕ),
      let B := d.ro.B
      let adhS := (d.bagY ∩ d.bagX).sort (· ≤ ·)
      let R1 := orSubAdjRel adhS (d.bagX.sort (· ≤ ·)) d.profX (d.bagY.sort (· ≤ ·)) d.bagX.card d.R0 adhS.length
      ⌜args = [pCfg, d.yIdx, pProfY, pScr] ∧ r = 0⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list (d.addrs.pProfFlat + d.xIdx * (B * B)) d.profX *
      Assn.list pProfY (encodeBoolMat d.bagY.card R1) *
      Assn.block pScr B

def refProfCopyEdgesSpec (ws : ℕ) : Spec RefInitParCoreIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ),
      let B := d.ro.B
      ⌜args = [pCfg, d.yIdx, pProfY] ∧
        1 ≤ B ∧ d.xIdx < d.ro.cap ∧ d.yIdx < d.ro.cap ∧ d.yIdx ≠ d.xIdx ∧
        d.ro.blList.length = d.ro.cap ∧ d.ro.edgesFlat.length = d.ro.cap * (B * B) ∧
        d.bagY.card ≤ B ∧ d.ro.blList.getD d.yIdx 0 = d.bagY.card ∧
        densePrefixMat (flatRow d.ro.edgesFlat (B * B) d.yIdx) B d.bagY.card =
          encodeBoolMat (d.bagY.sort (· ≤ ·)).length d.R0 ∧
        d.ro.cap * (B * B) + 2 * B + 128 < 2 ^ ws⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.block pProfY (d.bagY.card * d.bagY.card)
  post := fun d args r =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ),
      ⌜args = [pCfg, d.yIdx, pProfY] ∧ r = 0⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list pProfY (encodeBoolMat (d.bagY.sort (· ≤ ·)).length d.R0)

theorem refProfCopyEdges_meets {ws : ℕ} {prog : Program} {f copyMatP : ℕ} {Kc : ℕ}
    (hf : prog.procs[f]? = some (refProfCopyEdges copyMatP))
    (hcp : Meets ws prog copyMatP ((refCopyStrideMatSpec ws).withCost fun (_, k, _) _ => Kc * (k * (k + 1) + 1))) :
    Meets ws prog f ((refProfCopyEdgesSpec ws).withCost fun d _ =>
      Kc * (d.bagY.card * (d.bagY.card + 1) + 1) + 80) := by
  sep_enter d with hB_pos hx_cap hy_cap hyx_ne hbl_l hedges_l hby_B hblY hdp_eq hws
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro)
  sep_words
  have h2B2_le : 2 * (d.ro.B * d.ro.B) ≤ d.ro.cap * (d.ro.B * d.ro.B) := Nat.mul_le_mul_right _ (by wr_omega)
  have hyB2_lt : d.yIdx * (d.ro.B * d.ro.B) < d.ro.cap * (d.ro.B * d.ro.B) :=
    Nat.mul_lt_mul_of_pos_right hy_cap (Nat.mul_pos hB_pos hB_pos)
  have hpCfg_end : pCfg + 16 ≤ 2 ^ ws := by have := hwords (by simp [refDfsCfgList]); simp [refDfsCfgList] at this; wr_omega
  have hpBL_end : d.addrs.pBagLen + d.ro.cap ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpEdg_end : d.addrs.pEdges + d.ro.cap * (d.ro.B * d.ro.B) ≤ 2 ^ ws := by
    have := hwords_7 (List.ne_nil_of_length_pos (by rw [hedges_l]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos))); wr_omega
  sep_apply (show Assn.list pCfg (refDfsCfgList d.ro d.addrs) =
    Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] from rfl)
  sep_step; subst B
  sep_step; subst pBagLen
  sep_step; subst pEdges
  sep_apply (show Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] =
    Assn.list pCfg (refDfsCfgList d.ro d.addrs) from rfl)
  have hUnused :
      Assn.list pCfg (refDfsCfgList d.ro d.addrs) * Assn.list d.addrs.pPar d.ro.parList *
      Assn.list d.addrs.pLeft d.ro.leftList * Assn.list d.addrs.pRight d.ro.rightList *
      Assn.list d.addrs.pBag d.ro.bagFlat * Assn.list d.addrs.pClState d.ro.clStateFlat *
      Assn.list d.addrs.pInX d.ro.inX =
      flatFrameAtom (Assn.list pCfg (refDfsCfgList d.ro d.addrs) * Assn.list d.addrs.pPar d.ro.parList *
        Assn.list d.addrs.pLeft d.ro.leftList * Assn.list d.addrs.pRight d.ro.rightList *
        Assn.list d.addrs.pBag d.ro.bagFlat * Assn.list d.addrs.pClState d.ro.clStateFlat *
        Assn.list d.addrs.pInX d.ro.inX) := by rw [flatFrameAtom_def]
  sep_apply hUnused
  have hkY_get : d.ro.blList[d.yIdx]'(by wr_omega) = d.bagY.card := by
    rw [← hblY]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  sep_step; rw [hkY_get] at hkB; subst hkB
  sep_apply (assn_flat_split_row d.addrs.pEdges hedges_l hy_cap)
  have hedgY_len : (flatRow d.ro.edgesFlat (d.ro.B * d.ro.B) d.yIdx).length = d.ro.B * d.ro.B := flatRow_length hedges_l hy_cap
  have hws_cp : d.ro.B * d.ro.B + d.bagY.card * d.bagY.card + 32 < 2 ^ ws := by
    have : d.bagY.card * d.bagY.card ≤ d.ro.B * d.ro.B := Nat.mul_le_mul hby_B hby_B; wr_omega
  sep_step from (d.ro.B, d.bagY.card, flatRow d.ro.edgesFlat (d.ro.B * d.ro.B) d.yIdx)
  sep_apply (assn_flat_split_row d.addrs.pEdges hedges_l hy_cap).symm
  sep_apply hUnused.symm
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro).symm
  rw [hdp_eq]
  sep_step

def refProfOrParentInnerSpec (ws : ℕ) : Spec RefInitParCoreIn where
  pre := fun d args =>
    ⨆ (pProfY : ℕ) (pScr : ℕ),
      let B := d.ro.B
      ⌜args = [d.ro.cap, B, d.addrs.pPar, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pProfFlat,
          d.yIdx, pProfY, pScr] ∧
        1 ≤ B ∧ d.xIdx < d.ro.cap ∧ d.yIdx < d.ro.cap ∧ d.yIdx ≠ d.xIdx ∧
        d.ro.parList.length = d.ro.cap ∧ d.ro.blList.length = d.ro.cap ∧
        d.ro.bagFlat.length = d.ro.cap * B ∧
        d.ro.parList.getD d.yIdx d.ro.cap = d.xIdx ∧
        d.bagX.card ≤ B ∧ d.bagY.card ≤ B ∧
        d.ro.blList.getD d.xIdx 0 = d.bagX.card ∧ d.ro.blList.getD d.yIdx 0 = d.bagY.card ∧
        flatRow d.ro.bagFlat B d.xIdx = encodeBagRow B d.bagX ∧
        flatRow d.ro.bagFlat B d.yIdx = encodeBagRow B d.bagY ∧
        d.profX.length = d.bagX.card * d.bagX.card ∧
        d.addrs.pProfFlat + d.xIdx * (B * B) < 2 ^ ws ∧
        d.ro.cap * (B * B) + 2 * B + 128 < 2 ^ ws⌝ *
      Assn.list d.addrs.pPar d.ro.parList *
      Assn.list d.addrs.pBagLen d.ro.blList *
      Assn.list d.addrs.pBag d.ro.bagFlat *
      Assn.list (d.addrs.pProfFlat + d.xIdx * (B * B)) d.profX *
      Assn.list pProfY (encodeBoolMat (d.bagY.sort (· ≤ ·)).length d.R0) *
      Assn.block pScr B
  post := fun d args r =>
    ⨆ (pProfY : ℕ) (pScr : ℕ),
      let B := d.ro.B
      let adhS := (d.bagY ∩ d.bagX).sort (· ≤ ·)
      let R1 := orSubAdjRel adhS (d.bagX.sort (· ≤ ·)) d.profX (d.bagY.sort (· ≤ ·)) d.bagX.card d.R0 adhS.length
      ⌜args = [d.ro.cap, B, d.addrs.pPar, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pProfFlat,
          d.yIdx, pProfY, pScr] ∧ r = 0⌝ *
      Assn.list d.addrs.pPar d.ro.parList *
      Assn.list d.addrs.pBagLen d.ro.blList *
      Assn.list d.addrs.pBag d.ro.bagFlat *
      Assn.list (d.addrs.pProfFlat + d.xIdx * (B * B)) d.profX *
      Assn.list pProfY (encodeBoolMat d.bagY.card R1) *
      Assn.block pScr B

theorem refProfOrParentInner_meets {ws : ℕ} {prog : Program} {f adhP orSubP : ℕ} {Ka Ko : ℕ}
    (hf : prog.procs[f]? = some (refProfOrParentInner adhP orSubP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Ka * (B + 1)))
    (hor : Meets ws prog orSubP ((refOrSubAdjSpec ws).withCost fun d _ =>
      Ko * (d.sub.length * ((d.sub.length + 1) * (d.srcV.length + d.dstV.length + 1)) + 1))) :
    Meets ws prog f ((refProfOrParentInnerSpec ws).withCost fun d _ =>
      let adhS := (d.bagY ∩ d.bagX).sort (· ≤ ·)
      Ka * (d.ro.B + 1) +
        Ko * (adhS.length * ((adhS.length + 1) * ((d.bagX.sort (· ≤ ·)).length + (d.bagY.sort (· ≤ ·)).length + 1)) + 1) +
        80) := by
  sep_enter d with hB_pos hx_cap hy_cap hyx_ne hpar_l hbl_l hbag_l hpar_y
    hbx_B hby_B hblX hblY hbagX hbagY hprofX_l hpPx_ws hws
  sep_words
  have hcapB_le : d.ro.cap * d.ro.B ≤ d.ro.cap * (d.ro.B * d.ro.B) := Nat.mul_le_mul_left _ (Nat.le_mul_self d.ro.B)
  have h2B2_le : 2 * (d.ro.B * d.ro.B) ≤ d.ro.cap * (d.ro.B * d.ro.B) := Nat.mul_le_mul_right _ (by wr_omega)
  have hxB_lt : d.xIdx * d.ro.B < d.ro.cap * d.ro.B := Nat.mul_lt_mul_of_pos_right hx_cap hB_pos
  have hyB_lt : d.yIdx * d.ro.B < d.ro.cap * d.ro.B := Nat.mul_lt_mul_of_pos_right hy_cap hB_pos
  have hpPar_end : d.addrs.pPar + d.ro.cap ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_end : d.addrs.pBagLen + d.ro.cap ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBag_end : d.addrs.pBag + d.ro.cap * d.ro.B ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hbag_l]; exact Nat.mul_pos (by wr_omega) hB_pos)); wr_omega
  have hkY_get : d.ro.blList[d.yIdx]'(by wr_omega) = d.bagY.card := by
    rw [← hblY]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hkX_get : d.ro.blList[d.xIdx]'(by wr_omega) = d.bagX.card := by
    rw [← hblX]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hpar_get : d.ro.parList[d.yIdx]'(by wr_omega) = d.xIdx := by
    rw [← hpar_y]; exact (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step; rw [hkY_get] at hkB; subst hkB
  sep_step; rw [hpar_get] at hp; subst hp
  sep_step; rw [hkX_get] at hkP; subst hkP
  have hws_adh : d.ro.cap * d.ro.B + 2 * d.ro.B + 32 < 2 ^ ws := by wr_omega
  have hadh_pre : d.ro.parList.getD d.yIdx d.ro.cap < d.ro.cap →
      d.ro.parList.getD d.yIdx d.ro.cap ≠ d.yIdx ∧
      d.ro.blList.getD d.yIdx 0 = d.bagY.card ∧ d.bagY.card ≤ d.ro.B ∧
      flatRow d.ro.bagFlat d.ro.B d.yIdx = encodeBagRow d.ro.B d.bagY ∧
      d.ro.blList.getD (d.ro.parList.getD d.yIdx d.ro.cap) 0 = d.bagX.card ∧ d.bagX.card ≤ d.ro.B ∧
      flatRow d.ro.bagFlat d.ro.B (d.ro.parList.getD d.yIdx d.ro.cap) = encodeBagRow d.ro.B d.bagX := fun _ =>
    ⟨by rw [hpar_y]; exact Ne.symm hyx_ne, hblY, hby_B, hbagY, by rw [hpar_y]; exact hblX, hbx_B, by rw [hpar_y]; exact hbagX⟩
  sep_step from (d.ro.cap, d.ro.B, d.yIdx, d.ro.parList, d.ro.blList, d.ro.bagFlat, d.bagY, d.bagX)
  have hadh_eq : (if d.ro.parList.getD d.yIdx d.ro.cap = d.ro.cap then (∅ : Finset ℕ) else d.bagY ∩ d.bagX) =
      d.bagY ∩ d.bagX := by rw [hpar_y, ite_eq_right (by wr_omega)]
  rw [hadh_eq] at hkA ⊢; subst hkA
  obtain ⟨Fbag, hFbag⟩ := exists_frame_flat_two_rows d.addrs.pBag hbag_l hx_cap hy_cap (Ne.symm hyx_ne)
  have hFbag2 : Assn.list d.addrs.pBag d.ro.bagFlat =
      flatFrameAtom (flatFrameAtom Fbag *
        Assn.list (d.addrs.pBag + d.xIdx * d.ro.B + d.bagX.card) (List.replicate (d.ro.B - d.bagX.card) 0) *
        Assn.list (d.addrs.pBag + d.yIdx * d.ro.B + d.bagY.card) (List.replicate (d.ro.B - d.bagY.card) 0)) *
      Assn.list (d.addrs.pBag + d.xIdx * d.ro.B) (d.bagX.sort (· ≤ ·)) *
      Assn.list (d.addrs.pBag + d.yIdx * d.ro.B) (d.bagY.sort (· ≤ ·)) := by
    rw [flatFrameAtom_def, hFbag, hbagX, hbagY, assn_encodeBagRow_split, assn_encodeBagRow_split]; ac_rfl
  sep_apply hFbag2
  have hbx_len : (d.bagX.sort (· ≤ ·)).length = d.bagX.card := Finset.length_sort _
  have hby_len : (d.bagY.sort (· ≤ ·)).length = d.bagY.card := Finset.length_sort _
  have hadhY_len : ((d.bagY ∩ d.bagX).sort (· ≤ ·)).length = (d.bagY ∩ d.bagX).card := Finset.length_sort _
  have hadhY_le_B : (d.bagY ∩ d.bagX).card ≤ d.ro.B :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) hby_B
  have hsub_mem : ∀ w ∈ (d.bagY ∩ d.bagX).sort (· ≤ ·),
      w ∈ d.bagX.sort (· ≤ ·) ∧ w ∈ d.bagY.sort (· ≤ ·) := fun w hw => by
    have hwa := Finset.mem_inter.mp ((Finset.mem_sort _).mp hw)
    exact ⟨(Finset.mem_sort _).mpr hwa.2, (Finset.mem_sort _).mpr hwa.1⟩
  have hws_or : ((d.bagY ∩ d.bagX).sort (· ≤ ·)).length + d.bagX.card * d.bagX.card +
      (d.bagY.sort (· ≤ ·)).length * (d.bagY.sort (· ≤ ·)).length + 32 < 2 ^ ws := by
    have h1 : d.bagX.card * d.bagX.card ≤ d.ro.B * d.ro.B := Nat.mul_le_mul hbx_B hbx_B
    have h2 : (d.bagY.sort (· ≤ ·)).length * (d.bagY.sort (· ≤ ·)).length ≤ d.ro.B * d.ro.B := by
      rw [hby_len]; exact Nat.mul_le_mul hby_B hby_B
    wr_omega
  sep_step from (⟨(d.bagY ∩ d.bagX).sort (· ≤ ·), d.bagX.sort (· ≤ ·), d.profX, d.bagX.card,
    d.bagY.sort (· ≤ ·), d.R0⟩ : RefOrSubIn)
  sep_apply hFbag2.symm
  sep_apply (show Assn.list pScr ((d.bagY ∩ d.bagX).sort (· ≤ ·)) *
      Assn.block (pScr + (d.bagY ∩ d.bagX).card) (d.ro.B - (d.bagY ∩ d.bagX).card) ≤
      Assn.block pScr d.ro.B from by
    calc _ ≤ Assn.block pScr (d.bagY ∩ d.bagX).card *
              Assn.block (pScr + (d.bagY ∩ d.bagX).card) (d.ro.B - (d.bagY ∩ d.bagX).card) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block hadhY_len) le_rfl
      _ = Assn.block pScr d.ro.B := by rw [← Assn.block_add, Nat.add_sub_of_le hadhY_le_B])
  rw [hby_len]
  sep_step

def refProfOrParentSpec (ws : ℕ) : Spec RefInitParCoreIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pScr : ℕ),
      let B := d.ro.B
      ⌜args = [pCfg, d.yIdx, pProfY, pScr] ∧
        1 ≤ B ∧ d.xIdx < d.ro.cap ∧ d.yIdx < d.ro.cap ∧ d.yIdx ≠ d.xIdx ∧
        d.ro.parList.length = d.ro.cap ∧ d.ro.blList.length = d.ro.cap ∧
        d.ro.bagFlat.length = d.ro.cap * B ∧
        d.ro.parList.getD d.yIdx d.ro.cap = d.xIdx ∧
        d.bagX.card ≤ B ∧ d.bagY.card ≤ B ∧
        d.ro.blList.getD d.xIdx 0 = d.bagX.card ∧ d.ro.blList.getD d.yIdx 0 = d.bagY.card ∧
        flatRow d.ro.bagFlat B d.xIdx = encodeBagRow B d.bagX ∧
        flatRow d.ro.bagFlat B d.yIdx = encodeBagRow B d.bagY ∧
        d.profX.length = d.bagX.card * d.bagX.card ∧
        d.addrs.pProfFlat + d.xIdx * (B * B) < 2 ^ ws ∧
        d.ro.cap * (B * B) + 2 * B + 128 < 2 ^ ws⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list (d.addrs.pProfFlat + d.xIdx * (B * B)) d.profX *
      Assn.list pProfY (encodeBoolMat (d.bagY.sort (· ≤ ·)).length d.R0) *
      Assn.block pScr B
  post := fun d args r =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pScr : ℕ),
      let B := d.ro.B
      let adhS := (d.bagY ∩ d.bagX).sort (· ≤ ·)
      let R1 := orSubAdjRel adhS (d.bagX.sort (· ≤ ·)) d.profX (d.bagY.sort (· ≤ ·)) d.bagX.card d.R0 adhS.length
      ⌜args = [pCfg, d.yIdx, pProfY, pScr] ∧ r = 0⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list (d.addrs.pProfFlat + d.xIdx * (B * B)) d.profX *
      Assn.list pProfY (encodeBoolMat d.bagY.card R1) *
      Assn.block pScr B

theorem refProfOrParent_meets {ws : ℕ} {prog : Program} {f innerP : ℕ} {Ka Ko : ℕ}
    (hf : prog.procs[f]? = some (refProfOrParent innerP))
    (hinn : Meets ws prog innerP ((refProfOrParentInnerSpec ws).withCost fun d _ =>
      let adhS := (d.bagY ∩ d.bagX).sort (· ≤ ·)
      Ka * (d.ro.B + 1) +
        Ko * (adhS.length * ((adhS.length + 1) * ((d.bagX.sort (· ≤ ·)).length + (d.bagY.sort (· ≤ ·)).length + 1)) + 1) +
        80)) :
    Meets ws prog f ((refProfOrParentSpec ws).withCost fun d _ =>
      let adhS := (d.bagY ∩ d.bagX).sort (· ≤ ·)
      Ka * (d.ro.B + 1) +
        Ko * (adhS.length * ((adhS.length + 1) * ((d.bagX.sort (· ≤ ·)).length + (d.bagY.sort (· ≤ ·)).length + 1)) + 1) +
        140) := by
  sep_enter d with hB_pos hx_cap hy_cap hyx_ne hpar_l hbl_l hbag_l hpar_y
    hbx_B hby_B hblX hblY hbagX hbagY hprofX_l hpPx_ws hws
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro)
  sep_words
  have hpCfg_end : pCfg + 16 ≤ 2 ^ ws := by have := hwords (by simp [refDfsCfgList]); simp [refDfsCfgList] at this; wr_omega
  sep_apply (show Assn.list pCfg (refDfsCfgList d.ro d.addrs) =
    Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] from rfl)
  sep_step; subst cap
  sep_step; subst B
  sep_step; subst pPar
  sep_step; subst pBagLen
  sep_step; subst pBag
  sep_step; subst pProfFlat
  sep_apply (show Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] =
    Assn.list pCfg (refDfsCfgList d.ro d.addrs) from rfl)
  have hUnused :
      Assn.list pCfg (refDfsCfgList d.ro d.addrs) * Assn.list d.addrs.pLeft d.ro.leftList *
      Assn.list d.addrs.pRight d.ro.rightList * Assn.list d.addrs.pEdges d.ro.edgesFlat *
      Assn.list d.addrs.pClState d.ro.clStateFlat * Assn.list d.addrs.pInX d.ro.inX =
      flatFrameAtom (Assn.list pCfg (refDfsCfgList d.ro d.addrs) * Assn.list d.addrs.pLeft d.ro.leftList *
        Assn.list d.addrs.pRight d.ro.rightList * Assn.list d.addrs.pEdges d.ro.edgesFlat *
        Assn.list d.addrs.pClState d.ro.clStateFlat * Assn.list d.addrs.pInX d.ro.inX) := by rw [flatFrameAtom_def]
  sep_apply hUnused
  sep_step from d
  sep_apply hUnused.symm
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro).symm
  sep_step

private theorem refProfInitParentCore_meets {ws : ℕ} {prog : Program} {f copyEdgesP orParP : ℕ}
    {Kc Ka Ko : ℕ}
    (hf : prog.procs[f]? = some (refProfInitParent copyEdgesP orParP))
    (hce : Meets ws prog copyEdgesP ((refProfCopyEdgesSpec ws).withCost fun d _ =>
      Kc * (d.bagY.card * (d.bagY.card + 1) + 1) + 80))
    (hop : Meets ws prog orParP ((refProfOrParentSpec ws).withCost fun d _ =>
      let adhS := (d.bagY ∩ d.bagX).sort (· ≤ ·)
      Ka * (d.ro.B + 1) +
        Ko * (adhS.length * ((adhS.length + 1) * ((d.bagX.sort (· ≤ ·)).length + (d.bagY.sort (· ≤ ·)).length + 1)) + 1) +
        140)) :
    Meets ws prog f ((refProfInitParentCoreSpec ws).withCost fun d _ =>
      (Kc + Ka + 3 * Ko + 270) * (d.ro.B * (d.ro.B * (d.ro.B + 1) + 1) + 1)) := by
  sep_enter d with hB_pos hx_cap hy_cap hyx_ne hpar_l hbl_l hbag_l hedges_l hpar_y
    hbx_B hby_B hblX hblY hbagX hbagY hdp_eq hprofX_l hpPx_ws hws
  sep_words
  sep_step from d
  sep_step from d
  wr_set B := d.ro.B
  wr_set U := B * (B * (B + 1) + 1) + 1
  have hadhY_le_B : (d.bagY ∩ d.bagX).card ≤ B :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) hby_B
  have hC1 : d.bagY.card * (d.bagY.card + 1) + 1 ≤ U := by
    have h1 : d.bagY.card * (d.bagY.card + 1) ≤ B * (B + 1) := Nat.mul_le_mul hby_B (by wr_omega)
    have h2 : B * (B + 1) ≤ B * (B * (B + 1) + 1) :=
      Nat.mul_le_mul_left B (by have := Nat.le_mul_of_pos_left (B + 1) hB_pos; wr_omega)
    dsimp only [U]; wr_omega
  have hC2 : B + 1 ≤ U := by
    have : B ≤ B * (B * (B + 1) + 1) := Nat.le_mul_of_pos_right B (by wr_omega); dsimp only [U]; wr_omega
  have hC3 : ((d.bagY ∩ d.bagX).sort (· ≤ ·)).length *
      ((((d.bagY ∩ d.bagX).sort (· ≤ ·)).length + 1) *
        ((d.bagX.sort (· ≤ ·)).length + (d.bagY.sort (· ≤ ·)).length + 1)) + 1 ≤ 3 * U := by
    rw [Finset.length_sort, Finset.length_sort, Finset.length_sort]
    have h2 : (d.bagY ∩ d.bagX).card * (((d.bagY ∩ d.bagX).card + 1) * (d.bagX.card + d.bagY.card + 1)) ≤
        B * ((B + 1) * (2 * B + 1)) := Nat.mul_le_mul hadhY_le_B (Nat.mul_le_mul (by wr_omega) (by wr_omega))
    have h3 : (B + 1) * (2 * B + 1) ≤ 3 * (B * (B + 1) + 1) := by
      have : (B + 1) * (2 * B + 1) = 2 * (B * (B + 1)) + B + 1 := by ring
      have : B ≤ B * (B + 1) := Nat.le_mul_of_pos_right B (by wr_omega)
      wr_omega
    have h4 := Nat.mul_le_mul_left B h3
    have h5 : B * (3 * (B * (B + 1) + 1)) = 3 * (B * (B * (B + 1) + 1)) := by ring
    dsimp only [U]; wr_omega
  have htot : Kc * (d.bagY.card * (d.bagY.card + 1) + 1) + 80 +
      (Ka * (B + 1) + Ko * (((d.bagY ∩ d.bagX).sort (· ≤ ·)).length *
        ((((d.bagY ∩ d.bagX).sort (· ≤ ·)).length + 1) *
          ((d.bagX.sort (· ≤ ·)).length + (d.bagY.sort (· ≤ ·)).length + 1)) + 1) + 140) + 30 ≤
      (Kc + Ka + 3 * Ko + 270) * U := by
    have m1 := Nat.mul_le_mul_left Kc hC1
    have m2 := Nat.mul_le_mul_left Ka hC2
    have m3 := Nat.mul_le_mul_left Ko hC3
    have hs : (Kc + Ka + 3 * Ko + 270) * U = Kc * U + Ka * U + Ko * (3 * U) + 270 * U := by ring
    dsimp only [U] at m1 m2 m3 hs ⊢; wr_omega
  sep_step

theorem refProfInitParent_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f copyEdgesP orParP : ℕ} {Kc Ka Ko : ℕ}
    (hf : prog.procs[f]? = some (refProfInitParent copyEdgesP orParP))
    (hce : Meets ws prog copyEdgesP ((refProfCopyEdgesSpec ws).withCost fun d _ =>
      Kc * (d.bagY.card * (d.bagY.card + 1) + 1) + 80))
    (hop : Meets ws prog orParP ((refProfOrParentSpec ws).withCost fun d _ =>
      let adhS := (d.bagY ∩ d.bagX).sort (· ≤ ·)
      Ka * (d.ro.B + 1) +
        Ko * (adhS.length * ((adhS.length + 1) * ((d.bagX.sort (· ≤ ·)).length + (d.bagY.sort (· ≤ ·)).length + 1)) + 1) +
        140)) :
    Meets ws prog f ((refProfInitParentSpec (V := V) ws).withCost fun d _ =>
      (Kc + Ka + 3 * Ko + 270) * (d.ro.B * (d.ro.B * (d.ro.B + 1) + 1) + 1)) := by
  obtain ⟨body, hbody, hcore⟩ := refProfInitParentCore_meets hf hce hop
  refine ⟨body, hbody, fun d args => ?_⟩
  simp only [Spec.withCost, refProfInitParentSpec]
  refine Tri.mono_pre (P := fun ρ =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, d.nid d.y, pProfY, pScr] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.profFlat.length = d.ro.cap * (d.ro.B * d.ro.B) ∧
        d.AT.tree.parent d.y = some d.x ∧
        ProfRowValid d.G d.VG d.X d.AT d.ro.B d.profFlat d.nid d.x ∧
        d.addrs.pProfFlat + d.nid d.x * (d.ro.B * d.ro.B) < 2 ^ ws⌝ *
      (⌜ρ = argRegs args⌝ *
        (RefDfsROHeap pCfg d.addrs d.ro *
          Assn.list (d.addrs.pProfFlat + d.nid d.x * (d.ro.B * d.ro.B))
            ((flatRow d.profFlat (d.ro.B * d.ro.B) (d.nid d.x)).take ((d.AT.bag d.x).card * (d.AT.bag d.x).card)) *
          Assn.block pProfY ((d.AT.bag d.y).card * (d.AT.bag d.y).card) *
          Assn.block pScr d.ro.B *
          $ (((Kc + Ka + 3 * Ko + 270) * (d.ro.B * (d.ro.B * (d.ro.B + 1) + 1) + 1) : ℕ) : ℤ))))
    ?_ ?_
  · refine Tri.exists_pre fun pCfg => Tri.exists_pre fun pProfY => Tri.exists_pre fun pScr =>
      Tri.pure_pre fun ⟨hargs, hV, hprof_len, hpy, hpx, hpPx_ws⟩ => ?_
    rcases hV with ⟨hpar_l, _, _, hbl_l, hbag_l, hedges_l, _, _, _, _, hnid_inj, hnid_lt, hbag_B, _,
      hbl_ok, hbag_ok, hedges_ok, hpar_ok, _, _, hws⟩
    let R0 : ℕ → ℕ → Bool := fun i j =>
      let bs := (d.AT.bag d.y).sort (· ≤ ·)
      decide (i < bs.length ∧ j < bs.length ∧ s(bs.getD i 0, bs.getD j 0) ∈ d.AT.edges d.y)
    let profX := (flatRow d.profFlat (d.ro.B * d.ro.B) (d.nid d.x)).take ((d.AT.bag d.x).card * (d.AT.bag d.x).card)
    let dc : RefInitParCoreIn := ⟨d.ro, d.addrs, d.nid d.x, d.nid d.y, d.AT.bag d.x, d.AT.bag d.y, profX, R0⟩
    have hB_pos : 1 ≤ d.ro.B := by dsimp only [RefDfsROData.B]; wr_omega
    have hyx_ne : d.nid d.y ≠ d.nid d.x := fun heq => by
      have h1 := hnid_inj heq; have hd := d.AT.tree.depth_eq_succ_of_parent hpy; rw [h1] at hd; wr_omega
    have hpar_y : d.ro.parList.getD (d.nid d.y) d.ro.cap = d.nid d.x := by
      have h := hpar_ok d.y; rw [hpy] at h; exact h
    have hdp_eq : densePrefixMat (flatRow d.ro.edgesFlat (d.ro.B * d.ro.B) (d.nid d.y)) d.ro.B (d.AT.bag d.y).card =
        encodeBoolMat ((d.AT.bag d.y).sort (· ≤ ·)).length R0 := by
      rw [hedges_ok d.y, densePrefixMat_bagEdges_eq d.hAT d.y (hbag_B d.y), Finset.length_sort]
      apply encodeBoolMat_congr; intro i hi j hj; simp [R0, Finset.length_sort]
    have hprofX_l : profX.length = (d.AT.bag d.x).card * (d.AT.bag d.x).card := by
      rw [List.length_take, flatRow_length hprof_len (hnid_lt d.x)]
      exact Nat.min_eq_left (Nat.mul_le_mul (hbag_B d.x) (hbag_B d.x))
    have hadh_eq : d.AT.bag d.y ∩ d.AT.bag d.x = d.AT.adhesion d.y := by unfold RootedTD.adhesion; rw [hpy]
    refine ((hcore dc args).mono_pre ?_).mono_post ?_
    · intro ρ
      simp only [Spec.withCost, refProfInitParentCoreSpec]
      refine Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le ?_ le_rfl)
      refine le_trans ?_ (le_iSup _ pCfg)
      refine le_trans ?_ (le_iSup _ pProfY)
      refine le_trans ?_ (le_iSup _ pScr)
      simp only [mul_assoc]
      exact Assn.le_pure_mul ⟨hargs, hB_pos, hnid_lt d.x, hnid_lt d.y, hyx_ne, hpar_l, hbl_l, hbag_l, hedges_l,
        hpar_y, hbag_B d.x, hbag_B d.y, hbl_ok d.x, hbl_ok d.y, hbag_ok d.x, hbag_ok d.y, hdp_eq, hprofX_l,
        hpPx_ws, by dsimp only [dc]; wr_omega⟩ le_rfl
    · intro r ρ
      simp only [Spec.withCost, refProfInitParentCoreSpec]
      refine iSup_le fun p1 => iSup_le fun p2 => iSup_le fun p3 => ?_
      rw [mul_assoc, mul_assoc, mul_assoc, Assn.pure_mul_le]
      rintro ⟨hargs', hr⟩
      wr_set adhS := (d.AT.bag d.y ∩ d.AT.bag d.x).sort (· ≤ ·)
      wr_set R1 := orSubAdjRel adhS ((d.AT.bag d.x).sort (· ≤ ·)) profX ((d.AT.bag d.y).sort (· ≤ ·)) (d.AT.bag d.x).card R0 adhS.length
      have hR1_ok : ∀ i < (d.AT.bag d.y).card, ∀ j < (d.AT.bag d.y).card, i ≠ j →
          R1 i j = parentProfInitRel d.G d.VG d.X d.AT d.x d.y i j := fun i hi j hj hne => by
        dsimp only [R1, adhS]; rw [hadh_eq]
        exact parentProf_or_eq_offdiag hpy hpx i (by rw [Finset.length_sort]; exact hi)
          j (by rw [Finset.length_sort]; exact hj) hne
      refine le_trans ?_ (le_iSup _ p1)
      refine le_trans ?_ (le_iSup _ p2)
      refine le_trans ?_ (le_iSup _ p3)
      refine le_trans ?_ (le_iSup _ R1)
      simp only [mul_assoc]
      exact Assn.le_pure_mul ⟨hargs', hr, hR1_ok⟩ (le_of_eq (by ac_rfl))
  · intro ρ
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun p1 => le_trans ?_ (le_iSup _ p1)
    refine iSup_le fun p2 => le_trans ?_ (le_iSup _ p2)
    refine iSup_le fun p3 => le_trans ?_ (le_iSup _ p3)
    exact le_of_eq (by ac_rfl)

end RefComputeProf

end MinorDecomp.Dyn
