module

public import MinorDecomp.Lean.SBDSplit
import MinorDecomp.Wram.FastArithHook

/-!
# Family splitting on dynamic superbranch decompositions (Korhonen, Lemma 8.3)

This file implements and verifies **Korhonen, Lemma 8.3 (`lem:superbdsplittingalgo`)** from
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1, Section 8.2:

* `sbdSplitFamily` (**Lemma 8.3**): given an internal node `t` and a CSR family `(off, edges)` of
  `numParts` pairwise disjoint edge subsets `C_0, …, C_{numParts-1} ⊆ E(torso(t))` whose resulting
  central degree is at least `3`, iterates `sbdSplit` (Lemma 8.2) over every part with `|C_i| ≥ 2`,
  recording the newly created internal node `nodeOut[i]` (or `t` when `|C_i| < 2`). Proves
  `SuperbranchDecomp.IsSplitFamilyOf` in deterministic time
  `O(edgeSetWork S.hg edges + numParts + 1) ≤ O((|E(torso(t))| + 1) · (adhsize(𝒯) + 1))`.

Lemma 8.4 is in `SBDSplitPartition.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure CSR helpers and separation-logic list slicing -/

/-- Slice `i` of a CSR-encoded family `(off, edges)` (`0 ≤ i < numParts`). -/
def csrSlice (off edges : List ℕ) (i : ℕ) : List ℕ :=
  (edges.drop (off.getD i 0)).take (off.getD (i + 1) 0 - off.getD i 0)

/-- Well-formedness of CSR offsets `off` of length `numParts + 1` indexing `edges`. -/
def ValidCSROff (off edges : List ℕ) (numParts : ℕ) : Prop :=
  off.length = numParts + 1 ∧
  off.getD 0 0 = 0 ∧
  off.getD numParts 0 = edges.length ∧
  ∀ i < numParts, off.getD i 0 ≤ off.getD (i + 1) 0

lemma validCSROff_le_len {off edges : List ℕ} {numParts : ℕ}
    (h : ValidCSROff off edges numParts) :
    ∀ i ≤ numParts, off.getD i 0 ≤ edges.length := by
  intro i hi
  have hmono : ∀ a b, a ≤ b → b ≤ numParts → off.getD a 0 ≤ off.getD b 0 := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m hle ih => exact le_trans (ih (by wr_omega)) (h.2.2.2 m (by wr_omega))
  exact le_trans (hmono i numParts hi le_rfl) (le_of_eq h.2.2.1)

lemma csrSlice_length {off edges : List ℕ} {numParts : ℕ}
    (h : ValidCSROff off edges numParts) {i : ℕ} (hi : i < numParts) :
    (csrSlice off edges i).length = off.getD (i + 1) 0 - off.getD i 0 := by
  unfold csrSlice
  have hle1 := h.2.2.2 i hi
  have hle2 := validCSROff_le_len h (i + 1) (by wr_omega)
  rw [List.length_take, List.length_drop]
  wr_omega

lemma csrSlice_mem_edges {off edges : List ℕ} {i e : ℕ} (he : e ∈ csrSlice off edges i) :
    e ∈ edges :=
  List.mem_of_mem_drop (List.mem_of_mem_take he)

lemma csrSlice_nodup {off edges : List ℕ} (hnd : edges.Nodup) (i : ℕ) :
    (csrSlice off edges i).Nodup :=
  hnd.drop.take

lemma csrSlice_disjoint {off edges : List ℕ} {numParts : ℕ}
    (h : ValidCSROff off edges numParts) (hnd : edges.Nodup)
    {i j : ℕ} (hi : i < numParts) (hj : j < numParts) (hne : i ≠ j) :
    Disjoint (csrSlice off edges i).toFinset (csrSlice off edges j).toFinset := by
  have hmono : ∀ a b, a ≤ b → b ≤ numParts → off.getD a 0 ≤ off.getD b 0 := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans (ih (by wr_omega)) (h.2.2.2 m (by wr_omega))
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [List.mem_toFinset] at h1 h2
  have hget : ∀ k (hk : k < numParts), e ∈ csrSlice off edges k →
      ∃ (idx : ℕ) (hidx : idx < edges.length), off.getD k 0 ≤ idx ∧ idx < off.getD (k + 1) 0 ∧ edges[idx]'hidx = e := by
    intro k hk hmem
    obtain ⟨r, hr, heq⟩ := List.mem_iff_getElem.mp hmem
    have hlen := csrSlice_length h hk
    have hk_le := validCSROff_le_len h (k + 1) (by wr_omega)
    have hidx : off.getD k 0 + r < edges.length := by wr_omega
    refine ⟨off.getD k 0 + r, hidx, by wr_omega, by wr_omega, ?_⟩
    rw [← heq]; simp [csrSlice]
  obtain ⟨p, hp, hp1, hp2, hpe⟩ := hget i hi h1
  obtain ⟨q, hq, hq1, hq2, hqe⟩ := hget j hj h2
  have hpq : p = q := by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    exact congrArg Fin.val (hinj (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) (hpe.trans hqe.symm))
  subst hpq
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hmono (i + 1) j (by wr_omega) (by wr_omega); wr_omega
  · have := hmono (j + 1) i (by wr_omega) (by wr_omega); wr_omega

lemma edges_take_split {off edges : List ℕ} {numParts : ℕ}
    (h : ValidCSROff off edges numParts) {i : ℕ} (hi : i < numParts) :
    edges.take (off.getD (i + 1) 0) = edges.take (off.getD i 0) ++ csrSlice off edges i := by
  have hle1 := h.2.2.2 i hi
  have hle2 := validCSROff_le_len h (i + 1) (by wr_omega)
  apply List.ext_getElem
  · rw [List.length_append, List.length_take, List.length_take, csrSlice_length h hi]; wr_omega
  · intro idx h1 h2
    have hlt_len : (edges.take (off.getD i 0)).length = off.getD i 0 := by
      rw [List.length_take]; exact Nat.min_eq_left (le_trans hle1 hle2)
    by_cases hlt : idx < off.getD i 0
    · rw [List.getElem_append_left (by wr_omega)]
      simp only [List.getElem_take]
    · rw [List.getElem_append_right (by wr_omega)]
      simp only [hlt_len, csrSlice, List.getElem_take, List.getElem_drop]
      congr 1; wr_omega

/-- Slice `Assn.list p xs` into prefix `[0, lo)`, middle `[lo, hi)`, and suffix `[hi, |xs|)`. -/
lemma assn_list_slice (p : ℕ) (xs : List ℕ) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ xs.length) :
    Assn.list p xs =
      Assn.list p (xs.take lo) *
      Assn.list (p + lo) ((xs.drop lo).take (hi - lo)) *
      Assn.list (p + hi) (xs.drop hi) := by
  have heq : xs = xs.take lo ++ ((xs.drop lo).take (hi - lo) ++ xs.drop hi) := by
    have h1 : (xs.drop lo).take (hi - lo) ++ xs.drop hi = xs.drop lo := by
      have hd : xs.drop hi = (xs.drop lo).drop (hi - lo) := by
        rw [List.drop_drop]; congr 1; wr_omega
      rw [hd, List.take_append_drop]
    rw [h1, List.take_append_drop]
  conv_lhs => rw [heq]
  rw [Assn.list_append, Assn.list_append, List.length_take, Nat.min_eq_left (le_trans hlo hhi),
    List.length_take, List.length_drop, Nat.min_eq_left (by wr_omega), Nat.add_assoc,
    show lo + (hi - lo) = hi by wr_omega, mul_assoc]

/-- Slice `Assn.list p xs` into prefix `[0, lo)`, middle `csrSlice off xs i`, and suffix `[hi, |xs|)`. -/
lemma assn_list_csrSlice (p : ℕ) {off xs : List ℕ} {numParts : ℕ}
    (hCSR : ValidCSROff off xs numParts) {i : ℕ} (hi : i < numParts) :
    Assn.list p xs =
      Assn.list p (xs.take (off.getD i 0)) *
      Assn.list (p + off.getD i 0) (csrSlice off xs i) *
      Assn.list (p + off.getD (i + 1) 0) (xs.drop (off.getD (i + 1) 0)) :=
  assn_list_slice p xs (hCSR.2.2.2 i hi) (validCSROff_le_len hCSR (i + 1) (by wr_omega))
def csrCntGe2 (off edges : List ℕ) (i : ℕ) : ℕ :=
  ((List.range i).filter fun j => decide (2 ≤ (csrSlice off edges j).length)).length

def csrSumLenGe2 (off edges : List ℕ) (i : ℕ) : ℕ :=
  ((List.range i).map fun j =>
    if 2 ≤ (csrSlice off edges j).length then (csrSlice off edges j).length else 0).sum

def csrSumIncGe2 (H : HGraph ℕ ℕ) (off edges : List ℕ) (i : ℕ) : ℕ :=
  ((List.range i).map fun j =>
    if 2 ≤ (csrSlice off edges j).length then
      ((csrSlice off edges j).map fun e => (H.inc e).card).sum
    else 0).sum

lemma csrCntGe2_zero (off edges : List ℕ) : csrCntGe2 off edges 0 = 0 := rfl
lemma csrSumLenGe2_zero (off edges : List ℕ) : csrSumLenGe2 off edges 0 = 0 := rfl

lemma csrCntGe2_succ (off edges : List ℕ) (i : ℕ) :
    csrCntGe2 off edges (i + 1) =
      csrCntGe2 off edges i + if 2 ≤ (csrSlice off edges i).length then 1 else 0 := by
  unfold csrCntGe2
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : 2 ≤ (csrSlice off edges i).length <;> simp [h]

lemma csrSumLenGe2_succ (off edges : List ℕ) (i : ℕ) :
    csrSumLenGe2 off edges (i + 1) =
      csrSumLenGe2 off edges i +
        if 2 ≤ (csrSlice off edges i).length then (csrSlice off edges i).length else 0 := by
  unfold csrSumLenGe2; simp [List.range_succ]

lemma csrSumIncGe2_succ (H : HGraph ℕ ℕ) (off edges : List ℕ) (i : ℕ) :
    csrSumIncGe2 H off edges (i + 1) =
      csrSumIncGe2 H off edges i +
        if 2 ≤ (csrSlice off edges i).length then
          ((csrSlice off edges i).map fun e => (H.inc e).card).sum
        else 0 := by
  unfold csrSumIncGe2; simp [List.range_succ]

lemma csrCntGe2_le_i (off edges : List ℕ) (i : ℕ) : csrCntGe2 off edges i ≤ i := by
  unfold csrCntGe2; exact (List.length_filter_le _ _).trans (by simp)

lemma csrCntGe2_le_sumLen (off edges : List ℕ) (i : ℕ) :
    csrCntGe2 off edges i ≤ csrSumLenGe2 off edges i := by
  induction i with
  | zero => simp [csrCntGe2, csrSumLenGe2]
  | succ i ih =>
    rw [csrCntGe2_succ, csrSumLenGe2_succ]
    split_ifs with h <;> wr_omega

lemma csrSumLenGe2_le_off {off edges : List ℕ} {numParts : ℕ}
    (h : ValidCSROff off edges numParts) :
    ∀ i ≤ numParts, csrSumLenGe2 off edges i ≤ off.getD i 0 := by
  intro i hi
  induction i with
  | zero => simp [csrSumLenGe2]
  | succ i ih =>
    rw [csrSumLenGe2_succ, csrSlice_length h (by wr_omega)]
    have hle := h.2.2.2 i (by wr_omega)
    have ih' := ih (by wr_omega)
    split_ifs <;> wr_omega

lemma csrSumIncGe2_le_take (H : HGraph ℕ ℕ) {off edges : List ℕ} {numParts : ℕ}
    (h : ValidCSROff off edges numParts) :
    ∀ i ≤ numParts, csrSumIncGe2 H off edges i ≤
      ((edges.take (off.getD i 0)).map fun e => (H.inc e).card).sum := by
  intro i hi
  induction i with
  | zero => simp [csrSumIncGe2]
  | succ i ih =>
    rw [csrSumIncGe2_succ, edges_take_split h (by wr_omega), List.map_append, List.sum_append]
    have ih' := ih (by wr_omega)
    split_ifs <;> wr_omega

lemma csrSumLen_sub_cnt_mono (off edges : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    csrSumLenGe2 off edges a - csrCntGe2 off edges a ≤
      csrSumLenGe2 off edges b - csrCntGe2 off edges b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [csrSumLenGe2_succ, csrCntGe2_succ]
    have hle := csrCntGe2_le_sumLen off edges m
    split_ifs with h <;> wr_omega

lemma csrSum_drop_work (H : HGraph ℕ ℕ) {off edges : List ℕ} {numParts : ℕ}
    (h : ValidCSROff off edges numParts) {i : ℕ} (hi : i < numParts) :
    ((edges.drop (off.getD i 0)).map fun e => (H.inc e).card + 1).sum =
      ((csrSlice off edges i).map fun e => (H.inc e).card + 1).sum +
      ((edges.drop (off.getD (i + 1) 0)).map fun e => (H.inc e).card + 1).sum := by
  have hle1 := h.2.2.2 i hi
  have hle2 := validCSROff_le_len h (i + 1) (by wr_omega)
  have hsplit : edges.drop (off.getD i 0) =
      csrSlice off edges i ++ edges.drop (off.getD (i + 1) 0) := by
    unfold csrSlice
    have hd : edges.drop (off.getD (i + 1) 0) =
        (edges.drop (off.getD i 0)).drop (off.getD (i + 1) 0 - off.getD i 0) := by
      rw [List.drop_drop]; congr 1; wr_omega
    rw [hd, List.take_append_drop]
  rw [hsplit, List.map_append, List.sum_append]

/-! ## Pure mathematical step: preserving `edgeSide` and `adh` across `IsSplitOf` -/

/-- `S.nDeg.getD x.1 0` equals the degree of `x` in `S.activeTree`. -/
lemma sbd_node_deg_eq {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) (x : S.ActiveNode) :
    S.nDeg.getD x.1 0 = S.activeTree.degree x := by
  have hdll := hV.node_dll x.1 x.2.1 x.2.2
  have hnd_h : (S.nodeHalfEdges x.1).Nodup := hdll.1.nodup
  let toNbr : ℕ → S.ActiveNode := fun h =>
    if hh : h ∈ S.nodeHalfEdges x.1 then
      have hact := (hdll.2.2.1 h).mp hh
      have hv := hV.te_valid _ hact.1.1
      have hopp : S.hNode.getD (S.hOpp.getD h 0) 0 < S.nodeNext ∧
          S.nActive.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = 1 := by
        rcases hact.1.2 with heq | heq
        · rw [heq, hv.2.2.2.2.2.1]; exact ⟨hv.2.2.1, hv.2.2.2.1⟩
        · rw [heq, hv.2.2.2.2.2.2.1]; exact ⟨hv.1, hv.2.1⟩
      ⟨S.hNode.getD (S.hOpp.getD h 0) 0, lt_of_lt_of_le hopp.1 hV.nodeNext_le, hopp.2⟩
    else x
  have hbij : (S.nodeHalfEdges x.1).toFinset.image toNbr = S.activeTree.neighborFinset x := by
    ext y
    simp only [Finset.mem_image, List.mem_toFinset, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have hact := (hdll.2.2.1 h).mp hh
      wr_set te := S.hEdge.getD h 0
      have hv := hV.te_valid te hact.1.1
      have hval : (toNbr h).1 = S.hNode.getD (S.hOpp.getD h 0) 0 := by dsimp only [toNbr]; rw [dite_eq_left hh]
      rcases hact.1.2 with heq | heq
      · have hu : S.hNode.getD (2 * te) 0 = x.1 := by rw [← heq]; exact hact.2
        have hv' : S.hNode.getD (2 * te + 1) 0 = (toNbr h).1 := by rw [hval, heq, hv.2.2.2.2.2.1]
        exact ⟨fun h0 => hv.2.2.2.2.1 (hu.trans ((congrArg Subtype.val h0).trans hv'.symm)),
          te, hact.1.1, Or.inl ⟨hu, hv'⟩⟩
      · have hv0 : S.hNode.getD (2 * te + 1) 0 = x.1 := by rw [← heq]; exact hact.2
        have hu' : S.hNode.getD (2 * te) 0 = (toNbr h).1 := by rw [hval, heq, hv.2.2.2.2.2.2.1]
        exact ⟨fun h0 => hv.2.2.2.2.1 (hu'.trans ((congrArg Subtype.val h0).symm.trans hv0.symm)),
          te, hact.1.1, Or.inr ⟨hu', hv0⟩⟩
    · rintro ⟨_, te, hte, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · have h2t : 2 * te ∈ S.nodeHalfEdges x.1 := by
          rw [hdll.2.2.1]; refine ⟨⟨?_, Or.inl ?_⟩, hu⟩
          · rw [(hV.te_valid te hte).2.2.2.2.2.2.2.1]; exact hte
          · rw [(hV.te_valid te hte).2.2.2.2.2.2.2.1]
        refine ⟨2 * te, h2t, Subtype.ext ?_⟩
        have hval : (toNbr (2 * te)).1 = S.hNode.getD (S.hOpp.getD (2 * te) 0) 0 := by dsimp only [toNbr]; rw [dite_eq_left h2t]
        rw [hval, (hV.te_valid te hte).2.2.2.2.2.1, hv]
      · have h2t : 2 * te + 1 ∈ S.nodeHalfEdges x.1 := by
          rw [hdll.2.2.1]; refine ⟨⟨?_, Or.inr ?_⟩, hv⟩
          · rw [(hV.te_valid te hte).2.2.2.2.2.2.2.2]; exact hte
          · rw [(hV.te_valid te hte).2.2.2.2.2.2.2.2]
        refine ⟨2 * te + 1, h2t, Subtype.ext ?_⟩
        have hval : (toNbr (2 * te + 1)).1 = S.hNode.getD (S.hOpp.getD (2 * te + 1) 0) 0 := by dsimp only [toNbr]; rw [dite_eq_left h2t]
        rw [hval, (hV.te_valid te hte).2.2.2.2.2.2.1, hu]
  have hinj_nbr : Set.InjOn toNbr (S.nodeHalfEdges x.1).toFinset := by
    intro h₁ hh₁ h₂ hh₂ heq
    rw [Finset.mem_coe, List.mem_toFinset] at hh₁ hh₂
    have hval := congrArg Subtype.val heq
    dsimp only [toNbr] at hval
    rw [dite_eq_left hh₁, dite_eq_left hh₂] at hval
    exact hdll.2.2.2 h₁ hh₁ h₂ hh₂ hval
  rw [← hdll.2.1, ← List.toFinset_card_of_nodup hnd_h,
    ← Finset.card_image_of_injOn hinj_nbr, hbij, SimpleGraph.card_neighborFinset_eq_degree]

/-- For an `IsContractedOf 𝒯 𝒯' tC tR t π`, any node `x' ≠ tC, tR` has the same degree in `𝒯'` as
`π x'` has in `𝒯`. -/
lemma isContractedOf_deg_eq {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} {𝒯 𝒯' : SuperbranchDecomp G} {tC tR : 𝒯'.ι} {t : 𝒯.ι}
    {π : 𝒯'.ι → 𝒯.ι} (hc : SuperbranchDecomp.IsContractedOf 𝒯 𝒯' tC tR t π)
    {x' : 𝒯'.ι} (h1 : x' ≠ tC) (h2 : x' ≠ tR) :
    𝒯.tree.degree (π x') = 𝒯'.tree.degree x' := by
  have hcg : IsContractedGraph 𝒯'.tree 𝒯.tree tC tR t π :=
    ⟨hc.adj_uv, hc.map_u, hc.map_v, hc.map_surj, hc.map_inj_outside, hc.adj_iff⟩
  have hpx_ne_t : π x' ≠ t := fun h => by
    rcases (hcg.map_eq_w_iff x').mp h with rfl | rfl; exact h1 rfl; exact h2 rfl
  have himg : (𝒯'.tree.neighborFinset x').image π = 𝒯.tree.neighborFinset (π x') := by
    ext y
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨y', hy', rfl⟩
      have hne : π x' ≠ π y' := fun heq => by
        rcases hc.map_inj_outside x' y' heq with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hy'.ne rfl
        · exact h1 rfl
        · exact h2 rfl
      exact hcg.adj_of_ne hy' hne
    · intro hy
      obtain ⟨y', rfl⟩ := hc.map_surj y
      rcases (hc.adj_iff x' y').mp hy with ⟨hxy', _⟩ | ⟨hpx, _, _⟩ | ⟨hpy, hux | hvx, _⟩
      · exact ⟨y', hxy', rfl⟩
      · exact (hpx_ne_t hpx).elim
      · exact ⟨tC, hux.symm, hc.map_u.trans hpy.symm⟩
      · exact ⟨tR, hvx.symm, hc.map_v.trans hpy.symm⟩
  have hinj : Set.InjOn π (𝒯'.tree.neighborFinset x' : Set 𝒯'.ι) := by
    intro y₁ hy₁ y₂ hy₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
    rcases hc.map_inj_outside y₁ y₂ heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (IsContractedGraph.no_common_nbr (𝒯'.isTree_of_nonempty ⟨y₁⟩) hc.adj_uv hy₁.symm hy₂.symm).elim
    · exact (IsContractedGraph.no_common_nbr (𝒯'.isTree_of_nonempty ⟨y₁⟩) hc.adj_uv hy₂.symm hy₁.symm).elim
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← himg, Finset.card_image_of_injOn hinj]

/-- Across a single split `IsSplitOf 𝒯' 𝒯 t C tC tR π`, every neighbor `s'` of `tR` other than
`tC` has `𝒯'.edgeSide s' tR = 𝒯.edgeSide (π s') t`. -/
lemma isSplitOf_edgeSide_preserved {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} {𝒯' 𝒯 : SuperbranchDecomp G} {t : 𝒯.ι} {C : Finset 𝒯.ι}
    {tC tR : 𝒯'.ι} {π : 𝒯'.ι → 𝒯.ι}
    (hSp : SuperbranchDecomp.IsSplitOf 𝒯' 𝒯 t C tC tR π)
    {s' : 𝒯'.ι} (hs' : 𝒯'.tree.Adj tR s') (hne : s' ≠ tC) :
    𝒯'.edgeSide s' tR = 𝒯.edgeSide (π s') t := by
  have hc := hSp.contracted
  have hcg : IsContractedGraph 𝒯'.tree 𝒯.tree tC tR t π :=
    ⟨hc.adj_uv, hc.map_u, hc.map_v, hc.map_surj, hc.map_inj_outside, hc.adj_iff⟩
  have hne_pi : π tR ≠ π s' := by
    intro heq
    rcases (hcg.map_eq_w_iff s').mp (heq.symm.trans hc.map_v) with rfl | rfl
    · exact hne rfl
    · exact hs'.ne rfl
  ext e
  rw [𝒯'.mem_edgeSide, 𝒯.mem_edgeSide]
  constructor
  · rintro ⟨he, hbr⟩
    let ℓ' := 𝒯'.lmap.symm ⟨e, he⟩
    have hℓ'neC : ℓ'.1 ≠ tC := fun h => by have := hc.deg_u; have := ℓ'.2; rw [h] at this; wr_omega
    have hℓ'neR : ℓ'.1 ≠ tR := fun h => by have := hc.deg_v; have := ℓ'.2; rw [h] at this; wr_omega
    have hdeg_pi : 𝒯.tree.degree (π ℓ'.1) ≤ 1 := by rw [isContractedOf_deg_eq hc hℓ'neC hℓ'neR]; exact ℓ'.2
    have hval_pi : 𝒯.leafVal (π ℓ'.1) hdeg_pi = e := by
      rw [hc.leaf_eq ℓ'.1 ℓ'.2 hdeg_pi]
      change (𝒯'.lmap (𝒯'.lmap.symm ⟨e, he⟩)).1 = e; simp
    have hsymm_eq : (𝒯.lmap.symm ⟨e, he⟩).1 = π ℓ'.1 := by
      have : 𝒯.lmap ⟨π ℓ'.1, hdeg_pi⟩ = ⟨e, he⟩ := Subtype.ext hval_pi
      exact congrArg Subtype.val ((𝒯.lmap.symm_apply_eq).mpr this.symm)
    refine ⟨he, ?_⟩
    rw [hsymm_eq]
    have hmem := (hcg.mem_treeBranch_iff (𝒯'.isTree_of_nonempty ⟨tC⟩) hs' hne_pi ℓ'.1).mpr hbr
    rwa [hc.map_v] at hmem
  · rintro ⟨he, hbr⟩
    let ℓ := 𝒯.lmap.symm ⟨e, he⟩
    obtain ⟨ℓ'x, hℓ'eq⟩ := hc.map_surj ℓ.1
    have hℓ'neC : ℓ'x ≠ tC := fun h => by
      subst h; rw [hc.map_u] at hℓ'eq; have := hSp.deg_t; have := ℓ.2; rw [← hℓ'eq] at this; wr_omega
    have hℓ'neR : ℓ'x ≠ tR := fun h => by
      subst h; rw [hc.map_v] at hℓ'eq; have := hSp.deg_t; have := ℓ.2; rw [← hℓ'eq] at this; wr_omega
    have hℓ'deg : 𝒯'.tree.degree ℓ'x ≤ 1 := by
      rw [← isContractedOf_deg_eq hc hℓ'neC hℓ'neR, hℓ'eq]; exact ℓ.2
    have hval' : 𝒯'.leafVal ℓ'x hℓ'deg = e := by
      rw [← hc.leaf_eq ℓ'x hℓ'deg (hℓ'eq.symm ▸ ℓ.2)]
      have hsub : (⟨π ℓ'x, hℓ'eq.symm ▸ ℓ.2⟩ : {x : 𝒯.ι // 𝒯.tree.degree x ≤ 1}) = ℓ := Subtype.ext hℓ'eq
      change (𝒯.lmap ⟨π ℓ'x, _⟩).1 = e
      rw [hsub]; change (𝒯.lmap (𝒯.lmap.symm ⟨e, he⟩)).1 = e; simp
    have hsymm_eq : (𝒯'.lmap.symm ⟨e, he⟩).1 = ℓ'x := by
      have : 𝒯'.lmap ⟨ℓ'x, hℓ'deg⟩ = ⟨e, he⟩ := Subtype.ext hval'
      exact congrArg Subtype.val ((𝒯'.lmap.symm_apply_eq).mpr this.symm)
    refine ⟨he, ?_⟩
    rw [hsymm_eq]
    have hbr' : π ℓ'x ∈ treeBranch 𝒯.tree (π tR) (π s') := by rwa [hc.map_v, hℓ'eq]
    exact (hcg.mem_treeBranch_iff (𝒯'.isTree_of_nonempty ⟨tC⟩) hs' hne_pi ℓ'x).mp hbr'

/-- Symmetry of `IsSplitOf`: swapping `(tC, tR)` and replacing `C` with `compl C` is also an `IsSplitOf`. -/
lemma isSplitOf_swap {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} {𝒯' 𝒯 : SuperbranchDecomp G} {t : 𝒯.ι} {C : Finset 𝒯.ι}
    {tC tR : 𝒯'.ι} {π : 𝒯'.ι → 𝒯.ι}
    (hSO : SuperbranchDecomp.IsSplitOf 𝒯' 𝒯 t C tC tR π) :
    SuperbranchDecomp.IsSplitOf 𝒯' 𝒯 t ((𝒯.torso t).compl C) tR tC π := by
  have hc := hSO.contracted
  have hc' : SuperbranchDecomp.IsContractedOf 𝒯 𝒯' tR tC t π :=
    ⟨hc.adj_uv.symm, hc.deg_v, hc.deg_u, hc.deg_w, hc.map_v, hc.map_u, hc.map_surj,
     fun x y hxy => by
       rcases hc.map_inj_outside x y hxy with h | h | h
       · exact Or.inl h
       · exact Or.inr (Or.inr h)
       · exact Or.inr (Or.inl h),
     fun x y => by
       rw [hc.adj_iff]
       constructor
       · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2, h3⟩ | ⟨h1, h2 | h2, h3⟩)
         · exact Or.inl ⟨h1, fun h => h2 (h.symm)⟩
         · exact Or.inr (Or.inl ⟨h1, Or.inr h2, h3⟩)
         · exact Or.inr (Or.inl ⟨h1, Or.inl h2, h3⟩)
         · exact Or.inr (Or.inr ⟨h1, Or.inr h2, h3⟩)
         · exact Or.inr (Or.inr ⟨h1, Or.inl h2, h3⟩)
       · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2, h3⟩ | ⟨h1, h2 | h2, h3⟩)
         · exact Or.inl ⟨h1, fun h => h2 (h.symm)⟩
         · exact Or.inr (Or.inl ⟨h1, Or.inr h2, h3⟩)
         · exact Or.inr (Or.inl ⟨h1, Or.inl h2, h3⟩)
         · exact Or.inr (Or.inr ⟨h1, Or.inr h2, h3⟩)
         · exact Or.inr (Or.inr ⟨h1, Or.inl h2, h3⟩),
     hc.leaf_eq, hc.adh_eq⟩
  have hcompl : (𝒯.torso t).compl ((𝒯.torso t).compl C) = C := (𝒯.torso t).compl_compl hSO.C_sub
  exact ⟨hSO.deg_t, Finset.sdiff_subset, hSO.card_compl, by rw [hcompl]; exact hSO.card_C, hc',
    hSO.nbrs_tR, fun s hs hne => by rw [hcompl]; exact hSO.nbrs_tC s hs hne,
    by rw [𝒯'.adh_symm hc.adj_uv, hSO.adh_new]; exact (HGraph.bd_compl _ _).symm⟩

/-- Across a single `IsSplitState S S' t C mapOut`, every unsplit edge `e ∈ S.torsoEdgeSet t \ C`
stays in `S'.torsoEdgeSet t` with the exact same incidence set cardinality, the same opposite
endpoint node ID, and the same `edgeSide` in `toSBD`. -/
lemma isSplitState_unsplit_edge {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ} {C mapOut : List ℕ}
    (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut)
    {hV' : S'.Valid G} {tCN' tN' : S'.ActiveNode} {π : S'.ActiveNode → S.ActiveNode}
    (htCN' : tCN'.1 = S.nodeNext) (htN' : tN'.1 = t)
    (hπ : ∀ x' : S'.ActiveNode, (π x').1 = if x'.1 = S.nodeNext then t else x'.1)
    (hSO : SuperbranchDecomp.IsSplitOf hV'.toSBD hVA.1.toSBD ⟨t, hSp.t_lt, hSp.t_act⟩
      (C.toFinset.image (arenaEdgeNbr hVA.1 ⟨t, hSp.t_lt, hSp.t_act⟩ (by
        by_contra hlt; have h1 := (hVA.1.leaf_flag ⟨t, hSp.t_lt, hSp.t_act⟩).1.mpr (by wr_omega)
        have := hSp.t_int; dsimp only at h1; wr_omega))) tCN' tN' π)
    {e : ℕ} (heT : e ∈ S.torsoEdgeSet t) (heNot : e ∉ C) :
    have ht0 : 2 ≤ S.activeTree.degree ⟨t, hSp.t_lt, hSp.t_act⟩ := hSO.deg_t
    have ht' : 2 ≤ S'.activeTree.degree tN' := by
      by_contra hlt; have h1 := (hV'.leaf_flag tN').1.mpr (by wr_omega)
      have h2 := hSp.nIsLeaf_other t (by have := hVA.1.active_lt t hSp.t_lt hSp.t_act; wr_omega)
      rw [htN', h2] at h1; have := hSp.t_int; wr_omega
    e ∈ S'.torsoEdgeSet t ∧
    (S'.hg.toHGraph.inc e).card = (S.hg.toHGraph.inc e).card ∧
    S'.eToH.getD e 0 = S.eToH.getD e 0 ∧
    (arenaEdgeNbr hV' tN' ht' e).1 = (arenaEdgeNbr hVA.1 ⟨t, hSp.t_lt, hSp.t_act⟩ ht0 e).1 ∧
    hV'.toSBD.edgeSide (arenaEdgeNbr hV' tN' ht' e) tN' =
      hVA.1.toSBD.edgeSide (arenaEdgeNbr hVA.1 ⟨t, hSp.t_lt, hSp.t_act⟩ ht0 e)
        ⟨t, hSp.t_lt, hSp.t_act⟩ := by
  intro ht0 ht'
  have hV := hVA.1
  let t0 : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have hhe : S.eToH.getD e 0 ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD (S.eToH.getD e 0) 0 = e := by
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
    obtain ⟨h', hh', rfl⟩ := heT
    rw [(hV.arena_edge_of_half t0 ht0 h' hh').2.1]; exact ⟨hh', rfl⟩
  wr_set h := S.eToH.getD e 0
  have hh_lt : h < 2 * S.teNext := ((hV.node_dll t hSp.t_lt hSp.t_act).1.bounds h hhe.1).2
  have hh_in' : h ∈ S'.nodeHalfEdges t :=
    (hSp.dll_t.2 h).mpr (Or.inr ⟨hhe.1, by rwa [hhe.2]⟩)
  have hhTE' : S'.hTorsoE.getD h 0 = e := by
    rw [hSp.arena_t_old_preserved h hhe.1 (by rwa [hhe.2]), hhe.2]
  have heT' : e ∈ S'.torsoEdgeSet t :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh_in', hhTE'⟩)
  have he2h' : S'.eToH.getD e 0 = h := by
    have h1 := (hSp.arena_t h hh_in').2.1
    rw [hhTE'] at h1; exact h1
  have hte_act := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mp hhe.1
  wr_set te := S.hEdge.getD h 0
  have hte_lt : te < S.teNext := hte_act.1.1.2.1
  have hcard' : (S'.hg.toHGraph.inc e).card = (S.hg.toHGraph.inc e).card := by
    have h1 := SBDState.arena_inc_card_eq_adhLen hV ht0 hhe.1
    have h2 := SBDState.arena_inc_card_eq_adhLen hV' ht' (htN'.symm ▸ hh_in')
    rw [hhe.2] at h1; rw [hhTE'] at h2
    rw [h1, h2, hSp.hEdge_old h hh_lt, (hSp.adh_old _ hte_lt).2]
  have hopp_ne_t : S.hNode.getD (S.hOpp.getD h 0) 0 ≠ t := by
    have hv := hV.te_valid te hte_act.1.1
    rcases hte_act.1.2 with heq | heq
    · rw [heq, hv.2.2.2.2.2.1]; intro hEq; exact hv.2.2.2.2.1 ((heq ▸ hte_act.2).trans hEq.symm)
    · rw [heq, hv.2.2.2.2.2.2.1]; intro hEq; exact hv.2.2.2.2.1 (hEq.trans (heq ▸ hte_act.2).symm)
  have hopp_mem : S.hOpp.getD h 0 ∈ [2 * te, 2 * te + 1] := by
    have hv := hV.te_valid te hte_act.1.1
    rcases hte_act.1.2 with heq | heq
    · rw [heq, hv.2.2.2.2.2.1]; simp
    · rw [heq, hv.2.2.2.2.2.2.1]; simp
  have hnbr_val : (arenaEdgeNbr hV' tN' ht' e).1 = (arenaEdgeNbr hV t0 ht0 e).1 := by
    rw [arenaEdgeNbr_val hV' ht' (htN'.symm ▸ heT'), arenaEdgeNbr_val hV ht0 heT,
      he2h', hSp.hOpp_old h hh_lt, hSp.hNode_old te hte_act.1.1 _ hopp_mem,
      ite_eq_right (fun h0 => hopp_ne_t h0.1)]
  have hnbr_ne_tC : arenaEdgeNbr hV' tN' ht' e ≠ tCN' := by
    intro hEq
    have hval := congrArg Subtype.val hEq
    rw [hnbr_val, htCN'] at hval
    have hlt := hV.active_lt _ (arenaEdgeNbr hV t0 ht0 e).2.1 (arenaEdgeNbr hV t0 ht0 e).2.2
    wr_omega
  have hpi_eq : π (arenaEdgeNbr hV' tN' ht' e) = arenaEdgeNbr hV t0 ht0 e := by
    apply Subtype.ext
    have hne_val : (arenaEdgeNbr hV' tN' ht' e).1 ≠ S.nodeNext := fun h0 =>
      hnbr_ne_tC (Subtype.ext (h0.trans htCN'.symm))
    rw [hπ, ite_eq_right hne_val, hnbr_val]
  have hedge_eq : hV'.toSBD.edgeSide (arenaEdgeNbr hV' tN' ht' e) tN' =
      hV.toSBD.edgeSide (arenaEdgeNbr hV t0 ht0 e) t0 := by
    have hadj' := arenaEdgeNbr_adj hV' ht' (htN'.symm ▸ heT')
    have hpres := isSplitOf_edgeSide_preserved hSO hadj' hnbr_ne_tC
    rwa [hpi_eq] at hpres
  exact ⟨heT', hcard', he2h', hnbr_val, hedge_eq⟩

/-! ## Lemma 8.3 (`lem:superbdsplittingalgo`): `sbdSplitFamily` -/

/-- **Korhonen, Lemma 8.3 (`lem:superbdsplittingalgo`)**:
Split internal node `t` along a CSR-encoded family `(off, edges)` of `numParts` pairwise disjoint
subsets `C_0, …, C_{numParts-1} ⊆ E(torso(t))`, calling `sbdSplit` on every part with `|C_i| ≥ 2`
and writing the created node ID into `nodeOut[i]` (or `t` when `|C_i| < 2`). -/
wram_def sbdSplitFamily (splitP : ℕ)
    (sbdDescP, t, offP, edgesP, numParts, nodeOutP,
     vOutP, bdOutP, gBdOutP, touchedP, mapOutP, outHdrP, out2P, outM2P) {
  i := 0
  while i < numParts {
    lo := mem[offP + i]
    hi := mem[offP + i + 1]
    len := hi - lo
    if 1 < len {
      tC := splitP(sbdDescP, t, edgesP + lo, len, vOutP, bdOutP, gBdOutP, touchedP,
        mapOutP, outHdrP, out2P, outM2P)
      mem[nodeOutP + i] := tC
    } else {
      mem[nodeOutP + i] := t
    }
    i := i + 1
  }
  return 0
}

/-- `S'` comes from `S` by splitting the node `t` off along the parts `Cs`, one after the other,
each by Lemma 8.2 (`IsSplitState`), with a valid store after each split. -/
inductive SplitChain (G : HGraph ℕ ℕ) : SBDState → ℕ → List (List ℕ) → SBDState → Prop
  | nil (S : SBDState) (t : ℕ) : SplitChain G S t [] S
  | cons {S S₁ S' : SBDState} {t : ℕ} {C : List ℕ} {Cs : List (List ℕ)} {mapOut : List ℕ}
      (hSp : IsSplitState S S₁ t C mapOut) (hVA : S₁.ValidAdh G)
      (rest : SplitChain G S₁ t Cs S') : SplitChain G S t (C :: Cs) S'

/-- A chain of splits followed by one more split is a chain. -/
lemma SplitChain.snoc {G : HGraph ℕ ℕ} {S S₁ S' : SBDState} {t : ℕ} {Cs : List (List ℕ)}
    {C mapOut : List ℕ} (hc : SplitChain G S t Cs S₁) (hSp : IsSplitState S₁ S' t C mapOut)
    (hVA : S'.ValidAdh G) : SplitChain G S t (Cs ++ [C]) S' := by
  induction hc with
  | nil S t => exact SplitChain.cons hSp hVA (SplitChain.nil S' t)
  | cons hSp' hVA' rest ih => exact SplitChain.cons hSp' hVA' (ih hSp)

/-- The slices of size at least two among the first `i` slices of the family, in order. -/
def csrBigParts (off edges : List ℕ) (i : ℕ) : List (List ℕ) :=
  ((List.range i).filter fun j => 2 ≤ (csrSlice off edges j).length).map (csrSlice off edges)

lemma csrBigParts_zero (off edges : List ℕ) : csrBigParts off edges 0 = [] := by
  simp [csrBigParts]

lemma csrBigParts_succ_ge2 {off edges : List ℕ} {i : ℕ} (h : 2 ≤ (csrSlice off edges i).length) :
    csrBigParts off edges (i + 1) = csrBigParts off edges i ++ [csrSlice off edges i] := by
  simp [csrBigParts, List.range_succ, List.filter_append, h]

lemma csrBigParts_succ_lt2 {off edges : List ℕ} {i : ℕ} (h : ¬ 2 ≤ (csrSlice off edges i).length) :
    csrBigParts off edges (i + 1) = csrBigParts off edges i := by
  simp [csrBigParts, List.range_succ, List.filter_append, h]

/-- Input bundle for `sbdSplitFamilySpec`. -/
structure SplitFamilyIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S0 : SBDState
  t : ℕ
  off : List ℕ
  edges : List ℕ
  numParts : ℕ
  nodeOut : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ

/-- Pure post-state relation for `sbdSplitFamily` (Lemma 8.3): establishes `S'.ValidAdh G`,
`SuperbranchDecomp.IsSplitFamilyOf`, exact `nodeOut` witness values, and resource bounds. -/
structure SplitFamilyPost (I : SplitFamilyIn) (S' : SBDState) (nodeOut' : List ℕ) : Prop where
  validAdh' : S'.ValidAdh I.G
  t_act' : I.t < S'.capN ∧ S'.nActive.getD I.t 0 = 1 ∧ S'.nIsLeaf.getD I.t 0 = 0
  caps_eq : S'.capN = I.S0.capN ∧ S'.capTE = I.S0.capTE ∧ S'.capA = I.S0.capA ∧
    S'.capVG = I.S0.capVG ∧ S'.hg.capV = I.S0.hg.capV ∧ S'.hg.capE = I.S0.hg.capE ∧
    S'.hg.capI = I.S0.hg.capI
  nodeNext_eq : S'.nodeNext = I.S0.nodeNext + csrCntGe2 I.off I.edges I.numParts
  teNext_eq : S'.teNext = I.S0.teNext + csrCntGe2 I.off I.edges I.numParts
  nodeOut_len : nodeOut'.length = I.nodeOut.length
  nodeOut_ge2 : ∀ i < I.numParts, 2 ≤ (csrSlice I.off I.edges i).length →
    nodeOut'.getD i 0 = I.S0.nodeNext + csrCntGe2 I.off I.edges i
  nodeOut_lt2 : ∀ i < I.numParts, (csrSlice I.off I.edges i).length < 2 →
    nodeOut'.getD i 0 = I.t
  unsplit_adj_adh : ∀ x < I.S0.capN, I.S0.nActive.getD x 0 = 1 →
    (∃ e ∈ I.S0.torsoEdgeSet I.t, e ∉ I.edges ∧
      I.S0.hNode.getD (I.S0.hOpp.getD (I.S0.eToH.getD e 0) 0) 0 = x) →
    ∃ (hx' : x < S'.capN) (hxa' : S'.nActive.getD x 0 = 1),
      S'.activeTree.Adj ⟨x, hx', hxa'⟩ ⟨I.t, t_act'.1, t_act'.2.1⟩ ∧
      ∀ (hV0 : I.S0.Valid I.G) (ht0 : I.t < I.S0.capN) (hta0 : I.S0.nActive.getD I.t 0 = 1)
        (hx0 : x < I.S0.capN) (hxa0 : I.S0.nActive.getD x 0 = 1),
        validAdh'.1.toSBD.adh ⟨x, hx', hxa'⟩ ⟨I.t, t_act'.1, t_act'.2.1⟩ =
          hV0.toSBD.adh ⟨x, hx0, hxa0⟩ ⟨I.t, ht0, hta0⟩
  /-- Mathematical `SuperbranchDecomp.IsSplitFamilyOf` witness for `{C_i : i < numParts, |C_i| ≥ 2}`. -/
  isSplitFamily :
    ∀ (hV0 : I.S0.Valid I.G) (ht0_lt : I.t < I.S0.capN) (ht0_act : I.S0.nActive.getD I.t 0 = 1)
      (ht0_deg : 2 ≤ I.S0.activeTree.degree ⟨I.t, ht0_lt, ht0_act⟩),
      let t0 : I.S0.ActiveNode := ⟨I.t, ht0_lt, ht0_act⟩
      let t' : S'.ActiveNode := ⟨I.t, t_act'.1, t_act'.2.1⟩
      let partNbrs : ℕ → Finset I.S0.ActiveNode := fun i =>
        (csrSlice I.off I.edges i).toFinset.image (arenaEdgeNbr hV0 t0 ht0_deg)
      let 𝒞 : Finset (Finset I.S0.ActiveNode) :=
        ((Finset.range I.numParts).filter fun i => 2 ≤ (csrSlice I.off I.edges i).length).image partNbrs
      ∃ nodeOf : Finset I.S0.ActiveNode → S'.ActiveNode,
        SuperbranchDecomp.IsSplitFamilyOf validAdh'.1.toSBD hV0.toSBD t0 𝒞 t' nodeOf ∧
        ∀ i < I.numParts, 2 ≤ (csrSlice I.off I.edges i).length →
          (nodeOf (partNbrs i)).1 = nodeOut'.getD i 0
  /-- The family split is the chain of the single splits (Lemma 8.2) by the parts of size at
  least two, in order. -/
  chain : SplitChain I.G I.S0 I.t (csrBigParts I.off I.edges I.numParts) S'
  /-- The growth of the pools. -/
  adhNext_le : S'.adhNext ≤ I.S0.adhNext + csrSumIncGe2 I.S0.hg.toHGraph I.off I.edges I.numParts
  vNext_le : S'.vNext ≤ I.S0.vNext + 2 * csrSumIncGe2 I.S0.hg.toHGraph I.off I.edges I.numParts
  eNext_eq : S'.hg.edgeNext = I.S0.hg.edgeNext + csrSumLenGe2 I.off I.edges I.numParts +
    2 * csrCntGe2 I.off I.edges I.numParts
  iNext_le : S'.hg.incNext ≤
    I.S0.hg.incNext + 3 * csrSumIncGe2 I.S0.hg.toHGraph I.off I.edges I.numParts
  numE_eq : S'.hg.numEdges = I.S0.hg.numEdges + 2 * csrCntGe2 I.off I.edges I.numParts
  totInc_le : S'.hg.totalInc ≤
    I.S0.hg.totalInc + 2 * csrSumIncGe2 I.S0.hg.toHGraph I.off I.edges I.numParts
  nSize_t_le : S'.nSize.getD I.t 0 ≤ I.S0.nSize.getD I.t 0

/-- Packed spatial post-assertion for `sbdSplitFamilySpec`. -/
def sbdSplitFamBufAssn (I : SplitFamilyIn) (offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (nodeOut' vOut' bdOut' gBdOut' touched' mapOut' : List ℕ)
    (a0' a1' b0' b1' c0' c1' : ℕ) : Assn :=
  Assn.list offP I.off * Assn.list edgesP I.edges * Assn.list nodeOutP nodeOut' *
  Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * Assn.list gBdOutP gBdOut' *
  Assn.list tcP touched' * Assn.list moP mapOut' *
  (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') * (om2P ↦ c0') * (om2P + 1 ↦ c1')

/-- Specification of **Korhonen, Lemma 8.3 (`lem:superbdsplittingalgo`)**. -/
def sbdSplitFamilySpec (w : ℕ) : Spec SplitFamilyIn where
  pre := fun I args =>
    ⨆ (offP : ℕ) (edgesP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ)
      (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      let sumE := (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum
      ⌜args = [I.L.descP, I.t, offP, edgesP, I.numParts, nodeOutP,
          vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        I.S0.ValidAdh I.G ∧
        I.t < I.S0.capN ∧ I.S0.nActive.getD I.t 0 = 1 ∧ I.S0.nIsLeaf.getD I.t 0 = 0 ∧
        ValidCSROff I.off I.edges I.numParts ∧
        I.edges.Nodup ∧ (∀ e ∈ I.edges, e ∈ I.S0.torsoEdgeSet I.t) ∧
        -- Final degree of `t` is at least `3`
        3 + (csrSumLenGe2 I.off I.edges I.numParts - csrCntGe2 I.off I.edges I.numParts) ≤
          I.S0.nDeg.getD I.t 0 ∧
        -- Capacities
        I.S0.nodeNext + I.numParts ≤ I.S0.capN ∧
        I.S0.teNext + I.numParts ≤ I.S0.capTE ∧
        I.S0.adhNext + sumE ≤ I.S0.capA ∧
        I.S0.vNext + 2 * sumE ≤ I.S0.hg.capV ∧
        I.S0.hg.edgeNext + I.edges.length + 2 * I.numParts ≤ I.S0.hg.capE ∧
        I.S0.hg.incNext + 3 * sumE ≤ I.S0.hg.capI ∧
        -- Scratch buffers
        I.numParts ≤ I.nodeOut.length ∧
        sumE ≤ I.vOut.length ∧ sumE ≤ I.bdOut.length ∧ sumE ≤ I.gBdOut.length ∧
        2 * sumE ≤ I.touched.length ∧ I.edges.length ≤ I.mapOut.length ∧
        -- Word bounds
        I.numParts + 1 < 2 ^ w ∧
        I.S0.nodeNext + I.numParts < 2 ^ w ∧
        2 * (I.S0.teNext + I.numParts) < 2 ^ w ∧
        I.S0.adhNext + sumE < 2 ^ w ∧
        I.S0.vNext + 2 * sumE + 1 < 2 ^ w ∧
        2 * sumE + 1 < 2 ^ w ∧
        I.S0.hg.numEdges + 2 * I.numParts + 4 < 2 ^ w ∧
        I.S0.hg.totalInc + 3 * sumE < 2 ^ w ∧
        (∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + I.edges.length + 2 * I.numParts + 3 < 2 ^ w) ∧
        I.S0.nSize.getD I.t 0 + sumE + 2 < 2 ^ w ∧
        I.edges.length + 2 * sumE + 2 < 2 ^ w ∧
        I.L.AddrsOk I.S0 w ∧
        offP + I.off.length < 2 ^ w ∧ edgesP + I.edges.length < 2 ^ w ∧
        nodeOutP + I.nodeOut.length < 2 ^ w ∧ vOutP + I.vOut.length < 2 ^ w ∧
        bdOutP + I.bdOut.length < 2 ^ w ∧ gBdOutP + I.gBdOut.length < 2 ^ w ∧
        tcP + I.touched.length < 2 ^ w ∧ moP + I.mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn I.L I.S0 *
      sbdSplitFamBufAssn I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        I.nodeOut I.vOut I.bdOut I.gBdOut I.touched I.mapOut a0 a1 b0 b1 c0 c1
  post := fun I args r =>
    ⨆ (offP : ℕ) (edgesP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ)
      (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (S' : SBDState) (nodeOut' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ)
      (a0' : ℕ) (a1' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ),
      ⌜args = [I.L.descP, I.t, offP, edgesP, I.numParts, nodeOutP,
          vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        r = 0 ∧
        SplitFamilyPost I S' nodeOut' ∧
        vOut'.length = I.vOut.length ∧ bdOut'.length = I.bdOut.length ∧
        gBdOut'.length = I.gBdOut.length ∧ touched'.length = I.touched.length ∧
        mapOut'.length = I.mapOut.length ∧
        I.L.AddrsOk S' w⌝ *
      sbdAssn I.L S' *
      sbdSplitFamBufAssn I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1'

/-! ### Loop invariant and pure inductive step for `sbdSplitFamily` -/

private structure SplitFamLoopInv (w : ℕ) (I : SplitFamilyIn) (i : ℕ)
    (S : SBDState) (nodeOut' vOut' bdOut' gBdOut' touched' mapOut' : List ℕ) : Prop where
  hi : i ≤ I.numParts
  validAdh : S.ValidAdh I.G
  addrs : I.L.AddrsOk S w
  t_act : I.t < S.capN ∧ S.nActive.getD I.t 0 = 1 ∧ S.nIsLeaf.getD I.t 0 = 0
  caps : S.capN = I.S0.capN ∧ S.capTE = I.S0.capTE ∧ S.capA = I.S0.capA ∧
    S.capVG = I.S0.capVG ∧ S.hg.capV = I.S0.hg.capV ∧ S.hg.capE = I.S0.hg.capE ∧
    S.hg.capI = I.S0.hg.capI
  nNext : S.nodeNext = I.S0.nodeNext + csrCntGe2 I.off I.edges i
  teNext : S.teNext = I.S0.teNext + csrCntGe2 I.off I.edges i
  adhNext : S.adhNext ≤ I.S0.adhNext + csrSumIncGe2 I.S0.hg.toHGraph I.off I.edges i
  vNext : S.vNext ≤ I.S0.vNext + 2 * csrSumIncGe2 I.S0.hg.toHGraph I.off I.edges i
  eNext : S.hg.edgeNext = I.S0.hg.edgeNext + csrSumLenGe2 I.off I.edges i + 2 * csrCntGe2 I.off I.edges i
  iNext : S.hg.incNext ≤ I.S0.hg.incNext + 3 * csrSumIncGe2 I.S0.hg.toHGraph I.off I.edges i
  numE : S.hg.numEdges = I.S0.hg.numEdges + 2 * csrCntGe2 I.off I.edges i
  totInc : S.hg.totalInc ≤ I.S0.hg.totalInc + 2 * csrSumIncGe2 I.S0.hg.toHGraph I.off I.edges i
  vDeg : ∀ lv < I.S0.hg.capV, S.hg.vDeg.getD lv 0 ≤
    I.S0.hg.vDeg.getD lv 0 + csrSumLenGe2 I.off I.edges i + 2 * csrCntGe2 I.off I.edges i
  nDeg_t : S.nDeg.getD I.t 0 =
    I.S0.nDeg.getD I.t 0 - (csrSumLenGe2 I.off I.edges i - csrCntGe2 I.off I.edges i)
  nSize_t : S.nSize.getD I.t 0 ≤ I.S0.nSize.getD I.t 0
  buf_lens : nodeOut'.length = I.nodeOut.length ∧ vOut'.length = I.vOut.length ∧
    bdOut'.length = I.bdOut.length ∧ gBdOut'.length = I.gBdOut.length ∧
    touched'.length = I.touched.length ∧ mapOut'.length = I.mapOut.length
  nodeOut_ge2 : ∀ j < i, 2 ≤ (csrSlice I.off I.edges j).length →
    nodeOut'.getD j 0 = I.S0.nodeNext + csrCntGe2 I.off I.edges j
  nodeOut_lt2 : ∀ j < i, (csrSlice I.off I.edges j).length < 2 →
    nodeOut'.getD j 0 = I.t
  /-- Every original edge `e ∈ S0.torsoEdgeSet t` not yet split off stays in `S.torsoEdgeSet t`
  with identical `inc` cardinality, identical `eToH`, identical opposite node ID, and identical `edgeSide`. -/
  unsplit : ∀ e ∈ I.S0.torsoEdgeSet I.t,
    (∀ j < i, 2 ≤ (csrSlice I.off I.edges j).length → e ∉ csrSlice I.off I.edges j) →
    e ∈ S.torsoEdgeSet I.t ∧
    (S.hg.toHGraph.inc e).card = (I.S0.hg.toHGraph.inc e).card ∧
    S.eToH.getD e 0 = I.S0.eToH.getD e 0 ∧
    (∀ (hV0 : I.S0.Valid I.G) (ht0 : I.t < I.S0.capN) (hta0 : I.S0.nActive.getD I.t 0 = 1)
      (hd0 : 2 ≤ I.S0.activeTree.degree ⟨I.t, ht0, hta0⟩)
      (hd : 2 ≤ S.activeTree.degree ⟨I.t, t_act.1, t_act.2.1⟩),
      (arenaEdgeNbr validAdh.1 ⟨I.t, t_act.1, t_act.2.1⟩ hd e).1 =
        (arenaEdgeNbr hV0 ⟨I.t, ht0, hta0⟩ hd0 e).1 ∧
      validAdh.1.toSBD.edgeSide (arenaEdgeNbr validAdh.1 ⟨I.t, t_act.1, t_act.2.1⟩ hd e)
          ⟨I.t, t_act.1, t_act.2.1⟩ =
        hV0.toSBD.edgeSide (arenaEdgeNbr hV0 ⟨I.t, ht0, hta0⟩ hd0 e) ⟨I.t, ht0, hta0⟩)
  /-- Every previously created node `n_j = S0.nodeNext + csrCntGe2 j` (`j < i`, `|C_j| ≥ 2`) is
  active, adjacent to `t` via tree edge `S0.teNext + csrCntGe2 j`, and has adhesion `bd(C_j)`. -/
  created : ∀ j < i, 2 ≤ (csrSlice I.off I.edges j).length →
    let nj := I.S0.nodeNext + csrCntGe2 I.off I.edges j
    let tej := I.S0.teNext + csrCntGe2 I.off I.edges j
    ∃ (hnj : nj < S.capN) (ha : S.nActive.getD nj 0 = 1),
      S.isActiveTE tej ∧
      S.hNode.getD (2 * tej) 0 = I.t ∧ S.hNode.getD (2 * tej + 1) 0 = nj ∧
      S.activeTree.Adj ⟨nj, hnj, ha⟩ ⟨I.t, t_act.1, t_act.2.1⟩ ∧
      ∀ (hV0 : I.S0.Valid I.G) (ht0 : I.t < I.S0.capN) (hta0 : I.S0.nActive.getD I.t 0 = 1)
        (hd0 : 2 ≤ I.S0.activeTree.degree ⟨I.t, ht0, hta0⟩),
        validAdh.1.toSBD.adh ⟨nj, hnj, ha⟩ ⟨I.t, t_act.1, t_act.2.1⟩ =
          (hV0.toSBD.torso ⟨I.t, ht0, hta0⟩).bd
            ((csrSlice I.off I.edges j).toFinset.image (arenaEdgeNbr hV0 ⟨I.t, ht0, hta0⟩ hd0))
  /-- Exact `adhSize` after `i` steps. -/
  adhSize_eq : ∀ (hV0 : I.S0.Valid I.G) (ht0 : I.t < I.S0.capN) (hta0 : I.S0.nActive.getD I.t 0 = 1)
      (hd0 : 2 ≤ I.S0.activeTree.degree ⟨I.t, ht0, hta0⟩),
      validAdh.1.toSBD.adhSize = max hV0.toSBD.adhSize
        (((Finset.range i).filter fun j => 2 ≤ (csrSlice I.off I.edges j).length).sup fun j =>
          (hV0.toSBD.torso ⟨I.t, ht0, hta0⟩).lam
            ((csrSlice I.off I.edges j).toFinset.image (arenaEdgeNbr hV0 ⟨I.t, ht0, hta0⟩ hd0)))
  /-- The splits so far form a chain. -/
  chain : SplitChain I.G I.S0 I.t (csrBigParts I.off I.edges i) S

/-- Pure inductive step of `sbdSplitFamily` when `2 ≤ (csrSlice off edges i).length`. -/
private lemma splitFam_step_ge2 {w : ℕ} {I : SplitFamilyIn} {i : ℕ}
    {S S' : SBDState} {nodeOut' vOut' bdOut' gBdOut' touched' mapOut' : List ℕ}
    {vOut'' bdOut'' gBdOut'' touched'' mapOut'' : List ℕ}
    (hVA0 : I.S0.ValidAdh I.G) (ht0_lt : I.t < I.S0.capN)
    (ht0_act : I.S0.nActive.getD I.t 0 = 1) (ht0_int : I.S0.nIsLeaf.getD I.t 0 = 0)
    (hCSR : ValidCSROff I.off I.edges I.numParts) (hEnd : I.edges.Nodup)
    (hEsub : ∀ e ∈ I.edges, e ∈ I.S0.torsoEdgeSet I.t)
    (hi : i < I.numParts) (hge2 : 2 ≤ (csrSlice I.off I.edges i).length)
    (hinv : SplitFamLoopInv w I i S nodeOut' vOut' bdOut' gBdOut' touched' mapOut')
    (hSp : IsSplitState S S' I.t (csrSlice I.off I.edges i) mapOut'')
    (hVA' : S'.ValidAdh I.G) (hAd' : I.L.AddrsOk S' w)
    (hcapV' : S'.hg.capV = S.hg.capV) (hcapE' : S'.hg.capE = S.hg.capE)
    (hcapI' : S'.hg.capI = S.hg.capI)
    (hnN' : S'.nodeNext = S.nodeNext + 1) (hteN' : S'.teNext = S.teNext + 1)
    (hadh' : S'.adhNext ≤ S.adhNext + ((csrSlice I.off I.edges i).map fun e => (S.hg.toHGraph.inc e).card).sum)
    (hvN' : S'.vNext ≤ S.vNext + 2 * ((csrSlice I.off I.edges i).map fun e => (S.hg.toHGraph.inc e).card).sum)
    (heN' : S'.hg.edgeNext = S.hg.edgeNext + (csrSlice I.off I.edges i).length + 2)
    (hiN' : S'.hg.incNext ≤ S.hg.incNext + 3 * ((csrSlice I.off I.edges i).map fun e => (S.hg.toHGraph.inc e).card).sum)
    (hnum' : S'.hg.numEdges = S.hg.numEdges + 2)
    (htot' : S'.hg.totalInc = S.hg.totalInc + 2 * S.hg.toHGraph.lam (csrSlice I.off I.edges i).toFinset)
    (hvDeg' : ∀ lv < S.hg.capV, S'.hg.vDeg.getD lv 0 ≤ S.hg.vDeg.getD lv 0 + (csrSlice I.off I.edges i).length + 2)
    (hlen_vo : vOut''.length = vOut'.length) (hlen_bd : bdOut''.length = bdOut'.length)
    (hlen_gb : gBdOut''.length = gBdOut'.length) (hlen_tc : touched''.length = touched'.length)
    (hlen_mo : mapOut''.length = mapOut'.length)
    (hno_lt : i < nodeOut'.length) :
    SplitFamLoopInv w I (i + 1) S' (nodeOut'.set i S.nodeNext)
      vOut'' bdOut'' gBdOut'' touched'' mapOut'' := by
  let Ci := csrSlice I.off I.edges i
  have hCi_sub0 : ∀ e ∈ Ci, e ∈ I.S0.torsoEdgeSet I.t := fun e he => hEsub e (csrSlice_mem_edges he)
  have hCi_unsplit : ∀ e ∈ Ci, ∀ j < i, 2 ≤ (csrSlice I.off I.edges j).length →
      e ∉ csrSlice I.off I.edges j := fun e he j hj _ hm =>
    Finset.disjoint_left.mp (csrSlice_disjoint hCSR hEnd hi (by wr_omega) (by wr_omega))
      (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hm)
  have hsum_eq : (Ci.map fun e => (S.hg.toHGraph.inc e).card).sum =
      (Ci.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
    congr 1; apply List.map_congr_left
    intro e he; exact (hinv.unsplit e (hCi_sub0 e he) (hCi_unsplit e he)).2.1
  have hCi_in_hg : ∀ e ∈ Ci, e ∈ S.hg.toHGraph.edges := fun e he => by
    have heT := hSp.C_sub e he
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
    obtain ⟨h, hh, rfl⟩ := heT
    have ht_deg : 2 ≤ S.activeTree.degree ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ := by
      by_contra hlt; have h1 := (hinv.validAdh.1.leaf_flag ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩).1.mpr (by wr_omega)
      have := hinv.t_act.2.2; dsimp only at h1; wr_omega
    exact (hinv.validAdh.1.arena_edge_of_half ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ ht_deg h hh).1
  have hlam_le : S.hg.toHGraph.lam Ci.toFinset ≤ (Ci.map fun e => (S.hg.toHGraph.inc e).card).sum := by
    have h3 : ∀ L : List ℕ, (S.hg.toHGraph.edgeVerts L.toFinset).card ≤ (L.map fun e => (S.hg.toHGraph.inc e).card).sum := by
      intro L; induction L with
      | nil => simp
      | cons e rest ih =>
        simp only [List.toFinset_cons, HGraph.edgeVerts, Finset.biUnion_insert, List.map_cons, List.sum_cons]
        exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)
    exact le_trans (Finset.card_le_card (S.hg.toHGraph.bd_subset_edgeVerts
      (fun e he => hCi_in_hg e (List.mem_toFinset.mp he)))) (h3 Ci)
  have ht_ne_nN : I.t ≠ S.nodeNext := by
    have := hinv.validAdh.1.active_lt I.t hinv.t_act.1 hinv.t_act.2.1; wr_omega
  have ht_act' : I.t < S'.capN ∧ S'.nActive.getD I.t 0 = 1 ∧ S'.nIsLeaf.getD I.t 0 = 0 :=
    ⟨hSp.capN_eq.symm ▸ hinv.t_act.1,
     by rw [hSp.nActive_other I.t ht_ne_nN]; exact hinv.t_act.2.1,
     by rw [hSp.nIsLeaf_other I.t ht_ne_nN]; exact hinv.t_act.2.2⟩
  -- Apply `isSplitState_valid` to get `IsSplitOf`.
  obtain ⟨hV'_raw, tCN', tN', π, htCN', htN', hπ, _, hSO⟩ := isSplitState_valid hinv.validAdh hSp
  have hV'_eq : hV'_raw = hVA'.1 := Subsingleton.elim _ _
  subst hV'_eq
  have htN'_eq : tN' = ⟨I.t, ht_act'.1, ht_act'.2.1⟩ := Subtype.ext htN'
  -- Key bridge: `(hinv.validAdh.1.toSBD.torso tS).bd Ci_nbrs = (hV0.toSBD.torso t0).bd Ci_nbrs0`
  have hbd_eq_orig : ∀ (hV0 : I.S0.Valid I.G) (ht0 : I.t < I.S0.capN) (hta0 : I.S0.nActive.getD I.t 0 = 1)
      (hd0 : 2 ≤ I.S0.activeTree.degree ⟨I.t, ht0, hta0⟩),
      (hinv.validAdh.1.toSBD.torso ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩).bd
        (Ci.toFinset.image (arenaEdgeNbr hinv.validAdh.1 ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ hSO.deg_t)) =
      (hV0.toSBD.torso ⟨I.t, ht0, hta0⟩).bd
        (Ci.toFinset.image (arenaEdgeNbr hV0 ⟨I.t, ht0, hta0⟩ hd0)) := by
    intro hV0 ht0 hta0 hd0
    have hsub1 : Ci.toFinset.image (arenaEdgeNbr hinv.validAdh.1 ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ hSO.deg_t) ⊆
        (hinv.validAdh.1.toSBD.torso ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩).edges := hSO.C_sub
    have hsub0 : Ci.toFinset.image (arenaEdgeNbr hV0 ⟨I.t, ht0, hta0⟩ hd0) ⊆
        (hV0.toSBD.torso ⟨I.t, ht0, hta0⟩).edges := fun s hs => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      change _ ∈ I.S0.activeTree.neighborFinset _
      exact (SimpleGraph.mem_neighborFinset ..).mpr (arenaEdgeNbr_adj hV0 hd0 (hCi_sub0 e (List.mem_toFinset.mp he)))
    have hb1 := hinv.validAdh.1.toSBD.bd_torso hSO.deg_t hsub1
    have hb0 := hV0.toSBD.bd_torso hd0 hsub0
    refine hb1.trans (Eq.trans (congrArg I.G.bd ?_) hb0.symm)
    ext eG
    simp only [SuperbranchDecomp.expandTorso, Finset.mem_biUnion]
    constructor
    · rintro ⟨s, hs, heG⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).1
      have hm0 := Finset.mem_image_of_mem (arenaEdgeNbr hV0 ⟨I.t, ht0, hta0⟩ hd0) he
      refine ⟨arenaEdgeNbr hV0 ⟨I.t, ht0, hta0⟩ hd0 e, Finset.mem_inter.mpr ⟨hm0, hsub0 hm0⟩, ?_⟩
      exact (((hinv.unsplit e (hCi_sub0 e (List.mem_toFinset.mp he))
        (hCi_unsplit e (List.mem_toFinset.mp he))).2.2.2 hV0 ht0 hta0 hd0 hSO.deg_t).2 ▸ heG)
    · rintro ⟨s, hs, heG⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).1
      have hm1 := Finset.mem_image_of_mem (arenaEdgeNbr hinv.validAdh.1 ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ hSO.deg_t) he
      refine ⟨arenaEdgeNbr hinv.validAdh.1 ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ hSO.deg_t e,
        Finset.mem_inter.mpr ⟨hm1, hsub1 hm1⟩, ?_⟩
      exact (((hinv.unsplit e (hCi_sub0 e (List.mem_toFinset.mp he))
        (hCi_unsplit e (List.mem_toFinset.mp he))).2.2.2 hV0 ht0 hta0 hd0 hSO.deg_t).2.symm ▸ heG)
  refine ⟨by wr_omega, hVA', hAd', ht_act',
    ⟨hSp.capN_eq.trans hinv.caps.1, hSp.capTE_eq.trans hinv.caps.2.1,
     hSp.capA_eq.trans hinv.caps.2.2.1, hSp.capVG_eq.trans hinv.caps.2.2.2.1,
     hcapV'.trans hinv.caps.2.2.2.2.1, hcapE'.trans hinv.caps.2.2.2.2.2.1,
     hcapI'.trans hinv.caps.2.2.2.2.2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [csrBigParts_succ_ge2 hge2]; exact hinv.chain.snoc hSp hVA'⟩
  · rw [hnN', hinv.nNext, csrCntGe2_succ, ite_eq_left hge2]; wr_omega
  · rw [hteN', hinv.teNext, csrCntGe2_succ, ite_eq_left hge2]; wr_omega
  · rw [csrSumIncGe2_succ, ite_eq_left hge2]; dsimp only [Ci] at hsum_eq; rw [← hsum_eq]; have := hinv.adhNext; wr_omega
  · rw [csrSumIncGe2_succ, ite_eq_left hge2]; dsimp only [Ci] at hsum_eq; rw [← hsum_eq]; have := hinv.vNext; wr_omega
  · rw [heN', hinv.eNext, csrSumLenGe2_succ, csrCntGe2_succ, ite_eq_left hge2, ite_eq_left hge2]; wr_omega
  · rw [csrSumIncGe2_succ, ite_eq_left hge2]; dsimp only [Ci] at hsum_eq; rw [← hsum_eq]; have := hinv.iNext; wr_omega
  · rw [hnum', hinv.numE, csrCntGe2_succ, ite_eq_left hge2]; wr_omega
  · rw [htot', csrSumIncGe2_succ, ite_eq_left hge2]; dsimp only [Ci] at hsum_eq hlam_le; rw [← hsum_eq]; have := hinv.totInc; wr_omega
  · intro lv hlv
    have h1 := hvDeg' lv (hinv.caps.2.2.2.2.1.symm ▸ hlv)
    have h2 := hinv.vDeg lv hlv
    rw [csrSumLenGe2_succ, csrCntGe2_succ, ite_eq_left hge2, ite_eq_left hge2]; wr_omega
  · rw [hSp.nDeg_t, hinv.nDeg_t, csrSumLenGe2_succ, csrCntGe2_succ, ite_eq_left hge2, ite_eq_left hge2]
    have hle := csrCntGe2_le_sumLen I.off I.edges i
    have hcompl := hSp.C_compl_ge2; rw [hinv.nDeg_t] at hcompl; wr_omega
  · rw [hSp.nSize_t]; dsimp only [Ci] at hlam_le
    have hge2' : 2 ≤ (csrSlice I.off I.edges i).length := hge2
    have hst_ge : (csrSlice I.off I.edges i).length +
        ((csrSlice I.off I.edges i).map fun e => (S.hg.toHGraph.inc e).card).sum ≤ S.nSize.getD I.t 0 := by
      have hV := hinv.validAdh.1
      let tN : S.ActiveNode := ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩
      have hns : S.nSize.getD I.t 0 = S.nDeg.getD I.t 0 +
          ((S.nodeHalfEdges I.t).map fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0).sum :=
        hV.node_size_eq tN hSO.deg_t
      rw [hns]
      have hC_sub_t : (csrSlice I.off I.edges i).toFinset.image (fun e => S.eToH.getD e 0) ⊆
          (S.nodeHalfEdges I.t).toFinset := fun h hh => by
        obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp hh
        have heT := hSp.C_sub e (List.mem_toFinset.mp heC)
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
        obtain ⟨h', hh', rfl⟩ := heT
        rw [(hV.arena_edge_of_half tN hSO.deg_t h' hh').2.1]; exact List.mem_toFinset.mpr hh'
      have hinj : Set.InjOn (fun e => S.eToH.getD e 0) ((csrSlice I.off I.edges i).toFinset : Set ℕ) :=
        fun e₁ h1' e₂ h2' heq => by
          dsimp only at heq
          have h1'' := hSp.C_sub e₁ (List.mem_toFinset.mp h1'); have h2'' := hSp.C_sub e₂ (List.mem_toFinset.mp h2')
          simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at h1'' h2''
          obtain ⟨h₁, hh₁, rfl⟩ := h1''; obtain ⟨h₂, hh₂, rfl⟩ := h2''
          rw [(hV.arena_edge_of_half tN hSO.deg_t h₁ hh₁).2.1, (hV.arena_edge_of_half tN hSO.deg_t h₂ hh₂).2.1] at heq
          rw [heq]
      have hsum_le : ((csrSlice I.off I.edges i).map fun e => (S.hg.toHGraph.inc e).card).sum ≤
          ((S.nodeHalfEdges I.t).map fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0).sum := by
        rw [← List.sum_toFinset _ (hV.node_dll I.t hinv.t_act.1 hinv.t_act.2.1).1.nodup]
        calc ((csrSlice I.off I.edges i).map fun e => (S.hg.toHGraph.inc e).card).sum
            = ∑ e ∈ (csrSlice I.off I.edges i).toFinset, (S.hg.toHGraph.inc e).card := (List.sum_toFinset _ hSp.C_nd).symm
          _ = ∑ e ∈ (csrSlice I.off I.edges i).toFinset, S.teAdhLen.getD (S.hEdge.getD (S.eToH.getD e 0) 0) 0 := by
              refine Finset.sum_congr rfl fun e he => ?_
              have heT := hSp.C_sub e (List.mem_toFinset.mp he)
              simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
              obtain ⟨h', hh', rfl⟩ := heT
              rw [(hV.arena_edge_of_half tN hSO.deg_t h' hh').2.1]; exact SBDState.arena_inc_card_eq_adhLen hV hSO.deg_t hh'
          _ = ∑ h ∈ (csrSlice I.off I.edges i).toFinset.image (fun e => S.eToH.getD e 0),
                S.teAdhLen.getD (S.hEdge.getD h 0) 0 :=
              (Finset.sum_image (f := fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0) hinj).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset hC_sub_t
      have := hSp.C_compl_ge2; wr_omega
    have := hinv.nSize_t; wr_omega
  · refine ⟨by rw [List.length_set]; exact hinv.buf_lens.1, hlen_vo.trans hinv.buf_lens.2.1,
      hlen_bd.trans hinv.buf_lens.2.2.1, hlen_gb.trans hinv.buf_lens.2.2.2.1,
      hlen_tc.trans hinv.buf_lens.2.2.2.2.1, hlen_mo.trans hinv.buf_lens.2.2.2.2.2⟩
  · intro j hj hjge
    by_cases hji : j = i
    · subst hji; rw [hg_getD_set_self hno_lt, hinv.nNext]
    · rw [hg_getD_set_ne (Ne.symm hji)]; exact hinv.nodeOut_ge2 j (by wr_omega) hjge
  · intro j hj hjlt
    have hji : j ≠ i := fun h => by subst h; wr_omega
    rw [hg_getD_set_ne (Ne.symm hji)]; exact hinv.nodeOut_lt2 j (by wr_omega) hjlt
  · -- `unsplit`
    intro e he0 hun
    have hprev := hinv.unsplit e he0 (fun j hj => hun j (by wr_omega))
    have heNotCi : e ∉ Ci := hun i (Nat.lt_succ_self i) hge2
    have hstep := isSplitState_unsplit_edge hinv.validAdh hSp htCN' htN' hπ hSO hprev.1 heNotCi
    refine ⟨hstep.1, hstep.2.1.trans hprev.2.1, hstep.2.2.1.trans hprev.2.2.1, ?_⟩
    intro hV0 ht0 hta0 hd0 hd'
    have hprev2 := hprev.2.2.2 hV0 ht0 hta0 hd0 hSO.deg_t
    have hstep2 := hstep.2.2.2
    have h2_eq : ∀ (x y : S'.ActiveNode) (hxy : x = y) (hx : 2 ≤ S'.activeTree.degree x)
        (hy : 2 ≤ S'.activeTree.degree y),
        (arenaEdgeNbr hVA'.1 x hx e).1 = (arenaEdgeNbr hVA'.1 y hy e).1 ∧
        hVA'.1.toSBD.edgeSide (arenaEdgeNbr hVA'.1 x hx e) x =
          hVA'.1.toSBD.edgeSide (arenaEdgeNbr hVA'.1 y hy e) y := by
      intro x y hxy hx hy; subst hxy; exact ⟨rfl, rfl⟩
    have htr := h2_eq ⟨I.t, ht_act'.1, ht_act'.2.1⟩ tN' htN'_eq.symm hd' (htN'_eq.symm ▸ hd')
    exact ⟨htr.1.trans (hstep2.1.trans hprev2.1), htr.2.trans (hstep2.2.trans hprev2.2)⟩
  · -- `created`
    intro j hj hjge
    by_cases hji : j = i
    · subst hji
      have hnj_eq : I.S0.nodeNext + csrCntGe2 I.off I.edges j = S.nodeNext := hinv.nNext.symm
      have htej_eq : I.S0.teNext + csrCntGe2 I.off I.edges j = S.teNext := hinv.teNext.symm
      rw [hnj_eq, htej_eq]
      have hte_act' : S'.isActiveTE S.teNext :=
        ⟨hinv.validAdh.1.teNext_pos, by rw [hteN']; wr_omega, hSp.teActive_new⟩
      have htCN'_eq : tCN' = ⟨S.nodeNext, htCN' ▸ tCN'.2.1, htCN' ▸ tCN'.2.2⟩ := Subtype.ext htCN'
      refine ⟨htCN' ▸ tCN'.2.1, htCN' ▸ tCN'.2.2, hte_act', hSp.hNew.1, hSp.hNew.2.1, ?_, ?_⟩
      · have hadj := hSO.contracted.adj_uv; rw [htCN'_eq, htN'_eq] at hadj; exact hadj
      · intro hV0 ht0 hta0 hd0
        have hadh_new := hSO.adh_new
        rw [htCN'_eq, htN'_eq] at hadh_new
        exact hadh_new.trans (hbd_eq_orig hV0 ht0 hta0 hd0)
    · obtain ⟨hnj, ha, hte_act, hhn0, hhn1, hadj, hadh_j⟩ := hinv.created j (by wr_omega) hjge
      wr_set nj := I.S0.nodeNext + csrCntGe2 I.off I.edges j
      wr_set tej := I.S0.teNext + csrCntGe2 I.off I.edges j
      have hnj_lt : nj < S.nodeNext := by
        rw [hinv.nNext]; have : csrCntGe2 I.off I.edges j < csrCntGe2 I.off I.edges i := by
          clear hSO hadj hadh_j hbd_eq_orig
          have hlt : j + 1 ≤ i := by wr_omega
          have h1 : csrCntGe2 I.off I.edges j + 1 = csrCntGe2 I.off I.edges (j + 1) := by
            rw [csrCntGe2_succ, ite_eq_left hjge]
          have hmono : ∀ a b, a ≤ b → csrCntGe2 I.off I.edges a ≤ csrCntGe2 I.off I.edges b := by
            intro a b hab; induction hab with | refl => exact le_rfl | step _ ih => rw [csrCntGe2_succ]; split_ifs <;> wr_omega
          have := hmono (j + 1) i hlt; wr_omega
        wr_omega
      have hnj_ne : nj ≠ S.nodeNext := by wr_omega
      have hnj_lt' : nj < S'.capN := hSp.capN_eq.symm ▸ hnj
      have hnj_act' : S'.nActive.getD nj 0 = 1 := by rw [hSp.nActive_other nj hnj_ne]; exact ha
      have hte_ne : tej ≠ S.teNext := by have := hte_act.2.1; wr_omega
      have hte_act' : S'.isActiveTE tej :=
        ⟨hte_act.1, by rw [hteN']; have := hte_act.2.1; wr_omega,
         by rw [hSp.teActive_other tej hte_ne]; exact hte_act.2.2⟩
      have h2te_not_Ci : S.hTorsoE.getD (2 * tej) 0 ∉ Ci := fun hm => by
        have h0 := hCi_sub0 _ hm
        have he2h := (hinv.unsplit _ h0 (hCi_unsplit _ hm)).2.2.1
        have h2te_dll : 2 * tej ∈ S.nodeHalfEdges I.t := by
          have hv := hinv.validAdh.1.te_valid tej hte_act
          exact ((hinv.validAdh.1.node_dll I.t hinv.t_act.1 hinv.t_act.2.1).2.2.1 _).mpr
            ⟨⟨by rw [hv.2.2.2.2.2.2.2.1]; exact hte_act, Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, hhn0⟩
        have he2h_S := (hinv.validAdh.1.arena_edge_of_half ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ hSO.deg_t _ h2te_dll).2.1
        have h0_dll : I.S0.eToH.getD (S.hTorsoE.getD (2 * tej) 0) 0 ∈ I.S0.nodeHalfEdges I.t := by
          simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at h0
          obtain ⟨h', hh', hEq⟩ := h0
          have hd0 : 2 ≤ I.S0.activeTree.degree ⟨I.t, ht0_lt, ht0_act⟩ := by
            by_contra hlt; have h1 := (hVA0.1.leaf_flag ⟨I.t, ht0_lt, ht0_act⟩).1.mpr (by wr_omega)
            dsimp only at h1; wr_omega
          rw [← hEq, (hVA0.1.arena_edge_of_half ⟨I.t, ht0_lt, ht0_act⟩ hd0 h' hh').2.1]; exact hh'
        have h0_lt := ((hVA0.1.node_dll I.t ht0_lt ht0_act).1.bounds _ h0_dll).2
        rw [← he2h, he2h_S] at h0_lt; wr_omega
      have hhn0' : S'.hNode.getD (2 * tej) 0 = I.t := by
        rw [hSp.hNode_old tej hte_act (2 * tej) (by simp), hhn0, ite_eq_right (fun h0 => h2te_not_Ci h0.2)]
      have hnj_ne_t : nj ≠ I.t := by have := hVA0.1.active_lt I.t ht0_lt ht0_act; wr_omega
      have hhn1' : S'.hNode.getD (2 * tej + 1) 0 = nj := by
        rw [hSp.hNode_old tej hte_act (2 * tej + 1) (by simp), hhn1, ite_eq_right (fun h0 => hnj_ne_t h0.1)]
      have hadj' : S'.activeTree.Adj ⟨nj, hnj_lt', hnj_act'⟩ ⟨I.t, ht_act'.1, ht_act'.2.1⟩ :=
        ⟨fun h => hnj_ne_t (congrArg Subtype.val h), tej, hte_act', Or.inr ⟨hhn0', hhn1'⟩⟩
      refine ⟨hnj_lt', hnj_act', hte_act', hhn0', hhn1', hadj', ?_⟩
      intro hV0 ht0 hta0 hd0
      have hpi_nj : π ⟨nj, hnj_lt', hnj_act'⟩ = ⟨nj, hnj, ha⟩ := Subtype.ext (by rw [hπ, ite_eq_right hnj_ne])
      have hpi_t : π ⟨I.t, ht_act'.1, ht_act'.2.1⟩ = ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ :=
        Subtype.ext (by rw [hπ, ite_eq_right ht_ne_nN])
      have hne_pi : π ⟨nj, hnj_lt', hnj_act'⟩ ≠ π ⟨I.t, ht_act'.1, ht_act'.2.1⟩ := by
        rw [hpi_nj, hpi_t]; exact hadj.ne
      have hadh_eq := hSO.contracted.adh_eq ⟨nj, hnj_lt', hnj_act'⟩ ⟨I.t, ht_act'.1, ht_act'.2.1⟩ hadj' hne_pi
      rw [hpi_nj, hpi_t] at hadh_eq
      exact hadh_eq.symm.trans (hadh_j hV0 ht0 hta0 hd0)
  · -- `adhSize_eq`
    intro hV0 ht0 hta0 hd0
    rw [hSO.adhSize_eq, hinv.adhSize_eq hV0 ht0 hta0 hd0]
    have hlam_eq : (hinv.validAdh.1.toSBD.torso ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩).lam
        (Ci.toFinset.image (arenaEdgeNbr hinv.validAdh.1 ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ hSO.deg_t)) =
        (hV0.toSBD.torso ⟨I.t, ht0, hta0⟩).lam
          (Ci.toFinset.image (arenaEdgeNbr hV0 ⟨I.t, ht0, hta0⟩ hd0)) := by
      unfold HGraph.lam; exact congrArg Finset.card (hbd_eq_orig hV0 ht0 hta0 hd0)
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hge2, Finset.sup_insert]
    change max (max hV0.toSBD.adhSize _)
      ((hinv.validAdh.1.toSBD.torso ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩).lam
        (Ci.toFinset.image (arenaEdgeNbr hinv.validAdh.1 ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ hSO.deg_t))) = _
    rw [hlam_eq]
    exact (sup_assoc _ _ _).trans (congrArg (fun x => hV0.toSBD.adhSize ⊔ x) (sup_comm _ _))

/-- Pure inductive step of `sbdSplitFamily` when `(csrSlice off edges i).length < 2`. -/
private lemma splitFam_step_lt2 {w : ℕ} {I : SplitFamilyIn} {i : ℕ}
    {S : SBDState} {nodeOut' vOut' bdOut' gBdOut' touched' mapOut' : List ℕ}
    (hi : i < I.numParts) (hlt2 : (csrSlice I.off I.edges i).length < 2)
    (hinv : SplitFamLoopInv w I i S nodeOut' vOut' bdOut' gBdOut' touched' mapOut')
    (hno_lt : i < nodeOut'.length) :
    SplitFamLoopInv w I (i + 1) S (nodeOut'.set i I.t)
      vOut' bdOut' gBdOut' touched' mapOut' := by
  have hnot : ¬ (2 ≤ (csrSlice I.off I.edges i).length) := by wr_omega
  refine ⟨by wr_omega, hinv.validAdh, hinv.addrs, hinv.t_act, hinv.caps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hinv.nSize_t, ⟨by rw [List.length_set]; exact hinv.buf_lens.1, hinv.buf_lens.2⟩, ?_, ?_, ?_, ?_, ?_,
    by rw [csrBigParts_succ_lt2 hnot]; exact hinv.chain⟩
  · rw [csrCntGe2_succ, ite_eq_right hnot, Nat.add_zero]; exact hinv.nNext
  · rw [csrCntGe2_succ, ite_eq_right hnot, Nat.add_zero]; exact hinv.teNext
  · rw [csrSumIncGe2_succ, ite_eq_right hnot, Nat.add_zero]; exact hinv.adhNext
  · rw [csrSumIncGe2_succ, ite_eq_right hnot, Nat.add_zero]; exact hinv.vNext
  · rw [csrSumLenGe2_succ, csrCntGe2_succ, ite_eq_right hnot, ite_eq_right hnot, Nat.add_zero, Nat.add_zero]; exact hinv.eNext
  · rw [csrSumIncGe2_succ, ite_eq_right hnot, Nat.add_zero]; exact hinv.iNext
  · rw [csrCntGe2_succ, ite_eq_right hnot, Nat.add_zero]; exact hinv.numE
  · rw [csrSumIncGe2_succ, ite_eq_right hnot, Nat.add_zero]; exact hinv.totInc
  · intro lv hlv
    rw [csrSumLenGe2_succ, csrCntGe2_succ, ite_eq_right hnot, ite_eq_right hnot, Nat.add_zero, Nat.add_zero]
    exact hinv.vDeg lv hlv
  · rw [csrSumLenGe2_succ, csrCntGe2_succ, ite_eq_right hnot, ite_eq_right hnot, Nat.add_zero, Nat.add_zero]
    exact hinv.nDeg_t
  · intro j hj hjge
    have hne : j ≠ i := fun h => by subst h; wr_omega
    rw [hg_getD_set_ne (Ne.symm hne)]; exact hinv.nodeOut_ge2 j (by wr_omega) hjge
  · intro j hj hjlt
    by_cases hji : j = i
    · subst hji; exact hg_getD_set_self hno_lt
    · rw [hg_getD_set_ne (Ne.symm hji)]; exact hinv.nodeOut_lt2 j (by wr_omega) hjlt
  · intro e he0 hun
    exact hinv.unsplit e he0 (fun j hj => hun j (by wr_omega))
  · intro j hj hjge
    have hne : j ≠ i := fun h => by subst h; wr_omega
    exact hinv.created j (by wr_omega) hjge
  · intro hV0 ht0 hta0 hd0
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hnot]
    exact hinv.adhSize_eq hV0 ht0 hta0 hd0

/-- Pure post-loop extraction of `SplitFamilyPost` from `SplitFamLoopInv` at `i = numParts`. -/
private lemma splitFam_finish {w : ℕ} {I : SplitFamilyIn}
    {S' : SBDState} {nodeOut' vOut' bdOut' gBdOut' touched' mapOut' : List ℕ}
    (hVA0 : I.S0.ValidAdh I.G) (ht0_lt : I.t < I.S0.capN)
    (ht0_act : I.S0.nActive.getD I.t 0 = 1) (ht0_int : I.S0.nIsLeaf.getD I.t 0 = 0)
    (hCSR : ValidCSROff I.off I.edges I.numParts) (hEnd : I.edges.Nodup)
    (hEsub : ∀ e ∈ I.edges, e ∈ I.S0.torsoEdgeSet I.t)
    (hdeg3 : 3 + (csrSumLenGe2 I.off I.edges I.numParts - csrCntGe2 I.off I.edges I.numParts) ≤
      I.S0.nDeg.getD I.t 0)
    (hinv : SplitFamLoopInv w I I.numParts S' nodeOut' vOut' bdOut' gBdOut' touched' mapOut') :
    SplitFamilyPost I S' nodeOut' := by
  classical
  refine ⟨hinv.validAdh, hinv.t_act, hinv.caps, hinv.nNext, hinv.teNext, hinv.buf_lens.1,
    hinv.nodeOut_ge2, hinv.nodeOut_lt2, ?_, ?_, hinv.chain, hinv.adhNext, hinv.vNext, hinv.eNext,
    hinv.iNext, hinv.numE, hinv.totInc, hinv.nSize_t⟩
  · -- `unsplit_adj_adh`
    rintro x hx0 hxa0 ⟨e, he0, heNot, hnbr_x⟩
    have hun := hinv.unsplit e he0 (fun j _ _ hm => heNot (csrSlice_mem_edges hm))
    have ht0_deg : 2 ≤ I.S0.activeTree.degree ⟨I.t, ht0_lt, ht0_act⟩ := by
      by_contra hlt; have h1 := (hVA0.1.leaf_flag ⟨I.t, ht0_lt, ht0_act⟩).1.mpr (by wr_omega)
      dsimp only at h1; wr_omega
    have ht' : 2 ≤ S'.activeTree.degree ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ := by
      have hnd := sbd_node_deg_eq hinv.validAdh.1 ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩
      dsimp only at hnd; rw [hinv.nDeg_t] at hnd; wr_omega
    have hun2 := hun.2.2.2 hVA0.1 ht0_lt ht0_act ht0_deg ht'
    let s' := arenaEdgeNbr hinv.validAdh.1 ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩ ht' e
    have hs'_val : s'.1 = x := by
      dsimp only [s']
      rw [hun2.1, arenaEdgeNbr_val hVA0.1 ht0_deg he0, hnbr_x]
    have hx' : x < S'.capN := hs'_val ▸ s'.2.1
    have hxa' : S'.nActive.getD x 0 = 1 := hs'_val ▸ s'.2.2
    have hs'_eq : (⟨x, hx', hxa'⟩ : S'.ActiveNode) = s' := Subtype.ext hs'_val.symm
    refine ⟨hx', hxa', hs'_eq.symm ▸ (arenaEdgeNbr_adj hinv.validAdh.1 ht' hun.1).symm, ?_⟩
    intro hV0 ht0' hta0' hx0' hxa0'
    have hV0_eq : hV0 = hVA0.1 := Subsingleton.elim _ _
    subst hV0_eq
    have hs0_eq : (⟨x, hx0', hxa0'⟩ : I.S0.ActiveNode) =
        arenaEdgeNbr hVA0.1 ⟨I.t, ht0_lt, ht0_act⟩ ht0_deg e :=
      Subtype.ext (by rw [arenaEdgeNbr_val hVA0.1 ht0_deg he0, hnbr_x])
    rw [hs'_eq, hs0_eq]
    unfold SuperbranchDecomp.adh
    rw [hun2.2]
  · -- `isSplitFamily`
    intro hV0 ht0_lt ht0_act ht0_deg
    let t0 : I.S0.ActiveNode := ⟨I.t, ht0_lt, ht0_act⟩
    let t' : S'.ActiveNode := ⟨I.t, hinv.t_act.1, hinv.t_act.2.1⟩
    let partNbrs : ℕ → Finset I.S0.ActiveNode := fun i =>
      (csrSlice I.off I.edges i).toFinset.image (arenaEdgeNbr hV0 t0 ht0_deg)
    let idxs := (Finset.range I.numParts).filter fun i => 2 ≤ (csrSlice I.off I.edges i).length
    let 𝒞 := idxs.image partNbrs
    have hpart_ne : ∀ i ∈ idxs, (partNbrs i).Nonempty := fun i hi => by
      have hge := (Finset.mem_filter.mp hi).2
      have hne : csrSlice I.off I.edges i ≠ [] := fun h => by simp [h] at hge
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨arenaEdgeNbr hV0 t0 ht0_deg e, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)⟩
    have hpart_disj : ∀ i ∈ idxs, ∀ j ∈ idxs, i ≠ j → Disjoint (partNbrs i) (partNbrs j) := fun i hi j hj hne => by
      rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e2, he2, heq⟩ := Finset.mem_image.mp h2
      have he1' := hEsub e1 (csrSlice_mem_edges (List.mem_toFinset.mp he1))
      have he2' := hEsub e2 (csrSlice_mem_edges (List.mem_toFinset.mp he2))
      have he12 : e2 = e1 := arenaEdgeNbr_injOn hV0 ht0_deg he2' he1' heq
      subst he12
      exact Finset.disjoint_left.mp
        (csrSlice_disjoint hCSR hEnd (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hne) he1 he2
    have hpart_inj : ∀ i ∈ idxs, ∀ j ∈ idxs, partNbrs i = partNbrs j → i = j := fun i hi j hj heq => by
      by_contra hne
      obtain ⟨s, hs⟩ := hpart_ne i hi
      exact Finset.disjoint_left.mp (hpart_disj i hi j hj hne) hs (heq ▸ hs)
    -- Map each `C ∈ 𝒞` to the unique `i ∈ idxs` with `partNbrs i = C`, then to `⟨nodeOut[i], ...⟩`.
    let idxOf (C : Finset I.S0.ActiveNode) : ℕ :=
      if h : ∃ i ∈ idxs, partNbrs i = C then h.choose else 0
    have hidxOf_eq : ∀ i ∈ idxs, idxOf (partNbrs i) = i := fun i hi => by
      have hex : ∃ j ∈ idxs, partNbrs j = partNbrs i := ⟨i, hi, rfl⟩
      dsimp only [idxOf]; rw [dite_eq_left hex]
      exact hpart_inj _ hex.choose_spec.1 i hi hex.choose_spec.2
    let nodeOf (C : Finset I.S0.ActiveNode) : S'.ActiveNode :=
      if h : idxOf C ∈ idxs then
        let i := idxOf C
        let hc := hinv.created i (Finset.mem_range.mp (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2
        ⟨I.S0.nodeNext + csrCntGe2 I.off I.edges i, hc.choose, hc.choose_spec.choose⟩
      else t'
    have hnodeOf_val : ∀ i ∈ idxs, (nodeOf (partNbrs i)).1 = I.S0.nodeNext + csrCntGe2 I.off I.edges i := fun i hi => by
      dsimp only [nodeOf]; rw [hidxOf_eq i hi, dite_eq_left hi]
    refine ⟨nodeOf, ⟨ht0_deg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro C hC
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
      intro s hs; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      change _ ∈ I.S0.activeTree.neighborFinset t0
      exact (SimpleGraph.mem_neighborFinset ..).mpr (arenaEdgeNbr_adj hV0 ht0_deg (hEsub e (csrSlice_mem_edges (List.mem_toFinset.mp he))))
    · intro C1 hC1 C2 hC2 hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC1
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC2
      exact hpart_disj i hi j hj (fun h => hne (by rw [h]))
    · intro C hC
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
      have hsub : (csrSlice I.off I.edges i).toFinset ⊆ I.S0.torsoEdgeSet I.t := fun e he =>
        hEsub e (csrSlice_mem_edges (List.mem_toFinset.mp he))
      have hcard : (partNbrs i).card = (csrSlice I.off I.edges i).length := by
        dsimp only [partNbrs]
        rw [Finset.card_image_of_injOn ((arenaEdgeNbr_injOn hV0 ht0_deg).mono (Finset.coe_subset.mpr hsub)),
          List.toFinset_card_of_nodup (csrSlice_nodup hEnd i)]
      change 2 ≤ (partNbrs i).card
      rw [hcard]; exact (Finset.mem_filter.mp hi).2
    · have hnd := sbd_node_deg_eq hinv.validAdh.1 t'
      have hnd' : S'.nDeg.getD I.t 0 = S'.activeTree.degree t' := hnd
      rw [hinv.nDeg_t] at hnd'
      change 3 ≤ S'.activeTree.degree t'; wr_omega
    · intro C1 hC1 C2 hC2 heq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC1
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC2
      have hval := congrArg Subtype.val heq
      rw [hnodeOf_val i hi, hnodeOf_val j hj] at hval
      have hij : i = j := by
        by_contra hne
        have hlt_cnt : ∀ a b, a < b → 2 ≤ (csrSlice I.off I.edges a).length →
            csrCntGe2 I.off I.edges a < csrCntGe2 I.off I.edges b := by
          intro a b hab ha
          have h1 : csrCntGe2 I.off I.edges a + 1 = csrCntGe2 I.off I.edges (a + 1) := by
            rw [csrCntGe2_succ, ite_eq_left ha]
          have hmono : ∀ u v, u ≤ v → csrCntGe2 I.off I.edges u ≤ csrCntGe2 I.off I.edges v := by
            intro u v huv; induction huv with | refl => exact le_rfl | step _ ih => rw [csrCntGe2_succ]; split_ifs <;> wr_omega
          have := hmono (a + 1) b (by wr_omega); wr_omega
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hlt_cnt i j hlt (Finset.mem_filter.mp hi).2; wr_omega
        · have := hlt_cnt j i hlt (Finset.mem_filter.mp hj).2; wr_omega
      rw [hij]
    · intro C hC
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
      dsimp only [nodeOf]; rw [hidxOf_eq i hi, dite_eq_left hi]
      exact (hinv.created i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2).choose_spec.choose_spec.2.2.2.1
    · intro C hC
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
      dsimp only [nodeOf]; rw [hidxOf_eq i hi, dite_eq_left hi]
      exact (hinv.created i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2).choose_spec.choose_spec.2.2.2.2 hV0 ht0_lt ht0_act ht0_deg
    · rw [hinv.adhSize_eq hV0 ht0_lt ht0_act ht0_deg]
      congr 1
      change idxs.sup (fun i => (hV0.toSBD.torso t0).lam (partNbrs i)) =
        (idxs.image partNbrs).sup (fun C => (hV0.toSBD.torso t0).lam C)
      rw [Finset.sup_image]; rfl
    · intro i hi hge
      have hi_mem : i ∈ idxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hge⟩
      rw [hnodeOf_val i hi_mem, hinv.nodeOut_ge2 i hi hge]

/-- Pure loop-body precondition bundle for calling `sbdSplit` at step `i` of `sbdSplitFamily`. -/
private lemma splitFam_call_pre {w : ℕ} {I : SplitFamilyIn} {i : ℕ}
    {S : SBDState} {nodeOut' vOut' bdOut' gBdOut' touched' mapOut' : List ℕ}
    (hCSR : ValidCSROff I.off I.edges I.numParts) (hEnd : I.edges.Nodup)
    (hEsub : ∀ e ∈ I.edges, e ∈ I.S0.torsoEdgeSet I.t)
    (hdeg3 : 3 + (csrSumLenGe2 I.off I.edges I.numParts - csrCntGe2 I.off I.edges I.numParts) ≤
      I.S0.nDeg.getD I.t 0)
    (hnCap : I.S0.nodeNext + I.numParts ≤ I.S0.capN)
    (hteCap : I.S0.teNext + I.numParts ≤ I.S0.capTE)
    (haCap : I.S0.adhNext + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.capA)
    (hvCap : I.S0.vNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.hg.capV)
    (heCap : I.S0.hg.edgeNext + I.edges.length + 2 * I.numParts ≤ I.S0.hg.capE)
    (hiCap : I.S0.hg.incNext + 3 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.hg.capI)
    (hvOcap : (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.vOut.length)
    (hbdOcap : (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.bdOut.length)
    (hgbdOcap : (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.gBdOut.length)
    (htcCap : 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.touched.length)
    (hmoCap : I.edges.length ≤ I.mapOut.length)
    (hnW : I.S0.nodeNext + I.numParts < 2 ^ w)
    (hteW : 2 * (I.S0.teNext + I.numParts) < 2 ^ w)
    (haW : I.S0.adhNext + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum < 2 ^ w)
    (hvW : I.S0.vNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w)
    (_h2sumW : 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w)
    (hnumW : I.S0.hg.numEdges + 2 * I.numParts + 4 < 2 ^ w)
    (htotW : I.S0.hg.totalInc + 3 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum < 2 ^ w)
    (hdegW : ∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + I.edges.length + 2 * I.numParts + 3 < 2 ^ w)
    (hszW : I.S0.nSize.getD I.t 0 + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w)
    (hCsumW : I.edges.length + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w)
    (hi : i < I.numParts) (hge2 : 2 ≤ (csrSlice I.off I.edges i).length)
    (hinv : SplitFamLoopInv w I i S nodeOut' vOut' bdOut' gBdOut' touched' mapOut') :
    let Ci := csrSlice I.off I.edges i
    let sumCi := (Ci.map fun e => (S.hg.toHGraph.inc e).card).sum
    Ci.Nodup ∧ (∀ e ∈ Ci, e ∈ S.torsoEdgeSet I.t) ∧
    Ci.length + 2 ≤ S.nDeg.getD I.t 0 ∧
    S.nodeNext + 1 ≤ S.capN ∧ S.teNext + 1 ≤ S.capTE ∧
    S.adhNext + sumCi ≤ S.capA ∧ S.vNext + 2 * sumCi ≤ S.hg.capV ∧
    S.hg.edgeNext + Ci.length + 2 ≤ S.hg.capE ∧ S.hg.incNext + 3 * sumCi ≤ S.hg.capI ∧
    sumCi ≤ vOut'.length ∧ sumCi ≤ bdOut'.length ∧ sumCi ≤ gBdOut'.length ∧
    2 * sumCi ≤ touched'.length ∧ Ci.length ≤ mapOut'.length ∧
    S.nodeNext + 1 < 2 ^ w ∧ 2 * (S.teNext + 1) < 2 ^ w ∧
    S.adhNext + sumCi < 2 ^ w ∧ S.vNext + 2 * sumCi + 1 < 2 ^ w ∧
    2 * sumCi + 1 < 2 ^ w ∧ S.hg.numEdges + 4 < 2 ^ w ∧
    S.hg.totalInc + 3 * sumCi < 2 ^ w ∧
    (∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + Ci.length + 3 < 2 ^ w) ∧
    S.nSize.getD I.t 0 + sumCi + 2 < 2 ^ w ∧
    Ci.length + 2 * sumCi + 2 < 2 ^ w ∧
    edgeSetWork S.hg.toHGraph Ci = edgeSetWork I.S0.hg.toHGraph Ci := by
  intro Ci sumCi
  have hCi_sub0 : ∀ e ∈ Ci, e ∈ I.S0.torsoEdgeSet I.t := fun e he => hEsub e (csrSlice_mem_edges he)
  have hCi_unsplit : ∀ e ∈ Ci, ∀ j < i, 2 ≤ (csrSlice I.off I.edges j).length →
      e ∉ csrSlice I.off I.edges j := fun e he j hj _ hm =>
    Finset.disjoint_left.mp (csrSlice_disjoint hCSR hEnd hi (by wr_omega) (by wr_omega))
      (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hm)
  have hCi_subS : ∀ e ∈ Ci, e ∈ S.torsoEdgeSet I.t := fun e he =>
    (hinv.unsplit e (hCi_sub0 e he) (hCi_unsplit e he)).1
  have hsum_eq : sumCi = (Ci.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
    dsimp only [sumCi]; congr 1; apply List.map_congr_left
    intro e he; exact (hinv.unsplit e (hCi_sub0 e he) (hCi_unsplit e he)).2.1
  have hwork_eq : edgeSetWork S.hg.toHGraph Ci = edgeSetWork I.S0.hg.toHGraph Ci := by
    unfold edgeSetWork; congr 2; apply List.map_congr_left
    intro e he; rw [(hinv.unsplit e (hCi_sub0 e he) (hCi_unsplit e he)).2.1]
  have hcnt_le : csrCntGe2 I.off I.edges i + 1 ≤ I.numParts := by
    have := csrCntGe2_le_i I.off I.edges i; wr_omega
  have hlen_le : csrSumLenGe2 I.off I.edges i + Ci.length ≤ I.edges.length := by
    have h1 : csrSumLenGe2 I.off I.edges (i + 1) ≤ I.off.getD (i + 1) 0 := csrSumLenGe2_le_off hCSR (i + 1) (by wr_omega)
    have h2 : I.off.getD (i + 1) 0 ≤ I.edges.length := validCSROff_le_len hCSR (i + 1) (by wr_omega)
    rw [csrSumLenGe2_succ, ite_eq_left hge2] at h1
    change csrSumLenGe2 I.off I.edges i + (csrSlice I.off I.edges i).length ≤ I.edges.length; wr_omega
  have hinc_le : csrSumIncGe2 I.S0.hg.toHGraph I.off I.edges i + sumCi ≤
      (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
    have h1 := csrSumIncGe2_le_take I.S0.hg.toHGraph hCSR (i + 1) (by wr_omega)
    rw [csrSumIncGe2_succ, ite_eq_left hge2, ← hsum_eq] at h1
    have h2 : ((I.edges.take (I.off.getD (i + 1) 0)).map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤
        (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
      have ht := List.take_append_drop (I.off.getD (i + 1) 0) I.edges
      conv_rhs => rw [← ht, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    wr_omega
  have hdeg_ok : Ci.length + 2 ≤ S.nDeg.getD I.t 0 := by
    rw [hinv.nDeg_t]
    have hm := csrSumLen_sub_cnt_mono I.off I.edges (show i + 1 ≤ I.numParts by wr_omega)
    rw [csrSumLenGe2_succ, csrCntGe2_succ, ite_eq_left hge2, ite_eq_left hge2] at hm
    have hle := csrCntGe2_le_sumLen I.off I.edges i
    change (csrSlice I.off I.edges i).length + 2 ≤ _; wr_omega
  refine ⟨csrSlice_nodup hEnd i, hCi_subS, hdeg_ok,
    by rw [hinv.nNext, hinv.caps.1]; wr_omega,
    by rw [hinv.teNext, hinv.caps.2.1]; wr_omega,
    by rw [hinv.caps.2.2.1]; have := hinv.adhNext; wr_omega,
    by rw [hinv.caps.2.2.2.2.1]; have := hinv.vNext; wr_omega,
    by rw [hinv.eNext, hinv.caps.2.2.2.2.2.1]; wr_omega,
    by rw [hinv.caps.2.2.2.2.2.2]; have := hinv.iNext; wr_omega,
    by rw [hinv.buf_lens.2.1]; wr_omega,
    by rw [hinv.buf_lens.2.2.1]; wr_omega,
    by rw [hinv.buf_lens.2.2.2.1]; wr_omega,
    by rw [hinv.buf_lens.2.2.2.2.1]; wr_omega,
    by rw [hinv.buf_lens.2.2.2.2.2]; wr_omega,
    by rw [hinv.nNext]; wr_omega,
    by rw [hinv.teNext]; wr_omega,
    by have := hinv.adhNext; wr_omega,
    by have := hinv.vNext; wr_omega,
    by wr_omega,
    by rw [hinv.numE]; wr_omega,
    by have := hinv.totInc; wr_omega,
    fun lv hlv => by
      have h1 := hinv.vDeg lv (hinv.caps.2.2.2.2.1 ▸ hlv)
      have h2 := hdegW lv (hinv.caps.2.2.2.2.1 ▸ hlv)
      wr_omega,
    by have := hinv.nSize_t; wr_omega,
    by wr_omega,
    hwork_eq⟩

lemma splitFam_buf_unfold (I : SplitFamilyIn)
    (offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (nodeOut' vOut' bdOut' gBdOut' touched' mapOut' : List ℕ)
    (a0' a1' b0' b1' c0' c1' : ℕ) :
    sbdSplitFamBufAssn I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
      nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1' =
      Assn.list offP I.off * Assn.list edgesP I.edges * Assn.list nodeOutP nodeOut' *
      Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * Assn.list gBdOutP gBdOut' *
      Assn.list tcP touched' * Assn.list moP mapOut' *
      (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') *
      (om2P ↦ c0') * (om2P + 1 ↦ c1') := rfl

/-- Loop-state bundle for `sbdSplitFamily_meets`. -/
private structure SplitFamLoopState where
  i : ℕ
  S : SBDState
  nodeOut : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ
  a0 : ℕ
  a1 : ℕ
  b0 : ℕ
  b1 : ℕ
  c0 : ℕ
  c1 : ℕ
  lo : ℕ
  hi : ℕ
  len : ℕ
  tC : ℕ

set_option maxHeartbeats 500000 in
/-- **Korhonen, Lemma 8.3 (`lem:superbdsplittingalgo`)**:
`sbdSplitFamily` splits internal node `t` along a CSR-encoded family of pairwise disjoint edge
subsets in deterministic time `1700 * edgeSetWork S0.hg edges + 4000 * numParts + 60`
(`= O((|E(torso(t))| + 1) · (adhsize(𝒯) + 1))`). -/
theorem sbdSplitFamily_meets {w : ℕ} {p : Program} {f splitP : ℕ}
    (hp : p.procs[f]? = some (sbdSplitFamily splitP))
    (hsplit : Meets w p splitP ((sbdSplitSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.2.2.1.hg.toHGraph x.2.2.2.2.1 + 2200)) :
    Meets w p f ((sbdSplitFamilySpec w).withCost fun I _ =>
      1700 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 60) := by
  sep_enter I with hVA0 ht0_lt ht0_act ht0_int hCSR hEnd hEsub hdeg3
    hnCap hteCap haCap hvCap heCap hiCap hnoCap hvOcap hbdOcap hgbdOcap htcCap hmoCap
    hnpW hnW hteW haW hvW h2sumW hnumW htotW hdegW hszW hCsumW
    hAddrs hoffP hedgesP hnoP hvOP hbdOP hgbdOP htcP hmoP hohP ho2P hom2P
  sep_step -- i := 0
  -- Registers: [sbdDescP, t, offP, edgesP, numParts, nodeOutP, vOutP, bdOutP, gBdOutP, touchedP,
  --             mapOutP, outHdrP, out2P, outM2P, i, lo, hi, len, tC]
  sep_while (fun (q : SplitFamLoopState) =>
    (⟨[I.L.descP, I.t, offP, edgesP, I.numParts, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP,
        ohP, o2P, om2P, q.i, q.lo, q.hi, q.len, q.tC],
      SplitFamLoopInv w I q.i q.S q.nodeOut q.vOut q.bdOut q.gBdOut q.touched q.mapOut,
      1700 * ((I.edges.drop (I.off.getD q.i 0)).map fun e => (I.S0.hg.toHGraph.inc e).card + 1).sum +
        4000 * (I.numParts - q.i) + 30,
      [sbdAssn I.L q.S,
       sbdSplitFamBufAssn I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
         q.nodeOut q.vOut q.bdOut q.gBdOut q.touched q.mapOut q.a0 q.a1 q.b0 q.b1 q.c0 q.c1]⟩ : SInv))
    (fun q => I.numParts - q.i)
    from ⟨0, I.S0, I.nodeOut, I.vOut, I.bdOut, I.gBdOut, I.touched, I.mapOut, a0, a1, b0, b1, c0, c1, 0, 0, 0, 0⟩
    with ⟨qi, qS, qnodeOut, qvOut, qbdOut, qgBdOut, qtouched, qmapOut, qa0, qa1, qb0, qb1, qc0, qc1, qlo, qhi, qlen, qtC⟩
  · sep_apply (splitFam_buf_unfold I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
      qnodeOut qvOut qbdOut qgBdOut qtouched qmapOut qa0 qa1 qb0 qb1 qc0 qc1)
    have hi : qi < I.numParts := hcond
    have hoff_len := hCSR.1
    have hlo_lt : qi < I.off.length := by wr_omega
    have hhi_lt : qi + 1 < I.off.length := by wr_omega
    have hlo_g : I.off[qi]'hlo_lt = I.off.getD qi 0 := (List.getD_eq_getElem I.off 0 hlo_lt).symm
    have hhi_g : I.off[qi + 1]'hhi_lt = I.off.getD (qi + 1) 0 := (List.getD_eq_getElem I.off 0 hhi_lt).symm
    have hle_lohi : I.off.getD qi 0 ≤ I.off.getD (qi + 1) 0 := hCSR.2.2.2 qi hi
    have hhi_le_e : I.off.getD (qi + 1) 0 ≤ I.edges.length := validCSROff_le_len hCSR (qi + 1) (by wr_omega)
    have hlen_eq : I.off.getD (qi + 1) 0 - I.off.getD qi 0 = (csrSlice I.off I.edges qi).length :=
      (csrSlice_length hCSR hi).symm
    have hno_lt : qi < qnodeOut.length := by rw [hinv.buf_lens.1]; wr_omega
    have hnoP' : nodeOutP + qnodeOut.length < 2 ^ w := by rw [hinv.buf_lens.1]; exact hnoP
    have hdrop_eq := csrSum_drop_work I.S0.hg.toHGraph hCSR hi
    sep_step; rw [hlo_g] at hlo; subst hlo
    sep_step
    have hhi_eq : hi_1 = I.off.getD (qi + 1) 0 := by rw [← hhi_g]; assumption
    subst hhi_eq
    sep_step; try subst hlen
    sep_step
    · -- Branch `2 ≤ len`: slice `edges`, call `splitP`, store `tC` at `nodeOut[i]`
      have hge2 : 2 ≤ (csrSlice I.off I.edges qi).length := by wr_omega
      have hpre := splitFam_call_pre hCSR hEnd hEsub hdeg3 hnCap hteCap haCap hvCap heCap hiCap
        hvOcap hbdOcap hgbdOcap htcCap hmoCap hnW hteW haW hvW h2sumW hnumW htotW hdegW hszW hCsumW
        hi hge2 hinv
      sep_apply (assn_list_csrSlice edgesP hCSR hi)
      rw [hlen_eq]
      have hE_sliceP : edgesP + I.off.getD qi 0 + (csrSlice I.off I.edges qi).length < 2 ^ w := by
        rw [← hlen_eq]; wr_omega
      have hvOP' : vOutP + qvOut.length < 2 ^ w := by rw [hinv.buf_lens.2.1]; exact hvOP
      have hbdOP' : bdOutP + qbdOut.length < 2 ^ w := by rw [hinv.buf_lens.2.2.1]; exact hbdOP
      have hgbdOP' : gBdOutP + qgBdOut.length < 2 ^ w := by rw [hinv.buf_lens.2.2.2.1]; exact hgbdOP
      have htcP' : tcP + qtouched.length < 2 ^ w := by rw [hinv.buf_lens.2.2.2.2.1]; exact htcP
      have hmoP' : moP + qmapOut.length < 2 ^ w := by rw [hinv.buf_lens.2.2.2.2.2]; exact hmoP
      obtain ⟨hCnd, hCsub, hCcompl, hnCap1, hteCap1, haCap1, hvCap1, heCap1, hiCap1,
        hvO1, hbdO1, hgbdO1, htc1, hmo1, hnW1, hteW1, haW1, hvW1, h2sumW1, hnumW1, htotW1,
        hdegW1, hszW1, hCsumW1, hwork_eq⟩ := hpre
      have hVA1 := hinv.validAdh; have hAd1 := hinv.addrs
      have ht_lt1 := hinv.t_act.1; have ht_act1 := hinv.t_act.2.1; have ht_int1 := hinv.t_act.2.2
      sep_step -- associate `Stmt.seq`
      sep_step from (I.G, I.L, qS, I.t, csrSlice I.off I.edges qi,
        qvOut, qbdOut, qgBdOut, qtouched, qmapOut)
      clear hCnd hCsub hCcompl hnCap1 hteCap1 haCap1 hvCap1 heCap1 hiCap1
        hvO1 hbdO1 hgbdO1 htc1 hmo1 hnW1 hteW1 haW1 hvW1 h2sumW1 hnumW1 htotW1
        hdegW1 hszW1 hCsumW1 hVA1 hAd1 ht_lt1 ht_act1 ht_int1
      sep_apply (assn_list_csrSlice edgesP hCSR hi).symm
      have htC_W : qS.nodeNext < 2 ^ w := by rw [hinv.nNext]; have := csrCntGe2_le_i I.off I.edges qi; wr_omega
      have hinv' := splitFam_step_ge2 hVA0 ht0_lt ht0_act ht0_int hCSR hEnd hEsub hi hge2 hinv
        ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› hno_lt
      sep_step -- mem[nodeOutP + i] := tC
      sep_apply (splitFam_buf_unfold I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        (qnodeOut.set qi qS.nodeNext) vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1').symm
      sep_step -- i := i + 1
      sep_exists ⟨qi + 1, S', qnodeOut.set qi qS.nodeNext, vOut', bdOut', gBdOut', touched', mapOut',
        a0', a1', b0', b1', c0', c1', I.off.getD qi 0, I.off.getD (qi + 1) 0,
        (csrSlice I.off I.edges qi).length, qS.nodeNext⟩
      · rw [hwork_eq, edgeSetWork] at *; rw [hdrop_eq]; push_cast; wr_omega
    · -- Branch `len < 2`: store `t` at `nodeOut[i]`
      have hlt2 : (csrSlice I.off I.edges qi).length < 2 := by wr_omega
      have ht_W : I.t < 2 ^ w := lt_of_lt_of_le (hVA0.1.active_lt I.t ht0_lt ht0_act) (by wr_omega)
      have hinv' := splitFam_step_lt2 hi hlt2 hinv hno_lt
      sep_step -- mem[nodeOutP + i] := t
      sep_apply (splitFam_buf_unfold I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        (qnodeOut.set qi I.t) qvOut qbdOut qgBdOut qtouched qmapOut qa0 qa1 qb0 qb1 qc0 qc1).symm
      sep_step -- i := i + 1
      sep_exists ⟨qi + 1, qS, qnodeOut.set qi I.t, qvOut, qbdOut, qgBdOut, qtouched, qmapOut,
        qa0, qa1, qb0, qb1, qc0, qc1, I.off.getD qi 0, I.off.getD (qi + 1) 0,
        I.off.getD (qi + 1) 0 - I.off.getD qi 0, qtC⟩
  · -- Loop exit (`i = numParts`)
    have hi_eq : qi = I.numParts := by have := hinv.hi; wr_omega
    have hinvN : SplitFamLoopInv w I I.numParts qS qnodeOut qvOut qbdOut qgBdOut qtouched qmapOut :=
      hi_eq ▸ hinv
    have hPost := splitFam_finish hVA0 ht0_lt ht0_act ht0_int hCSR hEnd hEsub hdeg3 hinvN
    sep_run
    · exact hinvN.buf_lens.2.1
    · exact hinvN.buf_lens.2.2.1
    · exact hinvN.buf_lens.2.2.2.1
    · exact hinvN.buf_lens.2.2.2.2.1
    · exact hinvN.buf_lens.2.2.2.2.2
    · exact hinvN.addrs
  · -- Initial credit bound & initial invariant (`i = 0`)
    have hdrop0 : I.edges.drop (I.off.getD 0 0) = I.edges := by rw [hCSR.2.1, List.drop_zero]
    rw [hdrop0, edgeSetWork]; wr_omega
  · refine ⟨Nat.zero_le _, hVA0, hAddrs, ⟨ht0_lt, ht0_act, ht0_int⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by simp [csrCntGe2], by simp [csrCntGe2], by simp [csrSumIncGe2], by simp [csrSumIncGe2],
      by simp [csrSumLenGe2, csrCntGe2], by simp [csrSumIncGe2], by simp [csrCntGe2],
      by simp [csrSumIncGe2], fun lv _ => by simp [csrSumLenGe2, csrCntGe2],
      by simp [csrSumLenGe2, csrCntGe2], le_rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun e he _ => ⟨he, rfl, rfl, fun hV0 _ _ _ _ => by
        have hEq : hV0 = hVA0.1 := Subsingleton.elim _ _; subst hEq; exact ⟨rfl, rfl⟩⟩,
      fun _ h => (Nat.not_lt_zero _ h).elim,
      fun hV0 _ _ _ => by
        have hEq : hV0 = hVA0.1 := Subsingleton.elim _ _; subst hEq; simp,
      by rw [csrBigParts_zero]; exact SplitChain.nil _ _⟩

end MinorDecomp
