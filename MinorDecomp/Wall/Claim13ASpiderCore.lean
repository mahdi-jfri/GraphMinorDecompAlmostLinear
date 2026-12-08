module

public import MinorDecomp.Wall.Claim13ASpiderOps
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Spider-Forest Memory Invariant and Core Operations (Claim 13.A)

This file defines the concrete Word-RAM array representation `SpiderMem` of a `RawSpider` forest
`F : List RawSpider` and implements and verifies the core forest procedures:

1. `spiderMarkRow` & `spiderRebuildMF`: rebuilds the off-wall mark array `mF` from all active rays
   (`markSet M_F = rawForestOffWall (markSet M_W) F`).
2. `spiderFindHitRow` & `spiderFindHit`: locates `(j, r, pos)` where an off-wall vertex `y` appears
   on an active spider ray.
3. `swapPopRaySlot` & `spiderDropRay`: drops ray `r` from a `many` spider `j` via `swapPop`,
   demoting it to a 2-leaf spider (`A.reverse ++ B.tail`) in a fresh ray slot when 2 rays remain
   (preserving all earlier ray slots). Used by both Case 4 of `spiderExtend` and leaf pruning.
4. `spiderExtend`: executes Cases 1–4 of `[RS95, (9.4)]` from an escape path `vs` in `pathBuf`,
   matching `rawForestCase1/2/3/4` verbatim.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

namespace MinorDecomp.Wall

local notation "V(" G ")" => _root_.Graph.vertexSet G

/-! ## 1. Pure length, `totalLeaves`, and local-minimality bounds -/

lemma nodup_length_le_of_lt {L : List ℕ} {n : ℕ} (hnd : L.Nodup) (hlt : ∀ v ∈ L, v < n) :
    L.length ≤ n := by
  have hsub : L.toFinset ⊆ Finset.range n := fun v hv =>
    Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

/-- Total number of leaves across all spiders in `F`. Serves as the pruning measure and potential. -/
def totalLeaves (F : List RawSpider) : ℕ :=
  (F.map (fun S => S.leaves.length)).sum

lemma totalLeaves_nil : totalLeaves [] = 0 := rfl

lemma totalLeaves_cons (S : RawSpider) (F : List RawSpider) :
    totalLeaves (S :: F) = S.leaves.length + totalLeaves F := rfl

lemma totalLeaves_append (F₁ F₂ : List RawSpider) :
    totalLeaves (F₁ ++ F₂) = totalLeaves F₁ + totalLeaves F₂ := by
  simp [totalLeaves, List.map_append, List.sum_append]

lemma totalLeaves_set {F : List RawSpider} {j : ℕ} (hj : j < F.length) (S' : RawSpider) :
    totalLeaves (F.set j S') + (F[j]'hj).leaves.length = totalLeaves F + S'.leaves.length := by
  induction F generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [totalLeaves_cons]; wr_omega
    | succ j =>
      simp only [List.set_cons_succ, totalLeaves_cons, List.getElem_cons_succ]
      have h := ih (by simpa using hj)
      wr_omega

lemma totalLeaves_swapPop {F : List RawSpider} {j : ℕ} (hj : j < F.length) :
    totalLeaves (swapPop F j) + (F[j]'hj).leaves.length = totalLeaves F := by
  unfold swapPop
  have hlen : 0 < F.length := by wr_omega
  have hF : F = F.dropLast ++ [F.getLast (List.ne_nil_of_length_pos hlen)] :=
    (List.dropLast_append_getLast (List.ne_nil_of_length_pos hlen)).symm
  have htotF : totalLeaves F = totalLeaves F.dropLast +
      (F.getLast (List.ne_nil_of_length_pos hlen)).leaves.length := by
    conv_lhs => rw [hF]
    simp [totalLeaves_append, totalLeaves_cons, totalLeaves_nil]
  by_cases hlast : j + 1 < F.length
  · rw [ite_eq_left_iff.mpr (fun h => (h hlast).elim)]
    have hlast_eq : F.getD (F.length - 1) default = F.getLast (List.ne_nil_of_length_pos hlen) := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getLast_eq_getElem]
    have hj_dl : j < F.dropLast.length := by rw [List.length_dropLast]; wr_omega
    have hdl_j : F.dropLast[j]'hj_dl = F[j]'hj := List.getElem_dropLast hj_dl
    have hset_dl : (F.set j (F.getD (F.length - 1) default)).dropLast =
        F.dropLast.set j (F.getD (F.length - 1) default) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_dropLast]
        by_cases hij : i = j
        · subst hij; simp
        · rw [List.getElem_set_ne (Ne.symm hij), List.getElem_set_ne (Ne.symm hij), List.getElem_dropLast]
    rw [hset_dl, hlast_eq]
    have hset := totalLeaves_set hj_dl (F.getLast (List.ne_nil_of_length_pos hlen))
    rw [hdl_j] at hset
    wr_omega
  · rw [ite_eq_right_iff.mpr (fun h => (hlast h).elim)]
    have hj_eq : j = F.length - 1 := by wr_omega
    have heq : F[j]'hj = F.getLast (List.ne_nil_of_length_pos hlen) := by
      rw [List.getLast_eq_getElem]; congr 1
    rw [heq]; wr_omega

lemma totalLeaves_case1 (F : List RawSpider) (vs : List ℕ) :
    totalLeaves (rawForestCase1 F vs) = totalLeaves F + 2 := by
  simp [rawForestCase1, totalLeaves_append, totalLeaves_cons, totalLeaves_nil, RawSpider.leaves]

lemma totalLeaves_case2 {F : List RawSpider} {j pos : ℕ} {L vs : List ℕ}
    (hj : j < F.length) (hFj : F[j]'hj = RawSpider.two L) :
    totalLeaves (rawForestCase2 F j pos L vs) = totalLeaves F + 1 := by
  have h := totalLeaves_set hj
    (RawSpider.many (L.getD pos 0) [(L.take (pos + 1)).reverse, L.drop pos, vs])
  rw [hFj] at h
  simp only [RawSpider.leaves, List.length_cons, List.length_nil, List.length_map] at h
  simp only [rawForestCase2]; wr_omega

lemma totalLeaves_case3 {F : List RawSpider} {j c : ℕ} {rs : List (List ℕ)} {vs : List ℕ}
    (hj : j < F.length) (hFj : F[j]'hj = RawSpider.many c rs) :
    totalLeaves (rawForestCase3 F j c rs vs) = totalLeaves F + 1 := by
  have h := totalLeaves_set hj (RawSpider.many c (rs ++ [vs]))
  rw [hFj] at h
  simp only [RawSpider.leaves, List.length_map, List.length_append, List.length_singleton] at h
  simp only [rawForestCase3]; wr_omega

lemma dropRay_leaves_length {c r : ℕ} {rs : List (List ℕ)} (hr : r < rs.length) (h3 : 3 ≤ rs.length) :
    (RawSpider.dropRay c r rs).leaves.length + 1 = rs.length := by
  unfold RawSpider.dropRay
  have hlen : (swapPop rs r).length = rs.length - 1 := swapPop_length rs r
  by_cases h2 : (swapPop rs r).length = 2
  · rw [ite_eq_left_iff.mpr (fun h => (h h2).elim)]
    simp [RawSpider.leaves]; wr_omega
  · rw [ite_eq_right_iff.mpr (fun h => (h2 h).elim)]
    simp [RawSpider.leaves, hlen]; wr_omega

lemma totalLeaves_case4 {F : List RawSpider} {j c r pos : ℕ} {rs : List (List ℕ)} {vs : List ℕ}
    (hj : j < F.length) (hFj : F[j]'hj = RawSpider.many c rs)
    (hr : r < rs.length) (h3 : 3 ≤ rs.length) :
    totalLeaves (rawForestCase4 F j c r pos rs vs) = totalLeaves F + 1 := by
  have hset := totalLeaves_set hj (RawSpider.dropRay c r rs)
  rw [hFj] at hset
  have hdrop := dropRay_leaves_length (c := c) hr h3
  have hmany : (RawSpider.many c rs).leaves.length = rs.length := by simp [RawSpider.leaves]
  have htwo : (RawSpider.two (((rs.getD r []).drop pos).reverse ++ vs.tail)).leaves.length = 2 := rfl
  simp only [rawForestCase4, totalLeaves_append, totalLeaves_cons, totalLeaves_nil]
  wr_omega

lemma totalLeaves_eraseLeaf {F : List RawSpider} {j c r : ℕ} {rs : List (List ℕ)}
    (hj : j < F.length) (hFj : F[j]'hj = RawSpider.many c rs)
    (hr : r < rs.length) (h3 : 3 ≤ rs.length) :
    totalLeaves (F.set j (RawSpider.dropRay c r rs)) + 1 = totalLeaves F := by
  have hset := totalLeaves_set hj (RawSpider.dropRay c r rs)
  rw [hFj] at hset
  have hdrop := dropRay_leaves_length (c := c) hr h3
  have hmany : (RawSpider.many c rs).leaves.length = rs.length := by simp [RawSpider.leaves]
  wr_omega

/-- Local minimality at step `m` implies `F.length ≤ m`, because every spider uniquely covers
some subwall `i < m`. -/
lemma RawForestLocalMin.length_le {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ} {F : List RawSpider}
    (hm : m ≤ k) (hF : RawForestValid G_off W_V H_sub m F)
    (hloc : RawForestLocalMin H_sub m F) :
    F.length ≤ m := by
  have hex : ∀ j : Fin F.length, ∃ i : Fin m,
      (F[j.1]'j.2).Covers (H_sub ⟨i.1, by wr_omega⟩) ∧
      ∀ j' : Fin F.length, j' ≠ j → ¬ (F[j'.1]'j'.2).Covers (H_sub ⟨i.1, by wr_omega⟩) := by
    intro j
    by_contra h
    push Not at h
    apply hloc.1 j.1 j.2
    intro i hi
    obtain ⟨j', hj', hcov'⟩ := hF.covers i hi
    by_cases hjj' : j' = j.1
    · subst hjj'
      obtain ⟨j₂, hj₂ne, hcov₂⟩ := h ⟨i.1, hi⟩ hcov'
      exact ⟨j₂.1, j₂.2, fun heq => hj₂ne (Fin.ext heq), hcov₂⟩
    · exact ⟨j', hj', hjj', hcov'⟩
  choose f hf_cov hf_uniq using hex
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq
    by_contra hne
    exact hf_uniq j₁ j₂ (Ne.symm hne) (heq ▸ (hf_cov j₂))
  simpa using Fintype.card_le_of_injective f hinj

/-- Local minimality at step `m` implies every spider has `≤ m + 1` leaves. -/
lemma RawForestLocalMin.leaves_le {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ} {F : List RawSpider}
    (hm : m ≤ k)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    (hF : RawForestValid G_off W_V H_sub m F)
    (hloc : RawForestLocalMin H_sub m F) :
    ∀ j (hj : j < F.length), (F[j]'hj).leaves.length ≤ m + 1 := by
  intro j hj
  have hFlen := hloc.length_le hm hF
  by_cases h3 : 3 ≤ (F[j]'hj).leaves.length
  · have hnd : (F[j]'hj).leaves.Nodup := (hF.spiders_valid _ (List.getElem_mem hj)).leaves_nodup
    have hex : ∀ q : Fin (F[j]'hj).leaves.length, ∃ i : Fin m,
        (F[j]'hj).leaves[q.1]'q.2 ∈ (H_sub ⟨i.1, by wr_omega⟩).insideVerts := by
      intro q
      obtain ⟨i₀, hi₀m, hin, _⟩ :=
        hloc.leaf_unique_subwall_of_three hdisj hF hj h3 (List.getElem_mem q.2)
      exact ⟨⟨i₀.1, hi₀m⟩, hin⟩
    choose g hg using hex
    have hinj : Function.Injective g := by
      intro q₁ q₂ heq
      by_contra hne
      have h1 := hg q₁
      have h2 := heq ▸ hg q₂
      have hwne : (F[j]'hj).leaves[q₁.1]'q₁.2 ≠ (F[j]'hj).leaves[q₂.1]'q₂.2 :=
        fun h => hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
      obtain ⟨i₀, hi₀m, hin, hout⟩ :=
        hloc.leaf_unique_subwall_of_three hdisj hF hj h3 (List.getElem_mem q₁.2)
      have hi₀_eq : i₀ = ⟨(g q₁).1, by wr_omega⟩ := by
        by_contra hne_i
        exact Set.disjoint_left.mp (hdisj hne_i)
          ((H_sub i₀).insideVerts_subset hin) ((H_sub ⟨(g q₁).1, by wr_omega⟩).insideVerts_subset h1)
      rw [hi₀_eq] at hout
      exact hout _ (List.getElem_mem q₂.2) hwne.symm ((H_sub _).insideVerts_subset h2)
    have hle := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin] at hle
    wr_omega
  · wr_omega

/-! ## 2. Concrete Word-RAM Spider-Forest Memory Invariant (`SpiderMem`) -/

/-- All pointer and dimension bounds for the spider-forest workspace arrays. -/
def SpiderPtrsFit (w n k cap maxSlots pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf : ℕ) : Prop :=
  pMeta + 2 < 2 ^ w ∧
  pKind + k < 2 ^ w ∧
  pCen + k < 2 ^ w ∧
  pDeg + k < 2 ^ w ∧
  pSlot + k * cap < 2 ^ w ∧
  pLCnt + k < 2 ^ w ∧
  pLTbl + k * cap < 2 ^ w ∧
  pRLen + maxSlots < 2 ^ w ∧
  pRBuf + maxSlots * n < 2 ^ w ∧
  n < 2 ^ w ∧ k < 2 ^ w ∧ cap < 2 ^ w ∧ maxSlots < 2 ^ w ∧ 1 < 2 ^ w

/-- Memory invariant relating the 9 Word-RAM spider-forest arrays to a concrete `F : List RawSpider`. -/
structure SpiderMem (n k cap maxSlots : ℕ)
    (fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ)
    (F : List RawSpider) : Prop where
  cap_eq : cap = k + 2
  meta_len : fMeta.length = 2
  sKind_len : sKind.length = k
  sCenter_len : sCenter.length = k
  sDeg_len : sDeg.length = k
  sSlot_len : sSlot.length = k * cap
  leafCnt_len : leafCnt.length = k
  leafTbl_len : leafTbl.length = k * cap
  rayLen_len : rayLen.length = maxSlots
  rayBuf_len : rayBuf.length = maxSlots * n
  sCount_eq : fMeta.getD 0 0 = F.length
  sCount_le : F.length ≤ k
  nextSlot_le : fMeta.getD 1 0 ≤ maxSlots
  spider_rep : ∀ j (hj : j < F.length),
    match F[j]'hj with
    | RawSpider.two L =>
      sKind.getD j 0 = 0 ∧
      sDeg.getD j 0 = 1 ∧
      leafCnt.getD j 0 = 2 ∧
      2 ≤ L.length ∧ L.length ≤ n ∧
      (∀ v ∈ L, v < n) ∧
      leafTbl.getD (j * cap + 0) 0 = L.headD 0 ∧
      leafTbl.getD (j * cap + 1) 0 = L.getLastD 0 ∧
      let sl := sSlot.getD (j * cap + 0) 0
      sl < fMeta.getD 1 0 ∧
      rayLen.getD sl 0 = L.length ∧
      ∀ t (ht : t < L.length), rayBuf.getD (sl * n + t) 0 = L[t]'ht
    | RawSpider.many c rs =>
      sKind.getD j 0 = 1 ∧
      sCenter.getD j 0 = c ∧
      sDeg.getD j 0 = rs.length ∧
      leafCnt.getD j 0 = rs.length ∧
      3 ≤ rs.length ∧ rs.length ≤ cap ∧
      ∀ r (hr : r < rs.length),
        let R := rs[r]'hr
        2 ≤ R.length ∧ R.length ≤ n ∧
        (∀ v ∈ R, v < n) ∧
        leafTbl.getD (j * cap + r) 0 = R.getLastD 0 ∧
        let sl := sSlot.getD (j * cap + r) 0
        sl < fMeta.getD 1 0 ∧
        rayLen.getD sl 0 = R.length ∧
        ∀ t (ht : t < R.length), rayBuf.getD (sl * n + t) 0 = R[t]'ht

namespace SpiderMem

variable {n k cap maxSlots : ℕ}
  {fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ} {F : List RawSpider}

lemma sDeg_le_cap (h : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    {j : ℕ} (hj : j < F.length) : sDeg.getD j 0 ≤ cap := by
  have hrep := h.spider_rep j hj
  cases hFj : F[j]'hj with
  | two L => rw [hFj] at hrep; dsimp only at hrep; have := h.cap_eq; wr_omega
  | many c rs => rw [hFj] at hrep; dsimp only at hrep; wr_omega

lemma leafCnt_eq (h : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    {j : ℕ} (hj : j < F.length) : leafCnt.getD j 0 = (F[j]'hj).leaves.length := by
  have hrep := h.spider_rep j hj
  cases hFj : F[j]'hj with
  | two L => rw [hFj] at hrep; dsimp only at hrep; simpa [RawSpider.leaves] using hrep.2.2.1
  | many c rs => rw [hFj] at hrep; dsimp only at hrep; simpa [RawSpider.leaves] using hrep.2.2.2.1

lemma leafCnt_le_cap (h : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    {j : ℕ} (hj : j < F.length) : leafCnt.getD j 0 ≤ cap := by
  have hrep := h.spider_rep j hj
  cases hFj : F[j]'hj with
  | two L => rw [hFj] at hrep; dsimp only at hrep; have := h.cap_eq; wr_omega
  | many c rs => rw [hFj] at hrep; dsimp only at hrep; wr_omega

lemma leafTbl_eq (h : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    {j q : ℕ} (hj : j < F.length) (hq : q < (F[j]'hj).leaves.length) :
    leafTbl.getD (j * cap + q) 0 = (F[j]'hj).leaves[q]'hq := by
  have hrep := h.spider_rep j hj
  generalize hS : F[j]'hj = S at hq hrep ⊢
  cases S with
  | two L =>
    dsimp only at hrep
    simp only [RawSpider.leaves, List.length_cons, List.length_nil] at hq ⊢
    have : q = 0 ∨ q = 1 := by wr_omega
    rcases this with rfl | rfl
    · exact hrep.2.2.2.2.2.2.1
    · exact hrep.2.2.2.2.2.2.2.1
  | many c rs =>
    dsimp only at hrep
    simp only [RawSpider.leaves, List.length_map] at hq ⊢
    rw [List.getElem_map]
    exact (hrep.2.2.2.2.2.2 q hq).2.2.2.1

lemma leafTbl_lt (h : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    {j q : ℕ} (hj : j < F.length) (hq : q < leafCnt.getD j 0) :
    leafTbl.getD (j * cap + q) 0 < n := by
  have hlc := h.leafCnt_eq hj
  have hq' : q < (F[j]'hj).leaves.length := by wr_omega
  rw [h.leafTbl_eq hj hq']
  have hrep := h.spider_rep j hj
  generalize hS : F[j]'hj = S at hq' hrep ⊢
  cases S with
  | two L =>
    dsimp only at hrep
    have hmem : (RawSpider.two L).leaves[q]'hq' ∈ L := by
      have hm := List.getElem_mem hq'
      simp only [RawSpider.leaves, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h0 | h1
      · rw [show (RawSpider.two L).leaves[q]'hq' = L.headD 0 from h0,
          list_headD_eq_getElem0 (by wr_omega)]; exact List.getElem_mem _
      · rw [show (RawSpider.two L).leaves[q]'hq' = L.getLastD 0 from h1,
          list_getLastD_eq_getElem (by wr_omega)]; exact List.getElem_mem _
    exact hrep.2.2.2.2.2.1 _ hmem
  | many c rs =>
    dsimp only at hrep
    simp only [RawSpider.leaves, List.getElem_map]
    have hq'' : q < rs.length := by simpa [RawSpider.leaves] using hq'
    have hR := hrep.2.2.2.2.2.2 q hq''
    rw [list_getLastD_eq_getElem (by wr_omega)]
    exact hR.2.2.1 _ (List.getElem_mem _)

lemma slot_props (h : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    {j r : ℕ} (hj : j < F.length) (hr : r < sDeg.getD j 0) :
    let sl := sSlot.getD (j * cap + r) 0
    sl < fMeta.getD 1 0 ∧ rayLen.getD sl 0 ≤ n ∧
    (∀ t < rayLen.getD sl 0, rayBuf.getD (sl * n + t) 0 < n) := by
  have hrep := h.spider_rep j hj
  cases hFj : F[j]'hj with
  | two L =>
    rw [hFj] at hrep
    have hr0 : r = 0 := by wr_omega
    subst hr0
    rcases hrep with ⟨_, _, _, _, hLle, hLlt, _, _, hsl, hrl, hbuf⟩
    refine ⟨hsl, by wr_omega, fun t ht => ?_⟩
    rw [hbuf t (by wr_omega)]
    exact hLlt _ (List.getElem_mem _)
  | many c rs =>
    rw [hFj] at hrep
    have hr' : r < rs.length := by wr_omega
    rcases hrep.2.2.2.2.2.2 r hr' with ⟨_, hRle, hRlt, _, hsl, hrl, hbuf⟩
    refine ⟨hsl, by wr_omega, fun t ht => ?_⟩
    rw [hbuf t (by wr_omega)]
    exact hRlt _ (List.getElem_mem _)

lemma row_verts_iff (h : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    {j v : ℕ} (hj : j < F.length) :
    v ∈ (F[j]'hj).verts ↔
      ∃ r < sDeg.getD j 0, ∃ t < rayLen.getD (sSlot.getD (j * cap + r) 0) 0,
        rayBuf.getD (sSlot.getD (j * cap + r) 0 * n + t) 0 = v := by
  have hrep := h.spider_rep j hj
  cases hFj : F[j]'hj with
  | two L =>
    rw [hFj] at hrep
    rcases hrep with ⟨_, hdeg, _, _, _, _, _, _, _, hrl, hbuf⟩
    simp only [RawSpider.verts, hdeg]
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩
      exact ⟨0, by wr_omega, t, by wr_omega, hbuf t ht⟩
    · rintro ⟨r, hr, t, ht, rfl⟩
      have hr0 : r = 0 := by wr_omega
      subst hr0
      rw [hbuf t (by wr_omega)]
      exact List.getElem_mem _
  | many c rs =>
    rw [hFj] at hrep
    rcases hrep with ⟨_, _, hdeg, _, _, _, hrays⟩
    simp only [RawSpider.verts, hdeg]
    constructor
    · rintro ⟨R, hR, hvR⟩
      rcases List.mem_iff_getElem.mp hR with ⟨r, hr, rfl⟩
      rcases List.mem_iff_getElem.mp hvR with ⟨t, ht, rfl⟩
      rcases hrays r hr with ⟨_, _, _, _, _, hrl, hbuf⟩
      exact ⟨r, hr, t, by wr_omega, hbuf t ht⟩
    · rintro ⟨r, hr, t, ht, rfl⟩
      rcases hrays r hr with ⟨_, _, _, _, _, hrl, hbuf⟩
      refine ⟨rs[r]'hr, List.getElem_mem hr, ?_⟩
      rw [hbuf t (by wr_omega)]
      exact List.getElem_mem _

end SpiderMem

/-! ## 3. `spiderMarkRow` and `spiderRebuildMF` -/

/-- Mark off-wall vertices of all rays in spider row `rowOff` (degree `deg`) into `mF`. -/
wram_def spiderMarkRow (markOffP : ℕ) (mW, mF, sSlot, rayLen, rayBuf, n, rowOff, deg) {
  sl := 0
  rlen := 0
  tmp := 0
  for r in 0 .. deg {
    sl := mem[sSlot + rowOff + r]
    rlen := mem[rayLen + sl]
    tmp := markOffP(mW, mF, rayBuf, sl * n, rlen)
  }
  return 0
}

def spiderMarkRowCost (n deg : ℕ) : ℕ :=
  deg * (65 * n + 100) + 55

def spiderMarkRowSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (n, maxSlots, M_W, M_F, sSlot, rayLen, rayBuf, rowOff, deg) args =>
    ⨆ (pW : ℕ) (pF : ℕ) (pSlot : ℕ) (pRLen : ℕ) (pRBuf : ℕ),
      ⌜args = [pW, pF, pSlot, pRLen, pRBuf, n, rowOff, deg] ∧
        M_W.length = n ∧ M_F.length = n ∧ rowOff + deg ≤ sSlot.length ∧
        rayLen.length = maxSlots ∧ rayBuf.length = maxSlots * n ∧
        (∀ r < deg,
          let sl := sSlot.getD (rowOff + r) 0
          sl < maxSlots ∧ rayLen.getD sl 0 ≤ n ∧
          ∀ t < rayLen.getD sl 0, rayBuf.getD (sl * n + t) 0 < n) ∧
        pW + n < 2 ^ w ∧ pF + n < 2 ^ w ∧ pSlot + sSlot.length < 2 ^ w ∧
        pRLen + maxSlots < 2 ^ w ∧ pRBuf + maxSlots * n < 2 ^ w ∧
        n < 2 ^ w ∧ maxSlots < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pW M_W * Assn.list pF M_F * Assn.list pSlot sSlot *
      Assn.list pRLen rayLen * Assn.list pRBuf rayBuf
  post := fun (n, _maxSlots, M_W, M_F, sSlot, rayLen, rayBuf, rowOff, deg) args res =>
    ⨆ (pW : ℕ) (pF : ℕ) (pSlot : ℕ) (pRLen : ℕ) (pRBuf : ℕ) (M_F' : List ℕ),
      ⌜args = [pW, pF, pSlot, pRLen, pRBuf, n, rowOff, deg] ∧ res = 0 ∧
        M_F'.length = n ∧
        markSet M_F' = markSet M_F ∪
          {v | (∃ r < deg, ∃ t < rayLen.getD (sSlot.getD (rowOff + r) 0) 0,
            rayBuf.getD (sSlot.getD (rowOff + r) 0 * n + t) 0 = v) ∧ v ∉ markSet M_W}⌝ *
      Assn.list pW M_W * Assn.list pF M_F' * Assn.list pSlot sSlot *
      Assn.list pRLen rayLen * Assn.list pRBuf rayBuf

theorem spiderMarkRow_meets {w : ℕ} {prog : Program} {f markOffP : ℕ}
    (hproc : prog.procs[f]? = some (spiderMarkRow markOffP))
    (hmark : Meets w prog markOffP ((markOffWallSliceSpec w).withCost fun (_, _, _, _, _, len) _ =>
      65 * len + 40)) :
    Meets w prog f ((spiderMarkRowSpec w).withCost fun (n, _, _, _, _, _, _, _, deg) _ =>
      spiderMarkRowCost n deg) := by
  sep_enter ⟨n, maxSlots, M_W, M_F, sSlot, rayLen, rayBuf, rowOff, deg⟩ with
    hWlen hFlen hSlen hRLlen hRBlen hslots hwfit hffit hsfit hrlfit hrbfit hnfit hmsfit hw1
  sep_step -- sl := 0
  sep_step -- rlen := 0
  sep_step -- tmp := 0
  sep_for (fun r (g : List ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pW, pF, pSlot, pRLen, pRBuf, n, rowOff, deg, g.2.1, g.2.2.1, g.2.2.2, r],
      r ≤ deg ∧ g.1.length = n ∧
        markSet g.1 = markSet M_F ∪
          {v | (∃ q < r, ∃ t < rayLen.getD (sSlot.getD (rowOff + q) 0) 0,
            rayBuf.getD (sSlot.getD (rowOff + q) 0 * n + t) 0 = v) ∧ v ∉ markSet M_W},
      (((deg - r) * (65 * n + 85) + 15 : ℕ) : ℤ),
      [Assn.list pW M_W, Assn.list pF g.1, Assn.list pSlot sSlot,
        Assn.list pRLen rayLen, Assn.list pRBuf rayBuf]⟩) with ⟨M_Ft, sl_t, rlen_t, tmp_t⟩
  · have hMFt_len : M_Ft.length = n := hinv_1
    have hMFt_set := hinv_2
    have hsl_p := hslots r (by wr_omega)
    wr_set sl0 := sSlot.getD (rowOff + r) 0
    have hgetSlot : sSlot[rowOff + r]'(by wr_omega) = sl0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    wr_set rlen0 := rayLen.getD sl0 0
    have hgetRLen : rayLen[sl0]'(by wr_omega) = rlen0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hmul_le : sl0 * n + rlen0 ≤ maxSlots * n := by
      have h1 : (sl0 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hmul_fit : sl0 * n < 2 ^ w := by wr_omega
    sep_step -- sl := mem[sSlot + rowOff + r]
    rw [hgetSlot] at hsl; subst hsl
    sep_step -- rlen := mem[rayLen + sl]
    simp only [hgetRLen]
    have h1 : (deg - r) * (65 * n + 85) = (deg - (r + 1)) * (65 * n + 85) + (65 * n + 85) := by
      rw [show deg - r = deg - (r + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    have h2 : 65 * rlen0 ≤ 65 * n := Nat.mul_le_mul_left 65 hsl_p.2.1
    sep_step from (n, M_W, M_Ft, rayBuf, sl0 * n, rlen0) -- tmp := markOffP(...)
    · exact hsl_p.2.2
    · rw [length_markOffWallPrefix, hMFt_len]
    · rw [markSet_markOffWallPrefix hWlen hMFt_len hsl_p.2.2, hMFt_set, Set.union_assoc]
      congr 1; ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨⟨q, hq, t, ht, hvt⟩, hnotW⟩ | ⟨⟨t, ht, hvt⟩, hnotW⟩)
        · exact ⟨⟨q, by wr_omega, t, ht, hvt⟩, hnotW⟩
        · exact ⟨⟨r, Nat.lt_succ_self r, t, ht, hvt⟩, hnotW⟩
      · rintro ⟨⟨q, hq, t, ht, hvt⟩, hnotW⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
        · exact Or.inl ⟨⟨q, hq', t, ht, hvt⟩, hnotW⟩
        · exact Or.inr ⟨⟨t, ht, hvt⟩, hnotW⟩
  · sep_run
  · simp only [spiderMarkRowCost, Nat.sub_zero]
    have h1 : deg * (65 * n + 85) + deg * 9 ≤ deg * (65 * n + 100) := by
      have : deg * (65 * n + 85) + deg * 9 = deg * (65 * n + 94) := by ring
      rw [this]; exact Nat.mul_le_mul_left deg (by wr_omega)
    wr_omega

/-- Rebuild `mF[0 .. n - 1]` to equal the indicator of `rawForestOffWall (markSet M_W) F`. -/
wram_def spiderRebuildMF (zeroP markRowP : ℕ) (n, cap, mW, mF, fMeta, sDeg, sSlot, rayLen, rayBuf) {
  tmp := zeroP(mF, n)
  sc := mem[fMeta + 0]
  d := 0
  for j in 0 .. sc {
    d := mem[sDeg + j]
    tmp := markRowP(mW, mF, sSlot, rayLen, rayBuf, n, j * cap, d)
  }
  return 0
}

def spiderRebuildMFCost (n k cap : ℕ) : ℕ :=
  40 * n + k * (cap * (65 * n + 100) + 110) + 120

def spiderRebuildMFSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List RawSpider) where
  pre := fun (n, k, cap, maxSlots, M_W, M_F, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, F) args =>
    ⨆ (pW : ℕ) (pF : ℕ) (pMeta : ℕ) (pDeg : ℕ) (pSlot : ℕ) (pRLen : ℕ) (pRBuf : ℕ),
      ⌜args = [n, cap, pW, pF, pMeta, pDeg, pSlot, pRLen, pRBuf] ∧
        M_W.length = n ∧ M_F.length = n ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        pW + n < 2 ^ w ∧ pF + n < 2 ^ w ∧
        pMeta + 2 < 2 ^ w ∧ pDeg + k < 2 ^ w ∧ pSlot + k * cap < 2 ^ w ∧
        pRLen + maxSlots < 2 ^ w ∧ pRBuf + maxSlots * n < 2 ^ w ∧
        n < 2 ^ w ∧ k < 2 ^ w ∧ cap < 2 ^ w ∧ maxSlots < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pW M_W * Assn.list pF M_F * Assn.list pMeta fMeta *
      Assn.list pDeg sDeg * Assn.list pSlot sSlot *
      Assn.list pRLen rayLen * Assn.list pRBuf rayBuf
  post := fun (n, _k, cap, _maxSlots, M_W, _M_F, fMeta, _sKind, _sCenter, sDeg, sSlot, _leafCnt, _leafTbl, rayLen, rayBuf, F) args res =>
    ⨆ (pW : ℕ) (pF : ℕ) (pMeta : ℕ) (pDeg : ℕ) (pSlot : ℕ) (pRLen : ℕ) (pRBuf : ℕ) (M_F' : List ℕ),
      ⌜args = [n, cap, pW, pF, pMeta, pDeg, pSlot, pRLen, pRBuf] ∧ res = 0 ∧
        M_F'.length = n ∧ markSet M_F' = rawForestOffWall (markSet M_W) F⌝ *
      Assn.list pW M_W * Assn.list pF M_F' * Assn.list pMeta fMeta *
      Assn.list pDeg sDeg * Assn.list pSlot sSlot *
      Assn.list pRLen rayLen * Assn.list pRBuf rayBuf

theorem spiderRebuildMF_meets {w : ℕ} {prog : Program} {f zeroP markRowP : ℕ}
    (hproc : prog.procs[f]? = some (spiderRebuildMF zeroP markRowP))
    (hzero : Meets w prog zeroP ((zeroArrSpec w).withCost fun (len, _) _ => 40 * len + 35))
    (hrow : Meets w prog markRowP ((spiderMarkRowSpec w).withCost fun (n, _, _, _, _, _, _, _, deg) _ =>
      spiderMarkRowCost n deg)) :
    Meets w prog f ((spiderRebuildMFSpec w).withCost fun (n, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderRebuildMFCost n k cap) := by
  sep_enter ⟨n, k, cap, maxSlots, M_W, M_F, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, F⟩ with
    hWlen hFlen hMem hwfit hffit hmfit hdfit hsfit hrlfit hrbfit hnfit hkfit hcapfit hmsfit hw1
  have hmlen := hMem.meta_len
  have hsc_eq := hMem.sCount_eq
  have hsc_le := hMem.sCount_le
  have hDlen := hMem.sDeg_len
  have hSlen := hMem.sSlot_len
  have hRLlen := hMem.rayLen_len
  have hRBlen := hMem.rayBuf_len
  have hmeta0 : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hsc_eq
  sep_step from (n, M_F) -- tmp := zeroP(mF, n)
  sep_step -- sc := mem[fMeta + 0]
  simp only [hmeta0]
  sep_step -- d := 0
  have hrep_empty : markSet (List.replicate n 0) = ∅ := by
    ext v; simp [markSet]
  sep_for (fun j (g : List ℕ × ℕ × ℕ) =>
    ⟨[n, cap, pW, pF, pMeta, pDeg, pSlot, pRLen, pRBuf, g.2.2, F.length, g.2.1, j],
      j ≤ F.length ∧ g.1.length = n ∧
        markSet g.1 = {v | ∃ q < j, v ∈ (F.getD q default).offWallVerts (markSet M_W)},
      (((F.length - j) * (cap * (65 * n + 100) + 95) + 20 : ℕ) : ℤ),
      [Assn.list pW M_W, Assn.list pF g.1, Assn.list pMeta fMeta,
        Assn.list pDeg sDeg, Assn.list pSlot sSlot,
        Assn.list pRLen rayLen, Assn.list pRBuf rayBuf]⟩) with ⟨M_Ft, d_t, tmp_t⟩
  · have hMFt_len : M_Ft.length = n := hinv_1
    have hMFt_set := hinv_2
    have hj : j < F.length := by wr_omega
    have hd_le := hMem.sDeg_le_cap hj
    wr_set d0 := sDeg.getD j 0
    have hgetD : sDeg[j]'(by wr_omega) = d0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hrow_le : j * cap + d0 ≤ k * cap := by
      have h1 : (j + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hrow_fit : j * cap < 2 ^ w := by wr_omega
    have hslots_j : ∀ r < d0,
        let sl := sSlot.getD (j * cap + r) 0
        sl < maxSlots ∧ rayLen.getD sl 0 ≤ n ∧
        ∀ t < rayLen.getD sl 0, rayBuf.getD (sl * n + t) 0 < n := by
      intro r hr
      have hsp := hMem.slot_props hj hr
      exact ⟨lt_of_lt_of_le hsp.1 hMem.nextSlot_le, hsp.2.1, hsp.2.2⟩
    have h1 : (F.length - j) * (cap * (65 * n + 100) + 95) =
        (F.length - (j + 1)) * (cap * (65 * n + 100) + 95) + (cap * (65 * n + 100) + 95) := by
      rw [show F.length - j = F.length - (j + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    have h2 : spiderMarkRowCost n d0 ≤ cap * (65 * n + 100) + 55 := by
      simp only [spiderMarkRowCost]
      have := Nat.mul_le_mul_right (65 * n + 100) hd_le; wr_omega
    sep_step -- d := mem[sDeg + j]
    simp only [hgetD]
    sep_step from (n, maxSlots, M_W, M_Ft, sSlot, rayLen, rayBuf, j * cap, d0) -- tmp := markRowP(...)
    rw [h_2, hMFt_set]; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨q, hq, hvq⟩ | ⟨hrowv, hnotW⟩)
      · exact ⟨q, by wr_omega, hvq⟩
      · refine ⟨j, Nat.lt_succ_self j, ?_⟩
        rw [List.getD_eq_getElem _ _ hj]
        exact ⟨(hMem.row_verts_iff hj).mpr hrowv, hnotW⟩
    · rintro ⟨q, hq, hvq⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
      · exact Or.inl ⟨q, hq', hvq⟩
      · rw [List.getD_eq_getElem _ _ hj] at hvq
        exact Or.inr ⟨(hMem.row_verts_iff hj).mp hvq.1, hvq.2⟩
  · sep_run
    rw [hinv_2]; ext v
    simp only [rawForestOffWall, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, hvq⟩
      rw [List.getD_eq_getElem _ _ hq] at hvq
      exact ⟨F[q]'hq, List.getElem_mem hq, hvq⟩
    · rintro ⟨S, hS, hvS⟩
      rcases List.mem_iff_getElem.mp hS with ⟨q, hq, rfl⟩
      exact ⟨q, hq, by rw [List.getD_eq_getElem _ _ hq]; exact hvS⟩
  · simp only [spiderRebuildMFCost, Nat.sub_zero]
    have h1 : F.length * (cap * (65 * n + 100) + 95) + F.length * 9 ≤
        k * (cap * (65 * n + 100) + 110) := by
      have ha : F.length * (cap * (65 * n + 100) + 95) + F.length * 9 =
          F.length * (cap * (65 * n + 100) + 104) := by ring
      rw [ha]
      exact le_trans (Nat.mul_le_mul_right _ hsc_le) (Nat.mul_le_mul_left k (by wr_omega))
    wr_omega

/-! ## 4. `spiderFindHitRow` and `spiderFindHit` -/

/-- Scan spider row `rowOff` (degree `deg`) for vertex `y`. If `hitBuf[0] == 0` and `y` is found
in ray `r` at position `pos`, writes `hitBuf[0] := 1, hitBuf[2] := r, hitBuf[3] := pos`. -/
wram_def spiderFindHitRow (findP : ℕ) (sSlot, rayLen, rayBuf, n, rowOff, deg, y, hitBuf) {
  sl := 0
  rlen := 0
  pos := 0
  for r in 0 .. deg {
    if mem[hitBuf + 0] == 0 {
      sl := mem[sSlot + rowOff + r]
      rlen := mem[rayLen + sl]
      pos := findP(rayBuf, sl * n, rlen, y)
      if pos < rlen {
        mem[hitBuf + 0] := 1
        mem[hitBuf + 2] := r
        mem[hitBuf + 3] := pos
      }
    }
  }
  return 0
}

def spiderFindHitRowCost (n deg : ℕ) : ℕ :=
  deg * (60 * n + 110) + 60

def spiderFindHitRowSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (n, maxSlots, sSlot, rayLen, rayBuf, rowOff, deg, y, H) args =>
    ⨆ (pSlot : ℕ) (pRLen : ℕ) (pRBuf : ℕ) (pHit : ℕ),
      ⌜args = [pSlot, pRLen, pRBuf, n, rowOff, deg, y, pHit] ∧
        H.length = 4 ∧ H.getD 0 0 = 0 ∧
        rowOff + deg ≤ sSlot.length ∧
        rayLen.length = maxSlots ∧ rayBuf.length = maxSlots * n ∧
        (∀ r < deg,
          let sl := sSlot.getD (rowOff + r) 0
          sl < maxSlots ∧ rayLen.getD sl 0 ≤ n) ∧
        pSlot + sSlot.length < 2 ^ w ∧ pRLen + maxSlots < 2 ^ w ∧
        pRBuf + maxSlots * n < 2 ^ w ∧ pHit + 4 < 2 ^ w ∧
        n < 2 ^ w ∧ maxSlots < 2 ^ w ∧ y < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pSlot sSlot * Assn.list pRLen rayLen * Assn.list pRBuf rayBuf * Assn.list pHit H
  post := fun (n, _maxSlots, sSlot, rayLen, rayBuf, rowOff, deg, y, _H) args res =>
    ⨆ (pSlot : ℕ) (pRLen : ℕ) (pRBuf : ℕ) (pHit : ℕ) (H' : List ℕ),
      ⌜args = [pSlot, pRLen, pRBuf, n, rowOff, deg, y, pHit] ∧ res = 0 ∧
        H'.length = 4 ∧ (H'.getD 0 0 = 0 ∨ H'.getD 0 0 = 1) ∧
        (H'.getD 0 0 = 1 →
          H'.getD 2 0 < deg ∧
          H'.getD 3 0 < rayLen.getD (sSlot.getD (rowOff + H'.getD 2 0) 0) 0 ∧
          rayBuf.getD (sSlot.getD (rowOff + H'.getD 2 0) 0 * n + H'.getD 3 0) 0 = y) ∧
        (H'.getD 0 0 = 0 →
          ∀ r < deg, ∀ t < rayLen.getD (sSlot.getD (rowOff + r) 0) 0,
            rayBuf.getD (sSlot.getD (rowOff + r) 0 * n + t) 0 ≠ y)⌝ *
      Assn.list pSlot sSlot * Assn.list pRLen rayLen * Assn.list pRBuf rayBuf * Assn.list pHit H'

theorem spiderFindHitRow_meets {w : ℕ} {prog : Program} {f findP : ℕ}
    (hproc : prog.procs[f]? = some (spiderFindHitRow findP))
    (hfind : Meets w prog findP ((findInSliceSpec w).withCost fun (_, _, len, _) _ => 60 * len + 45)) :
    Meets w prog f ((spiderFindHitRowSpec w).withCost fun (n, _, _, _, _, _, deg, _, _) _ =>
      spiderFindHitRowCost n deg) := by
  sep_enter ⟨n, maxSlots, sSlot, rayLen, rayBuf, rowOff, deg, y, H⟩ with
    hHlen hH0 hSlen hRLlen hRBlen hslots hsfit hrlfit hrbfit hhfit hnfit hmsfit hyfit hw1
  sep_step -- sl := 0
  sep_step -- rlen := 0
  sep_step -- pos := 0
  sep_for (fun r (g : List ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pSlot, pRLen, pRBuf, n, rowOff, deg, y, pHit, g.2.1, g.2.2.1, g.2.2.2, r],
      r ≤ deg ∧ g.1.length = 4 ∧ (g.1.getD 0 0 = 0 ∨ g.1.getD 0 0 = 1) ∧
        (g.1.getD 0 0 = 1 →
          g.1.getD 2 0 < r ∧
          g.1.getD 3 0 < rayLen.getD (sSlot.getD (rowOff + g.1.getD 2 0) 0) 0 ∧
          rayBuf.getD (sSlot.getD (rowOff + g.1.getD 2 0) 0 * n + g.1.getD 3 0) 0 = y) ∧
        (g.1.getD 0 0 = 0 →
          ∀ q < r, ∀ t < rayLen.getD (sSlot.getD (rowOff + q) 0) 0,
            rayBuf.getD (sSlot.getD (rowOff + q) 0 * n + t) 0 ≠ y),
      (((deg - r) * (60 * n + 95) + 15 : ℕ) : ℤ),
      [Assn.list pSlot sSlot, Assn.list pRLen rayLen, Assn.list pRBuf rayBuf, Assn.list pHit g.1]⟩)
    with ⟨Ht, sl_t, rlen_t, pos_t⟩
  · have hHt_len : Ht.length = 4 := hinv_1
    have hHt01 := hinv_2
    have hHit := hinv_3
    have hMiss := hinv_4
    have hgetH0 : Ht[0]'(by wr_omega) = Ht.getD 0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hstep_cr : (deg - r) * (60 * n + 95) =
        (deg - (r + 1)) * (60 * n + 95) + (60 * n + 95) := by
      rw [show deg - r = deg - (r + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step -- if mem[hitBuf + 0] == 0
    · have hH0_eq : Ht.getD 0 0 = 0 := by rw [← hgetH0]; exact hcond
      have hsl_p := hslots r (by wr_omega)
      wr_set sl0 := sSlot.getD (rowOff + r) 0
      have hgetSlot : sSlot[rowOff + r]'(by wr_omega) = sl0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      wr_set rlen0 := rayLen.getD sl0 0
      have hgetRLen : rayLen[sl0]'(by wr_omega) = rlen0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      have hmul_le : sl0 * n + rlen0 ≤ maxSlots * n := by
        have h1 : (sl0 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
      have hmul_fit : sl0 * n < 2 ^ w := by wr_omega
      have hcost_le : 60 * rlen0 ≤ 60 * n := Nat.mul_le_mul_left 60 hsl_p.2
      sep_step -- sl := mem[sSlot + rowOff + r]
      rw [hgetSlot] at hsl; subst hsl
      sep_step -- rlen := mem[rayLen + sl]
      simp only [hgetRLen]
      sep_step from (rayBuf, sl0 * n, rlen0, y) with hpos_le hpos_lt hpos_eq -- pos := findP(...)
      sep_step -- if pos < rlen
      · sep_run
        · right; rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]
        · intro _
          rw [getD_set_ne (by wr_omega), getD_set_self (by simp [hHt_len]), getD_set_self (by simp [hHt_len])]
          exact ⟨Nat.lt_succ_self r, hcond_1, hpos_lt hcond_1⟩
        · intro h0
          rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), getD_set_self (by wr_omega)] at h0
          wr_omega
      · sep_run
        intro _ q hq t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
        · exact hMiss hH0_eq q hq' t ht
        · exact hpos_eq (by wr_omega) t ht
    · have hH1_eq : Ht.getD 0 0 = 1 := by
        have hne : Ht.getD 0 0 ≠ 0 := by rw [← hgetH0]; exact hcond
        wr_omega
      sep_run
  · sep_run
  · simp only [spiderFindHitRowCost, Nat.sub_zero]
    have h1 : deg * (60 * n + 95) + deg * 9 ≤ deg * (60 * n + 110) := by
      have : deg * (60 * n + 95) + deg * 9 = deg * (60 * n + 104) := by ring
      rw [this]; exact Nat.mul_le_mul_left deg (by wr_omega)
    wr_omega

/-- Find `(j, r, pos)` where vertex `y` appears in the active spider forest, storing
`[1, j, r, pos]` into `hitBuf` (or `[0, _, _, _]` if absent). -/
wram_def spiderFindHit (findRowP : ℕ) (n, cap, fMeta, sDeg, sSlot, rayLen, rayBuf, y, hitBuf) {
  mem[hitBuf + 0] := 0
  sc := mem[fMeta + 0]
  d := 0
  tmp := 0
  for j in 0 .. sc {
    if mem[hitBuf + 0] == 0 {
      d := mem[sDeg + j]
      tmp := findRowP(sSlot, rayLen, rayBuf, n, j * cap, d, y, hitBuf)
      if mem[hitBuf + 0] == 1 {
        mem[hitBuf + 1] := j
      }
    }
  }
  return 0
}

def spiderFindHitCost (n k cap : ℕ) : ℕ :=
  k * (cap * (60 * n + 110) + 120) + 80

def spiderFindHitSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × ℕ × List ℕ × List RawSpider) where
  pre := fun (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, y, H, F) args =>
    ⨆ (pMeta : ℕ) (pDeg : ℕ) (pSlot : ℕ) (pRLen : ℕ) (pRBuf : ℕ) (pHit : ℕ),
      ⌜args = [n, cap, pMeta, pDeg, pSlot, pRLen, pRBuf, y, pHit] ∧
        H.length = 4 ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        pMeta + 2 < 2 ^ w ∧ pDeg + k < 2 ^ w ∧ pSlot + k * cap < 2 ^ w ∧
        pRLen + maxSlots < 2 ^ w ∧ pRBuf + maxSlots * n < 2 ^ w ∧ pHit + 4 < 2 ^ w ∧
        n < 2 ^ w ∧ k < 2 ^ w ∧ cap < 2 ^ w ∧ maxSlots < 2 ^ w ∧ y < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pMeta fMeta * Assn.list pDeg sDeg * Assn.list pSlot sSlot *
      Assn.list pRLen rayLen * Assn.list pRBuf rayBuf * Assn.list pHit H
  post := fun (n, _k, cap, _maxSlots, fMeta, _sKind, _sCenter, sDeg, sSlot, _leafCnt, _leafTbl, rayLen, rayBuf, y, _H, F) args res =>
    ⨆ (pMeta : ℕ) (pDeg : ℕ) (pSlot : ℕ) (pRLen : ℕ) (pRBuf : ℕ) (pHit : ℕ) (H' : List ℕ),
      ⌜args = [n, cap, pMeta, pDeg, pSlot, pRLen, pRBuf, y, pHit] ∧ res = 0 ∧
        H'.length = 4 ∧ (H'.getD 0 0 = 0 ∨ H'.getD 0 0 = 1) ∧
        (H'.getD 0 0 = 1 →
          ∃ _hj : H'.getD 1 0 < F.length,
            H'.getD 2 0 < sDeg.getD (H'.getD 1 0) 0 ∧
            H'.getD 3 0 < rayLen.getD (sSlot.getD (H'.getD 1 0 * cap + H'.getD 2 0) 0) 0 ∧
            rayBuf.getD (sSlot.getD (H'.getD 1 0 * cap + H'.getD 2 0) 0 * n + H'.getD 3 0) 0 = y) ∧
        (H'.getD 0 0 = 0 → ∀ j (hj : j < F.length), y ∉ (F[j]'hj).verts)⌝ *
      Assn.list pMeta fMeta * Assn.list pDeg sDeg * Assn.list pSlot sSlot *
      Assn.list pRLen rayLen * Assn.list pRBuf rayBuf * Assn.list pHit H'

theorem spiderFindHit_meets {w : ℕ} {prog : Program} {f findRowP : ℕ}
    (hproc : prog.procs[f]? = some (spiderFindHit findRowP))
    (hrow : Meets w prog findRowP ((spiderFindHitRowSpec w).withCost fun (n, _, _, _, _, _, deg, _, _) _ =>
      spiderFindHitRowCost n deg)) :
    Meets w prog f ((spiderFindHitSpec w).withCost fun (n, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderFindHitCost n k cap) := by
  sep_enter ⟨n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, y, H, F⟩ with
    hHlen hMem hmfit hdfit hsfit hrlfit hrbfit hhfit hnfit hkfit hcapfit hmsfit hyfit hw1
  have hmlen := hMem.meta_len
  have hsc_eq := hMem.sCount_eq
  have hsc_le := hMem.sCount_le
  have hDlen := hMem.sDeg_len
  have hSlen := hMem.sSlot_len
  have hRLlen := hMem.rayLen_len
  have hRBlen := hMem.rayBuf_len
  have hmeta0 : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hsc_eq
  sep_step -- mem[hitBuf + 0] := 0
  sep_step -- sc := mem[fMeta + 0]
  simp only [hmeta0]
  sep_step -- d := 0
  sep_step -- tmp := 0
  sep_for (fun j (g : List ℕ × ℕ × ℕ) =>
    ⟨[n, cap, pMeta, pDeg, pSlot, pRLen, pRBuf, y, pHit, F.length, g.2.1, g.2.2, j],
      j ≤ F.length ∧ g.1.length = 4 ∧ (g.1.getD 0 0 = 0 ∨ g.1.getD 0 0 = 1) ∧
        (g.1.getD 0 0 = 1 →
          g.1.getD 1 0 < j ∧
          g.1.getD 2 0 < sDeg.getD (g.1.getD 1 0) 0 ∧
          g.1.getD 3 0 < rayLen.getD (sSlot.getD (g.1.getD 1 0 * cap + g.1.getD 2 0) 0) 0 ∧
          rayBuf.getD (sSlot.getD (g.1.getD 1 0 * cap + g.1.getD 2 0) 0 * n + g.1.getD 3 0) 0 = y) ∧
        (g.1.getD 0 0 = 0 → ∀ q < j, y ∉ (F.getD q default).verts),
      (((F.length - j) * (cap * (60 * n + 110) + 105) + 20 : ℕ) : ℤ),
      [Assn.list pMeta fMeta, Assn.list pDeg sDeg, Assn.list pSlot sSlot,
        Assn.list pRLen rayLen, Assn.list pRBuf rayBuf, Assn.list pHit g.1]⟩)
    with ⟨Ht, d_t, tmp_t⟩
  · have hHt_len : Ht.length = 4 := hinv_1
    have hHt01 := hinv_2
    have hHit := hinv_3
    have hMiss := hinv_4
    have hj : j < F.length := by wr_omega
    have hgetH0 : Ht[0]'(by wr_omega) = Ht.getD 0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hstep_cr : (F.length - j) * (cap * (60 * n + 110) + 105) =
        (F.length - (j + 1)) * (cap * (60 * n + 110) + 105) + (cap * (60 * n + 110) + 105) := by
      rw [show F.length - j = F.length - (j + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step -- if mem[hitBuf + 0] == 0
    · have hH0_eq : Ht.getD 0 0 = 0 := by rw [← hgetH0]; exact hcond
      have hd_le := hMem.sDeg_le_cap hj
      wr_set d0 := sDeg.getD j 0
      have hgetD : sDeg[j]'(by wr_omega) = d0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      have hrow_le : j * cap + d0 ≤ k * cap := by
        have h1 : (j + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
      have hrow_fit : j * cap < 2 ^ w := by wr_omega
      have hcost_le : spiderFindHitRowCost n d0 ≤ cap * (60 * n + 110) + 60 := by
        simp only [spiderFindHitRowCost]
        have := Nat.mul_le_mul_right (60 * n + 110) hd_le; wr_omega
      have hslots_j : ∀ r < d0,
          let sl := sSlot.getD (j * cap + r) 0
          sl < maxSlots ∧ rayLen.getD sl 0 ≤ n := by
        intro r hr
        have hsp := hMem.slot_props hj hr
        exact ⟨lt_of_lt_of_le hsp.1 hMem.nextSlot_le, hsp.2.1⟩
      sep_step -- d := mem[sDeg + j]
      simp only [hgetD]
      sep_step from (n, maxSlots, sSlot, rayLen, rayBuf, j * cap, d0, y, Ht)
        with hH'len hH'01 hH'hit hH'miss -- tmp := findRowP(...)
      have hgetH'0 : H'[0]'(by wr_omega) = H'.getD 0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      sep_step -- if mem[hitBuf + 0] == 1
      · have hH'1 : H'.getD 0 0 = 1 := by rw [← hgetH'0]; exact hcond_1
        sep_run
        · right; rw [getD_set_ne (by wr_omega)]; exact hH'1
        · intro _
          rw [getD_set_self (by wr_omega), getD_set_ne (by wr_omega), getD_set_ne (by wr_omega)]
          rcases hH'hit hH'1 with ⟨hr, hpos, hval⟩
          exact ⟨Nat.lt_succ_self j, hr, hpos, hval⟩
        · intro h0; rw [getD_set_ne (by wr_omega)] at h0; wr_omega
      · have hH'0 : H'.getD 0 0 = 0 := by
          have hne : H'.getD 0 0 ≠ 1 := by rw [← hgetH'0]; exact hcond_1
          wr_omega
        sep_run
        intro _ q hq hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
        · exact hMiss hH0_eq q hq' hv
        · rw [List.getD_eq_getElem _ _ hj] at hv
          rcases (hMem.row_verts_iff hj).mp hv with ⟨r, hr, t, ht, hval⟩
          exact hH'miss hH'0 r hr t ht hval
    · have hH1_eq : Ht.getD 0 0 = 1 := by
        have hne : Ht.getD 0 0 ≠ 0 := by rw [← hgetH0]; exact hcond
        wr_omega
      sep_run
  · sep_run
    · intro h1; rcases hinv_3 h1 with ⟨hj1, h2, h3, h4⟩; exact ⟨hj1, h2, h3, h4⟩
    · intro h0 q hq
      have := hinv_4 h0 q hq
      rwa [List.getD_eq_getElem _ _ hq] at this
  · simp only [spiderFindHitCost, Nat.sub_zero]
    have h1 : F.length * (cap * (60 * n + 110) + 105) + F.length * 9 ≤
        k * (cap * (60 * n + 110) + 120) := by
      have ha : F.length * (cap * (60 * n + 110) + 105) + F.length * 9 =
          F.length * (cap * (60 * n + 110) + 114) := by ring
      rw [ha]
      exact le_trans (Nat.mul_le_mul_right _ hsc_le) (Nat.mul_le_mul_left k (by wr_omega))
    wr_omega
  · left; rw [getD_set_self (by wr_omega)]
  · intro h1; rw [getD_set_self (by wr_omega)] at h1; wr_omega

/-! ## 5. `swapPopRaySlot` and `spiderDropRay` -/

/-- Swap entry `r` with `last` in both `sSlot[rowOff + ·]` and `leafTbl[rowOff + ·]` if `r < last`. -/
wram_def swapPopRaySlot (sSlot, leafTbl, rowOff, r, last) {
  if r < last {
    v := mem[sSlot + rowOff + last]
    mem[sSlot + rowOff + r] := v
    v := mem[leafTbl + rowOff + last]
    mem[leafTbl + rowOff + r] := v
  }
  return 0
}

def swapPopRaySlotSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (sSlot, leafTbl, rowOff, r, last) args =>
    ⨆ (pSlot : ℕ) (pLTbl : ℕ),
      ⌜args = [pSlot, pLTbl, rowOff, r, last] ∧
        r ≤ last ∧ rowOff + last < sSlot.length ∧ rowOff + last < leafTbl.length ∧
        pSlot + sSlot.length < 2 ^ w ∧ pLTbl + leafTbl.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pSlot sSlot * Assn.list pLTbl leafTbl
  post := fun (sSlot, leafTbl, rowOff, r, last) args res =>
    ⨆ (pSlot : ℕ) (pLTbl : ℕ),
      let sSlot' := if r < last then sSlot.set (rowOff + r) (sSlot.getD (rowOff + last) 0) else sSlot
      let leafTbl' := if r < last then leafTbl.set (rowOff + r) (leafTbl.getD (rowOff + last) 0) else leafTbl
      ⌜args = [pSlot, pLTbl, rowOff, r, last] ∧ res = 0⌝ *
      Assn.list pSlot sSlot' * Assn.list pLTbl leafTbl'

theorem swapPopRaySlot_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some swapPopRaySlot) :
    Meets w prog f ((swapPopRaySlotSpec w).withCost fun _ _ => 50) := by
  sep_enter ⟨sSlot, leafTbl, rowOff, r, last⟩ with hrle hSlt hLlt hsfit hlfit hw1
  sep_step -- if r < last
  · have hgetS : sSlot[rowOff + last]'(by wr_omega) = sSlot.getD (rowOff + last) 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetL : leafTbl[rowOff + last]'(by wr_omega) = leafTbl.getD (rowOff + last) 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hifS : (if r < last then sSlot.set (rowOff + r) (sSlot.getD (rowOff + last) 0) else sSlot) =
        sSlot.set (rowOff + r) (sSlot.getD (rowOff + last) 0) :=
      ite_eq_left_iff.mpr (fun h => (h hcond).elim)
    have hifL : (if r < last then leafTbl.set (rowOff + r) (leafTbl.getD (rowOff + last) 0) else leafTbl) =
        leafTbl.set (rowOff + r) (leafTbl.getD (rowOff + last) 0) :=
      ite_eq_left_iff.mpr (fun h => (h hcond).elim)
    dsimp only [Spec.withCost, swapPopRaySlotSpec]
    rw [hifS, hifL, ← hgetS, ← hgetL]
    sep_run
  · have hifS : (if r < last then sSlot.set (rowOff + r) (sSlot.getD (rowOff + last) 0) else sSlot) = sSlot :=
      ite_eq_right_iff.mpr (fun h => by wr_omega)
    have hifL : (if r < last then leafTbl.set (rowOff + r) (leafTbl.getD (rowOff + last) 0) else leafTbl) = leafTbl :=
      ite_eq_right_iff.mpr (fun h => by wr_omega)
    dsimp only [Spec.withCost, swapPopRaySlotSpec]
    rw [hifS, hifL]
    sep_run

/-- Pure ray-buffer preservation predicate: every slot `< ns0` keeps its length and entries. -/
def RaySlotsPreserved (n ns0 : ℕ) (rayLen rayLen' rayBuf rayBuf' : List ℕ) : Prop :=
  ∀ sl < ns0, rayLen'.getD sl 0 = rayLen.getD sl 0 ∧
    ∀ t < n, rayBuf'.getD (sl * n + t) 0 = rayBuf.getD (sl * n + t) 0

/-- Drop ray `r` from a `many` spider `j` via `swapPop`, demoting to `two (A.reverse ++ B.tail)`
in a fresh ray slot when 2 rays remain. -/
wram_def spiderDropRay (swapPopP copyWithinP copyWithinRevP : ℕ)
    (n, cap, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, j, r) {
  d := mem[sDeg + j]
  last := d - 1
  rowOff := j * cap
  tmp := swapPopP(sSlot, leafTbl, rowOff, r, last)
  mem[sDeg + j] := last
  mem[leafCnt + j] := last
  if last == 2 {
    slA := mem[sSlot + rowOff + 0]
    slB := mem[sSlot + rowOff + 1]
    lenA := mem[rayLen + slA]
    lenB := mem[rayLen + slB]
    ns := mem[fMeta + 1]
    tmp := copyWithinRevP(rayBuf, slA * n, lenA, ns * n)
    tmp := copyWithinP(rayBuf, slB * n + 1, lenB - 1, ns * n + lenA)
    mem[rayLen + ns] := lenA + (lenB - 1)
    mem[sKind + j] := 0
    mem[sDeg + j] := 1
    mem[sSlot + rowOff + 0] := ns
    mem[fMeta + 1] := ns + 1
    return 0
  } else {
    return 0
  }
}

def spiderDropRayCost (n : ℕ) : ℕ :=
  125 * n + 250

def spiderDropRaySpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List RawSpider × ℕ × ℕ × ℕ × List (List ℕ)) where
  pre := fun (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, F, j, r, c, rs) args =>
    ⨆ (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ) (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ),
      ⌜args = [n, cap, pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf, j, r] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        (∃ hj : j < F.length, F[j]'hj = RawSpider.many c rs) ∧
        r < rs.length ∧
        fMeta.getD 1 0 + 1 ≤ maxSlots ∧
        (rs.length = 3 →
          ((swapPop rs r).getD 0 []).length + (((swapPop rs r).getD 1 []).length - 1) ≤ n) ∧
        SpiderPtrsFit w n k cap maxSlots pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf⌝ *
      Assn.list pMeta fMeta * Assn.list pKind sKind * Assn.list pCen sCenter *
      Assn.list pDeg sDeg * Assn.list pSlot sSlot * Assn.list pLCnt leafCnt *
      Assn.list pLTbl leafTbl * Assn.list pRLen rayLen * Assn.list pRBuf rayBuf
  post := fun (n, k, cap, maxSlots, fMeta, _sKind, _sCenter, _sDeg, _sSlot, _leafCnt, _leafTbl, rayLen, rayBuf, F, j, r, c, rs) args res =>
    ⨆ (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ) (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ)
      (fMeta' : List ℕ) (sKind' : List ℕ) (sCenter' : List ℕ) (sDeg' : List ℕ) (sSlot' : List ℕ)
      (leafCnt' : List ℕ) (leafTbl' : List ℕ) (rayLen' : List ℕ) (rayBuf' : List ℕ),
      ⌜args = [n, cap, pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf, j, r] ∧ res = 0 ∧
        SpiderMem n k cap maxSlots fMeta' sKind' sCenter' sDeg' sSlot' leafCnt' leafTbl' rayLen' rayBuf'
          (F.set j (RawSpider.dropRay c r rs)) ∧
        fMeta'.getD 1 0 ≤ fMeta.getD 1 0 + 1 ∧
        fMeta.getD 1 0 ≤ fMeta'.getD 1 0 ∧
        RaySlotsPreserved n (fMeta.getD 1 0) rayLen rayLen' rayBuf rayBuf'⌝ *
      Assn.list pMeta fMeta' * Assn.list pKind sKind' * Assn.list pCen sCenter' *
      Assn.list pDeg sDeg' * Assn.list pSlot sSlot' * Assn.list pLCnt leafCnt' *
      Assn.list pLTbl leafTbl' * Assn.list pRLen rayLen' * Assn.list pRBuf rayBuf'

lemma row_index_ne_of_ne {j₁ j₂ cap q₁ q₂ : ℕ} (hne : j₁ ≠ j₂)
    (hq₁ : q₁ < cap) (hq₂ : q₂ < cap) : j₁ * cap + q₁ ≠ j₂ * cap + q₂ := by
  intro heq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : (j₁ + 1) * cap ≤ j₂ * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  · have : (j₂ + 1) * cap ≤ j₁ * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega

set_option maxHeartbeats 800000 in
theorem spiderDropRay_meets {w : ℕ} {prog : Program} {f swapPopP copyWithinP copyWithinRevP : ℕ}
    (hproc : prog.procs[f]? = some (spiderDropRay swapPopP copyWithinP copyWithinRevP))
    (hsp : Meets w prog swapPopP ((swapPopRaySlotSpec w).withCost fun _ _ => 50))
    (hcw : Meets w prog copyWithinP ((copyWithinSpec w).withCost fun (_, _, len, _) _ => 55 * len + 40))
    (hcwr : Meets w prog copyWithinRevP ((copyWithinRevSpec w).withCost fun (_, _, len, _) _ => 65 * len + 40)) :
    Meets w prog f ((spiderDropRaySpec w).withCost fun (n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderDropRayCost n) := by
  sep_enter ⟨n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, F, j, r, c, rs⟩ with
    hMem hFj_ex hr hns_room hdem_len hfit
  rcases hFj_ex with ⟨hj, hFj⟩
  rcases hfit with ⟨hmfit, hkfit, hcenfit, hdfit, hsfit, hlcfit, hltfit, hrlfit, hrbfit, hnfit, hk_w, hcap_w, hms_w, hw1⟩
  have hrep := hMem.spider_rep j hj
  rw [hFj] at hrep
  rcases hrep with ⟨hKj, hCj, hDj, hLCj, h3, hrscap, hrays⟩
  have hmlen := hMem.meta_len
  have hKlen := hMem.sKind_len
  have hClen := hMem.sCenter_len
  have hDlen := hMem.sDeg_len
  have hSlen := hMem.sSlot_len
  have hLClen := hMem.leafCnt_len
  have hLTlen := hMem.leafTbl_len
  have hRLlen := hMem.rayLen_len
  have hRBlen := hMem.rayBuf_len
  have hj_k : j < k := lt_of_lt_of_le hj hMem.sCount_le
  have hgetD : sDeg[j]'(by wr_omega) = rs.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hDj
  have hrow_last : j * cap + (rs.length - 1) < k * cap := by
    have h1 : (j + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hrow_fit : j * cap < 2 ^ w := by wr_omega
  sep_step -- d := mem[sDeg + j]
  simp only [hgetD]
  sep_step -- last := d - 1
  sep_step -- rowOff := j * cap
  sep_step from (sSlot, leafTbl, j * cap, r, rs.length - 1) -- tmp := swapPopP(...)
  wr_set sSlot1 := if r < rs.length - 1 then
      sSlot.set (j * cap + r) (sSlot.getD (j * cap + (rs.length - 1)) 0) else sSlot
  wr_set leafTbl1 := if r < rs.length - 1 then
      leafTbl.set (j * cap + r) (leafTbl.getD (j * cap + (rs.length - 1)) 0) else leafTbl
  have hsSlot1_len : sSlot1.length = k * cap := by
    simp only [sSlot1]; split_ifs <;> simp [hSlen]
  have hleafTbl1_len : leafTbl1.length = k * cap := by
    simp only [leafTbl1]; split_ifs <;> simp [hLTlen]
  -- Relation between `sSlot1`/`leafTbl1` at row `j` and `swapPop rs r`
  wr_set rs' := swapPop rs r
  have hrs'_len : rs'.length = rs.length - 1 := swapPop_length rs r
  have hsSlot1_j : ∀ q (hq : q < rs'.length),
      sSlot1.getD (j * cap + q) 0 = sSlot.getD (j * cap + swapPopIdx rs.length r q) 0 := by
    intro q hq
    simp only [sSlot1, swapPopIdx]
    by_cases hrl : r < rs.length - 1
    · rw [ite_eq_left_iff.mpr (fun h => (h hrl).elim)]
      by_cases hqr : q = r
      · subst hqr
        rw [getD_set_self (by wr_omega), ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      · rw [getD_set_ne (by wr_omega), ite_eq_right_iff.mpr (fun h => (hqr h).elim)]
    · rw [ite_eq_right_iff.mpr (fun h => (hrl h).elim)]
      have hqr : q ≠ r := by wr_omega
      rw [ite_eq_right_iff.mpr (fun h => (hqr h).elim)]
  have hleafTbl1_j : ∀ q (hq : q < rs'.length),
      leafTbl1.getD (j * cap + q) 0 = leafTbl.getD (j * cap + swapPopIdx rs.length r q) 0 := by
    intro q hq
    simp only [leafTbl1, swapPopIdx]
    by_cases hrl : r < rs.length - 1
    · rw [ite_eq_left_iff.mpr (fun h => (h hrl).elim)]
      by_cases hqr : q = r
      · subst hqr
        rw [getD_set_self (by wr_omega), ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      · rw [getD_set_ne (by wr_omega), ite_eq_right_iff.mpr (fun h => (hqr h).elim)]
    · rw [ite_eq_right_iff.mpr (fun h => (hrl h).elim)]
      have hqr : q ≠ r := by wr_omega
      rw [ite_eq_right_iff.mpr (fun h => (hqr h).elim)]
  have hsSlot1_other : ∀ j' q, j' ≠ j → q < cap →
      sSlot1.getD (j' * cap + q) 0 = sSlot.getD (j' * cap + q) 0 := by
    intro j' q hne hq
    simp only [sSlot1]; split_ifs
    · exact getD_set_ne (row_index_ne_of_ne hne hq (by wr_omega))
    · rfl
  have hleafTbl1_other : ∀ j' q, j' ≠ j → q < cap →
      leafTbl1.getD (j' * cap + q) 0 = leafTbl.getD (j' * cap + q) 0 := by
    intro j' q hne hq
    simp only [leafTbl1]; split_ifs
    · exact getD_set_ne (row_index_ne_of_ne hne hq (by wr_omega))
    · rfl
  sep_step -- mem[sDeg + j] := last
  sep_step -- mem[leafCnt + j] := last
  sep_step -- if last == 2
  · -- Demote to `RawSpider.two (A.reverse ++ B.tail)`
    have hrs3 : rs.length = 3 := by wr_omega
    have hrs'2 : rs'.length = 2 := by wr_omega
    have hdrop_eq : RawSpider.dropRay c r rs =
        RawSpider.two ((rs'.getD 0 []).reverse ++ (rs'.getD 1 []).tail) := by
      simp only [RawSpider.dropRay, rs', hrs'2, ↓reduceIte]
    wr_set A := rs'[0]'(by wr_omega)
    wr_set B := rs'[1]'(by wr_omega)
    have hA_eq : rs'.getD 0 [] = A := List.getD_eq_getElem rs' [] (by wr_omega)
    have hB_eq : rs'.getD 1 [] = B := List.getD_eq_getElem rs' [] (by wr_omega)
    have hidx0 : swapPopIdx rs.length r 0 < rs.length := swapPopIdx_lt hr (by wr_omega)
    have hidx1 : swapPopIdx rs.length r 1 < rs.length := swapPopIdx_lt hr (by wr_omega)
    have hA_rs : A = rs[swapPopIdx rs.length r 0]'hidx0 := swapPop_getElem_eq_swapPopIdx hr (by wr_omega)
    have hB_rs : B = rs[swapPopIdx rs.length r 1]'hidx1 := swapPop_getElem_eq_swapPopIdx hr (by wr_omega)
    have hA_props := hrays (swapPopIdx rs.length r 0) hidx0
    have hB_props := hrays (swapPopIdx rs.length r 1) hidx1
    rw [← hA_rs] at hA_props
    rw [← hB_rs] at hB_props
    wr_set slA0 := sSlot1.getD (j * cap + 0) 0
    wr_set slB0 := sSlot1.getD (j * cap + 1) 0
    have hslA_eq : slA0 = sSlot.getD (j * cap + swapPopIdx rs.length r 0) 0 := hsSlot1_j 0 (by wr_omega)
    have hslB_eq : slB0 = sSlot.getD (j * cap + swapPopIdx rs.length r 1) 0 := hsSlot1_j 1 (by wr_omega)
    have hslA_lt : slA0 < fMeta.getD 1 0 := hslA_eq ▸ hA_props.2.2.2.2.1
    have hslB_lt : slB0 < fMeta.getD 1 0 := hslB_eq ▸ hB_props.2.2.2.2.1
    have hlenA_eq : rayLen.getD slA0 0 = A.length := hslA_eq ▸ hA_props.2.2.2.2.2.1
    have hlenB_eq : rayLen.getD slB0 0 = B.length := hslB_eq ▸ hB_props.2.2.2.2.2.1
    have hgetSlA : sSlot1[j * cap]'(by wr_omega) = slA0 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; rfl
    have hgetSlA0 : sSlot1[j * cap + 0]'(by wr_omega) = slA0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetSlB : sSlot1[j * cap + 1]'(by wr_omega) = slB0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetLenA : rayLen[slA0]'(by wr_omega) = A.length := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hlenA_eq
    have hgetLenB : rayLen[slB0]'(by wr_omega) = B.length := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hlenB_eq
    wr_set ns0 := fMeta.getD 1 0
    have hgetNs : fMeta[1]'(by wr_omega) = ns0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hcomb_le : A.length + (B.length - 1) ≤ n := by
      have := hdem_len hrs3; rwa [hA_eq, hB_eq] at this
    have hslA_n_le : slA0 * n + A.length ≤ ns0 * n := by
      have h1 : (slA0 + 1) * n ≤ ns0 * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hslB_n_le : slB0 * n + 1 + (B.length - 1) ≤ ns0 * n := by
      have h1 : (slB0 + 1) * n ≤ ns0 * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hns_n_le : ns0 * n + A.length + (B.length - 1) ≤ maxSlots * n := by
      have h1 : (ns0 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hcostA : 65 * A.length ≤ 65 * n := Nat.mul_le_mul_left 65 hA_props.2.1
    have hcostB : 55 * (B.length - 1) ≤ 55 * n := Nat.mul_le_mul_left 55 (by wr_omega)
    sep_step -- slA := mem[sSlot + rowOff + 0]
    rw [hgetSlA] at hslA; subst hslA
    sep_step -- slB := mem[sSlot + rowOff + 1]
    rw [hgetSlB] at hslB; subst hslB
    sep_step -- lenA := mem[rayLen + slA]
    simp only [hgetLenA]
    sep_step -- lenB := mem[rayLen + slB]
    simp only [hgetLenB]
    sep_step -- ns := mem[fMeta + 1]
    simp only [hgetNs]
    sep_step from (rayBuf, slA0 * n, A.length, ns0 * n) -- copyWithinRevP
    wr_set rayBuf1 := copyWithinRevPrefix rayBuf rayBuf (slA0 * n) A.length (ns0 * n) A.length
    have hRB1_len : rayBuf1.length = maxSlots * n := by rw [length_copyWithinRevPrefix, hRBlen]
    sep_step from (rayBuf1, slB0 * n + 1, B.length - 1, ns0 * n + A.length) -- copyWithinP
    wr_set rayBuf2 := copySlicePrefix rayBuf1 rayBuf1 (slB0 * n + 1) (ns0 * n + A.length) (B.length - 1)
    have hRB2_len : rayBuf2.length = maxSlots * n := by rw [length_copySlicePrefix, hRB1_len]
    have hRB_pres : RaySlotsPreserved n ns0 rayLen (rayLen.set ns0 (A.length + (B.length - 1))) rayBuf rayBuf2 := by
      intro sl hsl
      refine ⟨getD_set_ne (by wr_omega), fun t ht => ?_⟩
      have hlt_ns : sl * n + t < ns0 * n := by
        have h1 : (sl + 1) * n ≤ ns0 * n := Nat.mul_le_mul_right n (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
      dsimp only [rayBuf2]
      rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
        ite_eq_right_iff.mpr (fun h => by wr_omega)]
      dsimp only [rayBuf1]
      rw [getD_copyWithinRevPrefix _ _ _ _ _ _ _ (by wr_omega),
        ite_eq_right_iff.mpr (fun h => by wr_omega)]
    have hfm1_set : (fMeta.set 1 (ns0 + 1)).getD 1 0 = fMeta.getD 1 0 + 1 :=
      getD_set_self (by wr_omega)
    sep_run
    · simp only [spiderDropRayCost]; wr_omega
    · refine ⟨hMem.cap_eq, by simp [hmlen], by simp [hKlen], hClen, by simp [hDlen],
        by simp [hsSlot1_len], by simp [hLClen], hleafTbl1_len, by simp [hRLlen], hRB2_len,
        ?_, by simp [hMem.sCount_le], ?_, ?_⟩
      · rw [getD_set_ne (by wr_omega), List.length_set]; exact hMem.sCount_eq
      · rw [getD_set_self (by wr_omega)]; wr_omega
      · intro j' hj'
        rw [List.length_set] at hj'
        by_cases hjj : j' = j
        · subst hjj
          simp only [List.getElem_set_self, hdrop_eq, hA_eq, hB_eq]
          wr_set Lnew := A.reverse ++ B.tail
          have hLnew_len : Lnew.length = A.length + (B.length - 1) := by
            simp [Lnew]
          have hA_ge2 : 2 ≤ A.length := hA_props.1
          have hB_ge2 : 2 ≤ B.length := hB_props.1
          have hLnew_head : Lnew.headD 0 = A.getLastD 0 := by
            rw [list_headD_eq_getElem0 (by wr_omega), List.getElem_append_left (by simp; wr_omega),
              List.getElem_reverse, list_getLastD_eq_getElem (by wr_omega)]
            congr 1
          have hLnew_last : Lnew.getLastD 0 = B.getLastD 0 := by
            rw [list_getLastD_eq_getElem (by wr_omega), List.getElem_append_right (by simp [Lnew]; wr_omega),
              List.getElem_tail, list_getLastD_eq_getElem (by wr_omega)]
            congr 1; simp [Lnew]; wr_omega
          refine ⟨getD_set_self (by wr_omega), getD_set_self (by simp [hDlen]; wr_omega),
            by rw [getD_set_self (by wr_omega)]; exact hcond,
            by wr_omega, by wr_omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro v hv
            rcases List.mem_append.1 hv with hvA | hvB
            · exact hA_props.2.2.1 v (List.mem_reverse.mp hvA)
            · exact hB_props.2.2.1 v (List.mem_of_mem_tail hvB)
          · rw [hleafTbl1_j 0 (by wr_omega), hLnew_head]; exact hA_props.2.2.2.1
          · rw [hleafTbl1_j 1 (by wr_omega), hLnew_last]; exact hB_props.2.2.2.1
          · rw [Nat.add_zero, getD_set_self (by wr_omega), getD_set_self (by wr_omega)]; wr_omega
          · rw [Nat.add_zero, getD_set_self (by wr_omega), getD_set_self (by wr_omega)]; wr_omega
          · intro t ht
            rw [Nat.add_zero, getD_set_self (by wr_omega)]
            by_cases htA : t < A.length
            · dsimp only [rayBuf2]
              rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
                ite_eq_right_iff.mpr (fun h => by wr_omega)]
              dsimp only [rayBuf1]
              rw [getD_copyWithinRevPrefix _ _ _ _ _ _ _ (by wr_omega),
                ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim)]
              have hsub : ns0 * n + t - ns0 * n = t := by wr_omega
              rw [hsub, hslA_eq, hA_props.2.2.2.2.2.2 (A.length - 1 - t) (by wr_omega)]
              rw [List.getElem_append_left (by simp; wr_omega), List.getElem_reverse]
            · dsimp only [rayBuf2]
              rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
                ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim)]
              have hsub : ns0 * n + t - (ns0 * n + A.length) = t - A.length := by wr_omega
              rw [hsub]
              have hlt_nsB : slB0 * n + 1 + (t - A.length) < ns0 * n := by wr_omega
              dsimp only [rayBuf1]
              rw [getD_copyWithinRevPrefix _ _ _ _ _ _ _ (by wr_omega),
                ite_eq_right_iff.mpr (fun h => by wr_omega)]
              have hadd : slB0 * n + 1 + (t - A.length) = slB0 * n + (1 + (t - A.length)) := by wr_omega
              rw [hadd, hslB_eq, hB_props.2.2.2.2.2.2 (1 + (t - A.length)) (by wr_omega)]
              rw [List.getElem_append_right (by simp; wr_omega), List.getElem_tail]
              congr 1; simp; wr_omega
        · simp only [List.getElem_set_ne (Ne.symm hjj)]
          have hrep' := hMem.spider_rep j' hj'
          cases hFj' : F[j']'hj' with
          | two L =>
            rw [hFj'] at hrep'
            rcases hrep' with ⟨hK', hD', hLC', hL2, hLn, hLlt, hlt0, hlt1, hsl', hrl', hbuf'⟩
            have hsl_eq : (sSlot1.set (j * cap) ns0).getD (j' * cap + 0) 0 =
                sSlot.getD (j' * cap + 0) 0 := by
              rw [getD_set_ne (by
                have hne0 := @row_index_ne_of_ne j' j cap 0 0 hjj (by have := hMem.cap_eq; wr_omega) (by have := hMem.cap_eq; wr_omega)
                wr_omega)]
              exact hsSlot1_other j' 0 hjj (by have := hMem.cap_eq; wr_omega)
            refine ⟨by rw [getD_set_ne hjj]; exact hK',
              by rw [getD_set_ne hjj, getD_set_ne hjj]; exact hD',
              by rw [getD_set_ne hjj]; exact hLC', hL2, hLn, hLlt,
              by rw [hleafTbl1_other j' 0 hjj (by have := hMem.cap_eq; wr_omega)]; exact hlt0,
              by rw [hleafTbl1_other j' 1 hjj (by have := hMem.cap_eq; wr_omega)]; exact hlt1,
              ?_, ?_, ?_⟩
            · rw [hsl_eq, getD_set_self (by wr_omega)]; wr_omega
            · rw [hsl_eq, (hRB_pres _ hsl').1]; exact hrl'
            · intro t ht; rw [hsl_eq, (hRB_pres _ hsl').2 t (by wr_omega)]; exact hbuf' t ht
          | many c' rs2 =>
            rw [hFj'] at hrep'
            rcases hrep' with ⟨hK', hC', hD', hLC', h3', hrc', hrays'⟩
            refine ⟨by rw [getD_set_ne hjj]; exact hK', hC',
              by rw [getD_set_ne hjj, getD_set_ne hjj]; exact hD',
              by rw [getD_set_ne hjj]; exact hLC', h3', hrc', ?_⟩
            intro q hq
            rcases hrays' q hq with ⟨hR2, hRn, hRlt, hltq, hsl', hrl', hbuf'⟩
            have hsl_eq : (sSlot1.set (j * cap) ns0).getD (j' * cap + q) 0 =
                sSlot.getD (j' * cap + q) 0 := by
              rw [getD_set_ne (by
                have hne0 := @row_index_ne_of_ne j' j cap q 0 hjj (by wr_omega) (by have := hMem.cap_eq; wr_omega)
                wr_omega)]
              exact hsSlot1_other j' q hjj (by wr_omega)
            refine ⟨hR2, hRn, hRlt,
              by rw [hleafTbl1_other j' q hjj (by wr_omega)]; exact hltq,
              by rw [hsl_eq, getD_set_self (by wr_omega)]; wr_omega,
              by rw [hsl_eq, (hRB_pres _ hsl').1]; exact hrl',
              fun t ht => by rw [hsl_eq, (hRB_pres _ hsl').2 t (by wr_omega)]; exact hbuf' t ht⟩
  · -- Stay `RawSpider.many c (swapPop rs r)` (no demotion!)
    have hrs'_ne2 : rs'.length ≠ 2 := by wr_omega
    have hdrop_eq : RawSpider.dropRay c r rs = RawSpider.many c rs' := by
      simp only [RawSpider.dropRay, rs', hrs'_ne2, ↓reduceIte]
    sep_run
    · simp only [spiderDropRayCost]; wr_omega
    · refine ⟨hMem.cap_eq, hmlen, hKlen, hClen, by simp [hDlen], hsSlot1_len,
        by simp [hLClen], hleafTbl1_len, hRLlen, hRBlen,
        by rw [List.length_set]; exact hMem.sCount_eq, by simp [hMem.sCount_le], hMem.nextSlot_le, ?_⟩
      intro j' hj'
      rw [List.length_set] at hj'
      by_cases hjj : j' = j
      · subst hjj
        simp only [List.getElem_set_self, hdrop_eq]
        refine ⟨hKj, hCj, by rw [getD_set_self (by wr_omega), hrs'_len]; exact hlast,
          by rw [getD_set_self (by wr_omega), hrs'_len]; exact hlast, by rw [hrs'_len]; wr_omega, by rw [hrs'_len]; wr_omega, ?_⟩
        intro q hq
        have hq' : q < rs.length - 1 := by rw [hrs'_len] at hq; exact hq
        have hidx := swapPopIdx_lt hr hq'
        have hget := swapPop_getElem_eq_swapPopIdx hr hq'
        have hR := hrays (swapPopIdx rs.length r q) hidx
        rw [← hget] at hR
        rw [hsSlot1_j q hq, hleafTbl1_j q hq]
        exact hR
      · simp only [List.getElem_set_ne (Ne.symm hjj)]
        have hrep' := hMem.spider_rep j' hj'
        cases hFj' : F[j']'hj' with
        | two L =>
          rw [hFj'] at hrep'
          rcases hrep' with ⟨hK', hD', hLC', hL2, hLn, hLlt, hlt0, hlt1, hsl', hrl', hbuf'⟩
          refine ⟨hK', by rw [getD_set_ne hjj]; exact hD', by rw [getD_set_ne hjj]; exact hLC',
            hL2, hLn, hLlt,
            by rw [hleafTbl1_other j' 0 hjj (by have := hMem.cap_eq; wr_omega)]; exact hlt0,
            by rw [hleafTbl1_other j' 1 hjj (by have := hMem.cap_eq; wr_omega)]; exact hlt1,
            by rw [hsSlot1_other j' 0 hjj (by have := hMem.cap_eq; wr_omega)]; exact hsl',
            by rw [hsSlot1_other j' 0 hjj (by have := hMem.cap_eq; wr_omega)]; exact hrl',
            fun t ht => by rw [hsSlot1_other j' 0 hjj (by have := hMem.cap_eq; wr_omega)]; exact hbuf' t ht⟩
        | many c' rs2 =>
          rw [hFj'] at hrep'
          rcases hrep' with ⟨hK', hC', hD', hLC', h3', hrc', hrays'⟩
          refine ⟨hK', hC', by rw [getD_set_ne hjj]; exact hD', by rw [getD_set_ne hjj]; exact hLC',
            h3', hrc', fun q hq => ?_⟩
          rcases hrays' q hq with ⟨hR2, hRn, hRlt, hltq, hsl', hrl', hbuf'⟩
          refine ⟨hR2, hRn, hRlt,
            by rw [hleafTbl1_other j' q hjj (by wr_omega)]; exact hltq,
            by rw [hsSlot1_other j' q hjj (by wr_omega)]; exact hsl',
            by rw [hsSlot1_other j' q hjj (by wr_omega)]; exact hrl',
            fun t ht => by rw [hsSlot1_other j' q hjj (by wr_omega)]; exact hbuf' t ht⟩

end MinorDecomp.Wall
