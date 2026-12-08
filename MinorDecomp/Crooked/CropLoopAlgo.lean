module

public import MinorDecomp.Crooked.CheckAlgo
public import MinorDecomp.Crooked.SegAlgo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Cap-Restricting and Visit-Restricting Loops (Lemma 12.1)

This file implements and verifies the two main restriction phases of **Lemma 12.1 (Select proper
original paths)** (`lem:r5s-selector`, Section 12) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. `trySingleCrop`: tests a single endpoint replacement (`cropFirst` or `cropSecond`) via
   `findCrookedSplit`, keeping the update on hit and restoring on miss, in `O(u^2)` time.
2. `doDoubleCrop`: scans `d ∈ [0, u) \ {k}` for a valid double-restriction discard `(k, d)` via
   `findCrookedSplit`, keeping the winning update, in `O(u^3)` time.
3. `findActiveSlice`: finds the active slice `k < u` containing segment `g` (or `u` if none),
   in `O(u)` time.
4. `cropCapStep` / `cropCapsLoop`: sweeps `pos = 0 .. |Ω| - 1` using `capAt`, calling
   `cropCapStep` only on positions holding a cap (`≤ totalSegs` calls), establishing `VisitInv`
   in `O(|Ω| + totalSegs * u^3)` time.
5. `findTwoVisits` / `cropVisitStep` / `cropVisitsLoop`: repeatedly locates two distinct internal
   society visits and applies a single- or double-restriction strictly reducing `totalVisits`,
   terminating with `VisitInv ∧ totalVisits slices ≤ 1` in `O(totalSegs * u^3 + u)` time.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Section 1: Pure list and restricting-invariant bridge lemmas -/

theorem pairEnds_getElem_pair {ps : List (ℕ × ℕ)} {k : ℕ} (hk : k < ps.length) :
    (pairEnds ps)[k + k]'(by rw [length_pairEnds]; wr_omega) = (ps[k]'hk).1 ∧
    (pairEnds ps)[k + k + 1]'(by rw [length_pairEnds]; wr_omega) = (ps[k]'hk).2 := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p tl ih =>
    cases k with
    | zero => simp [pairEnds]
    | succ k' =>
      simp only [pairEnds, List.flatMap_cons, List.cons_append, List.nil_append,
        show k' + 1 + (k' + 1) = (k' + k') + 2 by wr_omega, List.getElem_cons_succ]
      exact ih (by simpa using hk)

theorem pairEnds_set_pair (ps : List (ℕ × ℕ)) {k : ℕ} (hk : k < ps.length) (a b : ℕ) :
    ((pairEnds ps).set (k + k) a).set (k + k + 1) b = pairEnds (ps.set k (a, b)) := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p tl ih =>
    cases k with
    | zero => simp [pairEnds]
    | succ k' =>
      simp only [pairEnds, List.flatMap_cons, List.cons_append, List.nil_append,
        List.set_cons_succ, show k' + 1 + (k' + 1) = (k' + k') + 2 by wr_omega]
      congr 2
      exact ih (by simpa using hk)

theorem pairEnds_set_fst (ps : List (ℕ × ℕ)) {k : ℕ} (hk : k < ps.length) (a : ℕ) :
    (pairEnds ps).set (k + k) a = pairEnds (cropSecond ps ⟨k, hk⟩ a) := by
  have h1 := pairEnds_set_pair ps hk a (ps[k]'hk).2
  have hnoop : ((pairEnds ps).set (k + k) a).set (k + k + 1) (ps[k]'hk).2 =
      (pairEnds ps).set (k + k) a := by
    apply List.ext_getElem (by simp)
    intro t ht _
    rw [List.getElem_set]
    split_ifs with h
    · subst h
      rw [List.getElem_set_ne (by wr_omega)]
      exact (pairEnds_getElem_pair hk).2.symm
    · rfl
  rw [← hnoop]; exact h1

theorem pairEnds_set_snd (ps : List (ℕ × ℕ)) {k : ℕ} (hk : k < ps.length) (b : ℕ) :
    (pairEnds ps).set (k + k + 1) b = pairEnds (cropFirst ps ⟨k, hk⟩ b) := by
  have h1 := pairEnds_set_pair ps hk (ps[k]'hk).1 b
  have hnoop : (pairEnds ps).set (k + k) (ps[k]'hk).1 = pairEnds ps := by
    apply List.ext_getElem (by simp)
    intro t ht _
    rw [List.getElem_set]
    split_ifs with h
    · subst h; exact (pairEnds_getElem_pair hk).1.symm
    · rfl
  rw [hnoop] at h1; exact h1

theorem pairEnds_set_snd_pair (ps : List (ℕ × ℕ)) {k : ℕ} (hk : k < ps.length) (b : ℕ) :
    (pairEnds ps).set (k + k + 1) b = pairEnds (ps.set k ((ps[k]'hk).1, b)) :=
  pairEnds_set_snd ps hk b

theorem pairEnds_set_fst_pair (ps : List (ℕ × ℕ)) {k : ℕ} (hk : k < ps.length) (a : ℕ) :
    (pairEnds ps).set (k + k) a = pairEnds (ps.set k (a, (ps[k]'hk).2)) :=
  pairEnds_set_fst ps hk a

/-- Non-dependent single-restriction helper: `isFirst = true` replaces the second entry
(`cropFirst`, `side = 1`), and `isFirst = false` replaces the first entry (`cropSecond`,
`side = 0`). -/
def singleCropPairs (idxPairs : List (ℕ × ℕ)) (k newPos : ℕ) (isFirst : Bool) : List (ℕ × ℕ) :=
  let pk := idxPairs.getD k (0, 0)
  idxPairs.set k (if isFirst then (pk.1, newPos) else (newPos, pk.2))

theorem singleCropPairs_length (idxPairs : List (ℕ × ℕ)) (k newPos : ℕ) (isFirst : Bool) :
    (singleCropPairs idxPairs k newPos isFirst).length = idxPairs.length := by
  simp [singleCropPairs]

theorem singleCropPairs_true_eq {idxPairs : List (ℕ × ℕ)} {k : ℕ} (hk : k < idxPairs.length) (v : ℕ) :
    singleCropPairs idxPairs k v true = cropFirst idxPairs ⟨k, hk⟩ v := by
  unfold singleCropPairs cropFirst
  rw [List.getD_eq_getElem idxPairs (0, 0) hk]; rfl

theorem singleCropPairs_false_eq {idxPairs : List (ℕ × ℕ)} {k : ℕ} (hk : k < idxPairs.length) (v : ℕ) :
    singleCropPairs idxPairs k v false = cropSecond idxPairs ⟨k, hk⟩ v := by
  unfold singleCropPairs cropSecond
  rw [List.getD_eq_getElem idxPairs (0, 0) hk]; rfl

theorem pairEnds_set_singleCrop (ps : List (ℕ × ℕ)) {k : ℕ} (hk : k < ps.length)
    (v : ℕ) (isFirst : Bool) :
    (pairEnds ps).set (k + k + if isFirst then 1 else 0) v =
      pairEnds (singleCropPairs ps k v isFirst) := by
  cases isFirst
  · simp [singleCropPairs_false_eq hk, pairEnds_set_fst ps hk v]
  · simp [singleCropPairs_true_eq hk, pairEnds_set_snd ps hk v]

theorem cropFirst_mapSitePairs_eq (Ω : List ℕ) (idxPairs : List (ℕ × ℕ)) (i : Fin idxPairs.length) (x : ℕ) :
    cropFirst (mapSitePairs Ω idxPairs) ⟨i.1, by simp [mapSitePairs]⟩ (Ω.getD x 0) =
      mapSitePairs Ω (cropFirst idxPairs i x) := by
  simp [cropFirst, mapSitePairs, List.map_set]

theorem cropSecond_mapSitePairs_eq (Ω : List ℕ) (idxPairs : List (ℕ × ℕ)) (i : Fin idxPairs.length) (x : ℕ) :
    cropSecond (mapSitePairs Ω idxPairs) ⟨i.1, by simp [mapSitePairs]⟩ (Ω.getD x 0) =
      mapSitePairs Ω (cropSecond idxPairs i x) := by
  simp [cropSecond, mapSitePairs, List.map_set]

theorem list_set_restore {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).set i (l[i]'hi) = l := by
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [List.getElem_set]
  split_ifs with h
  · subst h; rfl
  · rw [List.getElem_set_ne h]

theorem sliceIdxPairs_set_eq (segs : List PathSeg) (slices : List (ℕ × ℕ)) (k lo' hi' : ℕ) :
    sliceIdxPairs segs (slices.set k (lo', hi')) =
      (sliceIdxPairs segs slices).set k
        ((segs.getD lo' ⟨0, 0, 0, 0, 0, false⟩).startPos,
         (segs.getD (hi' - 1) ⟨0, 0, 0, 0, 0, false⟩).endPos) := by
  simp [sliceIdxPairs, List.map_set]

/-- Double-restriction target pair array after replacing slot `k` with `(a_k, x1)` and slot `d` with
`(x2, b_k)`. -/
def doubleCropPairs (idxPairs : List (ℕ × ℕ)) (k d x1 x2 : ℕ) : List (ℕ × ℕ) :=
  let pk := idxPairs.getD k (0, 0)
  (idxPairs.set k (pk.1, x1)).set d (x2, pk.2)

theorem doubleCropPairs_length (idxPairs : List (ℕ × ℕ)) (k d x1 x2 : ℕ) :
    (doubleCropPairs idxPairs k d x1 x2).length = idxPairs.length := by
  simp [doubleCropPairs]

theorem doubleCropPairs_perm_discard {idxPairs : List (ℕ × ℕ)} {k d : ℕ}
    (hk : k < idxPairs.length) (hd : d < idxPairs.length) (x1 x2 : ℕ) :
    (doubleCropPairs idxPairs k d x1 x2).Perm
      (doubleCropDiscard idxPairs ⟨k, hk⟩ ⟨d, hd⟩ x1 x2) := by
  unfold doubleCropPairs doubleCropDiscard
  rw [List.getD_eq_getElem idxPairs (0, 0) hk]
  wr_set L := idxPairs.set k ((idxPairs[k]'hk).1, x1)
  wr_set v := (x2, (idxPairs[k]'hk).2)
  have hd_lt : d < L.length := by simp [L, hd]
  have hsplit : L.set d v = L.take d ++ v :: L.drop (d + 1) := by
    rw [List.set_eq_take_append_cons_drop]; simp [hd_lt]
  have herase : L.eraseIdx d = L.take d ++ L.drop (d + 1) :=
    List.eraseIdx_eq_take_drop_succ L d
  change (L.set d v).Perm (L.eraseIdx d ++ [v])
  rw [hsplit, herase]
  exact List.perm_middle.trans ((List.perm_append_singleton v _).symm)

theorem pairEnds_doubleCropPairs_nodup_lt {idxPairs : List (ℕ × ℕ)}
    (hnd : (pairEnds idxPairs).Nodup) {N : ℕ} (hlt : ∀ v ∈ pairEnds idxPairs, v < N)
    {k d : ℕ} (hk : k < idxPairs.length) (hd : d < idxPairs.length) (_hdk : d ≠ k)
    {x1 x2 : ℕ} (hx1_lt : x1 < N) (hx2_lt : x2 < N)
    (hx1_not : x1 ∉ pairEnds idxPairs) (hx2_not : x2 ∉ pairEnds idxPairs) (hx12 : x1 ≠ x2) :
    (pairEnds (doubleCropPairs idxPairs k d x1 x2)).Nodup ∧
    ∀ v ∈ pairEnds (doubleCropPairs idxPairs k d x1 x2), v < N := by
  have hpe_eq : pairEnds (doubleCropPairs idxPairs k d x1 x2) =
      (((pairEnds idxPairs).set (k + k + 1) x1).set (d + d) x2).set (d + d + 1) (idxPairs[k]'hk).2 := by
    unfold doubleCropPairs
    rw [List.getD_eq_getElem idxPairs (0, 0) hk, ← pairEnds_set_pair _ (by simp; exact hd)]
    have h1 : pairEnds (idxPairs.set k ((idxPairs[k]'hk).1, x1)) =
        (pairEnds idxPairs).set (k + k + 1) x1 := (pairEnds_set_snd idxPairs hk x1).symm
    rw [h1]
  have hpe_len : (pairEnds idxPairs).length = 2 * idxPairs.length := length_pairEnds idxPairs
  rw [hpe_eq]
  constructor
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hi : i.1 < (pairEnds idxPairs).length := by simpa using i.2
    have hj : j.1 < (pairEnds idxPairs).length := by simpa using j.2
    have hval : ∀ t (ht : t < (pairEnds idxPairs).length),
        ((((pairEnds idxPairs).set (k + k + 1) x1).set (d + d) x2).set (d + d + 1) (idxPairs[k]'hk).2)[t]'(by simpa) =
        if d + d + 1 = t then (pairEnds idxPairs)[k + k + 1]'(by wr_omega)
        else if d + d = t then x2
        else if k + k + 1 = t then x1
        else (pairEnds idxPairs)[t]'ht := by
      intro t ht
      simp only [List.getElem_set]
      split_ifs
      · exact (pairEnds_getElem_pair hk).2.symm
      · rfl
      · rfl
      · rfl
    dsimp only at hij
    rw [hval i.1 hi, hval j.1 hj] at hij
    have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    split_ifs at hij with h1 h2 h3 h4 h5 h6 h7 h8 h9
    all_goals first
      | wr_omega
      | exact hx2_not (hij ▸ List.getElem_mem _)
      | exact hx1_not (hij ▸ List.getElem_mem _)
      | (have := (List.Nodup.getElem_inj_iff hnd).mp hij; wr_omega)
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
    have ht' : t < (pairEnds idxPairs).length := by simpa using ht
    simp only [List.getElem_set]
    split_ifs
    · exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hk, Or.inr rfl⟩)
    · exact hx2_lt
    · exact hx1_lt
    · exact hlt _ (List.getElem_mem ht')

theorem pairEnds_crop_nodup_lt {idxPairs : List (ℕ × ℕ)}
    (hnd : (pairEnds idxPairs).Nodup) {N : ℕ} (hlt : ∀ v ∈ pairEnds idxPairs, v < N)
    {k : ℕ} (hk : k < idxPairs.length) {x : ℕ} (hx_lt : x < N) (hx_not : x ∉ pairEnds idxPairs) :
    ((pairEnds (cropFirst idxPairs ⟨k, hk⟩ x)).Nodup ∧
      ∀ v ∈ pairEnds (cropFirst idxPairs ⟨k, hk⟩ x), v < N) ∧
    ((pairEnds (cropSecond idxPairs ⟨k, hk⟩ x)).Nodup ∧
      ∀ v ∈ pairEnds (cropSecond idxPairs ⟨k, hk⟩ x), v < N) := by
  have hset_nd : ∀ (pos : ℕ), pos < (pairEnds idxPairs).length →
      ((pairEnds idxPairs).set pos x).Nodup ∧ ∀ v ∈ (pairEnds idxPairs).set pos x, v < N := by
    intro pos hpos
    constructor
    · rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      have hi : i.1 < (pairEnds idxPairs).length := by simpa using i.2
      have hj : j.1 < (pairEnds idxPairs).length := by simpa using j.2
      dsimp only at hij
      simp only [List.getElem_set] at hij
      split_ifs at hij with h1 h2 h2
      · exact hne (Fin.ext (h1.symm.trans h2))
      · exact hx_not (hij ▸ List.getElem_mem hj)
      · exact hx_not (hij.symm ▸ List.getElem_mem hi)
      · exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij))
    · intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [List.getElem_set]; split_ifs
      · exact hx_lt
      · exact hlt _ (List.getElem_mem (by simpa using ht))
  have hpe_len : (pairEnds idxPairs).length = 2 * idxPairs.length := length_pairEnds idxPairs
  constructor
  · rw [← pairEnds_set_snd idxPairs hk x]; exact hset_nd _ (by wr_omega)
  · rw [← pairEnds_set_fst idxPairs hk x]; exact hset_nd _ (by wr_omega)

/-- Number of entries `< totalSegs` in `capAt.drop pos`. -/
def countActiveCapsFrom (capAt : List ℕ) (totalSegs pos : ℕ) : ℕ :=
  ((capAt.drop pos).filter fun v => decide (v < totalSegs)).length

theorem countActiveCapsFrom_step {capAt : List ℕ} {totalSegs pos : ℕ} (hpos : pos < capAt.length) :
    countActiveCapsFrom capAt totalSegs pos =
      (if capAt[pos]'hpos < totalSegs then 1 else 0) +
        countActiveCapsFrom capAt totalSegs (pos + 1) := by
  unfold countActiveCapsFrom
  rw [List.drop_eq_getElem_cons hpos, List.filter_cons]
  by_cases h : capAt[pos]'hpos < totalSegs <;> (simp [h]; try wr_omega)

theorem countActiveCapsFrom_zero_le_applyCapAt (n maxSegs totalSegs : ℕ)
    (hmax : totalSegs ≤ maxSegs) (base : ℕ) (segs : List PathSeg) :
    countActiveCapsFrom (applyCapAt (List.replicate n maxSegs) base segs) totalSegs 0 ≤ segs.length := by
  have hgen : ∀ (capAt : List ℕ) (b : ℕ) (ss : List PathSeg),
      countActiveCapsFrom (applyCapAt capAt b ss) totalSegs 0 ≤
        countActiveCapsFrom capAt totalSegs 0 + ss.length := by
    intro capAt b ss
    induction ss generalizing capAt b with
    | nil => simp [applyCapAt]
    | cons s tl ih =>
      simp only [applyCapAt, updateCapAt, List.length_cons]
      split_ifs
      · have hset : countActiveCapsFrom (capAt.set (min s.startPos s.endPos) b) totalSegs 0 ≤
            countActiveCapsFrom capAt totalSegs 0 + 1 := by
          unfold countActiveCapsFrom
          simp only [List.drop_zero]
          have haux : ∀ (l : List ℕ) (i v : ℕ),
              ((l.set i v).filter fun x => decide (x < totalSegs)).length ≤
                (l.filter fun x => decide (x < totalSegs)).length + 1 := by
            intro l
            induction l with
            | nil => intro _ _; simp
            | cons a as ihl =>
              intro i v
              cases i with
              | zero =>
                simp only [List.set_cons_zero, List.filter_cons]
                by_cases h1 : v < totalSegs <;> by_cases h2 : a < totalSegs <;> (simp [h1, h2]; try wr_omega)
              | succ i' =>
                simp only [List.set_cons_succ, List.filter_cons]
                have := ihl i' v
                by_cases h2 : a < totalSegs <;> simp [h2] <;> wr_omega
          exact haux capAt (min s.startPos s.endPos) b
        have := ih (capAt.set (min s.startPos s.endPos) b) (b + 1)
        wr_omega
      · have := ih capAt (b + 1); wr_omega
  have h0 : countActiveCapsFrom (List.replicate n maxSegs) totalSegs 0 = 0 := by
    unfold countActiveCapsFrom
    simp only [List.drop_zero]
    rw [List.filter_eq_nil_iff.mpr]
    · simp
    · intro x hx
      rw [List.mem_replicate] at hx
      simp [hx.2, show ¬ maxSegs < totalSegs by wr_omega]
  have := hgen (List.replicate n maxSegs) base segs
  wr_omega

/-- Pure specification of `findActiveSlice`: smallest `k < slices.length` with `lo ≤ g < hi`, or
`slices.length` if none. -/
def firstActiveSliceUpTo (slices : List (ℕ × ℕ)) (g : ℕ) : ℕ → ℕ
  | 0 => slices.length
  | k + 1 =>
    let prev := firstActiveSliceUpTo slices g k
    if prev = slices.length then
      let sl := slices.getD k (0, 0)
      if sl.1 ≤ g ∧ g < sl.2 then k else slices.length
    else prev

theorem firstActiveSliceUpTo_spec (slices : List (ℕ × ℕ)) (g k : ℕ) (hk : k ≤ slices.length) :
    (firstActiveSliceUpTo slices g k < k ∧
      (slices.getD (firstActiveSliceUpTo slices g k) (0, 0)).1 ≤ g ∧
      g < (slices.getD (firstActiveSliceUpTo slices g k) (0, 0)).2) ∨
    (firstActiveSliceUpTo slices g k = slices.length ∧
      ∀ j (hj : j < k), ¬ ((slices[j]'(by wr_omega)).1 ≤ g ∧ g < (slices[j]'(by wr_omega)).2)) := by
  induction k with
  | zero => exact Or.inr ⟨rfl, fun _ h => by wr_omega⟩
  | succ k ih =>
    simp only [firstActiveSliceUpTo]
    rcases ih (by wr_omega) with ⟨hlt, h1, h2⟩ | ⟨heq, hnone⟩
    · have hne : firstActiveSliceUpTo slices g k ≠ slices.length := by wr_omega
      simp only [eq_false hne, ↓reduceIte]
      exact Or.inl ⟨by wr_omega, h1, h2⟩
    · simp only [heq, ↓reduceIte]
      split_ifs with hhit
      · exact Or.inl ⟨by wr_omega, hhit.1, hhit.2⟩
      · refine Or.inr ⟨rfl, fun j hj => ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt' | rfl
        · exact hnone j hlt'
        · rwa [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at hhit

theorem firstActiveSliceUpTo_le (slices : List (ℕ × ℕ)) (g k : ℕ) (hk : k ≤ slices.length) :
    firstActiveSliceUpTo slices g k ≤ slices.length := by
  rcases firstActiveSliceUpTo_spec slices g k hk with ⟨h, _, _⟩ | ⟨h, _⟩ <;> wr_omega

/-- Pure helper for `doDoubleCrop`: smallest `d < k_lim` (`d ≠ k`) whose double-restriction
succeeds. -/
def firstDoubleUpTo (idxPairs : List (ℕ × ℕ)) (k x1 x2 : ℕ) : ℕ → ℕ
  | 0 => idxPairs.length
  | d + 1 =>
    let prev := firstDoubleUpTo idxPairs k x1 x2 d
    if prev = idxPairs.length then
      if d ≠ k ∧ findCrookedSplitIdx (doubleCropPairs idxPairs k d x1 x2) < idxPairs.length then d
      else idxPairs.length
    else prev

theorem firstDoubleUpTo_spec (idxPairs : List (ℕ × ℕ)) (k x1 x2 d : ℕ) (hd : d ≤ idxPairs.length) :
    (firstDoubleUpTo idxPairs k x1 x2 d < d ∧
      firstDoubleUpTo idxPairs k x1 x2 d ≠ k ∧
      findCrookedSplitIdx (doubleCropPairs idxPairs k (firstDoubleUpTo idxPairs k x1 x2 d) x1 x2) <
        idxPairs.length) ∨
    (firstDoubleUpTo idxPairs k x1 x2 d = idxPairs.length ∧
      ∀ j < d, j ≠ k →
        findCrookedSplitIdx (doubleCropPairs idxPairs k j x1 x2) = idxPairs.length) := by
  induction d with
  | zero => exact Or.inr ⟨rfl, fun _ h => by wr_omega⟩
  | succ d ih =>
    simp only [firstDoubleUpTo]
    rcases ih (by wr_omega) with ⟨hlt, hne, hok⟩ | ⟨heq, hnone⟩
    · have hne' : firstDoubleUpTo idxPairs k x1 x2 d ≠ idxPairs.length := by wr_omega
      simp only [eq_false hne', ↓reduceIte]
      exact Or.inl ⟨by wr_omega, hne, hok⟩
    · simp only [heq, ↓reduceIte]
      split_ifs with hhit
      · exact Or.inl ⟨by wr_omega, hhit.1, hhit.2⟩
      · refine Or.inr ⟨rfl, fun j hj hjk => ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt' | rfl
        · exact hnone j hlt' hjk
        · have hle := findCrookedSplitIdx_le (doubleCropPairs idxPairs k j x1 x2)
          rw [doubleCropPairs_length] at hle
          have hnot : ¬ findCrookedSplitIdx (doubleCropPairs idxPairs k j x1 x2) < idxPairs.length :=
            fun h => hhit ⟨hjk, h⟩
          wr_omega

theorem firstDoubleUpTo_le (idxPairs : List (ℕ × ℕ)) (k x1 x2 d : ℕ) (hd : d ≤ idxPairs.length) :
    firstDoubleUpTo idxPairs k x1 x2 d ≤ idxPairs.length := by
  rcases firstDoubleUpTo_spec idxPairs k x1 x2 d hd with ⟨h, _, _⟩ | ⟨h, _⟩ <;> wr_omega

/-- Pure cap-restricting bridge: given `SliceInv ... capPos` and cap `g` in active slice `k`,
the deterministic 3-branch step (`singleCropPairs ... true` at `x`, `singleCropPairs ... false` at `y`,
or `doubleCropPairs` at `(x, y)`) ALWAYS has a valid move and every valid move preserves
`SliceInv ... (capPos + 1)`! -/
theorem capStep_active_moves {S : Society} (hS : S.IsValid) {u : ℕ} (hu : 4 ≤ u)
    {Ps : List Path} (F : TrimmedSegFamily S u Ps)
    {segs : List PathSeg} {chainBase : Fin u → ℕ}
    (hbase_get : ∀ p : Fin u, ∀ j (hj : j < (F.chains p).length),
      segs.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj)
    (hbase_ord : ∀ p₁ p₂ : Fin u, p₁ < p₂ → chainBase p₁ + (F.chains p₁).length ≤ chainBase p₂)
    {slices : List (ℕ × ℕ)} {capPos k g : ℕ}
    (hinv : SliceInv S u Ps F segs chainBase slices capPos)
    (hk : k < u)
    (hg_lo : (slices[k]'(by have := hinv.1; wr_omega)).1 ≤ g)
    (hg_hi : g < (slices[k]'(by have := hinv.1; wr_omega)).2)
    (hg_cap : (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).isCap = true)
    (hg_min : min (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
      (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).endPos = capPos) :
    let lo := (slices[k]'(by have := hinv.1; wr_omega)).1
    let hi := (slices[k]'(by have := hinv.1; wr_omega)).2
    let x := (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
    let y := (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).endPos
    let idxPairs := sliceIdxPairs segs slices
    lo < g ∧ g + 1 < hi ∧ x < S.sites.length ∧ y < S.sites.length ∧
    x ∉ pairEnds idxPairs ∧ y ∉ pairEnds idxPairs ∧ x ≠ y ∧
    (findCrookedSplitIdx (singleCropPairs idxPairs k x true) < u →
      sliceIdxPairs segs (slices.set k (lo, g)) = singleCropPairs idxPairs k x true ∧
      SliceInv S u Ps F segs chainBase (slices.set k (lo, g)) (capPos + 1)) ∧
    (findCrookedSplitIdx (singleCropPairs idxPairs k y false) < u →
      sliceIdxPairs segs (slices.set k (g + 1, hi)) = singleCropPairs idxPairs k y false ∧
      SliceInv S u Ps F segs chainBase (slices.set k (g + 1, hi)) (capPos + 1)) ∧
    (∀ d, d < u → d ≠ k →
      findCrookedSplitIdx (doubleCropPairs idxPairs k d x y) < u →
      sliceIdxPairs segs ((slices.set k (lo, g)).set d (g + 1, hi)) = doubleCropPairs idxPairs k d x y ∧
      SliceInv S u Ps F segs chainBase ((slices.set k (lo, g)).set d (g + 1, hi)) (capPos + 1)) ∧
    (findCrookedSplitIdx (singleCropPairs idxPairs k x true) < u ∨
     findCrookedSplitIdx (singleCropPairs idxPairs k y false) < u ∨
     ∃ d < u, d ≠ k ∧ findCrookedSplitIdx (doubleCropPairs idxPairs k d x y) < u) := by
  obtain ⟨hlen, hvalid, hdisj, hnd, hlt, hcr, hend_src, hno_old⟩ := hinv
  obtain ⟨p, hp_lo, hp_lt, hp_hi, hfirst_nc, hlast_nc⟩ := hvalid k hk
  wr_set lo := (slices[k]'(by wr_omega)).1
  wr_set hi := (slices[k]'(by wr_omega)).2
  have hlo_lt_g : lo < g := by
    rcases eq_or_lt_of_le hg_lo with heq | h
    · rw [heq, hg_cap] at hfirst_nc; exact absurd hfirst_nc (by decide)
    · exact h
  have hg1_lt_hi : g + 1 < hi := by
    by_contra hge
    have heq : g = hi - 1 := by wr_omega
    rw [← heq, hg_cap] at hlast_nc; exact absurd hlast_nc (by decide)
  let j := g - chainBase p
  have hj_lt : j < (F.chains p).length := by wr_omega
  have hg_eq : g = chainBase p + j := by wr_omega
  have hseg_g : segs.getD g ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj_lt := by
    rw [hg_eq]; exact hbase_get p j hj_lt
  have hcap_pj : ((F.chains p)[j]'hj_lt).isCap = true := hseg_g ▸ hg_cap
  wr_set x := (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
  wr_set y := (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).endPos
  have hx_eq : x = ((F.chains p)[j]'hj_lt).startPos := congrArg PathSeg.startPos hseg_g
  have hy_eq : y = ((F.chains p)[j]'hj_lt).endPos := congrArg PathSeg.endPos hseg_g
  have hx_lt : x < S.sites.length := hx_eq ▸ (F.seg_valid p j hj_lt).2.2.2.1
  have hy_lt : y < S.sites.length := hy_eq ▸ (F.seg_valid p j hj_lt).2.2.2.2.1
  have hxy_ne : x ≠ y := by rw [hx_eq, hy_eq]; exact F.cap_ne p _ (List.getElem_mem hj_lt) hcap_pj
  wr_set idxPairs := sliceIdxPairs segs slices
  have hidx_len : idxPairs.length = u := by simp [idxPairs, sliceIdxPairs, hlen]
  have hk_idx : k < idxPairs.length := by wr_omega
  have hno_in_cap : ∀ z ∈ pairEnds idxPairs,
      z ≠ x ∧ z ≠ y ∧ ¬ (min x y < z ∧ z < max x y) := by
    intro z hz
    rcases hend_src z hz with ⟨p', hp'⟩ | ⟨p', j', hj', hcap', hmin', hzeq⟩
    · have hne := F.tip_ne_cap p' p _ (List.getElem_mem hj_lt) hcap_pj
      have hno := F.no_tip_in_cap p' p _ (List.getElem_mem hj_lt) hcap_pj
      rw [hx_eq, hy_eq]
      rcases hp' with rfl | rfl
      · exact ⟨hne.1, hne.2.1, hno.1⟩
      · exact ⟨hne.2.2.1, hne.2.2.2, hno.2⟩
    · have hne_cap : p' ≠ p ∨ j' ≠ j := by
        by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩
        rw [hx_eq, hy_eq] at hg_min; wr_omega
      have hdisj_c := F.cap_ends_disj p' p j' hj' j hj_lt hne_cap hcap' hcap_pj
      have hlam := F.caps_laminar p' p j' hj' j hj_lt hne_cap hcap' hcap_pj
      rw [hx_eq, hy_eq]
      rcases hzeq with rfl | rfl
      · refine ⟨hdisj_c.1, hdisj_c.2.1, ?_⟩
        rintro ⟨h1, h2⟩; exact hlam ⟨by wr_omega, by wr_omega, by wr_omega⟩
      · refine ⟨hdisj_c.2.2.1, hdisj_c.2.2.2, ?_⟩
        rintro ⟨h1, h2⟩; exact hlam ⟨by wr_omega, by wr_omega, by wr_omega⟩
  have hx_not : x ∉ pairEnds idxPairs := fun h => (hno_in_cap x h).1 rfl
  have hy_not : y ∉ pairEnds idxPairs := fun h => (hno_in_cap y h).2.1 rfl
  have hgap_xy : ∀ z ∈ pairEnds idxPairs, ¬ (min x y < z ∧ z < max x y) :=
    fun z hz => (hno_in_cap z hz).2.2
  have hprev_seg : segs.getD (g - 1) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j - 1]'(by wr_omega) := by
    rw [show g - 1 = chainBase p + (j - 1) by wr_omega]; exact hbase_get p (j - 1) (by wr_omega)
  have hnext_seg : segs.getD (g + 1) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j + 1]'(by wr_omega) := by
    rw [show g + 1 = chainBase p + (j + 1) by wr_omega]; exact hbase_get p (j + 1) (by wr_omega)
  have hprev_nc : (segs.getD (g - 1) ⟨0, 0, 0, 0, 0, false⟩).isCap = false := by
    rw [hprev_seg]
    by_contra h
    have hct : ((F.chains p)[j - 1]'(by wr_omega)).isCap = true := by
      cases hc : ((F.chains p)[j - 1]'(by wr_omega)).isCap <;> simp_all
    have := F.no_adj_caps p (j - 1) (by wr_omega) hct
    simp only [show j - 1 + 1 = j by wr_omega, hcap_pj] at this
    exact Bool.false_ne_true this.symm
  have hnext_nc : (segs.getD (g + 1) ⟨0, 0, 0, 0, 0, false⟩).isCap = false := by
    rw [hnext_seg]; exact F.no_adj_caps p j (by wr_omega) hcap_pj
  have hprev_end : (segs.getD (g - 1) ⟨0, 0, 0, 0, 0, false⟩).endPos = x := by
    rw [hprev_seg, hx_eq]; have := (F.seg_chain p (j - 1) (by wr_omega)).2
    simpa [show j - 1 + 1 = j by wr_omega] using this
  have hnext_start : (segs.getD (g + 1) ⟨0, 0, 0, 0, 0, false⟩).startPos = y := by
    rw [hnext_seg, hy_eq]; exact (F.seg_chain p j (by wr_omega)).2.symm
  have huniq_cap : ∀ k' (hk' : k' < u) g', (slices[k']'(by wr_omega)).1 ≤ g' → g' < (slices[k']'(by wr_omega)).2 →
      g' ≠ g → (segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).isCap = true →
      capPos + 1 ≤ min (segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).startPos
        (segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).endPos := by
    intro k' hk' g' hg1 hg2 hne_g hg'_cap
    have hge := hno_old k' hk' g' hg1 hg2 hg'_cap
    obtain ⟨p', hp'lo, _, hp'hi, _, _⟩ := hvalid k' hk'
    let j' := g' - chainBase p'
    have hj'lt : j' < (F.chains p').length := by wr_omega
    have hseg_g' : segs.getD g' ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p')[j']'hj'lt := by
      rw [show g' = chainBase p' + j' by wr_omega]; exact hbase_get p' j' hj'lt
    have hne_pj : p' ≠ p ∨ j' ≠ j := by
      by_contra h; push Not at h; rcases h with ⟨rfl, hj'eq⟩; wr_omega
    have hdc := F.cap_ends_disj p' p j' hj'lt j hj_lt hne_pj (hseg_g' ▸ hg'_cap) hcap_pj
    rw [hseg_g'] at hge ⊢
    have hmin_ne : min ((F.chains p')[j']'hj'lt).startPos ((F.chains p')[j']'hj'lt).endPos ≠ capPos := by
      rw [← hg_min, hx_eq, hy_eq]; wr_omega
    wr_omega
  have hpathIdx_const : ∀ (p' : Fin u) (t : ℕ), chainBase p' ≤ t → t < chainBase p' + (F.chains p').length →
      (segs.getD t ⟨0, 0, 0, 0, 0, false⟩).pathIdx = p'.1 := by
    intro p' t ht1 ht2
    have hb := hbase_get p' (t - chainBase p') (by wr_omega)
    rw [Nat.add_sub_of_le ht1] at hb; rw [hb]; exact (F.seg_valid p' _ (by wr_omega)).1
  have hne_g_other : ∀ k' (hk' : k' < u) g', k' ≠ k →
      (slices[k']'(by wr_omega)).1 ≤ g' → g' < (slices[k']'(by wr_omega)).2 → g' ≠ g := by
    intro k' hk' g' hkk' hg1 hg2 heqg; subst heqg
    obtain ⟨p', hp'lo, _, hp'hi, _, _⟩ := hvalid k' hk'
    have hpeq : p' = p := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
      · have := hbase_ord p' p hlt'; wr_omega
      · have := hbase_ord p p' hgt'; wr_omega
    subst p'
    have hpi : (segs.getD (slices[k']'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
        (segs.getD (slices[k]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
      rw [hpathIdx_const p _ hp'lo (by wr_omega), hpathIdx_const p _ hp_lo (by wr_omega)]
    have := hdisj k' hk' k hk hkk' hpi; wr_omega
  let kFin : Fin idxPairs.length := ⟨k, hk_idx⟩
  have hcrop_x := pairEnds_crop_nodup_lt hnd hlt kFin.2 hx_lt hx_not
  have hcrop_y := pairEnds_crop_nodup_lt hnd hlt kFin.2 hy_lt hy_not
  refine ⟨hlo_lt_g, hg1_lt_hi, hx_lt, hy_lt, hx_not, hy_not, hxy_ne, ?_, ?_, ?_, ?_⟩
  · -- Branch 1: `cropFirst` at `x`
    intro hfind
    rw [singleCropPairs_true_eq hk_idx x] at hfind ⊢
    have hsp : sliceIdxPairs segs (slices.set k (lo, g)) = cropFirst idxPairs kFin x := by
      rw [sliceIdxPairs_set_eq]; unfold cropFirst; congr 1
      rw [hprev_end]; simp [idxPairs, sliceIdxPairs, lo, kFin]
    have hcr1 : IsCrookedPairing S.sites (mapSitePairs S.sites (cropFirst idxPairs kFin x)) :=
      (findCrookedSplitIdx_lt_iff hS.2.1 (by simp [cropFirst, hidx_len]; wr_omega) hcrop_x.1.1 hcrop_x.1.2).mp
        (by simpa [cropFirst, hidx_len] using hfind)
    refine ⟨hsp, by simp [hlen], ?_, ?_, by rw [hsp]; exact hcrop_x.1.1, by rw [hsp]; exact hcrop_x.1.2,
      by rwa [hsp], ?_, ?_⟩
    · intro k' hk'; simp only [List.getElem_set]
      split_ifs with heq
      · exact ⟨p, hp_lo, hlo_lt_g, by wr_omega, hfirst_nc, hprev_nc⟩
      · exact hvalid k' hk'
    · intro k1 hk1 k2 hk2 h12 hp12; simp only [List.getElem_set] at hp12 ⊢
      by_cases h1 : k = k1
      · by_cases h2 : k = k2
        · exact absurd (h1.symm.trans h2) h12
        · simp only [eq_true h1, eq_false h2, ↓reduceIte] at hp12 ⊢
          subst h1; have := hdisj k hk k2 hk2 h12 hp12; wr_omega
      · by_cases h2 : k = k2
        · simp only [eq_false h1, eq_true h2, ↓reduceIte] at hp12 ⊢
          subst h2; have := hdisj k1 hk1 k hk h12 hp12; wr_omega
        · simp only [eq_false h1, eq_false h2, ↓reduceIte] at hp12 ⊢
          exact hdisj k1 hk1 k2 hk2 h12 hp12
    · rw [hsp]; intro v hv
      have hv_or : v = x ∨ v ∈ pairEnds idxPairs := by
        rw [← pairEnds_set_snd idxPairs kFin.2 x] at hv
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
        rw [List.getElem_set]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr (List.getElem_mem (by simpa using ht))
      rcases hv_or with rfl | hv_old
      · exact Or.inr ⟨p, j, hj_lt, hcap_pj, by rw [← hx_eq, ← hy_eq]; wr_omega, Or.inl hx_eq⟩
      · rcases hend_src v hv_old with htip | ⟨p', j', hj', hc', hm', heq'⟩
        · exact Or.inl htip
        · exact Or.inr ⟨p', j', hj', hc', by wr_omega, heq'⟩
    · intro k' hk' g' hg1 hg2 hg'_cap; simp only [List.getElem_set] at hg1 hg2
      split_ifs at hg1 hg2 with heq
      · exact huniq_cap k hk g' hg1 (by wr_omega) (by wr_omega) hg'_cap
      · exact huniq_cap k' hk' g' hg1 hg2 (hne_g_other k' hk' g' (fun h => heq h.symm) hg1 hg2) hg'_cap
  · -- Branch 2: `cropSecond` at `y`
    intro hfind
    rw [singleCropPairs_false_eq hk_idx y] at hfind ⊢
    have hsp : sliceIdxPairs segs (slices.set k (g + 1, hi)) = cropSecond idxPairs kFin y := by
      rw [sliceIdxPairs_set_eq]; unfold cropSecond; congr 1
      rw [hnext_start]; simp [idxPairs, sliceIdxPairs, hi, kFin]
    have hcr2 : IsCrookedPairing S.sites (mapSitePairs S.sites (cropSecond idxPairs kFin y)) :=
      (findCrookedSplitIdx_lt_iff hS.2.1 (by simp [cropSecond, hidx_len]; wr_omega) hcrop_y.2.1 hcrop_y.2.2).mp
        (by simpa [cropSecond, hidx_len] using hfind)
    refine ⟨hsp, by simp [hlen], ?_, ?_, by rw [hsp]; exact hcrop_y.2.1, by rw [hsp]; exact hcrop_y.2.2,
      by rwa [hsp], ?_, ?_⟩
    · intro k' hk'; simp only [List.getElem_set]
      split_ifs with heq
      · exact ⟨p, by wr_omega, hg1_lt_hi, hp_hi, hnext_nc, hlast_nc⟩
      · exact hvalid k' hk'
    · intro k1 hk1 k2 hk2 h12 hp12; simp only [List.getElem_set] at hp12 ⊢
      have hpi : (segs.getD lo ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
          (segs.getD (g + 1) ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
        rw [hpathIdx_const p lo hp_lo (by wr_omega), hpathIdx_const p (g + 1) (by wr_omega) (by wr_omega)]
      by_cases h1 : k = k1
      · by_cases h2 : k = k2
        · exact absurd (h1.symm.trans h2) h12
        · simp only [eq_true h1, eq_false h2, ↓reduceIte] at hp12 ⊢
          subst h1; have := hdisj k hk k2 hk2 h12 (hpi.trans hp12); wr_omega
      · by_cases h2 : k = k2
        · simp only [eq_false h1, eq_true h2, ↓reduceIte] at hp12 ⊢
          subst h2; have := hdisj k1 hk1 k hk h12 (hp12.trans hpi.symm); wr_omega
        · simp only [eq_false h1, eq_false h2, ↓reduceIte] at hp12 ⊢
          exact hdisj k1 hk1 k2 hk2 h12 hp12
    · rw [hsp]; intro v hv
      have hv_or : v = y ∨ v ∈ pairEnds idxPairs := by
        rw [← pairEnds_set_fst idxPairs kFin.2 y] at hv
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
        rw [List.getElem_set]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr (List.getElem_mem (by simpa using ht))
      rcases hv_or with rfl | hv_old
      · exact Or.inr ⟨p, j, hj_lt, hcap_pj, by rw [← hx_eq, ← hy_eq]; wr_omega, Or.inr hy_eq⟩
      · rcases hend_src v hv_old with htip | ⟨p', j', hj', hc', hm', heq'⟩
        · exact Or.inl htip
        · exact Or.inr ⟨p', j', hj', hc', by wr_omega, heq'⟩
    · intro k' hk' g' hg1 hg2 hg'_cap; simp only [List.getElem_set] at hg1 hg2
      split_ifs at hg1 hg2 with heq
      · exact huniq_cap k hk g' (by wr_omega) hg2 (by wr_omega) hg'_cap
      · exact huniq_cap k' hk' g' hg1 hg2 (hne_g_other k' hk' g' (fun h => heq h.symm) hg1 hg2) hg'_cap
  · -- Branch 3: `doubleCropPairs` at `(k, d, x, y)`
    intro d hdu hdk hfind
    have hsp : sliceIdxPairs segs ((slices.set k (lo, g)).set d (g + 1, hi)) =
        doubleCropPairs idxPairs k d x y := by
      simp only [doubleCropPairs, sliceIdxPairs_set_eq, hprev_end, hnext_start]
      rw [List.getD_eq_getElem idxPairs (0, 0) hk_idx]
      simp [idxPairs, sliceIdxPairs, lo, hi]
    have ⟨hnd_dc, hlt_dc⟩ := pairEnds_doubleCropPairs_nodup_lt hnd hlt hk_idx (by wr_omega) hdk
      hx_lt hy_lt hx_not hy_not hxy_ne
    have hlen_dc : (doubleCropPairs idxPairs k d x y).length = u := by
      rw [doubleCropPairs_length, hidx_len]
    have hcr3 : IsCrookedPairing S.sites (mapSitePairs S.sites (doubleCropPairs idxPairs k d x y)) :=
      (findCrookedSplitIdx_lt_iff hS.2.1 (by wr_omega) hnd_dc hlt_dc).mp (by wr_omega)
    refine ⟨hsp, by simp [hlen], ?_, ?_, by rw [hsp]; exact hnd_dc, by rw [hsp]; exact hlt_dc,
      by rwa [hsp], ?_, ?_⟩
    · intro k' hk'; simp only [List.getElem_set]
      split_ifs with h1 h2
      · exact ⟨p, by wr_omega, hg1_lt_hi, hp_hi, hnext_nc, hlast_nc⟩
      · exact ⟨p, hp_lo, hlo_lt_g, by wr_omega, hfirst_nc, hprev_nc⟩
      · exact hvalid k' hk'
    · intro k1 hk1 k2 hk2 h12 hp12; simp only [List.getElem_set] at hp12 ⊢
      have hpi : (segs.getD lo ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
          (segs.getD (g + 1) ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
        rw [hpathIdx_const p lo hp_lo (by wr_omega), hpathIdx_const p (g + 1) (by wr_omega) (by wr_omega)]
      by_cases h1d : d = k1
      · by_cases h2d : d = k2
        · exact absurd (h1d.symm.trans h2d) h12
        · by_cases h2k : k = k2
          · simp only [eq_true h1d, eq_false h2d, eq_true h2k, ↓reduceIte] at hp12 ⊢; right; wr_omega
          · simp only [eq_true h1d, eq_false h2d, eq_false h2k, ↓reduceIte] at hp12 ⊢
            have := hdisj k hk k2 hk2 h2k (hpi.trans hp12); wr_omega
      · by_cases h1k : k = k1
        · by_cases h2d : d = k2
          · simp only [eq_false h1d, eq_true h1k, eq_true h2d, ↓reduceIte] at hp12 ⊢; left; wr_omega
          · by_cases h2k : k = k2
            · exact absurd (h1k.symm.trans h2k) h12
            · simp only [eq_false h1d, eq_true h1k, eq_false h2d, eq_false h2k, ↓reduceIte] at hp12 ⊢
              have := hdisj k hk k2 hk2 h2k hp12; wr_omega
        · by_cases h2d : d = k2
          · simp only [eq_false h1d, eq_false h1k, eq_true h2d, ↓reduceIte] at hp12 ⊢
            have := hdisj k1 hk1 k hk (fun h => h1k h.symm) (hp12.trans hpi.symm); wr_omega
          · by_cases h2k : k = k2
            · simp only [eq_false h1d, eq_false h1k, eq_false h2d, eq_true h2k, ↓reduceIte] at hp12 ⊢
              have := hdisj k1 hk1 k hk (fun h => h1k h.symm) hp12; wr_omega
            · simp only [eq_false h1d, eq_false h1k, eq_false h2d, eq_false h2k, ↓reduceIte] at hp12 ⊢
              exact hdisj k1 hk1 k2 hk2 h12 hp12
    · rw [hsp]; intro v hv
      have hpe_perm : (pairEnds (doubleCropPairs idxPairs k d x y)).Perm
          (pairEnds (doubleCropDiscard idxPairs kFin ⟨d, by wr_omega⟩ x y)) :=
        (doubleCropPairs_perm_discard hk_idx (by wr_omega) x y).flatMap (fun _ _ => List.Perm.refl _)
      have hv_or : v = x ∨ v = y ∨ v ∈ pairEnds idxPairs := by
        have hv' := hpe_perm.subset hv
        obtain ⟨r, hr, rfl | rfl⟩ := mem_pairEnds_iff.mp hv'
        · rcases List.mem_append.mp hr with hr1 | hr2
          · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_eraseIdx hr1)
            simp only [List.getElem_set] at *; split_ifs
            · exact Or.inr (Or.inr (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hk_idx, Or.inl rfl⟩))
            · exact Or.inr (Or.inr (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using ht), Or.inl rfl⟩))
          · rw [List.mem_singleton] at hr2; subst hr2; exact Or.inr (Or.inl rfl)
        · rcases List.mem_append.mp hr with hr1 | hr2
          · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_eraseIdx hr1)
            simp only [List.getElem_set] at *; split_ifs
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using ht), Or.inr rfl⟩))
          · rw [List.mem_singleton] at hr2; subst hr2
            exact Or.inr (Or.inr (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hk_idx, Or.inr rfl⟩))
      rcases hv_or with rfl | rfl | hv_old
      · exact Or.inr ⟨p, j, hj_lt, hcap_pj, by rw [← hx_eq, ← hy_eq]; wr_omega, Or.inl hx_eq⟩
      · exact Or.inr ⟨p, j, hj_lt, hcap_pj, by rw [← hx_eq, ← hy_eq]; wr_omega, Or.inr hy_eq⟩
      · rcases hend_src v hv_old with htip | ⟨p', j', hj', hc', hm', heq'⟩
        · exact Or.inl htip
        · exact Or.inr ⟨p', j', hj', hc', by wr_omega, heq'⟩
    · intro k' hk' g' hg1 hg2 hg'_cap; simp only [List.getElem_set] at hg1 hg2
      split_ifs at hg1 hg2 with h1 h2
      · exact huniq_cap k hk g' (by wr_omega) hg2 (by wr_omega) hg'_cap
      · exact huniq_cap k hk g' hg1 (by wr_omega) (by wr_omega) hg'_cap
      · exact huniq_cap k' hk' g' hg1 hg2 (hne_g_other k' hk' g' (fun h => h2 h.symm) hg1 hg2) hg'_cap
  · -- Branch 4: at least one of the 3 moves succeeds!
    rw [singleCropPairs_true_eq hk_idx x, singleCropPairs_false_eq hk_idx y]
    let kFinM : Fin (mapSitePairs S.sites idxPairs).length := ⟨k, by simp [mapSitePairs, hidx_len]; exact hk⟩
    have hx_memS : S.sites.getD x 0 ∈ S.sites := by
      rw [List.getD_eq_getElem _ _ hx_lt]; exact List.getElem_mem hx_lt
    have hy_memS : S.sites.getD y 0 ∈ S.sites := by
      rw [List.getD_eq_getElem _ _ hy_lt]; exact List.getElem_mem hy_lt
    have hnot_peS : ∀ z (hz_lt : z < S.sites.length), z ∉ pairEnds idxPairs →
        S.sites.getD z 0 ∉ pairEnds (mapSitePairs S.sites idxPairs) := by
      intro z hz_lt hz hm
      rw [pairEnds_mapSitePairs] at hm
      obtain ⟨c, hc, heq⟩ := List.mem_map.mp hm
      rw [List.getD_eq_getElem _ _ (hlt c hc), List.getD_eq_getElem _ _ hz_lt] at heq
      exact hz ((List.Nodup.getElem_inj_iff hS.2.1).mp heq ▸ hc)
    have hxyS_ne : S.sites.getD x 0 ≠ S.sites.getD y 0 := fun h => by
      rw [List.getD_eq_getElem _ _ hx_lt, List.getD_eq_getElem _ _ hy_lt] at h
      exact hxy_ne ((List.Nodup.getElem_inj_iff hS.2.1).mp h)
    have hA5 := (lemma_11_5 hS.2.1 (by simp [mapSitePairs, hidx_len]; wr_omega) hcr).2
      kFinM kFinM hx_memS hy_memS (hnot_peS x hx_lt hx_not) (hnot_peS y hy_lt hy_not) hxyS_ne
    have hsame_gap := isCrookedPairing_crop_same_gap hS.2.1 (by wr_omega) hnd hlt kFin
      hx_lt hy_lt hx_not hy_not hgap_xy
    rcases hA5 with h1 | h2 | h3 | h4 | ⟨_, dM, hdM_ne, hdM_cr⟩
    · left
      have hcr1 : IsCrookedPairing S.sites (mapSitePairs S.sites (cropFirst idxPairs kFin x)) := by
        rwa [cropFirst_mapSitePairs_eq S.sites idxPairs kFin x] at h1
      have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by simp [cropFirst, hidx_len]; wr_omega)
        hcrop_x.1.1 hcrop_x.1.2).mpr hcr1
      simpa [cropFirst, hidx_len] using h
    · right; left
      have hcr2 : IsCrookedPairing S.sites (mapSitePairs S.sites (cropSecond idxPairs kFin y)) :=
        hsame_gap.2.mp (by rwa [cropSecond_mapSitePairs_eq S.sites idxPairs kFin x] at h2)
      have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by simp [cropSecond, hidx_len]; wr_omega)
        hcrop_y.2.1 hcrop_y.2.2).mpr hcr2
      simpa [cropSecond, hidx_len] using h
    · left
      have hcr1 : IsCrookedPairing S.sites (mapSitePairs S.sites (cropFirst idxPairs kFin x)) :=
        hsame_gap.1.mpr (by rwa [cropFirst_mapSitePairs_eq S.sites idxPairs kFin y] at h3)
      have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by simp [cropFirst, hidx_len]; wr_omega)
        hcrop_x.1.1 hcrop_x.1.2).mpr hcr1
      simpa [cropFirst, hidx_len] using h
    · right; left
      have hcr2 : IsCrookedPairing S.sites (mapSitePairs S.sites (cropSecond idxPairs kFin y)) := by
        rwa [cropSecond_mapSitePairs_eq S.sites idxPairs kFin y] at h4
      have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by simp [cropSecond, hidx_len]; wr_omega)
        hcrop_y.2.1 hcrop_y.2.2).mpr hcr2
      simpa [cropSecond, hidx_len] using h
    · right; right
      have hd_lt : dM.1 < u := by have := dM.2; simp [mapSitePairs, hidx_len] at this; exact this
      have hdk : dM.1 ≠ k := fun h => hdM_ne (Fin.ext h)
      refine ⟨dM.1, hd_lt, hdk, ?_⟩
      let dFin : Fin idxPairs.length := ⟨dM.1, by wr_omega⟩
      have hmap_dc : doubleCropDiscard (mapSitePairs S.sites idxPairs) kFinM dM (S.sites.getD x 0) (S.sites.getD y 0) =
          mapSitePairs S.sites (doubleCropDiscard idxPairs kFin dFin x y) := by
        have hme : ∀ (l : List (ℕ × ℕ)) (i : ℕ), (l.eraseIdx i).map (fun q => (S.sites.getD q.1 0, S.sites.getD q.2 0)) =
            (l.map fun q => (S.sites.getD q.1 0, S.sites.getD q.2 0)).eraseIdx i := fun l i => by
          induction l generalizing i with
          | nil => simp
          | cons a tl ih => cases i with | zero => simp | succ i' => simp only [List.eraseIdx_cons_succ, List.map_cons, ih]
        simp only [doubleCropDiscard, mapSitePairs, List.map_append, List.map_cons, List.map_nil,
          hme, List.map_set, kFinM, kFin, dFin]
        simp [List.getElem_map]
      rw [hmap_dc] at hdM_cr
      have hperm := doubleCropPairs_perm_discard hk_idx dFin.2 x y
      have hsym := (hperm.map (fun q => (S.sites.getD q.1 0, S.sites.getD q.2 0))).map (fun q => s(q.1, q.2))
      have hcr_dc : IsCrookedPairing S.sites (mapSitePairs S.sites (doubleCropPairs idxPairs k dM.1 x y)) :=
        (IsCrookedPairing.of_unordered_perm hsym).mpr hdM_cr
      have ⟨hnd_dc, hlt_dc⟩ := pairEnds_doubleCropPairs_nodup_lt hnd hlt hk_idx dFin.2 hdk
        hx_lt hy_lt hx_not hy_not hxy_ne
      have hlen_dc : (doubleCropPairs idxPairs k dM.1 x y).length = u := by
        rw [doubleCropPairs_length, hidx_len]
      have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen_dc]; wr_omega) hnd_dc hlt_dc).mpr hcr_dc
      rwa [hlen_dc] at h

/-- When no active slice contains any cap with `min(startPos, endPos) = capPos`, `slices` itself
satisfies `SliceInv ... (capPos + 1)`. -/
theorem capStep_inactive_inv {S : Society} {u : ℕ} {Ps : List Path}
    {F : TrimmedSegFamily S u Ps} {segs : List PathSeg} {chainBase : Fin u → ℕ}
    {slices : List (ℕ × ℕ)} {capPos : ℕ}
    (hinv : SliceInv S u Ps F segs chainBase slices capPos)
    (hnone : ∀ k (hk : k < u) g, (slices[k]'(by have := hinv.1; wr_omega)).1 ≤ g →
      g < (slices[k]'(by have := hinv.1; wr_omega)).2 →
      (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).isCap = true →
      min (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
        (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).endPos ≠ capPos) :
    SliceInv S u Ps F segs chainBase slices (capPos + 1) := by
  obtain ⟨hlen, hvalid, hdisj, hnd, hlt, hcr, hend_src, hno_old⟩ := hinv
  refine ⟨hlen, hvalid, hdisj, hnd, hlt, hcr, ?_, ?_⟩
  · intro v hv
    rcases hend_src v hv with htip | ⟨p', j', hj', hc', hm', heq'⟩
    · exact Or.inl htip
    · exact Or.inr ⟨p', j', hj', hc', by wr_omega, heq'⟩
  · intro k hk g hg1 hg2 hg_cap
    have hge := hno_old k hk g hg1 hg2 hg_cap
    have hne := hnone k hk g hg1 hg2 hg_cap
    wr_omega

/-- In `applyCapAt (replicate n maxSegs) 0 segs`, if `capAt[pos] < segs.length`, then `g = capAt[pos]`
is the UNIQUE cap in `segs` with `min(startPos, endPos) = pos`; if `segs.length ≤ capAt[pos]`, NO cap
in `segs` has `min(startPos, endPos) = pos`! -/
theorem capAt_unique_cap {S : Society} {u : ℕ} {Ps : List Path}
    {F : TrimmedSegFamily S u Ps} {segs : List PathSeg} {chainBase : Fin u → ℕ}
    (_hbase_le : ∀ p : Fin u, chainBase p + (F.chains p).length ≤ segs.length)
    (hbase_get : ∀ p : Fin u, ∀ j (hj : j < (F.chains p).length),
      segs.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj)
    (hbase_cov : ∀ g < segs.length, ∃ p : Fin u, ∃ j, j < (F.chains p).length ∧ g = chainBase p + j)
    {maxSegs pos : ℕ} (hmax : segs.length ≤ maxSegs) (hpos : pos < S.sites.length) :
    let capAt := applyCapAt (List.replicate S.sites.length maxSegs) 0 segs
    have hlen : capAt.length = S.sites.length := by rw [applyCapAt_length, List.length_replicate]
    let g := capAt[pos]'(by wr_omega)
    (g < segs.length →
      (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).isCap = true ∧
      min (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
        (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).endPos = pos ∧
      ∀ g' < segs.length, (segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).isCap = true →
        min (segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).startPos
          (segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).endPos = pos → g' = g) ∧
    (segs.length ≤ g →
      ∀ g' < segs.length, (segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).isCap = true →
        min (segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).startPos
          (segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).endPos ≠ pos) := by
  intro capAt hlen g
  have hbound : ∀ s ∈ segs, s.isCap = true → min s.startPos s.endPos < (List.replicate S.sites.length maxSegs).length := by
    intro s hs _
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨p, j, hj, rfl⟩ := hbase_cov i hi
    have hseg := hbase_get p j hj
    rw [List.getD_eq_getElem _ _ hi] at hseg
    rw [hseg, List.length_replicate]
    have hv := F.seg_valid p j hj; wr_omega
  have hinj : ∀ i (hi : i < segs.length) j (hj : j < segs.length), i ≠ j →
      (segs[i]'hi).isCap = true → (segs[j]'hj).isCap = true →
      min (segs[i]'hi).startPos (segs[i]'hi).endPos ≠
        min (segs[j]'hj).startPos (segs[j]'hj).endPos := by
    intro i hi j hj hij hci hcj hm
    obtain ⟨p1, j1, hj1, rfl⟩ := hbase_cov i hi
    obtain ⟨p2, j2, hj2, rfl⟩ := hbase_cov j hj
    have hs1 := hbase_get p1 j1 hj1; rw [List.getD_eq_getElem _ _ hi] at hs1
    have hs2 := hbase_get p2 j2 hj2; rw [List.getD_eq_getElem _ _ hj] at hs2
    rw [hs1] at hci hm; rw [hs2] at hcj hm
    have hpj : p1 ≠ p2 ∨ j1 ≠ j2 := by
      by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; exact hij rfl
    have hdc := F.cap_ends_disj p1 p2 j1 hj1 j2 hj2 hpj hci hcj; wr_omega
  have ⟨hspec1, hspec2⟩ := applyCapAt_spec (capAt := List.replicate S.sites.length maxSegs) (base := 0)
    (segs := segs) hbound hinj
  constructor
  · intro hg_lt
    by_cases hex : ∃ i, ∃ hi : i < segs.length, (segs[i]'hi).isCap = true ∧
        min (segs[i]'hi).startPos (segs[i]'hi).endPos = pos
    · obtain ⟨i, hi, hci, hmi⟩ := hex
      have hgi : g = i := by
        have h := hspec1 i hi hci
        simp only [Nat.zero_add] at h
        have h1 : capAt[pos]'(by wr_omega) =
            capAt[min (segs[i]'hi).startPos (segs[i]'hi).endPos]'(by rw [hlen]; simpa using hbound _ (List.getElem_mem hi) hci) := by
          congr 1; exact hmi.symm
        exact h1.trans h
      subst hgi
      rw [List.getD_eq_getElem _ _ hi]
      refine ⟨hci, hmi, fun g' hg' hc' hm' => ?_⟩
      by_contra hne
      rw [List.getD_eq_getElem _ _ hg'] at hc' hm'
      exact hinj g' hg' g hi hne hc' hci (hm'.trans hmi.symm)
    · exfalso
      have hnone : ∀ s ∈ segs, s.isCap = true → min s.startPos s.endPos ≠ pos := by
        intro s hs hcs hms
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
        exact hex ⟨i, hi, hcs, hms⟩
      have h := hspec2 pos (by simp [hpos]) hnone
      simp only [List.getElem_replicate] at h
      have : g = maxSegs := h
      wr_omega
  · intro hg_ge g' hg' hc' hm'
    rw [List.getD_eq_getElem _ _ hg'] at hc' hm'
    have h := hspec1 g' hg' hc'
    simp only [Nat.zero_add] at h
    have h1 : capAt[pos]'(by wr_omega) =
        capAt[min (segs[g']'hg').startPos (segs[g']'hg').endPos]'(by rw [hlen]; simpa using hbound _ (List.getElem_mem hg') hc') := by
      congr 1; exact hm'.symm
    have : g = g' := h1.trans h
    wr_omega

/-- Under `VisitInv`, `totalVisits slices ≤ segs.length`. -/
theorem totalVisits_le_segs_length {S : Society} {u : ℕ} {Ps : List Path}
    {F : TrimmedSegFamily S u Ps} {segs : List PathSeg} {chainBase : Fin u → ℕ}
    (hbase_le : ∀ p : Fin u, chainBase p + (F.chains p).length ≤ segs.length)
    (hbase_get : ∀ p : Fin u, ∀ j (hj : j < (F.chains p).length),
      segs.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj)
    (hbase_ord : ∀ p₁ p₂ : Fin u, p₁ < p₂ → chainBase p₁ + (F.chains p₁).length ≤ chainBase p₂)
    {slices : List (ℕ × ℕ)} (hinv : VisitInv S u Ps F segs chainBase slices) :
    totalVisits slices ≤ segs.length := by
  obtain ⟨hlen, hvalid, hdisj, _, _, _⟩ := hinv
  have hpathIdx_const : ∀ (p' : Fin u) (t : ℕ), chainBase p' ≤ t → t < chainBase p' + (F.chains p').length →
      (segs.getD t ⟨0, 0, 0, 0, 0, false⟩).pathIdx = p'.1 := by
    intro p' t ht1 ht2
    have hb := hbase_get p' (t - chainBase p') (by wr_omega)
    rw [Nat.add_sub_of_le ht1] at hb; rw [hb]; exact (F.seg_valid p' _ (by wr_omega)).1
  have hdisj_ico : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin u)) : Set (Fin u))
      (fun k : Fin u => Finset.Ico (slices[k.1]'(by wr_omega)).1 (slices[k.1]'(by wr_omega)).2) := by
    intro k1 _ k2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    obtain ⟨p1, h1lo, _, h1hi, _⟩ := hvalid k1.1 k1.2
    obtain ⟨p2, h2lo, _, h2hi, _⟩ := hvalid k2.1 k2.2
    by_cases hpp : p1 = p2
    · subst hpp
      have hpi : (segs.getD (slices[k1.1]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
          (segs.getD (slices[k2.1]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
        rw [hpathIdx_const p1 _ h1lo (by wr_omega), hpathIdx_const p1 _ h2lo (by wr_omega)]
      have := hdisj k1.1 k1.2 k2.1 k2.2 (fun h => hne (Fin.ext h)) hpi
      wr_omega
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpp) with hlt | hgt
      · have := hbase_ord p1 p2 hlt; wr_omega
      · have := hbase_ord p2 p1 hgt; wr_omega
  have hsub : (Finset.univ : Finset (Fin u)).biUnion
      (fun k : Fin u => Finset.Ico (slices[k.1]'(by wr_omega)).1 (slices[k.1]'(by wr_omega)).2) ⊆
      Finset.range segs.length := by
    intro x hx
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
    simp only [Finset.mem_Ico] at hxk
    obtain ⟨p, _, _, hphi, _⟩ := hvalid k.1 k.2
    have hle := hbase_le p
    exact Finset.mem_range.mpr (by wr_omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion (by simpa using hdisj_ico), Finset.card_range] at hcard
  have hsum_eq : totalVisits slices ≤
      ∑ k : Fin u, (Finset.Ico (slices[k.1]'(by wr_omega)).1 (slices[k.1]'(by wr_omega)).2).card := by
    unfold totalVisits
    have h1 : (slices.map fun sl => sl.2 - sl.1 - 1).sum =
        ∑ k : Fin u, ((slices[k.1]'(by wr_omega)).2 - (slices[k.1]'(by wr_omega)).1 - 1) := by
      have hof : slices.map (fun sl => sl.2 - sl.1 - 1) =
          List.ofFn (fun k : Fin u => (slices[k.1]'(by wr_omega)).2 - (slices[k.1]'(by wr_omega)).1 - 1) := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi _; simp
      rw [hof, List.sum_ofFn]
    rw [h1]
    apply Finset.sum_le_sum
    intro k _
    rw [Nat.card_Ico]; wr_omega
  exact hsum_eq.trans hcard

/-- Helper: `totalVisits` after setting one entry `slices.set k newSl`. -/
theorem totalVisits_set_add (slices : List (ℕ × ℕ)) {k : ℕ} (hk : k < slices.length) (newSl : ℕ × ℕ) :
    totalVisits (slices.set k newSl) + ((slices[k]'hk).2 - (slices[k]'hk).1 - 1) =
      totalVisits slices + (newSl.2 - newSl.1 - 1) := by
  unfold totalVisits
  induction slices generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    cases k with
    | zero => simp; wr_omega
    | succ k' =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih (by simpa using hk)
      wr_omega

/-- Pure visit-restricting bridge: given `VisitInv` and two distinct internal visits `(k1, g1)` and
`(k2, g2)` (`k1 ≠ k2 ∨ g1 < g2`), every crooked single/double restriction preserves `VisitInv` and
strictly decreases `totalVisits`, AND at least one of the 4 single restrictions or (when `k1 = k2`)
the double restriction succeeds! -/
theorem visitStep_moves {S : Society} (hS : S.IsValid) {u : ℕ} (hu : 4 ≤ u)
    {Ps : List Path} (F : TrimmedSegFamily S u Ps)
    {segs : List PathSeg} {chainBase : Fin u → ℕ}
    (hbase_get : ∀ p : Fin u, ∀ j (hj : j < (F.chains p).length),
      segs.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj)
    (_hbase_ord : ∀ p₁ p₂ : Fin u, p₁ < p₂ → chainBase p₁ + (F.chains p₁).length ≤ chainBase p₂)
    {slices : List (ℕ × ℕ)} (hinv : VisitInv S u Ps F segs chainBase slices)
    {k1 g1 k2 g2 : ℕ} (hk1 : k1 < u) (hk2 : k2 < u)
    (h1lo : (slices[k1]'(by have := hinv.1; wr_omega)).1 < g1)
    (h1hi : g1 < (slices[k1]'(by have := hinv.1; wr_omega)).2)
    (h2lo : (slices[k2]'(by have := hinv.1; wr_omega)).1 < g2)
    (h2hi : g2 < (slices[k2]'(by have := hinv.1; wr_omega)).2)
    (hne12 : k1 ≠ k2 ∨ g1 < g2) :
    let idxPairs := sliceIdxPairs segs slices
    let x1 := (segs.getD g1 ⟨0, 0, 0, 0, 0, false⟩).startPos
    let x2 := (segs.getD g2 ⟨0, 0, 0, 0, 0, false⟩).startPos
    x1 < S.sites.length ∧ x2 < S.sites.length ∧
    x1 ∉ pairEnds idxPairs ∧ x2 ∉ pairEnds idxPairs ∧ x1 ≠ x2 ∧
    (∀ k (hk : k < u) g, (slices[k]'(by have := hinv.1; wr_omega)).1 < g →
      g < (slices[k]'(by have := hinv.1; wr_omega)).2 →
      let lo := (slices[k]'(by have := hinv.1; wr_omega)).1
      let hi := (slices[k]'(by have := hinv.1; wr_omega)).2
      let x := (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
      (findCrookedSplitIdx (singleCropPairs idxPairs k x true) < u →
        sliceIdxPairs segs (slices.set k (lo, g)) = singleCropPairs idxPairs k x true ∧
        VisitInv S u Ps F segs chainBase (slices.set k (lo, g)) ∧
        totalVisits (slices.set k (lo, g)) < totalVisits slices) ∧
      (findCrookedSplitIdx (singleCropPairs idxPairs k x false) < u →
        sliceIdxPairs segs (slices.set k (g, hi)) = singleCropPairs idxPairs k x false ∧
        VisitInv S u Ps F segs chainBase (slices.set k (g, hi)) ∧
        totalVisits (slices.set k (g, hi)) < totalVisits slices)) ∧
    (k1 = k2 → ∀ d, d < u → d ≠ k1 →
      findCrookedSplitIdx (doubleCropPairs idxPairs k1 d x1 x2) < u →
      let lo := (slices[k1]'(by have := hinv.1; wr_omega)).1
      let hi := (slices[k1]'(by have := hinv.1; wr_omega)).2
      sliceIdxPairs segs ((slices.set k1 (lo, g1)).set d (g2, hi)) = doubleCropPairs idxPairs k1 d x1 x2 ∧
      VisitInv S u Ps F segs chainBase ((slices.set k1 (lo, g1)).set d (g2, hi)) ∧
      totalVisits ((slices.set k1 (lo, g1)).set d (g2, hi)) < totalVisits slices) ∧
    (findCrookedSplitIdx (singleCropPairs idxPairs k1 x1 true) < u ∨
     findCrookedSplitIdx (singleCropPairs idxPairs k1 x1 false) < u ∨
     findCrookedSplitIdx (singleCropPairs idxPairs k2 x2 true) < u ∨
     findCrookedSplitIdx (singleCropPairs idxPairs k2 x2 false) < u ∨
     (k1 = k2 ∧ ∃ d < u, d ≠ k1 ∧ findCrookedSplitIdx (doubleCropPairs idxPairs k1 d x1 x2) < u)) := by
  obtain ⟨hlen, hvalid, hdisj, hnd, hlt, hcr⟩ := hinv
  wr_set idxPairs := sliceIdxPairs segs slices
  have hidx_len : idxPairs.length = u := by simp [idxPairs, sliceIdxPairs, hlen]
  have hpathIdx_const : ∀ (p' : Fin u) (t : ℕ), chainBase p' ≤ t → t < chainBase p' + (F.chains p').length →
      (segs.getD t ⟨0, 0, 0, 0, 0, false⟩).pathIdx = p'.1 := by
    intro p' t ht1 ht2
    have hb := hbase_get p' (t - chainBase p') (by wr_omega)
    rw [Nat.add_sub_of_le ht1] at hb; rw [hb]; exact (F.seg_valid p' _ (by wr_omega)).1
  have hprev_end_at : ∀ k (hk : k < u) g, (slices[k]'(by wr_omega)).1 < g → g < (slices[k]'(by wr_omega)).2 →
      (segs.getD (g - 1) ⟨0, 0, 0, 0, 0, false⟩).endPos = (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos := by
    intro k hk g hg1 hg2
    obtain ⟨p, hplo, _, hphi, _⟩ := hvalid k hk
    have hb1 := hbase_get p (g - 1 - chainBase p) (by wr_omega)
    rw [Nat.add_sub_of_le (by wr_omega)] at hb1
    have hb2 := hbase_get p (g - 1 - chainBase p + 1) (by wr_omega)
    rw [show chainBase p + (g - 1 - chainBase p + 1) = g by wr_omega] at hb2
    rw [hb1, hb2]; exact (F.seg_chain p (g - 1 - chainBase p) (by wr_omega)).2
  have hsite_of_lo : ∀ (p : Fin u) (j : ℕ) (hj : j < (F.chains p).length),
      let s := (F.chains p)[j]'hj
      (Ps.getD p.1 ⟨[], []⟩).verts[s.lo]'(by have hv := F.seg_valid p j hj; exact Nat.lt_trans hv.2.1 hv.2.2.1) =
        S.sites.getD s.startPos 0 := fun p j hj => by
    have hv := F.seg_valid p j hj
    dsimp only; rw [← List.getD_eq_getElem _ 0 (Nat.lt_trans hv.2.1 hv.2.2.1)]; exact hv.2.2.2.2.2.1
  have hsite_of_hi : ∀ (p : Fin u) (j : ℕ) (hj : j < (F.chains p).length),
      let s := (F.chains p)[j]'hj
      (Ps.getD p.1 ⟨[], []⟩).verts[s.hi]'(by have hv := F.seg_valid p j hj; exact hv.2.2.1) =
        S.sites.getD s.endPos 0 := fun p j hj => by
    have hv := F.seg_valid p j hj
    dsimp only; rw [← List.getD_eq_getElem _ 0 hv.2.2.1]; exact hv.2.2.2.2.2.2
  have hpos_inj : ∀ (p₁ p₂ : Fin u) (i₁ i₂ : ℕ)
      (hi₁ : i₁ < (Ps.getD p₁.1 ⟨[], []⟩).verts.length)
      (hi₂ : i₂ < (Ps.getD p₂.1 ⟨[], []⟩).verts.length)
      (c₁ c₂ : ℕ), c₁ < S.sites.length → c₂ < S.sites.length →
      (Ps.getD p₁.1 ⟨[], []⟩).verts[i₁]'hi₁ = S.sites.getD c₁ 0 →
      (Ps.getD p₂.1 ⟨[], []⟩).verts[i₂]'hi₂ = S.sites.getD c₂ 0 →
      (p₁ ≠ p₂ ∨ i₁ ≠ i₂) → c₁ ≠ c₂ := by
    intro p1 p2 i1 i2 hi1 hi2 c1 c2 hc1 hc2 hv1 hv2 hne heq
    subst heq
    have hveq : (Ps.getD p1.1 ⟨[], []⟩).verts[i1]'hi1 = (Ps.getD p2.1 ⟨[], []⟩).verts[i2]'hi2 :=
      hv1.trans hv2.symm
    rcases hne with hpne | hine
    · exact F.paths_disj p1 p2 hpne _ (List.getElem_mem hi1) (hveq ▸ List.getElem_mem hi2)
    · by_cases hp : p1 = p2
      · subst hp; exact hine ((List.Nodup.getElem_inj_iff (F.paths_nodup p1)).mp hveq)
      · exact F.paths_disj p1 p2 hp _ (List.getElem_mem hi1) (hveq ▸ List.getElem_mem hi2)
  have hdist1 : ∀ k (hk : k < u) g, (slices[k]'(by wr_omega)).1 < g → g < (slices[k]'(by wr_omega)).2 →
      (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos < S.sites.length ∧
      (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos ∉ pairEnds idxPairs := by
    intro k hk g hg1 hg2
    obtain ⟨p, hplo, _, hphi, _⟩ := hvalid k hk
    have hsegg : segs.getD g ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[g - chainBase p]'(by wr_omega) := by
      have hb := hbase_get p (g - chainBase p) (by wr_omega); rwa [Nat.add_sub_of_le (by wr_omega)] at hb
    have hsp_lt := (F.seg_valid p (g - chainBase p) (by wr_omega)).2.2.2.1
    refine ⟨by rw [hsegg]; exact hsp_lt, fun hmem => ?_⟩
    obtain ⟨r, hr, hreq | hreq⟩ := mem_pairEnds_iff.mp hmem
    · obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hr
      have hk'u : k' < u := by simpa [idxPairs, sliceIdxPairs, hlen] using hk'
      obtain ⟨p', hp'lo, _, hp'hi, _⟩ := hvalid k' hk'u
      have hsegk' : segs.getD (slices[k']'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩ =
          (F.chains p')[(slices[k']'(by wr_omega)).1 - chainBase p']'(by wr_omega) := by
        have hb := hbase_get p' ((slices[k']'(by wr_omega)).1 - chainBase p') (by wr_omega)
        rwa [Nat.add_sub_of_le hp'lo] at hb
      simp only [idxPairs, sliceIdxPairs, List.getElem_map, hsegg, hsegk'] at hreq
      have hne_pi : p ≠ p' ∨ ((F.chains p)[g - chainBase p]'(by wr_omega)).lo ≠
          ((F.chains p')[(slices[k']'(by wr_omega)).1 - chainBase p']'(by wr_omega)).lo := by
        by_cases hpp : p = p'
        · subst hpp; right
          by_cases hkk : k = k'
          · subst hkk
            have h1 := chain_site_pos_inj F p (by wr_omega) (by wr_omega) (show (slices[k]'(by wr_omega)).1 - chainBase p < g - chainBase p by wr_omega)
            have h2 := (F.seg_valid p ((slices[k]'(by wr_omega)).1 - chainBase p) (by wr_omega)).2.1; wr_omega
          · have hpi : (segs.getD (slices[k]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
                (segs.getD (slices[k']'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
              rw [hpathIdx_const p _ hplo (by wr_omega), hpathIdx_const p _ hp'lo (by wr_omega)]
            rcases hdisj k hk k' hk'u hkk hpi with h12 | h21
            · have h1 := chain_site_pos_inj F p (by wr_omega) (by wr_omega) (show g - chainBase p < (slices[k']'(by wr_omega)).1 - chainBase p by wr_omega)
              have h2 := (F.seg_valid p (g - chainBase p) (by wr_omega)).2.1; wr_omega
            · have h1 := chain_site_pos_inj F p (by wr_omega) (by wr_omega) (show (slices[k']'(by wr_omega)).1 - chainBase p < g - chainBase p by wr_omega)
              have h2 := (F.seg_valid p ((slices[k']'(by wr_omega)).1 - chainBase p) (by wr_omega)).2.1; wr_omega
        · exact Or.inl hpp
      have hv1 := F.seg_valid p (g - chainBase p) (by wr_omega)
      have hv2 := F.seg_valid p' ((slices[k']'(by wr_omega)).1 - chainBase p') (by wr_omega)
      exact hpos_inj p p' _ _ (Nat.lt_trans hv1.2.1 hv1.2.2.1) (Nat.lt_trans hv2.2.1 hv2.2.2.1)
        _ _ hsp_lt hv2.2.2.2.1 (hsite_of_lo p _ (by wr_omega)) (hsite_of_lo p' _ (by wr_omega)) hne_pi hreq
    · obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hr
      have hk'u : k' < u := by simpa [idxPairs, sliceIdxPairs, hlen] using hk'
      obtain ⟨p', hp'lo, _, hp'hi, _⟩ := hvalid k' hk'u
      have hsegk' : segs.getD ((slices[k']'(by wr_omega)).2 - 1) ⟨0, 0, 0, 0, 0, false⟩ =
          (F.chains p')[(slices[k']'(by wr_omega)).2 - 1 - chainBase p']'(by wr_omega) := by
        have hb := hbase_get p' ((slices[k']'(by wr_omega)).2 - 1 - chainBase p') (by wr_omega)
        rwa [Nat.add_sub_of_le (by wr_omega)] at hb
      simp only [idxPairs, sliceIdxPairs, List.getElem_map, hsegg, hsegk'] at hreq
      have hne_pi : p ≠ p' ∨ ((F.chains p)[g - chainBase p]'(by wr_omega)).lo ≠
          ((F.chains p')[(slices[k']'(by wr_omega)).2 - 1 - chainBase p']'(by wr_omega)).hi := by
        by_cases hpp : p = p'
        · subst hpp; right
          by_cases hkk : k = k'
          · subst hkk
            rcases eq_or_lt_of_le (show g - chainBase p ≤ (slices[k]'(by wr_omega)).2 - 1 - chainBase p by wr_omega) with heq | hlt'
            · have h2 := (F.seg_valid p (g - chainBase p) (by wr_omega)).2.1; simp only [← heq]; wr_omega
            · have h1 := chain_site_pos_inj F p (by wr_omega) (by wr_omega) hlt'
              have h2 := (F.seg_valid p (g - chainBase p) (by wr_omega)).2.1
              have h3 := (F.seg_valid p ((slices[k]'(by wr_omega)).2 - 1 - chainBase p) (by wr_omega)).2.1; wr_omega
          · have hpi : (segs.getD (slices[k]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
                (segs.getD (slices[k']'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
              rw [hpathIdx_const p _ hplo (by wr_omega), hpathIdx_const p _ hp'lo (by wr_omega)]
            rcases hdisj k hk k' hk'u hkk hpi with h12 | h21
            · have h1 := chain_site_pos_inj F p (by wr_omega) (by wr_omega) (show g - chainBase p < (slices[k']'(by wr_omega)).2 - 1 - chainBase p by wr_omega)
              have h2 := (F.seg_valid p (g - chainBase p) (by wr_omega)).2.1
              have h3 := (F.seg_valid p ((slices[k']'(by wr_omega)).2 - 1 - chainBase p) (by wr_omega)).2.1; wr_omega
            · have h1 := chain_site_pos_inj F p (by wr_omega) (by wr_omega) (show (slices[k']'(by wr_omega)).2 - 1 - chainBase p < g - chainBase p - 1 by wr_omega)
              have h2 := (F.seg_valid p (g - chainBase p - 1) (by wr_omega)).2.1
              have h3 := (F.seg_chain p (g - chainBase p - 1) (by wr_omega)).1
              simp only [show g - chainBase p - 1 + 1 = g - chainBase p by wr_omega] at h3; wr_omega
        · exact Or.inl hpp
      have hv1 := F.seg_valid p (g - chainBase p) (by wr_omega)
      have hv2 := F.seg_valid p' ((slices[k']'(by wr_omega)).2 - 1 - chainBase p') (by wr_omega)
      exact hpos_inj p p' _ _ (Nat.lt_trans hv1.2.1 hv1.2.2.1) hv2.2.2.1
        _ _ hsp_lt hv2.2.2.2.2.1 (hsite_of_lo p _ (by wr_omega)) (hsite_of_hi p' _ (by wr_omega)) hne_pi hreq
  wr_set x1 := (segs.getD g1 ⟨0, 0, 0, 0, 0, false⟩).startPos
  wr_set x2 := (segs.getD g2 ⟨0, 0, 0, 0, 0, false⟩).startPos
  have ⟨hx1_lt, hx1_not⟩ := hdist1 k1 hk1 g1 h1lo h1hi
  have ⟨hx2_lt, hx2_not⟩ := hdist1 k2 hk2 g2 h2lo h2hi
  have hx12 : x1 ≠ x2 := by
    obtain ⟨p1, hp1lo, _, hp1hi, _⟩ := hvalid k1 hk1
    obtain ⟨p2, hp2lo, _, hp2hi, _⟩ := hvalid k2 hk2
    have hs1 : segs.getD g1 ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p1)[g1 - chainBase p1]'(by wr_omega) := by
      have hb := hbase_get p1 (g1 - chainBase p1) (by wr_omega); rwa [Nat.add_sub_of_le (by wr_omega)] at hb
    have hs2 : segs.getD g2 ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p2)[g2 - chainBase p2]'(by wr_omega) := by
      have hb := hbase_get p2 (g2 - chainBase p2) (by wr_omega); rwa [Nat.add_sub_of_le (by wr_omega)] at hb
    dsimp only [x1, x2]; rw [hs1, hs2]
    have hne_pi : p1 ≠ p2 ∨ ((F.chains p1)[g1 - chainBase p1]'(by wr_omega)).lo ≠
        ((F.chains p2)[g2 - chainBase p2]'(by wr_omega)).lo := by
      by_cases hpp : p1 = p2
      · subst hpp; right
        have hne_g : g1 ≠ g2 := by
          rcases hne12 with hkk | hlt'
          · have hpi : (segs.getD (slices[k1]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
                (segs.getD (slices[k2]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
              rw [hpathIdx_const p1 _ hp1lo (by wr_omega), hpathIdx_const p1 _ hp2lo (by wr_omega)]
            rcases hdisj k1 hk1 k2 hk2 hkk hpi with h12 | h21 <;> wr_omega
          · wr_omega
        rcases lt_or_gt_of_ne hne_g with hlt' | hgt'
        · have h1 := chain_site_pos_inj F p1 (by wr_omega) (by wr_omega) (show g1 - chainBase p1 < g2 - chainBase p1 by wr_omega)
          have h2 := (F.seg_valid p1 (g1 - chainBase p1) (by wr_omega)).2.1; wr_omega
        · have h1 := chain_site_pos_inj F p1 (by wr_omega) (by wr_omega) (show g2 - chainBase p1 < g1 - chainBase p1 by wr_omega)
          have h2 := (F.seg_valid p1 (g2 - chainBase p1) (by wr_omega)).2.1; wr_omega
      · exact Or.inl hpp
    have hv1 := F.seg_valid p1 (g1 - chainBase p1) (by wr_omega)
    have hv2 := F.seg_valid p2 (g2 - chainBase p2) (by wr_omega)
    exact hpos_inj p1 p2 _ _ (Nat.lt_trans hv1.2.1 hv1.2.2.1) (Nat.lt_trans hv2.2.1 hv2.2.2.1)
      _ _ hv1.2.2.2.1 hv2.2.2.2.1 (hsite_of_lo p1 _ (by wr_omega)) (hsite_of_lo p2 _ (by wr_omega)) hne_pi
  refine ⟨hx1_lt, hx2_lt, hx1_not, hx2_not, hx12, ?_, ?_, ?_⟩
  · -- Single-restriction invariant for any `(k, g)`
    intro k hk g hg1 hg2
    obtain ⟨p, hplo, _, hphi, hnc⟩ := hvalid k hk
    wr_set lo := (slices[k]'(by wr_omega)).1
    wr_set hi := (slices[k]'(by wr_omega)).2
    wr_set x := (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
    have hk_idx : k < idxPairs.length := by wr_omega
    have ⟨hx_lt, hx_not⟩ := hdist1 k hk g hg1 hg2
    have hcrop := pairEnds_crop_nodup_lt hnd hlt hk_idx hx_lt hx_not
    constructor
    · intro hfind
      rw [singleCropPairs_true_eq hk_idx x] at hfind ⊢
      have hpe := hprev_end_at k hk g hg1 hg2
      have hsp : sliceIdxPairs segs (slices.set k (lo, g)) = cropFirst idxPairs ⟨k, hk_idx⟩ x := by
        rw [sliceIdxPairs_set_eq]; unfold cropFirst; congr 1
        rw [hpe]; simp [idxPairs, sliceIdxPairs, lo, x]
      have hlen_cf : (cropFirst idxPairs ⟨k, hk_idx⟩ x).length = u := by simp [cropFirst, hidx_len]
      have hcr' : IsCrookedPairing S.sites (mapSitePairs S.sites (cropFirst idxPairs ⟨k, hk_idx⟩ x)) :=
        (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen_cf]; wr_omega) hcrop.1.1 hcrop.1.2).mp
          (by rw [hlen_cf]; exact hfind)
      have htv := totalVisits_set_add slices (show k < slices.length by wr_omega) (lo, g)
      refine ⟨hsp, ⟨by simp [hlen], ?_, ?_, by rw [hsp]; exact hcrop.1.1, by rw [hsp]; exact hcrop.1.2,
        by rwa [hsp]⟩, by wr_omega⟩
      · intro k' hk'; simp only [List.getElem_set]
        split_ifs with heq
        · exact ⟨p, hplo, hg1, by wr_omega, fun t ht1 ht2 => hnc t ht1 (by wr_omega)⟩
        · exact hvalid k' hk'
      · intro k1' h1 k2' h2 h12 hp12; simp only [List.getElem_set] at hp12 ⊢
        by_cases h1e : k = k1'
        · by_cases h2e : k = k2'
          · exact absurd (h1e.symm.trans h2e) h12
          · simp only [eq_true h1e, eq_false h2e, ↓reduceIte] at hp12 ⊢
            subst h1e; have := hdisj k hk k2' h2 h12 hp12; wr_omega
        · by_cases h2e : k = k2'
          · simp only [eq_false h1e, eq_true h2e, ↓reduceIte] at hp12 ⊢
            subst h2e; have := hdisj k1' h1 k hk h12 hp12; wr_omega
          · simp only [eq_false h1e, eq_false h2e, ↓reduceIte] at hp12 ⊢
            exact hdisj k1' h1 k2' h2 h12 hp12
    · intro hfind
      rw [singleCropPairs_false_eq hk_idx x] at hfind ⊢
      have hsp : sliceIdxPairs segs (slices.set k (g, hi)) = cropSecond idxPairs ⟨k, hk_idx⟩ x := by
        rw [sliceIdxPairs_set_eq]; unfold cropSecond; congr 1
        simp [idxPairs, sliceIdxPairs, hi, x]
      have hlen_cs : (cropSecond idxPairs ⟨k, hk_idx⟩ x).length = u := by simp [cropSecond, hidx_len]
      have hcr' : IsCrookedPairing S.sites (mapSitePairs S.sites (cropSecond idxPairs ⟨k, hk_idx⟩ x)) :=
        (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen_cs]; wr_omega) hcrop.2.1 hcrop.2.2).mp
          (by rw [hlen_cs]; exact hfind)
      have htv := totalVisits_set_add slices (show k < slices.length by wr_omega) (g, hi)
      refine ⟨hsp, ⟨by simp [hlen], ?_, ?_, by rw [hsp]; exact hcrop.2.1, by rw [hsp]; exact hcrop.2.2,
        by rwa [hsp]⟩, by wr_omega⟩
      · intro k' hk'; simp only [List.getElem_set]
        split_ifs with heq
        · exact ⟨p, by wr_omega, hg2, hphi, fun t ht1 ht2 => hnc t (by wr_omega) ht2⟩
        · exact hvalid k' hk'
      · intro k1' h1 k2' h2 h12 hp12; simp only [List.getElem_set] at hp12 ⊢
        have hpi : (segs.getD lo ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
            (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
          rw [hpathIdx_const p lo hplo (by wr_omega), hpathIdx_const p g (by wr_omega) (by wr_omega)]
        by_cases h1e : k = k1'
        · by_cases h2e : k = k2'
          · exact absurd (h1e.symm.trans h2e) h12
          · simp only [eq_true h1e, eq_false h2e, ↓reduceIte] at hp12 ⊢
            subst h1e; have := hdisj k hk k2' h2 h12 (hpi.trans hp12); wr_omega
        · by_cases h2e : k = k2'
          · simp only [eq_false h1e, eq_true h2e, ↓reduceIte] at hp12 ⊢
            subst h2e; have := hdisj k1' h1 k hk h12 (hp12.trans hpi.symm); wr_omega
          · simp only [eq_false h1e, eq_false h2e, ↓reduceIte] at hp12 ⊢
            exact hdisj k1' h1 k2' h2 h12 hp12
  · -- Double-restriction invariant when `k1 = k2`
    intro hk12 d hdu hdk hfind
    subst hk12
    have hg1_lt_g2 : g1 < g2 := hne12.resolve_left (fun h => h rfl)
    obtain ⟨p, hplo, _, hphi, hnc⟩ := hvalid k1 hk1
    wr_set lo := (slices[k1]'(by wr_omega)).1
    wr_set hi := (slices[k1]'(by wr_omega)).2
    have hpe1 := hprev_end_at k1 hk1 g1 h1lo h1hi
    have hsp : sliceIdxPairs segs ((slices.set k1 (lo, g1)).set d (g2, hi)) =
        doubleCropPairs idxPairs k1 d x1 x2 := by
      simp only [doubleCropPairs, sliceIdxPairs_set_eq, hpe1]
      rw [List.getD_eq_getElem idxPairs (0, 0) (by wr_omega)]
      simp [idxPairs, sliceIdxPairs, lo, hi, x1, x2]
    have ⟨hnd_dc, hlt_dc⟩ := pairEnds_doubleCropPairs_nodup_lt hnd hlt (by wr_omega) (by wr_omega) hdk
      hx1_lt hx2_lt hx1_not hx2_not hx12
    have hlen_dc : (doubleCropPairs idxPairs k1 d x1 x2).length = u := by
      rw [doubleCropPairs_length, hidx_len]
    have hcr' : IsCrookedPairing S.sites (mapSitePairs S.sites (doubleCropPairs idxPairs k1 d x1 x2)) :=
      (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen_dc]; wr_omega) hnd_dc hlt_dc).mp
        (by rw [hlen_dc]; exact hfind)
    have htv1 := totalVisits_set_add slices (show k1 < slices.length by wr_omega) (lo, g1)
    have htv2 := totalVisits_set_add (slices.set k1 (lo, g1)) (by simp [hlen]; exact hdu) (g2, hi)
    have hgetd : (slices.set k1 (lo, g1))[d]'(by simp [hlen]; exact hdu) = slices[d]'(by wr_omega) :=
      List.getElem_set_ne (Ne.symm hdk) (by simp [hlen]; exact hdu)
    rw [hgetd] at htv2
    refine ⟨hsp, ⟨by simp [hlen], ?_, ?_, by rw [hsp]; exact hnd_dc, by rw [hsp]; exact hlt_dc,
      by rwa [hsp]⟩, by wr_omega⟩
    · intro k' hk'; simp only [List.getElem_set]
      split_ifs with h1' h2'
      · exact ⟨p, by wr_omega, h2hi, hphi, fun t ht1 ht2 => hnc t (by wr_omega) ht2⟩
      · exact ⟨p, hplo, h1lo, by wr_omega, fun t ht1 ht2 => hnc t ht1 (by wr_omega)⟩
      · exact hvalid k' hk'
    · intro ka hka kb hkb hab hpab; simp only [List.getElem_set] at hpab ⊢
      have hpi : (segs.getD lo ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
          (segs.getD g2 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
        rw [hpathIdx_const p lo hplo (by wr_omega), hpathIdx_const p g2 (by wr_omega) (by wr_omega)]
      by_cases h1d : d = ka
      · by_cases h2d : d = kb
        · exact absurd (h1d.symm.trans h2d) hab
        · by_cases h2k : k1 = kb
          · simp only [eq_true h1d, eq_false h2d, eq_true h2k, ↓reduceIte] at hpab ⊢; right; wr_omega
          · simp only [eq_true h1d, eq_false h2d, eq_false h2k, ↓reduceIte] at hpab ⊢
            have := hdisj k1 hk1 kb hkb h2k (hpi.trans hpab); wr_omega
      · by_cases h1k : k1 = ka
        · by_cases h2d : d = kb
          · simp only [eq_false h1d, eq_true h1k, eq_true h2d, ↓reduceIte] at hpab ⊢; left; wr_omega
          · by_cases h2k : k1 = kb
            · exact absurd (h1k.symm.trans h2k) hab
            · simp only [eq_false h1d, eq_true h1k, eq_false h2d, eq_false h2k, ↓reduceIte] at hpab ⊢
              have := hdisj k1 hk1 kb hkb h2k hpab; wr_omega
        · by_cases h2d : d = kb
          · simp only [eq_false h1d, eq_false h1k, eq_true h2d, ↓reduceIte] at hpab ⊢
            have := hdisj ka hka k1 hk1 (fun h => h1k h.symm) (hpab.trans hpi.symm); wr_omega
          · by_cases h2k : k1 = kb
            · simp only [eq_false h1d, eq_false h1k, eq_false h2d, eq_true h2k, ↓reduceIte] at hpab ⊢
              have := hdisj ka hka k1 hk1 (fun h => h1k h.symm) hpab; wr_omega
            · simp only [eq_false h1d, eq_false h1k, eq_false h2d, eq_false h2k, ↓reduceIte] at hpab ⊢
              exact hdisj ka hka kb hkb hab hpab
  · -- At least one move succeeds by `lemma_11_5` Part 2!
    have hk1_idx : k1 < idxPairs.length := by wr_omega
    have hk2_idx : k2 < idxPairs.length := by wr_omega
    rw [singleCropPairs_true_eq hk1_idx x1, singleCropPairs_false_eq hk1_idx x1,
      singleCropPairs_true_eq hk2_idx x2, singleCropPairs_false_eq hk2_idx x2]
    let k1Fin : Fin idxPairs.length := ⟨k1, hk1_idx⟩
    let k2Fin : Fin idxPairs.length := ⟨k2, hk2_idx⟩
    let k1FinM : Fin (mapSitePairs S.sites idxPairs).length := ⟨k1, by simp [mapSitePairs, hidx_len]; exact hk1⟩
    let k2FinM : Fin (mapSitePairs S.sites idxPairs).length := ⟨k2, by simp [mapSitePairs, hidx_len]; exact hk2⟩
    have hx1_memS : S.sites.getD x1 0 ∈ S.sites := by
      rw [List.getD_eq_getElem _ _ hx1_lt]; exact List.getElem_mem hx1_lt
    have hx2_memS : S.sites.getD x2 0 ∈ S.sites := by
      rw [List.getD_eq_getElem _ _ hx2_lt]; exact List.getElem_mem hx2_lt
    have hnot_peS : ∀ z (hz_lt : z < S.sites.length), z ∉ pairEnds idxPairs →
        S.sites.getD z 0 ∉ pairEnds (mapSitePairs S.sites idxPairs) := by
      intro z hz_lt hz hm
      rw [pairEnds_mapSitePairs] at hm
      obtain ⟨c, hc, heq⟩ := List.mem_map.mp hm
      rw [List.getD_eq_getElem _ _ (hlt c hc), List.getD_eq_getElem _ _ hz_lt] at heq
      exact hz ((List.Nodup.getElem_inj_iff hS.2.1).mp heq ▸ hc)
    have hx12S_ne : S.sites.getD x1 0 ≠ S.sites.getD x2 0 := fun h => by
      rw [List.getD_eq_getElem _ _ hx1_lt, List.getD_eq_getElem _ _ hx2_lt] at h
      exact hx12 ((List.Nodup.getElem_inj_iff hS.2.1).mp h)
    have hA5 := (lemma_11_5 hS.2.1 (by simp [mapSitePairs, hidx_len]; wr_omega) hcr).2
      k1FinM k2FinM hx1_memS hx2_memS (hnot_peS x1 hx1_lt hx1_not) (hnot_peS x2 hx2_lt hx2_not) hx12S_ne
    have hcrop1 := pairEnds_crop_nodup_lt hnd hlt hk1_idx hx1_lt hx1_not
    have hcrop2 := pairEnds_crop_nodup_lt hnd hlt hk2_idx hx2_lt hx2_not
    rcases hA5 with h1 | h2 | h3 | h4 | ⟨hk_eq, dM, hdM_ne, hdM_cr⟩
    · left
      have hcr1 : IsCrookedPairing S.sites (mapSitePairs S.sites (cropFirst idxPairs k1Fin x1)) := by
        rwa [cropFirst_mapSitePairs_eq S.sites idxPairs k1Fin x1] at h1
      have hlen1 : (cropFirst idxPairs k1Fin x1).length = u := by simp [cropFirst, hidx_len]
      have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen1]; wr_omega)
        hcrop1.1.1 hcrop1.1.2).mpr hcr1
      rwa [hlen1] at h
    · right; left
      have hcr2 : IsCrookedPairing S.sites (mapSitePairs S.sites (cropSecond idxPairs k1Fin x1)) := by
        rwa [cropSecond_mapSitePairs_eq S.sites idxPairs k1Fin x1] at h2
      have hlen2 : (cropSecond idxPairs k1Fin x1).length = u := by simp [cropSecond, hidx_len]
      have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen2]; wr_omega)
        hcrop1.2.1 hcrop1.2.2).mpr hcr2
      rwa [hlen2] at h
    · right; right; left
      have hcr3 : IsCrookedPairing S.sites (mapSitePairs S.sites (cropFirst idxPairs k2Fin x2)) := by
        rwa [cropFirst_mapSitePairs_eq S.sites idxPairs k2Fin x2] at h3
      have hlen3 : (cropFirst idxPairs k2Fin x2).length = u := by simp [cropFirst, hidx_len]
      have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen3]; wr_omega)
        hcrop2.1.1 hcrop2.1.2).mpr hcr3
      rwa [hlen3] at h
    · right; right; right; left
      have hcr4 : IsCrookedPairing S.sites (mapSitePairs S.sites (cropSecond idxPairs k2Fin x2)) := by
        rwa [cropSecond_mapSitePairs_eq S.sites idxPairs k2Fin x2] at h4
      have hlen4 : (cropSecond idxPairs k2Fin x2).length = u := by simp [cropSecond, hidx_len]
      have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen4]; wr_omega)
        hcrop2.2.1 hcrop2.2.2).mpr hcr4
      rwa [hlen4] at h
    · right; right; right; right
      have hk12_eq : k1 = k2 := congrArg Fin.val hk_eq
      have hd_lt : dM.1 < u := by have := dM.2; simp [mapSitePairs, hidx_len] at this; exact this
      have hdk : dM.1 ≠ k1 := fun h => hdM_ne (Fin.ext h)
      refine ⟨hk12_eq, dM.1, hd_lt, hdk, ?_⟩
      let dFin : Fin idxPairs.length := ⟨dM.1, by wr_omega⟩
      have hmap_dc : doubleCropDiscard (mapSitePairs S.sites idxPairs) k1FinM dM (S.sites.getD x1 0) (S.sites.getD x2 0) =
          mapSitePairs S.sites (doubleCropDiscard idxPairs k1Fin dFin x1 x2) := by
        have hme : ∀ (l : List (ℕ × ℕ)) (i : ℕ), (l.eraseIdx i).map (fun q => (S.sites.getD q.1 0, S.sites.getD q.2 0)) =
            (l.map fun q => (S.sites.getD q.1 0, S.sites.getD q.2 0)).eraseIdx i := fun l i => by
          induction l generalizing i with
          | nil => simp
          | cons a tl ih => cases i with | zero => simp | succ i' => simp only [List.eraseIdx_cons_succ, List.map_cons, ih]
        simp only [doubleCropDiscard, mapSitePairs, List.map_append, List.map_cons, List.map_nil,
          hme, List.map_set, k1FinM, k1Fin, dFin]
        simp [List.getElem_map]
      rw [hmap_dc] at hdM_cr
      have hperm := doubleCropPairs_perm_discard hk1_idx dFin.2 x1 x2
      have hsym := (hperm.map (fun q => (S.sites.getD q.1 0, S.sites.getD q.2 0))).map (fun q => s(q.1, q.2))
      have hcr_dc : IsCrookedPairing S.sites (mapSitePairs S.sites (doubleCropPairs idxPairs k1 dM.1 x1 x2)) :=
        (IsCrookedPairing.of_unordered_perm hsym).mpr hdM_cr
      have ⟨hnd_dc, hlt_dc⟩ := pairEnds_doubleCropPairs_nodup_lt hnd hlt hk1_idx dFin.2 hdk
        hx1_lt hx2_lt hx1_not hx2_not hx12
      have hlen_dc : (doubleCropPairs idxPairs k1 dM.1 x1 x2).length = u := by
        rw [doubleCropPairs_length, hidx_len]
      have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen_dc]; wr_omega) hnd_dc hlt_dc).mpr hcr_dc
      rwa [hlen_dc] at h

/-! ## Section 2: `trySingleCrop` and `doDoubleCrop` -/

/-- Test replacing `pairsPtr[2 * k + side]` with `newPos` via `findCrookedSplit`. Keeps the
update and returns `1` on a crooked hit (`ans < u`); restores the old value and returns `0` on a
miss. (`side = 1` for `isFirst = true` / `cropFirst`; `side = 0` for `isFirst = false` / `cropSecond`.) -/
wram_def trySingleCrop (findP : ℕ) (u, pairsPtr, ePtr, k, newPos, side) {
  pos := k + k + side
  oldVal := mem[pairsPtr + pos]
  mem[pairsPtr + pos] := newPos
  ans := findP(u, pairsPtr, ePtr)
  if ans < u {
    return 1
  } else {
    mem[pairsPtr + pos] := oldVal
    return 0
  }
}

def trySingleCropSpec (w : ℕ) : Spec (List (ℕ × ℕ) × List ℕ × ℕ × ℕ × Bool) where
  pre := fun (idxPairs, initE, k, newPos, isFirst) args =>
    ⨆ (pairsPtr : ℕ) (ePtr : ℕ),
      let u := idxPairs.length
      ⌜args = [u, pairsPtr, ePtr, k, newPos, if isFirst then 1 else 0] ∧
        2 ≤ u ∧ initE.length = 2 * u ∧ k < u ∧ newPos < 2 ^ w ∧
        (∀ x ∈ pairEnds idxPairs, x < 2 ^ w) ∧
        pairsPtr + 2 * u < 2 ^ w ∧ ePtr + 2 * u < 2 ^ w⌝ *
      Assn.list pairsPtr (pairEnds idxPairs) * Assn.list ePtr initE
  post := fun (idxPairs, _, k, newPos, isFirst) args ret =>
    ⨆ (pairsPtr : ℕ) (ePtr : ℕ),
      let u := idxPairs.length
      let idxPairs' := singleCropPairs idxPairs k newPos isFirst
      let hit := decide (findCrookedSplitIdx idxPairs' < u)
      ⌜args = [u, pairsPtr, ePtr, k, newPos, if isFirst then 1 else 0] ∧
        ret = if hit then 1 else 0⌝ *
      Assn.list pairsPtr (pairEnds (if hit then idxPairs' else idxPairs)) *
      Assn.list ePtr (insertionSort (pairEnds idxPairs'))

def trySingleCropCost (u : ℕ) : ℕ := findCrookedSplitCost u + 80

theorem trySingleCrop_meets {w : ℕ} {p : Program} {f findP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (trySingleCrop findP))
    (hfind : Meets w p findP ((findCrookedSplitSpec w).withCost fun x _ => findCrookedSplitCost x.1.length)) :
    Meets w p f ((trySingleCropSpec w).withCost fun x _ => trySingleCropCost x.1.length) := by
  sep_enter ⟨idxPairs, initE, k, newPos, isFirst⟩ with hu hElen hk hnewfit hpfit hpptr heptr
  wr_set u := idxPairs.length
  wr_set side : ℕ := if isFirst then 1 else 0
  have hside_le : side ≤ 1 := by dsimp only [side]; split_ifs <;> wr_omega
  have hpe_len : (pairEnds idxPairs).length = 2 * u := length_pairEnds idxPairs
  wr_set idxPairs' := singleCropPairs idxPairs k newPos isFirst
  have hlen' : idxPairs'.length = u := singleCropPairs_length idxPairs k newPos isFirst
  have hpe_set : (pairEnds idxPairs).set (k + k + side) newPos = pairEnds idxPairs' :=
    pairEnds_set_singleCrop idxPairs hk newPos isFirst
  have hpfit' : ∀ x ∈ pairEnds idxPairs', x < 2 ^ w := by
    rw [← hpe_set]; intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_set]; split_ifs
    · exact hnewfit
    · exact hpfit _ (List.getElem_mem (by simpa using ht))
  sep_step -- pos := k + k + side
  sep_step -- oldVal := mem[pairsPtr + pos]
  sep_step -- mem[pairsPtr + pos] := newPos
  sep_apply (show Assn.list pairsPtr ((pairEnds idxPairs).set (k + k + side) newPos) =
      Assn.list pairsPtr (pairEnds idxPairs') by rw [hpe_set])
  sep_step from (idxPairs', initE)
  sep_step -- if ans < u
  · -- Hit: `findCrookedSplitIdx idxPairs' < u`
    have hhit : findCrookedSplitIdx (singleCropPairs idxPairs k newPos isFirst) < idxPairs.length := hcond
    sep_step -- return 1
    all_goals first
      | (simp [hhit, idxPairs']; done)
      | (unfold trySingleCropCost; rw [singleCropPairs_length]; dsimp only [u]; push_cast; wr_omega)
  · -- Miss: restore `oldVal`
    have hmiss : ¬ findCrookedSplitIdx (singleCropPairs idxPairs k newPos isFirst) < idxPairs.length := by
      change ¬ findCrookedSplitIdx idxPairs' < u; wr_omega
    have hpe'_len : (pairEnds idxPairs').length = 2 * u := by rw [length_pairEnds, hlen']
    have hrest : (pairEnds idxPairs').set pos oldVal = pairEnds idxPairs := by
      rw [holdVal]; subst hpos; rw [← hpe_set]; exact list_set_restore (by wr_omega)
    sep_step -- mem[pairsPtr + pos] := oldVal
    sep_apply (congrArg (Assn.list pairsPtr) hrest)
    sep_step -- return 0
    unfold trySingleCropCost; rw [singleCropPairs_length]; dsimp only [u]; push_cast; wr_omega

/-- Scan `d = 0 .. u - 1` (`d ≠ k`) for a valid double-restriction discard `(k, d)` via
`findCrookedSplit`, keeping the winning update in `pairsPtr` and returning `d`. -/
wram_def doDoubleCrop (findP : ℕ) (u, pairsPtr, ePtr, k, x1, x2) {
  oldB := mem[pairsPtr + (k + k + 1)]
  mem[pairsPtr + (k + k + 1)] := x1
  found := u
  for d in 0 .. u {
    if found == u {
      if d == k {
        skip
      } else {
        oldD1 := mem[pairsPtr + (d + d)]
        oldD2 := mem[pairsPtr + (d + d + 1)]
        mem[pairsPtr + (d + d)] := x2
        mem[pairsPtr + (d + d + 1)] := oldB
        ans := findP(u, pairsPtr, ePtr)
        if ans < u {
          found := d
        } else {
          mem[pairsPtr + (d + d)] := oldD1
          mem[pairsPtr + (d + d + 1)] := oldD2
        }
      }
    } else {
      skip
    }
  }
  return found
}

def doDoubleCropSpec (w : ℕ) : Spec (List (ℕ × ℕ) × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (idxPairs, initE, k, x1, x2) args =>
    ⨆ (pairsPtr : ℕ) (ePtr : ℕ),
      let u := idxPairs.length
      ⌜args = [u, pairsPtr, ePtr, k, x1, x2] ∧ 2 ≤ u ∧ initE.length = 2 * u ∧
        k < u ∧ x1 < 2 ^ w ∧ x2 < 2 ^ w ∧
        (∀ x ∈ pairEnds idxPairs, x < 2 ^ w) ∧
        (∃ d < u, d ≠ k ∧ findCrookedSplitIdx (doubleCropPairs idxPairs k d x1 x2) < u) ∧
        pairsPtr + 2 * u < 2 ^ w ∧ ePtr + 2 * u < 2 ^ w⌝ *
      Assn.list pairsPtr (pairEnds idxPairs) * Assn.list ePtr initE
  post := fun (idxPairs, _, k, x1, x2) args ret =>
    ⨆ (pairsPtr : ℕ) (ePtr : ℕ) (outE : List ℕ),
      let u := idxPairs.length
      ⌜args = [u, pairsPtr, ePtr, k, x1, x2] ∧
        ret < u ∧ ret ≠ k ∧ outE.length = 2 * u ∧
        findCrookedSplitIdx (doubleCropPairs idxPairs k ret x1 x2) < u⌝ *
      Assn.list pairsPtr (pairEnds (doubleCropPairs idxPairs k ret x1 x2)) *
      Assn.list ePtr outE

def doDoubleCropCost (u : ℕ) : ℕ := u * (findCrookedSplitCost u + 120) + 120

theorem doDoubleCrop_meets {w : ℕ} {p : Program} {f findP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (doDoubleCrop findP))
    (hfind : Meets w p findP ((findCrookedSplitSpec w).withCost fun x _ => findCrookedSplitCost x.1.length)) :
    Meets w p f ((doDoubleCropSpec w).withCost fun x _ => doDoubleCropCost x.1.length) := by
  sep_enter ⟨idxPairs, initE, k, x1, x2⟩ with hu hElen hk hx1fit hx2fit hpfit hex hpptr heptr
  wr_set u := idxPairs.length
  have hpe_len : (pairEnds idxPairs).length = 2 * u := length_pairEnds idxPairs
  have holdB_eq : (pairEnds idxPairs)[k + k + 1]'(by wr_omega) = (idxPairs[k]'hk).2 :=
    (pairEnds_getElem_pair hk).2
  wr_set basePairs := idxPairs.set k ((idxPairs[k]'hk).1, x1)
  have hbase_len : basePairs.length = u := by simp [basePairs, u]
  have hbase_pe : (pairEnds idxPairs).set (k + k + 1) x1 = pairEnds basePairs :=
    pairEnds_set_snd idxPairs hk x1
  have hbase_fit : ∀ x ∈ pairEnds basePairs, x < 2 ^ w := by
    rw [← hbase_pe]; intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_set]; split_ifs
    · exact hx1fit
    · exact hpfit _ (List.getElem_mem (by simpa using ht))
  have holdB_fit : (idxPairs[k]'hk).2 < 2 ^ w :=
    hpfit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hk, Or.inr rfl⟩)
  sep_step -- oldB := mem[pairsPtr + (k + k + 1)]
  sep_step -- mem[pairsPtr + (k + k + 1)] := x1
  sep_apply (show Assn.list pairsPtr ((pairEnds idxPairs).set (k + k + 1) x1) =
      Assn.list pairsPtr (pairEnds basePairs) by rw [hbase_pe])
  sep_step -- found := u
  sep_for (fun d (st : List ℕ × ℕ × ℕ × ℕ) =>
    let fnd := firstDoubleUpTo idxPairs k x1 x2 d
    let curPairs := if fnd < u then doubleCropPairs idxPairs k fnd x1 x2 else basePairs
    ⟨[u, pairsPtr, ePtr, k, x1, x2, (idxPairs[k]'hk).2, fnd, d, st.2.1, st.2.2.1, st.2.2.2],
      d ≤ u ∧ st.1.length = 2 * u,
      (u - d) * (findCrookedSplitCost u + 110) + 35,
      [Assn.list pairsPtr (pairEnds curPairs), Assn.list ePtr st.1]⟩)
    with ⟨curE, oldD1_old, oldD2_old, ans_old⟩
  · have hf_le := firstDoubleUpTo_le idxPairs k x1 x2 d (by wr_omega)
    have hstep_mul : (u - d) * (findCrookedSplitCost u + 110) =
        (u - (d + 1)) * (findCrookedSplitCost u + 110) + (findCrookedSplitCost u + 110) := by
      have : u - d = (u - (d + 1)) + 1 := by wr_omega
      rw [this, Nat.succ_mul]
    sep_step -- if found == u
    · -- `found = u`, so `curPairs = basePairs`
      have hnotlt : ¬ firstDoubleUpTo idxPairs k x1 x2 d < u := by wr_omega
      sep_apply (show Assn.list pairsPtr (pairEnds (if firstDoubleUpTo idxPairs k x1 x2 d < u
            then doubleCropPairs idxPairs k (firstDoubleUpTo idxPairs k x1 x2 d) x1 x2 else basePairs)) =
          Assn.list pairsPtr (pairEnds basePairs) by simp [hnotlt])
      sep_step -- if d == k
      · have hf_next : firstDoubleUpTo idxPairs k x1 x2 (d + 1) = u := by
          unfold firstDoubleUpTo
          rw [hcond]; simp [hcond_1, u]
        sep_step -- skip
        simp [hf_next]
      · -- `d ≠ k`: try double restriction at `d`!
        have hbpe_len : (pairEnds basePairs).length = 2 * u := by rw [length_pairEnds, hbase_len]
        have hdc_eq : ((pairEnds basePairs).set (d + d) x2).set (d + d + 1) (idxPairs[k]'hk).2 =
            pairEnds (doubleCropPairs idxPairs k d x1 x2) := by
          rw [pairEnds_set_pair basePairs (by wr_omega) x2 (idxPairs[k]'hk).2]
          unfold doubleCropPairs
          rw [List.getD_eq_getElem idxPairs (0, 0) hk]
        have hdc_len : (doubleCropPairs idxPairs k d x1 x2).length = u := by
          rw [doubleCropPairs_length]
        have hdc_fit : ∀ x ∈ pairEnds (doubleCropPairs idxPairs k d x1 x2), x < 2 ^ w := by
          rw [← hdc_eq]; intro x hx
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
          simp only [List.getElem_set]; split_ifs
          · exact holdB_fit
          · exact hx2fit
          · exact hbase_fit _ (List.getElem_mem (by simpa using ht))
        sep_step -- oldD1
        sep_step -- oldD2
        sep_step -- mem[pairsPtr + (d + d)] := x2
        sep_step -- mem[pairsPtr + (d + d + 1)] := oldB
        sep_apply (show Assn.list pairsPtr (((pairEnds basePairs).set (d + d) x2).set (d + d + 1) (idxPairs[k]'hk).2) =
            Assn.list pairsPtr (pairEnds (doubleCropPairs idxPairs k d x1 x2)) by rw [hdc_eq])
        sep_step from (doubleCropPairs idxPairs k d x1 x2, curE)
        have hE'_len : (insertionSort (pairEnds (doubleCropPairs idxPairs k d x1 x2))).length = 2 * u := by
          rw [(insertionSort_perm _).length_eq, length_pairEnds, hdc_len]
        sep_step -- if ans < u
        · -- Hit! `found := d`
          have hok : findCrookedSplitIdx (doubleCropPairs idxPairs k d x1 x2) < u := by rwa [← hans]
          have hf_next : firstDoubleUpTo idxPairs k x1 x2 (d + 1) = d := by
            simp only [firstDoubleUpTo, hcond, ↓reduceIte, hcond_1, ne_eq, not_false_eq_true,
              hok, and_self, u]
          sep_step -- found := d
          all_goals first
            | (simp [hf_next, hhi]; done)
            | (rw [hdc_len]; push_cast; wr_linarith)
        · -- Miss! restore `oldD1`, `oldD2`
          have hmiss : ¬ findCrookedSplitIdx (doubleCropPairs idxPairs k d x1 x2) < u := by rw [← hans]; wr_omega
          have hf_next : firstDoubleUpTo idxPairs k x1 x2 (d + 1) = u := by
            simp only [firstDoubleUpTo, hcond, ↓reduceIte, hcond_1, ne_eq, not_false_eq_true,
              hmiss, and_false, u]
          have hdpe_len : (pairEnds (doubleCropPairs idxPairs k d x1 x2)).length = 2 * u := by
            rw [length_pairEnds, hdc_len]
          have hrest : ((pairEnds (doubleCropPairs idxPairs k d x1 x2)).set (d + d) oldD1).set (d + d + 1) oldD2 =
              pairEnds basePairs := by
            rw [holdD1, holdD2]
            apply List.ext_getElem (by simp [hdpe_len, hbpe_len])
            intro t ht _
            have htd : t < (pairEnds basePairs).length := by simp [hdpe_len] at ht; wr_omega
            simp only [List.getElem_set]
            split_ifs with h1 h2
            · subst h1; rfl
            · subst h2; rfl
            · have hget_dc : (pairEnds (doubleCropPairs idxPairs k d x1 x2))[t]'(by wr_omega) =
                  (((pairEnds basePairs).set (d + d) x2).set (d + d + 1) (idxPairs[k]'hk).2)[t]'(by simp [htd]) := by
                congr 1; exact hdc_eq.symm
              rw [hget_dc, List.getElem_set_ne h1, List.getElem_set_ne h2]
          sep_step -- mem[pairsPtr + (d + d)] := oldD1
          sep_step -- mem[pairsPtr + (d + d + 1)] := oldD2
          all_goals first
            | (simp [hf_next, hrest]; done)
            | (rw [hdc_len]; push_cast; wr_linarith)
    · -- Already found (`found < u`)
      have hf_next : firstDoubleUpTo idxPairs k x1 x2 (d + 1) = firstDoubleUpTo idxPairs k x1 x2 d := by
        simp [firstDoubleUpTo, hcond, u]
      sep_step -- skip
  · -- Loop exit (`d = u`)
    have hspec := firstDoubleUpTo_spec idxPairs k x1 x2 u le_rfl
    have hlt_u : firstDoubleUpTo idxPairs k x1 x2 u < u ∧
        firstDoubleUpTo idxPairs k x1 x2 u ≠ k ∧
        findCrookedSplitIdx (doubleCropPairs idxPairs k (firstDoubleUpTo idxPairs k x1 x2 u) x1 x2) < u := by
      rcases hspec with ⟨h1, h2, h3⟩ | ⟨_, hnone⟩
      · exact ⟨h1, h2, h3⟩
      · obtain ⟨d0, hd0, hdk0, hok0⟩ := hex
        have := hnone d0 hd0 hdk0; wr_omega
    sep_apply (show Assn.list pairsPtr (pairEnds (if firstDoubleUpTo idxPairs k x1 x2 u < u
          then doubleCropPairs idxPairs k (firstDoubleUpTo idxPairs k x1 x2 u) x1 x2 else basePairs)) =
        Assn.list pairsPtr (pairEnds (doubleCropPairs idxPairs k (firstDoubleUpTo idxPairs k x1 x2 u) x1 x2)) by
      simp [hlt_u.1])
    sep_step -- return found
  -- Loop entry (remaining goals)
  all_goals first
    | (simp [firstDoubleUpTo, u]; done)
    | (unfold doDoubleCropCost; simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]; push_cast; wr_nlinarith)

/-! ## Section 3: `findActiveSlice`, `cropCapStep`, and `cropCapsLoop` -/

/-- Scan `slicesPtr[0 .. 2*u - 1]` for an active slice `k < u` with `lo ≤ g < hi`, returning `k`
or `u` if none. -/
wram_def findActiveSlice (u, slicesPtr, g) {
  found := u
  for k in 0 .. u {
    if found == u {
      lo := mem[slicesPtr + (k + k)]
      hi := mem[slicesPtr + (k + k + 1)]
      if g < lo {
        skip
      } else {
        if g < hi {
          found := k
        } else {
          skip
        }
      }
    } else {
      skip
    }
  }
  return found
}

def findActiveSliceSpec (w : ℕ) : Spec (List (ℕ × ℕ) × ℕ) where
  pre := fun (slices, g) args =>
    ⨆ slicesPtr : ℕ,
      let u := slices.length
      ⌜args = [u, slicesPtr, g] ∧ g < 2 ^ w ∧
        (∀ x ∈ pairEnds slices, x < 2 ^ w) ∧
        slicesPtr + 2 * u < 2 ^ w⌝ *
      Assn.list slicesPtr (pairEnds slices)
  post := fun (slices, g) args ret =>
    ⨆ slicesPtr : ℕ,
      ⌜args = [slices.length, slicesPtr, g] ∧ ret = firstActiveSliceUpTo slices g slices.length⌝ *
      Assn.list slicesPtr (pairEnds slices)

def findActiveSliceCost (u : ℕ) : ℕ := 70 * u + 50

theorem findActiveSlice_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some findActiveSlice) :
    Meets w p f ((findActiveSliceSpec w).withCost fun x _ => findActiveSliceCost x.1.length) := by
  sep_enter ⟨slices, g⟩ with hgfit hslfit hslptr
  wr_set u := slices.length
  have hpe_len : (pairEnds slices).length = 2 * u := length_pairEnds slices
  sep_step -- found := u
  sep_for (fun k (st : ℕ × ℕ) =>
    ⟨[u, slicesPtr, g, firstActiveSliceUpTo slices g k, k, st.1, st.2],
      k ≤ u,
      60 * (u - k) + 25,
      [Assn.list slicesPtr (pairEnds slices)]⟩)
    with ⟨lo_old, hi_old⟩
  · have hf_le := firstActiveSliceUpTo_le slices g k (by wr_omega)
    have hget := pairEnds_getElem_pair (ps := slices) hhi
    sep_step -- if found == u
    · sep_step -- lo
      sep_step -- hi
      have hlo_eq : lo = (slices[k]'hhi).1 := hlo_1.trans hget.1
      have hhi_eq : hi = (slices[k]'hhi).2 := hhi_1.trans hget.2
      sep_step -- if g < lo
      · sep_step -- skip
        have hnot : ¬ ((slices[k]'hhi).1 ≤ g ∧ g < (slices[k]'hhi).2) := by rw [hlo_eq] at hcond_1; wr_omega
        simp only [firstActiveSliceUpTo, hcond, ↓reduceIte, u]
        rw [List.getD_eq_getElem slices (0, 0) hhi]; simp [hnot]
      · sep_step -- if g < hi
        · sep_step -- found := k
          have hhit : (slices[k]'hhi).1 ≤ g ∧ g < (slices[k]'hhi).2 := by
            rw [hlo_eq] at hcond_1; rw [hhi_eq] at hcond_2; wr_omega
          simp only [firstActiveSliceUpTo, hcond, ↓reduceIte, u]
          rw [List.getD_eq_getElem slices (0, 0) hhi]; simp [hhit]
        · sep_step -- skip
          have hnot : ¬ ((slices[k]'hhi).1 ≤ g ∧ g < (slices[k]'hhi).2) := by rw [hhi_eq] at hcond_2; wr_omega
          simp only [firstActiveSliceUpTo, hcond, ↓reduceIte, u]
          rw [List.getD_eq_getElem slices (0, 0) hhi]; simp [hnot]
    · sep_step -- skip
      simp [firstActiveSliceUpTo, hcond, u]
  · sep_run
  · unfold findActiveSliceCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-- Eliminate active cap `g` (at `capPos = min(startPos, endPos)`) from `slicesPtr`/`pairsPtr`,
advancing `SliceInv ... capPos` to `SliceInv ... (capPos + 1)` in `O(u^3)` time. -/
wram_def cropCapStep (findSliceP singleP doubleP : ℕ) (u, segsPtr, slicesPtr, pairsPtr, ePtr, g) {
  k := findSliceP(u, slicesPtr, g)
  if k < u {
    lo := mem[slicesPtr + (k + k)]
    hi := mem[slicesPtr + (k + k + 1)]
    x := mem[segsPtr + 6 * g]
    y := mem[segsPtr + 6 * g + 1]
    ok1 := singleP(u, pairsPtr, ePtr, k, x, 1)
    if ok1 == 1 {
      mem[slicesPtr + (k + k + 1)] := g
      return 0
    } else {
      ok2 := singleP(u, pairsPtr, ePtr, k, y, 0)
      if ok2 == 1 {
        mem[slicesPtr + (k + k)] := g + 1
        return 0
      } else {
        d := doubleP(u, pairsPtr, ePtr, k, x, y)
        mem[slicesPtr + (k + k + 1)] := g
        mem[slicesPtr + (d + d)] := g + 1
        mem[slicesPtr + (d + d + 1)] := hi
        return 0
      }
    }
  } else {
    return 0
  }
}

/-- Bundled input for `cropCapStepSpec`. -/
structure CropCapInput where
  S : Society
  u : ℕ
  Ps : List Path
  F : TrimmedSegFamily S u Ps
  segs : List PathSeg
  chainBase : Fin u → ℕ
  slices : List (ℕ × ℕ)
  initE : List ℕ
  capPos : ℕ
  g : ℕ

def cropCapStepSpec (w : ℕ) : Spec CropCapInput where
  pre := fun inp args =>
    ⨆ (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ),
      ⌜args = [inp.u, segsPtr, slicesPtr, pairsPtr, ePtr, inp.g] ∧
        inp.S.IsValid ∧ 4 ≤ inp.u ∧ inp.initE.length = 2 * inp.u ∧
        inp.g < inp.segs.length ∧
        (∀ p : Fin inp.u, inp.chainBase p + (inp.F.chains p).length ≤ inp.segs.length) ∧
        (∀ p : Fin inp.u, ∀ j (hj : j < (inp.F.chains p).length),
          inp.segs.getD (inp.chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (inp.F.chains p)[j]'hj) ∧
        (∀ p₁ p₂ : Fin inp.u, p₁ < p₂ → inp.chainBase p₁ + (inp.F.chains p₁).length ≤ inp.chainBase p₂) ∧
        (inp.segs.getD inp.g ⟨0, 0, 0, 0, 0, false⟩).isCap = true ∧
        min (inp.segs.getD inp.g ⟨0, 0, 0, 0, 0, false⟩).startPos
          (inp.segs.getD inp.g ⟨0, 0, 0, 0, 0, false⟩).endPos = inp.capPos ∧
        (∀ g' < inp.segs.length, (inp.segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).isCap = true →
          min (inp.segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).startPos
            (inp.segs.getD g' ⟨0, 0, 0, 0, 0, false⟩).endPos = inp.capPos → g' = inp.g) ∧
        SliceInv inp.S inp.u inp.Ps inp.F inp.segs inp.chainBase inp.slices inp.capPos ∧
        inp.segs.length < 2 ^ w ∧ inp.S.sites.length < 2 ^ w ∧
        segsPtr + 6 * inp.segs.length < 2 ^ w ∧
        slicesPtr + 2 * inp.u < 2 ^ w ∧
        pairsPtr + 2 * inp.u < 2 ^ w ∧
        ePtr + 2 * inp.u < 2 ^ w⌝ *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds inp.slices) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs inp.slices)) *
      Assn.list ePtr inp.initE
  post := fun inp args ret =>
    ⨆ (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ)
      (slices' : List (ℕ × ℕ)) (outE : List ℕ),
      ⌜args = [inp.u, segsPtr, slicesPtr, pairsPtr, ePtr, inp.g] ∧ ret = 0 ∧
        outE.length = 2 * inp.u ∧
        SliceInv inp.S inp.u inp.Ps inp.F inp.segs inp.chainBase slices' (inp.capPos + 1)⌝ *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds slices') *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs slices')) *
      Assn.list ePtr outE

def cropCapStepCost (u : ℕ) : ℕ :=
  findActiveSliceCost u + 2 * trySingleCropCost u + doDoubleCropCost u + 160

theorem cropCapStep_meets {w : ℕ} {p : Program} {f findSliceP singleP doubleP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (cropCapStep findSliceP singleP doubleP))
    (hfindSl : Meets w p findSliceP ((findActiveSliceSpec w).withCost fun x _ => findActiveSliceCost x.1.length))
    (hsingle : Meets w p singleP ((trySingleCropSpec w).withCost fun x _ => trySingleCropCost x.1.length))
    (hdouble : Meets w p doubleP ((doDoubleCropSpec w).withCost fun x _ => doDoubleCropCost x.1.length)) :
    Meets w p f ((cropCapStepSpec w).withCost fun inp _ => cropCapStepCost inp.u) := by
  sep_enter inp with hS hu hElen hg_lt hbase_le hbase_get hbase_ord hg_cap hg_min hg_uniq hinv
    hsegsfit hnfit hsegptr hslptr hprptr heptr
  wr_set S := inp.S; wr_set u := inp.u; wr_set Ps := inp.Ps; wr_set F := inp.F; wr_set segs := inp.segs
  wr_set chainBase := inp.chainBase; wr_set slices := inp.slices; wr_set capPos := inp.capPos; wr_set g := inp.g
  have hlen : slices.length = u := hinv.1
  have hsl_fit : ∀ x ∈ pairEnds slices, x < 2 ^ w := by
    intro x hx
    obtain ⟨sl, hsl, rfl | rfl⟩ := mem_pairEnds_iff.mp hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hsl
      obtain ⟨p', _, h1, h2, _, _⟩ := hinv.2.1 i (by wr_omega)
      have := hbase_le p'; wr_omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hsl
      obtain ⟨p', _, _, h2, _, _⟩ := hinv.2.1 i (by wr_omega)
      have := hbase_le p'; wr_omega
  have hpr_fit : ∀ x ∈ pairEnds (sliceIdxPairs segs slices), x < 2 ^ w :=
    fun x hx => lt_trans (hinv.2.2.2.2.1 x hx) hnfit
  sep_step from (slices, g)
  subst hk
  wr_set k := firstActiveSliceUpTo slices g slices.length
  have hspec := firstActiveSliceUpTo_spec slices g slices.length le_rfl
  sep_step -- if k < u
  · -- Active slice `k < u` contains `g`!
    have hk_lt : k < u := hcond
    have hk_hit : (slices[k]'(by wr_omega)).1 ≤ g ∧ g < (slices[k]'(by wr_omega)).2 := by
      rcases hspec with ⟨_, h1, h2⟩ | ⟨heq, _⟩
      · rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at h1 h2; exact ⟨h1, h2⟩
      · wr_omega
    have hmoves := capStep_active_moves hS hu F hbase_get hbase_ord hinv hk_lt hk_hit.1 hk_hit.2 hg_cap hg_min
    wr_set lo := (slices[k]'(by wr_omega)).1
    wr_set hi := (slices[k]'(by wr_omega)).2
    wr_set x := (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
    wr_set y := (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).endPos
    wr_set idxPairs := sliceIdxPairs segs slices
    have hidx_len : idxPairs.length = u := by simp [idxPairs, sliceIdxPairs, hlen]
    have hflat_len : (flatSegRecs Ps segs).length = 6 * segs.length := flatSegRecs_length Ps segs
    have hpe_sl_len : (pairEnds slices).length = 2 * u := by rw [length_pairEnds, hlen]
    have hget_sl := pairEnds_getElem_pair (ps := slices) (k := k) (by wr_omega)
    have hget_x : (flatSegRecs Ps segs)[6 * g]'(by wr_omega) = x := by
      have h := flatSegRecs_getElem (Ps := Ps) (segs := segs) (g := g) (r := 0) hg_lt (by wr_omega)
      simp only [Nat.add_zero, segRecWords, List.getElem_cons_zero] at h
      rw [h, ← List.getD_eq_getElem _ _ hg_lt]
    have hget_y : (flatSegRecs Ps segs)[6 * g + 1]'(by wr_omega) = y := by
      have h := flatSegRecs_getElem (Ps := Ps) (segs := segs) (g := g) (r := 1) hg_lt (by wr_omega)
      simp only [segRecWords, List.getElem_cons_succ, List.getElem_cons_zero] at h
      rw [h, ← List.getD_eq_getElem _ _ hg_lt]
    have hx_lt_w : x < 2 ^ w := lt_trans hmoves.2.2.1 hnfit
    have hy_lt_w : y < 2 ^ w := lt_trans hmoves.2.2.2.1 hnfit
    sep_step -- lo
    sep_step -- hi
    sep_step -- x
    sep_step -- y
    have hlo_eq : lo_1 = lo := hlo_1.trans hget_sl.1
    have hhi_eq : hi_1 = hi := hhi_1.trans hget_sl.2
    have hx_eq : x_1 = x := hx_1.trans hget_x
    have hy_eq : y_1 = y := hy_1.trans hget_y
    subst hlo_eq; subst hhi_eq; subst hx_eq; subst hy_eq
    sep_step from (idxPairs, inp.initE, k, x, true)
    wr_set cfPairs := singleCropPairs idxPairs k x true
    have hcf_len : cfPairs.length = u := by rw [singleCropPairs_length, hidx_len]
    have hE1_len : (insertionSort (pairEnds cfPairs)).length = 2 * u := by
      rw [(insertionSort_perm _).length_eq, length_pairEnds, hcf_len]
    sep_step -- if ok1 == 1
    · -- Branch 1: `cropFirst` hit!
      have hhit1 : findCrookedSplitIdx cfPairs < u := by
        rw [hok1] at hcond_1; by_contra h; simp [cfPairs, hidx_len, h] at hcond_1
      have ⟨hsp1, hinv1⟩ := hmoves.2.2.2.2.2.2.2.1 hhit1
      have hpr1_eq : (if decide (findCrookedSplitIdx cfPairs < idxPairs.length) then cfPairs else idxPairs) =
          sliceIdxPairs segs (slices.set k (lo, g)) := by
        simp only [hidx_len, hhit1, decide_true, ↓reduceIte]; exact hsp1.symm
      sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr1_eq)
      sep_step -- mem[slicesPtr + (k + k + 1)] := g
      sep_apply (congrArg (Assn.list slicesPtr) (pairEnds_set_snd_pair slices (by wr_omega) g))
      sep_step -- return 0
      all_goals first
        | exact hinv1
        | (unfold cropCapStepCost; rw [hlen, hidx_len]; push_cast; wr_omega)
    · -- Branch 1 missed (`pairsPtr` still holds `pairEnds idxPairs`)
      have hmiss1 : ¬ findCrookedSplitIdx cfPairs < u := by
        rw [hok1] at hcond_1; intro h; simp [cfPairs, hidx_len, h] at hcond_1
      have hpr_back : (if decide (findCrookedSplitIdx cfPairs < idxPairs.length) then cfPairs else idxPairs) =
          idxPairs := by simp only [hidx_len, hmiss1, decide_false, Bool.false_eq_true, ↓reduceIte]
      sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_back)
      sep_step from (idxPairs, insertionSort (pairEnds cfPairs), k, y, false)
      wr_set csPairs := singleCropPairs idxPairs k y false
      have hcs_len : csPairs.length = u := by rw [singleCropPairs_length, hidx_len]
      have hE2_len : (insertionSort (pairEnds csPairs)).length = 2 * u := by
        rw [(insertionSort_perm _).length_eq, length_pairEnds, hcs_len]
      sep_step -- if ok2 == 1
      · -- Branch 2: `cropSecond` hit!
        have hhit2 : findCrookedSplitIdx csPairs < u := by
          rw [hok2] at hcond_2; by_contra h; simp [csPairs, hidx_len, h] at hcond_2
        have ⟨hsp2, hinv2⟩ := hmoves.2.2.2.2.2.2.2.2.1 hhit2
        have hpr2_eq : (if decide (findCrookedSplitIdx csPairs < idxPairs.length) then csPairs else idxPairs) =
            sliceIdxPairs segs (slices.set k (g + 1, hi)) := by
          simp only [hidx_len, hhit2, decide_true, ↓reduceIte]; exact hsp2.symm
        sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr2_eq)
        sep_step -- mem[slicesPtr + (k + k)] := g + 1
        sep_apply (congrArg (Assn.list slicesPtr) (pairEnds_set_fst_pair slices (by wr_omega) (g + 1)))
        sep_step -- return 0
        all_goals first
          | exact hinv2
          | (unfold cropCapStepCost; rw [hlen, hidx_len]; push_cast; wr_omega)
      · -- Branch 3: both single restrictions missed, so `doDoubleCrop` MUST hit!
        have hmiss2 : ¬ findCrookedSplitIdx csPairs < u := by
          rw [hok2] at hcond_2; intro h; simp [csPairs, hidx_len, h] at hcond_2
        have hpr_back2 : (if decide (findCrookedSplitIdx csPairs < idxPairs.length) then csPairs else idxPairs) =
            idxPairs := by simp only [hidx_len, hmiss2, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hex_dc : ∃ d < idxPairs.length, d ≠ k ∧
            findCrookedSplitIdx (doubleCropPairs idxPairs k d x y) < idxPairs.length := by
          rw [hidx_len]
          rcases hmoves.2.2.2.2.2.2.2.2.2.2 with h1 | h2 | h3
          · exact absurd h1 hmiss1
          · exact absurd h2 hmiss2
          · exact h3
        sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_back2)
        sep_step from (idxPairs, insertionSort (pairEnds csPairs), k, x, y)
        have hd_u : d < u := by wr_omega
        have hd_ok : findCrookedSplitIdx (doubleCropPairs idxPairs k d x y) < u := by
          rwa [← hidx_len]
        have ⟨hsp3, hinv3⟩ := hmoves.2.2.2.2.2.2.2.2.2.1 d hd_u ‹d ≠ k› hd_ok
        sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hsp3.symm)
        sep_step -- mem[slicesPtr + (k + k + 1)] := g
        sep_apply (congrArg (Assn.list slicesPtr) (pairEnds_set_snd_pair slices (by wr_omega) g))
        have hsl_mid_len : (pairEnds (slices.set k ((slices[k]'(by wr_omega)).1, g))).length = 2 * u := by
          rw [length_pairEnds, List.length_set, hlen]
        sep_step -- mem[slicesPtr + (d + d)] := g + 1
        sep_step -- mem[slicesPtr + (d + d + 1)] := hi
        sep_apply (congrArg (Assn.list slicesPtr)
          (pairEnds_set_pair (slices.set k ((slices[k]'(by wr_omega)).1, g)) (by simp [hlen]; exact hd_u) (g + 1) hi))
        sep_step -- return 0
        all_goals first
          | exact hinv3
          | (unfold cropCapStepCost; rw [hlen, hidx_len]; push_cast; wr_omega)
  · -- No active slice contains `g`!
    have hnone_g : ∀ k' (hk' : k' < u), ¬ ((slices[k']'(by wr_omega)).1 ≤ g ∧ g < (slices[k']'(by wr_omega)).2) := by
      rcases hspec with ⟨hlt, _, _⟩ | ⟨_, hnone⟩
      · wr_omega
      · intro k' hk'; exact hnone k' (by wr_omega)
    have hinv_next : SliceInv S u Ps F segs chainBase slices (capPos + 1) := by
      apply capStep_inactive_inv hinv
      intro k' hk' g' hg1 hg2 hc' hm'
      have hg'_lt : g' < segs.length := by
        obtain ⟨p', _, _, hp'hi, _, _⟩ := hinv.2.1 k' hk'
        have := hbase_le p'; wr_omega
      have heq := hg_uniq g' hg'_lt hc' hm'
      subst heq; exact hnone_g k' hk' ⟨hg1, hg2⟩
    sep_step -- return 0
    unfold cropCapStepCost; rw [hlen]; push_cast; wr_omega

/-- Sweep `pos = 0 .. n - 1` using `capAtPtr`, calling `cropCapStep` only when `capAt[pos] < totalSegs`,
establishing `VisitInv` at exit in `O(n + totalSegs * u^3)` time. -/
wram_def cropCapsLoop (stepP : ℕ)
    (u, n, totalSegs, segsPtr, slicesPtr, pairsPtr, ePtr, capAtPtr) {
  for pos in 0 .. n {
    g := mem[capAtPtr + pos]
    if g < totalSegs {
      t := stepP(u, segsPtr, slicesPtr, pairsPtr, ePtr, g)
    } else {
      skip
    }
  }
  return 0
}

structure CropCapsLoopInput where
  S : Society
  u : ℕ
  Ps : List Path
  F : TrimmedSegFamily S u Ps
  segs : List PathSeg
  chainBase : Fin u → ℕ
  slices : List (ℕ × ℕ)
  initE : List ℕ
  maxSegs : ℕ

def cropCapsLoopSpec (w : ℕ) : Spec CropCapsLoopInput where
  pre := fun inp args =>
    ⨆ (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ) (capAtPtr : ℕ),
      let capAt := applyCapAt (List.replicate inp.S.sites.length inp.maxSegs) 0 inp.segs
      ⌜args = [inp.u, inp.S.sites.length, inp.segs.length, segsPtr, slicesPtr, pairsPtr, ePtr, capAtPtr] ∧
        inp.S.IsValid ∧ 4 ≤ inp.u ∧ inp.initE.length = 2 * inp.u ∧
        inp.segs.length ≤ inp.maxSegs ∧
        (∀ p : Fin inp.u, inp.chainBase p + (inp.F.chains p).length ≤ inp.segs.length) ∧
        (∀ p : Fin inp.u, ∀ j (hj : j < (inp.F.chains p).length),
          inp.segs.getD (inp.chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (inp.F.chains p)[j]'hj) ∧
        (∀ p₁ p₂ : Fin inp.u, p₁ < p₂ → inp.chainBase p₁ + (inp.F.chains p₁).length ≤ inp.chainBase p₂) ∧
        (∀ g < inp.segs.length, ∃ p : Fin inp.u, ∃ j, j < (inp.F.chains p).length ∧ g = inp.chainBase p + j) ∧
        SliceInv inp.S inp.u inp.Ps inp.F inp.segs inp.chainBase inp.slices 0 ∧
        inp.maxSegs < 2 ^ w ∧ inp.S.sites.length < 2 ^ w ∧
        segsPtr + 6 * inp.segs.length < 2 ^ w ∧
        slicesPtr + 2 * inp.u < 2 ^ w ∧
        pairsPtr + 2 * inp.u < 2 ^ w ∧
        ePtr + 2 * inp.u < 2 ^ w ∧
        capAtPtr + inp.S.sites.length < 2 ^ w⌝ *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds inp.slices) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs inp.slices)) *
      Assn.list ePtr inp.initE *
      Assn.list capAtPtr capAt
  post := fun inp args ret =>
    ⨆ (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ) (capAtPtr : ℕ)
      (slices' : List (ℕ × ℕ)) (outE : List ℕ),
      let capAt := applyCapAt (List.replicate inp.S.sites.length inp.maxSegs) 0 inp.segs
      ⌜args = [inp.u, inp.S.sites.length, inp.segs.length, segsPtr, slicesPtr, pairsPtr, ePtr, capAtPtr] ∧
        ret = 0 ∧ outE.length = 2 * inp.u ∧
        VisitInv inp.S inp.u inp.Ps inp.F inp.segs inp.chainBase slices'⌝ *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds slices') *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs slices')) *
      Assn.list ePtr outE *
      Assn.list capAtPtr capAt

def cropCapsLoopCost (n totalSegs u : ℕ) : ℕ :=
  55 * n + totalSegs * (cropCapStepCost u + 55) + 90

theorem cropCapsLoop_meets {w : ℕ} {p : Program} {f stepP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (cropCapsLoop stepP))
    (hstep : Meets w p stepP ((cropCapStepSpec w).withCost fun inp _ => cropCapStepCost inp.u)) :
    Meets w p f ((cropCapsLoopSpec w).withCost fun inp _ =>
      cropCapsLoopCost inp.S.sites.length inp.segs.length inp.u) := by
  sep_enter inp with hS hu hElen hmax hbase_le hbase_get hbase_ord hbase_cov hinit
    hmaxfit hnfit hsegptr hslptr hprptr heptr hcapptr
  wr_set S := inp.S; wr_set u := inp.u; wr_set Ps := inp.Ps; wr_set F := inp.F; wr_set segs := inp.segs
  wr_set chainBase := inp.chainBase
  wr_set capAt := applyCapAt (List.replicate S.sites.length inp.maxSegs) 0 segs
  have hcap_len : capAt.length = S.sites.length := by rw [applyCapAt_length, List.length_replicate]
  sep_for (fun pos (st : List (ℕ × ℕ) × List ℕ × ℕ × ℕ) =>
    ⟨[u, S.sites.length, segs.length, segsPtr, slicesPtr, pairsPtr, ePtr, capAtPtr,
      pos, st.2.2.1, st.2.2.2],
      pos ≤ S.sites.length ∧ st.2.1.length = 2 * u ∧
        SliceInv S u Ps F segs chainBase st.1 pos,
      45 * (S.sites.length - pos) + countActiveCapsFrom capAt segs.length pos * (cropCapStepCost u + 45) + 30,
      [Assn.list segsPtr (flatSegRecs Ps segs),
       Assn.list slicesPtr (pairEnds st.1),
       Assn.list pairsPtr (pairEnds (sliceIdxPairs segs st.1)),
       Assn.list ePtr st.2.1,
       Assn.list capAtPtr capAt]⟩)
    with ⟨curSlices, curE, g_old, t_old⟩
  · have hstep_cnt := countActiveCapsFrom_step (capAt := capAt) (totalSegs := segs.length)
      (pos := pos) (by wr_omega)
    have hcu := capAt_unique_cap hbase_le hbase_get hbase_cov hmax hhi
    sep_step -- g := mem[capAtPtr + pos]
    sep_step -- if g < totalSegs
    · -- Active cap entry `g < segs.length`!
      have ⟨hg_cap, hg_min, hg_uniq⟩ := hcu.1 hcond
      sep_step from (⟨S, u, Ps, F, segs, chainBase, curSlices, curE, pos, capAt[pos]'(by wr_omega)⟩ : CropCapInput)
      simp only [hcond, ↓reduceIte] at hstep_cnt; rw [hstep_cnt]; push_cast; wr_linarith
    · -- Inactive entry `segs.length ≤ g`!
      have hnone := hcu.2 hcond
      have hinv_next : SliceInv S u Ps F segs chainBase curSlices (pos + 1) := by
        apply capStep_inactive_inv hinv_2
        intro k' hk' g' hg1 hg2 hc'
        have hg'_lt : g' < segs.length := by
          obtain ⟨p', _, _, hp'hi, _, _⟩ := hinv_2.2.1 k' hk'
          have := hbase_le p'; wr_omega
        exact hnone g' hg'_lt hc'
      sep_step -- skip
      have hnot : ¬ capAt[pos]'(by wr_omega) < segs.length := by wr_omega
      simp only [hnot, ↓reduceIte, Nat.zero_add] at hstep_cnt
      rw [hstep_cnt]; push_cast; wr_omega
  · -- Loop exit (`pos = S.sites.length`)
    have hvis := visitInv_of_sliceInv_end hbase_get hinv_2
    sep_step -- return 0
  · -- Loop entry (`pos = 0`)
    have hcnt := countActiveCapsFrom_zero_le_applyCapAt S.sites.length inp.maxSegs segs.length hmax 0 segs
    unfold cropCapsLoopCost; simp only [Nat.sub_zero]; push_cast
    have hmul : (countActiveCapsFrom capAt segs.length 0 : ℤ) * (cropCapStepCost u + 45) ≤
        (segs.length : ℤ) * (cropCapStepCost u + 55) := by
      have : countActiveCapsFrom capAt segs.length 0 * (cropCapStepCost u + 45) ≤
          segs.length * (cropCapStepCost u + 55) :=
        Nat.mul_le_mul hcnt (by wr_omega)
      exact_mod_cast this
    wr_omega

/-! ## Section 4: `findTwoVisits`, `cropVisitStep`, and `cropVisitsLoop` -/

/-- Scan `slicesPtr[0 .. 2*u - 1]` for two distinct internal visits `(k1, g1)` and `(k2, g2)`
(`k1 < k2` or `k1 = k2 ∧ g1 < g2`), writing them to `out4Ptr[0..3]` and returning `1`, or
returning `0` if `totalVisits slices ≤ 1`. -/
wram_def findTwoVisits (u, slicesPtr, out4Ptr) {
  cnt := 0
  for k in 0 .. u {
    if cnt < 2 {
      lo := mem[slicesPtr + (k + k)]
      hi := mem[slicesPtr + (k + k + 1)]
      len := hi - lo
      if 1 < len {
        if cnt == 0 {
          mem[out4Ptr] := k
          mem[out4Ptr + 1] := lo + 1
          cnt := 1
          if 2 < len {
            mem[out4Ptr + 2] := k
            mem[out4Ptr + 3] := lo + 2
            cnt := 2
          } else {
            skip
          }
        } else {
          mem[out4Ptr + 2] := k
          mem[out4Ptr + 3] := lo + 1
          cnt := 2
        }
      } else {
        skip
      }
    } else {
      skip
    }
  }
  if cnt == 2 {
    return 1
  } else {
    return 0
  }
}

def findTwoVisitsSpec (w : ℕ) : Spec (List (ℕ × ℕ) × List ℕ) where
  pre := fun (slices, out4Init) args =>
    ⨆ (slicesPtr : ℕ) (out4Ptr : ℕ),
      let u := slices.length
      ⌜args = [u, slicesPtr, out4Ptr] ∧ out4Init.length = 4 ∧
        (∀ sl ∈ slices, sl.1 < sl.2) ∧
        (∀ x ∈ pairEnds slices, x < 2 ^ w) ∧
        u < 2 ^ w ∧ slicesPtr + 2 * u < 2 ^ w ∧ out4Ptr + 4 < 2 ^ w⌝ *
      Assn.list slicesPtr (pairEnds slices) * Assn.list out4Ptr out4Init
  post := fun (slices, _) args ret =>
    ⨆ (slicesPtr : ℕ) (out4Ptr : ℕ) (out4 : List ℕ),
      let u := slices.length
      ⌜args = [u, slicesPtr, out4Ptr] ∧ out4.length = 4 ∧
        ret = (if 2 ≤ totalVisits slices then 1 else 0) ∧
        (2 ≤ totalVisits slices →
          let k1 := out4.getD 0 0; let g1 := out4.getD 1 0
          let k2 := out4.getD 2 0; let g2 := out4.getD 3 0
          k1 < u ∧ k2 < u ∧
          (slices.getD k1 (0, 0)).1 < g1 ∧ g1 < (slices.getD k1 (0, 0)).2 ∧
          (slices.getD k2 (0, 0)).1 < g2 ∧ g2 < (slices.getD k2 (0, 0)).2 ∧
          (k1 < k2 ∨ (k1 = k2 ∧ g1 < g2)))⌝ *
      Assn.list slicesPtr (pairEnds slices) * Assn.list out4Ptr out4

def findTwoVisitsCost (u : ℕ) : ℕ := 120 * u + 80

theorem findTwoVisits_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some findTwoVisits) :
    Meets w p f ((findTwoVisitsSpec w).withCost fun x _ => findTwoVisitsCost x.1.length) := by
  sep_enter ⟨slices, out4Init⟩ with hout4len hne hslfit hufit hslptr hout4ptr
  wr_set u := slices.length
  have hpe_len : (pairEnds slices).length = 2 * u := length_pairEnds slices
  sep_step -- cnt := 0
  sep_for (fun k (st : List ℕ × ℕ × ℕ × ℕ) =>
    let cnt := min 2 (totalVisits (slices.take k))
    let k1 := st.1.getD 0 0; let g1 := st.1.getD 1 0
    let k2 := st.1.getD 2 0; let g2 := st.1.getD 3 0
    ⟨[u, slicesPtr, out4Ptr, cnt, k, st.2.1, st.2.2.1, st.2.2.2],
      k ≤ u ∧ st.1.length = 4 ∧
        (1 ≤ cnt → k1 < k ∧ (slices.getD k1 (0, 0)).1 < g1 ∧ g1 < (slices.getD k1 (0, 0)).2) ∧
        (cnt = 2 → k2 < k ∧ (slices.getD k2 (0, 0)).1 < g2 ∧ g2 < (slices.getD k2 (0, 0)).2 ∧
          (k1 < k2 ∨ (k1 = k2 ∧ g1 < g2))),
      100 * (u - k) + 35,
      [Assn.list slicesPtr (pairEnds slices), Assn.list out4Ptr st.1]⟩)
    with ⟨out4, lo_old, hi_old, len_old⟩
  · have htv_step : totalVisits (slices.take (k + 1)) =
        totalVisits (slices.take k) + ((slices[k]'hhi).2 - (slices[k]'hhi).1 - 1) := by
      unfold totalVisits
      rw [List.take_succ_eq_append_getElem hhi, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    have hget := pairEnds_getElem_pair (ps := slices) hhi
    have hlt_sl := hne (slices[k]'hhi) (List.getElem_mem hhi)
    have hhi_fit : (slices[k]'hhi).2 < 2 ^ w :=
      hslfit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hhi, Or.inr rfl⟩)
    sep_step -- if cnt < 2
    · sep_step -- lo
      sep_step -- hi
      sep_step -- len := hi - lo
      have hlo_eq : lo = (slices[k]'hhi).1 := hlo_1.trans hget.1
      have hhi_eq : hi = (slices[k]'hhi).2 := hhi_1.trans hget.2
      sep_step -- if 1 < len
      · have hgt1 : 1 < (slices[k]'hhi).2 - (slices[k]'hhi).1 := by rw [← hlo_eq, ← hhi_eq]; exact hcond_1
        sep_step -- if cnt == 0
        · -- `cnt = 0` and `len ≥ 2`
          sep_step -- mem[out4Ptr] := k
          sep_step -- mem[out4Ptr + 1] := lo + 1
          sep_step -- cnt := 1
          sep_step -- if 2 < len
          · -- `len ≥ 3`
            have hgt2 : 2 < (slices[k]'hhi).2 - (slices[k]'hhi).1 := by rw [← hlo_eq, ← hhi_eq]; exact hcond_3
            sep_step -- mem[out4Ptr + 2] := k
            sep_step -- mem[out4Ptr + 3] := lo + 2
            have hg0 : ((((out4.set 0 k).set 1 (lo + 1)).set 2 k).set 3 (lo + 2)).getD 0 0 = k := by
              rw [List.getD_eq_getElem _ _ (by simp [hinv_1])]; simp
            have hg1 : ((((out4.set 0 k).set 1 (lo + 1)).set 2 k).set 3 (lo + 2)).getD 1 0 = lo + 1 := by
              rw [List.getD_eq_getElem _ _ (by simp [hinv_1])]; simp
            have hg2 : ((((out4.set 0 k).set 1 (lo + 1)).set 2 k).set 3 (lo + 2)).getD 2 0 = k := by
              rw [List.getD_eq_getElem _ _ (by simp [hinv_1])]; simp
            have hg3 : ((((out4.set 0 k).set 1 (lo + 1)).set 2 k).set 3 (lo + 2)).getD 3 0 = lo + 2 := by
              rw [List.getD_eq_getElem _ _ (by simp [hinv_1])]; simp
            sep_step -- cnt := 2
            all_goals first
              | (simp only [htv_step]; wr_omega)
              | (simp [hinv_1]; done)
              | (intro _; rw [hg0, hg1, hg2, hg3, List.getD_eq_getElem slices (0, 0) hhi];
                 exact ⟨by wr_omega, by wr_omega, by wr_omega, Or.inr ⟨rfl, by wr_omega⟩⟩)
              | (intro _; rw [hg0, hg1, List.getD_eq_getElem slices (0, 0) hhi];
                 exact ⟨by wr_omega, by wr_omega, by wr_omega⟩)
          · -- `len = 2`
            have hle2 : (slices[k]'hhi).2 - (slices[k]'hhi).1 ≤ 2 := by rw [← hlo_eq, ← hhi_eq]; exact hcond_3
            have hg0 : ((out4.set 0 k).set 1 (lo + 1)).getD 0 0 = k := by
              rw [List.getD_eq_getElem _ _ (by simp [hinv_1])]; simp
            have hg1 : ((out4.set 0 k).set 1 (lo + 1)).getD 1 0 = lo + 1 := by
              rw [List.getD_eq_getElem _ _ (by simp [hinv_1])]; simp
            sep_step -- skip
            all_goals first
              | (simp only [htv_step]; wr_omega)
              | (simp [hinv_1]; done)
              | (intro _; rw [hg0, hg1, List.getD_eq_getElem slices (0, 0) hhi]; exact ⟨by wr_omega, by wr_omega, by wr_omega⟩)
        · -- `cnt = 1` and `len ≥ 2`
          have h1 := hinv_2 (by wr_omega)
          sep_step -- mem[out4Ptr + 2] := k
          sep_step -- mem[out4Ptr + 3] := lo + 1
          have hg0 : ((out4.set 2 k).set 3 (lo + 1)).getD 0 0 = out4.getD 0 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [hinv_1]), List.getD_eq_getElem out4 0 (by wr_omega)]; simp
          have hg1 : ((out4.set 2 k).set 3 (lo + 1)).getD 1 0 = out4.getD 1 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [hinv_1]), List.getD_eq_getElem out4 0 (by wr_omega)]; simp
          have hg2 : ((out4.set 2 k).set 3 (lo + 1)).getD 2 0 = k := by
            rw [List.getD_eq_getElem _ _ (by simp [hinv_1])]; simp
          have hg3 : ((out4.set 2 k).set 3 (lo + 1)).getD 3 0 = lo + 1 := by
            rw [List.getD_eq_getElem _ _ (by simp [hinv_1])]; simp
          sep_step -- cnt := 2
          all_goals first
            | (simp only [htv_step]; wr_omega)
            | (simp [hinv_1]; done)
            | (intro _; rw [hg0, hg2, hg3, List.getD_eq_getElem slices (0, 0) hhi];
               exact ⟨by wr_omega, by wr_omega, by wr_omega, Or.inl h1.1⟩)
            | (intro _; rw [hg0, hg1]; exact ⟨by wr_omega, h1.2.1, h1.2.2⟩)
      · -- `len ≤ 1`
        have hle1 : (slices[k]'hhi).2 - (slices[k]'hhi).1 ≤ 1 := by rw [← hlo_eq, ← hhi_eq]; exact hcond_1
        sep_step -- skip
    · -- `cnt = 2` already
      sep_step -- skip
  · -- Loop exit (`k = u`)
    have hfull : slices.take u = slices := List.take_of_length_le le_rfl
    sep_step -- if cnt == 2
    · have hge2 : 2 ≤ totalVisits slices := by rw [← hfull]; wr_omega
      have h1 := hinv_2 (by wr_omega)
      have h2 := hinv_3 hcond
      sep_step -- return 1
    · have hlt2 : ¬ 2 ≤ totalVisits slices := by rw [← hfull]; wr_omega
      sep_step -- return 0
  -- Loop entry (`k = 0`, remaining goals)
  all_goals first
    | (intro h; simp [totalVisits] at h)
    | (unfold findTwoVisitsCost; simp only [Nat.sub_zero]; push_cast; wr_omega)

/-- Perform one visit-restricting step using the two internal visits in `out4Ptr[0..3]`, preserving
`VisitInv` and strictly decreasing `totalVisits`. -/
wram_def cropVisitStep (singleP doubleP : ℕ) (u, segsPtr, slicesPtr, pairsPtr, ePtr, out4Ptr) {
  k1 := mem[out4Ptr]
  g1 := mem[out4Ptr + 1]
  k2 := mem[out4Ptr + 2]
  g2 := mem[out4Ptr + 3]
  x1 := mem[segsPtr + 6 * g1]
  ok := singleP(u, pairsPtr, ePtr, k1, x1, 1)
  if ok == 1 {
    mem[slicesPtr + (k1 + k1 + 1)] := g1
    return 0
  } else {
    ok := singleP(u, pairsPtr, ePtr, k1, x1, 0)
    if ok == 1 {
      mem[slicesPtr + (k1 + k1)] := g1
      return 0
    } else {
      x2 := mem[segsPtr + 6 * g2]
      ok := singleP(u, pairsPtr, ePtr, k2, x2, 1)
      if ok == 1 {
        mem[slicesPtr + (k2 + k2 + 1)] := g2
        return 0
      } else {
        ok := singleP(u, pairsPtr, ePtr, k2, x2, 0)
        if ok == 1 {
          mem[slicesPtr + (k2 + k2)] := g2
          return 0
        } else {
          hi1 := mem[slicesPtr + (k1 + k1 + 1)]
          d := doubleP(u, pairsPtr, ePtr, k1, x1, x2)
          mem[slicesPtr + (k1 + k1 + 1)] := g1
          mem[slicesPtr + (d + d)] := g2
          mem[slicesPtr + (d + d + 1)] := hi1
          return 0
        }
      }
    }
  }
}

structure CropVisitInput where
  S : Society
  u : ℕ
  Ps : List Path
  F : TrimmedSegFamily S u Ps
  segs : List PathSeg
  chainBase : Fin u → ℕ
  slices : List (ℕ × ℕ)
  initE : List ℕ
  out4 : List ℕ

def cropVisitStepSpec (w : ℕ) : Spec CropVisitInput where
  pre := fun inp args =>
    ⨆ (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ) (out4Ptr : ℕ),
      let k1 := inp.out4.getD 0 0; let g1 := inp.out4.getD 1 0
      let k2 := inp.out4.getD 2 0; let g2 := inp.out4.getD 3 0
      ⌜args = [inp.u, segsPtr, slicesPtr, pairsPtr, ePtr, out4Ptr] ∧
        inp.S.IsValid ∧ 4 ≤ inp.u ∧ inp.initE.length = 2 * inp.u ∧ inp.out4.length = 4 ∧
        (∀ p : Fin inp.u, inp.chainBase p + (inp.F.chains p).length ≤ inp.segs.length) ∧
        (∀ p : Fin inp.u, ∀ j (hj : j < (inp.F.chains p).length),
          inp.segs.getD (inp.chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (inp.F.chains p)[j]'hj) ∧
        (∀ p₁ p₂ : Fin inp.u, p₁ < p₂ → inp.chainBase p₁ + (inp.F.chains p₁).length ≤ inp.chainBase p₂) ∧
        VisitInv inp.S inp.u inp.Ps inp.F inp.segs inp.chainBase inp.slices ∧
        k1 < inp.u ∧ k2 < inp.u ∧
        (inp.slices.getD k1 (0, 0)).1 < g1 ∧ g1 < (inp.slices.getD k1 (0, 0)).2 ∧
        (inp.slices.getD k2 (0, 0)).1 < g2 ∧ g2 < (inp.slices.getD k2 (0, 0)).2 ∧
        (k1 < k2 ∨ (k1 = k2 ∧ g1 < g2)) ∧
        inp.segs.length < 2 ^ w ∧ inp.S.sites.length < 2 ^ w ∧
        segsPtr + 6 * inp.segs.length < 2 ^ w ∧
        slicesPtr + 2 * inp.u < 2 ^ w ∧
        pairsPtr + 2 * inp.u < 2 ^ w ∧
        ePtr + 2 * inp.u < 2 ^ w ∧
        out4Ptr + 4 < 2 ^ w⌝ *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds inp.slices) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs inp.slices)) *
      Assn.list ePtr inp.initE *
      Assn.list out4Ptr inp.out4
  post := fun inp args ret =>
    ⨆ (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ) (out4Ptr : ℕ)
      (slices' : List (ℕ × ℕ)) (outE : List ℕ),
      ⌜args = [inp.u, segsPtr, slicesPtr, pairsPtr, ePtr, out4Ptr] ∧ ret = 0 ∧
        outE.length = 2 * inp.u ∧
        VisitInv inp.S inp.u inp.Ps inp.F inp.segs inp.chainBase slices' ∧
        totalVisits slices' < totalVisits inp.slices⌝ *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds slices') *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs slices')) *
      Assn.list ePtr outE *
      Assn.list out4Ptr inp.out4

def cropVisitStepCost (u : ℕ) : ℕ :=
  4 * trySingleCropCost u + doDoubleCropCost u + 220

set_option maxHeartbeats 800000 in
theorem cropVisitStep_meets {w : ℕ} {p : Program} {f singleP doubleP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (cropVisitStep singleP doubleP))
    (hsingle : Meets w p singleP ((trySingleCropSpec w).withCost fun x _ => trySingleCropCost x.1.length))
    (hdouble : Meets w p doubleP ((doDoubleCropSpec w).withCost fun x _ => doDoubleCropCost x.1.length)) :
    Meets w p f ((cropVisitStepSpec w).withCost fun inp _ => cropVisitStepCost inp.u) := by
  sep_enter inp with hS hu hElen hout4len hbase_le hbase_get hbase_ord hinv
    hk1 hk2 h1lo h1hi h2lo h2hi hord12 hsegsfit hnfit hsegptr hslptr hprptr heptr hout4ptr
  wr_set S := inp.S; wr_set u := inp.u; wr_set Ps := inp.Ps; wr_set F := inp.F; wr_set segs := inp.segs
  wr_set chainBase := inp.chainBase; wr_set slices := inp.slices
  have hlen : slices.length = u := hinv.1
  wr_set k1 := inp.out4.getD 0 0; wr_set g1 := inp.out4.getD 1 0
  wr_set k2 := inp.out4.getD 2 0; wr_set g2 := inp.out4.getD 3 0
  rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at h1lo h1hi
  rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at h2lo h2hi
  have hg1_lt : g1 < segs.length := by
    obtain ⟨p1, _, _, h1, _⟩ := hinv.2.1 k1 hk1; have := hbase_le p1; wr_omega
  have hg2_lt : g2 < segs.length := by
    obtain ⟨p2, _, _, h2, _⟩ := hinv.2.1 k2 hk2; have := hbase_le p2; wr_omega
  have hne12 : k1 ≠ k2 ∨ g1 < g2 := by
    rcases hord12 with hlt | ⟨heq, hlt⟩
    · exact Or.inl (by wr_omega)
    · exact Or.inr hlt
  have hmoves := visitStep_moves hS hu F hbase_get hbase_ord hinv hk1 hk2 h1lo h1hi h2lo h2hi hne12
  wr_set idxPairs := sliceIdxPairs segs slices
  have hidx_len : idxPairs.length = u := by simp [idxPairs, sliceIdxPairs, hlen]
  wr_set x1 := (segs.getD g1 ⟨0, 0, 0, 0, 0, false⟩).startPos
  wr_set x2 := (segs.getD g2 ⟨0, 0, 0, 0, 0, false⟩).startPos
  have hx1_fit : x1 < 2 ^ w := lt_trans hmoves.1 hnfit
  have hx2_fit : x2 < 2 ^ w := lt_trans hmoves.2.1 hnfit
  have hpr_fit : ∀ x ∈ pairEnds idxPairs, x < 2 ^ w :=
    fun x hx => lt_trans (hinv.2.2.2.2.1 x hx) hnfit
  have hflat_len : (flatSegRecs Ps segs).length = 6 * segs.length := flatSegRecs_length Ps segs
  have hpe_sl_len : (pairEnds slices).length = 2 * u := by rw [length_pairEnds, hlen]
  have hget_x1 : (flatSegRecs Ps segs)[6 * g1]'(by wr_omega) = x1 := by
    have h := flatSegRecs_getElem (Ps := Ps) (segs := segs) (g := g1) (r := 0) hg1_lt (by wr_omega)
    simp only [Nat.add_zero, segRecWords, List.getElem_cons_zero] at h
    rw [h, ← List.getD_eq_getElem _ _ hg1_lt]
  have hget_x2 : (flatSegRecs Ps segs)[6 * g2]'(by wr_omega) = x2 := by
    have h := flatSegRecs_getElem (Ps := Ps) (segs := segs) (g := g2) (r := 0) hg2_lt (by wr_omega)
    simp only [Nat.add_zero, segRecWords, List.getElem_cons_zero] at h
    rw [h, ← List.getD_eq_getElem _ _ hg2_lt]
  sep_step -- k1 := mem[out4Ptr]
  sep_step -- g1 := mem[out4Ptr + 1]
  sep_step -- k2 := mem[out4Ptr + 2]
  sep_step -- g2 := mem[out4Ptr + 3]
  have hk1_eq : k1_1 = k1 := hk1_1.trans (List.getD_eq_getElem inp.out4 0 (by wr_omega)).symm
  have hg1_eq : g1_1 = g1 := hg1_1.trans (List.getD_eq_getElem inp.out4 0 (by wr_omega)).symm
  have hk2_eq : k2_1 = k2 := hk2_1.trans (List.getD_eq_getElem inp.out4 0 (by wr_omega)).symm
  have hg2_eq : g2_1 = g2 := hg2_1.trans (List.getD_eq_getElem inp.out4 0 (by wr_omega)).symm
  subst hk1_eq; subst hg1_eq; subst hk2_eq; subst hg2_eq
  sep_step -- x1 := mem[segsPtr + 6 * g1]
  have hx1_eq : x1_1 = x1 := hx1_1.trans hget_x1
  subst hx1_eq
  -- Try 1: `cropFirst` at `(k1, x1)`
  sep_step from (idxPairs, inp.initE, k1, x1, true)
  wr_set p1 := singleCropPairs idxPairs k1 x1 true
  have hp1_len : p1.length = u := by rw [singleCropPairs_length, hidx_len]
  have hE1_len : (insertionSort (pairEnds p1)).length = 2 * u := by
    rw [(insertionSort_perm _).length_eq, length_pairEnds, hp1_len]
  sep_step -- if ok == 1
  · have hhit : findCrookedSplitIdx p1 < u := by
      rw [hok] at hcond; by_contra h; simp [p1, hidx_len, h] at hcond
    have ⟨hsp, hinv', hlt'⟩ := (hmoves.2.2.2.2.2.1 k1 hk1 g1 h1lo h1hi).1 hhit
    have hpr_eq : (if decide (findCrookedSplitIdx p1 < idxPairs.length) then p1 else idxPairs) =
        sliceIdxPairs segs (slices.set k1 ((slices[k1]'(by wr_omega)).1, g1)) := by
      simp only [hidx_len, hhit, decide_true, ↓reduceIte]; exact hsp.symm
    sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_eq)
    sep_step -- mem[slicesPtr + (k1 + k1 + 1)] := g1
    sep_apply (congrArg (Assn.list slicesPtr) (pairEnds_set_snd_pair slices (by wr_omega) g1))
    sep_step -- return 0
    all_goals first
      | exact hinv' | exact hlt'
      | (unfold cropVisitStepCost; rw [hidx_len]; push_cast; wr_omega)
  · have hmiss1 : ¬ findCrookedSplitIdx p1 < u := by
      rw [hok] at hcond; intro h; simp [p1, hidx_len, h] at hcond
    have hpr_b1 : (if decide (findCrookedSplitIdx p1 < idxPairs.length) then p1 else idxPairs) =
        idxPairs := by simp only [hidx_len, hmiss1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_b1)
    -- Try 2: `cropSecond` at `(k1, x1)`
    sep_step from (idxPairs, insertionSort (pairEnds p1), k1, x1, false)
    wr_set p2 := singleCropPairs idxPairs k1 x1 false
    have hp2_len : p2.length = u := by rw [singleCropPairs_length, hidx_len]
    have hE2_len : (insertionSort (pairEnds p2)).length = 2 * u := by
      rw [(insertionSort_perm _).length_eq, length_pairEnds, hp2_len]
    sep_step -- if ok == 1
    · have hhit : findCrookedSplitIdx p2 < u := by
        rw [hok_1] at hcond_1; by_contra h; simp [p2, hidx_len, h] at hcond_1
      have ⟨hsp, hinv', hlt'⟩ := (hmoves.2.2.2.2.2.1 k1 hk1 g1 h1lo h1hi).2 hhit
      have hpr_eq : (if decide (findCrookedSplitIdx p2 < idxPairs.length) then p2 else idxPairs) =
          sliceIdxPairs segs (slices.set k1 (g1, (slices[k1]'(by wr_omega)).2)) := by
        simp only [hidx_len, hhit, decide_true, ↓reduceIte]; exact hsp.symm
      sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_eq)
      sep_step -- mem[slicesPtr + (k1 + k1)] := g1
      sep_apply (congrArg (Assn.list slicesPtr) (pairEnds_set_fst_pair slices (by wr_omega) g1))
      sep_step -- return 0
      all_goals first
        | exact hinv' | exact hlt'
        | (unfold cropVisitStepCost; rw [hidx_len]; push_cast; wr_omega)
    · have hmiss2 : ¬ findCrookedSplitIdx p2 < u := by
        rw [hok_1] at hcond_1; intro h; simp [p2, hidx_len, h] at hcond_1
      have hpr_b2 : (if decide (findCrookedSplitIdx p2 < idxPairs.length) then p2 else idxPairs) =
          idxPairs := by simp only [hidx_len, hmiss2, decide_false, Bool.false_eq_true, ↓reduceIte]
      sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_b2)
      sep_step -- x2 := mem[segsPtr + 6 * g2]
      have hx2_eq : x2_1 = x2 := hx2_1.trans hget_x2
      subst hx2_eq
      -- Try 3: `cropFirst` at `(k2, x2)`
      sep_step from (idxPairs, insertionSort (pairEnds p2), k2, x2, true)
      wr_set p3 := singleCropPairs idxPairs k2 x2 true
      have hp3_len : p3.length = u := by rw [singleCropPairs_length, hidx_len]
      have hE3_len : (insertionSort (pairEnds p3)).length = 2 * u := by
        rw [(insertionSort_perm _).length_eq, length_pairEnds, hp3_len]
      sep_step -- if ok == 1
      · have hhit : findCrookedSplitIdx p3 < u := by
          rw [hok_2] at hcond_2; by_contra h; simp [p3, hidx_len, h] at hcond_2
        have ⟨hsp, hinv', hlt'⟩ := (hmoves.2.2.2.2.2.1 k2 hk2 g2 h2lo h2hi).1 hhit
        have hpr_eq : (if decide (findCrookedSplitIdx p3 < idxPairs.length) then p3 else idxPairs) =
            sliceIdxPairs segs (slices.set k2 ((slices[k2]'(by wr_omega)).1, g2)) := by
          simp only [hidx_len, hhit, decide_true, ↓reduceIte]; exact hsp.symm
        sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_eq)
        sep_step -- mem[slicesPtr + (k2 + k2 + 1)] := g2
        sep_apply (congrArg (Assn.list slicesPtr) (pairEnds_set_snd_pair slices (by wr_omega) g2))
        sep_step -- return 0
        all_goals first
          | exact hinv' | exact hlt'
          | (unfold cropVisitStepCost; rw [hidx_len]; push_cast; wr_omega)
      · have hmiss3 : ¬ findCrookedSplitIdx p3 < u := by
          rw [hok_2] at hcond_2; intro h; simp [p3, hidx_len, h] at hcond_2
        have hpr_b3 : (if decide (findCrookedSplitIdx p3 < idxPairs.length) then p3 else idxPairs) =
            idxPairs := by simp only [hidx_len, hmiss3, decide_false, Bool.false_eq_true, ↓reduceIte]
        sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_b3)
        -- Try 4: `cropSecond` at `(k2, x2)`
        sep_step from (idxPairs, insertionSort (pairEnds p3), k2, x2, false)
        wr_set p4 := singleCropPairs idxPairs k2 x2 false
        have hp4_len : p4.length = u := by rw [singleCropPairs_length, hidx_len]
        have hE4_len : (insertionSort (pairEnds p4)).length = 2 * u := by
          rw [(insertionSort_perm _).length_eq, length_pairEnds, hp4_len]
        sep_step -- if ok == 1
        · have hhit : findCrookedSplitIdx p4 < u := by
            rw [hok_3] at hcond_3; by_contra h; simp [p4, hidx_len, h] at hcond_3
          have ⟨hsp, hinv', hlt'⟩ := (hmoves.2.2.2.2.2.1 k2 hk2 g2 h2lo h2hi).2 hhit
          have hpr_eq : (if decide (findCrookedSplitIdx p4 < idxPairs.length) then p4 else idxPairs) =
              sliceIdxPairs segs (slices.set k2 (g2, (slices[k2]'(by wr_omega)).2)) := by
            simp only [hidx_len, hhit, decide_true, ↓reduceIte]; exact hsp.symm
          sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_eq)
          sep_step -- mem[slicesPtr + (k2 + k2)] := g2
          sep_apply (congrArg (Assn.list slicesPtr) (pairEnds_set_fst_pair slices (by wr_omega) g2))
          sep_step -- return 0
          all_goals first
            | exact hinv' | exact hlt'
            | (unfold cropVisitStepCost; rw [hidx_len]; push_cast; wr_omega)
        · -- All 4 single restrictions missed -> `k1 = k2` and `doDoubleCrop` MUST succeed!
          have hmiss4 : ¬ findCrookedSplitIdx p4 < u := by
            rw [hok_3] at hcond_3; intro h; simp [p4, hidx_len, h] at hcond_3
          have hpr_b4 : (if decide (findCrookedSplitIdx p4 < idxPairs.length) then p4 else idxPairs) =
              idxPairs := by simp only [hidx_len, hmiss4, decide_false, Bool.false_eq_true, ↓reduceIte]
          have ⟨hk12, hex_dc⟩ : k1 = k2 ∧ ∃ d < idxPairs.length, d ≠ k1 ∧
              findCrookedSplitIdx (doubleCropPairs idxPairs k1 d x1 x2) < idxPairs.length := by
            rw [hidx_len]
            rcases hmoves.2.2.2.2.2.2.2 with h1 | h2 | h3 | h4 | h5
            · exact absurd h1 hmiss1
            · exact absurd h2 hmiss2
            · exact absurd h3 hmiss3
            · exact absurd h4 hmiss4
            · exact h5
          sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hpr_b4)
          have hget_hi1 := (pairEnds_getElem_pair (ps := slices) (k := k1) (by wr_omega)).2
          sep_step -- hi1 := mem[slicesPtr + (k1 + k1 + 1)]
          have hhi1_eq : hi1 = (slices[k1]'(by wr_omega)).2 := hhi1.trans hget_hi1
          sep_step from (idxPairs, insertionSort (pairEnds p4), k1, x1, x2)
          have hd_u : d < u := by wr_omega
          have hd_ok : findCrookedSplitIdx (doubleCropPairs idxPairs k1 d x1 x2) < u := by
            rwa [← hidx_len]
          have ⟨hsp5, hinv5, hlt5⟩ := hmoves.2.2.2.2.2.2.1 hk12 d hd_u ‹d ≠ k1› hd_ok
          sep_apply (congrArg (fun ps => Assn.list pairsPtr (pairEnds ps)) hsp5.symm)
          sep_step -- mem[slicesPtr + (k1 + k1 + 1)] := g1
          sep_apply (congrArg (Assn.list slicesPtr) (pairEnds_set_snd_pair slices (by wr_omega) g1))
          have hsl_mid_len : (pairEnds (slices.set k1 ((slices[k1]'(by wr_omega)).1, g1))).length = 2 * u := by
            rw [length_pairEnds, List.length_set, hlen]
          sep_step -- mem[slicesPtr + (d + d)] := g2
          sep_step -- mem[slicesPtr + (d + d + 1)] := hi1
          have hsl_fin : ((pairEnds (slices.set k1 ((slices[k1]'(by wr_omega)).1, g1))).set (d + d) g2).set (d + d + 1) hi1 =
              pairEnds ((slices.set k1 ((slices[k1]'(by wr_omega)).1, g1)).set d (g2, (slices[k1]'(by wr_omega)).2)) := by
            rw [hhi1_eq]
            exact pairEnds_set_pair (slices.set k1 ((slices[k1]'(by wr_omega)).1, g1))
              (by simp [hlen]; exact hd_u) g2 (slices[k1]'(by wr_omega)).2
          sep_apply (congrArg (Assn.list slicesPtr) hsl_fin)
          sep_step -- return 0
          unfold cropVisitStepCost; rw [hidx_len]; push_cast; wr_omega

/-- Repeatedly eliminate pairs of internal visits until `totalVisits slices ≤ 1`, in
`O(totalSegs * u^3 + u)` time. -/
wram_def cropVisitsLoop (find2P stepP : ℕ) (u, segsPtr, slicesPtr, pairsPtr, ePtr, out4Ptr) {
  has2 := find2P(u, slicesPtr, out4Ptr)
  while has2 == 1 {
    t := stepP(u, segsPtr, slicesPtr, pairsPtr, ePtr, out4Ptr)
    has2 := find2P(u, slicesPtr, out4Ptr)
  }
  return 0
}

structure CropVisitsLoopInput where
  S : Society
  u : ℕ
  Ps : List Path
  F : TrimmedSegFamily S u Ps
  segs : List PathSeg
  chainBase : Fin u → ℕ
  slices : List (ℕ × ℕ)
  initE : List ℕ
  initOut4 : List ℕ

def cropVisitsLoopSpec (w : ℕ) : Spec CropVisitsLoopInput where
  pre := fun inp args =>
    ⨆ (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ) (out4Ptr : ℕ),
      ⌜args = [inp.u, segsPtr, slicesPtr, pairsPtr, ePtr, out4Ptr] ∧
        inp.S.IsValid ∧ 4 ≤ inp.u ∧ inp.initE.length = 2 * inp.u ∧ inp.initOut4.length = 4 ∧
        (∀ p : Fin inp.u, inp.chainBase p + (inp.F.chains p).length ≤ inp.segs.length) ∧
        (∀ p : Fin inp.u, ∀ j (hj : j < (inp.F.chains p).length),
          inp.segs.getD (inp.chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (inp.F.chains p)[j]'hj) ∧
        (∀ p₁ p₂ : Fin inp.u, p₁ < p₂ → inp.chainBase p₁ + (inp.F.chains p₁).length ≤ inp.chainBase p₂) ∧
        VisitInv inp.S inp.u inp.Ps inp.F inp.segs inp.chainBase inp.slices ∧
        inp.segs.length < 2 ^ w ∧ inp.S.sites.length < 2 ^ w ∧
        segsPtr + 6 * inp.segs.length < 2 ^ w ∧
        slicesPtr + 2 * inp.u < 2 ^ w ∧
        pairsPtr + 2 * inp.u < 2 ^ w ∧
        ePtr + 2 * inp.u < 2 ^ w ∧
        out4Ptr + 4 < 2 ^ w⌝ *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds inp.slices) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs inp.slices)) *
      Assn.list ePtr inp.initE *
      Assn.list out4Ptr inp.initOut4
  post := fun inp args ret =>
    ⨆ (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (ePtr : ℕ) (out4Ptr : ℕ)
      (slices' : List (ℕ × ℕ)) (outE : List ℕ) (out4 : List ℕ),
      ⌜args = [inp.u, segsPtr, slicesPtr, pairsPtr, ePtr, out4Ptr] ∧ ret = 0 ∧
        outE.length = 2 * inp.u ∧ out4.length = 4 ∧
        VisitInv inp.S inp.u inp.Ps inp.F inp.segs inp.chainBase slices' ∧
        totalVisits slices' ≤ 1⌝ *
      Assn.list segsPtr (flatSegRecs inp.Ps inp.segs) *
      Assn.list slicesPtr (pairEnds slices') *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs inp.segs slices')) *
      Assn.list ePtr outE *
      Assn.list out4Ptr out4

def cropVisitsLoopCost (totalSegs u : ℕ) : ℕ :=
  totalSegs * (cropVisitStepCost u + findTwoVisitsCost u + 50) + findTwoVisitsCost u + 90

theorem cropVisitsLoop_meets {w : ℕ} {p : Program} {f find2P stepP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (cropVisitsLoop find2P stepP))
    (hfind2 : Meets w p find2P ((findTwoVisitsSpec w).withCost fun x _ => findTwoVisitsCost x.1.length))
    (hstep : Meets w p stepP ((cropVisitStepSpec w).withCost fun inp _ => cropVisitStepCost inp.u)) :
    Meets w p f ((cropVisitsLoopSpec w).withCost fun inp _ =>
      cropVisitsLoopCost inp.segs.length inp.u) := by
  sep_enter inp with hS hu hElen hout4len hbase_le hbase_get hbase_ord hinit
    hsegsfit hnfit hsegptr hslptr hprptr heptr hout4ptr
  wr_set S := inp.S; wr_set u := inp.u; wr_set Ps := inp.Ps; wr_set F := inp.F; wr_set segs := inp.segs
  wr_set chainBase := inp.chainBase
  have hsl_ne_fit : ∀ (sl : List (ℕ × ℕ)), VisitInv S u Ps F segs chainBase sl →
      sl.length = u ∧ (∀ x ∈ sl, x.1 < x.2) ∧ (∀ x ∈ pairEnds sl, x < 2 ^ w) := by
    intro sl hvi
    refine ⟨hvi.1, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact (hvi.2.1 i (by have := hvi.1; wr_omega)).choose_spec.2.1
    · obtain ⟨s, hs, rfl | rfl⟩ := mem_pairEnds_iff.mp hx
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
        obtain ⟨p', _, h1, h2, _⟩ := hvi.2.1 i (by have := hvi.1; wr_omega)
        have := hbase_le p'; wr_omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
        obtain ⟨p', _, _, h2, _⟩ := hvi.2.1 i (by have := hvi.1; wr_omega)
        have := hbase_le p'; wr_omega
  have hinit_nf := hsl_ne_fit inp.slices hinit
  sep_step from (inp.slices, inp.initOut4)
  sep_while (fun (st : List (ℕ × ℕ) × List ℕ × List ℕ × ℕ) =>
    let sl := st.1; let curE := st.2.1; let out4 := st.2.2.1; let t_old := st.2.2.2
    let has2 := if 2 ≤ totalVisits sl then 1 else 0
    ⟨[u, segsPtr, slicesPtr, pairsPtr, ePtr, out4Ptr, has2, t_old],
      curE.length = 2 * u ∧ out4.length = 4 ∧
        VisitInv S u Ps F segs chainBase sl ∧
        (2 ≤ totalVisits sl →
          let k1 := out4.getD 0 0; let g1 := out4.getD 1 0
          let k2 := out4.getD 2 0; let g2 := out4.getD 3 0
          k1 < u ∧ k2 < u ∧
          (sl.getD k1 (0, 0)).1 < g1 ∧ g1 < (sl.getD k1 (0, 0)).2 ∧
          (sl.getD k2 (0, 0)).1 < g2 ∧ g2 < (sl.getD k2 (0, 0)).2 ∧
          (k1 < k2 ∨ (k1 = k2 ∧ g1 < g2))),
      totalVisits sl * (cropVisitStepCost u + findTwoVisitsCost u + 40) + 30,
      [Assn.list segsPtr (flatSegRecs Ps segs),
       Assn.list slicesPtr (pairEnds sl),
       Assn.list pairsPtr (pairEnds (sliceIdxPairs segs sl)),
       Assn.list ePtr curE,
       Assn.list out4Ptr out4]⟩)
    (fun st => totalVisits st.1)
    from (inp.slices, inp.initE, out4, 0)
    with ⟨curSlices, curE, curOut4, t_old⟩
  · -- Loop body: `has2 = 1`, so `2 ≤ totalVisits curSlices`!
    have hge2 : 2 ≤ totalVisits curSlices := by
      by_contra h; simp [h] at hcond
    have ⟨hk1, hk2, h1lo, h1hi, h2lo, h2hi, hord12⟩ := hinv_3 hge2
    sep_step from (⟨S, u, Ps, F, segs, chainBase, curSlices, curE, curOut4⟩ : CropVisitInput)
    have hnf' := hsl_ne_fit slices' ‹VisitInv S u Ps F segs chainBase slices'›
    sep_step from (slices', curOut4)
    rw [hnf'.1]
    have hlt_tv : totalVisits slices' + 1 ≤ totalVisits curSlices := by wr_omega
    have hmul : (totalVisits slices' + 1) * (cropVisitStepCost u + findTwoVisitsCost u + 40) ≤
        totalVisits curSlices * (cropVisitStepCost u + findTwoVisitsCost u + 40) :=
      Nat.mul_le_mul_right _ hlt_tv
    have hmulZ : ((totalVisits slices' : ℤ) + 1) * (cropVisitStepCost u + findTwoVisitsCost u + 40) ≤
        (totalVisits curSlices : ℤ) * (cropVisitStepCost u + findTwoVisitsCost u + 40) := by
      exact_mod_cast hmul
    wr_linarith
  · -- Loop exit: `has2 ≠ 1`, so `totalVisits curSlices ≤ 1`!
    have hle1 : totalVisits curSlices ≤ 1 := by
      by_contra h; have h2 : 2 ≤ totalVisits curSlices := by wr_omega
      simp [h2] at hcond
    sep_step -- return 0
  · -- Loop entry
    have htv_le := totalVisits_le_segs_length hbase_le hbase_get hbase_ord hinit
    unfold cropVisitsLoopCost; rw [hinit_nf.1]; push_cast
    have hmul : totalVisits inp.slices * (cropVisitStepCost u + findTwoVisitsCost u + 40) ≤
        segs.length * (cropVisitStepCost u + findTwoVisitsCost u + 50) :=
      Nat.mul_le_mul htv_le (by wr_omega)
    have hmulZ : (totalVisits inp.slices : ℤ) * (cropVisitStepCost u + findTwoVisitsCost u + 40) ≤
        (segs.length : ℤ) * (cropVisitStepCost u + findTwoVisitsCost u + 50) := by
      exact_mod_cast hmul
    wr_omega

end MinorDecomp
