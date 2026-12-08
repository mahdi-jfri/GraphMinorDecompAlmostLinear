module

public import MinorDecomp.Dyn.WramClosureTorso
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Subset-Odometer and Target-Candidate Theory for `WramClosureAut`

Provides the pure subset-odometer bridge (`clMaskList`, `clMaskToFinset`, `clPairCandsLt`,
`clRowCandsLt`, `clAllCandsLt`, `closureAutomaton_*_eq_filterCandidates`) and separation-logic
block helpers used by `WramClosureEnum`, `WramClosureTransZ`, and `WramClosureAut`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Pure Subset-Odometer and Target-Candidate Theory -/

section ClAutMath

/-- Elements of `bs` selected by a `0/1` mask `mask`. -/
def clMaskList (bs mask : List ℕ) : List ℕ :=
  ((bs.zip mask).filter fun p => p.2 == 1).map Prod.fst

/-- Finset selected from `bs` by a `0/1` mask `mask`. -/
def clMaskToFinset (bs mask : List ℕ) : Finset ℕ :=
  (clMaskList bs mask).toFinset

lemma clMaskList_length_le (bs mask : List ℕ) : (clMaskList bs mask).length ≤ bs.length := by
  unfold clMaskList
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

lemma clMaskList_take_succ {bs mask : List ℕ} {i : ℕ}
    (hb : i < bs.length) (hm : i < mask.length) :
    clMaskList (bs.take (i + 1)) (mask.take (i + 1)) =
      clMaskList (bs.take i) (mask.take i) ++ if mask[i]'hm = 1 then [bs[i]'hb] else [] := by
  unfold clMaskList
  rw [List.take_succ_eq_append_getElem hb, List.take_succ_eq_append_getElem hm]
  have hlen : (bs.take i).length = (mask.take i).length := by
    simp only [List.length_take]; wr_omega
  rw [List.zip_append hlen]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.filter_append, List.filter_cons,
    List.filter_nil, List.map_append]
  by_cases h1 : mask[i]'hm = 1
  · simp [h1]
  · simp [h1]

lemma clMaskList_pairwise_lt {bs mask : List ℕ} (hp : bs.Pairwise (· < ·)) :
    (clMaskList bs mask).Pairwise (· < ·) := by
  unfold clMaskList
  induction bs generalizing mask with
  | nil => simp
  | cons a as ih =>
    cases mask with
    | nil => simp
    | cons m ms =>
      have ⟨ha, has⟩ := List.pairwise_cons.mp hp
      simp only [List.zip_cons_cons, List.filter_cons]
      split_ifs with hm
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun x hx => ?_, ih has⟩
        rw [List.mem_map] at hx
        rcases hx with ⟨⟨u, v⟩, huv, rfl⟩
        have hmem := (List.mem_filter.mp huv).1
        exact ha u (List.of_mem_zip hmem).1
      · exact ih has

lemma clMaskList_eq_sort {bs mask : List ℕ} (hp : bs.Pairwise (· < ·)) :
    clMaskList bs mask = (clMaskToFinset bs mask).sort (· ≤ ·) := by
  apply list_eq_of_pairwise_lt_mem_iff (clMaskList_pairwise_lt hp) (finset_sort_pairwise_lt _)
  intro x
  simp [clMaskToFinset, Finset.mem_sort]

lemma clMaskToFinset_subset {S : Finset ℕ} {mask : List ℕ} :
    clMaskToFinset (S.sort (· ≤ ·)) mask ⊆ S := by
  intro x hx
  simp only [clMaskToFinset, clMaskList, List.mem_toFinset, List.mem_map, List.mem_filter] at hx
  rcases hx with ⟨⟨u, v⟩, ⟨hzip, _⟩, rfl⟩
  exact (Finset.mem_sort (· ≤ ·)).mp (List.of_mem_zip hzip).1

lemma clMaskToFinset_surj {S T : Finset ℕ} (hTS : T ⊆ S) :
    ∃ mask : List ℕ, OdoValid mask (List.replicate S.card 2) ∧
      clMaskToFinset (S.sort (· ≤ ·)) mask = T := by
  let bs := S.sort (· ≤ ·)
  let mask := bs.map (fun v => if v ∈ T then 1 else 0)
  have hlen : mask.length = (List.replicate S.card 2).length := by
    simp [mask, bs, Finset.length_sort]
  refine ⟨mask, ⟨hlen, fun i hi => ?_⟩, ?_⟩
  · have hi_bs : i < bs.length := by simpa [mask] using hi
    simp only [mask, List.getElem_map, List.getElem_replicate]
    split_ifs <;> wr_omega
  · ext x
    simp only [clMaskToFinset, clMaskList, List.mem_toFinset, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hzip, hv1⟩, rfl⟩
      obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hzip
      have hj_bs : j < bs.length := by rw [Finset.length_sort]; simp at hj; exact hj.1
      simp only [List.getElem_zip, Prod.mk.injEq] at hju
      have hu : bs[j]'hj_bs = u := hju.1
      have hv : mask[j]'(by simp [mask]; exact hj_bs) = v := hju.2
      simp only [mask, List.getElem_map] at hv
      rw [beq_iff_eq] at hv1
      subst hu; subst hv1
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hv
      wr_omega
    · intro hxT
      have hxS : x ∈ S := hTS hxT
      have hx_bs : x ∈ bs := (Finset.mem_sort (· ≤ ·)).mpr hxS
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx_bs
      refine ⟨(x, 1), ⟨?_, by simp⟩, rfl⟩
      have hj_zip : j < (bs.zip mask).length := by simp [mask]; exact hj
      have hzip_eq : (bs.zip mask)[j]'hj_zip = (x, 1) := by
        simp only [List.getElem_zip, mask, List.getElem_map, hget, hxT, ↓reduceIte]
      exact hzip_eq ▸ List.getElem_mem hj_zip

/-- Single candidate produced from `(qy, qz, Xset)`. -/
noncomputable def clMakeCand (HB : FinGraph) (X Y_adh Z_adh : Finset ℕ)
    (qy qz : ℕ × FinGraph) (Xset : Finset ℕ) : ℕ × FinGraph :=
  let Y := qy.2.verts \ Y_adh
  let Z := qz.2.verts \ Z_adh
  let Gxyz := combinedSimpleGraph qy.2 qz.2 HB.verts HB.edges
  (qy.1 + qz.1 + Y.card + Z.card, torsoFinGraph Gxyz (Y ∪ Z ∪ HB.verts) (Xset ∪ Y ∪ Z ∪ X))

/-- Candidates for fixed `(qy, qz)` from odometer masks with `odoVal mask bs < k`. -/
noncomputable def clPairCandsLt (c : ℕ) (HB : FinGraph) (X Y_adh Z_adh : Finset ℕ)
    (qy qz : ℕ × FinGraph) (k : ℕ) : ClosureState := by
  classical
  let bs := List.replicate (HB.verts \ X).card 2
  let bSub := (HB.verts \ X).sort (· ≤ ·)
  let Y := qy.2.verts \ Y_adh
  let Z := qz.2.verts \ Z_adh
  exact (((Finset.range k).filter fun v =>
      let Xset := clMaskToFinset bSub (odoDecode v bs)
      (Xset ∪ Y ∪ Z).card ≤ c).image fun v =>
    clMakeCand HB X Y_adh Z_adh qy qz (clMaskToFinset bSub (odoDecode v bs)))

/-- All candidates for fixed `(qy, qz)` over all subsets `Xset ⊆ HB.verts \ X`. -/
noncomputable def clPairCands (c : ℕ) (HB : FinGraph) (X Y_adh Z_adh : Finset ℕ)
    (qy qz : ℕ × FinGraph) : ClosureState :=
  clPairCandsLt c HB X Y_adh Z_adh qy qz (List.replicate (HB.verts \ X).card 2).prod

lemma clPairCandsLt_zero (c : ℕ) (HB : FinGraph) (X Y_adh Z_adh : Finset ℕ)
    (qy qz : ℕ × FinGraph) :
    clPairCandsLt c HB X Y_adh Z_adh qy qz 0 = ∅ := by
  simp [clPairCandsLt]

lemma clPairCandsLt_succ {c : ℕ} {HB : FinGraph} {X Y_adh Z_adh : Finset ℕ}
    {qy qz : ℕ × FinGraph} {mask : List ℕ}
    (hv : OdoValid mask (List.replicate (HB.verts \ X).card 2)) :
    let bs := List.replicate (HB.verts \ X).card 2
    let Xset := clMaskToFinset ((HB.verts \ X).sort (· ≤ ·)) mask
    let Y := qy.2.verts \ Y_adh
    let Z := qz.2.verts \ Z_adh
    clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs + 1) =
      if (Xset ∪ Y ∪ Z).card ≤ c then
        insert (clMakeCand HB X Y_adh Z_adh qy qz Xset)
          (clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs))
      else
        clPairCandsLt c HB X Y_adh Z_adh qy qz (odoVal mask bs) := by
  intro bs Xset Y Z
  have hbs_pos : ∀ b ∈ bs, 0 < b := fun b hb => by
    have := List.eq_of_mem_replicate hb; wr_omega
  have hdec : odoDecode (odoVal mask bs) bs = mask := by
    have hlt := odoVal_lt_prod hv
    have hdv := odoDecode_valid hbs_pos hlt
    exact odoVal_injective hdv hv (odoVal_odoDecode hbs_pos hlt)
  unfold clPairCandsLt
  dsimp only
  rw [Finset.range_add_one, Finset.filter_insert]
  change Finset.image _ (if (clMaskToFinset ((HB.verts \ X).sort (· ≤ ·)) (odoDecode (odoVal mask bs) bs) ∪ Y ∪ Z).card ≤ c
    then _ else _) = _
  rw [hdec]
  split_ifs with hc
  · rw [Finset.image_insert]
    congr 1
    rw [hdec]
  · rfl

lemma clPairCandsLt_subset {c : ℕ} {HB : FinGraph} {X Y_adh Z_adh : Finset ℕ}
    {qy qz : ℕ × FinGraph} {k1 k2 : ℕ} (hle : k1 ≤ k2) :
    clPairCandsLt c HB X Y_adh Z_adh qy qz k1 ⊆ clPairCandsLt c HB X Y_adh Z_adh qy qz k2 := by
  unfold clPairCandsLt
  exact Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono hle))

lemma clPairCands_eq_closureCandidates (c : ℕ) (HB : FinGraph) (X Y_adh Z_adh : Finset ℕ)
    (qy qz : ℕ × FinGraph) :
    clPairCands c HB X Y_adh Z_adh qy qz =
      closureCandidates c HB.verts X Y_adh Z_adh HB.edges {qy} {qz} := by
  let bs := List.replicate (HB.verts \ X).card 2
  have hbs_pos : ∀ b ∈ bs, 0 < b := fun b hb => by
    have := List.eq_of_mem_replicate hb; wr_omega
  ext q
  simp only [clPairCands, clPairCandsLt, closureCandidates, clMakeCand, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range, Finset.mem_product, Finset.mem_singleton, Finset.mem_powerset]
  constructor
  · rintro ⟨v, ⟨_, hcard⟩, rfl⟩
    refine ⟨⟨⟨qy, qz⟩, clMaskToFinset ((HB.verts \ X).sort (· ≤ ·)) (odoDecode v bs)⟩,
      ⟨⟨⟨rfl, rfl⟩, clMaskToFinset_subset⟩, hcard⟩, rfl⟩
  · rintro ⟨⟨⟨qy', qz'⟩, Xset⟩, ⟨⟨⟨rfl, rfl⟩, hXsub⟩, hcard⟩, rfl⟩
    obtain ⟨mask, hmv, hmask_eq⟩ := clMaskToFinset_surj hXsub
    have hlt : odoVal mask bs < bs.prod := odoVal_lt_prod hmv
    have hdec : odoDecode (odoVal mask bs) bs = mask :=
      odoVal_injective (odoDecode_valid hbs_pos hlt) hmv (odoVal_odoDecode hbs_pos hlt)
    refine ⟨odoVal mask bs, ⟨hlt, ?_⟩, ?_⟩
    · dsimp only [bs] at hdec ⊢; rw [hdec, hmask_eq]; exact hcard
    · dsimp only [bs] at hdec ⊢; rw [hdec, hmask_eq]

/-- Candidates accumulated over `qz ∈ qzs.take iz` for a fixed `qy`. -/
noncomputable def clRowCandsLt (c : ℕ) (HB : FinGraph) (X Y_adh Z_adh : Finset ℕ)
    (qy : ℕ × FinGraph) (qzs : List (ℕ × FinGraph)) (iz : ℕ) : ClosureState :=
  (qzs.take iz).toFinset.biUnion (clPairCands c HB X Y_adh Z_adh qy)

lemma clRowCandsLt_zero (c : ℕ) (HB : FinGraph) (X Y_adh Z_adh : Finset ℕ)
    (qy : ℕ × FinGraph) (qzs : List (ℕ × FinGraph)) :
    clRowCandsLt c HB X Y_adh Z_adh qy qzs 0 = ∅ := by
  simp [clRowCandsLt]

lemma clRowCandsLt_succ {c : ℕ} {HB : FinGraph} {X Y_adh Z_adh : Finset ℕ}
    {qy : ℕ × FinGraph} {qzs : List (ℕ × FinGraph)} {iz : ℕ} (hiz : iz < qzs.length) :
    clRowCandsLt c HB X Y_adh Z_adh qy qzs (iz + 1) =
      clRowCandsLt c HB X Y_adh Z_adh qy qzs iz ∪
        clPairCands c HB X Y_adh Z_adh qy (qzs[iz]'hiz) := by
  ext q
  simp only [clRowCandsLt, List.take_succ_eq_append_getElem hiz, List.toFinset_append,
    List.toFinset_cons, List.toFinset_nil, Finset.mem_biUnion, Finset.mem_union,
    Finset.mem_insert, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨a, ha | rfl, hqa⟩
    · exact Or.inl ⟨a, ha, hqa⟩
    · exact Or.inr hqa
  · rintro (⟨a, ha, hqa⟩ | hq)
    · exact ⟨a, Or.inl ha, hqa⟩
    · exact ⟨qzs[iz]'hiz, Or.inr rfl, hq⟩

lemma clRowCandsLt_subset {c : ℕ} {HB : FinGraph} {X Y_adh Z_adh : Finset ℕ}
    {qy : ℕ × FinGraph} {qzs : List (ℕ × FinGraph)} {i1 i2 : ℕ} (hle : i1 ≤ i2) :
    clRowCandsLt c HB X Y_adh Z_adh qy qzs i1 ⊆ clRowCandsLt c HB X Y_adh Z_adh qy qzs i2 := by
  unfold clRowCandsLt
  apply Finset.biUnion_subset_biUnion_of_subset_left
  intro x hx
  rw [List.mem_toFinset] at hx ⊢
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj1 : j < i1 := by simp only [List.length_take] at hj; wr_omega
  have hj_len : j < qzs.length := by simp only [List.length_take] at hj; wr_omega
  have h1 : (qzs.take i1)[j]'hj = qzs[j]'hj_len := List.getElem_take
  have h2 : (qzs.take i2)[j]'(by simp only [List.length_take]; wr_omega) = qzs[j]'hj_len := List.getElem_take
  rw [h1, ← h2]
  exact List.getElem_mem _

/-- Candidates accumulated over `qy ∈ qys.take iy` and all `qz ∈ qzs`. -/
noncomputable def clAllCandsLt (c : ℕ) (HB : FinGraph) (X Y_adh Z_adh : Finset ℕ)
    (qys qzs : List (ℕ × FinGraph)) (iy : ℕ) : ClosureState :=
  (qys.take iy).toFinset.biUnion fun qy => clRowCandsLt c HB X Y_adh Z_adh qy qzs qzs.length

lemma clAllCandsLt_zero (c : ℕ) (HB : FinGraph) (X Y_adh Z_adh : Finset ℕ)
    (qys qzs : List (ℕ × FinGraph)) :
    clAllCandsLt c HB X Y_adh Z_adh qys qzs 0 = ∅ := by
  simp [clAllCandsLt]

lemma clAllCandsLt_succ {c : ℕ} {HB : FinGraph} {X Y_adh Z_adh : Finset ℕ}
    {qys qzs : List (ℕ × FinGraph)} {iy : ℕ} (hiy : iy < qys.length) :
    clAllCandsLt c HB X Y_adh Z_adh qys qzs (iy + 1) =
      clAllCandsLt c HB X Y_adh Z_adh qys qzs iy ∪
        clRowCandsLt c HB X Y_adh Z_adh (qys[iy]'hiy) qzs qzs.length := by
  ext q
  simp only [clAllCandsLt, List.take_succ_eq_append_getElem hiy, List.toFinset_append,
    List.toFinset_cons, List.toFinset_nil, Finset.mem_biUnion, Finset.mem_union,
    Finset.mem_insert, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨a, ha | rfl, hqa⟩
    · exact Or.inl ⟨a, ha, hqa⟩
    · exact Or.inr hqa
  · rintro (⟨a, ha, hqa⟩ | hq)
    · exact ⟨a, Or.inl ha, hqa⟩
    · exact ⟨qys[iy]'hiy, Or.inr rfl, hq⟩

lemma clAllCandsLt_subset {c : ℕ} {HB : FinGraph} {X Y_adh Z_adh : Finset ℕ}
    {qys qzs : List (ℕ × FinGraph)} {i1 i2 : ℕ} (hle : i1 ≤ i2) :
    clAllCandsLt c HB X Y_adh Z_adh qys qzs i1 ⊆ clAllCandsLt c HB X Y_adh Z_adh qys qzs i2 := by
  unfold clAllCandsLt
  apply Finset.biUnion_subset_biUnion_of_subset_left
  intro x hx
  rw [List.mem_toFinset] at hx ⊢
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj1 : j < i1 := by simp only [List.length_take] at hj; wr_omega
  have hj_len : j < qys.length := by simp only [List.length_take] at hj; wr_omega
  have h1 : (qys.take i1)[j]'hj = qys[j]'hj_len := List.getElem_take
  have h2 : (qys.take i2)[j]'(by simp only [List.length_take]; wr_omega) = qys[j]'hj_len := List.getElem_take
  rw [h1, ← h2]
  exact List.getElem_mem _

lemma clAllCandsLt_full {c : ℕ} {HB : FinGraph} {X Y_adh Z_adh : Finset ℕ}
    {qys qzs : List (ℕ × FinGraph)} {Ry Rz : ClosureState}
    (hRy : ∀ q, q ∈ qys ↔ q ∈ Ry) (hRz : ∀ q, q ∈ qzs ↔ q ∈ Rz) :
    clAllCandsLt c HB X Y_adh Z_adh qys qzs qys.length =
      closureCandidates c HB.verts X Y_adh Z_adh HB.edges Ry Rz := by
  ext q
  simp only [clAllCandsLt, clRowCandsLt, List.take_length, Finset.mem_biUnion, List.mem_toFinset,
    hRy, hRz, clPairCands_eq_closureCandidates, closureCandidates, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_powerset]
  constructor
  · rintro ⟨qy, hqy, qz, hqz, ⟨⟨⟨qy', qz'⟩, Xset⟩, ⟨⟨⟨rfl, rfl⟩, hXsub⟩, hcard⟩, rfl⟩⟩
    exact ⟨⟨⟨qy', qz'⟩, Xset⟩, ⟨⟨⟨hqy, hqz⟩, hXsub⟩, hcard⟩, rfl⟩
  · rintro ⟨⟨⟨qy, qz⟩, Xset⟩, ⟨⟨⟨hqy, hqz⟩, hXsub⟩, hcard⟩, rfl⟩
    exact ⟨qy, hqy, qz, hqz, ⟨⟨⟨qy, qz⟩, Xset⟩, ⟨⟨⟨rfl, rfl⟩, hXsub⟩, hcard⟩, rfl⟩⟩

lemma candUniqOnClass_mono {X : Finset ℕ} {C₁ C₂ : ClosureState}
    (hsub : C₁ ⊆ C₂) (h : CandUniqOnClass X C₂) : CandUniqOnClass X C₁ :=
  fun q₁ h1 q₂ h2 => h q₁ (hsub h1) q₂ (hsub h2)

lemma clMakeCand_valid {c ell : ℕ} {HB : FinGraph} {X Y_adh Z_adh : Finset ℕ}
    {qy qz : ℕ × FinGraph} {Xset : Finset ℕ}
    (hcard : (Xset ∪ (qy.2.verts \ Y_adh) ∪ (qz.2.verts \ Z_adh)).card ≤ c) :
    ClEntryValid c ell X (clMakeCand HB X Y_adh Z_adh qy qz Xset) := by
  refine ⟨torsoFinGraph_isCanonical _ _ _, Finset.subset_union_right, ?_⟩
  change ((Xset ∪ (qy.2.verts \ Y_adh) ∪ (qz.2.verts \ Z_adh) ∪ X) \ X).card ≤ c
  refine le_trans (Finset.card_le_card ?_) hcard
  intro u hu
  rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
  rcases Finset.mem_union.mp hu1 with h | h
  · exact h
  · exact absurd h hu2

lemma clPairCands_verts_sup {c : ℕ} {HB : FinGraph} {X Y_adh Z_adh : Finset ℕ}
    {qy qz : ℕ × FinGraph} {q : ℕ × FinGraph}
    (hq : q ∈ clPairCands c HB X Y_adh Z_adh qy qz) : X ⊆ q.2.verts := by
  rw [clPairCands_eq_closureCandidates] at hq
  simp only [closureCandidates, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_singleton] at hq
  rcases hq with ⟨_, _, rfl⟩
  exact Finset.subset_union_right

lemma clPairCandsLt_verts_sup {c : ℕ} {HB : FinGraph} {X Y_adh Z_adh : Finset ℕ}
    {qy qz : ℕ × FinGraph} {k : ℕ} {q : ℕ × FinGraph}
    (hq : q ∈ clPairCandsLt c HB X Y_adh Z_adh qy qz k) : X ⊆ q.2.verts := by
  simp only [clPairCandsLt, clMakeCand, Finset.mem_image] at hq
  rcases hq with ⟨_, _, rfl⟩
  exact Finset.subset_union_right

/-- Unified candidate set for `arity = 0` (`init`), `arity = 1` (1-child `trans`), and
`arity ≥ 2` (2-child `trans`). -/
noncomputable def clTargetCands (arity c : ℕ) (HB : FinGraph) (X Y_adh Z_adh : Finset ℕ)
    (Ry Rz : ClosureState) : ClosureState :=
  if arity = 0 then
    closureCandidates c HB.verts X ∅ ∅ HB.edges {(0, ⟨∅, ∅⟩)} {(0, ⟨∅, ∅⟩)}
  else if arity = 1 then
    closureCandidates c HB.verts X Y_adh ∅ HB.edges Ry {(0, ⟨∅, ∅⟩)}
  else
    closureCandidates c HB.verts X Y_adh Z_adh HB.edges Ry Rz

/-- Exact encoding of the single dummy entry `(0, ⟨∅, ∅⟩)` is all zeros. -/
lemma encodeClEntry_empty (c ell : ℕ) :
    encodeClEntry c ell (0, ⟨∅, ∅⟩) = List.replicate (clEntryWords c ell) 0 := by
  have h1 : (∅ : Finset ℕ).sort (· ≤ ·) = [] := by simp
  have h2 : encodeClAdj (clMaxVerts c ell) ⟨∅, ∅⟩ =
      List.replicate (clMaxVerts c ell * clMaxVerts c ell) 0 := by
    apply List.ext_getElem
    · simp [encodeClAdj_length]
    · intro i hi1 hi2
      simp [encodeClAdj, h1]
  unfold encodeClEntry encodeClVerts clEntryWords
  simp only [Finset.card_empty, h1, List.nil_append, List.length_nil, Nat.sub_zero, h2]
  have hzero : [0, 0] = List.replicate 2 0 := rfl
  rw [hzero, ← List.replicate_add, ← List.replicate_add]

lemma encodeClState_empty_singleton (c ell : ℕ) :
    encodeClState c ell [(0, ⟨∅, ∅⟩)] = List.replicate (clEntryWords c ell) 0 := by
  simp [encodeClState, encodeClEntry_empty]

lemma clStateRep_empty_singleton (c ell : ℕ) :
    ClStateRep c ell ∅ [(0, ⟨∅, ∅⟩)] {(0, ⟨∅, ∅⟩)} := by
  refine ⟨by simp, fun q => by simp, fun q hq => ?_⟩
  rw [List.mem_singleton.mp hq]
  exact ⟨fun _ h => absurd h (Finset.notMem_empty _), Finset.empty_subset _, by simp⟩

/-- `arity = 0`: `filterCandidates` of `clTargetCands 0` equals `(closureAutomaton c ell).init BG`. -/
theorem closureAutomaton_init_eq_filterCandidates (c ell : ℕ) (BG : BoundariedGraph)
    (HB : FinGraph) (hV : HB.verts = BG.verts) (hG : HB.toSimpleGraph = BG.G) :
    filterCandidates BG.bnd (clTargetCands 0 c HB BG.bnd ∅ ∅ ∅ ∅) =
      (closureAutomaton c ell).init BG := by
  have hcomb : combinedSimpleGraph ⟨∅, ∅⟩ ⟨∅, ∅⟩ HB.verts HB.edges = BG.G := by
    rw [← hG]
    ext u v
    simp [combinedSimpleGraph, FinGraph.toSimpleGraph]
  have hC : clTargetCands 0 c HB BG.bnd ∅ ∅ ∅ ∅ =
      ((BG.verts \ BG.bnd).powerset.filter fun Y => Y.card ≤ c).image fun Y =>
        (0, torsoFinGraph BG.G BG.verts (Y ∪ BG.bnd)) := by
    ext q
    simp only [clTargetCands, ↓reduceIte, closureCandidates, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨⟨q1, q2⟩, Y⟩, ⟨⟨⟨rfl, rfl⟩, hY⟩, hcard⟩, rfl⟩
      simp only [Finset.empty_sdiff, Finset.union_empty, Finset.empty_union, Finset.card_empty,
        Nat.add_zero] at hcard ⊢
      refine ⟨Y, ⟨hV ▸ hY, hcard⟩, ?_⟩
      rw [hcomb, hV]
    · rintro ⟨Y, ⟨hY, hcard⟩, rfl⟩
      refine ⟨⟨⟨(0, ⟨∅, ∅⟩), (0, ⟨∅, ∅⟩)⟩, Y⟩, ⟨⟨⟨rfl, rfl⟩, hV.symm ▸ hY⟩, ?_⟩, ?_⟩
      · simpa using hcard
      · simp only [Finset.empty_sdiff, Finset.union_empty, Finset.empty_union, Finset.card_empty,
          Nat.add_zero]
        rw [hcomb, hV]
  rw [hC]
  ext q
  simp only [filterCandidates, closureAutomaton, Finset.mem_filter, Finset.mem_image,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨Y, ⟨hY, hYc⟩, rfl⟩, hmin⟩
    refine ⟨Y, ⟨hY, hYc, fun Y' hEq => ?_⟩, rfl⟩
    have hq' := hmin (0, torsoFinGraph BG.G BG.verts (Y' ∪ BG.bnd))
      ⟨Y', ⟨hEq.2.2.2.1, hEq.2.1⟩, rfl⟩ hEq.2.2.2.2
    have hY_sd : (torsoFinGraph BG.G BG.verts (Y ∪ BG.bnd)).verts \ BG.bnd = Y :=
      Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hY hu)).2)
    have hY'_sd : (torsoFinGraph BG.G BG.verts (Y' ∪ BG.bnd)).verts \ BG.bnd = Y' :=
      Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hEq.2.2.2.1 hu)).2)
    rcases hq' with hlt | ⟨_, hlex⟩
    · exact absurd hlt (lt_irrefl 0)
    · rwa [hY_sd, hY'_sd] at hlex
  · rintro ⟨Y, ⟨hY, hYc, hmin⟩, rfl⟩
    refine ⟨⟨Y, ⟨hY, hYc⟩, rfl⟩, ?_⟩
    rintro q' ⟨Y', ⟨hY', hY'c⟩, rfl⟩ hiso
    have hY_sd : (torsoFinGraph BG.G BG.verts (Y ∪ BG.bnd)).verts \ BG.bnd = Y :=
      Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hY hu)).2)
    have hY'_sd : (torsoFinGraph BG.G BG.verts (Y' ∪ BG.bnd)).verts \ BG.bnd = Y' :=
      Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hY' hu)).2)
    right; refine ⟨rfl, ?_⟩
    rw [hY_sd, hY'_sd]
    exact hmin Y' ⟨hYc, hY'c, hY, hY', hiso⟩

/-- `arity = 1`: `filterCandidates` of `clTargetCands 1` equals 1-child `(closureAutomaton c ell).trans`. -/
theorem closureAutomaton_trans1_eq_filterCandidates (c ell : ℕ) (HB : FinGraph)
    (X Y_adh Z_adh : Finset ℕ) (Ry : ClosureState) :
    filterCandidates X (clTargetCands 1 c HB X Y_adh Z_adh Ry ∅) =
      (closureAutomaton c ell).trans HB.verts X Y_adh Z_adh HB.edges Ry none := by
  simp [clTargetCands, closureAutomaton]

/-- `arity = 2`: `filterCandidates` of `clTargetCands 2` equals 2-child `(closureAutomaton c ell).trans`. -/
theorem closureAutomaton_trans2_eq_filterCandidates (c ell : ℕ) (HB : FinGraph)
    (X Y_adh Z_adh : Finset ℕ) (Ry Rz : ClosureState) :
    filterCandidates X (clTargetCands 2 c HB X Y_adh Z_adh Ry Rz) =
      (closureAutomaton c ell).trans HB.verts X Y_adh Z_adh HB.edges Ry (some Rz) := by
  simp [clTargetCands, closureAutomaton]

end ClAutMath


lemma block_prefix_split_ca (p a b : ℕ) (h : a ≤ b) :
    Assn.block p b = Assn.block p a * Assn.block (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by wr_omega, Assn.block_add]

lemma block_pop_one_ca (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [a])

lemma list_block_le_block_ca {p k cap : ℕ} {l : List ℕ}
    (hlen : l.length = k) (hk : k ≤ cap) :
    Assn.list p l * Assn.block (p + k) (cap - k) ≤ Assn.block p cap := by
  rw [block_prefix_split_ca p k cap hk, Assn.le_def]
  rintro s c ⟨s1, s2, c1, c2, hdisj, hunion, hsum, h1, h2⟩
  exact ⟨s1, s2, c1, c2, hdisj, hunion, hsum, Assn.list_le_block hlen s1 c1 h1, h2⟩




section ClFilterSub

/-- Copies elements `bSub[i]` where `mask[i] == 1` into `pXset`, returning the number of copied
elements (`O(kBsub + 1)`). -/
wram_def clFilterSub (pBsub, kBsub, pmask, pXset) {
  out := 0
  i := 0
  while i < kBsub {
    m := mem[pmask + i]
    if m == 1 {
      v := mem[pBsub + i]
      mem[pXset + out] := v
      out := out + 1
    }
    i := i + 1
  }
  return out
}

def clFilterSubSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (bSub, mask, cap) args =>
    ⨆ (pBsub : ℕ) (pmask : ℕ) (pXset : ℕ),
      ⌜args = [pBsub, bSub.length, pmask, pXset] ∧
        mask.length = bSub.length ∧ bSub.length ≤ cap ∧ cap + 16 < 2 ^ ws⌝ *
      Assn.list pBsub bSub * Assn.list pmask mask * Assn.block pXset cap
  post := fun (bSub, mask, cap) args outLen =>
    ⨆ (pBsub : ℕ) (pmask : ℕ) (pXset : ℕ),
      let res := clMaskList bSub mask
      ⌜args = [pBsub, bSub.length, pmask, pXset] ∧ outLen = res.length⌝ *
      Assn.list pBsub bSub * Assn.list pmask mask *
      Assn.list pXset res * Assn.block (pXset + res.length) (cap - res.length)

private irreducible_def ClFilterSubInv (bSub mask : List ℕ) (i : ℕ) (acc : List ℕ) : Prop :=
  i ≤ bSub.length ∧ acc = clMaskList (bSub.take i) (mask.take i)

theorem clFilterSub_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clFilterSub) :
    Meets ws prog f ((clFilterSubSpec ws).withCost fun (bSub, _, _) _ => 60 * bSub.length + 40) := by
  sep_enter ⟨bSub, mask, cap⟩ with hmlen hcap hws
  sep_apply (show Assn.block pXset cap =
    ⨆ initO : List ℕ, ⌜initO.length = cap⌝ * Assn.list pXset initO from rfl)
  sep_words
  have hcap_end : cap > 0 → pXset + cap ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pXset) h)
  sep_apply (show Assn.block pXset cap =
    Assn.list pXset ([] : List ℕ) * Assn.block (pXset + ([] : List ℕ).length) (cap - ([] : List ℕ).length) from by simp)
  sep_step -- out := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pBsub, bSub.length, pmask, pXset, st.2.1.length, st.1, st.2.2.1, st.2.2.2],
      ClFilterSubInv bSub mask st.1 st.2.1,
      60 * (bSub.length - st.1) + 12,
      [Assn.list pBsub bSub, Assn.list pmask mask,
       Assn.list pXset st.2.1,
       Assn.block (pXset + st.2.1.length) (cap - st.2.1.length)]⟩ : SInv))
    (fun st => bSub.length - st.1)
    from (0, [], 0, 0)
    with ⟨i, acc, m0, v0⟩
  · rw [ClFilterSubInv_def] at hinv
    rcases hinv with ⟨hi_le, hacc_eq⟩
    have hi_lt : i < bSub.length := by wr_omega
    have hi_m : i < mask.length := by wr_omega
    have hacc_len : acc.length ≤ i := by
      rw [hacc_eq]
      exact le_trans (clMaskList_length_le _ _) (by simp)
    have hpB_i : pBsub + i < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpm_i : pmask + i < 2 ^ ws := by
      have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    sep_step -- m := mem[pmask + i]
    sep_step -- if m == 1
    · have hpX_o : pXset + acc.length < 2 ^ ws := by have := hcap_end (by wr_omega); wr_omega
      have hout1_ws : acc.length + 1 < 2 ^ ws := by wr_omega
      sep_step -- seq_assoc
      sep_step -- v := mem[pBsub + i]
      sep_step -- seq_assoc
      sep_apply (block_pop_one_ca (pXset + acc.length) (cap - acc.length) (by wr_omega))
      sep_step -- mem[pXset + out] := v
      sep_apply (show Assn.list pXset acc * Assn.list (pXset + acc.length) [bSub[i]'hi_lt] =
        Assn.list pXset (acc ++ [bSub[i]'hi_lt]) from (Assn.list_append _ _ _).symm)
      sep_apply (show Assn.block (pXset + acc.length + 1) (cap - acc.length - 1) =
        Assn.block (pXset + (acc ++ [bSub[i]'hi_lt]).length) (cap - (acc ++ [bSub[i]'hi_lt]).length) from by
        simp [Nat.add_assoc, Nat.sub_sub])
      sep_step -- out := out + 1
      have hinv' : ClFilterSubInv bSub mask (i + 1) (acc ++ [bSub[i]'hi_lt]) := by
        rw [ClFilterSubInv_def]
        refine ⟨by wr_omega, ?_⟩
        rw [clMaskList_take_succ hi_lt hi_m, hacc_eq]; simp only [hcond_1, ↓reduceIte]
      sep_step -- i := i + 1
    · sep_step -- skip
      have hinv' : ClFilterSubInv bSub mask (i + 1) acc := by
        rw [ClFilterSubInv_def]
        refine ⟨by wr_omega, ?_⟩
        rw [clMaskList_take_succ hi_lt hi_m, hacc_eq]; simp only [hcond_1, ↓reduceIte, List.append_nil]
      sep_step -- i := i + 1
  · rw [ClFilterSubInv_def] at hinv
    rcases hinv with ⟨hi_le, hacc_eq⟩
    have hi_eq : i = bSub.length := by wr_omega
    subst hi_eq
    have hacc_full : acc = clMaskList bSub mask := by
      rw [hacc_eq, List.take_length, ← hmlen, List.take_length]
    subst hacc_full
    sep_step -- return out
  · rw [ClFilterSubInv_def]; exact ⟨by wr_omega, by simp [clMaskList]⟩


end ClFilterSub

end MinorDecomp.Dyn
