module

public import MinorDecomp.Lean.LocalSearchMarks
import MinorDecomp.Wram.FastArithHook

/-!
# Why trying every 3-way split of the boundary works (Korhonen, Lemma 7.1)

Korhonen's proof of Lemma 7.1 (`lem:algffwlpre`) finds a bipartition
`(B₁, B₂)` of `A` with `λ(B₁) ≤ b₁` and `λ(B₂) ≤ b₂` by trying each split of `bd(A)` into `Y₁`
(only on side 1), `Y₂` (only on side 2) and `Y₀` (on both sides), and running a flow from `Y₁` to
`Y₂` in `G* - Y₀`. The boundary vertices are given by their numbers `I` in `G*`, and a split by
digits `D` (see `LocalSearchMarks.lean`). This file proves the two directions.

* `ls_split_sound`: if the flow, asked for `lsFlowK` paths, returns a separator, then the hyperedges
  whose vertices all lie in the reachable side or in `Y₀` form a valid `B₁`.
* `ls_split_complete`: if a valid bipartition exists, then for some split every answer of the flow
  is a separator. The reason is that both `Y₁` and the middle part `S₀` of the bipartition
  separate `Y₁` from `Y₂`, so fewer than `lsFlowK` disjoint paths exist.

It also proves the facts about counting in base 3 that the loop over all splits uses
(`lsOdo_succ`, `ofDigits_replicate_two`).
-/

@[expose] public section

namespace MinorDecomp

open HGraph

variable {G : HGraph ℕ ℕ} {A : Finset ℕ} {H : Graph} {vertOf idxOf : ℕ → ℕ} {I : List ℕ}

lemma getD_inj_of_nodup {I : List ℕ} (hI : I.Nodup) {s t : ℕ} (hs : s < I.length)
    (ht : t < I.length) (h : I.getD s 0 = I.getD t 0) : s = t := by
  rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] at h
  exact (List.Nodup.getElem_inj_iff hI).mp h

lemma mem_iff_exists_getD {I : List ℕ} {v : ℕ} : v ∈ I ↔ ∃ t < I.length, I.getD t 0 = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, List.getD_eq_getElem _ _ ht⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (List.getD_eq_getElem _ _ ht).symm⟩

/-- The three parts of a split cover the numbers in `I`. -/
lemma lsPartSet_union {D : List ℕ} (hD3 : ∀ t < I.length, D.getD t 0 < 3) :
    lsPartSet I D 0 I.length ∪ lsPartSet I D 1 I.length ∪ lsPartSet I D 2 I.length =
      I.toFinset := by
  ext v
  simp only [Finset.mem_union, mem_lsPartSet, List.mem_toFinset, mem_iff_exists_getD]
  constructor
  · rintro ((⟨t, ht, _, hv⟩ | ⟨t, ht, _, hv⟩) | ⟨t, ht, _, hv⟩) <;> exact ⟨t, ht, hv⟩
  · rintro ⟨t, ht, hv⟩
    have := hD3 t ht
    rcases (by wr_omega : D.getD t 0 = 0 ∨ D.getD t 0 = 1 ∨ D.getD t 0 = 2) with h | h | h
    · exact Or.inl (Or.inl ⟨t, ht, h, hv⟩)
    · exact Or.inl (Or.inr ⟨t, ht, h, hv⟩)
    · exact Or.inr ⟨t, ht, h, hv⟩

/-- Different digits give disjoint parts, since the numbers in `I` are distinct. -/
lemma lsPartSet_disjoint (hI : I.Nodup) (D : List ℕ) {a b : ℕ} (hab : a ≠ b) :
    Disjoint (lsPartSet I D a I.length) (lsPartSet I D b I.length) := by
  rw [Finset.disjoint_left]
  intro v hva hvb
  obtain ⟨s, hs, hsa, rfl⟩ := mem_lsPartSet.mp hva
  obtain ⟨t, ht, htb, hv⟩ := mem_lsPartSet.mp hvb
  have := getD_inj_of_nodup hI ht hs hv
  subst this
  exact hab (hsa.symm.trans htb)

lemma card_lsPartSet_full (hI : I.Nodup) (D : List ℕ) (c : ℕ) :
    (lsPartSet I D c I.length).card = lsPartCount D c I.length :=
  card_lsPartSet (by rw [List.take_length]; exact hI) le_rfl c

/-- **Soundness of one split.** If the flow on `G* - Y₀` from `Y₁` to `Y₂`, asked for
`k = lsFlowK …` paths, returns a separator `S` with reachable side `A_side`, then the hyperedges of
`A` whose vertices all lie in `A_side ∪ Y₀` form a set `B₁` with `λ(B₁) ≤ b₁` and
`λ(A \ B₁) ≤ b₂`. -/
theorem ls_split_sound (hA : A ⊆ G.edges) (hP : PrimalGraphOf G A H vertOf idxOf)
    (hI : I.Nodup) (hIset : I.toFinset = (G.bd A).image idxOf) {D : List ℕ}
    (hD3 : ∀ t < I.length, D.getD t 0 < 3) {b₁ b₂ : ℕ} {out : List ℕ}
    (hans : Flow.IsDisjointPathsAnswer H
      ((Finset.range H.n \ lsPartSet I D 2 I.length : Finset ℕ) : Set ℕ)
      (lsPartSet I D 0 I.length : Set ℕ) (lsPartSet I D 1 I.length : Set ℕ)
      (lsFlowK b₁ b₂ I.length (lsPartCount D 2 I.length) (lsPartCount D 0 I.length)
        (lsPartCount D 1 I.length)) out)
    (hhead : out.headD 0 = 1) :
    ∃ S A_side : List ℕ, out = 1 :: encList S ++ encList A_side ∧ (∀ v ∈ A_side, v < H.n) ∧
      let B₁ := A.filter fun e => (G.inc e).image idxOf ⊆ A_side.toFinset ∪ lsPartSet I D 2 I.length
      B₁ ∪ (A \ B₁) = A ∧ Disjoint B₁ (A \ B₁) ∧ G.lam B₁ ≤ b₁ ∧ G.lam (A \ B₁) ≤ b₂ := by
  rcases hans with ⟨ps, _, _, hout⟩ | ⟨S, A_side, hSnd, _, hSlt, _, _, hReach, hout⟩
  · rw [hout] at hhead; simp at hhead
  refine ⟨S, A_side, hout, fun v hv => ?_, ?_⟩
  · have hv' := hReach.2.1 (show v ∈ {v | v ∈ A_side} from hv)
    simp only [Finset.coe_sdiff, Finset.coe_range, Set.mem_sdiff, Set.mem_Iio] at hv'
    exact hv'.1
  have hk : 0 < lsFlowK b₁ b₂ I.length (lsPartCount D 2 I.length) (lsPartCount D 0 I.length)
      (lsPartCount D 1 I.length) := by wr_omega
  have hc := card_lsPartSet_full hI D
  have hSc : S.toFinset.card = S.length := List.toFinset_card_of_nodup hSnd
  have hSset : ({v | v ∈ S} : Set ℕ) = (S.toFinset : Set ℕ) := by ext; simp
  have hAset : ({v | v ∈ A_side} : Set ℕ) = (A_side.toFinset : Set ℕ) := by ext; simp
  rw [hSset, hAset] at hReach
  have hsub : lsPartSet I D 0 I.length ∪ lsPartSet I D 1 I.length ∪ lsPartSet I D 2 I.length =
      (G.bd A).image idxOf := by rw [lsPartSet_union hD3, hIset]
  unfold lsFlowK at hk hSlt
  split_ifs at hk hSlt with hle
  · have hb₁ : (lsPartSet I D 0 I.length).card + (lsPartSet I D 2 I.length).card +
        S.toFinset.card ≤ b₁ := by
      rw [hc, hc, hSc]; wr_omega
    have hb₂ : (lsPartSet I D 1 I.length).card + (lsPartSet I D 2 I.length).card +
        S.toFinset.card ≤ b₂ := by
      rw [hc, hc, hSc]; wr_omega
    exact bipartition_of_disjointPaths_sep hA hP hsub (lsPartSet_disjoint hI D (by wr_omega))
      (lsPartSet_disjoint hI D (by wr_omega)) (lsPartSet_disjoint hI D (by wr_omega)) hReach hb₁ hb₂
  · wr_omega

/-- The digits of the split given by three disjoint sets covering `I`. -/
def lsDigitsOf (I : List ℕ) (Y₁ Y₂ : Finset ℕ) : List ℕ :=
  (List.range I.length).map fun t => if I.getD t 0 ∈ Y₁ then 0 else if I.getD t 0 ∈ Y₂ then 1 else 2

lemma getD_lsDigitsOf {Y₁ Y₂ : Finset ℕ} {t : ℕ} (ht : t < I.length) :
    (lsDigitsOf I Y₁ Y₂).getD t 0 =
      if I.getD t 0 ∈ Y₁ then 0 else if I.getD t 0 ∈ Y₂ then 1 else 2 := by
  simp [lsDigitsOf, List.getD_eq_getElem?_getD, ht]

/-- **Completeness.** If `A` has a bipartition `(B₁, B₂)` with `λ(B₁) ≤ b₁` and `λ(B₂) ≤ b₂`, then
some split asks for a positive number of paths and every answer of the flow is a separator. -/
theorem ls_split_complete (hA : A ⊆ G.edges) (hP : PrimalGraphOf G A H vertOf idxOf)
    (hI : I.Nodup) (hIset : I.toFinset = (G.bd A).image idxOf) {B₁ B₂ : Finset ℕ}
    (hu : B₁ ∪ B₂ = A) (hdisj : Disjoint B₁ B₂) {b₁ b₂ : ℕ} (hb₁ : G.lam B₁ ≤ b₁)
    (hb₂ : G.lam B₂ ≤ b₂) :
    ∃ D : List ℕ, D.length = I.length ∧ (∀ t < I.length, D.getD t 0 < 3) ∧
      0 < lsFlowK b₁ b₂ I.length (lsPartCount D 2 I.length) (lsPartCount D 0 I.length)
        (lsPartCount D 1 I.length) ∧
      ∀ out, Flow.IsDisjointPathsAnswer H
        ((Finset.range H.n \ lsPartSet I D 2 I.length : Finset ℕ) : Set ℕ)
        (lsPartSet I D 0 I.length : Set ℕ) (lsPartSet I D 1 I.length : Set ℕ)
        (lsFlowK b₁ b₂ I.length (lsPartCount D 2 I.length) (lsPartCount D 0 I.length)
          (lsPartCount D 1 I.length)) out → out.headD 0 = 1 := by
  obtain ⟨Y₁, Y₂, Y₀, S₀, hY, hd12, hd10, hd20, hSep, hl₁, hl₂⟩ :=
    exists_threeWayPartition_of_bipartition hA hu hdisj hP
  wr_set D := lsDigitsOf I Y₁ Y₂
  have hIY : ∀ v, v ∈ Y₁ ∪ Y₂ ∪ Y₀ ↔ ∃ t < I.length, I.getD t 0 = v := fun v => by
    rw [hY, ← hIset, List.mem_toFinset, mem_iff_exists_getD]
  have hpart : ∀ c v, v ∈ lsPartSet I D c I.length ↔
      ∃ t < I.length, I.getD t 0 = v ∧ D.getD t 0 = c := fun c v => by
    rw [mem_lsPartSet]
    exact ⟨fun ⟨t, ht, h1, h2⟩ => ⟨t, ht, h2, h1⟩, fun ⟨t, ht, h1, h2⟩ => ⟨t, ht, h2, h1⟩⟩
  have hY1 : lsPartSet I D 0 I.length = Y₁ := by
    ext v
    rw [hpart]
    constructor
    · rintro ⟨t, ht, rfl, hd⟩
      rw [getD_lsDigitsOf ht] at hd
      split_ifs at hd with h1
      simp_all
    · intro hv
      obtain ⟨t, ht, rfl⟩ := (hIY v).mp (by simp [hv])
      exact ⟨t, ht, rfl, by rw [getD_lsDigitsOf ht, ite_eq_left hv]⟩
  have hY2 : lsPartSet I D 1 I.length = Y₂ := by
    ext v
    rw [hpart]
    constructor
    · rintro ⟨t, ht, rfl, hd⟩
      rw [getD_lsDigitsOf ht] at hd
      split_ifs at hd with h1 h2 <;> simp_all
    · intro hv
      obtain ⟨t, ht, rfl⟩ := (hIY v).mp (by simp [hv])
      have h1 : I.getD t 0 ∉ Y₁ := Finset.disjoint_right.mp hd12 hv
      exact ⟨t, ht, rfl, by rw [getD_lsDigitsOf ht, ite_eq_right h1, ite_eq_left hv]⟩
  have hY0 : lsPartSet I D 2 I.length = Y₀ := by
    ext v
    rw [hpart]
    constructor
    · rintro ⟨t, ht, rfl, hd⟩
      rw [getD_lsDigitsOf ht] at hd
      by_cases h1 : I.getD t 0 ∈ Y₁
      · rw [ite_eq_left h1] at hd; wr_omega
      by_cases h2 : I.getD t 0 ∈ Y₂
      · rw [ite_eq_right h1, ite_eq_left h2] at hd; wr_omega
      have hin := (hIY (I.getD t 0)).mpr ⟨t, ht, rfl⟩
      simp only [Finset.mem_union] at hin
      tauto
    · intro hv
      obtain ⟨t, ht, rfl⟩ := (hIY v).mp (by simp [hv])
      have h1 : I.getD t 0 ∉ Y₁ := Finset.disjoint_right.mp hd10 hv
      have h2 : I.getD t 0 ∉ Y₂ := Finset.disjoint_right.mp hd20 hv
      exact ⟨t, ht, rfl, by rw [getD_lsDigitsOf ht, ite_eq_right h1, ite_eq_right h2]⟩
  have hc0 := card_lsPartSet_full hI D 2
  have hc1 := card_lsPartSet_full hI D 0
  have hc2 := card_lsPartSet_full hI D 1
  rw [hY0] at hc0; rw [hY1] at hc1; rw [hY2] at hc2
  have hY1le : Y₁.card ≤ I.length := by
    rw [hc1]; exact lsPartCount_le D 0 I.length
  have hpos : 0 < lsFlowK b₁ b₂ I.length (lsPartCount D 2 I.length) (lsPartCount D 0 I.length)
      (lsPartCount D 1 I.length) := by
    unfold lsFlowK; rw [ite_eq_left (by wr_omega)]; wr_omega
  refine ⟨D, by simp [D, lsDigitsOf], fun t ht => by
    rw [getD_lsDigitsOf ht]; split_ifs <;> wr_omega, hpos, fun out hans => ?_⟩
  rw [hY0, hY1, hY2] at hans
  rcases Flow.isDisjointPathsAnswer_menger_in hans with
    ⟨ps, _, _, hPaths, _⟩ | ⟨S, A_side, _, _, _, _, _, _, hout⟩
  · exfalso
    have h1 := Graph.card_le_of_disjointPathsIn_and_separatorIn hPaths hSep
    have hY1sep : H.IsSeparatorIn (Finset.range H.n \ Y₀) Y₁ Y₂ Y₁ := by
      refine ⟨fun v hv => ?_, fun u hu v _ p _ _ => ⟨u, p.start_mem_support, hu⟩⟩
      have hvb : v ∈ (G.bd A).image idxOf := by rw [← hY]; simp [hv]
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hvb
      rw [Finset.mem_sdiff, Finset.mem_range]
      exact ⟨hP.idx_lt x (G.bd_subset_edgeVerts hA hx), Finset.disjoint_left.mp hd10 hv⟩
    have h2 := Graph.card_le_of_disjointPathsIn_and_separatorIn hPaths hY1sep
    unfold lsFlowK at h1 h2
    rw [ite_eq_left (by wr_omega)] at h1 h2
    wr_omega
  · rw [hout]; rfl

/-! ## Counting in base 3 -/

/-- The value of the all-`2` digit list of length `β` is `3^β - 1`. -/
lemma ofDigits_replicate_two (β : ℕ) : Nat.ofDigits 3 (List.replicate β 2) + 1 = 3 ^ β := by
  induction β with
  | zero => simp
  | succ β ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    wr_omega

/-- Incrementing the digit at place `j` after `j` digits `2` (which become `0`) adds `1`. -/
lemma lsOdo_succ (j d : ℕ) (rest : List ℕ) :
    Nat.ofDigits 3 (List.replicate j 0 ++ (d + 1) :: rest) =
      Nat.ofDigits 3 (List.replicate j 2 ++ d :: rest) + 1 := by
  rw [Nat.ofDigits_append, Nat.ofDigits_append, List.length_replicate, List.length_replicate]
  have h0 : Nat.ofDigits 3 (List.replicate j 0) = 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]
  have h2 := ofDigits_replicate_two j
  rw [h0, Nat.ofDigits_cons, Nat.ofDigits_cons]
  obtain ⟨q, hq⟩ : ∃ q, Nat.ofDigits 3 (List.replicate j 2) = q := ⟨_, rfl⟩
  rw [hq] at h2 ⊢
  rw [← h2]
  ring

end MinorDecomp
