module

public import MinorDecomp.Wall.FlatTransAlgoColumnLabels
public import MinorDecomp.Wall.FlatTransAlgoNativeNoLinkage
public import MinorDecomp.Wall.FlatTransAlgoSubregionNoLinkage
public import MinorDecomp.Wall.FlatTransAlgoCutColumns
public import MinorDecomp.Wall.FlatTransAlgoForestLoop
public import MinorDecomp.Wram.ComponentsOff
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical verification of the two-pass Word-RAM jump elimination (`[GSW, Lemma 6.6]`)

This file proves the pure soundness of the native Word-RAM two-pass jump elimination used in
`[GSW, Lemma 7.1]` (`find_flat_transaction`):

1. **Pass 1 preconditions (`flatPass1_pre`):** on `H₁ = inducedGraph S.graph M_CI0` with gathered
   column labels `labels₁`, all preconditions of `flatForestSearchSpec` hold, including the
   no-linkage condition for `q = p ^ 3` (`D.flatNative_no_family_linkage`).
2. **Pass 2 preconditions (`flatPass2_pre`):** lifting Pass 1's cut `Z₁` through `origV₁`,
   deleting `Z₁` from `M_CI0`, and renumbering the `w_sub` unblocked columns via `flatSurvColMap`
   satisfies all preconditions of `flatForestSearchSpec` on `H₂ = inducedGraph S.graph M_CI0_1`
   (`D.flatNativeSubregion_no_family_linkage` + `flatForest_cut_disjoint_unblocked`).
3. **Pass 3 (`𝒴₃` via `compOff`) and full postcondition (`flatJumpElim_post`):** running `compOff`
   on `H₃ = inducedGraph S.graph (M_CI0 \ (Z₁ ∪ Z₂))` off the surviving columns `X_rem`, marking
   every column in `N_comp(c)` for components `c` hit by `⋃_{i ∈ 𝒴₁} innerHVerts i`, produces
   `Z = Z₁ ∪ Z₂` (`|Z| < 8 p^3`, `Z ⊆ CI0.verts`) and `𝒴` (`|𝒴| < 96 p^3`) such that:
   - every `i ∉ 𝒴` has `D.innerHVerts i` and `(D.pO i).verts` disjoint from `Z`;
   - every `Z`-avoiding `D.innerHVerts`-jump `J` in `CI0` between `SeqIndep i₁ i₂` satisfies
     `i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴`.
-/

namespace MinorDecomp.Wall

open MinorDecomp.Wram

@[expose] public section

/-! ## Pure array models matching the Word-RAM helper loops -/

/-- Lift a native vertex mask `mask` on `inducedGraph G base` back to `0 .. n - 1` via `origV`. -/
def flatLiftMaskPrefix (n : ℕ) (origV mask : List ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | i + 1 =>
    let prev := flatLiftMaskPrefix n origV mask i
    if mask.getD i 0 ≠ 0 then prev.set (origV.getD i 0) 1 else prev

def flatLiftMask (n : ℕ) (origV mask : List ℕ) : List ℕ :=
  flatLiftMaskPrefix n origV mask origV.length

theorem flatLiftMaskPrefix_length (n : ℕ) (origV mask : List ℕ) (k : ℕ) :
    (flatLiftMaskPrefix n origV mask k).length = n := by
  induction k with
  | zero => simp [flatLiftMaskPrefix]
  | succ k ih => simp only [flatLiftMaskPrefix]; split_ifs <;> simp [ih]

theorem flatLiftMask_length (n : ℕ) (origV mask : List ℕ) :
    (flatLiftMask n origV mask).length = n :=
  flatLiftMaskPrefix_length n origV mask origV.length

theorem flatLiftMaskPrefix_getD_ne_zero_iff (n : ℕ) (origV mask : List ℕ) (k : ℕ)
    (hbound : ∀ i < k, origV.getD i 0 < n) {v : ℕ} (hv : v < n) :
    (flatLiftMaskPrefix n origV mask k).getD v 0 ≠ 0 ↔
      ∃ i < k, mask.getD i 0 ≠ 0 ∧ origV.getD i 0 = v := by
  induction k with
  | zero =>
    rw [flatLiftMaskPrefix, List.getD_replicate 0 hv]; simp
  | succ k ih =>
    simp only [flatLiftMaskPrefix]
    have hlen := flatLiftMaskPrefix_length n origV mask k
    have hbk : ∀ i < k, origV.getD i 0 < n := fun i hi => hbound i (by wr_omega)
    split_ifs with hm
    · by_cases heq : origV.getD k 0 = v
      · rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hv),
          List.getElem_set_self]
        exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, hm, heq⟩, fun _ => one_ne_zero⟩
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hv),
          List.getElem_set_ne heq, ← List.getD_eq_getElem _ 0 (by wr_omega), ih hbk]
        constructor
        · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by wr_omega, h1, h2⟩
        · rintro ⟨i, hi, h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact ⟨i, hlt, h1, h2⟩
          · exact (heq h2).elim
    · rw [ih hbk]
      constructor
      · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by wr_omega, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact ⟨i, hlt, h1, h2⟩
        · exact (hm h1).elim

theorem flatLiftMask_getD_ne_zero_iff (n : ℕ) (origV mask : List ℕ)
    (hbound : ∀ i < origV.length, origV.getD i 0 < n) {v : ℕ} (hv : v < n) :
    (flatLiftMask n origV mask).getD v 0 ≠ 0 ↔
      ∃ i < origV.length, mask.getD i 0 ≠ 0 ∧ origV.getD i 0 = v :=
  flatLiftMaskPrefix_getD_ne_zero_iff n origV mask origV.length hbound hv

/-- Set difference `a \ b` of two vertex mark arrays (`n` words). -/
def flatDiffMask (n : ℕ) (a b : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => if a.getD i.1 0 ≠ 0 ∧ b.getD i.1 0 = 0 then 1 else 0

theorem flatDiffMask_length (n : ℕ) (a b : List ℕ) : (flatDiffMask n a b).length = n := by
  simp [flatDiffMask]

theorem flatDiffMask_getD_ne_zero_iff (n : ℕ) (a b : List ℕ) {v : ℕ} (hv : v < n) :
    (flatDiffMask n a b).getD v 0 ≠ 0 ↔ a.getD v 0 ≠ 0 ∧ b.getD v 0 = 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [flatDiffMask, hv])]
  simp only [flatDiffMask, List.getElem_ofFn]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · exact ⟨fun hc => (hc rfl).elim, fun hp => (h hp).elim⟩

/-- Union `a ∪ b` of two vertex mark arrays (`n` words). -/
def flatUnionMask (n : ℕ) (a b : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => if a.getD i.1 0 ≠ 0 ∨ b.getD i.1 0 ≠ 0 then 1 else 0

theorem flatUnionMask_length (n : ℕ) (a b : List ℕ) : (flatUnionMask n a b).length = n := by
  simp [flatUnionMask]

theorem flatUnionMask_getD_ne_zero_iff (n : ℕ) (a b : List ℕ) {v : ℕ} (hv : v < n) :
    (flatUnionMask n a b).getD v 0 ≠ 0 ↔ a.getD v 0 ≠ 0 ∨ b.getD v 0 ≠ 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [flatUnionMask, hv])]
  simp only [flatUnionMask, List.getElem_ofFn]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · exact ⟨fun hc => (hc rfl).elim, fun hp => (h hp).elim⟩

/-- Number of unblocked columns `< k` in `blocked`. -/
def flatSurvCount (blocked : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => flatSurvCount blocked k + if blocked.getD k 0 = 0 then 1 else 0

theorem flatSurvCount_mono (blocked : List ℕ) {a b : ℕ} (h : a ≤ b) :
    flatSurvCount blocked a ≤ flatSurvCount blocked b := by
  induction b with
  | zero =>
    have ha : a = 0 := by wr_omega
    subst ha; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (ih (by wr_omega)).trans (Nat.le_add_right _ _)

theorem flatSurvCount_strict_of_zero (blocked : List ℕ) {a b : ℕ} (hab : a < b)
    (ha : blocked.getD a 0 = 0) :
    flatSurvCount blocked a < flatSurvCount blocked b := by
  have h1 : flatSurvCount blocked a + 1 = flatSurvCount blocked (a + 1) := by
    rw [flatSurvCount, ite_eq_left ha]
  have h2 := flatSurvCount_mono blocked (show a + 1 ≤ b by wr_omega)
  wr_omega

theorem flatSurvCount_eq_card_filter (blocked : List ℕ) (w : ℕ) :
    flatSurvCount blocked w =
      ((Finset.univ : Finset (Fin w)).filter fun j => blocked.getD j.1 0 = 0).card := by
  induction w with
  | zero => simp [flatSurvCount]
  | succ w ih =>
    simp only [flatSurvCount, ih]
    let f : Fin w → Fin (w + 1) := Fin.castSucc
    have hf : Function.Injective f := Fin.castSucc_injective w
    let S0 := ((Finset.univ : Finset (Fin w)).filter fun j => blocked.getD j.1 0 = 0).image f
    have hcard0 : S0.card = ((Finset.univ : Finset (Fin w)).filter fun j => blocked.getD j.1 0 = 0).card :=
      Finset.card_image_of_injective _ hf
    let S1 := (Finset.univ : Finset (Fin (w + 1))).filter fun j => blocked.getD j.1 0 = 0
    have hnot : (Fin.last w) ∉ S0 := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have := congrArg Fin.val hj; simp [f] at this; wr_omega
    split_ifs with hz
    · have heq : S1 = insert (Fin.last w) S0 := by
        ext j; simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hj
          by_cases hlast : j.1 = w
          · left; exact Fin.ext hlast
          · right; refine ⟨⟨j.1, by wr_omega⟩, hj, Fin.ext rfl⟩
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact hz
          · exact hk
      change _ + 1 = S1.card
      rw [heq, Finset.card_insert_of_notMem hnot, hcard0]
    · have heq : S1 = S0 := by
        ext j; simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj
          have hne : j.1 ≠ w := fun h => hz (h ▸ hj)
          exact ⟨⟨j.1, by wr_omega⟩, hj, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
      change _ + 0 = S1.card
      rw [heq, hcard0, Nat.add_zero]

theorem flatSurvCount_add_blocked (blocked : List ℕ) (w : ℕ) :
    flatSurvCount blocked w +
      ((Finset.univ : Finset (Fin w)).filter fun j => blocked.getD j.1 0 ≠ 0).card = w := by
  rw [flatSurvCount_eq_card_filter]
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin w)).filter fun j => blocked.getD j.1 0 = 0)
      ((Finset.univ : Finset (Fin w)).filter fun j => blocked.getD j.1 0 ≠ 0) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
  have hunion :
      ((Finset.univ : Finset (Fin w)).filter fun j => blocked.getD j.1 0 = 0) ∪
      ((Finset.univ : Finset (Fin w)).filter fun j => blocked.getD j.1 0 ≠ 0) = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact eq_or_ne _ _
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Column renumbering map `0 .. w - 1`: maps the `k`-th unblocked column to `k + 1`, and blocked
columns to `0`. -/
def flatSurvColMap (w : ℕ) (blocked : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin w => if blocked.getD i.1 0 = 0 then flatSurvCount blocked i.1 + 1 else 0

theorem flatSurvColMap_length (w : ℕ) (blocked : List ℕ) : (flatSurvColMap w blocked).length = w := by
  simp [flatSurvColMap]

theorem flatSurvColMap_getD (w : ℕ) (blocked : List ℕ) {i : ℕ} (hi : i < w) :
    (flatSurvColMap w blocked).getD i 0 =
      if blocked.getD i 0 = 0 then flatSurvCount blocked i + 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [flatSurvColMap, hi])]
  simp [flatSurvColMap]

theorem flatSurvColMap_le (w : ℕ) (blocked : List ℕ) {i : ℕ} (hi : i < w) :
    (flatSurvColMap w blocked).getD i 0 ≤ flatSurvCount blocked w := by
  rw [flatSurvColMap_getD w blocked hi]
  split_ifs with hz
  · have := flatSurvCount_strict_of_zero blocked hi hz; wr_omega
  · wr_omega

/-- Existence of the strictly monotone enumeration `f₁ : Fin w_sub → Fin w` of unblocked columns
inverting `flatSurvColMap w blocked`. -/
theorem flatSurvColMap_exists_strictMono (w : ℕ) (blocked : List ℕ) :
    ∃ f₁ : Fin (flatSurvCount blocked w) → Fin w,
      StrictMono f₁ ∧
      (∀ k, blocked.getD (f₁ k).1 0 = 0) ∧
      (∀ (i : Fin w) (k : Fin (flatSurvCount blocked w)),
        (flatSurvColMap w blocked).getD i.1 0 = k.1 + 1 ↔ i = f₁ k) ∧
      (∀ i : Fin w, blocked.getD i.1 0 = 0 → ∃ k, f₁ k = i) := by
  classical
  have hex : ∀ k : Fin (flatSurvCount blocked w),
      ∃ i : Fin w, blocked.getD i.1 0 = 0 ∧ flatSurvCount blocked i.1 = k.1 := by
    intro k
    have haux : ∀ m ≤ w, k.1 < flatSurvCount blocked m →
        ∃ i < m, blocked.getD i 0 = 0 ∧ flatSurvCount blocked i = k.1 := by
      intro m
      induction m with
      | zero => intro _ h; simp [flatSurvCount] at h
      | succ m ih =>
        intro hm hlt
        simp only [flatSurvCount] at hlt
        split_ifs at hlt with hz
        · by_cases hkm : k.1 < flatSurvCount blocked m
          · obtain ⟨i, hi, h1, h2⟩ := ih (by wr_omega) hkm
            exact ⟨i, by wr_omega, h1, h2⟩
          · exact ⟨m, Nat.lt_succ_self m, hz, by wr_omega⟩
        · obtain ⟨i, hi, h1, h2⟩ := ih (by wr_omega) (by wr_omega)
          exact ⟨i, by wr_omega, h1, h2⟩
    obtain ⟨i, hi, h1, h2⟩ := haux w le_rfl k.2
    exact ⟨⟨i, hi⟩, h1, h2⟩
  choose f₁ hf₁_z hf₁_c using hex
  have hf₁_mono : StrictMono f₁ := by
    intro a b hab
    by_contra hnot
    have hle : (f₁ b).1 ≤ (f₁ a).1 := by wr_omega
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · have := hf₁_c a; have := hf₁_c b; rw [heq] at this; have : a.1 < b.1 := hab; wr_omega
    · have hst := flatSurvCount_strict_of_zero blocked hlt (hf₁_z b)
      rw [hf₁_c b, hf₁_c a] at hst
      have : a.1 < b.1 := hab; wr_omega
  refine ⟨f₁, hf₁_mono, hf₁_z, ?_, ?_⟩
  · intro i k
    rw [flatSurvColMap_getD w blocked i.2]
    constructor
    · intro h
      by_cases hz : blocked.getD i.1 0 = 0
      · rw [ite_eq_left hz] at h
        have hci : flatSurvCount blocked i.1 = k.1 := by wr_omega
        by_contra hne
        rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
        · have := flatSurvCount_strict_of_zero blocked hlt hz
          rw [hci, hf₁_c k] at this; wr_omega
        · have := flatSurvCount_strict_of_zero blocked hgt (hf₁_z k)
          rw [hci, hf₁_c k] at this; wr_omega
      · rw [ite_eq_right hz] at h; wr_omega
    · rintro rfl
      rw [ite_eq_left (hf₁_z k), hf₁_c k]
  · intro i hz
    have hlt : flatSurvCount blocked i.1 < flatSurvCount blocked w :=
      flatSurvCount_strict_of_zero blocked i.2 hz
    let k : Fin (flatSurvCount blocked w) := ⟨flatSurvCount blocked i.1, hlt⟩
    refine ⟨k, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt' | hgt'
    · have := flatSurvCount_strict_of_zero blocked hlt' (hf₁_z k)
      rw [hf₁_c k] at this; dsimp [k] at this; wr_omega
    · have := flatSurvCount_strict_of_zero blocked hgt' hz
      rw [hf₁_c k] at this; dsimp [k] at this; wr_omega

/-- Remap original vertex column labels through `colMap`. -/
def flatRemapLabels (n : ℕ) (labels colMap : List ℕ) : List ℕ :=
  List.ofFn fun v : Fin n =>
    let lab := labels.getD v.1 0
    if lab = 0 then 0 else colMap.getD (lab - 1) 0

theorem flatRemapLabels_length (n : ℕ) (labels colMap : List ℕ) :
    (flatRemapLabels n labels colMap).length = n := by
  simp [flatRemapLabels]

theorem flatRemapLabels_getD (n : ℕ) (labels colMap : List ℕ) {v : ℕ} (hv : v < n) :
    (flatRemapLabels n labels colMap).getD v 0 =
      let lab := labels.getD v 0
      if lab = 0 then 0 else colMap.getD (lab - 1) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [flatRemapLabels, hv])]
  simp [flatRemapLabels]

/-- Binary mark array on `H₃` marking vertices whose original column is unblocked in `blocked₁`. -/
def flatUnblockedVertMask (n : ℕ) (origLab blocked₁ : List ℕ) : List ℕ :=
  List.ofFn fun u : Fin n =>
    let lab := origLab.getD u.1 0
    if lab ≠ 0 ∧ blocked₁.getD (lab - 1) 0 = 0 then 1 else 0

theorem flatUnblockedVertMask_length (n : ℕ) (origLab blocked₁ : List ℕ) :
    (flatUnblockedVertMask n origLab blocked₁).length = n := by
  simp [flatUnblockedVertMask]

theorem flatUnblockedVertMask_getD_ne_zero_iff (n : ℕ) (origLab blocked₁ : List ℕ) {u : ℕ} (hu : u < n) :
    (flatUnblockedVertMask n origLab blocked₁).getD u 0 ≠ 0 ↔
      origLab.getD u 0 ≠ 0 ∧ blocked₁.getD (origLab.getD u 0 - 1) 0 = 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [flatUnblockedVertMask, hu])]
  simp only [flatUnblockedVertMask, List.getElem_ofFn]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · exact ⟨fun hc => (hc rfl).elim, fun hp => (h hp).elim⟩

/-! ## Helper: number of components hit by a simple path minus `Z` -/

private lemma path_minus_Z_pieces_aux (compOf : ℕ → ℕ) (Z : Finset ℕ) :
    ∀ (P : List ℕ), P.Nodup →
      (∀ i (hi : i + 1 < P.length), P[i]'(by wr_omega) ∉ Z → P[i + 1]'hi ∉ Z →
        compOf (P[i]'(by wr_omega)) = compOf (P[i + 1]'hi)) →
      ∃ comps : Finset ℕ,
        comps.card ≤ (P.toFinset ∩ Z).card +
          (if P.head?.any (fun v => decide (v ∉ Z)) then 1 else 0) ∧
        ∀ v ∈ P, v ∉ Z → compOf v ∈ comps := by
  classical
  intro P
  induction P with
  | nil =>
    intro _ _
    exact ⟨∅, by simp, fun _ h => by simp at h⟩
  | cons a t ih =>
    intro hnd hconsec
    obtain ⟨hat, ht_nd⟩ := List.nodup_cons.mp hnd
    have ht_consec : ∀ i (hi : i + 1 < t.length), t[i]'(by wr_omega) ∉ Z → t[i + 1]'hi ∉ Z →
        compOf (t[i]'(by wr_omega)) = compOf (t[i + 1]'hi) :=
      fun i hi h1 h2 => hconsec (i + 1) (by simp; wr_omega) h1 h2
    obtain ⟨comps, hcard, hmem⟩ := ih ht_nd ht_consec
    by_cases haZ : a ∈ Z
    · refine ⟨comps, ?_, fun v hv hvZ => ?_⟩
      · have hnot : a ∉ t.toFinset ∩ Z := fun h => hat (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
        have hins : (a :: t).toFinset ∩ Z = insert a (t.toFinset ∩ Z) := by
          ext x; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxt, hxZ⟩
            · left; rfl
            · right; exact ⟨hxt, hxZ⟩
          · rintro (rfl | ⟨hxt, hxZ⟩)
            · exact ⟨Or.inl rfl, haZ⟩
            · exact ⟨Or.inr hxt, hxZ⟩
        have hhead : ((a :: t).head?.any (fun v => decide (v ∉ Z))) = false := by
          simp [haZ]
        rw [hins, Finset.card_insert_of_notMem hnot, hhead]
        split_ifs at hcard ⊢ <;> wr_omega
      · rcases List.mem_cons.mp hv with rfl | hvt
        · exact (hvZ haZ).elim
        · exact hmem v hvt hvZ
    · have hinter : (a :: t).toFinset ∩ Z = t.toFinset ∩ Z := by
        ext x; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxt, hxZ⟩
          · exact (haZ hxZ).elim
          · exact ⟨hxt, hxZ⟩
        · rintro ⟨hxt, hxZ⟩; exact ⟨Or.inr hxt, hxZ⟩
      have hhead : ((a :: t).head?.any (fun v => decide (v ∉ Z))) = true := by
        simp [haZ]
      cases t with
      | nil =>
        refine ⟨{compOf a}, ?_, fun v hv _ => ?_⟩
        · rw [hinter, hhead]; simp
        · simp only [List.mem_singleton] at hv; subst hv; simp
      | cons b t' =>
        by_cases hbZ : b ∈ Z
        · refine ⟨insert (compOf a) comps, ?_, fun v hv hvZ => ?_⟩
          · have hthead : ((b :: t').head?.any (fun v => decide (v ∉ Z))) = false := by
              simp [hbZ]
            rw [hthead] at hcard
            rw [hinter, hhead]
            have := Finset.card_insert_le (compOf a) comps
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard
            simp only [↓reduceIte]
            wr_omega
          · rcases List.mem_cons.mp hv with rfl | hvt
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hmem v hvt hvZ)
        · have hab : compOf a = compOf b := hconsec 0 (by simp) haZ hbZ
          have hb_mem : compOf b ∈ comps := hmem b (List.mem_cons_self ..) hbZ
          refine ⟨comps, ?_, fun v hv hvZ => ?_⟩
          · have hthead : ((b :: t').head?.any (fun v => decide (v ∉ Z))) = true := by
              simp [hbZ]
            rw [hthead] at hcard
            rw [hinter, hhead]
            exact hcard
          · rcases List.mem_cons.mp hv with rfl | hvt
            · exact hab ▸ hb_mem
            · exact hmem v hvt hvZ

private lemma path_minus_Z_pieces (compOf : ℕ → ℕ) (Z : Finset ℕ)
    {P : List ℕ} (hnd : P.Nodup)
    (hconsec : ∀ i (hi : i + 1 < P.length), P[i]'(by wr_omega) ∉ Z → P[i + 1]'hi ∉ Z →
      compOf (P[i]'(by wr_omega)) = compOf (P[i + 1]'hi)) :
    ∃ comps : Finset ℕ,
      comps.card ≤ (P.toFinset ∩ Z).card + 1 ∧
      ∀ v ∈ P, v ∉ Z → compOf v ∈ comps := by
  obtain ⟨comps, hcard, hmem⟩ := path_minus_Z_pieces_aux compOf Z P hnd hconsec
  refine ⟨comps, ?_, hmem⟩
  split_ifs at hcard <;> wr_omega

private lemma path_minus_Z_const (compOf : ℕ → ℕ) (Z : Finset ℕ) :
    ∀ (P : List ℕ),
      (∀ v ∈ P, v ∉ Z) →
      (∀ i (hi : i + 1 < P.length), P[i]'(by wr_omega) ∉ Z → P[i + 1]'hi ∉ Z →
        compOf (P[i]'(by wr_omega)) = compOf (P[i + 1]'hi)) →
      ∀ u ∈ P, ∀ v ∈ P, compOf u = compOf v := by
  intro P
  induction P with
  | nil => intro _ _ _ hu; simp at hu
  | cons a t ih =>
    intro hnoZ hconsec u hu v hv
    have ht_noZ : ∀ x ∈ t, x ∉ Z := fun x hx => hnoZ x (List.mem_cons_of_mem _ hx)
    have ht_consec : ∀ i (hi : i + 1 < t.length), t[i]'(by wr_omega) ∉ Z → t[i + 1]'hi ∉ Z →
        compOf (t[i]'(by wr_omega)) = compOf (t[i + 1]'hi) :=
      fun i hi h1 h2 => hconsec (i + 1) (by simp; wr_omega) h1 h2
    have hconst_t := ih ht_noZ ht_consec
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hu hv; rw [hu, hv]
    | cons b t' =>
      have hab : compOf a = compOf b :=
        hconsec 0 (by simp) (hnoZ a (List.mem_cons_self ..)) (ht_noZ b (List.mem_cons_self ..))
      rcases List.mem_cons.mp hu with rfl | hut <;> rcases List.mem_cons.mp hv with rfl | hvt
      · rfl
      · exact hab.trans (hconst_t b (List.mem_cons_self ..) v hvt)
      · exact (hconst_t u hut b (List.mem_cons_self ..)).trans hab.symm
      · exact hconst_t u hut v hvt

/-! ## Unified `OrthFullView` inner-column sets, negative-linkage, and component-count bound -/

/-- The finite vertex set of an inner column of an `OrthFullView`. -/
noncomputable def OrthFullView.innerColumnVerts
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (i : Fin w) : Finset ℕ := by
  classical
  exact (Finset.range S.graph.n).filter (fun v => v ∈ D.innerHVerts i)

theorem OrthFullView.mem_innerColumnVerts
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (i : Fin w) (v : ℕ) :
    v ∈ D.innerColumnVerts i ↔ v < S.graph.n ∧ v ∈ D.innerHVerts i := by
  classical
  simp only [OrthFullView.innerColumnVerts, Finset.mem_filter, Finset.mem_range]

theorem OrthFullView.innerColumnVerts_disjoint
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (i j : Fin w) (hne : i ≠ j) :
    Disjoint (D.innerColumnVerts i) (D.innerColumnVerts j) := by
  classical
  refine Finset.disjoint_left.mpr fun v hi hj =>
    (D.innerHVerts_disj_col i j hne v ((D.mem_innerColumnVerts i v).mp hi).2).2
      ((D.mem_innerColumnVerts j v).mp hj).2

theorem OrthFullView.innerColumnVerts_nonempty
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (i : Fin w) :
    (D.innerColumnVerts i).Nonempty := by
  let r0 : Fin s := ⟨0, hs⟩
  have hord := D.hxy_ord i r0
  have hlt : D.xLo i r0 < (D.pO i).verts.length := by wr_omega
  refine ⟨(D.pO i).verts[D.xLo i r0], (D.mem_innerColumnVerts i _).mpr ⟨?_, ?_⟩⟩
  · exact (D.hpO_path i).1.2.2.2.1 _ (List.getElem_mem hlt)
  · exact Or.inl ((pathSlice_verts_mem _ _ _).mpr
      ⟨D.xLo i r0, le_rfl, by change D.xLo i r0 ≤ D.yHi i r0; wr_omega, hlt, rfl⟩)

theorem OrthFullView.native_no_family_linkage
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) (marks : List ℕ) :
    let r0 : Fin s := ⟨0, hs⟩
    let U := (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)).verts
    ∀ (_hmarks : ∀ v, v < S.graph.n → (marks.getD v 0 ≠ 0 ↔ v ∈ U)),
    let H := Wram.inducedGraph S.graph marks
    ∀ (𝒢 : Fin w → FinSubgraph H.adj),
      (∀ i, (𝒢 i).verts = flatNativeColumnVerts S.graph marks (D.innerHVerts i)) →
      ∀ {w_sub : ℕ} (f : Fin w_sub → Fin w), StrictMono f →
      ∀ (hw_sub : 2 ≤ w_sub),
      ¬ ∃ ℛ : Finset (List ℕ),
        IsFamilyLinkage H.adj (flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k))) ℛ ∧
          ℛ.card = p ^ 3 := by
  classical
  intro r0 U hmarks H 𝒢 hverts w_sub f hf hw_sub
  let e := flatNativeInducedGraphIso hS.1 marks U hmarks
  obtain ⟨v, hv⟩ := D.innerColumnVerts_nonempty ⟨0, D.hw_pos⟩
  obtain ⟨hvbound, hvcol⟩ := (D.mem_innerColumnVerts _ v).mp hv
  let d : {v : Fin S.graph.n // v.1 ∈ U} := ⟨⟨v, hvbound⟩, (D.innerHVerts_sub_CI0 _ v hvcol).1⟩
  let cols : Fin w → FinSubgraph (flatFiniteInducedGraph S.graph U) := fun i =>
    { verts := flatFiniteColumnVerts S.graph U (D.innerHVerts i), adj := ⊥, le := bot_le, mem_of_adj := False.elim }
  have hcols : ∀ i u, u ∈ (cols i).verts ↔ u.1.1 ∈ D.innerHVerts i := fun i u => by
    simp only [cols, flatFiniteColumnVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdisj : ∀ i j : Fin w_sub, i ≠ j → Disjoint (cols (f i)).verts (cols (f j)).verts := fun i j hne =>
    Finset.disjoint_left.mpr fun x hx hy =>
      (D.innerHVerts_disj_col (f i) (f j) (hf.injective.ne hne) x.1.1 ((hcols _ x).mp hx)).2 ((hcols _ x).mp hy)
  have hno : ¬ ∃ ℛ : Finset (List {v : Fin S.graph.n // v.1 ∈ U}),
      IsFamilyLinkage (flatFiniteInducedGraph S.graph U)
        (flatConsecutiveFamily hw_sub (fun k => cols (f k))) ℛ ∧ ℛ.card = p ^ 3 := by
    rintro ⟨ℛ, hℛ, hcard⟩
    obtain ⟨hjumps, hpaths, hind⟩ := flatConsecutiveFamily_linkage_jumps hw_sub (fun k => cols (f k)) hdisj hℛ
    exact D.no_jump_packing hCyl hp hps hnoKp cols hcols f hf ℛ hcard hjumps hpaths hind
  have himage : ∀ i, ((𝒢 i).verts).image (flatGraphIsoOnMap e d) = (cols i).verts := fun i => by
    rw [hverts i]; exact flatNativeColumnVerts_image hS.1 marks U (D.innerHVerts i) hmarks d
  have hfamily := flatConsecutiveFamily_image hw_sub (fun k => 𝒢 (f k))
    (fun k => cols (f k)) (flatGraphIsoOnMap e d) (fun k => himage (f k))
  have hbound : ∀ A ∈ flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k)), ∀ x ∈ A, x < H.n := by
    intro A hA x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_union.mp hx with hx | hx <;>
      (rw [hverts] at hx; exact flatNativeColumnVerts_bounded S.graph marks _ hx)
  apply flatNoFamilyLinkage_native_iso (Wram.inducedGraph_isValid hS.1 marks) e d hbound
  rw [hfamily]; exact hno

theorem OrthFullView.nativeSubregion_no_family_linkage
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) (marks : List ℕ) :
    let r0 : Fin s := ⟨0, hs⟩
    let U := (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)).verts
    ∀ (_hsub : ∀ v, v < S.graph.n → marks.getD v 0 ≠ 0 → v ∈ U),
    let H := Wram.inducedGraph S.graph marks
    ∀ (𝒢 : Fin w → FinSubgraph H.adj),
      (∀ i, (𝒢 i).verts = flatNativeColumnVerts S.graph marks (D.innerHVerts i)) →
      ∀ {w_sub : ℕ} (f : Fin w_sub → Fin w), StrictMono f →
      (∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f k) → marks.getD v 0 ≠ 0) →
      ∀ (hw_sub : 2 ≤ w_sub),
      ¬ ∃ ℛ : Finset (List ℕ),
        IsFamilyLinkage H.adj (flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k))) ℛ ∧
          ℛ.card = p ^ 3 := by
  classical
  intro r0 U hsub H 𝒢 hverts w_sub f hf hkeep hw_sub
  obtain ⟨v, hv⟩ := D.innerColumnVerts_nonempty ⟨0, D.hw_pos⟩
  obtain ⟨hvbound, hvcol⟩ := (D.mem_innerColumnVerts _ v).mp hv
  let d : {v : Fin S.graph.n // v.1 ∈ U} := ⟨⟨v, hvbound⟩, (D.innerHVerts_sub_CI0 _ v hvcol).1⟩
  let cols : Fin w → FinSubgraph (flatFiniteInducedGraph S.graph U) := fun i =>
    { verts := flatFiniteColumnVerts S.graph U (D.innerHVerts i), adj := ⊥, le := bot_le, mem_of_adj := False.elim }
  have hcols : ∀ i u, u ∈ (cols i).verts ↔ u.1.1 ∈ D.innerHVerts i := fun i u => by
    simp only [cols, flatFiniteColumnVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdisj : ∀ i j : Fin w_sub, i ≠ j → Disjoint (cols (f i)).verts (cols (f j)).verts := fun i j hne =>
    Finset.disjoint_left.mpr fun x hx hy =>
      (D.innerHVerts_disj_col (f i) (f j) (hf.injective.ne hne) x.1.1 ((hcols _ x).mp hx)).2 ((hcols _ x).mp hy)
  let vertexMap := flatNativeRegionMap S.graph marks U hsub d
  have hinj := flatNativeRegionMap_injOn S.graph marks U hsub d
  have himage : ∀ k, ((𝒢 (f k)).verts).image vertexMap = (cols (f k)).verts := fun k => by
    rw [hverts]; exact flatNativeRegionMap_column S.graph marks U (D.innerHVerts (f k)) hsub d (hkeep k)
  have hfamily := flatConsecutiveFamily_image hw_sub (fun k => 𝒢 (f k)) (fun k => cols (f k)) vertexMap himage
  have hbound : ∀ A ∈ flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k)), ∀ x ∈ A, x < H.n := by
    intro A hA x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_union.mp hx with hx | hx <;>
      (rw [hverts] at hx; exact flatNativeColumnVerts_bounded S.graph marks _ hx)
  rintro ⟨ℛ, hℛ, hcard⟩
  have hpaths := flatFamilyLinkage_native_bounded (Wram.inducedGraph_isValid hS.1 marks) hℛ
  have hmap := flatFamilyLinkage_map_on hinj
    (fun hi hj h => flatNativeRegionMap_adj hS.1 marks U hsub d hi hj h) hbound hℛ hpaths
  rw [hfamily] at hmap
  obtain ⟨hjumps, hpaths', hind⟩ := flatConsecutiveFamily_linkage_jumps hw_sub (fun k => cols (f k)) hdisj hmap
  exact D.no_jump_packing hCyl hp hps hnoKp cols hcols f hf
    (ℛ.image (List.map vertexMap)) ((flatPathFamily_map_card_on hinj ℛ hpaths).trans hcard) hjumps hpaths' hind

theorem ov_innerHVerts_minus_Z_comp_bound
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    (i : Fin w) (Z : Finset ℕ) (compOf : ℕ → ℕ)
    (hcomp : ∀ u v, u ∈ D.innerHVerts i → v ∈ D.innerHVerts i →
      u ∉ Z → v ∉ Z → S.graph.adj.Adj u v → compOf u = compOf v) :
    ((D.innerColumnVerts i \ Z).image compOf).card ≤
      1 + 3 * (D.innerColumnVerts i ∩ Z).card := by
  classical
  let r0 : Fin s := ⟨0, hs⟩
  let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
  let P1 := (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
    (by have := D.hxy_ord i r0; wr_omega) (D.hxy_ord i r0).2.2.2.2).verts
  let qX : Fin (2 * w) := ⟨i.1, by wr_omega⟩
  let qY : Fin (2 * w) := orthYSlot revY w i
  let P2 := D.ring0Arc qX
  let P3 := D.ring0Arc qY
  have hP1_sub : ∀ v ∈ P1, v ∈ D.innerHVerts i := fun v hv => Or.inl hv
  have hP2_sub : ∀ v ∈ P2, v ∈ D.innerHVerts i := fun v hv => Or.inr (Or.inl hv)
  have hP3_sub : ∀ v ∈ P3, v ∈ D.innerHVerts i := fun v hv => Or.inr (Or.inr hv)
  have hS_eq : D.innerColumnVerts i = P1.toFinset ∪ P2.toFinset ∪ P3.toFinset := by
    ext v
    simp only [D.mem_innerColumnVerts, Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro ⟨_, h1 | h2 | h3⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    · rintro ((h1 | h2) | h3)
      · exact ⟨(D.innerHVerts_sub_CI0 i v (Or.inl h1)).2, Or.inl h1⟩
      · exact ⟨(D.innerHVerts_sub_CI0 i v (Or.inr (Or.inl h2))).2, Or.inr (Or.inl h2)⟩
      · exact ⟨(D.innerHVerts_sub_CI0 i v (Or.inr (Or.inr h3))).2, Or.inr (Or.inr h3)⟩
  have hP1_sp : IsSimplePath S.graph.adj P1 := by
    have hp := pathSlice_isPathIn (D.hpO_path i).1 (show D.xLo i r0 ≤ D.yHi i r0 by have := D.hxy_ord i r0; wr_omega) (D.hxy_ord i r0).2.2.2.2
    exact ⟨hp.1, hp.2.1, fun k hk => ov_path_adj_step hp k hk⟩
  have hP2_sp : IsSimplePath S.graph.adj P2 := D.ring0Arc_isSimplePath qX
  have hP3_sp : IsSimplePath S.graph.adj P3 := D.ring0Arc_isSimplePath qY
  have hP1_nd : P1.Nodup := hP1_sp.2.1
  have hP2_nd : P2.Nodup := hP2_sp.2.1
  have hP3_nd : P3.Nodup := hP3_sp.2.1
  have hP1_consec : ∀ k (hk : k + 1 < P1.length), P1[k]'(by wr_omega) ∉ Z → P1[k + 1]'hk ∉ Z →
      compOf (P1[k]'(by wr_omega)) = compOf (P1[k + 1]'hk) := fun k hk h1 h2 =>
    hcomp _ _ (hP1_sub _ (List.getElem_mem _)) (hP1_sub _ (List.getElem_mem _)) h1 h2 (hP1_sp.2.2 k hk)
  have hP2_consec : ∀ k (hk : k + 1 < P2.length), P2[k]'(by wr_omega) ∉ Z → P2[k + 1]'hk ∉ Z →
      compOf (P2[k]'(by wr_omega)) = compOf (P2[k + 1]'hk) := fun k hk h1 h2 =>
    hcomp _ _ (hP2_sub _ (List.getElem_mem _)) (hP2_sub _ (List.getElem_mem _)) h1 h2 (hP2_sp.2.2 k hk)
  have hP3_consec : ∀ k (hk : k + 1 < P3.length), P3[k]'(by wr_omega) ∉ Z → P3[k + 1]'hk ∉ Z →
      compOf (P3[k]'(by wr_omega)) = compOf (P3[k + 1]'hk) := fun k hk h1 h2 =>
    hcomp _ _ (hP3_sub _ (List.getElem_mem _)) (hP3_sub _ (List.getElem_mem _)) h1 h2 (hP3_sp.2.2 k hk)
  have hP23_disj : Disjoint P2.toFinset P3.toFinset :=
    Finset.disjoint_left.mpr fun v hv2 hv3 =>
      D.ring0Arc_disj qX qY (orthYSlot_ne_X revY w i i) v (List.mem_toFinset.mp hv2) (List.mem_toFinset.mp hv3)
  have hvx_lt : D.cLo r0 qX < ov.length := by rw [List.length_rotate]; have := D.hc_bounds r0 qX; wr_omega
  have hvy_lt : D.cLo r0 qY < ov.length := by rw [List.length_rotate]; have := D.hc_bounds r0 qY; wr_omega
  let vx := ov[D.cLo r0 qX]'hvx_lt
  let vy := ov[D.cLo r0 qY]'hvy_lt
  have hvx_P2 : vx ∈ P2 := by
    unfold P2 OrthFullView.ring0Arc; rw [List.mem_ofFn]; exact ⟨⟨0, by wr_omega⟩, by simp [vx, ov, r0]⟩
  have hvy_P3 : vy ∈ P3 := by
    unfold P3 OrthFullView.ring0Arc; rw [List.mem_ofFn]; exact ⟨⟨0, by wr_omega⟩, by simp [vy, ov, r0]⟩
  have hvx_P1 : vx ∈ P1 := by
    obtain ⟨k, hk1, hk2, hklt, heq⟩ := (D.hc_mem_X r0 i vx).mpr ⟨D.cLo r0 qX, le_rfl, (D.hc_bounds r0 qX).1, hvx_lt, rfl⟩
    have ho := D.hxy_ord i r0; exact (pathSlice_verts_mem _ _ _).mpr ⟨k, hk1, by wr_omega, hklt, heq⟩
  have hvy_P1 : vy ∈ P1 := by
    obtain ⟨k, hk1, hk2, hklt, heq⟩ := (D.hc_mem_Y r0 i vy).mpr ⟨D.cLo r0 qY, le_rfl, (D.hc_bounds r0 qY).1, hvy_lt, rfl⟩
    have ho := D.hxy_ord i r0; exact (pathSlice_verts_mem _ _ _).mpr ⟨k, by wr_omega, hk2, hklt, heq⟩
  have hvx_ne_vy : vx ≠ vy := fun h =>
    Finset.disjoint_left.mp hP23_disj (List.mem_toFinset.mpr hvx_P2) (List.mem_toFinset.mpr (h ▸ hvy_P3))
  let k := (D.innerColumnVerts i ∩ Z).card
  let k1 := (P1.toFinset ∩ Z).card
  let k2 := (P2.toFinset ∩ Z).card
  let k3 := (P3.toFinset ∩ Z).card
  have hk1_le : k1 ≤ k := by
    apply Finset.card_le_card; rw [hS_eq]
    intro x hx; rw [Finset.mem_inter] at hx ⊢
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx.1), hx.2⟩
  have hk23_le : k2 + k3 ≤ k := by
    have hdisj : Disjoint (P2.toFinset ∩ Z) (P3.toFinset ∩ Z) :=
      hP23_disj.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hdisj]
    apply Finset.card_le_card; rw [hS_eq]
    intro x hx
    rcases Finset.mem_union.mp hx with h | h <;> rw [Finset.mem_inter] at h ⊢
    · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h.1), h.2⟩
    · exact ⟨Finset.mem_union_right _ h.1, h.2⟩
  by_cases hk0 : k = 0
  · have hnoZ : ∀ v ∈ D.innerColumnVerts i, v ∉ Z := fun v hv hvZ => by
      have hpos : 0 < k := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hvZ⟩⟩; wr_omega
    have h1 := path_minus_Z_const compOf Z P1 (fun v hv => hnoZ v (by rw [hS_eq]; simp [hv])) hP1_consec
    have h2 := path_minus_Z_const compOf Z P2 (fun v hv => hnoZ v (by rw [hS_eq]; simp [hv])) hP2_consec
    have h3 := path_minus_Z_const compOf Z P3 (fun v hv => hnoZ v (by rw [hS_eq]; simp [hv])) hP3_consec
    have hsub : (D.innerColumnVerts i \ Z).image compOf ⊆ {compOf vx} := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
      have hvS := (Finset.mem_sdiff.mp hv).1; rw [hS_eq] at hvS; rw [Finset.mem_singleton]
      rcases Finset.mem_union.mp hvS with h12 | hv3
      · rcases Finset.mem_union.mp h12 with hv1 | hv2
        · exact h1 v (List.mem_toFinset.mp hv1) vx hvx_P1
        · exact h2 v (List.mem_toFinset.mp hv2) vx hvx_P2
      · exact (h3 v (List.mem_toFinset.mp hv3) vy hvy_P3).trans (h1 vy hvy_P1 vx hvx_P1)
    have hle := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hle
    change _ ≤ 1 + 3 * k; wr_omega
  · obtain ⟨C1, hC1_card, hC1_mem⟩ := path_minus_Z_pieces compOf Z hP1_nd hP1_consec
    obtain ⟨C2, hC2_card, hC2_mem⟩ := path_minus_Z_pieces compOf Z hP2_nd hP2_consec
    obtain ⟨C3, hC3_card, hC3_mem⟩ := path_minus_Z_pieces compOf Z hP3_nd hP3_consec
    have hsub : (D.innerColumnVerts i \ Z).image compOf ⊆ C1 ∪ C2 ∪ C3 := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
      obtain ⟨hvS, hvZ⟩ := Finset.mem_sdiff.mp hv; rw [hS_eq] at hvS
      rcases Finset.mem_union.mp hvS with h12 | hv3
      · rcases Finset.mem_union.mp h12 with hv1 | hv2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hC1_mem v (List.mem_toFinset.mp hv1) hvZ))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hC2_mem v (List.mem_toFinset.mp hv2) hvZ))
      · exact Finset.mem_union_right _ (hC3_mem v (List.mem_toFinset.mp hv3) hvZ)
    have hle_u := Finset.card_le_card hsub
    by_cases hk1 : k = 1
    · have hnotboth : vx ∉ Z ∨ vy ∉ Z := by
        by_contra hboth; push Not at hboth
        have h2sub : ({vx, vy} : Finset ℕ) ⊆ D.innerColumnVerts i ∩ Z := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨by rw [hS_eq]; simp [hvx_P1], hboth.1⟩
          · exact Finset.mem_inter.mpr ⟨by rw [hS_eq]; simp [hvy_P1], hboth.2⟩
        have hcard2 := Finset.card_le_card h2sub; rw [Finset.card_pair hvx_ne_vy] at hcard2
        change 2 ≤ k at hcard2; wr_omega
      rcases hnotboth with hvxZ | hvyZ
      · have hinter_pos : 1 ≤ (C1 ∩ C2).card :=
          Finset.card_pos.mpr ⟨compOf vx, Finset.mem_inter.mpr ⟨hC1_mem vx hvx_P1 hvxZ, hC2_mem vx hvx_P2 hvxZ⟩⟩
        have hu12 := Finset.card_union_add_card_inter C1 C2
        have hu123 := Finset.card_union_le (C1 ∪ C2) C3
        change _ ≤ 1 + 3 * k; wr_omega
      · have hinter_pos : 1 ≤ (C1 ∩ C3).card :=
          Finset.card_pos.mpr ⟨compOf vy, Finset.mem_inter.mpr ⟨hC1_mem vy hvy_P1 hvyZ, hC3_mem vy hvy_P3 hvyZ⟩⟩
        have hu13 := Finset.card_union_add_card_inter C1 C3
        have hcomm : C1 ∪ C2 ∪ C3 = (C1 ∪ C3) ∪ C2 := by ext x; simp only [Finset.mem_union]; tauto
        rw [hcomm] at hle_u
        have hu132 := Finset.card_union_le (C1 ∪ C3) C2
        change _ ≤ 1 + 3 * k; wr_omega
    · have hk2 : 2 ≤ k := by wr_omega
      have hu12 := Finset.card_union_le C1 C2
      have hu123 := Finset.card_union_le (C1 ∪ C2) C3
      change _ ≤ 1 + 3 * k; wr_omega

/-- Removing `Z` splits one column `D.innerHVerts i` into at most
`1 + 3 * |(D.flatInnerColumnVerts i) ∩ Z|` values of any component map `compOf`. -/
theorem innerHVerts_minus_Z_comp_bound
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (i : Fin w) (Z : Finset ℕ) (compOf : ℕ → ℕ)
    (hcomp : ∀ u v, u ∈ D.innerHVerts i → v ∈ D.innerHVerts i →
      u ∉ Z → v ∉ Z → S.graph.adj.Adj u v → compOf u = compOf v) :
    ((D.flatInnerColumnVerts i \ Z).image compOf).card ≤
      1 + 3 * (D.flatInnerColumnVerts i ∩ Z).card :=
  ov_innerHVerts_minus_Z_comp_bound D.toFullView i Z compOf hcomp

/-! ## Pass 1 and Pass 2 preconditions (unified + planar wrappers) -/

theorem ov_flatNativeInnerColumns_count_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    (M_CI0 : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts) :
    w ≤ (inducedGraph S.graph M_CI0).n := by
  classical
  let H₁ := inducedGraph S.graph M_CI0
  have hne : ∀ i : Fin w, ∃ u < H₁.n, (inducedOrigV S.graph M_CI0).getD u 0 ∈ D.innerHVerts i := by
    intro i
    obtain ⟨v, hv⟩ := D.innerColumnVerts_nonempty i
    obtain ⟨hvlt, hvcol⟩ := (D.mem_innerColumnVerts i v).mp hv
    have hm : markPred M_CI0 v = true := by
      simp only [markPred, decide_eq_true_eq]
      exact (hM_CI0 v hvlt).mpr (D.innerHVerts_sub_CI0 i v hvcol).1
    refine ⟨subNewId (markPred M_CI0) v, subNewId_lt hvlt hm, ?_⟩
    rw [inducedOrigV, subOrigV_getD_subNewId hvlt hm]; exact hvcol
  choose f hf_lt hf_col using hne
  have hinj : Function.Injective (fun i : Fin w => (⟨f i, hf_lt i⟩ : Fin H₁.n)) := by
    intro i j heq; have hfij : f i = f j := congrArg Fin.val heq
    by_contra hne_ij; exact (D.innerHVerts_disj_col i j hne_ij _ (hf_col i)).2 (hfij ▸ hf_col j)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

theorem flatNativeInnerColumns_count_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (M_CI0 : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts) :
    w ≤ (inducedGraph S.graph M_CI0).n :=
  ov_flatNativeInnerColumns_count_le D.toFullView M_CI0 hM_CI0

theorem ov_flatNativeSubColumns_count_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    (M_sub : List ℕ) {w_sub : ℕ} (f₁ : Fin w_sub → Fin w) (hf₁ : StrictMono f₁)
    (hkeep : ∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f₁ k) → M_sub.getD v 0 ≠ 0) :
    w_sub ≤ (inducedGraph S.graph M_sub).n := by
  classical
  let H₂ := inducedGraph S.graph M_sub
  have hne : ∀ k : Fin w_sub, ∃ u < H₂.n, (inducedOrigV S.graph M_sub).getD u 0 ∈ D.innerHVerts (f₁ k) := by
    intro k
    obtain ⟨v, hv⟩ := D.innerColumnVerts_nonempty (f₁ k)
    obtain ⟨hvlt, hvcol⟩ := (D.mem_innerColumnVerts (f₁ k) v).mp hv
    have hm : markPred M_sub v = true := by
      simp only [markPred, decide_eq_true_eq]; exact hkeep k v hvlt hvcol
    refine ⟨subNewId (markPred M_sub) v, subNewId_lt hvlt hm, ?_⟩
    rw [inducedOrigV, subOrigV_getD_subNewId hvlt hm]; exact hvcol
  choose g hg_lt hg_col using hne
  have hinj : Function.Injective (fun k : Fin w_sub => (⟨g k, hg_lt k⟩ : Fin H₂.n)) := by
    intro a b heq; have hgab : g a = g b := congrArg Fin.val heq
    by_contra hne_ab
    exact (D.innerHVerts_disj_col (f₁ a) (f₁ b) (hf₁.injective.ne hne_ab) _ (hg_col a)).2 (hgab ▸ hg_col b)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

theorem flatNativeSubColumns_count_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (M_sub : List ℕ) {w_sub : ℕ} (f₁ : Fin w_sub → Fin w) (hf₁ : StrictMono f₁)
    (hkeep : ∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f₁ k) → M_sub.getD v 0 ≠ 0) :
    w_sub ≤ (inducedGraph S.graph M_sub).n :=
  ov_flatNativeSubColumns_count_le D.toFullView M_sub f₁ hf₁ hkeep

/-- Helper building the empty-edge `FinSubgraph` on a native column vertex set for `flatConsecutiveFamily`. -/
noncomputable def flatNativeColSubgraph (G : Graph) (marks : List ℕ) (K : Set ℕ) :
    FinSubgraph (inducedGraph G marks).adj where
  verts := flatNativeColumnVerts G marks K
  adj := ⊥
  le := bot_le
  mem_of_adj := fun h => False.elim h

theorem ov_flatPass1_pre
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    (colLab : List ℕ)
    (hcolLab_le : ∀ {v}, v < S.graph.n → colLab.getD v 0 ≤ w)
    (hcolLab_eq : ∀ (i : Fin w) {v}, v < S.graph.n → (colLab.getD v 0 = i.1 + 1 ↔ v ∈ D.innerHVerts i))
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s) (hw2 : 2 ≤ w)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (M_CI0 labels₁ : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (hlab_len : labels₁.length = (inducedGraph S.graph M_CI0).n)
    (hlab_val : ∀ u < (inducedGraph S.graph M_CI0).n,
      labels₁.getD u 0 = colLab.getD ((inducedOrigV S.graph M_CI0).getD u 0) 0) :
    let H₁ := inducedGraph S.graph M_CI0
    let parts₁ : Fin w → Finset ℕ := fun i => flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i)
    let 𝒜₁ := flatConsecutiveFamily hw2 (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i))
    H₁.IsValid ∧ 0 < w ∧ labels₁.length = H₁.n ∧
    (∀ u < H₁.n, labels₁.getD u 0 ≤ w) ∧
    (∀ u < H₁.n, ∀ i : Fin w, u ∈ parts₁ i ↔ labels₁.getD u 0 = i.1 + 1) ∧
    (∀ i j : Fin w, i ≠ j → Disjoint (parts₁ i) (parts₁ j)) ∧
    (∀ X ∈ 𝒜₁, ∃ k : Fin (w - 1), X = parts₁ ⟨k.1, by wr_omega⟩ ∪ parts₁ ⟨k.1 + 1, by wr_omega⟩) ∧
    (∀ u < H₁.n, labels₁.getD u 0 ≠ 0 ↔ u ∈ unionFamily 𝒜₁) ∧
    (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage H₁.adj 𝒜₁ ℛ ∧ ℛ.card = p ^ 3) ∧
    w ≤ H₁.n := by
  classical
  intro H₁ parts₁ 𝒜₁
  have hpart_iff : ∀ u < H₁.n, ∀ i : Fin w, u ∈ parts₁ i ↔ labels₁.getD u 0 = i.1 + 1 := by
    intro u hu i
    have horig_lt : (inducedOrigV S.graph M_CI0).getD u 0 < S.graph.n := (subOrigV_getD_lt_and_pred hu).1
    rw [hlab_val u hu, hcolLab_eq i horig_lt]
    simp only [parts₁, flatNativeColumnVerts, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  refine ⟨inducedGraph_isValid hS.1 M_CI0, D.hw_pos, hlab_len, ?_, hpart_iff, ?_, ?_, ?_, ?_,
    ov_flatNativeInnerColumns_count_le D M_CI0 hM_CI0⟩
  · intro u hu; rw [hlab_val u hu]; exact hcolLab_le (subOrigV_getD_lt_and_pred hu).1
  · intro i j hne
    refine Finset.disjoint_left.mpr fun u hui huj => ?_
    have hu : u < H₁.n := flatNativeColumnVerts_bounded S.graph M_CI0 _ hui
    have h1 := (hpart_iff u hu i).mp hui; have h2 := (hpart_iff u hu j).mp huj
    exact hne (Fin.ext (by wr_omega))
  · intro X hX; rcases Finset.mem_image.mp hX with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
  · intro u hu
    rw [flatConsecutiveFamily_union]
    simp only [seqVerts, Finset.mem_biUnion, Finset.mem_univ, true_and, flatNativeColSubgraph]
    constructor
    · intro hne
      have hle : labels₁.getD u 0 ≤ w := by rw [hlab_val u hu]; exact hcolLab_le (subOrigV_getD_lt_and_pred hu).1
      exact ⟨⟨labels₁.getD u 0 - 1, by wr_omega⟩, (hpart_iff u hu _).mpr (by dsimp; wr_omega)⟩
    · rintro ⟨i, hui⟩; have heq := (hpart_iff u hu i).mp hui; wr_omega
  · exact D.native_no_family_linkage hS hCyl hp hps hnoKp M_CI0 hM_CI0
      (fun i => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i)) (fun _ => rfl)
      id strictMono_id hw2

theorem flatPass1_pre
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s) (hw2 : 2 ≤ w)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (M_CI0 labels₁ : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (hlab_len : labels₁.length = (inducedGraph S.graph M_CI0).n)
    (hlab_val : ∀ u < (inducedGraph S.graph M_CI0).n,
      labels₁.getD u 0 = D.flatInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD u 0) 0) :
    let H₁ := inducedGraph S.graph M_CI0
    let parts₁ : Fin w → Finset ℕ := fun i => flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i)
    let 𝒜₁ := flatConsecutiveFamily hw2 (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i))
    H₁.IsValid ∧ 0 < w ∧ labels₁.length = H₁.n ∧
    (∀ u < H₁.n, labels₁.getD u 0 ≤ w) ∧
    (∀ u < H₁.n, ∀ i : Fin w, u ∈ parts₁ i ↔ labels₁.getD u 0 = i.1 + 1) ∧
    (∀ i j : Fin w, i ≠ j → Disjoint (parts₁ i) (parts₁ j)) ∧
    (∀ X ∈ 𝒜₁, ∃ k : Fin (w - 1), X = parts₁ ⟨k.1, by wr_omega⟩ ∪ parts₁ ⟨k.1 + 1, by wr_omega⟩) ∧
    (∀ u < H₁.n, labels₁.getD u 0 ≠ 0 ↔ u ∈ unionFamily 𝒜₁) ∧
    (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage H₁.adj 𝒜₁ ℛ ∧ ℛ.card = p ^ 3) ∧
    w ≤ H₁.n :=
  ov_flatPass1_pre hS hCyl D.toFullView D.flatInnerColumnLabels
    (fun {_} h => D.flatInnerColumnLabels_le h) (fun i {_} h => D.flatInnerColumnLabels_eq_iff i h)
    hp hps hw2 hnoKp M_CI0 labels₁ hM_CI0 hlab_len hlab_val

theorem ov_flatPass2_pre
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    (colLab : List ℕ)
    (hcolLab_le : ∀ {v}, v < S.graph.n → colLab.getD v 0 ≤ w)
    (hcolLab_eq : ∀ (i : Fin w) {v}, v < S.graph.n → (colLab.getD v 0 = i.1 + 1 ↔ v ∈ D.innerHVerts i))
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (M_2 blocked₁ labels₂ : List ℕ)
    (hM_2_sub : ∀ v < S.graph.n, M_2.getD v 0 ≠ 0 →
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    {w_sub : ℕ} (hw_sub : 2 ≤ w_sub) (hw_sub_eq : w_sub = flatSurvCount blocked₁ w)
    (f₁ : Fin w_sub → Fin w) (hf₁_mono : StrictMono f₁)
    (hf₁_map : ∀ (i : Fin w) (k : Fin w_sub),
      (flatSurvColMap w blocked₁).getD i.1 0 = k.1 + 1 ↔ i = f₁ k)
    (hkeep : ∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f₁ k) → M_2.getD v 0 ≠ 0)
    (hlab_len : labels₂.length = (inducedGraph S.graph M_2).n)
    (hlab_val : ∀ u < (inducedGraph S.graph M_2).n,
      labels₂.getD u 0 =
        (flatRemapLabels S.graph.n colLab (flatSurvColMap w blocked₁)).getD
          ((inducedOrigV S.graph M_2).getD u 0) 0) :
    let H₂ := inducedGraph S.graph M_2
    let parts₂ : Fin w_sub → Finset ℕ := fun k => flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k))
    let 𝒜₂ := flatConsecutiveFamily hw_sub (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))
    H₂.IsValid ∧ 0 < w_sub ∧ labels₂.length = H₂.n ∧
    (∀ u < H₂.n, labels₂.getD u 0 ≤ w_sub) ∧
    (∀ u < H₂.n, ∀ k : Fin w_sub, u ∈ parts₂ k ↔ labels₂.getD u 0 = k.1 + 1) ∧
    (∀ k₁ k₂ : Fin w_sub, k₁ ≠ k₂ → Disjoint (parts₂ k₁) (parts₂ k₂)) ∧
    (∀ X ∈ 𝒜₂, ∃ k : Fin (w_sub - 1), X = parts₂ ⟨k.1, by wr_omega⟩ ∪ parts₂ ⟨k.1 + 1, by wr_omega⟩) ∧
    (∀ u < H₂.n, labels₂.getD u 0 ≠ 0 ↔ u ∈ unionFamily 𝒜₂) ∧
    (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage H₂.adj 𝒜₂ ℛ ∧ ℛ.card = p ^ 3) ∧
    w_sub ≤ H₂.n := by
  classical
  intro H₂ parts₂ 𝒜₂
  have hle_lab : ∀ u < H₂.n, labels₂.getD u 0 ≤ w_sub := by
    intro u hu
    have horig_lt : (inducedOrigV S.graph M_2).getD u 0 < S.graph.n := (subOrigV_getD_lt_and_pred hu).1
    rw [hlab_val u hu, flatRemapLabels_getD _ _ _ horig_lt]; dsimp only
    split_ifs with hz
    · wr_omega
    · have hle := hcolLab_le horig_lt
      have hcm := flatSurvColMap_le w blocked₁ (show colLab.getD ((inducedOrigV S.graph M_2).getD u 0) 0 - 1 < w by wr_omega)
      wr_omega
  have hpart_iff : ∀ u < H₂.n, ∀ k : Fin w_sub, u ∈ parts₂ k ↔ labels₂.getD u 0 = k.1 + 1 := by
    intro u hu k
    have horig_lt : (inducedOrigV S.graph M_2).getD u 0 < S.graph.n := (subOrigV_getD_lt_and_pred hu).1
    rw [hlab_val u hu, flatRemapLabels_getD _ _ _ horig_lt]; dsimp only
    simp only [parts₂, flatNativeColumnVerts, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hmem⟩
      rw [(hcolLab_eq (f₁ k) horig_lt).mpr hmem]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (hf₁_map (f₁ k) k).mpr rfl
    · intro hEq
      refine ⟨hu, ?_⟩
      by_cases hz : colLab.getD ((inducedOrigV S.graph M_2).getD u 0) 0 = 0
      · rw [ite_eq_left hz] at hEq; wr_omega
      · rw [ite_eq_right hz] at hEq
        have hle := hcolLab_le horig_lt
        let i : Fin w := ⟨colLab.getD ((inducedOrigV S.graph M_2).getD u 0) 0 - 1, by wr_omega⟩
        rw [← (hf₁_map i k).mp hEq]
        exact (hcolLab_eq i horig_lt).mp (by dsimp [i]; wr_omega)
  refine ⟨inducedGraph_isValid hS.1 M_2, by wr_omega, hlab_len, hle_lab, hpart_iff, ?_, ?_, ?_, ?_,
    ov_flatNativeSubColumns_count_le D M_2 f₁ hf₁_mono hkeep⟩
  · intro k₁ k₂ hne
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    have hu : u < H₂.n := flatNativeColumnVerts_bounded S.graph M_2 _ hu1
    have h1 := (hpart_iff u hu k₁).mp hu1; have h2 := (hpart_iff u hu k₂).mp hu2
    exact hne (Fin.ext (by wr_omega))
  · intro X hX; rcases Finset.mem_image.mp hX with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
  · intro u hu
    rw [flatConsecutiveFamily_union]
    simp only [seqVerts, Finset.mem_biUnion, Finset.mem_univ, true_and, flatNativeColSubgraph]
    constructor
    · intro hne; have hle := hle_lab u hu
      exact ⟨⟨labels₂.getD u 0 - 1, by wr_omega⟩, (hpart_iff u hu _).mpr (by dsimp; wr_omega)⟩
    · rintro ⟨k, huk⟩; have heq := (hpart_iff u hu k).mp huk; wr_omega
  · exact D.nativeSubregion_no_family_linkage hS hCyl hp hps hnoKp M_2 hM_2_sub
      (fun i => flatNativeColSubgraph S.graph M_2 (D.innerHVerts i)) (fun _ => rfl)
      f₁ hf₁_mono hkeep hw_sub

theorem flatPass2_pre
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (M_2 blocked₁ labels₂ : List ℕ)
    (hM_2_sub : ∀ v < S.graph.n, M_2.getD v 0 ≠ 0 →
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    {w_sub : ℕ} (hw_sub : 2 ≤ w_sub) (hw_sub_eq : w_sub = flatSurvCount blocked₁ w)
    (f₁ : Fin w_sub → Fin w) (hf₁_mono : StrictMono f₁)
    (hf₁_map : ∀ (i : Fin w) (k : Fin w_sub),
      (flatSurvColMap w blocked₁).getD i.1 0 = k.1 + 1 ↔ i = f₁ k)
    (hkeep : ∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f₁ k) → M_2.getD v 0 ≠ 0)
    (hlab_len : labels₂.length = (inducedGraph S.graph M_2).n)
    (hlab_val : ∀ u < (inducedGraph S.graph M_2).n,
      labels₂.getD u 0 =
        (flatRemapLabels S.graph.n D.flatInnerColumnLabels (flatSurvColMap w blocked₁)).getD
          ((inducedOrigV S.graph M_2).getD u 0) 0) :
    let H₂ := inducedGraph S.graph M_2
    let parts₂ : Fin w_sub → Finset ℕ := fun k => flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k))
    let 𝒜₂ := flatConsecutiveFamily hw_sub (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))
    H₂.IsValid ∧ 0 < w_sub ∧ labels₂.length = H₂.n ∧
    (∀ u < H₂.n, labels₂.getD u 0 ≤ w_sub) ∧
    (∀ u < H₂.n, ∀ k : Fin w_sub, u ∈ parts₂ k ↔ labels₂.getD u 0 = k.1 + 1) ∧
    (∀ k₁ k₂ : Fin w_sub, k₁ ≠ k₂ → Disjoint (parts₂ k₁) (parts₂ k₂)) ∧
    (∀ X ∈ 𝒜₂, ∃ k : Fin (w_sub - 1), X = parts₂ ⟨k.1, by wr_omega⟩ ∪ parts₂ ⟨k.1 + 1, by wr_omega⟩) ∧
    (∀ u < H₂.n, labels₂.getD u 0 ≠ 0 ↔ u ∈ unionFamily 𝒜₂) ∧
    (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage H₂.adj 𝒜₂ ℛ ∧ ℛ.card = p ^ 3) ∧
    w_sub ≤ H₂.n :=
  ov_flatPass2_pre hS hCyl D.toFullView D.flatInnerColumnLabels
    (fun {_} h => D.flatInnerColumnLabels_le h) (fun i {_} h => D.flatInnerColumnLabels_eq_iff i h)
    hp hps hnoKp M_2 blocked₁ labels₂ hM_2_sub hw_sub hw_sub_eq f₁ hf₁_mono hf₁_map hkeep hlab_len hlab_val

/-! ## Transporting simple paths into induced subgraphs as `SimpleGraph.Walk` -/

private lemma inducedGraph_walk_of_list {G : Graph} (hG : G.IsValid) (M : List ℕ) :
    ∀ (L : List ℕ), L.Nodup → ∀ (hne : L ≠ []),
      (∀ k (hk : k + 1 < L.length), G.adj.Adj (L[k]'(by wr_omega)) (L[k + 1]'hk)) →
      (∀ v ∈ L, v < G.n) → (∀ v ∈ L, M.getD v 0 ≠ 0) →
      ∃ p : (inducedGraph G M).adj.Walk
          (subNewId (markPred M) (L[0]'(List.length_pos_of_ne_nil hne)))
          (subNewId (markPred M) (L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; wr_omega))),
        p.IsPath ∧ p.length + 1 = L.length ∧
        (∀ u ∈ p.support, u < (inducedGraph G M).n ∧
          (inducedOrigV G M).getD u 0 ∈ L) ∧
        (∀ u ∈ p.support,
          u ≠ subNewId (markPred M) (L[0]'(List.length_pos_of_ne_nil hne)) →
          u ≠ subNewId (markPred M) (L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; wr_omega)) →
          (inducedOrigV G M).getD u 0 ∈ pathInner L) := by
  intro L
  induction L with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons a t ih =>
    intro hnd _ hadj hlt hM
    have ha_lt : a < G.n := hlt a (List.mem_cons_self ..)
    have ha_m : markPred M a = true := by
      simp only [markPred, decide_eq_true_eq]; exact hM a (List.mem_cons_self ..)
    have ha_id_lt : subNewId (markPred M) a < (inducedGraph G M).n := subNewId_lt ha_lt ha_m
    cases t with
    | nil =>
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp, ?_, ?_⟩
      · intro u hu
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
        subst hu
        simp only [List.getElem_cons_zero]
        exact ⟨ha_id_lt, by rw [inducedOrigV, subOrigV_getD_subNewId ha_lt ha_m]; simp⟩
      · intro u hu hne0 _
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
        exact (hne0 hu).elim
    | cons b t' =>
      obtain ⟨hat, ht_nd⟩ := List.nodup_cons.mp hnd
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have ht_adj : ∀ k (hk : k + 1 < (b :: t').length),
          G.adj.Adj ((b :: t')[k]'(by wr_omega)) ((b :: t')[k + 1]'hk) :=
        fun k hk => hadj (k + 1) (by simp only [List.length_cons] at hk ⊢; wr_omega)
      have ht_lt : ∀ v ∈ b :: t', v < G.n := fun v hv => hlt v (List.mem_cons_of_mem _ hv)
      have ht_M : ∀ v ∈ b :: t', M.getD v 0 ≠ 0 := fun v hv => hM v (List.mem_cons_of_mem _ hv)
      obtain ⟨pt, hpt_path, hpt_len, hpt_sup, _⟩ := ih ht_nd ht_ne ht_adj ht_lt ht_M
      have hb_lt : b < G.n := ht_lt b (List.mem_cons_self ..)
      have hb_m : markPred M b = true := by
        simp only [markPred, decide_eq_true_eq]; exact ht_M b (List.mem_cons_self ..)
      have hb_id_lt : subNewId (markPred M) b < (inducedGraph G M).n := subNewId_lt hb_lt hb_m
      have hab_G : G.adj.Adj a b := hadj 0 (by simp)
      have hab_H : (inducedGraph G M).adj.Adj (subNewId (markPred M) a) (subNewId (markPred M) b) := by
        rw [inducedGraph_adj_iff hG M ha_id_lt hb_id_lt, inducedOrigV,
          subOrigV_getD_subNewId ha_lt ha_m, subOrigV_getD_subNewId hb_lt hb_m]
        exact hab_G
      have hlast_eq : (a :: b :: t')[(a :: b :: t').length - 1]'(by simp) =
          (b :: t')[(b :: t').length - 1]'(by simp) := by
        simp only [List.length_cons, Nat.add_sub_cancel]; rfl
      refine ⟨SimpleGraph.Walk.cons hab_H pt, ?_, ?_, ?_, ?_⟩
      · refine SimpleGraph.Walk.IsPath.cons hpt_path ?_
        intro hmem
        have ha_in_t := (hpt_sup _ hmem).2
        simp only [List.getElem_cons_zero] at ha_in_t
        rw [inducedOrigV, subOrigV_getD_subNewId ha_lt ha_m] at ha_in_t
        exact hat ha_in_t
      · simp only [SimpleGraph.Walk.length_cons, List.length_cons] at hpt_len ⊢; wr_omega
      · intro u hu
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hut
        · exact ⟨ha_id_lt, by simp only [List.getElem_cons_zero]; rw [inducedOrigV, subOrigV_getD_subNewId ha_lt ha_m]; simp⟩
        · exact ⟨(hpt_sup u hut).1, List.mem_cons_of_mem _ (hpt_sup u hut).2⟩
      · intro u hu hne0 hnel
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hut
        · exact (hne0 rfl).elim
        · have hu_lt := (hpt_sup u hut).1
          have hu_in := (hpt_sup u hut).2
          have horig_ne_a : (inducedOrigV G M).getD u 0 ≠ a := fun heq => hat (heq ▸ hu_in)
          have horig_ne_last : (inducedOrigV G M).getD u 0 ≠ (b :: t')[(b :: t').length - 1]'(by simp) := by
            intro heq
            have hu_eq : u = subNewId (markPred M) ((b :: t')[(b :: t').length - 1]'(by simp)) := by
              rw [← heq, inducedOrigV, subNewId_subOrigV_getD hu_lt]
            exact hnel (hu_eq.trans (by rw [hlast_eq]))
          -- Membership in `pathInner (a :: b :: t')` = `(b :: t').dropLast`
          unfold pathInner
          simp only [List.tail_cons]
          have hdrop := List.dropLast_append_getLast ht_ne
          have hgl : (b :: t').getLast ht_ne = (b :: t')[(b :: t').length - 1]'(by simp) :=
            List.getLast_eq_getElem ht_ne
          rw [← hdrop, List.mem_append, List.mem_singleton, hgl] at hu_in
          rcases hu_in with h | h
          · exact h
          · exact (horig_ne_last h).elim

/-! ## Master soundness theorem for two-pass jump elimination + `compOff` -/

private lemma mem_pathInner_of_getElem {L : List ℕ} (hnd : L.Nodup) {k : ℕ}
    (hk0 : 0 < k) (hk1 : k + 1 < L.length) :
    L[k]'(by wr_omega) ∈ pathInner L := by
  cases L with
  | nil => simp at hk1
  | cons a t =>
    simp only [List.length_cons] at hk1
    have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    have hkeq : (a :: t)[k]'(by simp; wr_omega) = t[k - 1]'(by wr_omega) := by
      cases k with
      | zero => wr_omega
      | succ j => rfl
    rw [hkeq]
    unfold pathInner; simp only [List.tail_cons]
    have hdrop := List.dropLast_append_getLast ht_ne
    have ht_nd := (List.nodup_cons.mp hnd).2
    have hmem : t[k - 1]'(by wr_omega) ∈ t := List.getElem_mem _
    have hne : t[k - 1]'(by wr_omega) ≠ t.getLast ht_ne := by
      rw [List.getLast_eq_getElem]
      intro h
      have := (ht_nd.getElem_inj_iff).mp h
      wr_omega
    have hmem' : t[k - 1]'(by wr_omega) ∈ t.dropLast ++ [t.getLast ht_ne] := hdrop.symm ▸ hmem
    rw [List.mem_append, List.mem_singleton] at hmem'
    rcases hmem' with h | h
    · exact h
    · exact (hne h).elim

private lemma flatLiftMask_inducedOrigV_ne_zero_iff (G : Graph) (M mask : List ℕ)
    {v : ℕ} (hv : v < G.n) :
    (flatLiftMask G.n (inducedOrigV G M) mask).getD v 0 ≠ 0 ↔
      ∃ i < (inducedGraph G M).n, mask.getD i 0 ≠ 0 ∧ (inducedOrigV G M).getD i 0 = v := by
  have hlen : (inducedOrigV G M).length = (inducedGraph G M).n := rfl
  rw [flatLiftMask_getD_ne_zero_iff G.n (inducedOrigV G M) mask
    (fun i hi => (subOrigV_getD_lt_and_pred hi).1) hv, hlen]

/-- Full mathematical soundness of the two-pass Word-RAM jump elimination + `compOff` Pass 3.

Given:
- Pass 1 forest output `(next₁, mask₁)` on `H₁ = inducedGraph S.graph M_CI0` with `q = p ^ 3`;
- Pass 2 forest output `(next₂, mask₂)` on `H₂ = inducedGraph S.graph M_2` where `M_2 = M_CI0 \ Z₁_orig`,
  on the `w_sub` columns unblocked by `next₁.columns`;
- Pass 3 `compOff` output `(numComp, L_comp, N_comp)` on `H₃ = inducedGraph S.graph M_3` where
  `M_3 = M_CI0 \ (Z₁_orig ∪ Z₂_orig)`, off `X_rem = {u < H₃.n | origLab₃[u] ≠ 0 ∧ blocked₁[origLab₃[u] - 1] = 0}`;
- Combined column mask `blockedAll` (length `w`) marking `𝒴₁ ∪ 𝒴₂ ∪ 𝒴₃`;

the resulting vertex set `Z` (`markSet M_Z`) and column set `𝒴` (`{i : Fin w | blockedAll[i] ≠ 0}`)
satisfy all guarantees of `OrthTransData.jump_elim`:
1. `Z.card < 8 * p ^ 3`,
2. `𝒴.card < 96 * p ^ 3`,
3. `∀ z ∈ Z, z ∈ CI0.verts`,
4. `∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z`,
5. `∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z`,
6. every `Z`-avoiding `D.innerHVerts`-jump `J` in `CI0` between `SeqIndep i₁ i₂` satisfies
   `i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴`. -/
theorem ov_flatJumpElim_post
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    (colLab : List ℕ)
    (hcolLab_le : ∀ {v}, v < S.graph.n → colLab.getD v 0 ≤ w)
    (hcolLab_eq : ∀ (i : Fin w) {v}, v < S.graph.n → (colLab.getD v 0 = i.1 + 1 ↔ v ∈ D.innerHVerts i))
    {p : ℕ} (hp : 5 ≤ p) (hw : 97 * p ^ 3 ≤ w)
    -- M_CI0
    (M_CI0 : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    -- Pass 1 output
    (next₁ : FlatForestState (inducedGraph S.graph M_CI0) w) (mask₁ : List ℕ)
    (hrep₁ : next₁.Represents (fun i : Fin w => flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i)))
    (hleaf₁ : ∀ v ∈ next₁.forest.verts, next₁.forest.deg v = 1 ↔
      v ∈ unionFamily (flatConsecutiveFamily (show 2 ≤ w by
        have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
        wr_nlinarith) (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i))))
    (hmask₁_len : mask₁.length = (inducedGraph S.graph M_CI0).n)
    (hmask₁_set : markSet mask₁ = (↑(next₁.forest.leaves ∪ next₁.forest.deg3Verts) : Set ℕ))
    (hcut₁_card : (next₁.forest.leaves ∪ next₁.forest.deg3Verts).card < 4 * p ^ 3)
    (hblk₁_card : ((Finset.univ : Finset (Fin w)).filter fun j => next₁.columns.getD j.1 0 ≠ 0).card < 12 * p ^ 3)
    (hhit₁ : ∀ (a b : ℕ) (walk : (inducedGraph S.graph M_CI0).adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < (inducedGraph S.graph M_CI0).n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b →
        v ∉ unionFamily (flatConsecutiveFamily (show 2 ≤ w by
          have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
          wr_nlinarith) (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i)))) →
      (∀ v ∈ walk.support, v ∉ next₁.forest.leaves ∪ next₁.forest.deg3Verts) →
      ∀ i j : Fin w,
        colLab.getD ((inducedOrigV S.graph M_CI0).getD a 0) 0 = i.1 + 1 →
        colLab.getD ((inducedOrigV S.graph M_CI0).getD b 0) 0 = j.1 + 1 →
        SeqIndep i j → next₁.columns.getD i.1 0 ≠ 0 ∨ next₁.columns.getD j.1 0 ≠ 0)
    -- Pass 2 setup & output
    (M_Z₁ : List ℕ) (hM_Z₁ : M_Z₁ = flatLiftMask S.graph.n (inducedOrigV S.graph M_CI0) mask₁)
    (M_2 : List ℕ) (hM_2 : M_2 = flatDiffMask S.graph.n M_CI0 M_Z₁)
    (w_sub : ℕ) (hw_sub_eq : w_sub = flatSurvCount next₁.columns w)
    (f₁ : Fin w_sub → Fin w) (hf₁_mono : StrictMono f₁)
    (hf₁_z : ∀ k, next₁.columns.getD (f₁ k).1 0 = 0)
    (hf₁_map : ∀ (i : Fin w) (k : Fin w_sub),
      (flatSurvColMap w next₁.columns).getD i.1 0 = k.1 + 1 ↔ i = f₁ k)
    (hf₁_surj : ∀ i : Fin w, next₁.columns.getD i.1 0 = 0 → ∃ k, f₁ k = i)
    (next₂ : FlatForestState (inducedGraph S.graph M_2) w_sub) (mask₂ : List ℕ)
    (hrep₂ : next₂.Represents (fun k : Fin w_sub => flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k))))
    (hleaf₂ : ∀ v ∈ next₂.forest.verts, next₂.forest.deg v = 1 ↔
      v ∈ unionFamily (flatConsecutiveFamily (show 2 ≤ w_sub by
        have hsum := flatSurvCount_add_blocked next₁.columns w
        have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
        wr_nlinarith) (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))))
    (hmask₂_len : mask₂.length = (inducedGraph S.graph M_2).n)
    (hmask₂_set : markSet mask₂ = (↑(next₂.forest.leaves ∪ next₂.forest.deg3Verts) : Set ℕ))
    (hcut₂_card : (next₂.forest.leaves ∪ next₂.forest.deg3Verts).card < 4 * p ^ 3)
    (hblk₂_card : ((Finset.univ : Finset (Fin w_sub)).filter fun k => next₂.columns.getD k.1 0 ≠ 0).card < 12 * p ^ 3)
    (hhit₂ : ∀ (a b : ℕ) (walk : (inducedGraph S.graph M_2).adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < (inducedGraph S.graph M_2).n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b →
        v ∉ unionFamily (flatConsecutiveFamily (show 2 ≤ w_sub by
          have hsum := flatSurvCount_add_blocked next₁.columns w
          have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
          wr_nlinarith) (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k))))) →
      (∀ v ∈ walk.support, v ∉ next₂.forest.leaves ∪ next₂.forest.deg3Verts) →
      ∀ k₁ k₂ : Fin w_sub,
        (flatRemapLabels S.graph.n colLab (flatSurvColMap w next₁.columns)).getD
          ((inducedOrigV S.graph M_2).getD a 0) 0 = k₁.1 + 1 →
        (flatRemapLabels S.graph.n colLab (flatSurvColMap w next₁.columns)).getD
          ((inducedOrigV S.graph M_2).getD b 0) 0 = k₂.1 + 1 →
        SeqIndep k₁ k₂ → next₂.columns.getD k₁.1 0 ≠ 0 ∨ next₂.columns.getD k₂.1 0 ≠ 0)
    -- Pass 3 setup & output
    (M_Z₂ : List ℕ) (hM_Z₂ : M_Z₂ = flatLiftMask S.graph.n (inducedOrigV S.graph M_2) mask₂)
    (M_Z : List ℕ) (hM_Z : M_Z = flatUnionMask S.graph.n M_Z₁ M_Z₂)
    (M_3 : List ℕ) (hM_3 : M_3 = flatDiffMask S.graph.n M_CI0 M_Z)
    (lab3 : List ℕ) (_hlab3_len : lab3.length = (inducedGraph S.graph M_3).n)
    (hlab3_val : ∀ u < (inducedGraph S.graph M_3).n,
      lab3.getD u 0 = colLab.getD ((inducedOrigV S.graph M_3).getD u 0) 0)
    (numComp : ℕ) (L_comp : List ℕ) (N_comp : ℕ → List ℕ)
    (hCO : IsCompOff (inducedGraph S.graph M_3)
      (markSet (flatUnblockedVertMask (inducedGraph S.graph M_3).n lab3 next₁.columns))
      numComp L_comp N_comp)
    (blockedAll : List ℕ)
    (hblockedAll_iff : ∀ i : Fin w, blockedAll.getD i.1 0 ≠ 0 ↔
      next₁.columns.getD i.1 0 ≠ 0 ∨
      (∃ k : Fin w_sub, f₁ k = i ∧ next₂.columns.getD k.1 0 ≠ 0) ∨
      (∃ c < numComp,
        (∃ u < (inducedGraph S.graph M_3).n,
          lab3.getD u 0 ≠ 0 ∧ next₁.columns.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c) ∧
        (∃ x ∈ N_comp c, lab3.getD x 0 = i.1 + 1))) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let 𝒴 : Finset (Fin w) := Finset.univ.filter fun i => blockedAll.getD i.1 0 ≠ 0
    Z.card < 8 * p ^ 3 ∧
    𝒴.card < 96 * p ^ 3 ∧
    (∀ z ∈ Z, z ∈ CI0.verts) ∧
    (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z) ∧
    (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z) ∧
    (∀ (J : List ℕ) (i₁ i₂ : Fin w),
      IsSimplePath S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
      (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ →
      i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴) := by
  classical
  intro r0 CI0 Z 𝒴
  let H₁ := inducedGraph S.graph M_CI0
  let H₂ := inducedGraph S.graph M_2
  let H₃ := inducedGraph S.graph M_3
  let X_rem := markSet (flatUnblockedVertMask H₃.n lab3 next₁.columns)
  have hp3_pos : 125 ≤ p ^ 3 := by
    have hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
    wr_nlinarith
  have hw2 : 2 ≤ w := by wr_omega
  have hw_sub2 : 2 ≤ w_sub := by
    have hsum := flatSurvCount_add_blocked next₁.columns w; wr_omega
  -- 1. Characterize Z₁, Z₂, Z and bound `Z.card < 8 * p ^ 3` and `Z ⊆ CI0.verts`
  let Z₁_orig : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z₁.getD v 0 ≠ 0
  let Z₂_orig : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z₂.getD v 0 ≠ 0
  have hZ₁_sub_img : Z₁_orig ⊆ (next₁.forest.leaves ∪ next₁.forest.deg3Verts).image
      (fun u => (inducedOrigV S.graph M_CI0).getD u 0) := by
    intro v hv
    obtain ⟨hvlt, hvM⟩ := Finset.mem_filter.mp hv
    rw [Finset.mem_range] at hvlt
    rw [hM_Z₁, flatLiftMask_inducedOrigV_ne_zero_iff S.graph M_CI0 mask₁ hvlt] at hvM
    rcases hvM with ⟨u, hu, hmu, rfl⟩
    have hu_cut : u ∈ next₁.forest.leaves ∪ next₁.forest.deg3Verts := by
      have : u ∈ markSet mask₁ := ⟨hmask₁_len.symm ▸ hu, hmu⟩
      rw [hmask₁_set] at this; exact Finset.mem_coe.mp this
    exact Finset.mem_image.mpr ⟨u, hu_cut, rfl⟩
  have hZ₂_sub_img : Z₂_orig ⊆ (next₂.forest.leaves ∪ next₂.forest.deg3Verts).image
      (fun u => (inducedOrigV S.graph M_2).getD u 0) := by
    intro v hv
    obtain ⟨hvlt, hvM⟩ := Finset.mem_filter.mp hv
    rw [Finset.mem_range] at hvlt
    rw [hM_Z₂, flatLiftMask_inducedOrigV_ne_zero_iff S.graph M_2 mask₂ hvlt] at hvM
    rcases hvM with ⟨u, hu, hmu, rfl⟩
    have hu_cut : u ∈ next₂.forest.leaves ∪ next₂.forest.deg3Verts := by
      have : u ∈ markSet mask₂ := ⟨hmask₂_len.symm ▸ hu, hmu⟩
      rw [hmask₂_set] at this; exact Finset.mem_coe.mp this
    exact Finset.mem_image.mpr ⟨u, hu_cut, rfl⟩
  have hZ_eq_union : Z = Z₁_orig ∪ Z₂_orig := by
    ext v; simp only [Z, Z₁_orig, Z₂_orig, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hvlt, hvM⟩
      rw [hM_Z, flatUnionMask_getD_ne_zero_iff S.graph.n _ _ hvlt] at hvM
      exact hvM.imp (fun h => ⟨hvlt, h⟩) (fun h => ⟨hvlt, h⟩)
    · rintro (⟨hvlt, h⟩ | ⟨hvlt, h⟩)
      · exact ⟨hvlt, by rw [hM_Z, flatUnionMask_getD_ne_zero_iff S.graph.n _ _ hvlt]; exact Or.inl h⟩
      · exact ⟨hvlt, by rw [hM_Z, flatUnionMask_getD_ne_zero_iff S.graph.n _ _ hvlt]; exact Or.inr h⟩
  have hZ₁_card : Z₁_orig.card < 4 * p ^ 3 :=
    lt_of_le_of_lt ((Finset.card_le_card hZ₁_sub_img).trans Finset.card_image_le) hcut₁_card
  have hZ₂_card : Z₂_orig.card < 4 * p ^ 3 :=
    lt_of_le_of_lt ((Finset.card_le_card hZ₂_sub_img).trans Finset.card_image_le) hcut₂_card
  have hZ_card : Z.card < 8 * p ^ 3 := by
    rw [hZ_eq_union]
    have := Finset.card_union_le Z₁_orig Z₂_orig
    wr_omega
  have hZ₁_CI0 : ∀ z ∈ Z₁_orig, z ∈ CI0.verts := by
    intro z hz
    obtain ⟨hzlt, hzM⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_range] at hzlt
    rw [hM_Z₁, flatLiftMask_inducedOrigV_ne_zero_iff S.graph M_CI0 mask₁ hzlt] at hzM
    rcases hzM with ⟨u, hu, _, rfl⟩
    have hm := (subOrigV_getD_lt_and_pred hu).2
    simp only [markPred, decide_eq_true_eq] at hm
    exact (hM_CI0 _ (subOrigV_getD_lt_and_pred hu).1).mp hm
  have hZ₂_CI0 : ∀ z ∈ Z₂_orig, z ∈ CI0.verts := by
    intro z hz
    obtain ⟨hzlt, hzM⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_range] at hzlt
    rw [hM_Z₂, flatLiftMask_inducedOrigV_ne_zero_iff S.graph M_2 mask₂ hzlt] at hzM
    rcases hzM with ⟨u, hu, _, rfl⟩
    have hm : (flatDiffMask S.graph.n M_CI0 M_Z₁).getD ((inducedOrigV S.graph M_2).getD u 0) 0 ≠ 0 := by
      have h := (subOrigV_getD_lt_and_pred hu).2
      simp only [markPred, decide_eq_true_eq] at h
      exact hM_2 ▸ h
    exact (hM_CI0 _ hzlt).mp ((flatDiffMask_getD_ne_zero_iff S.graph.n _ _ hzlt).mp hm).1
  have hZ_CI0 : ∀ z ∈ Z, z ∈ CI0.verts := by
    intro z hz; rw [hZ_eq_union] at hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hZ₁_CI0 z h
    · exact hZ₂_CI0 z h
  -- 2. Unblocked columns miss `Z₁` and `Z₂`
  have hpart₁_disj : ∀ i j : Fin w, i ≠ j →
      Disjoint (flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i))
               (flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts j)) := by
    intro i j hne; refine Finset.disjoint_left.mpr fun u hui huj => ?_
    exact (D.innerHVerts_disj_col i j hne _ (Finset.mem_filter.mp hui).2).2
      (Finset.mem_filter.mp huj).2
  have hpart₁_sub : ∀ i : Fin w, flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i) ⊆
      unionFamily (flatConsecutiveFamily hw2 (fun j => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts j))) := by
    intro i u hu
    rw [flatConsecutiveFamily_union]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩
  have hcol_no_Z₁ : ∀ i : Fin w, next₁.columns.getD i.1 0 = 0 → ∀ v ∈ D.innerHVerts i, v ∉ Z₁_orig := by
    intro i hi0 v hv hvZ₁
    have hdisj := flatForest_cut_disjoint_unblocked next₁ _ _ hrep₁ hpart₁_disj hpart₁_sub hleaf₁ i hi0
    obtain ⟨hvlt, hvM⟩ := Finset.mem_filter.mp hvZ₁
    rw [Finset.mem_range] at hvlt
    rw [hM_Z₁, flatLiftMask_inducedOrigV_ne_zero_iff S.graph M_CI0 mask₁ hvlt] at hvM
    rcases hvM with ⟨u, hu, hmu, heq⟩
    have hu_part : u ∈ flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, heq.symm ▸ hv⟩
    have hu_cut : u ∈ next₁.forest.leaves ∪ next₁.forest.deg3Verts := by
      have : u ∈ markSet mask₁ := ⟨hmask₁_len.symm ▸ hu, hmu⟩
      rw [hmask₁_set] at this; exact Finset.mem_coe.mp this
    exact Finset.disjoint_left.mp hdisj hu_part hu_cut
  have hpart₂_disj : ∀ k₁ k₂ : Fin w_sub, k₁ ≠ k₂ →
      Disjoint (flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k₁)))
               (flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k₂))) := by
    intro k₁ k₂ hne; refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    exact (D.innerHVerts_disj_col (f₁ k₁) (f₁ k₂) (fun h => hne (hf₁_mono.injective h)) _
      (Finset.mem_filter.mp hu1).2).2 (Finset.mem_filter.mp hu2).2
  have hpart₂_sub : ∀ k : Fin w_sub, flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k)) ⊆
      unionFamily (flatConsecutiveFamily hw_sub2 (fun j => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ j)))) := by
    intro k u hu
    rw [flatConsecutiveFamily_union]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩
  have hcol_no_Z₂ : ∀ k : Fin w_sub, next₂.columns.getD k.1 0 = 0 →
      ∀ v ∈ D.innerHVerts (f₁ k), v ∉ Z₂_orig := by
    intro k hk0 v hv hvZ₂
    have hdisj := flatForest_cut_disjoint_unblocked next₂ _ _ hrep₂ hpart₂_disj hpart₂_sub hleaf₂ k hk0
    obtain ⟨hvlt, hvM⟩ := Finset.mem_filter.mp hvZ₂
    rw [Finset.mem_range] at hvlt
    rw [hM_Z₂, flatLiftMask_inducedOrigV_ne_zero_iff S.graph M_2 mask₂ hvlt] at hvM
    rcases hvM with ⟨u, hu, hmu, heq⟩
    have hu_part : u ∈ flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, heq.symm ▸ hv⟩
    have hu_cut : u ∈ next₂.forest.leaves ∪ next₂.forest.deg3Verts := by
      have : u ∈ markSet mask₂ := ⟨hmask₂_len.symm ▸ hu, hmu⟩
      rw [hmask₂_set] at this; exact Finset.mem_coe.mp this
    exact Finset.disjoint_left.mp hdisj hu_part hu_cut
  have hH_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z := by
    intro i hi v hv hvZ
    have hnot : ¬ blockedAll.getD i.1 0 ≠ 0 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [hblockedAll_iff i] at hnot
    push Not at hnot
    obtain ⟨hi1, hi2, _⟩ := hnot
    obtain ⟨k, rfl⟩ := hf₁_surj i hi1
    have hk2 : next₂.columns.getD k.1 0 = 0 := hi2 k rfl
    rw [hZ_eq_union] at hvZ
    rcases Finset.mem_union.mp hvZ with hv1 | hv2
    · exact hcol_no_Z₁ (f₁ k) hi1 v hv hv1
    · exact hcol_no_Z₂ k hk2 v hv hv2
  have hpO_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z := by
    intro i hi v hv hvZ
    rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
    have hvCI := hZ_CI0 _ hvZ
    have h1 : D.xLo i r0 ≤ idx := by
      by_contra hlt; exact D.hxy_not_inner i r0 idx hidx (Or.inl (by wr_omega)) hvCI
    have h2 : idx ≤ D.yHi i r0 := by
      by_contra hgt; exact D.hxy_not_inner i r0 idx hidx (Or.inr (by wr_omega)) hvCI
    exact hH_noZ i hi _ (Or.inl ((pathSlice_verts_mem _ _ _).mpr ⟨idx, h1, h2, hidx, rfl⟩)) hvZ
  -- 3. `M_3` characterization
  have hM_3_iff : ∀ v < S.graph.n, M_3.getD v 0 ≠ 0 ↔ v ∈ CI0.verts ∧ v ∉ Z := by
    intro v hv
    rw [hM_3, flatDiffMask_getD_ne_zero_iff S.graph.n _ _ hv, hM_CI0 v hv]
    simp only [Z, Finset.mem_filter, Finset.mem_range, hv, true_and, ne_eq, not_not]; rfl
  have hM_2_iff : ∀ v < S.graph.n, M_2.getD v 0 ≠ 0 ↔ v ∈ CI0.verts ∧ v ∉ Z₁_orig := by
    intro v hv
    rw [hM_2, flatDiffMask_getD_ne_zero_iff S.graph.n _ _ hv, hM_CI0 v hv]
    simp only [Z₁_orig, Finset.mem_filter, Finset.mem_range, hv, true_and, ne_eq, not_not]; rfl
  -- 4. Bound `𝒴.card < 96 * p ^ 3`
  let 𝒴₁ : Finset (Fin w) := Finset.univ.filter fun i => next₁.columns.getD i.1 0 ≠ 0
  let 𝒴₂ : Finset (Fin w) := (Finset.univ.filter fun k : Fin w_sub => next₂.columns.getD k.1 0 ≠ 0).image f₁
  let HitComps : Finset ℕ := (Finset.range numComp).filter fun c =>
    ∃ u < H₃.n, lab3.getD u 0 ≠ 0 ∧ next₁.columns.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c
  -- Every component `c < numComp` sees at most 2 columns outside `𝒴₁ ∪ 𝒴₂`
  let colOfComp (c : ℕ) : Finset (Fin w) := Finset.univ.filter fun i =>
    i ∉ 𝒴₁ ∧ i ∉ 𝒴₂ ∧ ∃ x ∈ N_comp c, lab3.getD x 0 = i.1 + 1
  have hcolOfComp_le2 : ∀ c < numComp, (colOfComp c).card ≤ 2 := by
    intro c hc
    by_contra hgt
    have h3 : 3 ≤ (colOfComp c).card := by wr_omega
    obtain ⟨j₁, hj1, j₂, hj2, j₃, hj3, hne12, hne13, hne23⟩ :=
      Finset.two_lt_card.mp (show 2 < (colOfComp c).card by wr_omega)
    have hmem_info : ∀ j ∈ colOfComp c,
        ∃ (k : Fin w_sub) (x u : ℕ), f₁ k = j ∧ next₂.columns.getD k.1 0 = 0 ∧
          x < H₃.n ∧ x ∈ X_rem ∧ lab3.getD x 0 = j.1 + 1 ∧
          u < H₃.n ∧ u ∉ X_rem ∧ L_comp.getD u 0 = c ∧ H₃.adj.Adj u x := by
      intro j hj
      obtain ⟨hj1', hj2', x, hxN, hxlab⟩ := (Finset.mem_filter.mp hj).2
      have hj1_z : next₁.columns.getD j.1 0 = 0 := by
        by_contra hne; exact hj1' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      obtain ⟨k, rfl⟩ := hf₁_surj j hj1_z
      have hk2_z : next₂.columns.getD k.1 0 = 0 := by
        by_contra hne
        exact hj2' (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
      obtain ⟨hxlt, hxX, u, hult, huX, huL, hadj⟩ := ((hCO.2.2.2.2.2.2.2 c hc).2 x).mp hxN
      exact ⟨k, x, u, rfl, hk2_z, hxlt, hxX, hxlab, hult, huX, huL, hadj⟩
    obtain ⟨k₁, x₁, u₁, rfl, hk1z, hx1_lt, hx1X, hx1lab, hu1_lt, hu1X, hu1L, hadj1⟩ := hmem_info _ hj1
    obtain ⟨k₂, x₂, u₂, rfl, hk2z, hx2_lt, hx2X, hx2lab, hu2_lt, hu2X, hu2L, hadj2⟩ := hmem_info _ hj2
    obtain ⟨k₃, x₃, u₃, rfl, hk3z, hx3_lt, hx3X, hx3lab, hu3_lt, hu3X, hu3L, hadj3⟩ := hmem_info _ hj3
    have hkne12 : k₁.1 ≠ k₂.1 := fun h => hne12 (by rw [Fin.ext h])
    have hkne13 : k₁.1 ≠ k₃.1 := fun h => hne13 (by rw [Fin.ext h])
    have hkne23 : k₂.1 ≠ k₃.1 := fun h => hne23 (by rw [Fin.ext h])
    -- Pick two of `{k₁, k₂, k₃}` that are `SeqIndep`!
    have hind_ex : ∃ (ka kb : Fin w_sub) (xa xb ua ub : ℕ),
        SeqIndep ka kb ∧
        next₂.columns.getD ka.1 0 = 0 ∧ next₂.columns.getD kb.1 0 = 0 ∧
        xa < H₃.n ∧ lab3.getD xa 0 = (f₁ ka).1 + 1 ∧
        xb < H₃.n ∧ lab3.getD xb 0 = (f₁ kb).1 + 1 ∧
        ua < H₃.n ∧ ua ∉ X_rem ∧ L_comp.getD ua 0 = c ∧ H₃.adj.Adj ua xa ∧
        ub < H₃.n ∧ ub ∉ X_rem ∧ L_comp.getD ub 0 = c ∧ H₃.adj.Adj ub xb := by
      by_cases h12 : SeqIndep k₁ k₂
      · exact ⟨k₁, k₂, x₁, x₂, u₁, u₂, h12, hk1z, hk2z, hx1_lt, hx1lab, hx2_lt, hx2lab,
          hu1_lt, hu1X, hu1L, hadj1, hu2_lt, hu2X, hu2L, hadj2⟩
      · by_cases h13 : SeqIndep k₁ k₃
        · exact ⟨k₁, k₃, x₁, x₃, u₁, u₃, h13, hk1z, hk3z, hx1_lt, hx1lab, hx3_lt, hx3lab,
            hu1_lt, hu1X, hu1L, hadj1, hu3_lt, hu3X, hu3L, hadj3⟩
        · have h23 : SeqIndep k₂ k₃ := by unfold SeqIndep at h12 h13 ⊢; wr_omega
          exact ⟨k₂, k₃, x₂, x₃, u₂, u₃, h23, hk2z, hk3z, hx2_lt, hx2lab, hx3_lt, hx3lab,
            hu2_lt, hu2X, hu2L, hadj2, hu3_lt, hu3X, hu3L, hadj3⟩
    obtain ⟨ka, kb, xa, xb, ua, ub, hind, hkaz, hkbz, hxa_lt, hxalab, hxb_lt, hxblab,
      hua_lt, huaX, huaL, hadja, hub_lt, hubX, hubL, hadjb⟩ := hind_ex
    -- Build a walk in `H₃ - X_rem` from `ua` to `ub`, prepend `xa`, append `xb`, lift to `H₂`!
    have hreach : (H₃.adj.induce {v : ℕ | v < H₃.n ∧ v ∉ X_rem}).Reachable
        ⟨ua, hua_lt, huaX⟩ ⟨ub, hub_lt, hubX⟩ :=
      (hCO.2.2.2.2.1 ua hua_lt huaX ub hub_lt hubX).mp (huaL.trans hubL.symm)
    obtain ⟨w_mid⟩ := hreach
    -- Map `H₃` vertices into `H₂` vertices via `origV₃` then `subNewId (markPred M_2)`
    have h3to2_lt : ∀ v < H₃.n, subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0) < H₂.n := by
      intro v hv
      obtain ⟨hvlt, hvm3⟩ := subOrigV_getD_lt_and_pred hv
      simp only [markPred, decide_eq_true_eq] at hvm3
      obtain ⟨hvCI, hvZ⟩ := (hM_3_iff _ hvlt).mp hvm3
      have hvm2 : markPred M_2 ((inducedOrigV S.graph M_3).getD v 0) = true := by
        simp only [markPred, decide_eq_true_eq]
        exact (hM_2_iff _ hvlt).mpr ⟨hvCI, fun h => hvZ (hZ_eq_union ▸ Finset.mem_union_left _ h)⟩
      exact subNewId_lt hvlt hvm2
    have h3to2_orig : ∀ v < H₃.n,
        (inducedOrigV S.graph M_2).getD (subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0)) 0 =
          (inducedOrigV S.graph M_3).getD v 0 := by
      intro v hv
      obtain ⟨hvlt, hvm3⟩ := subOrigV_getD_lt_and_pred hv
      simp only [markPred, decide_eq_true_eq] at hvm3
      obtain ⟨hvCI, hvZ⟩ := (hM_3_iff _ hvlt).mp hvm3
      have hvm2 : markPred M_2 ((inducedOrigV S.graph M_3).getD v 0) = true := by
        simp only [markPred, decide_eq_true_eq]
        exact (hM_2_iff _ hvlt).mpr ⟨hvCI, fun h => hvZ (hZ_eq_union ▸ Finset.mem_union_left _ h)⟩
      exact subOrigV_getD_subNewId hvlt hvm2
    have h3to2_adj : ∀ {u v : ℕ}, u < H₃.n → v < H₃.n → H₃.adj.Adj u v →
        H₂.adj.Adj (subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD u 0))
                   (subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0)) := by
      intro u v hu hv hadj
      rw [inducedGraph_adj_iff hS.1 M_2 (h3to2_lt u hu) (h3to2_lt v hv), h3to2_orig u hu, h3to2_orig v hv]
      exact (inducedGraph_adj_iff hS.1 M_3 hu hv).mp hadj
    have h3to2_noZ₂ : ∀ v < H₃.n,
        subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0) ∉
          next₂.forest.leaves ∪ next₂.forest.deg3Verts := by
      intro v hv hcut
      obtain ⟨hvlt, hvm3⟩ := subOrigV_getD_lt_and_pred hv
      simp only [markPred, decide_eq_true_eq] at hvm3
      have hvZ := ((hM_3_iff _ hvlt).mp hvm3).2
      have hmem_m : subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0) ∈ markSet mask₂ := by
        rw [hmask₂_set]; exact Finset.mem_coe.mpr hcut
      have hvZ₂ : (inducedOrigV S.graph M_3).getD v 0 ∈ Z₂_orig := by
        have hvlt' : (inducedOrigV S.graph M_3).getD v 0 < S.graph.n := hvlt
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvlt', ?_⟩
        rw [hM_Z₂, flatLiftMask_inducedOrigV_ne_zero_iff S.graph M_2 mask₂ hvlt']
        exact ⟨_, h3to2_lt v hv, hmem_m.2, h3to2_orig v hv⟩
      exact hvZ (hZ_eq_union ▸ Finset.mem_union_right _ hvZ₂)
    have h3to2_noFam : ∀ v < H₃.n, v ∉ X_rem →
        subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0) ∉
          unionFamily (flatConsecutiveFamily hw_sub2 (fun k => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))) := by
      intro v hv hvX hfam
      rw [flatConsecutiveFamily_union] at hfam
      rcases Finset.mem_biUnion.mp hfam with ⟨k, _, hvk⟩
      have hv_col : (inducedOrigV S.graph M_3).getD v 0 ∈ D.innerHVerts (f₁ k) := by
        have h := (Finset.mem_filter.mp hvk).2
        rwa [h3to2_orig v hv] at h
      have hvlt := (subOrigV_getD_lt_and_pred hv).1
      have hlab_v : lab3.getD v 0 = (f₁ k).1 + 1 := by
        rw [hlab3_val v hv]; exact (hcolLab_eq (f₁ k) hvlt).mpr hv_col
      apply hvX
      refine ⟨by rw [flatUnblockedVertMask_length]; exact hv, ?_⟩
      rw [flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 next₁.columns hv, hlab_v]
      exact ⟨by wr_omega, by simpa using hf₁_z k⟩
    -- Build walk in `H₂` from `phi xa` to `phi xb` via `w_mid`
    let phi : ℕ → ℕ := fun v => subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0)
    have hmid_walk : ∀ {p₁ p₂ : {v : ℕ // v < H₃.n ∧ v ∉ X_rem}}
        (w₀ : (H₃.adj.induce {v : ℕ | v < H₃.n ∧ v ∉ X_rem}).Walk p₁ p₂),
        ∃ w₂ : H₂.adj.Walk (phi p₁.1) (phi p₂.1),
          ∀ z ∈ w₂.support, ∃ v < H₃.n, v ∉ X_rem ∧ z = phi v := by
      intro p₁ p₂ w₀
      induction w₀ with
      | @nil a =>
        exact ⟨SimpleGraph.Walk.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          exact ⟨a.1, a.2.1, a.2.2, hz⟩⟩
      | @cons a b d hab _ ih =>
        obtain ⟨w₂, hw₂⟩ := ih
        refine ⟨SimpleGraph.Walk.cons (h3to2_adj a.2.1 b.2.1 hab) w₂, fun z hz => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨a.1, a.2.1, a.2.2, rfl⟩
        · exact hw₂ z hz
    obtain ⟨w₂_mid, hw₂_mid⟩ := hmid_walk w_mid
    let w₂_full : H₂.adj.Walk (phi xa) (phi xb) :=
      SimpleGraph.Walk.cons (h3to2_adj hxa_lt hua_lt hadja.symm)
        (w₂_mid.append (SimpleGraph.Walk.cons (h3to2_adj hub_lt hxb_lt hadjb) SimpleGraph.Walk.nil))
    let p₂ := w₂_full.toPath
    have hphi_ne : phi xa ≠ phi xb := by
      intro heq
      have hox := congrArg (fun z => (inducedOrigV S.graph M_2).getD z 0) heq
      rw [h3to2_orig xa hxa_lt, h3to2_orig xb hxb_lt] at hox
      have hlab_eq : lab3.getD xa 0 = lab3.getD xb 0 := by
        rw [hlab3_val xa hxa_lt, hlab3_val xb hxb_lt, hox]
      rw [hxalab, hxblab] at hlab_eq
      have hfeq : f₁ ka = f₁ kb := Fin.ext (by wr_omega)
      have hkeq := hf₁_mono.injective hfeq
      unfold SeqIndep at hind; rw [hkeq] at hind; wr_omega
    have hp₂_pos : 0 < p₂.1.length := by
      by_contra h0
      have hlen0 : p₂.1.length = 0 := by wr_omega
      exact hphi_ne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
    have hp₂_sub : ∀ z ∈ p₂.1.support, z ∈ w₂_full.support :=
      fun z hz => SimpleGraph.Walk.support_toPath_subset_support w₂_full hz
    have hw₂_full_sup : ∀ z ∈ w₂_full.support, z = phi xa ∨ z = phi xb ∨ ∃ v < H₃.n, v ∉ X_rem ∧ z = phi v := by
      intro z hz
      simp only [w₂_full, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inl rfl
      · rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
        rcases hz with hmid | hend
        · exact Or.inr (Or.inr (hw₂_mid z hmid))
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hend
          exact Or.inr (Or.inl hend)
    have hhit := hhit₂ (phi xa) (phi xb) p₂.1 p₂.2 hp₂_pos
      (fun z hz => by
        rcases hw₂_full_sup z (hp₂_sub z hz) with rfl | rfl | ⟨v, hv, _, rfl⟩
        · exact h3to2_lt xa hxa_lt
        · exact h3to2_lt xb hxb_lt
        · exact h3to2_lt v hv)
      (fun z hz hza hzb => by
        rcases hw₂_full_sup z (hp₂_sub z hz) with h | h | ⟨v, hv, hvX, rfl⟩
        · exact (hza h).elim
        · exact (hzb h).elim
        · exact h3to2_noFam v hv hvX)
      (fun z hz => by
        rcases hw₂_full_sup z (hp₂_sub z hz) with rfl | rfl | ⟨v, hv, _, rfl⟩
        · exact h3to2_noZ₂ xa hxa_lt
        · exact h3to2_noZ₂ xb hxb_lt
        · exact h3to2_noZ₂ v hv)
      ka kb
      (by
        have hlt_a : (inducedOrigV S.graph M_3).getD xa 0 < S.graph.n := (subOrigV_getD_lt_and_pred hxa_lt).1
        rw [h3to2_orig xa hxa_lt, flatRemapLabels_getD _ _ _ hlt_a]
        have h1 : colLab.getD ((inducedOrigV S.graph M_3).getD xa 0) 0 = (f₁ ka).1 + 1 := by
          rw [← hlab3_val xa hxa_lt]; exact hxalab
        dsimp only; rw [h1]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact (hf₁_map (f₁ ka) ka).mpr rfl)
      (by
        have hlt_b : (inducedOrigV S.graph M_3).getD xb 0 < S.graph.n := (subOrigV_getD_lt_and_pred hxb_lt).1
        rw [h3to2_orig xb hxb_lt, flatRemapLabels_getD _ _ _ hlt_b]
        have h1 : colLab.getD ((inducedOrigV S.graph M_3).getD xb 0) 0 = (f₁ kb).1 + 1 := by
          rw [← hlab3_val xb hxb_lt]; exact hxblab
        dsimp only; rw [h1]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact (hf₁_map (f₁ kb) kb).mpr rfl)
      hind
    rcases hhit with h | h
    · exact h hkaz
    · exact h hkbz
  -- Bound `HitComps.card ≤ 𝒴₁.card + 3 * Z.card`
  let compOf : ℕ → ℕ := fun v => L_comp.getD (subNewId (markPred M_3) v) 0
  have hHitComps_sub : HitComps ⊆ 𝒴₁.biUnion fun i => (D.innerColumnVerts i \ Z).image compOf := by
    intro c hc
    obtain ⟨_, u, hu_lt, hlab_ne, hblk_ne, huL⟩ := Finset.mem_filter.mp hc
    have hvlt := (subOrigV_getD_lt_and_pred hu_lt).1
    have hlab_le : lab3.getD u 0 ≤ w := by
      rw [hlab3_val u hu_lt]; exact hcolLab_le hvlt
    let i : Fin w := ⟨lab3.getD u 0 - 1, by wr_omega⟩
    have hi_Y1 : i ∈ 𝒴₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk_ne⟩
    refine Finset.mem_biUnion.mpr ⟨i, hi_Y1, Finset.mem_image.mpr ⟨(inducedOrigV S.graph M_3).getD u 0, ?_, ?_⟩⟩
    · refine Finset.mem_sdiff.mpr ⟨(D.mem_innerColumnVerts i _).mpr ⟨hvlt, ?_⟩, ?_⟩
      · have hlv := hlab3_val u hu_lt
        exact (hcolLab_eq i hvlt).mp (by change colLab.getD ((inducedOrigV S.graph M_3).getD u 0) 0 = i.1 + 1; rw [← hlv]; dsimp [i]; wr_omega)
      · have hvm3 := (subOrigV_getD_lt_and_pred hu_lt).2
        simp only [markPred, decide_eq_true_eq] at hvm3
        exact ((hM_3_iff _ hvlt).mp hvm3).2
    · dsimp only [compOf]
      rw [inducedOrigV, subNewId_subOrigV_getD hu_lt, huL]
  have hHitComps_card : HitComps.card ≤ 𝒴₁.card + 3 * Z.card := by
    have h1 := (Finset.card_le_card hHitComps_sub).trans Finset.card_biUnion_le
    have h2 : ∑ i ∈ 𝒴₁, ((D.innerColumnVerts i \ Z).image compOf).card ≤
        ∑ i ∈ 𝒴₁, (1 + 3 * (D.innerColumnVerts i ∩ Z).card) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi1 : next₁.columns.getD i.1 0 ≠ 0 := (Finset.mem_filter.mp hi).2
      refine ov_innerHVerts_minus_Z_comp_bound D i Z compOf fun u v hu hv huZ hvZ hadj => ?_
      have huCI := (D.innerHVerts_sub_CI0 i u hu).1
      have hvCI := (D.innerHVerts_sub_CI0 i v hv).1
      have hu_lt : u < S.graph.n := (D.innerHVerts_sub_CI0 i u hu).2
      have hv_lt : v < S.graph.n := (D.innerHVerts_sub_CI0 i v hv).2
      have hum : markPred M_3 u = true := by
        simp only [markPred, decide_eq_true_eq]; exact (hM_3_iff u hu_lt).mpr ⟨huCI, huZ⟩
      have hvm : markPred M_3 v = true := by
        simp only [markPred, decide_eq_true_eq]; exact (hM_3_iff v hv_lt).mpr ⟨hvCI, hvZ⟩
      have hu'_lt : subNewId (markPred M_3) u < H₃.n := subNewId_lt hu_lt hum
      have hv'_lt : subNewId (markPred M_3) v < H₃.n := subNewId_lt hv_lt hvm
      have hu'_out : subNewId (markPred M_3) u ∉ X_rem := by
        intro hmem
        have hnz := (flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 next₁.columns hu'_lt).mp hmem.2
        have hlu : lab3.getD (subNewId (markPred M_3) u) 0 = i.1 + 1 := by
          rw [hlab3_val _ hu'_lt, inducedOrigV, subOrigV_getD_subNewId hu_lt hum]
          exact (hcolLab_eq i hu_lt).mpr hu
        rw [hlu] at hnz; simp only [Nat.add_sub_cancel] at hnz; exact hi1 hnz.2
      have hv'_out : subNewId (markPred M_3) v ∉ X_rem := by
        intro hmem
        have hnz := (flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 next₁.columns hv'_lt).mp hmem.2
        have hlv : lab3.getD (subNewId (markPred M_3) v) 0 = i.1 + 1 := by
          rw [hlab3_val _ hv'_lt, inducedOrigV, subOrigV_getD_subNewId hv_lt hvm]
          exact (hcolLab_eq i hv_lt).mpr hv
        rw [hlv] at hnz; simp only [Nat.add_sub_cancel] at hnz; exact hi1 hnz.2
      have hadj' : H₃.adj.Adj (subNewId (markPred M_3) u) (subNewId (markPred M_3) v) := by
        rw [inducedGraph_adj_iff hS.1 M_3 hu'_lt hv'_lt, inducedOrigV,
          subOrigV_getD_subNewId hu_lt hum, subOrigV_getD_subNewId hv_lt hvm]
        exact hadj
      exact (hCO.2.2.2.2.1 _ hu'_lt hu'_out _ hv'_lt hv'_out).mpr (SimpleGraph.Adj.reachable hadj')
    have hdisj_Z : (𝒴₁ : Set (Fin w)).PairwiseDisjoint fun i => D.innerColumnVerts i ∩ Z := by
      intro i _ j _ hne
      exact (D.innerColumnVerts_disjoint i j hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hsum_Z : ∑ i ∈ 𝒴₁, (D.innerColumnVerts i ∩ Z).card ≤ Z.card := by
      rw [← Finset.card_biUnion hdisj_Z]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    have hsum_split : ∑ i ∈ 𝒴₁, (1 + 3 * (D.innerColumnVerts i ∩ Z).card) =
        𝒴₁.card + 3 * ∑ i ∈ 𝒴₁, (D.innerColumnVerts i ∩ Z).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum]
    wr_omega
  -- Combine `𝒴 ⊆ 𝒴₁ ∪ 𝒴₂ ∪ HitComps.biUnion colOfComp`
  have h𝒴_sub : 𝒴 ⊆ 𝒴₁ ∪ 𝒴₂ ∪ HitComps.biUnion colOfComp := by
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    rw [hblockedAll_iff i] at hne
    by_cases h1 : i ∈ 𝒴₁
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · by_cases h2 : i ∈ 𝒴₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · rcases hne with h1' | ⟨k, rfl, hk2⟩ | ⟨c, hc, hhit_c, x, hxN, hxlab⟩
        · exact (h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩)).elim
        · exact (h2 (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩, rfl⟩)).elim
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hhit_c⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, x, hxN, hxlab⟩
  have h𝒴_card : 𝒴.card < 96 * p ^ 3 := by
    have h1 := Finset.card_le_card h𝒴_sub
    have h2 := Finset.card_union_le (𝒴₁ ∪ 𝒴₂) (HitComps.biUnion colOfComp)
    have h3 := Finset.card_union_le 𝒴₁ 𝒴₂
    have h4 : (HitComps.biUnion colOfComp).card ≤ 2 * HitComps.card := by
      calc (HitComps.biUnion colOfComp).card
          ≤ ∑ c ∈ HitComps, (colOfComp c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ HitComps, 2 := Finset.sum_le_sum fun c hc =>
            hcolOfComp_le2 c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
        _ = 2 * HitComps.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hY2_card : 𝒴₂.card < 12 * p ^ 3 :=
      lt_of_le_of_lt Finset.card_image_le hblk₂_card
    have hY1_card : 𝒴₁.card < 12 * p ^ 3 := hblk₁_card
    wr_omega
  -- 5. Jump-hitting property
  have hno_jumps : ∀ (J : List ℕ) (i₁ i₂ : Fin w),
      IsSimplePath S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
      (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ →
      i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴 := by
    -- Helper: if `i₁ ∈ 𝒴₁`, then `i₂ ∈ 𝒴` (using `compOff` on `H₃`)
    have hstep_pass3 : ∀ (J : List ℕ) (i₁ i₂ : Fin w),
        IsSimplePath S.graph.adj J → 2 ≤ J.length →
        (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
        (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
        (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
        (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
        next₁.columns.getD i₁.1 0 ≠ 0 →
        i₂ ∈ 𝒴 := by
      intro J i₁ i₂ hJp hJlen hJCI hJin ⟨u, hu, hJhd⟩ ⟨v, hv, hJtl⟩ hi1_blk
      by_cases hi2_blk : next₁.columns.getD i₂.1 0 ≠ 0
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockedAll_iff i₂).mpr (Or.inl hi2_blk)⟩
      · push Not at hi2_blk
        have hJlt : ∀ x ∈ J, x < S.graph.n := fun x hx => by
          rcases (hJCI x hx).1 with hI | hC
          · exact (T.inner_outer_partition hR hCyl arcChoice
              (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)).1.1 x hI
          · exact (hN.grounded r0).1.2.2.2.2.1 x hC
        have hJM3 : ∀ x ∈ J, M_3.getD x 0 ≠ 0 := fun x hx =>
          (hM_3_iff x (hJlt x hx)).mpr (hJCI x hx)
        have hpos : 0 < J.length := by wr_omega
        have h0eq : J[0]'hpos = u := by
          rw [List.head?_eq_some_head hJp.1, List.head_eq_getElem_zero] at hJhd
          exact Option.some.inj hJhd
        have hleq : J[J.length - 1]'(by wr_omega) = v := by
          rw [List.getLast?_eq_getLast_of_ne_nil hJp.1, List.getLast_eq_getElem] at hJtl
          exact Option.some.inj hJtl
        have hidx_lt : ∀ k (hk : k < J.length), subNewId (markPred M_3) (J[k]'hk) < H₃.n := fun k hk =>
          subNewId_lt (hJlt _ (List.getElem_mem hk))
            (by simp only [markPred, decide_eq_true_eq]; exact hJM3 _ (List.getElem_mem hk))
        have hidx_orig : ∀ k (hk : k < J.length),
            (inducedOrigV S.graph M_3).getD (subNewId (markPred M_3) (J[k]'hk)) 0 = J[k]'hk := fun k hk =>
          subOrigV_getD_subNewId (hJlt _ (List.getElem_mem hk))
            (by simp only [markPred, decide_eq_true_eq]; exact hJM3 _ (List.getElem_mem hk))
        -- Every prefix vertex `k ≤ J.length - 2` maps outside `X_rem`
        have hpref_out : ∀ k (hk : k < J.length - 1),
            subNewId (markPred M_3) (J[k]'(by wr_omega)) ∉ X_rem := by
          intro k hk hmem
          have hk' : k < J.length := by wr_omega
          have hnz := (flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 next₁.columns (hidx_lt k hk')).mp hmem.2
          rw [hlab3_val _ (hidx_lt k hk'), hidx_orig k hk'] at hnz
          by_cases hk0 : k = 0
          · subst hk0
            rw [h0eq, (hcolLab_eq i₁ (hJlt _ (h0eq ▸ List.getElem_mem hpos))).mpr hu] at hnz
            simp only [Nat.add_sub_cancel] at hnz
            exact hi1_blk hnz.2
          · have hlt_w := hcolLab_le (hJlt _ (List.getElem_mem hk'))
            let j : Fin w := ⟨colLab.getD (J[k]'hk') 0 - 1, by wr_omega⟩
            have hj_mem : J[k]'hk' ∈ D.innerHVerts j :=
              (hcolLab_eq j (hJlt _ (List.getElem_mem hk'))).mp (by dsimp [j]; wr_omega)
            have hin : J[k]'hk' ∈ pathInner J :=
              mem_pathInner_of_getElem hJp.2.1 (by wr_omega) (by wr_omega)
            exact hJin _ hin j hj_mem
        -- Same `L_comp` along `k = 0 .. J.length - 2`
        have hcomp_same : ∀ k (hk : k < J.length - 1),
            L_comp.getD (subNewId (markPred M_3) (J[k]'(by wr_omega))) 0 =
              L_comp.getD (subNewId (markPred M_3) (J[0]'hpos)) 0 := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            have hadj_H3 : H₃.adj.Adj (subNewId (markPred M_3) (J[k]'(by wr_omega)))
                (subNewId (markPred M_3) (J[k + 1]'(by wr_omega))) := by
              rw [inducedGraph_adj_iff hS.1 M_3 (hidx_lt k (by wr_omega)) (hidx_lt (k + 1) (by wr_omega)),
                hidx_orig k (by wr_omega), hidx_orig (k + 1) (by wr_omega)]
              exact hJp.2.2 k (by wr_omega)
            have heq := (hCO.2.2.2.2.1 _ (hidx_lt k (by wr_omega)) (hpref_out k (by wr_omega))
              _ (hidx_lt (k + 1) (by wr_omega)) (hpref_out (k + 1) hk)).mpr (SimpleGraph.Adj.reachable hadj_H3)
            exact heq.symm.trans (ih (by wr_omega))
        let u' := subNewId (markPred M_3) (J[0]'hpos)
        let w' := subNewId (markPred M_3) (J[J.length - 2]'(by wr_omega))
        let v' := subNewId (markPred M_3) (J[J.length - 1]'(by wr_omega))
        let c := L_comp.getD u' 0
        have hc_lt : c < numComp := hCO.2.2.2.1 u' (hidx_lt 0 hpos) (hpref_out 0 (by wr_omega))
        have hu'_lab : lab3.getD u' 0 = i₁.1 + 1 := by
          rw [hlab3_val u' (hidx_lt 0 hpos), hidx_orig 0 hpos, h0eq]
          exact (hcolLab_eq i₁ (hJlt u (h0eq ▸ List.getElem_mem hpos))).mpr hu
        have hv'_lab : lab3.getD v' 0 = i₂.1 + 1 := by
          rw [hlab3_val v' (hidx_lt (J.length - 1) (by wr_omega)), hidx_orig (J.length - 1) (by wr_omega), hleq]
          exact (hcolLab_eq i₂ (hJlt v (hleq ▸ List.getElem_mem _))).mpr hv
        have hv'_X : v' ∈ X_rem := by
          refine ⟨by rw [flatUnblockedVertMask_length]; exact hidx_lt (J.length - 1) (by wr_omega), ?_⟩
          rw [flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 next₁.columns (hidx_lt (J.length - 1) (by wr_omega)),
            hv'_lab]
          exact ⟨by wr_omega, by simpa using hi2_blk⟩
        have hadj_wv : H₃.adj.Adj w' v' := by
          rw [inducedGraph_adj_iff hS.1 M_3 (hidx_lt (J.length - 2) (by wr_omega)) (hidx_lt (J.length - 1) (by wr_omega)),
            hidx_orig (J.length - 2) (by wr_omega), hidx_orig (J.length - 1) (by wr_omega)]
          have hstep := hJp.2.2 (J.length - 2) (by wr_omega)
          have hidx_eq : J.length - 2 + 1 = J.length - 1 := by wr_omega
          simpa only [hidx_eq] using hstep
        have hv'_N : v' ∈ N_comp c := ((hCO.2.2.2.2.2.2.2 c hc_lt).2 v').mpr
          ⟨hidx_lt (J.length - 1) (by wr_omega), hv'_X, w', hidx_lt (J.length - 2) (by wr_omega),
            hpref_out (J.length - 2) (by wr_omega), hcomp_same (J.length - 2) (by wr_omega), hadj_wv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockedAll_iff i₂).mpr (Or.inr (Or.inr ?_))⟩
        exact ⟨c, hc_lt, ⟨u', hidx_lt 0 hpos, by wr_omega, by rw [hu'_lab]; simpa using hi1_blk, rfl⟩,
          v', hv'_N, hv'_lab⟩
    intro J i₁ i₂ hJp hJlen hJCI hJin ⟨u, hu, hJhd⟩ ⟨v, hv, hJtl⟩ hind
    -- First, Pass 1 gives `i₁ ∈ 𝒴₁ ∨ i₂ ∈ 𝒴₁`
    have hJlt : ∀ x ∈ J, x < S.graph.n := fun x hx => by
      rcases (hJCI x hx).1 with hI | hC
      · exact (T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)).1.1 x hI
      · exact (hN.grounded r0).1.2.2.2.2.1 x hC
    have hJM1 : ∀ x ∈ J, M_CI0.getD x 0 ≠ 0 := fun x hx =>
      (hM_CI0 x (hJlt x hx)).mpr (hJCI x hx).1
    obtain ⟨p₁, hp₁_path, hp₁_len, hp₁_sup, hp₁_in⟩ :=
      inducedGraph_walk_of_list hS.1 M_CI0 J hJp.2.1 hJp.1 hJp.2.2 hJlt hJM1
    have hpos : 0 < J.length := by wr_omega
    have h0eq : J[0]'hpos = u := by
      rw [List.head?_eq_some_head hJp.1, List.head_eq_getElem_zero] at hJhd
      exact Option.some.inj hJhd
    have hleq : J[J.length - 1]'(by wr_omega) = v := by
      rw [List.getLast?_eq_getLast_of_ne_nil hJp.1, List.getLast_eq_getElem] at hJtl
      exact Option.some.inj hJtl
    have hor_end : next₁.columns.getD i₁.1 0 ≠ 0 ∨ next₁.columns.getD i₂.1 0 ≠ 0 := by
      refine hhit₁ _ _ p₁ hp₁_path (by wr_omega)
        (fun x hx => (hp₁_sup x hx).1)
        (fun x hx hx0 hxl hfam => by
          rw [flatConsecutiveFamily_union] at hfam
          rcases Finset.mem_biUnion.mp hfam with ⟨j, _, hxj⟩
          exact hJin _ (hp₁_in x hx hx0 hxl) j (Finset.mem_filter.mp hxj).2)
        (fun x hx hcut => by
          have hx_lt := (hp₁_sup x hx).1
          have hx_inJ := (hp₁_sup x hx).2
          have hmem_m : x ∈ markSet mask₁ := by rw [hmask₁_set]; exact Finset.mem_coe.mpr hcut
          have hxZ₁ : (inducedOrigV S.graph M_CI0).getD x 0 ∈ Z₁_orig := by
            have hxv : (inducedOrigV S.graph M_CI0).getD x 0 < S.graph.n :=
              (subOrigV_getD_lt_and_pred hx_lt).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxv, ?_⟩
            rw [hM_Z₁, flatLiftMask_inducedOrigV_ne_zero_iff S.graph M_CI0 mask₁ hxv]
            exact ⟨x, hx_lt, hmem_m.2, rfl⟩
          exact (hJCI _ hx_inJ).2 (hZ_eq_union ▸ Finset.mem_union_left _ hxZ₁))
        i₁ i₂
        (by
          rw [inducedOrigV, subOrigV_getD_subNewId (hJlt _ (List.getElem_mem hpos))
            (by simp only [markPred, decide_eq_true_eq]; exact hJM1 _ (List.getElem_mem hpos)), h0eq]
          exact (hcolLab_eq i₁ (hJlt _ (h0eq ▸ List.getElem_mem hpos))).mpr hu)
        (by
          rw [inducedOrigV, subOrigV_getD_subNewId (hJlt _ (List.getElem_mem _))
            (by simp only [markPred, decide_eq_true_eq]; exact hJM1 _ (List.getElem_mem _)), hleq]
          exact (hcolLab_eq i₂ (hJlt _ (hleq ▸ List.getElem_mem _))).mpr hv)
        hind
    rcases hor_end with h1 | h2
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockedAll_iff i₁).mpr (Or.inl h1)⟩,
        hstep_pass3 J i₁ i₂ hJp hJlen hJCI hJin ⟨u, hu, hJhd⟩ ⟨v, hv, hJtl⟩ h1⟩
    · have hJrev_p : IsSimplePath S.graph.adj J.reverse := ov_isSimplePath_reverse_list hJp
      have hJrev_hd : J.reverse.head? = some v := by rw [List.head?_reverse]; exact hJtl
      have hJrev_tl : J.reverse.getLast? = some u := by rw [List.getLast?_reverse]; exact hJhd
      have hJrev_in : ∀ x ∈ pathInner J.reverse, ∀ j : Fin w, x ∉ D.innerHVerts j := fun x hx j => by
        obtain ⟨hxR, hxv, hxu⟩ := (ov_mem_pathInner_iff_list hJrev_p.2.1 hJrev_hd hJrev_tl).mp hx
        exact hJin x ((ov_mem_pathInner_iff_list hJp.2.1 hJhd hJtl).mpr ⟨List.mem_reverse.mp hxR, hxu, hxv⟩) j
      exact ⟨hstep_pass3 J.reverse i₂ i₁ hJrev_p (by simp; wr_omega)
          (fun x hx => hJCI x (List.mem_reverse.mp hx)) hJrev_in ⟨v, hv, hJrev_hd⟩ ⟨u, hu, hJrev_tl⟩ h2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockedAll_iff i₂).mpr (Or.inl h2)⟩⟩
  exact ⟨hZ_card, h𝒴_card, hZ_CI0, hH_noZ, hpO_noZ, hno_jumps⟩

/-- Planar wrapper for `ov_flatJumpElim_post`. -/
theorem flatJumpElim_post
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hw : 97 * p ^ 3 ≤ w)
    (M_CI0 : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (next₁ : FlatForestState (inducedGraph S.graph M_CI0) w) (mask₁ : List ℕ)
    (hrep₁ : next₁.Represents (fun i : Fin w => flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i)))
    (hleaf₁ : ∀ v ∈ next₁.forest.verts, next₁.forest.deg v = 1 ↔
      v ∈ unionFamily (flatConsecutiveFamily (show 2 ≤ w by
        have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
        wr_nlinarith) (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i))))
    (hmask₁_len : mask₁.length = (inducedGraph S.graph M_CI0).n)
    (hmask₁_set : markSet mask₁ = (↑(next₁.forest.leaves ∪ next₁.forest.deg3Verts) : Set ℕ))
    (hcut₁_card : (next₁.forest.leaves ∪ next₁.forest.deg3Verts).card < 4 * p ^ 3)
    (hblk₁_card : ((Finset.univ : Finset (Fin w)).filter fun j => next₁.columns.getD j.1 0 ≠ 0).card < 12 * p ^ 3)
    (hhit₁ : ∀ (a b : ℕ) (walk : (inducedGraph S.graph M_CI0).adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < (inducedGraph S.graph M_CI0).n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b →
        v ∉ unionFamily (flatConsecutiveFamily (show 2 ≤ w by
          have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
          wr_nlinarith) (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i)))) →
      (∀ v ∈ walk.support, v ∉ next₁.forest.leaves ∪ next₁.forest.deg3Verts) →
      ∀ i j : Fin w,
        D.flatInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD a 0) 0 = i.1 + 1 →
        D.flatInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD b 0) 0 = j.1 + 1 →
        SeqIndep i j → next₁.columns.getD i.1 0 ≠ 0 ∨ next₁.columns.getD j.1 0 ≠ 0)
    (M_Z₁ : List ℕ) (hM_Z₁ : M_Z₁ = flatLiftMask S.graph.n (inducedOrigV S.graph M_CI0) mask₁)
    (M_2 : List ℕ) (hM_2 : M_2 = flatDiffMask S.graph.n M_CI0 M_Z₁)
    (w_sub : ℕ) (hw_sub_eq : w_sub = flatSurvCount next₁.columns w)
    (f₁ : Fin w_sub → Fin w) (hf₁_mono : StrictMono f₁)
    (hf₁_z : ∀ k, next₁.columns.getD (f₁ k).1 0 = 0)
    (hf₁_map : ∀ (i : Fin w) (k : Fin w_sub),
      (flatSurvColMap w next₁.columns).getD i.1 0 = k.1 + 1 ↔ i = f₁ k)
    (hf₁_surj : ∀ i : Fin w, next₁.columns.getD i.1 0 = 0 → ∃ k, f₁ k = i)
    (next₂ : FlatForestState (inducedGraph S.graph M_2) w_sub) (mask₂ : List ℕ)
    (hrep₂ : next₂.Represents (fun k : Fin w_sub => flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k))))
    (hleaf₂ : ∀ v ∈ next₂.forest.verts, next₂.forest.deg v = 1 ↔
      v ∈ unionFamily (flatConsecutiveFamily (show 2 ≤ w_sub by
        have hsum := flatSurvCount_add_blocked next₁.columns w
        have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
        wr_nlinarith) (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))))
    (hmask₂_len : mask₂.length = (inducedGraph S.graph M_2).n)
    (hmask₂_set : markSet mask₂ = (↑(next₂.forest.leaves ∪ next₂.forest.deg3Verts) : Set ℕ))
    (hcut₂_card : (next₂.forest.leaves ∪ next₂.forest.deg3Verts).card < 4 * p ^ 3)
    (hblk₂_card : ((Finset.univ : Finset (Fin w_sub)).filter fun k => next₂.columns.getD k.1 0 ≠ 0).card < 12 * p ^ 3)
    (hhit₂ : ∀ (a b : ℕ) (walk : (inducedGraph S.graph M_2).adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < (inducedGraph S.graph M_2).n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b →
        v ∉ unionFamily (flatConsecutiveFamily (show 2 ≤ w_sub by
          have hsum := flatSurvCount_add_blocked next₁.columns w
          have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
          wr_nlinarith) (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k))))) →
      (∀ v ∈ walk.support, v ∉ next₂.forest.leaves ∪ next₂.forest.deg3Verts) →
      ∀ k₁ k₂ : Fin w_sub,
        (flatRemapLabels S.graph.n D.flatInnerColumnLabels (flatSurvColMap w next₁.columns)).getD
          ((inducedOrigV S.graph M_2).getD a 0) 0 = k₁.1 + 1 →
        (flatRemapLabels S.graph.n D.flatInnerColumnLabels (flatSurvColMap w next₁.columns)).getD
          ((inducedOrigV S.graph M_2).getD b 0) 0 = k₂.1 + 1 →
        SeqIndep k₁ k₂ → next₂.columns.getD k₁.1 0 ≠ 0 ∨ next₂.columns.getD k₂.1 0 ≠ 0)
    (M_Z₂ : List ℕ) (hM_Z₂ : M_Z₂ = flatLiftMask S.graph.n (inducedOrigV S.graph M_2) mask₂)
    (M_Z : List ℕ) (hM_Z : M_Z = flatUnionMask S.graph.n M_Z₁ M_Z₂)
    (M_3 : List ℕ) (hM_3 : M_3 = flatDiffMask S.graph.n M_CI0 M_Z)
    (lab3 : List ℕ) (hlab3_len : lab3.length = (inducedGraph S.graph M_3).n)
    (hlab3_val : ∀ u < (inducedGraph S.graph M_3).n,
      lab3.getD u 0 = D.flatInnerColumnLabels.getD ((inducedOrigV S.graph M_3).getD u 0) 0)
    (numComp : ℕ) (L_comp : List ℕ) (N_comp : ℕ → List ℕ)
    (hCO : IsCompOff (inducedGraph S.graph M_3)
      (markSet (flatUnblockedVertMask (inducedGraph S.graph M_3).n lab3 next₁.columns))
      numComp L_comp N_comp)
    (blockedAll : List ℕ)
    (hblockedAll_iff : ∀ i : Fin w, blockedAll.getD i.1 0 ≠ 0 ↔
      next₁.columns.getD i.1 0 ≠ 0 ∨
      (∃ k : Fin w_sub, f₁ k = i ∧ next₂.columns.getD k.1 0 ≠ 0) ∨
      (∃ c < numComp,
        (∃ u < (inducedGraph S.graph M_3).n,
          lab3.getD u 0 ≠ 0 ∧ next₁.columns.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c) ∧
        (∃ x ∈ N_comp c, lab3.getD x 0 = i.1 + 1))) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let 𝒴 : Finset (Fin w) := Finset.univ.filter fun i => blockedAll.getD i.1 0 ≠ 0
    Z.card < 8 * p ^ 3 ∧
    𝒴.card < 96 * p ^ 3 ∧
    (∀ z ∈ Z, z ∈ CI0.verts) ∧
    (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z) ∧
    (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z) ∧
    (∀ (J : List ℕ) (i₁ i₂ : Fin w),
      IsSimplePath S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
      (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ →
      i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴) :=
  ov_flatJumpElim_post hS hCyl D.toFullView D.flatInnerColumnLabels
    (fun {_} h => D.flatInnerColumnLabels_le h) (fun i {_} h => D.flatInnerColumnLabels_eq_iff i h)
    hp hw M_CI0 hM_CI0 next₁ mask₁ hrep₁ hleaf₁ hmask₁_len hmask₁_set hcut₁_card hblk₁_card hhit₁
    M_Z₁ hM_Z₁ M_2 hM_2 w_sub hw_sub_eq f₁ hf₁_mono hf₁_z hf₁_map hf₁_surj
    next₂ mask₂ hrep₂ hleaf₂ hmask₂_len hmask₂_set hcut₂_card hblk₂_card hhit₂
    M_Z₂ hM_Z₂ M_Z hM_Z M_3 hM_3 lab3 hlab3_len hlab3_val numComp L_comp N_comp hCO blockedAll hblockedAll_iff

end

end MinorDecomp.Wall
