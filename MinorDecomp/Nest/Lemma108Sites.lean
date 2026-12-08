module

public import MinorDecomp.Crooked.CyclicOrder
import MinorDecomp.Wram.FastArithHook

/-!
# Cyclic orders for Lemma 10.8

Lemma 10.8 (`lem:disk-split`, Section 10) moves witnesses from a child society to
its parent. The child's radial path ends lie in its society in the order of their indices, and the
legs take them to parent radial path ends in the same order. So crossings move from the child to the
parent. This file proves the facts about cyclic orders that this uses.

* `Crosses.getElem_iff`: whether four entries of a list without repeats cross depends only on
  their positions. So two such lists of the same length have the same crossings at the same
  positions.
* `CyclicSublist.of_subset`: if two lists appear in cyclic order in `Ω` and the entries of the
  first lie in the second, then the first appears in cyclic order in the second.
* `Crosses.left_iff_of_gap`: a society vertex `r` with no society vertex of a list `img` strictly
  between `r` and a society vertex `R` of `img` crosses pairs of `img` as `R` does. The witnesses of
  Lemma 10.8 use it to put the parent society vertices outside a child on a side of a break.
-/

namespace MinorDecomp

public section

/-! ## Crossings depend only on positions -/

/-- Whether four entries of a list without repeats cross depends only on their positions. -/
theorem Crosses.getElem_iff {xs ys : List ℕ} (hx : xs.Nodup) (hy : ys.Nodup)
    (hlen : xs.length = ys.length) {i j k l : ℕ} (hi : i < xs.length) (hj : j < xs.length)
    (hk : k < xs.length) (hl : l < xs.length) :
    Crosses xs xs[i] xs[j] xs[k] xs[l] ↔
      Crosses ys (ys[i]'(hlen ▸ hi)) (ys[j]'(hlen ▸ hj)) (ys[k]'(hlen ▸ hk))
        (ys[l]'(hlen ▸ hl)) := by
  unfold Crosses
  rw [List.Nodup.idxOf_getElem hx, List.Nodup.idxOf_getElem hx, List.Nodup.idxOf_getElem hx,
    List.Nodup.idxOf_getElem hx, List.Nodup.idxOf_getElem hy, List.Nodup.idxOf_getElem hy,
    List.Nodup.idxOf_getElem hy, List.Nodup.idxOf_getElem hy]

/-- The same for two lists given by functions on `Fin a`. -/
theorem Crosses.ofFn_iff {a : ℕ} {f g : Fin a → ℕ} (hf : (List.ofFn f).Nodup)
    (hg : (List.ofFn g).Nodup) (i j k l : Fin a) :
    Crosses (List.ofFn f) (f i) (f j) (f k) (f l) ↔
      Crosses (List.ofFn g) (g i) (g j) (g k) (g l) := by
  have h := Crosses.getElem_iff hf hg (by simp) (i := i.1) (j := j.1) (k := k.1) (l := l.1)
    (by simp) (by simp) (by simp) (by simp)
  simpa using h

/-! ## Restricting a cyclic sublist -/

/-- A sublist of a list without repeats is the list filtered by membership in it. -/
theorem sublist_eq_filter_mem {s l : List ℕ} (h : s.Sublist l) (hl : l.Nodup) :
    s = l.filter fun a => decide (a ∈ s) := by
  induction h with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    have hl' := List.nodup_cons.mp hl
    have ha : a ∉ l₁ := fun ha => hl'.1 (h.subset ha)
    rw [List.filter_cons_of_neg (by simpa using ha)]
    exact ih hl'.2
  | @cons_cons l₁ l₂ a h ih =>
    have hl' := List.nodup_cons.mp hl
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    calc l₁ = l₂.filter (fun x => decide (x ∈ l₁)) := ih hl'.2
      _ = l₂.filter (fun x => decide (x ∈ a :: l₁)) := by
        apply List.filter_congr
        intro x hx
        have hxa : x ≠ a := fun e => hl'.1 (e ▸ hx)
        simp [hxa]

/-- Two sublists of a list without repeats: if the entries of the first lie in the second, the
first is a sublist of the second. -/
theorem sublist_of_subset_of_nodup {s t l : List ℕ} (hs : s.Sublist l) (ht : t.Sublist l)
    (hl : l.Nodup) (hsub : ∀ a ∈ s, a ∈ t) : s.Sublist t := by
  have e1 := sublist_eq_filter_mem hs hl
  have e2 := sublist_eq_filter_mem ht hl
  have hmono : (l.filter fun a => decide (a ∈ s)).Sublist (l.filter fun a => decide (a ∈ t)) :=
    List.monotone_filter_right l (fun a ha => by simpa using hsub a (by simpa using ha))
  rw [← e1, ← e2] at hmono
  exact hmono

/-- If `ys` and `xs` appear in cyclic order in `Ω` (without repeats) and the entries of `ys` lie
in `xs`, then `ys` appears in cyclic order in `xs`. -/
theorem CyclicSublist.of_subset {ys xs Ω : List ℕ} (hΩ : Ω.Nodup) (hy : CyclicSublist ys Ω)
    (hx : CyclicSublist xs Ω) (hsub : ∀ y ∈ ys, y ∈ xs) : CyclicSublist ys xs := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨k, hk⟩ := hy.to_rotate r
  have hΩ₁ : (Ω.rotate r).Nodup := List.nodup_rotate.mpr hΩ
  rw [List.rotate_eq_drop_append_take_mod] at hk
  obtain ⟨ys₁, ys₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hk
  rw [← List.take_append_drop (k % (Ω.rotate r).length) (Ω.rotate r)] at hr
  obtain ⟨xs₁, xs₂, rfl, h3, h4⟩ := List.sublist_append_iff.mp hr
  have hnd : ((Ω.rotate r).take (k % (Ω.rotate r).length) ++
      (Ω.rotate r).drop (k % (Ω.rotate r).length)).Nodup := by
    rw [List.take_append_drop]; exact hΩ₁
  have hdisj := (List.nodup_append.mp hnd).2.2
  refine ⟨xs₁.length, ?_⟩
  rw [List.rotate_append_length_eq]
  refine List.Sublist.append ?_ ?_
  · refine sublist_of_subset_of_nodup h1 h4 (List.nodup_append.mp hnd).2.1 fun a ha => ?_
    rcases List.mem_append.mp (hsub a (List.mem_append_left _ ha)) with ha' | ha'
    · exact absurd rfl (hdisj a (h3.subset ha') a (h1.subset ha))
    · exact ha'
  · refine sublist_of_subset_of_nodup h2 h3 (List.nodup_append.mp hnd).1 fun a ha => ?_
    rcases List.mem_append.mp (hsub a (List.mem_append_right _ ha)) with ha' | ha'
    · exact ha'
    · exact absurd rfl (hdisj a (h2.subset ha) a (h4.subset ha'))

/-! ## A society vertex next to a mapped society vertex crosses like it -/

/-- The arithmetic behind `Crosses.left_iff_of_gap`: if neither `ia` nor `iz` lies strictly
between `ir` and `iR` going forward, then `iz` lies between `ia` and `ir` as it lies between `ia`
and `iR`, and between `ir` and `ia` as between `iR` and `ia`. -/
private theorem cyclicBetween_gap_fwd {ir iR ia iz : ℕ} (_hrR : ir ≠ iR) (har : ia ≠ ir)
    (haR : ia ≠ iR) (hzr : iz ≠ ir) (hzR : iz ≠ iR) (ha : ¬ CyclicBetween ir iR ia)
    (hz : ¬ CyclicBetween ir iR iz) :
    (CyclicBetween ia ir iz ↔ CyclicBetween ia iR iz) ∧
      (CyclicBetween ir ia iz ↔ CyclicBetween iR ia iz) := by
  unfold CyclicBetween at *
  split_ifs at * <;> omega

/-- The same when nothing lies strictly between `iR` and `ir` going forward. -/
private theorem cyclicBetween_gap_bwd {ir iR ia iz : ℕ} (_hrR : ir ≠ iR) (har : ia ≠ ir)
    (haR : ia ≠ iR) (hzr : iz ≠ ir) (hzR : iz ≠ iR) (ha : ¬ CyclicBetween iR ir ia)
    (hz : ¬ CyclicBetween iR ir iz) :
    (CyclicBetween ia ir iz ↔ CyclicBetween ia iR iz) ∧
      (CyclicBetween ir ia iz ↔ CyclicBetween iR ia iz) := by
  unfold CyclicBetween at *
  split_ifs at * <;> omega

/-- Distinct entries of a list have distinct positions. -/
theorem idxOf_ne_of_mem_ne {Ω : List ℕ} {a b : ℕ} (ha : a ∈ Ω) (_hb : b ∈ Ω) (hab : a ≠ b) :
    Ω.idxOf a ≠ Ω.idxOf b := fun h => hab ((List.idxOf_inj ha).mp h)

/-- **A society vertex next to a society vertex of `img` crosses like it.** Let `r` and `R` be
society vertices of `Ω`, and let no society vertex of `img` lie strictly between `r` and `R` (in one
of the two directions). Then for society vertices `a, c, d` of `img` other than `R` and `r`, the
pair `(a, r)` crosses `(c, d)` exactly when `(a, R)` does. -/
theorem Crosses.left_iff_of_gap {Ω : List ℕ} {img : List ℕ} {r R a c d : ℕ}
    (hr : r ∈ Ω) (hR : R ∈ Ω) (ha : a ∈ img) (hc : c ∈ img) (hd : d ∈ img)
    (himg : ∀ z ∈ img, z ∈ Ω) (hrR : r ≠ R) (hra : r ≠ a) (hrc : r ≠ c) (hrd : r ≠ d)
    (hRa : R ≠ a) (hRc : R ≠ c) (hRd : R ≠ d)
    (hgap : (∀ z ∈ img, ¬ CyclicBetween (Ω.idxOf r) (Ω.idxOf R) (Ω.idxOf z)) ∨
      (∀ z ∈ img, ¬ CyclicBetween (Ω.idxOf R) (Ω.idxOf r) (Ω.idxOf z))) :
    Crosses Ω a r c d ↔ Crosses Ω a R c d := by
  have ha' := himg a ha
  have hc' := himg c hc
  have hd' := himg d hd
  have hrR' := idxOf_ne_of_mem_ne hr hR hrR
  have har' := idxOf_ne_of_mem_ne ha' hr (Ne.symm hra)
  have haR' := idxOf_ne_of_mem_ne ha' hR (Ne.symm hRa)
  have hcr' := idxOf_ne_of_mem_ne hc' hr (Ne.symm hrc)
  have hcR' := idxOf_ne_of_mem_ne hc' hR (Ne.symm hRc)
  have hdr' := idxOf_ne_of_mem_ne hd' hr (Ne.symm hrd)
  have hdR' := idxOf_ne_of_mem_ne hd' hR (Ne.symm hRd)
  unfold Crosses
  rcases hgap with hg | hg
  · obtain ⟨hc1, hc2⟩ := cyclicBetween_gap_fwd hrR' har' haR' hcr' hcR' (hg a ha) (hg c hc)
    obtain ⟨hd1, hd2⟩ := cyclicBetween_gap_fwd hrR' har' haR' hdr' hdR' (hg a ha) (hg d hd)
    rw [hc1, hc2, hd1, hd2]
  · obtain ⟨hc1, hc2⟩ := cyclicBetween_gap_bwd hrR' har' haR' hcr' hcR' (hg a ha) (hg c hc)
    obtain ⟨hd1, hd2⟩ := cyclicBetween_gap_bwd hrR' har' haR' hdr' hdR' (hg a ha) (hg d hd)
    rw [hc1, hc2, hd1, hd2]

end

end MinorDecomp
