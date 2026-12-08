module

public import MinorDecomp.Nest.DiskPaste
public import Mathlib.Logic.Equiv.Fin.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# The paste of two maps along a face, as words

The proof of Lemma 10.1 (`lem:r5g-local`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), identifies the
boundary cycles of two maps (`Map.pasteFace`). The flags of the pasted map are the flags of the two
maps outside the two faces. `Map.pasteFace` numbers them by a bijection that it does not name. A
program needs a numbering it can compute: the flags of the first map outside its face, in increasing
order, then those of the second map. This file gives that numbering and the words of the pasted map
in it.

* `surfCount g z`: the number of `y < z` with `g y`, and `surfCountEquiv`, the numbering of the
  numbers `z < F` with `g z` in increasing order.
* `Map.faceAt`, `Map.faceCode`: the flags of a face, numbered `2i` and `2i + 1`.
* `NodeMap.renumber`: the same map with its flags renumbered along a bijection.
* `NodeMap.pasteN`: `NodeMap.pasteSimpleFace` in the numbering above, and `pasteN_encode`: its
  words are `pasteWords`, given by formulas on the words of the two maps.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Counting below a bound -/

/-- The number of `y < z` with `g y`. -/
def surfCount (g : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | z + 1 => surfCount g z + if g z then 1 else 0

theorem surfCount_succ (g : ℕ → Bool) (z : ℕ) :
    surfCount g (z + 1) = surfCount g z + if g z then 1 else 0 := rfl

theorem surfCount_mono (g : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : surfCount g a ≤ surfCount g b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · exact (ih (by omega)).trans (by rw [surfCount_succ]; omega)
    · obtain rfl : a = b + 1 := by omega
      exact le_rfl

theorem surfCount_lt (g : ℕ → Bool) {a b : ℕ} (h : a < b) (hg : g a = true) :
    surfCount g a < surfCount g b := by
  have h1 : surfCount g (a + 1) = surfCount g a + 1 := by rw [surfCount_succ, ite_eq_left hg]
  have h2 := surfCount_mono g (show a + 1 ≤ b by omega)
  omega

theorem length_filter_range (g : ℕ → Bool) (F : ℕ) :
    ((List.range F).filter g).length = surfCount g F := by
  induction F with
  | zero => rfl
  | succ F ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, surfCount_succ]
    by_cases h : g F <;> simp [h]

/-- The kept number `z` is entry `surfCount g z` of the list of kept numbers. -/
theorem getElem?_filter_range_count (g : ℕ → Bool) {F z : ℕ} (hz : z < F) (hg : g z = true) :
    ((List.range F).filter g)[surfCount g z]? = some z := by
  induction F with
  | zero => omega
  | succ F ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge z F with hzF | hzF
    · rw [List.getElem?_append_left (by rw [length_filter_range]; exact surfCount_lt g hzF hg)]
      exact ih hzF
    · obtain rfl : z = F := by omega
      rw [List.getElem?_append_right (by rw [length_filter_range]), length_filter_range]
      simp [hg]

/-- Entry `a` of the list of kept numbers is a kept number `z < F` with `surfCount g z = a`. -/
theorem count_of_getElem?_filter_range (g : ℕ → Bool) {F a z : ℕ}
    (h : ((List.range F).filter g)[a]? = some z) :
    z < F ∧ g z = true ∧ surfCount g z = a := by
  induction F generalizing a with
  | zero => simp at h
  | succ F ih =>
    rw [List.range_succ, List.filter_append] at h
    rcases Nat.lt_or_ge a ((List.range F).filter g).length with ha | ha
    · rw [List.getElem?_append_left ha] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨by omega, h2, h3⟩
    · rw [List.getElem?_append_right ha, length_filter_range] at h
      by_cases hgF : g F = true
      · have hlen := length_filter_range g F
        simp only [List.filter_cons, hgF, ite_true, List.filter_nil] at h
        have ha0 : a - surfCount g F = 0 := by
          by_contra hne
          rw [List.getElem?_eq_none (by simp; omega)] at h
          exact absurd h (by simp)
        rw [ha0] at h
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨by omega, hgF, by omega⟩
      · simp [hgF] at h

/-- The numbers `z < F` with `g z`, numbered in increasing order: `z` gets the number
`surfCount g z`. -/
def surfCountEquiv (F : ℕ) (g : ℕ → Bool) : {z : Fin F // g z.1 = true} ≃ Fin (surfCount g F) where
  toFun z := ⟨surfCount g z.1, surfCount_lt g z.1.2 z.2⟩
  invFun a :=
    ⟨⟨((List.range F).filter g)[a.1]'(by rw [length_filter_range]; exact a.2),
      (count_of_getElem?_filter_range g (List.getElem?_eq_getElem _)).1⟩,
      (count_of_getElem?_filter_range g (List.getElem?_eq_getElem _)).2.1⟩
  left_inv z := by
    apply Subtype.ext; apply Fin.ext
    have h := getElem?_filter_range_count g z.1.2 z.2
    rw [List.getElem?_eq_getElem (by rw [length_filter_range]; exact surfCount_lt g z.1.2 z.2)]
      at h
    exact Option.some.inj h
  right_inv a := by
    apply Fin.ext
    exact (count_of_getElem?_filter_range g (List.getElem?_eq_getElem _)).2.2

/-! ## Flags as numbers -/

namespace Map

/-- `τ₀` on numbers, with `0` off the flags. -/
def t0N (M : Map) (z : ℕ) : ℕ := if h : z < M.F then (M.t0 ⟨z, h⟩).1 else 0

/-- `τ₁` on numbers, with `0` off the flags. -/
def t1N (M : Map) (z : ℕ) : ℕ := if h : z < M.F then (M.t1 ⟨z, h⟩).1 else 0

/-- `τ₂` on numbers, with `0` off the flags. -/
def t2N (M : Map) (z : ℕ) : ℕ := if h : z < M.F then (M.t2 ⟨z, h⟩).1 else 0

theorem t0N_val (M : Map) (z : Fin M.F) : M.t0N z.1 = (M.t0 z).1 := by simp [t0N, z.2]

theorem t1N_val (M : Map) (z : Fin M.F) : M.t1N z.1 = (M.t1 z).1 := by simp [t1N, z.2]

theorem t2N_val (M : Map) (z : Fin M.F) : M.t2N z.1 = (M.t2 z).1 := by simp [t2N, z.2]

/-- The flags of the face of `x`, numbered by codes: `(τ₁τ₀)^i x` has code `2i`, and
`τ₀ (τ₁τ₀)^i x` has code `2i + 1`. -/
def faceAt (M : Map) (x : Fin M.F) (c : ℕ) : Fin M.F :=
  if c % 2 = 0 then M.faceStep^[c / 2] x else M.t0 (M.faceStep^[c / 2] x)

open Classical in
/-- The code of a flag `z` of the face of `x` (`faceAt`), the least one below twice the length of
the face, or `0` when there is none. -/
noncomputable def faceCode (M : Map) (x : Fin M.F) (z : ℕ) : ℕ :=
  if h : ∃ c, c < 2 * M.faceLength x ∧ (M.faceAt x c).1 = z then Nat.find h else 0

open Classical in
/-- `true` for the flags `z` outside the face of `x`. -/
noncomputable def outFace (M : Map) (x : Fin M.F) (z : ℕ) : Bool :=
  decide (∃ h : z < M.F, ¬ M.SameFace x ⟨z, h⟩)

theorem outFace_iff (M : Map) (x z : Fin M.F) : M.outFace x z.1 = true ↔ ¬ M.SameFace x z := by
  simp [outFace, z.2]

theorem outFace_false_of_le (M : Map) (x : Fin M.F) {z : ℕ} (hz : M.F ≤ z) :
    M.outFace x z = false := by
  simp only [outFace, decide_eq_false_iff_not, not_exists]
  intro h; omega

theorem faceAt_sameFace (M : Map) (x : Fin M.F) (c : ℕ) : M.SameFace x (M.faceAt x c) := by
  unfold faceAt
  split_ifs
  · exact M.sameFace_faceStep_iterate x _
  · exact (M.sameFace_faceStep_iterate x _).trans (M.sameFace_t0 _)

theorem faceAt_eq_faceFlagsEquiv {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (i : Fin (M.faceLength x)) (b : Bool) :
    M.faceAt x (2 * i.1 + b.toNat) = (faceFlagsEquiv hM x (i, b)).1 := by
  cases b
  · simp [faceAt, faceFlagsEquiv_apply_false]
  · simp only [faceAt, faceFlagsEquiv_apply_true, Bool.toNat_true]
    rw [ite_eq_right (by omega)]
    congr 3
    omega

/-- Below twice the length of the face, distinct codes give distinct flags. -/
theorem faceAt_injective {M : Map} (hM : M.IsClosed) (x : Fin M.F) {c d : ℕ}
    (hc : c < 2 * M.faceLength x) (hd : d < 2 * M.faceLength x)
    (h : M.faceAt x c = M.faceAt x d) : c = d := by
  have hc' : c = 2 * (c / 2) + (decide (c % 2 = 1)).toNat := by
    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1 <;> simp [*] <;> omega
  have hd' : d = 2 * (d / 2) + (decide (d % 2 = 1)).toNat := by
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1 <;> simp [*] <;> omega
  have e1 := faceAt_eq_faceFlagsEquiv hM x ⟨c / 2, by omega⟩ (decide (c % 2 = 1))
  have e2 := faceAt_eq_faceFlagsEquiv hM x ⟨d / 2, by omega⟩ (decide (d % 2 = 1))
  rw [← hc'] at e1
  rw [← hd'] at e2
  have h3 := (faceFlagsEquiv hM x).injective (Subtype.ext (e1.symm.trans (h.trans e2)))
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h3
  rw [hc', hd', h3.1, h3.2]

/-- Every flag of the face of `x` has a code below twice the length of the face. -/
theorem exists_faceAt {M : Map} (hM : M.IsClosed) (x z : Fin M.F) (hz : M.SameFace x z) :
    ∃ c, c < 2 * M.faceLength x ∧ M.faceAt x c = z := by
  obtain ⟨⟨i, b⟩, hib⟩ := (faceFlagsEquiv hM x).surjective ⟨z, hz⟩
  refine ⟨2 * i.1 + b.toNat, by have := i.2; rcases b with _ | _ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega, ?_⟩
  rw [faceAt_eq_faceFlagsEquiv hM x i b, hib]

theorem faceCode_spec {M : Map} (hM : M.IsClosed) (x z : Fin M.F) (hz : M.SameFace x z) :
    M.faceCode x z.1 < 2 * M.faceLength x ∧ M.faceAt x (M.faceCode x z.1) = z := by
  have hex : ∃ c, c < 2 * M.faceLength x ∧ (M.faceAt x c).1 = z.1 := by
    obtain ⟨c, hc, hcz⟩ := exists_faceAt hM x z hz
    exact ⟨c, hc, by rw [hcz]⟩
  have hspec := Nat.find_spec hex
  unfold faceCode
  rw [dite_eq_left hex]
  exact ⟨hspec.1, Fin.ext hspec.2⟩

theorem faceCode_faceAt {M : Map} (hM : M.IsClosed) (x : Fin M.F) {c : ℕ}
    (hc : c < 2 * M.faceLength x) : M.faceCode x (M.faceAt x c).1 = c := by
  obtain ⟨h1, h2⟩ := faceCode_spec hM x (M.faceAt x c) (faceAt_sameFace M x c)
  exact faceAt_injective hM x h1 hc h2

/-- The bijection `faceBij` between two faces of the same length, in codes. -/
theorem faceBij_val {M₁ M₂ : Map} (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (x₁ : Fin M₁.F)
    (x₂ : Fin M₂.F) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (w : { z : Fin M₁.F // M₁.SameFace x₁ z }) :
    (faceBij h1 h2 x₁ x₂ hL w).1 = M₂.faceAt x₂ (M₁.faceCode x₁ w.1.1) := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (faceFlagsEquiv h1 x₁).surjective w
  rw [faceBij_apply_equiv, ← faceAt_eq_faceFlagsEquiv h1 x₁ i b,
    faceCode_faceAt h1 x₁ (by have := i.2; rcases b with _ | _ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega),
    ← faceAt_eq_faceFlagsEquiv h2 x₂]
  rfl

theorem faceBij_symm_val {M₁ M₂ : Map} (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (x₁ : Fin M₁.F)
    (x₂ : Fin M₂.F) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (w : { z : Fin M₂.F // M₂.SameFace x₂ z }) :
    ((faceBij h1 h2 x₁ x₂ hL).symm w).1 = M₁.faceAt x₁ (M₂.faceCode x₂ w.1.1) := by
  set u := (faceBij h1 h2 x₁ x₂ hL).symm w with hu
  have hw : w = faceBij h1 h2 x₁ x₂ hL u := by rw [hu, Equiv.apply_symm_apply]
  have hval := faceBij_val h1 h2 x₁ x₂ hL u
  rw [← hw] at hval
  have hcu := (faceCode_spec h1 x₁ u.1 u.2)
  rw [hval, faceCode_faceAt h2 x₂ (by rw [← hL]; exact hcu.1), hcu.2]

end Map

/-- The label of a flag as a word (`labCode`), with `0` off the flags. -/
def NodeMap.labN (M : NodeMap) (z : ℕ) : ℕ := if h : z < M.F then labCode (M.lab ⟨z, h⟩) else 0

theorem NodeMap.labN_val (M : NodeMap) (z : Fin M.F) : M.labN z.1 = labCode (M.lab z) := by
  simp [NodeMap.labN, z.2]

/-! ## Renumbering the flags -/

/-- The map `M` with its flags renumbered along a bijection `e`. -/
def Map.renumber (M : Map) {n : ℕ} (e : Fin M.F ≃ Fin n) : Map where
  F := n
  t0 a := e (M.t0 (e.symm a))
  t1 a := e (M.t1 (e.symm a))
  t2 a := e (M.t2 (e.symm a))

/-- The bijection `e` is an isomorphism from `M` to `M.renumber e`. -/
def Map.renumberIso (M : Map) {n : ℕ} (e : Fin M.F ≃ Fin n) : Map.Iso M (M.renumber e) where
  equiv := e
  map_t0 x := by
    show _ = e (M.t0 (e.symm (e x)))
    rw [e.symm_apply_apply]
    rfl
  map_t1 x := by
    show _ = e (M.t1 (e.symm (e x)))
    rw [e.symm_apply_apply]
    rfl
  map_t2 x := by
    show _ = e (M.t2 (e.symm (e x)))
    rw [e.symm_apply_apply]
    rfl

/-- The map `M` with labels, with its flags renumbered along a bijection `e`. -/
def NodeMap.renumber (M : NodeMap) {n : ℕ} (e : Fin M.F ≃ Fin n) : NodeMap where
  toMap := M.toMap.renumber e
  lab a := M.lab (e.symm a)

namespace NodeMap

variable {M : NodeMap} {n : ℕ} (e : Fin M.F ≃ Fin n)

theorem renumber_lab (z : Fin M.F) : (M.renumber e).lab (e z) = M.lab z := by
  simp [NodeMap.renumber]

theorem renumber_isValid (hM : M.IsValid) : (M.renumber e).IsValid := by
  let iso := M.toMap.renumberIso e
  obtain ⟨hc, hlab, hsv⟩ := hM
  refine ⟨(Map.Iso.isClosed_iff iso).mp hc, fun a => ?_, fun a b v ha hb => ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective a
    have h1 : (M.renumber e).t1 (e z) = e (M.t1 z) := by simp [NodeMap.renumber, Map.renumber]
    have h2 : (M.renumber e).t2 (e z) = e (M.t2 z) := by simp [NodeMap.renumber, Map.renumber]
    rw [h1, h2, renumber_lab, renumber_lab, renumber_lab]
    exact hlab z
  · obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    rw [renumber_lab] at ha hb
    exact (Map.Iso.sameVertex_iff iso).mp (hsv x y v ha hb)

theorem renumber_eulerChar : (M.renumber e).eulerChar = M.eulerChar :=
  (Map.Iso.eulerChar_eq (M.toMap.renumberIso e)).symm

theorem renumber_isOrientable_iff : (M.renumber e).IsOrientable ↔ M.IsOrientable :=
  (Map.Iso.isOrientable_iff (M.toMap.renumberIso e)).symm

theorem renumber_isNode_iff (v : ℕ) : (M.renumber e).IsNode v ↔ M.IsNode v := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨z, rfl⟩ := e.surjective a
    exact ⟨z, by rwa [renumber_lab] at ha⟩
  · rintro ⟨z, hz⟩
    exact ⟨e z, by rw [renumber_lab]; exact hz⟩

theorem renumber_sameFace_iff (a b : Fin M.F) :
    (M.renumber e).SameFace (e a) (e b) ↔ M.SameFace a b :=
  (Map.Iso.sameFace_iff (M.toMap.renumberIso e)).symm

theorem renumber_appearsAround {x : Fin M.F} {ω : List ℕ} (h : M.AppearsAround x ω) :
    (M.renumber e).AppearsAround (e x) ω := by
  let iso := M.toMap.renumberIso e
  obtain ⟨y, hxy, pos, hpos, hlt, hlab⟩ := h
  refine ⟨e y, (Map.Iso.sameFace_iff iso).mp hxy, pos, hpos, fun i => ?_, fun i => ?_⟩
  · have := Map.Iso.faceLength_eq iso y
    change pos i < (M.toMap.renumber e).faceLength (iso.equiv y)
    rw [← this]; exact hlt i
  · have h1 := Map.Iso.map_faceStep_iterate iso (pos i) y
    change (M.renumber e).lab ((M.toMap.renumber e).faceStep^[pos i] (iso.equiv y)) = _
    rw [← h1]
    exact (renumber_lab e _).trans (hlab i)

end NodeMap

/-! ## The paste in the numbering of a program -/

/-- The flags of `M` outside the face of `x`, numbered in increasing order. -/
noncomputable def Map.outEquiv (M : Map) (x : Fin M.F) :
    {z : Fin M.F // ¬ M.SameFace x z} ≃ Fin (surfCount (M.outFace x) M.F) :=
  (Equiv.subtypeEquivRight fun z => (M.outFace_iff x z).symm).trans (surfCountEquiv M.F _)

theorem Map.outEquiv_val (M : Map) (x : Fin M.F) (z : {z : Fin M.F // ¬ M.SameFace x z}) :
    (M.outEquiv x z).1 = surfCount (M.outFace x) z.1.1 := rfl

namespace NodeMap

variable (M₁ M₂ : NodeMap) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)

/-- The numbering of the flags of the pasted map that a program computes: the flags of `M₁`
outside the face of `x₁` in increasing order, then those of `M₂` outside the face of `x₂`. -/
noncomputable def pasteRenum :
    Fin (Nat.card (Map.PasteFlags M₁.toMap M₂.toMap x₁ x₂)) ≃
      Fin (surfCount (M₁.outFace x₁) M₁.F + surfCount (M₂.outFace x₂) M₂.F) :=
  (Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂).trans
    ((Equiv.sumCongr (M₁.toMap.outEquiv x₁) (M₂.toMap.outEquiv x₂)).trans finSumFinEquiv)

/-- `NodeMap.pasteSimpleFace` with its flags numbered by `pasteRenum`. -/
noncomputable def pasteN (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) : NodeMap :=
  (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).renumber (pasteRenum M₁ M₂ x₁ x₂)

/-- The number of a flag `z` of `M₁` in the pasted map. -/
noncomputable def pasteInLN (z : ℕ) : ℕ := surfCount (M₁.outFace x₁) z

/-- The number of a flag `z` of `M₂` in the pasted map. -/
noncomputable def pasteInRN (z : ℕ) : ℕ :=
  surfCount (M₁.outFace x₁) M₁.F + surfCount (M₂.outFace x₂) z

/-- `τ₂` of the pasted map at a flag `z` of `M₁`: across the edge of `z`, or, when that side lies
in the face of `x₁`, across the matching edge of `M₂`. -/
noncomputable def pasteT2L (z : ℕ) : ℕ :=
  if M₁.outFace x₁ (M₁.t2N z) then pasteInLN M₁ x₁ (M₁.t2N z)
  else pasteInRN M₁ M₂ x₁ x₂ (M₂.t2N (M₂.faceAt x₂ (M₁.faceCode x₁ (M₁.t2N z))).1)

/-- `τ₂` of the pasted map at a flag `z` of `M₂`. -/
noncomputable def pasteT2R (z : ℕ) : ℕ :=
  if M₂.outFace x₂ (M₂.t2N z) then pasteInRN M₁ M₂ x₁ x₂ (M₂.t2N z)
  else pasteInLN M₁ x₁ (M₁.t2N (M₁.faceAt x₁ (M₂.faceCode x₂ (M₂.t2N z))).1)

/-- The words of the pasted map (`pasteN_encode`): the number of flags, then `τ₀`, `τ₁`, `τ₂`
and the labels, each first at the flags of `M₁` outside the face of `x₁`, then at those of `M₂`
outside the face of `x₂`. -/
noncomputable def pasteWords : List ℕ :=
  (surfCount (M₁.outFace x₁) M₁.F + surfCount (M₂.outFace x₂) M₂.F) ::
    (((List.range M₁.F).filter (M₁.outFace x₁)).map (fun z => pasteInLN M₁ x₁ (M₁.t0N z)) ++
      ((List.range M₂.F).filter (M₂.outFace x₂)).map
        (fun z => pasteInRN M₁ M₂ x₁ x₂ (M₂.t0N z))) ++
    (((List.range M₁.F).filter (M₁.outFace x₁)).map (fun z => pasteInLN M₁ x₁ (M₁.t1N z)) ++
      ((List.range M₂.F).filter (M₂.outFace x₂)).map
        (fun z => pasteInRN M₁ M₂ x₁ x₂ (M₂.t1N z))) ++
    (((List.range M₁.F).filter (M₁.outFace x₁)).map (pasteT2L M₁ M₂ x₁ x₂) ++
      ((List.range M₂.F).filter (M₂.outFace x₂)).map (pasteT2R M₁ M₂ x₁ x₂)) ++
    (((List.range M₁.F).filter (M₁.outFace x₁)).map M₁.labN ++
      ((List.range M₂.F).filter (M₂.outFace x₂)).map M₂.labN)

variable {M₁ M₂ x₁ x₂}

section Values

variable (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
  (hS₂ : M₂.IsSimpleFace x₂)

theorem pasteRenum_inL (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) :
    (pasteRenum M₁ M₂ x₁ x₂ (Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ z hz)).1 =
      pasteInLN M₁ x₁ z.1 := by
  simp [pasteRenum, Map.pasteInL_eq, Map.outEquiv_val, pasteInLN]

theorem pasteRenum_inR (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z) :
    (pasteRenum M₁ M₂ x₁ x₂ (Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ z hz)).1 =
      pasteInRN M₁ M₂ x₁ x₂ z.1 := by
  simp [pasteRenum, Map.pasteInR_eq, Map.outEquiv_val, pasteInRN]

/-- A list indexed by the flags of the pasted map is the list of its values at the flags of
`M₁`, then at the flags of `M₂`, in the order of `pasteRenum`. -/
theorem pasteN_ofFn (f : Fin (pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).F → ℕ)
    (fL fR : ℕ → ℕ)
    (hfL : ∀ z hz, f (pasteRenum M₁ M₂ x₁ x₂ (Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂
      z hz)) = fL z.1)
    (hfR : ∀ z hz, f (pasteRenum M₁ M₂ x₁ x₂ (Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂
      z hz)) = fR z.1) :
    List.ofFn f = ((List.range M₁.F).filter (M₁.outFace x₁)).map fL ++
      ((List.range M₂.F).filter (M₂.outFace x₂)).map fR := by
  have hn₁ := length_filter_range (M₁.outFace x₁) M₁.F
  have hn₂ := length_filter_range (M₂.outFace x₂) M₂.F
  have hF : (pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).F =
      surfCount (M₁.outFace x₁) M₁.F + surfCount (M₂.outFace x₂) M₂.F := rfl
  apply List.ext_getElem
  · simp [length_filter_range, hF]
  intro a ha1 _
  have ha : a < surfCount (M₁.outFace x₁) M₁.F + surfCount (M₂.outFace x₂) M₂.F := by
    simpa [hF] using ha1
  rw [List.getElem_ofFn]
  rcases Nat.lt_or_ge a (surfCount (M₁.outFace x₁) M₁.F) with hlt | hge
  · rw [List.getElem_append_left (by rw [List.length_map, hn₁]; exact hlt), List.getElem_map]
    have hk := count_of_getElem?_filter_range (M₁.outFace x₁)
      (List.getElem?_eq_getElem (l := (List.range M₁.F).filter (M₁.outFace x₁)) (i := a)
        (by omega))
    let z : Fin M₁.F := ⟨_, hk.1⟩
    have hz : ¬ M₁.SameFace x₁ z := (M₁.toMap.outFace_iff x₁ z).mp hk.2.1
    have heq : (⟨a, by rw [hF]; exact ha⟩ : Fin (pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).F) =
        pasteRenum M₁ M₂ x₁ x₂
        (Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ z hz) := by
      apply Fin.ext
      rw [pasteRenum_inL]
      exact hk.2.2.symm
    rw [heq, hfL]
  · rw [List.getElem_append_right (by rw [List.length_map, hn₁]; exact hge), List.getElem_map]
    simp only [List.length_map, hn₁]
    have hk := count_of_getElem?_filter_range (M₂.outFace x₂)
      (List.getElem?_eq_getElem (l := (List.range M₂.F).filter (M₂.outFace x₂))
        (i := a - surfCount (M₁.outFace x₁) M₁.F) (by rw [hn₂]; omega))
    let z : Fin M₂.F := ⟨_, hk.1⟩
    have hz : ¬ M₂.SameFace x₂ z := (M₂.toMap.outFace_iff x₂ z).mp hk.2.1
    have heq : (⟨a, by rw [hF]; exact ha⟩ : Fin (pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).F) =
        pasteRenum M₁ M₂ x₁ x₂
        (Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ z hz) := by
      apply Fin.ext
      rw [pasteRenum_inR]
      simp only [pasteInRN, z, hk.2.2]
      omega
    rw [heq, hfR]


/-- **The words of the pasted map.** When both faces are simple, the words of `pasteN` are
`pasteWords`. -/
theorem pasteN_encode (hS₁ : M₁.IsSimpleFace x₁) :
    (pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).encode = pasteWords M₁ M₂ x₁ x₂ := by
  set P := M₁.toMap.pasteFace M₂.toMap x₁ x₂ h1 h2 hL hS₂ with hP
  have hlabP : (pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).lab = fun a =>
      (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).lab ((pasteRenum M₁ M₂ x₁ x₂).symm a) := rfl
  have ht0 : (pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).t0 = fun a =>
      pasteRenum M₁ M₂ x₁ x₂ (P.t0 ((pasteRenum M₁ M₂ x₁ x₂).symm a)) := rfl
  have ht1 : (pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).t1 = fun a =>
      pasteRenum M₁ M₂ x₁ x₂ (P.t1 ((pasteRenum M₁ M₂ x₁ x₂).symm a)) := rfl
  have ht2 : (pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).t2 = fun a =>
      pasteRenum M₁ M₂ x₁ x₂ (P.t2 ((pasteRenum M₁ M₂ x₁ x₂).symm a)) := rfl
  have hF : (pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).F =
      surfCount (M₁.outFace x₁) M₁.F + surfCount (M₂.outFace x₂) M₂.F := rfl
  simp only [NodeMap.encode, Map.encode, pasteWords]
  rw [pasteN_ofFn h1 h2 hL hS₂ (fL := fun z => pasteInLN M₁ x₁ (M₁.t0N z))
      (fR := fun z => pasteInRN M₁ M₂ x₁ x₂ (M₂.t0N z)),
    pasteN_ofFn h1 h2 hL hS₂ (fL := fun z => pasteInLN M₁ x₁ (M₁.t1N z))
      (fR := fun z => pasteInRN M₁ M₂ x₁ x₂ (M₂.t1N z)),
    pasteN_ofFn h1 h2 hL hS₂ (fL := pasteT2L M₁ M₂ x₁ x₂) (fR := pasteT2R M₁ M₂ x₁ x₂),
    pasteN_ofFn h1 h2 hL hS₂ (fL := M₁.labN) (fR := M₂.labN)]
  · rfl
  · intro z hz
    rw [hlabP]
    simp [Map.pasteInL_eq, NodeMap.labN_val]
  · intro z hz
    rw [hlabP]
    simp [Map.pasteInR_eq, NodeMap.labN_val]
  · intro z hz
    rw [ht2]
    simp only [Equiv.symm_apply_apply]
    unfold pasteT2L
    by_cases hout : ¬ M₁.SameFace x₁ (M₁.t2 z)
    · rw [Map.pasteFace_t2_L_out h1 h2 hL hS₂ z hz hout, pasteRenum_inL, Map.t2N_val,
        ite_eq_left ((M₁.toMap.outFace_iff x₁ _).mpr hout)]
    · rw [not_not] at hout
      rw [Map.pasteFace_t2_L_in h1 h2 hL hS₂ z hz hout, pasteRenum_inR, Map.t2N_val,
        ite_eq_right (by rw [M₁.toMap.outFace_iff x₁ _]; exact not_not.mpr hout),
        Map.faceBij_val, Map.t2N_val]
  · intro z hz
    rw [ht2]
    simp only [Equiv.symm_apply_apply]
    unfold pasteT2R
    by_cases hout : ¬ M₂.SameFace x₂ (M₂.t2 z)
    · rw [Map.pasteFace_t2_R_out h1 h2 hL hS₂ z hz hout, pasteRenum_inR, Map.t2N_val,
        ite_eq_left ((M₂.toMap.outFace_iff x₂ _).mpr hout)]
    · rw [not_not] at hout
      have h' := hS₁.1 _ ((Map.faceBij h1 h2 x₁ x₂ hL).symm ⟨M₂.t2 z, hout⟩).2
      rw [Map.pasteFace_t2_R_toL h1 h2 hL hS₂ z hz hout h', pasteRenum_inL, Map.t2N_val,
        ite_eq_right (by rw [M₂.toMap.outFace_iff x₂ _]; exact not_not.mpr hout),
        Map.faceBij_symm_val, Map.t2N_val]
  · intro z hz
    rw [ht1]
    simp only [Equiv.symm_apply_apply]
    rw [Map.pasteFace_t1_L, pasteRenum_inL, Map.t1N_val]
  · intro z hz
    rw [ht1]
    simp only [Equiv.symm_apply_apply]
    rw [Map.pasteFace_t1_R, pasteRenum_inR, Map.t1N_val]
  · intro z hz
    rw [ht0]
    simp only [Equiv.symm_apply_apply]
    rw [Map.pasteFace_t0_L, pasteRenum_inL, Map.t0N_val]
  · intro z hz
    rw [ht0]
    simp only [Equiv.symm_apply_apply]
    rw [Map.pasteFace_t0_R, pasteRenum_inR, Map.t0N_val]

end Values

end NodeMap

end

end MinorDecomp
