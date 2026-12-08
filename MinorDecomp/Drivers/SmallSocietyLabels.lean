module

public import MinorDecomp.Drivers.SmallSocietyOrbits
import MinorDecomp.Maps.Basic
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Checking the labels of a rendition map

A flag label must name a vertex of the input graph. It must stay fixed
under both steps around a map vertex. Equal nonzero labels must occur
in the same vertex orbit.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Check label range and preservation around each vertex of the map. -/
wram_def checkedLocalLabels (a, b, c, n, cap) {
  for i in 0 .. n {
    label := mem[c + i]
    if cap < label { return 0 }
    x := mem[a + i]
    y := mem[b + i]
    if mem[c + x] == label { skip } else { return 0 }
    if mem[c + y] == label { skip } else { return 0 }
  }
  return 1
}

/-- The local part of node labeling in Section 4. -/
def LocalRenditionLabel (M : NodeMap) (cap : ℕ) (x : Fin M.F) : Prop :=
  labCode (M.lab x) ≤ cap ∧ M.lab (M.t1 x) = M.lab x ∧ M.lab (M.t2 x) = M.lab x

/-- The label check reads the two vertex-step tables and the label table. -/
def checkedLocalLabelsSpec (w : ℕ) : Spec (NodeMap × ℕ) where
  pre := fun (M, cap) args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F, cap] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list a (List.ofFn fun i => (M.t1 i).val) *
    Assn.list b (List.ofFn fun i => (M.t2 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i)) * $ ((120 * M.F + 30 : ℕ) : ℤ)
  post := fun (M, cap) args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F, cap] ∧ r ≤ 1 ∧ (r = 1 ↔ ∀ x, LocalRenditionLabel M cap x)⌝ *
    Assn.list a (List.ofFn fun i => (M.t1 i).val) *
    Assn.list b (List.ofFn fun i => (M.t2 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i))

private theorem labCode_injective : Function.Injective labCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [labCode]

/-- This form of the label test is equivalent to the range and preservation
clauses of `Rendition.IsRendition` and `NodeMap.IsValid`. -/
theorem localRenditionLabel_iff (M : NodeMap) (cap : ℕ) :
    (∀ x, LocalRenditionLabel M cap x) ↔
      (∀ v, M.IsNode v → v < cap) ∧
      (∀ x, M.lab (M.t1 x) = M.lab x ∧ M.lab (M.t2 x) = M.lab x) := by
  constructor
  · intro h
    refine ⟨fun v ⟨x, hx⟩ => ?_, fun x => (h x).2⟩
    have hr := (h x).1
    rw [hx, labCode] at hr
    wr_omega
  · rintro ⟨hr, hs⟩ x
    refine ⟨?_, (hs x).1, (hs x).2⟩
    cases he : M.lab x with
    | none => simp [labCode]
    | some v =>
      have hv := hr v ⟨x, he⟩
      simp [labCode]
      wr_omega

/-- The scan verifies all local label conditions. -/
theorem checkedLocalLabels_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkedLocalLabels) :
    Meets w p f (checkedLocalLabelsSpec w) := by
  sep_enter ⟨M, cap⟩ with ha hb hc hw
  let as := List.ofFn fun i => (M.t1 i).val
  let bs := List.ofFn fun i => (M.t2 i).val
  let ls := List.ofFn fun i => labCode (M.lab i)
  have hla : as.length = M.F := List.length_ofFn
  have hlb : bs.length = M.F := List.length_ofFn
  have hls : ls.length = M.F := List.length_ofFn
  have getA (x : Fin M.F) : as[x.val]'(by rw [hla]; exact x.isLt) = (M.t1 x).val := by simp [as]
  have getB (x : Fin M.F) : bs[x.val]'(by rw [hlb]; exact x.isLt) = (M.t2 x).val := by simp [bs]
  have getL (x : Fin M.F) : ls[x.val]'(by rw [hls]; exact x.isLt) = labCode (M.lab x) := by simp [ls]
  sep_for (fun i (r : ℕ × ℕ × ℕ) =>
    ⟨[a, b, c, M.F, cap, i, r.1, r.2.1, r.2.2],
      i ≤ M.F ∧ (∀ x : Fin M.F, x.val < i → LocalRenditionLabel M cap x),
      100 * (M.F - i) + 6, [Assn.list a as, Assn.list b bs, Assn.list c ls]⟩)
    with ⟨oldL, oldX, oldY⟩
  · let x : Fin M.F := ⟨i, hhi⟩
    have hx : x.val = i := rfl
    have gl : ls[i]'(by wr_omega) = labCode (M.lab x) := getL x
    have ga : as[i]'(by wr_omega) = (M.t1 x).val := getA x
    have gb : bs[i]'(by wr_omega) = (M.t2 x).val := getB x
    have h1 : as[i]'(by wr_omega) < ls.length := by rw [ga, hls]; exact (M.t1 x).isLt
    have h2 : bs[i]'(by wr_omega) < ls.length := by rw [gb, hls]; exact (M.t2 x).isLt
    have gl1 : ls[as[i]'(by wr_omega)]'h1 = labCode (M.lab (M.t1 x)) := by
      rw [← List.getD_eq_getElem ls 0 h1, ga,
        List.getD_eq_getElem _ _ (by rw [hls]; exact (M.t1 x).isLt)]
      exact getL _
    have gl2 : ls[bs[i]'(by wr_omega)]'h2 = labCode (M.lab (M.t2 x)) := by
      rw [← List.getD_eq_getElem ls 0 h2, gb,
        List.getD_eq_getElem _ _ (by rw [hls]; exact (M.t2 x).isLt)]
      exact getL _
    sep_step
    sep_step
    · sep_run
      refine ⟨fun he => by wr_omega, fun hall => False.elim ?_⟩
      have hle := (hall x).1
      wr_omega
    · sep_run
      all_goals simp only [gl1, gl2, gl] at *
      all_goals first
        | (intro t ht
           rcases Nat.lt_or_eq_of_le (show t.val ≤ i by wr_omega) with hlt | he
           · exact hinv_1 t hlt
           · have h : t = x := Fin.ext he
             rw [h]
             exact ⟨hcond, labCode_injective hcond_1, labCode_injective hcond_2⟩)
        | (refine ⟨fun he => by wr_omega, fun hall => False.elim ?_⟩
           have h := hall x
           first
           | exact hcond_1 (congrArg labCode h.2.1)
           | exact hcond_2 (congrArg labCode h.2.2))
  · sep_run

/-- Equal nonzero flag labels are allowed only in a single vertex orbit. -/
wram_def checkedLabelPair (orbit : ℕ) (a, b, c, n, x, y) {
  left := mem[c + x]
  right := mem[c + y]
  if left == 0 { return 1 }
  if left == right { skip } else { return 1 }
  result := orbit(a, b, n, x, y)
  return result
}

/-- The pair test decides the uniqueness condition of `NodeMap.IsValid`. -/
def checkedLabelPairSpec (w : ℕ) : Spec (Σ M : NodeMap, Fin M.F × Fin M.F) where
  pre := fun ⟨M, x, y⟩ args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F, x.val, y.val] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧
      1 < 2 ^ w ∧ Function.Involutive M.t1 ∧ Function.Involutive M.t2⌝ *
    Assn.list a (List.ofFn fun i => (M.t1 i).val) *
    Assn.list b (List.ofFn fun i => (M.t2 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i)) * $ ((95 * M.F + 135 : ℕ) : ℤ)
  post := fun ⟨M, x, y⟩ args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F, x.val, y.val] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ v, M.lab x = some v → M.lab y = some v → M.SameVertex x y)⌝ *
    Assn.list a (List.ofFn fun i => (M.t1 i).val) *
    Assn.list b (List.ofFn fun i => (M.t2 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i))

/-- The orbit test enforces uniqueness for a pair of labeled flags. -/
theorem checkedLabelPair_meets {w : ℕ} {p : Program} {f orbit : ℕ}
    (hp : p.procs[f]? = some (checkedLabelPair orbit))
    (hOrbit : Meets w p orbit (checkedFlagOrbitSpec w)) :
    Meets w p f (checkedLabelPairSpec w) := by
  sep_enter ⟨M, x, y⟩ with ha hb hc hw h1 h2
  have hx : x.val < (List.ofFn fun i => labCode (M.lab i)).length := by
    rw [List.length_ofFn]; exact x.isLt
  have hy : y.val < (List.ofFn fun i => labCode (M.lab i)).length := by
    rw [List.length_ofFn]; exact y.isLt
  sep_step
  subst left
  sep_step
  subst right
  sep_step
  · sep_run
    refine ⟨fun _ v hxv _ => False.elim ?_, fun _ => rfl⟩
    have he : labCode (M.lab x) = 0 := by simpa using hcond
    rw [hxv, labCode] at he
    wr_omega
  · sep_step
    sep_step
    · sep_step
      sep_step from (⟨M.F, M.t1, M.t2, x, y⟩ : Σ n : ℕ,
        (Fin n → Fin n) × (Fin n → Fin n) × Fin n × Fin n) with hb hgood
      have hsame : result = 1 ↔ M.SameVertex x y := hgood.trans Map.sameVertex_iff_eqvGen.symm
      have hlabels : M.lab x = M.lab y := labCode_injective (by simpa using hcond_1)
      obtain ⟨v, hv⟩ : ∃ v, M.lab x = some v := by
        cases h : M.lab x with
        | none =>
          have : labCode (M.lab x) ≠ 0 := by simpa using hcond
          simp [h, labCode] at this
        | some v => exact ⟨v, rfl⟩
      sep_run
      rw [hsame]
      exact ⟨fun h _ _ _ => h, fun h => h v hv (hlabels.symm.trans hv)⟩
    · sep_run
      refine ⟨fun _ v hv hu => False.elim ?_, fun _ => rfl⟩
      have he : labCode (M.lab x) ≠ labCode (M.lab y) := by simpa using hcond_1
      exact he (congrArg labCode (hv.trans hu.symm))

/-- Check one flag against all flags of the map. -/
wram_def checkedLabelRow (pair : ℕ) (a, b, c, n, x) {
  for i in 0 .. n {
    valid := pair(a, b, c, n, x, i)
    if valid == 0 { return 0 }
  }
  return 1
}

/-- The verified label pairs for a fixed flag in a node map. -/
def checkedLabelRowSpec (w : ℕ) : Spec (Σ M : NodeMap, Fin M.F) where
  pre := fun ⟨M, x⟩ args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F, x.val] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧
      1 < 2 ^ w ∧ Function.Involutive M.t1 ∧ Function.Involutive M.t2⌝ *
    Assn.list a (List.ofFn fun i => (M.t1 i).val) *
    Assn.list b (List.ofFn fun i => (M.t2 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i)) * $ (((95 * M.F + 240) * M.F + 30 : ℕ) : ℤ)
  post := fun ⟨M, x⟩ args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F, x.val] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ y v, M.lab x = some v → M.lab y = some v → M.SameVertex x y)⌝ *
    Assn.list a (List.ofFn fun i => (M.t1 i).val) *
    Assn.list b (List.ofFn fun i => (M.t2 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i))

/-- The row check accepts when every occurrence of the chosen label shares its vertex. -/
theorem checkedLabelRow_meets {w : ℕ} {p : Program} {f pair : ℕ}
    (hp : p.procs[f]? = some (checkedLabelRow pair))
    (hPair : Meets w p pair (checkedLabelPairSpec w)) :
    Meets w p f (checkedLabelRowSpec w) := by
  sep_enter ⟨M, x⟩ with ha hb hc hw h1 h2
  let as := List.ofFn fun i => (M.t1 i).val
  let bs := List.ofFn fun i => (M.t2 i).val
  let ls := List.ofFn fun i => labCode (M.lab i)
  sep_for (fun i (prior : ℕ) =>
    ⟨[a, b, c, M.F, x.val, i, prior], i ≤ M.F ∧
      (∀ (y : Fin M.F), y.val < i → ∀ v,
        M.lab x = some v → M.lab y = some v → M.SameVertex x y),
      (95 * M.F + 220) * (M.F - i) + 5,
      [Assn.list a as, Assn.list b bs, Assn.list c ls]⟩) with prior
  · let y : Fin M.F := ⟨i, hhi⟩
    sep_step from (⟨M, x, y⟩ : Σ M : NodeMap, Fin M.F × Fin M.F) with hv hcorrect
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (M.F : ℤ) - i := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd (show (0 : ℤ) ≤ 95 * M.F + 220 by positivity)
        push_cast
        wr_linarith only [hm]
      exact ⟨fun he => by wr_omega, fun hall => by have := hcorrect.mpr (hall y); wr_omega⟩
    · sep_run
      intro z hz v hx hzv
      rcases Nat.lt_or_eq_of_le (show z.val ≤ i by wr_omega) with hlt | he
      · exact hinv_1 z hlt v hx hzv
      · have : z = y := Fin.ext he
        subst z
        exact hcorrect.mp (by wr_omega) v hx hzv
  · sep_run
    exact ⟨fun _ y => hinv_1 y (by have := y.isLt; wr_omega), fun _ => rfl⟩

/-- Check every flag label against all other occurrences of that label. -/
wram_def checkedUniqueLabels (row : ℕ) (a, b, c, n) {
  for i in 0 .. n {
    valid := row(a, b, c, n, i)
    if valid == 0 { return 0 }
  }
  return 1
}

/-- This is the final label condition in `NodeMap.IsValid` (Section 4). -/
def checkedUniqueLabelsSpec (w : ℕ) : Spec NodeMap where
  pre := fun M args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧
      1 < 2 ^ w ∧ Function.Involutive M.t1 ∧ Function.Involutive M.t2⌝ *
    Assn.list a (List.ofFn fun i => (M.t1 i).val) *
    Assn.list b (List.ofFn fun i => (M.t2 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i)) *
    $ ((((95 * M.F + 240) * M.F + 130) * M.F + 35 : ℕ) : ℤ)
  post := fun M args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ x y v, M.lab x = some v → M.lab y = some v → M.SameVertex x y)⌝ *
    Assn.list a (List.ofFn fun i => (M.t1 i).val) *
    Assn.list b (List.ofFn fun i => (M.t2 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i))

/-- The outer loop checks the label uniqueness condition at every flag. -/
theorem checkedUniqueLabels_meets {w : ℕ} {p : Program} {f row : ℕ}
    (hp : p.procs[f]? = some (checkedUniqueLabels row))
    (hRow : Meets w p row (checkedLabelRowSpec w)) :
    Meets w p f (checkedUniqueLabelsSpec w) := by
  sep_enter M with ha hb hc hw h1 h2
  let as := List.ofFn fun i => (M.t1 i).val
  let bs := List.ofFn fun i => (M.t2 i).val
  let ls := List.ofFn fun i => labCode (M.lab i)
  sep_for (fun i (prior : ℕ) =>
    ⟨[a, b, c, M.F, i, prior], i ≤ M.F ∧
      (∀ (x : Fin M.F), x.val < i → ∀ y v,
        M.lab x = some v → M.lab y = some v → M.SameVertex x y),
      ((95 * M.F + 240) * M.F + 110) * (M.F - i) + 5,
      [Assn.list a as, Assn.list b bs, Assn.list c ls]⟩) with prior
  · let x : Fin M.F := ⟨i, hhi⟩
    sep_step from (⟨M, x⟩ : Σ M : NodeMap, Fin M.F) with hv hcorrect
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (M.F : ℤ) - i := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd
          (show (0 : ℤ) ≤ (95 * M.F + 240) * M.F + 110 by positivity)
        push_cast
        wr_linarith only [hm]
      exact ⟨fun he => by wr_omega, fun hall => by have := hcorrect.mpr (hall x); wr_omega⟩
    · sep_run
      intro z hz y v hx hy
      rcases Nat.lt_or_eq_of_le (show z.val ≤ i by wr_omega) with hlt | he
      · exact hinv_1 z hlt y v hx hy
      · have : z = x := Fin.ext he
        subst z
        exact hcorrect.mp (by wr_omega) y v hx hy
  · sep_run
    exact ⟨fun _ x => hinv_1 x (by have := x.isLt; wr_omega), fun _ => rfl⟩

end MinorDecomp
