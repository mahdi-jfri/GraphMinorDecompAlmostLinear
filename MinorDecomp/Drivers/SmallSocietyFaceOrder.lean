module

public import MinorDecomp.Drivers.SmallSocietyOrbits
import MinorDecomp.Maps.Faces
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.List.NodupEquivFin
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the corners of a rendition face

The first return of the forward face step marks the end of the list of
corners. Only one turn around a face is allowed when matching terminals.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Count steps from a flag until it next appears in the same directed face walk. -/
wram_def checkedFacePeriod (a, b, n, s) {
  x := s
  for i in 0 .. n {
    x := mem[a + x]
    x := mem[b + x]
    if x == s { return i + 1 }
  }
  return 0
}

/-- The length of the walk is the face period used in `AppearsAround` (Section 4). -/
def checkedFacePeriodSpec (w : ℕ) : Spec (Σ M : Map, Fin M.F) where
  pre := fun ⟨M, s⟩ args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, M.F, s.val] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧
      1 < 2 ^ w ∧ Function.Involutive M.t0 ∧ Function.Involutive M.t1⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * $ ((75 * M.F + 30 : ℕ) : ℤ)
  post := fun ⟨M, s⟩ args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, M.F, s.val] ∧ r = M.faceLength s⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val)

/-- The first positive return occurs within the number of flags. -/
theorem checkedFacePeriod_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkedFacePeriod) :
    Meets w p f (checkedFacePeriodSpec w) := by
  sep_enter ⟨M, s⟩ with ha hb hw h0 h1
  let as := List.ofFn fun i => (M.t0 i).val
  let bs := List.ofFn fun i => (M.t1 i).val
  have hla : as.length = M.F := List.length_ofFn
  have hlb : bs.length = M.F := List.length_ofFn
  have getA (x : Fin M.F) : as[x.val]'(by rw [hla]; exact x.isLt) = (M.t0 x).val := by simp [as]
  have getB (x : Fin M.F) : bs[x.val]'(by rw [hlb]; exact x.isLt) = (M.t1 x).val := by simp [bs]
  have hpos : 0 < M.faceLength s := DihedralPair.minimalPeriod_pos h0 h1 s
  have hper : M.faceStep^[M.faceLength s] s = s :=
    Function.isPeriodicPt_minimalPeriod M.faceStep s
  have hbound : M.faceLength s ≤ M.F := by
    simpa only [Map.faceLength, Fintype.card_fin] using
      (Function.minimalPeriod_le_card (f := M.faceStep) (x := s))
  sep_step
  sep_for (fun i =>
    ⟨[a, b, M.F, s.val, (M.faceStep^[i] s).val, i], i ≤ M.F ∧
      (∀ j, 0 < j → j ≤ i → M.faceStep^[j] s ≠ s),
      60 * (M.F - i) + 5, [Assn.list a as, Assn.list b bs]⟩)
  · let x := M.faceStep^[i] s
    have hx : x.val < M.F := x.isLt
    have hbnd : (M.t0 x).val < M.F := (M.t0 x).isLt
    sep_step
    rw [getA x] at hx_1
    subst hx_1
    sep_step
    rw [getB (M.t0 x)] at hx_1
    have hnext : M.faceStep^[i + 1] s = M.t1 (M.t0 x) := by
      rw [Function.iterate_succ_apply']
      rfl
    sep_step
    · have hret : M.faceStep^[i + 1] s = s := Fin.ext (by rwa [hnext, ← hx_1])
      have hle : M.faceLength s ≤ i + 1 :=
        Function.IsPeriodicPt.minimalPeriod_le (by wr_omega) hret
      have he : i + 1 = M.faceLength s := by
        by_contra! hne
        exact hinv_1 _ hpos (by wr_omega) hper
      sep_run
    · sep_run
      intro j hj hj'
      rcases Nat.lt_or_eq_of_le hj' with hlt | rfl
      · exact hinv_1 j hj (by wr_omega)
      · rw [hnext]
        intro h
        exact hcond (hx_1.trans (congrArg Fin.val h))
  · sep_run
    exact False.elim (hinv_1 _ hpos (by wr_omega) hper)

/-- The labels met in one turn of the face walk, using the node-map encoding. -/
noncomputable def faceLabelWords (M : NodeMap) (s : Fin M.F) : List ℕ :=
  List.ofFn fun i : Fin (M.faceLength s) => labCode (M.lab (M.faceStep^[i.val] s))

private theorem labCode_eq_succ_iff {x : Option ℕ} {v : ℕ} :
    labCode x = v + 1 ↔ x = some v := by
  cases x <;> simp [labCode]

/-- Subsequence matching along one turn is exactly the increasing position
condition in `AppearsAround` for the chosen starting flag. -/
theorem faceLabelWords_sublist_iff (M : NodeMap) (s : Fin M.F) (Ω : List ℕ) :
    (Ω.map (· + 1)).Sublist (faceLabelWords M s) ↔
      ∃ pos : Fin Ω.length → ℕ, StrictMono pos ∧
        (∀ i, pos i < M.faceLength s) ∧
        ∀ i, M.lab (M.faceStep^[pos i] s) = some Ω[i] := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  have hΩ : (Ω.map (· + 1)).length = Ω.length := List.length_map _
  have hface : (faceLabelWords M s).length = M.faceLength s := List.length_ofFn
  constructor
  · rintro ⟨f, hf⟩
    let idx (i : Fin Ω.length) : Fin ((Ω.map (· + 1)).length) := Fin.cast hΩ.symm i
    let pos (i : Fin Ω.length) : ℕ := (f (idx i)).val
    refine ⟨pos, fun i j hij => f.strictMono hij, ?_, ?_⟩
    · intro i
      rw [← hface]
      exact (f (idx i)).isLt
    · intro i
      have h := hf (idx i)
      simp only [faceLabelWords, List.get_eq_getElem, List.getElem_map,
        List.getElem_ofFn] at h
      exact labCode_eq_succ_iff.mp h.symm
  · rintro ⟨pos, hmono, hbound, hlab⟩
    let idx (i : Fin ((Ω.map (· + 1)).length)) : Fin Ω.length := Fin.cast hΩ i
    let f (i : Fin ((Ω.map (· + 1)).length)) : Fin (faceLabelWords M s).length :=
      ⟨pos (idx i), hface ▸ hbound (idx i)⟩
    refine ⟨OrderEmbedding.ofStrictMono f (fun i j hij => hmono hij), fun i => ?_⟩
    have h := hlab (idx i)
    change (Ω.map (· + 1))[i.val] = (faceLabelWords M s)[(f i).val]
    simp only [faceLabelWords, List.getElem_map, List.getElem_ofFn, f]
    change Ω[(idx i).val] + 1 = labCode (M.lab (M.faceStep^[pos (idx i)] s))
    rw [h]
    rfl

/-- Consume the next requested label when the current corner has it. -/
wram_def consumeFaceLabel (lab, x, want, k, j) {
  if j < k {
    if mem[lab + x] == mem[want + j] { return j + 1 }
  }
  return j
}

/-- The greedy rule for one corner during the face scan. -/
def faceLabelCursor (labels : List ℕ) (x : ℕ) (want : List ℕ) (j : ℕ) : ℕ :=
  if j < want.length ∧ labels.getD x 0 = want.getD j 0 then j + 1 else j

/-- The one-corner check preserves the input lists. -/
def consumeFaceLabelSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (ls, x, want, j) args => ⨆ (c : ℕ) (d : ℕ),
    ⌜args = [c, x, d, want.length, j] ∧ x < ls.length ∧ c + ls.length < 2 ^ w ∧
      d + want.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list c ls * Assn.list d want * $ 65
  post := fun (ls, x, want, j) args r => ⨆ (c : ℕ) (d : ℕ),
    ⌜args = [c, x, d, want.length, j] ∧ r = faceLabelCursor ls x want j⌝ *
    Assn.list c ls * Assn.list d want

/-- The one-corner Word-RAM check implements the greedy cursor rule. -/
theorem consumeFaceLabel_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some consumeFaceLabel) : Meets w p f (consumeFaceLabelSpec w) := by
  sep_enter ⟨ls, x, want, j⟩ with hx hc hd hw
  sep_run
  all_goals simp_all only [faceLabelCursor, List.getD_eq_getElem, and_self, true_and, ↓reduceIte]
  simp [Nat.not_lt.mpr hcond]

/-- Greedily advance the requested label cursor as the face walk meets each label. -/
wram_def matchFaceLabels (consume : ℕ) (a, b, lab, want, len, k, s) {
  x := s
  matched := 0
  for i in 0 .. len {
    matched := consume(lab, x, want, k, matched)
    x := mem[a + x]
    x := mem[b + x]
  }
  if matched == k { return 1 } else { return 0 }
}

/-- The target list consists of encoded labels, and the scan takes exactly one turn. -/
def matchFaceLabelsSpec (w : ℕ) : Spec (Σ M : NodeMap, Fin M.F × List ℕ) where
  pre := fun ⟨M, s, want⟩ args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ),
    ⌜args = [a, b, c, d, M.faceLength s, want.length, s.val] ∧
      a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧
      d + want.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i)) * Assn.list d want *
    $ ((100 * M.faceLength s + 50 : ℕ) : ℤ)
  post := fun ⟨M, s, want⟩ args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ),
    ⌜args = [a, b, c, d, M.faceLength s, want.length, s.val] ∧ r ≤ 1 ∧
      (r = 1 ↔ want.Sublist (faceLabelWords M s))⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i)) * Assn.list d want

private theorem sublist_drop_step_eq {want seen : List ℕ} {j i : ℕ}
    (hj : j < want.length) (hi : i < seen.length) (he : want[j] = seen[i]) :
    (want.drop j).Sublist (seen.drop i) ↔ (want.drop (j + 1)).Sublist (seen.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hj, List.drop_eq_getElem_cons hi, he, List.cons_sublist_cons]

private theorem sublist_drop_step_ne {want seen : List ℕ} {j i : ℕ}
    (hj : j < want.length) (hi : i < seen.length) (he : want[j] ≠ seen[i]) :
    (want.drop j).Sublist (seen.drop i) ↔ (want.drop j).Sublist (seen.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hj, List.drop_eq_getElem_cons hi, List.cons_sublist_cons']
  simp [he]

/-- The greedy face scan has the same accepting cases as the subsequence test. -/
theorem matchFaceLabels_meets {w : ℕ} {p : Program} {f consume : ℕ}
    (hp : p.procs[f]? = some (matchFaceLabels consume))
    (hConsume : Meets w p consume (consumeFaceLabelSpec w)) :
    Meets w p f (matchFaceLabelsSpec w) := by
  sep_enter ⟨M, s, want⟩ with ha hb hc hd hw
  let as := List.ofFn fun i => (M.t0 i).val
  let bs := List.ofFn fun i => (M.t1 i).val
  let labels := List.ofFn fun i => labCode (M.lab i)
  let seen := faceLabelWords M s
  have hla : as.length = M.F := List.length_ofFn
  have hlb : bs.length = M.F := List.length_ofFn
  have hll : labels.length = M.F := List.length_ofFn
  have hls : seen.length = M.faceLength s := List.length_ofFn
  have getA (x : Fin M.F) : as[x.val]'(by rw [hla]; exact x.isLt) = (M.t0 x).val := by simp [as]
  have getB (x : Fin M.F) : bs[x.val]'(by rw [hlb]; exact x.isLt) = (M.t1 x).val := by simp [bs]
  sep_step
  sep_step
  sep_for (fun i (j : ℕ) =>
    ⟨[a, b, c, d, M.faceLength s, want.length, s.val, (M.faceStep^[i] s).val, j, i],
      i ≤ M.faceLength s ∧ j ≤ want.length ∧
        ((want.drop j).Sublist (seen.drop i) ↔ want.Sublist seen),
      90 * (M.faceLength s - i) + 12,
      [Assn.list a as, Assn.list b bs, Assn.list c labels, Assn.list d want]⟩) with j
  · let x := M.faceStep^[i] s
    have hx : x.val < M.F := x.isLt
    have hax : (M.t0 x).val < M.F := (M.t0 x).isLt
    have hsi : i < seen.length := by wr_omega
    have hli : x.val < labels.length := by wr_omega
    have hlabel : labels.getD x.val 0 = seen[i] := by
      simp only [List.getD_eq_getElem _ _ hli, labels, seen, faceLabelWords, List.getElem_ofFn, x]
    sep_step from (labels, x.val, want, j) with hmatched
    have hcur : matched = if j < want.length ∧ seen[i] = want.getD j 0 then j + 1 else j := by
      rw [hmatched, faceLabelCursor, hlabel]
    have hbound : matched ≤ want.length := by split at hcur <;> wr_omega
    have hinvNext : (want.drop matched).Sublist (seen.drop (i + 1)) ↔ want.Sublist seen := by
      by_cases hj : j < want.length
      · rw [List.getD_eq_getElem _ _ hj] at hcur
        by_cases he : seen[i] = want[j]
        · have hm : matched = j + 1 := by simpa only [hj, he, and_self, ↓reduceIte] using hcur
          rw [hm, ← sublist_drop_step_eq hj hsi he.symm]
          exact hinv_2
        · have hm : matched = j := by simpa only [he, and_false, ↓reduceIte] using hcur
          rw [hm, ← sublist_drop_step_ne hj hsi (Ne.symm he)]
          exact hinv_2
      · have hm : matched = j := by simpa only [hj, false_and, ↓reduceIte] using hcur
        have hdrop : want.drop j = [] := List.drop_eq_nil_of_le (by wr_omega)
        rw [hm, hdrop]
        exact ⟨fun _ => hinv_2.mp (hdrop ▸ List.nil_sublist _), fun _ => List.nil_sublist _⟩
    sep_step
    rw [getA x] at hx_1
    subst hx_1
    sep_run
    rw [getB (M.t0 x), Function.iterate_succ_apply']
    rfl
  · have hfinish : j = want.length ↔ want.Sublist seen := by
      rw [← hinv_2, List.drop_eq_nil_of_le (by wr_omega : seen.length ≤ M.faceLength s),
        List.sublist_nil]
      constructor
      · intro he
        exact List.drop_eq_nil_of_le (by wr_omega)
      · intro he
        have hlen := congrArg List.length he
        simp only [List.length_drop, List.length_nil] at hlen
        wr_omega
    sep_run
    all_goals rw [← hfinish]
    all_goals wr_omega

/-- Try each flag of the marked face as a starting corner of the terminal list. -/
wram_def checkedAppearsAround (orbit period matchLabels : ℕ) (a, b, c, d, n, k, f) {
  for i in 0 .. n {
    same := orbit(a, b, n, f, i)
    if same == 1 {
      len := period(a, b, n, i)
      ok := matchLabels(a, b, c, d, len, k, i)
      if ok == 1 { return 1 }
    }
  }
  return 0
}

/-- The terminal list is supplied as encoded labels. The checker accepts exactly
`NodeMap.AppearsAround`, including the choice of starting flag. -/
def checkedAppearsAroundSpec (w : ℕ) : Spec (Σ M : NodeMap, Fin M.F × List ℕ) where
  pre := fun ⟨M, face, Ω⟩ args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ),
    ⌜args = [a, b, c, d, M.F, Ω.length, face.val] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧
      c + M.F < 2 ^ w ∧ d + Ω.length < 2 ^ w ∧ 1 < 2 ^ w ∧
      Function.Involutive M.t0 ∧ Function.Involutive M.t1⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i)) * Assn.list d (Ω.map (· + 1)) *
    $ (((270 * M.F + 290) * M.F + 50 : ℕ) : ℤ)
  post := fun ⟨M, face, Ω⟩ args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ),
    ⌜args = [a, b, c, d, M.F, Ω.length, face.val] ∧ r ≤ 1 ∧
      (r = 1 ↔ M.AppearsAround face Ω)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => labCode (M.lab i)) * Assn.list d (Ω.map (· + 1))

private theorem appearsAround_iff_sublist (M : NodeMap) (face : Fin M.F) (Ω : List ℕ) :
    M.AppearsAround face Ω ↔ ∃ s : Fin M.F, M.SameFace face s ∧
      (Ω.map (· + 1)).Sublist (faceLabelWords M s) := by
  unfold NodeMap.AppearsAround
  simp only [faceLabelWords_sublist_iff]

/-- The complete face-order test agrees with the marked-face condition in a rendition. -/
theorem checkedAppearsAround_meets {w : ℕ} {p : Program} {f orbit period matchLabels : ℕ}
    (hp : p.procs[f]? = some (checkedAppearsAround orbit period matchLabels))
    (hOrbit : Meets w p orbit (checkedFlagOrbitSpec w))
    (hPeriod : Meets w p period (checkedFacePeriodSpec w))
    (hMatch : Meets w p matchLabels (matchFaceLabelsSpec w)) :
    Meets w p f (checkedAppearsAroundSpec w) := by
  sep_enter ⟨M, face, Ω⟩ with ha hb hc hd hw h0 h1
  let as := List.ofFn fun i => (M.t0 i).val
  let bs := List.ofFn fun i => (M.t1 i).val
  let labels := List.ofFn fun i => labCode (M.lab i)
  let want := Ω.map (· + 1)
  have hwant : want.length = Ω.length := List.length_map _
  sep_for (fun i (r : ℕ × ℕ × ℕ) =>
    ⟨[a, b, c, d, M.F, Ω.length, face.val, i, r.1, r.2.1, r.2.2],
      i ≤ M.F ∧ (∀ s : Fin M.F, s.val < i → M.SameFace face s →
        ¬ want.Sublist (faceLabelWords M s)),
      (270 * M.F + 270) * (M.F - i) + 8,
      [Assn.list a as, Assn.list b bs, Assn.list c labels, Assn.list d want]⟩)
    with ⟨oldSame, oldLen, oldOk⟩
  · let s : Fin M.F := ⟨i, hhi⟩
    have hperiod : M.faceLength s ≤ M.F := by
      simpa only [Map.faceLength, Fintype.card_fin] using
        (Function.minimalPeriod_le_card (f := M.faceStep) (x := s))
    have hbudget : (270 * (M.F : ℤ) + 270) * (M.F - (i + 1 : ℤ)) +
        (270 * M.F + 270) = (270 * M.F + 270) * (M.F - i) := by ring
    sep_step from (⟨M.F, M.t0, M.t1, face, s⟩ : Σ n : ℕ,
      (Fin n → Fin n) × (Fin n → Fin n) × Fin n × Fin n) with hbit hreach
    have hs : same = 1 ↔ M.SameFace face s := hreach.trans Map.sameFace_iff_eqvGen.symm
    sep_step
    · sep_step from (⟨M.toMap, s⟩ : Σ M : Map, Fin M.F) with hlen
      sep_step from (⟨M, s, want⟩ : Σ M : NodeMap, Fin M.F × List ℕ) with _ _ hok hmatch
      sep_step
      · sep_run
        · push_cast
          wr_nlinarith only [hbudget, show (0 : ℤ) ≤ M.F - (i + 1 : ℤ) by wr_omega,
            show (M.faceLength s : ℤ) ≤ M.F by exact_mod_cast hperiod]
        rw [appearsAround_iff_sublist]
        exact ⟨fun _ => ⟨s, hs.mp hcond, hmatch.mp hcond_1⟩, fun _ => rfl⟩
      · sep_run
        intro t ht htFace htSub
        rcases Nat.lt_or_eq_of_le (show t.val ≤ i by wr_omega) with hlt | he
        · exact hinv_1 t hlt htFace htSub
        · have he' : t = s := Fin.ext he
          exact hcond_1 (hmatch.mpr (he' ▸ htSub))
    · sep_run
      intro t ht htFace htSub
      rcases Nat.lt_or_eq_of_le (show t.val ≤ i by wr_omega) with hlt | he
      · exact hinv_1 t hlt htFace htSub
      · have he' : t = s := Fin.ext he
        exact hcond (hs.mpr (he' ▸ htFace))
  · sep_run
    rw [appearsAround_iff_sublist]
    exact ⟨fun he => by wr_omega, fun ⟨s, hs, hm⟩ =>
      False.elim (hinv_1 s (by have := s.isLt; wr_omega) hs hm)⟩

end MinorDecomp
