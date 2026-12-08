module

public import MinorDecomp.Lean.UnbrLeanCutEmit
import MinorDecomp.Wram.FastArithHook

/-!
# The marks, the answer and the clean-up of Korhonen's Lemma 15.18

Three small programs used by the program of Lemma 15.18 (`lem:alinkedwitness`) around the flow on
the small graph:

* `alMarks` writes the three mark arrays of the flow: the numbers of `bag(t) ∩ N[C]` (`alXH`),
  the numbers of `N(C)` (`alZH`), and all numbers.
* `alOut` reads the answer `1 :: encList S ++ encList A_side` of the flow and writes the vertices
  of `S` and of `A_side` of `G`, through the numbering.
* `alClear` clears the numbers, so that the array of numbers is zero again.

Each takes `O(|N[C]|)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Arrays filled up to an index -/

/-- The array of length `nn` with `f j` at `j < i` and `0` elsewhere. -/
def alFill (nn : ℕ) (f : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range nn).map fun j => if j < i then f j else 0

@[simp] lemma length_alFill (nn : ℕ) (f : ℕ → ℕ) (i : ℕ) : (alFill nn f i).length = nn := by
  simp [alFill]

lemma alFill_zero (nn : ℕ) (f : ℕ → ℕ) : alFill nn f 0 = List.replicate nn 0 := by
  simp [alFill, List.map_const']

lemma alFill_set {nn : ℕ} (f : ℕ → ℕ) {i : ℕ} :
    (alFill nn f i).set i (f i) = alFill nn f (i + 1) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_set, alFill, List.getElem_map, List.getElem_range]
  by_cases hj : i = j
  · subst hj; simp
  · simp only [hj, ↓reduceIte]
    by_cases hj' : j < i
    · simp [hj', show j < i + 1 by wr_omega]
    · simp [hj', show ¬ j < i + 1 by wr_omega]

lemma alFill_set' {nn : ℕ} (f : ℕ → ℕ) {i c : ℕ} (hc : f i = c) :
    (alFill nn f i).set i c = alFill nn f (i + 1) := by
  rw [← hc]; exact alFill_set f

lemma alSet_head {sb : List ℕ} (h : 0 < sb.length) (y : ℕ) :
    sb.set 0 y = (y :: (sb.take 0).map id) ++ sb.drop (0 + 1) := by
  cases sb with
  | nil => simp at h
  | cons a l => simp

lemma alFill_skip {nn : ℕ} {f : ℕ → ℕ} {i : ℕ} (hf : f i = 0) :
    alFill nn f i = alFill nn f (i + 1) := by
  unfold alFill
  refine List.map_congr_left fun j _ => ?_
  by_cases hj : j < i
  · simp [hj, show j < i + 1 by wr_omega]
  · by_cases hj' : j = i
    · subst hj'; simp [hf]
    · simp [hj, show ¬ j < i + 1 by wr_omega]

lemma alFill_full (nn : ℕ) (f : ℕ → ℕ) : alFill nn f nn = (List.range nn).map f := by
  unfold alFill
  refine List.map_congr_left fun j hj => ?_
  simp [List.mem_range.mp hj]

/-- The mark of the number `j` in the array of `X₀`. -/
def alFA (L : List ℕ) (X₀ : Finset ℕ) (j : ℕ) : ℕ := if L.getD j 0 ∈ X₀ then 1 else 0

/-- The mark of the number `j` in the array of `N(C)`. -/
def alFB (r j : ℕ) : ℕ := if j < r then 0 else 1

/-- The mark of every number in the array of all numbers. -/
def alFV (_ : ℕ) : ℕ := 1

lemma wsMarks_alXH (L : List ℕ) (X₀ : Finset ℕ) :
    wsMarks L.length (alXH L X₀) = (List.range L.length).map (alFA L X₀) := by
  unfold wsMarks
  refine List.map_congr_left fun j hj => ?_
  simp [alXH, alFA, List.mem_range.mp hj]

lemma wsMarks_alZH (L : List ℕ) (r : ℕ) :
    wsMarks L.length (alZH L r) = (List.range L.length).map (alFB r) := by
  unfold wsMarks
  refine List.map_congr_left fun j hj => ?_
  by_cases h : j < r
  · simp [alZH, alFB, h, show ¬ r ≤ j by wr_omega]
  · simp [alZH, alFB, List.mem_range.mp hj, h, show r ≤ j by wr_omega]

/-- The set of a mark array of `X ⊆ {0, …, n - 1}` is `X`. -/
lemma markSet_wsMarks {n : ℕ} {X : Finset ℕ} (hX : X ⊆ Finset.range n) :
    Flow.markSet (wsMarks n X) = (X : Set ℕ) := by
  ext v
  simp only [Flow.markSet, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨hv, hnz⟩
    have hv' : v < n := by simpa [wsMarks] using hv
    rw [List.getD_eq_getElem _ _ hv, getElem_wsMarks] at hnz
    by_contra h; simp [h] at hnz
  · intro hvX
    have hv : v < n := Finset.mem_range.mp (hX hvX)
    refine ⟨by simp [wsMarks]; exact hv, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [wsMarks]; exact hv), getElem_wsMarks]
    simp [hvX]

/-! ## The mark arrays of the flow -/

/-- Write the three mark arrays of the flow on the small graph. -/
wram_def alMarks (xm, vl, nn, r, mA, mB, mV) {
  for i in 0 .. nn {
    mem[mA + i] := mem[xm + mem[vl + i]]
    if i < r { skip } else { mem[mB + i] := 1 }
    mem[mV + i] := 1
  }
  return 0
}

/-- `alMarks` on the numbering list `L` (at `vl`, followed by `vr`) and three zero arrays. -/
def alMarksSpec (w : ℕ) : Spec (ℕ × Finset ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, X₀, L, vr, r) args => ⨆ (xm : ℕ) (vl : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ),
    ⌜args = [xm, vl, L.length, r, mA, mB, mV] ∧ (∀ x ∈ L, x < n) ∧ 1 < 2 ^ w⌝ *
    Assn.list xm (wsMarks n X₀) * Assn.list vl (L ++ vr) *
      Assn.list mA (List.replicate L.length 0) * Assn.list mB (List.replicate L.length 0) *
      Assn.list mV (List.replicate L.length 0)
  post := fun (n, X₀, L, vr, r) args _ => ⨆ (xm : ℕ) (vl : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ),
    ⌜args = [xm, vl, L.length, r, mA, mB, mV]⌝ *
    Assn.list xm (wsMarks n X₀) * Assn.list vl (L ++ vr) *
      Assn.list mA (wsMarks L.length (alXH L X₀)) *
      Assn.list mB (wsMarks L.length (alZH L r)) *
      Assn.list mV (List.replicate L.length 1)

theorem alMarks_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some alMarks) :
    Meets w p f ((alMarksSpec w).withCost fun x _ => 40 * x.2.2.1.length + 20) := by
  sep_enter ⟨n, X₀, L, vr, r⟩ with hLn hw
  sep_apply (show Assn.list mA (List.replicate L.length 0) =
    Assn.list mA (alFill L.length (alFA L X₀) 0) by rw [alFill_zero])
  sep_apply (show Assn.list mB (List.replicate L.length 0) = Assn.list mB (alFill L.length (alFB r) 0) by
    rw [alFill_zero])
  sep_apply (show Assn.list mV (List.replicate L.length 0) = Assn.list mV (alFill L.length alFV 0) by
    rw [alFill_zero])
  sep_for fun i => ⟨[xm, vl, L.length, r, mA, mB, mV, i], i ≤ L.length,
    30 * (L.length - i) + 5,
    [Assn.list xm (wsMarks n X₀), Assn.list vl (L ++ vr), Assn.list mA (alFill L.length (alFA L X₀) i),
      Assn.list mB (alFill L.length (alFB r) i), Assn.list mV (alFill L.length alFV i)]⟩
  · have hi : i < L.length := hhi
    have hget : (L ++ vr)[i]'(by simp; wr_omega) = L.getD i 0 := by
      rw [List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
    have hxn : L.getD i 0 < n := hLn _ (alGetD_mem hi)
    have hxm : (wsMarks n X₀)[L.getD i 0]'(by simp [wsMarks]; exact hxn) = (alFA L X₀) i := by
      rw [getElem_wsMarks]; rfl
    have hxm' : (L ++ vr)[i]'(by simp; wr_omega) < (wsMarks n X₀).length := by
      rw [hget]; simp [wsMarks]; exact hxn
    have hlA : i < (alFill L.length (alFA L X₀) i).length := by simp; wr_omega
    have hlB : i < (alFill L.length (alFB r) i).length := by simp; wr_omega
    have hlV : i < (alFill L.length alFV i).length := by simp; wr_omega
    sep_step
    simp only [hget, hxm, alFill_set (alFA L X₀)]
    sep_step
    · have h1 : (alFB r) i = 0 := by simp only [alFB]; simp; wr_omega
      rw [alFill_skip h1]
      sep_step
      sep_step
      rw [alFill_set' (c := 1) alFV rfl]
    · have h1 : (alFB r) i = 1 := by simp only [alFB]; simp; wr_omega
      sep_step
      rw [alFill_set' (alFB r) h1]
      sep_step
      rw [alFill_set' (c := 1) alFV rfl]
  · rw [alFill_full, alFill_full, alFill_full]
    sep_apply (show Assn.list mA (List.map (alFA L X₀) (List.range L.length)) =
      Assn.list mA (wsMarks L.length (alXH L X₀)) by rw [wsMarks_alXH])
    sep_apply (show Assn.list mB (List.map (alFB r) (List.range L.length)) =
      Assn.list mB (wsMarks L.length (alZH L r)) by rw [wsMarks_alZH])
    sep_apply (show Assn.list mV (List.map alFV (List.range L.length)) =
      Assn.list mV (List.replicate L.length 1) by
        exact congrArg _ (List.ext_getElem (by simp) fun i h1 h2 => by simp [alFV]))
    sep_run

/-! ## Reading the answer of the flow -/

lemma alAns_length (S As : List ℕ) :
    (1 :: encList S ++ encList As).length = S.length + As.length + 3 := by
  simp [encList]; wr_omega

lemma alAns_get_S {S As : List ℕ} {i : ℕ} (hi : i < S.length) :
    (1 :: encList S ++ encList As)[i + 2]'(by rw [alAns_length]; wr_omega) = S[i] := by
  rw [List.getElem_eq_iff, show i + 2 = i + 1 + 1 by wr_omega]
  simp only [encList, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

lemma alAns_get_len {S As : List ℕ} :
    (1 :: encList S ++ encList As)[S.length + 2]'(by rw [alAns_length]; wr_omega) = As.length := by
  rw [List.getElem_eq_iff, show S.length + 2 = S.length + 1 + 1 by wr_omega]
  simp only [encList, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

lemma alAns_get_A {S As : List ℕ} {j : ℕ} (hj : j < As.length) :
    (1 :: encList S ++ encList As)[S.length + j + 3]'(by rw [alAns_length]; wr_omega) = As[j] := by
  rw [List.getElem_eq_iff, show S.length + j + 3 = S.length + j + 1 + 1 + 1 by wr_omega]
  simp only [encList, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by wr_omega), show S.length + j + 1 - S.length = j + 1 by wr_omega,
    List.getElem?_cons_succ, List.getElem?_eq_getElem hj]

/-- Read the answer `1 :: encList S ++ encList A_side` of the flow at `fo`: write `|S|` and the
vertices `L[i]` for `i ∈ S` at `so`, and the vertices `L[i]` for `i ∈ A_side` at `xo`. Returns
`|A_side|`. -/
wram_def alOut (vl, fo, xo, so) {
  sl := mem[fo + 1]
  mem[so] := sl
  for i in 0 .. sl {
    mem[so + 1 + i] := mem[vl + mem[fo + 2 + i]]
  }
  al := mem[fo + 2 + sl]
  for j in 0 .. al {
    mem[xo + j] := mem[vl + mem[fo + 3 + sl + j]]
  }
  return al
}

/-- `alOut` on the numbering list `L` and the answer `(S, A_side)`. -/
def alOutSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (L, vr, S, As, xb, sb) args => ⨆ (vl : ℕ) (fo : ℕ) (xo : ℕ) (so : ℕ),
    ⌜args = [vl, fo, xo, so] ∧ (∀ i ∈ S, i < L.length) ∧ (∀ i ∈ As, i < L.length) ∧
      S.length + 1 ≤ sb.length ∧ As.length ≤ xb.length ∧ 3 < 2 ^ w⌝ *
    Assn.list vl (L ++ vr) * Assn.list fo (1 :: encList S ++ encList As) * Assn.list xo xb *
      Assn.list so sb
  post := fun (L, vr, S, As, xb, sb) args v => ⨆ (vl : ℕ) (fo : ℕ) (xo : ℕ) (so : ℕ),
    ⌜args = [vl, fo, xo, so] ∧ v = As.length⌝ *
    Assn.list vl (L ++ vr) * Assn.list fo (1 :: encList S ++ encList As) *
      Assn.list xo ((As.map fun i => L.getD i 0) ++ xb.drop As.length) *
      Assn.list so ((S.length :: S.map fun i => L.getD i 0) ++ sb.drop (S.length + 1))

theorem alOut_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some alOut) :
    Meets w p f ((alOutSpec w).withCost fun x _ =>
      30 * x.2.2.1.length + 30 * x.2.2.2.1.length + 45) := by
  sep_enter ⟨L, vr, S, As, xb, sb⟩ with hS hA hsb hxb hw
  wr_set g : ℕ → ℕ := fun i => L.getD i 0 with hg
  have hout1 : (1 :: encList S ++ encList As)[1]'(by simp [encList]) = S.length := by
    simp [encList]
  have hl1 : 1 < (1 :: encList S ++ encList As).length := by rw [alAns_length]; wr_omega
  have hlS : S.length + 2 < (1 :: encList S ++ encList As).length := by rw [alAns_length]; wr_omega
  sep_step
  rw [hout1] at hsl
  subst hsl
  sep_step
  rw [alSet_head (by wr_omega), List.map_id]
  sep_for fun i => ⟨[vl, fo, xo, so, S.length, i, 0, 0], i ≤ S.length, 15 * (S.length - i) +
      (30 * As.length + 25),
    [Assn.list vl (L ++ vr), Assn.list fo (1 :: encList S ++ encList As), Assn.list xo xb,
      Assn.list so ((S.length :: (S.take i).map g) ++ sb.drop (i + 1))]⟩
  · have hi : i < S.length := hhi
    have hSi : S[i] < L.length := hS _ (List.getElem_mem hi)
    have hfo := alAns_get_S (As := As) hi
    have hli : i + 2 < (1 :: encList S ++ encList As).length := by rw [alAns_length]; wr_omega
    have hvl : (L ++ vr)[S[i]]'(by simp; wr_omega) = g S[i] := by
      rw [List.getElem_append_left hSi]; exact (List.getD_eq_getElem _ _ hSi).symm
    have htk : (S.take (i + 1)).map g = (S.take i).map g ++ [g S[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
        List.map_singleton]
    have hlen : (S.length :: (S.take i).map g).length = i + 1 := by simp; wr_omega
    have hvl' : (1 :: encList S ++ encList As)[i + 2]'(by rw [alAns_length]; wr_omega) <
        (L ++ vr).length := by rw [hfo]; simp; wr_omega
    sep_step
    simp only [hfo, hvl]
    have := alPad_set (L := S.length :: (S.take i).map g) (vb := sb) (by rw [hlen]; wr_omega) (g S[i])
    rw [hlen] at this
    rw [this, htk, List.cons_append]
  · sep_step
    have hal0 := alAns_get_len (S := S) (As := As)
    rw [hal0] at hal
    subst hal
    sep_apply (show Assn.list xo xb = Assn.list xo ((As.take 0).map g ++ xb.drop 0) by simp)
    sep_for fun j => ⟨[vl, fo, xo, so, S.length, S.length, As.length, j], j ≤ As.length,
        15 * (As.length - j) + 5,
      [Assn.list vl (L ++ vr), Assn.list fo (1 :: encList S ++ encList As),
        Assn.list xo ((As.take j).map g ++ xb.drop j),
        Assn.list so ((S.length :: S.map g) ++ sb.drop (S.length + 1))]⟩
    · have hj : j < As.length := hhi
      have hAj : As[j] < L.length := hA _ (List.getElem_mem hj)
      have hfo := alAns_get_A (S := S) hj
      have hlj : S.length + j + 3 < (1 :: encList S ++ encList As).length := by
        rw [alAns_length]; wr_omega
      have hvl : (L ++ vr)[As[j]]'(by simp; wr_omega) = g As[j] := by
        rw [List.getElem_append_left hAj]; exact (List.getD_eq_getElem _ _ hAj).symm
      have htk : (As.take (j + 1)).map g = (As.take j).map g ++ [g As[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
          List.map_singleton]
      have hlen : ((As.take j).map g).length = j := by simp; wr_omega
      have hvl' : (1 :: encList S ++ encList As)[S.length + j + 3]'(by rw [alAns_length]; wr_omega) <
          (L ++ vr).length := by rw [hfo]; simp; wr_omega
      sep_step
      simp only [hfo, hvl]
      have := alPad_set (L := (As.take j).map g) (vb := xb) (by rw [hlen]; wr_omega) (g As[j])
      rw [hlen] at this
      rw [this, htk]
    · rw [List.take_length]
      sep_run

/-! ## Clearing the numbers -/

/-- Clear the numbers of the vertices listed at `vl`. -/
wram_def alClear (nm, vl, nn) {
  for i in 0 .. nn {
    mem[nm + mem[vl + i]] := 0
  }
  return 0
}

/-- `alClear` on the numbering list `L`: the array of numbers is zero again. -/
def alClearSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, L, vr) args => ⨆ (nm : ℕ) (vl : ℕ),
    ⌜args = [nm, vl, L.length] ∧ L.Nodup ∧ (∀ x ∈ L, x < n) ∧ 1 < 2 ^ w⌝ *
    Assn.list nm (alIdx n L 0) * Assn.list vl (L ++ vr)
  post := fun (n, L, vr) args _ => ⨆ (nm : ℕ) (vl : ℕ),
    ⌜args = [nm, vl, L.length]⌝ * Assn.list nm (wsMarks n ∅) * Assn.list vl (L ++ vr)

theorem alClear_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some alClear) :
    Meets w p f ((alClearSpec w).withCost fun x _ => 20 * x.2.1.length + 15) := by
  sep_enter ⟨n, L, vr⟩ with hL hLn hw
  sep_for fun i => ⟨[nm, vl, L.length, i], i ≤ L.length, 10 * (L.length - i) + 3,
    [Assn.list nm (alIdx n L i), Assn.list vl (L ++ vr)]⟩
  · have hi : i < L.length := hhi
    have hget : (L ++ vr)[i]'(by simp; wr_omega) = L[i] := List.getElem_append_left hi
    have hx : (L ++ vr)[i]'(by simp; wr_omega) < (alIdx n L i).length := by
      rw [hget, length_alIdx]; exact hLn _ (List.getElem_mem hi)
    sep_step
    rw [hget, alIdx_set_clear hL hi]
  · rw [alIdx_length_eq]
    sep_run

end MinorDecomp
