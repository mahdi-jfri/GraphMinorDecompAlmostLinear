module

public import MinorDecomp.Lean.LocalChipInc
import MinorDecomp.Wram.FastArithHook

/-!
# The guesses of Korhonen's Lemma 7.4

The program guesses `X = bd(A) \ bd(B₂)` and also `Z = bd(B₁) ∩ bd(A)`, with
`X ⊆ Z ⊆ bd(A)`.
A guess is a list `D` of digits in `{0, 1, 2}`, one for each vertex of the list `bdl` of
`bd(A)`: the vertices with digit `2` form `X`, and those with digit at least `1` form `Z`. The
program `kwSel` writes the list `kwSelL bdl D t` of the vertices whose digit is at least `t`.

Every pair `X ⊆ Z ⊆ bd(A)` comes from a guess (`kwSel_guess`). So the loop over all `3^{λ(A)}`
lists of digits tries every pair.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The entries `B[i]` with `i < n` and digit `D[i] ≥ t`. -/
@[expose] def kwSelN (B D : List ℕ) (t n : ℕ) : List ℕ :=
  ((List.range n).filter fun i => decide (t ≤ D.getD i 0)).map fun i => B.getD i 0

/-- The entries of `B` whose digit in `D` is at least `t`. -/
@[expose] def kwSelL (B D : List ℕ) (t : ℕ) : List ℕ := kwSelN B D t D.length

private lemma kwSelN_succ (B D : List ℕ) (t i : ℕ) :
    kwSelN B D t (i + 1) =
      kwSelN B D t i ++ if t ≤ D.getD i 0 then [B.getD i 0] else [] := by
  unfold kwSelN
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : t ≤ D.getD i 0
  · simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, h, ↓reduceIte,
      List.map_cons, List.map_nil]
  · simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, h, ↓reduceIte,
      List.map_nil]

lemma length_kwSelN_le (B D : List ℕ) (t n : ℕ) : (kwSelN B D t n).length ≤ n := by
  unfold kwSelN
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma mem_kwSelN {B D : List ℕ} {t n v : ℕ} :
    v ∈ kwSelN B D t n ↔ ∃ i < n, t ≤ D.getD i 0 ∧ B.getD i 0 = v := by
  simp only [kwSelN, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, and_assoc]

lemma kwSelN_nodup {B D : List ℕ} {t n : ℕ} (hB : B.Nodup) (hn : n ≤ B.length) :
    (kwSelN B D t n).Nodup := by
  unfold kwSelN
  refine List.Nodup.map_on (fun i hi j hj hij => ?_) (List.nodup_range.filter _)
  simp only [List.mem_filter, List.mem_range] at hi hj
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hij
  exact (List.Nodup.getElem_inj_iff hB).mp hij

/-- **Every pair `X ⊆ Z ⊆ bd(A)` is a guess.** -/
lemma kwSel_guess {bdl : List ℕ} {X Z : Finset ℕ} (hXZ : X ⊆ Z)
    (hZ : Z ⊆ bdl.toFinset) :
    ∃ D : List ℕ, D.length = bdl.length ∧ (∀ x ∈ D, x < 3) ∧
      (kwSelL bdl D 2).toFinset = X ∧ (kwSelL bdl D 1).toFinset = Z := by
  refine ⟨bdl.map fun v => if v ∈ X then 2 else if v ∈ Z then 1 else 0, by simp, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    split_ifs <;> wr_omega
  · ext v
    rw [List.mem_toFinset, kwSelL, mem_kwSelN, List.length_map]
    constructor
    · rintro ⟨i, hi, hd, rfl⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at hd
      rw [List.getD_eq_getElem _ _ hi]
      by_contra hc
      simp only [hc, ↓reduceIte] at hd
      split_ifs at hd <;> wr_omega
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hZ (hXZ hv)))
      refine ⟨i, hi, ?_, List.getD_eq_getElem _ _ hi⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      simp only [hv, ↓reduceIte]; wr_omega
  · ext v
    rw [List.mem_toFinset, kwSelL, mem_kwSelN, List.length_map]
    constructor
    · rintro ⟨i, hi, hd, rfl⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at hd
      rw [List.getD_eq_getElem _ _ hi]
      by_cases hx : bdl[i] ∈ X
      · exact hXZ hx
      · by_contra hc
        simp only [hx, hc, ↓reduceIte] at hd
        wr_omega
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hZ hv))
      refine ⟨i, hi, ?_, List.getD_eq_getElem _ _ hi⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      split_ifs <;> wr_omega

/-- Writing one more entry after the list `L`. -/
private lemma kw_set_end {L O : List ℕ} (h : L.length < O.length) (x : ℕ) :
    (L ++ O.drop L.length).set L.length x = (L ++ [x]) ++ O.drop (L.length + 1) := by
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self, List.drop_eq_getElem_cons h,
    List.set_cons_zero, List.append_assoc, List.singleton_append]

wram_def kwSel (bP, dP, n, oP, t) {
  c := 0
  for i in 0 .. n {
    d := mem[dP + i]
    if t < d + 1 {
      b := mem[bP + i]
      mem[oP + c] := b
      c := c + 1
    }
  }
  return c
}

/-- `kwSel` writes the entries of `B` whose digit in `D` is at least `t`. -/
@[expose] def kwSelSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (B, D, O, t) args => ⨆ (bP : ℕ) (dP : ℕ) (oP : ℕ),
    ⌜args = [bP, dP, D.length, oP, t] ∧ D.length ≤ B.length ∧ D.length ≤ O.length ∧
      (∀ x ∈ D, x < 3) ∧ D.length + 4 < 2 ^ w⌝ *
    Assn.list bP B * Assn.list dP D * Assn.list oP O
  post := fun (B, D, O, t) args r => ⨆ (bP : ℕ) (dP : ℕ) (oP : ℕ),
    ⌜args = [bP, dP, D.length, oP, t] ∧ r = (kwSelL B D t).length⌝ *
    Assn.list bP B * Assn.list dP D *
    Assn.list oP (kwSelL B D t ++ O.drop (kwSelL B D t).length)

theorem kwSel_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some kwSel) :
    Meets w p f ((kwSelSpec w).withCost fun x _ => 40 * x.2.1.length + 20) := by
  sep_enter ⟨B, D, O, t⟩ with hDB hDO hD hw
  sep_step
  sep_for (fun i (st : ℕ × ℕ) => ⟨[bP, dP, D.length, oP, t, (kwSelN B D t i).length, i, st.1,
      st.2],
      i ≤ D.length, 30 * (D.length - i) + 5,
      [Assn.list bP B, Assn.list dP D,
        Assn.list oP (kwSelN B D t i ++ O.drop (kwSelN B D t i).length)]⟩) with ⟨d₀, b₀⟩
  · have hc := length_kwSelN_le B D t i
    have hdi : D[i] < 3 := hD _ (List.getElem_mem (by wr_omega))
    have hgd : D.getD i 0 = D[i] := List.getD_eq_getElem _ _ (by wr_omega)
    have hgb : B.getD i 0 = B[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    sep_step
    sep_step
    · have ht : t ≤ D.getD i 0 := by rw [hgd]; wr_omega
      have hlen1 : (kwSelN B D t (i + 1)).length = (kwSelN B D t i).length + 1 := by
        rw [kwSelN_succ]; simp only [ht, ↓reduceIte, List.length_append, List.length_singleton]
      sep_step
      have hset := kw_set_end (L := kwSelN B D t i) (O := O) (by wr_omega) (B.getD i 0)
      rw [hgb] at hset
      sep_step
      rw [hset]
      sep_step
      rw [kwSelN_succ]
      simp only [ht, ↓reduceIte]
      rw [hgb]
      all_goals simp
    · have ht : ¬ t ≤ D.getD i 0 := by rw [hgd]; wr_omega
      have hlen1 : (kwSelN B D t (i + 1)).length = (kwSelN B D t i).length := by
        rw [kwSelN_succ]; simp only [ht, ↓reduceIte, List.append_nil]
      sep_step
      rw [kwSelN_succ]
      simp only [ht, ↓reduceIte, List.append_nil]
  · sep_run

end MinorDecomp
