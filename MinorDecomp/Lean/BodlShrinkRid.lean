module

public import MinorDecomp.Lean.BodlShrinkBag
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.11: numbering the necessary nodes

`shRid` walks over the nodes in the order `ord` of the rooted tree. For each node `t` it decides
whether `t` is necessary (with `shNecRow`, by `shNec_iff_hit`), marks this in the array `nf`, and
gives `t` a number `R[t]`: the next free number when `t` is necessary, and the number of its
parent otherwise. The parent comes earlier in `ord`, so its number is already known.

The run of the loop is the fold `shRidRun`. `shRidRun_ok` shows that its numbers are the ones
`ShrinkOk` asks for: a necessary node gets its place in the list of necessary nodes, and an
unnecessary node gets the number of its parent.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## The fold -/

/-- One step of the numbering: node `t` gets the next number `st.1` when `P t`, and the number of
its parent otherwise. -/
def shRidStep (P : ℕ → Bool) (par : List ℕ) (st : ℕ × List ℕ) (t : ℕ) : ℕ × List ℕ :=
  if P t then (st.1 + 1, st.2.set t st.1) else (st.1, st.2.set t (st.2.getD (par.getD t 0) 0))

/-- The numbering after the first `i` nodes of `ord`. -/
def shRidRun (P : ℕ → Bool) (par ord : List ℕ) (K i : ℕ) : ℕ × List ℕ :=
  (ord.take i).foldl (shRidStep P par) (0, List.replicate K 0)

/-- The marks after the first `i` nodes of `ord`: `1` at the nodes `t` among them with `P t`. -/
def shNfL (P : ℕ → Bool) (ord : List ℕ) (K i : ℕ) : List ℕ :=
  (List.range K).map fun t => if ord.idxOf t < i ∧ P t = true then 1 else 0

section Fold

variable (P : ℕ → Bool) (par : List ℕ)

lemma sh_foldl_length (l : List ℕ) (st : ℕ × List ℕ) :
    (l.foldl (shRidStep P par) st).2.length = st.2.length := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    unfold shRidStep
    split <;> simp

lemma sh_foldl_fst (l : List ℕ) (st : ℕ × List ℕ) :
    (l.foldl (shRidStep P par) st).1 = st.1 + (l.filter P).length := by
  induction l generalizing st with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.filter_cons]
    unfold shRidStep
    split <;> simp_all; wr_omega

lemma sh_foldl_getD_of_notMem (l : List ℕ) (st : ℕ × List ℕ) {t : ℕ} (ht : t ∉ l) :
    (l.foldl (shRidStep P par) st).2.getD t 0 = st.2.getD t 0 := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at ht
    rw [List.foldl_cons, ih _ ht.2]
    have hne : a ≠ t := Ne.symm ht.1
    unfold shRidStep
    split <;> simp [List.getD_eq_getElem?_getD, hne]

variable (ord : List ℕ) (K : ℕ)

lemma shRidRun_zero : shRidRun P par ord K 0 = (0, List.replicate K 0) := by
  simp [shRidRun]

lemma shRidRun_succ {i : ℕ} (hi : i < ord.length) :
    shRidRun P par ord K (i + 1) = shRidStep P par (shRidRun P par ord K i) (ord.getD i 0) := by
  rw [shRidRun, shRidRun, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hi]

lemma length_shRidRun (i : ℕ) : (shRidRun P par ord K i).2.length = K := by
  rw [shRidRun, sh_foldl_length]; simp

lemma shRidRun_fst (i : ℕ) : (shRidRun P par ord K i).1 = ((ord.take i).filter P).length := by
  rw [shRidRun, sh_foldl_fst]; simp

lemma shRidRun_fst_le (i : ℕ) : (shRidRun P par ord K i).1 ≤ i := by
  rw [shRidRun_fst]
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

lemma shRidRun_succ_fst_pos {i : ℕ} (hi : i < ord.length) (hP : P (ord.getD i 0) = true) :
    (shRidRun P par ord K (i + 1)).1 = (shRidRun P par ord K i).1 + 1 := by
  rw [shRidRun_succ _ _ _ _ hi, shRidStep, hP]; rfl

lemma shRidRun_succ_snd_pos {i : ℕ} (hi : i < ord.length) (hP : P (ord.getD i 0) = true) :
    (shRidRun P par ord K (i + 1)).2 =
      (shRidRun P par ord K i).2.set (ord.getD i 0) (shRidRun P par ord K i).1 := by
  rw [shRidRun_succ _ _ _ _ hi, shRidStep, hP]; rfl

lemma shRidRun_succ_fst_neg {i : ℕ} (hi : i < ord.length) (hP : P (ord.getD i 0) = false) :
    (shRidRun P par ord K (i + 1)).1 = (shRidRun P par ord K i).1 := by
  rw [shRidRun_succ _ _ _ _ hi, shRidStep, hP]; rfl

lemma shRidRun_succ_snd_neg {i : ℕ} (hi : i < ord.length) (hP : P (ord.getD i 0) = false) :
    (shRidRun P par ord K (i + 1)).2 = (shRidRun P par ord K i).2.set (ord.getD i 0)
      ((shRidRun P par ord K i).2.getD (par.getD (ord.getD i 0) 0) 0) := by
  rw [shRidRun_succ _ _ _ _ hi, shRidStep, hP]; rfl

lemma sh_getElem_notMem_drop {ord : List ℕ} (hnd : ord.Nodup) {j : ℕ} (hj : j < ord.length) :
    ord[j] ∉ ord.drop (j + 1) := by
  intro hm
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hm
  rw [List.getElem_drop] at he
  have := (hnd.getElem_inj_iff).mp he
  wr_omega

lemma sh_getElem_notMem_take {ord : List ℕ} (hnd : ord.Nodup) {j : ℕ} (hj : j < ord.length) :
    ord[j] ∉ ord.take j := by
  intro hm
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hm
  rw [List.getElem_take] at he
  have := (hnd.getElem_inj_iff).mp he
  simp at hm
  wr_omega

/-- Later steps do not change the number of an earlier node. -/
lemma shRidRun_getD_of_lt {ord : List ℕ} (hnd : ord.Nodup) {j i : ℕ} (hj : j < i)
    (hi : i ≤ ord.length) :
    (shRidRun P par ord K i).2.getD (ord.getD j 0) 0 =
      (shRidRun P par ord K (j + 1)).2.getD (ord.getD j 0) 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, i = (j + 1) + d := ⟨i - (j + 1), by wr_omega⟩
  have hjl : j < ord.length := by wr_omega
  rw [shRidRun, List.take_add, List.foldl_append, List.getD_eq_getElem _ _ hjl]
  refine sh_foldl_getD_of_notMem P par _ _ fun hm => ?_
  exact sh_getElem_notMem_drop hnd hjl (List.mem_of_mem_take hm)

lemma shRidRun_getD_self {j : ℕ} (hj : j < ord.length) (hK : ord.getD j 0 < K) :
    (shRidRun P par ord K (j + 1)).2.getD (ord.getD j 0) 0 =
      if P (ord.getD j 0) then (shRidRun P par ord K j).1
      else (shRidRun P par ord K j).2.getD (par.getD (ord.getD j 0) 0) 0 := by
  have hl := length_shRidRun P par ord K j
  rw [shRidRun_succ _ _ _ _ hj, shRidStep]
  generalize ord.getD j 0 = t at hK ⊢
  split <;> simp [List.getD_eq_getElem?_getD, hl, hK]

lemma shNfL_zero : shNfL P ord K 0 = List.replicate K 0 := by
  apply List.ext_getElem (by simp [shNfL])
  intro x h1 h2
  simp [shNfL]

lemma length_shNfL (i : ℕ) : (shNfL P ord K i).length = K := by simp [shNfL]

lemma shNfL_succ {ord : List ℕ} (hnd : ord.Nodup) {i : ℕ} (hi : i < ord.length) :
    (shNfL P ord K i).set (ord.getD i 0) (if P (ord.getD i 0) then 1 else 0) =
      shNfL P ord K (i + 1) := by
  apply List.ext_getElem (by simp [shNfL])
  intro x h1 h2
  rw [List.getElem_set]
  have hti : ord.idxOf (ord.getD i 0) = i := by
    rw [List.getD_eq_getElem _ _ hi]; exact hnd.idxOf_getElem i hi
  by_cases hx : ord.getD i 0 = x
  · subst hx
    simp only [ite_true, shNfL, List.getElem_map, List.getElem_range, hti]
    simp
  · have hxi : ord.idxOf x ≠ i := by
      intro he
      apply hx
      rw [← he]
      have : ord.idxOf x < ord.length := by wr_omega
      rw [List.getD_eq_getElem _ _ this, List.getElem_idxOf]
    simp only [hx, ite_false, shNfL, List.getElem_map, List.getElem_range]
    have : ord.idxOf x < i + 1 ↔ ord.idxOf x < i := by wr_omega
    simp only [this]

lemma shNfL_getD {ord : List ℕ} {i t : ℕ} (ht : t < K) (hti : ord.idxOf t < i) :
    (shNfL P ord K i).getD t 0 = if P t then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [length_shNfL]; exact ht)]
  simp [shNfL, hti]

end Fold

/-! ## The numbers are the right ones -/

lemma sh_idxOf_filter_eq {ord : List ℕ} {P : ℕ → Bool} (hnd : ord.Nodup) {j : ℕ}
    (hj : j < ord.length) (hP : P ord[j] = true) :
    (ord.filter P).idxOf ord[j] = ((ord.take j).filter P).length := by
  obtain ⟨t, ht⟩ : ∃ t, ord[j] = t := ⟨_, rfl⟩
  rw [ht] at hP ⊢
  have hsplit : ord = ord.take j ++ t :: ord.drop (j + 1) := by
    rw [← ht]
    conv_lhs => rw [← List.take_append_drop j ord, List.drop_eq_getElem_cons hj]
  have hnt : t ∉ ord.take j := ht ▸ sh_getElem_notMem_take hnd hj
  conv_lhs => rw [hsplit]
  rw [List.filter_append, List.filter_cons_of_pos hP,
    List.idxOf_append_of_notMem (fun hm => hnt (List.mem_filter.mp hm).1), List.idxOf_cons_self]
  simp

/-- **The numbers of `shRidRun`.** If `P` tells the necessary nodes apart, then the numbers of the
full run are those `ShrinkOk` asks for. -/
lemma shRidRun_ok {D : TreeDecomp} {ord par : List ℕ} {P : ℕ → Bool}
    (hR : RootedOrder D ord par) (hP : ∀ t ∈ ord, P t = decide (shNec D par t)) :
    (∀ t ∈ shNodes D ord par, (shRidRun P par ord D.k D.k).2.getD t 0 =
      (shNodes D ord par).idxOf t) ∧
    (∀ t < D.k, ¬ shNec D par t → (shRidRun P par ord D.k D.k).2.getD t 0 =
      (shRidRun P par ord D.k D.k).2.getD (par.getD t 0) 0) := by
  have hnd := hR.ord_nodup
  have hlen := hR.ord_len
  have hN : shNodes D ord par = ord.filter P := by
    unfold shNodes
    exact List.filter_congr fun t ht => (hP t ht).symm
  -- every node `t` is `ord[j]` for `j = idxOf t`
  have hrep : ∀ t < D.k, ord.getD (ord.idxOf t) 0 = t := fun t ht => hR.getD_idxOf ⟨t, ht⟩
  constructor
  · intro t htN
    have htk := shNodes_lt hR htN
    have hPt : P t = true := by
      rw [hN] at htN; exact (List.mem_filter.mp htN).2
    wr_set j := ord.idxOf t with hj
    have hjl : j < ord.length := by rw [hlen]; exact hR.idxOf_lt ⟨t, htk⟩
    have hjt := hrep t htk
    rw [← hj] at hjt
    rw [← hjt, shRidRun_getD_of_lt P par D.k hnd (Nat.lt_succ_self j |>.trans_le
        (by wr_omega : j + 1 ≤ D.k)) (by wr_omega)]
    · rw [shRidRun_getD_self P par ord D.k hjl (by rw [hjt]; exact htk), hjt, ite_eq_left hPt,
        shRidRun_fst, hN]
      have hge : ord.getD j 0 = ord[j] := List.getD_eq_getElem _ _ hjl
      rw [hge] at hjt
      rw [← hjt, sh_idxOf_filter_eq hnd hjl (by rw [hjt]; exact hPt)]
  · intro t htk hnec
    have ht0 : t ≠ 0 := fun h0 => hnec (Or.inl h0)
    have hPt : P t = false := by
      rw [hP t (hR.mem_ord ⟨t, htk⟩)]; exact decide_eq_false hnec
    wr_set j := ord.idxOf t with hj
    have hjl : j < ord.length := by rw [hlen]; exact hR.idxOf_lt ⟨t, htk⟩
    have hjt := hrep t htk
    rw [← hj] at hjt
    -- the parent `p` comes earlier in `ord`
    wr_set p := (hR.parFin ⟨t, htk⟩).1 with hp
    have hpj : ord.idxOf p < j := hR.idxOf_par_lt (u := ⟨t, htk⟩) ht0
    have hpt := hrep p (hR.parFin ⟨t, htk⟩).2
    have hpar : par.getD t 0 = p := rfl
    rw [← hjt, shRidRun_getD_of_lt P par D.k hnd (show j < D.k by wr_omega) (by wr_omega),
      shRidRun_getD_self P par ord D.k hjl (by rw [hjt]; exact htk), hjt, hPt]
    simp only [Bool.false_eq_true, ite_false]
    rw [hpar, ← hpt, shRidRun_getD_of_lt P par D.k hnd hpj (by wr_omega),
      shRidRun_getD_of_lt P par D.k hnd (show ord.idxOf p < D.k by wr_omega) (by wr_omega)]

/-! ## The program -/

/-- Number the nodes, in the order `ord`. Node `ord[0]` is the root; it is necessary and gets
number `0`. Returns the number of necessary nodes. -/
wram_def shRid (row : ℕ) (ordP, parP, bo, bb, topP, K, nf, R) {
  t := mem[ordP]
  mem[nf + t] := 1
  t := 0
  c := 1
  for i in 1 .. K {
    t := mem[ordP + i]
    f := row(bo, bb, topP, t, i)
    mem[nf + t] := f
    if f == 1 {
      mem[R + t] := c
      c := c + 1
    } else {
      mem[R + t] := mem[R + mem[parP + t]]
    }
    t := 0
    f := 0
  }
  return c
}

/-- The test of `shRid`: node `t` is first in `ord`, or some vertex of its bag has its first place
at the place of `t`. -/
def shQ (ord : List ℕ) (B : ℕ → List ℕ) (T : List ℕ) (t : ℕ) : Bool :=
  ord.idxOf t == 0 || shHit (B t) T (ord.idxOf t)

/-- Input of `shRid`: `K` nodes in the order `ord` with parents `par`, the bags `B` and the first
places `T`. -/
structure ShRidIn where
  K : ℕ
  ord : List ℕ
  par : List ℕ
  B : ℕ → List ℕ
  T : List ℕ

/-- The spec of `shRid`. -/
def shRidSpec (w : ℕ) : Spec ShRidIn where
  pre := fun x args => ⨆ (ordP : ℕ) (parP : ℕ) (bo : ℕ) (bb : ℕ) (topP : ℕ) (nf : ℕ) (R : ℕ),
    ⌜args = [ordP, parP, bo, bb, topP, x.K, nf, R] ∧ 0 < x.K ∧ x.ord.length = x.K ∧
      x.ord.Nodup ∧ (∀ t ∈ x.ord, t < x.K) ∧ x.par.length = x.K ∧ (∀ t ∈ x.par, t < x.K) ∧
      (∀ t < x.K, ∀ v ∈ x.B t, v < x.T.length) ∧ x.K < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ordP x.ord * Assn.list parP x.par * Assn.adj bo bb x.K x.B * Assn.list topP x.T *
    Assn.list nf (List.replicate x.K 0) * Assn.list R (List.replicate x.K 0)
  post := fun x args r => ⨆ (ordP : ℕ) (parP : ℕ) (bo : ℕ) (bb : ℕ) (topP : ℕ) (nf : ℕ) (R : ℕ),
    ⌜args = [ordP, parP, bo, bb, topP, x.K, nf, R] ∧
      r = (shRidRun (shQ x.ord x.B x.T) x.par x.ord x.K x.K).1⌝ *
    Assn.list ordP x.ord * Assn.list parP x.par * Assn.adj bo bb x.K x.B * Assn.list topP x.T *
    Assn.list nf (shNfL (shQ x.ord x.B x.T) x.ord x.K x.K) *
    Assn.list R (shRidRun (shQ x.ord x.B x.T) x.par x.ord x.K x.K).2

/-- The cost of `shRid`. -/
def shRidCost (x : ShRidIn) : ℕ := 35 * (x.ord.map fun t => (x.B t).length).sum + 110 * x.K + 30

lemma shQ_getD {ord : List ℕ} (B : ℕ → List ℕ) (T : List ℕ) (hnd : ord.Nodup) {i : ℕ}
    (hi : i < ord.length) (h0 : i ≠ 0) :
    shQ ord B T (ord.getD i 0) = shHit (B (ord.getD i 0)) T i := by
  have hti : ord.idxOf (ord.getD i 0) = i := by
    rw [List.getD_eq_getElem _ _ hi]; exact hnd.idxOf_getElem i hi
  unfold shQ
  rw [hti]
  simp [h0]

lemma shQ_getD_zero {ord : List ℕ} (B : ℕ → List ℕ) (T : List ℕ) (h : 0 < ord.length) :
    shQ ord B T (ord.getD 0 0) = true := by
  obtain ⟨a, l, rfl⟩ : ∃ a l, ord = a :: l := List.exists_cons_of_length_pos h
  simp [shQ]

set_option maxHeartbeats 1000000 in
theorem shRid_meets {w : ℕ} {p : Program} {f row : ℕ} (hp : p.procs[f]? = some (shRid row))
    (hrow : Meets w p row ((shNecRowSpec w).withCost fun x _ =>
      35 * (x.2.1 x.2.2.2.1).length + 30)) :
    Meets w p f ((shRidSpec w).withCost fun x _ => shRidCost x) := by
  sep_enter x with hK0 hol hnd hoK hpl hpK hBT hKw hw1
  wr_set P := shQ x.ord x.B x.T with hPdef
  let rowSum : ℕ → ℕ := fun i => ((x.ord.take i).map fun t => (x.B t).length).sum
  wr_set S := (x.ord.map fun t => (x.B t).length).sum with hS
  have hsum_le : ∀ i, rowSum i ≤ S := fun i =>
    ((List.take_sublist i x.ord).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h0l : 0 < x.ord.length := by wr_omega
  have ho0 : x.ord[0]'h0l = x.ord.getD 0 0 := (List.getD_eq_getElem _ _ h0l).symm
  have ho0K : x.ord.getD 0 0 < x.K := hoK _ (by rw [← ho0]; exact List.getElem_mem h0l)
  have hP0 : P (x.ord.getD 0 0) = true := shQ_getD_zero _ _ h0l
  have h1 : (shRidRun P x.par x.ord x.K 1).1 = 1 := by
    rw [shRidRun_succ_fst_pos _ _ _ _ h0l hP0, shRidRun_zero]
  have hs1 := hsum_le 1
  have hsK := hsum_le x.K
  sep_step
  rw [ho0] at ht
  subst ht
  sep_step
  sep_step
  sep_step
  rw [show (List.replicate x.K 0).set (x.ord.getD 0 0) 1 = shNfL P x.ord x.K 1 by
    rw [← shNfL_succ P x.K hnd h0l, shNfL_zero, hP0]; rfl]
  sep_apply (show Assn.list R (List.replicate x.K 0) =
      Assn.list R (shRidRun P x.par x.ord x.K 1).2 by
    rw [shRidRun_succ_snd_pos _ _ _ _ h0l hP0, shRidRun_zero]
    simp)
  sep_for fun i => ⟨[ordP, parP, bo, bb, topP, x.K, nf, R, 0,
      (shRidRun P x.par x.ord x.K i).1, i, 0], 1 ≤ i,
    35 * (S - rowSum i) + 100 * (x.K - i) + 10,
    [Assn.list ordP x.ord, Assn.list parP x.par, Assn.adj bo bb x.K x.B, Assn.list topP x.T,
      Assn.list nf (shNfL P x.ord x.K i), Assn.list R (shRidRun P x.par x.ord x.K i).2]⟩
  · have hil : i < x.ord.length := by wr_omega
    have hoi : x.ord[i]'hil = x.ord.getD i 0 := (List.getD_eq_getElem _ _ hil).symm
    have hti : x.ord.getD i 0 < x.K := hoK _ (by rw [← hoi]; exact List.getElem_mem hil)
    have hsucc : rowSum (i + 1) = rowSum i + (x.B (x.ord.getD i 0)).length := by
      simp only [rowSum]
      rw [List.take_add_one, List.getElem?_eq_getElem hil, Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hoi]
    have hle := hsum_le (i + 1)
    have hQ := shQ_getD x.B x.T hnd hil (by wr_omega)
    rw [← hPdef] at hQ
    have hcl := shRidRun_fst_le P x.par x.ord x.K i
    have hRl := length_shRidRun P x.par x.ord x.K i
    have hNl := length_shNfL P x.ord x.K i
    have hpt : x.par.getD (x.ord.getD i 0) 0 < x.K := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hpK _ (List.getElem_mem _)
    sep_step
    rw [hoi] at ht
    subst ht
    sep_step from (⟨x.K, x.B, x.T, x.ord.getD i 0, i⟩ : ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ)
    all_goals try exact hBT _ hti
    rw [← hQ] at hf_1
    subst hf_1
    sep_step
    rw [shNfL_succ P x.K hnd hil]
    sep_step
    · have hPt : P (x.ord.getD i 0) = true := by
        by_contra hn; rw [ite_eq_right hn] at hcond; exact absurd hcond (by wr_omega)
      rw [shRidRun_succ_fst_pos P x.par x.ord x.K hil hPt,
        shRidRun_succ_snd_pos P x.par x.ord x.K hil hPt]
      sep_run
    · have hPt : P (x.ord.getD i 0) = false := by
        by_contra hn; rw [Bool.not_eq_false] at hn; rw [ite_eq_left hn] at hcond
        exact hcond rfl
      have e1 : x.par.getD (x.ord.getD i 0) 0 = x.par[x.ord.getD i 0]'(by wr_omega) :=
        List.getD_eq_getElem _ _ _
      have e2 : (shRidRun P x.par x.ord x.K i).2.getD (x.par[x.ord.getD i 0]'(by wr_omega)) 0 =
          (shRidRun P x.par x.ord x.K i).2[x.par[x.ord.getD i 0]'(by wr_omega)]'(by
            rw [hRl, ← e1]; exact hpt) :=
        List.getD_eq_getElem _ _ _
      rw [shRidRun_succ_fst_neg P x.par x.ord x.K hil hPt,
        shRidRun_succ_snd_neg P x.par x.ord x.K hil hPt, e1, e2]
      sep_run
  · sep_run
  all_goals first | wr_omega | (simp only [shRidCost]; wr_omega)

end MinorDecomp
