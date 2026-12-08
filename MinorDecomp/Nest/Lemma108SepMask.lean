module

public import MinorDecomp.Nest.Lemma108Contract
public import MinorDecomp.Nest.Lemma107BandWords
public import WordRAM.Std.Array
public import WordRAM.Std.ListFacts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The masks of the inner region (a step of `splitEntry`)

The separation step of Lemma 10.8 works in the inner region at a level of the
picture of Lemma 10.7. The words of the drawing hold the masks of the outstanding vertices and
edges and of the closed insides of both spheres at each level (`BandSphereData.parts`). The mask
of the region at level `i + 1` is the union of three of them.

* `l108Or3W`, `l108Or3`: the union of three masks that sit inside one list of words, and
  `l108PartsOr3`, the same for three parts of `encParts ls`.
* `Lemma107PlanarInput.regionV_mask`, `regionE_mask`: the region at level `i + 1` is the union of
  the masks of parts `2`, `13 + i`, `13 + L + i` (vertices) and `3`, `13 + 2L + i`, `13 + 3L + i`
  (edges) of the drawing, where `L = 3n + 2` is the number of levels.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The union of three masks -/

/-- The union of the three masks of length `n` at places `a`, `b`, `c` of `W`. -/
def l108Or3W (W : List ℕ) (a b c n : ℕ) : List ℕ :=
  List.ofFn fun v : Fin n =>
    if 0 < W.getD (a + v) 0 ∨ 0 < W.getD (b + v) 0 ∨ 0 < W.getD (c + v) 0 then 1 else 0

@[sep_len] theorem l108Or3W_length (W : List ℕ) (a b c n : ℕ) : (l108Or3W W a b c n).length = n := by
  simp [l108Or3W]

theorem l108Or3W_getElem (W : List ℕ) (a b c n : ℕ) {v : ℕ} (hv : v < (l108Or3W W a b c n).length) :
    (l108Or3W W a b c n)[v] =
      if 0 < W.getD (a + v) 0 ∨ 0 < W.getD (b + v) 0 ∨ 0 < W.getD (c + v) 0 then 1 else 0 := by
  simp [l108Or3W]

theorem l108_or3_val (x1 x2 x3 : ℕ) :
    (if 0 < (if 0 < x1 then 1 else 0) + (if 0 < x2 then 1 else 0) + (if 0 < x3 then 1 else 0)
      then 1 else 0) = if 0 < x1 ∨ 0 < x2 ∨ 0 < x3 then 1 else 0 := by
  split_ifs <;> wr_omega

/-- Write the union of the masks of length `n` at places `a`, `b`, `c` of the words at `wP`. -/
wram_def l108Or3 (wP, a, b, c, n, dst) {
  for v in 0 .. n {
    x1 := mem[wP + a + v]
    x2 := mem[wP + b + v]
    x3 := mem[wP + c + v]
    y1 := 0 < x1
    y2 := 0 < x2
    y3 := 0 < x3
    s := y1 + y2 + y3
    y := 0 < s
    mem[dst + v] := y
  }
  return 0
}

/-- `l108Or3` writes `l108Or3W W a b c n` in a free block of `n` words. -/
def l108Or3Spec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (W, a, b, c, n) args => ⨆ (wP : ℕ) (dst : ℕ),
    ⌜args = [wP, a, b, c, n, dst] ∧ 3 < 2 ^ w ∧ a + n ≤ W.length ∧ b + n ≤ W.length ∧
      c + n ≤ W.length ∧ wP + W.length < 2 ^ w ∧ dst + n < 2 ^ w⌝ *
    Assn.list wP W * Assn.free dst n
  post := fun (W, a, b, c, n) args v => ⨆ (wP : ℕ) (dst : ℕ),
    ⌜args = [wP, a, b, c, n, dst] ∧ v = 0⌝ *
    Assn.list wP W * Assn.list dst (l108Or3W W a b c n)

/-- `l108Or3` meets `l108Or3Spec` in time `80 n + 20`. -/
theorem l108Or3_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108Or3) :
    Meets w p f ((l108Or3Spec w).withCost fun x _ => 80 * x.2.2.2.2 + 20) := by
  sep_enter ⟨W, a, b, c, n⟩ with hw ha hb hc hwP hdst
  sep_apply (show Assn.free dst n = Assn.list dst
      ((l108Or3W W a b c n).take 0 ++ (List.replicate n 0).drop 0) by simp [Assn.free])
  sep_for (fun v (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) => ⟨[wP, a, b, c, n, dst, v, st.1,
      st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2],
    v ≤ n, 70 * (n - v) + 3,
    [Assn.list wP W, Assn.list dst ((l108Or3W W a b c n).take v ++ (List.replicate n 0).drop v)]⟩)
    with ⟨x10, x20, x30, y10, y20, y30, s0, y0⟩
  · have hav : a + v < W.length := by wr_omega
    have hbv : b + v < W.length := by wr_omega
    have hcv : c + v < W.length := by wr_omega
    sep_run
    all_goals first
      | wr_omega
      | (rw [hy1, hy2]; split_ifs <;> wr_omega)
      | (rw [hy1, hy2, hy3]; split_ifs <;> wr_omega)
      | exact set_take_append_drop (by rw [l108Or3W_length]; wr_omega)
          (by rw [l108Or3W_length]; simp) (by
          rw [l108Or3W_getElem, hy, hs, hy1, hy2, hy3, hx1, hx2, hx3, l108_or3_val,
            List.getD_eq_getElem _ _ hav, List.getD_eq_getElem _ _ hbv,
            List.getD_eq_getElem _ _ hcv])
  · sep_run
    rw [List.take_of_length_le (by rw [l108Or3W_length]), List.drop_eq_nil_of_le (by simp),
      List.append_nil]


/-- The union of the masks of length `n` in parts `j0`, `j1`, `j2` of the parts at `wP`. -/
wram_def l108PartsOr3 (or3P : ℕ) (wP, j0, j1, j2, n, dst) {
  a := mem[wP + 1 + j0]
  b := mem[wP + 1 + j1]
  c := mem[wP + 1 + j2]
  z := or3P(wP, a, b, c, n, dst)
  return 0
}

/-- `l108PartsOr3` writes the union of the masks of length `n` that start parts `j0`, `j1`, `j2`
of `encParts ls`. -/
def l108PartsOr3Spec (w : ℕ) : Spec (List (List ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (ls, j0, j1, j2, n) args => ⨆ (wP : ℕ) (dst : ℕ),
    ⌜args = [wP, j0, j1, j2, n, dst] ∧ 3 < 2 ^ w ∧ j0 < ls.length ∧ j1 < ls.length ∧
      j2 < ls.length ∧ n ≤ (ls.getD j0 []).length ∧ n ≤ (ls.getD j1 []).length ∧
      n ≤ (ls.getD j2 []).length ∧ wP + (encParts ls).length < 2 ^ w ∧ dst + n < 2 ^ w⌝ *
    Assn.list wP (encParts ls) * Assn.free dst n
  post := fun (ls, j0, j1, j2, n) args v => ⨆ (wP : ℕ) (dst : ℕ),
    ⌜args = [wP, j0, j1, j2, n, dst] ∧ v = 0⌝ *
    Assn.list wP (encParts ls) *
    Assn.list dst (l108Or3W (encParts ls) (partStart ls j0) (partStart ls j1) (partStart ls j2) n)

/-- `l108PartsOr3` meets `l108PartsOr3Spec` in time `80 n + 60`, when `or3P` is `l108Or3`. -/
theorem l108PartsOr3_meets {w : ℕ} {p : Program} {f or3P : ℕ}
    (hp : p.procs[f]? = some (l108PartsOr3 or3P))
    (hor : Meets w p or3P ((l108Or3Spec w).withCost fun x _ => 80 * x.2.2.2.2 + 20)) :
    Meets w p f ((l108PartsOr3Spec w).withCost fun x _ => 80 * x.2.2.2.2 + 60) := by
  sep_enter ⟨ls, j0, j1, j2, n⟩ with hw hj0 hj1 hj2 hn0 hn1 hn2 hwP hdst
  have hW := encParts_length ls
  have h0 := encParts_getD_start ls (le_of_lt hj0)
  have h1 := encParts_getD_start ls (le_of_lt hj1)
  have h2 := encParts_getD_start ls (le_of_lt hj2)
  have hs0 := partStart_add_le ls hj0
  have hs1 := partStart_add_le ls hj1
  have hs2 := partStart_add_le ls hj2
  sep_step
  obtain rfl : a = partStart ls j0 := by
    rw [ha, ← List.getD_eq_getElem _ 0, h0]
  sep_step
  obtain rfl : b = partStart ls j1 := by
    rw [hb, ← List.getD_eq_getElem _ 0, h1]
  sep_step
  obtain rfl : c = partStart ls j2 := by
    rw [hc, ← List.getD_eq_getElem _ 0, h2]
  sep_step from (encParts ls, partStart ls j0, partStart ls j1, partStart ls j2, n)
  sep_run

/-! ## The parts of the drawing -/

/-- Entry `o * L + i` of a flattened table of `K` rows of `L` entries is entry `i` of row `o`. -/
theorem l108_flatten_ofFn_getD {α : Type*} {L : ℕ} (dflt : α) :
    ∀ {K : ℕ} (g : Fin K → Fin L → α) (o : Fin K) (i : Fin L),
      (List.ofFn fun o => List.ofFn fun i => g o i).flatten.getD (o.1 * L + i.1) dflt = g o i
  | 0, _, o, _ => o.elim0
  | K + 1, g, o, i => by
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun o' => ?_) o
    · simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simp)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by simp only [List.length_ofFn, Fin.val_succ]; wr_nlinarith)]
      simp only [List.length_ofFn, Fin.val_succ]
      rw [show (o'.1 + 1) * L + i.1 - L = o'.1 * L + i.1 by rw [Nat.add_mul]; wr_omega]
      exact l108_flatten_ofFn_getD dflt (fun o i => g o.succ i) o' i

namespace Lemma107PlanarInput

variable {D : ℕ → ℕ} {I : Lemma107PlanarInput} (d : I.Drawing D)

theorem parts_getD_Vout : d.parts.getD 2 [] = setMask I.S.graph.n d.Vout := by
  unfold BandSphereData.parts
  simp only [List.append_assoc, List.cons_append]
  rfl

theorem parts_getD_insideV (o : Fin BandKind.planar.openings) (i : Fin (3 * I.n + 2)) :
    d.parts.getD (13 + (o.1 * (3 * I.n + 2) + i.1)) [] =
      setMask I.S.graph.n ((d.sph o).insideV i) := by
  have ho := o.2
  have hi := i.2
  simp only [BandKind.openings] at ho
  unfold BandSphereData.parts
  rw [List.getD_append _ _ _ _ (by simp [BandKind.openings, BandKind.families]; wr_nlinarith),
    List.getD_append _ _ _ _ (by simp [BandKind.openings, BandKind.families]; wr_nlinarith),
    List.getD_append _ _ _ _ (by simp [BandKind.openings, BandKind.families]; wr_nlinarith),
    List.getD_append _ _ _ _ (by simp [BandKind.openings, BandKind.families]; wr_nlinarith),
    List.getD_append_right _ _ _ _ (by simp [BandKind.openings, BandKind.families])]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
    BandKind.openings, BandKind.families]
  rw [show 13 + (o.1 * (3 * I.n + 2) + i.1) - (0 + 1 + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 2) =
    o.1 * (3 * I.n + 2) + i.1 by wr_omega]
  exact l108_flatten_ofFn_getD [] (fun o i => setMask I.S.graph.n ((d.sph o).insideV i)) o i


theorem parts_getD_Eout : d.parts.getD 3 [] = setMask I.S.graph.m d.Eout := by
  unfold BandSphereData.parts
  simp only [List.append_assoc, List.cons_append]
  rfl

theorem parts_getD_insideE (o : Fin BandKind.planar.openings) (i : Fin (3 * I.n + 2)) :
    d.parts.getD (13 + 2 * (3 * I.n + 2) + (o.1 * (3 * I.n + 2) + i.1)) [] =
      setMask I.S.graph.m ((d.sph o).insideE i) := by
  have ho := o.2
  have hi := i.2
  simp only [BandKind.openings] at ho
  unfold BandSphereData.parts
  rw [List.getD_append _ _ _ _ (by simp [BandKind.openings, BandKind.families]; wr_nlinarith),
    List.getD_append _ _ _ _ (by simp [BandKind.openings, BandKind.families]; wr_nlinarith),
    List.getD_append _ _ _ _ (by simp [BandKind.openings, BandKind.families]; wr_nlinarith),
    List.getD_append_right _ _ _ _ (by simp [BandKind.openings, BandKind.families]; wr_omega)]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
    List.length_flatten, List.map_ofFn, BandKind.openings, BandKind.families]
  rw [show 13 + 2 * (3 * I.n + 2) + (o.1 * (3 * I.n + 2) + i.1) -
    (0 + 1 + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 2 +
      (List.ofFn ((fun x => x.length) ∘ fun o : Fin 2 =>
        List.ofFn fun i => setMask I.S.graph.n ((d.sph o).insideV i))).sum) =
    o.1 * (3 * I.n + 2) + i.1 by simp; wr_omega]
  exact l108_flatten_ofFn_getD [] (fun o i => setMask I.S.graph.m ((d.sph o).insideE i)) o i

theorem parts_length : d.parts.length = 20 + 4 * (3 * I.n + 2) := by
  unfold BandSphereData.parts
  simp [BandKind.openings, BandKind.families]
  wr_omega

theorem setMask_length (N : ℕ) (X : Set ℕ) : (setMask N X).length = N := by
  simp [setMask]

open Classical in
theorem setMask_getD {N : ℕ} {X : Set ℕ} {v : ℕ} (hv : v < N) :
    (setMask N X).getD v 0 = if v ∈ X then 1 else 0 := by
  classical
  rw [List.getD_eq_getElem _ _ (by rw [setMask_length]; exact hv)]
  simp [setMask]

/-- Word `v` of part `j` of the drawing. -/
theorem words_getD_part {j v : ℕ} (hj : j < d.parts.length) (hv : v < (d.parts.getD j []).length) :
    d.words.getD (partStart d.parts j + v) 0 = (d.parts.getD j []).getD v 0 :=
  encParts_getD_part d.parts hj hv

open Classical in
/-- **The mask of the inner region at level `i + 1`** is the union of the masks of the
outstanding vertices and of the closed insides of both spheres at level `i`. -/
theorem regionV_mask {hs : 0 < I.s} (hP : I.T.IsRays I.hR I.arcChoice I.hN hs I.P) {i : ℕ}
    (hi : i < 3 * I.n + 2) :
    l108Or3W d.words (partStart d.parts 2) (partStart d.parts (13 + i))
        (partStart d.parts (13 + (3 * I.n + 2) + i)) I.S.graph.n =
      setMask I.S.graph.n ((d.toPicture hP).regionV (i + 1)) := by
  classical
  have hl := parts_length d
  have h0 := parts_getD_insideV d ⟨0, by decide⟩ ⟨i, hi⟩
  have h1 := parts_getD_insideV d ⟨1, by decide⟩ ⟨i, hi⟩
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0 h1
  rw [show 13 + (3 * I.n + 2 + i) = 13 + (3 * I.n + 2) + i by wr_omega] at h1
  apply List.ext_getElem
  · rw [l108Or3W_length, setMask_length]
  · intro v hv1 hv2
    have hv : v < I.S.graph.n := by rwa [l108Or3W_length] at hv1
    rw [l108Or3W_getElem, ← List.getD_eq_getElem _ 0 hv2, setMask_getD hv,
      words_getD_part d (by wr_omega) (by rw [parts_getD_Vout, setMask_length]; exact hv),
      words_getD_part d (by wr_omega) (by rw [h0, setMask_length]; exact hv),
      words_getD_part d (by wr_omega) (by rw [h1, setMask_length]; exact hv),
      parts_getD_Vout, h0, h1, setMask_getD hv, setMask_getD hv, setMask_getD hv]
    have hreg : v ∈ (d.toPicture hP).regionV (i + 1) ↔
        v ∈ d.Vout ∨ v ∈ (d.sph ⟨0, by decide⟩).insideV ⟨i, hi⟩ ∨
          v ∈ (d.sph ⟨1, by decide⟩).insideV ⟨i, hi⟩ := by
      simp only [BandPicture.regionV, Set.mem_union, Set.mem_ofPred_eq, Nat.add_sub_cancel]
      constructor
      · rintro (h | ⟨o, _, _, h⟩)
        · exact Or.inl h
        · right
          rcases o with ⟨_ | _ | _, ho⟩
          · exact Or.inl h
          · exact Or.inr h
          · simp [BandKind.openings] at ho
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr ⟨⟨0, by decide⟩, hi, by wr_omega, h⟩
        · exact Or.inr ⟨⟨1, by decide⟩, hi, by wr_omega, h⟩
    by_cases h : v ∈ (d.toPicture hP).regionV (i + 1)
    · simp only [h, ↓reduceIte]
      rcases hreg.mp h with h | h | h <;> simp [h]
    · simp only [h, ↓reduceIte]
      simp only [hreg, not_or] at h
      simp [h.1, h.2.1, h.2.2]


open Classical in
/-- **The mask of the edges of the inner region at level `i + 1`** is the union of the masks of
the outstanding edges and of the edges of the closed insides of both spheres at level `i`. -/
theorem regionE_mask {hs : 0 < I.s} (hP : I.T.IsRays I.hR I.arcChoice I.hN hs I.P) {i : ℕ}
    (hi : i < 3 * I.n + 2) :
    l108Or3W d.words (partStart d.parts 3) (partStart d.parts (13 + 2 * (3 * I.n + 2) + i))
        (partStart d.parts (13 + 3 * (3 * I.n + 2) + i)) I.S.graph.m =
      setMask I.S.graph.m ((d.toPicture hP).regionE (i + 1)) := by
  classical
  have hl := parts_length d
  have h0 := parts_getD_insideE d ⟨0, by decide⟩ ⟨i, hi⟩
  have h1 := parts_getD_insideE d ⟨1, by decide⟩ ⟨i, hi⟩
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0 h1
  rw [show 13 + 2 * (3 * I.n + 2) + (3 * I.n + 2 + i) = 13 + 3 * (3 * I.n + 2) + i by wr_omega]
    at h1
  apply List.ext_getElem
  · rw [l108Or3W_length, setMask_length]
  · intro v hv1 hv2
    have hv : v < I.S.graph.m := by rwa [l108Or3W_length] at hv1
    rw [l108Or3W_getElem, ← List.getD_eq_getElem _ 0 hv2, setMask_getD hv,
      words_getD_part d (by wr_omega) (by rw [parts_getD_Eout, setMask_length]; exact hv),
      words_getD_part d (by wr_omega) (by rw [h0, setMask_length]; exact hv),
      words_getD_part d (by wr_omega) (by rw [h1, setMask_length]; exact hv),
      parts_getD_Eout, h0, h1, setMask_getD hv, setMask_getD hv, setMask_getD hv]
    have hreg : v ∈ (d.toPicture hP).regionE (i + 1) ↔
        v ∈ d.Eout ∨ v ∈ (d.sph ⟨0, by decide⟩).insideE ⟨i, hi⟩ ∨
          v ∈ (d.sph ⟨1, by decide⟩).insideE ⟨i, hi⟩ := by
      simp only [BandPicture.regionE, Set.mem_union, Set.mem_ofPred_eq, Nat.add_sub_cancel]
      constructor
      · rintro (h | ⟨o, _, _, h⟩)
        · exact Or.inl h
        · right
          rcases o with ⟨_ | _ | _, ho⟩
          · exact Or.inl h
          · exact Or.inr h
          · simp [BandKind.openings] at ho
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr ⟨⟨0, by decide⟩, hi, by wr_omega, h⟩
        · exact Or.inr ⟨⟨1, by decide⟩, hi, by wr_omega, h⟩
    by_cases h : v ∈ (d.toPicture hP).regionE (i + 1)
    · simp only [h, ↓reduceIte]
      rcases hreg.mp h with h | h | h <;> simp [h]
    · simp only [h, ↓reduceIte]
      simp only [hreg, not_or] at h
      simp [h.1, h.2.1, h.2.2]

end Lemma107PlanarInput

end

end MinorDecomp
