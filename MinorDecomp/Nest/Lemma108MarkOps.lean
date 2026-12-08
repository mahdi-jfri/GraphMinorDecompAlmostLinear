module

public import MinorDecomp.Nest.Lemma108KeepG
public import WordRAM.Std.ListFacts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Masks from lists of words (tools for `splitEntry`)

The separation step of Lemma 10.8 and the fans keep sets of
vertices and edges as masks, one word per vertex or edge. This file gives the procedures that
change masks.

* `l108Put M vs a`: the mask `M` with the word `a` at the places in `vs`.
* `l108MarkSeg`: put a word at the places `W[off], …, W[off + len - 1]`, for a slice of a list of
  words `W` (a part of `encParts`, say).
* `l108MarkLab`: the same at the labels `Lab[W[off + i]]` of these places.
* `l108EdgeOff`: the mask of the edges of a mask that miss the vertices of another mask.
* `l108FiltL`: the words of a list that lie in one mask and in neither of two others.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## Putting a word at the places of a list -/

/-- The mask `M` with the word `a` at each place in `vs`. -/
def l108Put (M vs : List ℕ) (a : ℕ) : List ℕ :=
  List.ofFn fun v : Fin M.length => if v.1 ∈ vs then a else M.getD v 0

@[sep_len] theorem l108Put_length (M vs : List ℕ) (a : ℕ) : (l108Put M vs a).length = M.length := by
  simp [l108Put]

theorem l108Put_getD (M vs : List ℕ) (a : ℕ) {v : ℕ} (hv : v < M.length) :
    (l108Put M vs a).getD v 0 = if v ∈ vs then a else M.getD v 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [l108Put_length]; exact hv)]
  simp [l108Put, List.getElem?_eq_getElem hv]

theorem l108Put_nil (M : List ℕ) (a : ℕ) : l108Put M [] a = M := by
  apply List.ext_getElem
  · simp [l108Put]
  · intro v h1 h2
    simp [l108Put]

theorem l108Put_snoc (M vs : List ℕ) (a b : ℕ) :
    (l108Put M vs a).set b a = l108Put M (vs ++ [b]) a := by
  apply List.ext_getElem
  · simp [l108Put]
  · intro v h1 h2
    simp only [List.getElem_set, l108Put, List.getElem_ofFn, List.mem_append, List.mem_singleton]
    by_cases hb : b = v
    · simp [hb]
    · simp only [hb, ↓reduceIte, show ¬ v = b from fun e => hb e.symm, or_false]

/-- The words `W[off], …, W[off + i]`: one more than the slice to `i`. -/
theorem l108_slice_succ {W : List ℕ} {off i : ℕ} (h : off + i < W.length) :
    (W.drop off).take (i + 1) = (W.drop off).take i ++ [W.getD (off + i) 0] := by
  rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h,
    List.getD_eq_getElem _ _ h]
  rfl

/-- Put the word `a` at the places `W[off], …, W[off + len - 1]` of the mask at `mk`. -/
wram_def l108MarkSeg (wP, off, len, mk, a) {
  for i in 0 .. len {
    b := mem[wP + off + i]
    mem[mk + b] := a
  }
  return 0
}

/-- `l108MarkSeg` turns the mask `M` into `l108Put M (slice of W) a`. -/
def l108MarkSegSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (W, off, len, M, a) args => ⨆ (wP : ℕ) (mk : ℕ),
    ⌜args = [wP, off, len, mk, a] ∧ 1 < 2 ^ w ∧ off + len ≤ W.length ∧
      wP + W.length < 2 ^ w ∧ mk + M.length < 2 ^ w ∧ a < 2 ^ w ∧
      ∀ i < len, W.getD (off + i) 0 < M.length⌝ *
    Assn.list wP W * Assn.list mk M
  post := fun (W, off, len, M, a) args v => ⨆ (wP : ℕ) (mk : ℕ),
    ⌜args = [wP, off, len, mk, a] ∧ v = 0⌝ *
    Assn.list wP W * Assn.list mk (l108Put M ((W.drop off).take len) a)

/-- `l108MarkSeg` meets `l108MarkSegSpec` in time `30 len + 20`. -/
theorem l108MarkSeg_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108MarkSeg) :
    Meets w p f ((l108MarkSegSpec w).withCost fun x _ => 30 * x.2.2.1 + 20) := by
  sep_enter ⟨W, off, len, M, a⟩ with hw hlen hwP hmk ha hidx
  sep_apply (show Assn.list mk M = Assn.list mk (l108Put M ((W.drop off).take 0) a) by
    simp [l108Put_nil])
  sep_for (fun i (b0 : ℕ) => ⟨[wP, off, len, mk, a, i, b0], i ≤ len, 20 * (len - i) + 2,
    [Assn.list wP W, Assn.list mk (l108Put M ((W.drop off).take i) a)]⟩) with b0
  · have hi := hidx i hhi
    have hg : W.getD (off + i) 0 = W[off + i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hg] at hi
    sep_step
    subst hb
    sep_step
    · rw [l108_slice_succ (by wr_omega), hg, ← l108Put_snoc]
  · sep_run

/-- Put the word `a` at the labels `Lab[W[off]], …, Lab[W[off + len - 1]]` of the mask at
`mk`. -/
wram_def l108MarkLab (wP, off, len, lab, mk, a) {
  for i in 0 .. len {
    b := mem[wP + off + i]
    c := mem[lab + b]
    mem[mk + c] := a
  }
  return 0
}

/-- `l108MarkLab` turns the mask `M` into `l108Put M (labels of the slice of W) a`. -/
def l108MarkLabSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (W, off, len, Lab, M, a) args => ⨆ (wP : ℕ) (lab : ℕ) (mk : ℕ),
    ⌜args = [wP, off, len, lab, mk, a] ∧ 1 < 2 ^ w ∧ off + len ≤ W.length ∧
      wP + W.length < 2 ^ w ∧ lab + Lab.length < 2 ^ w ∧ mk + M.length < 2 ^ w ∧ a < 2 ^ w ∧
      ∀ i < len, W.getD (off + i) 0 < Lab.length ∧ Lab.getD (W.getD (off + i) 0) 0 < M.length⌝ *
    Assn.list wP W * Assn.list lab Lab * Assn.list mk M
  post := fun (W, off, len, Lab, M, a) args v => ⨆ (wP : ℕ) (lab : ℕ) (mk : ℕ),
    ⌜args = [wP, off, len, lab, mk, a] ∧ v = 0⌝ *
    Assn.list wP W * Assn.list lab Lab *
    Assn.list mk (l108Put M (((W.drop off).take len).map (Lab.getD · 0)) a)

/-- `l108MarkLab` meets `l108MarkLabSpec` in time `30 len + 20`. -/
theorem l108MarkLab_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108MarkLab) :
    Meets w p f ((l108MarkLabSpec w).withCost fun x _ => 30 * x.2.2.1 + 20) := by
  sep_enter ⟨W, off, len, Lab, M, a⟩ with hw hlen hwP hlab hmk ha hidx
  sep_apply (show Assn.list mk M =
      Assn.list mk (l108Put M (((W.drop off).take 0).map (Lab.getD · 0)) a) by
    simp [l108Put_nil])
  sep_for (fun i (st : ℕ × ℕ) => ⟨[wP, off, len, lab, mk, a, i, st.1, st.2], i ≤ len,
    20 * (len - i) + 2,
    [Assn.list wP W, Assn.list lab Lab,
      Assn.list mk (l108Put M (((W.drop off).take i).map (Lab.getD · 0)) a)]⟩) with ⟨b0, c0⟩
  · obtain ⟨hi1, hi2⟩ := hidx i hhi
    have hg : W.getD (off + i) 0 = W[off + i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hg] at hi1 hi2
    have hg2 : Lab.getD W[off + i] 0 = Lab[W[off + i]]'hi1 := List.getD_eq_getElem _ _ hi1
    rw [hg2] at hi2
    sep_step
    subst hb
    sep_step
    subst hc
    sep_step
    · rw [l108_slice_succ (by wr_omega), hg, List.map_append, List.map_singleton, hg2,
        ← l108Put_snoc]
  · sep_run

/-! ## The edges that miss a set of vertices -/

/-- The mask of the edges `j` of `G` with a positive word in `ME` whose two ends have the word `0`
in `MZ`. -/
def l108EdgeOffW (G : Graph) (ME MZ : List ℕ) : List ℕ :=
  List.ofFn fun j : Fin G.m =>
    if 0 < ME.getD j 0 ∧ MZ.getD (G.edges.getD j (0, 0)).1 0 = 0 ∧
      MZ.getD (G.edges.getD j (0, 0)).2 0 = 0 then 1 else 0

@[sep_len] theorem l108EdgeOffW_length (G : Graph) (ME MZ : List ℕ) :
    (l108EdgeOffW G ME MZ).length = G.m := by
  simp [l108EdgeOffW]

theorem l108EdgeOffW_getD (G : Graph) (ME MZ : List ℕ) {j : ℕ} (hj : j < G.m) :
    (l108EdgeOffW G ME MZ).getD j 0 =
      if 0 < ME.getD j 0 ∧ MZ.getD (G.edges.getD j (0, 0)).1 0 = 0 ∧
        MZ.getD (G.edges.getD j (0, 0)).2 0 = 0 then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [l108EdgeOffW_length]; exact hj)]
  simp [l108EdgeOffW]

theorem l108_and3_val (x1 x2 x3 : ℕ) :
    (if 2 < (if 0 < x1 then 1 else 0) + (if x2 < 1 then 1 else 0) + (if x3 < 1 then 1 else 0)
      then 1 else 0) = if 0 < x1 ∧ x2 = 0 ∧ x3 = 0 then 1 else 0 := by
  split_ifs <;> wr_omega

/-- Write the mask of the edges of the graph at `g` with a positive word in the mask at `mE` whose
ends have the word `0` in the mask at `mZ`. -/
wram_def l108EdgeOff (g, mE, mZ, dst) {
  m := mem[g + 1]
  for j in 0 .. m {
    x1 := mem[mE + j]
    a := mem[g + 2 + j + j]
    b := mem[g + 2 + j + j + 1]
    x2 := mem[mZ + a]
    x3 := mem[mZ + b]
    y1 := 0 < x1
    y2 := x2 < 1
    y3 := x3 < 1
    s := y1 + y2 + y3
    y := 2 < s
    mem[dst + j] := y
  }
  return 0
}

/-- `l108EdgeOff` writes `l108EdgeOffW G ME MZ` in a free block of `m` words. -/
def l108EdgeOffSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, ME, MZ) args => ⨆ (g : ℕ) (mE : ℕ) (mZ : ℕ) (dst : ℕ),
    ⌜args = [g, mE, mZ, dst] ∧ 3 < 2 ^ w ∧ G.IsValid ∧ ME.length = G.m ∧ MZ.length = G.n ∧
      g + 2 + (G.m + G.m) < 2 ^ w ∧ mE + G.m < 2 ^ w ∧ mZ + G.n < 2 ^ w ∧ dst + G.m < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list mE ME * Assn.list mZ MZ * Assn.free dst G.m
  post := fun (G, ME, MZ) args v => ⨆ (g : ℕ) (mE : ℕ) (mZ : ℕ) (dst : ℕ),
    ⌜args = [g, mE, mZ, dst] ∧ v = 0⌝ *
    Assn.list g G.encode * Assn.list mE ME * Assn.list mZ MZ *
    Assn.list dst (l108EdgeOffW G ME MZ)

/-- `l108EdgeOff` meets `l108EdgeOffSpec` in time `110 m + 30`. -/
theorem l108EdgeOff_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108EdgeOff) :
    Meets w p f ((l108EdgeOffSpec w).withCost fun x _ => 110 * x.1.m + 30) := by
  sep_enter ⟨G, ME, MZ⟩ with hw hG hME hMZ hg hmE hmZ hdst
  have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
  sep_apply Wram.list_encode_eq g G
  sep_apply (show Assn.free dst G.m = Assn.list dst
      ((l108EdgeOffW G ME MZ).take 0 ++ (List.replicate G.m 0).drop 0) by simp [Assn.free])
  sep_step
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[g, mE, mZ, dst, G.m, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
      st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2],
    j ≤ G.m, 100 * (G.m - j) + 3,
    [(g ↦ G.n), (g + 1 ↦ G.m), Assn.list (g + 1 + 1) (edgeCells G.edges), Assn.list mE ME,
      Assn.list mZ MZ,
      Assn.list dst ((l108EdgeOffW G ME MZ).take j ++ (List.replicate G.m 0).drop j)]⟩)
    with ⟨x10, a0, b0, x20, x30, y10, y20, y30, s0, y0⟩
  · have hU := edgeCells_getElem_fst (E := G.edges) (i := j) hhi (by wr_omega)
    have hV := edgeCells_getElem_snd (E := G.edges) (i := j) hhi (by wr_omega)
    have hjm : j < G.edges.length := hhi
    have hE := hG _ (List.getElem_mem hjm)
    have hgd : G.edges.getD j (0, 0) = G.edges[j] := List.getD_eq_getElem _ _ hjm
    have hza : (G.edges.getD j (0, 0)).1 < MZ.length := by rw [hgd, hMZ]; exact hE.1
    have hzb : (G.edges.getD j (0, 0)).2 < MZ.length := by rw [hgd, hMZ]; exact hE.2
    sep_run
    all_goals try first
      | wr_omega
      | (rw [hy1, hy2]; split_ifs <;> wr_omega)
      | (rw [hy1, hy2, hy3]; split_ifs <;> wr_omega)
    subst ha hb
    apply set_take_append_drop (by rw [l108EdgeOffW_length]; wr_omega)
      (by rw [l108EdgeOffW_length]; simp)
    rw [← List.getD_eq_getElem _ 0, l108EdgeOffW_getD G ME MZ hhi, hy, hs, hy1, hy2, hy3,
      l108_and3_val]
    simp only [hU, hV, List.getD_eq_getElem _ _ hza, List.getD_eq_getElem _ _ hzb,
      List.getD_eq_getElem _ _ (show j < ME.length by wr_omega)]
  · sep_apply (Wram.list_encode_eq g G).symm
    sep_run
    rw [List.take_of_length_le (by rw [l108EdgeOffW_length]), List.drop_eq_nil_of_le (by simp),
      List.append_nil]

/-! ## The words of a list in a mask -/

/-- The words `v` of `Sl` with a positive word in `M1` and the word `0` in `M2` and `M3`. -/
def l108FiltW (Sl M1 M2 M3 : List ℕ) : List ℕ :=
  Sl.filter fun v => 0 < M1.getD v 0 ∧ M2.getD v 0 = 0 ∧ M3.getD v 0 = 0

theorem l108FiltW_length_le (Sl M1 M2 M3 : List ℕ) : (l108FiltW Sl M1 M2 M3).length ≤ Sl.length :=
  List.length_filter_le _ _

theorem l108FiltW_take_succ {Sl : List ℕ} (M1 M2 M3 : List ℕ) {i : ℕ} (hi : i < Sl.length) :
    l108FiltW (Sl.take (i + 1)) M1 M2 M3 = l108FiltW (Sl.take i) M1 M2 M3 ++
      if 0 < M1.getD Sl[i] 0 ∧ M2.getD Sl[i] 0 = 0 ∧ M3.getD Sl[i] 0 = 0 then [Sl[i]] else [] := by
  unfold l108FiltW
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]

theorem l108_set_zeros' (l : List ℕ) (n x : ℕ) :
    (l ++ List.replicate (n + 1) 0).set l.length x = (l ++ [x]) ++ List.replicate n 0 := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.replicate_succ,
    List.set_cons_zero, List.append_assoc]
  rfl

/-- Write the words `v` of the list at `sP` with a positive word in the mask at `m1` and the word
`0` in the masks at `m2` and `m3`, and return their number. -/
wram_def l108FiltL (sP, k, m1, m2, m3, dst) {
  c := 0
  for i in 0 .. k {
    v := mem[sP + i]
    x1 := mem[m1 + v]
    x2 := mem[m2 + v]
    x3 := mem[m3 + v]
    y1 := 0 < x1
    y2 := x2 < 1
    y3 := x3 < 1
    s := y1 + y2 + y3
    if 2 < s {
      mem[dst + c] := v
      c := c + 1
    }
  }
  return c
}

/-- `l108FiltL` writes `l108FiltW Sl M1 M2 M3` in a free block of `|Sl|` words. -/
def l108FiltLSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (Sl, M1, M2, M3) args => ⨆ (sP : ℕ) (m1 : ℕ) (m2 : ℕ) (m3 : ℕ) (dst : ℕ),
    ⌜args = [sP, Sl.length, m1, m2, m3, dst] ∧ 3 < 2 ^ w ∧ sP + Sl.length < 2 ^ w ∧
      m1 + M1.length < 2 ^ w ∧ m2 + M2.length < 2 ^ w ∧ m3 + M3.length < 2 ^ w ∧
      dst + Sl.length < 2 ^ w ∧
      ∀ v ∈ Sl, v < M1.length ∧ v < M2.length ∧ v < M3.length⌝ *
    Assn.list sP Sl * Assn.list m1 M1 * Assn.list m2 M2 * Assn.list m3 M3 *
    Assn.free dst Sl.length
  post := fun (Sl, M1, M2, M3) args v => ⨆ (sP : ℕ) (m1 : ℕ) (m2 : ℕ) (m3 : ℕ) (dst : ℕ),
    ⌜args = [sP, Sl.length, m1, m2, m3, dst] ∧ v = (l108FiltW Sl M1 M2 M3).length⌝ *
    Assn.list sP Sl * Assn.list m1 M1 * Assn.list m2 M2 * Assn.list m3 M3 *
    Assn.list dst (l108FiltW Sl M1 M2 M3) *
    Assn.free (dst + (l108FiltW Sl M1 M2 M3).length) (Sl.length - (l108FiltW Sl M1 M2 M3).length)

/-- `l108FiltL` meets `l108FiltLSpec` in time `110 |Sl| + 20`. -/
theorem l108FiltL_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108FiltL) :
    Meets w p f ((l108FiltLSpec w).withCost fun x _ => 110 * x.1.length + 20) := by
  sep_enter ⟨Sl, M1, M2, M3⟩ with hw hsP hm1 hm2 hm3 hdst hSl
  sep_apply (show Assn.free dst Sl.length = Assn.list dst
      (l108FiltW (Sl.take 0) M1 M2 M3 ++
        List.replicate (Sl.length - (l108FiltW (Sl.take 0) M1 M2 M3).length) 0) by
    simp [Assn.free, l108FiltW])
  sep_step
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[sP, Sl.length, m1, m2, m3, dst, (l108FiltW (Sl.take i) M1 M2 M3).length, i, st.1,
      st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2],
    i ≤ Sl.length, 100 * (Sl.length - i) + 3,
    [Assn.list sP Sl, Assn.list m1 M1, Assn.list m2 M2, Assn.list m3 M3,
      Assn.list dst (l108FiltW (Sl.take i) M1 M2 M3 ++
        List.replicate (Sl.length - (l108FiltW (Sl.take i) M1 M2 M3).length) 0)]⟩)
    with ⟨v0, x10, x20, x30, y10, y20, y30, s0⟩
  · have hvl := hSl _ (List.getElem_mem hhi)
    have hfl : (l108FiltW (Sl.take i) M1 M2 M3).length ≤ i := by
      have := l108FiltW_length_le (Sl.take i) M1 M2 M3
      simp at this; wr_omega
    have hsucc := l108FiltW_take_succ M1 M2 M3 hhi
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    all_goals try first
      | (rw [hy1, hy2]; split_ifs <;> wr_omega)
      | (rw [hy1, hy2, hy3]; split_ifs <;> wr_omega)
    sep_step
    · have hc : 0 < M1.getD Sl[i] 0 ∧ M2.getD Sl[i] 0 = 0 ∧ M3.getD Sl[i] 0 = 0 := by
        rw [List.getD_eq_getElem _ _ hvl.1, List.getD_eq_getElem _ _ hvl.2.1,
          List.getD_eq_getElem _ _ hvl.2.2]
        rw [hs, hy1, hy2, hy3, hx1, hx2, hx3] at hcond
        split_ifs at hcond <;> wr_omega
      simp only [hsucc, hc, and_self, ↓reduceIte, List.length_append, List.length_singleton]
      sep_step
      sep_step
      · rw [show Sl.length - (l108FiltW (Sl.take i) M1 M2 M3).length =
          (Sl.length - ((l108FiltW (Sl.take i) M1 M2 M3).length + 1)) + 1 by wr_omega,
          l108_set_zeros']
    · have hc : ¬ (0 < M1.getD Sl[i] 0 ∧ M2.getD Sl[i] 0 = 0 ∧ M3.getD Sl[i] 0 = 0) := by
        rw [List.getD_eq_getElem _ _ hvl.1, List.getD_eq_getElem _ _ hvl.2.1,
          List.getD_eq_getElem _ _ hvl.2.2]
        rw [hs, hy1, hy2, hy3, hx1, hx2, hx3] at hcond
        split_ifs at hcond <;> wr_omega
      simp only [hsucc, hc, ↓reduceIte, List.append_nil]
      sep_step
  · rw [List.take_of_length_le (le_refl _)]
    sep_apply (show Assn.list dst (l108FiltW Sl M1 M2 M3 ++
        List.replicate (Sl.length - (l108FiltW Sl M1 M2 M3).length) 0) =
        Assn.list dst (l108FiltW Sl M1 M2 M3) * Assn.free (dst + (l108FiltW Sl M1 M2 M3).length)
          (Sl.length - (l108FiltW Sl M1 M2 M3).length) by
      rw [Assn.list_append, Assn.free])
    sep_run

end

end MinorDecomp
