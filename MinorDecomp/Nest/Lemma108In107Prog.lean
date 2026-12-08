module

public import MinorDecomp.Nest.Lemma108In107
public import MinorDecomp.Nest.Lemma108ChoiceProg
public import WordRAM.Std.Array
public import WordRAM.Std.ListFacts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The parts of the input of Lemma 10.7 as programs (a step of `splitEntry`)

The input of Lemma 10.7 in the split (`SplitInput.in107`, `Lemma108In107.lean`) has seven parts.
This file writes three kinds of them from the words `πw` of the matching, the words `sw` of the
group and the words `gw` of the guards:

* `l108BlkP`: the block radial paths (`l108BlkW`);
* `l108GPairP`: the radial path pairs of the guards (`l108GPairW`);
* `l108GapP`: the chosen gap radial paths of one gap (`l108GapW`). It marks the candidates that lie
  strictly between the two ends of the gap in a table of `t` words, and then lists the marked
  places in order.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The block radial paths -/

theorem l108BlkW_length (πw sw : List ℕ) (t r : ℕ) : (l108BlkW πw sw t r).length = 2 * r := by
  simp [l108BlkW]

theorem l108BlkW_getElem_lt {πw sw : List ℕ} {t r i : ℕ} (hi : i < r) :
    (l108BlkW πw sw t r)[i]'(by rw [l108BlkW_length]; wr_omega) = sw.getD i 0 - sw.getD 0 0 := by
  simp [l108BlkW, hi]

theorem l108BlkW_getElem_ge {πw sw : List ℕ} {t r j : ℕ} (hj : j < r) :
    (l108BlkW πw sw t r)[r + j]'(by rw [l108BlkW_length]; wr_omega) =
      t / 2 + πw.getD (sw.getD (r - 1 - j) 0) 0 - sw.getD 0 0 := by
  simp only [l108BlkW, List.getElem_ofFn]
  rw [ite_eq_right (by wr_omega), show 2 * r - 1 - (r + j) = r - 1 - j by wr_omega]

/-- The block radial paths: the red ends `sw[i] - sw[0]`, then the blue ends
`t/2 + πw[sw[r - 1 - j]] - sw[0]`. The argument `h` is `t / 2`. -/
wram_def l108BlkP (pw, swP, h, r, dst) {
  s0 := mem[swP]
  for i in 0 .. r {
    a := mem[swP + i]
    mem[dst + i] := a - s0
  }
  for j in 0 .. r {
    k := r - 1 - j
    a := mem[swP + k]
    b := mem[pw + a]
    mem[dst + r + j] := h + b - s0
  }
  return 0
}

/-- `l108BlkP` writes `l108BlkW πw sw t r` in a free block of `2r` words. -/
def l108BlkPSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (πw, sw, t) args => ⨆ (pw : ℕ) (swP : ℕ) (dst : ℕ),
    ⌜args = [pw, swP, t / 2, sw.length, dst] ∧ 1 < 2 ^ w ∧ 1 ≤ sw.length ∧
      (∀ a ∈ sw, a < πw.length) ∧ (∀ b ∈ πw, t / 2 + b < 2 ^ w) ∧ pw + πw.length < 2 ^ w ∧
      swP + sw.length < 2 ^ w ∧ dst + 2 * sw.length < 2 ^ w⌝ *
    Assn.list pw πw * Assn.list swP sw * Assn.free dst (2 * sw.length)
  post := fun (πw, sw, t) args v => ⨆ (pw : ℕ) (swP : ℕ) (dst : ℕ),
    ⌜args = [pw, swP, t / 2, sw.length, dst] ∧ v = 0⌝ *
    Assn.list pw πw * Assn.list swP sw * Assn.list dst (l108BlkW πw sw t sw.length)

/-- `l108BlkP` meets `l108BlkPSpec` in time `80 r + 40`. -/
theorem l108BlkP_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108BlkP) :
    Meets w p f ((l108BlkPSpec w).withCost fun x _ => 80 * x.2.1.length + 40) := by
  sep_enter ⟨πw, sw, t⟩ with hw hr hsw hπb hpw hswP hdst
  have hWl : (l108BlkW πw sw t sw.length).length = 2 * sw.length := l108BlkW_length _ _ _ _
  have h0 : sw.getD 0 0 = sw[0] := List.getD_eq_getElem _ _ (by wr_omega)
  sep_apply (show Assn.free dst (2 * sw.length) = Assn.list dst
      ((l108BlkW πw sw t sw.length).take 0 ++ (List.replicate (2 * sw.length) 0).drop 0) by
    simp [Assn.free])
  sep_step
  sep_for (fun i (a : ℕ) => ⟨[pw, swP, t / 2, sw.length, dst, sw[0], i, a, 0, 0, 0],
    i ≤ sw.length, 20 * (sw.length - i) + 45 * sw.length + 14,
    [Assn.list pw πw, Assn.list swP sw,
      Assn.list dst ((l108BlkW πw sw t sw.length).take i ++
        (List.replicate (2 * sw.length) 0).drop i)]⟩) with a0
  · have hv : (l108BlkW πw sw t sw.length)[i]'(by wr_omega) = sw[i] - sw[0] := by
      rw [l108BlkW_getElem_lt hhi, h0, List.getD_eq_getElem _ _ hhi]
    sep_run
    exact set_take_append_drop (by wr_omega) (by simp; wr_omega) hv
  · sep_for (fun j (st : ℕ × ℕ × ℕ) =>
      ⟨[pw, swP, t / 2, sw.length, dst, sw[0], sw.length, st.1, j, st.2.1, st.2.2],
      j ≤ sw.length, 32 * (sw.length - j) + 2,
      [Assn.list pw πw, Assn.list swP sw,
        Assn.list dst ((l108BlkW πw sw t sw.length).take (sw.length + j) ++
          (List.replicate (2 * sw.length) 0).drop (sw.length + j))]⟩) with ⟨a1, k0, b0⟩
    · have hk' : sw.length - 1 - j < sw.length := by wr_omega
      have ha' : sw[sw.length - 1 - j] < πw.length := hsw _ (List.getElem_mem _)
      have hb' : t / 2 + πw[sw[sw.length - 1 - j]] < 2 ^ w := hπb _ (List.getElem_mem _)
      have hv : (l108BlkW πw sw t sw.length)[sw.length + j]'(by wr_omega) =
          t / 2 + πw[sw[sw.length - 1 - j]] - sw[0] := by
        rw [l108BlkW_getElem_ge hhi, h0, List.getD_eq_getElem _ _ hk',
          List.getD_eq_getElem _ _ ha']
      sep_run
      exact set_take_append_drop (by wr_omega) (by simp; wr_omega) (by rw [hv, hb]; subst hk; rfl)
    · sep_apply (show Assn.list dst
          (List.take (sw.length + sw.length) (l108BlkW πw sw t sw.length) ++
            List.drop (sw.length + sw.length) (List.replicate (2 * sw.length) 0)) =
          Assn.list dst (l108BlkW πw sw t sw.length) by
        rw [show sw.length + sw.length = (l108BlkW πw sw t sw.length).length by wr_omega,
          List.take_length, List.drop_eq_nil_of_le (by simp; wr_omega), List.append_nil])
      sep_run

/-! ## The radial path pairs of the guards -/

theorem l108_set2 {l : List ℕ} {i : ℕ} (hl : l.length = i) (m a b : ℕ) :
    ((l ++ List.replicate (m + 2) 0).set i a).set (i + 1) b =
      (l ++ [a, b]) ++ List.replicate m 0 := by
  subst hl
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.replicate_succ,
    List.set_cons_zero, List.set_append_right _ _ (by simp), show l.length + 1 - l.length = 1 by
    wr_omega, List.replicate_succ]
  simp

theorem l108GPairW_take_succ (πw gw : List ℕ) (t s0 j : ℕ) (hj : j < gw.length) :
    l108GPairW πw (gw.take (j + 1)) t s0 =
      l108GPairW πw (gw.take j) t s0 ++ [(gw[j] + t - s0) % t, t / 2 + πw.getD gw[j] 0 - s0] := by
  unfold l108GPairW
  rw [List.take_succ_eq_append_getElem hj, List.flatMap_append, List.flatMap_singleton]

theorem l108GPairW_length (πw gw : List ℕ) (t s0 : ℕ) :
    (l108GPairW πw gw t s0).length = 2 * gw.length := by
  induction gw with
  | nil => simp [l108GPairW]
  | cons g gw ih => simp [l108GPairW] at ih ⊢; wr_omega

/-- The radial path pairs of the guards: for each guard `g` the words `(g + t - s0) % t` and
`t / 2 + πw[g] - s0`. The argument `h` is `t / 2`. -/
wram_def l108GPairP (pw, gwP, n, t, h, s0, dst) {
  for j in 0 .. n {
    g := mem[gwP + j]
    a := g + t - s0
    mem[dst + j + j] := a % t
    b := mem[pw + g]
    mem[dst + j + j + 1] := h + b - s0
  }
  return 0
}

/-- `l108GPairP` writes `l108GPairW πw gw t s0` in a free block of `2 |gw|` words. -/
def l108GPairPSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (πw, gw, t, s0) args => ⨆ (pw : ℕ) (gwP : ℕ) (dst : ℕ),
    ⌜args = [pw, gwP, gw.length, t, t / 2, s0, dst] ∧ 1 < 2 ^ w ∧ 0 < t ∧
      (∀ g ∈ gw, g < πw.length ∧ g + t < 2 ^ w) ∧ (∀ b ∈ πw, t / 2 + b < 2 ^ w) ∧
      pw + πw.length < 2 ^ w ∧ gwP + gw.length < 2 ^ w ∧ dst + 2 * gw.length < 2 ^ w⌝ *
    Assn.list pw πw * Assn.list gwP gw * Assn.free dst (2 * gw.length)
  post := fun (πw, gw, t, s0) args v => ⨆ (pw : ℕ) (gwP : ℕ) (dst : ℕ),
    ⌜args = [pw, gwP, gw.length, t, t / 2, s0, dst] ∧ v = 0⌝ *
    Assn.list pw πw * Assn.list gwP gw * Assn.list dst (l108GPairW πw gw t s0)

/-- `l108GPairP` meets `l108GPairPSpec` in time `60 |gw| + 20`. -/
theorem l108GPairP_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108GPairP) :
    Meets w p f ((l108GPairPSpec w).withCost fun x _ => 60 * x.2.1.length + 20) := by
  sep_enter ⟨πw, gw, t, s0⟩ with hw ht hgw hπb hpw hgwP hdst
  sep_apply (show Assn.free dst (2 * gw.length) = Assn.list dst
      (l108GPairW πw (gw.take 0) t s0 ++ List.replicate (2 * (gw.length - 0)) 0) by
    simp [Assn.free, l108GPairW])
  sep_for (fun j (st : ℕ × ℕ × ℕ) => ⟨[pw, gwP, gw.length, t, t / 2, s0, dst, j, st.1, st.2.1,
      st.2.2],
    j ≤ gw.length, 45 * (gw.length - j) + 2,
    [Assn.list pw πw, Assn.list gwP gw,
      Assn.list dst (l108GPairW πw (gw.take j) t s0 ++
        List.replicate (2 * (gw.length - j)) 0)]⟩) with ⟨g0, a0, b0⟩
  · obtain ⟨hg1, hg2⟩ := hgw _ (List.getElem_mem hhi)
    have hb' : t / 2 + πw[gw[j]] < 2 ^ w := hπb _ (List.getElem_mem _)
    have hpl : (l108GPairW πw (gw.take j) t s0).length = j + j := by
      rw [l108GPairW_length, List.length_take]; wr_omega
    have hnext := l108_set2 hpl (2 * (gw.length - (j + 1))) ((gw[j] + t - s0) % t)
      (t / 2 + πw[gw[j]] - s0)
    rw [show 2 * (gw.length - (j + 1)) + 2 = 2 * (gw.length - j) by wr_omega] at hnext
    have htk := l108GPairW_take_succ πw gw t s0 j hhi
    rw [List.getD_eq_getElem _ _ hg1] at htk
    sep_run
    rw [htk, ← hnext]
    subst_vars
    rfl
  · sep_apply (show Assn.list dst (l108GPairW πw (gw.take gw.length) t s0 ++
        List.replicate (2 * (gw.length - gw.length)) 0) = Assn.list dst (l108GPairW πw gw t s0) by
      rw [List.take_length, Nat.sub_self, Nat.mul_zero, List.replicate_zero, List.append_nil])
    sep_run

/-! ## Marking the chosen gap radial paths -/

/-- A table of `t` words: `0` at the places in `vs`, and `1` elsewhere. -/
def l108MarkL (t : ℕ) (vs : List ℕ) : List ℕ :=
  List.ofFn fun k : Fin t => if k.1 ∈ vs then 0 else 1

@[sep_len] theorem l108MarkL_length (t : ℕ) (vs : List ℕ) : (l108MarkL t vs).length = t := by
  simp [l108MarkL]

theorem l108MarkL_nil (t : ℕ) : l108MarkL t [] = List.replicate t 1 := by
  apply List.ext_getElem <;> simp [l108MarkL]

theorem l108MarkL_set {t v : ℕ} (vs : List ℕ) :
    (l108MarkL t vs).set v 0 = l108MarkL t (vs ++ [v]) := by
  apply List.ext_getElem
  · simp [l108MarkL]
  · intro k h1 h2
    simp only [List.getElem_set, l108MarkL, List.getElem_ofFn, List.mem_append, List.mem_singleton]
    by_cases hk : v = k
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      by_cases hm : k ∈ vs
      · simp [hm]
      · simp [hm, Ne.symm hk]

/-- The places of `0` in the table are the places in `vs` below `t`, in order. -/
theorem l108Zeros_markL (t : ℕ) (vs : List ℕ) :
    l108Zeros (l108MarkL t vs) t = (List.range t).filter fun k => decide (k ∈ vs) := by
  unfold l108Zeros
  apply List.filter_congr
  intro k hk
  rw [List.mem_range] at hk
  rw [List.getD_eq_getElem _ _ (by rw [l108MarkL_length]; exact hk)]
  simp only [l108MarkL, List.getElem_ofFn]
  by_cases hm : k ∈ vs <;> simp [hm]

/-- The test of a place: strictly between `lo` and `hi`. -/
abbrev L108Between (lo hi v : ℕ) : Bool := decide (lo < v ∧ v < hi)

/-- Mark the places `base + i` for `i < n` that lie strictly between `lo` and `hi`. -/
wram_def l108MarkR (mk, base, n, lo, hi) {
  for i in 0 .. n {
    v := base + i
    if lo < v {
      if v < hi {
        mem[mk + v] := 0
      }
    }
  }
  return 0
}

/-- `l108MarkR` adds the places `base + i` between `lo` and `hi` to the marks. -/
def l108MarkRSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (vs, t, base, n, lo, hi) args => ⨆ mk : ℕ,
    ⌜args = [mk, base, n, lo, hi] ∧ 1 < 2 ^ w ∧ hi ≤ t ∧ base + n < 2 ^ w ∧ mk + t < 2 ^ w⌝ *
    Assn.list mk (l108MarkL t vs)
  post := fun (vs, t, base, n, lo, hi) args v => ⨆ mk : ℕ,
    ⌜args = [mk, base, n, lo, hi] ∧ v = 0⌝ *
    Assn.list mk (l108MarkL t (vs ++ ((List.range n).map (base + ·)).filter (L108Between lo hi)))

/-- `l108MarkR` meets `l108MarkRSpec` in time `30 n + 20`. -/
theorem l108MarkR_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108MarkR) :
    Meets w p f ((l108MarkRSpec w).withCost fun x _ => 30 * x.2.2.2.1 + 20) := by
  sep_enter ⟨vs, t, base, n, lo, hi⟩ with hw hht hb hmk
  sep_apply (show Assn.list mk (l108MarkL t vs) = Assn.list mk (l108MarkL t
    (vs ++ ((List.range 0).map (base + ·)).filter (L108Between lo hi))) by simp)
  sep_for (fun i (v : ℕ) => ⟨[mk, base, n, lo, hi, i, v],
    i ≤ n, 20 * (n - i) + 2,
    [Assn.list mk (l108MarkL t (vs ++ ((List.range i).map (base + ·)).filter
      (L108Between lo hi)))]⟩) with v0
  · have hstep : ((List.range (i + 1)).map (base + ·)).filter (L108Between lo hi) =
        ((List.range i).map (base + ·)).filter (L108Between lo hi) ++
          if L108Between lo hi (base + i) then [base + i] else [] := by
      rw [List.range_succ, List.map_append, List.filter_append]
      by_cases hc : L108Between lo hi (base + i) <;> simp [hc]
    rw [hstep]
    sep_run
    · have hc : L108Between lo hi (base + i) = true := by simp [L108Between]; wr_omega
      simp only [hc, ↓reduceIte, ← List.append_assoc]
      exact l108MarkL_set _
    all_goals
      have hc : L108Between lo hi (base + i) = false := by simp [L108Between]; wr_omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  · sep_run

/-- Mark the words of the list at `aP` that lie strictly between `lo` and `hi`. -/
wram_def l108MarkA (mk, aP, n, lo, hi) {
  for j in 0 .. n {
    v := mem[aP + j]
    if lo < v {
      if v < hi {
        mem[mk + v] := 0
      }
    }
  }
  return 0
}

/-- `l108MarkA` adds the words of `as` between `lo` and `hi` to the marks. -/
def l108MarkASpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (vs, t, as, lo, hi) args => ⨆ (mk : ℕ) (aP : ℕ),
    ⌜args = [mk, aP, as.length, lo, hi] ∧ 1 < 2 ^ w ∧ hi ≤ t ∧ aP + as.length < 2 ^ w ∧
      mk + t < 2 ^ w⌝ *
    Assn.list mk (l108MarkL t vs) * Assn.list aP as
  post := fun (vs, t, as, lo, hi) args v => ⨆ (mk : ℕ) (aP : ℕ),
    ⌜args = [mk, aP, as.length, lo, hi] ∧ v = 0⌝ *
    Assn.list mk (l108MarkL t (vs ++ as.filter (L108Between lo hi))) * Assn.list aP as

/-- `l108MarkA` meets `l108MarkASpec` in time `30 |as| + 20`. -/
theorem l108MarkA_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108MarkA) :
    Meets w p f ((l108MarkASpec w).withCost fun x _ => 30 * x.2.2.1.length + 20) := by
  sep_enter ⟨vs, t, as, lo, hi⟩ with hw hht haP hmk
  sep_apply (show Assn.list mk (l108MarkL t vs) = Assn.list mk (l108MarkL t
    (vs ++ (as.take 0).filter (L108Between lo hi))) by simp)
  sep_for (fun j (v : ℕ) => ⟨[mk, aP, as.length, lo, hi, j, v],
    j ≤ as.length, 20 * (as.length - j) + 2,
    [Assn.list mk (l108MarkL t (vs ++ (as.take j).filter (L108Between lo hi))), Assn.list aP as]⟩)
    with v0
  · have hstep : (as.take (j + 1)).filter (L108Between lo hi) =
        (as.take j).filter (L108Between lo hi) ++
          if L108Between lo hi as[j] then [as[j]] else [] := by
      rw [List.take_succ_eq_append_getElem hhi, List.filter_append]
      by_cases hc : L108Between lo hi as[j] <;> simp [hc]
    rw [hstep]
    sep_run
    · have hc : L108Between lo hi as[j] = true := by simp [L108Between]; wr_omega
      simp only [hc, ↓reduceIte, ← List.append_assoc]
      exact l108MarkL_set _
    all_goals
      have hc : L108Between lo hi as[j] = false := by simp [L108Between]; wr_omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  · sep_apply (show Assn.list mk (l108MarkL t (vs ++ (as.take as.length).filter
        (L108Between lo hi))) = Assn.list mk (l108MarkL t (vs ++ as.filter (L108Between lo hi))) by
      rw [List.take_length])
    sep_run

/-- The marked places of one gap: the places `k < t` among the red legs `rb + i`, the blue legs
`bb + j` (`i, j < x`) and the words `gp` that lie strictly between `lo` and `hi`. -/
def l108GapList (t lo hi rb bb x : ℕ) (gp : List ℕ) : List ℕ :=
  (List.range t).filter fun k => decide (k ∈
    ((List.range x).map (rb + ·)).filter (L108Between lo hi) ++
      ((List.range x).map (bb + ·)).filter (L108Between lo hi) ++ gp.filter (L108Between lo hi))

theorem l108GapList_def (t lo hi rb bb x : ℕ) (gp : List ℕ) :
    (List.range t).filter (fun k => decide (k ∈
      ((List.range x).map (rb + ·)).filter (L108Between lo hi) ++
        ((List.range x).map (bb + ·)).filter (L108Between lo hi) ++
          gp.filter (L108Between lo hi))) = l108GapList t lo hi rb bb x gp := rfl

/-- The chosen gap radial paths of one gap: mark the red legs, the blue legs and the ends of the
guards that lie strictly between `lo` and `hi` in a table at `mk`, and list the marked places at
`dst`. -/
wram_def l108GapP (fillP markRP markAP colP : ℕ) (mk, t, lo, hi, rb, bb, x, gpP, gpn, dst) {
  z0 := fillP(mk, t, 1)
  z1 := markRP(mk, rb, x, lo, hi)
  z2 := markRP(mk, bb, x, lo, hi)
  z3 := markAP(mk, gpP, gpn, lo, hi)
  n := colP(mk, t, dst)
  return n
}

/-- The table of `l108GapP` at the end: the places of the gap are marked `0`. -/
def l108GapMk (t lo hi rb bb x : ℕ) (gp : List ℕ) : List ℕ :=
  l108MarkL t ([] ++ ((List.range x).map (rb + ·)).filter (L108Between lo hi) ++
    ((List.range x).map (bb + ·)).filter (L108Between lo hi) ++ gp.filter (L108Between lo hi))

/-- `l108GapP` writes `l108GapList` at `dst` and returns its length. The table of `t` words at `mk`
is scratch: it may hold any words before, and holds `l108GapMk` after. -/
def l108GapPSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (t, lo, hi, rb, bb, x, gp) args => ⨆ (mk : ℕ) (gpP : ℕ) (dst : ℕ) (ms : List ℕ),
    ⌜args = [mk, t, lo, hi, rb, bb, x, gpP, gp.length, dst] ∧ 1 < 2 ^ w ∧ hi ≤ t ∧
      ms.length = t ∧ rb + x < 2 ^ w ∧ bb + x < 2 ^ w ∧ mk + t < 2 ^ w ∧
      gpP + gp.length < 2 ^ w ∧ dst + t < 2 ^ w⌝ *
    Assn.list mk ms * Assn.list gpP gp * Assn.free dst t
  post := fun (t, lo, hi, rb, bb, x, gp) args v => ⨆ (mk : ℕ) (gpP : ℕ) (dst : ℕ),
    ⌜args = [mk, t, lo, hi, rb, bb, x, gpP, gp.length, dst] ∧
      v = (l108GapList t lo hi rb bb x gp).length⌝ *
    Assn.list mk (l108GapMk t lo hi rb bb x gp) * Assn.list gpP gp *
    Assn.list dst (l108GapList t lo hi rb bb x gp) *
    Assn.free (dst + (l108GapList t lo hi rb bb x gp).length)
      (t - (l108GapList t lo hi rb bb x gp).length)

/-- `l108GapP` meets `l108GapPSpec` in time `50 t + 60 x + 30 |gp| + 150`, when its procedures
are `fill`, `l108MarkR`, `l108MarkA` and `l108Collect`. -/
theorem l108GapP_meets {w : ℕ} {p : Program} {f fillP markRP markAP colP : ℕ}
    (hp : p.procs[f]? = some (l108GapP fillP markRP markAP colP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hmarkR : Meets w p markRP ((l108MarkRSpec w).withCost fun x _ => 30 * x.2.2.2.1 + 20))
    (hmarkA : Meets w p markAP ((l108MarkASpec w).withCost fun x _ => 30 * x.2.2.1.length + 20))
    (hcol : Meets w p colP ((l108CollectSpec w).withCost fun us _ => 30 * us.length + 20)) :
    Meets w p f ((l108GapPSpec w).withCost fun x _ =>
      50 * x.1 + 60 * x.2.2.2.2.2.1 + 30 * x.2.2.2.2.2.2.length + 150) := by
  sep_enter ⟨t, lo, hi, rb, bb, x, gp⟩ with hw hht hms hrb hbb hmk hgpP hdst
  sep_step from (ms, 1)
  rw [hms, ← l108MarkL_nil]
  sep_step from (([] : List ℕ), t, rb, x, lo, hi)
  sep_step from (([] : List ℕ) ++ ((List.range x).map (rb + ·)).filter (L108Between lo hi),
    t, bb, x, lo, hi)
  sep_step from (([] : List ℕ) ++ ((List.range x).map (rb + ·)).filter (L108Between lo hi) ++
    ((List.range x).map (bb + ·)).filter (L108Between lo hi), t, gp, lo, hi)
  sep_apply (show Assn.free dst t = Assn.free dst (l108MarkL t ([] ++
    ((List.range x).map (rb + ·)).filter (L108Between lo hi) ++
    ((List.range x).map (bb + ·)).filter (L108Between lo hi) ++
    gp.filter (L108Between lo hi))).length by rw [l108MarkL_length])
  sep_step from (l108MarkL t ([] ++ ((List.range x).map (rb + ·)).filter (L108Between lo hi) ++
    ((List.range x).map (bb + ·)).filter (L108Between lo hi) ++ gp.filter (L108Between lo hi)))
  simp only [l108MarkL_length, l108Zeros_markL, l108GapList_def] at *
  sep_run

/-! ## The gap radial paths of the input as marked places -/

/-- The first rotated red leg of gap `o`. -/
def l108RedBase (t x s0 o : ℕ) : ℕ := if o = 0 then t / 2 - x - (x + s0) else t - (x + s0)

/-- The first rotated blue leg of gap `o`. -/
def l108BlueBase (t x s0 o : ℕ) : ℕ := if o = 0 then t / 2 - (x + s0) else t - x - (x + s0)

/-- The chosen gap radial paths of gap `o` are the marked places of `l108GapP` for the two ends of
the gap, the first legs, and the radial path pairs of the guards. -/
theorem l108GapW_eq (πw sw gw : List ℕ) {t x : ℕ} (r o : ℕ) (ht : 2 ∣ t)
    (hs : 2 * x + sw.getD 0 0 ≤ t / 2) :
    l108GapW πw sw gw t x r o = l108GapList t (l108GapLo πw sw t r o) (l108GapHi πw sw t r o)
      (l108RedBase t x (sw.getD 0 0) o) (l108BlueBase t x (sw.getD 0 0) o) x
      (l108GPairW πw gw t (sw.getD 0 0)) := by
  have hred : l108RedLegW t x (sw.getD 0 0) o =
      (List.range x).map (l108RedBase t x (sw.getD 0 0) o + ·) := by
    unfold l108RedLegW l108RedBase
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    by_cases ho : o = 0 <;> simp only [ho, ↓reduceIte] <;> wr_omega
  have hblue : l108BlueLegW t x (sw.getD 0 0) o =
      (List.range x).map (l108BlueBase t x (sw.getD 0 0) o + ·) := by
    unfold l108BlueLegW l108BlueBase
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    by_cases ho : o = 0 <;> simp only [ho, ↓reduceIte] <;> wr_omega
  unfold l108GapW l108GapList
  apply List.filter_congr
  intro k _
  simp only [L108GapCand, hred, hblue, List.mem_append, List.mem_filter, L108Between,
    decide_eq_true_eq]
  exact decide_eq_decide.mpr (by tauto)

end

end MinorDecomp
