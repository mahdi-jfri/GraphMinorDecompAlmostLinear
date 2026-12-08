module

public import MinorDecomp.Nest.Lemma108Legs
public import MinorDecomp.Nest.Lemma108Scan
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The red legs of a gap and their targets (a step of `splitEntry`, the program)

The fan network of side `o` has the edges of the region at level `2x` and the
edges of the red legs of gap `o` (`Drawn.redE`). Its targets are the first vertices of these legs
on the boundary cycle `D_{2x}` (`Drawn.Tg`). A gap radial path of `o` is a red leg when its number
`g` in the rotated cylinder lies in a range of `x` numbers: `g % t` is in `[lo, lo + x)`. (As
`g < t`, this is `g` itself. The test `g % t` keeps the sums of the program below `2 ^ w`.)

`l108RedLegs` reads the gap radial paths as `l108Legs` (`Lemma108Legs.lean`) does. For each red leg
it puts `1` at its edges in the edge mask, and `1` in the target mask at its first vertex with a
word other than `0` in the mask of the region at level `2x` (found by `l108Scan1`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The first vertex of `P` with a word other than `0` in `R`, plus one, or `0` when there is
none. -/
def l108First (P R : List ℕ) : ℕ := ((P.find? fun v => R.getD v 0 != 0).map (· + 1)).getD 0

/-- An answer of the scan with the test "the word in `R` is not `0`" is `l108First P R`. The test
is `l108Hit R [] 0`, since every word of the empty list is `0`. -/
theorem l108_scan_first {P R : List ℕ} {r : ℕ} (h : L108ScanAns P R [] 0 r) :
    r = l108First P R := by
  have hit : ∀ v, l108Hit R [] 0 v ↔ (R.getD v 0 != 0) = true := by
    intro v; simp [l108Hit]
  unfold l108First
  rcases h with ⟨rfl, hno⟩ | ⟨j, hj, hh, hmin, rfl⟩
  · rw [List.find?_eq_none.mpr]
    · rfl
    · intro v hv hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact hno i hi (by rw [List.getD_eq_getElem _ _ hi]; exact (hit _).mpr hp)
  · rw [List.find?_eq_some_iff_getElem.mpr ⟨?_, j, hj, ?_, fun i hi => ?_⟩]
    · rfl
    · exact (hit _).mp hh
    · rw [List.getD_eq_getElem _ _ hj]
    · have h1 := hmin i hi
      rw [hit, List.getD_eq_getElem P 0 (show i < P.length by wr_omega)] at h1
      simpa using h1

/-- Walk forward along the `L` words from word `off` of the list at `pv`. Return `v + 1` for the
first word `v` with `mem[rx + v] ≠ 0`, or `0` when there is none. -/
wram_def l108Scan1 (pv, off, L, rx) {
  for j in 0 .. L {
    v := mem[pv + off + j]
    a := mem[rx + v]
    if 0 < a {
      return v + 1
    }
  }
  return 0
}

/-- `l108Scan1` returns an answer of the scan of the slice with the test `l108Hit RX [] 0`. -/
def l108Scan1Spec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (W, off, L, RX) args => ⨆ (pv : ℕ) (rx : ℕ),
    ⌜args = [pv, off, L, rx] ∧ 1 < 2 ^ w ∧ off + L ≤ W.length ∧
      pv + W.length < 2 ^ w ∧ rx + RX.length < 2 ^ w ∧
      ∀ v ∈ l108Win W off L, v < RX.length⌝ *
    Assn.list pv W * Assn.list rx RX
  post := fun (W, off, L, RX) args r => ⨆ (pv : ℕ) (rx : ℕ),
    ⌜args = [pv, off, L, rx] ∧ L108ScanAns (l108Win W off L) RX [] 0 r⌝ *
    Assn.list pv W * Assn.list rx RX

/-- `l108Scan1` meets `l108Scan1Spec` in time `50 L + 20`. -/
theorem l108Scan1_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108Scan1) :
    Meets w p f ((l108Scan1Spec w).withCost fun x _ => 50 * x.2.2.1 + 20) := by
  sep_enter ⟨W, off, L, RX⟩ with hw hoff hpv hrx hP
  have hPl := l108Win_length hoff
  sep_for (fun j (st : ℕ × ℕ) =>
    ⟨[pv, off, L, rx, j, st.1, st.2],
    j ≤ L ∧ ∀ i < j, ¬ l108Hit RX [] 0 ((l108Win W off L).getD i 0),
    40 * (L - j) + 5, [Assn.list pv W, Assn.list rx RX]⟩)
    with ⟨v0, a0⟩
  · have hm0 : W[off + j]'(by wr_omega) ∈ l108Win W off L := by
      rw [← l108Win_getD hhi hoff, List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem _
    have hr0 := hP _ hm0
    have e : (l108Win W off L).getD j 0 = W[off + j]'(by wr_omega) := l108Win_getD hhi hoff
    have hx := List.getD_eq_getElem RX 0 hr0
    sep_run
    all_goals subst hv
    all_goals first
      | exact l108_scan_hit (by rw [hPl]; exact hhi) hinv_1
          (by unfold l108Hit; rw [e, hx]; exact ⟨by wr_omega, by simp⟩) (by rw [e])
      | exact l108_scan_miss hinv_1 (by unfold l108Hit; rw [e, hx]; exact fun h => h.1 (by wr_omega))
  · sep_run
    exact Or.inl ⟨rfl, by rw [hPl]; exact hinv_1⟩

/-- A gap radial path with number `g` of `t` radial paths is a red leg: `g % t` lies in
`[lo, lo + xx)`. -/
def l108IsRed (g t lo xx : ℕ) : Prop := lo ≤ g % t ∧ g % t < lo + xx

instance (g t lo xx : ℕ) : Decidable (l108IsRed g t lo xx) := by
  unfold l108IsRed; infer_instance

/-- The input of `l108RedLegs`: the two lists of words and the offsets as for `l108Legs`, the
number `t` of radial paths, the range `[lo, lo + xx)` of the red legs, the mask `R2` of the
region at level `2x`, and the masks `ME` of the edges and `MT` of the targets. -/
structure L108RedArg where
  /-- The words of the input of Lemma 10.7. -/
  IW : List ℕ
  /-- The words of the drawing. -/
  DW : List ℕ
  /-- The start of the gap radial paths in `IW`. -/
  g0 : ℕ
  /-- The start of the cuts in `DW`. -/
  c0 : ℕ
  /-- The start of the cylinder in `IW`. -/
  cy : ℕ
  /-- The start of the vertex starts of the radial paths in `IW`. -/
  bv : ℕ
  /-- The start of the edge starts of the radial paths in `IW`. -/
  be : ℕ
  /-- The number of gap radial paths. -/
  nk : ℕ
  /-- The number of radial paths. -/
  t : ℕ
  /-- The first number of a red leg. -/
  lo : ℕ
  /-- The number of red legs. -/
  xx : ℕ
  /-- The mask of the region at level `2x`. -/
  R2 : List ℕ
  /-- The edge mask. -/
  ME : List ℕ
  /-- The target mask. -/
  MT : List ℕ

namespace L108RedArg

variable (a : L108RedArg)

/-- Leg `k` is red. -/
def red (k : ℕ) : Prop := l108IsRed (a.IW.getD (a.g0 + k) 0) a.t a.lo a.xx

instance (k : ℕ) : Decidable (a.red k) := by unfold red; infer_instance

/-- The edges of leg `k` when it is red. -/
def redE (k : ℕ) : List ℕ := if a.red k then l108LegE a.IW a.DW a.g0 a.c0 a.cy a.be k else []

/-- The first hit of leg `k` (plus one), as `l108Scan1` finds it. -/
def hit (k : ℕ) : ℕ := l108First (l108LegV a.IW a.DW a.g0 a.c0 a.cy a.bv k) a.R2

/-- The target of leg `k` when it is red and has a hit. -/
def redT (k : ℕ) : List ℕ := if a.red k ∧ a.hit k ≠ 0 then [a.hit k - 1] else []

/-- The time of the first `k` legs. -/
def cost (k : ℕ) : ℕ := ((List.range k).map fun k => 100 * a.DW.getD (a.c0 + k) 0 + 250).sum

theorem cost_succ (k : ℕ) :
    a.cost (k + 1) = a.cost k + (100 * a.DW.getD (a.c0 + k) 0 + 250) := by
  unfold cost
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem flatE_succ (k : ℕ) :
    (List.range (k + 1)).flatMap a.redE = (List.range k).flatMap a.redE ++ a.redE k := by
  rw [List.range_succ, List.flatMap_append]; simp

theorem flatT_succ (k : ℕ) :
    (List.range (k + 1)).flatMap a.redT = (List.range k).flatMap a.redT ++ a.redT k := by
  rw [List.range_succ, List.flatMap_append]; simp

theorem cost_mono {k l : ℕ} (h : k ≤ l) : a.cost k ≤ a.cost l := by
  induction l with
  | zero => rw [Nat.le_zero.mp h]
  | succ l ih =>
    rcases Nat.lt_or_ge k (l + 1) with hk | hk
    · rw [cost_succ]; have := ih (by wr_omega); wr_omega
    · rw [show k = l + 1 by wr_omega]

end L108RedArg

/-- For each red leg of the `nk` gap radial paths: put `1` at its edges in the mask at `mkE`, and
`1` at its first vertex in the region at level `2x` in the mask at `mT`. -/
wram_def l108RedLegs (segP scanP : ℕ)
    (iw, dw, g0, c0, cy, bv, be, nk, t, lo, xx, r2, mkE, mT) {
  for k in 0 .. nk {
    g := mem[iw + g0 + k]
    a := g % t
    if lo < a + 1 {
      if a < lo + xx {
        c := mem[dw + c0 + k]
        es := mem[iw + be + g]
        z := segP(iw, cy + es, c, mkE, 1)
        vs := mem[iw + bv + g]
        v := scanP(iw, cy + vs, c + 1, r2)
        if 0 < v {
          mem[mT + (v - 1)] := 1
        }
      }
    }
  }
  return 0
}

/-- `l108RedLegs` puts the edges of the red legs and their targets in the two masks. -/
def l108RedLegsSpec (w : ℕ) : Spec L108RedArg where
  pre a args := ⨆ (iw : ℕ) (dw : ℕ) (r2 : ℕ) (mkE : ℕ) (mT : ℕ),
    ⌜args = [iw, dw, a.g0, a.c0, a.cy, a.bv, a.be, a.nk, a.t, a.lo, a.xx, r2, mkE, mT] ∧
      3 < 2 ^ w ∧ 0 < a.t ∧ a.t < 2 ^ w ∧ a.lo + a.xx < 2 ^ w ∧
      iw + a.IW.length < 2 ^ w ∧ dw + a.DW.length < 2 ^ w ∧ r2 + a.R2.length < 2 ^ w ∧
      mkE + a.ME.length < 2 ^ w ∧ mT + a.MT.length < 2 ^ w ∧ a.MT.length = a.R2.length ∧
      (∀ k < a.nk, L108LegOk a.IW a.DW a.g0 a.c0 a.cy a.bv a.be a.R2 a.ME k)⌝ *
    Assn.list iw a.IW * Assn.list dw a.DW * Assn.list r2 a.R2 * Assn.list mkE a.ME *
    Assn.list mT a.MT
  post a args r := ⨆ (iw : ℕ) (dw : ℕ) (r2 : ℕ) (mkE : ℕ) (mT : ℕ),
    ⌜args = [iw, dw, a.g0, a.c0, a.cy, a.bv, a.be, a.nk, a.t, a.lo, a.xx, r2, mkE, mT] ∧
      r = 0⌝ *
    Assn.list iw a.IW * Assn.list dw a.DW * Assn.list r2 a.R2 *
    Assn.list mkE (l108Put a.ME ((List.range a.nk).flatMap a.redE) 1) *
    Assn.list mT (l108Put a.MT ((List.range a.nk).flatMap a.redT) 1)

set_option maxHeartbeats 2000000 in
/-- `l108RedLegs` meets `l108RedLegsSpec`, with the time of `cost` and a constant. -/
theorem l108RedLegs_meets {w : ℕ} {p : Program} {f segP scanP : ℕ}
    (hp : p.procs[f]? = some (l108RedLegs segP scanP))
    (hseg : Meets w p segP ((l108MarkSegSpec w).withCost fun x _ => 30 * x.2.2.1 + 20))
    (hscan : Meets w p scanP ((l108Scan1Spec w).withCost fun x _ => 50 * x.2.2.1 + 20)) :
    Meets w p f ((l108RedLegsSpec w).withCost fun a _ => a.cost a.nk + 9 * a.nk + 20) := by
  sep_enter ⟨IW, DW, g0, c0, cy, bv, be, nk, t, lo, xx, R2, ME, MT⟩
    with hw ht ht' hlo hiw hdw hr2 hmkE hmT hMT hok
  wr_set a : L108RedArg := ⟨IW, DW, g0, c0, cy, bv, be, nk, t, lo, xx, R2, ME, MT⟩ with ha
  sep_apply (show Assn.list mkE ME = Assn.list mkE
      (l108Put ME ((List.range 0).flatMap a.redE) 1) by simp [l108Put_nil])
  sep_apply (show Assn.list mT MT = Assn.list mT
      (l108Put MT ((List.range 0).flatMap a.redT) 1) by simp [l108Put_nil])
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[iw, dw, g0, c0, cy, bv, be, nk, t, lo, xx, r2, mkE, mT, k, st.1, st.2.1, st.2.2.1,
      st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
    k ≤ nk, (a.cost nk : ℤ) - a.cost k + 2,
    [Assn.list iw IW, Assn.list dw DW, Assn.list r2 R2,
      Assn.list mkE (l108Put ME ((List.range k).flatMap a.redE) 1),
      Assn.list mT (l108Put MT ((List.range k).flatMap a.redT) 1)]⟩)
    with ⟨g1, a1, c1, es1, z1, vs1, v1⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hok k hhi
    have hcs : a.cost (k + 1) = a.cost k + (100 * DW.getD (c0 + k) 0 + 250) := a.cost_succ k
    have hmo := a.cost_mono (show k + 1 ≤ nk by wr_omega)
    have hEl : ∀ i < DW.getD (c0 + k) 0, IW.getD (cy + IW.getD (be + IW.getD (g0 + k) 0) 0 + i) 0
        < (l108Put ME ((List.range k).flatMap a.redE) 1).length := by
      rw [l108Put_length]; exact h8
    have hsl : ∀ v ∈ l108Win IW (cy + IW.getD (bv + IW.getD (g0 + k) 0) 0)
        (DW.getD (c0 + k) 0 + 1), v < R2.length := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      have hi' : i < DW.getD (c0 + k) 0 + 1 := by rw [l108Win_length h5] at hi; exact hi
      have e := l108Win_getD hi' h5
      rw [List.getD_eq_getElem _ _ hi] at e
      rw [e, ← List.getD_eq_getElem IW 0]
      exact h7 i hi'
    have hred : a.red k ↔ lo ≤ IW.getD (g0 + k) 0 % t ∧ IW.getD (g0 + k) 0 % t < lo + xx :=
      Iff.rfl
    have hEn : ¬ a.red k → a.redE k = [] := fun h => by simp [L108RedArg.redE, h]
    have hTn : ¬ a.red k → a.redT k = [] := fun h => by simp [L108RedArg.redT, h]
    sep_step
    simp only [← List.getD_eq_getElem _ 0] at hg
    subst hg
    sep_step
    have hat : a_1 < t := by rw [ha_1]; exact Nat.mod_lt _ ht
    sep_step
    · sep_step
      · have hr : a.red k := hred.mpr ⟨by wr_omega, by wr_omega⟩
        sep_step
        sep_step
        simp only [← List.getD_eq_getElem _ 0] at hc hes
        subst hc hes
        sep_step from (IW, cy + IW.getD (be + IW.getD (g0 + k) 0) 0, DW.getD (c0 + k) 0,
          l108Put ME ((List.range k).flatMap a.redE) 1, 1)
        sep_step
        simp only [← List.getD_eq_getElem _ 0] at hvs
        subst hvs
        sep_step from (IW, cy + IW.getD (bv + IW.getD (g0 + k) 0) 0, DW.getD (c0 + k) 0 + 1, R2)
        have hvh : v = a.hit k := l108_scan_first h
        have hvb : 0 < v → v - 1 < (l108Put MT ((List.range k).flatMap a.redT) 1).length := by
          intro hv0
          rw [l108Put_length, hMT]
          rcases h with ⟨rfl, _⟩ | ⟨j, hj, -, -, rfl⟩
          · wr_omega
          · rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj]
            exact hsl _ (List.getElem_mem _)
        have eE : a.redE k = (IW.drop (cy + IW.getD (be + IW.getD (g0 + k) 0) 0)).take
            (DW.getD (c0 + k) 0) := by
          unfold L108RedArg.redE; rw [ite_eq_left hr]; rfl
        sep_step
        · have := hvb (by assumption)
          have eT : a.redT k = [v - 1] := by
            unfold L108RedArg.redT; rw [ite_eq_left ⟨hr, by wr_omega⟩, ← hvh]
          sep_run
          · rw [l108Put_put, a.flatE_succ, eE]
          · rw [a.flatT_succ, eT, ← l108Put_snoc]
        · have eT : a.redT k = [] := by
            unfold L108RedArg.redT; rw [ite_eq_right (fun h => h.2 (by wr_omega))]
          sep_run
          · rw [l108Put_put, a.flatE_succ, eE]
          · rw [a.flatT_succ, eT, List.append_nil]
      · have hr : ¬ a.red k := fun h => by have := hred.mp h; wr_omega
        sep_run
        · rw [a.flatE_succ, hEn hr, List.append_nil]
        · rw [a.flatT_succ, hTn hr, List.append_nil]
    · have hr : ¬ a.red k := fun h => by have := hred.mp h; wr_omega
      sep_run
      · rw [a.flatE_succ, hEn hr, List.append_nil]
      · rw [a.flatT_succ, hTn hr, List.append_nil]
  · sep_run

end

end MinorDecomp
