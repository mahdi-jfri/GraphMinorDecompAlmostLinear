module

public import MinorDecomp.Torso.MapCompress
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Syntax
public import WordRAM.Std.ListFacts
import WordRAM.Cost.Dominated
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM primitives for linear-time `BaseMap` compression

This file implements and verifies the low-level Word-RAM building blocks used by
`MinorDecomp/Torso/MapCompressAlgo.lean`:

1. `mapSkipDead`: 3-step `t1 ∘ tA` skip over dead flags (`O(1)` time), matching `skipDead`.
2. `mapSpliceEval` + `mapSpliceEdge`: marks the 4 flags of an edge dead and updates `t1` on its
   `≤ 4` surviving `t1`-neighbors (`O(1)` time), bridging directly to `liveGeom_splice_conEdge`
   and `liveGeom_splice_delEdge`.
3. `mapFloodOrbit`: DFS flood fill of one `⟨tA, tB⟩`-orbit (vertex orbit in Pass 1, face orbit in
   Pass 2), setting `vis[x] := 1`, `val[x] := rVal`, and appending all flags of the orbit to queue
   `q`, with amortized `O(1)` credits per newly discovered flag.
4. `mapFillSlice`: assigns `arr[q[p]] := rv` for `p ∈ [lo, hi)` (`O(hi - lo + 1)` time).
5. `mapCompact`: compacts all surviving flags (`dead[z] == 0`) to `0 .. F' - 1` and writes the
   encoded `BaseMap` `M_out.encode` at `outBase`, returning `F'` together with `BaseMap.Iso M M_out`
   (`O(F + 1)` time).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Helper lemmas on lists and `getD` -/

private lemma getD_eq_getElem' {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] :=
  List.getD_eq_getElem l 0 hi

private lemma getD_set_self' {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

private lemma getD_set_ne' {l : List ℕ} {i j v : ℕ} (hne : j ≠ i) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
      List.getElem_set_ne (Ne.symm hne)]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-! ## 1. `mapSkipDead` -/

/-- Follow `t1[u]` and, while the reached flag is marked dead, step along `t1[tA[cur]]` (at most
twice), matching `skipDead tA t1 dead u`. -/
wram_def mapSkipDead (tA, t1, dead, u) {
  c1 := mem[t1 + u]
  if mem[dead + c1] == 0 {
    return c1
  }
  a1 := mem[tA + c1]
  c2 := mem[t1 + a1]
  if mem[dead + c2] == 0 {
    return c2
  }
  a2 := mem[tA + c2]
  return mem[t1 + a2]
}

/-- Specification for `mapSkipDead`. -/
def mapSkipDeadSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (F, tA, t1, dead, u) args => ⨆ (aPtr : ℕ) (t1Ptr : ℕ) (dPtr : ℕ),
    ⌜args = [aPtr, t1Ptr, dPtr, u] ∧
      tA.length = F ∧ t1.length = F ∧ dead.length = F ∧
      u < F ∧ (∀ i < F, tA.getD i 0 < F ∧ t1.getD i 0 < F) ∧ 1 < 2 ^ w⌝ *
    Assn.list aPtr tA * Assn.list t1Ptr t1 * Assn.list dPtr dead
  post := fun (_F, tA, t1, dead, u) args v => ⨆ (aPtr : ℕ) (t1Ptr : ℕ) (dPtr : ℕ),
    ⌜args = [aPtr, t1Ptr, dPtr, u] ∧ v = skipDead tA t1 dead u⌝ *
    Assn.list aPtr tA * Assn.list t1Ptr t1 * Assn.list dPtr dead

theorem mapSkipDead_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mapSkipDead) :
    Meets w p f ((mapSkipDeadSpec w).withCost fun _ _ => 65) := by
  sep_enter ⟨F, tA, t1, dead, u⟩ with htA ht1 hd hu hlt hw
  wr_set v1 := t1.getD u 0
  have hv1_lt : v1 < F := (hlt u hu).2
  have hv1_el : t1[u]'(by wr_omega) = v1 := (getD_eq_getElem' (by wr_omega)).symm
  have hv1_lt' : t1[u]'(by wr_omega) < F := hv1_el.symm ▸ hv1_lt
  sep_step -- c1 := mem[t1 + u]
  sep_step -- if dead[c1] == 0
  · have hd1_eq : dead.getD v1 0 = 0 := by
      have h1 : dead.getD (t1[u]'(by wr_omega)) 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      rwa [hv1_el] at h1
    sep_run
    unfold skipDead
    have hb1 : (dead.getD v1 0 == 0) = true := beq_iff_eq.mpr hd1_eq
    simp only [v1] at hb1 hv1_el ⊢
    rw [hb1]; simp only [↓reduceIte]; exact hv1_el
  · have hd1_ne : dead.getD v1 0 ≠ 0 := by
      have h1 : dead.getD (t1[u]'(by wr_omega)) 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      rwa [hv1_el] at h1
    wr_set va1 := tA.getD v1 0
    have ha1_lt : va1 < F := (hlt v1 hv1_lt).1
    have ha1_el : tA[t1[u]'(by wr_omega)]'(by wr_omega) = va1 := by
      rw [← getD_eq_getElem' (by wr_omega), hv1_el]
    have ha1_lt' : tA[t1[u]'(by wr_omega)]'(by wr_omega) < F := ha1_el.symm ▸ ha1_lt
    wr_set v2 := t1.getD va1 0
    have hv2_lt : v2 < F := (hlt va1 ha1_lt).2
    have hv2_el : t1[tA[t1[u]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) = v2 := by
      rw [← getD_eq_getElem' (by wr_omega), ha1_el]
    have hv2_lt' : t1[tA[t1[u]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) < F := hv2_el.symm ▸ hv2_lt
    sep_step -- skip
    sep_step -- a1 := mem[tA + c1]
    have ha1_v : a1 = va1 := ha1.trans ha1_el
    subst ha1_v
    have hv2_el' : t1[va1]'(by wr_omega) = v2 := (getD_eq_getElem' (by wr_omega)).symm
    have hv2_lt'' : t1[va1]'(by wr_omega) < F := hv2_el'.symm ▸ hv2_lt
    sep_step -- c2 := mem[t1 + a1]
    sep_step -- if dead[c2] == 0
    · have hd2_eq : dead.getD v2 0 = 0 := by
        have h1 : dead.getD (t1[va1]'(by wr_omega)) 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
        rwa [hv2_el'] at h1
      sep_run
      unfold skipDead
      have hb1 : (dead.getD v1 0 == 0) = false := beq_false_of_ne hd1_ne
      have hb2 : (dead.getD v2 0 == 0) = true := beq_iff_eq.mpr hd2_eq
      simp only [v1, va1, v2] at hb1 hb2 hv2_el' ⊢
      rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte, hb2]; exact hv2_el'
    · have hd2_ne : dead.getD v2 0 ≠ 0 := by
        have h1 : dead.getD (t1[va1]'(by wr_omega)) 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
        rwa [hv2_el'] at h1
      wr_set va2 := tA.getD v2 0
      have ha2_lt : va2 < F := (hlt v2 hv2_lt).1
      have ha2_el : tA[t1[va1]'(by wr_omega)]'(by wr_omega) = va2 := by
        rw [← getD_eq_getElem' (by wr_omega), hv2_el']
      have ha2_lt' : tA[t1[va1]'(by wr_omega)]'(by wr_omega) < F := ha2_el.symm ▸ ha2_lt
      sep_step -- skip
      sep_step -- a2 := mem[tA + c2]
      have ha2_v : a2 = va2 := ha2.trans ha2_el
      subst ha2_v
      sep_run
      unfold skipDead
      have hb1 : (dead.getD v1 0 == 0) = false := beq_false_of_ne hd1_ne
      have hb2 : (dead.getD v2 0 == 0) = false := beq_false_of_ne hd2_ne
      have ha2_lt_t1 : va2 < t1.length := by wr_omega
      simp only [v1, va1, v2, va2] at hb1 hb2 ha2_lt_t1 ⊢
      rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte, hb2]
      exact (getD_eq_getElem' ha2_lt_t1).symm

/-! ## 2. `mapSpliceEval`, `mapSpliceWrite`, and `mapSpliceEdge` -/

/-- If `dead[u] == 0`, return `skipDead tA t1 dead u`; otherwise return `0`. -/
wram_def mapSpliceEval (skipP : ℕ) (tA, t1, dead, u) {
  v := 0
  if mem[dead + u] == 0 {
    v := skipP(tA, t1, dead, u)
  }
  return v
}

/-- Specification for `mapSpliceEval`. -/
def mapSpliceEvalSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (F, tA, t1, dead, u) args => ⨆ (aPtr : ℕ) (t1Ptr : ℕ) (dPtr : ℕ),
    ⌜args = [aPtr, t1Ptr, dPtr, u] ∧
      tA.length = F ∧ t1.length = F ∧ dead.length = F ∧
      u < F ∧ (∀ i < F, tA.getD i 0 < F ∧ t1.getD i 0 < F) ∧ 1 < 2 ^ w⌝ *
    Assn.list aPtr tA * Assn.list t1Ptr t1 * Assn.list dPtr dead
  post := fun (_F, tA, t1, dead, u) args v => ⨆ (aPtr : ℕ) (t1Ptr : ℕ) (dPtr : ℕ),
    ⌜args = [aPtr, t1Ptr, dPtr, u] ∧
      v = if dead.getD u 0 = 0 then skipDead tA t1 dead u else 0⌝ *
    Assn.list aPtr tA * Assn.list t1Ptr t1 * Assn.list dPtr dead

theorem mapSpliceEval_meets {w : ℕ} {p : Program} {f skipP : ℕ}
    (hp : p.procs[f]? = some (mapSpliceEval skipP))
    (hskip : Meets w p skipP ((mapSkipDeadSpec w).withCost fun _ _ => 65)) :
    Meets w p f ((mapSpliceEvalSpec w).withCost fun _ _ => 85) := by
  sep_enter ⟨F, tA, t1, dead, u⟩ with htA ht1 hd hu hlt hw
  sep_step -- v := 0
  sep_step -- if dead[u] == 0
  · have hdu : dead.getD u 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
    sep_step from (F, tA, t1, dead, u)
    sep_run
  · have hdu : dead.getD u 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
    sep_run

/-- If `dead[u] == 0`, set `t1[u] := v`. -/
wram_def mapSpliceWrite (t1, dead, u, v) {
  if mem[dead + u] == 0 {
    mem[t1 + u] := v
  }
  return 0
}

/-- Specification for `mapSpliceWrite`. -/
def mapSpliceWriteSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (F, t1, dead, u, v) args => ⨆ (t1Ptr : ℕ) (dPtr : ℕ),
    ⌜args = [t1Ptr, dPtr, u, v] ∧
      t1.length = F ∧ dead.length = F ∧ u < F ∧ v < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list t1Ptr t1 * Assn.list dPtr dead
  post := fun (_F, t1, dead, u, v) args r => ⨆ (t1Ptr : ℕ) (dPtr : ℕ),
    ⌜args = [t1Ptr, dPtr, u, v] ∧ r = 0⌝ *
    Assn.list t1Ptr (if dead.getD u 0 = 0 then t1.set u v else t1) * Assn.list dPtr dead

theorem mapSpliceWrite_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mapSpliceWrite) :
    Meets w p f ((mapSpliceWriteSpec w).withCost fun _ _ => 25) := by
  sep_enter ⟨F, t1, dead, u, v⟩ with ht1 hd hu hv hw
  sep_step
  · have hdu : dead.getD u 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
    sep_run
  · have hdu : dead.getD u 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
    sep_run

/-- Mark the 4 flags of edge `zx` dead and splice `t1` on its `≤ 4` surviving `t1`-neighbors.
`mode = 0` performs edge contraction (`tA = t0`); `mode ≠ 0` performs edge deletion (`tA = t2`). -/
wram_def mapSpliceEdge (evalP writeP : ℕ) (t0, t1, t2, dead, mode, zx) {
  z0 := mem[t0 + zx]
  z2 := mem[t2 + zx]
  z02 := mem[t0 + z2]
  mem[dead + zx] := 1
  mem[dead + z0] := 1
  mem[dead + z2] := 1
  mem[dead + z02] := 1
  tA := t0
  if mode {
    tA := t2
  }
  n0 := mem[t1 + zx]
  n1 := mem[t1 + z0]
  n2 := mem[t1 + z2]
  n3 := mem[t1 + z02]
  v0 := evalP(tA, t1, dead, n0)
  v1 := evalP(tA, t1, dead, n1)
  v2 := evalP(tA, t1, dead, n2)
  v3 := evalP(tA, t1, dead, n3)
  tmp := writeP(t1, dead, n0, v0)
  tmp := writeP(t1, dead, n1, v1)
  tmp := writeP(t1, dead, n2, v2)
  tmp := writeP(t1, dead, n3, v3)
  return 0
}

/-- Input bundle for `mapSpliceEdge`. -/
structure MapSpliceInput where
  F : ℕ
  t0 : List ℕ
  t1 : List ℕ
  t2 : List ℕ
  real : List ℕ
  dead : List ℕ
  M : BaseMap
  mode : ℕ
  x : Fin M.F

/-- Pure updated `t1` list after `mapSpliceEdge`. -/
def spliceT1 (t0 t1 t2 dead : List ℕ) (mode zx : ℕ) : List ℕ :=
  let z0 := t0.getD zx 0
  let z2 := t2.getD zx 0
  let z02 := t0.getD z2 0
  let dead' := markEdgeDead t0 t2 dead zx
  let tA := if mode = 0 then t0 else t2
  let n0 := t1.getD zx 0
  let n1 := t1.getD z0 0
  let n2 := t1.getD z2 0
  let n3 := t1.getD z02 0
  let s0 := if dead'.getD n0 0 = 0 then t1.set n0 (skipDead tA t1 dead' n0) else t1
  let s1 := if dead'.getD n1 0 = 0 then s0.set n1 (skipDead tA t1 dead' n1) else s0
  let s2 := if dead'.getD n2 0 = 0 then s1.set n2 (skipDead tA t1 dead' n2) else s1
  if dead'.getD n3 0 = 0 then s2.set n3 (skipDead tA t1 dead' n3) else s2

/-- In any `LiveGeom` of a closed map, `spliceT1` agrees with `skipDead` on every surviving flag. -/
theorem spliceT1_spec {F : ℕ} {t0 t1 t2 real dead : List ℕ} {M : BaseMap}
    (hM : M.IsClosed) (lg : LiveGeom F t0 t1 t2 real dead M) (x : Fin M.F) (mode : ℕ) :
    let zx := (lg.equiv x).1.1
    let dead' := markEdgeDead t0 t2 dead zx
    let tA := if mode = 0 then t0 else t2
    let t1' := spliceT1 t0 t1 t2 dead mode zx
    t1'.length = F ∧
    (∀ z : Fin F, dead'.getD z.1 0 = 0 → t1'.getD z.1 0 = skipDead tA t1 dead' z.1) := by
  intro zx dead' tA t1'
  have hlen : t1'.length = F := by
    simp only [t1', spliceT1]
    split_ifs <;> simp [lg.len_t1]
  refine ⟨hlen, fun z hz => ?_⟩
  obtain ⟨_, hdead'_z, hdead'_i⟩ := markEdgeDead_spec hM lg x
  obtain ⟨hdz, _⟩ := (hdead'_z z).mp hz
  wr_set i := lg.equiv.symm ⟨z, hdz⟩
  have hz_eq : (lg.equiv i).1.1 = z.1 := by simp [i]
  have h0 : t0.getD zx 0 = (lg.equiv (M.t0 x)).1.1 := (lg.map_t0 x).symm
  have h2 : t2.getD zx 0 = (lg.equiv (M.t2 x)).1.1 := (lg.map_t2 x).symm
  have h02 : t0.getD (t2.getD zx 0) 0 = (lg.equiv (M.t0 (M.t2 x))).1.1 := by
    rw [h2]; exact (lg.map_t0 (M.t2 x)).symm
  have hn0 : t1.getD zx 0 = (lg.equiv (M.t1 x)).1.1 := (lg.map_t1 x).symm
  have hn1 : t1.getD (t0.getD zx 0) 0 = (lg.equiv (M.t1 (M.t0 x))).1.1 := by
    rw [h0]; exact (lg.map_t1 (M.t0 x)).symm
  have hn2 : t1.getD (t2.getD zx 0) 0 = (lg.equiv (M.t1 (M.t2 x))).1.1 := by
    rw [h2]; exact (lg.map_t1 (M.t2 x)).symm
  have hn3 : t1.getD (t0.getD (t2.getD zx 0) 0) 0 = (lg.equiv (M.t1 (M.t0 (M.t2 x)))).1.1 := by
    rw [h02]; exact (lg.map_t1 (M.t0 (M.t2 x))).symm
  wr_set n0 := t1.getD zx 0
  wr_set n1 := t1.getD (t0.getD zx 0) 0
  wr_set n2 := t1.getD (t2.getD zx 0) 0
  wr_set n3 := t1.getD (t0.getD (t2.getD zx 0) 0) 0
  have hlt0 : n0 < F := by rw [hn0]; exact (lg.equiv _).1.2
  have hlt1 : n1 < F := by rw [hn1]; exact (lg.equiv _).1.2
  have hlt2 : n2 < F := by rw [hn2]; exact (lg.equiv _).1.2
  have hlt3 : n3 < F := by rw [hn3]; exact (lg.equiv _).1.2
  have ht1_len := lg.len_t1
  dsimp only [t1', spliceT1]
  change (let s0 := if dead'.getD n0 0 = 0 then t1.set n0 (skipDead tA t1 dead' n0) else t1
          let s1 := if dead'.getD n1 0 = 0 then s0.set n1 (skipDead tA t1 dead' n1) else s0
          let s2 := if dead'.getD n2 0 = 0 then s1.set n2 (skipDead tA t1 dead' n2) else s1
          if dead'.getD n3 0 = 0 then s2.set n3 (skipDead tA t1 dead' n3) else s2).getD z.1 0 =
    skipDead tA t1 dead' z.1
  by_cases c3 : z.1 = n3
  · rw [c3] at hz ⊢
    simp only [hz, ↓reduceIte]
    rw [getD_set_self']
    split_ifs <;> simp [ht1_len, hlt3]
  · have step3 : ∀ s2 : List ℕ,
        (if dead'.getD n3 0 = 0 then s2.set n3 (skipDead tA t1 dead' n3) else s2).getD z.1 0 =
        s2.getD z.1 0 := fun s2 => by split_ifs; exact getD_set_ne' c3; rfl
    rw [step3]
    by_cases c2 : z.1 = n2
    · rw [c2] at hz ⊢
      simp only [hz, ↓reduceIte]
      rw [getD_set_self']
      split_ifs <;> simp [ht1_len, hlt2]
    · have step2 : ∀ s1 : List ℕ,
          (if dead'.getD n2 0 = 0 then s1.set n2 (skipDead tA t1 dead' n2) else s1).getD z.1 0 =
          s1.getD z.1 0 := fun s1 => by split_ifs; exact getD_set_ne' c2; rfl
      rw [step2]
      by_cases c1 : z.1 = n1
      · rw [c1] at hz ⊢
        simp only [hz, ↓reduceIte]
        rw [getD_set_self']
        split_ifs <;> simp [ht1_len, hlt1]
      · have step1 : ∀ s0 : List ℕ,
            (if dead'.getD n1 0 = 0 then s0.set n1 (skipDead tA t1 dead' n1) else s0).getD z.1 0 =
            s0.getD z.1 0 := fun s0 => by split_ifs; exact getD_set_ne' c1; rfl
        rw [step1]
        by_cases c0 : z.1 = n0
        · rw [c0] at hz ⊢
          simp only [hz, ↓reduceIte]
          rw [getD_set_self' (by wr_omega)]
        · have step0 : (if dead'.getD n0 0 = 0 then t1.set n0 (skipDead tA t1 dead' n0) else t1).getD z.1 0 =
              t1.getD z.1 0 := by split_ifs; exact getD_set_ne' c0; rfl
          rw [step0]
          have ht1i_ns : ¬ M.SameEdge x (M.t1 i) := by
            rw [M.toMap.sameEdge_iff hM]
            rintro (h | h | h | h)
            · apply c0; rw [← hz_eq, hn0, ← h, hM.t1_t1]
            · apply c1; rw [← hz_eq, hn1, ← h, hM.t1_t1]
            · apply c2; rw [← hz_eq, hn2, ← h, hM.t1_t1]
            · apply c3; rw [← hz_eq, hn3, ← h, hM.t1_t1]
          have hd_t1 : dead'.getD (t1.getD z.1 0) 0 = 0 := by
            rw [← hz_eq, ← lg.map_t1 i]
            exact (hdead'_i (M.t1 i)).mpr ht1i_ns
          unfold skipDead
          rw [ite_eq_left (beq_iff_eq.mpr hd_t1)]

private lemma skipDead_lt {F : ℕ} {tA t1 dead : List ℕ} {u : ℕ}
    (hu : u < F) (hlt : ∀ i < F, tA.getD i 0 < F ∧ t1.getD i 0 < F) :
    skipDead tA t1 dead u < F := by
  unfold skipDead
  have h1 := (hlt u hu).2
  by_cases hc1 : (dead.getD (t1.getD u 0) 0 == 0) = true
  · simp only [hc1, ↓reduceIte]; exact h1
  · simp only [hc1]
    by_cases hc2 : (dead.getD (t1.getD (tA.getD (t1.getD u 0) 0) 0) 0 == 0) = true
    · simp only [hc2, ↓reduceIte]; exact (hlt _ (hlt _ h1).1).2
    · simp only [hc2]; exact (hlt _ (hlt _ (hlt _ (hlt _ h1).1).2).1).2

/-- Specification for `mapSpliceEdge`: takes a `LiveGeom` and returns the spliced `dead'` and `t1'`. -/
def mapSpliceEdgeSpec (w : ℕ) : Spec MapSpliceInput where
  pre := fun s args => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pd : ℕ) (zx : ℕ),
    ⌜args = [p0, p1, p2, pd, s.mode, zx] ∧
      s.M.IsClosed ∧
      (∃ lg : LiveGeom s.F s.t0 s.t1 s.t2 s.real s.dead s.M, zx = (lg.equiv s.x).1.1) ∧
      (∀ i < s.F, s.t0.getD i 0 < s.F ∧ s.t1.getD i 0 < s.F ∧ s.t2.getD i 0 < s.F) ∧
      s.F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list p0 s.t0 * Assn.list p1 s.t1 * Assn.list p2 s.t2 * Assn.list pd s.dead
  post := fun s args r => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pd : ℕ) (zx : ℕ),
    ⌜args = [p0, p1, p2, pd, s.mode, zx] ∧ r = 0⌝ *
    Assn.list p0 s.t0 * Assn.list p1 (spliceT1 s.t0 s.t1 s.t2 s.dead s.mode zx) *
    Assn.list p2 s.t2 * Assn.list pd (markEdgeDead s.t0 s.t2 s.dead zx)

theorem mapSpliceEdge_meets {w : ℕ} {p : Program} {f evalP writeP : ℕ}
    (hp : p.procs[f]? = some (mapSpliceEdge evalP writeP))
    (heval : Meets w p evalP ((mapSpliceEvalSpec w).withCost fun _ _ => 85))
    (hwrite : Meets w p writeP ((mapSpliceWriteSpec w).withCost fun _ _ => 25)) :
    Meets w p f ((mapSpliceEdgeSpec w).withCost fun _ _ => 580) := by
  sep_enter s with hcl hlg hlt hFfit hw
  obtain ⟨lg, rfl⟩ := hlg
  have hF0 := lg.len_t0; have hF1 := lg.len_t1; have hF2 := lg.len_t2; have hFd := lg.len_dead
  wr_set zx := (lg.equiv s.x).1.1
  have hzx_lt : zx < s.F := (lg.equiv s.x).1.2
  have hz0_lt : s.t0.getD zx 0 < s.F := (hlt zx hzx_lt).1
  have hz2_lt : s.t2.getD zx 0 < s.F := (hlt zx hzx_lt).2.2
  have hz02_lt : s.t0.getD (s.t2.getD zx 0) 0 < s.F := (hlt _ hz2_lt).1
  sep_step with hz0_eq; rw [← getD_eq_getElem' (by wr_omega)] at hz0_eq; subst hz0_eq
  sep_step with hz2_eq; rw [← getD_eq_getElem' (by wr_omega)] at hz2_eq; subst hz2_eq
  sep_step with hz02_eq; rw [← getD_eq_getElem' (by wr_omega)] at hz02_eq; subst hz02_eq
  sep_step -- dead[zx] := 1
  sep_step -- dead[z0] := 1
  sep_step -- dead[z2] := 1
  sep_step -- dead[z02] := 1
  wr_set dead' := markEdgeDead s.t0 s.t2 s.dead zx
  have hdead'_len : dead'.length = s.F := by simp [dead', markEdgeDead, hFd]
  have hdead'_eq : (((s.dead.set zx 1).set (s.t0.getD zx 0) 1).set (s.t2.getD zx 0) 1).set
      (s.t0.getD (s.t2.getD zx 0) 0) 1 = dead' := rfl
  rw [hdead'_eq]
  sep_step -- tA := t0
  sep_step -- if mode
  · have hm_ne : s.mode ≠ 0 := hcond
    sep_step -- tA := t2
    sep_step with hn0; rw [← getD_eq_getElem' (by wr_omega)] at hn0; subst hn0
    sep_step with hn1; rw [← getD_eq_getElem' (by wr_omega)] at hn1; subst hn1
    sep_step with hn2; rw [← getD_eq_getElem' (by wr_omega)] at hn2; subst hn2
    sep_step with hn3; rw [← getD_eq_getElem' (by wr_omega)] at hn3; subst hn3
    wr_set n0 := s.t1.getD zx 0
    wr_set n1 := s.t1.getD (s.t0.getD zx 0) 0
    wr_set n2 := s.t1.getD (s.t2.getD zx 0) 0
    wr_set n3 := s.t1.getD (s.t0.getD (s.t2.getD zx 0) 0) 0
    have hn0_lt : n0 < s.F := (hlt zx hzx_lt).2.1
    have hn1_lt : n1 < s.F := (hlt _ hz0_lt).2.1
    have hn2_lt : n2 < s.F := (hlt _ hz2_lt).2.1
    have hn3_lt : n3 < s.F := (hlt _ hz02_lt).2.1
    have ht21 : ∀ i < s.F, s.t2.getD i 0 < s.F ∧ s.t1.getD i 0 < s.F :=
      fun i hi => ⟨(hlt i hi).2.2, (hlt i hi).2.1⟩
    sep_step from (s.F, s.t2, s.t1, dead', n0)
    sep_step from (s.F, s.t2, s.t1, dead', n1)
    sep_step from (s.F, s.t2, s.t1, dead', n2)
    sep_step from (s.F, s.t2, s.t1, dead', n3)
    have hv0_fit : (if dead'.getD n0 0 = 0 then skipDead s.t2 s.t1 dead' n0 else 0) < 2 ^ w := by
      split_ifs; exact (skipDead_lt hn0_lt ht21).trans hFfit; wr_omega
    have hv1_fit : (if dead'.getD n1 0 = 0 then skipDead s.t2 s.t1 dead' n1 else 0) < 2 ^ w := by
      split_ifs; exact (skipDead_lt hn1_lt ht21).trans hFfit; wr_omega
    have hv2_fit : (if dead'.getD n2 0 = 0 then skipDead s.t2 s.t1 dead' n2 else 0) < 2 ^ w := by
      split_ifs; exact (skipDead_lt hn2_lt ht21).trans hFfit; wr_omega
    have hv3_fit : (if dead'.getD n3 0 = 0 then skipDead s.t2 s.t1 dead' n3 else 0) < 2 ^ w := by
      split_ifs; exact (skipDead_lt hn3_lt ht21).trans hFfit; wr_omega
    sep_step from (s.F, s.t1, dead', n0,
      if dead'.getD n0 0 = 0 then skipDead s.t2 s.t1 dead' n0 else 0)
    wr_set s0 := if dead'.getD n0 0 = 0 then s.t1.set n0 (skipDead s.t2 s.t1 dead' n0) else s.t1
    have hs0_eq : (if dead'.getD n0 0 = 0 then
        s.t1.set n0 (if dead'.getD n0 0 = 0 then skipDead s.t2 s.t1 dead' n0 else 0) else s.t1) = s0 := by
      dsimp only [s0]; split_ifs <;> rfl
    rw [hs0_eq]
    have hs0_len : s0.length = s.F := by dsimp only [s0]; split_ifs <;> simp [hF1]
    sep_step from (s.F, s0, dead', n1,
      if dead'.getD n1 0 = 0 then skipDead s.t2 s.t1 dead' n1 else 0)
    wr_set s1 := if dead'.getD n1 0 = 0 then s0.set n1 (skipDead s.t2 s.t1 dead' n1) else s0
    have hs1_eq : (if dead'.getD n1 0 = 0 then
        s0.set n1 (if dead'.getD n1 0 = 0 then skipDead s.t2 s.t1 dead' n1 else 0) else s0) = s1 := by
      dsimp only [s1]; split_ifs <;> rfl
    rw [hs1_eq]
    have hs1_len : s1.length = s.F := by dsimp only [s1]; split_ifs <;> simp [hs0_len]
    sep_step from (s.F, s1, dead', n2,
      if dead'.getD n2 0 = 0 then skipDead s.t2 s.t1 dead' n2 else 0)
    wr_set s2 := if dead'.getD n2 0 = 0 then s1.set n2 (skipDead s.t2 s.t1 dead' n2) else s1
    have hs2_eq : (if dead'.getD n2 0 = 0 then
        s1.set n2 (if dead'.getD n2 0 = 0 then skipDead s.t2 s.t1 dead' n2 else 0) else s1) = s2 := by
      dsimp only [s2]; split_ifs <;> rfl
    rw [hs2_eq]
    have hs2_len : s2.length = s.F := by dsimp only [s2]; split_ifs <;> simp [hs1_len]
    sep_step from (s.F, s2, dead', n3,
      if dead'.getD n3 0 = 0 then skipDead s.t2 s.t1 dead' n3 else 0)
    have hs3_eq : (if dead'.getD n3 0 = 0 then
        s2.set n3 (if dead'.getD n3 0 = 0 then skipDead s.t2 s.t1 dead' n3 else 0) else s2) =
        spliceT1 s.t0 s.t1 s.t2 s.dead s.mode zx := by
      simp only [spliceT1, dead', hm_ne, ↓reduceIte, n0, n1, n2, n3, s2, s1, s0]
      split_ifs <;> rfl
    rw [hs3_eq]
    sep_run
  · have hm_eq : s.mode = 0 := hcond
    sep_step -- skip
    sep_step with hn0; rw [← getD_eq_getElem' (by wr_omega)] at hn0; subst hn0
    sep_step with hn1; rw [← getD_eq_getElem' (by wr_omega)] at hn1; subst hn1
    sep_step with hn2; rw [← getD_eq_getElem' (by wr_omega)] at hn2; subst hn2
    sep_step with hn3; rw [← getD_eq_getElem' (by wr_omega)] at hn3; subst hn3
    wr_set n0 := s.t1.getD zx 0
    wr_set n1 := s.t1.getD (s.t0.getD zx 0) 0
    wr_set n2 := s.t1.getD (s.t2.getD zx 0) 0
    wr_set n3 := s.t1.getD (s.t0.getD (s.t2.getD zx 0) 0) 0
    have hn0_lt : n0 < s.F := (hlt zx hzx_lt).2.1
    have hn1_lt : n1 < s.F := (hlt _ hz0_lt).2.1
    have hn2_lt : n2 < s.F := (hlt _ hz2_lt).2.1
    have hn3_lt : n3 < s.F := (hlt _ hz02_lt).2.1
    have ht01 : ∀ i < s.F, s.t0.getD i 0 < s.F ∧ s.t1.getD i 0 < s.F :=
      fun i hi => ⟨(hlt i hi).1, (hlt i hi).2.1⟩
    sep_step from (s.F, s.t0, s.t1, dead', n0)
    sep_step from (s.F, s.t0, s.t1, dead', n1)
    sep_step from (s.F, s.t0, s.t1, dead', n2)
    sep_step from (s.F, s.t0, s.t1, dead', n3)
    have hv0_fit : (if dead'.getD n0 0 = 0 then skipDead s.t0 s.t1 dead' n0 else 0) < 2 ^ w := by
      split_ifs; exact (skipDead_lt hn0_lt ht01).trans hFfit; wr_omega
    have hv1_fit : (if dead'.getD n1 0 = 0 then skipDead s.t0 s.t1 dead' n1 else 0) < 2 ^ w := by
      split_ifs; exact (skipDead_lt hn1_lt ht01).trans hFfit; wr_omega
    have hv2_fit : (if dead'.getD n2 0 = 0 then skipDead s.t0 s.t1 dead' n2 else 0) < 2 ^ w := by
      split_ifs; exact (skipDead_lt hn2_lt ht01).trans hFfit; wr_omega
    have hv3_fit : (if dead'.getD n3 0 = 0 then skipDead s.t0 s.t1 dead' n3 else 0) < 2 ^ w := by
      split_ifs; exact (skipDead_lt hn3_lt ht01).trans hFfit; wr_omega
    sep_step from (s.F, s.t1, dead', n0,
      if dead'.getD n0 0 = 0 then skipDead s.t0 s.t1 dead' n0 else 0)
    wr_set s0 := if dead'.getD n0 0 = 0 then s.t1.set n0 (skipDead s.t0 s.t1 dead' n0) else s.t1
    have hs0_eq : (if dead'.getD n0 0 = 0 then
        s.t1.set n0 (if dead'.getD n0 0 = 0 then skipDead s.t0 s.t1 dead' n0 else 0) else s.t1) = s0 := by
      dsimp only [s0]; split_ifs <;> rfl
    rw [hs0_eq]
    have hs0_len : s0.length = s.F := by dsimp only [s0]; split_ifs <;> simp [hF1]
    sep_step from (s.F, s0, dead', n1,
      if dead'.getD n1 0 = 0 then skipDead s.t0 s.t1 dead' n1 else 0)
    wr_set s1 := if dead'.getD n1 0 = 0 then s0.set n1 (skipDead s.t0 s.t1 dead' n1) else s0
    have hs1_eq : (if dead'.getD n1 0 = 0 then
        s0.set n1 (if dead'.getD n1 0 = 0 then skipDead s.t0 s.t1 dead' n1 else 0) else s0) = s1 := by
      dsimp only [s1]; split_ifs <;> rfl
    rw [hs1_eq]
    have hs1_len : s1.length = s.F := by dsimp only [s1]; split_ifs <;> simp [hs0_len]
    sep_step from (s.F, s1, dead', n2,
      if dead'.getD n2 0 = 0 then skipDead s.t0 s.t1 dead' n2 else 0)
    wr_set s2 := if dead'.getD n2 0 = 0 then s1.set n2 (skipDead s.t0 s.t1 dead' n2) else s1
    have hs2_eq : (if dead'.getD n2 0 = 0 then
        s1.set n2 (if dead'.getD n2 0 = 0 then skipDead s.t0 s.t1 dead' n2 else 0) else s1) = s2 := by
      dsimp only [s2]; split_ifs <;> rfl
    rw [hs2_eq]
    have hs2_len : s2.length = s.F := by dsimp only [s2]; split_ifs <;> simp [hs1_len]
    sep_step from (s.F, s2, dead', n3,
      if dead'.getD n3 0 = 0 then skipDead s.t0 s.t1 dead' n3 else 0)
    have hs3_eq : (if dead'.getD n3 0 = 0 then
        s2.set n3 (if dead'.getD n3 0 = 0 then skipDead s.t0 s.t1 dead' n3 else 0) else s2) =
        spliceT1 s.t0 s.t1 s.t2 s.dead s.mode zx := by
      simp only [spliceT1, dead', hm_eq, ↓reduceIte, n0, n1, n2, n3, s2, s1, s0]
      split_ifs <;> rfl
    rw [hs3_eq]
    sep_run

/-! ## 3. `mapFloodVisit` and `mapFloodOrbit` (BFS orbit flood-fill) -/

/-- If flag `y` is unvisited (`vis[y] == 0`), mark `vis[y] := 1`, set `val[y] := rVal`, append `y`
to `q[tl]`, and increment `tl`. Returns the updated `tl`. -/
wram_def mapFloodVisit (vis, val, q, y, rVal, tl) {
  if mem[vis + y] == 0 {
    mem[vis + y] := 1
    mem[val + y] := rVal
    mem[q + tl] := y
    tl := tl + 1
  }
  return tl
}

/-- BFS flood-fill of the `⟨tA, tB⟩`-orbit of unvisited flag `z`, setting `vis[x] := 1`,
`val[x] := rVal`, and appending every flag of the orbit to `q` starting at `tl`. Returns `tl'`. -/
wram_def mapFloodOrbit (visitP : ℕ) (tA, tB, vis, val, q, z, rVal, tl) {
  hd := tl
  tl := visitP(vis, val, q, z, rVal, tl)
  while hd < tl {
    x := mem[q + hd]
    hd := hd + 1
    y := mem[tA + x]
    tl := visitP(vis, val, q, y, rVal, tl)
    y := mem[tB + x]
    tl := visitP(vis, val, q, y, rVal, tl)
    skip
  }
  return tl
}

/-- One step of the `⟨tA, tB⟩` relation on `Fin F`. -/
def OrbStep (F : ℕ) (tA tB : List ℕ) (x y : Fin F) : Prop :=
  y.1 = tA.getD x.1 0 ∨ y.1 = tB.getD x.1 0

/-- Equivalence relation generated by `tA` and `tB` on `Fin F`. -/
def SameOrb (F : ℕ) (tA tB : List ℕ) (x y : Fin F) : Prop :=
  Relation.EqvGen (OrbStep F tA tB) x y

/-- Invariant for the `vis`/`q` queue pair of length `F`: `q.take tl` has no duplicates, all
entries `< F`, and coincides exactly with `{x < F | vis[x] ≠ 0}`. -/
def FloodQueueGood (F : ℕ) (vis q : List ℕ) (tl : ℕ) : Prop :=
  vis.length = F ∧ q.length = F ∧ tl ≤ F ∧
  (q.take tl).Nodup ∧
  (∀ i < tl, q.getD i 0 < F) ∧
  (∀ x < F, vis.getD x 0 ≠ 0 ↔ x ∈ q.take tl)

private lemma drop_take_set_tl {q : List ℕ} {tl0 tl y : ℕ}
    (hle : tl0 ≤ tl) (hlt : tl < q.length) :
    ((q.set tl y).drop tl0).take (tl + 1 - tl0) =
      (q.drop tl0).take (tl - tl0) ++ [y] := by
  have h1 : (q.set tl y).drop tl0 = (q.drop tl0).set (tl - tl0) y := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_drop, List.getElem_set]
    split_ifs <;> try wr_omega
  rw [h1]
  have hlen_d : tl - tl0 < (q.drop tl0).length := by simp; wr_omega
  have hsub : tl + 1 - tl0 = (tl - tl0) + 1 := by wr_omega
  rw [hsub, List.take_add_one, List.getElem?_eq_getElem (by simp; wr_omega),
    List.getElem_set_self, Option.toList_some]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_take, List.getElem_set]
  have hne : tl - tl0 ≠ i := by simp only [List.length_take, List.length_set, List.length_drop] at hi1; wr_omega
  simp [hne]

private lemma take_set_tl {q : List ℕ} {tl y : ℕ} (hlt : tl < q.length) :
    (q.set tl y).take (tl + 1) = q.take tl ++ [y] := by
  simpa using drop_take_set_tl (tl0 := 0) (Nat.zero_le tl) hlt

private lemma take_set_ge {q : List ℕ} {k tl y : ℕ} (hle : k ≤ tl) :
    (q.set tl y).take k = q.take k := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_take, List.getElem_set]
  have hne : tl ≠ i := by simp only [List.length_take, List.length_set] at hi1; wr_omega
  simp [hne]

private lemma mem_take_append_split {q : List ℕ} {tl0 tl x : ℕ}
    (hle : tl0 ≤ tl) (hlt : tl ≤ q.length) :
    x ∈ q.take tl ↔ x ∈ q.take tl0 ∨ x ∈ (q.drop tl0).take (tl - tl0) := by
  have hsplit : q.take tl = q.take tl0 ++ (q.drop tl0).take (tl - tl0) := by
    apply List.ext_getElem (by simp; wr_omega)
    intro i hi1 hi2
    by_cases hi : i < tl0
    · rw [List.getElem_take, List.getElem_append_left (by simp; wr_omega), List.getElem_take]
    · rw [List.getElem_take, List.getElem_append_right (by simp; wr_omega),
        List.getElem_take, List.getElem_drop]
      simp only [List.length_take, Nat.min_eq_left (by wr_omega : tl0 ≤ q.length)]
      congr 1; wr_omega
  rw [hsplit, List.mem_append]

private lemma floodQueue_push {F : ℕ} {vis q : List ℕ} {tl y : ℕ}
    (hgood : FloodQueueGood F vis q tl) (hy_lt : y < F) (hy_unvis : vis.getD y 0 = 0) :
    tl < F ∧ FloodQueueGood F (vis.set y 1) (q.set tl y) (tl + 1) := by
  obtain ⟨hvlen, hqlen, htl_le, hqnd, hqlt, hvis_iff⟩ := hgood
  have hy_not_q : y ∉ q.take tl := fun hm => ((hvis_iff y hy_lt).mpr hm) hy_unvis
  have htl_lt : tl < F := by
    by_contra hge
    have htl_eq : tl = F := by wr_omega
    have hcard : (q.take tl).toFinset.card = tl := by
      rw [List.toFinset_card_of_nodup hqnd, List.length_take, Nat.min_eq_left (by wr_omega)]
    have hsub : (q.take tl).toFinset ⊆ Finset.range F := by
      intro a ha
      rw [List.mem_toFinset] at ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      simp only [List.length_take] at hi
      have hi' : i < tl := by wr_omega
      rw [List.getElem_take, ← getD_eq_getElem' (by wr_omega)]
      exact Finset.mem_range.mpr (hqlt i hi')
    have heq_set : (q.take tl).toFinset = Finset.range F :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hcard, htl_eq])
    exact hy_not_q (List.mem_toFinset.mp (heq_set ▸ Finset.mem_range.mpr hy_lt))
  have htake_q : (q.set tl y).take (tl + 1) = q.take tl ++ [y] := take_set_tl (by wr_omega)
  refine ⟨htl_lt, by simp [hvlen], by simp [hqlen], by wr_omega, ?_, ?_, ?_⟩
  · rw [htake_q]; exact List.nodup_append.mpr ⟨hqnd, List.nodup_singleton y,
      fun a ha b hb hab => by simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hy_not_q ha⟩
  · intro i hi
    by_cases h : i = tl
    · subst h; rw [getD_set_self' (by wr_omega)]; exact hy_lt
    · rw [getD_set_ne' h]; exact hqlt i (by wr_omega)
  · intro x hx
    rw [htake_q, List.mem_append, List.mem_singleton]
    by_cases hxy : x = y
    · subst hxy; rw [getD_set_self' (by wr_omega)]; simp
    · rw [getD_set_ne' hxy, hvis_iff x hx]; simp [hxy]

/-- Input bundle for `mapFloodVisit`. -/
structure MapVisitInput where
  F : ℕ
  vis : List ℕ
  val : List ℕ
  q : List ℕ
  y : ℕ
  rVal : ℕ
  tl : ℕ

/-- Specification for `mapFloodVisit`. -/
def mapFloodVisitSpec (w : ℕ) : Spec MapVisitInput where
  pre := fun s args => ⨆ (pVis : ℕ) (pVal : ℕ) (pQ : ℕ),
    ⌜args = [pVis, pVal, pQ, s.y, s.rVal, s.tl] ∧
      FloodQueueGood s.F s.vis s.q s.tl ∧
      s.val.length = s.F ∧ s.y < s.F ∧ s.F < 2 ^ w ∧ s.rVal < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list pVis s.vis * Assn.list pVal s.val * Assn.list pQ s.q
  post := fun s args tl' => ⨆ (pVis : ℕ) (pVal : ℕ) (pQ : ℕ),
    let unv := s.vis.getD s.y 0 = 0
    ⌜args = [pVis, pVal, pQ, s.y, s.rVal, s.tl] ∧
      tl' = (if unv then s.tl + 1 else s.tl) ∧
      FloodQueueGood s.F (if unv then s.vis.set s.y 1 else s.vis)
        (if unv then s.q.set s.tl s.y else s.q) tl' ∧
      (if unv then s.vis.set s.y 1 else s.vis).getD s.y 0 ≠ 0⌝ *
    Assn.list pVis (if unv then s.vis.set s.y 1 else s.vis) *
    Assn.list pVal (if unv then s.val.set s.y s.rVal else s.val) *
    Assn.list pQ (if unv then s.q.set s.tl s.y else s.q)

theorem mapFloodVisit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mapFloodVisit) :
    Meets w p f ((mapFloodVisitSpec w).withCost fun _ _ => 45) := by
  sep_enter s with hgood hval hy hFfit hrVal hw
  have hvlen := hgood.1; have hqlen := hgood.2.1
  sep_step -- if vis[y] == 0
  · have hy0 : s.vis.getD s.y 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
    obtain ⟨htl_lt, hgood1⟩ := floodQueue_push hgood hy hy0
    have hy1 : (s.vis.set s.y 1).getD s.y 0 ≠ 0 := by rw [getD_set_self' (by wr_omega)]; wr_omega
    sep_run
  · have hy1 : s.vis.getD s.y 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
    sep_run

/-- Input bundle for `mapFloodOrbit`. -/
structure MapFloodInput where
  F : ℕ
  tA : List ℕ
  tB : List ℕ
  vis : List ℕ
  val : List ℕ
  q : List ℕ
  z : ℕ
  rVal : ℕ
  tl : ℕ

/-- BFS loop invariant for `mapFloodOrbit`. -/
private structure BfsOrbInv (s : MapFloodInput) (vis' val' q' : List ℕ) (hd tl' : ℕ) : Prop where
  good : FloodQueueGood s.F vis' q' tl'
  val_len : val'.length = s.F
  tl_ge : s.tl < tl'
  hd_lo : s.tl ≤ hd
  hd_hi : hd ≤ tl'
  q_prefix : q'.take s.tl = s.q.take s.tl
  vis_old : ∀ x < s.F, s.vis.getD x 0 ≠ 0 → vis'.getD x 0 = s.vis.getD x 0
  val_old : ∀ x < s.F, x ∉ (q'.drop s.tl).take (tl' - s.tl) → val'.getD x 0 = s.val.getD x 0
  val_new : ∀ x, x ∈ (q'.drop s.tl).take (tl' - s.tl) → val'.getD x 0 = s.rVal
  new_in_orb : ∀ x (hx : x < s.F), x ∈ (q'.drop s.tl).take (tl' - s.tl) →
    ∀ hz : s.z < s.F, SameOrb s.F s.tA s.tB ⟨s.z, hz⟩ ⟨x, hx⟩
  z_mem : s.z ∈ (q'.drop s.tl).take (tl' - s.tl)
  expanded : ∀ i, s.tl ≤ i → i < hd →
    vis'.getD (s.tA.getD (q'.getD i 0) 0) 0 ≠ 0 ∧
    vis'.getD (s.tB.getD (q'.getD i 0) 0) 0 ≠ 0

private lemma bfsOrbInv_visit {s : MapFloodInput} {vis' val' q' : List ℕ} {hd tl' x y : ℕ}
    (hi : BfsOrbInv s vis' val' q' hd tl')
    (hx_lt : x < s.F) (hx_mem : x ∈ (q'.drop s.tl).take (tl' - s.tl))
    (hy_lt : y < s.F)
    (hstep : OrbStep s.F s.tA s.tB ⟨x, hx_lt⟩ ⟨y, hy_lt⟩) :
    let unv := vis'.getD y 0 = 0
    let vis1 := if unv then vis'.set y 1 else vis'
    let val1 := if unv then val'.set y s.rVal else val'
    let q1 := if unv then q'.set tl' y else q'
    let tl1 := if unv then tl' + 1 else tl'
    BfsOrbInv s vis1 val1 q1 hd tl1 ∧
    (∀ i, s.tl ≤ i → i < tl' → q1.getD i 0 = q'.getD i 0) ∧
    (∀ a < s.F, vis'.getD a 0 ≠ 0 → vis1.getD a 0 ≠ 0) := by
  dsimp only
  by_cases hu : vis'.getD y 0 = 0
  · simp only [hu, ↓reduceIte]
    obtain ⟨htl_lt, hgood1⟩ := floodQueue_push hi.good hy_lt hu
    have hvlen := hi.good.1; have hqlen := hi.good.2.1; have htl_le := hi.good.2.2.1
    have hdrop1 := drop_take_set_tl (q := q') (tl0 := s.tl) (tl := tl') (y := y)
      (by have := hi.tl_ge; wr_omega) (by wr_omega)
    have hq_pres : ∀ i, s.tl ≤ i → i < tl' → (q'.set tl' y).getD i 0 = q'.getD i 0 :=
      fun i _ hlt => getD_set_ne' (by wr_omega)
    have hvis_mono : ∀ a < s.F, vis'.getD a 0 ≠ 0 → (vis'.set y 1).getD a 0 ≠ 0 := by
      intro a _ hne
      by_cases hay : a = y
      · rw [hay, getD_set_self' (by wr_omega)]; wr_omega
      · rw [getD_set_ne' hay]; exact hne
    refine ⟨⟨hgood1, by simp [hi.val_len], by have := hi.tl_ge; wr_omega, hi.hd_lo,
      by have := hi.hd_hi; wr_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hq_pres, hvis_mono⟩
    · rw [take_set_ge (by have := hi.tl_ge; wr_omega), hi.q_prefix]
    · intro a ha hne
      have hay : a ≠ y := fun h => by subst h; exact hne ((hi.vis_old a ha hne).symm.trans hu)
      rw [getD_set_ne' hay]; exact hi.vis_old a ha hne
    · intro a ha hnot
      rw [hdrop1] at hnot; simp only [List.mem_append, List.mem_singleton, not_or] at hnot
      rw [getD_set_ne' hnot.2]; exact hi.val_old a ha hnot.1
    · intro a ha
      rw [hdrop1] at ha; simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · have hay : a ≠ y := fun h => by
          subst h; exact absurd hu ((hi.good.2.2.2.2.2 a hy_lt).mpr
            ((mem_take_append_split (by have := hi.tl_ge; wr_omega) (by wr_omega)).mpr (Or.inr ha)))
        rw [getD_set_ne' hay]; exact hi.val_new a ha
      · rw [getD_set_self' (by rw [hi.val_len]; wr_omega)]
    · intro a ha hmem hz'
      rw [hdrop1] at hmem; simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hi.new_in_orb a ha hmem hz'
      · have h1 : SameOrb s.F s.tA s.tB ⟨s.z, hz'⟩ ⟨x, hx_lt⟩ := hi.new_in_orb x hx_lt hx_mem hz'
        have h2 : SameOrb s.F s.tA s.tB ⟨x, hx_lt⟩ ⟨a, ha⟩ := Relation.EqvGen.rel _ _ hstep
        exact Relation.EqvGen.trans _ _ _ h1 h2
    · rw [hdrop1]; exact List.mem_append_left _ hi.z_mem
    · intro i hlo hlt
      rw [hq_pres i hlo (by have := hi.hd_hi; wr_omega)]
      obtain ⟨hA, hB⟩ := hi.expanded i hlo hlt
      refine ⟨?_, ?_⟩
      · by_cases h : s.tA.getD (q'.getD i 0) 0 = y
        · rw [h, getD_set_self' (by wr_omega)]; wr_omega
        · rw [getD_set_ne' h]; exact hA
      · by_cases h : s.tB.getD (q'.getD i 0) 0 = y
        · rw [h, getD_set_self' (by wr_omega)]; wr_omega
        · rw [getD_set_ne' h]; exact hB
  · simp only [hu, ↓reduceIte]
    exact ⟨hi, fun _ _ _ => trivial, fun _ _ h => h⟩

/-- Specification for `mapFloodOrbit`, using an amortized credit potential `160 * (F - tl)` so a
sequence of flood calls costs `O(F + numCalls)` in total. -/
def mapFloodOrbitSpec (w : ℕ) : Spec MapFloodInput where
  pre := fun s args => ⨆ (pA : ℕ) (pB : ℕ) (pVis : ℕ) (pVal : ℕ) (pQ : ℕ),
    ⌜args = [pA, pB, pVis, pVal, pQ, s.z, s.rVal, s.tl] ∧
      s.tA.length = s.F ∧ s.tB.length = s.F ∧ s.val.length = s.F ∧
      s.z < s.F ∧ s.vis.getD s.z 0 = 0 ∧ s.F < 2 ^ w ∧ s.rVal < 2 ^ w ∧ 1 < 2 ^ w ∧
      (∀ i < s.F, s.tA.getD i 0 < s.F ∧ s.tB.getD i 0 < s.F) ∧
      (∀ i < s.F, s.tA.getD (s.tA.getD i 0) 0 = i ∧ s.tB.getD (s.tB.getD i 0) 0 = i) ∧
      (∀ i < s.F, s.vis.getD i 0 ≠ 0 →
        s.vis.getD (s.tA.getD i 0) 0 ≠ 0 ∧ s.vis.getD (s.tB.getD i 0) 0 ≠ 0) ∧
      FloodQueueGood s.F s.vis s.q s.tl⌝ *
    Assn.list pA s.tA * Assn.list pB s.tB * Assn.list pVis s.vis *
    Assn.list pVal s.val * Assn.list pQ s.q *
    $ ((170 * (s.F - s.tl) + 90 : ℕ) : ℤ)
  post := fun s args tl' => ⨆ (pA : ℕ) (pB : ℕ) (pVis : ℕ) (pVal : ℕ) (pQ : ℕ)
      (vis' : List ℕ) (val' : List ℕ) (q' : List ℕ),
    ⌜args = [pA, pB, pVis, pVal, pQ, s.z, s.rVal, s.tl] ∧
      s.tl < tl' ∧ FloodQueueGood s.F vis' q' tl' ∧
      val'.length = s.F ∧
      q'.take s.tl = s.q.take s.tl ∧
      (∀ x < s.F, s.vis.getD x 0 ≠ 0 → vis'.getD x 0 = s.vis.getD x 0) ∧
      (∀ x < s.F, x ∉ (q'.drop s.tl).take (tl' - s.tl) → val'.getD x 0 = s.val.getD x 0) ∧
      (∀ x, x ∈ (q'.drop s.tl).take (tl' - s.tl) → val'.getD x 0 = s.rVal) ∧
      (∀ (x : Fin s.F) (hz : s.z < s.F),
        x.1 ∈ (q'.drop s.tl).take (tl' - s.tl) ↔ SameOrb s.F s.tA s.tB ⟨s.z, hz⟩ x) ∧
      (∀ i < s.F, vis'.getD i 0 ≠ 0 →
        vis'.getD (s.tA.getD i 0) 0 ≠ 0 ∧ vis'.getD (s.tB.getD i 0) 0 ≠ 0)⌝ *
    Assn.list pA s.tA * Assn.list pB s.tB * Assn.list pVis vis' *
    Assn.list pVal val' * Assn.list pQ q' *
    $ ((170 * (s.F - tl') : ℕ) : ℤ)

theorem mapFloodOrbit_meets {w : ℕ} {p : Program} {f visitP : ℕ}
    (hp : p.procs[f]? = some (mapFloodOrbit visitP))
    (hvisit : Meets w p visitP ((mapFloodVisitSpec w).withCost fun _ _ => 45)) :
    Meets w p f (mapFloodOrbitSpec w) := by
  sep_enter s with htA htB hval hz hz0 hFfit hrVal hw hlt hinv hclosed_old hgood0
  have ⟨hv0, hq0, htl0, _, _, _⟩ := hgood0
  sep_step -- hd := tl
  sep_step from ⟨s.F, s.vis, s.val, s.q, s.z, s.rVal, s.tl⟩ with hz1 hgood1 htl1
  simp only [hz0, ↓reduceIte] at htl1 hgood1 hz1 ⊢
  subst htl1
  have htl_lt0 : s.tl < s.F := by have := hgood1.2.2.1; wr_omega
  have hinv0 : BfsOrbInv s (s.vis.set s.z 1) (s.val.set s.z s.rVal)
      (s.q.set s.tl s.z) s.tl (s.tl + 1) := by
    have hdrop1 : ((s.q.set s.tl s.z).drop s.tl).take (s.tl + 1 - s.tl) = [s.z] := by
      simpa using drop_take_set_tl (q := s.q) (tl0 := s.tl) (tl := s.tl) (y := s.z) (le_refl _) (by wr_omega)
    refine ⟨hgood1, by simp [hval], by wr_omega, le_refl _, by wr_omega, take_set_ge (le_refl s.tl),
      ?_, ?_, ?_, ?_, ?_, fun _ hlo hlt => by wr_omega⟩
    · intro x _ hne
      have hxz : x ≠ s.z := fun h => hne (h ▸ hz0)
      exact getD_set_ne' hxz
    · intro x _ hnot
      rw [hdrop1, List.mem_singleton] at hnot; exact getD_set_ne' hnot
    · intro x hx
      rw [hdrop1, List.mem_singleton] at hx; subst hx; exact getD_set_self' (by wr_omega)
    · intro x _ hmem hz'
      rw [hdrop1, List.mem_singleton] at hmem; subst hmem; exact Relation.EqvGen.refl _
    · rw [hdrop1]; simp
  sep_while (fun (st : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨[pA, pB, pVis, pVal, pQ, s.z, s.rVal, st.2.2.2.2.1, st.2.2.2.1, st.2.2.2.2.2.1,
          st.2.2.2.2.2.2],
        BfsOrbInv s st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1,
        170 * (s.F - st.2.2.2.1) + 25,
        [Assn.list pA s.tA, Assn.list pB s.tB, Assn.list pVis st.1, Assn.list pVal st.2.1,
         Assn.list pQ st.2.2.1]⟩ : SInv))
    (fun st => s.F - st.2.2.2.1)
    from (s.vis.set s.z 1, s.val.set s.z s.rVal, s.q.set s.tl s.z, s.tl, s.tl + 1, 0, 0)
    with ⟨vis', val', q', hd, tl', x_r, y_r⟩
  · -- Loop body (`hd < tl'`)
    have hgood := hinv_1.good
    have hval'_len := hinv_1.val_len
    have hvlen := hgood.1; have hqlen := hgood.2.1; have htl_le := hgood.2.2.1
    have hhd_lt : hd < s.F := by wr_omega
    wr_set x := q'.getD hd 0
    have hx_lt : x < s.F := hgood.2.2.2.2.1 hd hcond
    have hx_el : q'[hd]'(by wr_omega) = x := (getD_eq_getElem' (by wr_omega)).symm
    have hx_mem : x ∈ (q'.drop s.tl).take (tl' - s.tl) := by
      have hidx : hd - s.tl < ((q'.drop s.tl).take (tl' - s.tl)).length := by
        simp [hqlen]; have := hinv_1.hd_lo; wr_omega
      have hget : ((q'.drop s.tl).take (tl' - s.tl))[hd - s.tl]'hidx = x := by
        rw [List.getElem_take, List.getElem_drop, ← getD_eq_getElem' (by wr_omega)]
        congr 1; have := hinv_1.hd_lo; wr_omega
      rw [← hget]; exact List.getElem_mem hidx
    wr_set y1 := s.tA.getD x 0
    wr_set y2 := s.tB.getD x 0
    have hy1_lt : y1 < s.F := (hlt x hx_lt).1
    have hy2_lt : y2 < s.F := (hlt x hx_lt).2
    have hx_lt' : q'[hd]'(by wr_omega) < s.F := hx_el.symm ▸ hx_lt
    have hy1_q : s.tA[q'[hd]'(by wr_omega)]'(by wr_omega) = y1 := by
      rw [← getD_eq_getElem' (by wr_omega), hx_el]
    have hy2_q : s.tB[q'[hd]'(by wr_omega)]'(by wr_omega) = y2 := by
      rw [← getD_eq_getElem' (by wr_omega), hx_el]
    sep_step -- x := q[hd]
    sep_step -- hd := hd + 1
    sep_step -- y := tA[x]
    -- Call `visitP` on `y1 = tA[x]`
    sep_step from ⟨s.F, vis', val', q', y1, s.rVal, tl'⟩ with htl1
    subst htl1
    wr_set vis1 := if vis'.getD y1 0 = 0 then vis'.set y1 1 else vis'
    wr_set val1 := if vis'.getD y1 0 = 0 then val'.set y1 s.rVal else val'
    wr_set q1 := if vis'.getD y1 0 = 0 then q'.set tl' y1 else q'
    wr_set tl1 := if vis'.getD y1 0 = 0 then tl' + 1 else tl'
    have hy1_vis : vis1.getD y1 0 ≠ 0 := by
      dsimp only [vis1]; split_ifs with h
      · rw [getD_set_self' (by wr_omega)]; wr_omega
      · exact h
    obtain ⟨hinv1, hq1_pres, hvis1_mono⟩ := bfsOrbInv_visit hinv_1 hx_lt hx_mem hy1_lt (Or.inl rfl)
    have hval1_len : val1.length = s.F := hinv1.val_len
    have hx_mem1 : x ∈ (q1.drop s.tl).take (tl1 - s.tl) := by
      dsimp only [q1, tl1]
      split_ifs with hu1
      · have htl'_lt : tl' < s.F := (floodQueue_push hgood hy1_lt hu1).1
        rw [drop_take_set_tl (by have := hinv_1.tl_ge; wr_omega) (by wr_omega)]
        exact List.mem_append_left _ hx_mem
      · exact hx_mem
    sep_step -- y := tB[x]
    -- Call `visitP` on `y2 = tB[x]`
    sep_step from ⟨s.F, vis1, val1, q1, y2, s.rVal, tl1⟩ with htl2
    subst htl2
    wr_set vis2 := if vis1.getD y2 0 = 0 then vis1.set y2 1 else vis1
    wr_set val2 := if vis1.getD y2 0 = 0 then val1.set y2 s.rVal else val1
    wr_set q2 := if vis1.getD y2 0 = 0 then q1.set tl1 y2 else q1
    wr_set tl2 := if vis1.getD y2 0 = 0 then tl1 + 1 else tl1
    have hvis1_len : vis1.length = s.F := hinv1.good.1
    have hy2_vis : vis2.getD y2 0 ≠ 0 := by
      dsimp only [vis2]; split_ifs with h
      · rw [getD_set_self' (by wr_omega)]; wr_omega
      · exact h
    obtain ⟨hinv2, hq2_pres, hvis2_mono⟩ := bfsOrbInv_visit hinv1 hx_lt hx_mem1 hy2_lt (Or.inr rfl)
    have hinv_next : BfsOrbInv s vis2 val2 q2 (hd + 1) tl2 := by
      refine ⟨hinv2.good, hinv2.val_len, hinv2.tl_ge, by have := hinv2.hd_lo; wr_omega,
        by have := hinv2.hd_hi; dsimp only [tl2, tl1] at *; split_ifs at * <;> wr_omega,
        hinv2.q_prefix, hinv2.vis_old, hinv2.val_old, hinv2.val_new, hinv2.new_in_orb,
        hinv2.z_mem, fun i hlo hlt_i => ?_⟩
      by_cases hi_hd : i = hd
      · subst hi_hd
        have htl1_ge : tl' ≤ tl1 := by dsimp only [tl1]; split_ifs <;> wr_omega
        have hq2_hd : q2.getD i 0 = x := by
          rw [hq2_pres i hlo (by wr_omega), hq1_pres i hlo hcond]
        rw [hq2_hd]
        exact ⟨hvis2_mono y1 hy1_lt hy1_vis, hy2_vis⟩
      · exact hinv2.expanded i hlo (by wr_omega)
    sep_run
  · -- Loop exit (`hd = tl'`)
    have hhd_eq : hd = tl' := by have := hinv_1.hd_hi; wr_omega
    subst hhd_eq
    have hgood := hinv_1.good
    have hclosed_new : ∀ i < s.F, vis'.getD i 0 ≠ 0 →
        vis'.getD (s.tA.getD i 0) 0 ≠ 0 ∧ vis'.getD (s.tB.getD i 0) 0 ≠ 0 := by
      intro i hi hvi
      have hmem := (hgood.2.2.2.2.2 i hi).mp hvi
      rcases (mem_take_append_split (tl0 := s.tl) (by have := hinv_1.tl_ge; wr_omega)
        (by have := hgood.2.1; have := hgood.2.2.1; wr_omega)).mp hmem with hold | hnew
      · rw [hinv_1.q_prefix] at hold
        have hvi0 : s.vis.getD i 0 ≠ 0 := (hgood0.2.2.2.2.2 i hi).mpr hold
        obtain ⟨hA0, hB0⟩ := hclosed_old i hi hvi0
        exact ⟨by rw [hinv_1.vis_old _ (hlt i hi).1 hA0]; exact hA0,
               by rw [hinv_1.vis_old _ (hlt i hi).2 hB0]; exact hB0⟩
      · obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hnew
        simp only [List.length_take, List.length_drop, hgood.2.1] at hk
        have hk' : k < hd - s.tl := by wr_omega
        rw [List.getElem_take, List.getElem_drop, ← getD_eq_getElem' (by have := hgood.2.1; have := hgood.2.2.1; wr_omega)] at heq
        rw [← heq]
        exact hinv_1.expanded (s.tl + k) (by wr_omega) (by wr_omega)
    have hnew_iff : ∀ (x : Fin s.F) (hz' : s.z < s.F),
        x.1 ∈ (q'.drop s.tl).take (hd - s.tl) ↔ SameOrb s.F s.tA s.tB ⟨s.z, hz'⟩ x := by
      intro x hz'
      constructor
      · intro hm; exact hinv_1.new_in_orb x.1 x.2 hm hz'
      · intro horb
        have hstep_pres : ∀ a b : Fin s.F, OrbStep s.F s.tA s.tB a b →
            (a.1 ∈ (q'.drop s.tl).take (hd - s.tl) ↔ b.1 ∈ (q'.drop s.tl).take (hd - s.tl)) := by
          have hold_pres : ∀ a b : Fin s.F, OrbStep s.F s.tA s.tB a b →
              (s.vis.getD a.1 0 ≠ 0 ↔ s.vis.getD b.1 0 ≠ 0) := by
            intro a b hab
            rcases hab with h | h
            · constructor
              · intro ha; rw [h]; exact (hclosed_old a.1 a.2 ha).1
              · intro hb; have h1 := (hclosed_old b.1 b.2 hb).1; rw [h, (hinv a.1 a.2).1] at h1; exact h1
            · constructor
              · intro ha; rw [h]; exact (hclosed_old a.1 a.2 ha).2
              · intro hb; have h1 := (hclosed_old b.1 b.2 hb).2; rw [h, (hinv a.1 a.2).2] at h1; exact h1
          have hvis'_pres : ∀ a b : Fin s.F, OrbStep s.F s.tA s.tB a b →
              (vis'.getD a.1 0 ≠ 0 ↔ vis'.getD b.1 0 ≠ 0) := by
            intro a b hab
            rcases hab with h | h
            · constructor
              · intro ha; rw [h]; exact (hclosed_new a.1 a.2 ha).1
              · intro hb; have h1 := (hclosed_new b.1 b.2 hb).1; rw [h, (hinv a.1 a.2).1] at h1; exact h1
            · constructor
              · intro ha; rw [h]; exact (hclosed_new a.1 a.2 ha).2
              · intro hb; have h1 := (hclosed_new b.1 b.2 hb).2; rw [h, (hinv a.1 a.2).2] at h1; exact h1
          have hmem_iff : ∀ a : Fin s.F,
              a.1 ∈ (q'.drop s.tl).take (hd - s.tl) ↔
              vis'.getD a.1 0 ≠ 0 ∧ s.vis.getD a.1 0 = 0 := by
            intro a
            constructor
            · intro hm
              have hvis'_a : vis'.getD a.1 0 ≠ 0 :=
                (hgood.2.2.2.2.2 a.1 a.2).mpr
                  ((mem_take_append_split (tl0 := s.tl) (by have := hinv_1.tl_ge; wr_omega)
                    (by have := hgood.2.1; have := hgood.2.2.1; wr_omega)).mpr (Or.inr hm))
              refine ⟨hvis'_a, ?_⟩
              by_contra hne0
              have hm0 : a.1 ∈ q'.take s.tl := by
                rw [hinv_1.q_prefix]; exact (hgood0.2.2.2.2.2 a.1 a.2).mp hne0
              have hsplit : q'.take hd = q'.take s.tl ++ (q'.drop s.tl).take (hd - s.tl) := by
                apply List.ext_getElem (by simp; have := hgood.2.1; have := hgood.2.2.1; have := hinv_1.tl_ge; wr_omega)
                intro i hi1 hi2
                by_cases hi : i < s.tl
                · rw [List.getElem_take, List.getElem_append_left (by simp; have := hgood.2.1; have := hinv_1.tl_ge; have := hgood.2.2.1; wr_omega), List.getElem_take]
                · rw [List.getElem_take, List.getElem_append_right (by simp; have := hgood.2.1; have := hinv_1.tl_ge; have := hgood.2.2.1; wr_omega),
                    List.getElem_take, List.getElem_drop]
                  simp only [List.length_take, Nat.min_eq_left (by have := hgood.2.1; have := hinv_1.tl_ge; have := hgood.2.2.1; wr_omega : s.tl ≤ q'.length)]
                  congr 1; wr_omega
              have hnd := hgood.2.2.2.1; rw [hsplit, List.nodup_append] at hnd
              exact hnd.2.2 a.1 hm0 a.1 hm rfl
            · rintro ⟨hva, hva0⟩
              have hm := (hgood.2.2.2.2.2 a.1 a.2).mp hva
              rcases (mem_take_append_split (tl0 := s.tl) (by have := hinv_1.tl_ge; wr_omega)
                (by have := hgood.2.1; have := hgood.2.2.1; wr_omega)).mp hm with hold | hnew
              · rw [hinv_1.q_prefix] at hold
                exact absurd hva0 ((hgood0.2.2.2.2.2 a.1 a.2).mpr hold)
              · exact hnew
          intro a b hab
          rw [hmem_iff a, hmem_iff b, hvis'_pres a b hab]
          exact and_congr_right fun _ => not_iff_not.mp (by simpa using hold_pres a b hab)
        have heqv : ∀ a b : Fin s.F, SameOrb s.F s.tA s.tB a b →
            (a.1 ∈ (q'.drop s.tl).take (hd - s.tl) ↔ b.1 ∈ (q'.drop s.tl).take (hd - s.tl)) := by
          intro a b hab
          induction hab with
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          | rel c d hcd => exact hstep_pres c d hcd
        exact (heqv ⟨s.z, hz'⟩ x horb).mp hinv_1.z_mem
    have htl_lt_hd : s.tl < hd := by have := hinv_1.tl_ge; wr_omega
    have hhd_le_F : hd ≤ s.F := hgood.2.2.1
    have hval'_len := hinv_1.val_len
    have hq_pref := hinv_1.q_prefix
    have hvis_old := hinv_1.vis_old
    have hval_old := hinv_1.val_old
    have hval_new := hinv_1.val_new
    sep_run

/-! ## 4. `mapFillSlice` -/

/-- Set `arr[q[k]] := rv` for every `k ∈ [lo, hi)`. -/
wram_def mapFillSlice (arr, q, lo, hi, rv) {
  for k in lo .. hi {
    mem[arr + mem[q + k]] := rv
  }
  return 0
}

/-- Pure specification of `mapFillSlice`. -/
def fillSlice (arr q : List ℕ) (lo hi rv : ℕ) : List ℕ :=
  ((q.drop lo).take (hi - lo)).foldl (fun a z => a.set z rv) arr

lemma fillSlice_zero (arr q : List ℕ) (lo rv : ℕ) :
    fillSlice arr q lo lo rv = arr := by
  simp [fillSlice]

lemma fillSlice_succ {arr q : List ℕ} {lo p rv : ℕ} (hle : lo ≤ p) (hp : p < q.length) :
    fillSlice arr q lo (p + 1) rv = (fillSlice arr q lo p rv).set (q.getD p 0) rv := by
  unfold fillSlice
  have h1 : p + 1 - lo = (p - lo) + 1 := by wr_omega
  have hlen : p - lo < (q.drop lo).length := by simp; wr_omega
  rw [h1, List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, List.getElem_drop,
    show lo + (p - lo) = p by wr_omega, getD_eq_getElem' hp]

lemma fillSlice_length (arr q : List ℕ) (lo hi rv : ℕ) :
    (fillSlice arr q lo hi rv).length = arr.length := by
  unfold fillSlice
  generalize ((q.drop lo).take (hi - lo)) = xs
  induction xs generalizing arr with
  | nil => rfl
  | cons z zs ih => simp [ih]

lemma fillSlice_getD_mem {arr q : List ℕ} {lo hi rv z : ℕ}
    (hz : z < arr.length) (hm : z ∈ (q.drop lo).take (hi - lo)) :
    (fillSlice arr q lo hi rv).getD z 0 = rv := by
  unfold fillSlice
  generalize ((q.drop lo).take (hi - lo)) = xs at hm ⊢
  induction xs generalizing arr with
  | nil => cases hm
  | cons a as ih =>
    simp only [List.foldl_cons, List.mem_cons] at hm ⊢
    rcases hm with rfl | hm'
    · by_cases h2 : z ∈ as
      · exact ih (by simp [hz]) h2
      · have hpres : ∀ (bs : List ℕ) (l : List ℕ), z ∉ bs →
            (bs.foldl (fun b y => b.set y rv) l).getD z 0 = l.getD z 0 := by
          intro bs
          induction bs with
          | nil => intro l _; rfl
          | cons b bs' ihb =>
            intro l hnb
            simp only [List.mem_cons, not_or] at hnb
            rw [List.foldl_cons, ihb _ hnb.2, getD_set_ne' hnb.1]
        rw [hpres as _ h2, getD_set_self' hz]
    · exact ih (by simp [hz]) hm'

lemma fillSlice_getD_not_mem {arr q : List ℕ} {lo hi rv z : ℕ}
    (hm : z ∉ (q.drop lo).take (hi - lo)) :
    (fillSlice arr q lo hi rv).getD z 0 = arr.getD z 0 := by
  unfold fillSlice
  generalize ((q.drop lo).take (hi - lo)) = xs at hm ⊢
  induction xs generalizing arr with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mem_cons, not_or] at hm
    rw [List.foldl_cons, ih hm.2, getD_set_ne' hm.1]

/-- Specification for `mapFillSlice`. -/
def mapFillSliceSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (arr, q, lo, hi, rv) args => ⨆ (pArr : ℕ) (pQ : ℕ),
    ⌜args = [pArr, pQ, lo, hi, rv] ∧
      lo ≤ hi ∧ hi ≤ q.length ∧
      (∀ p, lo ≤ p → p < hi → q.getD p 0 < arr.length) ∧
      rv < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list pArr arr * Assn.list pQ q
  post := fun (arr, q, lo, hi, rv) args r => ⨆ (pArr : ℕ) (pQ : ℕ),
    ⌜args = [pArr, pQ, lo, hi, rv] ∧ r = 0⌝ *
    Assn.list pArr (fillSlice arr q lo hi rv) * Assn.list pQ q

theorem mapFillSlice_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mapFillSlice) :
    Meets w p f ((mapFillSliceSpec w).withCost fun x _ => 35 * (x.2.2.2.1 - x.2.2.1) + 20) := by
  sep_enter ⟨arr, q, lo, hi, rv⟩ with hle hhi hqlt hrv hw
  sep_apply (congrArg (Assn.list pArr) (fillSlice_zero arr q lo rv)).symm
  sep_for fun k => ⟨[pArr, pQ, lo, hi, rv, k], lo ≤ k,
    18 * (hi - k) + 5,
    [Assn.list pArr (fillSlice arr q lo k rv), Assn.list pQ q]⟩
  · have hk_lt : k < q.length := by wr_omega
    have hqk : q[k]'hk_lt < arr.length := by rw [← getD_eq_getElem' hk_lt]; exact hqlt k hinv hhi_1
    have hflen := fillSlice_length arr q lo k rv
    sep_run
    rw [fillSlice_succ hinv hk_lt, getD_eq_getElem' hk_lt]
  · sep_run

/-! ## 5. `mapCompact` -/

/-- Compact one single array `src` (either raw or renumbered via `newIdx` when `remap ≠ 0`) of
living flags (`dead[z] == 0`) into `dst[0 .. nf - 1]`. -/
wram_def mapCompactArr (F, src, dead, newIdx, dst, remap) {
  i := 0
  v := 0
  for z in 0 .. F {
    if mem[dead + z] == 0 {
      i := mem[newIdx + z]
      v := mem[src + z]
      if remap {
        v := mem[newIdx + v]
      }
      mem[dst + i] := v
      i := 0
      v := 0
    }
  }
  return 0
}

/-- Assign consecutive indices `0 .. nf - 1` in `newIdx` to living flags (`dead[z] == 0`),
returning `nf = liveCount dead F`. -/
wram_def mapBuildNewIdx (F, dead, newIdx) {
  nf := 0
  for z in 0 .. F {
    if mem[dead + z] == 0 {
      mem[newIdx + z] := nf
      nf := nf + 1
    }
  }
  return nf
}

/-- Compact living flags (`dead[z] == 0`) to `0 .. F' - 1`, storing the flag-renumbering table in
`newIdx` and writing `M_out.encode` (`F' :: t0' ++ t1' ++ t2' ++ lab' ++ real'`) at `outBase`.
Returns `F'`. -/
wram_def mapCompact (idxP arrP : ℕ) (F, t0, t1, t2, lab, real, dead, newIdx, outBase) {
  nf := idxP(F, dead, newIdx)
  mem[outBase] := nf
  o0 := outBase + 1
  o1 := o0 + nf
  o2 := o1 + nf
  ol := o2 + nf
  or := ol + nf
  tmp := arrP(F, t0, dead, newIdx, o0, 1)
  tmp := arrP(F, t1, dead, newIdx, o1, 1)
  tmp := arrP(F, t2, dead, newIdx, o2, 1)
  tmp := arrP(F, lab, dead, newIdx, ol, 0)
  tmp := arrP(F, real, dead, newIdx, or, 0)
  return nf
}

/-- Input bundle for `mapCompact`. -/
structure MapCompactInput where
  F : ℕ
  t0 : List ℕ
  t1 : List ℕ
  t2 : List ℕ
  lab : List ℕ
  real : List ℕ
  dead : List ℕ
  newIdx0 : List ℕ
  out0 : List ℕ
  M : BaseMap

/-- Pure prefix count of living flags `< k` in `dead`. -/
def liveCount (dead : List ℕ) (k : ℕ) : ℕ :=
  (List.range k).countP (fun z => dead.getD z 0 == 0)

/-- Pure `newIdx` list after the first loop of `mapCompact` up to `k`. -/
def compactIdx (dead newIdx0 : List ℕ) : ℕ → List ℕ
  | 0 => newIdx0
  | k + 1 =>
    let prev := compactIdx dead newIdx0 k
    if dead.getD k 0 = 0 then prev.set k (liveCount dead k) else prev

lemma liveCount_succ (dead : List ℕ) (k : ℕ) :
    liveCount dead (k + 1) = liveCount dead k + if dead.getD k 0 = 0 then 1 else 0 := by
  unfold liveCount
  rw [List.range_succ, List.countP_append, List.countP_singleton]
  by_cases h : dead.getD k 0 = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]
  · simp only [h, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]

lemma liveCount_le (dead : List ℕ) (k : ℕ) : liveCount dead k ≤ k := by
  unfold liveCount
  exact (List.countP_le_length).trans (by simp)

lemma liveCount_strictMono {dead : List ℕ} {a b : ℕ} (hab : a < b) (ha : dead.getD a 0 = 0) :
    liveCount dead a < liveCount dead b := by
  induction b with
  | zero => wr_omega
  | succ b ih =>
    rw [liveCount_succ]
    by_cases h : a = b
    · subst h; simp only [ha, ↓reduceIte]; wr_omega
    · have := ih (by wr_omega); split_ifs <;> wr_omega

lemma compactIdx_length (dead newIdx0 : List ℕ) (k : ℕ) :
    (compactIdx dead newIdx0 k).length = newIdx0.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [compactIdx]
    split_ifs <;> simp [ih]

lemma compactIdx_getD_of_lt {dead newIdx0 : List ℕ} {k z : ℕ}
    (hzk : z < k) (hk : k ≤ newIdx0.length) (hz : dead.getD z 0 = 0) :
    (compactIdx dead newIdx0 k).getD z 0 = liveCount dead z := by
  induction k with
  | zero => wr_omega
  | succ k ih =>
    dsimp [compactIdx]
    by_cases h : z = k
    · subst h
      simp only [hz, ↓reduceIte]
      exact getD_set_self' (by rw [compactIdx_length]; wr_omega)
    · split_ifs
      · rw [getD_set_ne' h]; exact ih (by wr_omega) (by wr_omega)
      · exact ih (by wr_omega) (by wr_omega)

lemma card_live_eq_liveCount (F : ℕ) (dead : List ℕ) :
    Fintype.card {z : Fin F // dead.getD z.1 0 = 0} = liveCount dead F := by
  let S : Finset ℕ := (Finset.range F).filter (fun z => dead.getD z 0 = 0)
  have h1 : Fintype.card {z : Fin F // dead.getD z.1 0 = 0} = S.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective
      (f := fun z : {z : Fin F // dead.getD z.1 0 = 0} =>
        (⟨z.1.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.1.2, z.2⟩⟩ : ↥S)) ⟨?_, ?_⟩
    · intro a b h; exact Subtype.ext (Fin.ext (congrArg Subtype.val h))
    · intro b; obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp b.2
      exact ⟨⟨⟨b.1, Finset.mem_range.mp hb1⟩, hb2⟩, Subtype.ext rfl⟩
  rw [h1]
  unfold liveCount
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext a
  simp [S, Finset.mem_filter]

private lemma drop_eq_take_append_drop (xs : List ℕ) (a b : ℕ) :
    xs.drop a = (xs.drop a).take b ++ xs.drop (a + b) := by
  have h := (List.take_append_drop b (xs.drop a)).symm
  rwa [List.drop_drop] at h

/-- Build the compacted `BaseMap` permutation from `M` via `liveCount dead` on living flags. -/
noncomputable def compactedBaseMap {F : ℕ} {t0 t1 t2 real dead : List ℕ} {M : BaseMap}
    (lg : LiveGeom F t0 t1 t2 real dead M) :
    { e : Equiv.Perm (Fin M.F) //
      ∀ i : Fin M.F, (e i).1 = liveCount dead (lg.equiv i).1.1 } := by
  classical
  have hF_eq : M.F = liveCount dead F := by
    rw [← Fintype.card_fin M.F, Fintype.card_congr lg.equiv, card_live_eq_liveCount]
  let f : Fin M.F → Fin M.F := fun i =>
    ⟨liveCount dead (lg.equiv i).1.1, by
      have := liveCount_strictMono (lg.equiv i).1.2 (lg.equiv i).2; wr_omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : liveCount dead (lg.equiv a).1.1 = liveCount dead (lg.equiv b).1.1 :=
      congrArg Fin.val hab
    have heq : (lg.equiv a).1.1 = (lg.equiv b).1.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := liveCount_strictMono hlt (lg.equiv a).2; wr_omega
      · have := liveCount_strictMono hgt (lg.equiv b).2; wr_omega
    exact lg.equiv.injective (Subtype.ext (Fin.ext heq))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun _ => rfl⟩

/-- Specification for `mapCompact`: outputs `M_out.encode` at `outBase` with `BaseMap.Iso M M_out`
and the flag-index table `newIdx` mapping every surviving flag `z` to `(iso.equiv i).1`. -/
def mapCompactSpec (w : ℕ) : Spec MapCompactInput where
  pre := fun s args => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pL : ℕ) (pR : ℕ) (pD : ℕ) (pIdx : ℕ) (pOut : ℕ),
    ⌜args = [s.F, p0, p1, p2, pL, pR, pD, pIdx, pOut] ∧
      s.lab.length = s.F ∧ s.newIdx0.length = s.F ∧ s.out0.length = 1 + 5 * s.F ∧
      (∃ lg : LiveGeom s.F s.t0 s.t1 s.t2 s.real s.dead s.M,
        ∀ i : Fin s.M.F, labCode (s.M.lab i) = s.lab.getD (lg.equiv i).1.1 0) ∧
      pOut + (1 + 5 * s.F) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list p0 s.t0 * Assn.list p1 s.t1 * Assn.list p2 s.t2 *
    Assn.list pL s.lab * Assn.list pR s.real * Assn.list pD s.dead *
    Assn.list pIdx s.newIdx0 * Assn.list pOut s.out0
  post := fun s args nf => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pL : ℕ) (pR : ℕ) (pD : ℕ) (pIdx : ℕ) (pOut : ℕ)
      (newIdx : List ℕ) (M_out : BaseMap),
    ⌜args = [s.F, p0, p1, p2, pL, pR, pD, pIdx, pOut] ∧
      nf = M_out.F ∧ M_out.F ≤ s.F ∧ newIdx.length = s.F ∧
      (∀ z < s.F, s.dead.getD z 0 = 0 → newIdx.getD z 0 = liveCount s.dead z) ∧
      (∃ (iso : BaseMap.Iso s.M M_out) (lg : LiveGeom s.F s.t0 s.t1 s.t2 s.real s.dead s.M),
        (∀ i : Fin s.M.F, newIdx.getD (lg.equiv i).1.1 0 = (iso.equiv i).1) ∧
        (∀ i : Fin s.M.F, labCode (s.M.lab i) = s.lab.getD (lg.equiv i).1.1 0))⌝ *
    Assn.list p0 s.t0 * Assn.list p1 s.t1 * Assn.list p2 s.t2 *
    Assn.list pL s.lab * Assn.list pR s.real * Assn.list pD s.dead *
    Assn.list pIdx newIdx * Assn.list pOut M_out.encode *
    Assn.block (pOut + (1 + 5 * M_out.F)) (5 * (s.F - M_out.F))

/-- Specification for `mapCompactArr`: compacts one array `src` (with optional `newIdx` remap)
into `dst` matching `tgt`. -/
def mapCompactArrSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (F, src, dead, newIdx, dst, tgt, remap) args =>
    ⨆ (pSrc : ℕ) (pD : ℕ) (pIdx : ℕ) (pDst : ℕ),
    ⌜args = [F, pSrc, pD, pIdx, pDst, remap] ∧
      src.length = F ∧ dead.length = F ∧ newIdx.length = F ∧
      dst.length = liveCount dead F ∧ tgt.length = liveCount dead F ∧ 1 < 2 ^ w ∧
      (∀ z < F, dead.getD z 0 = 0 → newIdx.getD z 0 = liveCount dead z) ∧
      (∀ z < F, dead.getD z 0 = 0 →
        (remap ≠ 0 → src.getD z 0 < F ∧ newIdx.getD (src.getD z 0) 0 = tgt.getD (liveCount dead z) 0) ∧
        (remap = 0 → src.getD z 0 = tgt.getD (liveCount dead z) 0))⌝ *
    Assn.list pSrc src * Assn.list pD dead * Assn.list pIdx newIdx * Assn.list pDst dst
  post := fun (F, src, dead, newIdx, _dst, tgt, remap) args r =>
    ⨆ (pSrc : ℕ) (pD : ℕ) (pIdx : ℕ) (pDst : ℕ),
    ⌜args = [F, pSrc, pD, pIdx, pDst, remap] ∧ r = 0⌝ *
    Assn.list pSrc src * Assn.list pD dead * Assn.list pIdx newIdx * Assn.list pDst tgt

theorem mapCompactArr_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mapCompactArr) :
    Meets w p f ((mapCompactArrSpec w).withCost fun x _ => 60 * x.1 + 30) := by
  sep_enter ⟨F, src, dead, newIdx, dst, tgt, remap⟩ with hsrc hd hidx hdst htgt hw hidx_get hvals
  wr_set nf := liveCount dead F
  let mix := fun z => tgt.take (liveCount dead z) ++ dst.drop (liveCount dead z)
  have hmix0 : mix 0 = dst := by simp [mix, liveCount]
  sep_apply (congrArg (Assn.list pDst) hmix0).symm
  sep_step -- i := 0
  sep_step -- v := 0
  sep_for fun z => ⟨[F, pSrc, pD, pIdx, pDst, remap, 0, 0, z], z ≤ F, 48 * (F - z) + 8,
    [Assn.list pSrc src, Assn.list pD dead, Assn.list pIdx newIdx, Assn.list pDst (mix z)]⟩
  · sep_step
    · have hdz : dead.getD z 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      wr_set k := liveCount dead z
      have hk_lt : k < nf := liveCount_strictMono hhi hdz
      have hk_eq : newIdx[z]'(by wr_omega) = k := by
        rw [← getD_eq_getElem' (by wr_omega)]; exact hidx_get z hhi hdz
      have hcnt_s : liveCount dead (z + 1) = k + 1 := by
        rw [liveCount_succ]; simp only [hdz, ↓reduceIte]; rfl
      have hmix_len : (mix z).length = nf := by
        have hle : liveCount dead z ≤ nf := hk_lt.le
        simp only [mix, List.length_append, List.length_take, List.length_drop, htgt, hdst]
        rw [Nat.min_eq_left hle]; exact Nat.add_sub_of_le hle
      have hnewIdx_lt : newIdx[z]'(by wr_omega) < (mix z).length := by wr_omega
      obtain ⟨hrm_ne, hrm_eq⟩ := hvals z hhi hdz
      sep_step -- i := newIdx[z]
      sep_step -- v := src[z]
      sep_step -- if remap
      · obtain ⟨hsv_lt, hval_eq⟩ := hrm_ne hcond_1
        have hsv_lt' : src[z]'(by wr_omega) < newIdx.length := by
          rw [← getD_eq_getElem' (by wr_omega)]; wr_omega
        sep_run
        rw [hv]
        simp only [mix, hcnt_s, hk_eq]
        rw [← getD_eq_getElem' (by wr_omega), ← getD_eq_getElem' (by wr_omega), hval_eq,
          getD_eq_getElem' (by wr_omega)]
        exact set_take_append_drop (by wr_omega) (by wr_omega) rfl
      · have hval_eq := hrm_eq hcond_1
        sep_run
        simp only [mix, hcnt_s, hk_eq]
        rw [← getD_eq_getElem' (by wr_omega), hval_eq, getD_eq_getElem' (by wr_omega)]
        exact set_take_append_drop (by wr_omega) (by wr_omega) rfl
    · have hdz : dead.getD z 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      have hcnt_s : liveCount dead (z + 1) = liveCount dead z := by
        rw [liveCount_succ]; simp only [hdz, ↓reduceIte]; wr_omega
      sep_run
      simp only [mix, hcnt_s]
  · have hmix_end : mix F = tgt := by
      simp [mix, nf, List.take_of_length_le htgt.le, List.drop_of_length_le hdst.le]
    rw [hmix_end]
    sep_run

private lemma mapCompact_step_vals {F : ℕ} {t0 t1 t2 lab real dead newIdx : List ℕ} {M : BaseMap}
    (lg : LiveGeom F t0 t1 t2 real dead M)
    (hlab_eq : ∀ i : Fin M.F, labCode (M.lab i) = lab.getD (lg.equiv i).1.1 0)
    (ep : Equiv.Perm (Fin M.F)) (hep : ∀ i : Fin M.F, (ep i).1 = liveCount dead (lg.equiv i).1.1)
    (hidx_get : ∀ z < F, dead.getD z 0 = 0 → newIdx.getD z 0 = liveCount dead z) :
    let M_out : BaseMap :=
      { F := M.F
        t0 := fun j => ep (M.t0 (ep.symm j))
        t1 := fun j => ep (M.t1 (ep.symm j))
        t2 := fun j => ep (M.t2 (ep.symm j))
        lab := fun j => M.lab (ep.symm j)
        real := fun j => M.real (ep.symm j) }
    let t0_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.t0 j : ℕ)
    let t1_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.t1 j : ℕ)
    let t2_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.t2 j : ℕ)
    let lab_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => labCode (M_out.lab j)
    let real_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.real j).toNat
    ∀ z < F, dead.getD z 0 = 0 →
      let k := liveCount dead z
      t0.getD z 0 < F ∧ t1.getD z 0 < F ∧ t2.getD z 0 < F ∧
      newIdx.getD (t0.getD z 0) 0 = t0_tgt.getD k 0 ∧
      newIdx.getD (t1.getD z 0) 0 = t1_tgt.getD k 0 ∧
      newIdx.getD (t2.getD z 0) 0 = t2_tgt.getD k 0 ∧
      lab.getD z 0 = lab_tgt.getD k 0 ∧
      real.getD z 0 = real_tgt.getD k 0 := by
  intro M_out t0_tgt t1_tgt t2_tgt lab_tgt real_tgt z hhi hdz k
  have hM_eq_cnt : M.F = liveCount dead F := by
    rw [← Fintype.card_fin M.F, Fintype.card_congr lg.equiv, card_live_eq_liveCount]
  have hk_lt : k < M.F := by rw [hM_eq_cnt]; exact liveCount_strictMono hhi hdz
  wr_set m_i : Fin M.F := lg.equiv.symm ⟨⟨z, hhi⟩, hdz⟩
  have hmi_eq : (lg.equiv m_i).1.1 = z := by simp [m_i]
  have hkj : (ep m_i).1 = k := by rw [hep m_i, hmi_eq]
  have hsymm : ep.symm ⟨k, hk_lt⟩ = m_i := by
    apply ep.injective; rw [ep.apply_symm_apply]; exact Fin.ext hkj.symm
  have ht0_z : t0.getD z 0 = (lg.equiv (M.t0 m_i)).1.1 := by rw [← hmi_eq, ← lg.map_t0 m_i]
  have ht1_z : t1.getD z 0 = (lg.equiv (M.t1 m_i)).1.1 := by rw [← hmi_eq, ← lg.map_t1 m_i]
  have ht2_z : t2.getD z 0 = (lg.equiv (M.t2 m_i)).1.1 := by rw [← hmi_eq, ← lg.map_t2 m_i]
  have hlab_z : lab.getD z 0 = labCode (M.lab m_i) := by rw [← hmi_eq, ← hlab_eq m_i]
  have hreal_z : real.getD z 0 = (M.real m_i).toNat := by rw [← hmi_eq, ← lg.map_real m_i]
  have hgetFn : ∀ (f : Fin M.F → ℕ), (List.ofFn f).getD k 0 = f ⟨k, hk_lt⟩ := fun f => by
    rw [getD_eq_getElem' (by simp [hk_lt]), List.getElem_ofFn]
  refine ⟨ht0_z ▸ (lg.equiv _).1.2, ht1_z ▸ (lg.equiv _).1.2, ht2_z ▸ (lg.equiv _).1.2,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht0_z, hidx_get _ (lg.equiv _).1.2 (lg.equiv _).2]
    change liveCount dead (lg.equiv (M.t0 m_i)).1.1 = (List.ofFn fun j : Fin M.F => (ep (M.t0 (ep.symm j))).1).getD k 0
    rw [hgetFn, hsymm, hep]
  · rw [ht1_z, hidx_get _ (lg.equiv _).1.2 (lg.equiv _).2]
    change liveCount dead (lg.equiv (M.t1 m_i)).1.1 = (List.ofFn fun j : Fin M.F => (ep (M.t1 (ep.symm j))).1).getD k 0
    rw [hgetFn, hsymm, hep]
  · rw [ht2_z, hidx_get _ (lg.equiv _).1.2 (lg.equiv _).2]
    change liveCount dead (lg.equiv (M.t2 m_i)).1.1 = (List.ofFn fun j : Fin M.F => (ep (M.t2 (ep.symm j))).1).getD k 0
    rw [hgetFn, hsymm, hep]
  · rw [hlab_z]
    change labCode (M.lab m_i) = (List.ofFn fun j : Fin M.F => labCode (M.lab (ep.symm j))).getD k 0
    rw [hgetFn, hsymm]
  · rw [hreal_z]
    change (M.real m_i).toNat = (List.ofFn fun j : Fin M.F => (M.real (ep.symm j)).toNat).getD k 0
    rw [hgetFn, hsymm]

/-- Specification for `mapBuildNewIdx`. -/
def mapBuildNewIdxSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (F, dead, newIdx0) args => ⨆ (pD : ℕ) (pIdx : ℕ),
    ⌜args = [F, pD, pIdx] ∧ dead.length = F ∧ newIdx0.length = F ∧ 1 < 2 ^ w⌝ *
    Assn.list pD dead * Assn.list pIdx newIdx0
  post := fun (F, dead, newIdx0) args nf => ⨆ (pD : ℕ) (pIdx : ℕ),
    ⌜args = [F, pD, pIdx] ∧ nf = liveCount dead F ∧
      (compactIdx dead newIdx0 F).length = F ∧
      (∀ z < F, dead.getD z 0 = 0 → (compactIdx dead newIdx0 F).getD z 0 = liveCount dead z)⌝ *
    Assn.list pD dead * Assn.list pIdx (compactIdx dead newIdx0 F)

theorem mapBuildNewIdx_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mapBuildNewIdx) :
    Meets w p f ((mapBuildNewIdxSpec w).withCost fun x _ => 40 * x.1 + 30) := by
  sep_enter ⟨F, dead, newIdx0⟩ with hd hidx hw
  sep_step -- nf := 0
  sep_for fun z => ⟨[F, pD, pIdx, liveCount dead z, z], z ≤ F, 28 * (F - z) + 8,
    [Assn.list pD dead, Assn.list pIdx (compactIdx dead newIdx0 z)]⟩
  · have hclen := compactIdx_length dead newIdx0 z
    have hcnt_le := liveCount_le dead z
    sep_step
    · have hdz : dead.getD z 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      sep_run
      · dsimp [compactIdx]; simp only [hdz, ↓reduceIte]
      · rw [liveCount_succ]; simp only [hdz, ↓reduceIte]
    · have hdz : dead.getD z 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      sep_run
      · dsimp [compactIdx]; simp only [hdz, ↓reduceIte]
      · rw [liveCount_succ]; simp only [hdz, ↓reduceIte]; wr_omega
  · have hclen := compactIdx_length dead newIdx0 F
    have hget : ∀ z < F, dead.getD z 0 = 0 →
        (compactIdx dead newIdx0 F).getD z 0 = liveCount dead z :=
      fun z hz hdz => compactIdx_getD_of_lt hz (by wr_omega) hdz
    sep_run

private lemma list_split_compact_out {pOut nf F : ℕ} {out0 : List ℕ}
    (hlen : out0.length = 1 + 5 * F) (hle : nf ≤ F) :
    let out1 := out0.set 0 nf
    let a0 := (out1.drop 1).take nf
    let a1 := (out1.drop (1 + nf)).take nf
    let a2 := (out1.drop (1 + nf + nf)).take nf
    let al := (out1.drop (1 + nf + nf + nf)).take nf
    let ar := (out1.drop (1 + nf + nf + nf + nf)).take nf
    let tail := out1.drop (1 + nf + nf + nf + nf + nf)
    Assn.list pOut out1 =
      (pOut ↦ nf) * Assn.list (pOut + 1) a0 * Assn.list (pOut + 1 + nf) a1 *
      Assn.list (pOut + 1 + nf + nf) a2 * Assn.list (pOut + 1 + nf + nf + nf) al *
      Assn.list (pOut + 1 + nf + nf + nf + nf) ar *
      Assn.list (pOut + 1 + nf + nf + nf + nf + nf) tail := by
  intro out1 a0 a1 a2 al ar tail
  have hout1_len : out1.length = 1 + 5 * F := by simp [out1, hlen]
  have ha0_len : a0.length = nf := by simp [a0, hout1_len]; wr_omega
  have ha1_len : a1.length = nf := by simp [a1, hout1_len]; wr_omega
  have ha2_len : a2.length = nf := by simp [a2, hout1_len]; wr_omega
  have hal_len : al.length = nf := by simp [al, hout1_len]; wr_omega
  have har_len : ar.length = nf := by simp [ar, hout1_len]; wr_omega
  have htake1 : out1.take 1 = [nf] := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero,
      List.getElem?_eq_getElem (by wr_omega)]
    simp [out1]
  have hsplit_out : out1 = nf :: (a0 ++ (a1 ++ (a2 ++ (al ++ (ar ++ tail))))) := by
    have h1 : out1 = [nf] ++ (a0 ++ (a1 ++ (a2 ++ (al ++ (ar ++ tail))))) := by
      rw [← htake1, ← drop_eq_take_append_drop out1 (1 + nf + nf + nf + nf) nf,
        ← drop_eq_take_append_drop out1 (1 + nf + nf + nf) nf,
        ← drop_eq_take_append_drop out1 (1 + nf + nf) nf,
        ← drop_eq_take_append_drop out1 (1 + nf) nf,
        ← drop_eq_take_append_drop out1 1 nf,
        List.take_append_drop]
    simpa using h1
  conv_lhs => rw [hsplit_out]
  rw [Assn.list_cons, Assn.list_append, ha0_len, Assn.list_append, ha1_len,
    Assn.list_append, ha2_len, Assn.list_append, hal_len, Assn.list_append, har_len]
  ac_rfl

private lemma list_merge_compact_out (pOut nf : ℕ) (M_out : BaseMap) (hnf : M_out.F = nf) :
    let t0_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.t0 j : ℕ)
    let t1_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.t1 j : ℕ)
    let t2_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.t2 j : ℕ)
    let lab_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => labCode (M_out.lab j)
    let real_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.real j).toNat
    (pOut ↦ nf) * Assn.list (pOut + 1) t0_tgt * Assn.list (pOut + 1 + nf) t1_tgt *
      Assn.list (pOut + 1 + nf + nf) t2_tgt *
      Assn.list (pOut + 1 + nf + nf + nf) lab_tgt *
      Assn.list (pOut + 1 + nf + nf + nf + nf) real_tgt =
    Assn.list pOut M_out.encode := by
  intro t0_tgt t1_tgt t2_tgt lab_tgt real_tgt
  subst hnf
  change _ = Assn.list pOut ((((M_out.F :: t0_tgt) ++ t1_tgt) ++ t2_tgt) ++ lab_tgt ++ real_tgt)
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_cons]
  simp only [List.length_append, List.length_cons, List.length_ofFn, t0_tgt, t1_tgt, t2_tgt,
    lab_tgt, Nat.add_assoc]
  ac_rfl

private theorem compactedOut_exists {F : ℕ} {t0 t1 t2 lab real dead newIdx : List ℕ} {M : BaseMap}
    (lg : LiveGeom F t0 t1 t2 real dead M)
    (hlab_eq : ∀ i : Fin M.F, labCode (M.lab i) = lab.getD (lg.equiv i).1.1 0)
    (hidx_get : ∀ z < F, dead.getD z 0 = 0 → newIdx.getD z 0 = liveCount dead z) :
    ∃ (M_out : BaseMap) (iso : BaseMap.Iso M M_out),
      M_out.F = liveCount dead F ∧ M_out.F ≤ F ∧
      (∀ i : Fin M.F, newIdx.getD (lg.equiv i).1.1 0 = (iso.equiv i).1) ∧
      (let t0_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.t0 j : ℕ)
       let t1_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.t1 j : ℕ)
       let t2_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.t2 j : ℕ)
       let lab_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => labCode (M_out.lab j)
       let real_tgt : List ℕ := List.ofFn fun j : Fin M_out.F => (M_out.real j).toNat
       ∀ z < F, dead.getD z 0 = 0 →
         let k := liveCount dead z
         t0.getD z 0 < F ∧ t1.getD z 0 < F ∧ t2.getD z 0 < F ∧
         newIdx.getD (t0.getD z 0) 0 = t0_tgt.getD k 0 ∧
         newIdx.getD (t1.getD z 0) 0 = t1_tgt.getD k 0 ∧
         newIdx.getD (t2.getD z 0) 0 = t2_tgt.getD k 0 ∧
         lab.getD z 0 = lab_tgt.getD k 0 ∧
         real.getD z 0 = real_tgt.getD k 0) := by
  obtain ⟨ep, hep⟩ := compactedBaseMap lg
  let M_out : BaseMap :=
    { F := M.F
      t0 := fun j => ep (M.t0 (ep.symm j))
      t1 := fun j => ep (M.t1 (ep.symm j))
      t2 := fun j => ep (M.t2 (ep.symm j))
      lab := fun j => M.lab (ep.symm j)
      real := fun j => M.real (ep.symm j) }
  let iso : BaseMap.Iso M M_out :=
    { equiv := ep
      map_t0 := fun i => by simp [M_out]
      map_t1 := fun i => by simp [M_out]
      map_t2 := fun i => by simp [M_out]
      map_lab := fun i => by simp [M_out]
      map_real := fun i => by simp [M_out] }
  have hM_le_F : M.F ≤ F := by
    have := Fintype.card_congr lg.equiv
    rw [Fintype.card_fin] at this
    calc M.F = Fintype.card {z : Fin F // dead.getD z.1 0 = 0} := this
      _ ≤ Fintype.card (Fin F) := Fintype.card_subtype_le _
      _ = F := Fintype.card_fin F
  have hM_eq_cnt : M.F = liveCount dead F := by
    rw [← Fintype.card_fin M.F, Fintype.card_congr lg.equiv, card_live_eq_liveCount]
  exact ⟨M_out, iso, hM_eq_cnt, hM_le_F,
    fun i => (hidx_get _ (lg.equiv i).1.2 (lg.equiv i).2).trans (hep i).symm,
    mapCompact_step_vals lg hlab_eq ep hep hidx_get⟩

set_option maxHeartbeats 600000 in
theorem mapCompact_meets {w : ℕ} {p : Program} {f idxP arrP : ℕ}
    (hp : p.procs[f]? = some (mapCompact idxP arrP))
    (hidxP : Meets w p idxP ((mapBuildNewIdxSpec w).withCost fun x _ => 40 * x.1 + 30))
    (harr : Meets w p arrP ((mapCompactArrSpec w).withCost fun x _ => 60 * x.1 + 30)) :
    Meets w p f ((mapCompactSpec w).withCost fun s _ => 380 * s.F + 300) := by
  sep_enter s with hlab_len hidx_len hout_len hlg hout_fit hw
  obtain ⟨lg, hlab_eq⟩ := hlg
  have hF0 := lg.len_t0; have hF1 := lg.len_t1; have hF2 := lg.len_t2
  have hFR := lg.len_real; have hFD := lg.len_dead
  sep_step from (s.F, s.dead, s.newIdx0) with hidx_len' hidx_get hnf_def
  subst hnf_def
  obtain ⟨M_out, iso, hM_nf, hM_le_F, hidx_iso, hstep_vals⟩ :=
    compactedOut_exists lg hlab_eq hidx_get
  wr_set nf := liveCount s.dead s.F
  sep_step -- mem[outBase] := nf
  sep_step -- o0 := outBase + 1
  sep_step -- o1 := o0 + nf
  sep_step -- o2 := o1 + nf
  sep_step -- ol := o2 + nf
  sep_step -- or := ol + nf
  have hout1_len : (s.out0.set 0 nf).length = 1 + 5 * s.F := by simp [hout_len]
  have ha0_len : (((s.out0.set 0 nf).drop 1).take nf).length = nf := by simp [hout1_len]; wr_omega
  have ha1_len : (((s.out0.set 0 nf).drop (1 + nf)).take nf).length = nf := by simp [hout1_len]; wr_omega
  have ha2_len : (((s.out0.set 0 nf).drop (1 + nf + nf)).take nf).length = nf := by simp [hout1_len]; wr_omega
  have hal_len : (((s.out0.set 0 nf).drop (1 + nf + nf + nf)).take nf).length = nf := by simp [hout1_len]; wr_omega
  have har_len : (((s.out0.set 0 nf).drop (1 + nf + nf + nf + nf)).take nf).length = nf := by simp [hout1_len]; wr_omega
  have htail_len : ((s.out0.set 0 nf).drop (1 + nf + nf + nf + nf + nf)).length = 5 * (s.F - nf) := by
    simp [hout1_len]; wr_omega
  sep_apply list_split_compact_out (pOut := pOut) (nf := nf) hout_len (by wr_omega)
  have ht0_tlen : (List.ofFn fun j : Fin M_out.F => (M_out.t0 j : ℕ)).length = nf := by
    simp [hM_nf, nf]
  have ht1_tlen : (List.ofFn fun j : Fin M_out.F => (M_out.t1 j : ℕ)).length = nf := by
    simp [hM_nf, nf]
  have ht2_tlen : (List.ofFn fun j : Fin M_out.F => (M_out.t2 j : ℕ)).length = nf := by
    simp [hM_nf, nf]
  have hlb_tlen : (List.ofFn fun j : Fin M_out.F => labCode (M_out.lab j)).length = nf := by
    simp [hM_nf, nf]
  have hrl_tlen : (List.ofFn fun j : Fin M_out.F => (M_out.real j).toNat).length = nf := by
    simp [hM_nf, nf]
  sep_step from (s.F, s.t0, s.dead, compactIdx s.dead s.newIdx0 s.F,
    ((s.out0.set 0 nf).drop 1).take nf,
    List.ofFn fun j : Fin M_out.F => (M_out.t0 j : ℕ), 1)
  sep_step from (s.F, s.t1, s.dead, compactIdx s.dead s.newIdx0 s.F,
    ((s.out0.set 0 nf).drop (1 + nf)).take nf,
    List.ofFn fun j : Fin M_out.F => (M_out.t1 j : ℕ), 1)
  sep_step from (s.F, s.t2, s.dead, compactIdx s.dead s.newIdx0 s.F,
    ((s.out0.set 0 nf).drop (1 + nf + nf)).take nf,
    List.ofFn fun j : Fin M_out.F => (M_out.t2 j : ℕ), 1)
  sep_step from (s.F, s.lab, s.dead, compactIdx s.dead s.newIdx0 s.F,
    ((s.out0.set 0 nf).drop (1 + nf + nf + nf)).take nf,
    List.ofFn fun j : Fin M_out.F => labCode (M_out.lab j), 0)
  sep_step from (s.F, s.real, s.dead, compactIdx s.dead s.newIdx0 s.F,
    ((s.out0.set 0 nf).drop (1 + nf + nf + nf + nf)).take nf,
    List.ofFn fun j : Fin M_out.F => (M_out.real j).toNat, 0)
  · sep_apply list_merge_compact_out pOut nf M_out hM_nf
    sep_apply Assn.list_le_block htail_len
    have haddr_tail : pOut + 1 + nf + nf + nf + nf + nf = pOut + (1 + 5 * M_out.F) := by
      rw [hM_nf]; ring
    rw [haddr_tail, show 5 * (s.F - nf) = 5 * (s.F - M_out.F) by rw [hM_nf]]
    have hex : ∃ (iso : BaseMap.Iso s.M M_out) (lg : LiveGeom s.F s.t0 s.t1 s.t2 s.real s.dead s.M),
        (∀ i : Fin s.M.F, (compactIdx s.dead s.newIdx0 s.F).getD (lg.equiv i).1.1 0 = (iso.equiv i).1) ∧
        (∀ i : Fin s.M.F, labCode (s.M.lab i) = s.lab.getD (lg.equiv i).1.1 0) :=
      ⟨iso, lg, hidx_iso, hlab_eq⟩
    have hnf_M : nf = M_out.F := hM_nf.symm
    sep_run
  · intro z hz hdz; exact ⟨fun h => (h rfl).elim, fun _ => (hstep_vals z hz hdz).2.2.2.2.2.2.2⟩
  · intro z hz hdz; exact ⟨fun h => (h rfl).elim, fun _ => (hstep_vals z hz hdz).2.2.2.2.2.2.1⟩
  · intro z hz hdz; exact ⟨fun _ => ⟨(hstep_vals z hz hdz).2.2.1, (hstep_vals z hz hdz).2.2.2.2.2.1⟩, fun h => (Nat.one_ne_zero h).elim⟩
  · intro z hz hdz; exact ⟨fun _ => ⟨(hstep_vals z hz hdz).2.1, (hstep_vals z hz hdz).2.2.2.2.1⟩, fun h => (Nat.one_ne_zero h).elim⟩
  · intro z hz hdz; exact ⟨fun _ => ⟨(hstep_vals z hz hdz).1, (hstep_vals z hz hdz).2.2.2.1⟩, fun h => (Nat.one_ne_zero h).elim⟩

end MinorDecomp
