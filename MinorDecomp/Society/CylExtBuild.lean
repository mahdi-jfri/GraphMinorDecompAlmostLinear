module

public import MinorDecomp.Society.CylExtMath
public import MinorDecomp.Society.CylRelabel
public import MinorDecomp.Society.DiskAlgoParts3
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Exterior two-hub embedding and boundary cycle-face discovery for Lemma 8.1 (`Cylinder`)

This file implements and verifies the exterior planar-embedding stage of **Lemma 8.1 (`Cylinder`)**
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026), transforming the torso `(T, Ω_T)` and padded `FindRim` answer
`A_pad` into the filtered spherical rotation system `P_0` on `cylExtVerts T A` together with the
outer face `(d_out, isEven_out)` and distinct inner vortex face `(d_in, isEven_in)`:

1. `cylFilterLtAndMark`: filters `A_pad.insideEdges` to `< T.m` (`A.insideEdges`) while marking
   `ehMark[e] := 1` for every `e ∈ A.insideEdges`.
2. `cylBuildExtMarks`: builds the exterior vertex indicator `extMarksList T.n A.insideVerts A.rim`
   passed to `buildVertPerm` (`CylRelabel.lean`) to obtain `(vNew, vOld, nExt)`.
3. `cylEmitExtRaw` + `simpleShadow_cylExtRaw_isCylExtGraph`: emits the raw two-hub exterior
   multigraph `cylExtRawGraph` (`n = nExt + 2`) whose `Wram.simpleShadow` satisfies
   `IsCylExtGraph T Ω_T A nExt vOld vNew H_ext`.
4. `cylPlanarityAndFilter`: invokes `Planarity.planarityEntry` on `H_ext` (guaranteed planar by
   `cylExtGraph_embedsIn`), filters out both hubs `< nExt` into `p0Buf` (`P_0`), and recovers
   `Assn.block hPl (planaritySpace (nExt + 2) H_ext.m)`.
5. `cylFindOuterRim` and `cylFindInnerRim`: find `(d_out, isEven_out)` walking `Ω_T` and, after
   `markOuterEven`, find `(d_in, isEven_in)` walking `A.rim` with `¬ P_0.toMap.SameFace f_out f_in`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

@[expose] public section

private lemma free_split_ext (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  unfold Assn.free
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

/-! ## Section 1: `cylFilterLtAndMark` — unpad `A_pad.insideEdges` and build `ehMark` -/

/-- Prefix of `xs.filter (· < bound)` over the first `r` entries. -/
def filterLtPrefix (xs : List ℕ) (bound r : ℕ) : List ℕ :=
  (xs.take r).filter (· < bound)

/-- Mark array of length `bound` marking every element `< bound` occurring in `xs.take r`. -/
def markLtPrefix (bound : ℕ) (xs : List ℕ) (r : ℕ) : List ℕ :=
  (List.range bound).map fun j => if j ∈ xs.take r then 1 else 0

theorem length_markLtPrefix (bound : ℕ) (xs : List ℕ) (r : ℕ) :
    (markLtPrefix bound xs r).length = bound := by
  simp [markLtPrefix]

theorem filterLtPrefix_full (xs : List ℕ) (bound : ℕ) :
    filterLtPrefix xs bound xs.length = xs.filter (· < bound) := by
  simp [filterLtPrefix]

theorem filterLtPrefix_length_le (xs : List ℕ) (bound r : ℕ) :
    (filterLtPrefix xs bound r).length ≤ r := by
  calc (filterLtPrefix xs bound r).length ≤ (xs.take r).length := List.length_filter_le ..
    _ ≤ r := List.length_take_le r xs

/-- Scan `src[0..len)`, appending entries `< bound` to `dst` and setting `mark[e] := 1`. Returns count. -/
wram_def cylFilterLtAndMark (src, len, bound, dst, mark) {
  cnt := 0
  for i in 0 .. len {
    e := mem[src + i]
    if e < bound {
      mem[dst + cnt] := e
      mem[mark + e] := 1
      cnt := cnt + 1
    } else {
      skip
    }
    e := 0
  }
  return cnt
}

def cylFilterLtAndMarkSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, bound) args => ⨆ (src : ℕ) (dst : ℕ) (mark : ℕ),
    ⌜args = [src, xs.length, bound, dst, mark] ∧
      src + xs.length < 2 ^ w ∧ dst + xs.length < 2 ^ w ∧ mark + bound < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list src xs * Assn.free dst xs.length * Assn.free mark bound
  post := fun (xs, bound) args v => ⨆ (src : ℕ) (dst : ℕ) (mark : ℕ),
    let kept := xs.filter (· < bound)
    ⌜args = [src, xs.length, bound, dst, mark] ∧ v = kept.length⌝ *
    Assn.list src xs *
    Assn.list dst (Wram.padList xs.length kept) *
    Assn.list mark (markLtPrefix bound xs xs.length)

private lemma padList_set_one_ext {cap : ℕ} {xs : List ℕ} (h : xs.length < cap) (v : ℕ) :
    (Wram.padList cap xs).set xs.length v = Wram.padList cap (xs ++ [v]) := by
  have h1 : cap - xs.length = (cap - (xs.length + 1)) + 1 := by wr_omega
  unfold Wram.padList
  rw [List.set_append, ite_eq_right_iff.mpr (by wr_omega), Nat.sub_self, h1, List.replicate_succ,
    List.set_cons_zero, List.length_append, List.length_singleton, List.append_assoc,
    List.cons_append, List.nil_append]

theorem cylFilterLtAndMark_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylFilterLtAndMark) :
    Meets w p f ((cylFilterLtAndMarkSpec w).withCost fun x _ => 65 * x.1.length + 30) := by
  sep_enter ⟨xs, bound⟩ with hsrc hdst hmark hw1
  sep_step -- cnt := 0
  have h0d : Assn.free dst xs.length = Assn.list dst (Wram.padList xs.length (filterLtPrefix xs bound 0)) := by
    simp [Assn.free, Wram.padList, filterLtPrefix]
  have h0m : Assn.free mark bound = Assn.list mark (markLtPrefix bound xs 0) := by
    simp [Assn.free, markLtPrefix]
  sep_apply h0d
  sep_apply h0m
  sep_for fun i =>
    ⟨[src, xs.length, bound, dst, mark, (filterLtPrefix xs bound i).length, i, 0],
     i ≤ xs.length, 50 * (xs.length - i) + 10,
     [Assn.list src xs,
      Assn.list dst (Wram.padList xs.length (filterLtPrefix xs bound i)),
      Assn.list mark (markLtPrefix bound xs i)]⟩
  · have htake : xs.take (i + 1) = xs.take i ++ [xs[i]'hhi] := List.take_succ_eq_append_getElem hhi
    have hflt_le : (filterLtPrefix xs bound i).length ≤ i := filterLtPrefix_length_le xs bound i
    have hpad_len : (Wram.padList xs.length (filterLtPrefix xs bound i)).length = xs.length :=
      Wram.length_padList (by wr_omega)
    have hmk_len : (markLtPrefix bound xs i).length = bound := length_markLtPrefix bound xs i
    sep_step -- e := mem[src + i]
    sep_step -- if e < bound
    · have hflt_s : filterLtPrefix xs bound (i + 1) = filterLtPrefix xs bound i ++ [xs[i]'hhi] := by
        simp only [filterLtPrefix, htake, List.filter_append, List.filter_cons, decide_eq_true hcond,
          ↓reduceIte, List.filter_nil]
      have hmk_s : (markLtPrefix bound xs i).set (xs[i]'hhi) 1 = markLtPrefix bound xs (i + 1) := by
        refine List.ext_getElem (by simp [length_markLtPrefix]) fun j hj _ => ?_
        have hj' : j < bound := by simpa [length_markLtPrefix] using hj
        rw [List.getElem_set]
        simp only [markLtPrefix, List.getElem_map, List.getElem_range, htake, List.mem_append,
          List.mem_singleton]
        by_cases hEq : xs[i]'hhi = j
        · subst hEq; simp
        · have hne : j ≠ xs[i]'hhi := Ne.symm hEq
          simp only [hEq, ↓reduceIte, hne, or_false]
      sep_step -- mem[dst + cnt] := e
      sep_step -- mem[mark + e] := 1
      sep_step -- cnt := cnt + 1
      sep_run
      exact padList_set_one_ext (by wr_omega) _ |>.trans (congrArg (Wram.padList xs.length) hflt_s.symm)
    · have hflt_s : filterLtPrefix xs bound (i + 1) = filterLtPrefix xs bound i := by
        simp only [filterLtPrefix, htake, List.filter_append, List.filter_cons,
          decide_eq_false (show ¬ xs[i]'hhi < bound by wr_omega), Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.append_nil]
      have hmk_s : markLtPrefix bound xs (i + 1) = markLtPrefix bound xs i := by
        refine List.ext_getElem (by simp [length_markLtPrefix]) fun j hj _ => ?_
        have hj' : j < bound := by simpa [length_markLtPrefix] using hj
        simp only [markLtPrefix, List.getElem_map, List.getElem_range, htake, List.mem_append,
          List.mem_singleton]
        have hne : j ≠ xs[i]'hhi := by wr_omega
        simp only [hne, or_false]
      sep_step -- skip
      sep_run
  · rw [filterLtPrefix_full]
    sep_run

/-! ## Section 2: `cylBuildExtMarks` — exterior vertex marks for `buildVertPerm` -/

/-- Mark array of length `tN`: `1` on `v ∈ [0, tN)` unless `v ∈ W ∧ v ∉ C`. -/
def extMarksList (tN : ℕ) (W C : List ℕ) : List ℕ :=
  (List.range tN).map fun v => if v ∈ W ∧ v ∉ C then 0 else 1

theorem length_extMarksList (tN : ℕ) (W C : List ℕ) : (extMarksList tN W C).length = tN := by
  simp [extMarksList]

theorem extMarksList_ne_zero_iff {T : Graph} {A : RimAnswer} {v : ℕ} (hv : v < T.n) :
    (extMarksList T.n A.insideVerts A.rim).getD v 0 ≠ 0 ↔ v ∈ cylExtVerts T A := by
  unfold extMarksList cylExtVerts
  rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
  simp only [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset, hv, true_and]
  split_ifs with h <;> simp [h]

/-- Fill `dst[0..tN)` with `1`, clear `dst[W[i]] := 0`, then restore `dst[C[i]] := 1`. -/
wram_def cylBuildExtMarks (tN, wPtr, wLen, cPtr, cLen, dst) {
  for i in 0 .. tN {
    mem[dst + i] := 1
  }
  for i in 0 .. wLen {
    mem[dst + mem[wPtr + i]] := 0
  }
  for i in 0 .. cLen {
    mem[dst + mem[cPtr + i]] := 1
  }
  return 0
}

def cylBuildExtMarksSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (tN, W, C) args => ⨆ (wPtr : ℕ) (cPtr : ℕ) (dst : ℕ),
    ⌜args = [tN, wPtr, W.length, cPtr, C.length, dst] ∧
      (∀ v ∈ W, v < tN) ∧ (∀ v ∈ C, v < tN) ∧
      wPtr + W.length < 2 ^ w ∧ cPtr + C.length < 2 ^ w ∧ dst + tN < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list wPtr W * Assn.list cPtr C * Assn.free dst tN
  post := fun (tN, W, C) args v => ⨆ (wPtr : ℕ) (cPtr : ℕ) (dst : ℕ),
    ⌜args = [tN, wPtr, W.length, cPtr, C.length, dst] ∧ v = 0⌝ *
    Assn.list wPtr W * Assn.list cPtr C * Assn.list dst (extMarksList tN W C)

theorem cylBuildExtMarks_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylBuildExtMarks) :
    Meets w p f ((cylBuildExtMarksSpec w).withCost fun x _ =>
      35 * x.1 + 45 * x.2.1.length + 45 * x.2.2.length + 50) := by
  sep_enter ⟨tN, W, C⟩ with hWlt hClt hwPtr hcPtr hdst hw1
  let pass2 (r : ℕ) : List ℕ := (List.range tN).map fun v => if v ∈ W.take r then 0 else 1
  let pass3 (r : ℕ) : List ℕ := (List.range tN).map fun v => if v ∈ W ∧ v ∉ C.take r then 0 else 1
  sep_apply (show Assn.free dst tN = Assn.list dst (List.replicate 0 1 ++ List.replicate (tN - 0) 0) by
    simp [Assn.free])
  sep_for fun i =>
    ⟨[tN, wPtr, W.length, cPtr, C.length, dst, i],
     i ≤ tN, 25 * (tN - i) + 45 * W.length + 45 * C.length + 35,
     [Assn.list wPtr W, Assn.list cPtr C,
      Assn.list dst (List.replicate i 1 ++ List.replicate (tN - i) 0)]⟩
  · sep_run
    have hne : ¬ i < (List.replicate i 1).length := by simp
    rw [List.set_append, ite_eq_right_iff.mpr (fun h => absurd h hne), List.length_replicate,
      Nat.sub_self, show tN - i = (tN - (i + 1)) + 1 by wr_omega, List.replicate_succ,
      List.set_cons_zero, List.replicate_succ', List.append_assoc]
    simp
  · sep_apply (show Assn.list dst (List.replicate tN 1 ++ List.replicate (tN - tN) 0) =
        Assn.list dst (pass2 0) by
      simp [pass2])
    sep_for fun i =>
      ⟨[tN, wPtr, W.length, cPtr, C.length, dst, i],
       i ≤ W.length, 35 * (W.length - i) + 45 * C.length + 25,
       [Assn.list wPtr W, Assn.list cPtr C, Assn.list dst (pass2 i)]⟩
    · have hlen2 : (pass2 i).length = tN := by simp [pass2]
      have hwi : W[i]'hhi < tN := hWlt _ (List.getElem_mem hhi)
      sep_run
      refine List.ext_getElem (by simp [pass2]) fun j hj _ => ?_
      have hj' : j < tN := by simpa [pass2] using hj
      rw [List.getElem_set]
      simp only [pass2, List.getElem_map, List.getElem_range, List.take_succ_eq_append_getElem hhi,
        List.mem_append, List.mem_singleton]
      by_cases hEq : W[i]'hhi = j
      · subst hEq; simp
      · have hne : j ≠ W[i]'hhi := Ne.symm hEq
        simp only [hEq, ↓reduceIte, hne, or_false]
    · sep_apply (show Assn.list dst (pass2 W.length) = Assn.list dst (pass3 0) by
        simp [pass2, pass3])
      sep_for fun i =>
        ⟨[tN, wPtr, W.length, cPtr, C.length, dst, i],
         i ≤ C.length, 35 * (C.length - i) + 15,
         [Assn.list wPtr W, Assn.list cPtr C, Assn.list dst (pass3 i)]⟩
      · have hlen3 : (pass3 i).length = tN := by simp [pass3]
        have hci : C[i]'hhi < tN := hClt _ (List.getElem_mem hhi)
        sep_run
        refine List.ext_getElem (by simp [pass3]) fun j hj _ => ?_
        have hj' : j < tN := by simpa [pass3] using hj
        rw [List.getElem_set]
        simp only [pass3, List.getElem_map, List.getElem_range, List.take_succ_eq_append_getElem hhi,
          List.mem_append, List.mem_singleton, not_or]
        by_cases hEq : C[i]'hhi = j
        · subst hEq; simp
        · have hne : j ≠ C[i]'hhi := Ne.symm hEq
          simp only [hEq, ↓reduceIte, hne, not_false_eq_true, and_true]
      · sep_apply (show Assn.list dst (pass3 C.length) = Assn.list dst (extMarksList tN W C) by
          simp [pass3, extMarksList])
        sep_run

/-! ## Section 3: Raw two-hub exterior graph `cylExtRawGraph` and `cylEmitExtRaw` -/

/-- Exterior non-loop `T`-edges mapped via `vNew` over indices `0 .. r - 1`. -/
def extNonLoopEdgesPrefix (T : Graph) (ehMark vNew : List ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).filterMap fun j =>
    if ehMark.getD j 0 = 0 then
      let e := T.edges.getD j (0, 0)
      if e.1 ≠ e.2 then some (vNew.getD e.1 0, vNew.getD e.2 0) else none
    else none

theorem extNonLoopEdgesPrefix_length_le (T : Graph) (ehMark vNew : List ℕ) (r : ℕ) :
    (extNonLoopEdgesPrefix T ehMark vNew r).length ≤ r := by
  calc (extNonLoopEdgesPrefix T ehMark vNew r).length ≤ (List.range r).length := List.length_filterMap_le ..
    _ = r := List.length_range

/-- Raw two-hub exterior multigraph on `nExt + 2` vertices whose `Wram.simpleShadow` satisfies
`IsCylExtGraph T Ω_T A nExt vOld vNew`. -/
def cylExtRawGraph (T : Graph) (Ω_T C ehMark vNew : List ℕ) (nExt : ℕ) : Graph where
  n := nExt + 2
  edges :=
    extNonLoopEdgesPrefix T ehMark vNew T.m ++
    rimAndSpokeEdgesPrefix Ω_T vNew nExt Ω_T.length ++
    rimAndSpokeEdgesPrefix C vNew (nExt + 1) C.length

private lemma cylExt_consecutive_rim {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hA : A.IsValid T Ω_T d) {k : Fin A.rim.length} :
    ExtEdgeAdj T A A.rim[k] (A.rim[(k.1 + 1) % A.rim.length]'(Nat.mod_lt _ (Fin.pos k))) ∨
    ConsecutiveOnSites Ω_T A.rim[k] (A.rim[(k.1 + 1) % A.rim.length]'(Nat.mod_lt _ (Fin.pos k))) := by
  obtain ⟨_, _, hCyc, _, _, _, _, _, _, hDisj, _, _, _, _⟩ := hA
  obtain ⟨h1, h2, hjoin⟩ := hCyc.2.2.2.2.2 k
  have h4C := hCyc.1
  have hne : A.rim[k] ≠ A.rim[(k.1 + 1) % A.rim.length]'(Nat.mod_lt _ (by wr_omega)) := by
    intro hEq
    have hidx := (List.Nodup.getElem_inj_iff hCyc.2.1).mp hEq
    have hk := k.2
    by_cases hlast : k.1 + 1 < A.rim.length
    · rw [Nat.mod_eq_of_lt hlast] at hidx; wr_omega
    · have : k.1 + 1 = A.rim.length := by wr_omega
      rw [this, Nat.mod_self] at hidx; wr_omega
  let e := A.rimEdges.getD k.1 0
  have he_mem : e ∈ A.rimEdges.toFinset := by
    rw [List.mem_toFinset]
    have hlen : k.1 < A.rimEdges.length := by rw [hCyc.2.2.2.1]; exact k.2
    dsimp [e]; rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
  by_cases hlt : e < T.m
  · left
    refine ⟨hne, ⟨e, hlt⟩, fun h => Finset.disjoint_left.mp hDisj h he_mem, ?_⟩
    have hfin : (⟨e, h1⟩ : Fin (rimAugGraph T Ω_T).m) = ⟨e, by rw [rimAugGraph_m]; wr_omega⟩ := rfl
    rw [hfin, rimAugGraph_edge_orig hlt] at hjoin
    exact hjoin
  · right
    let idx := e - T.m
    have hidx : idx < Ω_T.length := by dsimp [idx, e] at *; wr_omega
    have hfin : (⟨e, h1⟩ : Fin (rimAugGraph T Ω_T).m) =
        ⟨T.m + idx, by rw [rimAugGraph_m]; wr_omega⟩ := Fin.ext (by dsimp [idx]; wr_omega)
    rw [hfin, rimAugGraph_edge_flagged hidx] at hjoin
    exact ⟨⟨idx, hidx⟩, hjoin.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h2.symm, h1.symm⟩)⟩

theorem cylExtRawGraph_isValid {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hS : (Society.mk T Ω_T).IsValid) (hA : A.IsValid T Ω_T d)
    {nExt : ℕ} {vNewArr ehMark : List ℕ}
    (hExt_iff : ∀ v ∈ cylExtVerts T A, vNewArr.getD v 0 < nExt)
    (hehMark : ∀ j < T.m, ehMark.getD j 0 = 0 ↔ j ∉ A.insideEdges) :
    (cylExtRawGraph T Ω_T A.rim ehMark vNewArr nExt).IsValid := by
  have hΩ_ext : ∀ v ∈ Ω_T, v ∈ cylExtVerts T A := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hS.2.2 v hv), fun h => by
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      exact hA.2.2.2.2.2.2.2.1 v hW (fun hc => hnC (List.mem_toFinset.mpr hc)) hv⟩
  have hC_ext : ∀ v ∈ A.rim, v ∈ cylExtVerts T A := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hA.2.2.2.1 v hv), fun h =>
      (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hv)⟩
  have hedge_ext : ∀ j (hj : j < T.m), j ∉ A.insideEdges →
      (T.edges.getD j (0, 0)).1 ∈ cylExtVerts T A ∧ (T.edges.getD j (0, 0)).2 ∈ cylExtVerts T A := by
    intro j hj hnot
    have hlt := hS.1 _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj]
    constructor
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt.1, fun h => ?_⟩
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      have hinc := hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
      exact hnot (List.mem_toFinset.mp (hinc (Or.inl ⟨hW, fun hc => hnC (List.mem_toFinset.mpr hc)⟩)))
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt.2, fun h => ?_⟩
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      have hinc := hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
      exact hnot (List.mem_toFinset.mp (hinc (Or.inr ⟨hW, fun hc => hnC (List.mem_toFinset.mpr hc)⟩)))
  intro e he
  dsimp only [cylExtRawGraph] at he ⊢
  simp only [List.mem_append] at he
  rcases he with (he1 | he2) | he3
  · simp only [extNonLoopEdgesPrefix, List.mem_filterMap, List.mem_range] at he1
    obtain ⟨j, hj, hsome⟩ := he1
    split_ifs at hsome with hm hne
    injection hsome with hEq; subst hEq
    have ⟨h1, h2⟩ := hedge_ext j hj ((hehMark j hj).mp hm)
    exact ⟨by have := hExt_iff _ h1; wr_omega, by have := hExt_iff _ h2; wr_omega⟩
  · simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he2
    obtain ⟨k, hk, rfl | rfl⟩ := he2
    · have hm1 : Ω_T.getD k 0 ∈ Ω_T := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      have hm2 : Ω_T.getD ((k + 1) % Ω_T.length) 0 ∈ Ω_T := by
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]; exact List.getElem_mem _
      have h1 := hExt_iff _ (hΩ_ext _ hm1)
      have h2 := hExt_iff _ (hΩ_ext _ hm2)
      exact ⟨by wr_omega, by wr_omega⟩
    · have hm1 : Ω_T.getD k 0 ∈ Ω_T := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      have h1 := hExt_iff _ (hΩ_ext _ hm1)
      exact ⟨by wr_omega, by wr_omega⟩
  · simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he3
    obtain ⟨k, hk, rfl | rfl⟩ := he3
    · have hm1 : A.rim.getD k 0 ∈ A.rim := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      have hm2 : A.rim.getD ((k + 1) % A.rim.length) 0 ∈ A.rim := by
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]; exact List.getElem_mem _
      have h1 := hExt_iff _ (hC_ext _ hm1)
      have h2 := hExt_iff _ (hC_ext _ hm2)
      exact ⟨by wr_omega, by wr_omega⟩
    · have hm1 : A.rim.getD k 0 ∈ A.rim := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      have h1 := hExt_iff _ (hC_ext _ hm1)
      exact ⟨by wr_omega, by wr_omega⟩

/-- Any simple shadow `H_ext` of `cylExtRawGraph` satisfies `IsCylExtGraph`. -/
theorem simpleShadow_cylExtRaw_isCylExtGraph {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hS : (Society.mk T Ω_T).IsValid) (hΩ4 : 4 ≤ Ω_T.length) (hA : A.IsValid T Ω_T d)
    {nExt : ℕ} {vOldArr vNewArr ehMark : List ℕ} {H_ext : Graph} {shOrigE : List ℕ}
    (hvOld_mem : ∀ i < nExt, vOldArr.getD i 0 ∈ cylExtVerts T A)
    (hvNew_vOld : ∀ i < nExt, vNewArr.getD (vOldArr.getD i 0) 0 = i)
    (hvOld_vNew : ∀ v ∈ cylExtVerts T A, vNewArr.getD v 0 < nExt ∧ vOldArr.getD (vNewArr.getD v 0) 0 = v)
    (hehMark : ∀ j < T.m, ehMark.getD j 0 = 0 ↔ j ∉ A.insideEdges)
    (hSh : Wram.IsSimpleShadow (cylExtRawGraph T Ω_T A.rim ehMark vNewArr nExt) H_ext shOrigE) :
    IsCylExtGraph T Ω_T A nExt (fun i => vOldArr.getD i 0) (fun v => vNewArr.getD v 0) H_ext := by
  wr_set Hraw := cylExtRawGraph T Ω_T A.rim ehMark vNewArr nExt
  have hSh_n : H_ext.n = nExt + 2 := hSh.1
  have hSh_sim : H_ext.IsSimple := hSh.2.1
  have hSh_adj : H_ext.adj = Hraw.adj := hSh.2.2.1
  have hΩ_ext : ∀ v ∈ Ω_T, v ∈ cylExtVerts T A := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hS.2.2 v hv), fun h => by
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      exact hA.2.2.2.2.2.2.2.1 v hW (fun hc => hnC (List.mem_toFinset.mpr hc)) hv⟩
  have hC_ext : ∀ v ∈ A.rim, v ∈ cylExtVerts T A := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hA.2.2.2.1 v hv), fun h =>
      (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hv)⟩
  have hedge_ext : ∀ j (hj : j < T.m), j ∉ A.insideEdges →
      (T.edges.getD j (0, 0)).1 ∈ cylExtVerts T A ∧ (T.edges.getD j (0, 0)).2 ∈ cylExtVerts T A := by
    intro j hj hnot
    have hlt := hS.1 _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj]
    constructor
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt.1, fun h => ?_⟩
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      have hinc := hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
      exact hnot (List.mem_toFinset.mp (hinc (Or.inl ⟨hW, fun hc => hnC (List.mem_toFinset.mpr hc)⟩)))
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt.2, fun h => ?_⟩
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      have hinc := hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
      exact hnot (List.mem_toFinset.mp (hinc (Or.inr ⟨hW, fun hc => hnC (List.mem_toFinset.mpr hc)⟩)))
  refine ⟨hSh_sim, hSh_n, hvOld_mem, hvNew_vOld, hvOld_vNew, fun i j => ?_⟩
  rw [hSh_adj]
  constructor
  · rintro ⟨hne, e, he, hjoin⟩
    simp only [Hraw, cylExtRawGraph, List.mem_append] at he
    rcases he with (he1 | he2) | he3
    · simp only [extNonLoopEdgesPrefix, List.mem_filterMap, List.mem_range] at he1
      obtain ⟨idx, hidx, hsome⟩ := he1
      split_ifs at hsome with hm hne_e
      injection hsome with hEq; subst hEq
      have hnot := (hehMark idx hidx).mp hm
      have ⟨h1, h2⟩ := hedge_ext idx hidx hnot
      have h1lt := (hvOld_vNew _ h1).1
      have h2lt := (hvOld_vNew _ h2).1
      have h1o := (hvOld_vNew _ h1).2
      have h2o := (hvOld_vNew _ h2).2
      left
      rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        refine ⟨h1lt, h2lt, Or.inl ⟨by rw [h1o, h2o]; exact hne_e, ⟨idx, hidx⟩,
          fun h => hnot (List.mem_toFinset.mp h), ?_⟩⟩
        rw [h1o, h2o]; simp only [Graph.edge, ← List.getD_eq_getElem T.edges (0, 0) hidx]; exact Or.inl ⟨rfl, rfl⟩
      · dsimp only
        refine ⟨h2lt, h1lt, Or.inl ⟨by rw [h1o, h2o]; exact Ne.symm hne_e, ⟨idx, hidx⟩,
          fun h => hnot (List.mem_toFinset.mp h), ?_⟩⟩
        rw [h1o, h2o]; simp only [Graph.edge, ← List.getD_eq_getElem T.edges (0, 0) hidx]; exact Or.inr ⟨rfl, rfl⟩
    · simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at he2
      obtain ⟨k, hk, rfl | rfl⟩ := he2
      · have hk1 : (k + 1) % Ω_T.length < Ω_T.length := Nat.mod_lt _ (by wr_omega)
        have hm1 : Ω_T.getD k 0 ∈ Ω_T := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        have hm2 : Ω_T.getD ((k + 1) % Ω_T.length) 0 ∈ Ω_T := by
          rw [List.getD_eq_getElem _ _ hk1]; exact List.getElem_mem hk1
        have h1 := hvOld_vNew _ (hΩ_ext _ hm1)
        have h2 := hvOld_vNew _ (hΩ_ext _ hm2)
        left
        rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only
          exact ⟨h1.1, h2.1, Or.inr ⟨⟨k, hk⟩, Or.inl ⟨by rw [h1.2, List.getD_eq_getElem _ _ hk]; rfl,
            by rw [h2.2, List.getD_eq_getElem _ _ hk1]⟩⟩⟩
        · dsimp only
          exact ⟨h2.1, h1.1, Or.inr ⟨⟨k, hk⟩, Or.inr ⟨by rw [h2.2, List.getD_eq_getElem _ _ hk1],
            by rw [h1.2, List.getD_eq_getElem _ _ hk]; rfl⟩⟩⟩
      · have hm1 : Ω_T.getD k 0 ∈ Ω_T := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        have h1 := hvOld_vNew _ (hΩ_ext _ hm1)
        rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only; exact Or.inr (Or.inl ⟨rfl, h1.1, by rwa [h1.2]⟩)
        · dsimp only; exact Or.inr (Or.inr (Or.inl ⟨rfl, h1.1, by rwa [h1.2]⟩))
    · simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at he3
      obtain ⟨k, hk, rfl | rfl⟩ := he3
      · have hk1 : (k + 1) % A.rim.length < A.rim.length := Nat.mod_lt _ (by wr_omega)
        have hm1 : A.rim.getD k 0 ∈ A.rim := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        have hm2 : A.rim.getD ((k + 1) % A.rim.length) 0 ∈ A.rim := by
          rw [List.getD_eq_getElem _ _ hk1]; exact List.getElem_mem hk1
        have h1 := hvOld_vNew _ (hC_ext _ hm1)
        have h2 := hvOld_vNew _ (hC_ext _ hm2)
        have hcon := cylExt_consecutive_rim hA (k := ⟨k, hk⟩)
        left
        rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only; refine ⟨h1.1, h2.1, ?_⟩
          rw [h1.2, h2.2, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk1]
          exact hcon
        · dsimp only; refine ⟨h2.1, h1.1, ?_⟩
          rw [h1.2, h2.2, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk1]
          rcases hcon with hExtA | ⟨idx, hidx⟩
          · left; obtain ⟨hneA, jA, hjA, hjj⟩ := hExtA; exact ⟨hneA.symm, jA, hjA, hjj.symm⟩
          · right; refine ⟨idx, ?_⟩
            rcases hidx with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inr ⟨hb, ha⟩
            · exact Or.inl ⟨hb, ha⟩
      · have hm1 : A.rim.getD k 0 ∈ A.rim := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        have h1 := hvOld_vNew _ (hC_ext _ hm1)
        rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1.1, by rwa [h1.2]⟩)))
        · dsimp only; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h1.1, by rwa [h1.2]⟩)))
  · rintro (⟨hi, hj, hExtA | hCons⟩ | ⟨hi_eq, hj, hmem⟩ | ⟨hj_eq, hi, hmem⟩ | ⟨hi_eq, hj, hmem⟩ | ⟨hj_eq, hi, hmem⟩)
    · obtain ⟨hne_v, idx, hnot, hjj⟩ := hExtA
      dsimp only at hne_v hjj
      have hne_ij : i ≠ j := fun h => hne_v (by subst h; rfl)
      have hnot' : idx.1 ∉ A.insideEdges := fun h => hnot (List.mem_toFinset.mpr h)
      have hm0 : ehMark.getD idx.1 0 = 0 := (hehMark idx.1 idx.2).mpr hnot'
      have hne_e : (T.edges.getD idx.1 (0, 0)).1 ≠ (T.edges.getD idx.1 (0, 0)).2 := by
        have hget : T.edges.getD idx.1 (0, 0) = T.edge idx := List.getD_eq_getElem _ _ idx.2
        rw [hget]
        rcases hjj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hne_v
        · rw [h1, h2]; exact hne_v.symm
      refine ⟨hne_ij, (vNewArr.getD (T.edges.getD idx.1 (0, 0)).1 0,
                       vNewArr.getD (T.edges.getD idx.1 (0, 0)).2 0), ?_, ?_⟩
      · simp only [Hraw, cylExtRawGraph, List.mem_append]; left; left
        simp only [extNonLoopEdgesPrefix, List.mem_filterMap, List.mem_range]
        exact ⟨idx.1, idx.2, by split_ifs; rfl⟩
      · have hget : T.edges.getD idx.1 (0, 0) = T.edge idx := List.getD_eq_getElem _ _ idx.2
        rw [hget]
        rcases hjj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨by rw [h1, hvNew_vOld i hi], by rw [h2, hvNew_vOld j hj]⟩
        · right; exact ⟨by rw [h1, hvNew_vOld j hj], by rw [h2, hvNew_vOld i hi]⟩
    · obtain ⟨k, hjk⟩ := hCons
      dsimp only [Fin.getElem_fin] at hjk
      have hk1 : (k.1 + 1) % Ω_T.length < Ω_T.length := Nat.mod_lt _ (by wr_omega)
      have hne_k : Ω_T[k.1]'k.2 ≠ Ω_T[(k.1 + 1) % Ω_T.length]'hk1 := fun hEq => by
        have hidx := (List.Nodup.getElem_inj_iff hS.2.1).mp hEq
        have hk := k.2
        by_cases hl : k.1 + 1 < Ω_T.length
        · rw [Nat.mod_eq_of_lt hl] at hidx; wr_omega
        · have : k.1 + 1 = Ω_T.length := by wr_omega
          rw [this, Nat.mod_self] at hidx; wr_omega
      have hne_ij : i ≠ j := fun h => by
        subst h; rcases hjk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_k (h1.symm.trans h2)
        · exact hne_k (h2.symm.trans h1)
      refine ⟨hne_ij, (vNewArr.getD (Ω_T.getD k.1 0) 0,
                       vNewArr.getD (Ω_T.getD ((k.1 + 1) % Ω_T.length) 0) 0), ?_, ?_⟩
      · simp only [Hraw, cylExtRawGraph, List.mem_append]; left; right
        simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons]
        exact ⟨k.1, k.2, Or.inl rfl⟩
      · rw [List.getD_eq_getElem _ _ k.2, List.getD_eq_getElem _ _ hk1]
        rcases hjk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨by rw [← h1, hvNew_vOld i hi], by rw [← h2, hvNew_vOld j hj]⟩
        · right; exact ⟨by rw [← h2, hvNew_vOld j hj], by rw [← h1, hvNew_vOld i hi]⟩
    · subst i; dsimp only at hmem
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
      refine ⟨by wr_omega, (nExt, vNewArr.getD (Ω_T.getD k 0) 0), ?_, Or.inl ⟨rfl, ?_⟩⟩
      · simp only [Hraw, cylExtRawGraph, List.mem_append]; left; right
        simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons]
        exact ⟨k, hk, Or.inr (Or.inl rfl)⟩
      · rw [List.getD_eq_getElem _ _ hk, hget, hvNew_vOld j hj]
    · subst j; dsimp only at hmem
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
      refine ⟨by wr_omega, (nExt, vNewArr.getD (Ω_T.getD k 0) 0), ?_, Or.inr ⟨rfl, ?_⟩⟩
      · simp only [Hraw, cylExtRawGraph, List.mem_append]; left; right
        simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons]
        exact ⟨k, hk, Or.inr (Or.inl rfl)⟩
      · rw [List.getD_eq_getElem _ _ hk, hget, hvNew_vOld i hi]
    · subst i; dsimp only at hmem
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
      refine ⟨by wr_omega, (nExt + 1, vNewArr.getD (A.rim.getD k 0) 0), ?_, Or.inl ⟨rfl, ?_⟩⟩
      · simp only [Hraw, cylExtRawGraph, List.mem_append]; right
        simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons]
        exact ⟨k, hk, Or.inr (Or.inl rfl)⟩
      · rw [List.getD_eq_getElem _ _ hk, hget, hvNew_vOld j hj]
    · subst j; dsimp only at hmem
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
      refine ⟨by wr_omega, (nExt + 1, vNewArr.getD (A.rim.getD k 0) 0), ?_, Or.inr ⟨rfl, ?_⟩⟩
      · simp only [Hraw, cylExtRawGraph, List.mem_append]; right
        simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons]
        exact ⟨k, hk, Or.inr (Or.inl rfl)⟩
      · rw [List.getD_eq_getElem _ _ hk, hget, hvNew_vOld i hi]

/-- Emit exterior non-loop edges of `T` (with `ehMark[j] == 0` and `u ≠ v`) mapped via `vNew`
into `outE`, returning the count `cnt ≤ T.m`. -/
wram_def cylEmitExtEdges (tE, tM, ehMark, vNew, outE) {
  cnt := 0
  for j in 0 .. tM {
    mk := mem[ehMark + j]
    if mk == 0 {
      u := mem[tE + j + j]
      v := mem[tE + j + j + 1]
      if u == v {
        u := 0; v := 0; mk := 0
      } else {
        nu := mem[vNew + u]
        nv := mem[vNew + v]
        mem[outE + cnt + cnt] := nu
        mem[outE + cnt + cnt + 1] := nv
        cnt := cnt + 1
        nu := 0; nv := 0; u := 0; v := 0; mk := 0
      }
    } else {
      mk := 0
    }
  }
  return cnt
}

def cylEmitExtEdgesSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (T, ehMark, vNew) args => ⨆ (tE : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (outE : ℕ),
    ⌜args = [tE, T.m, ehPtr, vnPtr, outE] ∧ T.IsValid ∧ ehMark.length = T.m ∧ vNew.length = T.n ∧
      tE + T.m + T.m < 2 ^ w ∧ ehPtr + T.m < 2 ^ w ∧ vnPtr + T.n < 2 ^ w ∧
      outE + T.m + T.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list tE (edgeCells T.edges) * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.free outE (T.m + T.m)
  post := fun (T, ehMark, vNew) args v => ⨆ (tE : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (outE : ℕ),
    let es := extNonLoopEdgesPrefix T ehMark vNew T.m
    ⌜args = [tE, T.m, ehPtr, vnPtr, outE] ∧ v = es.length⌝ *
    Assn.list tE (edgeCells T.edges) * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.list outE (Wram.padList (T.m + T.m) (edgeCells es))

private lemma padList_set_two_ext {cap : ℕ} {es : List (ℕ × ℕ)} (h : es.length < cap) (u v : ℕ) :
    ((Wram.padList (cap + cap) (edgeCells es)).set (es.length + es.length) u).set
      (es.length + es.length + 1) v =
    Wram.padList (cap + cap) (edgeCells (es ++ [(u, v)])) := by
  have h1 := Wram.padList_set_two h u v
  simpa [edgeCells, List.flatMap_append] using h1

private lemma edgeCells_get_fst_ext {es : List (ℕ × ℕ)} {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j]'(by rw [length_edgeCells]; wr_omega) = (es.getD j (0, 0)).1 := by
  rw [List.getD_eq_getElem _ _ hj]
  induction es generalizing j with
  | nil => simp at hj
  | cons p tl ih =>
    cases j with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using hj
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append,
        Nat.succ_add, Nat.add_succ, List.getElem_cons_succ]
      exact ih hk

private lemma edgeCells_get_snd_ext {es : List (ℕ × ℕ)} {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j + 1]'(by rw [length_edgeCells]; wr_omega) = (es.getD j (0, 0)).2 := by
  rw [List.getD_eq_getElem _ _ hj]
  induction es generalizing j with
  | nil => simp at hj
  | cons p tl ih =>
    cases j with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using hj
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append,
        Nat.succ_add, Nat.add_succ, List.getElem_cons_succ]
      exact ih hk

theorem cylEmitExtEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylEmitExtEdges) :
    Meets w p f ((cylEmitExtEdgesSpec w).withCost fun x _ => 110 * x.1.m + 35) := by
  sep_enter ⟨T, ehMark, vNew⟩ with hT hehL hvnL htE hehP hvnP hout hw1
  sep_step -- cnt := 0
  sep_apply (show Assn.free outE (T.m + T.m) =
      Assn.list outE (Wram.padList (T.m + T.m) (edgeCells (extNonLoopEdgesPrefix T ehMark vNew 0))) by
    simp [Assn.free, Wram.padList, edgeCells, extNonLoopEdgesPrefix])
  sep_for fun j =>
    ⟨[tE, T.m, ehPtr, vnPtr, outE, (extNonLoopEdgesPrefix T ehMark vNew j).length, j, 0, 0, 0, 0, 0],
     j ≤ T.m, 95 * (T.m - j) + 10,
     [Assn.list tE (edgeCells T.edges), Assn.list ehPtr ehMark, Assn.list vnPtr vNew,
      Assn.list outE (Wram.padList (T.m + T.m) (edgeCells (extNonLoopEdgesPrefix T ehMark vNew j)))]⟩
  · have hle := extNonLoopEdgesPrefix_length_le T ehMark vNew j
    have hpad_len : (Wram.padList (T.m + T.m)
        (edgeCells (extNonLoopEdgesPrefix T ehMark vNew j))).length = T.m + T.m :=
      Wram.length_padList (by rw [length_edgeCells]; wr_omega)
    have htE_len : (edgeCells T.edges).length = T.m + T.m := length_edgeCells _
    have hget1 : (edgeCells T.edges)[j + j]'(by wr_omega) = (T.edges.getD j (0, 0)).1 :=
      edgeCells_get_fst_ext hhi
    have hget2 : (edgeCells T.edges)[j + j + 1]'(by wr_omega) = (T.edges.getD j (0, 0)).2 :=
      edgeCells_get_snd_ext hhi
    have he_lt := hT _ (List.getElem_mem hhi)
    have he1_lt : (T.edges.getD j (0, 0)).1 < T.n := by rw [List.getD_eq_getElem _ _ hhi]; exact he_lt.1
    have he2_lt : (T.edges.getD j (0, 0)).2 < T.n := by rw [List.getD_eq_getElem _ _ hhi]; exact he_lt.2
    have hmk_get : ehMark[j]'(by wr_omega) = ehMark.getD j 0 := (List.getD_eq_getElem ehMark 0 (by wr_omega)).symm
    sep_step -- mk := mem[ehMark + j]
    sep_step -- if mk == 0
    · have hmk0 : ehMark.getD j 0 = 0 := by rw [← hmk_get]; exact hcond
      sep_step; rw [hget1] at hu; subst hu -- u := mem[tE + j + j]
      sep_step; rw [hget2] at hv; subst hv -- v := mem[tE + j + j + 1]
      sep_step -- if u == v
      · have hstep : extNonLoopEdgesPrefix T ehMark vNew (j + 1) = extNonLoopEdgesPrefix T ehMark vNew j := by
          unfold extNonLoopEdgesPrefix
          rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            ite_pos' hmk0, ite_neg' (not_not.mpr hcond_1)]
          simp
        sep_run
      · have hu_lt' : (T.edges.getD j (0, 0)).1 < vNew.length := by rw [hvnL]; exact he1_lt
        have hv_lt' : (T.edges.getD j (0, 0)).2 < vNew.length := by rw [hvnL]; exact he2_lt
        have hnu_eq : vNew[(T.edges.getD j (0, 0)).1]'hu_lt' =
            vNew.getD (T.edges.getD j (0, 0)).1 0 := (List.getD_eq_getElem vNew 0 hu_lt').symm
        have hnv_eq : vNew[(T.edges.getD j (0, 0)).2]'hv_lt' =
            vNew.getD (T.edges.getD j (0, 0)).2 0 := (List.getD_eq_getElem vNew 0 hv_lt').symm
        sep_step; rw [hnu_eq] at hnu; subst hnu -- nu
        sep_step; rw [hnv_eq] at hnv; subst hnv -- nv
        have hstep : extNonLoopEdgesPrefix T ehMark vNew (j + 1) =
            extNonLoopEdgesPrefix T ehMark vNew j ++
              [(vNew.getD (T.edges.getD j (0, 0)).1 0, vNew.getD (T.edges.getD j (0, 0)).2 0)] := by
          unfold extNonLoopEdgesPrefix
          rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            ite_pos' hmk0, ite_pos' hcond_1]
        sep_step; sep_step; sep_step; sep_run
        exact (padList_set_two_ext (by wr_omega) _ _).trans
          (congrArg (fun ps => Wram.padList (T.m + T.m) (edgeCells ps)) hstep.symm)
    · have hmk_ne : ehMark.getD j 0 ≠ 0 := by rw [← hmk_get]; exact hcond
      have hstep : extNonLoopEdgesPrefix T ehMark vNew (j + 1) = extNonLoopEdgesPrefix T ehMark vNew j := by
        simp only [extNonLoopEdgesPrefix, List.range_succ, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, hmk_ne, ↓reduceIte, List.append_nil]
      sep_run
  · sep_run

/-- Emit `(cylExtRawGraph T Ω_T C ehMark vNew nExt).encode` at `dst`, returning the end pointer. -/
wram_def cylEmitExtRaw (extEP rimP : ℕ) (tPtr, ehMark, vNew, nExt, omPtr, omLen, cPtr, cLen, dst) {
  tM := mem[tPtr + 1]
  cnt := extEP(tPtr + 2, tM, ehMark, vNew, dst + 2)
  p1 := rimP(omPtr, omLen, vNew, nExt, dst + 2 + cnt + cnt)
  p2 := rimP(cPtr, cLen, vNew, nExt + 1, p1)
  mem[dst] := nExt + 2
  mem[dst + 1] := cnt + omLen + omLen + cLen + cLen
  return p2
}

def cylExtRawCap (tM omLen cLen : ℕ) : ℕ :=
  2 + 2 * tM + 4 * omLen + 4 * cLen

def cylEmitExtRawSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (T, Ω_T, C, ehMark, vNew, nExt) args =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (omPtr : ℕ) (cPtr : ℕ) (dst : ℕ),
    ⌜args = [tPtr, ehPtr, vnPtr, nExt, omPtr, Ω_T.length, cPtr, C.length, dst] ∧
      T.IsValid ∧ ehMark.length = T.m ∧ vNew.length = T.n ∧
      (∀ v ∈ Ω_T, v < vNew.length) ∧ (∀ v ∈ C, v < vNew.length) ∧
      tPtr + T.encode.length < 2 ^ w ∧ ehPtr + T.m < 2 ^ w ∧ vnPtr + T.n < 2 ^ w ∧
      omPtr + Ω_T.length < 2 ^ w ∧ cPtr + C.length < 2 ^ w ∧
      dst + cylExtRawCap T.m Ω_T.length C.length < 2 ^ w ∧ nExt + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.list omPtr Ω_T * Assn.list cPtr C *
    Assn.free dst (cylExtRawCap T.m Ω_T.length C.length)
  post := fun (T, Ω_T, C, ehMark, vNew, nExt) args v =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (omPtr : ℕ) (cPtr : ℕ) (dst : ℕ),
    let H_raw := cylExtRawGraph T Ω_T C ehMark vNew nExt
    ⌜args = [tPtr, ehPtr, vnPtr, nExt, omPtr, Ω_T.length, cPtr, C.length, dst] ∧
      v = dst + H_raw.encode.length ∧ H_raw.encode.length ≤ cylExtRawCap T.m Ω_T.length C.length⌝ *
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.list omPtr Ω_T * Assn.list cPtr C *
    Assn.list dst H_raw.encode *
    Assn.free v (cylExtRawCap T.m Ω_T.length C.length - H_raw.encode.length)

theorem cylEmitExtRaw_meets {w : ℕ} {p : Program} {f extEP rimP : ℕ}
    (hp : p.procs[f]? = some (cylEmitExtRaw extEP rimP))
    (hext : Meets w p extEP ((cylEmitExtEdgesSpec w).withCost fun x _ => 110 * x.1.m + 35))
    (hrim : Meets w p rimP ((emitRimAndSpokesSpec w).withCost fun x _ => 90 * x.1.length + 35)) :
    Meets w p f ((cylEmitExtRawSpec w).withCost fun x _ =>
      120 * x.1.m + 100 * x.2.1.length + 100 * x.2.2.1.length + 200) := by
  sep_enter ⟨T, Ω_T, C, ehMark, vNew, nExt⟩ with
    hT hehL hvnL hΩlt hClt htFit hehFit hvnFit homFit hcFit hdstFit hn2Fit hw2
  have hcap : cylExtRawCap T.m Ω_T.length C.length =
      2 + (T.m + T.m) + (4 * Ω_T.length + 4 * C.length) := by unfold cylExtRawCap; wr_omega
  have hdst_split : Assn.free dst (cylExtRawCap T.m Ω_T.length C.length) =
      (dst ↦ 0) * (dst + 1 ↦ 0) *
      Assn.free (dst + 2) (T.m + T.m) *
      Assn.free (dst + 2 + (T.m + T.m)) (4 * Ω_T.length + 4 * C.length) := by
    rw [hcap, free_split_ext, free_split_ext]
    have h2 : Assn.free dst 2 = (dst ↦ 0) * (dst + 1 ↦ 0) := by simp [Assn.free, Assn.list]
    rw [h2]; congr 1; congr 1; wr_omega
  sep_apply hdst_split
  sep_apply Wram.list_encode_eq tPtr T
  have ht2_fit : tPtr + 2 + T.m + T.m < 2 ^ w := by have := graph_encode_length T; wr_omega
  sep_step -- tM := mem[tPtr + 1]
  sep_step from (T, ehMark, vNew) -- cnt := extEP(...)
  sep_apply (Wram.list_encode_eq tPtr T).symm
  wr_set es := extNonLoopEdgesPrefix T ehMark vNew T.m
  have hes_le : es.length ≤ T.m := extNonLoopEdgesPrefix_length_le T ehMark vNew T.m
  subst hcnt
  have hreorg : Assn.list (dst + 2) (Wram.padList (T.m + T.m) (edgeCells es)) *
      Assn.free (dst + 2 + (T.m + T.m)) (4 * Ω_T.length + 4 * C.length) =
      Assn.list (dst + 2) (edgeCells es) *
      Assn.free (dst + 2 + es.length + es.length) (4 * Ω_T.length) *
      Assn.free (dst + 2 + es.length + es.length + 4 * Ω_T.length) (4 * C.length) *
      Assn.free (dst + 2 + es.length + es.length + 4 * Ω_T.length + 4 * C.length)
        (T.m + T.m - (es.length + es.length)) := by
    rw [Wram.padList, Assn.list_append, length_edgeCells]
    change Assn.list _ (edgeCells es) *
      Assn.free (dst + 2 + (es.length + es.length)) (T.m + T.m - (es.length + es.length)) *
      Assn.free (dst + 2 + (T.m + T.m)) (4 * Ω_T.length + 4 * C.length) = _
    have h1 : dst + 2 + (es.length + es.length) + (T.m + T.m - (es.length + es.length)) =
        dst + 2 + (T.m + T.m) := by wr_omega
    rw [mul_assoc, ← h1, ← free_split_ext, Nat.add_comm _ (4 * Ω_T.length + 4 * C.length),
      free_split_ext, free_split_ext]
    have ha1 : dst + 2 + (es.length + es.length) = dst + 2 + es.length + es.length := by wr_omega
    have ha2 : dst + 2 + es.length + es.length + (4 * Ω_T.length + 4 * C.length) =
        dst + 2 + es.length + es.length + 4 * Ω_T.length + 4 * C.length := by wr_omega
    rw [ha1, ha2]; ac_rfl
  sep_apply hreorg
  have hp1_fit : dst + 2 + es.length + es.length + 4 * Ω_T.length < 2 ^ w := by
    unfold cylExtRawCap at hdstFit; wr_omega
  sep_step from (Ω_T, vNew, nExt) -- p1 := rimP(...)
  subst hp1
  have hp2_fit : dst + 2 + es.length + es.length + 4 * Ω_T.length + 4 * C.length < 2 ^ w := by
    unfold cylExtRawCap at hdstFit; wr_omega
  sep_step from (C, vNew, nExt + 1) -- p2 := rimP(...)
  subst hp2
  sep_step -- mem[dst] := nExt + 2
  sep_step -- mem[dst + 1] := cnt + omLen + omLen + cLen + cLen
  let H_raw := cylExtRawGraph T Ω_T C ehMark vNew nExt
  have hHm : H_raw.m = es.length + Ω_T.length + Ω_T.length + C.length + C.length := by
    simp only [H_raw, cylExtRawGraph, Graph.m, List.length_append, es, length_rimAndSpokeEdgesPrefix]; wr_omega
  have hHenc_len : H_raw.encode.length = 2 + 2 * es.length + 4 * Ω_T.length + 4 * C.length := by
    rw [graph_encode_length, hHm]; wr_omega
  have hmerge : (dst ↦ nExt + 2) * (dst + 1 ↦ es.length + Ω_T.length + Ω_T.length + C.length + C.length) *
      Assn.list (dst + 2) (edgeCells es) *
      Assn.list (dst + 2 + es.length + es.length) (edgeCells (rimAndSpokeEdgesPrefix Ω_T vNew nExt Ω_T.length)) *
      Assn.list (dst + 2 + es.length + es.length + 4 * Ω_T.length)
        (edgeCells (rimAndSpokeEdgesPrefix C vNew (nExt + 1) C.length)) =
      Assn.list dst H_raw.encode := by
    rw [Wram.list_encode_eq dst H_raw]
    have hHn : H_raw.n = nExt + 2 := rfl
    have hec : edgeCells H_raw.edges =
        edgeCells es ++ edgeCells (rimAndSpokeEdgesPrefix Ω_T vNew nExt Ω_T.length) ++
          edgeCells (rimAndSpokeEdgesPrefix C vNew (nExt + 1) C.length) := by
      simp [H_raw, cylExtRawGraph, es, edgeCells, List.flatMap_append]
    rw [hHn, hHm, hec, Assn.list_append, Assn.list_append, List.length_append,
      length_edgeCells, length_edgeCells, length_rimAndSpokeEdgesPrefix]
    have ha0 : dst + 1 + 1 = dst + 2 := by wr_omega
    have ha1 : dst + 2 + (es.length + es.length) = dst + 2 + es.length + es.length := by wr_omega
    have ha2 : dst + 2 + (es.length + es.length + (2 * Ω_T.length + 2 * Ω_T.length)) =
        dst + 2 + es.length + es.length + 4 * Ω_T.length := by wr_omega
    rw [ha0, ha1, ha2]; ac_rfl
  sep_apply hmerge
  have hrem : T.m + T.m - (es.length + es.length) = cylExtRawCap T.m Ω_T.length C.length - H_raw.encode.length := by
    unfold cylExtRawCap; rw [hHenc_len]; wr_omega
  have hp2_eq : dst + 2 + es.length + es.length + 4 * Ω_T.length + 4 * C.length = dst + H_raw.encode.length := by
    rw [hHenc_len]; wr_omega
  sep_apply (show Assn.free (dst + 2 + es.length + es.length + 4 * Ω_T.length + 4 * C.length)
      (T.m + T.m - (es.length + es.length)) =
      Assn.free (dst + H_raw.encode.length) (cylExtRawCap T.m Ω_T.length C.length - H_raw.encode.length) by
    rw [hp2_eq, hrem])
  have hHenc_le : H_raw.encode.length ≤ cylExtRawCap T.m Ω_T.length C.length := by
    rw [hHenc_len]; unfold cylExtRawCap; wr_omega
  sep_step -- return p2

/-! ## Section 4: `cylPlanarityAndFilter` — planar embedding of `H_ext` and two-hub deletion -/

/-- Run `Planarity.planarityEntry` on `H_ext` (guaranteed planar by `cylExtGraph_embedsIn`),
filter out both hubs `< nExt` into `p0Buf`, build `next/prev/orig`, and return `P_0.m`. -/
wram_def cylPlanarityAndFilter (planP filtEP filtLP bldP : ℕ)
    (o, nb, ed, nExt, mH, hPl, p0Buf) {
  ok := planP(o, nb, ed, nExt + 2, mH, hPl)
  if ok == 0 {
    return 0
  } else {
    rn := mem[hPl]
    rm := mem[hPl + 1]
    pEnds := mem[hPl + 2]
    pOff := mem[hPl + 4]
    pRot := mem[hPl + 5]
    p0Ends := p0Buf
    p0Off := p0Buf + mH + mH
    p0Rot := p0Off + nExt + 1
    p0Next := p0Rot + mH + mH
    p0Prev := p0Next + mH + mH
    p0Orig := p0Prev + mH + mH
    eIdx := p0Orig + mH + mH
    m0 := filtEP(pEnds, mH, nExt, p0Ends, eIdx)
    d2 := filtLP(pOff, pRot, eIdx, nExt, p0Off, p0Rot)
    x := bldP(p0Off, p0Rot, nExt, p0Next, p0Prev, p0Orig)
    return m0
  }
}

/-- Bundled filtered `PosRot` properties returned by `cylPlanarityAndFilter` (directly from
`cylExtGraph_filter_hubs`). -/
def CylP0Props (T : Graph) (Ω_T : List ℕ) (_d : ℕ) (A : RimAnswer)
    (nExt : ℕ) (vOld vNew : ℕ → ℕ) (P_0 : PosRot) : Prop :=
  P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.toMap.eulerChar = 2 ∧ P_0.n = nExt ∧
  (∀ e < P_0.m, (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2) ∧
  (∀ u < nExt, ∀ v < nExt,
    (ExtEdgeAdj T A (vOld u) (vOld v) ∨ ConsecutiveOnSites Ω_T (vOld u) (vOld v)) →
    ∃ d0 < 2 * P_0.m, P_0.origin d0 = u ∧ P_0.target d0 = v) ∧
  (∀ d_out (hd_out : d_out < 2 * P_0.m),
    P_0.origin d_out = vNew (Ω_T.getD 0 0) →
    P_0.target d_out = vNew (Ω_T.getD 1 0) →
    ∀ d_in (hd_in : d_in < 2 * P_0.m),
    P_0.origin d_in = vNew (A.rim.getD 0 0) →
    P_0.target d_in = vNew (A.rim.getD 1 0) →
    (∃ isEven_out : Bool,
      let f_out : Fin P_0.toMap.F :=
        if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_out = Ω_T.length ∧
      ∀ i : Fin Ω_T.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = Ω_T[i]) ∧
    (∀ isEven_out : Bool,
      let f_out : Fin P_0.toMap.F :=
        if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      (P_0.toMap.faceLength f_out = Ω_T.length ∧
        ∀ i : Fin Ω_T.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = Ω_T[i]) →
      ∃ isEven_in : Bool,
        let f_in : Fin P_0.toMap.F :=
          if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_in = A.rim.length ∧
        (∀ i : Fin A.rim.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in).1 / 2)) = A.rim[i]) ∧
        ¬ P_0.toMap.SameFace f_out f_in))

def cylPlanarityAndFilterSpec (w : ℕ) :
    Spec (Graph × List ℕ × ℕ × RimAnswer × ℕ × (ℕ → ℕ) × (ℕ → ℕ) × Graph) where
  pre := fun (T, Ω_T, d, A, nExt, vOld, vNew, H_ext) args =>
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (hPl : ℕ) (p0Buf : ℕ),
    ⌜args = [o, nb, ed, nExt, H_ext.m, hPl, p0Buf] ∧
      (Society.mk T Ω_T).IsValid ∧ 4 ≤ Ω_T.length ∧ FourNeighbourOff T Ω_T ∧
      A.IsValid T Ω_T d ∧ IsCylExtGraph T Ω_T A nExt vOld vNew H_ext ∧
      hPl + planaritySpace (nExt + 2) H_ext.m < 2 ^ w ∧
      p0Buf + p0BufSpace nExt H_ext.m < 2 ^ w ∧
      (hPl + planaritySpace (nExt + 2) H_ext.m ≤ o ∨ o + nExt + 3 ≤ hPl) ∧
      (hPl + planaritySpace (nExt + 2) H_ext.m ≤ nb ∨ nb + 2 * H_ext.m ≤ hPl) ∧
      (hPl + planaritySpace (nExt + 2) H_ext.m ≤ ed ∨ ed + 2 * H_ext.m ≤ hPl) ∧
      (hPl + planaritySpace (nExt + 2) H_ext.m ≤ p0Buf ∨ p0Buf + p0BufSpace nExt H_ext.m ≤ hPl) ∧
      4 * H_ext.m + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Wram.incAssn o nb ed H_ext *
    Assn.free hPl (planaritySpace (nExt + 2) H_ext.m) *
    Assn.free p0Buf (p0BufSpace nExt H_ext.m)
  post := fun (T, Ω_T, d, A, nExt, vOld, vNew, H_ext) args v =>
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (hPl : ℕ) (p0Buf : ℕ) (P_0 : PosRot),
    ⌜args = [o, nb, ed, nExt, H_ext.m, hPl, p0Buf] ∧
      v = P_0.m ∧ P_0.m ≤ H_ext.m ∧ CylP0Props T Ω_T d A nExt vOld vNew P_0⌝ *
    Wram.incAssn o nb ed H_ext *
    Assn.block hPl (planaritySpace (nExt + 2) H_ext.m) *
    posRotBufAssn p0Buf nExt H_ext.m P_0

private lemma cyl_unpack_planarity_fail {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {pre post : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    {H : Graph} {hPl ok : ℕ} (hok : ok = 0)
    (hsub : ¬ H.EmbedsIn 2 True → SE w p names l c (pre ++ post) s Q) :
    SE w p names l c (pre ++
      (if ok = 0 then ⌜¬ H.EmbedsIn 2 True⌝
       else ⨆ R : RotationSystem,
         ⌜R.Contains H ∧ R.IsSphereEmbedding ∧
           R.n' ≤ max H.n 2 ∧ R.m' ≤ H.m + max H.n 2⌝ * rotSystem hPl R) :: post) s Q := by
  unfold SE at hsub ⊢
  intro st ω hp hf cr hpre hd hin hok_a hw
  rw [ite_pos' hok] at hpre
  have hrew : (pre ++ ⌜¬ H.EmbedsIn 2 True⌝ :: post).prod =
      ⌜¬ H.EmbedsIn 2 True⌝ * (pre ++ post).prod := by
    simp only [List.prod_append, List.prod_cons]; ac_rfl
  rw [hrew] at hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hpre_r, hpure_rest⟩ := hpre
  obtain ⟨hp_h, hrest_h, cp, crest, _, rfl, rfl, ⟨hnp, rfl, rfl⟩, hrest⟩ := hpure_rest
  rw [Heap.empty_union] at hd12 hd hin hok_a
  rw [Int.zero_add]
  exact hsub hnp st ω (h1.union hrest_h) hf (c1 + crest)
    ⟨h1, hrest_h, c1, crest, hd12, rfl, rfl, hpre_r, hrest⟩ hd hin hok_a hw

private lemma cyl_unpack_planarity_ok {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {pre post : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    {H : Graph} {hPl ok : ℕ} (hok : ok ≠ 0)
    (hsub : ∀ (R : RotationSystem) (pEnds pOrig pOff pRot : ℕ),
      R.Contains H → R.IsSphereEmbedding →
      R.n' ≤ max H.n 2 → R.m' ≤ H.m + max H.n 2 →
      SE w p names l c (pre ++
        [Assn.list hPl [R.n', R.m', pEnds, pOrig, pOff, pRot],
         Assn.list pEnds (edgeCells R.ends),
         Assn.list pOrig (R.isOrig.map Bool.toNat),
         Assn.list pOff R.rotOffsets,
         Assn.list pRot R.rot.flatten] ++ post) s Q) :
    SE w p names l c (pre ++
      (if ok = 0 then ⌜¬ H.EmbedsIn 2 True⌝
       else ⨆ R : RotationSystem,
         ⌜R.Contains H ∧ R.IsSphereEmbedding ∧
           R.n' ≤ max H.n 2 ∧ R.m' ≤ H.m + max H.n 2⌝ * rotSystem hPl R) :: post) s Q := by
  unfold SE at hsub ⊢
  intro st ω hp hf cr hpre hd hin hok_a hw
  rw [ite_neg' hok] at hpre
  have hrew : (pre ++ (⨆ R : RotationSystem,
      ⌜R.Contains H ∧ R.IsSphereEmbedding ∧
        R.n' ≤ max H.n 2 ∧ R.m' ≤ H.m + max H.n 2⌝ * rotSystem hPl R) :: post).prod =
      ⨆ (R : RotationSystem) (pEnds : ℕ) (pOrig : ℕ) (pOff : ℕ) (pRot : ℕ),
        ⌜R.Contains H ∧ R.IsSphereEmbedding ∧
          R.n' ≤ max H.n 2 ∧ R.m' ≤ H.m + max H.n 2⌝ *
        (pre ++ [Assn.list hPl [R.n', R.m', pEnds, pOrig, pOff, pRot],
          Assn.list pEnds (edgeCells R.ends),
          Assn.list pOrig (R.isOrig.map Bool.toNat),
          Assn.list pOff R.rotOffsets,
          Assn.list pRot R.rot.flatten] ++ post).prod := by
    unfold rotSystem
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      Assn.iSup_mul, Assn.mul_iSup]
    congr 1; funext R; congr 1; funext pEnds; congr 1; funext pOrig; congr 1; funext pOff; congr 1; funext pRot
    ac_rfl
  rw [hrew] at hpre
  simp only [Assn.mul_iSup, Assn.iSup_apply] at hpre
  obtain ⟨R, pEnds, pOrig, pOff, pRot, hpre'⟩ := hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hpre_r, hpure_rest⟩ := hpre'
  obtain ⟨hp_h, hrest_h, cp, crest, _, rfl, rfl, ⟨⟨hRC, hRSph, hRn, hRm⟩, rfl, rfl⟩, hrest⟩ := hpure_rest
  rw [Heap.empty_union] at hd12 hd hin hok_a
  rw [Int.zero_add]
  exact hsub R pEnds pOrig pOff pRot hRC hRSph hRn hRm st ω (h1.union hrest_h) hf (c1 + crest)
    ⟨h1, hrest_h, c1, crest, hd12, rfl, rfl, hpre_r, hrest⟩ hd hin hok_a hw

private def cylPlanarityCoreSpec (w : ℕ) :
    Spec (Graph × List ℕ × ℕ × RimAnswer × ℕ × (ℕ → ℕ) × (ℕ → ℕ) × Graph) where
  pre := (cylPlanarityAndFilterSpec w).pre
  post := fun (T, Ω_T, d, A, nExt, vOld, vNew, H_ext) args v =>
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (hPl : ℕ) (p0Buf : ℕ) (P_0 : PosRot),
    ⌜args = [o, nb, ed, nExt, H_ext.m, hPl, p0Buf] ∧
      v = P_0.m ∧ P_0.m ≤ H_ext.m ∧ CylP0Props T Ω_T d A nExt vOld vNew P_0⌝ *
    Wram.incAssn o nb ed H_ext *
    posRotBufAssn p0Buf nExt H_ext.m P_0

private lemma cyl_filterEdges_rot_eq (R : RotationSystem) (nExt mH : ℕ) :
    let kept := keptEdgesPrefix R.ends nExt mH
    let eIdx := eIdxFun R.ends nExt R.m' mH
    let P_0 := R.toPosRot.filterEdges nExt id id kept eIdx
    P_0.rot = (List.range nExt).map (filtRotOf R.rot (eIdxArrPrefix R.ends nExt R.m' mH)) := by
  intro kept eIdx P_0
  simp only [P_0, PosRot.filterEdges, RotationSystem.toPosRot, id_eq]
  congr 1; funext u; unfold filtRotOf eIdx eIdxFun; congr 1; funext d; dsimp only; split_ifs <;> rfl

private lemma cyl_filterEdges_ends_eq (R : RotationSystem) (nExt mH : ℕ) :
    let kept := keptEdgesPrefix R.ends nExt mH
    let eIdx := eIdxFun R.ends nExt R.m' mH
    let P_0 := R.toPosRot.filterEdges nExt id id kept eIdx
    P_0.ends = keptEndsPrefix R.ends nExt mH := by
  simp [PosRot.filterEdges, RotationSystem.toPosRot, keptEndsPrefix]

private theorem cyl_heap_disj_ico_posRotBufAssn {p0Buf nExt mH a n : ℕ} {P_0 : PosRot}
    (hV : P_0.IsValid) {h : Heap} {c : ℤ}
    (hh : posRotBufAssn p0Buf nExt mH P_0 h c)
    (hdisj : p0Buf + p0BufSpace nExt mH ≤ a ∨ a + n ≤ p0Buf) :
    ∀ x ∈ Set.Ico a (a + n), h x = none := by
  unfold posRotBufAssn at hh
  have hsp : p0BufSpace nExt mH = 2 * nExt + 11 * mH + 5 := rfl
  obtain ⟨hb1, hb2, _, _, _, rfl, _, h11, h12⟩ := hh
  obtain ⟨hb1a, hb1b, _, _, _, rfl, _, h21, h22⟩ := h11
  obtain ⟨hb2a, hb2b, _, _, _, rfl, _, h31, h32⟩ := h21
  obtain ⟨hb3a, hb3b, _, _, _, rfl, _, h41, h42⟩ := h31
  obtain ⟨hb4a, hb4b, _, _, _, rfl, _, h51, h52⟩ := h41
  obtain ⟨hb5a, hb5b, _, _, _, rfl, _, h61, h62⟩ := h51
  obtain ⟨hb6a, hb6b, _, _, _, rfl, _, h71, h72⟩ := h61
  obtain ⟨hb7a, hb7b, _, _, _, rfl, _, h81, h82⟩ := h71
  obtain ⟨hb8a, hb8b, _, _, _, rfl, _, h91, h92⟩ := h81
  obtain ⟨hb9a, hb9b, _, _, _, rfl, _, h101, h102⟩ := h91
  obtain ⟨hb10a, hb10b, _, _, _, rfl, _, h111, h112⟩ := h101
  obtain ⟨hb11a, hb11b, _, _, _, rfl, _, h121, h122⟩ := h111
  obtain ⟨⟨hPn, hPm⟩, rfl, _⟩ := h121
  have hle_e : (edgeCells P_0.ends).length = 2 * P_0.m := by rw [length_edgeCells, hV.ends_len]; wr_omega
  have hle_off : (posRotOffsets P_0).length = nExt + 1 := by rw [posRotOffsets, length_offsets, hPn]
  have hle_flat : P_0.rot.flatten.length = 2 * P_0.m := by rw [hV.rot_perm.length_eq, List.length_range]
  have hle_nx : (posRotNextList P_0).length = 2 * P_0.m := by simp [posRotNextList]
  have hle_pr : (posRotPrevList P_0).length = 2 * P_0.m := by simp [posRotPrevList]
  have hle_og : (posRotOrigList P_0).length = 2 * P_0.m := by simp [posRotOrigList]
  have hd_u : ∀ {x y : Heap} {z : ℕ}, x z = none → y z = none → (x.union y) z = none :=
    fun hx hy => by rw [Heap.union_apply_of_none hx]; exact hy
  intro x hx
  refine hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u (hd_u ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rfl
  · exact heap_disj_ico_list h122 (by wr_omega) x hx
  · exact heap_disj_ico_block h112 (by wr_omega) x hx
  · exact heap_disj_ico_list h102 (by wr_omega) x hx
  · exact heap_disj_ico_list h92 (by wr_omega) x hx
  · exact heap_disj_ico_block h82 (by wr_omega) x hx
  · exact heap_disj_ico_list h72 (by wr_omega) x hx
  · exact heap_disj_ico_block h62 (by wr_omega) x hx
  · exact heap_disj_ico_list h52 (by wr_omega) x hx
  · exact heap_disj_ico_block h42 (by wr_omega) x hx
  · exact heap_disj_ico_list h32 (by wr_omega) x hx
  · exact heap_disj_ico_block h22 (by wr_omega) x hx
  · exact heap_disj_ico_block h12 (by wr_omega) x hx

private theorem cyl_heap_disj_ico_incAssn {o nb ed a n : ℕ} {H : Graph} (hHs : H.IsSimple)
    {h : Heap} {c : ℤ} (hh : Wram.incAssn o nb ed H h c)
    (hdo : o + (H.n + 1) ≤ a ∨ a + n ≤ o)
    (hdnb : nb + 2 * H.m ≤ a ∨ a + n ≤ nb)
    (hded : ed + 2 * H.m ≤ a ∨ a + n ≤ ed) :
    ∀ x ∈ Set.Ico a (a + n), h x = none := by
  rw [wram_incAssn_eq_planarity hHs] at hh
  unfold incArrays at hh
  have hlo : (incOffsets H).length = H.n + 1 := length_incOffsets H
  have hlnb : (incNbrs H).length = 2 * H.m := length_incNbrs hHs
  have hled : (incEdges H).length = 2 * H.m := (length_incEdges_eq_incNbrs H).trans hlnb
  exact heap_disj_ico_star hh
    (fun h1 c1 h1' => heap_disj_ico_star h1'
      (fun _ _ h' => heap_disj_ico_list h' (by rw [hlo]; exact hdo))
      (fun _ _ h' => heap_disj_ico_list h' (by rw [hlnb]; exact hdnb)))
    (fun _ _ h' => heap_disj_ico_list h' (by rw [hled]; exact hded))

private lemma cyl_split_p0Buf (p0Buf nExt mH rM : ℕ) (hrM : rM ≤ nExt + mH + 4) :
    Assn.free p0Buf (p0BufSpace nExt mH) =
    Assn.free p0Buf (mH + mH) *
    Assn.free (p0Buf + 2 * mH) (nExt + 1) *
    Assn.free (p0Buf + 2 * mH + nExt + 1) (2 * mH) *
    Assn.free (p0Buf + 4 * mH + nExt + 1) (2 * mH) *
    Assn.free (p0Buf + 6 * mH + nExt + 1) (2 * mH) *
    Assn.free (p0Buf + 8 * mH + nExt + 1) (2 * mH) *
    Assn.free (p0Buf + 10 * mH + nExt + 1) rM *
    Assn.free (p0Buf + 10 * mH + nExt + 1 + rM) (nExt + mH + 4 - rM) := by
  have hsp : p0BufSpace nExt mH = 2 * nExt + 11 * mH + 5 := rfl
  have h1 := free_split_ext p0Buf (2 * mH) (2 * nExt + 9 * mH + 5)
  have h2 := free_split_ext (p0Buf + 2 * mH) (nExt + 1) (nExt + 9 * mH + 4)
  have h3 := free_split_ext (p0Buf + 2 * mH + nExt + 1) (2 * mH) (nExt + 7 * mH + 4)
  have h4 := free_split_ext (p0Buf + 4 * mH + nExt + 1) (2 * mH) (nExt + 5 * mH + 4)
  have h5 := free_split_ext (p0Buf + 6 * mH + nExt + 1) (2 * mH) (nExt + 3 * mH + 4)
  have h6 := free_split_ext (p0Buf + 8 * mH + nExt + 1) (2 * mH) (nExt + mH + 4)
  have h7 := free_split_ext (p0Buf + 10 * mH + nExt + 1) rM (nExt + mH + 4 - rM)
  conv_lhs =>
    rw [show p0BufSpace nExt mH = 2 * mH + (2 * nExt + 9 * mH + 5) by wr_omega, h1,
      show 2 * nExt + 9 * mH + 5 = (nExt + 1) + (nExt + 9 * mH + 4) by wr_omega, h2,
      show p0Buf + 2 * mH + (nExt + 1) = p0Buf + 2 * mH + nExt + 1 by wr_omega,
      show nExt + 9 * mH + 4 = 2 * mH + (nExt + 7 * mH + 4) by wr_omega, h3,
      show p0Buf + 2 * mH + nExt + 1 + 2 * mH = p0Buf + 4 * mH + nExt + 1 by wr_omega,
      show nExt + 7 * mH + 4 = 2 * mH + (nExt + 5 * mH + 4) by wr_omega, h4,
      show p0Buf + 4 * mH + nExt + 1 + 2 * mH = p0Buf + 6 * mH + nExt + 1 by wr_omega,
      show nExt + 5 * mH + 4 = 2 * mH + (nExt + 3 * mH + 4) by wr_omega, h5,
      show p0Buf + 6 * mH + nExt + 1 + 2 * mH = p0Buf + 8 * mH + nExt + 1 by wr_omega,
      show nExt + 3 * mH + 4 = 2 * mH + (nExt + mH + 4) by wr_omega, h6,
      show p0Buf + 8 * mH + nExt + 1 + 2 * mH = p0Buf + 10 * mH + nExt + 1 by wr_omega,
      show nExt + mH + 4 = rM + (nExt + mH + 4 - rM) by wr_omega, h7,
      show Assn.free p0Buf (2 * mH) = Assn.free p0Buf (mH + mH) by rw [show 2 * mH = mH + mH by wr_omega]]
  ac_rfl

private theorem cylPlanarityCore_meets {w : ℕ} {p : Program} {f planP filtEP filtLP bldP : ℕ}
    (hproc : p.procs[f]? = some (cylPlanarityAndFilter planP filtEP filtLP bldP))
    (hplan : Meets w p planP ((planaritySpec w).withCost fun G _ => 7500 * (G.n + G.m + 1)))
    (hfiltE : Meets w p filtEP ((filterRotEdgesSpec w).withCost fun x _ => 95 * x.2.1 + 35))
    (hfiltL : Meets w p filtLP ((filterRotListsSpec w).withCost fun x _ => 100 * x.2.2.1 + 185 * x.1.m' + 55))
    (hbld : Meets w p bldP ((buildNextPrevOrigSpec w).withCost fun P _ => 100 * P.n + 185 * P.m + 55)) :
    Meets w p f ((cylPlanarityCoreSpec w).withCost fun x _ =>
      8200 * (x.2.2.2.2.1 + x.2.2.2.2.2.2.2.m + 3)) := by
  sep_enter ⟨T, Ω_T, d, A, nExt, vOld, vNew, H_ext⟩ with
    hST hΩ4 h4n hA hH hhPl hp0Buf hdo hdnb hded hdp0 h4m hw4
  have hHn : H_ext.n = nExt + 2 := hH.2.1
  have hHs : H_ext.IsSimple := hH.1
  have hsp_eq : p0BufSpace nExt H_ext.m = 2 * nExt + 11 * H_ext.m + 5 := rfl
  have hhPl' : hPl + planaritySpace H_ext.n H_ext.m < 2 ^ w := by rw [hHn]; exact hhPl
  sep_apply (wram_incAssn_eq_planarity hHs o nb ed)
  sep_apply (show Assn.free hPl (planaritySpace (nExt + 2) H_ext.m) =
      Assn.free hPl (planaritySpace H_ext.n H_ext.m) by rw [hHn])
  sep_step from H_ext -- ok := planP(o, nb, ed, nExt + 2, mH, hPl)
  sep_step -- if ok == 0
  · refine cyl_unpack_planarity_fail (pre := [_, _]) (post := []) hcond fun hnp => ?_
    exact absurd (cylExtGraph_embedsIn hST hΩ4 hA hH) hnp
  · refine cyl_unpack_planarity_ok (pre := [_, _]) (post := []) hcond
      fun R_rot pEnds pOrig pOff pRot hRC hRSph hRn_le hRm_le => ?_
    have hRV : R_rot.IsValid := hRSph.1
    have hRends_len : R_rot.ends.length = R_rot.m' := hRV.2.1
    have hRrot_len : R_rot.rot.length = R_rot.n' := hRV.2.2.2.1
    have hRoff_len : R_rot.rotOffsets.length = R_rot.n' + 1 := length_offsets R_rot.n' _
    have hRflat_len : R_rot.rot.flatten.length = 2 * R_rot.m' := by
      rw [hRV.2.2.2.2.2.2.2.length_eq, List.length_range]
    have hHm_le : H_ext.m ≤ R_rot.m' := hRC.2.1
    have hnE_le : nExt ≤ R_rot.n' := by have := hRC.1; wr_omega
    have hRm_bound : R_rot.m' ≤ nExt + H_ext.m + 4 := by wr_omega
    sep_words
    sep_apply (cyl_split_p0Buf p0Buf nExt H_ext.m R_rot.m' hRm_bound)
    sep_step; sep_step -- rn, rm
    sep_step with hpEnds; subst hpEnds
    sep_step with hpOff; subst hpOff
    sep_step with hpRot; subst hpRot
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hRends_ec : (edgeCells R_rot.ends).length = 2 * R_rot.ends.length := by
      rw [length_edgeCells]; wr_omega
    sep_step from (R_rot.ends, H_ext.m, nExt) -- m0 := filtEP(...)
    wr_set kept := keptEdgesPrefix R_rot.ends nExt H_ext.m
    wr_set eIdxArr := eIdxArrPrefix R_rot.ends nExt R_rot.m' H_ext.m
    wr_set eIdx := eIdxFun R_rot.ends nExt R_rot.m' H_ext.m
    wr_set P_0 := R_rot.toPosRot.filterEdges nExt id id kept eIdx
    have hkept_nd : kept.Nodup := keptEdgesPrefix_nodup R_rot.ends nExt H_ext.m
    have hkept_iff : ∀ e, e ∈ kept ↔
        e < H_ext.m ∧ (R_rot.ends.getD e (0, 0)).1 < nExt ∧ (R_rot.ends.getD e (0, 0)).2 < nExt :=
      fun _ => mem_keptEdgesPrefix_iff
    have heIdx_some : ∀ e j, eIdx e = some j ↔ ∃ hj : j < kept.length, kept[j]'hj = e :=
      fun e j => eIdxFun_some_iff hHm_le e j
    have hfh := cylExtGraph_filter_hubs hST hΩ4 h4n hA hH hRC hRSph hkept_nd hkept_iff heIdx_some
    obtain ⟨hP0_val, hP0_cl, hP0_χ, hP0_n, hP0_ll, hP0_adj, hP0_rims⟩ := hfh
    have hP0_m : P_0.m = kept.length := rfl
    have hP0_m_le : P_0.m ≤ H_ext.m := length_keptEdgesPrefix_le R_rot.ends nExt H_ext.m
    have hP0_rot_eq : P_0.rot = (List.range nExt).map (filtRotOf R_rot.rot eIdxArr) :=
      cyl_filterEdges_rot_eq R_rot nExt H_ext.m
    have hP0_ends_eq : P_0.ends = keptEndsPrefix R_rot.ends nExt H_ext.m :=
      cyl_filterEdges_ends_eq R_rot nExt H_ext.m
    have hfilt_eq : ∀ u < nExt, P_0.rot.getD u [] = filtRotOf R_rot.rot eIdxArr u := fun u hu => by
      rw [hP0_rot_eq, List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
    have hstart_filt : start (filtRotOf R_rot.rot eIdxArr) nExt = 2 * P_0.m := by
      have h1 := posRot_start_eq_two_m hP0_val; rw [hP0_n] at h1; rw [← h1]
      unfold start; congr 1
      refine List.ext_getElem (by simp) fun u hu _ => ?_
      simp only [List.length_map, List.length_range] at hu
      simp only [List.getElem_map, List.getElem_range]; rw [hfilt_eq u hu]
    have hcode_le : ∀ d < 2 * R_rot.m', eIdxArr.getD (d / 2) 0 ≤ 2 * H_ext.m := fun d _ => by
      have ⟨_, hs⟩ := eIdxArrPrefix_getD (ends := R_rot.ends) (nB := nExt) (m' := R_rot.m')
        (e := d / 2) hHm_le
      wr_set v := (eIdxArrPrefix R_rot.ends nExt R_rot.m' H_ext.m).getD (d / 2) 0
      rcases Nat.eq_zero_or_pos v with hz | hpos
      · wr_omega
      · obtain ⟨hj, _⟩ := (hs (v - 1)).mp (by wr_omega)
        have := length_keptEdgesPrefix_le R_rot.ends nExt H_ext.m; wr_omega
    have hoff_eq : offsets nExt (filtRotOf R_rot.rot eIdxArr) = posRotOffsets P_0 := by
      unfold posRotOffsets; rw [hP0_n]
      refine List.ext_getElem (by simp [length_offsets]) fun i hi _ => ?_
      rw [length_offsets] at hi
      rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
        offsets_getD _ (by wr_omega), offsets_getD _ (by wr_omega)]
      unfold start; congr 1
      refine List.ext_getElem (by simp) fun u hu _ => ?_
      simp only [List.length_map, List.length_range] at hu
      simp only [List.getElem_map, List.getElem_range]; rw [hfilt_eq u (by wr_omega)]
    have htgt_eq : targets nExt (filtRotOf R_rot.rot eIdxArr) = P_0.rot.flatten := by
      rw [posRot_flatten_eq_targets hP0_val, hP0_n]
      unfold targets; apply congrArg List.flatten
      refine List.ext_getElem (by simp) fun u hu _ => ?_
      simp only [List.length_map, List.length_range] at hu
      simp only [List.getElem_map, List.getElem_range]; rw [hfilt_eq u hu]
    have heIdx_len : eIdxArr.length = R_rot.m' := length_eIdxArrPrefix R_rot.ends nExt R_rot.m' H_ext.m
    sep_apply (show Assn.list (p0Buf + 10 * H_ext.m + nExt + 1)
        (eIdxArrPrefix R_rot.ends nExt R_rot.ends.length H_ext.m) =
        Assn.list (p0Buf + 10 * H_ext.m + nExt + 1) eIdxArr by rw [hRends_len])
    sep_step from (R_rot, eIdxArr, nExt, 2 * H_ext.m) -- d2 := filtLP(...)
    have hrot_split :
        Assn.list (p0Buf + 2 * H_ext.m + nExt + 1)
          (Wram.padList (2 * H_ext.m) (targets nExt (filtRotOf R_rot.rot eIdxArr))) =
        Assn.list (p0Buf + 2 * H_ext.m + nExt + 1) P_0.rot.flatten *
        Assn.free (p0Buf + 2 * H_ext.m + nExt + 1 + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m) := by
      rw [htgt_eq, Wram.padList, Assn.list_append, hP0_val.rot_perm.length_eq, List.length_range]; rfl
    have hsplit_2m : ∀ a, Assn.free a (2 * H_ext.m) =
        Assn.free a (2 * P_0.m) * Assn.free (a + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m) := fun a => by
      conv_lhs => rw [show 2 * H_ext.m = 2 * P_0.m + (2 * H_ext.m - 2 * P_0.m) by wr_omega]
      exact free_split_ext _ _ _
    sep_apply (congrArg (Assn.list (p0Buf + 2 * H_ext.m)) hoff_eq)
    sep_apply hrot_split
    sep_apply (hsplit_2m (p0Buf + 4 * H_ext.m + nExt + 1))
    sep_apply (hsplit_2m (p0Buf + 6 * H_ext.m + nExt + 1))
    sep_apply (hsplit_2m (p0Buf + 8 * H_ext.m + nExt + 1))
    have hp0Off_w : p0Off + P_0.n + 1 < 2 ^ w := by rw [hP0_n]; wr_omega
    sep_step from P_0 -- x := bldP(...)
    have hends_split :
        Assn.list p0Buf (Wram.padList (H_ext.m + H_ext.m) (edgeCells (keptEndsPrefix R_rot.ends nExt H_ext.m))) =
        Assn.list p0Buf (edgeCells P_0.ends) * Assn.free (p0Buf + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m) := by
      rw [← hP0_ends_eq, Wram.padList, Assn.list_append, length_edgeCells, hP0_val.ends_len]
      rw [show P_0.m + P_0.m = 2 * P_0.m by wr_omega, show H_ext.m + H_ext.m = 2 * H_ext.m by wr_omega]; rfl
    have heidx_blk :
        Assn.list (p0Buf + 10 * H_ext.m + nExt + 1) eIdxArr *
        Assn.free (p0Buf + 10 * H_ext.m + nExt + 1 + R_rot.m') (nExt + H_ext.m + 4 - R_rot.m') ≤
        Assn.block (p0Buf + 10 * H_ext.m + nExt + 1) (nExt + H_ext.m + 4) := by
      have hcat : Assn.list (p0Buf + 10 * H_ext.m + nExt + 1) eIdxArr *
          Assn.free (p0Buf + 10 * H_ext.m + nExt + 1 + R_rot.m') (nExt + H_ext.m + 4 - R_rot.m') =
          Assn.list (p0Buf + 10 * H_ext.m + nExt + 1)
            (eIdxArr ++ List.replicate (nExt + H_ext.m + 4 - R_rot.m') 0) := by
        rw [Assn.list_append, heIdx_len]; rfl
      rw [hcat]
      exact Assn.list_le_block (by simp [heIdx_len]; wr_omega)
    sep_apply (wram_incAssn_eq_planarity hHs o nb ed).symm
    sep_apply hends_split
    sep_apply (Assn.free_le_block (p0Buf + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m))
    sep_apply (Assn.free_le_block (p0Buf + 2 * H_ext.m + nExt + 1 + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m))
    sep_apply (Assn.free_le_block (p0Buf + 4 * H_ext.m + nExt + 1 + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m))
    sep_apply (Assn.free_le_block (p0Buf + 6 * H_ext.m + nExt + 1 + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m))
    sep_apply (Assn.free_le_block (p0Buf + 8 * H_ext.m + nExt + 1 + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m))
    sep_apply heidx_blk
    have hCylP0 : CylP0Props T Ω_T d A nExt vOld vNew P_0 := by
      refine ⟨hP0_val, hP0_cl, hP0_χ, hP0_n, hP0_ll, hP0_adj, ?_⟩
      intro d_out hd_out ho1 ho2 d_in hd_in hi1 hi2
      have hC4 : 4 ≤ A.rim.length := hA.2.2.1.1
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at ho1 ho2 hi1 hi2
      exact hP0_rims d_out hd_out ho1 ho2 d_in hd_in hi1 hi2
    have hpack_buf :
        Assn.list p0Buf (edgeCells P_0.ends) *
        Assn.block (p0Buf + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m) *
        Assn.list (p0Buf + 2 * H_ext.m) (posRotOffsets P_0) *
        Assn.list (p0Buf + 2 * H_ext.m + nExt + 1) P_0.rot.flatten *
        Assn.block (p0Buf + 2 * H_ext.m + nExt + 1 + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m) *
        Assn.list (p0Buf + 4 * H_ext.m + nExt + 1) (posRotNextList P_0) *
        Assn.block (p0Buf + 4 * H_ext.m + nExt + 1 + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m) *
        Assn.list (p0Buf + 6 * H_ext.m + nExt + 1) (posRotPrevList P_0) *
        Assn.block (p0Buf + 6 * H_ext.m + nExt + 1 + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m) *
        Assn.list (p0Buf + 8 * H_ext.m + nExt + 1) (posRotOrigList P_0) *
        Assn.block (p0Buf + 8 * H_ext.m + nExt + 1 + 2 * P_0.m) (2 * H_ext.m - 2 * P_0.m) *
        Assn.block (p0Buf + 10 * H_ext.m + nExt + 1) (nExt + H_ext.m + 4) =
        posRotBufAssn p0Buf nExt H_ext.m P_0 := by
      unfold posRotBufAssn
      have hp1 : (⌜P_0.n = nExt ∧ P_0.m ≤ H_ext.m⌝ : Assn) = 1 := by
        funext h c; apply propext
        show (_ ∧ h = Heap.empty ∧ c = 0) ↔ (h = Heap.empty ∧ c = 0)
        exact ⟨fun h => h.2, fun h => ⟨⟨hP0_n, hP0_m_le⟩, h⟩⟩
      rw [hp1, one_mul]
    sep_apply hpack_buf
    sep_step -- return m0

/-- Full `cylPlanarityAndFilter` specification recovering `Assn.block hPl (planaritySpace (nExt + 2) H_ext.m)`. -/
theorem cylPlanarityAndFilter_meets {w : ℕ} {p : Program} {f planP filtEP filtLP bldP : ℕ}
    (hproc : p.procs[f]? = some (cylPlanarityAndFilter planP filtEP filtLP bldP))
    (hplan : Meets w p planP ((planaritySpec w).withCost fun G _ => 7500 * (G.n + G.m + 1)))
    (hfiltE : Meets w p filtEP ((filterRotEdgesSpec w).withCost fun x _ => 95 * x.2.1 + 35))
    (hfiltL : Meets w p filtLP ((filterRotListsSpec w).withCost fun x _ => 100 * x.2.2.1 + 185 * x.1.m' + 55))
    (hbld : Meets w p bldP ((buildNextPrevOrigSpec w).withCost fun P _ => 100 * P.n + 185 * P.m + 55)) :
    Meets w p f ((cylPlanarityAndFilterSpec w).withCost fun x _ =>
      8200 * (x.2.2.2.2.1 + x.2.2.2.2.2.2.2.m + 3)) := by
  obtain ⟨body, hbody, hcore_tri⟩ := cylPlanarityCore_meets hproc hplan hfiltE hfiltL hbld
  rw [hproc] at hbody; injection hbody with hbody; subst hbody
  refine ⟨cylPlanarityAndFilter planP filtEP filtLP bldP, hproc, fun ⟨T, Ω_T, d, A, nExt, vOld, vNew, H_ext⟩ args => ?_⟩
  intro st ω hp hf cr hpre hd hin hok hw
  obtain ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, rfl, hreg, hspec⟩ := hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hpre_spec, hcost⟩ := hspec
  simp only [cylPlanarityAndFilterSpec, Assn.iSup_apply] at hpre_spec
  obtain ⟨o, nb, ed, hPl, p0Buf, hpre_spec⟩ := hpre_spec
  obtain ⟨hpa, hpb, cpa, cpb, hdpab, rfl, rfl, hp1, hfree_p0⟩ := hpre_spec
  obtain ⟨hpa1, hpa2, cpa1, cpa2, hdpa12, rfl, rfl, hp2, hfree_hPl⟩ := hp1
  obtain ⟨hp2a, hp2b, cp2a, cp2b, hdp2ab, rfl, rfl, hpure, hinc⟩ := hp2
  obtain ⟨⟨rfl, hST, hΩ4, h4n, hA, hH, hhPl, hp0Buf, hdo, hdnb, hded, hdp0, h4m, hw4⟩, rfl, rfl⟩ := hpure
  have hHn : H_ext.n = nExt + 2 := hH.2.1
  have hHs : H_ext.IsSimple := hH.1
  let Qpost : Outcome → Regs → Assn := fun oc _ =>
    (cylPlanarityCoreSpec w).post (T, Ω_T, d, A, nExt, vOld, vNew, H_ext)
      [o, nb, ed, nExt, H_ext.m, hPl, p0Buf] oc.value
  have hbase : Tri w p
      (fun ρ =>
        (⌜ρ = argRegs [o, nb, ed, nExt, H_ext.m, hPl, p0Buf]⌝ *
          Wram.incAssn o nb ed H_ext *
          Assn.free p0Buf (p0BufSpace nExt H_ext.m) *
          $ (↑(8200 * (nExt + H_ext.m + 3)))) *
        Assn.free hPl (planaritySpace (nExt + 2) H_ext.m))
      (cylPlanarityAndFilter planP filtEP filtLP bldP) Qpost := by
    have ht := hcore_tri (T, Ω_T, d, A, nExt, vOld, vNew, H_ext) [o, nb, ed, nExt, H_ext.m, hPl, p0Buf]
    refine Tri.conseq ht (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)
    dsimp only [cylPlanarityCoreSpec, cylPlanarityAndFilterSpec, Spec.withCost]
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine le_trans ?_ (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le
      (le_iSup_of_le o <| le_iSup_of_le nb <| le_iSup_of_le ed <|
       le_iSup_of_le hPl <| le_iSup_of_le p0Buf le_rfl) le_rfl))
    have hp_one : (⌜[o, nb, ed, nExt, H_ext.m, hPl, p0Buf] = [o, nb, ed, nExt, H_ext.m, hPl, p0Buf] ∧
        (Society.mk T Ω_T).IsValid ∧ 4 ≤ Ω_T.length ∧ FourNeighbourOff T Ω_T ∧
        A.IsValid T Ω_T d ∧ IsCylExtGraph T Ω_T A nExt vOld vNew H_ext ∧
        hPl + planaritySpace (nExt + 2) H_ext.m < 2 ^ w ∧
        p0Buf + p0BufSpace nExt H_ext.m < 2 ^ w ∧
        (hPl + planaritySpace (nExt + 2) H_ext.m ≤ o ∨ o + nExt + 3 ≤ hPl) ∧
        (hPl + planaritySpace (nExt + 2) H_ext.m ≤ nb ∨ nb + 2 * H_ext.m ≤ hPl) ∧
        (hPl + planaritySpace (nExt + 2) H_ext.m ≤ ed ∨ ed + 2 * H_ext.m ≤ hPl) ∧
        (hPl + planaritySpace (nExt + 2) H_ext.m ≤ p0Buf ∨ p0Buf + p0BufSpace nExt H_ext.m ≤ hPl) ∧
        4 * H_ext.m + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ : Assn) = 1 := by
      funext h c; apply propext
      show (_ ∧ h = Heap.empty ∧ c = 0) ↔ (h = Heap.empty ∧ c = 0)
      exact ⟨fun h => h.2, fun h => ⟨⟨rfl, hST, hΩ4, h4n, hA, hH, hhPl, hp0Buf, hdo, hdnb, hded, hdp0, h4m, hw4⟩, h⟩⟩
    rw [hp_one, one_mul]
    exact le_of_eq (by ac_rfl)
  have hQ_disj : ∀ oc ρ h c, Qpost oc ρ h c →
      ∀ x ∈ Set.Ico hPl (hPl + planaritySpace (nExt + 2) H_ext.m), h x = none := by
    intro oc ρ h c hh
    dsimp only [Qpost, cylPlanarityCoreSpec] at hh
    simp only [Assn.iSup_apply] at hh
    obtain ⟨o', nb', ed', hPl', p0Buf', P_0, hh⟩ := hh
    obtain ⟨h1', h2', _, _, _, rfl, _, hP1, hbuf⟩ := hh
    obtain ⟨h1a', h1b', _, _, _, rfl, _, hpure', hinc'⟩ := hP1
    obtain ⟨⟨heq, _, _, hCylP0⟩, rfl, _⟩ := hpure'
    have ⟨ho', hnb', hed', hhPl', hp0'⟩ : o = o' ∧ nb = nb' ∧ ed = ed' ∧ hPl = hPl' ∧ p0Buf = p0Buf' := by
      simpa using heq
    subst ho' hnb' hed' hhPl' hp0'
    rw [Heap.empty_union]
    intro x hx
    rw [Heap.union_apply_of_none
      (cyl_heap_disj_ico_incAssn hHs hinc' (by wr_omega) (by wr_omega) (by wr_omega) x hx)]
    exact cyl_heap_disj_ico_posRotBufAssn hCylP0.1 hbuf (by wr_omega) x hx
  have hrec := tri_recover_block hbase hQ_disj
  have hpre_rec :
      ((⌜st.regs = argRegs [o, nb, ed, nExt, H_ext.m, hPl, p0Buf]⌝ *
          Wram.incAssn o nb ed H_ext *
          Assn.free p0Buf (p0BufSpace nExt H_ext.m) *
          $ (↑(8200 * (nExt + H_ext.m + 3)))) *
        Assn.free hPl (planaritySpace (nExt + 2) H_ext.m))
      (h1a.union ((((Heap.empty.union hp2b).union hpa2).union hpb).union h2))
      (c1a + (0 + cp2b + cpa2 + cpb + c2)) := by
    have heq_assn :
        ⌜st.regs = argRegs [o, nb, ed, nExt, H_ext.m, hPl, p0Buf]⌝ *
          ((Wram.incAssn o nb ed H_ext * Assn.free hPl (planaritySpace (nExt + 2) H_ext.m) *
            Assn.free p0Buf (p0BufSpace nExt H_ext.m)) *
           $ (↑(8200 * (nExt + H_ext.m + 3)))) =
        (⌜st.regs = argRegs [o, nb, ed, nExt, H_ext.m, hPl, p0Buf]⌝ *
          Wram.incAssn o nb ed H_ext *
          Assn.free p0Buf (p0BufSpace nExt H_ext.m) *
          $ (↑(8200 * (nExt + H_ext.m + 3)))) *
        Assn.free hPl (planaritySpace (nExt + 2) H_ext.m) := by ac_rfl
    rw [← heq_assn, Heap.empty_union]
    rw [Heap.empty_union] at hd1ab hd12 hdpa12 hdpab
    exact ⟨h1a, ((hp2b.union hpa2).union hpb).union h2, c1a, cp2b + cpa2 + cpb + c2,
      hd1ab, rfl, by wr_omega, hreg,
      ⟨(hp2b.union hpa2).union hpb, h2, cp2b + cpa2 + cpb, c2, hd12, rfl, rfl,
        ⟨hp2b.union hpa2, hpb, cp2b + cpa2, cpb, hdpab, rfl, rfl,
          ⟨hp2b, hpa2, cp2b, cpa2, hdpa12, rfl, rfl, hinc, hfree_hPl⟩, hfree_p0⟩, hcost⟩⟩
  have hpost : ∀ oc ρ,
      Qpost oc ρ * Assn.block hPl (planaritySpace (nExt + 2) H_ext.m) ≤
      (cylPlanarityAndFilterSpec w).post (T, Ω_T, d, A, nExt, vOld, vNew, H_ext)
        [o, nb, ed, nExt, H_ext.m, hPl, p0Buf] oc.value := by
    intro oc _ h c hh
    dsimp only [Qpost, cylPlanarityCoreSpec, cylPlanarityAndFilterSpec] at hh ⊢
    obtain ⟨h1', h2', c1', c2', hd12', rfl, rfl, hq, hblk⟩ := hh
    simp only [Assn.iSup_apply] at hq ⊢
    obtain ⟨o', nb', ed', hPl', p0Buf', P_0, hq⟩ := hq
    refine ⟨o', nb', ed', hPl', p0Buf', P_0, ?_⟩
    obtain ⟨ha, hb, ca, cb, hdab, rfl, rfl, h1a', h2b⟩ := hq
    obtain ⟨ha1, ha2, ca1, ca2, hda12, rfl, rfl, hpure', hinc'⟩ := h1a'
    obtain ⟨⟨heq, hv, hPm, hCylP0⟩, rfl, rfl⟩ := hpure'
    have ⟨_, _, _, hhPl_eq, _⟩ : o = o' ∧ nb = nb' ∧ ed = ed' ∧ hPl = hPl' ∧ p0Buf = p0Buf' := by
      simpa using heq
    subst hhPl_eq
    have hd_all : Heap.Disjoint (Heap.empty.union ha2) h2' := (Heap.disjoint_union_left.mp hd12').1
    have hd_ab2 : Heap.Disjoint hb h2' := (Heap.disjoint_union_left.mp hd12').2
    refine ⟨(Heap.empty.union ha2).union h2', hb, ca2 + c2', cb,
      Heap.disjoint_union_left.mpr ⟨hdab, hd_ab2.symm⟩,
      by rw [Heap.union_assoc, Heap.union_comm hd_ab2]; exact (Heap.union_assoc _ _ _).symm, by wr_omega,
      ⟨Heap.empty.union ha2, h2', ca2, c2', hd_all, rfl, rfl,
        ⟨Heap.empty, ha2, 0, ca2, Heap.disjoint_empty_left _, rfl, by wr_omega,
          ⟨⟨heq, hv, hPm, hCylP0⟩, rfl, rfl⟩, hinc'⟩, hblk⟩, h2b⟩
  exact (Tri.conseq hrec (fun _ => Assn.le_mul_gc _) (fun oc ρ => (hpost oc ρ).trans (Assn.le_mul_gc _)))
    st ω _ hf _ hpre_rec hd hin hok hw

/-! ## Section 5: `cylFindOuterRim` and `cylFindInnerRim` -/

/-- Scan darts leaving `vNew[rim[0]]` in `P_0` to find `d0` with target `vNew[rim[1]]`, then walk
`rimLen` steps along `evenStep` to check whether the even face at `d0` walks `rim`. Returns
`2 * d0 + isEven`. (Same code as `findOuterRim`, verified without `IsLinkedBag`.) -/
wram_def cylFindOuterRim (stepP : ℕ) (p0Off, p0Rot, p0Next, p0Orig, vNew, rimPtr, rimLen) {
  v0 := mem[rimPtr]
  v1 := mem[rimPtr + 1]
  u0 := mem[vNew + v0]
  u1 := mem[vNew + v1]
  s0 := mem[p0Off + u0]
  s1 := mem[p0Off + u0 + 1]
  d0 := 0
  for k in s0 .. s1 {
    d := mem[p0Rot + k]
    if d % 2 == 0 { tw := d + 1 } else { tw := d - 1 }
    tgt := mem[p0Orig + tw]
    if tgt == u1 { d0 := d } else { skip }
    d := 0; tw := 0; tgt := 0
  }
  cur := d0
  ok := 1
  for i in 0 .. rimLen {
    vi := mem[rimPtr + i]
    ui := mem[vNew + vi]
    org := mem[p0Orig + cur]
    if org == ui { skip } else { ok := 0 }
    cur := stepP(p0Next, cur)
    vi := 0; ui := 0; org := 0
  }
  if cur == d0 { skip } else { ok := 0 }
  return d0 + d0 + ok
}

/-- Scan the darts leaving `vNew[rim[0]]` in `P_0` to find `d0` with target `vNew[rim[1]]`. -/
wram_def cylFindRimDart (p0Off, p0Rot, p0Orig, vNew, rimPtr) {
  v0 := mem[rimPtr]
  v1 := mem[rimPtr + 1]
  u0 := mem[vNew + v0]
  u1 := mem[vNew + v1]
  s0 := mem[p0Off + u0]
  s1 := mem[p0Off + u0 + 1]
  d0 := 0
  for k in s0 .. s1 {
    d := mem[p0Rot + k]
    if d % 2 == 0 { tw := d + 1 } else { tw := d - 1 }
    tgt := mem[p0Orig + tw]
    if tgt == u1 { d0 := d } else { skip }
    d := 0; tw := 0; tgt := 0
  }
  return d0
}

/-- Same as `cylFindOuterRim`, additionally checking `mem[isOut + d0] == 0` so that the chosen
face `(d_in, isEven_in)` is guaranteed distinct from the marked outer face `f_out`. -/
wram_def cylFindInnerRim (findDartP stepP : ℕ) (p0Off, p0Rot, p0Next, p0Orig, vNew, rimPtr, rimLen, isOut) {
  d0 := findDartP(p0Off, p0Rot, p0Orig, vNew, rimPtr)
  cur := d0
  ok := 1
  for i in 0 .. rimLen {
    vi := mem[rimPtr + i]
    ui := mem[vNew + vi]
    org := mem[p0Orig + cur]
    if org == ui { skip } else { ok := 0 }
    cur := stepP(p0Next, cur)
    vi := 0; ui := 0; org := 0
  }
  if cur == d0 { skip } else { ok := 0 }
  om := mem[isOut + d0]
  if om == 0 { skip } else { ok := 0 }
  return d0 + d0 + ok
}

private lemma faceLength_eq_of_rim_loop {P : PosRot} (hP : P.IsValid)
    {nExt : ℕ} {vOld vNew : ℕ → ℕ} {rim : List ℕ}
    (hrim4 : 4 ≤ rim.length) (hrim_nd : rim.Nodup)
    (hvOld_vNew : ∀ v ∈ rim, vNew v < nExt ∧ vOld (vNew v) = v)
    {d_0 : ℕ} (hd_0 : d_0 < 2 * P.m)
    (hstep : ∀ i : Fin rim.length, P.origin ((evenFaceNext P)^[i.1] d_0) = vNew rim[i])
    (hret : (evenFaceNext P)^[rim.length] d_0 = d_0) :
    let f_out : Fin P.toMap.F := ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
    P.toMap.faceLength f_out = rim.length ∧
    ∀ i : Fin rim.length, vOld (P.origin ((P.toMap.faceStep^[i.1] f_out).1 / 2)) = rim[i] := by
  intro f_out
  have hlab : ∀ i : Fin rim.length,
      vOld (P.origin ((P.toMap.faceStep^[i.1] f_out).1 / 2)) = rim[i] := fun i => by
    rw [toMap_faceStep_iterate_even hP hd_0 i.1]
    have hdiv : (2 * (evenFaceNext P)^[i.1] d_0) / 2 = (evenFaceNext P)^[i.1] d_0 := by wr_omega
    dsimp only; rw [hdiv, hstep i]
    exact (hvOld_vNew rim[i] (List.getElem_mem i.2)).2
  refine ⟨?_, hlab⟩
  have hper : Function.IsPeriodicPt P.toMap.faceStep rim.length f_out := by
    show P.toMap.faceStep^[rim.length] f_out = f_out
    rw [toMap_faceStep_iterate_even hP hd_0 rim.length]
    exact Fin.ext (by dsimp only [f_out]; rw [hret])
  have hfl_pos : 0 < P.toMap.faceLength f_out :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨rim.length, by wr_omega, hper⟩
  have hfl_le : P.toMap.faceLength f_out ≤ rim.length :=
    Function.IsPeriodicPt.minimalPeriod_le (by wr_omega) hper
  by_contra hne
  have hlt : P.toMap.faceLength f_out < rim.length := by wr_omega
  have hfix : P.toMap.faceStep^[P.toMap.faceLength f_out] f_out = f_out := Function.iterate_minimalPeriod
  have hsite_eq : rim[P.toMap.faceLength f_out]'hlt = rim[0]'(by wr_omega) := by
    have h1 := hlab ⟨P.toMap.faceLength f_out, hlt⟩
    have h2 := hlab ⟨0, by wr_omega⟩
    dsimp only at h1 h2; rw [hfix] at h1; exact h1.symm.trans h2
  have hidx := (List.Nodup.getElem_inj_iff hrim_nd).mp hsite_eq
  wr_omega

def cylFindOuterRimSpec (w : ℕ) :
    Spec (List ℕ × ℕ × (ℕ → ℕ) × (ℕ → ℕ) × List ℕ × PosRot) where
  pre := fun (rim, nExt, vOld, vNew, vNewArr, P_0) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ) (vnPtr : ℕ) (rimPtr : ℕ),
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, rim.length] ∧
      4 ≤ rim.length ∧ rim.Nodup ∧ P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.n = nExt ∧
      (∀ i < nExt, vNew (vOld i) = i) ∧
      (∀ v ∈ rim, v < vNewArr.length ∧ vNewArr.getD v 0 = vNew v ∧ vNew v < nExt ∧ vOld (vNew v) = v) ∧
      (∃ d_0 < 2 * P_0.m, P_0.origin d_0 = vNew (rim.getD 0 0) ∧ P_0.target d_0 = vNew (rim.getD 1 0)) ∧
      (∀ d_0 (hd_0 : d_0 < 2 * P_0.m),
        P_0.origin d_0 = vNew (rim.getD 0 0) → P_0.target d_0 = vNew (rim.getD 1 0) →
        ∃ isEven : Bool,
          let f_out : Fin P_0.toMap.F :=
            if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
            else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
          P_0.toMap.faceLength f_out = rim.length ∧
          ∀ i : Fin rim.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = rim[i]) ∧
      p0Off + nExt + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      vnPtr + vNewArr.length < 2 ^ w ∧ rimPtr + rim.length < 2 ^ w ∧
      4 * P_0.m + 4 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list vnPtr vNewArr * Assn.list rimPtr rim
  post := fun (rim, _nExt, vOld, vNew, vNewArr, P_0) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ) (vnPtr : ℕ) (rimPtr : ℕ)
      (d_0 : ℕ) (isEven : Bool),
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, rim.length] ∧
      v = 2 * d_0 + isEven.toNat ∧
      ∃ hd_0 : d_0 < 2 * P_0.m,
        P_0.origin d_0 = vNew (rim.getD 0 0) ∧ P_0.target d_0 = vNew (rim.getD 1 0) ∧
        let f_out : Fin P_0.toMap.F :=
          if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out = rim.length ∧
        ∀ i : Fin rim.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = rim[i]⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list vnPtr vNewArr * Assn.list rimPtr rim

theorem cylFindOuterRim_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hproc : p.procs[f]? = some (cylFindOuterRim stepP))
    (hstep : Meets w p stepP ((evenStepSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((cylFindOuterRimSpec w).withCost fun x _ =>
      120 * x.2.2.2.2.2.m + 95 * x.1.length + 120) := by
  sep_enter ⟨rim, nExt, vOld, vNew, vNewArr, P_0⟩ with
    hrim4 hrim_nd hP0 hCl0 hPn hvNew_vOld hrim_info hex_d0 houter_ex
    hp0Off hp0Rot hp0Next hp0Orig hvnP hrimP h4m hw2
  have hflat := posRot_flatten_eq_targets hP0
  have hstart_tot := posRot_start_eq_two_m hP0
  have hlo : (posRotOffsets P_0).length = nExt + 1 := by rw [posRotOffsets, length_offsets, hPn]
  have hlt : P_0.rot.flatten.length = 2 * P_0.m := by rw [hP0.rot_perm.length_eq, List.length_range]
  have hln : (posRotNextList P_0).length = 2 * P_0.m := by simp [posRotNextList]
  have hlog : (posRotOrigList P_0).length = 2 * P_0.m := by simp [posRotOrigList]
  have hv0_info := hrim_info _ (List.getElem_mem (by wr_omega : 0 < rim.length))
  have hv1_info := hrim_info _ (List.getElem_mem (by wr_omega : 1 < rim.length))
  have hu0_get : vNewArr[rim[0]'(by wr_omega)]'hv0_info.1 = vNew (rim[0]'(by wr_omega)) := by
    rw [← List.getD_eq_getElem _ 0]; exact hv0_info.2.1
  have hu1_get : vNewArr[rim[1]'(by wr_omega)]'hv1_info.1 = vNew (rim[1]'(by wr_omega)) := by
    rw [← List.getD_eq_getElem _ 0]; exact hv1_info.2.1
  have hgd0 : rim.getD 0 0 = rim[0]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have hgd1 : rim.getD 1 0 = rim[1]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  rw [hgd0, hgd1] at hex_d0
  wr_set u0 := vNew (rim[0]'(by wr_omega))
  wr_set u1 := vNew (rim[1]'(by wr_omega))
  have hu0_lt : u0 < nExt := hv0_info.2.2.1
  have hO0 : (posRotOffsets P_0)[u0]'(by wr_omega) = start (fun v => P_0.rot.getD v []) u0 := by
    rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
  have hO1 : (posRotOffsets P_0)[u0 + 1]'(by wr_omega) =
      start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length := by
    rw [← List.getD_eq_getElem _ 0, show (posRotOffsets P_0).getD (u0 + 1) 0 =
      start (fun v => P_0.rot.getD v []) (u0 + 1) from offsets_getD _ (by wr_omega), start_succ]
  have hmono : start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length ≤ 2 * P_0.m := by
    rw [← start_succ, ← hstart_tot]; exact start_mono _ (by wr_omega)
  sep_step -- v0
  sep_step -- v1
  sep_step; rw [hu0_get] at hu0_1; subst hu0_1
  sep_step; rw [hu1_get] at hu1_1; subst hu1_1
  sep_step; rw [hO0] at hs0; subst hs0
  sep_step; rw [hO1] at hs1; subst hs1
  sep_step -- d0 := 0
  sep_for (fun k (d0v : ℕ) =>
    ⟨[p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, rim.length,
      rim[0]'(by wr_omega), rim[1]'(by wr_omega), u0, u1,
      start (fun v => P_0.rot.getD v []) u0,
      start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length,
      d0v, k, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      (∃ t < k - start (fun v => P_0.rot.getD v []) u0,
        ∃ ht : t < (P_0.rot.getD u0 []).length,
        P_0.target ((P_0.rot.getD u0 [])[t]'ht) = u1) →
      (d0v < 2 * P_0.m ∧ P_0.origin d0v = u0 ∧ P_0.target d0v = u1),
      45 * (start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length - k) +
        95 * rim.length + 55,
      [Assn.list p0Off (posRotOffsets P_0), Assn.list p0Rot P_0.rot.flatten,
       Assn.list p0Next (posRotNextList P_0), Assn.list p0Orig (posRotOrigList P_0),
       Assn.list vnPtr vNewArr, Assn.list rimPtr rim]⟩)
    with d0v
  · wr_set j := k - start (fun v => P_0.rot.getD v []) u0
    have hj_lt : j < (P_0.rot.getD u0 []).length := by wr_omega
    have hd_get : P_0.rot.flatten[k]'(by wr_omega) = (P_0.rot.getD u0 [])[j]'hj_lt := by
      have h1 : P_0.rot.flatten.getD k 0 = (P_0.rot.getD u0 []).getD j 0 := by
        rw [hflat, show k = start (fun v => P_0.rot.getD v []) u0 + j by wr_omega]
        exact targets_getD (hPn ▸ hu0_lt) hj_lt
      rw [← List.getD_eq_getElem _ 0, h1, List.getD_eq_getElem _ _ hj_lt]
    wr_set dv := (P_0.rot.getD u0 [])[j]'hj_lt
    have hd_spec := hP0.rot_mem u0 (hPn ▸ hu0_lt) dv (List.getElem_mem hj_lt)
    have htw_lt : twin dv < 2 * P_0.m := twin_lt hd_spec.1
    sep_step; rw [hd_get] at hd; subst hd
    sep_step -- if d % 2 == 0
    · have htw_eq : dv + 1 = twin dv := by unfold twin; rw [ite_pos' hcond]
      sep_step; sep_step
      have htgt_val : (posRotOrigList P_0)[dv + 1]'(by wr_omega) = P_0.target dv := by
        simp only [posRotOrigList, List.getElem_map, List.getElem_range, htw_eq, PosRot.target]
      rw [htgt_val] at htgt; subst htgt
      sep_step
      · sep_run
      · sep_run; rintro ⟨t, ht_lt, htl, ht_tgt⟩
        by_cases htj : t = j
        · subst htj; exact absurd ht_tgt hcond_1
        · exact hinv ⟨t, by wr_omega, htl, ht_tgt⟩
    · have htw_eq : dv - 1 = twin dv := by unfold twin; rw [ite_neg' hcond]
      sep_step; sep_step
      have htgt_val : (posRotOrigList P_0)[dv - 1]'(by wr_omega) = P_0.target dv := by
        simp only [posRotOrigList, List.getElem_map, List.getElem_range, htw_eq, PosRot.target]
      rw [htgt_val] at htgt; subst htgt
      sep_step
      · sep_run
      · sep_run; rintro ⟨t, ht_lt, htl, ht_tgt⟩
        by_cases htj : t = j
        · subst htj; exact absurd ht_tgt hcond_1
        · exact hinv ⟨t, by wr_omega, htl, ht_tgt⟩
  · have hex_in : ∃ t < (P_0.rot.getD u0 []).length,
        ∃ ht : t < (P_0.rot.getD u0 []).length, P_0.target ((P_0.rot.getD u0 [])[t]'ht) = u1 := by
      obtain ⟨dw, hdw_lt, hdw_o, hdw_t⟩ := hex_d0
      have hdw_mem : dw ∈ P_0.rot.getD u0 [] := by
        have hmem_f : dw ∈ P_0.rot.flatten := hP0.rot_perm.mem_iff.mpr (List.mem_range.mpr hdw_lt)
        obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hmem_f
        obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hl
        have hvn : v < P_0.n := hP0.rot_len ▸ hv
        have hd_g : dw ∈ P_0.rot.getD v [] := by rw [List.getD_eq_getElem _ _ hv]; exact hdl
        have hvo := (hP0.rot_mem v hvn dw hd_g).2
        rw [← hdw_o, hvo]; exact hd_g
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hdw_mem
      exact ⟨t, ht, ht, hdw_t⟩
    have ⟨hd0_lt, hd0_orig, hd0_tgt⟩ : d0v < 2 * P_0.m ∧ P_0.origin d0v = u0 ∧ P_0.target d0v = u1 := by
      apply hinv; simpa [Nat.add_sub_cancel_left] using hex_in
    sep_step -- cur := d0
    sep_step -- ok := 1
    sep_for (fun i (okv : ℕ) =>
      ⟨[p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, rim.length,
        rim[0]'(by wr_omega), rim[1]'(by wr_omega), u0, u1,
        start (fun v => P_0.rot.getD v []) u0,
        start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length,
        d0v, start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length,
        0, 0, 0, (evenFaceNext P_0)^[i] d0v, okv, i, 0, 0, 0],
        (¬ 2 ≤ okv) ∧
          (okv = 1 ↔ ∀ t < i, ∀ ht : t < rim.length,
            P_0.origin ((evenFaceNext P_0)^[t] d0v) = vNew (rim[t]'ht)),
        80 * (rim.length - i) + 30,
        [Assn.list p0Off (posRotOffsets P_0), Assn.list p0Rot P_0.rot.flatten,
         Assn.list p0Next (posRotNextList P_0), Assn.list p0Orig (posRotOrigList P_0),
         Assn.list vnPtr vNewArr, Assn.list rimPtr rim]⟩)
      with okv
    · wr_set curv := (evenFaceNext P_0)^[i] d0v
      have hcur_lt : curv < 2 * P_0.m := evenFaceNext_iterate_lt hP0 hd0_lt i
      have hi_lt : i < rim.length := by wr_omega
      have hvi_info := hrim_info _ (List.getElem_mem hi_lt)
      have hui_get : vNewArr[rim[i]'hi_lt]'hvi_info.1 = vNew (rim[i]'hi_lt) := by
        rw [← List.getD_eq_getElem _ 0]; exact hvi_info.2.1
      have hcur_next : evenFaceNext P_0 curv = (evenFaceNext P_0)^[i + 1] d0v := by
        rw [Function.iterate_succ_apply']
      sep_step -- vi
      sep_step; rw [hui_get] at hui; subst hui
      have horg_get : (posRotOrigList P_0)[curv]'(by wr_omega) = P_0.origin curv := by simp [posRotOrigList]
      sep_step; rw [horg_get] at horg; subst horg
      sep_step -- if org == ui
      · sep_step
        sep_step from (P_0, curv)
        sep_run
        rw [hinv_1_1]
        refine ⟨fun h t ht htl => ?_, fun h t ht htl => h t (by wr_omega) htl⟩
        by_cases hti : t = i
        · subst hti; exact hcond
        · exact h t (by wr_omega) htl
      · sep_step
        sep_step from (P_0, curv)
        sep_run
        exact ⟨fun h => by wr_omega, fun h => absurd (h i (by wr_omega) hi_lt) hcond⟩
    · obtain ⟨isEven_ex, hfl_ex, hlab_ex⟩ := houter_ex d0v hd0_lt
        (by rw [hgd0]; exact hd0_orig) (by rw [hgd1]; exact hd0_tgt)
      sep_step -- if cur == d0
      · sep_step; sep_step
        by_cases hok0 : okv = 0
        · subst hok0
          have hfalse_ex : isEven_ex = false := by
            by_contra hne
            have htr : isEven_ex = true := by cases isEven_ex; exact absurd rfl hne; rfl
            subst htr
            have hall : ∀ t < rim.length, ∀ ht : t < rim.length,
                P_0.origin ((evenFaceNext P_0)^[t] d0v) = vNew (rim[t]'ht) := fun t _ ht => by
              have h1 := hlab_ex ⟨t, ht⟩; simp only [↓reduceIte] at h1
              rw [toMap_faceStep_iterate_even hP0 hd0_lt t] at h1
              have hdiv : (2 * (evenFaceNext P_0)^[t] d0v) / 2 = (evenFaceNext P_0)^[t] d0v := by wr_omega
              dsimp only at h1; rw [hdiv] at h1
              have ho_lt : P_0.origin ((evenFaceNext P_0)^[t] d0v) < nExt :=
                hPn ▸ P_0.origin_lt hP0 (evenFaceNext_iterate_lt hP0 hd0_lt t)
              rw [← hvNew_vOld _ ho_lt, h1]; rfl
            have h1 := hinv_1_1.mpr hall; wr_omega
          subst hfalse_ex
          sep_exists p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, d0v, false
          · simp only [Bool.toNat_false]; wr_omega
          · exact ⟨hd0_lt, by rw [hgd0]; exact hd0_orig, by rw [hgd1]; exact hd0_tgt, hfl_ex, hlab_ex⟩
        · have hok1 : okv = 1 := by wr_omega
          subst hok1
          have hstep_all : ∀ i : Fin rim.length,
              P_0.origin ((evenFaceNext P_0)^[i.1] d0v) = vNew rim[i] :=
            fun i => hinv_1_1.mp rfl i.1 i.2 i.2
          have ⟨hfl_t, hlab_t⟩ := faceLength_eq_of_rim_loop hP0 hrim4 hrim_nd
            (fun v hv => (hrim_info v hv).2.2) hd0_lt hstep_all hcond
          sep_exists p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, d0v, true
          · simp only [Bool.toNat_true]; wr_omega
          · exact ⟨hd0_lt, by rw [hgd0]; exact hd0_orig, by rw [hgd1]; exact hd0_tgt, hfl_t, hlab_t⟩
      · sep_step; sep_step
        have hfalse_ex : isEven_ex = false := by
          by_contra hne
          have htr : isEven_ex = true := by cases isEven_ex; exact absurd rfl hne; rfl
          subst htr
          have hfix : P_0.toMap.faceStep^[rim.length] ⟨2 * d0v, by dsimp [PosRot.toMap]; wr_omega⟩ =
              ⟨2 * d0v, by dsimp [PosRot.toMap]; wr_omega⟩ := by
            rw [← hfl_ex]; exact Function.iterate_minimalPeriod
          rw [toMap_faceStep_iterate_even hP0 hd0_lt rim.length] at hfix
          have hval := congrArg Fin.val hfix; dsimp at hval
          exact hcond (by wr_omega)
        subst hfalse_ex
        sep_exists p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, d0v, false
        · simp only [Bool.toNat_false]; wr_omega
        · exact ⟨hd0_lt, by rw [hgd0]; exact hd0_orig, by rw [hgd1]; exact hd0_tgt, hfl_ex, hlab_ex⟩

def cylFindInnerRimSpec (w : ℕ) :
    Spec (List ℕ × ℕ × (ℕ → ℕ) × (ℕ → ℕ) × List ℕ × PosRot × ℕ × Bool × ℕ) where
  pre := fun (rim, nExt, vOld, vNew, vNewArr, P_0, d_out, isEven_out, omLen) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ) (vnPtr : ℕ) (rimPtr : ℕ) (isOutPtr : ℕ),
    let isOut := outerMarkPrefix P_0 d_out isEven_out omLen
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, rim.length, isOutPtr] ∧
      4 ≤ rim.length ∧ rim.Nodup ∧ P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.n = nExt ∧
      (∀ i < nExt, vNew (vOld i) = i) ∧
      (∃ hd_out : d_out < 2 * P_0.m,
        let f_out : Fin P_0.toMap.F :=
          if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out = omLen ∧
        ∀ d_in (hd_in : d_in < 2 * P_0.m),
          P_0.origin d_in = vNew (rim.getD 0 0) → P_0.target d_in = vNew (rim.getD 1 0) →
          ∃ isEven_in : Bool,
            let f_in : Fin P_0.toMap.F :=
              if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
              else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
            P_0.toMap.faceLength f_in = rim.length ∧
            (∀ i : Fin rim.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in).1 / 2)) = rim[i]) ∧
            ¬ P_0.toMap.SameFace f_out f_in) ∧
      (∀ v ∈ rim, v < vNewArr.length ∧ vNewArr.getD v 0 = vNew v ∧ vNew v < nExt ∧ vOld (vNew v) = v) ∧
      (∃ d_in < 2 * P_0.m, P_0.origin d_in = vNew (rim.getD 0 0) ∧ P_0.target d_in = vNew (rim.getD 1 0)) ∧
      p0Off + nExt + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      vnPtr + vNewArr.length < 2 ^ w ∧ rimPtr + rim.length < 2 ^ w ∧
      isOutPtr + 2 * P_0.m < 2 ^ w ∧ 4 * P_0.m + 4 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list vnPtr vNewArr * Assn.list rimPtr rim * Assn.list isOutPtr isOut
  post := fun (rim, _nExt, vOld, vNew, vNewArr, P_0, d_out, isEven_out, omLen) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ) (vnPtr : ℕ) (rimPtr : ℕ) (isOutPtr : ℕ)
      (d_in : ℕ) (isEven_in : Bool),
    let isOut := outerMarkPrefix P_0 d_out isEven_out omLen
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, rim.length, isOutPtr] ∧
      v = 2 * d_in + isEven_in.toNat ∧
      ∃ hd_out : d_out < 2 * P_0.m, ∃ hd_in : d_in < 2 * P_0.m,
        P_0.origin d_in = vNew (rim.getD 0 0) ∧ P_0.target d_in = vNew (rim.getD 1 0) ∧
        let f_out : Fin P_0.toMap.F :=
          if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_in : Fin P_0.toMap.F :=
          if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_in = rim.length ∧
        (∀ i : Fin rim.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in).1 / 2)) = rim[i]) ∧
        ¬ P_0.toMap.SameFace f_out f_in⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list vnPtr vNewArr * Assn.list rimPtr rim * Assn.list isOutPtr isOut

def cylFindRimDartSpec (w : ℕ) :
    Spec (List ℕ × ℕ × (ℕ → ℕ) × List ℕ × PosRot) where
  pre := fun (rim, nExt, vNew, vNewArr, P_0) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Orig : ℕ) (vnPtr : ℕ) (rimPtr : ℕ),
    ⌜args = [p0Off, p0Rot, p0Orig, vnPtr, rimPtr] ∧
      2 ≤ rim.length ∧ P_0.IsValid ∧ P_0.n = nExt ∧
      (∀ v ∈ rim, v < vNewArr.length ∧ vNewArr.getD v 0 = vNew v ∧ vNew v < nExt) ∧
      (∃ d_0 < 2 * P_0.m, P_0.origin d_0 = vNew (rim.getD 0 0) ∧ P_0.target d_0 = vNew (rim.getD 1 0)) ∧
      p0Off + nExt + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      vnPtr + vNewArr.length < 2 ^ w ∧ rimPtr + rim.length < 2 ^ w ∧ 2 * P_0.m + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Orig (posRotOrigList P_0) * Assn.list vnPtr vNewArr * Assn.list rimPtr rim
  post := fun (rim, _nExt, vNew, vNewArr, P_0) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Orig : ℕ) (vnPtr : ℕ) (rimPtr : ℕ),
    ⌜args = [p0Off, p0Rot, p0Orig, vnPtr, rimPtr] ∧
      v < 2 * P_0.m ∧ P_0.origin v = vNew (rim.getD 0 0) ∧ P_0.target v = vNew (rim.getD 1 0)⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Orig (posRotOrigList P_0) * Assn.list vnPtr vNewArr * Assn.list rimPtr rim

theorem cylFindRimDart_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some cylFindRimDart) :
    Meets w p f ((cylFindRimDartSpec w).withCost fun x _ => 120 * x.2.2.2.2.m + 70) := by
  sep_enter ⟨rim, nExt, vNew, vNewArr, P_0⟩ with
    hrim2 hP0 hPn hrim_info hex_d0 hp0Off hp0Rot hp0Orig hvnP hrimP h2m hw2
  have hflat := posRot_flatten_eq_targets hP0
  have hstart_tot := posRot_start_eq_two_m hP0
  have hlo : (posRotOffsets P_0).length = nExt + 1 := by rw [posRotOffsets, length_offsets, hPn]
  have hlt : P_0.rot.flatten.length = 2 * P_0.m := by rw [hP0.rot_perm.length_eq, List.length_range]
  have hlog : (posRotOrigList P_0).length = 2 * P_0.m := by simp [posRotOrigList]
  have hv0_info := hrim_info _ (List.getElem_mem (by wr_omega : 0 < rim.length))
  have hv1_info := hrim_info _ (List.getElem_mem (by wr_omega : 1 < rim.length))
  have hu0_get : vNewArr[rim[0]'(by wr_omega)]'hv0_info.1 = vNew (rim[0]'(by wr_omega)) := by
    rw [← List.getD_eq_getElem _ 0]; exact hv0_info.2.1
  have hu1_get : vNewArr[rim[1]'(by wr_omega)]'hv1_info.1 = vNew (rim[1]'(by wr_omega)) := by
    rw [← List.getD_eq_getElem _ 0]; exact hv1_info.2.1
  have hgd0 : rim.getD 0 0 = rim[0]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have hgd1 : rim.getD 1 0 = rim[1]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  rw [hgd0, hgd1] at hex_d0
  wr_set u0 := vNew (rim[0]'(by wr_omega))
  wr_set u1 := vNew (rim[1]'(by wr_omega))
  have hu0_lt : u0 < nExt := hv0_info.2.2
  have hO0 : (posRotOffsets P_0)[u0]'(by wr_omega) = start (fun v => P_0.rot.getD v []) u0 := by
    rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
  have hO1 : (posRotOffsets P_0)[u0 + 1]'(by wr_omega) =
      start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length := by
    rw [← List.getD_eq_getElem _ 0, show (posRotOffsets P_0).getD (u0 + 1) 0 =
      start (fun v => P_0.rot.getD v []) (u0 + 1) from offsets_getD _ (by wr_omega), start_succ]
  have hmono : start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length ≤ 2 * P_0.m := by
    rw [← start_succ, ← hstart_tot]; exact start_mono _ (by wr_omega)
  sep_step -- v0
  sep_step -- v1
  sep_step; rw [hu0_get] at hu0_1; subst hu0_1
  sep_step; rw [hu1_get] at hu1_1; subst hu1_1
  sep_step; rw [hO0] at hs0; subst hs0
  sep_step; rw [hO1] at hs1; subst hs1
  sep_step -- d0 := 0
  sep_for (fun k (d0v : ℕ) =>
    ⟨[p0Off, p0Rot, p0Orig, vnPtr, rimPtr,
      rim[0]'(by wr_omega), rim[1]'(by wr_omega), u0, u1,
      start (fun v => P_0.rot.getD v []) u0,
      start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length,
      d0v, k, 0, 0, 0],
      (∃ t < k - start (fun v => P_0.rot.getD v []) u0,
        ∃ ht : t < (P_0.rot.getD u0 []).length,
        P_0.target ((P_0.rot.getD u0 [])[t]'ht) = u1) →
      (d0v < 2 * P_0.m ∧ P_0.origin d0v = u0 ∧ P_0.target d0v = u1),
      45 * (start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length - k) + 15,
      [Assn.list p0Off (posRotOffsets P_0), Assn.list p0Rot P_0.rot.flatten,
       Assn.list p0Orig (posRotOrigList P_0), Assn.list vnPtr vNewArr, Assn.list rimPtr rim]⟩)
    with d0v
  · wr_set j := k - start (fun v => P_0.rot.getD v []) u0
    have hj_lt : j < (P_0.rot.getD u0 []).length := by wr_omega
    have hd_get : P_0.rot.flatten[k]'(by wr_omega) = (P_0.rot.getD u0 [])[j]'hj_lt := by
      have h1 : P_0.rot.flatten.getD k 0 = (P_0.rot.getD u0 []).getD j 0 := by
        rw [hflat, show k = start (fun v => P_0.rot.getD v []) u0 + j by wr_omega]
        exact targets_getD (hPn ▸ hu0_lt) hj_lt
      rw [← List.getD_eq_getElem _ 0, h1, List.getD_eq_getElem _ _ hj_lt]
    wr_set dv := (P_0.rot.getD u0 [])[j]'hj_lt
    have hd_spec := hP0.rot_mem u0 (hPn ▸ hu0_lt) dv (List.getElem_mem hj_lt)
    have htw_lt : twin dv < 2 * P_0.m := twin_lt hd_spec.1
    sep_step; rw [hd_get] at hd; subst hd
    sep_step
    · have htw_eq : dv + 1 = twin dv := by unfold twin; rw [ite_pos' hcond]
      sep_step; sep_step
      have htgt_val : (posRotOrigList P_0)[dv + 1]'(by wr_omega) = P_0.target dv := by
        simp only [posRotOrigList, List.getElem_map, List.getElem_range, htw_eq, PosRot.target]
      rw [htgt_val] at htgt; subst htgt
      sep_step
      · sep_run
      · sep_run; rintro ⟨t, ht_lt, htl, ht_tgt⟩
        by_cases htj : t = j
        · subst htj; exact absurd ht_tgt hcond_1
        · exact hinv ⟨t, by wr_omega, htl, ht_tgt⟩
    · have htw_eq : dv - 1 = twin dv := by unfold twin; rw [ite_neg' hcond]
      sep_step; sep_step
      have htgt_val : (posRotOrigList P_0)[dv - 1]'(by wr_omega) = P_0.target dv := by
        simp only [posRotOrigList, List.getElem_map, List.getElem_range, htw_eq, PosRot.target]
      rw [htgt_val] at htgt; subst htgt
      sep_step
      · sep_run
      · sep_run; rintro ⟨t, ht_lt, htl, ht_tgt⟩
        by_cases htj : t = j
        · subst htj; exact absurd ht_tgt hcond_1
        · exact hinv ⟨t, by wr_omega, htl, ht_tgt⟩
  · have hex_in : ∃ t < (P_0.rot.getD u0 []).length,
        ∃ ht : t < (P_0.rot.getD u0 []).length, P_0.target ((P_0.rot.getD u0 [])[t]'ht) = u1 := by
      obtain ⟨dw, hdw_lt, hdw_o, hdw_t⟩ := hex_d0
      have hdw_mem : dw ∈ P_0.rot.getD u0 [] := by
        have hmem_f : dw ∈ P_0.rot.flatten := hP0.rot_perm.mem_iff.mpr (List.mem_range.mpr hdw_lt)
        obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hmem_f
        obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hl
        have hvn : v < P_0.n := hP0.rot_len ▸ hv
        have hd_g : dw ∈ P_0.rot.getD v [] := by rw [List.getD_eq_getElem _ _ hv]; exact hdl
        have hvo := (hP0.rot_mem v hvn dw hd_g).2
        rw [← hdw_o, hvo]; exact hd_g
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hdw_mem
      exact ⟨t, ht, ht, hdw_t⟩
    have ⟨hd0_lt, hd0_orig, hd0_tgt⟩ : d0v < 2 * P_0.m ∧ P_0.origin d0v = u0 ∧ P_0.target d0v = u1 := by
      apply hinv; simpa [Nat.add_sub_cancel_left] using hex_in
    sep_step -- return d0

theorem cylFindInnerRim_meets {w : ℕ} {p : Program} {f findDartP stepP : ℕ}
    (hproc : p.procs[f]? = some (cylFindInnerRim findDartP stepP))
    (hfind : Meets w p findDartP ((cylFindRimDartSpec w).withCost fun x _ => 120 * x.2.2.2.2.m + 70))
    (hstep : Meets w p stepP ((evenStepSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((cylFindInnerRimSpec w).withCost fun x _ =>
      120 * x.2.2.2.2.2.1.m + 95 * x.1.length + 160) := by
  sep_enter ⟨rim, nExt, vOld, vNew, vNewArr, P_0, d_out, isEven_out, omLen⟩ with
    hrim4 hrim_nd hP0 hCl0 hPn hvNew_vOld hout_data hrim_info hex_d0
    hp0Off hp0Rot hp0Next hp0Orig hvnP hrimP hisO h4m hw2
  obtain ⟨hd_out, hf_out_len, hinner_ex⟩ := hout_data
  wr_set isOut := outerMarkPrefix P_0 d_out isEven_out omLen
  have hln : (posRotNextList P_0).length = 2 * P_0.m := by simp [posRotNextList]
  have hlog : (posRotOrigList P_0).length = 2 * P_0.m := by simp [posRotOrigList]
  have hliso : isOut.length = 2 * P_0.m := length_outerMarkPrefix P_0 d_out isEven_out omLen
  have hrim_info3 : ∀ v ∈ rim, v < vNewArr.length ∧ vNewArr.getD v 0 = vNew v ∧ vNew v < nExt :=
    fun v hv => ⟨(hrim_info v hv).1, (hrim_info v hv).2.1, (hrim_info v hv).2.2.1⟩
  sep_step from (rim, nExt, vNew, vNewArr, P_0) with hd0_lt hd0_orig hd0_tgt -- d0 := findDartP(...)
  wr_set d0v := d0
  obtain ⟨isEven_ex, hfl_ex, hlab_ex, hneq_ex⟩ := hinner_ex d0v hd0_lt hd0_orig hd0_tgt
  have hnot_sf_iff : isOut.getD d0v 0 = 0 ↔
      ¬ P_0.toMap.SameFace
        (if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
         else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩)
        ⟨2 * d0v, by dsimp [PosRot.toMap]; wr_omega⟩ :=
    outerMark_eq_zero_iff_not_sameFace hP0 hCl0 hd_out hf_out_len hd0_lt
  have hiso_get : isOut[d0v]'(by wr_omega) = isOut.getD d0v 0 := (List.getD_eq_getElem isOut 0 (by wr_omega)).symm
  sep_step -- cur := d0
  sep_step -- ok := 1
  sep_for (fun i (okv : ℕ) =>
    ⟨[p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, rim.length, isOutPtr,
      d0v, (evenFaceNext P_0)^[i] d0v, okv, i, 0, 0, 0, 0],
      (¬ 2 ≤ okv) ∧
        (okv = 1 ↔ ∀ t < i, ∀ ht : t < rim.length,
          P_0.origin ((evenFaceNext P_0)^[t] d0v) = vNew (rim[t]'ht)),
      80 * (rim.length - i) + 45,
      [Assn.list p0Off (posRotOffsets P_0), Assn.list p0Rot P_0.rot.flatten,
       Assn.list p0Next (posRotNextList P_0), Assn.list p0Orig (posRotOrigList P_0),
       Assn.list vnPtr vNewArr, Assn.list rimPtr rim, Assn.list isOutPtr isOut]⟩)
    with okv
  · wr_set curv := (evenFaceNext P_0)^[i] d0v
    have hcur_lt : curv < 2 * P_0.m := evenFaceNext_iterate_lt hP0 hd0_lt i
    have hi_lt : i < rim.length := by wr_omega
    have hvi_info := hrim_info _ (List.getElem_mem hi_lt)
    have hui_get : vNewArr[rim[i]'hi_lt]'hvi_info.1 = vNew (rim[i]'hi_lt) := by
      rw [← List.getD_eq_getElem _ 0]; exact hvi_info.2.1
    have hcur_next : evenFaceNext P_0 curv = (evenFaceNext P_0)^[i + 1] d0v := by
      rw [Function.iterate_succ_apply']
    sep_step -- vi
    sep_step; rw [hui_get] at hui; subst hui
    have horg_get : (posRotOrigList P_0)[curv]'(by wr_omega) = P_0.origin curv := by simp [posRotOrigList]
    sep_step; rw [horg_get] at horg; subst horg
    sep_step
    · sep_step; sep_step from (P_0, curv); sep_run
      rw [hinv_1]
      refine ⟨fun h t ht htl => ?_, fun h t ht htl => h t (by wr_omega) htl⟩
      by_cases hti : t = i
      · subst hti; exact hcond
      · exact h t (by wr_omega) htl
    · sep_step; sep_step from (P_0, curv); sep_run
      exact ⟨fun h => by wr_omega, fun h => absurd (h i (by wr_omega) hi_lt) hcond⟩
  · sep_step -- if cur == d0
    · sep_step -- skip
      sep_step -- om := mem[isOut + d0]
      sep_step -- if om == 0
      · have hcond0 : isOut.getD d0v 0 = 0 := by rw [← hiso_get]; exact hcond_1
        sep_step; sep_step -- skip; return
        by_cases hok0 : okv = 0
        · subst hok0
          have hfalse_ex : isEven_ex = false := by
            by_contra hne
            have htr : isEven_ex = true := by cases isEven_ex; exact absurd rfl hne; rfl
            subst htr
            have hall : ∀ t < rim.length, ∀ ht : t < rim.length,
                P_0.origin ((evenFaceNext P_0)^[t] d0v) = vNew (rim[t]'ht) := fun t _ ht => by
              have h1 := hlab_ex ⟨t, ht⟩; simp only [↓reduceIte] at h1
              rw [toMap_faceStep_iterate_even hP0 hd0_lt t] at h1
              have hdiv : (2 * (evenFaceNext P_0)^[t] d0v) / 2 = (evenFaceNext P_0)^[t] d0v := by wr_omega
              dsimp only at h1; rw [hdiv] at h1
              have ho_lt : P_0.origin ((evenFaceNext P_0)^[t] d0v) < nExt :=
                hPn ▸ P_0.origin_lt hP0 (evenFaceNext_iterate_lt hP0 hd0_lt t)
              rw [← hvNew_vOld _ ho_lt, h1]; rfl
            have h1 := hinv_1.mpr hall; wr_omega
          subst hfalse_ex
          sep_exists p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, isOutPtr, d0v, false
          · simp only [Bool.toNat_false]; wr_omega
          · exact ⟨hd_out, hd0_lt, hd0_orig, hd0_tgt, hfl_ex, hlab_ex, hneq_ex⟩
        · have hok1 : okv = 1 := by wr_omega
          subst hok1
          have hstep_all : ∀ i : Fin rim.length,
              P_0.origin ((evenFaceNext P_0)^[i.1] d0v) = vNew rim[i] :=
            fun i => hinv_1.mp rfl i.1 i.2 i.2
          have ⟨hfl_t, hlab_t⟩ := faceLength_eq_of_rim_loop hP0 hrim4 hrim_nd
            (fun v hv => (hrim_info v hv).2.2) hd0_lt hstep_all hcond
          have hneq_t := hnot_sf_iff.mp hcond0
          sep_exists p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, isOutPtr, d0v, true
          · simp only [Bool.toNat_true]; wr_omega
          · exact ⟨hd_out, hd0_lt, hd0_orig, hd0_tgt, hfl_t, hlab_t, hneq_t⟩
      · have hcond_ne : isOut.getD d0v 0 ≠ 0 := by rw [← hiso_get]; exact hcond_1
        have hfalse_ex : isEven_ex = false := by
          by_contra hne
          have htr : isEven_ex = true := by cases isEven_ex; exact absurd rfl hne; rfl
          subst htr
          simp only [↓reduceIte] at hneq_ex
          exact hcond_ne (hnot_sf_iff.mpr hneq_ex)
        subst hfalse_ex
        sep_step; sep_step -- ok := 0; return
        sep_exists p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, isOutPtr, d0v, false
        · simp only [Bool.toNat_false]; wr_omega
        · exact ⟨hd_out, hd0_lt, hd0_orig, hd0_tgt, hfl_ex, hlab_ex, hneq_ex⟩
    · have hfalse_ex : isEven_ex = false := by
        by_contra hne
        have htr : isEven_ex = true := by cases isEven_ex; exact absurd rfl hne; rfl
        subst htr
        have hfix : P_0.toMap.faceStep^[rim.length] ⟨2 * d0v, by dsimp [PosRot.toMap]; wr_omega⟩ =
            ⟨2 * d0v, by dsimp [PosRot.toMap]; wr_omega⟩ := by
          rw [← hfl_ex]; exact Function.iterate_minimalPeriod
        rw [toMap_faceStep_iterate_even hP0 hd0_lt rim.length] at hfix
        have hval := congrArg Fin.val hfix; dsimp at hval
        exact hcond (by wr_omega)
      subst hfalse_ex
      sep_step -- ok := 0
      sep_step -- om := mem[isOut + d0]
      sep_step -- if om == 0
      · sep_step; sep_step
        sep_exists p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, isOutPtr, d0v, false
        · simp only [Bool.toNat_false]; wr_omega
        · exact ⟨hd_out, hd0_lt, hd0_orig, hd0_tgt, hfl_ex, hlab_ex, hneq_ex⟩
      · sep_step; sep_step
        sep_exists p0Off, p0Rot, p0Next, p0Orig, vnPtr, rimPtr, isOutPtr, d0v, false
        · simp only [Bool.toNat_false]; wr_omega
        · exact ⟨hd_out, hd0_lt, hd0_orig, hd0_tgt, hfl_ex, hlab_ex, hneq_ex⟩

end

end MinorDecomp
