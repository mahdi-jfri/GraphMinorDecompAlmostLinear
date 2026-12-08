module

public import MinorDecomp.Lean.LocalSearchFlags
public import MinorDecomp.Lean.LocalSearchLoop
import MinorDecomp.Wram.FastArithHook

/-!
# From the separator to the side flags (for Korhonen, Lemma 7.1)

When the search of Lemma 7.1 (`lem:algffwlpre`) finds a separator, the
flow answer at `h` is `1 :: encList S ++ encList A_side`. Korhonen's proof puts a hyperedge into
`B₁` when all its vertices are in `A_side ∪ Y₀`. This file gives the parts used to compute this.

* `lsMarkSide` marks the vertices of a list in a mark array.
* `ls_out_split` cuts the work area into the parts of the answer.
* `lsFlag_iff` says that the flag of `lsEdgeInside` is the test of Korhonen's proof.
* `lsFlagged` reads the set of flagged hyperedges back from the flags.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Marking a list -/

/-- Write `1` at `cP + v` for each `v` in `sP[0..sLen)`. -/
wram_def lsMarkSide (cP, sP, sLen) {
  for i in 0 .. sLen {
    v := mem[sP + i]
    mem[cP + v] := 1
  }
  return 0
}

def lsMarkSideSpec (w : ℕ) : Spec (ℕ × Finset ℕ × List ℕ) where
  pre := fun (n, Y, side) args =>
    ⨆ (cP : ℕ) (sP : ℕ),
      ⌜args = [cP, sP, side.length] ∧ (∀ v ∈ side, v < n) ∧ 1 < 2 ^ w⌝ *
      Assn.list cP (lsMarkArr n Y 1 0) * Assn.list sP side
  post := fun (n, Y, side) args r =>
    ⨆ (cP : ℕ) (sP : ℕ),
      ⌜args = [cP, sP, side.length] ∧ r = 0⌝ *
      Assn.list cP (lsMarkArr n (Y ∪ side.toFinset) 1 0) * Assn.list sP side

theorem lsMarkSide_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lsMarkSide) :
    Meets w p f ((lsMarkSideSpec w).withCost fun x _ => 30 * x.2.2.length + 20) := by
  sep_enter ⟨n, Y, side⟩ with hside hw1
  sep_for (fun i (v : ℕ) => ⟨[cP, sP, side.length, i, v], i ≤ side.length,
      20 * (side.length - i) + 10,
      [Assn.list cP (lsMarkArr n (Y ∪ (side.take i).toFinset) 1 0), Assn.list sP side]⟩)
    with v0
  · have hv := hside _ (List.getElem_mem hhi)
    have hset : (lsMarkArr n (Y ∪ (side.take i).toFinset) 1 0).set side[i] 1 =
        lsMarkArr n (Y ∪ (side.take (i + 1)).toFinset) 1 0 := by
      rw [lsMarkArr_set, List.take_add_one, List.getElem?_eq_getElem hhi]
      congr 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, Option.toList_some,
        List.mem_append, List.mem_singleton]
      tauto
    have hlenM : side[i] < (lsMarkArr n (Y ∪ (side.take i).toFinset) 1 0).length := by
      rw [length_lsMarkArr]; exact hv
    sep_step
    sep_step
  · rw [List.take_of_length_le (le_refl _)]
    sep_run

/-! ## The parts of the answer -/

/-- The answer `1 :: encList S ++ encList A_side`, followed by the rest of the work area, as its
parts. -/
lemma ls_out_split (h : ℕ) (S A rest : List ℕ) :
    Assn.list h ((1 :: encList S ++ encList A) ++ rest) =
      Assn.list h (1 :: S.length :: S) * (h + 2 + S.length ↦ A.length) *
        Assn.list (h + 3 + S.length) A * Assn.list (h + 3 + S.length + A.length) rest := by
  have e1 : (1 :: encList S ++ encList A) ++ rest =
      (1 :: S.length :: S) ++ (A.length :: (A ++ rest)) := by simp [encList]
  rw [e1, Assn.list_append, Assn.list_cons (h + (1 :: S.length :: S).length) A.length (A ++ rest),
    Assn.list_append]
  have e2 : h + (1 :: S.length :: S).length = h + 2 + S.length := by simp; wr_omega
  have e3 : h + 2 + S.length + 1 = h + 3 + S.length := by wr_omega
  rw [e2, e3]
  simp only [mul_assoc]

/-! ## The flag test -/

/-- For a hyperedge `e` whose vertices have numbers below `n`, the flag of `lsEdgeInside` is `1`
exactly when the numbers of all vertices of `e` are in `A_side ∪ Y₀`. -/
lemma lsFlag_iff {S : HGState} {vMark : List ℕ} {n : ℕ} {Aside Y₀ : Finset ℕ} {e : ℕ}
    (hV : S.Valid) (he : e ∈ S.toHGraph.edges)
    (hlt : ∀ v ∈ S.toHGraph.inc e, vMark.getD v 0 - 1 < n) :
    lsInsideFlag (lsMarkArr n Aside 1 0) (lsMarkArr n Y₀ 0 1) (lsSlotIdx S.incV vMark)
        (S.eSlots e) = 1 ↔
      (S.toHGraph.inc e).image (fun v => vMark.getD v 0 - 1) ⊆ Aside ∪ Y₀ := by
  have ⟨_, _, _, hmem⟩ := lsEdge_facts hV he
  have hin : ∀ i < n, lsInside (lsMarkArr n Aside 1 0) (lsMarkArr n Y₀ 0 1) i ↔
      i ∈ Aside ∪ Y₀ := by
    intro i hi
    unfold lsInside
    rw [getD_lsMarkArr hi, getD_lsMarkArr hi, Finset.mem_union]
    split_ifs <;> simp_all
  unfold lsInsideFlag
  constructor
  · intro hf
    have hall : ∀ s ∈ S.eSlots e,
        lsInside (lsMarkArr n Aside 1 0) (lsMarkArr n Y₀ 0 1) (lsSlotIdx S.incV vMark s) := by
      by_contra hc
      rw [ite_eq_right hc] at hf
      exact absurd hf (by norm_num)
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨s, hs, rfl⟩ := (hmem v).mp hv
    exact (hin _ (hlt _ hv)).mp (hall s hs)
  · intro hsub
    rw [ite_eq_left]
    intro s hs
    have hv : S.incV.getD s 0 ∈ S.toHGraph.inc e := (hmem _).mpr ⟨s, hs, rfl⟩
    exact (hin _ (hlt _ hv)).mpr (hsub (Finset.mem_image_of_mem _ hv))

/-! ## Reading the flags -/

/-- The hyperedges of `A` whose flag in `F` is `1`. -/
def lsFlagged (A F : List ℕ) : Finset ℕ :=
  (((A.zip F).filter fun q => q.2 = 1).map Prod.fst).toFinset

lemma lsFlagged_map (A : List ℕ) (g : ℕ → ℕ) :
    lsFlagged A (A.map g) = A.toFinset.filter fun e => g e = 1 := by
  induction A with
  | nil => simp [lsFlagged]
  | cons a A ih =>
    unfold lsFlagged at ih ⊢
    by_cases ha : g a = 1
    · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, ha, decide_true,
        ite_true, List.map_cons, List.toFinset_cons, ih, List.toFinset_cons, Finset.filter_insert,
        ite_true]
    · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, ha, decide_false,
        Bool.false_eq_true, ite_false, ih, List.toFinset_cons, Finset.filter_insert, ite_false]

end MinorDecomp
