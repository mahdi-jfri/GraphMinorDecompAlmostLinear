module

public import MinorDecomp.Drivers.SplitBound
public import MinorDecomp.Torso.WallExtract
public import MinorDecomp.Wram.Incidence
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM generator for `topRowGridAllowed g a` (`SplitAllowedAlgo`)

Builds `encodeConcreteRows (topRowGridAllowed g a)` on the Word RAM in `O((g^2 + 1)^a * (g^2 * a + g^2))`
time and `O(g^2 + a)` scratch space (plus the output buffer of size at most
`topRowAllowedCap g a = 1 + (g^2 + 1)^a * (5 * g^2 + a + 3)`), with 100% block-preserving memory.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## Size bounds for `grid g g`, `gridRowOfCode`, and `topRowGridAllowed` -/

/-- Static upper bound on `(encodeConcreteRows (topRowGridAllowed g a)).length`. -/
def topRowAllowedCap (g a : ℕ) : ℕ :=
  1 + (g * g + 1) ^ a * (5 * g * g + a + 3)

/-- Scratch space (in words) for `genTopRowAllowed g a`. -/
def topRowAllowedSpace (g a : ℕ) : ℕ :=
  (2 + 4 * g * g) + a + g

theorem grid_edges_length (g : ℕ) :
    (grid g g).edges.length = g * (g - 1) + (g - 1) * g := by
  simp [grid, List.length_flatMap, List.map_const', List.sum_replicate]

theorem grid_encode_length_le (g : ℕ) :
    (grid g g).encode.length ≤ 2 + 4 * g * g := by
  rw [graph_encode_length]
  change 2 + 2 * (grid g g).edges.length ≤ 2 + 4 * g * g
  rw [grid_edges_length]
  have h1 : g * (g - 1) ≤ g * g := Nat.mul_le_mul_left g (Nat.sub_le g 1)
  have h2 : (g - 1) * g ≤ g * g := Nat.mul_le_mul_right g (Nat.sub_le g 1)
  have h4g : 4 * g * g = 4 * (g * g) := by ring
  wr_omega

theorem gridRowOfCode_labels_sum (g a code : ℕ) :
    ((gridRowOfCode g a code).labels.map List.length).sum ≤ a := by
  have haux : ∀ (xs : List ℕ),
      ((List.range (g * g)).map fun u => (xs.filter fun i => (code / (g * g + 1) ^ i) % (g * g + 1) == u).length).sum ≤
        xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x tl ih =>
      have hstep : ∀ (us : List ℕ), us.Nodup →
          (us.map fun u => ((x :: tl).filter fun i => (code / (g * g + 1) ^ i) % (g * g + 1) == u).length).sum ≤
            (us.map fun u => (tl.filter fun i => (code / (g * g + 1) ^ i) % (g * g + 1) == u).length).sum + 1 := by
        intro us hnd
        induction us with
        | nil => simp
        | cons u rest ihu =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          by_cases heq : ((code / (g * g + 1) ^ x) % (g * g + 1) == u) = true
          · rw [List.filter_cons, heq, ite_eq_left rfl, List.length_cons]
            have hrest : (rest.map fun v => ((x :: tl).filter fun i => (code / (g * g + 1) ^ i) % (g * g + 1) == v).length).sum =
                (rest.map fun v => (tl.filter fun i => (code / (g * g + 1) ^ i) % (g * g + 1) == v).length).sum := by
              congr 1; apply List.map_congr_left; intro v hv
              have hne : ((code / (g * g + 1) ^ x) % (g * g + 1) == v) = false := by
                rw [beq_eq_false_iff_ne]
                intro h1; rw [beq_iff_eq] at heq
                exact hnd.1 (by rw [← heq, h1]; exact hv)
              rw [List.filter_cons, hne]; rfl
            wr_omega
          · have hne : ((code / (g * g + 1) ^ x) % (g * g + 1) == u) = false := by
              cases h : ((code / (g * g + 1) ^ x) % (g * g + 1) == u) <;> simp_all
            rw [List.filter_cons, hne]; simp only [Bool.false_eq_true, ↓reduceIte]
            have := ihu hnd.2; wr_omega
      have h1 := hstep (List.range (g * g)) List.nodup_range
      simp only [List.length_cons]; wr_omega
  simpa [gridRowOfCode, List.map_map, Function.comp_def] using haux (List.range a)

theorem gridRowOfCode_encode_length_le (g a code : ℕ) :
    (gridRowOfCode g a code).encode.length ≤ 5 * g * g + a + 3 := by
  have h1 := grid_encode_length_le g
  have h2 := gridRowOfCode_labels_sum g a code
  have h3 : (encLists (gridRowOfCode g a code).labels).length =
      1 + g * g + ((gridRowOfCode g a code).labels.map List.length).sum := by
    have haux : ∀ ls : List (List ℕ), (encLists ls).length = 1 + ls.length + (ls.map List.length).sum := by
      intro ls; simp only [encLists, List.length_cons, List.length_flatMap]
      induction ls with
      | nil => simp
      | cons b t ih => simp [encList]; wr_omega
    rw [haux]; simp [gridRowOfCode]
  have h5g : 4 * g * g + g * g = 5 * g * g := by ring
  simp only [ConcreteRow.encode, List.length_append]
  change (grid g g).encode.length + (encLists (gridRowOfCode g a code).labels).length ≤ 5 * g * g + a + 3
  wr_omega

theorem encodeConcreteRows_topRowGridAllowed_le (g a : ℕ) :
    (encodeConcreteRows (topRowGridAllowed g a)).length ≤ topRowAllowedCap g a := by
  unfold encodeConcreteRows topRowAllowedCap
  rw [List.length_cons, List.length_flatMap]
  have hsum : ∀ rs : List ConcreteRow,
      (∀ R ∈ rs, R.encode.length ≤ 5 * g * g + a + 3) →
      (rs.map fun R => R.encode.length).sum ≤ rs.length * (5 * g * g + a + 3) := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have h1 := hrs r (List.mem_cons_self ..)
      have h2 := ih fun x hx => hrs x (List.mem_cons_of_mem r hx)
      wr_omega
  have hall : ∀ R ∈ topRowGridAllowed g a, R.encode.length ≤ 5 * g * g + a + 3 := by
    intro R hR
    rcases List.mem_map.mp (List.mem_filter.mp hR).1 with ⟨code, _, rfl⟩
    exact gridRowOfCode_encode_length_le g a code
  have hlen : (topRowGridAllowed g a).length ≤ (g * g + 1) ^ a := by
    unfold topRowGridAllowed
    exact (List.length_filter_le _ _).trans (by simp)
  have h1 := hsum (topRowGridAllowed g a) hall
  have h2 := Nat.mul_le_mul_right (5 * g * g + a + 3) hlen
  wr_omega

/-! ## 1. `emitGridGraph`: write `(grid g g).encode` at `outPtr` -/

/-- Emit `(grid g g).encode` into `outPtr` (for `g ≥ 1`), returning `(grid g g).encode.length`. -/
wram_def emitGridGraph (g, outPtr) {
  n := g * g
  gm1 := g - 1
  m := g * gm1 + gm1 * g
  mem[outPtr] := n
  mem[outPtr + 1] := m
  cur := outPtr + 2
  i := 0
  while i < g {
    j := 0
    while j < gm1 {
      u := i * g + j
      mem[cur] := u
      mem[cur + 1] := u + 1
      cur := cur + 2
      j := j + 1
      u := 0
    }
    i := i + 1
    j := 0
  }
  i := 0
  while i < gm1 {
    j := 0
    while j < g {
      u := i * g + j
      mem[cur] := u
      mem[cur + 1] := u + g
      cur := cur + 2
      j := j + 1
      u := 0
    }
    i := i + 1
    j := 0
  }
  return cur - outPtr
}

/-- Specification of `emitGridGraph`. -/
def emitGridGraphSpec (w : ℕ) : Spec ℕ where
  pre := fun g args => ⨆ outPtr : ℕ,
    ⌜args = [g, outPtr] ∧ 1 ≤ g ∧ outPtr + (2 + 4 * g * g) < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.block outPtr (2 + 4 * g * g)
  post := fun g args len => ⨆ outPtr : ℕ,
    ⌜args = [g, outPtr] ∧ len = (grid g g).encode.length ∧ len ≤ 2 + 4 * g * g⌝ *
    Assn.list outPtr (grid g g).encode *
    Assn.block (outPtr + len) (2 + 4 * g * g - len)

private lemma sa_block_split (a k m : ℕ) :
    Assn.block a (k + m) = Assn.block a k * Assn.block (a + k) m :=
  Assn.block_add a k m

private lemma sa_list_of_block (a n : ℕ) :
    Assn.block a n ≤ ⨆ l : List ℕ, ⌜l.length = n⌝ * Assn.list a l :=
  Assn.block_le_iff.mpr fun l hl => by
    refine Assn.le_iSup_of l ?_; rw [Assn.pure_of_holds hl, one_mul]

private lemma sa_block_one (a : ℕ) :
    Assn.block a 1 ≤ ⨆ v : ℕ, (a ↦ v) :=
  Assn.block_le_iff.mpr fun l hl => by
    cases l with
    | nil => simp at hl
    | cons v t =>
      cases t with
      | nil => exact Assn.le_iSup_of v (by rw [Assn.list_singleton])
      | cons _ _ => simp at hl

private lemma sa_edgeCells_append (es₁ es₂ : List (ℕ × ℕ)) :
    edgeCells (es₁ ++ es₂) = edgeCells es₁ ++ edgeCells es₂ := by
  simp [edgeCells]

private lemma sa_edgeCells_singleton (u v : ℕ) : edgeCells [(u, v)] = [u, v] := rfl

private lemma sa_length_edgeCells (es : List (ℕ × ℕ)) :
    (edgeCells es).length = 2 * es.length := by
  rw [length_edgeCells]; wr_omega

private lemma sa_horz_len (g i : ℕ) :
    ((List.range i).flatMap fun r => (List.range (g - 1)).map fun j =>
      (gridVertex g r j, gridVertex g r (j + 1))).length = i * (g - 1) := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

private lemma sa_vert_len (g i : ℕ) :
    ((List.range i).flatMap fun r => (List.range g).map fun j =>
      (gridVertex g r j, gridVertex g (r + 1) j)).length = i * g := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

set_option maxHeartbeats 1200000 in
theorem emitGridGraph_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitGridGraph) :
    Meets w p f ((emitGridGraphSpec w).withCost fun g _ => 180 * (g * g) + 120) := by
  sep_enter g with hg houtFit hw4
  have hgl : (grid g g).encode.length ≤ 2 + 4 * g * g := grid_encode_length_le g
  wr_set mH := g * (g - 1)
  wr_set mV := (g - 1) * g
  wr_set m := mH + mV
  have h2g2 : 2 * g * g = g * g + g * g := by ring
  have h4g2 : 4 * g * g = 2 * (2 * g * g) := by ring
  have hm_le : m ≤ 2 * g * g := by
    have h1 : g * (g - 1) ≤ g * g := Nat.mul_le_mul_left g (Nat.sub_le g 1)
    have h2 : (g - 1) * g ≤ g * g := Nat.mul_le_mul_right g (Nat.sub_le g 1)
    dsimp [m, mH, mV]; wr_omega
  sep_apply (show Assn.block outPtr (2 + 4 * g * g) =
      Assn.block outPtr 1 * Assn.block (outPtr + 1) 1 *
      Assn.block (outPtr + 1 + 1) (2 * m) *
      Assn.block (outPtr + 1 + 1 + 2 * m) (2 + 4 * g * g - (2 + 2 * m)) by
    rw [← Assn.block_add, ← Assn.block_add,
      show outPtr + 1 + 1 + 2 * m = outPtr + (1 + 1 + 2 * m) by wr_omega, ← Assn.block_add]
    congr 1; wr_omega)
  sep_apply sa_block_one outPtr
  sep_apply sa_block_one (outPtr + 1)
  sep_step -- n := g * g
  sep_step -- gm1 := g - 1
  sep_step -- m := g * gm1 + gm1 * g
  subst hm_1
  sep_step -- mem[outPtr] := g * g
  sep_step -- mem[outPtr + 1] := m
  sep_step -- cur := outPtr + 2
  sep_step -- i := 0
  let horzRow (r j : ℕ) : List (ℕ × ℕ) :=
    (List.range j).map fun c => (gridVertex g r c, gridVertex g r (c + 1))
  let horzPref (i : ℕ) : List (ℕ × ℕ) := (List.range i).flatMap fun r => horzRow r (g - 1)
  let vertRow (r j : ℕ) : List (ℕ × ℕ) :=
    (List.range j).map fun c => (gridVertex g r c, gridVertex g (r + 1) c)
  let vertPref (i : ℕ) : List (ℕ × ℕ) := (List.range i).flatMap fun r => vertRow r g
  -- Loop 1: horizontal edges
  let cLoop2 : ℤ := (75 * (g : ℤ) + 25) * ((g : ℤ) - 1) + 25
  sep_while (fun i : ℕ =>
      ⟨[g, outPtr, g * g, g - 1, m, outPtr + 2 + 2 * (i * (g - 1)), i, 0, 0],
        i ≤ g,
        (75 * ((g : ℤ) - 1) + 35) * ((g : ℤ) - (i : ℤ)) + cLoop2 + 25,
        [(outPtr ↦ g * g), (outPtr + 1 ↦ m),
         Assn.list (outPtr + 2) (edgeCells (horzPref i)),
         Assn.block (outPtr + 2 + 2 * (i * (g - 1))) (2 * m - 2 * (i * (g - 1))),
         Assn.block (outPtr + 1 + 1 + 2 * m) (2 + 4 * g * g - (2 + 2 * m))]⟩)
    (fun i => g - i) from 0 with i
  · have hi : i < g := hcond
    sep_step -- j := 0
    sep_while (fun j : ℕ =>
        ⟨[g, outPtr, g * g, g - 1, m, outPtr + 2 + 2 * (i * (g - 1) + j), i, j, 0],
          j ≤ g - 1,
          65 * ((g : ℤ) - 1 - (j : ℤ)) + (75 * ((g : ℤ) - 1) + 35) * ((g : ℤ) - ((i : ℤ) + 1)) + cLoop2 + 45,
          [(outPtr ↦ g * g), (outPtr + 1 ↦ m),
           Assn.list (outPtr + 2) (edgeCells (horzPref i ++ horzRow i j)),
           Assn.block (outPtr + 2 + 2 * (i * (g - 1) + j)) (2 * m - 2 * (i * (g - 1) + j)),
           Assn.block (outPtr + 1 + 1 + 2 * m) (2 + 4 * g * g - (2 + 2 * m))]⟩)
      (fun j => g - 1 - j) from 0 with j
    · have hj : j < g - 1 := hcond_1
      have hij_lt : i * (g - 1) + j < m := by
        have h1 : (i + 1) * (g - 1) ≤ g * (g - 1) := Nat.mul_le_mul_right _ (by wr_omega)
        rw [Nat.succ_mul] at h1; dsimp [m, mH]; wr_omega
      have hu_lt : i * g + j + 1 < g * g := by
        have h1 : (i + 1) * g ≤ g * g := Nat.mul_le_mul_right _ (by wr_omega)
        rw [Nat.succ_mul] at h1; wr_omega
      rw [show 2 * m - 2 * (i * (g - 1) + j) = 1 + (1 + (2 * m - 2 * (i * (g - 1) + (j + 1)))) by wr_omega]
      sep_apply sa_block_split (outPtr + 2 + 2 * (i * (g - 1) + j)) 1 _
      sep_apply sa_block_split (outPtr + 2 + 2 * (i * (g - 1) + j) + 1) 1 _
      sep_apply sa_block_one (outPtr + 2 + 2 * (i * (g - 1) + j))
      sep_apply sa_block_one (outPtr + 2 + 2 * (i * (g - 1) + j) + 1)
      sep_step -- u := i * g + j
      subst hu
      sep_step -- mem[cur] := u
      sep_step -- mem[cur + 1] := u + 1
      sep_step -- cur := cur + 2
      subst hcur
      sep_step -- j := j + 1
      have hlen_p : (edgeCells (horzPref i ++ horzRow i j)).length = 2 * (i * (g - 1) + j) := by
        rw [sa_length_edgeCells, List.length_append, sa_horz_len]; simp [horzRow]
      have hstep_r : horzPref i ++ horzRow i (j + 1) = (horzPref i ++ horzRow i j) ++ [(i * g + j, i * g + j + 1)] := by
        simp [horzRow, List.range_succ, gridVertex, List.append_assoc, Nat.add_assoc]
      have hjoin :
          Assn.list (outPtr + 2) (edgeCells (horzPref i ++ horzRow i j)) *
          (outPtr + 2 + 2 * (i * (g - 1) + j) ↦ i * g + j) *
          (outPtr + 2 + 2 * (i * (g - 1) + j) + 1 ↦ i * g + j + 1) =
          Assn.list (outPtr + 2) (edgeCells (horzPref i ++ horzRow i (j + 1))) := by
        rw [hstep_r, sa_edgeCells_append (horzPref i ++ horzRow i j), sa_edgeCells_singleton,
          Assn.list_append, hlen_p, Assn.list_cons, Assn.list_singleton, mul_assoc]
      sep_apply hjoin
      rw [show outPtr + 2 + 2 * (i * (g - 1) + j) + 2 = outPtr + 2 + 2 * (i * (g - 1) + (j + 1)) by wr_omega]
      sep_step -- u := 0
    · have hj : j = g - 1 := by wr_omega
      subst hj
      have hpref_succ : horzPref (i + 1) = horzPref i ++ horzRow i (g - 1) := by
        simp [horzPref, List.range_succ, List.flatMap_append]
      rw [← hpref_succ, show i * (g - 1) + (g - 1) = (i + 1) * (g - 1) by rw [Nat.succ_mul]]
      sep_step -- i := i + 1
      sep_step -- j := 0
    · simp only [horzRow, List.range_zero, List.map_nil, List.append_nil]
  -- Loop 2: vertical edges
  · rcases (show g = i by wr_omega) with rfl
    sep_step -- i := 0
    sep_while (fun i : ℕ =>
        ⟨[g, outPtr, g * g, g - 1, m, outPtr + 2 + 2 * (mH + i * g), i, 0, 0],
          i ≤ g - 1,
          (75 * (g : ℤ) + 25) * ((g : ℤ) - 1 - (i : ℤ)) + 25,
          [(outPtr ↦ g * g), (outPtr + 1 ↦ m),
           Assn.list (outPtr + 2) (edgeCells (horzPref g ++ vertPref i)),
           Assn.block (outPtr + 2 + 2 * (mH + i * g)) (2 * m - 2 * (mH + i * g)),
           Assn.block (outPtr + 1 + 1 + 2 * m) (2 + 4 * g * g - (2 + 2 * m))]⟩)
      (fun i => g - 1 - i) from 0 with i
    · have hi : i < g - 1 := hcond_1
      sep_step -- j := 0
      sep_while (fun j : ℕ =>
          ⟨[g, outPtr, g * g, g - 1, m, outPtr + 2 + 2 * (mH + i * g + j), i, j, 0],
            j ≤ g,
            65 * ((g : ℤ) - (j : ℤ)) + (75 * (g : ℤ) + 25) * ((g : ℤ) - 1 - ((i : ℤ) + 1)) + 45,
            [(outPtr ↦ g * g), (outPtr + 1 ↦ m),
             Assn.list (outPtr + 2) (edgeCells (horzPref g ++ vertPref i ++ vertRow i j)),
             Assn.block (outPtr + 2 + 2 * (mH + i * g + j)) (2 * m - 2 * (mH + i * g + j)),
             Assn.block (outPtr + 1 + 1 + 2 * m) (2 + 4 * g * g - (2 + 2 * m))]⟩)
        (fun j => g - j) from 0 with j
      · have hj : j < g := hcond_2
        have hij_lt : mH + i * g + j < m := by
          have h1 : (i + 1) * g ≤ (g - 1) * g := Nat.mul_le_mul_right _ (by wr_omega)
          rw [Nat.succ_mul] at h1; dsimp [m, mV]; wr_omega
        have hu_lt : i * g + j + g < g * g := by
          have h1 : (i + 2) * g ≤ g * g := Nat.mul_le_mul_right _ (by wr_omega)
          rw [Nat.add_mul] at h1; wr_omega
        rw [show 2 * m - 2 * (mH + i * g + j) = 1 + (1 + (2 * m - 2 * (mH + i * g + (j + 1)))) by wr_omega]
        sep_apply sa_block_split (outPtr + 2 + 2 * (mH + i * g + j)) 1 _
        sep_apply sa_block_split (outPtr + 2 + 2 * (mH + i * g + j) + 1) 1 _
        sep_apply sa_block_one (outPtr + 2 + 2 * (mH + i * g + j))
        sep_apply sa_block_one (outPtr + 2 + 2 * (mH + i * g + j) + 1)
        sep_step -- u := i * g + j
        subst hu
        sep_step -- mem[cur] := u
        sep_step -- mem[cur + 1] := u + g
        sep_step -- cur := cur + 2
        subst hcur
        sep_step -- j := j + 1
        have hlen_p : (edgeCells (horzPref g ++ vertPref i ++ vertRow i j)).length = 2 * (mH + i * g + j) := by
          rw [sa_length_edgeCells, List.length_append, List.length_append, sa_horz_len, sa_vert_len]
          simp [vertRow, mH]
        have hstep_r : horzPref g ++ vertPref i ++ vertRow i (j + 1) =
            (horzPref g ++ vertPref i ++ vertRow i j) ++ [(i * g + j, i * g + j + g)] := by
          simp [vertRow, List.range_succ, gridVertex, Nat.succ_mul, List.append_assoc]; wr_omega
        have hjoin :
            Assn.list (outPtr + 2) (edgeCells (horzPref g ++ vertPref i ++ vertRow i j)) *
            (outPtr + 2 + 2 * (mH + i * g + j) ↦ i * g + j) *
            (outPtr + 2 + 2 * (mH + i * g + j) + 1 ↦ i * g + j + g) =
            Assn.list (outPtr + 2) (edgeCells (horzPref g ++ vertPref i ++ vertRow i (j + 1))) := by
          rw [hstep_r, sa_edgeCells_append (horzPref g ++ vertPref i ++ vertRow i j), sa_edgeCells_singleton,
            Assn.list_append, hlen_p, Assn.list_cons, Assn.list_singleton, mul_assoc]
        sep_apply hjoin
        rw [show outPtr + 2 + 2 * (mH + i * g + j) + 2 = outPtr + 2 + 2 * (mH + i * g + (j + 1)) by wr_omega]
        sep_step -- u := 0
      · rcases (show g = j by wr_omega) with rfl
        have hpref_succ : horzPref g ++ vertPref (i + 1) = horzPref g ++ vertPref i ++ vertRow i g := by
          simp [vertPref, List.range_succ, List.flatMap_append, List.append_assoc]
        rw [← hpref_succ, show mH + i * g + g = mH + (i + 1) * g by rw [Nat.succ_mul]; wr_omega]
        sep_step -- i := i + 1
        sep_step -- j := 0
      · simp only [vertRow, List.range_zero, List.map_nil, List.append_nil]
    · have hi : i = g - 1 := by wr_omega
      subst hi
      have hfull_edges : horzPref g ++ vertPref (g - 1) = (grid g g).edges := rfl
      have hm_eq_g : m = (grid g g).m := by
        change m = (grid g g).edges.length; rw [grid_edges_length]
      have hsub0 : 2 * m - 2 * (mH + (g - 1) * g) = 0 := by dsimp [m, mV]; wr_omega
      rw [hfull_edges, hsub0, Assn.block_zero]
      have henc_eq : (outPtr ↦ g * g) * (outPtr + 1 ↦ m) * Assn.list (outPtr + 2) (edgeCells (grid g g).edges) =
          Assn.list outPtr (grid g g).encode := by
        rw [hm_eq_g]; exact (list_encode_eq outPtr (grid g g)).symm
      sep_apply henc_eq
      have hlen_enc : (grid g g).encode.length = 2 + 2 * m := by
        rw [graph_encode_length, hm_eq_g]
      rw [show outPtr + 1 + 1 + 2 * m = outPtr + (grid g g).encode.length by wr_omega,
        show 2 + 4 * g * g - (2 + 2 * m) = 2 + 4 * g * g - (grid g g).encode.length by wr_omega]
      sep_run
    · simp only [vertPref, List.range_zero, List.flatMap_nil, List.append_nil]
    · -- remaining credits cover Loop 2
      dsimp [cLoop2]; simp only [sub_self, mul_zero, zero_add, Nat.cast_zero, sub_zero]; wr_omega
  · simp only [horzPref, List.range_zero, List.flatMap_nil, edgeCells, Assn.list_nil, one_mul]
    sep_entail
    dsimp [cLoop2]
    have hg_z : (1 : ℤ) ≤ (g : ℤ) := Int.ofNat_le.mpr hg
    wr_nlinarith

/-! ## 2. `checkCodeTopRow`: decode base-`(g^2 + 1)` digits and test `topRowNamed` -/

/-- Decode `code` into `a` base-`(g^2 + 1)` digits at `digitsPtr[0..a-1]`, and return `1` iff
`topRowNamed g (gridRowOfCode g a code) = true` (every top-row vertex `0..g-1` appears as a digit). -/
wram_def checkCodeTopRow (fillP : ℕ) (g, a, code, digitsPtr, hasTopPtr) {
  base := g * g + 1
  tmp := fillP(hasTopPtr, g, 0)
  cur := code
  i := 0
  while i < a {
    d := cur % base
    cur := cur / base
    mem[digitsPtr + i] := d
    if d < g {
      mem[hasTopPtr + d] := 1
    }
    i := i + 1
    d := 0
  }
  ok := 1
  c := 0
  while c < g {
    if mem[hasTopPtr + c] == 0 {
      ok := 0
    }
    c := c + 1
  }
  return ok
}

/-- Specification of `checkCodeTopRow`. -/
def checkCodeTopRowSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (g, a, code) args => ⨆ (digitsPtr : ℕ) (hasTopPtr : ℕ),
    ⌜args = [g, a, code, digitsPtr, hasTopPtr] ∧ 1 ≤ g ∧
      g * g + 1 < 2 ^ w ∧ code < 2 ^ w ∧
      digitsPtr + a < 2 ^ w ∧ hasTopPtr + g < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.block digitsPtr a * Assn.block hasTopPtr g
  post := fun (g, a, code) args ok => ⨆ (digitsPtr : ℕ) (hasTopPtr : ℕ),
    let digits : List ℕ := (List.range a).map fun i => (code / (g * g + 1) ^ i) % (g * g + 1)
    ⌜args = [g, a, code, digitsPtr, hasTopPtr] ∧
      ok = (if topRowNamed g (gridRowOfCode g a code) = true then 1 else 0)⌝ *
    Assn.list digitsPtr digits * Assn.block hasTopPtr g

private lemma topRowNamed_iff_exists_digit (g a code : ℕ) :
    topRowNamed g (gridRowOfCode g a code) = true ↔
      ∀ c < g, ∃ i < a, (code / (g * g + 1) ^ i) % (g * g + 1) = c := by
  unfold topRowNamed gridRowOfCode
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · intro h c hc
    have hcl : c < g * g := lt_of_lt_of_le hc (Nat.le_mul_self g)
    have h1 := h c hc
    rw [List.getD_eq_getElem _ _ (by simp [hcl])] at h1
    simp only [List.getElem_map, List.getElem_range] at h1
    rcases h1 with ⟨i, hi⟩
    rw [List.mem_filter, List.mem_range, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  · intro h c hc
    have hcl : c < g * g := lt_of_lt_of_le hc (Nat.le_mul_self g)
    rw [List.getD_eq_getElem _ _ (by simp [hcl])]
    simp only [List.getElem_map, List.getElem_range]
    rcases h c hc with ⟨i, hi, heq⟩
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, beq_iff_eq.mpr heq⟩⟩

theorem checkCodeTopRow_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hp : p.procs[f]? = some (checkCodeTopRow fillP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((checkCodeTopRowSpec w).withCost fun (g, a, _) _ => 80 * a + 65 * g + 90) := by
  sep_enter ⟨g, a, code⟩ with hg hbaseFit hcodeFit hdFit hhtFit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set base := g * g + 1
  have hbase_pos : 0 < base := by wr_omega
  sep_apply sa_list_of_block digitsPtr a
  sep_apply sa_list_of_block hasTopPtr g
  sep_step -- base := g * g + 1
  subst hbase_1
  sep_step from (l_1, 0) -- fillP(hasTopPtr, g, 0)
  rw [h_1]
  sep_step -- cur := code
  sep_step -- i := 0
  let dig (k : ℕ) : ℕ := (code / base ^ k) % base
  have hrep0 : ∀ c < g, (List.replicate g 0).getD c 0 ≠ 0 ↔ ∃ j < 0, dig j = c := by
    intro c hc; simp [hc]
  sep_while (fun st : ℕ × List ℕ × List ℕ =>
      ⟨[g, a, code, digitsPtr, hasTopPtr, base, 0, code / base ^ st.1, st.1, 0, 0, 0],
        st.1 ≤ a ∧ st.2.1.length = a ∧ st.2.2.length = g ∧
          (∀ j < st.1, st.2.1.getD j 0 = dig j) ∧
          (∀ c < g, st.2.2.getD c 0 ≠ 0 ↔ ∃ j < st.1, dig j = c),
        70 * (a - st.1) + 45 * g + 40,
        [Assn.list digitsPtr st.2.1, Assn.list hasTopPtr st.2.2]⟩)
    (fun st => a - st.1) from (0, l, List.replicate g 0) with ⟨i, curD, curHT⟩
  · have hi : i < a := hcond
    have hdiv_step : code / base ^ i / base = code / base ^ (i + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hd_lt : (code / base ^ i) % base < base := Nat.mod_lt _ hbase_pos
    sep_step -- d := cur % base
    subst hd
    sep_step -- cur := cur / base
    subst hcur
    rw [hdiv_step]
    sep_step -- mem[digitsPtr + i] := d
    sep_step -- if d < g
    · sep_step -- mem[hasTopPtr + d] := 1
      sep_step -- i := i + 1
      sep_step -- d := 0
      · intro j hj
        by_cases hjeq : j = i
        · subst hjeq; rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_self]
        · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_ne (by wr_omega),
            ← List.getD_eq_getElem _ _ (by wr_omega)]; exact hinv_3 j (by wr_omega)
      · intro c hc
        by_cases hceq : c = dig i
        · subst hceq
          rw [List.getD_eq_getElem _ _ (by simp [hinv_2]; wr_omega), List.getElem_set_self]
          exact ⟨fun _ => ⟨i, by wr_omega, rfl⟩, fun _ => one_ne_zero⟩
        · have hne : c ≠ code / base ^ i % base := hceq
          rw [List.getD_eq_getElem _ _ (by simp [hinv_2]; wr_omega), List.getElem_set_ne hne.symm,
            ← List.getD_eq_getElem _ _ (by wr_omega), hinv_4 c hc]
          constructor
          · rintro ⟨j, hj, heq⟩; exact ⟨j, by wr_omega, heq⟩
          · rintro ⟨j, hj, heq⟩
            have hjlt : j < i := by
              by_contra hge; rcases (show j = i by wr_omega) with rfl; exact hceq heq.symm
            exact ⟨j, hjlt, heq⟩
    · sep_step -- nop
      sep_step -- i := i + 1
      sep_step -- d := 0
      · intro j hj
        by_cases hjeq : j = i
        · subst hjeq; rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_self]
        · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_ne (by wr_omega),
            ← List.getD_eq_getElem _ _ (by wr_omega)]; exact hinv_3 j (by wr_omega)
      · intro c hc
        rw [hinv_4 c hc]
        constructor
        · rintro ⟨j, hj, heq⟩; exact ⟨j, by wr_omega, heq⟩
        · rintro ⟨j, hj, heq⟩
          have hjlt : j < i := by
            by_contra hge; rcases (show j = i by wr_omega) with rfl; dsimp [dig] at heq; wr_omega
          exact ⟨j, hjlt, heq⟩
  · rcases (show a = i by wr_omega) with rfl
    have hcurD_eq : curD = (List.range a).map dig := by
      apply List.ext_getElem (by simp [hinv_1])
      intro j hj1 hj2
      rw [← List.getD_eq_getElem _ _ hj1, hinv_3 j (by wr_omega)]
      simp [List.getElem_map, List.getElem_range]
    rw [hcurD_eq]
    sep_step -- ok := 1
    sep_step -- c := 0
    sep_while (fun st : ℕ × ℕ =>
        ⟨[g, a, code, digitsPtr, hasTopPtr, base, 0, code / base ^ a, a, 0, st.2, st.1],
          st.1 ≤ g ∧ (st.2 = 1 ↔ ∀ c < st.1, curHT.getD c 0 ≠ 0) ∧ (st.2 = 0 ∨ st.2 = 1),
          45 * (g - st.1) + 15,
          [Assn.list digitsPtr ((List.range a).map dig), Assn.list hasTopPtr curHT]⟩)
      (fun st => g - st.1) from (0, 1) with ⟨c, ok⟩
    · have hc : c < g := hcond_1
      have hget : curHT[c]'(by wr_omega) = curHT.getD c 0 := (List.getD_eq_getElem curHT 0 (by wr_omega)).symm
      sep_step -- if mem[hasTopPtr + c] == 0
      · sep_step -- ok := 0
        sep_step -- c := c + 1
        refine ⟨fun h => absurd h (by wr_omega), fun hall => absurd (by rw [← hget]; exact hcond_2) (hall c (by wr_omega))⟩
      · sep_step -- nop
        sep_step -- c := c + 1
        rw [hinv_5_1]
        constructor
        · intro hall c' hc'
          by_cases heq : c' = c
          · subst heq; rwa [← hget]
          · exact hall c' (by wr_omega)
        · intro hall c' hc'; exact hall c' (by wr_omega)
    · rcases (show g = c by wr_omega) with rfl
      sep_apply Assn.list_le_block (a := hasTopPtr) hinv_2
      have hok_eq : ok = (if topRowNamed g (gridRowOfCode g a code) = true then 1 else 0) := by
        by_cases htop : topRowNamed g (gridRowOfCode g a code) = true
        · rw [ite_eq_left htop]
          have hall := (topRowNamed_iff_exists_digit g a code).mp htop
          exact hinv_5_1.mpr fun c' hc' => (hinv_4 c' hc').mpr (hall c' hc')
        · rw [ite_eq_right htop]
          have hnot : ¬ ∀ c' < g, ∃ j < a, dig j = c' := fun hall =>
            htop ((topRowNamed_iff_exists_digit g a code).mpr hall)
          rcases hinv_5_2 with rfl | rfl
          · rfl
          · exfalso; exact hnot fun c' hc' => (hinv_4 c' hc').mp (hinv_5_1.mp rfl c' hc')
      sep_run

/-! ## 3. `emitOneGridRow`: write `(gridRowOfCode g a code).encode` at `outCur` -/

/-- Emit `(gridRowOfCode g a code).encode` at `outCur`, copying `(grid g g).encode` from `gridPtr`
and scanning `digitsPtr[0..a-1]` for each vertex `u = 0..g*g-1`. Returns `outCur + row.encode.length`. -/
wram_def emitOneGridRow (copyP : ℕ) (g, a, gridPtr, gridLen, digitsPtr, outCur) {
  tmp := copyP(gridPtr, outCur, gridLen)
  g2 := g * g
  mem[outCur + gridLen] := g2
  cur := outCur + gridLen + 1
  u := 0
  while u < g2 {
    cntPtr := cur
    cur := cur + 1
    cnt := 0
    i := 0
    while i < a {
      if mem[digitsPtr + i] == u {
        mem[cur] := i
        cur := cur + 1
        cnt := cnt + 1
      }
      i := i + 1
    }
    mem[cntPtr] := cnt
    u := u + 1
    cntPtr := 0
    cnt := 0
    i := 0
  }
  return cur
}

/-- Specification of `emitOneGridRow`. -/
def emitOneGridRowSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (g, a, code, cap) args => ⨆ (gridPtr : ℕ) (digitsPtr : ℕ) (outCur : ℕ),
    let R := gridRowOfCode g a code
    let digits : List ℕ := (List.range a).map fun i => (code / (g * g + 1) ^ i) % (g * g + 1)
    ⌜args = [g, a, gridPtr, (grid g g).encode.length, digitsPtr, outCur] ∧
      1 ≤ g ∧ R.encode.length ≤ cap ∧
      gridPtr + (grid g g).encode.length < 2 ^ w ∧
      digitsPtr + a < 2 ^ w ∧ outCur + cap < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list gridPtr (grid g g).encode *
    Assn.list digitsPtr digits *
    Assn.block outCur cap
  post := fun (g, a, code, cap) args outEnd => ⨆ (gridPtr : ℕ) (digitsPtr : ℕ) (outCur : ℕ),
    let R := gridRowOfCode g a code
    let digits : List ℕ := (List.range a).map fun i => (code / (g * g + 1) ^ i) % (g * g + 1)
    ⌜args = [g, a, gridPtr, (grid g g).encode.length, digitsPtr, outCur] ∧
      outEnd = outCur + R.encode.length⌝ *
    Assn.list gridPtr (grid g g).encode *
    Assn.list digitsPtr digits *
    Assn.list outCur R.encode *
    Assn.block outEnd (cap - R.encode.length)

set_option maxHeartbeats 1200000 in
theorem emitOneGridRow_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (emitOneGridRow copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((emitOneGridRowSpec w).withCost fun (g, a, _, _) _ =>
      80 * (g * g * a) + 120 * (g * g) + 100) := by
  sep_enter ⟨g, a, code, cap⟩ with hg hcap hgpFit hdpFit houtFit hw4
  wr_set g2 := g * g
  wr_set R := gridRowOfCode g a code
  wr_set gl := (grid g g).encode.length
  let dig (k : ℕ) : ℕ := (code / (g2 + 1) ^ k) % (g2 + 1)
  wr_set digits := (List.range a).map dig
  have hdig_len : digits.length = a := by simp [digits]
  let lbl (u : ℕ) : List ℕ := (List.range a).filter fun i => dig i == u
  let lblsPref (u : ℕ) : List ℕ := ((List.range u).map lbl).flatMap encList
  have hR_enc : R.encode = (grid g g).encode ++ (g2 :: lblsPref g2) := by
    simp [R, gridRowOfCode, ConcreteRow.encode, encLists, lblsPref, lbl, dig, g2]
  have hR_len : R.encode.length = gl + 1 + (lblsPref g2).length := by
    rw [hR_enc]; simp [gl]; wr_omega
  have hgl_le : gl ≤ 2 + 4 * g2 := by
    have h1 := grid_encode_length_le g
    have h2 : 4 * g * g = 4 * g2 := by dsimp [g2]; ring
    wr_omega
  have hg2_le_lbls : g2 ≤ (lblsPref g2).length := by
    have haux : ∀ n : ℕ, n ≤ (lblsPref n).length := fun n => by
      induction n with
      | zero => simp [lblsPref]
      | succ k ih =>
        have : lblsPref (k + 1) = lblsPref k ++ encList (lbl k) := by
          simp [lblsPref, List.range_succ, List.flatMap_append]
        rw [this, List.length_append]; simp [encList]; wr_omega
    exact haux g2
  have hg2_lt : g * g < 2 ^ w := by change g2 < 2 ^ w; wr_omega
  sep_apply (show Assn.block outCur cap =
      Assn.block outCur gl * Assn.block (outCur + gl) 1 * Assn.block (outCur + gl + 1) (cap - (gl + 1)) by
    rw [← Assn.block_add, show outCur + gl + 1 = outCur + (gl + 1) by wr_omega, ← Assn.block_add]; congr 1; wr_omega)
  sep_apply sa_list_of_block outCur gl
  sep_apply sa_block_one (outCur + gl)
  sep_step from ((grid g g).encode, l) -- copyP
  sep_step -- g2 := g * g
  sep_step -- mem[outCur + gl] := g2
  sep_step -- cur := outCur + gl + 1
  subst hcur
  sep_step -- u := 0
  have hlbl0 : lblsPref 0 = [] := rfl
  have hcost_init : (70 * a + 50) * g2 + 17 * gl + 62 ≤ 80 * (g2 * a) + 120 * g2 + 100 := by
    have h1 : (70 * a + 50) * g2 = 70 * (g2 * a) + 50 * g2 := by ring
    wr_omega
  sep_while (fun u : ℕ =>
      ⟨[g, a, gridPtr, gl, digitsPtr, outCur, 0, g2, outCur + gl + 1 + (lblsPref u).length, u, 0, 0, 0],
        u ≤ g2 ∧ (lblsPref u).length ≤ (lblsPref g2).length,
        (70 * a + 50) * (g2 - u) + 25,
        [Assn.list gridPtr (grid g g).encode, Assn.list digitsPtr digits,
         Assn.list outCur (grid g g).encode, (outCur + gl ↦ g2),
         Assn.list (outCur + gl + 1) (lblsPref u),
         Assn.block (outCur + gl + 1 + (lblsPref u).length) (cap - (gl + 1 + (lblsPref u).length))]⟩)
    (fun u => g2 - u) from 0 with u
  · have hu : u < g2 := hcond
    have hlbl_u_sub : (lblsPref u).length + (encList (lbl u)).length ≤ (lblsPref g2).length := by
      have h1 : lblsPref (u + 1) = lblsPref u ++ encList (lbl u) := by
        simp [lblsPref, List.range_succ, List.flatMap_append]
      have h2 : (lblsPref (u + 1)).length ≤ (lblsPref g2).length := by
        have hcat : List.range g2 = List.range (u + 1) ++ (List.range g2).drop (u + 1) := by
          have : (List.range g2).take (u + 1) = List.range (u + 1) := by
            rw [List.take_range]; simp [Nat.min_eq_left (by wr_omega : u + 1 ≤ g2)]
          rw [← this, List.take_append_drop]
        have h3 : lblsPref g2 = lblsPref (u + 1) ++ (((List.range g2).drop (u + 1)).map lbl).flatMap encList := by
          unfold lblsPref; conv_lhs => rw [hcat, List.map_append, List.flatMap_append]
        rw [h3, List.length_append]; wr_omega
      rw [h1, List.length_append] at h2; wr_omega
    have henc_u_len : (encList (lbl u)).length = 1 + (lbl u).length := by simp [encList]; wr_omega
    rw [show cap - (gl + 1 + (lblsPref u).length) = 1 + (cap - (gl + 1 + (lblsPref u).length + 1)) by wr_omega]
    sep_apply sa_block_split (outCur + gl + 1 + (lblsPref u).length) 1 _
    sep_step -- cntPtr := cur
    subst hcntPtr
    sep_step -- cur := cur + 1
    subst hcur
    sep_step -- cnt := 0
    sep_step -- i := 0
    let subLbl (i : ℕ) : List ℕ := (List.range i).filter fun k => dig k == u
    sep_while (fun i : ℕ =>
        ⟨[g, a, gridPtr, gl, digitsPtr, outCur, 0, g2,
          outCur + gl + 1 + (lblsPref u).length + 1 + (subLbl i).length, u,
          outCur + gl + 1 + (lblsPref u).length, (subLbl i).length, i],
          i ≤ a ∧ (subLbl i).length ≤ (lbl u).length,
          60 * (a - i) + (70 * a + 50) * (g2 - (u + 1)) + 48,
          [Assn.list gridPtr (grid g g).encode, Assn.list digitsPtr digits,
           Assn.list outCur (grid g g).encode, (outCur + gl ↦ g2),
           Assn.list (outCur + gl + 1) (lblsPref u),
           Assn.block (outCur + gl + 1 + (lblsPref u).length) 1,
           Assn.list (outCur + gl + 1 + (lblsPref u).length + 1) (subLbl i),
           Assn.block (outCur + gl + 1 + (lblsPref u).length + 1 + (subLbl i).length)
             (cap - (gl + 1 + (lblsPref u).length + 1 + (subLbl i).length))]⟩)
      (fun i => a - i) from 0 with i
    · have hi : i < a := hcond_1
      have hget_d : digits[i]'(by simp [digits, hi]) = dig i := by simp [digits]
      have hsub_le_next : (subLbl (i + 1)).length ≤ (lbl u).length := by
        have hcat : List.range a = List.range (i + 1) ++ (List.range a).drop (i + 1) := by
          have : (List.range a).take (i + 1) = List.range (i + 1) := by
            rw [List.take_range]; simp [Nat.min_eq_left (by wr_omega : i + 1 ≤ a)]
          rw [← this, List.take_append_drop]
        have : lbl u = subLbl (i + 1) ++ ((List.range a).drop (i + 1)).filter (fun k => dig k == u) := by
          unfold lbl subLbl; conv_lhs => rw [hcat, List.filter_append]
        rw [this, List.length_append]; wr_omega
      sep_step -- if mem[digitsPtr + i] == u
      · have hdig_eq : dig i = u := by rwa [hget_d] at hcond_2
        have hsub_succ : subLbl (i + 1) = subLbl i ++ [i] := by
          simp [subLbl, List.range_succ, List.filter_append, hdig_eq]
        have hsub_len_s : (subLbl (i + 1)).length = (subLbl i).length + 1 := by
          rw [hsub_succ, List.length_append]; simp
        rw [show cap - (gl + 1 + (lblsPref u).length + 1 + (subLbl i).length) =
            1 + (cap - (gl + 1 + (lblsPref u).length + 1 + (subLbl (i + 1)).length)) by wr_omega]
        sep_apply sa_block_split (outCur + gl + 1 + (lblsPref u).length + 1 + (subLbl i).length) 1 _
        sep_apply sa_block_one (outCur + gl + 1 + (lblsPref u).length + 1 + (subLbl i).length)
        sep_step -- SE.seq_assoc
        sep_step -- mem[cur] := i
        sep_step -- SE.seq_assoc
        sep_step -- cur := cur + 1
        subst hcur
        sep_step -- cnt := cnt + 1
        subst hcnt
        have hjoin_s :
            Assn.list (outCur + gl + 1 + (lblsPref u).length + 1) (subLbl i) *
            (outCur + gl + 1 + (lblsPref u).length + 1 + (subLbl i).length ↦ i) =
            Assn.list (outCur + gl + 1 + (lblsPref u).length + 1) (subLbl (i + 1)) := by
          rw [hsub_succ, Assn.list_append, Assn.list_singleton]
        sep_apply hjoin_s
        rw [show outCur + gl + 1 + (lblsPref u).length + 1 + (subLbl i).length + 1 =
            outCur + gl + 1 + (lblsPref u).length + 1 + (subLbl (i + 1)).length by wr_omega, ← hsub_len_s]
        sep_step -- i := i + 1
      · have hdig_ne : dig i ≠ u := by rwa [hget_d] at hcond_2
        have hsub_succ : subLbl (i + 1) = subLbl i := by
          simp [subLbl, List.range_succ, List.filter_append, beq_eq_false_iff_ne.mpr hdig_ne]
        rw [← hsub_succ]
        sep_step -- nop
        sep_step -- i := i + 1
    · rcases (show a = i by wr_omega) with rfl
      have hsub_full : subLbl a = lbl u := rfl
      rw [hsub_full]
      sep_apply sa_block_one (outCur + gl + 1 + (lblsPref u).length)
      sep_step -- mem[cntPtr] := (lbl u).length
      have hpref_succ : lblsPref (u + 1) = lblsPref u ++ encList (lbl u) := by
        simp [lblsPref, List.range_succ, List.flatMap_append]
      have hpref_len_s : (lblsPref (u + 1)).length = (lblsPref u).length + 1 + (lbl u).length := by
        rw [hpref_succ, List.length_append, henc_u_len]; wr_omega
      have hjoin_u :
          Assn.list (outCur + gl + 1) (lblsPref u) *
          (outCur + gl + 1 + (lblsPref u).length ↦ (lbl u).length) *
          Assn.list (outCur + gl + 1 + (lblsPref u).length + 1) (lbl u) =
          Assn.list (outCur + gl + 1) (lblsPref (u + 1)) := by
        rw [hpref_succ, Assn.list_append, encList, Assn.list_cons, mul_assoc]
      sep_apply hjoin_u
      rw [show outCur + gl + 1 + (lblsPref u).length + 1 + (lbl u).length =
          outCur + gl + 1 + (lblsPref (u + 1)).length by wr_omega,
        show gl + 1 + (lblsPref u).length + 1 + (lbl u).length =
          gl + 1 + (lblsPref (u + 1)).length by wr_omega]
      sep_step -- u := u + 1
      sep_step; sep_step; sep_step -- cntPtr, cnt, i := 0
    · simp only [subLbl, List.range_zero, List.filter_nil, List.length_nil,
        Assn.list_nil, one_mul, Nat.add_zero]
      sep_entail
    · simp [subLbl]
  · have hu : u = g2 := by wr_omega
    subst hu
    have hjoin_R :
        Assn.list outCur (grid g g).encode * (outCur + gl ↦ g2) *
        Assn.list (outCur + gl + 1) (lblsPref g2) = Assn.list outCur R.encode := by
      rw [hR_enc, Assn.list_append, Assn.list_cons, mul_assoc]
    sep_apply hjoin_R
    rw [show outCur + gl + 1 + (lblsPref g2).length = outCur + R.encode.length by wr_omega,
      show gl + 1 + (lblsPref g2).length = R.encode.length by wr_omega]
    sep_run
  · simp only [lblsPref, List.range_zero, List.map_nil, List.flatMap_nil, List.length_nil,
      Assn.list_nil, one_mul, Nat.add_zero]
    sep_entail
  · simp [lblsPref]

/-! ## 4. Top-level `genTopRowAllowed`: emit `encodeConcreteRows (topRowGridAllowed g a)` -/

/-- Generate `encodeConcreteRows (topRowGridAllowed g a)` at `outPtr`, returning its encoded length
and leaving scratch memory `[h, h + topRowAllowedSpace g a)` as a single `Assn.block`. -/
wram_def genTopRowAllowed (powP emitGridP checkCodeP emitRowP : ℕ) (g, a, outPtr, h) {
  g2 := g * g
  base := g2 + 1
  tot := powP(1, base, a)
  gridBuf := h
  digitsBuf := gridBuf + 2 + 4 * g2
  hasTopBuf := digitsBuf + a
  gridLen := emitGridP(g, gridBuf)
  cur := outPtr + 1
  cnt := 0
  code := 0
  while code < tot {
    ok := checkCodeP(g, a, code, digitsBuf, hasTopBuf)
    if 0 < ok {
      cur := emitRowP(g, a, gridBuf, gridLen, digitsBuf, cur)
      cnt := cnt + 1
    }
    code := code + 1
    ok := 0
  }
  mem[outPtr] := cnt
  return cur - outPtr
}

/-- Specification of `genTopRowAllowed`. -/
def genTopRowAllowedSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (g, a, r) args => ⨆ (outPtr : ℕ) (h : ℕ),
    let cap := topRowAllowedCap g a
    let sp := topRowAllowedSpace g a
    ⌜args = [g, a, outPtr, h] ∧ 1 ≤ g ∧
      (g * g + 1) ^ a < 2 ^ w ∧ g * g + 1 < 2 ^ w ∧ a < 2 ^ w ∧
      outPtr + cap < 2 ^ w ∧ h + sp + r < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.block outPtr cap * Assn.tank h (sp + r)
  post := fun (g, a, r) args outLen => ⨆ (outPtr : ℕ) (h : ℕ),
    let rows := encodeConcreteRows (topRowGridAllowed g a)
    let cap := topRowAllowedCap g a
    let sp := topRowAllowedSpace g a
    ⌜args = [g, a, outPtr, h] ∧ outLen = rows.length ∧ rows.length ≤ cap⌝ *
    Assn.list outPtr rows *
    Assn.block (outPtr + outLen) (cap - outLen) *
    Assn.block h sp * Assn.tank (h + sp) r

set_option maxHeartbeats 1600000 in
theorem genTopRowAllowed_meets {w : ℕ} {p : Program} {f powP emitGridP checkCodeP emitRowP : ℕ}
    (hp : p.procs[f]? = some (genTopRowAllowed powP emitGridP checkCodeP emitRowP))
    (hpow : Meets w p powP ((splitMulPowSpec w).withCost fun x _ => 40 * x.2.2 + 20))
    (hgrid : Meets w p emitGridP ((emitGridGraphSpec w).withCost fun g _ => 180 * (g * g) + 120))
    (hchk : Meets w p checkCodeP ((checkCodeTopRowSpec w).withCost fun (g, a, _) _ => 80 * a + 65 * g + 90))
    (hemit : Meets w p emitRowP ((emitOneGridRowSpec w).withCost fun (g, a, _, _) _ =>
      80 * (g * g * a) + 120 * (g * g) + 100)) :
    Meets w p f ((genTopRowAllowedSpec w).withCost fun (g, a, _) _ =>
      (g * g + 1) ^ a * (90 * (g * g * a) + 210 * (g * g) + 90 * a + 300) +
      200 * (g * g) + 60 * a + 300) := by
  sep_enter ⟨g, a, r⟩ with hg htotFit hbaseFit haFit houtFit hspFit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set g2 := g * g
  wr_set base := g2 + 1
  wr_set tot := base ^ a
  wr_set cap := topRowAllowedCap g a
  wr_set sp := topRowAllowedSpace g a
  have hcap_ge : (encodeConcreteRows (topRowGridAllowed g a)).length ≤ cap :=
    encodeConcreteRows_topRowGridAllowed_le g a
  have hcap_pos : 1 ≤ cap := by unfold cap topRowAllowedCap; wr_omega
  sep_apply Assn.tank_take h sp r
  sep_apply Assn.list_le_block (a := h) (List.length_replicate (n := sp) (a := 0))
  have h4g2 : 4 * g * g = 4 * g2 := by dsimp [g2]; ring
  have hsp_sum : sp = (2 + 4 * g2) + (a + g) := by unfold sp topRowAllowedSpace; wr_omega
  rw [hsp_sum]
  sep_apply sa_block_split h (2 + 4 * g2) (a + g)
  sep_apply sa_block_split (h + (2 + 4 * g2)) a g
  rw [show cap = 1 + (cap - 1) by wr_omega]
  sep_apply sa_block_split outPtr 1 (cap - 1)
  sep_step -- g2 := g * g
  sep_step -- base := g2 + 1
  subst hbase_1
  sep_step from (1, base, a) with htot_eq
  rw [Nat.one_mul] at htot_eq; subst htot_eq
  sep_step -- gridBuf := h
  sep_step -- digitsBuf := gridBuf + 2 + 4 * g2
  subst hdigitsBuf
  sep_step -- hasTopBuf := digitsBuf + a
  subst hhasTopBuf
  have hd_a : h + 2 + 4 * (g * g) = h + (2 + 4 * g2) := by dsimp [g2]; wr_omega
  rw [hd_a]
  sep_step from g with hgl_le hgl_eq -- emitGridP
  subst hgl_eq
  rw [h4g2] at hgl_le ⊢
  sep_step -- cur := outPtr + 1
  sep_step -- cnt := 0
  sep_step -- code := 0
  let prefRows (k : ℕ) : List ConcreteRow :=
    ((List.range k).map (gridRowOfCode g a)).filter (topRowNamed g)
  let prefEnc (k : ℕ) : List ℕ := (prefRows k).flatMap ConcreteRow.encode
  have hfull_rows : prefRows tot = topRowGridAllowed g a := rfl
  have hpref_le_tot : ∀ k ≤ tot, (prefEnc k).length ≤ cap - 1 := fun k hk => by
    have hcat : List.range tot = List.range k ++ (List.range tot).drop k := by
      have : (List.range tot).take k = List.range k := by
        rw [List.take_range]; simp [Nat.min_eq_left hk]
      rw [← this, List.take_append_drop]
    have h1 : topRowGridAllowed g a = prefRows k ++
        (((List.range tot).drop k).map (gridRowOfCode g a)).filter (topRowNamed g) := by
      unfold topRowGridAllowed prefRows; conv_lhs => rw [hcat, List.map_append, List.filter_append]
    have h2 : (encodeConcreteRows (topRowGridAllowed g a)).length =
        1 + (prefEnc k).length +
        (((((List.range tot).drop k).map (gridRowOfCode g a)).filter (topRowNamed g)).flatMap ConcreteRow.encode).length := by
      unfold encodeConcreteRows prefEnc; rw [h1, List.length_cons, List.flatMap_append, List.length_append]; wr_omega
    wr_omega
  wr_set stepC := 90 * (g2 * a) + 210 * g2 + 90 * a + 300
  rw [← hsp_sum]
  sep_while (fun k : ℕ =>
      ⟨[g, a, outPtr, h, g2, base, tot, h, h + (2 + 4 * g2), h + (2 + 4 * g2) + a,
        (grid g g).encode.length, outPtr + 1 + (prefEnc k).length, (prefRows k).length, k, 0],
        k ≤ tot,
        (tot - k) * stepC + 20,
        [Assn.block outPtr 1,
         Assn.list (outPtr + 1) (prefEnc k),
         Assn.block (outPtr + 1 + (prefEnc k).length) (cap - 1 - (prefEnc k).length),
         Assn.list h (grid g g).encode,
         Assn.block (h + (grid g g).encode.length) (2 + 4 * g2 - (grid g g).encode.length),
         Assn.block (h + (2 + 4 * g2)) a,
         Assn.block (h + (2 + 4 * g2) + a) g,
         Assn.tank (h + sp) r]⟩)
    (fun k => tot - k) from 0 with k
  · have hk : k < tot := hcond
    have hk_le : (prefEnc k).length ≤ cap - 1 := hpref_le_tot k (by wr_omega)
    have hk1_le : (prefEnc (k + 1)).length ≤ cap - 1 := hpref_le_tot (k + 1) (by wr_omega)
    sep_step from (g, a, k) with hok_eq -- checkCodeP
    subst hok_eq
    sep_step -- if 0 < ok
    · have hnamed : topRowNamed g (gridRowOfCode g a k) = true := by
        by_contra hnt; rw [ite_eq_right hnt] at hcond_1; wr_omega
      have hrows_s : prefRows (k + 1) = prefRows k ++ [gridRowOfCode g a k] := by
        simp [prefRows, List.range_succ, List.filter_append, hnamed]
      have henc_s : prefEnc (k + 1) = prefEnc k ++ (gridRowOfCode g a k).encode := by
        simp [prefEnc, hrows_s]
      have hlen_s : (prefEnc (k + 1)).length = (prefEnc k).length + (gridRowOfCode g a k).encode.length := by
        rw [henc_s, List.length_append]
      have hcnt_s : (prefRows (k + 1)).length = (prefRows k).length + 1 := by
        rw [hrows_s, List.length_append]; simp
      have hcnt_le_k : (prefRows k).length ≤ k :=
        (List.length_filter_le _ _).trans (by simp)
      sep_step -- SE.seq_assoc
      sep_step from (g, a, k, cap - 1 - (prefEnc k).length) with hend_eq -- emitRowP
      subst hend_eq
      sep_step -- cnt := cnt + 1
      subst hcnt
      have hjoin_e :
          Assn.list (outPtr + 1) (prefEnc k) *
          Assn.list (outPtr + 1 + (prefEnc k).length) (gridRowOfCode g a k).encode =
          Assn.list (outPtr + 1) (prefEnc (k + 1)) := by
        rw [henc_s, Assn.list_append]
      sep_apply hjoin_e
      sep_apply Assn.list_le_block (a := h + (2 + 4 * g2)) (by simp : ((List.range a).map fun i => (k / base ^ i) % base).length = a)
      rw [show outPtr + 1 + (prefEnc k).length + (gridRowOfCode g a k).encode.length =
          outPtr + 1 + (prefEnc (k + 1)).length by wr_omega,
        show cap - 1 - (prefEnc k).length - (gridRowOfCode g a k).encode.length =
          cap - 1 - (prefEnc (k + 1)).length by wr_omega, ← hcnt_s]
      sep_step -- code := code + 1
      sep_step -- ok := 0
      have hstep_c : ((tot - k : ℤ) * (stepC : ℤ)) = ((tot - (k + 1) : ℤ) * (stepC : ℤ)) + (stepC : ℤ) := by ring
      have hg_le : (g : ℤ) ≤ (g2 : ℤ) := Int.ofNat_le.mpr (Nat.le_mul_self g)
      have hga_nn : (0 : ℤ) ≤ (g2 : ℤ) * (a : ℤ) := by positivity
      dsimp [stepC, g2] at hstep_c hg_le hga_nn ⊢; wr_linarith
    · have hnot : topRowNamed g (gridRowOfCode g a k) ≠ true := by
        intro ht; rw [ite_eq_left ht] at hcond_1; wr_omega
      have hfalse : topRowNamed g (gridRowOfCode g a k) = false := by
        cases h : topRowNamed g (gridRowOfCode g a k) <;> simp_all
      have hrows_s : prefRows (k + 1) = prefRows k := by
        simp [prefRows, List.range_succ, List.filter_append, hfalse]
      have henc_s : prefEnc (k + 1) = prefEnc k := by simp [prefEnc, hrows_s]
      sep_apply Assn.list_le_block (a := h + (2 + 4 * g2)) (by simp : ((List.range a).map fun i => (k / base ^ i) % base).length = a)
      rw [← hrows_s, ← henc_s]
      sep_step -- nop
      sep_step -- code := code + 1
      sep_step -- ok := 0
      have hstep_c : ((tot - k : ℤ) * (stepC : ℤ)) = ((tot - (k + 1) : ℤ) * (stepC : ℤ)) + (stepC : ℤ) := by ring
      have hg_le : (g : ℤ) ≤ (g2 : ℤ) := Int.ofNat_le.mpr (Nat.le_mul_self g)
      have hga_nn : (0 : ℤ) ≤ (g2 : ℤ) * (a : ℤ) := by positivity
      dsimp [stepC] at hstep_c ⊢; wr_linarith
  · have hk : k = tot := by wr_omega
    subst hk
    sep_apply sa_block_one outPtr
    sep_step -- mem[outPtr] := cnt
    have hjoin_out :
        (outPtr ↦ (prefRows tot).length) * Assn.list (outPtr + 1) (prefEnc tot) =
        Assn.list outPtr (encodeConcreteRows (topRowGridAllowed g a)) := by
      simp [encodeConcreteRows, prefEnc, hfull_rows, Assn.list_cons]
    sep_apply hjoin_out
    sep_apply Assn.list_le_block (a := h) (rfl : (grid g g).encode.length = (grid g g).encode.length)
    have hmerge_sp :
        Assn.block h (grid g g).encode.length *
        Assn.block (h + (grid g g).encode.length) (2 + 4 * g2 - (grid g g).encode.length) *
        Assn.block (h + (2 + 4 * g2)) a *
        Assn.block (h + (2 + 4 * g2) + a) g = Assn.block h sp := by
      have h1 : Assn.block h (grid g g).encode.length *
          Assn.block (h + (grid g g).encode.length) (2 + 4 * g2 - (grid g g).encode.length) =
          Assn.block h (2 + 4 * g2) := by
        rw [← Assn.block_add]; congr 1; wr_omega
      rw [h1, ← Assn.block_add, show h + (2 + 4 * g2) + a = h + (2 + 4 * g2 + a) by wr_omega, ← Assn.block_add]
      congr 1; unfold sp topRowAllowedSpace; wr_omega
    sep_apply hmerge_sp
    have hlen_out : (encodeConcreteRows (topRowGridAllowed g a)).length = 1 + (prefEnc tot).length := by
      simp [encodeConcreteRows, prefEnc, hfull_rows]; wr_omega
    rw [show outPtr + 1 + (prefEnc tot).length = outPtr + (encodeConcreteRows (topRowGridAllowed g a)).length by wr_omega,
      show cap - 1 - (prefEnc tot).length = cap - (encodeConcreteRows (topRowGridAllowed g a)).length by wr_omega]
    sep_run
  · simp only [prefEnc, prefRows, List.range_zero, List.map_nil, List.filter_nil, List.flatMap_nil,
      List.length_nil, Assn.list_nil, one_mul, Nat.add_zero, Nat.sub_zero]
    sep_entail
    push_cast; wr_linarith

end MinorDecomp
