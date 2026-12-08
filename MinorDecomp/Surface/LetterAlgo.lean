module

public import MinorDecomp.Surface.LetterCrop
public import MinorDecomp.Surface.MeshOrderMesh
public import MinorDecomp.Nest.CropAlgo
public import WordRAM.Std.Array
public import MinorDecomp.Surface.Lemma101Contracts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The test of one letter on the machine

Step 2 of the program of Lemma 10.1 (`lem:r5g-local`, Section 10) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026), tests a letter of width `r` at the cycle `c` of the current
cylinder: "On the first `2r` of these radial paths test `AA`; on the first `4r` test `ABA^RB^R`. Use
the one graph at `C_c`." The cylinder is in memory as `encodeCylinder` (`Surface/CylEncode.lean`).
This file reads the inputs of `cropTest` (`Nest/CropAlgo.lean`) out of the encoding and calls it.

* `encParts_slice`, `encodeCylinder_part`, `encodeCylinder_rayEdges`, `encodeCylinder_ends`: the
  parts of the encoding that the program copies.
* `writeEnds`: the society ends of the first `k` radial paths (`letterX`), read through the starts
  of the parts of the radial path vertices.
* `writeDel`: the mask of the society vertices to delete (`letterDelV`).
* `letterTest`: copies the graph, the mask of cycle `c - 2` and the edges of the first `4r` radial
  paths, writes the ends and the society vertices to delete, writes the pairing of the letter
  (`writeLetterPairs`, `Surface/MeshOrderMesh.lean`), and calls `cropTest`. Its spec
  `letterTestSpec` states the answer of `Surface/LetterCrop.lean`: a linkage of the letter that
  agrees with the radial paths outside cycle `c`, or none that agrees with them outside cycle
  `c - 2`.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## The parts of the encoding of a cylinder -/


/-- Word `j` is the word of `enc` at the position written at `base + j`. -/
def endsWords (enc : List ℕ) (base k : ℕ) : List ℕ :=
  List.ofFn fun j : Fin k => enc.getD (enc.getD (base + j) 0) 0


/-- The parts `i, …, j - 1` of `encParts ls`, cut out of it, one after another. -/
theorem encParts_slice (ls : List (List ℕ)) {i j : ℕ} (hij : i ≤ j) :
    ((encParts ls).drop (partStart ls i)).take (partStart ls j - partStart ls i) =
      ((ls.drop i).take (j - i)).flatten := by
  have hsplit : ls.take j = ls.take i ++ (ls.drop i).take (j - i) := by
    rw [← List.take_add]; congr 1; wr_omega
  have hB : partStart ls j - partStart ls i = ((ls.drop i).take (j - i)).flatten.length := by
    unfold partStart
    rw [hsplit, List.map_append, List.sum_append, List.length_flatten]
    wr_omega
  have hF : ls.flatten = (ls.take i).flatten ++
      (((ls.drop i).take (j - i)).flatten ++ ((ls.drop i).drop (j - i)).flatten) := by
    rw [← List.flatten_append, List.take_append_drop, ← List.flatten_append, List.take_append_drop]
  have hH : encParts ls = (ls.length :: partStarts (ls.length + 2) ls) ++ ls.flatten := rfl
  have hA : partStart ls i =
      (ls.length :: partStarts (ls.length + 2) ls).length + (ls.take i).flatten.length := by
    simp [partStart, partStarts_length, List.length_flatten]
  generalize (ls.length :: partStarts (ls.length + 2) ls) = H at hH hA
  rw [hB, hH, hA, List.drop_append, List.drop_eq_nil_of_le (as := H) (by wr_omega), List.nil_append,
    Nat.add_sub_cancel_left, hF, List.drop_left, List.take_left]


/-- Part `i` of `encParts ls`, cut out of it. -/
theorem encParts_part (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    ((encParts ls).drop (partStart ls i)).take (partStart ls (i + 1) - partStart ls i) =
      ls.getD i [] := by
  rw [encParts_slice ls (Nat.le_succ i), show i.succ - i = 1 by wr_omega,
    List.getD_eq_getElem _ _ hi]
  obtain ⟨l, hl⟩ : ∃ l, ls.drop i = ls[i] :: l := ⟨_, List.drop_eq_getElem_cons hi⟩
  rw [hl]
  simp

private theorem headD_eq_getD (l : List ℕ) : l.headD 0 = l.getD 0 0 := by
  cases l <;> rfl

section Cyl

variable {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
  (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
  {K : ℕ} (P : Fin K → Path)

/-- The radial path path-edge parts of the first `k` radial paths, cut out of the encoding, are
`letterRayEdges`. -/
theorem encodeCylinder_rayEdges {k : ℕ} (hk : k ≤ K) :
    ((encodeCylinder T hR arcChoice hN P).drop
        (partStart (cylParts T hR arcChoice hN P) (9 + 2 * s + K))).take
      (partStart (cylParts T hR arcChoice hN P) (9 + 2 * s + K + k) -
        partStart (cylParts T hR arcChoice hN P) (9 + 2 * s + K)) =
      letterRayEdges P k := by
  have hlen := cylParts_length T hR arcChoice hN P
  unfold encodeCylinder
  rw [encParts_slice _ (by wr_omega), Nat.add_sub_cancel_left, letterRayEdges]
  congr 1
  have hK : ((cylParts T hR arcChoice hN P).drop (9 + 2 * s + K)).take K =
      List.ofFn fun j => (P j).edges := by
    apply List.ext_getElem
    · simp [hlen]; wr_omega
    · intro j h1 h2
      have hj : j < K := by simpa using h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      rw [← List.getD_eq_getElem _ []]
      exact cylParts_getD_rayEdges T hR arcChoice hN P ⟨j, hj⟩
  rw [← hK, List.take_take, Nat.min_eq_left hk]

/-- Part `i` of the encoding of a cylinder. -/
theorem encodeCylinder_part {i : ℕ} (hi : i < 9 + 3 * s + 2 * K + R.cells.length) :
    ((encodeCylinder T hR arcChoice hN P).drop (partStart (cylParts T hR arcChoice hN P) i)).take
      (partStart (cylParts T hR arcChoice hN P) (i + 1) -
        partStart (cylParts T hR arcChoice hN P) i) = (cylParts T hR arcChoice hN P).getD i [] :=
  encParts_part _ (by rw [cylParts_length]; exact hi)

/-- Word `i + 1` of the encoding of a cylinder is the start of part `i`. -/
theorem encodeCylinder_start {i : ℕ} (hi : i ≤ 9 + 3 * s + 2 * K + R.cells.length) :
    (encodeCylinder T hR arcChoice hN P).getD (i + 1) 0 =
      partStart (cylParts T hR arcChoice hN P) i :=
  encParts_getD_start _ (by rw [cylParts_length]; exact hi)

/-- The start of part `i` lies inside the encoding when the part is not empty. -/
theorem encodeCylinder_start_lt {i : ℕ} (hi : i < 9 + 3 * s + 2 * K + R.cells.length)
    (hne : (cylParts T hR arcChoice hN P).getD i [] ≠ []) :
    partStart (cylParts T hR arcChoice hN P) i < (encodeCylinder T hR arcChoice hN P).length := by
  have h := partStart_add_le (cylParts T hR arcChoice hN P)
    (i := i) (by rw [cylParts_length]; exact hi)
  have : 0 < ((cylParts T hR arcChoice hN P).getD i []).length := List.length_pos_iff.mpr hne
  unfold encodeCylinder
  wr_omega

/-- Word `j` of part `i` of the encoding of a cylinder. -/
theorem encodeCylinder_word {i j : ℕ} (hi : i < 9 + 3 * s + 2 * K + R.cells.length)
    (hj : j < ((cylParts T hR arcChoice hN P).getD i []).length) :
    (encodeCylinder T hR arcChoice hN P).getD (partStart (cylParts T hR arcChoice hN P) i + j) 0 =
      ((cylParts T hR arcChoice hN P).getD i []).getD j 0 :=
  encParts_getD_part _ (by rw [cylParts_length]; exact hi) hj

/-- The words of the society ends of the first `k` radial paths, read through the starts of the
parts of the radial path vertices, are `letterX`. -/
theorem encodeCylinder_ends {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P) {k : ℕ}
    (hk : k ≤ K) :
    endsWords (encodeCylinder T hR arcChoice hN P) (10 + 2 * s) k = letterX P k := by
  apply List.ext_getElem
  · simp [endsWords, letterX]; wr_omega
  · intro j h1 h2
    have hj : j < K := by simp [endsWords] at h1; wr_omega
    have hv := cylParts_getD_rayVerts T hR arcChoice hN P ⟨j, hj⟩
    have hne : (P ⟨j, hj⟩).verts ≠ [] := (hP.isPath ⟨j, hj⟩).1
    simp only [endsWords, letterX, List.getElem_ofFn, List.getElem_take]
    rw [show 10 + 2 * s + j = (9 + 2 * s + j) + 1 by wr_omega,
      encodeCylinder_start T hR arcChoice hN P (by wr_omega),
      ← Nat.add_zero (partStart _ (9 + 2 * s + j)),
      encodeCylinder_word T hR arcChoice hN P (by wr_omega)
        (by rw [hv]; exact List.length_pos_iff.mpr hne), hv, Path.first, headD_eq_getD]

end Cyl


/-! ## The ends of the radial paths and the society vertices to delete -/

/-- For `j < k`, write the word of the encoding at the position written at `base + j`. -/
wram_def writeEnds (cyl, base, k, xPtr) {
  for j in 0 .. k {
    a := mem[cyl + base + j]
    mem[xPtr + j] := mem[cyl + a]
  }
  return 0
}

/-- `writeEnds` fills a free block of `k` words with `endsWords enc base k`. -/
def writeEndsSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (enc, base, k) args => ⨆ (cyl : ℕ) (xPtr : ℕ),
    ⌜args = [cyl, base, k, xPtr] ∧ 1 < 2 ^ w ∧ cyl + enc.length < 2 ^ w ∧
      xPtr + k < 2 ^ w ∧
      ∀ j < k, base + j < enc.length ∧ enc.getD (base + j) 0 < enc.length⌝ *
    Assn.list cyl enc * Assn.free xPtr k
  post := fun (enc, base, k) args v => ⨆ (cyl : ℕ) (xPtr : ℕ),
    ⌜args = [cyl, base, k, xPtr] ∧ v = 0⌝ *
    Assn.list cyl enc * Assn.list xPtr (endsWords enc base k)

/-- `writeEnds` meets `writeEndsSpec` in time `25k + 12`. -/
theorem writeEnds_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeEnds) :
    Meets w p f ((writeEndsSpec w).withCost fun x _ => 25 * x.2.2 + 12) := by
  sep_enter ⟨enc, base, k⟩ with hw hcyl hx hidx
  sep_apply (show Assn.free xPtr k = Assn.list xPtr
      ((endsWords enc base k).take 0 ++ (List.replicate k 0).drop 0) by simp [Assn.free])
  sep_for (fun j (st : ℕ) => ⟨[cyl, base, k, xPtr, j, st], j ≤ k, 16 * (k - j) + 2,
    [Assn.list cyl enc,
      Assn.list xPtr ((endsWords enc base k).take j ++ (List.replicate k 0).drop j)]⟩) with a0
  · obtain ⟨h1, h2⟩ := hidx j hhi
    sep_step
    have ha' : a < enc.length := by rw [ha, ← List.getD_eq_getElem]; exact h2
    have hl : ((endsWords enc base k).take j ++ (List.replicate k 0).drop j).length = k := by
      simp [endsWords]; wr_omega
    sep_step
    refine set_take_append_drop (by simp [endsWords]; wr_omega) (by simp [endsWords]) ?_
    simp only [endsWords, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ h1, ← ha, List.getD_eq_getElem _ _ ha']
  · sep_run
    rw [List.take_of_length_le (by simp [endsWords]), List.drop_of_length_le (by simp),
      List.append_nil]


/-- One word per vertex `v < n`: `1` if `v` is in `sites` and not in `X`, and `0` if not. -/
def delWords (n : ℕ) (sites X : List ℕ) : List ℕ :=
  List.ofFn fun v : Fin n => if v.1 ∈ sites ∧ v.1 ∉ X then 1 else 0

private theorem ofFn_set_eq {n : ℕ} (f g : Fin n → ℕ) (a x : ℕ)
    (h : ∀ v : Fin n, g v = if v.1 = a then x else f v) : (List.ofFn f).set a x = List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_set, List.getElem_ofFn, h]
    split_ifs <;> first | rfl | wr_omega

/-- Mark the society vertices with `1`, then mark the ends with `0`, in a free block of one word per
vertex. -/
wram_def writeDel (cyl, sSt, sLen, xPtr, k, delPtr) {
  for i in 0 .. sLen {
    v := mem[cyl + sSt + i]
    mem[delPtr + v] := 1
  }
  for j in 0 .. k {
    u := mem[xPtr + j]
    mem[delPtr + u] := 0
  }
  return 0
}

/-- `writeDel` fills a free block of `n` words with `delWords n sites X`. The society vertices are
read from the encoding, from position `sSt` on. -/
def writeDelSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (enc, sSt, sites, X, n) args => ⨆ (cyl : ℕ) (xPtr : ℕ) (delPtr : ℕ),
    ⌜args = [cyl, sSt, sites.length, xPtr, X.length, delPtr] ∧ 1 < 2 ^ w ∧
      cyl + enc.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧ delPtr + n < 2 ^ w ∧
      (∀ i < sites.length, sSt + i < enc.length ∧ enc.getD (sSt + i) 0 = sites.getD i 0) ∧
      (∀ v ∈ sites, v < n) ∧ (∀ v ∈ X, v < n)⌝ *
    Assn.list cyl enc * Assn.list xPtr X * Assn.free delPtr n
  post := fun (enc, sSt, sites, X, n) args v => ⨆ (cyl : ℕ) (xPtr : ℕ) (delPtr : ℕ),
    ⌜args = [cyl, sSt, sites.length, xPtr, X.length, delPtr] ∧ v = 0⌝ *
    Assn.list cyl enc * Assn.list xPtr X * Assn.list delPtr (delWords n sites X)

/-- `writeDel` meets `writeDelSpec` in time `25 (|sites| + |X|) + 30`. -/
theorem writeDel_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeDel) :
    Meets w p f ((writeDelSpec w).withCost fun x _ =>
      25 * x.2.2.1.length + 25 * x.2.2.2.1.length + 30) := by
  sep_enter ⟨enc, sSt, sites, X, n⟩ with hw hcyl hx hdel hsites hsn hxn
  sep_apply (show Assn.free delPtr n = Assn.list delPtr
      (List.ofFn fun v : Fin n => if v.1 ∈ sites.take 0 then 1 else 0) by
    simp [Assn.free, List.ofFn_const])
  sep_for (fun i (st : ℕ) => ⟨[cyl, sSt, sites.length, xPtr, X.length, delPtr, i, st, 0, 0],
    i ≤ sites.length, 16 * (sites.length - i) + 25 * X.length + 12,
    [Assn.list cyl enc, Assn.list xPtr X,
      Assn.list delPtr (List.ofFn fun v : Fin n => if v.1 ∈ sites.take i then 1 else 0)]⟩) with a0
  · obtain ⟨h1, h2⟩ := hsites i hhi
    sep_step
    have hv' : v < n := by
      rw [hv, ← List.getD_eq_getElem enc 0 h1, h2, List.getD_eq_getElem _ _ hhi]
      exact hsn _ (List.getElem_mem _)
    have hl : (List.ofFn fun v : Fin n => if v.1 ∈ sites.take i then 1 else 0).length = n :=
      List.length_ofFn
    have hvi : sites[i] = v := by
      rw [hv, ← List.getD_eq_getElem enc 0 h1, h2, List.getD_eq_getElem _ _ hhi]
    sep_step
    refine ofFn_set_eq _ _ _ _ fun x => ?_
    rw [List.take_add_one, List.getElem?_eq_getElem hhi, hvi]
    simp only [Option.toList_some, List.mem_append, List.mem_singleton]
    by_cases h : x.1 = v <;> simp [h]
  · sep_apply (show Assn.list delPtr
        (List.ofFn fun v : Fin n => if v.1 ∈ sites.take sites.length then 1 else 0) =
        Assn.list delPtr
        (List.ofFn fun v : Fin n => if v.1 ∈ sites ∧ v.1 ∉ X.take 0 then 1 else 0) by
      simp)
    sep_for (fun j (st : ℕ) => ⟨[cyl, sSt, sites.length, xPtr, X.length, delPtr, sites.length,
      a0, j, st], j ≤ X.length, 16 * (X.length - j) + 2,
      [Assn.list cyl enc, Assn.list xPtr X,
        Assn.list delPtr
          (List.ofFn fun v : Fin n => if v.1 ∈ sites ∧ v.1 ∉ X.take j then 1 else 0)]⟩) with b0
    · have hl : (List.ofFn fun v : Fin n =>
          if v.1 ∈ sites ∧ v.1 ∉ X.take j then 1 else 0).length = n := List.length_ofFn
      have hu' : X[j] < n := hxn _ (List.getElem_mem _)
      sep_step
      sep_step
      refine ofFn_set_eq _ _ _ _ fun x => ?_
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]
      simp only [Option.toList_some, List.mem_append, List.mem_singleton]
      by_cases h : x.1 = X[j] <;> simp [h]
    · sep_run
      simp [delWords]

/-! ## The test of one letter -/

/-- Logical index of `letterTestSpec`: the cylinder `(S, R, T, arcChoice, C, P)` with `s` cycles
and `K` radial paths, the restriction cycle `c`, the letter `ℓ` and its width `r`, and the free
memory `rem` left to the caller. -/
structure LetterIdx where
  /-- The society of the cylinder. -/
  S : Society
  /-- The rendition of the cylinder. -/
  R : Rendition
  /-- The traced map of the rendition. -/
  T : TracedMap S R
  /-- `R` is a rendition of `S`. -/
  hR : R.IsRendition S
  /-- The side chosen in each cell with two terminals. -/
  arcChoice : Fin R.cells.length → Bool
  /-- The number of cycles. -/
  s : ℕ
  /-- The cycles. -/
  C : Fin s → Cycle
  /-- The cycles form a nest. -/
  hN : T.IsNest hR C
  /-- The number of radial paths. -/
  K : ℕ
  /-- The radial paths. -/
  P : Fin K → Path
  /-- The restriction cycle. -/
  c : ℕ
  /-- The letter. -/
  ℓ : SurfaceLetter
  /-- The width of the letter. -/
  r : ℕ
  /-- The free memory left to the caller. -/
  rem : ℕ

namespace LetterIdx

/-- The parts of the cylinder. -/
noncomputable def parts (idx : LetterIdx) : List (List ℕ) :=
  cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P

/-- The words of the cylinder. -/
noncomputable def enc (idx : LetterIdx) : List ℕ :=
  encodeCylinder idx.T idx.hR idx.arcChoice idx.hN idx.P

/-- The mask of cycle `c - 2`: the part `9 + 2s + 2K + (c - 2)` of the cylinder. -/
noncomputable def mask (idx : LetterIdx) : List ℕ :=
  idx.parts.getD (9 + 2 * idx.s + 2 * idx.K + (idx.c - 2)) []

/-- The pairing of the letter. -/
def pairs (idx : LetterIdx) : List (ℕ × ℕ) :=
  surfaceWordPairs [idx.ℓ] idx.r

/-- The budget of `cropTest` on the restriction of the letter. -/
noncomputable def cropBudget (T_RM : ℕ × ℕ → ℕ → ℕ) (idx : LetterIdx) : ℕ :=
  cropTestBudget T_RM (letterX idx.P (4 * idx.r)).length [idx.pairs].length
    (encodeConcreteRows ([idx.pairs].map
      (matchingConcreteRow (letterX idx.P (4 * idx.r)).length))).length
    (idx.S.graph.size + (letterRayEdges idx.P (4 * idx.r)).length)

/-- The time and memory of `letterTest`. -/
noncomputable def cost (T_RM : ℕ × ℕ → ℕ → ℕ) (idx : LetterIdx) : ℕ :=
  90 * idx.enc.length + 30 * idx.S.graph.n + 300 * idx.r + 500 + idx.cropBudget T_RM

end LetterIdx

/-- The hypotheses of `letterTestSpec`: a valid society, a cylindrical rendition, radial paths, a
restriction cycle `c` with `2 ≤ c < s`, and at least `4r` radial paths. -/
def LetterPre (idx : LetterIdx) : Prop :=
  idx.S.IsValid ∧ idx.R.IsCylindrical ∧ 2 ≤ idx.c ∧ idx.c < idx.s ∧ 4 * idx.r ≤ idx.K ∧
    ∃ hs : 0 < idx.s, idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P

/-- `out` answers the test of the letter: either it is empty and no linkage of the letter agrees
with the radial paths outside cycle `c - 2`, or it is the words of a linkage of the letter that
agrees with the radial paths outside cycle `c`. -/
def IsLetterAnswer (idx : LetterIdx) (out : List ℕ) : Prop :=
  ∃ (h2 : 2 ≤ idx.c) (hc : idx.c < idx.s),
    (out = [] ∧ ¬ ∃ L, IsRayLinkage idx.S idx.P idx.pairs L
      (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c - 2, by wr_omega⟩)) ∨
    ∃ L, out = (Transaction.mk L).encode ∧ IsRayLinkage idx.S idx.P idx.pairs L
      (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, hc⟩)

/-- With `2 ≤ c < s`, the mask part is the mask of the inner graph of cycle `c - 2`. -/
theorem LetterIdx.mask_eq {idx : LetterIdx} (h2 : 2 ≤ idx.c) (hc : idx.c < idx.s) :
    idx.mask = idx.T.innerMask idx.arcChoice
      (idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c - 2, by wr_omega⟩)
        (idx.hN.avoids_center ⟨idx.c - 2, by wr_omega⟩)) :=
  cylParts_getD_mask idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨idx.c - 2, by wr_omega⟩

/-- The answer of `cropTest` on the restriction of the letter answers the test of the letter
(`letterCrop_hit`, `letterCrop_miss`). -/
theorem isLetterAnswer_of_crop {idx : LetterIdx} (hpre : LetterPre idx) {res : Option Transaction}
    (h : CropTestResult idx.S.graph idx.mask (letterRayEdges idx.P (4 * idx.r))
      (letterDelV idx.S (letterX idx.P (4 * idx.r))) (letterX idx.P (4 * idx.r))
      [idx.pairs] res) :
    IsLetterAnswer idx (allowedPairsWords res) := by
  obtain ⟨hS, hCyl, h2, hc, hrK, hs, hP⟩ := hpre
  refine ⟨h2, hc, ?_⟩
  rw [LetterIdx.mask_eq h2 hc] at h
  cases res with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    exact letterCrop_miss idx.T idx.hR hCyl idx.arcChoice hs idx.hN ⟨idx.c, hc⟩ h2 hP hrK
      (isPartialMatching_letter idx.ℓ idx.r) (h _ (List.mem_singleton_self _))
  | some tx =>
    right
    obtain ⟨pairs, hmem, Ps_J, hreal, htx⟩ := h
    rw [List.mem_singleton] at hmem
    subst hmem
    refine ⟨tx.paths, rfl, ?_⟩
    rw [htx]
    exact letterCrop_hit idx.T hS idx.hR hCyl idx.arcChoice hs idx.hN ⟨idx.c, hc⟩ h2 hP hrK
      (isPartialMatching_letter idx.ℓ idx.r) hreal


/-- The test of one letter at cycle `c` (Lemma 10.1, step 2). The cylinder is at
`cyl` as `encodeCylinder`. The procedure copies the graph, the mask of cycle `c - 2` and the edges
of the first `4r` radial paths, writes the ends of these radial paths and the society vertices to
delete, writes the pairing of the letter of code `code`, and calls `cropTest`. It writes
`(outPtr, outLen)` at `hp, hp + 1` and returns the end of the used memory. -/
wram_def letterTest (copyP endsP delP pairsP cropP : ℕ) (cyl, c, code, r, hp) {
  st0 := mem[cyl + 1]
  ns := mem[cyl + st0]
  nK := mem[cyl + st0 + 1]
  gSt := mem[cyl + 2]
  sSt := mem[cyl + 3]
  sEnd := mem[cyl + 4]
  gN := mem[cyl + gSt]
  gM := mem[cyl + gSt + 1]
  rb := 10 + 2 * ns + nK
  eSt := mem[cyl + rb]
  eEnd := mem[cyl + rb + 4 * r]
  mSt := mem[cyl + rb + nK + c - 2]
  gLen := sSt - gSt
  rLen := eEnd - eSt
  gPtr := hp + 2
  mPtr := gPtr + gLen
  xPtr := mPtr + gM
  rayPtr := xPtr + 4 * r
  delPtr := rayPtr + rLen
  msPtr := delPtr + gN
  t := copyP(cyl, gSt, gPtr, 0, gLen)
  t := copyP(cyl, mSt, mPtr, 0, gM)
  t := copyP(cyl, eSt, rayPtr, 0, rLen)
  t := endsP(cyl, 10 + 2 * ns, 4 * r, xPtr)
  t := delP(cyl, sSt, sEnd - sSt, xPtr, 4 * r, delPtr)
  mem[msPtr] := 1
  q := pairsP(msPtr + 2, 1 - code, 0, r)
  mem[msPtr + 1] := q / 2
  cHp := msPtr + 2 + q
  v := cropP(gPtr, mPtr, rayPtr, rLen, delPtr, xPtr, 4 * r, msPtr, cHp)
  o := mem[cHp]
  l := mem[cHp + 1]
  mem[hp] := o
  mem[hp + 1] := l
  return v
}

/-- Word-RAM specification of the test of one letter (Lemma 10.1, step 2), with time and memory
`idx.cost T_RM`, where `T_RM` is the cost of the search for disjoint paths in `cropTest`.

* **Arguments:** `[cyl, c, ℓ.code, r, hp]`: the cylinder is at `cyl`, and the free memory starts
  at `hp`.
* **Precondition:** `LetterPre`.
* **Postcondition:** the program writes `(outPtr, out.length)` at `hp, hp + 1` and `out` at
  `outPtr`, where `out` answers the test (`IsLetterAnswer`). -/
noncomputable def letterTestSpec (w : ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) : Spec LetterIdx where
  pre := fun idx args => ⨆ (cyl : ℕ) (hp : ℕ),
    ⌜args = [cyl, idx.c, idx.ℓ.code, idx.r, hp] ∧ LetterPre idx ∧
      6 * (idx.S.graph.n + idx.S.graph.m) + 3 < 2 ^ w ∧
      cyl + idx.enc.length < 2 ^ w ∧ hp + idx.cost T_RM + idx.rem < 2 ^ w⌝ *
    Assn.list cyl idx.enc * Assn.free hp (idx.cost T_RM + idx.rem) * $ (idx.cost T_RM : ℤ)
  post := fun idx args v => ⨆ (cyl : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [cyl, idx.c, idx.ℓ.code, idx.r, hp] ∧ hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧
      v ≤ hp + idx.cost T_RM ∧ IsLetterAnswer idx out⌝ *
    Assn.list cyl idx.enc * (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) * Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) * Assn.free v idx.rem

/-- The words of `writeDel` on the society vertices of `S` are `letterDelV`. -/
theorem delWords_eq (S : Society) (X : List ℕ) :
    delWords S.graph.n S.sites X = letterDelV S X := by
  unfold delWords letterDelV
  congr 1

/-- Parts start in order. -/
theorem partStart_mono (ls : List (List ℕ)) {i j : ℕ} (hij : i ≤ j) :
    partStart ls i ≤ partStart ls j := by
  unfold partStart
  have h : ls.take j = ls.take i ++ (ls.drop i).take (j - i) := by
    rw [← List.take_add]; congr 1; wr_omega
  rw [h, List.map_append, List.sum_append]
  wr_omega

private theorem getElem_of_getD {l : List ℕ} {i v : ℕ} (h : l.getD i 0 = v) (hi : i < l.length) :
    l[i] = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private theorem getElem_of_getD' {l : List ℕ} {i j v : ℕ} (hij : i = j) (h : l.getD j 0 = v)
    (hi : i < l.length) : l[i] = v := by
  subst hij; rw [← List.getD_eq_getElem l 0 hi]; exact h

private theorem join_block (a b c : ℕ) (l : List ℕ) (hb : a + l.length = b) (hc : b ≤ c) :
    Assn.list a l * Assn.block b (c - b) ≤ Assn.block a (c - a) := by
  subst hb
  calc Assn.list a l * Assn.block (a + l.length) (c - (a + l.length))
      ≤ Assn.block a l.length * Assn.block (a + l.length) (c - (a + l.length)) := by
        gcongr; exact Assn.list_le_block rfl
    _ = Assn.block a (c - a) := by rw [← Assn.block_add]; congr 1; wr_omega

private theorem join_cell (a c x : ℕ) (hc : a + 1 ≤ c) :
    (a ↦ x) * Assn.block (a + 1) (c - (a + 1)) ≤ Assn.block a (c - a) := by
  have h := join_block a (a + 1) c [x] rfl hc
  rwa [Assn.list_singleton] at h

private theorem free_split (v r R : ℕ) (h : r ≤ R) :
    Assn.free v R = Assn.free v r * Assn.free (v + r) (R - r) := by
  rw [← Assn.free_add']; congr 1; wr_omega

private theorem free_cut (h n r h' : ℕ) (e : h + n = h') :
    Assn.free h (n + r) = Assn.free h n * Assn.free h' r := by
  subst e; exact Assn.free_add' h n r

private theorem free_one (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]

private theorem letterOfDigit_code (ℓ : SurfaceLetter) : letterOfDigit (1 - ℓ.code) = ℓ := by
  cases ℓ <;> rfl

set_option maxHeartbeats 2000000 in
/-- `letterTest` meets `letterTestSpec`, given specs of its callees: `copySlice`, `writeEnds`,
`writeDel`, `writeLetterPairs` and `cropTest`. -/
theorem letterTest_meets {w : ℕ} {p : Program} {f copyP endsP delP pairsP cropP : ℕ}
    {T_RM : ℕ × ℕ → ℕ → ℕ}
    (hproc : p.procs[f]? = some (letterTest copyP endsP delP pairsP cropP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hends : Meets w p endsP ((writeEndsSpec w).withCost fun x _ => 25 * x.2.2 + 12))
    (hdel : Meets w p delP ((writeDelSpec w).withCost fun x _ =>
      25 * x.2.2.1.length + 25 * x.2.2.2.1.length + 30))
    (hpairs : Meets w p pairsP (writeLetterPairsSpec w))
    (hcrop : Meets w p cropP (cropTestSpec w T_RM)) :
    Meets w p f (letterTestSpec w T_RM) := by
  sep_enter ⟨S, R, T, hR, ac, s, C, hN, K, P, c, ℓ, r, rem⟩ with hpre hw hcyl hhp
  obtain ⟨hS, hCyl, h2, hc, hrK, hs, hP⟩ := hpre
  dsimp only at hS hCyl h2 hc hrK hs hP
  wr_set idx : LetterIdx := ⟨S, R, T, hR, ac, s, C, hN, K, P, c, ℓ, r, rem⟩ with hidx
  obtain ⟨Tc, hTc⟩ : ∃ Tc, idx.cost T_RM = Tc := ⟨_, rfl⟩
  rw [hTc] at hhp ⊢
  have henc : idx.enc = encodeCylinder T hR ac hN P := rfl
  rw [henc] at hcyl ⊢
  wr_set ls := cylParts T hR ac hN P with hls
  wr_set enc := encodeCylinder T hR ac hN P with henc'
  have hlen_ls : ls.length = 9 + 3 * s + 2 * K + R.cells.length := cylParts_length T hR ac hN P
  have hP0 : partStart ls 0 = ls.length + 2 := by simp [partStart]
  have hend : partStart ls ls.length = enc.length := partStart_length ls
  have hstart : ∀ i ≤ ls.length, enc.getD (i + 1) 0 = partStart ls i :=
    fun i hi => encParts_getD_start ls hi
  have hle : ∀ i ≤ ls.length, partStart ls i ≤ enc.length :=
    fun i hi => hend ▸ partStart_mono ls hi
  have hpart0 := cylParts_getD_counts T hR ac hN P
  have hpart1 := cylParts_getD_graph T hR ac hN P
  have hpart2 := cylParts_getD_sites T hR ac hN P
  have hword : ∀ i j, i < ls.length → j < (ls.getD i []).length →
      enc.getD (partStart ls i + j) 0 = (ls.getD i []).getD j 0 :=
    fun i j hi hj => encParts_getD_part ls hi hj
  have hsucc : ∀ i < ls.length, partStart ls (i + 1) = partStart ls i + (ls.getD i []).length :=
    fun i hi => partStart_succ ls hi
  have hGlen : S.graph.encode.length = 2 + 2 * S.graph.m := graph_encode_length _
  have hp1 : partStart ls 1 = partStart ls 0 + 3 := by rw [hsucc 0 (by wr_omega), hpart0]; rfl
  have hp2 : partStart ls 2 = partStart ls 1 + S.graph.encode.length := by
    rw [hsucc 1 (by wr_omega), hpart1]
  have hp3 : partStart ls 3 = partStart ls 2 + S.sites.length := by
    rw [hsucc 2 (by wr_omega), hpart2]
  have hp3le := hle 3 (by wr_omega)
  have hlsle : ls.length + 2 ≤ enc.length := by
    have := hle 0 (by wr_omega); wr_omega
  -- the words read by the program
  have w1 : enc.getD 1 0 = partStart ls 0 := hstart 0 (by wr_omega)
  have w2 : enc.getD 2 0 = partStart ls 1 := hstart 1 (by wr_omega)
  have w3 : enc.getD 3 0 = partStart ls 2 := hstart 2 (by wr_omega)
  have w4 : enc.getD 4 0 = partStart ls 3 := hstart 3 (by wr_omega)
  have ws : enc.getD (partStart ls 0) 0 = s := by
    have := hword 0 0 (by wr_omega) (by rw [hpart0]; simp)
    rw [Nat.add_zero] at this; rw [this, hpart0]; rfl
  have wK : enc.getD (partStart ls 0 + 1) 0 = K := by
    rw [hword 0 1 (by wr_omega) (by rw [hpart0]; simp), hpart0]; rfl
  have wn : enc.getD (partStart ls 1) 0 = S.graph.n := by
    have := hword 1 0 (by wr_omega) (by rw [hpart1]; wr_omega)
    rw [Nat.add_zero] at this; rw [this, hpart1]; rfl
  have wm : enc.getD (partStart ls 1 + 1) 0 = S.graph.m := by
    rw [hword 1 1 (by wr_omega) (by rw [hpart1]; wr_omega), hpart1]
    simp [Graph.encode, encPairs, Graph.m]
  have weS : enc.getD (10 + 2 * s + K) 0 = partStart ls (9 + 2 * s + K) := by
    rw [show 10 + 2 * s + K = (9 + 2 * s + K) + 1 by wr_omega]; exact hstart _ (by wr_omega)
  have weE : enc.getD (10 + 2 * s + K + 4 * r) 0 = partStart ls (9 + 2 * s + K + 4 * r) := by
    rw [show 10 + 2 * s + K + 4 * r = (9 + 2 * s + K + 4 * r) + 1 by wr_omega]
    exact hstart _ (by wr_omega)
  have wmS : enc.getD (10 + 2 * s + K + K + c - 2) 0 =
      partStart ls (9 + 2 * s + 2 * K + (c - 2)) := by
    rw [show 10 + 2 * s + K + K + c - 2 = (9 + 2 * s + 2 * K + (c - 2)) + 1 by wr_omega]
    exact hstart _ (by wr_omega)
  sep_step
  rw [getElem_of_getD w1 (by wr_omega)]
  sep_step
  have e := (hns.trans (getElem_of_getD ws (by wr_omega))).symm; subst e
  sep_step
  have e := (hnK.trans (getElem_of_getD wK (by wr_omega))).symm; subst e
  sep_step
  rw [getElem_of_getD w2 (by wr_omega)]
  sep_step
  rw [getElem_of_getD w3 (by wr_omega)]
  sep_step
  rw [getElem_of_getD w4 (by wr_omega)]
  sep_step
  have e := hgN.trans (getElem_of_getD wn (by wr_omega)); subst e
  sep_step
  have e := hgM.trans (getElem_of_getD wm (by wr_omega)); subst e
  have hTcE : 90 * enc.length + 30 * S.graph.n + 300 * r + 500 + idx.cropBudget T_RM = Tc := hTc
  sep_step
  subst hrb
  sep_step
  have e := heSt.trans (getElem_of_getD weS (by wr_omega)); subst e
  sep_step
  have e := heEnd.trans (getElem_of_getD' (by wr_omega) weE (by wr_omega)); subst e
  sep_step
  have e := hmSt.trans (getElem_of_getD' (by wr_omega) wmS (by wr_omega)); subst e
  have hRslice : (enc.drop (partStart ls (9 + 2 * s + K))).take
      (partStart ls (9 + 2 * s + K + 4 * r) - partStart ls (9 + 2 * s + K)) =
      letterRayEdges P (4 * r) := encodeCylinder_rayEdges T hR ac hN P hrK
  have hRlen : partStart ls (9 + 2 * s + K + 4 * r) - partStart ls (9 + 2 * s + K) =
      (letterRayEdges P (4 * r)).length := by
    have h1 := congrArg List.length hRslice
    have h2 := partStart_mono ls (show 9 + 2 * s + K ≤ 9 + 2 * s + K + 4 * r by wr_omega)
    have h3 := hle (9 + 2 * s + K + 4 * r) (by wr_omega)
    simp only [List.length_take, List.length_drop] at h1
    rw [← h1]
    wr_omega
  have hGL : partStart ls 2 - partStart ls 1 = S.graph.encode.length := by wr_omega
  have hGle : S.graph.encode.length ≤ enc.length := by wr_omega
  have hRle : (letterRayEdges P (4 * r)).length ≤ enc.length := by
    have := hle (9 + 2 * s + K + 4 * r) (by wr_omega); wr_omega
  sep_step
  rw [hGL] at hgLen; subst hgLen
  sep_step
  rw [hRlen] at hrLen; subst hrLen
  sep_step
  sep_step
  subst hmPtr
  sep_step
  subst hxPtr
  sep_step
  subst hrayPtr
  sep_step
  sep_step
  subst hdelPtr
  subst hmsPtr
  have hbc4 : SurfaceWord.blockCount [letterOfDigit (1 - ℓ.code)] * r ≤ 4 * r := by
    apply Nat.mul_le_mul_right
    rw [SurfaceWord.blockCount_singleton]
    cases letterOfDigit (1 - ℓ.code) <;> simp [letterFamilies]
  obtain ⟨bc, hbc⟩ : ∃ bc, SurfaceWord.blockCount [letterOfDigit (1 - ℓ.code)] * r = bc :=
    ⟨_, rfl⟩
  rw [hbc] at hbc4
  obtain ⟨B, hB⟩ : ∃ B, idx.cropBudget T_RM = B := ⟨_, rfl⟩
  rw [hB] at hTcE
  obtain ⟨gL, hgL⟩ : ∃ gL, S.graph.encode.length = gL := ⟨_, rfl⟩
  obtain ⟨rL, hrL⟩ : ∃ rL, (letterRayEdges P (4 * r)).length = rL := ⟨_, rfl⟩
  rw [hgL] at hGle hGlen ⊢
  rw [hrL] at hRle hRlen ⊢
  have hfree : Assn.free hp (Tc + rem) = (hp ↦ 0) * ((hp + 1 ↦ 0) *
      (Assn.list (hp + 2) (List.replicate gL 0) *
      (Assn.list (hp + 2 + gL) (List.replicate S.graph.m 0) *
      (Assn.free (hp + 2 + gL + S.graph.m) (4 * r) *
      (Assn.list (hp + 2 + gL + S.graph.m + 4 * r) (List.replicate rL 0) *
      (Assn.free (hp + 2 + gL + S.graph.m + 4 * r + rL) S.graph.n *
      ((hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n ↦ 0) *
      ((hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 1 ↦ 0) *
      (Assn.free (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2) bc *
      Assn.free (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2 + bc)
        (B + (Tc + rem - (4 + gL + S.graph.m + 4 * r + rL + S.graph.n + bc + B)))))))))))) := by
    conv_lhs => rw [show Tc + rem = 1 + (1 + (gL + (S.graph.m + (4 * r + (rL + (S.graph.n +
      (1 + (1 + (bc + (B + (Tc + rem - (4 + gL + S.graph.m + 4 * r + rL + S.graph.n + bc +
      B)))))))))))) by wr_omega]
    rw [free_cut hp 1 _ (hp + 1) rfl, free_cut (hp + 1) 1 _ (hp + 2) (by wr_omega),
      free_cut (hp + 2) gL _ (hp + 2 + gL) rfl,
      free_cut (hp + 2 + gL) S.graph.m _ (hp + 2 + gL + S.graph.m) rfl,
      free_cut _ (4 * r) _ (hp + 2 + gL + S.graph.m + 4 * r) rfl,
      free_cut _ rL _ (hp + 2 + gL + S.graph.m + 4 * r + rL) rfl,
      free_cut _ S.graph.n _ (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n) rfl,
      free_cut _ 1 _ (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 1) rfl,
      free_cut _ 1 _ (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2) (by wr_omega),
      free_cut _ bc _ (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2 + bc) rfl,
      free_one, free_one, free_one, free_one]
    simp only [Assn.free]
  sep_apply hfree
  -- the three copies
  have hGslice : (enc.drop (partStart ls 1)).take gL = S.graph.encode := by
    have h := encodeCylinder_part T hR ac hN P (i := 1) (by wr_omega)
    rw [show (1 : ℕ) + 1 = 2 from rfl, show partStart ls 2 - partStart ls 1 = gL by wr_omega] at h
    rw [hpart1] at h
    exact h
  have hmlen : (ls.getD (9 + 2 * s + 2 * K + (c - 2)) []).length = S.graph.m := by
    rw [cylParts_getD_mask T hR ac hN P ⟨c - 2, by wr_omega⟩, TracedMap.innerMask_length]
  have hMslice : (enc.drop (partStart ls (9 + 2 * s + 2 * K + (c - 2)))).take S.graph.m =
      idx.mask := by
    have h := encodeCylinder_part T hR ac hN P (i := 9 + 2 * s + 2 * K + (c - 2)) (by wr_omega)
    rw [hsucc _ (by wr_omega), hmlen, Nat.add_sub_cancel_left] at h
    exact h
  have hMle : partStart ls (9 + 2 * s + 2 * K + (c - 2)) + S.graph.m ≤ enc.length := by
    have := hle (9 + 2 * s + 2 * K + (c - 2) + 1) (by wr_omega)
    rw [hsucc _ (by wr_omega), hmlen] at this
    exact this
  have hRle2 : partStart ls (9 + 2 * s + K) + rL ≤ enc.length := by
    have := hle (9 + 2 * s + K + 4 * r) (by wr_omega)
    have := partStart_mono ls (show 9 + 2 * s + K ≤ 9 + 2 * s + K + 4 * r by wr_omega)
    wr_omega
  have hRslice' : (enc.drop (partStart ls (9 + 2 * s + K))).take rL = letterRayEdges P (4 * r) := by
    rw [← hRlen]; exact hRslice
  have hr1 : (List.replicate gL (0 : ℕ)).length = gL := List.length_replicate
  have hr2 : (List.replicate S.graph.m (0 : ℕ)).length = S.graph.m := List.length_replicate
  have hr3 : (List.replicate rL (0 : ℕ)).length = rL := List.length_replicate
  sep_step from (enc, List.replicate gL 0, partStart ls 1, 0, gL)
  sep_apply (show Assn.list (hp + 2) ((List.replicate gL 0).take 0 ++
      ((enc.drop (partStart ls 1)).take gL ++ (List.replicate gL 0).drop (0 + gL))) =
      Assn.list (hp + 2) S.graph.encode by simp [hGslice])
  sep_step from (enc, List.replicate S.graph.m 0, partStart ls (9 + 2 * s + 2 * K + (c - 2)), 0,
    S.graph.m)
  sep_apply (show Assn.list (hp + 2 + gL) ((List.replicate S.graph.m 0).take 0 ++
      ((enc.drop (partStart ls (9 + 2 * s + 2 * K + (c - 2)))).take S.graph.m ++
        (List.replicate S.graph.m 0).drop (0 + S.graph.m))) =
      Assn.list (hp + 2 + gL) idx.mask by simp [hMslice])
  sep_step from (enc, List.replicate rL 0, partStart ls (9 + 2 * s + K), 0, rL)
  sep_apply (show Assn.list (hp + 2 + gL + S.graph.m + 4 * r) ((List.replicate rL 0).take 0 ++
      ((enc.drop (partStart ls (9 + 2 * s + K))).take rL ++ (List.replicate rL 0).drop (0 + rL))) =
      Assn.list (hp + 2 + gL + S.graph.m + 4 * r) (letterRayEdges P (4 * r)) by simp [hRslice'])
  -- the ends and the society vertices to delete
  have hendsPre : ∀ j < 4 * r, 10 + 2 * s + j < enc.length ∧
      enc.getD (10 + 2 * s + j) 0 < enc.length := by
    intro j hj
    refine ⟨by wr_omega, ?_⟩
    rw [show 10 + 2 * s + j = (9 + 2 * s + j) + 1 by wr_omega, hstart _ (by wr_omega)]
    exact encodeCylinder_start_lt T hR ac hN P (by wr_omega)
      (by rw [cylParts_getD_rayVerts T hR ac hN P ⟨j, by wr_omega⟩]; exact (hP.isPath _).1)
  sep_step from (enc, 10 + 2 * s, 4 * r)
  have hX := encodeCylinder_ends T hR ac hN P hP hrK
  sep_apply (show Assn.list (hp + 2 + gL + S.graph.m) (endsWords enc (10 + 2 * s) (4 * r)) =
      Assn.list (hp + 2 + gL + S.graph.m) (letterX P (4 * r)) by rw [hX])
  have hXlen : (letterX P (4 * r)).length = 4 * r := by simp [letterX]; wr_omega
  have hsl : partStart ls 3 - partStart ls 2 = S.sites.length := by wr_omega
  have hsitesPre : ∀ i < S.sites.length, partStart ls 2 + i < enc.length ∧
      enc.getD (partStart ls 2 + i) 0 = S.sites.getD i 0 := by
    intro i hi
    refine ⟨by wr_omega, ?_⟩
    rw [hword 2 i (by wr_omega) (by rw [hpart2]; exact hi), hpart2]
  have hXn : ∀ v ∈ letterX P (4 * r), v < S.graph.n := by
    intro v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (letterX_sub hv)
    exact hS.2.2 _ (hP.first_mem_sites j)
  have hsn : ∀ v ∈ S.sites, v < S.graph.n := hS.2.2
  sep_step from (enc, partStart ls 2, S.sites, letterX P (4 * r), S.graph.n)
  rw [delWords_eq]
  -- the pairing of the letter
  sep_step
  have hq1 : hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2 +
      SurfaceWord.blockCount [letterOfDigit (1 - ℓ.code)] * r < 2 ^ w := by rw [hbc]; wr_omega
  have hq2 : 0 + SurfaceWord.blockCount [letterOfDigit (1 - ℓ.code)] * r < 2 ^ w := by
    rw [hbc]; wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  sep_apply (show Assn.free (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2) bc ≤
      Assn.block (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2)
        (SurfaceWord.blockCount [letterOfDigit (1 - ℓ.code)] * r) by
    rw [hbc]; exact Assn.free_le_block _ _)
  sep_step from (1 - ℓ.code, 0, r)
  rw [letterOfDigit_code] at hq hbc ⊢
  rw [hbc, Nat.zero_add] at hq
  have hq' := hq.symm
  subst hq'
  sep_step
  sep_step
  have hpw : (pairWords (surfaceWordPairsAux [ℓ] r 0)).length = bc := by
    rw [length_pairWords_aux, hbc]
  have hhalf : bc / 2 = idx.pairs.length := by
    have := length_pairWords (surfaceWordPairsAux [ℓ] r 0)
    rw [hpw] at this
    show bc / 2 = (surfaceWordPairsAux [ℓ] r 0).length
    wr_omega
  have hms : encodeMatchings [idx.pairs] =
      1 :: bc / 2 :: pairWords (surfaceWordPairsAux [ℓ] r 0) := by
    rw [hhalf]
    simp [encodeMatchings, encPairs, pairWords, LetterIdx.pairs, surfaceWordPairs, idx]
  sep_apply (show (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n ↦ 1) *
      (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 1 ↦ bc / 2) *
      Assn.list (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2)
        (pairWords (surfaceWordPairsAux [ℓ] r 0)) =
      Assn.list (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n) (encodeMatchings [idx.pairs]) by
    rw [hms]; simp only [Assn.list_cons, mul_assoc])
  subst hcHp
  -- the restricted graph
  have hGv : S.graph.IsValid := hS.1
  have hmaskl : idx.mask.length = S.graph.m := hmlen
  have hdell : (letterDelV S (letterX P (4 * r))).length = S.graph.n := by simp [letterDelV]
  have hXnd : (letterX P (4 * r)).Nodup := by
    rw [letterX_eq hrK]
    refine List.nodup_ofFn.mpr fun a b hab => ?_
    have := hP.first_injective hab
    exact Fin.ext (Fin.mk.inj this)
  have hmsP : ∀ m ∈ [idx.pairs], IsPartialMatching (letterX P (4 * r)).length m := by
    intro m hm
    rw [List.mem_singleton] at hm
    rw [hm, hXlen]
    exact isPartialMatching_letter ℓ r
  have hmsl : (encodeMatchings [idx.pairs]).length = 2 + bc := by rw [hms]; simp [hpw]; wr_omega
  have hgfit : hp + 2 + S.graph.encode.length < 2 ^ w := by rw [hgL]; wr_omega
  have hxfit : hp + 2 + gL + S.graph.m + (letterX P (4 * r)).length < 2 ^ w := by
    rw [hXlen]; wr_omega
  have hmsfit : hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n +
      (encodeMatchings [idx.pairs]).length < 2 ^ w := by rw [hmsl]; wr_omega
  have hbud : cropTestBudget T_RM (letterX P (4 * r)).length [idx.pairs].length
      (encodeConcreteRows ([idx.pairs].map
        (matchingConcreteRow (letterX P (4 * r)).length))).length
      (S.graph.size + (letterRayEdges P (4 * r)).length) = B := hB
  have hbudfit : hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2 + bc + B +
      (Tc + rem - (4 + gL + S.graph.m + 4 * r + rL + S.graph.n + bc + B)) < 2 ^ w := by wr_omega
  rw [← hbud] at hbudfit ⊢
  sep_step from (S.graph, idx.mask, letterRayEdges P (4 * r), letterDelV S (letterX P (4 * r)),
    letterX P (4 * r), [idx.pairs], Tc + rem - (4 + gL + S.graph.m + 4 * r + rL + S.graph.n + bc +
      cropTestBudget T_RM (letterX P (4 * r)).length [idx.pairs].length
        (encodeConcreteRows ([idx.pairs].map
          (matchingConcreteRow (letterX P (4 * r)).length))).length
        (S.graph.size + (letterRayEdges P (4 * r)).length)))
  have hans := isLetterAnswer_of_crop (idx := idx) ⟨hS, hCyl, h2, hc, hrK, hs, hP⟩ h_6
  rw [hbud] at h_3
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply join_cell (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2 + bc + 1) outPtr
    (allowedPairsWords res).length (by wr_omega)
  sep_apply join_cell (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2 + bc) outPtr outPtr
    (by wr_omega)
  sep_apply join_block (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n)
    (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n + 2 + bc) outPtr
    (encodeMatchings [idx.pairs]) (by rw [hmsl]; wr_omega) (by wr_omega)
  sep_apply join_block (hp + 2 + gL + S.graph.m + 4 * r + rL)
    (hp + 2 + gL + S.graph.m + 4 * r + rL + S.graph.n) outPtr
    (letterDelV S (letterX P (4 * r))) (by rw [hdell]) (by wr_omega)
  sep_apply join_block (hp + 2 + gL + S.graph.m + 4 * r)
    (hp + 2 + gL + S.graph.m + 4 * r + rL) outPtr
    (letterRayEdges P (4 * r)) (by rw [hrL]) (by wr_omega)
  sep_apply join_block (hp + 2 + gL + S.graph.m)
    (hp + 2 + gL + S.graph.m + 4 * r) outPtr
    (letterX P (4 * r)) (by rw [hXlen]) (by wr_omega)
  sep_apply join_block (hp + 2 + gL) (hp + 2 + gL + S.graph.m) outPtr
    idx.mask (by rw [hmaskl]) (by wr_omega)
  sep_apply join_block (hp + 2) (hp + 2 + gL) outPtr S.graph.encode (by rw [hgL]) (by wr_omega)
  sep_apply free_split v rem _ (by wr_omega)
  sep_run

end MinorDecomp
