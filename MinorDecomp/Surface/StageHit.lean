module

public import MinorDecomp.Surface.StageSteps
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The hit step of Lemma 10.1 as a program

The program of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), keeps one stage in memory as words: the deletions `Al`, the surface rendition, the two lists
of the embedding of the society of the current cell, and the cylinder (`stageWords`). At a hit (step
4) the program runs Lemma 10.7 on the cylinder and the linkage of the letter, moves the deletions
and the embedding lists of Lemma 10.7 into `G`, pastes the band into the current cell, cuts the
child cylinder to `n` cycles and radial paths, and writes the words of the next stage.

* `stageAssemble`: write the words and the header of a stage from its parts
  (`stageAssembleSpec`).
* `hitTail`: cut the child cylinder and write the next stage (`tailSpec`, time `TailIdx.cost`).
* `surfHit`: the hit step (`hitSpec`, time and memory `hitBud`).
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-- `[a, a + 1, …, a + n - 1]` as a function of the index. -/
theorem range'_eq_ofFn (a n : ℕ) : List.range' a n = List.ofFn fun k : Fin n => a + k.1 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- The words of Lemma 10.7 (`lemma107Words`): the seven starts of the parts, then the parts. -/
theorem lemma107Words_eq (Zl : List ℕ) (B : Rendition) (vE eE cyl : List ℕ) :
    lemma107Words Zl B vE eE cyl =
      [5, 7, 7 + Zl.length, 7 + Zl.length + B.encode.length,
        7 + Zl.length + B.encode.length + vE.length,
        7 + Zl.length + B.encode.length + vE.length + eE.length,
        7 + Zl.length + B.encode.length + vE.length + eE.length + cyl.length] ++
      (Zl ++ (B.encode ++ (vE ++ (eE ++ cyl)))) := by
  simp [lemma107Words, encParts, partStarts, Nat.add_assoc]

/-- The words of a map with labels have length `4F + 1`. -/
theorem nodeMap_encode_length' (M : NodeMap) : M.encode.length = 4 * M.F + 1 := by
  simp only [NodeMap.encode, Map.encode, List.length_append, List.length_cons, List.length_ofFn]
  wr_omega

/-- The first word of a surface rendition is the number of faces of its map. -/
theorem SurfaceRendition.words_getD_zero (R : SurfaceRendition) : R.words.getD 0 0 = R.map.F := by
  simp [SurfaceRendition.words, NodeMap.encode, Map.encode]

/-- The word after the map is the number of cells. -/
theorem SurfaceRendition.words_getD_cells (R : SurfaceRendition) :
    R.words.getD (4 * R.map.F + 1) 0 = R.cells.length := by
  unfold SurfaceRendition.words
  rw [List.getD_append_right _ _ _ _ (by rw [nodeMap_encode_length']),
    nodeMap_encode_length', Nat.sub_self, List.getD_cons_zero]

/-- The words of a surface rendition reach past the number of cells. -/
theorem SurfaceRendition.words_length (R : SurfaceRendition) :
    4 * R.map.F + 2 ≤ R.words.length := by
  simp only [SurfaceRendition.words, List.length_append, List.length_cons, nodeMap_encode_length']
  wr_omega

/-- A surface rendition has at most as many cells as words. -/
theorem SurfaceRendition.cells_length_le (R : SurfaceRendition) :
    R.cells.length ≤ R.words.length := by
  have h : ∀ l : List Cell, l.length ≤ (l.flatMap Cell.encode).length := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have : 1 ≤ (Cell.encode c).length := by simp [Cell.encode]; wr_omega
      wr_omega
  simp only [SurfaceRendition.words, List.length_append, List.length_cons]
  have := h R.cells
  wr_omega

/-- The last word of a rendition is its center cell. -/
theorem Rendition.encode_getD_last (B : Rendition) :
    B.encode.getD (B.encode.length - 1) 0 = B.center := by
  unfold Rendition.encode
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

/-- The words of a rendition are not empty. -/
theorem Rendition.encode_length_pos (B : Rendition) : 1 ≤ B.encode.length := by
  simp [Rendition.encode]; wr_omega

/-- First split of `lemma107Words` in memory: header, `Zl`, `B`, and combined tail `vE ++ eE ++ cy`. -/
private theorem list_lemma107Words_part1 (o : ℕ) (Zl : List ℕ) (B : Rendition) (vE eE cy : List ℕ) :
    Assn.list o (lemma107Words Zl B vE eE cy) =
      Assn.list o [5, 7, 7 + Zl.length, 7 + Zl.length + B.encode.length,
        7 + Zl.length + B.encode.length + vE.length,
        7 + Zl.length + B.encode.length + vE.length + eE.length,
        7 + Zl.length + B.encode.length + vE.length + eE.length + cy.length] *
      Assn.list (o + 7) Zl * Assn.list (o + (7 + Zl.length)) B.encode *
      Assn.list (o + (7 + Zl.length + B.encode.length)) (vE ++ (eE ++ cy)) := by
  rw [lemma107Words_eq, Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc, mul_assoc]

/-- Second split of `lemma107Words`: split the combined tail `vE ++ eE ++ cy` into its three parts. -/
private theorem list_lemma107Words_part2 (o s : ℕ) (vE eE cy : List ℕ) :
    Assn.list (o + s) (vE ++ (eE ++ cy)) =
      Assn.list (o + s) vE * Assn.list (o + (s + vE.length)) eE *
      Assn.list (o + (s + vE.length + eE.length)) cy := by
  rw [Assn.list_append, Assn.list_append, mul_assoc]
  simp only [Nat.add_assoc]

/-- The words of Lemma 10.7 in memory, part by part. -/
theorem list_lemma107Words (o : ℕ) (Zl : List ℕ) (B : Rendition) (vE eE cy : List ℕ) :
    Assn.list o (lemma107Words Zl B vE eE cy) =
      Assn.list o [5, 7, 7 + Zl.length, 7 + Zl.length + B.encode.length,
        7 + Zl.length + B.encode.length + vE.length,
        7 + Zl.length + B.encode.length + vE.length + eE.length,
        7 + Zl.length + B.encode.length + vE.length + eE.length + cy.length] *
      (Assn.list (o + 7) Zl * (Assn.list (o + (7 + Zl.length)) B.encode *
        (Assn.list (o + (7 + Zl.length + B.encode.length)) vE *
        (Assn.list (o + (7 + Zl.length + B.encode.length + vE.length)) eE *
        Assn.list (o + (7 + Zl.length + B.encode.length + vE.length + eE.length)) cy)))) := by
  rw [lemma107Words_eq, Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append,
    Assn.list_append]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc]

/-- The words of a stage: the deletions, the surface rendition, the two lists of the embedding,
and the cylinder, one after another. -/
def stageWords (Al Rw vl el cw : List ℕ) : List ℕ := Al ++ (Rw ++ (vl ++ (el ++ cw)))

/-- The hit step (Lemma 10.1, step 4). -/
wram_def surfHit (rangeP l107P mapP pasteP tailP : ℕ)
    (p, n, c, code, r, T0, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, lk, lkL, hp) {
  gp := hp + 7
  t := rangeP(gp, T0, n)
  h8 := gp + n
  v8 := l107P(p, n, c, code, r, cyP, cL, lk, lkL, gp, h8)
  o := mem[h8]
  s1 := mem[o + 2]
  s2 := mem[o + 3]
  s3 := mem[o + 4]
  s4 := mem[o + 5]
  s5 := mem[o + 6]
  bc := mem[o + s2 - 1]
  zL := s1 - 7
  t := mapP(vP, o + 7, zL, v8)
  hq := v8 + zL
  vq := pasteP(rP, rL, i0, v8, zL, o + s1, s2 - s1, vP, vL, eP, eL, hq)
  ro := mem[hq]
  rl := mem[hq + 1]
  fc := mem[rP]
  nc := mem[rP + 4 * fc + 1]
  v := tailP(o + s4, s5 - s4, n, aP, aL, v8, zL, ro, rl, vP, o + s2, s3 - s2, eP, o + s3,
    s4 - s3, vq, hp, nc - 1 + bc)
  return v
}

/-- Write the words of a stage at `y`: the lists `A`, `Z` and `O`, the entries of `VS` at the
positions `VI`, the entries of `ES` at the positions `EI`, and the list `C`. Then write at `hp` the
header of the stage: `y`, the lengths of the parts, and the cell `i1`. Return the end of the
words. -/
wram_def stageAssemble (mapP copyP : ℕ)
    (aP, aL, zP, zL, oP, oL, vS, vI, vL, eS, eI, eL, cP, cL, y, hp, i1) {
  t := copyP(aP, y, aL)
  t := copyP(zP, y + aL, zL)
  t := copyP(oP, y + aL + zL, oL)
  t := mapP(vS, vI, vL, y + aL + zL + oL)
  t := mapP(eS, eI, eL, y + aL + zL + oL + vL)
  t := copyP(cP, y + aL + zL + oL + vL + eL, cL)
  mem[hp] := y
  mem[hp + 1] := aL + zL
  mem[hp + 2] := oL
  mem[hp + 3] := i1
  mem[hp + 4] := vL
  mem[hp + 5] := eL
  mem[hp + 6] := cL
  v := y + aL + zL + oL + vL + eL + cL
  return v
}

/-- Logical index of `stageAssembleSpec`: the eight input lists and their pointers. -/
structure AsmIdx where
  A : List ℕ
  Z : List ℕ
  O : List ℕ
  VS : List ℕ
  VI : List ℕ
  ES : List ℕ
  EI : List ℕ
  C : List ℕ
  aP : ℕ
  zP : ℕ
  oP : ℕ
  vS : ℕ
  vI : ℕ
  eS : ℕ
  eI : ℕ
  cP : ℕ
  y : ℕ
  hp : ℕ
  i1 : ℕ

/-- Pure precondition of `stageAssemble`. -/
def AsmIdx.Pre (w : ℕ) (x : AsmIdx) : Prop :=
  (∀ u ∈ x.VI, u < x.VS.length) ∧ (∀ u ∈ x.EI, u < x.ES.length) ∧
  1 < 2 ^ w ∧ x.hp + 7 ≤ x.y ∧
  x.y + x.A.length + x.Z.length + x.O.length + x.VI.length + x.EI.length + x.C.length < 2 ^ w

/-- Time of `stageAssemble`. -/
def AsmIdx.cost (x : AsmIdx) : ℕ :=
  17 * (x.A.length + x.Z.length + x.O.length + x.C.length) +
    25 * (x.VI.length + x.EI.length) + 300

/-- Spec of `stageAssemble`: the words of a stage from its parts, and its header at `hp`. -/
def stageAssembleSpec (w : ℕ) : Spec AsmIdx where
  pre := fun x args =>
    ⌜args = [x.aP, x.A.length, x.zP, x.Z.length, x.oP, x.O.length, x.vS, x.vI, x.VI.length,
        x.eS, x.eI, x.EI.length, x.cP, x.C.length, x.y, x.hp, x.i1] ∧ x.Pre w⌝ *
    Assn.list x.aP x.A * Assn.list x.zP x.Z * Assn.list x.oP x.O * Assn.list x.vS x.VS *
    Assn.list x.vI x.VI * Assn.list x.eS x.ES * Assn.list x.eI x.EI * Assn.list x.cP x.C *
    Assn.free x.hp 7 *
    Assn.free x.y (x.A.length + x.Z.length + x.O.length + x.VI.length + x.EI.length + x.C.length)
  post := fun x args v =>
    ⌜args = [x.aP, x.A.length, x.zP, x.Z.length, x.oP, x.O.length, x.vS, x.vI, x.VI.length,
        x.eS, x.eI, x.EI.length, x.cP, x.C.length, x.y, x.hp, x.i1] ∧
      v = x.y + x.A.length + x.Z.length + x.O.length + x.VI.length + x.EI.length + x.C.length⌝ *
    Assn.list x.aP x.A * Assn.list x.vS x.VS * Assn.list x.eS x.ES *
    Assn.list x.hp [x.y, (x.A ++ x.Z).length, x.O.length, x.i1, x.VI.length, x.EI.length,
      x.C.length] *
    Assn.list x.y (stageWords (x.A ++ x.Z) x.O (x.VI.map fun u => x.VS.getD u 0)
      (x.EI.map fun u => x.ES.getD u 0) x.C) *
    Assn.gc

private def packBox (P : Assn) : Assn := P
attribute [local irreducible] packBox

private theorem packBox_mk (P : Assn) : ∃ F : Assn, P = packBox F :=
  ⟨P, by unfold packBox; rfl⟩

private theorem free_cut (h n r h' : ℕ) (e : h + n = h') :
    Assn.free h (n + r) = Assn.free h n * Assn.free h' r := by
  subst e; exact Assn.free_add' h n r

private theorem drop_gc (A : Assn) [h : Affine A] : A ≤ (1 : Assn) * Assn.gc := by
  rw [one_mul]; exact h.noDebt.le_gc

private theorem list_seven (hp a0 a1 a2 a3 a4 a5 a6 : ℕ) :
    Assn.list hp [a0, a1, a2, a3, a4, a5, a6] =
      (hp ↦ a0) * (hp + 1 ↦ a1) * (hp + 2 ↦ a2) * (hp + 3 ↦ a3) *
      (hp + 4 ↦ a4) * (hp + 5 ↦ a5) * (hp + 6 ↦ a6) := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private theorem free_seven (hp : ℕ) :
    Assn.free hp 7 =
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) *
      (hp + 4 ↦ 0) * (hp + 5 ↦ 0) * (hp + 6 ↦ 0) := list_seven hp 0 0 0 0 0 0 0

set_option maxHeartbeats 1000000 in
/-- `stageAssemble` meets `stageAssembleSpec` with time `17` per copied word and `25` per
mapped word. -/
theorem stageAssemble_meets {w : ℕ} {prog : Program} {f mapP copyP : ℕ}
    (hproc : prog.procs[f]? = some (stageAssemble mapP copyP))
    (hmap : Meets w prog mapP ((mapThroughSpec w).withCost fun x _ => 25 * x.2.1.length + 12))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w prog f ((stageAssembleSpec w).withCost fun x _ => x.cost) := by
  sep_enter x with hPre
  rcases hPre with ⟨hVI, hEI, hw, hhy, hyw⟩
  dsimp only [AsmIdx.cost] at *
  have hfree : Assn.free x.y (x.A.length + x.Z.length + x.O.length + x.VI.length +
      x.EI.length + x.C.length) =
      Assn.list x.y (List.replicate x.A.length 0) *
      (Assn.list (x.y + x.A.length) (List.replicate x.Z.length 0) *
      (Assn.list (x.y + x.A.length + x.Z.length) (List.replicate x.O.length 0) *
      (Assn.list (x.y + x.A.length + x.Z.length + x.O.length) (List.replicate x.VI.length 0) *
      (Assn.list (x.y + x.A.length + x.Z.length + x.O.length + x.VI.length)
        (List.replicate x.EI.length 0) *
      Assn.list (x.y + x.A.length + x.Z.length + x.O.length + x.VI.length + x.EI.length)
        (List.replicate x.C.length 0))))) := by
    rw [show x.A.length + x.Z.length + x.O.length + x.VI.length + x.EI.length + x.C.length =
      x.A.length + (x.Z.length + (x.O.length + (x.VI.length + (x.EI.length + (x.C.length + 0)))))
        by wr_omega,
      free_cut _ x.A.length _ _ rfl, free_cut _ x.Z.length _ _ rfl,
      free_cut _ x.O.length _ _ rfl, free_cut _ x.VI.length _ _ rfl,
      free_cut _ x.EI.length _ _ rfl, free_cut _ x.C.length _ _ rfl, Assn.free_zero, mul_one]
    rfl
  sep_apply hfree
  have hr1 : (List.replicate x.A.length 0).length = x.A.length := List.length_replicate
  have hr2 : (List.replicate x.Z.length 0).length = x.Z.length := List.length_replicate
  have hr3 : (List.replicate x.O.length 0).length = x.O.length := List.length_replicate
  have hr4 : (List.replicate x.VI.length 0).length = x.VI.length := List.length_replicate
  have hr5 : (List.replicate x.EI.length 0).length = x.EI.length := List.length_replicate
  have hr6 : (List.replicate x.C.length 0).length = x.C.length := List.length_replicate
  sep_step from (x.A, List.replicate x.A.length 0)
  sep_step from (x.Z, List.replicate x.Z.length 0)
  sep_step from (x.O, List.replicate x.O.length 0)
  sep_step from (x.VS, x.VI, List.replicate x.VI.length 0)
  sep_step from (x.ES, x.EI, List.replicate x.EI.length 0)
  sep_step from (x.C, List.replicate x.C.length 0)
  sep_apply drop_gc (Assn.list x.zP x.Z * Assn.list x.oP x.O *
    Assn.list x.vI x.VI * Assn.list x.eI x.EI * Assn.list x.cP x.C)
  sep_apply (show Assn.list x.y x.A * (Assn.list (x.y + x.A.length) x.Z *
      (Assn.list (x.y + x.A.length + x.Z.length) x.O *
      (Assn.list (x.y + x.A.length + x.Z.length + x.O.length) (x.VI.map fun u => x.VS.getD u 0) *
      (Assn.list (x.y + x.A.length + x.Z.length + x.O.length + x.VI.length)
        (x.EI.map fun u => x.ES.getD u 0) *
      Assn.list (x.y + x.A.length + x.Z.length + x.O.length + x.VI.length + x.EI.length) x.C)))) =
      Assn.list x.y (stageWords (x.A ++ x.Z) x.O (x.VI.map fun u => x.VS.getD u 0)
        (x.EI.map fun u => x.ES.getD u 0) x.C) by
    simp only [stageWords, List.append_assoc, Assn.list_append, List.length_map, Nat.add_assoc])
  obtain ⟨F_arr, hF_arr⟩ := packBox_mk
      (Assn.list x.aP x.A * Assn.list x.vS x.VS * Assn.list x.eS x.ES *
      Assn.list x.y (stageWords (x.A ++ x.Z) x.O (x.VI.map fun u => x.VS.getD u 0)
        (x.EI.map fun u => x.ES.getD u 0) x.C))
  sep_apply hF_arr
  sep_apply free_seven x.hp
  have hAZ : x.A.length + x.Z.length = (x.A ++ x.Z).length := (List.length_append).symm
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (list_seven x.hp x.y (x.A.length + x.Z.length) x.O.length x.i1
    x.VI.length x.EI.length x.C.length).symm
  sep_apply hF_arr.symm
  rw [hAZ]
  sep_run

/-- The end of a hit (Lemma 10.1, step 4): cut the cylinder `cd` at `cyl` to its
first `n` cycles and radial paths, written after `vq`, then write the words and the header of the
next stage after it (`stageAssemble`). -/
wram_def hitTail (restrP asmP : ℕ)
    (cyl, cyL, n, aP, aL, zP, zL, oP, oL, vS, vI, vL, eS, eI, eL, vq, hp, i1) {
  vr := restrP(cyl, n, n, vq)
  k2 := mem[vr]
  cl := mem[vr + k2 + 1]
  y := vq + 2 * cyL
  v := asmP(aP, aL, zP, zL, oP, oL, vS, vI, vL, eS, eI, eL, vr, cl, y, hp, i1)
  return v
}

/-- Logical index of `tailSpec`: the cylinder `cd`, the number `n` of cycles and radial paths to
keep, the lists `A`, `Z` and `O`, the lists `VS` and `ES` with the positions `VI` and `EI`,
their pointers, and the free memory `rem`. -/
structure TailIdx where
  cd : CylData
  n : ℕ
  A : List ℕ
  Z : List ℕ
  O : List ℕ
  VS : List ℕ
  VI : List ℕ
  ES : List ℕ
  EI : List ℕ
  cyl : ℕ
  aP : ℕ
  zP : ℕ
  oP : ℕ
  vS : ℕ
  vI : ℕ
  eS : ℕ
  eI : ℕ
  vq : ℕ
  hp : ℕ
  i1 : ℕ
  rem : ℕ

/-- The memory of `hitTail`: twice the cylinder for the cut, and the words of the next stage. -/
noncomputable def TailIdx.mem (x : TailIdx) : ℕ :=
  4 * x.cd.enc.length + x.A.length + x.Z.length + x.O.length + x.VI.length + x.EI.length

/-- The time of `hitTail`. -/
noncomputable def TailIdx.cost (x : TailIdx) : ℕ :=
  234 * x.cd.enc.length + 17 * (x.A.length + x.Z.length + x.O.length) +
    25 * (x.VI.length + x.EI.length) + 650

/-- Pure precondition of `hitTail`. -/
noncomputable def TailIdx.Pre (w : ℕ) (x : TailIdx) : Prop :=
  x.n ≤ x.cd.s ∧ x.n ≤ x.cd.K ∧
  (∀ u ∈ x.VI, u < x.VS.length) ∧ (∀ u ∈ x.EI, u < x.ES.length) ∧ 1 < 2 ^ w ∧
  x.cyl + x.cd.enc.length < 2 ^ w ∧ x.hp + 7 ≤ x.vq ∧ x.vq + x.mem + x.rem < 2 ^ w

/-- Spec of `hitTail`: the first `n` cycles and radial paths of the cylinder `cd`, then the words
and the header of the next stage, at `vq + 2 |cd.enc|`. -/
noncomputable def tailSpec (w : ℕ) : Spec TailIdx where
  pre := fun x args =>
    ⌜args = [x.cyl, x.cd.enc.length, x.n, x.aP, x.A.length, x.zP, x.Z.length, x.oP, x.O.length,
        x.vS, x.vI, x.VI.length, x.eS, x.eI, x.EI.length, x.vq, x.hp, x.i1] ∧ x.Pre w⌝ *
    Assn.list x.cyl x.cd.enc * Assn.list x.aP x.A * Assn.list x.zP x.Z * Assn.list x.oP x.O *
    Assn.list x.vS x.VS * Assn.list x.vI x.VI * Assn.list x.eS x.ES * Assn.list x.eI x.EI *
    Assn.free x.hp 7 * Assn.free x.vq (x.mem + x.rem)
  post := fun x args v =>
    ⌜args = [x.cyl, x.cd.enc.length, x.n, x.aP, x.A.length, x.zP, x.Z.length, x.oP, x.O.length,
        x.vS, x.vI, x.VI.length, x.eS, x.eI, x.EI.length, x.vq, x.hp, x.i1] ∧
      v = x.vq + 2 * x.cd.enc.length + (stageWords (x.A ++ x.Z) x.O (x.VI.map fun u => x.VS.getD u 0)
        (x.EI.map fun u => x.ES.getD u 0) (x.cd.restrictWords x.n x.n)).length ∧
      v ≤ x.vq + x.mem⌝ *
    Assn.list x.aP x.A * Assn.list x.vS x.VS * Assn.list x.eS x.ES *
    Assn.list x.hp [x.vq + 2 * x.cd.enc.length, (x.A ++ x.Z).length, x.O.length, x.i1, x.VI.length,
      x.EI.length, (x.cd.restrictWords x.n x.n).length] *
    Assn.list (x.vq + 2 * x.cd.enc.length) (stageWords (x.A ++ x.Z) x.O
      (x.VI.map fun u => x.VS.getD u 0) (x.EI.map fun u => x.ES.getD u 0)
      (x.cd.restrictWords x.n x.n)) *
    Assn.free v x.rem * Assn.gc

/-- Logical index of `hitSpec`: a stage `St` with its deletions `Al`, the numbers `p` and `n`, the
first gap radial path `T₀`, the restriction cycle `c`, the letter `ℓ` with its linkage `L`, a bound
`N` on the length of the words of the stage and of the linkage, and the free memory `rem`. -/
structure HitIdx where
  G : Graph
  σ : ℕ
  WD : WorkDisk σ
  t0 : Fin σ
  M : ℕ
  keep : List (List ℕ × List ℕ × List ℕ)
  j : ℕ
  s : ℕ
  a : ℕ
  St : Stage G WD t0 M keep j s a
  Al : List ℕ
  p : ℕ
  n : ℕ
  T₀ : ℕ
  c : ℕ
  ℓ : SurfaceLetter
  L : List Path
  N : ℕ
  rem : ℕ

/-- A bound on the time and memory of Lemma 10.7 at a hit. -/
def hitX (c107 : ℕ × ℕ → ℕ) (p n N : ℕ) : ℕ := c107 (p, n) * (2 * N + n + 1)

/-- The time and memory of `surfHit`. -/
def hitBud (c107 : ℕ × ℕ → ℕ) (cPaste p n N : ℕ) : ℕ :=
  400 * (N + n + hitX c107 p n N + cPaste * (2 * N + hitX c107 p n N + 1)) + 1000

/-- Spec of the hit step (Lemma 10.1, step 4): from a stage and the linkage of a
letter at cycle `c`, write the words and the header of the next stage with `n` cycles and radial
paths. -/
noncomputable def hitSpec (w : ℕ) (D : ℕ → ℕ) (c107 : ℕ × ℕ → ℕ) (cPaste : ℕ) : Spec HitIdx where
  pre := fun x args => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (lk : ℕ) (hp : ℕ),
    ⌜args = [x.p, x.n, x.c, x.ℓ.code, surfaceD D x.p * x.n, x.T₀, aP, x.Al.length, rP,
        x.St.R.words.length, x.St.i₀.1, vP, x.St.emb.vList.length, eP, x.St.emb.eList.length,
        cyP, x.St.cylWords.length, lk, (Transaction.mk x.L).encode.length, hp] ∧
      x.St.IsListed ∧ x.Al.Nodup ∧ x.Al.toFinset = x.St.A ∧
      5 ≤ x.p ∧ ¬ (completeGraph x.p).HasMinor x.G ∧ 10 ≤ x.n ∧ x.M ≤ x.n ∧
      4 * (surfaceD D x.p * x.n) ≤ x.T₀ ∧ x.T₀ + x.n ≤ x.s ∧
      x.c + surfaceD D x.p * x.n + 2 ≤ x.s ∧
      (∃ hc : x.c < x.s, IsRayLinkage x.St.S x.St.P (surfaceWordPairs [x.ℓ]
        (surfaceD D x.p * x.n)) x.L (x.St.T.ringOuter x.St.hRc x.St.arcChoice x.St.hN ⟨x.c, hc⟩)) ∧
      (stageWords x.Al x.St.R.words x.St.emb.vList x.St.emb.eList x.St.cylWords).length ≤ x.N ∧
      (Transaction.mk x.L).encode.length ≤ x.N ∧
      x.s < 2 ^ w ∧ aP + x.Al.length < 2 ^ w ∧ rP + x.St.R.words.length < 2 ^ w ∧
      vP + x.St.emb.vList.length < 2 ^ w ∧ eP + x.St.emb.eList.length < 2 ^ w ∧
      cyP + x.St.cylWords.length < 2 ^ w ∧ lk + (Transaction.mk x.L).encode.length < 2 ^ w ∧
      hp + hitBud c107 cPaste x.p x.n x.N + x.rem < 2 ^ w⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords *
    Assn.list lk (Transaction.mk x.L).encode *
    Assn.free hp (hitBud c107 cPaste x.p x.n x.N + x.rem) *
    $ (hitBud c107 cPaste x.p x.n x.N : ℤ)
  post := fun x args v => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (lk : ℕ) (hp : ℕ)
      (y : ℕ) (St' : Stage x.G x.WD x.t0 x.M x.keep (x.j + 1) x.n (x.a + surfaceD D x.p))
      (Al' : List ℕ),
    ⌜args = [x.p, x.n, x.c, x.ℓ.code, surfaceD D x.p * x.n, x.T₀, aP, x.Al.length, rP,
        x.St.R.words.length, x.St.i₀.1, vP, x.St.emb.vList.length, eP, x.St.emb.eList.length,
        cyP, x.St.cylWords.length, lk, (Transaction.mk x.L).encode.length, hp] ∧
      St'.IsListed ∧ Al'.Nodup ∧ Al'.toFinset = St'.A ∧ hp + 7 ≤ y ∧
      v = y + (stageWords Al' St'.R.words St'.emb.vList St'.emb.eList St'.cylWords).length ∧
      v ≤ hp + hitBud c107 cPaste x.p x.n x.N⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords *
    Assn.list lk (Transaction.mk x.L).encode *
    (hp ↦ y) * (hp + 1 ↦ Al'.length) * (hp + 2 ↦ St'.R.words.length) * (hp + 3 ↦ St'.i₀.1) *
    (hp + 4 ↦ St'.emb.vList.length) * (hp + 5 ↦ St'.emb.eList.length) *
    (hp + 6 ↦ St'.cylWords.length) *
    Assn.list y (stageWords Al' St'.R.words St'.emb.vList St'.emb.eList St'.cylWords) *
    Assn.free v x.rem

private theorem getElem_of_getD {l : List ℕ} {i v : ℕ} (h : l.getD i 0 = v) (hi : i < l.length) :
    l[i] = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

set_option maxHeartbeats 2000000 in
/-- `hitTail` meets `tailSpec`, with time `TailIdx.cost`. -/
theorem hitTail_meets {w : ℕ} {prog : Program} {f restrP asmP : ℕ}
    (hproc : prog.procs[f]? = some (hitTail restrP asmP))
    (hrestr : Meets w prog restrP ((restrictCylSpec w).withCost fun x _ =>
      200 * x.1.enc.length + 300))
    (hasm : Meets w prog asmP ((stageAssembleSpec w).withCost fun x _ => x.cost)) :
    Meets w prog f ((tailSpec w).withCost fun x _ => x.cost) := by
  sep_enter x with hPre
  rcases hPre with ⟨hns, hnK, hVI, hEI, hw, hcyl, hvq, hfit⟩
  dsimp only [TailIdx.mem, TailIdx.cost] at *
  obtain ⟨F_tail, hF_tail⟩ := packBox_mk
      (Assn.list x.aP x.A * Assn.list x.zP x.Z * Assn.list x.oP x.O *
      Assn.list x.vS x.VS * Assn.list x.vI x.VI * Assn.list x.eS x.ES * Assn.list x.eI x.EI *
      Assn.free x.hp 7)
  sep_apply hF_tail
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = 2 * x.cd.enc.length + x.A.length + x.Z.length + x.O.length +
      x.VI.length + x.EI.length + x.rem := ⟨_, rfl⟩
  sep_apply (show Assn.free x.vq (4 * x.cd.enc.length + x.A.length + x.Z.length + x.O.length +
      x.VI.length + x.EI.length + x.rem) = Assn.free x.vq (2 * x.cd.enc.length + R1) by
    congr 1; wr_omega)
  have hrw1 : x.vq + 2 * x.cd.enc.length + R1 < 2 ^ w := by wr_omega
  sep_step from (x.cd, x.n, x.n, R1)
  obtain ⟨ls', hls'⟩ : ∃ ls', x.cd.restrictWords x.n x.n = encParts ls' := ⟨_, rfl⟩
  have hrw0 : (x.cd.restrictWords x.n x.n).getD 0 0 = ls'.length := by rw [hls', encParts_getD_zero]
  have hrwL : (x.cd.restrictWords x.n x.n).getD (ls'.length + 1) 0 =
      (x.cd.restrictWords x.n x.n).length := by
    rw [hls', encParts_getD_start ls' le_rfl, partStart_length]
  have hrwlen : ls'.length + 2 ≤ (x.cd.restrictWords x.n x.n).length := by
    rw [hls', encParts_length]; wr_omega
  sep_step
  have e := hk2.trans (getElem_of_getD hrw0 (by wr_omega)); subst e
  sep_step
  have e := hcl.trans (getElem_of_getD hrwL (by wr_omega)); subst e
  sep_step
  subst hy
  have hcl2 : (x.cd.restrictWords x.n x.n).length ≤ 2 * x.cd.enc.length := by wr_omega
  sep_apply (show Assn.free (x.vq + 2 * x.cd.enc.length) R1 =
      Assn.free (x.vq + 2 * x.cd.enc.length) (x.A.length + x.Z.length + x.O.length + x.VI.length +
        x.EI.length + (x.cd.restrictWords x.n x.n).length) *
      Assn.free (x.vq + 2 * x.cd.enc.length + (x.A.length + x.Z.length + x.O.length + x.VI.length +
        x.EI.length + (x.cd.restrictWords x.n x.n).length)) (R1 - (x.A.length + x.Z.length +
        x.O.length + x.VI.length + x.EI.length + (x.cd.restrictWords x.n x.n).length)) by
    rw [← free_cut _ _ _ _ rfl]; congr 1; wr_omega)
  sep_apply (show Assn.free (x.vq + 2 * x.cd.enc.length + (x.A.length + x.Z.length + x.O.length +
      x.VI.length + x.EI.length + (x.cd.restrictWords x.n x.n).length)) (R1 - (x.A.length +
      x.Z.length + x.O.length + x.VI.length + x.EI.length +
      (x.cd.restrictWords x.n x.n).length)) =
      Assn.free (x.vq + 2 * x.cd.enc.length + x.A.length + x.Z.length + x.O.length + x.VI.length +
        x.EI.length + (x.cd.restrictWords x.n x.n).length) x.rem *
      Assn.free (x.vq + 2 * x.cd.enc.length + x.A.length + x.Z.length + x.O.length + x.VI.length +
        x.EI.length + (x.cd.restrictWords x.n x.n).length + x.rem) (R1 - (x.A.length + x.Z.length +
        x.O.length + x.VI.length + x.EI.length + (x.cd.restrictWords x.n x.n).length) - x.rem) by
    rw [← free_cut _ _ _ _ rfl]; congr 1 <;> wr_omega)
  sep_apply hF_tail.symm
  let AIdx : AsmIdx := ⟨x.A, x.Z, x.O, x.VS, x.VI, x.ES, x.EI, x.cd.restrictWords x.n x.n,
    x.aP, x.zP, x.oP, x.vS, x.vI, x.eS, x.eI, vr, x.vq + 2 * x.cd.enc.length, x.hp, x.i1⟩
  have hAPre : AIdx.Pre w :=
    ⟨hVI, hEI, hw, by dsimp only [AIdx]; wr_omega, by dsimp only [AIdx]; wr_omega⟩
  sep_step from AIdx
  dsimp only [AIdx, AsmIdx.cost] at *
  sep_step
  all_goals first
    | (simp only [stageWords, List.length_append, List.length_map]; wr_omega)
    | (simp only [TailIdx.mem]; wr_omega)

set_option maxHeartbeats 2000000 in
/-- **The hit step** (Lemma 10.1, step 4): `surfHit` meets `hitSpec`. -/
theorem surfHit_meets {w : ℕ} {prog : Program} {f rangeP l107P mapP pasteP tailP : ℕ}
    {D : ℕ → ℕ} {c107 : ℕ × ℕ → ℕ} {cPaste : ℕ}
    (hproc : prog.procs[f]? = some (surfHit rangeP l107P mapP pasteP tailP))
    (hrange : Meets w prog rangeP ((writeRangeSpec w).withCost fun x _ => 16 * x.2 + 12))
    (h107 : Meets w prog l107P (lemma107Spec w D c107))
    (hmap : Meets w prog mapP ((mapThroughSpec w).withCost fun x _ => 25 * x.2.1.length + 12))
    (hpaste : Meets w prog pasteP (cellPasteSpec w cPaste))
    (htail : Meets w prog tailP ((tailSpec w).withCost fun x _ => x.cost)) :
    Meets w prog f (hitSpec w D c107 cPaste) := by
  sep_enter x with
    hLst hAnd hAeq hp5 hKp hn hMn hT₀ hT₀n hc hLex hsz hlk hsw haP hrP hvP heP hcyP hlkw hhp
  generalize hQ : (fun (o : Outcome) (_ : Regs) => (hitSpec w D c107 cPaste).post x
      [x.p, x.n, x.c, x.ℓ.code, surfaceD D x.p * x.n, x.T₀, aP, x.Al.length, rP,
        x.St.R.words.length, x.St.i₀.1, vP, x.St.emb.vList.length, eP, x.St.emb.eList.length,
        cyP, x.St.cylWords.length, lk, (Transaction.mk x.L).encode.length, hp] o.value) = Q_post
  obtain ⟨hcs, hL⟩ := hLex
  obtain ⟨X, hX⟩ : ∃ X, hitX c107 x.p x.n x.N = X := ⟨_, rfl⟩
  obtain ⟨bud, hbud⟩ : ∃ b, hitBud c107 cPaste x.p x.n x.N = b := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ P, cPaste * (2 * x.N + X + 1) = P := ⟨_, rfl⟩
  have hbudX : bud = 400 * (x.N + x.n + X + Pb) + 1000 := by rw [← hbud, ← hPb, ← hX]; rfl
  rw [hbud] at hhp ⊢
  have hswl : (stageWords x.Al x.St.R.words x.St.emb.vList x.St.emb.eList x.St.cylWords).length =
      x.Al.length + x.St.R.words.length + x.St.emb.vList.length + x.St.emb.eList.length +
        x.St.cylWords.length := by simp [stageWords]; wr_omega
  rw [hswl] at hsz
  obtain ⟨K107, hK107⟩ : ∃ K, c107 (x.p, x.n) * (x.St.cylWords.length +
      (Transaction.mk x.L).encode.length + x.n + 1) = K := ⟨_, rfl⟩
  have hK107X : K107 ≤ X := by
    rw [← hK107, ← hX, hitX]
    exact Nat.mul_le_mul_left _ (by wr_omega)
  obtain ⟨F_ro1, hF_ro1⟩ := packBox_mk
      (Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
      Assn.list eP x.St.emb.eList)
  sep_apply hF_ro1
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = bud + x.rem - (7 + x.n + K107) := ⟨_, rfl⟩
  have hfree : Assn.free hp (bud + x.rem) =
      Assn.free hp 7 * (Assn.free (hp + 7) x.n * Assn.free (hp + 7 + x.n) (K107 + R1)) := by
    conv_lhs => rw [show bud + x.rem = 7 + (x.n + (K107 + R1)) by wr_omega]
    rw [free_cut hp 7 _ (hp + 7) rfl, free_cut (hp + 7) x.n _ (hp + 7 + x.n) rfl]
  sep_apply hfree
  sep_step
  sep_step from (x.T₀, x.n)
  sep_step
  subst hh8
  obtain ⟨I107, hI107⟩ : ∃ y,
      y = x.St.idx107 x.p x.n x.T₀ x.c hT₀n x.ℓ (surfaceD D x.p * x.n) x.L R1 := ⟨_, rfl⟩
  have hI107_cyl : I107.cylEnc = x.St.cylWords := by rw [hI107]; rfl
  have hI107_lk : I107.linkEnc = (Transaction.mk x.L).encode := by rw [hI107]; rfl
  have hI107_gap : I107.gapEnc = List.range' x.T₀ x.n := by rw [hI107, range'_eq_ofFn]; rfl
  have hI107_n : I107.n = x.n := by rw [hI107]; rfl
  have hI107_rem : I107.rem = R1 := by rw [hI107]; rfl
  have hI107_p : I107.p = x.p := by rw [hI107]; rfl
  have hI107_c : I107.c = x.c := by rw [hI107]; rfl
  have hI107_ℓ : I107.ℓ = x.ℓ := by rw [hI107]; rfl
  have hI107_code : x.ℓ.code = I107.ℓ.code := by rw [hI107_ℓ]
  have hI107_r : I107.r = surfaceD D x.p * x.n := by rw [hI107]; rfl
  have hpre107 := hI107.symm ▸ Stage.idx107_pre (D := D) x.St hp5 hKp hn hT₀ hT₀n hc hL R1
  have hcost107 : lemma107Cost c107 I107 = K107 := by rw [hI107]; exact hK107
  rw [← hI107_cyl, ← hI107_lk, ← hI107_gap, ← hcost107, ← hI107_rem]
  have hcylw : cyP + I107.cylEnc.length < 2 ^ w := by rw [hI107_cyl]; exact hcyP
  have hlinkw : lk + I107.linkEnc.length < 2 ^ w := by rw [hI107_lk]; exact hlkw
  have hgapw : hp + 7 + I107.n < 2 ^ w := by rw [hI107_n]; wr_omega
  have hfit107 : hp + 7 + x.n + lemma107Cost c107 I107 + I107.rem < 2 ^ w := by
    rw [hcost107, hI107_rem]; wr_omega
  sep_step from I107 with _ _ _ _ _ h107_o h107_ov h107_v h107_ans
  rw [hcost107] at h107_v
  rw [hI107_cyl, hI107_lk, hI107_rem]
  clear hpre107 hfit107 hcylw hlinkw hgapw hfree hI107_n hI107_p hI107_c hI107_ℓ hI107_r hI107_gap
    hI107_cyl hI107_lk hI107_rem hI107_code hcyP hlkw hlk hsw hswl hK107 hX
  obtain ⟨Zl, B, vE, eE, cd, hout, hns, hnK, hZl, hvE, heE, hZnd, hpre, hans⟩ :=
    Stage.hitStep x.St hLst hn hMn hT₀ hT₀n hc hL (hI107 ▸ h107_ans)
  clear hLst hp5 hKp hMn hT₀ hT₀n hc hcs hL h107_ans hI107
  subst hout
  sep_apply list_lemma107Words_part1 outPtr Zl B vE eE cd.enc
  have h107len := congrArg List.length (lemma107Words_eq Zl B vE eE cd.enc)
  simp only [List.length_append, List.length_cons, List.length_nil] at h107len
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hs1 hs2 hs3 hs4 hs5
  subst hs1 hs2 hs3 hs4 hs5
  have hB1 := Rendition.encode_length_pos B
  sep_step
  sep_step
  have hbcB : bc = B.center := hbc.trans (by
    rw [← List.getD_eq_getElem _ 0]; exact Rendition.encode_getD_last B)
  subst hbcB
  have e : zL = Zl.length := by wr_omega
  subst e
  sep_apply drop_gc (Assn.list (hp + 7) I107.gapEnc * (hp + 7 + x.n ↦ outPtr) *
    (hp + 7 + x.n + 1 ↦ (lemma107Words Zl B vE eE cd.enc).length) *
    Assn.block (hp + 7 + x.n + 2) (outPtr - (hp + 7 + x.n + 2)) *
    Assn.list outPtr [5, 7, 7 + Zl.length, 7 + Zl.length + B.encode.length,
      7 + Zl.length + B.encode.length + vE.length,
      7 + Zl.length + B.encode.length + vE.length + eE.length,
      7 + Zl.length + B.encode.length + vE.length + eE.length + cd.enc.length] *
    Assn.block (outPtr + (lemma107Words Zl B vE eE cd.enc).length)
      (v8 - (outPtr + (lemma107Words Zl B vE eE cd.enc).length)))
  -- the deletions of Lemma 10.7, moved into `G`
  have hout107 : (lemma107Words Zl B vE eE cd.enc).length ≤ K107 := by wr_omega
  obtain ⟨KP, hKP⟩ : ∃ k, (x.St.pasteIdx Zl B 0).cost cPaste = k := ⟨_, rfl⟩
  have hKPeq : ∀ r, (x.St.pasteIdx Zl B r).cost cPaste = KP := fun r => hKP
  have hKPle : KP ≤ Pb := by
    have hlb := x.St.pasteIdx_labBound_le Zl B 0 hAnd hAeq
    rw [← hKP, ← hPb, CellPasteIdx.cost]
    apply Nat.mul_le_mul_left
    simp only [Stage.pasteIdx, List.length_map] at hlb ⊢
    wr_omega
  clear hPb hKP
  obtain ⟨R2, hR2⟩ : ∃ R2, R2 = R1 - (Zl.length + KP) := ⟨_, rfl⟩
  have hfree2 : Assn.free v8 R1 =
      Assn.list v8 (List.replicate Zl.length 0) * Assn.free (v8 + Zl.length) (KP + R2) := by
    rw [show R1 = Zl.length + (KP + R2) by wr_omega, free_cut v8 Zl.length _ (v8 + Zl.length) rfl]
    rfl
  sep_apply hfree2
  sep_apply hF_ro1.symm
  have hZlt : ∀ u ∈ Zl, u < x.St.emb.vList.length := fun u hu => by
    rw [SocietyEmbed.vList_length]; exact (hZl u hu).1
  sep_step from (x.St.emb.vList, Zl, List.replicate Zl.length 0)
  sep_step
  subst hhq
  obtain ⟨PI, hPI⟩ : ∃ y, y = x.St.pasteIdx Zl B R2 := ⟨_, rfl⟩
  have hPI_R : PI.R.words = x.St.R.words := by rw [hPI]; rfl
  have hPI_i0 : PI.i₀ = x.St.i₀.1 := by rw [hPI]; rfl
  have hPI_Z : PI.Z = Zl.map (fun u => x.St.emb.vList.getD u 0) := by rw [hPI]; rfl
  have hPI_B : PI.B = B := by rw [hPI]; rfl
  have hPI_vE : PI.vEmb = x.St.emb.vList := by rw [hPI]; rfl
  have hPI_eE : PI.eEmb = x.St.emb.eList := by rw [hPI]; rfl
  have hPI_rem : PI.rem = R2 := by rw [hPI]; rfl
  have hPI_cost : PI.cost cPaste = KP := by rw [hPI]; exact hKPeq R2
  have hZlen : Zl.length = PI.Z.length := by rw [hPI_Z, List.length_map]
  have hBlen : 7 + Zl.length + B.encode.length - (7 + Zl.length) = PI.B.encode.length := by
    rw [hPI_B]; wr_omega
  have hzw : v8 + PI.Z.length < 2 ^ w := by rw [← hZlen]; wr_omega
  have hbw : outPtr + (7 + Zl.length) + PI.B.encode.length < 2 ^ w := by rw [hPI_B]; wr_omega
  have hpw : v8 + Zl.length + PI.cost cPaste + PI.rem < 2 ^ w := by
    rw [hPI_cost, hPI_rem]; wr_omega
  have hpreP := hPI.symm ▸ hpre R2
  have hrPw : rP + PI.R.words.length < 2 ^ w := by rw [hPI_R]; exact hrP
  have hvPw : vP + PI.vEmb.length < 2 ^ w := by rw [hPI_vE]; exact hvP
  have hePw : eP + PI.eEmb.length < 2 ^ w := by rw [hPI_eE]; exact heP
  rw [← hPI_Z, ← hPI_R, ← hPI_vE, ← hPI_eE, ← hPI_B, ← hPI_cost, ← hPI_rem]
  sep_step from PI with _ _ _ hP_o hP_ov hP_v hP_ans
  rw [hPI_cost] at hP_v
  rw [hPI_R, hPI_vE, hPI_eE, hPI_B, hPI_rem]
  obtain ⟨St', hLst', hRw', hA', hvl', hel', hcw', hi0'⟩ := hans R2 out (hPI ▸ hP_ans)
  clear hpreP hrPw hvPw hePw hzw hbw hpw hBlen hZlt hPI_R hPI_i0 hPI_B hPI_vE hPI_eE hPI_rem
    hpre hans hP_ans hfree2 hF_ro1 hKPeq haP hvP heP
  sep_step
  sep_step
  sep_apply drop_gc (Assn.list (outPtr + 7) Zl *
    Assn.list (outPtr + (7 + Zl.length)) B.encode *
    (v8 + Zl.length ↦ outPtr_1) * (v8 + Zl.length + 1 ↦ out.length) *
    Assn.block (v8 + Zl.length + 2) (outPtr_1 - (v8 + Zl.length + 2)) *
    Assn.block (outPtr_1 + out.length) (vq - (outPtr_1 + out.length)))
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hcylw : outPtr + (7 + Zl.length + B.encode.length + vE.length + eE.length) +
      cd.enc.length < 2 ^ w := by wr_omega
  have houtKP : out.length ≤ KP := by wr_omega
  have hZm : PI.Z.length = Zl.length := hZlen.symm
  have hs32 : 7 + Zl.length + B.encode.length + vE.length - (7 + Zl.length + B.encode.length) =
      vE.length := by wr_omega
  have hs43 : 7 + Zl.length + B.encode.length + vE.length + eE.length -
      (7 + Zl.length + B.encode.length + vE.length) = eE.length := by wr_omega
  have hs54 : 7 + Zl.length + B.encode.length + vE.length + eE.length + cd.enc.length -
      (7 + Zl.length + B.encode.length + vE.length + eE.length) = cd.enc.length := by wr_omega
  have hvEb : ∀ u ∈ vE, u < x.St.emb.vList.length := fun u hu => by
    rw [SocietyEmbed.vList_length]; exact hvE u hu
  have heEb : ∀ u ∈ eE, u < x.St.emb.eList.length := fun u hu => by
    rw [SocietyEmbed.eList_length]; exact heE u hu
  -- the header of the next stage
  have hRl := SurfaceRendition.words_length x.St.R
  sep_step
  have e := hfc.trans (getElem_of_getD (SurfaceRendition.words_getD_zero x.St.R) (by wr_omega))
  subst e
  sep_step
  have e := hnc.trans (getElem_of_getD (SurfaceRendition.words_getD_cells x.St.R) (by wr_omega))
  subst e
  have hi1 : x.St.R.cells.length - 1 + B.center < 2 ^ w := by
    have h1 := St'.i₀.isLt
    have h2 := SurfaceRendition.cells_length_le St'.R
    rw [hRw'] at h2
    wr_omega
  sep_apply list_lemma107Words_part2 outPtr (7 + Zl.length + B.encode.length) vE eE cd.enc
  -- the cut of the cylinder and the words of the next stage
  let TIdx : TailIdx := ⟨cd, x.n, x.Al, PI.Z, out, x.St.emb.vList, vE, x.St.emb.eList, eE,
    outPtr + (7 + Zl.length + B.encode.length + vE.length + eE.length), aP, v8, outPtr_1,
    vP, outPtr + (7 + Zl.length + B.encode.length), eP,
    outPtr + (7 + Zl.length + B.encode.length + vE.length), vq, hp,
    x.St.R.cells.length - 1 + B.center, x.rem⟩
  obtain ⟨Tm, hTm⟩ : ∃ t, TIdx.mem = t := ⟨_, rfl⟩
  have hTmE : Tm = 4 * cd.enc.length + x.Al.length + Zl.length + out.length + vE.length +
      eE.length := by rw [← hTm, ← hZm]; rfl
  obtain ⟨Tc, hTc⟩ : ∃ t, TIdx.cost = t := ⟨_, rfl⟩
  have hTcE : Tc = 234 * cd.enc.length + 17 * (x.Al.length + Zl.length + out.length) +
      25 * (vE.length + eE.length) + 650 := by rw [← hTc, ← hZm]; rfl
  sep_apply (show Assn.free vq R2 =
      Assn.free vq (TIdx.mem + x.rem) * Assn.free (vq + (Tm + x.rem)) (R2 - (Tm + x.rem)) by
    rw [hTm, ← free_cut _ _ _ _ rfl]; congr 1; wr_omega)
  have hc107i : ((lemma107Cost c107 I107 : ℕ) : ℤ) = K107 := by rw [hcost107]
  have hcPi : ((PI.cost cPaste : ℕ) : ℤ) = KP := by rw [hPI_cost]
  have hTPre : TIdx.Pre w :=
    ⟨hns, hnK, hvEb, heEb, hw1, hcylw, by dsimp only [TIdx]; wr_omega,
      by dsimp only [TIdx]; rw [hTm]; wr_omega⟩
  clear hRl hfc hnc hrP hvE heE hbc hB1 hns hnK
  sep_step from TIdx
  rw [hTc]
  dsimp only [TIdx] at *
  have hvle : v ≤ vq + Tm := by wr_omega
  clear hcylw hs32 hs43 hs54 hvEb heEb hi1
  sep_apply list_seven hp (vq + 2 * cd.enc.length) (x.Al ++ PI.Z).length out.length
    (x.St.R.cells.length - 1 + B.center) vE.length eE.length (cd.restrictWords x.n x.n).length
  have hvlen : St'.emb.vList.length = vE.length := by rw [hvl', List.length_map]
  have helen : St'.emb.eList.length = eE.length := by rw [hel', List.length_map]
  have hnd : (x.Al ++ PI.Z).Nodup := by
    rw [hPI]; exact Stage.nodup_append_moved x.St hAnd hAeq hZnd hZl
  have hfin : (x.Al ++ PI.Z).toFinset = St'.A := by
    rw [hPI, hA', ← hAeq, List.toFinset_append]; rfl
  rw [← hRw', ← hvl', ← hel', ← hcw'] at hv
  rw [← hRw', ← hvl', ← hel', ← hcw', ← hi0', ← hvlen, ← helen]
  have hy7 : hp + 7 ≤ vq + 2 * cd.enc.length := by wr_omega
  have hvb : v ≤ hp + hitBud c107 cPaste x.p x.n x.N := by rw [hbud]; wr_omega
  have hob : outPtr + (7 + Zl.length + B.encode.length) < 2 ^ w := by wr_omega
  have hcr : 16 * x.n + 12 + K107 + (25 * Zl.length + 12) + KP + Tc + 300 ≤ bud := by wr_omega
  clear * - hQ hLst' hnd hfin hv hy7 hvb hob hcr hc107i hcPi hbud
  subst hQ
  sep_step

end MinorDecomp
