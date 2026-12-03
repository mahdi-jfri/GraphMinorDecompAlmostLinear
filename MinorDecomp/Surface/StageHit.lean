module

public import MinorDecomp.Surface.StageSteps
import WordRAM.Sep.Tactic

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

/-- Spec of `stageAssemble`: the words of a stage from its parts, and its header at `hp`. -/
def stageAssembleSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (A, Z, O, VS, VI, ES, EI, C) args =>
    ⨆ (aP : ℕ) (zP : ℕ) (oP : ℕ) (vS : ℕ) (vI : ℕ) (eS : ℕ) (eI : ℕ) (cP : ℕ) (y : ℕ) (hp : ℕ)
      (i1 : ℕ),
    ⌜args = [aP, A.length, zP, Z.length, oP, O.length, vS, vI, VI.length, eS, eI, EI.length,
        cP, C.length, y, hp, i1] ∧ (∀ x ∈ VI, x < VS.length) ∧ (∀ x ∈ EI, x < ES.length) ∧
      1 < 2 ^ w ∧ hp + 7 ≤ y ∧
      y + A.length + Z.length + O.length + VI.length + EI.length + C.length < 2 ^ w⌝ *
    Assn.list aP A * Assn.list zP Z * Assn.list oP O * Assn.list vS VS * Assn.list vI VI *
    Assn.list eS ES * Assn.list eI EI * Assn.list cP C *
    (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) * (hp + 5 ↦ 0) *
    (hp + 6 ↦ 0) *
    Assn.free y (A.length + Z.length + O.length + VI.length + EI.length + C.length)
  post := fun (A, Z, O, VS, VI, ES, EI, C) args v =>
    ⨆ (aP : ℕ) (zP : ℕ) (oP : ℕ) (vS : ℕ) (vI : ℕ) (eS : ℕ) (eI : ℕ) (cP : ℕ) (y : ℕ) (hp : ℕ)
      (i1 : ℕ),
    ⌜args = [aP, A.length, zP, Z.length, oP, O.length, vS, vI, VI.length, eS, eI, EI.length,
        cP, C.length, y, hp, i1] ∧
      v = y + A.length + Z.length + O.length + VI.length + EI.length + C.length⌝ *
    Assn.list aP A * Assn.list zP Z * Assn.list oP O * Assn.list vS VS * Assn.list vI VI *
    Assn.list eS ES * Assn.list eI EI * Assn.list cP C *
    (hp ↦ y) * (hp + 1 ↦ (A ++ Z).length) * (hp + 2 ↦ O.length) * (hp + 3 ↦ i1) *
    (hp + 4 ↦ VI.length) * (hp + 5 ↦ EI.length) * (hp + 6 ↦ C.length) *
    Assn.list y (stageWords (A ++ Z) O (VI.map fun x => VS.getD x 0)
      (EI.map fun x => ES.getD x 0) C)

private theorem free_cut0 (h n r h' : ℕ) (e : h + n = h') :
    Assn.free h (n + r) = Assn.free h n * Assn.free h' r := by
  subst e; exact Assn.free_add' h n r

set_option maxHeartbeats 1000000 in
/-- `stageAssemble` meets `stageAssembleSpec` with time `17` per copied word and `25` per
mapped word. -/
theorem stageAssemble_meets {w : ℕ} {prog : Program} {f mapP copyP : ℕ}
    (hproc : prog.procs[f]? = some (stageAssemble mapP copyP))
    (hmap : Meets w prog mapP ((mapThroughSpec w).withCost fun x _ => 25 * x.2.1.length + 12))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w prog f ((stageAssembleSpec w).withCost fun x _ =>
      17 * (x.1.length + x.2.1.length + x.2.2.1.length + x.2.2.2.2.2.2.2.length) +
      25 * (x.2.2.2.2.1.length + x.2.2.2.2.2.2.1.length) + 300) := by
  sep_enter ⟨A, Z, O, VS, VI, ES, EI, C⟩ with hVI hEI hw hhy hyw
  have hfree : Assn.free y (A.length + Z.length + O.length + VI.length + EI.length + C.length) =
      Assn.list y (List.replicate A.length 0) *
      (Assn.list (y + A.length) (List.replicate Z.length 0) *
      (Assn.list (y + A.length + Z.length) (List.replicate O.length 0) *
      (Assn.list (y + A.length + Z.length + O.length) (List.replicate VI.length 0) *
      (Assn.list (y + A.length + Z.length + O.length + VI.length) (List.replicate EI.length 0) *
      Assn.list (y + A.length + Z.length + O.length + VI.length + EI.length)
        (List.replicate C.length 0))))) := by
    rw [show A.length + Z.length + O.length + VI.length + EI.length + C.length =
      A.length + (Z.length + (O.length + (VI.length + (EI.length + (C.length + 0))))) by wr_omega,
      free_cut0 _ A.length _ _ rfl, free_cut0 _ Z.length _ _ rfl, free_cut0 _ O.length _ _ rfl,
      free_cut0 _ VI.length _ _ rfl, free_cut0 _ EI.length _ _ rfl,
      free_cut0 _ C.length _ _ rfl, Assn.free_zero, mul_one]
    rfl
  sep_apply hfree
  have hr1 : (List.replicate A.length 0).length = A.length := List.length_replicate
  have hr2 : (List.replicate Z.length 0).length = Z.length := List.length_replicate
  have hr3 : (List.replicate O.length 0).length = O.length := List.length_replicate
  have hr4 : (List.replicate VI.length 0).length = VI.length := List.length_replicate
  have hr5 : (List.replicate EI.length 0).length = EI.length := List.length_replicate
  have hr6 : (List.replicate C.length 0).length = C.length := List.length_replicate
  sep_step from (A, List.replicate A.length 0)
  sep_step from (Z, List.replicate Z.length 0)
  sep_step from (O, List.replicate O.length 0)
  sep_step from (VS, VI, List.replicate VI.length 0)
  sep_step from (ES, EI, List.replicate EI.length 0)
  sep_step from (C, List.replicate C.length 0)
  sep_apply (show Assn.list y A * (Assn.list (y + A.length) Z *
      (Assn.list (y + A.length + Z.length) O *
      (Assn.list (y + A.length + Z.length + O.length) (VI.map fun x => VS.getD x 0) *
      (Assn.list (y + A.length + Z.length + O.length + VI.length)
        (EI.map fun x => ES.getD x 0) *
      Assn.list (y + A.length + Z.length + O.length + VI.length + EI.length) C)))) =
      Assn.list y (stageWords (A ++ Z) O (VI.map fun x => VS.getD x 0)
        (EI.map fun x => ES.getD x 0) C) by
    simp only [stageWords, List.append_assoc, Assn.list_append, List.length_map, Nat.add_assoc])
  have hAZ : A.length + Z.length = (A ++ Z).length := (List.length_append).symm
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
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
keep, the lists `A`, `Z` and `O`, the lists `VS` and `ES` with the positions `VI` and `EI`, and the
free memory `rem`. -/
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
  rem : ℕ

/-- The memory of `hitTail`: twice the cylinder for the cut, and the words of the next stage. -/
noncomputable def TailIdx.mem (x : TailIdx) : ℕ :=
  4 * x.cd.enc.length + x.A.length + x.Z.length + x.O.length + x.VI.length + x.EI.length

/-- The time of `hitTail`. -/
noncomputable def TailIdx.cost (x : TailIdx) : ℕ :=
  234 * x.cd.enc.length + 17 * (x.A.length + x.Z.length + x.O.length) +
    25 * (x.VI.length + x.EI.length) + 650

/-- Spec of `hitTail`: the first `n` cycles and radial paths of the cylinder `cd`, then the words
and the header of the next stage, at `vq + 2 |cd.enc|`. -/
noncomputable def tailSpec (w : ℕ) : Spec TailIdx where
  pre := fun x args => ⨆ (cyl : ℕ) (aP : ℕ) (zP : ℕ) (oP : ℕ) (vS : ℕ) (vI : ℕ) (eS : ℕ)
      (eI : ℕ) (vq : ℕ) (hp : ℕ) (i1 : ℕ),
    ⌜args = [cyl, x.cd.enc.length, x.n, aP, x.A.length, zP, x.Z.length, oP, x.O.length, vS, vI,
        x.VI.length, eS, eI, x.EI.length, vq, hp, i1] ∧ x.n ≤ x.cd.s ∧ x.n ≤ x.cd.K ∧
      (∀ u ∈ x.VI, u < x.VS.length) ∧ (∀ u ∈ x.EI, u < x.ES.length) ∧ 1 < 2 ^ w ∧
      cyl + x.cd.enc.length < 2 ^ w ∧ hp + 7 ≤ vq ∧ vq + x.mem + x.rem < 2 ^ w⌝ *
    Assn.list cyl x.cd.enc * Assn.list aP x.A * Assn.list zP x.Z * Assn.list oP x.O *
    Assn.list vS x.VS * Assn.list vI x.VI * Assn.list eS x.ES * Assn.list eI x.EI *
    (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) * (hp + 5 ↦ 0) *
    (hp + 6 ↦ 0) * Assn.free vq (x.mem + x.rem)
  post := fun x args v => ⨆ (cyl : ℕ) (aP : ℕ) (zP : ℕ) (oP : ℕ) (vS : ℕ) (vI : ℕ) (eS : ℕ)
      (eI : ℕ) (vq : ℕ) (hp : ℕ) (i1 : ℕ),
    ⌜args = [cyl, x.cd.enc.length, x.n, aP, x.A.length, zP, x.Z.length, oP, x.O.length, vS, vI,
        x.VI.length, eS, eI, x.EI.length, vq, hp, i1] ∧
      v = vq + 2 * x.cd.enc.length + (stageWords (x.A ++ x.Z) x.O (x.VI.map fun u => x.VS.getD u 0)
        (x.EI.map fun u => x.ES.getD u 0) (x.cd.restrictWords x.n x.n)).length ∧
      v ≤ vq + x.mem⌝ *
    Assn.list cyl x.cd.enc * Assn.list aP x.A * Assn.list zP x.Z * Assn.list oP x.O *
    Assn.list vS x.VS * Assn.list vI x.VI * Assn.list eS x.ES * Assn.list eI x.EI *
    (hp ↦ vq + 2 * x.cd.enc.length) * (hp + 1 ↦ (x.A ++ x.Z).length) * (hp + 2 ↦ x.O.length) *
    (hp + 3 ↦ i1) * (hp + 4 ↦ x.VI.length) * (hp + 5 ↦ x.EI.length) *
    (hp + 6 ↦ (x.cd.restrictWords x.n x.n).length) *
    Assn.list (vq + 2 * x.cd.enc.length) (stageWords (x.A ++ x.Z) x.O
      (x.VI.map fun u => x.VS.getD u 0) (x.EI.map fun u => x.ES.getD u 0)
      (x.cd.restrictWords x.n x.n)) *
    Assn.free v x.rem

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

private theorem free_cut (h n r h' : ℕ) (e : h + n = h') :
    Assn.free h (n + r) = Assn.free h n * Assn.free h' r := by
  subst e; exact Assn.free_add' h n r

private theorem free_one (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]

local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

set_option maxHeartbeats 2000000 in
/-- `hitTail` meets `tailSpec`, with time `TailIdx.cost`. -/
theorem hitTail_meets {w : ℕ} {prog : Program} {f restrP asmP : ℕ}
    (hproc : prog.procs[f]? = some (hitTail restrP asmP))
    (hrestr : Meets w prog restrP ((restrictCylSpec w).withCost fun x _ =>
      200 * x.1.enc.length + 300))
    (hasm : Meets w prog asmP ((stageAssembleSpec w).withCost fun x _ =>
      17 * (x.1.length + x.2.1.length + x.2.2.1.length + x.2.2.2.2.2.2.2.length) +
      25 * (x.2.2.2.2.1.length + x.2.2.2.2.2.2.1.length) + 300)) :
    Meets w prog f ((tailSpec w).withCost fun x _ => x.cost) := by
  sep_enter ⟨cd, n, A, Z, O, VS, VI, ES, EI, rem⟩ with hns hnK hVI hEI hw hcyl hvq hfit
  try dsimp only [TailIdx.mem, TailIdx.cost] at *
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = 2 * cd.enc.length + A.length + Z.length + O.length +
      VI.length + EI.length + rem := ⟨_, rfl⟩
  sep_apply (show Assn.free vq (4 * cd.enc.length + A.length + Z.length + O.length + VI.length +
      EI.length + rem) = Assn.free vq (2 * cd.enc.length + R1) by congr 1; wr_omega)
  have hrw1 : vq + 2 * cd.enc.length + R1 < 2 ^ w := by wr_omega
  sep_step from (cd, n, n, R1)
  obtain ⟨ls', hls'⟩ : ∃ ls', cd.restrictWords n n = encParts ls' := ⟨_, rfl⟩
  have hrw0 : (cd.restrictWords n n).getD 0 0 = ls'.length := by rw [hls', encParts_getD_zero]
  have hrwL : (cd.restrictWords n n).getD (ls'.length + 1) 0 =
      (cd.restrictWords n n).length := by
    rw [hls', encParts_getD_start ls' le_rfl, partStart_length]
  have hrwlen : ls'.length + 2 ≤ (cd.restrictWords n n).length := by
    rw [hls', encParts_length]; wr_omega
  sep_step
  have e := hk2.trans (getElem_of_getD hrw0 (by wr_omega)); subst e
  sep_step
  have e := hcl.trans (getElem_of_getD hrwL (by wr_omega)); subst e
  sep_step
  try subst hy
  have hcl2 : (cd.restrictWords n n).length ≤ 2 * cd.enc.length := by wr_omega
  sep_apply (show Assn.free (vq + 2 * cd.enc.length) R1 =
      Assn.free (vq + 2 * cd.enc.length) (A.length + Z.length + O.length + VI.length +
        EI.length + (cd.restrictWords n n).length) *
      Assn.free (vq + 2 * cd.enc.length + (A.length + Z.length + O.length + VI.length +
        EI.length + (cd.restrictWords n n).length)) (R1 - (A.length + Z.length + O.length +
        VI.length + EI.length + (cd.restrictWords n n).length)) by
    rw [← free_cut _ _ _ _ rfl]; congr 1; wr_omega)
  sep_apply (show Assn.free (vq + 2 * cd.enc.length + (A.length + Z.length + O.length +
      VI.length + EI.length + (cd.restrictWords n n).length)) (R1 - (A.length + Z.length +
      O.length + VI.length + EI.length + (cd.restrictWords n n).length)) =
      Assn.free (vq + 2 * cd.enc.length + A.length + Z.length + O.length + VI.length +
        EI.length + (cd.restrictWords n n).length) rem *
      Assn.free (vq + 2 * cd.enc.length + A.length + Z.length + O.length + VI.length +
        EI.length + (cd.restrictWords n n).length + rem) (R1 - (A.length + Z.length +
        O.length + VI.length + EI.length + (cd.restrictWords n n).length) - rem) by
    rw [← free_cut _ _ _ _ rfl]; congr 1 <;> wr_omega)
  have hyw : vq + 2 * cd.enc.length + A.length + Z.length + O.length + VI.length + EI.length +
      (cd.restrictWords n n).length < 2 ^ w := by wr_omega
  have hy7 : hp + 7 ≤ vq + 2 * cd.enc.length := by wr_omega
  sep_step from (A, Z, O, VS, VI, ES, EI, cd.restrictWords n n)
  sep_step
  all_goals first
    | wr_omega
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
  sep_enter ⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, p, n, T₀, c, ℓ, L, N, rem⟩ with
    hLst hAnd hAeq hp5 hKp hn hMn hT₀ hT₀n hc hLex hsz hlk hsw haP hrP hvP heP hcyP hlkw hhp
  obtain ⟨hcs, hL⟩ := hLex
  obtain ⟨X, hX⟩ : ∃ X, hitX c107 p n N = X := ⟨_, rfl⟩
  obtain ⟨bud, hbud⟩ : ∃ b, hitBud c107 cPaste p n N = b := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ P, cPaste * (2 * N + X + 1) = P := ⟨_, rfl⟩
  have hbudX : bud = 400 * (N + n + X + Pb) + 1000 := by rw [← hbud, ← hPb, ← hX]; rfl
  rw [hbud] at hhp ⊢
  have hswl : (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length =
      Al.length + St.R.words.length + St.emb.vList.length + St.emb.eList.length +
        St.cylWords.length := by simp [stageWords]; wr_omega
  rw [hswl] at hsz
  obtain ⟨K107, hK107⟩ : ∃ K, c107 (p, n) * (St.cylWords.length +
      (Transaction.mk L).encode.length + n + 1) = K := ⟨_, rfl⟩
  have hK107X : K107 ≤ X := by
    rw [← hK107, ← hX, hitX]
    exact Nat.mul_le_mul_left _ (by wr_omega)
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = bud + rem - (7 + n + K107) := ⟨_, rfl⟩
  have hfree : Assn.free hp (bud + rem) = (hp ↦ 0) * ((hp + 1 ↦ 0) * ((hp + 2 ↦ 0) *
      ((hp + 3 ↦ 0) * ((hp + 4 ↦ 0) * ((hp + 5 ↦ 0) * ((hp + 6 ↦ 0) *
      (Assn.free (hp + 7) n * Assn.free (hp + 7 + n) (K107 + R1)))))))) := by
    conv_lhs => rw [show bud + rem = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (n + (K107 + R1)))))))) by
      wr_omega]
    rw [free_cut hp 1 _ (hp + 1) rfl, free_cut (hp + 1) 1 _ (hp + 2) (by wr_omega),
      free_cut (hp + 2) 1 _ (hp + 3) (by wr_omega), free_cut (hp + 3) 1 _ (hp + 4) (by wr_omega),
      free_cut (hp + 4) 1 _ (hp + 5) (by wr_omega), free_cut (hp + 5) 1 _ (hp + 6) (by wr_omega),
      free_cut (hp + 6) 1 _ (hp + 7) (by wr_omega), free_cut (hp + 7) n _ (hp + 7 + n) rfl,
      free_one, free_one, free_one, free_one, free_one, free_one, free_one]
  sep_apply hfree
  sep_step
  sep_step from (T₀, n)
  sep_step
  subst hh8
  have hgap : Assn.list (hp + 7) (List.range' T₀ n) = Assn.list (hp + 7)
      (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1).gapEnc := by
    rw [range'_eq_ofFn]; rfl
  sep_apply hgap
  have hpre107 := Stage.idx107_pre (D := D) St hp5 hKp hn hT₀ hT₀n hc hL R1
  have hcost107 : lemma107Cost c107 (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1) = K107 := hK107
  sep_apply (show Assn.free (hp + 7 + n) (K107 + R1) = Assn.free (hp + 7 + n)
      (lemma107Cost c107 (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1) +
        (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1).rem) by rw [hcost107]; rfl)
  have hcylw : cyP + (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1).cylEnc.length < 2 ^ w :=
    hcyP
  -- bounds for the link and gap arrays passed to Lemma 10.7
  have hlinkw : lk + (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1).linkEnc.length < 2 ^ w :=
    hlkw
  have hgapw : hp + 7 + (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1).n < 2 ^ w := by
    show hp + 7 + n < 2 ^ w; wr_omega
  have hfit107 : hp + 7 + n + lemma107Cost c107 (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1) +
      (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1).rem < 2 ^ w := by
    rw [hcost107]; show hp + 7 + n + K107 + R1 < 2 ^ w; wr_omega
  sep_step from (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1)
  rw [hcost107] at h_9
  clear hpre107 hfit107 hcylw hgap hfree
  obtain ⟨Zl, B, vE, eE, cd, hout, hns, hnK, hZl, hvE, heE, hZnd, hpre, hans⟩ :=
    Stage.hitStep St hLst hn hMn hT₀ hT₀n hc hL h_10
  subst hout
  sep_apply list_lemma107Words outPtr Zl B vE eE cd.enc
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
  -- the deletions of Lemma 10.7, moved into `G`
  have hout107 : (lemma107Words Zl B vE eE cd.enc).length ≤ K107 := by wr_omega
  obtain ⟨KP, hKP⟩ : ∃ k, (St.pasteIdx Zl B 0).cost cPaste = k := ⟨_, rfl⟩
  have hKPeq : ∀ r, (St.pasteIdx Zl B r).cost cPaste = KP := fun r => hKP
  have hKPle : KP ≤ Pb := by
    have hlb := St.pasteIdx_labBound_le Zl B 0 hAnd hAeq
    rw [← hKP, ← hPb, CellPasteIdx.cost]
    apply Nat.mul_le_mul_left
    simp only [Stage.pasteIdx, List.length_map] at hlb ⊢
    wr_omega
  obtain ⟨R2, hR2⟩ : ∃ R2, R2 = R1 - (Zl.length + KP) := ⟨_, rfl⟩
  have hfree2 : Assn.free v8 (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1).rem =
      Assn.list v8 (List.replicate Zl.length 0) * Assn.free (v8 + Zl.length) (KP + R2) := by
    show Assn.free v8 R1 = _
    rw [show R1 = Zl.length + (KP + R2) by wr_omega, free_cut v8 Zl.length _ (v8 + Zl.length) rfl]
    rfl
  sep_apply hfree2
  have hZlt : ∀ x ∈ Zl, x < St.emb.vList.length := fun x hx => by
    rw [SocietyEmbed.vList_length]; exact (hZl x hx).1
  sep_step from (St.emb.vList, Zl, List.replicate Zl.length 0)
  sep_step
  subst hhq
  sep_apply (show Assn.free (v8 + Zl.length) (KP + R2) = Assn.free (v8 + Zl.length)
      ((St.pasteIdx Zl B R2).cost cPaste + (St.pasteIdx Zl B R2).rem) by rw [hKPeq]; rfl)
  have hzw : v8 + (St.pasteIdx Zl B R2).Z.length < 2 ^ w := by
    simp only [Stage.pasteIdx, List.length_map]; wr_omega
  have hbw : outPtr + (7 + Zl.length) + (St.pasteIdx Zl B R2).B.encode.length < 2 ^ w := by
    show outPtr + (7 + Zl.length) + B.encode.length < 2 ^ w; wr_omega
  have hpw : v8 + Zl.length + (St.pasteIdx Zl B R2).cost cPaste + (St.pasteIdx Zl B R2).rem <
      2 ^ w := by
    rw [hKPeq]; show v8 + Zl.length + KP + R2 < 2 ^ w; wr_omega
  have hZlen : Zl.length = (St.pasteIdx Zl B R2).Z.length := by simp [Stage.pasteIdx]
  have hBlen : 7 + Zl.length + B.encode.length - (7 + Zl.length) =
      (St.pasteIdx Zl B R2).B.encode.length := by show _ = B.encode.length; wr_omega
  have hpreP := hpre R2
  have hrPw : rP + (St.pasteIdx Zl B R2).R.words.length < 2 ^ w := hrP
  have hvPw : vP + (St.pasteIdx Zl B R2).vEmb.length < 2 ^ w := hvP
  have hePw : eP + (St.pasteIdx Zl B R2).eEmb.length < 2 ^ w := heP
  sep_step from (St.pasteIdx Zl B R2)
  rw [hKPeq] at h_16
  obtain ⟨St', hLst', hRw', hA', hvl', hel', hcw', hi0'⟩ := hans R2 out h_18
  clear hpreP hrPw hvPw hePw hzw hbw hBlen hZlt
  sep_step
  sep_step
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hcylw : outPtr + (7 + Zl.length + B.encode.length + vE.length + eE.length) +
      cd.enc.length < 2 ^ w := by wr_omega
  sep_apply (show Assn.list rP (St.pasteIdx Zl B R2).R.words = Assn.list rP St.R.words from rfl)
  sep_apply (show Assn.list vP (St.pasteIdx Zl B R2).vEmb = Assn.list vP St.emb.vList from rfl)
  sep_apply (show Assn.list eP (St.pasteIdx Zl B R2).eEmb = Assn.list eP St.emb.eList from rfl)
  sep_apply (show Assn.list cyP (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1).cylEnc =
    Assn.list cyP St.cylWords from rfl)
  sep_apply (show Assn.list lk (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1).linkEnc =
    Assn.list lk (Transaction.mk L).encode from rfl)
  have houtKP : out.length ≤ KP := by wr_omega
  have hZm : (St.pasteIdx Zl B R2).Z.length = Zl.length := by simp [Stage.pasteIdx]
  have hs32 : 7 + Zl.length + B.encode.length + vE.length - (7 + Zl.length + B.encode.length) =
      vE.length := by wr_omega
  have hs43 : 7 + Zl.length + B.encode.length + vE.length + eE.length -
      (7 + Zl.length + B.encode.length + vE.length) = eE.length := by wr_omega
  have hs54 : 7 + Zl.length + B.encode.length + vE.length + eE.length + cd.enc.length -
      (7 + Zl.length + B.encode.length + vE.length + eE.length) = cd.enc.length := by wr_omega
  have hvEb : ∀ x ∈ vE, x < St.emb.vList.length := fun x hx => by
    rw [SocietyEmbed.vList_length]; exact hvE x hx
  have heEb : ∀ x ∈ eE, x < St.emb.eList.length := fun x hx => by
    rw [SocietyEmbed.eList_length]; exact heE x hx
  -- the header of the next stage
  have hRl := SurfaceRendition.words_length St.R
  sep_step
  have e := hfc.trans (getElem_of_getD (SurfaceRendition.words_getD_zero St.R) (by wr_omega))
  subst e
  sep_step
  have e := hnc.trans (getElem_of_getD (SurfaceRendition.words_getD_cells St.R) (by wr_omega))
  subst e
  have hi1 : St.R.cells.length - 1 + B.center < 2 ^ w := by
    have h1 := St'.i₀.isLt
    have h2 := SurfaceRendition.cells_length_le St'.R
    rw [hRw'] at h2
    wr_omega
  -- the cut of the cylinder and the words of the next stage
  obtain ⟨Tm, hTm⟩ : ∃ t, TailIdx.mem ⟨cd, n, Al, (St.pasteIdx Zl B R2).Z, out, St.emb.vList,
      vE, St.emb.eList, eE, rem⟩ = t := ⟨_, rfl⟩
  have hTmE : Tm = 4 * cd.enc.length + Al.length + Zl.length + out.length + vE.length +
      eE.length := by rw [← hTm, ← hZm]; rfl
  obtain ⟨Tc, hTc⟩ : ∃ t, TailIdx.cost ⟨cd, n, Al, (St.pasteIdx Zl B R2).Z, out, St.emb.vList,
      vE, St.emb.eList, eE, rem⟩ = t := ⟨_, rfl⟩
  have hTcE : Tc = 234 * cd.enc.length + 17 * (Al.length + Zl.length + out.length) +
      25 * (vE.length + eE.length) + 650 := by rw [← hTc, ← hZm]; rfl
  sep_apply (show Assn.free vq (St.pasteIdx Zl B R2).rem =
      Assn.free vq (TailIdx.mem ⟨cd, n, Al, (St.pasteIdx Zl B R2).Z, out, St.emb.vList,
        vE, St.emb.eList, eE, rem⟩ + rem) *
      Assn.free (vq + (Tm + rem)) (R2 - (Tm + rem)) by
    show Assn.free vq R2 = _
    rw [hTm, ← free_cut _ _ _ _ rfl]; congr 1; wr_omega)
  clear hpre hans h_10 h_18 hfree2 h h_1 h_2 h_3 h_4 h_6 h_8 h_13 h_15 h_17 h_19 h_21
  have hc107i : ((lemma107Cost c107 (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L R1) : ℕ) : ℤ) =
      K107 := by rw [hcost107]
  have hcPi : ((CellPasteIdx.cost cPaste (St.pasteIdx Zl B R2) : ℕ) : ℤ) = KP := by rw [hKPeq]
  sep_step from (⟨cd, n, Al, (St.pasteIdx Zl B R2).Z, out, St.emb.vList, vE, St.emb.eList, eE,
    rem⟩ : TailIdx)
  rw [hTc]
  have hvle : v ≤ vq + Tm := by wr_omega
  clear hcylw hs32 hs43 hs54 hvEb heEb hi1
  have hvlen : St'.emb.vList.length = vE.length := by rw [hvl', List.length_map]
  have helen : St'.emb.eList.length = eE.length := by rw [hel', List.length_map]
  have hnd : (Al ++ (St.pasteIdx Zl B R2).Z).Nodup := Stage.nodup_append_moved St hAnd hAeq hZnd hZl
  have hfin : (Al ++ (St.pasteIdx Zl B R2).Z).toFinset = St'.A := by
    rw [hA', ← hAeq, List.toFinset_append]; rfl
  rw [← hRw', ← hvl', ← hel', ← hcw'] at hv
  rw [← hRw', ← hvl', ← hel', ← hcw', ← hi0', ← hvlen, ← helen]
  have hy7 : hp + 7 ≤ vq + 2 * cd.enc.length := by wr_omega
  have hvb : v ≤ hp + hitBud c107 cPaste p n N := by rw [hbud]; wr_omega
  have hob : outPtr + (7 + Zl.length + B.encode.length) < 2 ^ w := by wr_omega
  have hcr : 16 * n + 12 + K107 + (25 * Zl.length + 12) + KP + Tc + 300 ≤ bud := by wr_omega
  clear * - hLst' hnd hfin hv hy7 hvb hob hcr hc107i hcPi hbud
  sep_step

end MinorDecomp
