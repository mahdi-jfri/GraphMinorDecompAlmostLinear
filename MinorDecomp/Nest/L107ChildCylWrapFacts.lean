module

public import MinorDecomp.Nest.L107ChildCylCoreSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for the wrapper of the child cylinder core: the parts of the drawing in its words

The core `l107ChildCylCore` reads six parts of the drawing `d`, each at a pointer of its own: the
indices `cut` and `join` of the gap radial paths of opening `o`, the words of sphere `o`, the masks
of the vortex of sphere `o`, and the word `rev`. The wrapper `l107ChildCylWords` has the words
`d.words` of the drawing as one list. This file says where these parts lie in `d.words` and cuts the
list into pieces around them.

* `BandSphereData.parts_getD_cut` … `parts_getD_rev`: the index of each of the six parts in
  `d.parts`, for any kind of band, with `k` openings, `F` families and `3n + 2` levels.
* `assn_encParts_split6`: the words of a list of parts are the words before the first of six
  parts, the six parts, and the words between them. The last of the six parts must be the last
  part.
* `BandSphereData.words_split`: this cut for the six parts that the core reads.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-- The words of `W` from position `a` up to position `b`. -/
def wordSeg (W : List ℕ) (a b : ℕ) : List ℕ :=
  (W.drop a).take (b - a)

/-! The indices in `BandSphereData.parts` of the six parts that the core reads, for a band with
`k` openings, `F` families and `3n + 2` levels, at opening `o`. -/

/-- The index of the part `cut` of opening `o`. -/
def l107wCutIdx (o : ℕ) : ℕ := 4 + o

/-- The index of the part `join` of opening `o`. -/
def l107wJoinIdx (k o : ℕ) : ℕ := 4 + k + o

/-- The index of the words of sphere `o`. -/
def l107wSphIdx (k F o : ℕ) : ℕ := 4 + 3 * k + F + o

/-- The index of the mask of the vertices of the vortex of sphere `o`. -/
def l107wCoreVIdx (n k F o : ℕ) : ℕ := 4 + 4 * k + F + 2 * (k * (3 * n + 2)) + o

/-- The index of the mask of the edges of the vortex of sphere `o`. -/
def l107wCoreEIdx (n k F o : ℕ) : ℕ := 4 + 5 * k + F + 2 * (k * (3 * n + 2)) + o

/-- The index of the last part, the words `rev`. -/
def l107wRevIdx (n k F : ℕ) : ℕ := 6 + 6 * k + F + 2 * (k * (3 * n + 2))

end

public section

theorem wordSeg_length {W : List ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ W.length) :
    (wordSeg W a b).length = b - a := by
  simp only [wordSeg, List.length_take, List.length_drop]
  wr_omega

theorem wordSeg_getD {W : List ℕ} {a b j : ℕ} (hj : a + j < b) (hb : b ≤ W.length) :
    (wordSeg W a b).getD j 0 = W.getD (a + j) 0 := by
  unfold wordSeg
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_take, List.length_drop]; wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take, List.getElem_drop]

/-- Cutting the words from `a` to `c` at `b`. -/
theorem assn_wordSeg_split (p : ℕ) (W : List ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ W.length) :
    Assn.list (p + a) (wordSeg W a c) =
      Assn.list (p + a) (wordSeg W a b) * Assn.list (p + b) (wordSeg W b c) := by
  have h : wordSeg W a c = wordSeg W a b ++ wordSeg W b c := by
    unfold wordSeg
    rw [show c - a = (b - a) + (c - b) by wr_omega, List.take_add, List.drop_drop,
      show a + (b - a) = b by wr_omega]
  rw [h, Assn.list_append, wordSeg_length hab (by wr_omega), show p + a + (b - a) = p + b by wr_omega]

/-- A word of the header of a list of parts, read in the words before a part: the start of part
`i`. -/
theorem l107w_header_getElem (ls : List (List ℕ)) {A i j : ℕ} (hA : A ≤ (encParts ls).length)
    (hi : i ≤ ls.length) (hj : j = i + 1) (h : j < (wordSeg (encParts ls) 0 A).length) :
    (wordSeg (encParts ls) 0 A)[j] = partStart ls i := by
  subst hj
  have hA' : i + 1 < A := by rw [wordSeg_length (Nat.zero_le _) hA] at h; wr_omega
  rw [← List.getD_eq_getElem _ 0 h, wordSeg_getD (by wr_omega) hA, Nat.zero_add,
    encParts_getD_start ls hi]

/-- Part `i` of a list of parts is the words from its start to the start of the next one. -/
theorem wordSeg_part (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    wordSeg (encParts ls) (partStart ls i) (partStart ls (i + 1)) = ls.getD i [] := by
  unfold wordSeg
  rw [encParts_partStart_sub ls hi]
  exact l107_encParts_drop_take ls hi

/-- Parts start in order. -/
theorem l107w_partStart_mono (ls : List (List ℕ)) {i j : ℕ} (hij : i ≤ j) :
    partStart ls i ≤ partStart ls j := by
  unfold partStart
  have h : ls.take j = ls.take i ++ (ls.drop i).take (j - i) := by
    rw [← List.take_add]; congr 1; wr_omega
  rw [h, List.map_append, List.sum_append]
  wr_omega

/-- **The words of a list of parts, cut around six parts** `i1 < … < i6`, where `i6` is the last
part: the words before part `i1`, then each part and the words up to the next one. -/
theorem assn_encParts_split6 (p : ℕ) (ls : List (List ℕ)) {i1 i2 i3 i4 i5 i6 : ℕ}
    (h12 : i1 < i2) (h23 : i2 < i3) (h34 : i3 < i4) (h45 : i4 < i5) (h56 : i5 < i6)
    (h6 : i6 + 1 = ls.length) :
    Assn.list p (encParts ls) =
      Assn.list p (wordSeg (encParts ls) 0 (partStart ls i1)) *
      Assn.list (p + partStart ls i1) (ls.getD i1 []) *
      Assn.list (p + partStart ls (i1 + 1))
        (wordSeg (encParts ls) (partStart ls (i1 + 1)) (partStart ls i2)) *
      Assn.list (p + partStart ls i2) (ls.getD i2 []) *
      Assn.list (p + partStart ls (i2 + 1))
        (wordSeg (encParts ls) (partStart ls (i2 + 1)) (partStart ls i3)) *
      Assn.list (p + partStart ls i3) (ls.getD i3 []) *
      Assn.list (p + partStart ls (i3 + 1))
        (wordSeg (encParts ls) (partStart ls (i3 + 1)) (partStart ls i4)) *
      Assn.list (p + partStart ls i4) (ls.getD i4 []) *
      Assn.list (p + partStart ls (i4 + 1))
        (wordSeg (encParts ls) (partStart ls (i4 + 1)) (partStart ls i5)) *
      Assn.list (p + partStart ls i5) (ls.getD i5 []) *
      Assn.list (p + partStart ls (i5 + 1))
        (wordSeg (encParts ls) (partStart ls (i5 + 1)) (partStart ls i6)) *
      Assn.list (p + partStart ls i6) (ls.getD i6 []) := by
  wr_set W := encParts ls with hW
  have hL : partStart ls (i6 + 1) = W.length := by rw [h6, partStart_length]
  have m := fun a b (h : a ≤ b) => l107w_partStart_mono ls h
  have hc := hL.le
  have e0 : Assn.list p W = Assn.list (p + 0) (wordSeg W 0 (partStart ls (i6 + 1))) := by
    rw [hL, Nat.add_zero]; simp [wordSeg]
  rw [e0,
    assn_wordSeg_split p W (b := partStart ls i1) (Nat.zero_le _) (m _ _ (by wr_omega)) hc,
    assn_wordSeg_split p W (b := partStart ls (i1 + 1)) (m _ _ (by wr_omega)) (m _ _ (by wr_omega)) hc,
    assn_wordSeg_split p W (b := partStart ls i2) (m _ _ (by wr_omega)) (m _ _ (by wr_omega)) hc,
    assn_wordSeg_split p W (b := partStart ls (i2 + 1)) (m _ _ (by wr_omega)) (m _ _ (by wr_omega)) hc,
    assn_wordSeg_split p W (b := partStart ls i3) (m _ _ (by wr_omega)) (m _ _ (by wr_omega)) hc,
    assn_wordSeg_split p W (b := partStart ls (i3 + 1)) (m _ _ (by wr_omega)) (m _ _ (by wr_omega)) hc,
    assn_wordSeg_split p W (b := partStart ls i4) (m _ _ (by wr_omega)) (m _ _ (by wr_omega)) hc,
    assn_wordSeg_split p W (b := partStart ls (i4 + 1)) (m _ _ (by wr_omega)) (m _ _ (by wr_omega)) hc,
    assn_wordSeg_split p W (b := partStart ls i5) (m _ _ (by wr_omega)) (m _ _ (by wr_omega)) hc,
    assn_wordSeg_split p W (b := partStart ls (i5 + 1)) (m _ _ (by wr_omega)) (m _ _ (by wr_omega)) hc,
    assn_wordSeg_split p W (b := partStart ls i6) (m _ _ (by wr_omega)) (m _ _ (by wr_omega)) hc,
    hW, wordSeg_part ls (by wr_omega), wordSeg_part ls (by wr_omega), wordSeg_part ls (by wr_omega),
    wordSeg_part ls (by wr_omega), wordSeg_part ls (by wr_omega), wordSeg_part ls (by wr_omega),
    Nat.add_zero]
  simp only [mul_assoc]

/-! ### The six parts in the drawing -/

theorem l107w_flatten_length {α : Type*} (k L : ℕ) (g : Fin k → Fin L → α) :
    (List.ofFn fun o => List.ofFn fun i => g o i).flatten.length = k * L := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def]

private theorem getD_ofFn_eq {α : Type*} {k : ℕ} (f : Fin k → α) (d : α) {i : ℕ} {o : Fin k}
    (hi : i = o.1) : (List.ofFn f).getD i d = f o := by
  subst hi
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem getD_three {a b c : List ℕ} {i : ℕ} (hi : i = 2) : [a, b, c].getD i [] = c := by
  subst hi; rfl

/-- Closes a goal about the lengths of the parts of a drawing. -/
local macro "len_tac" : tactic =>
  `(tactic| (simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
    l107w_flatten_length]; wr_omega))

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- The number of parts of the drawing. -/
theorem parts_length_eq :
    d.parts.length = 7 + 6 * κ.openings + κ.families + 2 * (κ.openings * (3 * n + 2)) := by
  unfold BandSphereData.parts
  len_tac

/-- Part `4 + o` of the drawing: the indices `cut` of the gap radial paths of `o`. -/
theorem parts_getD_cut (o : Fin κ.openings) :
    d.parts.getD (4 + o.1) [] = List.ofFn fun k => d.cut o k := by
  have ho := o.2
  unfold BandSphereData.parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac), List.getD_append _ _ _ _ (by len_tac)]
  exact getD_ofFn_eq _ _ (by len_tac)

/-- Part `4 + k + o` of the drawing: the indices `join` of the gap radial paths of `o`. -/
theorem parts_getD_join (o : Fin κ.openings) :
    d.parts.getD (4 + κ.openings + o.1) [] = List.ofFn fun k => d.join o k := by
  have ho := o.2
  unfold BandSphereData.parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append _ _ _ _ (by len_tac)]
  exact getD_ofFn_eq _ _ (by len_tac)

/-- Part `4 + 3k + F + o` of the drawing: the words of sphere `o`. -/
theorem parts_getD_sph (o : Fin κ.openings) :
    d.parts.getD (4 + 3 * κ.openings + κ.families + o.1) [] = (d.sph o).words := by
  have ho := o.2
  unfold BandSphereData.parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append _ _ _ _ (by len_tac)]
  exact getD_ofFn_eq (fun o => (d.sph o).words) _ (by len_tac)

/-- Part `4 + 4k + F + 2k(3n + 2) + o` of the drawing: the mask of the vertices of the vortex of
sphere `o`. -/
theorem parts_getD_coreV (o : Fin κ.openings) :
    d.parts.getD (4 + 4 * κ.openings + κ.families + 2 * (κ.openings * (3 * n + 2)) + o.1) [] =
      setMask S.graph.n (d.sph o).coreV := by
  have ho := o.2
  unfold BandSphereData.parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append _ _ _ _ (by len_tac)]
  exact getD_ofFn_eq (fun o => setMask S.graph.n (d.sph o).coreV) _ (by len_tac)

/-- Part `4 + 5k + F + 2k(3n + 2) + o` of the drawing: the mask of the edges of the vortex of
sphere `o`. -/
theorem parts_getD_coreE (o : Fin κ.openings) :
    d.parts.getD (4 + 5 * κ.openings + κ.families + 2 * (κ.openings * (3 * n + 2)) + o.1) [] =
      setMask S.graph.m (d.sph o).coreE := by
  have ho := o.2
  unfold BandSphereData.parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append _ _ _ _ (by len_tac)]
  exact getD_ofFn_eq (fun o => setMask S.graph.m (d.sph o).coreE) _ (by len_tac)

/-- The last part of the drawing, part `6 + 6k + F + 2k(3n + 2)`: the word `rev` of each
opening. -/
theorem parts_getD_rev :
    d.parts.getD (6 + 6 * κ.openings + κ.families + 2 * (κ.openings * (3 * n + 2))) [] =
      List.ofFn fun o => (d.rev o).toNat := by
  unfold BandSphereData.parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac)]
  exact getD_three (by len_tac)

private theorem gaps_last (a b c d e f g h i j k l : Assn) :
    a * b * c * d * e * f * g * h * i * j * k * l =
      a * b * d * f * h * j * l * (c * e * g * i * k) := by
  ac_rfl

variable (κ) in
/-- The six parts that the core reads come in this order, and the last one is the last part. -/
theorem idx_order (o : Fin κ.openings) :
    l107wCutIdx o.1 < l107wJoinIdx κ.openings o.1 ∧
      l107wJoinIdx κ.openings o.1 < l107wSphIdx κ.openings κ.families o.1 ∧
      l107wSphIdx κ.openings κ.families o.1 < l107wCoreVIdx n κ.openings κ.families o.1 ∧
      l107wCoreVIdx n κ.openings κ.families o.1 < l107wCoreEIdx n κ.openings κ.families o.1 ∧
      l107wCoreEIdx n κ.openings κ.families o.1 < l107wRevIdx n κ.openings κ.families := by
  have ho := o.2
  simp only [l107wCutIdx, l107wJoinIdx, l107wSphIdx, l107wCoreVIdx, l107wCoreEIdx, l107wRevIdx]
  wr_omega

/-- The words of the drawing between the six parts that the core reads at opening `o`, after the
first of them. -/
def coreGaps (p : ℕ) (o : Fin κ.openings) : Assn :=
  Assn.list (p + partStart d.parts (l107wCutIdx o.1 + 1))
    (wordSeg d.words (partStart d.parts (l107wCutIdx o.1 + 1))
      (partStart d.parts (l107wJoinIdx κ.openings o.1))) *
  Assn.list (p + partStart d.parts (l107wJoinIdx κ.openings o.1 + 1))
    (wordSeg d.words (partStart d.parts (l107wJoinIdx κ.openings o.1 + 1))
      (partStart d.parts (l107wSphIdx κ.openings κ.families o.1))) *
  Assn.list (p + partStart d.parts (l107wSphIdx κ.openings κ.families o.1 + 1))
    (wordSeg d.words (partStart d.parts (l107wSphIdx κ.openings κ.families o.1 + 1))
      (partStart d.parts (l107wCoreVIdx n κ.openings κ.families o.1))) *
  Assn.list (p + partStart d.parts (l107wCoreVIdx n κ.openings κ.families o.1 + 1))
    (wordSeg d.words (partStart d.parts (l107wCoreVIdx n κ.openings κ.families o.1 + 1))
      (partStart d.parts (l107wCoreEIdx n κ.openings κ.families o.1))) *
  Assn.list (p + partStart d.parts (l107wCoreEIdx n κ.openings κ.families o.1 + 1))
    (wordSeg d.words (partStart d.parts (l107wCoreEIdx n κ.openings κ.families o.1 + 1))
      (partStart d.parts (l107wRevIdx n κ.openings κ.families)))

/-- **The words of the drawing, cut around the six parts that the core reads at opening `o`**:
the words before `cut o` (with the header), the parts `cut o`, `join o`, the words of sphere `o`,
the masks of its vortex, the words `rev`, and the words between them (`coreGaps`). -/
theorem words_split (p : ℕ) (o : Fin κ.openings) :
    Assn.list p d.words =
      Assn.list p (wordSeg d.words 0 (partStart d.parts (l107wCutIdx o.1))) *
      Assn.list (p + partStart d.parts (l107wCutIdx o.1)) (List.ofFn fun k => d.cut o k) *
      Assn.list (p + partStart d.parts (l107wJoinIdx κ.openings o.1))
        (List.ofFn fun k => d.join o k) *
      Assn.list (p + partStart d.parts (l107wSphIdx κ.openings κ.families o.1)) (d.sph o).words *
      Assn.list (p + partStart d.parts (l107wCoreVIdx n κ.openings κ.families o.1))
        (setMask S.graph.n (d.sph o).coreV) *
      Assn.list (p + partStart d.parts (l107wCoreEIdx n κ.openings κ.families o.1))
        (setMask S.graph.m (d.sph o).coreE) *
      Assn.list (p + partStart d.parts (l107wRevIdx n κ.openings κ.families))
        (List.ofFn fun o => (d.rev o).toNat) *
      d.coreGaps p o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := idx_order (n := n) κ o
  have h6 : l107wRevIdx n κ.openings κ.families + 1 = d.parts.length := by
    rw [parts_length_eq]; simp only [l107wRevIdx]; wr_omega
  unfold BandSphereData.words coreGaps
  rw [assn_encParts_split6 p d.parts h1 h2 h3 h4 h5 h6]
  have e1 : d.parts.getD (l107wCutIdx o.1) [] = List.ofFn fun k => d.cut o k := d.parts_getD_cut o
  have e2 : d.parts.getD (l107wJoinIdx κ.openings o.1) [] = List.ofFn fun k => d.join o k :=
    d.parts_getD_join o
  have e3 : d.parts.getD (l107wSphIdx κ.openings κ.families o.1) [] = (d.sph o).words :=
    d.parts_getD_sph o
  have e4 : d.parts.getD (l107wCoreVIdx n κ.openings κ.families o.1) [] =
      setMask S.graph.n (d.sph o).coreV := d.parts_getD_coreV o
  have e5 : d.parts.getD (l107wCoreEIdx n κ.openings κ.families o.1) [] =
      setMask S.graph.m (d.sph o).coreE := d.parts_getD_coreE o
  have e6 : d.parts.getD (l107wRevIdx n κ.openings κ.families) [] =
      List.ofFn fun o => (d.rev o).toNat := d.parts_getD_rev
  rw [e1, e2, e3, e4, e5, e6]
  exact gaps_last _ _ _ _ _ _ _ _ _ _ _ _

end BandSphereData

end

end MinorDecomp
