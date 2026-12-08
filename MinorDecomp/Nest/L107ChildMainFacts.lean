module

public import MinorDecomp.Nest.L107ChildCylWrap
public import MinorDecomp.Nest.Lemma108SepMask
public import MinorDecomp.Nest.L107ChildPrepMath
public import MinorDecomp.Nest.L107ChildCylBounds
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for the planar children step: where its programs read and write

The children step `l107ChildMain` reads three lists of words: the input `I.enc` of Lemma 10.7, the
words `d.words` of the drawing, and the words `asgEnc` of the assignment. Each is a list of parts
(`encParts`). The step copies some parts out, builds the masks of the inner region and of the
deletions, calls the wrapper of the child cylinder core once for each opening, and packs the
answer. This file holds the facts that these programs need about the words.

* `L107ChildIn`: the index of the step together with its hypotheses, and `L107ChildIn.core o`, the
  input of the core at opening `o`.
* `l107RegionWords`: the words that the wrapper writes for one opening (its header and four
  lists), as one list, and `l107RegionWords_join` that joins them.
* The places of the parts in the three lists (`l107cm_encParts_get_start`,
  `l107cm_encParts_slice`) and the parts there.
* `L107ChildIn.regV_mask`, `regE_mask`, `z2_mask`: the masks that the step builds.
* `l107cm_copy_append`: a list that is filled from the left.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## The index with its hypotheses -/

@[expose] public section

/-- The index of the children step together with its hypotheses. -/
structure L107ChildIn (D : ℕ → ℕ) where
  /-- The index. -/
  idx : PlanarChildrenIdx D
  /-- Its hypotheses. -/
  pre : idx.Pre

end

public section

namespace L107ChildIn

variable {D : ℕ → ℕ} (x : L107ChildIn D)

/-- The gap radial paths of each opening are in increasing order. -/
theorem hgap : ∀ o, StrictMono (x.idx.I.gap o) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := x.pre.1
  exact h

/-- The rendition of the cylinder is cylindrical. -/
theorem hCyl : x.idx.I.R.IsCylindrical := x.pre.1.2.2.2.2.1

/-- The graph of the society is valid. -/
theorem graph_valid : x.idx.I.S.graph.IsValid := x.pre.1.2.2.1.1

/-- The level of the assignment is at most `3n`. -/
theorem m_le : x.idx.m < 3 * x.idx.I.n := by
  have h1 := x.idx.hmq
  have h2 := x.idx.hq
  wr_omega

end L107ChildIn

end

@[expose] public section

namespace L107ChildIn

variable {D : ℕ → ℕ} (x : L107ChildIn D)

/-- The input of the core of the child cylinder at opening `o`. -/
def core (o : Fin BandKind.planar.openings) : L107CylCoreInput where
  D := D
  p := x.idx.I.p
  n := x.idx.I.n
  S := x.idx.I.S
  R := x.idx.I.R
  T := x.idx.I.T
  hR := x.idx.I.hR
  arcChoice := x.idx.I.arcChoice
  s := x.idx.I.s
  C := x.idx.I.C
  hN := x.idx.I.hN
  K := x.idx.I.K
  P := x.idx.I.P
  c := x.idx.I.c
  κ := .planar
  r := x.idx.I.r
  blk := x.idx.I.blk
  L := x.idx.I.L
  Gd := x.idx.I.Gd
  gpairs := x.idx.I.gpairs
  nG := x.idx.I.nG
  gap := x.idx.I.gap
  d := x.idx.d
  hs := x.idx.hs
  hP := x.idx.hP
  hgap := x.hgap
  m := x.idx.m
  q := x.idx.q
  hmq := x.idx.hmq
  Z₂ := x.idx.Z₂l.toFinset
  side := x.idx.side
  hA := x.pre.2.2
  o := o

/-- The words of the filled host. -/
noncomputable def hostEnc : List ℕ :=
  (l107ChildHostRend x.idx.I.S.graph x.idx.d.host x.idx.d.host_rend.2.2.1.1 x.idx.d.hole
    (x.idx.d.holeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    (x.idx.d.holeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)).encode

end L107ChildIn

/-! ## What the core writes for one opening -/

/-- The vertices of the vortex cell of the opening of `s`, as a sorted list. -/
noncomputable def l107CoreVList (s : L107CylCoreInput) : List ℕ :=
  l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)

/-- The edges of the vortex cell of the opening of `s`, as a sorted list. -/
noncomputable def l107CoreEList (s : L107CylCoreInput) : List ℕ :=
  l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)

/-- The ends of the gap radial paths of the opening of `s` on the boundary cycle. -/
noncomputable def l107CoreRayEnds (s : L107CylCoreInput) : List ℕ :=
  List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP (by have := s.hmq; wr_omega) s.o k

/-- The data of a child of the sphere of the opening of `s`, as in the post of the core. -/
abbrev L107CoreChData (s : L107CylCoreInput) : Type :=
  (s.d.sph s.o).L107SphereChildData s.m s.q (by have := s.hmq; wr_omega)
    (setList s.S.graph.n (s.d.ctrV s.m s.Z₂ s.side s.o))
    (setList s.S.graph.m (s.d.ctrE s.m s.Z₂ s.side s.o)) (s.d.rev s.o)
    (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o))
    (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o))
    (l107ChildTracedMap (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o))
      (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o))
      ((s.d.sph s.o).l107PeelMap s.m (by have := s.hmq; wr_omega))
      ((s.d.sph s.o).l107PeelOuterF s.m (by have := s.hmq; wr_omega)).1
      ⟨(s.d.sph s.o).l107PeelCtrPorts s.m (by have := s.hmq; wr_omega),
        setList s.S.graph.n (s.d.ctrV s.m s.Z₂ s.side s.o),
        setList s.S.graph.m (s.d.ctrE s.m s.Z₂ s.side s.o),
        ((s.d.sph s.o).l107PeelCenterF s.m (by have := s.hmq; wr_omega)).1⟩
      ((s.d.sph s.o).l107PeelOrdCells s.m (by have := s.hmq; wr_omega))
      ((s.d.sph s.o).l107PeelIsInt s.m (by have := s.hmq; wr_omega))
      ((s.d.sph s.o).l107PeelOrdCells_face_lt s.m (by have := s.hmq; wr_omega)))

/-- The words of the child cylinder of a child of the sphere of the opening of `s`. -/
noncomputable def l107CoreChildCyl (s : L107CylCoreInput) (ch : L107CoreChData s) : List ℕ :=
  encodeCylinder ch.ch.T_c ch.ch.hR_c (fun _ => false) ch.ch.hN_c (s.d.childRay s.hP s.hmq ch.ch)

/-- The words that the core writes at `c` for one opening: the header (where each list starts and
how long it is), then the vertices and the edges of the vortex cell, the ends of the gap radial
paths, and the child cylinder. -/
def l107RegionWords (c : ℕ) (vL eL re cy : List ℕ) : List ℕ :=
  [c + 8 + vL.length + eL.length + re.length, cy.length, c + 8 + vL.length + eL.length,
    re.length, c + 8, vL.length, c + 8 + vL.length, eL.length] ++ vL ++ eL ++ re ++ cy

end

public section

theorem l107RegionWords_length (c : ℕ) (vL eL re cy : List ℕ) :
    (l107RegionWords c vL eL re cy).length = 8 + vL.length + eL.length + re.length + cy.length := by
  simp only [l107RegionWords, List.length_append, List.length_cons, List.length_nil]

/-- The header and the four lists that the core writes, joined into one list. -/
theorem l107RegionWords_join (c : ℕ) (vL eL re cy : List ℕ) (nG : ℕ) (hre : re.length = nG) :
    Assn.list c [c + 8 + vL.length + eL.length + nG, cy.length, c + 8 + vL.length + eL.length,
        nG, c + 8, vL.length, c + 8 + vL.length, eL.length] *
      Assn.list (c + 8) vL * Assn.list (c + 8 + vL.length) eL *
      Assn.list (c + 8 + vL.length + eL.length) re *
      Assn.list (c + 8 + vL.length + eL.length + nG) cy =
    Assn.list c (l107RegionWords c vL eL re cy) := by
  subst hre
  simp only [l107RegionWords, Assn.list_append, List.length_append, List.length_cons,
    List.length_nil]
  simp only [Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]

/-- The words of one opening, cut into the header, the vertices, the edges, and the rest. -/
theorem l107RegionWords_split (c : ℕ) (vL eL re cy : List ℕ) :
    Assn.list c (l107RegionWords c vL eL re cy) =
      Assn.list c [c + 8 + vL.length + eL.length + re.length, cy.length,
        c + 8 + vL.length + eL.length, re.length, c + 8, vL.length, c + 8 + vL.length,
        eL.length] *
      Assn.list (c + 8) vL * Assn.list (c + 8 + vL.length) eL *
      Assn.list (c + 8 + vL.length + eL.length) (re ++ cy) := by
  simp only [l107RegionWords, Assn.list_append, List.length_cons, List.length_nil,
    List.append_assoc, mul_assoc]

/-! ## The places of the parts in a list of parts -/

/-- Word `i + 1` of `encParts ls` is the start of part `i`. -/
theorem l107cm_encParts_get_start (ls : List (List ℕ)) {i j : ℕ} (hi : i ≤ ls.length)
    (hj : j = i + 1) (h : j < (encParts ls).length) : (encParts ls)[j] = partStart ls i := by
  subst hj
  rw [← List.getD_eq_getElem _ 0 h, encParts_getD_start ls hi]

/-- A slice of part `i` of `encParts ls`. -/
theorem l107cm_encParts_slice (ls : List (List ℕ)) {i j len : ℕ} (hi : i < ls.length)
    (hj : j + len ≤ (ls.getD i []).length) :
    ((encParts ls).drop (partStart ls i + j)).take len = ((ls.getD i []).drop j).take len := by
  have hle := partStart_add_le ls hi
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    wr_omega
  · intro q h1 h2
    simp only [List.length_take, List.length_drop] at h1 h2
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
      ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, Nat.add_assoc,
      encParts_getD_part ls hi (by wr_omega)]

/-! ## The masks of the inner region and of the deletions -/

/-- The union of three equal masks is the mask. -/
theorem l108Or3W_self (W : List ℕ) (a n : ℕ) (X : Set ℕ) (hX : (W.drop a).take n = setMask n X) :
    l108Or3W W a a a n = setMask n X := by
  classical
  apply List.ext_getElem
  · rw [l108Or3W_length, Lemma107PlanarInput.setMask_length]
  · intro v hv1 hv2
    have hv : v < n := by rwa [l108Or3W_length] at hv1
    have hlen : ((W.drop a).take n).length = n := by
      rw [hX, Lemma107PlanarInput.setMask_length]
    have hW : a + v < W.length := by
      simp only [List.length_take, List.length_drop] at hlen
      wr_omega
    have hget : W.getD (a + v) 0 = (setMask n X).getD v 0 := by
      rw [← hX, List.getD_eq_getElem _ _ hW,
        List.getD_eq_getElem _ _ (by rw [hlen]; exact hv), List.getElem_take, List.getElem_drop]
    rw [l108Or3W_getElem, ← List.getD_eq_getElem _ 0 hv2, hget,
      Lemma107PlanarInput.setMask_getD hv]
    split_ifs <;> simp_all

/-- Marking the elements of `xs` in a zero mask gives the mask of `xs`. -/
theorem l107MarkListMask_zero (N : ℕ) (xs : List ℕ) :
    l107MarkListMask (List.replicate N 0) xs = setMask N (xs.toFinset : Set ℕ) := by
  classical
  apply List.ext_getElem
  · rw [l107MarkListMask_length, Lemma107PlanarInput.setMask_length, List.length_replicate]
  · intro v hv1 hv2
    have hv : v < N := by rwa [l107MarkListMask_length, List.length_replicate] at hv1
    rw [← List.getD_eq_getElem _ 0 hv1, ← List.getD_eq_getElem _ 0 hv2,
      l107MarkListMask_getD _ _ (by rw [List.length_replicate]; exact hv),
      Lemma107PlanarInput.setMask_getD hv]
    simp only [Finset.mem_coe, List.mem_toFinset]
    split_ifs <;> simp

/-! ## A list filled from the left -/

/-- Copying a slice to the end of the filled part of a list adds the slice to that part. -/
theorem l107cm_copy_append (P A : List ℕ) (i m r : ℕ) :
    (P ++ List.replicate r 0).take P.length ++
        ((A.drop i).take m ++ (P ++ List.replicate r 0).drop (P.length + m)) =
      (P ++ (A.drop i).take m) ++ List.replicate (r - m) 0 := by
  simp [List.drop_append, List.drop_replicate]

/-- Copying a slice into a fresh zero list gives the slice. -/
theorem l107cm_copy_fresh (A : List ℕ) (i m : ℕ) :
    (List.replicate m 0).take 0 ++ ((A.drop i).take m ++ (List.replicate m 0).drop (0 + m)) =
      (A.drop i).take m := by
  simp

/-- A block followed by a list is a longer block. -/
theorem l107cm_block_list {a b r : ℕ} (xs : List ℕ) (hb : b = a + r) :
    Assn.block a r * Assn.list b xs ≤ Assn.block a (r + xs.length) := by
  subst hb
  rw [Assn.block_add]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block rfl)

/-- A list followed by a block is a block. -/
theorem l107cm_list_block {a b k : ℕ} (xs : List ℕ) (hb : b = a + xs.length) :
    Assn.list a xs * Assn.block b k ≤ Assn.block a (xs.length + k) := by
  subst hb
  rw [Assn.block_add]
  exact Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl

/-- Free memory cut into five pieces. -/
theorem l107cm_free_split5 (a s1 s2 s3 s4 s5 : ℕ) :
    Assn.free a (s1 + s2 + s3 + s4 + s5) =
      Assn.free a s1 * Assn.free (a + s1) s2 * Assn.free (a + s1 + s2) s3 *
        Assn.free (a + s1 + s2 + s3) s4 * Assn.free (a + s1 + s2 + s3 + s4) s5 := by
  rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [Nat.add_assoc]

/-! ## The host and the vortex cells in the drawing -/

private theorem getD_three_zero {a b c : List ℕ} {i : ℕ} (hi : i = 0) :
    [a, b, c].getD i [] = a := by
  subst hi; rfl

private theorem getD_three_one {a b c : List ℕ} {i : ℕ} (hi : i = 1) :
    [a, b, c].getD i [] = b := by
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

/-- Part `4 + 6k + F + 2k(3n + 2)` of the drawing: the host. -/
theorem parts_getD_host :
    d.parts.getD (4 + 6 * κ.openings + κ.families + 2 * (κ.openings * (3 * n + 2))) [] =
      d.host.encode := by
  unfold BandSphereData.parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac)]
  exact getD_three_zero (by len_tac)

/-- Part `5 + 6k + F + 2k(3n + 2)` of the drawing: the vortex cell of each opening in the host. -/
theorem parts_getD_holes :
    d.parts.getD (5 + 6 * κ.openings + κ.families + 2 * (κ.openings * (3 * n + 2))) [] =
      List.ofFn fun o => (d.hole o).1 := by
  unfold BandSphereData.parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac),
    List.getD_append_right _ _ _ _ (by len_tac), List.getD_append_right _ _ _ _ (by len_tac)]
  exact getD_three_one (by len_tac)

end BandSphereData

/-! ## The planar step: the parts of its three lists -/

namespace L107ChildIn

variable {D : ℕ → ℕ} (x : L107ChildIn D)

/-- The input has seven parts. -/
theorem in_parts_length : x.idx.I.parts.length = 7 := by
  simp [Lemma107PlanarInput.parts, BandKind.openings]

/-- The drawing has `20 + 4(3n + 2)` parts. -/
theorem dr_parts_length : x.idx.d.parts.length = 20 + 4 * (3 * x.idx.I.n + 2) :=
  Lemma107PlanarInput.parts_length x.idx.d

/-- A word of the header of the input. -/
theorem in_get {i j : ℕ} (hi : i ≤ 7) (hj : j = i + 1) (h : j < x.idx.I.enc.length) :
    x.idx.I.enc[j] = partStart x.idx.I.parts i :=
  l107cm_encParts_get_start x.idx.I.parts (by rw [in_parts_length]; exact hi) hj h

/-- A word of the header of the drawing. -/
theorem dr_get {i j : ℕ} (hi : i ≤ 20 + 4 * (3 * x.idx.I.n + 2)) (hj : j = i + 1)
    (h : j < x.idx.d.words.length) : x.idx.d.words[j] = partStart x.idx.d.parts i :=
  l107cm_encParts_get_start x.idx.d.parts (by rw [dr_parts_length]; exact hi) hj h

/-- A word of the header of the assignment. -/
theorem asg_get {i j : ℕ} (hi : i ≤ 2) (hj : j = i + 1) (h : j < x.idx.asgEnc.length) :
    x.idx.asgEnc[j] = partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] i :=
  l107cm_encParts_get_start _ (by simpa using hi) hj h

/-- The parts of the drawing that the step reads. -/
theorem dr_getD_Vout :
    x.idx.d.parts.getD 2 [] = setMask x.idx.I.S.graph.n x.idx.d.Vout :=
  Lemma107PlanarInput.parts_getD_Vout x.idx.d

theorem dr_getD_Eout :
    x.idx.d.parts.getD 3 [] = setMask x.idx.I.S.graph.m x.idx.d.Eout :=
  Lemma107PlanarInput.parts_getD_Eout x.idx.d

theorem dr_getD_sph (o : Fin BandKind.planar.openings) :
    x.idx.d.parts.getD (11 + o.1) [] = (x.idx.d.sph o).words :=
  x.idx.d.parts_getD_sph o

theorem dr_getD_host :
    x.idx.d.parts.getD (17 + 4 * (3 * x.idx.I.n + 2)) [] = x.idx.d.host.encode := by
  have h := x.idx.d.parts_getD_host
  simp only [BandKind.openings, BandKind.families] at h
  rw [show 17 + 4 * (3 * x.idx.I.n + 2) = 4 + 6 * 2 + 1 + 2 * (2 * (3 * x.idx.I.n + 2)) by
    wr_omega]
  exact h

theorem dr_getD_holes :
    x.idx.d.parts.getD (18 + 4 * (3 * x.idx.I.n + 2)) [] =
      List.ofFn fun o => (x.idx.d.hole o).1 := by
  have h := x.idx.d.parts_getD_holes
  simp only [BandKind.openings, BandKind.families] at h
  rw [show 18 + 4 * (3 * x.idx.I.n + 2) = 5 + 6 * 2 + 1 + 2 * (2 * (3 * x.idx.I.n + 2)) by
    wr_omega]
  exact h

/-- The parts of the input that the step reads. -/
theorem in_getD_cyl :
    x.idx.I.parts.getD 0 [] = encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN
      x.idx.I.P := rfl

theorem in_getD_gap (o : Fin BandKind.planar.openings) :
    x.idx.I.parts.getD (5 + o.1) [] = List.ofFn fun k => (x.idx.I.gap o k).1 := by
  unfold Lemma107PlanarInput.parts
  rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp

/-! The lengths of the parts, from the header. -/

theorem cyl_len : partStart x.idx.I.parts 1 - partStart x.idx.I.parts 0 =
    (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length := by
  rw [encParts_partStart_sub _ (by rw [in_parts_length]; wr_omega), in_getD_cyl]

theorem gap_len (o : Fin BandKind.planar.openings) :
    partStart x.idx.I.parts (5 + o.1 + 1) - partStart x.idx.I.parts (5 + o.1) = x.idx.I.nG o := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  rw [encParts_partStart_sub _ (by rw [in_parts_length]; wr_omega), in_getD_gap, List.length_ofFn]

theorem sph_len (o : Fin BandKind.planar.openings) :
    partStart x.idx.d.parts (11 + o.1 + 1) - partStart x.idx.d.parts (11 + o.1) =
      (x.idx.d.sph o).words.length := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  rw [encParts_partStart_sub _ (by rw [dr_parts_length]; wr_omega), dr_getD_sph]

theorem nV_len : partStart x.idx.d.parts 3 - partStart x.idx.d.parts 2 = x.idx.I.S.graph.n := by
  rw [encParts_partStart_sub _ (by rw [dr_parts_length]; wr_omega), dr_getD_Vout,
    Lemma107PlanarInput.setMask_length]

theorem nE_len : partStart x.idx.d.parts 4 - partStart x.idx.d.parts 3 = x.idx.I.S.graph.m := by
  rw [encParts_partStart_sub _ (by rw [dr_parts_length]; wr_omega), dr_getD_Eout,
    Lemma107PlanarInput.setMask_length]

theorem host_len : partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2) + 1) -
    partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2)) = x.idx.d.host.encode.length := by
  rw [encParts_partStart_sub _ (by rw [dr_parts_length]; wr_omega), dr_getD_host]

theorem z2_len : partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 1 -
    partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 0 = x.idx.Z₂l.length := by
  rw [encParts_partStart_sub _ (by simp)]
  rfl

/-! The parts, cut out of the lists. -/

theorem cyl_slice : (x.idx.I.enc.drop (partStart x.idx.I.parts 0)).take
    (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length =
    encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P := by
  rw [← in_getD_cyl]
  exact l107_encParts_drop_take _ (by rw [in_parts_length]; wr_omega)

theorem gap_slice (o : Fin BandKind.planar.openings) :
    (x.idx.I.enc.drop (partStart x.idx.I.parts (5 + o.1))).take (x.idx.I.nG o) =
      List.ofFn fun k => (x.idx.I.gap o k).1 := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  have h := l107_encParts_drop_take x.idx.I.parts (i := 5 + o.1) (by rw [in_parts_length]; wr_omega)
  rw [in_getD_gap, List.length_ofFn] at h
  exact h

theorem side_slice : (x.idx.asgEnc.drop
    (partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 1)).take x.idx.I.S.graph.n =
    sideWords x.idx.I.S.graph.n x.idx.side := by
  have h := l107_encParts_drop_take [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] (i := 1)
    (by simp)
  have hl : (sideWords x.idx.I.S.graph.n x.idx.side).length = x.idx.I.S.graph.n := by
    simp [sideWords]
  simp only [List.getD_cons_succ, List.getD_cons_zero, hl] at h
  exact h

theorem z2_slice : (x.idx.asgEnc.drop
    (partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 0)).take x.idx.Z₂l.length =
    x.idx.Z₂l :=
  l107_encParts_drop_take [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] (i := 0) (by simp)

theorem host_slice :
    (x.idx.d.words.drop (partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2)))).take
      x.idx.d.host.encode.length = x.idx.d.host.encode := by
  have h := l107_encParts_drop_take x.idx.d.parts (i := 17 + 4 * (3 * x.idx.I.n + 2))
    (by rw [dr_parts_length]; wr_omega)
  rw [dr_getD_host] at h
  exact h

theorem holes_slice : (x.idx.d.words.drop
    (partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2) + 1))).take 2 =
    List.ofFn fun o => (x.idx.d.hole o).1 := by
  have h := l107_encParts_drop_take x.idx.d.parts (i := 18 + 4 * (3 * x.idx.I.n + 2))
    (by rw [dr_parts_length]; wr_omega)
  rw [dr_getD_holes, List.length_ofFn] at h
  rw [show 17 + 4 * (3 * x.idx.I.n + 2) + 1 = 18 + 4 * (3 * x.idx.I.n + 2) by wr_omega]
  exact h

/-- The list of the ends of the edges of the graph, inside the words of the cylinder in the
input. -/
theorem gEdges_slice :
    let cylW := encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P
    (x.idx.I.enc.drop (partStart x.idx.I.parts 0 + (cylW.getD 2 0 + 2))).take
      (x.idx.I.S.graph.m + x.idx.I.S.graph.m) =
      x.idx.I.S.graph.edges.flatMap fun p => [p.1, p.2] := by
  intro cylW
  obtain ⟨-, h2, -, -, -, -, -, hfit⟩ :=
    l107_cyl_meta_get x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P
  have hc := l107cm_encParts_slice x.idx.I.parts (i := 0) (j := cylW.getD 2 0 + 2)
    (len := x.idx.I.S.graph.m + x.idx.I.S.graph.m) (by rw [in_parts_length]; wr_omega)
    (by rw [in_getD_cyl]; rw [h2]; wr_omega)
  rw [show x.idx.I.enc = encParts x.idx.I.parts from rfl, hc, in_getD_cyl, h2]
  have hps : (cylParts x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).getD 1 [] =
      x.idx.I.S.graph.encode := cylParts_getD_graph _ _ _ _ _
  have hfm : (x.idx.I.S.graph.edges.flatMap fun p => [p.1, p.2]).length =
      2 * x.idx.I.S.graph.m := by
    unfold Graph.m
    induction x.idx.I.S.graph.edges with | nil => simp | cons _ tl ih => simp [ih]; wr_omega
  have hg := l107cm_encParts_slice
    (cylParts x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P)
    (i := 1) (j := 2) (len := x.idx.I.S.graph.m + x.idx.I.S.graph.m)
    (by rw [cylParts_length]; wr_omega)
    (by rw [hps]; simp only [Graph.encode, encPairs, List.length_cons, hfm]; wr_omega)
  change ((encParts _).drop _).take _ = _
  rw [hg, hps]
  have he : x.idx.I.S.graph.encode =
      x.idx.I.S.graph.n :: x.idx.I.S.graph.m ::
        (x.idx.I.S.graph.edges.flatMap fun p => [p.1, p.2]) :=
    rfl
  rw [he, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
    List.take_of_length_le (by rw [hfm]; wr_omega)]

/-! The masks. -/

/-- The deletions are vertices of the graph. -/
theorem z2_lt : ∀ z ∈ x.idx.Z₂l, z < x.idx.I.S.graph.n := fun z hz =>
  (x.idx.d.regV_lt_Z ((x.pre.2.2.1 z (List.mem_toFinset.mpr hz)).1)).1

/-- The union of the three vertex masks that `l107ChildMasks` reads is the mask of the inner
region at level `m`. For `m = 0` the three masks are the outstanding vertices. -/
theorem regV_mask (g : ℕ) (hg : g = if 0 < x.idx.m then 1 else 0) :
    l108Or3W x.idx.d.words (partStart x.idx.d.parts 2)
        (partStart x.idx.d.parts (2 + g * (10 + x.idx.m)))
        (partStart x.idx.d.parts (2 + g * (10 + (3 * x.idx.I.n + 2) + x.idx.m)))
        x.idx.I.S.graph.n =
      setMask x.idx.I.S.graph.n (x.idx.d.regV x.idx.m) := by
  have hm := x.m_le
  by_cases h0 : 0 < x.idx.m
  · simp only [h0, ↓reduceIte] at hg
    subst hg
    have h := Lemma107PlanarInput.regionV_mask x.idx.d x.idx.hP (i := x.idx.m - 1) (by wr_omega)
    rw [show x.idx.m - 1 + 1 = x.idx.m by wr_omega] at h
    rw [show 2 + 1 * (10 + x.idx.m) = 13 + (x.idx.m - 1) by wr_omega,
      show 2 + 1 * (10 + (3 * x.idx.I.n + 2) + x.idx.m) =
        13 + (3 * x.idx.I.n + 2) + (x.idx.m - 1) by wr_omega]
    exact h
  · simp only [h0, ↓reduceIte] at hg
    subst hg
    simp only [Nat.zero_mul, Nat.add_zero]
    apply l108Or3W_self
    have hl := l107_encParts_drop_take x.idx.d.parts (i := 2) (by rw [dr_parts_length]; wr_omega)
    rw [dr_getD_Vout, Lemma107PlanarInput.setMask_length] at hl
    rw [show x.idx.d.words = encParts x.idx.d.parts from rfl, hl]
    congr 1
    ext v
    simp only [BandSphereData.regV, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, _, h, _⟩)
      · exact h
      · wr_omega

/-- The union of the three edge masks that `l107ChildMasks` reads is the mask of the edges of the
inner region at level `m`. -/
theorem regE_mask (g : ℕ) (hg : g = if 0 < x.idx.m then 1 else 0) :
    l108Or3W x.idx.d.words (partStart x.idx.d.parts 3)
        (partStart x.idx.d.parts (3 + g * (9 + 2 * (3 * x.idx.I.n + 2) + x.idx.m)))
        (partStart x.idx.d.parts (3 + g * (9 + 3 * (3 * x.idx.I.n + 2) + x.idx.m)))
        x.idx.I.S.graph.m =
      setMask x.idx.I.S.graph.m (x.idx.d.regE x.idx.m) := by
  have hm := x.m_le
  by_cases h0 : 0 < x.idx.m
  · simp only [h0, ↓reduceIte] at hg
    subst hg
    have h := Lemma107PlanarInput.regionE_mask x.idx.d x.idx.hP (i := x.idx.m - 1) (by wr_omega)
    rw [show x.idx.m - 1 + 1 = x.idx.m by wr_omega] at h
    rw [show 3 + 1 * (9 + 2 * (3 * x.idx.I.n + 2) + x.idx.m) =
        13 + 2 * (3 * x.idx.I.n + 2) + (x.idx.m - 1) by wr_omega,
      show 3 + 1 * (9 + 3 * (3 * x.idx.I.n + 2) + x.idx.m) =
        13 + 3 * (3 * x.idx.I.n + 2) + (x.idx.m - 1) by wr_omega]
    exact h
  · simp only [h0, ↓reduceIte] at hg
    subst hg
    simp only [Nat.zero_mul, Nat.add_zero]
    apply l108Or3W_self
    have hl := l107_encParts_drop_take x.idx.d.parts (i := 3) (by rw [dr_parts_length]; wr_omega)
    rw [dr_getD_Eout, Lemma107PlanarInput.setMask_length] at hl
    rw [show x.idx.d.words = encParts x.idx.d.parts from rfl, hl]
    congr 1
    ext e
    simp only [BandSphereData.regE, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, _, h, _⟩)
      · exact h
      · wr_omega

/-- The mask of the deletions. -/
theorem z2_mask : l107MarkListMask (List.replicate x.idx.I.S.graph.n 0) x.idx.Z₂l =
    setMask x.idx.I.S.graph.n (x.idx.Z₂l.toFinset : Set ℕ) :=
  l107MarkListMask_zero _ _

end L107ChildIn

end

end MinorDecomp
