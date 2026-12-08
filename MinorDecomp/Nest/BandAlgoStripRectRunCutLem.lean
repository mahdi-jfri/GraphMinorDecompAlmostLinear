/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunRails
public import MinorDecomp.Nest.BandAlgoRectMain
public import MinorDecomp.Nest.BandAlgoCropMain
public import MinorDecomp.Nest.BandAlgoGlueMap
import MinorDecomp.Nest.L107ChildPeelAlgo
import MinorDecomp.Nest.Lemma103
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for the cut phase of the rectangle of a strip

The cut phase of `bandStripRect` cuts the rectangle out of the traced map. Its first part
(`bandStripRectCutA`) runs `bandRectCutMain` on the traced map. The cut folds the boundary cycle of
the society vertices into the traced map, which gives `MrimH`, and peels it along the boundary of
the rectangle. The rest of the phase puts the labels of `G` on the peeled map and finds its outer
flag. Here are the facts that these steps need.

* The work of the cut fits in slots of `S` words (`rim_le`, `work_le`, `gamma_le`), and its cost
  is linear in the unit (`cut_cost_le`).
* The boundary of the rectangle is a cycle, in the form that the cut asks for (`cut_cycle`).
* The cut writes its tables in terms of the corners and the side that it finds. With the corners
  `csTrH`, its boundary cycle map is `MrimH` (`cut_rim_eq`), and its tables are those of `MrimH`,
  `CG` and `MrectG` (`cut_side`, `cut_C`, `cut_toMap`).
* On the labels of the boundary cycle map, the table `embV` is `embVf`, so relabeling the peeled map
  gives `MrectG` (`peel_relabel`).
* The outer flag of the rectangle is found among the kept flags (`fRect_get`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram
  MinorDecomp.LetterKind

/-! ### Facts for the cut -/

public section

/-- A block of free words in slots of `S` words: the first `j` slots at `b + k * S`, and the
rest. -/
theorem bandRect_free_slotsK (b S k j n : ℕ) :
    Assn.free (b + k * S) ((n + j) * S) =
      Assn.free (b + k * S) (j * S) * Assn.free (b + (k + j) * S) (n * S) := by
  rw [Nat.add_mul, Nat.add_comm (n * S) (j * S), Assn.free_add']
  congr 2
  ring

/-- The peeled map has a flag for each kept flag. -/
theorem bandRect_peelMap_F (M : NodeMap) (Γ : List (Fin M.F)) (side : List ℕ) (f : ℕ → ℕ) :
    (rectPeelMapDet M Γ side f).F = (keptFlagsBySide M.toMap side).length := rfl

/-- The flags and the gluing of the peeled map do not depend on the labels. -/
theorem bandRect_peelMap_toMap (M : NodeMap) (Γ : List (Fin M.F)) (side : List ℕ)
    (f f' : ℕ → ℕ) : (rectPeelMapDet M Γ side f).toMap = (rectPeelMapDet M Γ side f').toMap :=
  rfl

/-- The labels of a map, then free words up to the room: the label table with that room. -/
theorem bandRect_list_free_tab_labN (p cap n : ℕ) (M : NodeMap) (hn : M.F = n) (hcap : n ≤ cap) :
    Assn.list p (nodeMapLabEnc M) * Assn.free (p + n) (cap - n) =
      Assn.list p (tab cap M.labN) := by
  subst hn
  rw [tab_labN_eq_append_free M hcap, Assn.list_append, nodeMapLabEnc_length]
  rfl

/-- The label of a flag of the peeled map is the label of the kept flag. -/
theorem bandRect_peel_lab (M : NodeMap) (C kept : List (Fin M.F))
    (z : Fin (concretePeelMap M C kept).F) :
    (concretePeelMap M C kept).lab z = M.lab (kept[z.1]'z.2) := rfl

namespace BandStripRectInput

variable {x : BandStripRectInput}

/-- The table `embV` has a word for each vertex of the strip society. -/
theorem origV_length : x.origV.length = x.Sst.graph.n := rfl

/-- On the vertices of the strip society, the table `embV` is the map `embVf`. -/
theorem embV_getD {u : ℕ} (hu : u < x.Sst.graph.n) :
    (x.origV.map (x.keptV.getD · 0)).getD u 0 = x.embVf u := by
  have hu' : u < x.origV.length := hu
  rw [List.getD_eq_getElem _ _ (by simpa using hu'), List.getElem_map, embVf,
    List.getD_eq_getElem _ _ hu']

/-- The table `embV` sends the vertices of the strip society to vertices of `G`. -/
theorem embV_lt (h : BandStripFacts x) {u : ℕ} (hu : u < x.Sst.graph.n) :
    (x.origV.map (x.keptV.getD · 0)).getD u 0 < x.G.n := by
  rw [embV_getD hu, embVf]
  have hu' : u < x.origV.length := hu
  exact h.hkeptV_lt _ (subOrigV_getD_lt_and_pred hu').1

/-- The boundary cycle map has room in a slot: it has at most `S` flags. -/
theorem rim_le (h : BandStripFacts x) (g : x.Guards) :
    (x.MtrG g.hOut).F + 4 * x.Sst.sites.length ≤ 8 * x.unit := by
  have hU0 := unit_eq (x := x)
  have hRw := R_words (x := x)
  have hsl := Sst_sites_length (x := x)
  have hmF := mtr_F_le h g
  wr_omega

/-- The work block of the cut fits in nine slots. -/
theorem work_le (h : BandStripFacts x) (g : x.Guards) :
    4 * x.Sst.sites.length + 8 * (x.MtrG g.hOut).F ≤ 9 * (8 * x.unit) := by
  have hU0 := unit_eq (x := x)
  have hRw := R_words (x := x)
  have hsl := Sst_sites_length (x := x)
  have hmF := mtr_F_le h g
  wr_omega

/-- The boundary of the rectangle fits in a slot. -/
theorem gamma_le (h : BandStripFacts x) (g : x.Guards) :
    (x.iR - x.i1) + (trRG g).1.length + (x.j1 - x.jR) + (trLG g).1.length ≤ 8 * x.unit := by
  have cf := cutFacts_of h
  have hU0 := unit_eq (x := x)
  obtain ⟨hlR2, -, -, -⟩ := cf.trR g
  obtain ⟨hlL2, -, -, -⟩ := cf.trL g
  obtain ⟨hi, hiX, hj, hjY⟩ := banks_of h
  have hvR := rail_verts_le h (8 * x.n - 2) (by have := h.hn; wr_omega)
  have hvL := rail_verts_le h 1 (by have := h.hn; wr_omega)
  have hpR := pullR_len (x := x)
  have hpL := pullL_len (x := x)
  have htR : (trRG g).2.length ≤ x.pullR.verts.length := by
    unfold trRG tracePathDet
    simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  have htL : (trLG g).2.length ≤ x.pullL.verts.length := by
    unfold trLG tracePathDet
    simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  wr_omega

/-- The labels of the boundary cycle map are vertices of the strip society, so `embV` puts them on
vertices of `G`. -/
theorem peel_lab (h : BandStripFacts x) (g : x.Guards) {w : ℕ} (hw : x.G.n + 1 < 2 ^ w) :
    ∀ z : Fin (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g)).F, ∀ u,
      (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g)).lab z = some u →
        u < (x.origV.map (x.keptV.getD · 0)).length ∧
          (x.origV.map (x.keptV.getD · 0)).getD u 0 + 1 < 2 ^ w := by
  intro z u hz
  rw [bandRect_peel_lab] at hz
  have hu := (mtr_facts h g).2.2.2.2 _ u hz
  refine ⟨by rw [List.length_map]; exact hu, ?_⟩
  have := embV_lt h hu
  wr_omega

/-- **The labels of `G` on the peeled map.** On the labels of the boundary cycle map, the table
`embV` is the map `embVf`, so relabeling the peeled map by the table gives `MrectG`. -/
theorem peel_relabel (h : BandStripFacts x) (g : x.Guards) :
    relabelNodeMap (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g))
      (fun u => (x.origV.map (x.keptV.getD · 0)).getD u 0) = MrectG g := by
  have key : relabelNodeMap (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g))
      (fun u => (x.origV.map (x.keptV.getD · 0)).getD u 0) =
      relabelNodeMap (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g)) x.embVf := by
    apply bandRect_relabel_congr
    intro z u hz
    rw [bandRect_peel_lab] at hz
    exact embV_getD ((mtr_facts h g).2.2.2.2 _ u hz)
  rw [key]
  unfold MrectG rectPeelMapDet
  rfl

/-- The peeled map of the rectangle has a flag for each kept flag. -/
theorem MrectG_F (g : x.Guards) : (MrectG g).F = (keptG g).length :=
  bandRect_peelMap_F _ _ _ _

set_option maxHeartbeats 800000 in
/-- **The boundary of the rectangle is a cycle**, in the form that `bandRectCutSpec` asks for.
With the first corners, the boundary cycle map is `MrimH`, and the traced paths, moved to its flags,
are the paths of `ΓG` (`bandRect_lcFlagsFin_lift`). So this is `CutFacts.cyc`. -/
theorem cut_cycle (h : BandStripFacts x) (g : x.Guards) :
    ∀ csL, (x.MtrG g.hOut).IsRimCorners ⟨x.sp.R_st.map.F + 2, g.hftr⟩ x.Sst.sites csL →
      csL = findRimCornersDet (x.MtrG g.hOut) ⟨x.sp.R_st.map.F + 2, g.hftr⟩ x.Sst.sites →
      ∀ (hF : ((x.MtrG g.hOut).rimFold csL).F = (x.MtrG g.hOut).F + 4 * x.Sst.sites.length)
        (_ : 4 ≤ x.Sst.sites.length),
        ((x.MtrG g.hOut).rimFold csL).toMap.IsCycle
          (rectBoundaryCycleDet ((x.MtrG g.hOut).rimFold csL) ⟨(x.MtrG g.hOut).F + 2, by wr_omega⟩
            x.sp.XQ.length x.i1 x.iR x.jR x.j1
            ((lcFlagsFin (x.MtrG g.hOut) (trRG g).1).map fun z => ⟨z.1, by wr_omega⟩)
            ((lcFlagsFin (x.MtrG g.hOut) (trLG g).1).map fun z => ⟨z.1, by wr_omega⟩)) := by
  have cf := cutFacts_of h
  intro csL _ hcs
  subst hcs
  intro _ _
  have hle : (x.MtrG g.hOut).F ≤ (x.MrimH g.hOut g.hftr).F := by have := g.hrim; wr_omega
  have eR := bandRect_lcFlagsFin_lift (cf.trR g).2.2.1 hle
    (fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩) (fun _ => rfl)
  have eL := bandRect_lcFlagsFin_lift (cf.trL g).2.2.1 hle
    (fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩) (fun _ => rfl)
  have hc := cf.cyc g
  rw [ΓG, ← eR, ← eL] at hc
  exact hc

/-! The cut writes its tables in terms of the corners `csL` that it finds: its boundary cycle map is
`R = (x.MtrG g.hOut).rimFold csL`, and its boundary is built from the traced paths moved to the
flags of `R`. Since the corners are `csTrH`, the map `R` is `MrimH` (`cut_rim_eq`). The facts below
turn the tables of the cut into those of `MrimH`, `ΓG` and `MrectG`.

Each fact holds for any map `R` equal to `MrimH`, and its proof first replaces `R` by `MrimH`. Then
the two sides match word for word, up to the proofs inside flags. (Lean would also see that the
two sides are equal by unfolding `MrimH`, but checking the number of flags that way runs the
whole fold.) -/

/-- **The boundary cycle map of the cut is `MrimH`**, since its corners are `csTrH`. -/
theorem cut_rim_eq (g : x.Guards) {csL : List ℕ}
    (h2 : csL = findRimCornersDet (x.MtrG g.hOut) ⟨x.sp.R_st.map.F + 2, g.hftr⟩ x.Sst.sites) :
    (x.MtrG g.hOut).rimFold csL = x.MrimH g.hOut g.hftr := by
  subst h2
  rfl

/-- A map equal to `MrimH` has its flags. -/
theorem cut_F_eq (g : x.Guards) {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) :
    R.F = (x.MrimH g.hOut g.hftr).F := by
  rw [hR]

/-- The side mask of the boundary that the cut builds is `sideG`: once `R` is `MrimH`, the
traced paths, moved to its flags, are its lists of flags on the paths
(`bandRect_lcFlagsFin_lift`), so the boundary is `ΓG`. -/
theorem cut_sideMask (h : BandStripFacts x) (g : x.Guards)
    {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) (hp : (x.MtrG g.hOut).F + 2 < R.F)
    (hle : (x.MtrG g.hOut).F ≤ R.F) :
    lcSideMaskDet R.toMap
      (rectBoundaryCycleDet R ⟨(x.MtrG g.hOut).F + 2, hp⟩ x.sp.XQ.length x.i1 x.iR x.jR x.j1
        ((lcFlagsFin (x.MtrG g.hOut) (trRG g).1).map fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩)
        ((lcFlagsFin (x.MtrG g.hOut) (trLG g).1).map fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩))
      (rectInteriorSeedDet R ⟨(x.MtrG g.hOut).F + 2, hp⟩ x.i1) = sideG g := by
  revert hp hle
  rw [hR]
  intro hp hle
  rw [bandRect_lcFlagsFin_lift ((cutFacts_of h).trR g).2.2.1 hle
      (fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩) fun _ => rfl,
    bandRect_lcFlagsFin_lift ((cutFacts_of h).trL g).2.2.1 hle
      (fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩) fun _ => rfl]
  unfold sideG ΓG fSideG rRimG
  rfl

/-- **The side that the cut computes is `sideG`**: it is a `0/1` list that is `1` exactly on the
flags on the side of the inner flag, so it is the side mask (`bandRect_side_eq`), which is `sideG`
(`cut_sideMask`). -/
theorem cut_side (h : BandStripFacts x) (g : x.Guards)
    {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) (hp : (x.MtrG g.hOut).F + 2 < R.F)
    (hle : (x.MtrG g.hOut).F ≤ R.F) {side : List ℕ}
    (h5 : side.length = (x.MtrG g.hOut).F + 4 * x.Sst.sites.length)
    (h6 : ∀ z : Fin R.F, side.getD z.1 0 = 1 ↔
      R.SameFaceSide
        (rectBoundaryCycleDet R ⟨(x.MtrG g.hOut).F + 2, hp⟩ x.sp.XQ.length x.i1 x.iR x.jR x.j1
        ((lcFlagsFin (x.MtrG g.hOut) (trRG g).1).map fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩)
        ((lcFlagsFin (x.MtrG g.hOut) (trLG g).1).map fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩))
        (rectInteriorSeedDet R ⟨(x.MtrG g.hOut).F + 2, hp⟩ x.i1) z)
    (h7 : ∀ z < (x.MtrG g.hOut).F + 4 * x.Sst.sites.length,
      side.getD z 0 = 0 ∨ side.getD z 0 = 1)
    (hF : R.F = (x.MtrG g.hOut).F + 4 * x.Sst.sites.length) :
    side = sideG g :=
  (bandRect_side_eq (h5.trans hF.symm) h6 fun z hz => h7 z (by wr_omega)).trans
    (cut_sideMask h g hR hp hle)

/-- The cut keeps as many flags as `keptG`. -/
theorem cut_kept_length (g : x.Guards) {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) :
    (keptFlagsBySide R.toMap (sideG g)).length = (keptG g).length := by
  rw [hR]
  rfl

/-- **The turned boundary of the cut is `CG`**: turning the boundary by the side mask `sideG` is
turning it to the side of the inner flag (`bandRect_alignCycleBySideDet_eq`), and once `R` is
`MrimH`, the boundary of the cut is `ΓG` (`bandRect_lcFlagsFin_lift`). -/
theorem cut_C (h : BandStripFacts x) (g : x.Guards)
    {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) (hp : (x.MtrG g.hOut).F + 2 < R.F)
    (hle : (x.MtrG g.hOut).F ≤ R.F) :
    (R.toMap.alignCycleToSide
      (rectBoundaryCycleDet R ⟨(x.MtrG g.hOut).F + 2, hp⟩ x.sp.XQ.length x.i1 x.iR x.jR x.j1
        ((lcFlagsFin (x.MtrG g.hOut) (trRG g).1).map fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩)
        ((lcFlagsFin (x.MtrG g.hOut) (trLG g).1).map fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩))
      (rectInteriorSeedDet R ⟨(x.MtrG g.hOut).F + 2, hp⟩ x.i1)).map Fin.val =
      (CG g).map Fin.val := by
  revert hp hle
  rw [hR]
  intro hp hle
  have hs : ∀ z : Fin (x.MrimH g.hOut g.hftr).F, (sideG g).getD z.1 0 = 1 ↔
      (x.MrimH g.hOut g.hftr).toMap.SameFaceSide (ΓG g) (fSideG g) z :=
    fun z => lcSideMaskDet_getD_eq_one _ _ _ z
  rw [CG, bandRect_alignCycleBySideDet_eq hs,
    bandRect_lcFlagsFin_lift ((cutFacts_of h).trR g).2.2.1 hle
      (fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩) fun _ => rfl,
    bandRect_lcFlagsFin_lift ((cutFacts_of h).trL g).2.2.1 hle
      (fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩) fun _ => rfl]
  unfold ΓG fSideG rRimG
  rfl

/-- The label table of the boundary cycle map of the cut is that of `MrimH`. -/
theorem cut_lab (g : x.Guards) {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) (S : ℕ) :
    tab S R.labN = tab S (x.MrimH g.hOut g.hftr).labN := by
  rw [hR]

/-- The gluing table of the boundary cycle map of the cut is that of `MrimH`. -/
theorem cut_t2rim (g : x.Guards) {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) :
    mapT2Table R.toMap = mapT2Table (x.MrimH g.hOut g.hftr).toMap := by
  rw [hR]

/-- The flags that the cut keeps are `keptG`. -/
theorem cut_kept (g : x.Guards) {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) :
    (keptFlagsBySide R.toMap (sideG g)).map Fin.val = (keptG g).map Fin.val := by
  rw [hR]
  rfl

/-- The new numbers of the flags that the cut writes are `otnG`. -/
theorem cut_otn (g : x.Guards) {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) :
    oldToNewTable R.toMap (sideG g) = otnG g := by
  rw [hR]
  rfl

/-- **The peeled map of the cut is `MrectG`**, when it gets the labels of `G`: once `R` is
`MrimH`, the boundary of the cut is `ΓG` (`bandRect_lcFlagsFin_lift`). -/
theorem cut_peel (h : BandStripFacts x) (g : x.Guards)
    {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) (hp : (x.MtrG g.hOut).F + 2 < R.F)
    (hle : (x.MtrG g.hOut).F ≤ R.F) :
    rectPeelMapDet R
      (rectBoundaryCycleDet R ⟨(x.MtrG g.hOut).F + 2, hp⟩ x.sp.XQ.length x.i1 x.iR x.jR x.j1
        ((lcFlagsFin (x.MtrG g.hOut) (trRG g).1).map fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩)
        ((lcFlagsFin (x.MtrG g.hOut) (trLG g).1).map fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩))
      (sideG g) x.embVf = MrectG g := by
  revert hp hle
  rw [hR]
  intro hp hle
  rw [bandRect_lcFlagsFin_lift ((cutFacts_of h).trR g).2.2.1 hle
      (fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩) fun _ => rfl,
    bandRect_lcFlagsFin_lift ((cutFacts_of h).trL g).2.2.1 hle
      (fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩) fun _ => rfl]
  unfold MrectG ΓG rRimG
  rfl

/-- The flags and the gluing of the peeled map of the cut are those of `MrectG`: the labels do
not change them (`bandRect_peelMap_toMap`). -/
theorem cut_toMap (h : BandStripFacts x) (g : x.Guards)
    {R : NodeMap} (hR : R = x.MrimH g.hOut g.hftr) (hp : (x.MtrG g.hOut).F + 2 < R.F)
    (hle : (x.MtrG g.hOut).F ≤ R.F) (f : ℕ → ℕ) :
    (rectPeelMapDet R
      (rectBoundaryCycleDet R ⟨(x.MtrG g.hOut).F + 2, hp⟩ x.sp.XQ.length x.i1 x.iR x.jR x.j1
        ((lcFlagsFin (x.MtrG g.hOut) (trRG g).1).map fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩)
        ((lcFlagsFin (x.MtrG g.hOut) (trLG g).1).map fun z => ⟨z.1, lt_of_lt_of_le z.2 hle⟩))
      (sideG g) f).toMap = (MrectG g).toMap := by
  rw [bandRect_peelMap_toMap _ _ _ f x.embVf, cut_peel h g hR hp hle]

/-- **The cost of the cut is linear in the unit**: each of its terms is linear in the flags of
the boundary cycle map, the society vertices, the boundaries and the boundary, which fit in a slot.
-/
theorem cut_cost_le (h : BandStripFacts x) (g : x.Guards) (cap : ℕ) :
    bandRectCutCost (⟨x.MtrG g.hOut, cap, ⟨x.sp.R_st.map.F + 2, g.hftr⟩, x.Sst.sites,
      x.Sst.graph.n + 2, x.sp.XQ.length, x.i1, x.iR, x.jR, x.j1,
      lcFlagsFin (x.MtrG g.hOut) (trRG g).1, lcFlagsFin (x.MtrG g.hOut) (trLG g).1, 0,
      List.replicate x.Sst.graph.n 0⟩ : BandRectCutInput) ≤ 20000 * x.unit := by
  have cf := cutFacts_of h
  have hU0 := unit_eq (x := x)
  have hsl := Sst_sites_length (x := x)
  have hrim := rim_le h g
  have hgam := gamma_le h g
  obtain ⟨hi, hiX, hj, hjY⟩ := banks_of h
  have hΦR := bandRect_lcFlagsFin_length (cf.trR g).2.2.1
  have hΦL := bandRect_lcFlagsFin_length (cf.trL g).2.2.1
  simp only [bandRectCutCost, pcCornersCost, rectWalkRimArcCost, rectUnpackPeelTablesCost,
    peelMapSideCost, peelMapScanCost, peelMapBuildCost, markCycleFlagsCost, traceSideScanCost,
    alignCycleBySideCost, collectKeptFlagsCost, copyPeeledTablesCost, rewirePeelT1Cost,
    rectRelabelLabCost]
  wr_omega

/-- The boundary of the rectangle is not empty: it starts with the boundary cycle arc on `XQ`. -/
theorem CG_pos (h : BandStripFacts x) (g : x.Guards) : 0 < (CG g).length := by
  obtain ⟨hi, -, -, -⟩ := banks_of h
  simp only [CG, alignCycleBySideDet, ΓG, rectBoundaryCycleDet, List.length_map,
    List.length_append, List.length_range]
  wr_omega

/-- **The outer flag of the rectangle.** The first flag of the turned boundary, across the boundary
cycle map, is found among the kept flags. -/
theorem fRect_eq (h : BandStripFacts x) (g : x.Guards) :
    ((keptG g).map Fin.val).idxOf
        ((mapT2Table (x.MrimH g.hOut g.hftr).toMap).getD
          (((CG g).map Fin.val)[0]'(by rw [List.length_map]; exact CG_pos h g)) 0) =
      fRectG g := by
  have hc := CG_pos h g
  rw [List.getElem_map, mapT2Table_getD, bandRect_idxOf_map_val, fRectG,
    List.getD_eq_getElem _ _ hc]

/-- The first flag of the turned boundary is a flag of the boundary cycle map. -/
theorem CG_head_lt (h : BandStripFacts x) (g : x.Guards) :
    ((CG g).map Fin.val).getD 0 0 < (mapT2Table (x.MrimH g.hOut g.hftr).toMap).length := by
  have hc : 0 < ((CG g).map Fin.val).length := by rw [List.length_map]; exact CG_pos h g
  rw [mapT2Table_length, List.getD_eq_getElem _ _ hc, List.getElem_map]
  exact Fin.isLt _

/-- The flag across the first flag of the turned boundary fits in a word. -/
theorem CG_head_t2_lt {w : ℕ} (h : BandStripFacts x) (g : x.Guards)
    (hw : (x.MrimH g.hOut g.hftr).F < 2 ^ w) :
    (mapT2Table (x.MrimH g.hOut g.hftr).toMap).getD (((CG g).map Fin.val).getD 0 0) 0 <
      2 ^ w := by
  have hc : 0 < ((CG g).map Fin.val).length := by rw [List.length_map]; exact CG_pos h g
  rw [List.getD_eq_getElem _ _ hc, List.getElem_map, mapT2Table_getD]
  exact lt_trans (Fin.isLt _) hw

/-- **The outer flag of the rectangle**, as the last step of the cut phase finds it: the flag
across the first flag of the turned boundary, among the kept flags (`fRect_eq`). -/
theorem fRect_get (h : BandStripFacts x) (g : x.Guards) :
    ((keptG g).map Fin.val).idxOf
        ((mapT2Table (x.MrimH g.hOut g.hftr).toMap).getD (((CG g).map Fin.val).getD 0 0) 0) =
      fRectG g := by
  have hc : 0 < ((CG g).map Fin.val).length := by rw [List.length_map]; exact CG_pos h g
  rw [List.getD_eq_getElem _ _ hc]
  exact fRect_eq h g

/-- The kept flags are below the label table of the boundary cycle map, which has room `S`. -/
theorem kept_lt_tab (g : x.Guards) {S : ℕ} (hS : (x.MrimH g.hOut g.hftr).F ≤ S) :
    ∀ v ∈ (((keptG g).map Fin.val).drop 0).take (keptG g).length,
      v < (tab S (x.MrimH g.hOut g.hftr).labN).length := by
  intro v hv
  rw [List.drop_zero, List.take_of_length_le (by simp)] at hv
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv
  simp only [tab, List.length_map, List.length_range]
  have := z.2
  wr_omega

/-- **The labels of the kept flags**, read from the label table of the boundary cycle map, are the
labels of the peeled map (`bandRect_peel_labEnc`). -/
theorem kept_labs (g : x.Guards) {S : ℕ} (hS : (x.MrimH g.hOut g.hftr).F ≤ S) :
    ((((keptG g).map Fin.val).drop 0).take (keptG g).length).map
        (fun v => (tab S (x.MrimH g.hOut g.hftr).labN).getD v 0) =
      nodeMapLabEnc (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g)) := by
  rw [List.drop_zero, List.take_of_length_le (by simp)]
  exact bandRect_peel_labEnc _ _ _ hS

end BandStripRectInput

end

end MinorDecomp
