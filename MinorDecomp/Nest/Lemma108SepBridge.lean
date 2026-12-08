module

public import MinorDecomp.Nest.Lemma108PreSide
public import MinorDecomp.Nest.Lemma108LegsMath
public import MinorDecomp.Nest.Lemma108SideW
public import MinorDecomp.Flow.Corollaries
import MinorDecomp.Wram.FastArithHook

/-!
# The words of the separation step, as mathematics (a step of `splitEntry`)

The programs `l108NetM`, `l108Cut` and `l108PreSide` work on words: masks, lists and labels. This
file says what these words are for a drawn rectangle `dr`, whose picture comes from the drawing
`d` of Lemma 10.7 (`dr.pic = d.toPicture hP`).

* `netMV_markSet`, `keep_net`: the masks of `l108NetM` give the network `dr.net` on `dr.VallF`.
* `markSet_end0`, `markSet_end1`, `endsOk0`, `endsOk1`: the marks of the blue ends.
* `no_paths`: the pre of `l108Cut` on the flow, from `Drawn.no_flow`.
* `sepL`, `mem_sepL`: the cut of the flow gives the separation `Sep`, whose `Z₂` holds the
  vertices of the list `zList d S` that `l108Cut` writes (`Drawn.sepOfCut`).
* `preSideW_eq`: the words of `l108PreSide` are `sideWords n (preSide sp)`
  (`Drawn.sideWords_eq`).
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput.Drawn

variable {p B x M : ℕ} {D : ℕ → ℕ} {I : SplitInput p B x M} (dr : I.Drawn D)
  (d : dr.pc.in107.Drawing D) {hs : 0 < dr.pc.in107.s}
  (hP : dr.pc.in107.T.IsRays dr.pc.in107.hR dr.pc.in107.arcChoice dr.pc.in107.hN hs dr.pc.in107.P)

/-! ## The masks of the region at level `x` -/

theorem regVW_eq :
    l108RegVW d.parts I.S.graph.n x = setMask I.S.graph.n ((d.toPicture hP).regionV x) := by
  have hx := I.x_pos
  have h := Lemma107PlanarInput.regionV_mask d hP (i := x - 1)
    (show x - 1 < 3 * x + 2 by wr_omega)
  rw [show x - 1 + 1 = x by wr_omega] at h
  unfold l108RegVW
  rw [show 12 + x = 13 + (x - 1) by wr_omega,
    show 14 + 4 * x = 13 + (3 * dr.pc.in107.n + 2) + (x - 1) by
      show 14 + 4 * x = 13 + (3 * x + 2) + (x - 1); wr_omega]
  exact h

theorem regEW_eq :
    l108RegEW d.parts I.S.graph.m x = setMask I.S.graph.m ((d.toPicture hP).regionE x) := by
  have hx := I.x_pos
  have h := Lemma107PlanarInput.regionE_mask d hP (i := x - 1)
    (show x - 1 < 3 * x + 2 by wr_omega)
  rw [show x - 1 + 1 = x by wr_omega] at h
  unfold l108RegEW
  rw [show 16 + 7 * x = 13 + 2 * (3 * dr.pc.in107.n + 2) + (x - 1) by
      show 16 + 7 * x = 13 + 2 * (3 * x + 2) + (x - 1); wr_omega,
    show 18 + 10 * x = 13 + 3 * (3 * dr.pc.in107.n + 2) + (x - 1) by
      show 18 + 10 * x = 13 + 3 * (3 * x + 2) + (x - 1); wr_omega]
  exact h

variable {dr} in
include hP in
theorem regVW_getD (hpic : dr.pic = d.toPicture hP) {v : ℕ} (hv : v < I.S.graph.n) :
    0 < (l108RegVW d.parts I.S.graph.n x).getD v 0 ↔ v ∈ dr.pic.regionV x := by
  classical
  rw [regVW_eq dr d hP, Lemma107PlanarInput.setMask_getD hv]
  have hR : v ∈ dr.pic.regionV x ↔ v ∈ (d.toPicture hP).regionV x := by
    rw [hpic]; exact Iff.rfl
  rw [hR]
  by_cases h : v ∈ (d.toPicture hP).regionV x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ⟨fun _ => h, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h1 => absurd h1 h⟩

variable {dr} in
include hP in
theorem regEW_getD (hpic : dr.pic = d.toPicture hP) {e : ℕ} (he : e < I.S.graph.m) :
    0 < (l108RegEW d.parts I.S.graph.m x).getD e 0 ↔ e ∈ dr.pic.regionE x := by
  classical
  rw [regEW_eq dr d hP, Lemma107PlanarInput.setMask_getD he]
  have hR : e ∈ dr.pic.regionE x ↔ e ∈ (d.toPicture hP).regionE x := by
    rw [hpic]; exact Iff.rfl
  rw [hR]
  by_cases h : e ∈ (d.toPicture hP).regionE x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ⟨fun _ => h, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h1 => absurd h1 h⟩

/-! ## The network -/

theorem gap_len (o : Fin BandKind.planar.openings) :
    partStart dr.pc.in107.parts (6 + o.1) - partStart dr.pc.in107.parts (5 + o.1) =
      dr.pc.in107.nG o := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  have hl := Lemma107PlanarInput.parts_length' (J := dr.pc.in107)
  rw [show 6 + o.1 = 5 + o.1 + 1 by wr_omega, partStart_succ _ (by wr_omega),
    Lemma107PlanarInput.parts_getD_gap, List.length_ofFn]
  wr_omega

theorem legsVW_eq (o : Fin BandKind.planar.openings) :
    l108LegsVW d.parts dr.pc.in107.parts I.t o.1 = Lemma107PlanarInput.legVW d o := by
  unfold l108LegsVW Lemma107PlanarInput.legVW
  rw [gap_len dr o]
  rfl

theorem legsEW_eq (o : Fin BandKind.planar.openings) :
    l108LegsEW d.parts dr.pc.in107.parts I.t I.t o.1 = Lemma107PlanarInput.legEW d o := by
  unfold l108LegsEW Lemma107PlanarInput.legEW
  rw [gap_len dr o]
  rfl

/-- The mask of the vertices of the network that `l108NetM` writes. -/
noncomputable def netMV : List ℕ :=
  l108Put (l108RegVW d.parts I.S.graph.n x) (l108LegsVW d.parts dr.pc.in107.parts I.t 0 ++
    l108LegsVW d.parts dr.pc.in107.parts I.t 1) 1

/-- The mask of the edges of the network that `l108NetM` writes. -/
noncomputable def netME : List ℕ :=
  l108Put (l108RegEW d.parts I.S.graph.m x) (l108LegsEW d.parts dr.pc.in107.parts I.t I.t 0 ++
    l108LegsEW d.parts dr.pc.in107.parts I.t I.t 1) 1

theorem netMV_length : (netMV dr d).length = I.S.graph.n := by
  simp only [netMV, l108Put_length, l108RegVW, l108Or3W_length]

theorem netME_length : (netME dr d).length = I.S.graph.m := by
  simp only [netME, l108Put_length, l108RegEW, l108Or3W_length]

variable {dr} in
theorem netMV_getD (hpic : dr.pic = d.toPicture hP) {v : ℕ} (hv : v < I.S.graph.n) :
    0 < (netMV dr d).getD v 0 ↔ v ∈ dr.netV := by
  have h0 : l108LegsVW d.parts dr.pc.in107.parts I.t 0 = Lemma107PlanarInput.legVW d opL :=
    legsVW_eq dr d opL
  have h1 : l108LegsVW d.parts dr.pc.in107.parts I.t 1 = Lemma107PlanarInput.legVW d opR :=
    legsVW_eq dr d opR
  unfold netMV
  rw [regVW_eq dr d hP, h0, h1]
  exact netV_mask dr d hP hpic hv

variable {dr} in
theorem netME_getD (hpic : dr.pic = d.toPicture hP) {e : ℕ} (he : e < I.S.graph.m) :
    0 < (netME dr d).getD e 0 ↔ e ∈ dr.netE := by
  have h0 : l108LegsEW d.parts dr.pc.in107.parts I.t I.t 0 = Lemma107PlanarInput.legEW d opL :=
    legsEW_eq dr d opL
  have h1 : l108LegsEW d.parts dr.pc.in107.parts I.t I.t 1 = Lemma107PlanarInput.legEW d opR :=
    legsEW_eq dr d opR
  unfold netME
  rw [regEW_eq dr d hP, h0, h1]
  exact netE_mask dr d hP hpic he

variable {dr} in
/-- **The vertex mask of `l108NetM` marks the vertices of the network.** -/
theorem netMV_markSet (hpic : dr.pic = d.toPicture hP) :
    Flow.markSet (netMV dr d) = (dr.VallF : Set ℕ) := by
  ext v
  unfold Flow.markSet
  rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_VallF, netMV_length]
  constructor
  · rintro ⟨hv, hne⟩
    exact (netMV_getD d hP hpic hv).mp (Nat.pos_of_ne_zero hne)
  · intro h
    have hv : v < I.S.graph.n := dr.netSub_isSubgraph.1 v h
    exact ⟨hv, ((netMV_getD d hP hpic hv).mpr h).ne'⟩

variable {dr} in
/-- **The graph of the edge mask of `l108NetM` is the network.** -/
theorem keep_net (hpic : dr.pic = d.toPicture hP) : l108Keep I.S.graph (netME dr d) = dr.net :=
  l108Keep_eq fun _ hj => netME_getD d hP hpic hj

/-! ## The blue ends and the flow -/

theorem bb0_eq : l108BB0 I.t = I.blueBase 0 := by
  unfold l108BB0 blueBase; simp

theorem bb1_eq : l108BB1 I.t x = I.blueBase 1 := by
  unfold l108BB1 blueBase; simp

theorem markSet_end0 :
    Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB0 I.t) x) =
      (blueEnds I 0 : Set ℕ) := by
  rw [bb0_eq]; exact I.markSet_blueEnds 0

theorem markSet_end1 :
    Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB1 I.t x) x) =
      (blueEnds I 1 : Set ℕ) := by
  rw [bb1_eq]; exact I.markSet_blueEnds 1

theorem endsOk0 : L108EndsOk (encodeBankedCylinder I.cyl) (l108BB0 I.t) x I.S.graph.n := by
  rw [bb0_eq]; exact I.blueEnds_ok 0

theorem endsOk1 : L108EndsOk (encodeBankedCylinder I.cyl) (l108BB1 I.t x) x I.S.graph.n := by
  rw [bb1_eq]; exact I.blueEnds_ok 1

variable {dr} in
/-- **No `k = 2B - 1` disjoint paths between the blue gaps** in the network of the masks, the pre
of `l108Cut` (from `Drawn.no_flow`). -/
theorem no_paths (hpic : dr.pic = d.toPicture hP) (hBx : B ≤ x) :
    ¬ ∃ ps, Flow.IsDisjointABPaths (l108Keep I.S.graph (netME dr d))
      (Flow.markSet (netMV dr d))
      (Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB0 I.t) x))
      (Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB1 I.t x) x))
      ps ∧ ps.length = 2 * B - 1 := by
  rintro ⟨ps, hps, hlen⟩
  rw [keep_net d hP hpic, netMV_markSet d hP hpic, markSet_end0, markSet_end1] at hps
  have h := Flow.isDisjointABPaths_to_hasDisjointPathsIn hps
  rw [hlen] at h
  exact dr.no_flow hBx h

/-! ## The boundary cycles -/

theorem rimW_x (o : Fin BandKind.planar.openings) :
    l108RimW d.words o.1 x = ((d.sph o).D I.lvx).verts ∧ L108RimOk d.words o.1 x := by
  have h := Lemma107PlanarInput.rimW_eq d o I.lvx
  rw [lvx_succ] at h
  exact h

include hP in
theorem rimW_lt' (o : Fin BandKind.planar.openings) {v : ℕ} (hv : v ∈ l108RimW d.words o.1 x) :
    v < I.S.graph.n := by
  rw [(rimW_x dr d o).1] at hv
  exact Lemma107PlanarInput.rimW_lt d hP o I.lvx hv

variable {dr} in
theorem rimMask_getD (hpic : dr.pic = d.toPicture hP) (o : Fin BandKind.planar.openings)
    {v : ℕ} (hv : v < I.S.graph.n) :
    (l108RimMask I.S.graph.n d.words o.1 x).getD v 0 = 0 ↔ v ∉ (dr.pic.Dcyc o I.lvx).verts := by
  have hD : (dr.pic.Dcyc o I.lvx).verts = ((d.sph o).D I.lvx).verts := by rw [hpic]; rfl
  unfold l108RimMask
  rw [l108Put_getD _ _ _ (by simpa using hv), (rimW_x dr d o).1, hD]
  by_cases h : v ∈ ((d.sph o).D I.lvx).verts
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact ⟨fun h1 => absurd h1 one_ne_zero, fun h1 => absurd h h1⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), List.getD_replicate (h := hv)]
    exact ⟨fun _ => h, fun _ => rfl⟩

/-! ## The separation from the cut -/

/-- The list `Z₂` that `l108Cut` writes for the cut `S` of the flow. -/
noncomputable def zList (S : List ℕ) : List ℕ :=
  l108FiltW S (l108RegVW d.parts I.S.graph.n x) (l108RimMask I.S.graph.n d.words 0 x)
    (l108RimMask I.S.graph.n d.words 1 x)

variable {dr} in
theorem mem_zList (hpic : dr.pic = d.toPicture hP) {S : List ℕ} (hS : ∀ v ∈ S, v < I.S.graph.n)
    {v : ℕ} :
    v ∈ zList dr d S ↔ v ∈ S.toFinset ∩ (dr.VJF \ (dr.rimF opL ∪ dr.rimF opR)) := by
  unfold zList l108FiltW
  rw [List.mem_filter, Finset.mem_inter, List.mem_toFinset, Finset.mem_sdiff, Finset.mem_union,
    mem_VJF, mem_rimF, mem_rimF]
  constructor
  · rintro ⟨hvS, hd⟩
    have hv := hS v hvS
    simp only [decide_eq_true_eq] at hd
    refine ⟨hvS, (regVW_getD d hP hpic hv).mp hd.1, ?_⟩
    rintro (h | h)
    · exact (rimMask_getD d hP hpic opL hv).mp hd.2.1 h
    · exact (rimMask_getD d hP hpic opR hv).mp hd.2.2 h
  · rintro ⟨hvS, hR, hrim⟩
    have hv := hS v hvS
    refine ⟨hvS, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨(regVW_getD d hP hpic hv).mpr hR,
      (rimMask_getD d hP hpic opL hv).mpr fun h => hrim (Or.inl h),
      (rimMask_getD d hP hpic opR hv).mpr fun h => hrim (Or.inr h)⟩

variable {dr} in
/-- The cut of the flow separates the blue gaps in the network. -/
theorem cut_sep (hpic : dr.pic = d.toPicture hP) {S : List ℕ}
    (hSep : Flow.IsABSeparator (l108Keep I.S.graph (netME dr d)) (Flow.markSet (netMV dr d))
      (Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB0 I.t) x))
      (Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB1 I.t x) x))
      {v | v ∈ S}) :
    dr.net.IsSeparatorIn dr.VallF (blueEnds I 0) (blueEnds I 1) S.toFinset := by
  rw [keep_net d hP hpic, netMV_markSet d hP hpic, markSet_end0, markSet_end1] at hSep
  have hS : ({v | v ∈ S} : Set ℕ) = (S.toFinset : Set ℕ) := by
    ext v; simp
  rw [hS] at hSep
  exact Flow.isABSeparator_to_isSeparatorIn hSep

variable {dr} in
/-- **The separation `Sep` from the cut `S` of the flow** (`Drawn.sepOfCut`). -/
noncomputable def sepL (hpic : dr.pic = d.toPicture hP) (hBx : 2 * B + 2 ≤ x) {S : List ℕ}
    (hSep : Flow.IsABSeparator (l108Keep I.S.graph (netME dr d)) (Flow.markSet (netMV dr d))
      (Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB0 I.t) x))
      (Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB1 I.t x) x))
      {v | v ∈ S}) (hnd : S.Nodup) (hc : S.length < 2 * B - 1) : dr.Sep :=
  dr.sepOfCut hBx S.toFinset (cut_sep d hP hpic hSep)
    (by rw [List.toFinset_card_of_nodup hnd]; exact hc)

variable {dr} in
/-- **`Z₂` of the separation holds the words of the list that `l108Cut` writes.** -/
theorem mem_sepL (hpic : dr.pic = d.toPicture hP) (hBx : 2 * B + 2 ≤ x) {S : List ℕ}
    (hSep : Flow.IsABSeparator (l108Keep I.S.graph (netME dr d)) (Flow.markSet (netMV dr d))
      (Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB0 I.t) x))
      (Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB1 I.t x) x))
      {v | v ∈ S}) (hnd : S.Nodup) (hc : S.length < 2 * B - 1) {v : ℕ} :
    v ∈ zList dr d S ↔ v ∈ (sepL d hP hpic hBx hSep hnd hc).Z := by
  have hS : ∀ v ∈ S, v < I.S.graph.n := fun v hv => by
    have h := (hSep.1 (show v ∈ {v | v ∈ S} from hv)).1
    rwa [netMV_length] at h
  rw [mem_zList d hP hpic hS]
  rfl

/-! ## The facts that the programs need -/

theorem parts_len : d.parts.length = 28 + 12 * x := by
  rw [Lemma107PlanarInput.parts_length]
  show 20 + 4 * (3 * x + 2) = _
  wr_omega

theorem insideV_len (o : Fin BandKind.planar.openings) {i j : ℕ} (hi : i < 3 * x + 2)
    (hj : j = 13 + (o.1 * (3 * x + 2) + i)) : (d.parts.getD j []).length = I.S.graph.n := by
  rw [hj]
  exact (congrArg List.length (Lemma107PlanarInput.parts_getD_insideV d o ⟨i, hi⟩)).trans
    (Lemma107PlanarInput.setMask_length _ _)

theorem insideE_len (o : Fin BandKind.planar.openings) {i j : ℕ} (hi : i < 3 * x + 2)
    (hj : j = 13 + 2 * (3 * x + 2) + (o.1 * (3 * x + 2) + i)) :
    (d.parts.getD j []).length = I.S.graph.m := by
  rw [hj]
  exact (congrArg List.length (Lemma107PlanarInput.parts_getD_insideE d o ⟨i, hi⟩)).trans
    (Lemma107PlanarInput.setMask_length _ _)

/-- The lengths of the parts of the drawing that the programs read. -/
theorem part_lens :
    (d.parts.getD 2 []).length = I.S.graph.n ∧ (d.parts.getD (12 + x) []).length = I.S.graph.n ∧
    (d.parts.getD (14 + 4 * x) []).length = I.S.graph.n ∧
    (d.parts.getD 3 []).length = I.S.graph.m ∧
    (d.parts.getD (16 + 7 * x) []).length = I.S.graph.m ∧
    (d.parts.getD (18 + 10 * x) []).length = I.S.graph.m ∧
    (d.parts.getD (12 + 2 * x) []).length = I.S.graph.n ∧
    (d.parts.getD (14 + 5 * x) []).length = I.S.graph.n := by
  have hx := I.x_pos
  refine ⟨?_, insideV_len dr d opL (i := x - 1) (by wr_omega) (by show _ = 13 + (0 * _ + _); wr_omega),
    insideV_len dr d opR (i := x - 1) (by wr_omega) (by show _ = 13 + (1 * _ + _); wr_omega), ?_,
    insideE_len dr d opL (i := x - 1) (by wr_omega) (by show _ = _ + (0 * _ + _); wr_omega),
    insideE_len dr d opR (i := x - 1) (by wr_omega) (by show _ = _ + (1 * _ + _); wr_omega),
    insideV_len dr d opL (i := 2 * x - 1) (by wr_omega) (by show _ = 13 + (0 * _ + _); wr_omega),
    insideV_len dr d opR (i := 2 * x - 1) (by wr_omega) (by show _ = 13 + (1 * _ + _); wr_omega)⟩
  · exact (congrArg List.length (Lemma107PlanarInput.parts_getD_Vout d)).trans
      (Lemma107PlanarInput.setMask_length _ _)
  · exact (congrArg List.length (Lemma107PlanarInput.parts_getD_Eout d)).trans
      (Lemma107PlanarInput.setMask_length _ _)

include hP in
/-- The legs of opening `o` meet the facts that `l108NetM` needs. -/
theorem netLegs (o : Fin BandKind.planar.openings) :
    L108NetLegs d.parts dr.pc.in107.parts I.S.graph.n I.S.graph.m I.t I.t o.1 := by
  intro k hk
  rw [gap_len dr o] at hk
  exact Lemma107PlanarInput.legOk d hP o (List.length_replicate ..) (List.length_replicate ..) hk

theorem in107_bound :
    partStart dr.pc.in107.parts 0 + 10 + 2 * I.t + I.t < (encParts dr.pc.in107.parts).length := by
  have h1 := Lemma107PlanarInput.cyl_length_ge (J := dr.pc.in107)
  have h2 : partStart dr.pc.in107.parts 0 + (encodeCylinder dr.pc.in107.T dr.pc.in107.hR
      dr.pc.in107.arcChoice dr.pc.in107.hN dr.pc.in107.P).length ≤
      (encParts dr.pc.in107.parts).length := Lemma107PlanarInput.cyl_le_enc (J := dr.pc.in107)
  have hs : dr.pc.in107.s = I.t := rfl
  have hK : dr.pc.in107.K = I.t := rfl
  wr_omega

include hP in
/-- The boundary cycle of opening `o` meets the facts that `l108RimSeg` and `l108RimLab` need. -/
theorem rimOk (o : Fin BandKind.planar.openings) :
    L108RimOk (encParts d.parts) o.1 x ∧ ∀ v ∈ l108RimW (encParts d.parts) o.1 x,
      v < I.S.graph.n :=
  ⟨(rimW_x dr d o).2, fun _ hv => rimW_lt' dr d hP o hv⟩

/-- The vertices of a separator of the masks are vertices of the graph. -/
theorem sep_lt {S : List ℕ}
    (hSep : Flow.IsABSeparator (l108Keep I.S.graph (netME dr d)) (Flow.markSet (netMV dr d))
      (Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB0 I.t) x))
      (Flow.markSet (l108EndMask I.S.graph.n (encodeBankedCylinder I.cyl) (l108BB1 I.t x) x))
      {v | v ∈ S}) : ∀ v ∈ S, v < I.S.graph.n := fun v hv => by
  have h := (hSep.1 (show v ∈ {v | v ∈ S} from hv)).1
  rwa [netMV_length] at h

/-! ## The side words -/

theorem zMask_getD (sp : dr.Sep) {Zl : List ℕ} (hZ : ∀ v, v ∈ Zl ↔ v ∈ sp.Z) {a : ℕ}
    (ha : a < I.S.graph.n) : (l108ZMask I.S.graph.n Zl).getD a 0 = 0 ↔ a ∉ sp.Z := by
  unfold l108ZMask
  rw [l108Put_getD _ _ _ (by simpa using ha), ← hZ a]
  by_cases h : a ∈ Zl
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact ⟨fun h1 => absurd h1 one_ne_zero, fun h1 => absurd h h1⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), List.getD_replicate (h := ha)]
    exact ⟨fun _ => h, fun _ => rfl⟩

variable {dr} in
/-- **The graph of `l108PreSide` is the region without the edges at `Z₂`** (`GOff`). -/
theorem offG_eq (hpic : dr.pic = d.toPicture hP) (sp : dr.Sep) {Zl : List ℕ}
    (hZ : ∀ v, v ∈ Zl ↔ v ∈ sp.Z) : l108OffG I.S.graph d.parts Zl x = GOff sp := by
  unfold l108OffG GOff
  refine l108Keep_eq fun j hj => ?_
  have hjl : j < I.S.graph.edges.length := hj
  have hed : I.S.graph.edges.getD j (0, 0) = I.S.graph.edge ⟨j, hj⟩ :=
    List.getD_eq_getElem _ _ hjl
  have hends := I.hS.1 _ (List.getElem_mem hjl)
  have hR := regEW_getD d hP hpic hj
  have h1 := zMask_getD dr sp hZ (a := (I.S.graph.edge ⟨j, hj⟩).1) hends.1
  have h2 := zMask_getD dr sp hZ (a := (I.S.graph.edge ⟨j, hj⟩).2) hends.2
  rw [l108EdgeOffW_getD _ _ _ hj, hed]
  show _ ↔ j ∈ dr.pic.regionE x ∧ ∃ h : j < I.S.graph.m,
    (I.S.graph.edge ⟨j, h⟩).1 ∉ sp.Z ∧ (I.S.graph.edge ⟨j, h⟩).2 ∉ sp.Z
  constructor
  · intro hpos
    by_cases hc : 0 < (l108RegEW d.parts I.S.graph.m x).getD j 0 ∧
        (l108ZMask I.S.graph.n Zl).getD (I.S.graph.edge ⟨j, hj⟩).1 0 = 0 ∧
        (l108ZMask I.S.graph.n Zl).getD (I.S.graph.edge ⟨j, hj⟩).2 0 = 0
    · exact ⟨hR.mp hc.1, hj, h1.mp hc.2.1, h2.mp hc.2.2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hpos
      exact absurd hpos (lt_irrefl 0)
  · rintro ⟨hr, _, ha, hb⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hR.mpr hr, h1.mpr ha, h2.mpr hb⟩)]
    exact Nat.one_pos

variable {dr} in
theorem annulus_getD (hpic : dr.pic = d.toPicture hP) (o : Fin BandKind.planar.openings)
    {j : ℕ} (hj : j = 13 + (o.1 * (3 * x + 2) + (2 * x - 1))) {v : ℕ} (hv : v < I.S.graph.n) :
    0 < ((encParts d.parts).drop (partStart d.parts j)).getD v 0 ↔
      v ∈ (dr.pic.inside o I.lv2).verts := by
  classical
  have ho := o.2
  simp only [BandKind.openings] at ho
  have hx := I.x_pos
  have hpart : d.parts.getD j [] = setMask I.S.graph.n ((d.sph o).insideV I.lv2) := by
    rw [hj]; exact Lemma107PlanarInput.parts_getD_insideV d o I.lv2
  have hl := Lemma107PlanarInput.parts_length d
  have hjl : j < d.parts.length := by
    rw [hl, hj]
    show 13 + (o.1 * (3 * x + 2) + (2 * x - 1)) < 20 + 4 * (3 * x + 2)
    have : o.1 * (3 * x + 2) ≤ 1 * (3 * x + 2) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  have hw : (encParts d.parts).getD (partStart d.parts j + v) 0 = (d.parts.getD j []).getD v 0 :=
    Lemma107PlanarInput.words_getD_part d hjl
      (by rw [hpart, Lemma107PlanarInput.setMask_length]; exact hv)
  have hin : v ∈ (dr.pic.inside o I.lv2).verts ↔ v ∈ (d.sph o).insideV I.lv2 := by
    rw [hpic]; exact Iff.rfl
  rw [l108_getD_drop, hw, hpart, Lemma107PlanarInput.setMask_getD hv, hin]
  by_cases h : v ∈ (d.sph o).insideV I.lv2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ⟨fun _ => h, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h1 => absurd h1 h⟩

variable {dr} in
/-- **The words of `l108PreSide` are the side words before the fans**, `sideWords n (preSide sp)`,
for labels of the components of its graph. -/
theorem preSideW_eq (hpic : dr.pic = d.toPicture hP) (sp : dr.Sep) {Zl Lab : List ℕ} {c : ℕ}
    (hZ : ∀ v, v ∈ Zl ↔ v ∈ sp.Z)
    (hLab : Wram.IsCompLabels (l108OffG I.S.graph d.parts Zl x) c Lab) :
    l108PreSideW I.S.graph.n d.parts Zl Lab x = sideWords I.S.graph.n (preSide sp) := by
  have hx := I.x_pos
  rw [offG_eq d hP hpic sp hZ] at hLab
  rw [sideWords_eq (A0 := (encParts d.parts).drop (partStart d.parts (12 + 2 * x)))
    (A1 := (encParts d.parts).drop (partStart d.parts (14 + 5 * x)))
    (V := l108RegVW d.parts I.S.graph.n x) (Zm := l108ZMask I.S.graph.n Zl)
    (fun v hv => annulus_getD d hP hpic opL (by show _ = 13 + (0 * _ + _); wr_omega) hv)
    (fun v hv => annulus_getD d hP hpic opR (by show _ = 13 + (1 * _ + _); wr_omega) hv)
    (fun v hv => regVW_getD d hP hpic hv) (fun v hv => zMask_getD dr sp hZ hv) hLab]
  unfold l108PreSideW
  congr 1
  have hD : ∀ o : Fin BandKind.planar.openings,
      (dr.pic.Dcyc o I.lvx).verts = l108RimW d.words o.1 x := fun o => by
    rw [(rimW_x dr d o).1, hpic]; rfl
  unfold l108SideLW rimLabs
  rw [hD opL, hD opR]
  rfl

end SplitInput.Drawn

end

end MinorDecomp
