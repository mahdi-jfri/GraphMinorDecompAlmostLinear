module

public import MinorDecomp.Nest.Lemma108Side
import MinorDecomp.Wram.FastArithHook

/-!
# The fan network of a side

The witness step of Lemma 10.8 works "inside `D_{2x}^v` with its red legs
attached". This file builds that network for opening `o` and shows that it joins a vertex `z` of
the part `J_o` of side `o` to every red target.

* `HV`: the vertices of side `o` in the region at level `2x` that miss `Z₂`.
* `GH`: the graph of the region edges at level `2x` and the edges of the red legs of gap `o`.
* `walkIn_target`: a walk of `GH` inside `HV` joins `z` to the first vertex of each red leg on the
  boundary cycle `D_{2x}`, its red target. Indeed `J_o` joins `z` to the boundary cycle `D_x`, this
  cycle meets every red leg, and the leg runs out to `D_{2x}`. A tail of the fan ends at a red
  target and then follows its leg out to the society.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Walks inside a set -/

/-- `a` and `b` are joined by a walk of `G` whose vertices lie in `s`. -/
def WalkIn (G : SimpleGraph ℕ) (s : Set ℕ) (a b : ℕ) : Prop :=
  ∃ w : G.Walk a b, ∀ y ∈ w.support, y ∈ s

namespace WalkIn

variable {G G' : SimpleGraph ℕ} {s s' : Set ℕ} {a b c : ℕ}

theorem refl (h : a ∈ s) : WalkIn G s a a :=
  ⟨SimpleGraph.Walk.nil, fun y hy => by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
    exact hy ▸ h⟩

theorem trans (h₁ : WalkIn G s a b) (h₂ : WalkIn G s b c) : WalkIn G s a c := by
  obtain ⟨w₁, h₁⟩ := h₁
  obtain ⟨w₂, h₂⟩ := h₂
  refine ⟨w₁.append w₂, fun y hy => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff] at hy
  rcases hy with hy | hy
  · exact h₁ y hy
  · exact h₂ y hy

theorem symm (h : WalkIn G s a b) : WalkIn G s b a := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.reverse, fun y hy => ?_⟩
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
  exact hw y hy

theorem mono (hG : G ≤ G') (hs : s ⊆ s') (h : WalkIn G s a b) : WalkIn G' s' a b := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.mapLe hG, fun y hy => ?_⟩
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hy
  exact hs (hw y hy)

theorem of_adj (h : G.Adj a b) (ha : a ∈ s) (hb : b ∈ s) : WalkIn G s a b := by
  refine ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, fun y hy => ?_⟩
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ha
  · exact hb

theorem of_induce_walk : ∀ {a' b' : s}, (G.induce s).Walk a' b' → WalkIn G s a'.1 b'.1
  | _, _, .nil => refl (Subtype.prop _)
  | _, _, .cons h p => trans (of_adj h (Subtype.prop _) (Subtype.prop _)) (of_induce_walk p)

theorem of_reachable {ha : a ∈ s} {hb : b ∈ s}
    (h : (G.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩) : WalkIn G s a b := by
  obtain ⟨p⟩ := h
  exact of_induce_walk p

theorem to_reachable (h : WalkIn G s a b) (ha : a ∈ s) (hb : b ∈ s) :
    (G.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨w, hw⟩ := h
  have hc := w.connected_induce_support
  have hreach := hc.preconnected ⟨a, w.start_mem_support⟩ ⟨b, w.end_mem_support⟩
  exact hreach.map (SimpleGraph.induceHomOfLE G (fun y hy => hw y hy)).toHom

/-- A vertex on a walk inside `s` is joined to its start inside `s`. -/
theorem of_mem_support (w : G.Walk a b) (hw : ∀ y ∈ w.support, y ∈ s) {y : ℕ}
    (hy : y ∈ w.support) : WalkIn G s a y :=
  ⟨w.takeUntil y hy, fun y' hy' => hw y' (w.support_takeUntil_subset_support hy hy')⟩

end WalkIn

/-- The vertices of a path whose edges lie in `E` are joined inside the path. -/
theorem Path.walkIn_keepEdges {G : Graph} {V E' E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E')
    (hE : ∀ e ∈ P.edges, e ∈ E) (i j : ℕ) (hi : i < P.verts.length) (hj : j < P.verts.length) :
    WalkIn (G.keepEdges E).adj {v | v ∈ P.verts} P.verts[i] P.verts[j] :=
  (WalkIn.of_reachable (Path.reachable_keepEdges hP hE i hi)).symm.trans
    (WalkIn.of_reachable (Path.reachable_keepEdges hP hE j hj))

/-- The vertices of a cycle whose edges lie in `E` are joined inside the cycle. -/
theorem Cycle.walkIn_keepEdges {G : Graph} {E : Set ℕ} {C : Cycle} (hC : C.IsCycleIn G)
    (hE : ∀ e ∈ C.edges, e ∈ E) {a b : ℕ} (ha : a ∈ C.verts) (hb : b ∈ C.verts) :
    WalkIn (G.keepEdges E).adj {v | v ∈ C.verts} a b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  exact (WalkIn.of_reachable (Cycle.reachable_keepEdges hC hE i hi)).symm.trans
    (WalkIn.of_reachable (Cycle.reachable_keepEdges hC hE j hj))

/-! ## The entry indices of a gap radial path -/

namespace BandPicture

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- A gap radial path reaches a farther cycle first. -/
theorem entry_lt {o : Fin κ.openings} {k : Fin (nG o)} {i i' : Fin (3 * n + 2)} (hii' : i < i') :
    pic.entry o k i' < pic.entry o k i := by
  obtain ⟨hc, hD, _, _⟩ := pic.entry_spec o k i
  obtain ⟨_, hD', hbefore', _⟩ := pic.entry_spec o k i'
  have hin := pic.Dcyc_sub_inside hD
  by_contra hle
  rcases Nat.eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
  · rw [← heq] at hD'
    exact pic.not_Dcyc_of_lt hii' hin hD'
  · exact (hbefore' _ hlt).2 o (pic.inside_le (le_of_lt hii') hin)

end BandPicture

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

theorem redLeg_injective (o : ℕ) : Function.Injective (I.redLeg o) := by
  intro j j' h
  have := congrArg Fin.val h
  unfold redLeg at this
  split_ifs at this <;> simp only at this <;> exact Fin.ext (by wr_omega)

theorem redRay_injective : Function.Injective I.redRay := by
  intro a b h
  have := congrArg Fin.val h
  simp only [redRay] at this
  exact Fin.ext this

namespace Drawn

variable {dr : I.Drawn D}

/-! ## The red legs of a gap -/

variable (dr) in
/-- The red leg `i` of gap `o`, as a chosen gap radial path of `o`. -/
noncomputable def redK (o : Fin BandKind.planar.openings) (i : Fin x) : Fin (dr.pc.nG o) :=
  Classical.choose (dr.pc.exists_gap_of_mem (dr.pc.redLeg_mem o i))

theorem redK_spec (o : Fin BandKind.planar.openings) (i : Fin x) :
    dr.pc.gap o (dr.redK o i) = I.rotIdx dr.pc.shift (I.redRay (I.redLeg o.1 i)) :=
  Classical.choose_spec (dr.pc.exists_gap_of_mem (dr.pc.redLeg_mem o i))

theorem redK_ray (o : Fin BandKind.planar.openings) (i : Fin x) :
    I.rotRay dr.pc.shift (dr.pc.gap o (dr.redK o i)) = I.cyl.red (I.redLeg o.1 i) := by
  rw [redK_spec, I.rotRay_rotIdx dr.pc.shift_le, I.allRadials_redRay]

theorem gap_redK_injective (o : Fin BandKind.planar.openings) :
    Function.Injective fun i => dr.pc.gap o (dr.redK o i) := by
  intro i i' h
  simp only [redK_spec] at h
  exact redLeg_injective o.1 (redRay_injective (I.rotIdx_injective dr.pc.shift_le h))

variable (dr) in
/-- The red leg `i` of gap `o` as a path. -/
noncomputable def rray (o : Fin BandKind.planar.openings) (i : Fin x) : Path :=
  I.rotRay dr.pc.shift (dr.pc.gap o (dr.redK o i))

theorem rray_disj {o : Fin BandKind.planar.openings} {i i' : Fin x} (h : i ≠ i') {v : ℕ}
    (hv : v ∈ (dr.rray o i).verts) : v ∉ (dr.rray o i').verts :=
  dr.rays_disj (fun e => h (gap_redK_injective o e)) hv

variable (dr) in
/-- The index of the first vertex of the red leg `i` of gap `o` on the boundary cycle `D_{2x}`. -/
noncomputable def e2 (o : Fin BandKind.planar.openings) (i : Fin x) : ℕ :=
  dr.pic.entry o (dr.redK o i) I.lv2

variable (dr) in
/-- The index of the first vertex of the red leg `i` of gap `o` on the boundary cycle `D_x`. -/
noncomputable def ex (o : Fin BandKind.planar.openings) (i : Fin x) : ℕ :=
  dr.pic.entry o (dr.redK o i) I.lvx

theorem e2_lt_ex (o : Fin BandKind.planar.openings) (i : Fin x) : dr.e2 o i < dr.ex o i :=
  dr.pic.entry_lt lvx_lt_lv2

theorem ex_le_cut (o : Fin BandKind.planar.openings) (i : Fin x) :
    dr.ex o i ≤ dr.pic.cut o (dr.redK o i) :=
  (dr.pic.entry_spec o (dr.redK o i) I.lvx).1

theorem cut_lt_rray (o : Fin BandKind.planar.openings) (i : Fin x) :
    dr.pic.cut o (dr.redK o i) < (dr.rray o i).verts.length :=
  dr.cut_lt o (dr.redK o i)

theorem rray_path (o : Fin BandKind.planar.openings) (i : Fin x) :
    (dr.rray o i).IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} :=
  dr.ray_path _

variable (dr) in
/-- The edges of the red legs of gap `o`, up to their opening. -/
def redE (o : Fin BandKind.planar.openings) : Set ℕ :=
  {e | ∃ i, ∃ j < dr.pic.cut o (dr.redK o i), (dr.rray o i).edges.getD j 0 = e}

variable (sp : dr.Sep)

/-- The vertices of the fan network of `o`: the vertices of side `o` in the region at level `2x`
that miss `Z₂`. -/
def HV (o : Fin BandKind.planar.openings) : Set ℕ :=
  {v | v ∈ dr.pic.regionV (2 * x) ∧ v ∉ sp.Z ∧ preSide sp v = some o}

variable (dr) in
/-- The edges of the fan network of `o`. -/
noncomputable def EH (o : Fin BandKind.planar.openings) : Set ℕ := dr.pic.regionE (2 * x) ∪ dr.redE o

variable (dr) in
/-- The graph of the fan network of `o`. -/
noncomputable def GH (o : Fin BandKind.planar.openings) : Graph := I.S.graph.keepEdges (dr.EH o)

theorem regionV_x_sub_2x {v : ℕ} (hv : v ∈ dr.pic.regionV x) : v ∈ dr.pic.regionV (2 * x) := by
  rcases (dr.mem_regionV_x).mp hv with h | ⟨o, h⟩
  · exact (mem_regionV_2x).mpr (Or.inl h)
  · exact (mem_regionV_2x).mpr (Or.inr ⟨o, dr.pic.inside_le (le_of_lt lvx_lt_lv2) h⟩)

theorem regionE_x_sub_2x {e : ℕ} (he : e ∈ dr.pic.regionE x) : e ∈ dr.pic.regionE (2 * x) := by
  rcases (dr.mem_regionE_x).mp he with h | ⟨o, h⟩
  · exact (mem_regionE_2x).mpr (Or.inl h)
  · exact (mem_regionE_2x).mpr (Or.inr ⟨o, dr.pic.inside_le_edges (le_of_lt lvx_lt_lv2) h⟩)

theorem Gx_le_GH (o : Fin BandKind.planar.openings) : dr.Gx ≤ (dr.GH o).adj :=
  Graph.keepEdges_mono fun _ h => Or.inl (regionE_x_sub_2x h)

/-- A vertex reached from the boundary cycle `D_x` of `o` in `J - Z₂` lies in the fan network of
`o`. -/
theorem HV_of_reachX {o : Fin BandKind.planar.openings} {v : ℕ} (h : ReachX sp o v) :
    v ∈ HV sp o := by
  have hm := reachX_mem sp h
  exact ⟨regionV_x_sub_2x hm.1, hm.2, by rw [preSide_of_regionV sp hm.1, levelSide_eq sp h]⟩

/-- The vertices of the red leg `i` from the boundary cycle `D_{2x}` to the boundary cycle `D_x` lie
in the fan network. -/
theorem rray_HV {o : Fin BandKind.planar.openings} {i : Fin x} {j : ℕ} (h2 : dr.e2 o i ≤ j)
    (hj : j ≤ dr.ex o i) : (dr.rray o i).verts.getD j 0 ∈ HV sp o := by
  obtain ⟨_, _, _, hafter⟩ := dr.pic.entry_spec o (dr.redK o i) I.lv2
  have hin : (dr.rray o i).verts.getD j 0 ∈ (dr.pic.inside o I.lv2).verts :=
    hafter j h2 (le_trans hj (ex_le_cut o i))
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · have hD : (dr.rray o i).verts.getD (dr.ex o i) 0 ∈ (dr.pic.Dcyc o I.lvx).verts :=
      (dr.pic.entry_spec o (dr.redK o i) I.lvx).2.1
    have hR := (dr.mem_regionV_x).mpr (Or.inr ⟨o, dr.pic.Dcyc_sub_inside hD⟩)
    refine ⟨regionV_x_sub_2x hR, rim_not_sep sp hD, ?_⟩
    rw [preSide_of_regionV sp hR, levelSide_eq sp (reachX_rim sp hD)]
  · have hbefore := (dr.pic.entry_spec o (dr.redK o i) I.lvx).2.2.1 j hlt
    have hann : dr.Annulus o ((dr.rray o i).verts.getD j 0) := by
      refine ⟨hin, fun hx => ?_⟩
      rcases (dr.mem_regionV_x).mp hx with hV | ⟨o', h'⟩
      · exact hbefore.1 hV
      · exact hbefore.2 o' h'
    exact ⟨(mem_regionV_2x).mpr (Or.inr ⟨o, hin⟩), annulus_not_sep sp hann,
      preSide_annulus sp hann⟩

/-- **The fan network joins the vertex `z` of `J_o` to the first vertex of every red leg of gap `o`
on the boundary cycle `D_{2x}`**. -/
theorem walkIn_target {o : Fin BandKind.planar.openings} {z : ℕ} (hz : ReachX sp o z) (i : Fin x) :
    WalkIn (dr.GH o).adj (HV sp o) z ((dr.rray o i).verts.getD (dr.e2 o i) 0) := by
  -- from `z` back to the boundary cycle `D_x`
  obtain ⟨u, hu, w, hw⟩ := hz
  have h1 : WalkIn (dr.GH o).adj (HV sp o) u z := by
    refine ⟨w.mapLe (Gx_le_GH o), fun y hy => ?_⟩
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hy
    obtain ⟨w', hw'⟩ := WalkIn.of_mem_support (s := {v | v ∈ dr.pic.regionV x ∧ v ∉ sp.Z}) w hw hy
    exact HV_of_reachX sp ⟨u, hu, w', hw'⟩
  -- along the boundary cycle `D_x` to the red leg
  have hD : (dr.rray o i).verts.getD (dr.ex o i) 0 ∈ (dr.pic.Dcyc o I.lvx).verts :=
    (dr.pic.entry_spec o (dr.redK o i) I.lvx).2.1
  have h2 : WalkIn (dr.GH o).adj (HV sp o) u ((dr.rray o i).verts.getD (dr.ex o i) 0) := by
    refine (Cycle.walkIn_keepEdges (dr.pic.Dcyc_cycle o I.lvx).1 (E := dr.EH o)
      (fun e he => Or.inl (regionE_x_sub_2x ((dr.mem_regionE_x).mpr
        (Or.inr ⟨o, (dr.pic.Dcyc_in_inside o I.lvx).2 e he⟩)))) hu hD).mono le_rfl ?_
    intro v hv
    exact HV_of_reachX sp (reachX_rim sp hv)
  -- along the red leg out to the boundary cycle `D_{2x}`
  have hlt := cut_lt_rray (dr := dr) o i
  have hex := ex_le_cut (dr := dr) o i
  have h2x := e2_lt_ex (dr := dr) o i
  have hpath := (rray_path (dr := dr) o i)
  have hEL := hpath.2.2.1
  have hsub := Path.subpath_isPathIn hpath (le_of_lt h2x) (by wr_omega)
  have hsubE : ∀ e ∈ ((dr.rray o i).subpath (dr.e2 o i) (dr.ex o i)).edges, e ∈ dr.EH o := by
    intro e he
    obtain ⟨q, _, hq, hqlt, rfl⟩ :=
      (Path.mem_subpath_edges_iff (le_of_lt h2x) (by wr_omega) e).mp he
    exact Or.inr ⟨i, q, by wr_omega, List.getD_eq_getElem _ _ hqlt⟩
  have hlen := Path.subpath_verts_length (dr.rray o i) (dr.e2 o i) (dr.ex o i)
  have h3 := Path.walkIn_keepEdges hsub hsubE 0 (dr.ex o i - dr.e2 o i) (by wr_omega) (by wr_omega)
  rw [Path.subpath_verts_getElem (by wr_omega) (by wr_omega),
    Path.subpath_verts_getElem (by wr_omega) (by wr_omega)] at h3
  have e1 : dr.e2 o i + 0 = dr.e2 o i := by wr_omega
  have e2 : dr.e2 o i + (dr.ex o i - dr.e2 o i) = dr.ex o i := by wr_omega
  simp only [e1, e2] at h3
  have h3' : WalkIn (dr.GH o).adj (HV sp o) (dr.rray o i).verts[dr.e2 o i]
      (dr.rray o i).verts[dr.ex o i] := by
    refine h3.mono le_rfl fun v hv => ?_
    obtain ⟨q, hq1, hq, hqlt, rfl⟩ :=
      (Path.mem_subpath_verts_iff (le_of_lt h2x) (by wr_omega) v).mp hv
    rw [← List.getD_eq_getElem _ 0 hqlt]
    exact rray_HV sp hq1 hq
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  rw [List.getD_eq_getElem _ _ (by wr_omega)] at h2
  exact h1.symm.trans (h2.trans h3'.symm)

end Drawn

end SplitInput

end

end MinorDecomp
