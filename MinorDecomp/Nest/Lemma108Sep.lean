module

public import MinorDecomp.Nest.Lemma108Net
public import MinorDecomp.Nest.Lemma108Cross
public import MinorDecomp.Nest.DiskSplitPrep
public import MinorDecomp.Surface.Miss
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Separate the two openings

The second step of the proof of Lemma 10.8 (`lem:disk-split`) deletes fewer than
`k = 2B - 1` vertices of the inner region at level `x` so that no path of the region joins the
two boundary cycles `D_x^L` and `D_x^R`.

* `no_flow`: the network has no `k` disjoint paths between the blue ends of the two gaps. Such
  paths agree with their radial paths outside the last cycle by Lemma 10.3 (part 3), and with `k`
  middle paths they give `B` crossing pairs (`crossPairs_of_flows`), which the input excludes.
* `exists_sep`: the separation, by `separateOpenings_menger`. A path between the two boundary cycles
  crosses the cycles `D_1, …, D_k` of both openings (`walk_meets_cycle`), and the blue legs meet all
  of them.
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable (dr : I.Drawn D)

/-! ## The blue legs -/

/-- The gap radial path of opening `o` on the blue leg `j` of its gap. -/
noncomputable def blueK (o : Fin BandKind.planar.openings) (j : Fin x) : Fin (dr.pc.nG o) :=
  Classical.choose (dr.pc.exists_gap_of_mem (dr.pc.blueLeg_mem o j))

theorem blueK_spec (o : Fin BandKind.planar.openings) (j : Fin x) :
    dr.pc.gap o (dr.blueK o j) = I.rotIdx dr.pc.shift (I.blueRay (I.blueLeg o.1 j)) :=
  Classical.choose_spec (dr.pc.exists_gap_of_mem (dr.pc.blueLeg_mem o j))

theorem blueK_ray (o : Fin BandKind.planar.openings) (j : Fin x) :
    I.rotRay dr.pc.shift (dr.pc.gap o (dr.blueK o j)) = I.cyl.blue (I.blueLeg o.1 j) := by
  rw [dr.blueK_spec, I.rotRay_rotIdx dr.pc.shift_le, I.allRadials_blueRay]

theorem blueLeg_injective (o : ℕ) : Function.Injective (I.blueLeg o) := by
  intro j j' h
  have := congrArg Fin.val h
  unfold blueLeg at this
  split_ifs at this <;> simp only at this <;> exact Fin.ext (by wr_omega)

/-- The blue leg `j` of gap `o`, up to its first opening node. -/
noncomputable def blueLegPath (o : Fin BandKind.planar.openings) (j : Fin x) : Path :=
  (I.rotRay dr.pc.shift (dr.pc.gap o (dr.blueK o j))).subpath 0 (dr.pic.cut o (dr.blueK o j))

theorem blueLegPath_isPath (o : Fin BandKind.planar.openings) (j : Fin x) :
    (dr.blueLegPath o j).IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} :=
  Path.subpath_isPathIn (dr.ray_path _) (Nat.zero_le _) (dr.cut_lt o _)

theorem mem_blueLegPath {o : Fin BandKind.planar.openings} {j : Fin x} {v : ℕ}
    (hv : v ∈ (dr.blueLegPath o j).verts) :
    ∃ i ≤ dr.pic.cut o (dr.blueK o j),
      (I.rotRay dr.pc.shift (dr.pc.gap o (dr.blueK o j))).verts.getD i 0 = v := by
  obtain ⟨q, _, hq, hlt, rfl⟩ :=
    (Path.mem_subpath_verts_iff (Nat.zero_le _) (dr.cut_lt o _) v).mp hv
  exact ⟨q, hq, List.getD_eq_getElem _ _ hlt⟩

theorem blueLegPath_sub {o : Fin BandKind.planar.openings} {j : Fin x} {v : ℕ}
    (hv : v ∈ (dr.blueLegPath o j).verts) :
    v ∈ (I.cyl.blue (I.blueLeg o.1 j)).verts := by
  obtain ⟨q, _, hq, hlt, rfl⟩ :=
    (Path.mem_subpath_verts_iff (Nat.zero_le _) (dr.cut_lt o _) v).mp hv
  rw [← dr.blueK_ray]
  exact List.getElem_mem _

theorem blueLegPath_netV {o : Fin BandKind.planar.openings} {j : Fin x} {v : ℕ}
    (hv : v ∈ (dr.blueLegPath o j).verts) : v ∈ dr.netV := by
  obtain ⟨i, hi, rfl⟩ := dr.mem_blueLegPath hv
  exact Or.inr ⟨o, _, i, hi, rfl⟩

theorem blueLegPath_netE {o : Fin BandKind.planar.openings} {j : Fin x} {e : ℕ}
    (he : e ∈ (dr.blueLegPath o j).edges) : e ∈ dr.netE := by
  have hlt := dr.cut_lt o (dr.blueK o j)
  have hEL := (dr.ray_path (dr.pc.gap o (dr.blueK o j))).2.2.1
  obtain ⟨q, _, hq, hqlt, rfl⟩ :=
    (Path.mem_subpath_edges_iff (Nat.zero_le _) (by wr_omega) e).mp he
  exact Or.inr ⟨o, _, q, hq, List.getD_eq_getElem _ _ hqlt⟩

theorem blueLegPath_first (o : Fin BandKind.planar.openings) (j : Fin x) :
    (I.cyl.blue (I.blueLeg o.1 j)).first ∈ (dr.blueLegPath o j).verts := by
  have hlt := dr.cut_lt o (dr.blueK o j)
  refine (Path.mem_subpath_verts_iff (Nat.zero_le _) hlt _).mpr ⟨0, le_refl _, Nat.zero_le _,
    by wr_omega, ?_⟩
  rw [← dr.blueK_ray]
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]
  rfl

/-! ## The middle paths -/

/-- The family of the planar band. -/
def fam0 : Fin BandKind.planar.families := ⟨0, by decide⟩

/-- The boundary position of the middle path `i`. -/
noncomputable def railPos (i : Fin x) : Fin I.u := dr.pc.sel (dr.pic.sel fam0 i)

theorem railPos_injective : Function.Injective dr.railPos := fun _ _ h =>
  (dr.pic.sel_mono fam0).injective (dr.pc.sel_mono.injective h)

theorem rail_eq (i : Fin x) : dr.pic.rail fam0 i = I.qPath (dr.railPos i) := by
  unfold BandPicture.rail letterPath railPos
  simp only [fam0, Nat.zero_mul, Nat.zero_add]
  unfold PlanarChoice.bandL PlanarChoice.selIdx
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (I.path_lt _)]
  rfl

/-- The middle paths miss the network. -/
theorem rail_off_net (i : Fin x) {v : ℕ} (hv : v ∈ (I.qPath (dr.railPos i)).verts) :
    v ∉ dr.netV := by
  rw [← dr.rail_eq] at hv
  obtain ⟨_, hV, hrest⟩ := (dr.pic.rail_avoid fam0 i).1 v hv
  rintro (hreg | ⟨o, k, j, hj, rfl⟩)
  · rcases (dr.mem_regionV_x).mp hreg with h | ⟨o, h⟩
    · exact hV h
    · exact (hrest o).1 (dr.pic.inside_le (show I.lvx.1 ≤ 3 * x + 1 by simp [lvx]; wr_omega) h)
  · have hlt := dr.cut_lt o k
    refine (hrest o).2 k ((Path.mem_subpath_verts_iff (Nat.zero_le _) hlt _).mpr
      ⟨j, Nat.zero_le _, hj, by wr_omega, ?_⟩)
    rw [List.getD_eq_getElem _ _ (by wr_omega)]

/-! ## No flow between the blue gaps -/

/-- The vertices of the network, as a finite set. -/
noncomputable def VallF : Finset ℕ := by
  classical
  exact (Finset.range I.S.graph.n).filter (· ∈ dr.netV)

theorem mem_VallF {v : ℕ} : v ∈ dr.VallF ↔ v ∈ dr.netV := by
  classical
  unfold VallF
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨dr.netSub_isSubgraph.1 v h, h⟩⟩

/-- The blue ends of gap `o`. -/
noncomputable def blueEnds (I : SplitInput p B x M) (o : ℕ) : Finset ℕ := by
  classical
  exact Finset.univ.image fun j : Fin x => (I.cyl.blue (I.blueLeg o j)).first

theorem mem_blueEnds {o : ℕ} {v : ℕ} :
    v ∈ blueEnds I o ↔ ∃ j : Fin x, (I.cyl.blue (I.blueLeg o j)).first = v := by
  classical
  unfold blueEnds
  simp

theorem gapRays_castAdd (k : Fin (dr.pc.nG opL)) :
    dr.gapRays (Fin.castAdd _ k) = I.rotRay dr.pc.shift (dr.pc.gap opL k) := by
  simp [gapRays, gapAll]

theorem gapRays_natAdd (k : Fin (dr.pc.nG opR)) :
    dr.gapRays (Fin.natAdd _ k) = I.rotRay dr.pc.shift (dr.pc.gap opR k) := by
  simp [gapRays, gapAll]

/-- The last cycle. -/
def ringLast (I : SplitInput p B x M) : Fin I.t :=
  ⟨M * x - 1, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩

/-- **A path of the network between a blue end of each gap agrees with its two radial paths outside
the last cycle** (Lemma 10.3, part 3), since the network agrees with the gap radial paths outside
cycle `g + x + 2`. -/
theorem flow_agrees {F : Path} (hF : F.IsPathIn I.S.graph dr.netV dr.netE) (jL jR : Fin x)
    (hfirst : F.first = (I.cyl.blue (I.blueLeg 0 jL)).first)
    (hlast : F.last = (I.cyl.blue (I.blueLeg 1 jR)).first) :
    F.toSubgraph.AgreesOn
      (unionPaths [I.cyl.blue (I.blueLeg 0 jL), I.cyl.blue (I.blueLeg 1 jR)])
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN (ringLast I)) := by
  have hrays := I.rotRay_isRays dr.pc.shift
  have hA : dr.ringA < ringLast I := by
    show dr.pic.g + x + 2 < M * x - 1
    have := dr.pic.g_lt; have := I.t_def; have := I.x_ge; wr_omega
  have ha := dr.gapRays_castAdd (dr.blueK opL jL)
  have hb := dr.gapRays_natAdd (dr.blueK opR jR)
  rw [dr.blueK_ray] at ha hb
  have h := TracedMap.lemma_10_3_part3 I.cyl.T I.cyl.hR I.cyl.hCyl I.cyl.arcChoice I.cyl.ht_pos
    I.cyl.hN hA dr.gapRays (fun a => hrays.1 _)
    (fun a b hab => hrays.2.1 _ _ (fun e => hab (dr.gapAll_injective e)))
    dr.netSub_isSubgraph dr.netSub_agrees
    (a := Fin.castAdd _ (dr.blueK opL jL)) (b := Fin.natAdd _ (dr.blueK opR jR))
    (fun e => by
      have := congrArg Fin.val e
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := (dr.blueK opL jL).2
      wr_omega)
    (Q := F) hF (by rw [ha]; exact hfirst) (by rw [hb]; exact hlast)
  rw [ha, hb] at h
  exact h

/-- The inner vertices of a path of the network between two blue ends are not society vertices: a
society vertex on it is outside the last cycle, so it lies on one of its two radial paths, and there
only at its end.
-/
theorem flow_proper {F : Path} (hF : F.IsPathIn I.S.graph dr.netV dr.netE) (jL jR : Fin x)
    (hfirst : F.first = (I.cyl.blue (I.blueLeg 0 jL)).first)
    (hlast : F.last = (I.cyl.blue (I.blueLeg 1 jR)).first) :
    ∀ v ∈ F.inner, v ∉ I.S.sites := by
  intro v hv hsite
  have hag := dr.flow_agrees hF jL jR hfirst hlast
  have hcot : IsCoterminal [F] [I.cyl.blue (I.blueLeg 0 jL), I.cyl.blue (I.blueLeg 1 jR)]
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN (ringLast I)) := by
    have e : unionPaths [F] = F.toSubgraph := by unfold unionPaths Path.toSubgraph; simp
    unfold IsCoterminal
    rw [e]
    exact hag
  have hvF : v ∈ F.verts := ((Path.mem_inner_iff hF.2.1 hF.1 v).mp hv).1
  have hs2 : 2 ≤ M * x := by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega
  obtain ⟨c, hc, hvc⟩ := TracedMap.IsRays.site_of_coterminal I.cyl.hCyl I.allRadials_isRays hs2
    hcot (fun ρ hρ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      · exact ⟨_, (I.allRadials_blueRay _).symm⟩
      · exact ⟨_, (I.allRadials_blueRay _).symm⟩) hsite ⟨F, List.mem_singleton_self _, hvF⟩
  have hne := (Path.mem_inner_iff hF.2.1 hF.1 v).mp hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | hc
  · rw [hc] at hvc; exact hne.2.1 (hvc.trans hfirst.symm)
  · rw [hc] at hvc; exact hne.2.2 (hvc.trans hlast.symm)

/-- **No flow of value `k` between the blue gaps**. -/
theorem no_flow (hBx : B ≤ x) :
    ¬ dr.net.HasDisjointPathsIn dr.VallF (blueEnds I 0) (blueEnds I 1) (2 * B - 1) := by
  rintro ⟨Fl, hFV, hFdisj⟩
  have hB := I.hB
  -- the ends of the flow paths
  have hstart : ∀ i, ∃ j : Fin x, (I.cyl.blue (I.blueLeg 0 j)).first = (Fl i).start :=
    fun i => mem_blueEnds.mp (Fl i).start_mem
  have hfinish : ∀ i, ∃ j : Fin x, (I.cyl.blue (I.blueLeg 1 j)).first = (Fl i).finish :=
    fun i => mem_blueEnds.mp (Fl i).finish_mem
  choose jL hjL using hstart
  choose jR hjR using hfinish
  -- the flow paths as paths of the network
  have hpath : ∀ i, ∃ P : Path, P.IsPathIn I.S.graph dr.netV dr.netE ∧
      P.verts = (Fl i).walk.support ∧ P.first = (Fl i).start ∧ P.last = (Fl i).finish :=
    fun i => walk_to_pathE (Fl i).walk (Fl i).isPath
      (fun w hw => dr.mem_VallF.mp (hFV i w hw))
  choose QP hQP hQPv hQPf hQPl using hpath
  have hBk : B ≤ 2 * B - 1 := by wr_omega
  let ι : Fin B → Fin (2 * B - 1) := fun i => ⟨i.1, by wr_omega⟩
  have hι : Function.Injective ι := fun a b h => Fin.ext (by simpa [ι] using congrArg Fin.val h)
  have hdisj : ∀ i i', i ≠ i' → ∀ v ∈ (QP i).verts, v ∉ (QP i').verts := by
    intro i i' hii' v hv hv'
    rw [hQPv] at hv hv'
    exact hFdisj i i' hii' v hv hv'
  have hjL_inj : Function.Injective jL := by
    intro i i' h
    by_contra hne
    have e : (Fl i).start = (Fl i').start := by rw [← hjL i, ← hjL i', h]
    have h2 : (Fl i).start ∈ (Fl i').walk.support := by
      rw [e]; exact (Fl i').walk.start_mem_support
    exact hFdisj i i' hne _ (Fl i).walk.start_mem_support h2
  have hjR_inj : Function.Injective jR := by
    intro i i' h
    by_contra hne
    have e : (Fl i).finish = (Fl i').finish := by rw [← hjR i, ← hjR i', h]
    have h2 : (Fl i).finish ∈ (Fl i').walk.support := by
      rw [e]; exact (Fl i').walk.end_mem_support
    exact hFdisj i i' hne _ (Fl i).walk.end_mem_support h2
  let g : Fin B → Fin I.u := fun i => dr.railPos ⟨i.1, by wr_omega⟩
  have hg : Function.Injective g := fun a b h => by
    have := dr.railPos_injective h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  apply I.hnoB
  refine I.crossPairs_of_flows (ringLast I).2 (fun i => QP (ι i)) (fun i => jL (ι i))
    (fun i => jR (ι i)) (hjL_inj.comp hι) (hjR_inj.comp hι) g hg (fun i => ⟨?_, ?_⟩)
    (fun i => by rw [hQPf, ← hjL]) (fun i => by rw [hQPl, ← hjR])
    (fun i i' hii' => hdisj _ _ (fun e => hii' (hι e))) (fun i i' v hv hv' => ?_)
    (fun i => dr.flow_agrees (hQP _) _ _ (by rw [hQPf, ← hjL]) (by rw [hQPl, ← hjR]))
  · have h := hQP (ι i)
    exact ⟨h.1, h.2.1, h.2.2.1, fun v hv => dr.netSub_isSubgraph.1 v (h.2.2.2.1 v hv),
      fun k => by obtain ⟨hl, _, hj⟩ := h.2.2.2.2 k; exact ⟨hl, hl, hj⟩⟩
  · exact dr.flow_proper (hQP _) _ _ (by rw [hQPf, ← hjL]) (by rw [hQPl, ← hjR])
  · exact dr.rail_off_net _ hv' ((hQP _).2.2.2.1 v hv)

/-! ## The separation -/

/-- The ends of an edge that joins two pairs of vertices are the same pair. -/
theorem joins_both {e : ℕ × ℕ} {y z a b : ℕ} (h1 : Joins e y z) (h2 : Joins e a b) :
    (y = a ∧ z = b) ∨ (y = b ∧ z = a) := by
  unfold Joins at h1 h2
  wr_omega

theorem blue_disj {a b : Fin (I.t / 2)} (hab : a ≠ b) {v : ℕ} (ha : v ∈ (I.cyl.blue a).verts) :
    v ∉ (I.cyl.blue b).verts := by
  intro hb
  rw [← I.allRadials_blueRay] at ha hb
  refine Set.disjoint_left.mp (I.allRadials_isRays.2.1 _ _ fun e => hab ?_) ha hb
  have := congrArg Fin.val e
  simp only [blueRay] at this
  exact Fin.ext (by wr_omega)

/-- A vertex of a gap radial path up to its first opening node lies on its leg. -/
theorem mem_blueLegPath_of {o : Fin BandKind.planar.openings} {j : Fin x} {a : ℕ}
    (ha : a ≤ dr.pic.cut o (dr.blueK o j)) :
    (I.rotRay dr.pc.shift (dr.pc.gap o (dr.blueK o j))).verts.getD a 0 ∈
      (dr.blueLegPath o j).verts := by
  have hlt := dr.cut_lt o (dr.blueK o j)
  refine (Path.mem_subpath_verts_iff (Nat.zero_le _) hlt _).mpr
    ⟨a, Nat.zero_le _, ha, by wr_omega, ?_⟩
  rw [List.getD_eq_getElem _ _ (by wr_omega)]

theorem lvx_succ : I.lvx.1 + 1 = x := by
  have := I.x_pos
  simp only [lvx]
  wr_omega

/-- **An edge of the network from the boundary cycle `D_x` of an opening into the inner region at
level `x` ends in the closed inside of that opening.** A region edge lies in the outstanding graph,
which misses the boundary cycle, or in one closed inside. A leg edge lies on a gap radial path up to
its first opening node, and there the radial path is in the closed inside of its own opening
(`ray_regionV`). -/
theorem net_adj_rim {o : Fin BandKind.planar.openings} {y z : ℕ} (hadj : dr.net.adj.Adj y z)
    (hy : y ∈ (dr.pic.Dcyc o I.lvx).verts) (hz : z ∈ dr.pic.regionV x) :
    z ∈ (dr.pic.inside o I.lvx).verts := by
  obtain ⟨_, j, hjE, hJ⟩ := Graph.keepEdges_adj.mp hadj
  have hyI := dr.pic.Dcyc_sub_inside hy
  rcases hjE with hreg | ⟨o', k, q, hq, hqe⟩
  · rcases (dr.mem_regionE_x).mp hreg with hE | ⟨o', hE⟩
    · obtain ⟨h, h1, h2⟩ := dr.pic.Eout_sub j.1 hE
      have e : I.S.graph.edge ⟨j.1, h⟩ = I.S.graph.edge j := rfl
      rw [e] at h1 h2
      exfalso
      rcases hJ with ⟨hy1, _⟩ | ⟨_, hy2⟩
      · exact dr.pic.Dcyc_not_Vout hy (hy1 ▸ h1)
      · exact dr.pic.Dcyc_not_Vout hy (hy2 ▸ h2)
    · obtain ⟨h, h1, h2⟩ := (dr.pic.inside_sub o' I.lvx).1.2 j.1 hE
      have e : I.S.graph.edge ⟨j.1, h⟩ = I.S.graph.edge j := rfl
      rw [e] at h1 h2
      have hyz : y ∈ (dr.pic.inside o' I.lvx).verts ∧ z ∈ (dr.pic.inside o' I.lvx).verts := by
        rcases hJ with ⟨hy1, hz2⟩ | ⟨hz1, hy2⟩
        · exact ⟨hy1 ▸ h1, hz2 ▸ h2⟩
        · exact ⟨hy2 ▸ h2, hz1 ▸ h1⟩
      by_cases hoo : o = o'
      · subst hoo; exact hyz.2
      · exact (dr.pic.inside_disj hoo hyI hyz.1).elim
  · have hlt := dr.cut_lt o' k
    have hpath := dr.ray_path (dr.pc.gap o' k)
    have hEL := hpath.2.2.1
    have hqlen : q < (I.rotRay dr.pc.shift (dr.pc.gap o' k)).edges.length := by wr_omega
    obtain ⟨hlt', _, hJ'⟩ := hpath.2.2.2.2 ⟨q, hqlen⟩
    have hjq : j = ⟨_, hlt'⟩ := Fin.ext (by rw [← hqe, List.getD_eq_getElem _ _ hqlen]; rfl)
    rw [hjq] at hJ
    have hx1 : I.lvx.1 + 1 = x := lvx_succ
    have hreg : ∀ a ≤ dr.pic.cut o' k,
        (I.rotRay dr.pc.shift (dr.pc.gap o' k)).verts.getD a 0 ∈ dr.pic.regionV x →
        (I.rotRay dr.pc.shift (dr.pc.gap o' k)).verts.getD a 0 ∈
          (dr.pic.inside o' I.lvx).verts := fun a ha hv =>
      (dr.pic.ray_regionV (i := I.lvx) ha (by rw [hx1]; exact hv)).2
    have hyR : y ∈ dr.pic.regionV x :=
      (dr.mem_regionV_x).mpr (Or.inr ⟨o, hyI⟩)
    have hyz : y ∈ (dr.pic.inside o' I.lvx).verts ∧ z ∈ (dr.pic.inside o' I.lvx).verts := by
      rcases joins_both hJ hJ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hreg q (by wr_omega) hyR, hreg (q + 1) (by wr_omega) hz⟩
      · exact ⟨hreg (q + 1) (by wr_omega) hyR, hreg q (by wr_omega) hz⟩
    by_cases hoo : o = o'
    · subst hoo; exact hyz.2
    · exact (dr.pic.inside_disj hoo hyI hyz.1).elim

/-- The vertices of the inner region at level `x`, as a finite set. -/
noncomputable def VJF : Finset ℕ := by
  classical
  exact (Finset.range I.S.graph.n).filter (· ∈ dr.pic.regionV x)

theorem mem_VJF {v : ℕ} : v ∈ dr.VJF ↔ v ∈ dr.pic.regionV x := by
  classical
  unfold VJF
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨dr.pic.regionV_lt h, h⟩⟩

/-- The boundary cycle `D_x` of opening `o`, as a finite set. -/
noncomputable def rimF (o : Fin BandKind.planar.openings) : Finset ℕ := by
  classical
  exact (dr.pic.Dcyc o I.lvx).verts.toFinset

theorem mem_rimF {o : Fin BandKind.planar.openings} {v : ℕ} :
    v ∈ dr.rimF o ↔ v ∈ (dr.pic.Dcyc o I.lvx).verts := by
  classical
  unfold rimF
  exact List.mem_toFinset

/-- The level of the inner layer `i + 3` (the cycle `D_{i+3}`), for `i < k`. -/
def lay (hBx : 2 * B + 2 ≤ x) (i : Fin (2 * B - 1)) : Fin (3 * x + 2) :=
  ⟨i.1 + 2, by have := i.2; wr_omega⟩

theorem lay_lt (hBx : 2 * B + 2 ≤ x) (i : Fin (2 * B - 1)) : lay hBx i < I.lvx := by
  show i.1 + 2 < x - 1
  have := i.2
  wr_omega

/-- **A path of the inner region from the boundary cycle `D_x` of `o` to a vertex outside the closed
inside of `o` meets every inner layer `D_{i+3}` of `o`, away from its ends**. -/
theorem walk_hits (hBx : 2 * B + 2 ≤ x) (o : Fin BandKind.planar.openings)
    (i : Fin (2 * B - 1)) {u' v' : ℕ} (w : dr.net.adj.Walk u' v')
    (hu' : u' ∈ (dr.pic.Dcyc o I.lvx).verts) (hv' : v' ∉ (dr.pic.inside o I.lvx).verts)
    (hw : ∀ z ∈ w.support, z ∈ dr.pic.regionV x) :
    ∃ z ∈ w.support, z ≠ u' ∧ z ≠ v' ∧ z ∈ (dr.pic.Dcyc o (lay hBx i)).verts := by
  have hlt : lay hBx i < I.lvx := lay_lt hBx i
  have hu'n : u' ∉ (dr.pic.inside o (lay hBx i)).verts := fun h =>
    dr.pic.not_Dcyc_of_lt hlt h hu'
  obtain ⟨z, hz, hzD⟩ := dr.pic.walk_meets_cycle (G' := dr.net.adj)
    (Q := (· ∈ dr.pic.regionV x))
    (fun a b h => by
      obtain ⟨_, j, _, hJ⟩ := Graph.keepEdges_adj.mp h
      exact ⟨j.1, j.2, hJ⟩)
    (fun v hv => dr.pic.regionV_not_Z hv) o
    (fun y z h _ hz hy => dr.net_adj_rim h hy hz) w (dr.pic.Dcyc_sub_inside hu') hu'n hv' hw
  refine ⟨z, hz, fun e => hu'n (e ▸ dr.pic.Dcyc_sub_inside hzD), fun e => hv' ?_, hzD⟩
  rw [← e]
  exact dr.pic.inside_le (le_of_lt hlt) (dr.pic.Dcyc_sub_inside hzD)

theorem opL_ne_opR : (opL : Fin BandKind.planar.openings) ≠ opR := by decide

/-- **Separate the two openings** (Lemma 10.8): fewer than `k = 2B - 1`
vertices of the inner region at level `x`, off both boundary cycles `D_x`, meet every path of the
network in the inner region from one boundary cycle to the other. -/
theorem exists_sep (hBx : 2 * B + 2 ≤ x) :
    ∃ Z₂ : Finset ℕ, Z₂.card < 2 * B - 1 ∧ Z₂ ⊆ dr.VJF \ (dr.rimF opL ∪ dr.rimF opR) ∧
      dr.net.IsSeparatorIn dr.VJF (dr.rimF opL) (dr.rimF opR) Z₂ := by
  classical
  have hlay : ∀ i, lay hBx i < I.lvx := lay_lt hBx
  -- the legs, as legs of `Fin x`
  let jx : Fin (2 * B - 1) → Fin x := fun j => ⟨j.1, by have := j.2; wr_omega⟩
  have hjx : Function.Injective jx := fun a b h => Fin.ext (by simpa [jx] using congrArg Fin.val h)
  have hInsideJ : ∀ o (i : Fin (3 * x + 2)), i ≤ I.lvx → ∀ v,
      v ∈ (dr.pic.Dcyc o i).verts → v ∈ dr.VJF := fun o i hi v hv =>
    dr.mem_VJF.mpr ((dr.mem_regionV_x).mpr
      (Or.inr ⟨o, dr.pic.inside_le hi (dr.pic.Dcyc_sub_inside hv)⟩))
  have hLdisj : ∀ o (i j : Fin (2 * B - 1)), i ≠ j →
      Disjoint (dr.pic.Dcyc o (lay hBx i)).verts.toFinset
        (dr.pic.Dcyc o (lay hBx j)).verts.toFinset := by
    intro o i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [List.mem_toFinset] at hvi hvj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact dr.pic.not_Dcyc_of_lt (show lay hBx i < lay hBx j from
        show i.1 + 2 < j.1 + 2 by wr_omega) (dr.pic.Dcyc_sub_inside hvi) hvj
    · exact dr.pic.not_Dcyc_of_lt (show lay hBx j < lay hBx i from
        show j.1 + 2 < i.1 + 2 by wr_omega) (dr.pic.Dcyc_sub_inside hvj) hvi
  have hLconn : ∀ o (i : Fin (2 * B - 1)),
      (dr.net.adj.induce ((dr.pic.Dcyc o (lay hBx i)).verts.toFinset : Set ℕ)).Connected := by
    intro o i
    rw [List.coe_toFinset]
    exact Cycle.connected_keepEdges (dr.pic.Dcyc_cycle o _).1 fun e he =>
      Or.inl ((dr.mem_regionE_x).mpr (Or.inr ⟨o, dr.pic.inside_le_edges (le_of_lt (hlay i))
        ((dr.pic.Dcyc_in_inside o _).2 e he)⟩))
  have hlegdisj : ∀ o : Fin BandKind.planar.openings, ∀ j₁ j₂ : Fin (2 * B - 1), j₁ ≠ j₂ →
      Disjoint (dr.blueLegPath o (jx j₁)).verts.toFinset
        (dr.blueLegPath o (jx j₂)).verts.toFinset := by
    intro o j₁ j₂ hj
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [List.mem_toFinset] at h1 h2
    exact blue_disj (fun e => hj (hjx (blueLeg_injective (I := I) o.1 e))) (dr.blueLegPath_sub h1)
      (dr.blueLegPath_sub h2)
  have hlegconn : ∀ o (j : Fin (2 * B - 1)),
      (dr.net.adj.induce ((dr.blueLegPath o (jx j)).verts.toFinset : Set ℕ)).Connected := by
    intro o j
    rw [List.coe_toFinset]
    exact Path.connected_keepEdges (dr.blueLegPath_isPath o _) fun e he => dr.blueLegPath_netE he
  have hleghit : ∀ o (j i : Fin (2 * B - 1)), ∃ v ∈ (dr.blueLegPath o (jx j)).verts.toFinset,
      v ∈ (dr.pic.Dcyc o (lay hBx i)).verts.toFinset := by
    intro o j i
    obtain ⟨a, ha, hD, _⟩ := dr.pic.levels o (dr.blueK o (jx j)) (lay hBx i)
    exact ⟨_, List.mem_toFinset.mpr (dr.mem_blueLegPath_of ha), List.mem_toFinset.mpr hD⟩
  refine separateOpenings_menger (G := dr.net) (V_all := dr.VallF)
    (B_L := blueEnds I 0) (B_R := blueEnds I 1)
    (fun v hv => dr.mem_VallF.mpr (Or.inl (dr.mem_VJF.mp hv))) ?_
    (fun i => (dr.pic.Dcyc opL (lay hBx i)).verts.toFinset)
    (fun i => (dr.pic.Dcyc opR (lay hBx i)).verts.toFinset)
    (fun i v hv => hInsideJ _ _ (le_of_lt (hlay i)) v (List.mem_toFinset.mp hv))
    (fun i v hv => hInsideJ _ _ (le_of_lt (hlay i)) v (List.mem_toFinset.mp hv))
    (hLdisj opL) (hLdisj opR) (hLconn opL) (hLconn opR)
    (fun j => (dr.blueLegPath opL (jx j)).verts.toFinset)
    (fun j => (dr.blueLegPath opR (jx j)).verts.toFinset)
    (fun j v hv => dr.mem_VallF.mpr (dr.blueLegPath_netV (List.mem_toFinset.mp hv)))
    (fun j v hv => dr.mem_VallF.mpr (dr.blueLegPath_netV (List.mem_toFinset.mp hv)))
    (hlegdisj opL) (hlegdisj opR) (hlegconn opL) (hlegconn opR)
    (fun j => ⟨_, mem_blueEnds.mpr ⟨jx j, rfl⟩,
      List.mem_toFinset.mpr (dr.blueLegPath_first opL (jx j))⟩)
    (fun j => ⟨_, mem_blueEnds.mpr ⟨jx j, rfl⟩,
      List.mem_toFinset.mpr (dr.blueLegPath_first opR (jx j))⟩)
    (hleghit opL) (hleghit opR) ?_ (dr.no_flow (by wr_omega))
  · rw [Finset.disjoint_left]
    intro v hL hR
    exact dr.pic.inside_disj opL_ne_opR (dr.pic.Dcyc_sub_inside (dr.mem_rimF.mp hL))
      (dr.pic.Dcyc_sub_inside (dr.mem_rimF.mp hR))
  · intro u' v' w hu' hv' hw _ _
    have hu'D := dr.mem_rimF.mp hu'
    have hv'D := dr.mem_rimF.mp hv'
    have hwJ : ∀ z ∈ w.support, z ∈ dr.pic.regionV x := fun z hz => dr.mem_VJF.mp (hw z hz)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨z, hz, h1, h2, h3⟩ := dr.walk_hits hBx opL i w hu'D
        (fun h => dr.pic.inside_disj opL_ne_opR h (dr.pic.Dcyc_sub_inside hv'D)) hwJ
      exact ⟨z, hz, h1, h2, List.mem_toFinset.mpr h3⟩
    · have hwJ' : ∀ z ∈ w.reverse.support, z ∈ dr.pic.regionV x := fun z hz =>
        hwJ z (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz; exact hz)
      obtain ⟨z, hz, h1, h2, h3⟩ := dr.walk_hits hBx opR i w.reverse hv'D
        (fun h => dr.pic.inside_disj opL_ne_opR (dr.pic.Dcyc_sub_inside hu'D) h) hwJ'
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact ⟨z, hz, h2, h1, List.mem_toFinset.mpr h3⟩

end Drawn

end SplitInput

end

end MinorDecomp
