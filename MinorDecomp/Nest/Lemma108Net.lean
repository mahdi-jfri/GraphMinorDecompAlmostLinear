module

public import MinorDecomp.Nest.Lemma108Draw
public import MinorDecomp.Nest.Lemma108Graph
public import MinorDecomp.Nest.Lemma108Region
import MinorDecomp.Wram.FastArithHook

/-!
# The network of the separation step of Lemma 10.8

The separation step of Lemma 10.8 (`lem:disk-split`) works in the graph `J` of
the inner region at level `x`, with the legs of the gap radial paths adjoined ("Adjoin the blue legs
from each gap to its opening"). We adjoin the legs of all chosen gap radial paths, up to their first
opening node. The extra legs end at no blue end, so they change nothing.

* `ray_off_outer`: a radial path is off `O_j` from its first vertex on a cycle `k < j` on.
* `BandPicture.region_off`: the inner region at level `m` lies in the closed inner graph of cycle
  `g + m + 1`, so it is off `O_j` for `j > g + m + 1`.
* `Drawn.netSub`: the network, as a subgraph of `S`. It agrees with the gap radial paths outside the
  cycle `g + x + 2` (`netSub_agrees`), so Lemma 10.3 (part 3) applies to its paths.
-/

namespace MinorDecomp

@[expose] public section

namespace TracedMap

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {hs : 0 < s} {K : ℕ} {P : Fin K → Path}

/-- The facts about one radial path at cycle `k`: its first contact with `C k` is at the index
`findIdx`, the radial path is outside cycle `k` up to that index, and in the closed inner graph of
cycle `k` after it. (A copy of a private lemma of `Surface/Support.lean`.) -/
theorem ray_at_ring108 (hCyl : R.IsCylindrical) (hP : T.IsRays hR arcChoice hN hs P)
    (x : Fin K) (k : Fin s) :
    ∃ a₀, ∃ ha : a₀ < (P x).verts.length,
      (P x).verts.findIdx (fun v => decide (v ∈ (C k).verts)) = a₀ ∧
      (∀ j (_hj : j ≤ a₀), (P x).verts[j]'(by wr_omega) ∈ (T.ringOuter hR arcChoice hN k).verts) ∧
      (∀ j (_hj : j < a₀) (hj' : j < (P x).edges.length),
        (P x).edges[j] ∈ (T.ringOuter hR arcChoice hN k).edges) ∧
      (∀ j (hj : j < (P x).verts.length), a₀ < j →
        (P x).verts[j] ∈ (T.ringClosedInner hR arcChoice hN k).verts) ∧
      (∀ j (hj : j < (P x).edges.length), a₀ ≤ j →
        (P x).edges[j] ∈ (T.ringClosedInner hR arcChoice hN k).edges) := by
  have hΓ := T.fullTrace_isCycle hR (hN.grounded k) (hN.avoids_center k)
  have hlast : (P x).last ∈
      (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded k) (hN.avoids_center k))).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ k from Nat.zero_le _)).1
      (hP.1 x).1.2.2.1
  obtain ⟨a₀, a₁, ha01, ha1lt, hV_iff, hE_iff, hprefV, hprefE, _, hsufV, hsufE, _, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓ (hN.separates k)
      (T.trackNodes_fullTrace_subset hR (hN.grounded k) (hN.avoids_center k))
      (hP.1 x).1.1 (hP.1 x).1.2.1 hlast ((hP.1 x).2 k)
  have hfind : (P x).verts.findIdx (fun v => decide (v ∈ (C k).verts)) = a₀ := by
    rw [List.findIdx_eq (by wr_omega)]
    refine ⟨decide_eq_true ((hV_iff ⟨a₀, by wr_omega⟩).mpr ⟨le_refl _, ha01⟩), fun j hj => ?_⟩
    refine decide_eq_false fun hmem => ?_
    have := (hV_iff ⟨j, by wr_omega⟩).mp hmem
    dsimp only at this
    wr_omega
  refine ⟨a₀, by wr_omega, hfind, fun j hj => hprefV j hj, fun j hj hj' => hprefE j hj, ?_, ?_⟩
  · intro j hj hlt
    by_cases hle : j ≤ a₁
    · exact Or.inr ((hV_iff ⟨j, hj⟩).mpr ⟨by dsimp only; wr_omega, hle⟩)
    · exact Or.inl (hsufV j hj (by wr_omega))
  · intro j hj hle
    by_cases hlt : j < a₁
    · exact Or.inr ((hE_iff ⟨j, hj⟩).mpr ⟨hle, hlt⟩)
    · exact Or.inl (hsufE j hj (by wr_omega))

/-- The closed inner graph of cycle `k` misses the outer graph of every cycle `j > k`. -/
theorem closedInner_off_outer (hCyl : R.IsCylindrical) {k j : Fin s} (hkj : k < j) :
    (∀ v ∈ (T.ringClosedInner hR arcChoice hN k).verts,
      v ∉ (T.ringOuter hR arcChoice hN j).verts) ∧
    ∀ e ∈ (T.ringClosedInner hR arcChoice hN k).edges,
      e ∉ (T.ringOuter hR arcChoice hN j).edges := by
  have h := T.lemma_10_3_part1 hR hCyl arcChoice hN hkj
  exact ⟨fun v hv hvO => Set.disjoint_left.mp h.1 hv (Or.inl hvO),
    fun e he heO => Set.disjoint_left.mp h.2 he (Or.inl heO)⟩

/-- **A radial path is off `O_j` from its first vertex on a cycle `k < j` on.** -/
theorem ray_off_outer (hCyl : R.IsCylindrical) (hP : T.IsRays hR arcChoice hN hs P) (a : Fin K)
    {k j : Fin s} (hkj : k < j) {c₀ : ℕ} (hc₀ : c₀ < (P a).verts.length)
    (hc : (P a).verts[c₀] ∈ (C k).verts) :
    (∀ i (hi : i < (P a).verts.length), c₀ ≤ i →
      (P a).verts[i] ∉ (T.ringOuter hR arcChoice hN j).verts) ∧
    ∀ i (hi : i < (P a).edges.length), c₀ ≤ i →
      (P a).edges[i] ∉ (T.ringOuter hR arcChoice hN j).edges := by
  obtain ⟨a₀, ha, hfind, _, _, hin, hinE⟩ := ray_at_ring108 hCyl hP a k
  have hoff := closedInner_off_outer (T := T) (hR := hR) (arcChoice := arcChoice) (hN := hN)
    hCyl hkj
  have ha0 : a₀ ≤ c₀ := by
    by_contra hlt
    have h := List.not_of_lt_findIdx (p := fun v => decide (v ∈ (C k).verts))
      (xs := (P a).verts) (i := c₀) (by wr_omega)
    simp only [decide_eq_false_iff_not] at h
    exact h hc
  refine ⟨fun i hi hci => ?_, fun i hi hci => hoff.2 _ (hinE i hi (by wr_omega))⟩
  rcases Nat.eq_or_lt_of_le hci with rfl | hlt
  · exact hoff.1 _ (Or.inr hc)
  · exact hoff.1 _ (hin i hi (by wr_omega))

end TracedMap

namespace BandPicture

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-! ## The inner region -/

theorem mem_regionV {m : ℕ} (hm : 0 < m) (hm' : m - 1 < 3 * n + 2) {v : ℕ} :
    v ∈ pic.regionV m ↔ v ∈ pic.Vout ∨ ∃ o, v ∈ (pic.inside o ⟨m - 1, hm'⟩).verts := by
  unfold regionV
  constructor
  · rintro (h | ⟨o, _, _, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨o, h⟩
  · rintro (h | ⟨o, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨o, hm', hm, h⟩

theorem mem_regionE {m : ℕ} (hm : 0 < m) (hm' : m - 1 < 3 * n + 2) {e : ℕ} :
    e ∈ pic.regionE m ↔ e ∈ pic.Eout ∨ ∃ o, e ∈ (pic.inside o ⟨m - 1, hm'⟩).edges := by
  unfold regionE
  constructor
  · rintro (h | ⟨o, _, _, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨o, h⟩
  · rintro (h | ⟨o, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨o, hm', hm, h⟩

/-- The two ends of an edge of the inner region lie in the inner region. -/
theorem regionE_ends {m : ℕ} {e : ℕ} (he : e ∈ pic.regionE m) :
    ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ pic.regionV m ∧
      (S.graph.edge ⟨e, h⟩).2 ∈ pic.regionV m := by
  rcases he with he | ⟨o, h', hm, he⟩
  · obtain ⟨h, h1, h2⟩ := pic.Eout_sub e he
    exact ⟨h, Or.inl h1, Or.inl h2⟩
  · obtain ⟨h, h1, h2⟩ := (pic.inside_sub o _).1.2 e he
    exact ⟨h, Or.inr ⟨o, h', hm, h1⟩, Or.inr ⟨o, h', hm, h2⟩⟩

theorem regionV_lt {m : ℕ} {v : ℕ} (hv : v ∈ pic.regionV m) : v < S.graph.n := by
  rcases hv with hv | ⟨o, _, _, hv⟩
  · exact (pic.Vout_sub v hv).1
  · exact (pic.inside_sub o _).1.1 v hv

theorem regionV_not_Z {m : ℕ} {v : ℕ} (hv : v ∈ pic.regionV m) : v ∉ pic.Z := by
  rcases hv with hv | ⟨o, _, _, hv⟩
  · exact pic.Vout_not_Z hv
  · exact pic.inside_not_Z hv

/-- **The inner region at level `m` lies in the inner graph of cycle `g + m + 1`**, so it
misses the outer graph of every cycle `j > g + m + 1`. -/
theorem region_off (hCyl : R.IsCylindrical) {m : ℕ} (hm : 0 < m) (hm' : m - 1 < 3 * n)
    (j : Fin s) (hj : pic.g + m + 1 < j.1) :
    (∀ v ∈ pic.regionV m, v ∉ (T.ringOuter hR arcChoice hN j).verts) ∧
    ∀ e ∈ pic.regionE m, e ∉ (T.ringOuter hR arcChoice hN j).edges := by
  have h2 := TracedMap.closedInner_off_outer (T := T) (hR := hR) (arcChoice := arcChoice)
    (hN := hN) (k := ⟨pic.g + 2, by have := pic.g_lt; wr_omega⟩) (j := j) hCyl
    (show pic.g + 2 < j.1 by wr_omega)
  have hi := TracedMap.closedInner_off_outer (T := T) (hR := hR) (arcChoice := arcChoice)
    (hN := hN) (k := ⟨pic.g + (m - 1) + 2, by have := pic.g_lt; wr_omega⟩) (j := j) hCyl
    (show pic.g + (m - 1) + 2 < j.1 by wr_omega)
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · rcases hv with hv | ⟨o, _, _, hv⟩
    · exact h2.1 v (Or.inl (pic.enclose_out.1 v hv))
    · exact hi.1 v (Or.inl ((pic.enclose o ⟨m - 1, by wr_omega⟩ hm').1 v hv))
  · rcases he with he | ⟨o, _, _, he⟩
    · exact h2.2 e (Or.inl (pic.enclose_out.2 e he))
    · exact hi.2 e (Or.inl ((pic.enclose o ⟨m - 1, by wr_omega⟩ hm').2 e he))

/-! ## The gap radial paths -/

include pic in
/-- Two chosen gap radial paths on the same radial path belong to the same opening: they reach their
first opening node at the same index, and different openings have disjoint closed insides. -/
theorem gap_eq_opening {o o' : Fin κ.openings} {k : Fin (nG o)} {k' : Fin (nG o')}
    (h : gap o k = gap o' k') : o = o' := by
  obtain ⟨h1, _, h3⟩ := pic.cut_opening o k
  obtain ⟨h1', _, h3'⟩ := pic.cut_opening o' k'
  rw [h] at h1 h3
  have hcut : pic.cut o k = pic.cut o' k' := by
    rcases lt_trichotomy (pic.cut o k) (pic.cut o' k') with hlt | heq | hgt
    · exact absurd h1 (h3' _ hlt o)
    · exact heq
    · exact absurd h1' (h3 _ hgt o')
  rw [hcut] at h1
  by_contra hne
  exact pic.inside_disj hne (pic.opening_mem h1 ⟨0, by wr_omega⟩).1
    (pic.opening_mem h1' ⟨0, by wr_omega⟩).1

/-- The entry index of gap radial path `k` of opening `o` at level `i`: its first vertex on
`D_{i+1}`. -/
noncomputable def entry (o : Fin κ.openings) (k : Fin (nG o)) (i : Fin (3 * n + 2)) : ℕ :=
  Classical.choose (pic.levels o k i)

theorem entry_spec (o : Fin κ.openings) (k : Fin (nG o)) (i : Fin (3 * n + 2)) :
    pic.entry o k i ≤ pic.cut o k ∧
    (P (gap o k)).verts.getD (pic.entry o k i) 0 ∈ (pic.Dcyc o i).verts ∧
    (∀ j < pic.entry o k i, (P (gap o k)).verts.getD j 0 ∉ pic.Vout ∧
      ∀ o', (P (gap o k)).verts.getD j 0 ∉ (pic.inside o' i).verts) ∧
    ∀ j, pic.entry o k i ≤ j → j ≤ pic.cut o k →
      (P (gap o k)).verts.getD j 0 ∈ (pic.inside o i).verts :=
  Classical.choose_spec (pic.levels o k i)

/-- Up to its first opening node, a gap radial path is in the inner region at level `i + 1` exactly
from its entry index on, and there it is in the closed inside of its own opening. -/
theorem ray_regionV {o : Fin κ.openings} {k : Fin (nG o)} {i : Fin (3 * n + 2)} {j : ℕ}
    (hj : j ≤ pic.cut o k) (hv : (P (gap o k)).verts.getD j 0 ∈ pic.regionV (i.1 + 1)) :
    pic.entry o k i ≤ j ∧ (P (gap o k)).verts.getD j 0 ∈ (pic.inside o i).verts := by
  obtain ⟨_, _, hbefore, hafter⟩ := pic.entry_spec o k i
  have hle : pic.entry o k i ≤ j := by
    by_contra hlt
    obtain ⟨hV, hI⟩ := hbefore j (by wr_omega)
    rcases (pic.mem_regionV (m := i.1 + 1) (by wr_omega) (by simp only [Nat.add_sub_cancel]; wr_omega)).mp
      hv with h | ⟨o', h⟩
    · exact hV h
    · exact hI o' (by simpa only [Nat.add_sub_cancel] using h)
  exact ⟨hle, hafter j hle hj⟩

end BandPicture

/-! ## The network -/

namespace SplitInput

variable {p B x M : ℕ} {D : ℕ → ℕ}

/-- The opening of gap `0`. -/
def opL : Fin BandKind.planar.openings := ⟨0, by decide⟩

/-- The opening of gap `1`. -/
def opR : Fin BandKind.planar.openings := ⟨1, by decide⟩

theorem op_cases (o : Fin BandKind.planar.openings) : o = opL ∨ o = opR := by
  rcases o with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h (by simp only [BandKind.openings]; wr_omega)

theorem x_pos (I : SplitInput p B x M) : 0 < x := by have := I.x_ge; wr_omega

/-- The level-`x` index `x - 1` of the cycles. -/
def lvx (I : SplitInput p B x M) : Fin (3 * x + 2) := ⟨x - 1, by have := I.x_ge; wr_omega⟩

variable {I : SplitInput p B x M}

namespace Drawn

variable (dr : I.Drawn D)

/-- The vertices of the legs of the chosen gap radial paths, up to their first opening node. -/
def legV : Set ℕ :=
  {v | ∃ o k, ∃ i ≤ dr.pic.cut o k, (I.rotRay dr.pc.shift (dr.pc.gap o k)).verts.getD i 0 = v}

/-- The edges of the legs of the chosen gap radial paths, up to their first opening node. -/
def legE : Set ℕ :=
  {e | ∃ o k, ∃ i < dr.pic.cut o k, (I.rotRay dr.pc.shift (dr.pc.gap o k)).edges.getD i 0 = e}

/-- The vertices of the network: the inner region at level `x` and the legs. -/
noncomputable def netV : Set ℕ := dr.pic.regionV x ∪ dr.legV

/-- The edges of the network: the edges of the inner region at level `x` and of the legs. -/
noncomputable def netE : Set ℕ := dr.pic.regionE x ∪ dr.legE

/-- The network as a subgraph. -/
noncomputable def netSub : Subgraph := ⟨dr.netV, dr.netE⟩

/-- The network as a graph: `S` with only the edges of the network. -/
noncomputable def net : Graph := I.S.graph.keepEdges dr.netE

theorem ray_path (a : Fin I.t) :
    (I.rotRay dr.pc.shift a).IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} :=
  ((I.rotRay_isRays dr.pc.shift).1 a).1.1

theorem rays_disj {a b : Fin I.t} (hab : a ≠ b) {v : ℕ}
    (ha : v ∈ (I.rotRay dr.pc.shift a).verts) : v ∉ (I.rotRay dr.pc.shift b).verts :=
  fun hb => Set.disjoint_left.mp ((I.rotRay_isRays dr.pc.shift).2.1 a b hab) ha hb

theorem cut_lt (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)) :
    dr.pic.cut o k < (I.rotRay dr.pc.shift (dr.pc.gap o k)).verts.length :=
  (dr.pic.join_lt_cut o k).2

theorem mem_regionV_x {v : ℕ} :
    v ∈ dr.pic.regionV x ↔ v ∈ dr.pic.Vout ∨ ∃ o, v ∈ (dr.pic.inside o I.lvx).verts :=
  dr.pic.mem_regionV (m := x) I.x_pos _

theorem mem_regionE_x {e : ℕ} :
    e ∈ dr.pic.regionE x ↔ e ∈ dr.pic.Eout ∨ ∃ o, e ∈ (dr.pic.inside o I.lvx).edges :=
  dr.pic.mem_regionE (m := x) I.x_pos _

/-- **The network is a subgraph of `S`.** -/
theorem netSub_isSubgraph : dr.netSub.IsSubgraphOf I.S.graph := by
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · rcases hv with hv | ⟨o, k, i, hi, rfl⟩
    · exact dr.pic.regionV_lt hv
    · have hlt := dr.cut_lt o k
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact (dr.ray_path _).2.2.2.1 _ (List.getElem_mem _)
  · rcases he with he | ⟨o, k, i, hi, rfl⟩
    · obtain ⟨h, h1, h2⟩ := dr.pic.regionE_ends he
      exact ⟨h, Or.inl h1, Or.inl h2⟩
    · have hlt := dr.cut_lt o k
      have hP := dr.ray_path (dr.pc.gap o k)
      have hEL := hP.2.2.1
      obtain ⟨h, _, hJ⟩ := hP.2.2.2.2 ⟨i, by wr_omega⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      refine ⟨h, ?_⟩
      have m1 : (I.rotRay dr.pc.shift (dr.pc.gap o k)).verts.getD i 0 ∈ dr.netV :=
        Or.inr ⟨o, k, i, by wr_omega, rfl⟩
      have m2 : (I.rotRay dr.pc.shift (dr.pc.gap o k)).verts.getD (i + 1) 0 ∈ dr.netV :=
        Or.inr ⟨o, k, i + 1, by wr_omega, rfl⟩
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨e1 ▸ m1, e2 ▸ m2⟩
      · exact ⟨e1 ▸ m2, e2 ▸ m1⟩

/-- All chosen gap radial paths, those of opening `0` first. -/
noncomputable def gapAll : Fin (dr.pc.nG opL + dr.pc.nG opR) → Fin I.t :=
  Fin.append (dr.pc.gap opL) (dr.pc.gap opR)

theorem gapAll_injective : Function.Injective dr.gapAll := by
  intro a b h
  have inj : ∀ o, Function.Injective (dr.pc.gap o) := fun o => (dr.pc.gap_strictMono o).injective
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => simp only [gapAll, Fin.append_left] at h; rw [inj opL h]
    | right b =>
      simp only [gapAll, Fin.append_left, Fin.append_right] at h
      exact absurd (dr.pic.gap_eq_opening h) (by decide)
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      simp only [gapAll, Fin.append_left, Fin.append_right] at h
      exact absurd (dr.pic.gap_eq_opening h) (by decide)
    | right b => simp only [gapAll, Fin.append_right] at h; rw [inj opR h]

/-- The radial paths of all chosen gap radial paths. -/
noncomputable def gapRays (a : Fin (dr.pc.nG opL + dr.pc.nG opR)) : Path :=
  I.rotRay dr.pc.shift (dr.gapAll a)

theorem mem_gapRays {v : ℕ} :
    (∃ Q ∈ List.ofFn dr.gapRays, v ∈ Q.verts) ↔
      ∃ (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)),
        v ∈ (I.rotRay dr.pc.shift (dr.pc.gap o k)).verts := by
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hQ
    induction a using Fin.addCases with
    | left a => exact ⟨opL, a, by simpa [gapRays, gapAll] using hv⟩
    | right a => exact ⟨opR, a, by simpa [gapRays, gapAll] using hv⟩
  · rintro ⟨o, k, hv⟩
    rcases op_cases o with rfl | rfl
    · exact ⟨_, List.mem_ofFn.mpr ⟨Fin.castAdd _ k, rfl⟩, by
        simp only [gapRays, gapAll, Fin.append_left]; exact hv⟩
    · exact ⟨_, List.mem_ofFn.mpr ⟨Fin.natAdd _ k, rfl⟩, by
        simp only [gapRays, gapAll, Fin.append_right]; exact hv⟩

theorem mem_gapRays_edges {e : ℕ} :
    (∃ Q ∈ List.ofFn dr.gapRays, e ∈ Q.edges) ↔
      ∃ (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)),
        e ∈ (I.rotRay dr.pc.shift (dr.pc.gap o k)).edges := by
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hQ
    induction a using Fin.addCases with
    | left a => exact ⟨opL, a, by simpa [gapRays, gapAll] using hv⟩
    | right a => exact ⟨opR, a, by simpa [gapRays, gapAll] using hv⟩
  · rintro ⟨o, k, hv⟩
    rcases op_cases o with rfl | rfl
    · exact ⟨_, List.mem_ofFn.mpr ⟨Fin.castAdd _ k, rfl⟩, by
        simp only [gapRays, gapAll, Fin.append_left]; exact hv⟩
    · exact ⟨_, List.mem_ofFn.mpr ⟨Fin.natAdd _ k, rfl⟩, by
        simp only [gapRays, gapAll, Fin.append_right]; exact hv⟩

/-- The cycle `g + x + 2`, beyond the inner region at level `x`. -/
def ringA : Fin I.t := ⟨dr.pic.g + x + 2, by have := dr.pic.g_lt; have := I.t_def; wr_omega⟩

/-- A gap radial path is off `O_j` from its first opening node on, for `j > g`. -/
theorem ray_off (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)) (j : Fin I.t)
    (hj : dr.pic.g < j.1) :
    (∀ i (hi : i < (I.rotRay dr.pc.shift (dr.pc.gap o k)).verts.length), dr.pic.cut o k ≤ i →
      (I.rotRay dr.pc.shift (dr.pc.gap o k)).verts[i] ∉
        (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN j).verts) ∧
    ∀ i (hi : i < (I.rotRay dr.pc.shift (dr.pc.gap o k)).edges.length), dr.pic.cut o k ≤ i →
      (I.rotRay dr.pc.shift (dr.pc.gap o k)).edges[i] ∉
        (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN j).edges := by
  have hlt := dr.cut_lt o k
  have hc := (dr.pic.cut_opening o k).2.1
  rw [List.getD_eq_getElem _ _ hlt] at hc
  exact TracedMap.ray_off_outer I.cyl.hCyl (I.rotRay_isRays dr.pc.shift) (dr.pc.gap o k)
    (k := ⟨dr.pic.g, by have := dr.pic.g_lt; wr_omega⟩) (j := j) (show dr.pic.g < j.1 from hj) hlt hc

/-- **The network agrees with the chosen gap radial paths outside the cycle `g + x + 2`**: the inner
region lies in the closed inner graph of cycle `g + x + 1`, and each gap radial path is off this
outer graph from its first opening node on. -/
theorem netSub_agrees :
    dr.netSub.AgreesOn (unionPaths (List.ofFn dr.gapRays))
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN dr.ringA) := by
  have hreg := dr.pic.region_off I.cyl.hCyl (m := x) I.x_pos
    (by have := I.x_ge; wr_omega) dr.ringA (by simp only [ringA]; wr_omega)
  have hgA : dr.pic.g < dr.ringA.1 := by simp only [ringA]; wr_omega
  constructor
  · ext v
    simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv | ⟨o, k, i, hi, rfl⟩, hO⟩
      · exact absurd hO (hreg.1 v hv)
      · refine ⟨dr.mem_gapRays.mpr ⟨o, k, ?_⟩, hO⟩
        have hlt := dr.cut_lt o k
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        exact List.getElem_mem _
    · rintro ⟨hv, hO⟩
      obtain ⟨o, k, hv⟩ := dr.mem_gapRays.mp hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      have hic : i < dr.pic.cut o k := by
        by_contra hge
        exact (dr.ray_off o k dr.ringA hgA).1 i hi (by wr_omega) hO
      refine ⟨Or.inr ⟨o, k, i, by wr_omega, ?_⟩, hO⟩
      rw [List.getD_eq_getElem _ _ hi]
  · ext e
    simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨he | ⟨o, k, i, hi, rfl⟩, hO⟩
      · exact absurd hO (hreg.2 e he)
      · refine ⟨dr.mem_gapRays_edges.mpr ⟨o, k, ?_⟩, hO⟩
        have hlt := dr.cut_lt o k
        have hEL := (dr.ray_path (dr.pc.gap o k)).2.2.1
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        exact List.getElem_mem _
    · rintro ⟨he, hO⟩
      obtain ⟨o, k, he⟩ := dr.mem_gapRays_edges.mp he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hic : i < dr.pic.cut o k := by
        by_contra hge
        exact (dr.ray_off o k dr.ringA hgA).2 i hi (by wr_omega) hO
      refine ⟨Or.inr ⟨o, k, i, hic, ?_⟩, hO⟩
      rw [List.getD_eq_getElem _ _ hi]

end Drawn

end SplitInput

end

end MinorDecomp
