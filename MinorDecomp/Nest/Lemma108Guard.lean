module

public import MinorDecomp.Nest.Lemma108Build
public import MinorDecomp.Nest.Lemma108Lift
import MinorDecomp.Wram.FastArithHook

/-!
# The guards of Lemma 10.8

The witness of each child in the proof of Lemma 10.8 (`lem:disk-split`) traces a
specified additional path from its end in the opposite gap. This file collects what the proof uses
about a path of `Q` read from one end to the other.

* `fc k`: the index on rotated radial path `k` of its first vertex on the restriction cycle
  `C_{6u+13}`. The first opening node of a gap radial path comes before it (`cut_lt_fc`).
* `forced`: a path that agrees with two radial paths outside the restriction cycle begins with the
  first radial path and ends with the second, up to their first vertices on that cycle (Lemma 10.3,
  part 3).
* `GView`: a path of `Q` read from its end on one chosen gap radial path to its end on another. A
  guard meets a closed inside only in the outstanding graph or on one of its two radial paths,
  before the first opening node or in the closed level-`1` inside (`guard_meets'`, from
  `BandPicture.guard_meets`).
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M}

/-! ## The paths of `Q` -/

theorem qPath_path (i : Fin I.u) :
    (I.qPath i).IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} :=
  (I.hQ.1 _ (I.qPath_mem i)).1

theorem qPath_proper (i : Fin I.u) : ∀ v ∈ (I.qPath i).inner, v ∉ I.S.sites :=
  (I.hQ.1 _ (I.qPath_mem i)).2

theorem qPath_disj {i i' : Fin I.u} (h : i ≠ i') {v : ℕ} (hv : v ∈ (I.qPath i).verts) :
    v ∉ (I.qPath i').verts :=
  I.hQ.2.1 ⟨i.1, I.path_lt i⟩ ⟨i'.1, I.path_lt i'⟩
    (fun e => h (Fin.ext (Fin.mk.inj e))) v hv

/-- The ends of an edge of a path are vertices of the path. -/
theorem Path.edge_ends_in {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E) {e : ℕ}
    (he : e ∈ P.edges) :
    ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ P.verts ∧ (G.edge ⟨e, h⟩).2 ∈ P.verts := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨h, -, hJ⟩ := hP.2.2.2.2 ⟨i, hi⟩
  have hl := hP.2.2.1
  simp only [Fin.getElem_fin] at h hJ
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hJ
  refine ⟨h, ?_, ?_⟩
  · rcases hJ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> exact List.getElem_mem _
  · rcases hJ with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> exact List.getElem_mem _

theorem Path.toSubgraph_sub {G : Graph} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}) : P.toSubgraph.IsSubgraphOf G := by
  refine ⟨fun v hv => hP.2.2.2.1 v hv, fun e he => ?_⟩
  obtain ⟨h, h1, h2⟩ := Path.edge_ends_in hP he
  exact ⟨h, h1, h2⟩

theorem unionPaths_swap (P P' : Path) : unionPaths [P, P'] = unionPaths [P', P] := by
  unfold unionPaths
  congr 1
  · ext v; simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨Q, hQ | hQ, hv⟩ <;> exact ⟨Q, by tauto, hv⟩
  · ext v; simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨Q, hQ | hQ, hv⟩ <;> exact ⟨Q, by tauto, hv⟩

namespace PlanarChoice

variable {r : ℕ} (pc : I.PlanarChoice r)

theorem guardPaths_getD (j : ℕ) (hj : j < pc.guards.length) :
    pc.guardPaths.getD j ⟨[], []⟩ = I.qPath pc.guards[j] := by
  unfold guardPaths
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp only [List.getElem_map]
  rw [List.getD_eq_getElem _ _ (I.path_lt _)]
  rfl

theorem guardPairs_length : pc.guardPairs.length = pc.guards.length := by
  simp [guardPairs]

theorem guardPairs_getElem (j : ℕ) (hj : j < pc.guardPairs.length) :
    pc.guardPairs[j] =
      ((I.qRot pc.shift (Fin.castAdd I.u
          (pc.guards[j]'(by rw [← pc.guardPairs_length]; exact hj)))).1,
        (I.qRot pc.shift (Fin.natAdd I.u
          (I.π (pc.guards[j]'(by rw [← pc.guardPairs_length]; exact hj))))).1) := by
  have hj' : j < pc.guards.length := by rw [← pc.guardPairs_length]; exact hj
  simp only [guardPairs, List.getElem_map]
  have hu : I.u = M * x / 32 := rfl
  have := (I.π pc.guards[j]).2
  have := (pc.guards[j]).2
  rw [List.getD_eq_getElem _ _ (by rw [I.qPairs_length]; exact (pc.guards[j]).2), I.qPairs_getElem,
    gapIndex_of_lt _ (by wr_omega), gapIndex_of_lt _ (by wr_omega)]
  rfl

end PlanarChoice

namespace Drawn

variable {D : ℕ → ℕ} {dr : I.Drawn D}

/-! ## The first vertex on the restriction cycle -/

variable (dr) in
/-- The index on rotated radial path `k` of its first vertex on the restriction cycle `C_{6u+13}`.
-/
noncomputable def fc (k : Fin I.t) : ℕ :=
  (I.rotRay dr.pc.shift k).verts.findIdx fun v => decide (v ∈ (I.cyl.C I.cropC).verts)

theorem fc_lt (k : Fin I.t) : dr.fc k < (I.rotRay dr.pc.shift k).verts.length := by
  obtain ⟨a₀, ha, hfind, -⟩ :=
    TracedMap.ray_at_ring108 I.cyl.hCyl (I.rotRay_isRays dr.pc.shift) k I.cropC
  unfold fc
  rw [hfind]
  exact ha

/-- Up to its first vertex on the restriction cycle, a radial path is in the outer graph of that
cycle. -/
theorem fc_outer (k : Fin I.t) {j : ℕ} (hj : j ≤ dr.fc k) :
    (I.rotRay dr.pc.shift k).verts[j]'(lt_of_le_of_lt hj (dr.fc_lt k)) ∈
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cropC).verts := by
  obtain ⟨a₀, ha, hfind, hO, -⟩ :=
    TracedMap.ray_at_ring108 I.cyl.hCyl (I.rotRay_isRays dr.pc.shift) k I.cropC
  have e : dr.fc k = a₀ := by unfold fc; exact hfind
  exact hO j (by wr_omega)

/-- Before its first vertex on the restriction cycle, a radial path misses that cycle. -/
theorem fc_not_C (k : Fin I.t) {j : ℕ} (hj : j < dr.fc k) :
    (I.rotRay dr.pc.shift k).verts[j]'(lt_trans hj (dr.fc_lt k)) ∉ (I.cyl.C I.cropC).verts := by
  have h := List.not_of_lt_findIdx (p := fun v => decide (v ∈ (I.cyl.C I.cropC).verts))
    (xs := (I.rotRay dr.pc.shift k).verts) (i := j) (by unfold fc at hj; exact hj)
  simp only [decide_eq_false_iff_not] at h
  exact h

/-- From its first vertex on the restriction cycle on, a radial path is in the closed inner graph of
that cycle. -/
theorem fc_inner (k : Fin I.t) {j : ℕ} (hj : dr.fc k ≤ j)
    (hjl : j < (I.rotRay dr.pc.shift k).verts.length) :
    (I.rotRay dr.pc.shift k).verts[j] ∈
      (I.cyl.T.ringClosedInner I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cropC).verts := by
  obtain ⟨a₀, ha, hfind, -, -, hin, -⟩ :=
    TracedMap.ray_at_ring108 I.cyl.hCyl (I.rotRay_isRays dr.pc.shift) k I.cropC
  have e : dr.fc k = a₀ := by unfold fc; exact hfind
  rcases Nat.eq_or_lt_of_le hj with h | h
  · right
    have h1 := List.findIdx_getElem (p := fun v => decide (v ∈ (I.cyl.C I.cropC).verts))
      (xs := (I.rotRay dr.pc.shift k).verts) (w := by rw [hfind]; exact ha)
    simp only [decide_eq_true_eq] at h1
    have e2 : j = (I.rotRay dr.pc.shift k).verts.findIdx
        (fun v => decide (v ∈ (I.cyl.C I.cropC).verts)) := by rw [hfind]; wr_omega
    subst e2
    exact h1
  · exact hin j hjl (by wr_omega)

/-- The first opening node of a gap radial path comes before its first vertex on the restriction
cycle: it lies on the cycle `C_g`, and `g` is beyond the restriction cycle. -/
theorem cut_lt_fc (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)) :
    dr.pic.cut o k < dr.fc (dr.pc.gap o k) := by
  by_contra hle
  push Not at hle
  have hlt := dr.cut_lt o k
  have hc := (dr.pic.cut_opening o k).2.1
  rw [List.getD_eq_getElem _ _ hlt] at hc
  have hin := fc_inner (dr := dr) (dr.pc.gap o k) hle hlt
  have hg : I.cropC < (⟨dr.pic.g, by have := dr.pic.g_lt; have := I.t_def; wr_omega⟩ :
      Fin I.t) := by
    show I.cropC.1 < dr.pic.g
    exact dr.pic.crop_lt
  have hd := I.cyl.T.lemma_10_3_part1 I.cyl.hR I.cyl.hCyl I.cyl.arcChoice I.cyl.hN hg
  exact Set.disjoint_left.mp hd.1 hin (Or.inr hc)

/-! ## A path that agrees with two radial paths outside the restriction cycle -/

/-- **Pendant prefixes** (Lemma 10.3, part 3): a path in a subgraph that agrees with the radial
paths `a` and `b` outside the restriction cycle, from the end of `a` to the end of `b`, begins with
radial path `a` and ends with radial path `b` reversed, up to their first vertices on that cycle. -/
theorem forced {H : Subgraph} (hH : H.IsSubgraphOf I.S.graph) {a b : Fin I.t} (hab : a ≠ b)
    (hag : H.AgreesOn (unionPaths [I.rotRay dr.pc.shift a, I.rotRay dr.pc.shift b])
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cropC))
    {Q : Path} (hQ : Q.IsPathIn I.S.graph H.verts H.edges)
    (h1 : Q.first = (I.rotRay dr.pc.shift a).first) (h2 : Q.last = (I.rotRay dr.pc.shift b).first) :
    (∀ m (hm : m ≤ dr.fc a), ∃ h : m < Q.verts.length,
      Q.verts[m] = (I.rotRay dr.pc.shift a).verts[m]'(lt_of_le_of_lt hm (dr.fc_lt a))) ∧
    (∀ m (hm : m ≤ dr.fc b), ∃ h : m < Q.verts.length,
      Q.verts[Q.verts.length - 1 - m] =
        (I.rotRay dr.pc.shift b).verts[m]'(lt_of_le_of_lt hm (dr.fc_lt b))) := by
  have hR := I.rotRay_isRays dr.pc.shift
  let P : Fin 2 → Path := ![I.rotRay dr.pc.shift a, I.rotRay dr.pc.shift b]
  let ab : Fin 2 → Fin I.t := ![a, b]
  have hP : ∀ r, P r = I.rotRay dr.pc.shift (ab r) := by
    intro r; fin_cases r <;> rfl
  have hP_orth : ∀ r : Fin 2, I.cyl.T.IsOrthogonal I.cyl.arcChoice I.cyl.ht_pos
      (fun m => I.cyl.T.fullTrace I.cyl.hR (I.cyl.hN.grounded m) (I.cyl.hN.avoids_center m))
      I.cyl.C (P r) := fun r => by rw [hP]; exact hR.1 _
  have hP_disj : ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ →
      Disjoint {v | v ∈ (P r₁).verts} {v | v ∈ (P r₂).verts} := by
    intro r₁ r₂ hne
    rw [hP, hP]
    apply hR.2.1
    fin_cases r₁ <;> fin_cases r₂ <;> simp_all [ab]
    exact fun h => hab h.symm
  have hag' : H.AgreesOn (unionPaths (List.ofFn P))
      (I.cyl.T.outerSubgraph I.cyl.arcChoice
        (I.cyl.T.fullTrace I.cyl.hR (I.cyl.hN.grounded I.cropC)
          (I.cyl.hN.avoids_center I.cropC))) := by
    have e : List.ofFn P = [I.rotRay dr.pc.shift a, I.rotRay dr.pc.shift b] := by
      simp [P]
    rw [e]
    exact hag
  have hlt : ∀ r : Fin 2, dr.fc (ab r) < (P r).verts.length := fun r => by
    rw [hP]; exact dr.fc_lt _
  have hfirst : ∀ r : Fin 2, ∀ m (hm : m < dr.fc (ab r)),
      (P r).verts[m]'(by have := hlt r; wr_omega) ∉ (I.cyl.C I.cropC).verts := by
    intro r m hm
    have := dr.fc_not_C (ab r) hm
    fin_cases r <;> exact this
  have hf := I.cyl.T.pendant_prefix_forced I.cyl.hR I.cyl.hCyl I.cyl.arcChoice I.cyl.ht_pos
    I.cyl.hN I.cropC P hP_orth hP_disj hH hag' (fun r => dr.fc (ab r)) hlt hfirst
    (a := 0) (b := 1) (by decide) hQ h1 h2
  exact ⟨fun m hm => hf.1 m hm, fun m hm => hf.2.2.1 m hm⟩

/-- A radial path other than `a` and `b` misses a subgraph that agrees with these two radial paths
outside the restriction cycle, up to its first vertex on that cycle. -/
theorem off_pair {H : Subgraph} {a b : Fin I.t}
    (hag : ∀ v ∈ H.verts, v ∈ (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cropC).verts →
      v ∈ (I.rotRay dr.pc.shift a).verts ∨ v ∈ (I.rotRay dr.pc.shift b).verts)
    {k : Fin I.t} (hka : k ≠ a) (hkb : k ≠ b) {j : ℕ} (hj : j ≤ dr.fc k) :
    (I.rotRay dr.pc.shift k).verts[j]'(lt_of_le_of_lt hj (dr.fc_lt k)) ∉ H.verts := by
  intro hv
  rcases hag _ hv (dr.fc_outer k hj) with h | h
  · exact dr.rays_disj hka (List.getElem_mem _) h
  · exact dr.rays_disj hkb (List.getElem_mem _) h

/-! ## The guards meet the closed insides only on their radial paths -/

/-- A guard end in the gap of opening `o` is a chosen gap radial path of `o`. -/
theorem guard_end_gap {g : Fin I.u} (hg : g ∈ dr.pc.guards) {o : Fin BandKind.planar.openings}
    {a : Fin I.t} (ha : a = I.qRot dr.pc.shift (Fin.castAdd I.u g) ∨
      a = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g)))
    (hgap : BandKind.planar.InGap (max (D p) p * x) dr.pc.blk o.1 a.1) :
    ∃ k, dr.pc.gap o k = a :=
  dr.pc.exists_gap_of_mem (dr.pc.mem_gapSet.mpr ⟨Or.inr (Or.inr ⟨g, hg, ha⟩), hgap⟩)

/-- **A guard meets a closed inside only in the outstanding graph, or on one of its two radial paths
when that radial path is a chosen gap radial path of the opening: up to its first opening node, or
past it in the closed level-`1` inside** (`BandPicture.guard_meets`). -/
theorem guard_meets' {g : Fin I.u} (hg : g ∈ dr.pc.guards) (o : Fin BandKind.planar.openings)
    (i : Fin (3 * x + 2)) {v : ℕ} (hv : v ∈ (I.qPath g).verts)
    (hin : v ∈ (dr.pic.inside o i).verts) :
    v ∈ dr.pic.Vout ∨ ∃ k : Fin (dr.pc.nG o),
      (dr.pc.gap o k = I.qRot dr.pc.shift (Fin.castAdd I.u g) ∨
        dr.pc.gap o k = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g))) ∧
      ((∃ m ≤ dr.pic.cut o k, (dr.gray o k).verts.getD m 0 = v) ∨
        v ∈ (dr.pic.inside o ⟨0, by wr_omega⟩).verts) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have hj' : j < dr.pc.guardPairs.length := by rw [dr.pc.guardPairs_length]; exact hj
  have hv' : v ∈ (dr.pc.guardPaths.getD j ⟨[], []⟩).verts := by
    rw [dr.pc.guardPaths_getD j hj]; exact hv
  rcases dr.pic.guard_meets j hj' o i v hv' hin with h | ⟨a, ha, haK, hgapA, q, -, hqv, hbefore⟩
  · exact Or.inl h
  · right
    rw [dr.pc.guardPairs_getElem j hj'] at ha
    have ha' : (⟨a, haK⟩ : Fin I.t) = I.qRot dr.pc.shift (Fin.castAdd I.u dr.pc.guards[j]) ∨
        (⟨a, haK⟩ : Fin I.t) = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π dr.pc.guards[j])) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨k, hk⟩ := guard_end_gap (dr := dr) (List.getElem_mem _) ha' hgapA
    refine ⟨k, hk ▸ ha', ?_⟩
    rcases hbefore with hbefore | h0
    · refine Or.inl ⟨q, ?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hc := (dr.pic.cut_opening o k).1
        rw [hk] at hc
        exact hbefore _ hlt hc
      · unfold gray
        rw [hk]
        exact hqv
    · exact Or.inr h0

/-! ## The gaps of the guard ends -/

theorem red_end_gap1 {g : Fin I.u} (hg : g ∈ dr.pc.guards) (h : g.1 < dr.pc.sel0) :
    ∃ k, dr.pc.gap opR k = I.qRot dr.pc.shift (Fin.castAdd I.u g) := by
  apply guard_end_gap hg (Or.inl rfl)
  apply dr.pc.inGap1_of
  have := I.half_eq; have := I.t_eq; have := dr.pc.sel0_lt; have := I.u_def
  have := (I.π (dr.pc.sel ⟨0, dr.pc.hr⟩)).2
  rcases dr.pc.guard_red_val g with ⟨_, e⟩ | ⟨h', _⟩
  · rw [e]; wr_omega
  · wr_omega

theorem red_end_gap0 {g : Fin I.u} (hg : g ∈ dr.pc.guards)
    (h : (dr.pc.sel ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩).1 < g.1) :
    ∃ k, dr.pc.gap opL k = I.qRot dr.pc.shift (Fin.castAdd I.u g) := by
  apply guard_end_gap hg (Or.inl rfl)
  have := I.half_eq; have := I.t_eq; have := dr.pc.sel0_lt; have := I.u_def; have := g.2
  have := dr.pc.sel0_le ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩
  rcases dr.pc.guard_red_val g with ⟨h', _⟩ | ⟨_, e⟩
  · wr_omega
  · apply dr.pc.inGap0_of <;> rw [e] <;> wr_omega

theorem blue_end_gap1 {g : Fin I.u} (hg : g ∈ dr.pc.guards)
    (h : (I.π (dr.pc.sel ⟨0, dr.pc.hr⟩)).1 < (I.π g).1) :
    ∃ k, dr.pc.gap opR k = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g)) := by
  apply guard_end_gap hg (Or.inr rfl)
  apply dr.pc.inGap1_of
  have := I.half_eq; have := I.t_eq; have := dr.pc.sel0_lt; have := I.u_def
  rw [dr.pc.blue_val g]
  wr_omega

theorem blue_end_gap0 {g : Fin I.u} (hg : g ∈ dr.pc.guards)
    (h : (I.π g).1 < (I.π (dr.pc.sel ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩)).1) :
    ∃ k, dr.pc.gap opL k = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g)) := by
  apply guard_end_gap hg (Or.inr rfl)
  have := I.half_eq; have := I.t_eq; have := dr.pc.sel0_lt; have := I.u_def
  have := dr.pc.sel_lt ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩
  have := dr.pc.sel0_le ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩
  apply dr.pc.inGap0_of <;> rw [dr.pc.blue_val g] <;> wr_omega

/-! ## A path of `Q` read from one chosen gap radial path to another -/

theorem rotRay_qRot (k : Fin (I.u + I.u)) :
    I.rotRay dr.pc.shift (I.qRot dr.pc.shift k) = I.cyl.allRadials (I.qRayIdx k) := by
  rw [qRot, I.rotRay_rotIdx dr.pc.shift_le]

/-- A path of `Q` agrees with its two radial paths outside the restriction cycle. -/
theorem qPath_agree_rot (g : Fin I.u) :
    (I.qPath g).toSubgraph.AgreesOn
      (unionPaths [I.rotRay dr.pc.shift (I.qRot dr.pc.shift (Fin.castAdd I.u g)),
        I.rotRay dr.pc.shift (I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g)))])
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cropC) := by
  rw [rotRay_qRot, rotRay_qRot]
  exact I.qPath_agrees I.cropC I.crop0_lt_cropC g

theorem qPath_first_rot (g : Fin I.u) :
    (I.qPath g).first = (I.rotRay dr.pc.shift (I.qRot dr.pc.shift (Fin.castAdd I.u g))).first := by
  rw [rotRay_qRot, ← I.qRay_def, I.qRay_red]
  exact (I.qPath_ends g).1

theorem qPath_last_rot (g : Fin I.u) :
    (I.qPath g).last =
      (I.rotRay dr.pc.shift (I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g)))).first := by
  rw [rotRay_qRot, ← I.qRay_def, I.qRay_blue]
  exact (I.qPath_ends g).2

theorem qRot_ends_ne (g : Fin I.u) :
    I.qRot dr.pc.shift (Fin.castAdd I.u g) ≠ I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g)) := by
  intro h
  have := congrArg Fin.val (I.qRot_injective dr.pc.shift_le h)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  have := g.2
  wr_omega

variable (dr) in
/-- **A path of `Q` read from its end on the chosen gap radial path `ka` of `oa` to its end on the
chosen gap radial path `kb` of `ob`.** It begins with the first radial path and ends with the
second, up to their first vertices on the restriction cycle, it meets the outer graph of that cycle
only on these radial paths, and it meets a closed inside only in the outstanding graph or on one of
these radial paths up to its first opening node. -/
structure GView where
  q : Fin I.u
  q_mem : q ∈ dr.pc.guards
  gp : Path
  oa : Fin BandKind.planar.openings
  ka : Fin (dr.pc.nG oa)
  ob : Fin BandKind.planar.openings
  kb : Fin (dr.pc.nG ob)
  hab : dr.pc.gap oa ka ≠ dr.pc.gap ob kb
  ends : (dr.pc.gap oa ka = I.qRot dr.pc.shift (Fin.castAdd I.u q) ∧
      dr.pc.gap ob kb = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π q))) ∨
    (dr.pc.gap oa ka = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π q)) ∧
      dr.pc.gap ob kb = I.qRot dr.pc.shift (Fin.castAdd I.u q))
  verts_iff : ∀ v, v ∈ gp.verts ↔ v ∈ (I.qPath q).verts
  path : gp.IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m}
  proper : ∀ v ∈ gp.inner, v ∉ I.S.sites
  pre : ∀ m (hm : m ≤ dr.fc (dr.pc.gap oa ka)), ∃ h : m < gp.verts.length,
    gp.verts[m] = (dr.gray oa ka).verts[m]'(lt_of_le_of_lt hm (dr.fc_lt _))
  suf : ∀ m (hm : m ≤ dr.fc (dr.pc.gap ob kb)), ∃ h : m < gp.verts.length,
    gp.verts[gp.verts.length - 1 - m] = (dr.gray ob kb).verts[m]'(lt_of_le_of_lt hm (dr.fc_lt _))
  agree : ∀ v ∈ gp.verts,
    v ∈ (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cropC).verts →
    v ∈ (dr.gray oa ka).verts ∨ v ∈ (dr.gray ob kb).verts
  meets : ∀ o i, ∀ v ∈ gp.verts, v ∈ (dr.pic.inside o i).verts → v ∈ dr.pic.Vout ∨
    ∃ k : Fin (dr.pc.nG o), (dr.pc.gap o k = dr.pc.gap oa ka ∨ dr.pc.gap o k = dr.pc.gap ob kb) ∧
      ((∃ m ≤ dr.pic.cut o k, (dr.gray o k).verts.getD m 0 = v) ∨
        v ∈ (dr.pic.inside o ⟨0, by wr_omega⟩).verts)

/-- A specified additional path read in either direction, from the facts above. -/
noncomputable def GView.ofGuard {g : Fin I.u} (hg : g ∈ dr.pc.guards) (gp : Path)
    {oa ob : Fin BandKind.planar.openings} (ka : Fin (dr.pc.nG oa)) (kb : Fin (dr.pc.nG ob))
    (hends : (dr.pc.gap oa ka = I.qRot dr.pc.shift (Fin.castAdd I.u g) ∧
        dr.pc.gap ob kb = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g))) ∨
      (dr.pc.gap oa ka = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g)) ∧
        dr.pc.gap ob kb = I.qRot dr.pc.shift (Fin.castAdd I.u g)))
    (hverts : ∀ v, v ∈ gp.verts ↔ v ∈ (I.qPath g).verts)
    (hedges : ∀ e, e ∈ gp.edges ↔ e ∈ (I.qPath g).edges)
    (hpath : gp.IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m})
    (hproper : ∀ v ∈ gp.inner, v ∉ I.S.sites)
    (hfirst : gp.first = (dr.gray oa ka).first) (hlast : gp.last = (dr.gray ob kb).first) :
    dr.GView := by
  have hab : dr.pc.gap oa ka ≠ dr.pc.gap ob kb := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact qRot_ends_ne g
    · rw [h1, h2]; exact fun h => qRot_ends_ne g h.symm
  have hag : (I.qPath g).toSubgraph.AgreesOn
      (unionPaths [dr.gray oa ka, dr.gray ob kb])
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cropC) := by
    unfold gray
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact qPath_agree_rot g
    · rw [h1, h2, unionPaths_swap]; exact qPath_agree_rot g
  have hQ : gp.IsPathIn I.S.graph (I.qPath g).toSubgraph.verts (I.qPath g).toSubgraph.edges :=
    ⟨hpath.1, hpath.2.1, hpath.2.2.1, fun v hv => (hverts v).mp hv, fun i => by
      obtain ⟨h, -, hJ⟩ := hpath.2.2.2.2 i
      exact ⟨h, (hedges _).mp (List.getElem_mem i.2), hJ⟩⟩
  have hf := forced (dr := dr) (Path.toSubgraph_sub (I.qPath_path g)) hab hag hQ hfirst hlast
  exact ⟨g, hg, gp, oa, ka, ob, kb, hab, hends, hverts, hpath, hproper, hf.1, hf.2,
    fun v hv hO => by
      have hm : v ∈ (I.qPath g).toSubgraph.verts ∩
          (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cropC).verts :=
        ⟨(hverts v).mp hv, hO⟩
      rw [hag.1] at hm
      obtain ⟨⟨P, hP, hvP⟩, -⟩ := hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · exact Or.inl hvP
      · exact Or.inr hvP,
    fun o i v hv hin => by
      rcases guard_meets' hg o i ((hverts v).mp hv) hin with h | ⟨k, hk, hm⟩
      · exact Or.inl h
      · refine Or.inr ⟨k, ?_, hm⟩
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hk
        · rw [h1, h2]; exact hk.symm⟩

/-- A guard read from its red end. -/
noncomputable def GView.fwd {g : Fin I.u} (hg : g ∈ dr.pc.guards)
    {oa ob : Fin BandKind.planar.openings} (ka : Fin (dr.pc.nG oa)) (kb : Fin (dr.pc.nG ob))
    (ha : dr.pc.gap oa ka = I.qRot dr.pc.shift (Fin.castAdd I.u g))
    (hb : dr.pc.gap ob kb = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g))) : dr.GView :=
  GView.ofGuard hg (I.qPath g) ka kb (Or.inl ⟨ha, hb⟩) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (I.qPath_path g) (I.qPath_proper g)
    (by unfold gray; rw [ha]; exact qPath_first_rot g)
    (by unfold gray; rw [hb]; exact qPath_last_rot g)

/-- A guard read from its blue end. -/
noncomputable def GView.bwd {g : Fin I.u} (hg : g ∈ dr.pc.guards)
    {oa ob : Fin BandKind.planar.openings} (ka : Fin (dr.pc.nG oa)) (kb : Fin (dr.pc.nG ob))
    (ha : dr.pc.gap oa ka = I.qRot dr.pc.shift (Fin.natAdd I.u (I.π g)))
    (hb : dr.pc.gap ob kb = I.qRot dr.pc.shift (Fin.castAdd I.u g)) : dr.GView :=
  GView.ofGuard hg (I.qPath g).reverse ka kb (Or.inr ⟨ha, hb⟩)
    (fun _ => List.mem_reverse) (fun _ => List.mem_reverse)
    (Path.reverse_isPathIn (I.qPath_path g))
    (fun v hv => I.qPath_proper g v (Path.mem_inner_of_mem_reverse_inner hv))
    (by
      rw [Path.reverse_first (I.qPath_path g).1]
      unfold gray; rw [ha]; exact qPath_last_rot g)
    (by
      rw [Path.reverse_last (I.qPath_path g).1]
      unfold gray; rw [hb]; exact qPath_first_rot g)

end Drawn

end SplitInput

end

end MinorDecomp
