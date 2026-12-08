module

public import MinorDecomp.Nest.Lemma107LetterHandleLabels
public import MinorDecomp.Nest.Lemma107LetterCrossNodup
public import MinorDecomp.Nest.Lemma107LetterFar
import MinorDecomp.Wram.FastArithHook

/-!
# The labels of the cycle skeleton of a handle band are distinct

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) pastes the eight pieces of a
handle band into the prism over an octagon. The prism needs distinct labels (`Chords.labels_nodup`).
This is the crosscap's `Nest/Lemma107LetterCrossNodup.lean` with three sources.

The labels come from twenty lists: the four boundaries, the four gaps, the four sides of the
rectangles and the inner nodes of the eight chords. These lists are disjoint (`Chords.K_nodup`):

- the boundaries and gaps are the hole `Ω_g`, and the sides of the rectangles miss it;
- the inner nodes of `W1`, …, `W4` lie outside `C_g` and off `Ω_g`, while the sides and the inner
  nodes of the chords of the rectangles are pushed from inside `C_g`;
- the paths of `W1`, …, `W4` are disjoint (`pathW_disj`): their eight radial paths are distinct and
  their four arcs are disjoint;
- the two rectangles are disjoint, since their strips are (`ext.hst_V`), and in one rectangle the
  paths `a*` and `b*` are disjoint.

Each boundary is cut into runs, and the labels use each run at most once (`letterBank_count`).
-/

namespace MinorDecomp

@[expose] public section

/-- **Two paths of three parts each are disjoint.** Each path is a leg, an arc and a leg. The arcs
lie on a cycle and are disjoint, a leg meets the cycle only in the arc of its own path, and the legs
of the two paths are disjoint. -/
theorem letterTriple_disj {L1 A1 M1 L2 A2 M2 ring : List ℕ}
    (hA1 : ∀ v ∈ A1, v ∈ ring) (hA2 : ∀ v ∈ A2, v ∈ ring)
    (hL1 : ∀ v ∈ L1, v ∈ ring → v ∈ A1) (hM1 : ∀ v ∈ M1, v ∈ ring → v ∈ A1)
    (hL2 : ∀ v ∈ L2, v ∈ ring → v ∈ A2) (hM2 : ∀ v ∈ M2, v ∈ ring → v ∈ A2)
    (hAA : ∀ v ∈ A1, v ∉ A2)
    (h11 : ∀ v ∈ L1, v ∉ L2) (h12 : ∀ v ∈ L1, v ∉ M2) (h21 : ∀ v ∈ M1, v ∉ L2)
    (h22 : ∀ v ∈ M1, v ∉ M2) {v : ℕ} (h1 : v ∈ L1 ∨ v ∈ A1 ∨ v ∈ M1)
    (h2 : v ∈ L2 ∨ v ∈ A2 ∨ v ∈ M2) : False := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact h11 v h1 h2
  · exact hAA v (hL1 v h1 (hA2 v h2)) h2
  · exact h12 v h1 h2
  · exact hAA v h1 (hL2 v h2 (hA1 v h1))
  · exact hAA v h1 h2
  · exact hAA v h1 (hM2 v h2 (hA1 v h1))
  · exact h21 v h1 h2
  · exact hAA v (hM1 v h1 (hA2 v h2)) h2
  · exact h22 v h1 h2

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## Inside and outside `C_g` -/

/-- **The graphs inside and outside `C_g` share only `Ω_g`.** -/
theorem inOut {v : ℕ} (hI : v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts)
    (hO : v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts) : v ∈ su.ext.rc.Ω_g := by
  have hΓg_cyc : T.map.IsCycle su.ext.rc.Γ_g := su.ext.rc.hΓ_eq ▸
    T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded su.gR) (hN.avoids_center su.gR))
  have hΓg_sep : T.SeparatesCenter su.ext.rc.Γ_g := fun h =>
    hN.separates su.gR ((T.posTrace_sameFaceSide_iff _ _ _).mp (su.ext.rc.hΓ_eq ▸ h))
  have h := (T.inner_outer_partition hR su.hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1
  exact (su.ext.rc.hΩ_track v).mpr (h ▸ ⟨hI, hO⟩)

/-- A vertex pushed from the society inside `C_g`. -/
def IsIn (v : ℕ) : Prop := ∃ u < su.ext.rc.S_g.graph.n, su.ext.rc.emb.vEmb u = v

theorem IsIn.inner {v : ℕ} (h : su.IsIn v) :
    v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
  (su.ext.rc.emb.hv_img v).mpr h

/-- A vertex pushed from the strip of family `φ`. -/
def IsInR (φ : Fin 2) (v : ℕ) : Prop := ∃ u ∈ (su.ext.st φ).V_st, su.ext.rc.emb.vEmb u = v

theorem IsInR.isIn {φ : Fin 2} {v : ℕ} (h : su.IsInR φ v) : su.IsIn v := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, ((su.ext.st φ).hV_sub hu).1, rfl⟩

/-- **The two rectangles are disjoint**, since their strips are. -/
theorem IsInR_disj {v : ℕ} (h0 : su.IsInR 0 v) (h1 : su.IsInR 1 v) : False := by
  obtain ⟨u, hu, rfl⟩ := h0
  obtain ⟨u', hu', he⟩ := h1
  have heq : u' = u := su.ext.rc.emb.hv_inj ((su.ext.st 1).hV_sub hu').1
    ((su.ext.st 0).hV_sub hu).1 he
  subst heq
  exact Set.disjoint_left.mp su.ext.hst_V hu hu'

theorem IsInR_ne {φ ψ : Fin 2} (h : φ ≠ ψ) {v : ℕ} (hφ : su.IsInR φ v) (hψ : su.IsInR ψ v) :
    False := by
  have hφ2 := φ.2
  have hψ2 := ψ.2
  obtain rfl | rfl : φ = 0 ∨ φ = 1 := by wr_omega
  · obtain rfl : ψ = 1 := by wr_omega
    exact su.IsInR_disj hφ hψ
  · obtain rfl : ψ = 0 := by wr_omega
    exact su.IsInR_disj hψ hφ

/-- The two sides of a rectangle are pushed from its strip. -/
theorem side_inR {φ : Fin 2} {v : ℕ} (hv : v ∈ su.Rs φ ∨ v ∈ su.Ls φ) : su.IsInR φ v := by
  rcases hv with hv | hv
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hP := su.ext.hst_paths φ ⟨8 * n - 2, by wr_omega⟩
    exact ⟨u, (su.ext.st φ).hrails_V _ u ((Path.mem_inner_iff hP.2.1 hP.1 u).mp
      ((su.prep.rect φ).hR_sub u hu)).1, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hP := su.ext.hst_paths φ ⟨1, by wr_omega⟩
    exact ⟨u, (su.ext.st φ).hrails_V _ u ((Path.mem_inner_iff hP.2.1 hP.1 u).mp
      ((su.prep.rect φ).hL_sub u hu)).1, rfl⟩

/-- The two sides of a rectangle are labels of its cap. -/
theorem side_Λ {φ : Fin 2} {v : ℕ} (hv : v ∈ su.Rs φ ∨ v ∈ su.Ls φ) : v ∈ su.Λ φ := by
  simp only [Λ, List.mem_append]
  rcases hv with h | h
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr h

/-- A vertex of an inner path other than its two ends is pushed from its strip and is not on
`Ω_g`, since the inner vertices of a path are not society vertices. -/
theorem rail_inner {φ : Fin 2} {k : Fin (8 * n)} {v : ℕ}
    (hv : v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).verts) (hf : v ≠ su.cX φ k)
    (hl : v ≠ su.cY φ k) : su.IsInR φ v ∧ v ∉ su.ext.rc.Ω_g := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  have hP := su.ext.hst_paths φ k
  have hu_lt : u < su.ext.rc.S_g.graph.n := hP.2.2.2.1 u hu
  refine ⟨⟨u, (su.ext.st φ).hrails_V k u hu, rfl⟩, fun hΩ => ?_⟩
  have hin : u ∈ ((su.ext.st φ).rails k).inner := by
    refine (Path.mem_inner_iff hP.2.1 hP.1 u).mpr ⟨hu, fun h => hf ?_, fun h => hl ?_⟩
    · rw [cX_rail, h]
    · rw [cY_rail, h]
  exact su.ext.hst_proper φ k u hin (su.site_of_Ω hu_lt hΩ)

/-! ## The four annulus paths are disjoint -/

theorem legX_mem {φ : Fin 2} {k : Fin (8 * n)} {v : ℕ} (hv : v ∈ (su.legX φ k).verts) :
    v ∈ (radX₀ φ (su.ext.sel φ k)).verts := by
  obtain ⟨t, -, -, ht, rfl⟩ := (Path.mem_subpath_verts_iff
    (le_of_lt (su.ax_lt_fX _ φ k)) (su.fX_lt φ k) v).mp hv
  exact List.getElem_mem _

theorem legY_mem {φ : Fin 2} {k : Fin (8 * n)} {v : ℕ} (hv : v ∈ (su.legY φ k).verts) :
    v ∈ (radY₀ φ (su.ext.sel φ k)).verts := by
  obtain ⟨t, -, -, ht, rfl⟩ := (Path.mem_subpath_verts_iff
    (le_of_lt (su.ay_lt_fY _ φ k)) (su.fY_lt φ k) v).mp hv
  exact List.getElem_mem _

/-- On a leg `X`, only the first vertex is on the cycle of the extra level (`X_off`). -/
theorem legX_ring {φ : Fin 2} {k : Fin (8 * n)} {v : ℕ} (hv : v ∈ (su.legX φ k).verts)
    (hC : v ∈ (C (su.ring (letterEx n))).verts) :
    v = (su.radX φ k).verts[su.cyc.ax (letterEx n) φ k]'(by
      have := su.ax_lt_fX (letterEx n) φ k; have := su.fX_lt φ k; wr_omega) := by
  have h1 := su.ax_lt_fX (letterEx n) φ k
  obtain ⟨t, ht1, ht2, ht, rfl⟩ :=
    (Path.mem_subpath_verts_iff (le_of_lt h1) (su.fX_lt φ k) v).mp hv
  rcases Nat.lt_or_ge (su.cyc.ax (letterEx n) φ k) t with h | h
  · exact absurd hC (su.X_off (letterEx n) φ k ht h (le_trans ht2 (su.fX_le φ k)))
  · have : t = su.cyc.ax (letterEx n) φ k := by wr_omega
    subst this
    rfl

/-- On a leg `Y`, only the first vertex is on the cycle of the extra level (`Y_off`). -/
theorem legY_ring {φ : Fin 2} {k : Fin (8 * n)} {v : ℕ} (hv : v ∈ (su.legY φ k).verts)
    (hC : v ∈ (C (su.ring (letterEx n))).verts) :
    v = (su.radY φ k).verts[su.cyc.ay (letterEx n) φ k]'(by
      have := su.ay_lt_fY (letterEx n) φ k; have := su.fY_lt φ k; wr_omega) := by
  have h1 := su.ay_lt_fY (letterEx n) φ k
  obtain ⟨t, ht1, ht2, ht, rfl⟩ :=
    (Path.mem_subpath_verts_iff (le_of_lt h1) (su.fY_lt φ k) v).mp hv
  rcases Nat.lt_or_ge (su.cyc.ay (letterEx n) φ k) t with h | h
  · exact absurd hC (su.Y_off (letterEx n) φ k ht h (le_trans ht2 (su.fY_le φ k)))
  · have : t = su.cyc.ay (letterEx n) φ k := by wr_omega
    subst this
    rfl

theorem sel_ne_of {φ ψ : Fin 2} {k k' : Fin (8 * n)} (h : φ ≠ ψ ∨ k ≠ k') :
    φ ≠ ψ ∨ su.ext.sel φ k ≠ su.ext.sel ψ k' := by
  by_cases hφ : φ = ψ
  · subst hφ
    exact Or.inr fun e => (h.resolve_left (not_not.mpr rfl)) ((su.ext.hsel_mono φ).injective e)
  · exact Or.inl hφ

theorem legXX {φ ψ : Fin 2} {k k' : Fin (8 * n)} (h : φ ≠ ψ ∨ k ≠ k') :
    ∀ v ∈ (su.legX φ k).verts, v ∉ (su.legX ψ k').verts := fun _ h1 h2 =>
  Set.disjoint_left.mp (su.disj_XX (su.sel_ne_of h)) (su.legX_mem h1) (su.legX_mem h2)

theorem legYY {φ ψ : Fin 2} {k k' : Fin (8 * n)} (h : φ ≠ ψ ∨ k ≠ k') :
    ∀ v ∈ (su.legY φ k).verts, v ∉ (su.legY ψ k').verts := fun _ h1 h2 =>
  Set.disjoint_left.mp (su.disj_YY (su.sel_ne_of h)) (su.legY_mem h1) (su.legY_mem h2)

theorem legXY {φ ψ : Fin 2} {k k' : Fin (8 * n)} :
    ∀ v ∈ (su.legX φ k).verts, v ∉ (su.legY ψ k').verts := fun _ h1 h2 =>
  Set.disjoint_left.mp (su.disj_XY _ _ _ _) (su.legX_mem h1) (su.legY_mem h2)

theorem legYX {φ ψ : Fin 2} {k k' : Fin (8 * n)} :
    ∀ v ∈ (su.legY φ k).verts, v ∉ (su.legX ψ k').verts := fun v h1 h2 =>
  su.legXY v h2 h1

theorem aS_ne_bS : su.aS ≠ su.bS := ne_of_lt su.aS_lt_bS

theorem bS_ne_aS : su.bS ≠ su.aS := fun h => su.aS_ne_bS h.symm

/-- The cycle of the extra level, as a list. -/
abbrev ringL : List ℕ := (C (su.ring (letterEx n))).verts

theorem arcs_disj :
    (∀ v ∈ (su.cyc.arc1 (letterEx n)).verts, v ∉ (su.cyc.arc2 (letterEx n)).verts) ∧
    (∀ v ∈ (su.cyc.arc1 (letterEx n)).verts, v ∉ (su.cyc.arc3 (letterEx n)).verts) ∧
    (∀ v ∈ (su.cyc.arc1 (letterEx n)).verts, v ∉ (su.cyc.arc4 (letterEx n)).verts) ∧
    (∀ v ∈ (su.cyc.arc2 (letterEx n)).verts, v ∉ (su.cyc.arc3 (letterEx n)).verts) ∧
    (∀ v ∈ (su.cyc.arc2 (letterEx n)).verts, v ∉ (su.cyc.arc4 (letterEx n)).verts) ∧
    (∀ v ∈ (su.cyc.arc3 (letterEx n)).verts, v ∉ (su.cyc.arc4 (letterEx n)).verts) := by
  have h := su.cyc.harc_disj (letterEx n)
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at h
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, -⟩ := h
  exact ⟨fun v a b => Set.disjoint_left.mp h12 a b, fun v a b => Set.disjoint_left.mp h13 a b,
    fun v a b => Set.disjoint_left.mp h14 a b, fun v a b => Set.disjoint_left.mp h23 a b,
    fun v a b => Set.disjoint_left.mp h24 a b, fun v a b => Set.disjoint_left.mp h34 a b⟩

theorem arc_ring (A : Path)
    (hA : A ∈ [su.cyc.arc1 (letterEx n), su.cyc.arc2 (letterEx n), su.cyc.arc3 (letterEx n),
      su.cyc.arc4 (letterEx n)]) : ∀ v ∈ A.verts, v ∈ su.ringL :=
  (su.arc_props A hA).2.2.1

theorem arc_ne (A : Path)
    (hA : A ∈ [su.cyc.arc1 (letterEx n), su.cyc.arc2 (letterEx n), su.cyc.arc3 (letterEx n),
      su.cyc.arc4 (letterEx n)]) : A.verts ≠ [] :=
  (su.arc_props A hA).2.1

/-- The legs of `W1` meet the cycle only in the first arc. -/
theorem W1_legs :
    (∀ v ∈ (su.legX 1 su.aS).verts, v ∈ su.ringL → v ∈ (su.cyc.arc1 (letterEx n)).verts) ∧
    (∀ v ∈ (su.legX 0 su.bS).verts, v ∈ su.ringL → v ∈ (su.cyc.arc1 (letterEx n)).verts) := by
  have hne := su.arc_ne (su.cyc.arc1 (letterEx n)) (by simp)
  obtain ⟨hf, hl⟩ := su.cyc.harc1 (letterEx n)
  refine ⟨fun v hv hC => ?_, fun v hv hC => ?_⟩
  · rw [su.legX_ring hv hC]; exact hl ▸ letterPath_last_mem hne
  · rw [su.legX_ring hv hC]; exact hf ▸ letterPath_first_mem hne

theorem W2_legs :
    (∀ v ∈ (su.legY 0 su.bS).verts, v ∈ su.ringL → v ∈ (su.cyc.arc2 (letterEx n)).verts) ∧
    (∀ v ∈ (su.legX 1 su.bS).verts, v ∈ su.ringL → v ∈ (su.cyc.arc2 (letterEx n)).verts) := by
  have hne := su.arc_ne (su.cyc.arc2 (letterEx n)) (by simp)
  obtain ⟨hf, hl⟩ := su.cyc.harc2 (letterEx n)
  refine ⟨fun v hv hC => ?_, fun v hv hC => ?_⟩
  · rw [su.legY_ring hv hC]; exact hl ▸ letterPath_last_mem hne
  · rw [su.legX_ring hv hC]; exact hf ▸ letterPath_first_mem hne

theorem W3_legs :
    (∀ v ∈ (su.legY 1 su.bS).verts, v ∈ su.ringL → v ∈ (su.cyc.arc3 (letterEx n)).verts) ∧
    (∀ v ∈ (su.legY 0 su.aS).verts, v ∈ su.ringL → v ∈ (su.cyc.arc3 (letterEx n)).verts) := by
  have hne := su.arc_ne (su.cyc.arc3 (letterEx n)) (by simp)
  obtain ⟨hf, hl⟩ := su.cyc.harc3 (letterEx n)
  refine ⟨fun v hv hC => ?_, fun v hv hC => ?_⟩
  · rw [su.legY_ring hv hC]; exact hl ▸ letterPath_last_mem hne
  · rw [su.legY_ring hv hC]; exact hf ▸ letterPath_first_mem hne

theorem W4_legs :
    (∀ v ∈ (su.legX 0 su.aS).verts, v ∈ su.ringL → v ∈ (su.cyc.arc4 (letterEx n)).verts) ∧
    (∀ v ∈ (su.legY 1 su.aS).verts, v ∈ su.ringL → v ∈ (su.cyc.arc4 (letterEx n)).verts) := by
  have hne := su.arc_ne (su.cyc.arc4 (letterEx n)) (by simp)
  obtain ⟨hf, hl⟩ := su.cyc.harc4 (letterEx n)
  refine ⟨fun v hv hC => ?_, fun v hv hC => ?_⟩
  · rw [su.legX_ring hv hC]; exact hl ▸ letterPath_last_mem hne
  · rw [su.legY_ring hv hC]; exact hf ▸ letterPath_first_mem hne

theorem pathW12_disj {v : ℕ} (h1 : v ∈ su.pathW1.verts) (h2 : v ∈ su.pathW2.verts) : False :=
  letterTriple_disj (su.arc_ring (su.cyc.arc1 (letterEx n)) (by simp))
    (su.arc_ring (su.cyc.arc2 (letterEx n)) (by simp)) su.W1_legs.1
    su.W1_legs.2 su.W2_legs.1 su.W2_legs.2 su.arcs_disj.1 su.legXY
    (su.legXX (Or.inr su.aS_ne_bS)) su.legXY (su.legXX (Or.inl (by decide)))
    ((su.pathW1_props.2.2.2.2.1 v).mp h1) ((su.pathW2_props.2.2.2.2.1 v).mp h2)

theorem pathW13_disj {v : ℕ} (h1 : v ∈ su.pathW1.verts) (h3 : v ∈ su.pathW3.verts) : False :=
  letterTriple_disj (su.arc_ring (su.cyc.arc1 (letterEx n)) (by simp))
    (su.arc_ring (su.cyc.arc3 (letterEx n)) (by simp)) su.W1_legs.1
    su.W1_legs.2 su.W3_legs.1 su.W3_legs.2 su.arcs_disj.2.1 su.legXY su.legXY su.legXY
    su.legXY ((su.pathW1_props.2.2.2.2.1 v).mp h1) ((su.pathW3_props.2.2.2.2.1 v).mp h3)

theorem pathW14_disj {v : ℕ} (h1 : v ∈ su.pathW1.verts) (h4 : v ∈ su.pathW4.verts) : False :=
  letterTriple_disj (su.arc_ring (su.cyc.arc1 (letterEx n)) (by simp))
    (su.arc_ring (su.cyc.arc4 (letterEx n)) (by simp)) su.W1_legs.1
    su.W1_legs.2 su.W4_legs.1 su.W4_legs.2 su.arcs_disj.2.2.1 (su.legXX (Or.inl (by decide)))
    su.legXY (su.legXX (Or.inr su.bS_ne_aS)) su.legXY
    ((su.pathW1_props.2.2.2.2.1 v).mp h1) ((su.pathW4_props.2.2.2.2.1 v).mp h4)

theorem pathW23_disj {v : ℕ} (h2 : v ∈ su.pathW2.verts) (h3 : v ∈ su.pathW3.verts) : False :=
  letterTriple_disj (su.arc_ring (su.cyc.arc2 (letterEx n)) (by simp))
    (su.arc_ring (su.cyc.arc3 (letterEx n)) (by simp)) su.W2_legs.1
    su.W2_legs.2 su.W3_legs.1 su.W3_legs.2 su.arcs_disj.2.2.2.1 (su.legYY (Or.inl (by decide)))
    (su.legYY (Or.inr su.bS_ne_aS)) su.legXY su.legXY
    ((su.pathW2_props.2.2.2.2.1 v).mp h2) ((su.pathW3_props.2.2.2.2.1 v).mp h3)

theorem pathW24_disj {v : ℕ} (h2 : v ∈ su.pathW2.verts) (h4 : v ∈ su.pathW4.verts) : False :=
  letterTriple_disj (su.arc_ring (su.cyc.arc2 (letterEx n)) (by simp))
    (su.arc_ring (su.cyc.arc4 (letterEx n)) (by simp)) su.W2_legs.1
    su.W2_legs.2 su.W4_legs.1 su.W4_legs.2 su.arcs_disj.2.2.2.2.1 su.legYX
    (su.legYY (Or.inl (by decide))) (su.legXX (Or.inl (by decide))) su.legXY
    ((su.pathW2_props.2.2.2.2.1 v).mp h2) ((su.pathW4_props.2.2.2.2.1 v).mp h4)

theorem pathW34_disj {v : ℕ} (h3 : v ∈ su.pathW3.verts) (h4 : v ∈ su.pathW4.verts) : False :=
  letterTriple_disj (su.arc_ring (su.cyc.arc3 (letterEx n)) (by simp))
    (su.arc_ring (su.cyc.arc4 (letterEx n)) (by simp)) su.W3_legs.1
    su.W3_legs.2 su.W4_legs.1 su.W4_legs.2 su.arcs_disj.2.2.2.2.2 su.legYX
    (su.legYY (Or.inr su.bS_ne_aS)) su.legYX (su.legYY (Or.inl (by decide)))
    ((su.pathW3_props.2.2.2.2.1 v).mp h3) ((su.pathW4_props.2.2.2.2.1 v).mp h4)

namespace Chords

variable {su} (ch : su.Chords)

/-! ## The inner nodes of the chords -/

/-- The inner nodes of a chord of the annulus lie outside `C_g`, off `Ω_g`, so they are not
pushed from inside. -/
theorem Wmid_out' (W : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc) {v : ℕ} (hW : v ∈ W.mid) :
    ¬ su.IsIn v ∧ v ∉ su.ext.rc.Ω_g := by
  have hA := letterAnnulus_props su.ext.rc su.msA
  have hΩ : v ∉ su.ext.rc.Ω_g := fun h => W.mid_not_Ω hW (su.mem_Ωc.mpr h)
  refine ⟨fun hin => hΩ (su.inOut hin.inner ?_), hΩ⟩
  exact su.ext.rc.hM_out_nodes v ((hA.2.2.2.1 v).mp (W.src_node_of_ν (by
    rw [W.ν_eq]; exact List.mem_append_left _ (List.mem_append_right _ hW))))

/-- The inner nodes of the four chords of the annulus. -/
abbrev Wmids : List ℕ := ch.W1.mid ++ ch.W2.mid ++ ch.W3.mid ++ ch.W4.mid

theorem Wmid_out {v : ℕ} (hv : v ∈ ch.Wmids) : ¬ su.IsIn v ∧ v ∉ su.ext.rc.Ω_g := by
  simp only [Wmids, List.mem_append] at hv
  rcases hv with ((h | h) | h) | h
  exacts [Wmid_out' _ h, Wmid_out' _ h, Wmid_out' _ h, Wmid_out' _ h]

/-- The inner nodes of `S1 φ` and `S2 φ` are pushed from the strip of `φ`, and are off `Ω_g` and
off the cap. -/
theorem Smid_in {φ : Fin 2} {v : ℕ} (hv : v ∈ (ch.S1 φ).mid ∨ v ∈ (ch.S2 φ).mid) :
    su.IsInR φ v ∧ v ∉ su.ext.rc.Ω_g ∧ v ∉ su.Λ φ := by
  have hXΛ : ∀ k, su.cX φ k ∈ su.Xb φ → su.cX φ k ∈ su.Λ φ := fun k h => by
    simp only [Λ, List.mem_append]; exact Or.inl (Or.inl (Or.inl h))
  have hYΛ : ∀ k, su.cY φ k ∈ su.Yb φ → su.cY φ k ∈ su.Λ φ := fun k h => by
    simp only [Λ, List.mem_append]; exact Or.inl (Or.inr h)
  rcases hv with hv | hv
  · have hΛ := (ch.S1 φ).mid_not_Ω hv
    have hP := ((ch.S1_nds φ v).mp ((ch.S1 φ).mem_nds_of_mid hv)).1
    have h := su.rail_inner hP
      (fun h => hΛ (h ▸ hXΛ _ (su.mem_Xb_of_inX (su.cX_inX φ su.aS_inner))))
      (fun h => hΛ (h ▸ hYΛ _ (su.mem_Yb_of_inY (su.cY_inY φ su.aS_inner))))
    exact ⟨h.1, h.2, hΛ⟩
  · have hΛ := (ch.S2 φ).mid_not_Ω hv
    have hP := ((ch.S2_nds φ v).mp ((ch.S2 φ).mem_nds_of_mid hv)).1
    have hP' : v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails su.bS)).verts := by
      simpa [pathS2, Path.reverse] using hP
    have h := su.rail_inner hP'
      (fun h => hΛ (h ▸ hXΛ _ (su.mem_Xb_of_inX (su.cX_inX φ su.bS_inner))))
      (fun h => hΛ (h ▸ hYΛ _ (su.mem_Yb_of_inY (su.cY_inY φ su.bS_inner))))
    exact ⟨h.1, h.2, hΛ⟩

theorem W_mid_path {W : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc} {Q : Path}
    (hW : ∀ v, v ∈ W.nds ↔ v ∈ Q.verts ∧ su.msA.M'.IsNode v) {v : ℕ} (h : v ∈ W.mid) :
    v ∈ Q.verts :=
  ((hW v).mp (W.mem_nds_of_mid h)).1

theorem Wmids_nodup : ch.Wmids.Nodup := by
  have m1 := fun {v} (h : v ∈ ch.W1.mid) => W_mid_path ch.W1_nds h
  have m2 := fun {v} (h : v ∈ ch.W2.mid) => W_mid_path ch.W2_nds h
  have m3 := fun {v} (h : v ∈ ch.W3.mid) => W_mid_path ch.W3_nds h
  have m4 := fun {v} (h : v ∈ ch.W4.mid) => W_mid_path ch.W4_nds h
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨ch.W1.mid_nodup, ch.W2.mid_nodup, ?_⟩, ch.W3.mid_nodup, ?_⟩, ch.W4.mid_nodup, ?_⟩
  · intro a ha b hb hab
    subst hab
    exact su.pathW12_disj (m1 ha) (m2 hb)
  · intro a ha b hb hab
    subst hab
    rcases List.mem_append.mp ha with ha | ha
    · exact su.pathW13_disj (m1 ha) (m3 hb)
    · exact su.pathW23_disj (m2 ha) (m3 hb)
  · intro a ha b hb hab
    subst hab
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact su.pathW14_disj (m1 ha) (m4 hb)
      · exact su.pathW24_disj (m2 ha) (m4 hb)
    · exact su.pathW34_disj (m3 ha) (m4 hb)

/-- The inner nodes of `S1 φ` and `S2 φ` are disjoint, since the paths `a*` and `b*` are. -/
theorem S_disj {φ : Fin 2} {v : ℕ} (h1 : v ∈ (ch.S1 φ).mid) (h2 : v ∈ (ch.S2 φ).mid) : False := by
  have hP1 := ((ch.S1_nds φ v).mp ((ch.S1 φ).mem_nds_of_mid h1)).1
  have hP2 : v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails su.bS)).verts := by
    simpa [pathS2, Path.reverse] using ((ch.S2_nds φ v).mp ((ch.S2 φ).mem_nds_of_mid h2)).1
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hP1
  obtain ⟨u', hu', he⟩ := List.mem_map.mp hP2
  have heq : u' = u := su.ext.rc.emb.hv_inj ((su.ext.hst_paths _ _).2.2.2.1 u' hu')
    ((su.ext.hst_paths _ _).2.2.2.1 u hu) he
  subst heq
  exact Set.disjoint_left.mp (su.ext.hst_disj φ su.aS su.bS su.aS_ne_bS) hu hu'

/-- The inner nodes of the four chords of the rectangles. -/
abbrev Smids : List ℕ := (ch.S1 0).mid ++ (ch.S2 0).mid ++ ((ch.S1 1).mid ++ (ch.S2 1).mid)

theorem Smids_in {v : ℕ} (hv : v ∈ ch.Smids) :
    ∃ φ, su.IsInR φ v ∧ v ∉ su.ext.rc.Ω_g ∧ v ∉ su.Λ φ := by
  simp only [Smids, List.mem_append] at hv
  rcases hv with (h | h) | (h | h)
  · exact ⟨0, ch.Smid_in (Or.inl h)⟩
  · exact ⟨0, ch.Smid_in (Or.inr h)⟩
  · exact ⟨1, ch.Smid_in (Or.inl h)⟩
  · exact ⟨1, ch.Smid_in (Or.inr h)⟩

theorem Smids_nodup : ch.Smids.Nodup := by
  have hS : ∀ φ, ((ch.S1 φ).mid ++ (ch.S2 φ).mid).Nodup := fun φ =>
    List.nodup_append.mpr ⟨(ch.S1 φ).mid_nodup, (ch.S2 φ).mid_nodup,
      fun a ha b hb hab => ch.S_disj ha (hab ▸ hb)⟩
  refine List.nodup_append.mpr ⟨hS 0, hS 1, fun a ha b hb hab => ?_⟩
  subst hab
  exact su.IsInR_disj (ch.Smid_in (List.mem_append.mp ha)).1
    (ch.Smid_in (List.mem_append.mp hb)).1

/-! ## The twenty lists are disjoint -/

/-- The four sides of the rectangles. -/
abbrev sides : List ℕ := (su.Rs 0 ++ su.Ls 0) ++ (su.Rs 1 ++ su.Ls 1)

theorem sides_in {v : ℕ} (hv : v ∈ sides (su := su)) :
    ∃ φ, su.IsInR φ v ∧ v ∈ su.Λ φ := by
  simp only [sides, List.mem_append] at hv
  rcases hv with (h | h) | (h | h)
  · exact ⟨0, su.side_inR (Or.inl h), su.side_Λ (Or.inl h)⟩
  · exact ⟨0, su.side_inR (Or.inr h), su.side_Λ (Or.inr h)⟩
  · exact ⟨1, su.side_inR (Or.inl h), su.side_Λ (Or.inl h)⟩
  · exact ⟨1, su.side_inR (Or.inr h), su.side_Λ (Or.inr h)⟩

theorem sides_nodup : (sides (su := su)).Nodup := by
  have hRL : ∀ φ, (su.Rs φ ++ su.Ls φ).Nodup := fun φ => by
    refine (su.Λ_nodup φ).sublist ?_
    exact List.Sublist.append ((List.sublist_append_right (su.Xb φ) (su.Rs φ)).trans
      (List.sublist_append_left _ _)) (List.Sublist.refl _)
  refine List.nodup_append.mpr ⟨hRL 0, hRL 1, fun a ha b hb hab => ?_⟩
  subst hab
  exact su.IsInR_disj (su.side_inR (List.mem_append.mp ha))
    (su.side_inR (List.mem_append.mp hb))

/-- The twenty lists that the labels come from. -/
def K : List ℕ :=
  (su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++ su.prep.inG3 ++ su.Yb 1 ++
    su.prep.inG4) ++ sides (su := su) ++ ch.Wmids ++ ch.Smids

theorem K_nodup : ch.K.Nodup := by
  have hΩc : (su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++ su.prep.inG3 ++
      su.Yb 1 ++ su.prep.inG4).Nodup := su.Ωc_eq ▸ su.Ωc_nodup
  have hmemΩ : ∀ v ∈ su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++
      su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4, v ∈ su.ext.rc.Ω_g :=
    fun v hv => su.mem_Ωc.mp (su.Ωc_eq ▸ hv)
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨hΩc, sides_nodup, ?_⟩, ch.Wmids_nodup, ?_⟩, ch.Smids_nodup, ?_⟩
  · intro a ha b hb hab
    subst hab
    obtain ⟨φ, hφ, hΛ⟩ := sides_in hb
    have hRL : a ∈ su.Rs φ ∨ a ∈ su.Ls φ := by
      simp only [sides, List.mem_append] at hb
      rcases hb with (h | h) | (h | h)
      · exact absurd hφ fun h' => su.sides_not_Ω (φ := 0) (Or.inl h) (hmemΩ a ha)
      · exact absurd hφ fun h' => su.sides_not_Ω (φ := 0) (Or.inr h) (hmemΩ a ha)
      · exact absurd hφ fun h' => su.sides_not_Ω (φ := 1) (Or.inl h) (hmemΩ a ha)
      · exact absurd hφ fun h' => su.sides_not_Ω (φ := 1) (Or.inr h) (hmemΩ a ha)
    exact su.sides_not_Ω hRL (hmemΩ a ha)
  · intro a ha b hb hab
    subst hab
    have hWo := ch.Wmid_out hb
    rcases List.mem_append.mp ha with ha | ha
    · exact hWo.2 (hmemΩ a ha)
    · obtain ⟨φ, hφ, -⟩ := sides_in ha
      exact hWo.1 hφ.isIn
  · intro a ha b hb hab
    subst hab
    obtain ⟨φ, hφ, hΩ, hΛ⟩ := ch.Smids_in hb
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact hΩ (hmemΩ a ha)
      · obtain ⟨ψ, hψ, hΛψ⟩ := sides_in ha
        by_cases he : φ = ψ
        · subst he; exact hΛ hΛψ
        · exact su.IsInR_ne he hφ hψ
    · exact (ch.Wmid_out ha).1 hφ.isIn

/-! ## Counting the labels -/

theorem bank_X0 (x : ℕ) :
    [su.x1' 0].count x + (letterSlice (su.Xb 0) 1 su.b3p).count x +
      [(su.Xb 0).getD su.b3p 0].count x +
      (letterSlice (su.Xb 0) (su.b3p + 1) (su.pwA 0 + 1)).count x +
      (letterSlice (su.Xb 0) (su.b3p + 1) (su.pcA 0 + 1)).count x +
      (letterSlice (su.Xb 0) (su.pwB 0) su.b0p).count x +
      (letterSlice (su.Xb 0) (su.pcB 0) su.b0p).count x +
      [(su.Xb 0).getD su.b0p 0].count x +
      (letterSlice (su.Xb 0) (su.b0p + 1) ((su.Xb 0).length - 1)).count x +
      [su.xR' 0].count x ≤ (su.Xb 0).count x := by
  have hp := su.ends_pos 0
  have ho := su.ends_order 0
  have hX := letterBank_count (l := su.Xb 0) (e₁ := su.b3p) (m₁ := max (su.pwA 0) (su.pcA 0))
    (m₂ := min (su.pwB 0) (su.pcB 0)) (e₂ := su.b0p) (by simp only [b3p]; wr_omega)
    (by simp only [b3p]; wr_omega) (by wr_omega) (by simp only [b0p]; wr_omega)
    (by simp only [b0p]; wr_omega) x
  rw [Xb_first, Xb_last, letterSlice_single (by simp only [b3p]; wr_omega),
    letterSlice_single (by simp only [b0p]; wr_omega)] at hX
  have hmin : (letterSlice (su.Xb 0) (su.b3p + 1) (su.pwA 0 + 1)).count x +
      (letterSlice (su.Xb 0) (su.b3p + 1) (su.pcA 0 + 1)).count x =
      (letterSlice (su.Xb 0) (su.b3p + 1) (max (su.pwA 0) (su.pcA 0) + 1)).count x :=
    letterSlice_count_min _ _ _ _
  have hmax : (letterSlice (su.Xb 0) (su.pwB 0) su.b0p).count x +
      (letterSlice (su.Xb 0) (su.pcB 0) su.b0p).count x =
      (letterSlice (su.Xb 0) (min (su.pwB 0) (su.pcB 0)) su.b0p).count x :=
    letterSlice_count_max _ _ _ _
  wr_omega

theorem bank_X1 (x : ℕ) :
    [su.x1' 1].count x + (letterSlice (su.Xb 1) 1 su.b1p).count x +
      [(su.Xb 1).getD su.b1p 0].count x +
      (letterSlice (su.Xb 1) (su.b1p + 1) (su.pwA 1 + 1)).count x +
      (letterSlice (su.Xb 1) (su.b1p + 1) (su.pcA 1 + 1)).count x +
      (letterSlice (su.Xb 1) (su.pwB 1) su.b6p).count x +
      (letterSlice (su.Xb 1) (su.pcB 1) su.b6p).count x +
      [(su.Xb 1).getD su.b6p 0].count x +
      (letterSlice (su.Xb 1) (su.b6p + 1) ((su.Xb 1).length - 1)).count x +
      [su.xR' 1].count x ≤ (su.Xb 1).count x := by
  have hp := su.ends_pos 1
  have ho := su.ends_order 1
  have hX := letterBank_count (l := su.Xb 1) (e₁ := su.b1p) (m₁ := max (su.pwA 1) (su.pcA 1))
    (m₂ := min (su.pwB 1) (su.pcB 1)) (e₂ := su.b6p) (by simp only [b1p]; wr_omega)
    (by simp only [b1p]; wr_omega) (by wr_omega) (by simp only [b6p]; wr_omega)
    (by simp only [b6p]; wr_omega) x
  rw [Xb_first, Xb_last, letterSlice_single (by simp only [b1p]; wr_omega),
    letterSlice_single (by simp only [b6p]; wr_omega)] at hX
  have hmin : (letterSlice (su.Xb 1) (su.b1p + 1) (su.pwA 1 + 1)).count x +
      (letterSlice (su.Xb 1) (su.b1p + 1) (su.pcA 1 + 1)).count x =
      (letterSlice (su.Xb 1) (su.b1p + 1) (max (su.pwA 1) (su.pcA 1) + 1)).count x :=
    letterSlice_count_min _ _ _ _
  have hmax : (letterSlice (su.Xb 1) (su.pwB 1) su.b6p).count x +
      (letterSlice (su.Xb 1) (su.pcB 1) su.b6p).count x =
      (letterSlice (su.Xb 1) (min (su.pwB 1) (su.pcB 1)) su.b6p).count x :=
    letterSlice_count_max _ _ _ _
  wr_omega

theorem bank_Y0 (x : ℕ) :
    [su.yR' 0].count x + (letterSlice (su.Yb 0) 1 su.b7p).count x +
      [(su.Yb 0).getD su.b7p 0].count x +
      (letterSlice (su.Yb 0) (su.b7p + 1) (su.qwB 0 + 1)).count x +
      (letterSlice (su.Yb 0) (su.b7p + 1) (su.qcB 0 + 1)).count x +
      (letterSlice (su.Yb 0) (su.qwA 0) su.b4p).count x +
      (letterSlice (su.Yb 0) (su.qcA 0) su.b4p).count x +
      [(su.Yb 0).getD su.b4p 0].count x +
      (letterSlice (su.Yb 0) (su.b4p + 1) ((su.Yb 0).length - 1)).count x +
      [su.y1' 0].count x ≤ (su.Yb 0).count x := by
  have hp := su.ends_pos 0
  have ho := su.ends_order 0
  have hY := letterBank_count (l := su.Yb 0) (e₁ := su.b7p) (m₁ := max (su.qwB 0) (su.qcB 0))
    (m₂ := min (su.qwA 0) (su.qcA 0)) (e₂ := su.b4p) (by simp only [b7p]; wr_omega)
    (by simp only [b7p]; wr_omega) (by wr_omega) (by simp only [b4p]; wr_omega)
    (by simp only [b4p]; wr_omega) x
  rw [Yb_first, Yb_last, letterSlice_single (by simp only [b7p]; wr_omega),
    letterSlice_single (by simp only [b4p]; wr_omega)] at hY
  have hmin : (letterSlice (su.Yb 0) (su.b7p + 1) (su.qwB 0 + 1)).count x +
      (letterSlice (su.Yb 0) (su.b7p + 1) (su.qcB 0 + 1)).count x =
      (letterSlice (su.Yb 0) (su.b7p + 1) (max (su.qwB 0) (su.qcB 0) + 1)).count x :=
    letterSlice_count_min _ _ _ _
  have hmax : (letterSlice (su.Yb 0) (su.qwA 0) su.b4p).count x +
      (letterSlice (su.Yb 0) (su.qcA 0) su.b4p).count x =
      (letterSlice (su.Yb 0) (min (su.qwA 0) (su.qcA 0)) su.b4p).count x :=
    letterSlice_count_max _ _ _ _
  wr_omega

theorem bank_Y1 (x : ℕ) :
    [su.yR' 1].count x + (letterSlice (su.Yb 1) 1 su.b5p).count x +
      [(su.Yb 1).getD su.b5p 0].count x +
      (letterSlice (su.Yb 1) (su.b5p + 1) (su.qwB 1 + 1)).count x +
      (letterSlice (su.Yb 1) (su.b5p + 1) (su.qcB 1 + 1)).count x +
      (letterSlice (su.Yb 1) (su.qwA 1) su.b2p).count x +
      (letterSlice (su.Yb 1) (su.qcA 1) su.b2p).count x +
      [(su.Yb 1).getD su.b2p 0].count x +
      (letterSlice (su.Yb 1) (su.b2p + 1) ((su.Yb 1).length - 1)).count x +
      [su.y1' 1].count x ≤ (su.Yb 1).count x := by
  have hp := su.ends_pos 1
  have ho := su.ends_order 1
  have hY := letterBank_count (l := su.Yb 1) (e₁ := su.b5p) (m₁ := max (su.qwB 1) (su.qcB 1))
    (m₂ := min (su.qwA 1) (su.qcA 1)) (e₂ := su.b2p) (by simp only [b5p]; wr_omega)
    (by simp only [b5p]; wr_omega) (by wr_omega) (by simp only [b2p]; wr_omega)
    (by simp only [b2p]; wr_omega) x
  rw [Yb_first, Yb_last, letterSlice_single (by simp only [b5p]; wr_omega),
    letterSlice_single (by simp only [b2p]; wr_omega)] at hY
  have hmin : (letterSlice (su.Yb 1) (su.b5p + 1) (su.qwB 1 + 1)).count x +
      (letterSlice (su.Yb 1) (su.b5p + 1) (su.qcB 1 + 1)).count x =
      (letterSlice (su.Yb 1) (su.b5p + 1) (max (su.qwB 1) (su.qcB 1) + 1)).count x :=
    letterSlice_count_min _ _ _ _
  have hmax : (letterSlice (su.Yb 1) (su.qwA 1) su.b2p).count x +
      (letterSlice (su.Yb 1) (su.qcA 1) su.b2p).count x =
      (letterSlice (su.Yb 1) (min (su.qwA 1) (su.qcA 1)) su.b2p).count x :=
    letterSlice_count_max _ _ _ _
  wr_omega

/-- The list of all labels, written out. -/
theorem labels_all : ch.labels.all =
    [su.xR' 0, su.x1' 1, su.y1' 1, su.x1' 0, su.y1' 0, su.yR' 1, su.xR' 1, su.yR' 0] ++
      [(su.Xb 0).getD su.b0p 0, (su.Xb 1).getD su.b1p 0, (su.Yb 1).getD su.b2p 0,
        (su.Xb 0).getD su.b3p 0, (su.Yb 0).getD su.b4p 0, (su.Yb 1).getD su.b5p 0,
        (su.Xb 1).getD su.b6p 0, (su.Yb 0).getD su.b7p 0] ++
      (ch.labels.inI 0 ++ (ch.labels.inI 1 ++ (ch.labels.inI 2 ++ (ch.labels.inI 3 ++
        (ch.labels.inI 4 ++ (ch.labels.inI 5 ++ (ch.labels.inI 6 ++ ch.labels.inI 7))))))) ++
      (ch.labels.inO 0 ++ (ch.labels.inO 1 ++ (ch.labels.inO 2 ++ (ch.labels.inO 3 ++
        (ch.labels.inO 4 ++ (ch.labels.inO 5 ++ (ch.labels.inO 6 ++ ch.labels.inO 7))))))) ++
      (ch.labels.inR 0 ++ (ch.labels.inR 1 ++ (ch.labels.inR 2 ++ (ch.labels.inR 3 ++
        (ch.labels.inR 4 ++ (ch.labels.inR 5 ++ (ch.labels.inR 6 ++ ch.labels.inR 7))))))) := by
  have h8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [LetterRingLabels.all, h8, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

/-- **The labels of the cycle skeleton of a handle are distinct.** -/
theorem labels_nodup : ch.labels.all.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro x
  have hK := List.nodup_iff_count_le_one.mp ch.K_nodup x
  simp only [K, sides, Wmids, Smids, List.count_append] at hK
  have h0 := bank_X0 (su := su) x
  have h1 := bank_X1 (su := su) x
  have h2 := bank_Y0 (su := su) x
  have h3 := bank_Y1 (su := su) x
  rw [labels_all]
  simp only [labels, letterFin8, outerF, outerB, List.count_append, List.count_reverse]
  have e : ∀ a b c d e f g h : ℕ, [a, b, c, d, e, f, g, h].count x =
      [a].count x + [b].count x + [c].count x + [d].count x + [e].count x + [f].count x +
        [g].count x + [h].count x := by
    intro a b c d e f g h
    simp only [List.count_cons, List.count_nil]
    wr_omega
  rw [e, e]
  wr_omega

end Chords

end LetterHandleSetup

end

end MinorDecomp
