module

public import MinorDecomp.Nest.Lemma107LetterCrossLabels
import MinorDecomp.Wram.FastArithHook

/-!
# The labels of the cycle skeleton of a crosscap band are distinct

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) pastes the four pieces of a
crosscap band into the prism over a square. The prism needs distinct labels (`Chords.labels_nodup`).

The labels come from ten lists: the two boundaries, the two gaps, the two sides of the rectangle and
the inner nodes of the four chords. These lists are disjoint (`Chords.K_nodup`):

- the boundaries and gaps are the hole `Ω_g`, and the sides of the rectangle miss it;
- the inner nodes of `W1` and `W2` lie outside `C_g` and off `Ω_g`, while the sides and the inner
  nodes of `S1` and `S2` are pushed from inside `C_g`. The graphs outside and inside `C_g` share
  only `Ω_g` (`inner_outer_partition`);
- the paths of `W1` and `W2` are disjoint (`pathW_disj`), and so are the paths of `S1` and `S2`.

Each boundary is cut into runs, and the labels use each run at most once (`letterBank_count`). So no
label is used twice.
-/

namespace MinorDecomp

@[expose] public section

/-- The first vertex of a path is one of its vertices. -/
theorem letterPath_first_mem {P : Path} (h : P.verts ≠ []) : P.first ∈ P.verts := by
  rw [letterPath_first_eq (List.length_pos_of_ne_nil h)]; exact List.getElem_mem _

/-- The last vertex of a path is one of its vertices. -/
theorem letterPath_last_mem {P : Path} (h : P.verts ≠ []) : P.last ∈ P.verts := by
  rw [letterPath_last_eq (List.length_pos_of_ne_nil h)]; exact List.getElem_mem _

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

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

/-- The two sides of the rectangle are pushed from inside `C_g`. -/
theorem side_in {v : ℕ} (hv : v ∈ su.Rs ∨ v ∈ su.Ls) : su.IsIn v := by
  rcases hv with hv | hv
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hP := su.ext.hst_paths ⟨8 * n - 2, by wr_omega⟩
    exact ⟨u, hP.2.2.2.1 u ((Path.mem_inner_iff hP.2.1 hP.1 u).mp
      (su.prep.rect.hR_sub u hu)).1, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hP := su.ext.hst_paths ⟨1, by wr_omega⟩
    exact ⟨u, hP.2.2.2.1 u ((Path.mem_inner_iff hP.2.1 hP.1 u).mp
      (su.prep.rect.hL_sub u hu)).1, rfl⟩

/-- A vertex of an inner path other than its two ends is pushed from inside `C_g` and is not on
`Ω_g`, since the inner vertices of a path are not society vertices. -/
theorem rail_inner {k : Fin (8 * n)} {v : ℕ}
    (hv : v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts) (hf : v ≠ su.cX k)
    (hl : v ≠ su.cY k) : su.IsIn v ∧ v ∉ su.ext.rc.Ω_g := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  have hP := su.ext.hst_paths k
  have hu_lt : u < su.ext.rc.S_g.graph.n := hP.2.2.2.1 u hu
  refine ⟨⟨u, hu_lt, rfl⟩, fun hΩ => ?_⟩
  have hin : u ∈ (su.ext.st.rails k).inner := by
    refine (Path.mem_inner_iff hP.2.1 hP.1 u).mpr ⟨hu, fun h => hf ?_, fun h => hl ?_⟩
    · rw [cX_rail, h]
    · rw [cY_rail, h]
  exact su.ext.hst_proper k u hin (su.site_of_Ω hu_lt hΩ)

/-! ## The two annulus paths are disjoint -/

/-- On the `X` radial path of a path, from the cycle of the extra level to the first contact, only
the first vertex is on that cycle (`X_off`). -/
theorem rad_ring_X (k : Fin (8 * n)) {v : ℕ}
    (hv : v ∈ ((su.radX k).subpath (su.cyc.ax (letterEx n) k) (su.fX k)).verts)
    (hC : v ∈ (C (su.ring (letterEx n))).verts) :
    v = (su.radX k).verts[su.cyc.ax (letterEx n) k]'(by
      have := su.ax_lt_fX (letterEx n) k; have := su.fX_lt k; wr_omega) := by
  have h1 := su.ax_lt_fX (letterEx n) k
  obtain ⟨t, ht1, ht2, ht, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt h1) (su.fX_lt k) v).mp hv
  rcases Nat.lt_or_ge (su.cyc.ax (letterEx n) k) t with h | h
  · exact absurd hC (su.X_off (letterEx n) k ht h (le_trans ht2 (su.fX_le k)))
  · have : t = su.cyc.ax (letterEx n) k := by wr_omega
    subst this
    rfl

/-- On the `Y` radial path of a path, from the cycle of the extra level to the first contact, only
the first vertex is on that cycle (`Y_off`). -/
theorem rad_ring_Y (k : Fin (8 * n)) {v : ℕ}
    (hv : v ∈ ((su.radY k).subpath (su.cyc.ay (letterEx n) k) (su.fY k)).verts)
    (hC : v ∈ (C (su.ring (letterEx n))).verts) :
    v = (su.radY k).verts[su.cyc.ay (letterEx n) k]'(by
      have := su.ay_lt_fY (letterEx n) k; have := su.fY_lt k; wr_omega) := by
  have h1 := su.ay_lt_fY (letterEx n) k
  obtain ⟨t, ht1, ht2, ht, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt h1) (su.fY_lt k) v).mp hv
  rcases Nat.lt_or_ge (su.cyc.ay (letterEx n) k) t with h | h
  · exact absurd hC (su.Y_off (letterEx n) k ht h (le_trans ht2 (su.fY_le k)))
  · have : t = su.cyc.ay (letterEx n) k := by wr_omega
    subst this
    rfl

theorem subX_mem {k : Fin (8 * n)} {v : ℕ}
    (hv : v ∈ ((su.radX k).subpath (su.cyc.ax (letterEx n) k) (su.fX k)).verts) :
    v ∈ (su.radX k).verts := by
  obtain ⟨t, -, -, ht, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (su.ax_lt_fX _ k))
    (su.fX_lt k) v).mp hv
  exact List.getElem_mem _

theorem subY_mem {k : Fin (8 * n)} {v : ℕ}
    (hv : v ∈ ((su.radY k).subpath (su.cyc.ay (letterEx n) k) (su.fY k)).verts) :
    v ∈ (su.radY k).verts := by
  obtain ⟨t, -, -, ht, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (su.ay_lt_fY _ k))
    (su.fY_lt k) v).mp hv
  exact List.getElem_mem _

theorem sel_ne : su.ext.sel su.aS ≠ su.ext.sel su.bS :=
  fun h => absurd (su.ext.hsel_mono.injective h) (ne_of_lt su.aS_lt_bS)

/-- **The paths of `W1` and `W2` are disjoint.** Their radial paths are distinct, their arcs are
disjoint, and a radial part meets the cycle only at its first vertex, which is an end of the other
arc. -/
theorem pathW_disj {v : ℕ} (h1 : v ∈ su.pathW1.verts) (h2 : v ∈ su.pathW2.verts) : False := by
  have hG := su.cyc.harcG (letterEx n)
  have hW := su.cyc.harcW (letterEx n)
  simp only at hG hW
  obtain ⟨hGp, -, hGf, hGl, hGC, -⟩ := hG
  obtain ⟨hWp, -, hWf, hWl, hWC, -⟩ := hW
  have hGW := su.cyc.harc_disj (letterEx n)
  have hGfirst : (su.cyc.arcG (letterEx n)).first ∈ (su.cyc.arcG (letterEx n)).verts :=
    letterPath_first_mem hGp.1
  have hGlast : (su.cyc.arcG (letterEx n)).last ∈ (su.cyc.arcG (letterEx n)).verts :=
    letterPath_last_mem hGp.1
  have hWfirst : (su.cyc.arcW (letterEx n)).first ∈ (su.cyc.arcW (letterEx n)).verts :=
    letterPath_first_mem hWp.1
  have hWlast : (su.cyc.arcW (letterEx n)).last ∈ (su.cyc.arcW (letterEx n)).verts :=
    letterPath_last_mem hWp.1
  have hXY := su.disj_XY
  have hXX := su.disj_XX su.sel_ne
  have hYY := su.disj_YY su.sel_ne
  rcases (su.pathW1_props.2.2.2.2.1 v).mp h1 with hA | hA | hA <;>
    rcases (su.pathW2_props.2.2.2.2.1 v).mp h2 with hB | hB | hB
  · exact Set.disjoint_left.mp (hXY _ _) (su.subX_mem hB) (su.subY_mem hA)
  · have := su.rad_ring_Y su.aS hA (hWC v hB)
    exact Set.disjoint_left.mp hGW (this ▸ hGl ▸ hGlast) hB
  · exact Set.disjoint_left.mp hYY (su.subY_mem hA) (su.subY_mem hB)
  · have := su.rad_ring_X su.aS hB (hGC v hA)
    exact Set.disjoint_left.mp hGW hA (this ▸ hWl ▸ hWlast)
  · exact Set.disjoint_left.mp hGW hA hB
  · have := su.rad_ring_Y su.bS hB (hGC v hA)
    exact Set.disjoint_left.mp hGW hA (this ▸ hWf ▸ hWfirst)
  · exact Set.disjoint_left.mp hXX (su.subX_mem hB) (su.subX_mem hA)
  · have := su.rad_ring_X su.bS hA (hWC v hB)
    exact Set.disjoint_left.mp hGW (this ▸ hGf ▸ hGfirst) hB
  · exact Set.disjoint_left.mp (hXY _ _) (su.subX_mem hA) (su.subY_mem hB)

namespace Chords

variable {su} (ch : su.Chords)

/-! ## The inner nodes of the chords -/

/-- The inner nodes of `W1` and `W2` lie outside `C_g`, off `Ω_g`, so they are not pushed from
inside. -/
theorem Wmid_out {v : ℕ} (hv : v ∈ ch.W1.mid ∨ v ∈ ch.W2.mid) :
    ¬ su.IsIn v ∧ v ∉ su.ext.rc.Ω_g := by
  have hA := letterAnnulus_props su.ext.rc su.msA
  have key : ∀ (W : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc), v ∈ W.mid →
      (v ∈ W.nds → su.msA.M'.IsNode v) → ¬ su.IsIn v ∧ v ∉ su.ext.rc.Ω_g := by
    intro W hW hnode
    have hΩ : v ∉ su.ext.rc.Ω_g := fun h => W.mid_not_Ω hW (su.mem_Ωc.mpr h)
    refine ⟨fun hin => hΩ (su.inOut hin.inner ?_), hΩ⟩
    exact su.ext.rc.hM_out_nodes v ((hA.2.2.2.1 v).mp (hnode (W.mem_nds_of_mid hW)))
  rcases hv with hv | hv
  · exact key ch.W1 hv fun h => ((ch.W1_nds v).mp h).2
  · exact key ch.W2 hv fun h => ((ch.W2_nds v).mp h).2

/-- The inner nodes of `S1` and `S2` are pushed from inside `C_g` and are off `Ω_g`. -/
theorem Smid_in {v : ℕ} (hv : v ∈ ch.S1.mid ∨ v ∈ ch.S2.mid) :
    su.IsIn v ∧ v ∉ su.ext.rc.Ω_g ∧ v ∉ su.Λ := by
  have hXΛ : ∀ k, su.cX k ∈ su.Xb → su.cX k ∈ su.Λ := fun k h => by
    simp only [Λ, List.mem_append]; exact Or.inl (Or.inl (Or.inl h))
  have hYΛ : ∀ k, su.cY k ∈ su.Yb → su.cY k ∈ su.Λ := fun k h => by
    simp only [Λ, List.mem_append, List.mem_reverse]; exact Or.inl (Or.inr h)
  rcases hv with hv | hv
  · have hΛ := ch.S1.mid_not_Ω hv
    have hP := ((ch.S1_nds v).mp (ch.S1.mem_nds_of_mid hv)).1
    have h := su.rail_inner hP
      (fun h => hΛ (h ▸ hXΛ _ (su.mem_Xb_of_inX (su.cX_inX su.aS_inner))))
      (fun h => hΛ (h ▸ hYΛ _ (su.mem_Yb_of_inY (su.cY_inY su.aS_inner))))
    exact ⟨h.1, h.2, hΛ⟩
  · have hΛ := ch.S2.mid_not_Ω hv
    have hP := ((ch.S2_nds v).mp (ch.S2.mem_nds_of_mid hv)).1
    have hP' : v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails su.bS)).verts := by
      simpa [pathS2, Path.reverse] using hP
    have h := su.rail_inner hP'
      (fun h => hΛ (h ▸ hXΛ _ (su.mem_Xb_of_inX (su.cX_inX su.bS_inner))))
      (fun h => hΛ (h ▸ hYΛ _ (su.mem_Yb_of_inY (su.cY_inY su.bS_inner))))
    exact ⟨h.1, h.2, hΛ⟩

/-- The inner nodes of `W1` and `W2` are disjoint. -/
theorem W_disj {v : ℕ} (h1 : v ∈ ch.W1.mid) (h2 : v ∈ ch.W2.mid) : False :=
  su.pathW_disj ((ch.W1_nds v).mp (ch.W1.mem_nds_of_mid h1)).1
    ((ch.W2_nds v).mp (ch.W2.mem_nds_of_mid h2)).1

/-- The inner nodes of `S1` and `S2` are disjoint, since the paths `a*` and `b*` are. -/
theorem S_disj {v : ℕ} (h1 : v ∈ ch.S1.mid) (h2 : v ∈ ch.S2.mid) : False := by
  have hP1 := ((ch.S1_nds v).mp (ch.S1.mem_nds_of_mid h1)).1
  have hP2 : v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails su.bS)).verts := by
    simpa [pathS2, Path.reverse] using ((ch.S2_nds v).mp (ch.S2.mem_nds_of_mid h2)).1
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hP1
  obtain ⟨u', hu', he⟩ := List.mem_map.mp hP2
  have heq : u' = u := su.ext.rc.emb.hv_inj ((su.ext.hst_paths _).2.2.2.1 u' hu')
    ((su.ext.hst_paths _).2.2.2.1 u hu) he
  subst heq
  exact Set.disjoint_left.mp (su.ext.hst_disj su.aS su.bS (ne_of_lt su.aS_lt_bS)) hu hu'

/-! ## The ten lists are disjoint -/

/-- The ten lists that the labels come from. -/
def K : List ℕ :=
  (su.Xb ++ su.prep.inG1 ++ su.Yb ++ su.prep.inG2) ++ (su.Rs ++ su.Ls) ++
    (ch.W1.mid ++ ch.W2.mid) ++ (ch.S1.mid ++ ch.S2.mid)

theorem K_nodup : ch.K.Nodup := by
  have hΩc : (su.Xb ++ su.prep.inG1 ++ su.Yb ++ su.prep.inG2).Nodup := su.Ωc_eq ▸ su.Ωc_nodup
  have hmemΩ : ∀ v ∈ su.Xb ++ su.prep.inG1 ++ su.Yb ++ su.prep.inG2, v ∈ su.ext.rc.Ω_g :=
    fun v hv => su.mem_Ωc.mp (su.Ωc_eq ▸ hv)
  have hRL : (su.Rs ++ su.Ls).Nodup := by
    refine su.Λ_nodup.sublist ?_
    exact List.Sublist.append ((List.sublist_append_right su.Xb su.Rs).trans
      (List.sublist_append_left _ _)) (List.Sublist.refl _)
  have hRLΛ : ∀ v ∈ su.Rs ++ su.Ls, v ∈ su.Λ := fun v hv => by
    simp only [List.mem_append] at hv
    simp only [Λ, List.mem_append]
    rcases hv with h | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
  have hW : (ch.W1.mid ++ ch.W2.mid).Nodup :=
    List.nodup_append.mpr ⟨ch.W1.mid_nodup, ch.W2.mid_nodup,
      fun a ha b hb hab => ch.W_disj ha (hab ▸ hb)⟩
  have hS : (ch.S1.mid ++ ch.S2.mid).Nodup :=
    List.nodup_append.mpr ⟨ch.S1.mid_nodup, ch.S2.mid_nodup,
      fun a ha b hb hab => ch.S_disj ha (hab ▸ hb)⟩
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hΩc, hRL, ?_⟩,
    hW, ?_⟩, hS, ?_⟩
  · intro a ha b hb hab
    subst hab
    exact su.sides_not_Ω (List.mem_append.mp hb) (hmemΩ a ha)
  · intro a ha b hb hab
    subst hab
    have hWo := ch.Wmid_out (List.mem_append.mp hb)
    rcases List.mem_append.mp ha with ha | ha
    · exact hWo.2 (hmemΩ a ha)
    · exact hWo.1 (su.side_in (List.mem_append.mp ha))
  · intro a ha b hb hab
    subst hab
    have hSi := ch.Smid_in (List.mem_append.mp hb)
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact hSi.2.1 (hmemΩ a ha)
      · exact hSi.2.2 (hRLΛ a ha)
    · exact (ch.Wmid_out (List.mem_append.mp ha)).1 hSi.1

/-! ## Counting the labels -/

/-- **Each label is used at most once**, counted piece by piece. -/
theorem count_bound (x : ℕ) :
    [su.xR'].count x + [su.y1'].count x + [su.x1'].count x + [su.yR'].count x +
      [su.Xb.getD ch.b0p 0].count x + [su.Yb.getD ch.b1p 0].count x +
      [su.Xb.getD ch.b2p 0].count x + [su.Yb.getD ch.b3p 0].count x +
      su.prep.inG1.count x + su.Ls.count x + su.prep.inG2.count x + su.Rs.count x +
      ch.inO0.count x + ch.inO1.count x + ch.inO2.count x + ch.inO3.count x +
      (letterSlice su.Xb (ch.b0p + 1) (su.Xb.length - 1)).count x +
      (letterSlice su.Yb 1 ch.b1p).count x + (letterSlice su.Xb 1 ch.b2p).count x +
      (letterSlice su.Yb (ch.b3p + 1) (su.Yb.length - 1)).count x ≤ 1 := by
  have hp := su.ends_pos
  have ho := su.ends_order
  have hK := List.nodup_iff_count_le_one.mp ch.K_nodup x
  simp only [K, List.count_append] at hK
  have hX := letterBank_count (l := su.Xb) (e₁ := ch.b2p) (m₁ := max su.pwA su.pcA)
    (m₂ := min su.pwB su.pcB) (e₂ := ch.b0p) (by simp only [b2p]; wr_omega)
    (by simp only [b2p]; wr_omega) (by wr_omega) (by simp only [b0p]; wr_omega)
    (by simp only [b0p]; wr_omega) x
  rw [Xb_first, Xb_last, letterSlice_single (by simp only [b2p]; wr_omega),
    letterSlice_single (by simp only [b0p]; wr_omega)] at hX
  have hY := letterBank_count (l := su.Yb) (e₁ := ch.b1p) (m₁ := max su.qwA su.qcA)
    (m₂ := min su.qwB su.qcB) (e₂ := ch.b3p) (by simp only [b1p]; wr_omega)
    (by simp only [b1p]; wr_omega) (by wr_omega) (by simp only [b3p]; wr_omega)
    (by simp only [b3p]; wr_omega) x
  rw [Yb_first, Yb_last, letterSlice_single (by simp only [b1p]; wr_omega),
    letterSlice_single (by simp only [b3p]; wr_omega)] at hY
  have hXmin : (letterSlice su.Xb (ch.b2p + 1) (su.pwA + 1)).count x +
      (letterSlice su.Xb (ch.b2p + 1) (su.pcA + 1)).count x =
      (letterSlice su.Xb (ch.b2p + 1) (max su.pwA su.pcA + 1)).count x :=
    letterSlice_count_min _ _ _ _
  have hXmax : (letterSlice su.Xb su.pwB ch.b0p).count x +
      (letterSlice su.Xb su.pcB ch.b0p).count x =
      (letterSlice su.Xb (min su.pwB su.pcB) ch.b0p).count x :=
    letterSlice_count_max _ _ _ _
  have hYmin : (letterSlice su.Yb (ch.b1p + 1) (su.qwA + 1)).count x +
      (letterSlice su.Yb (ch.b1p + 1) (su.qcA + 1)).count x =
      (letterSlice su.Yb (ch.b1p + 1) (max su.qwA su.qcA + 1)).count x :=
    letterSlice_count_min _ _ _ _
  have hYmax : (letterSlice su.Yb su.qwB ch.b3p).count x +
      (letterSlice su.Yb su.qcB ch.b3p).count x =
      (letterSlice su.Yb (min su.qwB su.qcB) ch.b3p).count x :=
    letterSlice_count_max _ _ _ _
  simp only [inO0, inO1, inO2, inO3, List.count_append, List.count_reverse]
  wr_omega

/-- The list of all labels, written out. -/
theorem labels_all : ch.labels.all =
    [su.xR', su.y1', su.x1', su.yR'] ++
      [su.Xb.getD ch.b0p 0, su.Yb.getD ch.b1p 0, su.Xb.getD ch.b2p 0, su.Yb.getD ch.b3p 0] ++
      (su.prep.inG1 ++ (su.Ls ++ (su.prep.inG2.reverse ++ su.Rs.reverse))) ++
      (ch.inO0 ++ (ch.inO1 ++ (ch.inO2 ++ ch.inO3))) ++
      ((letterSlice su.Xb (ch.b0p + 1) (su.Xb.length - 1)).reverse ++
        (letterSlice su.Yb 1 ch.b1p ++ (letterSlice su.Xb 1 ch.b2p ++
          (letterSlice su.Yb (ch.b3p + 1) (su.Yb.length - 1)).reverse))) := by
  have h4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  simp only [LetterRingLabels.all, h4, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

/-- **The labels of the cycle skeleton of a crosscap are distinct.** -/
theorem labels_nodup : ch.labels.all.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro x
  have h := ch.count_bound x
  rw [labels_all]
  simp only [List.count_append, List.count_reverse] at h ⊢
  have e : ∀ a b c d : ℕ, [a, b, c, d].count x =
      [a].count x + [b].count x + [c].count x + [d].count x := by
    intro a b c d
    simp only [List.count_cons, List.count_nil]
    wr_omega
  rw [e, e]
  wr_omega

end Chords

end LetterCrossSetup

end

end MinorDecomp
