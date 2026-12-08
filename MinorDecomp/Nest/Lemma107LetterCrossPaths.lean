module

public import MinorDecomp.Nest.Lemma107LetterCrossBanks
public import MinorDecomp.Nest.Lemma107LetterTrace
import MinorDecomp.Wram.FastArithHook

/-!
# The paths of the four chords of a crosscap band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle `D_{3n+2}` into four pieces. The cycle uses the paths `a* = 3n + 4` and
`b* = 5n - 5`. Each piece is cut off by a path of the graph:

- `W1`, in the annulus: down `radY a*` from its first contact with `Ω_g` to the cycle of the extra
  level, back along the first arc of that cycle, and up `radX b*` to its first contact;
- `S1`, in the rectangle: the path `a*`, from its `X` restriction point to its `Y` restriction
  point;
- `W2`, in the annulus: down `radX a*`, along the second arc of the cycle, and up `radY b*`;
- `S2`, in the rectangle: the path `b*`, from its `Y` restriction point back to its `X` restriction
  point.

Here we define these paths and prove what `letterChord_of_path` asks of them. The two annulus
paths come from `letterAnnPath`. Their radial paths miss the cycle after their contact with it,
since the middle of a path meets the cycle only at its ends (`X_off`, `Y_off`).
-/

namespace MinorDecomp

@[expose] public section

/-- A path in a smaller set of vertices and edges is a path in a larger one. -/
theorem letterIsPathIn_mono {G : Graph} {V V' E E' : Set ℕ} {P : Path} (h : P.IsPathIn G V E)
    (hV : V ⊆ V') (hE : E ⊆ E') : P.IsPathIn G V' E' :=
  ⟨h.1, h.2.1, h.2.2.1, fun v hv => hV (h.2.2.2.1 v hv), fun i =>
    let ⟨hm, he, hj⟩ := h.2.2.2.2 i; ⟨hm, hE he, hj⟩⟩

/-- A path of a society pushed into a graph is a path of the graph. -/
theorem letterPush_isPathIn {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) {P : Path}
    (hP : P.IsPathIn S_c.graph {v | v < S_c.graph.n} {e | e < S_c.graph.m}) :
    (emb.pushPath P).IsPathIn G {v | v < G.n} {e | e < G.m} :=
  letterIsPathIn_mono (emb.pushPath_isPathIn hP)
    (fun v hv => by obtain ⟨u, hu, rfl⟩ := (emb.hv_img v).mp hv; exact emb.hv_lt u hu)
    (fun e he => by obtain ⟨i, hi, rfl⟩ := (emb.he_img e).mp he; exact emb.he_lt i hi)

/-- The first vertex of a pushed path is the pushed first vertex. -/
theorem letterPush_first {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) {P : Path} (hP : P.verts ≠ []) :
    (emb.pushPath P).first = emb.vEmb P.first := by
  cases hv : P.verts with
  | nil => exact (hP hv).elim
  | cons x xs => simp [SocietyEmbed.pushPath, Path.first, hv]

/-- The last vertex of a pushed path is the pushed last vertex. -/
theorem letterPush_last {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) {P : Path} (hP : P.verts ≠ []) :
    (emb.pushPath P).last = emb.vEmb P.last := by
  have hpos := List.length_pos_of_ne_nil hP
  rw [letterPath_last_eq (by simp [SocietyEmbed.pushPath]; exact hpos), letterPath_last_eq hpos]
  simp [SocietyEmbed.pushPath]

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-- The cycle of level `i`. -/
def ring (_ : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (i : Fin (3 * n + 3)) : Fin s :=
  ⟨c + Wall.lemma106L p + 1 + 1 + i.1, by
    have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩

/-- The first path `a* = 3n + 4` of the extra level. -/
def aS (_ : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2) :
    Fin (8 * n) := letterRailA hn (letterEx n)

/-- The second path `b* = 5n - 5` of the extra level. -/
def bS (_ : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2) :
    Fin (8 * n) := letterRailB hn (letterEx n)

theorem aS_val : su.aS.1 = 3 * n + 4 := by simp [aS, letterRailA, letterEx]; wr_omega

theorem bS_val : su.bS.1 = 5 * n - 5 := by simp [bS, letterRailB, letterEx]; wr_omega

theorem gR_lt_ring (i : Fin (3 * n + 3)) : su.gR < su.ring i :=
  Fin.mk_lt_mk.mpr (by wr_omega)

/-- **The `X` radial path misses the cycle of a level after its contact.** Between its contact with
the cycle and its restriction point, `radX k` is in the middle of path `k`, which meets the cycle
only at its two ends. -/
theorem X_off (i : Fin (3 * n + 3)) (k : Fin (8 * n)) {t : ℕ} (ht : t < (su.radX k).verts.length)
    (h1 : su.cyc.ax i k < t) (h2 : t ≤ su.ext.bX0 (su.ext.sel k)) :
    (su.radX k).verts[t] ∉ (C (su.ring i)).verts := by
  have hm := su.cyc.hmid i k
  simp only at hm
  obtain ⟨hMp, -, hMf, hMl, -, hMinner, -⟩ := hm
  have hv := (su.cyc.hmid_verts i k ((su.radX k).verts[t])).mpr (Or.inl
    ((Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hax i k))
      (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr ⟨t, le_of_lt h1, h2, ht, rfl⟩))
  apply hMinner
  rw [Path.mem_inner_iff hMp.2.1 hMp.1]
  refine ⟨hv, ?_, ?_⟩
  · rw [hMf]
    intro he
    have := (List.Nodup.getElem_inj_iff (su.hX_orth (su.ext.sel k)).1.1.2.1).mp he
    wr_omega
  · rw [hMl]
    intro he
    exact Set.disjoint_left.mp (su.disj_XY (su.ext.sel k) (su.ext.sel k)) (List.getElem_mem ht)
      (he ▸ List.getElem_mem _)

/-- **The `Y` radial path misses the cycle of a level after its contact.** -/
theorem Y_off (i : Fin (3 * n + 3)) (k : Fin (8 * n)) {t : ℕ} (ht : t < (su.radY k).verts.length)
    (h1 : su.cyc.ay i k < t) (h2 : t ≤ su.ext.bY0 (su.ext.sel k)) :
    (su.radY k).verts[t] ∉ (C (su.ring i)).verts := by
  have hm := su.cyc.hmid i k
  simp only at hm
  obtain ⟨hMp, -, hMf, hMl, -, hMinner, -⟩ := hm
  have hv := (su.cyc.hmid_verts i k ((su.radY k).verts[t])).mpr (Or.inr (Or.inr
    ((Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hay i k))
      (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mpr ⟨t, le_of_lt h1, h2, ht, rfl⟩)))
  apply hMinner
  rw [Path.mem_inner_iff hMp.2.1 hMp.1]
  refine ⟨hv, ?_, ?_⟩
  · rw [hMf]
    intro he
    exact Set.disjoint_left.mp (su.disj_XY (su.ext.sel k) (su.ext.sel k))
      (he ▸ List.getElem_mem _) (List.getElem_mem ht)
  · rw [hMl]
    intro he
    have := (List.Nodup.getElem_inj_iff (su.hY_orth (su.ext.sel k)).1.1.2.1).mp he
    wr_omega

/-- The contact of `radX k` with the cycle of a level comes before its first contact with `Ω_g`. -/
theorem ax_lt_fX (i : Fin (3 * n + 3)) (k : Fin (8 * n)) : su.cyc.ax i k < su.fX k :=
  letterFirst_gt su.ext.rc su.hCyl (su.hX_orth (su.ext.sel k)) (su.gR_lt_ring i) _
    (su.cyc.hax_C i k)

theorem ay_lt_fY (i : Fin (3 * n + 3)) (k : Fin (8 * n)) : su.cyc.ay i k < su.fY k :=
  letterFirst_gt su.ext.rc su.hCyl (su.hY_orth (su.ext.sel k)) (su.gR_lt_ring i) _
    (su.cyc.hay_C i k)

/-! ## The two annulus paths -/

/-- The path of `W1`: down `radY a*`, back along the first arc, up `radX b*`. -/
def pathW1 : Path :=
  (((su.radY su.aS).subpath (su.cyc.ay (letterEx n) su.aS) (su.fY su.aS)).reverse.append
    (su.cyc.arcG (letterEx n)).reverse).append
    ((su.radX su.bS).subpath (su.cyc.ax (letterEx n) su.bS) (su.fX su.bS))

/-- The path of `W2`: down `radX a*`, back along the second arc, up `radY b*`. -/
def pathW2 : Path :=
  (((su.radX su.aS).subpath (su.cyc.ax (letterEx n) su.aS) (su.fX su.aS)).reverse.append
    (su.cyc.arcW (letterEx n)).reverse).append
    ((su.radY su.bS).subpath (su.cyc.ay (letterEx n) su.bS) (su.fY su.bS))

/-- **The path of `W1`** is a path of the graph from the first contact of `radY a*` to that of
`radX b*`, with its edges outside `C_g`, meeting `Ω_g` only at its ends. -/
theorem pathW1_props :
    su.pathW1.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    2 ≤ su.pathW1.verts.length ∧ su.pathW1.first = su.wY su.aS ∧
    su.pathW1.last = su.wX su.bS ∧
    (∀ v, v ∈ su.pathW1.verts ↔
      v ∈ ((su.radY su.aS).subpath (su.cyc.ay (letterEx n) su.aS) (su.fY su.aS)).verts ∨
      v ∈ (su.cyc.arcG (letterEx n)).verts ∨
      v ∈ ((su.radX su.bS).subpath (su.cyc.ax (letterEx n) su.bS) (su.fX su.bS)).verts) ∧
    (∀ e ∈ su.pathW1.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) ∧
    (∀ v ∈ su.pathW1.verts, v ∈ su.ext.rc.Ω_g → v = su.pathW1.first ∨ v = su.pathW1.last) := by
  have hG := su.cyc.harcG (letterEx n)
  simp only at hG
  obtain ⟨hGp, -, hGf, hGl, hGC, -⟩ := hG
  have hGne : (su.cyc.arcG (letterEx n)).verts ≠ [] := hGp.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := letterAnnPath su.ext.rc su.hCyl
    (U := su.radY su.aS) (V := su.radX su.bS) (A := (su.cyc.arcG (letterEx n)).reverse)
    (su.hY_orth _) (su.hX_orth _) (Path.reverse_isPathIn hGp)
    (su.disj_XY _ _).symm (su.gR_lt_ring (letterEx n)) (su.ay_lt_fY _ _) (su.ax_lt_fX _ _)
    (fun t ht h1 h2 => su.Y_off (letterEx n) su.aS ht h1 (le_trans h2 (su.fY_le _)))
    (fun t ht h1 h2 => su.X_off (letterEx n) su.bS ht h1 (le_trans h2 (su.fX_le _)))
    (by rw [Path.reverse_first hGne, hGl]; rfl) (by rw [Path.reverse_last hGne, hGf]; rfl)
    (fun v hv => hGC v (List.mem_reverse.mp hv))
    (fun e he => (su.cyc.harc_out (letterEx n)).1 e (List.mem_reverse.mp he))
  refine ⟨h1, h2, h3, h4, fun v => (h5 v).trans ?_, h6, h7⟩
  simp only [Path.reverse, List.mem_reverse, fX, fY]

/-- **The path of `W2`** is a path of the graph from the first contact of `radX a*` to that of
`radY b*`, with its edges outside `C_g`, meeting `Ω_g` only at its ends. -/
theorem pathW2_props :
    su.pathW2.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    2 ≤ su.pathW2.verts.length ∧ su.pathW2.first = su.wX su.aS ∧
    su.pathW2.last = su.wY su.bS ∧
    (∀ v, v ∈ su.pathW2.verts ↔
      v ∈ ((su.radX su.aS).subpath (su.cyc.ax (letterEx n) su.aS) (su.fX su.aS)).verts ∨
      v ∈ (su.cyc.arcW (letterEx n)).verts ∨
      v ∈ ((su.radY su.bS).subpath (su.cyc.ay (letterEx n) su.bS) (su.fY su.bS)).verts) ∧
    (∀ e ∈ su.pathW2.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) ∧
    (∀ v ∈ su.pathW2.verts, v ∈ su.ext.rc.Ω_g → v = su.pathW2.first ∨ v = su.pathW2.last) := by
  have hW := su.cyc.harcW (letterEx n)
  simp only at hW
  obtain ⟨hWp, -, hWf, hWl, hWC, -⟩ := hW
  have hWne : (su.cyc.arcW (letterEx n)).verts ≠ [] := hWp.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := letterAnnPath su.ext.rc su.hCyl
    (U := su.radX su.aS) (V := su.radY su.bS) (A := (su.cyc.arcW (letterEx n)).reverse)
    (su.hX_orth _) (su.hY_orth _) (Path.reverse_isPathIn hWp)
    (su.disj_XY _ _) (su.gR_lt_ring (letterEx n)) (su.ax_lt_fX _ _) (su.ay_lt_fY _ _)
    (fun t ht h1 h2 => su.X_off (letterEx n) su.aS ht h1 (le_trans h2 (su.fX_le _)))
    (fun t ht h1 h2 => su.Y_off (letterEx n) su.bS ht h1 (le_trans h2 (su.fY_le _)))
    (by rw [Path.reverse_first hWne, hWl]; rfl) (by rw [Path.reverse_last hWne, hWf]; rfl)
    (fun v hv => hWC v (List.mem_reverse.mp hv))
    (fun e he => (su.cyc.harc_out (letterEx n)).2 e (List.mem_reverse.mp he))
  refine ⟨h1, h2, h3, h4, fun v => (h5 v).trans ?_, h6, h7⟩
  simp only [Path.reverse, List.mem_reverse, fX, fY]

/-! ## The two rectangle paths -/

/-- A vertex of `Ω_g` that is a pushed vertex of the society inside `C_g` comes from a society
vertex. -/
theorem site_of_Ω {u : ℕ} (hu : u < su.ext.rc.S_g.graph.n)
    (hΩ : su.ext.rc.emb.vEmb u ∈ su.ext.rc.Ω_g) : u ∈ su.ext.rc.S_g.sites := by
  have hΩ' : su.ext.rc.emb.vEmb u ∈ su.ext.rc.S_g.sites.map su.ext.rc.emb.vEmb :=
    su.ext.rc.emb.hsites.symm ▸ hΩ
  obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hΩ'
  exact (su.ext.rc.emb.hv_inj (su.ext.rc.hS_g.2.2 w hw) hu hweq) ▸ hw

theorem Xb_Ω {v : ℕ} (hv : v ∈ su.Xb) : v ∈ su.ext.rc.Ω_g :=
  su.mem_Ωc.mp (by rw [Ωc_eq]; simp [hv])

theorem Yb_Ω {v : ℕ} (hv : v ∈ su.Yb) : v ∈ su.ext.rc.Ω_g :=
  su.mem_Ωc.mp (by rw [Ωc_eq]; simp [hv])

/-- **The pushed path `k`** is a path of the graph from the `X` restriction point to the `Y`
restriction point. For an inner path its edges lie in the rectangle, and it meets the labels of the
cap only at its ends: its inner vertices are not society vertices, and it misses the two side paths.
-/
theorem rail_props (k : Fin (8 * n)) (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3) :
    let Q := su.ext.rc.emb.pushPath (su.ext.st.rails k)
    Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ 2 ≤ Q.verts.length ∧
    Q.first = su.cX k ∧ Q.last = su.cY k ∧
    (∀ e ∈ Q.edges, e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect) ∧
    (∀ v ∈ Q.verts, v ∈ su.Λ → v = Q.first ∨ v = Q.last) := by
  intro Q
  have hP := su.ext.hst_paths k
  have hQ := letterPush_isPathIn su.ext.rc.emb hP
  have hfirst : Q.first = su.cX k := by rw [letterPush_first _ hP.1, cX_rail]
  have hlast : Q.last = su.cY k := by rw [letterPush_last _ hP.1, cY_rail]
  have hne : su.cX k ≠ su.cY k := by
    intro h
    have h1 : su.cX k ∈ (radX₀ (su.ext.sel k)).verts := List.getElem_mem _
    have h2 : su.cY k ∈ (radY₀ (su.ext.sel k)).verts := List.getElem_mem _
    rw [← h] at h2
    exact Set.disjoint_left.mp (su.disj_XY _ _) h1 h2
  refine ⟨hQ, ?_, hfirst, hlast, ?_, ?_⟩
  · by_contra hlt
    have hQne : Q.verts ≠ [] := hQ.1
    have h1 : Q.verts.length = 1 := by
      have := List.length_pos_of_ne_nil hQne; wr_omega
    have hl : Q.last = Q.first := by
      rw [letterPath_first_eq (by wr_omega), letterPath_last_eq (by wr_omega)]
      simp only [h1, Nat.sub_self]
    exact hne ((hfirst.symm.trans hl.symm).trans hlast)
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact ⟨e0, su.prep.rect.hrails_E k hk1 hk2 e0 he0, rfl⟩
  · intro v hv hvΛ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hu_lt : u < su.ext.rc.S_g.graph.n := hP.2.2.2.1 u hu
    by_cases hf : u = (su.ext.st.rails k).first
    · left; rw [letterPush_first _ hP.1, hf]
    by_cases hl : u = (su.ext.st.rails k).last
    · right; rw [letterPush_last _ hP.1, hl]
    exfalso
    have hin : u ∈ (su.ext.st.rails k).inner :=
      (Path.mem_inner_iff hP.2.1 hP.1 u).mpr ⟨hu, hf, hl⟩
    have hns := su.ext.hst_proper k u hin
    rw [Λ] at hvΛ
    simp only [List.mem_append] at hvΛ
    rcases hvΛ with ((hX | hR) | hY) | hL
    · exact hns (su.site_of_Ω hu_lt (su.Xb_Ω hX))
    · obtain ⟨u', hu', he⟩ := List.mem_map.mp hR
      have hu'in := su.prep.rect.hR_sub u' hu'
      have hu'P := su.ext.hst_paths ⟨8 * n - 2, by wr_omega⟩
      have hu'v : u' ∈ (su.ext.st.rails ⟨8 * n - 2, by wr_omega⟩).verts :=
        ((Path.mem_inner_iff hu'P.2.1 hu'P.1 u').mp hu'in).1
      have heq : u' = u := su.ext.rc.emb.hv_inj (hu'P.2.2.2.1 u' hu'v) hu_lt he
      subst heq
      exact Set.disjoint_left.mp (su.ext.hst_disj k ⟨8 * n - 2, by wr_omega⟩
        (fun h => by have := congrArg Fin.val h; simp at this; wr_omega)) hu hu'v
    · exact hns (su.site_of_Ω hu_lt (su.Yb_Ω (List.mem_reverse.mp hY)))
    · obtain ⟨u', hu', he⟩ := List.mem_map.mp hL
      have hu'in := su.prep.rect.hL_sub u' hu'
      have hu'P := su.ext.hst_paths ⟨1, by wr_omega⟩
      have hu'v : u' ∈ (su.ext.st.rails ⟨1, by wr_omega⟩).verts :=
        ((Path.mem_inner_iff hu'P.2.1 hu'P.1 u').mp hu'in).1
      have heq : u' = u := su.ext.rc.emb.hv_inj (hu'P.2.2.2.1 u' hu'v) hu_lt he
      subst heq
      exact Set.disjoint_left.mp (su.ext.hst_disj k ⟨1, by wr_omega⟩
        (fun h => by have := congrArg Fin.val h; simp at this; wr_omega)) hu hu'v

end LetterCrossSetup

end

end MinorDecomp
