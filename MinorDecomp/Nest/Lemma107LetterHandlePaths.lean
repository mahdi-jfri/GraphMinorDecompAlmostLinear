module

public import MinorDecomp.Nest.Lemma107LetterHandleBanks
public import MinorDecomp.Nest.Lemma107LetterCrossPaths
import MinorDecomp.Wram.FastArithHook

/-!
# The paths of the eight chords of a handle band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle `D_{3n+2}` into pieces. For a handle there are eight. The cycle uses the paths
`a* = 3n + 4` and `b* = 5n - 5` of both families. Each piece is cut off by a path of the graph. In
the annulus, the path of `Wk` goes down a radial path from its first contact with `Ω_g` to the cycle
of the extra level, back along the arc of that cycle through the gap `Gk`, and up another radial
path to its first contact:

- `W1`: down `radX B a*`, back along the first arc, up `radX A b*`;
- `W2`: down `radY A b*`, back along the second arc, up `radX B b*`;
- `W3`: down `radY B b*`, back along the third arc, up `radY A a*`;
- `W4`: down `radX A a*`, back along the fourth arc, up `radY B a*`.

In a rectangle, the path is a path between its restriction points (`rail_props`). This is the
crosscap's `Nest/Lemma107LetterCrossPaths.lean` with two families.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## Disjoint radial paths -/

/-- Places of `X` radial paths in `letterHandleAll` are distinct for distinct radial paths. -/
theorem letterIdx_inj {φ ψ : Fin 2} {i j : Fin mP} (h : φ.1 * mP + i.1 = ψ.1 * mP + j.1) :
    φ = ψ ∧ i = j := by
  have hi := i.2
  have hj := j.2
  fin_cases φ <;> fin_cases ψ <;> simp at h ⊢ <;> first | exact Fin.ext h | wr_omega

include su in
theorem disj_XY (φ ψ : Fin 2) (i j : Fin mP) :
    Disjoint {v | v ∈ (radX₀ φ i).verts} {v | v ∈ (radY₀ ψ j).verts} := by
  have hφ := φ.2
  have hψ := ψ.2
  have h1 : φ.1 * mP ≤ 1 * mP := Nat.mul_le_mul_right mP (by wr_omega)
  have h2 : 2 * mP ≤ (2 + ψ.1) * mP := Nat.mul_le_mul_right mP (by wr_omega)
  have h3 : (2 + ψ.1) * mP ≤ 3 * mP := Nat.mul_le_mul_right mP (by wr_omega)
  have hi := i.2
  have hj := j.2
  have h := su.allRad_disj (φ.1 * mP + i.1) ((2 + ψ.1) * mP + (mP - 1 - j.1)) (by wr_omega)
    (by wr_omega) (by wr_omega)
  rwa [letterHandleAll_X, letterHandleAll_Y] at h

include su in
theorem disj_XX {φ ψ : Fin 2} {i j : Fin mP} (hij : φ ≠ ψ ∨ i ≠ j) :
    Disjoint {v | v ∈ (radX₀ φ i).verts} {v | v ∈ (radX₀ ψ j).verts} := by
  have hφ := φ.2
  have hψ := ψ.2
  have h1 : φ.1 * mP ≤ 1 * mP := Nat.mul_le_mul_right mP (by wr_omega)
  have h2 : ψ.1 * mP ≤ 1 * mP := Nat.mul_le_mul_right mP (by wr_omega)
  have hi := i.2
  have hj := j.2
  have h := su.allRad_disj (φ.1 * mP + i.1) (ψ.1 * mP + j.1) (by wr_omega) (by wr_omega)
    (fun e => by obtain ⟨rfl, rfl⟩ := letterIdx_inj e; simp at hij)
  rwa [letterHandleAll_X, letterHandleAll_X] at h

include su in
theorem disj_YY {φ ψ : Fin 2} {i j : Fin mP} (hij : φ ≠ ψ ∨ i ≠ j) :
    Disjoint {v | v ∈ (radY₀ φ i).verts} {v | v ∈ (radY₀ ψ j).verts} := by
  have hφ := φ.2
  have hψ := ψ.2
  have h1 : (2 + φ.1) * mP ≤ 3 * mP := Nat.mul_le_mul_right mP (by wr_omega)
  have h2 : (2 + ψ.1) * mP ≤ 3 * mP := Nat.mul_le_mul_right mP (by wr_omega)
  have hi := i.2
  have hj := j.2
  have h := su.allRad_disj ((2 + φ.1) * mP + (mP - 1 - i.1)) ((2 + ψ.1) * mP + (mP - 1 - j.1))
    (by wr_omega) (by wr_omega) (fun e => by
      have e' : (φ.1 * mP + (mP - 1 - i.1)) = ψ.1 * mP + (mP - 1 - j.1) := by
        rw [Nat.add_mul, Nat.add_mul] at e; wr_omega
      obtain ⟨rfl, h⟩ := letterIdx_inj (i := ⟨mP - 1 - i.1, by wr_omega⟩)
        (j := ⟨mP - 1 - j.1, by wr_omega⟩) e'
      have : i = j := Fin.ext (by have := congrArg Fin.val h; simp at this; wr_omega)
      subst this
      simp at hij)
  rwa [letterHandleAll_Y, letterHandleAll_Y] at h

/-! ## The cycles and the paths of the extra level -/

/-- The cycle of level `i`. -/
def ring (_ : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (i : Fin (3 * n + 3)) : Fin s :=
  ⟨c + Wall.lemma106L p + 1 + 1 + i.1, by
    have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩

/-- The first path `a* = 3n + 4` of the extra level. -/
def aS (_ : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG) :
    Fin (8 * n) := letterRailA hn (letterEx n)

/-- The second path `b* = 5n - 5` of the extra level. -/
def bS (_ : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG) :
    Fin (8 * n) := letterRailB hn (letterEx n)

theorem aS_val : su.aS.1 = 3 * n + 4 := by simp [aS, letterRailA, letterEx]; wr_omega

theorem bS_val : su.bS.1 = 5 * n - 5 := by simp [bS, letterRailB, letterEx]; wr_omega

theorem gR_lt_ring (i : Fin (3 * n + 3)) : su.gR < su.ring i :=
  Fin.mk_lt_mk.mpr (by wr_omega)

/-- **The `X` radial path misses the cycle of a level after its contact.** Between its contact with
the cycle and its restriction point, `radX φ k` is in the middle of path `k`, which meets the cycle
only at its two ends. -/
theorem X_off (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) {t : ℕ}
    (ht : t < (su.radX φ k).verts.length) (h1 : su.cyc.ax i φ k < t)
    (h2 : t ≤ su.ext.bX0 φ (su.ext.sel φ k)) :
    (su.radX φ k).verts[t] ∉ (C (su.ring i)).verts := by
  have hm := su.cyc.hmid i φ k
  simp only at hm
  obtain ⟨hMp, -, hMf, hMl, -, hMinner, -⟩ := hm
  have hv := (su.cyc.hmid_verts i φ k ((su.radX φ k).verts[t])).mpr (Or.inl
    ((Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hax i φ k))
      (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) _).mpr ⟨t, le_of_lt h1, h2, ht, rfl⟩))
  apply hMinner
  rw [Path.mem_inner_iff hMp.2.1 hMp.1]
  refine ⟨hv, ?_, ?_⟩
  · rw [hMf]
    intro he
    have := (List.Nodup.getElem_inj_iff (su.hX_orth φ (su.ext.sel φ k)).1.1.2.1).mp he
    wr_omega
  · rw [hMl]
    intro he
    exact Set.disjoint_left.mp (su.disj_XY φ φ (su.ext.sel φ k) (su.ext.sel φ k))
      (List.getElem_mem ht) (he ▸ List.getElem_mem _)

/-- **The `Y` radial path misses the cycle of a level after its contact.** -/
theorem Y_off (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) {t : ℕ}
    (ht : t < (su.radY φ k).verts.length) (h1 : su.cyc.ay i φ k < t)
    (h2 : t ≤ su.ext.bY0 φ (su.ext.sel φ k)) :
    (su.radY φ k).verts[t] ∉ (C (su.ring i)).verts := by
  have hm := su.cyc.hmid i φ k
  simp only at hm
  obtain ⟨hMp, -, hMf, hMl, -, hMinner, -⟩ := hm
  have hv := (su.cyc.hmid_verts i φ k ((su.radY φ k).verts[t])).mpr (Or.inr (Or.inr
    ((Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hay i φ k))
      (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) _).mpr ⟨t, le_of_lt h1, h2, ht, rfl⟩)))
  apply hMinner
  rw [Path.mem_inner_iff hMp.2.1 hMp.1]
  refine ⟨hv, ?_, ?_⟩
  · rw [hMf]
    intro he
    exact Set.disjoint_left.mp (su.disj_XY φ φ (su.ext.sel φ k) (su.ext.sel φ k))
      (he ▸ List.getElem_mem _) (List.getElem_mem ht)
  · rw [hMl]
    intro he
    have := (List.Nodup.getElem_inj_iff (su.hY_orth φ (su.ext.sel φ k)).1.1.2.1).mp he
    wr_omega

/-- The contact of `radX φ k` with the cycle of a level comes before its first contact with
`Ω_g`. -/
theorem ax_lt_fX (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) :
    su.cyc.ax i φ k < su.fX φ k :=
  letterFirst_gt su.ext.rc su.hCyl (su.hX_orth φ (su.ext.sel φ k)) (su.gR_lt_ring i) _
    (su.cyc.hax_C i φ k)

theorem ay_lt_fY (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) :
    su.cyc.ay i φ k < su.fY φ k :=
  letterFirst_gt su.ext.rc su.hCyl (su.hY_orth φ (su.ext.sel φ k)) (su.gR_lt_ring i) _
    (su.cyc.hay_C i φ k)

/-! ## The four annulus paths -/

/-- The part of `radX φ k` from its contact with the cycle of the extra level to its first contact
with `Ω_g`. -/
abbrev legX (φ : Fin 2) (k : Fin (8 * n)) : Path :=
  (su.radX φ k).subpath (su.cyc.ax (letterEx n) φ k) (su.fX φ k)

/-- The part of `radY φ k` from its contact with the cycle of the extra level to its first contact
with `Ω_g`. -/
abbrev legY (φ : Fin 2) (k : Fin (8 * n)) : Path :=
  (su.radY φ k).subpath (su.cyc.ay (letterEx n) φ k) (su.fY φ k)

/-- The path of `W1`: down `radX B a*`, back along the first arc, up `radX A b*`. -/
def pathW1 : Path :=
  ((su.legX 1 su.aS).reverse.append (su.cyc.arc1 (letterEx n)).reverse).append (su.legX 0 su.bS)

/-- The path of `W2`: down `radY A b*`, back along the second arc, up `radX B b*`. -/
def pathW2 : Path :=
  ((su.legY 0 su.bS).reverse.append (su.cyc.arc2 (letterEx n)).reverse).append (su.legX 1 su.bS)

/-- The path of `W3`: down `radY B b*`, back along the third arc, up `radY A a*`. -/
def pathW3 : Path :=
  ((su.legY 1 su.bS).reverse.append (su.cyc.arc3 (letterEx n)).reverse).append (su.legY 0 su.aS)

/-- The path of `W4`: down `radX A a*`, back along the fourth arc, up `radY B a*`. -/
def pathW4 : Path :=
  ((su.legX 0 su.aS).reverse.append (su.cyc.arc4 (letterEx n)).reverse).append (su.legY 1 su.aS)

/-- The facts on the path of an annulus chord. -/
def AnnProps (Q : Path) (w₁ w₂ : ℕ) (P₁ A P₂ : Path) : Prop :=
  Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    2 ≤ Q.verts.length ∧ Q.first = w₁ ∧ Q.last = w₂ ∧
    (∀ v, v ∈ Q.verts ↔ v ∈ P₁.verts ∨ v ∈ A.verts ∨ v ∈ P₂.verts) ∧
    (∀ e ∈ Q.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) ∧
    (∀ v ∈ Q.verts, v ∈ su.ext.rc.Ω_g → v = Q.first ∨ v = Q.last)

/-- The facts of an arc of the extra level. -/
theorem arc_props (A : Path)
    (hA : A ∈ [su.cyc.arc1 (letterEx n), su.cyc.arc2 (letterEx n), su.cyc.arc3 (letterEx n),
      su.cyc.arc4 (letterEx n)]) :
    A.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ A.verts ≠ [] ∧
    (∀ v ∈ A.verts, v ∈ (C (su.ring (letterEx n))).verts) ∧
    ∀ e ∈ A.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
  obtain ⟨h1, -, h3, -, h5⟩ := su.cyc.harc (letterEx n) A hA
  exact ⟨h1, h1.1, h3, h5⟩

theorem pathW1_props :
    su.AnnProps su.pathW1 (su.wX 1 su.aS) (su.wX 0 su.bS) (su.legX 1 su.aS)
      (su.cyc.arc1 (letterEx n)) (su.legX 0 su.bS) := by
  obtain ⟨hp, hne, hC, hE⟩ := su.arc_props (su.cyc.arc1 (letterEx n)) (by simp)
  obtain ⟨hf, hl⟩ := su.cyc.harc1 (letterEx n)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := letterAnnPath su.ext.rc su.hCyl
    (U := su.radX 1 su.aS) (V := su.radX 0 su.bS) (A := (su.cyc.arc1 (letterEx n)).reverse)
    (su.hX_orth _ _) (su.hX_orth _ _) (Path.reverse_isPathIn hp)
    (su.disj_XX (Or.inl (by decide))) (su.gR_lt_ring (letterEx n)) (su.ax_lt_fX _ _ _)
    (su.ax_lt_fX _ _ _)
    (fun t ht h1 h2 => su.X_off (letterEx n) 1 su.aS ht h1 (le_trans h2 (su.fX_le _ _)))
    (fun t ht h1 h2 => su.X_off (letterEx n) 0 su.bS ht h1 (le_trans h2 (su.fX_le _ _)))
    (by rw [Path.reverse_first hne, hl]; rfl) (by rw [Path.reverse_last hne, hf]; rfl)
    (fun v hv => hC v (List.mem_reverse.mp hv))
    (fun e he => hE e (List.mem_reverse.mp he))
  refine ⟨h1, h2, h3, h4, fun v => (h5 v).trans ?_, h6, h7⟩
  simp only [Path.reverse, List.mem_reverse]
  rfl

theorem pathW2_props :
    su.AnnProps su.pathW2 (su.wY 0 su.bS) (su.wX 1 su.bS) (su.legY 0 su.bS)
      (su.cyc.arc2 (letterEx n)) (su.legX 1 su.bS) := by
  obtain ⟨hp, hne, hC, hE⟩ := su.arc_props (su.cyc.arc2 (letterEx n)) (by simp)
  obtain ⟨hf, hl⟩ := su.cyc.harc2 (letterEx n)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := letterAnnPath su.ext.rc su.hCyl
    (U := su.radY 0 su.bS) (V := su.radX 1 su.bS) (A := (su.cyc.arc2 (letterEx n)).reverse)
    (su.hY_orth _ _) (su.hX_orth _ _) (Path.reverse_isPathIn hp)
    (su.disj_XY _ _ _ _).symm (su.gR_lt_ring (letterEx n)) (su.ay_lt_fY _ _ _)
    (su.ax_lt_fX _ _ _)
    (fun t ht h1 h2 => su.Y_off (letterEx n) 0 su.bS ht h1 (le_trans h2 (su.fY_le _ _)))
    (fun t ht h1 h2 => su.X_off (letterEx n) 1 su.bS ht h1 (le_trans h2 (su.fX_le _ _)))
    (by rw [Path.reverse_first hne, hl]; rfl) (by rw [Path.reverse_last hne, hf]; rfl)
    (fun v hv => hC v (List.mem_reverse.mp hv))
    (fun e he => hE e (List.mem_reverse.mp he))
  refine ⟨h1, h2, h3, h4, fun v => (h5 v).trans ?_, h6, h7⟩
  simp only [Path.reverse, List.mem_reverse]
  rfl

theorem pathW3_props :
    su.AnnProps su.pathW3 (su.wY 1 su.bS) (su.wY 0 su.aS) (su.legY 1 su.bS)
      (su.cyc.arc3 (letterEx n)) (su.legY 0 su.aS) := by
  obtain ⟨hp, hne, hC, hE⟩ := su.arc_props (su.cyc.arc3 (letterEx n)) (by simp)
  obtain ⟨hf, hl⟩ := su.cyc.harc3 (letterEx n)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := letterAnnPath su.ext.rc su.hCyl
    (U := su.radY 1 su.bS) (V := su.radY 0 su.aS) (A := (su.cyc.arc3 (letterEx n)).reverse)
    (su.hY_orth _ _) (su.hY_orth _ _) (Path.reverse_isPathIn hp)
    (su.disj_YY (Or.inl (by decide))) (su.gR_lt_ring (letterEx n)) (su.ay_lt_fY _ _ _)
    (su.ay_lt_fY _ _ _)
    (fun t ht h1 h2 => su.Y_off (letterEx n) 1 su.bS ht h1 (le_trans h2 (su.fY_le _ _)))
    (fun t ht h1 h2 => su.Y_off (letterEx n) 0 su.aS ht h1 (le_trans h2 (su.fY_le _ _)))
    (by rw [Path.reverse_first hne, hl]; rfl) (by rw [Path.reverse_last hne, hf]; rfl)
    (fun v hv => hC v (List.mem_reverse.mp hv))
    (fun e he => hE e (List.mem_reverse.mp he))
  refine ⟨h1, h2, h3, h4, fun v => (h5 v).trans ?_, h6, h7⟩
  simp only [Path.reverse, List.mem_reverse]
  rfl

theorem pathW4_props :
    su.AnnProps su.pathW4 (su.wX 0 su.aS) (su.wY 1 su.aS) (su.legX 0 su.aS)
      (su.cyc.arc4 (letterEx n)) (su.legY 1 su.aS) := by
  obtain ⟨hp, hne, hC, hE⟩ := su.arc_props (su.cyc.arc4 (letterEx n)) (by simp)
  obtain ⟨hf, hl⟩ := su.cyc.harc4 (letterEx n)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := letterAnnPath su.ext.rc su.hCyl
    (U := su.radX 0 su.aS) (V := su.radY 1 su.aS) (A := (su.cyc.arc4 (letterEx n)).reverse)
    (su.hX_orth _ _) (su.hY_orth _ _) (Path.reverse_isPathIn hp)
    (su.disj_XY _ _ _ _) (su.gR_lt_ring (letterEx n)) (su.ax_lt_fX _ _ _)
    (su.ay_lt_fY _ _ _)
    (fun t ht h1 h2 => su.X_off (letterEx n) 0 su.aS ht h1 (le_trans h2 (su.fX_le _ _)))
    (fun t ht h1 h2 => su.Y_off (letterEx n) 1 su.aS ht h1 (le_trans h2 (su.fY_le _ _)))
    (by rw [Path.reverse_first hne, hl]; rfl) (by rw [Path.reverse_last hne, hf]; rfl)
    (fun v hv => hC v (List.mem_reverse.mp hv))
    (fun e he => hE e (List.mem_reverse.mp he))
  refine ⟨h1, h2, h3, h4, fun v => (h5 v).trans ?_, h6, h7⟩
  simp only [Path.reverse, List.mem_reverse]
  rfl

/-! ## The rectangle paths -/

/-- A vertex of `Ω_g` that is a pushed vertex of the society inside `C_g` comes from a society
vertex. -/
theorem site_of_Ω {u : ℕ} (hu : u < su.ext.rc.S_g.graph.n)
    (hΩ : su.ext.rc.emb.vEmb u ∈ su.ext.rc.Ω_g) : u ∈ su.ext.rc.S_g.sites := by
  have hΩ' : su.ext.rc.emb.vEmb u ∈ su.ext.rc.S_g.sites.map su.ext.rc.emb.vEmb :=
    su.ext.rc.emb.hsites.symm ▸ hΩ
  obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hΩ'
  exact (su.ext.rc.emb.hv_inj (su.ext.rc.hS_g.2.2 w hw) hu hweq) ▸ hw

theorem Xb_Ω {φ : Fin 2} {v : ℕ} (hv : v ∈ su.Xb φ) : v ∈ su.ext.rc.Ω_g := by
  apply su.mem_Ωc.mp
  rw [Ωc_eq]
  obtain rfl | rfl : φ = 0 ∨ φ = 1 := by fin_cases φ <;> simp
  all_goals simp [hv]

theorem Yb_Ω {φ : Fin 2} {v : ℕ} (hv : v ∈ su.Yb φ) : v ∈ su.ext.rc.Ω_g := by
  apply su.mem_Ωc.mp
  rw [Ωc_eq]
  obtain rfl | rfl : φ = 0 ∨ φ = 1 := by fin_cases φ <;> simp
  all_goals simp [hv]

/-- **The pushed path `k` of family `φ`** is a path of the graph from the `X` restriction point to
the `Y` restriction point. For an inner path its edges lie in the rectangle, and it meets the labels
of the cap only at its ends: its inner vertices are not society vertices, and it misses the two side
paths.
-/
theorem rail_props (φ : Fin 2) (k : Fin (8 * n)) (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3) :
    let Q := su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)
    Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ 2 ≤ Q.verts.length ∧
    Q.first = su.cX φ k ∧ Q.last = su.cY φ k ∧
    (∀ e ∈ Q.edges, e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect) ∧
    (∀ v ∈ Q.verts, v ∈ su.Λ φ → v = Q.first ∨ v = Q.last) := by
  intro Q
  have hP := su.ext.hst_paths φ k
  have hQ := letterPush_isPathIn su.ext.rc.emb hP
  have hfirst : Q.first = su.cX φ k := by rw [letterPush_first _ hP.1, cX_rail]
  have hlast : Q.last = su.cY φ k := by rw [letterPush_last _ hP.1, cY_rail]
  have hne : su.cX φ k ≠ su.cY φ k := by
    intro h
    have h1 : su.cX φ k ∈ (radX₀ φ (su.ext.sel φ k)).verts := List.getElem_mem _
    have h2 : su.cY φ k ∈ (radY₀ φ (su.ext.sel φ k)).verts := List.getElem_mem _
    rw [← h] at h2
    exact Set.disjoint_left.mp (su.disj_XY _ _ _ _) h1 h2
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
    exact ⟨e0, (su.prep.rect φ).hrails_E k hk1 hk2 e0 he0, rfl⟩
  · intro v hv hvΛ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hu_lt : u < su.ext.rc.S_g.graph.n := hP.2.2.2.1 u hu
    by_cases hf : u = ((su.ext.st φ).rails k).first
    · left; rw [letterPush_first _ hP.1, hf]
    by_cases hl : u = ((su.ext.st φ).rails k).last
    · right; rw [letterPush_last _ hP.1, hl]
    exfalso
    have hin : u ∈ ((su.ext.st φ).rails k).inner :=
      (Path.mem_inner_iff hP.2.1 hP.1 u).mpr ⟨hu, hf, hl⟩
    have hns := su.ext.hst_proper φ k u hin
    rw [Λ] at hvΛ
    simp only [List.mem_append] at hvΛ
    rcases hvΛ with ((hX | hR) | hY) | hL
    · exact hns (su.site_of_Ω hu_lt (su.Xb_Ω hX))
    · obtain ⟨u', hu', he⟩ := List.mem_map.mp hR
      have hu'in := (su.prep.rect φ).hR_sub u' hu'
      have hu'P := su.ext.hst_paths φ ⟨8 * n - 2, by wr_omega⟩
      have hu'v : u' ∈ ((su.ext.st φ).rails ⟨8 * n - 2, by wr_omega⟩).verts :=
        ((Path.mem_inner_iff hu'P.2.1 hu'P.1 u').mp hu'in).1
      have heq : u' = u := su.ext.rc.emb.hv_inj (hu'P.2.2.2.1 u' hu'v) hu_lt he
      subst heq
      exact Set.disjoint_left.mp (su.ext.hst_disj φ k ⟨8 * n - 2, by wr_omega⟩
        (fun h => by have := congrArg Fin.val h; simp at this; wr_omega)) hu hu'v
    · exact hns (su.site_of_Ω hu_lt (su.Yb_Ω hY))
    · obtain ⟨u', hu', he⟩ := List.mem_map.mp hL
      have hu'in := (su.prep.rect φ).hL_sub u' hu'
      have hu'P := su.ext.hst_paths φ ⟨1, by wr_omega⟩
      have hu'v : u' ∈ ((su.ext.st φ).rails ⟨1, by wr_omega⟩).verts :=
        ((Path.mem_inner_iff hu'P.2.1 hu'P.1 u').mp hu'in).1
      have heq : u' = u := su.ext.rc.emb.hv_inj (hu'P.2.2.2.1 u' hu'v) hu_lt he
      subst heq
      exact Set.disjoint_left.mp (su.ext.hst_disj φ k ⟨1, by wr_omega⟩
        (fun h => by have := congrArg Fin.val h; simp at this; wr_omega)) hu hu'v

end LetterHandleSetup

end

end MinorDecomp
