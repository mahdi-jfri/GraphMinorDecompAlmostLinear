module

public import MinorDecomp.Nest.Lemma107LetterHandleSphereEx
import MinorDecomp.Wram.FastArithHook

/-!
# A level cycle of a handle meets `Ω_g` only inside the seams

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the sides of the traces of
the level cycles from the seams of the cycle of pieces. Here we prove `LetterHandleSegStatement`
(`letterHandleSeg`): a vertex of `Ω_g` on a level cycle below the extra level is a label inside a
seam, as for a crosscap (`D_Ω_seg` and `seg_inR`).

The proof has two steps.

* A level cycle meets `Ω_g` only on the radial paths of its paths, up to their restriction points
  (`mid_pre`). Its arcs lie on a later cycle, which misses `Ω_g`, and the pushed paths meet `Ω_g`
  only at their restriction points.
* A point of `Ω_g` on such a radial path lies inside its boundary, and the radial paths on a
  boundary come in the order of the paths (`X_order`, `Y_order`). The first path `A = 2 + i` of the
  level comes before the path `a*` of the chords, and the second path `B = 8n - 3 - i` comes after
  the path `b*`. So the point lies strictly between the end of a boundary and the ends of the chords
  on it, which is inside a seam (`XA_idx`, `XB_idx`, `YA_idx`, `YB_idx`).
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

/-- The paths of a level below the extra level lie strictly outside the paths of the chords:
`2 ≤ A < a*` and `b* < B ≤ 8n - 3`, since `a* = 3n + 4` and `b* = 5n - 5`. -/
theorem level_rails (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) :
    2 ≤ (letterRailA hn i).1 ∧ letterRailA hn i < su.aS ∧ su.bS < letterRailB hn i ∧
      (letterRailB hn i).1 ≤ 8 * n - 3 := by
  have ha := su.aS_val
  have hb := su.bS_val
  simp only [letterRailA, letterRailB, Fin.lt_def] at ha hb ⊢
  wr_omega

/-- **A level cycle meets `Ω_g` only on the radial paths of its paths, up to their restriction
points.** A vertex of a path middle on `Ω_g` is on a radial path after the cycle of the level, or on
the pushed path. The pushed path meets `Ω_g` only at its two restriction points (`rail_inner`),
which end the radial paths. -/
theorem mid_pre (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) {v : ℕ}
    (hv : v ∈ (su.railMid i φ k).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    v ∈ ((su.radX φ k).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))).verts ∨
      v ∈ ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts := by
  rcases (su.cyc.hmid_verts i φ k v).mp hv with h | h | h
  · exact Or.inl (letterSub_mono₂ (Nat.zero_le _) (su.cyc.hax i φ k).le le_rfl
      (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) h)
  · by_cases h1 : v = su.cX φ k
    · rw [h1]; exact Or.inl (su.cX_mem_pre φ k)
    by_cases h2 : v = su.cY φ k
    · rw [h2]; exact Or.inr (su.cY_mem_pre φ k)
    exact ((su.rail_inner h h1 h2).2 hΩ).elim
  · exact Or.inr (letterSub_mono₂ (Nat.zero_le _) (su.cyc.hay i φ k).le le_rfl
      (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) h)

/-- **A vertex of a level cycle on `Ω_g` is on a path middle**, since the arcs of the level lie
on its cycle, which misses `Ω_g`. -/
theorem D_Ω_mid (i : Fin (3 * n + 3)) {v : ℕ} (hv : v ∈ (su.cyc.D i).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) :
    ∃ φ, ∃ k ∈ [letterRailA hn i, letterRailB hn i], v ∈ (su.railMid i φ k).verts := by
  rcases (su.cyc.hD_verts i v).mp hv with h | ⟨P, hP, hvP⟩
  · exact h
  · exact (letterΩ_not_C su.ext.rc hΩ (ne_of_lt (su.gR_lt_ring i))
      ((su.cyc.harc i P hP).2.2.1 v hvP)).elim

/-! ## The places on the boundaries -/

/-- A point of `Ω_g` on the `X` radial path of the first path of a level comes after the first entry
of the boundary and before the ends of the chords on the path `a*`. -/
theorem XA_idx (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) (φ : Fin 2) {v : ℕ}
    (hv : v ∈ ((su.radX φ (letterRailA hn i)).subpath 0
      (su.ext.bX0 φ (su.ext.sel φ (letterRailA hn i)))).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    v ∈ su.Xb φ ∧ 1 ≤ (su.Xb φ).idxOf v ∧ (su.Xb φ).idxOf v < su.pwA φ ∧
      (su.Xb φ).idxOf v < su.pcA φ := by
  obtain ⟨hA1, hAa, -, -⟩ := su.level_rails i hi
  have hA2 := su.aS_inner.2
  have hin := su.mem_inX hA1 (by rw [Fin.lt_def] at hAa; wr_omega) hv hΩ
  exact ⟨su.mem_Xb_of_inX hin, (su.Xb_pos hin).1,
    su.X_order hA1 hAa hA2 hv hΩ (su.wX_mem_pre _ _) (su.wX_Ω _ _),
    su.X_order hA1 hAa hA2 hv hΩ (su.cX_mem_pre _ _) (su.cX_Ω _ _)⟩

/-- A point of `Ω_g` on the `X` radial path of the second path of a level comes after the ends of
the chords on the path `b*` and before the last entry of the boundary. -/
theorem XB_idx (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) (φ : Fin 2) {v : ℕ}
    (hv : v ∈ ((su.radX φ (letterRailB hn i)).subpath 0
      (su.ext.bX0 φ (su.ext.sel φ (letterRailB hn i)))).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    v ∈ su.Xb φ ∧ su.pwB φ < (su.Xb φ).idxOf v ∧ su.pcB φ < (su.Xb φ).idxOf v ∧
      (su.Xb φ).idxOf v + 2 ≤ (su.Xb φ).length := by
  obtain ⟨-, -, hBb, hB2⟩ := su.level_rails i hi
  have hb1 := su.bS_inner.1
  have hin := su.mem_inX (by rw [Fin.lt_def] at hBb; wr_omega) hB2 hv hΩ
  exact ⟨su.mem_Xb_of_inX hin,
    su.X_order hb1 hBb hB2 (su.wX_mem_pre _ _) (su.wX_Ω _ _) hv hΩ,
    su.X_order hb1 hBb hB2 (su.cX_mem_pre _ _) (su.cX_Ω _ _) hv hΩ, (su.Xb_pos hin).2⟩

/-- A point of `Ω_g` on the `Y` radial path of the first path of a level comes after the ends of the
chords on the path `a*` and before the last entry of the boundary: a boundary `Y` runs from path
`8n - 2` to path `1`. -/
theorem YA_idx (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) (φ : Fin 2) {v : ℕ}
    (hv : v ∈ ((su.radY φ (letterRailA hn i)).subpath 0
      (su.ext.bY0 φ (su.ext.sel φ (letterRailA hn i)))).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    v ∈ su.Yb φ ∧ su.qwA φ < (su.Yb φ).idxOf v ∧ su.qcA φ < (su.Yb φ).idxOf v ∧
      (su.Yb φ).idxOf v + 2 ≤ (su.Yb φ).length := by
  obtain ⟨hA1, hAa, -, -⟩ := su.level_rails i hi
  have hA2 := su.aS_inner.2
  have hin := su.mem_inY hA1 (by rw [Fin.lt_def] at hAa; wr_omega) hv hΩ
  exact ⟨su.mem_Yb_of_inY hin,
    su.Y_order hA1 hAa hA2 hv hΩ (su.wY_mem_pre _ _) (su.wY_Ω _ _),
    su.Y_order hA1 hAa hA2 hv hΩ (su.cY_mem_pre _ _) (su.cY_Ω _ _), (su.Yb_pos hin).2⟩

/-- A point of `Ω_g` on the `Y` radial path of the second path of a level comes after the first
entry of the boundary and before the ends of the chords on the path `b*`. -/
theorem YB_idx (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) (φ : Fin 2) {v : ℕ}
    (hv : v ∈ ((su.radY φ (letterRailB hn i)).subpath 0
      (su.ext.bY0 φ (su.ext.sel φ (letterRailB hn i)))).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    v ∈ su.Yb φ ∧ 1 ≤ (su.Yb φ).idxOf v ∧ (su.Yb φ).idxOf v < su.qwB φ ∧
      (su.Yb φ).idxOf v < su.qcB φ := by
  obtain ⟨-, -, hBb, hB2⟩ := su.level_rails i hi
  have hb1 := su.bS_inner.1
  have hin := su.mem_inY (by rw [Fin.lt_def] at hBb; wr_omega) hB2 hv hΩ
  exact ⟨su.mem_Yb_of_inY hin, (su.Yb_pos hin).1,
    su.Y_order hb1 hBb hB2 (su.wY_mem_pre _ _) (su.wY_Ω _ _) hv hΩ,
    su.Y_order hb1 hBb hB2 (su.cY_mem_pre _ _) (su.cY_Ω _ _) hv hΩ⟩

namespace Chords

variable {su} (ch : su.Chords)

/-- **A vertex of `Ω_g` on a level cycle below the extra level is inside a seam.** It is on the
radial path of a path of the level, up to its restriction point (`D_Ω_mid`, `mid_pre`). On each of
the eight radial paths it lies inside one seam: the seam that starts at the end of that boundary
(`XA_idx`, `XB_idx`, `YA_idx`, `YB_idx`). -/
theorem D_Ω_inR (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) (hΩ : v ∈ su.ext.rc.Ω_g) : ∃ j, v ∈ ch.labels.inR j := by
  obtain ⟨φ, k, hk, hvk⟩ := su.D_Ω_mid i hv hΩ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  have hmem : ∀ {l : List ℕ} {a b : ℕ}, v ∈ l → a ≤ l.idxOf v → l.idxOf v < b →
      v ∈ (letterSlice l a b).reverse := fun h1 h2 h3 =>
    List.mem_reverse.mpr (letterSlice_mem h1 h2 h3)
  fin_cases φ <;> rcases hk with rfl | rfl <;> rcases su.mid_pre i _ _ hvk hΩ with h | h
  · -- Family `A`, path `A`, boundary `X`: seam `3`.
    obtain ⟨h1, h2, h3, h4⟩ := su.XA_idx i hi 0 h hΩ
    exact ⟨3, letterSlice_mem h1 h2 (by simp only [b3p]; wr_omega)⟩
  · -- Family `A`, path `A`, boundary `Y`: seam `4`.
    obtain ⟨h1, h2, h3, h4⟩ := su.YA_idx i hi 0 h hΩ
    exact ⟨4, hmem h1 (by simp only [b4p]; wr_omega) (by wr_omega)⟩
  · -- Family `A`, path `B`, boundary `X`: seam `0`.
    obtain ⟨h1, h2, h3, h4⟩ := su.XB_idx i hi 0 h hΩ
    exact ⟨0, hmem h1 (by simp only [b0p]; wr_omega) (by wr_omega)⟩
  · -- Family `A`, path `B`, boundary `Y`: seam `7`.
    obtain ⟨h1, h2, h3, h4⟩ := su.YB_idx i hi 0 h hΩ
    exact ⟨7, letterSlice_mem h1 h2 (by simp only [b7p]; wr_omega)⟩
  · -- Family `B`, path `A`, boundary `X`: seam `1`.
    obtain ⟨h1, h2, h3, h4⟩ := su.XA_idx i hi 1 h hΩ
    exact ⟨1, letterSlice_mem h1 h2 (by simp only [b1p]; wr_omega)⟩
  · -- Family `B`, path `A`, boundary `Y`: seam `2`.
    obtain ⟨h1, h2, h3, h4⟩ := su.YA_idx i hi 1 h hΩ
    exact ⟨2, hmem h1 (by simp only [b2p]; wr_omega) (by wr_omega)⟩
  · -- Family `B`, path `B`, boundary `X`: seam `6`.
    obtain ⟨h1, h2, h3, h4⟩ := su.XB_idx i hi 1 h hΩ
    exact ⟨6, hmem h1 (by simp only [b6p]; wr_omega) (by wr_omega)⟩
  · -- Family `B`, path `B`, boundary `Y`: seam `5`.
    obtain ⟨h1, h2, h3, h4⟩ := su.YB_idx i hi 1 h hΩ
    exact ⟨5, letterSlice_mem h1 h2 (by simp only [b5p]; wr_omega)⟩

end Chords

end LetterHandleSetup

/-- **A level cycle of a handle meets `Ω_g` only inside the seams** (`LetterHandleSegStatement`,
by `Chords.D_Ω_inR`). -/
theorem letterHandleSeg : LetterHandleSegStatement := by
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g P_paths radX₀ radY₀ radG su ch i hi v hv
    hΩ
  exact ch.D_Ω_inR i hi hv hΩ

end

end MinorDecomp
