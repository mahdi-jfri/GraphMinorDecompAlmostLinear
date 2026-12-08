module

public import MinorDecomp.Nest.Lemma107LetterHandleRun
public import MinorDecomp.Nest.Lemma107LetterHandlePrep
import all MinorDecomp.Nest.Lemma107PlanarTop
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The two rectangles of a handle

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) keeps the rectangle of each
strip between paths `1` and `8n - 2`. For a handle each family is planar once the radial paths of
the other family are read as part of its gaps (`LetterHandleRun`). So `planarBand_rectPrep` gives
the rectangle of each family, and the facts on its radial paths, at once.

What is new for a handle is the split of `Ω_g` into eight pieces. Family `A` splits `Ω_g` into
its boundary `X`, its first gap, its boundary `Y` and its second gap. The boundary `X` of `B` lies
in the first gap of `A`, since the `X` radial paths of `B` make that gap. In the same way the
boundary `Y` of `B` lies in the second gap of `A`. Both boundaries of `B` are slices of these gaps
(`letter_eight_split`), which gives the eight pieces. The gap radial paths meet `Ω_g` in the second
gap of `A` and in that of `B`, and these two gaps share only the last of the eight pieces.
-/

namespace MinorDecomp

@[expose] public section

section Lists

/-- Two turns of a list differ by a turn. -/
theorem letter_rotate_rotate_exists (L : List ℕ) (a b : ℕ) :
    ∃ k, (L.rotate a).rotate k = L.rotate b :=
  (List.IsRotated.symm ⟨a, rfl⟩).trans ⟨b, rfl⟩

/-- In a list without repeats, an element splits the list in only one way. -/
theorem letter_nodup_split {l A B A' B' : List ℕ} {y : ℕ} (hl : l.Nodup)
    (h1 : l = A ++ y :: B) (h2 : l = A' ++ y :: B') : A = A' ∧ B = B' := by
  subst h1
  have hlen : A.length = A'.length := by
    have e1 : (A ++ y :: B)[A.length]'(by simp) = y := by simp
    have e2 : (A ++ y :: B)[A'.length]'(by rw [h2]; simp) = y := by
      simp only [List.getElem_of_eq h2, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
    exact hl.getElem_inj_iff.mp (e1.trans e2.symm)
  obtain ⟨hA, hB⟩ := List.append_inj h2 hlen
  exact ⟨hA, (List.cons.inj hB).2⟩

/-- In a list without repeats, the second and the fourth of four pieces share no element. -/
theorem letter_nodup_mid_out {A B C D : List ℕ} (hL : (A ++ B ++ C ++ D).Nodup) {v : ℕ}
    (hB : v ∈ B) (hD : v ∈ D) : False := by
  have hs : (B ++ D).Sublist (A ++ B ++ C ++ D) :=
    ((List.sublist_append_right A B).trans (List.sublist_append_left _ C)).append
      (List.Sublist.refl D)
  exact List.disjoint_of_nodup_append (hL.sublist hs) hB hD

/-- **The eight pieces of `Ω` for a handle.** Turned by `sA`, a list `Ω` without repeats reads
the boundary `X` of `A` (from `xA1` to `xAR`), the gap `GA1`, the boundary `Y` of `A` and the gap
`GA2`. Turned by `sB`, it reads the four pieces of `B` in the same way. Let the ends of the boundary
`X` of `B` lie in `GA1`, and the ends of its boundary `Y` lie in `GA2`. If `xA1` is in no boundary
of `B`, then the boundaries of `B` are slices of `GA1` and `GA2`, and `Ω` turned by `sA` reads eight
pieces. An element of both `GA2` and `GB2` lies in the last of the eight pieces. -/
theorem letter_eight_split {Ω : List ℕ} (hΩ : Ω.Nodup) {sA sB : ℕ}
    {xA1 xAR yAR yA1 xB1 xBR yBR yB1 : ℕ} {iXA iYA iXB iYB GA1 GA2 GB1 GB2 : List ℕ}
    (hA : Ω.rotate sA = [xA1] ++ iXA ++ [xAR] ++ GA1 ++ [yAR] ++ iYA ++ [yA1] ++ GA2)
    (hB : Ω.rotate sB = [xB1] ++ iXB ++ [xBR] ++ GB1 ++ [yBR] ++ iYB ++ [yB1] ++ GB2)
    (hx1 : xB1 ∈ GA1) (hxR : xBR ∈ GA1) (hyR : yBR ∈ GA2) (hy1 : yB1 ∈ GA2)
    (hnX : xA1 ∉ [xB1] ++ iXB ++ [xBR]) (hnY : xA1 ∉ [yBR] ++ iYB ++ [yB1]) :
    ∃ G1 G2 G3 G4 : List ℕ,
      Ω.rotate sA = [xA1] ++ iXA ++ [xAR] ++ G1 ++ [xB1] ++ iXB ++ [xBR] ++ G2 ++
        [yAR] ++ iYA ++ [yA1] ++ G3 ++ [yBR] ++ iYB ++ [yB1] ++ G4 ∧
      ∀ v ∈ GA2, v ∈ GB2 → v ∈ G4 := by
  have hLA : (Ω.rotate sA).Nodup := List.nodup_rotate.mpr hΩ
  have hLB : (Ω.rotate sB).Nodup := List.nodup_rotate.mpr hΩ
  obtain ⟨k, hk⟩ := letter_rotate_rotate_exists Ω sA sB
  -- The boundary `X` of `B` is a slice of `GA1`.
  obtain ⟨G1, G2, hG12⟩ := letter_infix_of_rotate hLA
    (P := [xA1] ++ iXA ++ [xAR]) (G := GA1) (Q := [yAR] ++ iYA ++ [yA1] ++ GA2)
    (by rw [hA]; simp only [List.append_assoc]) (k := k)
    (Bl := [xB1] ++ iXB ++ [xBR]) (R := GB1 ++ [yBR] ++ iYB ++ [yB1] ++ GB2)
    (by rw [hk, hB]; simp only [List.append_assoc]) (a := xB1) (M := iXB) (b := xBR)
    (by simp) hx1 hxR (x := xA1) (by simp) hnX
  -- The boundary `Y` of `B` is a slice of `GA2`.
  have hBY : (Ω.rotate sA).rotate (k + ([xB1] ++ iXB ++ [xBR] ++ GB1).length) =
      ([yBR] ++ iYB ++ [yB1]) ++ (GB2 ++ ([xB1] ++ iXB ++ [xBR] ++ GB1)) := by
    rw [← List.rotate_rotate, hk, hB]
    have := List.rotate_append_length_eq ([xB1] ++ iXB ++ [xBR] ++ GB1)
      ([yBR] ++ iYB ++ [yB1] ++ GB2)
    simp only [List.append_assoc] at this ⊢
    exact this
  obtain ⟨G3, G4, hG34⟩ := letter_infix_of_rotate hLA
    (P := [xA1] ++ iXA ++ [xAR] ++ GA1 ++ [yAR] ++ iYA ++ [yA1]) (G := GA2) (Q := [])
    (by rw [hA, List.append_nil]) hBY (a := yBR) (M := iYB) (b := yB1)
    (by simp) hyR hy1 (x := xA1) (by simp) hnY
  have hA8 : Ω.rotate sA = [xA1] ++ iXA ++ [xAR] ++ G1 ++ [xB1] ++ iXB ++ [xBR] ++ G2 ++
      [yAR] ++ iYA ++ [yA1] ++ G3 ++ [yBR] ++ iYB ++ [yB1] ++ G4 := by
    rw [hA, hG12, hG34]
    simp only [List.append_assoc]
  refine ⟨G1, G2, G3, G4, hA8, ?_⟩
  -- Turned to start at `xB1`, the list reads `GB1 = G2 ++ (bank Y of A) ++ G3` and
  -- `GB2 = G4 ++ (bank X of A) ++ G1`.
  have hturn : (Ω.rotate sA).rotate ([xA1] ++ iXA ++ [xAR] ++ G1).length =
      xB1 :: ((iXB ++ [xBR] ++ (G2 ++ [yAR] ++ iYA ++ [yA1] ++ G3)) ++
        yBR :: (iYB ++ [yB1] ++ (G4 ++ ([xA1] ++ iXA ++ [xAR] ++ G1)))) := by
    have := List.rotate_append_length_eq ([xA1] ++ iXA ++ [xAR] ++ G1)
      ([xB1] ++ iXB ++ [xBR] ++ G2 ++ [yAR] ++ iYA ++ [yA1] ++ G3 ++ [yBR] ++ iYB ++ [yB1] ++
        G4)
    rw [hA8]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    exact this
  rw [List.rotate_rotate] at hturn
  have hBhead : Ω.rotate sB = xB1 :: ((iXB ++ [xBR] ++ GB1) ++
      yBR :: (iYB ++ [yB1] ++ GB2)) := by
    rw [hB]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have heq : Ω.rotate sB = Ω.rotate (sA + ([xA1] ++ iXA ++ [xAR] ++ G1).length) := by
    rw [letter_rotate_eq_of_head hΩ hBhead, letter_rotate_eq_of_head hΩ hturn]
  rw [hBhead, hturn, List.cons.injEq] at heq
  have hnd := (List.nodup_cons.mp (hBhead ▸ hLB)).2
  obtain ⟨h1, -⟩ := letter_nodup_split hnd rfl heq.2
  have hGB1 : GB1 = G2 ++ [yAR] ++ iYA ++ [yA1] ++ G3 := by
    simpa using h1
  have hLB' : ([xB1] ++ iXB ++ [xBR] ++ GB1 ++ ([yBR] ++ iYB ++ [yB1]) ++ GB2).Nodup := by
    rw [hB] at hLB
    simpa only [List.append_assoc] using hLB
  intro v hvA hvB
  rw [hG34] at hvA
  rcases List.mem_append.mp hvA with hv | hv
  · rcases List.mem_append.mp hv with hv | hv
    · exact (letter_nodup_mid_out hLB' (by rw [hGB1]; simp [hv]) hvB).elim
    · exact (letter_nodup_mid_out (A := [xB1] ++ iXB ++ [xBR] ++ GB1) (C := [])
        (by rw [List.append_nil]; exact hLB') hv hvB).elim
  · exact hv

/-- The points of the boundary `X` of a rectangle lie on the boundary `X` of its strip. -/
theorem letter_rect_X_mem {S' : Society} {Z : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip S' Z m (by wr_omega)} (rect : RetainedRectData S' Z m hm st) {u : ℕ}
    (hu : u ∈ [rect.x1] ++ rect.inX ++ [rect.xR]) : u ∈ st.X' := by
  rw [← rect.hX_slice] at hu
  exact (Wall.subSlice_sublist _ _ _).subset hu

/-- The points of the boundary `Y` of a rectangle lie on the boundary `Y` of its strip. -/
theorem letter_rect_Y_mem {S' : Society} {Z : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip S' Z m (by wr_omega)} (rect : RetainedRectData S' Z m hm st) {u : ℕ}
    (hu : u ∈ [rect.yR] ++ rect.inY ++ [rect.y1]) : u ∈ st.Y' := by
  rw [← rect.hY_slice] at hu
  exact (Wall.subSlice_sublist _ _ _).subset hu

end Lists

section Rect

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}

/-- The first end of path `k` of the strip of family `φ` is the restriction point of its `X` radial
path. -/
theorem letterHandle_rail_first
    (ext : LetterHandleExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (φ : Fin 2) (k : Fin (8 * n)) :
    ext.rc.emb.vEmb ((ext.st φ).rails k).first =
      (radX₀ φ (ext.sel φ k)).verts[ext.bX0 φ (ext.sel φ k)]'(Nat.lt_of_succ_lt
        (ext.hbX0 φ (ext.sel φ k))) := by
  rw [(ext.hst_orig φ k).2.1]
  exact (ext.hcrop_P φ (ext.sel φ k)).2.2.2.2.2.1

/-- The last end of path `k` of the strip of family `φ` is the restriction point of its `Y` radial
path. -/
theorem letterHandle_rail_last
    (ext : LetterHandleExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (φ : Fin 2) (k : Fin (8 * n)) :
    ext.rc.emb.vEmb ((ext.st φ).rails k).last =
      (radY₀ φ (ext.sel φ k)).verts[ext.bY0 φ (ext.sel φ k)]'(Nat.lt_of_succ_lt
        (ext.hbY0 φ (ext.sel φ k))) := by
  rw [(ext.hst_orig φ k).2.2]
  exact (ext.hcrop_P φ (ext.sel φ k)).2.2.2.2.2.2.1

/-- **Points of disjoint boundaries have distinct images.** Let `u` come from a boundary of `A` and
`u'` from a boundary of `B`, where the boundaries are lists of `Ω_g` whose images in the inner
society are disjoint. Then `u` and `u'` have distinct images in `S`. Indeed, on `Ω_g` the map back
to the inner society has the embedding as an inverse, so equal images give `u = u'`. -/
theorem letter_vEmb_ne_of_banks {g' : Fin s}
    (rc : RingCropData T hR arcChoice hN g') {XA YA XB YB : List ℕ}
    (hXA : ∀ v ∈ XA, v ∈ rc.Ω_g) (hYA : ∀ v ∈ YA, v ∈ rc.Ω_g) (hXB : ∀ v ∈ XB, v ∈ rc.Ω_g)
    (hYB : ∀ v ∈ YB, v ∈ rc.Ω_g)
    (hd : Disjoint {v | v ∈ XA.map rc.vInv ∨ v ∈ YA.map rc.vInv}
      {v | v ∈ XB.map rc.vInv ∨ v ∈ YB.map rc.vInv}) {u u' : ℕ}
    (hu : u ∈ XA.map rc.vInv ∨ u ∈ YA.map rc.vInv)
    (hu' : u' ∈ XB.map rc.vInv ∨ u' ∈ YB.map rc.vInv) : rc.emb.vEmb u ≠ rc.emb.vEmb u' := by
  have key : ∀ x ∈ rc.Ω_g, rc.emb.vEmb (rc.vInv x) = x := by
    intro x hx
    rw [← rc.emb.hsites] at hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    rw [rc.hv_left w (rc.hS_g.2.2 w hw)]
  have hΩ : ∀ y, y ∈ XA.map rc.vInv ∨ y ∈ YA.map rc.vInv ∨ y ∈ XB.map rc.vInv ∨
      y ∈ YB.map rc.vInv → ∃ w ∈ rc.Ω_g, y = rc.vInv w := by
    intro y hy
    rcases hy with hy | hy | hy | hy <;> obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    exacts [⟨w, hXA w hw, rfl⟩, ⟨w, hYA w hw, rfl⟩, ⟨w, hXB w hw, rfl⟩, ⟨w, hYB w hw, rfl⟩]
  intro h
  obtain ⟨w, hw, rfl⟩ := hΩ u (by tauto)
  obtain ⟨w', hw', rfl⟩ := hΩ u' (by tauto)
  rw [key w hw, key w' hw'] at h
  subst h
  exact Set.disjoint_left.mp hd hu hu'

/-- The boundary `X` of a planar family lies on `Ω_g`. -/
theorem letterPlanarX_mem {g' : Fin s} (rc : RingCropData T hR arcChoice hN g') {m : ℕ}
    (hm : 2 ≤ m) (radX : Fin m → Path) (bX : Fin m → ℕ)
    (hbX : ∀ i, bX i + 1 < (radX i).verts.length) :
    ∀ v ∈ letterPlanarX rc hm radX bX hbX, v ∈ rc.Ω_g := fun _ hv =>
  List.mem_rotate.mp (List.mem_of_mem_take hv)

/-- The boundary `Y` of a planar family lies on `Ω_g`. -/
theorem letterPlanarY_mem {g' : Fin s} (rc : RingCropData T hR arcChoice hN g') {m : ℕ}
    (hm : 2 ≤ m) (radX radY : Fin m → Path) (bX bY : Fin m → ℕ)
    (hbX : ∀ i, bX i + 1 < (radX i).verts.length)
    (hbY : ∀ i, bY i + 1 < (radY i).verts.length) :
    ∀ v ∈ letterPlanarY rc hm radX radY bX bY hbX hbY, v ∈ rc.Ω_g := fun _ hv =>
  List.mem_rotate.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))

/-- **The strip of one family of a handle, as a planar strip.** Family `φ`, with gaps `radG1`
and `radG2`, read as `PlanarStripExtract`. The radial paths of the restricted graph are the `X` and
the `Y` radial paths of the family, and there are no guards. The order of the contacts (`rot`, `lo`,
`hi`) and the order on `Ω_g` (`hord`) are those of the family in `LetterHandleRun`. -/
def letterHandleStrip
    (run : LetterHandleRun T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG) (φ : Fin 2)
    {g1 g2 : ℕ} (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) (rot : ℕ)
    (lo hi : Fin (mP + g1 + mP + g2) → ℕ)
    (hhi : ∀ t₁ t₂ : Fin (mP + g1 + mP + g2), t₁ < t₂ → hi t₁ < lo t₂)
    (hcont :
      let all : List Path := List.ofFn (radX₀ φ) ++ List.ofFn radG1 ++
        (List.ofFn (radY₀ φ)).reverse ++ List.ofFn radG2
      let Cori_g := T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1,
        bandStep_g_lt hn hc_room⟩) (hN.avoids_center ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩)
      ∀ (t : Fin (mP + g1 + mP + g2)) (v : ℕ),
        (v ∈ (all[t.1]'(by simp [all]; wr_omega)).verts ∧
          v ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts) ↔
        ∃ q, lo t ≤ q ∧ q ≤ hi t ∧ ∃ hq : q < (Cori_g.rotate rot).length,
          (Cori_g.rotate rot)[q]'hq = v)
    (hord : LetterPlanarOrd run.rc run.hmP2 (radX₀ φ) (radY₀ φ) radG1 radG2 (run.bX0 φ)
      (run.bY0 φ) (run.hbX0 φ) (run.hbY0 φ)) :
    PlanarStripExtract T hR arcChoice hn hs hN hc_room (P_paths φ) (radX₀ φ) (radY₀ φ) radG1
      radG2 (Fin.append (radX₀ φ) (radY₀ φ)) [] where
  rc := run.rc
  bR := Fin.append (run.bX0 φ) (run.bY0 φ)
  hbR r := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · simp only [Fin.append_left]
      exact Nat.lt_of_succ_lt (run.hbX0 φ i)
    · simp only [Fin.append_right]
      exact Nat.lt_of_succ_lt (run.hbY0 φ i)
  hbR_Ω r := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · simp only [Fin.append_left]
      exact run.hbX0_Ω φ i
    · simp only [Fin.append_right]
      exact run.hbY0_Ω φ i
  hbR_Cg r := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · simp only [Fin.append_left]
      exact run.hbX0_Cg φ i
    · simp only [Fin.append_right]
      exact run.hbY0_Cg φ i
  bX0 := run.bX0 φ
  bY0 := run.bY0 φ
  hbX0 := run.hbX0 φ
  hbY0 := run.hbY0 φ
  hbX0_Ω := run.hbX0_Ω φ
  hbY0_Ω := run.hbY0_Ω φ
  hbX0_Cg := run.hbX0_Cg φ
  hbY0_Cg := run.hbY0_Cg φ
  hcrop_P := run.hcrop_P φ
  rot_g := rot
  lo_g := lo
  hi_g := hi
  hhi_g := hhi
  hcont_g := hcont
  x0_v := (radX₀ φ ⟨0, run.hmP_pos⟩).verts[run.bX0 φ ⟨0, run.hmP_pos⟩]'(Nat.lt_of_succ_lt
    (run.hbX0 φ ⟨0, run.hmP_pos⟩))
  hmP_pos := run.hmP_pos
  hx0_v := rfl
  X_g := letterPlanarX run.rc run.hmP2 (radX₀ φ) (run.bX0 φ) (run.hbX0 φ)
  Y_g := letterPlanarY run.rc run.hmP2 (radX₀ φ) (radY₀ φ) (run.bX0 φ) (run.bY0 φ) (run.hbX0 φ)
    (run.hbY0 φ)
  hXg_eq := rfl
  hYg_eq := rfl
  hidx_xy := hord.2.1
  hY_seg := hord.2.2.2.1
  hXY_sub_LΩ := hord.2.2.2.2.2.1
  Z_g := run.Z_g
  sel := run.sel φ
  hsel_mono := run.hsel_mono φ
  st := run.st φ
  hZg_card := run.hZg_card
  hZg_props := run.hZg_props
  hst_paths := run.hst_paths φ
  hst_orig := run.hst_orig φ
  hst_disj := run.hst_disj φ
  hst_proper := run.hst_proper φ
  hX'_sub_X := run.hX'_sub φ
  hY'_sub_Y := run.hY'_sub φ
  gA j := j.elim0
  gB j := j.elim0
  gSub j := j.elim0
  hgLen j := j.elim0
  hgPref j := j.elim0
  hgSuff j := j.elim0
  hgSub_p j := j.elim0
  hgSub_push j := j.elim0
  hgA_out j := j.elim0
  hgB_out j := j.elim0
  hguards_miss_st j := j.elim0

set_option maxHeartbeats 2000000 in
/-- **The two rectangles of a handle, from given rectangle data of its families**. `pA` and `pB` are
`PlanarRectPrep` for the two families, read as planar strips (`letterHandleStrip`): the
rectangle of each family, the split of `Ω_g` into four pieces around it, and the facts on its
radial paths. The boundaries of `B` lie in the gaps of `A`, since the radial paths of `B` meet `Ω_g`
there, and they miss the first point of `A` since the boundaries of the two families are disjoint.
So `letter_eight_split` gives the eight pieces. A gap radial path meets `Ω_g` in the second gap of
both families, hence in the last piece. The rectangles of the result are those of `pA` and `pB`. It
is private while `PlanarRectPrep` is private. -/
private theorem letterHandle_prep_of (hCyl : R.IsCylindrical)
    (hX_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ φ i))
    (hY_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ φ i))
    (run : LetterHandleRun T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (pA : PlanarRectPrep T hR arcChoice hn hs hN hc_room (P_paths 0) (radX₀ 0) (radY₀ 0)
      (radX₀ 1) (letterHG2A radY₀ radG) (Fin.append (radX₀ 0) (radY₀ 0)) []
      (letterHandleStrip run 0 (radX₀ 1) (letterHG2A radY₀ radG) run.rotA run.loA run.hiA
        run.hhiA run.hcontA run.hordA))
    (pB : PlanarRectPrep T hR arcChoice hn hs hN hc_room (P_paths 1) (radX₀ 1) (radY₀ 1)
      (letterHG1B radY₀) (letterHG2B radX₀ radG) (Fin.append (radX₀ 1) (radY₀ 1)) []
      (letterHandleStrip run 1 (letterHG1B radY₀) (letterHG2B radX₀ radG) run.rotB run.loB
        run.hiB run.hhiB run.hcontB run.hordB)) :
    ∃ prep : LetterHandlePrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG
      run.toLetterHandleExtract, prep.rect 0 = pA.rect ∧ prep.rect 1 = pB.rect := by
  classical
  -- The ends of the paths of `B` lie on its radial paths and on `Ω_g`.
  have hB_x : ∀ k : Fin (8 * n),
      run.rc.emb.vEmb ((run.st 1).rails k).first ∈ (radX₀ 1 (run.sel 1 k)).verts ∧
        run.rc.emb.vEmb ((run.st 1).rails k).first ∈ run.rc.Ω_g := fun k => by
    rw [letterHandle_rail_first run.toLetterHandleExtract 1 k]
    exact ⟨List.getElem_mem _, run.hbX0_Ω 1 _⟩
  have hB_y : ∀ k : Fin (8 * n),
      run.rc.emb.vEmb ((run.st 1).rails k).last ∈ (radY₀ 1 (run.sel 1 k)).verts ∧
        run.rc.emb.vEmb ((run.st 1).rails k).last ∈ run.rc.Ω_g := fun k => by
    rw [letterHandle_rail_last run.toLetterHandleExtract 1 k]
    exact ⟨List.getElem_mem _, run.hbY0_Ω 1 _⟩
  -- So the ends of the boundaries of `B` lie in the gaps of `A`.
  have hx1 : run.rc.emb.vEmb pB.rect.x1 ∈ pA.inG1 := by
    rw [pB.rect.hx1]
    exact pA.hG1_mem_inG1 (run.sel 1 ⟨1, by wr_omega⟩) _ (hB_x _).1 (hB_x _).2
  have hxR : run.rc.emb.vEmb pB.rect.xR ∈ pA.inG1 := by
    rw [pB.rect.hxR]
    exact pA.hG1_mem_inG1 (run.sel 1 ⟨8 * n - 2, by wr_omega⟩) _ (hB_x _).1 (hB_x _).2
  have hyR : run.rc.emb.vEmb pB.rect.yR ∈ pA.inG2 := by
    rw [pB.rect.hyR]
    refine pA.hG2_mem_inG2 (Fin.castAdd g (Fin.rev (run.sel 1 ⟨8 * n - 2, by wr_omega⟩))) _ ?_
      (hB_y _).2
    simp only [letterHG2A, Fin.append_left, Fin.rev_rev]
    exact (hB_y _).1
  have hy1 : run.rc.emb.vEmb pB.rect.y1 ∈ pA.inG2 := by
    rw [pB.rect.hy1]
    refine pA.hG2_mem_inG2 (Fin.castAdd g (Fin.rev (run.sel 1 ⟨1, by wr_omega⟩))) _ ?_ (hB_y _).2
    simp only [letterHG2A, Fin.append_left, Fin.rev_rev]
    exact (hB_y _).1
  -- The first point of `A` is in no boundary of `B`, since the boundaries are disjoint.
  have hmap : ∀ (a b : ℕ) (l : List ℕ), [run.rc.emb.vEmb a] ++ l.map run.rc.emb.vEmb ++
      [run.rc.emb.vEmb b] = ([a] ++ l ++ [b]).map run.rc.emb.vEmb := by
    intros
    simp
  have hA_x1 : pA.rect.x1 ∈ (letterPlanarX run.rc run.hmP2 (radX₀ 0) (run.bX0 0)
      (run.hbX0 0)).map run.rc.vInv ∨ pA.rect.x1 ∈ (letterPlanarY run.rc run.hmP2 (radX₀ 0)
        (radY₀ 0) (run.bX0 0) (run.bY0 0) (run.hbX0 0) (run.hbY0 0)).map run.rc.vInv :=
    Or.inl ((run.hX'_sub 0).subset (letter_rect_X_mem pA.rect (by simp)))
  have hne := fun {u' : ℕ} => letter_vEmb_ne_of_banks run.rc
    (letterPlanarX_mem run.rc run.hmP2 (radX₀ 0) (run.bX0 0) (run.hbX0 0))
    (letterPlanarY_mem run.rc run.hmP2 (radX₀ 0) (radY₀ 0) (run.bX0 0) (run.bY0 0) (run.hbX0 0)
      (run.hbY0 0))
    (letterPlanarX_mem run.rc run.hmP2 (radX₀ 1) (run.bX0 1) (run.hbX0 1))
    (letterPlanarY_mem run.rc run.hmP2 (radX₀ 1) (radY₀ 1) (run.bX0 1) (run.bY0 1) (run.hbX0 1)
      (run.hbY0 1)) run.hbanks hA_x1 (u' := u')
  have hnX : run.rc.emb.vEmb pA.rect.x1 ∉ [run.rc.emb.vEmb pB.rect.x1] ++
      pB.rect.inX.map run.rc.emb.vEmb ++ [run.rc.emb.vEmb pB.rect.xR] := by
    rw [hmap]
    intro h
    obtain ⟨u', hu', heq⟩ := List.mem_map.mp h
    exact hne (Or.inl ((run.hX'_sub 1).subset (letter_rect_X_mem pB.rect hu'))) heq.symm
  have hnY : run.rc.emb.vEmb pA.rect.x1 ∉ [run.rc.emb.vEmb pB.rect.yR] ++
      pB.rect.inY.map run.rc.emb.vEmb ++ [run.rc.emb.vEmb pB.rect.y1] := by
    rw [hmap]
    intro h
    obtain ⟨u', hu', heq⟩ := List.mem_map.mp h
    exact hne (Or.inr ((run.hY'_sub 1).subset (letter_rect_Y_mem pB.rect hu'))) heq.symm
  obtain ⟨G1, G2, G3, G4, hrot8, hG4⟩ :=
    letter_eight_split run.rc.hΩ_nd pA.hrot pB.hrot hx1 hxR hyR hy1 hnX hnY
  exact ⟨{
    rect := fun φ => Fin.cases (motive := fun φ => RetainedRectData run.rc.S_g run.Z_g (8 * n)
      (bandStep_8n_ge4 hn) (run.st φ)) pA.rect (fun i => Fin.cases (motive := fun i : Fin 1 =>
        RetainedRectData run.rc.S_g run.Z_g (8 * n) (bandStep_8n_ge4 hn) (run.st i.succ))
          pB.rect (fun j => j.elim0) i) φ
    inG1 := G1
    inG2 := G2
    inG3 := G3
    inG4 := G4
    shift := pA.shift
    hrot := hrot8
    hG_mem_inG4 := fun j v hv hvΩ => hG4 v
      (pA.hG2_mem_inG2 (Fin.natAdd mP j) v (by simp only [letterHG2A, Fin.append_right]; exact hv)
        hvΩ)
      (pB.hG2_mem_inG2 (Fin.castAdd mP j) v (by simp only [letterHG2B, Fin.append_left]; exact hv)
        hvΩ)
    hZ1_card := pA.hZ1_card
    hZ1_sub := pA.hZ1_sub
    hZ1_miss_Og := pA.hZ1_miss_Og
    hZ1_miss_rpen := pA.hZ1_miss_rpen
    hbx_Ω_inX := Fin.forall_fin_two.mpr ⟨pA.hbx_Ω_inX, pB.hbx_Ω_inX⟩
    hby_Ω_inY := Fin.forall_fin_two.mpr ⟨pA.hby_Ω_inY, pB.hby_Ω_inY⟩
    hfull_verts := Fin.forall_fin_two.mpr ⟨pA.hfull_verts, pB.hfull_verts⟩
    hbx_disj_self := Fin.forall_fin_two.mpr ⟨pA.hbx_disj_self, pB.hbx_disj_self⟩
    hby_disj_self := Fin.forall_fin_two.mpr ⟨pA.hby_disj_self, pB.hby_disj_self⟩
    hbx_E := Fin.forall_fin_two.mpr ⟨pA.hbx_E, pB.hbx_E⟩
    hby_E := Fin.forall_fin_two.mpr ⟨pA.hby_E, pB.hby_E⟩
    hrad_noZ_X := fun φ k => rad_prefix_miss_Z1 T hR hCyl arcChoice hs hN
      (Fin.mk_lt_mk.mpr (by simp [Wall.lemma106L]; wr_omega)) (fun z hz => (pA.hZ1_miss_rpen z hz).2)
      (hX_orth φ (run.sel φ k)) (Nat.lt_of_succ_lt (run.hbX0 φ (run.sel φ k)))
      (run.hbX0_Cg φ (run.sel φ k))
    hrad_noZ_Y := fun φ k => rad_prefix_miss_Z1 T hR hCyl arcChoice hs hN
      (Fin.mk_lt_mk.mpr (by simp [Wall.lemma106L]; wr_omega)) (fun z hz => (pA.hZ1_miss_rpen z hz).2)
      (hY_orth φ (run.sel φ k)) (Nat.lt_of_succ_lt (run.hbY0 φ (run.sel φ k)))
      (run.hbY0_Cg φ (run.sel φ k))
    hfull_miss_Z1 := Fin.forall_fin_two.mpr ⟨pA.hfull_miss_Z1, pB.hfull_miss_Z1⟩
    hmid_verts_or := Fin.forall_fin_two.mpr ⟨pA.hmid_verts_or, pB.hmid_verts_or⟩ }, rfl, rfl⟩

/-- **The two rectangles of a handle exist**. `planarBand_rectPrep`
gives, for each family, its rectangle, the split of `Ω_g` into four pieces around it, and the
facts on its radial paths. Then `letterHandle_prep_of` puts the two families together. -/
theorem letterHandle_prep (hCyl : R.IsCylindrical)
    (hX_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ φ i))
    (hY_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ φ i))
    (hAll_disj : ∀ a b : Fin (letterHandleAll radX₀ radY₀ radG).length, a ≠ b →
      Disjoint {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[a].verts}
        {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[b].verts})
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_in_crop : ∀ φ (i : Fin mP), P_paths φ i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ φ i ∧ R_crop b = radY₀ φ i ∧
        (P_paths φ i).first = (radX₀ φ i).first ∧ (P_paths φ i).last = (radY₀ φ i).first)
    (hP_disj : ∀ φ ψ (i j : Fin mP), (φ ≠ ψ ∨ i ≠ j) →
      Disjoint {v | v ∈ (P_paths φ i).verts} {v | v ∈ (P_paths ψ j).verts})
    (run : LetterHandleRun T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG) :
    Nonempty (LetterHandlePrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG
      run.toLetterHandleExtract) := by
  classical
  -- The radial paths of the restriction of family `φ`: its `X` radial paths, then its `Y` radial
  -- paths.
  have hR_orth : ∀ φ (r : Fin (mP + mP)), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C
        (Fin.append (radX₀ φ) (radY₀ φ) r) := by
    intro φ r
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · rw [Fin.append_left]
      exact hX_orth φ i
    · rw [Fin.append_right]
      exact hY_orth φ i
  have hP_in : ∀ φ (i : Fin mP), P_paths φ i ∈ L_crop ∧
      ∃ a b : Fin (mP + mP), a ≠ b ∧ Fin.append (radX₀ φ) (radY₀ φ) a = radX₀ φ i ∧
        Fin.append (radX₀ φ) (radY₀ φ) b = radY₀ φ i ∧
        (P_paths φ i).first = (radX₀ φ i).first ∧ (P_paths φ i).last = (radY₀ φ i).first := by
    intro φ i
    obtain ⟨hmem, -, -, -, -, -, hf, hl⟩ := hP_in_crop φ i
    refine ⟨hmem, Fin.castAdd mP i, Fin.natAdd mP i, ?_, Fin.append_left _ _ _,
      Fin.append_right _ _ _, hf, hl⟩
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    wr_omega
  have hAll_disjA := letter_disj_of_eq (letterHandle_allA_eq radX₀ radY₀ radG) hAll_disj
  have hAll_disjB := letter_disj_of_eq (letterHandle_allB_eq radX₀ radY₀ radG)
    (letter_disj_rotate hAll_disj mP)
  obtain ⟨pA⟩ := planarBand_rectPrep T hR hCyl arcChoice hn hs hN hc_room (P_paths 0) (radX₀ 0)
    (radY₀ 0) (radX₀ 1) (letterHG2A radY₀ radG) (hX_orth 0) (hY_orth 0) hAll_disjA L_crop
    (Fin.append (radX₀ 0) (radY₀ 0)) hL_path (hR_orth 0) (hP_in 0)
    (fun i j h => hP_disj 0 0 i j (Or.inr h)) [] (fun q hq => by simp at hq)
    (fun q hq => by simp at hq)
    (letterHandleStrip run 0 (radX₀ 1) (letterHG2A radY₀ radG) run.rotA run.loA run.hiA
      run.hhiA run.hcontA run.hordA)
  obtain ⟨pB⟩ := planarBand_rectPrep T hR hCyl arcChoice hn hs hN hc_room (P_paths 1) (radX₀ 1)
    (radY₀ 1) (letterHG1B radY₀) (letterHG2B radX₀ radG) (hX_orth 1) (hY_orth 1) hAll_disjB
    L_crop (Fin.append (radX₀ 1) (radY₀ 1)) hL_path (hR_orth 1) (hP_in 1)
    (fun i j h => hP_disj 1 1 i j (Or.inr h)) [] (fun q hq => by simp at hq)
    (fun q hq => by simp at hq)
    (letterHandleStrip run 1 (letterHG1B radY₀) (letterHG2B radX₀ radG) run.rotB run.loB
      run.hiB run.hhiB run.hcontB run.hordB)
  obtain ⟨prep, -⟩ := letterHandle_prep_of hCyl hX_orth hY_orth run pA pB
  exact ⟨prep⟩

end Rect


end

end MinorDecomp
