module

public import MinorDecomp.Nest.Lemma107LetterCrossContact
import MinorDecomp.Wram.FastArithHook

/-!
# The boundaries of a crosscap band on `Ω_g`

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) keeps a rectangle of the strip
of a crosscap family. Turned by `shift`, the labels `Ω_g` of the hole read: the `X` boundary from
path `1` to path `8n - 2`, the first gap, the `Y` boundary from path `1` to path `8n - 2`, the
second gap (`Ωc_eq`). The cap of the rectangle reads the `X` boundary, the right side (path
`8n - 2`), the `Y` boundary backwards, and the left side (path `1`) (`cap_labs`).

The chords of the child sphere end at points of the boundaries: the restriction points of the two
paths `a*` and `b*` of the extra level, and the first contacts of their radial paths with `Ω_g`.
Here we show that these points lie on the right boundaries (`mem_inX`, `mem_inY`), and that the
points of an earlier path come first along each boundary (`X_order`, `Y_order`). The order comes
from the order of the radial paths along the cycle `C_g` (the field `hcont_g` of the restriction):
the hole lists the labels of `C_g` in the same cyclic order (`Ωc_between`).
-/

namespace MinorDecomp

@[expose] public section

/-- The extra level `3n + 2`: its cycle bounds the child sphere. -/
def letterEx (n : ℕ) : Fin (3 * n + 3) := ⟨3 * n + 2, by wr_omega⟩

/-- **Order in a list from order in a cyclic superlist.** Let `xs` be a cyclic sublist of a list
`L` without repeats. If `a`, `b`, `d` come in this order in `L`, and `a` comes before `d` in `xs`,
then `b` comes between them in `xs`. -/
theorem letterBetween_of_cyclicSublist {xs L : List ℕ} (hL : L.Nodup) (h : CyclicSublist xs L)
    {a b d : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) (hd : d ∈ xs)
    (hab : L.idxOf a < L.idxOf b) (hbd : L.idxOf b < L.idxOf d)
    (had : xs.idxOf a < xs.idxOf d) : xs.idxOf a < xs.idxOf b ∧ xs.idxOf b < xs.idxOf d := by
  have hcb := (CyclicSublist.cyclicBetween_iff hL h ha hd hb).mpr (by
    unfold CyclicBetween
    rw [ite_eq_left_iff.mpr (fun h => absurd (lt_trans hab hbd) h)]
    exact ⟨hab, hbd⟩)
  unfold CyclicBetween at hcb
  simpa only [had, ↓reduceIte] using hcb

/-- In a list `A ++ B` without repeats, a member of `A` comes before a member of `B`. -/
theorem letterIdxOf_append_lt {A B : List ℕ} (hnd : (A ++ B).Nodup) {a b : ℕ} (ha : a ∈ A)
    (hb : b ∈ B) : (A ++ B).idxOf a < (A ++ B).idxOf b := by
  rw [List.idxOf_append_of_mem ha]
  have hbA : b ∉ A := fun h => (List.nodup_append.mp hnd).2.2 b h b hb rfl
  rw [List.idxOf_append_of_notMem hbA]
  have := List.idxOf_lt_length_iff.mpr ha
  wr_omega

/-- In a list `A ++ B`, a member of `A` keeps its place. -/
theorem letterIdxOf_append_left {A B : List ℕ} {a : ℕ} (ha : a ∈ A) :
    (A ++ B).idxOf a = A.idxOf a :=
  List.idxOf_append_of_mem ha

section AllRad

variable {mP g1 g2 : ℕ} {radX₀ radY₀ : Fin mP → Path} {radG1 : Fin g1 → Path}
  {radG2 : Fin g2 → Path}

theorem letterAllRad_X (i : Fin mP) :
    (List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2)[i.1]'(by
      simp; wr_omega) = radX₀ i := by
  rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
    List.getElem_append_left (by simp), List.getElem_ofFn]

theorem letterAllRad_Y (i : Fin mP) :
    (List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2)[mP + g1 + i.1]'(by
      simp; wr_omega) = radY₀ i := by
  rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp),
    List.getElem_ofFn]
  simp

theorem letterAllRad_G2 (j : Fin g2) :
    (List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
      List.ofFn radG2)[mP + g1 + mP + j.1]'(by simp; wr_omega) = radG2 j := by
  rw [List.getElem_append_right (by simp; wr_omega)]
  simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
  congr 1
  exact Fin.ext (by simp)

end AllRad

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-! ## The radial paths and their points -/

/-- The restriction cycle `C_g`. -/
def gR (_ : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2) :
    Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩

/-- The `X` radial path of path `k`. -/
def radX (k : Fin (8 * n)) : Path := radX₀ (su.ext.sel k)

/-- The `Y` radial path of path `k`. -/
def radY (k : Fin (8 * n)) : Path := radY₀ (su.ext.sel k)

/-- The first contact of `radX k` with `Ω_g`. -/
def fX (k : Fin (8 * n)) : ℕ := letterFirst su.ext.rc.Ω_g (su.radX k)

/-- The first contact of `radY k` with `Ω_g`. -/
def fY (k : Fin (8 * n)) : ℕ := letterFirst su.ext.rc.Ω_g (su.radY k)

theorem fX_lt (k : Fin (8 * n)) : su.fX k < (su.radX k).verts.length :=
  (letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel k))).1

theorem fY_lt (k : Fin (8 * n)) : su.fY k < (su.radY k).verts.length :=
  (letterFirst_spec su.ext.rc su.hCyl (su.hY_orth (su.ext.sel k))).1

/-- The restriction point of path `k` on the `X` boundary. -/
def cX (k : Fin (8 * n)) : ℕ :=
  (su.radX k).verts[su.ext.bX0 (su.ext.sel k)]'(Nat.lt_of_succ_lt (su.ext.hbX0 _))

/-- The restriction point of path `k` on the `Y` boundary. -/
def cY (k : Fin (8 * n)) : ℕ :=
  (su.radY k).verts[su.ext.bY0 (su.ext.sel k)]'(Nat.lt_of_succ_lt (su.ext.hbY0 _))

/-- The first contact of `radX k` with `Ω_g`, as a vertex. -/
def wX (k : Fin (8 * n)) : ℕ := (su.radX k).verts[su.fX k]'(su.fX_lt k)

/-- The first contact of `radY k` with `Ω_g`, as a vertex. -/
def wY (k : Fin (8 * n)) : ℕ := (su.radY k).verts[su.fY k]'(su.fY_lt k)

/-- The first contact comes at or before the restriction point. -/
theorem fX_le (k : Fin (8 * n)) : su.fX k ≤ su.ext.bX0 (su.ext.sel k) :=
  letterFirst_le su.ext.rc _ (su.ext.hbX0_Ω _)

theorem fY_le (k : Fin (8 * n)) : su.fY k ≤ su.ext.bY0 (su.ext.sel k) :=
  letterFirst_le su.ext.rc _ (su.ext.hbY0_Ω _)

theorem cX_Ω (k : Fin (8 * n)) : su.cX k ∈ su.ext.rc.Ω_g := su.ext.hbX0_Ω _

theorem cY_Ω (k : Fin (8 * n)) : su.cY k ∈ su.ext.rc.Ω_g := su.ext.hbY0_Ω _

theorem wX_Ω (k : Fin (8 * n)) : su.wX k ∈ su.ext.rc.Ω_g :=
  (letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel k))).2.1

theorem wY_Ω (k : Fin (8 * n)) : su.wY k ∈ su.ext.rc.Ω_g :=
  (letterFirst_spec su.ext.rc su.hCyl (su.hY_orth (su.ext.sel k))).2.1

/-- The restriction point is the start of the path, pushed to `S`. -/
theorem cX_rail (k : Fin (8 * n)) : su.cX k = su.ext.rc.emb.vEmb (su.ext.st.rails k).first := by
  rw [(su.ext.hst_orig k).2.1]
  exact (su.ext.hcrop_P (su.ext.sel k)).2.2.2.2.2.1.symm

/-- The `Y` restriction point is the end of the path, pushed to `S`. -/
theorem cY_rail (k : Fin (8 * n)) : su.cY k = su.ext.rc.emb.vEmb (su.ext.st.rails k).last := by
  rw [(su.ext.hst_orig k).2.2]
  exact (su.ext.hcrop_P (su.ext.sel k)).2.2.2.2.2.2.1.symm

/-- Points of `radX k` up to the restriction point. -/
theorem cX_mem_pre (k : Fin (8 * n)) :
    su.cX k ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts :=
  (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr
    ⟨_, Nat.zero_le _, le_refl _, _, rfl⟩

theorem cY_mem_pre (k : Fin (8 * n)) :
    su.cY k ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts :=
  (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mpr
    ⟨_, Nat.zero_le _, le_refl _, _, rfl⟩

theorem wX_mem_pre (k : Fin (8 * n)) :
    su.wX k ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts :=
  (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr
    ⟨_, Nat.zero_le _, su.fX_le k, _, rfl⟩

theorem wY_mem_pre (k : Fin (8 * n)) :
    su.wY k ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts :=
  (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mpr
    ⟨_, Nat.zero_le _, su.fY_le k, _, rfl⟩

/-! ## The radial paths are disjoint -/

include su in
/-- Two radial paths at different places of the crosscap order are disjoint. -/
theorem allRad_disj (a b : ℕ) (ha : a < mP + g1 + mP + g2) (hb : b < mP + g1 + mP + g2)
    (hab : a ≠ b) :
    Disjoint
      {v | v ∈ ((List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
        List.ofFn radG2)[a]'(by simp; wr_omega)).verts}
      {v | v ∈ ((List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
        List.ofFn radG2)[b]'(by simp; wr_omega)).verts} :=
  su.hAll_disj ⟨a, by simp; wr_omega⟩ ⟨b, by simp; wr_omega⟩ fun h => hab (congrArg Fin.val h)

include su in
theorem disj_XY (i j : Fin mP) :
    Disjoint {v | v ∈ (radX₀ i).verts} {v | v ∈ (radY₀ j).verts} := by
  have h := su.allRad_disj i.1 (mP + g1 + j.1) (by wr_omega) (by wr_omega) (by wr_omega)
  rwa [letterAllRad_X, letterAllRad_Y] at h

include su in
theorem disj_XX {i j : Fin mP} (hij : i ≠ j) :
    Disjoint {v | v ∈ (radX₀ i).verts} {v | v ∈ (radX₀ j).verts} := by
  have h := su.allRad_disj i.1 j.1 (by wr_omega) (by wr_omega) (fun h => hij (Fin.ext h))
  rwa [letterAllRad_X, letterAllRad_X] at h

include su in
theorem disj_YY {i j : Fin mP} (hij : i ≠ j) :
    Disjoint {v | v ∈ (radY₀ i).verts} {v | v ∈ (radY₀ j).verts} := by
  have h := su.allRad_disj (mP + g1 + i.1) (mP + g1 + j.1) (by wr_omega) (by wr_omega)
    (fun h => hij (Fin.ext (by wr_omega)))
  rwa [letterAllRad_Y, letterAllRad_Y] at h

/-! ## The order of the radial paths along `C_g` -/

/-- The labels of `C_g`, oriented and turned so that the radial paths meet it in order. -/
noncomputable def Lg : List ℕ :=
  (T.orientedVerts hR (hN.grounded su.gR) (hN.avoids_center su.gR)).rotate su.ext.rot_g

theorem Lg_nodup : su.Lg.Nodup := by
  unfold Lg
  rw [List.nodup_rotate, ← T.orientedCycle_verts]
  exact (T.orientedCycle_isCycleIn hR _ _).2.2.1

/-- The place on `C_g` of a contact of radial path `t` lies in the interval of `t`. -/
theorem Lg_pos {t : ℕ} (ht : t < mP + g1 + mP + g2) {v : ℕ}
    (hv : v ∈ ((List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
      List.ofFn radG2)[t]'(by simp; wr_omega)).verts)
    (hC : v ∈ (C su.gR).verts) :
    su.ext.lo_g ⟨t, ht⟩ ≤ su.Lg.idxOf v ∧ su.Lg.idxOf v ≤ su.ext.hi_g ⟨t, ht⟩ := by
  obtain ⟨q, h1, h2, hq, hqv⟩ := (su.ext.hcont_g ⟨t, ht⟩ v).mp ⟨hv, hC⟩
  have hidx : su.Lg.idxOf v = q := by
    rw [← hqv]
    exact List.Nodup.idxOf_getElem su.Lg_nodup q hq
  wr_omega

/-- Contacts of earlier radial paths come earlier on `C_g`. -/
theorem Lg_lt {t t' : ℕ} (ht : t < mP + g1 + mP + g2) (ht' : t' < mP + g1 + mP + g2)
    (htt : t < t') {v v' : ℕ}
    (hv : v ∈ ((List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
      List.ofFn radG2)[t]'(by simp; wr_omega)).verts)
    (hC : v ∈ (C su.gR).verts)
    (hv' : v' ∈ ((List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
      List.ofFn radG2)[t']'(by simp; wr_omega)).verts)
    (hC' : v' ∈ (C su.gR).verts) :
    su.Lg.idxOf v < su.Lg.idxOf v' := by
  have h1 := su.Lg_pos ht hv hC
  have h2 := su.Lg_pos ht' hv' hC'
  have h3 := su.ext.hhi_g ⟨t, ht⟩ ⟨t', ht'⟩ (Fin.mk_lt_mk.mpr htt)
  wr_omega

/-! ## The labels of the hole and of the cap -/

/-- The `X` boundary on `Ω_g`, from path `1` to path `8n - 2`. -/
def Xb : List ℕ :=
  [su.ext.rc.emb.vEmb su.prep.rect.x1] ++ su.prep.rect.inX.map su.ext.rc.emb.vEmb ++
    [su.ext.rc.emb.vEmb su.prep.rect.xR]

/-- The `Y` boundary on `Ω_g`, from path `1` to path `8n - 2`. -/
def Yb : List ℕ :=
  [su.ext.rc.emb.vEmb su.prep.rect.y1] ++ su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb ++
    [su.ext.rc.emb.vEmb su.prep.rect.yR]

/-- The right side of the rectangle: the inner nodes of path `8n - 2`. -/
def Rs : List ℕ := su.prep.rect.inR.map su.ext.rc.emb.vEmb

/-- The left side of the rectangle: the inner nodes of path `1`. -/
def Ls : List ℕ := su.prep.rect.inL.map su.ext.rc.emb.vEmb

/-- The labels of the hole, turned to start at the `X` boundary. -/
def Ωc : List ℕ := su.ext.rc.Ω_g.rotate su.prep.shift

/-- The labels of the cap of the rectangle. -/
def Λ : List ℕ := su.Xb ++ su.Rs ++ su.Yb.reverse ++ su.Ls

theorem Ωc_eq : su.Ωc = su.Xb ++ su.prep.inG1 ++ su.Yb ++ su.prep.inG2 := by
  unfold Ωc Xb Yb
  rw [su.prep.hrot]
  simp only [List.append_assoc]

theorem Ωc_nodup : su.Ωc.Nodup := List.nodup_rotate.mpr su.ext.rc.hΩ_nd

theorem mem_Ωc {v : ℕ} : v ∈ su.Ωc ↔ v ∈ su.ext.rc.Ω_g := List.mem_rotate

theorem Yb_reverse : su.Yb.reverse =
    [su.ext.rc.emb.vEmb su.prep.rect.yR] ++ su.prep.rect.inY.map su.ext.rc.emb.vEmb ++
      [su.ext.rc.emb.vEmb su.prep.rect.y1] := by
  simp [Yb, List.map_reverse]

theorem Λ_eq : su.Λ =
    [su.ext.rc.emb.vEmb su.prep.rect.x1] ++ su.prep.rect.inX.map su.ext.rc.emb.vEmb ++
      [su.ext.rc.emb.vEmb su.prep.rect.xR] ++ su.prep.rect.inR.map su.ext.rc.emb.vEmb ++
      [su.ext.rc.emb.vEmb su.prep.rect.yR] ++ su.prep.rect.inY.map su.ext.rc.emb.vEmb ++
      [su.ext.rc.emb.vEmb su.prep.rect.y1] ++ su.prep.rect.inL.map su.ext.rc.emb.vEmb := by
  rw [Λ, Yb_reverse]
  simp only [Xb, Rs, Ls, List.append_assoc]

theorem Λ_nodup : su.Λ.Nodup := by
  rw [Λ_eq]
  exact (rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.1

/-- The two sides of the rectangle miss `Ω_g`. -/
theorem sides_not_Ω {v : ℕ} (hv : v ∈ su.Rs ∨ v ∈ su.Ls) : v ∉ su.ext.rc.Ω_g :=
  (rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.2.1 v hv

/-- The hole of the refined annulus, turned by `shift`, carries `Ωc`. -/
theorem hole_labs :
    su.msA.M'.toNodeMap.faceLabs (su.msA.M'.faceStep^[su.prep.shift] (letterHole su.ext.rc su.msA))
      = su.Ωc.map some := by
  rw [faceLabs_rotate' (letterAnnulus_props su.ext.rc su.msA).1,
    (letterAnnulus_props su.ext.rc su.msA).2.2.2.2.2.1, ← List.map_rotate]
  rfl

/-- The cap of the refined rectangle carries `Λ`. -/
theorem cap_labs :
    su.msR.M'.toNodeMap.faceLabs (letterCap su.ext.rc su.prep.rect su.msR) = su.Λ.map some := by
  rw [(letterRect_props su.ext.rc su.prep.rect su.msR).2.2.2.2.2, Λ_eq]

/-! ## The points on the boundaries -/

theorem x1_eq : su.ext.rc.emb.vEmb su.prep.rect.x1 = su.cX ⟨1, by wr_omega⟩ := by
  rw [cX_rail, su.prep.rect.hx1]

theorem y1_eq : su.ext.rc.emb.vEmb su.prep.rect.y1 = su.cY ⟨1, by wr_omega⟩ := by
  rw [cY_rail, su.prep.rect.hy1]

theorem xR_eq : su.ext.rc.emb.vEmb su.prep.rect.xR = su.cX ⟨8 * n - 2, by wr_omega⟩ := by
  rw [cX_rail, su.prep.rect.hxR]

theorem yR_eq : su.ext.rc.emb.vEmb su.prep.rect.yR = su.cY ⟨8 * n - 2, by wr_omega⟩ := by
  rw [cY_rail, su.prep.rect.hyR]

/-- A point of `Ω_g` on the `X` radial path of an inner path, up to its restriction point, lies
inside the `X` boundary. -/
theorem mem_inX {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3) {v : ℕ}
    (hv : v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts)
    (hvΩ : v ∈ su.ext.rc.Ω_g) : v ∈ su.prep.rect.inX.map su.ext.rc.emb.vEmb :=
  su.prep.hbx_Ω_inX k hk1 hk2 v hv hvΩ

theorem mem_inY {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3) {v : ℕ}
    (hv : v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts)
    (hvΩ : v ∈ su.ext.rc.Ω_g) : v ∈ su.prep.rect.inY.map su.ext.rc.emb.vEmb :=
  su.prep.hby_Ω_inY k hk1 hk2 v hv hvΩ

/-- A point of `Ω_g` on a radial path up to its restriction point lies on `C_g`. -/
theorem pre_C {v : ℕ} (hvΩ : v ∈ su.ext.rc.Ω_g) : v ∈ (C su.gR).verts :=
  letterΩ_mem_C su.ext.rc hvΩ

theorem pre_mem_X {k : Fin (8 * n)} {v : ℕ}
    (hv : v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts) :
    v ∈ (su.radX k).verts := by
  obtain ⟨q, -, -, hq, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
    (Nat.lt_of_succ_lt (su.ext.hbX0 _)) v).mp hv
  exact List.getElem_mem _

theorem pre_mem_Y {k : Fin (8 * n)} {v : ℕ}
    (hv : v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts) :
    v ∈ (su.radY k).verts := by
  obtain ⟨q, -, -, hq, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
    (Nat.lt_of_succ_lt (su.ext.hbY0 _)) v).mp hv
  exact List.getElem_mem _

/-- **The order along the `X` boundary.** Points of `Ω_g` on the `X` radial path of an earlier inner
path, up to its restriction point, come before those of a later inner path. -/
theorem X_order {k k' : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hkk : k < k') (hk2 : k'.1 ≤ 8 * n - 3)
    {v v' : ℕ} (hv : v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts)
    (hvΩ : v ∈ su.ext.rc.Ω_g)
    (hv' : v' ∈ ((su.radX k').subpath 0 (su.ext.bX0 (su.ext.sel k'))).verts)
    (hvΩ' : v' ∈ su.ext.rc.Ω_g) : su.Xb.idxOf v < su.Xb.idxOf v' := by
  have hk'1 : 2 ≤ k'.1 := le_trans hk1 (le_of_lt hkk)
  have hk2' : k.1 ≤ 8 * n - 3 := le_trans (le_of_lt hkk) hk2
  have hvX : v ∈ su.Xb := by
    unfold Xb; simp only [List.mem_append]; exact Or.inl (Or.inr (su.mem_inX hk1 hk2' hv hvΩ))
  have hv'X : v' ∈ su.Xb := by
    unfold Xb; simp only [List.mem_append]; exact Or.inl (Or.inr (su.mem_inX hk'1 hk2 hv' hvΩ'))
  -- The anchor: the `Y` restriction point of path `1`.
  wr_set d := su.cY ⟨1, by wr_omega⟩ with hd
  have hdY : d ∈ su.Yb := by rw [hd, ← y1_eq]; simp [Yb]
  have hnd := su.Ωc_nodup
  rw [Ωc_eq] at hnd
  have hΩc_v : su.Ωc.idxOf v = su.Xb.idxOf v := by
    rw [Ωc_eq, List.append_assoc, List.append_assoc, letterIdxOf_append_left hvX]
  have hΩc_v' : su.Ωc.idxOf v' = su.Xb.idxOf v' := by
    rw [Ωc_eq, List.append_assoc, List.append_assoc, letterIdxOf_append_left hv'X]
  have hvd : su.Ωc.idxOf v < su.Ωc.idxOf d := by
    rw [Ωc_eq, List.append_assoc, List.append_assoc]
    rw [List.append_assoc, List.append_assoc] at hnd
    exact letterIdxOf_append_lt hnd hvX (by simp [hdY])
  have hcyc : CyclicSublist su.Ωc su.Lg :=
    (su.ext.rc.hΩ_cyc.to_rotate su.ext.rot_g).rotate su.prep.shift
  have hsel := su.ext.hsel_mono hkk
  have hd_mem : d ∈ (radY₀ (su.ext.sel ⟨1, by wr_omega⟩)).verts := List.getElem_mem _
  have hdΩ : d ∈ su.ext.rc.Ω_g := su.cY_Ω _
  have h1 : su.Lg.idxOf v < su.Lg.idxOf v' :=
    su.Lg_lt (t := (su.ext.sel k).1) (t' := (su.ext.sel k').1) (by wr_omega) (by wr_omega) hsel
      (by rw [letterAllRad_X]; exact su.pre_mem_X hv) (su.pre_C hvΩ)
      (by rw [letterAllRad_X]; exact su.pre_mem_X hv') (su.pre_C hvΩ')
  have h2 : su.Lg.idxOf v' < su.Lg.idxOf d :=
    su.Lg_lt (t := (su.ext.sel k').1) (t' := mP + g1 + (su.ext.sel ⟨1, by wr_omega⟩).1)
      (by wr_omega) (by wr_omega) (by wr_omega) (by rw [letterAllRad_X]; exact su.pre_mem_X hv')
      (su.pre_C hvΩ') (by rw [letterAllRad_Y]; exact hd_mem) (su.pre_C hdΩ)
  have := letterBetween_of_cyclicSublist su.Lg_nodup hcyc (su.mem_Ωc.mpr hvΩ)
    (su.mem_Ωc.mpr hvΩ') (su.mem_Ωc.mpr hdΩ) h1 h2 hvd
  wr_omega

/-- **The order along the `Y` boundary.** Points of `Ω_g` on the `Y` radial path of an earlier inner
path, up to its restriction point, come before those of a later inner path. -/
theorem Y_order {k k' : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hkk : k < k') (hk2 : k'.1 ≤ 8 * n - 3)
    {v v' : ℕ} (hv : v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts)
    (hvΩ : v ∈ su.ext.rc.Ω_g)
    (hv' : v' ∈ ((su.radY k').subpath 0 (su.ext.bY0 (su.ext.sel k'))).verts)
    (hvΩ' : v' ∈ su.ext.rc.Ω_g) : su.Yb.idxOf v < su.Yb.idxOf v' := by
  have hk'1 : 2 ≤ k'.1 := le_trans hk1 (le_of_lt hkk)
  have hk2' : k.1 ≤ 8 * n - 3 := le_trans (le_of_lt hkk) hk2
  have hvY : v ∈ su.Yb := by
    unfold Yb; simp only [List.mem_append, List.map_reverse, List.mem_reverse]
    exact Or.inl (Or.inr (su.mem_inY hk1 hk2' hv hvΩ))
  have hv'Y : v' ∈ su.Yb := by
    unfold Yb; simp only [List.mem_append, List.map_reverse, List.mem_reverse]
    exact Or.inl (Or.inr (su.mem_inY hk'1 hk2 hv' hvΩ'))
  -- The anchor: the `X` restriction point of path `1`, first in `Ωc`.
  wr_set a := su.cX ⟨1, by wr_omega⟩ with ha
  have haX : a ∈ su.Xb := by rw [ha, ← x1_eq]; simp [Xb]
  have hnd := su.Ωc_nodup
  rw [Ωc_eq] at hnd
  have hnd' : (su.Xb ++ (su.prep.inG1 ++ su.Yb ++ su.prep.inG2)).Nodup := by
    simpa only [List.append_assoc] using hnd
  have hnd2 : ((su.Xb ++ su.prep.inG1) ++ (su.Yb ++ su.prep.inG2)).Nodup := by
    simpa only [List.append_assoc] using hnd
  have hshift : ∀ x ∈ su.Yb, su.Ωc.idxOf x = (su.Xb ++ su.prep.inG1).length + su.Yb.idxOf x := by
    intro x hx
    rw [Ωc_eq, List.append_assoc (su.Xb ++ su.prep.inG1)]
    have hxn : x ∉ su.Xb ++ su.prep.inG1 := fun h =>
      (List.nodup_append.mp hnd2).2.2 x h x (List.mem_append_left _ hx) rfl
    rw [List.idxOf_append_of_notMem hxn, letterIdxOf_append_left hx]
  have hav' : su.Ωc.idxOf a < su.Ωc.idxOf v' := by
    rw [Ωc_eq, List.append_assoc, List.append_assoc]
    exact letterIdxOf_append_lt (by simpa only [List.append_assoc] using hnd) haX
      (by simp [hv'Y])
  have hcyc : CyclicSublist su.Ωc su.Lg :=
    (su.ext.rc.hΩ_cyc.to_rotate su.ext.rot_g).rotate su.prep.shift
  have hsel := su.ext.hsel_mono hkk
  have ha_mem : a ∈ (radX₀ (su.ext.sel ⟨1, by wr_omega⟩)).verts := List.getElem_mem _
  have haΩ : a ∈ su.ext.rc.Ω_g := su.cX_Ω _
  have h1 : su.Lg.idxOf a < su.Lg.idxOf v :=
    su.Lg_lt (t := (su.ext.sel ⟨1, by wr_omega⟩).1) (t' := mP + g1 + (su.ext.sel k).1)
      (by wr_omega) (by wr_omega) (by wr_omega) (by rw [letterAllRad_X]; exact ha_mem) (su.pre_C haΩ)
      (by rw [letterAllRad_Y]; exact su.pre_mem_Y hv) (su.pre_C hvΩ)
  have h2 : su.Lg.idxOf v < su.Lg.idxOf v' :=
    su.Lg_lt (t := mP + g1 + (su.ext.sel k).1) (t' := mP + g1 + (su.ext.sel k').1)
      (by wr_omega) (by wr_omega) (by have : (su.ext.sel k).1 < (su.ext.sel k').1 := hsel; wr_omega)
      (by rw [letterAllRad_Y]; exact su.pre_mem_Y hv)
      (su.pre_C hvΩ) (by rw [letterAllRad_Y]; exact su.pre_mem_Y hv') (su.pre_C hvΩ')
  have := letterBetween_of_cyclicSublist su.Lg_nodup hcyc (su.mem_Ωc.mpr haΩ)
    (su.mem_Ωc.mpr hvΩ) (su.mem_Ωc.mpr hvΩ') h1 h2 hav'
  rw [hshift v hvY, hshift v' hv'Y] at this
  wr_omega

end LetterCrossSetup

end

end MinorDecomp
