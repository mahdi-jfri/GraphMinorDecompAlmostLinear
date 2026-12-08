module

public import MinorDecomp.Nest.Lemma107LetterHandleSetup
public import MinorDecomp.Nest.Lemma107LetterCrossBanks
import MinorDecomp.Wram.FastArithHook

/-!
# The boundaries of a handle band on `Ω_g`

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) keeps one rectangle of the strip
of each family of a handle. Turned by `shift`, the labels `Ω_g` of the hole read: the boundary `X`
of `A` from path `1` to path `8n - 2`, the first gap, the boundary `X` of `B`, the second gap, the
boundary `Y` of `A` from path `8n - 2` to path `1`, the third gap, the boundary `Y` of `B`, the
fourth gap (`Ωc_eq`). The cap of the rectangle of family `φ` reads its boundary `X`, its right side,
its boundary `Y`, and its left side (`cap_labs`). Each boundary is read in the same direction on
`Ω_g` and on its cap.

As for a crosscap (`Nest/Lemma107LetterCrossBanks.lean`), the chords end at the restriction points
of the paths of the extra level and at the first contacts of their radial paths with `Ω_g`. These
points lie on the right boundaries (`mem_inX`, `mem_inY`), and along each boundary they come in the
order of the paths (`X_order`, `Y_order`): forward along a boundary `X`, backwards along a boundary
`Y`.
-/

namespace MinorDecomp

@[expose] public section

section AllRad

variable {mP g : ℕ} {radX₀ radY₀ : Fin 2 → Fin mP → Path} {radG : Fin g → Path}

/-- The `X` radial path `i` of family `φ` is radial `φ mP + i` of `letterHandleAll`. -/
theorem letterHandleAll_X (φ : Fin 2) (i : Fin mP) :
    (letterHandleAll radX₀ radY₀ radG)[φ.1 * mP + i.1]'(by
      rw [letterHandleAll_length]; have := φ.2; have := i.2
      have : φ.1 * mP ≤ 1 * mP := Nat.mul_le_mul_right mP (by wr_omega)
      wr_omega) = radX₀ φ i := by
  have hi := i.2
  fin_cases φ
  · simp only [letterHandleAll, Fin.zero_eta, Fin.isValue, zero_mul, zero_add]
    rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp)]
    simp
  · simp only [letterHandleAll, Fin.mk_one, Fin.isValue, one_mul]
    rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp

/-- The `Y` radial path `i` of family `φ` is radial `(2 + φ) mP + (mP - 1 - i)` of
`letterHandleAll`: the `Y` radial paths come backwards. -/
theorem letterHandleAll_Y (φ : Fin 2) (i : Fin mP) :
    (letterHandleAll radX₀ radY₀ radG)[(2 + φ.1) * mP + (mP - 1 - i.1)]'(by
      rw [letterHandleAll_length]; have := φ.2; have := i.2
      have : (2 + φ.1) * mP ≤ 3 * mP := Nat.mul_le_mul_right mP (by wr_omega)
      wr_omega) = radY₀ φ i := by
  have hi := i.2
  fin_cases φ
  · simp only [letterHandleAll, Fin.zero_eta, Fin.isValue, add_zero]
    rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_right (by simp; wr_omega)]
    simp only [List.length_append, List.length_ofFn, List.getElem_reverse, List.getElem_ofFn]
    congr 1
    ext
    simp only
    wr_omega
  · simp only [letterHandleAll, Fin.mk_one, Fin.isValue]
    rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
    simp only [List.length_append, List.length_ofFn, List.length_reverse, List.getElem_reverse,
      List.getElem_ofFn]
    congr 1
    ext
    simp only
    wr_omega

/-- The gap radial path `j` is radial `4 mP + j` of `letterHandleAll`. -/
theorem letterHandleAll_G (j : Fin g) :
    (letterHandleAll radX₀ radY₀ radG)[4 * mP + j.1]'(by
      rw [letterHandleAll_length]; wr_omega) = radG j := by
  rw [List.getElem_append_right (by simp; wr_omega)]
  simp only [List.length_append, List.length_ofFn, List.length_reverse, List.getElem_ofFn]
  congr 1
  exact Fin.ext (by simp; wr_omega)

end AllRad

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## The radial paths and their points -/

/-- The restriction cycle `C_g`. -/
def gR (_ : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG) :
    Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩

/-- The `X` radial path of path `k` of family `φ`. -/
def radX (φ : Fin 2) (k : Fin (8 * n)) : Path := radX₀ φ (su.ext.sel φ k)

/-- The `Y` radial path of path `k` of family `φ`. -/
def radY (φ : Fin 2) (k : Fin (8 * n)) : Path := radY₀ φ (su.ext.sel φ k)

/-- The first contact of `radX φ k` with `Ω_g`. -/
def fX (φ : Fin 2) (k : Fin (8 * n)) : ℕ := letterFirst su.ext.rc.Ω_g (su.radX φ k)

/-- The first contact of `radY φ k` with `Ω_g`. -/
def fY (φ : Fin 2) (k : Fin (8 * n)) : ℕ := letterFirst su.ext.rc.Ω_g (su.radY φ k)

theorem fX_lt (φ : Fin 2) (k : Fin (8 * n)) : su.fX φ k < (su.radX φ k).verts.length :=
  (letterFirst_spec su.ext.rc su.hCyl (su.hX_orth φ (su.ext.sel φ k))).1

theorem fY_lt (φ : Fin 2) (k : Fin (8 * n)) : su.fY φ k < (su.radY φ k).verts.length :=
  (letterFirst_spec su.ext.rc su.hCyl (su.hY_orth φ (su.ext.sel φ k))).1

/-- The restriction point of path `k` of family `φ` on its boundary `X`. -/
def cX (φ : Fin 2) (k : Fin (8 * n)) : ℕ :=
  (su.radX φ k).verts[su.ext.bX0 φ (su.ext.sel φ k)]'(Nat.lt_of_succ_lt (su.ext.hbX0 _ _))

/-- The restriction point of path `k` of family `φ` on its boundary `Y`. -/
def cY (φ : Fin 2) (k : Fin (8 * n)) : ℕ :=
  (su.radY φ k).verts[su.ext.bY0 φ (su.ext.sel φ k)]'(Nat.lt_of_succ_lt (su.ext.hbY0 _ _))

/-- The first contact of `radX φ k` with `Ω_g`, as a vertex. -/
def wX (φ : Fin 2) (k : Fin (8 * n)) : ℕ := (su.radX φ k).verts[su.fX φ k]'(su.fX_lt φ k)

/-- The first contact of `radY φ k` with `Ω_g`, as a vertex. -/
def wY (φ : Fin 2) (k : Fin (8 * n)) : ℕ := (su.radY φ k).verts[su.fY φ k]'(su.fY_lt φ k)

/-- The first contact comes at or before the restriction point. -/
theorem fX_le (φ : Fin 2) (k : Fin (8 * n)) : su.fX φ k ≤ su.ext.bX0 φ (su.ext.sel φ k) :=
  letterFirst_le su.ext.rc _ (su.ext.hbX0_Ω _ _)

theorem fY_le (φ : Fin 2) (k : Fin (8 * n)) : su.fY φ k ≤ su.ext.bY0 φ (su.ext.sel φ k) :=
  letterFirst_le su.ext.rc _ (su.ext.hbY0_Ω _ _)

theorem cX_Ω (φ : Fin 2) (k : Fin (8 * n)) : su.cX φ k ∈ su.ext.rc.Ω_g := su.ext.hbX0_Ω _ _

theorem cY_Ω (φ : Fin 2) (k : Fin (8 * n)) : su.cY φ k ∈ su.ext.rc.Ω_g := su.ext.hbY0_Ω _ _

theorem wX_Ω (φ : Fin 2) (k : Fin (8 * n)) : su.wX φ k ∈ su.ext.rc.Ω_g :=
  (letterFirst_spec su.ext.rc su.hCyl (su.hX_orth φ (su.ext.sel φ k))).2.1

theorem wY_Ω (φ : Fin 2) (k : Fin (8 * n)) : su.wY φ k ∈ su.ext.rc.Ω_g :=
  (letterFirst_spec su.ext.rc su.hCyl (su.hY_orth φ (su.ext.sel φ k))).2.1

/-- The restriction point is the start of the path, pushed to `S`. -/
theorem cX_rail (φ : Fin 2) (k : Fin (8 * n)) :
    su.cX φ k = su.ext.rc.emb.vEmb ((su.ext.st φ).rails k).first := by
  rw [(su.ext.hst_orig φ k).2.1]
  exact (su.ext.hcrop_P φ (su.ext.sel φ k)).2.2.2.2.2.1.symm

/-- The `Y` restriction point is the end of the path, pushed to `S`. -/
theorem cY_rail (φ : Fin 2) (k : Fin (8 * n)) :
    su.cY φ k = su.ext.rc.emb.vEmb ((su.ext.st φ).rails k).last := by
  rw [(su.ext.hst_orig φ k).2.2]
  exact (su.ext.hcrop_P φ (su.ext.sel φ k)).2.2.2.2.2.2.1.symm

theorem cX_mem_pre (φ : Fin 2) (k : Fin (8 * n)) :
    su.cX φ k ∈ ((su.radX φ k).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))).verts :=
  (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) _).mpr
    ⟨_, Nat.zero_le _, le_refl _, _, rfl⟩

theorem cY_mem_pre (φ : Fin 2) (k : Fin (8 * n)) :
    su.cY φ k ∈ ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts :=
  (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) _).mpr
    ⟨_, Nat.zero_le _, le_refl _, _, rfl⟩

theorem wX_mem_pre (φ : Fin 2) (k : Fin (8 * n)) :
    su.wX φ k ∈ ((su.radX φ k).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))).verts :=
  (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) _).mpr
    ⟨_, Nat.zero_le _, su.fX_le φ k, _, rfl⟩

theorem wY_mem_pre (φ : Fin 2) (k : Fin (8 * n)) :
    su.wY φ k ∈ ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts :=
  (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) _).mpr
    ⟨_, Nat.zero_le _, su.fY_le φ k, _, rfl⟩

/-! ## The radial paths are disjoint -/

include su in
/-- Two radial paths at different places of the handle order are disjoint. -/
theorem allRad_disj (a b : ℕ) (ha : a < 4 * mP + g) (hb : b < 4 * mP + g) (hab : a ≠ b) :
    Disjoint
      {v | v ∈ ((letterHandleAll radX₀ radY₀ radG)[a]'(by
        rw [letterHandleAll_length]; exact ha)).verts}
      {v | v ∈ ((letterHandleAll radX₀ radY₀ radG)[b]'(by
        rw [letterHandleAll_length]; exact hb)).verts} :=
  su.hAll_disj ⟨a, by rw [letterHandleAll_length]; exact ha⟩
    ⟨b, by rw [letterHandleAll_length]; exact hb⟩ fun h => hab (congrArg Fin.val h)

/-! ## The order of the radial paths along `C_g` -/

/-- The labels of `C_g`, oriented and turned so that the radial paths meet it in order. -/
noncomputable def Lg : List ℕ :=
  (T.orientedVerts hR (hN.grounded su.gR) (hN.avoids_center su.gR)).rotate su.ext.rot_g

theorem Lg_nodup : su.Lg.Nodup := by
  unfold Lg
  rw [List.nodup_rotate, ← T.orientedCycle_verts]
  exact (T.orientedCycle_isCycleIn hR _ _).2.2.1

/-- The place on `C_g` of a contact of radial path `t` lies in the interval of `t`. -/
theorem Lg_pos {t : ℕ} (ht : t < 4 * mP + g) {v : ℕ}
    (hv : v ∈ ((letterHandleAll radX₀ radY₀ radG)[t]'(by
      rw [letterHandleAll_length]; exact ht)).verts)
    (hC : v ∈ (C su.gR).verts) :
    su.ext.lo_g ⟨t, ht⟩ ≤ su.Lg.idxOf v ∧ su.Lg.idxOf v ≤ su.ext.hi_g ⟨t, ht⟩ := by
  obtain ⟨q, h1, h2, hq, hqv⟩ := (su.ext.hcont_g ⟨t, ht⟩ v).mp ⟨hv, hC⟩
  have hidx : su.Lg.idxOf v = q := by
    rw [← hqv]
    exact List.Nodup.idxOf_getElem su.Lg_nodup q hq
  wr_omega

/-- Contacts of earlier radial paths come earlier on `C_g`. -/
theorem Lg_lt {t t' : ℕ} (ht : t < 4 * mP + g) (ht' : t' < 4 * mP + g) (htt : t < t') {v v' : ℕ}
    (hv : v ∈ ((letterHandleAll radX₀ radY₀ radG)[t]'(by
      rw [letterHandleAll_length]; exact ht)).verts)
    (hC : v ∈ (C su.gR).verts)
    (hv' : v' ∈ ((letterHandleAll radX₀ radY₀ radG)[t']'(by
      rw [letterHandleAll_length]; exact ht')).verts)
    (hC' : v' ∈ (C su.gR).verts) :
    su.Lg.idxOf v < su.Lg.idxOf v' := by
  have h1 := su.Lg_pos ht hv hC
  have h2 := su.Lg_pos ht' hv' hC'
  have h3 := su.ext.hhi_g ⟨t, ht⟩ ⟨t', ht'⟩ (Fin.mk_lt_mk.mpr htt)
  wr_omega

/-! ## The labels of the hole and of the caps -/

/-- The boundary `X` of family `φ` on `Ω_g`, from path `1` to path `8n - 2`. -/
def Xb (φ : Fin 2) : List ℕ :=
  [su.ext.rc.emb.vEmb (su.prep.rect φ).x1] ++ (su.prep.rect φ).inX.map su.ext.rc.emb.vEmb ++
    [su.ext.rc.emb.vEmb (su.prep.rect φ).xR]

/-- The boundary `Y` of family `φ` on `Ω_g`, from path `8n - 2` to path `1`. -/
def Yb (φ : Fin 2) : List ℕ :=
  [su.ext.rc.emb.vEmb (su.prep.rect φ).yR] ++ (su.prep.rect φ).inY.map su.ext.rc.emb.vEmb ++
    [su.ext.rc.emb.vEmb (su.prep.rect φ).y1]

/-- The right side of the rectangle of family `φ`: the inner nodes of path `8n - 2`. -/
def Rs (φ : Fin 2) : List ℕ := (su.prep.rect φ).inR.map su.ext.rc.emb.vEmb

/-- The left side of the rectangle of family `φ`: the inner nodes of path `1`. -/
def Ls (φ : Fin 2) : List ℕ := (su.prep.rect φ).inL.map su.ext.rc.emb.vEmb

/-- The labels of the hole, turned to start at the boundary `X` of `A`. -/
def Ωc : List ℕ := su.ext.rc.Ω_g.rotate su.prep.shift

/-- The labels of the cap of the rectangle of family `φ`. -/
def Λ (φ : Fin 2) : List ℕ := su.Xb φ ++ su.Rs φ ++ su.Yb φ ++ su.Ls φ

theorem Ωc_eq : su.Ωc = su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++
    su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4 := by
  unfold Ωc Xb Yb
  rw [su.prep.hrot]
  simp only [List.append_assoc]

theorem Ωc_nodup : su.Ωc.Nodup := List.nodup_rotate.mpr su.ext.rc.hΩ_nd

theorem mem_Ωc {v : ℕ} : v ∈ su.Ωc ↔ v ∈ su.ext.rc.Ω_g := List.mem_rotate

theorem Λ_eq (φ : Fin 2) : su.Λ φ =
    [su.ext.rc.emb.vEmb (su.prep.rect φ).x1] ++ (su.prep.rect φ).inX.map su.ext.rc.emb.vEmb ++
      [su.ext.rc.emb.vEmb (su.prep.rect φ).xR] ++ (su.prep.rect φ).inR.map su.ext.rc.emb.vEmb ++
      [su.ext.rc.emb.vEmb (su.prep.rect φ).yR] ++ (su.prep.rect φ).inY.map su.ext.rc.emb.vEmb ++
      [su.ext.rc.emb.vEmb (su.prep.rect φ).y1] ++
      (su.prep.rect φ).inL.map su.ext.rc.emb.vEmb := by
  simp only [Λ, Xb, Yb, Rs, Ls, List.append_assoc]

theorem Λ_nodup (φ : Fin 2) : (su.Λ φ).Nodup := by
  rw [Λ_eq]
  exact (rectMapLift_props su.ext.rc (su.prep.rect φ)).2.2.2.2.2.2.1

/-- The two sides of a rectangle miss `Ω_g`. -/
theorem sides_not_Ω {φ : Fin 2} {v : ℕ} (hv : v ∈ su.Rs φ ∨ v ∈ su.Ls φ) :
    v ∉ su.ext.rc.Ω_g :=
  (rectMapLift_props su.ext.rc (su.prep.rect φ)).2.2.2.2.2.2.2.1 v hv

/-- The hole of the refined annulus, turned by `shift`, carries `Ωc`. -/
theorem hole_labs :
    su.msA.M'.toNodeMap.faceLabs (su.msA.M'.faceStep^[su.prep.shift] (letterHole su.ext.rc su.msA))
      = su.Ωc.map some := by
  rw [faceLabs_rotate' (letterAnnulus_props su.ext.rc su.msA).1,
    (letterAnnulus_props su.ext.rc su.msA).2.2.2.2.2.1, ← List.map_rotate]
  rfl

/-- The cap of the refined rectangle of family `φ` carries `Λ φ`. -/
theorem cap_labs (φ : Fin 2) :
    (su.msR φ).M'.toNodeMap.faceLabs (letterCap su.ext.rc (su.prep.rect φ) (su.msR φ)) =
      (su.Λ φ).map some := by
  rw [(letterRect_props su.ext.rc (su.prep.rect φ) (su.msR φ)).2.2.2.2.2, Λ_eq]

/-! ## The points on the boundaries -/

theorem x1_eq (φ : Fin 2) : su.ext.rc.emb.vEmb (su.prep.rect φ).x1 = su.cX φ ⟨1, by wr_omega⟩ := by
  rw [cX_rail, (su.prep.rect φ).hx1]

theorem y1_eq (φ : Fin 2) : su.ext.rc.emb.vEmb (su.prep.rect φ).y1 = su.cY φ ⟨1, by wr_omega⟩ := by
  rw [cY_rail, (su.prep.rect φ).hy1]

/-- A point of `Ω_g` on the `X` radial path of an inner path, up to its restriction point, lies
inside the boundary `X`. -/
theorem mem_inX {φ : Fin 2} {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3) {v : ℕ}
    (hv : v ∈ ((su.radX φ k).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))).verts)
    (hvΩ : v ∈ su.ext.rc.Ω_g) : v ∈ (su.prep.rect φ).inX.map su.ext.rc.emb.vEmb :=
  su.prep.hbx_Ω_inX φ k hk1 hk2 v hv hvΩ

theorem mem_inY {φ : Fin 2} {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3) {v : ℕ}
    (hv : v ∈ ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts)
    (hvΩ : v ∈ su.ext.rc.Ω_g) : v ∈ (su.prep.rect φ).inY.map su.ext.rc.emb.vEmb :=
  su.prep.hby_Ω_inY φ k hk1 hk2 v hv hvΩ

/-- A point of `Ω_g` lies on `C_g`. -/
theorem pre_C {v : ℕ} (hvΩ : v ∈ su.ext.rc.Ω_g) : v ∈ (C su.gR).verts :=
  letterΩ_mem_C su.ext.rc hvΩ

theorem pre_mem_X {φ : Fin 2} {k : Fin (8 * n)} {v : ℕ}
    (hv : v ∈ ((su.radX φ k).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))).verts) :
    v ∈ (su.radX φ k).verts := by
  obtain ⟨q, -, -, hq, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
    (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) v).mp hv
  exact List.getElem_mem _

theorem pre_mem_Y {φ : Fin 2} {k : Fin (8 * n)} {v : ℕ}
    (hv : v ∈ ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts) :
    v ∈ (su.radY φ k).verts := by
  obtain ⟨q, -, -, hq, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
    (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) v).mp hv
  exact List.getElem_mem _

/-- The place in `Ωc` of a member of a boundary: the length of what comes before it, plus its place
in the boundary. -/
theorem Ωc_idx_of {A B M : List ℕ} (hΩ : su.Ωc = A ++ B ++ M) {x : ℕ} (hx : x ∈ B) :
    su.Ωc.idxOf x = A.length + B.idxOf x := by
  have hnd := su.Ωc_nodup
  rw [hΩ] at hnd ⊢
  have hnd' : (A ++ (B ++ M)).Nodup := by simpa only [List.append_assoc] using hnd
  have hxA : x ∉ A := fun h => (List.nodup_append.mp hnd').2.2 x h x (List.mem_append_left _ hx) rfl
  rw [List.append_assoc, List.idxOf_append_of_notMem hxA, letterIdxOf_append_left hx]

/-- The boundary `X` of `A` starts `Ωc`. -/
theorem Ωc_split_X0 : su.Ωc = [] ++ su.Xb 0 ++ (su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++
    su.Yb 0 ++ su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4) := by
  rw [Ωc_eq]; simp only [List.nil_append, List.append_assoc]

theorem Ωc_split_X1 : su.Ωc = (su.Xb 0 ++ su.prep.inG1) ++ su.Xb 1 ++ (su.prep.inG2 ++
    su.Yb 0 ++ su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4) := by
  rw [Ωc_eq]; simp only [List.append_assoc]

theorem Ωc_split_Y0 : su.Ωc = (su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2) ++ su.Yb 0 ++
    (su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4) := by
  rw [Ωc_eq]; simp only [List.append_assoc]

theorem Ωc_split_Y1 : su.Ωc = (su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++
    su.prep.inG3) ++ su.Yb 1 ++ su.prep.inG4 := by
  rw [Ωc_eq]

/-- The offset of the boundary `X` of family `φ` in `Ωc`. -/
def offX (φ : Fin 2) : ℕ := if φ = 0 then 0 else (su.Xb 0 ++ su.prep.inG1).length

/-- The offset of the boundary `Y` of family `φ` in `Ωc`. -/
def offY (φ : Fin 2) : ℕ :=
  if φ = 0 then (su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2).length
  else (su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++ su.prep.inG3).length

theorem Ωc_idx_X {φ : Fin 2} {x : ℕ} (hx : x ∈ su.Xb φ) :
    su.Ωc.idxOf x = su.offX φ + (su.Xb φ).idxOf x := by
  fin_cases φ
  · simpa [offX] using su.Ωc_idx_of su.Ωc_split_X0 hx
  · simpa [offX] using su.Ωc_idx_of su.Ωc_split_X1 hx

theorem Ωc_idx_Y {φ : Fin 2} {x : ℕ} (hx : x ∈ su.Yb φ) :
    su.Ωc.idxOf x = su.offY φ + (su.Yb φ).idxOf x := by
  fin_cases φ
  · simpa [offY] using su.Ωc_idx_of su.Ωc_split_Y0 hx
  · simpa [offY] using su.Ωc_idx_of su.Ωc_split_Y1 hx

/-- Members of `Xb 0` come first in `Ωc`, before any member of a boundary `Y`. -/
theorem Ωc_X0_lt_Y {φ : Fin 2} {a v : ℕ} (ha : a ∈ su.Xb 0) (hv : v ∈ su.Yb φ) :
    su.Ωc.idxOf a < su.Ωc.idxOf v := by
  rw [su.Ωc_idx_X ha, su.Ωc_idx_Y hv]
  have h1 := List.idxOf_lt_length_iff.mpr ha
  fin_cases φ <;> simp [offX, offY] <;> wr_omega

/-- Members of a boundary `X` come before members of `Yb 0` in `Ωc`. -/
theorem Ωc_X_lt_Y0 {φ : Fin 2} {v d : ℕ} (hv : v ∈ su.Xb φ) (hd : d ∈ su.Yb 0) :
    su.Ωc.idxOf v < su.Ωc.idxOf d := by
  rw [su.Ωc_idx_X hv, su.Ωc_idx_Y hd]
  have h1 := List.idxOf_lt_length_iff.mpr hv
  fin_cases φ <;> simp [offX, offY] at h1 ⊢ <;> wr_omega

theorem mem_Xb_of_inX {φ : Fin 2} {v : ℕ}
    (hv : v ∈ (su.prep.rect φ).inX.map su.ext.rc.emb.vEmb) : v ∈ su.Xb φ := by
  unfold Xb; simp only [List.mem_append]; exact Or.inl (Or.inr hv)

theorem mem_Yb_of_inY {φ : Fin 2} {v : ℕ}
    (hv : v ∈ (su.prep.rect φ).inY.map su.ext.rc.emb.vEmb) : v ∈ su.Yb φ := by
  unfold Yb; simp only [List.mem_append]; exact Or.inl (Or.inr hv)

/-- The cyclic order of `Ωc` is that of `C_g`. -/
theorem Ωc_cyc : CyclicSublist su.Ωc su.Lg :=
  (su.ext.rc.hΩ_cyc.to_rotate su.ext.rot_g).rotate su.prep.shift

/-- **The order along a boundary `X`.** Points of `Ω_g` on the `X` radial path of an earlier inner
path, up to its restriction point, come before those of a later inner path. -/
theorem X_order {φ : Fin 2} {k k' : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hkk : k < k')
    (hk2 : k'.1 ≤ 8 * n - 3) {v v' : ℕ}
    (hv : v ∈ ((su.radX φ k).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))).verts)
    (hvΩ : v ∈ su.ext.rc.Ω_g)
    (hv' : v' ∈ ((su.radX φ k').subpath 0 (su.ext.bX0 φ (su.ext.sel φ k'))).verts)
    (hvΩ' : v' ∈ su.ext.rc.Ω_g) : (su.Xb φ).idxOf v < (su.Xb φ).idxOf v' := by
  have hk'1 : 2 ≤ k'.1 := le_trans hk1 (le_of_lt hkk)
  have hk2' : k.1 ≤ 8 * n - 3 := le_trans (le_of_lt hkk) hk2
  have hvX := su.mem_Xb_of_inX (su.mem_inX hk1 hk2' hv hvΩ)
  have hv'X := su.mem_Xb_of_inX (su.mem_inX hk'1 hk2 hv' hvΩ')
  -- The anchor: the `Y` restriction point of path `1` of `A`.
  wr_set d := su.cY 0 ⟨1, by wr_omega⟩ with hd
  have hdY : d ∈ su.Yb 0 := by rw [hd, ← y1_eq]; simp [Yb]
  have hvd : su.Ωc.idxOf v < su.Ωc.idxOf d := su.Ωc_X_lt_Y0 hvX hdY
  have hsel := su.ext.hsel_mono φ hkk
  have hsel' : (su.ext.sel φ k).1 < (su.ext.sel φ k').1 := hsel
  have hd_mem : d ∈ (radY₀ 0 (su.ext.sel 0 ⟨1, by wr_omega⟩)).verts := List.getElem_mem _
  have hdΩ : d ∈ su.ext.rc.Ω_g := su.cY_Ω _ _
  have hφ := φ.2
  have hφm : φ.1 * mP ≤ 1 * mP := Nat.mul_le_mul_right mP (by wr_omega)
  have hs1 := (su.ext.sel φ k').2
  have hs0 := (su.ext.sel 0 ⟨1, by wr_omega⟩).2
  have h1 : su.Lg.idxOf v < su.Lg.idxOf v' :=
    su.Lg_lt (t := φ.1 * mP + (su.ext.sel φ k).1) (t' := φ.1 * mP + (su.ext.sel φ k').1)
      (by wr_omega) (by wr_omega) (by wr_omega)
      (by rw [letterHandleAll_X]; exact su.pre_mem_X hv) (su.pre_C hvΩ)
      (by rw [letterHandleAll_X]; exact su.pre_mem_X hv') (su.pre_C hvΩ')
  have h2 : su.Lg.idxOf v' < su.Lg.idxOf d :=
    su.Lg_lt (t := φ.1 * mP + (su.ext.sel φ k').1)
      (t' := (2 + (0 : Fin 2).1) * mP + (mP - 1 - (su.ext.sel 0 ⟨1, by wr_omega⟩).1))
      (by wr_omega) (by simp; wr_omega) (by simp; wr_omega)
      (by rw [letterHandleAll_X]; exact su.pre_mem_X hv')
      (su.pre_C hvΩ') (by rw [letterHandleAll_Y]; exact hd_mem) (su.pre_C hdΩ)
  have := letterBetween_of_cyclicSublist su.Lg_nodup su.Ωc_cyc (su.mem_Ωc.mpr hvΩ)
    (su.mem_Ωc.mpr hvΩ') (su.mem_Ωc.mpr hdΩ) h1 h2 hvd
  rw [su.Ωc_idx_X hvX, su.Ωc_idx_X hv'X] at this
  wr_omega

/-- **The order along a boundary `Y`.** Points of `Ω_g` on the `Y` radial path of a later inner
path, up to its restriction point, come before those of an earlier inner path: a boundary `Y` runs
from path `8n - 2` to path `1`. -/
theorem Y_order {φ : Fin 2} {k k' : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hkk : k < k')
    (hk2 : k'.1 ≤ 8 * n - 3) {v v' : ℕ}
    (hv : v ∈ ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts)
    (hvΩ : v ∈ su.ext.rc.Ω_g)
    (hv' : v' ∈ ((su.radY φ k').subpath 0 (su.ext.bY0 φ (su.ext.sel φ k'))).verts)
    (hvΩ' : v' ∈ su.ext.rc.Ω_g) : (su.Yb φ).idxOf v' < (su.Yb φ).idxOf v := by
  have hk'1 : 2 ≤ k'.1 := le_trans hk1 (le_of_lt hkk)
  have hk2' : k.1 ≤ 8 * n - 3 := le_trans (le_of_lt hkk) hk2
  have hvY := su.mem_Yb_of_inY (su.mem_inY hk1 hk2' hv hvΩ)
  have hv'Y := su.mem_Yb_of_inY (su.mem_inY hk'1 hk2 hv' hvΩ')
  -- The anchor: the `X` restriction point of path `1` of `A`, first in `Ωc`.
  wr_set a := su.cX 0 ⟨1, by wr_omega⟩ with ha
  have haX : a ∈ su.Xb 0 := by rw [ha, ← x1_eq]; simp [Xb]
  have hsel := su.ext.hsel_mono φ hkk
  have hsel' : (su.ext.sel φ k).1 < (su.ext.sel φ k').1 := hsel
  have ha_mem : a ∈ (radX₀ 0 (su.ext.sel 0 ⟨1, by wr_omega⟩)).verts := List.getElem_mem _
  have haΩ : a ∈ su.ext.rc.Ω_g := su.cX_Ω _ _
  have hφ := φ.2
  have hφm : (2 + φ.1) * mP ≤ 3 * mP := Nat.mul_le_mul_right mP (by wr_omega)
  have hφm' : 2 * mP ≤ (2 + φ.1) * mP := Nat.mul_le_mul_right mP (by wr_omega)
  have hs1 := (su.ext.sel φ k').2
  have hs0 := (su.ext.sel φ k).2
  have hs2 := (su.ext.sel 0 ⟨1, by wr_omega⟩).2
  have h1 : su.Lg.idxOf a < su.Lg.idxOf v' :=
    su.Lg_lt (t := (0 : Fin 2).1 * mP + (su.ext.sel 0 ⟨1, by wr_omega⟩).1)
      (t' := (2 + φ.1) * mP + (mP - 1 - (su.ext.sel φ k').1))
      (by simp; wr_omega) (by wr_omega) (by simp; wr_omega)
      (by rw [letterHandleAll_X]; exact ha_mem) (su.pre_C haΩ)
      (by rw [letterHandleAll_Y]; exact su.pre_mem_Y hv') (su.pre_C hvΩ')
  have h2 : su.Lg.idxOf v' < su.Lg.idxOf v :=
    su.Lg_lt (t := (2 + φ.1) * mP + (mP - 1 - (su.ext.sel φ k').1))
      (t' := (2 + φ.1) * mP + (mP - 1 - (su.ext.sel φ k).1))
      (by wr_omega) (by wr_omega) (by wr_omega)
      (by rw [letterHandleAll_Y]; exact su.pre_mem_Y hv') (su.pre_C hvΩ')
      (by rw [letterHandleAll_Y]; exact su.pre_mem_Y hv) (su.pre_C hvΩ)
  have := letterBetween_of_cyclicSublist su.Lg_nodup su.Ωc_cyc (su.mem_Ωc.mpr haΩ)
    (su.mem_Ωc.mpr hvΩ') (su.mem_Ωc.mpr hvΩ) h1 h2 (su.Ωc_X0_lt_Y haX hvY)
  rw [su.Ωc_idx_Y hv'Y, su.Ωc_idx_Y hvY] at this
  wr_omega

end LetterHandleSetup

end

end MinorDecomp
