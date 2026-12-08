module

public import MinorDecomp.Nest.Lemma108Proof
public import MinorDecomp.Nest.Lemma108Scan
public import MinorDecomp.Nest.Lemma108SepMask
public import MinorDecomp.Nest.Lemma108MinSide
import MinorDecomp.Wram.FastArithHook

/-!
# The cases of a side from the scans (the mathematics for `splitEntry`)

The program of the witness step decides the case of each side `c` by scans of
specified additional paths (`l108Scan`, `Lemma108Scan.lean`), and then grows the fan cut at the
first hit `z` (`l108MinSide`). This file shows that what it finds gives a `SideCut`
(`Lemma108Proof.lean`).

* `reachX_iff_hit`: a vertex is reached from the boundary cycle `D_x` of `o` exactly when its word
  in the mask of the region at level `x` is not `0` and its side word is `o + 1`.
* `arm_of_scan`: the first hit of a scan along a specified additional path is the vertex `z` of an
  arm.
* `side_one`: with one guard, the scan of the guard from the end in the opposite gap hits.
* `side_four`: with four guards, a hit on one of the two guards of the opposite gap gives an
  arm, and no hit on both gives the cross witness (`CrossW`).
* `sideCut_cross`, `sideCut_arm`: a `SideCut` with `A = S = ∅` for the cross, and with the
  output of the fan cut for an arm.
-/

namespace MinorDecomp

@[expose] public section

/-- Word `v` of `sideWords` is `o + 1` exactly when the side of `v` is `o`. -/
theorem sideWords_getD_eq {k N v : ℕ} (side : ℕ → Option (Fin k)) (hv : v < N) (o : Fin k) :
    (sideWords N side).getD v 0 = o.1 + 1 ↔ side v = some o := by
  rw [List.getD_eq_getElem _ _ (by simpa [sideWords] using hv)]
  simp only [sideWords, List.getElem_ofFn]
  rcases side v with _ | o'
  · simp
  · simp [Fin.ext_iff]

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D} (sp : dr.Sep)

/-- The mask of the region at level `x`. -/
noncomputable def rxMask : List ℕ := setMask I.S.graph.n (dr.pic.regionV x)

/-- The side words before the fans. -/
noncomputable def swWords : List ℕ := sideWords I.S.graph.n (preSide sp)

/-- **The test of the scan.** A vertex is reached from the boundary cycle `D_x` of `o` exactly when
it lies in the region at level `x` and its side before the fans is `o`. -/
theorem reachX_iff_hit {o : Fin BandKind.planar.openings} {v : ℕ} (hv : v < I.S.graph.n) :
    ReachX sp o v ↔ l108Hit (dr.rxMask (x := x)) (swWords sp) (o.1 + 1) v := by
  classical
  unfold l108Hit rxMask swWords
  rw [Lemma107PlanarInput.setMask_getD hv, sideWords_getD_eq _ hv]
  constructor
  · intro h
    have hx := (reachX_mem sp h).1
    rw [preSide_of_regionV sp hx, levelSide_eq sp h]
    simp [hx]
  · rintro ⟨h1, h2⟩
    have hx : v ∈ dr.pic.regionV x := by
      by_contra hn
      simp [hn] at h1
    rw [preSide_of_regionV sp hx] at h2
    exact levelSide_some sp h2

theorem gp_lt (V : dr.GView) {v : ℕ} (hv : v ∈ V.gp.verts) : v < I.S.graph.n :=
  V.path.2.2.2.1 v hv

/-- **The first hit of a scan along a specified additional path is the vertex `z` of an arm.** -/
theorem arm_of_scan (V : dr.GView) {o : Fin BandKind.planar.openings} (hoa : V.oa ≠ o) {r : ℕ}
    (hans : L108ScanAns V.gp.verts (dr.rxMask (x := x)) (swWords sp) (o.1 + 1) r) (hr : r ≠ 0) :
    ∃ ad : ArmData sp o, ad.V = V ∧ ad.z = r - 1 := by
  classical
  rcases hans with ⟨rfl, -⟩ | ⟨j, hj, hh, hmin, rfl⟩
  · exact absurd rfl hr
  have hjv : V.gp.verts.getD j 0 ∈ V.gp.verts := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  let ad : ArmData sp o := ⟨V, hoa, ⟨j, hj, (reachX_iff_hit sp (gp_lt V hjv)).mpr hh⟩⟩
  have hpos : ad.zpos = j := by
    unfold ArmData.zpos
    rw [Nat.find_eq_iff]
    refine ⟨⟨hj, (reachX_iff_hit sp (gp_lt V hjv)).mpr hh⟩, fun i hi ⟨hil, hR⟩ => ?_⟩
    have hiv : V.gp.verts.getD i 0 ∈ V.gp.verts := by
      rw [List.getD_eq_getElem _ _ hil]; exact List.getElem_mem _
    exact hmin i hi ((reachX_iff_hit sp (gp_lt V hiv)).mp hR)
  refine ⟨ad, rfl, ?_⟩
  show V.gp.verts.getD ad.zpos 0 = V.gp.verts.getD j 0 + 1 - 1
  rw [hpos, Nat.add_sub_cancel]

/-- A scan with no hit: no vertex of the list is reached from the boundary cycle `D_x` of `o`. -/
theorem noReach_of_scan {P : List ℕ} (hP : ∀ v ∈ P, v < I.S.graph.n)
    {o : Fin BandKind.planar.openings}
    (hans : L108ScanAns P (dr.rxMask (x := x)) (swWords sp) (o.1 + 1) 0) :
    ∀ w ∈ P, ¬ ReachX sp o w := by
  intro w hw hR
  rcases hans with ⟨-, hno⟩ | ⟨j, -, -, -, h⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    apply hno i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact (reachX_iff_hit sp (hP _ hw)).mp hR
  · wr_omega

/-- A scan that hits does not answer `0` when some vertex of the list is reached. -/
theorem scan_ne_zero {P : List ℕ} (hP : ∀ v ∈ P, v < I.S.graph.n)
    {o : Fin BandKind.planar.openings} {r : ℕ}
    (hans : L108ScanAns P (dr.rxMask (x := x)) (swWords sp) (o.1 + 1) r)
    (hex : ∃ j < P.length, ReachX sp o (P.getD j 0)) : r ≠ 0 := by
  rintro rfl
  obtain ⟨j, hj, hR⟩ := hex
  have hm : P.getD j 0 ∈ P := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  exact noReach_of_scan sp hP hans _ hm hR

/-- The scan of a specified additional path that ends in the gap of `o`, from its other end, hits,
and its first hit is the vertex `z` of an arm. -/
theorem arm_of_end (V : dr.GView) {o : Fin BandKind.planar.openings} (hoa : V.oa ≠ o)
    (hob : V.ob = o) {r : ℕ}
    (hans : L108ScanAns V.gp.verts (dr.rxMask (x := x)) (swWords sp) (o.1 + 1) r) :
    r ≠ 0 ∧ ∃ ad : ArmData sp o, ad.z = r - 1 := by
  have hr : r ≠ 0 := scan_ne_zero sp (fun v hv => gp_lt V hv) hans (by
    obtain ⟨j, hj, h⟩ := hit_end sp V
    exact ⟨j, hj, hob ▸ h⟩)
  obtain ⟨ad, -, hz⟩ := arm_of_scan sp V hoa hans hr
  exact ⟨hr, ad, hz⟩

/-- **One guard**: the scan of the guard from its end in the gap opposite to
side `c` hits, and its first hit is the vertex `z` of an arm. This end is the first one (the red
end) when the guard comes before the group and `c = 0`, or after the group and `c = 1`. -/
theorem side_one {m : Fin I.u} (hg : dr.pc.guards = [m]) (c : Fin 2) {r : ℕ}
    (hans : L108ScanAns (l108Dir (I.qPath m).verts (if m.1 < dr.pc.sel0 then c.1 else 1 - c.1))
      (dr.rxMask (x := x)) (swWords sp) ((toOp c).1 + 1) r) :
    r ≠ 0 ∧ ∃ ad : ArmData sp (toOp c), ad.z = r - 1 := by
  have hLR : opR ≠ opL := opL_ne_opR.symm
  have hmg : m ∈ dr.pc.guards := by rw [hg]; exact List.mem_singleton_self m
  rcases dr.pc.guards_spec with ⟨m', hm, hcase⟩ | ⟨gL1, gL2, gR1, gR2, hg4, -⟩
  · rw [hg, List.singleton_inj] at hm
    subst hm
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hlt : m.1 < dr.pc.sel0 := ha
      obtain ⟨kr, hkr⟩ := red_end_gap1 (dr := dr) hmg hlt
      obtain ⟨kb, hkb⟩ := blue_end_gap0 (dr := dr) hmg hb
      simp only [hlt, ↓reduceIte] at hans
      rcases toOp_cases c with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] at hans ⊢
      · exact arm_of_end sp (GView.fwd hmg kr kb hkr hkb) hLR rfl hans
      · exact arm_of_end sp (GView.bwd hmg kb kr hkb hkr) opL_ne_opR rfl hans
    · have hlt : ¬ m.1 < dr.pc.sel0 := by
        have := dr.pc.sel0_le ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩
        have : (dr.pc.sel ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩).1 < m.1 := ha
        wr_omega
      obtain ⟨kr, hkr⟩ := red_end_gap0 (dr := dr) hmg ha
      obtain ⟨kb, hkb⟩ := blue_end_gap1 (dr := dr) hmg hb
      simp only [hlt, ↓reduceIte] at hans
      rcases toOp_cases c with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] at hans ⊢
      · exact arm_of_end sp (GView.bwd hmg kb kr hkb hkr) hLR rfl hans
      · exact arm_of_end sp (GView.fwd hmg kr kb hkr hkb) opL_ne_opR rfl hans
  · rw [hg] at hg4
    simp at hg4

/-- **The cross witness of side `c`**: the left case of `side_cases`. -/
def CrossW (c : Fin 2) : Prop :=
  ∀ {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
    (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side),
    (∀ w, side w = some (toOp c) → preSide sp w = some (toOp c)) →
    Lemma108Witness B x I.cyl I.π dr.famF c (rMap (I := I) (toOp c)) (bMap (I := I) (toOp c))
      (contC bc c) (contC bc 0 ∪ contC bc 1)

theorem qPath_lt (g : Fin I.u) {v : ℕ} (hv : v ∈ (I.qPath g).verts) : v < I.S.graph.n :=
  (I.qPath_path g).2.2.2.1 v hv

/-- **Four guards**: the two guards of the cross in the gap opposite to side
`c` are guards `2c` and `2c + 1`. A hit on one of them gives an arm with this first hit as `z`.
When neither is hit, the cross is the witness. -/
theorem side_four {gs : List (Fin I.u)} (hg : dr.pc.guards = gs) (h4 : gs.length = 4)
    (c : Fin 2) {r1 r2 : ℕ}
    (h1 : L108ScanAns (I.qPath (gs[2 * c.1]'(by have := c.2; wr_omega))).verts
      (dr.rxMask (x := x)) (swWords sp) ((toOp c).1 + 1) r1)
    (h2 : L108ScanAns (I.qPath (gs[2 * c.1 + 1]'(by have := c.2; wr_omega))).verts
      (dr.rxMask (x := x)) (swWords sp) ((toOp c).1 + 1) r2) :
    (r1 ≠ 0 → ∃ ad : ArmData sp (toOp c), ad.z = r1 - 1) ∧
      (r2 ≠ 0 → ∃ ad : ArmData sp (toOp c), ad.z = r2 - 1) ∧
      (r1 = 0 → r2 = 0 → CrossW sp c) := by
  have hLR : opR ≠ opL := opL_ne_opR.symm
  rcases dr.pc.guards_spec with ⟨m, hm, -⟩ |
    ⟨gL1, gL2, gR1, gR2, hg4, e1, e2, e3, e4, e6, e7, e8, e9⟩
  · rw [hg] at hm
    rw [hm] at h4
    simp at h4
  rw [hg] at hg4
  subst hg4
  have hmem : ∀ g, g = gL1 ∨ g = gL2 ∨ g = gR1 ∨ g = gR2 → g ∈ dr.pc.guards := by
    intro g hg'
    rw [hg]
    rcases hg' with rfl | rfl | rfl | rfl <;> simp
  rcases toOp_cases c with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · -- side `opL`: the cross `gL1, gL2` in the gap of `opR`
    have hg1 := hmem gL1 (Or.inl rfl)
    have hg2 := hmem gL2 (Or.inr (Or.inl rfl))
    obtain ⟨k1r, hk1r⟩ := red_end_gap1 (dr := dr) hg1
      (show gL1.1 < (dr.pc.sel ⟨0, dr.pc.hr⟩).1 by have : gL1.1 < gL2.1 := e1; wr_omega)
    obtain ⟨k1b, hk1b⟩ := blue_end_gap1 (dr := dr) hg1 e3
    obtain ⟨k2r, hk2r⟩ := red_end_gap1 (dr := dr) hg2 e2
    obtain ⟨k2b, hk2b⟩ := blue_end_gap1 (dr := dr) hg2
      (by have : (I.π gL1).1 < (I.π gL2).1 := e4; have : _ := e3; wr_omega)
    have hne : opR ≠ toOp 0 := by rw [e]; exact hLR
    refine ⟨fun hr => ?_, fun hr => ?_, fun hr1 hr2 => ?_⟩
    · obtain ⟨ad, -, hz⟩ := arm_of_scan sp (GView.fwd hg1 k1r k1b hk1r hk1b) hne h1 hr
      exact ⟨ad, hz⟩
    · obtain ⟨ad, -, hz⟩ := arm_of_scan sp (GView.fwd hg2 k2r k2b hk2r hk2b) hne h2 hr
      exact ⟨ad, hz⟩
    · subst hr1 hr2
      intro Z₂ side bc hside
      refine cross_clause bc (GView.fwd hg1 k1r k1b hk1r hk1b)
        (GView.fwd hg2 k2r k2b hk2r hk2b) (g₁ := gL1) (g₂ := gL2) rfl rfl e1 e4
        hne hne hne hne ?_ ?_ ?_ ?_ ?_ hside
      · exact redInGap1_of fun j => by
          have : (dr.pc.sel ⟨0, dr.pc.hr⟩).1 ≤ (dr.pc.sel j).1 := dr.pc.sel0_le j
          have : gL1.1 < gL2.1 := e1
          have : gL2.1 < (dr.pc.sel ⟨0, dr.pc.hr⟩).1 := e2
          wr_omega
      · exact redInGap1_of fun j => by
          have : (dr.pc.sel ⟨0, dr.pc.hr⟩).1 ≤ (dr.pc.sel j).1 := dr.pc.sel0_le j
          have : gL2.1 < (dr.pc.sel ⟨0, dr.pc.hr⟩).1 := e2
          wr_omega
      · exact blueInGap1_of fun j => by
          have := dr.pc.pi_le_first j
          have : (I.π (dr.pc.sel ⟨0, dr.pc.hr⟩)).1 < (I.π gL1).1 := e3
          wr_omega
      · exact blueInGap1_of fun j => by
          have := dr.pc.pi_le_first j
          have : (I.π (dr.pc.sel ⟨0, dr.pc.hr⟩)).1 < (I.π gL1).1 := e3
          have : (I.π gL1).1 < (I.π gL2).1 := e4
          wr_omega
      · rintro w (hw | hw)
        · exact noReach_of_scan sp (fun v hv => qPath_lt gL1 hv) h1 w hw
        · exact noReach_of_scan sp (fun v hv => qPath_lt gL2 hv) h2 w hw
  · -- side `opR`: the cross `gR1, gR2` in the gap of `opL`
    have hg1 := hmem gR1 (Or.inr (Or.inr (Or.inl rfl)))
    have hg2 := hmem gR2 (Or.inr (Or.inr (Or.inr rfl)))
    have f6 : (dr.pc.sel ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩).1 < gR1.1 := e6
    have f7 : gR1.1 < gR2.1 := e7
    have f8 : (I.π gR1).1 < (I.π gR2).1 := e8
    have f9 : (I.π gR2).1 <
        (I.π (dr.pc.sel ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩)).1 := e9
    obtain ⟨k1r, hk1r⟩ := red_end_gap0 (dr := dr) hg1 f6
    obtain ⟨k1b, hk1b⟩ := blue_end_gap0 (dr := dr) hg1 (by wr_omega)
    obtain ⟨k2r, hk2r⟩ := red_end_gap0 (dr := dr) hg2 (by wr_omega)
    obtain ⟨k2b, hk2b⟩ := blue_end_gap0 (dr := dr) hg2 f9
    have hne : opL ≠ toOp 1 := by rw [e]; exact opL_ne_opR
    refine ⟨fun hr => ?_, fun hr => ?_, fun hr1 hr2 => ?_⟩
    · obtain ⟨ad, -, hz⟩ := arm_of_scan sp (GView.fwd hg1 k1r k1b hk1r hk1b) hne h1 hr
      exact ⟨ad, hz⟩
    · obtain ⟨ad, -, hz⟩ := arm_of_scan sp (GView.fwd hg2 k2r k2b hk2r hk2b) hne h2 hr
      exact ⟨ad, hz⟩
    · subst hr1 hr2
      intro Z₂ side bc hside
      refine cross_clause bc (GView.fwd hg1 k1r k1b hk1r hk1b)
        (GView.fwd hg2 k2r k2b hk2r hk2b) (g₁ := gR1) (g₂ := gR2) rfl rfl e7 e8
        hne hne hne hne ?_ ?_ ?_ ?_ ?_ hside
      · exact redInGap0_of fun j => by have := dr.pc.sel_le_last j; wr_omega
      · exact redInGap0_of fun j => by have := dr.pc.sel_le_last j; wr_omega
      · exact blueInGap0_of fun j => by have := dr.pc.pi_last_le j; wr_omega
      · exact blueInGap0_of fun j => by have := dr.pc.pi_last_le j; wr_omega
      · rintro w (hw | hw)
        · exact noReach_of_scan sp (fun v hv => qPath_lt gR1 hv) h1 w hw
        · exact noReach_of_scan sp (fun v hv => qPath_lt gR2 hv) h2 w hw

/-- **The cut of side `c` in the cross case**: `A` and `S` are empty. -/
theorem sideCut_cross {c : Fin 2} (h : CrossW sp c) : ∃ sc : SideCut sp c, sc.A = ∅ ∧ sc.S = ∅ :=
  ⟨⟨∅, ∅, Finset.Subset.refl _, by simp, by simp, by simp, by simp,
    fun bc hside => h bc fun w hw => (hside w hw).2⟩, rfl, rfl⟩

/-- **The cut of side `c` from an arm**: the output of the fan cut at the vertex `z` of the arm
(`L108MinSideOut`, the conclusion of `largestMinSourceSide`) gives the cut and its witness. -/
theorem sideCut_arm (hx : 2 * B + 2 ≤ x) {c : Fin 2} (ad : ArmData sp (toOp c))
    {A S : Finset ℕ} (hout : L108MinSideOut (dr.GH (toOp c)) (VH sp (toOp c) ad.z)
      (dr.Tg (toOp c)) ad.z (2 * B - 1) A S) :
    ∃ sc : SideCut sp c, sc.A = A ∧ sc.S = S := by
  obtain ⟨fc, hA, hS⟩ := fanCut_of sp ad.hz hx hout
  subst hA hS
  exact ⟨⟨fc.A, fc.S, fc.S_sub, le_of_eq fc.S_card, fc.A_HV, fc.A_off_rim, fc.closed,
    fun bc hside => fan_clause bc ad fc hside⟩, rfl, rfl⟩

end Drawn

end SplitInput

end

end MinorDecomp
