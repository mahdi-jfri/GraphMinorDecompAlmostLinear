module

public import MinorDecomp.Nest.Lemma108FanW
import MinorDecomp.Wram.FastArithHook

/-!
# The cross witness and the arms of Lemma 10.8

For side `v`, the proof of Lemma 10.8 looks at the guards in the opposite gap.

* If the guards are two crosses and both paths of the cross in the opposite gap miss the vertices
  reached from the boundary cycle `D_x` of `v` in `J - Z₂`, these two paths are the witness of side
  `v` (`cross_clause`). They miss the child of `v` and its legs. Inside a closed inside of `v` they
  can only be in the outstanding graph, since their radial paths are in the opposite gap. So a hole
  vertex on them would have to be reached from the boundary cycle `D_x` of `v`. The legs of `v` are
  radial paths of `v` up to their last node on `D_{3x+2}`, which the guards miss there.
* Otherwise a specified additional path from the opposite gap reaches that set (`ArmData`). This is
  a touching path of the cross, or the sole guard, whose other end is a radial path of `v` and so
  meets the boundary cycle `D_x` of `v` (`hit_end`).

`side_cases` gives one of the two for each side.
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

/-! ## Two crossing paths of `Q` -/

/-- A path of `Q` agrees with its two radial paths on `O_{t-1}`. -/
theorem qPath_agrees_last (g : Fin I.u) :
    (I.qPath g).toSubgraph.AgreesOn (unionPaths [I.bankRed g, I.bankBlue (I.π g)])
      (outerLast I) := by
  have e1 : I.cyl.allRadials (I.qRayIdx (Fin.castAdd I.u g)) = I.bankRed g := by
    rw [show I.qRayIdx (Fin.castAdd I.u g) = I.redRay ⟨x + g.1, I.bank_lt _ g.2⟩ from
      Fin.ext (by rw [I.qRayIdx_castAdd]; rfl), allRadials_redRay]
    rfl
  have e2 : I.cyl.allRadials (I.qRayIdx (Fin.natAdd I.u (I.π g))) = I.bankBlue (I.π g) := by
    rw [show I.qRayIdx (Fin.natAdd I.u (I.π g)) =
        I.blueRay ⟨x + (I.π g).1, I.bank_lt _ (I.π g).2⟩ from
      Fin.ext (by
        rw [I.qRayIdx_natAdd]
        show I.t / 2 + x + _ = I.t / 2 + (x + _)
        wr_omega), allRadials_blueRay]
    rfl
  rw [← e1, ← e2]
  exact I.qPath_agrees _ (by
    rw [Fin.lt_def]
    show 6 * I.u + 12 < I.t - 2
    have := I.t_eq; have := I.u_ge; have := I.x_ge; wr_omega) _

/-- Two paths of `Q` whose red ends and blue ends come in the same order cross. -/
theorem qCross_crosses {gA gB : Fin I.u} (hlt : gA < gB) (hπ : I.π gA < I.π gB) :
    Crosses I.S.sites (I.qPath gA).first (I.qPath gA).last (I.qPath gB).first
      (I.qPath gB).last := by
  rw [(I.qPath_ends gA).1, (I.qPath_ends gA).2, (I.qPath_ends gB).1, (I.qPath_ends gB).2]
  unfold bankRed bankBlue
  rw [I.red_first, I.blue_first, I.red_first, I.blue_first]
  have h1 := I.bank_lt _ gB.2
  have h2 := I.bank_lt _ (I.π gB).2
  have h3 := I.bank_lt _ (I.π gA).2
  have hlt' : gA.1 < gB.1 := hlt
  have hπ' : (I.π gA).1 < (I.π gB).1 := hπ
  exact crosses_pos (a := x + gA.1) (b := I.t / 2 + (x + (I.π gA).1)) (c := x + gB.1)
    (d := I.t / 2 + (x + (I.π gB).1)) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (Or.inl ⟨by unfold CyclicBetween; split_ifs <;> wr_omega,
      by unfold CyclicBetween; split_ifs <;> wr_omega⟩)

/-- **The cross witness of two crossing paths of `Q`**. -/
noncomputable def qCross {gA gB : Fin I.u} (hlt : gA < gB) (hπ : I.π gA < I.π gB) :
    CrossWitness I.S I.cyl where
  P₁ := I.qPath gA
  P₂ := I.qPath gB
  r₁ := ⟨x + gA.1, I.bank_lt _ gA.2⟩
  r₂ := ⟨x + gB.1, I.bank_lt _ gB.2⟩
  b₁ := ⟨x + (I.π gA).1, I.bank_lt _ (I.π gA).2⟩
  b₂ := ⟨x + (I.π gB).1, I.bank_lt _ (I.π gB).2⟩
  hr_ne h := by
    have := congrArg Fin.val h
    have hlt' : gA.1 < gB.1 := hlt
    simp only at this
    wr_omega
  hb_ne h := by
    have := congrArg Fin.val h
    have hπ' : (I.π gA).1 < (I.π gB).1 := hπ
    simp only at this
    wr_omega
  hP₁ := I.qPath_path gA
  hP₂ := I.qPath_path gB
  hP₁_ends := I.qPath_ends gA
  hP₂_ends := I.qPath_ends gB
  hP₁_proper := I.qPath_proper gA
  hP₂_proper := I.qPath_proper gB
  hdisj := Set.disjoint_left.mpr fun _ h1 h2 => I.qPath_disj (ne_of_lt hlt) h1 h2
  hcross := qCross_crosses hlt hπ
  hcot _ := by
    unfold IsCoterminal
    apply agreesOn_unionPaths_of_each
    · intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · refine ⟨_, qPath_agrees_last gA, fun R hR => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hR with rfl | rfl
        · unfold bankRed; simp
        · unfold bankBlue; simp
      · refine ⟨_, qPath_agrees_last gB, fun R hR => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hR with rfl | rfl
        · unfold bankRed; simp
        · unfold bankBlue; simp
    · intro R hR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl | rfl | rfl
      · exact ⟨_, by simp, _, qPath_agrees_last gA, by unfold bankRed; simp⟩
      · exact ⟨_, by simp, _, qPath_agrees_last gA, by unfold bankBlue; simp⟩
      · exact ⟨_, by simp, _, qPath_agrees_last gB, by unfold bankRed; simp⟩
      · exact ⟨_, by simp, _, qPath_agrees_last gB, by unfold bankBlue; simp⟩

variable {dr : I.Drawn D}

/-! ## The gaps of the planar family -/

theorem redInGap1_of {i : ℕ} (h : ∀ j, i < x + (dr.pc.sel j).1) : RedInGap x dr.famF 1 i := by
  show ∀ f ∈ dr.famF, i < x + f.1
  intro f hf
  obtain ⟨j, rfl⟩ := mem_famF.mp hf
  exact h j

theorem redInGap0_of {i : ℕ} (h : ∀ j, x + (dr.pc.sel j).1 < i) : RedInGap x dr.famF 0 i := by
  show ∀ f ∈ dr.famF, x + f.1 < i
  intro f hf
  obtain ⟨j, rfl⟩ := mem_famF.mp hf
  exact h j

theorem blueInGap1_of {i : ℕ} (h : ∀ j, x + (I.π (dr.pc.sel j)).1 < i) :
    BlueInGap x I.π dr.famF 1 i := by
  show ∀ f ∈ dr.famF, x + (I.π f).1 < i
  intro f hf
  obtain ⟨j, rfl⟩ := mem_famF.mp hf
  exact h j

theorem blueInGap0_of {i : ℕ} (h : ∀ j, i < x + (I.π (dr.pc.sel j)).1) :
    BlueInGap x I.π dr.famF 0 i := by
  show ∀ f ∈ dr.famF, i < x + (I.π f).1
  intro f hf
  obtain ⟨j, rfl⟩ := mem_famF.mp hf
  exact h j

/-! ## A specified additional path from the opposite gap -/

/-- A specified additional path with no radial path in the gap of `o` meets a closed inside of `o`
only in the outstanding graph. -/
theorem GView.meets_other (V : dr.GView) {o : Fin BandKind.planar.openings} (hoa : V.oa ≠ o)
    (hob : V.ob ≠ o) {i : Fin (3 * x + 2)} {w : ℕ} (hw : w ∈ V.gp.verts)
    (hin : w ∈ (dr.pic.inside o i).verts) : w ∈ dr.pic.Vout := by
  rcases V.meets o i w hw hin with h | ⟨k, hk, -⟩
  · exact h
  · rcases hk with hk | hk
    · exact absurd (dr.pic.gap_eq_opening hk).symm hoa
    · exact absurd (dr.pic.gap_eq_opening hk).symm hob

/-- **A specified additional path with no radial path in the gap of side `c` that misses the
vertices reached from the boundary cycle `D_x` of side `c` misses the child of side `c` and its
legs**. -/
theorem guard_off_contC {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
    (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side) {sp : dr.Sep} {c : Fin 2}
    (V : dr.GView) (hoa : V.oa ≠ toOp c) (hob : V.ob ≠ toOp c)
    (hmiss : ∀ w ∈ V.gp.verts, ¬ ReachX sp (toOp c) w)
    (hside : ∀ w, side w = some (toOp c) → preSide sp w = some (toOp c)) :
    Disjoint {w | w ∈ V.gp.verts} (contC bc c) := by
  rw [Set.disjoint_left]
  intro w hw hc
  rcases hc with hc | ⟨idx, hc⟩
  · rcases (bc.hole_verts _ w).mp hc with ⟨hi, hr⟩ | ⟨-, -, hsd⟩
    · exact hr (regionV_x_sub_2x ((dr.mem_regionV_x).mpr
        (Or.inl (V.meets_other hoa hob hw ((dr.pic.core_sub _).2.2.1 w hi)))))
    · rcases preSide_some sp (hside w hsd) with ha | hr
      · exact ha.2 ((dr.mem_regionV_x).mpr (Or.inl (V.meets_other hoa hob hw ha.1)))
      · exact hmiss w hw hr
  · obtain ⟨m, hm, e⟩ := (leg_verts (dr := dr)).mp hc
    have hjc := (dr.pic.join_lt_cut (toOp c) (dr.kmap (toOp c) idx)).1
    have hcf := cut_lt_fc (dr := dr) (toOp c) (dr.kmap (toOp c) idx)
    have hml : m < (dr.gray (toOp c) (dr.kmap (toOp c) idx)).verts.length := by
      have := dr.cut_lt (toOp c) (dr.kmap (toOp c) idx); unfold gray; wr_omega
    have hoff := off_pair (dr := dr) (H := V.gp.toSubgraph) V.agree'
      (fun h => hoa (dr.pic.gap_eq_opening h).symm) (fun h => hob (dr.pic.gap_eq_opening h).symm)
      (k := dr.pc.gap (toOp c) (dr.kmap (toOp c) idx)) (j := m) (by wr_omega)
    apply hoff
    show (dr.gray (toOp c) (dr.kmap (toOp c) idx)).verts[m]'hml ∈ V.gp.verts
    rw [← List.getD_eq_getElem _ 0 hml, e]
    exact hw

/-- **The cross clause of the witness of side `c`**: two crossing paths of `Q`
in the opposite gap that miss the vertices reached from the boundary cycle `D_x` of side `c`. -/
theorem cross_clause {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
    (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side) {sp : dr.Sep} {c : Fin 2}
    (V₁ V₂ : dr.GView) {g₁ g₂ : Fin I.u} (hq₁ : V₁.q = g₁) (hq₂ : V₂.q = g₂) (hlt : g₁ < g₂)
    (hπ : I.π g₁ < I.π g₂)
    (h1a : V₁.oa ≠ toOp c) (h1b : V₁.ob ≠ toOp c) (h2a : V₂.oa ≠ toOp c) (h2b : V₂.ob ≠ toOp c)
    (hr1 : RedInGap x dr.famF c.rev (x + g₁.1)) (hr2 : RedInGap x dr.famF c.rev (x + g₂.1))
    (hb1 : BlueInGap x I.π dr.famF c.rev (x + (I.π g₁).1))
    (hb2 : BlueInGap x I.π dr.famF c.rev (x + (I.π g₂).1))
    (hmiss : ∀ w, w ∈ (I.qPath g₁).verts ∨ w ∈ (I.qPath g₂).verts → ¬ ReachX sp (toOp c) w)
    (hside : ∀ w, side w = some (toOp c) → preSide sp w = some (toOp c)) :
    Lemma108Witness B x I.cyl I.π dr.famF c (rMap (I := I) (toOp c)) (bMap (I := I) (toOp c))
      (contC bc c) (contC bc 0 ∪ contC bc 1) := by
  subst hq₁ hq₂
  refine Or.inl ⟨qCross hlt hπ, hr1, hr2, hb1, hb2, ?_, ?_⟩
  · have hd := guard_off_contC bc V₁ h1a h1b
      (fun w hw => hmiss w (Or.inl ((V₁.verts_iff w).mp hw))) hside
    exact Set.disjoint_left.mpr fun w hw hc =>
      Set.disjoint_left.mp hd ((V₁.verts_iff w).mpr hw) hc
  · have hd := guard_off_contC bc V₂ h2a h2b
      (fun w hw => hmiss w (Or.inr ((V₂.verts_iff w).mp hw))) hside
    exact Set.disjoint_left.mpr fun w hw hc =>
      Set.disjoint_left.mp hd ((V₂.verts_iff w).mpr hw) hc

/-! ## The arms -/

variable (sp : dr.Sep)

/-- A specified additional path reaches the boundary cycle `D_x` of the opening of its last radial
path. -/
theorem hit_end (V : dr.GView) :
    ∃ j, j < V.gp.verts.length ∧ ReachX sp V.ob (V.gp.verts.getD j 0) := by
  have hec := dr.pic.entry_spec V.ob V.kb I.lvx
  have hcf := cut_lt_fc (dr := dr) V.ob V.kb
  obtain ⟨h, e⟩ := V.suf (dr.pic.entry V.ob V.kb I.lvx) (by wr_omega)
  refine ⟨V.gp.verts.length - 1 - dr.pic.entry V.ob V.kb I.lvx, by wr_omega, ?_⟩
  rw [List.getD_eq_getElem _ _ (by wr_omega), e]
  apply reachX_rim sp
  have hlen : dr.pic.entry V.ob V.kb I.lvx <
      (I.rotRay dr.pc.shift (dr.pc.gap V.ob V.kb)).verts.length := by
    have := dr.cut_lt V.ob V.kb; wr_omega
  have hm := hec.2.1
  rw [List.getD_eq_getElem _ _ hlen] at hm
  exact hm

/-- The arm of a specified additional path from the opposite gap that ends in the gap of `v`. -/
noncomputable def armOfEnd {v : Fin BandKind.planar.openings} (V : dr.GView) (hoa : V.oa ≠ v)
    (hob : V.ob = v) : ArmData sp v :=
  ⟨V, hoa, by
    obtain ⟨j, hj, hr⟩ := hit_end sp V
    exact ⟨j, hj, hob ▸ hr⟩⟩

/-- The arm of a specified additional path from the opposite gap that meets the vertices reached
from the boundary cycle `D_x` of `v`. -/
noncomputable def armOfHit {v : Fin BandKind.planar.openings} (V : dr.GView) (hoa : V.oa ≠ v)
    {w : ℕ} (hw : w ∈ (I.qPath V.q).verts) (hr : ReachX sp v w) : ArmData sp v :=
  ⟨V, hoa, by
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp ((V.verts_iff w).mpr hw)
    exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, e]; exact hr⟩⟩

/-- **The two cases of side `c`**: the cross in the opposite gap is a witness,
or a specified additional path from the opposite gap reaches the vertices reached from the boundary
cycle `D_x` of side `c`. -/
theorem side_cases (c : Fin 2) :
    (∀ {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
      (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side),
      (∀ w, side w = some (toOp c) → preSide sp w = some (toOp c)) →
      Lemma108Witness B x I.cyl I.π dr.famF c (rMap (I := I) (toOp c)) (bMap (I := I) (toOp c))
        (contC bc c) (contC bc 0 ∪ contC bc 1)) ∨
    Nonempty (ArmData sp (toOp c)) := by
  have hLR : opR ≠ opL := opL_ne_opR.symm
  rcases dr.pc.guards_spec with ⟨m, hm, hm'⟩ |
    ⟨gL1, gL2, gR1, gR2, hg4, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · right
    have hmg : m ∈ dr.pc.guards := by rw [hm]; exact List.mem_singleton_self m
    rcases hm' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨kr, hkr⟩ := red_end_gap1 (dr := dr) hmg ha
      obtain ⟨kb, hkb⟩ := blue_end_gap0 (dr := dr) hmg hb
      rcases toOp_cases c with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
      · exact ⟨armOfEnd sp (GView.fwd hmg kr kb hkr hkb) hLR rfl⟩
      · exact ⟨armOfEnd sp (GView.bwd hmg kb kr hkb hkr) opL_ne_opR rfl⟩
    · obtain ⟨kr, hkr⟩ := red_end_gap0 (dr := dr) hmg ha
      obtain ⟨kb, hkb⟩ := blue_end_gap1 (dr := dr) hmg hb
      rcases toOp_cases c with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
      · exact ⟨armOfEnd sp (GView.bwd hmg kb kr hkb hkr) hLR rfl⟩
      · exact ⟨armOfEnd sp (GView.fwd hmg kr kb hkr hkb) opL_ne_opR rfl⟩
  · have hmem : ∀ g, g = gL1 ∨ g = gL2 ∨ g = gR1 ∨ g = gR2 → g ∈ dr.pc.guards := by
      intro g hg
      rw [hg4]
      rcases hg with rfl | rfl | rfl | rfl <;> simp
    have e1 : gL1.1 < gL2.1 := h1
    have e2 : gL2.1 < (dr.pc.sel ⟨0, dr.pc.hr⟩).1 := h2
    have e3 : (I.π (dr.pc.sel ⟨0, dr.pc.hr⟩)).1 < (I.π gL1).1 := h3
    have e4 : (I.π gL1).1 < (I.π gL2).1 := h4
    have e6 : (dr.pc.sel ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩).1 < gR1.1 := h5
    have e7 : gR1.1 < gR2.1 := h6
    have e8 : (I.π gR1).1 < (I.π gR2).1 := h7
    have e9 : (I.π gR2).1 <
        (I.π (dr.pc.sel ⟨max (D p) p * x - 1, by have := dr.pc.hr; wr_omega⟩)).1 := h8
    rcases toOp_cases c with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · -- side `opL`: the cross `gL1, gL2` in the gap of `opR`
      have hg1 := hmem gL1 (Or.inl rfl)
      have hg2 := hmem gL2 (Or.inr (Or.inl rfl))
      obtain ⟨k1r, hk1r⟩ := red_end_gap1 (dr := dr) hg1
        (show gL1.1 < (dr.pc.sel ⟨0, dr.pc.hr⟩).1 by wr_omega)
      obtain ⟨k1b, hk1b⟩ := blue_end_gap1 (dr := dr) hg1 e3
      obtain ⟨k2r, hk2r⟩ := red_end_gap1 (dr := dr) hg2 e2
      obtain ⟨k2b, hk2b⟩ := blue_end_gap1 (dr := dr) hg2 (by wr_omega)
      have hne : opR ≠ toOp 0 := by rw [e]; exact hLR
      by_cases ht : ∃ w, (w ∈ (I.qPath gL1).verts ∨ w ∈ (I.qPath gL2).verts) ∧
          ReachX sp (toOp 0) w
      · right
        obtain ⟨w, hw | hw, hr⟩ := ht
        · exact ⟨armOfHit sp (GView.fwd hg1 k1r k1b hk1r hk1b) hne hw hr⟩
        · exact ⟨armOfHit sp (GView.fwd hg2 k2r k2b hk2r hk2b) hne hw hr⟩
      · left
        intro Z₂ side bc hside
        refine cross_clause bc (GView.fwd hg1 k1r k1b hk1r hk1b)
          (GView.fwd hg2 k2r k2b hk2r hk2b) (g₁ := gL1) (g₂ := gL2) rfl rfl h1 h4
          hne hne hne hne ?_ ?_ ?_ ?_
          (fun w hw hr => ht ⟨w, hw, hr⟩) hside
        · exact redInGap1_of fun j => by
            have : (dr.pc.sel ⟨0, dr.pc.hr⟩).1 ≤ (dr.pc.sel j).1 := dr.pc.sel0_le j
            wr_omega
        · exact redInGap1_of fun j => by
            have : (dr.pc.sel ⟨0, dr.pc.hr⟩).1 ≤ (dr.pc.sel j).1 := dr.pc.sel0_le j
            wr_omega
        · exact blueInGap1_of fun j => by have := dr.pc.pi_le_first j; wr_omega
        · exact blueInGap1_of fun j => by have := dr.pc.pi_le_first j; wr_omega
    · -- side `opR`: the cross `gR1, gR2` in the gap of `opL`
      have hg1 := hmem gR1 (Or.inr (Or.inr (Or.inl rfl)))
      have hg2 := hmem gR2 (Or.inr (Or.inr (Or.inr rfl)))
      obtain ⟨k1r, hk1r⟩ := red_end_gap0 (dr := dr) hg1 e6
      obtain ⟨k1b, hk1b⟩ := blue_end_gap0 (dr := dr) hg1 (by wr_omega)
      obtain ⟨k2r, hk2r⟩ := red_end_gap0 (dr := dr) hg2 (by wr_omega)
      obtain ⟨k2b, hk2b⟩ := blue_end_gap0 (dr := dr) hg2 e9
      have hne : opL ≠ toOp 1 := by rw [e]; exact opL_ne_opR
      by_cases ht : ∃ w, (w ∈ (I.qPath gR1).verts ∨ w ∈ (I.qPath gR2).verts) ∧
          ReachX sp (toOp 1) w
      · right
        obtain ⟨w, hw | hw, hr⟩ := ht
        · exact ⟨armOfHit sp (GView.fwd hg1 k1r k1b hk1r hk1b) hne hw hr⟩
        · exact ⟨armOfHit sp (GView.fwd hg2 k2r k2b hk2r hk2b) hne hw hr⟩
      · left
        intro Z₂ side bc hside
        refine cross_clause bc (GView.fwd hg1 k1r k1b hk1r hk1b)
          (GView.fwd hg2 k2r k2b hk2r hk2b) (g₁ := gR1) (g₂ := gR2) rfl rfl h6 h7
          hne hne hne hne ?_ ?_ ?_ ?_
          (fun w hw hr => ht ⟨w, hw, hr⟩) hside
        · exact redInGap0_of fun j => by have := dr.pc.sel_le_last j; wr_omega
        · exact redInGap0_of fun j => by have := dr.pc.sel_le_last j; wr_omega
        · exact blueInGap0_of fun j => by have := dr.pc.pi_last_le j; wr_omega
        · exact blueInGap0_of fun j => by have := dr.pc.pi_last_le j; wr_omega

end Drawn

end SplitInput

end

end MinorDecomp
