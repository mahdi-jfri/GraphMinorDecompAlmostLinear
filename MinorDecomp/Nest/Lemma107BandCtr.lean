module

public import MinorDecomp.Nest.Lemma107BandChild
import MinorDecomp.Wram.FastArithHook

/-!
# The children of an assignment

For an assignment at level `m`, the child of opening `o` is `BandSphere.child` for the sphere of
`o`, with the center `ctrV`, `ctrE`: the part of the inner region assigned to `o`, without the
vertices and edges of the cells kept below the top trace (those are drawn in the child already).

The vertices of the child are then the vertices of the vortex cell of `o` in `B` (`child_holeV`),
and the same holds for the edges (`child_holeE`). The reason is that the region meets the flags
and cells kept below the top trace only on the boundary cycle of `o` (`reg_out_rim`): a vertex of
the strict inside of `D_m` has all its flags and cells inside the trace of `D_m`, a vertex of the
outstanding graph drawn in the sphere of `o` is an opening node of `o`, and the region of another
opening is not drawn in the sphere of `o` (`BandSphereData.foreign`).
-/

namespace MinorDecomp

public section

/-- A society embedding into new vertex and edge sets with the same members. -/
@[expose] def SocietyEmbed.recast {S_c : Society} {G : Graph} {V E V' E' : Set ℕ} {Ω Ω' : List ℕ}
    (e : SocietyEmbed S_c G V E Ω) (hV : ∀ v, v ∈ V ↔ v ∈ V') (hE : ∀ j, j ∈ E ↔ j ∈ E')
    (hΩ : Ω = Ω') : SocietyEmbed S_c G V' E' Ω' where
  vEmb := e.vEmb
  eEmb := e.eEmb
  hv_inj := e.hv_inj
  hv_img v := (hV v).symm.trans (e.hv_img v)
  hv_lt := e.hv_lt
  he_inj := e.he_inj
  he_img j := (hE j).symm.trans (e.he_img j)
  he_lt := e.he_lt
  he_ends := e.he_ends
  hsites := e.hsites.trans hΩ

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- A vertex of the strict inside of a level has all its flags inside the trace. -/
theorem flag_inside {i : Fin (3 * n + 2)} {v : ℕ} (hv : v ∈ B.insideV i)
    (hvD : v ∉ (B.D i).verts) {z : Fin B.M.F} (hz : B.M.lab z = some v) :
    onChosenSide B.M.toMap (B.Γ i) B.fOpen z := by
  rcases hv with ⟨z', hz', hl'⟩ | ⟨k, hk, hvk⟩ | hD
  · exact bs_trans (B.side_of_lab hz hl' hvD) hz'
  · have hp := B.cell_np _ (List.getElem_mem k.2) v hvk ⟨z, hz⟩
    obtain ⟨w, hw, hlw⟩ := bs_port_flag (B.refs k) hp
    exact bs_trans (B.side_of_lab hz hlw hvD) (bs_trans (bs_symm (bs_of_sameFace hw)) hk)
  · exact absurd hD hvD

end BandSphere

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- The vertices of the center of the child of `o`. -/
@[expose] def ctrV (m : ℕ) (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings))
    (o : Fin κ.openings) : Set ℕ :=
  {v | v ∈ d.regV m ∧ v ∉ Z₂ ∧ side v = some o ∧
    ∀ k : Fin (d.sph o).cells.length, (d.sph o).outM m ((d.sph o).refs k).faceA →
      v ∈ (d.sph o).cells[k].verts → v ∈ (d.sph o).rimN m}

/-- The edges of the center of the child of `o`. -/
@[expose] def ctrE (m : ℕ) (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings))
    (o : Fin κ.openings) : Set ℕ :=
  {e | e ∈ d.regE m ∧ (∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∉ Z₂ ∧
      (S.graph.edge ⟨e, h⟩).2 ∉ Z₂ ∧ side (S.graph.edge ⟨e, h⟩).1 = some o) ∧
    ∀ k : Fin (d.sph o).cells.length, (d.sph o).outM m ((d.sph o).refs k).faceA →
      e ∉ (d.sph o).cells[k].edges}

/-- The boundary cycle nodes are on the boundary cycle. -/
theorem rimN_rimS {m : ℕ} {o : Fin κ.openings} {v : ℕ} (hv : v ∈ (d.sph o).rimN m) :
    v ∈ d.rimS m o := by
  unfold BandSphere.rimN at hv
  unfold rimS
  split_ifs at hv ⊢ with hm
  · exact hv
  · obtain ⟨h, hD, _⟩ := hv
    exact ⟨h, hD⟩

/-- The boundary cycle is in the region. -/
theorem rimS_regV {m : ℕ} {o : Fin κ.openings} {v : ℕ} (hv : v ∈ d.rimS m o) :
    v ∈ d.regV m := by
  unfold rimS at hv
  split_ifs at hv with hm
  · exact Or.inl (d.ports_Vout o v hv)
  · obtain ⟨h, hD⟩ := hv
    exact Or.inr ⟨o, h, by wr_omega, (d.sph o).mem_insideV_of_D hD⟩

/-- **The region meets the kept flags and cells of the sphere of `o` only on the boundary cycle of
`o`.** -/
theorem reg_out_rim {m : ℕ} (hm : m ≤ 3 * n) {o : Fin κ.openings} {v : ℕ}
    (hv : v ∈ d.regV m)
    (hflag : (∃ z, (d.sph o).outM m z ∧ (d.sph o).M.lab z = some v) ∨
      ∃ k : Fin (d.sph o).cells.length, (d.sph o).outM m ((d.sph o).refs k).faceA ∧
        v ∈ (d.sph o).cells[k].verts) :
    v ∈ d.rimS m o := by
  have hdrawn : (d.sph o).M.IsNode v ∨ ∃ c ∈ (d.sph o).cells, v ∈ c.verts := by
    rcases hflag with ⟨z, _, hz⟩ | ⟨k, _, hk⟩
    · exact Or.inl ⟨z, hz⟩
    · exact Or.inr ⟨_, List.getElem_mem k.2, hk⟩
  by_cases hm0 : m = 0
  · subst hm0
    rcases hv with hV | ⟨_, _, h0, _⟩
    · unfold rimS
      rw [if_pos rfl]
      exact d.Vout_meet o v hV hdrawn
    · exact absurd h0 (lt_irrefl 0)
  have hi : m - 1 < 3 * n + 2 := by wr_omega
  have hpos : 0 < m := Nat.pos_of_ne_zero hm0
  -- a vertex of the strict inside of level `m - 1` has no kept flag or cell
  have key : v ∈ (d.sph o).insideV ⟨m - 1, hi⟩ → v ∉ ((d.sph o).D ⟨m - 1, hi⟩).verts →
      False := by
    intro hvi hvD
    rcases hflag with ⟨z, hz, hl⟩ | ⟨k, hk, hvk⟩
    · exact (d.sph o).not_both _ ((d.sph o).flag_inside hvi hvD hl) (hz hi hpos)
    · exact (d.sph o).not_both _ ((d.sph o).face_side hvi hvD hvk) (hk hi hpos)
  have hrim : v ∈ ((d.sph o).D ⟨m - 1, hi⟩).verts → v ∈ d.rimS m o := fun hD => by
    unfold rimS
    rw [if_neg hm0]
    exact ⟨hi, hD⟩
  rcases hv with hV | ⟨o', h', _, hvi⟩
  · have hp := d.Vout_meet o v hV hdrawn
    exact (key ((d.sph o).insideV_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
      ((d.sph o).ports_insideV hp)) ((d.sph o).ports_off_D hp _)).elim
  · by_cases hoo : o' = o
    · subst hoo
      by_cases hD : v ∈ ((d.sph o').D ⟨m - 1, hi⟩).verts
      · exact hrim hD
      · exact (key hvi hD).elim
    · have hf := d.foreign o o' (Ne.symm hoo) v ((d.sph o').insideV_mono
        (Fin.mk_le_mk.mpr (by wr_omega)) hvi)
      rcases hdrawn with hnode | ⟨c', hc', hvc'⟩
      · exact (hf.1 hnode).elim
      · exact (hf.2 c' hc' hvc').elim

theorem ctrV_lt {m : ℕ} {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
    {o : Fin κ.openings} : ∀ v ∈ d.ctrV m Z₂ side o, v < S.graph.n :=
  fun _ hv => (d.regV_lt_Z hv.1).1

theorem ctrE_lt {m : ℕ} {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
    {o : Fin κ.openings} : ∀ e ∈ d.ctrE m Z₂ side o, e < S.graph.m :=
  fun _ he => (d.regE_ends he.1).1

/-- A vertex that is not a node lies in at most one cell. -/
theorem D_cell_unique {o : Fin κ.openings} {v : ℕ}
    (hnode : ¬ (d.sph o).M.IsNode v) {k k' : Fin (d.sph o).cells.length}
    (hk : v ∈ (d.sph o).cells[k].verts) (hk' : v ∈ (d.sph o).cells[k'].verts) : k = k' := by
  by_contra hne
  exact hnode ((d.sph o).cell_sh k k' hne v hk hk')

/-- The conditions of `BandSphere.child` for the center `ctrV`, `ctrE`. -/
theorem ctr_conds {m : ℕ} (hm : m ≤ 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) (o : Fin κ.openings) :
    (∀ v ∈ (d.sph o).rimN m, v ∈ d.ctrV m Z₂ side o) ∧
    (∀ e ∈ d.ctrE m Z₂ side o, ∃ h : e < S.graph.m,
      (S.graph.edge ⟨e, h⟩).1 ∈ d.ctrV m Z₂ side o ∧
      (S.graph.edge ⟨e, h⟩).2 ∈ d.ctrV m Z₂ side o) ∧
    (∀ v ∈ d.ctrV m Z₂ side o, ∀ z, (d.sph o).outM m z → (d.sph o).M.lab z = some v →
      v ∈ (d.sph o).rimN m) := by
  have hrimS_rimN : ∀ v, v ∈ d.rimS m o → (d.sph o).M.IsNode v → v ∈ (d.sph o).rimN m := by
    intro v hv hnode
    unfold rimS at hv
    unfold BandSphere.rimN
    split_ifs at hv ⊢ with hm0
    · exact hv
    · obtain ⟨h, hD⟩ := hv
      exact ⟨h, hD, hnode⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hS := d.rimN_rimS hv
    exact ⟨d.rimS_regV hS, fun hz => (hA.1 v hz).2 o hS, hA.2.1 o v hS, fun _ _ _ => hv⟩
  · rintro e ⟨hR', ⟨h, hz1, hz2, hs⟩, hcell⟩
    obtain ⟨h', hr1, hr2⟩ := d.regE_ends hR'
    have hs2 := (hA.2.2 e hR' h hz1 hz2).symm.trans hs
    -- an end of `e` in a kept cell is a boundary cycle node
    have hend : ∀ v, (v = (S.graph.edge ⟨e, h⟩).1 ∨ v = (S.graph.edge ⟨e, h⟩).2) →
        ∀ k : Fin (d.sph o).cells.length, (d.sph o).outM m ((d.sph o).refs k).faceA →
          v ∈ (d.sph o).cells[k].verts → v ∈ (d.sph o).rimN m := by
      intro v hve k hk hvk
      have hvR : v ∈ d.regV m := by
        rcases hve with rfl | rfl
        · exact hr1
        · exact hr2
      have hS := d.reg_out_rim hm hvR (Or.inr ⟨k, hk, hvk⟩)
      by_cases hnode : (d.sph o).M.IsNode v
      · exact hrimS_rimN v hS hnode
      exfalso
      have hve' : v ∈ (S.graph.edge ⟨e, h⟩).1 :: [(S.graph.edge ⟨e, h⟩).2] := by
        rcases hve with rfl | rfl <;> simp
      have hm0 : m ≠ 0 := by
        rintro rfl
        unfold rimS at hS
        rw [if_pos rfl] at hS
        exact hnode ((d.sph o).ports_node hS)
      have hi : m - 1 < 3 * n + 2 := by wr_omega
      rcases hR' with hE | ⟨o', h'', hpos, hei⟩
      · obtain ⟨_, h1, h2⟩ := d.Eout_sub e hE
        have hV : v ∈ d.Vout := by
          rcases hve with rfl | rfl
          · exact h1
          · exact h2
        exact hnode ((d.sph o).ports_node
          (d.Vout_meet o v hV (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)))
      · obtain ⟨_, hi1, hi2⟩ := (d.sph o').insideE_ends hei
        have hvi : v ∈ (d.sph o').insideV ⟨m - 1, h''⟩ := by
          rcases hve with rfl | rfl
          · exact hi1
          · exact hi2
        by_cases hoo : o' = o
        · subst hoo
          rcases hei with ⟨k', hk', hek'⟩ | hD
          · obtain ⟨_, he1, he2⟩ := (d.sph o').cell_edges _ (List.getElem_mem k'.2) e hek'
            have hvk' : v ∈ (d.sph o').cells[k'].verts := by
              rcases hve with rfl | rfl
              · exact he1
              · exact he2
            have := d.D_cell_unique hnode hvk hvk'
            subst this
            exact (d.sph o').not_both _ hk' (hk h'' hpos)
          · obtain ⟨k', hk'⟩ := (d.sph o').D_cov _ e hD
            obtain ⟨_, he1, he2⟩ := (d.sph o').cell_edges _ (List.getElem_mem k'.2) e hk'
            have hvk' : v ∈ (d.sph o').cells[k'].verts := by
              rcases hve with rfl | rfl
              · exact he1
              · exact he2
            have := d.D_cell_unique hnode hvk hvk'
            subst this
            exact hcell k hk hk'
        · exact (d.foreign o o' (Ne.symm hoo) v ((d.sph o').insideV_mono
            (Fin.mk_le_mk.mpr (by wr_omega)) hvi)).2 _ (List.getElem_mem k.2) hvk
    refine ⟨h, ⟨hr1, hz1, hs, fun k hk hvk => hend _ (Or.inl rfl) k hk hvk⟩,
      ⟨hr2, hz2, hs2, fun k hk hvk => hend _ (Or.inr rfl) k hk hvk⟩⟩
  · rintro v ⟨hR', _, _, _⟩ z hz hl
    exact hrimS_rimN v (d.reg_out_rim hm hR' (Or.inl ⟨z, hz, hl⟩)) ⟨z, hl⟩

/-- **The vertices of the child of `o` are the vertices of its vortex cell in `B`.** -/
theorem child_holeV {m : ℕ} (hm : m ≤ 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) (o : Fin κ.openings)
    (v : ℕ) :
    ((∃ z, (d.sph o).outM m z ∧ ((d.sph o).inTop z ∨
        (d.sph o).M.OnCycle ((d.sph o).Γ (BandSphere.top n)) z) ∧ (d.sph o).M.lab z = some v) ∨
      v ∈ d.ctrV m Z₂ side o ∨
      ∃ k : Fin (d.sph o).cells.length, (d.sph o).outM m ((d.sph o).refs k).faceA ∧
        (d.sph o).inTop ((d.sph o).refs k).faceA ∧ v ∈ (d.sph o).cells[k].verts) ↔
    v ∈ d.holeV m Z₂ side o := by
  have hreg : v ∈ d.regV m → v ∈ d.rimS m o → v ∈ d.holeV m Z₂ side o := fun hR' hS =>
    Or.inr ⟨hR', fun hz => (hA.1 v hz).2 o hS, hA.2.1 o v hS⟩
  constructor
  · rintro (⟨z, hz, hzt, hl⟩ | hv | ⟨k, hk, hkt, hvk⟩)
    · by_cases hR' : v ∈ d.regV m
      · exact hreg hR' (d.reg_out_rim hm hR' (Or.inl ⟨z, hz, hl⟩))
      · exact Or.inl ⟨Or.inl ⟨z, hzt, hl⟩, hR'⟩
    · exact Or.inr ⟨hv.1, hv.2.1, hv.2.2.1⟩
    · by_cases hR' : v ∈ d.regV m
      · exact hreg hR' (d.reg_out_rim hm hR' (Or.inr ⟨k, hk, hvk⟩))
      · exact Or.inl ⟨Or.inr ⟨k, hkt, hvk⟩, hR'⟩
  · rintro (⟨hC, hR'⟩ | ⟨hR', hz, hs⟩)
    · -- the vortex outside the region is kept
      have hout : ∀ z, (∀ h : m - 1 < 3 * n + 2, 0 < m →
          ¬ onChosenSide (d.sph o).M.toMap ((d.sph o).Γ ⟨m - 1, h⟩) (d.sph o).fOpen z) →
          (d.sph o).outM m z := fun z hz h hpos =>
        ((d.sph o).two_sides _ z).resolve_left (hz h hpos)
      rcases hC with ⟨z, hzt, hl⟩ | ⟨k, hkt, hvk⟩
      · refine Or.inl ⟨z, hout z fun h hpos hin => hR' (Or.inr ⟨o, h, hpos, Or.inl ⟨z, hin, hl⟩⟩),
          hzt, hl⟩
      · exact Or.inr (Or.inr ⟨k, hout _ fun h hpos hin =>
          hR' (Or.inr ⟨o, h, hpos, Or.inr (Or.inl ⟨k, hin, hvk⟩)⟩), hkt, hvk⟩)
    · by_cases hc : ∀ k : Fin (d.sph o).cells.length, (d.sph o).outM m ((d.sph o).refs k).faceA →
          v ∈ (d.sph o).cells[k].verts → v ∈ (d.sph o).rimN m
      · exact Or.inr (Or.inl ⟨hR', hz, hs, hc⟩)
      push Not at hc
      obtain ⟨k, hk, hvk, hnot⟩ := hc
      have hS := d.reg_out_rim hm hR' (Or.inr ⟨k, hk, hvk⟩)
      unfold rimS at hS
      unfold BandSphere.rimN at hnot
      split_ifs at hS hnot with hm0
      · exact (hnot hS).elim
      · obtain ⟨h, hD⟩ := hS
        have hnode : ¬ (d.sph o).M.IsNode v := fun hn => hnot ⟨h, hD, hn⟩
        obtain ⟨k', hvk', e, he, hek'⟩ := (d.sph o).cell_of_D hD
        have := d.D_cell_unique hnode hvk hvk'
        subst this
        exact Or.inr (Or.inr ⟨k, hk, (d.sph o).cells_in_face (lt_top_of_le hm h) he hek', hvk⟩)

/-- **The edges of the child of `o` are the edges of its vortex cell in `B`.** -/
theorem child_holeE {m : ℕ} (hm : m ≤ 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) (o : Fin κ.openings)
    (e : ℕ) :
    (e ∈ d.ctrE m Z₂ side o ∨
      ∃ k : Fin (d.sph o).cells.length, (d.sph o).outM m ((d.sph o).refs k).faceA ∧
        (d.sph o).inTop ((d.sph o).refs k).faceA ∧ e ∈ (d.sph o).cells[k].edges) ↔
    e ∈ d.holeE m Z₂ side o := by
  constructor
  · rintro (⟨hR', hx, _⟩ | ⟨k, hk, hkt, hek⟩)
    · exact Or.inr ⟨hR', hx⟩
    · by_cases hR' : e ∈ d.regE m
      · obtain ⟨h, hr1, hr2⟩ := d.regE_ends hR'
        obtain ⟨_, he1, he2⟩ := (d.sph o).cell_edges _ (List.getElem_mem k.2) e hek
        have hS1 := d.reg_out_rim hm hr1 (Or.inr ⟨k, hk, he1⟩)
        have hS2 := d.reg_out_rim hm hr2 (Or.inr ⟨k, hk, he2⟩)
        exact Or.inr ⟨hR', h, fun hz => (hA.1 _ hz).2 o hS1, fun hz => (hA.1 _ hz).2 o hS2,
          hA.2.1 o _ hS1⟩
      · exact Or.inl ⟨⟨k, hkt, hek⟩, hR'⟩
  · rintro (⟨⟨k, hkt, hek⟩, hR'⟩ | ⟨hR', h, hz1, hz2, hs⟩)
    · refine Or.inr ⟨k, fun h hpos => ((d.sph o).two_sides _ _).resolve_left
        (fun hin => hR' (Or.inr ⟨o, h, hpos, Or.inl ⟨k, hin, hek⟩⟩)), hkt, hek⟩
    · by_cases hc : ∀ k : Fin (d.sph o).cells.length,
          (d.sph o).outM m ((d.sph o).refs k).faceA → e ∉ (d.sph o).cells[k].edges
      · exact Or.inl ⟨hR', ⟨h, hz1, hz2, hs⟩, hc⟩
      push Not at hc
      obtain ⟨k, hk, hek⟩ := hc
      refine Or.inr ⟨k, hk, ?_, hek⟩
      rcases hR' with hE | ⟨o', h', hpos, hei⟩
      · exact (d.cells_Eout o _ (List.getElem_mem k.2) e hek hE).elim
      · by_cases hoo : o' = o
        · subst hoo
          rcases hei with ⟨k', hk', hek'⟩ | hD
          · have : k' = k := by
              by_contra hne
              exact (d.sph o').cell_edisj k' k hne e hek' hek
            subst this
            exact ((d.sph o').not_both _ hk' (hk h' hpos)).elim
          · exact (d.sph o').cells_in_face (lt_top_of_le hm h') hD hek
        · obtain ⟨_, hi1, _⟩ := (d.sph o').insideE_ends hei
          obtain ⟨_, he1, _⟩ := (d.sph o).cell_edges _ (List.getElem_mem k.2) e hek
          exact ((d.foreign o o' (Ne.symm hoo) _ ((d.sph o').insideV_mono
            (Fin.mk_le_mk.mpr (by wr_omega)) hi1)).2 _ (List.getElem_mem k.2) he1).elim

/-- **The child of opening `o`** for an assignment at level `m`: `BandSphere.child` with the
center `ctrV`, `ctrE`. -/
theorem childOf {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) (o : Fin κ.openings) :
    Nonempty ((d.sph o).SphereChild m q (by wr_omega) (setList S.graph.n (d.ctrV m Z₂ side o))
      (setList S.graph.m (d.ctrE m Z₂ side o)) (d.rev o)) := by
  have hm : m ≤ 3 * n := by wr_omega
  obtain ⟨c1, c3, c5⟩ := d.ctr_conds hm hA o
  have hV := fun v => mem_setList (v := v) (d.ctrV_lt (m := m) (Z₂ := Z₂) (side := side) (o := o))
  have hE := fun e => mem_setList (v := e) (d.ctrE_lt (m := m) (Z₂ := Z₂) (side := side) (o := o))
  refine (d.sph o).child m q (by wr_omega) _ _ (d.rev o)
    (fun v hv => (hV v).mpr (c1 v hv))
    (fun v hv => d.ctrV_lt v ((hV v).mp hv))
    (fun e he => by
      obtain ⟨h, h1, h2⟩ := c3 e ((hE e).mp he)
      exact ⟨h, (hV _).mpr h1, (hV _).mpr h2⟩)
    (fun e he k hk => ((hE e).mp he).2.2 k hk)
    (fun v hv z hz hl => c5 v ((hV v).mp hv) z hz hl)
    (fun k hk v hv hvk => ((hV v).mp hv).2.2.2 k hk hvk)

theorem childOf_verts {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) {o : Fin κ.openings}
    (ch : (d.sph o).SphereChild m q (by wr_omega) (setList S.graph.n (d.ctrV m Z₂ side o))
      (setList S.graph.m (d.ctrE m Z₂ side o)) (d.rev o)) (v : ℕ) :
    v ∈ ch.H_c.verts ↔ v ∈ d.holeV m Z₂ side o := by
  rw [ch.hH_verts v, mem_setList d.ctrV_lt]
  exact d.child_holeV (by wr_omega) hA o v

theorem childOf_edges {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) {o : Fin κ.openings}
    (ch : (d.sph o).SphereChild m q (by wr_omega) (setList S.graph.n (d.ctrV m Z₂ side o))
      (setList S.graph.m (d.ctrE m Z₂ side o)) (d.rev o)) (e : ℕ) :
    e ∈ ch.H_c.edges ↔ e ∈ d.holeE m Z₂ side o := by
  rw [ch.hH_edges e, mem_setList d.ctrE_lt]
  exact d.child_holeE (by wr_omega) hA o e

end BandSphereData

end

end MinorDecomp
