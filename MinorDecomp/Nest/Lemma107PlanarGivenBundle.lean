module

public import MinorDecomp.Nest.Lemma107PlanarGivenCut
import all MinorDecomp.Nest.Lemma107PlanarSphere
import MinorDecomp.Wram.FastArithHook

/-!
# Explicit Planar Band Sphere Bundle (`Lemma107PlanarGivenBundle`)

Bundles the explicit sphere-peel witnesses (`PlanarSpherePeelExplicit`) and explicit two-hole
host-peel witness (`PlanarHostPeelExplicit`) produced by `cutPlanarOpeningSphere_explicit` and
`planarHost_of_cuts_explicit` (`Nest/Lemma107PlanarGivenCut.lean`), and proves
`planarBandSphereBundle_explicit`: given any `(out, extra)`, constructs a `PlanarBandSphereBundle`
whose opening spheres and two-hole host are literally those explicit `splitSide` cuts of
`out.rbm.rb.M_ref`.
-/

namespace MinorDecomp

@[expose] public section

open Classical

/-- Explicit single-`splitSide` witness for an opening sphere `sph` peeled from `M` along
`Γ_other` on the side of `fOut`. -/
structure PlanarSpherePeelExplicit (G : Graph) (n : ℕ) (M : NodeMap)
    (fOpen fOut : Fin M.F) (surfCells : List Cell)
    (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (Γ : Fin (3 * n + 2) → List (Fin M.F)) (Γ_other : List (Fin M.F))
    (sph : BandSphere G n) where
  hM : M.IsValid
  hχ : M.eulerChar = 2
  hΓother : M.IsCycle Γ_other
  hfOpen_on : onChosenSide M.toMap Γ_other fOut fOpen
  hΓ_on : ∀ i, ∀ c ∈ Γ i,
    onChosenSide M.toMap Γ_other fOut c ∧ onChosenSide M.toMap Γ_other fOut (M.t2 c)
  hM_eq : sph.M = M.splitSide hM hχ Γ_other hΓother fOut
  hfOpen_eq : sph.fOpen.1 = (M.toMap.splitIn hM.1 hχ Γ_other hΓother fOut fOpen (Or.inl hfOpen_on)).1
  hfOut_eq : sph.fOut.1 = (M.toMap.splitIn hM.1 hχ Γ_other hΓother fOut fOut (Or.inl (Relation.EqvGen.refl _))).1
  hcells_len : sph.cells.length =
    ((List.finRange surfCells.length).filter fun k =>
      decide (onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA ∧
        onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB)).length
  hcells_get : ∀ j : Fin sph.cells.length,
    let keepK := (List.finRange surfCells.length).filter fun k =>
      decide (onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA ∧
        onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB)
    let k := keepK[j.1]'(hcells_len ▸ j.2)
    ∃ (hA : onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA)
      (hB : onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB),
      sph.cells[j] = ⟨surfCells[k].ports, surfCells[k].verts, surfCells[k].edges,
        (M.toMap.splitIn hM.1 hχ Γ_other hΓother fOut (surfRefs k).faceA (Or.inl hA)).1⟩ ∧
      (sph.refs j).faceA.1 =
        (M.toMap.splitIn hM.1 hχ Γ_other hΓother fOut (surfRefs k).faceA (Or.inl hA)).1 ∧
      (sph.refs j).faceB.1 =
        (M.toMap.splitIn hM.1 hχ Γ_other hΓother fOut (surfRefs k).faceB (Or.inl hB)).1 ∧
      ∀ a ∈ surfCells[k].ports, ∀ b ∈ surfCells[k].ports, a ≠ b →
        ∃ hc : onChosenSide M.toMap Γ_other fOut ((surfRefs k).chord a b),
          ((sph.refs j).chord a b).1 =
            (M.toMap.splitIn hM.1 hχ Γ_other hΓother fOut ((surfRefs k).chord a b) (Or.inl hc)).1
  hΓ_eq : ∀ i, (sph.Γ i).map Fin.val =
    ((Γ i).pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ_other hΓother fOut c
      (Or.inl (hΓ_on i c hc).1)) (fun _ h => h)).map Fin.val

/-- Explicit double-`splitSide` witness for the two-hole host rendition `host` peeled from `M` along
`Γ₁` and then lifted `Γ₂`. -/
structure PlanarHostPeelExplicit (M : NodeMap) (outer : Fin M.F) (surfCells : List Cell)
    (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (Γ₁ Γ₂ : List (Fin M.F)) (topL0 topL1 : List ℕ)
    (host : Rendition) (hole0 hole1 : ℕ) where
  hM : M.IsValid
  hχ : M.eulerChar = 2
  hΓ1 : M.IsCycle Γ₁
  hΓ2_on : ∀ c ∈ Γ₂, onChosenSide M.toMap Γ₁ outer c ∧ onChosenSide M.toMap Γ₁ outer (M.t2 c)
  hM1 : (M.splitSide hM hχ Γ₁ hΓ1 outer).IsValid
  hχ1 : (M.splitSide hM hχ Γ₁ hΓ1 outer).eulerChar = 2
  hΓ2' : (M.splitSide hM hχ Γ₁ hΓ1 outer).IsCycle
    (Γ₂.pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer c (Or.inl (hΓ2_on c hc).1)) (fun _ h => h))
  hhole11_in2 : onChosenSide (M.splitSide hM hχ Γ₁ hΓ1 outer).toMap
    (Γ₂.pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer c (Or.inl (hΓ2_on c hc).1)) (fun _ h => h))
    (M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer outer (Or.inl (Relation.EqvGen.refl _)))
    (M.toMap.splitBdryFlag hM.1 hχ Γ₁ hΓ1 outer)
  hhost_map :
    let M₁ := M.splitSide hM hχ Γ₁ hΓ1 outer
    let outer₁ := M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer outer (Or.inl (Relation.EqvGen.refl _))
    let Γ₂' := Γ₂.pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer c (Or.inl (hΓ2_on c hc).1)) (fun _ h => h)
    host.map = M₁.splitSide hM1 hχ1 Γ₂' hΓ2' outer₁
  hhost_outer :
    let M₁ := M.splitSide hM hχ Γ₁ hΓ1 outer
    let outer₁ := M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer outer (Or.inl (Relation.EqvGen.refl _))
    let Γ₂' := Γ₂.pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer c (Or.inl (hΓ2_on c hc).1)) (fun _ h => h)
    host.outer = (M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2' outer₁ outer₁ (Or.inl (Relation.EqvGen.refl _))).1
  hhost_center : host.center = 0
  outCells : List Cell
  hout_len : outCells.length =
    ((List.finRange surfCells.length).filter fun k =>
      decide (onChosenSide M.toMap Γ₁ outer (surfRefs k).faceA ∧
        onChosenSide M.toMap Γ₂ outer (surfRefs k).faceA)).length
  hhost_cells :
    let M₁ := M.splitSide hM hχ Γ₁ hΓ1 outer
    let outer₁ := M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer outer (Or.inl (Relation.EqvGen.refl _))
    let hole₁₁ := M.toMap.splitBdryFlag hM.1 hχ Γ₁ hΓ1 outer
    let Γ₂' := Γ₂.pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer c (Or.inl (hΓ2_on c hc).1)) (fun _ h => h)
    let hole₁₂ := M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2' outer₁ hole₁₁ (Or.inl hhole11_in2)
    let hole₂₂ := M₁.toMap.splitBdryFlag hM1.1 hχ1 Γ₂' hΓ2' outer₁
    host.cells = outCells ++ [⟨topL0, topL0, [], hole₁₂.1⟩, ⟨topL1.reverse, topL1.reverse, [], hole₂₂.1⟩]
  hhole0 : hole0 = outCells.length
  hhole1 : hole1 = outCells.length + 1
  hout_get : ∀ j : Fin outCells.length,
    let M₁ := M.splitSide hM hχ Γ₁ hΓ1 outer
    let outer₁ := M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer outer (Or.inl (Relation.EqvGen.refl _))
    let Γ₂' := Γ₂.pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer c (Or.inl (hΓ2_on c hc).1)) (fun _ h => h)
    let keepK := (List.finRange surfCells.length).filter fun k =>
      decide (onChosenSide M.toMap Γ₁ outer (surfRefs k).faceA ∧
        onChosenSide M.toMap Γ₂ outer (surfRefs k).faceA)
    let k := keepK[j.1]'(hout_len ▸ j.2)
    ∃ (h1 : onChosenSide M.toMap Γ₁ outer (surfRefs k).faceA)
      (h2 : onChosenSide M₁.toMap Γ₂' outer₁ (M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer (surfRefs k).faceA (Or.inl h1))),
      outCells[j] = ⟨surfCells[k].ports, surfCells[k].verts, surfCells[k].edges,
        (M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2' outer₁
          (M.toMap.splitIn hM.1 hχ Γ₁ hΓ1 outer (surfRefs k).faceA (Or.inl h1)) (Or.inl h2)).1⟩

end

public section

set_option maxHeartbeats 1600000 in
/-- **Explicit `PlanarBandSphereBundle` from `(out, extra)`:** builds the bundle using
`cutPlanarOpeningSphere_explicit` and `planarHost_of_cuts_explicit`, returning explicit peel
witnesses for both opening spheres and the two-hole host. -/
theorem planarBandSphereBundle_explicit {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (R_crop : Fin kR → Path) (guards : List Path)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards)
    (extra : PlanarBandStepExtra T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out) :
    ∃ b : PlanarBandSphereBundle T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out extra,
      Nonempty (PlanarSpherePeelExplicit S.graph n out.rbm.rb.M_ref out.rbm.rb.f_open₁ out.rbm.rb.outer_ref
        out.rbm.rb.surfCells out.rbm.rb.surfRefs out.Γ1 (out.Γ2 (BandSphere.top n)) (b.sph 0)) ∧
      Nonempty (PlanarSpherePeelExplicit S.graph n out.rbm.rb.M_ref out.rbm.rb.f_open₂ out.rbm.rb.outer_ref
        out.rbm.rb.surfCells out.rbm.rb.surfRefs out.Γ2 (out.Γ1 (BandSphere.top n)) (b.sph 1)) ∧
      Nonempty (PlanarHostPeelExplicit out.rbm.rb.M_ref out.rbm.rb.outer_ref
        out.rbm.rb.surfCells out.rbm.rb.surfRefs (out.Γ1 (BandSphere.top n)) (out.Γ2 (BandSphere.top n))
        (b.sph 0).topList (b.sph 1).topList b.host (b.hole 0).1 (b.hole 1).1) := by
  classical
  let g : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  have hg_val : g.1 = c + Wall.lemma106L p + 1 := rfl
  let rc := out.rc; let rect := out.rect; let rb := out.rbm.rb; let M := rb.M_ref
  let top : Fin (3 * n + 2) := BandSphere.top n
  have htop_val : top.1 = 3 * n + 1 := rfl
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨hI_sub, hO_sub, hIO_inter, hIO_covV, hIO_disjE, hIO_covE, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hcells_edges_S : ∀ cl ∈ rb.surfCells, ∀ e ∈ cl.edges,
      ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ cl.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ cl.verts :=
    fun cl hcl e he => let ⟨hlt, _, h1, h2⟩ := rb.hcells_edges cl hcl e he; ⟨hlt, h1, h2⟩
  have hcells_edisj_S : ∀ k₁ k₂ : Fin rb.surfCells.length, k₁ ≠ k₂ →
      ∀ e, e ∈ rb.surfCells[k₁].edges → e ∉ rb.surfCells[k₂].edges := fun k₁ k₂ hne e h1 h2 => by
    obtain ⟨_, he_or, _, _⟩ := rb.hcells_edges _ (List.getElem_mem k₁.2) e h1
    obtain ⟨k, _, huniq⟩ := rb.hcells_cov e he_or
    exact hne ((huniq k₁ h1).trans (huniq k₂ h2).symm)
  have hnodes_lt : ∀ v, M.IsNode v → v < S.graph.n := fun v hv => by
    rcases (rb.hnodes v).mp hv with h1 | ⟨u, hu, rfl⟩
    · exact hO_sub.1 _ (rc.hM_out_nodes v h1)
    · exact rc.emb.hv_lt u (out.st.hV_sub (rect.hV_sub_st (rect.hnodes_sub u hu))).1
  have hcells_nd_S : ∀ cl ∈ rb.surfCells,
      cl.ports.Nodup ∧ (∀ v ∈ cl.ports, v ∈ cl.verts) ∧ ∀ v ∈ cl.verts, v < S.graph.n := fun cl hcl => by
    obtain ⟨hnd, hps⟩ := rb.hcells_nd cl hcl
    refine ⟨hnd, hps, fun v hv => ?_⟩
    rcases rb.hcells_verts_sub cl hcl v hv with hO | ⟨u, hu, rfl⟩
    · exact hO_sub.1 v hO
    · exact rc.emb.hv_lt u (out.st.hV_sub (rect.hV_sub_st hu)).1
  let ports0 : List ℕ := [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ out.inG1.reverse
  let ports1 : List ℕ := [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ out.inG2.reverse
  have hsimple_face_nd : ∀ (f : Fin M.F) (ps : List ℕ), M.IsSimpleFace f → M.faceLabs f = ps.map some → ps.Nodup := by
    intro f ps hsf hl
    have hlen : M.faceLength f = ps.length := by
      have := congrArg List.length hl; simpa [NodeMap.faceLabs, Map.faceFlags] using this
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < M.faceLength f := hlen.symm ▸ i.2
    have hj : j.1 < M.faceLength f := hlen.symm ▸ j.2
    have hgi : M.lab (M.faceStep^[i.1] f) = some (ps[i.1]'i.2) := by
      have := congrArg (fun l => l[i.1]?) hl
      simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem?_map, List.getElem?_ofFn,
        dite_eq_left, hi, List.getElem?_eq_getElem i.2, Option.map_some] at this
      exact Option.some.inj this
    have hgj : M.lab (M.faceStep^[j.1] f) = some (ps[j.1]'j.2) := by
      have := congrArg (fun l => l[j.1]?) hl
      simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem?_map, List.getElem?_ofFn,
        dite_eq_left, hj, List.getElem?_eq_getElem j.2, Option.map_some] at this
      exact Option.some.inj this
    have hgj' : M.lab (M.faceStep^[j.1] f) = some (ps[i.1]'i.2) := by rw [hgj]; congr 1; exact hij.symm
    exact Fin.ext (Fin.mk.inj (hsf.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (rb.hvalid.2.2 _ _ _ hgi hgj')))
  have hports0_nd : ports0.Nodup := hsimple_face_nd rb.f_open₁ ports0 rb.hsop1 rb.hlop1
  have hports1_nd : ports1.Nodup := hsimple_face_nd rb.f_open₂ ports1 rb.hsop2 rb.hlop2
  have hports0_app : M.AppearsAround rb.f_open₁ ports0 := NodeMap.appearsAround_of_faceLabs rb.hlop1
  have hports1_app : M.AppearsAround rb.f_open₂ ports1 := NodeMap.appearsAround_of_faceLabs rb.hlop2
  have hΓ1_on_out2 : ∀ i, ∀ c ∈ out.Γ1 i,
      onChosenSide M.toMap (out.Γ2 top) rb.outer_ref c ∧
      onChosenSide M.toMap (out.Γ2 top) rb.outer_ref (M.t2 c) := by
    intro i c hc
    have hnot_on2 : ¬ M.OnCycle (out.Γ2 top) c := fun ⟨d, hd, hse⟩ => by
      obtain ⟨v1, hv1, hl1⟩ := ((out.hΓ_props i).2.2.2.2.1 c hc).1
      obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := (out.hΓ_props top).2.2.2.2.2.1 d hd
      rcases (M.toMap.sameEdge_iff rb.hvalid.1).mp hse with h | h | h | h
      · exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu1)) ▸ hu1)
      · exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu2)) ▸ hu2)
      · exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ (rb.hvalid.2.1 d).2.trans hlu1)) ▸ hu1)
      · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [rb.hvalid.1.t0_t2, (rb.hvalid.2.1 _).2]; exact hlu2
        exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlt)) ▸ hu2)
    have h1 : onChosenSide M.toMap (out.Γ2 top) rb.outer_ref c := by
      rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props top).2.1 (out.hsep top).2.2.2 c with hf | ho
      · have hc_out1 := (out.hmutual i top).1 c hf
        have ht2_f : M.SameFaceSide (out.Γ2 top) (M.t2 c) rb.f_open₂ :=
          Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on2⟩))) hf
        have ht2_out1 := (out.hmutual i top).1 (M.t2 c) ht2_f
        have hopp := (M.toMap.cycle_two_sides rb.hvalid.1 rb.hchi (out.hΓ_props i).1).2.1 c hc
        exact (hopp (Relation.EqvGen.trans _ rb.outer_ref _ hc_out1.1 ht2_out1.1.symm)).elim
      · exact ho
    exact ⟨h1, Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on2⟩))) h1⟩
  have hΓ2_on_out1 : ∀ i, ∀ c ∈ out.Γ2 i,
      onChosenSide M.toMap (out.Γ1 top) rb.outer_ref c ∧
      onChosenSide M.toMap (out.Γ1 top) rb.outer_ref (M.t2 c) := by
    intro i c hc
    have hnot_on1 : ¬ M.OnCycle (out.Γ1 top) c := fun ⟨d, hd, hse⟩ => by
      obtain ⟨v2, hv2, hl2⟩ := ((out.hΓ_props i).2.2.2.2.2.1 c hc).1
      obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := (out.hΓ_props top).2.2.2.2.1 d hd
      rcases (M.toMap.sameEdge_iff rb.hvalid.1).mp hse with h | h | h | h
      · exact Set.disjoint_left.mp (out.hD12_disj top i) (Option.some.inj (hl2.symm.trans (h ▸ hlu1)) ▸ hu1) hv2
      · exact Set.disjoint_left.mp (out.hD12_disj top i) (Option.some.inj (hl2.symm.trans (h ▸ hlu2)) ▸ hu2) hv2
      · exact Set.disjoint_left.mp (out.hD12_disj top i) (Option.some.inj (hl2.symm.trans (h ▸ (rb.hvalid.2.1 d).2.trans hlu1)) ▸ hu1) hv2
      · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [rb.hvalid.1.t0_t2, (rb.hvalid.2.1 _).2]; exact hlu2
        exact Set.disjoint_left.mp (out.hD12_disj top i) (Option.some.inj (hl2.symm.trans (h ▸ hlt)) ▸ hu2) hv2
    have h1 : onChosenSide M.toMap (out.Γ1 top) rb.outer_ref c := by
      rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props top).1 (out.hsep top).2.1 c with hf | ho
      · have hc_out2 := (out.hmutual top i).2 c hf
        have ht2_f : M.SameFaceSide (out.Γ1 top) (M.t2 c) rb.f_open₁ :=
          Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on1⟩))) hf
        have ht2_out2 := (out.hmutual top i).2 (M.t2 c) ht2_f
        have hopp := (M.toMap.cycle_two_sides rb.hvalid.1 rb.hchi (out.hΓ_props i).2.1).2.1 c hc
        exact (hopp (Relation.EqvGen.trans _ rb.outer_ref _ hc_out2.1 ht2_out2.1.symm)).elim
      · exact ho
    exact ⟨h1, Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on1⟩))) h1⟩
  have hΓ2top_on_out1i : ∀ i, ∀ c ∈ out.Γ2 top,
      onChosenSide M.toMap (out.Γ1 i) rb.outer_ref c ∧
      onChosenSide M.toMap (out.Γ1 i) rb.outer_ref (M.t2 c) := by
    intro i c hc
    have hnot_on1 : ¬ M.OnCycle (out.Γ1 i) c := fun ⟨d, hd, hse⟩ => by
      obtain ⟨v2, hv2, hl2⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c hc).1
      obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := (out.hΓ_props i).2.2.2.2.1 d hd
      rcases (M.toMap.sameEdge_iff rb.hvalid.1).mp hse with h | h | h | h
      · exact Set.disjoint_left.mp (out.hD12_disj i top) (Option.some.inj (hl2.symm.trans (h ▸ hlu1)) ▸ hu1) hv2
      · exact Set.disjoint_left.mp (out.hD12_disj i top) (Option.some.inj (hl2.symm.trans (h ▸ hlu2)) ▸ hu2) hv2
      · exact Set.disjoint_left.mp (out.hD12_disj i top) (Option.some.inj (hl2.symm.trans (h ▸ (rb.hvalid.2.1 d).2.trans hlu1)) ▸ hu1) hv2
      · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [rb.hvalid.1.t0_t2, (rb.hvalid.2.1 _).2]; exact hlu2
        exact Set.disjoint_left.mp (out.hD12_disj i top) (Option.some.inj (hl2.symm.trans (h ▸ hlt)) ▸ hu2) hv2
    have h1 : onChosenSide M.toMap (out.Γ1 i) rb.outer_ref c := by
      rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props i).1 (out.hsep i).2.1 c with hf | ho
      · have hc_out2 := (out.hmutual i top).2 c hf
        have ht2_f : M.SameFaceSide (out.Γ1 i) (M.t2 c) rb.f_open₁ :=
          Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on1⟩))) hf
        have ht2_out2 := (out.hmutual i top).2 (M.t2 c) ht2_f
        have hopp := (M.toMap.cycle_two_sides rb.hvalid.1 rb.hchi (out.hΓ_props top).2.1).2.1 c hc
        exact (hopp (Relation.EqvGen.trans _ rb.outer_ref _ hc_out2.1 ht2_out2.1.symm)).elim
      · exact ho
    exact ⟨h1, Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on1⟩))) h1⟩
  have hΓ1top_on_out2i : ∀ i, ∀ c ∈ out.Γ1 top,
      onChosenSide M.toMap (out.Γ2 i) rb.outer_ref c ∧
      onChosenSide M.toMap (out.Γ2 i) rb.outer_ref (M.t2 c) := by
    intro i c hc
    have hnot_on2 : ¬ M.OnCycle (out.Γ2 i) c := fun ⟨d, hd, hse⟩ => by
      obtain ⟨v1, hv1, hl1⟩ := ((out.hΓ_props top).2.2.2.2.1 c hc).1
      obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := (out.hΓ_props i).2.2.2.2.2.1 d hd
      rcases (M.toMap.sameEdge_iff rb.hvalid.1).mp hse with h | h | h | h
      · exact Set.disjoint_left.mp (out.hD12_disj top i) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu1)) ▸ hu1)
      · exact Set.disjoint_left.mp (out.hD12_disj top i) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu2)) ▸ hu2)
      · exact Set.disjoint_left.mp (out.hD12_disj top i) hv1 (Option.some.inj (hl1.symm.trans (h ▸ (rb.hvalid.2.1 d).2.trans hlu1)) ▸ hu1)
      · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [rb.hvalid.1.t0_t2, (rb.hvalid.2.1 _).2]; exact hlu2
        exact Set.disjoint_left.mp (out.hD12_disj top i) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlt)) ▸ hu2)
    have h1 : onChosenSide M.toMap (out.Γ2 i) rb.outer_ref c := by
      rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props i).2.1 (out.hsep i).2.2.2 c with hf | ho
      · have hc_out1 := (out.hmutual top i).1 c hf
        have ht2_f : M.SameFaceSide (out.Γ2 i) (M.t2 c) rb.f_open₂ :=
          Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on2⟩))) hf
        have ht2_out1 := (out.hmutual top i).1 (M.t2 c) ht2_f
        have hopp := (M.toMap.cycle_two_sides rb.hvalid.1 rb.hchi (out.hΓ_props top).1).2.1 c hc
        exact (hopp (Relation.EqvGen.trans _ rb.outer_ref _ hc_out1.1 ht2_out1.1.symm)).elim
      · exact ho
    exact ⟨h1, Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on2⟩))) h1⟩
  -- Explicit opening spheres via `cutPlanarOpeningSphere_explicit`:
  obtain ⟨cs0, hcs0_M, hcs0_ports, hcs0_fOpen, hcs0_fOut, hcs0_Γ, keep0, hkeep0, hcs0_len, hcs0_get⟩ :=
    cutPlanarOpeningSphere_explicit rb.hvalid rb.hchi rb.f_open₁ rb.outer_ref
      hnodes_lt rb.surfCells rb.surfRefs rb.hcells_ord hcells_nd_S rb.hrefs_faces_disj
      (fun k => ⟨(rb.hrefs_ne_spec k).2.2.1, (rb.hrefs_ne_spec k).2.2.2.1⟩)
      rb.hchords_disj hcells_edges_S hcells_edisj_S rb.hcells_node_port rb.hcells_shared
      ports0 hports0_nd hports0_app out.D1 out.Γ1
      (fun i => (out.hD_cyc i).1) (fun i j h => (out.hD_disj i j h).1)
      (fun i e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E i).1 e he); ⟨k, hk⟩)
      (fun v hv => ((extra.hports_off_all ⟨0, by wr_omega⟩).1 v hv).1)
      (fun i => (out.hΓ_props i).1) (fun i => (out.hΓ_len4 i).1)
      (fun i => (out.hΓ_props i).2.2.2.2.1) (fun i => (out.hΓ_props i).2.2.2.2.2.2.1)
      (fun i => (out.hpieces i).1) (fun i => (out.hsep i).2.1) (fun i j hij => (out.hnest i j hij).1)
      (out.D2 top) (out.Γ2 top) (out.hΓ_props top).2.1 (out.hΓ_props top).2.2.2.2.2.1
      (fun i => out.hD12_disj i top) (out.hsep top).2.2.1.symm
      hΓ1_on_out2 hΓ2top_on_out1i (fun i z hz => (out.hmutual i top).2 z hz |>.1)
  obtain ⟨cs1, hcs1_M, hcs1_ports, hcs1_fOpen, hcs1_fOut, hcs1_Γ, keep1, hkeep1, hcs1_len, hcs1_get⟩ :=
    cutPlanarOpeningSphere_explicit rb.hvalid rb.hchi rb.f_open₂ rb.outer_ref
      hnodes_lt rb.surfCells rb.surfRefs rb.hcells_ord hcells_nd_S rb.hrefs_faces_disj
      (fun k => ⟨(rb.hrefs_ne_spec k).2.2.2.2.1, (rb.hrefs_ne_spec k).2.2.2.2.2⟩)
      rb.hchords_disj hcells_edges_S hcells_edisj_S rb.hcells_node_port rb.hcells_shared
      ports1 hports1_nd hports1_app out.D2 out.Γ2
      (fun i => (out.hD_cyc i).2) (fun i j h => (out.hD_disj i j h).2)
      (fun i e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E i).2 e he); ⟨k, hk⟩)
      (fun v hv => ((extra.hports_off_all ⟨0, by wr_omega⟩).2 v hv).2)
      (fun i => (out.hΓ_props i).2.1) (fun i => (out.hΓ_len4 i).2)
      (fun i => (out.hΓ_props i).2.2.2.2.2.1) (fun i => (out.hΓ_props i).2.2.2.2.2.2.2)
      (fun i => (out.hpieces i).2) (fun i => (out.hsep i).2.2.2) (fun i j hij => (out.hnest i j hij).2)
      (out.D1 top) (out.Γ1 top) (out.hΓ_props top).1 (out.hΓ_props top).2.2.2.2.1
      (fun i => (out.hD12_disj top i).symm) (out.hsep top).1.symm
      hΓ2_on_out1 hΓ1top_on_out2i (fun i z hz => (out.hmutual top i).1 z hz |>.1)
  subst hkeep0; subst hkeep1
  let sph : Fin 2 → BandSphere S.graph n := fun o => if o.1 = 0 then cs0.sph else cs1.sph
  have hsph0 : sph 0 = cs0.sph := rfl
  have hsph1 : sph 1 = cs1.sph := rfl
  -- Reuse `buildPlanarBandSphereBundle` for `Vout`, `Eout`, `Vout_sub`, `Eout_sub`, `contact`, `ports_Vout`, `enclose_out`:
  obtain ⟨b₀⟩ := buildPlanarBandSphereBundle T hR hCyl arcChoice hn hs hN hc_room
    P_paths radX₀ radY₀ radG1 radG2 R_crop guards out extra
  have hports_eq : ∀ o : Fin 2, (sph o).ports = (b₀.sph o).ports := fun o => by
    rcases fin2_cases o with rfl | rfl
    · exact hcs0_ports.trans b₀.hports0_eq.symm
    · exact hcs1_ports.trans b₀.hports1_eq.symm
  let Vout : Set ℕ :=
    {v | v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∧ v ∉ out.Z1 ∧ v ∉ rc.emb.vEmb '' rect.V_rect} ∪
    {v | v ∈ (sph 0).ports} ∪ {v | v ∈ (sph 1).ports}
  let Eout : Set ℕ :=
    {e | ∃ h : e < S.graph.m, e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∧
      (S.graph.edge ⟨e, h⟩).1 ∉ out.Z1 ∧ (S.graph.edge ⟨e, h⟩).2 ∉ out.Z1 ∧
      e ∉ rc.emb.eEmb '' rect.E_rect}
  have hVout_eq_b0 : Vout = b₀.Vout := by
    rw [b₀.hVout_def]; simp only [Vout, hports_eq 0, hports_eq 1]; rfl
  have hEout_eq_b0 : Eout = b₀.Eout := b₀.hEout_def.symm
  have hVout_in_band : ∀ v ∈ Vout,
      (v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect) →
      v ∈ (sph 0).ports ∨ v ∈ (sph 1).ports := by
    intro v hv hband
    rcases hv with (hv_rem | hv0) | hv1
    · rcases hband with hvO | hvR
      · have hvΩ : v ∈ rc.Ω_g := (rc.hΩ_track v).mpr (hIO_inter ▸ ⟨hv_rem.1, hvO⟩)
        have hrot_mem : v ∈ rc.Ω_g.rotate out.shift := List.mem_rotate.mpr hvΩ
        rw [out.hrot] at hrot_mem
        simp only [List.mem_append, List.mem_singleton] at hrot_mem
        have hinXY_rect : ∀ u ∈ rect.inX ++ rect.inY, rc.emb.vEmb u ∈ rc.emb.vEmb '' rect.V_rect := fun u hu => by
          have hm : some u ∈ rect.M_rect.faceLabs rect.f_rect := by
            rw [rect.hf_labs]; apply List.mem_map_of_mem; rcases List.mem_append.mp hu with h | h <;> simp [h]
          obtain ⟨z, _, hlz⟩ := flag_of_faceLabs hm; exact ⟨u, rect.hnodes_sub u ⟨z, hlz⟩, rfl⟩
        rcases hrot_mem with ((((((rfl | hx) | rfl) | hg1) | rfl) | hy) | rfl) | hg2
        · exact Or.inr (by rw [hsph1, hcs1_ports]; simp [ports1, rc, rect])
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact (hv_rem.2.2 (hinXY_rect u (List.mem_append_left _ hu))).elim
        · exact Or.inl (by rw [hsph0, hcs0_ports]; simp [ports0, rc, rect])
        · exact Or.inl (by rw [hsph0, hcs0_ports]; simp [ports0, hg1])
        · exact Or.inl (by rw [hsph0, hcs0_ports]; simp [ports0, rc, rect])
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact (hv_rem.2.2 (hinXY_rect u (List.mem_append_right _ hu))).elim
        · exact Or.inr (by rw [hsph1, hcs1_ports]; simp [ports1, rc, rect])
        · exact Or.inr (by rw [hsph1, hcs1_ports]; simp [ports1, hg2])
      · exact (hv_rem.2.2 hvR).elim
    · exact Or.inl hv0
    · exact Or.inr hv1
  have hM_in_band : ∀ v, (M.IsNode v ∨ ∃ cl ∈ rb.surfCells, v ∈ cl.verts) →
      (v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect) ∧ v ∉ out.Z1 := by
    have hrect_noZ : ∀ v ∈ rc.emb.vEmb '' rect.V_rect, v ∉ out.Z1 := by
      rintro _ ⟨u, hu, rfl⟩ hz
      rw [out.hZ1_eq, Finset.mem_image] at hz; obtain ⟨z, hz, hzu⟩ := hz
      exact (out.st.hV_sub (rect.hV_sub_st hu)).2 (rc.emb.hv_inj (out.hZ_g_lt z hz).1 (out.st.hV_sub (rect.hV_sub_st hu)).1 hzu ▸ hz)
    intro v hv
    have hor : v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect := by
      rcases hv with hnd | ⟨cl, hcl, hvc⟩
      · rcases (rb.hnodes v).mp hnd with h1 | ⟨u, hu, rfl⟩
        · exact Or.inl (rc.hM_out_nodes v h1)
        · exact Or.inr ⟨u, rect.hnodes_sub u hu, rfl⟩
      · exact rb.hcells_verts_sub cl hcl v hvc
    exact ⟨hor, hor.elim (fun hO hz => out.hZ1_miss_Og v hz hO) (hrect_noZ v)⟩
  have hport_on_open : ∀ (o : Fin 2) (v : ℕ), v ∈ (sph o).ports →
      (o = 0 → ∀ z : Fin M.F, M.lab z = some v → M.SameFaceSide (out.Γ1 top) z rb.f_open₁) ∧
      (o = 1 → ∀ z : Fin M.F, M.lab z = some v → M.SameFaceSide (out.Γ2 top) z rb.f_open₂) := by
    intro o v hv
    rcases fin2_cases o with rfl | rfl
    · refine ⟨fun _ z hlz => ?_, fun h => absurd h (by decide)⟩
      have hv0 : v ∈ ports0 := hcs0_ports ▸ hv
      obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround hports0_app hv0
      have hmiss : ∀ c ∈ out.Γ1 top, M.lab c ≠ some v := fun c hc hlc => by
        obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.1 c hc).1
        exact ((extra.hports_off_all top).1 v hv0).1 (Option.some.inj (hlc.symm.trans hlu) ▸ hu)
      exact Relation.EqvGen.trans _ z0 _ (sameFaceSide_of_sameVertex_not_on_sph rb.hvalid (out.hΓ_props top).1 hmiss hlz (rb.hvalid.2.2 z z0 v hlz hlz0))
        ((Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf)
    · refine ⟨fun h => absurd h (by decide), fun _ z hlz => ?_⟩
      have hv1 : v ∈ ports1 := hcs1_ports ▸ hv
      obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround hports1_app hv1
      have hmiss : ∀ c ∈ out.Γ2 top, M.lab c ≠ some v := fun c hc hlc => by
        obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c hc).1
        exact ((extra.hports_off_all top).2 v hv1).2 (Option.some.inj (hlc.symm.trans hlu) ▸ hu)
      exact Relation.EqvGen.trans _ z0 _ (sameFaceSide_of_sameVertex_not_on_sph rb.hvalid (out.hΓ_props top).2.1 hmiss hlz (rb.hvalid.2.2 z z0 v hlz hlz0))
        ((Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf)
  have hsph_Z : ∀ o : Fin 2, (∀ v, (sph o).M.IsNode v → v ∉ out.Z1) ∧
      ∀ cl ∈ (sph o).cells, ∀ v ∈ cl.verts, v ∉ out.Z1 := by
    intro o; rcases fin2_cases o with rfl | rfl
    · refine ⟨fun v hv => (hM_in_band v (Or.inl (let ⟨z, _, hlz⟩ := (cs0.hnode_iff v).mp hv; ⟨z, hlz⟩))).2,
        fun cl hcl v hv => let ⟨k, _, _, _, hveq, _⟩ := cs0.hcell_sub cl hcl
          (hM_in_band v (Or.inr ⟨rb.surfCells[k], List.getElem_mem k.2, hveq ▸ hv⟩)).2⟩
    · refine ⟨fun v hv => (hM_in_band v (Or.inl (let ⟨z, _, hlz⟩ := (cs1.hnode_iff v).mp hv; ⟨z, hlz⟩))).2,
        fun cl hcl v hv => let ⟨k, _, _, _, hveq, _⟩ := cs1.hcell_sub cl hcl
          (hM_in_band v (Or.inr ⟨rb.surfCells[k], List.getElem_mem k.2, hveq ▸ hv⟩)).2⟩
  have hcells_Eout : ∀ o : Fin 2, ∀ cl ∈ (sph o).cells, ∀ e ∈ cl.edges, e ∉ Eout := by
    have hsurf_notE : ∀ k : Fin rb.surfCells.length, ∀ e ∈ rb.surfCells[k].edges, e ∉ Eout := by
      intro k e he heOut
      obtain ⟨_, he_or, _, _⟩ := rb.hcells_edges _ (List.getElem_mem k.2) e he
      rcases he_or with heO | heR
      · exact Set.disjoint_left.mp hIO_disjE heOut.2.1 heO
      · exact heOut.2.2.2.2 heR
    intro o cl hcl e he; rcases fin2_cases o with rfl | rfl
    · obtain ⟨k, _, _, _, _, heeq⟩ := cs0.hcell_sub cl hcl; exact hsurf_notE k e (heeq ▸ he)
    · obtain ⟨k, _, _, _, _, heeq⟩ := cs1.hcell_sub cl hcl; exact hsurf_notE k e (heeq ▸ he)
  have hVout_meet : ∀ o : Fin 2, ∀ v ∈ Vout,
      ((sph o).M.IsNode v ∨ ∃ cl ∈ (sph o).cells, v ∈ cl.verts) → v ∈ (sph o).ports := by
    intro o v hv hmem
    have hM_mem : M.IsNode v ∨ ∃ cl ∈ rb.surfCells, v ∈ cl.verts := by
      rcases fin2_cases o with rfl | rfl
      · rcases hmem with hn | ⟨cl, hcl, hvc⟩
        · obtain ⟨z, _, hlz⟩ := (cs0.hnode_iff v).mp hn; exact Or.inl ⟨z, hlz⟩
        · obtain ⟨k, _, _, _, hveq, _⟩ := cs0.hcell_sub cl hcl; exact Or.inr ⟨rb.surfCells[k], List.getElem_mem k.2, hveq ▸ hvc⟩
      · rcases hmem with hn | ⟨cl, hcl, hvc⟩
        · obtain ⟨z, _, hlz⟩ := (cs1.hnode_iff v).mp hn; exact Or.inl ⟨z, hlz⟩
        · obtain ⟨k, _, _, _, hveq, _⟩ := cs1.hcell_sub cl hcl; exact Or.inr ⟨rb.surfCells[k], List.getElem_mem k.2, hveq ▸ hvc⟩
    rcases hVout_in_band v hv (hM_in_band v hM_mem).1 with h0 | h1
    · rcases fin2_cases o with rfl | rfl
      · exact h0
      · exfalso
        have hv_fop1 := (hport_on_open 0 v h0).1 rfl
        have hv_on_out1 : ∃ z : Fin M.F, (onChosenSide M.toMap (out.Γ1 top) rb.outer_ref z ∨ M.OnCycle (out.Γ1 top) z) ∧ M.lab z = some v := by
          rcases hmem with hn | ⟨cl, hcl, hvc⟩
          · exact (cs1.hnode_iff v).mp hn
          · obtain ⟨k, hkA, _, _, hveq, _⟩ := cs1.hcell_sub cl hcl
            obtain ⟨z0, _, hlz0⟩ := flag_of_appearsAround hports0_app (hcs0_ports ▸ h0)
            have hvp : v ∈ rb.surfCells[k].ports := rb.hcells_node_port _ (List.getElem_mem k.2) v (hveq ▸ hvc) ⟨z0, hlz0⟩
            obtain ⟨za, hsfA, hlza⟩ := (rb.surfRefs k).port_in_faceA v hvp
            exact ⟨za, Or.inl ((Map.onChosenSide_of_sameFace hsfA).mpr hkA), hlza⟩
        obtain ⟨z, hz | hon, hlz⟩ := hv_on_out1
        · exact (out.hsep top).2.1 (Relation.EqvGen.trans _ z _ (hv_fop1 z hlz).symm hz)
        · obtain ⟨w, hwΓ, hvw⟩ := exists_sameVertex_of_onCycle rb.hvalid (out.hΓ_props top).1 hon
          obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.1 w hwΓ).1
          have hvu : v = u := Option.some.inj (hlz.symm.trans ((rb.hvalid.lab_eq_of_sameVertex hvw).symm.trans hlu))
          have hv0 : v ∈ ports0 := by rw [hsph0, hcs0_ports] at h0; exact h0
          exact ((extra.hports_off_all top).1 v hv0).1 (by rw [hvu]; exact hu)
    · rcases fin2_cases o with rfl | rfl
      · exfalso
        have hv_fop2 := (hport_on_open 1 v h1).2 rfl
        have hv_on_out2 : ∃ z : Fin M.F, (onChosenSide M.toMap (out.Γ2 top) rb.outer_ref z ∨ M.OnCycle (out.Γ2 top) z) ∧ M.lab z = some v := by
          rcases hmem with hn | ⟨cl, hcl, hvc⟩
          · exact (cs0.hnode_iff v).mp hn
          · obtain ⟨k, hkA, _, _, hveq, _⟩ := cs0.hcell_sub cl hcl
            have hv1 : v ∈ ports1 := by rw [hsph1, hcs1_ports] at h1; exact h1
            obtain ⟨z0, _, hlz0⟩ := flag_of_appearsAround hports1_app hv1
            have hvp : v ∈ rb.surfCells[k].ports := rb.hcells_node_port _ (List.getElem_mem k.2) v (hveq ▸ hvc) ⟨z0, hlz0⟩
            obtain ⟨za, hsfA, hlza⟩ := (rb.surfRefs k).port_in_faceA v hvp
            exact ⟨za, Or.inl ((Map.onChosenSide_of_sameFace hsfA).mpr hkA), hlza⟩
        obtain ⟨z, hz | hon, hlz⟩ := hv_on_out2
        · exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ z _ (hv_fop2 z hlz).symm hz)
        · obtain ⟨w, hwΓ, hvw⟩ := exists_sameVertex_of_onCycle rb.hvalid (out.hΓ_props top).2.1 hon
          obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.2.1 w hwΓ).1
          have hvu : v = u := Option.some.inj (hlz.symm.trans ((rb.hvalid.lab_eq_of_sameVertex hvw).symm.trans hlu))
          have hv1 : v ∈ ports1 := by rw [hsph1, hcs1_ports] at h1; exact h1
          exact ((extra.hports_off_all top).2 v hv1).2 (by rw [hvu]; exact hu)
      · exact h1
  have hsites_in_O : ∀ (r : Fin s) (v : ℕ), v ∈ S.sites →
      v ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := fun r v hvs =>
    (T.inner_outer_partition hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded r) (hN.avoids_center r)) (hN.separates r)).2.2.2.2.2.2.1 v hvs
  have hD_miss_Or : ∀ (o : Fin 2) (i : Fin (3 * n + 2)),
      let r_next : Fin s := ⟨g.1 + 2 + i.1, by have := bandStep_g_room hn hc_room; have := i.2; wr_omega⟩
      ∀ v ∈ ((sph o).D i).verts,
        v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next))).verts := by
    intro o i r_next v hvD hvO
    have hΓr_cyc := T.fullTrace_isCycle hR (hN.grounded r_next) (hN.avoids_center r_next)
    have hIO_r := (T.inner_outer_partition hR hCyl arcChoice hΓr_cyc (hN.separates r_next)).2.2.1
    have htr_sub := T.trackNodes_fullTrace_subset hR (hN.grounded r_next) (hN.avoids_center r_next)
    rcases fin2_cases o with rfl | rfl
    · have hvD1 : v ∈ (out.D1 i).verts := by rw [hsph0, cs0.hD_eq] at hvD; exact hvD
      exact Set.disjoint_left.mp (extra.hD_miss_next i).1 hvD1 (htr_sub (hIO_r.symm ▸ ⟨(out.hD_enc i).1 v hvD1, hvO⟩))
    · have hvD2 : v ∈ (out.D2 i).verts := by rw [hsph1, cs1.hD_eq] at hvD; exact hvD
      exact Set.disjoint_left.mp (extra.hD_miss_next i).2 hvD2 (htr_sub (hIO_r.symm ▸ ⟨(out.hD_enc i).2 v hvD2, hvO⟩))
  have hsites_out : ∀ v ∈ S.sites, v ∉ Vout ∧ ∀ o : Fin 2, v ∉ (sph o).insideV top := by
    intro v hvs
    refine ⟨hVout_eq_b0 ▸ (b₀.sites_out v hvs).1, fun o hvin => ?_⟩
    obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround rb.houter hvs
    have hv_notD : v ∉ ((sph o).D top).verts := fun hvD =>
      hD_miss_Or o top v hvD (hsites_in_O ⟨g.1 + 2 + top.1, by have := bandStep_g_room hn hc_room; wr_omega⟩ v hvs)
    rcases fin2_cases o with rfl | rfl
    · rw [hsph0, cs0.hinsideV_eq top] at hvin; rw [hsph0, cs0.hD_eq] at hv_notD
      have hmiss : ∀ c ∈ out.Γ1 top, M.lab c ≠ some v := fun c hc hlc =>
        let ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.1 c hc).1; hv_notD (Option.some.inj (hlc.symm.trans hlu) ▸ hu)
      have hall_out : ∀ z : Fin M.F, M.lab z = some v → M.SameFaceSide (out.Γ1 top) z rb.outer_ref := fun z hlz =>
        Relation.EqvGen.trans _ z0 _ (sameFaceSide_of_sameVertex_not_on_sph rb.hvalid (out.hΓ_props top).1 hmiss hlz (rb.hvalid.2.2 z z0 v hlz hlz0))
          ((Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf)
      rcases hvin with ⟨z, hzf, hlz⟩ | ⟨k, hkf, hvk⟩ | hvD
      · exact (out.hsep top).2.1 (Relation.EqvGen.trans _ z _ hzf.symm (hall_out z hlz))
      · obtain ⟨za, hsfA, hlza⟩ := (rb.surfRefs k).port_in_faceA v (rb.hcells_node_port _ (List.getElem_mem k.2) v hvk ⟨z0, hlz0⟩)
        exact (out.hsep top).2.1 (Relation.EqvGen.trans _ za _ ((Map.onChosenSide_of_sameFace hsfA).mpr hkf).symm (hall_out za hlza))
      · exact hv_notD hvD
    · rw [hsph1, cs1.hinsideV_eq top] at hvin; rw [hsph1, cs1.hD_eq] at hv_notD
      have hmiss : ∀ c ∈ out.Γ2 top, M.lab c ≠ some v := fun c hc hlc =>
        let ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c hc).1; hv_notD (Option.some.inj (hlc.symm.trans hlu) ▸ hu)
      have hall_out : ∀ z : Fin M.F, M.lab z = some v → M.SameFaceSide (out.Γ2 top) z rb.outer_ref := fun z hlz =>
        Relation.EqvGen.trans _ z0 _ (sameFaceSide_of_sameVertex_not_on_sph rb.hvalid (out.hΓ_props top).2.1 hmiss hlz (rb.hvalid.2.2 z z0 v hlz hlz0))
          ((Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf)
      rcases hvin with ⟨z, hzf, hlz⟩ | ⟨k, hkf, hvk⟩ | hvD
      · exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ z _ hzf.symm (hall_out z hlz))
      · obtain ⟨za, hsfA, hlza⟩ := (rb.surfRefs k).port_in_faceA v (rb.hcells_node_port _ (List.getElem_mem k.2) v hvk ⟨z0, hlz0⟩)
        exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ za _ ((Map.onChosenSide_of_sameFace hsfA).mpr hkf).symm (hall_out za hlza))
      · exact hv_notD hvD
  have htop_disj : ∀ o o' : Fin 2, o ≠ o' → Disjoint ((sph o).insideV top) ((sph o').insideV top) := by
    have h01 : Disjoint ((sph 0).insideV top) ((sph 1).insideV top) := by
      rw [hsph0, hsph1]
      exact planarBand_top_disj_aux rb.hvalid rb.hchi rb.f_open₁ rb.f_open₂ rb.outer_ref
        rb.surfCells rb.surfRefs hcells_edges_S hcells_edisj_S rb.hcells_node_port rb.hcells_shared
        out.D1 out.D2 out.Γ1 out.Γ2 (out.hD_cyc top).1 (out.hD_cyc top).2
        (fun e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E top).1 e he); ⟨k, hk⟩)
        (fun e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E top).2 e he); ⟨k, hk⟩)
        (out.hD12_disj top top) (out.hΓ_props top).1 (out.hΓ_props top).2.1
        (fun c hc => ((out.hΓ_props top).2.2.2.2.1 c hc).1) (fun c hc => ((out.hΓ_props top).2.2.2.2.2.1 c hc).1)
        (out.hΓ_props top).2.2.2.2.2.2.1 (out.hΓ_props top).2.2.2.2.2.2.2
        (out.hsep top).2.1 (out.hsep top).2.2.2
        (fun z hz => (out.hmutual top top).1 z hz |>.1) (out.hmutual top top).2
        (fun c hc => (hΓ1_on_out2 top c hc).1) (fun c hc => (hΓ2_on_out1 top c hc).1) cs0 cs1
    intro o o' hne; rcases fin2_cases o with rfl | rfl <;> rcases fin2_cases o' with rfl | rfl
    · exact (hne rfl).elim
    · exact h01
    · exact h01.symm
    · exact (hne rfl).elim
  have hforeign : ∀ o o' : Fin 2, o ≠ o' → ∀ v ∈ (sph o').insideV ⟨3 * n, by wr_omega⟩,
      ¬ (sph o).M.IsNode v ∧ ∀ cl ∈ (sph o).cells, v ∉ cl.verts := by
    intro o o' hne v hv
    rcases fin2_cases o with rfl | rfl <;> rcases fin2_cases o' with rfl | rfl
    · exact (hne rfl).elim
    · exact cutOpening_foreign_one rb.hvalid rb.hchi rb.f_open₁ rb.f_open₂ rb.outer_ref
        rb.surfCells rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        out.D1 out.D2 out.Γ1 out.Γ2 (fun i => (out.hD_cyc i).2)
        (fun i e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E i).2 e he); ⟨k, hk⟩)
        (fun i j h => (out.hD_disj i j h).2) (fun i => (out.hΓ_props i).2.1)
        (fun i => (out.hΓ_props i).2.2.2.2.2.1) (fun i => (out.hΓ_props i).2.2.2.2.2.2.2)
        (fun i => (out.hsep i).2.2.2) (fun i j h => (out.hnest i j h).2)
        (fun i => (out.hpieces i).2) cs0 cs1 v hv
    · exact cutOpening_foreign_one rb.hvalid rb.hchi rb.f_open₂ rb.f_open₁ rb.outer_ref
        rb.surfCells rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        out.D2 out.D1 out.Γ2 out.Γ1 (fun i => (out.hD_cyc i).1)
        (fun i e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E i).1 e he); ⟨k, hk⟩)
        (fun i j h => (out.hD_disj i j h).1) (fun i => (out.hΓ_props i).1)
        (fun i => (out.hΓ_props i).2.2.2.2.1) (fun i => (out.hΓ_props i).2.2.2.2.2.2.1)
        (fun i => (out.hsep i).2.1) (fun i j h => (out.hnest i j h).1)
        (fun i => (out.hpieces i).1) cs1 cs0 v hv
    · exact (hne rfl).elim
  have henclose : ∀ o (i : Fin (3 * n + 2)) (_hi : i.1 < 3 * n),
      (∀ v ∈ (sph o).insideV i,
        v ∈ (T.ringInner hR arcChoice hN ⟨g.1 + i.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
      ∀ e ∈ (sph o).insideE i,
        e ∈ (T.ringInner hR arcChoice hN ⟨g.1 + i.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩).edges := by
    intro o i hi
    let r_next' : Fin s := ⟨g.1 + 2 + i.1, by have := bandStep_g_room hn hc_room; wr_omega⟩
    have hr_eq : (⟨(c + Wall.lemma106L p + 1) + i.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩ : Fin s) = r_next' :=
      Fin.ext (by dsimp [r_next']; wr_omega)
    rw [hr_eq]
    have hΓr_cyc := T.fullTrace_isCycle hR (hN.grounded r_next') (hN.avoids_center r_next')
    obtain ⟨_, hO_r_sub, _, _, _, hIO_rE, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓr_cyc (hN.separates r_next')
    have hD_e_in : ∀ e ∈ ((sph o).D i).edges, e ∈ (T.ringInner hR arcChoice hN r_next').edges := fun e he => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
      have hD_cyc_o : ((sph o).D i).IsCycleIn S.graph := (sph o).D_cyc i
      obtain ⟨he_lt, hJD⟩ := hD_cyc_o.2.2.2.2.2 ⟨idx, hidx⟩
      have hun : ((sph o).D i).edges[idx]'hidx ∈ (T.ringInner hR arcChoice hN r_next').edges ∪
          (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next') (hN.avoids_center r_next'))).edges := by
        rw [TracedMap.ringInner, hIO_rE]; exact he_lt
      refine hun.resolve_right fun heO => ?_
      have h1O := (hO_r_sub.2 _ heO).2.1
      have hidxV : idx < ((sph o).D i).verts.length := hD_cyc_o.2.1 ▸ hidx
      rw [List.getD_eq_getElem _ _ hidxV, List.getD_eq_getElem _ _ (Nat.mod_lt _ hD_cyc_o.1)] at hJD
      rcases hJD with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hD_miss_Or o i _ (List.getElem_mem hidxV) (h1 ▸ h1O)
      · exact hD_miss_Or o i _ (List.getElem_mem _) (h1 ▸ h1O)
    rcases fin2_cases o with rfl | rfl
    · have hlab_off : ∀ c ∈ out.Γ1 i,
          (∃ v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next') (hN.avoids_center r_next'))).verts, M.lab c = some v) ∧
          (∃ v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next') (hN.avoids_center r_next'))).verts, M.lab (M.t0 c) = some v) := by
        intro c hc
        obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := (out.hΓ_props i).2.2.2.2.1 c hc
        exact ⟨⟨v1, hD_miss_Or 0 i v1 (by rw [hsph0, cs0.hD_eq]; exact hv1), hl1⟩,
               ⟨v2, hD_miss_Or 0 i v2 (by rw [hsph0, cs0.hD_eq]; exact hv2), hl2⟩⟩
      have hen := extra.hring_enclose r_next' (Fin.mk_lt_mk.mpr (by wr_omega))
        (out.Γ1 i) rb.f_open₁ (Or.inl rfl) hlab_off (out.hsep i).2.1
      rw [hsph0, cs0.hinsideV_eq i, cs0.hinsideE_eq i]
      exact ⟨fun v hv => by rcases hv with ⟨z, hz, hlz⟩ | ⟨k, hk, hvk⟩ | hvD; exact hen.1 z hz v hlz; exact (hen.2 k hk).1 v hvk; exact (out.hD_enc i).1 v hvD,
             fun e he => by rcases he with ⟨k, hk, hek⟩ | heD; exact (hen.2 k hk).2 e hek; exact hD_e_in e (by rw [hsph0, cs0.hD_eq]; exact heD)⟩
    · have hlab_off : ∀ c ∈ out.Γ2 i,
          (∃ v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next') (hN.avoids_center r_next'))).verts, M.lab c = some v) ∧
          (∃ v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next') (hN.avoids_center r_next'))).verts, M.lab (M.t0 c) = some v) := by
        intro c hc
        obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := (out.hΓ_props i).2.2.2.2.2.1 c hc
        exact ⟨⟨v1, hD_miss_Or 1 i v1 (by rw [hsph1, cs1.hD_eq]; exact hv1), hl1⟩,
               ⟨v2, hD_miss_Or 1 i v2 (by rw [hsph1, cs1.hD_eq]; exact hv2), hl2⟩⟩
      have hen := extra.hring_enclose r_next' (Fin.mk_lt_mk.mpr (by wr_omega))
        (out.Γ2 i) rb.f_open₂ (Or.inr rfl) hlab_off (out.hsep i).2.2.2
      rw [hsph1, cs1.hinsideV_eq i, cs1.hinsideE_eq i]
      exact ⟨fun v hv => by rcases hv with ⟨z, hz, hlz⟩ | ⟨k, hk, hvk⟩ | hvD; exact hen.1 z hz v hlz; exact (hen.2 k hk).1 v hvk; exact (out.hD_enc i).2 v hvD,
             fun e he => by rcases he with ⟨k, hk, hek⟩ | heD; exact (hen.2 k hk).2 e hek; exact hD_e_in e (by rw [hsph1, cs1.hD_eq]; exact heD)⟩
  have hsite_enter : ∀ (o : Fin 2) (v : ℕ), v ∈ S.sites →
      (sph o).M.IsNode v ∧ ∃ z : Fin (sph o).M.F, (sph o).M.lab z = some v ∧
        (sph o).M.SameFaceSide ((sph o).Γ top) z (sph o).fOut := by
    intro o v hvs; have hfl := flag_of_appearsAround rb.houter hvs
    rcases fin2_cases o with rfl | rfl; exact cs0.hsite_out v hfl; exact cs1.hsite_out v hfl
  have hpath_miss_top : ∀ (o : Fin 2) (P : Path),
      P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} → P.first ∈ S.sites →
      (∀ e ∈ P.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      Disjoint {v | v ∈ P.verts} {v | v ∈ ((sph o).D top).verts} →
      (∀ v ∈ P.verts, v ∉ (sph o).insideV top) ∧
      (∀ o' : Fin 2, o' ≠ o → ∀ e ∈ P.edges, ∃ k : Fin (sph o').cells.length, e ∈ (sph o').cells[k].edges) := by
    intro o P hP hPf hPE hPdisj
    obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround rb.houter hPf
    have hPcov : ∀ e ∈ P.edges, ∃ k : Fin rb.surfCells.length, e ∈ rb.surfCells[k].edges :=
      fun e he => let ⟨k, hk, _⟩ := rb.hcells_cov e (hPE e he); ⟨k, hk⟩
    rcases fin2_cases o with rfl | rfl
    · have hPdisj1 : Disjoint {v | v ∈ P.verts} {v | v ∈ (out.D1 top).verts} := by rwa [hsph0, cs0.hD_eq] at hPdisj
      have hp := path_cells_on_chosenSide rb.hvalid rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        (out.hΓ_props top).1 (fOut := rb.outer_ref) (V_Γ := {v | v ∈ (out.D1 top).verts})
        (fun c hc => ((out.hΓ_props top).2.2.2.2.1 c hc).1) hP
        ⟨z0, (Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf, hlz0⟩ hPcov hPdisj1
      refine ⟨fun v hv hvin => ?_, fun o' ho' e he => ?_⟩
      · rw [hsph0, cs0.hinsideV_eq top] at hvin
        rcases hvin with ⟨z, hzf, hlz⟩ | ⟨k, hkf, hvk⟩ | hvD
        · exact (out.hsep top).2.1 (Relation.EqvGen.trans _ z _ hzf.symm ((hp.1 v hv).1 z hlz))
        · exact (out.hsep top).2.1 (Relation.EqvGen.trans _ _ _ hkf.symm ((hp.1 v hv).2 k hvk).1)
        · exact Set.disjoint_left.mp hPdisj1 hv hvD
      · rcases fin2_cases o' with rfl | rfl
        · exact (ho' rfl).elim
        · obtain ⟨k, hk⟩ := hPcov e he; obtain ⟨j, hj, _⟩ := cs1.hcell_of k (hp.2 e he k hk).1 (hp.2 e he k hk).2
          exact ⟨j, hj.symm ▸ hk⟩
    · have hPdisj2 : Disjoint {v | v ∈ P.verts} {v | v ∈ (out.D2 top).verts} := by rwa [hsph1, cs1.hD_eq] at hPdisj
      have hp := path_cells_on_chosenSide rb.hvalid rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        (out.hΓ_props top).2.1 (fOut := rb.outer_ref) (V_Γ := {v | v ∈ (out.D2 top).verts})
        (fun c hc => ((out.hΓ_props top).2.2.2.2.2.1 c hc).1) hP
        ⟨z0, (Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf, hlz0⟩ hPcov hPdisj2
      refine ⟨fun v hv hvin => ?_, fun o' ho' e he => ?_⟩
      · rw [hsph1, cs1.hinsideV_eq top] at hvin
        rcases hvin with ⟨z, hzf, hlz⟩ | ⟨k, hkf, hvk⟩ | hvD
        · exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ z _ hzf.symm ((hp.1 v hv).1 z hlz))
        · exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ _ _ hkf.symm ((hp.1 v hv).2 k hvk).1)
        · exact Set.disjoint_left.mp hPdisj2 hv hvD
      · rcases fin2_cases o' with rfl | rfl
        · obtain ⟨k, hk⟩ := hPcov e he; obtain ⟨j, hj, _⟩ := cs0.hcell_of k (hp.2 e he k hk).1 (hp.2 e he k hk).2
          exact ⟨j, hj.symm ▸ hk⟩
        · exact (ho' rfl).elim
  have hpath_in_lvl0 : ∀ (o : Fin 2) (P : Path),
      P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} → 2 ≤ P.verts.length →
      P.first ∈ (sph o).ports →
      (∀ e ∈ P.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      Disjoint {v | v ∈ P.verts} {v | v ∈ ((sph o).D ⟨0, by wr_omega⟩).verts} →
      ∀ v ∈ P.verts, v ∈ (sph o).insideV ⟨0, by wr_omega⟩ := by
    intro o P hP hPlen hPf hPE hPdisj v hv
    have hPcov : ∀ e ∈ P.edges, ∃ k : Fin rb.surfCells.length, e ∈ rb.surfCells[k].edges :=
      fun e he => let ⟨k, hk, _⟩ := rb.hcells_cov e (hPE e he); ⟨k, hk⟩
    have hv_cell : ∃ k : Fin rb.surfCells.length, v ∈ rb.surfCells[k].verts := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv; have hlen_e : P.edges.length + 1 = P.verts.length := hP.2.2.1
      by_cases hj0 : j < P.edges.length
      · obtain ⟨k, hk⟩ := hPcov _ (List.getElem_mem hj0); obtain ⟨_, _, hjoin⟩ := hP.2.2.2.2 ⟨j, hj0⟩
        obtain ⟨_, h1, h2⟩ := hcells_edges_S _ (List.getElem_mem k.2) _ hk; rw [List.getD_eq_getElem _ _ hj] at hjoin
        refine ⟨k, ?_⟩; rcases hjoin with ⟨ha, _⟩ | ⟨_, hb⟩; exact ha ▸ h1; exact hb ▸ h2
      · have hpred : j - 1 < P.edges.length := by wr_omega
        obtain ⟨k, hk⟩ := hPcov _ (List.getElem_mem hpred); obtain ⟨_, _, hjoin⟩ := hP.2.2.2.2 ⟨j - 1, hpred⟩
        obtain ⟨_, h1, h2⟩ := hcells_edges_S _ (List.getElem_mem k.2) _ hk
        have hjeq : j - 1 + 1 = j := by wr_omega
        rw [hjeq, List.getD_eq_getElem _ _ hj] at hjoin
        refine ⟨k, ?_⟩; rcases hjoin with ⟨_, hb⟩ | ⟨ha, _⟩; exact hb ▸ h2; exact ha ▸ h1
    obtain ⟨k, hvk⟩ := hv_cell; let lvl0 : Fin (3 * n + 2) := ⟨0, by wr_omega⟩
    rcases fin2_cases o with rfl | rfl
    · obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround hports0_app (hcs0_ports ▸ hPf)
      have hPdisj1 : Disjoint {v | v ∈ P.verts} {v | v ∈ (out.D1 lvl0).verts} := by rwa [hsph0, cs0.hD_eq] at hPdisj
      have hp := path_cells_on_chosenSide rb.hvalid rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        (out.hΓ_props lvl0).1 (fOut := rb.f_open₁) (V_Γ := {v | v ∈ (out.D1 lvl0).verts})
        (fun c hc => ((out.hΓ_props lvl0).2.2.2.2.1 c hc).1) hP
        ⟨z0, (Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf, hlz0⟩ hPcov hPdisj1
      rw [hsph0, cs0.hinsideV_eq lvl0]; exact Or.inr (Or.inl ⟨k, ((hp.1 v hv).2 k hvk).1, hvk⟩)
    · obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround hports1_app (hcs1_ports ▸ hPf)
      have hPdisj2 : Disjoint {v | v ∈ P.verts} {v | v ∈ (out.D2 lvl0).verts} := by rwa [hsph1, cs1.hD_eq] at hPdisj
      have hp := path_cells_on_chosenSide rb.hvalid rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        (out.hΓ_props lvl0).2.1 (fOut := rb.f_open₂) (V_Γ := {v | v ∈ (out.D2 lvl0).verts})
        (fun c hc => ((out.hΓ_props lvl0).2.2.2.2.2.1 c hc).1) hP
        ⟨z0, (Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf, hlz0⟩ hPcov hPdisj2
      rw [hsph1, cs1.hinsideV_eq lvl0]; exact Or.inr (Or.inl ⟨k, ((hp.1 v hv).2 k hvk).1, hvk⟩)
  have hnode_Og_iff : ∀ (o : Fin 2) (v : ℕ), v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts →
      v ∈ ((sph o).D top).verts → (R.map.IsNode v ↔ (sph o).M.IsNode v) ∧ (M.IsNode v ↔ (sph o).M.IsNode v) := by
    intro o v hvO hvD
    have hM_out_iff_M : rc.M_out.IsNode v ↔ M.IsNode v := by
      rw [rb.hnodes v]; refine ⟨Or.inl, fun h => h.elim id fun ⟨u, hu, hEq⟩ => ?_⟩
      subst hEq
      have hvΩ : rc.emb.vEmb u ∈ rc.Ω_g := (rc.hΩ_track _).mpr (hIO_inter ▸
        ⟨(rc.emb.hv_img _).mpr ⟨u, (out.st.hV_sub (rect.hV_sub_st (rect.hnodes_sub u hu))).1, rfl⟩, hvO⟩)
      obtain ⟨z, _, hlz⟩ := flag_of_faceLabs (rc.hM_out_hole_labs.symm ▸ List.mem_map_of_mem hvΩ); exact ⟨z, hlz⟩
    have hM_iff_sph : M.IsNode v ↔ (sph o).M.IsNode v := by
      rcases fin2_cases o with rfl | rfl
      · rw [hsph0, cs0.hnode_iff v]; refine ⟨fun hn => ?_, fun ⟨z, _, hlz⟩ => ⟨z, hlz⟩⟩
        obtain ⟨c, hc, hlc⟩ := ((out.hΓ_props top).2.2.2.2.2.2.1 v).mpr ⟨by rwa [hsph0, cs0.hD_eq] at hvD, hn⟩
        exact ⟨c, Or.inl (hΓ1_on_out2 top c hc).1, hlc⟩
      · rw [hsph1, cs1.hnode_iff v]; refine ⟨fun hn => ?_, fun ⟨z, _, hlz⟩ => ⟨z, hlz⟩⟩
        obtain ⟨c, hc, hlc⟩ := ((out.hΓ_props top).2.2.2.2.2.2.2 v).mpr ⟨by rwa [hsph1, cs1.hD_eq] at hvD, hn⟩
        exact ⟨c, Or.inl (hΓ2_on_out1 top c hc).1, hlc⟩
    exact ⟨(extra.hM_out_node_iff v hvO).symm.trans (hM_out_iff_M.trans hM_iff_sph), hM_iff_sph⟩
  -- Explicit two-hole host via `planarHost_of_cuts_explicit`:
  let sphP : Fin BandKind.planar.openings → BandSphere S.graph n := fun o => sph ⟨o.1, o.2⟩
  obtain ⟨H, hΓ1_h, hM1_h, hχ1_h, hΓ2'_h, hhole11_h, hM2_h, hou2_h, hcen_h, hrev_h,
      outCells, hout_len, hcells_h, hhole0_h, hhole1_h, hout_get⟩ :=
    planarHost_of_cuts_explicit T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards
      out extra cs0 cs1 hcs0_ports hcs1_ports sphP rfl rfl Vout Eout rfl rfl
      hIO_covV hIO_disjE hIO_covE hnodes_lt hcells_nd_S hcells_edisj_S hports0_app hports1_app
      hΓ1_on_out2 hΓ2_on_out1 hVout_in_band hM_in_band
      (fun o v hv => by
        have hp := hport_on_open ⟨o.1, o.2⟩ v hv
        exact ⟨fun h => hp.1 (Fin.ext (congrArg Fin.val h)), fun h => hp.2 (Fin.ext (congrArg Fin.val h))⟩)
  let b : PlanarBandSphereBundle T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out extra := {
    Vout := Vout, Eout := Eout, sph := sph
    hVout_def := rfl, hEout_def := rfl
    hD0_eq := cs0.hD_eq, hD1_eq := cs1.hD_eq
    hports0_eq := hcs0_ports, hports1_eq := hcs1_ports
    Vout_sub := hVout_eq_b0 ▸ b₀.Vout_sub
    Eout_sub := hVout_eq_b0 ▸ hEout_eq_b0 ▸ b₀.Eout_sub
    contact := fun e h h1 h2 he => by
      have hc := b₀.contact e h h1 h2 (hEout_eq_b0 ▸ he)
      exact ⟨fun hv => let ⟨o, ho⟩ := hc.1 (hVout_eq_b0 ▸ hv); ⟨o, (hports_eq o).symm ▸ ho⟩,
             fun hv => let ⟨o, ho⟩ := hc.2 (hVout_eq_b0 ▸ hv); ⟨o, (hports_eq o).symm ▸ ho⟩⟩
    ports_Vout := fun o v hv => hVout_eq_b0.symm ▸ b₀.ports_Vout o v (hports_eq o ▸ hv)
    sph_Z := hsph_Z, cells_Eout := hcells_Eout, Vout_meet := hVout_meet
    sites_out := hsites_out, top_disj := htop_disj, foreign := hforeign
    enclose := henclose
    enclose_out := ⟨hVout_eq_b0 ▸ b₀.enclose_out.1, hEout_eq_b0 ▸ b₀.enclose_out.2⟩
    hsite_enter := hsite_enter, hpath_miss_top := hpath_miss_top
    hpath_in_lvl0 := hpath_in_lvl0, hnode_Og_iff := hnode_Og_iff
    htopList0_eq := cs0.htopList_eq, htopList1_eq := cs1.htopList_eq
    host := H.host
    hole := fun o => H.hole ⟨o.1, o.2⟩
    host_rend := H.host_rend
    host_euler := H.host_euler
    host_orient := H.host_orient.mpr rfl
    hole_inj := fun o₁ o₂ h => Fin.ext (congrArg Fin.val (H.hole_inj h))
    hole_disj := fun o₁ o₂ hne => H.hole_disj ⟨o₁.1, o₁.2⟩ ⟨o₂.1, o₂.2⟩ (fun h => hne (Fin.ext (congrArg Fin.val h)))
    host_ordinary := fun i hi => H.host_ordinary i (fun o => hi ⟨o.1, o.2⟩)
    rev := fun o => H.rev ⟨o.1, o.2⟩
    hrev0 := by rw [hrev_h]; rfl
    hrev1 := by rw [hrev_h]; rfl
    hole_ports := fun o => H.hole_ports ⟨o.1, o.2⟩
    hole_verts := fun o => H.hole_verts ⟨o.1, o.2⟩
    hole_edges := fun o => H.hole_edges ⟨o.1, o.2⟩ }
  exact ⟨b,
    ⟨{ hM := rb.hvalid, hχ := rb.hchi, hΓother := (out.hΓ_props top).2.1
       hfOpen_on := (out.hsep top).2.2.1.symm, hΓ_on := hΓ1_on_out2
       hM_eq := hcs0_M, hfOpen_eq := hcs0_fOpen, hfOut_eq := hcs0_fOut
       hcells_len := hcs0_len, hcells_get := hcs0_get, hΓ_eq := hcs0_Γ }⟩,
    ⟨{ hM := rb.hvalid, hχ := rb.hchi, hΓother := (out.hΓ_props top).1
       hfOpen_on := (out.hsep top).1.symm, hΓ_on := hΓ2_on_out1
       hM_eq := hcs1_M, hfOpen_eq := hcs1_fOpen, hfOut_eq := hcs1_fOut
       hcells_len := hcs1_len, hcells_get := hcs1_get, hΓ_eq := hcs1_Γ }⟩,
    ⟨{ hM := rb.hvalid, hχ := rb.hchi, hΓ1 := hΓ1_h, hΓ2_on := hΓ2_on_out1 top
       hM1 := hM1_h, hχ1 := hχ1_h, hΓ2' := hΓ2'_h, hhole11_in2 := hhole11_h
       hhost_map := hM2_h, hhost_outer := hou2_h, hhost_center := hcen_h
       outCells := outCells, hout_len := hout_len, hhost_cells := hcells_h
       hhole0 := hhole0_h, hhole1 := hhole1_h, hout_get := hout_get }⟩⟩

end

end MinorDecomp
