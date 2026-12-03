module

public import MinorDecomp.Nest.Lemma107PlanarGiven
public import MinorDecomp.Nest.Lemma107PlanarGivenStep
public import MinorDecomp.Nest.Lemma107PlanarGivenBundle
public import MinorDecomp.Nest.Lemma107PlanarData
import all MinorDecomp.Nest.Lemma107PlanarData

/-!
# Explicit `PlanarGiven` from Concrete Choices (`Lemma107PlanarGivenOfChoices`)

1. `planarGiven_of_bundle`: builds a `PlanarGiven` (`Nest/Lemma107PlanarGiven.lean`) from any
   `PlanarBandSphereBundle`, preserving `b.Vout`, `b.Eout`, `b.sph`, `b.host`, `b.hole`, and
   `b.rev` verbatim with `rays.enter = fun _ _ => 0`.
2. `PlanarGiven.ofChoices_detSkel`: builds `PlanarGiven` from the concrete choices produced by
   the deterministic planar pipeline (`rc`, `bRay`, `Z_g`, `sel`, `st`, `rect`, `ms_out_sfs`,
   `ms_r`), using `planarBandSkelDet`, `refineAndPastePlanarBandMixed_explicit`,
   `cutPlanarOpeningSphere_explicit`, and `planarHost_of_cuts_explicit`, returning full explicit
   witnesses `PlanarBandRefExplicit`, `PlanarSpherePeelExplicit` (for both openings), and
   `PlanarHostPeelExplicit`.
-/

namespace MinorDecomp

/-- Assemble a `PlanarGiven` directly from a `PlanarBandSphereBundle` `b`, preserving `b.Vout`,
`b.Eout`, `b.sph`, `b.host`, `b.hole`, `b.rev`, and `out.Z1`, `out.sel` verbatim. -/
private theorem planarGiven_of_bundle
    {p n : ℕ} (hn : 10 ≤ n)
    {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (hP : T.IsRays hR arcChoice hN hs P)
    (c : Fin s) (hc : c.1 + lemma107PlanarD p * n < s)
    (r : ℕ) (blk : Fin (BandKind.planar.blocks * r) → Fin K)
    (L Gd : List Path) (gpairs : List (ℕ × ℕ))
    (hout : ∀ x ∈ gpairs, OutsideBanks r blk x.1 ∧ OutsideBanks r blk x.2)
    (nG : Fin BandKind.planar.openings → ℕ)
    (gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K)
    (hgap : ∀ o, StrictMono (gap o))
    (hin : ∀ o k, BandKind.planar.InGap r blk o.1 (gap o k).1)
    (inp : PlanarStepInputs T hR arcChoice hn hs hN P c hc r blk L Gd gpairs)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 Gd)
    (extra : PlanarBandStepExtra T hR arcChoice hn hs hN hc
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop Gd out)
    (b : PlanarBandSphereBundle T hR arcChoice hn hs hN hc
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop Gd out extra)
    (hgap_D_sub :
      (∀ w : Fin inp.g1 → ℕ,
        (∀ j, w j ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts ∧ w j ∈ (out.D1 (BandSphere.top n)).verts) →
        (List.ofFn w).Sublist (out.D1 (BandSphere.top n)).verts) ∧
      (∀ w : Fin inp.g2 → ℕ,
        (∀ j, w j ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts ∧ w j ∈ (out.D2 (BandSphere.top n)).verts) →
        (List.ofFn w).Sublist (out.D2 (BandSphere.top n)).verts)) :
    ∃ G : PlanarGiven (p := p) (n := n) T hR arcChoice hN P c.1 r blk L Gd gpairs nG gap,
      G.Z = out.Z1 ∧
      G.g = c.1 + Wall.lemma106L p + 1 ∧
      G.Vout = b.Vout ∧
      G.Eout = b.Eout ∧
      (∀ o, G.sph o = b.sph o) ∧
      G.H.host = b.host ∧
      (∀ o, (G.H.hole o).1 = (b.hole o).1) ∧
      (∀ o, G.H.rev o = b.rev o) ∧
      (∀ o k, G.rays.enter o k = 0) ∧
      (∀ t : Fin n, G.sel ⟨0, by decide⟩ t = out.sel ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩) ∧
      (∀ o (w : Fin (nG o) → ℕ),
        (∀ k, w k ∈ ((P (gap o k)).subpath 0 (G.rays.cut o k)).verts ∧
          w k ∈ ((G.sph o).D (BandSphere.top n)).verts) →
        (List.ofFn w).Sublist ((G.sph o).D (BandSphere.top n)).verts) := by
  classical
  let o0 : Fin BandKind.planar.openings := ⟨0, by decide⟩
  let o1 : Fin BandKind.planar.openings := ⟨1, by decide⟩
  let g_val : ℕ := c.1 + Wall.lemma106L p + 1
  let g_fin : Fin s := ⟨g_val, bandStep_g_lt hn hc⟩
  let top : Fin (3 * n + 2) := BandSphere.top n
  have hgap0_ex : ∀ k : Fin (nG o0), ∃ j : Fin inp.g1, inp.idxG1 j = gap o0 k :=
    fun k => (inp.hidxG1_iff (gap o0 k)).mp (hin o0 k)
  have hgap1_ex : ∀ k : Fin (nG o1), ∃ j : Fin inp.g2, inp.idxG2 j = gap o1 k :=
    fun k => (inp.hidxG2_iff (gap o1 k)).mp (hin o1 k)
  let idx0 : Fin (nG o0) → Fin inp.g1 := fun k => (hgap0_ex k).choose
  let idx1 : Fin (nG o1) → Fin inp.g2 := fun k => (hgap1_ex k).choose
  have hidx0_eq : ∀ k, inp.idxG1 (idx0 k) = gap o0 k := fun k => (hgap0_ex k).choose_spec
  have hidx1_eq : ∀ k, inp.idxG2 (idx1 k) = gap o1 k := fun k => (hgap1_ex k).choose_spec
  have hrad0_eq : ∀ k, inp.radG1 (idx0 k) = P (gap o0 k) := fun k => by rw [inp.hradG1_eq, hidx0_eq]
  have hrad1_eq : ∀ k, inp.radG2 (idx1 k) = P (gap o1 k) := fun k => by rw [inp.hradG2_eq, hidx1_eq]
  have hidx0_mono : StrictMono idx0 := fun a b' hab => by
    by_contra hle; have hge : idx0 b' ≤ idx0 a := not_lt.mp hle
    have := inp.hidxG1_mono.monotone hge; rw [hidx0_eq, hidx0_eq] at this
    exact not_lt_of_ge this (hgap o0 hab)
  have hidx1_mono : StrictMono idx1 := fun a b' hab => by
    by_contra hle; have hge : idx1 b' ≤ idx1 a := not_lt.mp hle
    have := inp.hidxG2_mono.monotone hge; rw [hidx1_eq, hidx1_eq] at this
    exact not_lt_of_ge this (hgap o1 hab)
  let cut : (o : Fin 2) → Fin (nG o) → ℕ := fun o =>
    match o with
    | ⟨0, _⟩ => fun k => out.fg1 (idx0 k)
    | ⟨1, _⟩ => fun k => out.fg2 (idx1 k)
  have hcut_lt : ∀ o k, cut o k < (P (gap o k)).verts.length := fun o k => by
    rcases fin2_cases o with rfl | rfl
    · exact hrad0_eq k ▸ out.hfg1 (idx0 k)
    · exact hrad1_eq k ▸ out.hfg2 (idx1 k)
  have htrim_o : ∀ o k,
      let Psub := (P (gap o k)).subpath 0 (cut o k)
      (P (gap o k)).verts[cut o k]'(hcut_lt o k) ∈ (b.sph o).ports ∧
      (P (gap o k)).verts[cut o k]'(hcut_lt o k) ∈ (C g_fin).verts ∧
      (∀ t (ht : t < cut o k), (P (gap o k)).verts[t]'(Nat.lt_trans ht (hcut_lt o k)) ∉ out.rc.Ω_g) ∧
      Psub.IsPathIn S.graph (T.outerSubgraph arcChoice out.rc.Γ_g).verts (T.outerSubgraph arcChoice out.rc.Γ_g).edges ∧
      (∀ i : Fin (3 * n + 2),
        IsOrthogonalToCycle Psub ((b.sph o).D i) ∧
        (∀ v, (v ∈ Psub.verts ∧ v ∈ ((b.sph o).D i).verts) ↔
          (v ∈ (P (gap o k)).verts ∧ v ∈ (C ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts)) ∧
        ∀ o' : Fin 2, o' ≠ o → Disjoint {v | v ∈ Psub.verts} {v | v ∈ ((b.sph o').D i).verts}) := by
    intro o k
    rcases fin2_cases o with rfl | rfl
    · have ht := out.hG1_trim (idx0 k); have hinG1 := out.hG1_inG1 (idx0 k); have hpeq := hrad0_eq k
      refine ⟨?_, ?_, ?_, ?_, fun i => ⟨?_, fun v => ?_, fun o' ho' => ?_⟩⟩
      · rw [b.hports0_eq]; simp only [List.mem_append, List.mem_reverse]
        right; exact path_verts_getElem_congr hpeq (out.hfg1 (idx0 k)) (hcut_lt 0 k) ▸ hinG1
      · exact path_verts_getElem_congr hpeq (out.hfg1 (idx0 k)) (hcut_lt 0 k) ▸ ht.2.1
      · intro t ht'
        exact path_verts_getElem_congr hpeq (Nat.lt_trans ht' (out.hfg1 (idx0 k))) (Nat.lt_trans ht' (hcut_lt 0 k)) ▸ ht.2.2.1 t ht'
      · exact hpeq ▸ ht.2.2.2.1
      · rw [b.hD0_eq]; exact hpeq ▸ (ht.2.2.2.2 i).1
      · rw [b.hD0_eq]
        have hring_eq : (⟨g_val + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩ : Fin s) =
            ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
        have h := (ht.2.2.2.2 i).2.1 v; rw [hring_eq] at h; exact hpeq ▸ h
      · rcases fin2_cases o' with rfl | rfl
        · exact (ho' rfl).elim
        · rw [b.hD1_eq]; exact hpeq ▸ (ht.2.2.2.2 i).2.2
    · have ht := out.hG2_trim (idx1 k); have hinG2 := out.hG2_inG2 (idx1 k); have hpeq := hrad1_eq k
      refine ⟨?_, ?_, ?_, ?_, fun i => ⟨?_, fun v => ?_, fun o' ho' => ?_⟩⟩
      · rw [b.hports1_eq]; simp only [List.mem_append, List.mem_reverse]
        right; exact path_verts_getElem_congr hpeq (out.hfg2 (idx1 k)) (hcut_lt 1 k) ▸ hinG2
      · exact path_verts_getElem_congr hpeq (out.hfg2 (idx1 k)) (hcut_lt 1 k) ▸ ht.2.1
      · intro t ht'
        exact path_verts_getElem_congr hpeq (Nat.lt_trans ht' (out.hfg2 (idx1 k))) (Nat.lt_trans ht' (hcut_lt 1 k)) ▸ ht.2.2.1 t ht'
      · exact hpeq ▸ ht.2.2.2.1
      · rw [b.hD1_eq]; exact hpeq ▸ (ht.2.2.2.2 i).1
      · rw [b.hD1_eq]
        have hring_eq : (⟨g_val + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩ : Fin s) =
            ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
        have h := (ht.2.2.2.2 i).2.1 v; rw [hring_eq] at h; exact hpeq ▸ h
      · rcases fin2_cases o' with rfl | rfl
        · rw [b.hD0_eq]; exact hpeq ▸ (ht.2.2.2.2 i).2.2
        · exact (ho' rfl).elim
  have hΓg_cyc : T.map.IsCycle out.rc.Γ_g :=
    out.rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g_fin) (hN.avoids_center g_fin))
  have hΓg_sep : T.SeparatesCenter out.rc.Γ_g := fun h =>
    hN.separates g_fin ((T.posTrace_sameFaceSide_iff _ _ _).mp (out.rc.hΓ_eq ▸ h))
  obtain ⟨_, _, hIO_inter, _, _, _, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hports_Ig : ∀ (o' : Fin 2) (w : ℕ), w ∈ (b.sph o').ports → w ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).verts :=
    planarBand_ports_in_Ig T hR arcChoice hn hs hN hc out extra b
  have hcontacts_o : ∀ o k (i : Fin (3 * n + 2)),
      (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ ((b.sph o).D i).verts ↔
        (P (gap o k)).verts.getD j 0 ∈ (C ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts)) ∧
      ∀ j < (P (gap o k)).verts.length,
        (P (gap o k)).verts.getD j 0 ∈ (C ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts →
        j < cut o k := by
    intro o k i
    have ht := htrim_o o k; have hPnd := (hP.1 (gap o k)).1.1.2.1
    refine ⟨fun j hjle => ?_, fun j hjlt hC => ?_⟩
    · have hjlt : j < (P (gap o k)).verts.length := Nat.lt_of_le_of_lt hjle (hcut_lt o k)
      rw [List.getD_eq_getElem _ _ hjlt]
      have hmem_sub : (P (gap o k)).verts[j]'hjlt ∈ ((P (gap o k)).subpath 0 (cut o k)).verts :=
        (Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mpr ⟨j, Nat.zero_le j, hjle, hjlt, rfl⟩
      have hiff := (ht.2.2.2.2 i).2.1 ((P (gap o k)).verts[j]'hjlt)
      exact ⟨fun hD => (hiff.mp ⟨hmem_sub, hD⟩).2, fun hC => (hiff.mpr ⟨List.getElem_mem hjlt, hC⟩).2⟩
    · rw [List.getD_eq_getElem _ _ hjlt] at hC
      have hmem_sub : (P (gap o k)).verts[j]'hjlt ∈ ((P (gap o k)).subpath 0 (cut o k)).verts :=
        ((ht.2.2.2.2 i).2.1 _).mpr ⟨List.getElem_mem hjlt, hC⟩ |>.1
      obtain ⟨q, _, hqle, hqlt, hqeq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mp hmem_sub
      have hqj : q = j := (List.Nodup.getElem_inj_iff hPnd).mp hqeq
      have hjle : j ≤ cut o k := hqj ▸ hqle
      by_contra hge
      have hjeq : j = cut o k := by wr_omega
      subst hjeq
      have hdisj := hN.disjoint g_fin ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩
        (fun h => by have := Fin.mk.inj h; wr_omega)
      exact Set.disjoint_left.mp hdisj ht.2.1 hC
  let joinSet (o : Fin 2) (k : Fin (nG o)) : Finset (Fin (cut o k)) :=
    Finset.univ.filter fun j =>
      (P (gap o k)).verts[j.1]'(Nat.lt_trans j.2 (hcut_lt o k)) ∈ ((b.sph o).D top).verts ∧
      R.map.IsNode ((P (gap o k)).verts[j.1]'(Nat.lt_trans j.2 (hcut_lt o k)))
  have hjoinSet_ne : ∀ o k, (joinSet o k).Nonempty := fun o k => by
    let r_top : Fin s := ⟨g_val + top.1 + 1, by have := bandStep_g_room hn hc; dsimp [top, BandSphere.top]; wr_omega⟩
    obtain ⟨j, hjlt, hjC, hjNode⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (hP.1 (gap o k)) r_top
    have hj_lt_cut : j < cut o k := (hcontacts_o o k top).2 j hjlt (by rw [List.getD_eq_getElem _ _ hjlt]; exact hjC)
    have hj_D : (P (gap o k)).verts[j]'hjlt ∈ ((b.sph o).D top).verts := by
      have h := ((hcontacts_o o k top).1 j (le_of_lt hj_lt_cut)).mpr (by rw [List.getD_eq_getElem _ _ hjlt]; exact hjC)
      rwa [List.getD_eq_getElem _ _ hjlt] at h
    exact ⟨⟨j, hj_lt_cut⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_D, hjNode⟩⟩
  let join : (o : Fin 2) → Fin (nG o) → ℕ := fun o k => ((joinSet o k).max' (hjoinSet_ne o k)).1
  have hjoin_lt_cut : ∀ o k, join o k < cut o k := fun o k => ((joinSet o k).max' (hjoinSet_ne o k)).2
  have hjoin_mem : ∀ o k,
      (P (gap o k)).verts[join o k]'(Nat.lt_trans (hjoin_lt_cut o k) (hcut_lt o k)) ∈ ((b.sph o).D top).verts ∧
      R.map.IsNode ((P (gap o k)).verts[join o k]'(Nat.lt_trans (hjoin_lt_cut o k) (hcut_lt o k))) :=
    fun o k => (Finset.mem_filter.mp (Finset.max'_mem (joinSet o k) (hjoinSet_ne o k))).2
  have hgap_path_props : ∀ (o : Fin 2) k,
      (∀ v ∈ ((P (gap o k)).subpath 0 (cut o k)).verts,
        ∀ o' : Fin 2, o' ≠ o → v ∉ (b.sph o').insideV top) ∧
      (∀ e ∈ ((P (gap o k)).subpath 0 (cut o k)).edges,
        ∃ k' : Fin (b.sph o).cells.length, e ∈ (b.sph o).cells[k'].edges) := by
    intro o k
    have ht := htrim_o o k
    let o_other : Fin 2 := if o = 0 then 1 else 0
    have ho_ne : o_other ≠ o := by rcases fin2_cases o with rfl | rfl <;> decide
    have hsub_path_S : ((P (gap o k)).subpath 0 (cut o k)).IsPathIn S.graph {w | w < S.graph.n} {e | e < S.graph.m} :=
      Path.subpath_isPathIn (hP.1 (gap o k)).1.1 (Nat.zero_le _) (hcut_lt o k)
    have hsub_first : ((P (gap o k)).subpath 0 (cut o k)).first ∈ S.sites := by
      rw [Path.subpath_first (Nat.zero_le _) (hcut_lt o k)]
      have hpos := List.length_pos_of_ne_nil (hP.1 (gap o k)).1.1.1
      have hf : (P (gap o k)).verts[0]'hpos = (P (gap o k)).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
      exact hf ▸ (hP.1 (gap o k)).1.2.1
    have hsub_edges : ∀ e ∈ ((P (gap o k)).subpath 0 (cut o k)).edges,
        e ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).edges ∨ e ∈ out.rc.emb.eEmb '' out.rect.E_rect := fun e he =>
      Or.inl (by obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he; exact (ht.2.2.2.1.2.2.2.2 ⟨idx, hidx⟩).choose_spec.1)
    have hpm := b.hpath_miss_top o_other ((P (gap o k)).subpath 0 (cut o k)) hsub_path_S hsub_first hsub_edges
      ((ht.2.2.2.2 top).2.2 o_other ho_ne)
    refine ⟨fun v hv o' ho' => ?_, hpm.2 o ho_ne.symm⟩
    have ho'_eq : o' = o_other := by rcases fin2_cases o with rfl | rfl <;> rcases fin2_cases o' with rfl | rfl <;> simp_all [o_other]
    exact ho'_eq ▸ hpm.1 v hv
  let d : BandSphereData lemma107PlanarD p n T hR arcChoice hN P c.1 .planar r blk L Gd gpairs nG gap := {
    Z := out.Z1
    Z_card := le_trans out.hZ1_card (by
      have h := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L p
      unfold lemma107PlanarD wallBandStepD; wr_omega)
    Z_nonsociety := out.hZ1_sub
    g := g_val
    g_lt := bandStep_g_room hn hc
    crop_lt := by dsimp [g_val]; wr_omega
    g_le := bandStepD_ring_budget (wall_lemma106A_pos p) hn
    Vout := b.Vout, Eout := b.Eout
    Vout_sub := b.Vout_sub, Eout_sub := b.Eout_sub
    sph := b.sph
    contact := b.contact, ports_Vout := b.ports_Vout, sph_Z := b.sph_Z
    cells_Eout := b.cells_Eout, Vout_meet := b.Vout_meet, sites_out := b.sites_out
    top_disj := b.top_disj, foreign := b.foreign
    Dcyc_parts := fun o i v hv => by
      have hring : (⟨c.1 + Wall.lemma106L p + 1 + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩ : Fin s) =
          ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩ := Fin.ext (by dsimp [g_val]; wr_omega)
      rcases fin2_cases o with rfl | rfl
      · rw [b.hD0_eq] at hv
        rcases (out.hD_parts i).1 v hv with hC | hP1
        · left; exact hring ▸ hC
        · right; exact ⟨_, inp.hP_paths_mem _, hP1⟩
      · rw [b.hD1_eq] at hv
        rcases (out.hD_parts i).2 v hv with hC | hP2
        · left; exact hring ▸ hC
        · right; exact ⟨_, inp.hP_paths_mem _, hP2⟩
    enclose := b.enclose, enclose_out := b.enclose_out
    cut := cut, join := join, enter := fun _ _ => 0
    enter_le := fun _ _ => Nat.zero_le _
    join_lt_cut := fun o k => ⟨hjoin_lt_cut o k, hcut_lt o k⟩
    cut_opening := fun o k => by
      have ht := htrim_o o k
      rw [List.getD_eq_getElem _ _ (hcut_lt o k)]
      refine ⟨ht.1, ht.2.1, fun j hj o' hport => ?_⟩
      have hjlt : j < (P (gap o k)).verts.length := Nat.lt_trans hj (hcut_lt o k)
      rw [List.getD_eq_getElem _ _ hjlt] at hport
      have hjOg : (P (gap o k)).verts[j]'hjlt ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts :=
        ht.2.2.2.1.2.2.2.1 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mpr ⟨j, Nat.zero_le j, le_of_lt hj, hjlt, rfl⟩)
      exact ht.2.2.1 j hj ((out.rc.hΩ_track _).mpr (hIO_inter ▸ ⟨hports_Ig o' _ hport, hjOg⟩))
    contacts := hcontacts_o
    ray_off := fun o k j hjle => by
      have hjlt : j < (P (gap o k)).verts.length := Nat.lt_of_le_of_lt hjle (hcut_lt o k)
      rw [List.getD_eq_getElem _ _ hjlt]
      have hmem : (P (gap o k)).verts[j]'hjlt ∈ ((P (gap o k)).subpath 0 (cut o k)).verts :=
        (Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mpr ⟨j, Nat.zero_le j, hjle, hjlt, rfl⟩
      have hjOg : (P (gap o k)).verts[j]'hjlt ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts :=
        (htrim_o o k).2.2.2.1.2.2.2.1 _ hmem
      exact ⟨fun hz => out.hZ1_miss_Og _ hz hjOg, fun o' ho' => (hgap_path_props o k).1 _ hmem o' ho'⟩
    enter_out := fun o k => by
      have hpos := List.length_pos_of_ne_nil (hP.1 (gap o k)).1.1.1
      have h0 : (P (gap o k)).verts.getD 0 0 = (P (gap o k)).first := by
        rw [List.getD_eq_getElem _ _ hpos]; unfold Path.first
        rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
      rw [h0]; have hs_ent := b.hsite_enter o _ (hP.1 (gap o k)).1.2.1
      exact ⟨hs_ent.1, Or.inr hs_ent.2⟩
    ray_cells := fun o k => (hgap_path_props o k).2
    ray_orth := fun o k i => ((htrim_o o k).2.2.2.2 i).1
    join_last := fun o k => by
      have hjlt := Nat.lt_trans (hjoin_lt_cut o k) (hcut_lt o k)
      have hjm := hjoin_mem o k
      have hjOg : (P (gap o k)).verts[join o k]'hjlt ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts :=
        (htrim_o o k).2.2.2.1.2.2.2.1 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mpr
          ⟨join o k, Nat.zero_le _, le_of_lt (hjoin_lt_cut o k), hjlt, rfl⟩)
      have hniff := (b.hnode_Og_iff o _ hjOg hjm.1).1
      rw [List.getD_eq_getElem _ _ hjlt]
      refine ⟨hjm.1, hjm.2, hniff.mp hjm.2, fun j hj_gt hj_le hjD => ?_⟩
      have hj_ltP : j < (P (gap o k)).verts.length := Nat.lt_of_le_of_lt hj_le (hcut_lt o k)
      rw [List.getD_eq_getElem _ _ hj_ltP] at hjD ⊢
      have hj_Og' : (P (gap o k)).verts[j]'hj_ltP ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts :=
        (htrim_o o k).2.2.2.1.2.2.2.1 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mpr
          ⟨j, Nat.zero_le j, hj_le, hj_ltP, rfl⟩)
      have hj_lt_cut : j < cut o k := by
        have hC := ((hcontacts_o o k top).1 j hj_le).mp (by rw [List.getD_eq_getElem _ _ hj_ltP]; exact hjD)
        exact (hcontacts_o o k top).2 j hj_ltP hC
      have hnotR : ¬ R.map.IsNode ((P (gap o k)).verts[j]'hj_ltP) := fun hnode => by
        have hle := Finset.le_max' (joinSet o k) ⟨j, hj_lt_cut⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD, hnode⟩)
        have : j ≤ join o k := hle; wr_omega
      exact ⟨hnotR, fun hsph => hnotR ((b.hnode_Og_iff o _ hj_Og' hjD).1.mpr hsph)⟩
    gap_order := fun o i => by
      let r_i : Fin s := ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩
      rcases fin2_cases o with rfl | rfl
      · let w_all : Fin inp.g1 → ℕ := fun j => (firstContactPrefix (inp.radG1 j) (out.D1 i)).last
        have hw_all : ∀ j, w_all j ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts ∧ w_all j ∈ (out.D1 i).verts := fun j => by
          obtain ⟨q, hqlt, hqC, _⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (inp.hG1_orth j) r_i
          have hring_eq : (⟨g_val + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩ : Fin s) = r_i := Fin.ext (by dsimp [r_i]; wr_omega)
          have hmem_sub := ((out.hG1_trim j).2.2.2.2 i).2.1 _ |>.mpr ⟨List.getElem_mem hqlt, hring_eq.symm ▸ hqC⟩
          obtain ⟨q', _, hq'le, _, hq'eq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (out.hfg1 j) _).mp hmem_sub.1
          exact firstContactPrefix_last_mem (out.hfg1 j) ⟨q', hq'le, hq'eq ▸ hmem_sub.2⟩
        rw [b.hD0_eq]
        have hsub : (List.ofFn fun k => (firstContactPrefix (P (gap o0 k)) (out.D1 i)).last).Sublist (List.ofFn w_all) := by
          have heq : (List.ofFn fun k => (firstContactPrefix (P (gap o0 k)) (out.D1 i)).last) =
              List.ofFn fun k => w_all (idx0 k) :=
            List.ext_getElem (by simp) fun k _ _ => by simp [w_all, hrad0_eq]
          rw [heq]; exact sublist_ofFn_strictMono idx0 hidx0_mono w_all
        rcases (extra.hgap_order i).1 w_all hw_all with ⟨rot, hrot⟩ | ⟨rot, hrot⟩
        · exact Or.inl ⟨rot, hsub.trans hrot⟩
        · exact Or.inr ⟨rot, hsub.trans hrot⟩
      · let w_all : Fin inp.g2 → ℕ := fun j => (firstContactPrefix (inp.radG2 j) (out.D2 i)).last
        have hw_all : ∀ j, w_all j ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts ∧ w_all j ∈ (out.D2 i).verts := fun j => by
          obtain ⟨q, hqlt, hqC, _⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (inp.hG2_orth j) r_i
          have hring_eq : (⟨g_val + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩ : Fin s) = r_i := Fin.ext (by dsimp [r_i]; wr_omega)
          have hmem_sub := ((out.hG2_trim j).2.2.2.2 i).2.1 _ |>.mpr ⟨List.getElem_mem hqlt, hring_eq.symm ▸ hqC⟩
          obtain ⟨q', _, hq'le, _, hq'eq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (out.hfg2 j) _).mp hmem_sub.1
          exact firstContactPrefix_last_mem (out.hfg2 j) ⟨q', hq'le, hq'eq ▸ hmem_sub.2⟩
        rw [b.hD1_eq]
        have hsub : (List.ofFn fun k => (firstContactPrefix (P (gap o1 k)) (out.D2 i)).last).Sublist (List.ofFn w_all) := by
          have heq : (List.ofFn fun k => (firstContactPrefix (P (gap o1 k)) (out.D2 i)).last) =
              List.ofFn fun k => w_all (idx1 k) :=
            List.ext_getElem (by simp) fun k _ _ => by simp [w_all, hrad1_eq]
          rw [heq]; exact sublist_ofFn_strictMono idx1 hidx1_mono w_all
        rcases (extra.hgap_order i).2 w_all hw_all with ⟨rot, hrot⟩ | ⟨rot, hrot⟩
        · exact Or.inl ⟨rot, hsub.trans hrot⟩
        · exact Or.inr ⟨rot, hsub.trans hrot⟩
    leg_outside := fun o k v hv => by
      let r_in : Fin s := ⟨g_val + 3 * n + 1, by have := bandStep_g_room hn hc; wr_omega⟩
      let r_mid : Fin s := ⟨g_val + 3 * n + 2, by have := bandStep_g_room hn hc; wr_omega⟩
      let r_out : Fin s := ⟨g_val + 3 * n + 3, by have := bandStep_g_room hn hc; wr_omega⟩
      have hjlt := Nat.lt_trans (hjoin_lt_cut o k) (hcut_lt o k)
      have hj_mid : (P (gap o k)).verts[join o k]'hjlt ∈ (C r_mid).verts := by
        have h := ((hcontacts_o o k top).1 (join o k) (le_of_lt (hjoin_lt_cut o k))).mp
          (by rw [List.getD_eq_getElem _ _ hjlt]; exact (hjoin_mem o k).1)
        rw [List.getD_eq_getElem _ _ hjlt] at h
        have hring : (⟨g_val + top.1 + 1, by have := top.2; have := bandStep_g_room hn hc; wr_omega⟩ : Fin s) = r_mid :=
          Fin.ext (by dsimp [r_mid, top, BandSphere.top]; wr_omega)
        exact hring ▸ h
      have hleg := orthogonal_leg_split_props T hR hCyl arcChoice hs hN (hP.1 (gap o k))
        (show r_in < r_mid from Fin.mk_lt_mk.mpr (by wr_omega))
        (show r_mid < r_out from Fin.mk_lt_mk.mpr (by wr_omega)) hjlt hj_mid
      exact Set.disjoint_left.mp hleg.2.2.2.2.1 hv
    sel := fun _ t => out.sel ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩
    sel_mono := fun _ a b' hab => out.hsel_mono (Fin.mk_lt_mk.mpr (by wr_omega))
    rail_avoid := fun φ t => by
      have hφ0 : φ.1 = 0 := by have := φ.2; simp [BandKind.families] at this; wr_omega
      rw [hφ0]
      have hQ_eq : letterPath L r 0 (out.sel ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩).1 =
          inp.P_paths (out.sel ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩) := (inp.hP_paths_eq _).symm
      rw [hQ_eq]
      have hP_path : ∀ i : Fin r, (inp.P_paths i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        fun i => inp.hL_path _ (inp.hP_in_crop i).1
      have hP_first : ∀ i : Fin r, (inp.P_paths i).first ∈ S.sites := fun i => by
        rw [(inp.hP_in_crop i).2.choose_spec.choose_spec.2.2.2.1]; exact (inp.hRadX₀_orth i).1.2.1
      have hra := planarBand_rail_avoid T hR hCyl arcChoice hn hs hN hc inp.P_paths inp.radX₀ inp.radY₀
        inp.radG1 inp.radG2 inp.R_crop Gd hP_path hP_first inp.hP_disj out extra b t
      refine ⟨fun v hv => ⟨(hra.1 v hv).1, (hra.1 v hv).2.1, fun o => ⟨(hra.1 v hv).2.2 o, fun k hvG => ?_⟩⟩, hra.2⟩
      rcases fin2_cases o with rfl | rfl
      · have hsub : ((P (gap o0 k)).subpath 0 (cut o0 k)).verts = ((inp.radG1 (idx0 k)).subpath 0 (out.fg1 (idx0 k))).verts := by rw [hrad0_eq k]
        exact Set.disjoint_left.mp ((out.hmid_G t).1 (idx0 k)) hv (hsub ▸ hvG)
      · have hsub : ((P (gap o1 k)).subpath 0 (cut o1 k)).verts = ((inp.radG2 (idx1 k)).subpath 0 (out.fg2 (idx1 k))).verts := by rw [hrad1_eq k]
        exact Set.disjoint_left.mp ((out.hmid_G t).2 (idx1 k)) hv (hsub ▸ hvG)
    guard_meets j hj o i v hv hin :=
      planarBand_guard_meets T hR hCyl arcChoice hn hs hN P hP c hc r blk L Gd gpairs
        hout inp out extra b j hj o i v hv hin
    host := b.host, hole := b.hole, host_rend := b.host_rend
    host_euler := b.host_euler, host_orient := ⟨fun _ => rfl, fun _ => b.host_orient⟩
    hole_inj := b.hole_inj, hole_disj := b.hole_disj, host_ordinary := b.host_ordinary
    rev := b.rev, hole_ports := b.hole_ports, hole_verts := b.hole_verts, hole_edges := b.hole_edges
    top_order := fun o w hw => by
      let r_top : Fin s := ⟨g_val + top.1 + 1, by have := bandStep_g_room hn hc; dsimp [top, BandSphere.top]; wr_omega⟩
      rcases fin2_cases o with rfl | rfl
      · have hex : ∀ j : Fin inp.g1, ∃ v, v ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts ∧
            v ∈ (out.D1 top).verts ∧ out.rbm.rb.M_ref.IsNode v := fun j => by
          obtain ⟨q, hqlt, hqC, hqN⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (inp.hG1_orth j) r_top
          have hring_eq : (⟨g_val + 1 + top.1, planarMergeRingLt top.2 (bandStep_g_room hn hc)⟩ : Fin s) = r_top := Fin.ext (by dsimp [r_top]; wr_omega)
          have hmem := ((out.hG1_trim j).2.2.2.2 top).2.1 _ |>.mpr ⟨List.getElem_mem hqlt, hring_eq.symm ▸ hqC⟩
          have hOg := (out.hG1_trim j).2.2.2.1.2.2.2.1 _ hmem.1
          have hiff := b.hnode_Og_iff 0 _ hOg (b.hD0_eq.symm ▸ hmem.2)
          exact ⟨_, hmem.1, hmem.2, hiff.2.mpr (hiff.1.mp hqN)⟩
        let w_all : Fin inp.g1 → ℕ := fun j =>
          if h : ∃ k : Fin (nG o0), idx0 k = j then w h.choose else (hex j).choose
        have hw_all : ∀ j, w_all j ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts ∧
            w_all j ∈ (out.D1 top).verts ∧ out.rbm.rb.M_ref.IsNode (w_all j) := fun j => by
          dsimp only [w_all]; split_ifs with h
          · have hwk := hw h.choose; have hkj : idx0 h.choose = j := h.choose_spec
            have hsub : ((P (gap o0 h.choose)).subpath 0 (cut o0 h.choose)).verts =
                ((inp.radG1 (idx0 h.choose)).subpath 0 (out.fg1 (idx0 h.choose))).verts := by rw [hrad0_eq h.choose]
            have h1 : w h.choose ∈ ((inp.radG1 (idx0 h.choose)).subpath 0 (out.fg1 (idx0 h.choose))).verts := hsub ▸ hwk.1
            have h2 : w h.choose ∈ (out.D1 top).verts := b.hD0_eq ▸ hwk.2.1
            have hOg := (out.hG1_trim (idx0 h.choose)).2.2.2.1.2.2.2.1 _ h1
            have h1j : w h.choose ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts :=
              Eq.mp (congrArg (fun x => w h.choose ∈ ((inp.radG1 x).subpath 0 (out.fg1 x)).verts) hkj) h1
            exact ⟨h1j, h2, (b.hnode_Og_iff 0 _ hOg hwk.2.1).2.mpr hwk.2.2⟩
          · exact (hex j).choose_spec
        have hsub1 : (List.ofFn w).Sublist (List.ofFn w_all) := by
          have heq : List.ofFn w = List.ofFn fun k : Fin (nG o0) => w_all (idx0 k) := by
            apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; rfl); intro k hk _
            have hk' : k < nG o0 := by rw [List.length_ofFn] at hk; exact hk
            simp only [List.getElem_ofFn, w_all]
            have hexk : ∃ k' : Fin (nG o0), idx0 k' = idx0 ⟨k, hk'⟩ := ⟨⟨k, hk'⟩, rfl⟩
            simp only [hexk, ↓reduceDIte]
            exact congrArg w (Fin.ext (congrArg Fin.val (hidx0_mono.injective hexk.choose_spec).symm))
          rw [heq]; exact sublist_ofFn_strictMono idx0 hidx0_mono w_all
        rw [b.hole_ports 0, b.hrev0, b.htopList0_eq]
        simpa using hsub1.trans ((out.hG_ord top).1 w_all hw_all)
      · have hex : ∀ j : Fin inp.g2, ∃ v, v ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts ∧
            v ∈ (out.D2 top).verts ∧ out.rbm.rb.M_ref.IsNode v := fun j => by
          obtain ⟨q, hqlt, hqC, hqN⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (inp.hG2_orth j) r_top
          have hring_eq : (⟨g_val + 1 + top.1, planarMergeRingLt top.2 (bandStep_g_room hn hc)⟩ : Fin s) = r_top := Fin.ext (by dsimp [r_top]; wr_omega)
          have hmem := ((out.hG2_trim j).2.2.2.2 top).2.1 _ |>.mpr ⟨List.getElem_mem hqlt, hring_eq.symm ▸ hqC⟩
          have hOg := (out.hG2_trim j).2.2.2.1.2.2.2.1 _ hmem.1
          have hiff := b.hnode_Og_iff 1 _ hOg (b.hD1_eq.symm ▸ hmem.2)
          exact ⟨_, hmem.1, hmem.2, hiff.2.mpr (hiff.1.mp hqN)⟩
        let w_all : Fin inp.g2 → ℕ := fun j =>
          if h : ∃ k : Fin (nG o1), idx1 k = j then w h.choose else (hex j).choose
        have hw_all : ∀ j, w_all j ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts ∧
            w_all j ∈ (out.D2 top).verts ∧ out.rbm.rb.M_ref.IsNode (w_all j) := fun j => by
          dsimp only [w_all]; split_ifs with h
          · have hwk := hw h.choose; have hkj : idx1 h.choose = j := h.choose_spec
            have hsub : ((P (gap o1 h.choose)).subpath 0 (cut o1 h.choose)).verts =
                ((inp.radG2 (idx1 h.choose)).subpath 0 (out.fg2 (idx1 h.choose))).verts := by rw [hrad1_eq h.choose]
            have h1 : w h.choose ∈ ((inp.radG2 (idx1 h.choose)).subpath 0 (out.fg2 (idx1 h.choose))).verts := hsub ▸ hwk.1
            have h2 : w h.choose ∈ (out.D2 top).verts := b.hD1_eq ▸ hwk.2.1
            have hOg := (out.hG2_trim (idx1 h.choose)).2.2.2.1.2.2.2.1 _ h1
            have h1j : w h.choose ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts :=
              Eq.mp (congrArg (fun x => w h.choose ∈ ((inp.radG2 x).subpath 0 (out.fg2 x)).verts) hkj) h1
            exact ⟨h1j, h2, (b.hnode_Og_iff 1 _ hOg hwk.2.1).2.mpr hwk.2.2⟩
          · exact (hex j).choose_spec
        have hsub1 : (List.ofFn w).Sublist (List.ofFn w_all) := by
          have heq : List.ofFn w = List.ofFn fun k : Fin (nG o1) => w_all (idx1 k) := by
            apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; rfl); intro k hk _
            have hk' : k < nG o1 := by rw [List.length_ofFn] at hk; exact hk
            simp only [List.getElem_ofFn, w_all]
            have hexk : ∃ k' : Fin (nG o1), idx1 k' = idx1 ⟨k, hk'⟩ := ⟨⟨k, hk'⟩, rfl⟩
            simp only [hexk, ↓reduceDIte]
            exact congrArg w (Fin.ext (congrArg Fin.val (hidx1_mono.injective hexk.choose_spec).symm))
          rw [heq]; exact sublist_ofFn_strictMono idx1 hidx1_mono w_all
        have hsub2 : (List.ofFn w_all).Sublist (((out.Γ2 top).map fun c => (out.rbm.rb.M_ref.lab c).getD 0).reverse) := by
          simpa using List.reverse_sublist.mpr ((out.hG_ord top).2 w_all hw_all)
        rw [b.hole_ports 1, b.hrev1, b.htopList1_eq]
        simpa using hsub1.trans hsub2 }
  refine ⟨PlanarGiven.ofBandSphereData d, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun o w hw => ?_⟩
  let r_top : Fin s := ⟨g_val + top.1 + 1, by have := bandStep_g_room hn hc; dsimp [top, BandSphere.top]; wr_omega⟩
  rcases fin2_cases o with rfl | rfl
  · have hex : ∀ j : Fin inp.g1, ∃ v, v ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts ∧ v ∈ (out.D1 top).verts := fun j => by
      obtain ⟨q, hqlt, hqC, _⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (inp.hG1_orth j) r_top
      have hring_eq : (⟨g_val + 1 + top.1, planarMergeRingLt top.2 (bandStep_g_room hn hc)⟩ : Fin s) = r_top := Fin.ext (by dsimp [r_top]; wr_omega)
      have hmem := ((out.hG1_trim j).2.2.2.2 top).2.1 _ |>.mpr ⟨List.getElem_mem hqlt, hring_eq.symm ▸ hqC⟩
      exact ⟨_, hmem.1, hmem.2⟩
    let w_all : Fin inp.g1 → ℕ := fun j =>
      if h : ∃ k : Fin (nG o0), idx0 k = j then w h.choose else (hex j).choose
    have hw_all : ∀ j, w_all j ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts ∧ w_all j ∈ (out.D1 top).verts := fun j => by
      dsimp only [w_all]; split_ifs with h
      · have hwk := hw h.choose; have hkj : idx0 h.choose = j := h.choose_spec
        have hsub : ((P (gap o0 h.choose)).subpath 0 (cut o0 h.choose)).verts =
            ((inp.radG1 (idx0 h.choose)).subpath 0 (out.fg1 (idx0 h.choose))).verts := by rw [hrad0_eq h.choose]
        have h1 : w h.choose ∈ ((inp.radG1 (idx0 h.choose)).subpath 0 (out.fg1 (idx0 h.choose))).verts := hsub ▸ hwk.1
        have h2 : w h.choose ∈ (out.D1 top).verts := b.hD0_eq ▸ hwk.2
        have h1j : w h.choose ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts :=
          Eq.mp (congrArg (fun x => w h.choose ∈ ((inp.radG1 x).subpath 0 (out.fg1 x)).verts) hkj) h1
        exact ⟨h1j, h2⟩
      · exact (hex j).choose_spec
    have hsub1 : (List.ofFn w).Sublist (List.ofFn w_all) := by
      have heq : List.ofFn w = List.ofFn fun k : Fin (nG o0) => w_all (idx0 k) := by
        apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; rfl); intro k hk _
        have hk' : k < nG o0 := by rw [List.length_ofFn] at hk; exact hk
        simp only [List.getElem_ofFn, w_all]
        have hexk : ∃ k' : Fin (nG o0), idx0 k' = idx0 ⟨k, hk'⟩ := ⟨⟨k, hk'⟩, rfl⟩
        simp only [hexk, ↓reduceDIte]
        exact congrArg w (Fin.ext (congrArg Fin.val (hidx0_mono.injective hexk.choose_spec).symm))
      rw [heq]; exact sublist_ofFn_strictMono idx0 hidx0_mono w_all
    change (List.ofFn w).Sublist ((b.sph 0).D top).verts
    rw [b.hD0_eq]
    exact hsub1.trans (hgap_D_sub.1 w_all hw_all)
  · have hex : ∀ j : Fin inp.g2, ∃ v, v ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts ∧ v ∈ (out.D2 top).verts := fun j => by
      obtain ⟨q, hqlt, hqC, _⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (inp.hG2_orth j) r_top
      have hring_eq : (⟨g_val + 1 + top.1, planarMergeRingLt top.2 (bandStep_g_room hn hc)⟩ : Fin s) = r_top := Fin.ext (by dsimp [r_top]; wr_omega)
      have hmem := ((out.hG2_trim j).2.2.2.2 top).2.1 _ |>.mpr ⟨List.getElem_mem hqlt, hring_eq.symm ▸ hqC⟩
      exact ⟨_, hmem.1, hmem.2⟩
    let w_all : Fin inp.g2 → ℕ := fun j =>
      if h : ∃ k : Fin (nG o1), idx1 k = j then w h.choose else (hex j).choose
    have hw_all : ∀ j, w_all j ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts ∧ w_all j ∈ (out.D2 top).verts := fun j => by
      dsimp only [w_all]; split_ifs with h
      · have hwk := hw h.choose; have hkj : idx1 h.choose = j := h.choose_spec
        have hsub : ((P (gap o1 h.choose)).subpath 0 (cut o1 h.choose)).verts =
            ((inp.radG2 (idx1 h.choose)).subpath 0 (out.fg2 (idx1 h.choose))).verts := by rw [hrad1_eq h.choose]
        have h1 : w h.choose ∈ ((inp.radG2 (idx1 h.choose)).subpath 0 (out.fg2 (idx1 h.choose))).verts := hsub ▸ hwk.1
        have h2 : w h.choose ∈ (out.D2 top).verts := b.hD1_eq ▸ hwk.2
        have h1j : w h.choose ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts :=
          Eq.mp (congrArg (fun x => w h.choose ∈ ((inp.radG2 x).subpath 0 (out.fg2 x)).verts) hkj) h1
        exact ⟨h1j, h2⟩
      · exact (hex j).choose_spec
    have hsub1 : (List.ofFn w).Sublist (List.ofFn w_all) := by
      have heq : List.ofFn w = List.ofFn fun k : Fin (nG o1) => w_all (idx1 k) := by
        apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; rfl); intro k hk _
        have hk' : k < nG o1 := by rw [List.length_ofFn] at hk; exact hk
        simp only [List.getElem_ofFn, w_all]
        have hexk : ∃ k' : Fin (nG o1), idx1 k' = idx1 ⟨k, hk'⟩ := ⟨⟨k, hk'⟩, rfl⟩
        simp only [hexk, ↓reduceDIte]
        exact congrArg w (Fin.ext (congrArg Fin.val (hidx1_mono.injective hexk.choose_spec).symm))
      rw [heq]; exact sublist_ofFn_strictMono idx1 hidx1_mono w_all
    change (List.ofFn w).Sublist ((b.sph 1).D top).verts
    rw [b.hD1_eq]
    exact hsub1.trans (hgap_D_sub.2 w_all hw_all)

public section

/-- **Explicit `PlanarGiven` from concrete choices with deterministic skeleton:** given the
concrete cycle restriction `rc`, last contacts `bRay`, Lemma 10.6 strip `(Z_g, sel, st)`, retained
rectangle `rect`, and non-vortex cell refinements `(ms_out_sfs, ms_r)`, produces a `PlanarGiven` `G`
together with `PlanarBandRefExplicit` (for `planarBandSkelDet`), `PlanarSpherePeelExplicit` for
both openings, `PlanarHostPeelExplicit` for the two-hole host, and pushed-path inclusion in `D`. -/
theorem PlanarGiven.ofChoices_detSkel
    {p n : ℕ} (hn : 10 ≤ n)
    {S : Society} (hS : S.IsValid)
    {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (hP : T.IsRays hR arcChoice hN hs P)
    (c : Fin s) (hc : c.1 + lemma107PlanarD p * n < s)
    (r : ℕ) (hr : lemma107PlanarD p * n ≤ r)
    (blk : Fin (BandKind.planar.blocks * r) → Fin K) (hblk : StrictMono blk)
    (L Gd : List Path) (gpairs : List (ℕ × ℕ)) (hL : L.length = (BandKind.planar.pairs r).length)
    (hlink : IsRayLinkage S P (bandRayPairs .planar r blk ++ gpairs) (L ++ Gd)
      (T.ringOuter hR arcChoice hN c))
    (hout : ∀ x ∈ gpairs, OutsideBanks r blk x.1 ∧ OutsideBanks r blk x.2)
    (nG : Fin BandKind.planar.openings → ℕ)
    (gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K)
    (hgap : ∀ o, StrictMono (gap o))
    (hin : ∀ o k, BandKind.planar.InGap r blk o.1 (gap o k).1)
    (rc : RingCropData T hR arcChoice hN ⟨c.1 + Wall.lemma106L p + 1, bandStep_g_lt hn hc⟩)
    (hM_out_node_iff : ∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts, rc.M_out.IsNode v ↔ R.map.IsNode v)
    (hrings : RingCropOuterRings T hR arcChoice hN ⟨c.1 + Wall.lemma106L p + 1, bandStep_g_lt hn hc⟩ rc)
    (bRay : Fin K → ℕ)
    (hbRay : ∀ a : Fin K, IsLastContact (P a) rc.Ω_g (bRay a))
    (Z_g : Finset ℕ) (sel : Fin (8 * n) → Fin r)
    (st : DrawnIsolatedStrip rc.S_g Z_g (8 * n) (bandStep_8n_ge2 hn))
    (hZg_card : Z_g.card ≤ Wall.lemma106A p)
    (hZg_props : ∀ z ∈ Z_g, z < rc.S_g.graph.n ∧ z ∉ rc.S_g.sites ∧
      z ∉ (rc.C_sub ⟨c.1 + 1 + (p + 17), by simp [Wall.lemma106L]; wr_omega⟩).verts ∧
      z ∉ (rc.T_g.outerSubgraph rc.arcChoice_g
        (rc.T_g.fullTrace rc.hR_g (rc.hN_g.grounded ⟨c.1 + 1 + (p + 17), by simp [Wall.lemma106L]; wr_omega⟩)
          (rc.hN_g.avoids_center ⟨c.1 + 1 + (p + 17), by simp [Wall.lemma106L]; wr_omega⟩))).verts)
    (hsel_mono : StrictMono sel)
    (hst_paths : ∀ k : Fin (8 * n),
      (st.rails k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m})
    (hst_orig : ∀ k : Fin (8 * n),
      let q := letterPath L r 0 (sel k).1
      let bX := bRay (blk ⟨(sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
      let bY := bRay (blk ⟨2 * r - 1 - (sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
      let P_sub_k := pullPath rc.vInv rc.eInv (q.subpath bX (q.verts.length - 1 - bY))
      (st.rails k).verts = P_sub_k.verts ∧ (st.rails k).first = P_sub_k.first ∧ (st.rails k).last = P_sub_k.last)
    (hX'_sub_X : st.X'.Sublist ((planarCropBankX (lemma107Planar_r_pos hn hr) P blk rc.Ω_g bRay).map rc.vInv))
    (hY'_sub_Y : st.Y'.Sublist ((planarCropBankY (lemma107Planar_r_pos hn hr) P blk rc.Ω_g bRay).map rc.vInv))
    (hguards_miss_st : ∀ j : Fin Gd.length, ∀ a b : Fin K,
      (Gd[j]).first = (P a).first → (Gd[j]).last = (P b).first →
      ∀ u ∈ (pullPath rc.vInv rc.eInv ((Gd[j]).subpath (bRay a) ((Gd[j]).verts.length - 1 - bRay b))).verts,
        u ∉ st.V_st)
    (rect : RetainedRectData rc.S_g Z_g (8 * n) (bandStep_8n_ge4 hn) st)
    (ms_out_sfs : MultiCellStepSfs { toNodeMap := rc.M_out, real := fun _ => false } rc.outerCells)
    (ms_r : MultiCellStep { toNodeMap := rectMapLift rc rect, real := fun _ => false } (liftRectCells rc rect)) :
    ∃ (G : PlanarGiven (p := p) (n := n) T hR arcChoice hN P c.1 r blk L Gd gpairs nG gap)
      (inG1 inG2 : List ℕ) (shift : ℕ)
      (skel : PlanarBandSkeletonSpec (rc.emb.vEmb rect.x1) (rc.emb.vEmb rect.xR)
        (rc.emb.vEmb rect.yR) (rc.emb.vEmb rect.y1)
        (rect.inX.map rc.emb.vEmb) inG1 (rect.inY.map rc.emb.vEmb) inG2
        (rect.inR.map rc.emb.vEmb) (rect.inL.map rc.emb.vEmb))
      (rb : RefinedPlanarBand T hR arcChoice hN ⟨c.1 + Wall.lemma106L p + 1, bandStep_g_lt hn hc⟩
        rc (bandStep_8n_ge4 hn) rect inG1 inG2)
      (Γ1 Γ2 : Fin (3 * n + 2) → List (Fin rb.M_ref.F)),
      G.Z = Z_g.image rc.emb.vEmb ∧
      G.g = c.1 + Wall.lemma106L p + 1 ∧
      G.Vout =
        {v | v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∧ v ∉ Z_g.image rc.emb.vEmb ∧
          v ∉ rc.emb.vEmb '' rect.V_rect} ∪
        {v | v ∈ (G.sph ⟨0, by decide⟩).ports} ∪ {v | v ∈ (G.sph ⟨1, by decide⟩).ports} ∧
      G.Eout =
        {e | ∃ h : e < S.graph.m, e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∧
          (S.graph.edge ⟨e, h⟩).1 ∉ Z_g.image rc.emb.vEmb ∧
          (S.graph.edge ⟨e, h⟩).2 ∉ Z_g.image rc.emb.vEmb ∧
          e ∉ rc.emb.eEmb '' rect.E_rect} ∧
      (∀ t : Fin n, G.sel ⟨0, by decide⟩ t = sel ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩) ∧
      (∀ o k, G.rays.enter o k = 0) ∧
      (∀ o, G.H.rev o = (o.1 != 0)) ∧
      rc.Ω_g.rotate shift =
        [rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ inG1 ++
        [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ inG2 ∧
      (G.sph ⟨0, by decide⟩).ports =
        [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ inG1.reverse ∧
      (G.sph ⟨1, by decide⟩).ports =
        [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ inG2.reverse ∧
      (∀ i : Fin (3 * n + 2),
        ∀ v ∈ (rc.emb.pushPath (st.rails ⟨8 * n - 3 - i.1, by wr_omega⟩)).verts, v ∈ ((G.sph ⟨0, by decide⟩).D i).verts) ∧
      (∀ i : Fin (3 * n + 2),
        ∀ v ∈ (rc.emb.pushPath (st.rails ⟨2 + i.1, by wr_omega⟩)).verts, v ∈ ((G.sph ⟨1, by decide⟩).D i).verts) ∧
      (∀ i : Fin (3 * n + 2),
        ∀ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts,
          v ∈ (C ⟨(c.1 + Wall.lemma106L p + 1) + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩).verts ∨
          v ∈ (letterPath L r 0 (sel ⟨8 * n - 3 - i.1, by wr_omega⟩).1).verts) ∧
      (∀ i : Fin (3 * n + 2),
        ∀ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts,
          v ∈ (C ⟨(c.1 + Wall.lemma106L p + 1) + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩).verts ∨
          v ∈ (letterPath L r 0 (sel ⟨2 + i.1, by wr_omega⟩).1).verts) ∧
      (∀ i : Fin (3 * n + 2),
        let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by wr_omega⟩
        let kL : Fin (8 * n) := ⟨2 + i.1, by wr_omega⟩
        let radX (k : Fin (8 * n)) : Path := P (blk ⟨(sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
        let radY (k : Fin (8 * n)) : Path := P (blk ⟨2 * r - 1 - (sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
        let bx (k : Fin (8 * n)) : ℕ := bRay (blk ⟨(sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
        let by_ (k : Fin (8 * n)) : ℕ := bRay (blk ⟨2 * r - 1 - (sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
        let Ci := C ⟨(c.1 + Wall.lemma106L p + 1) + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩
        let ciMask := markListMask S.graph.n Ci.verts
        let axR := lastIdxInMask ciMask (radX kR).verts
        let ayR := lastIdxInMask ciMask (radY kR).verts
        let axL := lastIdxInMask ciMask (radX kL).verts
        let ayL := lastIdxInMask ciMask (radY kL).verts
        let uXR := (radX kR).verts.getD axR 0; let uYR := (radY kR).verts.getD ayR 0
        let uXL := (radX kL).verts.getD axL 0; let uYL := (radY kL).verts.getD ayL 0
        (G.sph ⟨0, by decide⟩).D i = spliceCycleDet
          [lcCycleArcAvoiding Ci uXR uYR [uXL, uYL],
            (lcMidPath (radX kR) axR (bx kR) (rc.emb.pushPath (st.rails kR)) (radY kR) ayR (by_ kR)).reverse] ∧
        (G.sph ⟨1, by decide⟩).D i = spliceCycleDet
          [lcCycleArcAvoiding Ci uYL uXL [uXR, uYR],
            lcMidPath (radX kL) axL (bx kL) (rc.emb.pushPath (st.rails kL)) (radY kL) ayL (by_ kL)]) ∧
      (∀ o (w : Fin (nG o) → ℕ),
        (∀ k, w k ∈ ((P (gap o k)).subpath 0 (G.rays.cut o k)).verts ∧
          w k ∈ ((G.sph o).D (BandSphere.top n)).verts) →
        (List.ofFn w).Sublist ((G.sph o).D (BandSphere.top n)).verts) ∧
      (∀ i : Fin (3 * n + 2),
        PieceChordMatch S.graph rb.M_ref rb.surfCells rb.surfRefs ((G.sph ⟨0, by decide⟩).D i) (Γ1 i) ∧
        PieceChordMatch S.graph rb.M_ref rb.surfCells rb.surfRefs ((G.sph ⟨1, by decide⟩).D i) (Γ2 i) ∧
        rb.M_ref.IsCycle (Γ1 i) ∧ rb.M_ref.IsCycle (Γ2 i) ∧
        (∀ v, (∃ f ∈ Γ1 i, rb.M_ref.lab f = some v) ↔ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts ∧ rb.M_ref.IsNode v) ∧
        (∀ v, (∃ f ∈ Γ2 i, rb.M_ref.lab f = some v) ↔ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts ∧ rb.M_ref.IsNode v) ∧
        (∀ f ∈ Γ1 i, (∃ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts, rb.M_ref.lab f = some v) ∧
          ∃ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts, rb.M_ref.lab (rb.M_ref.t0 f) = some v) ∧
        (∀ f ∈ Γ2 i, (∃ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts, rb.M_ref.lab f = some v) ∧
          ∃ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts, rb.M_ref.lab (rb.M_ref.t0 f) = some v)) ∧
      skel.B = planarBandSkelDet (rc.emb.vEmb rect.x1) (rc.emb.vEmb rect.xR)
        (rc.emb.vEmb rect.yR) (rc.emb.vEmb rect.y1)
        (rect.inX.map rc.emb.vEmb) inG1 (rect.inY.map rc.emb.vEmb) inG2
        (rect.inR.map rc.emb.vEmb) (rect.inL.map rc.emb.vEmb) ∧
      skel.b₁.1 = 0 ∧ skel.b₂.1 = 2 ∧ skel.f_op1.1 = 16 ∧ skel.f_op2.1 = 20 ∧
      Nonempty (PlanarBandRefExplicit T hR arcChoice hN ⟨c.1 + Wall.lemma106L p + 1, bandStep_g_lt hn hc⟩
        rc (bandStep_8n_ge4 hn) rect inG1 inG2 shift ms_out_sfs ms_r skel rb) ∧
      Nonempty (PlanarSpherePeelExplicit S.graph n rb.M_ref rb.f_open₁ rb.outer_ref
        rb.surfCells rb.surfRefs Γ1 (Γ2 (BandSphere.top n)) (G.sph ⟨0, by decide⟩)) ∧
      Nonempty (PlanarSpherePeelExplicit S.graph n rb.M_ref rb.f_open₂ rb.outer_ref
        rb.surfCells rb.surfRefs Γ2 (Γ1 (BandSphere.top n)) (G.sph ⟨1, by decide⟩)) ∧
      Nonempty (PlanarHostPeelExplicit rb.M_ref rb.outer_ref rb.surfCells rb.surfRefs
        (Γ1 (BandSphere.top n)) (Γ2 (BandSphere.top n))
        (G.sph ⟨0, by decide⟩).topList (G.sph ⟨1, by decide⟩).topList
        G.H.host (G.H.hole ⟨0, by decide⟩).1 (G.H.hole ⟨1, by decide⟩).1) := by
  have hr_pos : 0 < r := lemma107Planar_r_pos hn hr
  have hr2 : 2 ≤ r := by
    have hD : 1 ≤ wallBandStepD p := by
      unfold wallBandStepD bandStepD; have := le_max_right p (Wall.lemma106L p + 8 * Wall.lemma106A p + 8); wr_omega
    exact le_trans (by wr_omega) (le_trans (Nat.mul_le_mul hD hn) hr)
  obtain ⟨inp⟩ := preparePlanarStepInputs T hR arcChoice hn hs hN P hP c hc r hr2 blk hblk L Gd gpairs hL hlink hout
  obtain ⟨pre⟩ := planarCrop_prepare T hS hR hCyl arcChoice hn hs hN hc hr
    inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2
    inp.hRadX₀_orth inp.hRadY₀_orth inp.hG1_orth inp.hG2_orth inp.hAll_disj inp.hAll_cyc
    (L ++ Gd) inp.R_crop inp.hL_path inp.hL_disj inp.hR_orth inp.hR_disj inp.hcot
    inp.hP_in_crop inp.hP_disj Gd inp.hguards_disj inp.hguards_miss_P inp.hguards_in_crop rc
  have hbR_eq : ∀ (j : Fin inp.kR) (a : Fin K), inp.R_crop j = P a → bRay a = pre.bR j := by
    intro j a hja; obtain ⟨hb, hmem, hsuf⟩ := hbRay a
    exact pre.bR_eq_of_last j (hja.symm ▸ hb)
      (path_verts_getElem_congr hja (hja.symm ▸ hb) hb ▸ hmem)
      (fun k hk hlt => path_verts_getElem_congr hja hk (hja ▸ hk) ▸ hsuf k (hja ▸ hk) hlt)
  have hbX0_eq : ∀ i : Fin r, bRay (blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bX0 i := by
    intro i; obtain ⟨hb, hmem, hsuf⟩ := hbRay (blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)
    have hrad := inp.hradX₀_eq i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := Nat.lt_of_succ_lt (pre.hbX0 i)
      exact hsuf (pre.bX0 i) (hrad ▸ hlt') hlt (path_verts_getElem_congr hrad hlt' (hrad ▸ hlt') ▸ pre.hbX0_Ω i)
    · exact pre.hbX0_suf i _ (hrad.symm ▸ hb) hgt (path_verts_getElem_congr hrad.symm hb (hrad.symm ▸ hb) ▸ hmem)
  have hbY0_eq : ∀ i : Fin r, bRay (blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bY0 i := by
    intro i; obtain ⟨hb, hmem, hsuf⟩ := hbRay (blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)
    have hrad := inp.hradY₀_eq i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := Nat.lt_of_succ_lt (pre.hbY0 i)
      exact hsuf (pre.bY0 i) (hrad ▸ hlt') hlt (path_verts_getElem_congr hrad hlt' (hrad ▸ hlt') ▸ pre.hbY0_Ω i)
    · exact pre.hbY0_suf i _ (hrad.symm ▸ hb) hgt (path_verts_getElem_congr hrad.symm hb (hrad.symm ▸ hb) ▸ hmem)
  have hX_eq : planarCropBankX hr_pos P blk rc.Ω_g bRay = pre.X_g := by
    have hx0 : (P (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (bRay (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)) 0 = pre.x0_v := by
      rw [pre.hx0_v]; have hb0 := (hbRay (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)).1
      rw [List.getD_eq_getElem _ _ hb0]
      have hrad := inp.hradX₀_eq ⟨0, hr_pos⟩; have hbi := hbX0_eq ⟨0, hr_pos⟩
      calc (P (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)).verts[bRay (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)]'hb0
          = (inp.radX₀ ⟨0, hr_pos⟩).verts[bRay (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)]'(hrad.symm ▸ hb0) :=
            path_verts_getElem_congr hrad.symm hb0 (hrad.symm ▸ hb0)
        _ = (inp.radX₀ ⟨0, hr_pos⟩).verts[pre.bX0 ⟨0, hr_pos⟩]'(Nat.lt_of_succ_lt (pre.hbX0 ⟨0, hr_pos⟩)) := by congr 1
    have hxM : (P (blk ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (bRay (blk ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩)) 0 =
        (inp.radX₀ ⟨r - 1, by wr_omega⟩).verts[pre.bX0 ⟨r - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt (pre.hbX0 ⟨r - 1, by wr_omega⟩)) := by
      have hbM := (hbRay (blk ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩)).1
      rw [List.getD_eq_getElem _ _ hbM]
      have hrad := inp.hradX₀_eq ⟨r - 1, by wr_omega⟩; have hbi := hbX0_eq ⟨r - 1, by wr_omega⟩
      calc (P (blk ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩)).verts[bRay (blk ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩)]'hbM
          = (inp.radX₀ ⟨r - 1, by wr_omega⟩).verts[bRay (blk ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩)]'(hrad.symm ▸ hbM) :=
            path_verts_getElem_congr hrad.symm hbM (hrad.symm ▸ hbM)
        _ = (inp.radX₀ ⟨r - 1, by wr_omega⟩).verts[pre.bX0 ⟨r - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt (pre.hbX0 ⟨r - 1, by wr_omega⟩)) := by congr 1
    rw [pre.hXg_eq]; unfold planarCropBankX; dsimp only; rw [hx0, hxM]
  have hY_eq : planarCropBankY hr_pos P blk rc.Ω_g bRay = pre.Y_g := by
    have hx0 : (P (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (bRay (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)) 0 = pre.x0_v := by
      rw [pre.hx0_v]; have hb0 := (hbRay (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)).1
      rw [List.getD_eq_getElem _ _ hb0]
      have hrad := inp.hradX₀_eq ⟨0, hr_pos⟩; have hbi := hbX0_eq ⟨0, hr_pos⟩
      calc (P (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)).verts[bRay (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)]'hb0
          = (inp.radX₀ ⟨0, hr_pos⟩).verts[bRay (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)]'(hrad.symm ▸ hb0) :=
            path_verts_getElem_congr hrad.symm hb0 (hrad.symm ▸ hb0)
        _ = (inp.radX₀ ⟨0, hr_pos⟩).verts[pre.bX0 ⟨0, hr_pos⟩]'(Nat.lt_of_succ_lt (pre.hbX0 ⟨0, hr_pos⟩)) := by congr 1
    have hyM : (P (blk ⟨r, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (bRay (blk ⟨r, by simp [BandKind.blocks]; wr_omega⟩)) 0 =
        (inp.radY₀ ⟨r - 1, by wr_omega⟩).verts[pre.bY0 ⟨r - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt (pre.hbY0 ⟨r - 1, by wr_omega⟩)) := by
      have hidx : (⟨r, by simp [BandKind.blocks]; wr_omega⟩ : Fin (BandKind.planar.blocks * r)) =
          ⟨2 * r - 1 - (r - 1), by simp [BandKind.blocks]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      rw [hidx]; have hbM := (hbRay (blk ⟨2 * r - 1 - (r - 1), by simp [BandKind.blocks]; wr_omega⟩)).1
      rw [List.getD_eq_getElem _ _ hbM]
      have hrad := inp.hradY₀_eq ⟨r - 1, by wr_omega⟩; have hbi := hbY0_eq ⟨r - 1, by wr_omega⟩
      calc (P (blk ⟨2 * r - 1 - (r - 1), by simp [BandKind.blocks]; wr_omega⟩)).verts[bRay (blk ⟨2 * r - 1 - (r - 1), by simp [BandKind.blocks]; wr_omega⟩)]'hbM
          = (inp.radY₀ ⟨r - 1, by wr_omega⟩).verts[bRay (blk ⟨2 * r - 1 - (r - 1), by simp [BandKind.blocks]; wr_omega⟩)]'(hrad.symm ▸ hbM) :=
            path_verts_getElem_congr hrad.symm hbM (hrad.symm ▸ hbM)
        _ = (inp.radY₀ ⟨r - 1, by wr_omega⟩).verts[pre.bY0 ⟨r - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt (pre.hbY0 ⟨r - 1, by wr_omega⟩)) := by congr 1
    have hy0 : (P (blk ⟨2 * r - 1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (bRay (blk ⟨2 * r - 1, by simp [BandKind.blocks]; wr_omega⟩)) 0 =
        (inp.radY₀ ⟨0, hr_pos⟩).verts[pre.bY0 ⟨0, hr_pos⟩]'(Nat.lt_of_succ_lt (pre.hbY0 ⟨0, hr_pos⟩)) := by
      have hidx : (⟨2 * r - 1, by simp [BandKind.blocks]; wr_omega⟩ : Fin (BandKind.planar.blocks * r)) =
          ⟨2 * r - 1 - 0, by simp [BandKind.blocks]; wr_omega⟩ := Fin.ext rfl
      rw [hidx]; have hb0 := (hbRay (blk ⟨2 * r - 1 - 0, by simp [BandKind.blocks]; wr_omega⟩)).1
      rw [List.getD_eq_getElem _ _ hb0]
      have hrad := inp.hradY₀_eq ⟨0, hr_pos⟩; have hbi := hbY0_eq ⟨0, hr_pos⟩
      calc (P (blk ⟨2 * r - 1 - 0, by simp [BandKind.blocks]; wr_omega⟩)).verts[bRay (blk ⟨2 * r - 1 - 0, by simp [BandKind.blocks]; wr_omega⟩)]'hb0
          = (inp.radY₀ ⟨0, hr_pos⟩).verts[bRay (blk ⟨2 * r - 1 - 0, by simp [BandKind.blocks]; wr_omega⟩)]'(hrad.symm ▸ hb0) :=
            path_verts_getElem_congr hrad.symm hb0 (hrad.symm ▸ hb0)
        _ = (inp.radY₀ ⟨0, hr_pos⟩).verts[pre.bY0 ⟨0, hr_pos⟩]'(Nat.lt_of_succ_lt (pre.hbY0 ⟨0, hr_pos⟩)) := by congr 1
    rw [pre.hYg_eq]; unfold planarCropBankY; dsimp only; rw [hx0, hyM, hy0]
  have hst_orig' : ∀ k : Fin (8 * n),
      let P_sub_k := pullPath rc.vInv rc.eInv
        ((inp.P_paths (sel k)).subpath (pre.bX0 (sel k)) ((inp.P_paths (sel k)).verts.length - 1 - pre.bY0 (sel k)))
      (st.rails k).verts = P_sub_k.verts ∧ (st.rails k).first = P_sub_k.first ∧ (st.rails k).last = P_sub_k.last := fun k => by
    have hk := hst_orig k; rw [inp.hP_paths_eq (sel k), ← hbX0_eq (sel k), ← hbY0_eq (sel k)]; exact hk
  have hguards_miss' : ∀ j : Fin Gd.length, ∀ u ∈ (pre.gSub j).verts, u ∉ st.V_st := by
    intro j u hu
    obtain ⟨a, ha⟩ := inp.hR_crop_isP (pre.gA j); obtain ⟨b', hb'⟩ := inp.hR_crop_isP (pre.gB j)
    have hba := hbR_eq (pre.gA j) a ha; have hbb := hbR_eq (pre.gB j) b' hb'
    have hlen := pre.hgLen j
    have hfirst : (Gd[j]).first = (P a).first := by
      have h0 := pre.hgPref j 0 (Nat.zero_le _); have hpos_g : 0 < (Gd[j]).verts.length := by wr_omega
      have hpos_r : 0 < (inp.R_crop (pre.gA j)).verts.length := List.length_pos_of_ne_nil (inp.hR_orth _).1.1.1
      have hf1 : (Gd[j]).verts[0]'hpos_g = (Gd[j]).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_g]; rfl
      have hf2 : (inp.R_crop (pre.gA j)).verts[0]'hpos_r = (inp.R_crop (pre.gA j)).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_r]; rfl
      rw [← hf1, h0.2, hf2, ha]
    have hlast : (Gd[j]).last = (P b').first := by
      have h0 := pre.hgSuff j 0 (Nat.zero_le _)
      have hpos_r : 0 < (inp.R_crop (pre.gB j)).verts.length := List.length_pos_of_ne_nil (inp.hR_orth _).1.1.1
      have hl1 : (Gd[j]).verts[(Gd[j]).verts.length - 1 - 0]'(by wr_omega) = (Gd[j]).last := by
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; simp
      have hf2 : (inp.R_crop (pre.gB j)).verts[0]'hpos_r = (inp.R_crop (pre.gB j)).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_r]; rfl
      rw [← hl1, h0.2, hf2, hb']
    have hu_pull : u ∈ (pullPath rc.vInv rc.eInv ((Gd[j]).subpath (bRay a) ((Gd[j]).verts.length - 1 - bRay b'))).verts := by
      have hpush : rc.emb.vEmb u ∈ (rc.emb.pushPath (pre.gSub j)).verts := List.mem_map_of_mem hu
      rw [pre.hgSub_push j, ← hba, ← hbb] at hpush
      exact List.mem_map.mpr ⟨rc.emb.vEmb u, hpush, rc.hv_left u ((pre.hgSub_p j).2.2.2.1 u hu)⟩
    exact hguards_miss_st j a b' hfirst hlast u hu_pull
  let ext := planarStripExtract_of_strip T hR arcChoice hn hs hN hc
    inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop Gd rc pre
    Z_g sel st hZg_card hZg_props hsel_mono hst_paths hst_orig'
    (hX_eq ▸ hX'_sub_X) (hY_eq ▸ hY'_sub_Y) hguards_miss'
  obtain ⟨out, ⟨extra⟩, hrc_eq, hZg_eq, hsel_eq, hst_eq, hrect_eq, _, _, hrails1, hrails2, hD_det,
      skel, hskel_B, hskel_0, hskel_2, hskel_16, hskel_20, rb', hrb_heq, ⟨refExp⟩⟩ :=
    runPlanarBandStep_of_choices_detSkel T hS hR hCyl arcChoice hn hs hN hc
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2
      inp.hRadX₀_orth inp.hRadY₀_orth inp.hG1_orth inp.hG2_orth inp.hAll_disj inp.hAll_cyc
      (L ++ Gd) inp.R_crop inp.hL_path inp.hR_orth inp.hP_in_crop inp.hP_disj
      Gd inp.hguards_miss_P (fun q hq => (inp.hguards_in_crop q hq).1)
      ext hM_out_node_iff hrings rect ms_out_sfs ms_r
  obtain ⟨b, ⟨peel0⟩, ⟨peel1⟩, ⟨peelHost⟩⟩ :=
    planarBandSphereBundle_explicit T hR hCyl arcChoice hn hs hN hc
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop Gd out extra
  have hgap_D_top := hD_det (BandSphere.top n)
  dsimp only at hgap_D_top
  obtain ⟨G, hGZ, hGg, hGVout, hGEout, hGsph, hGhost, hGhole, hGrev, hGenter, hGsel, hgap_sub⟩ :=
    planarGiven_of_bundle hn T hR hCyl arcChoice hs hN P hP c hc r blk L Gd gpairs
      hout nG gap hgap hin inp out extra b ⟨hgap_D_top.2.2.1, hgap_D_top.2.2.2⟩
  have hrc' : out.rc = rc := hrc_eq
  have hZg' : out.Z_g = Z_g := hZg_eq
  have hsel' : out.sel = sel := hsel_eq
  have hZ1_eq : out.Z1 = Z_g.image rc.emb.vEmb := by rw [out.hZ1_eq, hZg', hrc']
  have hΓ_eq : out.rc.Γ_g = rc.Γ_g := congrArg RingCropData.Γ_g hrc'
  have hrect_V : out.rc.emb.vEmb '' out.rect.V_rect = rc.emb.vEmb '' rect.V_rect := by
    cases hrc'; cases hZg'; cases hst_eq; cases hrect_eq; rfl
  have hrect_E : out.rc.emb.eEmb '' out.rect.E_rect = rc.emb.eEmb '' rect.E_rect := by
    cases hrc'; cases hZg'; cases hst_eq; cases hrect_eq; rfl
  have hrot' : rc.Ω_g.rotate out.shift =
      [rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ out.inG1 ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ out.inG2 := by
    have hr' := out.hrot; cases hrc'; cases hZg'; cases hst_eq; cases hrect_eq; exact hr'
  have hGsph0 : G.sph ⟨0, by decide⟩ = b.sph 0 := hGsph ⟨0, by decide⟩
  have hGsph1 : G.sph ⟨1, by decide⟩ = b.sph 1 := hGsph ⟨1, by decide⟩
  have hGhole0 : (G.H.hole ⟨0, by decide⟩).1 = (b.hole 0).1 := hGhole ⟨0, by decide⟩
  have hGhole1 : (G.H.hole ⟨1, by decide⟩).1 = (b.hole 1).1 := hGhole ⟨1, by decide⟩
  have hports0' : (G.sph ⟨0, by decide⟩).ports =
      [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ out.inG1.reverse := by
    rw [hGsph0, b.hports0_eq]; cases hrc'; cases hZg'; cases hst_eq; cases hrect_eq; rfl
  have hports1' : (G.sph ⟨1, by decide⟩).ports =
      [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ out.inG2.reverse := by
    rw [hGsph1, b.hports1_eq]; cases hrc'; cases hZg'; cases hst_eq; cases hrect_eq; rfl
  have hrb_cast_all : HEq out.rbm.rb rb' := hrb_heq
  have hres :
      ∃ (Γ1 Γ2 : Fin (3 * n + 2) → List (Fin rb'.M_ref.F)),
        (∀ i : Fin (3 * n + 2),
          PieceChordMatch S.graph rb'.M_ref rb'.surfCells rb'.surfRefs ((G.sph ⟨0, by decide⟩).D i) (Γ1 i) ∧
          PieceChordMatch S.graph rb'.M_ref rb'.surfCells rb'.surfRefs ((G.sph ⟨1, by decide⟩).D i) (Γ2 i) ∧
          rb'.M_ref.IsCycle (Γ1 i) ∧ rb'.M_ref.IsCycle (Γ2 i) ∧
          (∀ v, (∃ f ∈ Γ1 i, rb'.M_ref.lab f = some v) ↔ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts ∧ rb'.M_ref.IsNode v) ∧
          (∀ v, (∃ f ∈ Γ2 i, rb'.M_ref.lab f = some v) ↔ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts ∧ rb'.M_ref.IsNode v) ∧
          (∀ f ∈ Γ1 i, (∃ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts, rb'.M_ref.lab f = some v) ∧
            ∃ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts, rb'.M_ref.lab (rb'.M_ref.t0 f) = some v) ∧
          (∀ f ∈ Γ2 i, (∃ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts, rb'.M_ref.lab f = some v) ∧
            ∃ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts, rb'.M_ref.lab (rb'.M_ref.t0 f) = some v)) ∧
        Nonempty (PlanarSpherePeelExplicit S.graph n rb'.M_ref rb'.f_open₁ rb'.outer_ref
          rb'.surfCells rb'.surfRefs Γ1 (Γ2 (BandSphere.top n)) (G.sph ⟨0, by decide⟩)) ∧
        Nonempty (PlanarSpherePeelExplicit S.graph n rb'.M_ref rb'.f_open₂ rb'.outer_ref
          rb'.surfCells rb'.surfRefs Γ2 (Γ1 (BandSphere.top n)) (G.sph ⟨1, by decide⟩)) ∧
        Nonempty (PlanarHostPeelExplicit rb'.M_ref rb'.outer_ref rb'.surfCells rb'.surfRefs
          (Γ1 (BandSphere.top n)) (Γ2 (BandSphere.top n))
          (G.sph ⟨0, by decide⟩).topList (G.sph ⟨1, by decide⟩).topList
          G.H.host (G.H.hole ⟨0, by decide⟩).1 (G.H.hole ⟨1, by decide⟩).1) := by
    cases hrc'; cases hZg'; cases hst_eq; cases hrect_eq
    have hrb_eq : out.rbm.rb = rb' := eq_of_heq hrb_cast_all
    cases hrb_eq
    refine ⟨out.Γ1, out.Γ2, fun i => ?_, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · rw [hGsph0, hGsph1, b.hD0_eq, b.hD1_eq]
      exact ⟨(out.hpieces i).1, (out.hpieces i).2, (out.hΓ_props i).1, (out.hΓ_props i).2.1,
        (out.hΓ_props i).2.2.2.2.2.2.1, (out.hΓ_props i).2.2.2.2.2.2.2,
        (out.hΓ_props i).2.2.2.2.1, (out.hΓ_props i).2.2.2.2.2.1⟩
    · rw [hGsph0]; exact peel0
    · rw [hGsph1]; exact peel1
    · rw [hGsph0, hGsph1, hGhole0, hGhole1, hGhost]; exact peelHost
  obtain ⟨Γ1, Γ2, hΓ_all, hpeel0, hpeel1, hpeelH⟩ := hres
  refine ⟨G, out.inG1, out.inG2, out.shift, skel, rb', Γ1, Γ2,
    hGZ.trans hZ1_eq, hGg, ?_, ?_,
    fun t => by rw [hGsel t, hsel'], hGenter, fun o => by
      rw [hGrev o]; rcases fin2_cases o with rfl | rfl; exact b.hrev0; exact b.hrev1,
    hrot', hports0', hports1',
    fun i v hv => by rw [hGsph0, b.hD0_eq]; exact hrails1 i v hv,
    fun i v hv => by rw [hGsph1, b.hD1_eq]; exact hrails2 i v hv,
    fun i v hv => by
      rw [hGsph0, b.hD0_eq] at hv
      rcases (out.hD_parts i).1 v hv with hC | hP1
      · exact Or.inl hC
      · exact Or.inr (by rw [← inp.hP_paths_eq, ← hsel']; exact hP1),
    fun i v hv => by
      rw [hGsph1, b.hD1_eq] at hv
      rcases (out.hD_parts i).2 v hv with hC | hP2
      · exact Or.inl hC
      · exact Or.inr (by rw [← inp.hP_paths_eq, ← hsel']; exact hP2),
    fun i => by
      have hd_all := hD_det i
      dsimp only [ext, planarStripExtract_of_strip] at hd_all ⊢
      have hd := And.intro hd_all.1 hd_all.2.1
      rw [hGsph0, hGsph1, b.hD0_eq, b.hD1_eq]
      rw [inp.hradX₀_eq, inp.hradY₀_eq, inp.hradX₀_eq, inp.hradY₀_eq,
        ← hbX0_eq, ← hbY0_eq, ← hbX0_eq, ← hbY0_eq] at hd
      exact hd,
    hgap_sub,
    hΓ_all, hskel_B, hskel_0, hskel_2, hskel_16, hskel_20, ⟨refExp⟩, hpeel0, hpeel1, hpeelH⟩
  · rw [hGVout, b.hVout_def]; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, hΓ_eq, hZ1_eq, hrect_V, hGsph0, hGsph1]
  · rw [hGEout, b.hEout_def]; ext e
    simp only [Set.mem_ofPred_eq, hΓ_eq, hZ1_eq, hrect_E]

end

end MinorDecomp
