module

public import MinorDecomp.Nest.Lemma107LetterHandleInput
import MinorDecomp.Nest.LetterHandleRaysJoin

/-!
# The gap radial paths of a handle band (Lemma 10.7)

Formalizes the gap radial path fields of `BandSphereData` (`cut`, `join`, `enter`, `enter_le`,
`join_lt_cut`, `cut_opening`, `contacts`, `ray_off`, `enter_out`, `ray_cells`, `ray_orth`,
`join_last`, `gap_order`, `leg_outside`) for a handle band in Lemma 10.7 (`lem:band-step`) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026).

## Main result

* `letterHandleRays : LetterHandleRaysStatement`: proves the complete 11-conjunct gap radial path
  specification for the single opening of a handle band
  (`MinorDecomp/Nest/Lemma107LetterHandleInput.lean`).
-/

namespace MinorDecomp

public section

/-- **The gap radial paths of a handle band** (Lemma 10.7).
Sets `cut := su.cyc.fg`, chooses `join` as the last node of `sph.M` along the gap radial path on the
top level cycle `sph.D (BandSphere.top n)` strictly before `cut`, and sets `enter := join`. -/
theorem letterHandleRays : LetterHandleRaysStatement := by
  classical
  intro S R T hR arcChoice s p n c hn hs C hN hc_room K P _hP nG gap _hgap mP
    P_paths radX₀ radY₀ su ch X sph hsM _hsfo hsft hscs _hsrefs hD hports Z hZ hM_out_node
  let o0 : Fin (BandKind.letter .handle).openings := ⟨0, by decide⟩
  have ho_eq : ∀ o : Fin (BandKind.letter .handle).openings, o = o0 := fun ⟨v, hv⟩ =>
    Fin.ext (by change v < 1 at hv; change v = 0; wr_omega)
  -- For each `k : Fin (nG o0)`, define `join0 k` as the largest index `< su.cyc.fg k` on
  -- `sph.D (BandSphere.top n)` that is a node of `sph.M`.
  let topNodes (k : Fin (nG o0)) : Finset ℕ :=
    (Finset.range (su.cyc.fg k)).filter fun j =>
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts ∧
      sph.M.IsNode ((P (gap o0 k)).verts.getD j 0)
  have htop_ne : ∀ k : Fin (nG o0), (topNodes k).Nonempty := fun k => by
    obtain ⟨j, hj, hD_j, hN_j⟩ :=
      HandleRays.exists_sph_node_on_top su ch X sph hsM hsft hscs hD hports k
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hD_j, hN_j⟩⟩
  let join0 : Fin (nG o0) → ℕ := fun k => (topNodes k).max' (htop_ne k)
  have hjoin0_lt : ∀ k, join0 k < su.cyc.fg k := fun k =>
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (topNodes k) (htop_ne k))).1
  have hjoin0_D : ∀ k, (P (gap o0 k)).verts.getD (join0 k) 0 ∈ (sph.D (BandSphere.top n)).verts :=
    fun k => (Finset.mem_filter.mp (Finset.max'_mem (topNodes k) (htop_ne k))).2.1
  have hjoin0_node : ∀ k, sph.M.IsNode ((P (gap o0 k)).verts.getD (join0 k) 0) :=
    fun k => (Finset.mem_filter.mp (Finset.max'_mem (topNodes k) (htop_ne k))).2.2
  have hjoin0_max : ∀ k j, join0 k < j → j ≤ su.cyc.fg k →
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
      ¬ sph.M.IsNode ((P (gap o0 k)).verts.getD j 0) := by
    intro k j hgt hle hjD hjN
    have hj_lt : j < su.cyc.fg k := by
      have hj_vlt : j < (P (gap o0 k)).verts.length := lt_of_le_of_lt hle (su.cyc.hfg k)
      have hjC := ((HandleRays.contacts su sph hD k (BandSphere.top n)).1 j hle).mp hjD
      exact (HandleRays.contacts su sph hD k (BandSphere.top n)).2 j hj_vlt hjC
    have hmem : j ∈ topNodes k :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hjD, hjN⟩
    have hle' : j ≤ join0 k := Finset.le_max' (topNodes k) j hmem
    wr_omega
  have hTop_node : ∀ (k : Fin (nG o0)) (j : ℕ), j ≤ su.cyc.fg k →
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
      (su.ext.rc.M_out.IsNode ((P (gap o0 k)).verts.getD j 0) ↔
        R.map.IsNode ((P (gap o0 k)).verts.getD j 0)) := by
    intro k j hj _
    have hfg := su.cyc.hfg k
    have hj_lt : j < (P (gap o0 k)).verts.length := lt_of_le_of_lt hj hfg
    have hv_out : (P (gap o0 k)).verts.getD j 0 ∈
        (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
      rw [List.getD_eq_getElem _ _ hj_lt]
      exact (su.cyc.hG_trim k).2.2.2.1.2.2.2.1 _
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩)
    exact hM_out_node _ hv_out
  let cut : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → ℕ :=
    fun ⟨v, hv⟩ => match v, hv with
      | 0, _ => fun k => su.cyc.fg k
      | _ + 1, hv => absurd hv (by change ¬ _ + 1 < 1; wr_omega)
  let join : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → ℕ :=
    fun ⟨v, hv⟩ => match v, hv with
      | 0, _ => fun k => join0 k
      | _ + 1, hv => absurd hv (by change ¬ _ + 1 < 1; wr_omega)
  refine ⟨cut, join, join, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o k; exact le_refl _
  · intro o k
    rcases ho_eq o with rfl
    exact ⟨hjoin0_lt k, su.cyc.hfg k⟩
  · intro o k
    rcases ho_eq o with rfl
    have hco := HandleRays.cut_opening su sph hports k
    exact ⟨hco.1, hco.2.1, fun j hj _ => hco.2.2 j hj⟩
  · intro o k i
    rcases ho_eq o with rfl
    exact HandleRays.contacts su sph hD k i
  · intro o k j hj
    rcases ho_eq o with rfl
    exact ⟨HandleRays.ray_off su Z hZ k j hj, fun o' ho' => absurd (ho_eq o') ho'⟩
  · intro o k
    rcases ho_eq o with rfl
    exact ⟨hjoin0_node k, Or.inl (hjoin0_D k)⟩
  · intro o k
    rcases ho_eq o with rfl
    exact HandleRays.ray_cells su ch X sph hsM hsft hscs hD k (le_of_lt (hjoin0_lt k))
      (hjoin0_D k) (hjoin0_node k)
  · intro o k i
    rcases ho_eq o with rfl
    exact HandleRays.ray_orth su sph hD k (le_of_lt (hjoin0_lt k)) (hjoin0_D k) i
  · intro o k
    rcases ho_eq o with rfl
    have hle_j : join0 k ≤ su.cyc.fg k := le_of_lt (hjoin0_lt k)
    have hiff_j :=
      (HandleRays.sph_node_iff_out su ch X sph hsM hsft hscs hD k hle_j (hjoin0_D k)).trans
        (hTop_node k (join0 k) hle_j (hjoin0_D k))
    refine ⟨hjoin0_D k, hiff_j.mp (hjoin0_node k), hjoin0_node k, fun j hj1 hj2 hjD => ?_⟩
    have hiff :=
      (HandleRays.sph_node_iff_out su ch X sph hsM hsft hscs hD k hj2 hjD).trans
        (hTop_node k j hj2 hjD)
    have hnsph := hjoin0_max k j hj1 hj2 hjD
    exact ⟨fun hR_n => hnsph (hiff.mpr hR_n), hnsph⟩
  · intro o i
    rcases ho_eq o with rfl
    exact Or.inl (HandleRays.gap_order su sph hD i)
  · intro o k
    rcases ho_eq o with rfl
    exact HandleRays.leg_outside su sph hD k (le_of_lt (hjoin0_lt k)) (hjoin0_D k)

end

end MinorDecomp
