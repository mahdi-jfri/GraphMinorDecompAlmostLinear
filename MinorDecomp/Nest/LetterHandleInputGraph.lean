module

public import MinorDecomp.Nest.LetterHandleInputFt
import MinorDecomp.Nest.Lemma107LetterHandleSphereEx
import MinorDecomp.Nest.Lemma107LetterHandleNodup
import MinorDecomp.Wram.FastArithHook

/-!
# Terminals, graph coverage, enclosure, and middle-path avoidance for the host input of a handle
band

Supports the proof of `LetterHandleInputStatement` (Lemma 10.7, `lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026).

This file proves:
1. Terminal properties: `ports_src`, `openPort_not_inXY`, `ports_top`.
2. The graph fields of `LetterHandleHostInput`: `src_Z`, `src_Eout`, `Vout_src`, `cover_V`,
   `cover_E` (using `RetainedRectData.hisolated`), and `sites_not_Vout`.
3. `enclose_out`: every outstanding vertex and edge lies in the inner subgraph of the cycle
   `C (g + 2)`.
4. `mid_rails_not_Vout`: the middle paths `3n + 4, …, 4n + 3` of both families miss `su.Vout`.
-/

namespace MinorDecomp

namespace HandleInput

section Graph

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path} {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## Terminal helpers and inner subgraph comparison -/

/-- An opening terminal that does not lie on `Ω_g` lies on one of the four long sides. -/
private theorem openPort_side_of_not_Ω {v : ℕ} (hv : v ∈ su.openPorts)
    (hvΩ : v ∉ su.ext.rc.Ω_g) : ∃ φ : Fin 2, v ∈ su.Rs φ ∨ v ∈ su.Ls φ := by
  simp only [LetterHandleSetup.openPorts, List.mem_append, List.mem_singleton,
    List.mem_reverse] at hv
  have hΩ : ∀ u ∈ su.Ωc, u ∈ su.ext.rc.Ω_g := fun _ h => su.mem_Ωc.mp h
  rw [su.Ωc_eq] at hΩ
  have hx1 : ∀ φ, su.x1' φ ∈ su.ext.rc.Ω_g := fun φ =>
    su.Xb_Ω (φ := φ) (by simp [LetterHandleSetup.Xb])
  have hxR : ∀ φ, su.xR' φ ∈ su.ext.rc.Ω_g := fun φ =>
    su.Xb_Ω (φ := φ) (by simp [LetterHandleSetup.Xb])
  have hy1 : ∀ φ, su.y1' φ ∈ su.ext.rc.Ω_g := fun φ =>
    su.Yb_Ω (φ := φ) (by simp [LetterHandleSetup.Yb])
  have hyR : ∀ φ, su.yR' φ ∈ su.ext.rc.Ω_g := fun φ =>
    su.Yb_Ω (φ := φ) (by simp [LetterHandleSetup.Yb])
  have hG1 : ∀ u ∈ su.prep.inG1, u ∈ su.ext.rc.Ω_g := fun u hu => hΩ u (by simp [hu])
  have hG2 : ∀ u ∈ su.prep.inG2, u ∈ su.ext.rc.Ω_g := fun u hu => hΩ u (by simp [hu])
  have hG3 : ∀ u ∈ su.prep.inG3, u ∈ su.ext.rc.Ω_g := fun u hu => hΩ u (by simp [hu])
  have hG4 : ∀ u ∈ su.prep.inG4, u ∈ su.ext.rc.Ω_g := fun u hu => hΩ u (by simp [hu])
  rcases hv with ((((((((((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h) |
      rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h
  · exact (hvΩ (hxR 0)).elim
  · exact (hvΩ (hG1 v h)).elim
  · exact (hvΩ (hx1 1)).elim
  · exact ⟨1, Or.inr h⟩
  · exact (hvΩ (hy1 1)).elim
  · exact (hvΩ (hG4 v h)).elim
  · exact (hvΩ (hx1 0)).elim
  · exact ⟨0, Or.inr h⟩
  · exact (hvΩ (hy1 0)).elim
  · exact (hvΩ (hG3 v h)).elim
  · exact (hvΩ (hyR 1)).elim
  · exact ⟨1, Or.inl h⟩
  · exact (hvΩ (hxR 1)).elim
  · exact (hvΩ (hG2 v h)).elim
  · exact (hvΩ (hyR 0)).elim
  · exact ⟨0, Or.inl h⟩

private theorem inner_posTrace_verts {v : ℕ}
    (hv : v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts) :
    v ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded su.gR) (hN.avoids_center su.gR))).verts := by
  rw [su.ext.rc.hΓ_eq] at hv
  rcases hv with (⟨c, hc, hlc⟩ | ⟨idx, hd, hv'⟩) | ⟨z, hlz, hd⟩
  · obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c).mp ⟨c, hc, T.map.toMap.sameEdge_refl c⟩
    have hF := T.fullTrace_isCycle hR (hN.grounded su.gR) (hN.avoids_center su.gR)
    left; left
    rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
    · exact ⟨d, hd, h ▸ hlc⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
      exact ⟨_, List.getElem_mem _,
        (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc)⟩
    · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc)⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
      have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc
      rw [T.valid.1.t0_t2] at h1
      exact ⟨_, List.getElem_mem _,
        (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans
          ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
  · exact Or.inl (Or.inr ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp hd, hv'⟩)
  · exact Or.inr ⟨z, hlz, (T.posTrace_sameFaceSide_iff _ _ _).mp hd⟩

private theorem inner_posTrace_edges {e : ℕ}
    (he : e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    e ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded su.gR) (hN.avoids_center su.gR))).edges := by
  rw [su.ext.rc.hΓ_eq] at he
  obtain ⟨idx, hd, hei⟩ := he
  exact ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp hd, hei⟩

/-- Every opening terminal lies in the inner subgraph of `Γ_g`. -/
private theorem openPort_mem_inner {v : ℕ} (hv : v ∈ su.openPorts) :
    v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
  by_cases hvΩ : v ∈ su.ext.rc.Ω_g
  · have htr : v ∈ T.trackNodes su.ext.rc.Γ_g := (su.ext.rc.hΩ_track v).mp hvΩ
    exact ((part_g su).2.2.1 ▸ htr).1
  · obtain ⟨φ, hside⟩ := openPort_side_of_not_Ω su hv hvΩ
    exact (su.side_inR hside).isIn.inner

/-- Every outstanding vertex lies in the inner subgraph of `Γ_g`. -/
private theorem Vout_mem_inner {v : ℕ} (hv : v ∈ su.Vout) :
    v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
  rcases hv.2.2 with ⟨hnotA, -, -⟩ | hport
  · have hnotO : v ∉ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := fun hO =>
      hnotA ((Ma_hasVert_iff su v).mpr hO)
    have hu : v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts ∪
        (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
      rw [(part_g su).2.2.2.1]; exact hv.1
    exact hu.resolve_right hnotO
  · exact openPort_mem_inner su hport

public section

/-! ## Opening terminals -/

/-- Every opening terminal lies among the corners, gaps, and long sides. -/
theorem ports_src (sph : BandSphere S.graph n) (hports : sph.ports = su.openPorts) :
    ∀ v ∈ sph.ports,
      v ∈ [su.x1' 0, su.xR' 0, su.y1' 0, su.yR' 0, su.x1' 1, su.xR' 1, su.y1' 1, su.yR' 1] ++
        su.prep.inG1 ++ su.prep.inG2 ++ su.prep.inG3 ++ su.prep.inG4 ++
        su.Rs 0 ++ su.Ls 0 ++ su.Rs 1 ++ su.Ls 1 := by
  intro v hv
  rw [hports] at hv
  simp only [LetterHandleSetup.openPorts, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, List.mem_reverse] at hv ⊢
  rcases hv with ((((((((((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h) |
      rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h <;> tauto

/-- An opening terminal that lies on `Ω_g` is not in the interior of any of the four boundaries. -/
theorem openPort_not_inXY {v : ℕ} (hv : v ∈ su.openPorts) (hvΩ : v ∈ su.ext.rc.Ω_g) :
    ∀ φ : Fin 2, v ∉ su.inX' φ ∧ v ∉ su.inY' φ := by
  have hnd := su.Ωc_nodup
  rw [su.Ωc_eq] at hnd
  have hnd' : ([su.x1' 0] ++ su.inX' 0 ++ [su.xR' 0] ++ su.prep.inG1 ++
      [su.x1' 1] ++ su.inX' 1 ++ [su.xR' 1] ++ su.prep.inG2 ++
      [su.yR' 0] ++ su.inY' 0 ++ [su.y1' 0] ++ su.prep.inG3 ++
      [su.yR' 1] ++ su.inY' 1 ++ [su.y1' 1] ++ su.prep.inG4).Nodup := by
    simpa only [LetterHandleSetup.Xb, LetterHandleSetup.Yb, List.append_assoc] using hnd
  have hnot_side : ∀ φ : Fin 2, v ∉ su.Rs φ ∧ v ∉ su.Ls φ := fun φ =>
    ⟨fun h => su.sides_not_Ω (Or.inl h) hvΩ, fun h => su.sides_not_Ω (Or.inr h) hvΩ⟩
  simp only [LetterHandleSetup.openPorts, List.mem_append, List.mem_singleton,
    List.mem_reverse] at hv
  have hcnt := List.nodup_iff_count_le_one.mp hnd' v
  simp only [List.count_append, List.count_singleton, beq_iff_eq] at hcnt
  have hcase_pos :
      0 < (if su.x1' 0 = v then 1 else 0) + (if su.xR' 0 = v then 1 else 0) +
          su.prep.inG1.count v + (if su.x1' 1 = v then 1 else 0) +
          (if su.xR' 1 = v then 1 else 0) + su.prep.inG2.count v +
          (if su.yR' 0 = v then 1 else 0) + (if su.y1' 0 = v then 1 else 0) +
          su.prep.inG3.count v + (if su.yR' 1 = v then 1 else 0) +
          (if su.y1' 1 = v then 1 else 0) + su.prep.inG4.count v := by
    have h0 := hnot_side 0; have h1 := hnot_side 1
    rcases hv with ((((((((((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h) |
        rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h
    all_goals first
      | exact absurd h h0.1
      | exact absurd h h0.2
      | exact absurd h h1.1
      | exact absurd h h1.2
      | (have := List.count_pos_iff.mpr h; wr_omega)
      | simp
  intro φ
  obtain rfl | rfl : φ = 0 ∨ φ = 1 := by fin_cases φ <;> simp
  all_goals constructor <;> intro hin <;> (have := List.count_pos_iff.mpr hin; wr_omega)

/-- Every opening terminal misses the top cycle `D_{3n+1}`. -/
theorem ports_top (sph : BandSphere S.graph n)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = su.openPorts) :
    ∀ v ∈ sph.ports, v ∉ (sph.D (BandSphere.top n)).verts := by
  intro v hv hvD
  rw [hports] at hv
  rw [hD (BandSphere.top n)] at hvD
  let top : Fin (3 * n + 3) := ⟨3 * n + 1, by wr_omega⟩
  change v ∈ (su.cyc.D top).verts at hvD
  let kA := letterRailA hn top
  let kB := letterRailB hn top
  have hkA_in : 2 ≤ kA.1 ∧ kA.1 ≤ 8 * n - 3 := by dsimp [kA, letterRailA, top]; wr_omega
  have hkB_in : 2 ≤ kB.1 ∧ kB.1 ≤ 8 * n - 3 := by dsimp [kB, letterRailB, top]; wr_omega
  by_cases hvΩ : v ∈ su.ext.rc.Ω_g
  · have hnotXY := openPort_not_inXY su hv hvΩ
    obtain ⟨φ, (hX | hY) | (hX | hY)⟩ := top_Ω_on_rail su hvD hvΩ
    · exact (hnotXY φ).1 (su.mem_inX hkA_in.1 hkA_in.2 hX hvΩ)
    · exact (hnotXY φ).2 (su.mem_inY hkA_in.1 hkA_in.2 hY hvΩ)
    · exact (hnotXY φ).1 (su.mem_inX hkB_in.1 hkB_in.2 hX hvΩ)
    · exact (hnotXY φ).2 (su.mem_inY hkB_in.1 hkB_in.2 hY hvΩ)
  · obtain ⟨φ₀, hside₀⟩ := openPort_side_of_not_Ω su hv hvΩ
    have hvI : v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
      (su.side_inR hside₀).isIn.inner
    rcases (su.cyc.hD_verts top v).mp hvD with ⟨φ, k, hk, hvm⟩ | ⟨P, hP, hvP⟩
    · have hfull : v ∈ (P_paths φ (su.ext.sel φ k)).verts := su.mid_full top φ k hvm
      have hk_in : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact hkA_in
        · exact hkB_in
      rcases hside₀ with hR' | hL'
      · exact su.full_disj (Or.inr (fun he => by
          have := congrArg Fin.val he; dsimp only at this; wr_omega)) hfull ((su.side_full φ₀).1 hR')
      · exact su.full_disj (Or.inr (fun he => by
          have := congrArg Fin.val he; dsimp only at this; wr_omega)) hfull ((su.side_full φ₀).2 hL')
    · exact hvΩ (su.inOut hvI (su.arc_out top hP hvP))

/-! ## Graph fields of `LetterHandleHostInput` -/

/-- Vertices of any of the three sources miss the deletion set `su.Zs`. -/
theorem src_Z :
    ∀ v, (Ma su).HasVert v ∨ (MR su 0).HasVert v ∨ (MR su 1).HasVert v → v ∉ su.Zs := by
  intro v hsrc hvZ
  have hrect : ∀ φ : Fin 2, (MR su φ).HasVert v → False := fun φ hR' => by
    obtain ⟨u, huV, rfl⟩ := (MR_hasVert_iff su φ v).mp hR'
    obtain ⟨w, hwZ, hweq⟩ := Finset.mem_image.mp hvZ
    have hu_sub := (su.ext.st φ).hV_sub ((su.prep.rect φ).hV_sub_st huV)
    have hw_lt := (su.ext.hZg_props w hwZ).1
    have hwu : w = u := su.ext.rc.emb.hv_inj hw_lt hu_sub.1 hweq
    exact hu_sub.2 (hwu ▸ hwZ)
  rcases hsrc with hA | h0 | h1
  · exact su.prep.hZ1_miss_Og v hvZ ((Ma_hasVert_iff su v).mp hA)
  · exact hrect 0 h0
  · exact hrect 1 h1

/-- Edges of cells of any of the three sources miss `su.Eout`. -/
theorem src_Eout :
    ∀ c ∈ (Ma su).cells ++ (MR su 0).cells ++ (MR su 1).cells, ∀ e ∈ c.edges, e ∉ su.Eout := by
  intro c hc e he hE
  simp only [List.mem_append] at hc
  rcases hc with (hA | h0) | h1
  · exact hE.choose_spec.2.2.1 c hA he
  · exact hE.choose_spec.2.2.2 0 c h0 he
  · exact hE.choose_spec.2.2.2 1 c h1 he

/-- Any vertex of a source that belongs to `su.Vout` is an opening terminal. -/
theorem Vout_src (sph : BandSphere S.graph n) (hports : sph.ports = su.openPorts) :
    ∀ v ∈ su.Vout, (Ma su).HasVert v ∨ (MR su 0).HasVert v ∨ (MR su 1).HasVert v →
      v ∈ sph.ports := by
  intro v hv hsrc
  rw [hports]
  rcases hv.2.2 with ⟨hnotA, hnot0, hnot1⟩ | hport
  · rcases hsrc with hA | h0 | h1
    · exact absurd hA hnotA
    · exact absurd h0 hnot0
    · exact absurd h1 hnot1
  · exact hport

/-- Every surviving vertex of `S - Z` outside `su.Vout` lies in one of the three sources. -/
theorem cover_V :
    ∀ v, v < S.graph.n → v ∉ su.Zs → v ∉ su.Vout →
      (Ma su).HasVert v ∨ (MR su 0).HasVert v ∨ (MR su 1).HasVert v := by
  intro v hvlt hvZ hnotV
  by_contra h
  exact hnotV ⟨hvlt, hvZ, Or.inl ⟨fun hA => h (Or.inl hA),
    fun h0 => h (Or.inr (Or.inl h0)), fun h1 => h (Or.inr (Or.inr h1))⟩⟩

/-- Every surviving edge of `S - Z` outside `su.Eout` lies in a cell of one of the three sources. -/
theorem cover_E :
    ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ su.Zs → (S.graph.edge ⟨e, h⟩).2 ∉ su.Zs →
      e ∉ su.Eout →
      (∃ c ∈ (Ma su).cells, e ∈ c.edges) ∨ (∃ c ∈ (MR su 0).cells, e ∈ c.edges) ∨
        ∃ c ∈ (MR su 1).cells, e ∈ c.edges := by
  intro e h hz1 hz2 hnotE
  have heU : e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges ∪
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
    rw [(part_g su).2.2.2.2.2.1]; exact h
  rcases heU with heI | heO
  · obtain ⟨j₀, hj₀, rfl⟩ := (su.ext.rc.emb.he_img e).mp heI
    have hends := su.ext.rc.emb.he_ends j₀ hj₀
    wr_set u₀ := (su.ext.rc.S_g.graph.edge ⟨j₀, hj₀⟩).1
    wr_set w₀ := (su.ext.rc.S_g.graph.edge ⟨j₀, hj₀⟩).2
    have hu₀_lt : u₀ < su.ext.rc.S_g.graph.n := (su.ext.rc.hS_g.1 _ (List.getElem_mem hj₀)).1
    have hw₀_lt : w₀ < su.ext.rc.S_g.graph.n := (su.ext.rc.hS_g.1 _ (List.getElem_mem hj₀)).2
    have h1eq : (S.graph.edge ⟨su.ext.rc.emb.eEmb j₀, h⟩).1 = su.ext.rc.emb.vEmb u₀ := by
      simp only [hends]
    have h2eq : (S.graph.edge ⟨su.ext.rc.emb.eEmb j₀, h⟩).2 = su.ext.rc.emb.vEmb w₀ := by
      simp only [hends]
    have hu₀_notZ : u₀ ∉ su.ext.Z_g := fun huZ =>
      hz1 (h1eq ▸ Finset.mem_image.mpr ⟨u₀, huZ, rfl⟩)
    have hw₀_notZ : w₀ ∉ su.ext.Z_g := fun hwZ =>
      hz2 (h2eq ▸ Finset.mem_image.mpr ⟨w₀, hwZ, rfl⟩)
    -- Helper: if an endpoint `emb.vEmb x₀` is not in `su.Vout`, then `x₀` lies in `(rect φ).V_rect`
    -- for some `φ` off the corners and long sides, so `hisolated` places `j₀` in `(rect φ).E_rect`.
    have hfrom_end : ∀ {x₀ y₀ : ℕ}, x₀ < su.ext.rc.S_g.graph.n → x₀ ∉ su.ext.Z_g →
        y₀ ∉ su.ext.Z_g → Joins (su.ext.rc.S_g.graph.edge ⟨j₀, hj₀⟩) x₀ y₀ →
        su.ext.rc.emb.vEmb x₀ ∉ su.Vout →
        (∃ c ∈ (MR su 0).cells, su.ext.rc.emb.eEmb j₀ ∈ c.edges) ∨
          ∃ c ∈ (MR su 1).cells, su.ext.rc.emb.eEmb j₀ ∈ c.edges := by
      intro x₀ y₀ hx₀_lt hx₀_Z hy₀_Z hjoin hx_notV
      have hx_lt : su.ext.rc.emb.vEmb x₀ < S.graph.n := su.ext.rc.emb.hv_lt x₀ hx₀_lt
      have hx_notZ : su.ext.rc.emb.vEmb x₀ ∉ su.Zs := fun hZ => by
        obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hZ
        exact hx₀_Z ((su.ext.rc.emb.hv_inj (su.ext.hZg_props z hz).1 hx₀_lt hze) ▸ hz)
      have hx_notPort : su.ext.rc.emb.vEmb x₀ ∉ su.openPorts := fun hp =>
        hx_notV ⟨hx_lt, hx_notZ, Or.inr hp⟩
      have hx_src := cover_V su _ hx_lt hx_notZ hx_notV
      -- Show `x₀ ∈ (su.prep.rect φ).V_rect` for some `φ : Fin 2`.
      have hx₀_V : ∃ φ : Fin 2, x₀ ∈ (su.prep.rect φ).V_rect := by
        rcases hx_src with hA | h0 | h1
        · have hxO : su.ext.rc.emb.vEmb x₀ ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
            (Ma_hasVert_iff su _).mp hA
          have hxI : su.ext.rc.emb.vEmb x₀ ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
            (su.ext.rc.emb.hv_img _).mpr ⟨x₀, hx₀_lt, rfl⟩
          have hxΩ : su.ext.rc.emb.vEmb x₀ ∈ su.ext.rc.Ω_g := su.inOut hxI hxO
          have hxΩc : su.ext.rc.emb.vEmb x₀ ∈ su.Ωc := su.mem_Ωc.mpr hxΩ
          rw [su.Ωc_eq] at hxΩc
          have hinXY : ∃ φ : Fin 2,
              su.ext.rc.emb.vEmb x₀ ∈ su.inX' φ ∨ su.ext.rc.emb.vEmb x₀ ∈ su.inY' φ := by
            simp only [LetterHandleSetup.Xb, LetterHandleSetup.Yb, List.mem_append,
              List.mem_singleton] at hxΩc
            have hnotP := hx_notPort
            simp only [LetterHandleSetup.openPorts, List.mem_append, List.mem_singleton,
              List.mem_reverse, not_or] at hnotP
            rcases hxΩc with (((((((h | h) | h) | h) | h) | h) | h) | h)
            · rcases h with (h | h) | h
              · exact absurd h hnotP.1.1.1.1.1.1.1.1.1.2
              · exact ⟨0, Or.inl h⟩
              · exact absurd h hnotP.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
            · exact absurd h hnotP.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
            · rcases h with (h | h) | h
              · exact absurd h hnotP.1.1.1.1.1.1.1.1.1.1.1.1.1.2
              · exact ⟨1, Or.inl h⟩
              · exact absurd h hnotP.1.1.1.2
            · exact absurd h hnotP.1.1.2
            · rcases h with (h | h) | h
              · exact absurd h hnotP.1.2
              · exact ⟨0, Or.inr h⟩
              · exact absurd h hnotP.1.1.1.1.1.1.1.2
            · exact absurd h hnotP.1.1.1.1.1.1.2
            · rcases h with (h | h) | h
              · exact absurd h hnotP.1.1.1.1.1.2
              · exact ⟨1, Or.inr h⟩
              · exact absurd h hnotP.1.1.1.1.1.1.1.1.1.1.1.2
            · exact absurd h hnotP.1.1.1.1.1.1.1.1.1.1.2
          obtain ⟨φ, hφ⟩ := hinXY
          have hmem_bdry : ∃ u, (u ∈ (su.prep.rect φ).inX ∨ u ∈ (su.prep.rect φ).inY) ∧
              su.ext.rc.emb.vEmb u = su.ext.rc.emb.vEmb x₀ := by
            rcases hφ with hX | hY
            · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hX; exact ⟨u, Or.inl hu, heq⟩
            · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hY; exact ⟨u, Or.inr hu, heq⟩
          obtain ⟨u, huXY, hueq⟩ := hmem_bdry
          have hu_fl : some u ∈ (su.prep.rect φ).M_rect.faceLabs (su.prep.rect φ).f_rect := by
            rw [(su.prep.rect φ).hf_labs]
            refine List.mem_map_of_mem ?_
            rcases huXY with hX | hY
            · simp [hX]
            · simp [hY]
          simp only [NodeMap.faceLabs, List.mem_map] at hu_fl
          obtain ⟨z, -, hzl⟩ := hu_fl
          have huV : u ∈ (su.prep.rect φ).V_rect := (su.prep.rect φ).hnodes_sub u ⟨z, hzl⟩
          have hu_lt : u < su.ext.rc.S_g.graph.n :=
            ((su.ext.st φ).hV_sub ((su.prep.rect φ).hV_sub_st huV)).1
          exact ⟨φ, (su.ext.rc.emb.hv_inj hu_lt hx₀_lt hueq) ▸ huV⟩
        · obtain ⟨u, huV, hueq⟩ := (MR_hasVert_iff su 0 _).mp h0
          have hu_lt : u < su.ext.rc.S_g.graph.n :=
            ((su.ext.st 0).hV_sub ((su.prep.rect 0).hV_sub_st huV)).1
          exact ⟨0, (su.ext.rc.emb.hv_inj hu_lt hx₀_lt hueq) ▸ huV⟩
        · obtain ⟨u, huV, hueq⟩ := (MR_hasVert_iff su 1 _).mp h1
          have hu_lt : u < su.ext.rc.S_g.graph.n :=
            ((su.ext.st 1).hV_sub ((su.prep.rect 1).hV_sub_st huV)).1
          exact ⟨1, (su.ext.rc.emb.hv_inj hu_lt hx₀_lt hueq) ▸ huV⟩
      obtain ⟨φ, hx₀_Vφ⟩ := hx₀_V
      have hx₀_off : x₀ ∉ [(su.prep.rect φ).x1] ++ [(su.prep.rect φ).xR] ++
          (su.prep.rect φ).inR ++ [(su.prep.rect φ).yR] ++ [(su.prep.rect φ).y1] ++
          (su.prep.rect φ).inL := by
        intro hmem
        have hmap := List.mem_map_of_mem (f := su.ext.rc.emb.vEmb) hmem
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton] at hmap
        have hnotP := hx_notPort
        simp only [LetterHandleSetup.openPorts, List.mem_append, List.mem_singleton,
          List.mem_reverse, not_or] at hnotP
        obtain rfl | rfl : φ = 0 ∨ φ = 1 := by fin_cases φ <;> simp
        · rcases hmap with ((((h | h) | h) | h) | h) | h
          · exact hnotP.1.1.1.1.1.1.1.1.1.2 h
          · exact hnotP.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 h
          · exact hnotP.2 h
          · exact hnotP.1.2 h
          · exact hnotP.1.1.1.1.1.1.1.2 h
          · exact hnotP.1.1.1.1.1.1.1.1.2 h
        · rcases hmap with ((((h | h) | h) | h) | h) | h
          · exact hnotP.1.1.1.1.1.1.1.1.1.1.1.1.1.2 h
          · exact hnotP.1.1.1.2 h
          · exact hnotP.1.1.1.1.2 h
          · exact hnotP.1.1.1.1.1.2 h
          · exact hnotP.1.1.1.1.1.1.1.1.1.1.1.2 h
          · exact hnotP.1.1.1.1.1.1.1.1.1.1.1.1.2 h
      have hiso := (su.prep.rect φ).hisolated ⟨j₀, hj₀⟩ x₀ y₀ hjoin hx₀_Z hy₀_Z hx₀_Vφ hx₀_off
      have hcov := (letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)).2.2.2.2 _
        ⟨j₀, hiso.2, rfl⟩
      obtain rfl | rfl : φ = 0 ∨ φ = 1 := by fin_cases φ <;> simp
      · exact Or.inl hcov
      · exact Or.inr hcov
    by_cases hcA : ∃ c ∈ (Ma su).cells, su.ext.rc.emb.eEmb j₀ ∈ c.edges
    · exact Or.inl hcA
    by_cases hc0 : ∃ c ∈ (MR su 0).cells, su.ext.rc.emb.eEmb j₀ ∈ c.edges
    · exact Or.inr (Or.inl hc0)
    by_cases hc1 : ∃ c ∈ (MR su 1).cells, su.ext.rc.emb.eEmb j₀ ∈ c.edges
    · exact Or.inr (Or.inr hc1)
    have hnotA : ∀ c ∈ su.ext.rc.outerCells, su.ext.rc.emb.eEmb j₀ ∉ c.edges :=
      fun c hc hec => hcA ⟨c, hc, hec⟩
    have hnotR : ∀ φ, ∀ c ∈ liftRectCells su.ext.rc (su.prep.rect φ),
        su.ext.rc.emb.eEmb j₀ ∉ c.edges := by
      intro φ c hc hec
      obtain rfl | rfl : φ = 0 ∨ φ = 1 := by fin_cases φ <;> simp
      · exact hc0 ⟨c, hc, hec⟩
      · exact hc1 ⟨c, hc, hec⟩
    by_cases h1V : su.ext.rc.emb.vEmb u₀ ∈ su.Vout
    · by_cases h2V : su.ext.rc.emb.vEmb w₀ ∈ su.Vout
      · exact (hnotE ⟨h, h1eq.symm ▸ h1V, h2eq.symm ▸ h2V, hnotA, hnotR⟩).elim
      · exact Or.inr (hfrom_end hw₀_lt hw₀_notZ hu₀_notZ (Or.inr ⟨rfl, rfl⟩) h2V)
    · exact Or.inr (hfrom_end hu₀_lt hu₀_notZ hw₀_notZ (Or.inl ⟨rfl, rfl⟩) h1V)
  · exact Or.inl ((letterAnnulus_cells su.ext.rc su.msA).2.2.2.2 e heO)

/-- No society vertex of `S` belongs to `su.Vout`. -/
theorem sites_not_Vout : ∀ v ∈ S.sites, v ∉ su.Vout := by
  intro v hvS hvV
  have hvI_g : v ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded su.gR) (hN.avoids_center su.gR))).verts :=
    inner_posTrace_verts su (Vout_mem_inner su hvV)
  let g1 : Fin s := ⟨su.gR.1 + 1, by
    have := bandStep_g_room hn hc_room; dsimp [LetterHandleSetup.gR]; wr_omega⟩
  have hg_le : su.gR ≤ g1 := Fin.le_def.mpr (by dsimp [g1]; wr_omega)
  have hg_ne : su.gR ≠ g1 := fun h => by
    have := congrArg Fin.val h; dsimp [g1] at this; wr_omega
  have hvI_g1 : v ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded g1) (hN.avoids_center g1))).verts :=
    (hN.fullTrace_inner_mono arcChoice hg_le).1 hvI_g
  have hpart_g1 := T.inner_outer_partition hR su.hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded g1) (hN.avoids_center g1)) (hN.separates g1)
  have hvO_g1 : v ∈ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded g1) (hN.avoids_center g1))).verts :=
    hpart_g1.2.2.2.2.2.2.1 v hvS
  have hvCg1 : v ∈ (C g1).verts :=
    T.trackNodes_fullTrace_subset hR (hN.grounded g1) (hN.avoids_center g1)
      (hpart_g1.2.2.1 ▸ ⟨hvI_g1, hvO_g1⟩)
  have hvO_g : v ∈ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded su.gR) (hN.avoids_center su.gR))).verts :=
    (hN.fullTrace_outer_anti arcChoice hg_le).1 hvO_g1
  have hpart_fg := T.inner_outer_partition hR su.hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded su.gR) (hN.avoids_center su.gR)) (hN.separates su.gR)
  have hvCg : v ∈ (C su.gR).verts :=
    T.trackNodes_fullTrace_subset hR (hN.grounded su.gR) (hN.avoids_center su.gR)
      (hpart_fg.2.2.1 ▸ ⟨hvI_g, hvO_g⟩)
  exact Set.disjoint_left.mp (hN.disjoint su.gR g1 hg_ne) hvCg hvCg1

/-! ## Enclosure of the outstanding graph -/

/-- The outstanding graph `(su.Vout, su.Eout)` lies in the inner subgraph of `C (g + 2)`. -/
theorem enclose_out :
    (∀ v ∈ su.Vout, v ∈ (T.ringInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 2, by
        have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
    (∀ e ∈ su.Eout, e ∈ (T.ringInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 2, by
        have := bandStep_g_room hn hc_room; wr_omega⟩).edges) := by
  let g2 : Fin s := ⟨c + Wall.lemma106L p + 1 + 2, by
    have := bandStep_g_room hn hc_room; wr_omega⟩
  have hg_le : su.gR ≤ g2 := Fin.le_def.mpr (by dsimp [LetterHandleSetup.gR, g2]; wr_omega)
  have hmono := hN.fullTrace_inner_mono arcChoice hg_le
  constructor
  · intro v hv
    exact hmono.1 (inner_posTrace_verts su (Vout_mem_inner su hv))
  · intro e he
    obtain ⟨hlt, -, -, hnotA, -⟩ := he
    have hnotO : e ∉ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := fun hO => by
      obtain ⟨c, hc, hec⟩ := (letterAnnulus_cells su.ext.rc su.msA).2.2.2.2 e hO
      exact hnotA c hc hec
    have heU : e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges ∪
        (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
      rw [(part_g su).2.2.2.2.2.1]; exact hlt
    exact hmono.2 (inner_posTrace_edges su (heU.resolve_right hnotO))

/-! ## Middle paths miss `su.Vout` -/

/-- The middle paths `3n + 4, …, 4n + 3` of both families miss `su.Vout`. -/
theorem mid_rails_not_Vout :
    ∀ (φ : Fin 2) (t : Fin n),
      ∀ v ∈ (P_paths φ (su.ext.sel φ ⟨3 * n + 4 + t.1, by wr_omega⟩)).verts,
        v ∉ su.Vout := by
  intro φ t v hv hvV
  let k : Fin (8 * n) := ⟨3 * n + 4 + t.1, by wr_omega⟩
  have hk_in : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3 := by dsimp [k]; have := t.2; wr_omega
  have hsrc : su.InA v ∨ su.InR 0 v ∨ su.InR 1 v := by
    rcases su.prep.hmid_verts_or φ t v hv with hO | hR'
    · exact Or.inl ((Ma_hasVert_iff su v).mpr hO)
    · obtain rfl | rfl : φ = 0 ∨ φ = 1 := by fin_cases φ <;> simp
      · exact Or.inr (Or.inl ((MR_hasVert_iff su 0 v).mpr hR'))
      · exact Or.inr (Or.inr ((MR_hasVert_iff su 1 v).mpr hR'))
  have hvPort : v ∈ su.openPorts := by
    rcases hvV.2.2 with ⟨hnotA, hnot0, hnot1⟩ | hport
    · rcases hsrc with hA | h0 | h1
      · exact absurd hA hnotA
      · exact absurd h0 hnot0
      · exact absurd h1 hnot1
    · exact hport
  by_cases hvΩ : v ∈ su.ext.rc.Ω_g
  · have hnotXY := openPort_not_inXY su hvPort hvΩ φ
    have hfull := (su.prep.hfull_verts φ k v).mpr hv
    unfold Path.append at hfull
    simp only [List.mem_append] at hfull
    rcases hfull with (hX | hR_tail) | hY_tail
    · exact hnotXY.1 (su.mem_inX hk_in.1 hk_in.2 hX hvΩ)
    · have hR' : v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).verts :=
        List.mem_of_mem_tail hR_tail
      by_cases hx : v = su.cX φ k
      · exact hnotXY.1 (hx ▸ su.cX_inX φ hk_in)
      · by_cases hy : v = su.cY φ k
        · exact hnotXY.2 (hy ▸ su.cY_inY φ hk_in)
        · exact (su.rail_inner hR' hx hy).2 hvΩ
    · have hY : v ∈ ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts := by
        simpa [Path.reverse, LetterHandleSetup.radY] using List.mem_of_mem_tail hY_tail
      exact hnotXY.2 (su.mem_inY hk_in.1 hk_in.2 hY hvΩ)
  · obtain ⟨φ₀, hside₀⟩ := openPort_side_of_not_Ω su hvPort hvΩ
    rcases hside₀ with hR' | hL'
    · exact su.full_disj (Or.inr (fun he => by
        have := congrArg Fin.val he; dsimp only [k] at this; wr_omega)) hv ((su.side_full φ₀).1 hR')
    · exact su.full_disj (Or.inr (fun he => by
        have := congrArg Fin.val he; dsimp only [k] at this; wr_omega)) hv ((su.side_full φ₀).2 hL')

end

end Graph

end HandleInput

end MinorDecomp
