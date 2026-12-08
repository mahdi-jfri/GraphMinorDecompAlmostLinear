module

public import MinorDecomp.Surface.Stage
import MinorDecomp.Maps.Surfaces
import MinorDecomp.Wram.FastArithHook

/-!
# The first stage of Lemma 10.1

Step 1 of the pseudocode of Lemma 10.1 (`lem:r5g-local`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026): "Open the wall disk. Keep its deletion and ordinary exterior." Lemma 13.1 (`Lemma131Out`)
gives a sphere rendition of `G - Z` in which the working disk is one cell. Its society, with the
cylinder of Lemma 13.1 cut to its first `s_0` cycles and radial paths, is the current disk of stage
`0` (`Lemma131Out.stage`). The invariant holds with no letters: the closed inside of `C_{s_0 - 1}`
misses `O_{s_0}` ("Initially the legs are empty").
-/

namespace MinorDecomp

public section

private theorem getD_idxOf {l : List ℕ} {x : ℕ} (h : x ∈ l) : l.getD (l.idxOf x) 0 = x := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr h), List.getElem_idxOf]

private theorem eulerChar_nil : SurfaceWord.eulerChar [] = 2 := by
  simp [SurfaceWord.eulerChar, SurfaceWord.eulerGenus, SurfaceWord.numHandles,
    SurfaceWord.numCrosscaps]

private theorem blockCount_nil : SurfaceWord.blockCount [] = 0 := by
  simp [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps]

namespace Lemma131Out

variable {p : ℕ} {G : Graph} {σ hW : ℕ} {hσ : 0 < σ} {W : Wall G hW hW} {Z : Finset ℕ}
  {R_sph : SurfaceRendition} {Γ : List (Fin R_sph.map.F)} {f_e f_ext : Fin R_sph.map.F}
  {S_w : Society} {R_w : Rendition} {hR_w : R_w.IsRendition S_w} {hCyl_w : R_w.IsCylindrical}
  {T_w : TracedMap S_w R_w} {vs : List ℕ} {es : List (Fin G.m)} {C_w : Fin σ → Cycle}
  {hN_w : T_w.IsNest hR_w C_w} {P_w : Fin σ → Path} {rows : Fin (3 * σ + 4) → Fin hW}
  {i₀ : Fin R_sph.cells.length}

/-- The terminals of the working disk are vertices of `vs`. -/
theorem ports_mem (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es C_w
    hN_w P_w rows i₀) : ∀ x ∈ Γ.filterMap R_sph.map.lab, x ∈ vs := by
  obtain ⟨-, -, hRoff, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hports, hverts,
    -, -⟩ := h
  have hcell := hRoff.2.2.1 _ (List.getElem_mem i₀.2)
  exact fun x hx => (hverts x).mp (hcell.2.1 x (hports ▸ hx))

/-- The ends of the edges of `es` are vertices of `vs`. -/
theorem edge_mem (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es C_w
    hN_w P_w rows i₀) : ∀ e ∈ es, (G.edge e).1 ∈ vs ∧ (G.edge e).2 ∈ vs := by
  obtain ⟨-, -, hRoff, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hverts,
    hcedges, -⟩ := h
  intro e he
  obtain ⟨h, h1, h2⟩ :=
    hRoff.2.2.2.2.1 _ (List.getElem_mem i₀.2) e.1 ((hcedges e.1).mpr ⟨e, he, rfl⟩)
  exact ⟨(hverts _).mp h1, (hverts _).mp h2⟩

/-- The society of the working disk has one edge per edge of `es`. -/
theorem m_eq (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es C_w
    hN_w P_w rows i₀) : S_w.graph.m = es.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hedges, -⟩ := h
  unfold Graph.m; rw [hedges]; exact List.length_map _

/-- The society of the working disk has one vertex per vertex of `vs`. -/
theorem n_eq (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es C_w
    hN_w P_w rows i₀) : S_w.graph.n = vs.length := h.2.2.2.2.2.2.2.2.2.2.1

/-- The society of the working disk is valid. -/
theorem valid (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es C_w
    hN_w P_w rows i₀) : S_w.IsValid := by
  have hΩvs := h.ports_mem
  have hedge_vs := h.edge_mem
  obtain ⟨-, -, hRoff, -, -, -, -, -, -, -, hn, -, hedges, hsites, -, -, -, -, -, -, -, -,
    hports, -, -, -⟩ := h
  have hcell := hRoff.2.2.1 _ (List.getElem_mem i₀.2)
  refine ⟨fun e he => ?_, ?_, fun v hv => ?_⟩
  · rw [hedges] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rw [hn]
    exact ⟨List.idxOf_lt_length_iff.mpr (hedge_vs e' he').1,
      List.idxOf_lt_length_iff.mpr (hedge_vs e' he').2⟩
  · rw [hsites]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hports ▸ hcell.1)
    rw [← getD_idxOf (hΩvs x hx), ← getD_idxOf (hΩvs y hy), hxy]
  · rw [hsites] at hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    rw [hn]
    exact List.idxOf_lt_length_iff.mpr (hΩvs x hx)

/-- The radial paths of Lemma 13.1 are radial paths of its nest, for every choice of sides. -/
theorem rays (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es C_w
    hN_w P_w rows i₀) (arcChoice : Fin R_w.cells.length → Bool) :
    T_w.IsRays hR_w arcChoice hN_w hσ P_w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hPdisj, hPorth, -, -, hPorder, -⟩ := h
  have hfirst : ∀ i, (P_w i).first ∈ S_w.sites := fun i => (hPorth (fun _ => false) i).1.2.1
  have hcyc : CyclicSublist (List.ofFn fun i => (P_w i).first) S_w.sites := by
    refine CyclicSublist.of_sublist ?_
    have hsub := ofFn_getElem_sublist (xs := S_w.sites)
      (fun i => S_w.sites.idxOf (P_w i).first)
      (fun i => List.idxOf_lt_length_iff.mpr (hfirst i)) (fun i j hij => hPorder i j hij)
    convert hsub using 2
    funext i
    exact (List.getElem_idxOf _).symm
  exact ⟨fun i => hPorth _ i, hPdisj, hcyc⟩

/-- The working disk of Lemma 13.1 as a cylinder, with every cell on the first side. -/
@[expose] noncomputable def disk (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs
    es C_w hN_w P_w rows i₀) : WorkDisk σ :=
  { S := S_w, R := R_w, T := T_w, hR := hR_w, hCyl := hCyl_w, arcChoice := fun _ => false,
    C := C_w, hN := hN_w, P := P_w, hσ := hσ, hP := h.rays _, hS := h.valid }

/-- The society of the working disk is the society of the cell `i₀`: vertex `u` stands for
`vs[u]` and edge `i` for `es[i]`. -/
@[expose] noncomputable def emb (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es
    C_w hN_w P_w rows i₀) :
    SocietyEmbed S_w G {v | v ∈ R_sph.cells[i₀].verts} {e | e ∈ R_sph.cells[i₀].edges}
      R_sph.cells[i₀].ports where
  vEmb u := vs.getD u 0
  eEmb i := (es.map Fin.val).getD i 0
  hv_inj a ha b hb hab := by
    have hn := h.n_eq
    have hvs_nd : vs.Nodup := h.2.2.2.2.2.2.2.2.1
    have ha' : a < vs.length := hn ▸ ha
    have hb' : b < vs.length := hn ▸ hb
    simp only [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at hab
    exact (hvs_nd.getElem_inj_iff).mp hab
  hv_img v := by
    have hn := h.n_eq
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hverts, -⟩ := h
    simp only [Set.mem_ofPred_eq, hverts, hn]
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hv
      exact ⟨u, hu, List.getD_eq_getElem _ _ hu⟩
    · rintro ⟨u, hu, rfl⟩
      rw [List.getD_eq_getElem _ _ hu]
      exact List.getElem_mem hu
  hv_lt u hu := by
    have hn := h.n_eq
    have hvs : ∀ v ∈ vs, v ∈ Finset.range G.n \ Z := h.2.2.2.2.2.2.2.2.2.1
    have hu' : u < vs.length := hn ▸ hu
    rw [List.getD_eq_getElem _ _ hu']
    have := hvs _ (List.getElem_mem hu')
    simp only [Finset.mem_sdiff, Finset.mem_range] at this
    exact this.1
  he_inj a ha b hb hab := by
    have hm := h.m_eq
    have hes_nd : es.Nodup := h.2.2.2.2.2.2.2.2.2.2.2.1
    have ha' : a < (es.map Fin.val).length := by simpa [hm] using ha
    have hb' : b < (es.map Fin.val).length := by simpa [hm] using hb
    simp only [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at hab
    exact ((hes_nd.map Fin.val_injective).getElem_inj_iff).mp hab
  he_img j := by
    have hm := h.m_eq
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcedges, -⟩ := h
    simp only [Set.mem_ofPred_eq, hcedges, hm]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨es[i], List.getElem_mem hi, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
  he_lt i hi := by
    have hm := h.m_eq
    have hi' : i < es.length := hm ▸ hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi')]
    simp
  he_ends i hi := by
    have hm := h.m_eq
    have hedge_vs := h.edge_mem
    have hedges : S_w.graph.edges = es.map (fun e => (vs.idxOf (G.edge e).1,
        vs.idxOf (G.edge e).2)) := h.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hi' : i < es.length := hm ▸ hi
    have hgd : (es.map Fin.val).getD i 0 = es[i].1 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi')]; simp
    have hedge : S_w.graph.edge ⟨i, hi⟩ =
        (vs.idxOf (G.edge es[i]).1, vs.idxOf (G.edge es[i]).2) := by
      simp only [Graph.edge, hedges, List.getElem_map]
    have hG_eq : G.edge ⟨(es.map Fin.val).getD i 0, by rw [hgd]; exact es[i].2⟩ =
        G.edge es[i] := by
      congr 1
      exact Fin.ext hgd
    rw [hG_eq, hedge]
    obtain ⟨h1, h2⟩ := hedge_vs _ (List.getElem_mem hi')
    simp only [getD_idxOf h1, getD_idxOf h2]
  hsites := by
    have hΩvs := h.ports_mem
    have hsites : S_w.sites = (Γ.filterMap R_sph.map.lab).map vs.idxOf :=
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hports, -⟩ := h
    rw [hsites, List.map_map, hports]
    conv_rhs => rw [← List.map_id (Γ.filterMap R_sph.map.lab)]
    exact List.map_congr_left fun x hx => getD_idxOf (hΩvs x hx)

/-- The working disk of Lemma 13.1 has at least four terminals when `σ ≥ 4`. -/
theorem four_le (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es C_w
    hN_w P_w rows i₀) (h4 : 4 ≤ σ) : 4 ≤ R_sph.cells[i₀].ports.length := by
  have hlen := (h.rays (fun _ => false)).le_sites_length
  have hsites : S_w.sites = (Γ.filterMap R_sph.map.lab).map vs.idxOf :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hports, -⟩ := h
  rw [hsites, List.length_map] at hlen
  rw [hports]; wr_omega

/-- **Stage `0`, from given outputs of Lemma 13.1** (Lemma 10.1, step 1). The current
disk is the working disk, the cell `i₀` of the sphere rendition, with the cylinder of Lemma 13.1
cut to its first `s₀` cycles and radial paths. The deletions are the apices `Z` of Lemma 13.1, and
the cells other than `i₀` are kept. -/
@[expose] noncomputable def stage (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es
    C_w hN_w P_w rows i₀) (M : ℕ) (h4 : 4 ≤ σ) {s₀ : ℕ} (hs₀ : s₀ < σ) (hs₀pos : 0 < s₀) :
    Stage G h.disk ⟨s₀, hs₀⟩ M ((R_sph.cells.eraseIdx i₀).map Cell.data) 0 s₀ (p.choose 2) where
  w := []
  hw := rfl
  A := Z
  hA v hv := Finset.mem_range.mpr (h.1 v hv)
  hAcard := h.2.1
  R := R_sph
  hRen := h.2.2.1
  i₀ := i₀
  h4 := h.four_le h4
  hord i hi := by
    obtain ⟨-, -, -, -, -, -, hext, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hothers⟩ := h
    obtain ⟨hc, hside⟩ := hothers i hi
    exact hext _ (List.getElem_mem i.2) hc hside
  hχ := by rw [h.2.2.2.1, eulerChar_nil]
  hor := ⟨fun _ => rfl, fun _ => Map.isOrientable_of_eulerChar_eq_two h.2.2.1.1.1 h.2.2.2.1⟩
  hkeep := List.Subset.refl _
  S := S_w
  hS := h.valid
  emb := h.emb
  Rc := R_w
  T := T_w
  hRc := hR_w
  hCyl := hCyl_w
  arcChoice := fun _ => false
  hs := hs₀pos
  C := fun i => C_w ⟨i.1, Nat.lt_of_lt_of_le i.2 hs₀.le⟩
  hN := hN_w.restrict s₀ hs₀.le
  P := fun i => P_w ⟨i.1, Nat.lt_of_lt_of_le i.2 hs₀.le⟩
  hP := h.disk.hP.restrict s₀ hs₀pos hs₀.le s₀ hs₀.le
  inv := by
    have hbc : SurfaceWord.blockCount [] * M = 0 := by rw [blockCount_nil, Nat.zero_mul]
    refine ⟨fun a => absurd a.2 (by wr_omega), Fin.castLE hs₀.le, fun a => absurd a.2 (by wr_omega),
      fun a b hab => (show a.1 < b.1 from hab), fun a => absurd a.2 (by wr_omega), ?_⟩
    intro pairs F hF
    refine ⟨F, ?_⟩
    have h1 := IsRayLinkage.reindex (P := h.disk.P) (f := Fin.castLE hs₀.le)
      (Fin.castLE_injective _) (fun i => h.disk.hP.first_mem_sites i) hF
    exact h1.mono (TracedMap.ringOuter_anti h.disk.arcChoice h.disk.hN
      (i := ⟨s₀ - 1, by wr_omega⟩) (j := ⟨s₀, hs₀⟩) (Fin.mk_le_mk.mpr (by wr_omega)))

end Lemma131Out

end

end MinorDecomp
