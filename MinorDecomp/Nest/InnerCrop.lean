module

public import MinorDecomp.Nest.BandSurface
public import MinorDecomp.Nest.CycleSplit
public import MinorDecomp.Nest.DiskSplitHyp
public import MinorDecomp.Nest.Lemma106Hyp
import MinorDecomp.Maps.Surfaces
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Restricting a traced cylinder at a nest cycle (`InnerCrop`)

This file provides reusable graph, society, and map-restricting machinery for **Lemma 10.7**
(`lem:band-step`) and **Lemma 10.8** (`lem:disk-split`) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

1. **`Subgraph.toSocietyEmbed` and relabeling:** given any valid subgraph `H` of `G` and a
   duplicate-free boundary list `Ω ⊆ H.verts`, builds a valid society `S_c` with injective
   embedding `emb : SocietyEmbed S_c G H.verts H.edges Ω`, inverse maps `(vInv, eInv)`,
   path/cycle pullback & pushforward, and `Rendition.relabel_pullback_isRendition`.
2. **`NodeMap.splitSide_faceLabs_bdry` and `appearsAround_of_ports_le_three`:** exact `faceLabs`
   of the cut boundary face in `CycleSplit.lean`, and `AppearsAround` on any face containing `≤ 3`
   distinct terminal labels.
3. **`RingCropData`:** the output of cutting a traced cylindrical rendition `(S, R, T, hN)` along
   the positively oriented full trace `Γ_g` of cycle `C_g` (`0 < g`) using `CycleSplit.lean`
   (`NodeMap.splitSide`):
   * the **outer annulus map `M_out_g`** (`eulerChar = 2`, orientable, outer face carrying
     `S.sites`, simple hole face `f_out_g` carrying `Ω_g`, preserving every outer non-vortex cell
     verbatim);
   * the **inner society `(S_g, emb_g, R_g, T_g, arcChoice_g)`** on `I(C_g)` with boundary `Ω_g`,
     its `g`-cycle nest `C_sub` (`C_0, …, C_{g-1}` pulled back via `emb_g`), and exact
     correspondence of inner/outer subgraphs at every cycle `j < g`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. `Subgraph.toSocietyEmbed` and relabeling across `SocietyEmbed` -/

/-- Pull back a valid subgraph `H` of `G` with duplicate-free boundary `Ω ⊆ H.verts` to a
standalone valid `Society` `S_c` together with a `SocietyEmbed S_c G H.verts H.edges Ω` and
inverse maps `(vInv, eInv)`. -/
noncomputable def Subgraph.toSocietyEmbed (G : Graph) (H : Subgraph)
    (hH : H.IsSubgraphOf G) (Ω : List ℕ) (hΩ_nd : Ω.Nodup)
    (hΩ_sub : ∀ v ∈ Ω, v ∈ H.verts) :
    (S_c : Society) × (emb : SocietyEmbed S_c G H.verts H.edges Ω) ×
    { p : (ℕ → ℕ) × (ℕ → ℕ) //
      S_c.IsValid ∧
      (∀ u < S_c.graph.n, p.1 (emb.vEmb u) = u) ∧
      (∀ v ∈ H.verts, emb.vEmb (p.1 v) = v ∧ p.1 v < S_c.graph.n) ∧
      (∀ i < S_c.graph.m, p.2 (emb.eEmb i) = i) ∧
      (∀ e ∈ H.edges, emb.eEmb (p.2 e) = e ∧ p.2 e < S_c.graph.m) } := by
  classical
  let vs : List ℕ := ((Finset.range G.n).filter (· ∈ H.verts)).sort (· ≤ ·)
  let es : List ℕ := ((Finset.range G.m).filter (· ∈ H.edges)).sort (· ≤ ·)
  have hvs_nd : vs.Nodup := Finset.sort_nodup _ _
  have hes_nd : es.Nodup := Finset.sort_nodup _ _
  have hvs_mem : ∀ v, v ∈ vs ↔ v ∈ H.verts := fun v => by
    simp only [vs, Finset.mem_sort, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun hv => ⟨hH.1 v hv, hv⟩⟩
  have hes_mem : ∀ e, e ∈ es ↔ e ∈ H.edges := fun e => by
    simp only [es, Finset.mem_sort, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun he => ⟨(hH.2 e he).1, he⟩⟩
  let vEmb : ℕ → ℕ := fun u => vs.getD u 0
  let eEmb : ℕ → ℕ := fun i => es.getD i 0
  let vInv : ℕ → ℕ := fun v => vs.idxOf v
  let eInv : ℕ → ℕ := fun e => es.idxOf e
  have hvInv_lt : ∀ v ∈ H.verts, vInv v < vs.length := fun v hv =>
    List.idxOf_lt_length_iff.mpr ((hvs_mem v).mpr hv)
  have heInv_lt : ∀ e ∈ H.edges, eInv e < es.length := fun e he =>
    List.idxOf_lt_length_iff.mpr ((hes_mem e).mpr he)
  have hv_right : ∀ v ∈ H.verts, vEmb (vInv v) = v := fun v hv => by
    dsimp only [vEmb, vInv]
    rw [List.getD_eq_getElem _ _ (hvInv_lt v hv), List.getElem_idxOf]
  have he_right : ∀ e ∈ H.edges, eEmb (eInv e) = e := fun e he => by
    dsimp only [eEmb, eInv]
    rw [List.getD_eq_getElem _ _ (heInv_lt e he), List.getElem_idxOf]
  have hv_left : ∀ u < vs.length, vInv (vEmb u) = u := fun u hu => by
    dsimp only [vEmb, vInv]
    rw [List.getD_eq_getElem _ _ hu]
    exact List.Nodup.idxOf_getElem hvs_nd u hu
  have he_left : ∀ i < es.length, eInv (eEmb i) = i := fun i hi => by
    dsimp only [eEmb, eInv]
    rw [List.getD_eq_getElem _ _ hi]
    exact List.Nodup.idxOf_getElem hes_nd i hi
  let edges_c : List (ℕ × ℕ) := es.map fun e =>
    if h : e < G.m then (vInv (G.edge ⟨e, h⟩).1, vInv (G.edge ⟨e, h⟩).2) else (0, 0)
  have hedges_len : edges_c.length = es.length := List.length_map _
  let G_c : Graph := { n := vs.length, edges := edges_c }
  have hGc_m : G_c.m = es.length := hedges_len
  let sites_c : List ℕ := Ω.map vInv
  let S_c : Society := { graph := G_c, sites := sites_c }
  have hSc_m : S_c.graph.m = es.length := hedges_len
  have hS_valid : S_c.IsValid := by
    refine ⟨?_, ?_, ?_⟩
    · intro pe hpe
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hpe
      have hhe : e ∈ H.edges := (hes_mem e).mp he
      have hlt := (hH.2 e hhe).1
      have h1 := (hH.2 e hhe).2.1
      have h2 := (hH.2 e hhe).2.2
      simp only [dite_eq_left hlt]
      exact ⟨hvInv_lt _ h1, hvInv_lt _ h2⟩
    · exact hΩ_nd.map_on fun a ha b hb hab => by
        rw [← hv_right a (hΩ_sub a ha), ← hv_right b (hΩ_sub b hb), hab]
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact hvInv_lt v (hΩ_sub v hv)
  let emb : SocietyEmbed S_c G H.verts H.edges Ω :=
    { vEmb := vEmb
      eEmb := eEmb
      hv_inj := fun a ha b hb hab => by
        have h1 := congrArg vInv hab
        rwa [hv_left a ha, hv_left b hb] at h1
      hv_img := fun v => ⟨fun hv => ⟨vInv v, hvInv_lt v hv, hv_right v hv⟩,
        fun ⟨u, hu, heq⟩ => by
          rw [← heq]; dsimp only [vEmb]
          rw [List.getD_eq_getElem _ _ hu]
          exact (hvs_mem _).mp (List.getElem_mem hu)⟩
      hv_lt := fun u hu => by
        dsimp only [vEmb]; rw [List.getD_eq_getElem _ _ hu]
        exact hH.1 _ ((hvs_mem _).mp (List.getElem_mem hu))
      he_inj := fun a ha b hb hab => by
        have h1 := congrArg eInv hab
        rwa [he_left a (hSc_m ▸ ha), he_left b (hSc_m ▸ hb)] at h1
      he_img := fun e => ⟨fun he => ⟨eInv e, hSc_m.symm ▸ heInv_lt e he, he_right e he⟩,
        fun ⟨i, hi, heq⟩ => by
          rw [← heq]; dsimp only [eEmb]
          rw [List.getD_eq_getElem _ _ (hSc_m ▸ hi)]
          exact (hes_mem _).mp (List.getElem_mem (hSc_m ▸ hi))⟩
      he_lt := fun i hi => by
        dsimp only [eEmb]; rw [List.getD_eq_getElem _ _ (hSc_m ▸ hi)]
        exact (hH.2 _ ((hes_mem _).mp (List.getElem_mem (hSc_m ▸ hi)))).1
      he_ends := fun i hi => by
        have hi' : i < es.length := hSc_m ▸ hi
        have hhe : es[i]'hi' ∈ H.edges := (hes_mem _).mp (List.getElem_mem hi')
        have hlt := (hH.2 _ hhe).1
        have h1 := (hH.2 _ hhe).2.1
        have h2 := (hH.2 _ hhe).2.2
        have hget : S_c.graph.edge ⟨i, hi⟩ =
            (vInv (G.edge ⟨es[i]'hi', hlt⟩).1, vInv (G.edge ⟨es[i]'hi', hlt⟩).2) := by
          have h1 : S_c.graph.edge ⟨i, hi⟩ = (es.map fun e =>
              if h : e < G.m then (vInv (G.edge ⟨e, h⟩).1, vInv (G.edge ⟨e, h⟩).2) else (0, 0))[i]'(by simp [hi']) := rfl
          rw [h1, List.getElem_map, dite_eq_left hlt]
        have he_eq : eEmb i = es[i]'hi' := List.getD_eq_getElem _ _ hi'
        rw [hget]
        dsimp only
        rw [hv_right _ h1, hv_right _ h2]
        have hfin' : (⟨eEmb i, by
            dsimp only [eEmb]; rw [List.getD_eq_getElem _ _ hi']
            exact (hH.2 _ ((hes_mem _).mp (List.getElem_mem hi'))).1⟩ : Fin G.m) = ⟨es[i]'hi', hlt⟩ :=
          Fin.ext he_eq
        rw [hfin']
      hsites := by
        dsimp only [S_c, sites_c]
        rw [List.map_map]
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.getElem_map, Function.comp_apply]
          exact hv_right _ (hΩ_sub _ (List.getElem_mem hk2)) }
  exact ⟨S_c, emb, ⟨(vInv, eInv), hS_valid, hv_left,
    fun v hv => ⟨hv_right v hv, hvInv_lt v hv⟩,
    fun i hi => he_left i (hSc_m ▸ hi),
    fun e he => ⟨he_right e he, hSc_m.symm ▸ heInv_lt e he⟩⟩⟩

/-- Push a path in `S_c.graph` forward through `emb` to a path in `G` supported on `(V, E)`. -/
def SocietyEmbed.pushPath {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) (P : Path) : Path where
  verts := P.verts.map emb.vEmb
  edges := P.edges.map emb.eEmb

/-- Pull a path in `(V, E)` back through inverse maps `(vInv, eInv)` to `S_c.graph`. -/
def pullPath (vInv eInv : ℕ → ℕ) (P : Path) : Path where
  verts := P.verts.map vInv
  edges := P.edges.map eInv

/-- Pull a cycle in `(V, E)` back through inverse maps `(vInv, eInv)` to `S_c.graph`. -/
def pullCycle (vInv eInv : ℕ → ℕ) (C : Cycle) : Cycle where
  verts := C.verts.map vInv
  edges := C.edges.map eInv

end

public section

theorem SocietyEmbed.pushPath_isPathIn {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) {P : Path}
    (hP : P.IsPathIn S_c.graph {v | v < S_c.graph.n} {e | e < S_c.graph.m}) :
    (emb.pushPath P).IsPathIn G V E := by
  refine ⟨by simp [pushPath, hP.1],
    hP.2.1.map_on fun a ha b hb hab => emb.hv_inj (hP.2.2.2.1 a ha) (hP.2.2.2.1 b hb) hab,
    by simp [pushPath, hP.2.2.1],
    fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact (emb.hv_img _).mpr ⟨u, hP.2.2.2.1 u hu, rfl⟩,
    fun i => by
      have hi : i.1 < P.edges.length := by simpa [pushPath] using i.2
      obtain ⟨h_lt, _, hJ⟩ := hP.2.2.2.2 ⟨i.1, hi⟩
      have hget_e : (emb.pushPath P).edges[i] = emb.eEmb (P.edges[i.1]'hi) :=
        List.getElem_map _
      refine ⟨hget_e ▸ emb.he_lt _ h_lt, hget_e ▸ (emb.he_img _).mpr ⟨_, h_lt, rfl⟩, ?_⟩
      have hfin : (⟨(emb.pushPath P).edges[i], hget_e ▸ emb.he_lt _ h_lt⟩ : Fin G.m) =
          ⟨emb.eEmb (P.edges[i.1]'hi), emb.he_lt _ h_lt⟩ := Fin.ext hget_e
      rw [hfin, emb.he_ends (P.edges[i.1]'hi) h_lt]
      have hi0 : i.1 < P.verts.length := by have := hP.2.2.1; omega
      have hi1 : i.1 + 1 < P.verts.length := by have := hP.2.2.1; omega
      dsimp only [pushPath]
      rw [List.getD_eq_getElem _ _ (by simp [hi0]), List.getD_eq_getElem _ _ (by simp [hi1]),
        List.getElem_map, List.getElem_map]
      rw [List.getD_eq_getElem _ _ hi0, List.getD_eq_getElem _ _ hi1] at hJ
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg emb.vEmb h1, congrArg emb.vEmb h2⟩
      · exact Or.inr ⟨congrArg emb.vEmb h1, congrArg emb.vEmb h2⟩⟩

theorem pullPath_isPathIn {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) (hS_c : S_c.IsValid) {vInv eInv : ℕ → ℕ}
    (hv_right : ∀ v ∈ V, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n)
    (he_right : ∀ e ∈ E, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m)
    {P : Path} (hP : P.IsPathIn G V E) :
    (pullPath vInv eInv P).IsPathIn S_c.graph {v | v < S_c.graph.n} {e | e < S_c.graph.m} := by
  refine ⟨by simp [pullPath, hP.1],
    hP.2.1.map_on fun a ha b hb hab => by
      rw [← (hv_right a (hP.2.2.2.1 a ha)).1, ← (hv_right b (hP.2.2.2.1 b hb)).1, hab],
    by simp [pullPath, hP.2.2.1],
    fun u hu => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact (hv_right v (hP.2.2.2.1 v hv)).2,
    fun i => by
      have hi : i.1 < P.edges.length := by simpa [pullPath] using i.2
      obtain ⟨h_lt, h_in, hJ⟩ := hP.2.2.2.2 ⟨i.1, hi⟩
      have h_ei := he_right _ h_in
      have hget_e : (pullPath vInv eInv P).edges[i] = eInv (P.edges[i.1]'hi) :=
        List.getElem_map _
      refine ⟨hget_e ▸ h_ei.2, hget_e ▸ h_ei.2, ?_⟩
      have hfin_sc : (⟨(pullPath vInv eInv P).edges[i], hget_e ▸ h_ei.2⟩ : Fin S_c.graph.m) =
          ⟨eInv (P.edges[i.1]'hi), h_ei.2⟩ := Fin.ext hget_e
      rw [hfin_sc]
      have hfeq : (⟨emb.eEmb (eInv (P.edges[i.1]'hi)), emb.he_lt _ h_ei.2⟩ : Fin G.m) =
          ⟨P.edges[i.1]'hi, h_lt⟩ := Fin.ext h_ei.1
      have hends := emb.he_ends (eInv (P.edges[i.1]'hi)) h_ei.2
      rw [hfeq] at hends
      have hsc_e : (S_c.graph.edge ⟨eInv (P.edges[i.1]'hi), h_ei.2⟩).1 < S_c.graph.n ∧
          (S_c.graph.edge ⟨eInv (P.edges[i.1]'hi), h_ei.2⟩).2 < S_c.graph.n := by
        have hmem : S_c.graph.edge ⟨eInv (P.edges[i.1]'hi), h_ei.2⟩ ∈ S_c.graph.edges := by
          unfold Graph.edge; exact List.getElem_mem h_ei.2
        exact hS_c.1 _ hmem
      have hi0 : i.1 < P.verts.length := by have := hP.2.2.1; omega
      have hi1 : i.1 + 1 < P.verts.length := by have := hP.2.2.1; omega
      dsimp only [pullPath]
      rw [List.getD_eq_getElem _ _ (by simp [hi0]), List.getD_eq_getElem _ _ (by simp [hi1]),
        List.getElem_map, List.getElem_map]
      rw [List.getD_eq_getElem _ _ hi0, List.getD_eq_getElem _ _ hi1] at hJ
      have h0V := hP.2.2.2.1 _ (List.getElem_mem hi0)
      have h1V := hP.2.2.2.1 _ (List.getElem_mem hi1)
      have hback : ∀ u₁ < S_c.graph.n, ∀ v ∈ V, emb.vEmb u₁ = v → u₁ = vInv v :=
        fun u₁ hu₁ v hv heq => emb.hv_inj hu₁ (hv_right v hv).2 (heq.trans (hv_right v hv).1.symm)
      have hJ' : Joins (emb.vEmb (S_c.graph.edge ⟨eInv (P.edges[i.1]'hi), h_ei.2⟩).1,
          emb.vEmb (S_c.graph.edge ⟨eInv (P.edges[i.1]'hi), h_ei.2⟩).2)
          (P.verts[i.1]'hi0) (P.verts[i.1 + 1]'hi1) := hends ▸ hJ
      rcases hJ' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hback _ hsc_e.1 _ h0V h1, hback _ hsc_e.2 _ h1V h2⟩
      · exact Or.inr ⟨hback _ hsc_e.1 _ h1V h1, hback _ hsc_e.2 _ h0V h2⟩⟩

theorem pullCycle_isCycleIn {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) (hS_c : S_c.IsValid) {vInv eInv : ℕ → ℕ}
    (hv_right : ∀ v ∈ V, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n)
    (he_right : ∀ e ∈ E, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m)
    {C : Cycle} (hC : C.IsCycleIn G)
    (hCV : ∀ v ∈ C.verts, v ∈ V) (hCE : ∀ e ∈ C.edges, e ∈ E) :
    (pullCycle vInv eInv C).IsCycleIn S_c.graph := by
  refine ⟨by simp [pullCycle, hC.1], by simp [pullCycle, hC.2.1],
    hC.2.2.1.map_on fun a ha b hb hab => by rw [← (hv_right a (hCV a ha)).1, ← (hv_right b (hCV b hb)).1, hab],
    hC.2.2.2.1.map_on fun a ha b hb hab => by rw [← (he_right a (hCE a ha)).1, ← (he_right b (hCE b hb)).1, hab],
    fun u hu => by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; exact (hv_right v (hCV v hv)).2,
    fun i => by
      have hi : i.1 < C.edges.length := by simpa [pullCycle] using i.2
      obtain ⟨h_lt, hJ⟩ := hC.2.2.2.2.2 ⟨i.1, hi⟩
      have h_ei := he_right _ (hCE _ (List.getElem_mem hi))
      have hget_e : (pullCycle vInv eInv C).edges[i] = eInv (C.edges[i.1]'hi) :=
        List.getElem_map _
      refine ⟨hget_e ▸ h_ei.2, ?_⟩
      have hfin_sc : (⟨(pullCycle vInv eInv C).edges[i], hget_e ▸ h_ei.2⟩ : Fin S_c.graph.m) =
          ⟨eInv (C.edges[i.1]'hi), h_ei.2⟩ := Fin.ext hget_e
      rw [hfin_sc]
      have hfeq : (⟨emb.eEmb (eInv (C.edges[i.1]'hi)), emb.he_lt _ h_ei.2⟩ : Fin G.m) =
          ⟨C.edges[i.1]'hi, h_lt⟩ := Fin.ext h_ei.1
      have hends := emb.he_ends (eInv (C.edges[i.1]'hi)) h_ei.2
      rw [hfeq] at hends
      have hsc_e : (S_c.graph.edge ⟨eInv (C.edges[i.1]'hi), h_ei.2⟩).1 < S_c.graph.n ∧
          (S_c.graph.edge ⟨eInv (C.edges[i.1]'hi), h_ei.2⟩).2 < S_c.graph.n := by
        have hmem : S_c.graph.edge ⟨eInv (C.edges[i.1]'hi), h_ei.2⟩ ∈ S_c.graph.edges := by
          unfold Graph.edge; exact List.getElem_mem h_ei.2
        exact hS_c.1 _ hmem
      have hi0 : i.1 < C.verts.length := by rw [← hC.2.1]; exact hi
      have hi1 : (i.1 + 1) % C.verts.length < C.verts.length := Nat.mod_lt _ hC.1
      have hlen_m : (pullCycle vInv eInv C).verts.length = C.verts.length := by simp [pullCycle]
      have hget0 : (pullCycle vInv eInv C).verts.getD i.1 0 = vInv (C.verts[i.1]'hi0) := by
        dsimp only [pullCycle]
        rw [List.getD_eq_getElem _ _ (by simp [hi0]), List.getElem_map]
      have hget1 : (pullCycle vInv eInv C).verts.getD ((i.1 + 1) % (pullCycle vInv eInv C).verts.length) 0 =
          vInv (C.verts[(i.1 + 1) % C.verts.length]'hi1) := by
        rw [hlen_m]; dsimp only [pullCycle]
        rw [List.getD_eq_getElem _ _ (by simp [hi1]), List.getElem_map]
      rw [hget0, hget1]
      rw [List.getD_eq_getElem _ _ hi0, List.getD_eq_getElem _ _ hi1] at hJ
      have h0V := hCV _ (List.getElem_mem hi0)
      have h1V := hCV _ (List.getElem_mem hi1)
      have hback : ∀ u₁ < S_c.graph.n, ∀ v ∈ V, emb.vEmb u₁ = v → u₁ = vInv v :=
        fun u₁ hu₁ v hv heq => emb.hv_inj hu₁ (hv_right v hv).2 (heq.trans (hv_right v hv).1.symm)
      have hJ' : Joins (emb.vEmb (S_c.graph.edge ⟨eInv (C.edges[i.1]'hi), h_ei.2⟩).1,
          emb.vEmb (S_c.graph.edge ⟨eInv (C.edges[i.1]'hi), h_ei.2⟩).2)
          (C.verts[i.1]'hi0) (C.verts[(i.1 + 1) % C.verts.length]'hi1) := hends ▸ hJ
      rcases hJ' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hback _ hsc_e.1 _ h0V h1, hback _ hsc_e.2 _ h1V h2⟩
      · exact Or.inr ⟨hback _ hsc_e.1 _ h1V h1, hback _ hsc_e.2 _ h0V h2⟩⟩

theorem pullPath_first (vInv eInv : ℕ → ℕ) {P : Path} (hne : P.verts ≠ []) :
    (pullPath vInv eInv P).first = vInv P.first := by
  cases h : P.verts with
  | nil => exact (hne h).elim
  | cons x xs => simp [pullPath, Path.first, h]

theorem pullPath_last (vInv eInv : ℕ → ℕ) {P : Path} (hne : P.verts ≠ []) :
    (pullPath vInv eInv P).last = vInv P.last := by
  have hpos : 0 < P.verts.length := List.length_pos_iff.mpr hne
  simp only [pullPath, Path.last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    List.length_map, List.getElem?_eq_getElem (show P.verts.length - 1 < (P.verts.map vInv).length by simp; omega),
    List.getElem?_eq_getElem (show P.verts.length - 1 < P.verts.length by omega),
    List.getElem_map, Option.getD_some]

/-- Pulling back a rendition `R` on `(V, E, Ω)` via inverse maps `(vInv, eInv)` of `emb` gives a
valid rendition of `S_c`. -/
theorem Rendition.relabel_pullback_isRendition {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) (hS_c : S_c.IsValid) {vInv eInv : ℕ → ℕ}
    (hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u)
    (hv_right : ∀ v ∈ V, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n)
    (he_right : ∀ e ∈ E, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m)
    {R : Rendition} (hR : R.IsRenditionOn G V E Ω) :
    (R.relabel vInv eInv).IsRendition S_c := by
  let R' := R.relabel vInv eInv
  have hsites_eq : Ω.map vInv = S_c.sites := by
    rw [← emb.hsites, List.map_map]
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, Function.comp_apply]
      exact hv_left _ (hS_c.2.2 _ (List.getElem_mem hk2))
  have hv_inj_V : Set.InjOn vInv V := fun a ha b hb hab => by
    rw [← (hv_right a ha).1, ← (hv_right b hb).1, hab]
  have hR'_val : R'.map.IsValid := by
    refine ⟨hR.1.1, fun z => ⟨?_, ?_⟩, fun a b u ha hb => ?_⟩
    · simp only [R', Rendition.relabel]; exact congrArg (Option.map vInv) (hR.1.2.1 z).1
    · simp only [R', Rendition.relabel]; exact congrArg (Option.map vInv) (hR.1.2.1 z).2
    · simp only [R', Rendition.relabel, Option.map_eq_some_iff] at ha hb
      obtain ⟨va, hva, rfl⟩ := ha
      obtain ⟨vb, hvb, heq⟩ := hb
      have hveq : vb = va := hv_inj_V (hR.2.2.1 vb ⟨b, hvb⟩) (hR.2.2.1 va ⟨a, hva⟩) heq
      exact hR.1.2.2 a b va hva (hveq ▸ hvb)
  have hnode_iff : ∀ u, R'.map.IsNode u ↔ ∃ v, R.map.IsNode v ∧ vInv v = u := fun u => by
    constructor
    · rintro ⟨z, hz⟩
      simp only [R', Rendition.relabel, Option.map_eq_some_iff] at hz
      obtain ⟨v, hv, rfl⟩ := hz; exact ⟨v, ⟨z, hv⟩, rfl⟩
    · rintro ⟨v, ⟨z, hv⟩, rfl⟩; exact ⟨z, by simp [R', Rendition.relabel, hv]⟩
  have happ_map : ∀ {f : Fin R.map.F} {ω : List ℕ},
      R.map.AppearsAround f ω → R'.map.AppearsAround f (ω.map vInv) := by
    intro f ω ⟨r, hsf, pos, hsm, hlt, hlab⟩
    refine ⟨r, hsf, fun i => pos ⟨i.1, by simpa using i.2⟩,
      fun i j hij => hsm hij, fun i => hlt ⟨i.1, by simpa using i.2⟩, fun i => ?_⟩
    simp only [R', Rendition.relabel, Fin.getElem_fin, List.getElem_map,
      hlab ⟨i.1, by simpa using i.2⟩, Option.map_some]
  refine ⟨hR'_val, hR.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := (hnode_iff u).mp hu
    exact (hv_right v (hR.2.2.1 v hv)).2
  · obtain ⟨ho, happ⟩ := hR.2.2.2.1
    exact ⟨ho, hsites_eq ▸ happ_map happ⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have h := hR.2.2.2.2.1 c hc
    refine ⟨h.1.map_on fun a ha b hb hab => hv_inj_V (h.2.2.1 a (h.2.1 a ha)) (h.2.2.1 b (h.2.1 b hb)) hab,
      fun u hu => by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; exact List.mem_map_of_mem (h.2.1 v hv),
      fun u hu => by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; exact (hv_right v (h.2.2.1 v hv)).2,
      let ⟨hf, happ⟩ := h.2.2.2; ⟨hf, happ_map happ⟩⟩
  · intro c' hc' hcf ho
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact hR.2.2.2.2.2.1 c hc hcf ho
  · intro i j hij hi hj
    have hi' : i.1 < R.cells.length := by simpa [R', Rendition.relabel] using i.2
    have hj' : j.1 < R.cells.length := by simpa [R', Rendition.relabel] using j.2
    have hne : (⟨i.1, hi'⟩ : Fin R.cells.length) ≠ ⟨j.1, hj'⟩ :=
      fun h => hij (Fin.ext (congrArg (Fin.val (n := R.cells.length)) h))
    have hfi : R'.cells[i].face = (R.cells[i.1]'hi').face := by
      have h : R'.cells[i.1]'i.2 =
          { ports := (R.cells[i.1]'hi').ports.map vInv, verts := (R.cells[i.1]'hi').verts.map vInv,
            edges := (R.cells[i.1]'hi').edges.map eInv, face := (R.cells[i.1]'hi').face } :=
        List.getElem_map _
      change (R'.cells[i.1]'i.2).face = _; rw [h]
    have hfj : R'.cells[j].face = (R.cells[j.1]'hj').face := by
      have h : R'.cells[j.1]'j.2 =
          { ports := (R.cells[j.1]'hj').ports.map vInv, verts := (R.cells[j.1]'hj').verts.map vInv,
            edges := (R.cells[j.1]'hj').edges.map eInv, face := (R.cells[j.1]'hj').face } :=
        List.getElem_map _
      change (R'.cells[j.1]'j.2).face = _; rw [h]
    have h1 : (⟨R'.cells[i].face, hi⟩ : Fin R.map.F) = ⟨(R.cells[i.1]'hi').face, hfi ▸ hi⟩ := Fin.ext hfi
    have h2 : (⟨R'.cells[j].face, hj⟩ : Fin R.map.F) = ⟨(R.cells[j.1]'hj').face, hfj ▸ hj⟩ := Fin.ext hfj
    change ¬ R.map.SameFace ⟨R'.cells[i].face, hi⟩ ⟨R'.cells[j].face, hj⟩
    rw [h1, h2]
    exact hR.2.2.2.2.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne (hfi ▸ hi) (hfj ▸ hj)
  · intro c' hc' j' hj'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj'
    obtain ⟨hlt, heE, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 c hc e he
    have h_ei := he_right e heE
    have hsc_e : (S_c.graph.edge ⟨eInv e, h_ei.2⟩).1 < S_c.graph.n ∧
        (S_c.graph.edge ⟨eInv e, h_ei.2⟩).2 < S_c.graph.n := by
      have hmem : S_c.graph.edge ⟨eInv e, h_ei.2⟩ ∈ S_c.graph.edges := by
        unfold Graph.edge; exact List.getElem_mem h_ei.2
      exact hS_c.1 _ hmem
    refine ⟨h_ei.2, ?_, ?_⟩
    · have hends := emb.he_ends (eInv e) h_ei.2
      have hfeq : (⟨emb.eEmb (eInv e), emb.he_lt _ h_ei.2⟩ : Fin G.m) = ⟨e, hlt⟩ := Fin.ext h_ei.1
      rw [hfeq] at hends
      have h1V := (hR.2.2.2.2.1 c hc).2.2.1 _ h1
      have hu1 : (S_c.graph.edge ⟨eInv e, h_ei.2⟩).1 = vInv (G.edge ⟨e, hlt⟩).1 :=
        emb.hv_inj hsc_e.1 (hv_right _ h1V).2
          ((congrArg Prod.fst hends.symm).trans (hv_right _ h1V).1.symm)
      rw [hu1]; exact List.mem_map_of_mem h1
    · have hends := emb.he_ends (eInv e) h_ei.2
      have hfeq : (⟨emb.eEmb (eInv e), emb.he_lt _ h_ei.2⟩ : Fin G.m) = ⟨e, hlt⟩ := Fin.ext h_ei.1
      rw [hfeq] at hends
      have h2V := (hR.2.2.2.2.1 c hc).2.2.1 _ h2
      have hu2 : (S_c.graph.edge ⟨eInv e, h_ei.2⟩).2 = vInv (G.edge ⟨e, hlt⟩).2 :=
        emb.hv_inj hsc_e.2 (hv_right _ h2V).2
          ((congrArg Prod.snd hends.symm).trans (hv_right _ h2V).1.symm)
      rw [hu2]; exact List.mem_map_of_mem h2
  · intro i hi
    have heE : emb.eEmb i ∈ E := (emb.he_img _).mpr ⟨i, hi, rfl⟩
    obtain ⟨idx, hmem, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 _ heE
    have hidx' : idx.1 < R'.cells.length := by simp [R', Rendition.relabel]
    have he_inv : eInv (emb.eEmb i) = i :=
      emb.he_inj (he_right _ heE).2 hi (he_right _ heE).1
    refine ⟨⟨idx.1, hidx'⟩, ?_, ?_⟩
    · simp only [Rendition.relabel, Fin.getElem_fin, List.getElem_map, List.mem_map]
      exact ⟨emb.eEmb i, hmem, he_inv⟩
    · intro idx' hmem'
      have hidx'_lt : idx'.1 < R.cells.length := by simpa [R', Rendition.relabel] using idx'.2
      have hmem'' : i ∈ (R.cells[idx'.1]'hidx'_lt).edges.map eInv := by
        have hget : R'.cells[idx'].edges = (R.cells[idx'.1]'hidx'_lt).edges.map eInv := by
          dsimp only [R', Rendition.relabel]; exact congrArg Cell.edges (List.getElem_map _)
        rw [hget] at hmem'; exact hmem'
      obtain ⟨e', he', heq'⟩ := List.mem_map.mp hmem''
      have he'E : e' ∈ E := (hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem hidx'_lt) e' he').2.1
      have he'_eq : e' = emb.eEmb i := by rw [← (he_right e' he'E).1, heq']
      exact Fin.ext (congrArg (Fin.val (n := R.cells.length)) (huniq ⟨idx'.1, hidx'_lt⟩ (he'_eq ▸ he')))
  · intro u hu
    have hvV : emb.vEmb u ∈ V := (emb.hv_img _).mpr ⟨u, hu, rfl⟩
    rcases hR.2.2.2.2.2.2.2.2.2.1 _ hvV with hn | ⟨c, hc, hvc⟩
    · exact Or.inl ((hnode_iff u).mpr ⟨emb.vEmb u, hn, hv_left u hu⟩)
    · right
      refine ⟨{ ports := c.ports.map vInv, verts := c.verts.map vInv, edges := c.edges.map eInv, face := c.face },
        List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨emb.vEmb u, hvc, hv_left u hu⟩
  · intro c' hc' u hu hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hu
    obtain ⟨v2, hv2, heq⟩ := (hnode_iff _).mp hn
    have hv_eq : v1 = v2 := hv_inj_V ((hR.2.2.2.2.1 c hc).2.2.1 v1 hv1) (hR.2.2.1 v2 hv2) heq.symm
    exact List.mem_map_of_mem (hR.2.2.2.2.2.2.2.2.2.2.1 c hc v1 hv1 (hv_eq ▸ hv2))
  · intro i j hij u hui huj
    have hi' : i.1 < R.cells.length := by simpa [R', Rendition.relabel] using i.2
    have hj' : j.1 < R.cells.length := by simpa [R', Rendition.relabel] using j.2
    have hne : (⟨i.1, hi'⟩ : Fin R.cells.length) ≠ ⟨j.1, hj'⟩ :=
      fun h => hij (Fin.ext (congrArg (Fin.val (n := R.cells.length)) h))
    have hgi : R'.cells[i].verts = (R.cells[i.1]'hi').verts.map vInv := by
      dsimp only [R', Rendition.relabel]; exact congrArg Cell.verts (List.getElem_map _)
    have hgj : R'.cells[j].verts = (R.cells[j.1]'hj').verts.map vInv := by
      dsimp only [R', Rendition.relabel]; exact congrArg Cell.verts (List.getElem_map _)
    obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp (hgi ▸ hui)
    obtain ⟨v2, hv2, heq⟩ := List.mem_map.mp (hgj ▸ huj)
    have hveq : v2 = v1 := hv_inj_V ((hR.2.2.2.2.1 _ (List.getElem_mem hj')).2.2.1 v2 hv2)
      ((hR.2.2.2.2.1 _ (List.getElem_mem hi')).2.2.1 v1 hv1) heq
    exact (hnode_iff _).mpr ⟨v1, hR.2.2.2.2.2.2.2.2.2.2.2 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne v1 hv1 (hveq ▸ hv2), rfl⟩

/-! ## 2. `splitSide` boundary `faceLabs` and `AppearsAround` for `≤ 3` terminals -/

/-- Exact `faceLabs` of the cut boundary face in `NodeMap.splitSide`. -/
theorem NodeMap.splitSide_faceLabs_bdry {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (side : Fin M.F)
    (ω : List ℕ) (hmap : C.map M.lab = ω.map some) :
    (M.splitSide hM hχ C hC side).faceLabs (M.toMap.splitBdryFlag hM.1 hχ C hC side) = ω.map some := by
  have hlen : ω.length = C.length := by
    have := congrArg List.length hmap; simp only [List.length_map] at this; exact this.symm
  have hfl : (M.toMap.splitSide hM.1 hχ C hC side).faceLength (M.toMap.splitBdryFlag hM.1 hχ C hC side) =
      C.length := Map.splitSide_bdryFace_length hM.1 hχ hC
  apply List.ext_getElem
  · simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn]
    exact hfl.trans hlen.symm
  · intro i h1 h2
    have hi : i < C.length := by
      simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn] at h1
      exact hfl ▸ h1
    simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
    change M.lab (M.toMap.splitOut hM.1 hχ C hC side
      ((M.toMap.splitSide hM.1 hχ C hC side).faceStep^[i]
        (M.toMap.splitBdryFlag hM.1 hχ C hC side))) = some (ω[i]'(by simpa using h2))
    rw [Map.splitSide_bdryFace_iterate]
    have hmod : (⟨i % C.length, Nat.mod_lt _ hC.1⟩ : Fin C.length) = ⟨i, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [hmod]
    have hsv : M.toMap.SameVertex (C[i]'hi) (M.toMap.t2 (normCycleFlag M.toMap C side ⟨i, hi⟩)) := by
      classical
      unfold normCycleFlag
      split_ifs
      · exact M.toMap.sameVertex_t2 _
      · rw [hM.1.t2_t2]; exact M.toMap.sameVertex_refl _
    rw [← hM.lab_eq_of_sameVertex hsv]
    have hget := congrArg (fun l => l[i]?) hmap
    rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem?_eq_getElem (by simp [hlen, hi])] at hget
    simpa [List.getElem_map] using hget

/-- Helper: stepping backward around a face via `t0` visits the exact same labels in reverse order. -/
private lemma faceStep_t0_reverse {M : NodeMap} (hM : M.IsValid) (r : Fin M.F) :
    ∀ k : ℕ, M.faceStep^[k] (M.t0 (M.faceStep^[k] r)) = M.t0 r := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' M.faceStep k r, Function.iterate_succ_apply M.faceStep k]
    have h1 : M.faceStep (M.t0 (M.faceStep (M.faceStep^[k] r))) = M.t0 (M.faceStep^[k] r) := by
      unfold Map.faceStep
      rw [hM.1.t0_t0, hM.1.t1_t1]
    rw [h1, ih]

/-- Any duplicate-free list `ports` of length `≤ 3` whose elements all appear as labels on a face `f`
satisfies `M.AppearsAround f ports`. -/
theorem NodeMap.appearsAround_of_ports_le_three {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    {ports : List ℕ} (hle : ports.length ≤ 3) (hnd : ports.Nodup)
    (hmem : ∀ p ∈ ports, ∃ z : Fin M.F, M.SameFace f z ∧ M.lab z = some p) :
    M.AppearsAround f ports := by
  have hpos_of_mem : ∀ (r : Fin M.F) (p : ℕ), M.SameFace f r →
      (∃ z : Fin M.F, M.SameFace f z ∧ M.lab z = some p) →
      ∃ k < M.faceLength r, M.lab (M.faceStep^[k] r) = some p := by
    intro r p hfr ⟨z, hfz, hlz⟩
    have hrz : M.SameFace r z := hfr.symm.trans hfz
    have hLpos : 0 < M.faceLength r := hM.1.faceLength_pos r
    rcases hM.1.sameFace_iff_orbits.mp hrz with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k % M.faceLength r, Nat.mod_lt _ hLpos, ?_⟩
      rw [M.toMap.faceStep_iterate_mod_faceLength r k, hlz]
    · let m := k % M.faceLength r
      have hm_lt : m < M.faceLength r := Nat.mod_lt _ hLpos
      have hm_eq : M.faceStep^[k] (M.t0 r) = M.faceStep^[m] (M.t0 r) := by
        have hfl_t0 : M.faceLength (M.t0 r) = M.faceLength r :=
          hM.1.faceLength_eq_of_sameFace (M.toMap.sameFace_t0 r)
        dsimp only [m]
        rw [← hfl_t0]
        exact (M.toMap.faceStep_iterate_mod_faceLength (M.t0 r) k).symm
      refine ⟨(M.faceLength r + 1 - m) % M.faceLength r, Nat.mod_lt _ hLpos, ?_⟩
      have hback : M.faceStep^[m] (M.t0 r) = M.t0 (M.faceStep^[M.faceLength r - m] r) := by
        have h1 : M.faceStep^[m] (M.t0 (M.faceStep^[m] (M.faceStep^[M.faceLength r - m] r))) =
            M.t0 (M.faceStep^[M.faceLength r - m] r) :=
          faceStep_t0_reverse hM (M.faceStep^[M.faceLength r - m] r) m
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hm_lt),
          M.toMap.faceStep_iterate_faceLength r] at h1
        exact h1
      rw [← hlz, hm_eq, hback]
      rw [← (hM.2.1 (M.t0 (M.faceStep^[M.faceLength r - m] r))).1]
      have hstep : M.t1 (M.t0 (M.faceStep^[M.faceLength r - m] r)) =
          M.faceStep^[M.faceLength r + 1 - m] r := by
        have h1 : M.faceStep^[M.faceLength r - m + 1] r = M.faceStep (M.faceStep^[M.faceLength r - m] r) :=
          Function.iterate_succ_apply' M.faceStep (M.faceLength r - m) r
        have h2 : M.faceLength r - m + 1 = M.faceLength r + 1 - m := by omega
        rw [h2] at h1
        exact h1.symm
      rw [hstep, M.toMap.faceStep_iterate_mod_faceLength r]
  rcases ports with _ | ⟨u, rest⟩
  · exact ⟨f, M.toMap.sameFace_refl f, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · obtain ⟨zu, hfu, hlu⟩ := hmem u (List.mem_cons_self ..)
    rcases rest with _ | ⟨v, rest'⟩
    · refine ⟨zu, hfu, fun _ => 0, fun i j hij => by
          have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2
          have hlt : i.1 < j.1 := hij; omega,
        fun _ => hM.1.faceLength_pos zu, fun i => by
          have hi : i.1 = 0 := by have : i.1 < 1 := i.2; omega
          simp [hlu]⟩
    · have huv : u ≠ v := by
        have h1 := (List.nodup_cons.mp hnd).1
        exact fun h => h1 (by simp [h])
      obtain ⟨kv, hkv_lt, hkv_lab⟩ := hpos_of_mem zu v hfu (hmem v (by simp))
      have hkv_pos : 0 < kv := by
        by_contra h0; push Not at h0
        have hk0 : kv = 0 := by omega
        subst hk0; simp only [Function.iterate_zero, id_eq] at hkv_lab
        exact huv (Option.some.inj (hlu.symm.trans hkv_lab))
      rcases rest' with _ | ⟨w, rest''⟩
      · refine ⟨zu, hfu, fun i => if i.1 = 0 then 0 else kv,
          fun i j hij => by
            have hi := i.2; have hj := j.2; simp at hi hj
            have hlt : i.1 < j.1 := hij
            have hi0 : i.1 = 0 := by omega
            have hj1 : j.1 = 1 := by omega
            simp [hi0, hj1, hkv_pos],
          fun i => by
            dsimp only; split_ifs
            · exact hM.1.faceLength_pos zu
            · exact hkv_lt,
          fun i => by
            have hi := i.2; simp at hi
            by_cases h0 : i.1 = 0
            · simp [h0, hlu]
            · have h1 : i.1 = 1 := by omega
              simp [h1, hkv_lab]⟩
      · rcases rest'' with _ | ⟨_, _⟩
        · have hnd' := hnd
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
          have huw : u ≠ w := hnd'.1.2
          have hvw : v ≠ w := hnd'.2.1
          obtain ⟨kw, hkw_lt, hkw_lab⟩ := hpos_of_mem zu w hfu (hmem w (by simp))
          have hkw_pos : 0 < kw := by
            by_contra h0; push Not at h0
            have hk0 : kw = 0 := by omega
            subst hk0; simp only [Function.iterate_zero, id_eq] at hkw_lab
            exact huw (Option.some.inj (hlu.symm.trans hkw_lab))
          have hkv_ne_kw : kv ≠ kw := fun h => hvw (Option.some.inj (hkv_lab.symm.trans (h ▸ hkw_lab)))
          by_cases hord : kv < kw
          · refine ⟨zu, hfu, fun i => if i.1 = 0 then 0 else if i.1 = 1 then kv else kw,
              fun i j hij => by
                have hi := i.2; have hj := j.2; simp at hi hj
                have hlt : i.1 < j.1 := hij
                rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with hi0 | hi1
                · rcases (show j.1 = 1 ∨ j.1 = 2 by omega) with h | h <;> simp [hi0, h, hkv_pos, hkw_pos]
                · have hj2 : j.1 = 2 := by omega
                  simp [hi1, hj2, hord],
              fun i => by
                dsimp only; split_ifs
                · exact hM.1.faceLength_pos zu
                · exact hkv_lt
                · exact hkw_lt,
              fun i => by
                have hi := i.2; simp at hi
                rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 by omega) with h0 | h1 | h2
                · simp [h0, hlu]
                · simp [h1, hkv_lab]
                · simp [h2, hkw_lab]⟩
          · let L := M.faceLength zu
            have hL_pos : 0 < L := hM.1.faceLength_pos zu
            let r := M.t0 (M.faceStep^[L - 1] zu)
            have hfr : M.SameFace f r :=
              hfu.trans ((M.toMap.sameFace_faceStep_iterate zu (L - 1)).trans (M.toMap.sameFace_t0 _))
            have hfl_r : M.faceLength r = L :=
              hM.1.faceLength_eq_of_sameFace (hfu.symm.trans hfr)
            have hlab_rev : ∀ p, 0 < p → p < L →
                M.lab (M.faceStep^[L - p] r) = M.lab (M.faceStep^[p] zu) := by
              intro p hp0 hpL
              have hstep : M.faceStep^[L - p] r = M.t0 (M.faceStep^[p - 1] zu) := by
                have hsplit : L - 1 = (L - p) + (p - 1) := by omega
                dsimp only [r]
                rw [hsplit, Function.iterate_add_apply]
                exact faceStep_t0_reverse hM (M.faceStep^[p - 1] zu) (L - p)
              rw [hstep, ← (hM.2.1 (M.t0 (M.faceStep^[p - 1] zu))).1]
              have heq : M.t1 (M.t0 (M.faceStep^[p - 1] zu)) = M.faceStep^[p] zu := by
                have h1 : M.faceStep^[p - 1 + 1] zu = M.faceStep (M.faceStep^[p - 1] zu) :=
                  Function.iterate_succ_apply' M.faceStep (p - 1) zu
                rw [Nat.sub_add_cancel hp0] at h1
                exact h1.symm
              rw [heq]
            have hlab_r0 : M.lab r = some u := by
              dsimp only [r]
              rw [← (hM.2.1 (M.t0 (M.faceStep^[L - 1] zu))).1]
              have heq : M.t1 (M.t0 (M.faceStep^[L - 1] zu)) = zu := by
                have h1 : M.faceStep^[L - 1 + 1] zu = M.faceStep (M.faceStep^[L - 1] zu) :=
                  Function.iterate_succ_apply' M.faceStep (L - 1) zu
                rw [Nat.sub_add_cancel hL_pos] at h1
                exact h1.symm.trans (M.toMap.faceStep_iterate_faceLength zu)
              rw [heq, hlu]
            have hkw_lt_kv : kw < kv := by omega
            refine ⟨r, hfr, fun i => if i.1 = 0 then 0 else if i.1 = 1 then L - kv else L - kw,
              fun i j hij => by
                have hi := i.2; have hj := j.2; simp at hi hj
                have hlt : i.1 < j.1 := hij
                rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with hi0 | hi1
                · rcases (show j.1 = 1 ∨ j.1 = 2 by omega) with h | h <;>
                    simp [hi0, h] <;> omega
                · have hj2 : j.1 = 2 := by omega
                  simp [hi1, hj2]; omega,
              fun i => by
                dsimp only; rw [hfl_r]; split_ifs <;> omega,
              fun i => by
                have hi := i.2; simp at hi
                rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 by omega) with h0 | h1 | h2
                · simp [h0, hlab_r0]
                · simp only [h1, one_ne_zero, ↓reduceIte, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
                  rw [hlab_rev kv hkv_pos hkv_lt, hkv_lab]
                · simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Fin.getElem_fin,
                    List.getElem_cons_succ, List.getElem_cons_zero]
                  rw [hlab_rev kw hkw_pos hkw_lt, hkw_lab]⟩
        · simp at hle; omega

/-! ## 3. Boundary 2-terminal cell refinement for `M_in_g` -/

private theorem addEdge_sameEdge_old_iff {M : Map} (x y u v : Fin M.F) :
    (M.addEdge x y).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  let M' := M.addEdge x y
  constructor
  · intro h
    let cls : Fin M'.F → Option (Quot M.eStep) := fun a =>
      if ha : a.1 < M.F then some (Quot.mk M.eStep ⟨a.1, ha⟩) else none
    have hinv : ∀ a b : Fin M'.F, M'.eStep a b → cls a = cls b := by
      intro a b hab
      rcases hab with rfl | rfl
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (M.oldFlag w) = cls (M.extT0 (M.oldFlag w))
          rw [Map.extT0_old]
          simp only [cls, Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t0 w)
        · change cls M.newFlag0 = cls (M.extT0 M.newFlag0); rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls M.newFlag1 = cls (M.extT0 M.newFlag1); rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls M.newFlag2 = cls (M.extT0 M.newFlag2); rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
        · change cls M.newFlag3 = cls (M.extT0 M.newFlag3); rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
          rw [Map.extT2_old]
          simp only [cls, Map.oldFlag, w.2, (M.t2 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t2 w)
        · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
        · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]
    have hgen : ∀ a b : Fin M'.F, Relation.EqvGen M'.eStep a b → cls a = cls b := by
      intro a b hab; induction hab with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel p q hpq => exact hinv p q hpq
    have heq := hgen _ _ (Map.sameEdge_iff_eqvGen.mp h)
    simp only [cls, Map.oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  · intro h
    have hgen : ∀ a b : Fin M.F, Relation.EqvGen M.eStep a b →
        Relation.EqvGen M'.eStep (M.oldFlag a) (M.oldFlag b) := by
      intro a b hab; induction hab with
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel p q hpq =>
        rcases hpq with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (M.extT0_old p).symm)
        · exact Relation.EqvGen.rel _ _ (Or.inr (M.extT2_old p).symm)
    exact Map.sameEdge_iff_eqvGen.mpr (hgen u v (Map.sameEdge_iff_eqvGen.mp h))

private theorem addEdge_not_sameEdge_new_old {M : Map} (x y : Fin M.F)
    {z : Fin (M.addEdge x y).F} (hz : M.F ≤ z.1) (u : Fin M.F) :
    ¬ (M.addEdge x y).SameEdge z (M.oldFlag u) := by
  let M' := M.addEdge x y
  intro h
  have hinv : ∀ a b : Fin M'.F, M'.eStep a b → decide (a.1 < M.F) = decide (b.1 < M.F) := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w]; simp [Map.oldFlag, w.2, (M.t0 w).2]
      · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [Map.newFlag0, Map.newFlag1]
      · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [Map.newFlag0, Map.newFlag1]
      · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [Map.newFlag2, Map.newFlag3]
      · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [Map.newFlag2, Map.newFlag3]
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w]; simp [Map.oldFlag, w.2, (M.t2 w).2]
      · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
      · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
      · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
      · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
  have hgen : ∀ a b : Fin M'.F, Relation.EqvGen M'.eStep a b →
      decide (a.1 < M.F) = decide (b.1 < M.F) := by
    intro a b hab; induction hab with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel p q hpq => exact hinv p q hpq
  have heq := hgen _ _ (Map.sameEdge_iff_eqvGen.mp h)
  have hz' : ¬ z.1 < M.F := by omega
  simp [hz', Map.oldFlag, u.2] at heq

private theorem addEdge_t1_x_local (M : Map) (x y : Fin M.F) :
    (M.addEdge x y).t1 (M.oldFlag x) = M.newFlag0 := by
  simp [Map.addEdge, Map.oldFlag, x.2]

private theorem addEdge_t1_t1x_local {M : Map} (hM : M.IsClosed) (x y : Fin M.F) :
    (M.addEdge x y).t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by
  simp [Map.addEdge, Map.oldFlag, (M.t1 x).2, hM.t1_ne x]

private theorem addEdge_t1_y_local {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).t1 (M.oldFlag y) = M.newFlag3 := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  rw [← Map.addEdge_t1_new3 M x y, hM'.t1_t1]

private theorem addEdge_t1_t1y_local {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).t1 (M.oldFlag (M.t1 y)) = M.newFlag1 := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  rw [← Map.addEdge_t1_new1 M x y, hM'.t1_t1]

private theorem addEdge_t1_other_local (M : Map) (x y z : Fin M.F)
    (h1 : z ≠ x) (h2 : z ≠ M.t1 x) (h3 : z ≠ y) (h4 : z ≠ M.t1 y) :
    (M.addEdge x y).t1 (M.oldFlag z) = M.oldFlag (M.t1 z) := by
  simp [Map.addEdge, Map.oldFlag, z.2, h1, h2, h3, h4]

private theorem addEdge_sameFace_untouched_mem {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u : Fin M.F} (hu : ¬ M.SameFace x u)
    {z : Fin (M.addEdge x y).F} (hz : (M.addEdge x y).SameFace (M.oldFlag u) z) :
    ∃ w : Fin M.F, z = M.oldFlag w ∧ M.SameFace u w := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  have hsfxy : M.SameFace x y := Map.IsClosed.sameFace_of_sameFaceOrbit hxy
  have hnot_c : ∀ w : Fin M.F, M.SameFace u w →
      w ≠ x ∧ w ≠ M.t1 x ∧ w ≠ y ∧ w ≠ M.t1 y := by
    intro w hwu
    refine ⟨fun h => hu (h ▸ hwu.symm),
      fun h => hu ((M.sameFace_t1 x).trans (h ▸ hwu.symm)),
      fun h => hu (hsfxy.trans (h ▸ hwu.symm)),
      fun h => hu ((hsfxy.trans (M.sameFace_t1 y)).trans (h ▸ hwu.symm))⟩
  let inU (a : Fin (M.addEdge x y).F) : Prop := ∃ w : Fin M.F, a = M.oldFlag w ∧ M.SameFace u w
  have hfwd : ∀ {a b}, (M.addEdge x y).fStep a b → inU a → inU b := by
    rintro a _ (rfl | rfl) ⟨w, rfl, hwu⟩
    · exact ⟨M.t0 w, M.extT0_old w, hwu.trans (M.sameFace_t0 w)⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hnot_c w hwu
      exact ⟨M.t1 w, addEdge_t1_other_local M x y w h1 h2 h3 h4, hwu.trans (M.sameFace_t1 w)⟩
  have hsym : ∀ {a b}, (M.addEdge x y).fStep a b → (M.addEdge x y).fStep b a := by
    rintro a _ (rfl | rfl)
    · exact Or.inl (hM'.t0_t0 a).symm
    · exact Or.inr (hM'.t1_t1 a).symm
  have hwalk := Map.sameFace_iff_eqvGen.mp hz
  have hiff : ∀ a b, Relation.EqvGen (M.addEdge x y).fStep a b → (inU a ↔ inU b) := by
    intro a b hw; induction hw with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel _ _ hxy => exact ⟨hfwd hxy, hfwd (hsym hxy)⟩
  exact (hiff _ _ hwalk).mp ⟨u, rfl, M.sameFace_refl u⟩

/-- Lift `SameFaceSide` from `M` to `M.addEdge x y` for any cycle `Γ` of `M` that does not share
an edge with the added chord. -/
private theorem addEdge_sameFaceSide_old_iff {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    {Γ : List (Fin M.F)}
    {a b : Fin M.F} :
    (M.addEdge x y).SameFaceSide (Γ.map M.oldFlag) (M.oldFlag a) (M.oldFlag b) ↔
      M.SameFaceSide Γ a b := by
  let M' := M.addEdge x y
  let Γ' := Γ.map M.oldFlag
  have hM' := Map.addEdge_isClosed hM hxy hne
  have hsfxy : M.SameFace x y := Map.IsClosed.sameFace_of_sameFaceOrbit hxy
  have hnot_on_new : ∀ z : Fin M'.F, M.F ≤ z.1 → ¬ M'.OnCycle Γ' z := by
    rintro z hz ⟨c', hc', hse⟩
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc'
    exact addEdge_not_sameEdge_new_old x y hz c hse.symm
  have hon_old : ∀ u : Fin M.F, M'.OnCycle Γ' (M.oldFlag u) ↔ M.OnCycle Γ u := fun u => by
    constructor
    · rintro ⟨c', hc', hse⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact ⟨c, hc, (addEdge_sameEdge_old_iff x y c u).mp hse⟩
    · rintro ⟨c, hc, hse⟩
      exact ⟨M.oldFlag c, List.mem_map_of_mem hc, (addEdge_sameEdge_old_iff x y c u).mpr hse⟩
  let proj : Fin M'.F → Fin M.F := fun z =>
    if hz : z.1 < M.F then ⟨z.1, hz⟩ else x
  have hproj_old : ∀ u : Fin M.F, proj (M.oldFlag u) = u := fun u => by
    simp [proj, Map.oldFlag, u.2]
  have hproj_step : ∀ p q : Fin M'.F, M'.faceStepOff (M'.OnCycle Γ') p q →
      M.SameFaceSide Γ (proj p) (proj q) := by
    intro p q hpq
    have hsf_proj : ∀ u : Fin M.F, M.SameFace x u → M.SameFaceSide Γ x u := fun u hxu =>
      (Map.sameFace_iff_eqvGen.mp hxu).mono fun _ _ h => Or.inl h
    rcases hpq with (rfl | rfl) | ⟨rfl, hnot⟩
    · rcases M.cases_add4 p with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w, hproj_old, hproj_old]
        exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]
        simp [proj, Map.newFlag0, Map.newFlag1]; exact Relation.EqvGen.refl _
      · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]
        simp [proj, Map.newFlag0, Map.newFlag1]; exact Relation.EqvGen.refl _
      · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]
        simp [proj, Map.newFlag2, Map.newFlag3]; exact Relation.EqvGen.refl _
      · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]
        simp [proj, Map.newFlag2, Map.newFlag3]; exact Relation.EqvGen.refl _
    · rcases M.cases_add4 p with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases hw : w = x ∨ w = M.t1 x ∨ w = y ∨ w = M.t1 y
        · have hwx : M.SameFace x w := by
            rcases hw with hw' | hw' | hw' | hw'
            · rw [hw']; exact M.sameFace_refl x
            · rw [hw']; exact M.sameFace_t1 x
            · rw [hw']; exact hsfxy
            · rw [hw']; exact hsfxy.trans (M.sameFace_t1 y)
          have hwt : M'.t1 (M.oldFlag w) = M.newFlag0 ∨ M'.t1 (M.oldFlag w) = M.newFlag2 ∨
              M'.t1 (M.oldFlag w) = M.newFlag3 ∨ M'.t1 (M.oldFlag w) = M.newFlag1 := by
            rcases hw with hw' | hw' | hw' | hw'
            · rw [hw']; exact Or.inl (addEdge_t1_x_local M x y)
            · rw [hw']; exact Or.inr (Or.inl (addEdge_t1_t1x_local hM x y))
            · rw [hw']; exact Or.inr (Or.inr (Or.inl (addEdge_t1_y_local hM hxy hne)))
            · rw [hw']; exact Or.inr (Or.inr (Or.inr (addEdge_t1_t1y_local hM hxy hne)))
          rw [hproj_old]
          rcases hwt with h | h | h | h <;> rw [h] <;>
            simp [proj, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] <;>
            exact (hsf_proj w hwx).symm
        · push Not at hw
          rw [show M'.t1 (M.oldFlag w) = M.oldFlag (M.t1 w) from
            addEdge_t1_other_local M x y w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2, hproj_old, hproj_old]
          exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · rw [show M'.t1 M.newFlag0 = M.oldFlag x from Map.addEdge_t1_new0 M x y, hproj_old]
        simp [proj, Map.newFlag0]; exact Relation.EqvGen.refl _
      · rw [show M'.t1 M.newFlag1 = M.oldFlag (M.t1 y) from Map.addEdge_t1_new1 M x y, hproj_old]
        simp [proj, Map.newFlag1]; exact hsf_proj (M.t1 y) (hsfxy.trans (M.sameFace_t1 y))
      · rw [show M'.t1 M.newFlag2 = M.oldFlag (M.t1 x) from Map.addEdge_t1_new2 M x y, hproj_old]
        simp [proj, Map.newFlag2]; exact hsf_proj (M.t1 x) (M.sameFace_t1 x)
      · rw [show M'.t1 M.newFlag3 = M.oldFlag y from Map.addEdge_t1_new3 M x y, hproj_old]
        simp [proj, Map.newFlag3]; exact hsf_proj y hsfxy
    · rcases M.cases_add4 p with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w, hproj_old, hproj_old]
        exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => hnot ((hon_old w).mpr h)⟩)
      · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]
        simp [proj, Map.newFlag0, Map.newFlag2]; exact Relation.EqvGen.refl _
      · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1]
        simp [proj, Map.newFlag1, Map.newFlag3]; exact Relation.EqvGen.refl _
      · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2]
        simp [proj, Map.newFlag0, Map.newFlag2]; exact Relation.EqvGen.refl _
      · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3]
        simp [proj, Map.newFlag1, Map.newFlag3]; exact Relation.EqvGen.refl _
  constructor
  · intro h
    have hgen : ∀ p q, M'.SameFaceSide Γ' p q → M.SameFaceSide Γ (proj p) (proj q) := by
      intro p q hpq; induction hpq with
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel r s hrs => exact hproj_step r s hrs
    have hwalk := hgen _ _ h
    rwa [hproj_old, hproj_old] at hwalk
  · intro h
    have h02 : M'.SameFaceSide Γ' M.newFlag0 M.newFlag2 :=
      (M.extT2_new0) ▸ Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on_new M.newFlag0 (by simp [Map.newFlag0])⟩)
    have h13 : M'.SameFaceSide Γ' M.newFlag1 M.newFlag3 :=
      (M.extT2_new1) ▸ Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on_new M.newFlag1 (by simp [Map.newFlag1])⟩)
    have ht1_lift : ∀ w : Fin M.F, M'.SameFaceSide Γ' (M.oldFlag w) (M.oldFlag (M.t1 w)) := by
      intro w
      by_cases h1 : w = x
      · rw [h1]
        have ha : M'.SameFaceSide Γ' (M.oldFlag x) M.newFlag0 :=
          (addEdge_t1_x_local M x y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
        have hb : M'.SameFaceSide Γ' M.newFlag2 (M.oldFlag (M.t1 x)) :=
          (Map.addEdge_t1_new2 M x y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ ha h02) hb
      · by_cases h2 : w = M.t1 x
        · rw [h2, hM.t1_t1]
          have ha : M'.SameFaceSide Γ' (M.oldFlag (M.t1 x)) M.newFlag2 :=
            (addEdge_t1_t1x_local hM x y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
          have hb : M'.SameFaceSide Γ' M.newFlag0 (M.oldFlag x) :=
            (Map.addEdge_t1_new0 M x y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ ha h02.symm) hb
        · by_cases h3 : w = y
          · rw [h3]
            have ha : M'.SameFaceSide Γ' (M.oldFlag y) M.newFlag3 :=
              (addEdge_t1_y_local hM hxy hne) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
            have hb : M'.SameFaceSide Γ' M.newFlag1 (M.oldFlag (M.t1 y)) :=
              (Map.addEdge_t1_new1 M x y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ ha h13.symm) hb
          · by_cases h4 : w = M.t1 y
            · rw [h4, hM.t1_t1]
              have ha : M'.SameFaceSide Γ' (M.oldFlag (M.t1 y)) M.newFlag1 :=
                (addEdge_t1_t1y_local hM hxy hne) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
              have hb : M'.SameFaceSide Γ' M.newFlag3 (M.oldFlag y) :=
                (Map.addEdge_t1_new3 M x y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ ha h13) hb
            · exact (addEdge_t1_other_local M x y w h1 h2 h3 h4) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
    have hgen : ∀ u v, M.SameFaceSide Γ u v → M'.SameFaceSide Γ' (M.oldFlag u) (M.oldFlag v) := by
      intro u v huv; induction huv with
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel r s hrs =>
        rcases hrs with (rfl | rfl) | ⟨rfl, hnot⟩
        · exact (M.extT0_old r) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        · exact ht1_lift r
        · exact (M.extT2_old r) ▸ Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => hnot ((hon_old r).mp h)⟩)
    exact hgen a b h

/-- Lift `SameFaceSide` across `M.splitSide` for a cycle `Γ'` completely inside `onChosenSide`. -/
theorem splitSide_sameFaceSide_inSide {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (side : Fin M.F)
    {Γ' : List (Fin M.F)}
    (hΓ'_in : ∀ c ∈ Γ', onChosenSide M C side c ∧ onChosenSide M C side (M.t2 c))
    {a b : Fin M.F} (ha : onChosenSide M C side a) (hb : onChosenSide M C side b) :
    let S := M.splitSide hM hχ C hC side
    let ΓS := Γ'.pmap (fun c hc => M.splitIn hM hχ C hC side c (Or.inl (hΓ'_in c hc).1)) (fun _ h => h)
    S.SameFaceSide ΓS (M.splitIn hM hχ C hC side a (Or.inl ha))
      (M.splitIn hM hχ C hC side b (Or.inl hb)) →
      M.SameFaceSide Γ' a b := by
  intro S ΓS h
  have hS := Map.splitSide_isClosed (side := side) hM hχ hC
  have hbdry_not_in : ∀ q : Fin S.F, S.SameFace (M.splitBdryFlag hM hχ C hC side) q →
      ¬ onChosenSide M C side (M.splitOut hM hχ C hC side q) :=
    fun q hq => (Map.splitSide_bdryFace_iff hM hχ hC q).mp hq
  have hΓ'_all_in : ∀ z : Fin M.F, M.OnCycle Γ' z → onChosenSide M C side z := by
    rintro z ⟨c, hc, hse⟩
    have ht0_side : ∀ u : Fin M.F, onChosenSide M C side u → onChosenSide M C side (M.t0 u) := fun u hu =>
      Relation.EqvGen.trans _ u _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) hu
    rcases (M.sameEdge_iff hM).mp hse with hz | hz | hz | hz
    · rw [hz]; exact (hΓ'_in c hc).1
    · rw [hz]; exact ht0_side c (hΓ'_in c hc).1
    · rw [hz]; exact (hΓ'_in c hc).2
    · rw [hz]; exact ht0_side (M.t2 c) (hΓ'_in c hc).2
  have hon_S : ∀ q : Fin S.F, S.OnCycle ΓS q ↔ M.OnCycle Γ' (M.splitOut hM hχ C hC side q) := by
    intro q
    have hse_iff : ∀ u v : Fin S.F, S.SameEdge u v ↔
        M.SameEdge (M.splitOut hM hχ C hC side u) (M.splitOut hM hχ C hC side v) := by
      intro u v
      rw [S.sameEdge_iff hS, M.sameEdge_iff hM]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Map.splitSide_t0_out hM hχ hC u))
        · exact Or.inr (Or.inr (Or.inl (Map.splitSide_t2_out hM hχ hC u)))
        · rw [Map.splitSide_t0_out, Map.splitSide_t2_out]; exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (h | h | h | h)
        · exact Or.inl (Map.splitOut_injective hM hχ hC h)
        · exact Or.inr (Or.inl (Map.splitOut_injective hM hχ hC (h.trans (Map.splitSide_t0_out hM hχ hC u).symm)))
        · exact Or.inr (Or.inr (Or.inl (Map.splitOut_injective hM hχ hC (h.trans (Map.splitSide_t2_out hM hχ hC u).symm))))
        · exact Or.inr (Or.inr (Or.inr (Map.splitOut_injective hM hχ hC
            (h.trans (by rw [Map.splitSide_t0_out, Map.splitSide_t2_out])))))
    constructor
    · rintro ⟨cS, hcS, hse⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp hcS
      refine ⟨c, hc, ?_⟩
      have := (hse_iff _ q).mp hse
      rwa [Map.splitOut_splitIn] at this
    · rintro ⟨c, hc, hse⟩
      refine ⟨M.splitIn hM hχ C hC side c (Or.inl (hΓ'_in c hc).1), List.mem_pmap.mpr ⟨c, hc, rfl⟩, ?_⟩
      exact (hse_iff _ q).mpr (by rwa [Map.splitOut_splitIn])
  -- All flags with `¬ onChosenSide M C side z` lie in a SINGLE `M.SameFaceSide Γ'`-class!
  have hnot_side_conn : ∀ z₁ z₂ : Fin M.F,
      ¬ onChosenSide M C side z₁ → ¬ onChosenSide M C side z₂ → M.SameFaceSide Γ' z₁ z₂ := by
    intro z₁ z₂ hz1 hz2
    obtain ⟨_, hsep, hcov⟩ := M.cycle_two_sides hM hχ hC
    let i0 : Fin C.length := ⟨0, hC.1⟩
    let opp := M.t2 (normCycleFlag M C side i0)
    have hto_opp : ∀ z : Fin M.F, ¬ onChosenSide M C side z → M.SameFaceSide C z opp := by
      intro z hz
      have hnc : onChosenSide M C side (normCycleFlag M C side i0) := by
        classical
        unfold normCycleFlag; split_ifs with h0
        · exact h0
        · rcases hcov C[i0] (List.getElem_mem i0.2) side with h1 | h2
          · exact absurd h1.symm h0
          · exact h2.symm
      have hcov_nc : ∀ w : Fin M.F, M.SameFaceSide C w (normCycleFlag M C side i0) ∨ M.SameFaceSide C w opp := by
        intro w
        have hcov0 := hcov C[i0] (List.getElem_mem i0.2)
        classical
        by_cases h0 : onChosenSide M C side C[i0]
        · have h1 : normCycleFlag M C side i0 = C[i0] := by unfold normCycleFlag; exact ite_eq_left h0
          dsimp only [opp]; rw [h1]; exact hcov0 w
        · have h1 : normCycleFlag M C side i0 = M.t2 C[i0] := by unfold normCycleFlag; exact ite_eq_right h0
          dsimp only [opp]; rw [h1, hM.t2_t2]; exact (hcov0 w).symm
      rcases hcov_nc z with h1 | h2
      · exact absurd (Relation.EqvGen.trans _ _ _ h1 hnc) hz
      · exact h2
    have hlift_off : ∀ u v : Fin M.F, M.SameFaceSide C u v → ¬ onChosenSide M C side u →
        M.SameFaceSide Γ' u v := by
      intro u v huv
      induction huv with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm x y hxy ih =>
        intro hy
        exact Relation.EqvGen.symm _ _ (ih (fun hx => hy (Relation.EqvGen.trans _ x _ hxy.symm hx)))
      | trans x y w hxy hyw ih1 ih2 =>
        intro hx
        have hy : ¬ onChosenSide M C side y := fun h => hx (Relation.EqvGen.trans _ y _ hxy h)
        exact Relation.EqvGen.trans _ y _ (ih1 hx) (ih2 hy)
      | rel x y hxy =>
        intro hx
        rcases hxy with hf | ⟨rfl, _⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl hf)
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hon => hx (hΓ'_all_in x hon)⟩)
    exact Relation.EqvGen.trans _ opp _ (hlift_off z₁ opp (hto_opp z₁ hz1) hz1)
      (hlift_off z₂ opp (hto_opp z₂ hz2) hz2).symm
  have hstep : ∀ p q : Fin S.F, S.faceStepOff (S.OnCycle ΓS) p q →
      M.SameFaceSide Γ' (M.splitOut hM hχ C hC side p) (M.splitOut hM hχ C hC side q) := by
    intro p q hpq
    rcases hpq with (rfl | rfl) | ⟨rfl, hnot⟩
    · rw [Map.splitSide_t0_out]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    · by_cases hp : onChosenSide M C side (M.splitOut hM hχ C hC side p)
      · rw [Map.splitSide_t1_inSide hM hχ hC p hp]
        exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · have hq : ¬ onChosenSide M C side (M.splitOut hM hχ C hC side (S.t1 p)) := by
          have hp_bdry := (Map.splitSide_bdryFace_iff hM hχ hC p).mpr hp
          exact (Map.splitSide_bdryFace_iff hM hχ hC (S.t1 p)).mp (hp_bdry.trans (S.sameFace_t1 p))
        exact hnot_side_conn _ _ hp hq
    · rw [Map.splitSide_t2_out]
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => hnot ((hon_S p).mpr h)⟩)
  have hgen : ∀ p q : Fin S.F, S.SameFaceSide ΓS p q →
      M.SameFaceSide Γ' (M.splitOut hM hχ C hC side p) (M.splitOut hM hχ C hC side q) := by
    intro p q hpq; induction hpq with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel r s hrs => exact hstep r s hrs
  have hwalk := hgen _ _ h
  rwa [Map.splitOut_splitIn, Map.splitOut_splitIn] at hwalk

/-- Converse direction of `splitSide_sameFaceSide_inSide`: if `a, b` are on `onChosenSide` and
connected in `M` off `Γ'`, they are connected in `M.splitSide` off `ΓS`! -/
theorem splitSide_sameFaceSide_inSide_of {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (side : Fin M.F)
    {Γ' : List (Fin M.F)}
    (hΓ'_in : ∀ c ∈ Γ', onChosenSide M C side c ∧ onChosenSide M C side (M.t2 c))
    {a b : Fin M.F} (ha : onChosenSide M C side a) (hb : onChosenSide M C side b)
    (h : M.SameFaceSide Γ' a b) :
    let S := M.splitSide hM hχ C hC side
    let ΓS := Γ'.pmap (fun c hc => M.splitIn hM hχ C hC side c (Or.inl (hΓ'_in c hc).1)) (fun _ h => h)
    S.SameFaceSide ΓS (M.splitIn hM hχ C hC side a (Or.inl ha))
      (M.splitIn hM hχ C hC side b (Or.inl hb)) := by
  classical
  intro S ΓS
  have hS := Map.splitSide_isClosed (side := side) hM hχ hC
  let bdry := M.splitBdryFlag hM hχ C hC side
  let toS : Fin M.F → Fin S.F := fun z =>
    if hz : onChosenSide M C side z then M.splitIn hM hχ C hC side z (Or.inl hz) else bdry
  have htoS_in : ∀ z (hz : onChosenSide M C side z),
      toS z = M.splitIn hM hχ C hC side z (Or.inl hz) := fun z hz => dite_eq_left hz
  have hon_S : ∀ q : Fin S.F, S.OnCycle ΓS q ↔ M.OnCycle Γ' (M.splitOut hM hχ C hC side q) := by
    intro q
    have hse_iff : ∀ u v : Fin S.F, S.SameEdge u v ↔
        M.SameEdge (M.splitOut hM hχ C hC side u) (M.splitOut hM hχ C hC side v) := by
      intro u v
      rw [S.sameEdge_iff hS, M.sameEdge_iff hM]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Map.splitSide_t0_out hM hχ hC u))
        · exact Or.inr (Or.inr (Or.inl (Map.splitSide_t2_out hM hχ hC u)))
        · rw [Map.splitSide_t0_out, Map.splitSide_t2_out]; exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (h | h | h | h)
        · exact Or.inl (Map.splitOut_injective hM hχ hC h)
        · exact Or.inr (Or.inl (Map.splitOut_injective hM hχ hC (h.trans (Map.splitSide_t0_out hM hχ hC u).symm)))
        · exact Or.inr (Or.inr (Or.inl (Map.splitOut_injective hM hχ hC (h.trans (Map.splitSide_t2_out hM hχ hC u).symm))))
        · exact Or.inr (Or.inr (Or.inr (Map.splitOut_injective hM hχ hC
            (h.trans (by rw [Map.splitSide_t0_out, Map.splitSide_t2_out])))))
    constructor
    · rintro ⟨cS, hcS, hse⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp hcS
      refine ⟨c, hc, ?_⟩
      have := (hse_iff _ q).mp hse; rwa [Map.splitOut_splitIn] at this
    · rintro ⟨c, hc, hse⟩
      refine ⟨M.splitIn hM hχ C hC side c (Or.inl (hΓ'_in c hc).1), List.mem_pmap.mpr ⟨c, hc, rfl⟩, ?_⟩
      exact (hse_iff _ q).mpr (by rwa [Map.splitOut_splitIn])
  have ht0_side : ∀ u : Fin M.F, onChosenSide M C side (M.t0 u) ↔ onChosenSide M C side u := fun u =>
    let r : M.SameFaceSide C u (M.t0 u) := Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    ⟨fun h => Relation.EqvGen.trans _ _ _ r h, fun h => Relation.EqvGen.trans _ _ _ r.symm h⟩
  have ht1_side : ∀ u : Fin M.F, onChosenSide M C side (M.t1 u) ↔ onChosenSide M C side u := fun u =>
    let r : M.SameFaceSide C u (M.t1 u) := Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
    ⟨fun h => Relation.EqvGen.trans _ _ _ r h, fun h => Relation.EqvGen.trans _ _ _ r.symm h⟩
  have hstep : ∀ u v : Fin M.F, M.faceStepOff (M.OnCycle Γ') u v →
      S.SameFaceSide ΓS (toS u) (toS v) := by
    intro u v huv
    rcases huv with (rfl | rfl) | ⟨rfl, hnot⟩
    · by_cases hu : onChosenSide M C side u
      · have hu0 : onChosenSide M C side (M.t0 u) := (ht0_side u).mpr hu
        rw [htoS_in u hu, htoS_in (M.t0 u) hu0]
        have ht0 : S.t0 (M.splitIn hM hχ C hC side u (Or.inl hu)) =
            M.splitIn hM hχ C hC side (M.t0 u) (Or.inl hu0) :=
          Map.splitOut_injective hM hχ hC (by rw [Map.splitSide_t0_out, Map.splitOut_splitIn, Map.splitOut_splitIn])
        exact ht0 ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      · have hu0 : ¬ onChosenSide M C side (M.t0 u) := fun h => hu ((ht0_side u).mp h)
        simp only [toS, dite_eq_right hu, dite_eq_right hu0]; exact Relation.EqvGen.refl _
    · by_cases hu : onChosenSide M C side u
      · have hu1 : onChosenSide M C side (M.t1 u) := (ht1_side u).mpr hu
        rw [htoS_in u hu, htoS_in (M.t1 u) hu1]
        have ht1 : S.t1 (M.splitIn hM hχ C hC side u (Or.inl hu)) =
            M.splitIn hM hχ C hC side (M.t1 u) (Or.inl hu1) :=
          Map.splitOut_injective hM hχ hC (by
            rw [Map.splitSide_t1_inSide hM hχ hC _ (by rw [Map.splitOut_splitIn]; exact hu),
              Map.splitOut_splitIn, Map.splitOut_splitIn])
        exact ht1 ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · have hu1 : ¬ onChosenSide M C side (M.t1 u) := fun h => hu ((ht1_side u).mp h)
        simp only [toS, dite_eq_right hu, dite_eq_right hu1]; exact Relation.EqvGen.refl _
    · by_cases hu : onChosenSide M C side u
      · by_cases hu2 : onChosenSide M C side (M.t2 u)
        · rw [htoS_in u hu, htoS_in (M.t2 u) hu2]
          have ht2 : S.t2 (M.splitIn hM hχ C hC side u (Or.inl hu)) =
              M.splitIn hM hχ C hC side (M.t2 u) (Or.inl hu2) :=
            Map.splitOut_injective hM hχ hC (by rw [Map.splitSide_t2_out, Map.splitOut_splitIn, Map.splitOut_splitIn])
          exact ht2 ▸ Relation.EqvGen.rel _ _
            (Or.inr ⟨rfl, fun hc => hnot (by have := (hon_S _).mp hc; rwa [Map.splitOut_splitIn] at this)⟩)
        · rw [htoS_in u hu]; simp only [toS, dite_eq_right hu2]
          have h1 : S.SameFaceSide ΓS (M.splitIn hM hχ C hC side u (Or.inl hu))
              (S.t2 (M.splitIn hM hχ C hC side u (Or.inl hu))) :=
            Relation.EqvGen.rel _ _
              (Or.inr ⟨rfl, fun hc => hnot (by have := (hon_S _).mp hc; rwa [Map.splitOut_splitIn] at this)⟩)
          have h2 : S.SameFace bdry (S.t2 (M.splitIn hM hχ C hC side u (Or.inl hu))) :=
            (Map.splitSide_bdryFace_iff hM hχ hC _).mpr (by rw [Map.splitSide_t2_out, Map.splitOut_splitIn]; exact hu2)
          exact Relation.EqvGen.trans _ _ _ h1 ((Map.sameFace_iff_eqvGen.mp h2.symm).mono fun _ _ hf => Or.inl hf)
      · by_cases hu2 : onChosenSide M C side (M.t2 u)
        · rw [htoS_in (M.t2 u) hu2]; simp only [toS, dite_eq_right hu]
          have hnot2 : ¬ M.OnCycle Γ' (M.t2 u) := fun ⟨c, hc, hse⟩ =>
            hnot ⟨c, hc, hse.trans (M.sameEdge_t2 u).symm⟩
          have h1 : S.SameFaceSide ΓS (M.splitIn hM hχ C hC side (M.t2 u) (Or.inl hu2))
              (S.t2 (M.splitIn hM hχ C hC side (M.t2 u) (Or.inl hu2))) :=
            Relation.EqvGen.rel _ _
              (Or.inr ⟨rfl, fun hc => hnot2 (by have := (hon_S _).mp hc; rwa [Map.splitOut_splitIn] at this)⟩)
          have h2 : S.SameFace bdry (S.t2 (M.splitIn hM hχ C hC side (M.t2 u) (Or.inl hu2))) :=
            (Map.splitSide_bdryFace_iff hM hχ hC _).mpr
              (by rw [Map.splitSide_t2_out, Map.splitOut_splitIn, hM.t2_t2]; exact hu)
          exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp h2).mono fun _ _ hf => Or.inl hf) h1.symm
        · simp only [toS, dite_eq_right hu, dite_eq_right hu2]; exact Relation.EqvGen.refl _
  have hgen : ∀ u v : Fin M.F, M.SameFaceSide Γ' u v → S.SameFaceSide ΓS (toS u) (toS v) := by
    intro u v huv; induction huv with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel r s hrs => exact hstep r s hrs
  have hwalk := hgen a b h
  rwa [htoS_in a ha, htoS_in b hb] at hwalk

/-- Refine a list of pairwise distinct 2-terminal faces in a sphere `NodeMap` by adding 1 chord per
face, preserving every untouched face, every existing `CellRefinement`, and `SameFaceSide` for every
cycle avoiding those 2-terminal faces. -/
theorem refineTwoPortList (cells : List Cell) :
    ∀ {M : NodeMap}, M.IsValid → M.eulerChar = 2 →
    ∀ (faces : Fin cells.length → Fin M.F),
    (∀ i : Fin cells.length, cells[i].ports.length = 2 ∧ cells[i].ports.Nodup ∧ M.AppearsAround (faces i) cells[i].ports) →
    (∀ i j : Fin cells.length, i ≠ j → ¬ M.SameFace (faces i) (faces j)) →
    ∃ (M' : NodeMap) (hF : M.F ≤ M'.F) (refs : ∀ i : Fin cells.length, CellRefinement M' cells[i]),
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z) ∧
      (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      (∀ z : Fin M.F, M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩) ∧
      (∀ z : Fin M.F, M'.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF⟩) ∧
      (∀ a b : Fin M.F, M'.SameEdge ⟨a.1, Nat.lt_of_lt_of_le a.2 hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF⟩ ↔ M.SameEdge a b) ∧
      (∀ u : Fin M.F, (∀ i : Fin cells.length, ¬ M.SameFace (faces i) u) →
        (∀ v : Fin M.F, M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace u v) ∧
        (∀ z : Fin M'.F, M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ z →
          ∃ w : Fin M.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M.SameFace u w) ∧
        (∀ ω, M.AppearsAround u ω → M'.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω)) ∧
      (∀ i : Fin cells.length, ∀ u : Fin M.F, (∀ j : Fin cells.length, ¬ M.SameFace (faces j) u) →
        ¬ M'.SameFace (refs i).faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ∧
        ¬ M'.SameFace (refs i).faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩) ∧
      (∀ i j : Fin cells.length, i ≠ j →
        ¬ M'.SameFace (refs i).faceA (refs j).faceA ∧ ¬ M'.SameFace (refs i).faceA (refs j).faceB ∧
        ¬ M'.SameFace (refs i).faceB (refs j).faceA ∧ ¬ M'.SameFace (refs i).faceB (refs j).faceB) ∧
      (∀ i : Fin cells.length, ∀ a ∈ cells[i].ports, ∀ b ∈ cells[i].ports, a ≠ b →
        ∀ z : Fin M.F, ¬ M'.SameEdge ((refs i).chord a b) ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩) ∧
      (∀ i j : Fin cells.length, i ≠ j →
        ∀ a ∈ cells[i].ports, ∀ b ∈ cells[i].ports, a ≠ b →
        ∀ a' ∈ cells[j].ports, ∀ b' ∈ cells[j].ports, a' ≠ b' →
        ¬ M'.SameEdge ((refs i).chord a b) ((refs j).chord a' b')) ∧
      (∀ (Γ : List (Fin M.F)),
        ∀ a b : Fin M.F,
          M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
            ⟨a.1, Nat.lt_of_lt_of_le a.2 hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF⟩ ↔
          M.SameFaceSide Γ a b) ∧
      (∀ (i : Fin cells.length) (Γ : List (Fin M.F)),
        M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
          (refs i).faceA ⟨(faces i).1, Nat.lt_of_lt_of_le (faces i).2 hF⟩ ∧
        M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
          (refs i).faceB ⟨(faces i).1, Nat.lt_of_lt_of_le (faces i).2 hF⟩) := by
  induction cells with
  | nil =>
    intro M hM hχ _ _ _
    refine ⟨M, le_refl _, fun i => Fin.elim0 i, hM, hχ, fun _ => rfl, fun _ => Iff.rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl,
      fun u _ => ⟨fun _ => Iff.rfl, fun z hz => ⟨z, rfl, hz⟩, fun _ h => h⟩,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun Γ a b => by simp, fun i => Fin.elim0 i⟩
  | cons hd tl ih =>
    intro M hM hχ faces hcs hdisj
    let f0 : Fin M.F := faces ⟨0, by simp⟩
    obtain ⟨hlen2, hnd2, happ2⟩ := hcs ⟨0, by simp⟩
    dsimp only [Fin.getElem_fin, List.getElem_cons_zero] at hlen2 hnd2 happ2
    rcases hports : hd.ports with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
    · simp [hports] at hlen2
    · simp [hports] at hlen2
    · have huv : u ≠ v := by simpa [hports] using hnd2
      have happ2' : M.AppearsAround f0 [u, v] := by simpa [f0, hports] using happ2
      obtain ⟨x, hfx, pos, hsm, hlt, hlab⟩ := happ2'
      let x₀ : Fin M.F := M.faceStep^[pos ⟨0, by simp⟩] x
      let x₁ : Fin M.F := M.faceStep^[pos ⟨1, by simp⟩] x
      have hp01 : pos ⟨0, by simp⟩ < pos ⟨1, by simp⟩ := hsm (Fin.mk_lt_mk.mpr (by omega))
      have hfx₀ : M.SameFace f0 x₀ := hfx.trans (M.toMap.sameFace_faceStep_iterate x _)
      have hx₀x₁ : M.SameFaceOrbit x₀ x₁ :=
        ⟨pos ⟨1, by simp⟩ - pos ⟨0, by simp⟩, by
          dsimp only [x₀, x₁]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp01)]⟩
      have hlab₀ : M.lab x₀ = some u := hlab ⟨0, by simp⟩
      have hlab₁ : M.lab x₁ = some v := hlab ⟨1, by simp⟩
      have hne₀₁ : x₀ ≠ x₁ := fun h => huv (Option.some.inj (hlab₀.symm.trans (h ▸ hlab₁)))
      let BM : BaseMap := ⟨M, fun _ => false⟩
      have hBM : BM.IsValid := ⟨hM, fun _ => ⟨rfl, rfl⟩,
        fun _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩
      let M₁ : NodeMap := (BaseMap.addEdge BM x₀ x₁).toNodeMap
      have hF1 : M.F ≤ M₁.F := by dsimp [M₁, BM, BaseMap.addEdge, Map.addEdge]; omega
      have hV1 : M₁.IsValid := (BaseMap.addEdge_isValid hBM hx₀x₁ hne₀₁).1
      have hχ1 : M₁.eulerChar = 2 := (Map.eulerChar_addEdge hM.1 hx₀x₁ hne₀₁).trans hχ
      have hsf_hd_x0 : ∀ z : Fin M.F, M.SameFace f0 z ↔ M.SameFace x₀ z :=
        fun z => ⟨fun h => hfx₀.symm.trans h, fun h => hfx₀.trans h⟩
      have hsf_0_x0 : M₁.SameFace M.toMap.newFlag0 (M.toMap.oldFlag x₀) :=
        (Map.addEdge_t1_new0 M.toMap x₀ x₁) ▸ M₁.toMap.sameFace_t1 M.toMap.newFlag0
      have hsf_2_t1x0 : M₁.SameFace M.toMap.newFlag2 (M.toMap.oldFlag (M.t1 x₀)) :=
        (Map.addEdge_t1_new2 M.toMap x₀ x₁) ▸ M₁.toMap.sameFace_t1 M.toMap.newFlag2
      have hsf_2_x1 : M₁.SameFace M.toMap.newFlag2 (M.toMap.oldFlag x₁) := by
        have h23 : M₁.SameFace M.toMap.newFlag2 M.toMap.newFlag3 :=
          (M.toMap.extT0_new2) ▸ M₁.toMap.sameFace_t0 M.toMap.newFlag2
        have h3y : M₁.SameFace M.toMap.newFlag3 (M.toMap.oldFlag x₁) :=
          (Map.addEdge_t1_new3 M.toMap x₀ x₁) ▸ M₁.toMap.sameFace_t1 M.toMap.newFlag3
        exact h23.trans h3y
      have hne_02 : ¬ M₁.SameFace M.toMap.newFlag0 M.toMap.newFlag2 := fun h02 =>
        (Map.card_fStep_addEdge hM.1 hx₀x₁ hne₀₁).2 ((hsf_0_x0.symm.trans h02).trans hsf_2_x1)
      let ch0 : ℕ → ℕ → Fin M₁.F := fun a _ => if a = u then M.toMap.newFlag0 else M.toMap.newFlag1
      have hmem2 : ∀ a ∈ hd.ports, a = u ∨ a = v := fun a ha => by rw [hports] at ha; simpa using ha
      have hlab_n0 : M₁.lab M.toMap.newFlag0 = some u := by
        dsimp only [M₁, BM, BaseMap.addEdge, Map.newFlag0]; simp [hlab₀]
      have hlab_n1 : M₁.lab M.toMap.newFlag1 = some v := by
        dsimp only [M₁, BM, BaseMap.addEdge, Map.newFlag1]; simp [hlab₁]
      have hlab_n2 : M₁.lab M.toMap.newFlag2 = some u := by
        dsimp only [M₁, BM, BaseMap.addEdge, Map.newFlag2]; simp [hlab₀]
      have hlab_n3 : M₁.lab M.toMap.newFlag3 = some v := by
        dsimp only [M₁, BM, BaseMap.addEdge, Map.newFlag3]; simp [hlab₁]
      let ref0 : CellRefinement M₁ hd := {
        faceA := M.toMap.newFlag0, faceB := M.toMap.newFlag2, chord := ch0
        faceB_eq_of_ne_two := fun h => (h hlen2).elim
        faceA_ne_faceB_of_two := fun _ => hne_02
        port_in_faceA := fun p hp => by
          rcases hmem2 p hp with rfl | rfl
          · exact ⟨M.toMap.newFlag0, M₁.toMap.sameFace_refl _, hlab_n0⟩
          · exact ⟨M.toMap.newFlag1, (show M₁.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0) ▸
              (M₁.toMap.sameFace_t0 _).symm, hlab_n1⟩
        port_in_faceB := fun p hp => by
          rcases hmem2 p hp with rfl | rfl
          · exact ⟨M.toMap.newFlag2, M₁.toMap.sameFace_refl _, hlab_n2⟩
          · exact ⟨M.toMap.newFlag3, (show M₁.t0 M.toMap.newFlag2 = M.toMap.newFlag3 from M.toMap.extT0_new2) ▸
              (M₁.toMap.sameFace_t0 _).symm, hlab_n3⟩
        chord_lab := fun a ha b hb hab => by
          rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
          · exact (hab rfl).elim
          · simp [ch0, hlab_n0, show M₁.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0, hlab_n1]
          · simp [ch0, huv.symm, hlab_n1, show M₁.t0 M.toMap.newFlag1 = M.toMap.newFlag0 from M.toMap.extT0_new1, hlab_n0]
          · exact (hab rfl).elim
        chord_t0 := fun a ha b hb hab => by
          rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
          · exact (hab rfl).elim
          · simp [ch0, huv.symm]; exact M.toMap.extT0_new0
          · simp [ch0, huv.symm]; exact M.toMap.extT0_new1
          · exact (hab rfl).elim
        chord_sameFace_faceA := fun a ha b hb hab => by
          rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
          · exact (hab rfl).elim
          · simp [ch0]; exact M₁.toMap.sameFace_refl _
          · simp [ch0, huv.symm]
            exact (show M₁.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0) ▸
              (M₁.toMap.sameFace_t0 _).symm
          · exact (hab rfl).elim
        chord_t2_faceB_of_two := fun _ a ha b hb hab => by
          rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
          · exact (hab rfl).elim
          · simp [ch0]; rw [show M₁.t2 M.toMap.newFlag0 = M.toMap.newFlag2 from M.toMap.extT2_new0]
            exact M₁.toMap.sameFace_refl _
          · simp [ch0, huv.symm]; rw [show M₁.t2 M.toMap.newFlag1 = M.toMap.newFlag3 from M.toMap.extT2_new1]
            exact (show M₁.t0 M.toMap.newFlag2 = M.toMap.newFlag3 from M.toMap.extT0_new2) ▸
              (M₁.toMap.sameFace_t0 _).symm
          · exact (hab rfl).elim
        chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
          rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl <;>
            rcases hmem2 a' ha' with rfl | rfl <;> rcases hmem2 b' hb' with rfl | rfl
          all_goals try exact (hab rfl).elim
          all_goals try exact (hab' rfl).elim
          · simp [ch0, M₁.toMap.sameEdge_refl]
          · simp [ch0, huv.symm, show M.toMap.newFlag1 = M₁.t0 M.toMap.newFlag0 from M.toMap.extT0_new0.symm,
              M₁.toMap.sameEdge_t0]
          · simp only [ch0, huv.symm, ↓reduceIte, true_and, or_true, iff_true]
            rw [show M.toMap.newFlag1 = M₁.t0 M.toMap.newFlag0 from M.toMap.extT0_new0.symm]
            exact (M₁.toMap.sameEdge_t0 _).symm
          · simp [ch0, huv.symm, M₁.toMap.sameEdge_refl]
        tri_boundary := fun h => by omega
        tri_t2_ne := fun h => by omega }
      let faces1 : Fin tl.length → Fin M₁.F := fun i => M.toMap.oldFlag (faces ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      have htl_ne_hd : ∀ i : Fin tl.length, ¬ M.SameFace x₀ (faces ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := fun i =>
        (hsf_hd_x0 _).not.mp (hdisj ⟨0, by simp⟩ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (by simp))
      have hcs1 : ∀ i : Fin tl.length,
          tl[i].ports.length = 2 ∧ tl[i].ports.Nodup ∧ M₁.AppearsAround (faces1 i) tl[i].ports := by
        intro i
        obtain ⟨hl, hn, ha⟩ := hcs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        exact ⟨hl, hn, BaseMap.addEdge_appearsAround_untouched (M := BM) hM.1 hx₀x₁ (htl_ne_hd i) ha⟩
      have hdisj1 : ∀ i j : Fin tl.length, i ≠ j → ¬ M₁.SameFace (faces1 i) (faces1 j) := by
        intro i j hij
        dsimp only [faces1]
        rw [Map.addEdge_sameFace_untouched_iff hM.1 hx₀x₁ hne₀₁ (htl_ne_hd i)]
        exact hdisj ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
      obtain ⟨M', hF2, refs1, hV', hχ', hlab', hN', ht0', ht2', hse', hunt', hne_unt', hne_tl',
        hch_old', hch_tl', hsfs', hface_sfs'⟩ := ih hV1 hχ1 faces1 hcs1 hdisj1
      have hF : M.F ≤ M'.F := le_trans hF1 hF2
      have hcast : ∀ z : Fin M.F, (⟨(M.toMap.oldFlag z).1, Nat.lt_of_lt_of_le (M.toMap.oldFlag z).2 hF2⟩ : Fin M'.F) =
          ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ := fun _ => Fin.ext rfl
      have href0_unt : ∀ i : Fin tl.length, ¬ M₁.SameFace (faces1 i) ref0.faceA ∧ ¬ M₁.SameFace (faces1 i) ref0.faceB := by
        intro i
        obtain ⟨h1, h2⟩ := Map.addEdge_not_sameFace_split_untouched hM.1 hx₀x₁ hne₀₁ (htl_ne_hd i)
        exact ⟨fun h => h1 (h.trans hsf_0_x0).symm, fun h => h2 (h.trans hsf_2_x1).symm⟩
      have h0A_unt := hunt' ref0.faceA (fun i => (href0_unt i).1)
      have h0B_unt := hunt' ref0.faceB (fun i => (href0_unt i).2)
      let lift0 (z : Fin M₁.F) : Fin M'.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 hF2⟩
      let ref0' : CellRefinement M' hd := {
        faceA := lift0 ref0.faceA, faceB := lift0 ref0.faceB
        chord := fun a b => lift0 (ref0.chord a b)
        faceB_eq_of_ne_two := fun h => (h hlen2).elim
        faceA_ne_faceB_of_two := fun _ => by rw [h0A_unt.1]; exact ref0.faceA_ne_faceB_of_two hlen2
        port_in_faceA := fun p hp => by
          obtain ⟨z, hzf, hlz⟩ := ref0.port_in_faceA p hp
          exact ⟨lift0 z, ((h0A_unt.1 z).mpr hzf.symm).symm, (hlab' z).trans hlz⟩
        port_in_faceB := fun p hp => by
          obtain ⟨z, hzf, hlz⟩ := ref0.port_in_faceB p hp
          exact ⟨lift0 z, ((h0B_unt.1 z).mpr hzf.symm).symm, (hlab' z).trans hlz⟩
        chord_lab := fun a ha b hb hab => by
          have := ref0.chord_lab a ha b hb hab
          exact ⟨(hlab' _).trans this.1, by rw [ht0']; exact (hlab' _).trans this.2⟩
        chord_t0 := fun a ha b hb hab => by rw [ht0', ref0.chord_t0 a ha b hb hab]
        chord_sameFace_faceA := fun a ha b hb hab =>
          ((h0A_unt.1 _).mpr (ref0.chord_sameFace_faceA a ha b hb hab).symm).symm
        chord_t2_faceB_of_two := fun h2 a ha b hb hab => by
          rw [ht2']
          exact ((h0B_unt.1 _).mpr (ref0.chord_t2_faceB_of_two h2 a ha b hb hab).symm).symm
        chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' =>
          (hse' _ _).trans (ref0.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab')
        tri_boundary := fun h => by omega
        tri_t2_ne := fun h => by omega }
      let refs : ∀ i : Fin (hd :: tl).length, CellRefinement M' (hd :: tl)[i] := fun i =>
        match i with
        | ⟨0, _⟩ => ref0'
        | ⟨r + 1, hr⟩ => refs1 ⟨r, Nat.lt_of_succ_lt_succ hr⟩
      refine ⟨M', hF, refs, hV', hχ',
        fun z => by
          rw [← hcast z, hlab' (M.toMap.oldFlag z)]
          dsimp only [M₁, BM, BaseMap.addEdge, Map.oldFlag]
          simp [z.2],
        fun v => (hN' v).trans (BaseMap.addEdge_isNode_iff BM x₀ x₁ v),
        fun z => by
          rw [← hcast z, ht0' (M.toMap.oldFlag z)]
          apply Fin.ext; dsimp only
          exact congrArg Fin.val (show M₁.t0 (M.toMap.oldFlag z) = M.toMap.oldFlag (M.t0 z) from M.toMap.extT0_old z),
        fun z => by
          rw [← hcast z, ht2' (M.toMap.oldFlag z)]
          apply Fin.ext; dsimp only
          exact congrArg Fin.val (show M₁.t2 (M.toMap.oldFlag z) = M.toMap.oldFlag (M.t2 z) from M.toMap.extT2_old z),
        fun a b => by rw [← hcast a, ← hcast b, hse', addEdge_sameEdge_old_iff],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        have hu0 : ¬ M.SameFace x₀ u := fun h => hu ⟨0, by simp⟩ (hfx₀.trans h)
        have hu1 : ∀ i : Fin tl.length, ¬ M₁.SameFace (faces1 i) (M.toMap.oldFlag u) := fun i => by
          dsimp only [faces1]
          rw [Map.addEdge_sameFace_untouched_iff hM.1 hx₀x₁ hne₀₁ (htl_ne_hd i)]
          exact hu ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        obtain ⟨h1, h2, h3⟩ := hunt' (M.toMap.oldFlag u) hu1
        refine ⟨fun v => by rw [← hcast u, ← hcast v, h1, Map.addEdge_sameFace_untouched_iff hM.1 hx₀x₁ hne₀₁ hu0],
          fun z hz => by
            rw [← hcast u] at hz
            obtain ⟨w1, rfl, hw1⟩ := h2 z hz
            obtain ⟨w, rfl, hw⟩ := addEdge_sameFace_untouched_mem hM.1 hx₀x₁ hne₀₁ hu0 hw1
            exact ⟨w, hcast w, hw⟩,
          fun ω hω => by
            rw [← hcast u]
            exact h3 ω (BaseMap.addEdge_appearsAround_untouched (M := BM) hM.1 hx₀x₁ hu0 hω)⟩
      · intro i u hu
        have hu0 : ¬ M.SameFace x₀ u := fun h => hu ⟨0, by simp⟩ (hfx₀.trans h)
        have hu1 : ∀ j : Fin tl.length, ¬ M₁.SameFace (faces1 j) (M.toMap.oldFlag u) := fun j => by
          dsimp only [faces1]
          rw [Map.addEdge_sameFace_untouched_iff hM.1 hx₀x₁ hne₀₁ (htl_ne_hd j)]
          exact hu ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        rcases i with ⟨_ | m, hi⟩
        · dsimp only [refs, ref0', lift0]
          rw [← hcast u]
          obtain ⟨hux, huy⟩ := Map.addEdge_not_sameFace_split_untouched hM.1 hx₀x₁ hne₀₁ hu0
          exact ⟨by rw [h0A_unt.1]; exact fun h => hux (hsf_0_x0.symm.trans h),
            by rw [h0B_unt.1]; exact fun h => huy (hsf_2_x1.symm.trans h)⟩
        · dsimp only [refs]
          rw [← hcast u]
          exact hne_unt' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ (M.toMap.oldFlag u) hu1
      · intro i j hij
        rcases i with ⟨_ | m, hi⟩ <;> rcases j with ⟨_ | m', hj⟩
        · exact (hij rfl).elim
        · dsimp only [refs, ref0', lift0]
          have hA := hne_unt' ⟨m', Nat.lt_of_succ_lt_succ hj⟩ ref0.faceA (fun q => (href0_unt q).1)
          have hB := hne_unt' ⟨m', Nat.lt_of_succ_lt_succ hj⟩ ref0.faceB (fun q => (href0_unt q).2)
          exact ⟨fun h => hA.1 h.symm, fun h => hA.2 h.symm, fun h => hB.1 h.symm, fun h => hB.2 h.symm⟩
        · dsimp only [refs, ref0', lift0]
          have hA := hne_unt' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ ref0.faceA (fun q => (href0_unt q).1)
          have hB := hne_unt' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ ref0.faceB (fun q => (href0_unt q).2)
          exact ⟨hA.1, hB.1, hA.2, hB.2⟩
        · dsimp only [refs]
          exact hne_tl' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ ⟨m', Nat.lt_of_succ_lt_succ hj⟩
            (fun h => hij (Fin.ext (congrArg Nat.succ (congrArg Fin.val h))))
      · intro i a ha b hb hab z
        rcases i with ⟨_ | m, hi⟩
        · dsimp only [refs, ref0', lift0]
          rw [← hcast z, hse']
          have hge : M.F ≤ (ref0.chord a b).1 := by
            rcases hmem2 a ha with rfl | rfl <;> simp [ref0, ch0, huv.symm, Map.newFlag0, Map.newFlag1]
          exact addEdge_not_sameEdge_new_old x₀ x₁ hge z
        · dsimp only [refs]
          rw [← hcast z]
          exact hch_old' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ a ha b hb hab (M.toMap.oldFlag z)
      · intro i j hij a ha b hb hab a' ha' b' hb' hab'
        rcases i with ⟨_ | m, hi⟩ <;> rcases j with ⟨_ | m', hj⟩
        · exact (hij rfl).elim
        · dsimp only [refs, ref0', lift0]
          exact fun h => hch_old' ⟨m', Nat.lt_of_succ_lt_succ hj⟩ a' ha' b' hb' hab' (ref0.chord a b) h.symm
        · dsimp only [refs, ref0', lift0]
          exact hch_old' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ a ha b hb hab (ref0.chord a' b')
        · dsimp only [refs]
          exact hch_tl' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ ⟨m', Nat.lt_of_succ_lt_succ hj⟩
            (fun h => hij (Fin.ext (congrArg Nat.succ (congrArg Fin.val h))))
            a ha b hb hab a' ha' b' hb' hab'
      · intro Γ a b
        have hmap_eq : (Γ.map M.toMap.oldFlag).map (fun z => (⟨z.1, Nat.lt_of_lt_of_le z.2 hF2⟩ : Fin M'.F)) =
            Γ.map (fun z => (⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ : Fin M'.F)) := by
          rw [List.map_map]; rfl
        rw [← hmap_eq, ← hcast a, ← hcast b, hsfs' (Γ.map M.toMap.oldFlag) (M.toMap.oldFlag a) (M.toMap.oldFlag b)]
        exact addEdge_sameFaceSide_old_iff hM.1 hx₀x₁ hne₀₁
      · intro i Γ
        have hmap_eq : (Γ.map M.toMap.oldFlag).map (fun z => (⟨z.1, Nat.lt_of_lt_of_le z.2 hF2⟩ : Fin M'.F)) =
            Γ.map (fun z => (⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ : Fin M'.F)) := by
          rw [List.map_map]; rfl
        rcases i with ⟨_ | m, hi⟩
        · dsimp only [refs, ref0', lift0]
          rw [← hmap_eq, ← hcast f0]
          have h1A : M₁.SameFaceSide (Γ.map M.toMap.oldFlag) ref0.faceA (M.toMap.oldFlag f0) := by
            have hA0 : M₁.SameFaceSide (Γ.map M.toMap.oldFlag) ref0.faceA (M.toMap.oldFlag x₀) :=
              (Map.sameFace_iff_eqvGen.mp hsf_0_x0).mono fun _ _ hf => Or.inl hf
            have hx0_hd : M₁.SameFaceSide (Γ.map M.toMap.oldFlag) (M.toMap.oldFlag x₀) (M.toMap.oldFlag f0) :=
              (addEdge_sameFaceSide_old_iff hM.1 hx₀x₁ hne₀₁).mpr
                ((Map.sameFace_iff_eqvGen.mp hfx₀.symm).mono fun _ _ hf => Or.inl hf)
            exact Relation.EqvGen.trans _ _ _ hA0 hx0_hd
          have h1B : M₁.SameFaceSide (Γ.map M.toMap.oldFlag) ref0.faceB (M.toMap.oldFlag f0) := by
            have hB0 : M₁.SameFaceSide (Γ.map M.toMap.oldFlag) ref0.faceB (M.toMap.oldFlag (M.t1 x₀)) :=
              (Map.sameFace_iff_eqvGen.mp hsf_2_t1x0).mono fun _ _ hf => Or.inl hf
            have ht1_hd : M₁.SameFaceSide (Γ.map M.toMap.oldFlag) (M.toMap.oldFlag (M.t1 x₀)) (M.toMap.oldFlag f0) :=
              (addEdge_sameFaceSide_old_iff hM.1 hx₀x₁ hne₀₁).mpr
                ((Map.sameFace_iff_eqvGen.mp ((M.toMap.sameFace_t1 x₀).symm.trans hfx₀.symm)).mono fun _ _ hf => Or.inl hf)
            exact Relation.EqvGen.trans _ _ _ hB0 ht1_hd
          exact ⟨(hsfs' (Γ.map M.toMap.oldFlag) ref0.faceA (M.toMap.oldFlag f0)).mpr h1A,
            (hsfs' (Γ.map M.toMap.oldFlag) ref0.faceB (M.toMap.oldFlag f0)).mpr h1B⟩
        · dsimp only [refs]
          rw [← hmap_eq, ← hcast (faces ⟨m + 1, hi⟩)]
          exact hface_sfs' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ (Γ.map M.toMap.oldFlag)
    · simp [hports] at hlen2

/-! ## 4. `RingCropData`: splitting a traced cylinder at `C_g` -/

/-- Output bundle of restricting a traced cylindrical rendition `(S, R, T, hN)` along the positively
oriented full trace `Γ_g` of cycle `C_g` (`0 < g`), returning both the outer annulus map `M_out_g`
and the inner society `(S_g, emb_g, R_g, T_g, arcChoice_g, C_sub, hN_g)`. -/
structure RingCropData {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s) where
  Γ_g : List (Fin T.map.F)
  Ω_g : List ℕ
  hΓ_eq : Γ_g = T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  hΩ_labs : Γ_g.map T.map.lab = Ω_g.map some
  hΩ_cyc : CyclicSublist Ω_g (T.orientedVerts hR (hN.grounded g) (hN.avoids_center g))
  hΩ_nd : Ω_g.Nodup
  hΩ_track : ∀ v, v ∈ Ω_g ↔ v ∈ T.trackNodes Γ_g
  -- Outer annulus `M_out_g`:
  M_out : NodeMap
  outer_out : Fin M_out.F
  hole_out : Fin M_out.F
  hM_out_valid : M_out.IsValid
  hM_out_chi : M_out.eulerChar = 2
  hM_out_ori : M_out.IsOrientable
  hM_out_outer : M_out.AppearsAround outer_out S.sites
  hM_out_hole_simple : M_out.IsSimpleFace hole_out
  hM_out_hole_labs : M_out.faceLabs hole_out = Ω_g.map some
  hM_out_outer_ne_hole : ¬ M_out.SameFace outer_out hole_out
  hM_out_nodes : ∀ v, M_out.IsNode v → v ∈ (T.outerSubgraph arcChoice Γ_g).verts
  outerCells : List Cell
  houterCells_ord : ∀ c ∈ outerCells, c.ports.length ≤ 3
  houterCells_props : ∀ c ∈ outerCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
    (∀ v ∈ c.verts, v ∈ (T.outerSubgraph arcChoice Γ_g).verts) ∧
    ∃ h : c.face < M_out.F, M_out.AppearsAround ⟨c.face, h⟩ c.ports ∧
      ¬ M_out.SameFace ⟨c.face, h⟩ outer_out ∧ ¬ M_out.SameFace ⟨c.face, h⟩ hole_out
  houterCells_disj : ∀ i j : Fin outerCells.length, i ≠ j →
    ∀ (hi : outerCells[i].face < M_out.F) (hj : outerCells[j].face < M_out.F),
      ¬ M_out.SameFace ⟨outerCells[i].face, hi⟩ ⟨outerCells[j].face, hj⟩
  houterCells_edges : ∀ c ∈ outerCells, ∀ e ∈ c.edges,
    ∃ h : e < S.graph.m, e ∈ (T.outerSubgraph arcChoice Γ_g).edges ∧
      (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts
  houterCells_cov : ∀ e ∈ (T.outerSubgraph arcChoice Γ_g).edges,
    ∃ i : Fin outerCells.length, e ∈ outerCells[i].edges ∧
      ∀ i' : Fin outerCells.length, e ∈ outerCells[i'].edges → i' = i
  houterCells_verts : ∀ v ∈ (T.outerSubgraph arcChoice Γ_g).verts,
    M_out.IsNode v ∨ ∃ c ∈ outerCells, v ∈ c.verts
  houterCells_node_port : ∀ c ∈ outerCells, ∀ v ∈ c.verts, M_out.IsNode v → v ∈ c.ports
  houterCells_shared : ∀ i j : Fin outerCells.length, i ≠ j →
    ∀ v ∈ outerCells[i].verts, v ∈ outerCells[j].verts → M_out.IsNode v
  -- Inner society `S_g` and traced cylindrical rendition `(R_g, T_g, hN_g)`:
  S_g : Society
  hS_g : S_g.IsValid
  emb : SocietyEmbed S_g S.graph
    (T.innerSubgraph arcChoice Γ_g).verts (T.innerSubgraph arcChoice Γ_g).edges Ω_g
  vInv : ℕ → ℕ
  eInv : ℕ → ℕ
  hv_left : ∀ u < S_g.graph.n, vInv (emb.vEmb u) = u
  hv_right : ∀ v ∈ (T.innerSubgraph arcChoice Γ_g).verts, emb.vEmb (vInv v) = v ∧ vInv v < S_g.graph.n
  he_left : ∀ i < S_g.graph.m, eInv (emb.eEmb i) = i
  he_right : ∀ e ∈ (T.innerSubgraph arcChoice Γ_g).edges, emb.eEmb (eInv e) = e ∧ eInv e < S_g.graph.m
  R_g : Rendition
  hR_g : R_g.IsRendition S_g
  hCyl_g : R_g.IsCylindrical
  T_g : TracedMap S_g R_g
  arcChoice_g : Fin R_g.cells.length → Bool
  C_sub : Fin g.1 → Cycle
  hC_sub : ∀ j : Fin g.1, C_sub j = pullCycle vInv eInv (C ⟨j.1, lt_trans j.2 g.2⟩)
  hN_g : T_g.IsNest hR_g C_sub
  hinner_verts_iff : ∀ (j : Fin g.1) (u : ℕ), u < S_g.graph.n →
    (u ∈ (T_g.innerSubgraph arcChoice_g (T_g.fullTrace hR_g (hN_g.grounded j) (hN_g.avoids_center j))).verts ↔
      emb.vEmb u ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))).verts)
  hinner_edges_iff : ∀ (j : Fin g.1) (i : ℕ), i < S_g.graph.m →
    (i ∈ (T_g.innerSubgraph arcChoice_g (T_g.fullTrace hR_g (hN_g.grounded j) (hN_g.avoids_center j))).edges ↔
      emb.eEmb i ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))).edges)
  houter_verts_iff : ∀ (j : Fin g.1) (u : ℕ), u < S_g.graph.n →
    (u ∈ (T_g.outerSubgraph arcChoice_g (T_g.fullTrace hR_g (hN_g.grounded j) (hN_g.avoids_center j))).verts ↔
      emb.vEmb u ∈ (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))).verts)
  houter_edges_iff : ∀ (j : Fin g.1) (i : ℕ), i < S_g.graph.m →
    (i ∈ (T_g.outerSubgraph arcChoice_g (T_g.fullTrace hR_g (hN_g.grounded j) (hN_g.avoids_center j))).edges ↔
      emb.eEmb i ∈ (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))).edges)

/-! ## Flag isomorphism between `NodeMap`s and packaged 2-terminal refinement -/

/-- Flag bijection between two `NodeMap`s preserving `t0`, `t1`, `t2`, and `lab`.
Used to transport `NodeMap.splitSide` proofs onto deterministic peeled maps such as
`Wall.concretePeelMap`. -/
structure NodeMapIso (M₁ M₂ : NodeMap) where
  toMapIso : Map.Iso M₁.toMap M₂.toMap
  map_lab : ∀ z, M₂.lab (toMapIso.equiv z) = M₁.lab z

namespace NodeMapIso

abbrev e {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) : Fin M₁.F ≃ Fin M₂.F :=
  φ.toMapIso.equiv

theorem map_t0 {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (z : Fin M₁.F) :
    M₂.t0 (φ.e z) = φ.e (M₁.t0 z) :=
  (φ.toMapIso.map_t0 z).symm

theorem map_t1 {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (z : Fin M₁.F) :
    M₂.t1 (φ.e z) = φ.e (M₁.t1 z) :=
  (φ.toMapIso.map_t1 z).symm

theorem map_t2 {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (z : Fin M₁.F) :
    M₂.t2 (φ.e z) = φ.e (M₁.t2 z) :=
  (φ.toMapIso.map_t2 z).symm

def refl (M : NodeMap) : NodeMapIso M M where
  toMapIso := ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  map_lab _ := rfl

def symm {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) : NodeMapIso M₂ M₁ where
  toMapIso := φ.toMapIso.symm
  map_lab z := (φ.map_lab (φ.e.symm z)).symm.trans (by rw [Equiv.apply_symm_apply])

theorem eulerChar_eq {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) :
    M₂.eulerChar = M₁.eulerChar :=
  φ.toMapIso.eulerChar_eq.symm

theorem isOrientable_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) :
    M₂.IsOrientable ↔ M₁.IsOrientable :=
  φ.toMapIso.isOrientable_iff.symm

theorem sameVertex_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (a b : Fin M₁.F) :
    M₂.SameVertex (φ.e a) (φ.e b) ↔ M₁.SameVertex a b :=
  φ.toMapIso.sameVertex_iff.symm

theorem sameEdge_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (a b : Fin M₁.F) :
    M₂.SameEdge (φ.e a) (φ.e b) ↔ M₁.SameEdge a b :=
  φ.toMapIso.sameEdge_iff.symm

theorem sameFace_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (a b : Fin M₁.F) :
    M₂.SameFace (φ.e a) (φ.e b) ↔ M₁.SameFace a b :=
  φ.toMapIso.sameFace_iff.symm

theorem isValid_of {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (h₁ : M₁.IsValid) :
    M₂.IsValid := by
  refine ⟨φ.toMapIso.isClosed_iff.mp h₁.1, fun y => ?_, fun a b v ha hb => ?_⟩
  · obtain ⟨x, rfl⟩ := φ.e.surjective y
    exact ⟨by rw [φ.map_t1, φ.map_lab, φ.map_lab]; exact (h₁.2.1 x).1,
           by rw [φ.map_t2, φ.map_lab, φ.map_lab]; exact (h₁.2.1 x).2⟩
  · obtain ⟨xa, rfl⟩ := φ.e.surjective a
    obtain ⟨xb, rfl⟩ := φ.e.surjective b
    rw [φ.map_lab] at ha hb
    exact (φ.sameVertex_iff xa xb).mpr (h₁.2.2 xa xb v ha hb)

theorem map_faceStep {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (z : Fin M₁.F) :
    M₂.faceStep (φ.e z) = φ.e (M₁.faceStep z) := by
  show M₂.t1 (M₂.t0 (φ.e z)) = φ.e (M₁.t1 (M₁.t0 z))
  rw [φ.map_t0, φ.map_t1]

theorem map_faceStep_iter {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (k : ℕ) (z : Fin M₁.F) :
    M₂.faceStep^[k] (φ.e z) = φ.e (M₁.faceStep^[k] z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, φ.map_faceStep, ih]

theorem faceLength_eq {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (z : Fin M₁.F) :
    M₂.faceLength (φ.e z) = M₁.faceLength z := by
  have hp1 : Function.IsPeriodicPt M₁.faceStep (M₂.faceLength (φ.e z)) z :=
    φ.e.injective (by rw [← φ.map_faceStep_iter, Map.faceStep_iterate_faceLength])
  have hp2 : Function.IsPeriodicPt M₂.faceStep (M₁.faceLength z) (φ.e z) := by
    show M₂.faceStep^[M₁.faceLength z] (φ.e z) = φ.e z
    rw [φ.map_faceStep_iter, Map.faceStep_iterate_faceLength]
  exact Nat.dvd_antisymm hp2.minimalPeriod_dvd hp1.minimalPeriod_dvd

theorem faceLabs_eq {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (z : Fin M₁.F) :
    M₂.faceLabs (φ.e z) = M₁.faceLabs z := by
  unfold NodeMap.faceLabs Map.faceFlags
  apply List.ext_getElem
  · simp [φ.faceLength_eq z]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [φ.map_faceStep_iter, φ.map_lab]

theorem isSimpleFace_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (z : Fin M₁.F) :
    M₂.IsSimpleFace (φ.e z) ↔ M₁.IsSimpleFace z := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx hsf => ?_, fun i j hij => ?_⟩
    · exact h1 (φ.e x) ((φ.sameFace_iff z x).mpr hx) (by rw [φ.map_t2]; exact (φ.sameFace_iff _ _).mpr hsf)
    · have hi' : i.1 < M₂.faceLength (φ.e z) := (φ.faceLength_eq z).symm ▸ i.2
      have hj' : j.1 < M₂.faceLength (φ.e z) := (φ.faceLength_eq z).symm ▸ j.2
      have hsv : M₂.SameVertex (M₂.faceStep^[i.1] (φ.e z)) (M₂.faceStep^[j.1] (φ.e z)) := by
        rw [φ.map_faceStep_iter, φ.map_faceStep_iter]; exact (φ.sameVertex_iff _ _).mpr hij
      have h := h2 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hsv
      exact Fin.ext (Fin.mk.inj h)
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx hsf => ?_, fun i j hij => ?_⟩
    · have hx' : M₁.SameFace z (φ.e.symm x) := (φ.sameFace_iff z (φ.e.symm x)).mp (by simpa [e] using hx)
      have hsf' : M₁.SameFace z (M₁.t2 (φ.e.symm x)) :=
        (φ.sameFace_iff z (M₁.t2 (φ.e.symm x))).mp (by rw [← φ.map_t2]; simpa [e] using hsf)
      exact h1 (φ.e.symm x) hx' hsf'
    · have hi' : i.1 < M₁.faceLength z := (φ.faceLength_eq z) ▸ i.2
      have hj' : j.1 < M₁.faceLength z := (φ.faceLength_eq z) ▸ j.2
      have hsv : M₁.SameVertex (M₁.faceStep^[i.1] z) (M₁.faceStep^[j.1] z) :=
        (φ.sameVertex_iff _ _).mp (by rw [← φ.map_faceStep_iter, ← φ.map_faceStep_iter]; exact hij)
      have h := h2 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hsv
      exact Fin.ext (Fin.mk.inj h)

theorem appearsAround_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (z : Fin M₁.F) (ω : List ℕ) :
    M₂.AppearsAround (φ.e z) ω ↔ M₁.AppearsAround z ω := by
  constructor
  · rintro ⟨f₀, hsf, idx, hmono, hlt, hlab⟩
    refine ⟨φ.e.symm f₀, (φ.sameFace_iff z _).mp (by simpa [e] using hsf), idx, hmono, ?_, ?_⟩
    · intro i; rw [← φ.faceLength_eq (φ.e.symm f₀), Equiv.apply_symm_apply]; exact hlt i
    · intro i
      have := hlab i
      rw [← Equiv.apply_symm_apply φ.e f₀, φ.map_faceStep_iter, φ.map_lab] at this
      exact this
  · rintro ⟨f₀, hsf, idx, hmono, hlt, hlab⟩
    refine ⟨φ.e f₀, (φ.sameFace_iff z f₀).mpr hsf, idx, hmono, ?_, ?_⟩
    · intro i; rw [φ.faceLength_eq f₀]; exact hlt i
    · intro i; rw [φ.map_faceStep_iter, φ.map_lab]; exact hlab i

theorem isNode_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (v : ℕ) :
    M₂.IsNode v ↔ M₁.IsNode v := by
  constructor
  · rintro ⟨z, hz⟩; exact ⟨φ.e.symm z, by rw [← φ.map_lab, Equiv.apply_symm_apply]; exact hz⟩
  · rintro ⟨z, hz⟩; exact ⟨φ.e z, by rw [φ.map_lab]; exact hz⟩

theorem onCycle_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (Γ : List (Fin M₁.F)) (z : Fin M₁.F) :
    M₂.OnCycle (Γ.map φ.e) (φ.e z) ↔ M₁.OnCycle Γ z := by
  constructor
  · rintro ⟨c, hc, hse⟩
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact ⟨c₀, hc₀, (φ.sameEdge_iff c₀ z).mp hse⟩
  · rintro ⟨c₀, hc₀, hse⟩
    exact ⟨φ.e c₀, List.mem_map_of_mem hc₀, (φ.sameEdge_iff c₀ z).mpr hse⟩

private theorem sameFaceSide_mp {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (Γ : List (Fin M₁.F))
    {a b : Fin M₁.F} (h : M₁.SameFaceSide Γ a b) :
    M₂.SameFaceSide (Γ.map φ.e) (φ.e a) (φ.e b) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with (rfl | rfl) | ⟨rfl, hnot⟩
    · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (φ.map_t0 x).symm))
    · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr (φ.map_t1 x).symm))
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨(φ.map_t2 x).symm, fun h => hnot ((φ.onCycle_iff Γ x).mp h)⟩)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem sameFaceSide_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (Γ : List (Fin M₁.F)) (a b : Fin M₁.F) :
    M₂.SameFaceSide (Γ.map φ.e) (φ.e a) (φ.e b) ↔ M₁.SameFaceSide Γ a b := by
  refine ⟨fun h => ?_, φ.sameFaceSide_mp Γ⟩
  have h1 := φ.symm.sameFaceSide_mp (Γ.map φ.e) h
  have hΓ : (Γ.map φ.e).map φ.symm.e = Γ := by simp [e, symm, Map.Iso.symm]
  simpa [e, symm, Map.Iso.symm, hΓ] using h1

end NodeMapIso

/-- Packaged witness for refining a list of pairwise distinct 2-terminal cells in a sphere `NodeMap`
while preserving untouched faces and `SameFaceSide` for every old cycle. -/
structure TwoPortRefinement (M : NodeMap) (cells : List Cell) (faces : Fin cells.length → Fin M.F) where
  M' : NodeMap
  hF : M.F ≤ M'.F
  refs : ∀ i : Fin cells.length, CellRefinement M' cells[i]
  valid : M'.IsValid
  euler : M'.eulerChar = 2
  lab_old : ∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z
  isNode_iff : ∀ v, M'.IsNode v ↔ M.IsNode v
  t0_old : ∀ z : Fin M.F, M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩
  t2_old : ∀ z : Fin M.F, M'.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF⟩
  sameEdge_old : ∀ a b : Fin M.F,
    M'.SameEdge ⟨a.1, Nat.lt_of_lt_of_le a.2 hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF⟩ ↔ M.SameEdge a b
  untouched : ∀ u : Fin M.F, (∀ i : Fin cells.length, ¬ M.SameFace (faces i) u) →
    (∀ v : Fin M.F, M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace u v) ∧
    (∀ z : Fin M'.F, M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ z →
      ∃ w : Fin M.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M.SameFace u w) ∧
    (∀ ω, M.AppearsAround u ω → M'.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω)
  refs_ne_untouched : ∀ i : Fin cells.length, ∀ u : Fin M.F,
    (∀ j : Fin cells.length, ¬ M.SameFace (faces j) u) →
    ¬ M'.SameFace (refs i).faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ∧
    ¬ M'.SameFace (refs i).faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩
  faces_disjoint : ∀ i j : Fin cells.length, i ≠ j →
    ¬ M'.SameFace (refs i).faceA (refs j).faceA ∧ ¬ M'.SameFace (refs i).faceA (refs j).faceB ∧
    ¬ M'.SameFace (refs i).faceB (refs j).faceA ∧ ¬ M'.SameFace (refs i).faceB (refs j).faceB
  chord_not_sameEdge_old : ∀ i : Fin cells.length, ∀ a ∈ cells[i].ports, ∀ b ∈ cells[i].ports, a ≠ b →
    ∀ z : Fin M.F, ¬ M'.SameEdge ((refs i).chord a b) ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩
  chords_disjoint : ∀ i j : Fin cells.length, i ≠ j →
    ∀ a ∈ cells[i].ports, ∀ b ∈ cells[i].ports, a ≠ b →
    ∀ a' ∈ cells[j].ports, ∀ b' ∈ cells[j].ports, a' ≠ b' →
    ¬ M'.SameEdge ((refs i).chord a b) ((refs j).chord a' b')
  sfs_old_iff : ∀ (Γ : List (Fin M.F)) (a b : Fin M.F),
    M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
      ⟨a.1, Nat.lt_of_lt_of_le a.2 hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF⟩ ↔
    M.SameFaceSide Γ a b
  sfs_face : ∀ (i : Fin cells.length) (Γ : List (Fin M.F)),
    M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
      (refs i).faceA ⟨(faces i).1, Nat.lt_of_lt_of_le (faces i).2 hF⟩ ∧
    M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
      (refs i).faceB ⟨(faces i).1, Nat.lt_of_lt_of_le (faces i).2 hF⟩

theorem exists_twoPortRefinement (cells : List Cell) {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (faces : Fin cells.length → Fin M.F)
    (hcs : ∀ i : Fin cells.length, cells[i].ports.length = 2 ∧ cells[i].ports.Nodup ∧ M.AppearsAround (faces i) cells[i].ports)
    (hdisj : ∀ i j : Fin cells.length, i ≠ j → ¬ M.SameFace (faces i) (faces j)) :
    Nonempty (TwoPortRefinement M cells faces) := by
  obtain ⟨M', hF, refs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    refineTwoPortList cells hM hχ faces hcs hdisj
  exact ⟨⟨M', hF, refs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

end

end MinorDecomp
