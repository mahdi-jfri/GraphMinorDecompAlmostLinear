module

public import MinorDecomp.Nest.BandSurface
public import MinorDecomp.Nest.CropFamily
public import MinorDecomp.Nest.CycleSplit
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Cutting a Drawn Isolated Strip to a Retained Rectangle

This file implements the *Install the rectangles* step of **Lemma 10.7** (`\label{lem:band-step}`,
Section 10) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. **`compactSubgraphSociety`:** compacts any subgraph `(V, E, Ω)` of a valid graph `G` carrying an
   vortex-free disk rendition `R` (`R.IsRenditionOn G V E Ω`, `R.IsOrdinary`) into a valid society
   `S_sub`, injective embedding `SocietyEmbed S_sub G V E Ω` with explicit inverses, and an
   vortex-free disk rendition `R_sub` of `S_sub`.
2. **`tracePathInTracedMap`:** traces a simple path `P` in `S_sub` (starting and ending at map
   nodes, avoiding `R_sub.center`) through a `TracedMap S_sub R_sub` into a simple `FlagPath` of
   boundary-arc chords with exact start, interior, and end node labels.
3. **`cutDrawnStripToRect`:** given `st : DrawnIsolatedStrip S Z m hm` (`4 ≤ m`), carves a boundary
   cycle on `st.X' ++ st.Y'` via `NodeMap.addRimCycle`, inserts a dummy 0-terminal empty center cell
   on the outer mirror face, refines all ordinary strip cells via `TracedMap.exists_tracedMap`,
   carves a fresh boundary cycle on the traced outer face, traces the rectangle cycle `Γ_rect` along
   `X'[i1..iR]`, `rails (m - 2)`, `Y'[jR..j1]`, `(rails 1).reverse`, and splits via
   `NodeMap.splitSide`. Returns `RetainedRectData`: an orientable sphere map `M_rect` with simple
   boundary face `f_rect` matching `BandSurface`'s `f_rect` verbatim, non-vortex cells covering
   `(V_rect, E_rect)`, isolation of interior vertices in `S - Z`, and full containment of every
   interior path `2 ≤ k ≤ m - 3`.
-/

namespace MinorDecomp

/-! ## 1. Compacting an subgraph with a vortex-free rendition into a valid society -/

section CompactSubgraph

/-- Compact a subgraph `(V, E, Ω)` of a valid graph `G` carrying an vortex-free disk rendition `R`
into a valid society `S_sub` with `SocietyEmbed S_sub G V E Ω`, explicit left/right inverses, and
an vortex-free disk rendition `R_sub` of `S_sub`. -/
public theorem compactSubgraphSociety {G : Graph} (_hG : G.IsValid)
    {V E : Set ℕ} {Ω : List ℕ}
    (hV_lt : ∀ v ∈ V, v < G.n)
    (hE_lt : ∀ e ∈ E, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ V ∧ (G.edge ⟨e, h⟩).2 ∈ V)
    (hΩ_nd : Ω.Nodup) (hΩ_sub : ∀ v ∈ Ω, v ∈ V)
    {R : Rendition} (hR : R.IsRenditionOn G V E Ω) (hOrd : R.IsOrdinary) :
    ∃ (S_sub : Society) (emb : SocietyEmbed S_sub G V E Ω)
      (vInv eInv : ℕ → ℕ) (R_sub : Rendition),
      S_sub.IsValid ∧
      (∀ u < S_sub.graph.n, vInv (emb.vEmb u) = u) ∧
      (∀ v ∈ V, emb.vEmb (vInv v) = v ∧ vInv v < S_sub.graph.n) ∧
      (∀ i < S_sub.graph.m, eInv (emb.eEmb i) = i) ∧
      (∀ e ∈ E, emb.eEmb (eInv e) = e ∧ eInv e < S_sub.graph.m) ∧
      R_sub.IsRendition S_sub ∧
      R_sub.IsOrdinary ∧
      (∀ c ∈ R_sub.cells, ∀ v ∈ c.verts, emb.vEmb v ∈ V) := by
  classical
  let Vf : Finset ℕ := (Finset.range G.n).filter (· ∈ V)
  let Ef : Finset ℕ := (Finset.range G.m).filter (· ∈ E)
  have hmem_Vf : ∀ v, v ∈ Vf ↔ v ∈ V := fun v => by
    simp only [Vf, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun hv => ⟨hV_lt v hv, hv⟩⟩
  have hmem_Ef : ∀ e, e ∈ Ef ↔ e ∈ E := fun e => by
    simp only [Ef, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun he => ⟨(hE_lt e he).1, he⟩⟩
  let vEmbFin : Fin Vf.card ↪o ℕ := Vf.orderEmbOfFin rfl
  let eEmbFin : Fin Ef.card ↪o ℕ := Ef.orderEmbOfFin rfl
  let vEmb : ℕ → ℕ := fun u => if hu : u < Vf.card then vEmbFin ⟨u, hu⟩ else 0
  let eEmb : ℕ → ℕ := fun i => if hi : i < Ef.card then eEmbFin ⟨i, hi⟩ else 0
  have hv_mem_V : ∀ u < Vf.card, vEmb u ∈ V := fun u hu => by
    simp only [vEmb, hu, ↓reduceDIte]
    exact (hmem_Vf _).mp (Finset.orderEmbOfFin_mem Vf rfl ⟨u, hu⟩)
  have he_mem_E : ∀ i < Ef.card, eEmb i ∈ E := fun i hi => by
    simp only [eEmb, hi, ↓reduceDIte]
    exact (hmem_Ef _).mp (Finset.orderEmbOfFin_mem Ef rfl ⟨i, hi⟩)
  have hv_surj : ∀ v ∈ V, ∃ u < Vf.card, vEmb u = v := fun v hv => by
    have hv' : v ∈ Vf := (hmem_Vf v).mpr hv
    have hmem_rg : v ∈ Set.range vEmbFin := by
      rw [Finset.range_orderEmbOfFin Vf rfl]; exact hv'
    obtain ⟨⟨u, hu⟩, rfl⟩ := hmem_rg
    exact ⟨u, hu, by simp [vEmb, hu]⟩
  have he_surj : ∀ e ∈ E, ∃ i < Ef.card, eEmb i = e := fun e he => by
    have he' : e ∈ Ef := (hmem_Ef e).mpr he
    have hmem_rg : e ∈ Set.range eEmbFin := by
      rw [Finset.range_orderEmbOfFin Ef rfl]; exact he'
    obtain ⟨⟨i, hi⟩, rfl⟩ := hmem_rg
    exact ⟨i, hi, by simp [eEmb, hi]⟩
  have hv_inj : Set.InjOn vEmb {u | u < Vf.card} := by
    intro a ha b hb hab
    simp only [vEmb, Set.mem_ofPred_eq] at ha hb hab
    simp only [ha, hb, ↓reduceDIte] at hab
    exact congrArg Fin.val (vEmbFin.injective hab)
  have he_inj : Set.InjOn eEmb {i | i < Ef.card} := by
    intro a ha b hb hab
    simp only [eEmb, Set.mem_ofPred_eq] at ha hb hab
    simp only [ha, hb, ↓reduceDIte] at hab
    exact congrArg Fin.val (eEmbFin.injective hab)
  let vInv : ℕ → ℕ := fun v => if hv : v ∈ V then (hv_surj v hv).choose else 0
  let eInv : ℕ → ℕ := fun e => if he : e ∈ E then (he_surj e he).choose else 0
  have hv_right : ∀ v ∈ V, vEmb (vInv v) = v ∧ vInv v < Vf.card := fun v hv => by
    simp only [vInv, hv, ↓reduceDIte]
    exact ⟨(hv_surj v hv).choose_spec.2, (hv_surj v hv).choose_spec.1⟩
  have he_right : ∀ e ∈ E, eEmb (eInv e) = e ∧ eInv e < Ef.card := fun e he => by
    simp only [eInv, he, ↓reduceDIte]
    exact ⟨(he_surj e he).choose_spec.2, (he_surj e he).choose_spec.1⟩
  have hv_left : ∀ u < Vf.card, vInv (vEmb u) = u := fun u hu => by
    have h1 := hv_right (vEmb u) (hv_mem_V u hu)
    exact hv_inj h1.2 hu h1.1
  have he_left : ∀ i < Ef.card, eInv (eEmb i) = i := fun i hi => by
    have h1 := he_right (eEmb i) (he_mem_E i hi)
    exact he_inj h1.2 hi h1.1
  let G_sub : Graph :=
    { n := Vf.card
      edges := List.ofFn fun i : Fin Ef.card =>
        let e0 := eEmb i.1
        have he0 : e0 ∈ E := he_mem_E i.1 i.2
        let p := G.edge ⟨e0, (hE_lt e0 he0).1⟩
        (vInv p.1, vInv p.2) }
  have hGm : G_sub.m = Ef.card := List.length_ofFn
  let S_sub : Society := ⟨G_sub, Ω.map vInv⟩
  have hS_sub : S_sub.IsValid := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [S_sub, G_sub, List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      have he0 := hE_lt (eEmb i.1) (he_mem_E i.1 i.2)
      exact ⟨(hv_right _ he0.2.1).2, (hv_right _ he0.2.2).2⟩
    · refine hΩ_nd.map_on fun a ha b hb hab => ?_
      have h1 := (hv_right a (hΩ_sub a ha)).1
      have h2 := (hv_right b (hΩ_sub b hb)).1
      rw [← h1, ← h2, hab]
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact (hv_right v (hΩ_sub v hv)).2
  let emb : SocietyEmbed S_sub G V E Ω :=
    { vEmb := vEmb
      eEmb := eEmb
      hv_inj := hv_inj
      hv_img := fun v => ⟨hv_surj v, fun ⟨u, hu, heq⟩ => heq ▸ hv_mem_V u hu⟩
      hv_lt := fun u hu => hV_lt (vEmb u) (hv_mem_V u hu)
      he_inj := fun a ha b hb hab => he_inj (hGm ▸ ha) (hGm ▸ hb) hab
      he_img := fun e => ⟨fun he => let ⟨i, hi, heq⟩ := he_surj e he; ⟨i, hGm.symm ▸ hi, heq⟩,
        fun ⟨i, hi, heq⟩ => heq ▸ he_mem_E i (hGm ▸ hi)⟩
      he_lt := fun i hi => (hE_lt (eEmb i) (he_mem_E i (hGm ▸ hi))).1
      he_ends := fun i hi => by
        have hi' : i < Ef.card := hGm ▸ hi
        have he0 := hE_lt (eEmb i) (he_mem_E i hi')
        have hedge : S_sub.graph.edge ⟨i, hi⟩ =
            (vInv (G.edge ⟨eEmb i, he0.1⟩).1, vInv (G.edge ⟨eEmb i, he0.1⟩).2) := by
          simp only [S_sub, G_sub, Graph.edge, List.getElem_ofFn]
        rw [hedge]
        exact Prod.ext (hv_right _ he0.2.1).1.symm (hv_right _ he0.2.2).1.symm
      hsites := by
        dsimp only [S_sub]
        rw [List.map_map]
        apply List.ext_getElem (by simp)
        intro k hk1 hk2
        simp only [List.getElem_map, Function.comp_apply]
        exact (hv_right (Ω[k]'hk2) (hΩ_sub _ (List.getElem_mem hk2))).1 }
  let R_sub : Rendition := R.relabel vInv eInv
  have hR_sub_val : R_sub.map.IsValid := by
    refine ⟨hR.1.1, fun z => ⟨by simp [R_sub, Rendition.relabel, (hR.1.2.1 z).1],
      by simp [R_sub, Rendition.relabel, (hR.1.2.1 z).2]⟩, fun a b u ha hb => ?_⟩
    simp only [R_sub, Rendition.relabel, Option.map_eq_some_iff] at ha hb
    obtain ⟨va, hva, rfl⟩ := ha
    obtain ⟨vb, hvb, heq⟩ := hb
    have hveq : va = vb := by
      have h1 := (hv_right va (hR.2.2.1 va ⟨a, hva⟩)).1
      have h2 := (hv_right vb (hR.2.2.1 vb ⟨b, hvb⟩)).1
      rw [← h1, ← h2, heq]
    exact hR.1.2.2 a b va hva (hveq ▸ hvb)
  have hR_sub_node : ∀ u, R_sub.map.IsNode u ↔ ∃ v, R.map.IsNode v ∧ vInv v = u := fun u => by
    constructor
    · rintro ⟨z, hz⟩
      simp only [R_sub, Rendition.relabel, Option.map_eq_some_iff] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact ⟨v, ⟨z, hv⟩, rfl⟩
    · rintro ⟨v, ⟨z, hz⟩, rfl⟩
      exact ⟨z, by simp [R_sub, Rendition.relabel, hz]⟩
  have hR_sub_app : ∀ (f : Fin R.map.F) (ω : List ℕ), R.map.AppearsAround f ω →
      R_sub.map.AppearsAround f (ω.map vInv) := by
    intro f ω ⟨r, hsf, pos, hsm, hlt, hlab⟩
    refine ⟨r, hsf, fun i => pos ⟨i.1, by simpa using i.2⟩,
      fun a b hab => hsm (Fin.mk_lt_mk.mpr hab), fun i => hlt ⟨i.1, by simpa using i.2⟩, fun i => ?_⟩
    have hi : i.1 < ω.length := by simpa using i.2
    simp only [Fin.getElem_fin, R_sub, Rendition.relabel]
    rw [List.getElem_map]
    exact congrArg (Option.map vInv) (hlab ⟨i.1, hi⟩)
  have hR_sub : R_sub.IsRendition S_sub := by
    refine ⟨hR_sub_val, hR.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := (hR_sub_node u).mp hu
      exact (hv_right v (hR.2.2.1 v hv)).2
    · obtain ⟨ho, happ⟩ := hR.2.2.2.1
      exact ⟨ho, hR_sub_app ⟨R.outer, ho⟩ Ω happ⟩
    · intro c' hc'
      simp only [R_sub, Rendition.relabel, List.mem_map] at hc'
      obtain ⟨c, hc, rfl⟩ := hc'
      obtain ⟨hnd, hpv, hvV, hcf, happ⟩ := hR.2.2.2.2.1 c hc
      refine ⟨hnd.map_on fun a ha b hb hab => ?_, fun u hu => ?_, fun u hu => ?_,
        hcf, hR_sub_app ⟨c.face, hcf⟩ c.ports happ⟩
      · have h1 := (hv_right a (hvV a (hpv a ha))).1
        have h2 := (hv_right b (hvV b (hpv b hb))).1
        rw [← h1, ← h2, hab]
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; exact List.mem_map_of_mem (hpv v hv)
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; exact (hv_right v (hvV v hv)).2
    · intro c' hc' hcf ho
      simp only [R_sub, Rendition.relabel, List.mem_map] at hc'
      obtain ⟨c, hc, rfl⟩ := hc'
      exact hR.2.2.2.2.2.1 c hc hcf ho
    · intro i j hij hi hj
      have hi' : i.1 < R.cells.length := by simpa [R_sub, Rendition.relabel] using i.2
      have hj' : j.1 < R.cells.length := by simpa [R_sub, Rendition.relabel] using j.2
      have hfi : R_sub.cells[i].face = R.cells[i.1].face := by
        change (R_sub.cells[i.1]'i.2).face = _; simp [R_sub, Rendition.relabel]
      have hfj : R_sub.cells[j].face = R.cells[j.1].face := by
        change (R_sub.cells[j.1]'j.2).face = _; simp [R_sub, Rendition.relabel]
      have hsub := hR.2.2.2.2.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        (hfi ▸ hi) (hfj ▸ hj)
      have h1 : (⟨R_sub.cells[i].face, hi⟩ : Fin R.map.F) = ⟨R.cells[i.1].face, hfi ▸ hi⟩ := Fin.ext hfi
      have h2 : (⟨R_sub.cells[j].face, hj⟩ : Fin R.map.F) = ⟨R.cells[j.1].face, hfj ▸ hj⟩ := Fin.ext hfj
      change ¬ R.map.SameFace ⟨R_sub.cells[i].face, hi⟩ ⟨R_sub.cells[j].face, hj⟩
      rw [h1, h2]; exact hsub
    · intro c' hc' j' hj'
      simp only [R_sub, Rendition.relabel, List.mem_map] at hc'
      obtain ⟨c, hc, rfl⟩ := hc'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj'
      obtain ⟨hlt, heE, hu, hv⟩ := hR.2.2.2.2.2.2.2.1 c hc e he
      have hlt' : eInv e < S_sub.graph.m := hGm.symm ▸ (he_right e heE).2
      refine ⟨hlt', ?_, ?_⟩
      · have hedge := emb.he_ends (eInv e) hlt'
        have hfin : (⟨eEmb (eInv e), emb.he_lt (eInv e) hlt'⟩ : Fin G.m) = ⟨e, hlt⟩ :=
          Fin.ext (he_right e heE).1
        rw [hfin] at hedge
        have h1 : (G.edge ⟨e, hlt⟩).1 = vEmb (S_sub.graph.edge ⟨eInv e, hlt'⟩).1 := congrArg Prod.fst hedge
        have hlt1 : (S_sub.graph.edge ⟨eInv e, hlt'⟩).1 < S_sub.graph.n :=
          (hS_sub.1 _ (List.getElem_mem hlt')).1
        have heq1 : (S_sub.graph.edge ⟨eInv e, hlt'⟩).1 = vInv (G.edge ⟨e, hlt⟩).1 := by
          rw [h1, hv_left _ hlt1]
        rw [heq1]; exact List.mem_map_of_mem hu
      · have hedge := emb.he_ends (eInv e) hlt'
        have hfin : (⟨eEmb (eInv e), emb.he_lt (eInv e) hlt'⟩ : Fin G.m) = ⟨e, hlt⟩ :=
          Fin.ext (he_right e heE).1
        rw [hfin] at hedge
        have h2 : (G.edge ⟨e, hlt⟩).2 = vEmb (S_sub.graph.edge ⟨eInv e, hlt'⟩).2 := congrArg Prod.snd hedge
        have hlt2 : (S_sub.graph.edge ⟨eInv e, hlt'⟩).2 < S_sub.graph.n :=
          (hS_sub.1 _ (List.getElem_mem hlt')).2
        have heq2 : (S_sub.graph.edge ⟨eInv e, hlt'⟩).2 = vInv (G.edge ⟨e, hlt⟩).2 := by
          rw [h2, hv_left _ hlt2]
        rw [heq2]; exact List.mem_map_of_mem hv
    · intro j' hj'
      have hjE : eEmb j' ∈ E := he_mem_E j' (hGm ▸ hj')
      obtain ⟨i, hi_mem, hi_uniq⟩ := hR.2.2.2.2.2.2.2.2.1 (eEmb j') hjE
      refine ⟨⟨i.1, by simp [R_sub, Rendition.relabel, i.2]⟩, ?_, ?_⟩
      · simp only [Fin.getElem_fin, R_sub, Rendition.relabel, List.getElem_map]
        exact List.mem_map.mpr ⟨eEmb j', hi_mem, he_left j' (hGm ▸ hj')⟩
      · intro i' hi'
        have hi'_lt : i'.1 < R.cells.length := by simpa [R_sub, Rendition.relabel] using i'.2
        change j' ∈ (R_sub.cells[i'.1]'i'.2).edges at hi'
        simp only [R_sub, Rendition.relabel, List.getElem_map, List.mem_map] at hi'
        obtain ⟨e, he_in, he_eq⟩ := hi'
        have heE := (hR.2.2.2.2.2.2.2.1 R.cells[i'.1] (List.getElem_mem hi'_lt) e he_in).2.1
        have he_orig : e = eEmb j' := by
          rw [← (he_right e heE).1, he_eq]
        have heq := hi_uniq ⟨i'.1, hi'_lt⟩ (he_orig ▸ he_in)
        exact Fin.ext (congrArg (fun x : Fin R.cells.length => x.1) heq)
    · intro u hu
      have hvV : vEmb u ∈ V := hv_mem_V u hu
      rcases hR.2.2.2.2.2.2.2.2.2.1 (vEmb u) hvV with hnode | ⟨c, hc, hvc⟩
      · exact Or.inl ((hR_sub_node u).mpr ⟨vEmb u, hnode, hv_left u hu⟩)
      · right
        exact ⟨{ ports := c.ports.map vInv, verts := c.verts.map vInv, edges := c.edges.map eInv, face := c.face },
          List.mem_map.mpr ⟨c, hc, rfl⟩, List.mem_map.mpr ⟨vEmb u, hvc, hv_left u hu⟩⟩
    · intro c' hc' u hu hnode
      simp only [R_sub, Rendition.relabel, List.mem_map] at hc'
      obtain ⟨c, hc, rfl⟩ := hc'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      obtain ⟨w, hw_node, hw_eq⟩ := (hR_sub_node (vInv v)).mp hnode
      have hvw : v = w := by
        have h1 := (hv_right v ((hR.2.2.2.2.1 c hc).2.2.1 v hv)).1
        have h2 := (hv_right w (hR.2.2.1 w hw_node)).1
        rw [← h1, ← h2, hw_eq]
      exact List.mem_map_of_mem (hR.2.2.2.2.2.2.2.2.2.2.1 c hc v hv (hvw ▸ hw_node))
    · intro i j hij u hui huj
      have hi' : i.1 < R.cells.length := by simpa [R_sub, Rendition.relabel] using i.2
      have hj' : j.1 < R.cells.length := by simpa [R_sub, Rendition.relabel] using j.2
      change u ∈ (R_sub.cells[i.1]'i.2).verts at hui
      change u ∈ (R_sub.cells[j.1]'j.2).verts at huj
      simp only [R_sub, Rendition.relabel, List.getElem_map, List.mem_map] at hui huj
      obtain ⟨vi, hvi, rfl⟩ := hui
      obtain ⟨vj, hvj, hveq⟩ := huj
      have hvij : vi = vj := by
        have h1 := (hv_right vi ((hR.2.2.2.2.1 _ (List.getElem_mem hi')).2.2.1 vi hvi)).1
        have h2 := (hv_right vj ((hR.2.2.2.2.1 _ (List.getElem_mem hj')).2.2.1 vj hvj)).1
        rw [← h1, ← h2, hveq]
      have hnode := hR.2.2.2.2.2.2.2.2.2.2.2 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩
        (fun h => hij (Fin.ext (Fin.mk.inj h))) vi hvi (hvij ▸ hvj)
      exact (hR_sub_node _).mpr ⟨vi, hnode, rfl⟩
  have hR_sub_ord : R_sub.IsOrdinary := by
    intro c' hc'
    simp only [R_sub, Rendition.relabel, List.mem_map] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    simpa using hOrd c hc
  exact ⟨S_sub, emb, vInv, eInv, R_sub, hS_sub, hv_left, hv_right,
    fun i hi => he_left i (hGm ▸ hi), fun e he => ⟨(he_right e he).1, hGm.symm ▸ (he_right e he).2⟩,
    hR_sub, hR_sub_ord, fun c' hc' u hu => by
      simp only [R_sub, Rendition.relabel, List.mem_map] at hc'
      obtain ⟨c, hc, rfl⟩ := hc'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hvV := (hR.2.2.2.2.1 c hc).2.2.1 v hv
      dsimp only [emb]; rw [(hv_right v hvV).1]; exact hvV⟩

end CompactSubgraph

/-! ## 2. Tracing a simple path through a `TracedMap` -/

section TracePath

/-- Trace a simple path `P` in `S` (starting and ending at nodes of `R.map`, with `2 ≤ P.verts.length`
and avoiding `R.center`) through `T : TracedMap S R`: returns the list `Φ` of boundary-arc chord
flags together with its node-label list `nds`, such that:
* `Φ` is a simple `FlagPath` from `P.first` to `P.last`,
* `Φ.map T.map.lab = nds.dropLast.map some`, `nds.head? = some P.first`, `nds.getLast? = some P.last`,
* `nds.Nodup`, `∀ v ∈ nds, v ∈ P.verts ∧ T.map.IsNode v`, and conversely every node of `T.map`
  on `P` lies in `nds` (in exact path order),
* every chord in `Φ` comes from an non-vortex cell containing an edge of `P`! -/
public theorem tracePathInTracedMap {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_len : 2 ≤ P.verts.length)
    (hfirst_node : R.map.IsNode P.first) (hlast_node : R.map.IsNode P.last)
    (hno_center : ∀ e ∈ P.edges, e ∉ (R.cells[R.center]'hCyl.1).edges) :
    ∃ (Φ : List (Fin T.map.F)) (nds : List ℕ) (_hΦ_pos : 0 < Φ.length)
      (hnds_len : nds.length = Φ.length + 1),
      nds.Nodup ∧
      nds.head? = some P.first ∧
      nds.getLast? = some P.last ∧
      (∀ v, v ∈ nds ↔ v ∈ P.verts ∧ R.map.IsNode v) ∧
      (∀ k : Fin Φ.length,
        T.map.lab Φ[k] = some (nds[k.1]'(by omega)) ∧
        T.map.lab (T.map.t0 Φ[k]) = some (nds[k.1 + 1]'(by omega)) ∧
        ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
          (∃ e ∈ P.edges, e ∈ R.cells[i].edges) ∧
          nds[k.1]'(by omega) ∈ R.cells[i].ports ∧
          nds[k.1 + 1]'(by omega) ∈ R.cells[i].ports ∧
          Φ[k] = (T.cellData i hi).chord (nds[k.1]'(by omega)) (nds[k.1 + 1]'(by omega))) := by
  classical
  let nodeIdxs : List (Fin P.verts.length) :=
    (List.finRange P.verts.length).filter fun idx => decide (R.map.IsNode P.verts[idx])
  have hnd_idxs : nodeIdxs.Nodup := (List.nodup_finRange _).filter _
  have hmem_idx : ∀ idx : Fin P.verts.length, idx ∈ nodeIdxs ↔ R.map.IsNode P.verts[idx] := fun idx => by
    simp [nodeIdxs]
  have h0_mem : (⟨0, by omega⟩ : Fin P.verts.length) ∈ nodeIdxs := by
    rw [hmem_idx]
    have hf : P.verts[0]'(by omega) = P.first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    exact hf.symm ▸ hfirst_node
  have hlast_mem : (⟨P.verts.length - 1, by omega⟩ : Fin P.verts.length) ∈ nodeIdxs := by
    rw [hmem_idx]
    have hl : P.verts[P.verts.length - 1]'(by omega) = P.last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    exact hl.symm ▸ hlast_node
  -- `nodeIdxs` is strictly sorted (since `finRange` is strictly sorted):
  have hsorted : ∀ a b : Fin nodeIdxs.length, a < b → nodeIdxs[a] < nodeIdxs[b] := by
    have hsub : nodeIdxs.Sublist (List.finRange P.verts.length) := List.filter_sublist
    have hpw : (List.finRange P.verts.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij; simp [hij]
    have hpw_n := hpw.sublist hsub
    rw [List.pairwise_iff_getElem] at hpw_n
    intro a b hab; exact hpw_n a.1 b.1 a.2 b.2 hab
  have hlen2 : 2 ≤ nodeIdxs.length := by
    have hne : (⟨0, by omega⟩ : Fin P.verts.length) ≠ ⟨P.verts.length - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    obtain ⟨a, ha, hga⟩ := List.mem_iff_getElem.mp h0_mem
    obtain ⟨b, hb, hgb⟩ := List.mem_iff_getElem.mp hlast_mem
    have hab : a ≠ b := fun h => hne (hga.symm.trans ((by subst h; rfl : nodeIdxs[a]'ha = nodeIdxs[b]'hb).trans hgb))
    omega
  have hhead_idx : nodeIdxs[0]'(by omega) = ⟨0, by omega⟩ := by
    obtain ⟨a, ha, hga⟩ := List.mem_iff_getElem.mp h0_mem
    by_cases ha0 : a = 0
    · subst ha0; exact hga
    · have hlt := hsorted ⟨0, by omega⟩ ⟨a, ha⟩ (Fin.mk_lt_mk.mpr (by omega))
      simp only [Fin.getElem_fin, hga] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
  have hlast_idx : nodeIdxs[nodeIdxs.length - 1]'(by omega) = ⟨P.verts.length - 1, by omega⟩ := by
    obtain ⟨b, hb, hgb⟩ := List.mem_iff_getElem.mp hlast_mem
    by_cases hbl : b = nodeIdxs.length - 1
    · subst hbl; exact hgb
    · have hlt := hsorted ⟨b, hb⟩ ⟨nodeIdxs.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      simp only [Fin.getElem_fin, hgb] at hlt
      have hlt2 := (nodeIdxs[nodeIdxs.length - 1]'(by omega)).2
      exact absurd hlt (by intro h; change P.verts.length - 1 < _ at h; omega)
  -- Between consecutive indices `nodeIdxs[k]` and `nodeIdxs[k+1]`, ALL edges lie in ONE non-vortex
  -- cell!
  have hseg_cell : ∀ k : Fin (nodeIdxs.length - 1),
      let a := nodeIdxs[k.1]'(by omega)
      let b := nodeIdxs[k.1 + 1]'(by omega)
      ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
        (∃ e ∈ P.edges, e ∈ R.cells[i].edges) ∧
        P.verts[a] ∈ R.cells[i].ports ∧ P.verts[b] ∈ R.cells[i].ports := by
    intro k
    let a := nodeIdxs[k.1]'(by omega)
    let b := nodeIdxs[k.1 + 1]'(by omega)
    have hab : a < b := hsorted ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hEL := hP.2.2.1
    have hea_lt : a.1 < P.edges.length := by omega
    obtain ⟨helt_a, _, hJa⟩ := hP.2.2.2.2 ⟨a.1, hea_lt⟩
    let i := Rendition.cellOfEdge hR helt_a
    have hi_mem : P.edges[a.1]'hea_lt ∈ R.cells[i].edges := Rendition.cellOfEdge_mem hR helt_a
    have hi_ne : i.1 ≠ R.center := fun hctr => by
      have hcell_eq : R.cells[i] = R.cells[R.center]'hCyl.1 := by
        simp only [Fin.getElem_fin]; congr 1
      exact hno_center _ (List.getElem_mem hea_lt) (hcell_eq ▸ hi_mem)
    -- Every edge `P.edges[t]` for `a ≤ t < b` belongs to the SAME cell `i` (since interior vertices aren't nodes)!
    have hall_i : ∀ t (ht : t < P.edges.length), a.1 ≤ t → t < b.1 → P.edges[t]'ht ∈ R.cells[i].edges := by
      intro t
      induction t with
      | zero =>
        intro ht h1 _
        have ha0 : a.1 = 0 := by omega
        have heq : P.edges[0]'ht = P.edges[a.1]'hea_lt := by congr 1; exact ha0.symm
        rw [heq]; exact hi_mem
      | succ t ih =>
        intro ht h1 h2
        by_cases hbase : t + 1 = a.1
        · have heq : P.edges[t + 1]'ht = P.edges[a.1]'hea_lt := by congr 1
          rw [heq]; exact hi_mem
        · have hprev := ih (by omega) (by omega) (by omega)
          have ht1_lt : t + 1 < P.verts.length := by omega
          have hnot_node : ¬ R.map.IsNode (P.verts[t + 1]'ht1_lt) := by
            intro hnd_v
            have hm : (⟨t + 1, ht1_lt⟩ : Fin P.verts.length) ∈ nodeIdxs := (hmem_idx _).mpr hnd_v
            obtain ⟨c, hc, hgc⟩ := List.mem_iff_getElem.mp hm
            by_cases hck : c ≤ k.1
            · rcases lt_or_eq_of_le hck with hlt | rfl
              · have := hsorted ⟨c, hc⟩ ⟨k.1, by omega⟩ hlt
                simp only [Fin.getElem_fin, hgc] at this; change t + 1 < a.1 at this; omega
              · have := congrArg Fin.val hgc; change a.1 = t + 1 at this; omega
            · have hk1c : k.1 + 1 ≤ c := by omega
              rcases lt_or_eq_of_le hk1c with hlt | rfl
              · have := hsorted ⟨k.1 + 1, by omega⟩ ⟨c, hc⟩ hlt
                simp only [Fin.getElem_fin, hgc] at this; change b.1 < t + 1 at this; omega
              · have := congrArg Fin.val hgc; change b.1 = t + 1 at this; omega
          obtain ⟨hlt_t1, _, hJ_t1⟩ := hP.2.2.2.2 ⟨t + 1, ht⟩
          obtain ⟨hlt_t, _, hJ_t⟩ := hP.2.2.2.2 ⟨t, by omega⟩
          rw [List.getD_eq_getElem _ _ (by omega : t < P.verts.length),
              List.getD_eq_getElem _ _ ht1_lt] at hJ_t
          rw [List.getD_eq_getElem _ _ ht1_lt,
              List.getD_eq_getElem _ _ (by omega : t + 1 + 1 < P.verts.length)] at hJ_t1
          have hv_in_i : P.verts[t + 1]'ht1_lt ∈ R.cells[i].verts := by
            obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hprev
            rcases hJ_t with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm ▸ hv2
            · exact h1.symm ▸ hv1
          let j := Rendition.cellOfEdge hR hlt_t1
          have hj_mem : P.edges[t + 1]'ht ∈ R.cells[j].edges := Rendition.cellOfEdge_mem hR hlt_t1
          have hv_in_j : P.verts[t + 1]'ht1_lt ∈ R.cells[j].verts := by
            obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem j.2) hj_mem
            rcases hJ_t1 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1.symm ▸ hv1
            · exact h2.symm ▸ hv2
          have hij : i = j := by
            by_contra hne
            exact hnot_node (hR.shared_vert_is_node hne hv_in_i hv_in_j)
          have hce : R.cells[i].edges = R.cells[j].edges := congrArg (fun x => R.cells[x].edges) hij
          rw [hce]; exact hj_mem
    -- Endpoints `P.verts[a]` and `P.verts[b]` lie in `R.cells[i].verts` and are nodes, hence
    -- terminals!
    have hva_in : P.verts[a] ∈ R.cells[i].verts := by
      obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hi_mem
      rw [List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ (by omega : a.1 + 1 < P.verts.length)] at hJa
      rcases hJa with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1.symm ▸ hv1
      · exact h2.symm ▸ hv2
    have hvb_in : P.verts[b] ∈ R.cells[i].verts := by
      have heb_lt : b.1 - 1 < P.edges.length := by omega
      have hbm : P.edges[b.1 - 1]'heb_lt ∈ R.cells[i].edges := hall_i (b.1 - 1) heb_lt (by omega) (by omega)
      obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hbm
      obtain ⟨_, _, hJb⟩ := hP.2.2.2.2 ⟨b.1 - 1, heb_lt⟩
      rw [List.getD_eq_getElem _ _ (by omega : b.1 - 1 < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : b.1 - 1 + 1 < P.verts.length)] at hJb
      have hidx : P.verts[b.1 - 1 + 1]'(by omega) = P.verts[b] := by congr 1; omega
      rw [hidx] at hJb
      rcases hJb with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2.symm ▸ hv2
      · exact h1.symm ▸ hv1
    have hva_node : R.map.IsNode P.verts[a] := (hmem_idx a).mp (List.getElem_mem _)
    have hvb_node : R.map.IsNode P.verts[b] := (hmem_idx b).mp (List.getElem_mem _)
    exact ⟨i, hi_ne, ⟨P.edges[a.1]'hea_lt, List.getElem_mem hea_lt, hi_mem⟩,
      hR.node_in_cell_is_port (List.getElem_mem i.2) hva_in hva_node,
      hR.node_in_cell_is_port (List.getElem_mem i.2) hvb_in hvb_node⟩
  let nds : List ℕ := nodeIdxs.map fun idx => P.verts[idx]
  let segCell (k : Fin (nodeIdxs.length - 1)) : Fin R.cells.length := (hseg_cell k).choose
  let segNe (k : Fin (nodeIdxs.length - 1)) : (segCell k).1 ≠ R.center := (hseg_cell k).choose_spec.choose
  let Φ : List (Fin T.map.F) := List.ofFn fun k : Fin (nodeIdxs.length - 1) =>
    (T.cellData (segCell k) (segNe k)).chord P.verts[nodeIdxs[k.1]'(by omega)] P.verts[nodeIdxs[k.1 + 1]'(by omega)]
  have hΦ_len : Φ.length = nodeIdxs.length - 1 := List.length_ofFn
  have hnds_len : nds.length = nodeIdxs.length := List.length_map _
  have hnds_nd : nds.Nodup := by
    refine hnd_idxs.map_on fun a _ b _ hab => ?_
    exact Fin.ext ((List.Nodup.getElem_inj_iff hP.2.1).mp hab)
  have hnds_head : nds.head? = some P.first := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < nds.length)]
    simp only [nds, List.getElem_map, hhead_idx]
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  have hnds_last : nds.getLast? = some P.last := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : nds.length - 1 < nds.length)]
    simp only [nds, List.length_map, List.getElem_map, hlast_idx]
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨Φ, nds, by omega, by omega, hnds_nd, hnds_head, hnds_last, ?_, ?_⟩
  · intro v
    simp only [nds, List.mem_map]
    constructor
    · rintro ⟨idx, hidx, rfl⟩; exact ⟨List.getElem_mem idx.2, (hmem_idx idx).mp hidx⟩
    · rintro ⟨hvP, hvN⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvP
      exact ⟨⟨j, hj⟩, (hmem_idx ⟨j, hj⟩).mpr hvN, rfl⟩
  · intro k
    have hk_lt : k.1 < nodeIdxs.length - 1 := hΦ_len ▸ k.2
    let k' : Fin (nodeIdxs.length - 1) := ⟨k.1, hk_lt⟩
    have hsp := (hseg_cell k').choose_spec.choose_spec
    have hne_ab : P.verts[nodeIdxs[k.1]'(by omega)] ≠ P.verts[nodeIdxs[k.1 + 1]'(by omega)] := by
      have hlt := hsorted ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      intro heq
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq
      exact absurd (Fin.ext this) (ne_of_lt hlt)
    have hlab := (T.cellData (segCell k') (segNe k')).chord_lab _ hsp.2.1 _ hsp.2.2 hne_ab
    have hΦk : Φ[k] = (T.cellData (segCell k') (segNe k')).chord
        P.verts[nodeIdxs[k.1]'(by omega)] P.verts[nodeIdxs[k.1 + 1]'(by omega)] := by
      change (List.ofFn _)[k.1]'k.2 = _
      rw [List.getElem_ofFn]
    have hnd_k : nds[k.1]'(by omega) = P.verts[nodeIdxs[k.1]'(by omega)] := by simp [nds]
    have hnd_k1 : nds[k.1 + 1]'(by omega) = P.verts[nodeIdxs[k.1 + 1]'(by omega)] := by simp [nds]
    exact ⟨by rw [hΦk, hnd_k]; exact hlab.1,
      by rw [hΦk, hnd_k1]; exact hlab.2,
      segCell k', segNe k', hsp.1,
      by rw [hnd_k]; exact hsp.2.1,
      by rw [hnd_k1]; exact hsp.2.2,
      by rw [hΦk, hnd_k, hnd_k1]⟩

end TracePath

/-! ## 3. Cutting a `DrawnIsolatedStrip` to a retained rectangle -/

section CutStrip

@[expose] public section

/-- A retained rectangle cut from a `DrawnIsolatedStrip S Z m hm` (`4 ≤ m`) along paths `1` and
`m - 2` (Lemma 10.7, *Install the rectangles*). -/
structure RetainedRectData (S : Society) (Z : Finset ℕ) (m : ℕ) (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by omega)) where
  x1 : ℕ
  xR : ℕ
  yR : ℕ
  y1 : ℕ
  inX : List ℕ
  inR : List ℕ
  inY : List ℕ
  inL : List ℕ
  hx1 : x1 = (st.rails ⟨1, by omega⟩).first
  hxR : xR = (st.rails ⟨m - 2, by omega⟩).first
  hyR : yR = (st.rails ⟨m - 2, by omega⟩).last
  hy1 : y1 = (st.rails ⟨1, by omega⟩).last
  hnd_bdry : ([x1] ++ inX ++ [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL).Nodup
  hX_sub : ∀ v ∈ inX, v ∈ st.X'
  hY_sub : ∀ v ∈ inY, v ∈ st.Y'
  hR_sub : ∀ v ∈ inR, v ∈ (st.rails ⟨m - 2, by omega⟩).inner
  hL_sub : ∀ v ∈ inL, v ∈ (st.rails ⟨1, by omega⟩).inner
  hX_slice : Wall.subSlice st.X' (st.X'.idxOf x1) (st.X'.idxOf xR) = [x1] ++ inX ++ [xR]
  hY_slice : Wall.subSlice st.Y' (st.Y'.idxOf yR) (st.Y'.idxOf y1) = [yR] ++ inY ++ [y1]
  M_rect : NodeMap
  f_rect : Fin M_rect.F
  rectCells : List Cell
  V_rect : Set ℕ
  E_rect : Set ℕ
  hvalid : M_rect.IsValid
  hchi : M_rect.eulerChar = 2
  hori : M_rect.IsOrientable
  hf_simple : M_rect.IsSimpleFace f_rect
  hf_labs : M_rect.faceLabs f_rect =
    ([x1] ++ inX ++ [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL).map some
  hnodes_sub : ∀ v, M_rect.IsNode v → v ∈ V_rect
  hV_sub_st : V_rect ⊆ st.V_st
  hE_sub_st : E_rect ⊆ st.E_st
  hV_miss_r0 : ∀ v ∈ V_rect, v ∉ (st.rails ⟨0, by omega⟩).verts
  hV_miss_rm : ∀ v ∈ V_rect, v ∉ (st.rails ⟨m - 1, by omega⟩).verts
  hV_sites : ∀ v ∈ V_rect, v ∈ S.sites → v ∈ [x1] ++ inX ++ [xR] ++ [yR] ++ inY ++ [y1]
  hcells_ord : ∀ c ∈ rectCells, c.ports.length ≤ 3
  hcells_props : ∀ c ∈ rectCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
    (∀ v ∈ c.verts, v ∈ V_rect) ∧
    ∃ h : c.face < M_rect.F, M_rect.AppearsAround ⟨c.face, h⟩ c.ports ∧
      ¬ M_rect.SameFace ⟨c.face, h⟩ f_rect
  hcells_disj : ∀ i j : Fin rectCells.length, i ≠ j →
    ∀ (hi : rectCells[i].face < M_rect.F) (hj : rectCells[j].face < M_rect.F),
      ¬ M_rect.SameFace ⟨rectCells[i].face, hi⟩ ⟨rectCells[j].face, hj⟩
  hcells_edges : ∀ c ∈ rectCells, ∀ e ∈ c.edges,
    ∃ h : e < S.graph.m, e ∈ E_rect ∧
      (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts
  hcells_cov : ∀ e ∈ E_rect,
    ∃ i : Fin rectCells.length, e ∈ rectCells[i].edges ∧
      ∀ i' : Fin rectCells.length, e ∈ rectCells[i'].edges → i' = i
  hcells_verts : ∀ v ∈ V_rect, M_rect.IsNode v ∨ ∃ c ∈ rectCells, v ∈ c.verts
  hcells_node_port : ∀ c ∈ rectCells, ∀ v ∈ c.verts, M_rect.IsNode v → v ∈ c.ports
  hcells_shared : ∀ i j : Fin rectCells.length, i ≠ j →
    ∀ v ∈ rectCells[i].verts, v ∈ rectCells[j].verts → M_rect.IsNode v
  /-- Every surviving edge of `S - Z` incident to a vertex of `V_rect` off the two long path sides
  belongs to `E_rect` with both ends in `V_rect` (Lemma 10.7). -/
  hisolated : ∀ (j : Fin S.graph.m) (u v : ℕ),
    Joins (S.graph.edge j) u v → u ∉ Z → v ∉ Z →
    u ∈ V_rect → u ∉ ([x1] ++ [xR] ++ inR ++ [yR] ++ [y1] ++ inL) →
    v ∈ V_rect ∧ j.1 ∈ E_rect
  /-- Every interior path `2 ≤ k ≤ m - 3` lies completely in `(V_rect, E_rect)`. -/
  hrails_V : ∀ k : Fin m, 2 ≤ k.1 → k.1 ≤ m - 3 → ∀ v ∈ (st.rails k).verts, v ∈ V_rect
  hrails_E : ∀ k : Fin m, 2 ≤ k.1 → k.1 ≤ m - 3 → ∀ e ∈ (st.rails k).edges, e ∈ E_rect

end

public section

end

/-- Helper: in a closed map `M`, if `C` is a simple cycle of length `≥ 3` with pairwise distinct
start vertices and consecutive vertices matching, then its edges are automatically pairwise distinct. -/
private lemma isCycle_of_distinct_verts {M : Map} (hM : M.IsClosed) {C : List (Fin M.F)}
    (h3 : 3 ≤ C.length)
    (hdist : ∀ i j : Fin C.length, i ≠ j → ¬ M.SameVertex C[i] C[j])
    (hnext : ∀ i : Fin C.length, M.SameVertex (M.t0 C[i]) (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)))) :
    M.IsCycle C := by
  refine ⟨by omega, hdist, fun i j hij hse => ?_, hnext⟩
  rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
  · exact hdist i j hij (h ▸ M.sameVertex_refl _)
  · have hsv1 : M.SameVertex (M.t0 C[i]) C[j] := h ▸ M.sameVertex_refl _
    have hsv2 : M.SameVertex C[i] (M.t0 C[j]) := by
      have := congrArg M.t0 h; rw [hM.t0_t0] at this; exact this ▸ M.sameVertex_refl _
    have h1 : (i.1 + 1) % C.length = j.1 := by
      by_contra hne
      exact hdist ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ j (fun e => hne (congrArg Fin.val e))
        ((hnext i).symm.trans hsv1)
    have h2 : (j.1 + 1) % C.length = i.1 := by
      by_contra hne
      exact hdist ⟨(j.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ i (fun e => hne (congrArg Fin.val e))
        ((hnext j).symm.trans hsv2.symm)
    have hi := i.2; have hj := j.2
    by_cases hci : i.1 + 1 < C.length <;> by_cases hcj : j.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hci] at h1; rw [Nat.mod_eq_of_lt hcj] at h2; omega
    · rw [Nat.mod_eq_of_lt hci] at h1
      have : j.1 + 1 = C.length := by omega
      rw [this, Nat.mod_self] at h2; omega
    · rw [Nat.mod_eq_of_lt hcj] at h2
      have : i.1 + 1 = C.length := by omega
      rw [this, Nat.mod_self] at h1; omega
    · have : i.1 + 1 = C.length := by omega
      have : j.1 + 1 = C.length := by omega
      exact hij (Fin.ext (by omega))
  · exact hdist i j hij (h ▸ M.sameVertex_t2 C[i])
  · have ht02 : M.t0 (M.t2 C[i]) = C[j] := h.symm
    rw [hM.t0_t2] at ht02
    have hsv1 : M.SameVertex (M.t0 C[i]) C[j] := ht02 ▸ M.sameVertex_t2 (M.t0 C[i])
    have hsv2 : M.SameVertex C[i] (M.t0 C[j]) := by
      have := congrArg M.t0 ht02; rw [← hM.t0_t2, hM.t0_t0] at this
      exact this ▸ M.sameVertex_t2 C[i]
    have h1 : (i.1 + 1) % C.length = j.1 := by
      by_contra hne
      exact hdist ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ j (fun e => hne (congrArg Fin.val e))
        ((hnext i).symm.trans hsv1)
    have h2 : (j.1 + 1) % C.length = i.1 := by
      by_contra hne
      exact hdist ⟨(j.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ i (fun e => hne (congrArg Fin.val e))
        ((hnext j).symm.trans hsv2.symm)
    have hi := i.2; have hj := j.2
    by_cases hci : i.1 + 1 < C.length <;> by_cases hcj : j.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hci] at h1; rw [Nat.mod_eq_of_lt hcj] at h2; omega
    · rw [Nat.mod_eq_of_lt hci] at h1
      have : j.1 + 1 = C.length := by omega
      rw [this, Nat.mod_self] at h2; omega
    · rw [Nat.mod_eq_of_lt hcj] at h2
      have : i.1 + 1 = C.length := by omega
      rw [this, Nat.mod_self] at h1; omega
    · exact hij (Fin.ext (by omega))

/-- Helper: in a closed sphere map `M` with simple cycle `C`, if `r_prev` and `r_next` are
consecutive edges of `C` sharing a vertex `v` (`M.t1 (M.t0 r_prev) = r_next`, so they are
`t1`-adjacent on the `r_next`-side face), then EVERY flag `z` at vertex `v` NOT on `C` lies on
the `M.t2 r_next`-side of `C`! -/
private lemma sameFaceSide_off_two_t1_adj_cycle_edges {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C)
    {r_prev r_next : Fin M.F} (hp : r_prev ∈ C) (hn : r_next ∈ C)
    (ht1 : M.t1 r_next = M.t0 r_prev)
    {z : Fin M.F} (hsv : M.SameVertex z r_next) (hnot : ¬ M.OnCycle C z) :
    M.SameFaceSide C z (M.t2 r_next) := by
  -- First, any flag `w` at vertex `r_next` on `C` must lie on edge `r_prev` or `r_next`!
  have hon_at_v : ∀ w : Fin M.F, M.SameVertex w r_next → M.OnCycle C w →
      w = r_next ∨ w = M.t2 r_next ∨ w = M.t1 r_next ∨ w = M.t2 (M.t1 r_next) := by
    intro w hvw ⟨c, hc, hse⟩
    obtain ⟨ic, hic, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨inext, hinext, hrn_eq⟩ := List.mem_iff_getElem.mp hn
    obtain ⟨iprev, hiprev, hrp_eq⟩ := List.mem_iff_getElem.mp hp
    rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
    · have heq : ic = inext := by
        by_contra hne
        exact hC.2.1 ⟨ic, hic⟩ ⟨inext, hinext⟩ (fun e => hne (congrArg Fin.val e)) (hrn_eq ▸ hvw)
      left; exact (by subst heq; exact hrn_eq)
    · have hsv_next : M.SameVertex (C[(ic + 1) % C.length]'(Nat.mod_lt _ hC.1)) (C[inext]'hinext) :=
        (hC.2.2.2 ⟨ic, hic⟩).symm.trans (hrn_eq ▸ hvw)
      have heq_mod : (ic + 1) % C.length = inext := by
        by_contra hne
        exact hC.2.1 ⟨(ic + 1) % C.length, Nat.mod_lt _ hC.1⟩ ⟨inext, hinext⟩ (fun e => hne (congrArg Fin.val e)) hsv_next
      have heq_p : (iprev + 1) % C.length = inext := by
        by_contra hne
        have h1 : M.SameVertex (M.t0 r_prev) r_next := ht1 ▸ (M.sameVertex_t1 r_next).symm
        exact hC.2.1 ⟨(iprev + 1) % C.length, Nat.mod_lt _ hC.1⟩ ⟨inext, hinext⟩ (fun e => hne (congrArg Fin.val e))
          ((hC.2.2.2 ⟨iprev, hiprev⟩).symm.trans (hrp_eq.symm ▸ hrn_eq ▸ h1))
      have heq_c : ic = iprev := by
        have := hC.1
        by_cases h1 : ic + 1 < C.length <;> by_cases h2 : iprev + 1 < C.length
        · rw [Nat.mod_eq_of_lt h1] at heq_mod; rw [Nat.mod_eq_of_lt h2] at heq_p; omega
        · rw [Nat.mod_eq_of_lt h1] at heq_mod
          have : iprev + 1 = C.length := by omega
          rw [this, Nat.mod_self] at heq_p; omega
        · rw [Nat.mod_eq_of_lt h2] at heq_p
          have : ic + 1 = C.length := by omega
          rw [this, Nat.mod_self] at heq_mod; omega
        · omega
      right; right; left; exact (by subst heq_c; rw [hrp_eq, ht1])
    · have heq : ic = inext := by
        by_contra hne
        exact hC.2.1 ⟨ic, hic⟩ ⟨inext, hinext⟩ (fun e => hne (congrArg Fin.val e))
          ((M.sameVertex_t2 _).trans (hrn_eq ▸ hvw))
      right; left; exact (by subst heq; rw [hrn_eq])
    · have hsv_next : M.SameVertex (C[(ic + 1) % C.length]'(Nat.mod_lt _ hC.1)) (C[inext]'hinext) := by
        have h1 : M.SameVertex (M.t0 (C[ic]'hic)) (M.t0 (M.t2 (C[ic]'hic))) := by
          rw [hM.t0_t2]; exact M.sameVertex_t2 _
        exact (hC.2.2.2 ⟨ic, hic⟩).symm.trans (h1.trans (hrn_eq ▸ hvw))
      have heq_mod : (ic + 1) % C.length = inext := by
        by_contra hne
        exact hC.2.1 ⟨(ic + 1) % C.length, Nat.mod_lt _ hC.1⟩ ⟨inext, hinext⟩ (fun e => hne (congrArg Fin.val e)) hsv_next
      have heq_p : (iprev + 1) % C.length = inext := by
        by_contra hne
        have h1 : M.SameVertex (M.t0 r_prev) r_next := ht1 ▸ (M.sameVertex_t1 r_next).symm
        exact hC.2.1 ⟨(iprev + 1) % C.length, Nat.mod_lt _ hC.1⟩ ⟨inext, hinext⟩ (fun e => hne (congrArg Fin.val e))
          ((hC.2.2.2 ⟨iprev, hiprev⟩).symm.trans (hrp_eq.symm ▸ hrn_eq ▸ h1))
      have heq_c : ic = iprev := by
        have := hC.1
        by_cases h1 : ic + 1 < C.length <;> by_cases h2 : iprev + 1 < C.length
        · rw [Nat.mod_eq_of_lt h1] at heq_mod; rw [Nat.mod_eq_of_lt h2] at heq_p; omega
        · rw [Nat.mod_eq_of_lt h1] at heq_mod
          have : iprev + 1 = C.length := by omega
          rw [this, Nat.mod_self] at heq_p; omega
        · rw [Nat.mod_eq_of_lt h2] at heq_p
          have : ic + 1 = C.length := by omega
          rw [this, Nat.mod_self] at heq_mod; omega
        · omega
      right; right; right; exact (by subst heq_c; rw [hrp_eq, hM.t0_t2, ht1])
  -- Both `M.t2 r_next` and `M.t2 (M.t1 r_next)` lie on the `M.t2 r_next`-side of `C`!
  have ht2_t1_side : M.SameFaceSide C (M.t2 (M.t1 r_next)) (M.t2 r_next) := by
    have htwo := M.cycle_two_sides hM hχ hC
    -- `r_next` and `M.t1 r_next` are in the same face (`t1` is `fStep`), so `M.t2 (M.t1 r_next)`
    -- cannot be on the `r_next`-side (since `M.t1 r_next = M.t0 r_prev` is on `r_prev`!).
    have hsf_rn : M.SameFaceSide C (M.t1 r_next) r_next :=
      Relation.EqvGen.rel _ _ (Or.inl (Or.inr (hM.t1_t1 r_next).symm))
    have hnot_same : ¬ M.SameFaceSide C (M.t2 (M.t1 r_next)) r_next := by
      intro h
      have h1 : M.SameFaceSide C (M.t2 (M.t0 r_prev)) (M.t0 r_prev) := by
        rw [← ht1]; exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hsf_rn)
      have h2 : M.SameFaceSide C (M.t2 r_prev) r_prev := by
        have ht0_1 : M.SameFaceSide C (M.t2 r_prev) (M.t0 (M.t2 r_prev)) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        have ht0_2 : M.SameFaceSide C (M.t0 r_prev) r_prev :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hM.t0_t0 r_prev).symm))
        rw [← hM.t0_t2] at h1
        exact Relation.EqvGen.trans _ _ _ ht0_1 (Relation.EqvGen.trans _ _ _ h1 ht0_2)
      exact htwo.2.1 r_prev hp (Relation.EqvGen.symm _ _ h2)
    rcases htwo.2.2 r_next hn (M.t2 (M.t1 r_next)) with h | h
    · exact (hnot_same h).elim
    · exact h
  -- Now walk along `vStep` from `z` to `r_next`! Keep the predicate: either `w ∈ {r_next, M.t1 r_next}`
  -- OR `M.SameFaceSide C w (M.t2 r_next)`!
  have hinv : ∀ a b : Fin M.F, M.vStep a b → M.SameVertex a r_next →
      ((a = r_next ∨ a = M.t1 r_next ∨ M.SameFaceSide C a (M.t2 r_next)) ↔
       (b = r_next ∨ b = M.t1 r_next ∨ M.SameFaceSide C b (M.t2 r_next))) := by
    intro a b hab hav
    have hbv : M.SameVertex b r_next := (Quot.sound hab).symm.trans hav
    rcases hab with rfl | rfl
    · -- `b = M.t1 a` (`fStep`, and swaps `r_next ↔ M.t1 r_next`!)
      have hf : M.SameFaceSide C a (M.t1 a) := Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      constructor
      · rintro (rfl | rfl | hs)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (hM.t1_t1 r_next)
        · exact Or.inr (Or.inr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hf) hs))
      · rintro (h1 | h1 | hs)
        · exact Or.inr (Or.inl (hM.t1_injective (by rw [hM.t1_t1, h1])))
        · exact Or.inl (hM.t1_injective h1)
        · exact Or.inr (Or.inr (Relation.EqvGen.trans _ _ _ hf hs))
    · -- `b = M.t2 a`!
      by_cases hon : M.OnCycle C a
      · rcases hon_at_v a hav hon with rfl | rfl | rfl | rfl
        · exact ⟨fun _ => Or.inr (Or.inr (Relation.EqvGen.refl _)), fun _ => Or.inl rfl⟩
        · exact ⟨fun _ => Or.inl (hM.t2_t2 r_next), fun _ => Or.inr (Or.inr (Relation.EqvGen.refl _))⟩
        · exact ⟨fun _ => Or.inr (Or.inr ht2_t1_side), fun _ => Or.inr (Or.inl rfl)⟩
        · exact ⟨fun _ => Or.inr (Or.inl (hM.t2_t2 (M.t1 r_next))), fun _ => Or.inr (Or.inr ht2_t1_side)⟩
      · have hnotb : ¬ M.OnCycle C (M.t2 a) := fun ⟨c, hc, hse⟩ => hon ⟨c, hc, hse.trans (M.sameEdge_t2 a).symm⟩
        have hf : M.SameFaceSide C a (M.t2 a) := Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hon⟩)
        have ha_ne1 : a ≠ r_next := fun h => hon ⟨r_next, hn, h ▸ M.sameEdge_refl _⟩
        have ha_ne2 : a ≠ M.t1 r_next := fun h => hon ⟨r_prev, hp, by rw [h, ht1]; exact M.sameEdge_t0 _⟩
        have hb_ne1 : M.t2 a ≠ r_next := fun h => hnotb ⟨r_next, hn, h ▸ M.sameEdge_refl _⟩
        have hb_ne2 : M.t2 a ≠ M.t1 r_next := fun h => hnotb ⟨r_prev, hp, by rw [h, ht1]; exact M.sameEdge_t0 _⟩
        constructor
        · rintro (h | h | hs)
          · exact (ha_ne1 h).elim
          · exact (ha_ne2 h).elim
          · exact Or.inr (Or.inr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hf) hs))
        · rintro (h | h | hs)
          · exact (hb_ne1 h).elim
          · exact (hb_ne2 h).elim
          · exact Or.inr (Or.inr (Relation.EqvGen.trans _ _ _ hf hs))
  have hgen : ∀ a b : Fin M.F, Relation.EqvGen M.vStep a b → M.SameVertex a r_next →
      ((a = r_next ∨ a = M.t1 r_next ∨ M.SameFaceSide C a (M.t2 r_next)) ↔
       (b = r_next ∨ b = M.t1 r_next ∨ M.SameFaceSide C b (M.t2 r_next))) := by
    intro a b h
    induction h with
    | refl _ => intro _; exact Iff.rfl
    | rel u v huv => exact hinv u v huv
    | symm u v h ih => intro hvr; exact (ih ((Map.sameVertex_iff_eqvGen.mpr h).trans hvr)).symm
    | trans u v w h1 _ ih1 ih2 =>
      intro hur
      exact (ih1 hur).trans (ih2 ((Map.sameVertex_iff_eqvGen.mpr h1).symm.trans hur))
  have hz_ok := (hgen z r_next (Map.sameVertex_iff_eqvGen.mp hsv) hsv).mpr (Or.inl rfl)
  rcases hz_ok with hz_eq | hz_eq | hside
  · exact (hnot ⟨r_next, hn, hz_eq ▸ M.sameEdge_refl _⟩).elim
  · exact (hnot ⟨r_prev, hp, by rw [hz_eq, ht1]; exact M.sameEdge_t0 _⟩).elim
  · exact hside

/-- Standalone helper for `rectCycleLabs_aux`: computes `bdry_sub[q]` in a clean small context. -/
private lemma rectBdrySub_getElem
    {X' Y' : List ℕ} {i1 iR jR j1 : ℕ}
    (hi1R : i1 < iR) (hiR_lt : iR < X'.length)
    (hjR1 : jR < j1) (hj1_lt : j1 < Y'.length)
    (vInv : ℕ → ℕ)
    {L_R L_L : ℕ} {ndsR ndsL : List ℕ}
    (hL_R : 0 < L_R) (hndsR_len : ndsR.length = L_R + 1)
    (hL_L : 0 < L_L) (hndsL_len : ndsL.length = L_L + 1)
    (hndsR_0 : ndsR[0]'(by omega) = vInv (X'[iR]'hiR_lt))
    (hndsL_0 : ndsL[0]'(by omega) = vInv (Y'[j1]'hj1_lt))
    (inR inL : List ℕ)
    (hinR_len : inR.length = L_R - 1)
    (hinL_len : inL.length = L_L - 1)
    (hinR_get : ∀ d (hd : d < inR.length), vInv (inR[d]'hd) = ndsR[d + 1]'(by omega))
    (hinL_get : ∀ d (hd : d < inL.length), vInv (inL[d]'hd) = ndsL[d + 1]'(by omega)) :
    let inX := (List.range (iR - i1 - 1)).map fun d => X'.getD (i1 + 1 + d) 0
    let inY := (List.range (j1 - jR - 1)).map fun d => Y'.getD (jR + 1 + d) 0
    let bdry := [X'[i1]'(by omega)] ++ inX ++ [X'[iR]'hiR_lt] ++ inR ++ [Y'[jR]'(by omega)] ++ inY ++ [Y'[j1]'hj1_lt] ++ inL
    let bdry_sub := bdry.map vInv
    ∀ q (hq : q < (iR - i1) + L_R + (j1 - jR) + L_L),
      bdry_sub[q]'(by
        simp only [bdry_sub, bdry, inX, inY, List.length_append, List.length_map, List.length_range,
          List.length_singleton, hinR_len, hinL_len]; omega) =
        if h1 : q < iR - i1 then vInv (X'[i1 + q]'(by omega))
        else if h2 : q < (iR - i1) + L_R then ndsR[q - (iR - i1)]'(by omega)
        else if h3 : q < (iR - i1) + L_R + (j1 - jR) then
          vInv (Y'[jR + (q - ((iR - i1) + L_R))]'(by omega))
        else ndsL[q - ((iR - i1) + L_R + (j1 - jR))]'(by omega) := by
  intro inX inY bdry bdry_sub q hq
  let segX : List ℕ := X'[i1]'(by omega) :: inX
  let segR : List ℕ := X'[iR]'hiR_lt :: inR
  let segY : List ℕ := Y'[jR]'(by omega) :: inY
  let segL : List ℕ := Y'[j1]'hj1_lt :: inL
  have hlenX : segX.length = iR - i1 := by simp [segX, inX]; omega
  have hlenR : segR.length = L_R := by simp [segR, hinR_len]; omega
  have hlenY : segY.length = j1 - jR := by simp [segY, inY]; omega
  have hlenL : segL.length = L_L := by simp [segL, hinL_len]; omega
  have hbdry_eq4 : bdry = ((segX ++ segR) ++ segY) ++ segL := by
    simp [bdry, segX, segR, segY, segL, List.append_assoc]
  have hq_b : q < (((segX ++ segR) ++ segY) ++ segL).length := by
    simp [hlenX, hlenR, hlenY, hlenL]; omega
  have hget_eq : bdry_sub[q]'(by
      simp only [bdry_sub, bdry, inX, inY, List.length_append, List.length_map, List.length_range,
        List.length_singleton, hinR_len, hinL_len]; omega) =
      vInv ((((segX ++ segR) ++ segY) ++ segL)[q]'hq_b) := by
    simp only [bdry_sub, List.getElem_map]; exact congrArg vInv (by simp only [hbdry_eq4])
  rw [hget_eq]
  by_cases h1 : q < iR - i1
  · simp only [h1, ↓reduceDIte]
    have hlt1 : q < (segX ++ segR).length := by simp [hlenX, hlenR]; omega
    have hlt2 : q < ((segX ++ segR) ++ segY).length := by simp [hlenX, hlenR, hlenY]; omega
    rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1, List.getElem_append_left (hlenX.symm ▸ h1)]
    cases q with
    | zero => simp [segX]
    | succ d =>
      simp only [segX, List.getElem_cons_succ, inX, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by omega)]; congr 2; omega
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : q < (iR - i1) + L_R
    · simp only [h2, ↓reduceDIte]
      have hlt1 : q < (segX ++ segR).length := by simp [hlenX, hlenR]; omega
      have hlt2 : q < ((segX ++ segR) ++ segY).length := by simp [hlenX, hlenR, hlenY]; omega
      rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1, List.getElem_append_right (by omega : segX.length ≤ q)]
      by_cases h0 : q - segX.length = 0
      · rw [show segR[q - segX.length]'(by omega) = segR[0]'(by omega) by congr 1]
        rw [show ndsR[q - (iR - i1)]'(by omega) = ndsR[0]'(by omega) by congr 1; omega, hndsR_0]; rfl
      · have hd_lt : q - segX.length - 1 < inR.length := by omega
        rw [show segR[q - segX.length]'(by omega) = inR[q - segX.length - 1]'hd_lt from by
          rw [show segR[q - segX.length]'(by omega) = segR[(q - segX.length - 1) + 1]'(by omega) by congr 1; omega]; rfl]
        rw [hinR_get _ hd_lt]; congr 1; omega
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : q < (iR - i1) + L_R + (j1 - jR)
      · simp only [h3, ↓reduceDIte]
        have hlt2 : q < ((segX ++ segR) ++ segY).length := by simp [hlenX, hlenR, hlenY]; omega
        rw [List.getElem_append_left hlt2, List.getElem_append_right (by simp [hlenX, hlenR]; omega)]
        have hlenXR : (segX ++ segR).length = (iR - i1) + L_R := by simp [hlenX, hlenR]
        by_cases h0 : q - (segX ++ segR).length = 0
        · rw [show segY[q - (segX ++ segR).length]'(by omega) = segY[0]'(by omega) by congr 1]
          simp only [segY, List.getElem_cons_zero]; congr 2; omega
        · have hd_lt : q - (segX ++ segR).length - 1 < inY.length := by simp [inY]; omega
          rw [show segY[q - (segX ++ segR).length]'(by omega) = inY[q - (segX ++ segR).length - 1]'hd_lt from by
            rw [show segY[q - (segX ++ segR).length]'(by omega) = segY[(q - (segX ++ segR).length - 1) + 1]'(by omega) by congr 1; omega]; rfl]
          simp only [inY, List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ (by omega)]; congr 2; omega
      · simp only [h3, ↓reduceDIte]
        rw [List.getElem_append_right (by simp [hlenX, hlenR, hlenY]; omega)]
        have hlenXRY : ((segX ++ segR) ++ segY).length = (iR - i1) + L_R + (j1 - jR) := by
          simp [hlenX, hlenR, hlenY]; omega
        by_cases h0 : q - ((segX ++ segR) ++ segY).length = 0
        · rw [show segL[q - ((segX ++ segR) ++ segY).length]'(by omega) = segL[0]'(by omega) by congr 1]
          rw [show ndsL[q - ((iR - i1) + L_R + (j1 - jR))]'(by omega) = ndsL[0]'(by omega) by congr 1; omega, hndsL_0]; rfl
        · have hd_lt : q - ((segX ++ segR) ++ segY).length - 1 < inL.length := by omega
          rw [show segL[q - ((segX ++ segR) ++ segY).length]'(by omega) = inL[q - ((segX ++ segR) ++ segY).length - 1]'hd_lt from by
            rw [show segL[q - ((segX ++ segR) ++ segY).length]'(by omega) = segL[(q - ((segX ++ segR) ++ segY).length - 1) + 1]'(by omega) by congr 1; omega]; rfl]
          rw [hinL_get _ hd_lt]; congr 1; omega

/-- Standalone helper for `cutDrawnStripToRect`: computes the labels of `Γ_rect` and `t0 Γ_rect`
in a clean small context. -/
private theorem rectCycleLabs_aux
    {M_rim : NodeMap} (hMr_val : M_rim.IsValid) (r_rim : Fin M_rim.F)
    {M_T : NodeMap} (embR : Fin M_T.F → Fin M_rim.F)
    (hMr_lab : ∀ z, M_rim.lab (embR z) = M_T.lab z)
    (hMr_t0 : ∀ z, M_rim.t0 (embR z) = embR (M_T.t0 z))
    {X' Y' S_sites : List ℕ} {i1 iR jR j1 : ℕ}
    (hi1R : i1 < iR) (hiR_lt : iR < X'.length)
    (hjR1 : jR < j1) (hj1_lt : j1 < Y'.length)
    (hS_len : S_sites.length = X'.length + Y'.length)
    (vInv : ℕ → ℕ)
    (hS_getX : ∀ idx (h : idx < X'.length), S_sites[idx]'(by omega) = vInv (X'[idx]'h))
    (hS_getY : ∀ idx (h : idx < Y'.length), S_sites[X'.length + idx]'(by omega) = vInv (Y'[idx]'h))
    (hr_lab : ∀ k (hk : k < S_sites.length), M_rim.lab (M_rim.faceStep^[k] r_rim) = some (S_sites[k]'hk))
    {ΦR ΦL : List (Fin M_T.F)} {ndsR ndsL : List ℕ}
    (hΦR_pos : 0 < ΦR.length) (hndsR_len : ndsR.length = ΦR.length + 1)
    (hΦL_pos : 0 < ΦL.length) (hndsL_len : ndsL.length = ΦL.length + 1)
    (hndsR_0 : ndsR[0]'(by omega) = vInv (X'[iR]'hiR_lt))
    (hndsR_end : ndsR[ΦR.length]'(by omega) = vInv (Y'[jR]'(by omega)))
    (hndsL_0 : ndsL[0]'(by omega) = vInv (Y'[j1]'hj1_lt))
    (hndsL_end : ndsL[ΦL.length]'(by omega) = vInv (X'[i1]'(by omega)))
    (hΦR_spec : ∀ k : Fin ΦR.length,
      M_T.lab ΦR[k] = some (ndsR[k.1]'(by omega)) ∧
      M_T.lab (M_T.t0 ΦR[k]) = some (ndsR[k.1 + 1]'(by omega)))
    (hΦL_spec : ∀ k : Fin ΦL.length,
      M_T.lab ΦL[k] = some (ndsL[k.1]'(by omega)) ∧
      M_T.lab (M_T.t0 ΦL[k]) = some (ndsL[k.1 + 1]'(by omega)))
    (inR inL : List ℕ)
    (hinR_len : inR.length = ΦR.length - 1)
    (hinL_len : inL.length = ΦL.length - 1)
    (hinR_get : ∀ d (hd : d < inR.length), vInv (inR[d]'hd) = ndsR[d + 1]'(by omega))
    (hinL_get : ∀ d (hd : d < inL.length), vInv (inL[d]'hd) = ndsL[d + 1]'(by omega)) :
    let rimX := (List.range (iR - i1)).map fun d => M_rim.faceStep^[i1 + d] r_rim
    let rimY := (List.range (j1 - jR)).map fun d => M_rim.faceStep^[X'.length + jR + d] r_rim
    let Γ_rect := rimX ++ ΦR.map embR ++ rimY ++ ΦL.map embR
    let inX := (List.range (iR - i1 - 1)).map fun d => X'.getD (i1 + 1 + d) 0
    let inY := (List.range (j1 - jR - 1)).map fun d => Y'.getD (jR + 1 + d) 0
    let bdry := [X'[i1]'(by omega)] ++ inX ++ [X'[iR]'hiR_lt] ++ inR ++ [Y'[jR]'(by omega)] ++ inY ++ [Y'[j1]'hj1_lt] ++ inL
    let bdry_sub := bdry.map vInv
    ∀ q : Fin Γ_rect.length,
      M_rim.lab Γ_rect[q] = some (bdry_sub[q.1]'(by
        have hq := q.2; simp only [Γ_rect, rimX, rimY, List.length_append, List.length_map, List.length_range] at hq
        simp only [bdry_sub, bdry, inX, inY, List.length_append, List.length_map, List.length_range,
          List.length_singleton, hinR_len, hinL_len]; omega)) ∧
      M_rim.lab (M_rim.t0 Γ_rect[q]) = some (bdry_sub[(q.1 + 1) % Γ_rect.length]'(by
        have hΓ_len : Γ_rect.length = (iR - i1) + ΦR.length + (j1 - jR) + ΦL.length := by
          simp only [Γ_rect, rimX, rimY, List.length_append, List.length_map, List.length_range]
        have hlt := Nat.mod_lt (q.1 + 1) (show 0 < Γ_rect.length by omega)
        simp only [bdry_sub, bdry, inX, inY, List.length_append, List.length_map, List.length_range,
          List.length_singleton, hinR_len, hinL_len]; omega)) := by
  intro rimX rimY Γ_rect inX inY bdry bdry_sub
  have hΓ_len : Γ_rect.length = (iR - i1) + ΦR.length + (j1 - jR) + ΦL.length := by
    simp [Γ_rect, rimX, rimY]; omega
  have hbdry_get := rectBdrySub_getElem hi1R hiR_lt hjR1 hj1_lt vInv hΦR_pos hndsR_len hΦL_pos hndsL_len
    hndsR_0 hndsL_0 inR inL hinR_len hinL_len hinR_get hinL_get
  have hr_t0_lab : ∀ k (hk : k + 1 < S_sites.length),
      M_rim.lab (M_rim.t0 (M_rim.faceStep^[k] r_rim)) = some (S_sites[k + 1]'hk) := fun k hk => by
    have hstep : M_rim.t1 (M_rim.t0 (M_rim.faceStep^[k] r_rim)) = M_rim.faceStep^[k + 1] r_rim :=
      (Function.iterate_succ_apply' M_rim.faceStep k r_rim).symm
    rw [← (hMr_val.2.1 _).1, hstep, hr_lab (k + 1) hk]
  intro q
  have hqlt : q.1 < (iR - i1) + ΦR.length + (j1 - jR) + ΦL.length := hΓ_len ▸ q.2
  have hmod_lt : (q.1 + 1) % Γ_rect.length < (iR - i1) + ΦR.length + (j1 - jR) + ΦL.length :=
    hΓ_len ▸ Nat.mod_lt _ (by omega)
  rw [hbdry_get q.1 hqlt, hbdry_get ((q.1 + 1) % Γ_rect.length) hmod_lt]
  by_cases h1 : q.1 < iR - i1
  · have hget_q : Γ_rect[q] = M_rim.faceStep^[i1 + q.1] r_rim := by
      simp only [Fin.getElem_fin, Γ_rect]
      rw [List.getElem_append_left (by simp [rimX]; omega),
          List.getElem_append_left (by simp [rimX]; omega),
          List.getElem_append_left (by simp [rimX]; omega)]
      simp [rimX]
    rw [hget_q, hr_lab (i1 + q.1) (by omega), hS_getX (i1 + q.1) (by omega),
        hr_t0_lab (i1 + q.1) (by omega), hS_getX (i1 + q.1 + 1) (by omega), dite_eq_left h1]
    refine ⟨rfl, ?_⟩
    have hmod : (q.1 + 1) % Γ_rect.length = q.1 + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases h1' : q.1 + 1 < iR - i1
    · rw [dite_eq_left (hmod.symm ▸ h1')]; congr 3; omega
    · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      rw [show ndsR[(q.1 + 1) % Γ_rect.length - (iR - i1)]'(by omega) = ndsR[0]'(by omega) by congr 1; omega, hndsR_0]
      congr 3; omega
  · by_cases h2 : q.1 < (iR - i1) + ΦR.length
    · have hget_q : Γ_rect[q] = embR (ΦR[q.1 - (iR - i1)]'(by omega)) := by
        simp only [Fin.getElem_fin, Γ_rect]
        rw [List.getElem_append_left (by simp [rimX, rimY]; omega),
            List.getElem_append_left (by simp [rimX]; omega),
            List.getElem_append_right (by simp [rimX]; omega)]
        simp [rimX]
      have hsp := hΦR_spec ⟨q.1 - (iR - i1), by omega⟩
      simp only [Fin.getElem_fin] at hsp
      rw [hget_q, hMr_lab, hMr_t0, hMr_lab, hsp.1, hsp.2, dite_eq_right h1, dite_eq_left h2]
      refine ⟨rfl, ?_⟩
      have hmod : (q.1 + 1) % Γ_rect.length = q.1 + 1 := Nat.mod_eq_of_lt (by omega)
      by_cases h2' : q.1 + 1 < (iR - i1) + ΦR.length
      · rw [dite_eq_right (by omega), dite_eq_left (by omega)]; congr 2; omega
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        rw [show ndsR[q.1 - (iR - i1) + 1]'(by omega) = ndsR[ΦR.length]'(by omega) by congr 1; omega, hndsR_end]
        congr 3; omega
    · by_cases h3 : q.1 < (iR - i1) + ΦR.length + (j1 - jR)
      · have hget_q : Γ_rect[q] = M_rim.faceStep^[X'.length + jR + (q.1 - ((iR - i1) + ΦR.length))] r_rim := by
          simp only [Fin.getElem_fin, Γ_rect]
          rw [List.getElem_append_left (by simp [rimX, rimY]; omega),
              List.getElem_append_right (by simp [rimX]; omega)]
          simp [rimX, rimY]
        have hidxY1 : X'.length + jR + (q.1 - ((iR - i1) + ΦR.length)) =
            X'.length + (jR + (q.1 - ((iR - i1) + ΦR.length))) := by omega
        rw [hget_q, hidxY1, hr_lab _ (by omega), hS_getY _ (by omega), hr_t0_lab _ (by omega),
            show S_sites[X'.length + (jR + (q.1 - ((iR - i1) + ΦR.length))) + 1]'(by omega) =
              S_sites[X'.length + (jR + (q.1 - ((iR - i1) + ΦR.length)) + 1)]'(by omega) by congr 1,
            hS_getY _ (by omega), dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        refine ⟨rfl, ?_⟩
        have hmod : (q.1 + 1) % Γ_rect.length = q.1 + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases h3' : q.1 + 1 < (iR - i1) + ΦR.length + (j1 - jR)
        · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; congr 3; omega
        · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
          rw [show ndsL[(q.1 + 1) % Γ_rect.length - ((iR - i1) + ΦR.length + (j1 - jR))]'(by omega) = ndsL[0]'(by omega) by congr 1; omega, hndsL_0]
          congr 3; omega
      · have hget_q : Γ_rect[q] = embR (ΦL[q.1 - ((iR - i1) + ΦR.length + (j1 - jR))]'(by omega)) := by
          simp only [Fin.getElem_fin, Γ_rect]
          rw [List.getElem_append_right (by simp [rimX, rimY]; omega)]
          simp only [List.getElem_map, List.length_append, List.length_map, List.length_range, rimX, rimY]
        have hsp := hΦL_spec ⟨q.1 - ((iR - i1) + ΦR.length + (j1 - jR)), by omega⟩
        simp only [Fin.getElem_fin] at hsp
        rw [hget_q, hMr_lab, hMr_t0, hMr_lab, hsp.1, hsp.2, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
        refine ⟨rfl, ?_⟩
        by_cases hlast : q.1 + 1 = Γ_rect.length
        · have hmod : (q.1 + 1) % Γ_rect.length = 0 := by rw [hlast, Nat.mod_self]
          rw [dite_eq_left (by omega : (q.1 + 1) % Γ_rect.length < iR - i1)]
          rw [show ndsL[q.1 - ((iR - i1) + ΦR.length + (j1 - jR)) + 1]'(by omega) =
              ndsL[ΦL.length]'(by omega) by congr 1; omega, hndsL_end]
          congr 3; omega
        · have hmod : (q.1 + 1) % Γ_rect.length = q.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
          congr 2; omega

public section

/-- Specification of peeling a sphere `NodeMap` `M` along a cycle `Γ` keeping side `side` with
cut boundary face `f_sp` carrying `ω` (satisfied by both `NodeMap.splitSide` and P2's
`concretePeelMap`). -/
@[expose] def StripSplitSpec (M : NodeMap) (Γ : List (Fin M.F)) (side : Fin M.F) (ω : List ℕ)
    (M_sp : NodeMap) (f_sp : Fin M_sp.F) : Prop :=
  ∃ splitIn : ∀ z : Fin M.F, (onChosenSide M.toMap Γ side z ∨ M.OnCycle Γ z) → Fin M_sp.F,
    M_sp.IsValid ∧ M_sp.eulerChar = 2 ∧
    M_sp.IsSimpleFace f_sp ∧ M_sp.faceLabs f_sp = ω.map some ∧
    (∀ u, M_sp.IsNode u ↔ ∃ z, (onChosenSide M.toMap Γ side z ∨ M.OnCycle Γ z) ∧ M.lab z = some u) ∧
    (∀ z (hz : onChosenSide M.toMap Γ side z) (ps : List ℕ),
      M.AppearsAround z ps → M_sp.AppearsAround (splitIn z (Or.inl hz)) ps) ∧
    (∀ z (hz : onChosenSide M.toMap Γ side z),
      ¬ M_sp.SameFace (splitIn z (Or.inl hz)) f_sp) ∧
    (∀ z₁ z₂ (h₁ : onChosenSide M.toMap Γ side z₁) (h₂ : onChosenSide M.toMap Γ side z₂),
      M_sp.SameFace (splitIn z₁ (Or.inl h₁)) (splitIn z₂ (Or.inl h₂)) ↔ M.SameFace z₁ z₂)

/-- Packaged traced boundary cycle data for Steps 2–3 of `cutDrawnStripToRect`, matching
`stripTracedRim_exists`. -/
structure StripTracedRimData (S_sub : Society) (R_sub : Rendition) where
  R_rim : Rendition
  hR_rim : R_rim.IsRendition S_sub
  hR_rim_cyl : R_rim.IsCylindrical
  T_st : TracedMap S_sub R_rim
  M_rim : NodeMap
  embR : Fin T_st.map.F → Fin M_rim.F
  r_rim : Fin M_rim.F
  hR_rim_c0 : R_rim.center = 0
  hR_rim_len : R_rim.cells.length = R_sub.cells.length + 1
  hR_rim_0 : ∀ h0 : 0 < R_rim.cells.length, (R_rim.cells[0]'h0).verts = [] ∧ (R_rim.cells[0]'h0).edges = []
  hR_rim_cells : ∀ (i : Fin R_sub.cells.length) (hi : i.1 + 1 < R_rim.cells.length),
    (R_rim.cells[i.1 + 1]'hi).ports = R_sub.cells[i].ports ∧
    (R_rim.cells[i.1 + 1]'hi).verts = R_sub.cells[i].verts ∧
    (R_rim.cells[i.1 + 1]'hi).edges = R_sub.cells[i].edges
  hM1_node : ∀ u, R_rim.map.IsNode u ↔ R_sub.map.IsNode u
  hMr_val : M_rim.IsValid
  hMr_chi : M_rim.eulerChar = T_st.map.eulerChar
  hMr_node : ∀ u, M_rim.IsNode u ↔ T_st.map.IsNode u
  hMr_lab : ∀ z, M_rim.lab (embR z) = T_st.map.lab z
  hMr_t0 : ∀ z, M_rim.t0 (embR z) = embR (T_st.map.t0 z)
  hMr_t2 : ∀ z, M_rim.t2 (embR z) = embR (T_st.map.t2 z)
  hMr_se : ∀ z₁ z₂, M_rim.SameEdge (embR z₁) (embR z₂) ↔ T_st.map.SameEdge z₁ z₂
  hMr_unt : ∀ z, ¬ T_st.map.SameFace T_st.outerFlag z →
    M_rim.faceStep (embR z) = embR (T_st.map.faceStep z) ∧
    M_rim.faceLength (embR z) = T_st.map.faceLength z ∧
    (∀ w, M_rim.SameFace (embR z) (embR w) ↔ T_st.map.SameFace z w) ∧
    (∀ ps, T_st.map.AppearsAround z ps → M_rim.AppearsAround (embR z) ps)
  hr_lab : ∀ k (hk : k < S_sub.sites.length), M_rim.lab (M_rim.faceStep^[k] r_rim) = some (S_sub.sites[k]'hk)
  hr_new : ∀ k, k < S_sub.sites.length → ∀ z : Fin T_st.map.F, ¬ M_rim.SameEdge (M_rim.faceStep^[k] r_rim) (embR z)

/-- Packaged traced path witness inside a `TracedMap`, matching both `tracePathInTracedMap`
and P2's `BandAlgoRectCutMath.tracePathDet_spec`. -/
structure TracedRailData {S : Society} {R : Rendition} (T : TracedMap S R) (P : Path) where
  Φ : List (Fin T.map.F)
  nds : List ℕ
  hΦ_pos : 0 < Φ.length
  hnds_len : nds.length = Φ.length + 1
  hnds_nd : nds.Nodup
  hnds_hd : nds.head? = some P.first
  hnds_last : nds.getLast? = some P.last
  hnds_iff : ∀ v, v ∈ nds ↔ v ∈ P.verts ∧ R.map.IsNode v
  hΦ_spec : ∀ k : Fin Φ.length,
    T.map.lab Φ[k] = some (nds[k.1]'(by omega)) ∧
    T.map.lab (T.map.t0 Φ[k]) = some (nds[k.1 + 1]'(by omega)) ∧
    ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
      (∃ e ∈ P.edges, e ∈ R.cells[i].edges) ∧
      nds[k.1]'(by omega) ∈ R.cells[i].ports ∧
      nds[k.1 + 1]'(by omega) ∈ R.cells[i].ports ∧
      Φ[k] = (T.cellData i hi).chord (nds[k.1]'(by omega)) (nds[k.1 + 1]'(by omega))

end

/-- Opaque existential wrapper around `NodeMap.splitSide` keeping the split map abstract so Lean
never unfolds `splitSide`/`splitIn` during `whnf`. -/
private theorem splitSide_exists {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) (side : Fin M.F)
    (ω : List ℕ) (hω : Γ.map M.lab = ω.map some) :
    ∃ (M_sp : NodeMap) (f_sp : Fin M_sp.F), StripSplitSpec M Γ side ω M_sp f_sp :=
  ⟨M.splitSide hM hχ Γ hΓ side,
   M.toMap.splitBdryFlag hM.1 hχ Γ hΓ side,
   fun z hz => M.toMap.splitIn hM.1 hχ Γ hΓ side z hz,
   NodeMap.splitSide_isValid hM hχ hΓ,
   NodeMap.splitSide_eulerChar_eq_two hM hχ hΓ,
   Map.splitSide_bdryFace_isSimple hM.1 hχ hΓ,
   NodeMap.splitSide_faceLabs_bdry hM hχ hΓ side ω hω,
   fun u => NodeMap.splitSide_isNode_iff hM hχ hΓ u,
   fun _ hz _ happ => NodeMap.splitSide_appearsAround_inSide hM hχ hΓ hz happ,
   fun z hz hsf => (Map.splitSide_bdryFace_iff hM.1 hχ hΓ _).mp hsf.symm (by rw [Map.splitOut_splitIn]; exact hz),
   fun z₁ z₂ h₁ _ => by
     change (M.toMap.splitSide hM.1 hχ Γ hΓ side).SameFace _ _ ↔ _
     rw [Map.splitSide_sameFace_inSide hM.1 hχ hΓ (by rw [Map.splitOut_splitIn]; exact h₁),
         Map.splitOut_splitIn, Map.splitOut_splitIn]⟩

/-- Steps 2–3 of `cutDrawnStripToRect`: from an vortex-free disk rendition `R_sub` of `S_sub` (with
`4 ≤ S_sub.sites.length`), adds a dummy 0-terminal center cell to obtain a cylindrical rendition
`R_rim`, refines it into `T_st : TracedMap S_sub R_rim`, and carves a fresh boundary cycle `r_rim`
around `T_st.outerFlag` to produce `M_rim`. Kept separate so `R_rim` stays opaque in
`cutDrawnStripToRect`. -/
private theorem stripTracedRim_exists {S_sub : Society} (hS_sub : S_sub.IsValid)
    {R_sub : Rendition} (hR_sub : R_sub.IsRendition S_sub)
    (hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3)
    (hΩ_len4 : 4 ≤ S_sub.sites.length) :
    ∃ (R_rim : Rendition) (_ : R_rim.IsRendition S_sub) (_ : R_rim.IsCylindrical)
      (T_st : TracedMap S_sub R_rim)
      (M_rim : NodeMap) (embR : Fin T_st.map.F → Fin M_rim.F) (r_rim : Fin M_rim.F),
      R_rim.center = 0 ∧
      R_rim.cells.length = R_sub.cells.length + 1 ∧
      (∀ h0 : 0 < R_rim.cells.length, (R_rim.cells[0]'h0).verts = [] ∧ (R_rim.cells[0]'h0).edges = []) ∧
      (∀ (i : Fin R_sub.cells.length) (hi : i.1 + 1 < R_rim.cells.length),
        (R_rim.cells[i.1 + 1]'hi).ports = R_sub.cells[i].ports ∧
        (R_rim.cells[i.1 + 1]'hi).verts = R_sub.cells[i].verts ∧
        (R_rim.cells[i.1 + 1]'hi).edges = R_sub.cells[i].edges) ∧
      (∀ u, R_rim.map.IsNode u ↔ R_sub.map.IsNode u) ∧
      M_rim.IsValid ∧ M_rim.eulerChar = T_st.map.eulerChar ∧
      (∀ u, M_rim.IsNode u ↔ T_st.map.IsNode u) ∧
      (∀ z, M_rim.lab (embR z) = T_st.map.lab z) ∧
      (∀ z, M_rim.t0 (embR z) = embR (T_st.map.t0 z)) ∧
      (∀ z, M_rim.t2 (embR z) = embR (T_st.map.t2 z)) ∧
      (∀ z₁ z₂, M_rim.SameEdge (embR z₁) (embR z₂) ↔ T_st.map.SameEdge z₁ z₂) ∧
      (∀ z, ¬ T_st.map.SameFace T_st.outerFlag z →
        M_rim.faceStep (embR z) = embR (T_st.map.faceStep z) ∧
        M_rim.faceLength (embR z) = T_st.map.faceLength z ∧
        (∀ w, M_rim.SameFace (embR z) (embR w) ↔ T_st.map.SameFace z w) ∧
        (∀ ps, T_st.map.AppearsAround z ps → M_rim.AppearsAround (embR z) ps)) ∧
      (∀ k (hk : k < S_sub.sites.length), M_rim.lab (M_rim.faceStep^[k] r_rim) = some (S_sub.sites[k]'hk)) ∧
      (∀ k, k < S_sub.sites.length → ∀ z : Fin T_st.map.F, ¬ M_rim.SameEdge (M_rim.faceStep^[k] r_rim) (embR z)) := by
  classical
  obtain ⟨ho_lt, ho_app⟩ := hR_sub.outer_appears
  obtain ⟨M1, emb1, f1, hM1_val, hM1_chi, hM1_node, hM1_lab, hM1_t0, hM1_t2, hM1_sv, hM1_se,
    hM1_unt, hM1_fl, hM1_app, hM1_dist, hM1_new, hM1_off⟩ :=
    NodeMap.addRimCycle hR_sub.map_valid hΩ_len4 hS_sub.2.1 ho_app
  let f_dummy : Fin M1.F := M1.t2 f1
  have hfl_ge4 : 4 ≤ M1.faceLength f1 := hM1_fl.symm ▸ hΩ_len4
  have hf1_simple : M1.IsSimpleFace f1 := by
    refine ⟨fun z hzf hzt2 => ?_, fun i j hij => by
      by_contra hne; exact hM1_dist ⟨i.1, hM1_fl ▸ i.2⟩ ⟨j.1, hM1_fl ▸ j.2⟩
        (fun e => hne (Fin.ext (Fin.mk.inj e))) hij⟩
    have hcorner : ∀ w : Fin M1.F, M1.SameFace f1 w →
        ∃ i : Fin (M1.faceLength f1), w = M1.faceStep^[i.1] f1 ∨ w = M1.t1 (M1.faceStep^[i.1] f1) := by
      intro w hwf
      rcases hM1_val.1.corner_orbit_split hwf with ⟨ho1, _⟩ | ⟨_, ho2⟩
      · obtain ⟨j, hj, rfl⟩ := hM1_val.1.exists_lt_faceLength_of_sameFaceOrbit ho1
        exact ⟨⟨j, hj⟩, Or.inl rfl⟩
      · obtain ⟨j, hj, hjeq⟩ := hM1_val.1.exists_lt_faceLength_of_sameFaceOrbit ho2
        exact ⟨⟨j, hj⟩, Or.inr (hM1_val.1.t1_injective (by rw [hM1_val.1.t1_t1]; exact hjeq.symm))⟩
    obtain ⟨i, hi⟩ := hcorner z hzf
    obtain ⟨j, hj⟩ := hcorner (M1.t2 z) hzt2
    have hvi : M1.SameVertex (M1.faceStep^[i.1] f1) z :=
      hi.elim (fun h => h ▸ M1.toMap.sameVertex_refl _) (fun h => h ▸ M1.toMap.sameVertex_t1 _)
    have hvj : M1.SameVertex (M1.faceStep^[j.1] f1) (M1.t2 z) :=
      hj.elim (fun h => h ▸ M1.toMap.sameVertex_refl _) (fun h => h ▸ M1.toMap.sameVertex_t1 _)
    have hij : i = j := by
      by_contra hne
      exact hM1_dist ⟨i.1, hM1_fl ▸ i.2⟩ ⟨j.1, hM1_fl ▸ j.2⟩
        (fun e => hne (Fin.ext (Fin.mk.inj e))) (hvi.trans ((M1.toMap.sameVertex_t2 z).trans hvj.symm))
    subst hij
    let w := M1.faceStep^[i.1] f1
    have ht2_eq : M1.t2 w = M1.t1 w := by
      rcases hi with h1 | h1 <;> rcases hj with h2 | h2
      · exact absurd (h2.trans h1.symm) (hM1_val.1.t2_ne z)
      · rw [h1] at h2; exact h2
      · have := congrArg M1.t2 h2; rw [hM1_val.1.t2_t2, h1] at this; exact this.symm
      · exact absurd (h2.trans h1.symm) (hM1_val.1.t2_ne z)
    let L := M1.faceLength f1
    have hLpos : 0 < L := by omega
    have hnext_sv : M1.SameVertex (M1.t0 w) (M1.faceStep^[(i.1 + 1) % L] f1) := by
      have h1 : M1.t1 (M1.t0 w) = M1.faceStep^[(i.1 + 1) % L] f1 := by
        dsimp only [w]
        rw [show M1.t1 (M1.t0 (M1.faceStep^[i.1] f1)) = M1.faceStep^[i.1 + 1] f1 from
          (Function.iterate_succ_apply' M1.faceStep i.1 f1).symm]
        exact (M1.toMap.faceStep_iterate_mod_faceLength f1 (i.1 + 1)).symm
      rw [← h1]; exact M1.toMap.sameVertex_t1 _
    have hprev_sv : M1.SameVertex (M1.t0 (M1.t1 w)) (M1.faceStep^[(i.1 + L - 1) % L] f1) := by
      have h1 : M1.faceStep (M1.faceStep^[(i.1 + L - 1) % L] f1) = w := by
        rw [← Function.iterate_succ_apply' M1.faceStep, ← M1.toMap.faceStep_iterate_mod_faceLength f1]
        dsimp only [w]
        have hmod : ((i.1 + L - 1) % L + 1) % L = i.1 := by
          rw [Nat.mod_add_mod, show i.1 + L - 1 + 1 = i.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        simpa [Nat.succ_eq_add_one, L] using congrArg (fun n => M1.faceStep^[n] f1) hmod
      have h2 := congrArg (fun x => M1.t0 (M1.t1 x)) h1
      simp only [Map.faceStep, hM1_val.1.t1_t1, hM1_val.1.t0_t0] at h2
      rw [h2]; exact M1.toMap.sameVertex_refl _
    have hsv_opp : M1.SameVertex (M1.faceStep^[(i.1 + 1) % L] f1) (M1.faceStep^[(i.1 + L - 1) % L] f1) := by
      refine hnext_sv.symm.trans ?_
      have hcomm : M1.t0 (M1.t1 w) = M1.t2 (M1.t0 w) := by rw [← ht2_eq, hM1_val.1.t0_t2]
      exact (M1.toMap.sameVertex_t2 (M1.t0 w)).trans (hcomm.symm ▸ hprev_sv)
    have hne_idx : (⟨(i.1 + 1) % L, by rw [← hM1_fl]; exact Nat.mod_lt _ hLpos⟩ : Fin S_sub.sites.length) ≠
        ⟨(i.1 + L - 1) % L, by rw [← hM1_fl]; exact Nat.mod_lt _ hLpos⟩ := by
      intro h
      have hv := congrArg Fin.val h; dsimp only at hv
      have hi_lt := i.2
      by_cases h1 : i.1 = 0
      · rw [h1] at hv
        simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < L by omega),
          Nat.mod_eq_of_lt (show L - 1 < L by omega)] at hv; omega
      · by_cases h2 : i.1 + 1 = L
        · rw [h2, Nat.mod_self] at hv
          have : (i.1 + L - 1) % L = L - 2 := by
            have : i.1 + L - 1 = (L - 2) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv
          have : (i.1 + L - 1) % L = i.1 - 1 := by
            have : i.1 + L - 1 = (i.1 - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
    exact hM1_dist _ _ hne_idx hsv_opp
  have hdummy_ne_f1 : ¬ M1.SameFace f_dummy f1 := fun h =>
    hf1_simple.1 f1 (M1.toMap.sameFace_refl f1) h.symm
  have hdummy_ne_cell : ∀ c ∈ R_sub.cells, ∀ hcf : c.face < R_sub.map.F,
      ¬ M1.SameFace f_dummy (emb1 ⟨c.face, hcf⟩) := by
    intro c hc hcf hsf
    have hne_o : ¬ R_sub.map.SameFace ⟨R_sub.outer, ho_lt⟩ ⟨c.face, hcf⟩ :=
      fun h => hR_sub.cell_ne_outer hc hcf ho_lt h.symm
    have hmem_rg : ∀ w : Fin M1.F, M1.SameFace (emb1 ⟨c.face, hcf⟩) w → ∃ u : Fin R_sub.map.F, w = emb1 u := by
      intro w hw
      have hiter : ∀ k, M1.faceStep^[k] (emb1 ⟨c.face, hcf⟩) = emb1 (R_sub.map.faceStep^[k] ⟨c.face, hcf⟩) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          have hne_k : ¬ R_sub.map.SameFace ⟨R_sub.outer, ho_lt⟩ (R_sub.map.faceStep^[k] ⟨c.face, hcf⟩) :=
            fun h => hne_o (h.trans (R_sub.map.toMap.sameFace_faceStep_iterate _ k).symm)
          exact (hM1_unt _ hne_k).1
      rcases hM1_val.1.corner_orbit_split hw with ⟨ho1, _⟩ | ⟨_, ho2⟩
      · obtain ⟨k, _, rfl⟩ := hM1_val.1.exists_lt_faceLength_of_sameFaceOrbit ho1
        exact ⟨_, hiter k⟩
      · obtain ⟨k, hkl, hkeq⟩ := hM1_val.1.exists_lt_faceLength_of_sameFaceOrbit ho2
        let Lc := M1.faceLength (emb1 ⟨c.face, hcf⟩)
        have hfl_pos : 0 < Lc := hM1_val.1.faceLength_pos _
        have hpred : M1.t0 (M1.faceStep^[(k + Lc - 1) % Lc] (emb1 ⟨c.face, hcf⟩)) = w := by
          have h1 : M1.faceStep (M1.faceStep^[(k + Lc - 1) % Lc] (emb1 ⟨c.face, hcf⟩)) =
              M1.faceStep^[k] (emb1 ⟨c.face, hcf⟩) := by
            rw [← Function.iterate_succ_apply' M1.faceStep, ← M1.toMap.faceStep_iterate_mod_faceLength]
            have hmod : ((k + Lc - 1) % Lc + 1) % Lc = k := by
              rw [Nat.mod_add_mod, show k + Lc - 1 + 1 = k + Lc by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hkl]
            simpa [Nat.succ_eq_add_one, Lc] using congrArg (fun n => M1.faceStep^[n] (emb1 ⟨c.face, hcf⟩)) hmod
          have h2 : M1.t1 (M1.t0 (M1.faceStep^[(k + Lc - 1) % Lc] (emb1 ⟨c.face, hcf⟩))) = M1.t1 w :=
            h1.trans hkeq
          exact hM1_val.1.t1_injective h2
        rw [← hpred, hiter, hM1_t0]
        exact ⟨_, rfl⟩
    obtain ⟨u, hu⟩ := hmem_rg f_dummy hsf.symm
    exact hM1_new ⟨0, by omega⟩ u (by simpa [f_dummy, ← hu] using M1.toMap.sameEdge_t2 f1)
  let c_dummy : Cell := ⟨[], [], [], f_dummy.1⟩
  let mapCell1 (c : Cell) : Cell :=
    if h : c.face < R_sub.map.F then ⟨c.ports, c.verts, c.edges, (emb1 ⟨c.face, h⟩).1⟩ else c
  let R_rim : Rendition := ⟨M1, f1.1, c_dummy :: R_sub.cells.map mapCell1, 0⟩
  have hR_rim : R_rim.IsRendition S_sub := by
    refine ⟨hM1_val, hM1_chi.trans hR_sub.map_sphere, fun v hv => hR_sub.node_lt ((hM1_node v).mp hv),
      ⟨f1.2, hM1_app⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · refine ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
          f_dummy.2, ⟨f_dummy, M1.toMap.sameFace_refl _, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
            fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨hnd, hpv, hlt, hcf, happ⟩ := hR_sub.cell_props hc0
        have hne_o : ¬ R_sub.map.SameFace ⟨R_sub.outer, ho_lt⟩ ⟨c0.face, hcf⟩ :=
          fun h => hR_sub.cell_ne_outer hc0 hcf ho_lt h.symm
        simp only [mapCell1, hcf, ↓reduceDIte]
        exact ⟨hnd, hpv, hlt, (emb1 ⟨c0.face, hcf⟩).2, (hM1_unt _ hne_o).2.2.2 _ happ⟩
    · intro c hc hcf ho
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hdummy_ne_f1
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
        have hcf0 := (hR_sub.cell_props hc0).2.2.2.1
        have hne_o : ¬ R_sub.map.SameFace ⟨R_sub.outer, ho_lt⟩ ⟨c0.face, hcf0⟩ :=
          fun h => hR_sub.cell_ne_outer hc0 hcf0 ho_lt h.symm
        simp only [mapCell1, hcf0, ↓reduceDIte] at hcf ⊢
        exact fun h => hM1_off ⟨c0.face, hcf0⟩ hne_o h.symm
    · intro i j hij hi hj
      rcases i with ⟨_ | i', hi'⟩ <;> rcases j with ⟨_ | j', hj'⟩
      · exact (hij rfl).elim
      · have hj0 : j' < R_sub.cells.length := by simpa [R_rim] using hj'
        have hcf := (hR_sub.cell_props (List.getElem_mem hj0)).2.2.2.1
        simp only [Fin.getElem_fin, R_rim, List.getElem_cons_zero, List.getElem_cons_succ,
          List.getElem_map, c_dummy, mapCell1, hcf, ↓reduceDIte]
        exact hdummy_ne_cell _ (List.getElem_mem hj0) hcf
      · have hi0 : i' < R_sub.cells.length := by simpa [R_rim] using hi'
        have hcf := (hR_sub.cell_props (List.getElem_mem hi0)).2.2.2.1
        simp only [Fin.getElem_fin, R_rim, List.getElem_cons_zero, List.getElem_cons_succ,
          List.getElem_map, c_dummy, mapCell1, hcf, ↓reduceDIte]
        exact fun h => hdummy_ne_cell _ (List.getElem_mem hi0) hcf h.symm
      · have hi0 : i' < R_sub.cells.length := by simpa [R_rim] using hi'
        have hj0 : j' < R_sub.cells.length := by simpa [R_rim] using hj'
        have hne : (⟨i', hi0⟩ : Fin R_sub.cells.length) ≠ ⟨j', hj0⟩ :=
          fun h => hij (Fin.ext (by have hval : i' = j' := Fin.mk.inj h; dsimp only; omega))
        have hcfi := (hR_sub.cell_props (List.getElem_mem hi0)).2.2.2.1
        have hcfj := (hR_sub.cell_props (List.getElem_mem hj0)).2.2.2.1
        have hne_o : ¬ R_sub.map.SameFace ⟨R_sub.outer, ho_lt⟩ ⟨R_sub.cells[i'].face, hcfi⟩ :=
          fun h => hR_sub.cell_ne_outer (List.getElem_mem hi0) hcfi ho_lt h.symm
        simp only [Fin.getElem_fin, R_rim, List.getElem_cons_succ, List.getElem_map,
          mapCell1, hcfi, hcfj, ↓reduceDIte]
        rw [(hM1_unt _ hne_o).2.2.1]
        exact hR_sub.cells_face_disjoint hne hcfi hcfj
    · intro c hc e he
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.not_mem_nil he).elim
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
        have hcf := (hR_sub.cell_props hc0).2.2.2.1
        simp only [mapCell1, hcf, ↓reduceDIte] at he ⊢
        exact hR_sub.edge_ends_in_cell hc0 he
    · intro e he
      obtain ⟨i, hi_mem, hi_uniq⟩ := hR_sub.2.2.2.2.2.2.2.2.1 e he
      have hcf := (hR_sub.cell_props (List.getElem_mem i.2)).2.2.2.1
      refine ⟨⟨i.1 + 1, by simp [R_rim, i.2]⟩, ?_, ?_⟩
      · simp only [Fin.getElem_fin, R_rim, List.getElem_cons_succ, List.getElem_map, mapCell1, hcf, ↓reduceDIte]
        exact hi_mem
      · intro i' hi'
        rcases i' with ⟨_ | k, hk⟩
        · exact (List.not_mem_nil hi').elim
        · have hk0 : k < R_sub.cells.length := by simpa [R_rim] using hk
          have hcfk := (hR_sub.cell_props (List.getElem_mem hk0)).2.2.2.1
          simp only [Fin.getElem_fin, R_rim, List.getElem_cons_succ, List.getElem_map, mapCell1, hcfk, ↓reduceDIte] at hi'
          have := hi_uniq ⟨k, hk0⟩ hi'
          exact Fin.ext (by have hval : k = i.1 := congrArg Fin.val this; dsimp only; omega)
    · intro v hv
      rcases hR_sub.2.2.2.2.2.2.2.2.2.1 v hv with hnode | ⟨c0, hc0, hvc⟩
      · exact Or.inl ((hM1_node v).mpr hnode)
      · have hcf := (hR_sub.cell_props hc0).2.2.2.1
        refine Or.inr ⟨mapCell1 c0, List.mem_cons_of_mem _ (List.mem_map_of_mem hc0), ?_⟩
        simp only [mapCell1, hcf, ↓reduceDIte]; exact hvc
    · intro c hc v hv hnode
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.not_mem_nil hv).elim
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
        have hcf := (hR_sub.cell_props hc0).2.2.2.1
        simp only [mapCell1, hcf, ↓reduceDIte] at hv ⊢
        exact hR_sub.node_in_cell_is_port hc0 hv ((hM1_node v).mp hnode)
    · intro i j hij v hvi hvj
      rcases i with ⟨_ | i', hi'⟩
      · exact (List.not_mem_nil hvi).elim
      · rcases j with ⟨_ | j', hj'⟩
        · exact (List.not_mem_nil hvj).elim
        · have hi0 : i' < R_sub.cells.length := by simpa [R_rim] using hi'
          have hj0 : j' < R_sub.cells.length := by simpa [R_rim] using hj'
          have hcfi := (hR_sub.cell_props (List.getElem_mem hi0)).2.2.2.1
          have hcfj := (hR_sub.cell_props (List.getElem_mem hj0)).2.2.2.1
          simp only [Fin.getElem_fin, R_rim, List.getElem_cons_succ, List.getElem_map, mapCell1, hcfi, hcfj, ↓reduceDIte] at hvi hvj
          have hne : (⟨i', hi0⟩ : Fin R_sub.cells.length) ≠ ⟨j', hj0⟩ :=
            fun h => hij (Fin.ext (by have hval : i' = j' := Fin.mk.inj h; dsimp only; omega))
          exact (hM1_node v).mpr (hR_sub.shared_vert_is_node hne hvi hvj)
  have hR_rim_cyl : R_rim.IsCylindrical := by
    refine ⟨by simp [R_rim], fun i hi => ?_⟩
    rcases i with ⟨_ | i', hi'⟩
    · exact (hi rfl).elim
    · have hi0 : i' < R_sub.cells.length := by simpa [R_rim] using hi'
      have hcf := (hR_sub.cell_props (List.getElem_mem hi0)).2.2.2.1
      simp only [Fin.getElem_fin, R_rim, List.getElem_cons_succ, List.getElem_map, mapCell1, hcf, ↓reduceDIte]
      exact hR_sub_ord _ (List.getElem_mem hi0)
  obtain ⟨T_st⟩ := exists_tracedMap hR_rim hR_rim_cyl
  obtain ⟨M_rim, embR, f_rim, hMr_val, hMr_chi, hMr_node, hMr_lab, hMr_t0, hMr_t2, _, hMr_se,
    hMr_unt, hMr_fl, hMr_app, _, hMr_new, _⟩ :=
    NodeMap.addRimCycle T_st.valid hΩ_len4 hS_sub.2.1 T_st.outer_appears
  obtain ⟨r_rim, hr_sf, pos_r, hpos_sm, hpos_lt, hpos_lab⟩ := hMr_app
  have hfl_r : M_rim.faceLength r_rim = S_sub.sites.length :=
    (hMr_val.1.faceLength_eq_of_sameFace hr_sf).trans hMr_fl
  have hpos_eq : ∀ i : Fin S_sub.sites.length, pos_r i = i.1 := by
    have hge : ∀ k (hk : k < S_sub.sites.length), k ≤ pos_r ⟨k, hk⟩ := fun k => by
      induction k with
      | zero => intros; omega
      | succ k ih =>
        intro hk
        have := hpos_sm (show (⟨k, by omega⟩ : Fin S_sub.sites.length) < ⟨k + 1, hk⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
        have := ih (by omega); omega
    have hle : ∀ k (hk : k < S_sub.sites.length), pos_r ⟨S_sub.sites.length - 1 - k, by omega⟩ ≤ S_sub.sites.length - 1 - k := fun k => by
      induction k with
      | zero =>
        intro _
        have h0 := hpos_lt ⟨S_sub.sites.length - 1, by omega⟩
        rw [hfl_r] at h0; simp only [Nat.sub_zero]; omega
      | succ k ih =>
        intro hk
        have h1 := hpos_sm (show (⟨S_sub.sites.length - 1 - (k + 1), by omega⟩ : Fin S_sub.sites.length) <
          ⟨S_sub.sites.length - 1 - k, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have h2 := ih (by omega); omega
    intro i
    have hi_lt := i.2
    have h1 := hge i.1 hi_lt
    have hEq1 : (⟨i.1, hi_lt⟩ : Fin S_sub.sites.length) = i := Fin.ext rfl
    rw [hEq1] at h1
    have h2 := hle (S_sub.sites.length - 1 - i.1) (by omega)
    have hEq2 : (⟨S_sub.sites.length - 1 - (S_sub.sites.length - 1 - i.1), by omega⟩ : Fin S_sub.sites.length) = i :=
      Fin.ext (by dsimp only; omega)
    rw [hEq2] at h2
    have h3 : S_sub.sites.length - 1 - (S_sub.sites.length - 1 - i.1) = i.1 := by omega
    omega
  have hr_lab : ∀ k (hk : k < S_sub.sites.length), M_rim.lab (M_rim.faceStep^[k] r_rim) = some (S_sub.sites[k]'hk) := fun k hk => by
    have := hpos_lab ⟨k, hk⟩; rwa [hpos_eq ⟨k, hk⟩] at this
  have hr_new : ∀ k (hk : k < S_sub.sites.length), ∀ z : Fin T_st.map.F,
      ¬ M_rim.SameEdge (M_rim.faceStep^[k] r_rim) (embR z) := by
    intro k hk z
    have hsf_k : M_rim.SameFace f_rim (M_rim.faceStep^[k] r_rim) :=
      hr_sf.trans (M_rim.toMap.sameFace_faceStep_iterate r_rim k)
    rcases hMr_val.1.corner_orbit_split hsf_k with ⟨ho1, _⟩ | ⟨_, ho2⟩
    · obtain ⟨j, hj, hjeq⟩ := hMr_val.1.exists_lt_faceLength_of_sameFaceOrbit ho1
      rw [← hjeq]; exact hMr_new ⟨j, hMr_fl ▸ hj⟩ z
    · obtain ⟨j, hj, hjeq⟩ := hMr_val.1.exists_lt_faceLength_of_sameFaceOrbit ho2
      let L := M_rim.faceLength f_rim
      have hLpos : 0 < L := hMr_val.1.faceLength_pos f_rim
      let jp := (j + L - 1) % L
      have hjp : jp < L := Nat.mod_lt _ hLpos
      have hstep : M_rim.faceStep (M_rim.faceStep^[jp] f_rim) = M_rim.faceStep^[j] f_rim := by
        rw [← Function.iterate_succ_apply' M_rim.faceStep, ← M_rim.toMap.faceStep_iterate_mod_faceLength f_rim]
        have hmod : (jp + 1) % L = j := by
          dsimp only [jp]; rw [Nat.mod_add_mod, show j + L - 1 + 1 = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        simpa [Nat.succ_eq_add_one, L] using congrArg (fun n => M_rim.faceStep^[n] f_rim) hmod
      have ht0_eq : M_rim.t0 (M_rim.faceStep^[jp] f_rim) = M_rim.faceStep^[k] r_rim :=
        hMr_val.1.t1_injective (hstep.trans hjeq)
      rw [← ht0_eq]
      exact fun hse => hMr_new ⟨jp, hMr_fl ▸ hjp⟩ z ((M_rim.toMap.sameEdge_t0 _).trans hse)
  exact ⟨R_rim, hR_rim, hR_rim_cyl, T_st, M_rim, embR, r_rim, rfl, by simp [R_rim],
    fun _ => ⟨rfl, rfl⟩,
    fun i _ => by
      have hcf := (hR_sub.cell_props (List.getElem_mem i.2)).2.2.2.1
      simp [R_rim, mapCell1, hcf],
    hM1_node, hMr_val, hMr_chi, hMr_node, hMr_lab, hMr_t0, hMr_t2, hMr_se, hMr_unt, hr_lab, hr_new⟩

/-- Public packaged existence wrapper for `StripTracedRimData`. -/
public theorem stripTracedRim_exists_data {S_sub : Society} (hS_sub : S_sub.IsValid)
    {R_sub : Rendition} (hR_sub : R_sub.IsRendition S_sub)
    (hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3)
    (hΩ_len4 : 4 ≤ S_sub.sites.length) :
    Nonempty (StripTracedRimData S_sub R_sub) := by
  obtain ⟨R_rim, h1, h2, T_st, M_rim, embR, r_rim, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17⟩ := stripTracedRim_exists hS_sub hR_sub hR_sub_ord hΩ_len4
  exact ⟨⟨R_rim, h1, h2, T_st, M_rim, embR, r_rim, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17⟩⟩

/-- Helper: any two flags at a node `u ∉ bdry_sub` lie on the same `SameFaceSide` of `Γ_rect`. -/
private lemma node_sameSide_off_bdry
    {M_rim : NodeMap} (hMr_val : M_rim.IsValid)
    {Γ_rect : List (Fin M_rim.F)} {bdry_sub : List ℕ}
    (hΓ_labs : ∀ q : Fin Γ_rect.length,
      (∃ h1 : q.1 < bdry_sub.length, M_rim.lab Γ_rect[q] = some (bdry_sub[q.1]'h1)) ∧
      (∃ h2 : (q.1 + 1) % Γ_rect.length < bdry_sub.length,
        M_rim.lab (M_rim.t0 Γ_rect[q]) = some (bdry_sub[(q.1 + 1) % Γ_rect.length]'h2)))
    (u : ℕ) (z₁ z₂ : Fin M_rim.F)
    (hl1 : M_rim.lab z₁ = some u) (hl2 : M_rim.lab z₂ = some u) (hnotb : u ∉ bdry_sub) :
    M_rim.SameFaceSide Γ_rect z₁ z₂ := by
  have hsv : M_rim.SameVertex z₁ z₂ := hMr_val.2.2 z₁ z₂ u hl1 hl2
  have hnot_on : ∀ w : Fin M_rim.F, M_rim.SameVertex z₁ w → ¬ M_rim.OnCycle Γ_rect w := by
    intro w hvw ⟨c, hc, hse⟩
    have hlw : M_rim.lab w = some u := (hMr_val.lab_eq_of_sameVertex hvw).symm.trans hl1
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨⟨h1, hlab1⟩, ⟨h2, hlab2⟩⟩ := hΓ_labs ⟨q, hq⟩
    have hmem_b : u ∈ bdry_sub := by
      rcases (M_rim.toMap.sameEdge_iff hMr_val.1).mp hse with h | h | h | h
      · have heq := hlab1.symm.trans (h ▸ hlw); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem h1
      · have heq := hlab2.symm.trans (h ▸ hlw); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem h2
      · have heq := hlab1.symm.trans ((hMr_val.2.1 _).2.symm.trans (h ▸ hlw)); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem h1
      · have h3 : M_rim.lab (M_rim.t0 (M_rim.t2 (Γ_rect[q]'hq))) = some u := h ▸ hlw
        rw [hMr_val.1.t0_t2, (hMr_val.2.1 _).2] at h3
        have heq := hlab2.symm.trans h3; rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem h2
    exact hnotb hmem_b
  have hgen : ∀ a b : Fin M_rim.F, Relation.EqvGen M_rim.vStep a b → M_rim.SameVertex z₁ a →
      M_rim.SameFaceSide Γ_rect a b := by
    intro a b h
    induction h with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm _ _ h' ih => intro hzb; exact (ih (hzb.trans (Map.sameVertex_iff_eqvGen.mpr h').symm)).symm
    | trans _ _ _ h1 _ ih1 ih2 =>
      intro hza
      exact Relation.EqvGen.trans _ _ _ (ih1 hza) (ih2 (hza.trans (Map.sameVertex_iff_eqvGen.mpr h1)))
    | rel a b hab =>
      intro hza
      rcases hab with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on a hza⟩)
  exact hgen z₁ z₂ (Map.sameVertex_iff_eqvGen.mp hsv) (M_rim.toMap.sameVertex_refl _)

/-- Helper: if a path `P_sub` in `S_sub` has all interior vertices off `bdry_sub` and its first
edge's cell lies on `targetSide` of `Γ_rect`, then every cell owning an edge of `P_sub` lies on
`targetSide` of `Γ_rect`. -/
private lemma rail_cells_uniform_side
    {S_sub : Society} {R_sub : Rendition} (hR_sub : R_sub.IsRendition S_sub)
    {M_rim : NodeMap} {Γ_rect : List (Fin M_rim.F)} {bdry_sub : List ℕ}
    (cellFaceR : Fin R_sub.cells.length → Fin M_rim.F)
    (hcell_app_rim : ∀ i : Fin R_sub.cells.length, M_rim.AppearsAround (cellFaceR i) R_sub.cells[i].ports)
    (hnode_sameSide_off_bdry : ∀ u z₁ z₂, M_rim.lab z₁ = some u → M_rim.lab z₂ = some u → u ∉ bdry_sub →
      M_rim.SameFaceSide Γ_rect z₁ z₂)
    {P_sub : Path} (hP : P_sub.IsPathIn S_sub.graph {v | v < S_sub.graph.n} {e | e < S_sub.graph.m})
    (hP_len2 : 2 ≤ P_sub.verts.length)
    (hinner_not_b : ∀ u ∈ P_sub.inner, u ∉ bdry_sub)
    (targetSide : Fin M_rim.F)
    (hstart : ∃ z0 : Fin M_rim.F, M_rim.lab z0 = some P_sub.first ∧ ¬ M_rim.OnCycle Γ_rect z0 ∧
      M_rim.SameFaceSide Γ_rect z0 targetSide ∧
      ∃ (i0 : Fin R_sub.cells.length), P_sub.edges[0]'(by have := hP.2.2.1; omega) ∈ R_sub.cells[i0].edges ∧
        M_rim.SameFace z0 (cellFaceR i0)) :
    ∀ i : Fin R_sub.cells.length, (∃ e ∈ P_sub.edges, e ∈ R_sub.cells[i].edges) →
      M_rim.SameFaceSide Γ_rect (cellFaceR i) targetSide := by
  obtain ⟨z0, _, _, hz0_side, i0, hi0_e0, hz0_sf⟩ := hstart
  have hall_t : ∀ t (ht : t < P_sub.edges.length) (i : Fin R_sub.cells.length),
      P_sub.edges[t]'ht ∈ R_sub.cells[i].edges → M_rim.SameFaceSide Γ_rect (cellFaceR i) targetSide := by
    intro t
    induction t with
    | zero =>
      intro ht i hi_mem
      have hi_eq : i = i0 := by
        obtain ⟨_, _, huniq⟩ := hR_sub.2.2.2.2.2.2.2.2.1 _ (hP.2.2.2.2 ⟨0, ht⟩).1
        exact (huniq i hi_mem).trans (huniq i0 hi0_e0).symm
      subst hi_eq
      have hsf : M_rim.SameFaceSide Γ_rect (cellFaceR i) z0 :=
        (Map.sameFace_iff_eqvGen.mp hz0_sf.symm).mono fun _ _ f => Or.inl f
      exact Relation.EqvGen.trans _ _ _ hsf hz0_side
    | succ t ih =>
      intro ht i hi_mem
      have hprev_lt : t < P_sub.edges.length := by omega
      obtain ⟨hlt_p, _, hJp⟩ := hP.2.2.2.2 ⟨t, hprev_lt⟩
      obtain ⟨hlt_c, _, hJc⟩ := hP.2.2.2.2 ⟨t + 1, ht⟩
      obtain ⟨ip, hip_mem, _⟩ := hR_sub.2.2.2.2.2.2.2.2.1 _ hlt_p
      have hip_side : M_rim.SameFaceSide Γ_rect (cellFaceR ip) targetSide := ih hprev_lt ip hip_mem
      by_cases hsame : i = ip
      · exact hsame ▸ hip_side
      · have hEL := hP.2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : t < P_sub.verts.length),
            List.getD_eq_getElem _ _ (by omega : t + 1 < P_sub.verts.length)] at hJp
        rw [List.getD_eq_getElem _ _ (by omega : t + 1 < P_sub.verts.length),
            List.getD_eq_getElem _ _ (by omega : t + 1 + 1 < P_sub.verts.length)] at hJc
        simp only [Fin.getElem_fin] at hJp hJc
        let w := P_sub.verts[t + 1]'(by omega)
        have hw_ip : w ∈ R_sub.cells[ip].verts := by
          obtain ⟨_, hv1, hv2⟩ := hR_sub.edge_ends_in_cell (List.getElem_mem ip.2) hip_mem
          dsimp only [w]
          rcases hJp with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2 ▸ hv2
          · exact h1 ▸ hv1
        have hw_i : w ∈ R_sub.cells[i].verts := by
          obtain ⟨_, hv1, hv2⟩ := hR_sub.edge_ends_in_cell (List.getElem_mem i.2) hi_mem
          dsimp only [w]
          rcases hJc with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1 ▸ hv1
          · exact h2 ▸ hv2
        have hw_node : R_sub.map.IsNode w := hR_sub.shared_vert_is_node hsame hw_i hw_ip
        have hw_port_i : w ∈ R_sub.cells[i].ports := hR_sub.node_in_cell_is_port (List.getElem_mem i.2) hw_i hw_node
        have hw_port_ip : w ∈ R_sub.cells[ip].ports := hR_sub.node_in_cell_is_port (List.getElem_mem ip.2) hw_ip hw_node
        have hw_in : w ∈ P_sub.inner := by
          refine (Path.mem_inner_iff hP.2.1 hP.1 w).mpr ⟨List.getElem_mem _, ?_, ?_⟩
          · intro hf; unfold Path.first at hf
            rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hf
            have := (List.Nodup.getElem_inj_iff hP.2.1).mp hf; omega
          · intro hl; unfold Path.last at hl
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
            have := (List.Nodup.getElem_inj_iff hP.2.1).mp hl; omega
        obtain ⟨ri, hri_sf, posi, _, _, hlabi⟩ := hcell_app_rim i
        obtain ⟨rip, hrip_sf, posip, _, _, hlabip⟩ := hcell_app_rim ip
        obtain ⟨qi, hqi, hqi_eq⟩ := List.mem_iff_getElem.mp hw_port_i
        obtain ⟨qip, hqip, hqip_eq⟩ := List.mem_iff_getElem.mp hw_port_ip
        let zi := M_rim.faceStep^[posi ⟨qi, hqi⟩] ri
        let zip := M_rim.faceStep^[posip ⟨qip, hqip⟩] rip
        have hzi_sf : M_rim.SameFaceSide Γ_rect (cellFaceR i) zi :=
          (Map.sameFace_iff_eqvGen.mp (hri_sf.trans (M_rim.toMap.sameFace_faceStep_iterate ri _))).mono fun _ _ f => Or.inl f
        have hzip_sf : M_rim.SameFaceSide Γ_rect zip (cellFaceR ip) :=
          (Map.sameFace_iff_eqvGen.mp (hrip_sf.trans (M_rim.toMap.sameFace_faceStep_iterate rip _)).symm).mono fun _ _ f => Or.inl f
        have hzi_zip : M_rim.SameFaceSide Γ_rect zi zip :=
          hnode_sameSide_off_bdry w zi zip (hqi_eq ▸ hlabi ⟨qi, hqi⟩) (hqip_eq ▸ hlabip ⟨qip, hqip⟩) (hinner_not_b w hw_in)
        exact Relation.EqvGen.trans _ _ _ hzi_sf (Relation.EqvGen.trans _ _ _ hzi_zip (Relation.EqvGen.trans _ _ _ hzip_sf hip_side))
  intro i ⟨e, heP, hei⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp heP
  exact hall_t t ht i hei

private structure CutStripCtx (S : Society) (Z : Finset ℕ) (m : ℕ) (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by omega)) where
  hS : S.IsValid
  hrails_path : ∀ k : Fin m, (st.rails k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  hrails_proper : ∀ k : Fin m, ∀ v ∈ (st.rails k).inner, v ∉ S.sites
  hrails_disj : ∀ a b : Fin m, a ≠ b →
    Disjoint {v | v ∈ (st.rails a).verts} {v | v ∈ (st.rails b).verts}
  S_sub : Society
  embS : SocietyEmbed S_sub S.graph st.V_st st.E_st (st.X' ++ st.Y')
  vInv : ℕ → ℕ
  eInv : ℕ → ℕ
  R_sub : Rendition
  hS_sub : S_sub.IsValid
  hvL : ∀ u < S_sub.graph.n, vInv (embS.vEmb u) = u
  hvR : ∀ v ∈ st.V_st, embS.vEmb (vInv v) = v ∧ vInv v < S_sub.graph.n
  heR : ∀ e ∈ st.E_st, embS.eEmb (eInv e) = e ∧ eInv e < S_sub.graph.m
  hR_sub : R_sub.IsRendition S_sub
  hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3
  R_rim : Rendition
  hR_rim : R_rim.IsRendition S_sub
  hR_rim_cyl : R_rim.IsCylindrical
  T_st : TracedMap S_sub R_rim
  M_rim : NodeMap
  embR : Fin T_st.map.F → Fin M_rim.F
  r_rim : Fin M_rim.F
  hR_rim_c0 : R_rim.center = 0
  hR_rim_len : R_rim.cells.length = R_sub.cells.length + 1
  hM1_node : ∀ u, R_rim.map.IsNode u ↔ R_sub.map.IsNode u
  hMr_val : M_rim.IsValid
  hMr_chi2 : M_rim.eulerChar = 2
  hMr_node : ∀ u, M_rim.IsNode u ↔ T_st.map.IsNode u
  hMr_lab : ∀ z, M_rim.lab (embR z) = T_st.map.lab z
  hMr_t0 : ∀ z, M_rim.t0 (embR z) = embR (T_st.map.t0 z)
  hMr_se : ∀ a b, M_rim.SameEdge (embR a) (embR b) ↔ T_st.map.SameEdge a b
  hMr_unt : ∀ f, ¬ T_st.map.SameFace T_st.outerFlag f →
    M_rim.faceStep (embR f) = embR (T_st.map.faceStep f) ∧
    (∀ f', M_rim.SameFace (embR f) (embR f') ↔ T_st.map.SameFace f f')
  hr_lab : ∀ q (hq : q < S_sub.sites.length), M_rim.lab (M_rim.faceStep^[q] r_rim) = some (S_sub.sites[q]'hq)
  hr_new : ∀ q (_ : q < S_sub.sites.length) (z : Fin T_st.map.F), ¬ M_rim.SameEdge (M_rim.faceStep^[q] r_rim) (embR z)
  hpull_path : ∀ k : Fin m, (pullPath vInv eInv (st.rails k)).IsPathIn S_sub.graph {v | v < S_sub.graph.n} {e | e < S_sub.graph.m}
  hpull_first : ∀ k : Fin m, (pullPath vInv eInv (st.rails k)).first = vInv (st.rails k).first
  hpull_last : ∀ k : Fin m, (pullPath vInv eInv (st.rails k)).last = vInv (st.rails k).last
  hpull_len2 : ∀ k : Fin m, 2 ≤ (pullPath vInv eInv (st.rails k)).verts.length
  hsite_node : ∀ u ∈ S_sub.sites, R_rim.map.IsNode u
  hpull_first_site : ∀ k : Fin m, (pullPath vInv eInv (st.rails k)).first ∈ S_sub.sites
  hx1_mem : (st.rails ⟨1, by omega⟩).first ∈ st.X'
  hxR_mem : (st.rails ⟨m - 2, by omega⟩).first ∈ st.X'
  hyR_mem : (st.rails ⟨m - 2, by omega⟩).last ∈ st.Y'
  hy1_mem : (st.rails ⟨1, by omega⟩).last ∈ st.Y'
  hi_mono : ∀ a b : Fin m, a < b → st.X'.idxOf (st.rails a).first < st.X'.idxOf (st.rails b).first
  hj_anti : ∀ a b : Fin m, a < b → st.Y'.idxOf (st.rails b).last < st.Y'.idxOf (st.rails a).last
  hi1R : st.X'.idxOf (st.rails ⟨1, by omega⟩).first < st.X'.idxOf (st.rails ⟨m - 2, by omega⟩).first
  hiR_lt : st.X'.idxOf (st.rails ⟨m - 2, by omega⟩).first < st.X'.length
  hjR1 : st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last < st.Y'.idxOf (st.rails ⟨1, by omega⟩).last
  hj1_lt : st.Y'.idxOf (st.rails ⟨1, by omega⟩).last < st.Y'.length
  hS_sites_len : S_sub.sites.length = st.X'.length + st.Y'.length
  hS_sites_getX : ∀ idx (hidx : idx < st.X'.length), S_sub.sites[idx]'(by omega) = vInv (st.X'[idx]'hidx)
  ΦR : List (Fin T_st.map.F)
  ndsR : List ℕ
  hndsR_len : ndsR.length = ΦR.length + 1
  hndsR_iff : ∀ u, u ∈ ndsR ↔ u ∈ (pullPath vInv eInv (st.rails ⟨m - 2, by omega⟩)).verts ∧ R_rim.map.IsNode u
  hΦR_spec : ∀ k : Fin ΦR.length,
    T_st.map.lab ΦR[k] = some (ndsR[k.1]'(by omega)) ∧
    T_st.map.lab (T_st.map.t0 ΦR[k]) = some (ndsR[k.1 + 1]'(by omega))
  ΦL : List (Fin T_st.map.F)
  ndsL : List ℕ
  hndsL_len : ndsL.length = ΦL.length + 1
  hndsL_iff : ∀ u, u ∈ ndsL ↔ u ∈ (pullPath vInv eInv (st.rails ⟨1, by omega⟩)).reverse.verts ∧ R_rim.map.IsNode u
  hΦL_spec : ∀ k : Fin ΦL.length,
    T_st.map.lab ΦL[k] = some (ndsL[k.1]'(by omega)) ∧
    T_st.map.lab (T_st.map.t0 ΦL[k]) = some (ndsL[k.1 + 1]'(by omega))
  inX : List ℕ
  inY : List ℕ
  inR : List ℕ
  inL : List ℕ
  bdry : List ℕ
  bdry_sub : List ℕ
  rimX : List (Fin M_rim.F)
  rimY : List (Fin M_rim.F)
  Γ_rect : List (Fin M_rim.F)
  hinX_def : inX = (List.range (st.X'.idxOf (st.rails ⟨m - 2, by omega⟩).first - st.X'.idxOf (st.rails ⟨1, by omega⟩).first - 1)).map
    fun d => st.X'.getD (st.X'.idxOf (st.rails ⟨1, by omega⟩).first + 1 + d) 0
  hinY_def : inY = (List.range (st.Y'.idxOf (st.rails ⟨1, by omega⟩).last - st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last - 1)).map
    fun d => st.Y'.getD (st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last + 1 + d) 0
  hbdry_def : bdry = [(st.rails ⟨1, by omega⟩).first] ++ inX ++ [(st.rails ⟨m - 2, by omega⟩).first] ++
    inR ++ [(st.rails ⟨m - 2, by omega⟩).last] ++ inY ++ [(st.rails ⟨1, by omega⟩).last] ++ inL
  hbdry_sub_def : bdry_sub = bdry.map vInv
  hrimX_def : rimX = (List.range (st.X'.idxOf (st.rails ⟨m - 2, by omega⟩).first - st.X'.idxOf (st.rails ⟨1, by omega⟩).first)).map
    fun d => M_rim.faceStep^[st.X'.idxOf (st.rails ⟨1, by omega⟩).first + d] r_rim
  hrimY_def : rimY = (List.range (st.Y'.idxOf (st.rails ⟨1, by omega⟩).last - st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last)).map
    fun d => M_rim.faceStep^[st.X'.length + st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last + d] r_rim
  hΓ_def : Γ_rect = rimX ++ ΦR.map embR ++ rimY ++ ΦL.map embR
  hX_slice : Wall.subSlice st.X' (st.X'.idxOf (st.rails ⟨1, by omega⟩).first) (st.X'.idxOf (st.rails ⟨m - 2, by omega⟩).first) =
    [(st.rails ⟨1, by omega⟩).first] ++ inX ++ [(st.rails ⟨m - 2, by omega⟩).first]
  hY_slice : Wall.subSlice st.Y' (st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last) (st.Y'.idxOf (st.rails ⟨1, by omega⟩).last) =
    [(st.rails ⟨m - 2, by omega⟩).last] ++ inY ++ [(st.rails ⟨1, by omega⟩).last]
  hinX_sub : ∀ v ∈ inX, v ∈ st.X'
  hinY_sub : ∀ v ∈ inY, v ∈ st.Y'
  hinR_sub_inner : ∀ v ∈ inR, v ∈ (st.rails ⟨m - 2, by omega⟩).inner
  hinL_sub_inner : ∀ v ∈ inL, v ∈ (st.rails ⟨1, by omega⟩).inner
  hbdry_nd : bdry.Nodup
  hbdry_sub_V : ∀ v ∈ bdry, v ∈ st.V_st
  hΓ_len_pos : 0 < Γ_rect.length
  hbdry_len : bdry.length = Γ_rect.length
  hΓ_labs : ∀ q : Fin Γ_rect.length,
    M_rim.lab Γ_rect[q] = some (bdry_sub[q.1]'(by simp [hbdry_sub_def, hbdry_len])) ∧
    M_rim.lab (M_rim.t0 Γ_rect[q]) = some (bdry_sub[(q.1 + 1) % Γ_rect.length]'(by
      simp only [hbdry_sub_def, List.length_map, hbdry_len]; exact Nat.mod_lt _ hΓ_len_pos))
  hΓ_cyc : M_rim.IsCycle Γ_rect
  z_rim0 : Fin M_rim.F
  hz_rim0_def : z_rim0 = M_rim.faceStep^[st.X'.idxOf (st.rails ⟨1, by omega⟩).first] r_rim
  hz_rim0_mem : z_rim0 ∈ Γ_rect
  side : Fin M_rim.F
  hside_def : side = M_rim.t2 z_rim0
  hrim_not_side : ¬ onChosenSide M_rim.toMap Γ_rect side r_rim
  M_sp : NodeMap
  f_sp : Fin M_sp.F
  splitIn : (z : Fin M_rim.F) → (onChosenSide M_rim.toMap Γ_rect side z ∨ M_rim.OnCycle Γ_rect z) → Fin M_sp.F
  hMsp_val : M_sp.IsValid
  hMsp_chi : M_sp.eulerChar = 2
  hfsp_simple : M_sp.toMap.IsSimpleFace f_sp
  hMsp_node_iff : ∀ u, M_sp.IsNode u ↔ ∃ z : Fin M_rim.F,
    (onChosenSide M_rim.toMap Γ_rect side z ∨ M_rim.OnCycle Γ_rect z) ∧ M_rim.lab z = some u
  hMsp_app : ∀ (f : Fin M_rim.F) (hf : onChosenSide M_rim.toMap Γ_rect side f) (ports : List ℕ),
    M_rim.AppearsAround f ports → M_sp.AppearsAround (splitIn f (Or.inl hf)) ports
  hMsp_ne_bdry : ∀ (f : Fin M_rim.F) (hf : onChosenSide M_rim.toMap Γ_rect side f),
    ¬ M_sp.SameFace (splitIn f (Or.inl hf)) f_sp
  hMsp_sf : ∀ (f₁ f₂ : Fin M_rim.F) (hf₁ : onChosenSide M_rim.toMap Γ_rect side f₁)
      (hf₂ : onChosenSide M_rim.toMap Γ_rect side f₂),
    M_sp.SameFace (splitIn f₁ (Or.inl hf₁)) (splitIn f₂ (Or.inl hf₂)) ↔ M_rim.SameFace f₁ f₂
  hMsp_node_lt : ∀ u, M_sp.IsNode u → u < S_sub.graph.n
  hMrect_val : ({ toMap := M_sp.toMap, lab := fun z => (M_sp.lab z).map embS.vEmb } : NodeMap).IsValid
  hMrect_chi : ({ toMap := M_sp.toMap, lab := fun z => (M_sp.lab z).map embS.vEmb } : NodeMap).eulerChar = 2
  hMrect_ori : ({ toMap := M_sp.toMap, lab := fun z => (M_sp.lab z).map embS.vEmb } : NodeMap).IsOrientable
  hMrect_labs : ({ toMap := M_sp.toMap, lab := fun z => (M_sp.lab z).map embS.vEmb } : NodeMap).faceLabs f_sp = bdry.map some
  hMrect_node_iff : ∀ v, ({ toMap := M_sp.toMap, lab := fun z => (M_sp.lab z).map embS.vEmb } : NodeMap).IsNode v ↔
    ∃ u, M_sp.IsNode u ∧ embS.vEmb u = v
  cellFaceR : Fin R_sub.cells.length → Fin M_rim.F
  hcellFaceR_def : ∀ i : Fin R_sub.cells.length,
    cellFaceR i = embR (T_st.shrunkFace (fun _ => false) ⟨i.1 + 1, by omega⟩)
  hcell_ne_out : ∀ i : Fin R_sub.cells.length,
    ¬ T_st.map.SameFace T_st.outerFlag (T_st.shrunkFace (fun _ => false) ⟨i.1 + 1, by omega⟩)
  hcell_app_rim : ∀ i : Fin R_sub.cells.length, M_rim.AppearsAround (cellFaceR i) R_sub.cells[i].ports
  keptIdxs : List (Fin R_sub.cells.length)
  hkept_nd : keptIdxs.Nodup
  hkept_mem : ∀ i : Fin R_sub.cells.length, i ∈ keptIdxs ↔ onChosenSide M_rim.toMap Γ_rect side (cellFaceR i)
  mkRectCell : Fin R_sub.cells.length → Cell
  hmkRectCell_eq : ∀ (i : Fin R_sub.cells.length) (hki : onChosenSide M_rim.toMap Γ_rect side (cellFaceR i)),
    mkRectCell i = { ports := R_sub.cells[i].ports.map embS.vEmb
                     verts := R_sub.cells[i].verts.map embS.vEmb
                     edges := R_sub.cells[i].edges.map embS.eEmb
                     face := (splitIn (cellFaceR i) (Or.inl hki)).1 }
  rectCells : List Cell
  hrectCells_def : rectCells = keptIdxs.map mkRectCell
  V_rect : Set ℕ
  E_rect : Set ℕ
  hV_rect_def : V_rect = {v | ({ toMap := M_sp.toMap, lab := fun z => (M_sp.lab z).map embS.vEmb } : NodeMap).IsNode v ∨ ∃ c ∈ rectCells, v ∈ c.verts}
  hE_rect_def : E_rect = {e | ∃ c ∈ rectCells, e ∈ c.edges}
  hV_sub_st : V_rect ⊆ st.V_st
  hE_sub_st : E_rect ⊆ st.E_st
  hnode_sameSide_off_bdry : ∀ (u : ℕ) (z₁ z₂ : Fin M_rim.F),
    M_rim.lab z₁ = some u → M_rim.lab z₂ = some u → u ∉ bdry_sub → M_rim.SameFaceSide Γ_rect z₁ z₂
  hrail_uniform_side : ∀ (k : Fin m), k ≠ ⟨1, by omega⟩ → k ≠ ⟨m - 2, by omega⟩ →
    let P_sub := pullPath vInv eInv (st.rails k)
    (∀ w ∈ P_sub.verts, w ≠ P_sub.first → w ≠ P_sub.last → w ∉ bdry_sub) ∧
    (∀ (targetSide : Fin M_rim.F),
      (∃ z0 : Fin M_rim.F, M_rim.lab z0 = some P_sub.first ∧ ¬ M_rim.OnCycle Γ_rect z0 ∧
        M_rim.SameFaceSide Γ_rect z0 targetSide ∧
        ∃ (i0 : Fin R_sub.cells.length),
          P_sub.edges[0]'(by have := (hpull_path k).2.2.1; have := hpull_len2 k; dsimp only [P_sub]; omega) ∈ R_sub.cells[i0].edges ∧
          M_rim.SameFace z0 (cellFaceR i0)) →
      (∀ i : Fin R_sub.cells.length, (∃ e ∈ P_sub.edges, e ∈ R_sub.cells[i].edges) →
        M_rim.SameFaceSide Γ_rect (cellFaceR i) targetSide))

@[expose] public section

/-- Boundary cycle `Γ_rect` in `rim.M_rim` assembled from the two boundary cycle arcs and the traced
right and left paths `(ΦR, ΦL)` (matching `BandAlgoRectCutMath.rectBoundaryCycleDet`). -/
def stripRectCycle {S : Society} {Z : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by omega))
    {S_sub : Society} {R_sub : Rendition} (rim : StripTracedRimData S_sub R_sub)
    (ΦR ΦL : List (Fin rim.T_st.map.F)) : List (Fin rim.M_rim.F) :=
  let i1 := st.X'.idxOf (st.rails ⟨1, by omega⟩).first
  let iR := st.X'.idxOf (st.rails ⟨m - 2, by omega⟩).first
  let jR := st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last
  let j1 := st.Y'.idxOf (st.rails ⟨1, by omega⟩).last
  let rimX : List (Fin rim.M_rim.F) := (List.range (iR - i1)).map fun d => rim.M_rim.faceStep^[i1 + d] rim.r_rim
  let rimY : List (Fin rim.M_rim.F) := (List.range (j1 - jR)).map fun d => rim.M_rim.faceStep^[st.X'.length + jR + d] rim.r_rim
  rimX ++ ΦR.map rim.embR ++ rimY ++ ΦL.map rim.embR

/-- Interior seed flag `side` on the kept side of `stripRectCycle`
(matching `BandAlgoRectCutMath.rectInteriorSeedDet`). -/
def stripRectSeed {S : Society} {Z : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by omega))
    {S_sub : Society} {R_sub : Rendition} (rim : StripTracedRimData S_sub R_sub) : Fin rim.M_rim.F :=
  let i1 := st.X'.idxOf (st.rails ⟨1, by omega⟩).first
  rim.M_rim.t2 (rim.M_rim.faceStep^[i1] rim.r_rim)

/-- Boundary vertex list `bdry_sub` in `S_sub` around the retained rectangle. -/
def stripRectBdrySub {S : Society} {Z : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by omega))
    (vEmb vInv : ℕ → ℕ) (ndsR ndsL : List ℕ) : List ℕ :=
  let x1 := (st.rails ⟨1, by omega⟩).first
  let xR := (st.rails ⟨m - 2, by omega⟩).first
  let yR := (st.rails ⟨m - 2, by omega⟩).last
  let y1 := (st.rails ⟨1, by omega⟩).last
  let i1 := st.X'.idxOf x1
  let iR := st.X'.idxOf xR
  let jR := st.Y'.idxOf yR
  let j1 := st.Y'.idxOf y1
  let inX : List ℕ := (List.range (iR - i1 - 1)).map fun d => st.X'.getD (i1 + 1 + d) 0
  let inY : List ℕ := (List.range (j1 - jR - 1)).map fun d => st.Y'.getD (jR + 1 + d) 0
  let inR : List ℕ := ndsR.tail.dropLast.map vEmb
  let inL : List ℕ := ndsL.tail.dropLast.map vEmb
  ([x1] ++ inX ++ [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL).map vInv

end

private theorem cutDrawnStripToRect_buildCtx_of_choices {S : Society} (hS : S.IsValid)
    {Z : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by omega))
    (hrails_path : ∀ k : Fin m, (st.rails k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hrails_proper : ∀ k : Fin m, ∀ v ∈ (st.rails k).inner, v ∉ S.sites)
    (hrails_disj : ∀ a b : Fin m, a ≠ b →
      Disjoint {v | v ∈ (st.rails a).verts} {v | v ∈ (st.rails b).verts})
    (S_sub : Society) (embS : SocietyEmbed S_sub S.graph st.V_st st.E_st (st.X' ++ st.Y'))
    (vInv eInv : ℕ → ℕ) (R_sub : Rendition)
    (hS_sub : S_sub.IsValid)
    (hvL : ∀ u < S_sub.graph.n, vInv (embS.vEmb u) = u)
    (hvR : ∀ v ∈ st.V_st, embS.vEmb (vInv v) = v ∧ vInv v < S_sub.graph.n)
    (heR : ∀ e ∈ st.E_st, embS.eEmb (eInv e) = e ∧ eInv e < S_sub.graph.m)
    (hR_sub : R_sub.IsRendition S_sub)
    (hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3)
    (rim : StripTracedRimData S_sub R_sub)
    (trR : TracedRailData rim.T_st (pullPath vInv eInv (st.rails ⟨m - 2, by omega⟩)))
    (trL : TracedRailData rim.T_st (pullPath vInv eInv (st.rails ⟨1, by omega⟩)).reverse)
    {P : NodeMap → Prop}
    (hsp : ∀ (_hΓ : rim.M_rim.IsCycle (stripRectCycle hm st rim trR.Φ trL.Φ)),
      (stripRectCycle hm st rim trR.Φ trL.Φ).map rim.M_rim.lab =
        (stripRectBdrySub hm st embS.vEmb vInv trR.nds trL.nds).map some →
      ∃ (M_sp : NodeMap) (f_sp : Fin M_sp.F),
        StripSplitSpec rim.M_rim (stripRectCycle hm st rim trR.Φ trL.Φ)
          (stripRectSeed hm st rim) (stripRectBdrySub hm st embS.vEmb vInv trR.nds trL.nds) M_sp f_sp ∧
        P M_sp) :
    ∃ ctx : CutStripCtx S Z m hm st,
      ctx.embS.vEmb = embS.vEmb ∧ ctx.vInv = vInv ∧ ctx.eInv = eInv ∧
      ctx.inR = trR.nds.tail.dropLast.map embS.vEmb ∧
      ctx.inL = trL.nds.tail.dropLast.map embS.vEmb ∧
      P ctx.M_sp := by
  classical
  rcases rim with ⟨R_rim, hR_rim, hR_rim_cyl, T_st, M_rim, embR, r_rim, hR_rim_c0, hR_rim_len,
    hR_rim_0, hR_rim_cells, hM1_node, hMr_val, hMr_chi, hMr_node, hMr_lab, hMr_t0, hMr_t2,
    hMr_se, hMr_unt, hr_lab, hr_new⟩
  rcases trR with ⟨ΦR, ndsR, hΦR_pos, hndsR_len, hndsR_nd, hndsR_hd, hndsR_last, hndsR_iff, hΦR_spec⟩
  rcases trL with ⟨ΦL, ndsL, hΦL_pos, hndsL_len, hndsL_nd, hndsL_hd, hndsL_last, hndsL_iff, hΦL_spec⟩
  have hΩ_nd : (st.X' ++ st.Y').Nodup :=
    List.nodup_append.mpr ⟨st.hX'_nd, st.hY'_nd, fun a ha b hb hab =>
      Set.disjoint_left.mp st.hXY'_disj ha (hab ▸ hb)⟩
  have hΩ_sub : ∀ v ∈ st.X' ++ st.Y', v ∈ st.V_st := fun v hv =>
    st.hsites_in v (List.mem_append.mp hv)
  have hΩ_len4 : 4 ≤ S_sub.sites.length := by
    have hXsub_len : m ≤ st.X'.length := by
      have := st.hX'_sub.length_le; simpa using this
    have hYsub_len : m ≤ st.Y'.length := by
      have := st.hY'_sub.length_le; simpa using this
    have hlen : S_sub.sites.length = (st.X' ++ st.Y').length := by
      have := congrArg List.length embS.hsites; simpa using this
    simp only [List.length_append] at hlen; omega
  -- Pull paths `0 .. m - 1` into `S_sub`!
  let pullRail (k : Fin m) : Path := pullPath vInv eInv (st.rails k)
  have hpull_path : ∀ k : Fin m, (pullRail k).IsPathIn S_sub.graph {v | v < S_sub.graph.n} {e | e < S_sub.graph.m} := fun k => by
    have hRk_in : (st.rails k).IsPathIn S.graph st.V_st st.E_st := by
      have hp := hrails_path k
      refine ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => st.hrails_V k v hv, fun i => ?_⟩
      obtain ⟨hlt, _, hJ⟩ := hp.2.2.2.2 i
      exact ⟨hlt, st.hrails_E k _ (List.getElem_mem i.2), hJ⟩
    exact pullPath_isPathIn embS hS_sub hvR heR hRk_in
  have hpull_first : ∀ k : Fin m, (pullRail k).first = vInv (st.rails k).first := fun k => by
    cases hv : (st.rails k).verts with
    | nil => exact ((hrails_path k).1 hv).elim
    | cons x xs => simp [pullRail, pullPath, Path.first, hv]
  have hpull_last : ∀ k : Fin m, (pullRail k).last = vInv (st.rails k).last := fun k => by
    have hpos : 0 < (st.rails k).verts.length := List.length_pos_of_ne_nil (hrails_path k).1
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by simp [pullRail, pullPath]; omega),
        List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : (st.rails k).verts.length - 1 < (st.rails k).verts.length)]
    simp [pullRail, pullPath]
  have hpull_len2 : ∀ k : Fin m, 2 ≤ (pullRail k).verts.length := fun k => by
    have hne : (st.rails k).first ≠ (st.rails k).last := fun heq => by
      have hf : (st.rails k).first ∈ st.X' := st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩)
      have hl : (st.rails k).last ∈ st.Y' :=
        st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
      exact Set.disjoint_left.mp st.hXY'_disj hf (heq ▸ hl)
    have hpos : 0 < (st.rails k).verts.length := List.length_pos_of_ne_nil (hrails_path k).1
    have hge2 : 2 ≤ (st.rails k).verts.length := by
      by_contra hlt
      have h1 : (st.rails k).verts.length = 1 := by omega
      cases hv : (st.rails k).verts with
      | nil => simp [hv] at h1
      | cons a tl =>
        cases tl with
        | nil => exact hne (by simp [Path.first, Path.last, hv])
        | cons _ _ => simp [hv] at h1
    simpa [pullRail, pullPath] using hge2
  -- Every society vertex of `S_sub` is a node of `R_rim.map` (and `T_st.map` and `M_rim`)!
  have hsite_node : ∀ u ∈ S_sub.sites, R_rim.map.IsNode u := fun u hu => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨_, r0, _, pos0, _, _, hlab0⟩ := hR_rim.outer_appears
    exact ⟨R_rim.map.faceStep^[pos0 ⟨k, hk⟩] r0, hlab0 ⟨k, hk⟩⟩
  have hpull_first_site : ∀ k : Fin m, (pullRail k).first ∈ S_sub.sites := fun k => by
    rw [hpull_first k]
    have hm : (st.rails k).first ∈ st.X' ++ st.Y' :=
      List.mem_append_left _ (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩))
    rw [← embS.hsites, List.mem_map] at hm
    obtain ⟨u, hu, heq⟩ := hm
    rwa [← heq, hvL u (hS_sub.2.2 u hu)]
  have hpull_last_site : ∀ k : Fin m, (pullRail k).last ∈ S_sub.sites := fun k => by
    rw [hpull_last k]
    have hm : (st.rails k).last ∈ st.X' ++ st.Y' :=
      List.mem_append_right _ (st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)))
    rw [← embS.hsites, List.mem_map] at hm
    obtain ⟨u, hu, heq⟩ := hm
    rwa [← heq, hvL u (hS_sub.2.2 u hu)]
  -- Indices on `st.X'` and `st.Y'` of the four corners `x1, xR, yR, y1`:
  let k1 : Fin m := ⟨1, by omega⟩
  let kR : Fin m := ⟨m - 2, by omega⟩
  let x1 := (st.rails k1).first
  let xR := (st.rails kR).first
  let yR := (st.rails kR).last
  let y1 := (st.rails k1).last
  let i1 := st.X'.idxOf x1
  let iR := st.X'.idxOf xR
  let jR := st.Y'.idxOf yR
  let j1 := st.Y'.idxOf y1
  have hx1_mem : x1 ∈ st.X' := st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k1, rfl⟩)
  have hxR_mem : xR ∈ st.X' := st.hX'_sub.subset (List.mem_ofFn.mpr ⟨kR, rfl⟩)
  have hyR_mem : yR ∈ st.Y' := st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨kR, rfl⟩))
  have hy1_mem : y1 ∈ st.Y' := st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k1, rfl⟩))
  have hi_mono : ∀ a b : Fin m, a < b → st.X'.idxOf (st.rails a).first < st.X'.idxOf (st.rails b).first := fun a b hab => by
    have := Wall.sublist_idxOf_lt st.hX'_sub st.hX'_nd (i := a.1) (j := b.1) (by simp) (by simp) hab
    simpa using this
  have hj_anti : ∀ a b : Fin m, a < b → st.Y'.idxOf (st.rails b).last < st.Y'.idxOf (st.rails a).last := fun a b hab => by
    have hlt := Wall.sublist_idxOf_lt st.hY'_sub st.hY'_nd
      (i := m - 1 - b.1) (j := m - 1 - a.1) (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn] at hlt
    have h1 : m - 1 - (m - 1 - b.1) = b.1 := by omega
    have h2 : m - 1 - (m - 1 - a.1) = a.1 := by omega
    simpa only [h1, h2] using hlt
  have hi1R : i1 < iR := hi_mono k1 kR (Fin.mk_lt_mk.mpr (by omega))
  have hiR_lt : iR < st.X'.length := List.idxOf_lt_length_iff.mpr hxR_mem
  have hjR1 : jR < j1 := hj_anti k1 kR (Fin.mk_lt_mk.mpr (by omega))
  have hj1_lt : j1 < st.Y'.length := List.idxOf_lt_length_iff.mpr hy1_mem
  have hS_sites_len : S_sub.sites.length = st.X'.length + st.Y'.length := by
    have := congrArg List.length embS.hsites; simpa using this
  have hS_sites_getX : ∀ idx (hidx : idx < st.X'.length),
      S_sub.sites[idx]'(by omega) = vInv (st.X'[idx]'hidx) := fun idx hidx => by
    have h1 : (S_sub.sites.map embS.vEmb)[idx]'(by simp; omega) = embS.vEmb (S_sub.sites[idx]'(by omega)) :=
      List.getElem_map _
    have h2 : (S_sub.sites.map embS.vEmb)[idx]'(by simp; omega) = st.X'[idx]'hidx := by
      simp only [embS.hsites, List.getElem_append_left hidx]
    have heq := h1.symm.trans h2
    rw [← hvL _ (hS_sub.2.2 _ (List.getElem_mem (by omega))), heq]
  have hS_sites_getY : ∀ idx (hidx : idx < st.Y'.length),
      S_sub.sites[st.X'.length + idx]'(by omega) = vInv (st.Y'[idx]'hidx) := fun idx hidx => by
    have h1 : (S_sub.sites.map embS.vEmb)[st.X'.length + idx]'(by simp; omega) =
        embS.vEmb (S_sub.sites[st.X'.length + idx]'(by omega)) := List.getElem_map _
    have h2 : (S_sub.sites.map embS.vEmb)[st.X'.length + idx]'(by simp; omega) = st.Y'[idx]'hidx := by
      simp only [embS.hsites, List.getElem_append_right (by omega : st.X'.length ≤ st.X'.length + idx),
        Nat.add_sub_cancel_left]
    have heq := h1.symm.trans h2
    rw [← hvL _ (hS_sub.2.2 _ (List.getElem_mem (by omega))), heq]
  -- Step 4: Unpack the traced right path `trR` and left path `trL` in `T_st`:
  have hR_rim_c_empty : (R_rim.cells[R_rim.center]'hR_rim_cyl.1).edges = [] := by
    have h0 : R_rim.cells[R_rim.center]'hR_rim_cyl.1 = R_rim.cells[0]'(by omega) := by congr 1
    rw [h0]; exact (hR_rim_0 (by omega)).2
  have hLrev_path : (pullRail k1).reverse.IsPathIn S_sub.graph {v | v < S_sub.graph.n} {e | e < S_sub.graph.m} :=
    Path.reverse_isPathIn (hpull_path k1)
  have hLrev_len2 : 2 ≤ (pullRail k1).reverse.verts.length := by simpa [Path.reverse] using hpull_len2 k1
  -- Build the 4 arcs of `Γ_rect` in `M_rim` and its exact node-label list `bdry_sub` (in `S_sub`)!
  let rimX : List (Fin M_rim.F) := (List.range (iR - i1)).map fun d => M_rim.faceStep^[i1 + d] r_rim
  let rimY : List (Fin M_rim.F) := (List.range (j1 - jR)).map fun d => M_rim.faceStep^[st.X'.length + jR + d] r_rim
  let Γ_rect : List (Fin M_rim.F) := rimX ++ ΦR.map embR ++ rimY ++ ΦL.map embR
  let inX : List ℕ := (List.range (iR - i1 - 1)).map fun d => st.X'.getD (i1 + 1 + d) 0
  let inY : List ℕ := (List.range (j1 - jR - 1)).map fun d => st.Y'.getD (jR + 1 + d) 0
  let inR_sub : List ℕ := ndsR.tail.dropLast
  let inL_sub : List ℕ := ndsL.tail.dropLast
  let inR : List ℕ := inR_sub.map embS.vEmb
  let inL : List ℕ := inL_sub.map embS.vEmb
  let bdry : List ℕ := [x1] ++ inX ++ [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL
  let bdry_sub : List ℕ := bdry.map vInv
  have hinX_len : inX.length = iR - i1 - 1 := by simp [inX]
  have hinY_len : inY.length = j1 - jR - 1 := by simp [inY]
  have hinR_sub_len : inR_sub.length = ΦR.length - 1 := by
    dsimp only [inR_sub]; simp only [List.length_dropLast, List.length_tail, hndsR_len]; omega
  have hinL_sub_len : inL_sub.length = ΦL.length - 1 := by
    dsimp only [inL_sub]; simp only [List.length_dropLast, List.length_tail, hndsL_len]; omega
  have hΓ_len : Γ_rect.length = (iR - i1) + ΦR.length + (j1 - jR) + ΦL.length := by
    simp [Γ_rect, rimX, rimY]; omega
  have hΓ_len_pos : 0 < Γ_rect.length := by omega
  have hbdry_len : bdry.length = Γ_rect.length := by
    simp only [bdry, List.length_append, List.length_singleton, hinX_len, hinY_len,
      inR, inL, List.length_map, hinR_sub_len, hinL_sub_len, hΓ_len]; omega
  have hndsR_0 : ndsR[0]'(by omega) = vInv xR := by
    have h1 := hndsR_hd; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
    exact (Option.some.inj h1).trans (hpull_first kR)
  have hndsR_end : ndsR[ΦR.length]'(by omega) = vInv yR := by
    have h1 := hndsR_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
    have hget : ndsR[ndsR.length - 1]'(by omega) = ndsR[ΦR.length]'(by omega) := by congr 1; omega
    rw [hget] at h1; exact (Option.some.inj h1).trans (hpull_last kR)
  have hndsL_0 : ndsL[0]'(by omega) = vInv y1 := by
    have h1 := hndsL_hd; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
    exact (Option.some.inj h1).trans ((Path.reverse_first (hpull_path k1).1).trans (hpull_last k1))
  have hndsL_end : ndsL[ΦL.length]'(by omega) = vInv x1 := by
    have h1 := hndsL_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
    have hget : ndsL[ndsL.length - 1]'(by omega) = ndsL[ΦL.length]'(by omega) := by congr 1; omega
    rw [hget] at h1; exact (Option.some.inj h1).trans ((Path.reverse_last (hpull_path k1).1).trans (hpull_first k1))
  have hinR_sub_mem : ∀ u ∈ inR_sub, u ∈ (pullRail kR).inner ∧ embS.vEmb u ∈ (st.rails kR).inner := by
    intro u hu
    obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hu
    have hd_lt : d + 1 < ndsR.length - 1 := by simp [inR_sub] at hd; omega
    have hget : inR_sub[d]'hd = ndsR[d + 1]'(by omega) := by simp [inR_sub]
    rw [hget]
    have hm : ndsR[d + 1]'(by omega) ∈ (pullRail kR).verts := ((hndsR_iff _).mp (List.getElem_mem _)).1
    have hne1 : ndsR[d + 1]'(by omega) ≠ (pullRail kR).first := by
      rw [hpull_first kR, ← hndsR_0]; intro heq
      have := (List.Nodup.getElem_inj_iff hndsR_nd).mp heq; omega
    have hne2 : ndsR[d + 1]'(by omega) ≠ (pullRail kR).last := by
      rw [hpull_last kR, ← hndsR_end]; intro heq
      have := (List.Nodup.getElem_inj_iff hndsR_nd).mp heq; omega
    have h1 : ndsR[d + 1]'(by omega) ∈ (pullRail kR).inner :=
      (Path.mem_inner_iff (hpull_path kR).2.1 (hpull_path kR).1 _).mpr ⟨hm, hne1, hne2⟩
    have hpush_v : (st.rails kR).verts = (pullRail kR).verts.map embS.vEmb := by
      dsimp only [pullRail, pullPath]; rw [List.map_map]
      apply List.ext_getElem (by simp)
      intro q hq1 hq2; simp only [List.getElem_map, Function.comp_apply]
      exact (hvR _ (st.hrails_V kR _ (List.getElem_mem hq1))).1.symm
    have h2 : embS.vEmb (ndsR[d + 1]'(by omega)) ∈ (st.rails kR).inner := by
      unfold Path.inner; rw [hpush_v, ← List.map_tail, ← List.map_dropLast]
      exact List.mem_map_of_mem h1
    exact ⟨h1, h2⟩
  have hinL_sub_mem : ∀ u ∈ inL_sub, u ∈ (pullRail k1).inner ∧ embS.vEmb u ∈ (st.rails k1).inner := by
    intro u hu
    obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hu
    have hd_lt : d + 1 < ndsL.length - 1 := by simp [inL_sub] at hd; omega
    have hget : inL_sub[d]'hd = ndsL[d + 1]'(by omega) := by simp [inL_sub]
    rw [hget]
    have hm : ndsL[d + 1]'(by omega) ∈ (pullRail k1).verts :=
      List.mem_reverse.mp ((hndsL_iff _).mp (List.getElem_mem _)).1
    have hne1 : ndsL[d + 1]'(by omega) ≠ (pullRail k1).first := by
      rw [hpull_first k1, ← hndsL_end]; intro heq
      have := (List.Nodup.getElem_inj_iff hndsL_nd).mp heq; omega
    have hne2 : ndsL[d + 1]'(by omega) ≠ (pullRail k1).last := by
      rw [hpull_last k1, ← hndsL_0]; intro heq
      have := (List.Nodup.getElem_inj_iff hndsL_nd).mp heq; omega
    have h1 : ndsL[d + 1]'(by omega) ∈ (pullRail k1).inner :=
      (Path.mem_inner_iff (hpull_path k1).2.1 (hpull_path k1).1 _).mpr ⟨hm, hne1, hne2⟩
    have hpush_v : (st.rails k1).verts = (pullRail k1).verts.map embS.vEmb := by
      dsimp only [pullRail, pullPath]; rw [List.map_map]
      apply List.ext_getElem (by simp)
      intro q hq1 hq2; simp only [List.getElem_map, Function.comp_apply]
      exact (hvR _ (st.hrails_V k1 _ (List.getElem_mem hq1))).1.symm
    have h2 : embS.vEmb (ndsL[d + 1]'(by omega)) ∈ (st.rails k1).inner := by
      unfold Path.inner; rw [hpush_v, ← List.map_tail, ← List.map_dropLast]
      exact List.mem_map_of_mem h1
    exact ⟨h1, h2⟩
  have hX_slice : Wall.subSlice st.X' i1 iR = [x1] ++ inX ++ [xR] := by
    apply List.ext_getElem (by simp [Wall.subSlice, inX]; omega)
    intro d hd1 hd2
    have hd_lt : d < iR - i1 + 1 := by simp [Wall.subSlice] at hd1; omega
    have h1 : (Wall.subSlice st.X' i1 iR)[d]'hd1 = st.X'[i1 + d]'(by omega) := by
      simp [Wall.subSlice]
    rw [h1]
    by_cases h0 : d = 0
    · subst h0; simp [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx1_mem), i1]
    · by_cases hlast : d = iR - i1
      · subst hlast
        have hpos_r : ([x1] ++ inX).length = iR - i1 := by simp [inX]; omega
        rw [List.getElem_append_right (by omega : ([x1] ++ inX).length ≤ iR - i1)]
        have hsub0 : iR - i1 - ([x1] ++ inX).length = 0 := by omega
        simp only [hsub0, List.getElem_singleton]
        have hget : st.X'[i1 + (iR - i1)]'(by omega) = st.X'[iR]'hiR_lt := by congr 1; omega
        rw [hget]; exact List.getElem_idxOf hiR_lt
      · rw [List.getElem_append_left (by simp [inX]; omega),
            List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton, inX, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
  have hY_slice : Wall.subSlice st.Y' jR j1 = [yR] ++ inY ++ [y1] := by
    apply List.ext_getElem (by simp [Wall.subSlice, inY]; omega)
    intro d hd1 hd2
    have hd_lt : d < j1 - jR + 1 := by simp [Wall.subSlice] at hd1; omega
    have h1 : (Wall.subSlice st.Y' jR j1)[d]'hd1 = st.Y'[jR + d]'(by omega) := by
      simp [Wall.subSlice]
    rw [h1]
    by_cases h0 : d = 0
    · subst h0; simp [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hyR_mem), jR]
    · by_cases hlast : d = j1 - jR
      · subst hlast
        have hpos_r : ([yR] ++ inY).length = j1 - jR := by simp [inY]; omega
        rw [List.getElem_append_right (by omega : ([yR] ++ inY).length ≤ j1 - jR)]
        have hsub0 : j1 - jR - ([yR] ++ inY).length = 0 := by omega
        simp only [hsub0, List.getElem_singleton]
        have hget : st.Y'[jR + (j1 - jR)]'(by omega) = st.Y'[j1]'hj1_lt := by congr 1; omega
        rw [hget]; exact List.getElem_idxOf hj1_lt
      · rw [List.getElem_append_left (by simp [inY]; omega),
            List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton, inY, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
  have hinX_sub : ∀ v ∈ inX, v ∈ st.X' := fun v hv => by
    simp only [inX, List.mem_map, List.mem_range] at hv
    obtain ⟨d, hd, rfl⟩ := hv
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hinY_sub : ∀ v ∈ inY, v ∈ st.Y' := fun v hv => by
    simp only [inY, List.mem_map, List.mem_range] at hv
    obtain ⟨d, hd, rfl⟩ := hv
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hinR_sub_inner : ∀ v ∈ inR, v ∈ (st.rails kR).inner := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact (hinR_sub_mem u hu).2
  have hinL_sub_inner : ∀ v ∈ inL, v ∈ (st.rails k1).inner := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact (hinL_sub_mem u hu).2
  have hbdry_nd : bdry.Nodup := by
    have hXsl_nd : ([x1] ++ inX ++ [xR]).Nodup := hX_slice ▸ (Wall.subSlice_sublist st.X' i1 iR).nodup st.hX'_nd
    have hYsl_nd : ([yR] ++ inY ++ [y1]).Nodup := hY_slice ▸ (Wall.subSlice_sublist st.Y' jR j1).nodup st.hY'_nd
    have hinR_nd : inR.Nodup := by
      have hnd_sub : inR_sub.Nodup := (hndsR_nd.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)
      refine hnd_sub.map_on fun a ha b hb hab => ?_
      have ha_lt : a < S_sub.graph.n := (hpull_path kR).2.2.2.1 a
        ((Path.mem_inner_iff (hpull_path kR).2.1 (hpull_path kR).1 a).mp (hinR_sub_mem a ha).1).1
      have hb_lt : b < S_sub.graph.n := (hpull_path kR).2.2.2.1 b
        ((Path.mem_inner_iff (hpull_path kR).2.1 (hpull_path kR).1 b).mp (hinR_sub_mem b hb).1).1
      exact embS.hv_inj ha_lt hb_lt hab
    have hinL_nd : inL.Nodup := by
      have hnd_sub : inL_sub.Nodup := (hndsL_nd.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)
      refine hnd_sub.map_on fun a ha b hb hab => ?_
      have ha_lt : a < S_sub.graph.n := (hpull_path k1).2.2.2.1 a
        ((Path.mem_inner_iff (hpull_path k1).2.1 (hpull_path k1).1 a).mp (hinL_sub_mem a ha).1).1
      have hb_lt : b < S_sub.graph.n := (hpull_path k1).2.2.2.1 b
        ((Path.mem_inner_iff (hpull_path k1).2.1 (hpull_path k1).1 b).mp (hinL_sub_mem b hb).1).1
      exact embS.hv_inj ha_lt hb_lt hab
    have hXsl_inX' : ∀ v ∈ [x1] ++ inX ++ [xR], v ∈ st.X' := fun v hv =>
      (Wall.subSlice_sublist st.X' i1 iR).subset (hX_slice.symm ▸ hv)
    have hYsl_inY' : ∀ v ∈ [yR] ++ inY ++ [y1], v ∈ st.Y' := fun v hv =>
      (Wall.subSlice_sublist st.Y' jR j1).subset (hY_slice.symm ▸ hv)
    have hXY_disj_sl : ∀ a ∈ [x1] ++ inX ++ [xR], ∀ b ∈ [yR] ++ inY ++ [y1], a ≠ b := fun a ha b hb h =>
      Set.disjoint_left.mp st.hXY'_disj (hXsl_inX' a ha) (h ▸ hYsl_inY' b hb)
    have hinner_miss_sites : ∀ (k : Fin m) v, v ∈ (st.rails k).inner → v ∉ st.X' ∧ v ∉ st.Y' := fun k v hv => by
      have hns := hrails_proper k v hv
      refine ⟨fun hx => hns (Wall.isSegmentList_subset st.hX'_seg v hx), fun hy => hns ?_⟩
      rcases st.hY'_seg with h | h
      · exact Wall.isSegmentList_subset h v hy
      · exact Wall.isSegmentList_subset h v (List.mem_reverse.mpr hy)
    have hRL_disj : ∀ a ∈ inR, ∀ b ∈ inL, a ≠ b := fun a ha b hb h => by
      have haV := ((Path.mem_inner_iff (hrails_path kR).2.1 (hrails_path kR).1 a).mp (hinR_sub_inner a ha)).1
      have hbV := ((Path.mem_inner_iff (hrails_path k1).2.1 (hrails_path k1).1 b).mp (hinL_sub_inner b hb)).1
      exact Set.disjoint_left.mp (hrails_disj kR k1 (by intro e; have := congrArg Fin.val e; dsimp only [kR, k1] at this; omega)) haV (h ▸ hbV)
    have hbdry_eq : bdry = (([x1] ++ inX ++ [xR]) ++ inR) ++ (([yR] ++ inY ++ [y1]) ++ inL) := by
      simp [bdry, List.append_assoc]
    rw [hbdry_eq]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hXsl_nd, hinR_nd, fun a ha b hb h =>
        (hinner_miss_sites kR b (hinR_sub_inner b hb)).1 (h ▸ hXsl_inX' a ha)⟩,
      List.nodup_append.mpr ⟨hYsl_nd, hinL_nd, fun a ha b hb h =>
        (hinner_miss_sites k1 b (hinL_sub_inner b hb)).2 (h ▸ hYsl_inY' a ha)⟩,
      fun a ha b hb h => ?_⟩
    rcases List.mem_append.mp ha with haX | haR <;> rcases List.mem_append.mp hb with hbY | hbL
    · exact hXY_disj_sl a haX b hbY h
    · exact (hinner_miss_sites k1 b (hinL_sub_inner b hbL)).1 (h ▸ hXsl_inX' a haX)
    · exact (hinner_miss_sites kR a (hinR_sub_inner a haR)).2 (h.symm ▸ hYsl_inY' b hbY)
    · exact hRL_disj a haR b hbL h
  have hbdry_sub_V : ∀ v ∈ bdry, v ∈ st.V_st := fun v hv => by
    simp only [bdry, List.mem_append, List.mem_singleton] at hv
    rcases hv with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
    · exact st.hsites_in _ (Or.inl hx1_mem)
    · exact st.hsites_in _ (Or.inl (hinX_sub v h))
    · exact st.hsites_in _ (Or.inl hxR_mem)
    · exact st.hrails_V kR v ((Path.mem_inner_iff (hrails_path kR).2.1 (hrails_path kR).1 v).mp (hinR_sub_inner v h)).1
    · exact st.hsites_in _ (Or.inr hyR_mem)
    · exact st.hsites_in _ (Or.inr (hinY_sub v h))
    · exact st.hsites_in _ (Or.inr hy1_mem)
    · exact st.hrails_V k1 v ((Path.mem_inner_iff (hrails_path k1).2.1 (hrails_path k1).1 v).mp (hinL_sub_inner v h)).1
  have hbdry_sub_nd : bdry_sub.Nodup := by
    refine hbdry_nd.map_on fun a ha b hb hab => ?_
    rw [← (hvR a (hbdry_sub_V a ha)).1, ← (hvR b (hbdry_sub_V b hb)).1, hab]
  -- Exact labels at EVERY index of `Γ_rect` (via standalone `rectCycleLabs_aux`):
  have hΓ_labs : ∀ q : Fin Γ_rect.length,
      M_rim.lab Γ_rect[q] = some (bdry_sub[q.1]'(by simp [bdry_sub, hbdry_len])) ∧
      M_rim.lab (M_rim.t0 Γ_rect[q]) = some (bdry_sub[(q.1 + 1) % Γ_rect.length]'(by
        simp only [bdry_sub, List.length_map, hbdry_len]; exact Nat.mod_lt _ hΓ_len_pos)) := by
    have hx1_eq : st.X'[i1]'(by omega) = x1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx1_mem)
    have hxR_eq : st.X'[iR]'hiR_lt = xR := List.getElem_idxOf hiR_lt
    have hyR_eq : st.Y'[jR]'(by omega) = yR := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hyR_mem)
    have hy1_eq : st.Y'[j1]'hj1_lt = y1 := List.getElem_idxOf hj1_lt
    have haux := rectCycleLabs_aux hMr_val r_rim embR hMr_lab hMr_t0
      hi1R hiR_lt hjR1 hj1_lt hS_sites_len vInv hS_sites_getX hS_sites_getY hr_lab
      hΦR_pos hndsR_len hΦL_pos hndsL_len
      (hxR_eq.symm ▸ hndsR_0) (hyR_eq.symm ▸ hndsR_end)
      (hy1_eq.symm ▸ hndsL_0) (hx1_eq.symm ▸ hndsL_end)
      (fun k => ⟨(hΦR_spec k).1, (hΦR_spec k).2.1⟩)
      (fun k => ⟨(hΦL_spec k).1, (hΦL_spec k).2.1⟩)
      inR inL
      (by simp only [inR, List.length_map, hinR_sub_len]) (by simp only [inL, List.length_map, hinL_sub_len])
      (fun d hd => by
        simp only [inR, List.getElem_map]
        have hu_in : inR_sub[d]'(by simp [inR] at hd; exact hd) < S_sub.graph.n :=
          (hpull_path kR).2.2.2.1 _ ((Path.mem_inner_iff (hpull_path kR).2.1 (hpull_path kR).1 _).mp
            (hinR_sub_mem _ (List.getElem_mem _)).1).1
        rw [hvL _ hu_in]; simp [inR_sub])
      (fun d hd => by
        simp only [inL, List.getElem_map]
        have hu_in : inL_sub[d]'(by simp [inL] at hd; exact hd) < S_sub.graph.n :=
          (hpull_path k1).2.2.2.1 _ ((Path.mem_inner_iff (hpull_path k1).2.1 (hpull_path k1).1 _).mp
            (hinL_sub_mem _ (List.getElem_mem _)).1).1
        rw [hvL _ hu_in]; simp [inL_sub])
    intro q
    simpa only [hx1_eq, hxR_eq, hyR_eq, hy1_eq] using haux q
  have hΓ_cyc : M_rim.IsCycle Γ_rect := by
    refine isCycle_of_distinct_verts hMr_val.1 (by omega) ?_ ?_
    · intro a b hab hsv
      have hlab_eq := hMr_val.lab_eq_of_sameVertex hsv
      rw [(hΓ_labs a).1, (hΓ_labs b).1, Option.some.injEq] at hlab_eq
      exact hab (Fin.ext ((List.Nodup.getElem_inj_iff hbdry_sub_nd).mp hlab_eq))
    · intro a
      exact hMr_val.2.2 _ _ _ (hΓ_labs a).2 (hΓ_labs ⟨(a.1 + 1) % Γ_rect.length, Nat.mod_lt _ hΓ_len_pos⟩).1
  let z_rim0 : Fin M_rim.F := M_rim.faceStep^[i1] r_rim
  have hz_rim0_mem : z_rim0 ∈ Γ_rect :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp [z_rim0]⟩)))
  let side : Fin M_rim.F := M_rim.t2 z_rim0
  have hMr_chi2 : M_rim.eulerChar = 2 := hMr_chi.trans T_st.sphere
  have htwo := M_rim.toMap.cycle_two_sides hMr_val.1 hMr_chi2 hΓ_cyc
  have hrim_not_side : ¬ onChosenSide M_rim.toMap Γ_rect side r_rim := fun h => by
    have hsf : M_rim.SameFaceSide Γ_rect z_rim0 r_rim :=
      (Map.sameFace_iff_eqvGen.mp (M_rim.toMap.sameFace_faceStep_iterate r_rim i1).symm).mono fun _ _ f => Or.inl f
    exact htwo.2.1 z_rim0 hz_rim0_mem (Relation.EqvGen.trans _ _ _ hsf h)
  have hΓ_lab_eq : Γ_rect.map M_rim.lab = bdry_sub.map some :=
    List.ext_getElem (by simp [bdry_sub, hbdry_len]) fun q hq1 _ => by
      have hqlt : q < Γ_rect.length := by simpa using hq1
      simp only [List.getElem_map]; exact (hΓ_labs ⟨q, hqlt⟩).1
  have hΓ_eq_def : stripRectCycle hm st ⟨R_rim, hR_rim, hR_rim_cyl, T_st, M_rim, embR, r_rim, hR_rim_c0, hR_rim_len,
      hR_rim_0, hR_rim_cells, hM1_node, hMr_val, hMr_chi, hMr_node, hMr_lab, hMr_t0, hMr_t2,
      hMr_se, hMr_unt, hr_lab, hr_new⟩ ΦR ΦL = Γ_rect := rfl
  have hside_eq_def : stripRectSeed hm st ⟨R_rim, hR_rim, hR_rim_cyl, T_st, M_rim, embR, r_rim, hR_rim_c0, hR_rim_len,
      hR_rim_0, hR_rim_cells, hM1_node, hMr_val, hMr_chi, hMr_node, hMr_lab, hMr_t0, hMr_t2,
      hMr_se, hMr_unt, hr_lab, hr_new⟩ = side := rfl
  have hbdry_eq_def : stripRectBdrySub hm st embS.vEmb vInv ndsR ndsL = bdry_sub := rfl
  obtain ⟨M_sp, f_sp, hsp_spec, hP_Msp⟩ :=
    hsp (hΓ_eq_def.symm ▸ hΓ_cyc) (hΓ_eq_def.symm ▸ hbdry_eq_def.symm ▸ hΓ_lab_eq)
  rw [hΓ_eq_def, hside_eq_def, hbdry_eq_def] at hsp_spec
  obtain ⟨splitIn, hMsp_val, hMsp_chi, hfsp_simple, hMsp_labs,
      hMsp_node_iff, hMsp_app, hMsp_ne_bdry, hMsp_sf⟩ := hsp_spec
  let M_rect : NodeMap := { toMap := M_sp.toMap, lab := fun z => (M_sp.lab z).map embS.vEmb }
  have hMsp_node_lt : ∀ u, M_sp.IsNode u → u < S_sub.graph.n := fun u hu => by
    obtain ⟨z, _, hlab⟩ := (hMsp_node_iff u).mp hu
    exact hR_rim.node_lt ((T_st.isNode_iff u).mp ((hMr_node u).mp ⟨z, hlab⟩))
  have hMrect_val : M_rect.IsValid := by
    refine ⟨hMsp_val.1, fun z => ⟨by simp [M_rect, (hMsp_val.2.1 z).1], by simp [M_rect, (hMsp_val.2.1 z).2]⟩,
      fun a b v ha hb => ?_⟩
    simp only [M_rect, Option.map_eq_some_iff] at ha hb
    obtain ⟨ua, hua, rfl⟩ := ha
    obtain ⟨ub, hub, heq⟩ := hb
    exact hMsp_val.2.2 a b ua hua ((embS.hv_inj (hMsp_node_lt ua ⟨a, hua⟩) (hMsp_node_lt ub ⟨b, hub⟩) heq.symm) ▸ hub)
  have hMrect_chi : M_rect.eulerChar = 2 := hMsp_chi
  have hMrect_ori : M_rect.IsOrientable := Map.isOrientable_of_eulerChar_eq_two hMrect_val.1 hMrect_chi
  have hMrect_labs : M_rect.faceLabs f_sp = bdry.map some := by
    have h1 : M_rect.faceLabs f_sp = (M_sp.faceLabs f_sp).map (Option.map embS.vEmb) := by
      simp [NodeMap.faceLabs, M_rect, List.map_map]
    rw [h1, hMsp_labs, List.map_map]
    apply List.ext_getElem (by simp [bdry_sub])
    intro q hq1 hq2
    simp only [bdry_sub, List.getElem_map, Function.comp_apply, Option.map_some]
    exact congrArg some (hvR _ (hbdry_sub_V _ (List.getElem_mem _))).1
  let cellFaceR (i : Fin R_sub.cells.length) : Fin M_rim.F :=
    embR (T_st.shrunkFace (fun _ => false) ⟨i.1 + 1, by omega⟩)
  let keepCell (i : Fin R_sub.cells.length) : Prop :=
    onChosenSide M_rim.toMap Γ_rect side (cellFaceR i)
  let keptIdxs : List (Fin R_sub.cells.length) :=
    (List.finRange R_sub.cells.length).filter fun i => decide (keepCell i)
  have hkept_nd : keptIdxs.Nodup := (List.nodup_finRange _).filter _
  have hkept_mem : ∀ i : Fin R_sub.cells.length, i ∈ keptIdxs ↔ keepCell i := fun i => by simp [keptIdxs]
  have hcell_ne_out : ∀ i : Fin R_sub.cells.length,
      ¬ T_st.map.SameFace T_st.outerFlag (T_st.shrunkFace (fun _ => false) ⟨i.1 + 1, by omega⟩) := fun i => by
    have hne : (i.1 + 1) ≠ R_rim.center := by omega
    dsimp only [TracedMap.shrunkFace]
    rw [dite_eq_right hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun h => (T_st.cell_ne_outer ⟨i.1 + 1, by omega⟩ hne).1 h.symm
  have hcell_app_rim : ∀ i : Fin R_sub.cells.length,
      M_rim.AppearsAround (cellFaceR i) R_sub.cells[i].ports := fun i => by
    have hne : (i.1 + 1) ≠ R_rim.center := by omega
    have hi_lt : i.1 + 1 < R_rim.cells.length := by omega
    have hp_eq : (R_rim.cells[i.1 + 1]'hi_lt).ports = R_sub.cells[i].ports := (hR_rim_cells i hi_lt).1
    have hT_app : T_st.map.AppearsAround (T_st.shrunkFace (fun _ => false) ⟨i.1 + 1, hi_lt⟩) R_sub.cells[i].ports := by
      rw [← hp_eq]
      have hnd := (hR_rim.cell_props (List.getElem_mem hi_lt)).1
      have hle := hR_rim_cyl.2 ⟨i.1 + 1, hi_lt⟩ hne
      exact NodeMap.appearsAround_of_ports_le_three T_st.valid hle hnd fun p hp => by
        obtain ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace hR_rim_cyl T_st (fun _ => false) ⟨i.1 + 1, hi_lt⟩ hp
        exact ⟨z, hzf.symm, hlz⟩
    exact (hMr_unt _ (hcell_ne_out i)).2.2.2 _ hT_app
  let mkRectCell (i : Fin R_sub.cells.length) : Cell :=
    if hk : keepCell i then
      { ports := R_sub.cells[i].ports.map embS.vEmb
        verts := R_sub.cells[i].verts.map embS.vEmb
        edges := R_sub.cells[i].edges.map embS.eEmb
        face := (splitIn (cellFaceR i) (Or.inl hk)).1 }
    else ⟨[], [], [], 0⟩
  let rectCells : List Cell := keptIdxs.map mkRectCell
  let V_rect : Set ℕ := {v | M_rect.IsNode v ∨ ∃ c ∈ rectCells, v ∈ c.verts}
  let E_rect : Set ℕ := {e | ∃ c ∈ rectCells, e ∈ c.edges}
  have hMrect_node_iff : ∀ v, M_rect.IsNode v ↔ ∃ u, M_sp.IsNode u ∧ embS.vEmb u = v := fun v => by
    constructor
    · rintro ⟨z, hz⟩
      simp only [M_rect, Option.map_eq_some_iff] at hz
      obtain ⟨u, hu, rfl⟩ := hz; exact ⟨u, ⟨z, hu⟩, rfl⟩
    · rintro ⟨u, ⟨z, hz⟩, rfl⟩
      exact ⟨z, by simp [M_rect, hz]⟩
  have hV_sub_st : V_rect ⊆ st.V_st := by
    intro v hv
    rcases hv with hnode | ⟨c, hc, hvc⟩
    · obtain ⟨u, hu, rfl⟩ := (hMrect_node_iff v).mp hnode
      exact (embS.hv_img _).mpr ⟨u, hMsp_node_lt u hu, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hki : keepCell i := (hkept_mem i).mp hi
      simp only [mkRectCell, hki, ↓reduceDIte, List.mem_map] at hvc
      obtain ⟨u, hu, rfl⟩ := hvc
      exact (embS.hv_img _).mpr ⟨u, (hR_sub.cell_props (List.getElem_mem i.2)).2.2.1 u hu, rfl⟩
  have hE_sub_st : E_rect ⊆ st.E_st := by
    intro e ⟨c, hc, hec⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have hki : keepCell i := (hkept_mem i).mp hi
    simp only [mkRectCell, hki, ↓reduceDIte, List.mem_map] at hec
    obtain ⟨j, hj, rfl⟩ := hec
    exact (embS.he_img _).mpr ⟨j, (hR_sub.edge_ends_in_cell (List.getElem_mem i.2) hj).1, rfl⟩
  have hnode_sameSide_off_bdry : ∀ (u : ℕ) (z₁ z₂ : Fin M_rim.F),
      M_rim.lab z₁ = some u → M_rim.lab z₂ = some u → u ∉ bdry_sub →
      M_rim.SameFaceSide Γ_rect z₁ z₂ :=
    node_sameSide_off_bdry hMr_val (fun q => ⟨⟨by simp [bdry_sub, hbdry_len], (hΓ_labs q).1⟩,
      ⟨by simp only [bdry_sub, List.length_map, hbdry_len]; exact Nat.mod_lt _ hΓ_len_pos, (hΓ_labs q).2⟩⟩)
  have hrail_uniform_side : ∀ (k : Fin m), k ≠ k1 → k ≠ kR →
      let P_sub := pullRail k
      (∀ w ∈ P_sub.verts, w ≠ P_sub.first → w ≠ P_sub.last → w ∉ bdry_sub) ∧
      (∀ (targetSide : Fin M_rim.F),
        (∃ z0 : Fin M_rim.F, M_rim.lab z0 = some P_sub.first ∧ ¬ M_rim.OnCycle Γ_rect z0 ∧
          M_rim.SameFaceSide Γ_rect z0 targetSide ∧
          ∃ (i0 : Fin R_sub.cells.length),
            P_sub.edges[0]'(by have := (hpull_path k).2.2.1; have := hpull_len2 k; dsimp only [P_sub]; omega) ∈ R_sub.cells[i0].edges ∧
            M_rim.SameFace z0 (cellFaceR i0)) →
        (∀ i : Fin R_sub.cells.length, (∃ e ∈ P_sub.edges, e ∈ R_sub.cells[i].edges) →
          M_rim.SameFaceSide Γ_rect (cellFaceR i) targetSide)) := by
    intro k hk1 hkR P_sub
    have hinner_not_b : ∀ u ∈ P_sub.inner, u ∉ bdry_sub := by
      intro u hu hb
      have hu_lt : u < S_sub.graph.n := (hpull_path k).2.2.2.1 u
        ((Path.mem_inner_iff (hpull_path k).2.1 (hpull_path k).1 u).mp hu).1
      obtain ⟨v, hv_b, hv_eq⟩ := List.mem_map.mp hb
      have hv_eq2 : embS.vEmb u = v := by rw [← hv_eq, (hvR v (hbdry_sub_V v hv_b)).1]
      have hv_in : v ∈ (st.rails k).inner := by
        have hpush_v : (st.rails k).verts = P_sub.verts.map embS.vEmb := by
          dsimp only [P_sub, pullRail, pullPath]; rw [List.map_map]
          apply List.ext_getElem (by simp)
          intro q hq1 hq2; simp only [List.getElem_map, Function.comp_apply]
          exact (hvR _ (st.hrails_V k _ (List.getElem_mem hq1))).1.symm
        unfold Path.inner; rw [hpush_v, ← List.map_tail, ← List.map_dropLast, ← hv_eq2]
        exact List.mem_map_of_mem hu
      have hns := hrails_proper k v hv_in
      have hv_k : v ∈ (st.rails k).verts := ((Path.mem_inner_iff (hrails_path k).2.1 (hrails_path k).1 v).mp hv_in).1
      simp only [bdry, List.mem_append, List.mem_singleton] at hv_b
      rcases hv_b with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
      · exact hns (Wall.isSegmentList_subset st.hX'_seg _ hx1_mem)
      · exact hns (Wall.isSegmentList_subset st.hX'_seg _ (hinX_sub v h))
      · exact hns (Wall.isSegmentList_subset st.hX'_seg _ hxR_mem)
      · exact Set.disjoint_left.mp (hrails_disj k kR hkR) hv_k
          ((Path.mem_inner_iff (hrails_path kR).2.1 (hrails_path kR).1 v).mp (hinR_sub_inner v h)).1
      · rcases st.hY'_seg with hs | hs
        · exact hns (Wall.isSegmentList_subset hs _ hyR_mem)
        · exact hns (Wall.isSegmentList_subset hs _ (List.mem_reverse.mpr hyR_mem))
      · rcases st.hY'_seg with hs | hs
        · exact hns (Wall.isSegmentList_subset hs _ (hinY_sub v h))
        · exact hns (Wall.isSegmentList_subset hs _ (List.mem_reverse.mpr (hinY_sub v h)))
      · rcases st.hY'_seg with hs | hs
        · exact hns (Wall.isSegmentList_subset hs _ hy1_mem)
        · exact hns (Wall.isSegmentList_subset hs _ (List.mem_reverse.mpr hy1_mem))
      · exact Set.disjoint_left.mp (hrails_disj k k1 hk1) hv_k
          ((Path.mem_inner_iff (hrails_path k1).2.1 (hrails_path k1).1 v).mp (hinL_sub_inner v h)).1
    exact ⟨fun w hw h1 h2 => hinner_not_b w ((Path.mem_inner_iff (hpull_path k).2.1 (hpull_path k).1 w).mpr ⟨hw, h1, h2⟩),
      fun targetSide hstart => rail_cells_uniform_side hR_sub cellFaceR hcell_app_rim hnode_sameSide_off_bdry
        (hpull_path k) (hpull_len2 k) hinner_not_b targetSide hstart⟩
  exact ⟨{
    hS := hS, hrails_path := hrails_path, hrails_proper := hrails_proper, hrails_disj := hrails_disj
    S_sub := S_sub, embS := embS, vInv := vInv, eInv := eInv, R_sub := R_sub
    hS_sub := hS_sub, hvL := hvL, hvR := hvR, heR := heR, hR_sub := hR_sub, hR_sub_ord := hR_sub_ord
    R_rim := R_rim, hR_rim := hR_rim, hR_rim_cyl := hR_rim_cyl
    T_st := T_st, M_rim := M_rim, embR := embR, r_rim := r_rim
    hR_rim_c0 := hR_rim_c0, hR_rim_len := hR_rim_len, hM1_node := hM1_node
    hMr_val := hMr_val, hMr_chi2 := hMr_chi2, hMr_node := hMr_node
    hMr_lab := hMr_lab, hMr_t0 := hMr_t0, hMr_se := hMr_se
    hMr_unt := fun f hf => ⟨(hMr_unt f hf).1, (hMr_unt f hf).2.2.1⟩
    hr_lab := hr_lab, hr_new := hr_new
    hpull_path := hpull_path, hpull_first := hpull_first, hpull_last := hpull_last, hpull_len2 := hpull_len2
    hsite_node := hsite_node, hpull_first_site := hpull_first_site
    hx1_mem := hx1_mem, hxR_mem := hxR_mem, hyR_mem := hyR_mem, hy1_mem := hy1_mem
    hi_mono := hi_mono, hj_anti := hj_anti, hi1R := hi1R, hiR_lt := hiR_lt, hjR1 := hjR1, hj1_lt := hj1_lt
    hS_sites_len := hS_sites_len, hS_sites_getX := hS_sites_getX
    ΦR := ΦR, ndsR := ndsR, hndsR_len := hndsR_len, hndsR_iff := hndsR_iff
    hΦR_spec := fun k => ⟨(hΦR_spec k).1, (hΦR_spec k).2.1⟩
    ΦL := ΦL, ndsL := ndsL, hndsL_len := hndsL_len, hndsL_iff := hndsL_iff
    hΦL_spec := fun k => ⟨(hΦL_spec k).1, (hΦL_spec k).2.1⟩
    inX := inX, inY := inY, inR := inR, inL := inL, bdry := bdry, bdry_sub := bdry_sub
    rimX := rimX, rimY := rimY, Γ_rect := Γ_rect
    hinX_def := rfl, hinY_def := rfl, hbdry_def := rfl, hbdry_sub_def := rfl
    hrimX_def := rfl, hrimY_def := rfl, hΓ_def := rfl
    hX_slice := hX_slice, hY_slice := hY_slice
    hinX_sub := hinX_sub, hinY_sub := hinY_sub
    hinR_sub_inner := hinR_sub_inner, hinL_sub_inner := hinL_sub_inner
    hbdry_nd := hbdry_nd, hbdry_sub_V := hbdry_sub_V
    hΓ_len_pos := hΓ_len_pos, hbdry_len := hbdry_len, hΓ_labs := hΓ_labs, hΓ_cyc := hΓ_cyc
    z_rim0 := z_rim0, hz_rim0_def := rfl, hz_rim0_mem := hz_rim0_mem
    side := side, hside_def := rfl, hrim_not_side := hrim_not_side
    M_sp := M_sp, f_sp := f_sp, splitIn := splitIn
    hMsp_val := hMsp_val, hMsp_chi := hMsp_chi, hfsp_simple := hfsp_simple
    hMsp_node_iff := hMsp_node_iff, hMsp_app := hMsp_app, hMsp_ne_bdry := hMsp_ne_bdry
    hMsp_sf := hMsp_sf, hMsp_node_lt := hMsp_node_lt
    hMrect_val := hMrect_val, hMrect_chi := hMrect_chi
    hMrect_ori := hMrect_ori, hMrect_labs := hMrect_labs, hMrect_node_iff := hMrect_node_iff
    cellFaceR := cellFaceR, hcellFaceR_def := fun _ => rfl
    hcell_ne_out := hcell_ne_out, hcell_app_rim := hcell_app_rim
    keptIdxs := keptIdxs, hkept_nd := hkept_nd, hkept_mem := hkept_mem
    mkRectCell := mkRectCell, hmkRectCell_eq := fun i hki => by dsimp only [mkRectCell]; rw [dite_eq_left hki]
    rectCells := rectCells, hrectCells_def := rfl
    V_rect := V_rect, E_rect := E_rect, hV_rect_def := rfl, hE_rect_def := rfl
    hV_sub_st := hV_sub_st, hE_sub_st := hE_sub_st
    hnode_sameSide_off_bdry := hnode_sameSide_off_bdry
    hrail_uniform_side := hrail_uniform_side },
    rfl, rfl, rfl, rfl, rfl, hP_Msp⟩

private theorem cutDrawnStripToRect_buildCtx {S : Society} (hS : S.IsValid)
    {Z : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by omega))
    (hrails_path : ∀ k : Fin m, (st.rails k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hrails_proper : ∀ k : Fin m, ∀ v ∈ (st.rails k).inner, v ∉ S.sites)
    (hrails_disj : ∀ a b : Fin m, a ≠ b →
      Disjoint {v | v ∈ (st.rails a).verts} {v | v ∈ (st.rails b).verts}) :
    Nonempty (CutStripCtx S Z m hm st) := by
  classical
  have hΩ_nd : (st.X' ++ st.Y').Nodup :=
    List.nodup_append.mpr ⟨st.hX'_nd, st.hY'_nd, fun a ha b hb hab =>
      Set.disjoint_left.mp st.hXY'_disj ha (hab ▸ hb)⟩
  have hΩ_sub : ∀ v ∈ st.X' ++ st.Y', v ∈ st.V_st := fun v hv =>
    st.hsites_in v (List.mem_append.mp hv)
  obtain ⟨S_sub, embS, vInv, eInv, R_sub, hS_sub, hvL, hvR, _, heR, hR_sub, hR_sub_ord, _⟩ :=
    compactSubgraphSociety hS.1 (fun v hv => (st.hV_sub hv).1) st.hE_ends hΩ_nd hΩ_sub st.hR_rend st.hR_ord
  have hΩ_len4 : 4 ≤ S_sub.sites.length := by
    have hXsub_len : m ≤ st.X'.length := by have := st.hX'_sub.length_le; simpa using this
    have hYsub_len : m ≤ st.Y'.length := by have := st.hY'_sub.length_le; simpa using this
    have hlen : S_sub.sites.length = (st.X' ++ st.Y').length := by
      have := congrArg List.length embS.hsites; simpa using this
    simp only [List.length_append] at hlen; omega
  obtain ⟨rim⟩ := stripTracedRim_exists_data hS_sub hR_sub hR_sub_ord hΩ_len4
  let pullRail (k : Fin m) : Path := pullPath vInv eInv (st.rails k)
  have hpull_path : ∀ k : Fin m, (pullRail k).IsPathIn S_sub.graph {v | v < S_sub.graph.n} {e | e < S_sub.graph.m} := fun k => by
    have hRk_in : (st.rails k).IsPathIn S.graph st.V_st st.E_st := by
      have hp := hrails_path k
      refine ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => st.hrails_V k v hv, fun i => ?_⟩
      obtain ⟨hlt, _, hJ⟩ := hp.2.2.2.2 i
      exact ⟨hlt, st.hrails_E k _ (List.getElem_mem i.2), hJ⟩
    exact pullPath_isPathIn embS hS_sub hvR heR hRk_in
  have hpull_first : ∀ k : Fin m, (pullRail k).first = vInv (st.rails k).first := fun k => by
    cases hv : (st.rails k).verts with
    | nil => exact ((hrails_path k).1 hv).elim
    | cons x xs => simp [pullRail, pullPath, Path.first, hv]
  have hpull_last : ∀ k : Fin m, (pullRail k).last = vInv (st.rails k).last := fun k => by
    have hpos : 0 < (st.rails k).verts.length := List.length_pos_of_ne_nil (hrails_path k).1
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by simp [pullRail, pullPath]; omega),
        List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : (st.rails k).verts.length - 1 < (st.rails k).verts.length)]
    simp [pullRail, pullPath]
  have hpull_len2 : ∀ k : Fin m, 2 ≤ (pullRail k).verts.length := fun k => by
    have hne : (st.rails k).first ≠ (st.rails k).last := fun heq => by
      have hf : (st.rails k).first ∈ st.X' := st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩)
      have hl : (st.rails k).last ∈ st.Y' :=
        st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
      exact Set.disjoint_left.mp st.hXY'_disj hf (heq ▸ hl)
    have hpos : 0 < (st.rails k).verts.length := List.length_pos_of_ne_nil (hrails_path k).1
    have hge2 : 2 ≤ (st.rails k).verts.length := by
      by_contra hlt
      have h1 : (st.rails k).verts.length = 1 := by omega
      cases hv : (st.rails k).verts with
      | nil => simp [hv] at h1
      | cons a tl =>
        cases tl with
        | nil => exact hne (by simp [Path.first, Path.last, hv])
        | cons _ _ => simp [hv] at h1
    simpa [pullRail, pullPath] using hge2
  have hsite_node : ∀ u ∈ S_sub.sites, rim.R_rim.map.IsNode u := fun u hu => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨_, r0, _, pos0, _, _, hlab0⟩ := rim.hR_rim.outer_appears
    exact ⟨rim.R_rim.map.faceStep^[pos0 ⟨k, hk⟩] r0, hlab0 ⟨k, hk⟩⟩
  have hpull_first_site : ∀ k : Fin m, (pullRail k).first ∈ S_sub.sites := fun k => by
    rw [hpull_first k]
    have hm : (st.rails k).first ∈ st.X' ++ st.Y' :=
      List.mem_append_left _ (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩))
    rw [← embS.hsites, List.mem_map] at hm
    obtain ⟨u, hu, heq⟩ := hm; rwa [← heq, hvL u (hS_sub.2.2 u hu)]
  have hpull_last_site : ∀ k : Fin m, (pullRail k).last ∈ S_sub.sites := fun k => by
    rw [hpull_last k]
    have hm : (st.rails k).last ∈ st.X' ++ st.Y' :=
      List.mem_append_right _ (st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)))
    rw [← embS.hsites, List.mem_map] at hm
    obtain ⟨u, hu, heq⟩ := hm; rwa [← heq, hvL u (hS_sub.2.2 u hu)]
  have hR_rim_c_empty : (rim.R_rim.cells[rim.R_rim.center]'rim.hR_rim_cyl.1).edges = [] := by
    have h0 : rim.R_rim.cells[rim.R_rim.center]'rim.hR_rim_cyl.1 = rim.R_rim.cells[0]'(by have := rim.hR_rim_c0; have := rim.hR_rim_cyl.1; omega) := by
      congr 1; exact rim.hR_rim_c0
    rw [h0]; exact (rim.hR_rim_0 _).2
  let k1 : Fin m := ⟨1, by omega⟩
  let kR : Fin m := ⟨m - 2, by omega⟩
  obtain ⟨ΦR, ndsR, h1R, h2R, h3R, h4R, h5R, h6R, h7R⟩ :=
    tracePathInTracedMap rim.T_st rim.hR_rim rim.hR_rim_cyl (hpull_path kR) (hpull_len2 kR)
      (hsite_node _ (hpull_first_site kR)) (hsite_node _ (hpull_last_site kR))
      (fun _ _ h => List.not_mem_nil (hR_rim_c_empty ▸ h))
  obtain ⟨ΦL, ndsL, h1L, h2L, h3L, h4L, h5L, h6L, h7L⟩ :=
    tracePathInTracedMap rim.T_st rim.hR_rim rim.hR_rim_cyl (Path.reverse_isPathIn (hpull_path k1))
      (by simpa [Path.reverse] using hpull_len2 k1)
      (Path.reverse_first (hpull_path k1).1 ▸ hsite_node _ (hpull_last_site k1))
      (Path.reverse_last (hpull_path k1).1 ▸ hsite_node _ (hpull_first_site k1))
      (fun _ _ h => List.not_mem_nil (hR_rim_c_empty ▸ h))
  obtain ⟨ctx, _⟩ := cutDrawnStripToRect_buildCtx_of_choices hS hm st hrails_path hrails_proper hrails_disj
    S_sub embS vInv eInv R_sub hS_sub hvL hvR heR hR_sub hR_sub_ord rim
    ⟨ΦR, ndsR, h1R, h2R, h3R, h4R, h5R, h6R, h7R⟩
    ⟨ΦL, ndsL, h1L, h2L, h3L, h4L, h5L, h6L, h7L⟩
    (P := fun _ => True)
    (fun hΓ hlab => by
      obtain ⟨M_sp, f_sp, hspec⟩ := splitSide_exists rim.hMr_val (rim.hMr_chi.trans rim.T_st.sphere) hΓ _ _ hlab
      exact ⟨M_sp, f_sp, hspec, trivial⟩)
  exact ⟨ctx⟩

private theorem cutDrawnStripToRect_interior {S : Society} {Z : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip S Z m (by omega)} (ctx : CutStripCtx S Z m hm st) :
    ∀ k : Fin m, 2 ≤ k.1 → k.1 ≤ m - 3 →
      ∀ i : Fin ctx.R_sub.cells.length,
        (∃ e ∈ (pullPath ctx.vInv ctx.eInv (st.rails k)).edges, e ∈ ctx.R_sub.cells[i].edges) →
        onChosenSide ctx.M_rim.toMap ctx.Γ_rect ctx.side (ctx.cellFaceR i) := by
  intro k hklo hkhi
  let k1 : Fin m := ⟨1, by omega⟩
  let kR : Fin m := ⟨m - 2, by omega⟩
  let i1 := st.X'.idxOf (st.rails k1).first
  let iR := st.X'.idxOf (st.rails kR).first
  let jR := st.Y'.idxOf (st.rails kR).last
  let j1 := st.Y'.idxOf (st.rails k1).last
  let pullRail (j : Fin m) : Path := pullPath ctx.vInv ctx.eInv (st.rails j)
  have hk1 : k ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp only [k1] at this; omega
  have hkR : k ≠ kR := fun h => by have := congrArg Fin.val h; dsimp only [kR] at this; omega
  refine (ctx.hrail_uniform_side k hk1 hkR).2 ctx.side ?_
  let ik := st.X'.idxOf (st.rails k).first
  have hik1 : i1 < ik := ctx.hi_mono k1 k (Fin.mk_lt_mk.mpr (by omega))
  have hikR : ik < iR := ctx.hi_mono k kR (Fin.mk_lt_mk.mpr (by omega))
  have hiR_lt : iR < st.X'.length := ctx.hiR_lt
  have hj1_lt : j1 < st.Y'.length := ctx.hj1_lt
  have he0_lt : 0 < (pullRail k).edges.length := by
    have := (ctx.hpull_path k).2.2.1; have := ctx.hpull_len2 k; dsimp only [pullRail]; omega
  obtain ⟨hlt0, _, hJ0⟩ := (ctx.hpull_path k).2.2.2.2 ⟨0, he0_lt⟩
  obtain ⟨i0, hi0_mem, _⟩ := ctx.hR_sub.2.2.2.2.2.2.2.2.1 _ hlt0
  have hf_in_i0 : (pullRail k).first ∈ ctx.R_sub.cells[i0].verts := by
    obtain ⟨_, hv1, hv2⟩ := ctx.hR_sub.edge_ends_in_cell (List.getElem_mem i0.2) hi0_mem
    have hl2 : 2 ≤ (pullRail k).verts.length := ctx.hpull_len2 k
    rw [List.getD_eq_getElem _ _ (by omega : 0 < (pullRail k).verts.length),
        List.getD_eq_getElem _ _ (by omega : 1 < (pullRail k).verts.length)] at hJ0
    have hf0 : (pullRail k).verts[0]'(by omega) = (pullRail k).first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hf0] at hJ0
    rcases hJ0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ hv1
    · exact h2 ▸ hv2
  have hf_port : (pullRail k).first ∈ ctx.R_sub.cells[i0].ports :=
    ctx.hR_sub.node_in_cell_is_port (List.getElem_mem i0.2) hf_in_i0
      ((ctx.hM1_node _).mp (ctx.hsite_node _ (ctx.hpull_first_site k)))
  obtain ⟨r0, hr0_sf, pos0, _, _, hlab0⟩ := ctx.hcell_app_rim i0
  obtain ⟨q0, hq0, hq0_eq⟩ := List.mem_iff_getElem.mp hf_port
  let z0 : Fin ctx.M_rim.F := ctx.M_rim.faceStep^[pos0 ⟨q0, hq0⟩] r0
  have hlz0 : ctx.M_rim.lab z0 = some (pullRail k).first := hq0_eq ▸ hlab0 ⟨q0, hq0⟩
  have hz0_sf : ctx.M_rim.SameFace z0 (ctx.cellFaceR i0) :=
    (hr0_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r0 _)).symm
  have hz0_not_on : ¬ ctx.M_rim.OnCycle ctx.Γ_rect z0 := by
    rintro ⟨c, hc, hse⟩
    have hmem_rg : ∃ w : Fin ctx.T_st.map.F, z0 = ctx.embR w := by
      have hi0_rim : i0.1 + 1 < ctx.R_rim.cells.length := ctx.hR_rim_len ▸ Nat.add_lt_add_right i0.2 1
      have hiter : ∀ t, ctx.M_rim.faceStep^[t] (ctx.cellFaceR i0) =
          ctx.embR (ctx.T_st.map.faceStep^[t] (ctx.T_st.shrunkFace (fun _ => false) ⟨i0.1 + 1, hi0_rim⟩)) := by
        intro t; induction t with
        | zero => exact ctx.hcellFaceR_def i0
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          exact (ctx.hMr_unt _ (fun h => ctx.hcell_ne_out i0 (h.trans (ctx.T_st.map.toMap.sameFace_faceStep_iterate _ t).symm))).1
      rcases ctx.hMr_val.1.corner_orbit_split hz0_sf.symm with ⟨ho1, _⟩ | ⟨_, ho2⟩
      · obtain ⟨t, _, hteq⟩ := ctx.hMr_val.1.exists_lt_faceLength_of_sameFaceOrbit ho1
        exact ⟨_, hteq.symm.trans (hiter t)⟩
      · obtain ⟨t, _, hteq⟩ := ctx.hMr_val.1.exists_lt_faceLength_of_sameFaceOrbit ho2
        let L := ctx.M_rim.faceLength (ctx.cellFaceR i0)
        have hLpos : 0 < L := ctx.hMr_val.1.faceLength_pos _
        have hpred : ctx.M_rim.t0 (ctx.M_rim.faceStep^[(t + L - 1) % L] (ctx.cellFaceR i0)) = z0 := by
          have h1 : ctx.M_rim.toMap.faceStep (ctx.M_rim.toMap.faceStep^[(t + L - 1) % L] (ctx.cellFaceR i0)) =
              ctx.M_rim.toMap.faceStep^[t] (ctx.cellFaceR i0) := by
            rw [← Function.iterate_succ_apply' ctx.M_rim.toMap.faceStep,
              ← ctx.M_rim.toMap.faceStep_iterate_mod_faceLength (ctx.cellFaceR i0) (((t + L - 1) % L) + 1),
              show (((t + L - 1) % L) + 1) % L = t % L by
                rw [Nat.mod_add_mod, show t + L - 1 + 1 = t + L by omega, Nat.add_mod_right],
              ctx.M_rim.toMap.faceStep_iterate_mod_faceLength]
          exact ctx.hMr_val.1.t1_injective (h1.trans hteq)
        rw [← hpred, hiter, ctx.hMr_t0]; exact ⟨_, rfl⟩
    obtain ⟨w, hw_eq⟩ := hmem_rg
    rw [hw_eq] at hlz0 hse
    have hc_or : c ∈ ctx.rimX ∨ c ∈ ctx.ΦR.map ctx.embR ∨ c ∈ ctx.rimY ∨ c ∈ ctx.ΦL.map ctx.embR := by
      rw [ctx.hΓ_def] at hc; simpa [List.mem_append, or_assoc] using hc
    rcases hc_or with hrx | hpr | hry | hpl
    · rw [ctx.hrimX_def] at hrx
      simp only [List.mem_map, List.mem_range] at hrx
      obtain ⟨d, hd, rfl⟩ := hrx
      exact ctx.hr_new (st.X'.idxOf (st.rails ⟨1, by omega⟩).first + d)
        (by have := ctx.hS_sites_len; have := ctx.hiR_lt; omega) w hse
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hpr
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hf
      have hsp := ctx.hΦR_spec ⟨q, hq⟩
      have hfl_u : ctx.T_st.map.lab w = some (pullRail k).first := by rw [← ctx.hMr_lab]; exact hlz0
      have hse_T : ctx.T_st.map.SameEdge (ctx.ΦR[q]'hq) w := (ctx.hMr_se _ _).mp hse
      have hmem_ndsR : (pullRail k).first ∈ ctx.ndsR := by
        rcases (ctx.T_st.map.toMap.sameEdge_iff ctx.T_st.valid.1).mp hse_T with h | h | h | h
        · have heq := hsp.1.symm.trans (h ▸ hfl_u); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have heq := hsp.2.symm.trans (h ▸ hfl_u); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have heq := hsp.1.symm.trans ((ctx.T_st.valid.2.1 _).2.symm.trans (h ▸ hfl_u)); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have h1 : ctx.T_st.map.lab (ctx.T_st.map.t0 (ctx.T_st.map.t2 (ctx.ΦR[q]'hq))) = some (pullRail k).first := h ▸ hfl_u
          rw [ctx.T_st.valid.1.t0_t2, (ctx.T_st.valid.2.1 _).2] at h1
          have heq := hsp.2.symm.trans h1; rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
      have hmem_PR : (pullRail k).first ∈ (pullRail kR).verts := ((ctx.hndsR_iff _).mp hmem_ndsR).1
      obtain ⟨v, hvR_m, hv_eq⟩ := List.mem_map.mp hmem_PR
      have hveq : (st.rails k).first = v := by
        rw [ctx.hpull_first k] at hv_eq
        have h1 := (ctx.hvR (st.rails k).first (st.hrails_V k _ (by
          cases h : (st.rails k).verts with | nil => exact ((ctx.hrails_path k).1 h).elim | cons a _ => simp [Path.first, h]))).1
        have h2 := (ctx.hvR v (st.hrails_V kR v hvR_m)).1
        rw [← h1, ← h2, hv_eq]
      exact Set.disjoint_left.mp (ctx.hrails_disj k kR hkR) (by
        cases h : (st.rails k).verts with | nil => exact ((ctx.hrails_path k).1 h).elim | cons a _ => simp [Path.first, h]) (hveq ▸ hvR_m)
    · rw [ctx.hrimY_def] at hry
      simp only [List.mem_map, List.mem_range] at hry
      obtain ⟨d, hd, rfl⟩ := hry
      exact ctx.hr_new (st.X'.length + st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last + d)
        (by have := ctx.hS_sites_len; have := ctx.hj1_lt; omega) w hse
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hpl
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hf
      have hsp := ctx.hΦL_spec ⟨q, hq⟩
      have hfl_u : ctx.T_st.map.lab w = some (pullRail k).first := by rw [← ctx.hMr_lab]; exact hlz0
      have hse_T : ctx.T_st.map.SameEdge (ctx.ΦL[q]'hq) w := (ctx.hMr_se _ _).mp hse
      have hmem_ndsL : (pullRail k).first ∈ ctx.ndsL := by
        rcases (ctx.T_st.map.toMap.sameEdge_iff ctx.T_st.valid.1).mp hse_T with h | h | h | h
        · have heq := hsp.1.symm.trans (h ▸ hfl_u); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have heq := hsp.2.symm.trans (h ▸ hfl_u); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have heq := hsp.1.symm.trans ((ctx.T_st.valid.2.1 _).2.symm.trans (h ▸ hfl_u)); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have h1 : ctx.T_st.map.lab (ctx.T_st.map.t0 (ctx.T_st.map.t2 (ctx.ΦL[q]'hq))) = some (pullRail k).first := h ▸ hfl_u
          rw [ctx.T_st.valid.1.t0_t2, (ctx.T_st.valid.2.1 _).2] at h1
          have heq := hsp.2.symm.trans h1; rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
      have hmem_PL : (pullRail k).first ∈ (pullRail k1).verts := List.mem_reverse.mp ((ctx.hndsL_iff _).mp hmem_ndsL).1
      obtain ⟨v, hvL_m, hv_eq⟩ := List.mem_map.mp hmem_PL
      have hveq : (st.rails k).first = v := by
        rw [ctx.hpull_first k] at hv_eq
        have h1 := (ctx.hvR (st.rails k).first (st.hrails_V k _ (by
          cases h : (st.rails k).verts with | nil => exact ((ctx.hrails_path k).1 h).elim | cons a _ => simp [Path.first, h]))).1
        have h2 := (ctx.hvR v (st.hrails_V k1 v hvL_m)).1
        rw [← h1, ← h2, hv_eq]
      exact Set.disjoint_left.mp (ctx.hrails_disj k k1 hk1) (by
        cases h : (st.rails k).verts with | nil => exact ((ctx.hrails_path k).1 h).elim | cons a _ => simp [Path.first, h]) (hveq ▸ hvL_m)
  let r_prev := ctx.M_rim.faceStep^[ik - 1] ctx.r_rim
  let r_next := ctx.M_rim.faceStep^[ik] ctx.r_rim
  have hrp_mem : r_prev ∈ ctx.Γ_rect := by
    rw [ctx.hΓ_def]
    have : r_prev ∈ ctx.rimX := by
      rw [ctx.hrimX_def]
      dsimp only [i1, iR, k1, kR] at hik1 hikR
      exact List.mem_map.mpr ⟨ik - 1 - st.X'.idxOf (st.rails ⟨1, by omega⟩).first,
        List.mem_range.mpr (by omega), by dsimp only [r_prev]; congr 1; omega⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ this))
  have hrn_mem : r_next ∈ ctx.Γ_rect := by
    rw [ctx.hΓ_def]
    have : r_next ∈ ctx.rimX := by
      rw [ctx.hrimX_def]
      dsimp only [i1, iR, k1, kR] at hik1 hikR
      exact List.mem_map.mpr ⟨ik - st.X'.idxOf (st.rails ⟨1, by omega⟩).first,
        List.mem_range.mpr (by omega), by dsimp only [r_next]; congr 1; omega⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ this))
  have ht1_rn : ctx.M_rim.t1 r_next = ctx.M_rim.t0 r_prev := by
    have h1 : ctx.M_rim.toMap.faceStep r_prev = r_next := by
      dsimp only [r_prev, r_next]
      rw [← Function.iterate_succ_apply' ctx.M_rim.toMap.faceStep (ik - 1) ctx.r_rim]; congr 1; omega
    exact (congrArg ctx.M_rim.t1 h1).symm.trans (ctx.hMr_val.1.t1_t1 _)
  have hlab_rn : ctx.M_rim.lab r_next = some (pullRail k).first := by
    have hlen := ctx.hS_sites_len
    rw [ctx.hr_lab ik (by omega), ctx.hS_sites_getX ik (by omega), ctx.hpull_first k]
    have hk_mem : (st.rails k).first ∈ st.X' := st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩)
    exact congrArg (fun x => some (ctx.vInv x)) (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hk_mem))
  have hz0_rn : ctx.M_rim.SameFaceSide ctx.Γ_rect z0 (ctx.M_rim.t2 r_next) :=
    sameFaceSide_off_two_t1_adj_cycle_edges ctx.hMr_val.1 ctx.hMr_chi2 ctx.hΓ_cyc hrp_mem hrn_mem ht1_rn
      (ctx.hMr_val.2.2 z0 r_next _ hlz0 hlab_rn) hz0_not_on
  have htwo := ctx.M_rim.toMap.cycle_two_sides ctx.hMr_val.1 ctx.hMr_chi2 ctx.hΓ_cyc
  have ht2_rn_side : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.M_rim.t2 r_next) ctx.side := by
    have hnot_r : ¬ ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.M_rim.t2 r_next) ctx.r_rim := fun h => by
      have hsf : ctx.M_rim.SameFaceSide ctx.Γ_rect r_next ctx.r_rim :=
        (Map.sameFace_iff_eqvGen.mp (ctx.M_rim.toMap.sameFace_faceStep_iterate ctx.r_rim ik).symm).mono fun _ _ f => Or.inl f
      exact htwo.2.1 r_next hrn_mem (Relation.EqvGen.trans _ _ _ hsf h.symm)
    rcases htwo.2.2 ctx.z_rim0 ctx.hz_rim0_mem (ctx.M_rim.t2 r_next) with h | h
    · have hsf : ctx.M_rim.SameFaceSide ctx.Γ_rect ctx.z_rim0 ctx.r_rim := by
        rw [ctx.hz_rim0_def]
        exact (Map.sameFace_iff_eqvGen.mp (ctx.M_rim.toMap.sameFace_faceStep_iterate ctx.r_rim _).symm).mono fun _ _ f => Or.inl f
      exact (hnot_r (Relation.EqvGen.trans _ _ _ h hsf)).elim
    · rwa [← ctx.hside_def] at h
  exact ⟨z0, hlz0, hz0_not_on, Relation.EqvGen.trans _ _ _ hz0_rn ht2_rn_side, i0, hi0_mem, hz0_sf⟩

private theorem cutDrawnStripToRect_outer {S : Society} {Z : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip S Z m (by omega)} (ctx : CutStripCtx S Z m hm st) :
    ∀ k : Fin m, (k.1 = 0 ∨ k.1 = m - 1) → ∀ v ∈ (st.rails k).verts, v ∉ ctx.V_rect := by
  intro k hk_ext v hv hv_rect
  let k1 : Fin m := ⟨1, by omega⟩
  let kR : Fin m := ⟨m - 2, by omega⟩
  let i1 := st.X'.idxOf (st.rails k1).first
  let iR := st.X'.idxOf (st.rails kR).first
  let jR := st.Y'.idxOf (st.rails kR).last
  let j1 := st.Y'.idxOf (st.rails k1).last
  let pullRail (j : Fin m) : Path := pullPath ctx.vInv ctx.eInv (st.rails j)
  have hk1 : k ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp only [k1] at this; omega
  have hkR : k ≠ kR := fun h => by have := congrArg Fin.val h; dsimp only [kR] at this; omega
  have hnot_bdry : ∀ u ∈ (pullRail k).verts, u ∉ ctx.bdry_sub := by
    intro u hu hb
    by_cases hf : u = (pullRail k).first
    · subst hf
      rw [ctx.hbdry_sub_def] at hb
      obtain ⟨w, hwb, hweq⟩ := List.mem_map.mp hb
      have hweq2 : (st.rails k).first = w := by
        rw [ctx.hpull_first k] at hweq
        have h1 := (ctx.hvR (st.rails k).first (st.hsites_in _ (Or.inl (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩))))).1
        have h2 := (ctx.hvR w (ctx.hbdry_sub_V w hwb)).1
        rw [← h1, ← h2, hweq]
      have hkx : (st.rails k).first ∈ st.X' := st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩)
      have hidx_out : st.X'.idxOf (st.rails k).first < st.X'.idxOf (st.rails ⟨1, by omega⟩).first ∨
          st.X'.idxOf (st.rails ⟨m - 2, by omega⟩).first < st.X'.idxOf (st.rails k).first := by
        rcases hk_ext with h0 | hm1
        · left; exact ctx.hi_mono k ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        · right; exact ctx.hi_mono ⟨m - 2, by omega⟩ k (Fin.mk_lt_mk.mpr (by omega))
      have hi1R := ctx.hi1R
      rw [← hweq2, ctx.hbdry_def] at hwb
      simp only [List.mem_append, List.mem_singleton] at hwb
      rcases hwb with ((((((h | h) | h) | h) | h) | h) | h) | h
      · rw [h] at hidx_out; omega
      · rw [ctx.hinX_def] at h; simp only [List.mem_map, List.mem_range] at h
        obtain ⟨d, hd, hdeq⟩ := h
        have hiR_lt := ctx.hiR_lt
        rw [List.getD_eq_getElem _ _ (by omega)] at hdeq
        have hidx_eq : st.X'.idxOf (st.rails k).first = st.X'.idxOf (st.rails ⟨1, by omega⟩).first + 1 + d := by
          rw [← hdeq, st.hX'_nd.idxOf_getElem]
        omega
      · rw [h] at hidx_out; omega
      · exact Set.disjoint_left.mp (ctx.hrails_disj k kR hkR) (by
          cases hvs : (st.rails k).verts with | nil => exact ((ctx.hrails_path k).1 hvs).elim | cons a _ => simp [Path.first, hvs])
          ((Path.mem_inner_iff (ctx.hrails_path kR).2.1 (ctx.hrails_path kR).1 _).mp (ctx.hinR_sub_inner _ h)).1
      · exact Set.disjoint_left.mp st.hXY'_disj hkx (h ▸ ctx.hyR_mem)
      · exact Set.disjoint_left.mp st.hXY'_disj hkx (ctx.hinY_sub _ h)
      · exact Set.disjoint_left.mp st.hXY'_disj hkx (h ▸ ctx.hy1_mem)
      · exact Set.disjoint_left.mp (ctx.hrails_disj k k1 hk1) (by
          cases hvs : (st.rails k).verts with | nil => exact ((ctx.hrails_path k).1 hvs).elim | cons a _ => simp [Path.first, hvs])
          ((Path.mem_inner_iff (ctx.hrails_path k1).2.1 (ctx.hrails_path k1).1 _).mp (ctx.hinL_sub_inner _ h)).1
    · by_cases hl : u = (pullRail k).last
      · subst hl
        rw [ctx.hbdry_sub_def] at hb
        obtain ⟨w, hwb, hweq⟩ := List.mem_map.mp hb
        have hweq2 : (st.rails k).last = w := by
          rw [ctx.hpull_last k] at hweq
          have h1 := (ctx.hvR (st.rails k).last (st.hsites_in _ (Or.inr (st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)))))).1
          have h2 := (ctx.hvR w (ctx.hbdry_sub_V w hwb)).1
          rw [← h1, ← h2, hweq]
        have hky : (st.rails k).last ∈ st.Y' := st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
        have hidx_out : st.Y'.idxOf (st.rails k).last < st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last ∨
            st.Y'.idxOf (st.rails ⟨1, by omega⟩).last < st.Y'.idxOf (st.rails k).last := by
          rcases hk_ext with h0 | hm1
          · right; exact ctx.hj_anti k ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          · left; exact ctx.hj_anti ⟨m - 2, by omega⟩ k (Fin.mk_lt_mk.mpr (by omega))
        have hjR1 := ctx.hjR1
        rw [← hweq2, ctx.hbdry_def] at hwb
        simp only [List.mem_append, List.mem_singleton] at hwb
        rcases hwb with ((((((h | h) | h) | h) | h) | h) | h) | h
        · exact Set.disjoint_left.mp st.hXY'_disj (h ▸ ctx.hx1_mem) hky
        · exact Set.disjoint_left.mp st.hXY'_disj (ctx.hinX_sub _ h) hky
        · exact Set.disjoint_left.mp st.hXY'_disj (h ▸ ctx.hxR_mem) hky
        · exact Set.disjoint_left.mp (ctx.hrails_disj k kR hkR) (by
            have hpos := List.length_pos_of_ne_nil (ctx.hrails_path k).1
            unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
            exact List.getElem_mem _)
            ((Path.mem_inner_iff (ctx.hrails_path kR).2.1 (ctx.hrails_path kR).1 _).mp (ctx.hinR_sub_inner _ h)).1
        · rw [h] at hidx_out; omega
        · rw [ctx.hinY_def] at h; simp only [List.mem_map, List.mem_range] at h
          obtain ⟨d, hd, hdeq⟩ := h
          have hj1_lt := ctx.hj1_lt
          rw [List.getD_eq_getElem _ _ (by omega)] at hdeq
          have hidx_eq : st.Y'.idxOf (st.rails k).last = st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last + 1 + d := by
            rw [← hdeq, st.hY'_nd.idxOf_getElem]
          omega
        · rw [h] at hidx_out; omega
        · exact Set.disjoint_left.mp (ctx.hrails_disj k k1 hk1) (by
            have hpos := List.length_pos_of_ne_nil (ctx.hrails_path k).1
            unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
            exact List.getElem_mem _)
            ((Path.mem_inner_iff (ctx.hrails_path k1).2.1 (ctx.hrails_path k1).1 _).mp (ctx.hinL_sub_inner _ h)).1
      · exact (ctx.hrail_uniform_side k hk1 hkR).1 u hu hf hl hb
  have hk_cells_rim : ∀ i : Fin ctx.R_sub.cells.length,
      (∃ e ∈ (pullRail k).edges, e ∈ ctx.R_sub.cells[i].edges) →
      ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.cellFaceR i) ctx.r_rim := by
    refine (ctx.hrail_uniform_side k hk1 hkR).2 ctx.r_rim ?_
    have he0_lt : 0 < (pullRail k).edges.length := by
      have := (ctx.hpull_path k).2.2.1; have := ctx.hpull_len2 k; dsimp only [pullRail]; omega
    obtain ⟨hlt0, _, hJ0⟩ := (ctx.hpull_path k).2.2.2.2 ⟨0, he0_lt⟩
    obtain ⟨i0, hi0_mem, _⟩ := ctx.hR_sub.2.2.2.2.2.2.2.2.1 _ hlt0
    have hf_in_i0 : (pullRail k).first ∈ ctx.R_sub.cells[i0].verts := by
      obtain ⟨_, hv1, hv2⟩ := ctx.hR_sub.edge_ends_in_cell (List.getElem_mem i0.2) hi0_mem
      have hl2 : 2 ≤ (pullRail k).verts.length := ctx.hpull_len2 k
      rw [List.getD_eq_getElem _ _ (by omega : 0 < (pullRail k).verts.length),
          List.getD_eq_getElem _ _ (by omega : 1 < (pullRail k).verts.length)] at hJ0
      have hf0 : (pullRail k).verts[0]'(by omega) = (pullRail k).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hf0] at hJ0
      rcases hJ0 with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hv1; exact h2 ▸ hv2
    have hf_port : (pullRail k).first ∈ ctx.R_sub.cells[i0].ports :=
      ctx.hR_sub.node_in_cell_is_port (List.getElem_mem i0.2) hf_in_i0
        ((ctx.hM1_node _).mp (ctx.hsite_node _ (ctx.hpull_first_site k)))
    obtain ⟨r0, hr0_sf, pos0, _, _, hlab0⟩ := ctx.hcell_app_rim i0
    obtain ⟨q0, hq0, hq0_eq⟩ := List.mem_iff_getElem.mp hf_port
    let z0 : Fin ctx.M_rim.F := ctx.M_rim.faceStep^[pos0 ⟨q0, hq0⟩] r0
    have hlz0 : ctx.M_rim.lab z0 = some (pullRail k).first := hq0_eq ▸ hlab0 ⟨q0, hq0⟩
    let ik := st.X'.idxOf (st.rails k).first
    have hik_lt : ik < st.X'.length := List.idxOf_lt_length_iff.mpr (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩))
    have hlab_ik : ctx.M_rim.lab (ctx.M_rim.faceStep^[ik] ctx.r_rim) = some (pullRail k).first := by
      have hlen := ctx.hS_sites_len
      rw [ctx.hr_lab ik (by omega), ctx.hS_sites_getX ik hik_lt, ctx.hpull_first k]
      exact congrArg (fun x => some (ctx.vInv x)) (List.getElem_idxOf hik_lt)
    have hf_notb : (pullRail k).first ∉ ctx.bdry_sub := hnot_bdry _ (by
      cases hvs : (pullRail k).verts with | nil => exact ((ctx.hpull_path k).1 hvs).elim | cons a _ => simp [Path.first, hvs])
    have hz0_rim : ctx.M_rim.SameFaceSide ctx.Γ_rect z0 ctx.r_rim :=
      Relation.EqvGen.trans _ _ _
        (ctx.hnode_sameSide_off_bdry _ z0 (ctx.M_rim.faceStep^[ik] ctx.r_rim) hlz0 hlab_ik hf_notb)
        ((Map.sameFace_iff_eqvGen.mp (ctx.M_rim.toMap.sameFace_faceStep_iterate ctx.r_rim ik).symm).mono fun _ _ f => Or.inl f)
    have hz0_not_on : ¬ ctx.M_rim.OnCycle ctx.Γ_rect z0 := by
      rintro ⟨c, hc, hse⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
      apply hf_notb
      rcases (ctx.M_rim.toMap.sameEdge_iff ctx.hMr_val.1).mp hse with h | h | h | h
      · have heq := (ctx.hΓ_labs ⟨q, hq⟩).1.symm.trans (h ▸ hlz0); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
      · have heq := (ctx.hΓ_labs ⟨q, hq⟩).2.symm.trans (h ▸ hlz0); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
      · have heq := (ctx.hΓ_labs ⟨q, hq⟩).1.symm.trans ((ctx.hMr_val.2.1 _).2.symm.trans (h ▸ hlz0)); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
      · have h1 : ctx.M_rim.lab (ctx.M_rim.t0 (ctx.M_rim.t2 (ctx.Γ_rect[q]'hq))) = some (pullRail k).first := h ▸ hlz0
        rw [ctx.hMr_val.1.t0_t2, (ctx.hMr_val.2.1 _).2] at h1
        have heq := (ctx.hΓ_labs ⟨q, hq⟩).2.symm.trans h1; rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
    exact ⟨z0, hlz0, hz0_not_on, hz0_rim, i0, hi0_mem, (hr0_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r0 _)).symm⟩
  let u := ctx.vInv v
  have hu_mem : u ∈ (pullRail k).verts := List.mem_map_of_mem hv
  have hu_notb : u ∉ ctx.bdry_sub := hnot_bdry u hu_mem
  have hEL := (ctx.hpull_path k).2.2.1
  obtain ⟨t, ht, hget_t⟩ := List.mem_iff_getElem.mp hu_mem
  let te := if t < (pullRail k).edges.length then t else t - 1
  have hte_lt : te < (pullRail k).edges.length := by
    have := ctx.hpull_len2 k; dsimp only [te, pullRail] at hEL ht ⊢; split_ifs <;> omega
  obtain ⟨hlt_te, _, hJ_te⟩ := (ctx.hpull_path k).2.2.2.2 ⟨te, hte_lt⟩
  obtain ⟨i_e, hi_e_mem, _⟩ := ctx.hR_sub.2.2.2.2.2.2.2.2.1 _ hlt_te
  have hu_in_ie : u ∈ ctx.R_sub.cells[i_e].verts := by
    obtain ⟨_, hv1, hv2⟩ := ctx.hR_sub.edge_ends_in_cell (List.getElem_mem i_e.2) hi_e_mem
    have hEL' : (pullRail k).edges.length + 1 = (pullRail k).verts.length := hEL
    rw [List.getD_eq_getElem _ _ (by omega : te < (pullRail k).verts.length),
        List.getD_eq_getElem _ _ (by omega : te + 1 < (pullRail k).verts.length)] at hJ_te
    simp only [Fin.getElem_fin] at hJ_te
    have hte_eq : (pullRail k).verts[te]'(by omega) = u ∨ (pullRail k).verts[te + 1]'(by omega) = u := by
      dsimp only [te]; split_ifs
      · left; exact hget_t
      · right; rw [← hget_t]; congr 1; omega
    rcases hte_eq with heq | heq <;> rw [heq] at hJ_te
    · rcases hJ_te with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hv1; exact h2 ▸ hv2
    · rcases hJ_te with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hv2; exact h1 ▸ hv1
  have hie_rim : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.cellFaceR i_e) ctx.r_rim :=
    hk_cells_rim i_e ⟨_, List.getElem_mem hte_lt, hi_e_mem⟩
  rw [ctx.hV_rect_def] at hv_rect
  rcases hv_rect with hnode | ⟨c, hc, hvc⟩
  · obtain ⟨u', hu'_sp, hu'_eq⟩ := (ctx.hMrect_node_iff v).mp hnode
    have hu'_eq2 : u' = u := by
      have h1 := (ctx.hvR v (st.hrails_V k v hv)).1
      exact ctx.embS.hv_inj (ctx.hMsp_node_lt u' hu'_sp) (ctx.hvR v (st.hrails_V k v hv)).2 (hu'_eq.trans h1.symm)
    subst hu'_eq2
    obtain ⟨z_sp, hz_sp_mem, hz_sp_lab⟩ := (ctx.hMsp_node_iff u).mp hu'_sp
    have hz_sp_side : onChosenSide ctx.M_rim.toMap ctx.Γ_rect ctx.side z_sp := by
      rcases hz_sp_mem with hs | hon
      · exact hs
      · exfalso; obtain ⟨c0, hc0, hse0⟩ := hon; obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc0
        apply hu_notb
        rcases (ctx.M_rim.toMap.sameEdge_iff ctx.hMr_val.1).mp hse0 with h | h | h | h
        · have heq := (ctx.hΓ_labs ⟨q, hq⟩).1.symm.trans (h ▸ hz_sp_lab); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have heq := (ctx.hΓ_labs ⟨q, hq⟩).2.symm.trans (h ▸ hz_sp_lab); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have heq := (ctx.hΓ_labs ⟨q, hq⟩).1.symm.trans ((ctx.hMr_val.2.1 _).2.symm.trans (h ▸ hz_sp_lab)); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have h1 : ctx.M_rim.lab (ctx.M_rim.t0 (ctx.M_rim.t2 (ctx.Γ_rect[q]'hq))) = some u := h ▸ hz_sp_lab
          rw [ctx.hMr_val.1.t0_t2, (ctx.hMr_val.2.1 _).2] at h1
          have heq := (ctx.hΓ_labs ⟨q, hq⟩).2.symm.trans h1; rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
    have hu_port : u ∈ ctx.R_sub.cells[i_e].ports :=
      ctx.hR_sub.node_in_cell_is_port (List.getElem_mem i_e.2) hu_in_ie
        ((ctx.hM1_node u).mp ((ctx.T_st.isNode_iff u).mp ((ctx.hMr_node u).mp ⟨z_sp, hz_sp_lab⟩)))
    obtain ⟨r0, hr0_sf, pos0, _, _, hlab0⟩ := ctx.hcell_app_rim i_e
    obtain ⟨q0, hq0, hq0_eq⟩ := List.mem_iff_getElem.mp hu_port
    let z_ie := ctx.M_rim.faceStep^[pos0 ⟨q0, hq0⟩] r0
    have hsf_zie : ctx.M_rim.SameFaceSide ctx.Γ_rect z_ie (ctx.cellFaceR i_e) :=
      (Map.sameFace_iff_eqvGen.mp (hr0_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r0 _)).symm).mono fun _ _ f => Or.inl f
    exact ctx.hrim_not_side (Relation.EqvGen.trans _ _ _ hie_rim.symm (Relation.EqvGen.trans _ _ _ hsf_zie.symm
      (Relation.EqvGen.trans _ _ _ (ctx.hnode_sameSide_off_bdry u z_ie z_sp (hq0_eq ▸ hlab0 ⟨q0, hq0⟩) hz_sp_lab hu_notb) hz_sp_side)))
  · rw [ctx.hrectCells_def] at hc
    obtain ⟨ic, hic, rfl⟩ := List.mem_map.mp hc
    have hki : onChosenSide ctx.M_rim.toMap ctx.Γ_rect ctx.side (ctx.cellFaceR ic) := (ctx.hkept_mem ic).mp hic
    rw [ctx.hmkRectCell_eq ic hki] at hvc
    obtain ⟨u', hu'_in, hu'_eq⟩ := List.mem_map.mp hvc
    have hu'_eq2 : u' = u := ctx.embS.hv_inj ((ctx.hR_sub.cell_props (List.getElem_mem ic.2)).2.2.1 u' hu'_in)
      (ctx.hvR v (st.hrails_V k v hv)).2 (hu'_eq.trans (ctx.hvR v (st.hrails_V k v hv)).1.symm)
    subst hu'_eq2
    by_cases hsame : ic = i_e
    · subst hsame; exact ctx.hrim_not_side (Relation.EqvGen.trans _ _ _ hie_rim.symm hki)
    · have hu_node : ctx.R_sub.map.IsNode u := ctx.hR_sub.shared_vert_is_node hsame hu'_in hu_in_ie
      have hu_p1 : u ∈ ctx.R_sub.cells[ic].ports := ctx.hR_sub.node_in_cell_is_port (List.getElem_mem ic.2) hu'_in hu_node
      have hu_p2 : u ∈ ctx.R_sub.cells[i_e].ports := ctx.hR_sub.node_in_cell_is_port (List.getElem_mem i_e.2) hu_in_ie hu_node
      obtain ⟨r1, hr1_sf, pos1, _, _, hlab1⟩ := ctx.hcell_app_rim ic
      obtain ⟨r2, hr2_sf, pos2, _, _, hlab2⟩ := ctx.hcell_app_rim i_e
      obtain ⟨q1, hq1, hq1_eq⟩ := List.mem_iff_getElem.mp hu_p1
      obtain ⟨q2, hq2, hq2_eq⟩ := List.mem_iff_getElem.mp hu_p2
      have h1 : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.M_rim.faceStep^[pos1 ⟨q1, hq1⟩] r1) ctx.side :=
        Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp (hr1_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r1 _)).symm).mono fun _ _ f => Or.inl f) hki
      have h2 : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.M_rim.faceStep^[pos2 ⟨q2, hq2⟩] r2) ctx.r_rim :=
        Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp (hr2_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r2 _)).symm).mono fun _ _ f => Or.inl f) hie_rim
      exact ctx.hrim_not_side (Relation.EqvGen.trans _ _ _ h2.symm
        (Relation.EqvGen.trans _ _ _ (ctx.hnode_sameSide_off_bdry u _ _ (hq2_eq ▸ hlab2 ⟨q2, hq2⟩) (hq1_eq ▸ hlab1 ⟨q1, hq1⟩) hu_notb) h1))

private theorem cutDrawnStripToRect_keep_rim_interior {S : Society} {Z : Finset ℕ} {m : ℕ}
    {hm : 4 ≤ m} {st : DrawnIsolatedStrip S Z m (by omega)} (ctx : CutStripCtx S Z m hm st)
    (u : ℕ) (hu_inXY : u ∈ ctx.inX ∨ u ∈ ctx.inY) (ic : Fin ctx.R_sub.cells.length)
    (hu_in_ic : ctx.vInv u ∈ ctx.R_sub.cells[ic].verts) :
    onChosenSide ctx.M_rim.toMap ctx.Γ_rect ctx.side (ctx.cellFaceR ic) := by
  let k1 : Fin m := ⟨1, by omega⟩
  let kR : Fin m := ⟨m - 2, by omega⟩
  have hu_site : u ∈ st.X' ∨ u ∈ st.Y' := hu_inXY.elim (fun h => Or.inl (ctx.hinX_sub u h)) (fun h => Or.inr (ctx.hinY_sub u h))
  have hu_in_S_sites : u ∈ S.sites := by
    rcases hu_site with h | h
    · obtain ⟨r, hr⟩ := st.hX'_seg; exact List.mem_rotate.mp (hr.subset h)
    · rcases st.hY'_seg with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact List.mem_rotate.mp (hr.subset h)
      · exact List.mem_rotate.mp (hr.subset (List.mem_reverse.mpr h))
  have hu_st : u ∈ st.V_st := st.hsites_in u hu_site
  have hu_sub_site : ctx.vInv u ∈ ctx.S_sub.sites := by
    have hm : u ∈ ctx.S_sub.sites.map ctx.embS.vEmb := by
      rw [ctx.embS.hsites, List.mem_append]; exact hu_site
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hm
    have hw_lt : w < ctx.S_sub.graph.n := ctx.hS_sub.2.2 w hw
    exact (ctx.embS.hv_inj hw_lt (ctx.hvR u hu_st).2 (hweq.trans (ctx.hvR u hu_st).1.symm)) ▸ hw
  have hu_node : ctx.R_sub.map.IsNode (ctx.vInv u) := by
    obtain ⟨_, r, _, pos, _, _, hlab⟩ := ctx.hR_sub.outer_appears
    obtain ⟨q, hq, hq_eq⟩ := List.mem_iff_getElem.mp hu_sub_site
    exact ⟨ctx.R_sub.map.faceStep^[pos ⟨q, hq⟩] r, (hlab ⟨q, hq⟩).trans (congrArg some hq_eq)⟩
  have hu_port : ctx.vInv u ∈ ctx.R_sub.cells[ic].ports :=
    ctx.hR_sub.node_in_cell_is_port (List.getElem_mem ic.2) hu_in_ic hu_node
  have hic_lt : ic.1 + 1 < ctx.R_rim.cells.length := by rw [ctx.hR_rim_len]; exact Nat.succ_lt_succ ic.2
  let sh : Fin ctx.T_st.map.F := ctx.T_st.shrunkFace (fun _ => false) ⟨ic.1 + 1, hic_lt⟩
  have hsh_ne_out : ¬ ctx.T_st.map.SameFace ctx.T_st.outerFlag sh := fun h => by
    have hne : (⟨ic.1 + 1, hic_lt⟩ : Fin ctx.R_rim.cells.length).1 ≠ ctx.R_rim.center := by
      rw [ctx.hR_rim_c0]; dsimp only; omega
    have hsh_eq : sh = (ctx.T_st.cellData ⟨ic.1 + 1, hic_lt⟩ hne).faceA := by
      dsimp only [sh, TracedMap.shrunkFace]; rw [dite_eq_right hne]; rfl
    exact (ctx.T_st.cell_ne_outer ⟨ic.1 + 1, hic_lt⟩ hne).1 (hsh_eq ▸ h.symm)
  have hiter_emb : ∀ k : ℕ, ctx.M_rim.faceStep^[k] (ctx.embR sh) = ctx.embR (ctx.T_st.map.faceStep^[k] sh) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (ctx.hMr_unt _ (fun h => hsh_ne_out (h.trans (ctx.T_st.map.toMap.sameFace_faceStep_iterate sh k).symm))).1
  obtain ⟨r0, hr0_sf, pos0, _, _, hlab0⟩ := ctx.hcell_app_rim ic
  obtain ⟨q0, hq0, hq0_eq⟩ := List.mem_iff_getElem.mp hu_port
  let z_raw : Fin ctx.M_rim.F := ctx.M_rim.faceStep^[pos0 ⟨q0, hq0⟩] r0
  have hzraw_sf : ctx.M_rim.SameFace (ctx.embR sh) z_raw := by
    rw [← ctx.hcellFaceR_def ic]
    exact hr0_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r0 _)
  have hzraw_lab : ctx.M_rim.lab z_raw = some (ctx.vInv u) := hq0_eq ▸ hlab0 ⟨q0, hq0⟩
  have hex_zT : ∃ z_T : Fin ctx.T_st.map.F,
      ctx.M_rim.SameFace (ctx.cellFaceR ic) (ctx.embR z_T) ∧ ctx.T_st.map.lab z_T = some (ctx.vInv u) := by
    rcases ctx.hMr_val.1.corner_orbit_split hzraw_sf with ⟨ho1, _⟩ | ⟨_, ho2⟩
    · obtain ⟨j, _, hjeq⟩ := ctx.hMr_val.1.exists_lt_faceLength_of_sameFaceOrbit ho1
      refine ⟨ctx.T_st.map.faceStep^[j] sh, ?_, ?_⟩
      · rw [← hiter_emb j, hjeq, ctx.hcellFaceR_def ic]; exact hzraw_sf
      · rw [← ctx.hMr_lab, ← hiter_emb j, hjeq]; exact hzraw_lab
    · obtain ⟨j, _, hjeq⟩ := ctx.hMr_val.1.exists_lt_faceLength_of_sameFaceOrbit ho2
      refine ⟨ctx.T_st.map.faceStep^[j] sh, ?_, ?_⟩
      · rw [← hiter_emb j, hjeq, ctx.hcellFaceR_def ic]; exact hzraw_sf.trans (ctx.M_rim.toMap.sameFace_t1 z_raw)
      · rw [← ctx.hMr_lab, ← hiter_emb j, hjeq, (ctx.hMr_val.2.1 z_raw).1]; exact hzraw_lab
  obtain ⟨z_T, hz0_sf, hzT_lab⟩ := hex_zT
  let z0 : Fin ctx.M_rim.F := ctx.embR z_T
  have hlz0 : ctx.M_rim.lab z0 = some (ctx.vInv u) := (ctx.hMr_lab z_T).trans hzT_lab
  -- `u` is not on paths `1` or `m - 2` (it lies strictly inside `inX` or `inY`, while `st.rails`
  -- are proper paths):
  have hu_miss_k1 : u ∉ (st.rails k1).verts := fun hm => by
    have hbd_nd := ctx.hbdry_nd
    rw [ctx.hbdry_def] at hbd_nd
    have hu_not_ends : u ≠ (st.rails k1).first ∧ u ≠ (st.rails k1).last := by
      constructor
      · intro h; subst h
        rcases hu_inXY with hX | hY
        · have hdup := List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hbd_nd).1).1).1).1).1).1
          exact hdup.2.2 _ (List.mem_singleton.mpr rfl) _ hX rfl
        · exact Set.disjoint_left.mp st.hXY'_disj (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k1, rfl⟩)) (ctx.hinY_sub _ hY)
      · intro h; subst h
        rcases hu_inXY with hX | hY
        · exact Set.disjoint_left.mp st.hXY'_disj (ctx.hinX_sub _ hX) (st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k1, rfl⟩)))
        · have hdup := List.nodup_append.mp (List.nodup_append.mp hbd_nd).1
          exact hdup.2.2 _ (List.mem_append_right _ hY) _ (List.mem_singleton.mpr rfl) rfl
    have hin : u ∈ (st.rails k1).inner := (Path.mem_inner_iff (ctx.hrails_path k1).2.1 (ctx.hrails_path k1).1 u).mpr ⟨hm, hu_not_ends.1, hu_not_ends.2⟩
    exact ctx.hrails_proper k1 u hin hu_in_S_sites
  have hu_miss_kR : u ∉ (st.rails kR).verts := fun hm => by
    have hbd_nd := ctx.hbdry_nd
    rw [ctx.hbdry_def] at hbd_nd
    have hu_not_ends : u ≠ (st.rails kR).first ∧ u ≠ (st.rails kR).last := by
      constructor
      · intro h; subst h
        rcases hu_inXY with hX | hY
        · have hdup := List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hbd_nd).1).1).1).1).1
          exact hdup.2.2 _ (List.mem_append_right _ hX) _ (List.mem_singleton.mpr rfl) rfl
        · exact Set.disjoint_left.mp st.hXY'_disj (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨kR, rfl⟩)) (ctx.hinY_sub _ hY)
      · intro h; subst h
        rcases hu_inXY with hX | hY
        · exact Set.disjoint_left.mp st.hXY'_disj (ctx.hinX_sub _ hX) (st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨kR, rfl⟩)))
        · have hdup := List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hbd_nd).1).1
          exact hdup.2.2 _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) _ hY rfl
    have hin : u ∈ (st.rails kR).inner := (Path.mem_inner_iff (ctx.hrails_path kR).2.1 (ctx.hrails_path kR).1 u).mpr ⟨hm, hu_not_ends.1, hu_not_ends.2⟩
    exact ctx.hrails_proper kR u hin hu_in_S_sites
  have hz0_not_on : ¬ ctx.M_rim.OnCycle ctx.Γ_rect z0 := by
    rintro ⟨c, hc, hse⟩
    rw [ctx.hΓ_def] at hc
    simp only [List.mem_append] at hc
    rcases hc with ((hrx | hpr) | hry) | hpl
    · rw [ctx.hrimX_def] at hrx; simp only [List.mem_map, List.mem_range] at hrx
      obtain ⟨d, hd, rfl⟩ := hrx
      exact ctx.hr_new _ (by have := ctx.hS_sites_len; have := ctx.hiR_lt; omega) z_T hse
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hpr
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hf
      have hsp := ctx.hΦR_spec ⟨q, hq⟩
      have hse_T : ctx.T_st.map.SameEdge (ctx.ΦR[q]'hq) z_T := (ctx.hMr_se _ _).mp hse
      have hmem_ndsR : ctx.vInv u ∈ ctx.ndsR := by
        rcases (ctx.T_st.map.toMap.sameEdge_iff ctx.T_st.valid.1).mp hse_T with h | h | h | h
        · have heq := hsp.1.symm.trans (h ▸ hzT_lab); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have heq := hsp.2.symm.trans (h ▸ hzT_lab); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have heq := hsp.1.symm.trans ((ctx.T_st.valid.2.1 _).2.symm.trans (h ▸ hzT_lab)); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have h1 : ctx.T_st.map.lab (ctx.T_st.map.t0 (ctx.T_st.map.t2 (ctx.ΦR[q]'hq))) = some (ctx.vInv u) := h ▸ hzT_lab
          rw [ctx.T_st.valid.1.t0_t2, (ctx.T_st.valid.2.1 _).2] at h1
          have heq := hsp.2.symm.trans h1; rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
      obtain ⟨v, hvR, hveq⟩ := List.mem_map.mp ((ctx.hndsR_iff _).mp hmem_ndsR).1
      have hvu : u = v := by rw [← (ctx.hvR u hu_st).1, ← hveq, (ctx.hvR v (st.hrails_V kR v hvR)).1]
      exact hu_miss_kR (hvu ▸ hvR)
    · rw [ctx.hrimY_def] at hry; simp only [List.mem_map, List.mem_range] at hry
      obtain ⟨d, hd, rfl⟩ := hry
      exact ctx.hr_new _ (by have := ctx.hS_sites_len; have := ctx.hj1_lt; omega) z_T hse
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hpl
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hf
      have hsp := ctx.hΦL_spec ⟨q, hq⟩
      have hse_T : ctx.T_st.map.SameEdge (ctx.ΦL[q]'hq) z_T := (ctx.hMr_se _ _).mp hse
      have hmem_ndsL : ctx.vInv u ∈ ctx.ndsL := by
        rcases (ctx.T_st.map.toMap.sameEdge_iff ctx.T_st.valid.1).mp hse_T with h | h | h | h
        · have heq := hsp.1.symm.trans (h ▸ hzT_lab); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have heq := hsp.2.symm.trans (h ▸ hzT_lab); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have heq := hsp.1.symm.trans ((ctx.T_st.valid.2.1 _).2.symm.trans (h ▸ hzT_lab)); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        · have h1 : ctx.T_st.map.lab (ctx.T_st.map.t0 (ctx.T_st.map.t2 (ctx.ΦL[q]'hq))) = some (ctx.vInv u) := h ▸ hzT_lab
          rw [ctx.T_st.valid.1.t0_t2, (ctx.T_st.valid.2.1 _).2] at h1
          have heq := hsp.2.symm.trans h1; rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
      obtain ⟨v, hvL, hveq⟩ := List.mem_map.mp (List.mem_reverse.mp ((ctx.hndsL_iff _).mp hmem_ndsL).1)
      have hvu : u = v := by rw [← (ctx.hvR u hu_st).1, ← hveq, (ctx.hvR v (st.hrails_V k1 v hvL)).1]
      exact hu_miss_k1 (hvu ▸ hvL)
  -- Find the boundary cycle position `pos` of `u` strictly inside `rimX` or `rimY` so both
  -- `pos - 1` and `pos` lie in `Γ_rect`!
  have hpos : ∃ pos : ℕ, 0 < pos ∧ pos < ctx.S_sub.sites.length ∧
      ctx.M_rim.faceStep^[pos - 1] ctx.r_rim ∈ ctx.Γ_rect ∧
      ctx.M_rim.faceStep^[pos] ctx.r_rim ∈ ctx.Γ_rect ∧
      ctx.M_rim.lab (ctx.M_rim.faceStep^[pos] ctx.r_rim) = some (ctx.vInv u) := by
    rcases hu_inXY with hX | hY
    · rw [ctx.hinX_def] at hX; simp only [List.mem_map, List.mem_range] at hX
      obtain ⟨d, hd, rfl⟩ := hX
      have hi1R := ctx.hi1R; have hiR_lt := ctx.hiR_lt; have hlen := ctx.hS_sites_len
      let pos := st.X'.idxOf (st.rails ⟨1, by omega⟩).first + 1 + d
      refine ⟨pos, by omega, by omega, ?_, ?_, ?_⟩
      · rw [ctx.hΓ_def]
        have : ctx.M_rim.faceStep^[pos - 1] ctx.r_rim ∈ ctx.rimX := by
          rw [ctx.hrimX_def]; exact List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), by dsimp only [pos]; congr 1; omega⟩
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ this))
      · rw [ctx.hΓ_def]
        have : ctx.M_rim.faceStep^[pos] ctx.r_rim ∈ ctx.rimX := by
          rw [ctx.hrimX_def]; exact List.mem_map.mpr ⟨d + 1, List.mem_range.mpr (by omega), by dsimp only [pos]; congr 1; omega⟩
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ this))
      · rw [ctx.hr_lab pos (by omega), ctx.hS_sites_getX pos (by omega), List.getD_eq_getElem _ _ (by omega)]
    · rw [ctx.hinY_def] at hY; simp only [List.mem_map, List.mem_range] at hY
      obtain ⟨d, hd, rfl⟩ := hY
      have hjR1 := ctx.hjR1; have hj1_lt := ctx.hj1_lt; have hlen := ctx.hS_sites_len
      let jpos := st.Y'.idxOf (st.rails ⟨m - 2, by omega⟩).last + 1 + d
      let pos := st.X'.length + jpos
      refine ⟨pos, by omega, by omega, ?_, ?_, ?_⟩
      · rw [ctx.hΓ_def]
        have : ctx.M_rim.faceStep^[pos - 1] ctx.r_rim ∈ ctx.rimY := by
          rw [ctx.hrimY_def]; exact List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), by dsimp only [pos, jpos]; congr 1; omega⟩
        exact List.mem_append_left _ (List.mem_append_right _ this)
      · rw [ctx.hΓ_def]
        have : ctx.M_rim.faceStep^[pos] ctx.r_rim ∈ ctx.rimY := by
          rw [ctx.hrimY_def]; exact List.mem_map.mpr ⟨d + 1, List.mem_range.mpr (by omega), by dsimp only [pos, jpos]; congr 1; omega⟩
        exact List.mem_append_left _ (List.mem_append_right _ this)
      · rw [ctx.hr_lab pos (by omega), List.getD_eq_getElem _ _ (by omega)]
        have hsite_eq : ctx.S_sub.sites[pos]'(by omega) = ctx.vInv (st.Y'[jpos]'(by omega)) := by
          have h1 : ctx.embS.vEmb (ctx.S_sub.sites[pos]'(by omega)) = st.Y'[jpos]'(by omega) := by
            have h2 := congrArg (fun l => l[pos]?) ctx.embS.hsites
            rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
                List.getElem?_append_right (by dsimp only [pos]; omega),
                show pos - st.X'.length = jpos by dsimp only [pos]; omega,
                List.getElem?_eq_getElem (by omega)] at h2
            exact Option.some.inj h2
          exact ctx.embS.hv_inj (ctx.hS_sub.2.2 _ (List.getElem_mem _))
            (ctx.hvR _ (st.hsites_in _ (Or.inr (List.getElem_mem _)))).2
            (h1.trans (ctx.hvR _ (st.hsites_in _ (Or.inr (List.getElem_mem _)))).1.symm)
        rw [hsite_eq]
  obtain ⟨pos, hpos0, _, hrp_mem, hrn_mem, hlab_rn⟩ := hpos
  let r_prev := ctx.M_rim.faceStep^[pos - 1] ctx.r_rim
  let r_next := ctx.M_rim.faceStep^[pos] ctx.r_rim
  have ht1_rn : ctx.M_rim.t1 r_next = ctx.M_rim.t0 r_prev := by
    have h1 : ctx.M_rim.toMap.faceStep r_prev = r_next := by
      dsimp only [r_prev, r_next]
      rw [← Function.iterate_succ_apply' ctx.M_rim.toMap.faceStep (pos - 1) ctx.r_rim]; congr 1; omega
    exact (congrArg ctx.M_rim.t1 h1).symm.trans (ctx.hMr_val.1.t1_t1 _)
  have hz0_rn : ctx.M_rim.SameFaceSide ctx.Γ_rect z0 (ctx.M_rim.t2 r_next) :=
    sameFaceSide_off_two_t1_adj_cycle_edges ctx.hMr_val.1 ctx.hMr_chi2 ctx.hΓ_cyc hrp_mem hrn_mem ht1_rn
      (ctx.hMr_val.2.2 z0 r_next _ hlz0 hlab_rn) hz0_not_on
  have htwo := ctx.M_rim.toMap.cycle_two_sides ctx.hMr_val.1 ctx.hMr_chi2 ctx.hΓ_cyc
  have ht2_rn_side : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.M_rim.t2 r_next) ctx.side := by
    have hnot_r : ¬ ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.M_rim.t2 r_next) ctx.r_rim := fun h => by
      have hsf : ctx.M_rim.SameFaceSide ctx.Γ_rect r_next ctx.r_rim :=
        (Map.sameFace_iff_eqvGen.mp (ctx.M_rim.toMap.sameFace_faceStep_iterate ctx.r_rim pos).symm).mono fun _ _ f => Or.inl f
      exact htwo.2.1 r_next hrn_mem (Relation.EqvGen.trans _ _ _ hsf h.symm)
    rcases htwo.2.2 ctx.z_rim0 ctx.hz_rim0_mem (ctx.M_rim.t2 r_next) with h | h
    · have hsf : ctx.M_rim.SameFaceSide ctx.Γ_rect ctx.z_rim0 ctx.r_rim := by
        rw [ctx.hz_rim0_def]
        exact (Map.sameFace_iff_eqvGen.mp (ctx.M_rim.toMap.sameFace_faceStep_iterate ctx.r_rim _).symm).mono fun _ _ f => Or.inl f
      exact (hnot_r (Relation.EqvGen.trans _ _ _ h hsf)).elim
    · rwa [← ctx.hside_def] at h
  have hsf_ic : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.cellFaceR ic) z0 :=
    (Map.sameFace_iff_eqvGen.mp hz0_sf).mono fun _ _ f => Or.inl f
  exact Relation.EqvGen.trans _ _ _ hsf_ic (Relation.EqvGen.trans _ _ _ hz0_rn ht2_rn_side)

private def cutDrawnStripToRect_assemble {S : Society} {Z : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip S Z m (by omega)} (ctx : CutStripCtx S Z m hm st)
    (hinterior_rails_kept : ∀ k : Fin m, 2 ≤ k.1 → k.1 ≤ m - 3 →
      ∀ i : Fin ctx.R_sub.cells.length,
        (∃ e ∈ (pullPath ctx.vInv ctx.eInv (st.rails k)).edges, e ∈ ctx.R_sub.cells[i].edges) →
        onChosenSide ctx.M_rim.toMap ctx.Γ_rect ctx.side (ctx.cellFaceR i))
    (houter_rail_miss_V : ∀ k : Fin m, (k.1 = 0 ∨ k.1 = m - 1) → ∀ v ∈ (st.rails k).verts, v ∉ ctx.V_rect) :
    RetainedRectData S Z m hm st :=
  let k1 : Fin m := ⟨1, by omega⟩
  let kR : Fin m := ⟨m - 2, by omega⟩
  { x1 := (st.rails k1).first, xR := (st.rails kR).first
    yR := (st.rails kR).last, y1 := (st.rails k1).last
    inX := ctx.inX, inR := ctx.inR, inY := ctx.inY, inL := ctx.inL
    hx1 := rfl, hxR := rfl, hyR := rfl, hy1 := rfl
    hnd_bdry := ctx.hbdry_def ▸ ctx.hbdry_nd
    hX_sub := ctx.hinX_sub, hY_sub := ctx.hinY_sub
    hR_sub := ctx.hinR_sub_inner, hL_sub := ctx.hinL_sub_inner
    hX_slice := ctx.hX_slice, hY_slice := ctx.hY_slice
    M_rect := { toMap := ctx.M_sp.toMap, lab := fun z => (ctx.M_sp.lab z).map ctx.embS.vEmb }
    f_rect := ctx.f_sp, rectCells := ctx.rectCells
    V_rect := ctx.V_rect, E_rect := ctx.E_rect
    hvalid := ctx.hMrect_val, hchi := ctx.hMrect_chi, hori := ctx.hMrect_ori
    hf_simple := ctx.hfsp_simple
    hf_labs := ctx.hbdry_def ▸ ctx.hMrect_labs
    hnodes_sub := fun _ h => by rw [ctx.hV_rect_def]; exact Or.inl h
    hV_sub_st := ctx.hV_sub_st, hE_sub_st := ctx.hE_sub_st
    hV_miss_r0 := fun v hv hv0 => houter_rail_miss_V ⟨0, by omega⟩ (Or.inl rfl) v hv0 hv
    hV_miss_rm := fun v hv hvm => houter_rail_miss_V ⟨m - 1, by omega⟩ (Or.inr rfl) v hvm hv
    hV_sites := fun v hv hvS => by
      by_contra hnot
      have hv_st : v ∈ st.V_st := ctx.hV_sub_st hv
      have hv_XY : v ∈ st.X' ∨ v ∈ st.Y' := st.hsites_only v hv_st hvS
      have hv_not_bdry : v ∉ ctx.bdry := by
        intro hb
        rw [ctx.hbdry_def] at hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
        · exact hnot (by simp [k1])
        · exact hnot (by simp [h])
        · exact hnot (by simp [kR])
        · exact ctx.hrails_proper kR v (ctx.hinR_sub_inner v h) hvS
        · exact hnot (by simp [kR])
        · exact hnot (by simp [h])
        · exact hnot (by simp [k1])
        · exact ctx.hrails_proper k1 v (ctx.hinL_sub_inner v h) hvS
      let u := ctx.vInv v
      have hu_notb : u ∉ ctx.bdry_sub := fun hb => by
        rw [ctx.hbdry_sub_def] at hb
        obtain ⟨w, hwb, hweq⟩ := List.mem_map.mp hb
        have hwu : w = v := by rw [← (ctx.hvR w (ctx.hbdry_sub_V w hwb)).1, hweq, (ctx.hvR v hv_st).1]
        exact hv_not_bdry (hwu ▸ hwb)
      have hu_site : u ∈ ctx.S_sub.sites := by
        have hm : v ∈ ctx.S_sub.sites.map ctx.embS.vEmb := by rw [ctx.embS.hsites]; exact List.mem_append.mpr hv_XY
        obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hm
        have heq : w = u := ctx.embS.hv_inj (ctx.hS_sub.2.2 w hw) (ctx.hvR v hv_st).2 (hweq.trans (ctx.hvR v hv_st).1.symm)
        exact heq ▸ hw
      obtain ⟨pos, hpos, hget_pos⟩ := List.mem_iff_getElem.mp hu_site
      have hlab_rim : ctx.M_rim.lab (ctx.M_rim.faceStep^[pos] ctx.r_rim) = some u := by
        rw [ctx.hr_lab pos hpos, hget_pos]
      have hrim_sf : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.M_rim.faceStep^[pos] ctx.r_rim) ctx.r_rim :=
        (Map.sameFace_iff_eqvGen.mp (ctx.M_rim.toMap.sameFace_faceStep_iterate ctx.r_rim pos).symm).mono fun _ _ f => Or.inl f
      rw [ctx.hV_rect_def] at hv
      rcases hv with hnode | ⟨c, hc, hvc⟩
      · obtain ⟨u', hu'_sp, hu'_eq⟩ := (ctx.hMrect_node_iff v).mp hnode
        have heq : u' = u := ctx.embS.hv_inj (ctx.hMsp_node_lt u' hu'_sp) (ctx.hvR v hv_st).2 (hu'_eq.trans (ctx.hvR v hv_st).1.symm)
        subst heq
        obtain ⟨z_sp, hz_sp_mem, hz_sp_lab⟩ := (ctx.hMsp_node_iff u).mp hu'_sp
        have hz_sp_side : onChosenSide ctx.M_rim.toMap ctx.Γ_rect ctx.side z_sp := by
          rcases hz_sp_mem with hs | hon
          · exact hs
          · exfalso; obtain ⟨c0, hc0, hse0⟩ := hon; obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc0
            apply hu_notb
            rcases (ctx.M_rim.toMap.sameEdge_iff ctx.hMr_val.1).mp hse0 with h | h | h | h
            · have heq := (ctx.hΓ_labs ⟨q, hq⟩).1.symm.trans (h ▸ hz_sp_lab); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
            · have heq := (ctx.hΓ_labs ⟨q, hq⟩).2.symm.trans (h ▸ hz_sp_lab); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
            · have heq := (ctx.hΓ_labs ⟨q, hq⟩).1.symm.trans ((ctx.hMr_val.2.1 _).2.symm.trans (h ▸ hz_sp_lab)); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
            · have h1 : ctx.M_rim.lab (ctx.M_rim.t0 (ctx.M_rim.t2 (ctx.Γ_rect[q]'hq))) = some u := h ▸ hz_sp_lab
              rw [ctx.hMr_val.1.t0_t2, (ctx.hMr_val.2.1 _).2] at h1
              have heq := (ctx.hΓ_labs ⟨q, hq⟩).2.symm.trans h1; rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
        exact ctx.hrim_not_side (Relation.EqvGen.trans _ _ _ hrim_sf.symm (Relation.EqvGen.trans _ _ _ (ctx.hnode_sameSide_off_bdry u _ z_sp hlab_rim hz_sp_lab hu_notb) hz_sp_side))
      · rw [ctx.hrectCells_def] at hc
        obtain ⟨ic, hic, rfl⟩ := List.mem_map.mp hc
        have hki : onChosenSide ctx.M_rim.toMap ctx.Γ_rect ctx.side (ctx.cellFaceR ic) := (ctx.hkept_mem ic).mp hic
        rw [ctx.hmkRectCell_eq ic hki] at hvc
        obtain ⟨u', hu'_in, hu'_eq⟩ := List.mem_map.mp hvc
        have heq : u' = u := ctx.embS.hv_inj ((ctx.hR_sub.cell_props (List.getElem_mem ic.2)).2.2.1 u' hu'_in)
          (ctx.hvR v hv_st).2 (hu'_eq.trans (ctx.hvR v hv_st).1.symm)
        subst heq
        have hu_port : u ∈ ctx.R_sub.cells[ic].ports :=
          ctx.hR_sub.node_in_cell_is_port (List.getElem_mem ic.2) hu'_in ((ctx.hM1_node u).mp (ctx.hsite_node u hu_site))
        obtain ⟨r0, hr0_sf, pos0, _, _, hlab0⟩ := ctx.hcell_app_rim ic
        obtain ⟨q0, hq0, hq0_eq⟩ := List.mem_iff_getElem.mp hu_port
        have hsf_ic : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.M_rim.faceStep^[pos0 ⟨q0, hq0⟩] r0) ctx.side :=
          Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp (hr0_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r0 _)).symm).mono fun _ _ f => Or.inl f) hki
        exact ctx.hrim_not_side (Relation.EqvGen.trans _ _ _ hrim_sf.symm (Relation.EqvGen.trans _ _ _ (ctx.hnode_sameSide_off_bdry u _ _ hlab_rim (hq0_eq ▸ hlab0 ⟨q0, hq0⟩) hu_notb) hsf_ic))
    hcells_ord := fun c hc => by
      rw [ctx.hrectCells_def] at hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hki := (ctx.hkept_mem i).mp hi
      rw [ctx.hmkRectCell_eq i hki, List.length_map]
      exact ctx.hR_sub_ord _ (List.getElem_mem i.2)
    hcells_props := fun c hc => by
      rw [ctx.hrectCells_def] at hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hki := (ctx.hkept_mem i).mp hi
      rw [ctx.hmkRectCell_eq i hki]
      obtain ⟨hnd, hpv, hvlt, _, _⟩ := ctx.hR_sub.cell_props (List.getElem_mem i.2)
      refine ⟨hnd.map_on fun a ha b hb hab => ctx.embS.hv_inj (hvlt a (hpv a ha)) (hvlt b (hpv b hb)) hab,
        fun v hv => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact List.mem_map_of_mem (hpv u hu),
        fun v hv => by rw [ctx.hV_rect_def]; exact Or.inr ⟨ctx.mkRectCell i, ctx.hrectCells_def ▸ List.mem_map_of_mem hi, by rw [ctx.hmkRectCell_eq i hki]; exact hv⟩,
        (ctx.splitIn (ctx.cellFaceR i) (Or.inl hki)).2, ?_, ?_⟩
      · have happ_sp := ctx.hMsp_app (ctx.cellFaceR i) hki _ (ctx.hcell_app_rim i)
        obtain ⟨r0, hsf0, pos0, hsm0, hlt0, hlab0⟩ := happ_sp
        refine ⟨r0, hsf0, fun q => pos0 ⟨q.1, by simpa using q.2⟩,
          fun a b hab => hsm0 hab, fun q => hlt0 ⟨q.1, by simpa using q.2⟩, fun q => ?_⟩
        have hq' : q.1 < ctx.R_sub.cells[i].ports.length := by simpa using q.2
        simpa only [Fin.getElem_fin, List.getElem_map, Option.map_some] using
          congrArg (Option.map ctx.embS.vEmb) (hlab0 ⟨q.1, hq'⟩)
      · exact ctx.hMsp_ne_bdry (ctx.cellFaceR i) hki
    hcells_disj := fun a b hab ha hb => by
      have ha' : a.1 < ctx.keptIdxs.length := calc
        a.1 < ctx.rectCells.length := a.2
        _ = ctx.keptIdxs.length := by rw [ctx.hrectCells_def, List.length_map]
      have hb' : b.1 < ctx.keptIdxs.length := calc
        b.1 < ctx.rectCells.length := b.2
        _ = ctx.keptIdxs.length := by rw [ctx.hrectCells_def, List.length_map]
      let ia := ctx.keptIdxs[a.1]'ha'
      let ib := ctx.keptIdxs[b.1]'hb'
      have hne_i : ia ≠ ib := fun h => hab (Fin.ext ((List.Nodup.getElem_inj_iff ctx.hkept_nd).mp h))
      have hka := (ctx.hkept_mem ia).mp (List.getElem_mem ha')
      have hkb := (ctx.hkept_mem ib).mp (List.getElem_mem hb')
      have hfa : (⟨ctx.rectCells[a].face, ha⟩ : Fin ctx.M_sp.F) = ctx.splitIn (ctx.cellFaceR ia) (Or.inl hka) := by
        apply Fin.ext
        have hget : ctx.rectCells[a] = ctx.mkRectCell ia := by
          simp only [Fin.getElem_fin, ctx.hrectCells_def, List.getElem_map]; rfl
        exact congrArg Cell.face (hget.trans (ctx.hmkRectCell_eq ia hka))
      have hfb : (⟨ctx.rectCells[b].face, hb⟩ : Fin ctx.M_sp.F) = ctx.splitIn (ctx.cellFaceR ib) (Or.inl hkb) := by
        apply Fin.ext
        have hget : ctx.rectCells[b] = ctx.mkRectCell ib := by
          simp only [Fin.getElem_fin, ctx.hrectCells_def, List.getElem_map]; rfl
        exact congrArg Cell.face (hget.trans (ctx.hmkRectCell_eq ib hkb))
      change ¬ ctx.M_sp.SameFace ⟨ctx.rectCells[a].face, ha⟩ ⟨ctx.rectCells[b].face, hb⟩
      rw [hfa, hfb, ctx.hMsp_sf (ctx.cellFaceR ia) (ctx.cellFaceR ib) hka hkb,
        ctx.hcellFaceR_def ia, ctx.hcellFaceR_def ib, (ctx.hMr_unt _ (ctx.hcell_ne_out ia)).2]
      have hlen := ctx.hR_rim_len
      have hc0 := ctx.hR_rim_c0
      have hne_rim : (⟨ia.1 + 1, by omega⟩ : Fin ctx.R_rim.cells.length) ≠ ⟨ib.1 + 1, by omega⟩ :=
        fun h => hne_i (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      have hne_c1 : ia.1 + 1 ≠ ctx.R_rim.center := by omega
      have hne_c2 : ib.1 + 1 ≠ ctx.R_rim.center := by omega
      dsimp only [TracedMap.shrunkFace]
      simp only [hne_c1, hne_c2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      exact (ctx.T_st.cells_face_disjoint _ _ hne_c1 hne_c2 hne_rim).1
    hcells_edges := fun c hc e he => by
      rw [ctx.hrectCells_def] at hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hki := (ctx.hkept_mem i).mp hi
      rw [ctx.hmkRectCell_eq i hki] at he ⊢
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      obtain ⟨hjlt, hu1, hu2⟩ := ctx.hR_sub.edge_ends_in_cell (List.getElem_mem i.2) hj
      refine ⟨ctx.embS.he_lt j hjlt, by rw [ctx.hE_rect_def]; exact ⟨ctx.mkRectCell i, ctx.hrectCells_def ▸ List.mem_map_of_mem hi, by
          rw [ctx.hmkRectCell_eq i hki]; exact List.mem_map_of_mem hj⟩, ?_, ?_⟩
      · rw [ctx.embS.he_ends j hjlt]; exact List.mem_map_of_mem hu1
      · rw [ctx.embS.he_ends j hjlt]; exact List.mem_map_of_mem hu2
    hcells_cov := fun e he => by
      rw [ctx.hE_rect_def] at he
      obtain ⟨c, hc, hec⟩ := he
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨⟨a, ha⟩, hec, fun b hbe => ?_⟩
      have ha' : a < ctx.keptIdxs.length := by rw [ctx.hrectCells_def, List.length_map] at ha; exact ha
      have hb' : b.1 < ctx.keptIdxs.length := calc
        b.1 < ctx.rectCells.length := b.2
        _ = ctx.keptIdxs.length := by rw [ctx.hrectCells_def, List.length_map]
      let ia := ctx.keptIdxs[a]'ha'
      let ib := ctx.keptIdxs[b.1]'hb'
      have hka := (ctx.hkept_mem ia).mp (List.getElem_mem ha')
      have hkb := (ctx.hkept_mem ib).mp (List.getElem_mem hb')
      have hget_a : ctx.rectCells[a]'ha = ctx.mkRectCell ia := by
        simp only [ctx.hrectCells_def, List.getElem_map]; rfl
      have hget_b : ctx.rectCells[b] = ctx.mkRectCell ib := by
        simp only [Fin.getElem_fin, ctx.hrectCells_def, List.getElem_map]; rfl
      rw [hget_a, ctx.hmkRectCell_eq ia hka] at hec
      rw [hget_b, ctx.hmkRectCell_eq ib hkb] at hbe
      obtain ⟨ja, hja, rfl⟩ := List.mem_map.mp hec
      obtain ⟨jb, hjb, hjeq⟩ := List.mem_map.mp hbe
      have hja_lt := (ctx.hR_sub.edge_ends_in_cell (List.getElem_mem ia.2) hja).1
      have hjb_lt := (ctx.hR_sub.edge_ends_in_cell (List.getElem_mem ib.2) hjb).1
      have hj_eq : jb = ja := ctx.embS.he_inj hjb_lt hja_lt hjeq
      rw [hj_eq] at hjb
      obtain ⟨_, _, huniq⟩ := ctx.hR_sub.2.2.2.2.2.2.2.2.1 ja hja_lt
      have hi_eq : ib = ia := (huniq ib hjb).trans (huniq ia hja).symm
      exact Fin.ext ((List.Nodup.getElem_inj_iff ctx.hkept_nd).mp hi_eq)
    hcells_verts := fun _ h => by rw [ctx.hV_rect_def] at h; exact h
    hcells_node_port := fun c hc v hv hnode => by
      rw [ctx.hrectCells_def] at hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hki := (ctx.hkept_mem i).mp hi
      rw [ctx.hmkRectCell_eq i hki] at hv ⊢
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      obtain ⟨u', hu'_sp, hu'_eq⟩ := (ctx.hMrect_node_iff _).mp hnode
      have hu_lt := (ctx.hR_sub.cell_props (List.getElem_mem i.2)).2.2.1 u hu
      have heq : u' = u := ctx.embS.hv_inj (ctx.hMsp_node_lt u' hu'_sp) hu_lt hu'_eq
      rw [heq] at hu'_sp
      have hu_rim : ctx.R_sub.map.IsNode u := by
        obtain ⟨z, _, hz⟩ := (ctx.hMsp_node_iff u).mp hu'_sp
        exact (ctx.hM1_node u).mp ((ctx.T_st.isNode_iff u).mp ((ctx.hMr_node u).mp ⟨z, hz⟩))
      exact List.mem_map.mpr ⟨u, ctx.hR_sub.node_in_cell_is_port (List.getElem_mem i.2) hu hu_rim, rfl⟩
    hcells_shared := fun a b hab v hva hvb => by
      have ha' : a.1 < ctx.keptIdxs.length := calc
        a.1 < ctx.rectCells.length := a.2
        _ = ctx.keptIdxs.length := by rw [ctx.hrectCells_def, List.length_map]
      have hb' : b.1 < ctx.keptIdxs.length := calc
        b.1 < ctx.rectCells.length := b.2
        _ = ctx.keptIdxs.length := by rw [ctx.hrectCells_def, List.length_map]
      let ia := ctx.keptIdxs[a.1]'ha'
      let ib := ctx.keptIdxs[b.1]'hb'
      have hne_i : ia ≠ ib := fun h => hab (Fin.ext ((List.Nodup.getElem_inj_iff ctx.hkept_nd).mp h))
      have hka := (ctx.hkept_mem ia).mp (List.getElem_mem ha')
      have hkb := (ctx.hkept_mem ib).mp (List.getElem_mem hb')
      have hget_a : ctx.rectCells[a] = ctx.mkRectCell ia := by
        simp only [Fin.getElem_fin, ctx.hrectCells_def, List.getElem_map]; rfl
      have hget_b : ctx.rectCells[b] = ctx.mkRectCell ib := by
        simp only [Fin.getElem_fin, ctx.hrectCells_def, List.getElem_map]; rfl
      rw [hget_a, ctx.hmkRectCell_eq ia hka] at hva
      rw [hget_b, ctx.hmkRectCell_eq ib hkb] at hvb
      obtain ⟨ua, hua, rfl⟩ := List.mem_map.mp hva
      obtain ⟨ub, hub, hveq⟩ := List.mem_map.mp hvb
      have heq : ub = ua := ctx.embS.hv_inj ((ctx.hR_sub.cell_props (List.getElem_mem ib.2)).2.2.1 ub hub)
        ((ctx.hR_sub.cell_props (List.getElem_mem ia.2)).2.2.1 ua hua) hveq
      rw [heq] at hub
      have hua_node : ctx.R_sub.map.IsNode ua := ctx.hR_sub.shared_vert_is_node hne_i hua hub
      have hua_port : ua ∈ ctx.R_sub.cells[ia].ports := ctx.hR_sub.node_in_cell_is_port (List.getElem_mem ia.2) hua hua_node
      obtain ⟨r0, hr0_sf, pos0, _, _, hlab0⟩ := ctx.hcell_app_rim ia
      obtain ⟨q0, hq0, hq0_eq⟩ := List.mem_iff_getElem.mp hua_port
      let z0 := ctx.M_rim.faceStep^[pos0 ⟨q0, hq0⟩] r0
      have hz0_side : onChosenSide ctx.M_rim.toMap ctx.Γ_rect ctx.side z0 :=
        Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp (hr0_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r0 _)).symm).mono fun _ _ f => Or.inl f) hka
      exact (ctx.hMrect_node_iff _).mpr ⟨ua, (ctx.hMsp_node_iff ua).mpr
        ⟨z0, Or.inl hz0_side, hq0_eq ▸ hlab0 ⟨q0, hq0⟩⟩, rfl⟩
    hisolated := fun j u v hJ huZ hvZ huV huNotB => by
      have hu_st : u ∈ st.V_st := ctx.hV_sub_st huV
      have hu_not0 : u ∉ (st.rails ⟨0, by omega⟩).verts := fun h => houter_rail_miss_V ⟨0, by omega⟩ (Or.inl rfl) u h huV
      have hu_notm : u ∉ (st.rails ⟨m - 1, by omega⟩).verts := fun h => houter_rail_miss_V ⟨m - 1, by omega⟩ (Or.inr rfl) u h huV
      obtain ⟨hv_st, hj_st⟩ := st.hisolated j u v hJ huZ hvZ hu_st hu_not0 hu_notm
      let j_sub := ctx.eInv j.1
      have hj_sub_lt : j_sub < ctx.S_sub.graph.m := (ctx.heR j.1 hj_st).2
      obtain ⟨ic, hic_mem, _⟩ := ctx.hR_sub.2.2.2.2.2.2.2.2.1 j_sub hj_sub_lt
      have hedge_eq := ctx.embS.he_ends j_sub hj_sub_lt
      have hfin_j : (⟨ctx.embS.eEmb j_sub, ctx.embS.he_lt j_sub hj_sub_lt⟩ : Fin S.graph.m) = j := Fin.ext (ctx.heR j.1 hj_st).1
      rw [hfin_j] at hedge_eq
      let u_sub := ctx.vInv u
      let v_sub := ctx.vInv v
      have hu_sub_in : u_sub ∈ ctx.R_sub.cells[ic].verts ∧ v_sub ∈ ctx.R_sub.cells[ic].verts := by
        obtain ⟨_, hv1, hv2⟩ := ctx.hR_sub.edge_ends_in_cell (List.getElem_mem ic.2) hic_mem
        have hlt1 := (ctx.hR_sub.cell_props (List.getElem_mem ic.2)).2.2.1 _ hv1
        have hlt2 := (ctx.hR_sub.cell_props (List.getElem_mem ic.2)).2.2.1 _ hv2
        have hu1 := ctx.hvR u hu_st; have hv1' := ctx.hvR v hv_st
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have he1 : (ctx.S_sub.graph.edge ⟨j_sub, hj_sub_lt⟩).1 = u_sub :=
            ctx.embS.hv_inj hlt1 hu1.2 ((congrArg Prod.fst hedge_eq).symm.trans (h1.trans hu1.1.symm))
          have he2 : (ctx.S_sub.graph.edge ⟨j_sub, hj_sub_lt⟩).2 = v_sub :=
            ctx.embS.hv_inj hlt2 hv1'.2 ((congrArg Prod.snd hedge_eq).symm.trans (h2.trans hv1'.1.symm))
          exact ⟨he1 ▸ hv1, he2 ▸ hv2⟩
        · have he1 : (ctx.S_sub.graph.edge ⟨j_sub, hj_sub_lt⟩).1 = v_sub :=
            ctx.embS.hv_inj hlt1 hv1'.2 ((congrArg Prod.fst hedge_eq).symm.trans (h1.trans hv1'.1.symm))
          have he2 : (ctx.S_sub.graph.edge ⟨j_sub, hj_sub_lt⟩).2 = u_sub :=
            ctx.embS.hv_inj hlt2 hu1.2 ((congrArg Prod.snd hedge_eq).symm.trans (h2.trans hu1.1.symm))
          exact ⟨he2 ▸ hv2, he1 ▸ hv1⟩
      have hkeep_ic : onChosenSide ctx.M_rim.toMap ctx.Γ_rect ctx.side (ctx.cellFaceR ic) := by
        by_cases hu_inXY : u ∈ ctx.inX ∨ u ∈ ctx.inY
        · exact cutDrawnStripToRect_keep_rim_interior ctx u hu_inXY ic hu_sub_in.1
        · have hu_not_bdry : u ∉ ctx.bdry := by
            rw [ctx.hbdry_def]
            intro hmem
            simp only [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with ((((((h | h) | h) | h) | h) | h) | h) | h
            · exact huNotB (by simp [h, k1])
            · exact hu_inXY (Or.inl h)
            · exact huNotB (by simp [h, kR])
            · exact huNotB (by simp [h])
            · exact huNotB (by simp [h, kR])
            · exact hu_inXY (Or.inr h)
            · exact huNotB (by simp [h, k1])
            · exact huNotB (by simp [h])
          have hu_sub_notb : u_sub ∉ ctx.bdry_sub := fun hb => by
            rw [ctx.hbdry_sub_def] at hb
            obtain ⟨w, hwb, hweq⟩ := List.mem_map.mp hb
            have hwu : w = u := by rw [← (ctx.hvR w (ctx.hbdry_sub_V w hwb)).1, hweq, (ctx.hvR u hu_st).1]
            exact hu_not_bdry (hwu ▸ hwb)
          rw [ctx.hV_rect_def] at huV
          rcases huV with hnode | ⟨c, hc, hvc⟩
          · obtain ⟨u', hu'_sp, hu'_eq⟩ := (ctx.hMrect_node_iff u).mp hnode
            have heq : u' = u_sub := ctx.embS.hv_inj (ctx.hMsp_node_lt u' hu'_sp) (ctx.hvR u hu_st).2 (hu'_eq.trans (ctx.hvR u hu_st).1.symm)
            subst heq
            obtain ⟨z_sp, hz_sp_mem, hz_sp_lab⟩ := (ctx.hMsp_node_iff u_sub).mp hu'_sp
            have hz_sp_side : onChosenSide ctx.M_rim.toMap ctx.Γ_rect ctx.side z_sp := by
              rcases hz_sp_mem with hs | hon
              · exact hs
              · exfalso; obtain ⟨c0, hc0, hse0⟩ := hon; obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc0
                apply hu_sub_notb
                rcases (ctx.M_rim.toMap.sameEdge_iff ctx.hMr_val.1).mp hse0 with h | h | h | h
                · have heq := (ctx.hΓ_labs ⟨q, hq⟩).1.symm.trans (h ▸ hz_sp_lab); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
                · have heq := (ctx.hΓ_labs ⟨q, hq⟩).2.symm.trans (h ▸ hz_sp_lab); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
                · have heq := (ctx.hΓ_labs ⟨q, hq⟩).1.symm.trans ((ctx.hMr_val.2.1 _).2.symm.trans (h ▸ hz_sp_lab)); rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
                · have h1 : ctx.M_rim.lab (ctx.M_rim.t0 (ctx.M_rim.t2 (ctx.Γ_rect[q]'hq))) = some u_sub := h ▸ hz_sp_lab
                  rw [ctx.hMr_val.1.t0_t2, (ctx.hMr_val.2.1 _).2] at h1
                  have heq := (ctx.hΓ_labs ⟨q, hq⟩).2.symm.trans h1; rw [Option.some.injEq] at heq; exact heq ▸ List.getElem_mem _
            have hu_port : u_sub ∈ ctx.R_sub.cells[ic].ports :=
              ctx.hR_sub.node_in_cell_is_port (List.getElem_mem ic.2) hu_sub_in.1
                ((ctx.hM1_node u_sub).mp ((ctx.T_st.isNode_iff u_sub).mp ((ctx.hMr_node u_sub).mp ⟨z_sp, hz_sp_lab⟩)))
            obtain ⟨r0, hr0_sf, pos0, _, _, hlab0⟩ := ctx.hcell_app_rim ic
            obtain ⟨q0, hq0, hq0_eq⟩ := List.mem_iff_getElem.mp hu_port
            have hsf : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.cellFaceR ic) (ctx.M_rim.faceStep^[pos0 ⟨q0, hq0⟩] r0) :=
              (Map.sameFace_iff_eqvGen.mp (hr0_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r0 (pos0 ⟨q0, hq0⟩)))).mono fun _ _ f => Or.inl f
            exact Relation.EqvGen.trans _ _ _ hsf (Relation.EqvGen.trans _ _ _ (ctx.hnode_sameSide_off_bdry u_sub _ z_sp (hq0_eq ▸ hlab0 ⟨q0, hq0⟩) hz_sp_lab hu_sub_notb) hz_sp_side)
          · rw [ctx.hrectCells_def] at hc
            obtain ⟨ia, hia, rfl⟩ := List.mem_map.mp hc
            have hka := (ctx.hkept_mem ia).mp hia
            rw [ctx.hmkRectCell_eq ia hka] at hvc
            obtain ⟨ua, hua, hua_eq⟩ := List.mem_map.mp hvc
            have heq : ua = u_sub := ctx.embS.hv_inj ((ctx.hR_sub.cell_props (List.getElem_mem ia.2)).2.2.1 ua hua)
              (ctx.hvR u hu_st).2 (hua_eq.trans (ctx.hvR u hu_st).1.symm)
            subst heq
            by_cases hsame : ia = ic
            · exact hsame ▸ hka
            · have hu_node : ctx.R_sub.map.IsNode u_sub := ctx.hR_sub.shared_vert_is_node hsame hua hu_sub_in.1
              have hp1 := ctx.hR_sub.node_in_cell_is_port (List.getElem_mem ia.2) hua hu_node
              have hp2 := ctx.hR_sub.node_in_cell_is_port (List.getElem_mem ic.2) hu_sub_in.1 hu_node
              obtain ⟨r1, hr1_sf, pos1, _, _, hlab1⟩ := ctx.hcell_app_rim ia
              obtain ⟨r2, hr2_sf, pos2, _, _, hlab2⟩ := ctx.hcell_app_rim ic
              obtain ⟨q1, hq1, hq1_eq⟩ := List.mem_iff_getElem.mp hp1
              obtain ⟨q2, hq2, hq2_eq⟩ := List.mem_iff_getElem.mp hp2
              have h1 : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.M_rim.faceStep^[pos1 ⟨q1, hq1⟩] r1) ctx.side :=
                Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp (hr1_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r1 _)).symm).mono fun _ _ f => Or.inl f) hka
              have h2 : ctx.M_rim.SameFaceSide ctx.Γ_rect (ctx.cellFaceR ic) (ctx.M_rim.faceStep^[pos2 ⟨q2, hq2⟩] r2) :=
                (Map.sameFace_iff_eqvGen.mp (hr2_sf.trans (ctx.M_rim.toMap.sameFace_faceStep_iterate r2 _))).mono fun _ _ f => Or.inl f
              exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ (ctx.hnode_sameSide_off_bdry u_sub _ _ (hq2_eq ▸ hlab2 ⟨q2, hq2⟩) (hq1_eq ▸ hlab1 ⟨q1, hq1⟩) hu_sub_notb) h1)
      have hic_mem_rect : ctx.mkRectCell ic ∈ ctx.rectCells := ctx.hrectCells_def ▸ List.mem_map_of_mem ((ctx.hkept_mem ic).mpr hkeep_ic)
      refine ⟨?_, ?_⟩
      · rw [ctx.hV_rect_def]; exact Or.inr ⟨ctx.mkRectCell ic, hic_mem_rect, by
          rw [ctx.hmkRectCell_eq ic hkeep_ic]; exact List.mem_map.mpr ⟨v_sub, hu_sub_in.2, (ctx.hvR v hv_st).1⟩⟩
      · rw [ctx.hE_rect_def]; exact ⟨ctx.mkRectCell ic, hic_mem_rect, by
          rw [ctx.hmkRectCell_eq ic hkeep_ic]; exact List.mem_map.mpr ⟨j_sub, hic_mem, (ctx.heR j.1 hj_st).1⟩⟩
    hrails_V := fun k hklo hkhi v hv => by
      let P_sub := pullPath ctx.vInv ctx.eInv (st.rails k)
      have hu_mem : ctx.vInv v ∈ P_sub.verts := List.mem_map_of_mem hv
      obtain ⟨t, ht, hget_t⟩ := List.mem_iff_getElem.mp hu_mem
      have hEL : P_sub.edges.length + 1 = P_sub.verts.length := (ctx.hpull_path k).2.2.1
      let te := if t < P_sub.edges.length then t else t - 1
      have hte_lt : te < P_sub.edges.length := by have := ctx.hpull_len2 k; dsimp only [te, P_sub] at hEL ht ⊢; split_ifs <;> omega
      obtain ⟨hlt_te, _, hJ_te⟩ := (ctx.hpull_path k).2.2.2.2 ⟨te, hte_lt⟩
      obtain ⟨ic, hic_mem, _⟩ := ctx.hR_sub.2.2.2.2.2.2.2.2.1 _ hlt_te
      have hkeep_ic := hinterior_rails_kept k hklo hkhi ic ⟨_, List.getElem_mem hte_lt, hic_mem⟩
      have hu_in : ctx.vInv v ∈ ctx.R_sub.cells[ic].verts := by
        obtain ⟨_, hv1, hv2⟩ := ctx.hR_sub.edge_ends_in_cell (List.getElem_mem ic.2) hic_mem
        rw [List.getD_eq_getElem _ _ (by omega : te < P_sub.verts.length),
            List.getD_eq_getElem _ _ (by omega : te + 1 < P_sub.verts.length)] at hJ_te
        simp only [Fin.getElem_fin] at hJ_te
        have hte_eq : P_sub.verts[te]'(by omega) = ctx.vInv v ∨ P_sub.verts[te + 1]'(by omega) = ctx.vInv v := by
          dsimp only [te]; split_ifs
          · left; exact hget_t
          · right; rw [← hget_t]; congr 1; omega
        rcases hte_eq with heq | heq <;> rw [heq] at hJ_te
        · rcases hJ_te with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hv1; exact h2 ▸ hv2
        · rcases hJ_te with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hv2; exact h1 ▸ hv1
      rw [ctx.hV_rect_def]
      refine Or.inr ⟨ctx.mkRectCell ic, ctx.hrectCells_def ▸ List.mem_map_of_mem ((ctx.hkept_mem ic).mpr hkeep_ic), ?_⟩
      rw [ctx.hmkRectCell_eq ic hkeep_ic]
      exact List.mem_map.mpr ⟨ctx.vInv v, hu_in, (ctx.hvR v (st.hrails_V k v hv)).1⟩
    hrails_E := fun k hklo hkhi e he => by
      have he_st : e ∈ st.E_st := st.hrails_E k e he
      have hj_mem : ctx.eInv e ∈ (pullPath ctx.vInv ctx.eInv (st.rails k)).edges := List.mem_map_of_mem he
      obtain ⟨ic, hic_mem, _⟩ := ctx.hR_sub.2.2.2.2.2.2.2.2.1 (ctx.eInv e) (ctx.heR e he_st).2
      have hkeep_ic := hinterior_rails_kept k hklo hkhi ic ⟨ctx.eInv e, hj_mem, hic_mem⟩
      rw [ctx.hE_rect_def]
      refine ⟨ctx.mkRectCell ic, ctx.hrectCells_def ▸ List.mem_map_of_mem ((ctx.hkept_mem ic).mpr hkeep_ic), ?_⟩
      rw [ctx.hmkRectCell_eq ic hkeep_ic]
      exact List.mem_map.mpr ⟨ctx.eInv e, hic_mem, (ctx.heR e he_st).1⟩ }

/-- Parametric rectangle cutter (`cutDrawnStripToRect_of_choices`): given any explicit compaction
`(S_sub, embS, vInv, eInv, R_sub)` (such as `compactSocietyDet`), any traced boundary cycle `rim`
(such as the one of `stripTracedRim_exists`), any traced right/left paths `(trR, trL)` (such as
`tracePathDet_spec`), and any peeled map `(M_sp, f_sp)` satisfying `StripSplitSpec` (such as
P2's `concretePeelMap`), returns a `RetainedRectData S Z m hm st` whose
`M_rect`, `f_rect`, `inR`, and `inL` are built from those exact choices. -/
public theorem cutDrawnStripToRect_of_choices {S : Society} (hS : S.IsValid)
    {Z : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by omega))
    (hrails_path : ∀ k : Fin m, (st.rails k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hrails_proper : ∀ k : Fin m, ∀ v ∈ (st.rails k).inner, v ∉ S.sites)
    (hrails_disj : ∀ a b : Fin m, a ≠ b →
      Disjoint {v | v ∈ (st.rails a).verts} {v | v ∈ (st.rails b).verts})
    (S_sub : Society) (embS : SocietyEmbed S_sub S.graph st.V_st st.E_st (st.X' ++ st.Y'))
    (vInv eInv : ℕ → ℕ) (R_sub : Rendition)
    (hS_sub : S_sub.IsValid)
    (hvL : ∀ u < S_sub.graph.n, vInv (embS.vEmb u) = u)
    (hvR : ∀ v ∈ st.V_st, embS.vEmb (vInv v) = v ∧ vInv v < S_sub.graph.n)
    (heR : ∀ e ∈ st.E_st, embS.eEmb (eInv e) = e ∧ eInv e < S_sub.graph.m)
    (hR_sub : R_sub.IsRendition S_sub)
    (hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3)
    (rim : StripTracedRimData S_sub R_sub)
    (trR : TracedRailData rim.T_st (pullPath vInv eInv (st.rails ⟨m - 2, by omega⟩)))
    (trL : TracedRailData rim.T_st (pullPath vInv eInv (st.rails ⟨1, by omega⟩)).reverse)
    (M_sp : NodeMap) (f_sp : Fin M_sp.F)
    (hsp : rim.M_rim.IsCycle (stripRectCycle hm st rim trR.Φ trL.Φ) →
      (stripRectCycle hm st rim trR.Φ trL.Φ).map rim.M_rim.lab =
        (stripRectBdrySub hm st embS.vEmb vInv trR.nds trL.nds).map some →
      StripSplitSpec rim.M_rim (stripRectCycle hm st rim trR.Φ trL.Φ)
        (stripRectSeed hm st rim) (stripRectBdrySub hm st embS.vEmb vInv trR.nds trL.nds) M_sp f_sp) :
    ∃ rect : RetainedRectData S Z m hm st,
      rect.M_rect = { toMap := M_sp.toMap, lab := fun z => (M_sp.lab z).map embS.vEmb } ∧
      rect.inR = trR.nds.tail.dropLast.map embS.vEmb ∧
      rect.inL = trL.nds.tail.dropLast.map embS.vEmb := by
  obtain ⟨ctx, hemb_v, _, _, hinR_eq, hinL_eq, hctx_M⟩ :=
    cutDrawnStripToRect_buildCtx_of_choices hS hm st hrails_path hrails_proper hrails_disj
      S_sub embS vInv eInv R_sub hS_sub hvL hvR heR hR_sub hR_sub_ord rim trR trL
      (P := fun M => M = M_sp)
      (fun hΓ hlab => ⟨M_sp, f_sp, hsp hΓ hlab, rfl⟩)
  let rect := cutDrawnStripToRect_assemble ctx (cutDrawnStripToRect_interior ctx) (cutDrawnStripToRect_outer ctx)
  refine ⟨rect, ?_, hinR_eq, hinL_eq⟩
  show ({ toMap := ctx.M_sp.toMap, lab := fun z => (ctx.M_sp.lab z).map ctx.embS.vEmb } : NodeMap) =
    { toMap := M_sp.toMap, lab := fun z => (M_sp.lab z).map embS.vEmb }
  rw [hemb_v]
  cases hctx_M
  rfl

/-- **Cut a drawn isolated strip to a retained rectangle** (`cutDrawnStripToRect`, Lemma 10.7):
given `st : DrawnIsolatedStrip S Z m hm` (`4 ≤ m`) in a valid society `S` whose paths are pairwise
vertex-disjoint proper paths in `S.graph`, cuts along paths `1` and `m - 2` and returns
`RetainedRectData S Z m hm st`. -/
public theorem cutDrawnStripToRect {S : Society} (hS : S.IsValid)
    {Z : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by omega))
    (hrails_path : ∀ k : Fin m, (st.rails k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hrails_proper : ∀ k : Fin m, ∀ v ∈ (st.rails k).inner, v ∉ S.sites)
    (hrails_disj : ∀ a b : Fin m, a ≠ b →
      Disjoint {v | v ∈ (st.rails a).verts} {v | v ∈ (st.rails b).verts}) :
    Nonempty (RetainedRectData S Z m hm st) := by
  obtain ⟨ctx⟩ := cutDrawnStripToRect_buildCtx hS hm st hrails_path hrails_proper hrails_disj
  exact ⟨cutDrawnStripToRect_assemble ctx (cutDrawnStripToRect_interior ctx) (cutDrawnStripToRect_outer ctx)⟩

end CutStrip

end MinorDecomp
