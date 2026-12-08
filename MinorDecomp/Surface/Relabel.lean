module

public import MinorDecomp.Surface.Lemma101Hyps
import MinorDecomp.Wram.FastArithHook

/-!
# Bordered renditions: relabeling, and disk renditions

The proof of Lemma 10.1 (`lem:r5g-local`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), pastes into the
current cell a rendition of the society of that cell, which Lemmas 10.2 and 10.7 give in the
coordinates of the society. This file moves a bordered rendition to the coordinates of the host
graph along a `SocietyEmbed` (`Rendition.relabel_isBorderedRenditionOn`, which is
`Rendition.relabel_isRenditionOn` without the sphere), and notes that a disk rendition is a
bordered rendition (`Rendition.IsRenditionOn.isBordered`).
-/

namespace MinorDecomp

public section

/-- A disk rendition is a bordered rendition (on the sphere). -/
theorem Rendition.IsRenditionOn.isBordered {G : Graph} {V E : Set ℕ} {Ω : List ℕ} {R : Rendition}
    (h : R.IsRenditionOn G V E Ω) : R.IsBorderedRenditionOn G V E Ω :=
  ⟨h.1, h.2.2⟩

/-- Lifting a bordered rendition of a child society `S_c - Z_c` through
`emb : SocietyEmbed S_c G V E Ω` gives a bordered rendition of the image, with boundary `Ω`. -/
theorem Rendition.relabel_isBorderedRenditionOn {S_c : Society} {G : Graph} {V E : Set ℕ}
    {Ω : List ℕ} (emb : SocietyEmbed S_c G V E Ω) {Z_c : Finset ℕ}
    (hZ_lt : ∀ z ∈ Z_c, z < S_c.graph.n) {R : Rendition}
    (hR : R.IsBorderedRenditionAfterDelete S_c Z_c) :
    let Z_host : Finset ℕ := Z_c.image emb.vEmb
    let R' := R.relabel emb.vEmb emb.eEmb
    R'.IsBorderedRenditionOn G {v | v ∈ V ∧ v ∉ Z_host}
      {j | j ∈ E ∧ ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 ∉ Z_host ∧ (G.edge ⟨j, h⟩).2 ∉ Z_host} Ω := by
  classical
  intro Z_host R'
  have hZ_mem_iff : ∀ u < S_c.graph.n, emb.vEmb u ∈ Z_host ↔ u ∈ Z_c := fun u hu => by
    simp only [Z_host, Finset.mem_image]
    exact ⟨fun ⟨z, hz, heq⟩ => emb.hv_inj (hZ_lt z hz) hu heq ▸ hz, fun huZ => ⟨u, huZ, rfl⟩⟩
  have hR'_valid : R'.map.IsValid := by
    refine ⟨hR.1.1, fun z => ⟨?_, ?_⟩, fun a b v ha hb => ?_⟩
    · simp only [R', Rendition.relabel]; exact congrArg (Option.map emb.vEmb) (hR.1.2.1 z).1
    · simp only [R', Rendition.relabel]; exact congrArg (Option.map emb.vEmb) (hR.1.2.1 z).2
    · simp only [R', Rendition.relabel, Option.map_eq_some_iff] at ha hb
      obtain ⟨ua, hua, rfl⟩ := ha
      obtain ⟨ub, hub, heq⟩ := hb
      have hua_lt : ua < S_c.graph.n := (hR.2.1 ua ⟨a, hua⟩).1
      have hub_lt : ub < S_c.graph.n := (hR.2.1 ub ⟨b, hub⟩).1
      have hu_eq : ub = ua := emb.hv_inj hub_lt hua_lt heq
      exact hR.1.2.2 a b ua hua (hu_eq ▸ hub)
  have hnode_iff : ∀ v, R'.map.IsNode v ↔ ∃ u, R.map.IsNode u ∧ emb.vEmb u = v := fun v => by
    constructor
    · rintro ⟨z, hz⟩
      simp only [R', Rendition.relabel, Option.map_eq_some_iff] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨u, ⟨z, hu⟩, rfl⟩
    · rintro ⟨u, ⟨z, hu⟩, rfl⟩
      exact ⟨z, by simp [R', Rendition.relabel, hu]⟩
  have happ_map : ∀ {f : Fin R.map.F} {ω : List ℕ},
      R.map.AppearsAround f ω → R'.map.AppearsAround f (ω.map emb.vEmb) := by
    intro f ω ⟨r, hsf, pos, hsm, hlt, hlab⟩
    refine ⟨r, hsf, fun i => pos ⟨i.1, by simpa using i.2⟩,
      fun i j hij => hsm hij, fun i => hlt ⟨i.1, by simpa using i.2⟩, fun i => ?_⟩
    simp only [R', Rendition.relabel, Fin.getElem_fin, List.getElem_map,
      hlab ⟨i.1, by simpa using i.2⟩, Option.map_some]
  have hcell : ∀ (k : Fin R'.cells.length) (hk : k.1 < R.cells.length),
      R'.cells[k] =
        { ports := (R.cells[k.1]'hk).ports.map emb.vEmb
          verts := (R.cells[k.1]'hk).verts.map emb.vEmb
          edges := (R.cells[k.1]'hk).edges.map emb.eEmb
          face := (R.cells[k.1]'hk).face } := fun k hk => List.getElem_map _
  refine ⟨hR'_valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := (hnode_iff v).mp hv
    have hu_in := hR.2.1 u hu
    exact ⟨(emb.hv_img _).mpr ⟨u, hu_in.1, rfl⟩, fun h => hu_in.2 ((hZ_mem_iff u hu_in.1).mp h)⟩
  · obtain ⟨ho, happ⟩ := hR.2.2.1
    exact ⟨ho, emb.hsites ▸ happ_map happ⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have h := hR.2.2.2.1 c hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact h.1.map_on fun a ha b hb heq =>
        emb.hv_inj (h.2.2.1 a (h.2.1 a ha)).1 (h.2.2.1 b (h.2.1 b hb)).1 heq
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact List.mem_map_of_mem (h.2.1 u hu)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hu_in := h.2.2.1 u hu
      exact ⟨(emb.hv_img _).mpr ⟨u, hu_in.1, rfl⟩, fun hz => hu_in.2 ((hZ_mem_iff u hu_in.1).mp hz)⟩
    · obtain ⟨hf, happ⟩ := h.2.2.2
      exact ⟨hf, happ_map happ⟩
  · intro c' hc' hcf ho
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact hR.2.2.2.2.1 c hc hcf ho
  · intro i j hij hi hj
    have hi' : i.1 < R.cells.length := by simpa [R', Rendition.relabel] using i.2
    have hj' : j.1 < R.cells.length := by simpa [R', Rendition.relabel] using j.2
    have hne : (⟨i.1, hi'⟩ : Fin R.cells.length) ≠ ⟨j.1, hj'⟩ :=
      fun h => hij (Fin.ext (congrArg (Fin.val (n := R.cells.length)) h))
    have hfi : R'.cells[i].face = (R.cells[i.1]'hi').face := by rw [hcell i hi']
    have hfj : R'.cells[j].face = (R.cells[j.1]'hj').face := by rw [hcell j hj']
    have hi_f : (R.cells[i.1]'hi').face < R.map.F := hfi ▸ hi
    have hj_f : (R.cells[j.1]'hj').face < R.map.F := hfj ▸ hj
    have hsf := hR.2.2.2.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne hi_f hj_f
    intro hbad
    have h1 : (⟨R'.cells[i].face, hi⟩ : Fin R.map.F) = ⟨(R.cells[i.1]'hi').face, hi_f⟩ :=
      Fin.ext hfi
    have h2 : (⟨R'.cells[j].face, hj⟩ : Fin R.map.F) = ⟨(R.cells[j.1]'hj').face, hj_f⟩ :=
      Fin.ext hfj
    exact hsf (h1 ▸ h2 ▸ hbad)
  · intro c' hc' j' hj'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj'
    obtain ⟨hjm, ⟨_, h1, h2⟩, hu, hv⟩ := hR.2.2.2.2.2.2.1 c hc j hj
    refine ⟨emb.he_lt j hjm, ⟨(emb.he_img _).mpr ⟨j, hjm, rfl⟩, emb.he_lt j hjm, ?_, ?_⟩, ?_, ?_⟩
    · rw [emb.he_ends j hjm]
      exact fun hz => h1 ((hZ_mem_iff _ (hR.2.2.2.1 c hc |>.2.2.1 _ hu).1).mp hz)
    · rw [emb.he_ends j hjm]
      exact fun hz => h2 ((hZ_mem_iff _ (hR.2.2.2.1 c hc |>.2.2.1 _ hv).1).mp hz)
    · rw [emb.he_ends j hjm]; exact List.mem_map_of_mem hu
    · rw [emb.he_ends j hjm]; exact List.mem_map_of_mem hv
  · intro j' ⟨hjE, hjm, h1, h2⟩
    obtain ⟨j, hj_lt, rfl⟩ := (emb.he_img j').mp hjE
    have h1' : (S_c.graph.edge ⟨j, hj_lt⟩).1 ∉ Z_c := fun hz => by
      have he := emb.he_ends j hj_lt
      have h1e : emb.vEmb (S_c.graph.edge ⟨j, hj_lt⟩).1 ∉ Z_host := by
        simpa [he] using h1
      exact h1e (Finset.mem_image_of_mem emb.vEmb hz)
    have h2' : (S_c.graph.edge ⟨j, hj_lt⟩).2 ∉ Z_c := fun hz => by
      have he := emb.he_ends j hj_lt
      have h2e : emb.vEmb (S_c.graph.edge ⟨j, hj_lt⟩).2 ∉ Z_host := by
        simpa [he] using h2
      exact h2e (Finset.mem_image_of_mem emb.vEmb hz)
    obtain ⟨i, hi_mem, hi_uniq⟩ := hR.2.2.2.2.2.2.2.1 j ⟨hj_lt, h1', h2'⟩
    refine ⟨⟨i.1, by simp [R', Rendition.relabel]⟩, ?_, fun i' hi' => ?_⟩
    · simp only [R', Rendition.relabel, Fin.getElem_fin, List.getElem_map]
      exact List.mem_map_of_mem hi_mem
    · have hi'_lt : i'.1 < R.cells.length := by simpa [R', Rendition.relabel] using i'.2
      have hget_e : R'.cells[i'].edges = (R.cells[i'.1]'hi'_lt).edges.map emb.eEmb := by
        rw [hcell i' hi'_lt]
      rw [hget_e, List.mem_map] at hi'
      obtain ⟨j₂, hj₂_mem, hj₂_eq⟩ := hi'
      have hj₂_lt : j₂ < S_c.graph.m :=
        (hR.2.2.2.2.2.2.1 _ (List.getElem_mem hi'_lt) j₂ hj₂_mem).1
      have hj_eq : j₂ = j := emb.he_inj hj₂_lt hj_lt hj₂_eq
      have hEq := hi_uniq ⟨i'.1, hi'_lt⟩ (hj_eq ▸ hj₂_mem)
      exact Fin.ext (congrArg (Fin.val (n := R.cells.length)) hEq)
  · intro v ⟨hvV, hvZ⟩
    obtain ⟨u, hu_lt, rfl⟩ := (emb.hv_img v).mp hvV
    have huZ : u ∉ Z_c := fun hz => hvZ (Finset.mem_image_of_mem emb.vEmb hz)
    rcases hR.2.2.2.2.2.2.2.2.1 u ⟨hu_lt, huZ⟩ with hn | ⟨c, hc, huc⟩
    · exact Or.inl ((hnode_iff _).mpr ⟨u, hn, rfl⟩)
    · exact Or.inr ⟨⟨c.ports.map emb.vEmb, c.verts.map emb.vEmb, c.edges.map emb.eEmb, c.face⟩,
        List.mem_map.mpr ⟨c, hc, rfl⟩, List.mem_map_of_mem huc⟩
  · intro c' hc' v hv hvn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u₂, hu₂n, heq⟩ := (hnode_iff _).mp hvn
    have hu_eq : u₂ = u :=
      emb.hv_inj (hR.2.1 u₂ hu₂n).1 ((hR.2.2.2.1 c hc).2.2.1 u hu).1 heq
    exact List.mem_map_of_mem (hR.2.2.2.2.2.2.2.2.2.1 c hc u hu (hu_eq ▸ hu₂n))
  · intro i j hij v hvi hvj
    have hi' : i.1 < R.cells.length := by simpa [R', Rendition.relabel] using i.2
    have hj' : j.1 < R.cells.length := by simpa [R', Rendition.relabel] using j.2
    have hne : (⟨i.1, hi'⟩ : Fin R.cells.length) ≠ ⟨j.1, hj'⟩ :=
      fun h => hij (Fin.ext (congrArg (Fin.val (n := R.cells.length)) h))
    have hget_i : R'.cells[i].verts = (R.cells[i.1]'hi').verts.map emb.vEmb := by
      rw [hcell i hi']
    have hget_j : R'.cells[j].verts = (R.cells[j.1]'hj').verts.map emb.vEmb := by
      rw [hcell j hj']
    rw [hget_i, List.mem_map] at hvi
    rw [hget_j, List.mem_map] at hvj
    obtain ⟨u₁, hu₁, rfl⟩ := hvi
    obtain ⟨u₂, hu₂, heq⟩ := hvj
    have hu_eq : u₂ = u₁ :=
      emb.hv_inj ((hR.2.2.2.1 _ (List.getElem_mem hj')).2.2.1 u₂ hu₂).1
        ((hR.2.2.2.1 _ (List.getElem_mem hi')).2.2.1 u₁ hu₁).1 heq
    exact (hnode_iff _).mpr
      ⟨u₁, hR.2.2.2.2.2.2.2.2.2.2 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne u₁ hu₁ (hu_eq ▸ hu₂), rfl⟩

end

end MinorDecomp
