module

public import MinorDecomp.Nest.DiskPaste
public import MinorDecomp.Nest.Lemma103
public import MinorDecomp.Nest.Lemma104
public import MinorDecomp.Nest.ProperFromImproper
public import MinorDecomp.Crooked.CyclicOrder
public import MinorDecomp.Planar.Statement
public import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Society embeddings, banked cylinders, and the Lemma 10.8 (`lem:disk-split`) interface

This file provides the shared data structures connecting **Lemma 10.2** (`lem:classify-disk`) and
**Lemma 10.8** (`lem:disk-split`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. **`SocietyEmbed S_c G V E Ω` and `Rendition.relabel`:**
   Injective vertex/edge embeddings of a child society `S_c` into a host graph `G` with image
   `(V, E, Ω)`, lifting `Rendition.IsRenditionOn`, `breadth`, `DepthAtMostOn`,
   `ClosedVortexDisksDisjoint`, and `K_p`-minor-freeness between child and host.
2. **`BankedCylinder S t`:**
   A cylindrical rendition of `S` carrying a `t`-cycle nest (`0 < t`, `2 ∣ t`) and `t / 2` red
   followed by `t / 2` blue pairwise vertex-disjoint orthogonal radial paths in cyclic order.
3. **`HasDisjointCrossingPairs S P O B` and `crooked_perm_has_cross`:**
   The crossing-pair exclusion hypothesis of Lemmas 10.2 and 10.8, and the observation
   that every crooked boundary bijection contains a crossing pair.
4. **`DiskSplitHyp`:**
   The mathematical statement of Lemma 10.8 (`lem:disk-split`), kept as an
   explicit interface so `Lemma102.lean` can be proved immediately and instantiated once
   `Lemma108.lean` is complete.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Injective society embeddings and rendition relabeling -/

/-- An injective embedding of a valid child society `S_c` into a subgraph `(V, E, Ω)` of a host
graph `G`: vertices `0, …, S_c.graph.n - 1` map injectively onto `V`, edge indices
`0, …, S_c.graph.m - 1` map injectively onto `E` preserving endpoints, and `S_c.sites` maps onto
`Ω`. -/
structure SocietyEmbed (S_c : Society) (G : Graph) (V E : Set ℕ) (Ω : List ℕ) where
  vEmb : ℕ → ℕ
  eEmb : ℕ → ℕ
  hv_inj : Set.InjOn vEmb {v | v < S_c.graph.n}
  hv_img : ∀ v, v ∈ V ↔ ∃ u < S_c.graph.n, vEmb u = v
  hv_lt : ∀ u < S_c.graph.n, vEmb u < G.n
  he_inj : Set.InjOn eEmb {j | j < S_c.graph.m}
  he_img : ∀ j, j ∈ E ↔ ∃ i < S_c.graph.m, eEmb i = j
  he_lt : ∀ i < S_c.graph.m, eEmb i < G.m
  he_ends : ∀ i (hi : i < S_c.graph.m),
    G.edge ⟨eEmb i, he_lt i hi⟩ =
      (vEmb (S_c.graph.edge ⟨i, hi⟩).1, vEmb (S_c.graph.edge ⟨i, hi⟩).2)
  hsites : S_c.sites.map vEmb = Ω

/-- Relabel all vertex labels (`map.lab`, `c.ports`, `c.verts`) by `vEmb` and edge indices
(`c.edges`) by `eEmb` in a rendition `R`. -/
def Rendition.relabel (vEmb eEmb : ℕ → ℕ) (R : Rendition) : Rendition where
  map := { toMap := R.map.toMap, lab := fun z => (R.map.lab z).map vEmb }
  outer := R.outer
  cells := R.cells.map fun c =>
    { ports := c.ports.map vEmb
      verts := c.verts.map vEmb
      edges := c.edges.map eEmb
      face := c.face }
  center := R.center

end

public section

/-- `SocietyEmbed` transfers a minor model from `S_c.graph` to `G` (hence `K_p`-minor-freeness
passes from `G` to `S_c.graph`). -/
theorem SocietyEmbed.minor_of_child {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) (H : Graph) {M : MinorModel}
    (hM : MinorModel.IsModel H S_c.graph M) :
    ∃ M' : MinorModel, M'.IsModel H G := by
  let M' : MinorModel := ⟨M.branch.map (List.map emb.vEmb), M.edge.map emb.eEmb⟩
  have hbranch_mem : ∀ x < H.n, ∀ v, v ∈ M'.branchSet x ↔ ∃ u ∈ M.branchSet x, emb.vEmb u = v := by
    intro x hx v
    have hx' : x < M.branch.length := by rw [hM.1]; exact hx
    have hget : M'.branch.getD x [] = (M.branch.getD x []).map emb.vEmb := by
      simp only [M']
      rw [List.getD_eq_getElem _ _ (by simp [hx']), List.getElem_map,
          List.getD_eq_getElem _ _ hx']
    simp only [MinorModel.branchSet, hget, List.mem_map, Set.mem_ofPred_eq]
  refine ⟨M', by simp [M', hM.1], by simp [M', hM.2.1], ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    obtain ⟨u, hu, rfl⟩ := (hbranch_mem x hx v).mp hv
    exact emb.hv_lt u (hM.2.2.1 x hx u hu)
  · intro x hx
    have hconn := hM.2.2.2.1 x hx
    have hne : Nonempty (M'.branchSet x) := by
      obtain ⟨⟨u, hu⟩⟩ := hconn.nonempty
      exact ⟨⟨emb.vEmb u, (hbranch_mem x hx _).mpr ⟨u, hu, rfl⟩⟩⟩
    refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ => ?_⟩
    obtain ⟨u₁, hu₁, rfl⟩ := (hbranch_mem x hx v₁).mp hv₁
    obtain ⟨u₂, hu₂, rfl⟩ := (hbranch_mem x hx v₂).mp hv₂
    obtain ⟨w⟩ := hconn.preconnected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    -- Lift the walk `w` in `(S_c.graph.adj.induce (M.branchSet x))` via `emb.vEmb`.
    have hlift : ∀ {a b : M.branchSet x},
        (S_c.graph.adj.induce (M.branchSet x)).Walk a b →
        (G.adj.induce (M'.branchSet x)).Reachable
          ⟨emb.vEmb a.1, (hbranch_mem x hx _).mpr ⟨a.1, a.2, rfl⟩⟩
          ⟨emb.vEmb b.1, (hbranch_mem x hx _).mpr ⟨b.1, b.2, rfl⟩⟩ := by
      intro a b w0
      induction w0 with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q r hpq _ ih =>
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
        obtain ⟨hpq_ne, e, he_mem, hJ⟩ := hpq
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp he_mem
        refine ⟨fun heq => hpq_ne (emb.hv_inj (hM.2.2.1 x hx p.1 p.2) (hM.2.2.1 x hx q.1 q.2) heq),
          G.edge ⟨emb.eEmb idx, emb.he_lt idx hidx⟩, List.getElem_mem _, ?_⟩
        rw [emb.he_ends idx hidx]
        have he_eq : S_c.graph.edge ⟨idx, hidx⟩ = e := hidx_eq
        rw [he_eq]
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg emb.vEmb h1, congrArg emb.vEmb h2⟩
        · exact Or.inr ⟨congrArg emb.vEmb h1, congrArg emb.vEmb h2⟩
    exact hlift w
  · intro x hx y hy hxy
    rw [Set.disjoint_left]
    intro v hvx hvy
    obtain ⟨u₁, hu₁, rfl⟩ := (hbranch_mem x hx v).mp hvx
    obtain ⟨u₂, hu₂, heq⟩ := (hbranch_mem y hy (emb.vEmb u₁)).mp hvy
    have hu_eq : u₁ = u₂ :=
      emb.hv_inj (hM.2.2.1 x hx u₁ hu₁) (hM.2.2.1 y hy u₂ hu₂) heq.symm
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 x hx y hy hxy) hu₁ (hu_eq ▸ hu₂)
  · intro j
    obtain ⟨hm, u, hu, v, hv, hJ⟩ := hM.2.2.2.2.2 j
    have hjM : j.1 < M.edge.length := by rw [hM.2.1]; exact j.2
    have hget : M'.edge.getD j.1 0 = emb.eEmb (M.edge.getD j.1 0) := by
      simp only [M']
      rw [List.getD_eq_getElem _ _ (by simp [hjM]), List.getElem_map, List.getD_eq_getElem _ _ hjM]
    rw [hget]
    have h1lt : (H.edge j).1 < M.branch.length := by
      by_contra hge
      have hdef : M.branch.getD (H.edge j).1 [] = [] := List.getD_eq_default _ _ (Nat.not_lt.mp hge)
      change u ∈ M.branch.getD (H.edge j).1 [] at hu
      rw [hdef] at hu
      exact List.not_mem_nil hu
    have h2lt : (H.edge j).2 < M.branch.length := by
      by_contra hge
      have hdef : M.branch.getD (H.edge j).2 [] = [] := List.getD_eq_default _ _ (Nat.not_lt.mp hge)
      change v ∈ M.branch.getD (H.edge j).2 [] at hv
      rw [hdef] at hv
      exact List.not_mem_nil hv
    refine ⟨emb.he_lt _ hm, emb.vEmb u, (hbranch_mem _ (by rw [← hM.1]; exact h1lt) _).mpr ⟨u, hu, rfl⟩,
      emb.vEmb v, (hbranch_mem _ (by rw [← hM.1]; exact h2lt) _).mpr ⟨v, hv, rfl⟩, ?_⟩
    rw [emb.he_ends _ hm]
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg emb.vEmb h1, congrArg emb.vEmb h2⟩
    · exact Or.inr ⟨congrArg emb.vEmb h1, congrArg emb.vEmb h2⟩

/-- Lifting a deleted disk rendition of a child society `S_c` through `emb : SocietyEmbed S_c G V E Ω`
yields a valid disk rendition on `(V \ emb.vEmb '' Z_c, E \ ..., Ω)` with the exact same breadth,
depth bound, and disjoint closed vortex disks. -/
theorem Rendition.relabel_isRenditionOn {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) {Z_c : Finset ℕ}
    (hZ_lt : ∀ z ∈ Z_c, z < S_c.graph.n)
    {R : Rendition} {d : ℕ}
    (hR : R.IsRenditionAfterDelete S_c Z_c)
    (hd : R.DepthAtMostOn S_c.graph d)
    (hdisj : R.ClosedVortexDisksDisjoint) :
    let Z_host : Finset ℕ := Z_c.image emb.vEmb
    let R' := R.relabel emb.vEmb emb.eEmb
    R'.IsRenditionOn G {v | v ∈ V ∧ v ∉ Z_host}
      {j | j ∈ E ∧ ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 ∉ Z_host ∧ (G.edge ⟨j, h⟩).2 ∉ Z_host} Ω ∧
    R'.breadth = R.breadth ∧
    R'.DepthAtMostOn G d ∧
    R'.ClosedVortexDisksDisjoint ∧
    Z_host.card = Z_c.card := by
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
      have hua_lt : ua < S_c.graph.n := (hR.2.2.1 ua ⟨a, hua⟩).1
      have hub_lt : ub < S_c.graph.n := (hR.2.2.1 ub ⟨b, hub⟩).1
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
  refine ⟨⟨hR'_valid, hR.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := (hnode_iff v).mp hv
    have hu_in := hR.2.2.1 u hu
    exact ⟨(emb.hv_img _).mpr ⟨u, hu_in.1, rfl⟩, fun h => hu_in.2 ((hZ_mem_iff u hu_in.1).mp h)⟩
  · obtain ⟨ho, happ⟩ := hR.2.2.2.1
    exact ⟨ho, emb.hsites ▸ happ_map happ⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have h := hR.2.2.2.2.1 c hc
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
    exact hR.2.2.2.2.2.1 c hc hcf ho
  · intro i j hij hi hj
    have hi' : i.1 < R.cells.length := by simpa [R', Rendition.relabel] using i.2
    have hj' : j.1 < R.cells.length := by simpa [R', Rendition.relabel] using j.2
    have hne : (⟨i.1, hi'⟩ : Fin R.cells.length) ≠ ⟨j.1, hj'⟩ :=
      fun h => hij (Fin.ext (congrArg (Fin.val (n := R.cells.length)) h))
    have hfi : R'.cells[i].face = (R.cells[i.1]'hi').face := by rw [hcell i hi']
    have hfj : R'.cells[j].face = (R.cells[j.1]'hj').face := by rw [hcell j hj']
    have hi_f : (R.cells[i.1]'hi').face < R.map.F := hfi ▸ hi
    have hj_f : (R.cells[j.1]'hj').face < R.map.F := hfj ▸ hj
    have hsf := hR.2.2.2.2.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne hi_f hj_f
    intro hbad
    have h1 : (⟨R'.cells[i].face, hi⟩ : Fin R.map.F) = ⟨(R.cells[i.1]'hi').face, hi_f⟩ :=
      Fin.ext hfi
    have h2 : (⟨R'.cells[j].face, hj⟩ : Fin R.map.F) = ⟨(R.cells[j.1]'hj').face, hj_f⟩ :=
      Fin.ext hfj
    exact hsf (h1 ▸ h2 ▸ hbad)
  · intro c' hc' j' hj'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj'
    obtain ⟨hjm, ⟨_, h1, h2⟩, hu, hv⟩ := hR.2.2.2.2.2.2.2.1 c hc j hj
    refine ⟨emb.he_lt j hjm, ⟨(emb.he_img _).mpr ⟨j, hjm, rfl⟩, emb.he_lt j hjm, ?_, ?_⟩, ?_, ?_⟩
    · rw [emb.he_ends j hjm]
      exact fun hz => h1 ((hZ_mem_iff _ (hR.2.2.2.2.1 c hc |>.2.2.1 _ hu).1).mp hz)
    · rw [emb.he_ends j hjm]
      exact fun hz => h2 ((hZ_mem_iff _ (hR.2.2.2.2.1 c hc |>.2.2.1 _ hv).1).mp hz)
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
    obtain ⟨i, hi_mem, hi_uniq⟩ := hR.2.2.2.2.2.2.2.2.1 j ⟨hj_lt, h1', h2'⟩
    refine ⟨⟨i.1, by simp [R', Rendition.relabel]⟩, ?_, fun i' hi' => ?_⟩
    · simp only [R', Rendition.relabel, Fin.getElem_fin, List.getElem_map]
      exact List.mem_map_of_mem hi_mem
    · have hi'_lt : i'.1 < R.cells.length := by simpa [R', Rendition.relabel] using i'.2
      have hget_e : R'.cells[i'].edges = (R.cells[i'.1]'hi'_lt).edges.map emb.eEmb := by
        rw [hcell i' hi'_lt]
      rw [hget_e, List.mem_map] at hi'
      obtain ⟨j₂, hj₂_mem, hj₂_eq⟩ := hi'
      have hj₂_lt : j₂ < S_c.graph.m :=
        (hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem hi'_lt) j₂ hj₂_mem).1
      have hj_eq : j₂ = j := emb.he_inj hj₂_lt hj_lt hj₂_eq
      have hEq := hi_uniq ⟨i'.1, hi'_lt⟩ (hj_eq ▸ hj₂_mem)
      exact Fin.ext (congrArg (Fin.val (n := R.cells.length)) hEq)
  · intro v ⟨hvV, hvZ⟩
    obtain ⟨u, hu_lt, rfl⟩ := (emb.hv_img v).mp hvV
    have huZ : u ∉ Z_c := fun hz => hvZ (Finset.mem_image_of_mem emb.vEmb hz)
    rcases hR.2.2.2.2.2.2.2.2.2.1 u ⟨hu_lt, huZ⟩ with hn | ⟨c, hc, huc⟩
    · exact Or.inl ((hnode_iff _).mpr ⟨u, hn, rfl⟩)
    · exact Or.inr ⟨⟨c.ports.map emb.vEmb, c.verts.map emb.vEmb, c.edges.map emb.eEmb, c.face⟩,
        List.mem_map.mpr ⟨c, hc, rfl⟩, List.mem_map_of_mem huc⟩
  · intro c' hc' v hv hvn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u₂, hu₂n, heq⟩ := (hnode_iff _).mp hvn
    have hu_eq : u₂ = u :=
      emb.hv_inj (hR.2.2.1 u₂ hu₂n).1 ((hR.2.2.2.2.1 c hc).2.2.1 u hu).1 heq
    exact List.mem_map_of_mem (hR.2.2.2.2.2.2.2.2.2.2.1 c hc u hu (hu_eq ▸ hu₂n))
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
      emb.hv_inj ((hR.2.2.2.2.1 _ (List.getElem_mem hj')).2.2.1 u₂ hu₂).1
        ((hR.2.2.2.2.1 _ (List.getElem_mem hi')).2.2.1 u₁ hu₁).1 heq
    exact (hnode_iff _).mpr ⟨u₁, hR.2.2.2.2.2.2.2.2.2.2.2 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne u₁ hu₁ (hu_eq ▸ hu₂), rfl⟩
  · -- `breadth`
    unfold Rendition.breadth
    dsimp only [R', Rendition.relabel]
    induction R.cells with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons, List.length_map]
      cases decide (4 ≤ a.ports.length) <;> simp [ih]
  · -- `DepthAtMostOn G d`: pull back any transaction `T` in a relabeled cell to `S_c.graph`.
    intro c' hc' h4 T hT
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    simp only [List.length_map] at h4
    have hc_ok := hR.2.2.2.2.1 c hc
    have hv_inv : ∀ v ∈ c.verts.map emb.vEmb, ∃ u ∈ c.verts, emb.vEmb u = v := fun v hv =>
      List.mem_map.mp hv
    have he_inv : ∀ e ∈ c.edges.map emb.eEmb, ∃ j ∈ c.edges, emb.eEmb j = e := fun e he =>
      List.mem_map.mp he
    have hpull_path : ∀ P ∈ T.paths, ∃ P₀ : Path,
        P₀.IsPathIn S_c.graph {v | v ∈ c.verts} {j | j ∈ c.edges} ∧
        (∀ v ∈ P₀.inner, v ∉ c.ports) ∧
        P₀.verts.map emb.vEmb = P.verts ∧
        emb.vEmb P₀.first = P.first ∧ emb.vEmb P₀.last = P.last := by
      intro P hP
      obtain ⟨hPp, hPinn⟩ := hT.1 P hP
      have hvs : ∀ x ∈ P.verts, ∃ u ∈ c.verts, emb.vEmb u = x := fun x hx => hv_inv x (hPp.2.2.2.1 x hx)
      have hes : ∀ i : Fin P.edges.length, ∃ j ∈ c.edges, emb.eEmb j = P.edges[i] := fun i =>
        he_inv _ (hPp.2.2.2.2 i).2.1
      let vs₀ : List ℕ := P.verts.pmap (fun x hx => (hvs x hx).choose) (fun _ h => h)
      let es₀ : List ℕ := List.ofFn fun i : Fin P.edges.length => (hes i).choose
      let P₀ : Path := ⟨vs₀, es₀⟩
      have hvs₀_len : vs₀.length = P.verts.length := List.length_pmap
      have hvs₀_mem : ∀ u ∈ vs₀, u ∈ c.verts := fun u hu => by
        obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hu; exact (hvs x hx).choose_spec.1
      have hvs₀_map : vs₀.map emb.vEmb = P.verts := by
        apply List.ext_getElem (by simp [hvs₀_len])
        intro i hi1 hi2
        simp only [List.getElem_map, vs₀, List.getElem_pmap]
        exact (hvs P.verts[i] (List.getElem_mem hi2)).choose_spec.2
      have hP₀_path : P₀.IsPathIn S_c.graph {v | v ∈ c.verts} {j | j ∈ c.edges} := by
        refine ⟨by intro h; apply hPp.1; rw [← hvs₀_map]; change vs₀ = [] at h; rw [h]; rfl,
          List.Nodup.of_map emb.vEmb (hvs₀_map.symm ▸ hPp.2.1),
          by simp [P₀, es₀, hvs₀_len, hPp.2.2.1], hvs₀_mem, fun ⟨i, hi⟩ => ?_⟩
        have hi' : i < P.edges.length := by simpa [P₀, es₀] using hi
        have hj_mem : (hes ⟨i, hi'⟩).choose ∈ c.edges := (hes ⟨i, hi'⟩).choose_spec.1
        have hj_eq : emb.eEmb (hes ⟨i, hi'⟩).choose = P.edges[i]'hi' := (hes ⟨i, hi'⟩).choose_spec.2
        have hj_lt : (hes ⟨i, hi'⟩).choose < S_c.graph.m :=
          (hR.2.2.2.2.2.2.2.1 c hc _ hj_mem).1
        have hP₀_e : P₀.edges[i]'hi = (hes ⟨i, hi'⟩).choose := by simp [P₀, es₀]
        refine ⟨hP₀_e ▸ hj_lt, hP₀_e ▸ hj_mem, ?_⟩
        obtain ⟨hm, _, hJ⟩ := hPp.2.2.2.2 ⟨i, hi'⟩
        have hEL := hPp.2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : i < P.verts.length),
            List.getD_eq_getElem _ _ (by omega : i + 1 < P.verts.length)] at hJ
        rw [List.getD_eq_getElem _ _ (by change i < vs₀.length; omega),
            List.getD_eq_getElem _ _ (by change i + 1 < vs₀.length; omega)]
        have hv1_eq : emb.vEmb (vs₀[i]'(by omega)) = P.verts[i]'(by omega) := by
          have := congrArg (fun l => l[i]?) hvs₀_map
          rw [List.getElem?_eq_getElem (by simp [hvs₀_len]; omega), List.getElem_map,
              List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this
        have hv2_eq : emb.vEmb (vs₀[i + 1]'(by omega)) = P.verts[i + 1]'(by omega) := by
          have := congrArg (fun l => l[i + 1]?) hvs₀_map
          rw [List.getElem?_eq_getElem (by simp [hvs₀_len]; omega), List.getElem_map,
              List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this
        have he_eq' : G.edge ⟨P.edges[i]'hi', hm⟩ =
            (emb.vEmb (S_c.graph.edge ⟨P₀.edges[i]'hi, hP₀_e ▸ hj_lt⟩).1,
             emb.vEmb (S_c.graph.edge ⟨P₀.edges[i]'hi, hP₀_e ▸ hj_lt⟩).2) := by
          have hidx : (⟨P.edges[i]'hi', hm⟩ : Fin G.m) = ⟨emb.eEmb (P₀.edges[i]'hi), emb.he_lt _ (hP₀_e ▸ hj_lt)⟩ :=
            Fin.ext (by dsimp only; rw [hP₀_e, hj_eq])
          rw [hidx]; exact emb.he_ends _ _
        simp only [Fin.getElem_fin] at hJ ⊢
        rw [he_eq'] at hJ
        have hu1_lt := (hc_ok.2.2.1 _ (hvs₀_mem _ (List.getElem_mem (show i < vs₀.length by omega)))).1
        have hu2_lt := (hc_ok.2.2.1 _ (hvs₀_mem _ (List.getElem_mem (show i + 1 < vs₀.length by omega)))).1
        have he1_lt := (hc_ok.2.2.1 _ (hR.2.2.2.2.2.2.2.1 c hc _ (hP₀_e ▸ hj_mem)).2.2.1).1
        have he2_lt := (hc_ok.2.2.1 _ (hR.2.2.2.2.2.2.2.1 c hc _ (hP₀_e ▸ hj_mem)).2.2.2).1
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨emb.hv_inj he1_lt hu1_lt (h1.trans hv1_eq.symm),
                        emb.hv_inj he2_lt hu2_lt (h2.trans hv2_eq.symm)⟩
        · exact Or.inr ⟨emb.hv_inj he1_lt hu2_lt (h1.trans hv2_eq.symm),
                        emb.hv_inj he2_lt hu1_lt (h2.trans hv1_eq.symm)⟩
      have hP₀_inn : ∀ v ∈ P₀.inner, v ∉ c.ports := fun v hv hvport => by
        have hmem_map : emb.vEmb v ∈ P.inner := by
          unfold Path.inner at hv ⊢
          rw [← hvs₀_map, ← List.map_tail, ← List.map_dropLast]
          exact List.mem_map_of_mem hv
        exact hPinn (emb.vEmb v) hmem_map (List.mem_map_of_mem hvport)
      have hP₀_f : emb.vEmb P₀.first = P.first := by
        cases hv0 : vs₀ with
        | nil => exact (hP₀_path.1 hv0).elim
        | cons x xs =>
          have hPv : P.verts = emb.vEmb x :: xs.map emb.vEmb := by rw [← hvs₀_map, hv0]; rfl
          simp [P₀, Path.first, hv0, hPv]
      have hP₀_l : emb.vEmb P₀.last = P.last := by
        have hpos0 : 0 < vs₀.length := List.length_pos_iff.mpr hP₀_path.1
        have hposP : 0 < P.verts.length := by omega
        have h1 : P₀.last = vs₀[vs₀.length - 1]'(by omega) := by
          unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
          simp [P₀, show vs₀.length - 1 < vs₀.length by omega]
        have h2 : P.last = P.verts[P.verts.length - 1]'(by omega) := by
          unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
          simp [show P.verts.length - 1 < P.verts.length by omega]
        rw [h1, h2]
        have := congrArg (fun l => l[vs₀.length - 1]?) hvs₀_map
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map,
            List.getElem?_eq_getElem (by omega)] at this
        simpa [hvs₀_len] using Option.some.inj this
      exact ⟨P₀, hP₀_path, hP₀_inn, hvs₀_map, hP₀_f, hP₀_l⟩
    let T₀ : Transaction := ⟨T.paths.pmap (fun P hP => (hpull_path P hP).choose) (fun _ h => h)⟩
    have hT₀_len : T₀.paths.length = T.paths.length := List.length_pmap
    have hT₀_tx : T₀.IsTransactionIn S_c.graph {v | v ∈ c.verts} {j | j ∈ c.edges} c.ports := by
      obtain ⟨A, B, ⟨iA, lA, hlA, hAeq⟩, ⟨iB, lB, hlB, hBeq⟩, hAB_disj, hAB_ends⟩ := hT.2.2
      simp only [List.length_map] at hlA hlB
      let A₀ : Set ℕ := {v | ∃ j < lA, c.ports.getD ((iA + j) % c.ports.length) 0 = v}
      let B₀ : Set ℕ := {v | ∃ j < lB, c.ports.getD ((iB + j) % c.ports.length) 0 = v}
      have hsegA : ∀ u ∈ c.verts, emb.vEmb u ∈ A → u ∈ A₀ := fun u hu hmem => by
        rw [hAeq] at hmem
        obtain ⟨j, hj, heq⟩ := hmem
        have hpos : 0 < c.ports.length := by omega
        have hidx_lt : (iA + j) % c.ports.length < c.ports.length := Nat.mod_lt _ hpos
        rw [List.length_map, List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_map] at heq
        have hu_eq : c.ports[(iA + j) % c.ports.length]'hidx_lt = u :=
          emb.hv_inj (hc_ok.2.2.1 _ (hc_ok.2.1 _ (List.getElem_mem hidx_lt))).1 (hc_ok.2.2.1 u hu).1 heq
        exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hidx_lt]; exact hu_eq⟩
      have hsegB : ∀ u ∈ c.verts, emb.vEmb u ∈ B → u ∈ B₀ := fun u hu hmem => by
        rw [hBeq] at hmem
        obtain ⟨j, hj, heq⟩ := hmem
        have hpos : 0 < c.ports.length := by omega
        have hidx_lt : (iB + j) % c.ports.length < c.ports.length := Nat.mod_lt _ hpos
        rw [List.length_map, List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_map] at heq
        have hu_eq : c.ports[(iB + j) % c.ports.length]'hidx_lt = u :=
          emb.hv_inj (hc_ok.2.2.1 _ (hc_ok.2.1 _ (List.getElem_mem hidx_lt))).1 (hc_ok.2.2.1 u hu).1 heq
        exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hidx_lt]; exact hu_eq⟩
      refine ⟨fun P₀ hP₀ => ?_, fun i j hij v hvi hvj => ?_,
        A₀, B₀, ⟨iA, lA, hlA, rfl⟩, ⟨iB, lB, hlB, rfl⟩, ?_, fun P₀ hP₀ => ?_⟩
      · obtain ⟨P, hP, rfl⟩ := List.mem_pmap.mp hP₀
        exact ⟨(hpull_path P hP).choose_spec.1, (hpull_path P hP).choose_spec.2.1⟩
      · have hi' : i.1 < T.paths.length := by omega
        have hj' : j.1 < T.paths.length := by omega
        simp only [T₀, Fin.getElem_fin, List.getElem_pmap] at hvi hvj
        have h1 : emb.vEmb v ∈ T.paths[i.1].verts := by
          rw [← (hpull_path _ (List.getElem_mem hi')).choose_spec.2.2.1]; exact List.mem_map_of_mem hvi
        have h2 : emb.vEmb v ∈ T.paths[j.1].verts := by
          rw [← (hpull_path _ (List.getElem_mem hj')).choose_spec.2.2.1]; exact List.mem_map_of_mem hvj
        exact hT.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩
          (fun h => hij (Fin.ext (congrArg (Fin.val (n := T.paths.length)) h))) _ h1 h2
      · rw [Set.disjoint_left]
        rintro v ⟨j1, hj1, rfl⟩ ⟨j2, hj2, heq⟩
        have hpos : 0 < c.ports.length := by omega
        have h1lt : (iA + j1) % c.ports.length < c.ports.length := Nat.mod_lt _ hpos
        have h2lt : (iB + j2) % c.ports.length < c.ports.length := Nat.mod_lt _ hpos
        have hmA : emb.vEmb (c.ports.getD ((iA + j1) % c.ports.length) 0) ∈ A := by
          rw [hAeq]; refine ⟨j1, hj1, ?_⟩
          rw [List.length_map, List.getD_eq_getElem _ _ (by simp [h1lt]), List.getElem_map,
              List.getD_eq_getElem _ _ h1lt]
        have hmB : emb.vEmb (c.ports.getD ((iA + j1) % c.ports.length) 0) ∈ B := by
          rw [hBeq]; refine ⟨j2, hj2, ?_⟩
          rw [List.length_map, List.getD_eq_getElem _ _ (by simp [h2lt]), List.getElem_map,
              ← List.getD_eq_getElem _ _ h2lt, heq]
        exact Set.disjoint_left.mp hAB_disj hmA hmB
      · obtain ⟨P, hP, rfl⟩ := List.mem_pmap.mp hP₀
        have hspec := (hpull_path P hP).choose_spec
        let P₀ := (hpull_path P hP).choose
        have hf_c : P₀.first ∈ c.verts := by
          cases hvs : P₀.verts with
          | nil => exact (hspec.1.1 hvs).elim
          | cons x xs =>
            have hf_eq : P₀.first = x := by simp [Path.first, hvs]
            exact hspec.1.2.2.2.1 _ (hf_eq ▸ hvs ▸ List.mem_cons_self ..)
        have hl_c : P₀.last ∈ c.verts := by
          have hpos : 0 < P₀.verts.length := List.length_pos_iff.mpr hspec.1.1
          have hl_eq : P₀.last = P₀.verts[P₀.verts.length - 1]'(by omega) := by
            unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
            simp [show P₀.verts.length - 1 < P₀.verts.length by omega]
          exact hspec.1.2.2.2.1 _ (hl_eq ▸ List.getElem_mem _)
        rcases hAB_ends P hP with ⟨hfA, hlB⟩ | ⟨hfB, hlA⟩
        · exact Or.inl ⟨hsegA _ hf_c (hspec.2.2.2.1.symm ▸ hfA), hsegB _ hl_c (hspec.2.2.2.2.symm ▸ hlB)⟩
        · exact Or.inr ⟨hsegB _ hf_c (hspec.2.2.2.1.symm ▸ hfB), hsegA _ hl_c (hspec.2.2.2.2.symm ▸ hlA)⟩
    rw [← hT₀_len]
    exact hd c hc h4 T₀ hT₀_tx
  · -- `ClosedVortexDisksDisjoint` (underlying `Map` and cell face indices are identical!)
    intro i j hij hi4 hj4 hi hj z₁ z₂ hz₁ hz₂ hsv
    have hi' : i.1 < R.cells.length := by simpa [R', Rendition.relabel] using i.2
    have hj' : j.1 < R.cells.length := by simpa [R', Rendition.relabel] using j.2
    have hne : (⟨i.1, hi'⟩ : Fin R.cells.length) ≠ ⟨j.1, hj'⟩ :=
      fun h => hij (Fin.ext (congrArg (Fin.val (n := R.cells.length)) h))
    have hfi : R'.cells[i].face = (R.cells[i.1]'hi').face := by rw [hcell i hi']
    have hfj : R'.cells[j].face = (R.cells[j.1]'hj').face := by rw [hcell j hj']
    have hi_f : (R.cells[i.1]'hi').face < R.map.F := hfi ▸ hi
    have hj_f : (R.cells[j.1]'hj').face < R.map.F := hfj ▸ hj
    have hi4' : 4 ≤ (R.cells[i.1]'hi').ports.length := by
      rw [hcell i hi'] at hi4; simpa using hi4
    have hj4' : 4 ≤ (R.cells[j.1]'hj').ports.length := by
      rw [hcell j hj'] at hj4; simpa using hj4
    have h1 : (⟨R'.cells[i].face, hi⟩ : Fin R.map.F) = ⟨(R.cells[i.1]'hi').face, hi_f⟩ :=
      Fin.ext hfi
    have h2 : (⟨R'.cells[j].face, hj⟩ : Fin R.map.F) = ⟨(R.cells[j.1]'hj').face, hj_f⟩ :=
      Fin.ext hfj
    exact hdisj ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne hi4' hj4' hi_f hj_f z₁ z₂
      (h1 ▸ hz₁) (h2 ▸ hz₂) hsv
  · -- `Z_host.card = Z_c.card`
    exact Finset.card_image_of_injOn fun a ha b hb heq =>
      emb.hv_inj (hZ_lt a ha) (hZ_lt b hb) heq

end

/-! ## 2. Banked cylinders and crossing-pair exclusion -/

@[expose] public section

/-- A society `S` equipped with a cylindrical rendition `R`, a `t`-cycle nest (`0 < t`, `2 ∣ t`),
and `t / 2` red followed by `t / 2` blue pairwise vertex-disjoint orthogonal radial paths in cyclic
boundary order (Lemmas 10.2 and 10.8). -/
structure BankedCylinder (S : Society) (t : ℕ) where
  ht_pos : 0 < t
  ht_even : 2 ∣ t
  R : Rendition
  T : TracedMap S R
  hR : R.IsRendition S
  hCyl : R.IsCylindrical
  arcChoice : Fin R.cells.length → Bool
  C : Fin t → Cycle
  hN : T.IsNest hR C
  red : Fin (t / 2) → Path
  blue : Fin (t / 2) → Path
  hred_orth : ∀ i : Fin (t / 2), T.IsOrthogonal arcChoice ht_pos
    (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (red i)
  hblue_orth : ∀ j : Fin (t / 2), T.IsOrthogonal arcChoice ht_pos
    (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (blue j)
  hred_disj : ∀ i₁ i₂ : Fin (t / 2), i₁ ≠ i₂ →
    Disjoint {v | v ∈ (red i₁).verts} {v | v ∈ (red i₂).verts}
  hblue_disj : ∀ j₁ j₂ : Fin (t / 2), j₁ ≠ j₂ →
    Disjoint {v | v ∈ (blue j₁).verts} {v | v ∈ (blue j₂).verts}
  hred_blue_disj : ∀ i j : Fin (t / 2),
    Disjoint {v | v ∈ (red i).verts} {v | v ∈ (blue j).verts}
  horder : CyclicSublist
    (List.ofFn (fun i : Fin (t / 2) => (red i).first) ++
     List.ofFn (fun j : Fin (t / 2) => (blue j).first)) S.sites

/-- Combined `t`-element radial array `red[0..t/2-1]` followed by `blue[0..t/2-1]`. -/
def BankedCylinder.allRadials {S : Society} {t : ℕ} (bc : BankedCylinder S t) : Fin t → Path :=
  fun idx =>
    if h : idx.1 < t / 2 then bc.red ⟨idx.1, h⟩
    else bc.blue ⟨idx.1 - t / 2, by have := bc.ht_even; omega⟩

/-- Outer subgraph `O_idx` of cycle `C_idx` (0-indexed) in a `BankedCylinder`. -/
noncomputable def BankedCylinder.outerAt {S : Society} {t : ℕ} (bc : BankedCylinder S t) (idx : Fin t) :
    Subgraph :=
  bc.T.outerSubgraph bc.arcChoice
    (bc.T.fullTrace bc.hR (bc.hN.grounded idx) (bc.hN.avoids_center idx))

/-- Closed inner subgraph `I(C_idx) ∪ C_idx` of cycle `C_idx` in a `BankedCylinder`. -/
noncomputable def BankedCylinder.closedInnerAt {S : Society} {t : ℕ} (bc : BankedCylinder S t) (idx : Fin t) :
    Subgraph :=
  bc.T.closedInnerSubgraph bc.arcChoice
    (bc.T.fullTrace bc.hR (bc.hN.grounded idx) (bc.hN.avoids_center idx)) (bc.C idx)

/-- Society `S` contains a proper transaction following `4B` selected radial paths of `P` on `O`
that contains `B` crossing pairs with no repeated path (Lemmas 10.2 and 10.8). -/
def HasDisjointCrossingPairs (S : Society) {r : ℕ} (P : Fin r → Path) (O : Subgraph) (B : ℕ) :
    Prop :=
  ∃ (Q₁ Q₂ : Fin B → Path) (sel : Fin (4 * B) → Fin r),
    Function.Injective sel ∧
    (Transaction.mk (List.ofFn Q₁ ++ List.ofFn Q₂)).IsTransaction S ∧
    (∀ j : Fin B, Crosses S.sites (Q₁ j).first (Q₁ j).last (Q₂ j).first (Q₂ j).last) ∧
    IsCoterminal (List.ofFn Q₁ ++ List.ofFn Q₂) (List.ofFn fun i : Fin (4 * B) => P (sel i)) O

end

public section

theorem BankedCylinder.allRadials_orth {S : Society} {t : ℕ} (bc : BankedCylinder S t)
    (idx : Fin t) :
    bc.T.IsOrthogonal bc.arcChoice bc.ht_pos
      (fun k => bc.T.fullTrace bc.hR (bc.hN.grounded k) (bc.hN.avoids_center k)) bc.C
      (bc.allRadials idx) := by
  unfold BankedCylinder.allRadials
  split_ifs with h
  · exact bc.hred_orth ⟨idx.1, h⟩
  · exact bc.hblue_orth ⟨idx.1 - t / 2, by have := bc.ht_even; omega⟩

theorem BankedCylinder.allRadials_disj {S : Society} {t : ℕ} (bc : BankedCylinder S t)
    (i j : Fin t) (hij : i ≠ j) :
    Disjoint {v | v ∈ (bc.allRadials i).verts} {v | v ∈ (bc.allRadials j).verts} := by
  unfold BankedCylinder.allRadials
  split_ifs with hi hj hj
  · exact bc.hred_disj _ _ (fun h => hij (Fin.ext (congrArg (Fin.val (n := t / 2)) h)))
  · exact bc.hred_blue_disj _ _
  · exact (bc.hred_blue_disj _ _).symm
  · exact bc.hblue_disj _ _ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))

theorem BankedCylinder.allRadials_order {S : Society} {t : ℕ} (bc : BankedCylinder S t) :
    CyclicSublist (List.ofFn fun idx : Fin t => (bc.allRadials idx).first) S.sites := by
  have heq : List.ofFn (fun idx : Fin t => (bc.allRadials idx).first) =
      List.ofFn (fun i : Fin (t / 2) => (bc.red i).first) ++
      List.ofFn (fun j : Fin (t / 2) => (bc.blue j).first) := by
    have h2 : t / 2 + t / 2 = t := by have := bc.ht_even; omega
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, BankedCylinder.allRadials]
    by_cases hlt : i < t / 2
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; exact hlt), List.getElem_ofFn]
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp
  rw [heq]; exact bc.horder

/-- Any crooked boundary permutation `π : Equiv.Perm (Fin u)` (`u ≥ 2`, `π 0 ≠ u - 1`) on two
consecutive ordered boundaries `a, b` contains a crossing pair `i₁ ≠ i₂` (Lemma 10.2). -/
theorem crooked_perm_has_cross {u : ℕ} (hu : 2 ≤ u) {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin u → ℕ) (hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω)
    (π : Equiv.Perm (Fin u)) (hcr : π ⟨0, by omega⟩ ≠ ⟨u - 1, by omega⟩) :
    ∃ i₁ i₂ : Fin u, i₁ ≠ i₂ ∧ Crosses Ω (a i₁) (b (π i₁)) (a i₂) (b (π i₂)) := by
  by_contra hno
  push Not at hno
  -- If no two paths cross, `π` is strictly antitone on `Fin u`, forcing `π 0 = u - 1`!
  have hanti : ∀ i₁ i₂ : Fin u, i₁ < i₂ → π i₂ < π i₁ := by
    intro i₁ i₂ hlt
    have hnc := hno i₁ i₂ (ne_of_lt hlt)
    rw [Crosses.two_banks_iff hΩ a b hord (ne_of_lt hlt) (fun h => ne_of_lt hlt (π.injective h))] at hnc
    push Not at hnc
    have hle : π i₂ ≤ π i₁ := hnc.1 hlt
    have hne : π i₂ ≠ π i₁ := fun h => ne_of_lt hlt (π.injective h.symm)
    exact lt_of_le_of_ne hle hne
  have hge : ∀ k (hk : k < u), k ≤ (π ⟨0, by omega⟩).1 := by
    intro k hk
    -- Every `j ∈ {1, …, k}` maps to a strictly smaller value than `π 0`, and all `k + 1` values
    -- `π 0, …, π k` are pairwise distinct `≤ π 0`, so `(π 0).1 + 1 ≥ k + 1`!
    let S_vals : Finset ℕ := (Finset.range (k + 1)).image fun j =>
      if hj : j < u then (π ⟨j, hj⟩).1 else 0
    have hsub : S_vals ⊆ Finset.range ((π ⟨0, by omega⟩).1 + 1) := by
      intro x hx
      obtain ⟨j, hjr, rfl⟩ := Finset.mem_image.mp hx
      have hj_lt : j < u := by rw [Finset.mem_range] at hjr; omega
      simp only [hj_lt, ↓reduceDIte, Finset.mem_range]
      by_cases hj0 : j = 0
      · subst hj0; omega
      · have := hanti ⟨0, by omega⟩ ⟨j, hj_lt⟩ (Fin.mk_lt_mk.mpr (by omega))
        exact Nat.lt_succ_of_lt this
    have hcard_eq : S_vals.card = k + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have h1 : j₁ < u := by omega
      have h2 : j₂ < u := by omega
      simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Fin.val (π.injective (Fin.ext heq))
    have hle := Finset.card_le_card hsub
    rw [hcard_eq, Finset.card_range] at hle
    omega
  have hlast := hge (u - 1) (by omega)
  have hlt := (π ⟨0, by omega⟩).2
  exact hcr (Fin.ext (by dsimp only; omega))

end

/-! ## 3. Lemma 10.8 (`lem:disk-split`) witness structures and interface -/

@[expose] public section

/-- A red–blue cross witness in a parent banked cylinder `cyl` (Lemma 10.8):
two vertex-disjoint proper red–blue paths crossing each other, avoiding the continuing child and
its continuations, meeting `S.sites` only at their four ends, and agreeing with their four parent
radial paths on `O_{t-2}` (0-indexed for 1-indexed `O_{t-1}`). -/
structure CrossWitness (S : Society) {t : ℕ} (cyl : BankedCylinder S t) where
  P₁ : Path
  P₂ : Path
  r₁ : Fin (t / 2)
  r₂ : Fin (t / 2)
  b₁ : Fin (t / 2)
  b₂ : Fin (t / 2)
  hr_ne : r₁ ≠ r₂
  hb_ne : b₁ ≠ b₂
  hP₁ : P₁.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  hP₂ : P₂.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  hP₁_ends : P₁.first = (cyl.red r₁).first ∧ P₁.last = (cyl.blue b₁).first
  hP₂_ends : P₂.first = (cyl.red r₂).first ∧ P₂.last = (cyl.blue b₂).first
  hP₁_proper : ∀ v ∈ P₁.inner, v ∉ S.sites
  hP₂_proper : ∀ v ∈ P₂.inner, v ∉ S.sites
  hdisj : Disjoint {v | v ∈ P₁.verts} {v | v ∈ P₂.verts}
  hcross : Crosses S.sites P₁.first P₁.last P₂.first P₂.last
  hcot : ∀ ht2 : 2 ≤ t, IsCoterminal [P₁, P₂] [cyl.red r₁, cyl.blue b₁, cyl.red r₂, cyl.blue b₂]
    (cyl.outerAt ⟨t - 2, by omega⟩)

/-- A fan witness in a parent banked cylinder `cyl` (Lemma 10.8):
* `x` pairwise vertex-disjoint planar red–blue paths separating the two gaps (with `2 ∣ x`),
* a source set `srcSet`, connected by its edges `srcEdges`, containing a blue end
  `(cyl.blue blueIdx).first` on the discarded side and meeting `S.sites` only at that blue end,
* `k = 2B - 1` pairwise vertex-disjoint simple tails outside `srcSet`, attached to `srcSet` by
  original edges, ending at red society vertices on the continuing side,
* a boundary-break predicate `onDiscarded : ℕ → Prop` separating the discarded gap and first `x/2`
  paths from the last `x/2` paths and continuing gap,
* all paths missing `srcSet`, the attachment edges, and the tails, and the whole union agreeing
  with its selected parent radial paths on `O_{t-2}`. -/
structure FanWitness (S : Society) {t : ℕ} (cyl : BankedCylinder S t) (B x : ℕ) where
  hx_even : 2 ∣ x
  rails : Fin x → Path
  railRed : Fin x → Fin (t / 2)
  railBlue : Fin x → Fin (t / 2)
  hrail_path : ∀ i : Fin x, (rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  hrail_ends : ∀ i : Fin x,
    (rails i).first = (cyl.blue (railBlue i)).first ∧
    (rails i).last = (cyl.red (railRed i)).first
  hrail_proper : ∀ i : Fin x, ∀ v ∈ (rails i).inner, v ∉ S.sites
  hrail_disj : ∀ i₁ i₂ : Fin x, i₁ ≠ i₂ →
    Disjoint {v | v ∈ (rails i₁).verts} {v | v ∈ (rails i₂).verts}
  srcSet : Finset ℕ
  /-- The edges of the connected set. The set agrees with its blue radial path outside the last
  cycles in these edges only: an edge of `S` between two vertices of the blue radial path need not
  be a radial path edge. -/
  srcEdges : Set ℕ
  blueIdx : Fin (t / 2)
  hsrc_sub : ∀ v ∈ srcSet, v < S.graph.n
  hsrcE : ∀ e ∈ srcEdges, ∃ h : e < S.graph.m,
    (S.graph.edge ⟨e, h⟩).1 ∈ srcSet ∧ (S.graph.edge ⟨e, h⟩).2 ∈ srcSet
  /-- The set is connected by its edges: a path of `S` with vertices in `srcSet` and edges in
  `srcEdges` joins any two of its vertices. -/
  hsrc_conn : ∀ u ∈ srcSet, ∀ v ∈ srcSet, ∃ P : Path,
    P.IsPathIn S.graph {w | w ∈ srcSet} srcEdges ∧ P.first = u ∧ P.last = v
  hblue_mem : (cyl.blue blueIdx).first ∈ srcSet
  hsrc_sites : ∀ v ∈ srcSet, v ∈ S.sites → v = (cyl.blue blueIdx).first
  hsrc_off_rails : ∀ i : Fin x, ∀ v ∈ (rails i).verts, v ∉ srcSet
  tails : Fin (2 * B - 1) → Path
  tailRed : Fin (2 * B - 1) → Fin (t / 2)
  attach : Fin (2 * B - 1) → ℕ
  htail_path : ∀ j : Fin (2 * B - 1),
    (tails j).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  htail_end : ∀ j : Fin (2 * B - 1), (tails j).last = (cyl.red (tailRed j)).first
  htail_sites : ∀ j : Fin (2 * B - 1), ∀ v ∈ (tails j).verts,
    v ∈ S.sites → v = (tails j).last
  htail_disj : ∀ j₁ j₂ : Fin (2 * B - 1), j₁ ≠ j₂ →
    Disjoint {v | v ∈ (tails j₁).verts} {v | v ∈ (tails j₂).verts}
  htail_off_src : ∀ j : Fin (2 * B - 1), ∀ v ∈ (tails j).verts, v ∉ srcSet
  htail_off_rails : ∀ i : Fin x, ∀ j : Fin (2 * B - 1),
    Disjoint {v | v ∈ (rails i).verts} {v | v ∈ (tails j).verts}
  hattach : ∀ j : Fin (2 * B - 1), ∃ h : attach j < S.graph.m, ∃ a ∈ srcSet,
    Joins (S.graph.edge ⟨attach j, h⟩) a (tails j).first
  /-- Break predicate on `S.sites`: true on the discarded side of the middle break, false on the
  continuing side. -/
  onDiscarded : ℕ → Prop
  hblue_disc : onDiscarded (cyl.blue blueIdx).first
  htail_cont : ∀ j : Fin (2 * B - 1), ¬ onDiscarded (cyl.red (tailRed j)).first
  hrail_red_disc : ∀ i : Fin x, onDiscarded (cyl.red (railRed i)).first ↔ i.1 < x / 2
  /-- Crossing separation across the middle break:
  1. If a blue society vertex is on the discarded side outside the path span (e.g. `blueIdx`) and a
     red society vertex is on the continuing side (`¬ onDiscarded r`), every path in the first half
     (`i < x / 2`) crosses `(b, r)`.
  2. If a blue society vertex is on the continuing side outside the path span and a red society
     vertex is on the discarded side (`onDiscarded r`), every path in the second half (`x / 2 ≤ i`)
     crosses `(b, r)`.
     -/
  hcross_disc_blue : ∀ (r_idx : Fin (t / 2)), ¬ onDiscarded (cyl.red r_idx).first →
    ∀ i : Fin x, i.1 < x / 2 →
      Crosses S.sites (cyl.blue blueIdx).first (cyl.red r_idx).first
        (rails i).first (rails i).last
  hcross_cont_blue : ∀ (b_idx r_idx : Fin (t / 2)),
    ¬ onDiscarded (cyl.blue b_idx).first →
    (∀ i : Fin x, b_idx ≠ railBlue i) →
    onDiscarded (cyl.red r_idx).first →
    ∀ i : Fin x, x / 2 ≤ i.1 →
      Crosses S.sites (cyl.blue b_idx).first (cyl.red r_idx).first
        (rails i).first (rails i).last
  /-- The union of `rails`, `srcSet` with `srcEdges`, `attach`, and `tails` agrees with its
  selected original radial paths on `O_{t-2}`. -/
  usedRays : Finset (Fin t)
  hused_blue : ⟨t / 2 + blueIdx.1, by have := cyl.ht_even; omega⟩ ∈ usedRays
  hused_tail : ∀ j : Fin (2 * B - 1), ⟨(tailRed j).1, by have := cyl.ht_even; omega⟩ ∈ usedRays
  hused_rail_r : ∀ i : Fin x, ⟨(railRed i).1, by have := cyl.ht_even; omega⟩ ∈ usedRays
  hused_rail_b : ∀ i : Fin x, ⟨t / 2 + (railBlue i).1, by have := cyl.ht_even; omega⟩ ∈ usedRays
  hunion_agree : ∀ ht2 : 2 ≤ t,
    let H_fan : Subgraph :=
      { verts := {v | v ∈ srcSet ∨ (∃ i : Fin x, v ∈ (rails i).verts) ∨
          (∃ j : Fin (2 * B - 1), v ∈ (tails j).verts)}
        edges := {e | ∃ _h : e < S.graph.m,
          e ∈ srcEdges ∨
          (∃ i : Fin x, e ∈ (rails i).edges) ∨
          (∃ j : Fin (2 * B - 1), e ∈ (tails j).edges) ∨
          (∃ j : Fin (2 * B - 1), e = attach j)} }
    H_fan.AgreesOn (unionPaths (usedRays.toList.map cyl.allRadials))
      (cyl.outerAt ⟨t - 2, by omega⟩)

/-- Continuation-support and disjointness-preserving witness-lifting property for one child
`(Sc, cylc)` of a Lemma 10.8 disk split of `(S, cyl)` (`t = m * x`, `2 ≤ t`, `1 ≤ x`, `2 ∣ x`,
`2 ∣ t`), formalizing the joint leg extension of Lemma 10.8. -/
def DiskSplitChildWitness {S Sc : Society} {t x B : ℕ}
    (ht2 : 2 ≤ t) (hx1 : 1 ≤ x)
    (cyl : BankedCylinder S t) (cylc : BankedCylinder Sc x)
    (rMap bMap : Fin (x / 2) → Fin (t / 2)) : Prop :=
  let allMap : Fin x → Fin t := fun idx =>
    if h : idx.1 < x / 2 then ⟨(rMap ⟨idx.1, h⟩).1, by have := cyl.ht_even; omega⟩
    else ⟨t / 2 + (bMap ⟨idx.1 - x / 2, by have := cylc.ht_even; omega⟩).1,
      by have := cyl.ht_even; omega⟩
  ∃ (contV : Set ℕ) (liftV : Set ℕ → Set ℕ),
    (∀ A, liftV A ⊆ contV) ∧
    (∀ A B, A ⊆ B → liftV A ⊆ liftV B) ∧
    (∀ A B, Disjoint A B → Disjoint (liftV A) (liftV B)) ∧
    -- Any proper transaction in child `Sc` following `sel` radial paths on `O_{x-1}` lifts into
    -- `liftV` following `allMap ∘ sel` on `O_{t-2}`, preserving crossings!
    (∀ (q : ℕ) (Q₁ Q₂ : Fin q → Path) (sel : Fin (4 * q) → Fin x),
      Function.Injective sel →
      (Transaction.mk (List.ofFn Q₁ ++ List.ofFn Q₂)).IsTransaction Sc →
      (∀ j : Fin q, Crosses Sc.sites (Q₁ j).first (Q₁ j).last (Q₂ j).first (Q₂ j).last) →
      IsCoterminal (List.ofFn Q₁ ++ List.ofFn Q₂)
        (List.ofFn fun i : Fin (4 * q) => cylc.allRadials (sel i))
        (cylc.outerAt ⟨x - 1, by omega⟩) →
      ∃ (Q₁' Q₂' : Fin q → Path),
        (Transaction.mk (List.ofFn Q₁' ++ List.ofFn Q₂')).IsTransaction S ∧
        (∀ j : Fin q, {v | v ∈ (Q₁' j).verts} ⊆ liftV {v | v ∈ (Q₁ j).verts} ∧
          {v | v ∈ (Q₂' j).verts} ⊆ liftV {v | v ∈ (Q₂ j).verts}) ∧
        (∀ j : Fin q, Crosses S.sites (Q₁' j).first (Q₁' j).last (Q₂' j).first (Q₂' j).last) ∧
        IsCoterminal (List.ofFn Q₁' ++ List.ofFn Q₂')
          (List.ofFn fun i : Fin (4 * q) => cyl.allRadials (allMap (sel i)))
          (cyl.outerAt ⟨t - 2, by omega⟩)) ∧
    -- Any single witness cross or fan in child `Sc` lifts into `liftV`:
    (∀ (cw : CrossWitness Sc cylc),
      ∃ cw' : CrossWitness S cyl,
        {v | v ∈ cw'.P₁.verts} ⊆ liftV {v | v ∈ cw.P₁.verts} ∧
        {v | v ∈ cw'.P₂.verts} ⊆ liftV {v | v ∈ cw.P₂.verts} ∧
        cw'.r₁ = rMap cw.r₁ ∧ cw'.r₂ = rMap cw.r₂ ∧
        cw'.b₁ = bMap cw.b₁ ∧ cw'.b₂ = bMap cw.b₂) ∧
    (∀ {x' : ℕ} (fw : FanWitness Sc cylc B x'),
      ∃ fw' : FanWitness S cyl B x',
        (∀ i, {v | v ∈ (fw'.rails i).verts} ⊆ liftV {v | v ∈ (fw.rails i).verts} ∧
              fw'.railRed i = rMap (fw.railRed i) ∧ fw'.railBlue i = bMap (fw.railBlue i)) ∧
        (fw'.srcSet : Set ℕ) ⊆ liftV (fw.srcSet : Set ℕ) ∧
        fw'.blueIdx = bMap fw.blueIdx ∧
        (∀ j, {v | v ∈ (fw'.tails j).verts} ⊆ liftV {v | v ∈ (fw.tails j).verts} ∧
              fw'.tailRed j = rMap (fw.tailRed j)) ∧
        (∀ idx : Fin (x / 2), fw'.onDiscarded (cyl.red (rMap idx)).first ↔
          fw.onDiscarded (cylc.red idx).first) ∧
        (∀ idx : Fin (x / 2), fw'.onDiscarded (cyl.blue (bMap idx)).first ↔
          fw.onDiscarded (cylc.blue idx).first)) ∧
    -- Witness for child `Sc`: either an opposite cross or a fan missing `contV`!
    ((∃ cw : CrossWitness S cyl,
        Disjoint {v | v ∈ cw.P₁.verts} contV ∧
        Disjoint {v | v ∈ cw.P₂.verts} contV) ∨
     (∃ fw : FanWitness S cyl B x,
        (∀ i : Fin x, Disjoint {v | v ∈ (fw.rails i).verts} contV) ∧
        Disjoint (fw.srcSet : Set ℕ) contV ∧
        (∀ idx : Fin (x / 2), ¬ fw.onDiscarded (cyl.red (rMap idx)).first) ∧
        (∀ idx : Fin (x / 2), ¬ fw.onDiscarded (cyl.blue (bMap idx)).first) ∧
        (∀ idx : Fin (x / 2), ∀ i : Fin x, bMap idx ≠ fw.railBlue i) ∧
        (∀ idx : Fin (x / 2), ∀ i : Fin x, rMap idx ≠ fw.railRed i)))

/-- **Mathematical interface of Lemma 10.8 (`lem:disk-split`):**
Given `p ≥ 5, B ≥ 2`, a computable multiple `m p B` of `32` with `m ≥ max {128, p, 2(k^2 + B)}`
(`k = 2B - 1`), an even `x ≥ m`, `t = m * x`, `u = t / 32`, a `K_p`-minor-free banked cylinder
with no `B` disjoint crossing pairs outside cycle `t`, and a crooked `u`-transaction on the
restricted radial paths (skip `x`, take `u` per boundary), produces:
* at most `m` nonsociety deletions `Z_del`,
* two disjoint child societies `S₁, S₂` embedded in `(V₁, E₁, Ω₁)` and `(V₂, E₂, Ω₂)` inside a
  `TwoHoleDisk`, each carrying an `x`-cycle banked cylinder,
* a joint extension lifting disjoint child subgraphs supported on `I(C_{x-1}) ∪ C_{x-1}` plus
  selected prefixes back to `S` while agreeing on `O_{t-2}` and preserving red–blue order, and
* for each child `c ∈ {1, 2}`, either an opposite `CrossWitness` or a `FanWitness` disjoint from
  child `c` and its continuations (and placing child `c`'s mapped boundary society vertices on its
  continuing side outside its path span). -/
structure DiskSplitHyp where
  m : ℕ → ℕ → ℕ
  hm_comp : Computable₂ m
  hm_div32 : ∀ p B, 5 ≤ p → 2 ≤ B → 32 ∣ m p B
  hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B →
    max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ m p B
  split : ∀ {p B x : ℕ} (hp : 5 ≤ p) (hB : 2 ≤ B)
    (_hx_even : 2 ∣ x) (hx_ge : m p B ≤ x)
    {S : Society},
    S.IsValid →
    ¬ (completeGraph p).HasMinor S.graph →
    ∀ (cyl : BankedCylinder S (m p B * x)),
    ¬ HasDisjointCrossingPairs S cyl.allRadials
      (cyl.outerAt ⟨m p B * x - 1, by
        have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
        have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
        omega⟩) B →
    ∀ (Q : Transaction) (π : Equiv.Perm (Fin (m p B * x / 32))),
    let u := m p B * x / 32
    Q.IsTransaction S → Q.IsCrooked S.sites → Q.paths.length = u →
    π ⟨0, by
        have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
        have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
        omega⟩ ≠
      ⟨u - 1, by
        have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
        have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
        omega⟩ →
    (Q.paths.map fun P => (P.first, P.last)) =
      bijectionPairs
        (fun i : Fin u => (cyl.red ⟨x + i.1, by
          have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
          have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
          omega⟩).first)
        (fun j : Fin u => (cyl.blue ⟨x + j.1, by
          have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
          have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
          omega⟩).first) π →
    IsCoterminal Q.paths
      (List.ofFn (fun i : Fin u => cyl.red ⟨x + i.1, by
          have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
          have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
          omega⟩) ++
       List.ofFn (fun j : Fin u => cyl.blue ⟨x + j.1, by
          have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
          have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
          omega⟩))
      (cyl.outerAt ⟨6 * u + 12, by
          have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
          have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
          omega⟩) →
    ∃ (Z_del : Finset ℕ)
      (S₁ S₂ : Society) (V₁ E₁ V₂ E₂ : Set ℕ) (Ω₁ Ω₂ : List ℕ)
      (_emb₁ : SocietyEmbed S₁ S.graph V₁ E₁ Ω₁)
      (_emb₂ : SocietyEmbed S₂ S.graph V₂ E₂ Ω₂)
      (_D : TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂)
      (cyl₁ : BankedCylinder S₁ x) (cyl₂ : BankedCylinder S₂ x),
      Z_del.card ≤ m p B ∧
      (∀ z ∈ Z_del, z < S.graph.n ∧ z ∉ S.sites) ∧
      S₁.IsValid ∧ S₂.IsValid ∧
      (∃ (redMap₁ blueMap₁ : Fin (x / 2) → Fin (m p B * x / 2))
         (redMap₂ blueMap₂ : Fin (x / 2) → Fin (m p B * x / 2)),
        Function.Injective redMap₁ ∧ Function.Injective blueMap₁ ∧
        Function.Injective redMap₂ ∧ Function.Injective blueMap₂ ∧
        DiskSplitChildWitness (B := B) (by
            have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
            have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
            omega)
          (by have := hm_ge p B hp hB; omega) cyl cyl₁ redMap₁ blueMap₁ ∧
        DiskSplitChildWitness (B := B) (by
            have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
            have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
            omega)
          (by have := hm_ge p B hp hB; omega) cyl cyl₂ redMap₂ blueMap₂)

end

end MinorDecomp
