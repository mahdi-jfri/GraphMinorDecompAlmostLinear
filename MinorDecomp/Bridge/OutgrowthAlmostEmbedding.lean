module

public import MinorDecomp.Statement.Surface
public import GraphMinor.GM16.Defs
public import GraphMinor.Surface.NormalWord
import MinorDecomp.Bridge.DissectionMap
import MinorDecomp.Bridge.BoundaryCycle
import MinorDecomp.Maps.BaseContract
import MinorDecomp.Maps.Surfaces
import GraphMinor.GM19.FeatureDissect
import GraphMinor.Surface.RemoveDiscs
import GraphMinor.Surface.Triangulate
import GraphMinor.Surface.TriPath
import GraphMinor.Surface.EdgeLens
import GraphMinor.Surface.DrawCarry
import GraphMinor.Surface.SurfacePull
import GraphMinor.Surface.CutGraph
import MinorDecomp.Wram.FastArithHook

/-!
# Bridge from `GraphMinor.GM16.IsOutgrowthByRings` to `MinorDecomp.AlmostEmbedding`

This file constructs a literal `MinorDecomp.AlmostEmbedding` (with `AlmostEmbedding.IsAlmostEmbedding`)
for the simple shadow of any finite graph `H : _root_.Graph ℕ β` satisfying
`GraphMinor.GM16.IsOutgrowthByRings (SurfaceModel a b 0) H d r`.

Pipeline:
1. Pull `IsOutgrowthByRings` back along `Iso H G'` so `G₀ ≤ H` and `G_ring i ≤ H` directly on `H`.
2. Handle the degenerate case (`k = 0` and no non-loop edges in `G₀`) via `Map.sphere` plus
   `BaseMap.exists_addLabeledLeaves`.
3. In the general case, remove the open interiors of the pairwise disjoint closed discs `Δ i` from
   `S := SurfaceModel a b 0`, subdivide each `discBd (Δ i)` via `exists_boundaryCycleData`, extend
   with one simple edge per adjacent pair of `G₀`, dissect `S` and pull back to `↥X`, halve edges
   (`IsDissection.trim` + `IsDissection.exists_halves`) to obtain a simple dissection of `↥X` with
   boundary multiplicity `≤ 1`, and cap with `Set.range Δ` to obtain a simple dissection of `S`.
4. Convert the capped dissection to a closed combinatorial map via `exists_dissectionMapData`
   (`DissectionMap.lean`), preserving Euler characteristic `2 - (2a + b)` and vortex vertex order
   (`DissectionMapData.appearsAround_of_oArc`).
5. Subdivide each base edge into an ordered edge chain (`exists_ordered_edge_chain`), contract all
   internal edges and mark the base edges real (`NodeMap.contractDisjointPaths`), attach isolated
   base vertices (`BaseMap.exists_addLabeledLeaves`), and package each `r`-ring as a `Vortex`.
-/

namespace MinorDecomp

open Set Topology GraphMinor GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM14 GraphMinor.GM16
open scoped symmDiff _root_.Graph

local notation "𝕀" => unitInterval

/-! ## 1. Simple shadow of a `Graph ℕ β` -/

@[expose] public section

/-- The simple shadow of a multigraph `H : _root_.Graph ℕ β` on vertex type `ℕ`: two distinct
vertices are adjacent iff some edge of `H` links them. -/
def simpleShadow {β : Type} (H : _root_.Graph ℕ β) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ e, H.IsLink e u v
  symm := ⟨fun _ _ ⟨hne, e, he⟩ => ⟨hne.symm, e, he.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

end

/-! ## 2. Pulling `IsOutgrowthByRings` back along `Iso H G'` -/

private structure DirectOutgrowth (S : Type) [TopologicalSpace S] {β : Type} (H : _root_.Graph ℕ β)
    (d r : ℕ) where
  G₀ : _root_.Graph ℕ β
  k : ℕ
  Δ : Fin k → Set S
  G_ring : Fin k → _root_.Graph ℕ β
  t : Fin k → List ℕ
  ν : ℕ → S
  edgeOf : β → Set S
  hk : k ≤ d
  hG₀_le : G₀ ≤ H
  hRing_le : ∀ i, G_ring i ≤ H
  hV_eq : V(H) = V(G₀) ∪ ⋃ i, V(G_ring i)
  hE_eq : E(H) = E(G₀) ∪ ⋃ i, E(G_ring i)
  hν_inj : InjOn ν V(G₀)
  hedge_line : ∀ e ∈ E(G₀), ∀ u v : ℕ, G₀.IsLink e u v → u ≠ v →
    IsLineWithEnds (edgeOf e) (ν u) (ν v)
  hedge_disj : ∀ e ∈ E(G₀), ∀ f ∈ E(G₀), e ≠ f → edgeOf e ∩ edgeOf f ⊆ ν '' V(G₀)
  hedge_inc : ∀ e ∈ E(G₀), ∀ v ∈ V(G₀), ν v ∈ edgeOf e → G₀.Inc e v
  hΔ_disc : ∀ i, IsClosedDisc (Δ i)
  hΔ_disj : ∀ i j, i ≠ j → Disjoint (Δ i) (Δ j)
  hedge_Δ : ∀ i, ∀ e ∈ E(G₀), edgeOf e ∩ Δ i ⊆ ν '' V(G₀)
  hν_Δ : ∀ i, ∀ v ∈ V(G₀), ν v ∈ Δ i → ν v ∈ discBd (Δ i)
  ht_eq : ∀ i, {v ∈ V(G₀) | ν v ∈ discBd (Δ i)} = {v | v ∈ t i}
  hnat : ∀ i, ∃ Ω : CyclicPerm ℕ, Ω.bar = {v | v ∈ t i} ∧ Ω.IsClockwiseSeq (t i) ∧
    IsNaturalOrderFrom ν Ω (discBd (Δ i))
  hring : ∀ i, IsRRing (G_ring i) r (t i)
  hinter : ∀ i, V(G_ring i) ∩ V(G₀) = {v | v ∈ t i}
  hdisj_ring : ∀ i j, i ≠ j → Disjoint V(G_ring i) V(G_ring j)

private def pullSubgraph {β : Type} {H G' : _root_.Graph ℕ β} (iso : Iso H G')
    (K : _root_.Graph ℕ β) (hK : K ≤ G') : _root_.Graph ℕ β where
  vertexSet := {v : ℕ | ∃ hv : v ∈ V(H), (iso.vertexEquiv ⟨v, hv⟩).1 ∈ V(K)}
  edgeSet := {e : β | ∃ he : e ∈ E(H), (iso.edgeEquiv ⟨e, he⟩).1 ∈ E(K)}
  IsLink e u v := ∃ (he : e ∈ E(H)) (hu : u ∈ V(H)) (hv : v ∈ V(H)),
    K.IsLink (iso.edgeEquiv ⟨e, he⟩).1 (iso.vertexEquiv ⟨u, hu⟩).1 (iso.vertexEquiv ⟨v, hv⟩).1
  isLink_symm _ _ := ⟨fun _ _ ⟨he, hu, hv, h⟩ => ⟨he, hv, hu, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨he, hu, hv, h1⟩
    rcases h2 with ⟨_, hx, hy, h2⟩
    rcases K.eq_or_eq_of_isLink_of_isLink h1 h2 with h | h
    · left; exact congrArg Subtype.val (iso.vertexEquiv.injective (Subtype.ext h))
    · right; exact congrArg Subtype.val (iso.vertexEquiv.injective (Subtype.ext h))
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro ⟨he, heK⟩
      obtain ⟨x', y', hxy⟩ := (K.edge_mem_iff_exists_isLink _).mp heK
      have hx' : x' ∈ V(G') := hK.vertexSet_mono hxy.left_mem
      have hy' : y' ∈ V(G') := hK.vertexSet_mono hxy.right_mem
      let u := iso.vertexEquiv.symm ⟨x', hx'⟩
      let v := iso.vertexEquiv.symm ⟨y', hy'⟩
      refine ⟨u.1, v.1, he, u.2, v.2, ?_⟩
      simpa [u, v] using hxy
    · rintro ⟨u, v, he, hu, hv, hlink⟩
      exact ⟨he, hlink.edge_mem⟩
  left_mem_of_isLink _ _ _ := fun ⟨_, hu, _, h⟩ => ⟨hu, h.left_mem⟩

private theorem pullSubgraph_le {β : Type} {H G' : _root_.Graph ℕ β} (iso : Iso H G')
    (K : _root_.Graph ℕ β) (hK : K ≤ G') : pullSubgraph iso K hK ≤ H where
  vertexSet_mono := fun _ ⟨hv, _⟩ => hv
  isLink_mono := fun _ _ _ ⟨he, hu, hv, hlink⟩ =>
    (iso.isLink_iff ⟨_, he⟩ ⟨_, hu⟩ ⟨_, hv⟩).mpr (hK.isLink_mono hlink)

private theorem directOutgrowth_of_isOutgrowthByRings {S : Type} [TopologicalSpace S] [Nonempty S]
    {β : Type} {H : _root_.Graph ℕ β} (hVH : V(H).Finite) {d r : ℕ}
    (hout : IsOutgrowthByRings S H d r) : Nonempty (DirectOutgrowth S H d r) := by
  classical
  obtain ⟨G', G₀, ⟨iso⟩, k, Δ, G_ring, t, ν, edgeOf, hk, hG₀_le, hRing_le, hV_eq, hE_eq,
    hν_inj, hedge_line, _, hedge_disj, hedge_inc, hΔ_disc, hΔ_disj, hedge_Δ, hν_Δ, ht_eq,
    hnat, hring, hinter, _, hdisj_ring⟩ := hout
  let s₀ : S := Classical.arbitrary S
  let fV : ℕ → ℕ := fun v => if hv : v ∈ V(H) then (iso.vertexEquiv ⟨v, hv⟩).1 else 0
  let gV : ℕ → ℕ := fun v => if hv : v ∈ V(G') then (iso.vertexEquiv.symm ⟨v, hv⟩).1 else 0
  have hfV_mem : ∀ {v}, v ∈ V(H) → fV v ∈ V(G') := fun {v} hv => by
    simp only [fV, hv, ↓reduceDIte]; exact (iso.vertexEquiv ⟨v, hv⟩).2
  have hgV_mem : ∀ {v}, v ∈ V(G') → gV v ∈ V(H) := fun {v} hv => by
    simp only [gV, hv, ↓reduceDIte]; exact (iso.vertexEquiv.symm ⟨v, hv⟩).2
  have hgfV : ∀ {v}, v ∈ V(H) → gV (fV v) = v := fun {v} hv => by
    have hfv := hfV_mem hv
    simp only [gV, ↓reduceDIte, fV, hv]; simp
  have hfgV : ∀ {v}, v ∈ V(G') → fV (gV v) = v := fun {v} hv => by
    have hgv := hgV_mem hv
    simp only [fV, ↓reduceDIte, gV, hv]; simp
  have hfV_inj : InjOn fV V(H) := fun u hu v hv h => by
    rw [← hgfV hu, ← hgfV hv, h]
  have hgV_inj : InjOn gV V(G') := fun u hu v hv h => by
    rw [← hfgV hu, ← hfgV hv, h]
  let G₀_H := pullSubgraph iso G₀ hG₀_le
  let G_ring_H : Fin k → _root_.Graph ℕ β := fun i => pullSubgraph iso (G_ring i) (hRing_le i)
  let t_H : Fin k → List ℕ := fun i => (t i).map gV
  let ν_H : ℕ → S := fun v => if hv : v ∈ V(H) then ν (fV v) else s₀
  let edgeOf_H : β → Set S := fun e => if he : e ∈ E(H) then edgeOf (iso.edgeEquiv ⟨e, he⟩).1 else ∅
  have hVG₀_iff : ∀ v, v ∈ V(G₀_H) ↔ v ∈ V(H) ∧ fV v ∈ V(G₀) := fun v => by
    simp only [G₀_H, pullSubgraph, fV, mem_ofPred_eq]
    constructor
    · rintro ⟨hv, h⟩; exact ⟨hv, by simpa [hv] using h⟩
    · rintro ⟨hv, h⟩; exact ⟨hv, by simpa [hv] using h⟩
  have hVRing_iff : ∀ i v, v ∈ V(G_ring_H i) ↔ v ∈ V(H) ∧ fV v ∈ V(G_ring i) := fun i v => by
    simp only [G_ring_H, pullSubgraph, fV, mem_ofPred_eq]
    constructor
    · rintro ⟨hv, h⟩; exact ⟨hv, by simpa [hv] using h⟩
    · rintro ⟨hv, h⟩; exact ⟨hv, by simpa [hv] using h⟩
  have ht_sub_G' : ∀ i, ∀ x ∈ t i, x ∈ V(G') := fun i x hx =>
    hG₀_le.vertexSet_mono (show x ∈ V(G₀) from ((ht_eq i).symm ▸ hx : x ∈ {v ∈ V(G₀) | ν v ∈ discBd (Δ i)}).1)
  have hν_eq : ∀ {v}, v ∈ V(H) → ν_H v = ν (fV v) := fun {v} hv => by simp [ν_H, hv]
  have hν_img : ν_H '' V(G₀_H) = ν '' V(G₀) := by
    ext s
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hvH, hfv⟩ := (hVG₀_iff v).mp hv
      exact ⟨fV v, hfv, (hν_eq hvH).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ V(G') := hG₀_le.vertexSet_mono hx
      refine ⟨gV x, (hVG₀_iff _).mpr ⟨hgV_mem hx', by rwa [hfgV hx']⟩, ?_⟩
      rw [hν_eq (hgV_mem hx'), hfgV hx']
  refine ⟨{
    G₀ := G₀_H
    k := k
    Δ := Δ
    G_ring := G_ring_H
    t := t_H
    ν := ν_H
    edgeOf := edgeOf_H
    hk := hk
    hG₀_le := pullSubgraph_le iso G₀ hG₀_le
    hRing_le := fun i => pullSubgraph_le iso (G_ring i) (hRing_le i)
    hV_eq := by
      ext v
      constructor
      · intro hv
        have hfv : fV v ∈ V(G') := hfV_mem hv
        rw [hV_eq] at hfv
        rcases hfv with h0 | h1
        · exact Or.inl ((hVG₀_iff v).mpr ⟨hv, h0⟩)
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h1
          exact Or.inr (mem_iUnion.mpr ⟨i, (hVRing_iff i v).mpr ⟨hv, hi⟩⟩)
      · rintro (h0 | h1)
        · exact ((hVG₀_iff v).mp h0).1
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h1
          exact ((hVRing_iff i v).mp hi).1
    hE_eq := by
      ext e
      constructor
      · intro he
        have hfe : (iso.edgeEquiv ⟨e, he⟩).1 ∈ E(G₀) ∪ ⋃ i, E(G_ring i) :=
          hE_eq ▸ (iso.edgeEquiv ⟨e, he⟩).2
        rcases hfe with h0 | h1
        · exact Or.inl ⟨he, h0⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h1
          exact Or.inr (mem_iUnion.mpr ⟨i, he, hi⟩)
      · rintro (⟨he, _⟩ | h1)
        · exact he
        · obtain ⟨i, he, _⟩ := mem_iUnion.mp h1
          exact he
    hν_inj := fun u hu v hv heq => by
      obtain ⟨huH, hfu⟩ := (hVG₀_iff u).mp hu
      obtain ⟨hvH, hfv⟩ := (hVG₀_iff v).mp hv
      rw [hν_eq huH, hν_eq hvH] at heq
      exact hfV_inj huH hvH (hν_inj hfu hfv heq)
    hedge_line := fun e he u v hlink huv => by
      rcases hlink with ⟨heH, huH, hvH, hlink'⟩
      have hne' : (iso.vertexEquiv ⟨u, huH⟩).1 ≠ (iso.vertexEquiv ⟨v, hvH⟩).1 := fun h =>
        huv (congrArg Subtype.val (iso.vertexEquiv.injective (Subtype.ext h)))
      have hline := hedge_line _ he.2 _ _ hlink' hne'
      simp only [edgeOf_H, heH, ↓reduceDIte, hν_eq huH, hν_eq hvH]
      simpa [fV, huH, hvH] using hline
    hedge_disj := fun e he f hf hef => by
      have hne' : (iso.edgeEquiv ⟨e, he.1⟩).1 ≠ (iso.edgeEquiv ⟨f, hf.1⟩).1 := fun h =>
        hef (congrArg Subtype.val (iso.edgeEquiv.injective (Subtype.ext h)))
      simp only [edgeOf_H, he.1, hf.1, ↓reduceDIte, hν_img]
      exact hedge_disj _ he.2 _ hf.2 hne'
    hedge_inc := fun e he v hv hmem => by
      obtain ⟨hvH, hfv⟩ := (hVG₀_iff v).mp hv
      simp only [edgeOf_H, he.1, ↓reduceDIte, hν_eq hvH] at hmem
      obtain ⟨w', hw'⟩ := hedge_inc _ he.2 _ hfv hmem
      have hw'G : w' ∈ V(G') := hG₀_le.vertexSet_mono hw'.right_mem
      have hgw' : (iso.vertexEquiv ⟨gV w', hgV_mem hw'G⟩).1 = w' := by
        simpa [fV, hgV_mem hw'G] using hfgV hw'G
      refine ⟨gV w', he.1, hvH, hgV_mem hw'G, ?_⟩
      simpa [fV, hvH, hgw'] using hw'
    hΔ_disc := hΔ_disc
    hΔ_disj := hΔ_disj
    hedge_Δ := fun i e he => by
      simp only [edgeOf_H, he.1, ↓reduceDIte, hν_img]
      exact hedge_Δ i _ he.2
    hν_Δ := fun i v hv hmem => by
      obtain ⟨hvH, hfv⟩ := (hVG₀_iff v).mp hv
      rw [hν_eq hvH] at hmem ⊢
      exact hν_Δ i _ hfv hmem
    ht_eq := fun i => by
      ext v
      simp only [mem_ofPred_eq, t_H, List.mem_map]
      constructor
      · rintro ⟨hv, hbd⟩
        obtain ⟨hvH, hfv⟩ := (hVG₀_iff v).mp hv
        rw [hν_eq hvH] at hbd
        have hmem : fV v ∈ t i := (ht_eq i).subset ⟨hfv, hbd⟩
        exact ⟨fV v, hmem, hgfV hvH⟩
      · rintro ⟨x, hx, rfl⟩
        have hx' := ht_sub_G' i x hx
        have hmem : x ∈ {w ∈ V(G₀) | ν w ∈ discBd (Δ i)} := (ht_eq i).symm.subset hx
        refine ⟨(hVG₀_iff _).mpr ⟨hgV_mem hx', by rw [hfgV hx']; exact hmem.1⟩, ?_⟩
        rw [hν_eq (hgV_mem hx'), hfgV hx']
        exact hmem.2
    hnat := fun i => by
      obtain ⟨Ω, hbar, hcw, hO, φ, hag⟩ := hnat i
      have ht_nodup : (t i).Nodup := (hring i).1
      have htH_nodup : (t_H i).Nodup :=
        ht_nodup.map_on (fun x hx y hy h => hgV_inj (ht_sub_G' i x hx) (ht_sub_G' i y hy) h)
      let Ω_H : CyclicPerm ℕ := sitesToCyclicPerm (t_H i) htH_nodup
      have hbar_eq : Ω_H.bar = {v | v ∈ t_H i} := sitesToCyclicPerm_bar (t_H i) htH_nodup
      have hcw_H : Ω_H.IsClockwiseSeq (t_H i) := by
        by_cases hne : t_H i = []
        · rw [hne]; exact ⟨List.nodup_nil, by simp, fun _ h => by simp at h⟩
        · have horb := sitesToCyclicPerm_isOrbitList htH_nodup hne
          refine ⟨horb.1, fun v hv => by rw [← horb.2.2.1]; exact hv, fun idx hidx => ?_⟩
          refine ⟨1, le_rfl, by simpa using horb.2.2.2 idx hidx, List.getElem_mem _,
            fun m hm1 hm2 => by wr_omega⟩
      have hag_H : AgreesWithOArcHomeo ν_H Ω_H (discBd (Δ i)) φ := by
        refine ⟨fun v hv => ?_, fun v₁ v₂ v₃ hcw3 => ?_⟩
        · rw [hbar_eq] at hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
          have hx' := ht_sub_G' i x hx
          rw [hν_eq (hgV_mem hx'), hfgV hx']
          exact hag.1 x (by rw [hbar]; exact hx)
        · have hv1 : v₁ ∈ t_H i := by
            have := hcw3.2.1 v₁ (by simp); rw [hbar_eq] at this; exact this
          have hv2 : v₂ ∈ t_H i := by
            have := hcw3.2.1 v₂ (by simp); rw [hbar_eq] at this; exact this
          have hv3 : v₃ ∈ t_H i := by
            have := hcw3.2.1 v₃ (by simp); rw [hbar_eq] at this; exact this
          have hne : t_H i ≠ [] := List.ne_nil_of_mem hv1
          have horb := sitesToCyclicPerm_isOrbitList htH_nodup hne
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv1
          obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hv2
          obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hv3
          have hlen : (t_H i).length = (t i).length := List.length_map gV
          have hnd3 : [(t_H i)[a], (t_H i)[b], (t_H i)[c]].Nodup := hcw3.1
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3
          have h12 : a ≠ b := fun h => hnd3.1.1 (by simp [h])
          have h13 : a ≠ c := fun h => hnd3.1.2 (by simp [h])
          have h23 : b ≠ c := fun h => hnd3.2.1 (by simp [h])
          -- Show `Ω.IsClockwise3 (t i)[a] (t i)[b] (t i)[c]`!
          have hcw3_orig : Ω.IsClockwise3 ((t i)[a]'(hlen ▸ ha)) ((t i)[b]'(hlen ▸ hb)) ((t i)[c]'(hlen ▸ hc)) := by
            have hcw_t : ∀ p q r (hp : p < (t i).length) (hq : q < (t i).length) (hr : r < (t i).length),
                p < q → q < r → Ω.IsClockwise3 ((t i)[p]'hp) ((t i)[q]'hq) ((t i)[r]'hr) := by
              intro p q r hp hq hr hpq hqr
              refine CyclicPerm.IsClockwiseSeq.of_isBoundedSubseq hcw (lo := 0) (hi := (t i).length)
                ⟨Nat.zero_le _, fun k => match k with | 0 => p | 1 => q | _ => r, ?_, ?_⟩
              · intro k hk
                have hk' : k < 3 := by simpa using hk
                rcases k with _ | _ | k
                · exact ⟨hp, Nat.zero_le _, hp, rfl⟩
                · exact ⟨hq, Nat.zero_le _, hq, rfl⟩
                · rcases k with _ | k
                  · exact ⟨hr, Nat.zero_le _, hr, rfl⟩
                  · wr_omega
              · intro x y hxy hy
                have hy' : y < 3 := by simpa using hy
                rcases x with _ | _ | x <;> rcases y with _ | _ | y
                · wr_omega
                · exact hpq
                · rcases y with _ | y
                  · exact lt_trans hpq hqr
                  · wr_omega
                · wr_omega
                · wr_omega
                · rcases y with _ | y
                  · exact hqr
                  · wr_omega
                · wr_omega
                · wr_omega
                · wr_omega
            -- Compare cyclic order of `(a, b, c)`!
            have hbad : ∀ p q r (hp : p < (t_H i).length) (hq : q < (t_H i).length) (hr : r < (t_H i).length),
                p < q → q < r → ¬ Ω_H.IsClockwise3 ((t_H i)[p]'hp) ((t_H i)[r]'hr) ((t_H i)[q]'hq) := by
              intro p q r hp hq hr hpq hqr hcontra
              have hgood := isClockwise3_of_isOrbitList horb hpq hqr hr
              have hnd' : [(t_H i)[p], (t_H i)[q], (t_H i)[r]].Nodup := hgood.1
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
              rcases Ω_H.isClockwise3_trichotomy
                  (hgood.2.1 _ (by simp)) (hgood.2.1 _ (by simp)) (hgood.2.1 _ (by simp))
                  hnd'.1.1 hnd'.1.2 hnd'.2.1 with ⟨_, hno⟩ | ⟨_, hno⟩
              · exact hno hcontra
              · exact hno hgood
            rcases lt_or_gt_of_ne h12 with hab | hba
            · rcases lt_or_gt_of_ne h23 with hbc | hcb
              · exact hcw_t a b c _ _ _ hab hbc
              · rcases lt_or_gt_of_ne h13 with hac | hca
                · exact absurd hcw3 (hbad a c b ha hc hb hac hcb)
                · exact Ω.isClockwise3_rotate (hcw_t c a b _ _ _ hca hab)
            · rcases lt_or_gt_of_ne h13 with hac | hca
              · exact absurd (Ω_H.isClockwise3_rotate hcw3) (hbad b a c hb ha hc hba hac)
              · rcases lt_or_gt_of_ne h23 with hbc | hcb
                · exact Ω.isClockwise3_rotate (Ω.isClockwise3_rotate (hcw_t b c a _ _ _ hbc hca))
                · exact absurd (Ω_H.isClockwise3_rotate (Ω_H.isClockwise3_rotate hcw3))
                    (hbad c b a hc hb ha hcb hba)
          obtain ⟨s₁, s₂, s₃, h1, h2, h3, hs1, hs2, hs3⟩ := hag.2 _ _ _ hcw3_orig
          refine ⟨s₁, s₂, s₃, h1, h2, h3, ?_, ?_, ?_⟩
          · rw [hs1, List.getElem_map, hν_eq (hgV_mem (ht_sub_G' i _ (List.getElem_mem _))),
              hfgV (ht_sub_G' i _ (List.getElem_mem _))]
          · rw [hs2, List.getElem_map, hν_eq (hgV_mem (ht_sub_G' i _ (List.getElem_mem _))),
              hfgV (ht_sub_G' i _ (List.getElem_mem _))]
          · rw [hs3, List.getElem_map, hν_eq (hgV_mem (ht_sub_G' i _ (List.getElem_mem _))),
              hfgV (ht_sub_G' i _ (List.getElem_mem _))]
      exact ⟨Ω_H, hbar_eq, hcw_H, hO, φ, hag_H⟩
    hring := fun i => by
      obtain ⟨ht_nodup, ht_sub, X, hX_sub, hX_cov, hX_edge, hX_site, hX_int, hX_card⟩ := hring i
      have htH_nodup : (t_H i).Nodup :=
        ht_nodup.map_on (fun x hx y hy h => hgV_inj (ht_sub_G' i x hx) (ht_sub_G' i y hy) h)
      have hlen : (t_H i).length = (t i).length := List.length_map gV
      let X_H : Fin (t_H i).length → Set ℕ := fun j =>
        gV '' (X ⟨j.1, hlen ▸ j.2⟩)
      have hX_sub_G' : ∀ j : Fin (t i).length, X j ⊆ V(G') := fun j x hx =>
        (hRing_le i).vertexSet_mono (hX_sub j hx)
      refine ⟨htH_nodup, ?_, X_H, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        have hx' := ht_sub_G' i x hx
        exact (hVRing_iff i _).mpr ⟨hgV_mem hx', by rw [hfgV hx']; exact ht_sub x hx⟩
      · intro j v hv
        obtain ⟨x, hx, rfl⟩ := hv
        have hx' := hX_sub_G' ⟨j.1, hlen ▸ j.2⟩ hx
        exact (hVRing_iff i _).mpr ⟨hgV_mem hx', by rw [hfgV hx']; exact hX_sub _ hx⟩
      · ext v
        simp only [mem_iUnion, X_H, mem_image]
        constructor
        · rintro ⟨j, x, hx, rfl⟩
          have hx' := hX_sub_G' ⟨j.1, hlen ▸ j.2⟩ hx
          exact (hVRing_iff i _).mpr ⟨hgV_mem hx', by rw [hfgV hx']; exact hX_sub _ hx⟩
        · intro hv
          obtain ⟨hvH, hfv⟩ := (hVRing_iff i v).mp hv
          rw [← hX_cov] at hfv
          obtain ⟨j, hj⟩ := mem_iUnion.mp hfv
          exact ⟨⟨j.1, hlen.symm ▸ j.2⟩, fV v, hj, hgfV hvH⟩
      · intro e he
        obtain ⟨j, hj⟩ := hX_edge _ he.2
        refine ⟨⟨j.1, hlen.symm ▸ j.2⟩, fun v hinc => ?_⟩
        obtain ⟨w, heH, hvH, hwH, hlink'⟩ := hinc
        refine ⟨fV v, hj (fV v) ⟨(iso.vertexEquiv ⟨w, hwH⟩).1, by simpa [fV, hvH] using hlink'⟩, hgfV hvH⟩
      · intro j
        refine ⟨(t i)[j.1]'(hlen ▸ j.2), hX_site ⟨j.1, hlen ▸ j.2⟩, ?_⟩
        simp [t_H]
      · intro p q s hpq hqs v ⟨⟨x₁, hx₁, hgx₁⟩, ⟨x₂, hx₂, hgx₂⟩⟩
        have hx12 : x₁ = x₂ :=
          hgV_inj (hX_sub_G' _ hx₁) (hX_sub_G' _ hx₂) (hgx₁.trans hgx₂.symm)
        subst hx12
        exact ⟨x₁, hX_int ⟨p.1, hlen ▸ p.2⟩ ⟨q.1, hlen ▸ q.2⟩ ⟨s.1, hlen ▸ s.2⟩ hpq hqs ⟨hx₁, hx₂⟩, hgx₁⟩
      · intro j
        have hVG' : V(G').Finite := by
          have hsub : V(G') ⊆ fV '' V(H) := fun x hx => ⟨gV x, hgV_mem hx, hfgV hx⟩
          exact (hVH.image fV).subset hsub
        exact (ncard_image_le (hVG'.subset (hX_sub_G' ⟨j.1, hlen ▸ j.2⟩))).trans
          (hX_card ⟨j.1, hlen ▸ j.2⟩)
    hinter := fun i => by
      ext v
      simp only [mem_inter_iff, mem_ofPred_eq, t_H, List.mem_map]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨hvH, hf1⟩ := (hVRing_iff i v).mp h1
        obtain ⟨_, hf2⟩ := (hVG₀_iff v).mp h2
        have hm : fV v ∈ t i := (hinter i).subset ⟨hf1, hf2⟩
        exact ⟨fV v, hm, hgfV hvH⟩
      · rintro ⟨x, hx, rfl⟩
        have hx' := ht_sub_G' i x hx
        have hm : x ∈ V(G_ring i) ∩ V(G₀) := (hinter i).symm.subset hx
        exact ⟨(hVRing_iff i _).mpr ⟨hgV_mem hx', by rw [hfgV hx']; exact hm.1⟩,
               (hVG₀_iff _).mpr ⟨hgV_mem hx', by rw [hfgV hx']; exact hm.2⟩⟩
    hdisj_ring := fun i j hij => Set.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨_, hf1⟩ := (hVRing_iff i v).mp h1
      obtain ⟨_, hf2⟩ := (hVRing_iff j v).mp h2
      exact Set.disjoint_left.mp (hdisj_ring i j hij).1 hf1 hf2
  }⟩

/-! ## 3. Ordered edge-chain decomposition of a line inside a topological graph -/

/-- Decompose a line `L ⊆ ⋃₀ E` joining distinct vertices `x, y ∈ V` of a topological graph `(V, E)`
into a simple ordered chain of edges `es[0], …, es[m-1] ∈ E` along vertices `vs[0] = x, …, vs[m] = y`
with all internal vertices pairwise distinct and lying in `L \ {x, y}`. -/
private theorem exists_ordered_edge_chain {X : Type} [TopologicalSpace X] [T2Space X]
    {V : Set X} {E : Set (Set X)} (hg : IsGraph V E) (n : ℕ) :
    ∀ {L : Set X} {x y : X}, (L ∩ V).ncard = n → IsLineWithEnds L x y → x ≠ y →
      x ∈ V → y ∈ V → L ⊆ ⋃₀ E →
      ∃ (es : List (Set X)) (vs : List X),
        es ≠ [] ∧ vs.length = es.length + 1 ∧ vs.Nodup ∧
        (∀ hne : vs ≠ [], vs.head hne = x ∧ vs.getLast hne = y) ∧
        (∀ (j : ℕ) (hj : j < es.length) (h1 : j < vs.length) (h2 : j + 1 < vs.length),
          es[j]'hj ∈ E ∧ es[j]'hj ⊆ L ∧
          es[j]'hj ∩ V = {vs[j]'h1, vs[j + 1]'h2}) ∧
        (∀ (j : ℕ) (hj : j < vs.length), vs[j]'hj ∈ L ∩ V) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L x y hn hl hxy hx hy hsub
  have hfinV := hg.fin
  by_cases hbase : (L ∩ V) \ {x, y} = ∅
  · have hi : L ∩ V = {x, y} := by
      refine Subset.antisymm (sdiff_eq_empty.mp hbase) ?_
      rintro z (rfl | rfl)
      · exact ⟨hl.left_mem, hx⟩
      · exact ⟨hl.right_mem, hy⟩
    have hLE : L ∈ E := hg.line_mem hl hxy (hsub.trans subset_union_right) hi
    refine ⟨[L], [x, y], by simp, rfl, by simp [hxy], fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro j hj _ _
      have hj0 : j = 0 := by simp at hj; wr_omega
      subst hj0
      exact ⟨hLE, Subset.rfl, hi⟩
    · intro j hj
      have hj2 : j < 2 := by simpa using hj
      rcases j with _ | j
      · exact ⟨hl.left_mem, hx⟩
      · have : j = 0 := by wr_omega
        subst this; exact ⟨hl.right_mem, hy⟩
  · obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hbase
    obtain ⟨a, ha, hr, h0, h1⟩ := hl.exists_arc
    have hmemL : ∀ t, a t ∈ L := fun t => hr ▸ mem_range_self t
    have hwr : w ∈ range a := hr.symm ▸ hw.1.1
    obtain ⟨tw, htw⟩ := hwr
    have hAf : ({t : 𝕀 | a t ∈ V ∧ t ≠ 0}).Finite :=
      (hfinV.preimage ha.2.injOn).subset fun _ ht => ht.1
    have htw0 : tw ≠ 0 := fun h' => hw.2 (.inl (by rw [← htw, h', h0]))
    have htw1 : tw ≠ 1 := fun h' => hw.2 (.inr (by rw [← htw, h', h1]; rfl))
    have hAne : ({t : 𝕀 | a t ∈ V ∧ t ≠ 0}).Nonempty := ⟨tw, htw ▸ hw.1.2, htw0⟩
    obtain ⟨t₀, ht₀, hmin⟩ := exists_min_image _ id hAf hAne
    simp only [id] at hmin
    have hle : t₀ ≤ tw := hmin tw ⟨htw ▸ hw.1.2, htw0⟩
    have ht₀1 : t₀ < 1 := lt_of_le_of_ne (unitInterval.le_one t₀) fun h' => by
      rw [h'] at hle; exact htw1 (le_antisymm (unitInterval.le_one tw) hle)
    have ht₀0 : (0 : 𝕀) < t₀ := lt_of_le_of_ne (unitInterval.nonneg t₀) (Ne.symm ht₀.2)
    let w₀ := a t₀
    let L₁ : Set X := a '' Icc 0 t₀
    let L₂ : Set X := a '' Icc t₀ 1
    have hl₁ : IsLineWithEnds L₁ x w₀ := by
      have h2 := (ha.sub (s := 0) (t := t₀) ht₀0.ne).isLineWithEnds
      rw [range_subArc a ht₀0.le, subArc_zero, subArc_one, h0] at h2
      exact h2
    have hl₂ : IsLineWithEnds L₂ w₀ y := by
      have h2 := (ha.sub (s := t₀) (t := 1) ht₀1.ne).isLineWithEnds
      rw [range_subArc a ht₀1.le, subArc_zero, subArc_one, h1] at h2
      exact h2
    have hL₁_sub : L₁ ⊆ L := by rintro _ ⟨t, _, rfl⟩; exact hmemL t
    have hL₂_sub : L₂ ⊆ L := by rintro _ ⟨t, _, rfl⟩; exact hmemL t
    have hx_not_L₂ : x ∉ L₂ := by
      rintro ⟨t, ht, htx⟩
      have : t = 0 := ha.2 (htx.trans h0.symm)
      rw [this] at ht; exact absurd ht.1 (not_le.mpr ht₀0)
    have hw₀_ne_x : x ≠ w₀ := fun h => ht₀0.ne' (ha.2 (h.symm.trans h0.symm))
    have hw₀_ne_y : w₀ ≠ y := fun h => ht₀1.ne (ha.2 (h.trans h1.symm))
    have hL₁_inter : L₁ ∩ V = {x, w₀} := by
      ext z
      constructor
      · rintro ⟨⟨t, ⟨_, htle⟩, rfl⟩, hzV⟩
        by_cases ht0 : t = 0
        · left; rw [ht0, h0]
        · right
          have hge : t₀ ≤ t := hmin t ⟨hzV, ht0⟩
          rw [le_antisymm htle hge]; rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨0, ⟨le_rfl, ht₀0.le⟩, h0⟩, hx⟩
        · exact ⟨⟨t₀, ⟨ht₀0.le, le_rfl⟩, rfl⟩, ht₀.1⟩
    have hL₁_E : L₁ ∈ E := hg.line_mem hl₁ hw₀_ne_x (hL₁_sub.trans (hsub.trans subset_union_right)) hL₁_inter
    have hlt_card : (L₂ ∩ V).ncard < n := by
      rw [← hn]
      refine ncard_lt_ncard ?_ (hfinV.subset inter_subset_right)
      refine ssubset_iff_subset_ne.mpr ⟨inter_subset_inter_left V hL₂_sub, fun heq => ?_⟩
      have hx_in : x ∈ L₂ ∩ V := heq ▸ ⟨hl.left_mem, hx⟩
      exact hx_not_L₂ hx_in.1
    obtain ⟨es₂, vs₂, hne₂, hlen₂, hnodup₂, hhl₂, hedge₂, hmem₂⟩ :=
      ih (L₂ ∩ V).ncard hlt_card rfl hl₂ hw₀_ne_y ht₀.1 hy (hL₂_sub.trans hsub)
    have hvs₂_ne : vs₂ ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    refine ⟨L₁ :: es₂, x :: vs₂, List.cons_ne_nil _ _, by simp [hlen₂], ?_, ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨fun hx_in => ?_, hnodup₂⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx_in
      exact hx_not_L₂ (hmem₂ j hj).1
    · intro _
      exact ⟨rfl, by rw [List.getLast_cons hvs₂_ne]; exact (hhl₂ hvs₂_ne).2⟩
    · intro j hj h1 h2
      rcases j with _ | j
      · refine ⟨hL₁_E, hL₁_sub, ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hL₁_inter]
        have hvs0 : vs₂[0]'(by wr_omega) = w₀ := by
          rw [← List.head_eq_getElem_zero]; exact (hhl₂ hvs₂_ne).1
        rw [hvs0]
      · have hj' : j < es₂.length := by simp at hj; wr_omega
        obtain ⟨hE, hsub₂, hi₂⟩ := hedge₂ j hj' (by wr_omega) (by wr_omega)
        exact ⟨hE, hsub₂.trans hL₂_sub, hi₂⟩
    · intro j hj
      rcases j with _ | j
      · exact ⟨hl.left_mem, hx⟩
      · have hj' : j < vs₂.length := by simp at hj; wr_omega
        have hm := hmem₂ j hj'
        exact ⟨hL₂_sub hm.1, hm.2⟩

/-! ## 4. Non-trivial case: capping dissection on `SurfaceModel a b 0` -/

/-- Given a `DirectOutgrowth` on `S := SurfaceModel a b 0` with `k > 0` or at least one non-loop
edge in `G₀`, build a simple dissection `(V_cap, E_cap, 𝓕_cap)` of `S` containing every vortex disc
`Δ i` as a face and every representative base edge `L_p` inside `⋃₀ E_cap` with endpoints in `V_cap`. -/
private theorem exists_capped_dissection {β : Type} {a b d r : ℕ} {H : _root_.Graph ℕ β}
    (O : DirectOutgrowth (SurfaceModel a b 0) H d r)
    (BasePairs : Finset (Sym2 ℕ))
    (uOf vOf : Sym2 ℕ → ℕ) (eOf : ∀ p, p ∈ BasePairs → β)
    (hBP : ∀ (p : Sym2 ℕ) (hp : p ∈ BasePairs),
      uOf p ≠ vOf p ∧ p = s(uOf p, vOf p) ∧ O.G₀.IsLink (eOf p hp) (uOf p) (vOf p))
    (hNonTriv : 0 < O.k ∨ BasePairs.Nonempty) :
    let S := SurfaceModel a b 0
    ∃ (V_cap : Set S) (E_cap 𝓕_cap : Set (Set S)),
      IsDissection V_cap E_cap 𝓕_cap ∧
      V_cap ⊆ ⋃₀ E_cap ∧
      (∀ e ∈ E_cap, ∀ f ∈ E_cap, e ∩ V_cap = f ∩ V_cap → e = f) ∧
      (∀ i : Fin O.k, O.Δ i ∈ 𝓕_cap) ∧
      (∀ i : Fin O.k, ∀ w ∈ O.t i, O.ν w ∈ O.Δ i ∩ V_cap) ∧
      (∀ (p : Sym2 ℕ) (hp : p ∈ BasePairs), O.ν (uOf p) ∈ V_cap ∧ O.ν (vOf p) ∈ V_cap ∧
        O.edgeOf (eOf p hp) ⊆ ⋃₀ E_cap) := by
  classical
  intro S
  have : T2Space S := (presents_ew a b 0).1
  have hS_closed : IsClosedSurface S := isClosedSurface_model a b
  have hS_surf_conn : IsSurface S ∧ ConnectedSpace S := isSurface_model a b 0
  have hS_surf : IsSurface S := hS_surf_conn.1
  have : ConnectedSpace S := hS_surf_conn.2
  have : CompactSpace S := hS_surf.1
  have hS_int : ∀ x : S, IsInteriorPoint x := hS_closed.2.2
  have hΔ_pw : Pairwise fun i j : Fin O.k => Disjoint (O.Δ i) (O.Δ j) := fun _ _ h => O.hΔ_disj _ _ h
  -- Step 4.1: Remove open disc interiors to obtain cuffed connected surface `↥X`.
  let X : Set S := (⋃ i : Fin O.k, discInt (O.Δ i))ᶜ
  let j : ↥X → S := Subtype.val
  have hrem := remove_discs hS_surf hS_int O.hΔ_disc hΔ_pw
  have hXc : IsClosed X := hrem.1
  have hX_surf : IsSurface ↥X := hrem.2.1
  have hX_bd : bd ↥X = j ⁻¹' (⋃ i : Fin O.k, discBd (O.Δ i)) := hrem.2.2.1
  have : ConnectedSpace ↥X := hrem.2.2.2.1
  have : CompactSpace ↥X := hX_surf.1
  have : T2Space ↥X := hX_surf.2.1
  have hj : IsClosedEmbedding j := hXc.isClosedEmbedding_subtypeVal
  have hj_range : range j = X := Subtype.range_coe
  have hX_nonempty : Nonempty ↥X := by
    rcases hNonTriv with hkpos | ⟨p, hp⟩
    · let i0 : Fin O.k := ⟨0, hkpos⟩
      obtain ⟨φ0⟩ := (O.hΔ_disc i0).isOArc_discBd
      have hmem : (φ0 1).1 ∈ X := by
        intro hu
        obtain ⟨i', hi', hni'⟩ := mem_iUnion.mp hu
        by_cases hii : i' = i0
        · subst hii; exact hni' (φ0 1).2
        · exact Set.disjoint_left.mp (O.hΔ_disj i' i0 hii) hi' (discBd_subset _ (φ0 1).2)
      exact ⟨⟨(φ0 1).1, hmem⟩⟩
    · obtain ⟨_, _, hlink⟩ := hBP p hp
      have hmem : O.ν (uOf p) ∈ X := by
        intro hu
        obtain ⟨i, hi, hni⟩ := mem_iUnion.mp hu
        exact hni (O.hν_Δ i _ hlink.left_mem hi)
      exact ⟨⟨O.ν (uOf p), hmem⟩⟩
  -- Step 4.2: Subdivide each `discBd (Δ i)` via `exists_boundaryCycleData`.
  have hBC_ex : ∀ i : Fin O.k, ∃ (φ : Circle ≃ₜ discBd (O.Δ i)),
      Nonempty (BoundaryCycleData (discBd (O.Δ i)) φ (O.t i) O.ν) := by
    intro i
    obtain ⟨Ω, hbar, hcw, _, φ, hag⟩ := O.hnat i
    refine ⟨φ, exists_boundaryCycleData φ (O.hring i).1 hbar.symm ?_ ?_ hag.1 hag.2⟩
    · intro p q s hp hq hs hpq hqs
      refine CyclicPerm.IsClockwiseSeq.of_isBoundedSubseq hcw (lo := 0) (hi := (O.t i).length)
        ⟨Nat.zero_le _, fun m => match m with | 0 => p | 1 => q | _ => s, ?_, ?_⟩
      · intro m hm
        have hm' : m < 3 := by simpa using hm
        rcases m with _ | _ | m
        · exact ⟨hp, Nat.zero_le _, hp, rfl⟩
        · exact ⟨hq, Nat.zero_le _, hq, rfl⟩
        · rcases m with _ | m
          · exact ⟨hs, Nat.zero_le _, hs, rfl⟩
          · wr_omega
      · intro x y hxy hy
        have hy' : y < 3 := by simpa using hy
        rcases x with _ | _ | x <;> rcases y with _ | _ | y
        · wr_omega
        · exact hpq
        · rcases y with _ | y
          · exact lt_trans hpq hqs
          · wr_omega
        · wr_omega
        · wr_omega
        · rcases y with _ | y
          · exact hqs
          · wr_omega
        · wr_omega
        · wr_omega
        · wr_omega
    · intro x hx y hy heq
      have hx' : x ∈ V(O.G₀) := ((O.ht_eq i).symm.subset (hbar ▸ hx)).1
      have hy' : y ∈ V(O.G₀) := ((O.ht_eq i).symm.subset (hbar ▸ hy)).1
      exact O.hν_inj hx' hy' heq
  choose φ_bc hBC using hBC_ex
  let BC : ∀ i : Fin O.k, BoundaryCycleData (discBd (O.Δ i)) (φ_bc i) (O.t i) O.ν :=
    fun i => Classical.choice (hBC i)
  -- Step 4.3: Build the initial graph `(V₀_S, E₀_S)` in `S` (contained in `X`, containing all `discBd (Δ i)`).
  let L_of : Sym2 ℕ → Set S := fun p => if hp : p ∈ BasePairs then O.edgeOf (eOf p hp) else ∅
  have hL_of : ∀ (p : Sym2 ℕ) (hp : p ∈ BasePairs), L_of p = O.edgeOf (eOf p hp) :=
    fun p hp => by simp [L_of, hp]
  have hL_line : ∀ p ∈ BasePairs, IsLineWithEnds (L_of p) (O.ν (uOf p)) (O.ν (vOf p)) := fun p hp => by
    rw [hL_of p hp]
    have ⟨hne, _, hlink⟩ := hBP p hp
    exact O.hedge_line _ hlink.edge_mem _ _ hlink hne
  have hL_ends_ne : ∀ p ∈ BasePairs, O.ν (uOf p) ≠ O.ν (vOf p) := fun p hp heq =>
    let ⟨hne, _, hlink⟩ := hBP p hp
    hne (O.hν_inj hlink.left_mem hlink.right_mem heq)
  have hL_eOf_inj : ∀ p (hp : p ∈ BasePairs) q (hq : q ∈ BasePairs), eOf p hp = eOf q hq → p = q :=
    fun p hp q hq heq => by
      obtain ⟨hne_p, hp_eq, hlp⟩ := hBP p hp
      obtain ⟨_, hq_eq, hlq⟩ := hBP q hq
      rw [heq] at hlp
      rcases O.G₀.eq_or_eq_of_isLink_of_isLink hlp hlq with h1 | h1 <;>
        rcases O.G₀.eq_or_eq_of_isLink_of_isLink hlp.symm hlq with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_p
      · rw [hp_eq, hq_eq, h1, h2]
      · rw [hp_eq, hq_eq, h1, h2, Sym2.eq_swap]
      · exact absurd (h1.trans h2.symm) hne_p
  have hL_inter_ν : ∀ p ∈ BasePairs, ∀ w ∈ V(O.G₀), O.ν w ∈ L_of p →
      w = uOf p ∨ w = vOf p := fun p hp w hw hmem => by
    rw [hL_of p hp] at hmem
    obtain ⟨_, _, hlink⟩ := hBP p hp
    obtain ⟨w', hw'⟩ := O.hedge_inc _ hlink.edge_mem w hw hmem
    exact O.G₀.eq_or_eq_of_isLink_of_isLink hw' hlink
  have hL_sub_X : ∀ p ∈ BasePairs, L_of p ⊆ X := fun p hp x hx hu => by
    rw [hL_of p hp] at hx
    obtain ⟨i, hi, hni⟩ := mem_iUnion.mp hu
    obtain ⟨w, hw, hwx⟩ := O.hedge_Δ i _ (hBP p hp).2.2.edge_mem ⟨hx, hi⟩
    exact hni (hwx ▸ O.hν_Δ i w hw (hwx.symm ▸ hi))
  have hL_inter_Δ : ∀ p ∈ BasePairs, ∀ i : Fin O.k, L_of p ∩ O.Δ i ⊆ {O.ν (uOf p), O.ν (vOf p)} := by
    intro p hp i x ⟨hxL, hxΔ⟩
    rw [hL_of p hp] at hxL
    obtain ⟨w, hw, rfl⟩ := O.hedge_Δ i _ (hBP p hp).2.2.edge_mem ⟨hxL, hxΔ⟩
    rcases hL_inter_ν p hp w hw (hL_of p hp ▸ hxL) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  let V₀_S : Set S :=
    (⋃ p ∈ (BasePairs : Set (Sym2 ℕ)), ({O.ν (uOf p), O.ν (vOf p)} : Set S)) ∪
    (⋃ i : Fin O.k, range (BC i).v)
  let E₀_S : Set (Set S) :=
    (L_of '' (BasePairs : Set (Sym2 ℕ))) ∪
    (⋃ i : Fin O.k, range (BC i).e)
  have hV₀_sub_X : V₀_S ⊆ X := by
    rintro x (hx | hx)
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
      refine hL_sub_X p hp ?_
      rcases hxp with rfl | rfl
      · exact (hL_line p hp).left_mem
      · exact (hL_line p hp).right_mem
    · obtain ⟨i, q, rfl⟩ := mem_iUnion.mp hx
      have hbd : (BC i).v q ∈ discBd (O.Δ i) := (BC i).hv_mem q
      intro hu
      obtain ⟨i', hi', hni'⟩ := mem_iUnion.mp hu
      by_cases hii : i' = i
      · subst hii; exact hni' hbd
      · exact Set.disjoint_left.mp (O.hΔ_disj i' i hii) hi' (discBd_subset _ hbd)
  have hE₀_sub_X : ∀ e ∈ E₀_S, e ⊆ X := by
    rintro e (⟨p, hp, rfl⟩ | he)
    · exact hL_sub_X p hp
    · obtain ⟨i, q, rfl⟩ := mem_iUnion.mp he
      intro x hx hu
      have hbd : x ∈ discBd (O.Δ i) := (BC i).he_sub q hx
      obtain ⟨i', hi', hni'⟩ := mem_iUnion.mp hu
      by_cases hii : i' = i
      · subst hii; exact hni' hbd
      · exact Set.disjoint_left.mp (O.hΔ_disj i' i hii) hi' (discBd_subset _ hbd)
  have hbd_sub_E₀ : (⋃ i : Fin O.k, discBd (O.Δ i)) ⊆ ⋃₀ E₀_S := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [← (BC i).hcover] at hi
    obtain ⟨q, hq⟩ := mem_iUnion.mp hi
    exact ⟨(BC i).e q, Or.inr (mem_iUnion.mpr ⟨i, q, rfl⟩), hq⟩
  have hg₀_S : IsGraph V₀_S E₀_S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ((BasePairs.finite_toSet.biUnion fun _ _ => (finite_singleton _).insert _)).union
        (finite_iUnion fun i => finite_range _)
    · exact (BasePairs.finite_toSet.image _).union (finite_iUnion fun i => finite_range _)
    · rintro e (⟨p, hp, rfl⟩ | he)
      · refine ⟨O.ν (uOf p), O.ν (vOf p), hL_ends_ne p hp, hL_line p hp, ?_⟩
        ext x
        constructor
        · rintro ⟨hxL, (hx1 | hx2)⟩
          · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx1
            have hw : ∃ w ∈ V(O.G₀), O.ν w = x := by
              rcases hxq with rfl | rfl
              · exact ⟨uOf q, (hBP q hq).2.2.left_mem, rfl⟩
              · exact ⟨vOf q, (hBP q hq).2.2.right_mem, rfl⟩
            obtain ⟨w, hw, rfl⟩ := hw
            rcases hL_inter_ν p hp w hw hxL with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · obtain ⟨i, q, rfl⟩ := mem_iUnion.mp hx2
            exact hL_inter_Δ p hp i ⟨hxL, discBd_subset _ ((BC i).hv_mem q)⟩
        · rintro (rfl | rfl)
          · exact ⟨(hL_line p hp).left_mem, Or.inl (mem_biUnion hp (Or.inl rfl))⟩
          · exact ⟨(hL_line p hp).right_mem, Or.inl (mem_biUnion hp (Or.inr rfl))⟩
      · obtain ⟨i, q, rfl⟩ := mem_iUnion.mp he
        let qn : Fin (BC i).k := ⟨(q.1 + 1) % (BC i).k, Nat.mod_lt _ (by have := (BC i).hk; wr_omega)⟩
        have hqne : q ≠ qn := by
          intro h
          have hval : q.1 = (q.1 + 1) % (BC i).k := congrArg Fin.val h
          have hk3 := (BC i).hk
          by_cases h1 : q.1 + 1 < (BC i).k
          · rw [Nat.mod_eq_of_lt h1] at hval; wr_omega
          · have : q.1 + 1 = (BC i).k := by wr_omega
            rw [this, Nat.mod_self] at hval; wr_omega
        refine ⟨(BC i).v q, (BC i).v qn, fun h => hqne ((BC i).hv_inj h), (BC i).he_line q, ?_⟩
        ext x
        constructor
        · rintro ⟨hxe, (hx1 | hx2)⟩
          · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx1
            have hxbd : x ∈ discBd (O.Δ i) := (BC i).he_sub q hxe
            have hx_in_t : ∃ w ∈ O.t i, O.ν w = x := by
              rcases hxp with rfl | rfl
              · exact ⟨uOf p, (O.ht_eq i).subset ⟨(hBP p hp).2.2.left_mem, hxbd⟩, rfl⟩
              · exact ⟨vOf p, (O.ht_eq i).subset ⟨(hBP p hp).2.2.right_mem, hxbd⟩, rfl⟩
            obtain ⟨w, hw, rfl⟩ := hx_in_t
            obtain ⟨idx_j, hidx_j, rfl⟩ := List.getElem_of_mem hw
            have hvr : O.ν ((O.t i)[idx_j]'hidx_j) ∈ range (BC i).v :=
              ⟨(BC i).idx ⟨idx_j, hidx_j⟩, (BC i).hpt ⟨idx_j, hidx_j⟩⟩
            have := ((BC i).he_inter_V q).subset ⟨hxe, hvr⟩
            exact this
          · obtain ⟨i', q', rfl⟩ := mem_iUnion.mp hx2
            by_cases hii : i' = i
            · subst i'
              exact ((BC i).he_inter_V q).subset ⟨hxe, ⟨q', rfl⟩⟩
            · exfalso
              exact Set.disjoint_left.mp (O.hΔ_disj i i' (Ne.symm hii))
                (discBd_subset _ ((BC i).he_sub q hxe)) (discBd_subset _ ((BC i').hv_mem q'))
        · rintro (rfl | rfl)
          · exact ⟨((BC i).he_line q).left_mem, Or.inr (mem_iUnion.mpr ⟨i, q, rfl⟩)⟩
          · exact ⟨((BC i).he_line q).right_mem, Or.inr (mem_iUnion.mpr ⟨i, qn, rfl⟩)⟩
    · rintro e (⟨p, hp, rfl⟩ | he) f (⟨q, hq, rfl⟩ | hf) hne x ⟨hxe, hxf⟩
      · have hpq : p ≠ q := fun h => hne (by rw [h])
        have heq_ne : eOf p hp ≠ eOf q hq := fun h => hpq (hL_eOf_inj p hp q hq h)
        rw [hL_of p hp] at hxe
        rw [hL_of q hq] at hxf
        obtain ⟨w, hw, rfl⟩ := O.hedge_disj _ (hBP p hp).2.2.edge_mem _ (hBP q hq).2.2.edge_mem heq_ne ⟨hxe, hxf⟩
        rcases hL_inter_ν p hp w hw (hL_of p hp ▸ hxe) with rfl | rfl
        · exact Or.inl (mem_biUnion hp (Or.inl rfl))
        · exact Or.inl (mem_biUnion hp (Or.inr rfl))
      · obtain ⟨i, r, rfl⟩ := mem_iUnion.mp hf
        have hmem := hL_inter_Δ p hp i ⟨hxe, discBd_subset _ ((BC i).he_sub r hxf)⟩
        exact Or.inl (mem_biUnion hp hmem)
      · obtain ⟨i, r, rfl⟩ := mem_iUnion.mp he
        have hmem := hL_inter_Δ q hq i ⟨hxf, discBd_subset _ ((BC i).he_sub r hxe)⟩
        exact Or.inl (mem_biUnion hq hmem)
      · obtain ⟨i, r, rfl⟩ := mem_iUnion.mp he
        obtain ⟨i', r', rfl⟩ := mem_iUnion.mp hf
        by_cases hii : i = i'
        · subst hii
          have hrr : r ≠ r' := fun h => hne (by rw [h])
          obtain ⟨q, hq⟩ := (BC i).he_disj r r' hrr ⟨hxe, hxf⟩
          exact Or.inr (mem_iUnion.mpr ⟨i, q, hq⟩)
        · exfalso
          exact Set.disjoint_left.mp (O.hΔ_disj i i' hii)
            (discBd_subset _ ((BC i).he_sub r hxe)) (discBd_subset _ ((BC i').he_sub r' hxf))
  have hV₀_cov_S : V₀_S ⊆ ⋃₀ E₀_S := by
    rintro x (hx | hx)
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
      refine ⟨L_of p, Or.inl ⟨p, hp, rfl⟩, ?_⟩
      rcases hxp with rfl | rfl
      · exact (hL_line p hp).left_mem
      · exact (hL_line p hp).right_mem
    · obtain ⟨i, q, rfl⟩ := mem_iUnion.mp hx
      exact ⟨(BC i).e q, Or.inr (mem_iUnion.mpr ⟨i, q, rfl⟩), ((BC i).he_line q).left_mem⟩
  -- Pull `(V₀_S, E₀_S)` back to `↥X`.
  let V₀_X : Set ↥X := j ⁻¹' V₀_S
  let E₀_X : Set (Set ↥X) := (fun e => j ⁻¹' e) '' {e ∈ E₀_S | e ⊆ range j}
  have hE₀_all : {e ∈ E₀_S | e ⊆ range j} = E₀_S := by
    ext e; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    intro he; rw [hj_range]; exact hE₀_sub_X e he
  have hg₀_X : IsGraph V₀_X E₀_X := hg₀_S.pull hj.isEmbedding
  have hV₀_X_cov : V₀_X ⊆ ⋃₀ E₀_X := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := hV₀_cov_S hx
    exact ⟨j ⁻¹' e, ⟨e, by rw [hE₀_all]; exact he, rfl⟩, hxe⟩
  have hbd_X_cov : bd ↥X ⊆ ⋃₀ E₀_X := by
    intro x hx
    rw [hX_bd] at hx
    obtain ⟨e, he, hxe⟩ := hbd_sub_E₀ hx
    exact ⟨j ⁻¹' e, ⟨e, by rw [hE₀_all]; exact he, rfl⟩, hxe⟩
  -- Step 4.4: Extend `(V₀_X, E₀_X)` by `O`-arcs on `↥X`, dissect `S`, and pull back to `↥X`.
  obtain ⟨V₁, E₁, 𝓐, hg₁, hV₀₁, hV₁, hE₁, h𝓐_fin, hO𝓐, hcu, hW⟩ :=
    GM19.exists_arcs_through hX_surf hg₀_X hV₀_X_cov hbd_X_cov hg₀_X.fin Subset.rfl
  have hgT : IsGraph (j '' V₁) ((fun e => j '' e) '' E₁) := hg₁.map hj.isEmbedding
  have hsU : ⋃₀ ((fun e => j '' e) '' E₁) = j '' ⋃₀ E₁ := by
    rw [sUnion_image, sUnion_eq_biUnion, image_iUnion₂]
  have hsU₀ : ⋃₀ ((fun e => j '' e) '' E₀_X) = j '' ⋃₀ E₀_X := by
    rw [sUnion_image, sUnion_eq_biUnion, image_iUnion₂]
  have hsA : ⋃₀ ((fun C => j '' C) '' 𝓐) = j '' ⋃₀ 𝓐 := by
    rw [sUnion_image, sUnion_eq_biUnion, image_iUnion₂]
  obtain ⟨ρ, hρ, hl⟩ := exists_inv_of_compactOn (isCompact_univ (X := ↥X)) hj.continuous.continuousOn
    hj.injective.injOn
  have hOT : ∀ C ∈ 𝓐, IsOArc (j '' C) := fun C hC =>
    (hO𝓐 C hC).image hj.continuous.continuousOn (hρ.mono (image_mono (subset_univ _)))
      (fun x _ => hl (mem_univ x))
  obtain ⟨V_S, E_S, 𝓕_S, hVV, hsub_S, hd_S⟩ :=
    exists_dissection hS_closed hgT (image_mono hV₁ |>.trans (by
      rintro _ ⟨y, ⟨e, he, hy⟩, rfl⟩; exact ⟨_, ⟨e, he, rfl⟩, mem_image_of_mem j hy⟩))
      (𝓒c := (fun C => j '' C) '' 𝓐) (h𝓐_fin.image _)
      (by rintro _ ⟨C, hC, rfl⟩; exact (hOT C hC).twoConn)
      (by rintro _ ⟨C, hC, rfl⟩; exact (hOT C hC).exists_three)
      (by
        intro G hG hm
        have h1 := hG.sUnion_add (h𝓐_fin.image _) (by rintro _ ⟨C, hC, rfl⟩; exact (hOT C hC).twoConn) hm
        have h2 := GM19.twoConn_add_lines h1 (hg₀_X.fine.image fun e => j '' e) (by
          rintro _ ⟨e, he, rfl⟩
          obtain ⟨u, v, hne, hl', hie⟩ := hg₀_X.edge e he
          have hu' : u ∈ V₀_X := (show u ∈ e ∩ V₀_X from hie ▸ .inl rfl).2
          have hv' : v ∈ V₀_X := (show v ∈ e ∩ V₀_X from hie ▸ .inr rfl).2
          refine ⟨j u, j v, hl'.map_of_embedding hj.isEmbedding, hj.injective.ne hne, .inr ?_, .inr ?_⟩
          · rw [hsA]; exact mem_image_of_mem j (hW hu')
          · rw [hsA]; exact mem_image_of_mem j (hW hv'))
        have heq : G ∪ ⋃₀ ((fun e => j '' e) '' E₁) =
            G ∪ ⋃₀ ((fun C => j '' C) '' 𝓐) ∪ ⋃₀ ((fun e => j '' e) '' E₀_X) := by
          rw [hsU, hE₁, image_union, hsU₀, hsA, union_assoc, union_comm (j '' ⋃₀ E₀_X)]
        rw [heq]; exact h2)
  rw [hsU] at hsub_S
  let K : Set S := ⋃ i : Fin O.k, O.Δ i
  have hK_closed : IsClosed K := isClosed_iUnion_of_finite fun i => (O.hΔ_disc i).isClosed
  have hu_jK : range j ∪ K = univ := by
    rw [hj_range]
    ext y; simp only [mem_union, mem_compl_iff, mem_iUnion, mem_univ, iff_true, X, K]
    by_cases h : ∃ i, y ∈ discInt (O.Δ i)
    · obtain ⟨i, hi⟩ := h; exact Or.inr ⟨i, hi.1⟩
    · exact Or.inl h
  have hi_jK : range j ∩ K = j '' bd ↥X := by
    rw [hj_range, hX_bd]
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, mem_image, mem_preimage, X, K]
    constructor
    · rintro ⟨hnint, i, hiΔ⟩
      have hbd : y ∈ discBd (O.Δ i) := by
        by_contra hnbd
        exact hnint ⟨i, hiΔ, hnbd⟩
      exact ⟨⟨y, fun h => hnint (mem_iUnion.mp h)⟩, ⟨i, hbd⟩, rfl⟩
    · rintro ⟨x, ⟨i, hi⟩, rfl⟩
      exact ⟨fun ⟨i', hi'⟩ => x.2 (mem_iUnion.mpr ⟨i', hi'⟩), i, discBd_subset _ hi⟩
  have hbdA : bd ↥X ⊆ ⋃₀ 𝓐 := by rw [← sUnion_cuffs]; exact sUnion_mono hcu
  have hb0 : j '' bd ↥X ⊆ ⋃₀ E_S :=
    (image_mono (hbdA.trans (hE₁ ▸ subset_union_right))).trans hsub_S
  have hb1 : j '' bd ↥X ⊆ ⋃₀ {e ∈ E_S | e ⊆ range j} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ ⋃₀ cuffs ↥X := sUnion_cuffs (S := ↥X) ▸ hx
    obtain ⟨C, hC, hxC⟩ := hx'
    have hC' := hOT C (hcu hC)
    have hsubC : j '' C ⊆ ⋃₀ E_S :=
      (image_mono ((subset_sUnion_of_mem (hcu hC)).trans (hE₁ ▸ subset_union_right))).trans hsub_S
    obtain ⟨e, he, hxe⟩ := hd_S.graph.subset_edges hC' hsubC (mem_image_of_mem j hxC)
    exact ⟨e, ⟨he.1, he.2.trans (image_subset_range _ _)⟩, hxe⟩
  let V_X := j ⁻¹' V_S
  let E_X := (fun e => j ⁻¹' e) '' {e ∈ E_S | e ⊆ range j}
  let 𝓕_X := (fun Φ => j ⁻¹' Φ) '' {Φ ∈ 𝓕_S | Φ ⊆ range j}
  have hd_X : IsDissection V_X E_X 𝓕_X :=
    pull_dissection hX_surf.2.2 hj hK_closed hu_jK hi_jK hd_S hb0
  -- Key boundary multiplicity bound: every `x ∈ bd ↥X \ V_X` lies in at most 1 face of `𝓕_X`!
  have hbd_count : ∀ x ∈ bd ↥X, x ∉ V_X → {Φ ∈ 𝓕_X | x ∈ Φ}.encard ≤ 1 := by
    intro x hxbd hxV
    have hside : ∀ Φ ∈ 𝓕_S, Φ ⊆ range j ∨ Φ ⊆ K := by
      intro Φ hΦ
      have hD := hd_S.disc Φ hΦ
      have hcov : discInt Φ ⊆ range j ∪ K := fun y _ => hu_jK ▸ mem_univ y
      by_cases h1 : (discInt Φ ∩ range j).Nonempty
      · by_cases h2 : (discInt Φ ∩ K).Nonempty
        · obtain ⟨y, hy, hy1, hy2⟩ :=
            isPreconnected_closed_iff.mp hD.isPreconnected_discInt _ _ hj.isClosed_range hK_closed hcov h1 h2
          exact absurd (hb0 (hi_jK ▸ (⟨hy1, hy2⟩ : y ∈ range j ∩ K))) (Set.disjoint_left.mp (hd_S.int Φ hΦ) hy)
        · left
          exact hD.subset_closure_discInt.trans (closure_minimal (fun y hy => (hcov hy).resolve_right fun h => h2 ⟨y, hy, h⟩) hj.isClosed_range)
      · right
        exact hD.subset_closure_discInt.trans (closure_minimal (fun y hy => (hcov hy).resolve_left fun h => h1 ⟨y, hy, h⟩) hK_closed)
    -- Find a face `Φ_K ∈ 𝓕_S` with `Φ_K ⊆ K` and `j x ∈ Φ_K` (so `Φ_K ⊄ range j`).
    have hex_K : ∃ Φ_K ∈ 𝓕_S, ¬ Φ_K ⊆ range j ∧ j x ∈ Φ_K := by
      have hxbd' : j x ∈ ⋃ i : Fin O.k, discBd (O.Δ i) := by rw [hX_bd] at hxbd; exact hxbd
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxbd'
      have hfinK : {Φ ∈ 𝓕_S | Φ ⊆ K}.Finite := hd_S.fin.subset (sep_subset _ _)
      have hclK : IsClosed (⋃₀ {Φ ∈ 𝓕_S | Φ ⊆ K}) :=
        hfinK.isClosed_sUnion fun Φ hΦ => (hd_S.disc Φ hΦ.1).isClosed
      have hsub_int : discInt (O.Δ i) ⊆ ⋃₀ {Φ ∈ 𝓕_S | Φ ⊆ K} := by
        intro z hz
        obtain ⟨Φ, hΦ, hzΦ⟩ := hd_S.cover ▸ mem_univ z
        rcases hside Φ hΦ with hR | hK'
        · exfalso
          have hzX : z ∈ X := hj_range ▸ hR hzΦ
          exact hzX (mem_iUnion.mpr ⟨i, hz⟩)
        · exact ⟨Φ, ⟨hΦ, hK'⟩, hzΦ⟩
      have hjx_in : j x ∈ ⋃₀ {Φ ∈ 𝓕_S | Φ ⊆ K} :=
        closure_minimal hsub_int hclK ((O.hΔ_disc i).subset_closure_discInt (discBd_subset _ hi))
      obtain ⟨Φ_K, ⟨hΦ_K, hsubK⟩, hjxΦ⟩ := hjx_in
      refine ⟨Φ_K, hΦ_K, fun hsubR => ?_, hjxΦ⟩
      obtain ⟨z, hz⟩ := (hd_S.disc Φ_K hΦ_K).nonempty_discInt
      have hz_inter : z ∈ range j ∩ K := ⟨hsubR hz.1, hsubK hz.1⟩
      exact Set.disjoint_left.mp (hd_S.int Φ_K hΦ_K) hz (hb0 (hi_jK ▸ hz_inter))
    obtain ⟨Φ_K, hΦ_K, hnotR, hjxK⟩ := hex_K
    have hsub_S_set : insert Φ_K {Φ ∈ 𝓕_S | Φ ⊆ range j ∧ j x ∈ Φ} ⊆ {Φ ∈ 𝓕_S | j x ∈ Φ} := by
      rintro Φ (rfl | ⟨hΦ, _, hxΦ⟩)
      · exact ⟨hΦ_K, hjxK⟩
      · exact ⟨hΦ, hxΦ⟩
    have hnotmem : Φ_K ∉ {Φ ∈ 𝓕_S | Φ ⊆ range j ∧ j x ∈ Φ} := fun h => hnotR h.2.1
    have hcard_S : ({Φ ∈ 𝓕_S | Φ ⊆ range j ∧ j x ∈ Φ}).encard + 1 ≤ 2 := by
      rw [← encard_insert_of_notMem hnotmem]
      exact (encard_le_encard hsub_S_set).trans (hd_S.count (j x) hxV)
    have hcard_R : ({Φ ∈ 𝓕_S | Φ ⊆ range j ∧ j x ∈ Φ}).encard ≤ 1 := by
      by_contra hgt
      have hge2 : (2 : ℕ∞) ≤ ({Φ ∈ 𝓕_S | Φ ⊆ range j ∧ j x ∈ Φ}).encard := by
        exact Order.succ_le_of_lt (not_le.mp hgt)
      have : (3 : ℕ∞) ≤ 2 := (add_le_add hge2 le_rfl).trans hcard_S
      exact absurd this (by decide)
    have himg : {Φ ∈ 𝓕_X | x ∈ Φ} ⊆ (fun Φ => j ⁻¹' Φ) '' {Φ ∈ 𝓕_S | Φ ⊆ range j ∧ j x ∈ Φ} := by
      rintro _ ⟨⟨Φ, ⟨hΦ, hR⟩, rfl⟩, hxΦ⟩
      exact ⟨Φ, ⟨hΦ, hR, hxΦ⟩, rfl⟩
    exact (encard_le_encard himg).trans ((encard_image_le _ _).trans hcard_R)
  -- Check that `⋃₀ E₀_X ⊆ ⋃₀ E_X` and `V₀_X ⊆ V_X ∩ ⋃₀ E_X`!
  have hE₀_sub_EX : ⋃₀ E₀_X ⊆ ⋃₀ E_X := by
    rintro x ⟨e, he, hxe⟩
    have he_sub : e ⊆ gr V_X E_X := fun y hy =>
      mem_pull_gr hj hK_closed hu_jK hi_jK hd_S hb1
        (Or.inr (hsub_S (mem_image_of_mem j (hE₁ ▸ Or.inl ⟨e, he, hy⟩))))
    have hEX_closed : IsClosed (⋃₀ E_X) :=
      hd_X.graph.fine.isClosed_sUnion fun f hf => by
        obtain ⟨_, _, _, hl, _⟩ := hd_X.graph.edge f hf
        exact hl.isCompact.isClosed
    have hdiff_sub : e \ V_X ⊆ ⋃₀ E_X := fun y ⟨hy, hyV⟩ => (he_sub hy).resolve_left hyV
    obtain ⟨u, v, huv, hl_e, _⟩ := hg₀_X.edge e he
    -- `e \ V_X` is dense in `e` since `V_X` is finite and `e` is an arc (`IsLineWithEnds`)!
    have hxe_cl : x ∈ closure (e \ V_X) := by
      obtain ⟨a_e, ha_e, hr_e, _, _⟩ := hl_e.exists_arc
      obtain ⟨t, rfl⟩ : x ∈ range a_e := hr_e ▸ hxe
      have hfin_pre : (a_e ⁻¹' V_X).Finite := hd_X.graph.fin.preimage ha_e.2.injOn
      rw [mem_closure_iff]
      intro U hU htU
      have hpreU : IsOpen (a_e ⁻¹' U) := hU.preimage ha_e.1
      have ht_in : t ∈ a_e ⁻¹' U := htU
      -- Any open neighborhood of `t ∈ 𝕀` is infinite, so it meets `(a_e ⁻¹' V_X)ᶜ`!
      have hinf : (a_e ⁻¹' U).Infinite := by
        rw [Metric.isOpen_iff] at hpreU
        obtain ⟨ε, hε, hball⟩ := hpreU t ht_in
        have hseg_inf : (Metric.ball t ε).Infinite := by
          let δ := min (ε / 2) (1 / 2 : ℝ)
          have hδ : 0 < δ := lt_min (by wr_linarith) (by norm_num)
          by_cases ht_half : (t : ℝ) ≤ 1 / 2
          · refine Set.Infinite.mono ?_ (Ioo_infinite (a := (t : ℝ)) (b := (t : ℝ) + δ) (by wr_linarith)
              |>.image (f := fun r : ℝ => (⟨max 0 (min 1 r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ : 𝕀)) ?_)
            · rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
              have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans t.2.1 hr1.le, by
                have : δ ≤ 1 / 2 := min_le_right _ _; wr_linarith⟩
              have hval : (⟨max 0 (min 1 r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ : 𝕀).1 = r := by
                simp [min_eq_right hr01.2, max_eq_right hr01.1]
              rw [Metric.mem_ball, Subtype.dist_eq, hval, Real.dist_eq, abs_of_pos (by wr_linarith)]
              have : δ ≤ ε / 2 := min_le_left _ _; wr_linarith
            · intro r₁ hr₁ r₂ hr₂ heq
              have h1 : r₁ ∈ Icc (0 : ℝ) 1 := ⟨le_trans t.2.1 hr₁.1.le, by have : δ ≤ 1 / 2 := min_le_right _ _; wr_linarith [hr₁.2]⟩
              have h2 : r₂ ∈ Icc (0 : ℝ) 1 := ⟨le_trans t.2.1 hr₂.1.le, by have : δ ≤ 1 / 2 := min_le_right _ _; wr_linarith [hr₂.2]⟩
              have hv := congrArg Subtype.val heq
              simpa [min_eq_right h1.2, max_eq_right h1.1, min_eq_right h2.2, max_eq_right h2.1] using hv
          · refine Set.Infinite.mono ?_ (Ioo_infinite (a := (t : ℝ) - δ) (b := (t : ℝ)) (by wr_linarith)
              |>.image (f := fun r : ℝ => (⟨max 0 (min 1 r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ : 𝕀)) ?_)
            · rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
              have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨by have : δ ≤ 1 / 2 := min_le_right _ _; wr_linarith,
                le_trans hr2.le t.2.2⟩
              have hval : (⟨max 0 (min 1 r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ : 𝕀).1 = r := by
                simp [min_eq_right hr01.2, max_eq_right hr01.1]
              rw [Metric.mem_ball, Subtype.dist_eq, hval, Real.dist_eq, abs_of_neg (by wr_linarith)]
              have : δ ≤ ε / 2 := min_le_left _ _; wr_linarith
            · intro r₁ hr₁ r₂ hr₂ heq
              have h1 : r₁ ∈ Icc (0 : ℝ) 1 := ⟨by have : δ ≤ 1 / 2 := min_le_right _ _; wr_linarith [hr₁.1], le_trans hr₁.2.le t.2.2⟩
              have h2 : r₂ ∈ Icc (0 : ℝ) 1 := ⟨by have : δ ≤ 1 / 2 := min_le_right _ _; wr_linarith [hr₂.1], le_trans hr₂.2.le t.2.2⟩
              have hv := congrArg Subtype.val heq
              simpa [min_eq_right h1.2, max_eq_right h1.1, min_eq_right h2.2, max_eq_right h2.1] using hv
        exact hseg_inf.mono hball
      obtain ⟨s, hsU, hsV⟩ := (hinf.sdiff hfin_pre).nonempty
      exact ⟨a_e s, hsU, hr_e ▸ mem_range_self s, hsV⟩
    exact closure_minimal hdiff_sub hEX_closed hxe_cl
  -- Step 4.5: Trim and halve edges on `↥X` to get a simple dissection `(V₂, E₂, 𝓕_X)` with the SAME `𝓕_X`!
  have hd_trim : IsDissection (V_X ∩ ⋃₀ E_X) E_X 𝓕_X := hd_X.trim
  obtain ⟨V₂, E₂, hd₂, hVtrim_sub, hV₂_cov, hE₂_union, hsimple₂, _, _, _⟩ :=
    hd_trim.exists_halves inter_subset_right
  have hV₀_sub_V₂ : V₀_X ⊆ V₂ := fun x hx =>
    hVtrim_sub ⟨hVV (mem_image_of_mem j (hV₀₁ hx)), hE₀_sub_EX (hV₀_X_cov hx)⟩
  -- Step 4.6: Cap `(V₂, E₂, 𝓕_X)` with `Set.range O.Δ` on `S`!
  let V_cap : Set S := j '' V₂
  let E_cap : Set (Set S) := (fun e => j '' e) '' E₂
  let 𝓕_cap : Set (Set S) := ((fun Φ => j '' Φ) '' 𝓕_X) ∪ range O.Δ
  have hE_cap_sUnion : ⋃₀ E_cap = j '' ⋃₀ E₂ := by
    rw [sUnion_image, sUnion_eq_biUnion, image_iUnion₂]
  have hE_cap_sub_X : ⋃₀ E_cap ⊆ X := by
    rw [hE_cap_sUnion]; rintro _ ⟨x, _, rfl⟩; exact x.2
  have hdisc_img : ∀ Φ ∈ 𝓕_X, IsClosedDisc (j '' Φ) ∧ discBd (j '' Φ) = j '' discBd Φ :=
    fun Φ hΦ => (hd₂.disc Φ hΦ).image_injOn hj.continuous.continuousOn hj.injective.injOn
  have hdiscInt_img : ∀ Φ ∈ 𝓕_X, discInt (j '' Φ) = j '' discInt Φ := fun Φ hΦ => by
    rw [discInt, (hdisc_img Φ hΦ).2, ← image_sdiff hj.injective]; rfl
  have hd_cap : IsDissection V_cap E_cap 𝓕_cap := by
    refine ⟨hd₂.graph.map hj.isEmbedding, (hd₂.fin.image _).union (finite_range _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro Φ (⟨Ψ, hΨ, rfl⟩ | ⟨i, rfl⟩)
      · exact (hdisc_img Ψ hΨ).1
      · exact O.hΔ_disc i
    · refine eq_univ_of_forall fun y => ?_
      have hy : y ∈ range j ∪ K := hu_jK ▸ mem_univ y
      rcases hy with ⟨x, rfl⟩ | hyK
      · obtain ⟨Ψ, hΨ, hxΨ⟩ := hd₂.cover ▸ mem_univ x
        exact ⟨j '' Ψ, Or.inl ⟨Ψ, hΨ, rfl⟩, mem_image_of_mem j hxΨ⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hyK
        exact ⟨O.Δ i, Or.inr ⟨i, rfl⟩, hi⟩
    · rintro Φ (⟨Ψ, hΨ, rfl⟩ | ⟨i, rfl⟩)
      · rw [(hdisc_img Ψ hΨ).2, hE_cap_sUnion]
        exact image_mono (hd₂.bd Ψ hΨ)
      · rw [hE_cap_sUnion, hE₂_union]
        intro y hy
        have hyX : y ∈ X := by
          intro hu
          obtain ⟨i', hi', hni'⟩ := mem_iUnion.mp hu
          by_cases hii : i' = i
          · subst hii; exact hni' hy
          · exact Set.disjoint_left.mp (O.hΔ_disj i' i hii) hi' (discBd_subset _ hy)
        have hbd_in : (⟨y, hyX⟩ : ↥X) ∈ bd ↥X := by rw [hX_bd]; exact mem_iUnion.mpr ⟨i, hy⟩
        exact ⟨⟨y, hyX⟩, hE₀_sub_EX (hbd_X_cov hbd_in), rfl⟩
    · rintro Φ (⟨Ψ, hΨ, rfl⟩ | ⟨i, rfl⟩)
      · rw [hdiscInt_img Ψ hΨ, hE_cap_sUnion]
        exact Set.disjoint_image_of_injective hj.injective (hd₂.int Ψ hΨ)
      · rw [Set.disjoint_left]
        intro y hy hyE
        exact (hE_cap_sub_X hyE) (mem_iUnion.mpr ⟨i, hy⟩)
    · rintro Φ₁ (⟨Ψ₁, hΨ₁, rfl⟩ | ⟨i₁, rfl⟩) Φ₂ (⟨Ψ₂, hΨ₂, rfl⟩ | ⟨i₂, rfl⟩) hne
      · rw [hdiscInt_img Ψ₁ hΨ₁]
        exact Set.disjoint_image_of_injective hj.injective (hd₂.disj Ψ₁ hΨ₁ Ψ₂ hΨ₂ fun h => hne (by rw [h]))
      · rw [hdiscInt_img Ψ₁ hΨ₁, Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ hxΔ
        by_cases hbd : j x ∈ discBd (O.Δ i₂)
        · have hxbd : x ∈ bd ↥X := by rw [hX_bd]; exact mem_iUnion.mpr ⟨i₂, hbd⟩
          exact Set.disjoint_left.mp (hd₂.int Ψ₁ hΨ₁) hx (hE₂_union ▸ hE₀_sub_EX (hbd_X_cov hxbd))
        · exact x.2 (mem_iUnion.mpr ⟨i₂, hxΔ, hbd⟩)
      · rw [Set.disjoint_left]
        rintro y hy ⟨x, _, rfl⟩
        exact x.2 (mem_iUnion.mpr ⟨i₁, hy⟩)
      · exact (O.hΔ_disj i₁ i₂ (fun h => hne (by rw [h]))).mono_left (discInt_subset _)
    · intro y hyV
      by_cases hyX : y ∈ X
      · let x : ↥X := ⟨y, hyX⟩
        have hxV₂ : x ∉ V₂ := fun h => hyV ⟨x, h, rfl⟩
        by_cases hxbd : x ∈ bd ↥X
        · -- `x ∈ bd ↥X \ V₂`: at most 1 face in `𝓕_X` AND at most 1 disc `Δ i`!
          have hxVX : x ∉ V_X := fun h => hxV₂ (hVtrim_sub ⟨h, hE₀_sub_EX (hbd_X_cov hxbd)⟩)
          have h1 : ({Φ ∈ (fun Ψ => j '' Ψ) '' 𝓕_X | y ∈ Φ}).encard ≤ 1 := by
            have hsub : {Φ ∈ (fun Ψ => j '' Ψ) '' 𝓕_X | y ∈ Φ} ⊆
                (fun Ψ => j '' Ψ) '' {Ψ ∈ 𝓕_X | x ∈ Ψ} := by
              rintro _ ⟨⟨Ψ, hΨ, rfl⟩, ⟨z, hzΨ, hzy⟩⟩
              have hzx : z = x := hj.injective hzy
              exact ⟨Ψ, ⟨hΨ, hzx ▸ hzΨ⟩, rfl⟩
            exact (encard_le_encard hsub).trans ((encard_image_le _ _).trans (hbd_count x hxbd hxVX))
          have h2 : ({Φ ∈ range O.Δ | y ∈ Φ}).encard ≤ 1 := by
            refine encard_le_one_iff.mpr ?_
            rintro _ _ ⟨⟨i₁, rfl⟩, hy₁⟩ ⟨⟨i₂, rfl⟩, hy₂⟩
            by_cases h : i₁ = i₂
            · rw [h]
            · exact absurd hy₂ (Set.disjoint_left.mp (O.hΔ_disj i₁ i₂ h) hy₁)
          have hsplit : {Φ ∈ 𝓕_cap | y ∈ Φ} =
              {Φ ∈ (fun Ψ => j '' Ψ) '' 𝓕_X | y ∈ Φ} ∪ {Φ ∈ range O.Δ | y ∈ Φ} := by
            ext Φ; simp only [𝓕_cap, mem_ofPred_eq, mem_union]; tauto
          rw [hsplit]
          exact (encard_union_le _ _).trans (add_le_add h1 h2)
        · -- `x ∉ bd ↥X`: `y` misses every `Δ i`, so only faces from `𝓕_X` contain `y`.
          have hy_notΔ : ∀ i : Fin O.k, y ∉ O.Δ i := fun i hi => by
            by_cases hbd : y ∈ discBd (O.Δ i)
            · exact hxbd (by rw [hX_bd]; exact mem_iUnion.mpr ⟨i, hbd⟩)
            · exact hyX (mem_iUnion.mpr ⟨i, hi, hbd⟩)
          have hsub : {Φ ∈ 𝓕_cap | y ∈ Φ} ⊆ (fun Ψ => j '' Ψ) '' {Ψ ∈ 𝓕_X | x ∈ Ψ} := by
            rintro Φ ⟨⟨Ψ, hΨ, rfl⟩ | ⟨i, rfl⟩, hyΦ⟩
            · obtain ⟨z, hz, hzy⟩ := hyΦ
              have hzx : z = x := hj.injective hzy
              exact ⟨Ψ, ⟨hΨ, hzx ▸ hz⟩, rfl⟩
            · exact absurd hyΦ (hy_notΔ i)
          exact (encard_le_encard hsub).trans ((encard_image_le _ _).trans (hd₂.count x hxV₂))
      · -- `y ∉ X`: `y ∈ discInt (Δ i)` for a unique `i`, so only `Δ i` contains `y`.
        have h1 : ({Φ ∈ 𝓕_cap | y ∈ Φ}).encard ≤ 1 := by
          refine encard_le_one_iff.mpr ?_
          rintro Φ₁ Φ₂ ⟨hΦ₁, hy₁⟩ ⟨hΦ₂, hy₂⟩
          rcases hΦ₁ with ⟨Ψ₁, _, rfl⟩ | ⟨i₁, rfl⟩
          · obtain ⟨x, _, rfl⟩ := hy₁; exact absurd x.2 hyX
          · rcases hΦ₂ with ⟨Ψ₂, _, rfl⟩ | ⟨i₂, rfl⟩
            · obtain ⟨x, _, rfl⟩ := hy₂; exact absurd x.2 hyX
            · by_cases h : i₁ = i₂
              · rw [h]
              · exact absurd hy₂ (Set.disjoint_left.mp (O.hΔ_disj i₁ i₂ h) hy₁)
        exact h1.trans (by norm_num)
  refine ⟨V_cap, E_cap, 𝓕_cap, hd_cap, ?_, ?_, fun i => Or.inr ⟨i, rfl⟩, ?_, ?_⟩
  · rw [hE_cap_sUnion]; exact image_mono hV₂_cov
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ heq
    have heq' : e₁ ∩ V₂ = e₂ ∩ V₂ := by
      apply image_injective.mpr hj.injective
      rw [image_inter hj.injective, image_inter hj.injective]
      exact heq
    rw [hsimple₂ e₁ he₁ e₂ he₂ heq']
  · intro i w hw
    obtain ⟨idx_j, hidx_j, rfl⟩ := List.getElem_of_mem hw
    have hpt : O.ν ((O.t i)[idx_j]'hidx_j) ∈ range (BC i).v :=
      ⟨(BC i).idx ⟨idx_j, hidx_j⟩, (BC i).hpt ⟨idx_j, hidx_j⟩⟩
    have hV₀ : O.ν ((O.t i)[idx_j]'hidx_j) ∈ V₀_S := Or.inr (mem_iUnion.mpr ⟨i, hpt⟩)
    have hX_mem : O.ν ((O.t i)[idx_j]'hidx_j) ∈ X := hV₀_sub_X hV₀
    refine ⟨discBd_subset _ ((BC i).hpt ⟨idx_j, hidx_j⟩ ▸ (BC i).hv_mem _),
      ⟨⟨_, hX_mem⟩, hV₀_sub_V₂ hV₀, rfl⟩⟩
  · intro p hp
    have hu_V₀ : O.ν (uOf p) ∈ V₀_S := Or.inl (mem_biUnion hp (Or.inl rfl))
    have hv_V₀ : O.ν (vOf p) ∈ V₀_S := Or.inl (mem_biUnion hp (Or.inr rfl))
    refine ⟨⟨⟨_, hV₀_sub_X hu_V₀⟩, hV₀_sub_V₂ hu_V₀, rfl⟩,
            ⟨⟨_, hV₀_sub_X hv_V₀⟩, hV₀_sub_V₂ hv_V₀, rfl⟩, ?_⟩
    rw [← hL_of p hp, hE_cap_sUnion, hE₂_union]
    intro y hy
    have hyX : y ∈ X := hL_sub_X p hp hy
    have he_in_E₀X : j ⁻¹' L_of p ∈ E₀_X :=
      ⟨L_of p, by rw [hE₀_all]; exact Or.inl ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨⟨y, hyX⟩, hE₀_sub_EX ⟨j ⁻¹' L_of p, he_in_E₀X, hy⟩, rfl⟩

/-! ## 5. Helper lemmas for building `ContractPath`s and `Vortex`es -/

private theorem exists_face_of_edge {X : Type} [TopologicalSpace X] [T2Space X]
    {V : Set X} {E 𝓕 : Set (Set X)} (hd : IsDissection V E 𝓕)
    {e : Set X} (he : e ∈ E) : ∃ Φ ∈ 𝓕, e ⊆ discBd Φ := by
  obtain ⟨u, v, _, hl, hi⟩ := hd.graph.edge e he
  have hne : (e \ {u, v}).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    have h2 := hl.subset_closure_diff
    rw [hc, closure_empty] at h2
    exact h2 hl.left_mem
  obtain ⟨x, hxe, hxn⟩ := hne
  have hxV : x ∉ V := fun hV => hxn (hi ▸ ⟨hxe, hV⟩)
  obtain ⟨Φ, hΦ, hxΦ⟩ : x ∈ ⋃₀ 𝓕 := hd.cover ▸ mem_univ x
  have hxbd : x ∈ discBd Φ := by
    by_contra hn
    exact Set.disjoint_left.mp (hd.int Φ hΦ) ⟨hxΦ, hn⟩ ⟨e, he, hxe⟩
  have hO := (hd.disc Φ hΦ).isOArc_discBd
  rcases hd.graph.edge_or hO ((hd.bd Φ hΦ).trans subset_union_right) he with h1 | h1
  · exact ⟨Φ, hΦ, h1⟩
  · exact absurd hxbd (Set.disjoint_left.mp h1 ⟨hxe, hxV⟩)

private theorem exists_contractPath_of_baseEdge
    {β : Type} {a b d r : ℕ} {H : _root_.Graph ℕ β}
    [T2Space (SurfaceModel a b 0)]
    (O : DirectOutgrowth (SurfaceModel a b 0) H d r)
    {V_cap : Set (SurfaceModel a b 0)} {E_cap 𝓕_cap : Set (Set (SurfaceModel a b 0))}
    (hd_cap : IsDissection V_cap E_cap 𝓕_cap)
    (D : DissectionMapData (SurfaceModel a b 0) V_cap E_cap 𝓕_cap a b)
    (labS : SurfaceModel a b 0 → Option ℕ)
    (hlabS_ν : ∀ v ∈ V(O.G₀), labS (O.ν v) = some v)
    (hlabS_none : ∀ x, (∀ v ∈ V(O.G₀), O.ν v ≠ x) → labS x = none)
    (vf₀ : Fin O.k → Fin D.map.F)
    (hvf₀_face : ∀ i : Fin O.k, (D.equiv (vf₀ i)).1.2.2.1 = O.Δ i)
    {u v : ℕ} {e : β} (huv : u ≠ v) (hlink : O.G₀.IsLink e u v)
    (huV : O.ν u ∈ V_cap) (hvV : O.ν v ∈ V_cap) (hsub : O.edgeOf e ⊆ ⋃₀ E_cap) :
    let NM₀ : NodeMap := ⟨D.map, fun f => labS (D.equiv f).1.1.1⟩
    ∃ P : ContractPath NM₀ vf₀,
      P.u = u ∧ P.v = v ∧
      (∀ (j : ℕ) (hj : j < P.edges.length),
        (D.equiv (P.edges[j]'hj)).1.1.1 ∈ O.edgeOf e ∧
        (D.equiv (NM₀.t0 (P.edges[j]'hj))).1.1.1 ∈ O.edgeOf e) ∧
      (∀ (j : ℕ) (hj : j + 1 < P.edges.length),
        ∀ w ∈ V(O.G₀), O.ν w ≠ (D.equiv (NM₀.t0 (P.edges[j]'(by wr_omega)))).1.1.1) := by
  classical
  intro NM₀
  have hl : IsLineWithEnds (O.edgeOf e) (O.ν u) (O.ν v) :=
    O.hedge_line e hlink.edge_mem u v hlink huv
  have hne_ν : O.ν u ≠ O.ν v := fun h => huv (O.hν_inj hlink.left_mem hlink.right_mem h)
  obtain ⟨es, vs, hes_ne, hvs_len, hvs_nodup, hvs_hl, hes_spec, hvs_mem⟩ :=
    exists_ordered_edge_chain hd_cap.graph (O.edgeOf e ∩ V_cap).ncard rfl hl hne_ν huV hvV hsub
  have hvs_ne : vs ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hvs0 : vs[0]'(by wr_omega) = O.ν u := by
    rw [← List.head_eq_getElem_zero]; exact (hvs_hl hvs_ne).1
  have hvslast : vs[es.length]'(by wr_omega) = O.ν v := by
    rw [← (hvs_hl hvs_ne).2, List.getLast_eq_getElem]; congr 1; wr_omega
  have hface_ex : ∀ j : Fin es.length, ∃ Φ ∈ 𝓕_cap, es[j] ⊆ discBd Φ :=
    fun j => exists_face_of_edge hd_cap (hes_spec j.1 j.2 (by wr_omega) (by wr_omega)).1
  choose Φ_j hΦ_mem hΦ_sub using hface_ex
  let f_j : Fin es.length → Fin D.map.F := fun j =>
    D.equiv.symm ⟨(⟨vs[j.1]'(by wr_omega), (hvs_mem j.1 (by wr_omega)).2⟩,
      ⟨es[j.1]'j.2, (hes_spec j.1 j.2 (by wr_omega) (by wr_omega)).1⟩, ⟨Φ_j j, hΦ_mem j⟩),
      by
        have h : vs[j.1]'(by wr_omega) ∈ es[j.1]'j.2 ∩ V_cap := by
          rw [(hes_spec j.1 j.2 (by wr_omega) (by wr_omega)).2.2]; exact Or.inl rfl
        exact h.1,
      hΦ_sub j⟩
  have hf_v : ∀ j : Fin es.length, (D.equiv (f_j j)).1.1.1 = vs[j.1]'(by wr_omega) := fun j => by
    simp [f_j]
  have hf_e : ∀ j : Fin es.length, (D.equiv (f_j j)).1.2.1.1 = es[j.1]'j.2 := fun j => by
    simp [f_j]
  have hf_t0_v : ∀ j : Fin es.length, (D.equiv (D.map.t0 (f_j j))).1.1.1 = vs[j.1 + 1]'(by wr_omega) := by
    intro j
    have heq : (D.equiv (D.map.t0 (f_j j))).1.2.1.1 = es[j.1]'j.2 := by
      rw [show (D.equiv (D.map.t0 (f_j j))).1.2.1 = (D.equiv (f_j j)).1.2.1 from D.t0_edge _]
      exact hf_e j
    have hmem : (D.equiv (D.map.t0 (f_j j))).1.1.1 ∈ es[j.1]'j.2 ∩ V_cap :=
      ⟨heq ▸ (D.equiv (D.map.t0 (f_j j))).2.1, (D.equiv (D.map.t0 (f_j j))).1.1.2⟩
    rw [(hes_spec j.1 j.2 (by wr_omega) (by wr_omega)).2.2] at hmem
    rcases hmem with h1 | h2
    · exfalso
      apply D.isClosed.t0_ne (f_j j)
      apply D.equiv.injective
      apply Subtype.ext
      refine Prod.ext (Subtype.ext (h1.trans (hf_v j).symm))
        (Prod.ext (D.t0_edge _) (D.t0_face _))
    · exact h2
  have hinternal : ∀ (j : ℕ) (hj : j + 1 < es.length),
      ∀ w ∈ V(O.G₀), O.ν w ≠ vs[j + 1]'(by wr_omega) := by
    intro j hj w hw heq
    have hmemL : O.ν w ∈ O.edgeOf e := heq ▸ (hvs_mem (j + 1) (by wr_omega)).1
    obtain ⟨w', hw'⟩ := O.hedge_inc e hlink.edge_mem w hw hmemL
    rcases O.G₀.eq_or_eq_of_isLink_of_isLink hw' hlink with rfl | rfl
    · have : vs[0]'(by wr_omega) = vs[j + 1]'(by wr_omega) := hvs0.trans heq
      have := (List.Nodup.getElem_inj_iff hvs_nodup).mp this
      wr_omega
    · have : vs[es.length]'(by wr_omega) = vs[j + 1]'(by wr_omega) := hvslast.trans heq
      have := (List.Nodup.getElem_inj_iff hvs_nodup).mp this
      wr_omega
  let edgesL : List (Fin NM₀.F) := List.ofFn f_j
  have hedgesL_len : edgesL.length = es.length := List.length_ofFn
  have hes_pos : 0 < es.length := List.length_pos_of_ne_nil hes_ne
  have hedgesL_ne : edgesL ≠ [] := by
    intro h; have := congrArg List.length h; rw [hedgesL_len] at this
    exact hes_ne (List.eq_nil_of_length_eq_zero this)
  have hget : ∀ (j : ℕ) (hj : j < edgesL.length), edgesL[j]'hj = f_j ⟨j, hedgesL_len ▸ hj⟩ :=
    fun j hj => List.getElem_ofFn ..
  refine ⟨{
    u := u
    v := v
    huv := huv
    edges := edgesL
    hne := hedgesL_ne
    hstart := by
      rw [List.head_eq_getElem_zero, hget 0 (by wr_omega)]
      change labS (D.equiv (f_j ⟨0, _⟩)).1.1.1 = some u
      rw [hf_v, hvs0]
      exact hlabS_ν u hlink.left_mem
    hend := by
      rw [List.getLast_eq_getElem, hget (edgesL.length - 1) (by wr_omega)]
      change labS (D.equiv (D.map.t0 (f_j ⟨edgesL.length - 1, _⟩))).1.1.1 = some v
      rw [hf_t0_v]
      have hidx : edgesL.length - 1 + 1 = es.length := by wr_omega
      simp only [hidx, hvslast]
      exact hlabS_ν v hlink.right_mem
    hchain := by
      intro j h1 h2
      rw [hget j h1, hget (j + 1) h2]
      exact (D.sameVertex_iff _ _).mpr
        (Subtype.ext ((hf_t0_v ⟨j, hedgesL_len ▸ h1⟩).trans (hf_v ⟨j + 1, hedgesL_len ▸ h2⟩).symm))
    hunlab := by
      intro j hj
      rw [hget j (by wr_omega)]
      change labS (D.equiv (D.map.t0 (f_j ⟨j, _⟩))).1.1.1 = none
      rw [hf_t0_v]
      exact hlabS_none _ (hinternal j (by wr_omega))
    hdistinct := by
      intro p q hp hq hpq hsv
      rw [hget p hp, hget q hq] at hsv
      have heq := congrArg Subtype.val ((D.sameVertex_iff _ _).mp hsv)
      rw [hf_t0_v, hf_t0_v] at heq
      dsimp only at heq
      have := (List.Nodup.getElem_inj_iff hvs_nodup).mp heq
      wr_omega
    hdistinct_start := by
      intro p hp hsv
      rw [List.head_eq_getElem_zero, hget 0 (by wr_omega), hget p hp] at hsv
      have heq := congrArg Subtype.val ((D.sameVertex_iff _ _).mp hsv)
      rw [hf_v, hf_t0_v] at heq
      dsimp only at heq
      have := (List.Nodup.getElem_inj_iff hvs_nodup).mp heq
      wr_omega
    havoid := by
      intro j hj i
      rw [hget j (by wr_omega)]
      have hno : ∀ z : Fin D.map.F, (D.equiv z).1.2.1.1 = es[j]'(by wr_omega) →
          ¬ D.map.SameFace z (vf₀ i) := by
        intro z hz_e hsf
        have hz_f : (D.equiv z).1.2.2.1 = O.Δ i :=
          (congrArg Subtype.val ((D.sameFace_iff z (vf₀ i)).mp hsf)).trans (hvf₀_face i)
        have he_sub_Δ : es[j]'(by wr_omega) ⊆ O.Δ i :=
          (hz_e ▸ hz_f ▸ (D.equiv z).2.2).trans (discBd_subset _)
        have hv_in_es : vs[j + 1]'(by wr_omega) ∈ es[j]'(by wr_omega) := by
          have : vs[j + 1]'(by wr_omega) ∈ es[j]'(by wr_omega) ∩ V_cap := by
            rw [(hes_spec j (by wr_omega) (by wr_omega) (by wr_omega)).2.2]; exact Or.inr rfl
          exact this.1
        have hv_in_L : vs[j + 1]'(by wr_omega) ∈ O.edgeOf e :=
          (hes_spec j (by wr_omega) (by wr_omega) (by wr_omega)).2.1 hv_in_es
        obtain ⟨w, hw, hwx⟩ := O.hedge_Δ i e hlink.edge_mem ⟨hv_in_L, he_sub_Δ hv_in_es⟩
        exact hinternal j (by wr_omega) w hw hwx
      refine ⟨hno _ (hf_e _), hno _ ?_⟩
      rw [show (D.equiv (D.map.t2 (f_j ⟨j, _⟩))).1.2.1 = (D.equiv (f_j ⟨j, _⟩)).1.2.1 from D.t2_edge _]
      exact hf_e _
  }, rfl, rfl, ?_, ?_⟩
  · intro j hj
    dsimp only at hj ⊢
    rw [hget j hj]
    refine ⟨?_, ?_⟩
    · rw [hf_v]; exact (hvs_mem j (by wr_omega)).1
    · change (D.equiv (D.map.t0 (f_j ⟨j, _⟩))).1.1.1 ∈ O.edgeOf e
      rw [hf_t0_v]; exact (hvs_mem (j + 1) (by wr_omega)).1
  · intro j hj
    dsimp only at hj ⊢
    rw [hget j (by wr_omega)]
    change ∀ w ∈ V(O.G₀), O.ν w ≠ (D.equiv (D.map.t0 (f_j ⟨j, _⟩))).1.1.1
    rw [hf_t0_v]
    exact hinternal j (by wr_omega)

private theorem package_almostEmbedding_of_baseMap
    {β : Type} {a b d r : ℕ} {H : _root_.Graph ℕ β}
    (hVH : V(H).Finite)
    (O : DirectOutgrowth (SurfaceModel a b 0) H d r)
    (M₂ : BaseMap) (vf₂ : Fin O.k → Fin M₂.F)
    (hM₂_val : M₂.IsValid)
    (hM₂_euler : M₂.eulerChar = 2 - (2 * (a : ℤ) + b))
    (hM₂_node_iff : ∀ w, M₂.IsNode w ↔ w ∈ V(O.G₀))
    (hM₂_adj_iff : ∀ u v, M₂.BaseAdj u v ↔ (simpleShadow O.G₀).Adj u v)
    (hvf₂_disj : ∀ i j : Fin O.k, i ≠ j → ¬ M₂.SameFace (vf₂ i) (vf₂ j))
    (hvf₂_app : ∀ i : Fin O.k, M₂.AppearsAround (vf₂ i) (O.t i)) :
    ∃ E : AlmostEmbedding,
      E.apex = [] ∧
      E.IsAlmostEmbedding (simpleShadow H) hVH.toFinset ∧
      2 - E.map.eulerChar ≤ (2 * a + b : ℤ) ∧
      E.vortices.length ≤ d ∧
      ∀ W ∈ E.vortices, ∀ bag ∈ W.bags, bag.toFinset.card ≤ r := by
  classical
  have hVRing_fin : ∀ i : Fin O.k, V(O.G_ring i).Finite :=
    fun i => hVH.subset (O.hRing_le i).vertexSet_mono
  have hring_X : ∀ i : Fin O.k, ∃ X : Fin (O.t i).length → Set ℕ,
      (∀ j, X j ⊆ V(O.G_ring i)) ∧
      (⋃ j, X j) = V(O.G_ring i) ∧
      (∀ e ∈ E(O.G_ring i), ∃ j, ∀ v, (O.G_ring i).Inc e v → v ∈ X j) ∧
      (∀ j, (O.t i)[j] ∈ X j) ∧
      (∀ p q s : Fin (O.t i).length, p ≤ q → q ≤ s → X p ∩ X s ⊆ X q) ∧
      (∀ j, (X j).ncard ≤ r) := by
    intro i
    obtain ⟨_, _, X, h1, h2, h3, h4, h5, h6⟩ := O.hring i
    exact ⟨X, h1, h2, h3, h4, h5, h6⟩
  choose X_ring hX_sub hX_cov hX_edge hX_site hX_int hX_card using hring_X
  let Wfn : Fin O.k → Vortex := fun i =>
    { sites := O.t i
      verts := (hVRing_fin i).toFinset.toList
      edges := ((hVRing_fin i).toFinset ×ˢ (hVRing_fin i).toFinset).filter
        (fun pq => (simpleShadow (O.G_ring i)).Adj pq.1 pq.2) |>.toList
      bags := List.ofFn fun j : Fin (O.t i).length =>
        ((hVRing_fin i).subset (hX_sub i j)).toFinset.toList
      face := (vf₂ i).1 }
  have hW_verts : ∀ i v, v ∈ (Wfn i).verts ↔ v ∈ V(O.G_ring i) := fun i v => by
    simp [Wfn]
  have hW_edges : ∀ i (e : ℕ × ℕ), e ∈ (Wfn i).edges ↔ (simpleShadow (O.G_ring i)).Adj e.1 e.2 := by
    intro i ⟨u, v⟩
    simp only [Wfn, Finset.mem_toList, Finset.mem_filter, Finset.mem_product,
      Set.Finite.mem_toFinset, and_iff_right_iff_imp]
    rintro ⟨_, ed, hlink⟩
    exact ⟨hlink.left_mem, hlink.right_mem⟩
  have hW_bags_len : ∀ i, (Wfn i).bags.length = (O.t i).length := fun i => List.length_ofFn
  have hW_bag_mem : ∀ (i : Fin O.k) (j : Fin (O.t i).length) (v : ℕ),
      v ∈ (Wfn i).bags.getD j.1 [] ↔ v ∈ X_ring i j := by
    intro i j v
    have hj : j.1 < (Wfn i).bags.length := by rw [hW_bags_len]; exact j.2
    rw [List.getD_eq_getElem _ _ hj]
    simp [Wfn]
  let E : AlmostEmbedding := { apex := [], map := M₂, vortices := List.ofFn Wfn }
  refine ⟨E, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨hM₂_val, fun _ h => by simp [E] at h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      exact ⟨hVH.mem_toFinset.mpr (O.hG₀_le.vertexSet_mono ((hM₂_node_iff v).mp hv)), by simp [E]⟩
    · intro u v huv
      obtain ⟨hne, ed, hlink⟩ := (hM₂_adj_iff u v).mp huv
      exact ⟨hne, ed, O.hG₀_le.isLink_mono hlink⟩
    · intro W hW
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hW
      refine ⟨fun v hv => ⟨hVH.mem_toFinset.mpr ((O.hRing_le i).vertexSet_mono ((hW_verts i v).mp hv)),
        by simp [E]⟩, fun e he => ?_⟩
      obtain ⟨hne, ed, hlink⟩ := (hW_edges i e).mp he
      exact ⟨(hW_verts i e.1).mpr hlink.left_mem, (hW_verts i e.2).mpr hlink.right_mem,
        hne, ed, (O.hRing_le i).isLink_mono hlink⟩
    · intro v hv _
      have hvH : v ∈ V(H) := hVH.mem_toFinset.mp hv
      rw [O.hV_eq] at hvH
      rcases hvH with hv0 | hvR
      · exact Or.inl ((hM₂_node_iff v).mpr hv0)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hvR
        exact Or.inr ⟨Wfn i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hW_verts i v).mpr hi⟩
    · intro u v ⟨hne, ed, hlink⟩ _ _
      have hedH : ed ∈ E(H) := hlink.edge_mem
      rw [O.hE_eq] at hedH
      rcases hedH with hed0 | hedR
      · exact Or.inl ((hM₂_adj_iff u v).mpr ⟨hne, ed, (O.hG₀_le.isLink_iff hed0).mpr hlink⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hedR
        have hlinki : (O.G_ring i).IsLink ed u v :=
          ((O.hRing_le i).isLink_iff hi).mpr hlink
        exact Or.inr ⟨Wfn i, List.mem_ofFn.mpr ⟨i, rfl⟩, (u, v),
          (hW_edges i (u, v)).mpr ⟨hne, ed, hlinki⟩, Or.inl ⟨rfl, rfl⟩⟩
    · intro i j hij v hvi hvj
      let i' : Fin O.k := ⟨i.1, by simpa [E] using i.2⟩
      let j' : Fin O.k := ⟨j.1, by simpa [E] using j.2⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (congrArg (Fin.val : Fin O.k → ℕ) h))
      have h1 : v ∈ V(O.G_ring i') := (hW_verts i' v).mp (by simpa [E, i'] using hvi)
      have h2 : v ∈ V(O.G_ring j') := (hW_verts j' v).mp (by simpa [E, j'] using hvj)
      exact Set.disjoint_left.mp (O.hdisj_ring i' j' hij') h1 h2
    · intro W hW
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hW
      refine ⟨(O.hring i).1, fun v => ?_⟩
      change v ∈ O.t i ↔ M₂.IsNode v ∧ v ∈ (Wfn i).verts
      rw [hM₂_node_iff, hW_verts]
      have h := congrArg (fun S : Set ℕ => v ∈ S) (O.hinter i)
      simp only [mem_inter_iff, mem_ofPred_eq] at h
      tauto
    · intro W hW
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hW
      refine ⟨hW_bags_len i, fun j => (hW_bag_mem i j _).mpr (hX_site i j), ?_, ?_, ?_, ?_⟩
      · intro bag hbag v hv
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hbag
        simp only [Finset.mem_toList, Set.Finite.mem_toFinset] at hv
        exact (hW_verts i v).mpr (hX_sub i j hv)
      · intro v hv
        have hvR : v ∈ V(O.G_ring i) := (hW_verts i v).mp hv
        rw [← hX_cov i] at hvR
        obtain ⟨j, hj⟩ := mem_iUnion.mp hvR
        refine ⟨((hVRing_fin i).subset (hX_sub i j)).toFinset.toList,
          List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
        simpa using hj
      · intro e he
        obtain ⟨_, ed, hlink⟩ := (hW_edges i e).mp he
        obtain ⟨j, hj⟩ := hX_edge i ed hlink.edge_mem
        refine ⟨((hVRing_fin i).subset (hX_sub i j)).toFinset.toList,
          List.mem_ofFn.mpr ⟨j, rfl⟩, ?_, ?_⟩
        · simpa using hj e.1 hlink.inc_left
        · simpa using hj e.2 hlink.inc_right
      · intro v p q s hpq hqs hvp hvs
        have hslt : s < (O.t i).length := by
          by_contra hge
          have hge' : (Wfn i).bags.length ≤ s := by rw [hW_bags_len]; wr_omega
          rw [List.getD_eq_default _ _ hge'] at hvs
          simp at hvs
        have h1 : v ∈ X_ring i ⟨p, by wr_omega⟩ := (hW_bag_mem i ⟨p, by wr_omega⟩ v).mp hvp
        have h2 : v ∈ X_ring i ⟨s, hslt⟩ := (hW_bag_mem i ⟨s, hslt⟩ v).mp hvs
        exact (hW_bag_mem i ⟨q, by wr_omega⟩ v).mpr (hX_int i ⟨p, by wr_omega⟩ ⟨q, by wr_omega⟩ ⟨s, hslt⟩ hpq hqs ⟨h1, h2⟩)
    · intro W hW
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hW
      exact ⟨(vf₂ i).2, hvf₂_app i⟩
    · intro i j hij hi hj
      let i' : Fin O.k := ⟨i.1, by simpa [E] using i.2⟩
      let j' : Fin O.k := ⟨j.1, by simpa [E] using j.2⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (congrArg (Fin.val : Fin O.k → ℕ) h))
      have hfi : (⟨E.vortices[i].face, hi⟩ : Fin M₂.F) = vf₂ i' := by
        apply Fin.ext; simp [E, Wfn, i']
      have hfj : (⟨E.vortices[j].face, hj⟩ : Fin M₂.F) = vf₂ j' := by
        apply Fin.ext; simp [E, Wfn, j']
      rw [hfi, hfj]
      exact hvf₂_disj i' j' hij'
  · change 2 - M₂.eulerChar ≤ (2 * a + b : ℤ); wr_omega
  · simpa [E] using O.hk
  · intro W hW bag hbag
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hW
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hbag
    have hfin := (hVRing_fin i).subset (hX_sub i j)
    have hEq : hfin.toFinset.toList.toFinset = hfin.toFinset := Finset.ext fun x => by simp
    rw [hEq, ← Set.ncard_eq_toFinset_card (X_ring i j) hfin]
    exact hX_card i j

private theorem assemble_almostEmbedding_of_dissection
    {β : Type} {a b d r : ℕ} {H : _root_.Graph ℕ β}
    [T2Space (SurfaceModel a b 0)]
    (hVH : V(H).Finite)
    (O : DirectOutgrowth (SurfaceModel a b 0) H d r)
    (BasePairs : Finset (Sym2 ℕ))
    (hBP_iff : ∀ u v : ℕ, s(u, v) ∈ BasePairs ↔ (simpleShadow O.G₀).Adj u v)
    (BList : List (Sym2 ℕ)) (hBL_nodup : BList.Nodup)
    (hBL_iff : ∀ p, p ∈ BList ↔ p ∈ BasePairs)
    (uOf vOf : Sym2 ℕ → ℕ) (eOf : ∀ p, p ∈ BasePairs → β)
    (hBP : ∀ (p : Sym2 ℕ) (hp : p ∈ BasePairs),
      uOf p ≠ vOf p ∧ p = s(uOf p, vOf p) ∧ O.G₀.IsLink (eOf p hp) (uOf p) (vOf p))
    {V_cap : Set (SurfaceModel a b 0)} {E_cap 𝓕_cap : Set (Set (SurfaceModel a b 0))}
    (hd_cap : IsDissection V_cap E_cap 𝓕_cap)
    (hV_cap : V_cap ⊆ ⋃₀ E_cap)
    (hsimple_cap : ∀ e ∈ E_cap, ∀ f ∈ E_cap, e ∩ V_cap = f ∩ V_cap → e = f)
    (hΔ_mem : ∀ i : Fin O.k, O.Δ i ∈ 𝓕_cap)
    (ht_mem : ∀ i : Fin O.k, ∀ w ∈ O.t i, O.ν w ∈ O.Δ i ∩ V_cap)
    (hBP_cap : ∀ (p : Sym2 ℕ) (hp : p ∈ BasePairs),
      O.ν (uOf p) ∈ V_cap ∧ O.ν (vOf p) ∈ V_cap ∧ O.edgeOf (eOf p hp) ⊆ ⋃₀ E_cap)
    (D : DissectionMapData (SurfaceModel a b 0) V_cap E_cap 𝓕_cap a b) :
    ∃ E : AlmostEmbedding,
      E.apex = [] ∧
      E.IsAlmostEmbedding (simpleShadow H) hVH.toFinset ∧
      2 - E.map.eulerChar ≤ (2 * a + b : ℤ) ∧
      E.vortices.length ≤ d ∧
      ∀ W ∈ E.vortices, ∀ bag ∈ W.bags, bag.toFinset.card ≤ r := by
  classical
  let S := SurfaceModel a b 0
  have : ConnectedSpace S := (isSurface_model a b 0).2
  have hVG₀_fin : V(O.G₀).Finite := hVH.subset O.hG₀_le.vertexSet_mono
  -- Label vertices in `V(O.G₀)` and construct `NM₀ : NodeMap`.
  let labS : S → Option ℕ := fun x =>
    if h : ∃ v ∈ V(O.G₀), O.ν v = x then some h.choose else none
  have hlabS_ν : ∀ v ∈ V(O.G₀), labS (O.ν v) = some v := by
    intro v hv
    have hex : ∃ w ∈ V(O.G₀), O.ν w = O.ν v := ⟨v, hv, rfl⟩
    simp only [labS, hex, ↓reduceDIte]
    exact congrArg some (O.hν_inj hex.choose_spec.1 hv hex.choose_spec.2)
  have hlabS_eq_some : ∀ x v, labS x = some v ↔ v ∈ V(O.G₀) ∧ O.ν v = x := by
    intro x v
    constructor
    · intro h
      by_cases hex : ∃ w ∈ V(O.G₀), O.ν w = x
      · simp only [labS, hex, ↓reduceDIte, Option.some.injEq] at h
        rw [← h]; exact hex.choose_spec
      · simp [labS, hex] at h
    · rintro ⟨hv, rfl⟩; exact hlabS_ν v hv
  have hlabS_none : ∀ x, (∀ v ∈ V(O.G₀), O.ν v ≠ x) → labS x = none := by
    intro x h
    have hne : ¬ ∃ v ∈ V(O.G₀), O.ν v = x := fun ⟨v, hv, heq⟩ => h v hv heq
    simp [labS, hne]
  let NM₀ : NodeMap := ⟨D.map, fun f => labS (D.equiv f).1.1.1⟩
  have hNM₀_val : NM₀.IsValid := by
    refine ⟨D.isClosed, fun f => ⟨?_, ?_⟩, fun f g v hf hg => ?_⟩
    · change labS (D.equiv (D.map.t1 f)).1.1.1 = labS (D.equiv f).1.1.1
      rw [show (D.equiv (D.map.t1 f)).1.1 = (D.equiv f).1.1 from D.t1_vert f]
    · change labS (D.equiv (D.map.t2 f)).1.1.1 = labS (D.equiv f).1.1.1
      rw [show (D.equiv (D.map.t2 f)).1.1 = (D.equiv f).1.1 from D.t2_vert f]
    · have h1 := (hlabS_eq_some _ _).mp hf
      have h2 := (hlabS_eq_some _ _).mp hg
      exact (D.sameVertex_iff f g).mpr (Subtype.ext (h1.2.symm.trans h2.2))
  have hNM₀_node_sub : ∀ v, NM₀.IsNode v → v ∈ V(O.G₀) := by
    rintro v ⟨f, hf⟩
    exact ((hlabS_eq_some _ _).mp hf).1
  -- Pick one flag `vf₀ i` on each vortex face `O.Δ i` and prove `AppearsAround`.
  have hvf₀_ex : ∀ i : Fin O.k, ∃ f : Fin NM₀.F, (D.equiv f).1.2.2 = ⟨O.Δ i, hΔ_mem i⟩ := by
    intro i
    obtain ⟨φ⟩ := (O.hΔ_disc i).isOArc_discBd
    obtain ⟨e, ⟨heE, he_sub⟩, _⟩ :=
      hd_cap.graph.subset_edges (O.hΔ_disc i).isOArc_discBd (hd_cap.bd _ (hΔ_mem i)) (φ 1).2
    obtain ⟨u, _, _, hl, hi⟩ := hd_cap.graph.edge e heE
    have huV : u ∈ V_cap := (hi ▸ Or.inl rfl : u ∈ e ∩ V_cap).2
    refine ⟨D.equiv.symm ⟨(⟨u, huV⟩, ⟨e, heE⟩, ⟨O.Δ i, hΔ_mem i⟩), hl.left_mem, he_sub⟩, ?_⟩
    simp
  choose vf₀ hvf₀_face using hvf₀_ex
  have hvf₀_disj : ∀ i j : Fin O.k, i ≠ j → ¬ NM₀.SameFace (vf₀ i) (vf₀ j) := by
    intro i j hij hsf
    have heq : O.Δ i = O.Δ j := by
      have h1 := congrArg Subtype.val ((D.sameFace_iff (vf₀ i) (vf₀ j)).mp hsf)
      rw [hvf₀_face i, hvf₀_face j] at h1
      exact h1
    obtain ⟨x, hx⟩ := (O.hΔ_disc i).nonempty_discInt
    exact Set.disjoint_left.mp (O.hΔ_disj i j hij) hx.1 (heq ▸ hx.1)
  have hvf₀_app : ∀ i : Fin O.k, NM₀.AppearsAround (vf₀ i) (O.t i) := by
    intro i
    obtain ⟨Ω, hbar, hcw, _, φ, hag⟩ := O.hnat i
    have hbar_sub : Ω.bar ⊆ V(O.G₀) := fun w hw =>
      ((O.ht_eq i).symm.subset (by rw [hbar] at hw; exact hw)).1
    exact D.appearsAround_of_oArc hd_cap hV_cap hsimple_cap labS (vf₀ i) (hvf₀_face i) φ
      (O.hring i).1 hbar.symm hcw (O.hν_inj.mono hbar_sub)
      (fun w hw => ht_mem i w (by rw [hbar] at hw; exact hw))
      (fun w hw => hlabS_ν w (hbar_sub hw)) hag
  -- Build one `ContractPath NM₀ vf₀` for each `p ∈ BList`.
  have hBL_mem : ∀ j : Fin BList.length, BList[j] ∈ BasePairs := fun j =>
    (hBL_iff _).mp (List.getElem_mem j.2)
  have hpath_ex : ∀ j : Fin BList.length,
      ∃ P : ContractPath NM₀ vf₀,
        P.u = uOf BList[j] ∧ P.v = vOf BList[j] ∧
        (∀ (l : ℕ) (hl : l < P.edges.length),
          (D.equiv (P.edges[l]'hl)).1.1.1 ∈ O.edgeOf (eOf BList[j] (hBL_mem j)) ∧
          (D.equiv (NM₀.t0 (P.edges[l]'hl))).1.1.1 ∈ O.edgeOf (eOf BList[j] (hBL_mem j))) ∧
        (∀ (l : ℕ) (hl : l + 1 < P.edges.length),
          ∀ w ∈ V(O.G₀), O.ν w ≠ (D.equiv (NM₀.t0 (P.edges[l]'(by wr_omega)))).1.1.1) := by
    intro j
    have hp := hBL_mem j
    have ⟨hne, _, hlink⟩ := hBP BList[j] hp
    have ⟨huV, hvV, hsub⟩ := hBP_cap BList[j] hp
    exact exists_contractPath_of_baseEdge O hd_cap D labS hlabS_ν hlabS_none vf₀
      (fun i => congrArg Subtype.val (hvf₀_face i)) hne hlink huV hvV hsub
  choose Pfn hP_u hP_v hP_inE hP_int using hpath_ex
  have hdisj_fn : ∀ (ip iq : Fin BList.length), ip ≠ iq →
      (Pfn ip).InternallyDisjoint (Pfn iq) := by
    intro ip iq hipq j hj l hl
    have hBpne : BList[ip.1]'ip.2 ≠ BList[iq.1]'iq.2 := fun h =>
      hipq (Fin.ext ((List.Nodup.getElem_inj_iff hBL_nodup).mp h))
    have hene : eOf (BList[ip.1]'ip.2) (hBL_mem ip) ≠ eOf (BList[iq.1]'iq.2) (hBL_mem iq) := by
      intro heq
      obtain ⟨hne_p, hpp, hlp⟩ := hBP (BList[ip.1]'ip.2) (hBL_mem ip)
      obtain ⟨_, hqq, hlq⟩ := hBP (BList[iq.1]'iq.2) (hBL_mem iq)
      rw [heq] at hlp
      rcases O.G₀.eq_or_eq_of_isLink_of_isLink hlp hlq with h1 | h1 <;>
        rcases O.G₀.eq_or_eq_of_isLink_of_isLink hlp.symm hlq with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_p
      · exact hBpne (by rw [hpp, hqq, h1, h2])
      · exact hBpne (by rw [hpp, hqq, h1, h2, Sym2.eq_swap])
      · exact absurd (h1.trans h2.symm) hne_p
    have h1_in := (hP_inE ip j (by wr_omega)).2
    have h1_int := hP_int ip j hj
    refine ⟨fun hsv => ?_, fun hsv => ?_⟩
    · have heq_v := congrArg Subtype.val ((D.sameVertex_iff _ _).mp hsv)
      have h2_in := (hP_inE iq l hl).1
      obtain ⟨w, hw, hwx⟩ := O.hedge_disj _ (hBP _ (hBL_mem ip)).2.2.edge_mem
        _ (hBP _ (hBL_mem iq)).2.2.edge_mem hene ⟨h1_in, heq_v ▸ h2_in⟩
      exact h1_int w hw hwx
    · have heq_v := congrArg Subtype.val ((D.sameVertex_iff _ _).mp hsv)
      have h2_in := (hP_inE iq l hl).2
      obtain ⟨w, hw, hwx⟩ := O.hedge_disj _ (hBP _ (hBL_mem ip)).2.2.edge_mem
        _ (hBP _ (hBL_mem iq)).2.2.edge_mem hene ⟨h1_in, heq_v ▸ h2_in⟩
      exact h1_int w hw hwx
  have hpairs_fn : ∀ (ip iq : Fin BList.length), ip ≠ iq →
      s((Pfn ip).u, (Pfn ip).v) ≠ s((Pfn iq).u, (Pfn iq).v) := by
    intro ip iq hipq
    rw [hP_u ip, hP_v ip, hP_u iq, hP_v iq,
      ← (hBP _ (hBL_mem ip)).2.1, ← (hBP _ (hBL_mem iq)).2.1]
    intro h
    exact hipq (Fin.ext ((List.Nodup.getElem_inj_iff hBL_nodup).mp h))
  let Ps₀ : List (ContractPath NM₀ vf₀) := List.ofFn Pfn
  have hPs_len : Ps₀.length = BList.length := List.length_ofFn
  have hPs_get : ∀ p : Fin Ps₀.length, Ps₀[p] = Pfn ⟨p.1, hPs_len ▸ p.2⟩ :=
    fun p => List.getElem_ofFn ..
  have hdisj₀ : ∀ (p q : Fin Ps₀.length), p ≠ q → Ps₀[p].InternallyDisjoint Ps₀[q] := by
    intro p q hpq
    rw [hPs_get p, hPs_get q]
    exact hdisj_fn ⟨p.1, hPs_len ▸ p.2⟩ ⟨q.1, hPs_len ▸ q.2⟩
      (fun h => hpq (Fin.ext (congrArg (Fin.val : Fin BList.length → ℕ) h)))
  have hpairs₀ : ∀ (p q : Fin Ps₀.length), p ≠ q →
      s(Ps₀[p].u, Ps₀[p].v) ≠ s(Ps₀[q].u, Ps₀[q].v) := by
    intro p q hpq
    rw [hPs_get p, hPs_get q]
    exact hpairs_fn ⟨p.1, hPs_len ▸ p.2⟩ ⟨q.1, hPs_len ▸ q.2⟩
      (fun h => hpq (Fin.ext (congrArg (Fin.val : Fin BList.length → ℕ) h)))
  -- Contract all internal edges of `Ps₀` and mark the resulting edges real!
  obtain ⟨M₁, vf₁, hM₁_val, hM₁_euler, hM₁_node, hM₁_adj, hvf₁_disj, hvf₁_app⟩ :=
    NodeMap.contractDisjointPaths hNM₀_val D.deg_ge_two vf₀ O.t hvf₀_disj hvf₀_app
      Ps₀ hdisj₀ hpairs₀
  have hM₁_adj_iff : ∀ u v, M₁.BaseAdj u v ↔ (simpleShadow O.G₀).Adj u v := by
    intro u v
    rw [hM₁_adj, ← hBP_iff u v]
    constructor
    · rintro ⟨P, hP, hcases⟩
      obtain ⟨idx, hidx, hP_eq0⟩ := List.getElem_of_mem hP
      let i' : Fin BList.length := ⟨idx, hPs_len ▸ hidx⟩
      have hP_eq : P = Pfn i' := hP_eq0.symm.trans (hPs_get ⟨idx, hidx⟩)
      rw [hP_eq, hP_u i', hP_v i'] at hcases
      have hs : s(u, v) = BList[i'] := by
        rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]; exact (hBP BList[i'] (hBL_mem i')).2.1.symm
        · rw [hu, hv, Sym2.eq_swap]; exact (hBP BList[i'] (hBL_mem i')).2.1.symm
      rw [hs]; exact hBL_mem i'
    · intro hmem
      have hmemL : s(u, v) ∈ BList := (hBL_iff _).mpr hmem
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemL
      let i' : Fin BList.length := ⟨idx, hidx⟩
      refine ⟨Pfn i', List.mem_ofFn.mpr ⟨i', rfl⟩, ?_⟩
      rw [hP_u i', hP_v i']
      have hs : s(u, v) = s(uOf BList[i'], vOf BList[i']) :=
        hget.symm.trans (hBP BList[i'] (hBL_mem i')).2.1
      exact Sym2.eq_iff.mp hs
  -- Attach any remaining isolated base vertices in `V(O.G₀)` as labeled leaves!
  obtain ⟨M₂, vf₂, hM₂_val, hM₂_euler, hM₂_node, hM₂_adj, hvf₂_disj, hvf₂_app⟩ :=
    BaseMap.exists_addLabeledLeaves hM₁_val vf₁ O.t hvf₁_disj hvf₁_app hVG₀_fin.toFinset.toList
  have hM₂_node_iff : ∀ w, M₂.IsNode w ↔ w ∈ V(O.G₀) := by
    intro w
    rw [hM₂_node, hM₁_node, Finset.mem_toList, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.elim (hNM₀_node_sub w) id, Or.inr⟩
  have hM₂_adj_iff : ∀ u v, M₂.BaseAdj u v ↔ (simpleShadow O.G₀).Adj u v :=
    fun u v => (hM₂_adj u v).trans (hM₁_adj_iff u v)
  exact package_almostEmbedding_of_baseMap hVH O M₂ vf₂ hM₂_val
    (hM₂_euler.trans (hM₁_euler.trans D.eulerChar_eq))
    hM₂_node_iff hM₂_adj_iff hvf₂_disj hvf₂_app

/-! ## 6. Main theorem: `IsOutgrowthByRings` → `MinorDecomp.AlmostEmbedding` -/

/-- **Outgrowth-to-AlmostEmbedding bridge (Bridge B1):**
Every finite graph `H : _root_.Graph ℕ β` that is an outgrowth by at most `d` `r`-rings of a graph
drawn in `SurfaceModel a b 0` admits an apex-free `MinorDecomp.AlmostEmbedding` of its simple shadow
`simpleShadow H` on `V(H)` with Euler genus `2 - χ ≤ 2a + b`, at most `d` vortices, and vortex bag
orders at most `r`. -/
public theorem exists_almostEmbedding_of_isOutgrowthByRings
    {β : Type} {H : _root_.Graph ℕ β} (hVH : V(H).Finite) (_hEH : E(H).Finite)
    {a b d r : ℕ}
    (hout : IsOutgrowthByRings (SurfaceModel a b 0) H d r) :
    ∃ E : AlmostEmbedding,
      E.apex = [] ∧
      E.IsAlmostEmbedding (simpleShadow H) hVH.toFinset ∧
      2 - E.map.eulerChar ≤ (2 * a + b : ℤ) ∧
      E.vortices.length ≤ d ∧
      ∀ W ∈ E.vortices, ∀ bag ∈ W.bags, bag.toFinset.card ≤ r := by
  classical
  let S := SurfaceModel a b 0
  have : T2Space S := (presents_ew a b 0).1
  have : ConnectedSpace S := (isSurface_model a b 0).2
  have : Nonempty S := inferInstance
  obtain ⟨O⟩ := directOutgrowth_of_isOutgrowthByRings hVH hout
  have hVG₀_fin : V(O.G₀).Finite := hVH.subset O.hG₀_le.vertexSet_mono
  -- Build the finset of unordered simple edges of `O.G₀`.
  let BasePairs : Finset (Sym2 ℕ) :=
    (hVG₀_fin.toFinset ×ˢ hVG₀_fin.toFinset).filter (fun pq => (simpleShadow O.G₀).Adj pq.1 pq.2)
      |>.image (fun pq => s(pq.1, pq.2))
  have hBP_iff : ∀ u v : ℕ, s(u, v) ∈ BasePairs ↔ (simpleShadow O.G₀).Adj u v := by
    intro u v
    simp only [BasePairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨_, hadj⟩, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro hadj
      obtain ⟨hne, e, hlink⟩ := hadj
      exact ⟨(u, v), ⟨⟨hlink.left_mem, hlink.right_mem⟩, hne, e, hlink⟩, rfl⟩
  by_cases hTriv : O.k = 0 ∧ BasePairs = ∅
  · -- Trivial case: no vortices and no non-loop edges in `G₀`.
    rcases hTriv with ⟨hk0, hBP_empty⟩
    let M₀ : BaseMap :=
      { toNodeMap := { toMap := Map.sphere, lab := fun _ => none }, real := fun _ => false }
    have hM₀_val : M₀.IsValid :=
      ⟨⟨Map.sphere_isClosed, fun _ => ⟨rfl, rfl⟩, fun _ _ _ h => by cases h⟩,
       fun _ => ⟨rfl, rfl⟩,
       fun _ h => absurd h Bool.false_ne_true,
       fun _ _ h => absurd h Bool.false_ne_true⟩
    let vf_empty : Fin 0 → Fin M₀.F := fun i => Fin.elim0 i
    obtain ⟨M, _, hM_val, hM_euler, hM_node, hM_adj, _, _⟩ :=
      BaseMap.exists_addLabeledLeaves hM₀_val vf_empty (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hVG₀_fin.toFinset.toList
    have hV_eq_G₀ : V(H) = V(O.G₀) := by
      rw [O.hV_eq]; simp [hk0]
    have hM_node_iff : ∀ v, M.IsNode v ↔ v ∈ V(H) := fun v => by
      rw [hM_node, hV_eq_G₀]
      simp only [M₀, NodeMap.IsNode, reduceCtorEq, exists_false, false_or, Finset.mem_toList,
        Set.Finite.mem_toFinset]
    have hM_no_adj : ∀ u v, ¬ M.BaseAdj u v := fun u v h => by
      rw [hM_adj] at h
      obtain ⟨x, hx, _⟩ := h
      exact Bool.false_ne_true hx
    have hH_no_adj : ∀ u v, ¬ (simpleShadow H).Adj u v := fun u v ⟨hne, e, hlink⟩ => by
      have heH : e ∈ E(H) := hlink.edge_mem
      rw [O.hE_eq] at heH
      have heG₀ : e ∈ E(O.G₀) := by
        rcases heH with h0 | h1
        · exact h0
        · obtain ⟨i, _⟩ := mem_iUnion.mp h1; exact absurd i.2 (by wr_omega)
      have hlink₀ : O.G₀.IsLink e u v := (O.hG₀_le.isLink_iff heG₀).mpr hlink
      have hmem : s(u, v) ∈ BasePairs := (hBP_iff u v).mpr ⟨hne, e, hlink₀⟩
      rw [hBP_empty] at hmem; simp at hmem
    refine ⟨{ apex := [], map := M, vortices := [] }, rfl, ?_, ?_, ?_, fun _ h => by simp at h⟩
    · refine ⟨hM_val, fun _ h => by simp at h, ?_, ?_, fun _ h => by simp at h, ?_, ?_,
        fun i => Fin.elim0 i, fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by simp at h, fun i => Fin.elim0 i⟩
      · intro v hv; exact ⟨hVH.mem_toFinset.mpr ((hM_node_iff v).mp hv), by simp⟩
      · intro u v huv; exact absurd huv (hM_no_adj u v)
      · intro v hv _; exact Or.inl ((hM_node_iff v).mpr (hVH.mem_toFinset.mp hv))
      · intro u v huv _ _; exact absurd huv (hH_no_adj u v)
    · rw [hM_euler, show M₀.eulerChar = Map.sphere.eulerChar from rfl, Map.eulerChar_sphere]
      wr_omega
    · simp
  · -- Non-trivial case: `0 < O.k ∨ BasePairs.Nonempty`.
    have hNonTriv : 0 < O.k ∨ BasePairs.Nonempty := by
      by_contra h
      push Not at h
      exact hTriv ⟨by wr_omega, h.2⟩
    have hBP_ex : ∀ (p : Sym2 ℕ) (_ : p ∈ BasePairs),
        ∃ (u v : ℕ) (e : β), u ≠ v ∧ p = s(u, v) ∧ O.G₀.IsLink e u v := by
      intro p hp
      obtain ⟨⟨u, v⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨_, hne, e, hlink⟩ := Finset.mem_filter.mp hmem
      exact ⟨u, v, e, hne, rfl, hlink⟩
    let uOf : Sym2 ℕ → ℕ := fun p => if hp : p ∈ BasePairs then (hBP_ex p hp).choose else 0
    let vOf : Sym2 ℕ → ℕ := fun p =>
      if hp : p ∈ BasePairs then (hBP_ex p hp).choose_spec.choose else 0
    let eOf : ∀ p, p ∈ BasePairs → β :=
      fun p hp => (hBP_ex p hp).choose_spec.choose_spec.choose
    have hBP : ∀ (p : Sym2 ℕ) (hp : p ∈ BasePairs),
        uOf p ≠ vOf p ∧ p = s(uOf p, vOf p) ∧ O.G₀.IsLink (eOf p hp) (uOf p) (vOf p) := by
      intro p hp
      simp only [uOf, vOf, eOf, hp, ↓reduceDIte]
      exact (hBP_ex p hp).choose_spec.choose_spec.choose_spec
    obtain ⟨V_cap, E_cap, 𝓕_cap, hd_cap, hV_cap, hsimple_cap, hΔ_mem, ht_mem, hBP_cap⟩ :=
      exists_capped_dissection O BasePairs uOf vOf eOf hBP hNonTriv
    obtain ⟨D⟩ := exists_dissectionMapData hd_cap hV_cap hsimple_cap (isClosedSurface_model a b)
      (Homeomorph.refl S)
    exact assemble_almostEmbedding_of_dissection hVH O BasePairs hBP_iff BasePairs.toList
      (Finset.nodup_toList BasePairs) (fun _ => Finset.mem_toList) uOf vOf eOf hBP
      hd_cap hV_cap hsimple_cap hΔ_mem ht_mem hBP_cap D

end MinorDecomp
