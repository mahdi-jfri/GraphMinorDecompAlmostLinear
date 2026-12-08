module

public import MinorDecomp.Grid.WallFlat
public import MinorDecomp.Wall.MeshIntervals
public import MinorDecomp.Bridge.Society
public import GraphMinor.GM07.ExplicitW
public import GraphMinor.GM13.Explicit
public import GraphMinor.GM13.Section9a
public import Mathlib.Computability.Partrec

import MinorDecomp.Grid.WallBuild
import MinorDecomp.Wall.KKRFlatness
import MinorDecomp.Wram.FastArithHook

/-!
# Flat Wall Theorem (`Claim 13.A`) via `GraphMinor.GM13`

This file bridges `MinorDecomp.Wall` and `GraphMinor.GM13.Wall` and proves **Claim 13.A**
(Section 13, `claim:flat-wall`) directly from **Graph Minors XIII, (9.6)**
(`GraphMinor.GM13.theorem_9_6_explicit`), with no hypothesis:

* `claim13AHeight p h`: explicit, computable (`claim13AHeight_computable`) and odd
  (`claim13AHeight_odd`).
* `claim_13_A`: for every `p : ℕ`, `h ≥ 3`, valid graph `G` with no `K_p` minor, and
  `claim13AHeight p h × claim13AHeight p h` wall `W` in `G`, there exist a set `Z ⊆ V(G)` of size
  `≤ p.choose 2` and `p ^ 2` pairwise vertex-disjoint proper `h × h` subwalls of `W` avoiding `Z`
  that are flat in `G - Z` with pairwise disjoint compasses meeting `V(W)` only inside themselves.
-/

namespace MinorDecomp

open Set GraphMinor

local notation "V(" G ")" => _root_.Graph.vertexSet G
local notation "E(" G ")" => _root_.Graph.edgeSet G

/-! ## Explicit computable wall height for Claim 13.A -/

public section

/-- Explicit wall height `Q(p, h)` for Claim 13.A (Section 13, `claim:flat-wall`), obtained from
`GraphMinor.GM13.theorem_9_6_boundH p (p ^ 2) (2 * (h + 1))` plus `1` so that `Q` is odd
(matching `GM13`'s even elementary wall height `Q - 1`) and yields `p ^ 2` flat dividing
`(2h + 3) × (2h + 3)` subwalls, each containing a strictly interior `h × h` flat subwall. -/
def claim13AHeight (p h : ℕ) : ℕ :=
  1 + GraphMinor.GM13.theorem_9_6_boundH p (p ^ 2) (2 * (h + 1))

/-- The defining equation of `claim13AHeight`. Other files rewrite with it, so that the definition
stays closed and `Computable` proofs about it do not unfold the bound of Graph Minors XIII. -/
theorem claim13AHeight_eq (p h : ℕ) :
    claim13AHeight p h = 1 + GraphMinor.GM13.theorem_9_6_boundH p (p ^ 2) (2 * (h + 1)) := by
  unfold claim13AHeight; rfl

theorem claim13AHeight_computable :
    Computable fun x : ℕ × ℕ => claim13AHeight x.1 x.2 := by
  have h1 : Computable fun x : ℕ × ℕ => (x.1, x.1 * x.1, 2 * (x.2 + 1)) := by
    have hp : Primrec fun x : ℕ × ℕ => (x.1, x.1 * x.1, 2 * (x.2 + 1)) :=
      Primrec.pair Primrec.fst
        (Primrec.pair (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd)))
    exact hp.to_comp
  have h2 : Computable fun y : ℕ => 1 + y :=
    (Primrec.nat_add.comp (Primrec.const 1) Primrec.id).to_comp
  have hcomp := h2.comp (GraphMinor.GM13.theorem_9_6_boundH_computable.comp h1)
  simpa only [claim13AHeight, sq, Function.comp_def] using hcomp

theorem claim13AHeight_odd (p h : ℕ) : Odd (claim13AHeight p h) := by
  unfold claim13AHeight GraphMinor.GM13.theorem_9_6_boundH GraphMinor.GM13.theorem_9_6_boundHOf
  dsimp only
  wr_set m := (p ^ 2 + GraphMinor.GM13.theorem_9_3_boundK p + GraphMinor.GM13.theorem_9_1_boundK p +
      p.choose 2 + 1) *
    (2 * (h + 1) +
      max (GraphMinor.GM13.theorem_9_3_boundROf GraphMinor.GM07.vModelExplicit p)
        (max (GraphMinor.GM13.theorem_9_1_boundROf GraphMinor.GM07.vModelExplicit p) 1) + 4) +
    p ^ 2 + 2
  exact ⟨m, by wr_omega⟩

theorem claim13AHeight_ge_three (p h : ℕ) : 3 ≤ claim13AHeight p h := by
  unfold claim13AHeight GraphMinor.GM13.theorem_9_6_boundH GraphMinor.GM13.theorem_9_6_boundHOf
  dsimp only
  wr_omega

end

/-! ## Bridging `GM16.completeGraph p` models to `Wall.completeGraph p` minors -/

private lemma induced_reachable_of_gmWalk {G : Graph} (hG : G.IsValid)
    {H : _root_.Graph ℕ ℕ} (hHG : H ≤ G.toGMGraph hG) {S : Set ℕ} (hVS : V(H) = S)
    {a b : ℕ} (w : GraphMinor.Surface.GraphWalk H a b) :
    ∀ (ha : a ∈ S) (hb : b ∈ S), (G.adj.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction w with
  | nil _ =>
    intro ha hb
    exact SimpleGraph.Reachable.refl _
  | @cons u v c e hlink w_tail ih =>
    intro hu hc
    have hv : v ∈ S := hVS ▸ hlink.right_mem
    have htail := ih hv hc
    by_cases huv : u = v
    · subst huv; exact htail
    · have hadj : (G.adj.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
        Graph.adj_of_toGMGraph_isLink hG (hlink.mono hHG) huv
      exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) htail

public theorem hasMinor_completeGraph_of_gm13 {G : Graph} (hG : G.IsValid) {p : ℕ}
    (hM : GraphMinor.GM13.HasGraphModel (GraphMinor.GM16.completeGraph p) (G.toGMGraph hG)) :
    (Wall.completeGraph p).HasMinor G := by
  classical
  rcases hM with ⟨vMap, eMap, hmod⟩
  have hfin : ∀ x : Fin p, V(vMap x).Finite := fun x =>
    (Set.finite_lt_nat G.n).subset (hmod.sub_of_mem (Set.mem_univ x)).vertexSet_mono
  let br : List (List ℕ) := List.ofFn fun x : Fin p => (hfin x).toFinset.toList
  let ed : List ℕ := (Wall.completeGraph p).edges.map fun e =>
    if h : e.1 < e.2 ∧ e.2 < p then
      eMap ⟨s(⟨e.1, Nat.lt_trans h.1 h.2⟩, ⟨e.2, h.2⟩),
        ⟨⟨e.1, Nat.lt_trans h.1 h.2⟩, ⟨e.2, h.2⟩, fun heq => by
          have hv : e.1 = e.2 := congrArg Fin.val heq
          have := h.1; wr_omega, rfl⟩⟩
    else 0
  let M : MinorModel := ⟨br, ed⟩
  have hbr_set : ∀ (x : ℕ) (hx : x < p), M.branchSet x = V(vMap ⟨x, hx⟩) := by
    intro x hx
    ext v
    simp only [MinorModel.branchSet, M, br, Set.mem_ofPred_eq]
    rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_ofFn,
        Finset.mem_toList, Set.Finite.mem_toFinset]
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [M, br, Wall.completeGraph]
  · simp [M, ed, Graph.m]
  · intro x hx v hv
    change x < p at hx
    rw [hbr_set x hx] at hv
    exact (hmod.sub_of_mem (Set.mem_univ ⟨x, hx⟩)).vertexSet_mono hv
  · intro x hx
    change x < p at hx
    rw [hbr_set x hx]
    obtain ⟨v₀, hv₀⟩ := hmod.nonempty_of_mem (Set.mem_univ ⟨x, hx⟩)
    exact { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
              obtain ⟨w⟩ := hmod.connected_of_mem (Set.mem_univ ⟨x, hx⟩) a ha b hb
              exact induced_reachable_of_gmWalk hG (hmod.sub_of_mem (Set.mem_univ ⟨x, hx⟩)) rfl w ha hb
            nonempty := ⟨⟨v₀, hv₀⟩⟩ }
  · intro x hx y hy hne
    change x < p at hx; change y < p at hy
    rw [hbr_set x hx, hbr_set y hy]
    exact hmod.disjoint_of_ne (Set.mem_univ _) (Set.mem_univ _) (fun heq => hne (congrArg Fin.val heq))
  · intro j
    have hj_mem : (Wall.completeGraph p).edge j ∈ (Wall.completeGraph p).edges := List.getElem_mem j.2
    have hj_ord : ((Wall.completeGraph p).edge j).1 < ((Wall.completeGraph p).edge j).2 ∧
        ((Wall.completeGraph p).edge j).2 < p :=
      Wall.mem_completeGraph_edges_iff.mp hj_mem
    let u : Fin p := ⟨((Wall.completeGraph p).edge j).1, by wr_omega⟩
    let v : Fin p := ⟨((Wall.completeGraph p).edge j).2, hj_ord.2⟩
    have huv_ne : u ≠ v := fun heq => by have := congrArg Fin.val heq; dsimp [u, v] at this; wr_omega
    have hlink_K : (GraphMinor.GM16.completeGraph p).IsLink s(u, v) u v := ⟨huv_ne, rfl⟩
    have hed_eq : M.edge.getD j.1 0 = eMap ⟨s(u, v), hlink_K.edge_mem⟩ := by
      have hjlt : j.1 < M.edge.length := by simpa [M, ed, Graph.m] using j.2
      rw [List.getD_eq_getElem _ _ hjlt]
      have hj_ord' : ((Wall.completeGraph p).edges[j.1]'j.2).1 < ((Wall.completeGraph p).edges[j.1]'j.2).2 ∧
          ((Wall.completeGraph p).edges[j.1]'j.2).2 < p := hj_ord
      simp only [M, ed, List.getElem_map]
      split_ifs with h'
      · rfl
      · exact (h' hj_ord').elim
    obtain ⟨a, ha, b, hb, hlink_G⟩ := hmod.link_ends_of_ne hlink_K huv_ne
    rcases hlink_G with ⟨hm, hjoin⟩
    refine ⟨hed_eq.symm ▸ hm, a, (hbr_set u.1 u.2).symm ▸ ha, b, (hbr_set v.1 v.2).symm ▸ hb, ?_⟩
    have hed_G : G.edge ⟨M.edge.getD j.1 0, hed_eq.symm ▸ hm⟩ =
        G.edge ⟨eMap ⟨s(u, v), hlink_K.edge_mem⟩, hm⟩ := by
      congr 1; exact Fin.ext hed_eq
    rw [hed_G]; exact hjoin

/-! ## Elementary wall reflection between `MinorDecomp` and `GraphMinor.GM13` -/

/-- Coordinate reflection `(x, y) ↦ gridVertex (2 * Q) y (2 * Q - 1 - x)` from `GM13`'s
elementary wall of even height `Q - 1` to `MinorDecomp`'s elementary `Q × Q`-wall (`Odd Q`). -/
@[expose] public def gmToElem (Q : ℕ) (p : ℕ × ℕ) : ℕ :=
  gridVertex (2 * Q) p.2 (2 * Q - 1 - p.1)

/-- Inverse of `gmToElem Q`: maps `gridVertex (2 * Q) i j` to `(2 * Q - 1 - j, i)`. -/
@[expose] public def elemToGM (Q : ℕ) (u : ℕ) : ℕ × ℕ :=
  (2 * Q - 1 - u % (2 * Q), u / (2 * Q))

public lemma elemToGM_gmToElem {Q : ℕ} (hQ : 3 ≤ Q) {p : ℕ × ℕ}
    (hp : p ∈ GM13.elementaryWallVerts (Q - 1)) :
    elemToGM Q (gmToElem Q p) = p := by
  have hp1 : p.1 ≤ 2 * Q - 1 := by have := hp.1; wr_omega
  have hj : 2 * Q - 1 - p.1 < 2 * Q := by wr_omega
  have hpos : 0 < 2 * Q := by wr_omega
  dsimp [elemToGM, gmToElem, gridVertex]
  rw [show p.2 * (2 * Q) + (2 * Q - 1 - p.1) = (2 * Q - 1 - p.1) + (2 * Q) * p.2 by
        rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  exact Prod.ext (by dsimp only; wr_omega) rfl

public lemma gmToElem_elemToGM {Q : ℕ} (hQ : 3 ≤ Q) {u : ℕ} (hu : u ∈ elemWallVerts Q Q) :
    gmToElem Q (elemToGM Q u) = u := by
  obtain ⟨i, j, rfl, hi, hj, _⟩ := mem_elemWallVerts_iff.mp hu
  have hpos : 0 < 2 * Q := by wr_omega
  have hmod : gridVertex (2 * Q) i j % (2 * Q) = j := by
    dsimp [gridVertex]
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hdiv : gridVertex (2 * Q) i j / (2 * Q) = i := by
    dsimp [gridVertex]
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  dsimp [gmToElem, elemToGM]
  rw [hmod, hdiv]
  congr 1; wr_omega

public lemma gmToElem_mem {Q : ℕ} (hQ : 3 ≤ Q) (hodd : Odd Q) {p : ℕ × ℕ}
    (hp : p ∈ GM13.elementaryWallVerts (Q - 1)) :
    gmToElem Q p ∈ elemWallVerts Q Q := by
  rcases hp with ⟨hp1, hp2, hne0, hnel⟩
  have hQpar : Q % 2 ≠ 0 := by rcases hodd with ⟨k, rfl⟩; wr_omega
  apply gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega)
  rw [isElemWallCorner_eq_false_iff]
  simp only [hQpar, ↓reduceIte]
  refine ⟨fun ⟨h1, h2⟩ => hne0 (Prod.ext (by wr_omega) h1),
          fun ⟨h1, h2⟩ => hnel (Prod.ext (by wr_omega) (by wr_omega))⟩

public lemma elemToGM_mem {Q : ℕ} (hQ : 3 ≤ Q) (hodd : Odd Q) {u : ℕ}
    (hu : u ∈ elemWallVerts Q Q) :
    elemToGM Q u ∈ GM13.elementaryWallVerts (Q - 1) := by
  obtain ⟨i, j, rfl, hi, hj, hnc⟩ := mem_elemWallVerts_iff.mp hu
  have hQpar : Q % 2 ≠ 0 := by rcases hodd with ⟨k, rfl⟩; wr_omega
  rw [isElemWallCorner_eq_false_iff] at hnc
  simp only [hQpar, ↓reduceIte] at hnc
  have hpos : 0 < 2 * Q := by wr_omega
  have heq : elemToGM Q (gridVertex (2 * Q) i j) = (2 * Q - 1 - j, i) := by
    dsimp [elemToGM, gridVertex]
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  rw [heq]
  refine ⟨by wr_omega, by wr_omega, ?_, ?_⟩
  · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
    exact hnc.1 ⟨h2, by wr_omega⟩
  · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
    exact hnc.2 ⟨by wr_omega, by wr_omega⟩

public lemma gmToElem_adj_iff {Q : ℕ} (hQ : 3 ≤ Q) (hodd : Odd Q) {p q : ℕ × ℕ} :
    GM13.elementaryWallAdj (Q - 1) p q ↔
      p ∈ GM13.elementaryWallVerts (Q - 1) ∧ q ∈ GM13.elementaryWallVerts (Q - 1) ∧
      (elemWallAdj Q Q).Adj (gmToElem Q p) (gmToElem Q q) := by
  constructor
  · rintro ⟨hp, hq, hdir⟩
    refine ⟨hp, hq, ?_⟩
    have hpm := gmToElem_mem hQ hodd hp
    have hqm := gmToElem_mem hQ hodd hq
    obtain ⟨ip, jp, hp_eq, hip, hjp, hncp⟩ := mem_elemWallVerts_iff.mp hpm
    obtain ⟨iq, jq, hq_eq, hiq, hjq, hncq⟩ := mem_elemWallVerts_iff.mp hqm
    have hp_inj := gridVertex_inj (by have := hp.1; wr_omega) hjp hp_eq
    have hq_inj := gridVertex_inj (by have := hq.1; wr_omega) hjq hq_eq
    refine ⟨p.2, 2 * Q - 1 - p.1, q.2, 2 * Q - 1 - q.1, rfl, rfl,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by rw [hp_inj.1, hp_inj.2]; exact hncp,
      by rw [hq_inj.1, hq_inj.2]; exact hncq, ?_⟩
    have hp1 := hp.1; have hq1 := hq.1
    rcases hdir with ⟨hy, hx⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hy, by wr_omega⟩
    · refine Or.inr ⟨by wr_omega, ?_⟩
      rcases hy with ⟨hs, ⟨k, hk⟩⟩ | ⟨hs, ⟨k, hk⟩⟩
      · exact Or.inl ⟨hs, by wr_omega⟩
      · exact Or.inr ⟨hs, by wr_omega⟩
  · rintro ⟨hp, hq, ⟨i₁, j₁, i₂, j₂, h1, h2, hi₁, hj₁, hi₂, hj₂, _, _, hdir⟩⟩
    have hp1 := hp.1; have hq1 := hq.1
    have h1' := gridVertex_inj (by wr_omega) hj₁ h1
    have h2' := gridVertex_inj (by wr_omega) hj₂ h2
    refine ⟨hp, hq, ?_⟩
    rcases hdir with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact Or.inl ⟨by wr_omega, by wr_omega⟩
    · refine Or.inr ⟨by wr_omega, ?_⟩
      rcases hi with ⟨hs, hpar⟩ | ⟨hs, hpar⟩
      · exact Or.inl ⟨by wr_omega, ⟨(p.1 + p.2) / 2, by wr_omega⟩⟩
      · exact Or.inr ⟨by wr_omega, ⟨(q.1 + q.2) / 2, by wr_omega⟩⟩

public lemma gmToElem_perimeter_iff {Q : ℕ} (hQ : 3 ≤ Q) (hodd : Odd Q) {p : ℕ × ℕ}
    (hp : p ∈ GM13.elementaryWallVerts (Q - 1)) :
    p ∈ GM13.elementaryWallPerimeterVerts (Q - 1) ↔ gmToElem Q p ∈ elemWallOuterBoundary Q Q := by
  have hpm := gmToElem_mem hQ hodd hp
  obtain ⟨i, j, hij, hi, hj, hnc⟩ := mem_elemWallVerts_iff.mp hpm
  have h1 := gridVertex_inj (by have := hp.1; wr_omega) hj hij
  rw [mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)]
  constructor
  · rintro ⟨_, hper⟩
    refine ⟨p.2, 2 * Q - 1 - p.1, rfl, by wr_omega, by wr_omega,
      by rw [h1.1, h1.2]; exact hnc, ?_⟩
    have := hp.1; wr_omega
  · rintro ⟨i', j', heq, hi', hj', _, hper⟩
    have h2 := gridVertex_inj (by have := hp.1; wr_omega) hj' heq
    refine ⟨hp, ?_⟩
    have := hp.1; wr_omega

/-! ## Converting `W : Wall G Q Q` (`Odd Q`, `3 ≤ Q`) to `GraphMinor.GM13.Wall ℕ ℕ` -/

private lemma path_edges_nonempty_of_ne {G : Graph} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}) (hne : P.first ≠ P.last) :
    P.edges ≠ [] := by
  intro henil
  have hlen1 : P.verts.length = 1 := by have := hP.2.2.1; rw [henil] at this; simp at this; wr_omega
  cases hv : P.verts with
  | nil => exact hP.1 hv
  | cons a rest =>
    cases rest with
    | nil => apply hne; simp [Path.first, Path.last, hv]
    | cons b bs => rw [hv] at hlen1; simp at hlen1

private lemma subdiv_edgePath_edges_disj {G : Graph} {h r : ℕ} (W : Wall G h r)
    {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : u₁ ∈ elemWallVerts h r) (hv₁ : v₁ ∈ elemWallVerts h r)
    (h1 : (elemWallAdj h r).Adj u₁ v₁)
    (hu₂ : u₂ ∈ elemWallVerts h r) (hv₂ : v₂ ∈ elemWallVerts h r)
    (h2 : (elemWallAdj h r).Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    ∀ e ∈ (W.subdiv.edgePath s(u₁, v₁)).edges, e ∉ (W.subdiv.edgePath s(u₂, v₂)).edges := by
  intro e he₁ he₂
  wr_set P₁ := W.subdiv.edgePath s(u₁, v₁)
  wr_set P₂ := W.subdiv.edgePath s(u₂, v₂)
  have hV₁ := W.subdiv.edgePath_valid u₁ hu₁ v₁ hv₁ h1
  have hV₂ := W.subdiv.edgePath_valid u₂ hu₂ v₂ hv₂ h2
  rcases List.mem_iff_getElem.mp he₁ with ⟨a, ha, rfl⟩
  rcases List.mem_iff_getElem.mp he₂ with ⟨b, hb, heq⟩
  obtain ⟨hma, _, hja⟩ := hV₁.1.2.2.2.2 ⟨a, ha⟩
  obtain ⟨hmb, _, hjb⟩ := hV₂.1.2.2.2.2 ⟨b, hb⟩
  have hed : G.edge ⟨P₁.edges[a]'ha, hma⟩ = G.edge ⟨P₂.edges[b]'hb, hmb⟩ := by
    congr 1; exact Fin.ext heq.symm
  have hEL₁ : P₁.edges.length + 1 = P₁.verts.length := hV₁.1.2.2.1
  have hEL₂ : P₂.edges.length + 1 = P₂.verts.length := hV₂.1.2.2.1
  simp only [Fin.getElem_fin] at hja hjb
  rw [hed] at hja
  rw [List.getD_eq_getElem _ _ (by wr_omega : a < P₁.verts.length),
      List.getD_eq_getElem _ _ (by wr_omega : a + 1 < P₁.verts.length)] at hja
  rw [List.getD_eq_getElem _ _ (by wr_omega : b < P₂.verts.length),
      List.getD_eq_getElem _ _ (by wr_omega : b + 1 < P₂.verts.length)] at hjb
  wr_set x₁ := P₁.verts[a]'(by wr_omega)
  wr_set x₂ := P₁.verts[a + 1]'(by wr_omega)
  have hx12_ne : x₁ ≠ x₂ := fun heq => by
    have := (List.Nodup.getElem_inj_iff hV₁.1.2.1).mp heq; wr_omega
  have hboth₂ : x₁ ∈ P₂.verts ∧ x₂ ∈ P₂.verts := by
    rcases hja with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hjb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · exact ⟨by rw [← ha1, hb1]; exact List.getElem_mem _, by rw [← ha2, hb2]; exact List.getElem_mem _⟩
    · exact ⟨by rw [← ha1, hb1]; exact List.getElem_mem _, by rw [← ha2, hb2]; exact List.getElem_mem _⟩
    · exact ⟨by rw [← ha2, hb2]; exact List.getElem_mem _, by rw [← ha1, hb1]; exact List.getElem_mem _⟩
    · exact ⟨by rw [← ha2, hb2]; exact List.getElem_mem _, by rw [← ha1, hb1]; exact List.getElem_mem _⟩
  have hfirst_eq : ∀ {P : Path} (hP : P.verts ≠ []), P.verts[0]'(List.length_pos_of_ne_nil hP) = P.first := by
    intro P hP; unfold Path.first
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hP)]; rfl
  have hlast_eq : ∀ {P : Path} (hP : P.verts ≠ []),
      P.verts[P.verts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hP) Nat.one_pos) = P.last := by
    intro P hP; unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hP) Nat.one_pos)]; rfl
  have hmem_inner : ∀ {P : Path} (hP : P.verts ≠ []) {x : ℕ},
      x ∈ P.verts → x ≠ P.first → x ≠ P.last → x ∈ P.inner := by
    intro P hP x hx hf hl
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, hgk⟩
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 =>
      hf (((show P.verts[0]'(List.length_pos_of_ne_nil hP) = P.verts[k]'hk by congr 1; exact h0.symm).trans hgk).symm.trans (hfirst_eq hP))
    have hkl : k + 1 < P.verts.length := by
      by_contra hge; have hkeq : k = P.verts.length - 1 := by wr_omega
      exact hl ((by simpa [hkeq] using hgk : P.verts[P.verts.length - 1]'(by wr_omega) = x).symm.trans (hlast_eq hP))
    unfold Path.inner; rw [List.mem_iff_getElem]
    refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
    have : k - 1 + 1 = k := by wr_omega
    simpa only [this] using hgk
  have hend₁ : ∀ {x : ℕ}, x ∈ P₁.verts → x ∈ P₂.verts → x = W.subdiv.vertMap u₁ ∨ x = W.subdiv.vertMap v₁ := by
    intro x hx1 hx2
    by_cases h1f : x = P₁.first
    · rcases hV₁.2 with ⟨hf, _⟩ | ⟨hf, _⟩
      · exact Or.inl (h1f.trans hf)
      · exact Or.inr (h1f.trans hf)
    · by_cases h1l : x = P₁.last
      · rcases hV₁.2 with ⟨_, hl⟩ | ⟨_, hl⟩
        · exact Or.inr (h1l.trans hl)
        · exact Or.inl (h1l.trans hl)
      · exact (W.subdiv.edgePath_disjoint u₁ hu₁ v₁ hv₁ h1 u₂ hu₂ v₂ hv₂ h2 hne x
          (hmem_inner hV₁.1.1 hx1 h1f h1l) hx2).elim
  have hend₂ : ∀ {x : ℕ}, x ∈ P₁.verts → x ∈ P₂.verts → x = W.subdiv.vertMap u₂ ∨ x = W.subdiv.vertMap v₂ := by
    intro x hx1 hx2
    by_cases h2f : x = P₂.first
    · rcases hV₂.2 with ⟨hf, _⟩ | ⟨hf, _⟩
      · exact Or.inl (h2f.trans hf)
      · exact Or.inr (h2f.trans hf)
    · by_cases h2l : x = P₂.last
      · rcases hV₂.2 with ⟨_, hl⟩ | ⟨_, hl⟩
        · exact Or.inr (h2l.trans hl)
        · exact Or.inl (h2l.trans hl)
      · exact (W.subdiv.edgePath_disjoint u₂ hu₂ v₂ hv₂ h2 u₁ hu₁ v₁ hv₁ h1 hne.symm x
          (hmem_inner hV₂.1.1 hx2 h2f h2l) hx1).elim
  have h1a := hend₁ (List.getElem_mem _) hboth₂.1
  have h2a := hend₁ (List.getElem_mem _) hboth₂.2
  have h1b := hend₂ (List.getElem_mem _) hboth₂.1
  have h2b := hend₂ (List.getElem_mem _) hboth₂.2
  apply hne
  rcases h1a with ha1 | ha1 <;> rcases h2a with ha2 | ha2 <;>
  rcases h1b with hb1 | hb1 <;> rcases h2b with hb2 | hb2
  · exact (hx12_ne (ha1.trans ha2.symm)).elim
  · exact (hx12_ne (ha1.trans ha2.symm)).elim
  · exact (hx12_ne (ha1.trans ha2.symm)).elim
  · exact (hx12_ne (ha1.trans ha2.symm)).elim
  · exact (hx12_ne (hb1.trans hb2.symm)).elim
  · rw [W.subdiv.vertMap_inj u₁ hu₁ u₂ hu₂ (ha1.symm.trans hb1),
        W.subdiv.vertMap_inj v₁ hv₁ v₂ hv₂ (ha2.symm.trans hb2)]
  · rw [W.subdiv.vertMap_inj u₁ hu₁ v₂ hv₂ (ha1.symm.trans hb1),
        W.subdiv.vertMap_inj v₁ hv₁ u₂ hu₂ (ha2.symm.trans hb2), Sym2.eq_swap]
  · exact (hx12_ne (hb1.trans hb2.symm)).elim
  · exact (hx12_ne (hb1.trans hb2.symm)).elim
  · rw [W.subdiv.vertMap_inj v₁ hv₁ u₂ hu₂ (ha1.symm.trans hb1),
        W.subdiv.vertMap_inj u₁ hu₁ v₂ hv₂ (ha2.symm.trans hb2), Sym2.eq_swap]
  · rw [W.subdiv.vertMap_inj v₁ hv₁ v₂ hv₂ (ha1.symm.trans hb1),
        W.subdiv.vertMap_inj u₁ hu₁ u₂ hu₂ (ha2.symm.trans hb2)]
  · exact (hx12_ne (hb1.trans hb2.symm)).elim
  · exact (hx12_ne (ha1.trans ha2.symm)).elim
  · exact (hx12_ne (ha1.trans ha2.symm)).elim
  · exact (hx12_ne (ha1.trans ha2.symm)).elim
  · exact (hx12_ne (ha1.trans ha2.symm)).elim

private lemma isGraphPathWithEnds_of_le {G H P : _root_.Graph ℕ ℕ} {a b : ℕ}
    (hPH : P ≤ H) (hPG : GraphMinor.GM09.IsGraphPathWithEnds G P a b) :
    GraphMinor.GM09.IsGraphPathWithEnds H P a b :=
  ⟨hPH, hPG.2⟩

/-- Convert a `MinorDecomp.Wall G Q Q` (`3 ≤ Q`, `Odd Q`) into a `GraphMinor.GM13.Wall ℕ ℕ` of
even height `Q - 1` whose underlying graph is the subgraph of `G.toGMGraph hG` with vertex set
`W.verts` and edge set `W.edges`. -/
public noncomputable def Wall.toGM13Wall {G : Graph} (hG : G.IsValid) {Q : ℕ}
    (hQ : 3 ≤ Q) (hodd : Odd Q) (W : Wall G Q Q) :
    { W_gm : GM13.Wall ℕ ℕ //
      W_gm.height = Q - 1 ∧
      W_gm.graph ≤ G.toGMGraph hG ∧
      V(W_gm.graph) = W.verts ∧
      E(W_gm.graph) = W.edges ∧
      (∀ (p : ℕ × ℕ) (hp : p ∈ GM13.elementaryWallVerts W_gm.height),
        W_gm.branchVertex p hp = W.subdiv.vertMap (gmToElem Q p)) ∧
      (∀ (e₀ : Sym2 (ℕ × ℕ)) (he₀ : e₀ ∈ E(GM13.elementaryWall W_gm.height)) (p q : ℕ × ℕ),
        e₀ = s(p, q) → GM13.elementaryWallAdj W_gm.height p q →
        V(W_gm.subdivisionPaths (W_gm.baseIso.edgeEquiv ⟨e₀, he₀⟩).1) =
          {v | v ∈ (W.subdiv.edgePath s(gmToElem Q p, gmToElem Q q)).verts} ∧
        E(W_gm.subdivisionPaths (W_gm.baseIso.edgeEquiv ⟨e₀, he₀⟩).1) =
          {j | j ∈ (W.subdiv.edgePath s(gmToElem Q p, gmToElem Q q)).edges}) } := by
  classical
  let h_gm : ℕ := Q - 1
  have h2 : 2 ≤ h_gm := by wr_omega
  have heven : Even h_gm := by rcases hodd with ⟨k, rfl⟩; exact ⟨k, by wr_omega⟩
  -- Representative edge index for each elementary wall edge `s(u, v)`
  let eRep : Sym2 ℕ → ℕ := fun e => (W.subdiv.edgePath e).edges.headD 0
  have heRep_mem : ∀ {u v : ℕ}, u ∈ elemWallVerts Q Q → v ∈ elemWallVerts Q Q →
      (elemWallAdj Q Q).Adj u v → eRep s(u, v) ∈ (W.subdiv.edgePath s(u, v)).edges := by
    intro u v hu hv hadj
    have hV := W.subdiv.edgePath_valid u hu v hv hadj
    have hne_uv : W.subdiv.vertMap u ≠ W.subdiv.vertMap v := fun h => hadj.ne (W.subdiv.vertMap_inj u hu v hv h)
    have hfl : (W.subdiv.edgePath s(u, v)).first ≠ (W.subdiv.edgePath s(u, v)).last := by
      rcases hV.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hne_uv
      · rw [h1, h2]; exact hne_uv.symm
    have hene := path_edges_nonempty_of_ne hV.1 hfl
    cases he : (W.subdiv.edgePath s(u, v)).edges with
    | nil => exact (hene he).elim
    | cons e es => simp [eRep, he]
  have heRep_inj : ∀ {u₁ v₁ u₂ v₂ : ℕ},
      u₁ ∈ elemWallVerts Q Q → v₁ ∈ elemWallVerts Q Q → (elemWallAdj Q Q).Adj u₁ v₁ →
      u₂ ∈ elemWallVerts Q Q → v₂ ∈ elemWallVerts Q Q → (elemWallAdj Q Q).Adj u₂ v₂ →
      eRep s(u₁, v₁) = eRep s(u₂, v₂) → s(u₁, v₁) = s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ h1 hu₂ hv₂ h2 heq
    by_contra hne
    have hm1 := heRep_mem hu₁ hv₁ h1
    have hm2 := heRep_mem hu₂ hv₂ h2
    rw [heq] at hm1
    exact subdiv_edgePath_edges_disj W hu₁ hv₁ h1 hu₂ hv₂ h2 hne _ hm1 hm2
  -- Underlying wall graph `W_G` inside `G.toGMGraph hG`
  have hW_verts_sub : W.verts ⊆ V(G.toGMGraph hG) := fun v hv => W.verts_lt hv
  have hW_edges_sub : W.edges ⊆ E((G.toGMGraph hG).induce W.verts) := by
    rintro j ⟨u, hu, v, hv, hadj, hj⟩
    have hV := W.subdiv.edgePath_valid u hu v hv hadj
    rcases List.mem_iff_getElem.mp hj with ⟨k, hk, rfl⟩
    obtain ⟨hm, _, hjoin⟩ := hV.1.2.2.2.2 ⟨k, hk⟩
    have hEL := hV.1.2.2.1
    simp only [Fin.getElem_fin] at hjoin
    rw [List.getD_eq_getElem _ _ (by wr_omega : k < (W.subdiv.edgePath s(u, v)).verts.length),
        List.getD_eq_getElem _ _ (by wr_omega : k + 1 < (W.subdiv.edgePath s(u, v)).verts.length)] at hjoin
    have ha : (W.subdiv.edgePath s(u, v)).verts[k]'(by wr_omega) ∈ W.verts :=
      Or.inr ⟨u, hu, v, hv, hadj, List.getElem_mem _⟩
    have hb : (W.subdiv.edgePath s(u, v)).verts[k + 1]'(by wr_omega) ∈ W.verts :=
      Or.inr ⟨u, hu, v, hv, hadj, List.getElem_mem _⟩
    exact ⟨_, _, ⟨hm, hjoin⟩, ha, hb⟩
  let W_G : _root_.Graph ℕ ℕ := ((G.toGMGraph hG).induce W.verts).restrict W.edges
  have hWG_le : W_G ≤ G.toGMGraph hG :=
    ((G.toGMGraph hG).induce W.verts).restrict_le.trans ((G.toGMGraph hG).induce_le hW_verts_sub)
  have hWG_V : V(W_G) = W.verts := rfl
  have hWG_E : E(W_G) = W.edges := Set.inter_eq_right.mpr hW_edges_sub
  -- Base graph `H₀` of branch vertices and virtual edges `eRep s(u, v)`
  let baseV : Set ℕ := W.subdiv.vertMap '' (elemWallVerts Q Q : Set ℕ)
  let baseE : Set ℕ := {e | ∃ u ∈ elemWallVerts Q Q, ∃ v ∈ elemWallVerts Q Q,
    (elemWallAdj Q Q).Adj u v ∧ e = eRep s(u, v)}
  let baseG : _root_.Graph ℕ ℕ :=
    { vertexSet := baseV
      edgeSet := baseE
      IsLink := fun e x y => ∃ u ∈ elemWallVerts Q Q, ∃ v ∈ elemWallVerts Q Q,
        (elemWallAdj Q Q).Adj u v ∧ e = eRep s(u, v) ∧ x = W.subdiv.vertMap u ∧ y = W.subdiv.vertMap v
      isLink_symm := fun e _ => ⟨fun x y ⟨u, hu, v, hv, hadj, he, hx, hy⟩ =>
        ⟨v, hv, u, hu, hadj.symm, he.trans (by rw [Sym2.eq_swap]), hy, hx⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun e x y z w h1 h2 => by
        rcases h1 with ⟨u₁, hu₁, v₁, hv₁, ha₁, he₁, rfl, rfl⟩
        rcases h2 with ⟨u₂, hu₂, v₂, hv₂, ha₂, he₂, rfl, rfl⟩
        have hs := heRep_inj hu₁ hv₁ ha₁ hu₂ hv₂ ha₂ (he₁.symm.trans he₂)
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      edge_mem_iff_exists_isLink := fun e => by
        constructor
        · rintro ⟨u, hu, v, hv, hadj, he⟩; exact ⟨W.subdiv.vertMap u, W.subdiv.vertMap v, u, hu, v, hv, hadj, he, rfl, rfl⟩
        · rintro ⟨_, _, u, hu, v, hv, hadj, he, _, _⟩; exact ⟨u, hu, v, hv, hadj, he⟩
      left_mem_of_isLink := fun e x y ⟨u, hu, _, _, _, _, hx, _⟩ => ⟨u, hu, hx.symm⟩ }
  -- Isomorphism `elementaryWall h_gm ≃ baseG`
  let vEquiv : V(GM13.elementaryWall h_gm) ≃ V(baseG) :=
    Equiv.ofBijective
      (fun p : V(GM13.elementaryWall h_gm) =>
        (⟨W.subdiv.vertMap (gmToElem Q p.1), ⟨gmToElem Q p.1, gmToElem_mem hQ hodd p.2, rfl⟩⟩ : V(baseG)))
      ⟨fun p₁ p₂ heq => by
          have h1 : W.subdiv.vertMap (gmToElem Q p₁.1) = W.subdiv.vertMap (gmToElem Q p₂.1) :=
            congrArg Subtype.val heq
          have h2 : gmToElem Q p₁.1 = gmToElem Q p₂.1 :=
            W.subdiv.vertMap_inj _ (gmToElem_mem hQ hodd p₁.2) _ (gmToElem_mem hQ hodd p₂.2) h1
          exact Subtype.ext (by rw [← elemToGM_gmToElem hQ p₁.2, ← elemToGM_gmToElem hQ p₂.2, h2]),
       fun ⟨x, ⟨u, hu, hux⟩⟩ =>
          ⟨⟨elemToGM Q u, elemToGM_mem hQ hodd hu⟩,
           Subtype.ext (by dsimp only; rw [gmToElem_elemToGM hQ hu, hux])⟩⟩
  let eToFun : E(GM13.elementaryWall h_gm) → E(baseG) := fun e =>
    ⟨Sym2.lift ⟨fun p q => eRep s(gmToElem Q p, gmToElem Q q),
      fun p q => by dsimp only; rw [Sym2.eq_swap]⟩ e.1, by
      rcases e.2 with ⟨p, q, hadj, heq⟩
      rw [heq]
      have h' := (gmToElem_adj_iff hQ hodd).mp hadj
      exact ⟨gmToElem Q p, gmToElem_mem hQ hodd h'.1, gmToElem Q q, gmToElem_mem hQ hodd h'.2.1, h'.2.2, rfl⟩⟩
  have heToFun_eq : ∀ (e₀ : Sym2 (ℕ × ℕ)) (he₀ : e₀ ∈ E(GM13.elementaryWall h_gm)) (p q : ℕ × ℕ),
      e₀ = s(p, q) → (eToFun ⟨e₀, he₀⟩).1 = eRep s(gmToElem Q p, gmToElem Q q) := by
    intro e₀ he₀ p q heq
    subst heq; rfl
  let eEquiv : E(GM13.elementaryWall h_gm) ≃ E(baseG) :=
    Equiv.ofBijective eToFun
      ⟨fun e₁ e₂ heq => by
          rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
          rcases he₁ with ⟨p₁, q₁, ha₁, rfl⟩; rcases he₂ with ⟨p₂, q₂, ha₂, rfl⟩
          have h1' := (gmToElem_adj_iff hQ hodd).mp ha₁
          have h2' := (gmToElem_adj_iff hQ hodd).mp ha₂
          have hval : eRep s(gmToElem Q p₁, gmToElem Q q₁) = eRep s(gmToElem Q p₂, gmToElem Q q₂) :=
            congrArg Subtype.val heq
          have hsym := heRep_inj (gmToElem_mem hQ hodd h1'.1) (gmToElem_mem hQ hodd h1'.2.1) h1'.2.2
            (gmToElem_mem hQ hodd h2'.1) (gmToElem_mem hQ hodd h2'.2.1) h2'.2.2 hval
          apply Subtype.ext
          change s(p₁, q₁) = s(p₂, q₂)
          rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hp : p₁ = p₂ := by rw [← elemToGM_gmToElem hQ h1'.1, ← elemToGM_gmToElem hQ h2'.1, ha]
            have hq : q₁ = q₂ := by rw [← elemToGM_gmToElem hQ h1'.2.1, ← elemToGM_gmToElem hQ h2'.2.1, hb]
            rw [hp, hq]
          · have hp : p₁ = q₂ := by rw [← elemToGM_gmToElem hQ h1'.1, ← elemToGM_gmToElem hQ h2'.2.1, ha]
            have hq : q₁ = p₂ := by rw [← elemToGM_gmToElem hQ h1'.2.1, ← elemToGM_gmToElem hQ h2'.1, hb]
            rw [hp, hq, Sym2.eq_swap],
       fun ⟨e, ⟨u, hu, v, hv, hadj, he⟩⟩ => by
          have hpq : GM13.elementaryWallAdj h_gm (elemToGM Q u) (elemToGM Q v) :=
            (gmToElem_adj_iff hQ hodd).mpr ⟨elemToGM_mem hQ hodd hu, elemToGM_mem hQ hodd hv, by
              rw [gmToElem_elemToGM hQ hu, gmToElem_elemToGM hQ hv]; exact hadj⟩
          refine ⟨⟨s(elemToGM Q u, elemToGM Q v), ⟨_, _, hpq, rfl⟩⟩, Subtype.ext ?_⟩
          change eRep s(gmToElem Q (elemToGM Q u), gmToElem Q (elemToGM Q v)) = e
          rw [gmToElem_elemToGM hQ hu, gmToElem_elemToGM hQ hv, he]⟩
  have heEquiv_eq : ∀ (e₀ : Sym2 (ℕ × ℕ)) (he₀ : e₀ ∈ E(GM13.elementaryWall h_gm)) (p q : ℕ × ℕ),
      e₀ = s(p, q) → (eEquiv ⟨e₀, he₀⟩).1 = eRep s(gmToElem Q p, gmToElem Q q) :=
    fun e₀ he₀ p q heq => heToFun_eq e₀ he₀ p q heq
  let bIso : Iso (GM13.elementaryWall h_gm) baseG :=
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      isLink_iff := fun e x y => by
        constructor
        · rintro ⟨hadj, heq⟩
          rw [heEquiv_eq e.1 e.2 x.1 y.1 heq]
          have h' := (gmToElem_adj_iff hQ hodd).mp hadj
          exact ⟨gmToElem Q x.1, gmToElem_mem hQ hodd h'.1, gmToElem Q y.1, gmToElem_mem hQ hodd h'.2.1,
            h'.2.2, rfl, rfl, rfl⟩
        · rintro ⟨u, hu, v, hv, hadj, heq, hx, hy⟩
          have hu_eq : u = gmToElem Q x.1 := W.subdiv.vertMap_inj u hu _ (gmToElem_mem hQ hodd x.2) hx.symm
          have hv_eq : v = gmToElem Q y.1 := W.subdiv.vertMap_inj v hv _ (gmToElem_mem hQ hodd y.2) hy.symm
          subst hu_eq hv_eq
          have hadj_gm : GM13.elementaryWallAdj h_gm x.1 y.1 :=
            (gmToElem_adj_iff hQ hodd).mpr ⟨x.2, y.2, hadj⟩
          refine ⟨hadj_gm, ?_⟩
          rcases e with ⟨e₀, ⟨p, q, hpq, rfl⟩⟩
          have h' := (gmToElem_adj_iff hQ hodd).mp hpq
          rw [heEquiv_eq s(p, q) ⟨p, q, hpq, rfl⟩ p q rfl] at heq
          have hsym := heRep_inj (gmToElem_mem hQ hodd h'.1) (gmToElem_mem hQ hodd h'.2.1) h'.2.2
            (gmToElem_mem hQ hodd x.2) (gmToElem_mem hQ hodd y.2) hadj heq
          change s(p, q) = s(x.1, y.1)
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' : p = x.1 := by rw [← elemToGM_gmToElem hQ h'.1, ← elemToGM_gmToElem hQ x.2, h1]
            have h2' : q = y.1 := by rw [← elemToGM_gmToElem hQ h'.2.1, ← elemToGM_gmToElem hQ y.2, h2]
            rw [h1', h2']
          · have h1' : p = y.1 := by rw [← elemToGM_gmToElem hQ h'.1, ← elemToGM_gmToElem hQ y.2, h1]
            have h2' : q = x.1 := by rw [← elemToGM_gmToElem hQ h'.2.1, ← elemToGM_gmToElem hQ x.2, h2]
            rw [h1', h2', Sym2.eq_swap] }
  -- Subdivision paths `subP e` for `e ∈ E(baseG)`
  let subP : ℕ → _root_.Graph ℕ ℕ := fun e =>
    if he : e ∈ E(baseG) then
      let u := he.choose
      let hu := he.choose_spec.1
      let v := he.choose_spec.2.choose
      let hv := he.choose_spec.2.choose_spec.1
      let hadj := he.choose_spec.2.choose_spec.2.1
      (W.subdiv.edgePath s(u, v)).toGMSubgraph G hG (W.subdiv.edgePath_valid u hu v hv hadj).1
    else W_G
  have hsubP_spec : ∀ {u v : ℕ} (hu : u ∈ elemWallVerts Q Q) (hv : v ∈ elemWallVerts Q Q)
      (hadj : (elemWallAdj Q Q).Adj u v),
      subP (eRep s(u, v)) =
        (W.subdiv.edgePath s(u, v)).toGMSubgraph G hG (W.subdiv.edgePath_valid u hu v hv hadj).1 := by
    intro u v hu hv hadj
    have he : eRep s(u, v) ∈ E(baseG) := ⟨u, hu, v, hv, hadj, rfl⟩
    dsimp only [subP]
    simp only [he, ↓reduceDIte]
    wr_set u' := he.choose
    have hu' := he.choose_spec.1
    wr_set v' := he.choose_spec.2.choose
    have hv' := he.choose_spec.2.choose_spec.1
    have huv' := he.choose_spec.2.choose_spec.2.1
    have heq := he.choose_spec.2.choose_spec.2.2
    have hsym : s(u', v') = s(u, v) := heRep_inj hu' hv' huv' hu hv hadj heq.symm
    have hcong : ∀ (e₁ e₂ : Sym2 ℕ) (h1 : (W.subdiv.edgePath e₁).IsPathIn G {x | x < G.n} {e | e < G.m})
        (h2 : (W.subdiv.edgePath e₂).IsPathIn G {x | x < G.n} {e | e < G.m}),
        e₁ = e₂ → (W.subdiv.edgePath e₁).toGMSubgraph G hG h1 = (W.subdiv.edgePath e₂).toGMSubgraph G hG h2 := by
      intro _ _ _ _ rfl; rfl
    exact hcong s(u', v') s(u, v) _ _ hsym
  have hsubP_le_WG : ∀ {u v : ℕ} (hu : u ∈ elemWallVerts Q Q) (hv : v ∈ elemWallVerts Q Q)
      (hadj : (elemWallAdj Q Q).Adj u v),
      (W.subdiv.edgePath s(u, v)).toGMSubgraph G hG (W.subdiv.edgePath_valid u hu v hv hadj).1 ≤ W_G := by
    intro u v hu hv hadj
    have hV := W.subdiv.edgePath_valid u hu v hv hadj
    wr_set P_gm := (W.subdiv.edgePath s(u, v)).toGMSubgraph G hG hV.1
    have hP_le_G : P_gm ≤ G.toGMGraph hG := (Path.toGMSubgraph_isGraphPathWithEnds hG hV.1).1
    have hPV : V(P_gm) ⊆ W.verts := by
      intro x hx
      rw [Path.vertexSet_toGMSubgraph hG hV.1] at hx
      exact Or.inr ⟨u, hu, v, hv, hadj, hx⟩
    have hPE : E(P_gm) ⊆ W.edges := by
      intro j hj
      rw [Path.edgeSet_toGMSubgraph hG hV.1] at hj
      exact ⟨u, hu, v, hv, hadj, hj⟩
    refine ⟨hPV, fun j x y hlink => ?_⟩
    have hlink_G : (G.toGMGraph hG).IsLink j x y := hlink.mono hP_le_G
    rw [show W_G = ((G.toGMGraph hG).induce W.verts).restrict W.edges from rfl,
        _root_.Graph.restrict_isLink, _root_.Graph.induce_isLink]
    exact ⟨hPE hlink.edge_mem, hlink_G, hPV hlink.left_mem, hPV hlink.right_mem⟩
  let W_gm : GM13.Wall ℕ ℕ :=
    { graph := W_G
      height := h_gm
      two_le_height := h2
      even_height := heven
      baseGraph := baseG
      baseIso := bIso
      subdivisionPaths := subP
      base_verts_subset := by
        rintro x ⟨u, hu, rfl⟩; exact Or.inl ⟨u, hu, rfl⟩
      path_of_edge := by
        rintro e ⟨u, hu, v, hv, hadj, rfl⟩
        have hV := W.subdiv.edgePath_valid u hu v hv hadj
        have hne_uv : W.subdiv.vertMap u ≠ W.subdiv.vertMap v := fun h => hadj.ne (W.subdiv.vertMap_inj u hu v hv h)
        have hpath_G := Path.toGMSubgraph_isGraphPathWithEnds hG hV.1
        have hpath_W := isGraphPathWithEnds_of_le (hsubP_le_WG hu hv hadj) hpath_G
        have hsub_eq := hsubP_spec hu hv hadj
        have hpath_uv : GM09.IsGraphPathWithEnds W_G (subP (eRep s(u, v))) (W.subdiv.vertMap u) (W.subdiv.vertMap v) := by
          rw [hsub_eq]
          have hcast : ∀ {a b a' b' : ℕ} {P : _root_.Graph ℕ ℕ},
              GM09.IsGraphPathWithEnds W_G P a b → a = a' → b = b' → GM09.IsGraphPathWithEnds W_G P a' b' := by
            rintro _ _ _ _ _ h rfl rfl; exact h
          rcases hV.2 with ⟨hf, hl⟩ | ⟨hf, hl⟩
          · exact hcast hpath_W hf hl
          · exact hcast hpath_W.symm hl hf
        have hEne : E(subP (eRep s(u, v))).Nonempty := by
          rw [hsub_eq, Path.edgeSet_toGMSubgraph hG hV.1]
          exact ⟨eRep s(u, v), heRep_mem hu hv hadj⟩
        have hinter : V(subP (eRep s(u, v))) ∩ V(baseG) = {W.subdiv.vertMap u, W.subdiv.vertMap v} := by
          rw [hsub_eq, Path.vertexSet_toGMSubgraph hG hV.1]
          ext x
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hxP, ⟨w, hw, rfl⟩⟩
            by_cases hf : W.subdiv.vertMap w = (W.subdiv.edgePath s(u, v)).first
            · rcases hV.2 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl (hf.trans h1)
              · exact Or.inr (hf.trans h1)
            · by_cases hl : W.subdiv.vertMap w = (W.subdiv.edgePath s(u, v)).last
              · rcases hV.2 with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact Or.inr (hl.trans h2)
                · exact Or.inl (hl.trans h2)
              · exfalso
                have hin : W.subdiv.vertMap w ∈ (W.subdiv.edgePath s(u, v)).inner := by
                  rcases List.mem_iff_getElem.mp hxP with ⟨k, hk, hgk⟩
                  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by
                    apply hf
                    have hfirst_e : (W.subdiv.edgePath s(u, v)).verts[0]'(List.length_pos_of_ne_nil hV.1.1) =
                        (W.subdiv.edgePath s(u, v)).first := by
                      have h0 : ∀ (l : List ℕ) (hne : l ≠ []), l[0]'(List.length_pos_of_ne_nil hne) = l.headD 0 := by
                        intro l hne; cases l with | nil => exact (hne rfl).elim | cons a as => rfl
                      exact h0 _ hV.1.1
                    have hget0 : (W.subdiv.edgePath s(u, v)).verts[0]'(List.length_pos_of_ne_nil hV.1.1) =
                        (W.subdiv.edgePath s(u, v)).verts[k]'hk := by congr 1; exact h0.symm
                    exact (hget0.trans hgk).symm.trans hfirst_e
                  have hkl : k + 1 < (W.subdiv.edgePath s(u, v)).verts.length := by
                    by_contra hge; have hkeq : k = (W.subdiv.edgePath s(u, v)).verts.length - 1 := by wr_omega
                    apply hl
                    have hlast_e : (W.subdiv.edgePath s(u, v)).verts[(W.subdiv.edgePath s(u, v)).verts.length - 1]'(by wr_omega) =
                        (W.subdiv.edgePath s(u, v)).last := by
                      unfold Path.last
                      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
                    rw [← hlast_e, ← hgk]; congr 1
                  unfold Path.inner; rw [List.mem_iff_getElem]
                  refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
                  rw [List.getElem_dropLast, List.getElem_tail]
                  have : k - 1 + 1 = k := by wr_omega
                  simpa only [this] using hgk
                exact W.subdiv.inner_disjoint_verts u hu v hv hadj w hw hin
          · rintro (rfl | rfl)
            · have hmem : W.subdiv.vertMap u ∈ (W.subdiv.edgePath s(u, v)).verts := by
                rcases hV.2 with ⟨h1, _⟩ | ⟨_, h2⟩
                · rw [← h1]; cases hp : (W.subdiv.edgePath s(u, v)).verts with
                  | nil => exact (hV.1.1 hp).elim
                  | cons a as => simp [Path.first, hp]
                · rw [← h2]; have hne := hV.1.1
                  have hl := List.getLast_mem hne
                  have hle : (W.subdiv.edgePath s(u, v)).verts.getLast hne = (W.subdiv.edgePath s(u, v)).last := by
                    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
                  exact hle ▸ hl
              exact ⟨hmem, ⟨u, hu, rfl⟩⟩
            · have hmem : W.subdiv.vertMap v ∈ (W.subdiv.edgePath s(u, v)).verts := by
                rcases hV.2 with ⟨_, h2⟩ | ⟨h1, _⟩
                · rw [← h2]; have hne := hV.1.1
                  have hl := List.getLast_mem hne
                  have hle : (W.subdiv.edgePath s(u, v)).verts.getLast hne = (W.subdiv.edgePath s(u, v)).last := by
                    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
                  exact hle ▸ hl
                · rw [← h1]; cases hp : (W.subdiv.edgePath s(u, v)).verts with
                  | nil => exact (hV.1.1 hp).elim
                  | cons a as => simp [Path.first, hp]
              exact ⟨hmem, ⟨v, hv, rfl⟩⟩
        exact ⟨W.subdiv.vertMap u, W.subdiv.vertMap v, ⟨u, hu, v, hv, hadj, rfl, rfl, rfl⟩,
          hpath_uv, hEne, hinter⟩
      paths_disjoint := by
        rintro e₁ ⟨u₁, hu₁, v₁, hv₁, ha₁, rfl⟩ e₂ ⟨u₂, hu₂, v₂, hv₂, ha₂, rfl⟩ hne
        have hsym_ne : s(u₁, v₁) ≠ s(u₂, v₂) := fun h => hne (by rw [h])
        rw [hsubP_spec hu₁ hv₁ ha₁, hsubP_spec hu₂ hv₂ ha₂]
        have hV₁ := W.subdiv.edgePath_valid u₁ hu₁ v₁ hv₁ ha₁
        have hV₂ := W.subdiv.edgePath_valid u₂ hu₂ v₂ hv₂ ha₂
        rw [Path.edgeSet_toGMSubgraph hG hV₁.1, Path.edgeSet_toGMSubgraph hG hV₂.1,
            Path.vertexSet_toGMSubgraph hG hV₁.1, Path.vertexSet_toGMSubgraph hG hV₂.1]
        refine ⟨Set.disjoint_left.mpr (subdiv_edgePath_edges_disj W hu₁ hv₁ ha₁ hu₂ hv₂ ha₂ hsym_ne), ?_⟩
        rintro x ⟨hx1, hx2⟩
        by_cases hf : x = (W.subdiv.edgePath s(u₁, v₁)).first
        · rcases hV₁.2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ⟨u₁, hu₁, (hf.trans h1).symm⟩
          · exact ⟨v₁, hv₁, (hf.trans h1).symm⟩
        · by_cases hl : x = (W.subdiv.edgePath s(u₁, v₁)).last
          · rcases hV₁.2 with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact ⟨v₁, hv₁, (hl.trans h2).symm⟩
            · exact ⟨u₁, hu₁, (hl.trans h2).symm⟩
          · exfalso
            have hin : x ∈ (W.subdiv.edgePath s(u₁, v₁)).inner := by
              rcases List.mem_iff_getElem.mp hx1 with ⟨k, hk, hgk⟩
              have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by
                apply hf
                have hfirst_e : (W.subdiv.edgePath s(u₁, v₁)).verts[0]'(List.length_pos_of_ne_nil hV₁.1.1) =
                    (W.subdiv.edgePath s(u₁, v₁)).first := by
                  have h0 : ∀ (l : List ℕ) (hne : l ≠ []), l[0]'(List.length_pos_of_ne_nil hne) = l.headD 0 := by
                    intro l hne; cases l with | nil => exact (hne rfl).elim | cons a as => rfl
                  exact h0 _ hV₁.1.1
                have hget0 : (W.subdiv.edgePath s(u₁, v₁)).verts[0]'(List.length_pos_of_ne_nil hV₁.1.1) =
                    (W.subdiv.edgePath s(u₁, v₁)).verts[k]'hk := by congr 1; exact h0.symm
                exact (hget0.trans hgk).symm.trans hfirst_e
              have hkl : k + 1 < (W.subdiv.edgePath s(u₁, v₁)).verts.length := by
                by_contra hge; have hkeq : k = (W.subdiv.edgePath s(u₁, v₁)).verts.length - 1 := by wr_omega
                apply hl
                have hlast_e : (W.subdiv.edgePath s(u₁, v₁)).verts[(W.subdiv.edgePath s(u₁, v₁)).verts.length - 1]'(by wr_omega) =
                    (W.subdiv.edgePath s(u₁, v₁)).last := by
                  unfold Path.last
                  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
                rw [← hlast_e, ← hgk]; congr 1
              unfold Path.inner; rw [List.mem_iff_getElem]
              refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
              rw [List.getElem_dropLast, List.getElem_tail]
              have : k - 1 + 1 = k := by wr_omega
              simpa only [this] using hgk
            exact W.subdiv.edgePath_disjoint u₁ hu₁ v₁ hv₁ ha₁ u₂ hu₂ v₂ hv₂ ha₂ hsym_ne x hin hx2
      vertexSet_eq := by
        ext x
        rw [hWG_V]
        simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
        constructor
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hx⟩)
          · exact Or.inl ⟨u, hu, rfl⟩
          · refine Or.inr ⟨eRep s(u, v), ⟨u, hu, v, hv, hadj, rfl⟩, ?_⟩
            rw [hsubP_spec hu hv hadj, Path.vertexSet_toGMSubgraph hG (W.subdiv.edgePath_valid u hu v hv hadj).1]
            exact hx
        · rintro (⟨u, hu, rfl⟩ | ⟨e, ⟨u, hu, v, hv, hadj, rfl⟩, hx⟩)
          · exact Or.inl ⟨u, hu, rfl⟩
          · rw [hsubP_spec hu hv hadj, Path.vertexSet_toGMSubgraph hG (W.subdiv.edgePath_valid u hu v hv hadj).1] at hx
            exact Or.inr ⟨u, hu, v, hv, hadj, hx⟩
      edgeSet_eq := by
        ext j
        rw [hWG_E]
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨u, hu, v, hv, hadj, hj⟩
          refine ⟨eRep s(u, v), ⟨u, hu, v, hv, hadj, rfl⟩, ?_⟩
          rw [hsubP_spec hu hv hadj, Path.edgeSet_toGMSubgraph hG (W.subdiv.edgePath_valid u hu v hv hadj).1]
          exact hj
        · rintro ⟨e, ⟨u, hu, v, hv, hadj, rfl⟩, hj⟩
          rw [hsubP_spec hu hv hadj, Path.edgeSet_toGMSubgraph hG (W.subdiv.edgePath_valid u hu v hv hadj).1] at hj
          exact ⟨u, hu, v, hv, hadj, hj⟩ }
  refine ⟨W_gm, rfl, hWG_le, hWG_V, hWG_E, fun p hp => rfl, ?_⟩
  intro e₀ he₀ p q heq hadj
  have h' := (gmToElem_adj_iff hQ hodd).mp hadj
  have he_val : (W_gm.baseIso.edgeEquiv ⟨e₀, he₀⟩).1 = eRep s(gmToElem Q p, gmToElem Q q) :=
    heEquiv_eq e₀ he₀ p q heq
  change V(subP (W_gm.baseIso.edgeEquiv ⟨e₀, he₀⟩).1) = _ ∧ E(subP (W_gm.baseIso.edgeEquiv ⟨e₀, he₀⟩).1) = _
  rw [he_val, hsubP_spec (gmToElem_mem hQ hodd h'.1) (gmToElem_mem hQ hodd h'.2.1) h'.2.2,
      Path.vertexSet_toGMSubgraph, Path.edgeSet_toGMSubgraph]
  exact ⟨rfl, rfl⟩

/-! ## Transferring flat dividing subwalls from `GM13` back to `MinorDecomp.Wall` -/

public lemma gm13_subwall_branch_eq {W_gm H' : GM13.Wall ℕ ℕ}
    {i j : ℕ} (hi : Even i) (hj : Even j)
    (hh_le : H'.height ≤ W_gm.height)
    (hi_le : i ≤ 2 * W_gm.height - 2 * H'.height) (hj_le : j ≤ W_gm.height - H'.height)
    (hbranch : ∀ (p : ℕ × ℕ) (hp' : p ∈ GM13.elementaryWallVerts H'.height)
      (hp : GM13.wallShift i j p ∈ GM13.elementaryWallVerts W_gm.height),
      H'.branchVertex p hp' = W_gm.branchVertex (GM13.wallShift i j p) hp)
    (_hsubP : H'.subdivisionPaths = W_gm.subdivisionPaths)
    (hbaseG : H'.baseGraph = W_gm.baseGraph.induce
      ((fun p : GM13.elementaryWallVerts W_gm.height => (W_gm.baseIso.vertexEquiv p).1) ''
        {p : GM13.elementaryWallVerts W_gm.height |
          ∃ q ∈ GM13.elementaryWallVerts H'.height, p.1 = GM13.wallShift i j q}))
    {p q : ℕ × ℕ} (hadj : GM13.elementaryWallAdj H'.height p q) :
    have hshift_p : GM13.wallShift i j p ∈ GM13.elementaryWallVerts W_gm.height := by
      rcases hadj.1 with ⟨hp1, hp2, hne0, hnel⟩
      dsimp only [GM13.elementaryWallVerts, GM13.wallShift, Set.mem_ofPred_eq]
      refine ⟨by wr_omega, by wr_omega, ?_, ?_⟩
      · intro h; exact hne0 (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
          (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
      · intro h; exact hnel (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
          (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
    have hshift_q : GM13.wallShift i j q ∈ GM13.elementaryWallVerts W_gm.height := by
      rcases hadj.2.1 with ⟨hq1, hq2, hne0, hnel⟩
      dsimp only [GM13.elementaryWallVerts, GM13.wallShift, Set.mem_ofPred_eq]
      refine ⟨by wr_omega, by wr_omega, ?_, ?_⟩
      · intro h; exact hne0 (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
          (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
      · intro h; exact hnel (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
          (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
    have hshift_adj : GM13.elementaryWallAdj W_gm.height (GM13.wallShift i j p) (GM13.wallShift i j q) := by
      refine ⟨hshift_p, hshift_q, ?_⟩
      rcases hi with ⟨ki, rfl⟩; rcases hj with ⟨kj, rfl⟩
      rcases hadj.2.2 with ⟨hy, hx⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨by dsimp [GM13.wallShift]; wr_omega, by dsimp [GM13.wallShift]; wr_omega⟩
      · refine Or.inr ⟨by dsimp [GM13.wallShift]; wr_omega, ?_⟩
        rcases hy with ⟨hs, ⟨m, hm⟩⟩ | ⟨hs, ⟨m, hm⟩⟩
        · exact Or.inl ⟨by dsimp [GM13.wallShift]; wr_omega, ⟨m + ki + kj, by dsimp [GM13.wallShift]; wr_omega⟩⟩
        · exact Or.inr ⟨by dsimp [GM13.wallShift]; wr_omega, ⟨m + ki + kj, by dsimp [GM13.wallShift]; wr_omega⟩⟩
    have he' : s(p, q) ∈ E(GM13.elementaryWall H'.height) := ⟨p, q, hadj, rfl⟩
    have heW : s(GM13.wallShift i j p, GM13.wallShift i j q) ∈ E(GM13.elementaryWall W_gm.height) :=
      ⟨GM13.wallShift i j p, GM13.wallShift i j q, hshift_adj, rfl⟩
    (H'.baseIso.edgeEquiv ⟨s(p, q), he'⟩).1 =
      (W_gm.baseIso.edgeEquiv ⟨s(GM13.wallShift i j p, GM13.wallShift i j q), heW⟩).1 := by
  intro hshift_p hshift_q hshift_adj he' heW
  -- Both edges link the same pair of vertices in `W_gm.baseGraph`, and `W_gm.baseGraph ≃ elementaryWall` is simple!
  have hlink_H' : H'.baseGraph.IsLink (H'.baseIso.edgeEquiv ⟨s(p, q), he'⟩).1
      (H'.branchVertex p hadj.1) (H'.branchVertex q hadj.2.1) :=
    (H'.baseIso.isLink_iff ⟨s(p, q), he'⟩ ⟨p, hadj.1⟩ ⟨q, hadj.2.1⟩).mp ⟨hadj, rfl⟩
  have hlink_ind : (W_gm.baseGraph.induce
      ((fun p : GM13.elementaryWallVerts W_gm.height => (W_gm.baseIso.vertexEquiv p).1) ''
        {p : GM13.elementaryWallVerts W_gm.height |
          ∃ q ∈ GM13.elementaryWallVerts H'.height, p.1 = GM13.wallShift i j q})).IsLink
      (H'.baseIso.edgeEquiv ⟨s(p, q), he'⟩).1
      (H'.branchVertex p hadj.1) (H'.branchVertex q hadj.2.1) :=
    hbaseG ▸ hlink_H'
  rw [hbranch p hadj.1 hshift_p, hbranch q hadj.2.1 hshift_q] at hlink_ind
  have hlink_W1 : W_gm.baseGraph.IsLink (H'.baseIso.edgeEquiv ⟨s(p, q), he'⟩).1
      (W_gm.branchVertex (GM13.wallShift i j p) hshift_p)
      (W_gm.branchVertex (GM13.wallShift i j q) hshift_q) := by
    rw [_root_.Graph.induce_isLink] at hlink_ind
    exact hlink_ind.1
  let e1 : E(GM13.elementaryWall W_gm.height) :=
    W_gm.baseIso.edgeEquiv.symm ⟨(H'.baseIso.edgeEquiv ⟨s(p, q), he'⟩).1, hlink_W1.edge_mem⟩
  have hlink_e1 : (GM13.elementaryWall W_gm.height).IsLink e1.1
      (GM13.wallShift i j p) (GM13.wallShift i j q) := by
    rw [W_gm.baseIso.isLink_iff e1 ⟨GM13.wallShift i j p, hshift_p⟩ ⟨GM13.wallShift i j q, hshift_q⟩]
    simpa [e1, GM13.Wall.branchVertex] using hlink_W1
  have he1_eq : e1 = ⟨s(GM13.wallShift i j p, GM13.wallShift i j q), heW⟩ :=
    Subtype.ext hlink_e1.2
  have := congrArg (fun x => (W_gm.baseIso.edgeEquiv x).1) he1_eq
  simpa [e1] using this

/-! ## Proof of Claim 13.A -/

public section

/-- **Claim 13.A** (Section 13, `claim:flat-wall` — Flat Wall Theorem via Graph Minors XIII, (9.6)):
for all `p : ℕ` and `h ≥ 3`, setting `Q := claim13AHeight p h` (explicit, computable, odd, `Q > h`),
for every valid graph `G` with no `K_p` minor and every `Q × Q` wall `W` in `G`, there exist a set
`Z ⊆ V(G)` of at most `p.choose 2` vertices and `p ^ 2` pairwise vertex-disjoint proper `h × h`
subwalls `W_sub : Fin (p ^ 2) → Wall G h h` of `W`, all disjoint from `Z`, such that in `G - Z`
every `W_sub a` is flat, its compass meets `V(W)` only inside `V(W_sub a)`, and the compasses of
distinct `W_sub a` are pairwise disjoint. -/
theorem claim_13_A
    {G : Graph} (hG : G.IsValid) {p h : ℕ} (hh : 3 ≤ h)
    (hnoKp : ¬ (Wall.completeGraph p).HasMinor G)
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h)) :
    ∃ (Z : Finset ℕ) (W_sub : Fin (p ^ 2) → Wall G h h)
      (hdisjZ : ∀ a : Fin (p ^ 2), Disjoint (W_sub a).verts (Z : Set ℕ)),
      (∀ v ∈ Z, v < G.n) ∧
      Z.card ≤ p.choose 2 ∧
      Pairwise (fun a b : Fin (p ^ 2) => Disjoint (W_sub a).verts (W_sub b).verts) ∧
      (∀ a : Fin (p ^ 2), (W_sub a).IsProperSubwall W) ∧
      (∀ a : Fin (p ^ 2), ((W_sub a).toDeleteVerts (hdisjZ a)).IsFlat) ∧
      (∀ a : Fin (p ^ 2), ((W_sub a).toDeleteVerts (hdisjZ a)).compassVerts ∩ W.verts ⊆ (W_sub a).verts) ∧
      Pairwise (fun a b : Fin (p ^ 2) =>
        Disjoint ((W_sub a).toDeleteVerts (hdisjZ a)).compassVerts
                 ((W_sub b).toDeleteVerts (hdisjZ b)).compassVerts) := by
  classical
  let Q := claim13AHeight p h
  have hQ3 : 3 ≤ Q := claim13AHeight_ge_three p h
  have hQodd : Odd Q := claim13AHeight_odd p h
  obtain ⟨W_gm, hWgm_h, hWgm_le, hWgm_V, hWgm_E, hWgm_branch, hWgm_subP⟩ :=
    W.toGM13Wall hG hQ3 hQodd
  have hh'_ge2 : 2 ≤ 2 * (h + 1) := by wr_omega
  have hh'_even : Even (2 * (h + 1)) := ⟨h + 1, by wr_omega⟩
  have h96 := GraphMinor.GM13.theorem_9_6_explicit p (p ^ 2) (2 * (h + 1)) hh'_ge2 hh'_even
  have hWgm_heq : W_gm.height = GraphMinor.GM13.theorem_9_6_boundH p (p ^ 2) (2 * (h + 1)) := by
    have hQ_def : Q = 1 + GraphMinor.GM13.theorem_9_6_boundH p (p ^ 2) (2 * (h + 1)) := rfl
    wr_omega
  rcases h96.2.2 hWgm_le hWgm_heq with hModel | ⟨X, H_flat, hX_sub, hX_fin, hX_card, hH_disj, hH_spec⟩
  · exact (hnoKp (hasMinor_completeGraph_of_gm13 hG hModel)).elim
  · let Z : Finset ℕ := hX_fin.toFinset
    have hZ_lt : ∀ v ∈ Z, v < G.n := fun v hv => hX_sub (hX_fin.mem_toFinset.mp hv)
    have hZ_card : Z.card ≤ p.choose 2 := by
      change hX_fin.toFinset.card ≤ p.choose 2
      have := Set.ncard_eq_toFinset_card X hX_fin; wr_omega
    let G' : _root_.Graph ℕ ℕ :=
      GM09.subgraphUnion (G.toGMGraph hG) ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ X)) W_gm.graph
    have hle_ind : (G.toGMGraph hG).induce (V(G.toGMGraph hG) \ X) ≤ G.toGMGraph hG :=
      (G.toGMGraph hG).induce_le Set.sdiff_subset
    have hWgm_le_G' : W_gm.graph ≤ G' := GM09.le_subgraphUnion_right hle_ind hWgm_le
    let Q' : ℕ := 2 * h + 3
    -- For each `a : Fin (p ^ 2)`, extract `W_mid a : Wall G Q' Q'` matching `H_flat a`!
    have hmid_ex : ∀ a : Fin (p ^ 2),
        ∃ (W_mid : Wall G Q' Q'),
          W_mid.IsProperSubwall W ∧
          W_mid.verts = V((H_flat a).graph) ∧
          W_mid.perimeterVerts = V((H_flat a).perimeter) ∧
          W_mid.insideVerts = (H_flat a).insideVerts ∧
          W_mid.corner 0 = (H_flat a).corner 3 ∧
          W_mid.corner 1 = (H_flat a).corner 0 ∧
          W_mid.corner 2 = (H_flat a).corner 1 ∧
          W_mid.corner 3 = (H_flat a).corner 2 := by
      intro a
      obtain ⟨hsub_a, hh_a, _, _, _⟩ := hH_spec a
      obtain ⟨i_gm, j_gm, hi_ev, hj_ev, hi_le, hj_le, hbranch_a, hsubP_a, hbaseG_a⟩ := hsub_a.exists_shift
      have hQ'_eq : Q' - 1 = (H_flat a).height := by rw [hh_a]; dsimp [Q']; wr_omega
      have hQ'_odd : Odd Q' := ⟨h + 1, by dsimp [Q']; wr_omega⟩
      have hQ'3 : 3 ≤ Q' := by dsimp [Q']; wr_omega
      have hi_le' : i_gm ≤ 2 * (Q - 1) - 2 * (Q' - 1) := by rw [← hWgm_h, hQ'_eq]; exact hi_le
      have hj_le' : j_gm ≤ (Q - 1) - (Q' - 1) := by rw [← hWgm_h, hQ'_eq]; exact hj_le
      have hQ'_le_Q : Q' ≤ Q := by have := hsub_a.height_le; wr_omega
      let r₀ : ℕ := j_gm
      let j₀ : ℕ := 2 * Q - 2 * Q' - i_gm
      have hpar : r₀ % 2 = j₀ % 2 := by
        rcases hi_ev with ⟨ki, rfl⟩; rcases hj_ev with ⟨kj, rfl⟩
        dsimp [r₀, j₀]; wr_omega
      have hrh : r₀ + Q' ≤ Q := by dsimp [r₀]; wr_omega
      have hjr : j₀ + 2 * Q' ≤ 2 * Q := by dsimp [j₀]; wr_omega
      have hnc_shift : ∀ i j, i < Q' → j < 2 * Q' → isElemWallCorner Q' Q' i j = false →
          isElemWallCorner Q Q (r₀ + i) (j₀ + j) = false := by
        intro i j hi hj hnc
        have hu' : gridVertex (2 * Q') i j ∈ elemWallVerts Q' Q' :=
          gridVertex_mem_elemWallVerts hi hj hnc
        have hp' : elemToGM Q' (gridVertex (2 * Q') i j) ∈ GM13.elementaryWallVerts (H_flat a).height := by
          rw [← hQ'_eq]; exact elemToGM_mem hQ'3 hQ'_odd hu'
        have hpos' : 0 < 2 * Q' := by wr_omega
        have heq_p' : elemToGM Q' (gridVertex (2 * Q') i j) = (2 * Q' - 1 - j, i) := by
          dsimp [elemToGM, gridVertex]
          rw [show i * (2 * Q') + j = j + (2 * Q') * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
              Nat.add_mul_div_left _ _ hpos', Nat.div_eq_of_lt hj, Nat.zero_add]
        rw [heq_p'] at hp'
        have hshift_mem : GM13.wallShift i_gm j_gm (2 * Q' - 1 - j, i) ∈ GM13.elementaryWallVerts (Q - 1) := by
          rcases hp' with ⟨h1, h2, hne0, hnel⟩
          dsimp only [GM13.elementaryWallVerts, GM13.wallShift, Set.mem_ofPred_eq]
          refine ⟨by wr_omega, by wr_omega, ?_, ?_⟩
          · intro h; exact hne0 (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
              (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
          · intro h; exact hnel (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
              (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
        have hmem_W := gmToElem_mem hQ3 hQodd hshift_mem
        have hcoord : gmToElem Q (GM13.wallShift i_gm j_gm (2 * Q' - 1 - j, i)) =
            gridVertex (2 * Q) (r₀ + i) (j₀ + j) := by
          dsimp [gmToElem, GM13.wallShift, r₀, j₀]
          congr 1 <;> wr_omega
        rw [hcoord] at hmem_W
        obtain ⟨i1, j1, heq1, _, hj1, hnc1⟩ := mem_elemWallVerts_iff.mp hmem_W
        have hinj := gridVertex_inj (by wr_omega) hj1 heq1
        rw [hinj.1, hinj.2]; exact hnc1
      let W_mid : Wall G Q' Q' := W.properSubwall Q' Q' r₀ j₀ (by wr_omega) (by wr_omega)
        hpar hrh hjr hnc_shift
      have hprop_mid : W_mid.IsProperSubwall W :=
        W.properSubwall_isProperSubwall Q' Q' r₀ j₀ (by wr_omega) (by wr_omega)
          hpar hrh hjr hnc_shift
      -- Coordinate shift identity: `gmToElem Q (wallShift i_gm j_gm p) = gridVertex (2 * Q) (r₀ + p.2) (j₀ + (2 * Q' - 1 - p.1))`
      have hshift_coord : ∀ p : ℕ × ℕ, p.1 < 2 * Q' → p.2 < Q' →
          gmToElem Q (GM13.wallShift i_gm j_gm p) = gridVertex (2 * Q) (r₀ + p.2) (j₀ + (2 * Q' - 1 - p.1)) := by
        intro p hp1 hp2
        dsimp [gmToElem, GM13.wallShift, r₀, j₀]
        congr 1 <;> wr_omega
      have hWmid_vert : ∀ (p : ℕ × ℕ) (hp' : p ∈ GM13.elementaryWallVerts (H_flat a).height),
          W_mid.subdiv.vertMap (gmToElem Q' p) = (H_flat a).branchVertex p hp' := by
        intro p hp'
        have hp_shift : GM13.wallShift i_gm j_gm p ∈ GM13.elementaryWallVerts W_gm.height := by
          rw [hWgm_h]
          rcases hp' with ⟨h1, h2, hne0, hnel⟩
          dsimp only [GM13.elementaryWallVerts, GM13.wallShift, Set.mem_ofPred_eq]
          refine ⟨by wr_omega, by wr_omega, ?_, ?_⟩
          · intro h; exact hne0 (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
              (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
          · intro h; exact hnel (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
              (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
        rw [hbranch_a p hp' hp_shift, hWgm_branch _ hp_shift,
            hshift_coord p (by have := hp'.1; wr_omega) (by have := hp'.2.1; wr_omega)]
        exact W.properSubwall_vertMap Q' Q' r₀ j₀ (by wr_omega) (by wr_omega) hpar hrh hjr hnc_shift
          (by have := hp'.1; wr_omega)
      have hWmid_edgePath : ∀ (p q : ℕ × ℕ) (hadj : GM13.elementaryWallAdj (H_flat a).height p q),
          have he' : s(p, q) ∈ E(GM13.elementaryWall (H_flat a).height) := ⟨p, q, hadj, rfl⟩
          V((H_flat a).subdivisionPaths ((H_flat a).baseIso.edgeEquiv ⟨s(p, q), he'⟩).1) =
            {v | v ∈ (W_mid.subdiv.edgePath s(gmToElem Q' p, gmToElem Q' q)).verts} := by
        intro p q hadj he'
        have heq_e := gm13_subwall_branch_eq hi_ev hj_ev hsub_a.height_le hi_le hj_le hbranch_a hsubP_a hbaseG_a hadj
        rw [hsubP_a, heq_e]
        have hshift_p : GM13.wallShift i_gm j_gm p ∈ GM13.elementaryWallVerts W_gm.height := by
          rw [hWgm_h]
          rcases hadj.1 with ⟨h1, h2, hne0, hnel⟩
          dsimp only [GM13.elementaryWallVerts, GM13.wallShift, Set.mem_ofPred_eq]
          refine ⟨by wr_omega, by wr_omega, ?_, ?_⟩
          · intro h; exact hne0 (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
              (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
          · intro h; exact hnel (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
              (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
        have hshift_q : GM13.wallShift i_gm j_gm q ∈ GM13.elementaryWallVerts W_gm.height := by
          rw [hWgm_h]
          rcases hadj.2.1 with ⟨h1, h2, hne0, hnel⟩
          dsimp only [GM13.elementaryWallVerts, GM13.wallShift, Set.mem_ofPred_eq]
          refine ⟨by wr_omega, by wr_omega, ?_, ?_⟩
          · intro h; exact hne0 (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
              (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
          · intro h; exact hnel (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
              (by have := congrArg Prod.snd h; dsimp at this; wr_omega))
        have hshift_adj : GM13.elementaryWallAdj W_gm.height (GM13.wallShift i_gm j_gm p) (GM13.wallShift i_gm j_gm q) := by
          refine ⟨hshift_p, hshift_q, ?_⟩
          rcases hi_ev with ⟨ki, rfl⟩; rcases hj_ev with ⟨kj, rfl⟩
          rcases hadj.2.2 with ⟨hy, hx⟩ | ⟨hx, hy⟩
          · exact Or.inl ⟨by dsimp [GM13.wallShift]; wr_omega, by dsimp [GM13.wallShift]; wr_omega⟩
          · refine Or.inr ⟨by dsimp [GM13.wallShift]; wr_omega, ?_⟩
            rcases hy with ⟨hs, ⟨m, hm⟩⟩ | ⟨hs, ⟨m, hm⟩⟩
            · exact Or.inl ⟨by dsimp [GM13.wallShift]; wr_omega, ⟨m + ki + kj, by dsimp [GM13.wallShift]; wr_omega⟩⟩
            · exact Or.inr ⟨by dsimp [GM13.wallShift]; wr_omega, ⟨m + ki + kj, by dsimp [GM13.wallShift]; wr_omega⟩⟩
        have hsp := (hWgm_subP _ ⟨_, _, hshift_adj, rfl⟩ _ _ rfl hshift_adj).1
        rw [hsp, hshift_coord p (by have := hadj.1.1; wr_omega) (by have := hadj.1.2.1; wr_omega),
            hshift_coord q (by have := hadj.2.1.1; wr_omega) (by have := hadj.2.1.2.1; wr_omega),
            show W_mid.subdiv.edgePath s(gmToElem Q' p, gmToElem Q' q) =
              W.subdiv.edgePath s(gridVertex (2 * Q) (r₀ + p.2) (j₀ + (2 * Q' - 1 - p.1)),
                gridVertex (2 * Q) (r₀ + q.2) (j₀ + (2 * Q' - 1 - q.1))) from
              W.properSubwall_edgePath Q' Q' r₀ j₀ (by wr_omega) (by wr_omega) hpar hrh hjr hnc_shift
                (by have := hadj.1.1; wr_omega) (by have := hadj.2.1.1; wr_omega)]
      have hverts_eq : W_mid.verts = V((H_flat a).graph) := by
        rw [(H_flat a).vertexSet_eq]
        ext v
        simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
        constructor
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, hadj, hv⟩)
          · left
            have hp := elemToGM_mem (by dsimp [Q']; wr_omega) hQ'_odd hu
            rw [hQ'_eq] at hp
            have hbv := hWmid_vert (elemToGM Q' u) hp
            rw [gmToElem_elemToGM (by dsimp [Q']; wr_omega) hu] at hbv
            rw [hbv]
            exact ((H_flat a).baseIso.vertexEquiv ⟨elemToGM Q' u, hp⟩).2
          · right
            have hp := elemToGM_mem (by dsimp [Q']; wr_omega) hQ'_odd hu
            have hq := elemToGM_mem (by dsimp [Q']; wr_omega) hQ'_odd hw
            have hadj' : GM13.elementaryWallAdj (H_flat a).height (elemToGM Q' u) (elemToGM Q' w) := by
              rw [← hQ'_eq]
              exact (gmToElem_adj_iff (by dsimp [Q']; wr_omega) hQ'_odd).mpr
                ⟨hp, hq, by rw [gmToElem_elemToGM (by dsimp [Q']; wr_omega) hu, gmToElem_elemToGM (by dsimp [Q']; wr_omega) hw]; exact hadj⟩
            have he' : s(elemToGM Q' u, elemToGM Q' w) ∈ E(GM13.elementaryWall (H_flat a).height) :=
              ⟨_, _, hadj', rfl⟩
            refine ⟨((H_flat a).baseIso.edgeEquiv ⟨s(elemToGM Q' u, elemToGM Q' w), he'⟩).1,
              ((H_flat a).baseIso.edgeEquiv ⟨s(elemToGM Q' u, elemToGM Q' w), he'⟩).2, ?_⟩
            rw [hWmid_edgePath _ _ hadj', gmToElem_elemToGM (by dsimp [Q']; wr_omega) hu,
                gmToElem_elemToGM (by dsimp [Q']; wr_omega) hw]
            exact hv
        · rintro (hvB | ⟨e, heB, hvP⟩)
          · left
            let p := (H_flat a).baseIso.vertexEquiv.symm ⟨v, hvB⟩
            have hv_eq : (H_flat a).branchVertex p.1 p.2 = v := by
              simp [GM13.Wall.branchVertex, p]
            refine ⟨gmToElem Q' p.1, gmToElem_mem (by dsimp [Q']; wr_omega) hQ'_odd (hQ'_eq.symm ▸ p.2), ?_⟩
            rw [hWmid_vert p.1 p.2, hv_eq]
          · right
            let e₀ := (H_flat a).baseIso.edgeEquiv.symm ⟨e, heB⟩
            obtain ⟨p, q, hadj', he₀_eq⟩ := e₀.2
            have he_eq : e = ((H_flat a).baseIso.edgeEquiv ⟨s(p, q), ⟨p, q, hadj', rfl⟩⟩).1 := by
              have hsub : (⟨s(p, q), ⟨p, q, hadj', rfl⟩⟩ : E(GM13.elementaryWall (H_flat a).height)) = e₀ :=
                Subtype.ext he₀_eq.symm
              simpa [e₀] using (congrArg (fun x => ((H_flat a).baseIso.edgeEquiv x).1) hsub).symm
            rw [he_eq, hWmid_edgePath p q hadj'] at hvP
            have hadj_W := ((gmToElem_adj_iff (by dsimp [Q']; wr_omega) hQ'_odd).mp (hQ'_eq ▸ hadj')).2.2
            exact ⟨gmToElem Q' p, gmToElem_mem (by dsimp [Q']; wr_omega) hQ'_odd (hQ'_eq ▸ hadj'.1),
              gmToElem Q' q, gmToElem_mem (by dsimp [Q']; wr_omega) hQ'_odd (hQ'_eq ▸ hadj'.2.1),
              hadj_W, hvP⟩
      have hperim_eq : W_mid.perimeterVerts = V((H_flat a).perimeter) := by
        unfold GM13.Wall.perimeter
        rw [GM09.vertexSet_subgraphSUnion]
        ext v
        simp only [Wall.perimeterVerts, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        constructor
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, hadj, hv⟩)
          · -- Every boundary vertex `u` is incident to at least one boundary edge of `elemWallAdj Q' Q'`!
            have huV := elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu
            obtain ⟨i, j, hu_eq, hi, hj, hnc, hbd⟩ := (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hu
            subst hu_eq
            have hnbr : ∃ w ∈ elemWallOuterBoundary Q' Q', (elemWallAdj Q' Q').Adj (gridVertex (2 * Q') i j) w := by
              have hQ'par : Q' % 2 ≠ 0 := by dsimp [Q']; wr_omega
              by_cases hj1 : j + 1 < 2 * Q' ∧ isElemWallCorner Q' Q' i (j + 1) = false ∧
                  (i = 0 ∨ i = Q' - 1 ∨ j + 1 ≤ 1 ∨ 2 * Q' - 2 ≤ j + 1)
              · refine ⟨gridVertex (2 * Q') i (j + 1),
                  (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
                    ⟨i, j + 1, rfl, hi, hj1.1, hj1.2.1, hj1.2.2⟩,
                  ⟨i, j, i, j + 1, rfl, rfl, hi, hj, hi, hj1.1, hnc, hj1.2.1, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
              · by_cases hj0 : 0 < j ∧ isElemWallCorner Q' Q' i (j - 1) = false ∧
                    (i = 0 ∨ i = Q' - 1 ∨ j - 1 ≤ 1 ∨ 2 * Q' - 2 ≤ j - 1)
                · refine ⟨gridVertex (2 * Q') i (j - 1),
                    (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
                      ⟨i, j - 1, rfl, hi, by wr_omega, hj0.2.1, hj0.2.2⟩,
                    ⟨i, j, i, j - 1, rfl, rfl, hi, hj, hi, by wr_omega, hnc, hj0.2.1, Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩⟩
                · exfalso
                  rw [isElemWallCorner_eq_false_iff] at hnc; simp only [hQ'par, ↓reduceIte] at hnc
                  by_cases h0 : j = 0 ∨ (i = Q' - 1 ∧ j = 1) ∨ (j = 2 * Q' - 2 ∧ 0 < i ∧ i < Q' - 1)
                  · rcases h0 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, hi0, hi1⟩
                    · apply hj1; refine ⟨by wr_omega, ?_, by wr_omega⟩
                      rw [isElemWallCorner_eq_false_iff]; simp only [hQ'par, ↓reduceIte]
                      refine ⟨fun ⟨_, h⟩ => by wr_omega, fun ⟨_, h⟩ => by wr_omega⟩
                    · apply hj1; refine ⟨by wr_omega, ?_, by wr_omega⟩
                      rw [isElemWallCorner_eq_false_iff]; simp only [hQ'par, ↓reduceIte]
                      refine ⟨fun ⟨_, h⟩ => by wr_omega, fun ⟨_, h⟩ => by wr_omega⟩
                    · apply hj1; refine ⟨by wr_omega, ?_, by wr_omega⟩
                      rw [isElemWallCorner_eq_false_iff]; simp only [hQ'par, ↓reduceIte]
                      refine ⟨fun ⟨h, _⟩ => by wr_omega, fun ⟨h, _⟩ => by wr_omega⟩
                  · push Not at h0
                    apply hj0; refine ⟨by wr_omega, ?_, ?_⟩
                    · rw [isElemWallCorner_eq_false_iff]; simp only [hQ'par, ↓reduceIte]
                      refine ⟨fun ⟨_, h⟩ => by wr_omega, fun ⟨h1, h2⟩ => h0.2.1 h1 (by wr_omega)⟩
                    · by_cases hi0 : i = 0
                      · exact Or.inl hi0
                      · by_cases hi1 : i = Q' - 1
                        · exact Or.inr (Or.inl hi1)
                        · rcases hbd with rfl | rfl | hjle | hjge
                          · exact (hi0 rfl).elim
                          · exact (hi1 rfl).elim
                          · wr_omega
                          · by_cases hje : j = 2 * Q' - 2
                            · exfalso; exact absurd (h0.2.2 hje (by wr_omega)) (by wr_omega)
                            · wr_omega
            obtain ⟨w, hw, hadj⟩ := hnbr
            have hwV := elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hw
            have hp := elemToGM_mem hQ'3 hQ'_odd huV
            have hq := elemToGM_mem hQ'3 hQ'_odd hwV
            have hper_p := (gmToElem_perimeter_iff hQ'3 hQ'_odd hp).mpr
              (by rw [gmToElem_elemToGM hQ'3 huV]; exact hu)
            have hper_q := (gmToElem_perimeter_iff hQ'3 hQ'_odd hq).mpr
              (by rw [gmToElem_elemToGM hQ'3 hwV]; exact hw)
            have hadj' : GM13.elementaryWallAdj (H_flat a).height (elemToGM Q' (gridVertex (2 * Q') i j)) (elemToGM Q' w) := by
              rw [← hQ'_eq]; exact (gmToElem_adj_iff hQ'3 hQ'_odd).mpr
                ⟨hp, hq, by rw [gmToElem_elemToGM hQ'3 huV, gmToElem_elemToGM hQ'3 hwV]; exact hadj⟩
            have he_per : s(elemToGM Q' (gridVertex (2 * Q') i j), elemToGM Q' w) ∈ E(GM13.elementaryWallPerimeter (H_flat a).height) :=
              ⟨_, _, ⟨hadj', rfl⟩, hQ'_eq ▸ hper_p, hQ'_eq ▸ hper_q⟩
            refine ⟨_, ⟨_, he_per, rfl⟩, ?_⟩
            rw [hWmid_edgePath _ _ hadj', gmToElem_elemToGM hQ'3 huV, gmToElem_elemToGM hQ'3 hwV]
            have hV := W_mid.subdiv.edgePath_valid _ huV _ hwV hadj
            rcases hV.2 with ⟨hf, _⟩ | ⟨_, hl⟩
            · rw [← hf]; cases hvs : (W_mid.subdiv.edgePath s(gridVertex (2 * Q') i j, w)).verts with
              | nil => exact (hV.1.1 hvs).elim
              | cons x xs => simp [Path.first, hvs]
            · rw [← hl]; have hne := hV.1.1
              have hle : (W_mid.subdiv.edgePath s(gridVertex (2 * Q') i j, w)).verts.getLast hne =
                  (W_mid.subdiv.edgePath s(gridVertex (2 * Q') i j, w)).last := by
                unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
              exact hle ▸ List.getLast_mem hne
          · have huV := elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu
            have hwV := elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hw
            have hp := elemToGM_mem hQ'3 hQ'_odd huV
            have hq := elemToGM_mem hQ'3 hQ'_odd hwV
            have hper_p := (gmToElem_perimeter_iff hQ'3 hQ'_odd hp).mpr
              (by rw [gmToElem_elemToGM hQ'3 huV]; exact hu)
            have hper_q := (gmToElem_perimeter_iff hQ'3 hQ'_odd hq).mpr
              (by rw [gmToElem_elemToGM hQ'3 hwV]; exact hw)
            have hadj' : GM13.elementaryWallAdj (H_flat a).height (elemToGM Q' u) (elemToGM Q' w) := by
              rw [← hQ'_eq]; exact (gmToElem_adj_iff hQ'3 hQ'_odd).mpr
                ⟨hp, hq, by rw [gmToElem_elemToGM hQ'3 huV, gmToElem_elemToGM hQ'3 hwV]; exact hadj⟩
            have he_per : s(elemToGM Q' u, elemToGM Q' w) ∈ E(GM13.elementaryWallPerimeter (H_flat a).height) :=
              ⟨_, _, ⟨hadj', rfl⟩, hQ'_eq ▸ hper_p, hQ'_eq ▸ hper_q⟩
            refine ⟨_, ⟨_, he_per, rfl⟩, ?_⟩
            rw [hWmid_edgePath _ _ hadj', gmToElem_elemToGM hQ'3 huV, gmToElem_elemToGM hQ'3 hwV]
            exact hv
        · rintro ⟨P, ⟨e₀, he₀, rfl⟩, hvP⟩
          rcases he₀ with ⟨p, q, ⟨hadj', he₀_eq⟩, hp_per, hq_per⟩
          have hp_per' : gmToElem Q' p ∈ elemWallOuterBoundary Q' Q' :=
            (gmToElem_perimeter_iff hQ'3 hQ'_odd (hQ'_eq ▸ hadj'.1)).mp (hQ'_eq ▸ hp_per)
          have hq_per' : gmToElem Q' q ∈ elemWallOuterBoundary Q' Q' :=
            (gmToElem_perimeter_iff hQ'3 hQ'_odd (hQ'_eq ▸ hadj'.2.1)).mp (hQ'_eq ▸ hq_per)
          have hadj_W := ((gmToElem_adj_iff hQ'3 hQ'_odd).mp (hQ'_eq ▸ hadj')).2.2
          have he_sub : (⟨e₀, ⟨p, q, hadj', he₀_eq⟩⟩ : E(GM13.elementaryWall (H_flat a).height)) =
              ⟨s(p, q), ⟨p, q, hadj', rfl⟩⟩ := Subtype.ext he₀_eq
          have hsub_eq : (H_flat a).subdivisionPaths ((H_flat a).baseIso.edgeEquiv ⟨e₀, ⟨p, q, hadj', he₀_eq⟩⟩).1 =
              (H_flat a).subdivisionPaths ((H_flat a).baseIso.edgeEquiv ⟨s(p, q), ⟨p, q, hadj', rfl⟩⟩).1 := by
            rw [he_sub]
          rw [hsub_eq, hWmid_edgePath p q hadj'] at hvP
          exact Or.inr ⟨gmToElem Q' p, hp_per', gmToElem Q' q, hq_per', hadj_W, hvP⟩
      have hinside_eq : W_mid.insideVerts = (H_flat a).insideVerts := by
        unfold Wall.insideVerts GM13.Wall.insideVerts
        rw [hverts_eq, hperim_eq]
      have hQ'par : Q' % 2 ≠ 0 := by dsimp [Q']; wr_omega
      have hH_ht : (H_flat a).height = Q' - 1 := hQ'_eq.symm
      have hcor0 : W_mid.corner 0 = (H_flat a).corner 3 := by
        have hp : GM13.elementaryWallCorner (H_flat a).height 3 ∈ GM13.elementaryWallVerts (H_flat a).height := by
          have := (H_flat a).two_le_height; simp [GM13.elementaryWallCorner, GM13.elementaryWallVerts]; wr_omega
        rw [GM13.Wall.corner, ← hWmid_vert _ hp]
        dsimp [Wall.corner, elemWallCorner, gmToElem, GM13.elementaryWallCorner]
        congr 1; congr 1; wr_omega
      have hcor1 : W_mid.corner 1 = (H_flat a).corner 0 := by
        have hp : GM13.elementaryWallCorner (H_flat a).height 0 ∈ GM13.elementaryWallVerts (H_flat a).height := by
          have := (H_flat a).two_le_height; simp [GM13.elementaryWallCorner, GM13.elementaryWallVerts]; wr_omega
        rw [GM13.Wall.corner, ← hWmid_vert _ hp]
        dsimp [Wall.corner, elemWallCorner, gmToElem, GM13.elementaryWallCorner]
        congr 1
      have hcor2 : W_mid.corner 2 = (H_flat a).corner 1 := by
        have hp : GM13.elementaryWallCorner (H_flat a).height 1 ∈ GM13.elementaryWallVerts (H_flat a).height := by
          have := (H_flat a).two_le_height; simp [GM13.elementaryWallCorner, GM13.elementaryWallVerts]; wr_omega
        rw [GM13.Wall.corner, ← hWmid_vert _ hp]
        dsimp [Wall.corner, elemWallCorner, gmToElem, GM13.elementaryWallCorner]
        simp only [hQ'par, ↓reduceIte]
        congr 1; congr 1
      have hcor3 : W_mid.corner 3 = (H_flat a).corner 2 := by
        have hp : GM13.elementaryWallCorner (H_flat a).height 2 ∈ GM13.elementaryWallVerts (H_flat a).height := by
          have := (H_flat a).two_le_height; simp [GM13.elementaryWallCorner, GM13.elementaryWallVerts]; wr_omega
        rw [GM13.Wall.corner, ← hWmid_vert _ hp]
        dsimp [Wall.corner, elemWallCorner, gmToElem, GM13.elementaryWallCorner]
        simp only [hQ'par, ↓reduceIte]
        congr 1; congr 1; wr_omega
      exact ⟨W_mid, hprop_mid, hverts_eq, hperim_eq, hinside_eq, hcor0, hcor1, hcor2, hcor3⟩
    let W_mid : Fin (p ^ 2) → Wall G Q' Q' := fun a => (hmid_ex a).choose
    have hmid_spec := fun a => (hmid_ex a).choose_spec
    have hmid_disjZ : ∀ a : Fin (p ^ 2), Disjoint (W_mid a).verts (Z : Set ℕ) := by
      intro a
      rw [Set.disjoint_left]
      intro v hv hvZ
      rw [(hmid_spec a).2.1] at hv
      exact Set.disjoint_left.mp (hH_spec a).2.2.2.2 hv (hX_fin.mem_toFinset.mp hvZ)
    let W_mid_del : Fin (p ^ 2) → Wall (deleteVertsGraph G Z) Q' Q' :=
      fun a => (W_mid a).toDeleteVerts (hmid_disjZ a)
    -- Compass of `W_mid_del a` in `deleteVertsGraph G Z` embeds into `wallCompassVerts G' (H_flat a)`!
    have hmid_comp_sub : ∀ a : Fin (p ^ 2),
        (W_mid_del a).compassVerts ⊆ GM13.wallCompassVerts G' (H_flat a) := by
      intro a v hv
      have hper_eq : (W_mid_del a).perimeterVerts = V((H_flat a).perimeter) :=
        ((W_mid a).toDeleteVerts_perimeterVerts (hmid_disjZ a) (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega)).trans
          (hmid_spec a).2.2.1
      have hin_eq : (W_mid_del a).insideVerts = (H_flat a).insideVerts := by
        unfold Wall.insideVerts
        rw [(W_mid a).toDeleteVerts_verts (hmid_disjZ a),
            (W_mid a).toDeleteVerts_perimeterVerts (hmid_disjZ a) (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega)]
        exact (hmid_spec a).2.2.2.1
      rcases hv with hvP | ⟨_, _, u, hu_in, hreach⟩
      · exact Or.inl (hper_eq ▸ hvP)
      · have hstep_del : ∀ {x y : ℕ}, Wall.OffPerAdj (deleteVertsGraph G Z) (W_mid_del a) x y →
            ∃ e, (GM09.deleteVertices G' V((H_flat a).perimeter)).IsLink e x y := by
          intro x y ⟨_, _, hxP, hyP, hadj⟩
          rcases hadj with ⟨_, e, he, hjoin⟩
          have he' : e ∈ G.edges ∧ e.1 ∉ Z ∧ e.2 ∉ Z := by
            simpa only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
              decide_eq_false_iff_not] using he
          rcases List.mem_iff_getElem.mp he'.1 with ⟨j, hj, hgj⟩
          have hx_notX : x ∉ X := by
            intro hxX; rcases hjoin with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact he'.2.1 (hX_fin.mem_toFinset.mpr hxX)
            · exact he'.2.2 (hX_fin.mem_toFinset.mpr hxX)
          have hy_notX : y ∉ X := by
            intro hyX; rcases hjoin with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact he'.2.2 (hX_fin.mem_toFinset.mpr hyX)
            · exact he'.2.1 (hX_fin.mem_toFinset.mpr hyX)
          have hlink_G : (G.toGMGraph hG).IsLink j x y := ⟨hj, by change Joins (G.edges[j]'hj) x y; rwa [hgj]⟩
          have hlink_ind : ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ X)).IsLink j x y := by
            rw [_root_.Graph.induce_isLink]
            exact ⟨hlink_G, ⟨hlink_G.left_mem, hx_notX⟩, ⟨hlink_G.right_mem, hy_notX⟩⟩
          have hlink_G' : G'.IsLink j x y := hlink_ind.mono (GM09.le_subgraphUnion_left hle_ind hWgm_le)
          exact ⟨j, (GM09.deleteVertices_isLink G' V((H_flat a).perimeter)).mpr
            ⟨hlink_G', by rwa [← hper_eq], by rwa [← hper_eq]⟩⟩
        have hwalk : ∀ {x y : ℕ}, Relation.ReflTransGen (Wall.OffPerAdj (deleteVertsGraph G Z) (W_mid_del a)) x y →
            x ∈ V(GM09.deleteVertices G' V((H_flat a).perimeter)) →
            Nonempty (GraphMinor.Surface.GraphWalk (GM09.deleteVertices G' V((H_flat a).perimeter)) x y) := by
          intro x y hr hx
          induction hr with
          | refl => exact ⟨GraphMinor.Surface.GraphWalk.nil hx⟩
          | tail _ hstep ih =>
            obtain ⟨w⟩ := ih
            obtain ⟨e, hl⟩ := hstep_del hstep
            exact ⟨w.append (GraphMinor.Surface.GraphWalk.cons hl (GraphMinor.Surface.GraphWalk.nil hl.right_mem))⟩
        have hu_gm : u ∈ (H_flat a).insideVerts := by rwa [← hin_eq]
        have hu_V : u ∈ V(GM09.deleteVertices G' V((H_flat a).perimeter)) := by
          rw [GM09.vertexSet_deleteVertices]
          exact ⟨((hH_spec a).1.graph_le.trans hWgm_le_G').vertexSet_mono ((H_flat a).insideVerts_subset hu_gm), hu_gm.2⟩
        obtain ⟨w⟩ := hwalk hreach hu_V
        have hv_del := w.mem_vertexSet_of_mem_support w.end_mem_support
        rw [GM09.vertexSet_deleteVertices] at hv_del
        exact Or.inr ⟨hv_del, u, hu_gm, ⟨w⟩⟩
    -- Each `W_mid_del a` is flat in `deleteVertsGraph G Z`!
    have hGdel_valid : (deleteVertsGraph G Z).IsValid := by
      intro e he
      simp only [deleteVertsGraph, List.mem_filter] at he
      exact hG e he.1
    have hmid_flat : ∀ a : Fin (p ^ 2), (W_mid_del a).IsFlat := by
      intro a
      rw [(W_mid_del a).isFlat_iff_no_cross hGdel_valid (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega)]
      rintro ⟨P₁, P₂, hP₁, hP₂, hdisj, hend₁, hend₂⟩
      have hcor_eq : ∀ k : Fin 4, (W_mid_del a).corner k = (W_mid a).corner k :=
        fun k => (W_mid a).toDeleteVerts_corner (hmid_disjZ a) k
      have hsub_K : ∀ P : Path, P.IsPathIn (deleteVertsGraph G Z) (W_mid_del a).compassVerts {e | e < (deleteVertsGraph G Z).m} →
          P.first ≠ P.last →
          ∃ P_gm : _root_.Graph ℕ ℕ,
            GM09.IsGraphPathWithEnds (GM13.wallCompass G' (H_flat a)) P_gm P.first P.last ∧
            V(P_gm) = {v | v ∈ P.verts} := by
        intro P hP hfl
        have hP_full : P.IsPathIn (deleteVertsGraph G Z) {v | v < (deleteVertsGraph G Z).n} {e | e < (deleteVertsGraph G Z).m} :=
          ⟨hP.1, hP.2.1, hP.2.2.1, fun v hv => (W_mid_del a).compassVerts_lt (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega) (hP.2.2.2.1 v hv), hP.2.2.2.2⟩
        have h_ex : ∀ i : Fin P.edges.length,
            ∃ j : Fin G.m, G.edge j = (deleteVertsGraph G Z).edge ⟨P.edges[i.1]'i.2, (hP.2.2.2.2 i).1⟩ ∧
              (G.edge j).1 ∉ Z ∧ (G.edge j).2 ∉ Z := by
          intro i
          have hm := (hP.2.2.2.2 i).1
          have hmem : (deleteVertsGraph G Z).edge ⟨P.edges[i.1]'i.2, hm⟩ ∈ (deleteVertsGraph G Z).edges :=
            List.getElem_mem hm
          simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hmem
          rcases List.mem_iff_getElem.mp hmem.1 with ⟨j, hj, hgj⟩
          exact ⟨⟨j, hj⟩, hgj, by change G.edges[j].1 ∉ Z; rw [hgj]; exact hmem.2.1,
            by change G.edges[j].2 ∉ Z; rw [hgj]; exact hmem.2.2⟩
        let Qp : Path := ⟨P.verts, List.ofFn fun i : Fin P.edges.length => (h_ex i).choose.1⟩
        have hQp : Qp.IsPathIn G {v | v < G.n} {e | e < G.m} := by
          refine ⟨hP.1, hP.2.1, by simp [Qp, hP.2.2.1], hP_full.2.2.2.1, ?_⟩
          intro ⟨i, hi⟩
          have hi' : i < P.edges.length := by simpa [Qp] using hi
          have hspec := (h_ex ⟨i, hi'⟩).choose_spec
          have hget : Qp.edges[i]'hi = (h_ex ⟨i, hi'⟩).choose.1 := by simp [Qp, List.getElem_ofFn]
          have hlt := (h_ex ⟨i, hi'⟩).choose.2
          refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
          have hed : G.edge ⟨Qp.edges[i]'hi, hget ▸ hlt⟩ = G.edge (h_ex ⟨i, hi'⟩).choose := by
            congr 1; exact Fin.ext hget
          change Joins (G.edge ⟨Qp.edges[i]'hi, hget ▸ hlt⟩) (P.verts.getD i 0) (P.verts.getD (i + 1) 0)
          rw [hed, hspec.1]; exact (hP.2.2.2.2 ⟨i, hi'⟩).2.2
        let P_gm := Qp.toGMSubgraph G hG hQp
        have hPgm_G := Path.toGMSubgraph_isGraphPathWithEnds hG hQp
        have hPgm_V : V(P_gm) = {v | v ∈ P.verts} := Path.vertexSet_toGMSubgraph hG hQp
        have hPgm_le_K : P_gm ≤ GM13.wallCompass G' (H_flat a) := by
          refine ⟨fun v hv => hmid_comp_sub a (hP.2.2.2.1 v (by rw [hPgm_V] at hv; exact hv)), fun e x y hlink => ?_⟩
          dsimp [GM13.wallCompass]
          rw [_root_.Graph.induce_isLink]
          have hlink_G : (G.toGMGraph hG).IsLink e x y := hlink.mono hPgm_G.1
          have he_mem : e ∈ Qp.edges := by
            have := hlink.edge_mem; rwa [Path.edgeSet_toGMSubgraph hG hQp] at this
          rcases List.mem_ofFn.mp he_mem with ⟨i, rfl⟩
          have hspec := (h_ex i).choose_spec
          have hx_notX : x ∉ X := by
            rcases hlink_G with ⟨hm, hj⟩
            have hed : G.edge ⟨(h_ex i).choose.1, hm⟩ = G.edge (h_ex i).choose := rfl
            rw [hed] at hj
            rcases hj with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact fun hxX => hspec.2.1 (hX_fin.mem_toFinset.mpr hxX)
            · exact fun hxX => hspec.2.2 (hX_fin.mem_toFinset.mpr hxX)
          have hy_notX : y ∉ X := by
            rcases hlink_G with ⟨hm, hj⟩
            have hed : G.edge ⟨(h_ex i).choose.1, hm⟩ = G.edge (h_ex i).choose := rfl
            rw [hed] at hj
            rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact fun hyX => hspec.2.2 (hX_fin.mem_toFinset.mpr hyX)
            · exact fun hyX => hspec.2.1 (hX_fin.mem_toFinset.mpr hyX)
          have hlink_ind : ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ X)).IsLink ((h_ex i).choose.1) x y := by
            rw [_root_.Graph.induce_isLink]
            exact ⟨hlink_G, ⟨hlink_G.left_mem, hx_notX⟩, ⟨hlink_G.right_mem, hy_notX⟩⟩
          have hlink_G' : G'.IsLink ((h_ex i).choose.1) x y :=
            hlink_ind.mono (GM09.le_subgraphUnion_left hle_ind hWgm_le)
          exact ⟨hlink_G', hmid_comp_sub a (hP.2.2.2.1 x (by have hx := hlink.left_mem; rw [hPgm_V] at hx; exact hx)),
            hmid_comp_sub a (hP.2.2.2.1 y (by have hy := hlink.right_mem; rw [hPgm_V] at hy; exact hy))⟩
        exact ⟨P_gm, isGraphPathWithEnds_of_le hPgm_le_K hPgm_G, hPgm_V⟩
      have hcor_inj := (W_mid_del a).corner_injective (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega)
      have hfl₁ : P₁.first ≠ P₁.last := by
        rcases hend₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hcor_inj.ne (by decide)
        · rw [h1, h2]; exact hcor_inj.ne (by decide)
      have hfl₂ : P₂.first ≠ P₂.last := by
        rcases hend₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hcor_inj.ne (by decide)
        · rw [h1, h2]; exact hcor_inj.ne (by decide)
      obtain ⟨P₁_gm, hP₁_gm, hV₁_gm⟩ := hsub_K P₁ hP₁ hfl₁
      obtain ⟨P₂_gm, hP₂_gm, hV₂_gm⟩ := hsub_K P₂ hP₂ hfl₂
      -- `P₂_gm` links `H_flat.corner 0` and `H_flat.corner 2`; `P₁_gm` links `H_flat.corner 1` and `H_flat.corner 3`!
      have hP2_ends : GM09.IsGraphPathWithEnds (GM13.wallCompass G' (H_flat a)) P₂_gm
          ((H_flat a).corner 0) ((H_flat a).corner 2) := by
        rcases hend₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hcor_eq 1, hcor_eq 3, (hmid_spec a).2.2.2.2.2.1, (hmid_spec a).2.2.2.2.2.2.2] at hP₂_gm
          exact hP₂_gm
        · rw [h1, h2, hcor_eq 3, hcor_eq 1, (hmid_spec a).2.2.2.2.2.2.2, (hmid_spec a).2.2.2.2.2.1] at hP₂_gm
          exact hP₂_gm.symm
      have hP1_ends : GM09.IsGraphPathWithEnds (GM13.wallCompass G' (H_flat a)) P₁_gm
          ((H_flat a).corner 1) ((H_flat a).corner 3) := by
        rcases hend₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hcor_eq 0, hcor_eq 2, (hmid_spec a).2.2.2.2.1, (hmid_spec a).2.2.2.2.2.2.1] at hP₁_gm
          exact hP₁_gm.symm
        · rw [h1, h2, hcor_eq 2, hcor_eq 0, (hmid_spec a).2.2.2.2.2.2.1, (hmid_spec a).2.2.2.2.1] at hP₁_gm
          exact hP₁_gm
      have hdisj_gm : Disjoint V(P₂_gm) V(P₁_gm) := by
        rw [hV₁_gm, hV₂_gm, Set.disjoint_left]
        intro v hv2 hv1; exact hdisj v hv1 hv2
      exact (hH_spec a).2.2.1.2 ⟨P₂_gm, P₁_gm, hdisj_gm, hP2_ends, hP1_ends⟩
    -- Inside each `W_mid a` (height `Q' = 2 * h + 3`), extract the strictly interior `h × h` subwall at `(2, 2)`!
    have hnc_int : ∀ i j, i < h → j < 2 * h → isElemWallCorner h h i j = false →
        isElemWallCorner Q' Q' (2 + i) (2 + j) = false := by
      intro i j hi hj _
      rw [isElemWallCorner_eq_false_iff]
      split_ifs <;> refine ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by dsimp [Q'] at h1; wr_omega⟩
    let W_sub : Fin (p ^ 2) → Wall G h h :=
      fun a => (W_mid a).properSubwall h h 2 2 (by wr_omega) (by wr_omega) rfl (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega) hnc_int
    have hsub_mid : ∀ a : Fin (p ^ 2), (W_sub a).IsProperSubwall (W_mid a) :=
      fun a => (W_mid a).properSubwall_isProperSubwall h h 2 2 (by wr_omega) (by wr_omega) rfl (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega) hnc_int
    have hsub_W : ∀ a : Fin (p ^ 2), (W_sub a).IsProperSubwall W :=
      fun a => (hsub_mid a).trans (hmid_spec a).1
    have hdisjZ : ∀ a : Fin (p ^ 2), Disjoint (W_sub a).verts (Z : Set ℕ) :=
      fun a => (hmid_disjZ a).mono_left (hsub_mid a).verts_subset
    -- `W_sub a` in `G - Z` is a strictly interior proper subwall of `W_mid_del a`!
    have hstrict_del : ∀ a : Fin (p ^ 2),
        ((W_sub a).toDeleteVerts (hdisjZ a)).IsStrictlyInteriorProperSubwall (W_mid_del a) := by
      intro a
      refine ⟨2, 2, rfl, by wr_omega, by wr_omega, by dsimp [Q']; wr_omega, by dsimp [Q']; wr_omega, ?_, ?_⟩
      · intro i j hi hj hc
        refine ⟨hnc_int i j hi hj hc, ?_⟩
        rw [Wall.toDeleteVerts_vertMap, Wall.toDeleteVerts_vertMap]
        exact (W_mid a).properSubwall_vertMap h h 2 2 (by wr_omega) (by wr_omega) rfl (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega) hnc_int hj
      · intro i₁ j₁ i₂ j₂ he
        have he_mid : isElemWallEdge Q' Q' (2 + i₁) (2 + j₁) (2 + i₂) (2 + j₂) := by
          rcases he with ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩
          refine ⟨by dsimp [Q']; wr_omega, by dsimp [Q']; wr_omega, by dsimp [Q']; wr_omega, by dsimp [Q']; wr_omega,
            hnc_int i₁ j₁ hi₁ hj₁ hc₁, hnc_int i₂ j₂ hi₂ hj₂ hc₂, ?_⟩
          rcases hdir with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
          · exact Or.inl ⟨rfl, by wr_omega⟩
          · refine Or.inr ⟨rfl, ?_⟩
            rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
            · exact Or.inl ⟨by wr_omega, by wr_omega⟩
            · exact Or.inr ⟨by wr_omega, by wr_omega⟩
        exact Wall.toDeleteVerts_edgePath_eq_of_eq (W_sub a) (W_mid a) (hdisjZ a) (hmid_disjZ a)
          (gridVertex_mem_elemWallVerts he.1 he.2.1 he.2.2.2.2.1)
          (gridVertex_mem_elemWallVerts he.2.2.1 he.2.2.2.1 he.2.2.2.2.2.1)
          ⟨i₁, j₁, i₂, j₂, rfl, rfl, he⟩
          (gridVertex_mem_elemWallVerts he_mid.1 he_mid.2.1 he_mid.2.2.2.2.1)
          (gridVertex_mem_elemWallVerts he_mid.2.2.1 he_mid.2.2.2.1 he_mid.2.2.2.2.2.1)
          ⟨2 + i₁, 2 + j₁, 2 + i₂, 2 + j₂, rfl, rfl, he_mid⟩
          ((W_mid a).properSubwall_edgePath h h 2 2 (by wr_omega) (by wr_omega) rfl (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega) hnc_int
            he.2.1 he.2.2.2.1)
    have hflat_div : ∀ a : Fin (p ^ 2),
        ((W_sub a).toDeleteVerts (hdisjZ a)).IsFlat ∧
        ((W_sub a).toDeleteVerts (hdisjZ a)).IsDividing (W_mid_del a) :=
      fun a => (hmid_flat a).strictlyInteriorProperSubwall_flat_and_dividing hGdel_valid
        (by wr_omega) (by wr_omega) (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega) (hstrict_del a)
    have hcomp_sub_mid : ∀ a : Fin (p ^ 2),
        ((W_sub a).toDeleteVerts (hdisjZ a)).compassVerts ⊆ (W_mid_del a).compassVerts :=
      fun a => Wall.compassVerts_subset_of_dividing
        (by wr_omega) (by wr_omega) (by dsimp [Q']; wr_omega) (by dsimp [Q']; wr_omega) (hflat_div a).2
    refine ⟨Z, W_sub, hdisjZ, hZ_lt, hZ_card, ?_, hsub_W, fun a => (hflat_div a).1, ?_, ?_⟩
    · intro a b hab
      have hd_mid : Disjoint (W_mid a).verts (W_mid b).verts := by
        rw [(hmid_spec a).2.1, (hmid_spec b).2.1]; exact hH_disj hab
      exact hd_mid.mono (hsub_mid a).verts_subset (hsub_mid b).verts_subset
    · intro a v ⟨hvC, hvW⟩
      have hv_mid_C : v ∈ (W_mid_del a).compassVerts := hcomp_sub_mid a hvC
      have hv_gm_C : v ∈ V(GM13.wallCompass G' (H_flat a)) := hmid_comp_sub a hv_mid_C
      have hv_mid : v ∈ (W_mid a).verts := by
        rw [(hmid_spec a).2.1]
        exact GM13.compass_inter_wall_vertexSet_subset hWgm_le_G' (hH_spec a).1 (hH_spec a).2.2.2.1
          ⟨hv_gm_C, hWgm_V.symm ▸ hvW⟩
      have hv_mid_del : v ∈ (W_mid_del a).verts := by
        rwa [(W_mid a).toDeleteVerts_verts (hmid_disjZ a)]
      -- Since `W_sub_del a` is dividing in `W_mid_del a`, no walk in `G_del - per(W_sub)` reaches `W_mid_del \ W_sub_del`!
      by_contra hv_not_sub
      have hv_not_sub_del : v ∉ ((W_sub a).toDeleteVerts (hdisjZ a)).verts := by
        rwa [(W_sub a).toDeleteVerts_verts (hdisjZ a)]
      exact Set.disjoint_left.mp (hflat_div a).2.2 hvC ⟨hv_mid_del, hv_not_sub_del⟩
    · intro a b hab
      have hdisj_gm := GM13.disjoint_compass_of_dividingSubwalls hWgm_le_G'
        (hH_spec a).1 (hH_spec b).1 (hH_spec a).2.2.2.1 (hH_spec b).2.2.2.1 (hH_disj hab)
      exact hdisj_gm.mono ((hcomp_sub_mid a).trans (hmid_comp_sub a))
        ((hcomp_sub_mid b).trans (hmid_comp_sub b))

end

end MinorDecomp
