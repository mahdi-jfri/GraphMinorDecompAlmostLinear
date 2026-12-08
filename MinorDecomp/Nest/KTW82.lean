module

public import MinorDecomp.Nest.CylGrid
public import MinorDecomp.Planar.Statement
public import MinorDecomp.Grid.KTW18
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# `[KTW, Definition 5.5 and Corollary 8.2]`: Nested crosses force a grasped `K_p` minor

This file formalizes **`[KTW, Definition 5.5]`** (nested crosses and twisted nested crosses
transactions, `arXiv:2010.12397v2`, p. 27) and **`[KTW, Corollary 8.2]`** (pp. 43–44; cited in
Section 10, Lemma 10.5 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026)):

> In a cylindrical rendition, a `2p^2`-nested crosses or `2p^2`-twisted nested crosses transaction
> coterminal at the first cycle of a nest of at least `4p^2` cycles with an orthogonal radial
linkage
> of order at least `8p^2` gives a `K_p` minor grasped by the nest and linkage.

`[KTW, Corollary 8.2]` reduces via Lemma 10.3 Part 4 (`TracedMap.lemma_10_3_part4`, cylindrical grid
with matching) to `[KTW18, Lemma 3.2]` (`= [KTW, Lemma 8.1]`: the `2r × 2r` crossing grid
`crossGrid r` for `r = p(p - 1)/2` contains a `K_p` minor grasped by the grid), proved in
`MinorDecomp/Grid/KTW18.lean` as `ktw18_lemma_3_2`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. `[KTW, Definition 5.5]`: Nested crosses and twisted nested crosses transactions -/

/-- First-boundary radial index for path `m` of a `k`-nested crosses (or twisted nested crosses)
transaction on `4k` cyclically ordered radial paths: `m ↦ m` on `0 .. 2k - 1`. -/
def nestedCrossesPairA (k : ℕ) (m : Fin (2 * k)) : Fin (4 * k) :=
  ⟨m.1, by omega⟩

/-- Second-boundary radial index for path `m` of a `k`-nested crosses transaction on `4k` cyclically
ordered radial paths: pair `i` joins `2i — (4k - 2 - 2i)` and `(2i + 1) — (4k - 1 - 2i)`. -/
def nestedCrossesPairB (k : ℕ) (m : Fin (2 * k)) : Fin (4 * k) :=
  ⟨if m.1 % 2 = 0 then 4 * k - 2 - m.1 else 4 * k - m.1, by split_ifs <;> omega⟩

/-- Second-boundary radial index for path `m` of a `k`-twisted nested crosses transaction on `4k`
cyclically ordered radial paths: pair `i` joins `2i — (2k + 2i + 1)` and `(2i + 1) — (2k + 2i)`. -/
def twistedNestedCrossesPairB (k : ℕ) (m : Fin (2 * k)) : Fin (4 * k) :=
  ⟨if m.1 % 2 = 0 then 2 * k + m.1 + 1 else 2 * k + m.1 - 1, by split_ifs <;> omega⟩

/-- **`[KTW, Definition 5.5]` (nested crosses transaction)**: a linkage `L` of `2k` paths whose
ends realize the `k`-nested crosses matching on `4k` cyclically ordered radial paths `P`
(boundary 1: `a_0, b_0, …, a_{k-1}, b_{k-1}`; boundary 2: `a_{k-1}, b_{k-1}, …, a_0, b_0`). -/
def IsNestedCrosses {k : ℕ} (P : Fin (4 * k) → Path) (L : Fin (2 * k) → Path) : Prop :=
  ∃ e : Fin (2 * k) ≃ Fin (2 * k), ∀ m : Fin (2 * k),
    ((L (e m)).first = (P (nestedCrossesPairA k m)).first ∧
      (L (e m)).last = (P (nestedCrossesPairB k m)).first) ∨
    ((L (e m)).first = (P (nestedCrossesPairB k m)).first ∧
      (L (e m)).last = (P (nestedCrossesPairA k m)).first)

/-- **`[KTW, Definition 5.5]` (twisted nested crosses transaction)**: a linkage `L` of `2k` paths
whose ends realize the `k`-twisted nested crosses matching on `4k` cyclically ordered radial paths
`P` (boundary 1: `a_0, b_0, …, a_{k-1}, b_{k-1}`; boundary 2: `b_0, a_0, …, b_{k-1}, a_{k-1}`). -/
def IsTwistedNestedCrosses {k : ℕ} (P : Fin (4 * k) → Path) (L : Fin (2 * k) → Path) : Prop :=
  ∃ e : Fin (2 * k) ≃ Fin (2 * k), ∀ m : Fin (2 * k),
    ((L (e m)).first = (P (nestedCrossesPairA k m)).first ∧
      (L (e m)).last = (P (twistedNestedCrossesPairB k m)).first) ∨
    ((L (e m)).first = (P (twistedNestedCrossesPairB k m)).first ∧
      (L (e m)).last = (P (nestedCrossesPairA k m)).first)

/-- A `K_p`-minor model `M` is *grasped by the nest `C` and radial linkage `P`* (`[KTW, Section 8]`):
every branch set `M.branchSet x` (`x < p`) meets at least `p` distinct cycles `C i` and at least `p`
distinct radial paths `P j`. -/
def IsGraspedByNest {s t : ℕ} (C : Fin s → Cycle) (P : Fin t → Path) (p : ℕ)
    (M : MinorModel) : Prop :=
  ∀ x < p,
    (∃ I : Finset (Fin s), p ≤ I.card ∧ ∀ i ∈ I, ∃ v ∈ (C i).verts, v ∈ M.branchSet x) ∧
    (∃ J : Finset (Fin t), p ≤ J.card ∧ ∀ j ∈ J, ∃ v ∈ (P j).verts, v ∈ M.branchSet x)

end

/-! ## 2. Composition of minor models -/

public section

/-- Transitivity / composition of `MinorModel.IsModel`: composing `M₁ : H₁ ≤_m H₂` with
`M₂ : H₂ ≤_m G` yields `M : H₁ ≤_m G` whose branch sets are the unions of `M₂`'s branch sets over
`M₁`'s branch sets. -/
theorem minorModel_comp {H₁ H₂ G : Graph} (hH₁ : H₁.IsValid)
    {M₁ M₂ : MinorModel} (hM₁ : M₁.IsModel H₁ H₂) (hM₂ : M₂.IsModel H₂ G) :
    ∃ M : MinorModel, M.IsModel H₁ G ∧
      ∀ x : Fin H₁.n, M.branchSet x.1 = {v | ∃ u ∈ M₁.branchSet x.1, v ∈ M₂.branchSet u} := by
  let B : Fin H₁.n → List ℕ := fun x =>
    (M₁.branch.getD x.1 []).flatMap fun u => M₂.branch.getD u []
  have hB_mem : ∀ (x : Fin H₁.n) (v : ℕ),
      v ∈ B x ↔ ∃ u ∈ M₁.branchSet x.1, v ∈ M₂.branchSet u := by
    intro x v
    simp only [B, List.mem_flatMap, MinorModel.branchSet, Set.mem_ofPred_eq]
  have hbound : ∀ x : Fin H₁.n, ∀ v ∈ B x, v < G.n := by
    intro x v hv
    rcases (hB_mem x v).mp hv with ⟨u, hu, hv'⟩
    exact hM₂.2.2.1 u (hM₁.2.2.1 x.1 x.2 u hu) v hv'
  have hconn : ∀ x : Fin H₁.n, G.IsConnectedSet {v | v ∈ B x} := by
    intro x
    have hconn1 := hM₁.2.2.2.1 x.1 x.2
    obtain ⟨⟨u₀, hu₀⟩⟩ := hconn1.nonempty
    have hu₀_lt : u₀ < H₂.n := hM₁.2.2.1 x.1 x.2 u₀ hu₀
    obtain ⟨⟨v₀, hv₀⟩⟩ := (hM₂.2.2.2.1 u₀ hu₀_lt).nonempty
    have hne : Nonempty {v | v ∈ B x} := ⟨⟨v₀, (hB_mem x v₀).mpr ⟨u₀, hu₀, hv₀⟩⟩⟩
    refine { preconnected := fun a b => ?_, nonempty := hne }
    obtain ⟨ua, hua, hva⟩ := (hB_mem x a.1).mp a.2
    obtain ⟨ub, hub, hvb⟩ := (hB_mem x b.1).mp b.2
    obtain ⟨w⟩ := hconn1.preconnected ⟨ua, hua⟩ ⟨ub, hub⟩
    have hlift : ∀ {u₁ u₂ : {u | u ∈ M₁.branchSet x.1}}
        (p : (H₂.adj.induce {u | u ∈ M₁.branchSet x.1}).Walk u₁ u₂)
        {a' b' : ℕ} (ha' : a' ∈ M₂.branchSet u₁.1) (hb' : b' ∈ M₂.branchSet u₂.1),
        (G.adj.induce {v | v ∈ B x}).Reachable
          ⟨a', (hB_mem x a').mpr ⟨u₁.1, u₁.2, ha'⟩⟩
          ⟨b', (hB_mem x b').mpr ⟨u₂.1, u₂.2, hb'⟩⟩ := by
      intro u₁ u₂ p
      induction p with
      | @nil u₁ =>
        intro a' b' ha' hb'
        have hc2 := hM₂.2.2.2.1 u₁.1 (hM₁.2.2.1 x.1 x.2 u₁.1 u₁.2)
        obtain ⟨q⟩ := hc2.preconnected ⟨a', ha'⟩ ⟨b', hb'⟩
        let f : G.adj.induce (M₂.branchSet u₁.1) →g G.adj.induce {v | v ∈ B x} :=
          { toFun := fun z => ⟨z.1, (hB_mem x z.1).mpr ⟨u₁.1, u₁.2, z.2⟩⟩
            map_rel' := fun h => h }
        exact ⟨q.map f⟩
      | @cons u₁ u₂ u₃ hadj rest ih =>
        intro a' b' ha' hb'
        rcases hadj with ⟨hne_u, e, he_mem, hjoin⟩
        rcases List.mem_iff_getElem.mp he_mem with ⟨j, hj, rfl⟩
        obtain ⟨hm, p₁, hp₁, p₂, hp₂, hjp⟩ := hM₂.2.2.2.2.2 ⟨j, hj⟩
        have hstep_adj : ∃ p₁' ∈ M₂.branchSet u₁.1, ∃ p₂' ∈ M₂.branchSet u₂.1, G.adj.Adj p₁' p₂' := by
          have hdisj := hM₂.2.2.2.2.1 u₁.1 (hM₁.2.2.1 x.1 x.2 u₁.1 u₁.2)
            u₂.1 (hM₁.2.2.1 x.1 x.2 u₂.1 u₂.2) hne_u
          change p₁ ∈ M₂.branchSet (H₂.edges[j]'hj).1 at hp₁
          change p₂ ∈ M₂.branchSet (H₂.edges[j]'hj).2 at hp₂
          rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1] at hp₁; rw [h2] at hp₂
            have hne_p : p₁ ≠ p₂ := fun h => Set.disjoint_left.mp hdisj hp₁ (h ▸ hp₂)
            exact ⟨p₁, hp₁, p₂, hp₂, hne_p, G.edge ⟨M₂.edge.getD j 0, hm⟩, List.getElem_mem hm, hjp⟩
          · rw [h1] at hp₁; rw [h2] at hp₂
            have hne_p : p₂ ≠ p₁ := fun h => Set.disjoint_left.mp hdisj hp₂ (h ▸ hp₁)
            exact ⟨p₂, hp₂, p₁, hp₁, hne_p, G.edge ⟨M₂.edge.getD j 0, hm⟩, List.getElem_mem hm, Or.symm hjp⟩
        obtain ⟨p₁', hp₁', p₂', hp₂', hGadj⟩ := hstep_adj
        have hr1 : (G.adj.induce {v | v ∈ B x}).Reachable
            ⟨a', (hB_mem x a').mpr ⟨u₁.1, u₁.2, ha'⟩⟩
            ⟨p₁', (hB_mem x p₁').mpr ⟨u₁.1, u₁.2, hp₁'⟩⟩ := by
          have hc2 := hM₂.2.2.2.1 u₁.1 (hM₁.2.2.1 x.1 x.2 u₁.1 u₁.2)
          obtain ⟨q⟩ := hc2.preconnected ⟨a', ha'⟩ ⟨p₁', hp₁'⟩
          let f : G.adj.induce (M₂.branchSet u₁.1) →g G.adj.induce {v | v ∈ B x} :=
            { toFun := fun z => ⟨z.1, (hB_mem x z.1).mpr ⟨u₁.1, u₁.2, z.2⟩⟩
              map_rel' := fun h => h }
          exact ⟨q.map f⟩
        have hr2 : (G.adj.induce {v | v ∈ B x}).Reachable
            ⟨p₁', (hB_mem x p₁').mpr ⟨u₁.1, u₁.2, hp₁'⟩⟩
            ⟨p₂', (hB_mem x p₂').mpr ⟨u₂.1, u₂.2, hp₂'⟩⟩ :=
          SimpleGraph.Adj.reachable hGadj
        exact hr1.trans (hr2.trans (ih hp₂' hb'))
    exact hlift w hva hvb
  have hdisj : ∀ x y : Fin H₁.n, x ≠ y → Disjoint {v | v ∈ B x} {v | v ∈ B y} := by
    intro x y hxy
    rw [Set.disjoint_left]
    intro v hvx hvy
    rcases (hB_mem x v).mp hvx with ⟨ux, hux, hvux⟩
    rcases (hB_mem y v).mp hvy with ⟨uy, huy, hvuy⟩
    have hune : ux ≠ uy := fun h =>
      Set.disjoint_left.mp (hM₁.2.2.2.2.1 x.1 x.2 y.1 y.2 (Fin.val_ne_of_ne hxy)) hux (h ▸ huy)
    exact Set.disjoint_left.mp
      (hM₂.2.2.2.2.1 ux (hM₁.2.2.1 x.1 x.2 ux hux) uy (hM₁.2.2.1 y.1 y.2 uy huy) hune) hvux hvuy
  refine ⟨⟨List.ofFn B, List.ofFn fun j : Fin H₁.m => M₂.edge.getD (M₁.edge.getD j.1 0) 0⟩, ?_, ?_⟩
  · have hbranch : ∀ x : Fin H₁.n,
        (MinorModel.mk (List.ofFn B) (List.ofFn fun j : Fin H₁.m =>
          M₂.edge.getD (M₁.edge.getD j.1 0) 0)).branchSet x.1 = {v | v ∈ B x} := by
      intro x; ext v; simp [MinorModel.branchSet, List.getD_eq_getElem?_getD, x.2]
    refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
    · intro x hx v hv; rw [hbranch ⟨x, hx⟩] at hv; exact hbound ⟨x, hx⟩ v hv
    · intro x hx; rw [hbranch ⟨x, hx⟩]; exact hconn ⟨x, hx⟩
    · intro x hx y hy hne; rw [hbranch ⟨x, hx⟩, hbranch ⟨y, hy⟩]
      exact hdisj ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hne (congrArg Fin.val h))
    · intro j
      have he := hH₁ (H₁.edge j) (List.getElem_mem j.2)
      obtain ⟨hm1, u₁, hu₁, u₂, hu₂, hjoin1⟩ := hM₁.2.2.2.2.2 j
      let j₂ : Fin H₂.m := ⟨M₁.edge.getD j.1 0, hm1⟩
      obtain ⟨hm2, v₁, hv₁, v₂, hv₂, hjoin2⟩ := hM₂.2.2.2.2.2 j₂
      have hget : (List.ofFn fun j' : Fin H₁.m => M₂.edge.getD (M₁.edge.getD j'.1 0) 0).getD j.1 0 =
          M₂.edge.getD j₂.1 0 := by
        simp [j₂, List.getD_eq_getElem?_getD, j.2]
      refine ⟨by rw [hget]; exact hm2, ?_⟩
      have hedge_eq : G.edge ⟨(List.ofFn fun j' : Fin H₁.m =>
            M₂.edge.getD (M₁.edge.getD j'.1 0) 0).getD j.1 0, by rw [hget]; exact hm2⟩ =
          G.edge ⟨M₂.edge.getD j₂.1 0, hm2⟩ := by congr 1; exact Fin.ext hget
      rw [hedge_eq]
      rcases hjoin1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨v₁, by rw [hbranch ⟨(H₁.edge j).1, he.1⟩]; exact (hB_mem _ _).mpr ⟨u₁, hu₁, ha ▸ hv₁⟩,
          v₂, by rw [hbranch ⟨(H₁.edge j).2, he.2⟩]; exact (hB_mem _ _).mpr ⟨u₂, hu₂, hb ▸ hv₂⟩,
          hjoin2⟩
      · exact ⟨v₂, by rw [hbranch ⟨(H₁.edge j).1, he.1⟩]; exact (hB_mem _ _).mpr ⟨u₁, hu₁, hb ▸ hv₂⟩,
          v₁, by rw [hbranch ⟨(H₁.edge j).2, he.2⟩]; exact (hB_mem _ _).mpr ⟨u₂, hu₂, ha ▸ hv₁⟩,
          Or.symm hjoin2⟩
  · intro x; ext v
    simp [MinorModel.branchSet, List.getD_eq_getElem?_getD, x.2, hB_mem]

/-! ## 3. Embedding `crossGrid r` into `cylGridWithMatching` for nested / twisted nested crosses -/

/-- Bottom-half column map: `false` (nested crosses) reverses into `4k - 1 - col`;
`true` (twisted nested crosses) shifts into `2k + col`. -/
private def botCol (twisted : Bool) (k col : ℕ) : ℕ :=
  if twisted then 2 * k + col else 4 * k - 1 - col

/-- Second-boundary matching index parameterized by `twisted : Bool`. -/
private def pairBOf (twisted : Bool) (k : ℕ) (m : Fin (2 * k)) : Fin (4 * k) :=
  if twisted then twistedNestedCrossesPairB k m else nestedCrossesPairB k m

private theorem isConnectedSet_singleton' {G : Graph} (v : ℕ) : G.IsConnectedSet {v} :=
  { preconnected := fun a b => by
      have ha : a.1 = v := a.2
      have hb : b.1 = v := b.2
      rw [show a = b from Subtype.ext (ha.trans hb.symm)]
    nonempty := ⟨⟨v, rfl⟩⟩ }

private theorem crossGrid_isValid' (r : ℕ) : (crossGrid r).IsValid := by
  intro e he
  simp only [crossGrid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (⟨i, hi, j, hj, rfl⟩ | ⟨i, ⟨hi, _⟩, j, hj, rfl⟩) | ⟨k, hk, rfl | rfl⟩
  · exact ⟨gridVertex_lt hi (by omega), gridVertex_lt hi (by omega)⟩
  · exact ⟨gridVertex_lt (by omega) hj, gridVertex_lt (by omega) hj⟩
  · exact ⟨gridVertex_lt (by omega) (by omega), gridVertex_lt (by omega) (by omega)⟩
  · exact ⟨gridVertex_lt (by omega) (by omega), gridVertex_lt (by omega) (by omega)⟩

/-- Embed `crossGrid r` (`H^1_{2r}`) as a minor of `cylGridWithMatching h (4 * k)` for either
`k`-nested crosses (`twisted = false`) or `k`-twisted nested crosses (`twisted = true`),
whenever `1 ≤ r`, `r ≤ k`, and `2 * r ≤ h`.

Every row `row < 2 * r` maps injectively to a distinct cycle (`r - 1 - row` for `row < r`, `row` for
`r ≤ row`), and every column `col < 2 * r` maps to columns `{col, botCol twisted k col}`, which are
pairwise disjoint across `col < 2 * r`. -/
private theorem crossGrid_minor_of_cylGridWithMatching {r k h : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    (hrh : 2 * r ≤ h) (twisted : Bool) :
    let pairs := List.ofFn fun m : Fin (2 * k) =>
      ((nestedCrossesPairA k m).1, (pairBOf twisted k m).1)
    let CG := cylGridWithMatching h (4 * k) pairs
    ∃ M : MinorModel, M.IsModel (crossGrid r) CG ∧
      (∀ row < r, ∀ col < 2 * r,
        gridVertex (4 * k) (r - 1 - row) col ∈ M.branchSet (gridVertex (2 * r) row col)) ∧
      (∀ row, r ≤ row → row < 2 * r → ∀ col < 2 * r,
        gridVertex (4 * k) row (botCol twisted k col) ∈ M.branchSet (gridVertex (2 * r) row col)) := by
  intro pairs CG
  have h2r_pos : 0 < 2 * r := by omega
  have h4k_pos : 0 < 4 * k := by omega
  have hCG_horiz : ∀ {ri ci : ℕ}, ri < h → ci + 1 < 4 * k →
      CG.adj.Adj (gridVertex (4 * k) ri ci) (gridVertex (4 * k) ri (ci + 1)) := by
    intro ri ci hri hci
    refine ⟨by unfold gridVertex; omega,
      (gridVertex (4 * k) ri ci, gridVertex (4 * k) ri ((ci + 1) % (4 * k))), ?_, ?_⟩
    · rw [mem_cylGridWithMatching_edges_iff]
      exact Or.inl ⟨ri, hri, ci, by omega, rfl⟩
    · rw [Nat.mod_eq_of_lt hci]; exact Or.inl ⟨rfl, rfl⟩
  have hCG_vert : ∀ {ri ci : ℕ}, ri + 1 < h → ci < 4 * k →
      CG.adj.Adj (gridVertex (4 * k) ri ci) (gridVertex (4 * k) (ri + 1) ci) := by
    intro ri ci hri hci
    refine ⟨by unfold gridVertex; nlinarith,
      (gridVertex (4 * k) ri ci, gridVertex (4 * k) (ri + 1) ci), ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [mem_cylGridWithMatching_edges_iff]
    exact Or.inr (Or.inl ⟨ri, hri, ci, hci, rfl⟩)
  have hCG_match : ∀ m : Fin (2 * k),
      CG.adj.Adj (gridVertex (4 * k) 0 (nestedCrossesPairA k m).1)
        (gridVertex (4 * k) 0 (pairBOf twisted k m).1) := by
    intro m
    have hne_c : (nestedCrossesPairA k m).1 ≠ (pairBOf twisted k m).1 := by
      cases twisted <;> simp only [nestedCrossesPairA, pairBOf, nestedCrossesPairB,
        twistedNestedCrossesPairB, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega
    refine ⟨by intro heq; exact hne_c (gridVertex_inj (nestedCrossesPairA k m).2 (pairBOf twisted k m).2 heq).2,
      (gridVertex (4 * k) 0 (nestedCrossesPairA k m).1, gridVertex (4 * k) 0 (pairBOf twisted k m).1),
      ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [mem_cylGridWithMatching_edges_iff]
    exact Or.inr (Or.inr ⟨((nestedCrossesPairA k m).1, (pairBOf twisted k m).1),
      List.mem_ofFn.mpr ⟨m, rfl⟩, rfl⟩)
  -- Decode `x : Fin ((2 * r) * (2 * r))` into `(row x, col x)`.
  let rowOf : Fin (crossGrid r).n → ℕ := fun x => x.1 / (2 * r)
  let colOf : Fin (crossGrid r).n → ℕ := fun x => x.1 % (2 * r)
  have hrow_lt : ∀ x : Fin (crossGrid r).n, rowOf x < 2 * r := fun x =>
    Nat.div_lt_of_lt_mul (by have hx : x.1 < (2 * r) * (2 * r) := x.2; exact hx)
  have hcol_lt : ∀ x : Fin (crossGrid r).n, colOf x < 2 * r := fun x =>
    Nat.mod_lt _ h2r_pos
  have hgv_rc : ∀ {i j : ℕ} (hi : i < 2 * r) (hj : j < 2 * r),
      rowOf ⟨gridVertex (2 * r) i j, gridVertex_lt hi hj⟩ = i ∧
      colOf ⟨gridVertex (2 * r) i j, gridVertex_lt hi hj⟩ = j := by
    intro i j hi hj
    dsimp only [rowOf, colOf, gridVertex]
    constructor
    · rw [Nat.mul_comm i (2 * r), Nat.mul_add_div h2r_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
    · rw [Nat.mul_comm i (2 * r), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hbot_lt : ∀ {c : ℕ}, c < 2 * r → botCol twisted k c < 4 * k := by
    intro c hc; cases twisted <;> simp [botCol] <;> omega
  have hbot_ge : ∀ {c : ℕ}, c < 2 * r → 2 * k ≤ botCol twisted k c := by
    intro c hc; cases twisted <;> (simp [botCol]; try omega)
  have hbot_inj : ∀ {c₁ c₂ : ℕ}, c₁ < 2 * r → c₂ < 2 * r →
      botCol twisted k c₁ = botCol twisted k c₂ → c₁ = c₂ := by
    intro c₁ c₂ h1 h2 heq; cases twisted <;> simp [botCol] at heq <;> omega
  let B_rc : ℕ → ℕ → List ℕ := fun i j =>
    if i < r then [gridVertex (4 * k) (r - 1 - i) j]
    else if i = r then (List.range (r + 1)).map fun t => gridVertex (4 * k) t (botCol twisted k j)
    else [gridVertex (4 * k) i (botCol twisted k j)]
  let B : Fin (crossGrid r).n → List ℕ := fun x => B_rc (rowOf x) (colOf x)
  have hB_bound : ∀ x : Fin (crossGrid r).n, ∀ v ∈ B x, v < CG.n := by
    intro x v hv
    have hrx := hrow_lt x; have hcx := hcol_lt x
    dsimp only [B, B_rc] at hv
    split_ifs at hv
    · simp only [List.mem_singleton] at hv; subst hv
      exact gridVertex_lt (by omega) (by omega)
    · simp only [List.mem_map, List.mem_range] at hv
      rcases hv with ⟨t, ht, rfl⟩
      exact gridVertex_lt (by omega) (hbot_lt hcx)
    · simp only [List.mem_singleton] at hv; subst hv
      exact gridVertex_lt (by omega) (hbot_lt hcx)
  have hB_conn : ∀ x : Fin (crossGrid r).n, CG.IsConnectedSet {v | v ∈ B x} := by
    intro x
    have hrx := hrow_lt x; have hcx := hcol_lt x
    dsimp only [B, B_rc]
    split_ifs with h1 h2
    · have hset : {v | v ∈ [gridVertex (4 * k) (r - 1 - rowOf x) (colOf x)]} =
          {gridVertex (4 * k) (r - 1 - rowOf x) (colOf x)} := by ext v; simp
      rw [hset]; exact isConnectedSet_singleton' _
    · -- Vertical chain `(0, c), (1, c), ..., (r, c)` in `CG`.
      have hne : Nonempty {v | v ∈ (List.range (r + 1)).map fun t =>
          gridVertex (4 * k) t (botCol twisted k (colOf x))} :=
        ⟨⟨gridVertex (4 * k) 0 (botCol twisted k (colOf x)),
          List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩⟩⟩
      refine { preconnected := fun a b => ?_, nonempty := hne }
      rcases List.mem_map.mp a.2 with ⟨ta, hta, haeq⟩
      rcases List.mem_map.mp b.2 with ⟨tb, htb, hbeq⟩
      have hta' := List.mem_range.mp hta
      have htb' := List.mem_range.mp htb
      have hchain : ∀ m (hm : m ≤ r),
          (CG.adj.induce {v | v ∈ (List.range (r + 1)).map fun t =>
            gridVertex (4 * k) t (botCol twisted k (colOf x))}).Reachable
            ⟨gridVertex (4 * k) 0 (botCol twisted k (colOf x)),
              List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩⟩
            ⟨gridVertex (4 * k) m (botCol twisted k (colOf x)),
              List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩⟩ := by
        intro m
        induction m with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          intro hm
          exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hCG_vert (by omega) (hbot_lt hcx)))
      have ha_r := hchain ta (by omega)
      have hb_r := hchain tb (by omega)
      have ha_sub : (⟨gridVertex (4 * k) ta (botCol twisted k (colOf x)),
          List.mem_map.mpr ⟨ta, hta, rfl⟩⟩ : {v | v ∈ (List.range (r + 1)).map fun t =>
            gridVertex (4 * k) t (botCol twisted k (colOf x))}) = a := Subtype.ext haeq
      have hb_sub : (⟨gridVertex (4 * k) tb (botCol twisted k (colOf x)),
          List.mem_map.mpr ⟨tb, htb, rfl⟩⟩ : {v | v ∈ (List.range (r + 1)).map fun t =>
            gridVertex (4 * k) t (botCol twisted k (colOf x))}) = b := Subtype.ext hbeq
      rw [ha_sub] at ha_r; rw [hb_sub] at hb_r
      exact ha_r.symm.trans hb_r
    · have hset : {v | v ∈ [gridVertex (4 * k) (rowOf x) (botCol twisted k (colOf x))]} =
          {gridVertex (4 * k) (rowOf x) (botCol twisted k (colOf x))} := by ext v; simp
      rw [hset]; exact isConnectedSet_singleton' _
  have hB_disj : ∀ x y : Fin (crossGrid r).n, x ≠ y →
      Disjoint {v | v ∈ B x} {v | v ∈ B y} := by
    intro x y hxy
    have hrc_ne : rowOf x ≠ rowOf y ∨ colOf x ≠ colOf y := by
      by_contra hnot; push Not at hnot
      apply hxy; apply Fin.ext
      have h1 : x.1 = rowOf x * (2 * r) + colOf x := by
        dsimp only [rowOf, colOf]; rw [Nat.mul_comm]; exact (Nat.div_add_mod x.1 (2 * r)).symm
      have h2 : y.1 = rowOf y * (2 * r) + colOf y := by
        dsimp only [rowOf, colOf]; rw [Nat.mul_comm]; exact (Nat.div_add_mod y.1 (2 * r)).symm
      rw [h1, h2, hnot.1, hnot.2]
    have hrx := hrow_lt x; have hcx := hcol_lt x
    have hry := hrow_lt y; have hcy := hcol_lt y
    rw [Set.disjoint_left]
    intro v hvx hvy
    dsimp only [B, B_rc] at hvx hvy
    split_ifs at hvx <;> split_ifs at hvy
    · simp only [List.mem_singleton] at hvx hvy
      have h := gridVertex_inj (by omega) (by omega) (hvx.symm.trans hvy)
      omega
    · simp only [List.mem_singleton, List.mem_map, List.mem_range] at hvx hvy
      rcases hvy with ⟨t, _, ht⟩
      have h := gridVertex_inj (by omega) (hbot_lt hcy) (hvx.symm.trans ht.symm)
      have := hbot_ge hcy; omega
    · simp only [List.mem_singleton] at hvx hvy
      have h := gridVertex_inj (by omega) (hbot_lt hcy) (hvx.symm.trans hvy)
      have := hbot_ge hcy; omega
    · simp only [List.mem_singleton, List.mem_map, List.mem_range] at hvx hvy
      rcases hvx with ⟨t, _, ht⟩
      have h := gridVertex_inj (hbot_lt hcx) (by omega) (ht.trans hvy)
      have := hbot_ge hcx; omega
    · simp only [List.mem_map, List.mem_range] at hvx hvy
      rcases hvx with ⟨tx, _, htx⟩; rcases hvy with ⟨ty, _, hty⟩
      have h := gridVertex_inj (hbot_lt hcx) (hbot_lt hcy) (htx.trans hty.symm)
      have hceq := hbot_inj hcx hcy h.2
      omega
    · simp only [List.mem_singleton, List.mem_map, List.mem_range] at hvx hvy
      rcases hvx with ⟨tx, htx_lt, htx⟩
      have h := gridVertex_inj (hbot_lt hcx) (hbot_lt hcy) (htx.trans hvy)
      omega
    · simp only [List.mem_singleton] at hvx hvy
      have h := gridVertex_inj (hbot_lt hcx) (by omega) (hvx.symm.trans hvy)
      have := hbot_ge hcx; omega
    · simp only [List.mem_singleton, List.mem_map, List.mem_range] at hvx hvy
      rcases hvy with ⟨ty, hty_lt, hty⟩
      have h := gridVertex_inj (hbot_lt hcx) (hbot_lt hcy) (hvx.symm.trans hty.symm)
      omega
    · simp only [List.mem_singleton] at hvx hvy
      have h := gridVertex_inj (hbot_lt hcx) (hbot_lt hcy) (hvx.symm.trans hvy)
      have hceq := hbot_inj hcx hcy h.2
      omega
  have hmem_top : ∀ {i j : ℕ} (hi : i < r) (hj : j < 2 * r),
      gridVertex (4 * k) (r - 1 - i) j ∈ B ⟨gridVertex (2 * r) i j, gridVertex_lt (by omega) hj⟩ := by
    intro i j hi hj
    have hrc := hgv_rc (show i < 2 * r by omega) hj
    dsimp only [B, B_rc]; simp only [hrc.1, hrc.2, hi, ↓reduceIte]; simp
  have hmem_mid : ∀ {t j : ℕ} (ht : t ≤ r) (hj : j < 2 * r),
      gridVertex (4 * k) t (botCol twisted k j) ∈
        B ⟨gridVertex (2 * r) r j, gridVertex_lt (by omega) hj⟩ := by
    intro t j ht hj
    have hrc := hgv_rc (show r < 2 * r by omega) hj
    dsimp only [B, B_rc]; simp only [hrc.1, hrc.2, show ¬ r < r by omega, ↓reduceIte]
    exact List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩
  have hmem_bot : ∀ {i j : ℕ} (hi1 : r < i) (hi2 : i < 2 * r) (hj : j < 2 * r),
      gridVertex (4 * k) i (botCol twisted k j) ∈
        B ⟨gridVertex (2 * r) i j, gridVertex_lt hi2 hj⟩ := by
    intro i j hi1 hi2 hj
    have hrc := hgv_rc hi2 hj
    dsimp only [B, B_rc]; simp only [hrc.1, hrc.2, show ¬ i < r by omega, show ¬ i = r by omega, ↓reduceIte]; simp
  have hB_edge : ∀ j : Fin (crossGrid r).m,
      let e := (crossGrid r).edge j
      ∃ h1 : e.1 < (crossGrid r).n, ∃ h2 : e.2 < (crossGrid r).n,
        ∃ a ∈ B ⟨e.1, h1⟩, ∃ b ∈ B ⟨e.2, h2⟩, CG.adj.Adj a b := by
    intro j
    have he := List.getElem_mem j.2
    change (crossGrid r).edge j ∈ (crossGrid r).edges at he
    generalize hge : (crossGrid r).edge j = e at he ⊢
    simp only [crossGrid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (⟨i, hi, c, hc, rfl⟩ | ⟨i, ⟨hi, hmid⟩, c, hc, rfl⟩) | ⟨d, hd, rfl | rfl⟩
    · -- Horizontal edge `(i, c) - (i, c + 1)`.
      refine ⟨gridVertex_lt hi (by omega), gridVertex_lt hi (by omega), ?_⟩
      by_cases hir : i < r
      · exact ⟨_, hmem_top hir (by omega), _, hmem_top hir (by omega), hCG_horiz (by omega) (by omega)⟩
      · by_cases hieq : i = r
        · subst i
          refine ⟨_, hmem_mid (le_refl r) (by omega), _, hmem_mid (le_refl r) (by omega), ?_⟩
          cases twisted
          · simp only [botCol, Bool.false_eq_true, ↓reduceIte]
            have hstep : 4 * k - 1 - c = (4 * k - 1 - (c + 1)) + 1 := by omega
            rw [hstep]; exact (hCG_horiz (by omega) (by omega)).symm
          · simp only [botCol, ↓reduceIte]
            have hstep : 2 * k + (c + 1) = (2 * k + c) + 1 := by omega
            rw [hstep]; exact hCG_horiz (by omega) (by omega)
        · refine ⟨_, hmem_bot (by omega) hi (by omega), _, hmem_bot (by omega) hi (by omega), ?_⟩
          cases twisted
          · simp only [botCol, Bool.false_eq_true, ↓reduceIte]
            have hstep : 4 * k - 1 - c = (4 * k - 1 - (c + 1)) + 1 := by omega
            rw [hstep]; exact (hCG_horiz (by omega) (by omega)).symm
          · simp only [botCol, ↓reduceIte]
            have hstep : 2 * k + (c + 1) = (2 * k + c) + 1 := by omega
            rw [hstep]; exact hCG_horiz (by omega) (by omega)
    · -- Vertical edge `(i, c) - (i + 1, c)` with `i + 1 ≠ r`.
      refine ⟨gridVertex_lt (by omega) hc, gridVertex_lt (by omega) hc, ?_⟩
      by_cases hir : i + 1 < r
      · refine ⟨_, hmem_top (by omega) hc, _, hmem_top hir hc, ?_⟩
        have hstep : r - 1 - i = (r - 1 - (i + 1)) + 1 := by omega
        rw [hstep]; exact (hCG_vert (by omega) (by omega)).symm
      · by_cases hieq : i = r
        · subst i
          exact ⟨_, hmem_mid (le_refl r) hc, _, hmem_bot (by omega) (by omega) hc,
            hCG_vert (by omega) (hbot_lt hc)⟩
        · exact ⟨_, hmem_bot (by omega) (by omega) hc, _, hmem_bot (by omega) (by omega) hc,
            hCG_vert (by omega) (hbot_lt hc)⟩
    · -- Crossing diagonal 1: `(r - 1, 2d) - (r, 2d + 1)`.
      refine ⟨gridVertex_lt (by omega) (by omega), gridVertex_lt (by omega) (by omega),
        _, hmem_top (by omega) (by omega), _, hmem_mid (Nat.zero_le r) (by omega), ?_⟩
      have hr0 : r - 1 - (r - 1) = 0 := by omega
      rw [hr0]
      let m : Fin (2 * k) := ⟨2 * d, by omega⟩
      have h1 : (nestedCrossesPairA k m).1 = 2 * d := rfl
      have h2 : (pairBOf twisted k m).1 = botCol twisted k (2 * d + 1) := by
        cases twisted <;> simp [pairBOf, nestedCrossesPairB, twistedNestedCrossesPairB, botCol, m] <;> omega
      rw [← h2, ← h1]
      exact hCG_match m
    · -- Crossing diagonal 2: `(r - 1, 2d + 1) - (r, 2d)`.
      refine ⟨gridVertex_lt (by omega) (by omega), gridVertex_lt (by omega) (by omega),
        _, hmem_top (by omega) (by omega), _, hmem_mid (Nat.zero_le r) (by omega), ?_⟩
      have hr0 : r - 1 - (r - 1) = 0 := by omega
      rw [hr0]
      let m : Fin (2 * k) := ⟨2 * d + 1, by omega⟩
      have h1 : (nestedCrossesPairA k m).1 = 2 * d + 1 := rfl
      have h2 : (pairBOf twisted k m).1 = botCol twisted k (2 * d) := by
        cases twisted <;> (simp [pairBOf, nestedCrossesPairB, twistedNestedCrossesPairB, botCol, m]; try omega)
      rw [← h2, ← h1]
      exact hCG_match m
  obtain ⟨M, hM_mod, hM_br⟩ := exists_minorModel_of_branches (crossGrid_isValid' r) B
    hB_bound hB_conn hB_disj hB_edge
  refine ⟨M, hM_mod, fun row hrow col hcol => ?_, fun row hr1 hr2 col hcol => ?_⟩
  · rw [hM_br ⟨gridVertex (2 * r) row col, gridVertex_lt (by omega) hcol⟩]
    exact hmem_top hrow hcol
  · rw [hM_br ⟨gridVertex (2 * r) row col, gridVertex_lt hr2 hcol⟩]
    by_cases hreq : row = r
    · subst row; exact hmem_mid (le_refl r) hcol
    · exact hmem_bot (by omega) hr2 hcol

/-! ## 4. `[KTW, Corollary 8.2]` -/

private theorem path_reverse_first_eq {P : Path} (hne : P.verts ≠ []) : P.reverse.first = P.last := by
  unfold Path.reverse Path.first Path.last
  generalize P.verts = vs at hne ⊢
  induction vs using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton xs x _ => simp

private theorem path_reverse_last_eq {P : Path} (hne : P.verts ≠ []) : P.reverse.last = P.first := by
  unfold Path.reverse Path.first Path.last
  cases hv : P.verts with
  | nil => exact (hne hv).elim
  | cons x xs => simp

namespace TracedMap

/-- **`[KTW, Corollary 8.2]`** (`arXiv:2010.12397v2`, pp. 43–44; used in Section 10, Lemma 10.5):

Let `p ≥ 1`. In a cylindrical rendition `(S, R)` with nest `C` of size `s ≥ 4p^2` and `8p^2`
pairwise vertex-disjoint orthogonal radial paths `P` whose society ends appear in cyclic order, let
`L` be a linkage of `4p^2` pairwise vertex-disjoint paths forming a `2p^2`-nested crosses or
`2p^2`-twisted nested crosses transaction coterminal with `P` on `O_0^{full}`. Then `S.graph`
contains a `K_p`-minor model grasped by `C ∪ P`. -/
theorem ktw_corollary_8_2 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (hS_nd : S.sites.Nodup)
    (arcChoice : Fin R.cells.length → Bool)
    {p k s : ℕ} (hp : 1 ≤ p) (hk : 2 * p ^ 2 ≤ k) (hs : 4 * p ^ 2 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin (4 * k) → Path)
    (hP_orth : ∀ c : Fin (4 * k), T.IsOrthogonal arcChoice (by nlinarith)
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin (4 * k), c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    (hP_cyc : CyclicSublist (List.ofFn fun c => (P c).first) S.sites)
    (L : Fin (2 * k) → Path)
    (hL_path : ∀ m : Fin (2 * k), (L m).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ m₁ m₂ : Fin (2 * k), m₁ ≠ m₂ →
      Disjoint {v | v ∈ (L m₁).verts} {v | v ∈ (L m₂).verts})
    (hNC : IsNestedCrosses P L ∨ IsTwistedNestedCrosses P L)
    (hL_cot : IsCoterminal (List.ofFn L) (List.ofFn P)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, by nlinarith⟩) (hN.avoids_center ⟨0, by nlinarith⟩)))) :
    ∃ M : MinorModel, M.IsModel (completeGraph p) S.graph ∧ IsGraspedByNest C P p M := by
  classical
  -- Base case `p = 1`: a single vertex of `P 0 ∩ C 0` gives a grasped `K_1` minor.
  by_cases hp1 : p = 1
  · subst hp1
    obtain ⟨a₀, a₁, ha01, ha1lt, haV, _⟩ := (hP_orth ⟨0, by omega⟩).2 ⟨0, by omega⟩
    let v₀ := (P ⟨0, by omega⟩).verts[a₀]'(by omega)
    have hv₀_P : v₀ ∈ (P ⟨0, by omega⟩).verts := List.getElem_mem _
    have hv₀_C : v₀ ∈ (C ⟨0, by omega⟩).verts := (haV ⟨a₀, by omega⟩).mpr ⟨le_refl _, ha01⟩
    have hv₀_lt : v₀ < S.graph.n := (hP_orth ⟨0, by omega⟩).1.1.2.2.2.1 v₀ hv₀_P
    let M : MinorModel := ⟨[[v₀]], []⟩
    refine ⟨M, ?_, ?_⟩
    · refine ⟨by simp [M, completeGraph], by simp [M, completeGraph, Graph.m], ?_, ?_, ?_, ?_⟩
      · intro x hx v hv
        have hx0 : x = 0 := by simp [completeGraph] at hx; omega
        subst hx0; simp [M, MinorModel.branchSet] at hv; exact hv ▸ hv₀_lt
      · intro x hx
        have hx0 : x = 0 := by simp [completeGraph] at hx; omega
        subst hx0
        have hset : M.branchSet 0 = {v₀} := by ext v; simp [M, MinorModel.branchSet]
        rw [hset]; exact isConnectedSet_singleton' v₀
      · intro x hx y hy hne
        simp [completeGraph] at hx hy; omega
      · intro j; exfalso; have := j.2; simp [completeGraph, Graph.m] at this
    · intro x hx
      have hx0 : x = 0 := by omega
      subst hx0
      have hv₀_M : v₀ ∈ M.branchSet 0 := by simp [M, MinorModel.branchSet]
      constructor
      · exact ⟨{⟨0, by omega⟩}, by simp, fun i hi => by
          simp only [Finset.mem_singleton] at hi; subst hi; exact ⟨v₀, hv₀_C, hv₀_M⟩⟩
      · exact ⟨{⟨0, by omega⟩}, by simp, fun j hj => by
          simp only [Finset.mem_singleton] at hj; subst hj; exact ⟨v₀, hv₀_P, hv₀_M⟩⟩
  -- Main case `p ≥ 2`.
  have hp2 : 2 ≤ p := by omega
  have hk_pos : 0 < k := by nlinarith
  -- Unify nested crosses (`twisted = false`) and twisted nested crosses (`twisted = true`).
  have hex_tw : ∃ (twisted : Bool) (e : Fin (2 * k) ≃ Fin (2 * k)), ∀ m : Fin (2 * k),
      ((L (e m)).first = (P (nestedCrossesPairA k m)).first ∧
        (L (e m)).last = (P (pairBOf twisted k m)).first) ∨
      ((L (e m)).first = (P (pairBOf twisted k m)).first ∧
        (L (e m)).last = (P (nestedCrossesPairA k m)).first) := by
    rcases hNC with ⟨e, he⟩ | ⟨e, he⟩
    · exact ⟨false, e, he⟩
    · exact ⟨true, e, he⟩
  obtain ⟨twisted, e, he⟩ := hex_tw
  -- Orient `L` along `e` into `L' : Fin (2 * k) → Path` from `pairA` to `pairBOf twisted`.
  have hP_first_inj : Function.Injective (fun c : Fin (4 * k) => (P c).first) := by
    intro c₁ c₂ hEq
    by_contra hne
    have hmem : ∀ c : Fin (4 * k), (P c).first ∈ (P c).verts := fun c => by
      cases hv : (P c).verts with
      | nil => exact ((hP_orth c).1.1.1 hv).elim
      | cons x xs => simp [Path.first, hv]
    dsimp only at hEq
    exact Set.disjoint_left.mp (hP_disj c₁ c₂ hne) (hmem c₁) (hEq.symm ▸ hmem c₂)
  have hpair_ne : ∀ m : Fin (2 * k), nestedCrossesPairA k m ≠ pairBOf twisted k m := by
    intro m h
    have hv := congrArg Fin.val h
    cases twisted <;> simp only [nestedCrossesPairA, pairBOf, nestedCrossesPairB,
      twistedNestedCrossesPairB, Bool.false_eq_true, ↓reduceIte] at hv <;> split_ifs at hv <;> omega
  let L' : Fin (2 * k) → Path := fun m =>
    if (L (e m)).first = (P (nestedCrossesPairA k m)).first then L (e m) else (L (e m)).reverse
  have hL'_path : ∀ m : Fin (2 * k), (L' m).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
    intro m; dsimp only [L']; split_ifs
    · exact hL_path (e m)
    · exact Path.reverse_isPathIn (hL_path (e m))
  have hL'_verts : ∀ m : Fin (2 * k), ∀ v, v ∈ (L' m).verts ↔ v ∈ (L (e m)).verts := by
    intro m v; dsimp only [L']; split_ifs
    · exact Iff.rfl
    · exact List.mem_reverse
  have hL'_edges : ∀ m : Fin (2 * k), ∀ ed, ed ∈ (L' m).edges ↔ ed ∈ (L (e m)).edges := by
    intro m ed; dsimp only [L']; split_ifs
    · exact Iff.rfl
    · exact List.mem_reverse
  have hL'_disj : ∀ m₁ m₂ : Fin (2 * k), m₁ ≠ m₂ →
      Disjoint {v | v ∈ (L' m₁).verts} {v | v ∈ (L' m₂).verts} := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact Set.disjoint_left.mp (hL_disj (e m₁) (e m₂) (fun h => hne (e.injective h)))
      ((hL'_verts m₁ v).mp hv1) ((hL'_verts m₂ v).mp hv2)
  have hL'_ends : ∀ m : Fin (2 * k),
      (L' m).first = (P (nestedCrossesPairA k m)).first ∧
      (L' m).last = (P (pairBOf twisted k m)).first := by
    intro m
    have hne_v := (hL_path (e m)).1
    dsimp only [L']
    split_ifs with hf
    · rcases he m with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨h1, h2⟩
      · exact (hpair_ne m (hP_first_inj (hf.symm.trans h1))).elim
    · rcases he m with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact (hf h1).elim
      · exact ⟨(path_reverse_first_eq hne_v).trans h2, (path_reverse_last_eq hne_v).trans h1⟩
  have hL'_cot : IsCoterminal (List.ofFn L') (List.ofFn P)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, by nlinarith⟩) (hN.avoids_center ⟨0, by nlinarith⟩))) := by
    have hU : unionPaths (List.ofFn L') = unionPaths (List.ofFn L) := by
      cases h1 : unionPaths (List.ofFn L') with | mk V1 E1 =>
      cases h2 : unionPaths (List.ofFn L) with | mk V2 E2 =>
      have hV : V1 = V2 := by
        have hV1 : V1 = (unionPaths (List.ofFn L')).verts := by rw [h1]
        have hV2 : V2 = (unionPaths (List.ofFn L)).verts := by rw [h2]
        rw [hV1, hV2]; ext v; simp only [unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
        constructor
        · rintro ⟨_, ⟨m, rfl⟩, hv⟩; exact ⟨L (e m), ⟨e m, rfl⟩, (hL'_verts m v).mp hv⟩
        · rintro ⟨_, ⟨m, rfl⟩, hv⟩
          refine ⟨L' (e.symm m), ⟨e.symm m, rfl⟩, (hL'_verts _ v).mpr ?_⟩
          simpa using hv
      have hE : E1 = E2 := by
        have hE1 : E1 = (unionPaths (List.ofFn L')).edges := by rw [h1]
        have hE2 : E2 = (unionPaths (List.ofFn L)).edges := by rw [h2]
        rw [hE1, hE2]; ext ed; simp only [unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
        constructor
        · rintro ⟨_, ⟨m, rfl⟩, hed⟩; exact ⟨L (e m), ⟨e m, rfl⟩, (hL'_edges m ed).mp hed⟩
        · rintro ⟨_, ⟨m, rfl⟩, hed⟩
          refine ⟨L' (e.symm m), ⟨e.symm m, rfl⟩, (hL'_edges _ ed).mpr ?_⟩
          simpa using hed
      rw [hV, hE]
    unfold IsCoterminal Subgraph.AgreesOn
    rw [hU]
    exact hL_cot
  -- Apply Lemma 10.3 Part 4 on the `h = 4p^2 - 1` working cycles `C_1, ..., C_{4p^2 - 1}`.
  let h_work : ℕ := 4 * p ^ 2 - 1
  have hp2_pos : 1 ≤ p ^ 2 := by nlinarith
  have hh_pos : 0 < h_work := by dsimp only [h_work]; omega
  have hth : 0 + h_work < s := by dsimp only [h_work]; omega
  let P_c : Fin (2 * (2 * k)) → Path := fun c => P ⟨c.1, by omega⟩
  let pA_c : Fin (2 * k) → Fin (2 * (2 * k)) := fun m => ⟨(nestedCrossesPairA k m).1, by omega⟩
  let pB_c : Fin (2 * k) → Fin (2 * (2 * k)) := fun m => ⟨(pairBOf twisted k m).1, by omega⟩
  have hP_c_ofFn : List.ofFn P_c = List.ofFn P := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2; simp [P_c]
  have hP_c_cyc : CyclicSublist (List.ofFn fun c => (P_c c).first) S.sites := by
    have h1 : (List.ofFn fun c => (P_c c).first) = List.ofFn fun c => (P c).first := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2; simp [P_c]
    rwa [h1]
  obtain ⟨W, hW_contact, _, _, _, M_cyl, hM_cyl_mod, hM_cyl_sub⟩ :=
    T.lemma_10_3_part4 hR hCyl hS_nd arcChoice (by nlinarith) hN (t := ⟨0, by nlinarith⟩)
      hh_pos hth (p := 2 * k) (by omega) P_c
      (fun c => hP_orth ⟨c.1, by omega⟩)
      (fun c₁ c₂ hne => hP_disj ⟨c₁.1, by omega⟩ ⟨c₂.1, by omega⟩
        (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this))))
      hP_c_cyc L' pA_c pB_c
      (fun m h => hpair_ne m (Fin.ext (by have := congrArg Fin.val h; exact this)))
      (fun m₁ m₂ h => Fin.ext (by have := congrArg Fin.val h; exact this))
      hL'_path hL'_ends hL'_disj (by rwa [hP_c_ofFn])
  have hM_cyl_mod' : M_cyl.IsModel
      (cylGridWithMatching h_work (4 * k)
        (List.ofFn fun m : Fin (2 * k) => ((nestedCrossesPairA k m).1, (pairBOf twisted k m).1)))
      S.graph := by
    have h4k_eq : 2 * (2 * k) = 4 * k := by omega
    simpa only [h4k_eq, pA_c, pB_c] using hM_cyl_mod
  -- Apply `crossGrid_minor_of_cylGridWithMatching` with `r = p * (p - 1) / 2`.
  let r : ℕ := p * (p - 1) / 2
  have h2r_eq : 2 * r = p * (p - 1) := by
    have heven : 2 ∣ p * (p - 1) := by
      rcases Nat.even_or_odd p with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨q * (q + q - 1), by ring⟩
      · have hsub : 2 * q + 1 - 1 = 2 * q := by omega
        exact ⟨(2 * q + 1) * q, by rw [hsub]; ring⟩
    exact Nat.mul_div_cancel' heven
  have hr_pos : 1 ≤ r := by
    have : 2 ≤ p * (p - 1) := by
      have hp1' : 1 ≤ p - 1 := by omega
      nlinarith
    omega
  have hr_le_k : r ≤ k := by
    have : p * (p - 1) ≤ p ^ 2 := by
      have : p - 1 ≤ p := Nat.sub_le p 1
      nlinarith
    omega
  have h2r_le_h : 2 * r ≤ h_work := by
    have h1 : p * (p - 1) ≤ p ^ 2 := by
      have : p - 1 ≤ p := Nat.sub_le p 1
      nlinarith
    have h2 : 1 ≤ p ^ 2 := by nlinarith
    dsimp only [h_work]; omega
  obtain ⟨M_cross, hM_cross_mod, hM_cross_top, hM_cross_bot⟩ :=
    crossGrid_minor_of_cylGridWithMatching (r := r) (k := k) (h := h_work)
      hr_pos hr_le_k h2r_le_h twisted
  -- Obtain grasped `K_p` minor in `crossGrid r` from `[KTW18, Lemma 3.2]`.
  obtain ⟨M_grid, hM_grid_mod, hM_grid_grasp⟩ := ktw18_lemma_3_2 hp2
  -- Compose `M_grid : K_p ≤_m crossGrid r` with `M_cross : crossGrid r ≤_m CG` and `M_cyl : CG ≤_m S.graph`.
  obtain ⟨M₁, hM₁_mod, hM₁_br⟩ := minorModel_comp (completeGraph_isValid p) hM_grid_mod hM_cross_mod
  obtain ⟨M, hM_mod, hM_br⟩ := minorModel_comp (completeGraph_isValid p) hM₁_mod hM_cyl_mod'
  -- Helper: any `(row, col)` in `M_grid.branchSet x` witnesses a vertex of `M.branchSet x` in
  -- both cycle `1 + ringOf row` and radial path `colOf row col`.
  let ringOf (row : ℕ) : ℕ := if row < r then r - 1 - row else row
  let colOf (row col : ℕ) : ℕ := if row < r then col else botCol twisted k col
  have hring_lt : ∀ row < 2 * r, ringOf row < h_work := fun row hrow => by
    dsimp only [ringOf]; split_ifs <;> omega
  have hcol_lt : ∀ row < 2 * r, ∀ col < 2 * r, colOf row col < 4 * k := fun row _ col hcol => by
    dsimp only [colOf]; split_ifs
    · omega
    · cases twisted <;> simp [botCol] <;> omega
  have hring_inj : ∀ {r₁ r₂ : ℕ}, r₁ < 2 * r → r₂ < 2 * r → ringOf r₁ = ringOf r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    dsimp only [ringOf] at heq; split_ifs at heq <;> omega
  have hcol_inj : ∀ {r₁ r₂ c₁ c₂ : ℕ}, r₁ < 2 * r → r₂ < 2 * r → c₁ < 2 * r → c₂ < 2 * r →
      colOf r₁ c₁ = colOf r₂ c₂ → c₁ = c₂ := by
    intro r₁ r₂ c₁ c₂ _ _ hc1 hc2 heq
    dsimp only [colOf] at heq
    split_ifs at heq
    · exact heq
    · cases twisted <;> simp [botCol] at heq <;> omega
    · cases twisted <;> simp [botCol] at heq <;> omega
    · cases twisted <;> simp [botCol] at heq <;> omega
  have hgrid_to_nest : ∀ (x : Fin p) (row col : ℕ) (hrow : row < 2 * r) (hcol : col < 2 * r),
      gridVertex (2 * r) row col ∈ M_grid.branchSet x.1 →
      ∃ v, v ∈ (C ⟨1 + ringOf row, by have := hring_lt row hrow; omega⟩).verts ∧
           v ∈ (P ⟨colOf row col, hcol_lt row hrow col hcol⟩).verts ∧
           v ∈ M.branchSet x.1 := by
    intro x row col hrow hcol hgv
    have hcg_mem : gridVertex (4 * k) (ringOf row) (colOf row col) ∈
        M_cross.branchSet (gridVertex (2 * r) row col) := by
      dsimp only [ringOf, colOf]
      split_ifs with hlt
      · exact hM_cross_top row hlt col hcol
      · exact hM_cross_bot row (by omega) hrow col hcol
    have hm1_mem : gridVertex (4 * k) (ringOf row) (colOf row col) ∈ M₁.branchSet x.1 := by
      rw [hM₁_br ⟨x.1, x.2⟩]
      exact ⟨gridVertex (2 * r) row col, hgv, hcg_mem⟩
    let rf : Fin h_work := ⟨ringOf row, hring_lt row hrow⟩
    let cf : Fin (2 * (2 * k)) := ⟨colOf row col, by have := hcol_lt row hrow col hcol; omega⟩
    obtain ⟨⟨v, hv_ct⟩⟩ := (W.contact_conn rf cf).nonempty
    have hv_cyl : v ∈ M_cyl.branchSet (gridVertex (4 * k) rf.1 cf.1) := by
      have h4k_eq : 2 * (2 * k) = 4 * k := by omega
      simpa only [h4k_eq] using hM_cyl_sub rf cf hv_ct
    have hv_M : v ∈ M.branchSet x.1 := by
      rw [hM_br ⟨x.1, x.2⟩]
      exact ⟨gridVertex (4 * k) rf.1 cf.1, hm1_mem, hv_cyl⟩
    have hv_PC := (hW_contact rf cf v).mp hv_ct
    exact ⟨v, hv_PC.2, hv_PC.1, hv_M⟩
  -- Deduce `IsGraspedByNest C P p M` from `IsGraspedByGrid (2 * r) (2 * r) p M_grid`.
  refine ⟨M, hM_mod, fun x hx => ?_⟩
  obtain ⟨hrows, hcols⟩ := hM_grid_grasp x hx
  constructor
  · refine ⟨Finset.univ.filter fun i : Fin s => ∃ v ∈ (C i).verts, v ∈ M.branchSet x, ?_,
      fun i hi => (Finset.mem_filter.mp hi).2⟩
    have hcard : ((Finset.range (2 * r)).filter fun i =>
        ∃ j < 2 * r, gridVertex (2 * r) i j ∈ M_grid.branchSet x).card ≤
        (Finset.univ.filter fun i : Fin s => ∃ v ∈ (C i).verts, v ∈ M.branchSet x).card := by
      refine Finset.card_le_card_of_injOn
        (fun i => if hi : i < 2 * r then ⟨1 + ringOf i, by have := hring_lt i hi; omega⟩ else ⟨0, by nlinarith⟩)
        (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
      · rcases Finset.mem_filter.mp hi with ⟨hir, j, hj, hgv⟩
        have hi' := Finset.mem_range.mp hir
        simp only [Finset.mem_coe, hi', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨v, hvC, _, hvM⟩ := hgrid_to_nest ⟨x, hx⟩ i j hi' hj hgv
        exact ⟨v, hvC, hvM⟩
      · have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
        simp only [h1, h2, ↓reduceDIte] at heq
        exact hring_inj h1 h2 (by have := congrArg Fin.val heq; dsimp only at this; omega)
    exact le_trans hrows hcard
  · refine ⟨Finset.univ.filter fun c : Fin (4 * k) => ∃ v ∈ (P c).verts, v ∈ M.branchSet x, ?_,
      fun c hc => (Finset.mem_filter.mp hc).2⟩
    let pickRow (j : ℕ) : ℕ :=
      if h : ∃ i < 2 * r, gridVertex (2 * r) i j ∈ M_grid.branchSet x then h.choose else 0
    have hcard : ((Finset.range (2 * r)).filter fun j =>
        ∃ i < 2 * r, gridVertex (2 * r) i j ∈ M_grid.branchSet x).card ≤
        (Finset.univ.filter fun c : Fin (4 * k) => ∃ v ∈ (P c).verts, v ∈ M.branchSet x).card := by
      refine Finset.card_le_card_of_injOn
        (fun j => if hj : j < 2 * r then
            if hr_j : pickRow j < 2 * r then ⟨colOf (pickRow j) j, hcol_lt _ hr_j j hj⟩
            else ⟨0, by nlinarith⟩
          else ⟨0, by nlinarith⟩)
        (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ heq => ?_)
      · rcases Finset.mem_filter.mp hj with ⟨hjr, hex⟩
        have hj' := Finset.mem_range.mp hjr
        have hpr : pickRow j < 2 * r ∧ gridVertex (2 * r) (pickRow j) j ∈ M_grid.branchSet x := by
          simp only [pickRow, hex, ↓reduceDIte]; exact hex.choose_spec
        simp only [Finset.mem_coe, hj', hpr.1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨v, _, hvP, hvM⟩ := hgrid_to_nest ⟨x, hx⟩ (pickRow j) j hpr.1 hj' hpr.2
        exact ⟨v, hvP, hvM⟩
      · rcases Finset.mem_filter.mp hj₁ with ⟨hjr1, hex1⟩
        rcases Finset.mem_filter.mp hj₂ with ⟨hjr2, hex2⟩
        have hj1' := Finset.mem_range.mp hjr1
        have hj2' := Finset.mem_range.mp hjr2
        have hpr1 : pickRow j₁ < 2 * r := by simp only [pickRow, hex1, ↓reduceDIte]; exact hex1.choose_spec.1
        have hpr2 : pickRow j₂ < 2 * r := by simp only [pickRow, hex2, ↓reduceDIte]; exact hex2.choose_spec.1
        simp only [hj1', hj2', hpr1, hpr2, ↓reduceDIte] at heq
        exact hcol_inj hpr1 hpr2 hj1' hj2' (congrArg Fin.val heq)
    exact le_trans hcols hcard

end TracedMap

end

end MinorDecomp
