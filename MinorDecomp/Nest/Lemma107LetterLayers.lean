module

public import MinorDecomp.Nest.PlanarLayersMixed
import all MinorDecomp.Nest.PlanarLayersMixed
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The level cycles of a crosscap band (`AA`, Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws the face cycles `D_1, …,
D_{3n+2}` of the band. For a crosscap family the paths come in the same order on both boundaries:
around the cycle `C_{g+1+i}` we meet the `X` radial paths, the first gap, the `Y` radial paths and
the second gap, each in index order. So the level cycle of level `i` uses two paths, `A = 2 + i` and
`B = 8n - 3 - i`, and is made of four parts:

* the middle of path `A`, from its `X` contact with the cycle to its `Y` contact;
* the arc of the cycle back from the `Y` contact of `A` to the `X` contact of `B` (it holds the
  contacts of the first gap);
* the middle of path `B`;
* the arc of the cycle from the `Y` contact of `B` around to the `X` contact of `A` (it holds the
  contacts of the second gap).

We build the levels `i < 3n + 3`, since the pieces of the child sphere are cut at the last one.
The construction follows `buildPlanarFaceCycles_mixed`
(`PlanarLayersMixed`), with these four parts in place of its two. `letterCrossCycles_exists` is
the result used later.
-/

namespace MinorDecomp

@[expose] public section

/-- The part of a path between its contacts with a cycle: the radial path `X` from index `ax` to its
restriction index `bx`, the middle `Mid` of the path, and the radial path `Y` back from its
restriction index `by_` to index `ay`. With `ax = ay = 0` it is the whole restricted path. -/
def letterMid (X : Path) (ax bx : ℕ) (Mid Y : Path) (ay by_ : ℕ) : Path :=
  ((X.subpath ax bx).append Mid).append (Y.subpath ay by_).reverse

/-- The first path of level `i`: path `2 + i`. -/
def letterRailA {n : ℕ} (hn : 10 ≤ n) (i : Fin (3 * n + 3)) : Fin (8 * n) :=
  ⟨2 + i.1, by have := i.2; omega⟩

/-- The second path of level `i`: path `8n - 3 - i`. -/
def letterRailB {n : ℕ} (hn : 10 ≤ n) (i : Fin (3 * n + 3)) : Fin (8 * n) :=
  ⟨8 * n - 3 - i.1, by have := i.2; omega⟩

/-- A vertex of a simple path other than its last one. -/
theorem letter_mem_dropLast {P : Path} (hnd : P.verts.Nodup) (hne : P.verts ≠ []) {v : ℕ}
    (hv : v ∈ P.verts.dropLast) : v ∈ P.verts ∧ v ≠ P.last := by
  have hsplit := List.dropLast_append_getLast hne
  have hlast : P.last = P.verts.getLast hne := by
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    rfl
  refine ⟨(List.dropLast_sublist _).subset hv, fun h => ?_⟩
  rw [← hsplit, List.nodup_append] at hnd
  exact hnd.2.2 v hv _ (List.mem_singleton_self _) (h.trans hlast)

/-- **The level cycles of a crosscap band** (`AA`, Lemma 10.7). For each level
`i < 3n + 3`, the cycle `D i` on the cycle `C (g + 1 + i)`, with its two path middles and its two
gap arcs, and the gap radial paths cut at their first opening node. -/
structure LetterCrossCycles {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX radY : Fin (8 * n) → Path) (bx by_ : Fin (8 * n) → ℕ)
    (hbx : ∀ k, bx k + 1 < (radX k).verts.length)
    (hby : ∀ k, by_ k + 1 < (radY k).verts.length)
    (railSub : Fin (8 * n) → Path) (E_rect : Set ℕ)
    {g1 g2 : ℕ} (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) where
  /-- The index on `radX k` of its contact with the cycle of level `i`. -/
  ax : Fin (3 * n + 3) → Fin (8 * n) → ℕ
  /-- The index on `radY k` of its contact with the cycle of level `i`. -/
  ay : Fin (3 * n + 3) → Fin (8 * n) → ℕ
  hax : ∀ i k, ax i k < bx k
  hay : ∀ i k, ay i k < by_ k
  hax_C : ∀ i k, (radX k).verts[ax i k]'(by have := hax i k; have := hbx k; omega) ∈
    (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts
  hay_C : ∀ i k, (radY k).verts[ay i k]'(by have := hay i k; have := hby k; omega) ∈
    (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts
  hmid : ∀ i k,
    let P := letterMid (radX k) (ax i k) (bx k) (rc.emb.pushPath (railSub k)) (radY k) (ay i k)
      (by_ k)
    let r : Fin s := ⟨g.1 + 1 + i.1, by have := i.2; omega⟩
    P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ 2 ≤ P.verts.length ∧
    P.first = (radX k).verts[ax i k]'(by have := hax i k; have := hbx k; omega) ∧
    P.last = (radY k).verts[ay i k]'(by have := hay i k; have := hby k; omega) ∧
    (∀ v ∈ P.verts,
      v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
    (∀ v ∈ P.inner, v ∉ (C r).verts) ∧
    (∀ e ∈ P.edges, e ∉ (C r).edges)
  /-- The vertices of a middle: the end of `radX k`, the path, and the end of `radY k`. -/
  hmid_verts : ∀ i k v,
    v ∈ (letterMid (radX k) (ax i k) (bx k) (rc.emb.pushPath (railSub k)) (radY k) (ay i k)
      (by_ k)).verts ↔
    v ∈ ((radX k).subpath (ax i k) (bx k)).verts ∨ v ∈ (rc.emb.pushPath (railSub k)).verts ∨
      v ∈ ((radY k).subpath (ay i k) (by_ k)).verts
  /-- The arc of the cycle from the `X` contact of path `B` to the `Y` contact of path `A`. -/
  arcG : Fin (3 * n + 3) → Path
  /-- The arc of the cycle from the `Y` contact of path `B` around to the `X` contact of path
  `A`. -/
  arcW : Fin (3 * n + 3) → Path
  harcG : ∀ i,
    let r : Fin s := ⟨g.1 + 1 + i.1, by have := i.2; omega⟩
    (arcG i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    2 ≤ (arcG i).verts.length ∧
    (arcG i).first = (radX (letterRailB hn i)).verts[ax i (letterRailB hn i)]'(by
      have := hax i (letterRailB hn i); have := hbx (letterRailB hn i); omega) ∧
    (arcG i).last = (radY (letterRailA hn i)).verts[ay i (letterRailA hn i)]'(by
      have := hay i (letterRailA hn i); have := hby (letterRailA hn i); omega) ∧
    (∀ v ∈ (arcG i).verts, v ∈ (C r).verts) ∧ (∀ e ∈ (arcG i).edges, e ∈ (C r).edges)
  harcW : ∀ i,
    let r : Fin s := ⟨g.1 + 1 + i.1, by have := i.2; omega⟩
    (arcW i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    2 ≤ (arcW i).verts.length ∧
    (arcW i).first = (radY (letterRailB hn i)).verts[ay i (letterRailB hn i)]'(by
      have := hay i (letterRailB hn i); have := hby (letterRailB hn i); omega) ∧
    (arcW i).last = (radX (letterRailA hn i)).verts[ax i (letterRailA hn i)]'(by
      have := hax i (letterRailA hn i); have := hbx (letterRailA hn i); omega) ∧
    (∀ v ∈ (arcW i).verts, v ∈ (C r).verts) ∧ (∀ e ∈ (arcW i).edges, e ∈ (C r).edges)
  /-- The two arcs of a level are disjoint. -/
  harc_disj : ∀ i, Disjoint {v | v ∈ (arcG i).verts} {v | v ∈ (arcW i).verts}
  /-- The edges of the two arcs lie outside `C_g`. -/
  harc_out : ∀ i, (∀ e ∈ (arcG i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges) ∧
    ∀ e ∈ (arcW i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges
  /-- The level cycle. -/
  D : Fin (3 * n + 3) → Cycle
  /-- The level cycle is glued from its four parts. -/
  hD_eq : ∀ i, D i = gluePathsToCycle
    [letterMid (radX (letterRailA hn i)) (ax i (letterRailA hn i)) (bx (letterRailA hn i))
      (rc.emb.pushPath (railSub (letterRailA hn i))) (radY (letterRailA hn i))
      (ay i (letterRailA hn i)) (by_ (letterRailA hn i)),
     (arcG i).reverse,
     letterMid (radX (letterRailB hn i)) (ax i (letterRailB hn i)) (bx (letterRailB hn i))
      (rc.emb.pushPath (railSub (letterRailB hn i))) (radY (letterRailB hn i))
      (ay i (letterRailB hn i)) (by_ (letterRailB hn i)),
     arcW i]
  hD_cyc : ∀ i, (D i).IsCycleIn S.graph
  hD_verts : ∀ i v, v ∈ (D i).verts ↔
    v ∈ (letterMid (radX (letterRailA hn i)) (ax i (letterRailA hn i)) (bx (letterRailA hn i))
      (rc.emb.pushPath (railSub (letterRailA hn i))) (radY (letterRailA hn i))
      (ay i (letterRailA hn i)) (by_ (letterRailA hn i))).verts ∨
    v ∈ (arcG i).verts ∨
    v ∈ (letterMid (radX (letterRailB hn i)) (ax i (letterRailB hn i)) (bx (letterRailB hn i))
      (rc.emb.pushPath (railSub (letterRailB hn i))) (radY (letterRailB hn i))
      (ay i (letterRailB hn i)) (by_ (letterRailB hn i))).verts ∨
    v ∈ (arcW i).verts
  hD_edges : ∀ i e, e ∈ (D i).edges ↔
    e ∈ (letterMid (radX (letterRailA hn i)) (ax i (letterRailA hn i)) (bx (letterRailA hn i))
      (rc.emb.pushPath (railSub (letterRailA hn i))) (radY (letterRailA hn i))
      (ay i (letterRailA hn i)) (by_ (letterRailA hn i))).edges ∨
    e ∈ (arcG i).edges ∨
    e ∈ (letterMid (radX (letterRailB hn i)) (ax i (letterRailB hn i)) (bx (letterRailB hn i))
      (rc.emb.pushPath (railSub (letterRailB hn i))) (radY (letterRailB hn i))
      (ay i (letterRailB hn i)) (by_ (letterRailB hn i))).edges ∨
    e ∈ (arcW i).edges
  hD_E : ∀ i, ∀ e ∈ (D i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect
  hD_disj : ∀ i j, i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts}
  /-- A level cycle lies inside every later cycle and misses it. -/
  hD_out : ∀ i (r : Fin s), g.1 + 1 + i.1 < r.1 →
    Disjoint {v | v ∈ (D i).verts} {v | v ∈ (C r).verts} ∧
    ∀ v ∈ (D i).verts,
      v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts
  /-- The paths strictly between the two paths of a level miss its cycle. -/
  hfull_miss : ∀ i (k : Fin (8 * n)), (letterRailA hn i).1 < k.1 → k.1 < (letterRailB hn i).1 →
    Disjoint {v | v ∈ (letterMid (radX k) 0 (bx k) (rc.emb.pushPath (railSub k)) (radY k) 0
      (by_ k)).verts} {v | v ∈ (D i).verts}
  fg1 : Fin g1 → ℕ
  fg2 : Fin g2 → ℕ
  hfg1 : ∀ j, fg1 j < (radG1 j).verts.length
  hfg2 : ∀ j, fg2 j < (radG2 j).verts.length
  hG1_trim : ∀ j : Fin g1,
    let Pout := (radG1 j).subpath 0 (fg1 j)
    (radG1 j).verts[fg1 j]'(hfg1 j) ∈ rc.Ω_g ∧
    (radG1 j).verts[fg1 j]'(hfg1 j) ∈ (C g).verts ∧
    (∀ t (ht : t < fg1 j), (radG1 j).verts[t]'(Nat.lt_trans ht (hfg1 j)) ∉ rc.Ω_g) ∧
    Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts
      (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
    ∀ i : Fin (3 * n + 3),
      IsOrthogonalToCycle Pout (D i) ∧
      ∀ v, (v ∈ Pout.verts ∧ v ∈ (D i).verts) ↔
        (v ∈ (radG1 j).verts ∧ v ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts)
  hG2_trim : ∀ j : Fin g2,
    let Pout := (radG2 j).subpath 0 (fg2 j)
    (radG2 j).verts[fg2 j]'(hfg2 j) ∈ rc.Ω_g ∧
    (radG2 j).verts[fg2 j]'(hfg2 j) ∈ (C g).verts ∧
    (∀ t (ht : t < fg2 j), (radG2 j).verts[t]'(Nat.lt_trans ht (hfg2 j)) ∉ rc.Ω_g) ∧
    Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts
      (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
    ∀ i : Fin (3 * n + 3),
      IsOrthogonalToCycle Pout (D i) ∧
      ∀ v, (v ∈ Pout.verts ∧ v ∈ (D i).verts) ↔
        (v ∈ (radG2 j).verts ∧ v ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts)
  /-- The contacts of the first gap lie on `arcG i` in gap order. -/
  hG1_order : ∀ i (w : Fin g1 → ℕ),
    (∀ j, w j ∈ ((radG1 j).subpath 0 (fg1 j)).verts ∧ w j ∈ (D i).verts) →
    (List.ofFn w).Sublist (arcG i).verts
  /-- The contacts of the second gap lie on `arcW i` in gap order. -/
  hG2_order : ∀ i (w : Fin g2 → ℕ),
    (∀ j, w j ∈ ((radG2 j).subpath 0 (fg2 j)).verts ∧ w j ∈ (D i).verts) →
    (List.ofFn w).Sublist (arcW i).verts
  /-- The cut gap radial paths miss every path. -/
  hgap_miss : ∀ k : Fin (8 * n),
    (∀ j : Fin g1, Disjoint {v | v ∈ (letterMid (radX k) 0 (bx k) (rc.emb.pushPath (railSub k))
      (radY k) 0 (by_ k)).verts} {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts}) ∧
    (∀ j : Fin g2, Disjoint {v | v ∈ (letterMid (radX k) 0 (bx k) (rc.emb.pushPath (railSub k))
      (radY k) 0 (by_ k)).verts} {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts})

set_option maxHeartbeats 2000000 in
/-- **The level cycles of a crosscap band exist** (`AA`, Lemma 10.7). The input is
the input of `buildPlanarFaceCycles_mixed`, with the radial paths around the society in the crosscap
order `X`, first gap, `Y`, second gap. For each level we take the contacts of all radial paths with
the cycle in order (`lemma_10_3_part2_order`), the middles of the two paths at the cycle
(`railMiddleAtRing_mixed`), and the two arcs of the cycle between them. The four parts meet only at
their ends, since a middle meets the cycle only at its ends and the contacts of different radial
paths lie in disjoint intervals of the cycle. -/
theorem letterCrossCycles_exists {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX radY : Fin (8 * n) → Path)
    (hRadX_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX k))
    (hRadY_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY k))
    (bx by_ : Fin (8 * n) → ℕ)
    (hbx : ∀ k, bx k + 1 < (radX k).verts.length)
    (hby : ∀ k, by_ k + 1 < (radY k).verts.length)
    (hbx_Cg : ∀ k, (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) ∈ (C g).verts)
    (hby_Cg : ∀ k, (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)) ∈ (C g).verts)
    (E_rect : Set ℕ)
    (hbx_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radX k).subpath 0 (bx k)).edges,
        e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
    (hby_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radY k).subpath 0 (by_ k)).edges,
        e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
    (railSub : Fin (8 * n) → Path)
    (hrailSub_path : ∀ k, (railSub k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n}
      {e | e < rc.S_g.graph.m})
    (hrailSub_proper : ∀ k, ∀ v ∈ (railSub k).inner, v ∉ rc.S_g.sites)
    (hrailSub_first : ∀ k, rc.emb.vEmb (railSub k).first =
      (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)))
    (hrailSub_last : ∀ k, rc.emb.vEmb (railSub k).last =
      (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)))
    (hrailSub_Erect : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ (rc.emb.pushPath (railSub k)).edges, e ∈ E_rect)
    (hbx_disj_self : ∀ k, ∀ v ∈ ((radX k).subpath 0 (bx k)).verts,
      v ∈ (rc.emb.pushPath (railSub k)).verts →
        v = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)))
    (hby_disj_self : ∀ k, ∀ v ∈ ((radY k).subpath 0 (by_ k)).verts,
      v ∈ (rc.emb.pushPath (railSub k)).verts →
        v = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)))
    (hfull_disj : ∀ k₁ k₂ : Fin (8 * n), k₁ ≠ k₂ →
      Disjoint {v | v ∈ (letterMid (radX k₁) 0 (bx k₁) (rc.emb.pushPath (railSub k₁)) (radY k₁) 0
        (by_ k₁)).verts}
        {v | v ∈ (letterMid (radX k₂) 0 (bx k₂) (rc.emb.pushPath (railSub k₂)) (radY k₂) 0
          (by_ k₂)).verts})
    {g1 g2 : ℕ} (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path :=
        List.ofFn radX ++ List.ofFn radG1 ++ List.ofFn radY ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path :=
        List.ofFn radX ++ List.ofFn radG1 ++ List.ofFn radY ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites) :
    Nonempty (LetterCrossCycles T hR arcChoice hn hN hg_room rc radX radY bx by_ hbx hby railSub
      E_rect radG1 radG2) := by
  classical
  let fullRail (k : Fin (8 * n)) : Path :=
    letterMid (radX k) 0 (bx k) (rc.emb.pushPath (railSub k)) (radY k) 0 (by_ k)
  let K := 8 * n + g1 + 8 * n + g2
  have hK_pos : 0 < K := by omega
  let idxX (k : Fin (8 * n)) : Fin K := ⟨k.1, by have := k.2; omega⟩
  let idxG1 (j : Fin g1) : Fin K := ⟨8 * n + j.1, by have := j.2; omega⟩
  let idxY (k : Fin (8 * n)) : Fin K := ⟨8 * n + g1 + k.1, by have := k.2; omega⟩
  let idxG2 (j : Fin g2) : Fin K := ⟨8 * n + g1 + 8 * n + j.1, by have := j.2; omega⟩
  let allList : List Path :=
    List.ofFn radX ++ List.ofFn radG1 ++ List.ofFn radY ++ List.ofFn radG2
  have hall_len : allList.length = K := by simp [allList, K]; omega
  let R_all : Fin K → Path := fun t => allList[t.1]'(hall_len.symm ▸ t.2)
  have hR_X : ∀ k : Fin (8 * n), R_all (idxX k) = radX k := fun k => by
    have := k.2
    simp only [R_all, allList, idxX]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_append_left (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
  have hR_G1 : ∀ j : Fin g1, R_all (idxG1 j) = radG1 j := fun j => by
    have := j.2
    simp only [R_all, allList, idxG1]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
    simp
  have hR_Y : ∀ k : Fin (8 * n), R_all (idxY k) = radY k := fun k => by
    have := k.2
    simp only [R_all, allList, idxY]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_append_right (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_ofFn]
    simp
  have hR_G2 : ∀ j : Fin g2, R_all (idxG2 j) = radG2 j := fun j => by
    have := j.2
    simp only [R_all, allList, idxG2]
    rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_ofFn]
    congr 1
    ext
    simp only [List.length_append, List.length_ofFn]
    omega
  have hR_orth : ∀ t : Fin K, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_all t) := by
    intro t
    by_cases h1 : t.1 < 8 * n
    · exact (show t = idxX ⟨t.1, h1⟩ from Fin.ext rfl) ▸ hR_X _ ▸ hRadX_orth _
    · by_cases h2 : t.1 < 8 * n + g1
      · exact (show t = idxG1 ⟨t.1 - 8 * n, by omega⟩ from
          Fin.ext (by dsimp only [idxG1]; omega)) ▸ hR_G1 _ ▸ hG1_orth _
      · by_cases h3 : t.1 < 8 * n + g1 + 8 * n
        · exact (show t = idxY ⟨t.1 - (8 * n + g1), by omega⟩ from
            Fin.ext (by dsimp only [idxY]; omega)) ▸ hR_Y _ ▸ hRadY_orth _
        · have := t.2
          exact (show t = idxG2 ⟨t.1 - (8 * n + g1 + 8 * n), by omega⟩ from
            Fin.ext (by dsimp only [idxG2]; omega)) ▸ hR_G2 _ ▸ hG2_orth _
  have hR_disj : ∀ a b : Fin K, a ≠ b →
      Disjoint {v | v ∈ (R_all a).verts} {v | v ∈ (R_all b).verts} := fun a b hab =>
    hAll_disj ⟨a.1, hall_len.symm ▸ a.2⟩ ⟨b.1, hall_len.symm ▸ b.2⟩
      (fun h => hab (Fin.ext (Fin.mk.inj h)))
  have hR_cyc : CyclicSublist (List.ofFn fun t : Fin K => (R_all t).first) S.sites := by
    have heq : List.ofFn (fun t : Fin K => (R_all t).first) = allList.map Path.first :=
      List.ext_getElem (by simp [hall_len]) fun i _ _ => by simp [R_all]
    rw [heq]; exact hAll_cyc
  have hXY_disj : ∀ k : Fin (8 * n), Disjoint {v | v ∈ (radX k).verts} {v | v ∈ (radY k).verts} :=
    fun k => by
      have := hR_disj (idxX k) (idxY k) (by
        intro h; have := congrArg Fin.val h; dsimp only [idxX, idxY] at this; omega)
      rwa [hR_X, hR_Y] at this
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  -- The gap radial paths, cut at their first opening node.
  have htrim1 : ∀ j : Fin g1, ∃ (fg : ℕ) (hfg : fg < (radG1 j).verts.length),
      let Pout := (radG1 j).subpath 0 fg
      (radG1 j).verts[fg]'hfg ∈ rc.Ω_g ∧
      (radG1 j).verts[fg]'hfg ∈ (C g).verts ∧
      (∀ t (ht : t < fg), (radG1 j).verts[t]'(Nat.lt_trans ht hfg) ∉ rc.Ω_g) ∧
      Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts
        (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      (∀ r : Fin s, g < r → IsOrthogonalToCycle Pout (C r) ∧
        (∀ v, (v ∈ Pout.verts ∧ v ∈ (C r).verts) ↔
          (v ∈ (radG1 j).verts ∧ v ∈ (C r).verts))) := fun j => by
    obtain ⟨fg, hfg, hΩ, hCg, hPout, _, _, hnotI, hr⟩ :=
      trimGapRadialAtCrop T hR hCyl arcChoice hs hN rc (hG1_orth j)
    refine ⟨fg, hfg, hΩ, hCg, fun t ht hvΩ => hnotI t ht ?_, hPout,
      fun r hgr => ⟨(hr r hgr).1, (hr r hgr).2.1⟩⟩
    exact ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸
      (rc.hΩ_track _).mp hvΩ).1
  choose fg1 hfg1 hfg1_Ω hfg1_Cg hfg1_pre hG1_out hG1_rings using htrim1
  have htrim2 : ∀ j : Fin g2, ∃ (fg : ℕ) (hfg : fg < (radG2 j).verts.length),
      let Pout := (radG2 j).subpath 0 fg
      (radG2 j).verts[fg]'hfg ∈ rc.Ω_g ∧
      (radG2 j).verts[fg]'hfg ∈ (C g).verts ∧
      (∀ t (ht : t < fg), (radG2 j).verts[t]'(Nat.lt_trans ht hfg) ∉ rc.Ω_g) ∧
      Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts
        (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      (∀ r : Fin s, g < r → IsOrthogonalToCycle Pout (C r) ∧
        (∀ v, (v ∈ Pout.verts ∧ v ∈ (C r).verts) ↔
          (v ∈ (radG2 j).verts ∧ v ∈ (C r).verts))) := fun j => by
    obtain ⟨fg, hfg, hΩ, hCg, hPout, _, _, hnotI, hr⟩ :=
      trimGapRadialAtCrop T hR hCyl arcChoice hs hN rc (hG2_orth j)
    refine ⟨fg, hfg, hΩ, hCg, fun t ht hvΩ => hnotI t ht ?_, hPout,
      fun r hgr => ⟨(hr r hgr).1, (hr r hgr).2.1⟩⟩
    exact ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸
      (rc.hΩ_track _).mp hvΩ).1
  choose fg2 hfg2 hfg2_Ω hfg2_Cg hfg2_pre hG2_out hG2_rings using htrim2
  -- The contacts with the cycle of each level, in order.
  let ringAt (i : Fin (3 * n + 3)) : Fin s := ⟨g.1 + 1 + i.1, by have := i.2; omega⟩
  have hring_gt : ∀ i : Fin (3 * n + 3), g < ringAt i := fun i => Fin.mk_lt_mk.mpr (by omega)
  let Cori (i : Fin (3 * n + 3)) : Cycle :=
    T.orientedCycle hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))
  have hCori_cyc : ∀ i, (Cori i).IsCycleIn S.graph := fun i =>
    T.orientedCycle_isCycleIn hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))
  have hCori_verts_iff : ∀ i v, v ∈ (Cori i).verts ↔ v ∈ (C (ringAt i)).verts := fun i v => by
    change v ∈ (T.orientedCycle hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))).verts ↔ _
    rw [T.orientedCycle_verts]; unfold TracedMap.orientedVerts; split_ifs <;> simp
  have hCori_edges_iff : ∀ i e, e ∈ (Cori i).edges ↔ e ∈ (C (ringAt i)).edges := fun i e =>
    T.mem_orientedCycle_edges_iff hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i)) e
  have horder_i : ∀ i : Fin (3 * n + 3),
      ∃ (rot : ℕ) (lo hi : Fin K → ℕ),
        (∀ t : Fin K, lo t ≤ hi t ∧ hi t < (Cori i).verts.length) ∧
        (∀ t₁ t₂ : Fin K, t₁ < t₂ → hi t₁ < lo t₂) ∧
        (∀ t : Fin K, ∀ v : ℕ, (v ∈ (R_all t).verts ∧ v ∈ (C (ringAt i)).verts) ↔
          ∃ q, lo t ≤ q ∧ q ≤ hi t ∧ ∃ hq : q < ((Cori i).verts.rotate rot).length,
            ((Cori i).verts.rotate rot)[q]'hq = v) := fun i => by
    obtain ⟨⟨rot, lo, hi, _, hle, hlt, hiff⟩, _⟩ :=
      T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN hK_pos R_all hR_orth hR_disj hR_cyc
        (ringAt i)
    exact ⟨rot, lo, hi, hle, hlt, hiff⟩
  choose rot lo hi hlo_le hhi_lt hcontact_iff using horder_i
  -- The middles of the paths at each cycle.
  have hmid := fun (i : Fin (3 * n + 3)) (k : Fin (8 * n)) =>
    railMiddleAtRing_mixed T hR hCyl arcChoice hs hN (hring_gt i) rc Set.univ (hRadX_orth k)
      (hRadY_orth k) (hXY_disj k) (hbx k) (hby k) (hbx_Cg k) (hby_Cg k)
      (fun _ _ => Or.inr trivial) (fun _ _ => Or.inr trivial)
      (hrailSub_path k) (hrailSub_first k) (hrailSub_last k) (hbx_disj_self k) (hby_disj_self k)
  choose a1 b1 ha1_lt hb1_lt ha1_C hb1_C hPmid_path hPmid_len2 hPmid_f hPmid_l hPmid_v hPmid_I
    hPmid_in hPmid_e using hmid
  let Pmid (i : Fin (3 * n + 3)) (k : Fin (8 * n)) : Path :=
    letterMid (radX k) (a1 i k) (bx k) (rc.emb.pushPath (railSub k)) (radY k) (b1 i k) (by_ k)
  have hqX_ex : ∀ i k, ∃ q, lo i (idxX k) ≤ q ∧ q ≤ hi i (idxX k) ∧
      ∃ hq : q < ((Cori i).verts.rotate (rot i)).length,
        ((Cori i).verts.rotate (rot i))[q]'hq =
          (radX k).verts[a1 i k]'(Nat.lt_trans (ha1_lt i k) (Nat.lt_of_succ_lt (hbx k))) :=
    fun i k => (hcontact_iff i (idxX k) _).mp ⟨by rw [hR_X k]; exact List.getElem_mem _, ha1_C i k⟩
  have hqY_ex : ∀ i k, ∃ q, lo i (idxY k) ≤ q ∧ q ≤ hi i (idxY k) ∧
      ∃ hq : q < ((Cori i).verts.rotate (rot i)).length,
        ((Cori i).verts.rotate (rot i))[q]'hq =
          (radY k).verts[b1 i k]'(Nat.lt_trans (hb1_lt i k) (Nat.lt_of_succ_lt (hby k))) :=
    fun i k => (hcontact_iff i (idxY k) _).mp ⟨by rw [hR_Y k]; exact List.getElem_mem _, hb1_C i k⟩
  choose qX hqX_lo hqX_hi hqX_lt hqX_eq using hqX_ex
  choose qY hqY_lo hqY_hi hqY_lt hqY_eq using hqY_ex
  have hqY_ltL : ∀ i k, qY i k < (Cori i).verts.length := fun i k => by
    have := hqY_lt i k; rwa [List.length_rotate] at this
  have hqX_ltL : ∀ i k, qX i k < (Cori i).verts.length := fun i k => by
    have := hqX_lt i k; rwa [List.length_rotate] at this
  -- The order of the contacts: `X` before the first gap before `Y` before the second gap.
  have hq_ord : ∀ i (t₁ t₂ : Fin K), t₁ < t₂ → hi i t₁ < lo i t₂ := hhi_lt
  let kA (i : Fin (3 * n + 3)) : Fin (8 * n) := letterRailA hn i
  let kB (i : Fin (3 * n + 3)) : Fin (8 * n) := letterRailB hn i
  have hAB : ∀ i, (kA i).1 < (kB i).1 := fun i => by
    have := i.2; dsimp only [kA, kB, letterRailA, letterRailB]; omega
  have hXA_XB : ∀ i, qX i (kA i) < qX i (kB i) := fun i => by
    have h := hhi_lt i (idxX (kA i)) (idxX (kB i)) (Fin.mk_lt_mk.mpr (hAB i))
    have := hqX_hi i (kA i); have := hqX_lo i (kB i); omega
  have hXB_YA : ∀ i, qX i (kB i) < qY i (kA i) := fun i => by
    have h := hhi_lt i (idxX (kB i)) (idxY (kA i)) (Fin.mk_lt_mk.mpr (by
      have := (kB i).2; omega))
    have := hqX_hi i (kB i); have := hqY_lo i (kA i); omega
  have hYA_YB : ∀ i, qY i (kA i) < qY i (kB i) := fun i => by
    have h := hhi_lt i (idxY (kA i)) (idxY (kB i)) (Fin.mk_lt_mk.mpr (by
      have := hAB i; omega))
    have := hqY_hi i (kA i); have := hqY_lo i (kB i); omega
  have hXA_YB : ∀ i, qX i (kA i) < qY i (kB i) := fun i => by
    have := hXA_XB i; have := hXB_YA i; have := hYA_YB i; omega
  -- The two arcs and the cycle.
  let arcG (i : Fin (3 * n + 3)) : Path :=
    cycleArcPath (Cori i) ((rot i + qX i (kB i)) % (Cori i).verts.length)
      ((rot i + qY i (kA i)) % (Cori i).verts.length)
  let arcW (i : Fin (3 * n + 3)) : Path :=
    cycleArcPath (Cori i) ((rot i + qY i (kB i)) % (Cori i).verts.length)
      ((rot i + qX i (kA i)) % (Cori i).verts.length)
  have hG_props := fun i => rotArcFwd_props (hCori_cyc i) (rot i) (hXB_YA i) (hqY_ltL i (kA i))
  have hW_props := fun i => rotArcWrap_props (hCori_cyc i) (rot i) (hXA_YB i) (hqY_ltL i (kB i))
  have hrot_inj : ∀ i (q q' : ℕ) (hq : q < ((Cori i).verts.rotate (rot i)).length)
      (hq' : q' < ((Cori i).verts.rotate (rot i)).length),
      ((Cori i).verts.rotate (rot i))[q]'hq = ((Cori i).verts.rotate (rot i))[q']'hq' →
      q = q' := fun i q q' hq hq' h =>
    (List.Nodup.getElem_inj_iff (List.nodup_rotate.mpr (hCori_cyc i).2.2.1)).mp h
  have hG_inC : ∀ i, ∀ v ∈ (arcG i).verts, v ∈ (C (ringAt i)).verts := fun i v hv => by
    obtain ⟨_, _, _, _, ha_v, _⟩ := hG_props i
    obtain ⟨_, _, _, _, heq⟩ := (ha_v v).mp hv
    exact (hCori_verts_iff i v).mp (heq ▸ List.mem_rotate.mp (List.getElem_mem _))
  have hW_inC : ∀ i, ∀ v ∈ (arcW i).verts, v ∈ (C (ringAt i)).verts := fun i v hv => by
    obtain ⟨_, _, _, _, ha_v, _⟩ := hW_props i
    obtain ⟨_, _, _, heq⟩ := (ha_v v).mp hv
    exact (hCori_verts_iff i v).mp (heq ▸ List.mem_rotate.mp (List.getElem_mem _))
  have hG_eC : ∀ i, ∀ e ∈ (arcG i).edges, e ∈ (C (ringAt i)).edges := fun i e he =>
    (hCori_edges_iff i e).mp ((hG_props i).2.2.2.2.2 e he)
  have hW_eC : ∀ i, ∀ e ∈ (arcW i).edges, e ∈ (C (ringAt i)).edges := fun i e he =>
    (hCori_edges_iff i e).mp ((hW_props i).2.2.2.2.2 e he)
  have hPmid_C_only : ∀ i k v, v ∈ (Pmid i k).verts → v ∈ (C (ringAt i)).verts →
      v = (Pmid i k).first ∨ v = (Pmid i k).last := fun i k v hv hC => by
    by_cases hf : v = (Pmid i k).first
    · exact Or.inl hf
    · by_cases hl : v = (Pmid i k).last
      · exact Or.inr hl
      · exact ((hPmid_in i k v ((Path.mem_inner_iff (hPmid_path i k).2.1 (hPmid_path i k).1
          v).mpr ⟨hv, hf, hl⟩)).1 hC).elim
  -- Each middle lies on its whole path.
  have hPmid_sub_full : ∀ i k v, v ∈ (Pmid i k).verts → v ∈ (fullRail k).verts := by
    intro i k v hv
    have hPa0 : ((radX k).subpath 0 (bx k)).verts ≠ [] := fun h => by
      have := congrArg List.length h; simp [Path.subpath_verts_length] at this
    have hPm0 : (rc.emb.pushPath (railSub k)).verts ≠ [] := by
      simp [SocietyEmbed.pushPath, (hrailSub_path k).1]
    have hPb0 : ((radY k).subpath 0 (by_ k)).reverse.verts ≠ [] := fun h => by
      have := congrArg List.length h; simp [Path.reverse, Path.subpath_verts_length] at this
    have hPa_l : ((radX k).subpath 0 (bx k)).last = (rc.emb.pushPath (railSub k)).first := by
      rw [Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k))]
      cases hv' : (railSub k).verts with
      | nil => exact ((hrailSub_path k).1 hv').elim
      | cons x xs => simpa [SocietyEmbed.pushPath, Path.first, hv'] using (hrailSub_first k).symm
    have hPm_l : (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).last =
        ((radY k).subpath 0 (by_ k)).reverse.first := by
      rw [Path.append_last hPa0 hPm0 hPa_l, Path.reverse_first (by
          intro h; have := congrArg List.length h; simp [Path.subpath_verts_length] at this),
        Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k))]
      have hpos := List.length_pos_of_ne_nil (hrailSub_path k).1
      have hll : (rc.emb.pushPath (railSub k)).last = rc.emb.vEmb (railSub k).last := by
        rw [path_last_eq_end' (by simp [SocietyEmbed.pushPath]; exact hpos),
          path_last_eq_end' hpos]
        simp [SocietyEmbed.pushPath]
      exact hll.trans (hrailSub_last k)
    have hPaPm_ne : (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).verts ≠
        [] := fun h => by
      have := congrArg List.length h
      simp only [Path.append, List.length_append, List.length_nil] at this
      exact hPa0 (List.eq_nil_of_length_eq_zero (by omega))
    change v ∈ ((((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).append
      ((radY k).subpath 0 (by_ k)).reverse).verts
    rw [Path.mem_append_verts_iff hPaPm_ne hPb0 hPm_l, Path.mem_append_verts_iff hPa0 hPm0 hPa_l]
    rcases (hPmid_v i k v).mp hv with h1 | h2 | h3
    · left; left
      obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (ha1_lt i k))
        (Nat.lt_of_succ_lt (hbx k)) v).mp h1
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) _).mpr
        ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
    · exact Or.inl (Or.inr h2)
    · right; simp only [Path.reverse, List.mem_reverse]
      obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (hb1_lt i k))
        (Nat.lt_of_succ_lt (hby k)) v).mp h3
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) _).mpr
        ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
  have hkAB_ne : ∀ i, kA i ≠ kB i := fun i h => by
    have := congrArg Fin.val h; have := hAB i; omega
  have hPmid_AB : ∀ i, Disjoint {v | v ∈ (Pmid i (kA i)).verts} {v | v ∈ (Pmid i (kB i)).verts} :=
    fun i => Set.disjoint_left.mpr fun v h1 h2 => Set.disjoint_left.mp (hfull_disj _ _ (hkAB_ne i))
      (hPmid_sub_full i _ v h1) (hPmid_sub_full i _ v h2)
  have hGW : ∀ i, Disjoint {v | v ∈ (arcG i).verts} {v | v ∈ (arcW i).verts} := fun i =>
    Set.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨q, _, hq1, hq2, hqv⟩ := ((hG_props i).2.2.2.2.1 v).mp h1
      obtain ⟨q', _, hq', hqv'⟩ := ((hW_props i).2.2.2.2.1 v).mp h2
      have := hrot_inj i _ _ _ _ (hqv.trans hqv'.symm)
      have := hXA_XB i; have := hYA_YB i
      omega
  have hedge_disj : ∀ {P Q : Path} {V1 E1 V2 E2 : Set ℕ}, P.IsPathIn S.graph V1 E1 →
      Q.IsPathIn S.graph V2 E2 → Disjoint {v | v ∈ P.verts} {v | v ∈ Q.verts} →
      Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges} := fun hP hQ hd =>
    Set.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp h1
      exact disjoint_paths_no_shared_edge hP hQ hd h2 ⟨q, hq⟩ rfl
  have hmid_arc_e : ∀ i k (P : Path), (∀ e ∈ P.edges, e ∈ (C (ringAt i)).edges) →
      Disjoint {e | e ∈ (Pmid i k).edges} {e | e ∈ P.edges} := fun i k P hP =>
    Set.disjoint_left.mpr fun e h1 h2 => (hPmid_e i k e h1).2.1 (hP e h2)
  -- The four parts of the cycle of level `i`.
  let segs (i : Fin (3 * n + 3)) : List Path :=
    [Pmid i (kA i), (arcG i).reverse, Pmid i (kB i), arcW i]
  let D (i : Fin (3 * n + 3)) : Cycle := gluePathsToCycle (segs i)
  have hD_props : ∀ i : Fin (3 * n + 3),
      (D i).IsCycleIn S.graph ∧
      (∀ v, v ∈ (D i).verts ↔ v ∈ (Pmid i (kA i)).verts ∨ v ∈ (arcG i).verts ∨
        v ∈ (Pmid i (kB i)).verts ∨ v ∈ (arcW i).verts) ∧
      (∀ e, e ∈ (D i).edges ↔ e ∈ (Pmid i (kA i)).edges ∨ e ∈ (arcG i).edges ∨
        e ∈ (Pmid i (kB i)).edges ∨ e ∈ (arcW i).edges) := fun i => by
    obtain ⟨hG_path, hG_len, hG_f, hG_l, hG_v, _⟩ := hG_props i
    obtain ⟨hW_path, hW_len, hW_f, hW_l, hW_v, _⟩ := hW_props i
    have hGr_path := Path.reverse_isPathIn hG_path
    have j0 : (Pmid i (kA i)).last = (arcG i).reverse.first := by
      rw [Path.reverse_first hG_path.1, hG_l, hqY_eq]; exact hPmid_l i (kA i)
    have j1 : (arcG i).reverse.last = (Pmid i (kB i)).first := by
      rw [Path.reverse_last hG_path.1, hG_f, hqX_eq]; exact (hPmid_f i (kB i)).symm
    have j2 : (Pmid i (kB i)).last = (arcW i).first := by
      rw [hW_f, hqY_eq]; exact hPmid_l i (kB i)
    have j3 : (arcW i).last = (Pmid i (kA i)).first := by
      rw [hW_l, hqX_eq]; exact (hPmid_f i (kA i)).symm
    have hpos : ∀ v (hv : v ∈ (C (ringAt i)).verts) k, v = (Pmid i k).first →
        ∃ hq : qX i k < ((Cori i).verts.rotate (rot i)).length,
          ((Cori i).verts.rotate (rot i))[qX i k]'hq = v := fun v _ k h =>
      ⟨hqX_lt i k, (hqX_eq i k).trans ((hPmid_f i k).symm.trans h.symm)⟩
    have hposY : ∀ v k, v = (Pmid i k).last →
        ∃ hq : qY i k < ((Cori i).verts.rotate (rot i)).length,
          ((Cori i).verts.rotate (rot i))[qY i k]'hq = v := fun v k h =>
      ⟨hqY_lt i k, (hqY_eq i k).trans ((hPmid_l i k).symm.trans h.symm)⟩
    have d01 : Disjoint {v | v ∈ (Pmid i (kA i)).verts.dropLast}
        {v | v ∈ (arcG i).reverse.verts.dropLast} := Set.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨hv1, hne1⟩ := letter_mem_dropLast (hPmid_path i (kA i)).2.1 (hPmid_path i (kA i)).1 h1
      obtain ⟨hv2, _⟩ := letter_mem_dropLast hGr_path.2.1 hGr_path.1 h2
      have hv2' : v ∈ (arcG i).verts := List.mem_reverse.mp hv2
      rcases hPmid_C_only i (kA i) v hv1 (hG_inC i v hv2') with hf | hl
      · obtain ⟨q, _, hq1, _, hqv⟩ := (hG_v v).mp hv2'
        obtain ⟨_, hq'⟩ := hpos v (hG_inC i v hv2') (kA i) hf
        have := hrot_inj i _ _ _ _ (hqv.trans hq'.symm)
        have := hXA_XB i; omega
      · exact hne1 hl
    have d02 : Disjoint {v | v ∈ (Pmid i (kA i)).verts.dropLast}
        {v | v ∈ (Pmid i (kB i)).verts.dropLast} := Set.disjoint_left.mpr fun v h1 h2 =>
      Set.disjoint_left.mp (hPmid_AB i) ((List.dropLast_sublist _).subset h1)
        ((List.dropLast_sublist _).subset h2)
    have d03 : Disjoint {v | v ∈ (Pmid i (kA i)).verts.dropLast}
        {v | v ∈ (arcW i).verts.dropLast} := Set.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨hv1, _⟩ := letter_mem_dropLast (hPmid_path i (kA i)).2.1 (hPmid_path i (kA i)).1 h1
      obtain ⟨hv2, hne2⟩ := letter_mem_dropLast hW_path.2.1 hW_path.1 h2
      rcases hPmid_C_only i (kA i) v hv1 (hW_inC i v hv2) with hf | hl
      · exact hne2 (hf.trans j3.symm)
      · obtain ⟨q, _, hq1, hqv⟩ := (hW_v v).mp hv2
        obtain ⟨_, hq'⟩ := hposY v (kA i) hl
        have := hrot_inj i _ _ _ _ (hqv.trans hq'.symm)
        have := hXA_XB i; have := hXB_YA i; have := hYA_YB i; omega
    have d12 : Disjoint {v | v ∈ (arcG i).reverse.verts.dropLast}
        {v | v ∈ (Pmid i (kB i)).verts.dropLast} := Set.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨hv1, hne1⟩ := letter_mem_dropLast hGr_path.2.1 hGr_path.1 h1
      obtain ⟨hv2, hne2⟩ := letter_mem_dropLast (hPmid_path i (kB i)).2.1
        (hPmid_path i (kB i)).1 h2
      rcases hPmid_C_only i (kB i) v hv2 (hG_inC i v (List.mem_reverse.mp hv1)) with hf | hl
      · exact hne1 (hf.trans j1.symm)
      · exact hne2 hl
    have d13 : Disjoint {v | v ∈ (arcG i).reverse.verts.dropLast}
        {v | v ∈ (arcW i).verts.dropLast} := Set.disjoint_left.mpr fun v h1 h2 =>
      Set.disjoint_left.mp (hGW i) (List.mem_reverse.mp ((List.dropLast_sublist _).subset h1))
        ((List.dropLast_sublist _).subset h2)
    have d23 : Disjoint {v | v ∈ (Pmid i (kB i)).verts.dropLast}
        {v | v ∈ (arcW i).verts.dropLast} := Set.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨hv1, hne1⟩ := letter_mem_dropLast (hPmid_path i (kB i)).2.1
        (hPmid_path i (kB i)).1 h1
      obtain ⟨hv2, _⟩ := letter_mem_dropLast hW_path.2.1 hW_path.1 h2
      rcases hPmid_C_only i (kB i) v hv1 (hW_inC i v hv2) with hf | hl
      · obtain ⟨q, _, hq1, hqv⟩ := (hW_v v).mp hv2
        obtain ⟨_, hq'⟩ := hpos v (hW_inC i v hv2) (kB i) hf
        have := hrot_inj i _ _ _ _ (hqv.trans hq'.symm)
        have := hXA_XB i; have := hXB_YA i; have := hYA_YB i; omega
      · exact hne1 hl
    have e01 : Disjoint {e | e ∈ (Pmid i (kA i)).edges} {e | e ∈ (arcG i).reverse.edges} :=
      hmid_arc_e i _ _ fun e he => hG_eC i e (List.mem_reverse.mp he)
    have e02 : Disjoint {e | e ∈ (Pmid i (kA i)).edges} {e | e ∈ (Pmid i (kB i)).edges} :=
      hedge_disj (hPmid_path i _) (hPmid_path i _) (hPmid_AB i)
    have e03 : Disjoint {e | e ∈ (Pmid i (kA i)).edges} {e | e ∈ (arcW i).edges} :=
      hmid_arc_e i _ _ (hW_eC i)
    have e12 : Disjoint {e | e ∈ (arcG i).reverse.edges} {e | e ∈ (Pmid i (kB i)).edges} :=
      (hmid_arc_e i _ _ fun e he => hG_eC i e (List.mem_reverse.mp he)).symm
    have e13 : Disjoint {e | e ∈ (arcG i).reverse.edges} {e | e ∈ (arcW i).edges} :=
      Set.disjoint_left.mpr fun e h1 h2 => Set.disjoint_left.mp (hedge_disj hG_path hW_path (hGW i))
        (List.mem_reverse.mp h1) h2
    have e23 : Disjoint {e | e ∈ (Pmid i (kB i)).edges} {e | e ∈ (arcW i).edges} :=
      hmid_arc_e i _ _ (hW_eC i)
    obtain ⟨hcyc, hv_iff, he_iff⟩ := gluePathsToCycle_isCycleIn (segs := segs i)
      (by simp [segs])
      (fun idx => by
        fin_cases idx
        · exact hPmid_path i _
        · exact hGr_path
        · exact hPmid_path i _
        · exact hW_path)
      (fun idx => by
        fin_cases idx
        · exact hPmid_len2 i _
        · show 2 ≤ (arcG i).reverse.verts.length
          simpa [Path.reverse] using hG_len
        · exact hPmid_len2 i _
        · exact hW_len)
      (fun idx => by
        fin_cases idx
        · exact j0
        · exact j1
        · exact j2
        · simpa [segs] using j3)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;>
          first
          | exact (hab rfl).elim
          | exact d01 | exact d02 | exact d03 | exact d12 | exact d13 | exact d23
          | exact d01.symm | exact d02.symm | exact d03.symm | exact d12.symm | exact d13.symm
          | exact d23.symm)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;>
          first
          | exact (hab rfl).elim
          | exact e01 | exact e02 | exact e03 | exact e12 | exact e13 | exact e23
          | exact e01.symm | exact e02.symm | exact e03.symm | exact e12.symm | exact e13.symm
          | exact e23.symm)
    refine ⟨hcyc, fun v => ?_, fun e => ?_⟩
    · rw [hv_iff]
      simp only [segs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Path.reverse, List.mem_reverse]
    · rw [he_iff]
      simp only [segs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Path.reverse, List.mem_reverse]
  -- Where the parts of a whole path lie.
  have hfull_sub' : ∀ (k : Fin (8 * n)) (v : ℕ), v ∈ (fullRail k).verts →
      v ∈ ((radX k).subpath 0 (bx k)).verts ∨ v ∈ (rc.emb.pushPath (railSub k)).verts ∨
        v ∈ ((radY k).subpath 0 (by_ k)).verts := by
    intro k v hv
    have h1 : ∀ P Q : Path, v ∈ (P.append Q).verts → v ∈ P.verts ∨ v ∈ Q.verts := fun P Q h => by
      simp only [Path.append, List.mem_append] at h
      exact h.elim Or.inl (fun h' => Or.inr ((List.tail_sublist _).subset h'))
    rcases h1 _ _ hv with h12 | h3
    · rcases h1 _ _ h12 with h1' | h2'
      · exact Or.inl h1'
      · exact Or.inr (Or.inl h2')
    · exact Or.inr (Or.inr (List.mem_reverse.mp h3))
  have hfull_C_iff : ∀ i k v, v ∈ (fullRail k).verts → v ∈ (C (ringAt i)).verts →
      v ∈ (radX k).verts ∨ v ∈ (radY k).verts := by
    intro i k v hv hC
    rcases hfull_sub' k v hv with h1 | h2 | h3
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (hbx k)) v).mp h1
      exact Or.inl (List.getElem_mem hqlt)
    · exfalso
      have hvIg := posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc
        ((rc.emb.pushPath_isPathIn (hrailSub_path k)).2.2.2.1 v h2)
      exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).1
        (Or.inl hvIg) (Or.inr hC)
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (hby k)) v).mp h3
      exact Or.inr (List.getElem_mem hqlt)
  have hCr_edges_Og : ∀ i e, e ∈ (C (ringAt i)).edges →
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
    intro i e he
    obtain ⟨_, _, _, _, _, hE_union, _, _, _⟩ :=
      T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have helt := ((hN.grounded (ringAt i)).1.2.2.2.2.2 ⟨k, hk⟩).1
    have hu : (C (ringAt i)).edges[k]'hk ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∪
        (T.outerSubgraph arcChoice rc.Γ_g).edges := by rw [hE_union]; exact helt
    refine hu.resolve_left fun heI => Set.disjoint_left.mp
      (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).2 ?_ (Or.inr (List.getElem_mem hk))
    left; rcases heI with ⟨idx, hd, hm⟩
    exact ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ hd), hm⟩
  have hG_miss : ∀ (i : Fin (3 * n + 3)) (t : Fin K),
      (t < idxX (kB i) ∨ idxY (kA i) < t) →
      Disjoint {v | v ∈ (arcG i).verts} {v | v ∈ (R_all t).verts} := by
    intro i t hrange
    rw [Set.disjoint_left]; intro v hv_arc hv_R
    obtain ⟨q, hq, hq1, hq2, hq_eq⟩ := ((hG_props i).2.2.2.2.1 v).mp hv_arc
    obtain ⟨q', hq'_lo, hq'_hi, _, hq'_eq⟩ :=
      (hcontact_iff i t v).mp ⟨hv_R, hG_inC i v hv_arc⟩
    have hqq' := hrot_inj i _ _ _ _ (hq_eq.trans hq'_eq.symm)
    rcases hrange with hlt | hgt
    · have := hhi_lt i t (idxX (kB i)) hlt; have := hqX_lo i (kB i); omega
    · have := hhi_lt i (idxY (kA i)) t hgt; have := hqY_hi i (kA i); omega
  have hW_miss : ∀ (i : Fin (3 * n + 3)) (t : Fin K),
      (idxX (kA i) < t ∧ t < idxY (kB i)) →
      Disjoint {v | v ∈ (arcW i).verts} {v | v ∈ (R_all t).verts} := by
    intro i t ⟨hlo_t, hhi_t⟩
    rw [Set.disjoint_left]; intro v hv_arc hv_R
    obtain ⟨q, _, hcase, hq_eq⟩ := ((hW_props i).2.2.2.2.1 v).mp hv_arc
    obtain ⟨q', hq'_lo, hq'_hi, _, hq'_eq⟩ :=
      (hcontact_iff i t v).mp ⟨hv_R, hW_inC i v hv_arc⟩
    have hqq' := hrot_inj i _ _ _ _ (hq_eq.trans hq'_eq.symm)
    have h1 := hhi_lt i (idxX (kA i)) t hlo_t; have := hqX_hi i (kA i)
    have h2 := hhi_lt i t (idxY (kB i)) hhi_t; have := hqY_lo i (kB i)
    rcases hcase with hge | hle <;> omega
  have hfull_miss_D : ∀ (i : Fin (3 * n + 3)) (k : Fin (8 * n)), (kA i).1 < k.1 →
      k.1 < (kB i).1 → Disjoint {v | v ∈ (fullRail k).verts} {v | v ∈ (D i).verts} := by
    intro i k hlo hhi; rw [Set.disjoint_left]; intro v hvf hvD
    have hk2 := k.2; have hB2 := (kB i).2
    rcases ((hD_props i).2.1 v).mp hvD with hm | ha | hm | ha
    · exact Set.disjoint_left.mp (hfull_disj k (kA i) (fun h => by
        have := congrArg Fin.val h; omega)) hvf (hPmid_sub_full i (kA i) v hm)
    · rcases hfull_C_iff i k v hvf (hG_inC i v ha) with hX | hY
      · exact Set.disjoint_left.mp (hG_miss i (idxX k) (Or.inl (Fin.mk_lt_mk.mpr hhi))) ha
          (hR_X k ▸ hX)
      · exact Set.disjoint_left.mp (hG_miss i (idxY k) (Or.inr (Fin.mk_lt_mk.mpr (by omega))))
          ha (hR_Y k ▸ hY)
    · exact Set.disjoint_left.mp (hfull_disj k (kB i) (fun h => by
        have := congrArg Fin.val h; omega)) hvf (hPmid_sub_full i (kB i) v hm)
    · rcases hfull_C_iff i k v hvf (hW_inC i v ha) with hX | hY
      · exact Set.disjoint_left.mp (hW_miss i (idxX k) ⟨Fin.mk_lt_mk.mpr hlo,
          Fin.mk_lt_mk.mpr (by omega)⟩) ha (hR_X k ▸ hX)
      · exact Set.disjoint_left.mp (hW_miss i (idxY k) ⟨Fin.mk_lt_mk.mpr (by omega),
          Fin.mk_lt_mk.mpr (by omega)⟩) ha (hR_Y k ▸ hY)
  have hD_closed : ∀ i v, v ∈ (D i).verts →
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i)))
        (C (ringAt i))).verts := by
    intro i v hv
    rcases ((hD_props i).2.1 v).mp hv with hm | ha | hm | ha
    · exact Or.inl (hPmid_I i _ v hm)
    · exact Or.inr (hG_inC i v ha)
    · exact Or.inl (hPmid_I i _ v hm)
    · exact Or.inr (hW_inC i v ha)
  have hD_out_r : ∀ i (r : Fin s), g.1 + 1 + i.1 < r.1 →
      Disjoint {v | v ∈ (D i).verts} {v | v ∈ (C r).verts} ∧
      ∀ v ∈ (D i).verts, v ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := by
    intro i r hr
    have hlt : ringAt i < r := Fin.mk_lt_mk.mpr hr
    have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hlt
    refine ⟨Set.disjoint_left.mpr fun v hvD hvC =>
      Set.disjoint_left.mp hpart.1 (hD_closed i v hvD) (Or.inr hvC), fun v hv => ?_⟩
    have hCr_in : ∀ w ∈ (C (ringAt i)).verts, w ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := by
      intro w hw
      have hΓn_cyc := T.fullTrace_isCycle hR (hN.grounded r) (hN.avoids_center r)
      have hV := (T.inner_outer_partition hR hCyl arcChoice hΓn_cyc (hN.separates r)).2.2.2.1
      have hltv : w < S.graph.n := (hN.grounded (ringAt i)).1.2.2.2.2.1 w hw
      have hu : w ∈ (T.innerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts ∪
          (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := hV.symm ▸ hltv
      exact hu.resolve_right fun hO => Set.disjoint_left.mp hpart.1 (Or.inr hw) (Or.inl hO)
    have hmono := hN.fullTrace_inner_mono arcChoice (le_of_lt hlt)
    rcases ((hD_props i).2.1 v).mp hv with hm | ha | hm | ha
    · exact hmono.1 (hPmid_I i _ v hm)
    · exact hCr_in v (hG_inC i v ha)
    · exact hmono.1 (hPmid_I i _ v hm)
    · exact hCr_in v (hW_inC i v ha)
  have hD_disj : ∀ i j : Fin (3 * n + 3), i ≠ j →
      Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts} := by
    have hpair : ∀ a b : Fin (3 * n + 3), a.1 < b.1 →
        Disjoint {v | v ∈ (D a).verts} {v | v ∈ (D b).verts} := fun a b hab => by
      have hb2 := b.2
      refine Set.disjoint_left.mpr fun v hva hvb => ?_
      rcases ((hD_props b).2.1 v).mp hvb with hm | ha | hm | ha
      · exact Set.disjoint_left.mp (hfull_miss_D a (kA b)
          (by dsimp only [kA, letterRailA]; omega)
          (by dsimp only [kA, kB, letterRailA, letterRailB]; omega))
          (hPmid_sub_full b _ v hm) hva
      · exact Set.disjoint_left.mp (hD_out_r a (ringAt b) (by dsimp only [ringAt]; omega)).1 hva
          (hG_inC b v ha)
      · exact Set.disjoint_left.mp (hfull_miss_D a (kB b)
          (by dsimp only [kA, kB, letterRailA, letterRailB]; omega)
          (by dsimp only [kB, letterRailB]; omega))
          (hPmid_sub_full b _ v hm) hva
      · exact Set.disjoint_left.mp (hD_out_r a (ringAt b) (by dsimp only [ringAt]; omega)).1 hva
          (hW_inC b v ha)
    intro i j hij
    rcases lt_or_gt_of_ne (fun h : i.1 = j.1 => hij (Fin.ext h)) with h | h
    · exact hpair i j h
    · exact (hpair j i h).symm
  have hgap_miss_full : ∀ (k : Fin (8 * n)) (R_g : Path) (fg : ℕ) (hfg : fg < R_g.verts.length)
      (hO : (R_g.subpath 0 fg).IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts
        (T.outerSubgraph arcChoice rc.Γ_g).edges)
      (hdX : Disjoint {v | v ∈ R_g.verts} {v | v ∈ (radX k).verts})
      (hdY : Disjoint {v | v ∈ R_g.verts} {v | v ∈ (radY k).verts}),
      Disjoint {v | v ∈ (fullRail k).verts} {v | v ∈ (R_g.subpath 0 fg).verts} := by
    intro k R_g fg hfg hO hdX hdY; rw [Set.disjoint_left]; intro v hvf hvG
    have hvRg : v ∈ R_g.verts := by
      obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg v).mp hvG
      exact List.getElem_mem hqlt
    rcases hfull_sub' k v hvf with h1 | h2 | h3
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (hbx k)) v).mp h1
      exact Set.disjoint_left.mp hdX hvRg (List.getElem_mem hqlt)
    · rcases pushRail_inter_outer_m T hR hCyl arcChoice hN rc (hrailSub_path k)
        (hrailSub_proper k) h2 (hO.2.2.2.1 v hvG) with h | h
      · exact Set.disjoint_left.mp hdX hvRg ((h.trans (hrailSub_first k)) ▸ List.getElem_mem _)
      · exact Set.disjoint_left.mp hdY hvRg ((h.trans (hrailSub_last k)) ▸ List.getElem_mem _)
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (hby k)) v).mp h3
      exact Set.disjoint_left.mp hdY hvRg (List.getElem_mem hqlt)
  have hgap1 : ∀ k (j : Fin g1),
      Disjoint {v | v ∈ (fullRail k).verts} {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts} :=
    fun k j => hgap_miss_full k (radG1 j) (fg1 j) (hfg1 j) (hG1_out j)
      (by
        have := hR_disj (idxG1 j) (idxX k) (by
          intro h; have hk2 := k.2; have := congrArg Fin.val h
          dsimp only [idxG1, idxX] at this; omega)
        rwa [hR_G1, hR_X] at this)
      (by
        have := hR_disj (idxG1 j) (idxY k) (by
          intro h; have hj2 := j.2; have := congrArg Fin.val h
          dsimp only [idxG1, idxY] at this; omega)
        rwa [hR_G1, hR_Y] at this)
  have hgap2 : ∀ k (j : Fin g2),
      Disjoint {v | v ∈ (fullRail k).verts} {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts} :=
    fun k j => hgap_miss_full k (radG2 j) (fg2 j) (hfg2 j) (hG2_out j)
      (by
        have := hR_disj (idxG2 j) (idxX k) (by
          intro h; have hk2 := k.2; have := congrArg Fin.val h
          dsimp only [idxG2, idxX] at this; omega)
        rwa [hR_G2, hR_X] at this)
      (by
        have := hR_disj (idxG2 j) (idxY k) (by
          intro h; have hk2 := k.2; have := congrArg Fin.val h
          dsimp only [idxG2, idxY] at this; omega)
        rwa [hR_G2, hR_Y] at this)
  -- The cut gap radial paths meet a level cycle exactly in their contact with its cycle.
  have hG1_V : ∀ i (j : Fin g1) v, (v ∈ ((radG1 j).subpath 0 (fg1 j)).verts ∧ v ∈ (D i).verts) ↔
      (v ∈ (radG1 j).verts ∧ v ∈ (C (ringAt i)).verts) := fun i j v => by
    constructor
    · rintro ⟨hvP, hvD⟩
      rcases ((hD_props i).2.1 v).mp hvD with hm | ha | hm | ha
      · exact (Set.disjoint_left.mp (hgap1 _ j) (hPmid_sub_full i _ v hm) hvP).elim
      · exact ((hG1_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hG_inC i v ha⟩
      · exact (Set.disjoint_left.mp (hgap1 _ j) (hPmid_sub_full i _ v hm) hvP).elim
      · exact ((hG1_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hW_inC i v ha⟩
    · intro hRC
      have hvP := ((hG1_rings j (ringAt i) (hring_gt i)).2 v).mpr hRC |>.1
      obtain ⟨q, hq_lo, hq_hi, hq_lt, hq_eq⟩ :=
        (hcontact_iff i (idxG1 j) v).mp ⟨by rw [hR_G1]; exact hRC.1, hRC.2⟩
      have hB2 := (kB i).2; have hj2 := j.2
      have h1 := hhi_lt i (idxX (kB i)) (idxG1 j) (Fin.mk_lt_mk.mpr (by omega))
      have h2 := hhi_lt i (idxG1 j) (idxY (kA i)) (Fin.mk_lt_mk.mpr (by omega))
      have := hqX_hi i (kB i); have := hqY_lo i (kA i)
      exact ⟨hvP, ((hD_props i).2.1 v).mpr (Or.inr (Or.inl (((hG_props i).2.2.2.2.1 v).mpr
        ⟨q, by rwa [List.length_rotate] at hq_lt, by omega, by omega, hq_eq⟩)))⟩
  have hG2_V : ∀ i (j : Fin g2) v, (v ∈ ((radG2 j).subpath 0 (fg2 j)).verts ∧ v ∈ (D i).verts) ↔
      (v ∈ (radG2 j).verts ∧ v ∈ (C (ringAt i)).verts) := fun i j v => by
    constructor
    · rintro ⟨hvP, hvD⟩
      rcases ((hD_props i).2.1 v).mp hvD with hm | ha | hm | ha
      · exact (Set.disjoint_left.mp (hgap2 _ j) (hPmid_sub_full i _ v hm) hvP).elim
      · exact ((hG2_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hG_inC i v ha⟩
      · exact (Set.disjoint_left.mp (hgap2 _ j) (hPmid_sub_full i _ v hm) hvP).elim
      · exact ((hG2_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hW_inC i v ha⟩
    · intro hRC
      have hvP := ((hG2_rings j (ringAt i) (hring_gt i)).2 v).mpr hRC |>.1
      obtain ⟨q, hq_lo, _, hq_lt, hq_eq⟩ :=
        (hcontact_iff i (idxG2 j) v).mp ⟨by rw [hR_G2]; exact hRC.1, hRC.2⟩
      have hB2 := (kB i).2
      have h1 := hhi_lt i (idxY (kB i)) (idxG2 j) (Fin.mk_lt_mk.mpr (by omega))
      have := hqY_hi i (kB i)
      exact ⟨hvP, ((hD_props i).2.1 v).mpr (Or.inr (Or.inr (Or.inr (((hW_props i).2.2.2.2.1 v).mpr
        ⟨q, by rwa [List.length_rotate] at hq_lt, Or.inl (by omega), hq_eq⟩))))⟩
  have hDe_or1 : ∀ i (j : Fin g1), ∀ e ∈ (D i).edges, e ∈ (Cori i).edges ∨
      ∀ q : Fin ((radG1 j).subpath 0 (fg1 j)).edges.length,
        ((radG1 j).subpath 0 (fg1 j)).edges[q] ≠ e := fun i j e heD => by
    have hmiss : ∀ k, Disjoint {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts}
        {v | v ∈ (Pmid i k).verts} := fun k => Set.disjoint_left.mpr fun v hvG hvM =>
      Set.disjoint_left.mp (hgap1 k j) (hPmid_sub_full i k v hvM) hvG
    rcases ((hD_props i).2.2 e).mp heD with hm | ha | hm | ha
    · exact Or.inr fun q heq =>
        disjoint_paths_no_shared_edge (hG1_out j) (hPmid_path i _) (hmiss _) hm q heq
    · exact Or.inl ((hG_props i).2.2.2.2.2 e ha)
    · exact Or.inr fun q heq =>
        disjoint_paths_no_shared_edge (hG1_out j) (hPmid_path i _) (hmiss _) hm q heq
    · exact Or.inl ((hW_props i).2.2.2.2.2 e ha)
  have hDe_or2 : ∀ i (j : Fin g2), ∀ e ∈ (D i).edges, e ∈ (Cori i).edges ∨
      ∀ q : Fin ((radG2 j).subpath 0 (fg2 j)).edges.length,
        ((radG2 j).subpath 0 (fg2 j)).edges[q] ≠ e := fun i j e heD => by
    have hmiss : ∀ k, Disjoint {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts}
        {v | v ∈ (Pmid i k).verts} := fun k => Set.disjoint_left.mpr fun v hvG hvM =>
      Set.disjoint_left.mp (hgap2 k j) (hPmid_sub_full i k v hvM) hvG
    rcases ((hD_props i).2.2 e).mp heD with hm | ha | hm | ha
    · exact Or.inr fun q heq =>
        disjoint_paths_no_shared_edge (hG2_out j) (hPmid_path i _) (hmiss _) hm q heq
    · exact Or.inl ((hG_props i).2.2.2.2.2 e ha)
    · exact Or.inr fun q heq =>
        disjoint_paths_no_shared_edge (hG2_out j) (hPmid_path i _) (hmiss _) hm q heq
    · exact Or.inl ((hW_props i).2.2.2.2.2 e ha)
  have hrange : ∀ i, 2 ≤ (kA i).1 ∧ (kA i).1 ≤ 8 * n - 3 ∧ 2 ≤ (kB i).1 ∧ (kB i).1 ≤ 8 * n - 3 :=
    fun i => by have := i.2; dsimp only [kA, kB, letterRailA, letterRailB]; omega
  have hmid_E : ∀ i k, 2 ≤ k.1 → k.1 ≤ 8 * n - 3 → ∀ e ∈ (Pmid i k).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect := by
    intro i k hk1 hk2 e he
    simp only [Pmid, letterMid, Path.append, Path.reverse, List.mem_append,
      List.mem_reverse] at he
    rcases he with (h1 | h2) | h3
    · obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff (le_of_lt (ha1_lt i k))
        (by have := (hRadX_orth k).1.1.2.2.1; have := hbx k; omega) e).mp h1
      exact hbx_E k hk1 hk2 _ ((Path.mem_subpath_edges_iff (Nat.zero_le _)
        (by have := (hRadX_orth k).1.1.2.2.1; have := hbx k; omega) _).mpr
        ⟨q, Nat.zero_le _, hq2, hqlt, rfl⟩)
    · exact Or.inr (hrailSub_Erect k hk1 hk2 e h2)
    · obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff (le_of_lt (hb1_lt i k))
        (by have := (hRadY_orth k).1.1.2.2.1; have := hby k; omega) e).mp h3
      exact hby_E k hk1 hk2 _ ((Path.mem_subpath_edges_iff (Nat.zero_le _)
        (by have := (hRadY_orth k).1.1.2.2.1; have := hby k; omega) _).mpr
        ⟨q, Nat.zero_le _, hq2, hqlt, rfl⟩)
  refine ⟨{
    ax := a1, ay := b1, hax := ha1_lt, hay := hb1_lt, hax_C := ha1_C, hay_C := hb1_C
    hmid := fun i k => ⟨hPmid_path i k, hPmid_len2 i k, hPmid_f i k, hPmid_l i k, hPmid_I i k,
      fun v hv => (hPmid_in i k v hv).1, fun e he => (hPmid_e i k e he).2.1⟩
    hmid_verts := hPmid_v
    arcG := arcG, arcW := arcW
    harcG := fun i => ⟨(hG_props i).1, (hG_props i).2.1,
      (hG_props i).2.2.1.trans (hqX_eq i (kB i)), (hG_props i).2.2.2.1.trans (hqY_eq i (kA i)),
      hG_inC i, hG_eC i⟩
    harcW := fun i => ⟨(hW_props i).1, (hW_props i).2.1,
      (hW_props i).2.2.1.trans (hqY_eq i (kB i)), (hW_props i).2.2.2.1.trans (hqX_eq i (kA i)),
      hW_inC i, hW_eC i⟩
    harc_disj := hGW
    harc_out := fun i => ⟨fun e he => hCr_edges_Og i e (hG_eC i e he),
      fun e he => hCr_edges_Og i e (hW_eC i e he)⟩
    D := D
    hD_eq := fun _ => rfl
    hD_cyc := fun i => (hD_props i).1
    hD_verts := fun i => (hD_props i).2.1
    hD_edges := fun i => (hD_props i).2.2
    hD_E := fun i e he => by
      rcases ((hD_props i).2.2 e).mp he with hm | ha | hm | ha
      · exact hmid_E i _ (hrange i).1 (hrange i).2.1 e hm
      · exact Or.inl (hCr_edges_Og i e (hG_eC i e ha))
      · exact hmid_E i _ (hrange i).2.2.1 (hrange i).2.2.2 e hm
      · exact Or.inl (hCr_edges_Og i e (hW_eC i e ha))
    hD_disj := hD_disj
    hD_out := hD_out_r
    hfull_miss := hfull_miss_D
    fg1 := fg1, fg2 := fg2, hfg1 := hfg1, hfg2 := hfg2
    hG1_trim := fun j => ⟨hfg1_Ω j, hfg1_Cg j, hfg1_pre j, hG1_out j, fun i => by
      have hL := (hCori_cyc i).1
      obtain ⟨hne_ar, hsteps_ar, hmod_ar⟩ :=
        rotArc_mod_fwd hL (rot i) (hXB_YA i) (hqY_ltL i (kA i))
      refine ⟨gapRadial_orth_to_arcCycle (hCori_cyc i) (hCori_edges_iff i) (hG1_out j)
        (hG1_rings j (ringAt i) (hring_gt i)).1
        (fun v => (hG1_V i j v).trans ((hG1_rings j (ringAt i) (hring_gt i)).2 v).symm)
        (hDe_or1 i j) (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hne_ar
        (fun e he => ((hD_props i).2.2 e).mpr (Or.inr (Or.inl he)))
        (fun v hvP hvC => ?_), hG1_V i j⟩
      have hvR := ((hG1_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hvC⟩ |>.1
      obtain ⟨qu, hqu_lo, hqu_hi, hqu_lt, hqu_eq⟩ :=
        (hcontact_iff i (idxG1 j) v).mp ⟨hR_G1 j ▸ hvR, hvC⟩
      have hB2 := (kB i).2; have hj2 := j.2
      have h1 := hhi_lt i (idxX (kB i)) (idxG1 j) (Fin.mk_lt_mk.mpr (by omega))
      have h2 := hhi_lt i (idxG1 j) (idxY (kA i)) (Fin.mk_lt_mk.mpr (by omega))
      have := hqX_hi i (kB i); have := hqY_lo i (kA i)
      refine ⟨qu - qX i (kB i), by rw [hsteps_ar]; omega, ?_⟩
      rw [← hqu_eq, List.getElem_rotate, Nat.add_comm qu (rot i)]
      congr 1
      rw [hmod_ar (qu - qX i (kB i)) (by omega), show qX i (kB i) + (qu - qX i (kB i)) = qu by
        omega]⟩
    hG2_trim := fun j => ⟨hfg2_Ω j, hfg2_Cg j, hfg2_pre j, hG2_out j, fun i => by
      have hL := (hCori_cyc i).1
      obtain ⟨hne_ar, hsteps_ar, hmod_ar⟩ :=
        rotArc_mod_wrap hL (rot i) (hXA_YB i) (hqY_ltL i (kB i))
      refine ⟨gapRadial_orth_to_arcCycle (hCori_cyc i) (hCori_edges_iff i) (hG2_out j)
        (hG2_rings j (ringAt i) (hring_gt i)).1
        (fun v => (hG2_V i j v).trans ((hG2_rings j (ringAt i) (hring_gt i)).2 v).symm)
        (hDe_or2 i j) (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hne_ar
        (fun e he => ((hD_props i).2.2 e).mpr (Or.inr (Or.inr (Or.inr he))))
        (fun v hvP hvC => ?_), hG2_V i j⟩
      have hvR := ((hG2_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hvC⟩ |>.1
      obtain ⟨qu, hqu_lo, _, hqu_lt, hqu_eq⟩ :=
        (hcontact_iff i (idxG2 j) v).mp ⟨hR_G2 j ▸ hvR, hvC⟩
      have hqu_ltL : qu < (Cori i).verts.length := by rwa [List.length_rotate] at hqu_lt
      have hB2 := (kB i).2
      have h1 := hhi_lt i (idxY (kB i)) (idxG2 j) (Fin.mk_lt_mk.mpr (by omega))
      have := hqY_hi i (kB i)
      refine ⟨qu - qY i (kB i), by rw [hsteps_ar]; omega, ?_⟩
      rw [← hqu_eq, List.getElem_rotate, Nat.add_comm qu (rot i)]
      congr 1
      rw [hmod_ar (qu - qY i (kB i)) (by omega), show qY i (kB i) + (qu - qY i (kB i)) = qu by
        omega, Nat.mod_eq_of_lt hqu_ltL]⟩
    hG1_order := fun i w hw => by
      have hB2 := (kB i).2
      exact gap_sublist_arcFwd_m (hCori_cyc i) (rot i) (hXB_YA i) (hqY_ltL i (kA i)) R_all (lo i)
        (hi i) (hhi_lt i) (hcontact_iff i) idxG1 (fun _ _ h => Fin.mk_lt_mk.mpr (by
          have := Fin.lt_def.mp h; omega))
        (fun j => lt_of_le_of_lt (hqX_hi i (kB i)) (hhi_lt i (idxX (kB i)) (idxG1 j)
          (Fin.mk_lt_mk.mpr (by omega))))
        (fun j => lt_of_lt_of_le (hhi_lt i (idxG1 j) (idxY (kA i)) (Fin.mk_lt_mk.mpr (by
          have := j.2; omega))) (hqY_lo i (kA i)))
        w (fun j => by rw [hR_G1]; exact (hG1_V i j (w j)).mp (hw j))
    hG2_order := fun i w hw => by
      have hB2 := (kB i).2
      exact gap_sublist_arcWrap_m (hCori_cyc i) (rot i) (hXA_YB i) (hqY_ltL i (kB i)) R_all
        (lo i) (hi i) (hhi_lt i) (hcontact_iff i) idxG2 (fun _ _ h => Fin.mk_lt_mk.mpr (by
          have := Fin.lt_def.mp h; omega))
        (fun j => lt_of_le_of_lt (hqY_hi i (kB i)) (hhi_lt i (idxY (kB i)) (idxG2 j)
          (Fin.mk_lt_mk.mpr (by omega))))
        w (fun j => by rw [hR_G2]; exact (hG2_V i j (w j)).mp (hw j))
    hgap_miss := fun k => ⟨hgap1 k, hgap2 k⟩ }⟩

end

end MinorDecomp
