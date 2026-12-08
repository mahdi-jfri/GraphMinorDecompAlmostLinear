module

public import MinorDecomp.Nest.Lemma107LetterLayers
import MinorDecomp.Wram.FastArithHook

/-!
# The level cycles of a handle (`ABA^RB^R`, Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws the face cycles `D_1, …,
D_{3n+2}`. At level `i` it selects rails `2 + i` and `8n - 3 - i` of each family (0-indexed),
keeps their middles inside the cycle `C (g + 1 + i)`, and joins them by four arcs of that cycle. For
a handle "following sides and gaps … uses all four [paths]". Around `Ω_g` the boundaries read `XA`,
`XB`, `YA`, `YB` with a gap after each, so the cycle reads:

* path `a = 2 + i` of `A`, from `XA` to `YA`;
* the arc through the third gap, to path `b = 8n - 3 - i` of `B` on `YB`;
* path `b` of `B` backwards, to `XB`;
* the arc through the second gap, to path `b` of `A` on `YA`;
* path `b` of `A` backwards, to `XA`;
* the arc through the first gap, to path `a` of `B` on `XB`;
* path `a` of `B`, to `YB`;
* the arc through the fourth gap, back to the start.

Each arc runs forward along `Ω_g`. The gap radial paths meet the fourth arc. Here we state what this
step gives (`LetterHandleCycles`), in the form of the crosscap's `LetterCrossCycles`. The families
are indexed by `φ : Fin 2`, with `A = 0` and `B = 1`.
-/

namespace MinorDecomp

@[expose] public section

/-- The part of path `k` of family `φ` between its contacts with a cycle, at the indices `ax φ k`
and `ay φ k` of its two radial paths (`letterMid`). -/
abbrev letterHMid {n : ℕ} (radX radY rail : Fin 2 → Fin (8 * n) → Path)
    (bx by_ ax ay : Fin 2 → Fin (8 * n) → ℕ) (φ : Fin 2) (k : Fin (8 * n)) : Path :=
  letterMid (radX φ k) (ax φ k) (bx φ k) (rail φ k) (radY φ k) (ay φ k) (by_ φ k)

/-- **The level cycles of a handle** (`ABA^RB^R`, Lemma 10.7). For each level
`i < 3n + 3`, the cycle `D i` on the cycle `C (g + 1 + i)`, with its four path middles and its four
arcs, and the gap radial paths cut at their first opening node.

The input: the radial paths `radX φ k`, `radY φ k` of path `k` of family `φ`, their restriction
indices `bx φ k`, `by_ φ k`, the paths `rail φ k` inside `C_g` (paths of `S`), and the edges
`E_rect φ` of the two rectangles. -/
structure LetterHandleCycles {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX radY : Fin 2 → Fin (8 * n) → Path) (bx by_ : Fin 2 → Fin (8 * n) → ℕ)
    (hbx : ∀ φ k, bx φ k + 1 < (radX φ k).verts.length)
    (hby : ∀ φ k, by_ φ k + 1 < (radY φ k).verts.length)
    (rail : Fin 2 → Fin (8 * n) → Path) (E_rect : Fin 2 → Set ℕ)
    {gG : ℕ} (radG : Fin gG → Path) where
  /-- The index on `radX φ k` of its contact with the cycle of level `i`. -/
  ax : Fin (3 * n + 3) → Fin 2 → Fin (8 * n) → ℕ
  /-- The index on `radY φ k` of its contact with the cycle of level `i`. -/
  ay : Fin (3 * n + 3) → Fin 2 → Fin (8 * n) → ℕ
  hax : ∀ i φ k, ax i φ k < bx φ k
  hay : ∀ i φ k, ay i φ k < by_ φ k
  hax_C : ∀ i φ k, (radX φ k).verts[ax i φ k]'(by have := hax i φ k; have := hbx φ k; omega) ∈
    (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts
  hay_C : ∀ i φ k, (radY φ k).verts[ay i φ k]'(by have := hay i φ k; have := hby φ k; omega) ∈
    (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts
  hmid : ∀ i φ k,
    let P := letterHMid radX radY rail bx by_ (ax i) (ay i) φ k
    let r : Fin s := ⟨g.1 + 1 + i.1, by have := i.2; omega⟩
    P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ 2 ≤ P.verts.length ∧
    P.first = (radX φ k).verts[ax i φ k]'(by have := hax i φ k; have := hbx φ k; omega) ∧
    P.last = (radY φ k).verts[ay i φ k]'(by have := hay i φ k; have := hby φ k; omega) ∧
    (∀ v ∈ P.verts,
      v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
    (∀ v ∈ P.inner, v ∉ (C r).verts) ∧
    (∀ e ∈ P.edges, e ∉ (C r).edges)
  /-- The vertices of a middle: the end of `radX φ k`, the path, and the end of `radY φ k`. -/
  hmid_verts : ∀ i φ k v,
    v ∈ (letterHMid radX radY rail bx by_ (ax i) (ay i) φ k).verts ↔
    v ∈ ((radX φ k).subpath (ax i φ k) (bx φ k)).verts ∨ v ∈ (rail φ k).verts ∨
      v ∈ ((radY φ k).subpath (ay i φ k) (by_ φ k)).verts
  /-- The arc through the first gap: from the `X` contact of path `b` of `A` to the `X` contact
  of path `a` of `B`. -/
  arc1 : Fin (3 * n + 3) → Path
  /-- The arc through the second gap: from the `X` contact of path `b` of `B` to the `Y` contact
  of path `b` of `A`. -/
  arc2 : Fin (3 * n + 3) → Path
  /-- The arc through the third gap: from the `Y` contact of path `a` of `A` to the `Y` contact
  of path `b` of `B`. -/
  arc3 : Fin (3 * n + 3) → Path
  /-- The arc through the fourth gap: from the `Y` contact of path `a` of `B` to the `X` contact
  of path `a` of `A`. -/
  arc4 : Fin (3 * n + 3) → Path
  harc : ∀ i, ∀ P ∈ [arc1 i, arc2 i, arc3 i, arc4 i],
    P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ 2 ≤ P.verts.length ∧
    (∀ v ∈ P.verts, v ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts) ∧
    (∀ e ∈ P.edges, e ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).edges) ∧
    ∀ e ∈ P.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges
  harc1 : ∀ i,
    (arc1 i).first = (radX 0 (letterRailB hn i)).verts[ax i 0 (letterRailB hn i)]'(by
      have := hax i 0 (letterRailB hn i); have := hbx 0 (letterRailB hn i); omega) ∧
    (arc1 i).last = (radX 1 (letterRailA hn i)).verts[ax i 1 (letterRailA hn i)]'(by
      have := hax i 1 (letterRailA hn i); have := hbx 1 (letterRailA hn i); omega)
  harc2 : ∀ i,
    (arc2 i).first = (radX 1 (letterRailB hn i)).verts[ax i 1 (letterRailB hn i)]'(by
      have := hax i 1 (letterRailB hn i); have := hbx 1 (letterRailB hn i); omega) ∧
    (arc2 i).last = (radY 0 (letterRailB hn i)).verts[ay i 0 (letterRailB hn i)]'(by
      have := hay i 0 (letterRailB hn i); have := hby 0 (letterRailB hn i); omega)
  harc3 : ∀ i,
    (arc3 i).first = (radY 0 (letterRailA hn i)).verts[ay i 0 (letterRailA hn i)]'(by
      have := hay i 0 (letterRailA hn i); have := hby 0 (letterRailA hn i); omega) ∧
    (arc3 i).last = (radY 1 (letterRailB hn i)).verts[ay i 1 (letterRailB hn i)]'(by
      have := hay i 1 (letterRailB hn i); have := hby 1 (letterRailB hn i); omega)
  harc4 : ∀ i,
    (arc4 i).first = (radY 1 (letterRailA hn i)).verts[ay i 1 (letterRailA hn i)]'(by
      have := hay i 1 (letterRailA hn i); have := hby 1 (letterRailA hn i); omega) ∧
    (arc4 i).last = (radX 0 (letterRailA hn i)).verts[ax i 0 (letterRailA hn i)]'(by
      have := hax i 0 (letterRailA hn i); have := hbx 0 (letterRailA hn i); omega)
  /-- The four arcs of a level are disjoint. -/
  harc_disj : ∀ i, [arc1 i, arc2 i, arc3 i, arc4 i].Pairwise fun P Q =>
    Disjoint {v | v ∈ P.verts} {v | v ∈ Q.verts}
  /-- The level cycle. -/
  D : Fin (3 * n + 3) → Cycle
  /-- The level cycle is glued from its eight parts. -/
  hD_eq : ∀ i, D i = gluePathsToCycle
    [letterHMid radX radY rail bx by_ (ax i) (ay i) 0 (letterRailA hn i),
     arc3 i,
     (letterHMid radX radY rail bx by_ (ax i) (ay i) 1 (letterRailB hn i)).reverse,
     arc2 i,
     (letterHMid radX radY rail bx by_ (ax i) (ay i) 0 (letterRailB hn i)).reverse,
     arc1 i,
     letterHMid radX radY rail bx by_ (ax i) (ay i) 1 (letterRailA hn i),
     arc4 i]
  hD_cyc : ∀ i, (D i).IsCycleIn S.graph
  hD_verts : ∀ i v, v ∈ (D i).verts ↔
    (∃ φ, ∃ k ∈ [letterRailA hn i, letterRailB hn i],
      v ∈ (letterHMid radX radY rail bx by_ (ax i) (ay i) φ k).verts) ∨
    ∃ P ∈ [arc1 i, arc2 i, arc3 i, arc4 i], v ∈ P.verts
  hD_edges : ∀ i e, e ∈ (D i).edges ↔
    (∃ φ, ∃ k ∈ [letterRailA hn i, letterRailB hn i],
      e ∈ (letterHMid radX radY rail bx by_ (ax i) (ay i) φ k).edges) ∨
    ∃ P ∈ [arc1 i, arc2 i, arc3 i, arc4 i], e ∈ P.edges
  hD_E : ∀ i, ∀ e ∈ (D i).edges,
    e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ ∃ φ, e ∈ E_rect φ
  hD_disj : ∀ i j, i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts}
  /-- A level cycle lies inside every later cycle and misses it. -/
  hD_out : ∀ i (r : Fin s), g.1 + 1 + i.1 < r.1 →
    Disjoint {v | v ∈ (D i).verts} {v | v ∈ (C r).verts} ∧
    ∀ v ∈ (D i).verts,
      v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts
  /-- The paths of either family strictly between the two paths of a level miss its cycle. -/
  hfull_miss : ∀ i φ (k : Fin (8 * n)), (letterRailA hn i).1 < k.1 →
    k.1 < (letterRailB hn i).1 →
    Disjoint {v | v ∈ (letterMid (radX φ k) 0 (bx φ k) (rail φ k) (radY φ k) 0 (by_ φ k)).verts}
      {v | v ∈ (D i).verts}
  fg : Fin gG → ℕ
  hfg : ∀ j, fg j < (radG j).verts.length
  hG_trim : ∀ j : Fin gG,
    let Pout := (radG j).subpath 0 (fg j)
    (radG j).verts[fg j]'(hfg j) ∈ rc.Ω_g ∧
    (radG j).verts[fg j]'(hfg j) ∈ (C g).verts ∧
    (∀ t (ht : t < fg j), (radG j).verts[t]'(Nat.lt_trans ht (hfg j)) ∉ rc.Ω_g) ∧
    Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts
      (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
    ∀ i : Fin (3 * n + 3),
      IsOrthogonalToCycle Pout (D i) ∧
      ∀ v, (v ∈ Pout.verts ∧ v ∈ (D i).verts) ↔
        (v ∈ (radG j).verts ∧ v ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts)
  /-- The contacts of the gap radial paths lie on `arc4 i` in gap order. -/
  hG_order : ∀ i (w : Fin gG → ℕ),
    (∀ j, w j ∈ ((radG j).subpath 0 (fg j)).verts ∧ w j ∈ (D i).verts) →
    (List.ofFn w).Sublist (arc4 i).verts
  /-- The cut gap radial paths miss every path. -/
  hgap_miss : ∀ φ (k : Fin (8 * n)) (j : Fin gG),
    Disjoint {v | v ∈ (letterMid (radX φ k) 0 (bx φ k) (rail φ k) (radY φ k) 0 (by_ φ k)).verts}
      {v | v ∈ ((radG j).subpath 0 (fg j)).verts}

end

end MinorDecomp
