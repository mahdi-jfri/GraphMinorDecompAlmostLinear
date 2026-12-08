module

public import MinorDecomp.Wall.CrosscapStrip
public import MinorDecomp.Wall.OrthView
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Orthogonal Crosscap Transactions and Mesh Extraction

This file develops the bundled structural data and `(w_sub × 2p)`-mesh extraction for an orthogonal
crosscap transaction `IsOrthogonalCrosscapTransaction`, delegating the shared radial decomposition,
cyclic ring-interval construction, and mesh validity proof to `MinorDecomp/Wall/OrthTrans.lean`.
-/

namespace MinorDecomp

namespace Wall

public section

/-- Bundled structural data for a nonempty orthogonal crosscap transaction `P`
(with `w = P.paths.length`) on a nest `C : Fin s → Cycle`: oriented paths `pO : Fin w → Path`,
truncated disjoint radial paths `truncX, truncY : Fin w → Path`, contact intervals on every path
and every cycle, and consistently oriented cycles `ringCyc r` where the `2 * w` radial paths
appear in cyclic order `X_0, …, X_{w-1}, Y_0, …, Y_{w-1}` (`Y`-side of path `i` at slot `w + i`). -/
structure CrosscapOrthTransData {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Transaction) (X Y : List ℕ) (w : ℕ) where
  hw : w = P.paths.length
  hw_pos : 0 < w
  xs : Fin w → ℕ
  ys : Fin w → ℕ
  pO : Fin w → Path
  hpO_eq : ∀ i : Fin w, pO i = P.paths[i.1]'(by omega) ∨ pO i = (P.paths[i.1]'(by omega)).reverse
  hpO_path : ∀ i : Fin w,
    (pO i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    ∀ v ∈ (pO i).inner, v ∉ S.sites
  hpO_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → Disjoint {v | v ∈ (pO i₁).verts} {v | v ∈ (pO i₂).verts}
  hpO_first : ∀ i : Fin w, (pO i).first = xs i
  hpO_last : ∀ i : Fin w, (pO i).last = ys i
  hxs_sub : (List.ofFn xs).Sublist X
  hys_sub : (List.ofFn ys).Sublist Y
  mid : Fin w → ℕ
  hmid_lt : ∀ i : Fin w, mid i < (pO i).verts.length
  hmid_notC0 : ∀ i : Fin w, (pO i).verts[mid i]'(hmid_lt i) ∉ (C ⟨0, hs⟩).verts
  hradX : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
    (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C
    (pathSlice (pO i) 0 (mid i) (Nat.zero_le _) (hmid_lt i))
  hradY : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
    (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C
    (pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse
  xLo : Fin w → Fin s → ℕ
  xHi : Fin w → Fin s → ℕ
  yLo : Fin w → Fin s → ℕ
  yHi : Fin w → Fin s → ℕ
  hxy_ord : ∀ (i : Fin w) (r : Fin s),
    xLo i r ≤ xHi i r ∧ xHi i r < mid i ∧ mid i < yLo i r ∧ yLo i r ≤ yHi i r ∧
    yHi i r < (pO i).verts.length
  hxy_ring_ord : ∀ (i : Fin w) {r₁ r₂ : Fin s}, r₁ < r₂ →
    xHi i r₂ < xLo i r₁ ∧ yHi i r₁ < yLo i r₂
  hxy_mem_C : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (pO i).verts[k]'hk ∈ (C r).verts ↔
      (xLo i r ≤ k ∧ k ≤ xHi i r) ∨ (yLo i r ≤ k ∧ k ≤ yHi i r)
  hxy_outer : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (k ≤ xLo i r ∨ yHi i r ≤ k) →
      (pO i).verts[k]'hk ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts
  hxy_not_inner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (k < xLo i r ∨ yHi i r < k) →
      (pO i).verts[k]'hk ∉ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts
  hxy_inner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (xHi i r ≤ k ∧ k ≤ yLo i r) →
      (pO i).verts[k]'hk ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts
  hxy_closedInner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (xLo i r ≤ k ∧ k ≤ yHi i r) →
      (pO i).verts[k]'hk ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts
  hxy_not_outer : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (xHi i r < k ∧ k < yLo i r) →
      (pO i).verts[k]'hk ∉ ((T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).union (C r).toSubgraph).verts
  truncX : Fin w → Path
  truncY : Fin w → Path
  htruncX_eq : ∀ i : Fin w,
    truncX i = pathSlice (pO i) 0 (xHi i ⟨0, hs⟩) (Nat.zero_le _) (by have := hxy_ord i ⟨0, hs⟩; omega)
  htruncY_eq : ∀ i : Fin w,
    truncY i = (pathSlice (pO i) (yLo i ⟨0, hs⟩) ((pO i).verts.length - 1)
      (by have := hxy_ord i ⟨0, hs⟩; omega) (by have := hxy_ord i ⟨0, hs⟩; omega)).reverse
  htruncX_orth : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
    (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (truncX i)
  htruncY_orth : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
    (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (truncY i)
  htrunc_disj_XY : ∀ i j : Fin w, Disjoint {v | v ∈ (truncX i).verts} {v | v ∈ (truncY j).verts}
  ringCyc : Fin s → Cycle
  hringCyc_isCycle : ∀ r : Fin s, (ringCyc r).IsCycleIn S.graph
  hringCyc_verts : ∀ (r : Fin s) (v : ℕ), v ∈ (ringCyc r).verts ↔ v ∈ (C r).verts
  hringCyc_edges : ∀ (r : Fin s) (e : ℕ), e ∈ (ringCyc r).edges ↔ e ∈ (C r).edges
  rot : Fin s → ℕ
  cLo : Fin s → Fin (2 * w) → ℕ
  cHi : Fin s → Fin (2 * w) → ℕ
  hcLo_zero : ∀ r : Fin s, cLo r ⟨0, by omega⟩ = 0
  hc_bounds : ∀ (r : Fin s) (q : Fin (2 * w)), cLo r q ≤ cHi r q ∧ cHi r q < (ringCyc r).verts.length
  hc_strict : ∀ (r : Fin s) {q₁ q₂ : Fin (2 * w)}, q₁ < q₂ → cHi r q₁ < cLo r q₂
  hc_mem_X : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
    (∃ k, xLo i r ≤ k ∧ k ≤ xHi i r ∧ ∃ hk : k < (pO i).verts.length, (pO i).verts[k]'hk = v) ↔
      ∃ t, cLo r ⟨i.1, by omega⟩ ≤ t ∧ t ≤ cHi r ⟨i.1, by omega⟩ ∧
        ∃ ht : t < ((ringCyc r).verts.rotate (rot r)).length, ((ringCyc r).verts.rotate (rot r))[t]'ht = v
  hc_mem_Y : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
    (∃ k, yLo i r ≤ k ∧ k ≤ yHi i r ∧ ∃ hk : k < (pO i).verts.length, (pO i).verts[k]'hk = v) ↔
      ∃ t, cLo r ⟨w + i.1, by omega⟩ ≤ t ∧ t ≤ cHi r ⟨w + i.1, by omega⟩ ∧
        ∃ ht : t < ((ringCyc r).verts.rotate (rot r)).length, ((ringCyc r).verts.rotate (rot r))[t]'ht = v

/-! ## Building `CrosscapOrthTransData` from `IsOrthogonalCrosscapTransaction` -/

private theorem CrosscapOrthTransData.exists_build {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : IsOrthogonalCrosscapTransaction T hR arcChoice hs hN P X Y) :
    Nonempty (CrosscapOrthTransData T hR arcChoice hs hN P X Y P.paths.length) := by
  classical
  let w := P.paths.length
  have hw_pos : 0 < w := hOT.1.2.1
  obtain ⟨xsL, ysL, hxs_len, hys_len, hends, hxs_sub, hys_sub⟩ := hOT.1.2.2.2.2.2.2
  let xs : Fin w → ℕ := fun i => xsL[i.1]'(hxs_len.symm ▸ i.2)
  let ys : Fin w → ℕ := fun i => ysL[i.1]'(hys_len.symm ▸ i.2)
  have hofFn_xs : List.ofFn xs = xsL := List.ext_getElem (by simp [hxs_len, w]) fun _ _ _ => by simp [xs]
  have hofFn_ys : List.ofFn ys = ysL := List.ext_getElem (by simp [hys_len, w]) fun _ _ _ => by simp [ys]
  have hxs_sub' : (List.ofFn xs).Sublist X := hofFn_xs.symm ▸ hxs_sub
  have hys_sub' : (List.ofFn ys).Sublist Y := hofFn_ys.symm ▸ hys_sub
  let O := OrthOrientedCore.build T hR arcChoice hs hN rfl xs ys
    (fun i => hxs_sub.subset (List.getElem_mem _))
    (fun i => hys_sub.subset (List.getElem_mem _))
    hOT.1.2.2.2.2.1 hOT.1.1.1 hOT.1.1.2.1 hends hOT.2
  obtain ⟨Q⟩ := OrthRayCore.exists_build hCyl O
  let Tr := OrthTruncCore.build Q
    (fun i => isSegmentList_subset hOT.1.2.2.1 _ (hxs_sub.subset (List.getElem_mem _)))
    (fun i => isSegmentList_subset hOT.1.2.2.2.1 _ (hys_sub.subset (List.getElem_mem _)))
  obtain ⟨Rg⟩ := OrthRingCore.exists_build hS hCyl Tr hw_pos false hxs_sub' hys_sub' hOT.1.2.2.2.2.2.1
  exact ⟨{
    hw := rfl, hw_pos, xs, ys,
    pO := O.pO, hpO_eq := O.hpO_eq, hpO_path := O.hpO_path, hpO_disj := O.hpO_disj,
    hpO_first := O.hpO_first, hpO_last := O.hpO_last,
    hxs_sub := hxs_sub', hys_sub := hys_sub',
    mid := Q.mid, hmid_lt := Q.hmid_lt, hmid_notC0 := Q.hmid_notC0, hradX := Q.hradX, hradY := Q.hradY,
    xLo := Q.xLo, xHi := Q.xHi, yLo := Q.yLo, yHi := Q.yHi,
    hxy_ord := Q.hxy_ord, hxy_ring_ord := Q.hxy_ring_ord, hxy_mem_C := Q.hxy_mem_C,
    hxy_outer := Q.hxy_outer, hxy_not_inner := Q.hxy_not_inner, hxy_inner := Q.hxy_inner,
    hxy_closedInner := Q.hxy_closedInner, hxy_not_outer := Q.hxy_not_outer,
    truncX := Tr.truncX, truncY := Tr.truncY,
    htruncX_eq := Tr.htruncX_eq, htruncY_eq := Tr.htruncY_eq,
    htruncX_orth := Tr.htruncX_orth, htruncY_orth := Tr.htruncY_orth, htrunc_disj_XY := Tr.htrunc_disj_XY,
    ringCyc := Rg.ringCyc, hringCyc_isCycle := Rg.hringCyc_isCycle,
    hringCyc_verts := Rg.hringCyc_verts, hringCyc_edges := Rg.hringCyc_edges,
    rot := Rg.rot, cLo := Rg.cLo, cHi := Rg.cHi,
    hcLo_zero := Rg.hcLo_zero, hc_bounds := Rg.hc_bounds, hc_strict := Rg.hc_strict,
    hc_mem_X := Rg.hc_mem_X, hc_mem_Y := Rg.hc_mem_Y }⟩

noncomputable def CrosscapOrthTransData.build {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : IsOrthogonalCrosscapTransaction T hR arcChoice hs hN P X Y) :
    CrosscapOrthTransData T hR arcChoice hs hN P X Y P.paths.length :=
  Classical.choice (CrosscapOrthTransData.exists_build T hS hR hCyl arcChoice hs hN hOT)

/-! ## Extracting a `(w_sub × 2p)`-mesh from `CrosscapOrthTransData` -/

/-- Build a `(w_sub × 2p)`-mesh `M` in `S.graph` from any strictly monotone subsequence
`f : Fin w_sub → Fin w` (`0 < w_sub`) and `p` outer cycles `C (r₀ + 1), …, C (r₀ + p)` (`1 ≤ p`,
`r₀ + p < s`). Both top (`X`-side) and bottom (`Y`-side) horizontal paths walk forward along
`ringCyc r`, matching `w + (f k).1` in increasing column order. -/
@[expose] def CrosscapOrthTransData.toMesh {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p w_sub : ℕ} (_hp : 1 ≤ p) (hrp : r₀ + p < s) (hw_sub : 0 < w_sub)
    (f : Fin w_sub → Fin w) (hf : StrictMono f) : Mesh w_sub (2 * p) where
  vert := fun k =>
    let rTop : Fin s := ⟨r₀ + p, hrp⟩
    (pathSlice (D.pO (f k)) (D.xLo (f k) rTop) (D.yHi (f k) rTop)
      (by have := D.hxy_ord (f k) rTop; omega)
      (D.hxy_ord (f k) rTop).2.2.2.2).verts
  horiz := fun j =>
    if hj : j.1 < p then
      let r : Fin s := ⟨r₀ + p - j.1, by omega⟩
      let lo := D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩
      let hi := D.cHi r ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩
      let ov := (D.ringCyc r).verts.rotate (D.rot r)
      List.ofFn fun d : Fin (hi - lo + 1) =>
        ov[lo + d.1]'(by
          dsimp only [ov]; rw [List.length_rotate]
          have h1 := (D.hc_bounds r ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩).2
          have h2 : lo ≤ hi := by
            by_cases hw1 : w_sub = 1
            · have hfeq : (⟨(f ⟨0, hw_sub⟩).1, by omega⟩ : Fin (2 * w)) = ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ :=
                Fin.ext (congrArg (fun z => (f z).1) (Fin.ext (by omega)))
              dsimp only [lo, hi]; rw [hfeq]; exact (D.hc_bounds r _).1
            · have hlt : (⟨(f ⟨0, hw_sub⟩).1, by omega⟩ : Fin (2 * w)) < ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ :=
                Fin.mk_lt_mk.mpr (hf (Fin.mk_lt_mk.mpr (by omega)))
              have := D.hc_strict r hlt
              have := (D.hc_bounds r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩).1
              have := (D.hc_bounds r ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩).1
              dsimp only [lo, hi]; omega
          omega)
    else
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      let lo := D.cLo r ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩
      let hi := D.cHi r ⟨w + (f ⟨w_sub - 1, by omega⟩).1, by omega⟩
      let ov := (D.ringCyc r).verts.rotate (D.rot r)
      List.ofFn fun d : Fin (hi - lo + 1) =>
        ov[lo + d.1]'(by
          dsimp only [ov]; rw [List.length_rotate]
          have h1 := (D.hc_bounds r ⟨w + (f ⟨w_sub - 1, by omega⟩).1, by omega⟩).2
          have h2 : lo ≤ hi := by
            by_cases hw1 : w_sub = 1
            · have hfeq : (⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩ : Fin (2 * w)) =
                  ⟨w + (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ :=
                Fin.ext (congrArg (fun z => w + (f z).1) (Fin.ext (by omega)))
              dsimp only [lo, hi]; rw [hfeq]; exact (D.hc_bounds r _).1
            · have hlt : (⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩ : Fin (2 * w)) <
                  ⟨w + (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ :=
                Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf (Fin.mk_lt_mk.mpr (by omega))) w)
              have := D.hc_strict r hlt
              have := (D.hc_bounds r ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩).1
              have := (D.hc_bounds r ⟨w + (f ⟨w_sub - 1, by omega⟩).1, by omega⟩).1
              dsimp only [lo, hi]; omega
          omega)
  pLo := fun k j =>
    let rTop : Fin s := ⟨r₀ + p, hrp⟩
    if hj : j.1 < p then D.xLo (f k) ⟨r₀ + p - j.1, by omega⟩ - D.xLo (f k) rTop
    else D.yLo (f k) ⟨r₀ + 1 + (j.1 - p), by omega⟩ - D.xLo (f k) rTop
  pHi := fun k j =>
    let rTop : Fin s := ⟨r₀ + p, hrp⟩
    if hj : j.1 < p then D.xHi (f k) ⟨r₀ + p - j.1, by omega⟩ - D.xLo (f k) rTop
    else D.yHi (f k) ⟨r₀ + 1 + (j.1 - p), by omega⟩ - D.xLo (f k) rTop
  qLo := fun k j =>
    if hj : j.1 < p then
      let r : Fin s := ⟨r₀ + p - j.1, by omega⟩
      D.cLo r ⟨(f k).1, by omega⟩ - D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩
    else
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      D.cLo r ⟨w + (f k).1, by omega⟩ - D.cLo r ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩
  qHi := fun k j =>
    if hj : j.1 < p then
      let r : Fin s := ⟨r₀ + p - j.1, by omega⟩
      D.cHi r ⟨(f k).1, by omega⟩ - D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩
    else
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      D.cHi r ⟨w + (f k).1, by omega⟩ - D.cLo r ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩

theorem CrosscapOrthTransData.toMesh_isMesh {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p w_sub : ℕ} (hp : 1 ≤ p) (hrp : r₀ + p < s) (hw_sub : 0 < w_sub)
    (f : Fin w_sub → Fin w) (hf : StrictMono f) :
    let M := D.toMesh hp hrp hw_sub f hf
    M.IsMesh S.graph ∧
    (∀ (k : Fin w_sub) (t : ℕ) (ht : t < (D.pO (f k)).verts.length),
      D.xLo (f k) ⟨r₀, by omega⟩ ≤ t → t ≤ D.yHi (f k) ⟨r₀, by omega⟩ →
      M.IsMiddleVertexOn hp k ((D.pO (f k)).verts[t]'ht)) ∧
    (∀ (j : Fin (2 * p)) (v : ℕ), v ∈ M.horiz j →
      v ∉ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts) :=
  let V : OrthMeshView T hR arcChoice hs hN w false :=
    { hw_pos := D.hw_pos, pO := D.pO, hpO_path := D.hpO_path, hpO_disj := D.hpO_disj,
      mid := D.mid, xLo := D.xLo, xHi := D.xHi, yLo := D.yLo, yHi := D.yHi,
      hxy_ord := D.hxy_ord,
      hxy_ring_ord := D.hxy_ring_ord, hxy_mem_C := D.hxy_mem_C,
      ringCyc := D.ringCyc, hringCyc_isCycle := D.hringCyc_isCycle,
      hringCyc_verts := D.hringCyc_verts, rot := D.rot, cLo := D.cLo, cHi := D.cHi,
      hc_bounds := D.hc_bounds, hc_strict := D.hc_strict,
      hc_mem_X := D.hc_mem_X, hc_mem_Y := D.hc_mem_Y }
  V.toMesh_isMesh hCyl hp hrp hw_sub f hf

/-- Embed `CrosscapOrthTransData` into `OrthFullView ... false`. -/
@[expose] def CrosscapOrthTransData.toFullView {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) :
    OrthFullView T hR arcChoice hs hN w false where
  hw_pos := D.hw_pos
  pO := D.pO
  hpO_path := D.hpO_path
  hpO_disj := D.hpO_disj
  mid := D.mid
  xLo := D.xLo
  xHi := D.xHi
  yLo := D.yLo
  yHi := D.yHi
  hxy_ord := D.hxy_ord
  hxy_ring_ord := D.hxy_ring_ord
  hxy_mem_C := D.hxy_mem_C
  ringCyc := D.ringCyc
  hringCyc_isCycle := D.hringCyc_isCycle
  hringCyc_verts := D.hringCyc_verts
  rot := D.rot
  cLo := D.cLo
  cHi := D.cHi
  hc_bounds := D.hc_bounds
  hc_strict := D.hc_strict
  hc_mem_X := D.hc_mem_X
  hc_mem_Y := D.hc_mem_Y
  hxy_outer := D.hxy_outer
  hxy_not_inner := D.hxy_not_inner
  hxy_inner := D.hxy_inner
  hxy_closedInner := D.hxy_closedInner
  hxy_not_outer := D.hxy_not_outer
  hcLo_zero := D.hcLo_zero

end

end Wall

end MinorDecomp
