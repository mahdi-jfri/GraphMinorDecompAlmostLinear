module

public import MinorDecomp.Wall.OrthTrans
import MinorDecomp.Wall.CrossesClique
import MinorDecomp.Planar.Statement
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range

/-!
# Branch-set construction for crossed-grid minors (`CrossedBlocksBase`)

Defines the branch sets `cbM0` of `crossedGrid c (2 * p)` inside `OrthTransData` and proves
their basic properties: vertex bounds, connectivity, and pairwise disjointness.
Used by `CrossedBlocks.lean` to complete `OrthTransData.crossedGrid_minor`.
-/

namespace MinorDecomp

namespace Wall

public section

/-! ## Helpers for connected sets and path/cycle slices -/

theorem isConnectedSet_of_chain' {G : Graph} {L : List ℕ}
    (hne : L ≠ []) (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.adj.Adj (L[i]'(by omega)) (L[i + 1]'hi)) :
    G.IsConnectedSet {v | v ∈ L} := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  refine { preconnected := ?_, nonempty := ⟨⟨L[0]'hpos, List.getElem_mem hpos⟩⟩ }
  have hreach0 : ∀ (k : ℕ) (hk : k < L.length),
      (G.adj.induce {v | v ∈ L}).Reachable ⟨L[0]'hpos, List.getElem_mem hpos⟩ ⟨L[k]'hk, List.getElem_mem hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hadj k hk))
  intro ⟨u, hu⟩ ⟨v, hv⟩
  rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
  exact (hreach0 i hi).symm.trans (hreach0 j hj)

theorem isConnectedSet_append_adj {G : Graph} {A B : List ℕ}
    (hA : G.IsConnectedSet {v | v ∈ A}) (hB : G.IsConnectedSet {v | v ∈ B})
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) (hab : G.adj.Adj a b) :
    G.IsConnectedSet {v | v ∈ A ++ B} := by
  have hset : {v | v ∈ A ++ B} = {v | v ∈ A} ∪ {v | v ∈ B} := by ext v; simp
  rw [hset]
  refine { preconnected := ?_, nonempty := ⟨⟨a, Or.inl ha⟩⟩ }
  let eA : (G.adj.induce {v | v ∈ A}) →g (G.adj.induce ({v | v ∈ A} ∪ {v | v ∈ B})) :=
    { toFun := fun x => ⟨x.1, Or.inl x.2⟩, map_rel' := fun h => h }
  let eB : (G.adj.induce {v | v ∈ B}) →g (G.adj.induce ({v | v ∈ A} ∪ {v | v ∈ B})) :=
    { toFun := fun x => ⟨x.1, Or.inr x.2⟩, map_rel' := fun h => h }
  have htoA : ∀ x : ({v | v ∈ A} ∪ {v | v ∈ B} : Set ℕ),
      (G.adj.induce ({v | v ∈ A} ∪ {v | v ∈ B})).Reachable x ⟨a, Or.inl ha⟩ := by
    rintro ⟨v, hvA | hvB⟩
    · obtain ⟨w⟩ := hA.preconnected ⟨v, hvA⟩ ⟨a, ha⟩
      exact (w.map eA).reachable
    · obtain ⟨w⟩ := hB.preconnected ⟨v, hvB⟩ ⟨b, hb⟩
      exact (w.map eB).reachable.trans (SimpleGraph.Adj.reachable hab.symm)
  intro x y
  exact (htoA x).trans (htoA y).symm

theorem isConnectedSet_append_opt {G : Graph} {A B : List ℕ}
    (hA : G.IsConnectedSet {v | v ∈ A})
    (hB : B ≠ [] → G.IsConnectedSet {v | v ∈ B} ∧ ∃ a ∈ A, ∃ b ∈ B, G.adj.Adj a b) :
    G.IsConnectedSet {v | v ∈ A ++ B} := by
  by_cases hBe : B = []
  · subst hBe; simpa using hA
  · obtain ⟨hBc, a, ha, b, hb, hab⟩ := hB hBe
    exact isConnectedSet_append_adj hA hBc ha hb hab

theorem cycle_adj_rot' {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (hL2 : 2 ≤ C.verts.length) (rot k : ℕ) :
    let L := C.verts.length
    G.adj.Adj ((C.verts.rotate rot)[k % L]'(by rw [List.length_rotate]; exact Nat.mod_lt _ hC.1))
      ((C.verts.rotate rot)[(k + 1) % L]'(by rw [List.length_rotate]; exact Nat.mod_lt _ hC.1)) := by
  intro L
  have hL : 0 < L := hC.1
  have hmod1 : (k % L + rot) % L = (k + rot) % L := by rw [Nat.mod_add_mod]
  have hmod2 : ((k + 1) % L + rot) % L = ((k + rot) % L + 1) % L := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  rw [List.getElem_rotate, List.getElem_rotate]
  have hge1 : C.verts[(k % L + rot) % L]'(Nat.mod_lt _ hL) = C.verts[(k + rot) % L]'(Nat.mod_lt _ hL) := by congr 1
  have hge2 : C.verts[((k + 1) % L + rot) % L]'(Nat.mod_lt _ hL) =
      C.verts[((k + rot) % L + 1) % L]'(Nat.mod_lt _ hL) := by congr 1
  rw [hge1, hge2]
  let idx : Fin C.edges.length := ⟨(k + rot) % L, by rw [hC.2.1]; exact Nat.mod_lt _ hL⟩
  have hlt := hC.edge_lt idx
  have hjoin := hC.edge_joins idx
  have hne : C.verts[(k + rot) % L]'(Nat.mod_lt _ hL) ≠ C.verts[((k + rot) % L + 1) % L]'(Nat.mod_lt _ hL) := by
    intro heq
    have hidx := (hC.2.2.1.getElem_inj_iff).mp heq
    have hm := Nat.mod_lt (k + rot) hL
    by_cases hlast : (k + rot) % L + 1 < L
    · rw [Nat.mod_eq_of_lt hlast] at hidx; omega
    · have : (k + rot) % L + 1 = L := by omega
      rw [this, Nat.mod_self] at hidx; omega
  exact ⟨hne, G.edge ⟨C.edges[idx], hlt⟩, List.getElem_mem hlt, hjoin⟩

theorem path_adj_step {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) (k : ℕ) (hk : k + 1 < P.verts.length) :
    G.adj.Adj (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) := by
  have he : k < P.edges.length := by have := hP.2.2.1; omega
  obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 ⟨k, he⟩
  rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
      List.getD_eq_getElem _ _ hk] at hj
  have hne : P.verts[k]'(by omega) ≠ P.verts[k + 1]'hk := fun h => by
    have := (hP.2.1.getElem_inj_iff).mp h; omega
  exact ⟨hne, G.edge ⟨P.edges[k]'he, hm⟩, List.getElem_mem hm, hj⟩

/-- Slice `[lo .. hi]` of a list `l` (empty if `hi < lo`). -/
@[expose] public def cbSlice (l : List ℕ) (lo hi : ℕ) (hhi : hi < l.length) : List ℕ :=
  if h : lo ≤ hi then
    List.ofFn fun d : Fin (hi - lo + 1) => l[lo + d.1]'(by omega)
  else []

theorem mem_cbSlice_iff {l : List ℕ} {lo hi : ℕ} (hhi : hi < l.length) (v : ℕ) :
    v ∈ cbSlice l lo hi hhi ↔ ∃ k, lo ≤ k ∧ k ≤ hi ∧ ∃ hk : k < l.length, l[k]'hk = v := by
  unfold cbSlice
  split_ifs with h
  · simp only [List.mem_ofFn]
    constructor
    · rintro ⟨⟨d, hd⟩, rfl⟩; exact ⟨lo + d, by omega, by omega, by omega, rfl⟩
    · rintro ⟨k, h1, h2, hk, rfl⟩
      refine ⟨⟨k - lo, by omega⟩, ?_⟩
      simp only [Nat.add_sub_cancel' h1]
  · simp only [List.not_mem_nil, false_iff, not_exists, not_and]; intro k h1 h2; omega

theorem cbSlice_ne_nil_iff {l : List ℕ} {lo hi : ℕ} (hhi : hi < l.length) :
    cbSlice l lo hi hhi ≠ [] ↔ lo ≤ hi := by
  unfold cbSlice
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => List.ne_nil_of_length_pos (by simp)⟩
  · exact ⟨fun hn => (hn rfl).elim, fun hle => (h hle).elim⟩

theorem cbSlice_connected {G : Graph} {l : List ℕ} {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < l.length)
    (hadj : ∀ (k : ℕ) (_ : lo ≤ k) (_ : k < hi), G.adj.Adj (l[k]'(by omega)) (l[k + 1]'(by omega))) :
    G.IsConnectedSet {v | v ∈ cbSlice l lo hi hhi} := by
  unfold cbSlice
  rw [dite_eq_left hlo]
  refine isConnectedSet_of_chain' (List.ne_nil_of_length_pos (by simp)) fun i hi' => ?_
  simp only [List.length_ofFn] at hi'
  simp only [List.getElem_ofFn]
  have h1 : lo + (i + 1) = lo + i + 1 := by omega
  simpa only [h1] using hadj (lo + i) (by omega) (by omega)


/-! ## Branch-set definitions for `crossedGrid c (2 * p)` -/

public abbrev cbColTop {w c : ℕ} (sep : Fin (c + 1) → Fin w) (topL topR : Fin c → Fin w)
    (x : Fin (3 * c + 1)) : Fin w :=
  if h0 : x.1 % 3 = 0 then sep ⟨x.1 / 3, by omega⟩
  else if h1 : x.1 % 3 = 1 then topL ⟨x.1 / 3, by omega⟩
  else topR ⟨x.1 / 3, by omega⟩

public abbrev cbColBot {w c : ℕ} (sep : Fin (c + 1) → Fin w) (botL botR : Fin c → Fin w)
    (x : Fin (3 * c + 1)) : Fin w :=
  if h0 : x.1 % 3 = 0 then sep ⟨x.1 / 3, by omega⟩
  else if h1 : x.1 % 3 = 1 then botL ⟨x.1 / 3, by omega⟩
  else botR ⟨x.1 / 3, by omega⟩

public abbrev cbRowRing {s r₀ p : ℕ} (hrp : r₀ + p < s) (y : ℕ) (hy : y < 2 * p) : Fin s :=
  if y < p then ⟨r₀ + p - y, by omega⟩ else ⟨r₀ + 1 + (y - p), by omega⟩

public abbrev cbContactList {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {p c : ℕ}
    (colTop colBot : Fin (3 * c + 1) → Fin w)
    (rowRing : (y : ℕ) → y < 2 * p → Fin s)
    (y : ℕ) (hy : y < 2 * p) (x : Fin (3 * c + 1)) : List ℕ :=
  let r := rowRing y hy
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  if y < p then
    let q : Fin (2 * w) := ⟨(colTop x).1, by omega⟩
    cbSlice ov (D.cLo r q) (D.cHi r q) (by rw [List.length_rotate]; exact (D.hc_bounds r q).2)
  else
    let q : Fin (2 * w) := ⟨2 * w - 1 - (colBot x).1, by omega⟩
    cbSlice ov (D.cLo r q) (D.cHi r q) (by rw [List.length_rotate]; exact (D.hc_bounds r q).2)

public abbrev cbHArcList {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {p c : ℕ}
    (colTop colBot : Fin (3 * c + 1) → Fin w)
    (rowRing : (y : ℕ) → y < 2 * p → Fin s)
    (y : ℕ) (hy : y < 2 * p) (x : Fin (3 * c + 1)) : List ℕ :=
  if hx : x.1 + 1 < 3 * c + 1 then
    let r := rowRing y hy
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    if y < p then
      let q1 : Fin (2 * w) := ⟨(colTop x).1, by omega⟩
      let q2 : Fin (2 * w) := ⟨(colTop ⟨x.1 + 1, hx⟩).1, by omega⟩
      cbSlice ov (D.cHi r q1 + 1) (D.cLo r q2 - 1)
        (by rw [List.length_rotate]; have := (D.hc_bounds r q2).1; have := (D.hc_bounds r q2).2; omega)
    else
      let q1 : Fin (2 * w) := ⟨2 * w - 1 - (colBot ⟨x.1 + 1, hx⟩).1, by omega⟩
      let q2 : Fin (2 * w) := ⟨2 * w - 1 - (colBot x).1, by omega⟩
      cbSlice ov (D.cHi r q1 + 1) (D.cLo r q2 - 1)
        (by rw [List.length_rotate]; have := (D.hc_bounds r q2).1; have := (D.hc_bounds r q2).2; omega)
  else []

public abbrev cbVSegList {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hrp : r₀ + p < s)
    (colTop colBot : Fin (3 * c + 1) → Fin w)
    (y : ℕ) (_hy : y < 2 * p) (x : Fin (3 * c + 1)) : List ℕ :=
  if hy1 : y + 1 < p then
    let i := colTop x
    let rA : Fin s := ⟨r₀ + p - y, by omega⟩
    let rB : Fin s := ⟨r₀ + p - (y + 1), by omega⟩
    cbSlice (D.pO i).verts (D.xHi i rA + 1) (D.xLo i rB - 1)
      (by have := D.hxy_ord i rB; omega)
  else if hy2 : p ≤ y ∧ y + 1 < 2 * p then
    let i := colBot x
    let rA : Fin s := ⟨r₀ + 1 + (y - p), by omega⟩
    let rB : Fin s := ⟨r₀ + 1 + (y + 1 - p), by omega⟩
    cbSlice (D.pO i).verts (D.yHi i rA + 1) (D.yLo i rB - 1)
      (by have := D.hxy_ord i rB; omega)
  else []

public abbrev cbSeamList {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {c : ℕ} (r0 r1 : Fin s)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (X1 X2 : Fin c → List ℕ) (x : Fin (3 * c + 1)) : List ℕ :=
  if h0 : x.1 % 3 = 0 then
    let i := sep ⟨x.1 / 3, by omega⟩
    cbSlice (D.pO i).verts (D.xHi i r1 + 1) (D.yLo i r1 - 1)
      (by have := D.hxy_ord i r1; omega)
  else if h1 : x.1 % 3 = 1 then
    let k : Fin c := ⟨x.1 / 3, by omega⟩
    let topS := cbSlice (D.pO (topL k)).verts (D.xHi (topL k) r1 + 1) (D.xLo (topL k) r0 - 1)
      (by have := D.hxy_ord (topL k) r0; omega)
    let botS := cbSlice (D.pO (botR k)).verts (D.yHi (botR k) r0 + 1) (D.yLo (botR k) r1 - 1)
      (by have := D.hxy_ord (botR k) r1; omega)
    topS ++ X1 k ++ botS
  else
    let k : Fin c := ⟨x.1 / 3, by omega⟩
    let topS := cbSlice (D.pO (topR k)).verts (D.xHi (topR k) r1 + 1) (D.xLo (topR k) r0 - 1)
      (by have := D.hxy_ord (topR k) r0; omega)
    let botS := cbSlice (D.pO (botL k)).verts (D.yHi (botL k) r0 + 1) (D.yLo (botL k) r1 - 1)
      (by have := D.hxy_ord (botL k) r1; omega)
    topS ++ X2 k ++ botS

public abbrev cbBranch {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hrp : r₀ + p < s) (r0 r1 : Fin s)
    (colTop colBot : Fin (3 * c + 1) → Fin w)
    (rowRing : (y : ℕ) → y < 2 * p → Fin s)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (X1 X2 : Fin c → List ℕ) (y : ℕ) (hy : y < 2 * p) (x : Fin (3 * c + 1)) : List ℕ :=
  cbContactList D colTop colBot rowRing y hy x ++
  cbHArcList D colTop colBot rowRing y hy x ++
  cbVSegList D hrp colTop colBot y hy x ++
  (if y = p - 1 then cbSeamList D r0 r1 sep topL topR botL botR X1 X2 x else [])

public abbrev cbM0 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hrp : r₀ + p < s) (r0 r1 : Fin s)
    (colTop colBot : Fin (3 * c + 1) → Fin w)
    (rowRing : (y : ℕ) → y < 2 * p → Fin s)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (X1 X2 : Fin c → List ℕ) : MinorModel :=
  let W := 3 * c + 1
  { branch := (List.range (2 * p * W)).map fun u =>
      if hu : u < 2 * p * W then
        cbBranch D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2 (u / W)
          (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu))
          ⟨u % W, Nat.mod_lt _ (by omega)⟩
      else []
    edge := [] }

/-- Basic monotonicity, cycle-length, branch-lookup, cycle-adjacency, and contact-membership
properties of the crossed-grid branch sets. -/
theorem cbM0_basics {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (_hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hp : 1 ≤ p) (hrp : r₀ + p < s) (hc : 1 ≤ c)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (hord_top : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < topL k ∧ topL k < topR k ∧ topR k < sep ⟨k.1 + 1, by omega⟩)
    (hord_bot : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < botL k ∧ botL k < botR k ∧ botR k < sep ⟨k.1 + 1, by omega⟩)
    (X1 X2 : Fin c → List ℕ)
    (_hX1_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X1 k) ∧ ∀ v ∈ X1 k, v < S.graph.n)
    (_hX2_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X2 k) ∧ ∀ v ∈ X2 k, v < S.graph.n)
    (_hX1_CI : ∀ k : Fin c, ∀ v ∈ X1 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (_hX2_CI : ∀ k : Fin c, ∀ v ∈ X2 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (_hX1_ends : ∀ k : Fin c,
      (X1 k).head? = some ((D.pO (topL k)).verts[D.xLo (topL k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topL k) ⟨r₀, by omega⟩; omega)) ∧
      (X1 k).getLast? = some ((D.pO (botR k)).verts[D.yHi (botR k) ⟨r₀, by omega⟩]'(D.hxy_ord (botR k) ⟨r₀, by omega⟩).2.2.2.2))
    (_hX2_ends : ∀ k : Fin c,
      (X2 k).head? = some ((D.pO (topR k)).verts[D.xLo (topR k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topR k) ⟨r₀, by omega⟩; omega)) ∧
      (X2 k).getLast? = some ((D.pO (botL k)).verts[D.yHi (botL k) ⟨r₀, by omega⟩]'(D.hxy_ord (botL k) ⟨r₀, by omega⟩).2.2.2.2))
    (_hX_disj_self : ∀ k : Fin c, ∀ v ∈ X1 k, v ∉ X2 k)
    (_hX_disj_blk : ∀ k₁ k₂ : Fin c, k₁ ≠ k₂ → ∀ v, (v ∈ X1 k₁ ∨ v ∈ X2 k₁) → v ∉ X1 k₂ ∧ v ∉ X2 k₂)
    (_hX_disj_sep : ∀ (k : Fin c) (j : Fin (c + 1)) (v : ℕ),
      (v ∈ X1 k ∨ v ∈ X2 k) → v ∉ (D.pO (sep j)).verts) :
    let W := 3 * c + 1
    let r0 : Fin s := ⟨r₀, by omega⟩
    let r1 : Fin s := ⟨r₀ + 1, by omega⟩
    let colTop : Fin W → Fin w := cbColTop sep topL topR
    let colBot : Fin W → Fin w := cbColBot sep botL botR
    let rowRing : (y : ℕ) → y < 2 * p → Fin s := cbRowRing hrp
    let contactList := cbContactList D colTop colBot rowRing
    let branch := cbBranch D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
    let M0 := cbM0 D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
    StrictMono sep ∧
    StrictMono colTop ∧
    StrictMono colBot ∧
    (∀ r : Fin s, 2 ≤ (D.ringCyc r).verts.length) ∧
    (∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W), M0.branchSet (crossedGridVertex c y x.1) = {v | v ∈ branch y hy x}) ∧
    (∀ (r : Fin s) (t : ℕ) (ht : t + 1 < (D.ringCyc r).verts.length),
      S.graph.adj.Adj (((D.ringCyc r).verts.rotate (D.rot r))[t]'(by rw [List.length_rotate]; omega))
        (((D.ringCyc r).verts.rotate (D.rot r))[t + 1]'(by rw [List.length_rotate]; omega))) ∧
    (∀ (y : ℕ) (hy : y < 2 * p) (_hyp : y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colTop x)).verts.length),
      D.xLo (colTop x) (rowRing y hy) ≤ k → k ≤ D.xHi (colTop x) (rowRing y hy) →
      (D.pO (colTop x)).verts[k]'hk ∈ contactList y hy x) ∧
    (∀ (y : ℕ) (hy : y < 2 * p) (_hyp : ¬ y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colBot x)).verts.length),
      D.yLo (colBot x) (rowRing y hy) ≤ k → k ≤ D.yHi (colBot x) (rowRing y hy) →
      (D.pO (colBot x)).verts[k]'hk ∈ contactList y hy x) := by
  intro W r0 r1 colTop colBot rowRing contactList branch M0
  have hsep_sm : StrictMono sep := by
    have hstep : ∀ j (hj : j + 1 < c + 1), sep ⟨j, by omega⟩ < sep ⟨j + 1, hj⟩ := fun j hj => by
      have h := hord_top ⟨j, by omega⟩
      exact lt_trans h.1 (lt_trans h.2.1 h.2.2)
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
    have haux : ∀ d (hb : a.1 + 1 + d < c + 1), sep a < sep ⟨a.1 + 1 + d, hb⟩ := by
      intro d
      induction d with
      | zero => intro hb; exact hstep a.1 hb
      | succ d ih => intro hb; exact lt_trans (ih (by omega)) (hstep (a.1 + 1 + d) hb)
    have hbeq : b = ⟨a.1 + 1 + d, by have := b.2; omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hbeq]; exact haux d (by have := b.2; omega)
  have hcolTop_sm : StrictMono colTop := by
    intro a b hab
    have ha_lt : a.1 < b.1 := hab
    by_cases hq : a.1 / 3 = b.1 / 3
    · have hlt_m : a.1 % 3 < b.1 % 3 := by omega
      have hqa : a.1 / 3 < c := by have := a.2; have := b.2; omega
      have h1 := hord_top ⟨a.1 / 3, hqa⟩
      have heq_q : (⟨b.1 / 3, by have := b.2; omega⟩ : Fin c) = ⟨a.1 / 3, hqa⟩ := Fin.ext hq.symm
      dsimp only [colTop, cbColTop]
      by_cases ha0 : a.1 % 3 = 0
      · rw [dite_eq_left ha0, dite_eq_right (by omega : b.1 % 3 ≠ 0)]
        by_cases hb1 : b.1 % 3 = 1
        · rw [dite_eq_left hb1, heq_q]; exact h1.1
        · rw [dite_eq_right hb1, heq_q]; exact lt_trans h1.1 h1.2.1
      · have ha1 : a.1 % 3 = 1 := by omega
        rw [dite_eq_right ha0, dite_eq_left ha1, dite_eq_right (by omega : b.1 % 3 ≠ 0),
            dite_eq_right (by omega : b.1 % 3 ≠ 1), heq_q]
        exact h1.2.1
    · have hql : a.1 / 3 < b.1 / 3 := by omega
      have hle_a : colTop a < sep ⟨a.1 / 3 + 1, by omega⟩ := by
        dsimp only [colTop, cbColTop]; split_ifs with ha0 ha1
        · exact hsep_sm (Fin.mk_lt_mk.mpr (by omega))
        · exact lt_trans (hord_top ⟨a.1 / 3, by omega⟩).2.1 (hord_top ⟨a.1 / 3, by omega⟩).2.2
        · exact (hord_top ⟨a.1 / 3, by omega⟩).2.2
      have hle_sep : sep ⟨a.1 / 3 + 1, by omega⟩ ≤ sep ⟨b.1 / 3, by omega⟩ := by
        by_cases heq : a.1 / 3 + 1 = b.1 / 3
        · exact le_of_eq (congrArg sep (Fin.ext heq))
        · exact le_of_lt (hsep_sm (Fin.mk_lt_mk.mpr (by omega)))
      have hle_b : sep ⟨b.1 / 3, by omega⟩ ≤ colTop b := by
        dsimp only [colTop, cbColTop]; split_ifs with hb0 hb1
        · exact le_rfl
        · exact le_of_lt (hord_top ⟨b.1 / 3, by omega⟩).1
        · exact le_of_lt (lt_trans (hord_top ⟨b.1 / 3, by omega⟩).1 (hord_top ⟨b.1 / 3, by omega⟩).2.1)
      exact lt_of_lt_of_le (lt_of_lt_of_le hle_a hle_sep) hle_b
  have hcolBot_sm : StrictMono colBot := by
    intro a b hab
    have ha_lt : a.1 < b.1 := hab
    by_cases hq : a.1 / 3 = b.1 / 3
    · have hlt_m : a.1 % 3 < b.1 % 3 := by omega
      have hqa : a.1 / 3 < c := by have := a.2; have := b.2; omega
      have h1 := hord_bot ⟨a.1 / 3, hqa⟩
      have heq_q : (⟨b.1 / 3, by have := b.2; omega⟩ : Fin c) = ⟨a.1 / 3, hqa⟩ := Fin.ext hq.symm
      dsimp only [colBot, cbColBot]
      by_cases ha0 : a.1 % 3 = 0
      · rw [dite_eq_left ha0, dite_eq_right (by omega : b.1 % 3 ≠ 0)]
        by_cases hb1 : b.1 % 3 = 1
        · rw [dite_eq_left hb1, heq_q]; exact h1.1
        · rw [dite_eq_right hb1, heq_q]; exact lt_trans h1.1 h1.2.1
      · have ha1 : a.1 % 3 = 1 := by omega
        rw [dite_eq_right ha0, dite_eq_left ha1, dite_eq_right (by omega : b.1 % 3 ≠ 0),
            dite_eq_right (by omega : b.1 % 3 ≠ 1), heq_q]
        exact h1.2.1
    · have hql : a.1 / 3 < b.1 / 3 := by omega
      have hle_a : colBot a < sep ⟨a.1 / 3 + 1, by omega⟩ := by
        dsimp only [colBot, cbColBot]; split_ifs with ha0 ha1
        · exact hsep_sm (Fin.mk_lt_mk.mpr (by omega))
        · exact lt_trans (hord_bot ⟨a.1 / 3, by omega⟩).2.1 (hord_bot ⟨a.1 / 3, by omega⟩).2.2
        · exact (hord_bot ⟨a.1 / 3, by omega⟩).2.2
      have hle_sep : sep ⟨a.1 / 3 + 1, by omega⟩ ≤ sep ⟨b.1 / 3, by omega⟩ := by
        by_cases heq : a.1 / 3 + 1 = b.1 / 3
        · exact le_of_eq (congrArg sep (Fin.ext heq))
        · exact le_of_lt (hsep_sm (Fin.mk_lt_mk.mpr (by omega)))
      have hle_b : sep ⟨b.1 / 3, by omega⟩ ≤ colBot b := by
        dsimp only [colBot, cbColBot]; split_ifs with hb0 hb1
        · exact le_rfl
        · exact le_of_lt (hord_bot ⟨b.1 / 3, by omega⟩).1
        · exact le_of_lt (lt_trans (hord_bot ⟨b.1 / 3, by omega⟩).1 (hord_bot ⟨b.1 / 3, by omega⟩).2.1)
      exact lt_of_lt_of_le (lt_of_lt_of_le hle_a hle_sep) hle_b
  have hL2 : ∀ r : Fin s, 2 ≤ (D.ringCyc r).verts.length := by
    intro r
    have h0 := D.hc_bounds r ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  have hM_branch : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W),
      M0.branchSet (crossedGridVertex c y x.1) = {v | v ∈ branch y hy x} := by
    intro y hy x
    have hlt : crossedGridVertex c y x.1 < 2 * p * W := gridVertex_lt hy x.2
    have hx_lt : x.1 < W := x.2
    have hdiv : crossedGridVertex c y x.1 / W = y := by
      unfold crossedGridVertex gridVertex
      have hWpos : 0 < W := by dsimp [W]; omega
      dsimp only [W] at hx_lt hWpos ⊢
      rw [Nat.mul_comm y (3 * c + 1), Nat.mul_add_div hWpos, Nat.div_eq_of_lt hx_lt, Nat.add_zero]
    have hmod : crossedGridVertex c y x.1 % W = x.1 := by
      unfold crossedGridVertex gridVertex
      dsimp only [W] at hx_lt ⊢
      rw [Nat.mul_comm y (3 * c + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hx_lt]
    ext v
    have hlt_b : crossedGridVertex c y x.1 < M0.branch.length := by dsimp only [M0, cbM0]; rw [List.length_map, List.length_range]; exact hlt
    simp only [MinorModel.branchSet, List.getD_eq_getElem M0.branch [] (n := crossedGridVertex c y x.1) hlt_b]
    dsimp only [M0, cbM0]; rw [List.getElem_map, List.getElem_range, dite_eq_left hlt]
    have hfin : (⟨crossedGridVertex c y x.1 % W, Nat.mod_lt _ (by dsimp [W]; omega)⟩ : Fin W) = x :=
      Fin.ext hmod
    have hcong : ∀ {y₁ y₂ : ℕ} (h : y₁ = y₂) (h1 : y₁ < 2 * p) (h2 : y₂ < 2 * p) {x₁ x₂ : Fin W} (hx : x₁ = x₂),
        branch y₁ h1 x₁ = branch y₂ h2 x₂ := by rintro _ _ rfl _ _ _ _ rfl; rfl
    exact iff_of_eq (congrArg (fun l : List ℕ => v ∈ l) (hcong hdiv (by rw [hdiv]; exact hy) hy hfin))
  -- Helper: adjacency between two consecutive cycle vertices `ov[t]` and `ov[t + 1]`.
  have hov_adj : ∀ (r : Fin s) (t : ℕ) (ht : t + 1 < (D.ringCyc r).verts.length),
      S.graph.adj.Adj (((D.ringCyc r).verts.rotate (D.rot r))[t]'(by rw [List.length_rotate]; omega))
        (((D.ringCyc r).verts.rotate (D.rot r))[t + 1]'(by rw [List.length_rotate]; omega)) := by
    intro r t ht
    have h1 := cycle_adj_rot' (D.hringCyc_isCycle r) (hL2 r) (D.rot r) t
    dsimp only at h1
    have ht1 : t % (D.ringCyc r).verts.length = t := Nat.mod_eq_of_lt (by omega)
    have ht2 : (t + 1) % (D.ringCyc r).verts.length = t + 1 := Nat.mod_eq_of_lt ht
    simpa only [ht1, ht2] using h1
  -- Helper: `pO i` contact vertex at `xLo/xHi/yLo/yHi` lies in `contactList`!
  have hmem_contact_X : ∀ (y : ℕ) (hy : y < 2 * p) (hyp : y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colTop x)).verts.length),
      D.xLo (colTop x) (rowRing y hy) ≤ k → k ≤ D.xHi (colTop x) (rowRing y hy) →
      (D.pO (colTop x)).verts[k]'hk ∈ contactList y hy x := by
    intro y hy hyp x k hk h1 h2
    dsimp only [contactList, cbContactList]; rw [ite_eq_left hyp]
    obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_X (rowRing y hy) (colTop x) _).mp ⟨k, h1, h2, hk, rfl⟩
    exact (mem_cbSlice_iff _ _).mpr ⟨t, ht1, ht2, htlt, heq⟩
  have hmem_contact_Y : ∀ (y : ℕ) (hy : y < 2 * p) (hyp : ¬ y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colBot x)).verts.length),
      D.yLo (colBot x) (rowRing y hy) ≤ k → k ≤ D.yHi (colBot x) (rowRing y hy) →
      (D.pO (colBot x)).verts[k]'hk ∈ contactList y hy x := by
    intro y hy hyp x k hk h1 h2
    dsimp only [contactList, cbContactList]; rw [ite_eq_right hyp]
    obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_Y (rowRing y hy) (colBot x) _).mp ⟨k, h1, h2, hk, rfl⟩
    exact (mem_cbSlice_iff _ _).mpr ⟨t, ht1, ht2, htlt, heq⟩
  -- Helper: `branch y hy x` is a connected set in `S.graph` and all vertices `< S.graph.n`.
  exact ⟨hsep_sm, hcolTop_sm, hcolBot_sm, hL2, hM_branch, hov_adj, hmem_contact_X, hmem_contact_Y⟩

/-- Every branch set of `cbM0` is connected and contained in `[0 .. S.graph.n - 1]`. -/
theorem cbM0_conn_lt {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hp : 1 ≤ p) (hrp : r₀ + p < s) (hc : 1 ≤ c)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (hord_top : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < topL k ∧ topL k < topR k ∧ topR k < sep ⟨k.1 + 1, by omega⟩)
    (hord_bot : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < botL k ∧ botL k < botR k ∧ botR k < sep ⟨k.1 + 1, by omega⟩)
    (X1 X2 : Fin c → List ℕ)
    (hX1_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X1 k) ∧ ∀ v ∈ X1 k, v < S.graph.n)
    (hX2_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X2 k) ∧ ∀ v ∈ X2 k, v < S.graph.n)
    (hX1_CI : ∀ k : Fin c, ∀ v ∈ X1 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (hX2_CI : ∀ k : Fin c, ∀ v ∈ X2 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (hX1_ends : ∀ k : Fin c,
      (X1 k).head? = some ((D.pO (topL k)).verts[D.xLo (topL k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topL k) ⟨r₀, by omega⟩; omega)) ∧
      (X1 k).getLast? = some ((D.pO (botR k)).verts[D.yHi (botR k) ⟨r₀, by omega⟩]'(D.hxy_ord (botR k) ⟨r₀, by omega⟩).2.2.2.2))
    (hX2_ends : ∀ k : Fin c,
      (X2 k).head? = some ((D.pO (topR k)).verts[D.xLo (topR k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topR k) ⟨r₀, by omega⟩; omega)) ∧
      (X2 k).getLast? = some ((D.pO (botL k)).verts[D.yHi (botL k) ⟨r₀, by omega⟩]'(D.hxy_ord (botL k) ⟨r₀, by omega⟩).2.2.2.2))
    (hX_disj_self : ∀ k : Fin c, ∀ v ∈ X1 k, v ∉ X2 k)
    (hX_disj_blk : ∀ k₁ k₂ : Fin c, k₁ ≠ k₂ → ∀ v, (v ∈ X1 k₁ ∨ v ∈ X2 k₁) → v ∉ X1 k₂ ∧ v ∉ X2 k₂)
    (hX_disj_sep : ∀ (k : Fin c) (j : Fin (c + 1)) (v : ℕ),
      (v ∈ X1 k ∨ v ∈ X2 k) → v ∉ (D.pO (sep j)).verts) :
    let W := 3 * c + 1
    let r0 : Fin s := ⟨r₀, by omega⟩
    let r1 : Fin s := ⟨r₀ + 1, by omega⟩
    let colTop : Fin W → Fin w := cbColTop sep topL topR
    let colBot : Fin W → Fin w := cbColBot sep botL botR
    let rowRing : (y : ℕ) → y < 2 * p → Fin s := cbRowRing hrp
    let branch := cbBranch D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
    (∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W), S.graph.IsConnectedSet {v | v ∈ branch y hy x}) ∧
    (∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ), v ∈ branch y hy x → v < S.graph.n) := by
  intro W r0 r1 colTop colBot rowRing branch
  let contactList := cbContactList D colTop colBot rowRing
  let hArcList := cbHArcList D colTop colBot rowRing
  let vSegList := cbVSegList D hrp colTop colBot
  let seamList := cbSeamList D r0 r1 sep topL topR botL botR X1 X2
  let M0 := cbM0 D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
  let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
  obtain ⟨hsep_sm, hcolTop_sm, hcolBot_sm, hL2, hM_branch, hov_adj, hmem_contact_X, hmem_contact_Y⟩ :=
    cbM0_basics hCyl D hp hrp hc sep topL topR botL botR hord_top hord_bot X1 X2
      hX1_p hX2_p hX1_CI hX2_CI hX1_ends hX2_ends hX_disj_self hX_disj_blk hX_disj_sep
  change StrictMono colTop at hcolTop_sm
  change StrictMono colBot at hcolBot_sm
  change ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W), M0.branchSet (crossedGridVertex c y x.1) = {v | v ∈ branch y hy x} at hM_branch
  change ∀ (y : ℕ) (hy : y < 2 * p) (_hyp : y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colTop x)).verts.length),
    D.xLo (colTop x) (rowRing y hy) ≤ k → k ≤ D.xHi (colTop x) (rowRing y hy) →
    (D.pO (colTop x)).verts[k]'hk ∈ contactList y hy x at hmem_contact_X
  change ∀ (y : ℕ) (hy : y < 2 * p) (_hyp : ¬ y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colBot x)).verts.length),
    D.yLo (colBot x) (rowRing y hy) ≤ k → k ≤ D.yHi (colBot x) (rowRing y hy) →
    (D.pO (colBot x)).verts[k]'hk ∈ contactList y hy x at hmem_contact_Y
  have hcontact_mem_C : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ),
      v ∈ contactList y hy x → v ∈ (C (rowRing y hy)).verts := by
    intro y hy x v hv
    dsimp only [contactList, cbContactList] at hv
    split_ifs at hv <;>
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨t, _, _, ht, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem ht))
  have hhArc_mem_C : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ),
      v ∈ hArcList y hy x → v ∈ (C (rowRing y hy)).verts := by
    intro y hy x v hv
    dsimp only [hArcList, cbHArcList] at hv
    split_ifs at hv
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨t, _, _, ht, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem ht))
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨t, _, _, ht, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem ht))
    · simp at hv
  have hvSeg_not_ring : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ),
      v ∈ vSegList y hy x →
      (∀ (r : Fin s), v ∉ (C r).verts) ∧
      v ∉ CI0.verts ∧
      (y < p → y + 1 < p ∧ v ∈ (D.pO (colTop x)).verts ∧
        ∃ k, D.xHi (colTop x) ⟨r₀ + p - y, by omega⟩ < k ∧
             k < D.xLo (colTop x) ⟨r₀ + p - (y + 1), by omega⟩ ∧
             ∃ hk : k < (D.pO (colTop x)).verts.length, (D.pO (colTop x)).verts[k]'hk = v) ∧
      (p ≤ y → ∃ hy2 : y + 1 < 2 * p, v ∈ (D.pO (colBot x)).verts ∧
        ∃ k, D.yHi (colBot x) ⟨r₀ + 1 + (y - p), by omega⟩ < k ∧
             k < D.yLo (colBot x) ⟨r₀ + 1 + (y + 1 - p), by omega⟩ ∧
             ∃ hk : k < (D.pO (colBot x)).verts.length, (D.pO (colBot x)).verts[k]'hk = v) := by
    intro y hy x v hv
    dsimp only [vSegList, cbVSegList] at hv
    split_ifs at hv with hy1 hy2
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨k, hk1, hk2, hklt, rfl⟩
      have h0B : r0 < (⟨r₀ + p - (y + 1), by omega⟩ : Fin s) := Fin.mk_lt_mk.mpr (by omega)
      have hord0B := D.hxy_ring_ord (colTop x) h0B
      have hoB := D.hxy_ord (colTop x) ⟨r₀ + p - (y + 1), by omega⟩
      have hoA := D.hxy_ord (colTop x) ⟨r₀ + p - y, by omega⟩
      have hnotC : ∀ r : Fin s, (D.pO (colTop x)).verts[k]'hklt ∉ (C r).verts := by
        intro r hmem
        rcases (D.hxy_mem_C (colTop x) r k hklt).mp hmem with ⟨hl, hh⟩ | ⟨hl, hh⟩
        · by_cases hr1 : r ≤ ⟨r₀ + p - (y + 1), by omega⟩
          · by_cases heq : r = ⟨r₀ + p - (y + 1), by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colTop x) (lt_of_le_of_ne hr1 heq)).1; omega
          · have hge : (⟨r₀ + p - y, by omega⟩ : Fin s) ≤ r := Fin.mk_le_mk.mpr (by
              have hnotle : ¬ (r.1 ≤ r₀ + p - (y + 1)) := hr1; omega)
            by_cases heq : r = ⟨r₀ + p - y, by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colTop x) (lt_of_le_of_ne hge (Ne.symm heq))).1; omega
        · have := D.hxy_ord (colTop x) r; omega
      have hnotCI0 : (D.pO (colTop x)).verts[k]'hklt ∉ CI0.verts :=
        D.hxy_not_inner (colTop x) r0 k hklt (Or.inl (by omega))
      exact ⟨hnotC, hnotCI0, fun _ => ⟨hy1, List.getElem_mem hklt, k, by omega, by omega, hklt, rfl⟩, fun h => by omega⟩
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨k, hk1, hk2, hklt, rfl⟩
      have h0A : r0 < (⟨r₀ + 1 + (y - p), by omega⟩ : Fin s) := Fin.mk_lt_mk.mpr (by omega)
      have hord0A := D.hxy_ring_ord (colBot x) h0A
      have hoA := D.hxy_ord (colBot x) ⟨r₀ + 1 + (y - p), by omega⟩
      have hoB := D.hxy_ord (colBot x) ⟨r₀ + 1 + (y + 1 - p), by omega⟩
      have hnotC : ∀ r : Fin s, (D.pO (colBot x)).verts[k]'hklt ∉ (C r).verts := by
        intro r hmem
        rcases (D.hxy_mem_C (colBot x) r k hklt).mp hmem with ⟨hl, hh⟩ | ⟨hl, hh⟩
        · have := D.hxy_ord (colBot x) r; omega
        · by_cases hr1 : r ≤ ⟨r₀ + 1 + (y - p), by omega⟩
          · by_cases heq : r = ⟨r₀ + 1 + (y - p), by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colBot x) (lt_of_le_of_ne hr1 heq)).2; omega
          · have hge : (⟨r₀ + 1 + (y + 1 - p), by omega⟩ : Fin s) ≤ r := Fin.mk_le_mk.mpr (by
              have hnotle : ¬ (r.1 ≤ r₀ + 1 + (y - p)) := hr1; omega)
            by_cases heq : r = ⟨r₀ + 1 + (y + 1 - p), by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colBot x) (lt_of_le_of_ne hge (Ne.symm heq))).2; omega
      have hnotCI0 : (D.pO (colBot x)).verts[k]'hklt ∉ CI0.verts :=
        D.hxy_not_inner (colBot x) r0 k hklt (Or.inr (by omega))
      exact ⟨hnotC, hnotCI0, fun h => by omega, fun _ => ⟨hy2.2, List.getElem_mem hklt, k, by omega, by omega, hklt, rfl⟩⟩
    · simp at hv
  -- Every vertex of `seamList x` avoids ALL cycles `C r` (`r ≥ r1`) and lies inside
  -- `I_{r₁} \ C r₁`!
  have hbranch_conn : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W),
      S.graph.IsConnectedSet {v | v ∈ branch y hy x} := by
    intro y hy x
    let r := rowRing y hy
    have hC_conn : S.graph.IsConnectedSet {v | v ∈ contactList y hy x} := by
      dsimp only [contactList, cbContactList]
      split_ifs with hyp
      · exact cbSlice_connected (D.hc_bounds r _).1 (by rw [List.length_rotate]; exact (D.hc_bounds r _).2)
          fun t _ ht => hov_adj r t (by have := (D.hc_bounds r ⟨(colTop x).1, by omega⟩).2; omega)
      · exact cbSlice_connected (D.hc_bounds r _).1 (by rw [List.length_rotate]; exact (D.hc_bounds r _).2)
          fun t _ ht => hov_adj r t (by have := (D.hc_bounds r ⟨2 * w - 1 - (colBot x).1, by omega⟩).2; omega)
    have hCH_conn : S.graph.IsConnectedSet {v | v ∈ contactList y hy x ++ hArcList y hy x} := by
      refine isConnectedSet_append_opt hC_conn fun hne => ?_
      dsimp only [hArcList, cbHArcList] at hne ⊢
      split_ifs at hne ⊢ with hx hyp
      · have hle := (cbSlice_ne_nil_iff _).mp hne
        have hlt2 := D.hc_bounds r ⟨(colTop ⟨x.1 + 1, hx⟩).1, by omega⟩
        have h12 := D.hc_bounds r ⟨(colTop x).1, by omega⟩
        have hs12 := D.hc_strict r (show (⟨(colTop x).1, by omega⟩ : Fin (2 * w)) < ⟨(colTop ⟨x.1 + 1, hx⟩).1, by omega⟩ from
          Fin.mk_lt_mk.mpr (hcolTop_sm (Fin.mk_lt_mk.mpr (by omega))))
        dsimp only [r] at hlt2 h12 hs12
        refine ⟨cbSlice_connected hle _ fun t _ ht => hov_adj r t (by dsimp only [r]; omega),
          _, ?_, _, ?_, hov_adj r (D.cHi r ⟨(colTop x).1, by omega⟩) (by dsimp only [r]; omega)⟩
        · dsimp only [contactList, cbContactList]; rw [ite_eq_left hyp]
          exact (mem_cbSlice_iff _ _).mpr ⟨_, h12.1, le_rfl, by rw [List.length_rotate]; exact h12.2, rfl⟩
        · exact (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by rw [List.length_rotate]; omega, rfl⟩
      · have hle := (cbSlice_ne_nil_iff _).mp hne
        have h12 := D.hc_bounds r ⟨2 * w - 1 - (colBot x).1, by omega⟩
        have hs12 := D.hc_strict r (show (⟨2 * w - 1 - (colBot ⟨x.1 + 1, hx⟩).1, by omega⟩ : Fin (2 * w)) <
            ⟨2 * w - 1 - (colBot x).1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := hcolBot_sm (show x < ⟨x.1 + 1, hx⟩ from Fin.mk_lt_mk.mpr (by omega)); omega))
        dsimp only [r] at h12 hs12
        refine ⟨cbSlice_connected hle _ fun t _ ht => hov_adj r t (by dsimp only [r]; omega),
          _, ?_, _, ?_, (hov_adj r (D.cLo r ⟨2 * w - 1 - (colBot x).1, by omega⟩ - 1) (by dsimp only [r]; omega)).symm⟩
        · dsimp only [contactList, cbContactList]; rw [ite_eq_right hyp]
          have hidx : D.cLo (rowRing y hy) ⟨2 * w - 1 - (colBot x).1, by omega⟩ - 1 + 1 = D.cLo (rowRing y hy) ⟨2 * w - 1 - (colBot x).1, by omega⟩ := by omega
          exact (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, h12.1, by rw [List.length_rotate]; omega, by dsimp only [r]; congr 1; exact hidx.symm⟩
        · exact (mem_cbSlice_iff _ _).mpr ⟨_, hle, le_rfl, by rw [List.length_rotate]; omega, rfl⟩
      · exact (hne rfl).elim
    have hCHV_conn : S.graph.IsConnectedSet {v | v ∈ (contactList y hy x ++ hArcList y hy x) ++ vSegList y hy x} := by
      refine isConnectedSet_append_opt hCH_conn fun hne => ?_
      dsimp only [vSegList, cbVSegList] at hne ⊢
      split_ifs at hne ⊢ with hy1 hy2
      · have hle := (cbSlice_ne_nil_iff _).mp hne
        let i := colTop x
        let rA : Fin s := ⟨r₀ + p - y, by omega⟩
        let rB : Fin s := ⟨r₀ + p - (y + 1), by omega⟩
        have hoA := D.hxy_ord i rA; have hoB := D.hxy_ord i rB
        have hrr : rowRing y hy = rA := by dsimp [rowRing, cbRowRing, rA]; rw [ite_eq_left (by omega)]
        dsimp only [i, rA, rB] at hoA hoB
        refine ⟨cbSlice_connected hle _ fun k _ hk => path_adj_step (D.hpO_path i).1 k (by dsimp only [i]; omega),
          _, List.mem_append_left _ (hmem_contact_X y hy (by omega) x (D.xHi i rA) (by dsimp only [i, rA]; omega)
            (by rw [hrr]; exact (D.hxy_ord i rA).1) (by rw [hrr])),
          _, (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by omega, rfl⟩,
          path_adj_step (D.hpO_path i).1 (D.xHi i rA) (by dsimp only [i, rA]; omega)⟩
      · have hle := (cbSlice_ne_nil_iff _).mp hne
        let i := colBot x
        let rA : Fin s := ⟨r₀ + 1 + (y - p), by omega⟩
        let rB : Fin s := ⟨r₀ + 1 + (y + 1 - p), by omega⟩
        have hoA := D.hxy_ord i rA; have hoB := D.hxy_ord i rB
        have hrr : rowRing y hy = rA := by dsimp [rowRing, cbRowRing, rA]; rw [ite_eq_right (by omega)]
        dsimp only [i, rA, rB] at hoA hoB
        refine ⟨cbSlice_connected hle _ fun k _ hk => path_adj_step (D.hpO_path i).1 k (by dsimp only [i]; omega),
          _, List.mem_append_left _ (hmem_contact_Y y hy (by omega) x (D.yHi i rA) (by dsimp only [i, rA]; omega)
            (by rw [hrr]; exact (D.hxy_ord i rA).2.2.2.1) (by rw [hrr])),
          _, (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by omega, rfl⟩,
          path_adj_step (D.hpO_path i).1 (D.yHi i rA) (by dsimp only [i, rA]; omega)⟩
      · exact (hne rfl).elim
    refine isConnectedSet_append_opt hCHV_conn fun hne => ?_
    split_ifs at hne ⊢ with hyp1
    · have hrr : rowRing y hy = r1 := by
        dsimp only [rowRing, cbRowRing]; rw [ite_eq_left (by omega)]; exact Fin.ext (by dsimp only [r1]; omega)
      dsimp only [seamList, cbSeamList, cbSeamList] at hne ⊢
      split_ifs at hne ⊢ with h0 h1
      · let i := sep ⟨x.1 / 3, by omega⟩
        have hcol_eq : colTop x = i := by dsimp [colTop, cbColTop, i]; rw [dite_eq_left h0]
        have hle := (cbSlice_ne_nil_iff _).mp hne
        have ho1 := D.hxy_ord i r1
        dsimp only [i] at ho1
        refine ⟨cbSlice_connected hle _ fun k _ hk => path_adj_step (D.hpO_path i).1 k (by dsimp only [i]; omega),
          _, List.mem_append_left _ (List.mem_append_left _ ?_),
          _, (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by omega, rfl⟩,
          path_adj_step (D.hpO_path i).1 (D.xHi i r1) (by dsimp only [i]; omega)⟩
        have hm := hmem_contact_X y hy (by omega) x (D.xHi (colTop x) r1) (by have := D.hxy_ord (colTop x) r1; omega)
          (by rw [hrr]; exact (D.hxy_ord (colTop x) r1).1) (by rw [hrr])
        simpa only [hcol_eq] using hm
      · let k : Fin c := ⟨x.1 / 3, by omega⟩
        have hcol_eq : colTop x = topL k := by dsimp [colTop, cbColTop, k]; rw [dite_eq_right h0, dite_eq_left h1]
        have h01T := D.hxy_ring_ord (topL k) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        have h01B := D.hxy_ring_ord (botR k) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        have h01T1 := h01T.1; have h01B2 := h01B.2
        have hoT0 := D.hxy_ord (topL k) r0; have hoT1 := D.hxy_ord (topL k) r1
        have hoB0 := D.hxy_ord (botR k) r0; have hoB1 := D.hxy_ord (botR k) r1
        have hX1_conn : S.graph.IsConnectedSet {v | v ∈ X1 k} :=
          isConnectedSet_of_chain' (hX1_p k).1.1 (hX1_p k).1.2.2
        have hhd_mem : (D.pO (topL k)).verts[D.xLo (topL k) r0]'(by omega) ∈ X1 k := by
          have hh := (hX1_ends k).1
          cases hX : X1 k with
          | nil => simp [hX] at hh
          | cons a t => simp [hX] at hh; subst hh; exact List.mem_cons_self
        have htl_mem : (D.pO (botR k)).verts[D.yHi (botR k) r0]'hoB0.2.2.2.2 ∈ X1 k := by
          have ht := (hX1_ends k).2
          rw [List.getLast?_eq_some_iff] at ht
          rcases ht with ⟨l, hl⟩; rw [hl]; exact List.mem_append_right _ List.mem_cons_self
        -- Connect `topS ++ X1 k` and `botS`!
        let topS := cbSlice (D.pO (topL k)).verts (D.xHi (topL k) r1 + 1) (D.xLo (topL k) r0 - 1) (by omega)
        let botS := cbSlice (D.pO (botR k)).verts (D.yHi (botR k) r0 + 1) (D.yLo (botR k) r1 - 1) (by omega)
        have hTX_conn : S.graph.IsConnectedSet {v | v ∈ topS ++ X1 k} := by
          by_cases hte : topS = []
          · rw [hte, List.nil_append]; exact hX1_conn
          · have hle := (cbSlice_ne_nil_iff _).mp hte
            refine isConnectedSet_append_adj
              (cbSlice_connected hle _ fun j _ hj => path_adj_step (D.hpO_path (topL k)).1 j (by omega))
              hX1_conn ((mem_cbSlice_iff _ _).mpr ⟨_, hle, le_rfl, by omega, rfl⟩) hhd_mem ?_
            have := path_adj_step (D.hpO_path (topL k)).1 (D.xLo (topL k) r0 - 1) (by omega)
            have hidx : D.xLo (topL k) r0 - 1 + 1 = D.xLo (topL k) r0 := by omega
            simpa only [hidx] using this
        have hTXB_conn : S.graph.IsConnectedSet {v | v ∈ (topS ++ X1 k) ++ botS} := by
          refine isConnectedSet_append_opt hTX_conn fun hbe => ?_
          have hle := (cbSlice_ne_nil_iff _).mp hbe
          exact ⟨cbSlice_connected hle _ fun j _ hj => path_adj_step (D.hpO_path (botR k)).1 j (by omega),
            _, List.mem_append_right _ htl_mem,
            _, (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by omega, rfl⟩,
            path_adj_step (D.hpO_path (botR k)).1 (D.yHi (botR k) r0) (by omega)⟩
        refine ⟨hTXB_conn, ?_⟩
        have hcon : (D.pO (topL k)).verts[D.xHi (topL k) r1]'(by omega) ∈ contactList y hy x := by
          have hm := hmem_contact_X y hy (by omega) x (D.xHi (colTop x) r1) (by have := D.hxy_ord (colTop x) r1; omega)
            (by rw [hrr]; exact (D.hxy_ord (colTop x) r1).1) (by rw [hrr])
          simpa only [hcol_eq] using hm
        by_cases hte : topS = []
        · have hstep_eq : D.xHi (topL k) r1 + 1 = D.xLo (topL k) r0 := by
            have := mt (cbSlice_ne_nil_iff (l := (D.pO (topL k)).verts) (lo := D.xHi (topL k) r1 + 1)
              (hi := D.xLo (topL k) r0 - 1) (by omega)).mpr (not_not.mpr hte); omega
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ hcon),
            _, List.mem_append_left _ (List.mem_append_right _ hhd_mem),
            by simpa only [hstep_eq] using path_adj_step (D.hpO_path (topL k)).1 (D.xHi (topL k) r1) (by omega)⟩
        · have hle := (cbSlice_ne_nil_iff _).mp hte
          have htop_mem : (D.pO (topL k)).verts[D.xHi (topL k) r1 + 1]'(by omega) ∈ topS :=
            (mem_cbSlice_iff _ _).mpr ⟨D.xHi (topL k) r1 + 1, le_rfl, hle, by omega, rfl⟩
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ hcon),
            _, List.mem_append_left _ (List.mem_append_left _ htop_mem),
            path_adj_step (D.hpO_path (topL k)).1 (D.xHi (topL k) r1) (by omega)⟩
      · let k : Fin c := ⟨x.1 / 3, by omega⟩
        have hcol_eq : colTop x = topR k := by dsimp [colTop, cbColTop, k]; rw [dite_eq_right h0, dite_eq_right h1]
        have h01T := D.hxy_ring_ord (topR k) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        have h01B := D.hxy_ring_ord (botL k) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        have h01T1 := h01T.1; have h01B2 := h01B.2
        have hoT0 := D.hxy_ord (topR k) r0; have hoT1 := D.hxy_ord (topR k) r1
        have hoB0 := D.hxy_ord (botL k) r0; have hoB1 := D.hxy_ord (botL k) r1
        have hX2_conn : S.graph.IsConnectedSet {v | v ∈ X2 k} :=
          isConnectedSet_of_chain' (hX2_p k).1.1 (hX2_p k).1.2.2
        have hhd_mem : (D.pO (topR k)).verts[D.xLo (topR k) r0]'(by omega) ∈ X2 k := by
          have hh := (hX2_ends k).1
          cases hX : X2 k with
          | nil => simp [hX] at hh
          | cons a t => simp [hX] at hh; subst hh; exact List.mem_cons_self
        have htl_mem : (D.pO (botL k)).verts[D.yHi (botL k) r0]'hoB0.2.2.2.2 ∈ X2 k := by
          have ht := (hX2_ends k).2
          rw [List.getLast?_eq_some_iff] at ht
          rcases ht with ⟨l, hl⟩; rw [hl]; exact List.mem_append_right _ List.mem_cons_self
        let topS := cbSlice (D.pO (topR k)).verts (D.xHi (topR k) r1 + 1) (D.xLo (topR k) r0 - 1) (by omega)
        let botS := cbSlice (D.pO (botL k)).verts (D.yHi (botL k) r0 + 1) (D.yLo (botL k) r1 - 1) (by omega)
        have hTX_conn : S.graph.IsConnectedSet {v | v ∈ topS ++ X2 k} := by
          by_cases hte : topS = []
          · rw [hte, List.nil_append]; exact hX2_conn
          · have hle := (cbSlice_ne_nil_iff _).mp hte
            refine isConnectedSet_append_adj
              (cbSlice_connected hle _ fun j _ hj => path_adj_step (D.hpO_path (topR k)).1 j (by omega))
              hX2_conn ((mem_cbSlice_iff _ _).mpr ⟨_, hle, le_rfl, by omega, rfl⟩) hhd_mem ?_
            have := path_adj_step (D.hpO_path (topR k)).1 (D.xLo (topR k) r0 - 1) (by omega)
            have hidx : D.xLo (topR k) r0 - 1 + 1 = D.xLo (topR k) r0 := by omega
            simpa only [hidx] using this
        have hTXB_conn : S.graph.IsConnectedSet {v | v ∈ (topS ++ X2 k) ++ botS} := by
          refine isConnectedSet_append_opt hTX_conn fun hbe => ?_
          have hle := (cbSlice_ne_nil_iff _).mp hbe
          exact ⟨cbSlice_connected hle _ fun j _ hj => path_adj_step (D.hpO_path (botL k)).1 j (by omega),
            _, List.mem_append_right _ htl_mem,
            _, (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by omega, rfl⟩,
            path_adj_step (D.hpO_path (botL k)).1 (D.yHi (botL k) r0) (by omega)⟩
        refine ⟨hTXB_conn, ?_⟩
        have hcon : (D.pO (topR k)).verts[D.xHi (topR k) r1]'(by omega) ∈ contactList y hy x := by
          have hm := hmem_contact_X y hy (by omega) x (D.xHi (colTop x) r1) (by have := D.hxy_ord (colTop x) r1; omega)
            (by rw [hrr]; exact (D.hxy_ord (colTop x) r1).1) (by rw [hrr])
          simpa only [hcol_eq] using hm
        by_cases hte : topS = []
        · have hstep_eq : D.xHi (topR k) r1 + 1 = D.xLo (topR k) r0 := by
            have := mt (cbSlice_ne_nil_iff (l := (D.pO (topR k)).verts) (lo := D.xHi (topR k) r1 + 1)
              (hi := D.xLo (topR k) r0 - 1) (by omega)).mpr (not_not.mpr hte); omega
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ hcon),
            _, List.mem_append_left _ (List.mem_append_right _ hhd_mem),
            by simpa only [hstep_eq] using path_adj_step (D.hpO_path (topR k)).1 (D.xHi (topR k) r1) (by omega)⟩
        · have hle := (cbSlice_ne_nil_iff _).mp hte
          have htop_mem : (D.pO (topR k)).verts[D.xHi (topR k) r1 + 1]'(by omega) ∈ topS :=
            (mem_cbSlice_iff _ _).mpr ⟨D.xHi (topR k) r1 + 1, le_rfl, hle, by omega, rfl⟩
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ hcon),
            _, List.mem_append_left _ (List.mem_append_left _ htop_mem),
            path_adj_step (D.hpO_path (topR k)).1 (D.xHi (topR k) r1) (by omega)⟩
    · exact (hne rfl).elim
  -- Helper: cycle-level disjointness of `contactList ∪ hArcList`!
  have hbranch_lt : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ), v ∈ branch y hy x → v < S.graph.n := by
    intro y hy x v hv
    simp only [branch, cbBranch, List.mem_append] at hv
    rcases hv with ((hC | hH) | hV) | hS
    · exact (hN.grounded _).1.2.2.2.2.1 v (hcontact_mem_C y hy x v hC)
    · exact (hN.grounded _).1.2.2.2.2.1 v (hhArc_mem_C y hy x v hH)
    · by_cases hyp : y < p
      · exact (D.hpO_path (colTop x)).1.2.2.2.1 v ((hvSeg_not_ring y hy x v hV).2.2.1 hyp).2.1
      · exact (D.hpO_path (colBot x)).1.2.2.2.1 v ((hvSeg_not_ring y hy x v hV).2.2.2 (by omega)).2.1
    · split_ifs at hS with hy1
      · dsimp only [seamList, cbSeamList, cbSeamList] at hS
        split_ifs at hS with h0 h1
        · rcases (mem_cbSlice_iff _ v).mp hS with ⟨_, _, _, hk, rfl⟩
          exact (D.hpO_path _).1.2.2.2.1 _ (List.getElem_mem hk)
        · simp only [List.mem_append] at hS
          rcases hS with (hT | hX) | hB
          · rcases (mem_cbSlice_iff _ v).mp hT with ⟨_, _, _, hk, rfl⟩
            exact (D.hpO_path _).1.2.2.2.1 _ (List.getElem_mem hk)
          · exact (hX1_p _).2 v hX
          · rcases (mem_cbSlice_iff _ v).mp hB with ⟨_, _, _, hk, rfl⟩
            exact (D.hpO_path _).1.2.2.2.1 _ (List.getElem_mem hk)
        · simp only [List.mem_append] at hS
          rcases hS with (hT | hX) | hB
          · rcases (mem_cbSlice_iff _ v).mp hT with ⟨_, _, _, hk, rfl⟩
            exact (D.hpO_path _).1.2.2.2.1 _ (List.getElem_mem hk)
          · exact (hX2_p _).2 v hX
          · rcases (mem_cbSlice_iff _ v).mp hB with ⟨_, _, _, hk, rfl⟩
            exact (D.hpO_path _).1.2.2.2.1 _ (List.getElem_mem hk)
      · simp at hS
  -- Edge adjacency between branch sets for every edge of `crossedGrid c (2 * p)`!
  exact ⟨hbranch_conn, hbranch_lt⟩

end

end Wall

end MinorDecomp
