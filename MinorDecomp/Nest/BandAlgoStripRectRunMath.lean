/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoRectMain
public import MinorDecomp.Nest.BandAlgoGlueRefine
public import MinorDecomp.Nest.BandAlgoLetterHandleDet
public import MinorDecomp.Nest.TracedMap
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Facts on the tables of the rectangle cut (`bandRect…`)

The rectangle of a strip (`letterStripRectDet`) refines the drawing of the strip with a dummy
cell in front, and traces two paths through the refined map. The program computes the same
objects with the procedures of the refined maps of the bands (`bandRefineMap`) and the path tracer
(`rectTraceRail`). These read the refinement with no center cell and the chords from a table.
Here we show that these give the objects of `letterStripRectDet`. Nothing here depends on the
band.

* A dummy cell has no terminals, so the refinement does not change it. Refining with the dummy as
  center or with no center gives the same map, faces and chords (`bandRect_refine_dummy`).
* The tracer reads a path through three functions. Changing them where the trace does not look
  does not change the trace (`bandRect_tracePathDet_congr_fns`, `bandRect_tracePathDet_congr`).
  The trace looks at the chord function only on two distinct terminals of a cell.
* On two distinct terminals of a cell of at most three terminals, the chord table gives the chord
  function, when each chord starts at its first terminal (`bandRect_chordLookup10_eq`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

/-! ## 1. A dummy cell without terminals -/

/-- A fold that does nothing at the entries removed by a filter is the fold over the filter. -/
theorem bandRect_foldl_filter {α β : Type*} (f : β → α → β) (p : α → Bool) :
    ∀ (l : List α) (b : β), (∀ a ∈ l, p a = false → ∀ c, f c a = c) →
      (l.filter p).foldl f b = l.foldl f b
  | [], _, _ => rfl
  | a :: l, b, h => by
    have hl : ∀ a' ∈ l, p a' = false → ∀ c, f c a' = c :=
      fun a' ha' => h a' (List.mem_cons_of_mem a ha')
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.foldl_cons, List.foldl_cons]
      exact bandRect_foldl_filter f p l (f b a) hl
    · rw [List.filter_cons_of_neg hp, List.foldl_cons, h a (List.mem_cons_self ..) (by simpa using hp)]
      exact bandRect_foldl_filter f p l b hl

/-- The base of the flags of a cell does not depend on which cell without two or three terminals is
the center. -/
private theorem bandRect_cellBase_eq (F0 : ℕ) (cells : List Cell) {c : ℕ}
    (hc : (cells.getD c emptyCell).ports.length ≠ 2 ∧ (cells.getD c emptyCell).ports.length ≠ 3)
    (k : ℕ) :
    lcRefineCellBase F0 cells c k =
      (List.range k).foldl (fun acc i =>
        let len := (cells.getD i emptyCell).ports.length
        if len = 2 then acc + 4 else if len = 3 then acc + 12 else acc) F0 := by
  unfold lcRefineCellBase
  refine bandRect_foldl_filter _ _ _ _ fun i _ hi acc => ?_
  have hic : i = c := by simpa using hi
  subst hic
  simp only [hc.1, hc.2, ↓reduceIte]

/-- With a dummy cell `d` without terminals in front, the base of the flags of every cell is the
same whether `d` is the center or no cell is. -/
theorem bandRect_cellBase_dummy (F0 : ℕ) {d : Cell} (hd : d.ports = []) (cells : List Cell)
    (k : ℕ) :
    lcRefineCellBase F0 (d :: cells) (cells.length + 1) k =
      lcRefineCellBase F0 (d :: cells) 0 k := by
  rw [bandRect_cellBase_eq F0 (d :: cells) (c := cells.length + 1) ?_ k,
    bandRect_cellBase_eq F0 (d :: cells) (c := 0) ?_ k]
  · simp [hd]
  · rw [List.getD_eq_default _ _ (by simp)]
    simp [emptyCell]

/-- The cells of a list in their order: all indices pass a filter that removes no index. -/
private theorem bandRect_finRange_map_getElem (l : List Cell) :
    (List.finRange l.length).map (fun i => l[i]) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- A cell without terminals is not refined. -/
theorem bandRect_refineCellDet_noPorts (M : NodeMap) {c : Cell} (hc : c.ports = []) :
    refineCellDet M c = M := by
  have h : ¬ (c.face < M.F ∧ (c.ports.length = 2 ∨ c.ports.length = 3)) := by simp [hc]
  unfold refineCellDet
  simp only [h, ↓reduceDIte]

/-- Dropping the index `0` from the indices of a list of length `n + 1`. -/
private theorem bandRect_filter_ne_zero_map {α : Type*} (n : ℕ) (f : Fin (n + 1) → α) :
    ((List.finRange (n + 1)).filter fun i => decide (i.1 ≠ 0)).map f =
      (List.finRange n).map (f ∘ Fin.succ) := by
  rw [List.finRange_succ, List.filter_cons_of_neg (by simp), List.filter_map]
  have h3 : ((List.finRange n).filter
      ((fun i : Fin (n + 1) => decide (i.1 ≠ 0)) ∘ Fin.succ)) = List.finRange n :=
    List.filter_eq_self.mpr fun i _ => by simp
  rw [h3, List.map_map]

/-- With a dummy cell `d` without terminals in front, refining with `d` as the center or with no
center gives the same map. -/
theorem bandRect_refineOrdCellsDet_dummy (M : NodeMap) {d : Cell} (hd : d.ports = [])
    (cells : List Cell) :
    refineOrdCellsDet M (d :: cells) (cells.length + 1) = refineOrdCellsDet M (d :: cells) 0 := by
  unfold refineOrdCellsDet
  dsimp only
  have h1 : ((List.finRange (d :: cells).length).filter fun i => decide (i.1 ≠ cells.length + 1)) =
      List.finRange (d :: cells).length := by
    refine List.filter_eq_self.mpr fun i _ => ?_
    have := i.2
    simp only [List.length_cons] at this
    simp only [ne_eq, decide_eq_true_eq]
    wr_omega
  have h2 : (((List.finRange (d :: cells).length).filter fun i => decide (i.1 ≠ 0)).map
      fun i => (d :: cells)[i]) = cells := by
    refine (bandRect_filter_ne_zero_map cells.length fun i => (d :: cells)[i]).trans ?_
    have h4 : ((fun i : Fin (cells.length + 1) => (d :: cells)[i]) ∘ Fin.succ) =
        fun i : Fin cells.length => cells[i] := by
      funext i; simp
    rw [h4, bandRect_finRange_map_getElem]
  rw [h1, bandRect_finRange_map_getElem, h2]
  simp only [refineCellsListDet, bandRect_refineCellDet_noPorts M hd]

/-- With a dummy cell `d` without terminals in front, the faces `A` of the refinement are the same
whether `d` is the center or no cell is. -/
theorem bandRect_faceAs_dummy (F0 : ℕ) (M' : NodeMap) {d : Cell} (hd : d.ports = [])
    (cells : List Cell) :
    lcRefineFaceAs F0 M' (d :: cells) (cells.length + 1) = lcRefineFaceAs F0 M' (d :: cells) 0 := by
  unfold lcRefineFaceAs
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < cells.length + 1 := by simpa using hk
  have hk1 : k ≠ cells.length + 1 := by wr_omega
  simp only [hk1, ↓reduceIte, bandRect_cellBase_dummy F0 hd cells k]
  by_cases hk0 : k = 0
  · subst hk0
    simp [lcCellRefMeta, hd]
  · simp only [hk0, ↓reduceIte]

/-- With a dummy cell `d` without terminals in front, the chord table of the refinement is the same
whether `d` is the center or no cell is: the row of a cell without two or three terminals is the row
of a center. -/
theorem bandRect_chordTab_dummy (F0 : ℕ) (M' : NodeMap) {d : Cell} (hd : d.ports = [])
    (cells : List Cell) :
    lcRefineChordTabDet F0 M' (d :: cells) (cells.length + 1) =
      lcRefineChordTabDet F0 M' (d :: cells) 0 := by
  unfold lcRefineChordTabDet
  refine List.flatMap_congr fun k hk => ?_
  have hk' : k < cells.length + 1 := by simpa using hk
  rw [bandRect_cellBase_dummy F0 hd cells k]
  by_cases hk0 : k = 0
  · subst hk0
    simp [lcRefineChordRow, hd]
  · rw [decide_eq_false (by wr_omega : ¬ k = cells.length + 1), decide_eq_false hk0]

/-! ## 2. The chord table of a cell with three terminals

The chord table stores, for a cell with three terminals, the labels at the flags `base + 2`,
`base + 6`, `base + 10` as its terminals. The lookup `chordLookup10` then gives the chord only when
these three labels are the terminals. We get this from the chords themselves: each chord starts at a
flag with the label of its first terminal. -/

/-- The case of `bandRect_tri_labels` where `r` is the one terminal that is not `u` or `v`. -/
private theorem bandRect_tri_case {u v w p q r : ℕ} (hpq : p ≠ q) (hp : p = u ∨ p = v)
    (hq : q = u ∨ q = v) (hru : r ≠ u) (hrv : r ≠ v) (hw : w = r) :
    u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ ∀ a, (a = p ∨ a = q ∨ a = r) → (a = u ∨ a = v ∨ a = w) := by
  subst hw
  exact ⟨by wr_omega, by wr_omega, by wr_omega, fun a ha => by wr_omega⟩

/-- **The three labels of a cell with three terminals are its terminals.** Let `L z` be the label at
flag `z`, and let the chord from `a` to `b` be chosen from the labels `u, v, w` at `base + 2`,
`base + 6`, `base + 10` as `lcCellRefMeta` does. If each chord starts at a flag with label `a`,
then `u, v, w` are distinct and every terminal is one of them.

Two terminals that are not `u` or `v` would both get the chord `base + 7`, whose label cannot be
both. So at most one terminal is not `u` or `v`. Since there are three terminals, `u` and `v` are
two of them, and the chord from the third terminal to `u` is `base + 10`, so `w` is the third
terminal. -/
theorem bandRect_tri_labels (L : ℕ → ℕ) (base : ℕ) {ports : List ℕ} (hlen : ports.length = 3)
    (hnd : ports.Nodup)
    (hlab : ∀ a ∈ ports, ∀ b ∈ ports, a ≠ b →
      L (if a = L (base + 2) then (if b = L (base + 6) then base + 2 else base + 11)
        else if a = L (base + 6) then (if b = L (base + 10) then base + 6 else base + 3)
        else if b = L (base + 2) then base + 10 else base + 7) = a) :
    L (base + 2) ≠ L (base + 6) ∧ L (base + 6) ≠ L (base + 10) ∧ L (base + 10) ≠ L (base + 2) ∧
      ∀ a ∈ ports, a = L (base + 2) ∨ a = L (base + 6) ∨ a = L (base + 10) := by
  obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.mp hlen
  have hpq : p ≠ q := by intro h; subst h; simp at hnd
  have hpr : p ≠ r := by intro h; subst h; simp at hnd
  have hqr : q ≠ r := by intro h; subst h; simp at hnd
  have mp : p ∈ [p, q, r] := by simp
  have mq : q ∈ [p, q, r] := by simp
  have mr : r ∈ [p, q, r] := by simp
  generalize hu : L (base + 2) = u at hlab ⊢
  generalize hv : L (base + 6) = v at hlab ⊢
  generalize hw : L (base + 10) = w at hlab ⊢
  have N1 : ∀ a ∈ [p, q, r], ∀ b ∈ [p, q, r], a ≠ b → a ≠ u → a ≠ v → b ≠ u →
      L (base + 7) = a := by
    intro a ha b hb hab hau hav hbu
    have h := hlab a ha b hb hab
    rwa [ite_eq_right hau, ite_eq_right hav, ite_eq_right hbu] at h
  have N2 : ∀ a ∈ [p, q, r], ∀ b ∈ [p, q, r], a ≠ b → a ≠ u → a ≠ v → b = u → w = a := by
    intro a ha b hb hab hau hav hbu
    have h := hlab a ha b hb hab
    rw [ite_eq_right hau, ite_eq_right hav, ite_eq_left hbu, hw] at h
    exact h
  have K : ∀ a ∈ [p, q, r], ∀ b ∈ [p, q, r], a ≠ b → a ≠ u → a ≠ v → b ≠ u → b ≠ v → False :=
    fun a ha b hb hab hau hav hbu hbv =>
      hab ((N1 a ha b hb hab hau hav hbu).symm.trans (N1 b hb a ha (Ne.symm hab) hbu hbv hau))
  have k1 := K p mp q mq hpq
  have k2 := K p mp r mr hpr
  have k3 := K q mq r mr hqr
  have n1 := N2 p mp q mq hpq
  have n2 := N2 p mp r mr hpr
  have n3 := N2 q mq p mp (Ne.symm hpq)
  have n4 := N2 q mq r mr hqr
  have n5 := N2 r mr p mp (Ne.symm hpr)
  have n6 := N2 r mr q mq (Ne.symm hqr)
  clear N1 N2 K hlab hu hv hw
  suffices h : u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ ∀ a, (a = p ∨ a = q ∨ a = r) → (a = u ∨ a = v ∨ a = w) by
    exact ⟨h.1, h.2.1, h.2.2.1, fun a ha => h.2.2.2 a (by simpa using ha)⟩
  by_cases hp : p = u ∨ p = v <;> by_cases hq : q = u ∨ q = v <;> by_cases hr : r = u ∨ r = v
  · exfalso; clear k1 k2 k3 n1 n2 n3 n4 n5 n6; wr_omega
  · simp only [not_or] at hr
    have hw : w = r := by
      rcases hp with hp | hp
      · exact n5 hr.1 hr.2 hp
      · rcases hq with hq | hq
        · exact n6 hr.1 hr.2 hq
        · exfalso; clear k1 k2 k3 n1 n2 n3 n4 n5 n6; wr_omega
    exact bandRect_tri_case hpq hp hq hr.1 hr.2 hw
  · simp only [not_or] at hq
    have hw : w = q := by
      rcases hp with hp | hp
      · exact n3 hq.1 hq.2 hp
      · rcases hr with hr | hr
        · exact n4 hq.1 hq.2 hr
        · exfalso; clear k1 k2 k3 n1 n2 n3 n4 n5 n6; wr_omega
    obtain ⟨h1, h2, h3, h4⟩ := bandRect_tri_case hpr hp hr hq.1 hq.2 hw
    exact ⟨h1, h2, h3, fun a ha => h4 a (by clear k1 k2 k3 n1 n2 n3 n4 n5 n6 h4; wr_omega)⟩
  · simp only [not_or] at hq hr; exact (k3 hq.1 hq.2 hr.1 hr.2).elim
  · simp only [not_or] at hp
    have hw : w = p := by
      rcases hq with hq | hq
      · exact n1 hp.1 hp.2 hq
      · rcases hr with hr | hr
        · exact n2 hp.1 hp.2 hr
        · exfalso; clear k1 k2 k3 n1 n2 n3 n4 n5 n6; wr_omega
    obtain ⟨h1, h2, h3, h4⟩ := bandRect_tri_case hqr hq hr hp.1 hp.2 hw
    exact ⟨h1, h2, h3, fun a ha => h4 a (by clear k1 k2 k3 n1 n2 n3 n4 n5 n6 h4; wr_omega)⟩
  · simp only [not_or] at hp hr; exact (k2 hp.1 hp.2 hr.1 hr.2).elim
  · simp only [not_or] at hp hq; exact (k1 hp.1 hp.2 hq.1 hq.2).elim
  · simp only [not_or] at hp hq; exact (k1 hp.1 hp.2 hq.1 hq.2).elim

/-- A flag with label `some a` has label code `a + 1`. -/
theorem bandRect_labN_of_lab {M : NodeMap} {z : Fin M.F} {a : ℕ} (h : M.lab z = some a) :
    M.labN z.1 = a + 1 := by
  simp [NodeMap.labN, z.2, h, labCode]

/-- **The chord table gives the chords.** Let `k` be a cell other than the center, with at most
three distinct terminals, and let the chord from each terminal start at a flag with the label of
that terminal. Then on two distinct terminals `a`, `b`, the lookup `chordLookup10` in the chord
table reads the chord `lcRefineChordFn`. For three terminals, the labels it compares with are the
terminals by `bandRect_tri_labels`. -/
theorem bandRect_chordLookup10_eq (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center : ℕ)
    {k : ℕ} (hk : k < cells.length) (hkc : k ≠ center)
    (hnd : (cells.getD k emptyCell).ports.Nodup)
    (hlab : ∀ a ∈ (cells.getD k emptyCell).ports, ∀ b ∈ (cells.getD k emptyCell).ports, a ≠ b →
      M'.labN (lcRefineChordFn F0 M' cells center k a b) = a + 1)
    {a b : ℕ} (ha : a ∈ (cells.getD k emptyCell).ports) (hb : b ∈ (cells.getD k emptyCell).ports)
    (hab : a ≠ b) :
    chordLookup10 (lcRefineChordTabDet F0 M' cells center) k a b =
      lcRefineChordFn F0 M' cells center k a b := by
  refine lcRefineChordTabDet_lookup F0 M' cells center hk hkc (fun _ => ⟨ha, hb, hab⟩)
    (fun h3 => ?_)
  dsimp only
  obtain ⟨t1, t2, t3, t4⟩ := bandRect_tri_labels (fun z => M'.labN z - 1)
    (lcRefineCellBase F0 cells center k) h3 hnd (fun a' ha' b' hb' hab' => by
      have h := hlab a' ha' b' hb' hab'
      simp only [lcRefineChordFn, lcCellRefMeta, h3, (by decide : ¬ ((3 : ℕ) = 2)),
        ↓reduceIte] at h
      wr_omega)
  exact ⟨t1, t2, t3, t4 a ha, t4 b hb, hab⟩

/-! ## 3. Changing the tables the tracer reads

The tracer `tracePathDet` finds the nodes on a path and, for each two nodes in a row, reads the
chord of the cell of the first edge between them. So two tracers give the same result when they
agree on these reads (`bandRect_tracePathDet_congr`). In a rendition, each read is on two
distinct terminals of a cell other than the center (`bandRect_trace_query`): we run the tracer of
`tracePathDet_spec` with a chord function that returns a flag that does not exist on any other
read, and that theorem says that every flag it returns exists. -/

/-- Two tracers that agree on every read give the same result. -/
theorem bandRect_tracePathDet_congr (P : Path) (isNode : ℕ → Bool) (ec₁ ec₂ : ℕ → ℕ)
    (ch₁ ch₂ : ℕ → ℕ → ℕ → ℕ)
    (h : ∀ k, k + 1 < ((List.range P.verts.length).filter
        fun idx => isNode (P.verts.getD idx 0)).length →
      let ns := (List.range P.verts.length).filter fun idx => isNode (P.verts.getD idx 0)
      ch₁ (ec₁ (P.edges.getD (ns.getD k 0) 0)) (P.verts.getD (ns.getD k 0) 0)
          (P.verts.getD (ns.getD (k + 1) 0) 0) =
        ch₂ (ec₂ (P.edges.getD (ns.getD k 0) 0)) (P.verts.getD (ns.getD k 0) 0)
          (P.verts.getD (ns.getD (k + 1) 0) 0)) :
    tracePathDet P isNode ec₁ ch₁ = tracePathDet P isNode ec₂ ch₂ := by
  unfold tracePathDet
  dsimp only
  congr 1
  refine List.map_congr_left fun k hk => ?_
  exact h k (by simp only [List.mem_range] at hk; wr_omega)

/-- **Each read of the tracer is on two distinct terminals of a cell other than the center.** The
hypotheses are those of `tracePathDet_spec`, without the chord function. -/
theorem bandRect_trace_query {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_len : 2 ≤ P.verts.length)
    (hfirst_node : R.map.IsNode P.first) (hlast_node : R.map.IsNode P.last)
    (hno_center : ∀ e ∈ P.edges, e ∉ (R.cells[R.center]'hCyl.1).edges)
    {isNode : ℕ → Bool} (hisNode : ∀ v < S.graph.n, isNode v = true ↔ R.map.IsNode v)
    {edgeCell : ℕ → ℕ} (hedgeCell : ∀ e < S.graph.m,
      ∃ h : edgeCell e < R.cells.length, e ∈ (R.cells[edgeCell e]'h).edges) :
    let ns := (List.range P.verts.length).filter fun idx => isNode (P.verts.getD idx 0)
    ∀ k, k + 1 < ns.length →
      ∃ hc : edgeCell (P.edges.getD (ns.getD k 0) 0) < R.cells.length,
        edgeCell (P.edges.getD (ns.getD k 0) 0) ≠ R.center ∧
        P.verts.getD (ns.getD k 0) 0 ∈ (R.cells[edgeCell (P.edges.getD (ns.getD k 0) 0)]'hc).ports ∧
        P.verts.getD (ns.getD (k + 1) 0) 0 ∈
          (R.cells[edgeCell (P.edges.getD (ns.getD k 0) 0)]'hc).ports ∧
        P.verts.getD (ns.getD k 0) 0 ≠ P.verts.getD (ns.getD (k + 1) 0) 0 := by
  classical
  intro ns k hk
  let good : ℕ → ℕ → ℕ → Prop := fun c u v =>
    ∃ hc : c < R.cells.length, c ≠ R.center ∧ u ∈ (R.cells[c]'hc).ports ∧
      v ∈ (R.cells[c]'hc).ports ∧ u ≠ v
  let chordOf : ℕ → ℕ → ℕ → ℕ := fun c u v =>
    if h : good c u v then ((T.cellData ⟨c, h.1⟩ h.2.1).chord u v).1 else T.map.F
  have hchordOf : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (u v : ℕ),
      u ∈ R.cells[i].ports → v ∈ R.cells[i].ports → u ≠ v →
      chordOf i.1 u v = ((T.cellData i hi).chord u v).1 := by
    intro i hi u v hu hv huv
    have hg : good i.1 u v := ⟨i.2, hi, hu, hv, huv⟩
    simp only [chordOf, hg, ↓reduceDIte]
  obtain ⟨hpos, hnl, hnd, hhd, hlast, hiff, hΦ⟩ :=
    tracePathDet_spec T hR hCyl hP hP_len hfirst_node hlast_node hno_center hisNode hedgeCell
      hchordOf
  have hlen : (tracePathDet P isNode edgeCell chordOf).1.length = ns.length - 1 := by
    simp [tracePathDet, ns]
  obtain ⟨hlt, -⟩ := hΦ ⟨k, by wr_omega⟩
  have hget : (tracePathDet P isNode edgeCell chordOf).1[k]'(by wr_omega) =
      chordOf (edgeCell (P.edges.getD (ns.getD k 0) 0)) (P.verts.getD (ns.getD k 0) 0)
        (P.verts.getD (ns.getD (k + 1) 0) 0) := by
    simp [tracePathDet, ns]
  simp only [Fin.getElem_fin] at hlt
  rw [hget] at hlt
  by_contra hne
  have hng : ¬ good (edgeCell (P.edges.getD (ns.getD k 0) 0)) (P.verts.getD (ns.getD k 0) 0)
      (P.verts.getD (ns.getD (k + 1) 0) 0) := hne
  simp only [chordOf, hng, ↓reduceDIte] at hlt
  exact lt_irrefl _ hlt

end

end MinorDecomp
