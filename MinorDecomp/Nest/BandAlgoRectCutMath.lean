module

public import MinorDecomp.Nest.BandAlgoRectRefineMath
public import MinorDecomp.Nest.BandAlgoCropMath
public import MinorDecomp.Surface.PasteMaps
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Deterministic Boundary Cycle, Path Trace, and Rectangle Cut (P2 Math)

This file provides the pure deterministic constructions and correctness theorems for the second
half of Piece 2 of the word-RAM program of Lemma 10.7 (`lem:band-step`):

1. **Deterministic boundary cycle corner search and extended `rimFold` (`findRimCornersDet`,
   `rimFold_spec_ext`):** computes corners satisfying `NodeMap.IsRimCorners` via `surfScan` /
   `surfChain`, and extends `NodeMap.rimFold_spec` with `t0`, `t2`, `SameEdge`, simplicity of the
   new boundary cycle face, and edge-disjointness of the boundary cycle face from old flags.
2. **Deterministic cylindrical boundary cycle rendition and refined boundary cycle map
   (`stripTracedMapDet`):** an explicit form of the existential `stripTracedRim_exists`
   (`StripRect.lean`), as the composition of `NodeMap.rimFold`, `refineOrdCellsDet`, and
   `NodeMap.rimFold`.
3. **Deterministic path tracing (`tracePathDet`, `tracePathDet_spec`):** traces a path `P`
   (such as `rails 1` or `rails (m - 2)`) through a `TracedMap` using node-mask, edge-to-cell,
   and cell-chord lookups, matching `tracePathInTracedMap` (`StripRect.lean`).
4. **Deterministic rectangle boundary cycle and peel (`rectBoundaryCycleDet`,
   `rectInteriorSeedDet`, `alignCycleBySideDet`, `rectPeelMapDet`, `rectKeptCellsDet`):** builds
   `Γ_rect` from the outer boundary cycle arcs and traced paths, seeds the
   interior side at `M_rim.t2 (faceStep^[i1] r_rim)`, peels `M_rim` via `concretePeelMap`, and
   relabels back to the host graph, matching `RetainedRectData` (`StripRect.lean`).
-/

namespace MinorDecomp

/-! ## 1. Pure Deterministic Definitions -/

@[expose] public section

/-- Computable key sequence around the face of `x` (definitionally equal to `surfKey M x ω`). -/
def surfKeyDet (M : NodeMap) (x : Fin M.F) (ω : List ℕ) (t : ℕ) : ℕ :=
  surfDictKey ω (labCode (M.lab (M.faceStep^[t] x)))

/-- Scan `0 .. rem - 1` from `t` for the first step where `SurfFound (surfKeyDet M x ω) ω.length L`
holds, returning the corresponding corner flag list via `surfChain`. -/
def findRimCornersDirAux (M : NodeMap) (x : Fin M.F) (ω : List ℕ) (L : ℕ) :
    ℕ → ℕ → Option (List ℕ)
  | 0, _ => none
  | rem + 1, t =>
    let κ := surfKeyDet M x ω
    let st := surfScan κ (t + 1)
    if κ t = ω.length ∧ st.best (ω.length - 1) ≠ 0 ∧ t + 1 < st.best (ω.length - 1) + L then
      some ((surfChain st.par (st.ends (ω.length - 1)) (ω.length - 1)).map fun p =>
        (M.faceStep^[p] x).1)
    else
      findRimCornersDirAux M x ω L rem (t + 1)

/-- Search one face-orbit direction from `x` for `2 * facePeriodDet M.toMap x` steps. -/
def findRimCornersDir (M : NodeMap) (x : Fin M.F) (ω : List ℕ) : Option (List ℕ) :=
  let L := facePeriodDet M.toMap x
  findRimCornersDirAux M x ω L (2 * L) 0

/-- Pure deterministic corner search matching `pcCorners`: try `f₀`, else `M.t0 f₀`. -/
def findRimCornersDet (M : NodeMap) (f₀ : Fin M.F) (ω : List ℕ) : List ℕ :=
  match findRimCornersDir M f₀ ω with
  | some cs => cs
  | none => (findRimCornersDir M (M.t0 f₀) ω).getD []

/-- Relabel a `NodeMap` by applying `embV` to every `some u` label. -/
def relabelNodeMap (M : NodeMap) (embV : ℕ → ℕ) : NodeMap where
  toMap := M.toMap
  lab := fun z => (M.lab z).map embV

/-- Pure deterministic refined map for a disk rendition `R_sub` after adding a boundary cycle
with corners `cs₁` and a dummy 0-terminal center cell on `M₁.t2 ⟨R_sub.map.F + 2, _⟩`. -/
def stripTracedMapDet (R_sub : Rendition) (cs₁ : List ℕ) : NodeMap :=
  let M₁ := R_sub.map.rimFold cs₁
  if h : R_sub.map.F + 2 < M₁.F then
    let f_dummy := (M₁.t2 ⟨R_sub.map.F + 2, h⟩).1
    refineOrdCellsDet M₁ ({ ports := [], verts := [], edges := [], face := f_dummy } :: R_sub.cells) 0
  else M₁

/-- Pure deterministic path tracer: filters `P.verts` to map nodes using `isNode`, then looks up
each consecutive segment's chord flag via `edgeCell` and `chordOf`. Returns `(Φ, nds)`. -/
def tracePathDet (P : Path) (isNode : ℕ → Bool) (edgeCell : ℕ → ℕ)
    (chordOf : ℕ → ℕ → ℕ → ℕ) : List ℕ × List ℕ :=
  let nodeIdxs := (List.range P.verts.length).filter fun idx => isNode (P.verts.getD idx 0)
  let nds := nodeIdxs.map fun idx => P.verts.getD idx 0
  let Φ := (List.range (nodeIdxs.length - 1)).map fun k =>
    let a := nodeIdxs.getD k 0
    let b := nodeIdxs.getD (k + 1) 0
    chordOf (edgeCell (P.edges.getD a 0)) (P.verts.getD a 0) (P.verts.getD b 0)
  (Φ, nds)

/-- Pure deterministic rectangle boundary cycle `Γ_rect` in `M_rim`, built from the top boundary
cycle arc `i1 .. iR`, right path trace `ΦR`, bottom boundary cycle arc `lenX + jR .. lenX + j1`, and
left path trace `ΦL`. -/
def rectBoundaryCycleDet (M_rim : NodeMap) (r_rim : Fin M_rim.F)
    (lenX i1 iR jR j1 : ℕ) (ΦR ΦL : List (Fin M_rim.F)) : List (Fin M_rim.F) :=
  let rimX := (List.range (iR - i1)).map fun d => M_rim.faceStep^[i1 + d] r_rim
  let rimY := (List.range (j1 - jR)).map fun d => M_rim.faceStep^[lenX + jR + d] r_rim
  rimX ++ ΦR ++ rimY ++ ΦL

/-- Pure deterministic interior side seed `M_rim.t2 (M_rim.faceStep^[i1] r_rim)` for peeling
`M_rim` along `Γ_rect`. -/
def rectInteriorSeedDet (M_rim : NodeMap) (r_rim : Fin M_rim.F) (i1 : ℕ) : Fin M_rim.F :=
  M_rim.t2 (M_rim.faceStep^[i1] r_rim)

/-- Computable alignment of a cycle `C` toward the side marked `1` in `side`. -/
def alignCycleBySideDet (M : Map) (C : List (Fin M.F)) (side : List ℕ) : List (Fin M.F) :=
  C.map fun c => if side.getD c.1 0 = 1 then c else M.t2 c

/-- Pure deterministic peeled rectangle map `M_rect`: aligns `Γ_rect` using `side`, peels
`M_rim` via `concretePeelMap`, and lifts vertex labels back via `embV`. -/
def rectPeelMapDet (M_rim : NodeMap) (Γ_rect : List (Fin M_rim.F))
    (side : List ℕ) (embV : ℕ → ℕ) : NodeMap :=
  let C' := alignCycleBySideDet M_rim.toMap Γ_rect side
  let kept := keptFlagsBySide M_rim.toMap side
  relabelNodeMap (concretePeelMap M_rim C' kept) embV

/-- Pure deterministic kept rectangle cells: keeps cells whose face lies on `side` (`= 1`),
lifting terminals, vertices, and edges via `(embV, embE)` and remapping cell faces via `otn`. -/
def rectKeptCellsDet (cells : List Cell) (cellFace : ℕ → ℕ) (side otn : List ℕ)
    (embV embE : ℕ → ℕ) : List Cell :=
  ((List.range cells.length).filter fun i => decide (side.getD (cellFace i) 0 = 1)).map fun i =>
    let c := cells.getD i { ports := [], verts := [], edges := [], face := 0 }
    { ports := c.ports.map embV
      verts := c.verts.map embV
      edges := c.edges.map embE
      face := otn.getD (cellFace i) 0 }

end

/-! ## 2. Correctness of `findRimCornersDet` and Extended `rimFold` -/

private theorem findRimCornersDirAux_some {M : NodeMap} {x : Fin M.F} {ω : List ℕ} {L : ℕ}
    {rem t : ℕ} {cs : List ℕ} (h : findRimCornersDirAux M x ω L rem t = some cs) :
    ∃ t', SurfFound (surfKey M x ω) ω.length L t' ∧
      cs = (surfChain (surfScan (surfKey M x ω) (t' + 1)).par
        ((surfScan (surfKey M x ω) (t' + 1)).ends (ω.length - 1)) (ω.length - 1)).map
          fun p => (M.faceStep^[p] x).1 := by
  induction rem generalizing t with
  | zero => simp [findRimCornersDirAux] at h
  | succ rem ih =>
    unfold findRimCornersDirAux at h
    dsimp only at h
    split_ifs at h with hf
    · exact ⟨t, hf, (Option.some.inj h).symm⟩
    · exact ih h

private theorem findRimCornersDirAux_none {M : NodeMap} {x : Fin M.F} {ω : List ℕ} {L : ℕ}
    {rem t : ℕ} (h : findRimCornersDirAux M x ω L rem t = none) :
    ∀ t', t ≤ t' → t' < t + rem → ¬ SurfFound (surfKey M x ω) ω.length L t' := by
  induction rem generalizing t with
  | zero => intro t' h1 h2; wr_omega
  | succ rem ih =>
    unfold findRimCornersDirAux at h
    dsimp only at h
    split_ifs at h with hf
    intro t' h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact hf
    · exact ih h t' (by wr_omega) (by wr_omega)

/-- **Correctness of `findRimCornersDet`:** whenever `ω` (`0 < ω.length`, `ω.Nodup`) appears
around `f₀` in a closed `NodeMap` `M`, `findRimCornersDet M f₀ ω` returns corners satisfying
`M.IsRimCorners f₀ ω`. -/
public theorem findRimCornersDet_isRimCorners {M : NodeMap} (hM : M.IsClosed)
    {f₀ : Fin M.F} {ω : List ℕ} (hnd : ω.Nodup) (hm : 0 < ω.length)
    (happ : M.AppearsAround f₀ ω) :
    M.IsRimCorners f₀ ω (findRimCornersDet M f₀ ω) := by
  have hL₀ : facePeriodDet M.toMap f₀ = M.faceLength f₀ := facePeriodDet_eq hM f₀
  have hL₁ : facePeriodDet M.toMap (M.t0 f₀) = M.faceLength (M.t0 f₀) := facePeriodDet_eq hM (M.t0 f₀)
  unfold findRimCornersDet
  cases h0 : findRimCornersDir M f₀ ω with
  | some cs =>
    dsimp only
    unfold findRimCornersDir at h0
    rw [hL₀] at h0
    obtain ⟨t', hsf, rfl⟩ := findRimCornersDirAux_some h0
    exact isRimCorners_of_surfFound hM (M.toMap.sameFace_refl f₀) hnd hm hsf
  | none =>
    dsimp only
    unfold findRimCornersDir at h0
    rw [hL₀] at h0
    have hno0 := findRimCornersDirAux_none h0
    obtain ⟨x, hx, t, ht, hsf⟩ := surfFound_of_appearsAround hM hnd hm happ
    rcases hx with rfl | rfl
    · exact absurd hsf (hno0 t (Nat.zero_le _) (by wr_omega))
    · cases h1 : findRimCornersDir M (M.t0 f₀) ω with
      | some cs =>
        dsimp only [Option.getD_some]
        unfold findRimCornersDir at h1
        rw [hL₁] at h1
        obtain ⟨t', hsf', rfl⟩ := findRimCornersDirAux_some h1
        exact isRimCorners_of_surfFound hM (M.toMap.sameFace_t0 f₀) hnd hm hsf'
      | none =>
        unfold findRimCornersDir at h1
        rw [hL₁] at h1
        exact absurd hsf (findRimCornersDirAux_none h1 t (Nat.zero_le _) (by wr_omega))

/-- The search from `t₀` returns the corners of the first position from `t₀` on where the terminals
are found, when that position comes before `t₀ + rem`. -/
private theorem findRimCornersDirAux_first {M : NodeMap} {x : Fin M.F} {ω : List ℕ} {L : ℕ} :
    ∀ (rem t₀ t : ℕ), t₀ ≤ t → t < t₀ + rem → SurfFound (surfKey M x ω) ω.length L t →
      (∀ t', t₀ ≤ t' → t' < t → ¬ SurfFound (surfKey M x ω) ω.length L t') →
      findRimCornersDirAux M x ω L rem t₀ = some (surfFoundCorners M x ω t) := by
  intro rem
  induction rem with
  | zero => intro t₀ t h1 h2; wr_omega
  | succ rem ih =>
    intro t₀ t h1 h2 hf hbefore
    unfold findRimCornersDirAux
    dsimp only
    split_ifs with hc
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · rfl
      · exact absurd hc (hbefore t₀ le_rfl hlt)
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact absurd hf hc
      · exact ih (t₀ + 1) t hlt (by wr_omega) hf fun t' h1' h2' => hbefore t' (by wr_omega) h2'

/-- The search from `t₀` returns nothing when the terminals are found at no position from `t₀` to
`t₀ + rem`. -/
private theorem findRimCornersDirAux_eq_none {M : NodeMap} {x : Fin M.F} {ω : List ℕ} {L : ℕ} :
    ∀ (rem t₀ : ℕ), (∀ t', t₀ ≤ t' → t' < t₀ + rem → ¬ SurfFound (surfKey M x ω) ω.length L t') →
      findRimCornersDirAux M x ω L rem t₀ = none := by
  intro rem
  induction rem with
  | zero => intro t₀ _; rfl
  | succ rem ih =>
    intro t₀ hno
    unfold findRimCornersDirAux
    dsimp only
    split_ifs with hc
    · exact absurd hc (hno t₀ le_rfl (by wr_omega))
    · exact ih (t₀ + 1) fun t' h1 h2 => hno t' (by wr_omega) (by wr_omega)

/-- **The corners of the first match are those of `findRimCornersDet`**: the corners that
`pcCorners` writes (`NodeMap.IsFirstRimCorners`) are `findRimCornersDet M f₀ ω`. Both search the
face of `f₀` first, and the face of `τ₀ f₀` when the first search finds nothing. -/
public theorem NodeMap.IsFirstRimCorners.eq_findRimCornersDet {M : NodeMap} (hM : M.IsClosed)
    {f₀ : Fin M.F} {ω csL : List ℕ} (h : M.IsFirstRimCorners f₀ ω csL) :
    csL = findRimCornersDet M f₀ ω := by
  have hL₀ : facePeriodDet M.toMap f₀ = M.faceLength f₀ := facePeriodDet_eq hM f₀
  have hL₁ : facePeriodDet M.toMap (M.t0 f₀) = M.faceLength (M.t0 f₀) :=
    facePeriodDet_eq hM (M.t0 f₀)
  unfold findRimCornersDet findRimCornersDir
  dsimp only
  rcases h with ⟨t, ht, hf, hfirst, rfl⟩ | ⟨hnone, t, ht, hf, hfirst, rfl⟩
  · rw [hL₀, findRimCornersDirAux_first _ 0 t (Nat.zero_le _) (by wr_omega) hf
      fun t' _ h => hfirst t' h]
  · rw [hL₀, findRimCornersDirAux_eq_none _ 0 fun t' _ h => hnone t' (by wr_omega), hL₁,
      findRimCornersDirAux_first _ 0 t (Nat.zero_le _) (by wr_omega) hf fun t' _ h => hfirst t' h]
    rfl

private theorem addEdgeN_F_le (M : NodeMap) (e : ℕ × ℕ) : M.F ≤ (M.addEdgeN e).F := by
  unfold NodeMap.addEdgeN
  split_ifs
  · show M.F ≤ M.F + 4; wr_omega
  · exact le_rfl

private theorem foldl_addEdgeN_F_le (M : NodeMap) (es : List (ℕ × ℕ)) :
    M.F ≤ (es.foldl NodeMap.addEdgeN M).F := by
  induction es generalizing M with
  | nil => exact le_rfl
  | cons e es ih => exact le_trans (addEdgeN_F_le M e) (ih (M.addEdgeN e))

private theorem foldl_addEdgeN_t0N_t2N (M : NodeMap) (es : List (ℕ × ℕ)) :
    (∀ z < M.F, (es.foldl NodeMap.addEdgeN M).t0N z = M.t0N z ∧
      (es.foldl NodeMap.addEdgeN M).t2N z = M.t2N z) ∧
    (∀ z, M.F ≤ z → z < (es.foldl NodeMap.addEdgeN M).F →
      M.F ≤ (es.foldl NodeMap.addEdgeN M).t0N z ∧
      M.F ≤ (es.foldl NodeMap.addEdgeN M).t2N z) := by
  have hgen : ∀ (K : NodeMap) (fs : List (ℕ × ℕ)),
      M.F ≤ K.F →
      (∀ z < M.F, K.t0N z = M.t0N z ∧ K.t2N z = M.t2N z) →
      (∀ z, M.F ≤ z → z < K.F → M.F ≤ K.t0N z ∧ M.F ≤ K.t2N z) →
      (∀ z < M.F, (fs.foldl NodeMap.addEdgeN K).t0N z = M.t0N z ∧
        (fs.foldl NodeMap.addEdgeN K).t2N z = M.t2N z) ∧
      (∀ z, M.F ≤ z → z < (fs.foldl NodeMap.addEdgeN K).F →
        M.F ≤ (fs.foldl NodeMap.addEdgeN K).t0N z ∧
        M.F ≤ (fs.foldl NodeMap.addEdgeN K).t2N z) := by
    intro K fs
    induction fs generalizing K with
    | nil => intro _ h1 h2; exact ⟨h1, h2⟩
    | cons e fs ih =>
      intro hMK h1 h2
      let K₁ := K.addEdgeN e
      have hKK₁ : K.F ≤ K₁.F := addEdgeN_F_le K e
      apply ih K₁ (le_trans hMK hKK₁)
      · intro z hz
        unfold K₁ NodeMap.addEdgeN
        split_ifs with h
        · change (K.toMap.addEdge ⟨e.1, h.1⟩ ⟨e.2, h.2⟩).t0N z = _ ∧
            (K.toMap.addEdge ⟨e.1, h.1⟩ ⟨e.2, h.2⟩).t2N z = _
          rw [surf_addEdge_t0N, surf_addEdge_t2N, ite_eq_left (by wr_omega), ite_eq_left (by wr_omega)]
          exact h1 z hz
        · exact h1 z hz
      · intro z hz1 hz2
        unfold K₁ NodeMap.addEdgeN at hz2 ⊢
        split_ifs at hz2 ⊢ with h
        · change M.F ≤ (K.toMap.addEdge ⟨e.1, h.1⟩ ⟨e.2, h.2⟩).t0N z ∧
            M.F ≤ (K.toMap.addEdge ⟨e.1, h.1⟩ ⟨e.2, h.2⟩).t2N z
          rw [surf_addEdge_t0N, surf_addEdge_t2N]
          by_cases hzK : z < K.F
          · rw [ite_eq_left hzK, ite_eq_left hzK]; exact h2 z hz1 hzK
          · simp only [hzK, ite_false]
            have hlt4 : z < K.F + 4 := hz2
            split_ifs <;> wr_omega
        · exact h2 z hz1 hz2
  exact hgen M es le_rfl (fun _ _ => ⟨rfl, rfl⟩) (fun _ h1 h2 => by wr_omega)

private theorem foldl_addEdgeN_not_sameEdge_new_old (M : NodeMap) (es : List (ℕ × ℕ))
    (z : Fin M.F) (w : Fin (es.foldl NodeMap.addEdgeN M).F) (hw : M.F ≤ w.1) :
    ¬ (es.foldl NodeMap.addEdgeN M).SameEdge w
      ⟨z.1, Nat.lt_of_lt_of_le z.2 (foldl_addEdgeN_F_le M es)⟩ := by
  let M' := es.foldl NodeMap.addEdgeN M
  obtain ⟨hold, hnew⟩ := foldl_addEdgeN_t0N_t2N M es
  have hpres : ∀ a b : Fin M'.F, M'.SameEdge a b → (M.F ≤ a.1 ↔ M.F ≤ b.1) := by
    intro a b hab
    have heqv := Map.sameEdge_iff_eqvGen.mp hab
    clear hab
    induction heqv with
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel a b hr =>
      rcases hr with rfl | rfl
      · constructor
        · intro ha
          have h1 := (hnew a.1 ha a.2).1
          rw [Map.t0N_val M'.toMap a] at h1; exact h1
        · intro hb
          by_contra ha
          have h1 := (hold a.1 (by wr_omega)).1
          rw [Map.t0N_val M'.toMap a, Map.t0N_val M.toMap ⟨a.1, by wr_omega⟩] at h1
          have := (M.t0 ⟨a.1, by wr_omega⟩).2; wr_omega
      · constructor
        · intro ha
          have h1 := (hnew a.1 ha a.2).2
          rw [Map.t2N_val M'.toMap a] at h1; exact h1
        · intro hb
          by_contra ha
          have h1 := (hold a.1 (by wr_omega)).2
          rw [Map.t2N_val M'.toMap a, Map.t2N_val M.toMap ⟨a.1, by wr_omega⟩] at h1
          have := (M.t2 ⟨a.1, by wr_omega⟩).2; wr_omega
  intro hse
  have hle := (hpres w ⟨z.1, Nat.lt_of_lt_of_le z.2 (foldl_addEdgeN_F_le M es)⟩ hse).mp hw
  dsimp only at hle
  have hzlt := z.2
  wr_omega

private theorem rimFace_isSimpleFace {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    {ω : List ℕ} (h4 : 4 ≤ ω.length) (hnd : ω.Nodup)
    (hfl : M.faceLength f = ω.length)
    (hlab : ∀ i : Fin ω.length, M.lab (M.faceStep^[i.1] f) = some ω[i]) :
    M.IsSimpleFace f := by
  have hdist : ∀ i j : Fin ω.length, i ≠ j →
      ¬ M.SameVertex (M.faceStep^[i.1] f) (M.faceStep^[j.1] f) := by
    intro i j hij hsv
    have h1 := hM.lab_eq_of_sameVertex hsv
    rw [hlab i, hlab j, Option.some.injEq] at h1
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1))
  refine ⟨fun z hzf hzt2 => ?_, fun i j hij => by
    by_contra hne
    exact hdist ⟨i.1, hfl ▸ i.2⟩ ⟨j.1, hfl ▸ j.2⟩ (fun e => hne (Fin.ext (Fin.mk.inj e))) hij⟩
  have hcorner : ∀ w : Fin M.F, M.SameFace f w →
      ∃ i : Fin (M.faceLength f), w = M.faceStep^[i.1] f ∨ w = M.t1 (M.faceStep^[i.1] f) := by
    intro w hwf
    rcases hM.1.corner_orbit_split hwf with ⟨ho1, _⟩ | ⟨_, ho2⟩
    · obtain ⟨j, hj, rfl⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit ho1
      exact ⟨⟨j, hj⟩, Or.inl rfl⟩
    · obtain ⟨j, hj, hjeq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit ho2
      exact ⟨⟨j, hj⟩, Or.inr (hM.1.t1_injective (by rw [hM.1.t1_t1]; exact hjeq.symm))⟩
  obtain ⟨i, hi⟩ := hcorner z hzf
  obtain ⟨j, hj⟩ := hcorner (M.t2 z) hzt2
  have hvi : M.SameVertex (M.faceStep^[i.1] f) z :=
    hi.elim (fun h => h ▸ M.toMap.sameVertex_refl _) (fun h => h ▸ M.toMap.sameVertex_t1 _)
  have hvj : M.SameVertex (M.faceStep^[j.1] f) (M.t2 z) :=
    hj.elim (fun h => h ▸ M.toMap.sameVertex_refl _) (fun h => h ▸ M.toMap.sameVertex_t1 _)
  have hij : i = j := by
    by_contra hne
    exact hdist ⟨i.1, hfl ▸ i.2⟩ ⟨j.1, hfl ▸ j.2⟩
      (fun e => hne (Fin.ext (Fin.mk.inj e))) (hvi.trans ((M.toMap.sameVertex_t2 z).trans hvj.symm))
  subst hij
  let w := M.faceStep^[i.1] f
  have ht2_eq : M.t2 w = M.t1 w := by
    rcases hi with h1 | h1 <;> rcases hj with h2 | h2
    · exact absurd (h2.trans h1.symm) (hM.1.t2_ne z)
    · rw [h1] at h2; exact h2
    · have := congrArg M.t2 h2; rw [hM.1.t2_t2, h1] at this; exact this.symm
    · exact absurd (h2.trans h1.symm) (hM.1.t2_ne z)
  let L := M.faceLength f
  have hLpos : 0 < L := by wr_omega
  have hnext_sv : M.SameVertex (M.t0 w) (M.faceStep^[(i.1 + 1) % L] f) := by
    have h1 : M.t1 (M.t0 w) = M.faceStep^[(i.1 + 1) % L] f := by
      dsimp only [w]
      rw [show M.t1 (M.t0 (M.faceStep^[i.1] f)) = M.faceStep^[i.1 + 1] f from
        (Function.iterate_succ_apply' M.faceStep i.1 f).symm]
      exact (M.toMap.faceStep_iterate_mod_faceLength f (i.1 + 1)).symm
    rw [← h1]; exact M.toMap.sameVertex_t1 _
  have hprev_sv : M.SameVertex (M.t0 (M.t1 w)) (M.faceStep^[(i.1 + L - 1) % L] f) := by
    have h1 : M.faceStep (M.faceStep^[(i.1 + L - 1) % L] f) = w := by
      rw [← Function.iterate_succ_apply' M.faceStep, ← M.toMap.faceStep_iterate_mod_faceLength f]
      dsimp only [w]
      have hmod : ((i.1 + L - 1) % L + 1) % L = i.1 := by
        rw [Nat.mod_add_mod, show i.1 + L - 1 + 1 = i.1 + L by wr_omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      simpa [Nat.succ_eq_add_one, L] using congrArg (fun n => M.faceStep^[n] f) hmod
    have h2 := congrArg (fun x => M.t0 (M.t1 x)) h1
    simp only [Map.faceStep, hM.1.t1_t1, hM.1.t0_t0] at h2
    rw [h2]; exact M.toMap.sameVertex_refl _
  have hsv_opp : M.SameVertex (M.faceStep^[(i.1 + 1) % L] f) (M.faceStep^[(i.1 + L - 1) % L] f) := by
    refine hnext_sv.symm.trans ?_
    have hcomm : M.t0 (M.t1 w) = M.t2 (M.t0 w) := by rw [← ht2_eq, hM.1.t0_t2]
    exact (M.toMap.sameVertex_t2 (M.t0 w)).trans (hcomm.symm ▸ hprev_sv)
  have hne_idx : (⟨(i.1 + 1) % L, by rw [← hfl]; exact Nat.mod_lt _ hLpos⟩ : Fin ω.length) ≠
      ⟨(i.1 + L - 1) % L, by rw [← hfl]; exact Nat.mod_lt _ hLpos⟩ := by
    intro h
    have hv := congrArg Fin.val h; dsimp only at hv
    have hi_lt := i.2
    by_cases h1 : i.1 = 0
    · rw [h1] at hv
      simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < L by wr_omega),
        Nat.mod_eq_of_lt (show L - 1 < L by wr_omega)] at hv; wr_omega
    · by_cases h2 : i.1 + 1 = L
      · rw [h2, Nat.mod_self] at hv
        have : (i.1 + L - 1) % L = L - 2 := by
          have : i.1 + L - 1 = (L - 2) + L := by wr_omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        wr_omega
      · rw [Nat.mod_eq_of_lt (by wr_omega : i.1 + 1 < L)] at hv
        have : (i.1 + L - 1) % L = i.1 - 1 := by
          have : i.1 + L - 1 = (i.1 - 1) + L := by wr_omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        wr_omega
  exact hdist _ _ hne_idx hsv_opp

/-- Every corner flag along the newly carved boundary cycle face of `M.rimFold cs` has index
`M.F + 4 * j + 2`. -/
private theorem rimFold_rimFace_val {M : NodeMap} {cs : List ℕ}
    (h4 : 4 ≤ cs.length) (hcs_lt : ∀ i < cs.length, cs.getD i 0 < M.F)
    (hcs_inj : ∀ i j, i < cs.length → j < cs.length → cs.getD i 0 = cs.getD j 0 → i = j)
    (h0_ne : M.t1N (cs.getD 0 0) ≠ cs.getD 1 0)
    {f' : Fin (M.rimFold cs).F} (hf' : f'.1 = M.F + 2) :
    ∀ j < cs.length, ((M.rimFold cs).faceStep^[j] f').1 = M.F + 4 * j + 2 := by
  let m := cs.length
  let Mk (k : ℕ) : NodeMap := ((rimChords M.F cs).take k).foldl NodeMap.addEdgeN M
  have hinv : ∀ k ≤ m,
      (Mk k).F = M.F + 4 * k ∧
      (∀ r, r < k → (Mk k).t0N (M.F + 4 * r + 2) = M.F + 4 * r + 3) ∧
      (∀ r, r + 1 < k →
        (Mk k).t1N (M.F + 4 * r + 3) = M.F + 4 * (r + 1) + 2 ∧
        (∀ z < (Mk k).F, (Mk k).t1N z = M.F + 4 * r + 3 → z = M.F + 4 * (r + 1) + 2)) ∧
      (0 < k → k < m →
        (Mk k).t1N (cs.getD k 0) = M.F + 4 * (k - 1) + 3 ∧
        (∀ z < (Mk k).F, (Mk k).t1N z = M.F + 4 * (k - 1) + 3 → z = cs.getD k 0)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by simp [Mk], fun _ h => by wr_omega, fun _ h => by wr_omega, fun h => by wr_omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨hFk, ht0_k, ht1_old, ht1_top⟩ := ih (by wr_omega)
      have hstep : Mk (k + 1) = (Mk k).addEdgeN
          (cs.getD k 0, if k + 1 < m then cs.getD (k + 1) 0 else M.F + 2) :=
        NodeMap.foldl_rimChords_take_succ M cs (by wr_omega)
      have hxk : cs.getD k 0 < (Mk k).F := by have := hcs_lt k (by wr_omega); wr_omega
      have hyk : (if k + 1 < m then cs.getD (k + 1) 0 else M.F + 2) < (Mk k).F := by
        split_ifs with hlt
        · have := hcs_lt (k + 1) (by wr_omega); wr_omega
        · dsimp only [m] at *; rw [hFk]; wr_omega
      let x : Fin (Mk k).F := ⟨cs.getD k 0, hxk⟩
      let y : Fin (Mk k).F := ⟨if k + 1 < m then cs.getD (k + 1) 0 else M.F + 2, hyk⟩
      have hMk1 : Mk (k + 1) = (Mk k).addEdge x y := by
        rw [hstep]; exact NodeMap.addEdgeN_eq (Mk k) x y rfl rfl
      have hFk1 : (Mk (k + 1)).F = M.F + 4 * (k + 1) := by
        rw [hMk1]; show (Mk k).F + 4 = _; wr_omega
      have hx_ltM : x.1 < M.F := hcs_lt k (by wr_omega)
      have hy_le : y.1 < M.F ∨ y.1 = M.F + 2 := by
        dsimp only [y]; split_ifs with hlt
        · exact Or.inl (hcs_lt (k + 1) (by wr_omega))
        · exact Or.inr rfl
      have hne_xy : x.1 ≠ y.1 := by
        dsimp only [x, y]; split_ifs with hlt
        · intro h; have := hcs_inj k (k + 1) (by wr_omega) (by wr_omega) h; wr_omega
        · have hx' := hcs_lt k (by wr_omega); wr_omega
      have htx_ne_old : ∀ r, r + 1 < k → ((Mk k).t1 x).1 ≠ M.F + 4 * r + 3 := by
        intro r hr h
        rw [← Map.t1N_val] at h
        have := (ht1_old r hr).2 x.1 x.2 h
        wr_omega
      have hty_ne_old : ∀ r, r + 1 < k → ((Mk k).t1 y).1 ≠ M.F + 4 * r + 3 := by
        intro r hr h
        rw [← Map.t1N_val] at h
        have := (ht1_old r hr).2 y.1 y.2 h
        rcases hy_le with h' | h' <;> wr_omega
      have htx_top : 0 < k → ((Mk k).t1 x).1 = M.F + 4 * (k - 1) + 3 := by
        intro hk0
        rw [← Map.t1N_val]; exact (ht1_top hk0 (by wr_omega)).1
      have hty_ne_top : 0 < k → ((Mk k).t1 y).1 ≠ M.F + 4 * (k - 1) + 3 := by
        intro hk0 h
        rw [← Map.t1N_val] at h
        have := (ht1_top hk0 (by wr_omega)).2 y.1 y.2 h
        exact hne_xy this.symm
      refine ⟨hFk1, ?_, ?_, ?_⟩
      · intro r hr
        rw [hMk1]; change ((Mk k).toMap.addEdge x y).t0N _ = _
        rw [surf_addEdge_t0N]
        by_cases hrk : r < k
        · rw [ite_eq_left (by wr_omega)]; exact ht0_k r hrk
        · have hr_eq : r = k := by wr_omega
          subst hr_eq; rw [hFk]; simp
      · intro r hr
        rw [hMk1]
        by_cases hr_old : r + 1 < k
        · constructor
          · change ((Mk k).toMap.addEdge x y).t1N _ = _
            rw [surf_addEdge_t1N, ite_eq_left (by wr_omega)]
            have h1 : M.F + 4 * r + 3 ≠ x.1 := by wr_omega
            have h2 : M.F + 4 * r + 3 ≠ ((Mk k).t1 x).1 := Ne.symm (htx_ne_old r hr_old)
            have h3 : M.F + 4 * r + 3 ≠ y.1 := by rcases hy_le with h' | h' <;> wr_omega
            have h4 : M.F + 4 * r + 3 ≠ ((Mk k).t1 y).1 := Ne.symm (hty_ne_old r hr_old)
            simp only [h1, h2, h3, h4, ite_false]
            exact (ht1_old r hr_old).1
          · intro z hz ht1z
            change ((Mk k).toMap.addEdge x y).t1N z = _ at ht1z
            rw [surf_addEdge_t1N] at ht1z
            by_cases hzK : z < (Mk k).F
            · rw [ite_eq_left hzK] at ht1z
              split_ifs at ht1z
              · wr_omega
              · wr_omega
              · wr_omega
              · wr_omega
              · exact (ht1_old r hr_old).2 z hzK ht1z
            · rw [ite_eq_right hzK] at ht1z
              split_ifs at ht1z
              · wr_omega
              · exact absurd ht1z (hty_ne_old r hr_old)
              · exact absurd ht1z (htx_ne_old r hr_old)
              · rcases hy_le with h' | h' <;> wr_omega
        · have hr_eq : r = k - 1 := by wr_omega
          have hk0 : 0 < k := by wr_omega
          have htx_val : ((Mk k).t1 x).1 = M.F + 4 * r + 3 := by rw [htx_top hk0, hr_eq]
          constructor
          · change ((Mk k).toMap.addEdge x y).t1N _ = _
            rw [surf_addEdge_t1N, ite_eq_left (by wr_omega)]
            have h1 : M.F + 4 * r + 3 ≠ x.1 := by wr_omega
            rw [ite_eq_right h1, ite_eq_left htx_val.symm, hFk]; wr_omega
          · intro z hz ht1z
            change ((Mk k).toMap.addEdge x y).t1N z = _ at ht1z
            rw [surf_addEdge_t1N] at ht1z
            by_cases hzK : z < (Mk k).F
            · rw [ite_eq_left hzK] at ht1z
              have hne_z_x : z ≠ x.1 := by intro h; rw [ite_eq_left h] at ht1z; wr_omega
              rw [ite_eq_right hne_z_x] at ht1z
              split_ifs at ht1z
              · wr_omega
              · wr_omega
              · wr_omega
              · have := (ht1_top hk0 (by wr_omega)).2 z hzK (by rw [← hr_eq]; exact ht1z)
                exact absurd this hne_z_x
            · rw [ite_eq_right hzK] at ht1z
              have hty_ne : ((Mk k).t1 y).1 ≠ M.F + 4 * r + 3 := by rw [hr_eq]; exact hty_ne_top hk0
              split_ifs at ht1z with h0 h1 h2 h3
              · wr_omega
              · exact absurd ht1z hty_ne
              · wr_omega
              · rcases hy_le with h' | h' <;> wr_omega
      · intro _ hk1m
        rw [hMk1]
        have hy_eq : y.1 = cs.getD (k + 1) 0 := by dsimp only [y]; rw [ite_eq_left hk1m]
        have htx_ne_y : ((Mk k).t1 x).1 ≠ y.1 := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · rw [← Map.t1N_val, hy_eq]; exact h0_ne
          · rw [htx_top hk0, hy_eq]; have := hcs_lt (k + 1) hk1m; wr_omega
        constructor
        · change ((Mk k).toMap.addEdge x y).t1N _ = _
          rw [surf_addEdge_t1N, ite_eq_left (by wr_omega)]
          rw [← hy_eq, ite_eq_right hne_xy.symm, ite_eq_right htx_ne_y.symm, ite_eq_left rfl, hFk]; wr_omega
        · intro z hz ht1z
          change ((Mk k).toMap.addEdge x y).t1N z = _ at ht1z
          rw [surf_addEdge_t1N] at ht1z
          by_cases hzK : z < (Mk k).F
          · rw [ite_eq_left hzK] at ht1z
            split_ifs at ht1z
            · wr_omega
            · wr_omega
            · rwa [← hy_eq]
            · wr_omega
            · have hlt := ((Mk k).t1 ⟨z, hzK⟩).2
              rw [← Map.t1N_val] at hlt
              change (Mk k).t1N z < (Mk k).F at hlt
              rw [hFk] at hlt; wr_omega
          · rw [ite_eq_right hzK] at ht1z
            split_ifs at ht1z
            · wr_omega
            · have := ((Mk k).t1 y).2; wr_omega
            · have := ((Mk k).t1 x).2; wr_omega
            · rcases hy_le with h' | h' <;> wr_omega
  have hMk_m : Mk m = M.rimFold cs := by
    unfold Mk NodeMap.rimFold
    rw [List.take_of_length_le (by rw [rimChords_length])]
  obtain ⟨hFm, ht0m, ht1m, _⟩ := hinv m le_rfl
  rw [hMk_m] at hFm ht0m ht1m
  intro j hj
  induction j with
  | zero => simpa using hf'
  | succ j ih =>
    have hj_eq := ih (by wr_omega)
    rw [Function.iterate_succ_apply']
    change ((M.rimFold cs).t1 ((M.rimFold cs).t0 ((M.rimFold cs).faceStep^[j] f'))).1 = _
    have hfin : ((M.rimFold cs).t0 ((M.rimFold cs).faceStep^[j] f')).1 = M.F + 4 * j + 3 := by
      rw [← Map.t0N_val, hj_eq]; exact ht0m j (by wr_omega)
    rw [← Map.t1N_val, hfin]; exact (ht1m j (by wr_omega)).1

/-- **Extended deterministic `rimFold` specification:** given any corners `cs` satisfying
`M.IsRimCorners f₀ ω cs` (`4 ≤ ω.length`, `ω.Nodup`), `M.rimFold cs` preserves validity, Euler
characteristic, orientability, nodes, labels, `t0`, `t2`, `SameEdge`, `SameVertex`, and all faces
other than `f₀`, and creates a simple boundary cycle face `f'` at `f'.1 = M.F + 2` carrying `ω` in
order whose edges are disjoint from all old flags. -/
public theorem rimFold_spec_ext {M : NodeMap} (hM : M.IsValid) {f₀ : Fin M.F} {ω cs : List ℕ}
    (h4 : 4 ≤ ω.length) (hnd : ω.Nodup) (hrc : M.IsRimCorners f₀ ω cs) :
    (M.rimFold cs).F = M.F + 4 * ω.length ∧
    ∃ (emb : Fin M.F ↪ Fin (M.rimFold cs).F) (f' : Fin (M.rimFold cs).F),
      (∀ z, (emb z).1 = z.1) ∧ f'.1 = M.F + 2 ∧
      (M.rimFold cs).IsValid ∧ (M.rimFold cs).eulerChar = M.eulerChar ∧
      ((M.rimFold cs).IsOrientable ↔ M.IsOrientable) ∧
      (∀ v, (M.rimFold cs).IsNode v ↔ M.IsNode v) ∧
      (∀ z, (M.rimFold cs).lab (emb z) = M.lab z) ∧
      (∀ z, (M.rimFold cs).t0 (emb z) = emb (M.t0 z)) ∧
      (∀ z, (M.rimFold cs).t2 (emb z) = emb (M.t2 z)) ∧
      (∀ a b, (M.rimFold cs).SameEdge (emb a) (emb b) ↔ M.SameEdge a b) ∧
      (∀ a b, (M.rimFold cs).SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
      (∀ z, ¬ M.SameFace f₀ z →
        (M.rimFold cs).faceStep (emb z) = emb (M.faceStep z) ∧
        (M.rimFold cs).faceLength (emb z) = M.faceLength z ∧
        (∀ w, (M.rimFold cs).SameFace (emb z) (emb w) ↔ M.SameFace z w) ∧
        (∀ ω', M.AppearsAround z ω' → (M.rimFold cs).AppearsAround (emb z) ω')) ∧
      (M.rimFold cs).faceLength f' = ω.length ∧
      (∀ i : Fin ω.length, (M.rimFold cs).lab ((M.rimFold cs).faceStep^[i.1] f') = some ω[i]) ∧
      (M.rimFold cs).IsSimpleFace f' ∧
      (∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ (M.rimFold cs).SameFace f' (emb z)) ∧
      (∀ k, k < ω.length → ∀ z : Fin M.F,
        ¬ (M.rimFold cs).SameEdge ((M.rimFold cs).faceStep^[k] f') (emb z)) := by
  obtain ⟨f₂, idx, hsf2, hidx0, hidx_mono, hidx_lt, hidx_lab, hcs⟩ := hrc
  obtain ⟨hF, emb, f', hemb, hf', hval, hchi, hori, hnode, hlab, hsv, hunt, hfl, hrim_lab, hoff⟩ :=
    NodeMap.rimFold_spec hM h4 hnd hsf2 (hidx0 (by wr_omega)) hidx_mono hidx_lt hidx_lab hcs
  have hFle : M.F ≤ (M.rimFold cs).F := by wr_omega
  obtain ⟨hold_t, _⟩ := foldl_addEdgeN_t0N_t2N M (rimChords M.F cs)
  have hemb_eq : ∀ z : Fin M.F, emb z = ⟨z.1, Nat.lt_of_lt_of_le z.2 hFle⟩ := fun z => Fin.ext (hemb z)
  have ht0 : ∀ z : Fin M.F, (M.rimFold cs).t0 (emb z) = emb (M.t0 z) := fun z => by
    apply Fin.ext
    have h1 : (M.rimFold cs).t0N z.1 = M.t0N z.1 := (hold_t z.1 z.2).1
    rw [← Map.t0N_val (M.rimFold cs).toMap (emb z), hemb z, h1, Map.t0N_val M.toMap z, hemb (M.t0 z)]
  have ht2 : ∀ z : Fin M.F, (M.rimFold cs).t2 (emb z) = emb (M.t2 z) := fun z => by
    apply Fin.ext
    have h1 : (M.rimFold cs).t2N z.1 = M.t2N z.1 := (hold_t z.1 z.2).2
    rw [← Map.t2N_val (M.rimFold cs).toMap (emb z), hemb z, h1, Map.t2N_val M.toMap z, hemb (M.t2 z)]
  have hse : ∀ a b : Fin M.F, (M.rimFold cs).SameEdge (emb a) (emb b) ↔ M.SameEdge a b := fun a b => by
    rw [Map.sameEdge_iff hval.1, Map.sameEdge_iff hM.1, ht0 a, ht2 a, ht0 (M.t2 a)]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (emb.injective h)
      · exact Or.inr (Or.inl (emb.injective h))
      · exact Or.inr (Or.inr (Or.inl (emb.injective h)))
      · exact Or.inr (Or.inr (Or.inr (emb.injective h)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hsimple : (M.rimFold cs).IsSimpleFace f' := rimFace_isSimpleFace hval h4 hnd hfl hrim_lab
  have hcs_len : cs.length = ω.length := by rw [hcs, List.length_ofFn]
  have hcs_lt : ∀ i < cs.length, cs.getD i 0 < M.F := by
    intro i hi; rw [hcs, List.getD_eq_getElem _ _ (by simp [hcs_len ▸ hi])]; simp
  have hcs_inj : ∀ i j, i < cs.length → j < cs.length → cs.getD i 0 = cs.getD j 0 → i = j := by
    intro i j hi hj heq
    have hi' : i < ω.length := hcs_len ▸ hi
    have hj' : j < ω.length := hcs_len ▸ hj
    rw [hcs, List.getD_eq_getElem _ _ (by simp [hi']), List.getD_eq_getElem _ _ (by simp [hj'])] at heq
    simp only [List.getElem_ofFn] at heq
    have hfin : M.faceStep^[idx ⟨i, hi'⟩] f₂ = M.faceStep^[idx ⟨j, hj'⟩] f₂ := Fin.ext heq
    have hl := (hidx_lab ⟨i, hi'⟩).symm.trans ((congrArg M.lab hfin).trans (hidx_lab ⟨j, hj'⟩))
    exact (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj hl)
  have h0_ne : M.t1N (cs.getD 0 0) ≠ cs.getD 1 0 := by
    intro heq
    have h0_lt : 0 < ω.length := by wr_omega
    have h1_lt : 1 < ω.length := by wr_omega
    have hc0 : cs.getD 0 0 = (M.faceStep^[idx ⟨0, h0_lt⟩] f₂).1 := by
      rw [hcs, List.getD_eq_getElem _ _ (by simp [h0_lt])]; simp
    have hc1 : cs.getD 1 0 = (M.faceStep^[idx ⟨1, h1_lt⟩] f₂).1 := by
      rw [hcs, List.getD_eq_getElem _ _ (by simp [h1_lt])]; simp
    rw [hc0, hc1, Map.t1N_val] at heq
    have hfin : M.t1 (M.faceStep^[idx ⟨0, h0_lt⟩] f₂) = M.faceStep^[idx ⟨1, h1_lt⟩] f₂ := Fin.ext heq
    have hl := hM.lab_eq_of_sameVertex (hfin ▸ M.toMap.sameVertex_t1 _)
    rw [hidx_lab ⟨0, h0_lt⟩, hidx_lab ⟨1, h1_lt⟩, Option.some.injEq] at hl
    have h01 := (List.Nodup.getElem_inj_iff hnd).mp hl
    simp at h01
  have hrim_ge : ∀ k < ω.length, M.F ≤ ((M.rimFold cs).faceStep^[k] f').1 := by
    intro k hk
    have hval_k := rimFold_rimFace_val (hcs_len.symm ▸ h4) hcs_lt hcs_inj h0_ne hf' k (hcs_len.symm ▸ hk)
    rw [hval_k]; wr_omega
  exact ⟨hF, emb, f', hemb, hf', hval, hchi, hori, hnode, hlab, ht0, ht2, hse, hsv, hunt,
    hfl, hrim_lab, hsimple, hoff, fun k hk z => by
      rw [hemb_eq z]
      exact foldl_addEdgeN_not_sameEdge_new_old M (rimChords M.F cs) z _ (hrim_ge k hk)⟩

/-! ## 3. Deterministic Path Tracing (`tracePathDet`) -/

/-- **Correctness of `tracePathDet`:** given a valid `TracedMap S R`, a simple path `P` in `S`
avoiding `R.center` with map-node endpoints, and concrete lookup functions `isNode`, `edgeCell`,
and `chordOf`, `tracePathDet P isNode edgeCell chordOf` produces `(Φ, nds)` satisfying every
condition of `tracePathInTracedMap` (`StripRect.lean`). -/
public theorem tracePathDet_spec {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_len : 2 ≤ P.verts.length)
    (hfirst_node : R.map.IsNode P.first) (hlast_node : R.map.IsNode P.last)
    (hno_center : ∀ e ∈ P.edges, e ∉ (R.cells[R.center]'hCyl.1).edges)
    {isNode : ℕ → Bool} (hisNode : ∀ v < S.graph.n, isNode v = true ↔ R.map.IsNode v)
    {edgeCell : ℕ → ℕ} (hedgeCell : ∀ e < S.graph.m,
      ∃ h : edgeCell e < R.cells.length, e ∈ (R.cells[edgeCell e]'h).edges)
    {chordOf : ℕ → ℕ → ℕ → ℕ}
    (hchordOf : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (u v : ℕ),
      u ∈ R.cells[i].ports → v ∈ R.cells[i].ports → u ≠ v →
      chordOf i.1 u v = ((T.cellData i hi).chord u v).1) :
    let res := tracePathDet P isNode edgeCell chordOf
    let Φ := res.1
    let nds := res.2
    ∃ (_hΦ_pos : 0 < Φ.length) (hnds_len : nds.length = Φ.length + 1),
      nds.Nodup ∧
      nds.head? = some P.first ∧
      nds.getLast? = some P.last ∧
      (∀ v, v ∈ nds ↔ v ∈ P.verts ∧ R.map.IsNode v) ∧
      (∀ k : Fin Φ.length,
        ∃ hΦk : Φ[k] < T.map.F,
          T.map.lab ⟨Φ[k], hΦk⟩ = some (nds[k.1]'(by wr_omega)) ∧
          T.map.lab (T.map.t0 ⟨Φ[k], hΦk⟩) = some (nds[k.1 + 1]'(by wr_omega)) ∧
          ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
            (∃ e ∈ P.edges, e ∈ R.cells[i].edges) ∧
            nds[k.1]'(by wr_omega) ∈ R.cells[i].ports ∧
            nds[k.1 + 1]'(by wr_omega) ∈ R.cells[i].ports ∧
            (⟨Φ[k], hΦk⟩ : Fin T.map.F) =
              (T.cellData i hi).chord (nds[k.1]'(by wr_omega)) (nds[k.1 + 1]'(by wr_omega))) := by
  intro res Φ nds
  let nodeIdxs : List ℕ := (List.range P.verts.length).filter fun idx => isNode (P.verts.getD idx 0)
  have hmem_idx : ∀ idx, idx ∈ nodeIdxs ↔ ∃ h : idx < P.verts.length, R.map.IsNode P.verts[idx] := by
    intro idx
    simp only [nodeIdxs, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hlt, hn⟩
      rw [List.getD_eq_getElem _ _ hlt] at hn
      exact ⟨hlt, (hisNode _ (hP.2.2.2.1 _ (List.getElem_mem hlt))).mp hn⟩
    · rintro ⟨hlt, hn⟩
      refine ⟨hlt, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt]
      exact (hisNode _ (hP.2.2.2.1 _ (List.getElem_mem hlt))).mpr hn
  have hpw_idx : nodeIdxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hnd_idx : nodeIdxs.Nodup := (List.nodup_range).filter _
  have hsorted : ∀ a b : Fin nodeIdxs.length, a < b → nodeIdxs[a] < nodeIdxs[b] := fun a b hab =>
    List.pairwise_iff_getElem.mp hpw_idx a.1 b.1 a.2 b.2 hab
  have hlt_idx : ∀ a : Fin nodeIdxs.length, nodeIdxs[a] < P.verts.length := fun a =>
    ((hmem_idx nodeIdxs[a]).mp (List.getElem_mem a.2)).1
  have h0_mem : 0 ∈ nodeIdxs := (hmem_idx 0).mpr ⟨by wr_omega, by
    have : P.verts[0]'(by wr_omega) = P.first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
    rwa [this]⟩
  have hlast_mem : P.verts.length - 1 ∈ nodeIdxs := (hmem_idx _).mpr ⟨by wr_omega, by
    have : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by wr_omega)]; rfl
    rwa [this]⟩
  have hlen_ge2 : 2 ≤ nodeIdxs.length := by
    obtain ⟨i0, hi0, h0⟩ := List.mem_iff_getElem.mp h0_mem
    obtain ⟨il, hil, hl⟩ := List.mem_iff_getElem.mp hlast_mem
    have hne : i0 ≠ il := fun h => by subst h; wr_omega
    wr_omega
  have hhead_idx : nodeIdxs[0]'(by wr_omega) = 0 := by
    obtain ⟨j, hj, h0⟩ := List.mem_iff_getElem.mp h0_mem
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact h0
    · have hlt := hsorted ⟨0, by wr_omega⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr hpos)
      simp only [Fin.getElem_fin] at hlt; wr_omega
  have hlast_idx : nodeIdxs[nodeIdxs.length - 1]'(by wr_omega) = P.verts.length - 1 := by
    obtain ⟨j, hj, hl⟩ := List.mem_iff_getElem.mp hlast_mem
    have hle : j ≤ nodeIdxs.length - 1 := by wr_omega
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hl
    · have h1 := hsorted ⟨j, hj⟩ ⟨nodeIdxs.length - 1, by wr_omega⟩ (Fin.mk_lt_mk.mpr hlt)
      have h2 := hlt_idx ⟨nodeIdxs.length - 1, by wr_omega⟩
      simp only [Fin.getElem_fin] at h1 h2; wr_omega
  have hΦ_len : Φ.length = nodeIdxs.length - 1 := by simp [Φ, res, tracePathDet, nodeIdxs]
  have hnds_len : nds.length = nodeIdxs.length := by simp [nds, res, tracePathDet, nodeIdxs]
  have hnds_get : ∀ (k : ℕ) (hk : k < nodeIdxs.length),
      nds[k]'(by wr_omega) = P.verts[nodeIdxs[k]'hk]'(hlt_idx ⟨k, hk⟩) := by
    intro k hk
    simp only [nds, res, tracePathDet, nodeIdxs, List.getElem_map]
    exact List.getD_eq_getElem _ _ (hlt_idx ⟨k, hk⟩)
  have hnds_nd : nds.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    rw [hnds_get a.1 (by wr_omega), hnds_get b.1 (by wr_omega)] at hab
    have hidx := (List.Nodup.getElem_inj_iff hP.2.1).mp hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_idx).mp hidx)
  have hnds_hd : nds.head? = some P.first := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega : 0 < nds.length),
      hnds_get 0 (by wr_omega)]
    simp only [hhead_idx]
    unfold Path.first
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have hnds_last : nds.getLast? = some P.last := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega : nds.length - 1 < nds.length)]
    have h1 := hnds_get (nodeIdxs.length - 1) (by wr_omega)
    have h2 : nds[nds.length - 1]'(by wr_omega) = nds[nodeIdxs.length - 1]'(by wr_omega) := by
      congr 1; wr_omega
    rw [h2, h1]
    simp only [hlast_idx]
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have hnds_iff : ∀ v, v ∈ nds ↔ v ∈ P.verts ∧ R.map.IsNode v := by
    intro v
    constructor
    · intro hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [hnds_get k (by wr_omega)]
      exact ⟨List.getElem_mem _, ((hmem_idx _).mp (List.getElem_mem (by wr_omega))).2⟩
    · rintro ⟨hvP, hvN⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hvP
      have hm : idx ∈ nodeIdxs := (hmem_idx idx).mpr ⟨hidx, hvN⟩
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hm
      have hget := hnds_get k hk
      simp only [hk_eq] at hget
      rw [← hget]
      exact List.getElem_mem _
  refine ⟨by wr_omega, by wr_omega, hnds_nd, hnds_hd, hnds_last, hnds_iff, ?_⟩
  intro k
  have hk_lt : k.1 < nodeIdxs.length - 1 := by wr_omega
  let a := nodeIdxs[k.1]'(by wr_omega)
  let b := nodeIdxs[k.1 + 1]'(by wr_omega)
  have hab_lt : a < b := hsorted ⟨k.1, by wr_omega⟩ ⟨k.1 + 1, by wr_omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have ha_lt : a < P.verts.length := hlt_idx ⟨k.1, by wr_omega⟩
  have hb_lt : b < P.verts.length := hlt_idx ⟨k.1 + 1, by wr_omega⟩
  have hea_lt : a < P.edges.length := by have := hP.2.2.1; wr_omega
  obtain ⟨he_lt, _, hJa⟩ := hP.2.2.2.2 ⟨a, hea_lt⟩
  obtain ⟨hi_lt, hi_mem⟩ := hedgeCell (P.edges[a]'hea_lt) he_lt
  let i : Fin R.cells.length := ⟨edgeCell (P.edges[a]'hea_lt), hi_lt⟩
  have hi_ne : i.1 ≠ R.center := fun h => by
    have hfin : i = ⟨R.center, hCyl.1⟩ := Fin.ext h
    have hc_eq : R.cells[i] = R.cells[R.center]'hCyl.1 := congrArg (fun x : Fin R.cells.length => R.cells[x]) hfin
    exact hno_center _ (List.getElem_mem hea_lt) (hc_eq ▸ hi_mem)
  have hall_i : ∀ t (ht : t < P.edges.length), a ≤ t → t < b → P.edges[t]'ht ∈ R.cells[i].edges := by
    intro t ht hta htb
    induction t with
    | zero =>
      have ha0 : a = 0 := by wr_omega
      have hpe : P.edges[0]'ht = P.edges[a]'hea_lt := by congr 1; exact ha0.symm
      rw [hpe]; exact hi_mem
    | succ t ih =>
      rcases Nat.eq_or_lt_of_le hta with heq | hgt
      · have hpe : P.edges[t + 1]'ht = P.edges[a]'hea_lt := by congr 1; exact heq.symm
        rw [hpe]; exact hi_mem
      · have hprev := ih (by wr_omega) (by wr_omega) (by wr_omega)
        have ht1_lt : t + 1 < P.verts.length := by wr_omega
        have hnot_node : ¬ R.map.IsNode (P.verts[t + 1]'ht1_lt) := by
          intro hn
          have hm : t + 1 ∈ nodeIdxs := (hmem_idx (t + 1)).mpr ⟨ht1_lt, hn⟩
          obtain ⟨c, hc, hgc⟩ := List.mem_iff_getElem.mp hm
          rcases lt_trichotomy c (k.1 + 1) with hlt | rfl | hgt'
          · rcases lt_trichotomy c k.1 with hlt2 | rfl | hgt2
            · have hs := hsorted ⟨c, hc⟩ ⟨k.1, by wr_omega⟩ hlt2
              simp only [Fin.getElem_fin] at hs; dsimp only [a] at hgt; wr_omega
            · dsimp only [a] at hgt; wr_omega
            · wr_omega
          · dsimp only [b] at htb; wr_omega
          · have hs := hsorted ⟨k.1 + 1, by wr_omega⟩ ⟨c, hc⟩ hgt'
            simp only [Fin.getElem_fin] at hs; dsimp only [b] at htb; wr_omega
        obtain ⟨hlt_t1, _, hJ_t1⟩ := hP.2.2.2.2 ⟨t + 1, ht⟩
        obtain ⟨hlt_t, _, hJ_t⟩ := hP.2.2.2.2 ⟨t, by wr_omega⟩
        rw [List.getD_eq_getElem _ _ (by wr_omega : t < P.verts.length),
            List.getD_eq_getElem _ _ ht1_lt] at hJ_t
        rw [List.getD_eq_getElem _ _ ht1_lt,
            List.getD_eq_getElem _ _ (by wr_omega : t + 1 + 1 < P.verts.length)] at hJ_t1
        have hv_in_i : P.verts[t + 1]'ht1_lt ∈ R.cells[i].verts := by
          obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hprev
          rcases hJ_t with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2.symm ▸ hv2
          · exact h1.symm ▸ hv1
        obtain ⟨hj_lt, hj_mem⟩ := hedgeCell (P.edges[t + 1]'ht) hlt_t1
        let j : Fin R.cells.length := ⟨edgeCell (P.edges[t + 1]'ht), hj_lt⟩
        have hv_in_j : P.verts[t + 1]'ht1_lt ∈ R.cells[j].verts := by
          obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem j.2) hj_mem
          rcases hJ_t1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1.symm ▸ hv1
          · exact h2.symm ▸ hv2
        have hij : i = j := by
          by_contra hne
          exact hnot_node (hR.shared_vert_is_node hne hv_in_i hv_in_j)
        have hce : R.cells[i].edges = R.cells[j].edges :=
          congrArg (fun x : Fin R.cells.length => R.cells[x].edges) hij
        rw [hce]; exact hj_mem
  have hva_in : P.verts[a]'ha_lt ∈ R.cells[i].verts := by
    obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hi_mem
    rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ (by wr_omega : a + 1 < P.verts.length)] at hJa
    rcases hJa with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1.symm ▸ hv1
    · exact h2.symm ▸ hv2
  have hvb_in : P.verts[b]'hb_lt ∈ R.cells[i].verts := by
    have heb_lt : b - 1 < P.edges.length := by have := hP.2.2.1; wr_omega
    have hbm := hall_i (b - 1) heb_lt (by wr_omega) (by wr_omega)
    obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hbm
    obtain ⟨_, _, hJb⟩ := hP.2.2.2.2 ⟨b - 1, heb_lt⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega : b - 1 < P.verts.length),
        List.getD_eq_getElem _ _ (by wr_omega : b - 1 + 1 < P.verts.length)] at hJb
    have hidx : P.verts[b - 1 + 1]'(by wr_omega) = P.verts[b]'hb_lt := by congr 1; wr_omega
    rw [hidx] at hJb
    rcases hJb with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2.symm ▸ hv2
    · exact h1.symm ▸ hv1
  have hva_port : P.verts[a]'ha_lt ∈ R.cells[i].ports :=
    hR.node_in_cell_is_port (List.getElem_mem i.2) hva_in ((hmem_idx a).mp (List.getElem_mem _)).2
  have hvb_port : P.verts[b]'hb_lt ∈ R.cells[i].ports :=
    hR.node_in_cell_is_port (List.getElem_mem i.2) hvb_in ((hmem_idx b).mp (List.getElem_mem _)).2
  have hne_ab : P.verts[a]'ha_lt ≠ P.verts[b]'hb_lt := fun heq => by
    have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; wr_omega
  have hΦk_eq : Φ[k] = ((T.cellData i hi_ne).chord (P.verts[a]'ha_lt) (P.verts[b]'hb_lt)).1 := by
    have hstep1 : Φ[k.1]'k.2 = chordOf (edgeCell (P.edges.getD (nodeIdxs.getD k.1 0) 0))
        (P.verts.getD (nodeIdxs.getD k.1 0) 0) (P.verts.getD (nodeIdxs.getD (k.1 + 1) 0) 0) := by
      simp only [Φ, res, tracePathDet, nodeIdxs, List.getElem_map, List.getElem_range]
    change Φ[k.1]'k.2 = _
    rw [hstep1, List.getD_eq_getElem _ _ (by wr_omega : k.1 < nodeIdxs.length),
        List.getD_eq_getElem _ _ (by wr_omega : k.1 + 1 < nodeIdxs.length)]
    change chordOf (edgeCell (P.edges.getD a 0)) (P.verts.getD a 0) (P.verts.getD b 0) = _
    rw [List.getD_eq_getElem _ _ hea_lt, List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt]
    exact hchordOf i hi_ne _ _ hva_port hvb_port hne_ab
  have hΦk_lt : Φ[k] < T.map.F := hΦk_eq ▸ ((T.cellData i hi_ne).chord _ _).2
  have hΦk_fin : (⟨Φ[k], hΦk_lt⟩ : Fin T.map.F) = (T.cellData i hi_ne).chord (P.verts[a]'ha_lt) (P.verts[b]'hb_lt) :=
    Fin.ext hΦk_eq
  have hlab := (T.cellData i hi_ne).chord_lab _ hva_port _ hvb_port hne_ab
  have hnd_k : nds[k.1]'(by wr_omega) = P.verts[a]'ha_lt := hnds_get k.1 (by wr_omega)
  have hnd_k1 : nds[k.1 + 1]'(by wr_omega) = P.verts[b]'hb_lt := hnds_get (k.1 + 1) (by wr_omega)
  refine ⟨hΦk_lt, by rw [hΦk_fin, hnd_k]; exact hlab.1, by rw [hΦk_fin, hnd_k1]; exact hlab.2,
    i, hi_ne, ⟨P.edges[a]'hea_lt, List.getElem_mem hea_lt, hi_mem⟩,
    by rw [hnd_k]; exact hva_port, by rw [hnd_k1]; exact hvb_port,
    by rw [hΦk_fin, hnd_k, hnd_k1]⟩

/-! ## 4. Deterministic Rectangle Peel (`alignCycleBySideDet`) -/

private theorem alignCycleBySideDet_eq {M : Map} {C : List (Fin M.F)} {f_side : Fin M.F}
    {side : List ℕ} (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.SameFaceSide C f_side z) :
    alignCycleBySideDet M C side = M.alignCycleToSide C f_side := by
  unfold alignCycleBySideDet Map.alignCycleToSide
  apply List.map_congr_left
  intro c _
  by_cases hc : M.SameFaceSide C f_side c
  · rw [ite_eq_left ((hside c).mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc ((hside c).mp h)), ite_eq_right hc]

end MinorDecomp
