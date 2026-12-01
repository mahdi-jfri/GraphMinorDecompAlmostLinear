module

public import MinorDecomp.Wall.Strip
public import MinorDecomp.Wall.MeshIntervals
public import MinorDecomp.Nest.Lemma103
import MinorDecomp.Wall.CrossesClique
import MinorDecomp.Planar.Statement
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate

/-!
# Orthogonal planar transactions, meshes, and crossed grids (`[GSW, Lemma 7.1]`, Lemma 10.6)

This file provides the shared geometric infrastructure for **Lemma 10.6** ("Disjoint rural strips",
`\label{lem:strip-cuts}`, Section 10) and **`[GSW, Lemma 7.1]`**
(`lemma:findflattransaction`, `arXiv:2504.02532v1`):

* `pathSlice`: contiguous subpath `P[lo..hi]` of a `Path`.
* `IsOrthogonalTransactionPath`, `IsOrthogonalPlanarTransaction`: a planar transaction `T` with end
  segments `X, Y` where each path splits at a strictly interior vertex `v_m ∈ I_0 \ C_0` into two
  radial paths orthogonal to every cycle of a nest `C : Fin s → Cycle` (Section 10).
* `OrthTransData`: oriented paths `pO : Fin w → Path` (`x_i ∈ X` to `y_i ∈ Y`), their `2w`
  pairwise vertex-disjoint truncated orthogonal radial paths `truncX, truncY`, exact contact
  intervals `xLo, xHi, yLo, yHi` on every cycle, and consistent cyclic contact intervals
  `ringCyc, rot, cLo, cHi` around every cycle `C 0, …, C (s - 1)` via
  `TracedMap.lemma_10_3_part2_order`.
* `OrthTransData.toMesh`: builds a valid `(w_sub × 2p)`-mesh `M` in `S.graph` from any strictly
  monotone subsequence `f : Fin w_sub → Fin w` and `p` outer cycles `C (r₀ + 1), …, C (r₀ + p)`,
  such that every vertex of `pO (f k)` inside `CI_{r₀}` is a middle vertex on `M.vert k`.
* `OrthTransData.crossedGrid_minor` and `OrthTransData.not_crossedGrid_blocks`: given `c` disjoint
  crossed seam pairs inside `CI_{r₀}` separated by `c + 1` vertical columns, constructs a minor
  model of `crossedGrid c (2 * p)` in `S.graph` and derives a contradiction against
  `¬ (completeGraph p).HasMinor S.graph` via `kt_from_crosses`.
-/

namespace MinorDecomp

namespace Wall

/-! ## Contiguous path slices -/

@[expose] public section

/-- Contiguous subpath `P[lo..hi]` (`lo ≤ hi < P.verts.length`) of a `Path`. -/
def pathSlice (P : Path) (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < P.verts.length) : Path where
  verts := List.ofFn fun k : Fin (hi - lo + 1) => P.verts[lo + k.1]'(by omega)
  edges := List.ofFn fun k : Fin (hi - lo) => P.edges.getD (lo + k.1) 0

/-- A proper `S`-path `P` is orthogonal to a nest `C : Fin s → Cycle` with its middle strictly
inward of `C 0` (Section 10) if some vertex `P.verts[m] ∉ C 0` splits
`P` into two orthogonal radial paths `P[0..m]` and `(P[m..end]).reverse`. -/
def IsOrthogonalTransactionPath {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) (P : Path) : Prop :=
  ∃ (m : ℕ) (hm : m < P.verts.length),
    P.verts[m]'hm ∉ (C ⟨0, hs⟩).verts ∧
    T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C
      (pathSlice P 0 m (Nat.zero_le m) hm) ∧
    T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C
      (pathSlice P m (P.verts.length - 1) (by omega) (by omega)).reverse

/-- A planar transaction `P` with end segments `X, Y` in `S` whose paths are all orthogonal to the
nest `C` with their middles strictly inward of `C 0`. -/
def IsOrthogonalPlanarTransaction {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Transaction) (X Y : List ℕ) : Prop :=
  IsPlanarWithSegments S P X Y ∧
  ∀ p ∈ P.paths, IsOrthogonalTransactionPath T hR arcChoice hs hN p

end

public section

lemma pathSlice_length {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (pathSlice P lo hi hlo hhi).verts.length = hi - lo + 1 := by
  simp [pathSlice]

lemma pathSlice_getElem {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    (k : ℕ) (hk : k < (pathSlice P lo hi hlo hhi).verts.length) :
    (pathSlice P lo hi hlo hhi).verts[k]'hk = P.verts[lo + k]'(by simp [pathSlice] at hk; omega) := by
  simp only [pathSlice, List.getElem_ofFn]

lemma pathSlice_verts_mem {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) (v : ℕ) :
    v ∈ (pathSlice P lo hi hlo hhi).verts ↔
      ∃ k, lo ≤ k ∧ k ≤ hi ∧ ∃ hk : k < P.verts.length, P.verts[k]'hk = v := by
  simp only [pathSlice, List.mem_ofFn]
  constructor
  · rintro ⟨⟨d, hd⟩, rfl⟩
    exact ⟨lo + d, by omega, by omega, by omega, rfl⟩
  · rintro ⟨k, hk1, hk2, hklt, rfl⟩
    refine ⟨⟨k - lo, by omega⟩, ?_⟩
    dsimp only; congr 1; omega

lemma pathSlice_first {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (pathSlice P lo hi hlo hhi).first = P.verts[lo]'(by omega) := by
  have hne : (pathSlice P lo hi hlo hhi).verts ≠ [] :=
    List.ne_nil_of_length_pos (by simp [pathSlice])
  have h0 : ∀ (l : List ℕ) (h : l ≠ []), l.headD 0 = l[0]'(List.length_pos_of_ne_nil h) := by
    intro l h; cases l with | nil => exact (h rfl).elim | cons _ _ => rfl
  unfold Path.first
  rw [h0 _ hne]
  simp [pathSlice]

lemma pathSlice_last {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (pathSlice P lo hi hlo hhi).last = P.verts[hi]'hhi := by
  have hne : (pathSlice P lo hi hlo hhi).verts ≠ [] :=
    List.ne_nil_of_length_pos (by simp [pathSlice])
  have hgl : ∀ (l : List ℕ) (h : l ≠ []), l.getLastD 0 = l[l.length - 1]'(by have := List.length_pos_of_ne_nil h; omega) := by
    intro l h
    induction l with
    | nil => exact (h rfl).elim
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b t' => exact ih (List.cons_ne_nil b t')
  unfold Path.last
  rw [hgl _ hne]
  simp only [pathSlice, List.length_ofFn, List.getElem_ofFn]
  congr 1; omega

lemma pathSlice_isPathIn {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E)
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (pathSlice P lo hi hlo hhi).IsPathIn G V E := by
  refine ⟨List.ne_nil_of_length_pos (by simp [pathSlice]), ?_, by simp [pathSlice], ?_, ?_⟩
  · rw [pathSlice, List.nodup_ofFn]
    intro a b hab
    have := (hP.2.1.getElem_inj_iff).mp hab
    exact Fin.ext (by omega)
  · intro v hv
    rcases (pathSlice_verts_mem hlo hhi v).mp hv with ⟨k, _, _, hk, rfl⟩
    exact hP.2.2.2.1 _ (List.getElem_mem hk)
  · intro ⟨d, hd⟩
    have hd' : d < hi - lo := by simpa [pathSlice] using hd
    have he_lt : lo + d < P.edges.length := by have := hP.2.2.1; omega
    obtain ⟨hm, heE, hjoin⟩ := hP.2.2.2.2 ⟨lo + d, he_lt⟩
    have hedge_eq : (pathSlice P lo hi hlo hhi).edges[d]'hd = P.edges[lo + d]'he_lt := by
      simp only [pathSlice, List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ he_lt
    refine ⟨hedge_eq ▸ hm, hedge_eq ▸ heE, ?_⟩
    have hge : G.edge ⟨(pathSlice P lo hi hlo hhi).edges[d]'hd, hedge_eq ▸ hm⟩ =
        G.edge ⟨P.edges[lo + d]'he_lt, hm⟩ := by congr 1; exact Fin.ext hedge_eq
    change Joins (G.edge ⟨(pathSlice P lo hi hlo hhi).edges[d]'hd, hedge_eq ▸ hm⟩) _ _
    rw [hge]
    rw [List.getD_eq_getElem _ _ (by simp [pathSlice]; omega),
        List.getD_eq_getElem _ _ (by simp [pathSlice]; omega)]
    rw [List.getD_eq_getElem _ _ (by omega : lo + d < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : lo + d + 1 < P.verts.length)] at hjoin
    simp only [pathSlice, List.getElem_ofFn]
    have h1 : lo + (d + 1) = lo + d + 1 := by omega
    have hj' : Joins (G.edge ⟨P.edges[lo + d]'he_lt, hm⟩) (P.verts[lo + d]'(by omega)) (P.verts[lo + d + 1]'(by omega)) := hjoin
    simpa only [h1] using hj'

lemma pathSlice_inner_subset {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    {v : ℕ} (hv : v ∈ (pathSlice P lo hi hlo hhi).inner) : v ∈ P.inner := by
  unfold Path.inner at hv ⊢
  rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
  rw [List.length_dropLast, List.length_tail, pathSlice_length] at hk
  rw [List.getElem_dropLast, List.getElem_tail, pathSlice_getElem]
  rw [List.mem_iff_getElem]
  refine ⟨lo + k, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
  rw [List.getElem_dropLast, List.getElem_tail]
  congr 1

end

/-! ## Private helpers on paths, cycles, and connected sets -/

private lemma path_verts_zero_eq {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  have h0 : ∀ (l : List ℕ) (h : l ≠ []), l[0]'(List.length_pos_of_ne_nil h) = l.headD 0 := by
    intro l h; cases l with | nil => exact (h rfl).elim | cons _ _ => rfl
  exact h0 P.verts hne

private lemma path_verts_last_eq {P : Path} (hne : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = P.last := by
  have hgl : ∀ (l : List ℕ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a t ih =>
      intro _
      cases t with
      | nil => rfl
      | cons b t' => exact ih (List.cons_ne_nil b t')
  unfold Path.last
  rw [hgl P.verts hne, List.getLast_eq_getElem]

private lemma path_isSimplePath {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) : IsSimplePath G.adj P.verts := by
  refine ⟨hP.1, hP.2.1, fun i hi => ?_⟩
  have he : i < P.edges.length := by have := hP.2.2.1; omega
  obtain ⟨hm, _, hjoin⟩ := hP.2.2.2.2 ⟨i, he⟩
  rw [List.getD_eq_getElem _ _ (by omega : i < P.verts.length),
      List.getD_eq_getElem _ _ hi] at hjoin
  have hne : P.verts[i]'(by omega) ≠ P.verts[i + 1]'hi := fun h => by
    have := (hP.2.1.getElem_inj_iff).mp h; omega
  exact ⟨hne, G.edge ⟨P.edges[i]'he, hm⟩, List.getElem_mem hm, hjoin⟩

private lemma isOrthogonalTransactionPath_reverse {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Path} (hPp : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hO : IsOrthogonalTransactionPath T hR arcChoice hs hN P) :
    IsOrthogonalTransactionPath T hR arcChoice hs hN P.reverse := by
  rcases hO with ⟨m, hm, hm_notC, hX, hY⟩
  have hlen : P.reverse.verts.length = P.verts.length := List.length_reverse
  let m' := P.verts.length - 1 - m
  have hm' : m' < P.reverse.verts.length := by omega
  have hEq1 : pathSlice P.reverse 0 m' (Nat.zero_le m') hm' =
      (pathSlice P m (P.verts.length - 1) (by omega) (by omega)).reverse := by
    have hv : (pathSlice P.reverse 0 m' (Nat.zero_le m') hm').verts =
        ((pathSlice P m (P.verts.length - 1) (by omega) (by omega)).reverse).verts := by
      refine List.ext_getElem (by simp [pathSlice, Path.reverse]; omega) fun i hi1 hi2 => ?_
      simp only [pathSlice, Path.reverse, List.length_ofFn, List.length_reverse] at hi1 hi2
      simp only [pathSlice, Path.reverse, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
      congr 1; omega
    have he : (pathSlice P.reverse 0 m' (Nat.zero_le m') hm').edges =
        ((pathSlice P m (P.verts.length - 1) (by omega) (by omega)).reverse).edges := by
      refine List.ext_getElem (by simp [pathSlice, Path.reverse]; omega) fun i hi1 hi2 => ?_
      have hpe : P.edges.length + 1 = P.verts.length := hPp.2.2.1
      simp only [pathSlice, Path.reverse, List.length_ofFn, List.length_reverse] at hi1 hi2
      simp only [pathSlice, Path.reverse, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_reverse]
      congr 1; omega
    cases a : pathSlice P.reverse 0 m' (Nat.zero_le m') hm'
    cases b : (pathSlice P m (P.verts.length - 1) (by omega) (by omega)).reverse
    simp only [a, b] at hv he
    exact congrArg₂ Path.mk hv he
  have hEq2 : (pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).reverse =
      pathSlice P 0 m (Nat.zero_le m) hm := by
    have hv : ((pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).reverse).verts =
        (pathSlice P 0 m (Nat.zero_le m) hm).verts := by
      refine List.ext_getElem (by simp [pathSlice, Path.reverse]; omega) fun i hi1 hi2 => ?_
      have hlen1 : (pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).verts.length = m + 1 := by
        rw [pathSlice_length]; simp only [Path.reverse, List.length_reverse, m']; omega
      have hi_lt : i < m + 1 := by simp only [pathSlice_length] at hi2; omega
      have hL : ((pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).reverse).verts[i]'hi1 =
          (pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).verts[
            (pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).verts.length - 1 - i]'(by
            rw [hlen1]; omega) := List.getElem_reverse hi1
      rw [hL, pathSlice_getElem, pathSlice_getElem]
      have hrevP : P.reverse.verts[m' + ((pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).verts.length - 1 - i)]'(by
            rw [hlen1]; simp only [Path.reverse, List.length_reverse]; dsimp only [m']; omega) =
          P.verts[P.verts.length - 1 - (m' + ((pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).verts.length - 1 - i))]'(by
            rw [hlen1]; dsimp only [m']; omega) := List.getElem_reverse _
      rw [hrevP]; congr 1; rw [hlen1]; dsimp only [m']; omega
    have he : ((pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).reverse).edges =
        (pathSlice P 0 m (Nat.zero_le m) hm).edges := by
      refine List.ext_getElem (by simp [pathSlice, Path.reverse]; omega) fun i hi1 hi2 => ?_
      have hpe : P.edges.length + 1 = P.verts.length := hPp.2.2.1
      have hlen1 : (pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).edges.length = m := by
        simp only [pathSlice, Path.reverse, List.length_ofFn, List.length_reverse, m']; omega
      have hi_lt : i < m := by simp only [pathSlice, List.length_ofFn] at hi2; omega
      have hL : ((pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).reverse).edges[i]'hi1 =
          (pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).edges[
            (pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).edges.length - 1 - i]'(by
            rw [hlen1]; omega) := List.getElem_reverse hi1
      rw [hL]
      have hgetL : ∀ (idx : ℕ) (hidx : idx < (pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).edges.length),
          (pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).edges[idx]'hidx =
            P.edges.reverse.getD (m' + idx) 0 := fun idx hidx => by
        simp only [pathSlice, Path.reverse, List.getElem_ofFn]
      have hgetR : (pathSlice P 0 m (Nat.zero_le m) hm).edges[i]'hi2 = P.edges.getD (0 + i) 0 := by
        simp only [pathSlice, List.getElem_ofFn]
      rw [hgetL, hgetR, List.getD_eq_getElem _ _ (by rw [List.length_reverse, hlen1]; dsimp only [m']; omega),
          List.getD_eq_getElem _ _ (by omega), List.getElem_reverse]
      congr 1; rw [hlen1]; dsimp only [m']; omega
    cases a : (pathSlice P.reverse m' (P.reverse.verts.length - 1) (by omega) (by omega)).reverse
    cases b : pathSlice P 0 m (Nat.zero_le m) hm
    simp only [a, b] at hv he
    exact congrArg₂ Path.mk hv he
  refine ⟨m', hm', ?_, hEq1 ▸ hY, hEq2 ▸ hX⟩
  simp only [Path.reverse, List.getElem_reverse]
  have hidx : P.verts.length - 1 - m' = m := by omega
  simpa only [hidx] using hm_notC

private lemma orth_ray_decomp_at {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (X : Path)
    (hX : T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C X)
    (r : Fin s) :
    ∃ a₀ a₁ : ℕ, a₀ ≤ a₁ ∧ a₁ < X.verts.length ∧
      (∀ k : Fin X.verts.length, X.verts[k] ∈ (C r).verts ↔ a₀ ≤ k.1 ∧ k.1 ≤ a₁) ∧
      (∀ k : Fin X.edges.length, X.edges[k] ∈ (C r).edges ↔ a₀ ≤ k.1 ∧ k.1 < a₁) ∧
      (∀ k (hk : k < X.verts.length), k ≤ a₀ → X.verts[k]'hk ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
      (∀ k (hk : k < X.verts.length), k < a₀ → X.verts[k]'hk ∉ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
      (∀ k (hk : k < X.verts.length), a₁ ≤ k → X.verts[k]'hk ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
      (∀ k (hk : k < X.verts.length), a₁ < k → X.verts[k]'hk ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) := by
  have hlast_r : X.last ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ r from Nat.zero_le r.1)).1 hX.1.2.2.1
  obtain ⟨a₀, a₁, ha01, ha1lt, hV, hE, hpV, _, hnotI, hsV, _, hnotO, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded r) (hN.avoids_center r)) (hN.separates r)
      (T.trackNodes_fullTrace_subset hR (hN.grounded r) (hN.avoids_center r))
      hX.1.1 hX.1.2.1 hlast_r (hX.2 r)
  exact ⟨a₀, a₁, ha01, ha1lt, hV, hE, fun k _ h => hpV k h, fun k _ h => hnotI k h, hsV, hnotO⟩

private lemma orth_ray_ord_at {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (X : Path)
    (hX : T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C X)
    {r₁ r₂ : Fin s} (hr : r₁ < r₂) {a₀₁ a₁₁ a₀₂ a₁₂ : ℕ}
    (ha01₁ : a₀₁ ≤ a₁₁) (ha1lt₁ : a₁₁ < X.verts.length)
    (ha01₂ : a₀₂ ≤ a₁₂) (ha1lt₂ : a₁₂ < X.verts.length)
    (hV₁ : ∀ k : Fin X.verts.length, X.verts[k] ∈ (C r₁).verts ↔ a₀₁ ≤ k.1 ∧ k.1 ≤ a₁₁)
    (hV₂ : ∀ k : Fin X.verts.length, X.verts[k] ∈ (C r₂).verts ↔ a₀₂ ≤ k.1 ∧ k.1 ≤ a₁₂) :
    a₁₂ < a₀₁ := by
  obtain ⟨b0i, b1i, b0j, b1j, hb01j, hblt, hb01i, hb1lti, hVi, hVj, _, _⟩ :=
    T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN hX hr
  have h1 : a₀₁ = b0i := le_antisymm
    ((hV₁ ⟨b0i, by omega⟩).mp ((hVi ⟨b0i, by omega⟩).mpr ⟨le_rfl, hb01i⟩)).1
    ((hVi ⟨a₀₁, by omega⟩).mp ((hV₁ ⟨a₀₁, by omega⟩).mpr ⟨le_rfl, ha01₁⟩)).1
  have h2 : a₁₂ = b1j := le_antisymm
    ((hVj ⟨a₁₂, ha1lt₂⟩).mp ((hV₂ ⟨a₁₂, ha1lt₂⟩).mpr ⟨ha01₂, le_rfl⟩)).2
    ((hV₂ ⟨b1j, by omega⟩).mp ((hVj ⟨b1j, by omega⟩).mpr ⟨hb01j, le_rfl⟩)).2
  omega

private lemma cycle_adj_rot {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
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
  have hge1 : C.verts[(k % L + rot) % L]'(Nat.mod_lt _ hL) = C.verts[(k + rot) % L]'(Nat.mod_lt _ hL) := by
    congr 1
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

/-! ## Bundled data for an orthogonal planar transaction -/

public section

/-- Bundled structural data for a nonempty orthogonal planar transaction `P` (with `w = P.paths.length`)
on a nest `C : Fin s → Cycle`: oriented paths `pO : Fin w → Path`, truncated disjoint radial paths
`truncX, truncY : Fin w → Path`, contact intervals on every path and every cycle, and consistent
cyclic contact intervals around every cycle `C 0, …, C (s - 1)`. -/
structure OrthTransData {S : Society} {R : Rendition} (T : TracedMap S R)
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
  hys_sub : (List.ofFn ys).reverse.Sublist Y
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
  /-- `2w` pairwise vertex-disjoint truncated orthogonal radial paths on the entire nest
  `C 0..C (s-1)`: `truncX i` goes from `xs i` to `xHi i 0`, `truncY i` goes from `ys i` to
  `yLo i 0`. -/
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
  /-- Consistently oriented cycles `ringCyc r` (`C'_r` or `C'_r.reverse`) and rotated cyclic
  contact intervals `[cLo r q, cHi r q]` for `q : Fin (2 * w)`, where `q < w` is `X`-side of `pO q`
  and `q ≥ w` is `Y`-side of `pO (2w - 1 - q)`. -/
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
      ∃ t, cLo r ⟨2 * w - 1 - i.1, by omega⟩ ≤ t ∧ t ≤ cHi r ⟨2 * w - 1 - i.1, by omega⟩ ∧
        ∃ ht : t < ((ringCyc r).verts.rotate (rot r)).length, ((ringCyc r).verts.rotate (rot r))[t]'ht = v

end

/-! ## Building `OrthTransData` from `IsOrthogonalPlanarTransaction` -/

private lemma reverse_rotate_eq_rotate_reverse {α : Type*} (l : List α) (r : ℕ) :
    (l.rotate r).reverse = l.reverse.rotate (l.length - r % l.length) := by
  by_cases hl : l.length = 0
  · have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this; simp
  · have hpos : 0 < l.length := Nat.pos_of_ne_zero hl
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.length_reverse, List.length_rotate] at hi1 hi2
    rw [List.getElem_reverse, List.getElem_rotate, List.getElem_rotate, List.getElem_reverse]
    congr 1
    simp only [List.length_reverse, List.length_rotate]
    have hr := Nat.mod_lt r hpos
    have hmod_r : (l.length - 1 - i + r) % l.length = (l.length - 1 - i + r % l.length) % l.length := by
      rw [Nat.add_mod_mod]
    have h2 : (i + (l.length - r % l.length)) % l.length < l.length := Nat.mod_lt _ hpos
    by_cases hc : i + (l.length - r % l.length) < l.length
    · rw [Nat.mod_eq_of_lt hc, hmod_r]
      have heq : l.length - 1 - i + r % l.length = l.length - 1 - (i + (l.length - r % l.length)) + l.length := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hge : l.length ≤ i + (l.length - r % l.length) := by omega
      have hsub : (i + (l.length - r % l.length)) % l.length = i + (l.length - r % l.length) - l.length := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hsub, hmod_r]
      have heq : l.length - 1 - i + r % l.length = l.length - 1 - (i + (l.length - r % l.length) - l.length) := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicSublist_reverse_iff {l₁ l₂ : List ℕ} :
    CyclicSublist l₁ l₂.reverse ↔ CyclicSublist l₁.reverse l₂ := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨l₂.length - r % l₂.length, ?_⟩
    have hrev := List.reverse_sublist.mpr hr
    rw [reverse_rotate_eq_rotate_reverse, List.reverse_reverse, List.length_reverse] at hrev
    exact hrev
  · rintro ⟨r, hr⟩
    refine ⟨l₂.length - r % l₂.length, ?_⟩
    have hrev := List.reverse_sublist.mpr hr
    rwa [List.reverse_reverse, reverse_rotate_eq_rotate_reverse] at hrev

private lemma mem_path_inner_iff' {Q : Path} (hQne : Q.verts ≠ []) (hQnd : Q.verts.Nodup) (x : ℕ) :
    x ∈ Q.inner ↔ x ∈ Q.verts ∧ x ≠ Q.first ∧ x ≠ Q.last := by
  unfold Path.inner
  cases hq : Q.verts with
  | nil => exact (hQne hq).elim
  | cons a t =>
    rw [hq] at hQnd
    have hnd_cons := List.nodup_cons.mp hQnd
    simp only [Path.first, Path.last, hq, List.headD_cons, List.tail_cons, List.mem_cons]
    cases t with
    | nil =>
      simp only [List.dropLast_nil, List.not_mem_nil, false_iff, not_and, not_not]
      rintro (rfl | h) hne1
      · exact (hne1 rfl).elim
      · simp at h
    | cons b t' =>
      have hne_t : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hgl : (a :: b :: t').getLastD 0 = (b :: t').getLast hne_t := by
        have hgl' : ∀ (l : List ℕ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
          intro l; induction l with
          | nil => intro h; exact (h rfl).elim
          | cons u v ih => intro _; cases v with | nil => rfl | cons w v' => exact ih (List.cons_ne_nil _ _)
        rw [hgl' (a :: b :: t') (List.cons_ne_nil _ _)]; rfl
      rw [hgl]
      have hdrop := List.dropLast_append_getLast hne_t
      have hnd_t := hnd_cons.2
      rw [← hdrop, List.nodup_append] at hnd_t
      constructor
      · intro hx
        have hxt : x ∈ b :: t' := by rw [← hdrop]; exact List.mem_append_left _ hx
        exact ⟨Or.inr hxt, fun h => hnd_cons.1 (h ▸ hxt),
          fun h => hnd_t.2.2 x hx _ (List.mem_singleton_self _) h⟩
      · rintro ⟨rfl | hxt, h1, h2⟩
        · exact (h1 rfl).elim
        · rw [← hdrop, List.mem_append, List.mem_singleton] at hxt
          rcases hxt with h | h
          · exact h
          · exact (h2 h).elim

private lemma cyclicSublist_of_sublist_trans {a b c : List ℕ}
    (hab : a.Sublist b) (hbc : CyclicSublist b c) : CyclicSublist a c := by
  rcases hbc with ⟨r, hr⟩
  exact ⟨r, hab.trans hr⟩

public section

/-- Construct bundled `OrthTransData` from any `IsOrthogonalPlanarTransaction`. -/
private theorem OrthTransData.exists_build {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : IsOrthogonalPlanarTransaction T hR arcChoice hs hN P X Y) :
    Nonempty (OrthTransData T hR arcChoice hs hN P X Y P.paths.length) := by
  classical
  let w := P.paths.length
  have hw_pos : 0 < w := hOT.1.2.1
  have hxs_ex := hOT.1.2.2.2.2.2.2
  let xsL := hxs_ex.choose
  have hxs_ex1 := hxs_ex.choose_spec
  let ysL := hxs_ex1.choose
  have hxs_ex2 := hxs_ex1.choose_spec
  have hxs_len : xsL.length = w := hxs_ex2.choose
  have hxs_ex3 := hxs_ex2.choose_spec
  have hys_len : ysL.length = w := hxs_ex3.choose
  obtain ⟨hends, hxs_sub, hys_sub⟩ := hxs_ex3.choose_spec
  let xs : Fin w → ℕ := fun i => xsL[i.1]'(hxs_len.symm ▸ i.2)
  let ys : Fin w → ℕ := fun i => ysL[i.1]'(hys_len.symm ▸ i.2)
  have hofFn_xs : List.ofFn xs = xsL := List.ext_getElem (by simp [hxs_len]) fun k hk1 _ => by
    simp [xs]
  have hofFn_ys : List.ofFn ys = ysL := List.ext_getElem (by simp [hys_len]) fun k hk1 _ => by
    simp [ys]
  let pO : Fin w → Path := fun i =>
    if (P.paths[i.1]'i.2).first = xs i then P.paths[i.1]'i.2 else (P.paths[i.1]'i.2).reverse
  have hpO_eq : ∀ i : Fin w, pO i = P.paths[i.1]'i.2 ∨ pO i = (P.paths[i.1]'i.2).reverse := fun i => by
    dsimp only [pO]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hpO_path : ∀ i : Fin w,
      (pO i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ∀ v ∈ (pO i).inner, v ∉ S.sites := by
    intro i
    let Q := P.paths[i.1]'i.2
    have hPi : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ Q.inner, v ∉ S.sites :=
      hOT.1.1.1 Q (List.getElem_mem i.2)
    rcases hpO_eq i with h | h
    · exact h ▸ hPi
    · rw [h]
      refine ⟨Path.reverse_isPathIn hPi.1, fun v hv => hPi.2 v ?_⟩
      have hv' := (mem_path_inner_iff' (Path.reverse_isPathIn hPi.1).1 (Path.reverse_isPathIn hPi.1).2.1 v).mp hv
      rw [Path.reverse_first hPi.1.1, Path.reverse_last hPi.1.1] at hv'
      exact (mem_path_inner_iff' hPi.1.1 hPi.1.2.1 v).mpr ⟨List.mem_reverse.mp hv'.1, hv'.2.2, hv'.2.1⟩
  have hpO_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ →
      Disjoint {v | v ∈ (pO i₁).verts} {v | v ∈ (pO i₂).verts} := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have h1 : v ∈ (P.paths[i₁.1]'i₁.2).verts := by
      rcases hpO_eq i₁ with h | h <;> rw [h] at hv1
      · exact hv1
      · exact List.mem_reverse.mp hv1
    have h2 : v ∈ (P.paths[i₂.1]'i₂.2).verts := by
      rcases hpO_eq i₂ with h | h <;> rw [h] at hv2
      · exact hv2
      · exact List.mem_reverse.mp hv2
    exact hOT.1.1.2.1 i₁ i₂ hne v h1 h2
  have hpO_ends : ∀ i : Fin w, (pO i).first = xs i ∧ (pO i).last = ys i := by
    intro i
    have hne := (hOT.1.1.1 (P.paths[i.1]'i.2) (List.getElem_mem i.2)).1.1
    dsimp only [pO]
    split_ifs with hf
    · rcases hends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exfalso
        have hx_in : xs i ∈ X := hxs_sub.subset (List.getElem_mem (hxs_len.symm ▸ i.2))
        have hy_in : ys i ∈ Y := hys_sub.subset (List.mem_reverse.mpr (List.getElem_mem (hys_len.symm ▸ i.2)))
        exact Set.disjoint_left.mp hOT.1.2.2.2.2.1 hx_in ((hf.symm.trans h1) ▸ hy_in)
    · rcases hends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hf h1).elim
      · rw [Path.reverse_first hne, Path.reverse_last hne]; exact ⟨h2, h1⟩
  have hpO_orth : ∀ i : Fin w, IsOrthogonalTransactionPath T hR arcChoice hs hN (pO i) := by
    intro i
    have hO := hOT.2 (P.paths[i.1]'i.2) (List.getElem_mem i.2)
    rcases hpO_eq i with h | h <;> rw [h]
    · exact hO
    · exact isOrthogonalTransactionPath_reverse T hR arcChoice hs hN
        (hOT.1.1.1 (P.paths[i.1]'i.2) (List.getElem_mem i.2)).1 hO
  let mid : Fin w → ℕ := fun i => (hpO_orth i).choose
  have hmid_lt : ∀ i : Fin w, mid i < (pO i).verts.length := fun i => (hpO_orth i).choose_spec.choose
  have hmid_notC0 : ∀ i : Fin w, (pO i).verts[mid i]'(hmid_lt i) ∉ (C ⟨0, hs⟩).verts :=
    fun i => (hpO_orth i).choose_spec.choose_spec.1
  have hradX : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C
      (pathSlice (pO i) 0 (mid i) (Nat.zero_le _) (hmid_lt i)) :=
    fun i => (hpO_orth i).choose_spec.choose_spec.2.1
  have hradY : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C
      (pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse :=
    fun i => (hpO_orth i).choose_spec.choose_spec.2.2
  -- Extract `[xLo i r, xHi i r]` and `[yLo i r, yHi i r]` from `orth_ray_decomp_at`!
  have hdecX := fun (i : Fin w) (r : Fin s) =>
    orth_ray_decomp_at T hR hCyl arcChoice hs hN _ (hradX i) r
  have hdecY := fun (i : Fin w) (r : Fin s) =>
    orth_ray_decomp_at T hR hCyl arcChoice hs hN _ (hradY i) r
  let xLo : Fin w → Fin s → ℕ := fun i r => (hdecX i r).choose
  let xHi : Fin w → Fin s → ℕ := fun i r => (hdecX i r).choose_spec.choose
  let bLo : Fin w → Fin s → ℕ := fun i r => (hdecY i r).choose
  let bHi : Fin w → Fin s → ℕ := fun i r => (hdecY i r).choose_spec.choose
  let yLo : Fin w → Fin s → ℕ := fun i r => (pO i).verts.length - 1 - bHi i r
  let yHi : Fin w → Fin s → ℕ := fun i r => (pO i).verts.length - 1 - bLo i r
  have hx_spec := fun i r => (hdecX i r).choose_spec.choose_spec
  have hy_spec := fun i r => (hdecY i r).choose_spec.choose_spec
  have hrY_len : ∀ i : Fin w,
      ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).verts.length =
      (pO i).verts.length - mid i := fun i => by
    simp only [Path.reverse, List.length_reverse, pathSlice_length]
    have := hmid_lt i; omega
  have hrY_get : ∀ (i : Fin w) (k : ℕ) (hk : k < ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).verts.length),
      ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).verts[k]'hk =
        (pO i).verts[(pO i).verts.length - 1 - k]'(by rw [hrY_len i] at hk; have := hmid_lt i; omega) := by
    intro i k hk
    simp only [Path.reverse, List.getElem_reverse, pathSlice_length, pathSlice_getElem]
    congr 1; have := hmid_lt i; rw [hrY_len i] at hk; omega
  have hx01_le : ∀ i r, xLo i r ≤ xHi i r := fun i r => (hx_spec i r).1
  have hx1_lt : ∀ i r, xHi i r < mid i + 1 := fun i r => by
    have h := lt_of_lt_of_eq (hx_spec i r).2.1 (pathSlice_length _ _); omega
  have hb01_le : ∀ i r, bLo i r ≤ bHi i r := fun i r => (hy_spec i r).1
  have hb1_lt : ∀ i r, bHi i r < (pO i).verts.length - mid i := fun i r =>
    lt_of_lt_of_eq (hy_spec i r).2.1 (hrY_len i)
  have hmid_notCr : ∀ (i : Fin w) (r : Fin s), (pO i).verts[mid i]'(hmid_lt i) ∉ (C r).verts := by
    intro i r
    by_cases hr0 : r.1 = 0
    · have : r = ⟨0, hs⟩ := Fin.ext hr0; rw [this]; exact hmid_notC0 i
    · have hgt : (⟨0, hs⟩ : Fin s) < r := Fin.mk_lt_mk.mpr (by omega)
      have hdisj := (T.lemma_10_3_part1 hR hCyl arcChoice hN hgt).1
      have hlast0 : (pO i).verts[mid i]'(hmid_lt i) ∈
          (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts := by
        have hl := (hradX i).1.2.2.1
        rw [pathSlice_last] at hl
        exact Or.inl hl
      intro hmem
      exact Set.disjoint_left.mp hdisj hlast0 (Or.inr hmem)
  have hxy_ord : ∀ (i : Fin w) (r : Fin s),
      xLo i r ≤ xHi i r ∧ xHi i r < mid i ∧ mid i < yLo i r ∧ yLo i r ≤ yHi i r ∧
      yHi i r < (pO i).verts.length := by
    intro i r
    have hx01 := hx01_le i r
    have hx1lt' := hx1_lt i r
    have hb01 := hb01_le i r
    have hb1lt' := hb1_lt i r
    have hxV := (hx_spec i r).2.2.1
    have hbV := (hy_spec i r).2.2.1
    have hx_ne : xHi i r ≠ mid i := fun heq => by
      have hm := (hxV ⟨xHi i r, by rw [pathSlice_length]; omega⟩).mpr ⟨hx01, le_rfl⟩
      change (pathSlice (pO i) 0 (mid i) (Nat.zero_le _) (hmid_lt i)).verts[xHi i r]'_ ∈ (C r).verts at hm
      rw [pathSlice_getElem] at hm
      exact hmid_notCr i r (by simpa [heq] using hm)
    have hb_ne : bHi i r ≠ (pO i).verts.length - 1 - mid i := fun heq => by
      have hm := (hbV ⟨bHi i r, by rw [hrY_len i]; omega⟩).mpr ⟨hb01, le_rfl⟩
      change ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).verts[bHi i r]'_ ∈ (C r).verts at hm
      rw [hrY_get i] at hm
      have hidx : (pO i).verts.length - 1 - bHi i r = mid i := by have := hmid_lt i; omega
      exact hmid_notCr i r (by simpa [hidx] using hm)
    have := hmid_lt i
    refine ⟨hx01, by omega, by dsimp only [yLo]; omega, by dsimp only [yLo, yHi]; omega, by dsimp only [yHi]; omega⟩
  have hxy_ring_ord : ∀ (i : Fin w) {r₁ r₂ : Fin s}, r₁ < r₂ →
      xHi i r₂ < xLo i r₁ ∧ yHi i r₁ < yLo i r₂ := by
    intro i r₁ r₂ hr
    have hX : xHi i r₂ < xLo i r₁ := orth_ray_ord_at T hR hCyl arcChoice hs hN _ (hradX i) hr
      (hx_spec i r₁).1 (hx_spec i r₁).2.1 (hx_spec i r₂).1 (hx_spec i r₂).2.1 (hx_spec i r₁).2.2.1 (hx_spec i r₂).2.2.1
    have hY : bHi i r₂ < bLo i r₁ := orth_ray_ord_at T hR hCyl arcChoice hs hN _ (hradY i) hr
      (hy_spec i r₁).1 (hy_spec i r₁).2.1 (hy_spec i r₂).1 (hy_spec i r₂).2.1 (hy_spec i r₁).2.2.1 (hy_spec i r₂).2.2.1
    have ho1 := hxy_ord i r₁; have ho2 := hxy_ord i r₂
    have hb1lt_1' := hb1_lt i r₁
    have hb1lt_2' := hb1_lt i r₂
    have hb01_1 := hb01_le i r₁
    have hb01_2 := hb01_le i r₂
    exact ⟨hX, by dsimp only [yHi, yLo]; omega⟩
  have hxy_mem_C : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
      (pO i).verts[k]'hk ∈ (C r).verts ↔
        (xLo i r ≤ k ∧ k ≤ xHi i r) ∨ (yLo i r ≤ k ∧ k ≤ yHi i r) := by
    intro i r k hk
    have hxV := (hx_spec i r).2.2.1
    have hbV := (hy_spec i r).2.2.1
    have hb01 := hb01_le i r
    have hb1lt' := hb1_lt i r
    have ho := hxy_ord i r
    by_cases hkm : k ≤ mid i
    · have hk1 : k < (pathSlice (pO i) 0 (mid i) (Nat.zero_le _) (hmid_lt i)).verts.length := by
        rw [pathSlice_length]; omega
      have h1 : (pathSlice (pO i) 0 (mid i) (Nat.zero_le _) (hmid_lt i)).verts[k]'hk1 ∈ (C r).verts ↔
          xLo i r ≤ k ∧ k ≤ xHi i r := hxV ⟨k, hk1⟩
      rw [pathSlice_getElem] at h1
      simp only [Nat.zero_add] at h1
      constructor
      · intro hm; exact Or.inl (h1.mp hm)
      · rintro (h | h)
        · exact h1.mpr h
        · omega
    · have hk2 : (pO i).verts.length - 1 - k <
          ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).verts.length := by
        rw [hrY_len i]; omega
      have h2 : ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).verts[(pO i).verts.length - 1 - k]'hk2 ∈ (C r).verts ↔
          bLo i r ≤ (pO i).verts.length - 1 - k ∧ (pO i).verts.length - 1 - k ≤ bHi i r :=
        hbV ⟨(pO i).verts.length - 1 - k, hk2⟩
      rw [hrY_get i] at h2
      have hidx : (pO i).verts.length - 1 - ((pO i).verts.length - 1 - k) = k := by omega
      simp only [hidx] at h2
      constructor
      · intro hm
        have := h2.mp hm
        right; dsimp only [yLo, yHi]; omega
      · rintro (h | h)
        · omega
        · exact h2.mpr (by dsimp only [yLo, yHi] at h; omega)
  have hxy_outer : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
      (k ≤ xLo i r ∨ yHi i r ≤ k) →
        (pO i).verts[k]'hk ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := by
    intro i r k hk hcond
    have ho := hxy_ord i r
    have hb1lt' := hb1_lt i r
    have hb01 := hb01_le i r
    rcases hcond with h1 | h2
    · have hp := (hx_spec i r).2.2.2.2.1 k (by rw [pathSlice_length]; omega) h1
      rw [pathSlice_getElem] at hp; simpa using hp
    · have h2' : (pO i).verts.length - 1 - k ≤ bLo i r := by dsimp only [yHi] at h2; omega
      have hp := (hy_spec i r).2.2.2.2.1 ((pO i).verts.length - 1 - k) (by rw [hrY_len i]; omega) h2'
      rw [hrY_get i] at hp
      have hidx : (pO i).verts.length - 1 - ((pO i).verts.length - 1 - k) = k := by omega
      simpa only [hidx] using hp
  have hxy_not_inner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
      (k < xLo i r ∨ yHi i r < k) →
        (pO i).verts[k]'hk ∉ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts := by
    intro i r k hk hcond hmem
    have ho := hxy_ord i r
    have hb1lt' := hb1_lt i r
    have hb01 := hb01_le i r
    rcases hmem with hI | hC
    · rcases hcond with h1 | h2
      · have hp := (hx_spec i r).2.2.2.2.2.1 k (by rw [pathSlice_length]; omega) h1
        rw [pathSlice_getElem] at hp; exact hp (by simpa using hI)
      · have h2' : (pO i).verts.length - 1 - k < bLo i r := by dsimp only [yHi] at h2; omega
        have hp := (hy_spec i r).2.2.2.2.2.1 ((pO i).verts.length - 1 - k) (by rw [hrY_len i]; omega) h2'
        rw [hrY_get i] at hp
        have hidx : (pO i).verts.length - 1 - ((pO i).verts.length - 1 - k) = k := by omega
        exact hp (by simpa only [hidx] using hI)
    · rcases (hxy_mem_C i r k hk).mp hC with h | h <;> omega
  have hxy_inner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
      (xHi i r ≤ k ∧ k ≤ yLo i r) →
        (pO i).verts[k]'hk ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := by
    intro i r k hk hcond
    have ho := hxy_ord i r
    have hb1lt' := hb1_lt i r
    have hb01 := hb01_le i r
    by_cases hkm : k ≤ mid i
    · have hp := (hx_spec i r).2.2.2.2.2.2.1 k (by rw [pathSlice_length]; omega) hcond.1
      rw [pathSlice_getElem] at hp; simpa using hp
    · have h2' : bHi i r ≤ (pO i).verts.length - 1 - k := by dsimp only [yLo] at hcond; omega
      have hp := (hy_spec i r).2.2.2.2.2.2.1 ((pO i).verts.length - 1 - k) (by rw [hrY_len i]; omega) h2'
      rw [hrY_get i] at hp
      have hidx : (pO i).verts.length - 1 - ((pO i).verts.length - 1 - k) = k := by omega
      simpa only [hidx] using hp
  have hxy_closedInner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
      (xLo i r ≤ k ∧ k ≤ yHi i r) →
        (pO i).verts[k]'hk ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts := by
    intro i r k hk hcond
    by_cases h1 : k ≤ xHi i r
    · exact Or.inr ((hxy_mem_C i r k hk).mpr (Or.inl ⟨hcond.1, h1⟩))
    · by_cases h2 : yLo i r ≤ k
      · exact Or.inr ((hxy_mem_C i r k hk).mpr (Or.inr ⟨h2, hcond.2⟩))
      · exact Or.inl (hxy_inner i r k hk ⟨by omega, by omega⟩)
  have hxy_not_outer : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
      (xHi i r < k ∧ k < yLo i r) →
        (pO i).verts[k]'hk ∉ ((T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).union (C r).toSubgraph).verts := by
    intro i r k hk hcond hmem
    have ho := hxy_ord i r
    have hb1lt' := hb1_lt i r
    have hb01 := hb01_le i r
    rcases hmem with hO | hC
    · by_cases hkm : k ≤ mid i
      · have hp := (hx_spec i r).2.2.2.2.2.2.2 k (by rw [pathSlice_length]; omega) hcond.1
        rw [pathSlice_getElem] at hp; exact hp (by simpa using hO)
      · have h2' : bHi i r < (pO i).verts.length - 1 - k := by dsimp only [yLo] at hcond; omega
        have hp := (hy_spec i r).2.2.2.2.2.2.2 ((pO i).verts.length - 1 - k) (by rw [hrY_len i]; omega) h2'
        rw [hrY_get i] at hp
        have hidx : (pO i).verts.length - 1 - ((pO i).verts.length - 1 - k) = k := by omega
        exact hp (by simpa only [hidx] using hO)
    · rcases (hxy_mem_C i r k hk).mp hC with h | h <;> omega
  -- Build the `2w` pairwise vertex-disjoint truncated orthogonal radial paths `truncX i, truncY i`!
  let truncX : Fin w → Path := fun i =>
    pathSlice (pO i) 0 (xHi i ⟨0, hs⟩) (Nat.zero_le _) (by have := hxy_ord i ⟨0, hs⟩; omega)
  let truncY : Fin w → Path := fun i =>
    (pathSlice (pO i) (yLo i ⟨0, hs⟩) ((pO i).verts.length - 1)
      (by have := hxy_ord i ⟨0, hs⟩; omega) (by have := hxy_ord i ⟨0, hs⟩; omega)).reverse
  have htruncX_orth : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (truncX i) := by
    intro i
    have ho0 := hxy_ord i ⟨0, hs⟩
    have hp := hpO_path i
    refine ⟨⟨pathSlice_isPathIn hp.1 _ _, ?_, ?_, fun v hv => hp.2 v (pathSlice_inner_subset _ _ hv)⟩, fun r => ?_⟩
    · rw [pathSlice_first, path_verts_zero_eq hp.1.1, (hpO_ends i).1]
      exact isSegmentList_subset hOT.1.2.2.1 _ (hxs_sub.subset (List.getElem_mem (hxs_len.symm ▸ i.2)))
    · rw [pathSlice_last]
      exact hxy_inner i ⟨0, hs⟩ (xHi i ⟨0, hs⟩) (by omega) ⟨le_rfl, by omega⟩
    · have hor := hxy_ord i r
      have hx1_le : xHi i r ≤ xHi i ⟨0, hs⟩ := by
        by_cases hr0 : r.1 = 0
        · have : r = ⟨0, hs⟩ := Fin.ext hr0; rw [this]
        · have := (hxy_ring_ord i (show (⟨0, hs⟩ : Fin s) < r from Fin.mk_lt_mk.mpr (by omega))).1; omega
      refine ⟨xLo i r, xHi i r, hor.1, by simp only [truncX, pathSlice_length]; omega, fun k => ?_, fun k => ?_⟩
      · have hklt : k.1 < (pO i).verts.length := by have := k.2; simp only [truncX, pathSlice_length] at this; omega
        have hget : (truncX i).verts[k.1]'k.2 = (pO i).verts[k.1]'hklt := by
          dsimp only [truncX]; rw [pathSlice_getElem]; congr 1; omega
        change (truncX i).verts[k.1]'k.2 ∈ (C r).verts ↔ _
        rw [hget, hxy_mem_C i r k.1 hklt]
        have : k.1 ≤ xHi i ⟨0, hs⟩ := by have := k.2; simp only [truncX, pathSlice_length] at this; omega
        constructor
        · rintro (h | h)
          · exact h
          · omega
        · intro h; exact Or.inl h
      · have hk_lt : k.1 < (pathSlice (pO i) 0 (mid i) (Nat.zero_le _) (hmid_lt i)).edges.length := by
          have := k.2; simp only [truncX, pathSlice, List.length_ofFn] at this ⊢; omega
        have hE := (hx_spec i r).2.2.2.1 ⟨k.1, hk_lt⟩
        have hget : (truncX i).edges[k.1]'k.2 = (pathSlice (pO i) 0 (mid i) (Nat.zero_le _) (hmid_lt i)).edges[k.1]'hk_lt := by
          dsimp only [truncX, pathSlice]; simp only [List.getElem_ofFn, Nat.zero_add]
        change (truncX i).edges[k.1]'k.2 ∈ (C r).edges ↔ _
        rw [hget]
        exact hE
  have htruncY_orth : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (truncY i) := by
    intro i
    have ho0 := hxy_ord i ⟨0, hs⟩
    have hp := hpO_path i
    have hps := pathSlice_isPathIn hp.1 (by omega : yLo i ⟨0, hs⟩ ≤ (pO i).verts.length - 1) (by omega)
    refine ⟨⟨Path.reverse_isPathIn hps, ?_, ?_, fun v hv => ?_⟩, fun r => ?_⟩
    · rw [Path.reverse_first hps.1, pathSlice_last, path_verts_last_eq hp.1.1, (hpO_ends i).2]
      exact isSegmentList_subset hOT.1.2.2.2.1 _ (hys_sub.subset (List.mem_reverse.mpr (List.getElem_mem (hys_len.symm ▸ i.2))))
    · rw [Path.reverse_last hps.1, pathSlice_first]
      exact hxy_inner i ⟨0, hs⟩ (yLo i ⟨0, hs⟩) (by omega) ⟨by omega, le_rfl⟩
    · have hv_rev : v ∈ (pathSlice (pO i) (yLo i ⟨0, hs⟩) ((pO i).verts.length - 1) (by omega) (by omega)).inner := by
        unfold Path.inner at hv ⊢
        rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩
        rw [List.length_dropLast, List.length_tail] at ht
        simp only [truncY, Path.reverse, List.length_reverse, pathSlice_length] at ht
        rw [List.getElem_dropLast, List.getElem_tail]
        simp only [truncY, Path.reverse, List.getElem_reverse, pathSlice_length]
        rw [List.mem_iff_getElem]
        refine ⟨(pO i).verts.length - 1 - yLo i ⟨0, hs⟩ - 2 - t, by rw [List.length_dropLast, List.length_tail, pathSlice_length]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]
        congr 1; omega
      exact hp.2 v (pathSlice_inner_subset _ _ hv_rev)
    · have hor := hxy_ord i r
      have hb0_lt := hb1_lt i ⟨0, hs⟩
      have hbr_lt := hb1_lt i r
      have hb01 := hb01_le i r
      have hb0_01 := hb01_le i ⟨0, hs⟩
      have hb_le : bHi i r ≤ bHi i ⟨0, hs⟩ := by
        by_cases hr0 : r.1 = 0
        · have : r = ⟨0, hs⟩ := Fin.ext hr0; rw [this]
        · have h1 := (hxy_ring_ord i (show (⟨0, hs⟩ : Fin s) < r from Fin.mk_lt_mk.mpr (by omega))).2
          dsimp only [yHi, yLo] at h1; omega
      have htrY_len : (truncY i).verts.length = bHi i ⟨0, hs⟩ + 1 := by
        simp only [truncY, Path.reverse, List.length_reverse, pathSlice_length]
        dsimp only [yLo]; have := hmid_lt i; omega
      refine ⟨bLo i r, bHi i r, hb01, by omega, fun k => ?_, fun k => ?_⟩
      · have hk_lt : k.1 < ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).verts.length := by
          rw [hrY_len i]; have := k.2; omega
        have hV := (hy_spec i r).2.2.1 ⟨k.1, hk_lt⟩
        have hget : (truncY i).verts[k.1]'k.2 =
            ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).verts[k.1]'hk_lt := by
          have h1 : (truncY i).verts[k.1]'k.2 =
              (pathSlice (pO i) (yLo i ⟨0, hs⟩) ((pO i).verts.length - 1) (by omega) (by omega)).verts[
                (pathSlice (pO i) (yLo i ⟨0, hs⟩) ((pO i).verts.length - 1) (by omega) (by omega)).verts.length - 1 - k.1]'(by
                rw [pathSlice_length]; have := k.2; dsimp only [yLo]; have := hmid_lt i; omega) :=
            List.getElem_reverse k.2
          rw [h1, pathSlice_getElem, hrY_get i]
          congr 1; rw [pathSlice_length]; have := k.2; dsimp only [yLo]; have := hmid_lt i; omega
        change (truncY i).verts[k.1]'k.2 ∈ (C r).verts ↔ _
        rw [hget]; exact hV
      · have hk_lt : k.1 < ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).edges.length := by
          have := k.2
          simp only [truncY, Path.reverse, List.length_reverse, pathSlice, List.length_ofFn] at this ⊢
          dsimp only [yLo] at this; have := hmid_lt i; omega
        have hE := (hy_spec i r).2.2.2.1 ⟨k.1, hk_lt⟩
        have hget : (truncY i).edges[k.1]'k.2 =
            ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).edges[k.1]'hk_lt := by
          have h1 : (truncY i).edges[k.1]'k.2 =
              (pathSlice (pO i) (yLo i ⟨0, hs⟩) ((pO i).verts.length - 1) (by omega) (by omega)).edges[
                (pathSlice (pO i) (yLo i ⟨0, hs⟩) ((pO i).verts.length - 1) (by omega) (by omega)).edges.length - 1 - k.1]'(by
                have := k.2; simp only [truncY, Path.reverse, List.length_reverse, pathSlice, List.length_ofFn] at this ⊢; omega) :=
            List.getElem_reverse k.2
          have h2 : ((pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).edges[k.1]'hk_lt =
              (pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).edges[
                (pathSlice (pO i) (mid i) ((pO i).verts.length - 1) (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).edges.length - 1 - k.1]'(by
                simp only [Path.reverse, List.length_reverse, pathSlice, List.length_ofFn] at hk_lt ⊢; omega) :=
            List.getElem_reverse hk_lt
          rw [h1, h2]
          simp only [pathSlice, List.length_ofFn, List.getElem_ofFn]
          congr 1; have := k.2; simp only [truncY, Path.reverse, List.length_reverse, pathSlice, List.length_ofFn] at this
          have := hmid_lt i; omega
        change (truncY i).edges[k.1]'k.2 ∈ (C r).edges ↔ _
        rw [hget]; exact hE
  have htrunc_disj_XY : ∀ i j : Fin w, Disjoint {v | v ∈ (truncX i).verts} {v | v ∈ (truncY j).verts} := by
    intro i j
    rw [Set.disjoint_left]
    intro v hvX hvY
    rcases (pathSlice_verts_mem _ _ v).mp hvX with ⟨k₁, _, hk1, hk1lt, rfl⟩
    have hvY' : (pO i).verts[k₁]'hk1lt ∈ (pathSlice (pO j) (yLo j ⟨0, hs⟩) ((pO j).verts.length - 1) _ _).verts :=
      List.mem_reverse.mp hvY
    rcases (pathSlice_verts_mem _ _ _).mp hvY' with ⟨k₂, hk2, _, hk2lt, heq⟩
    by_cases hij : i = j
    · subst hij
      have := ((hpO_path i).1.2.1.getElem_inj_iff).mp heq.symm
      have := hxy_ord i ⟨0, hs⟩; omega
    · exact Set.disjoint_left.mp (hpO_disj i j hij) (List.getElem_mem hk1lt) (heq ▸ List.getElem_mem hk2lt)
  have htruncX_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ →
      Disjoint {v | v ∈ (truncX i₁).verts} {v | v ∈ (truncX i₂).verts} := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro v h1 h2
    rcases (pathSlice_verts_mem _ _ v).mp h1 with ⟨_, _, _, hk1, rfl⟩
    rcases (pathSlice_verts_mem _ _ _).mp h2 with ⟨_, _, _, hk2, heq⟩
    exact Set.disjoint_left.mp (hpO_disj i₁ i₂ hne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
  have htruncY_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ →
      Disjoint {v | v ∈ (truncY i₁).verts} {v | v ∈ (truncY i₂).verts} := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro v h1 h2
    rcases (pathSlice_verts_mem _ _ v).mp (List.mem_reverse.mp h1) with ⟨_, _, _, hk1, rfl⟩
    rcases (pathSlice_verts_mem _ _ _).mp (List.mem_reverse.mp h2) with ⟨_, _, _, hk2, heq⟩
    exact Set.disjoint_left.mp (hpO_disj i₁ i₂ hne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
  -- Build the consistent cycle cyclic order `(ringCyc, rot, cLo, cHi)` via
  -- `lemma_10_3_part2_order`!
  have hring_data : ∃ (ringCyc : Fin s → Cycle) (rot : Fin s → ℕ)
      (cLo cHi : Fin s → Fin (2 * w) → ℕ),
      (∀ r : Fin s, (ringCyc r).IsCycleIn S.graph) ∧
      (∀ (r : Fin s) (v : ℕ), v ∈ (ringCyc r).verts ↔ v ∈ (C r).verts) ∧
      (∀ (r : Fin s) (e : ℕ), e ∈ (ringCyc r).edges ↔ e ∈ (C r).edges) ∧
      (∀ r : Fin s, cLo r ⟨0, by omega⟩ = 0) ∧
      (∀ (r : Fin s) (q : Fin (2 * w)), cLo r q ≤ cHi r q ∧ cHi r q < (ringCyc r).verts.length) ∧
      (∀ (r : Fin s) {q₁ q₂ : Fin (2 * w)}, q₁ < q₂ → cHi r q₁ < cLo r q₂) ∧
      (∀ (r : Fin s) (i : Fin w) (v : ℕ),
        (∃ k, xLo i r ≤ k ∧ k ≤ xHi i r ∧ ∃ hk : k < (pO i).verts.length, (pO i).verts[k]'hk = v) ↔
          ∃ t, cLo r ⟨i.1, by omega⟩ ≤ t ∧ t ≤ cHi r ⟨i.1, by omega⟩ ∧
            ∃ ht : t < ((ringCyc r).verts.rotate (rot r)).length, ((ringCyc r).verts.rotate (rot r))[t]'ht = v) ∧
      (∀ (r : Fin s) (i : Fin w) (v : ℕ),
        (∃ k, yLo i r ≤ k ∧ k ≤ yHi i r ∧ ∃ hk : k < (pO i).verts.length, (pO i).verts[k]'hk = v) ↔
          ∃ t, cLo r ⟨2 * w - 1 - i.1, by omega⟩ ≤ t ∧ t ≤ cHi r ⟨2 * w - 1 - i.1, by omega⟩ ∧
            ∃ ht : t < ((ringCyc r).verts.rotate (rot r)).length, ((ringCyc r).verts.rotate (rot r))[t]'ht = v) := by
    have htruncX_first : ∀ i : Fin w, (truncX i).first = xs i := fun i => by
      rw [pathSlice_first, path_verts_zero_eq (hpO_path i).1.1, (hpO_ends i).1]
    have htruncY_first : ∀ i : Fin w, (truncY i).first = ys i := fun i => by
      have ho0 := hxy_ord i ⟨0, hs⟩
      have hps := pathSlice_isPathIn (hpO_path i).1 (by omega : yLo i ⟨0, hs⟩ ≤ (pO i).verts.length - 1) (by omega)
      rw [Path.reverse_first hps.1, pathSlice_last, path_verts_last_eq (hpO_path i).1.1, (hpO_ends i).2]
    have htruncX_C_iff : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
        (v ∈ (truncX i).verts ∧ v ∈ (C r).verts) ↔
          ∃ k, xLo i r ≤ k ∧ k ≤ xHi i r ∧ ∃ hk : k < (pO i).verts.length, (pO i).verts[k]'hk = v := by
      intro r i v
      have ho0 := hxy_ord i ⟨0, hs⟩
      have hx1_le : xHi i r ≤ xHi i ⟨0, hs⟩ := by
        by_cases hr0 : r.1 = 0
        · have : r = ⟨0, hs⟩ := Fin.ext hr0; rw [this]
        · have := (hxy_ring_ord i (show (⟨0, hs⟩ : Fin s) < r from Fin.mk_lt_mk.mpr (by omega))).1; omega
      constructor
      · rintro ⟨hvT, hvC⟩
        rcases (pathSlice_verts_mem _ _ v).mp hvT with ⟨k, _, hk, hklt, rfl⟩
        rcases (hxy_mem_C i r k hklt).mp hvC with h | h
        · exact ⟨k, h.1, h.2, hklt, rfl⟩
        · have := hxy_ord i r; omega
      · rintro ⟨k, h1, h2, hklt, rfl⟩
        exact ⟨(pathSlice_verts_mem _ _ _).mpr ⟨k, Nat.zero_le _, by omega, hklt, rfl⟩,
          (hxy_mem_C i r k hklt).mpr (Or.inl ⟨h1, h2⟩)⟩
    have htruncY_C_iff : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
        (v ∈ (truncY i).verts ∧ v ∈ (C r).verts) ↔
          ∃ k, yLo i r ≤ k ∧ k ≤ yHi i r ∧ ∃ hk : k < (pO i).verts.length, (pO i).verts[k]'hk = v := by
      intro r i v
      have ho0 := hxy_ord i ⟨0, hs⟩
      have hy0_ge : yLo i ⟨0, hs⟩ ≤ yLo i r := by
        by_cases hr0 : r.1 = 0
        · have : r = ⟨0, hs⟩ := Fin.ext hr0; rw [this]
        · have := (hxy_ring_ord i (show (⟨0, hs⟩ : Fin s) < r from Fin.mk_lt_mk.mpr (by omega))).2
          have := hxy_ord i ⟨0, hs⟩; omega
      constructor
      · rintro ⟨hvT, hvC⟩
        rcases (pathSlice_verts_mem _ _ v).mp (List.mem_reverse.mp hvT) with ⟨k, hk, _, hklt, rfl⟩
        rcases (hxy_mem_C i r k hklt).mp hvC with h | h
        · have := hxy_ord i r; omega
        · exact ⟨k, h.1, h.2, hklt, rfl⟩
      · rintro ⟨k, h1, h2, hklt, rfl⟩
        exact ⟨List.mem_reverse.mpr ((pathSlice_verts_mem _ _ _).mpr ⟨k, by omega, by omega, hklt, rfl⟩),
          (hxy_mem_C i r k hklt).mpr (Or.inr ⟨h1, h2⟩)⟩
    rcases hOT.1.2.2.2.2.2.1 with hcyc_fwd | hcyc_rev
    · -- Forward cyclic order: `R q` orders `truncX 0 .. truncX (w-1), truncY (w-1) .. truncY 0`.
      let R2 : Fin (2 * w) → Path := fun q =>
        if h : q.1 < w then truncX ⟨q.1, h⟩ else truncY ⟨2 * w - 1 - q.1, by omega⟩
      have hR2_orth : ∀ q : Fin (2 * w), T.IsOrthogonal arcChoice hs
          (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R2 q) := fun q => by
        dsimp only [R2]; split_ifs with h
        · exact htruncX_orth ⟨q.1, h⟩
        · exact htruncY_orth ⟨2 * w - 1 - q.1, by omega⟩
      have hR2_disj : ∀ q₁ q₂ : Fin (2 * w), q₁ ≠ q₂ →
          Disjoint {v | v ∈ (R2 q₁).verts} {v | v ∈ (R2 q₂).verts} := by
        intro q₁ q₂ hne
        dsimp only [R2]
        split_ifs with h1 h2
        · exact htruncX_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this)))
        · exact htrunc_disj_XY _ _
        · exact (htrunc_disj_XY _ _).symm
        · exact htruncY_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      have hR2_cyc : CyclicSublist (List.ofFn fun q : Fin (2 * w) => (R2 q).first) S.sites := by
        have heq : (List.ofFn fun q : Fin (2 * w) => (R2 q).first) = xsL ++ ysL.reverse := by
          refine List.ext_getElem (by simp [hxs_len, hys_len]; omega) fun k hk1 hk2 => ?_
          rw [List.getElem_ofFn]
          dsimp only [R2]
          split_ifs with h
          · rw [htruncX_first, List.getElem_append_left (by omega)]
          · rw [htruncY_first, List.getElem_append_right (by omega), List.getElem_reverse]
            dsimp only [ys]; congr 1; omega
        rw [heq]
        exact cyclicSublist_of_sublist_trans (hxs_sub.append hys_sub) hcyc_fwd
      have hex : ∀ r : Fin s,
          let ov := (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts
          ∃ (rot : ℕ) (lo hi : Fin (2 * w) → ℕ),
            lo ⟨0, by omega⟩ = 0 ∧
            (∀ q : Fin (2 * w), lo q ≤ hi q ∧ hi q < ov.length) ∧
            (∀ q₁ q₂ : Fin (2 * w), q₁ < q₂ → hi q₁ < lo q₂) ∧
            (∀ q : Fin (2 * w), ∀ v : ℕ, (v ∈ (R2 q).verts ∧ v ∈ (C r).verts) ↔
              ∃ t, lo q ≤ t ∧ t ≤ hi q ∧ ∃ ht : t < (ov.rotate rot).length, (ov.rotate rot)[t]'ht = v) :=
        fun r => (T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN (by omega) R2 hR2_orth hR2_disj hR2_cyc r).1
      choose rot cLo cHi hc0 hcb hcs hcm using hex
      refine ⟨fun r => T.orientedCycle hR (hN.grounded r) (hN.avoids_center r), rot, cLo, cHi,
        fun r => T.orientedCycle_isCycleIn hR (hN.grounded r) (hN.avoids_center r),
        fun r v => by rw [T.orientedCycle_verts]; exact T.mem_orientedVerts_iff hR (hN.grounded r) (hN.avoids_center r) v,
        fun r e => T.mem_orientedCycle_edges_iff hR (hN.grounded r) (hN.avoids_center r) e,
        hc0, hcb, fun r _ _ h => hcs r _ _ h, fun r i v => ?_, fun r i v => ?_⟩
      · rw [← htruncX_C_iff r i v]
        have h1 := hcm r ⟨i.1, by omega⟩ v
        have hR2i : R2 ⟨i.1, by omega⟩ = truncX i := by dsimp [R2]; rw [dite_eq_left i.2]
        rwa [hR2i] at h1
      · rw [← htruncY_C_iff r i v]
        have h1 := hcm r ⟨2 * w - 1 - i.1, by omega⟩ v
        have hR2i : R2 ⟨2 * w - 1 - i.1, by omega⟩ = truncY i := by
          dsimp [R2]; rw [dite_eq_right (by have := i.2; omega)]; congr 1; exact Fin.ext (by dsimp only; have := i.2; omega)
        rwa [hR2i] at h1
    · -- Reversed cyclic order: `R_rev` orders `truncY 0 .. truncY (w-1), truncX (w-1) .. truncX 0`,
      -- then reverse the oriented cycle so `X 0 .. X (w-1), Y (w-1) .. Y 0` appear in forward order!
      let R2 : Fin (2 * w) → Path := fun q =>
        if h : q.1 < w then truncY ⟨q.1, h⟩ else truncX ⟨2 * w - 1 - q.1, by omega⟩
      have hR2_orth : ∀ q : Fin (2 * w), T.IsOrthogonal arcChoice hs
          (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R2 q) := fun q => by
        dsimp only [R2]; split_ifs with h
        · exact htruncY_orth ⟨q.1, h⟩
        · exact htruncX_orth ⟨2 * w - 1 - q.1, by omega⟩
      have hR2_disj : ∀ q₁ q₂ : Fin (2 * w), q₁ ≠ q₂ →
          Disjoint {v | v ∈ (R2 q₁).verts} {v | v ∈ (R2 q₂).verts} := by
        intro q₁ q₂ hne
        dsimp only [R2]
        split_ifs with h1 h2
        · exact htruncY_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this)))
        · exact (htrunc_disj_XY _ _).symm
        · exact htrunc_disj_XY _ _
        · exact htruncX_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      have hR2_cyc : CyclicSublist (List.ofFn fun q : Fin (2 * w) => (R2 q).first) S.sites := by
        have heq : (List.ofFn fun q : Fin (2 * w) => (R2 q).first) = (xsL ++ ysL.reverse).reverse := by
          have hrev_eq : (xsL ++ ysL.reverse).reverse = ysL ++ xsL.reverse := by
            rw [List.reverse_append, List.reverse_reverse]
          rw [hrev_eq]
          refine List.ext_getElem (by simp [hxs_len, hys_len]; omega) fun k hk1 hk2 => ?_
          rw [List.getElem_ofFn]
          dsimp only [R2]
          split_ifs with h
          · rw [htruncY_first, List.getElem_append_left (by omega)]
          · rw [htruncX_first, List.getElem_append_right (by omega), List.getElem_reverse]
            dsimp only [xs]; congr 1; omega
        rw [heq]
        have hrev_sub : (xsL ++ ysL.reverse).reverse.Sublist (X ++ Y).reverse :=
          List.reverse_sublist.mpr (hxs_sub.append hys_sub)
        exact cyclicSublist_of_sublist_trans hrev_sub (cyclicSublist_reverse_iff.mp hcyc_rev)
      have hex : ∀ r : Fin s,
          let ov := (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts
          ∃ (rot' : ℕ) (lo' hi' : Fin (2 * w) → ℕ),
            lo' ⟨0, by omega⟩ = 0 ∧
            (∀ q : Fin (2 * w), lo' q ≤ hi' q ∧ hi' q < ov.length) ∧
            (∀ q₁ q₂ : Fin (2 * w), q₁ < q₂ → hi' q₁ < lo' q₂) ∧
            (∀ q : Fin (2 * w), ∀ v : ℕ, (v ∈ (R2 q).verts ∧ v ∈ (C r).verts) ↔
              ∃ t, lo' q ≤ t ∧ t ≤ hi' q ∧ ∃ ht : t < (ov.rotate rot').length, (ov.rotate rot')[t]'ht = v) :=
        fun r => (T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN (by omega) R2 hR2_orth hR2_disj hR2_cyc r).1
      choose rot' lo' hi' h0' hb' hs' hm' using hex
      let rc : Fin s → Cycle := fun r => (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).reverse
      let topIdx : Fin (2 * w) := ⟨2 * w - 1, by omega⟩
      let shift : Fin s → ℕ := fun r =>
        (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.length - 1 - hi' r topIdx
      let rot : Fin s → ℕ := fun r =>
        let L := (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.length
        (L - rot' r % L) + shift r
      let cLo : Fin s → Fin (2 * w) → ℕ := fun r q => hi' r topIdx - hi' r ⟨2 * w - 1 - q.1, by omega⟩
      let cHi : Fin s → Fin (2 * w) → ℕ := fun r q => hi' r topIdx - lo' r ⟨2 * w - 1 - q.1, by omega⟩
      have hrot_eq : ∀ r : Fin s,
          (rc r).verts.rotate (rot r) =
            (((T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.rotate (rot' r)).reverse).rotate (shift r) := by
        intro r
        dsimp only [rc, Cycle.reverse, rot]
        rw [reverse_rotate_eq_rotate_reverse, List.rotate_rotate]
      have hhi_mono : ∀ (r : Fin s) (q : Fin (2 * w)), hi' r q ≤ hi' r topIdx := by
        intro r q
        by_cases hq : q = topIdx
        · rw [hq]
        · have hlt : q < topIdx := Fin.mk_lt_mk.mpr (by
            have := q.2; have hne : q.1 ≠ 2 * w - 1 := fun h => hq (Fin.ext h); omega)
          have := hs' r q topIdx hlt
          have := (hb' r topIdx).1
          omega
      have hmatch : ∀ (r : Fin s) (v : ℕ) (q : Fin (2 * w)),
          (v ∈ (R2 ⟨2 * w - 1 - q.1, by omega⟩).verts ∧ v ∈ (C r).verts) ↔
            ∃ t, cLo r q ≤ t ∧ t ≤ cHi r q ∧
              ∃ ht : t < ((rc r).verts.rotate (rot r)).length, ((rc r).verts.rotate (rot r))[t]'ht = v := by
        intro r v q
        let q' : Fin (2 * w) := ⟨2 * w - 1 - q.1, by omega⟩
        have h1 := hm' r q' v
        rw [h1]
        let L := (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.length
        have htop_lt : hi' r topIdx < L := (hb' r topIdx).2
        have hq'_le : hi' r q' ≤ hi' r topIdx := hhi_mono r q'
        have hq'_bd := hb' r q'
        have hcong : ∀ {l₁ l₂ : List ℕ} (h : l₁ = l₂) (k : ℕ) (hk₁ : k < l₁.length) (hk₂ : k < l₂.length),
            l₁[k]'hk₁ = l₂[k]'hk₂ := by rintro _ _ rfl _ _ _; rfl
        have hget_rc : ∀ (t : ℕ) (ht : t ≤ hi' r topIdx)
            (ht1 : t < ((rc r).verts.rotate (rot r)).length)
            (ht2 : hi' r topIdx - t < ((T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.rotate (rot' r)).length),
            ((rc r).verts.rotate (rot r))[t]'ht1 =
              ((T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.rotate (rot' r))[hi' r topIdx - t]'ht2 := by
          intro t ht ht1 ht2
          rw [hcong (hrot_eq r) t ht1 (by simp only [List.length_rotate, List.length_reverse]; omega)]
          rw [List.getElem_rotate, List.getElem_reverse]
          simp only [List.length_reverse, List.length_rotate]
          have hmod : (t + shift r) % L = L - 1 - (hi' r topIdx - t) := by
            dsimp only [shift]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          congr 1; rw [hmod]; omega
        constructor
        · rintro ⟨t, ht1, ht2, htlt, rfl⟩
          refine ⟨hi' r topIdx - t, by dsimp only [cLo, q'] at ht1 ht2 hq'_le hq'_bd ⊢; omega,
            by dsimp only [cHi, q'] at ht1 ht2 hq'_le hq'_bd ⊢; omega,
            by rw [List.length_rotate]; dsimp only [rc, Cycle.reverse]; rw [List.length_reverse]; omega, ?_⟩
          rw [hget_rc (hi' r topIdx - t) (by omega) _ (by rw [List.length_rotate]; omega)]
          congr 1; omega
        · rintro ⟨t, ht1, ht2, htlt, rfl⟩
          have ht_le : t ≤ hi' r topIdx := by dsimp only [cHi, q'] at ht2; omega
          refine ⟨hi' r topIdx - t, by dsimp only [cHi, q'] at ht2 hq'_le hq'_bd ⊢; omega,
            by dsimp only [cLo, q'] at ht1 hq'_le hq'_bd ⊢; omega,
            by rw [List.length_rotate]; omega, (hget_rc t ht_le htlt (by rw [List.length_rotate]; omega)).symm⟩
      refine ⟨rc, rot, cLo, cHi,
        fun r => (T.orientedCycle_isCycleIn hR (hN.grounded r) (hN.avoids_center r)).reverse,
        fun r v => by
          dsimp only [rc, Cycle.reverse]
          rw [List.mem_reverse, T.orientedCycle_verts]
          exact T.mem_orientedVerts_iff hR (hN.grounded r) (hN.avoids_center r) v,
        fun r e => by
          dsimp only [rc, Cycle.reverse]
          rw [List.mem_reverse, List.mem_rotate]
          exact T.mem_orientedCycle_edges_iff hR (hN.grounded r) (hN.avoids_center r) e,
        fun r => by dsimp only [cLo, topIdx]; simp,
        fun r q => by
          have h1 := hb' r ⟨2 * w - 1 - q.1, by omega⟩
          have h2 := hhi_mono r ⟨2 * w - 1 - q.1, by omega⟩
          have h3 := (hb' r topIdx).2
          dsimp only [cLo, cHi, rc, Cycle.reverse]
          rw [List.length_reverse]
          exact ⟨by omega, by omega⟩,
        fun r q₁ q₂ hlt => by
          have hrev_lt : (⟨2 * w - 1 - q₂.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - q₁.1, by omega⟩ :=
            Fin.mk_lt_mk.mpr (by omega)
          have h1 := hs' r _ _ hrev_lt
          have h2 := hhi_mono r ⟨2 * w - 1 - q₁.1, by omega⟩
          have h3 := (hb' r ⟨2 * w - 1 - q₁.1, by omega⟩).1
          dsimp only [cLo, cHi]; omega,
        fun r i v => ?_, fun r i v => ?_⟩
      · rw [← htruncX_C_iff r i v]
        have hR2i : R2 ⟨2 * w - 1 - i.1, by omega⟩ = truncX i := by
          dsimp [R2]; rw [dite_eq_right (by have := i.2; omega)]; congr 1; exact Fin.ext (by dsimp only; have := i.2; omega)
        simpa only [hR2i] using hmatch r v ⟨i.1, by omega⟩
      · rw [← htruncY_C_iff r i v]
        have hR2i : R2 ⟨2 * w - 1 - (2 * w - 1 - i.1), by omega⟩ = truncY i := by
          dsimp [R2]; rw [dite_eq_left (by have := i.2; omega)]; congr 1; exact Fin.ext (by dsimp only; have := i.2; omega)
        simpa only [hR2i] using hmatch r v ⟨2 * w - 1 - i.1, by omega⟩
  exact ⟨{
    hw := rfl, hw_pos, xs, ys, pO, hpO_eq, hpO_path, hpO_disj,
    hpO_first := fun i => (hpO_ends i).1, hpO_last := fun i => (hpO_ends i).2,
    hxs_sub := hofFn_xs.symm ▸ hxs_sub, hys_sub := hofFn_ys.symm ▸ hys_sub,
    mid, hmid_lt, hmid_notC0, hradX, hradY,
    xLo, xHi, yLo, yHi, hxy_ord, hxy_ring_ord, hxy_mem_C, hxy_outer, hxy_not_inner,
    hxy_inner, hxy_closedInner, hxy_not_outer,
    truncX, truncY,
    htruncX_eq := fun _ => rfl, htruncY_eq := fun _ => rfl,
    htruncX_orth, htruncY_orth, htrunc_disj_XY,
    ringCyc := hring_data.choose,
    rot := hring_data.choose_spec.choose,
    cLo := hring_data.choose_spec.choose_spec.choose,
    cHi := hring_data.choose_spec.choose_spec.choose_spec.choose,
    hringCyc_isCycle := hring_data.choose_spec.choose_spec.choose_spec.choose_spec.1,
    hringCyc_verts := hring_data.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
    hringCyc_edges := hring_data.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1,
    hcLo_zero := hring_data.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1,
    hc_bounds := hring_data.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1,
    hc_strict := hring_data.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1,
    hc_mem_X := hring_data.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1,
    hc_mem_Y := hring_data.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2 }⟩

noncomputable def OrthTransData.build {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : IsOrthogonalPlanarTransaction T hR arcChoice hs hN P X Y) :
    OrthTransData T hR arcChoice hs hN P X Y P.paths.length :=
  Classical.choice (OrthTransData.exists_build T hS hR hCyl arcChoice hs hN hOT)

/-! ## Extracting a `(w_sub × 2p)`-mesh from `OrthTransData` -/

/-- Build a `(w_sub × 2p)`-mesh `M` in `S.graph` from any strictly monotone subsequence
`f : Fin w_sub → Fin w` (`0 < w_sub`) and `p` outer cycles `C (r₀ + 1), …, C (r₀ + p)` (`1 ≤ p`,
`r₀ + p < s`). Every vertex of `pO (f k)` in `CI_{r₀}` (indices `[xLo (f k) r₀, yHi (f k) r₀]`)
is a middle vertex on `M.vert k`, and every horizontal path `M.horiz j` is disjoint from `CI_{r₀}`. -/
@[expose] def OrthTransData.toMesh {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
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
            · have h0eq : (⟨0, hw_sub⟩ : Fin w_sub) = ⟨w_sub - 1, by omega⟩ := Fin.ext (by omega)
              have hfeq : (⟨(f ⟨0, hw_sub⟩).1, by omega⟩ : Fin (2 * w)) = ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ :=
                Fin.ext (congrArg (fun z => (f z).1) h0eq)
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
      let lo := D.cLo r ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩
      let hi := D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩
      let ov := (D.ringCyc r).verts.rotate (D.rot r)
      List.ofFn fun d : Fin (hi - lo + 1) =>
        ov[hi - d.1]'(by
          dsimp only [ov]; rw [List.length_rotate]
          have h1 := (D.hc_bounds r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩).2
          dsimp only [hi]; omega)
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
      D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - D.cHi r ⟨2 * w - 1 - (f k).1, by omega⟩
  qHi := fun k j =>
    if hj : j.1 < p then
      let r : Fin s := ⟨r₀ + p - j.1, by omega⟩
      D.cHi r ⟨(f k).1, by omega⟩ - D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩
    else
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - D.cLo r ⟨2 * w - 1 - (f k).1, by omega⟩

theorem OrthTransData.toMesh_isMesh {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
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
        (C ⟨r₀, by omega⟩)).verts) := by
  intro M
  have hL2 : ∀ r : Fin s, 2 ≤ (D.ringCyc r).verts.length := by
    intro r
    have h0 := D.hc_bounds r ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  have hc_le_X : ∀ (r : Fin s) {k₁ k₂ : Fin w_sub}, k₁ ≤ k₂ →
      D.cLo r ⟨(f k₁).1, by omega⟩ ≤ D.cHi r ⟨(f k₁).1, by omega⟩ ∧
      D.cHi r ⟨(f k₁).1, by omega⟩ ≤ D.cHi r ⟨(f k₂).1, by omega⟩ ∧
      D.cLo r ⟨(f k₁).1, by omega⟩ ≤ D.cLo r ⟨(f k₂).1, by omega⟩ := by
    intro r k₁ k₂ hle
    have hb1 := D.hc_bounds r ⟨(f k₁).1, by omega⟩
    have hb2 := D.hc_bounds r ⟨(f k₂).1, by omega⟩
    by_cases heq : k₁ = k₂
    · subst heq; exact ⟨hb1.1, le_rfl, le_rfl⟩
    · have hlt : (⟨(f k₁).1, by omega⟩ : Fin (2 * w)) < ⟨(f k₂).1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (hf (lt_of_le_of_ne hle heq))
      have hs' := D.hc_strict r hlt
      exact ⟨hb1.1, by omega, by omega⟩
  have hc_le_Y : ∀ (r : Fin s) {k₁ k₂ : Fin w_sub}, k₁ ≤ k₂ →
      D.cLo r ⟨2 * w - 1 - (f k₂).1, by omega⟩ ≤ D.cHi r ⟨2 * w - 1 - (f k₂).1, by omega⟩ ∧
      D.cHi r ⟨2 * w - 1 - (f k₂).1, by omega⟩ ≤ D.cHi r ⟨2 * w - 1 - (f k₁).1, by omega⟩ ∧
      D.cLo r ⟨2 * w - 1 - (f k₂).1, by omega⟩ ≤ D.cLo r ⟨2 * w - 1 - (f k₁).1, by omega⟩ := by
    intro r k₁ k₂ hle
    have hb1 := D.hc_bounds r ⟨2 * w - 1 - (f k₁).1, by omega⟩
    have hb2 := D.hc_bounds r ⟨2 * w - 1 - (f k₂).1, by omega⟩
    by_cases heq : k₁ = k₂
    · subst heq; exact ⟨hb2.1, le_rfl, le_rfl⟩
    · have hlt : (⟨2 * w - 1 - (f k₂).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (f k₁).1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by have := hf (lt_of_le_of_ne hle heq); omega)
      have hs' := D.hc_strict r hlt
      exact ⟨hb2.1, by omega, by omega⟩
  have hxy_le : ∀ (i : Fin w) {r₁ r₂ : Fin s}, r₁ ≤ r₂ →
      D.xLo i r₂ ≤ D.xLo i r₁ ∧ D.xHi i r₂ ≤ D.xHi i r₁ ∧
      D.yLo i r₁ ≤ D.yLo i r₂ ∧ D.yHi i r₁ ≤ D.yHi i r₂ := by
    intro i r₁ r₂ hle
    by_cases heq : r₁ = r₂
    · subst heq; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    · have hlt : r₁ < r₂ := lt_of_le_of_ne hle heq
      have h1 := D.hxy_ring_ord i hlt
      have ho1 := D.hxy_ord i r₁; have ho2 := D.hxy_ord i r₂
      omega
  have hhoriz_ring' : ∀ (j : Fin (2 * p)) (v : ℕ), v ∈ M.horiz j →
      (∀ hj : j.1 < p, v ∈ (C ⟨r₀ + p - j.1, by omega⟩).verts) ∧
      (∀ hj : ¬ j.1 < p, v ∈ (C ⟨r₀ + 1 + (j.1 - p), by omega⟩).verts) := by
    intro j v hv
    dsimp only [M, OrthTransData.toMesh] at hv
    constructor
    · intro hj; rw [dite_eq_left hj] at hv; simp only [List.mem_ofFn] at hv
      rcases hv with ⟨d, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem _))
    · intro hj; rw [dite_eq_right hj] at hv; simp only [List.mem_ofFn] at hv
      rcases hv with ⟨d, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem _))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- `M.vert k` is a simple path in `S.graph` with vertices `< S.graph.n`.
    intro k
    have hp_sl := pathSlice_isPathIn (D.hpO_path (f k)).1
      (lo := D.xLo (f k) ⟨r₀ + p, hrp⟩) (hi := D.yHi (f k) ⟨r₀ + p, hrp⟩)
      (by have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩; omega)
      (D.hxy_ord (f k) ⟨r₀ + p, hrp⟩).2.2.2.2
    exact ⟨path_isSimplePath hp_sl, hp_sl.2.2.2.1⟩
  · -- `M.horiz j` is a simple path in `S.graph` with vertices `< S.graph.n`.
    intro j
    dsimp only [M, OrthTransData.toMesh]
    split_ifs with hj
    · let r : Fin s := ⟨r₀ + p - j.1, by omega⟩
      have hrc := D.hringCyc_isCycle r
      have hnd_rot : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr hrc.2.2.1
      have hlo_le : D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ ≤ D.cHi r ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ :=
        (hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)).1.trans
          (hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)).2.1
      have hhi_lt : D.cHi r ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ < (D.ringCyc r).verts.length :=
        (D.hc_bounds r _).2
      refine ⟨⟨List.ne_nil_of_length_pos (by simp), ?_, ?_⟩, ?_⟩
      · rw [List.nodup_ofFn]; intro a b hab
        have := (hnd_rot.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
      · intro i hi
        simp only [List.length_ofFn] at hi
        simp only [List.getElem_ofFn]
        have hadj := cycle_adj_rot hrc (hL2 r) (D.rot r) (D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + i)
        have hi' : i + 1 < D.cHi r ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ - D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + 1 := hi
        have hm1 : (D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + i) % (D.ringCyc r).verts.length =
            D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + i := Nat.mod_eq_of_lt (by omega)
        have hm2 : (D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + i + 1) % (D.ringCyc r).verts.length =
            D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + (i + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simpa only [hm1, hm2] using hadj
      · intro v hv; simp only [List.mem_ofFn] at hv
        rcases hv with ⟨d, rfl⟩
        exact hrc.2.2.2.2.1 _ ((List.mem_rotate).mp (List.getElem_mem _))
    · let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      have hrc := D.hringCyc_isCycle r
      have hnd_rot : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr hrc.2.2.1
      have hlo_le : D.cLo r ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ ≤
          D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ :=
        (hc_le_Y r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)).1.trans
          (hc_le_Y r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)).2.1
      have hhi_lt : D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ < (D.ringCyc r).verts.length :=
        (D.hc_bounds r _).2
      refine ⟨⟨List.ne_nil_of_length_pos (by simp), ?_, ?_⟩, ?_⟩
      · rw [List.nodup_ofFn]; intro a b hab
        have := (hnd_rot.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
      · intro i hi
        simp only [List.length_ofFn] at hi
        simp only [List.getElem_ofFn]
        have hi' : i + 1 < D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ -
            D.cLo r ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ + 1 := hi
        have hadj := (cycle_adj_rot hrc (hL2 r) (D.rot r)
          (D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - (i + 1))).symm
        have hm1 : (D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - (i + 1)) % (D.ringCyc r).verts.length =
            D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - (i + 1) := Nat.mod_eq_of_lt (by omega)
        have hm2 : (D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - (i + 1) + 1) % (D.ringCyc r).verts.length =
            D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - i := by
          rw [show D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - (i + 1) + 1 =
              D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - i by omega, Nat.mod_eq_of_lt (by omega)]
        simpa only [hm1, hm2] using hadj
      · intro v hv; simp only [List.mem_ofFn] at hv
        rcases hv with ⟨d, rfl⟩
        exact hrc.2.2.2.2.1 _ ((List.mem_rotate).mp (List.getElem_mem _))
  · -- `M.vert` pairwise vertex-disjoint.
    intro k₁ k₂ hne v hv1 hv2
    dsimp only [M, OrthTransData.toMesh] at hv1 hv2
    rcases (pathSlice_verts_mem _ _ v).mp hv1 with ⟨_, _, _, hk1, rfl⟩
    rcases (pathSlice_verts_mem _ _ _).mp hv2 with ⟨_, _, _, hk2, heq⟩
    exact Set.disjoint_left.mp (D.hpO_disj (f k₁) (f k₂) (hf.injective.ne hne))
      (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
  · -- `M.horiz` pairwise vertex-disjoint!
    intro j₁ j₂ hne v hv1 hv2
    by_cases h1 : j₁.1 < p <;> by_cases h2 : j₂.1 < p
    · have hr_ne : (⟨r₀ + p - j₁.1, by omega⟩ : Fin s) ≠ ⟨r₀ + p - j₂.1, by omega⟩ :=
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega))
      exact Set.disjoint_left.mp (hN.disjoint _ _ hr_ne) ((hhoriz_ring' j₁ v hv1).1 h1) ((hhoriz_ring' j₂ v hv2).1 h2)
    · by_cases hsame : r₀ + p - j₁.1 = r₀ + 1 + (j₂.1 - p)
      · -- Same cycle: `X`-side interval `[cLo 0, cHi (w_sub-1)]` vs `Y`-side interval
        -- `[cLo (2w-1-(w_sub-1)), cHi (2w-1-0)]`!
        let r : Fin s := ⟨r₀ + p - j₁.1, by omega⟩
        have hr2 : (⟨r₀ + 1 + (j₂.1 - p), by omega⟩ : Fin s) = r := Fin.ext hsame.symm
        dsimp only [M, OrthTransData.toMesh] at hv1 hv2
        rw [dite_eq_left h1] at hv1; rw [dite_eq_right h2] at hv2
        simp only [List.mem_ofFn] at hv1 hv2
        rcases hv1 with ⟨d1, rfl⟩; rcases hv2 with ⟨d2, heq⟩
        have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup :=
          List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
        have hcong : ∀ {r' : Fin s} (hr' : r' = r) {t₁ t₂ : ℕ} (ht : t₁ = t₂)
            (ht1 : t₁ < ((D.ringCyc r').verts.rotate (D.rot r')).length)
            (ht2 : t₂ < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r').verts.rotate (D.rot r'))[t₁]'ht1 = ((D.ringCyc r).verts.rotate (D.rot r))[t₂]'ht2 := by
          rintro _ rfl _ _ rfl _ _; rfl
        have hhi_eq : D.cHi ⟨r₀ + 1 + (j₂.1 - p), by omega⟩ ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ =
            D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ := congrArg (fun x => D.cHi x _) hr2
        have hlo_eq : D.cLo ⟨r₀ + 1 + (j₂.1 - p), by omega⟩ ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ =
            D.cLo r ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ := congrArg (fun x => D.cLo x _) hr2
        have heq' : ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - d2.1]'(by
            rw [List.length_rotate]; have := (D.hc_bounds r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩).2; omega) =
            ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + d1.1]'(by
            rw [List.length_rotate]; have := (D.hc_bounds r ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩).2; have := hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _); have := d1.2; dsimp only [r] at *; omega) :=
          (hcong hr2 (by omega) _ _).symm.trans heq
        have hidx_eq : D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + d1.1 =
            D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - d2.1 :=
          ((hnd.getElem_inj_iff).mp heq').symm
        have hsep := D.hc_strict r (show (⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ : Fin (2 * w)) <
            ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hd1 := d1.2; have hd2 := d2.2
        have hcx := hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)
        have hcy := hc_le_Y r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)
        dsimp only [r] at hidx_eq hsep hhi_eq hlo_eq hcx hcy; omega
      · have hr_ne : (⟨r₀ + p - j₁.1, by omega⟩ : Fin s) ≠ ⟨r₀ + 1 + (j₂.1 - p), by omega⟩ :=
          fun h => hsame (congrArg Fin.val h)
        exact Set.disjoint_left.mp (hN.disjoint _ _ hr_ne) ((hhoriz_ring' j₁ v hv1).1 h1) ((hhoriz_ring' j₂ v hv2).2 h2)
    · by_cases hsame : r₀ + 1 + (j₁.1 - p) = r₀ + p - j₂.1
      · let r : Fin s := ⟨r₀ + p - j₂.1, by omega⟩
        have hr1 : (⟨r₀ + 1 + (j₁.1 - p), by omega⟩ : Fin s) = r := Fin.ext hsame
        dsimp only [M, OrthTransData.toMesh] at hv1 hv2
        rw [dite_eq_right h1] at hv1; rw [dite_eq_left h2] at hv2
        simp only [List.mem_ofFn] at hv1 hv2
        rcases hv1 with ⟨d1, rfl⟩; rcases hv2 with ⟨d2, heq⟩
        have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup :=
          List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
        have hcong : ∀ {r' : Fin s} (hr' : r' = r) {t₁ t₂ : ℕ} (ht : t₁ = t₂)
            (ht1 : t₁ < ((D.ringCyc r').verts.rotate (D.rot r')).length)
            (ht2 : t₂ < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r').verts.rotate (D.rot r'))[t₁]'ht1 = ((D.ringCyc r).verts.rotate (D.rot r))[t₂]'ht2 := by
          rintro _ rfl _ _ rfl _ _; rfl
        have hhi_eq : D.cHi ⟨r₀ + 1 + (j₁.1 - p), by omega⟩ ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ =
            D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ := congrArg (fun x => D.cHi x _) hr1
        have hlo_eq : D.cLo ⟨r₀ + 1 + (j₁.1 - p), by omega⟩ ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ =
            D.cLo r ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ := congrArg (fun x => D.cLo x _) hr1
        have heq' : ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + d2.1]'(by
            rw [List.length_rotate]; have := (D.hc_bounds r ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩).2; have := hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _); have := d2.2; dsimp only [r] at *; omega) =
            ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - d1.1]'(by
            rw [List.length_rotate]; have := (D.hc_bounds r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩).2; omega) :=
          heq.trans (hcong hr1 (by omega) _ _)
        have hidx_eq := (hnd.getElem_inj_iff).mp heq'
        have hsep := D.hc_strict r (show (⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ : Fin (2 * w)) <
            ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hd1 := d1.2; have hd2 := d2.2
        have hcx := hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)
        have hcy := hc_le_Y r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)
        dsimp only [r] at hidx_eq hsep hhi_eq hlo_eq hcx hcy; omega
      · have hr_ne : (⟨r₀ + 1 + (j₁.1 - p), by omega⟩ : Fin s) ≠ ⟨r₀ + p - j₂.1, by omega⟩ :=
          fun h => hsame (congrArg Fin.val h)
        exact Set.disjoint_left.mp (hN.disjoint _ _ hr_ne) ((hhoriz_ring' j₁ v hv1).2 h1) ((hhoriz_ring' j₂ v hv2).1 h2)
    · have hr_ne : (⟨r₀ + 1 + (j₁.1 - p), by omega⟩ : Fin s) ≠ ⟨r₀ + 1 + (j₂.1 - p), by omega⟩ :=
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := j₁.2; have := j₂.2; omega))
      exact Set.disjoint_left.mp (hN.disjoint _ _ hr_ne) ((hhoriz_ring' j₁ v hv1).2 h1) ((hhoriz_ring' j₂ v hv2).2 h2)
  · -- Bounds on `pLo, pHi, qLo, qHi`.
    intro k j
    dsimp only [M, OrthTransData.toMesh]
    split_ifs with hj
    · have h1 := hxy_le (f k) (show (⟨r₀ + p - j.1, by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have ho := D.hxy_ord (f k) ⟨r₀ + p - j.1, by omega⟩; have hot := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩
      have hc0 := hc_le_X ⟨r₀ + p - j.1, by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_X ⟨r₀ + p - j.1, by omega⟩ (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [pathSlice_length, List.length_ofFn]
      omega
    · have h1 := hxy_le (f k) (show (⟨r₀ + 1 + (j.1 - p), by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have ho := D.hxy_ord (f k) ⟨r₀ + 1 + (j.1 - p), by omega⟩; have hot := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩
      have hc0 := hc_le_Y ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_Y ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [pathSlice_length, List.length_ofFn]
      omega
  · -- `pHi k j₁ < pLo k j₂` for `j₁ < j₂`.
    intro k j₁ j₂ hlt
    dsimp only [M, OrthTransData.toMesh]
    split_ifs with h1 h2
    · have hrr : (⟨r₀ + p - j₂.1, by omega⟩ : Fin s) < ⟨r₀ + p - j₁.1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hord := (D.hxy_ring_ord (f k) hrr).1
      have hle := (hxy_le (f k) (show (⟨r₀ + p - j₁.1, by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))).1
      have ho := D.hxy_ord (f k) ⟨r₀ + p - j₁.1, by omega⟩
      omega
    · have ho1 := D.hxy_ord (f k) ⟨r₀ + p - j₁.1, by omega⟩
      have ho2 := D.hxy_ord (f k) ⟨r₀ + 1 + (j₂.1 - p), by omega⟩
      have hle := (hxy_le (f k) (show (⟨r₀ + p - j₁.1, by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))).1
      omega
    · omega
    · have hrr : (⟨r₀ + 1 + (j₁.1 - p), by omega⟩ : Fin s) < ⟨r₀ + 1 + (j₂.1 - p), by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hord := (D.hxy_ring_ord (f k) hrr).2
      have ho1 := D.hxy_ord (f k) ⟨r₀ + 1 + (j₁.1 - p), by omega⟩
      have hot := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩
      have hle := (hxy_le (f k) (show (⟨r₀ + 1 + (j₁.1 - p), by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))).1
      omega
  · -- `qHi k₁ j < qLo k₂ j` for `k₁ < k₂`.
    intro j k₁ k₂ hlt
    dsimp only [M, OrthTransData.toMesh]
    split_ifs with hj
    · have hs' := D.hc_strict ⟨r₀ + p - j.1, by omega⟩ (show (⟨(f k₁).1, by omega⟩ : Fin (2 * w)) < ⟨(f k₂).1, by omega⟩ from Fin.mk_lt_mk.mpr (hf hlt))
      have hc0 := hc_le_X ⟨r₀ + p - j.1, by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k₁ from Nat.zero_le _)
      omega
    · have hs' := D.hc_strict ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨2 * w - 1 - (f k₂).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (f k₁).1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by have := hf hlt; omega))
      have hc0 := hc_le_Y ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k₁ from Nat.zero_le _)
      have hb1 := D.hc_bounds ⟨r₀ + 1 + (j.1 - p), by omega⟩ ⟨2 * w - 1 - (f k₁).1, by omega⟩
      have hb2 := D.hc_bounds ⟨r₀ + 1 + (j.1 - p), by omega⟩ ⟨2 * w - 1 - (f k₂).1, by omega⟩
      omega
  · -- Start/end of `M.vert k`.
    intro k _
    dsimp only [M, OrthTransData.toMesh]
    have hlt0 : (0 : ℕ) < p := by omega
    have hnot : ¬ (2 * p - 1 < p) := by omega
    simp only [hlt0, hnot, ↓reduceDIte, pathSlice_length]
    have h1 : (⟨r₀ + p - 0, by omega⟩ : Fin s) = ⟨r₀ + p, hrp⟩ := Fin.ext (by simp)
    have h2 : (⟨r₀ + 1 + (2 * p - 1 - p), by omega⟩ : Fin s) = ⟨r₀ + p, hrp⟩ := Fin.ext (by dsimp; omega)
    have ho := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩
    rw [h1, h2]
    exact ⟨Nat.sub_self _, by omega⟩
  · -- Start/end of `M.horiz j`.
    intro j _
    dsimp only [M, OrthTransData.toMesh]
    split_ifs with hj
    · simp only [Nat.sub_self, List.length_ofFn, true_and]
      have hlo := (hc_le_X ⟨r₀ + p - j.1, by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _))
      omega
    · simp only [Nat.sub_self, List.length_ofFn, true_and]
      have hlo := (hc_le_Y ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _))
      omega
  · -- `(M.vert k)[t] ∈ M.horiz j ↔ pLo k j ≤ t ∧ t ≤ pHi k j`.
    intro k j t ht
    have ht_len : t < D.yHi (f k) ⟨r₀ + p, hrp⟩ - D.xLo (f k) ⟨r₀ + p, hrp⟩ + 1 := by
      simpa [M, OrthTransData.toMesh, pathSlice_length] using ht
    have ht_get : (M.vert k)[t]'ht = (D.pO (f k)).verts[D.xLo (f k) ⟨r₀ + p, hrp⟩ + t]'(by
        have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩; omega) := by
      simp [M, OrthTransData.toMesh, pathSlice_getElem]
    rw [ht_get]
    dsimp only [M, OrthTransData.toMesh]
    split_ifs with hj
    · let r : Fin s := ⟨r₀ + p - j.1, by omega⟩
      have hle := hxy_le (f k) (show r ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have hor := D.hxy_ord (f k) r
      have hc0 := hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_X r (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      constructor
      · intro hmem
        simp only [List.mem_ofFn] at hmem
        rcases hmem with ⟨d, heq⟩
        have hCr : (D.pO (f k)).verts[D.xLo (f k) ⟨r₀ + p, hrp⟩ + t]'(by have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩; omega) ∈ (C r).verts := by
          rw [← heq]; exact (D.hringCyc_verts r _).mp ((List.mem_rotate).mp (List.getElem_mem _))
        rcases (D.hxy_mem_C (f k) r _ _).mp hCr with hX | hY
        · dsimp only [r] at hX hle; omega
        · exfalso
          obtain ⟨tY, htY1, htY2, htYlt, heqY⟩ := (D.hc_mem_Y r (f k) _).mp ⟨_, hY.1, hY.2, _, rfl⟩
          have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
          have hidx := (hnd.getElem_inj_iff).mp (heq.trans heqY.symm)
          have hsep := D.hc_strict r (show (⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ : Fin (2 * w)) <
              ⟨2 * w - 1 - (f k).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          have hd := d.2; dsimp only [r] at hidx htY1 hsep hc0 hc1; omega
      · intro htr
        have htr1 : D.xLo (f k) r ≤ D.xLo (f k) ⟨r₀ + p, hrp⟩ + t ∧ D.xLo (f k) ⟨r₀ + p, hrp⟩ + t ≤ D.xHi (f k) r := by
          dsimp only [r] at hle hor ⊢; omega
        obtain ⟨tX, htX1, htX2, htXlt, heqX⟩ := (D.hc_mem_X r (f k) _).mp ⟨_, htr1.1, htr1.2, _, rfl⟩
        simp only [List.mem_ofFn]
        refine ⟨⟨tX - D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩, by dsimp only [r] at htX1 htX2 hc0 hc1 ⊢; omega⟩, ?_⟩
        convert heqX using 2; dsimp only [r] at htX1 htX2 hc0 hc1 ⊢; omega
    · let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      have hle := hxy_le (f k) (show r ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have hor := D.hxy_ord (f k) r
      have hc0 := hc_le_Y r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_Y r (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      constructor
      · intro hmem
        simp only [List.mem_ofFn] at hmem
        rcases hmem with ⟨d, heq⟩
        have hCr : (D.pO (f k)).verts[D.xLo (f k) ⟨r₀ + p, hrp⟩ + t]'(by have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩; omega) ∈ (C r).verts := by
          rw [← heq]; exact (D.hringCyc_verts r _).mp ((List.mem_rotate).mp (List.getElem_mem _))
        rcases (D.hxy_mem_C (f k) r _ _).mp hCr with hX | hY
        · exfalso
          obtain ⟨tX, htX1, htX2, htXlt, heqX⟩ := (D.hc_mem_X r (f k) _).mp ⟨_, hX.1, hX.2, _, rfl⟩
          have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
          have hidx := (hnd.getElem_inj_iff).mp (heq.trans heqX.symm)
          have hsep := D.hc_strict r (show (⟨(f k).1, by omega⟩ : Fin (2 * w)) <
              ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          have hd := d.2; dsimp only [r] at hidx htX2 hsep hc0 hc1; omega
        · dsimp only [r] at hY hle; omega
      · intro htr
        have htr1 : D.yLo (f k) r ≤ D.xLo (f k) ⟨r₀ + p, hrp⟩ + t ∧ D.xLo (f k) ⟨r₀ + p, hrp⟩ + t ≤ D.yHi (f k) r := by
          dsimp only [r] at hle hor ⊢; omega
        obtain ⟨tY, htY1, htY2, htYlt, heqY⟩ := (D.hc_mem_Y r (f k) _).mp ⟨_, htr1.1, htr1.2, _, rfl⟩
        simp only [List.mem_ofFn]
        refine ⟨⟨D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - tY, by dsimp only [r] at htY1 htY2 hc0 hc1 ⊢; omega⟩, ?_⟩
        convert heqY using 2; dsimp only [r] at htY1 htY2 hc0 hc1 ⊢; omega
  · -- `(M.horiz j)[t] ∈ M.vert k ↔ qLo k j ≤ t ∧ t ≤ qHi k j`.
    intro k j t ht
    dsimp only [M, OrthTransData.toMesh] at ht ⊢
    split_ifs with hj
    · simp only [hj, ↓reduceDIte] at ht
      let r : Fin s := ⟨r₀ + p - j.1, by omega⟩
      have hle := hxy_le (f k) (show r ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have hor := D.hxy_ord (f k) r
      have hc0 := hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_X r (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [List.length_ofFn] at ht
      simp only [List.getElem_ofFn, pathSlice_verts_mem]
      constructor
      · rintro ⟨m, hm1, hm2, hmlt, heq⟩
        have hCr : (D.pO (f k)).verts[m]'hmlt ∈ (C r).verts := by
          rw [heq]; exact (D.hringCyc_verts r _).mp ((List.mem_rotate).mp (List.getElem_mem _))
        have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
        rcases (D.hxy_mem_C (f k) r m hmlt).mp hCr with hX | hY
        · obtain ⟨tX, htX1, htX2, htXlt, heqX⟩ := (D.hc_mem_X r (f k) _).mp ⟨m, hX.1, hX.2, hmlt, rfl⟩
          have hidx := (hnd.getElem_inj_iff).mp (heq.symm.trans heqX.symm)
          dsimp only [r] at htX1 htX2 hc0 hidx; omega
        · exfalso
          obtain ⟨tY, htY1, htY2, htYlt, heqY⟩ := (D.hc_mem_Y r (f k) _).mp ⟨m, hY.1, hY.2, hmlt, rfl⟩
          have hidx := (hnd.getElem_inj_iff).mp (heq.symm.trans heqY.symm)
          have hsep := D.hc_strict r (show (⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ : Fin (2 * w)) <
              ⟨2 * w - 1 - (f k).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          dsimp only [r] at hidx htY1 hsep hc0 hc1; omega
      · intro htr
        have htr1 : D.cLo r ⟨(f k).1, by omega⟩ ≤ D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + t ∧
            D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + t ≤ D.cHi r ⟨(f k).1, by omega⟩ := by
          dsimp only [r] at hc0 ⊢; omega
        obtain ⟨m, hm1, hm2, hmlt, heq⟩ := (D.hc_mem_X r (f k) _).mpr ⟨_, htr1.1, htr1.2, _, rfl⟩
        exact ⟨m, by dsimp only [r] at hle hor hm1 hm2; omega, by dsimp only [r] at hle hor hm1 hm2; omega, hmlt, heq⟩
    · simp only [hj, ↓reduceDIte] at ht
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      have hle := hxy_le (f k) (show r ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have hor := D.hxy_ord (f k) r
      have hc0 := hc_le_Y r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_Y r (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [List.length_ofFn] at ht
      simp only [List.getElem_ofFn, pathSlice_verts_mem]
      constructor
      · rintro ⟨m, hm1, hm2, hmlt, heq⟩
        have hCr : (D.pO (f k)).verts[m]'hmlt ∈ (C r).verts := by
          rw [heq]; exact (D.hringCyc_verts r _).mp ((List.mem_rotate).mp (List.getElem_mem _))
        have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
        rcases (D.hxy_mem_C (f k) r m hmlt).mp hCr with hX | hY
        · exfalso
          obtain ⟨tX, htX1, htX2, htXlt, heqX⟩ := (D.hc_mem_X r (f k) _).mp ⟨m, hX.1, hX.2, hmlt, rfl⟩
          have hidx := (hnd.getElem_inj_iff).mp (heq.symm.trans heqX.symm)
          have hsep := D.hc_strict r (show (⟨(f k).1, by omega⟩ : Fin (2 * w)) <
              ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          dsimp only [r] at hidx htX2 hsep hc0 hc1; omega
        · obtain ⟨tY, htY1, htY2, htYlt, heqY⟩ := (D.hc_mem_Y r (f k) _).mp ⟨m, hY.1, hY.2, hmlt, rfl⟩
          have hidx := (hnd.getElem_inj_iff).mp (heq.symm.trans heqY.symm)
          dsimp only [r] at htY1 htY2 hc0 hc1 hidx; omega
      · intro htr
        have htr1 : D.cLo r ⟨2 * w - 1 - (f k).1, by omega⟩ ≤ D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - t ∧
            D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - t ≤ D.cHi r ⟨2 * w - 1 - (f k).1, by omega⟩ := by
          dsimp only [r] at hc0 hc1 ⊢; omega
        obtain ⟨m, hm1, hm2, hmlt, heq⟩ := (D.hc_mem_Y r (f k) _).mpr ⟨_, htr1.1, htr1.2, _, rfl⟩
        exact ⟨m, by dsimp only [r] at hle hor hm1 hm2; omega, by dsimp only [r] at hle hor hm1 hm2; omega, hmlt, heq⟩
  · -- Middle-vertex property for `t ∈ [xLo (f k) r₀, yHi (f k) r₀]`!
    intro k t ht h1 h2
    have h01 := D.hxy_ring_ord (f k) (show (⟨r₀, by omega⟩ : Fin s) < ⟨r₀ + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have h1top := hxy_le (f k) (show (⟨r₀ + 1, by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
    have ho0 := D.hxy_ord (f k) ⟨r₀, by omega⟩
    have ho1 := D.hxy_ord (f k) ⟨r₀ + 1, by omega⟩
    refine ⟨t - D.xLo (f k) ⟨r₀ + p, hrp⟩, by simp [M, OrthTransData.toMesh, pathSlice_length]; omega, ?_, ?_, ?_⟩
    · dsimp only [M, OrthTransData.toMesh]
      rw [dite_eq_left (by omega : p - 1 < p)]
      have hr : (⟨r₀ + p - (p - 1), by omega⟩ : Fin s) = ⟨r₀ + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr]; omega
    · dsimp only [M, OrthTransData.toMesh]
      rw [dite_eq_right (by omega : ¬ p < p)]
      have hr : (⟨r₀ + 1 + (p - p), by omega⟩ : Fin s) = ⟨r₀ + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr]; omega
    · simp only [M, OrthTransData.toMesh, pathSlice_getElem]
      congr 1; omega
  · -- Horizontal paths avoid `CI_{r₀}`!
    intro j v hv hvCI
    by_cases hj : j.1 < p
    · have hCv := (hhoriz_ring' j v hv).1 hj
      exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN
        (show (⟨r₀, by omega⟩ : Fin s) < ⟨r₀ + p - j.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1 hvCI (Or.inr hCv)
    · have hCv := (hhoriz_ring' j v hv).2 hj
      exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN
        (show (⟨r₀, by omega⟩ : Fin s) < ⟨r₀ + 1 + (j.1 - p), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1 hvCI (Or.inr hCv)

end

end Wall

end MinorDecomp
