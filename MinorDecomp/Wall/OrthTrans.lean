module

public import MinorDecomp.Wall.Strip
public import MinorDecomp.Wall.MeshIntervals
public import MinorDecomp.Nest.Lemma103
import MinorDecomp.Wall.CrossesClique
import MinorDecomp.Planar.Statement
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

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


/-! ## Shared stage-by-stage builders for planar (`revY = true`) and crosscap (`revY = false`) -/

@[expose] public section

/-- Slot index in `Fin (2 * w)` assigned to the `Y`-side of path `i`:
reversed (`2 * w - 1 - i`) for planar transactions, forward (`w + i`) for crosscap transactions. -/
def orthYSlot (revY : Bool) (w : ℕ) (i : Fin w) : Fin (2 * w) :=
  if revY then ⟨2 * w - 1 - i.1, by omega⟩ else ⟨w + i.1, by omega⟩

/-- Stage 1: oriented paths `pO : Fin w → Path` from `xs i ∈ X` to `ys i ∈ Y`. -/
structure OrthOrientedCore {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Transaction) (w : ℕ) (xs ys : Fin w → ℕ) where
  hw : w = P.paths.length
  pO : Fin w → Path
  hpO_eq : ∀ i : Fin w, pO i = P.paths[i.1]'(by omega) ∨ pO i = (P.paths[i.1]'(by omega)).reverse
  hpO_path : ∀ i : Fin w,
    (pO i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    ∀ v ∈ (pO i).inner, v ∉ S.sites
  hpO_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → Disjoint {v | v ∈ (pO i₁).verts} {v | v ∈ (pO i₂).verts}
  hpO_first : ∀ i : Fin w, (pO i).first = xs i
  hpO_last : ∀ i : Fin w, (pO i).last = ys i
  hpO_orth : ∀ i : Fin w, IsOrthogonalTransactionPath T hR arcChoice hs hN (pO i)

/-- Stage 2: midpoints and `X`/`Y` contact intervals on every path and cycle. -/
structure OrthRayCore {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {w : ℕ} {xs ys : Fin w → ℕ}
    (O : OrthOrientedCore T hR arcChoice hs hN P w xs ys) where
  mid : Fin w → ℕ
  hmid_lt : ∀ i : Fin w, mid i < (O.pO i).verts.length
  hmid_notC0 : ∀ i : Fin w, (O.pO i).verts[mid i]'(hmid_lt i) ∉ (C ⟨0, hs⟩).verts
  hradX : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
    (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C
    (pathSlice (O.pO i) 0 (mid i) (Nat.zero_le _) (hmid_lt i))
  hradY : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
    (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C
    (pathSlice (O.pO i) (mid i) ((O.pO i).verts.length - 1)
      (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse
  xLo : Fin w → Fin s → ℕ
  xHi : Fin w → Fin s → ℕ
  bLo : Fin w → Fin s → ℕ
  bHi : Fin w → Fin s → ℕ
  yLo : Fin w → Fin s → ℕ
  yHi : Fin w → Fin s → ℕ
  hyLo_eq : ∀ i r, yLo i r = (O.pO i).verts.length - 1 - bHi i r
  hyHi_eq : ∀ i r, yHi i r = (O.pO i).verts.length - 1 - bLo i r
  hb01_le : ∀ i r, bLo i r ≤ bHi i r
  hb1_lt : ∀ i r, bHi i r < (O.pO i).verts.length - mid i
  hx_edge : ∀ (i : Fin w) (r : Fin s) (k : Fin (pathSlice (O.pO i) 0 (mid i) (Nat.zero_le _) (hmid_lt i)).edges.length),
    (pathSlice (O.pO i) 0 (mid i) (Nat.zero_le _) (hmid_lt i)).edges[k] ∈ (C r).edges ↔
      xLo i r ≤ k.1 ∧ k.1 < xHi i r
  hy_vert : ∀ (i : Fin w) (r : Fin s)
      (k : Fin ((pathSlice (O.pO i) (mid i) ((O.pO i).verts.length - 1)
        (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).verts.length),
    ((pathSlice (O.pO i) (mid i) ((O.pO i).verts.length - 1)
      (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).verts[k] ∈ (C r).verts ↔
      bLo i r ≤ k.1 ∧ k.1 ≤ bHi i r
  hy_edge : ∀ (i : Fin w) (r : Fin s)
      (k : Fin ((pathSlice (O.pO i) (mid i) ((O.pO i).verts.length - 1)
        (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).edges.length),
    ((pathSlice (O.pO i) (mid i) ((O.pO i).verts.length - 1)
      (by have := hmid_lt i; omega) (by have := hmid_lt i; omega)).reverse).edges[k] ∈ (C r).edges ↔
      bLo i r ≤ k.1 ∧ k.1 < bHi i r
  hxy_ord : ∀ (i : Fin w) (r : Fin s),
    xLo i r ≤ xHi i r ∧ xHi i r < mid i ∧ mid i < yLo i r ∧ yLo i r ≤ yHi i r ∧
    yHi i r < (O.pO i).verts.length
  hxy_ring_ord : ∀ (i : Fin w) {r₁ r₂ : Fin s}, r₁ < r₂ →
    xHi i r₂ < xLo i r₁ ∧ yHi i r₁ < yLo i r₂
  hxy_mem_C : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (O.pO i).verts.length),
    (O.pO i).verts[k]'hk ∈ (C r).verts ↔
      (xLo i r ≤ k ∧ k ≤ xHi i r) ∨ (yLo i r ≤ k ∧ k ≤ yHi i r)
  hxy_outer : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (O.pO i).verts.length),
    (k ≤ xLo i r ∨ yHi i r ≤ k) →
      (O.pO i).verts[k]'hk ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts
  hxy_not_inner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (O.pO i).verts.length),
    (k < xLo i r ∨ yHi i r < k) →
      (O.pO i).verts[k]'hk ∉ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts
  hxy_inner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (O.pO i).verts.length),
    (xHi i r ≤ k ∧ k ≤ yLo i r) →
      (O.pO i).verts[k]'hk ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts
  hxy_closedInner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (O.pO i).verts.length),
    (xLo i r ≤ k ∧ k ≤ yHi i r) →
      (O.pO i).verts[k]'hk ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts
  hxy_not_outer : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (O.pO i).verts.length),
    (xHi i r < k ∧ k < yLo i r) →
      (O.pO i).verts[k]'hk ∉ ((T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).union (C r).toSubgraph).verts

/-- Stage 3: the `2w` pairwise vertex-disjoint truncated radial paths. -/
structure OrthTruncCore {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {w : ℕ} {xs ys : Fin w → ℕ}
    {O : OrthOrientedCore T hR arcChoice hs hN P w xs ys}
    (Q : OrthRayCore O) where
  truncX : Fin w → Path
  truncY : Fin w → Path
  htruncX_eq : ∀ i : Fin w,
    truncX i = pathSlice (O.pO i) 0 (Q.xHi i ⟨0, hs⟩) (Nat.zero_le _) (by have := Q.hxy_ord i ⟨0, hs⟩; omega)
  htruncY_eq : ∀ i : Fin w,
    truncY i = (pathSlice (O.pO i) (Q.yLo i ⟨0, hs⟩) ((O.pO i).verts.length - 1)
      (by have := Q.hxy_ord i ⟨0, hs⟩; omega) (by have := Q.hxy_ord i ⟨0, hs⟩; omega)).reverse
  htruncX_orth : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
    (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (truncX i)
  htruncY_orth : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
    (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (truncY i)
  htrunc_disj_XY : ∀ i j : Fin w, Disjoint {v | v ∈ (truncX i).verts} {v | v ∈ (truncY j).verts}
  htruncX_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → Disjoint {v | v ∈ (truncX i₁).verts} {v | v ∈ (truncX i₂).verts}
  htruncY_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → Disjoint {v | v ∈ (truncY i₁).verts} {v | v ∈ (truncY i₂).verts}
  htruncX_first : ∀ i : Fin w, (truncX i).first = xs i
  htruncY_first : ∀ i : Fin w, (truncY i).first = ys i
  htruncX_C_iff : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
    (v ∈ (truncX i).verts ∧ v ∈ (C r).verts) ↔
      ∃ k, Q.xLo i r ≤ k ∧ k ≤ Q.xHi i r ∧ ∃ hk : k < (O.pO i).verts.length, (O.pO i).verts[k]'hk = v
  htruncY_C_iff : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
    (v ∈ (truncY i).verts ∧ v ∈ (C r).verts) ↔
      ∃ k, Q.yLo i r ≤ k ∧ k ≤ Q.yHi i r ∧ ∃ hk : k < (O.pO i).verts.length, (O.pO i).verts[k]'hk = v

/-- Stage 4: consistently oriented cycles `ringCyc r` and cyclic contact intervals `cLo, cHi`. -/
structure OrthRingCore {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {w : ℕ} {xs ys : Fin w → ℕ}
    {O : OrthOrientedCore T hR arcChoice hs hN P w xs ys}
    (Q : OrthRayCore O) (hw_pos : 0 < w) (revY : Bool) where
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
    (∃ k, Q.xLo i r ≤ k ∧ k ≤ Q.xHi i r ∧ ∃ hk : k < (O.pO i).verts.length, (O.pO i).verts[k]'hk = v) ↔
      ∃ t, cLo r ⟨i.1, by omega⟩ ≤ t ∧ t ≤ cHi r ⟨i.1, by omega⟩ ∧
        ∃ ht : t < ((ringCyc r).verts.rotate (rot r)).length, ((ringCyc r).verts.rotate (rot r))[t]'ht = v
  hc_mem_Y : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
    (∃ k, Q.yLo i r ≤ k ∧ k ≤ Q.yHi i r ∧ ∃ hk : k < (O.pO i).verts.length, (O.pO i).verts[k]'hk = v) ↔
      ∃ t, cLo r (orthYSlot revY w i) ≤ t ∧ t ≤ cHi r (orthYSlot revY w i) ∧
        ∃ ht : t < ((ringCyc r).verts.rotate (rot r)).length, ((ringCyc r).verts.rotate (rot r))[t]'ht = v

/-- Common view of `OrthTransData` (`revY = true`) and `CrosscapOrthTransData` (`revY = false`)
for the shared `toMesh_isMesh` proof. -/
structure OrthMeshView {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) (w : ℕ) (revY : Bool) where
  hw_pos : 0 < w
  pO : Fin w → Path
  hpO_path : ∀ i : Fin w,
    (pO i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    ∀ v ∈ (pO i).inner, v ∉ S.sites
  hpO_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → Disjoint {v | v ∈ (pO i₁).verts} {v | v ∈ (pO i₂).verts}
  mid : Fin w → ℕ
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
  ringCyc : Fin s → Cycle
  hringCyc_isCycle : ∀ r : Fin s, (ringCyc r).IsCycleIn S.graph
  hringCyc_verts : ∀ (r : Fin s) (v : ℕ), v ∈ (ringCyc r).verts ↔ v ∈ (C r).verts
  rot : Fin s → ℕ
  cLo : Fin s → Fin (2 * w) → ℕ
  cHi : Fin s → Fin (2 * w) → ℕ
  hc_bounds : ∀ (r : Fin s) (q : Fin (2 * w)), cLo r q ≤ cHi r q ∧ cHi r q < (ringCyc r).verts.length
  hc_strict : ∀ (r : Fin s) {q₁ q₂ : Fin (2 * w)}, q₁ < q₂ → cHi r q₁ < cLo r q₂
  hc_mem_X : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
    (∃ k, xLo i r ≤ k ∧ k ≤ xHi i r ∧ ∃ hk : k < (pO i).verts.length, (pO i).verts[k]'hk = v) ↔
      ∃ t, cLo r ⟨i.1, by omega⟩ ≤ t ∧ t ≤ cHi r ⟨i.1, by omega⟩ ∧
        ∃ ht : t < ((ringCyc r).verts.rotate (rot r)).length, ((ringCyc r).verts.rotate (rot r))[t]'ht = v
  hc_mem_Y : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
    (∃ k, yLo i r ≤ k ∧ k ≤ yHi i r ∧ ∃ hk : k < (pO i).verts.length, (pO i).verts[k]'hk = v) ↔
      ∃ t, cLo r (orthYSlot revY w i) ≤ t ∧ t ≤ cHi r (orthYSlot revY w i) ∧
        ∃ ht : t < ((ringCyc r).verts.rotate (rot r)).length, ((ringCyc r).verts.rotate (rot r))[t]'ht = v

/-- Shared `(w_sub × 2p)`-mesh definition for `OrthMeshView` (`revY = true` matches
`OrthTransData.toMesh`, `revY = false` matches `CrosscapOrthTransData.toMesh`). -/
def OrthMeshView.toMesh {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthMeshView T hR arcChoice hs hN w revY)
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
    else if revY then
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      let lo := D.cLo r ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩
      let hi := D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩
      let ov := (D.ringCyc r).verts.rotate (D.rot r)
      List.ofFn fun d : Fin (hi - lo + 1) =>
        ov[hi - d.1]'(by
          dsimp only [ov]; rw [List.length_rotate]
          have h1 := (D.hc_bounds r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩).2
          dsimp only [hi]; omega)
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
    else if revY then
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - D.cHi r ⟨2 * w - 1 - (f k).1, by omega⟩
    else
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      D.cLo r ⟨w + (f k).1, by omega⟩ - D.cLo r ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩
  qHi := fun k j =>
    if hj : j.1 < p then
      let r : Fin s := ⟨r₀ + p - j.1, by omega⟩
      D.cHi r ⟨(f k).1, by omega⟩ - D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩
    else if revY then
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - D.cLo r ⟨2 * w - 1 - (f k).1, by omega⟩
    else
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      D.cHi r ⟨w + (f k).1, by omega⟩ - D.cLo r ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩

end

public section

/-- Stage 1 builder: orient each path of `P` from `xs i` to `ys i`. -/
def OrthOrientedCore.build {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw : w = P.paths.length)
    (xs ys : Fin w → ℕ)
    (hxs_mem : ∀ i : Fin w, xs i ∈ X) (hys_mem : ∀ i : Fin w, ys i ∈ Y)
    (hXY_disj : Disjoint {v | v ∈ X} {v | v ∈ Y})
    (hP_paths : ∀ Q ∈ P.paths, Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ Q.inner, v ∉ S.sites)
    (hP_disj : ∀ i₁ i₂ : Fin P.paths.length, i₁ ≠ i₂ →
      ∀ v ∈ (P.paths[i₁.1]'i₁.2).verts, v ∉ (P.paths[i₂.1]'i₂.2).verts)
    (hends : ∀ i : Fin w,
      ((P.paths[i.1]'(by omega)).first = xs i ∧ (P.paths[i.1]'(by omega)).last = ys i) ∨
      ((P.paths[i.1]'(by omega)).first = ys i ∧ (P.paths[i.1]'(by omega)).last = xs i))
    (hP_orth : ∀ p ∈ P.paths, IsOrthogonalTransactionPath T hR arcChoice hs hN p) :
    OrthOrientedCore T hR arcChoice hs hN P w xs ys := by
  classical
  let pO : Fin w → Path := fun i =>
    if (P.paths[i.1]'(by omega)).first = xs i then P.paths[i.1]'(by omega) else (P.paths[i.1]'(by omega)).reverse
  have hpO_eq : ∀ i : Fin w, pO i = P.paths[i.1]'(by omega) ∨ pO i = (P.paths[i.1]'(by omega)).reverse := fun i => by
    dsimp only [pO]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hpO_path : ∀ i : Fin w,
      (pO i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ∀ v ∈ (pO i).inner, v ∉ S.sites := fun i => by
    have hPi := hP_paths (P.paths[i.1]'(by omega)) (List.getElem_mem _)
    rcases hpO_eq i with h | h
    · exact h ▸ hPi
    · rw [h]
      refine ⟨Path.reverse_isPathIn hPi.1, fun v hv => hPi.2 v ?_⟩
      have hv' := (mem_path_inner_iff' (Path.reverse_isPathIn hPi.1).1 (Path.reverse_isPathIn hPi.1).2.1 v).mp hv
      rw [Path.reverse_first hPi.1.1, Path.reverse_last hPi.1.1] at hv'
      exact (mem_path_inner_iff' hPi.1.1 hPi.1.2.1 v).mpr ⟨List.mem_reverse.mp hv'.1, hv'.2.2, hv'.2.1⟩
  have hpO_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ →
      Disjoint {v | v ∈ (pO i₁).verts} {v | v ∈ (pO i₂).verts} := fun i₁ i₂ hne => by
    rw [Set.disjoint_left]; intro v hv1 hv2
    have h1 : v ∈ (P.paths[i₁.1]'(by omega)).verts := by
      rcases hpO_eq i₁ with h | h <;> rw [h] at hv1
      · exact hv1
      · exact List.mem_reverse.mp hv1
    have h2 : v ∈ (P.paths[i₂.1]'(by omega)).verts := by
      rcases hpO_eq i₂ with h | h <;> rw [h] at hv2
      · exact hv2
      · exact List.mem_reverse.mp hv2
    exact hP_disj ⟨i₁.1, by omega⟩ ⟨i₂.1, by omega⟩ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this))) v h1 h2
  have hpO_ends : ∀ i : Fin w, (pO i).first = xs i ∧ (pO i).last = ys i := fun i => by
    have hne := (hP_paths (P.paths[i.1]'(by omega)) (List.getElem_mem _)).1.1
    dsimp only [pO]; split_ifs with hf
    · rcases hends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact (Set.disjoint_left.mp hXY_disj (hxs_mem i) ((hf.symm.trans h1) ▸ hys_mem i)).elim
    · rcases hends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hf h1).elim
      · rw [Path.reverse_first hne, Path.reverse_last hne]; exact ⟨h2, h1⟩
  have hpO_orth : ∀ i : Fin w, IsOrthogonalTransactionPath T hR arcChoice hs hN (pO i) := fun i => by
    have hO := hP_orth (P.paths[i.1]'(by omega)) (List.getElem_mem _)
    rcases hpO_eq i with h | h <;> rw [h]
    · exact hO
    · exact isOrthogonalTransactionPath_reverse T hR arcChoice hs hN
        (hP_paths (P.paths[i.1]'(by omega)) (List.getElem_mem _)).1 hO
  exact ⟨hw, pO, hpO_eq, hpO_path, hpO_disj, fun i => (hpO_ends i).1, fun i => (hpO_ends i).2, hpO_orth⟩

/-- Per-path ray decomposition over opaque `p`, `m`, `xLo`, `xHi`, `bLo`, `bHi`. -/
private lemma orth_ray_one_path {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (p : Path) (m : ℕ) (hm : m < p.verts.length)
    (hm_notC0 : p.verts[m]'hm ∉ (C ⟨0, hs⟩).verts)
    (hradX : T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C
      (pathSlice p 0 m (Nat.zero_le _) hm))
    (hradY : T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C
      (pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse)
    (xLo xHi bLo bHi : Fin s → ℕ)
    (hx_spec : ∀ r : Fin s, xLo r ≤ xHi r ∧ xHi r < (pathSlice p 0 m (Nat.zero_le _) hm).verts.length ∧
      (∀ k : Fin (pathSlice p 0 m (Nat.zero_le _) hm).verts.length,
        (pathSlice p 0 m (Nat.zero_le _) hm).verts[k] ∈ (C r).verts ↔ xLo r ≤ k.1 ∧ k.1 ≤ xHi r) ∧
      (∀ k : Fin (pathSlice p 0 m (Nat.zero_le _) hm).edges.length,
        (pathSlice p 0 m (Nat.zero_le _) hm).edges[k] ∈ (C r).edges ↔ xLo r ≤ k.1 ∧ k.1 < xHi r) ∧
      (∀ k (hk : k < (pathSlice p 0 m (Nat.zero_le _) hm).verts.length), k ≤ xLo r →
        (pathSlice p 0 m (Nat.zero_le _) hm).verts[k]'hk ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
      (∀ k (hk : k < (pathSlice p 0 m (Nat.zero_le _) hm).verts.length), k < xLo r →
        (pathSlice p 0 m (Nat.zero_le _) hm).verts[k]'hk ∉ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
      (∀ k (hk : k < (pathSlice p 0 m (Nat.zero_le _) hm).verts.length), xHi r ≤ k →
        (pathSlice p 0 m (Nat.zero_le _) hm).verts[k]'hk ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
      (∀ k (hk : k < (pathSlice p 0 m (Nat.zero_le _) hm).verts.length), xHi r < k →
        (pathSlice p 0 m (Nat.zero_le _) hm).verts[k]'hk ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts))
    (hy_spec : ∀ r : Fin s, bLo r ≤ bHi r ∧ bHi r < ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts.length ∧
      (∀ k : Fin ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts.length,
        ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts[k] ∈ (C r).verts ↔ bLo r ≤ k.1 ∧ k.1 ≤ bHi r) ∧
      (∀ k : Fin ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).edges.length,
        ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).edges[k] ∈ (C r).edges ↔ bLo r ≤ k.1 ∧ k.1 < bHi r) ∧
      (∀ k (hk : k < ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts.length), k ≤ bLo r →
        ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts[k]'hk ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
      (∀ k (hk : k < ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts.length), k < bLo r →
        ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts[k]'hk ∉ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
      (∀ k (hk : k < ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts.length), bHi r ≤ k →
        ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts[k]'hk ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
      (∀ k (hk : k < ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts.length), bHi r < k →
        ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts[k]'hk ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts)) :
    let yLo : Fin s → ℕ := fun r => p.verts.length - 1 - bHi r
    let yHi : Fin s → ℕ := fun r => p.verts.length - 1 - bLo r
    (∀ r, bHi r < p.verts.length - m) ∧
    (∀ r, xLo r ≤ xHi r ∧ xHi r < m ∧ m < yLo r ∧ yLo r ≤ yHi r ∧ yHi r < p.verts.length) ∧
    (∀ {r₁ r₂ : Fin s}, r₁ < r₂ → xHi r₂ < xLo r₁ ∧ yHi r₁ < yLo r₂) ∧
    (∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length),
      p.verts[k]'hk ∈ (C r).verts ↔ (xLo r ≤ k ∧ k ≤ xHi r) ∨ (yLo r ≤ k ∧ k ≤ yHi r)) ∧
    (∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length), (k ≤ xLo r ∨ yHi r ≤ k) →
      p.verts[k]'hk ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
    (∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length), (k < xLo r ∨ yHi r < k) →
      p.verts[k]'hk ∉ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts) ∧
    (∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length), (xHi r ≤ k ∧ k ≤ yLo r) →
      p.verts[k]'hk ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts) ∧
    (∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length), (xLo r ≤ k ∧ k ≤ yHi r) →
      p.verts[k]'hk ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts) ∧
    (∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length), (xHi r < k ∧ k < yLo r) →
      p.verts[k]'hk ∉ ((T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).union (C r).toSubgraph).verts) := by
  intro yLo yHi
  have hrY_len : ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts.length = p.verts.length - m := by
    simp only [Path.reverse, List.length_reverse, pathSlice_length]; omega
  have hrY_get : ∀ (k : ℕ) (hk : k < ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts.length),
      ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts[k]'hk =
        p.verts[p.verts.length - 1 - k]'(by rw [hrY_len] at hk; omega) := fun k hk => by
    simp only [Path.reverse, List.getElem_reverse, pathSlice_length, pathSlice_getElem]
    congr 1; rw [hrY_len] at hk; omega
  have hb1_lt : ∀ r, bHi r < p.verts.length - m := fun r => lt_of_lt_of_eq (hy_spec r).2.1 hrY_len
  have hmid_notCr : ∀ r : Fin s, p.verts[m]'hm ∉ (C r).verts := fun r => by
    by_cases hr0 : r.1 = 0
    · exact (Fin.ext hr0 : r = ⟨0, hs⟩) ▸ hm_notC0
    · have hdisj := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨0, hs⟩ : Fin s) < r from Fin.mk_lt_mk.mpr (by omega))).1
      have hlast0 : p.verts[m]'hm ∈
          (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts := by
        have hl := hradX.1.2.2.1; rw [pathSlice_last] at hl; exact Or.inl hl
      intro hmem; exact Set.disjoint_left.mp hdisj hlast0 (Or.inr hmem)
  have hxy_ord : ∀ r : Fin s, xLo r ≤ xHi r ∧ xHi r < m ∧ m < yLo r ∧ yLo r ≤ yHi r ∧ yHi r < p.verts.length := fun r => by
    have hx01 := (hx_spec r).1
    have hx1lt : xHi r < m + 1 := by have h := lt_of_lt_of_eq (hx_spec r).2.1 (pathSlice_length _ _); omega
    have hb01 := (hy_spec r).1; have hb1lt := hb1_lt r
    have hx_ne : xHi r ≠ m := fun heq => by
      have hm1 := ((hx_spec r).2.2.1 ⟨xHi r, by rw [pathSlice_length]; omega⟩).mpr ⟨hx01, le_rfl⟩
      change (pathSlice p 0 m (Nat.zero_le _) hm).verts[xHi r]'_ ∈ (C r).verts at hm1
      rw [pathSlice_getElem] at hm1; exact hmid_notCr r (by simpa [heq] using hm1)
    have hb_ne : bHi r ≠ p.verts.length - 1 - m := fun heq => by
      have hm1 := ((hy_spec r).2.2.1 ⟨bHi r, by rw [hrY_len]; omega⟩).mpr ⟨hb01, le_rfl⟩
      change ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts[bHi r]'_ ∈ (C r).verts at hm1
      rw [hrY_get] at hm1
      have hidx : p.verts.length - 1 - bHi r = m := by omega
      exact hmid_notCr r (by simpa [hidx] using hm1)
    exact ⟨hx01, by omega, by dsimp only [yLo]; omega, by dsimp only [yLo, yHi]; omega, by dsimp only [yHi]; omega⟩
  have hxy_ring_ord : ∀ {r₁ r₂ : Fin s}, r₁ < r₂ → xHi r₂ < xLo r₁ ∧ yHi r₁ < yLo r₂ := fun {r₁ r₂} hr => by
    have hX := orth_ray_ord_at T hR hCyl arcChoice hs hN _ hradX hr
      (hx_spec r₁).1 (hx_spec r₁).2.1 (hx_spec r₂).1 (hx_spec r₂).2.1 (hx_spec r₁).2.2.1 (hx_spec r₂).2.2.1
    have hY := orth_ray_ord_at T hR hCyl arcChoice hs hN _ hradY hr
      (hy_spec r₁).1 (hy_spec r₁).2.1 (hy_spec r₂).1 (hy_spec r₂).2.1 (hy_spec r₁).2.2.1 (hy_spec r₂).2.2.1
    have := hb1_lt r₁; have := hb1_lt r₂; have := (hy_spec r₁).1; have := (hy_spec r₂).1
    exact ⟨hX, by dsimp only [yHi, yLo]; omega⟩
  have hxy_mem_C : ∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length),
      p.verts[k]'hk ∈ (C r).verts ↔ (xLo r ≤ k ∧ k ≤ xHi r) ∨ (yLo r ≤ k ∧ k ≤ yHi r) := fun r k hk => by
    have ho := hxy_ord r; have hb01 := (hy_spec r).1; have hb1lt := hb1_lt r
    by_cases hkm : k ≤ m
    · have h1 := (hx_spec r).2.2.1 ⟨k, by rw [pathSlice_length]; omega⟩
      change (pathSlice p 0 m (Nat.zero_le _) hm).verts[k]'_ ∈ (C r).verts ↔ _ at h1
      rw [pathSlice_getElem] at h1; simp only [Nat.zero_add] at h1
      exact ⟨fun h => Or.inl (h1.mp h), fun h => h.elim h1.mpr (by omega)⟩
    · have h2 := (hy_spec r).2.2.1 ⟨p.verts.length - 1 - k, by rw [hrY_len]; omega⟩
      change ((pathSlice p m (p.verts.length - 1) (by omega) (by omega)).reverse).verts[p.verts.length - 1 - k]'_ ∈ (C r).verts ↔ _ at h2
      rw [hrY_get] at h2
      have hidx : p.verts.length - 1 - (p.verts.length - 1 - k) = k := by omega
      simp only [hidx] at h2
      exact ⟨fun h => Or.inr (by have := h2.mp h; dsimp only [yLo, yHi]; omega),
        fun h => h.elim (by omega) (fun h' => h2.mpr (by dsimp only [yLo, yHi] at h'; omega))⟩
  have hxy_outer : ∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length), (k ≤ xLo r ∨ yHi r ≤ k) →
      p.verts[k]'hk ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := fun r k hk hcond => by
    have ho := hxy_ord r; have hb1lt := hb1_lt r; have hb01 := (hy_spec r).1
    rcases hcond with h1 | h2
    · have hp := (hx_spec r).2.2.2.2.1 k (by rw [pathSlice_length]; omega) h1
      rw [pathSlice_getElem] at hp; simpa using hp
    · have hp := (hy_spec r).2.2.2.2.1 (p.verts.length - 1 - k) (by rw [hrY_len]; omega) (by dsimp only [yHi] at h2; omega)
      rw [hrY_get] at hp
      have hidx : p.verts.length - 1 - (p.verts.length - 1 - k) = k := by omega
      simpa only [hidx] using hp
  have hxy_not_inner : ∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length), (k < xLo r ∨ yHi r < k) →
      p.verts[k]'hk ∉ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts := fun r k hk hcond hmem => by
    have ho := hxy_ord r; have hb1lt := hb1_lt r; have hb01 := (hy_spec r).1
    rcases hmem with hI | hC
    · rcases hcond with h1 | h2
      · have hp := (hx_spec r).2.2.2.2.2.1 k (by rw [pathSlice_length]; omega) h1
        rw [pathSlice_getElem] at hp; exact hp (by simpa using hI)
      · have hp := (hy_spec r).2.2.2.2.2.1 (p.verts.length - 1 - k) (by rw [hrY_len]; omega) (by dsimp only [yHi] at h2; omega)
        rw [hrY_get] at hp
        have hidx : p.verts.length - 1 - (p.verts.length - 1 - k) = k := by omega
        exact hp (by simpa only [hidx] using hI)
    · rcases (hxy_mem_C r k hk).mp hC with h | h <;> omega
  have hxy_inner : ∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length), (xHi r ≤ k ∧ k ≤ yLo r) →
      p.verts[k]'hk ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := fun r k hk hcond => by
    have ho := hxy_ord r; have hb1lt := hb1_lt r; have hb01 := (hy_spec r).1
    by_cases hkm : k ≤ m
    · have hp := (hx_spec r).2.2.2.2.2.2.1 k (by rw [pathSlice_length]; omega) hcond.1
      rw [pathSlice_getElem] at hp; simpa using hp
    · have hp := (hy_spec r).2.2.2.2.2.2.1 (p.verts.length - 1 - k) (by rw [hrY_len]; omega) (by dsimp only [yLo] at hcond; omega)
      rw [hrY_get] at hp
      have hidx : p.verts.length - 1 - (p.verts.length - 1 - k) = k := by omega
      simpa only [hidx] using hp
  have hxy_closedInner : ∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length), (xLo r ≤ k ∧ k ≤ yHi r) →
      p.verts[k]'hk ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts := fun r k hk hcond => by
    by_cases h1 : k ≤ xHi r
    · exact Or.inr ((hxy_mem_C r k hk).mpr (Or.inl ⟨hcond.1, h1⟩))
    · by_cases h2 : yLo r ≤ k
      · exact Or.inr ((hxy_mem_C r k hk).mpr (Or.inr ⟨h2, hcond.2⟩))
      · exact Or.inl (hxy_inner r k hk ⟨by omega, by omega⟩)
  have hxy_not_outer : ∀ (r : Fin s) (k : ℕ) (hk : k < p.verts.length), (xHi r < k ∧ k < yLo r) →
      p.verts[k]'hk ∉ ((T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).union (C r).toSubgraph).verts := fun r k hk hcond hmem => by
    have ho := hxy_ord r; have hb1lt := hb1_lt r; have hb01 := (hy_spec r).1
    rcases hmem with hO | hC
    · by_cases hkm : k ≤ m
      · have hp := (hx_spec r).2.2.2.2.2.2.2 k (by rw [pathSlice_length]; omega) hcond.1
        rw [pathSlice_getElem] at hp; exact hp (by simpa using hO)
      · have hp := (hy_spec r).2.2.2.2.2.2.2 (p.verts.length - 1 - k) (by rw [hrY_len]; omega) (by dsimp only [yLo] at hcond; omega)
        rw [hrY_get] at hp
        have hidx : p.verts.length - 1 - (p.verts.length - 1 - k) = k := by omega
        exact hp (by simpa only [hidx] using hO)
    · rcases (hxy_mem_C r k hk).mp hC with h | h <;> omega
  exact ⟨hb1_lt, hxy_ord, hxy_ring_ord, hxy_mem_C, hxy_outer, hxy_not_inner, hxy_inner, hxy_closedInner, hxy_not_outer⟩

/-- Stage 2 builder: decompose all `w` oriented paths against all `s` cycles. -/
theorem OrthRayCore.exists_build {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {w : ℕ} {xs ys : Fin w → ℕ}
    (O : OrthOrientedCore T hR arcChoice hs hN P w xs ys) :
    Nonempty (OrthRayCore O) := by
  classical
  choose mid hmid_lt hmid_notC0 hradX hradY using O.hpO_orth
  have hdecX := fun (i : Fin w) (r : Fin s) => orth_ray_decomp_at T hR hCyl arcChoice hs hN _ (hradX i) r
  have hdecY := fun (i : Fin w) (r : Fin s) => orth_ray_decomp_at T hR hCyl arcChoice hs hN _ (hradY i) r
  choose xLo xHi hx_spec using hdecX
  choose bLo bHi hy_spec using hdecY
  have hone : ∀ i : Fin w, _ := fun i =>
    orth_ray_one_path T hR hCyl arcChoice hs hN (O.pO i) (mid i) (hmid_lt i) (hmid_notC0 i)
      (hradX i) (hradY i) (xLo i) (xHi i) (bLo i) (bHi i) (hx_spec i) (hy_spec i)
  exact ⟨{
    mid, hmid_lt, hmid_notC0, hradX, hradY,
    xLo, xHi, bLo, bHi,
    yLo := fun i r => (O.pO i).verts.length - 1 - bHi i r,
    yHi := fun i r => (O.pO i).verts.length - 1 - bLo i r,
    hyLo_eq := fun _ _ => rfl, hyHi_eq := fun _ _ => rfl,
    hb01_le := fun i r => (hy_spec i r).1,
    hb1_lt := fun i => (hone i).1,
    hx_edge := fun i r => (hx_spec i r).2.2.2.1,
    hy_vert := fun i r => (hy_spec i r).2.2.1,
    hy_edge := fun i r => (hy_spec i r).2.2.2.1,
    hxy_ord := fun i => (hone i).2.1,
    hxy_ring_ord := fun i => (hone i).2.2.1,
    hxy_mem_C := fun i => (hone i).2.2.2.1,
    hxy_outer := fun i => (hone i).2.2.2.2.1,
    hxy_not_inner := fun i => (hone i).2.2.2.2.2.1,
    hxy_inner := fun i => (hone i).2.2.2.2.2.2.1,
    hxy_closedInner := fun i => (hone i).2.2.2.2.2.2.2.1,
    hxy_not_outer := fun i => (hone i).2.2.2.2.2.2.2.2 }⟩

/-- Stage 3 builder: construct the `2w` pairwise vertex-disjoint truncated radial paths. -/
def OrthTruncCore.build {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {w : ℕ} {xs ys : Fin w → ℕ}
    {O : OrthOrientedCore T hR arcChoice hs hN P w xs ys}
    (Q : OrthRayCore O)
    (hxs_sites : ∀ i : Fin w, xs i ∈ S.sites) (hys_sites : ∀ i : Fin w, ys i ∈ S.sites) :
    OrthTruncCore Q := by
  let truncX : Fin w → Path := fun i =>
    pathSlice (O.pO i) 0 (Q.xHi i ⟨0, hs⟩) (Nat.zero_le _) (by have := Q.hxy_ord i ⟨0, hs⟩; omega)
  let truncY : Fin w → Path := fun i =>
    (pathSlice (O.pO i) (Q.yLo i ⟨0, hs⟩) ((O.pO i).verts.length - 1)
      (by have := Q.hxy_ord i ⟨0, hs⟩; omega) (by have := Q.hxy_ord i ⟨0, hs⟩; omega)).reverse
  have htruncX_first : ∀ i : Fin w, (truncX i).first = xs i := fun i => by
    rw [pathSlice_first, path_verts_zero_eq (O.hpO_path i).1.1, O.hpO_first i]
  have htruncY_first : ∀ i : Fin w, (truncY i).first = ys i := fun i => by
    have ho0 := Q.hxy_ord i ⟨0, hs⟩
    have hps := pathSlice_isPathIn (O.hpO_path i).1 (by omega : Q.yLo i ⟨0, hs⟩ ≤ (O.pO i).verts.length - 1) (by omega)
    rw [Path.reverse_first hps.1, pathSlice_last, path_verts_last_eq (O.hpO_path i).1.1, O.hpO_last i]
  have hx1_le : ∀ (i : Fin w) (r : Fin s), Q.xHi i r ≤ Q.xHi i ⟨0, hs⟩ := fun i r => by
    by_cases hr0 : r.1 = 0
    · rw [(Fin.ext hr0 : r = ⟨0, hs⟩)]
    · have := (Q.hxy_ring_ord i (show (⟨0, hs⟩ : Fin s) < r from Fin.mk_lt_mk.mpr (by omega))).1
      have := Q.hxy_ord i ⟨0, hs⟩; omega
  have hy0_ge : ∀ (i : Fin w) (r : Fin s), Q.yLo i ⟨0, hs⟩ ≤ Q.yLo i r := fun i r => by
    by_cases hr0 : r.1 = 0
    · rw [(Fin.ext hr0 : r = ⟨0, hs⟩)]
    · have := (Q.hxy_ring_ord i (show (⟨0, hs⟩ : Fin s) < r from Fin.mk_lt_mk.mpr (by omega))).2
      have := Q.hxy_ord i ⟨0, hs⟩; omega
  have htruncX_orth : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (truncX i) := fun i => by
    have ho0 := Q.hxy_ord i ⟨0, hs⟩; have hp := O.hpO_path i
    refine ⟨⟨pathSlice_isPathIn hp.1 _ _, htruncX_first i ▸ hxs_sites i, ?_,
      fun v hv => hp.2 v (pathSlice_inner_subset _ _ hv)⟩, fun r => ?_⟩
    · rw [pathSlice_last]; exact Q.hxy_inner i ⟨0, hs⟩ (Q.xHi i ⟨0, hs⟩) (by omega) ⟨le_rfl, by omega⟩
    · have hor := Q.hxy_ord i r; have hxl := hx1_le i r
      refine ⟨Q.xLo i r, Q.xHi i r, hor.1, by simp only [truncX, pathSlice_length]; omega, fun k => ?_, fun k => ?_⟩
      · have hklt : k.1 < (O.pO i).verts.length := by have := k.2; simp only [truncX, pathSlice_length] at this; omega
        have hget : (truncX i).verts[k.1]'k.2 = (O.pO i).verts[k.1]'hklt := by
          dsimp only [truncX]; rw [pathSlice_getElem]; congr 1; omega
        change (truncX i).verts[k.1]'k.2 ∈ (C r).verts ↔ _
        rw [hget, Q.hxy_mem_C i r k.1 hklt]
        have : k.1 ≤ Q.xHi i ⟨0, hs⟩ := by have := k.2; simp only [truncX, pathSlice_length] at this; omega
        exact ⟨fun h => h.elim id (by omega), Or.inl⟩
      · have hk_lt : k.1 < (pathSlice (O.pO i) 0 (Q.mid i) (Nat.zero_le _) (Q.hmid_lt i)).edges.length := by
          have := k.2; simp only [truncX, pathSlice, List.length_ofFn] at this ⊢; omega
        have hget : (truncX i).edges[k.1]'k.2 = (pathSlice (O.pO i) 0 (Q.mid i) (Nat.zero_le _) (Q.hmid_lt i)).edges[k.1]'hk_lt := by
          dsimp only [truncX, pathSlice]; simp only [List.getElem_ofFn, Nat.zero_add]
        change (truncX i).edges[k.1]'k.2 ∈ (C r).edges ↔ _
        rw [hget]; exact Q.hx_edge i r ⟨k.1, hk_lt⟩
  have htruncY_orth : ∀ i : Fin w, T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (truncY i) := fun i => by
    have ho0 := Q.hxy_ord i ⟨0, hs⟩; have hp := O.hpO_path i
    have hps := pathSlice_isPathIn hp.1 (by omega : Q.yLo i ⟨0, hs⟩ ≤ (O.pO i).verts.length - 1) (by omega)
    refine ⟨⟨Path.reverse_isPathIn hps, htruncY_first i ▸ hys_sites i, ?_, fun v hv => ?_⟩, fun r => ?_⟩
    · rw [Path.reverse_last hps.1, pathSlice_first]
      exact Q.hxy_inner i ⟨0, hs⟩ (Q.yLo i ⟨0, hs⟩) (by omega) ⟨by omega, le_rfl⟩
    · have hv_rev : v ∈ (pathSlice (O.pO i) (Q.yLo i ⟨0, hs⟩) ((O.pO i).verts.length - 1) (by omega) (by omega)).inner := by
        unfold Path.inner at hv ⊢
        rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩
        rw [List.length_dropLast, List.length_tail] at ht
        simp only [truncY, Path.reverse, List.length_reverse, pathSlice_length] at ht
        rw [List.getElem_dropLast, List.getElem_tail]
        simp only [truncY, Path.reverse, List.getElem_reverse, pathSlice_length]
        rw [List.mem_iff_getElem]
        refine ⟨(O.pO i).verts.length - 1 - Q.yLo i ⟨0, hs⟩ - 2 - t,
          by rw [List.length_dropLast, List.length_tail, pathSlice_length]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
      exact hp.2 v (pathSlice_inner_subset _ _ hv_rev)
    · have hor := Q.hxy_ord i r; have hyl := hy0_ge i r
      have hb0_lt := Q.hb1_lt i ⟨0, hs⟩; have hbr_lt := Q.hb1_lt i r
      have hb01 := Q.hb01_le i r; have hb0_01 := Q.hb01_le i ⟨0, hs⟩
      have hy0_eq := Q.hyLo_eq i ⟨0, hs⟩; have hyr_eq := Q.hyLo_eq i r
      have hm_lt := Q.hmid_lt i
      have htrY_len : (truncY i).verts.length = Q.bHi i ⟨0, hs⟩ + 1 := by
        simp only [truncY, Path.reverse, List.length_reverse, pathSlice_length]; omega
      have hrY_len : ((pathSlice (O.pO i) (Q.mid i) ((O.pO i).verts.length - 1) (by omega) (by omega)).reverse).verts.length =
          (O.pO i).verts.length - Q.mid i := by
        simp only [Path.reverse, List.length_reverse, pathSlice_length]; omega
      refine ⟨Q.bLo i r, Q.bHi i r, hb01, by omega, fun k => ?_, fun k => ?_⟩
      · have hk_lt : k.1 < ((pathSlice (O.pO i) (Q.mid i) ((O.pO i).verts.length - 1) (by omega) (by omega)).reverse).verts.length := by
          rw [hrY_len]; have := k.2; omega
        have hget : (truncY i).verts[k.1]'k.2 =
            ((pathSlice (O.pO i) (Q.mid i) ((O.pO i).verts.length - 1) (by omega) (by omega)).reverse).verts[k.1]'hk_lt := by
          simp only [truncY, Path.reverse, List.getElem_reverse, pathSlice_length, pathSlice_getElem]
          congr 1; have := k.2; omega
        change (truncY i).verts[k.1]'k.2 ∈ (C r).verts ↔ _
        rw [hget]; exact Q.hy_vert i r ⟨k.1, hk_lt⟩
      · have hk_lt : k.1 < ((pathSlice (O.pO i) (Q.mid i) ((O.pO i).verts.length - 1) (by omega) (by omega)).reverse).edges.length := by
          have := k.2; simp only [truncY, Path.reverse, List.length_reverse, pathSlice, List.length_ofFn] at this ⊢; omega
        have hget : (truncY i).edges[k.1]'k.2 =
            ((pathSlice (O.pO i) (Q.mid i) ((O.pO i).verts.length - 1) (by omega) (by omega)).reverse).edges[k.1]'hk_lt := by
          simp only [truncY, Path.reverse, List.getElem_reverse, pathSlice, List.length_ofFn, List.getElem_ofFn]
          congr 1; have := k.2; simp only [truncY, Path.reverse, List.length_reverse, pathSlice, List.length_ofFn] at this; omega
        change (truncY i).edges[k.1]'k.2 ∈ (C r).edges ↔ _
        rw [hget]; exact Q.hy_edge i r ⟨k.1, hk_lt⟩
  have htrunc_disj_XY : ∀ i j : Fin w, Disjoint {v | v ∈ (truncX i).verts} {v | v ∈ (truncY j).verts} := fun i j => by
    rw [Set.disjoint_left]; intro v hvX hvY
    rcases (pathSlice_verts_mem _ _ v).mp hvX with ⟨k₁, _, hk1, hk1lt, rfl⟩
    rcases (pathSlice_verts_mem _ _ _).mp (List.mem_reverse.mp hvY) with ⟨k₂, hk2, _, hk2lt, heq⟩
    by_cases hij : i = j
    · subst hij; have := ((O.hpO_path i).1.2.1.getElem_inj_iff).mp heq.symm; have := Q.hxy_ord i ⟨0, hs⟩; omega
    · exact Set.disjoint_left.mp (O.hpO_disj i j hij) (List.getElem_mem hk1lt) (heq ▸ List.getElem_mem hk2lt)
  have htruncX_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → Disjoint {v | v ∈ (truncX i₁).verts} {v | v ∈ (truncX i₂).verts} := fun i₁ i₂ hne => by
    rw [Set.disjoint_left]; intro v h1 h2
    rcases (pathSlice_verts_mem _ _ v).mp h1 with ⟨_, _, _, hk1, rfl⟩
    rcases (pathSlice_verts_mem _ _ _).mp h2 with ⟨_, _, _, hk2, heq⟩
    exact Set.disjoint_left.mp (O.hpO_disj i₁ i₂ hne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
  have htruncY_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → Disjoint {v | v ∈ (truncY i₁).verts} {v | v ∈ (truncY i₂).verts} := fun i₁ i₂ hne => by
    rw [Set.disjoint_left]; intro v h1 h2
    rcases (pathSlice_verts_mem _ _ v).mp (List.mem_reverse.mp h1) with ⟨_, _, _, hk1, rfl⟩
    rcases (pathSlice_verts_mem _ _ _).mp (List.mem_reverse.mp h2) with ⟨_, _, _, hk2, heq⟩
    exact Set.disjoint_left.mp (O.hpO_disj i₁ i₂ hne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
  have htruncX_C_iff : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
      (v ∈ (truncX i).verts ∧ v ∈ (C r).verts) ↔
        ∃ k, Q.xLo i r ≤ k ∧ k ≤ Q.xHi i r ∧ ∃ hk : k < (O.pO i).verts.length, (O.pO i).verts[k]'hk = v := fun r i v => by
    have ho0 := Q.hxy_ord i ⟨0, hs⟩; have hxl := hx1_le i r
    constructor
    · rintro ⟨hvT, hvC⟩
      rcases (pathSlice_verts_mem _ _ v).mp hvT with ⟨k, _, hk, hklt, rfl⟩
      rcases (Q.hxy_mem_C i r k hklt).mp hvC with h | h
      · exact ⟨k, h.1, h.2, hklt, rfl⟩
      · have := Q.hxy_ord i r; omega
    · rintro ⟨k, h1, h2, hklt, rfl⟩
      exact ⟨(pathSlice_verts_mem _ _ _).mpr ⟨k, Nat.zero_le _, by omega, hklt, rfl⟩,
        (Q.hxy_mem_C i r k hklt).mpr (Or.inl ⟨h1, h2⟩)⟩
  have htruncY_C_iff : ∀ (r : Fin s) (i : Fin w) (v : ℕ),
      (v ∈ (truncY i).verts ∧ v ∈ (C r).verts) ↔
        ∃ k, Q.yLo i r ≤ k ∧ k ≤ Q.yHi i r ∧ ∃ hk : k < (O.pO i).verts.length, (O.pO i).verts[k]'hk = v := fun r i v => by
    have ho0 := Q.hxy_ord i ⟨0, hs⟩; have hyl := hy0_ge i r
    constructor
    · rintro ⟨hvT, hvC⟩
      rcases (pathSlice_verts_mem _ _ v).mp (List.mem_reverse.mp hvT) with ⟨k, hk, _, hklt, rfl⟩
      rcases (Q.hxy_mem_C i r k hklt).mp hvC with h | h
      · have := Q.hxy_ord i r; omega
      · exact ⟨k, h.1, h.2, hklt, rfl⟩
    · rintro ⟨k, h1, h2, hklt, rfl⟩
      exact ⟨List.mem_reverse.mpr ((pathSlice_verts_mem _ _ _).mpr ⟨k, by omega, by omega, hklt, rfl⟩),
        (Q.hxy_mem_C i r k hklt).mpr (Or.inr ⟨h1, h2⟩)⟩
  exact ⟨truncX, truncY, fun _ => rfl, fun _ => rfl, htruncX_orth, htruncY_orth,
    htrunc_disj_XY, htruncX_disj, htruncY_disj, htruncX_first, htruncY_first, htruncX_C_iff, htruncY_C_iff⟩

/-- Opaque cycle-reversal helper for Stage 4 (`hcyc_rev` branch): takes opaque `rot', lo', hi'`
on `T.orientedCycle` and reverses both the cycle and the `2 * w` slot ordering. -/
private lemma orth_ring_rev_helper {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {w : ℕ} (hw_pos : 0 < w) (R2 : Fin (2 * w) → Path)
    (rot' : Fin s → ℕ) (lo' hi' : Fin s → Fin (2 * w) → ℕ)
    (hb' : ∀ (r : Fin s) (q : Fin (2 * w)), lo' r q ≤ hi' r q ∧ hi' r q < (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.length)
    (hs' : ∀ (r : Fin s) (q₁ q₂ : Fin (2 * w)), q₁ < q₂ → hi' r q₁ < lo' r q₂)
    (hm' : ∀ (r : Fin s) (q : Fin (2 * w)) (v : ℕ), (v ∈ (R2 q).verts ∧ v ∈ (C r).verts) ↔
      ∃ t, lo' r q ≤ t ∧ t ≤ hi' r q ∧
        ∃ ht : t < ((T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.rotate (rot' r)).length,
          ((T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.rotate (rot' r))[t]'ht = v) :
    let rc : Fin s → Cycle := fun r => (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).reverse
    let topIdx : Fin (2 * w) := ⟨2 * w - 1, by omega⟩
    let shift : Fin s → ℕ := fun r =>
      (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.length - 1 - hi' r topIdx
    let rot : Fin s → ℕ := fun r =>
      let L := (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.length
      (L - rot' r % L) + shift r
    let cLo : Fin s → Fin (2 * w) → ℕ := fun r q => hi' r topIdx - hi' r ⟨2 * w - 1 - q.1, by omega⟩
    let cHi : Fin s → Fin (2 * w) → ℕ := fun r q => hi' r topIdx - lo' r ⟨2 * w - 1 - q.1, by omega⟩
    (∀ r : Fin s, (rc r).IsCycleIn S.graph) ∧
    (∀ (r : Fin s) (v : ℕ), v ∈ (rc r).verts ↔ v ∈ (C r).verts) ∧
    (∀ (r : Fin s) (e : ℕ), e ∈ (rc r).edges ↔ e ∈ (C r).edges) ∧
    (∀ r : Fin s, cLo r ⟨0, by omega⟩ = 0) ∧
    (∀ (r : Fin s) (q : Fin (2 * w)), cLo r q ≤ cHi r q ∧ cHi r q < (rc r).verts.length) ∧
    (∀ (r : Fin s) {q₁ q₂ : Fin (2 * w)}, q₁ < q₂ → cHi r q₁ < cLo r q₂) ∧
    (∀ (r : Fin s) (v : ℕ) (q : Fin (2 * w)),
      (v ∈ (R2 ⟨2 * w - 1 - q.1, by omega⟩).verts ∧ v ∈ (C r).verts) ↔
        ∃ t, cLo r q ≤ t ∧ t ≤ cHi r q ∧
          ∃ ht : t < ((rc r).verts.rotate (rot r)).length, ((rc r).verts.rotate (rot r))[t]'ht = v) := by
  intro rc topIdx shift rot cLo cHi
  have hrot_eq : ∀ r : Fin s,
      (rc r).verts.rotate (rot r) =
        (((T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.rotate (rot' r)).reverse).rotate (shift r) := fun r => by
    dsimp only [rc, Cycle.reverse, rot]
    rw [reverse_rotate_eq_rotate_reverse, List.rotate_rotate]
  have hhi_mono : ∀ (r : Fin s) (q : Fin (2 * w)), hi' r q ≤ hi' r topIdx := fun r q => by
    by_cases hq : q = topIdx
    · rw [hq]
    · have hlt : q < topIdx := Fin.mk_lt_mk.mpr (by have := q.2; have hne : q.1 ≠ 2 * w - 1 := fun h => hq (Fin.ext h); omega)
      have := hs' r q topIdx hlt; have := (hb' r topIdx).1; omega
  have hmatch : ∀ (r : Fin s) (v : ℕ) (q : Fin (2 * w)),
      (v ∈ (R2 ⟨2 * w - 1 - q.1, by omega⟩).verts ∧ v ∈ (C r).verts) ↔
        ∃ t, cLo r q ≤ t ∧ t ≤ cHi r q ∧
          ∃ ht : t < ((rc r).verts.rotate (rot r)).length, ((rc r).verts.rotate (rot r))[t]'ht = v := fun r v q => by
    let q' : Fin (2 * w) := ⟨2 * w - 1 - q.1, by omega⟩
    rw [hm' r q' v]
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
          ((T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.rotate (rot' r))[hi' r topIdx - t]'ht2 := fun t ht ht1 ht2 => by
      rw [hcong (hrot_eq r) t ht1 (by simp only [List.length_rotate, List.length_reverse]; omega)]
      rw [List.getElem_rotate, List.getElem_reverse]
      simp only [List.length_reverse, List.length_rotate]
      have hmod : (t + shift r) % L = L - 1 - (hi' r topIdx - t) := by
        dsimp only [shift]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      congr 1; rw [hmod]; omega
    constructor
    · rintro ⟨t, ht1, ht2, htlt, rfl⟩
      refine ⟨hi' r topIdx - t, by dsimp only [cLo, q'] at *; omega, by dsimp only [cHi, q'] at *; omega,
        by rw [List.length_rotate]; dsimp only [rc, Cycle.reverse]; rw [List.length_reverse]; omega, ?_⟩
      rw [hget_rc (hi' r topIdx - t) (by omega) _ (by rw [List.length_rotate]; omega)]; congr 1; omega
    · rintro ⟨t, ht1, ht2, htlt, rfl⟩
      have ht_le : t ≤ hi' r topIdx := by dsimp only [cHi, q'] at ht2; omega
      refine ⟨hi' r topIdx - t, by dsimp only [cHi, q'] at *; omega, by dsimp only [cLo, q'] at *; omega,
        by rw [List.length_rotate]; omega, (hget_rc t ht_le htlt (by rw [List.length_rotate]; omega)).symm⟩
  refine ⟨fun r => (T.orientedCycle_isCycleIn hR (hN.grounded r) (hN.avoids_center r)).reverse,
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
      dsimp only [cLo, cHi, rc, Cycle.reverse]; rw [List.length_reverse]; exact ⟨by omega, by omega⟩,
    fun r q₁ q₂ hlt => by
      have h1 := hs' r ⟨2 * w - 1 - q₂.1, by omega⟩ ⟨2 * w - 1 - q₁.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      have h2 := hhi_mono r ⟨2 * w - 1 - q₁.1, by omega⟩
      have h3 := (hb' r ⟨2 * w - 1 - q₁.1, by omega⟩).1
      dsimp only [cLo, cHi]; omega,
    hmatch⟩

/-- Stage 4 builder: build cyclic contact intervals around every cycle `C r` for both
planar (`revY = true`) and crosscap (`revY = false`) transactions. -/
theorem OrthRingCore.exists_build {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} {xs ys : Fin w → ℕ}
    {O : OrthOrientedCore T hR arcChoice hs hN P w xs ys}
    {Q : OrthRayCore O} (Tr : OrthTruncCore Q) (hw_pos : 0 < w) (revY : Bool)
    (hxs_sub : (List.ofFn xs).Sublist X)
    (hys_sub : (if revY then (List.ofFn ys).reverse else List.ofFn ys).Sublist Y)
    (hcyc : CyclicSublist (X ++ Y) S.sites ∨ CyclicSublist (X ++ Y) S.sites.reverse) :
    Nonempty (OrthRingCore Q hw_pos revY) := by
  classical
  let yOrd : Fin w → Fin w := fun k => if revY then ⟨w - 1 - k.1, by omega⟩ else k
  let ysL : List ℕ := if revY then (List.ofFn ys).reverse else List.ofFn ys
  have hysL_len : ysL.length = w := by cases revY <;> simp [ysL]
  have hysL_get : ∀ (k : ℕ) (hk : k < ysL.length), ysL[k]'hk = ys (yOrd ⟨k, by omega⟩) := fun k hk => by
    cases revY <;> simp [ysL, yOrd]
  have hyOrd_ySlot : ∀ i : Fin w, yOrd ⟨(orthYSlot revY w i).1 - w, by cases revY <;> simp [orthYSlot] <;> omega⟩ = i := fun i => by
    cases revY <;> (simp only [yOrd, orthYSlot, Bool.false_eq_true, ↓reduceIte]; exact Fin.ext (by dsimp only; omega))
  have hyOrd_inj : ∀ a b : Fin w, yOrd a = yOrd b → a = b := fun a b h => by
    cases revY <;> simp [yOrd] at h
    · exact h
    · exact Fin.ext (by omega)
  rcases hcyc with hcyc_fwd | hcyc_rev
  · let R2 : Fin (2 * w) → Path := fun q =>
      if h : q.1 < w then Tr.truncX ⟨q.1, h⟩ else Tr.truncY (yOrd ⟨q.1 - w, by omega⟩)
    have hR2_orth : ∀ q : Fin (2 * w), T.IsOrthogonal arcChoice hs
        (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R2 q) := fun q => by
      dsimp only [R2]; split_ifs with h
      · exact Tr.htruncX_orth ⟨q.1, h⟩
      · exact Tr.htruncY_orth _
    have hR2_disj : ∀ q₁ q₂ : Fin (2 * w), q₁ ≠ q₂ →
        Disjoint {v | v ∈ (R2 q₁).verts} {v | v ∈ (R2 q₂).verts} := fun q₁ q₂ hne => by
      dsimp only [R2]; split_ifs with h1 h2
      · exact Tr.htruncX_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this)))
      · exact Tr.htrunc_disj_XY _ _
      · exact (Tr.htrunc_disj_XY _ _).symm
      · exact Tr.htruncY_disj _ _ (fun h => hne (Fin.ext (by
          have := congrArg Fin.val (hyOrd_inj _ _ h); dsimp at this; omega)))
    have hR2_cyc : CyclicSublist (List.ofFn fun q : Fin (2 * w) => (R2 q).first) S.sites := by
      have heq : (List.ofFn fun q : Fin (2 * w) => (R2 q).first) = List.ofFn xs ++ ysL := by
        refine List.ext_getElem (by simp [hysL_len]; omega) fun k hk1 hk2 => ?_
        rw [List.getElem_ofFn]; dsimp only [R2]; split_ifs with h
        · rw [Tr.htruncX_first, List.getElem_append_left (by simp; omega), List.getElem_ofFn]
        · rw [Tr.htruncY_first, List.getElem_append_right (by simp; omega), hysL_get]
          congr 2; exact Fin.ext (by simp)
      rw [heq]; exact cyclicSublist_of_sublist_trans (hxs_sub.append hys_sub) hcyc_fwd
    choose rot cLo cHi hc0 hcb hcs hcm using
      fun r => (T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN (by omega) R2 hR2_orth hR2_disj hR2_cyc r).1
    refine ⟨⟨fun r => T.orientedCycle hR (hN.grounded r) (hN.avoids_center r),
      fun r => T.orientedCycle_isCycleIn hR (hN.grounded r) (hN.avoids_center r),
      fun r v => by rw [T.orientedCycle_verts]; exact T.mem_orientedVerts_iff hR (hN.grounded r) (hN.avoids_center r) v,
      fun r e => T.mem_orientedCycle_edges_iff hR (hN.grounded r) (hN.avoids_center r) e,
      rot, cLo, cHi, hc0, hcb, fun r _ _ h => hcs r _ _ h, fun r i v => ?_, fun r i v => ?_⟩⟩
    · rw [← Tr.htruncX_C_iff r i v]
      have hR2i : R2 ⟨i.1, by omega⟩ = Tr.truncX i := by dsimp [R2]; rw [dite_eq_left i.2]
      simpa only [hR2i] using hcm r ⟨i.1, by omega⟩ v
    · rw [← Tr.htruncY_C_iff r i v]
      have hge : ¬ (orthYSlot revY w i).1 < w := by cases revY <;> simp [orthYSlot] <;> omega
      have hR2i : R2 (orthYSlot revY w i) = Tr.truncY i := by
        dsimp [R2]; rw [dite_eq_right hge, hyOrd_ySlot]
      simpa only [hR2i] using hcm r (orthYSlot revY w i) v
  · let R2 : Fin (2 * w) → Path := fun q =>
      if h : q.1 < w then Tr.truncY (yOrd ⟨w - 1 - q.1, by omega⟩) else Tr.truncX ⟨2 * w - 1 - q.1, by omega⟩
    have hR2_orth : ∀ q : Fin (2 * w), T.IsOrthogonal arcChoice hs
        (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R2 q) := fun q => by
      dsimp only [R2]; split_ifs with h
      · exact Tr.htruncY_orth _
      · exact Tr.htruncX_orth _
    have hR2_disj : ∀ q₁ q₂ : Fin (2 * w), q₁ ≠ q₂ →
        Disjoint {v | v ∈ (R2 q₁).verts} {v | v ∈ (R2 q₂).verts} := fun q₁ q₂ hne => by
      dsimp only [R2]; split_ifs with h1 h2
      · exact Tr.htruncY_disj _ _ (fun h => hne (Fin.ext (by
          have := congrArg Fin.val (hyOrd_inj _ _ h); dsimp at this; omega)))
      · exact (Tr.htrunc_disj_XY _ _).symm
      · exact Tr.htrunc_disj_XY _ _
      · exact Tr.htruncX_disj _ _ (fun h => hne (Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)))
    have hR2_cyc : CyclicSublist (List.ofFn fun q : Fin (2 * w) => (R2 q).first) S.sites := by
      have heq : (List.ofFn fun q : Fin (2 * w) => (R2 q).first) = (List.ofFn xs ++ ysL).reverse := by
        rw [List.reverse_append]
        refine List.ext_getElem (by simp [hysL_len]; omega) fun k hk1 hk2 => ?_
        rw [List.getElem_ofFn]; dsimp only [R2]; split_ifs with h
        · rw [Tr.htruncY_first, List.getElem_append_left (by simp [hysL_len]; omega), List.getElem_reverse, hysL_get]
          congr 2; exact Fin.ext (by simp [hysL_len])
        · rw [Tr.htruncX_first, List.getElem_append_right (by simp [hysL_len]; omega), List.getElem_reverse, List.getElem_ofFn]
          congr 1; exact Fin.ext (by simp [hysL_len]; omega)
      rw [heq]
      exact cyclicSublist_of_sublist_trans (List.reverse_sublist.mpr (hxs_sub.append hys_sub))
        (cyclicSublist_reverse_iff.mp hcyc_rev)
    choose rot' lo' hi' _ hb' hs' hm' using
      fun r => (T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN (by omega) R2 hR2_orth hR2_disj hR2_cyc r).1
    obtain ⟨hrc, hrv, hre, hc0, hcb, hcs, hmatch⟩ :=
      orth_ring_rev_helper (hN := hN) hw_pos R2 rot' lo' hi' hb' hs' hm'
    let rcRev : Fin s → Cycle := fun r => (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).reverse
    let topIdx : Fin (2 * w) := ⟨2 * w - 1, by omega⟩
    let rotRev : Fin s → ℕ := fun r =>
      let L := (T.orientedCycle hR (hN.grounded r) (hN.avoids_center r)).verts.length
      (L - rot' r % L) + (L - 1 - hi' r topIdx)
    let cLoRev : Fin s → Fin (2 * w) → ℕ := fun r q => hi' r topIdx - hi' r ⟨2 * w - 1 - q.1, by omega⟩
    let cHiRev : Fin s → Fin (2 * w) → ℕ := fun r q => hi' r topIdx - lo' r ⟨2 * w - 1 - q.1, by omega⟩
    refine ⟨⟨rcRev, hrc, hrv, hre, rotRev, cLoRev, cHiRev, hc0, hcb, hcs, fun r i v => ?_, fun r i v => ?_⟩⟩
    · rw [← Tr.htruncX_C_iff r i v]
      have hR2i : R2 ⟨2 * w - 1 - i.1, by omega⟩ = Tr.truncX i := by
        dsimp [R2]; rw [dite_eq_right (by have := i.2; omega)]; congr 1; exact Fin.ext (by dsimp; have := i.2; omega)
      simpa only [hR2i] using hmatch r v ⟨i.1, by omega⟩
    · rw [← Tr.htruncY_C_iff r i v]
      have hlt : 2 * w - 1 - (orthYSlot revY w i).1 < w := by cases revY <;> simp [orthYSlot] <;> omega
      have hR2i : R2 ⟨2 * w - 1 - (orthYSlot revY w i).1, by omega⟩ = Tr.truncY i := by
        dsimp [R2]; rw [dite_eq_left hlt]
        have heq : (⟨w - 1 - (2 * w - 1 - (orthYSlot revY w i).1), by omega⟩ : Fin w) =
            ⟨(orthYSlot revY w i).1 - w, by cases revY <;> simp [orthYSlot] <;> omega⟩ :=
          Fin.ext (by cases revY <;> simp [orthYSlot] <;> omega)
        rw [heq, hyOrd_ySlot]
      simpa only [hR2i] using hmatch r v (orthYSlot revY w i)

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
  obtain ⟨xsL, ysL, hxs_len, hys_len, hends, hxs_sub, hys_sub⟩ := hOT.1.2.2.2.2.2.2
  let xs : Fin w → ℕ := fun i => xsL[i.1]'(hxs_len.symm ▸ i.2)
  let ys : Fin w → ℕ := fun i => ysL[i.1]'(hys_len.symm ▸ i.2)
  have hofFn_xs : List.ofFn xs = xsL := List.ext_getElem (by simp [hxs_len, w]) fun _ _ _ => by simp [xs]
  have hofFn_ys : List.ofFn ys = ysL := List.ext_getElem (by simp [hys_len, w]) fun _ _ _ => by simp [ys]
  have hxs_sub' : (List.ofFn xs).Sublist X := hofFn_xs.symm ▸ hxs_sub
  have hys_sub' : (List.ofFn ys).reverse.Sublist Y := hofFn_ys.symm ▸ hys_sub
  let O := OrthOrientedCore.build T hR arcChoice hs hN rfl xs ys
    (fun i => hxs_sub.subset (List.getElem_mem _))
    (fun i => hys_sub.subset (List.mem_reverse.mpr (List.getElem_mem _)))
    hOT.1.2.2.2.2.1 hOT.1.1.1 hOT.1.1.2.1 hends hOT.2
  obtain ⟨Q⟩ := OrthRayCore.exists_build hCyl O
  let Tr := OrthTruncCore.build Q
    (fun i => isSegmentList_subset hOT.1.2.2.1 _ (hxs_sub.subset (List.getElem_mem _)))
    (fun i => isSegmentList_subset hOT.1.2.2.2.1 _ (hys_sub.subset (List.mem_reverse.mpr (List.getElem_mem _))))
  obtain ⟨Rg⟩ := OrthRingCore.exists_build hS hCyl Tr hw_pos true hxs_sub' hys_sub' hOT.1.2.2.2.2.2.1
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

noncomputable def OrthTransData.build {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : IsOrthogonalPlanarTransaction T hR arcChoice hs hN P X Y) :
    OrthTransData T hR arcChoice hs hN P X Y P.paths.length :=
  Classical.choice (OrthTransData.exists_build T hS hR hCyl arcChoice hs hN hOT)

/-! ## Shared `(w_sub × 2p)`-mesh validity proof -/

private lemma orth_slice_fwd_isSimplePath {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (hL2 : 2 ≤ C.verts.length) (rot lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < C.verts.length) :
    let ov := C.verts.rotate rot
    let l := List.ofFn fun d : Fin (hi - lo + 1) => ov[lo + d.1]'(by rw [List.length_rotate]; omega)
    IsSimplePath G.adj l ∧ ∀ v ∈ l, v < G.n := by
  intro ov l
  have hnd_rot : ov.Nodup := List.nodup_rotate.mpr hC.2.2.1
  refine ⟨⟨List.ne_nil_of_length_pos (by simp [l]), ?_, ?_⟩, ?_⟩
  · rw [List.nodup_ofFn]; intro a b hab
    have := (hnd_rot.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
  · intro i hi'
    simp only [l, List.length_ofFn] at hi'
    simp only [l, List.getElem_ofFn]
    have hadj := cycle_adj_rot hC hL2 rot (lo + i)
    have hm1 : (lo + i) % C.verts.length = lo + i := Nat.mod_eq_of_lt (by omega)
    have hm2 : (lo + i + 1) % C.verts.length = lo + (i + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa only [hm1, hm2] using hadj
  · intro v hv; simp only [l, List.mem_ofFn] at hv
    rcases hv with ⟨d, rfl⟩; exact hC.2.2.2.2.1 _ ((List.mem_rotate).mp (List.getElem_mem _))

private lemma orth_slice_rev_isSimplePath {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (hL2 : 2 ≤ C.verts.length) (rot lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < C.verts.length) :
    let ov := C.verts.rotate rot
    let l := List.ofFn fun d : Fin (hi - lo + 1) => ov[hi - d.1]'(by rw [List.length_rotate]; omega)
    IsSimplePath G.adj l ∧ ∀ v ∈ l, v < G.n := by
  intro ov l
  have hnd_rot : ov.Nodup := List.nodup_rotate.mpr hC.2.2.1
  refine ⟨⟨List.ne_nil_of_length_pos (by simp [l]), ?_, ?_⟩, ?_⟩
  · rw [List.nodup_ofFn]; intro a b hab
    have := (hnd_rot.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
  · intro i hi'
    simp only [l, List.length_ofFn] at hi'
    simp only [l, List.getElem_ofFn]
    have hadj := (cycle_adj_rot hC hL2 rot (hi - (i + 1))).symm
    have hm1 : (hi - (i + 1)) % C.verts.length = hi - (i + 1) := Nat.mod_eq_of_lt (by omega)
    have hm2 : (hi - (i + 1) + 1) % C.verts.length = hi - i := by
      rw [show hi - (i + 1) + 1 = hi - i by omega, Nat.mod_eq_of_lt (by omega)]
    simpa only [hm1, hm2] using hadj
  · intro v hv; simp only [l, List.mem_ofFn] at hv
    rcases hv with ⟨d, rfl⟩; exact hC.2.2.2.2.1 _ ((List.mem_rotate).mp (List.getElem_mem _))

private lemma orth_horiz_idx_disj {l : List ℕ} (hnd : l.Nodup)
    {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (hlt : a < b) (heq : l[a]'ha = l[b]'hb) : False := by
  have := (hnd.getElem_inj_iff).mp heq; omega

/-- Shared validity theorem for `OrthMeshView.toMesh` (instantiated by both planar and crosscap). -/
theorem OrthMeshView.toMesh_isMesh {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthMeshView T hR arcChoice hs hN w revY)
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
  have hL2 : ∀ r : Fin s, 2 ≤ (D.ringCyc r).verts.length := fun r => by
    have h0 := D.hc_bounds r ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  have hc_le_X : ∀ (r : Fin s) {k₁ k₂ : Fin w_sub}, k₁ ≤ k₂ →
      D.cLo r ⟨(f k₁).1, by omega⟩ ≤ D.cHi r ⟨(f k₁).1, by omega⟩ ∧
      D.cHi r ⟨(f k₁).1, by omega⟩ ≤ D.cHi r ⟨(f k₂).1, by omega⟩ ∧
      D.cLo r ⟨(f k₁).1, by omega⟩ ≤ D.cLo r ⟨(f k₂).1, by omega⟩ := fun r k₁ k₂ hle => by
    have hb1 := D.hc_bounds r ⟨(f k₁).1, by omega⟩
    have hb2 := D.hc_bounds r ⟨(f k₂).1, by omega⟩
    by_cases heq : k₁ = k₂
    · subst heq; exact ⟨hb1.1, le_rfl, le_rfl⟩
    · have := D.hc_strict r (show (⟨(f k₁).1, by omega⟩ : Fin (2 * w)) < ⟨(f k₂).1, by omega⟩ from
        Fin.mk_lt_mk.mpr (hf (lt_of_le_of_ne hle heq)))
      exact ⟨hb1.1, by omega, by omega⟩
  have hc_le_Yrev : ∀ (r : Fin s) {k₁ k₂ : Fin w_sub}, k₁ ≤ k₂ →
      D.cLo r ⟨2 * w - 1 - (f k₂).1, by omega⟩ ≤ D.cHi r ⟨2 * w - 1 - (f k₂).1, by omega⟩ ∧
      D.cHi r ⟨2 * w - 1 - (f k₂).1, by omega⟩ ≤ D.cHi r ⟨2 * w - 1 - (f k₁).1, by omega⟩ ∧
      D.cLo r ⟨2 * w - 1 - (f k₂).1, by omega⟩ ≤ D.cLo r ⟨2 * w - 1 - (f k₁).1, by omega⟩ := fun r k₁ k₂ hle => by
    have hb1 := D.hc_bounds r ⟨2 * w - 1 - (f k₁).1, by omega⟩
    have hb2 := D.hc_bounds r ⟨2 * w - 1 - (f k₂).1, by omega⟩
    by_cases heq : k₁ = k₂
    · subst heq; exact ⟨hb2.1, le_rfl, le_rfl⟩
    · have := D.hc_strict r (show (⟨2 * w - 1 - (f k₂).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (f k₁).1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by have := hf (lt_of_le_of_ne hle heq); omega))
      exact ⟨hb2.1, by omega, by omega⟩
  have hc_le_Yfwd : ∀ (r : Fin s) {k₁ k₂ : Fin w_sub}, k₁ ≤ k₂ →
      D.cLo r ⟨w + (f k₁).1, by omega⟩ ≤ D.cHi r ⟨w + (f k₁).1, by omega⟩ ∧
      D.cHi r ⟨w + (f k₁).1, by omega⟩ ≤ D.cHi r ⟨w + (f k₂).1, by omega⟩ ∧
      D.cLo r ⟨w + (f k₁).1, by omega⟩ ≤ D.cLo r ⟨w + (f k₂).1, by omega⟩ := fun r k₁ k₂ hle => by
    have hb1 := D.hc_bounds r ⟨w + (f k₁).1, by omega⟩
    have hb2 := D.hc_bounds r ⟨w + (f k₂).1, by omega⟩
    by_cases heq : k₁ = k₂
    · subst heq; exact ⟨hb1.1, le_rfl, le_rfl⟩
    · have := D.hc_strict r (show (⟨w + (f k₁).1, by omega⟩ : Fin (2 * w)) < ⟨w + (f k₂).1, by omega⟩ from
        Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf (lt_of_le_of_ne hle heq)) w))
      exact ⟨hb1.1, by omega, by omega⟩
  have hxy_le : ∀ (i : Fin w) {r₁ r₂ : Fin s}, r₁ ≤ r₂ →
      D.xLo i r₂ ≤ D.xLo i r₁ ∧ D.xHi i r₂ ≤ D.xHi i r₁ ∧
      D.yLo i r₁ ≤ D.yLo i r₂ ∧ D.yHi i r₁ ≤ D.yHi i r₂ := fun i r₁ r₂ hle => by
    by_cases heq : r₁ = r₂
    · subst heq; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    · have := D.hxy_ring_ord i (lt_of_le_of_ne hle heq)
      have := D.hxy_ord i r₁; have := D.hxy_ord i r₂; omega
  have hhoriz_ring' : ∀ (j : Fin (2 * p)) (v : ℕ), v ∈ M.horiz j →
      (∀ hj : j.1 < p, v ∈ (C ⟨r₀ + p - j.1, by omega⟩).verts) ∧
      (∀ hj : ¬ j.1 < p, v ∈ (C ⟨r₀ + 1 + (j.1 - p), by omega⟩).verts) := fun j v hv => by
    dsimp only [M, OrthMeshView.toMesh] at hv
    constructor
    · intro hj; rw [dite_eq_left hj] at hv; simp only [List.mem_ofFn] at hv
      rcases hv with ⟨d, rfl⟩; exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem _))
    · intro hj; rw [dite_eq_right hj] at hv; cases revY <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_ofFn] at hv
      · rcases hv with ⟨d, rfl⟩; exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem _))
      · rcases hv with ⟨d, rfl⟩; exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem _))
  -- Helper: top-half (`j₁ < p`) and bottom-half (`j₂ ≥ p`) on the same ring `r` are disjoint!
  have hhoriz_same_disj : ∀ (j₁ j₂ : Fin (2 * p)) (h1 : j₁.1 < p) (h2 : ¬ j₂.1 < p)
      (hsame : r₀ + p - j₁.1 = r₀ + 1 + (j₂.1 - p)) (v : ℕ),
      v ∈ M.horiz j₁ → v ∈ M.horiz j₂ → False := fun j₁ j₂ h1 h2 hsame v hv1 hv2 => by
    let r : Fin s := ⟨r₀ + p - j₁.1, by omega⟩
    have hr2 : (⟨r₀ + 1 + (j₂.1 - p), by omega⟩ : Fin s) = r := Fin.ext hsame.symm
    have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
    have hcong : ∀ {r' : Fin s} (hr' : r' = r) {t₁ t₂ : ℕ} (ht : t₁ = t₂)
        (ht1 : t₁ < ((D.ringCyc r').verts.rotate (D.rot r')).length)
        (ht2 : t₂ < ((D.ringCyc r).verts.rotate (D.rot r)).length),
        ((D.ringCyc r').verts.rotate (D.rot r'))[t₁]'ht1 = ((D.ringCyc r).verts.rotate (D.rot r))[t₂]'ht2 := by
      rintro _ rfl _ _ rfl _ _; rfl
    dsimp only [M, OrthMeshView.toMesh] at hv1 hv2
    rw [dite_eq_left h1] at hv1; rw [dite_eq_right h2] at hv2
    simp only [List.mem_ofFn] at hv1; rcases hv1 with ⟨d1, rfl⟩
    have hcx := hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)
    have hd1 := d1.2
    cases revY
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_ofFn] at hv2
      rcases hv2 with ⟨d2, heq⟩
      have hlo_eq := congrArg (fun x => D.cLo x ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩) hr2
      have hhi_eq := congrArg (fun x => D.cHi x ⟨w + (f ⟨w_sub - 1, by omega⟩).1, by omega⟩) hr2
      have hcy := hc_le_Yfwd r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)
      have hsep := D.hc_strict r (show (⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ : Fin (2 * w)) <
          ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      have hd2 := d2.2
      exact orth_horiz_idx_disj hnd
        (a := D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + d1.1)
        (b := D.cLo r ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩ + d2.1)
        (by rw [List.length_rotate]; have := (D.hc_bounds r ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩).2; dsimp only [r] at *; omega)
        (by rw [List.length_rotate]; have := (D.hc_bounds r ⟨w + (f ⟨w_sub - 1, by omega⟩).1, by omega⟩).2; dsimp only [r] at *; omega)
        (by dsimp only [r] at *; omega)
        (heq.symm.trans (hcong hr2 (congrArg (· + d2.1) hlo_eq) _ _))
    · simp only [↓reduceIte, List.mem_ofFn] at hv2
      rcases hv2 with ⟨d2, heq⟩
      have hhi_eq := congrArg (fun x => D.cHi x ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩) hr2
      have hlo_eq := congrArg (fun x => D.cLo x ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩) hr2
      have hcy := hc_le_Yrev r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)
      have hsep := D.hc_strict r (show (⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ : Fin (2 * w)) <
          ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      have hd2 := d2.2
      exact orth_horiz_idx_disj hnd
        (a := D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + d1.1)
        (b := D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - d2.1)
        (by rw [List.length_rotate]; have := (D.hc_bounds r ⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩).2; dsimp only [r] at *; omega)
        (by rw [List.length_rotate]; have := (D.hc_bounds r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩).2; omega)
        (by dsimp only [r] at *; omega)
        (heq.symm.trans (hcong hr2 (congrArg (· - d2.1) hhi_eq) _ _))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- `M.vert k` is a simple path with vertices `< S.graph.n`.
    intro k
    have hp_sl := pathSlice_isPathIn (D.hpO_path (f k)).1
      (lo := D.xLo (f k) ⟨r₀ + p, hrp⟩) (hi := D.yHi (f k) ⟨r₀ + p, hrp⟩)
      (by have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩; omega) (D.hxy_ord (f k) ⟨r₀ + p, hrp⟩).2.2.2.2
    exact ⟨path_isSimplePath hp_sl, hp_sl.2.2.2.1⟩
  · -- `M.horiz j` is a simple path with vertices `< S.graph.n`.
    intro j
    dsimp only [M, OrthMeshView.toMesh]
    split_ifs with hj hrev
    · have hcx := hc_le_X ⟨r₀ + p - j.1, by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)
      exact orth_slice_fwd_isSimplePath (D.hringCyc_isCycle _) (hL2 _) (D.rot _) _ _
        (by omega) (D.hc_bounds _ _).2
    · have hcy := hc_le_Yrev ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)
      exact orth_slice_rev_isSimplePath (D.hringCyc_isCycle _) (hL2 _) (D.rot _) _ _
        (by omega) (D.hc_bounds _ _).2
    · have hcy := hc_le_Yfwd ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _)
      exact orth_slice_fwd_isSimplePath (D.hringCyc_isCycle _) (hL2 _) (D.rot _) _ _
        (by omega) (D.hc_bounds _ _).2
  · -- `M.vert` pairwise disjoint.
    intro k₁ k₂ hne v hv1 hv2
    dsimp only [M, OrthMeshView.toMesh] at hv1 hv2
    rcases (pathSlice_verts_mem _ _ v).mp hv1 with ⟨_, _, _, hk1, rfl⟩
    rcases (pathSlice_verts_mem _ _ _).mp hv2 with ⟨_, _, _, hk2, heq⟩
    exact Set.disjoint_left.mp (D.hpO_disj (f k₁) (f k₂) (hf.injective.ne hne))
      (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
  · -- `M.horiz` pairwise disjoint.
    intro j₁ j₂ hne v hv1 hv2
    by_cases h1 : j₁.1 < p <;> by_cases h2 : j₂.1 < p
    · have hr_ne : (⟨r₀ + p - j₁.1, by omega⟩ : Fin s) ≠ ⟨r₀ + p - j₂.1, by omega⟩ :=
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      exact Set.disjoint_left.mp (hN.disjoint _ _ hr_ne) ((hhoriz_ring' j₁ v hv1).1 h1) ((hhoriz_ring' j₂ v hv2).1 h2)
    · by_cases hsame : r₀ + p - j₁.1 = r₀ + 1 + (j₂.1 - p)
      · exact hhoriz_same_disj j₁ j₂ h1 h2 hsame v hv1 hv2
      · exact Set.disjoint_left.mp (hN.disjoint _ _ (fun h => hsame (congrArg Fin.val h)))
          ((hhoriz_ring' j₁ v hv1).1 h1) ((hhoriz_ring' j₂ v hv2).2 h2)
    · by_cases hsame : r₀ + p - j₂.1 = r₀ + 1 + (j₁.1 - p)
      · exact hhoriz_same_disj j₂ j₁ h2 h1 hsame v hv2 hv1
      · exact Set.disjoint_left.mp (hN.disjoint _ _ (fun h => hsame (congrArg Fin.val h).symm))
          ((hhoriz_ring' j₁ v hv1).2 h1) ((hhoriz_ring' j₂ v hv2).1 h2)
    · have hr_ne : (⟨r₀ + 1 + (j₁.1 - p), by omega⟩ : Fin s) ≠ ⟨r₀ + 1 + (j₂.1 - p), by omega⟩ :=
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      exact Set.disjoint_left.mp (hN.disjoint _ _ hr_ne) ((hhoriz_ring' j₁ v hv1).2 h1) ((hhoriz_ring' j₂ v hv2).2 h2)
  · -- Bounds on `pLo, pHi, qLo, qHi`.
    intro k j
    dsimp only [M, OrthMeshView.toMesh]
    split_ifs with hj hrev
    · have := hxy_le (f k) (show (⟨r₀ + p - j.1, by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have := D.hxy_ord (f k) ⟨r₀ + p - j.1, by omega⟩; have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩
      have := hc_le_X ⟨r₀ + p - j.1, by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have := hc_le_X ⟨r₀ + p - j.1, by omega⟩ (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [pathSlice_length, List.length_ofFn]; omega
    · have := hxy_le (f k) (show (⟨r₀ + 1 + (j.1 - p), by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have := D.hxy_ord (f k) ⟨r₀ + 1 + (j.1 - p), by omega⟩; have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩
      have := hc_le_Yrev ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have := hc_le_Yrev ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [pathSlice_length, List.length_ofFn]; omega
    · have := hxy_le (f k) (show (⟨r₀ + 1 + (j.1 - p), by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have := D.hxy_ord (f k) ⟨r₀ + 1 + (j.1 - p), by omega⟩; have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩
      have := hc_le_Yfwd ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have := hc_le_Yfwd ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [pathSlice_length, List.length_ofFn]; omega
  · -- `pHi k j₁ < pLo k j₂` for `j₁ < j₂`.
    intro k j₁ j₂ hlt
    dsimp only [M, OrthMeshView.toMesh]
    split_ifs with h1 h2
    · have := (D.hxy_ring_ord (f k) (show (⟨r₀ + p - j₂.1, by omega⟩ : Fin s) < ⟨r₀ + p - j₁.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
      have := (hxy_le (f k) (show (⟨r₀ + p - j₁.1, by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))).1
      have := D.hxy_ord (f k) ⟨r₀ + p - j₁.1, by omega⟩; omega
    · have := D.hxy_ord (f k) ⟨r₀ + p - j₁.1, by omega⟩
      have := D.hxy_ord (f k) ⟨r₀ + 1 + (j₂.1 - p), by omega⟩
      have := (hxy_le (f k) (show (⟨r₀ + p - j₁.1, by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))).1; omega
    · omega
    · have := (D.hxy_ring_ord (f k) (show (⟨r₀ + 1 + (j₁.1 - p), by omega⟩ : Fin s) < ⟨r₀ + 1 + (j₂.1 - p), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).2
      have := D.hxy_ord (f k) ⟨r₀ + 1 + (j₁.1 - p), by omega⟩; have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩
      have := (hxy_le (f k) (show (⟨r₀ + 1 + (j₁.1 - p), by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))).1; omega
  · -- `qHi k₁ j < qLo k₂ j` for `k₁ < k₂`.
    intro j k₁ k₂ hlt
    dsimp only [M, OrthMeshView.toMesh]
    split_ifs with hj hrev
    · have := D.hc_strict ⟨r₀ + p - j.1, by omega⟩ (show (⟨(f k₁).1, by omega⟩ : Fin (2 * w)) < ⟨(f k₂).1, by omega⟩ from Fin.mk_lt_mk.mpr (hf hlt))
      have := hc_le_X ⟨r₀ + p - j.1, by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k₁ from Nat.zero_le _); omega
    · have := D.hc_strict ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨2 * w - 1 - (f k₂).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (f k₁).1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by have := hf hlt; omega))
      have := hc_le_Yrev ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k₁ from Nat.zero_le _)
      have := D.hc_bounds ⟨r₀ + 1 + (j.1 - p), by omega⟩ ⟨2 * w - 1 - (f k₁).1, by omega⟩
      have := D.hc_bounds ⟨r₀ + 1 + (j.1 - p), by omega⟩ ⟨2 * w - 1 - (f k₂).1, by omega⟩; omega
    · have := D.hc_strict ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨w + (f k₁).1, by omega⟩ : Fin (2 * w)) < ⟨w + (f k₂).1, by omega⟩ from
        Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf hlt) w))
      have := hc_le_Yfwd ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k₁ from Nat.zero_le _); omega
  · -- Start/end of `M.vert k`.
    intro k _
    dsimp only [M, OrthMeshView.toMesh]
    have hlt0 : (0 : ℕ) < p := by omega
    have hnot : ¬ (2 * p - 1 < p) := by omega
    simp only [hlt0, hnot, ↓reduceDIte, pathSlice_length]
    have h1 : (⟨r₀ + p - 0, by omega⟩ : Fin s) = ⟨r₀ + p, hrp⟩ := Fin.ext (by simp)
    have h2 : (⟨r₀ + 1 + (2 * p - 1 - p), by omega⟩ : Fin s) = ⟨r₀ + p, hrp⟩ := Fin.ext (by dsimp; omega)
    have ho := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩
    rw [h1, h2]; exact ⟨Nat.sub_self _, by omega⟩
  · -- Start/end of `M.horiz j`.
    intro j _
    dsimp only [M, OrthMeshView.toMesh]
    split_ifs with hj hrev
    · simp only [Nat.sub_self, List.length_ofFn, true_and]
      have := hc_le_X ⟨r₀ + p - j.1, by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _); omega
    · simp only [Nat.sub_self, List.length_ofFn, true_and]
      have := hc_le_Yrev ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _); omega
    · simp only [Nat.sub_self, List.length_ofFn, true_and]
      have := hc_le_Yfwd ⟨r₀ + 1 + (j.1 - p), by omega⟩ (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ ⟨w_sub - 1, by omega⟩ from Nat.zero_le _); omega
  · -- `(M.vert k)[t] ∈ M.horiz j ↔ pLo k j ≤ t ∧ t ≤ pHi k j`.
    intro k j t ht
    have ht_len : t < D.yHi (f k) ⟨r₀ + p, hrp⟩ - D.xLo (f k) ⟨r₀ + p, hrp⟩ + 1 := by
      simpa [M, OrthMeshView.toMesh, pathSlice_length] using ht
    have ht_get : (M.vert k)[t]'ht = (D.pO (f k)).verts[D.xLo (f k) ⟨r₀ + p, hrp⟩ + t]'(by
        have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩; omega) := by
      simp [M, OrthMeshView.toMesh, pathSlice_getElem]
    rw [ht_get]; dsimp only [M, OrthMeshView.toMesh]
    split_ifs with hj hrev
    · let r : Fin s := ⟨r₀ + p - j.1, by omega⟩
      have hle := hxy_le (f k) (show r ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have hor := D.hxy_ord (f k) r
      have hc0 := hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_X r (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      constructor
      · intro hmem; simp only [List.mem_ofFn] at hmem; rcases hmem with ⟨d, heq⟩
        have hCr : (D.pO (f k)).verts[D.xLo (f k) ⟨r₀ + p, hrp⟩ + t]'(by have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩; omega) ∈ (C r).verts := by
          rw [← heq]; exact (D.hringCyc_verts r _).mp ((List.mem_rotate).mp (List.getElem_mem _))
        rcases (D.hxy_mem_C (f k) r _ _).mp hCr with hX | hY
        · dsimp only [r] at hX hle; omega
        · exfalso
          obtain ⟨tY, htY1, _, _, heqY⟩ := (D.hc_mem_Y r (f k) _).mp ⟨_, hY.1, hY.2, _, rfl⟩
          have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
          have hidx := (hnd.getElem_inj_iff).mp (heq.trans heqY.symm)
          have hsep := D.hc_strict r (show (⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ : Fin (2 * w)) < orthYSlot revY w (f k) from
            Fin.lt_def.mpr (by cases revY <;> simp only [orthYSlot, Bool.false_eq_true, ↓reduceIte] <;> omega))
          have hd := d.2; dsimp only [r] at hidx htY1 hsep hc0 hc1; omega
      · intro htr
        have htr1 : D.xLo (f k) r ≤ D.xLo (f k) ⟨r₀ + p, hrp⟩ + t ∧ D.xLo (f k) ⟨r₀ + p, hrp⟩ + t ≤ D.xHi (f k) r := by
          dsimp only [r] at hle hor ⊢; omega
        obtain ⟨tX, htX1, htX2, _, heqX⟩ := (D.hc_mem_X r (f k) _).mp ⟨_, htr1.1, htr1.2, _, rfl⟩
        simp only [List.mem_ofFn]
        refine ⟨⟨tX - D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩, by dsimp only [r] at htX1 htX2 hc0 hc1 ⊢; omega⟩, ?_⟩
        convert heqX using 2; dsimp only [r] at htX1 htX2 hc0 hc1 ⊢; omega
    · subst hrev
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      have hle := hxy_le (f k) (show r ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have hor := D.hxy_ord (f k) r
      have hc0 := hc_le_Yrev r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_Yrev r (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      constructor
      · intro hmem; simp only [List.mem_ofFn] at hmem; rcases hmem with ⟨d, heq⟩
        have hCr : (D.pO (f k)).verts[D.xLo (f k) ⟨r₀ + p, hrp⟩ + t]'(by have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩; omega) ∈ (C r).verts := by
          rw [← heq]; exact (D.hringCyc_verts r _).mp ((List.mem_rotate).mp (List.getElem_mem _))
        rcases (D.hxy_mem_C (f k) r _ _).mp hCr with hX | hY
        · exfalso
          obtain ⟨tX, _, htX2, _, heqX⟩ := (D.hc_mem_X r (f k) _).mp ⟨_, hX.1, hX.2, _, rfl⟩
          have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
          have hidx := (hnd.getElem_inj_iff).mp (heq.trans heqX.symm)
          have hsep := D.hc_strict r (show (⟨(f k).1, by omega⟩ : Fin (2 * w)) <
              ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          have hd := d.2; dsimp only [r] at hidx htX2 hsep hc0 hc1; omega
        · dsimp only [r] at hY hle; omega
      · intro htr
        have htr1 : D.yLo (f k) r ≤ D.xLo (f k) ⟨r₀ + p, hrp⟩ + t ∧ D.xLo (f k) ⟨r₀ + p, hrp⟩ + t ≤ D.yHi (f k) r := by
          dsimp only [r] at hle hor ⊢; omega
        obtain ⟨tY, htY1, htY2, _, heqY⟩ := (D.hc_mem_Y r (f k) _).mp ⟨_, htr1.1, htr1.2, _, rfl⟩
        simp only [orthYSlot, ↓reduceIte] at htY1 htY2
        simp only [List.mem_ofFn]
        refine ⟨⟨D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - tY, by dsimp only [r] at htY1 htY2 hc0 hc1 ⊢; omega⟩, ?_⟩
        convert heqY using 2; dsimp only [r] at htY1 htY2 hc0 hc1 ⊢; omega
    · have hrevF : revY = false := by cases revY <;> simp_all
      subst hrevF
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      have hle := hxy_le (f k) (show r ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have hor := D.hxy_ord (f k) r
      have hc0 := hc_le_Yfwd r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_Yfwd r (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      constructor
      · intro hmem; simp only [List.mem_ofFn] at hmem; rcases hmem with ⟨d, heq⟩
        have hCr : (D.pO (f k)).verts[D.xLo (f k) ⟨r₀ + p, hrp⟩ + t]'(by have := D.hxy_ord (f k) ⟨r₀ + p, hrp⟩; omega) ∈ (C r).verts := by
          rw [← heq]; exact (D.hringCyc_verts r _).mp ((List.mem_rotate).mp (List.getElem_mem _))
        rcases (D.hxy_mem_C (f k) r _ _).mp hCr with hX | hY
        · exfalso
          obtain ⟨tX, _, htX2, _, heqX⟩ := (D.hc_mem_X r (f k) _).mp ⟨_, hX.1, hX.2, _, rfl⟩
          have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
          have hidx := (hnd.getElem_inj_iff).mp (heq.trans heqX.symm)
          have hsep := D.hc_strict r (show (⟨(f k).1, by omega⟩ : Fin (2 * w)) <
              ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          have hd := d.2; dsimp only [r] at hidx htX2 hsep hc0 hc1; omega
        · dsimp only [r] at hY hle; omega
      · intro htr
        have htr1 : D.yLo (f k) r ≤ D.xLo (f k) ⟨r₀ + p, hrp⟩ + t ∧ D.xLo (f k) ⟨r₀ + p, hrp⟩ + t ≤ D.yHi (f k) r := by
          dsimp only [r] at hle hor ⊢; omega
        obtain ⟨tY, htY1, htY2, _, heqY⟩ := (D.hc_mem_Y r (f k) _).mp ⟨_, htr1.1, htr1.2, _, rfl⟩
        simp only [orthYSlot, Bool.false_eq_true, ↓reduceIte] at htY1 htY2
        simp only [List.mem_ofFn]
        refine ⟨⟨tY - D.cLo r ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩, by dsimp only [r] at htY1 htY2 hc0 hc1 ⊢; omega⟩, ?_⟩
        convert heqY using 2; dsimp only [r] at htY1 htY2 hc0 hc1 ⊢; omega
  · -- `(M.horiz j)[t] ∈ M.vert k ↔ qLo k j ≤ t ∧ t ≤ qHi k j`.
    intro k j t ht
    dsimp only [M, OrthMeshView.toMesh] at ht ⊢
    split_ifs with hj hrev
    · simp only [hj, ↓reduceDIte] at ht
      let r : Fin s := ⟨r₀ + p - j.1, by omega⟩
      have hle := hxy_le (f k) (show r ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have hor := D.hxy_ord (f k) r
      have hc0 := hc_le_X r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_X r (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [List.length_ofFn] at ht; simp only [List.getElem_ofFn, pathSlice_verts_mem]
      constructor
      · rintro ⟨m, _, _, hmlt, heq⟩
        have hCr : (D.pO (f k)).verts[m]'hmlt ∈ (C r).verts := by
          rw [heq]; exact (D.hringCyc_verts r _).mp ((List.mem_rotate).mp (List.getElem_mem _))
        have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
        rcases (D.hxy_mem_C (f k) r m hmlt).mp hCr with hX | hY
        · obtain ⟨tX, htX1, htX2, _, heqX⟩ := (D.hc_mem_X r (f k) _).mp ⟨m, hX.1, hX.2, hmlt, rfl⟩
          have hidx := (hnd.getElem_inj_iff).mp (heq.symm.trans heqX.symm)
          dsimp only [r] at htX1 htX2 hc0 hidx; omega
        · exfalso
          obtain ⟨tY, htY1, _, _, heqY⟩ := (D.hc_mem_Y r (f k) _).mp ⟨m, hY.1, hY.2, hmlt, rfl⟩
          have hidx := (hnd.getElem_inj_iff).mp (heq.symm.trans heqY.symm)
          have hsep := D.hc_strict r (show (⟨(f ⟨w_sub - 1, by omega⟩).1, by omega⟩ : Fin (2 * w)) < orthYSlot revY w (f k) from
            Fin.lt_def.mpr (by cases revY <;> simp only [orthYSlot, Bool.false_eq_true, ↓reduceIte] <;> omega))
          dsimp only [r] at hidx htY1 hsep hc0 hc1; omega
      · intro htr
        have htr1 : D.cLo r ⟨(f k).1, by omega⟩ ≤ D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + t ∧
            D.cLo r ⟨(f ⟨0, hw_sub⟩).1, by omega⟩ + t ≤ D.cHi r ⟨(f k).1, by omega⟩ := by
          dsimp only [r] at hc0 ⊢; omega
        obtain ⟨m, hm1, hm2, hmlt, heq⟩ := (D.hc_mem_X r (f k) _).mpr ⟨_, htr1.1, htr1.2, _, rfl⟩
        exact ⟨m, by dsimp only [r] at hle hor hm1 hm2; omega, by dsimp only [r] at hle hor hm1 hm2; omega, hmlt, heq⟩
    · subst hrev
      simp only [hj, ↓reduceDIte, ↓reduceIte] at ht
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      have hle := hxy_le (f k) (show r ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have hor := D.hxy_ord (f k) r
      have hc0 := hc_le_Yrev r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_Yrev r (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [List.length_ofFn] at ht; simp only [List.getElem_ofFn, pathSlice_verts_mem]
      constructor
      · rintro ⟨m, _, _, hmlt, heq⟩
        have hCr : (D.pO (f k)).verts[m]'hmlt ∈ (C r).verts := by
          rw [heq]; exact (D.hringCyc_verts r _).mp ((List.mem_rotate).mp (List.getElem_mem _))
        have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
        rcases (D.hxy_mem_C (f k) r m hmlt).mp hCr with hX | hY
        · exfalso
          obtain ⟨tX, _, htX2, _, heqX⟩ := (D.hc_mem_X r (f k) _).mp ⟨m, hX.1, hX.2, hmlt, rfl⟩
          have hidx := (hnd.getElem_inj_iff).mp (heq.symm.trans heqX.symm)
          have hsep := D.hc_strict r (show (⟨(f k).1, by omega⟩ : Fin (2 * w)) <
              ⟨2 * w - 1 - (f ⟨w_sub - 1, by omega⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          dsimp only [r] at hidx htX2 hsep hc0 hc1; omega
        · obtain ⟨tY, htY1, htY2, _, heqY⟩ := (D.hc_mem_Y r (f k) _).mp ⟨m, hY.1, hY.2, hmlt, rfl⟩
          simp only [orthYSlot, ↓reduceIte] at htY1 htY2
          have hidx := (hnd.getElem_inj_iff).mp (heq.symm.trans heqY.symm)
          dsimp only [r] at htY1 htY2 hc0 hc1 hidx; omega
      · intro htr
        have htr1 : D.cLo r (orthYSlot true w (f k)) ≤ D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - t ∧
            D.cHi r ⟨2 * w - 1 - (f ⟨0, hw_sub⟩).1, by omega⟩ - t ≤ D.cHi r (orthYSlot true w (f k)) := by
          simp only [orthYSlot, ↓reduceIte]; dsimp only [r] at hc0 hc1 ⊢; omega
        obtain ⟨m, hm1, hm2, hmlt, heq⟩ := (D.hc_mem_Y r (f k) _).mpr ⟨_, htr1.1, htr1.2, _, rfl⟩
        exact ⟨m, by dsimp only [r] at hle hor hm1 hm2; omega, by dsimp only [r] at hle hor hm1 hm2; omega, hmlt, heq⟩
    · have hrevF : revY = false := by cases revY <;> simp_all
      subst hrevF
      simp only [hj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at ht
      let r : Fin s := ⟨r₀ + 1 + (j.1 - p), by omega⟩
      have hle := hxy_le (f k) (show r ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
      have hor := D.hxy_ord (f k) r
      have hc0 := hc_le_Yfwd r (show (⟨0, hw_sub⟩ : Fin w_sub) ≤ k from Nat.zero_le _)
      have hc1 := hc_le_Yfwd r (show k ≤ ⟨w_sub - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [List.length_ofFn] at ht; simp only [List.getElem_ofFn, pathSlice_verts_mem]
      constructor
      · rintro ⟨m, _, _, hmlt, heq⟩
        have hCr : (D.pO (f k)).verts[m]'hmlt ∈ (C r).verts := by
          rw [heq]; exact (D.hringCyc_verts r _).mp ((List.mem_rotate).mp (List.getElem_mem _))
        have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
        rcases (D.hxy_mem_C (f k) r m hmlt).mp hCr with hX | hY
        · exfalso
          obtain ⟨tX, _, htX2, _, heqX⟩ := (D.hc_mem_X r (f k) _).mp ⟨m, hX.1, hX.2, hmlt, rfl⟩
          have hidx := (hnd.getElem_inj_iff).mp (heq.symm.trans heqX.symm)
          have hsep := D.hc_strict r (show (⟨(f k).1, by omega⟩ : Fin (2 * w)) <
              ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          dsimp only [r] at hidx htX2 hsep hc0 hc1; omega
        · obtain ⟨tY, htY1, htY2, _, heqY⟩ := (D.hc_mem_Y r (f k) _).mp ⟨m, hY.1, hY.2, hmlt, rfl⟩
          simp only [orthYSlot, Bool.false_eq_true, ↓reduceIte] at htY1 htY2
          have hidx := (hnd.getElem_inj_iff).mp (heq.symm.trans heqY.symm)
          dsimp only [r] at htY1 htY2 hc0 hc1 hidx; omega
      · intro htr
        have htr1 : D.cLo r (orthYSlot false w (f k)) ≤ D.cLo r ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩ + t ∧
            D.cLo r ⟨w + (f ⟨0, hw_sub⟩).1, by omega⟩ + t ≤ D.cHi r (orthYSlot false w (f k)) := by
          simp only [orthYSlot, Bool.false_eq_true, ↓reduceIte]; dsimp only [r] at hc0 hc1 ⊢; omega
        obtain ⟨m, hm1, hm2, hmlt, heq⟩ := (D.hc_mem_Y r (f k) _).mpr ⟨_, htr1.1, htr1.2, _, rfl⟩
        exact ⟨m, by dsimp only [r] at hle hor hm1 hm2; omega, by dsimp only [r] at hle hor hm1 hm2; omega, hmlt, heq⟩
  · -- Middle-vertex property for `t ∈ [xLo (f k) r₀, yHi (f k) r₀]`.
    intro k t ht h1 h2
    have h01 := D.hxy_ring_ord (f k) (show (⟨r₀, by omega⟩ : Fin s) < ⟨r₀ + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have h1top := hxy_le (f k) (show (⟨r₀ + 1, by omega⟩ : Fin s) ≤ ⟨r₀ + p, hrp⟩ from Fin.mk_le_mk.mpr (by omega))
    have ho0 := D.hxy_ord (f k) ⟨r₀, by omega⟩; have ho1 := D.hxy_ord (f k) ⟨r₀ + 1, by omega⟩
    refine ⟨t - D.xLo (f k) ⟨r₀ + p, hrp⟩, by simp [M, OrthMeshView.toMesh, pathSlice_length]; omega, ?_, ?_, ?_⟩
    · dsimp only [M, OrthMeshView.toMesh]
      rw [dite_eq_left (by omega : p - 1 < p)]
      have hr : (⟨r₀ + p - (p - 1), by omega⟩ : Fin s) = ⟨r₀ + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr]; omega
    · dsimp only [M, OrthMeshView.toMesh]
      rw [dite_eq_right (by omega : ¬ p < p)]
      have hr : (⟨r₀ + 1 + (p - p), by omega⟩ : Fin s) = ⟨r₀ + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr]; omega
    · simp only [M, OrthMeshView.toMesh, pathSlice_getElem]; congr 1; omega
  · -- Horizontal paths avoid `CI_{r₀}`.
    intro j v hv hvCI
    by_cases hj : j.1 < p
    · exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN
        (show (⟨r₀, by omega⟩ : Fin s) < ⟨r₀ + p - j.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
        hvCI (Or.inr ((hhoriz_ring' j v hv).1 hj))
    · exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN
        (show (⟨r₀, by omega⟩ : Fin s) < ⟨r₀ + 1 + (j.1 - p), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
        hvCI (Or.inr ((hhoriz_ring' j v hv).2 hj))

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
        (C ⟨r₀, by omega⟩)).verts) :=
  let V : OrthMeshView T hR arcChoice hs hN w true :=
    { hw_pos := D.hw_pos, pO := D.pO, hpO_path := D.hpO_path, hpO_disj := D.hpO_disj,
      mid := D.mid, xLo := D.xLo, xHi := D.xHi, yLo := D.yLo, yHi := D.yHi,
      hxy_ord := D.hxy_ord,
      hxy_ring_ord := D.hxy_ring_ord, hxy_mem_C := D.hxy_mem_C,
      ringCyc := D.ringCyc, hringCyc_isCycle := D.hringCyc_isCycle,
      hringCyc_verts := D.hringCyc_verts, rot := D.rot, cLo := D.cLo, cHi := D.cHi,
      hc_bounds := D.hc_bounds, hc_strict := D.hc_strict,
      hc_mem_X := D.hc_mem_X, hc_mem_Y := D.hc_mem_Y }
  V.toMesh_isMesh hCyl hp hrp hw_sub f hf

end

end Wall

end MinorDecomp
