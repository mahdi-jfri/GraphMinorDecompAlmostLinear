/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresFacts
import MinorDecomp.Nest.BandAlgoPlanarRunSpheresBridge
import MinorDecomp.Nest.BandAlgoPlanarRunSpheresBridgeSph
import MinorDecomp.Nest.BandAlgoPlanarRunSpheresPost
import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSphFacts
import MinorDecomp.Nest.BandAlgoPlanarRunSpheresBandAt
import MinorDecomp.Nest.BandAlgoPlanarRunHostAt
import MinorDecomp.Nest.BandAlgoPlanarCertCycles
import MinorDecomp.Nest.BandAlgoPlanarCertBand
import MinorDecomp.Nest.BandAlgoPlanarRunMainAux
import MinorDecomp.Nest.BandAlgoPlanarRunBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Perm.Subperm
import MinorDecomp.Wram.FastArithHook

/-!
# The Size of Stage (e) (`BandAlgoPlanarRunSpheresBridgeSize`)

Here we prove fact 7 of `BandAlgoPlanarRunSpheresFacts` (`lpRunSpheresSizeFact_holds`):
the memory and the time of stage (e) fit in the budget `planarPictureCost (lpRunSpheresC C_strip)`
of the run. Write `E` for the length of the input words, `n` for `I.n`, and `C` for `C_strip I.p`.
The budget is `(10¹³ C + 10¹⁴) (n + 1)² (E + 1)`.

Everything is a multiple of the slot size `S` (`lpRunSpheresCapOf`), so we first bound `S`.

1. The slot size counts the tables of the refined band, the two lists of the openings, and the
   traces. The tables of stages (b) and (c) fit in the memory of those stages (the facts
   `hRectCard`, `hRefCard` of the run), and the run bounds that memory by a constant times
   `(C + 1)(E + 1)` (`lpRunMain_rect_bounds`, `lpRunMain_ref_bounds`).
2. Each of the `3n + 2` traces of an opening is at most as long as the level cycle it traces,
   and a level cycle has distinct vertices of the graph. So the traces add at most
   `6 (3n + 2) E` to `S`, and `S ≤ 1.2 · 10⁷ (C + 10)(n + 1)(E + 1)` (`cap_arith`).

The memory of stage (e) is `S` times `3n + 2` plus a multiple of `S` and of `E`. The time is
the time of the two spheres, again `S` times `3n + 2`, plus the host peel and the band outputs.
The facts of the two sphere peels and of the host peel (facts 2 and 3) bound their tables by
`S`. The cuts of the band outputs walk over the gap radial paths of each opening once. The gap
radial paths are distinct radial paths of the input, so together they have at most `E` vertices.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet planarCyclesDet

/-! ## 1. Lists and sums -/

/-- A list of distinct numbers below `N` has at most `N` entries. -/
private theorem nodup_length_le {l : List ℕ} {N : ℕ} (hnd : l.Nodup) (h : ∀ v ∈ l, v < N) :
    l.length ≤ N := by
  simpa using (List.Nodup.subperm hnd fun v hv => List.mem_range.2 (h v hv)).length_le

/-- If each entry of a list of lists has at most `N` entries, then the flat list has at most the
length times `N` entries. -/
private theorem flatten_length_le (Γs : List (List ℕ)) (N : ℕ)
    (h : ∀ i < Γs.length, (Γs.getD i []).length ≤ N) : Γs.flatten.length ≤ Γs.length * N := by
  induction Γs with
  | nil => simp
  | cons γ Γs ih =>
    have h0 : γ.length ≤ N := by simpa using h 0 (by simp)
    have ih' := ih fun i hi => by
      simpa using h (i + 1) (by simp only [List.length_cons]; wr_omega)
    have hm : (Γs.length + 1) * N = Γs.length * N + N := by ring
    rw [List.flatten_cons, List.length_append, List.length_cons, hm]
    wr_omega

/-- The sum over `k < N` of `a f(k) + b`. -/
private theorem sum_range_map (f : ℕ → ℕ) (a b N : ℕ) :
    ((List.range N).map fun k => a * f k + b).sum = a * ∑ k ∈ Finset.range N, f k + b * N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- The sum over `k < N` of `a f(k) + b` is at most `a E + b N` when the sum of `f(k)` is at most
`E`. -/
private theorem sum_range_le (f : ℕ → ℕ) (a b N E : ℕ) (h : ∑ k ∈ Finset.range N, f k ≤ E) :
    ((List.range N).map fun k => a * f k + b).sum ≤ a * E + b * N := by
  rw [sum_range_map]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left a h) _

/-! ## 2. The traces and the level cycles -/

/-- A trace is at most as long as the graph has vertices, when the labels of its flags are the
nodes of a cycle of the graph. The labels are the vertices of the cycle that are nodes, and the
cycle has distinct vertices. -/
private theorem trace_length_le {G : Graph} {M : NodeMap} {Γ : List ℕ} {D : Cycle}
    (hD : D.IsCycleIn G) (hΓ : (lcFlagsFin M Γ).map Fin.val = Γ)
    (hlab : ∀ p : ℕ → Bool, (∀ v ∈ D.verts, p v = true ↔ M.IsNode v) →
      ((lcFlagsFin M Γ).map fun z => M.labN z.1 - 1) = D.verts.filter p) :
    Γ.length ≤ G.n := by
  classical
  obtain ⟨-, -, hnd, -, hlt, -⟩ := hD
  have h := congrArg List.length
    (hlab (fun v => decide (M.IsNode v)) fun v _ => decide_eq_true_iff)
  have hl := congrArg List.length hΓ
  rw [List.length_map] at h hl
  have hf := List.length_filter_le (fun v => decide (M.IsNode v)) D.verts
  have hn := nodup_length_le hnd hlt
  wr_omega

/-- The traces of both openings have at most `(3n + 2)` times the vertices of the graph, and the
top level cycles at most the vertices of the graph. -/
private theorem traces_le {I : Lemma107PlanarInput} {st : PlanarStripOut} {cc : PlanarCropCert I}
    {rc2 : PlanarRectDet} {rb : PlanarRefBandDet} {bc : PlanarBandCertAt I st cc rc2 rb}
    {cyc : PlanarCyclesDet} (cycc : PlanarCyclesCertAt I st cc rc2 rb bc cyc) :
    cyc.Γ1.flatten.length ≤ (3 * I.n + 2) * I.S.graph.n ∧
      cyc.Γ2.flatten.length ≤ (3 * I.n + 2) * I.S.graph.n ∧
      (cyc.D1.getD (3 * I.n + 1) ⟨[], []⟩).verts.length ≤ I.S.graph.n ∧
      (cyc.D2.getD (3 * I.n + 1) ⟨[], []⟩).verts.length ≤ I.S.graph.n := by
  have hl1 := cycc.hΓ1_len
  have hl2 := cycc.hΓ2_len
  have hA1 : cyc.Γ1.flatten.length ≤ cyc.Γ1.length * I.S.graph.n := by
    refine flatten_length_le _ _ fun i hi => ?_
    obtain ⟨h1, -, -, -, -, h6⟩ := cycc.hΓ1_spec ⟨i, by wr_omega⟩
    exact trace_length_le ((bc.G.sph _).D_cyc _) h1 h6
  have hA2 : cyc.Γ2.flatten.length ≤ cyc.Γ2.length * I.S.graph.n := by
    refine flatten_length_le _ _ fun i hi => ?_
    obtain ⟨h1, -, -, -, -, h6⟩ := cycc.hΓ2_spec ⟨i, by wr_omega⟩
    exact trace_length_le ((bc.G.sph _).D_cyc _) h1 h6
  rw [hl1] at hA1
  rw [hl2] at hA2
  have hD1 : cyc.D1.getD (3 * I.n + 1) ⟨[], []⟩ =
      (bc.G.sph ⟨0, by decide⟩).D ⟨3 * I.n + 1, by wr_omega⟩ :=
    cycc.hD1_get ⟨3 * I.n + 1, by wr_omega⟩
  have hD2 : cyc.D2.getD (3 * I.n + 1) ⟨[], []⟩ =
      (bc.G.sph ⟨1, by decide⟩).D ⟨3 * I.n + 1, by wr_omega⟩ :=
    cycc.hD2_get ⟨3 * I.n + 1, by wr_omega⟩
  obtain ⟨-, -, hnd1, -, hlt1, -⟩ := (bc.G.sph ⟨0, by decide⟩).D_cyc ⟨3 * I.n + 1, by wr_omega⟩
  obtain ⟨-, -, hnd2, -, hlt2, -⟩ := (bc.G.sph ⟨1, by decide⟩).D_cyc ⟨3 * I.n + 1, by wr_omega⟩
  rw [hD1, hD2]
  exact ⟨hA1, hA2, nodup_length_le hnd1 hlt1, nodup_length_le hnd2 hlt2⟩

/-! ## 3. The slot size -/

/-- The slot size is at most three times the tables of stage (c), plus the tables of stage (b),
plus the traces. The tables of stage (c) hold the flags, five words per cell, the flat lists of
the cells and the gap lists; the tables of stage (b) hold the side lists. -/
private theorem cap_le_cards (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ)
    (h1 : (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).Γ1.flatten.length
        ≤ (3 * I.n + 2) * I.S.graph.n)
    (h2 : (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).Γ2.flatten.length
        ≤ (3 * I.n + 2) * I.S.graph.n) :
    lpRunSpheresCapOf I st ≤ 3 * lpRefBandTabsCard I st surfCh + lpRectTabsCard I st +
      6 * ((3 * I.n + 2) * I.S.graph.n) + 3 * I.n + 30 := by
  unfold lpRunSpheresCapOf lpRefBandTabsCard lpRectTabsCard
  simp only [lpRunRB]
  wr_omega

/-- The arithmetic of the bound on the slot size. -/
private theorem cap_arith (A n E gn S R1 R2 : ℕ) (hgn : gn ≤ E)
    (hS : S ≤ 3 * R1 + R2 + 6 * ((3 * n + 2) * gn) + 3 * n + 30)
    (h1 : R1 ≤ (3960000 * A + 16502100) * (E + 1)) (h2 : R2 ≤ (12000 * A + 50004) * (E + 1)) :
    S ≤ 12000000 * ((A + 10) * ((n + 1) * (E + 1))) := by
  have e1 : (3960000 * A + 16502100) * (E + 1) =
      3960000 * (A * (E + 1)) + 16502100 * (E + 1) := by ring
  have e2 : (12000 * A + 50004) * (E + 1) = 12000 * (A * (E + 1)) + 50004 * (E + 1) := by ring
  have e3 : 12000000 * ((A + 10) * ((n + 1) * (E + 1))) =
      12000000 * (A * ((n + 1) * (E + 1))) + 120000000 * ((n + 1) * (E + 1)) := by ring
  have hPE : E + 1 ≤ (n + 1) * (E + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hPn : n + 1 ≤ (n + 1) * (E + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hAE : A * (E + 1) ≤ A * ((n + 1) * (E + 1)) := Nat.mul_le_mul_left _ hPE
  have hg : (3 * n + 2) * gn ≤ 3 * ((n + 1) * (E + 1)) := by
    calc (3 * n + 2) * gn ≤ (3 * (n + 1)) * (E + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      _ = 3 * ((n + 1) * (E + 1)) := by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3]
  wr_omega

/-! ## 4. The spheres, the host and the band outputs -/

/-- The slot size of each sphere is the slot size of stage (e). -/
private theorem sph_S (z : LpRunSphStIn) (o : ℕ) : (z.sph o).pl.S = z.S := by
  unfold LpRunSphStIn.sph
  split_ifs <;> rfl

/-- The terminals and the flags of a peeled sphere fit in a slot. The terminals are the two lists of
the opening and its two ends. -/
private theorem sph_bounds (z : LpRunSphStIn) (o : ℕ) (h : (z.sph o).Ok) :
    (z.sph o).pl.sp.ports.length ≤ z.S ∧ (z.sph o).pl.sp.M.F ≤ z.S := by
  have hp : (z.sph o).pl.sp.ports = (z.sph o).pl.ports := lpRunSph_ports_eq ..
  have hSO := h.hSO
  have hSE := h.hSE
  rw [sph_S] at hSO hSE
  rw [hp, h.hports]
  simp only [bandOpeningDet, List.length_append, List.length_singleton, List.length_reverse]
  wr_omega

/-- The time of the host peel is at most `2000` slots. Its tables fit in a slot
(`LpRunHostIn.Ok`), and its time is linear in them. -/
private theorem host_cost_le (x : LpRunHostIn) (h : x.Ok) : lpRunHostCost x ≤ 2000 * x.S := by
  have := h.hmC
  have := h.hSF
  have := h.hSG1
  have := h.hSG2
  have := h.hSnc
  have := h.hS17
  simp only [lpRunHostCost, lcPeelCycleCost, peelMapSideCost, peelMapScanCost, peelMapBuildCost,
    markCycleFlagsCost, traceSideScanCost, alignCycleBySideCost, collectKeptFlagsCost,
    copyPeeledTablesCost, rewirePeelT1Cost]
  wr_omega

/-- The gap radial paths of one opening have at most `E` vertices together. They are distinct radial
paths of the input (`StrictMono`), and all the radial paths together have at most `E` vertices. -/
private theorem gap_sum_le (I : Lemma107PlanarInput) (o : Fin BandKind.planar.openings)
    (hmono : StrictMono (I.gap o)) :
    ∑ k : Fin (I.nG o), (I.P (I.gap o k)).verts.length ≤ I.enc.length := by
  have hsum : ∑ j : Fin I.K, (I.P j).verts.length ≤ I.enc.length := by
    have h := (planarInputBounds I).hrays_v_sum
    rwa [List.map_ofFn, List.sum_ofFn] at h
  calc ∑ k : Fin (I.nG o), (I.P (I.gap o k)).verts.length
      = ∑ j ∈ Finset.univ.image (I.gap o), (I.P j).verts.length :=
        (Finset.sum_image (f := fun j => (I.P j).verts.length)
          fun a _ b _ h => hmono.injective h).symm
    _ ≤ ∑ j : Fin I.K, (I.P j).verts.length :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ I.enc.length := hsum

/-- The time of the cuts of one opening is at most `435 E + 30`: each gap radial path costs `160`
steps per vertex and `275` more, the gap radial paths have at most `E` vertices together, and there
are at most `E` of them. -/
private theorem cuts_cost_le {I : Lemma107PlanarInput} (o : ℕ) (ho : o < 2)
    (hnG : (I.parts.getD (5 + o) []).length = I.nG ⟨o, ho⟩)
    (hgap : ∀ i (h : i < I.nG ⟨o, ho⟩),
      (I.parts.getD (5 + o) []).getD i 0 = (I.gap ⟨o, ho⟩ ⟨i, h⟩).1)
    (hmono : StrictMono (I.gap ⟨o, ho⟩)) (l1 l2 l3 : List ℕ) :
    lpRunSpheresCutsCost ⟨I, o, l1, l2, l3⟩ ≤ 435 * I.enc.length + 30 := by
  have hlen : ∀ k (hk : k < I.nG ⟨o, ho⟩), (⟨I, o, l1, l2, l3⟩ : LpRunCutsIn).lenAt k =
      (I.P (I.gap ⟨o, ho⟩ ⟨k, hk⟩)).verts.length := by
    intro k hk
    simp only [LpRunCutsIn.lenAt, LpRunCutsIn.step, LpRunCutIn.ray, LpRunCutIn.gIdx]
    rw [hgap k hk]
    unfold lpRunRay
    rw [dite_eq_left (I.gap ⟨o, ho⟩ ⟨k, hk⟩).2]
  have hsum : ∑ k ∈ Finset.range (I.nG ⟨o, ho⟩), (⟨I, o, l1, l2, l3⟩ : LpRunCutsIn).lenAt k ≤
      I.enc.length := by
    rw [Finset.sum_range]
    calc ∑ k : Fin (I.nG ⟨o, ho⟩), (⟨I, o, l1, l2, l3⟩ : LpRunCutsIn).lenAt k
        = ∑ k : Fin (I.nG ⟨o, ho⟩), (I.P (I.gap ⟨o, ho⟩ k)).verts.length :=
          Finset.sum_congr rfl fun k _ => hlen k.1 k.2
      _ ≤ I.enc.length := gap_sum_le I _ hmono
  have hG := (planarInputBounds I).hnG ⟨o, ho⟩
  unfold lpRunSpheresCutsCost
  simp only [LpRunCutsIn.nG]
  rw [hnG]
  calc _ ≤ 160 * I.enc.length + 275 * I.nG ⟨o, ho⟩ + 30 :=
        Nat.add_le_add_right (sum_range_le _ 160 275 _ _ hsum) 30
    _ ≤ 435 * I.enc.length + 30 := by wr_omega

/-- The time of the band outputs is at most `340 S + 1500 E + 1500`, when the terminals and the
flags of the two spheres fit in a slot, the top level cycles have at most `E` vertices, and the
cuts of each opening take at most `435 E + 30` steps. -/
private theorem band_cost_le (x : LpRunBandIn) {S E : ℕ} (hp0 : x.ports0.length ≤ S)
    (hp1 : x.ports1.length ≤ S) (hF0 : x.M0.F ≤ S) (hF1 : x.M1.F ≤ S)
    (hd0 : (x.Dv0.getD x.top []).length ≤ E) (hd1 : (x.Dv1.getD x.top []).length ≤ E)
    (hn : x.n ≤ E) (hm : x.I.S.graph.m ≤ E) (hnI : x.I.n ≤ E)
    (hc0 : lpRunSpheresCutsCost x.cuts0 ≤ 435 * E + 30)
    (hc1 : lpRunSpheresCutsCost x.cuts1 ≤ 435 * E + 30) :
    lpRunSpheresBandCost x ≤ 340 * S + 1500 * E + 1500 := by
  simp only [lpRunSpheresBandCost, lpRunSpheresOutCost, lpRunSpheresMarksCost]
  wr_omega

/-! ## 5. The fact 7 -/

/-- The arithmetic of the memory and the time of stage (e). Write
`Z = (n + 1)(C + 10)(n + 1)(E + 1)` for the budget over `10¹³`. The slot size is at most
`1.2 · 10⁷ Z / (n + 1)`, the memory is about `1.5 · 10⁹ Z`, and the time is about
`2.5 · 10¹¹ Z`. -/
private theorem final_arith (A n E S gn gm g0 g1 hc bc : ℕ)
    (hS : S ≤ 12000000 * ((A + 10) * ((n + 1) * (E + 1))))
    (hgn : gn ≤ E) (hgm : gm ≤ E) (hg0 : g0 ≤ E) (hg1 : g1 ≤ E) (hn : n ≤ E)
    (hhc : hc ≤ 2000 * S) (hbc : bc ≤ 340 * S + 1500 * E + 1500) :
    67 + 2 * lpRunSphSpace S n gn gm + 34 * S + lpRunBandSpace gn gm n g0 g1 ≤
        (10000000000000 * A + 100000000000000) * (n + 1) * (n + 1) * (E + 1) ∧
      2 * (lpRunSpheresSphCost S n + 400) + (hc + 200) + bc + 2000 + 500 ≤
        (10000000000000 * A + 100000000000000) * (n + 1) * (n + 1) * (E + 1) := by
  have hB : (10000000000000 * A + 100000000000000) * (n + 1) * (n + 1) * (E + 1) =
      10000000000000 * ((n + 1) * ((A + 10) * ((n + 1) * (E + 1)))) := by ring
  have hPE : E + 1 ≤ (n + 1) * (E + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hPY : (n + 1) * (E + 1) ≤ (A + 10) * ((n + 1) * (E + 1)) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hYZ : (A + 10) * ((n + 1) * (E + 1)) ≤ (n + 1) * ((A + 10) * ((n + 1) * (E + 1))) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hnS : (n + 1) * S ≤ 12000000 * ((n + 1) * ((A + 10) * ((n + 1) * (E + 1)))) := by
    calc (n + 1) * S ≤ (n + 1) * (12000000 * ((A + 10) * ((n + 1) * (E + 1)))) :=
          Nat.mul_le_mul_left _ hS
      _ = 12000000 * ((n + 1) * ((A + 10) * ((n + 1) * (E + 1)))) := by ring
  have h1 : (3 * n + 2) * gn ≤ 3 * ((n + 1) * (E + 1)) := by
    calc (3 * n + 2) * gn ≤ (3 * (n + 1)) * (E + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      _ = 3 * ((n + 1) * (E + 1)) := by ring
  have h2 : (3 * n + 2) * gm ≤ 3 * ((n + 1) * (E + 1)) := by
    calc (3 * n + 2) * gm ≤ (3 * (n + 1)) * (E + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      _ = 3 * ((n + 1) * (E + 1)) := by ring
  have h3 : (3 * n + 2) * (5 * S) ≤ 15 * ((n + 1) * S) := by
    calc (3 * n + 2) * (5 * S) ≤ (3 * (n + 1)) * (5 * S) := Nat.mul_le_mul_right _ (by wr_omega)
      _ = 15 * ((n + 1) * S) := by ring
  have h4 : (3 * n + 2) * (1500 * S + 1600) ≤
      4500 * ((n + 1) * S) + 4800 * ((n + 1) * (E + 1)) := by
    calc (3 * n + 2) * (1500 * S + 1600) ≤ (3 * (n + 1)) * (1500 * S + 1600 * (E + 1)) :=
          Nat.mul_le_mul (by wr_omega) (by wr_omega)
      _ = 4500 * ((n + 1) * S) + 4800 * ((n + 1) * (E + 1)) := by ring
  unfold lpRunSphSpace lpRunBandSpace lpRunSpheresSphCost
  rw [hB]
  constructor <;> wr_omega

/-- **Fact 7.** The memory and the time of stage (e), with `500` steps for the wrapper, are
at most the budget `planarPictureCost (lpRunSpheresC C_strip) I`. -/
public theorem lpRunSpheresSizeFact_holds (C_strip : ℕ → ℕ) : LpRunSpheresSizeFact C_strip := by
  intro I st surfCh hpre
  have hout := lpRunSpheresOuterFact_holds C_strip I st surfCh hpre
  have hsph := lpRunSpheresSphFact_holds C_strip I st surfCh hout hpre
  have hhost := lpRunSpheresHostFact_holds C_strip I st surfCh hout hpre
  obtain ⟨cc, srem, hst⟩ := hpre.hst
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre.hpre cc hst
  have cycc := planarCyclesDet_cert I cc bc
  obtain ⟨hΓ1, hΓ2, hD1, hD2⟩ := traces_le cycc
  obtain ⟨_, hnE, hgnE, hgmE, -⟩ := lpRunMain_crop_bounds I hpre.hpre
  have hB := planarInputBounds I
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hmono, _⟩ := hpre.hpre
  obtain ⟨hRectSp, hRectAlloc, -⟩ := lpRunMain_rect_bounds C_strip hpre.hpre hst hpre.hRle
  obtain ⟨hRefSp, hRefAlloc, -⟩ :=
    lpRunMain_ref_bounds C_strip hpre.hpre hst hpre.hRle hpre.hRectCard
  -- The slot size.
  have hS : lpRunSpheresCapOf I st ≤
      12000000 * ((C_strip I.p + 10) * ((I.n + 1) * (I.enc.length + 1))) :=
    cap_arith _ _ _ _ _ _ _ hgnE (cap_le_cards I st surfCh hΓ1 hΓ2)
      (hpre.hRefCard.trans (hRefSp.trans hRefAlloc))
      (hpre.hRectCard.trans (hRectSp.trans hRectAlloc))
  -- The two spheres.
  obtain ⟨hp0, hF0⟩ := sph_bounds _ 0 hsph.1
  obtain ⟨hp1, hF1⟩ := sph_bounds _ 1 hsph.2
  have h0 : (planarPictureDet I st).sh.sph0 = ((lpRunSphZ I st surfCh hout).sph 0).pl.sp :=
    lpRunPic_sph0 (lpRunSphZ I st surfCh hout)
  have h1 : (planarPictureDet I st).sh.sph1 = ((lpRunSphZ I st surfCh hout).sph 1).pl.sp :=
    lpRunPic_sph1 (lpRunSphZ I st surfCh hout)
  have hq0 : (lpRunBandData I st).ports0.length ≤ lpRunSpheresCapOf I st ∧
      (lpRunBandData I st).M0.F ≤ lpRunSpheresCapOf I st := by
    show (planarPictureDet I st).sh.sph0.ports.length ≤ _ ∧
      (planarPictureDet I st).sh.sph0.M.F ≤ _
    rw [h0]
    exact ⟨hp0, hF0⟩
  have hq1 : (lpRunBandData I st).ports1.length ≤ lpRunSpheresCapOf I st ∧
      (lpRunBandData I st).M1.F ≤ lpRunSpheresCapOf I st := by
    show (planarPictureDet I st).sh.sph1.ports.length ≤ _ ∧
      (planarPictureDet I st).sh.sph1.M.F ≤ _
    rw [h1]
    exact ⟨hp1, hF1⟩
  -- The band outputs.
  have hd0 : ((lpRunBandData I st).Dv0.getD (lpRunBandData I st).top []).length ≤
      I.enc.length := by
    show (((planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (lpRunRB I st)).D1.map Cycle.verts).getD (3 * I.n + 1) []).length ≤ _
    rw [lpRunSph_getD_map_verts]
    exact hD1.trans hgnE
  have hd1 : ((lpRunBandData I st).Dv1.getD (lpRunBandData I st).top []).length ≤
      I.enc.length := by
    show (((planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (lpRunRB I st)).D2.map Cycle.verts).getD (3 * I.n + 1) []).length ≤ _
    rw [lpRunSph_getD_map_verts]
    exact hD2.trans hgnE
  obtain ⟨hnG0, hnG1⟩ := lpRunIn_parts_nG I
  have hBand : lpRunSpheresBandCost (lpRunBandData I st) ≤
      340 * lpRunSpheresCapOf I st + 1500 * I.enc.length + 1500 :=
    band_cost_le _ hq0.1 hq1.1 hq0.2 hq1.2 hd0 hd1 hgnE hgmE hnE
      (cuts_cost_le 0 (by decide) hnG0 (lpRunIn_gap0 I) (hmono _) _ _ _)
      (cuts_cost_le 1 (by decide) hnG1 (lpRunIn_gap1 I) (hmono _) _ _ _)
  -- The host peel.
  have hH : lpRunHostCost (lpRunSphZ I st surfCh hout).host ≤ 2000 * lpRunSpheresCapOf I st :=
    host_cost_le _ hhost
  have hcost : lpRunSpheresHostCost I st =
      2 * (lpRunSpheresSphCost (lpRunSpheresCapOf I st) I.n + 400) +
        (lpRunHostCost (lpRunSphZ I st surfCh hout).host + 200) +
        lpRunSpheresBandCost (lpRunBandData I st) + 2000 := by
    unfold lpRunSpheresHostCost
    dsimp only
    rw [dite_eq_left hout]
  rw [hcost]
  exact final_arith (C_strip I.p) I.n I.enc.length (lpRunSpheresCapOf I st) I.S.graph.n
    I.S.graph.m (I.nG ⟨0, by decide⟩) (I.nG ⟨1, by decide⟩) _ _ hS hgnE hgmE (hB.hnG _)
    (hB.hnG _) hnE hH hBand

end MinorDecomp
