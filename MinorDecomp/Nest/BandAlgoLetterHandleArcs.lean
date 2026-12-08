/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossDet
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The contacts and the arcs of a cycle computed by the letter programs

The level cycles of Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* are glued from the middles of
paths and from arcs of a cycle. Each middle starts where a radial path last meets the cycle. The
letter programs find this contact with `lastIdxInMask`, the last place on the radial path that the
mask of the cycle marks. Since the radial path is orthogonal to the cycle, it meets the cycle in one
stretch, and the contact of the mathematics is the end of this stretch (`lastIdxInMask_eq_of_orth`).

The letter programs compute an arc of a cycle `C` from `u` to `v` with
`lcCycleArcAvoiding C u v avoid`: they walk forward along `C` from `u` to `v`, and if this walk
meets a vertex of `avoid`, they walk backward instead. The mathematics chooses its arcs by their
places on the cycle. Here we show that both give the same path
(`lcCycleArcAvoiding_eq`): a path that runs along `C`, from `u` to `v`, and misses a vertex
of `avoid` that lies on `C`, is the arc that the program computes.

The idea: each edge of the path is an edge of `C`, so each step of the path moves to the next or
to the previous vertex of `C`. A simple path cannot turn back, so it walks along `C` in one
direction. If it walks forward, it is the forward walk of the program, and this walk misses
`avoid`. If it walks backward, the forward walk covers the rest of `C`, so it meets the vertex of
`avoid` on `C`, and the program walks backward.

This holds for every kind of band.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. The last contact of a radial path with a cycle -/

/-- **The last contact of an orthogonal path with a cycle.** Let `R` meet the cycle `Cr` in one
stretch (`IsOrthogonalToCycle`), let vertex `a` of `R` lie on `Cr`, and let the edge of `R` after
it, if any, not be an edge of `Cr`. Then `a` ends the stretch, so it is the last place of `R`
that the mask of `Cr` marks. -/
theorem lastIdxInMask_eq_of_orth {N : ℕ} {Cr : Cycle} (hCr : ∀ v ∈ Cr.verts, v < N) {R : Path}
    (horth : IsOrthogonalToCycle R Cr) (hlen : R.edges.length + 1 = R.verts.length) {a : ℕ}
    (ha : a < R.verts.length) (haC : R.verts[a] ∈ Cr.verts)
    (hnext : ∀ h : a < R.edges.length, R.edges[a] ∉ Cr.edges) :
    lastIdxInMask (markListMask N Cr.verts) R.verts = a := by
  obtain ⟨a₀, a₁, -, ha₁, hv, he⟩ := horth
  have hseg := (hv ⟨a, ha⟩).mp haC
  -- The edge after `a` is not on `Cr`, so `a` ends the stretch.
  have ha_eq : a = a₁ := by
    by_contra hne
    have hlt : a < a₁ := lt_of_le_of_ne hseg.2 hne
    have hae : a < R.edges.length := by wr_omega
    exact hnext hae ((he ⟨a, hae⟩).mpr ⟨hseg.1, hlt⟩)
  refine lastIdxInMask_eq_unique _ _ ha ?_ fun k hk hak => ?_
  · exact (markListMask_getD_ne_zero N Cr.verts (hCr _ haC)).mpr haC
  · by_contra hne
    by_cases hkN : R.verts[k] < N
    · have hkC := (markListMask_getD_ne_zero N Cr.verts hkN).mp hne
      have := ((hv ⟨k, hk⟩).mp hkC).2
      dsimp only at this
      wr_omega
    · exact hne (List.getD_eq_default _ _ (by rw [markListMask_length]; wr_omega))

/-! ## 2. Steps along a cycle -/

/-- The place on the cycle `C` of vertex `t` of `P`. -/
private def arcPos (C : Cycle) (P : Path) (t : ℕ) : ℕ := C.verts.idxOf (P.verts.getD t 0)

/-- Step `t` of `P` moves forward along `C`, through the edge of `C` at its start. -/
private def ArcFwd (C : Cycle) (P : Path) (t : ℕ) : Prop :=
  arcPos C P (t + 1) = (arcPos C P t + 1) % C.verts.length ∧
    P.edges.getD t 0 = C.edges.getD (arcPos C P t) 0

/-- Step `t` of `P` moves backward along `C`, through the edge of `C` at its end. -/
private def ArcBwd (C : Cycle) (P : Path) (t : ℕ) : Prop :=
  arcPos C P t = (arcPos C P (t + 1) + 1) % C.verts.length ∧
    P.edges.getD t 0 = C.edges.getD (arcPos C P (t + 1)) 0

private theorem succ_mod_inj {a b L : ℕ} (ha : a < L) (hb : b < L)
    (h : (a + 1) % L = (b + 1) % L) : a = b := by
  rcases Nat.lt_or_ge (a + 1) L with ha' | ha'
  · rcases Nat.lt_or_ge (b + 1) L with hb' | hb'
    · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; wr_omega
    · have hb'' : b + 1 = L := by wr_omega
      rw [Nat.mod_eq_of_lt ha', hb'', Nat.mod_self] at h; wr_omega
  · have ha'' : a + 1 = L := by wr_omega
    rcases Nat.lt_or_ge (b + 1) L with hb' | hb'
    · rw [ha'', Nat.mod_self, Nat.mod_eq_of_lt hb'] at h; wr_omega
    · wr_omega

section Steps

variable {G : Graph} {V E : Set ℕ} {C : Cycle} {P : Path}

/-- A vertex of `P` on `C` sits at its place. -/
private theorem arcPos_get (hPv : ∀ v ∈ P.verts, v ∈ C.verts) {t : ℕ}
    (ht : t < P.verts.length) :
    arcPos C P t < C.verts.length ∧ C.verts.getD (arcPos C P t) 0 = P.verts.getD t 0 := by
  have hmem : P.verts.getD t 0 ∈ C.verts := by
    rw [List.getD_eq_getElem _ _ ht]; exact hPv _ (List.getElem_mem ht)
  have hlt : arcPos C P t < C.verts.length := List.idxOf_lt_length_iff.mpr hmem
  exact ⟨hlt, by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_idxOf hlt⟩

/-- Two vertices of a simple path `P` on `C` at the same place are the same vertex of `P`. -/
private theorem arcPos_inj (hP : P.IsPathIn G V E) (hPv : ∀ v ∈ P.verts, v ∈ C.verts)
    {a b : ℕ} (ha : a < P.verts.length) (hb : b < P.verts.length)
    (h : arcPos C P a = arcPos C P b) : a = b := by
  have hma : P.verts.getD a 0 ∈ C.verts := by
    rw [List.getD_eq_getElem _ _ ha]; exact hPv _ (List.getElem_mem ha)
  have hv : P.verts.getD a 0 = P.verts.getD b 0 := (List.idxOf_inj hma).mp h
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hv
  exact (List.Nodup.getElem_inj_iff hP.2.1).mp hv

/-- Each step of `P` moves forward or backward along `C`, since its edge is an edge of `C`. -/
private theorem arc_step (hC : C.IsCycleIn G) (hP : P.IsPathIn G V E)
    (hPe : ∀ e ∈ P.edges, e ∈ C.edges) {t : ℕ} (ht : t < P.edges.length) :
    ArcFwd C P t ∨ ArcBwd C P t := by
  obtain ⟨hL0, hEL, hVnd, -, -, hCj⟩ := hC
  obtain ⟨-, -, -, -, hPj⟩ := hP
  have he : P.edges[t] ∈ C.edges := hPe _ (List.getElem_mem ht)
  have hj : C.edges.idxOf P.edges[t] < C.edges.length := List.idxOf_lt_length_iff.mpr he
  have hCe : C.edges[C.edges.idxOf P.edges[t]] = P.edges[t] := List.getElem_idxOf hj
  obtain ⟨hm1, hJ1⟩ := hCj ⟨_, hj⟩
  obtain ⟨hm2, -, hJ2⟩ := hPj ⟨t, ht⟩
  have hJ1' : Joins (G.edge ⟨P.edges[t], hm2⟩) (C.verts.getD (C.edges.idxOf P.edges[t]) 0)
      (C.verts.getD ((C.edges.idxOf P.edges[t] + 1) % C.verts.length) 0) := by
    have hE : G.edge ⟨P.edges[t], hm2⟩ = G.edge ⟨C.edges[C.edges.idxOf P.edges[t]], hm1⟩ := by
      congr 1; exact Fin.ext hCe.symm
    rw [hE]; exact hJ1
  have hJ2' : Joins (G.edge ⟨P.edges[t], hm2⟩) (P.verts.getD t 0) (P.verts.getD (t + 1) 0) := hJ2
  clear hJ1 hJ2
  wr_set j := C.edges.idxOf P.edges[t] with hj_def
  have hjL : j < C.verts.length := hEL ▸ hj
  have hj1L : (j + 1) % C.verts.length < C.verts.length := Nat.mod_lt _ hL0
  have hpos_j : C.verts.idxOf (C.verts.getD j 0) = j := by
    rw [List.getD_eq_getElem _ _ hjL]; exact List.Nodup.idxOf_getElem hVnd j hjL
  have hpos_j1 : C.verts.idxOf (C.verts.getD ((j + 1) % C.verts.length) 0) =
      (j + 1) % C.verts.length := by
    rw [List.getD_eq_getElem _ _ hj1L]; exact List.Nodup.idxOf_getElem hVnd _ hj1L
  have hEt : P.edges.getD t 0 = C.edges.getD j 0 := by
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ hj, hCe]
  generalize G.edge ⟨P.edges[t], hm2⟩ = e at hJ1' hJ2'
  unfold Joins at hJ1' hJ2'
  unfold ArcFwd ArcBwd arcPos
  rcases hJ1' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJ2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left
    rw [← h3, h1, ← h4, h2, hpos_j, hpos_j1, hEt]
    exact ⟨rfl, rfl⟩
  · right
    rw [← h4, h2, ← h3, h1, hpos_j, hpos_j1, hEt]
    exact ⟨rfl, rfl⟩
  · right
    rw [← h3, h1, ← h4, h2, hpos_j, hpos_j1, hEt]
    exact ⟨rfl, rfl⟩
  · left
    rw [← h4, h2, ← h3, h1, hpos_j, hpos_j1, hEt]
    exact ⟨rfl, rfl⟩

/-- A simple path on `C` does not turn back: two consecutive steps have the same direction,
since otherwise vertices `t` and `t + 2` of the path sit at the same place. -/
private theorem arc_no_turn (hP : P.IsPathIn G V E) (hPv : ∀ v ∈ P.verts, v ∈ C.verts)
    {t : ℕ} (ht : t + 1 < P.edges.length) :
    ¬ (ArcFwd C P t ∧ ArcBwd C P (t + 1)) ∧ ¬ (ArcBwd C P t ∧ ArcFwd C P (t + 1)) := by
  have hlen := hP.2.2.1
  have h0 := (arcPos_get hPv (t := t) (by wr_omega)).1
  have h2 := (arcPos_get hPv (t := t + 2) (by wr_omega)).1
  have hne : t ≠ t + 2 := by wr_omega
  refine ⟨fun ⟨hf, hb⟩ => hne ?_, fun ⟨hb, hf⟩ => hne ?_⟩
  · refine arcPos_inj hP hPv (by wr_omega) (by wr_omega) (succ_mod_inj h0 h2 ?_)
    exact hf.1.symm.trans hb.1
  · refine arcPos_inj hP hPv (by wr_omega) (by wr_omega) ?_
    exact hb.1.trans hf.1.symm

/-- All steps of a simple path on `C` have the direction of its first step. -/
private theorem arc_all_dir (hC : C.IsCycleIn G) (hP : P.IsPathIn G V E)
    (hPv : ∀ v ∈ P.verts, v ∈ C.verts) (hPe : ∀ e ∈ P.edges, e ∈ C.edges) :
    (∀ t < P.edges.length, ArcFwd C P t) ∨ (∀ t < P.edges.length, ArcBwd C P t) := by
  rcases Nat.eq_zero_or_pos P.edges.length with h0 | hpos
  · exact Or.inl fun t ht => absurd ht (by wr_omega)
  have hind : ∀ (D : ℕ → Prop), D 0 → (∀ t, t + 1 < P.edges.length → D t → D (t + 1)) →
      ∀ t < P.edges.length, D t := by
    intro D hD0 hstep t ht
    induction t with
    | zero => exact hD0
    | succ k ih => exact hstep k ht (ih (by wr_omega))
  rcases arc_step hC hP hPe hpos with hf | hb
  · refine Or.inl (hind _ hf fun t ht hft => ?_)
    rcases arc_step hC hP hPe ht with h | h
    · exact h
    · exact absurd ⟨hft, h⟩ (arc_no_turn hP hPv ht).1
  · refine Or.inr (hind _ hb fun t ht hbt => ?_)
    rcases arc_step hC hP hPe ht with h | h
    · exact absurd ⟨hbt, h⟩ (arc_no_turn hP hPv ht).2
    · exact h

/-- The forward walk along `C` from place `st`, of `len` steps, as `lcCycleArcAvoiding` builds
it. -/
private def cycFwd (C : Cycle) (st len : ℕ) : Path :=
  ⟨(List.range (len + 1)).map fun d => C.verts.getD ((st + d) % C.verts.length) 0,
   (List.range len).map fun d => C.edges.getD ((st + d) % C.verts.length) 0⟩

/-- On a simple path on `C` whose steps all move forward, the place of vertex `t` is `t` steps
after the place of vertex `0`. -/
private theorem arc_pos_fwd (hP : P.IsPathIn G V E)
    (hPv : ∀ v ∈ P.verts, v ∈ C.verts) (hF : ∀ t < P.edges.length, ArcFwd C P t) :
    ∀ t, t ≤ P.edges.length → arcPos C P t = (arcPos C P 0 + t) % C.verts.length := by
  have hlen := hP.2.2.1
  have hst := (arcPos_get hPv (t := 0) (by wr_omega)).1
  intro t ht
  induction t with
  | zero => exact (Nat.mod_eq_of_lt hst).symm
  | succ k ih =>
    rw [(hF k (by wr_omega)).1, ih (by wr_omega), Nat.mod_add_mod, Nat.add_assoc]

/-- A simple path on `C` whose steps all move forward is the forward walk from the place of its
first vertex. -/
private theorem arc_eq_cycFwd (hP : P.IsPathIn G V E)
    (hPv : ∀ v ∈ P.verts, v ∈ C.verts) (hF : ∀ t < P.edges.length, ArcFwd C P t) :
    P = cycFwd C (arcPos C P 0) P.edges.length := by
  have hlen := hP.2.2.1
  have hpos := arc_pos_fwd hP hPv hF
  obtain ⟨verts, edges⟩ := P
  simp only [cycFwd] at hlen hpos hF ⊢
  congr 1
  · refine List.ext_getElem (by simp; wr_omega) fun t h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← hpos t (by simp at h2; wr_omega)]
    have := (arcPos_get (P := ⟨verts, edges⟩) hPv (t := t) h1).2
    rw [this, List.getD_eq_getElem _ _ h1]
  · refine List.ext_getElem (by simp) fun t h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← hpos t (by wr_omega)]
    have := (hF t h1).2
    rw [List.getD_eq_getElem _ _ h1] at this
    exact this

/-- Vertex `u` of `P.reverse` is vertex `|P| - 1 - u` of `P`. -/
private theorem rev_verts_getD (P : Path) {u : ℕ} (hu : u < P.verts.length) :
    P.reverse.verts.getD u 0 = P.verts.getD (P.verts.length - 1 - u) 0 := by
  simp only [Path.reverse]
  rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_reverse,
    List.getD_eq_getElem _ _ (by wr_omega)]

private theorem first_eq_getD (P : Path) : P.first = P.verts.getD 0 0 := by
  unfold Path.first; cases P.verts <;> rfl

private theorem last_eq_getD (P : Path) : P.last = P.verts.getD (P.verts.length - 1) 0 := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

private theorem mem_cycFwd_verts {C : Cycle} {st len x : ℕ} :
    x ∈ (cycFwd C st len).verts ↔ ∃ d ≤ len, C.verts.getD ((st + d) % C.verts.length) 0 = x := by
  simp only [cycFwd, List.mem_map, List.mem_range]
  exact ⟨fun ⟨d, hd, h⟩ => ⟨d, by wr_omega, h⟩, fun ⟨d, hd, h⟩ => ⟨d, by wr_omega, h⟩⟩

/-- A step of `P` backward along `C` is a step of `P.reverse` forward. -/
private theorem arc_bwd_rev (hP : P.IsPathIn G V E) {t : ℕ} (ht : t < P.edges.length)
    (hB : ArcBwd C P (P.edges.length - 1 - t)) : ArcFwd C P.reverse t := by
  have hlen := hP.2.2.1
  have hv : ∀ u, u < P.verts.length →
      P.reverse.verts.getD u 0 = P.verts.getD (P.verts.length - 1 - u) 0 :=
    fun u hu => rev_verts_getD P hu
  have he : P.reverse.edges.getD t 0 = P.edges.getD (P.edges.length - 1 - t) 0 := by
    simp only [Path.reverse]
    rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_reverse,
      List.getD_eq_getElem _ _ (by wr_omega)]
  have h1 : P.verts.length - 1 - (t + 1) = P.edges.length - 1 - t := by wr_omega
  have h2 : P.verts.length - 1 - t = P.edges.length - 1 - t + 1 := by wr_omega
  unfold ArcFwd arcPos
  unfold ArcBwd arcPos at hB
  rw [hv (t + 1) (by wr_omega), hv t (by wr_omega), he, h1, h2]
  exact ⟨hB.1, hB.2⟩

end Steps

/-! ## 3. The arc of the program -/

/-- `lcCycleArcAvoiding` in terms of the forward walks `cycFwd`. -/
private theorem lcCycleArcAvoiding_unfold (C : Cycle) (u v : ℕ) (avoid : List ℕ) :
    lcCycleArcAvoiding C u v avoid =
      if (cycFwd C (C.verts.idxOf u) (if C.verts.idxOf u ≤ C.verts.idxOf v then
          C.verts.idxOf v - C.verts.idxOf u else
          C.verts.idxOf v + C.verts.length - C.verts.idxOf u)).verts.any (fun x => x ∈ avoid) then
        ⟨(cycFwd C (C.verts.idxOf v) (C.verts.length - (if C.verts.idxOf u ≤ C.verts.idxOf v then
          C.verts.idxOf v - C.verts.idxOf u else
          C.verts.idxOf v + C.verts.length - C.verts.idxOf u))).verts.reverse,
         (cycFwd C (C.verts.idxOf v) (C.verts.length - (if C.verts.idxOf u ≤ C.verts.idxOf v then
          C.verts.idxOf v - C.verts.idxOf u else
          C.verts.idxOf v + C.verts.length - C.verts.idxOf u))).edges.reverse⟩
      else cycFwd C (C.verts.idxOf u) (if C.verts.idxOf u ≤ C.verts.idxOf v then
          C.verts.idxOf v - C.verts.idxOf u else
          C.verts.idxOf v + C.verts.length - C.verts.idxOf u) := rfl

/-- The steps of the forward walk from `a` to `(a + m) % L` number `m`, for `m < L`. -/
private theorem fwd_steps {a m L : ℕ} (ha : a < L) (hm : m < L) :
    (if a ≤ (a + m) % L then (a + m) % L - a else (a + m) % L + L - a) = m := by
  rcases Nat.lt_or_ge (a + m) L with h | h
  · rw [Nat.mod_eq_of_lt h]; simp
  · have hmod : (a + m) % L = a + m - L := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by wr_omega)]
    rw [hmod]; split_ifs <;> wr_omega

/-- The steps of the forward walk from `(a + m) % L` to `a` number `L - m`, for `0 < m < L`. -/
private theorem bwd_steps {a m L : ℕ} (ha : a < L) (hm0 : 0 < m) (hm : m < L) :
    (if (a + m) % L ≤ a then a - (a + m) % L else a + L - (a + m) % L) = L - m := by
  rcases Nat.lt_or_ge (a + m) L with h | h
  · rw [Nat.mod_eq_of_lt h]; split_ifs <;> wr_omega
  · have hmod : (a + m) % L = a + m - L := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by wr_omega)]
    rw [hmod]; split_ifs <;> wr_omega

/-- A place `p` on a cycle of length `L` is within `m` steps after `a`, or within `L - m` steps
after `(a + m) % L`. -/
private theorem place_split {a m L p : ℕ} (ha : a < L) (hm : m < L) (hp : p < L) :
    (∃ e ≤ m, (a + e) % L = p) ∨ (∃ d ≤ L - m, ((a + m) % L + d) % L = p) := by
  rcases Nat.lt_or_ge p a with hap | hap
  · rcases Nat.lt_or_ge m (p + L - a) with h | h
    · refine Or.inr ⟨p + L - a - m, by wr_omega, ?_⟩
      rcases Nat.lt_or_ge (a + m) L with h' | h'
      · rw [Nat.mod_eq_of_lt h', show a + m + (p + L - a - m) = p + L by wr_omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hp]
      · have hmod : (a + m) % L = a + m - L := by
          rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by wr_omega)]
        rw [hmod, show a + m - L + (p + L - a - m) = p by wr_omega, Nat.mod_eq_of_lt hp]
    · refine Or.inl ⟨p + L - a, h, ?_⟩
      rw [show a + (p + L - a) = p + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  · rcases Nat.lt_or_ge m (p - a) with h | h
    · refine Or.inr ⟨p - a - m, by wr_omega, ?_⟩
      rw [Nat.mod_eq_of_lt (show a + m < L by wr_omega), show a + m + (p - a - m) = p by wr_omega,
        Nat.mod_eq_of_lt hp]
    · exact Or.inl ⟨p - a, h, by rw [show a + (p - a) = p by wr_omega, Nat.mod_eq_of_lt hp]⟩

/-- **The arc of the program is the arc along the cycle.** Let `P` be a simple path of `G` whose
vertices and edges lie on the cycle `C`, and let `avoid` be a list of vertices that `P` misses,
one of which, `w`, lies on `C`. Then `lcCycleArcAvoiding C P.first P.last avoid = P`. -/
theorem lcCycleArcAvoiding_eq {G : Graph} {V E : Set ℕ} {C : Cycle} (hC : C.IsCycleIn G)
    {P : Path} (hP : P.IsPathIn G V E) (hPv : ∀ v ∈ P.verts, v ∈ C.verts)
    (hPe : ∀ e ∈ P.edges, e ∈ C.edges) {avoid : List ℕ} (hav : ∀ x ∈ avoid, x ∉ P.verts)
    {w : ℕ} (hw : w ∈ avoid) (hwC : w ∈ C.verts) :
    lcCycleArcAvoiding C P.first P.last avoid = P := by
  have hlen := hP.2.2.1
  have hLC : P.verts.length ≤ C.verts.length :=
    hP.2.1.length_le_of_subset fun v hv => hPv v hv
  have hmL : P.edges.length < C.verts.length := by wr_omega
  -- The direction of the path: forward, or backward with at least one step.
  have hdir : (∀ t < P.edges.length, ArcFwd C P t) ∨
      (0 < P.edges.length ∧ ∀ t < P.edges.length, ArcBwd C P t) := by
    rcases Nat.eq_zero_or_pos P.edges.length with h0 | hpos
    · exact Or.inl fun t ht => absurd ht (by wr_omega)
    · rcases arc_all_dir hC hP hPv hPe with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hpos, h⟩
  rw [lcCycleArcAvoiding_unfold]
  rcases hdir with hF | ⟨hpos, hB⟩
  · -- Forward: the path is the forward walk, which misses `avoid`.
    have hst := (arcPos_get hPv (t := 0) (by wr_omega)).1
    have hiu : C.verts.idxOf P.first = arcPos C P 0 := by rw [first_eq_getD]; rfl
    have hiv : C.verts.idxOf P.last = (arcPos C P 0 + P.edges.length) % C.verts.length := by
      rw [last_eq_getD, show P.verts.length - 1 = P.edges.length by wr_omega]
      exact arc_pos_fwd hP hPv hF _ le_rfl
    rw [hiu, hiv, fwd_steps hst hmL, ← arc_eq_cycFwd hP hPv hF]
    have hnot : ¬ (P.verts.any fun x => x ∈ avoid) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
      exact fun x hx hxa => hav x hxa hx
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  · -- Backward: the reverse path is a forward walk from the last vertex, and the forward walk of
    -- the program covers the rest of `C`, so it meets `w`.
    have hQ : P.reverse.IsPathIn G V E := Path.reverse_isPathIn hP
    have hQv : ∀ v ∈ P.reverse.verts, v ∈ C.verts := fun v hv =>
      hPv v (List.mem_reverse.mp hv)
    have hQlen : P.reverse.edges.length = P.edges.length := by simp [Path.reverse]
    have hFQ : ∀ t < P.reverse.edges.length, ArcFwd C P.reverse t := fun t ht =>
      arc_bwd_rev hP (by wr_omega) (hB _ (by wr_omega))
    have hst := (arcPos_get hQv (t := 0) (by simp [Path.reverse]; wr_omega)).1
    have hposQ := arc_pos_fwd hQ hQv hFQ
    have hiv : C.verts.idxOf P.last = arcPos C P.reverse 0 := by
      unfold arcPos
      rw [last_eq_getD, rev_verts_getD P (by wr_omega), Nat.sub_zero]
    have hiu : C.verts.idxOf P.first =
        (arcPos C P.reverse 0 + P.edges.length) % C.verts.length := by
      rw [← hQlen, ← hposQ _ le_rfl]
      unfold arcPos
      rw [first_eq_getD, rev_verts_getD P (by simp [Path.reverse]; wr_omega)]
      congr 2; simp [Path.reverse]; wr_omega
    have hPQ := arc_eq_cycFwd hQ hQv hFQ
    rw [hQlen] at hPQ
    rw [hiu, hiv, bwd_steps hst hpos hmL, show C.verts.length - (C.verts.length -
      P.edges.length) = P.edges.length by wr_omega, ← hPQ]
    -- The forward walk of the program meets `w`.
    have hw_in : w ∈ (cycFwd C ((arcPos C P.reverse 0 + P.edges.length) % C.verts.length)
        (C.verts.length - P.edges.length)).verts := by
      have hpw : C.verts.idxOf w < C.verts.length := List.idxOf_lt_length_iff.mpr hwC
      have hgw : C.verts.getD (C.verts.idxOf w) 0 = w := by
        rw [List.getD_eq_getElem _ _ hpw]; exact List.getElem_idxOf hpw
      rcases place_split hst hmL hpw with ⟨e, he, hpe⟩ | ⟨d, hd, hpd⟩
      · exfalso
        refine hav w hw (List.mem_reverse.mp ?_)
        change w ∈ P.reverse.verts
        rw [hPQ, mem_cycFwd_verts]
        exact ⟨e, he, by rw [hpe, hgw]⟩
      · exact mem_cycFwd_verts.mpr ⟨d, hd, by rw [hpd, hgw]⟩
    have hyes : ((cycFwd C ((arcPos C P.reverse 0 + P.edges.length) % C.verts.length)
        (C.verts.length - P.edges.length)).verts.any fun x => x ∈ avoid) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨w, hw_in, hw⟩
    simp only [hyes, ↓reduceIte]
    simp [Path.reverse]

end

end MinorDecomp
