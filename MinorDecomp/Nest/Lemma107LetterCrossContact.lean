module

public import MinorDecomp.Nest.Lemma107LetterCrossSetup
import MinorDecomp.Wram.FastArithHook

/-!
# The first contacts of the radial paths with `Ω_g`, and the paths of the annulus chords

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle `D_{3n+2}` into pieces. Two of the pieces lie in the annulus outside `C_g`. Each
is cut off by a path of the graph that runs from `Ω_g` along a radial path up to the cycle of the
extra level, along that cycle, and down another radial path to `Ω_g`.

A radial path may meet `Ω_g` many times, since it may run along `C_g`. The chord must meet `Ω_g`
only at its ends, so it stops at the first contact of each radial path with `Ω_g` (`letterFirst`).
The part of a radial path before its first contact lies outside `C_g` (`trimGapRadialAtCrop`), and
it holds all contacts with the later cycles (`letterFirst_spec`).

Here we build the path of such a chord from its three parts and prove what `letterChord_of_path`
asks of it (`letterAnnPath`).
-/

namespace MinorDecomp

@[expose] public section

/-- The place of the first vertex of a path that lies in a list. -/
def letterFirst (Ω : List ℕ) (P : Path) : ℕ := P.verts.findIdx fun v => decide (v ∈ Ω)

/-- The edges of a path lie in its set of edges. -/
theorem letterPath_edge_mem {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E) :
    ∀ e ∈ P.edges, e ∈ E := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact (hP.2.2.2.2 ⟨i, hi⟩).2.1

/-- The edges of a later part of a path lie among the edges of a longer part. -/
theorem letterSubpath_edges_mono {P : Path} {lo lo' hi : ℕ} (hlo : lo' ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ P.edges.length) :
    ∀ e ∈ (P.subpath lo hi).edges, e ∈ (P.subpath lo' hi).edges := by
  intro e he
  obtain ⟨q, hq1, hq2, hq, rfl⟩ := (Path.mem_subpath_edges_iff hlh hhi e).mp he
  exact (Path.mem_subpath_edges_iff (by wr_omega) hhi _).mpr ⟨q, by wr_omega, hq2, hq, rfl⟩

section Ring

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {g : Fin s} (rc : RingCropData T hR arcChoice hN g)

/-- The labels of the hole lie on the cycle `C_g`. -/
theorem letterΩ_mem_C {v : ℕ} (hv : v ∈ rc.Ω_g) : v ∈ (C g).verts := by
  obtain ⟨r, hr⟩ := rc.hΩ_cyc
  have h := List.mem_rotate.mp (hr.subset hv)
  unfold TracedMap.orientedVerts at h
  split_ifs at h
  · exact h
  · exact List.mem_reverse.mp h

/-- The labels of the hole miss every other cycle, since the cycles are disjoint. -/
theorem letterΩ_not_C {v : ℕ} (hv : v ∈ rc.Ω_g) {r : Fin s} (hr : g ≠ r) : v ∉ (C r).verts :=
  fun h => Set.disjoint_left.mp (hN.disjoint g r hr) (letterΩ_mem_C rc hv) h

variable (hCyl : R.IsCylindrical) {hs : 0 < s}
include hCyl

/-- **The first contact of a radial path with `Ω_g`.** It exists, no earlier vertex is in `Ω_g`, the
part before it lies outside `C_g`, and that part holds every vertex of the radial path on a later
cycle. This is `trimGapRadialAtCrop`, read through `letterFirst`. -/
theorem letterFirst_spec {P : Path} (hP : T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C P) :
    ∃ hf : letterFirst rc.Ω_g P < P.verts.length,
      P.verts[letterFirst rc.Ω_g P] ∈ rc.Ω_g ∧
      (∀ t (ht : t < letterFirst rc.Ω_g P), P.verts[t]'(by wr_omega) ∉ rc.Ω_g) ∧
      (P.subpath 0 (letterFirst rc.Ω_g P)).IsPathIn S.graph
        (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      ∀ r : Fin s, g < r → ∀ v ∈ P.verts, v ∈ (C r).verts →
        v ∈ (P.subpath 0 (letterFirst rc.Ω_g P)).verts := by
  classical
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨fg, hfg, hΩ, _, hPout, _, _, hnotI, hr⟩ :=
    trimGapRadialAtCrop T hR hCyl arcChoice hs hN rc hP
  have hpre : ∀ t (ht : t < fg), P.verts[t]'(by wr_omega) ∉ rc.Ω_g := fun t ht hvΩ =>
    hnotI t ht ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸
      (rc.hΩ_track _).mp hvΩ).1
  have heq : letterFirst rc.Ω_g P = fg := by
    unfold letterFirst
    rw [List.findIdx_eq hfg]
    exact ⟨decide_eq_true hΩ, fun j hj => decide_eq_false (hpre j hj)⟩
  have key : ∀ f, f = fg → ∃ hf : f < P.verts.length, P.verts[f] ∈ rc.Ω_g ∧
      (∀ t (ht : t < f), P.verts[t]'(by wr_omega) ∉ rc.Ω_g) ∧
      (P.subpath 0 f).IsPathIn S.graph
        (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      ∀ r : Fin s, g < r → ∀ v ∈ P.verts, v ∈ (C r).verts → v ∈ (P.subpath 0 f).verts := by
    rintro f rfl
    exact ⟨hfg, hΩ, hpre, hPout, fun r hgr v hv hC => (((hr r hgr).2.1 v).mpr ⟨hv, hC⟩).1⟩
  exact key _ heq

omit hCyl in
/-- A vertex of `Ω_g` on a path comes at or after its first contact. -/
theorem letterFirst_le {P : Path} {b : ℕ} (hb : b < P.verts.length) (hΩ : P.verts[b] ∈ rc.Ω_g) :
    letterFirst rc.Ω_g P ≤ b := by
  by_contra h
  have := List.not_of_lt_findIdx (p := fun v => decide (v ∈ rc.Ω_g)) (xs := P.verts) (i := b)
    (by unfold letterFirst at h; wr_omega)
  simp only [decide_eq_false_iff_not] at this
  exact this hΩ

/-- A contact of a radial path with a later cycle comes before its first contact with `Ω_g`. -/
theorem letterFirst_gt {P : Path} (hP : T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C P)
    {r : Fin s} (hgr : g < r) {a : ℕ} (ha : a < P.verts.length) (hC : P.verts[a] ∈ (C r).verts) :
    a < letterFirst rc.Ω_g P := by
  obtain ⟨hf, hfΩ, -, -, hsub⟩ := letterFirst_spec rc hCyl hP
  have hmem := hsub r hgr _ (List.getElem_mem ha) hC
  obtain ⟨q, -, hq2, hq, hqe⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hf _).mp hmem
  have hqa : q = a := (List.Nodup.getElem_inj_iff hP.1.1.2.1).mp hqe
  subst hqa
  by_contra hge
  have hfq : letterFirst rc.Ω_g P = q := by wr_omega
  have hfΩ' : P.verts[q] ∈ rc.Ω_g := by simpa only [hfq] using hfΩ
  exact letterΩ_not_C rc hfΩ' (ne_of_lt hgr) hC

/-- **The path of an annulus chord.** Let `U` and `V` be disjoint radial paths orthogonal to the
nest, and `A` a path on a later cycle `C r`, outside `C_g`, from the contact `U[aU]` to the contact
`V[aV]`. Suppose each radial path misses `C r` after its contact, up to its first contact with
`Ω_g`. Then going down `U` from its first contact with `Ω_g` to `U[aU]`, along `A`, and up `V` to
its first contact gives a path of the graph. Its edges lie outside `C_g`, and it meets `Ω_g` only at
its two ends. -/
theorem letterAnnPath {U V A : Path}
    (hU : T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C U)
    (hV : T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C V)
    (hA : A.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hUV : Disjoint {v | v ∈ U.verts} {v | v ∈ V.verts})
    {r : Fin s} (hgr : g < r) {aU aV : ℕ} (haU : aU < letterFirst rc.Ω_g U)
    (haV : aV < letterFirst rc.Ω_g V)
    (hU_off : ∀ t (ht : t < U.verts.length), aU < t → t ≤ letterFirst rc.Ω_g U →
      U.verts[t] ∉ (C r).verts)
    (hV_off : ∀ t (ht : t < V.verts.length), aV < t → t ≤ letterFirst rc.Ω_g V →
      V.verts[t] ∉ (C r).verts)
    (hAf : A.first = U.verts[aU]'(by
      have := (letterFirst_spec rc hCyl hU).1; wr_omega))
    (hAl : A.last = V.verts[aV]'(by
      have := (letterFirst_spec rc hCyl hV).1; wr_omega))
    (hA_C : ∀ v ∈ A.verts, v ∈ (C r).verts)
    (hA_E : ∀ e ∈ A.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges) :
    let Q := (((U.subpath aU (letterFirst rc.Ω_g U)).reverse).append A).append
      (V.subpath aV (letterFirst rc.Ω_g V))
    Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ 2 ≤ Q.verts.length ∧
    Q.first = U.verts[letterFirst rc.Ω_g U]'(letterFirst_spec rc hCyl hU).1 ∧
    Q.last = V.verts[letterFirst rc.Ω_g V]'(letterFirst_spec rc hCyl hV).1 ∧
    (∀ v, v ∈ Q.verts ↔ v ∈ (U.subpath aU (letterFirst rc.Ω_g U)).verts ∨ v ∈ A.verts ∨
      v ∈ (V.subpath aV (letterFirst rc.Ω_g V)).verts) ∧
    (∀ e ∈ Q.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges) ∧
    (∀ v ∈ Q.verts, v ∈ rc.Ω_g → v = Q.first ∨ v = Q.last) := by
  intro Q
  obtain ⟨hfU, hUΩ, hUpre, hUout, -⟩ := letterFirst_spec rc hCyl hU
  obtain ⟨hfV, hVΩ, hVpre, hVout, -⟩ := letterFirst_spec rc hCyl hV
  wr_set fU := letterFirst rc.Ω_g U with hfU_def
  wr_set fV := letterFirst rc.Ω_g V with hfV_def
  have hUp := hU.1.1
  have hVp := hV.1.1
  have hUs := Path.subpath_isPathIn hUp (le_of_lt haU) hfU
  have hVs := Path.subpath_isPathIn hVp (le_of_lt haV) hfV
  have hUr := Path.reverse_isPathIn hUs
  have hUr_ne : (U.subpath aU fU).reverse.verts ≠ [] := hUr.1
  have hA_ne : A.verts ≠ [] := hA.1
  have hVs_ne : (V.subpath aV fV).verts ≠ [] := hVs.1
  have hUs_ne : (U.subpath aU fU).verts ≠ [] := hUs.1
  -- The joins.
  have j1 : (U.subpath aU fU).reverse.last = A.first := by
    rw [Path.reverse_last hUs_ne, Path.subpath_first (le_of_lt haU) hfU, hAf]
  have j2 : A.last = (V.subpath aV fV).first := by
    rw [Path.subpath_first (le_of_lt haV) hfV, hAl]
  have hmemU : ∀ v, v ∈ (U.subpath aU fU).reverse.verts ↔ v ∈ (U.subpath aU fU).verts :=
    fun v => List.mem_reverse
  -- The first join meets only at its vertex.
  have hd1 : ∀ v ∈ (U.subpath aU fU).reverse.verts, v ∈ A.verts →
      v = (U.subpath aU fU).reverse.last := by
    intro v hv hvA
    obtain ⟨t, ht1, ht2, ht, rfl⟩ :=
      (Path.mem_subpath_verts_iff (le_of_lt haU) hfU v).mp ((hmemU v).mp hv)
    rw [j1, hAf]
    rcases Nat.lt_or_eq_of_le ht1 with h | h
    · exact (hU_off t ht h ht2 (hA_C _ hvA)).elim
    · subst h; rfl
  have hUA := Path.append_isPathIn hUr hA j1 hd1
  have hUA_ne : ((U.subpath aU fU).reverse.append A).verts ≠ [] := hUA.1
  have hUA_last : ((U.subpath aU fU).reverse.append A).last = A.last :=
    Path.append_last hUr_ne hA_ne j1
  have j12 : ((U.subpath aU fU).reverse.append A).last = (V.subpath aV fV).first :=
    hUA_last.trans j2
  have hd2 : ∀ v ∈ ((U.subpath aU fU).reverse.append A).verts, v ∈ (V.subpath aV fV).verts →
      v = ((U.subpath aU fU).reverse.append A).last := by
    intro v hv hvV
    obtain ⟨t, ht1, ht2, ht, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt haV) hfV v).mp hvV
    rcases (Path.mem_append_verts_iff hUr_ne hA_ne j1 _).mp hv with hvU | hvA
    · obtain ⟨t', -, -, ht', he⟩ :=
        (Path.mem_subpath_verts_iff (le_of_lt haU) hfU _).mp ((hmemU _).mp hvU)
      exact (Set.disjoint_left.mp hUV (he ▸ List.getElem_mem ht') (List.getElem_mem ht)).elim
    · rw [hUA_last, hAl]
      rcases Nat.lt_or_eq_of_le ht1 with h | h
      · exact (hV_off t ht h ht2 (hA_C _ hvA)).elim
      · subst h; rfl
  have hQ : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.append_isPathIn hUA hVs j12 hd2
  have hQ_first : Q.first = U.verts[fU] := by
    change (((U.subpath aU fU).reverse.append A).append (V.subpath aV fV)).first = _
    rw [Path.append_first hUA_ne, Path.append_first hUr_ne, Path.reverse_first hUs_ne,
      Path.subpath_last (le_of_lt haU) hfU]
  have hQ_last : Q.last = V.verts[fV] := by
    change (((U.subpath aU fU).reverse.append A).append (V.subpath aV fV)).last = _
    rw [Path.append_last hUA_ne hVs_ne j12, Path.subpath_last (le_of_lt haV) hfV]
  have hQ_verts : ∀ v, v ∈ Q.verts ↔ v ∈ (U.subpath aU fU).verts ∨ v ∈ A.verts ∨
      v ∈ (V.subpath aV fV).verts := by
    intro v
    rw [Path.mem_append_verts_iff hUA_ne hVs_ne j12, Path.mem_append_verts_iff hUr_ne hA_ne j1,
      hmemU, or_assoc]
  refine ⟨hQ, ?_, hQ_first, hQ_last, hQ_verts, ?_, ?_⟩
  · change 2 ≤ (((U.subpath aU fU).reverse.append A).verts ++ (V.subpath aV fV).verts.tail).length
    have : 2 ≤ ((U.subpath aU fU).reverse.append A).verts.length := by
      change 2 ≤ ((U.subpath aU fU).reverse.verts ++ A.verts.tail).length
      simp only [Path.reverse, List.length_append, List.length_reverse,
        Path.subpath_verts_length]
      wr_omega
    simp only [List.length_append]
    wr_omega
  · intro e he
    rcases (Path.mem_append_edges_iff _ _ e).mp he with he1 | he3
    · rcases (Path.mem_append_edges_iff _ _ e).mp he1 with heU | heA
      · have heU' : e ∈ (U.subpath aU fU).edges := List.mem_reverse.mp heU
        exact letterPath_edge_mem hUout e (letterSubpath_edges_mono (Nat.zero_le _)
          (le_of_lt haU) (by have := hUp.2.2.1; wr_omega) e heU')
      · exact hA_E e heA
    · exact letterPath_edge_mem hVout e (letterSubpath_edges_mono (Nat.zero_le _)
        (le_of_lt haV) (by have := hVp.2.2.1; wr_omega) e he3)
  · intro v hv hvΩ
    rcases (hQ_verts v).mp hv with hvU | hvA | hvV
    · obtain ⟨t, -, ht2, ht, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt haU) hfU v).mp hvU
      left
      rw [hQ_first]
      rcases Nat.lt_or_eq_of_le ht2 with h | h
      · exact (hUpre t h hvΩ).elim
      · subst h; rfl
    · exact (letterΩ_not_C rc hvΩ (ne_of_lt hgr) (hA_C v hvA)).elim
    · obtain ⟨t, -, ht2, ht, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt haV) hfV v).mp hvV
      right
      rw [hQ_last]
      rcases Nat.lt_or_eq_of_le ht2 with h | h
      · exact (hVpre t h hvΩ).elim
      · subst h; rfl

end Ring

end

end MinorDecomp
