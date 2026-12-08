module

public import MinorDecomp.Wall.CrosscapFlipNest
public import MinorDecomp.Wall.CrosscapStrip
public import MinorDecomp.Wall.CrosscapNonFlatDetours
import MinorDecomp.Wall.RerouteCrosses
import MinorDecomp.Society.Disk
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions: raw crossing pair via the flip-cylinder

This file completes the flip-cylinder step of Case 2:
1. Builds `ctx`, `dX`, `dY`, `fm`, `tr`, and `fn : FlipNestData` for a clean, isolated, non-flat
   block `[sk .. sk + w' + 39]` (`18 ≤ s`).
2. Lifts the 5+5 truncated radial paths `fn.PX_orig 0..4`, `fn.PY_orig 0..4` into `fn.S_flip`,
   proves their orthogonality to the 16-cycle nest `fn.C_flip`, and proves
   `CyclicSublist [D.xs colL0, D.xs colR0, D.ys colR0, D.ys colL0] fn.S_flip.sites` directly
   (rotation 0 — no orientation case split!).
3. Lifts a proper cross of `stripSociety SZ Q XQ YQ.reverse` (from `¬ IsFlatTransaction SZ Q XQ YQ.reverse`
   via `isFlatTransaction_rev_iff_no_properCross_cc`) into `fn.S_flip` to obtain
   `¬ fn.S_flip.HasOrdinaryRendition`.
4. Applies `reroute_crosses_inner` (`MinorDecomp/Wall/RerouteCrosses.lean`) and `fn.hEdge_CI14_pullback`
   to produce two vertex-disjoint simple paths `A₀, A₁` in the combined graph `ccFlipCombGraph`
   linking `(pO colL0)[xLo 15] ↔ (pO colR0)[yHi 15]` and `(pO colR0)[xLo 15] ↔ (pO colL0)[yHi 15]`.
-/

namespace MinorDecomp

namespace Wall

/-! ## 1. Combined graph `ccFlipCombGraph` and cycle-edge uniqueness -/

/-- The simple graph obtained from `S.graph.adj` by adjoining the 30 two-edge ladder rungs
`(vL m) — (S.graph.n + m) — (uL m)` and `(uR m) — (S.graph.n + 16 + m) — (vR m)` for `m : Fin 15`. -/
@[expose] public def ccFlipCombGraph (S : Society) (uL vL uR vR : Fin 15 → ℕ) : SimpleGraph ℕ :=
  S.graph.adj ⊔
  SimpleGraph.fromRel (fun a b =>
    ∃ m : Fin 15,
      (a = vL m ∧ b = S.graph.n + m.1) ∨
      (a = S.graph.n + m.1 ∧ b = uL m) ∨
      (a = uR m ∧ b = S.graph.n + 16 + m.1) ∨
      (a = S.graph.n + 16 + m.1 ∧ b = vR m))

section FlipCylinderHelpers

/-- In a simple cycle `C` of length at least `3`, two edges `e₁, e₂ ∈ C.edges` that both join the
same pair of distinct vertices `{u, v}` must be equal. -/
private lemma cc_cycle_edge_eq_of_joins {G : Graph} {C : Cycle}
    (hC : C.IsCycleIn G) (hL3 : 3 ≤ C.verts.length)
    {e₁ e₂ : Fin G.m} (he1 : e₁.1 ∈ C.edges) (he2 : e₂.1 ∈ C.edges)
    {u v : ℕ} (_huv : u ≠ v) (hj1 : Joins (G.edge e₁) u v) (hj2 : Joins (G.edge e₂) u v) :
    e₁.1 = e₂.1 := by
  have hEL : C.edges.length = C.verts.length := hC.2.1
  have hnd : C.verts.Nodup := hC.2.2.1
  have hLpos : 0 < C.verts.length := by omega
  obtain ⟨q₁, hq1, hgq1⟩ := List.mem_iff_getElem.mp he1
  obtain ⟨q₂, hq2, hgq2⟩ := List.mem_iff_getElem.mp he2
  obtain ⟨hm1, hjo1⟩ := hC.2.2.2.2.2 ⟨q₁, hq1⟩
  obtain ⟨hm2, hjo2⟩ := hC.2.2.2.2.2 ⟨q₂, hq2⟩
  have hge1 : G.edge ⟨C.edges[q₁]'hq1, hm1⟩ = G.edge e₁ := by congr 1; exact Fin.ext hgq1
  have hge2 : G.edge ⟨C.edges[q₂]'hq2, hm2⟩ = G.edge e₂ := by congr 1; exact Fin.ext hgq2
  simp only [Fin.getElem_fin] at hjo1 hjo2
  rw [hge1, List.getD_eq_getElem _ _ (by omega : q₁ < C.verts.length),
      List.getD_eq_getElem _ _ (Nat.mod_lt _ hLpos)] at hjo1
  rw [hge2, List.getD_eq_getElem _ _ (by omega : q₂ < C.verts.length),
      List.getD_eq_getElem _ _ (Nat.mod_lt _ hLpos)] at hjo2
  have hpair : ∀ {a b c d : ℕ} {p : ℕ × ℕ}, Joins p a b → Joins p c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    rintro a b c d ⟨x, y⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have h1 := hpair hjo1 hj1
  have h2 := hpair hjo2 hj2
  have hsame : (q₁ = q₂ ∧ (q₁ + 1) % C.verts.length = (q₂ + 1) % C.verts.length) ∨
      (q₁ = (q₂ + 1) % C.verts.length ∧ (q₁ + 1) % C.verts.length = q₂) := by
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact Or.inl ⟨(hnd.getElem_inj_iff).mp (ha.trans hc.symm), (hnd.getElem_inj_iff).mp (hb.trans hd.symm)⟩
    · exact Or.inr ⟨(hnd.getElem_inj_iff).mp (ha.trans hd.symm), (hnd.getElem_inj_iff).mp (hb.trans hc.symm)⟩
    · exact Or.inr ⟨(hnd.getElem_inj_iff).mp (ha.trans hd.symm), (hnd.getElem_inj_iff).mp (hb.trans hc.symm)⟩
    · exact Or.inl ⟨(hnd.getElem_inj_iff).mp (ha.trans hc.symm), (hnd.getElem_inj_iff).mp (hb.trans hd.symm)⟩
  rcases hsame with ⟨rfl, _⟩ | ⟨heq1, heq2⟩
  · exact hgq1.symm.trans hgq2
  · exfalso
    have hq1_lt : q₁ < C.verts.length := by omega
    have hq2_lt : q₂ < C.verts.length := by omega
    by_cases c1 : q₁ + 1 < C.verts.length <;> by_cases c2 : q₂ + 1 < C.verts.length
    · rw [Nat.mod_eq_of_lt c1] at heq2; rw [Nat.mod_eq_of_lt c2] at heq1; omega
    · rw [Nat.mod_eq_of_lt c1] at heq2
      rw [show q₂ + 1 = C.verts.length by omega, Nat.mod_self] at heq1; omega
    · rw [show q₁ + 1 = C.verts.length by omega, Nat.mod_self] at heq2
      rw [Nat.mod_eq_of_lt c2] at heq1; omega
    · rw [show q₂ + 1 = C.verts.length by omega, Nat.mod_self] at heq1; omega

/-- If `A` is a simple subpath of `C` whose vertices are `ov[tL .. tR]` (or its reverse),
then every edge `e ∈ C.edges` joining `ov[t₁]` and `ov[t₂]` with `tL < t₁, t₂ < tR` (`t₁ ≠ t₂`)
belongs to `A.edges`. -/
private lemma cc_ringArc_edge_of_verts {G : Graph} {C : Cycle}
    (hC : C.IsCycleIn G) {rot tL tR : ℕ}
    (hL4 : 4 ≤ C.verts.length) (htLR : tL < tR) (htR_lt : tR < C.verts.length)
    {A : Path} (hAp : A.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hAeC : ∀ e ∈ A.edges, e ∈ C.edges)
    (hAv : A.verts = List.ofFn (fun d : Fin (tR - tL + 1) =>
      (C.verts.rotate rot)[tL + d.1]'(by rw [List.length_rotate]; have := d.2; omega)) ∨
      A.verts = (List.ofFn (fun d : Fin (tR - tL + 1) =>
        (C.verts.rotate rot)[tL + d.1]'(by rw [List.length_rotate]; have := d.2; omega))).reverse)
    {e : Fin G.m} (heC : e.1 ∈ C.edges) {t₁ t₂ : ℕ}
    (ht1 : tL < t₁ ∧ t₁ < tR) (ht2 : tL < t₂ ∧ t₂ < tR) (hne : t₁ ≠ t₂)
    (hjo : Joins (G.edge e)
      ((C.verts.rotate rot)[t₁]'(by rw [List.length_rotate]; omega))
      ((C.verts.rotate rot)[t₂]'(by rw [List.length_rotate]; omega))) :
    e.1 ∈ A.edges := by
  let ov := C.verts.rotate rot
  have hEL : C.edges.length = C.verts.length := hC.2.1
  have hnd_C : C.verts.Nodup := hC.2.2.1
  have hnd_ov : ov.Nodup := List.nodup_rotate.mpr hnd_C
  have hLpos : 0 < C.verts.length := by omega
  -- `e = C.edges[q]` joins `C.verts[q]` and `C.verts[(q+1)%L]`, which are adjacent in `ov` too!
  obtain ⟨q, hq, hgq⟩ := List.mem_iff_getElem.mp heC
  obtain ⟨hm, hjoC⟩ := hC.2.2.2.2.2 ⟨q, hq⟩
  have hge : G.edge ⟨C.edges[q]'hq, hm⟩ = G.edge e := by congr 1; exact Fin.ext hgq
  simp only [Fin.getElem_fin] at hjoC
  rw [hge, List.getD_eq_getElem _ _ (by omega : q < C.verts.length),
      List.getD_eq_getElem _ _ (Nat.mod_lt _ hLpos)] at hjoC
  have hov_get : ∀ t (ht : t < C.verts.length),
      ov[t]'(by rw [List.length_rotate]; exact ht) = C.verts[(t + rot) % C.verts.length]'(Nat.mod_lt _ hLpos) := by
    intro t ht; dsimp only [ov]; exact List.getElem_rotate C.verts rot t _
  have hpair : ∀ {a b c d : ℕ} {p : ℕ × ℕ}, Joins p a b → Joins p c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    rintro a b c d ⟨x, y⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  -- Deduce `t₂ = t₁ + 1 ∨ t₁ = t₂ + 1` from `t₁, t₂ ∈ (tL, tR) ⊂ (0, L - 1)`!
  have hadj_t : t₂ = t₁ + 1 ∨ t₁ = t₂ + 1 := by
    have h1 := hpair hjoC hjo
    change (C.verts[q]'(by omega) = ov[t₁]'(by rw [List.length_rotate]; omega) ∧
        C.verts[(q + 1) % C.verts.length]'(Nat.mod_lt _ hLpos) = ov[t₂]'(by rw [List.length_rotate]; omega)) ∨
      (C.verts[q]'(by omega) = ov[t₂]'(by rw [List.length_rotate]; omega) ∧
        C.verts[(q + 1) % C.verts.length]'(Nat.mod_lt _ hLpos) = ov[t₁]'(by rw [List.length_rotate]; omega)) at h1
    rw [hov_get t₁ (by omega), hov_get t₂ (by omega)] at h1
    have hstep : ∀ a b, a < C.verts.length → b < C.verts.length →
        (a + rot) % C.verts.length = q → (b + rot) % C.verts.length = (q + 1) % C.verts.length →
        (b = a + 1) ∨ (a = C.verts.length - 1 ∧ b = 0) := by
      intro a b ha hb hqa hqb
      have hmod : (b + rot) % C.verts.length = (a + 1 + rot) % C.verts.length := by
        rw [hqb, ← hqa, Nat.mod_add_mod, show a + rot + 1 = a + 1 + rot by omega]
      have hsub : ∀ z, C.verts.length ≤ z → z < 2 * C.verts.length → z % C.verts.length = z - C.verts.length := by
        intro z hz1 hz2; rw [Nat.mod_eq_sub_mod hz1, Nat.mod_eq_of_lt (by omega)]
      have hdiff : ∀ x y, x < C.verts.length → y < C.verts.length →
          (x + rot) % C.verts.length = (y + rot) % C.verts.length → x = y := by
        intro x y hx hy hxy
        have h1' : (x + rot % C.verts.length) % C.verts.length = (y + rot % C.verts.length) % C.verts.length := by
          simpa [Nat.add_mod_mod] using hxy
        have hr := Nat.mod_lt rot hLpos
        by_cases cx : x + rot % C.verts.length < C.verts.length <;>
        by_cases cy : y + rot % C.verts.length < C.verts.length
        · rw [Nat.mod_eq_of_lt cx, Nat.mod_eq_of_lt cy] at h1'; omega
        · rw [Nat.mod_eq_of_lt cx, hsub (y + rot % C.verts.length) (by omega) (by omega)] at h1'; omega
        · rw [hsub (x + rot % C.verts.length) (by omega) (by omega), Nat.mod_eq_of_lt cy] at h1'; omega
        · rw [hsub (x + rot % C.verts.length) (by omega) (by omega),
              hsub (y + rot % C.verts.length) (by omega) (by omega)] at h1'; omega
      by_cases ha1 : a + 1 < C.verts.length
      · exact Or.inl (hdiff b (a + 1) hb ha1 hmod)
      · have hae : a = C.verts.length - 1 := by omega
        have hmod0 : (b + rot) % C.verts.length = (0 + rot) % C.verts.length := by
          rw [hmod, show a + 1 + rot = rot + C.verts.length by omega, Nat.add_mod_right, Nat.zero_add]
        exact Or.inr ⟨hae, hdiff b 0 hb hLpos hmod0⟩
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hqa := (hnd_C.getElem_inj_iff).mp ha.symm
      have hqb := (hnd_C.getElem_inj_iff).mp hb.symm
      rcases hstep t₁ t₂ (by omega) (by omega) hqa hqb with h | ⟨h, _⟩
      · exact Or.inl h
      · omega
    · have hqa := (hnd_C.getElem_inj_iff).mp ha.symm
      have hqb := (hnd_C.getElem_inj_iff).mp hb.symm
      rcases hstep t₂ t₁ (by omega) (by omega) hqa hqb with h | ⟨h, _⟩
      · exact Or.inr h
      · omega
  -- Pick the corresponding edge `eA` of `A` between `ov[min t₁ t₂]` and `ov[min t₁ t₂ + 1]`:
  let lo := min t₁ t₂
  have hlo_ge : tL ≤ lo := by omega
  have hlo1_le : lo + 1 ≤ tR := by omega
  have hne_ov : ov[lo]'(by rw [List.length_rotate]; omega) ≠ ov[lo + 1]'(by rw [List.length_rotate]; omega) := fun h => by
    have := (hnd_ov.getElem_inj_iff).mp h; omega
  have hjo_ov : Joins (G.edge e) (ov[t₁]'(by rw [List.length_rotate]; omega)) (ov[t₂]'(by rw [List.length_rotate]; omega)) := hjo
  have hjo_lo : Joins (G.edge e) (ov[lo]'(by rw [List.length_rotate]; omega)) (ov[lo + 1]'(by rw [List.length_rotate]; omega)) := by
    rcases hadj_t with rfl | rfl
    · have h1 : lo = t₁ := by omega
      have h2 : lo + 1 = t₁ + 1 := by omega
      simpa only [h1, h2] using hjo_ov
    · have h1 : lo = t₂ := by omega
      have h2 : lo + 1 = t₂ + 1 := by omega
      simpa only [h1, h2] using (show Joins (G.edge e) _ _ from hjo_ov.symm)
  have hA_len : A.verts.length = tR - tL + 1 := by
    rcases hAv with h | h <;> rw [h] <;> simp
  have hAe_len : A.edges.length = tR - tL := by have := hAp.2.2.1; omega
  rcases hAv with hAv_fwd | hAv_rev
  · let k : Fin A.edges.length := ⟨lo - tL, by omega⟩
    obtain ⟨hmA, _, hjoA⟩ := hAp.2.2.2.2 k
    rw [List.getD_eq_getElem _ _ (by omega : k.1 < A.verts.length),
        List.getD_eq_getElem _ _ (by omega : k.1 + 1 < A.verts.length)] at hjoA
    have hg0 : A.verts[k.1]'(by omega) = ov[lo]'(by rw [List.length_rotate]; omega) := by
      simp only [hAv_fwd, List.getElem_ofFn, k]; congr 1; omega
    have hg1 : A.verts[k.1 + 1]'(by omega) = ov[lo + 1]'(by rw [List.length_rotate]; omega) := by
      simp only [hAv_fwd, List.getElem_ofFn, k]; congr 1; omega
    rw [hg0, hg1] at hjoA
    have heq := cc_cycle_edge_eq_of_joins hC (by omega) heC (hAeC _ (List.getElem_mem k.2)) hne_ov hjo_lo hjoA
    exact heq.symm ▸ List.getElem_mem k.2
  · let k : Fin A.edges.length := ⟨tR - (lo + 1), by omega⟩
    obtain ⟨hmA, _, hjoA⟩ := hAp.2.2.2.2 k
    rw [List.getD_eq_getElem _ _ (by omega : k.1 < A.verts.length),
        List.getD_eq_getElem _ _ (by omega : k.1 + 1 < A.verts.length)] at hjoA
    have hg0 : A.verts[k.1]'(by omega) = ov[lo + 1]'(by rw [List.length_rotate]; omega) := by
      simp only [hAv_rev, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, k]; congr 1; omega
    have hg1 : A.verts[k.1 + 1]'(by omega) = ov[lo]'(by rw [List.length_rotate]; omega) := by
      simp only [hAv_rev, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, k]; congr 1; omega
    rw [hg0, hg1] at hjoA
    have heq := cc_cycle_edge_eq_of_joins hC (by omega) heC (hAeC _ (List.getElem_mem k.2)) hne_ov hjo_lo hjoA.symm
    exact heq.symm ▸ List.getElem_mem k.2

/-- Lift a path `P` of `S.graph` whose edges all belong to `fn.keptList` into `fn.S_flip.graph`
(keeping the exact same vertex list). -/
private def cc_liftPathToFlip {S : Society} {R : Rendition} {T : TracedMap S R}
    {hS : S.IsValid} {hR : R.IsRendition S} {hCyl : R.IsCylindrical}
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P0 : Transaction} {X Y : List ℕ} {w : ℕ} {hP : IsCrosscapWithSegments S P0 X Y}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P0 X Y w}
    {Z : Finset ℕ} {sk w' : ℕ} {hw' : 2 ≤ w'} {hsk_hi : sk + w' + 40 ≤ w}
    {Q : Transaction}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} {tr : FlipTracedMapData hs18 fm}
    (fn : FlipNestData hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr)
    (P : Path) (hPp : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) : Path where
  verts := P.verts
  edges := List.ofFn fun k : Fin P.edges.length =>
    fn.keptList.idxOf ⟨P.edges[k.1]'k.2, (hPp.2.2.2.2 k).1⟩

private lemma cc_liftPathToFlip_isPathIn {S : Society} {R : Rendition} {T : TracedMap S R}
    {hS : S.IsValid} {hR : R.IsRendition S} {hCyl : R.IsCylindrical}
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P0 : Transaction} {X Y : List ℕ} {w : ℕ} {hP : IsCrosscapWithSegments S P0 X Y}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P0 X Y w}
    {Z : Finset ℕ} {sk w' : ℕ} {hw' : 2 ≤ w'} {hsk_hi : sk + w' + 40 ≤ w}
    {Q : Transaction}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} {tr : FlipTracedMapData hs18 fm}
    (fn : FlipNestData hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr)
    (P : Path) (hPp : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hkept : ∀ k : Fin P.edges.length, (⟨P.edges[k.1]'k.2, (hPp.2.2.2.2 k).1⟩ : Fin S.graph.m) ∈ fn.keptList) :
    (cc_liftPathToFlip fn P hPp).IsPathIn fn.S_flip.graph
      {v | v < fn.S_flip.graph.n} {e | e < fn.S_flip.graph.m} := by
  refine ⟨hPp.1, hPp.2.1, by simp [cc_liftPathToFlip, hPp.2.2.1],
    fun v hv => by
      have hvS : v < S.graph.n := hPp.2.2.2.1 v hv
      change v < fn.S_flip.graph.n; rw [fn.hG_n]; omega, ?_⟩
  intro k
  have hk_orig : k.1 < P.edges.length := by simpa [cc_liftPathToFlip] using k.2
  have hlt_k : fn.keptList.idxOf ⟨P.edges[k.1]'hk_orig, (hPp.2.2.2.2 ⟨k.1, hk_orig⟩).1⟩ < fn.keptList.length :=
    List.idxOf_lt_length_iff.mpr (hkept ⟨k.1, hk_orig⟩)
  have hke_eq : (cc_liftPathToFlip fn P hPp).edges[k] =
      fn.keptList.idxOf ⟨P.edges[k.1]'hk_orig, (hPp.2.2.2.2 ⟨k.1, hk_orig⟩).1⟩ := by
    exact List.getElem_ofFn (f := fun j : Fin P.edges.length =>
      fn.keptList.idxOf ⟨P.edges[j.1]'j.2, (hPp.2.2.2.2 j).1⟩) (i := k.1) (h := by simpa [cc_liftPathToFlip] using k.2)
  have hm_k : (cc_liftPathToFlip fn P hPp).edges[k] < fn.S_flip.graph.m := by
    rw [hke_eq, fn.hG_m]; omega
  refine ⟨hm_k, hm_k, ?_⟩
  have hge : fn.S_flip.graph.edge ⟨(cc_liftPathToFlip fn P hPp).edges[k], hm_k⟩ =
      S.graph.edge ⟨P.edges[k.1]'hk_orig, (hPp.2.2.2.2 ⟨k.1, hk_orig⟩).1⟩ := by
    have h1 : (⟨(cc_liftPathToFlip fn P hPp).edges[k], hm_k⟩ : Fin fn.S_flip.graph.m) =
        ⟨fn.keptList.idxOf ⟨P.edges[k.1]'hk_orig, (hPp.2.2.2.2 ⟨k.1, hk_orig⟩).1⟩, by rw [fn.hG_m]; omega⟩ :=
      Fin.ext hke_eq
    rw [h1, fn.hG_edge_base _ hlt_k, List.getElem_idxOf hlt_k]
  rw [hge]
  exact (hPp.2.2.2.2 ⟨k.1, hk_orig⟩).2.2

private lemma cc_flipRadCol_injective {sk w' w : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    {i j : Fin 5} (h : cc_flipRadCol sk w' hsk_hi i = cc_flipRadCol sk w' hsk_hi j) : i = j := by
  have hv := congrArg Fin.val h
  fin_cases i <;> fin_cases j <;> simp [cc_flipRadCol] at hv <;> first | rfl | omega

private lemma cc_flip_ring_len_ge4 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) :
    4 ≤ (D.ringCyc r).verts.length := by
  have h0 := D.hc_bounds r ⟨0, by omega⟩
  have h1 := D.hc_bounds r ⟨1, by omega⟩
  have h2 := D.hc_bounds r ⟨2, by omega⟩
  have h3 := D.hc_bounds r ⟨3, by omega⟩
  have s01 := D.hc_strict r (show (⟨0, by omega⟩ : Fin (2 * w)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
  have s12 := D.hc_strict r (show (⟨1, by omega⟩ : Fin (2 * w)) < ⟨2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
  have s23 := D.hc_strict r (show (⟨2, by omega⟩ : Fin (2 * w)) < ⟨3, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
  omega

private lemma cc_flip_PX_orth_C {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {Z : Finset ℕ} {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    {Q : Transaction}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} {tr : FlipTracedMapData hs18 fm}
    (fn : FlipNestData hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr)
    (hPX_orig_p : ∀ i : Fin 5, (fn.PX_orig i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (i : Fin 5) (m : Fin 16) :
    let PX_i := cc_liftPathToFlip fn (fn.PX_orig i) (hPX_orig_p i)
    let col := cc_flipRadCol sk w' hsk_hi i
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    D.xLo col r ≤ D.xHi col r ∧ D.xHi col r < PX_i.verts.length ∧
    (∀ k : Fin PX_i.verts.length, PX_i.verts[k] ∈ (fn.C_flip m).verts ↔
      D.xLo col r ≤ k.1 ∧ k.1 ≤ D.xHi col r) ∧
    (∀ k : Fin PX_i.edges.length, PX_i.edges[k] ∈ (fn.C_flip m).edges ↔
      D.xLo col r ≤ k.1 ∧ k.1 < D.xHi col r) := by
  intro PX_i col r
  have hw2 : 2 ≤ w := by omega
  let colCutL : Fin w := ⟨sk + 16, by omega⟩
  let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
  have hb := cc_flipRadCol_bounds hw' hsk_hi i
  have hsp := cc_firstNodeIdx_X_spec hS hCyl hw2 hP D col
  let kX := cc_firstNodeIdx_X hS hCyl hw2 hP D col
  have hPX_len : PX_i.verts.length = kX + 1 := by
    change (fn.PX_orig i).verts.length = kX + 1
    rw [fn.hPX_eq i, pathSlice_length]; rfl
  have hPX_v : ∀ t (ht : t < PX_i.verts.length),
      PX_i.verts[t]'ht = (D.pO col).verts[t]'(by have := hsp.2.2.1.1; omega) := fun t ht => by
    change (fn.PX_orig i).verts[t]'ht = _
    simp only [fn.hPX_eq i, pathSlice_getElem, Nat.zero_add]; rfl
  have hord_r := D.hxy_ord col r
  have hord_0 := D.hxy_ord col ⟨0, hs⟩
  have hmono := D.hxy_ring_ord col (show (⟨0, hs⟩ : Fin s) < r from Fin.mk_lt_mk.mpr (by change 0 < m.1 + 1; omega))
  have hxHi_lt_kX : D.xHi col r < kX := by
    have : kX ≥ D.xLo col ⟨0, hs⟩ := hsp.1; omega
  have hradX_r := (D.hradX col).2 r
  obtain ⟨a0, a1, ha01, ha1lt, hV_rad, hE_rad⟩ := hradX_r
  let RX := pathSlice (D.pO col) 0 (D.mid col) (Nat.zero_le _) (D.hmid_lt col)
  change a1 < RX.verts.length at ha1lt
  change ∀ k : Fin RX.verts.length, RX.verts[k] ∈ (C r).verts ↔ a0 ≤ k.1 ∧ k.1 ≤ a1 at hV_rad
  change ∀ k : Fin RX.edges.length, RX.edges[k] ∈ (C r).edges ↔ a0 ≤ k.1 ∧ k.1 < a1 at hE_rad
  have hRX_len : RX.verts.length = D.mid col + 1 := by simp [RX, pathSlice_length]
  have ha0_eq : a0 = D.xLo col r := by
    have h1 : a0 ≤ D.xLo col r :=
      ((hV_rad ⟨D.xLo col r, by omega⟩).mp (by
        simp only [Fin.getElem_fin, RX, pathSlice_getElem, Nat.zero_add]
        exact (D.hxy_mem_C col r _ (by omega)).mpr (Or.inl ⟨le_rfl, hord_r.1⟩))).1
    have h2 : D.xLo col r ≤ a0 := by
      have hm := (hV_rad ⟨a0, by omega⟩).mpr ⟨le_rfl, ha01⟩
      simp only [Fin.getElem_fin, RX, pathSlice_getElem, Nat.zero_add] at hm
      rcases (D.hxy_mem_C col r _ (by omega)).mp hm with h | h <;> omega
    omega
  have ha1_eq : a1 = D.xHi col r := by
    have h1 : D.xHi col r ≤ a1 :=
      ((hV_rad ⟨D.xHi col r, by omega⟩).mp (by
        simp only [Fin.getElem_fin, RX, pathSlice_getElem, Nat.zero_add]
        exact (D.hxy_mem_C col r _ (by omega)).mpr (Or.inl ⟨hord_r.1, le_rfl⟩))).2
    have h2 : a1 ≤ D.xHi col r := by
      have hm := (hV_rad ⟨a1, by omega⟩).mpr ⟨ha01, le_rfl⟩
      simp only [Fin.getElem_fin, RX, pathSlice_getElem, Nat.zero_add] at hm
      rcases (D.hxy_mem_C col r _ (by omega)).mp hm with h | h <;> omega
    omega
  obtain ⟨htLR_X, htR_lt_X, hAX_veq⟩ := dX.hAX_verts_eq m
  have htLX_le : dX.tLX m ≤ D.cHi r ⟨colCutL.1, by have := colCutL.2; omega⟩ := (dX.htLX_spec m).2.1
  have htRX_ge : D.cLo r ⟨colCutR.1, by have := colCutR.2; omega⟩ ≤ dX.tRX m := (dX.htRX_spec m).1
  have hs1 := D.hc_strict r (show (⟨colCutL.1, by have := colCutL.2; omega⟩ : Fin (2 * w)) < ⟨col.1, by have := col.2; omega⟩ from Fin.mk_lt_mk.mpr hb.1)
  have hs2 := D.hc_strict r (show (⟨col.1, by have := col.2; omega⟩ : Fin (2 * w)) < ⟨colCutR.1, by have := colCutR.2; omega⟩ from Fin.mk_lt_mk.mpr hb.2)
  refine ⟨hord_r.1, by omega, ?_, ?_⟩
  · intro k
    simp only [Fin.getElem_fin]
    rw [hPX_v k.1 k.2, fn.hC_verts m]
    simp only [List.mem_append, List.mem_singleton]
    have hv_lt : (D.pO col).verts[k.1]'(by have := hsp.2.2.1.1; omega) < S.graph.n := (D.hpO_path col).1.2.2.2.1 _ (List.getElem_mem _)
    constructor
    · rintro (((hAX | heq) | hAY) | heq)
      · have hvC : (D.pO col).verts[k.1]'(by have := hsp.2.2.1.1; omega) ∈ (C r).verts := dX.hAX_verts_C m _ hAX
        rcases (D.hxy_mem_C col r k.1 (by have := hsp.2.2.1.1; omega)).mp hvC with h | h
        · exact h
        · omega
      · omega
      · have hvC : (D.pO col).verts[k.1]'(by have := hsp.2.2.1.1; omega) ∈ (C r).verts := dY.hAY_verts_C m _ hAY
        rcases (D.hxy_mem_C col r k.1 (by have := hsp.2.2.1.1; omega)).mp hvC with h | h
        · exact h
        · omega
      · omega
    · intro hk
      obtain ⟨t, ht1, ht2, ht_lt, hgt⟩ := (D.hc_mem_X r col _).mp ⟨k.1, hk.1, hk.2, by have := hsp.2.2.1.1; omega, rfl⟩
      left; left; left
      rw [hAX_veq, List.mem_ofFn]
      refine ⟨⟨t - dX.tLX m, by omega⟩, ?_⟩
      rw [← hgt]; congr 1; dsimp only; omega
  · intro k
    simp only [Fin.getElem_fin]
    have hk_e : k.1 < (fn.PX_orig i).edges.length := by simpa [PX_i, cc_liftPathToFlip] using k.2
    have hPX_orig_len : (fn.PX_orig i).verts.length = kX + 1 := hPX_len
    have hPX_elen : (fn.PX_orig i).edges.length = kX := by
      have h1 := (hPX_orig_p i).2.2.1
      omega
    have hkX_mid : kX ≤ D.mid col := by
      have h1 : kX ≤ D.xHi col ⟨0, hs⟩ := hsp.2.1
      omega
    have hk_e_pO : k.1 < (D.pO col).edges.length := by
      have := (D.hpO_path col).1.2.2.1; have := hsp.2.2.1.1; omega
    have hge_edge : (fn.PX_orig i).edges[k.1]'hk_e = (D.pO col).edges[k.1]'hk_e_pO := by
      simp only [fn.hPX_eq i, pathSlice, List.getElem_ofFn, Nat.zero_add]
      exact List.getD_eq_getElem _ _ hk_e_pO
    have hlift_e : PX_i.edges[k.1]'k.2 = fn.keptList.idxOf ⟨(fn.PX_orig i).edges[k.1]'hk_e, ((hPX_orig_p i).2.2.2.2 ⟨k.1, hk_e⟩).1⟩ := by
      simp [PX_i, cc_liftPathToFlip]
    have hmem_kept : (⟨(fn.PX_orig i).edges[k.1]'hk_e, ((hPX_orig_p i).2.2.2.2 ⟨k.1, hk_e⟩).1⟩ : Fin S.graph.m) ∈ fn.keptList :=
      (fn.hkept_mem _).mpr (Or.inr (Or.inl ⟨i, Or.inl (List.getElem_mem hk_e)⟩))
    rw [hlift_e, fn.hC_edges_base m _ hmem_kept]
    have hRX_elen : RX.edges.length + 1 = RX.verts.length :=
      (pathSlice_isPathIn (D.hpO_path col).1 (Nat.zero_le (D.mid col)) (D.hmid_lt col)).2.2.1
    have hk_e_RX : k.1 < RX.edges.length := by omega
    have hRX_e_eq : RX.edges[k.1]'hk_e_RX = (fn.PX_orig i).edges[k.1]'hk_e := by
      rw [hge_edge]; simp only [RX, pathSlice, List.getElem_ofFn, Nat.zero_add]
      exact List.getD_eq_getElem _ _ hk_e_pO
    constructor
    · rintro (hAX | hAY)
      · have heC : RX.edges[k.1]'hk_e_RX ∈ (C r).edges := hRX_e_eq.symm ▸ dX.hAX_edges_C m _ hAX
        rw [← ha0_eq, ← ha1_eq]; exact (hE_rad ⟨k.1, hk_e_RX⟩).mp heC
      · have heC : RX.edges[k.1]'hk_e_RX ∈ (C r).edges := hRX_e_eq.symm ▸ dY.hAY_edges_C m _ hAY
        rw [← ha0_eq, ← ha1_eq]; exact (hE_rad ⟨k.1, hk_e_RX⟩).mp heC
    · intro hk
      left
      have heC : (fn.PX_orig i).edges[k.1]'hk_e ∈ (C r).edges := by
        rw [← hRX_e_eq]; exact (hE_rad ⟨k.1, hk_e_RX⟩).mpr (by rw [ha0_eq, ha1_eq]; exact hk)
      obtain ⟨t₁, ht1a, ht1b, ht1_lt, hgt1⟩ := (D.hc_mem_X r col _).mp ⟨k.1, hk.1, by omega, by have := hsp.2.2.1.1; omega, rfl⟩
      obtain ⟨t₂, ht2a, ht2b, ht2_lt, hgt2⟩ := (D.hc_mem_X r col _).mp ⟨k.1 + 1, by omega, by omega, by have := hsp.2.2.1.1; omega, rfl⟩
      have hne_v : (D.pO col).verts[k.1]'(by have := hsp.2.2.1.1; omega) ≠ (D.pO col).verts[k.1 + 1]'(by have := hsp.2.2.1.1; omega) := fun h => by
        have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h; omega
      have hne_t : t₁ ≠ t₂ := fun h => hne_v (hgt1.symm.trans (by subst h; exact hgt2))
      have hjo : Joins (S.graph.edge ⟨(fn.PX_orig i).edges[k.1]'hk_e, ((hPX_orig_p i).2.2.2.2 ⟨k.1, hk_e⟩).1⟩)
          (((D.ringCyc r).verts.rotate (D.rot r))[t₁]'ht1_lt)
          (((D.ringCyc r).verts.rotate (D.rot r))[t₂]'ht2_lt) := by
        rw [hgt1, hgt2]
        have hj := ((hPX_orig_p i).2.2.2.2 ⟨k.1, hk_e⟩).2.2
        rw [List.getD_eq_getElem _ _ (by omega : k.1 < (fn.PX_orig i).verts.length),
            List.getD_eq_getElem _ _ (by omega : k.1 + 1 < (fn.PX_orig i).verts.length)] at hj
        have hv1 : (fn.PX_orig i).verts[k.1]'(by omega) = (D.pO col).verts[k.1]'(by have := hsp.2.2.1.1; omega) := hPX_v k.1 (by omega)
        have hv2 : (fn.PX_orig i).verts[k.1 + 1]'(by omega) = (D.pO col).verts[k.1 + 1]'(by have := hsp.2.2.1.1; omega) := hPX_v (k.1 + 1) (by omega)
        rwa [hv1, hv2] at hj
      have hAX_in_ring : ∀ e ∈ (dX.AX m).edges, e ∈ (D.ringCyc r).edges := fun e he =>
        (D.hringCyc_edges r e).mpr (dX.hAX_edges_C m e he)
      have hAX_path_r : (dX.AX m).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := dX.hAX_path m
      have hte1 : dX.tLX m < t₁ ∧ t₁ < dX.tRX m := by omega
      have hte2 : dX.tLX m < t₂ ∧ t₂ < dX.tRX m := by omega
      exact cc_ringArc_edge_of_verts (D.hringCyc_isCycle r) (cc_flip_ring_len_ge4 hw2 D r) htLR_X
        (by rw [List.length_rotate] at htR_lt_X; exact htR_lt_X)
        hAX_path_r hAX_in_ring (Or.inl hAX_veq) ((D.hringCyc_edges r _).mpr heC) hte1 hte2 hne_t hjo

private lemma cc_flip_PY_orth_C {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {Z : Finset ℕ} {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    {Q : Transaction}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} {tr : FlipTracedMapData hs18 fm}
    (fn : FlipNestData hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr)
    (hPY_orig_p : ∀ i : Fin 5, (fn.PY_orig i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (i : Fin 5) (m : Fin 16) :
    let PY_i := cc_liftPathToFlip fn (fn.PY_orig i) (hPY_orig_p i)
    let col := cc_flipRadCol sk w' hsk_hi i
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let L := (D.pO col).verts.length
    L - 1 - D.yHi col r ≤ L - 1 - D.yLo col r ∧ L - 1 - D.yLo col r < PY_i.verts.length ∧
    (∀ k : Fin PY_i.verts.length, PY_i.verts[k] ∈ (fn.C_flip m).verts ↔
      L - 1 - D.yHi col r ≤ k.1 ∧ k.1 ≤ L - 1 - D.yLo col r) ∧
    (∀ k : Fin PY_i.edges.length, PY_i.edges[k] ∈ (fn.C_flip m).edges ↔
      L - 1 - D.yHi col r ≤ k.1 ∧ k.1 < L - 1 - D.yLo col r) := by
  intro PY_i col r L
  have hw2 : 2 ≤ w := by omega
  let colCutL : Fin w := ⟨sk + 16, by omega⟩
  let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
  have hb := cc_flipRadCol_bounds hw' hsk_hi i
  have hsp := cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D col
  let kY := cc_lastNodeIdx_Y hS hCyl hw2 hP D col
  have hcol_def : cc_flipRadCol sk w' hsk_hi i = col := rfl
  have hb' : colCutL.1 < col.1 ∧ col.1 < colCutR.1 := hb
  have hord_0 := D.hxy_ord col ⟨0, hs⟩
  have hkY_mid : D.mid col ≤ kY := by
    have h1 : D.yLo col ⟨0, hs⟩ ≤ kY := hsp.1
    omega
  have hkY_lt : kY < L := hsp.2.2.1.1
  have hPY_len : PY_i.verts.length = L - kY := by
    change (fn.PY_orig i).verts.length = L - kY
    rw [fn.hPY_eq i]; simp only [Path.reverse, List.length_reverse, pathSlice_length, hcol_def]
    change L - 1 - kY + 1 = L - kY; omega
  have hPY_v : ∀ t (ht : t < PY_i.verts.length),
      PY_i.verts[t]'ht = (D.pO col).verts[L - 1 - t]'(by omega) := fun t ht => by
    change (fn.PY_orig i).verts[t]'ht = _
    simp only [fn.hPY_eq i, Path.reverse, hcol_def]
    rw [List.getElem_reverse, pathSlice_getElem]
    congr 1; rw [pathSlice_length]; change kY + (L - 1 - kY + 1 - 1 - t) = L - 1 - t; omega
  have hord_r := D.hxy_ord col r
  have hmono := D.hxy_ring_ord col (show (⟨0, hs⟩ : Fin s) < r from Fin.mk_lt_mk.mpr (by change 0 < m.1 + 1; omega))
  have hkY_lt_yLo : kY < D.yLo col r := by have : kY ≤ D.yHi col ⟨0, hs⟩ := hsp.2.1; omega
  let RYraw := pathSlice (D.pO col) (D.mid col) (L - 1) (by have := D.hmid_lt col; omega) (by have := D.hmid_lt col; omega)
  let RY := RYraw.reverse
  obtain ⟨a0, a1, ha01, ha1lt, hV_rad, hE_rad⟩ := (D.hradY col).2 r
  change a1 < RY.verts.length at ha1lt
  change ∀ k : Fin RY.verts.length, RY.verts[k] ∈ (C r).verts ↔ a0 ≤ k.1 ∧ k.1 ≤ a1 at hV_rad
  change ∀ k : Fin RY.edges.length, RY.edges[k] ∈ (C r).edges ↔ a0 ≤ k.1 ∧ k.1 < a1 at hE_rad
  have hRY_len : RY.verts.length = L - D.mid col := by
    simp only [RY, Path.reverse, List.length_reverse, RYraw, pathSlice_length]; have := D.hmid_lt col; omega
  have hRY_v : ∀ t (ht : t < RY.verts.length),
      RY.verts[t]'ht = (D.pO col).verts[L - 1 - t]'(by omega) := fun t ht => by
    simp only [RY, Path.reverse]
    rw [List.getElem_reverse]; dsimp only [RYraw]; rw [pathSlice_getElem]
    congr 1; rw [pathSlice_length]; have := D.hmid_lt col; omega
  have ha0_eq : a0 = L - 1 - D.yHi col r := by
    have h1 : a0 ≤ L - 1 - D.yHi col r :=
      ((hV_rad ⟨L - 1 - D.yHi col r, by omega⟩).mp (by
        simp only [Fin.getElem_fin]; rw [hRY_v]
        have hge : (D.pO col).verts[L - 1 - (L - 1 - D.yHi col r)]'(by omega) = (D.pO col).verts[D.yHi col r]'(by omega) := by
          congr 1; omega
        rw [hge]; exact (D.hxy_mem_C col r _ (by omega)).mpr (Or.inr ⟨hord_r.2.2.2.1, le_rfl⟩))).1
    have h2 : L - 1 - D.yHi col r ≤ a0 := by
      have hm := (hV_rad ⟨a0, by omega⟩).mpr ⟨le_rfl, ha01⟩
      simp only [Fin.getElem_fin] at hm; rw [hRY_v] at hm
      rcases (D.hxy_mem_C col r _ (by omega)).mp hm with h | h <;> omega
    omega
  have ha1_eq : a1 = L - 1 - D.yLo col r := by
    have h1 : L - 1 - D.yLo col r ≤ a1 :=
      ((hV_rad ⟨L - 1 - D.yLo col r, by omega⟩).mp (by
        simp only [Fin.getElem_fin]; rw [hRY_v]
        have hge : (D.pO col).verts[L - 1 - (L - 1 - D.yLo col r)]'(by omega) = (D.pO col).verts[D.yLo col r]'(by omega) := by
          congr 1; omega
        rw [hge]; exact (D.hxy_mem_C col r _ (by omega)).mpr (Or.inr ⟨le_rfl, hord_r.2.2.2.1⟩))).2
    have h2 : a1 ≤ L - 1 - D.yLo col r := by
      have hm := (hV_rad ⟨a1, by omega⟩).mpr ⟨ha01, le_rfl⟩
      simp only [Fin.getElem_fin] at hm; rw [hRY_v] at hm
      rcases (D.hxy_mem_C col r _ (by omega)).mp hm with h | h <;> omega
    omega
  obtain ⟨htLR_Y, htR_lt_Y, hAY_veq⟩ := dY.hAY_verts_eq m
  have htLY_le : dY.tLY m ≤ D.cHi r ⟨w + colCutL.1, by have := colCutL.2; omega⟩ := (dY.htLY_spec m).2.1
  have htRY_ge : D.cLo r ⟨w + colCutR.1, by have := colCutR.2; omega⟩ ≤ dY.tRY m := (dY.htRY_spec m).1
  have hs1 := D.hc_strict r (show (⟨w + colCutL.1, by have := colCutL.2; omega⟩ : Fin (2 * w)) < ⟨w + col.1, by have := col.2; omega⟩ from Fin.mk_lt_mk.mpr (by have := hb'.1; omega))
  have hs2 := D.hc_strict r (show (⟨w + col.1, by have := col.2; omega⟩ : Fin (2 * w)) < ⟨w + colCutR.1, by have := colCutR.2; omega⟩ from Fin.mk_lt_mk.mpr (by have := hb'.2; omega))
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro k
    simp only [Fin.getElem_fin]
    rw [hPY_v k.1 k.2, fn.hC_verts m]
    simp only [List.mem_append, List.mem_singleton]
    have hv_lt : (D.pO col).verts[L - 1 - k.1]'(by omega) < S.graph.n := (D.hpO_path col).1.2.2.2.1 _ (List.getElem_mem _)
    constructor
    · rintro (((hAX | heq) | hAY) | heq)
      · have hvC : (D.pO col).verts[L - 1 - k.1]'(by omega) ∈ (C r).verts := dX.hAX_verts_C m _ hAX
        rcases (D.hxy_mem_C col r (L - 1 - k.1) (by omega)).mp hvC with h | h <;> omega
      · omega
      · have hvC : (D.pO col).verts[L - 1 - k.1]'(by omega) ∈ (C r).verts := dY.hAY_verts_C m _ hAY
        rcases (D.hxy_mem_C col r (L - 1 - k.1) (by omega)).mp hvC with h | h <;> omega
      · omega
    · intro hk
      obtain ⟨t, ht1, ht2, ht_lt, hgt⟩ := (D.hc_mem_Y r col _).mp ⟨L - 1 - k.1, by omega, by omega, by omega, rfl⟩
      left; right
      rw [hAY_veq, List.mem_reverse, List.mem_ofFn]
      refine ⟨⟨t - dY.tLY m, by omega⟩, ?_⟩
      rw [← hgt]; congr 1; dsimp only; omega
  · intro k
    simp only [Fin.getElem_fin]
    have hk_e : k.1 < (fn.PY_orig i).edges.length := by simpa [PY_i, cc_liftPathToFlip] using k.2
    have hPY_orig_len : (fn.PY_orig i).verts.length = L - kY := hPY_len
    have hPY_elen : (fn.PY_orig i).edges.length = L - kY - 1 := by
      have h1 := (hPY_orig_p i).2.2.1
      omega
    have hk_e_pO : L - 2 - k.1 < (D.pO col).edges.length := by
      have := (D.hpO_path col).1.2.2.1; omega
    have hge_edge : (fn.PY_orig i).edges[k.1]'hk_e = (D.pO col).edges[L - 2 - k.1]'hk_e_pO := by
      simp only [fn.hPY_eq i, Path.reverse, hcol_def]
      rw [List.getElem_reverse]; simp only [pathSlice, List.length_ofFn, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ (by have := (D.hpO_path col).1.2.2.1; change kY + (L - 1 - kY - 1 - k.1) < (D.pO col).edges.length; omega)]
      congr 1; change kY + (L - 1 - kY - 1 - k.1) = L - 2 - k.1; omega
    have hlift_e : PY_i.edges[k.1]'k.2 = fn.keptList.idxOf ⟨(fn.PY_orig i).edges[k.1]'hk_e, ((hPY_orig_p i).2.2.2.2 ⟨k.1, hk_e⟩).1⟩ := by
      simp [PY_i, cc_liftPathToFlip]
    have hmem_kept : (⟨(fn.PY_orig i).edges[k.1]'hk_e, ((hPY_orig_p i).2.2.2.2 ⟨k.1, hk_e⟩).1⟩ : Fin S.graph.m) ∈ fn.keptList :=
      (fn.hkept_mem _).mpr (Or.inr (Or.inl ⟨i, Or.inr (List.getElem_mem hk_e)⟩))
    rw [hlift_e, fn.hC_edges_base m _ hmem_kept]
    have hRY_p : RY.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      Path.reverse_isPathIn (pathSlice_isPathIn (D.hpO_path col).1 _ _)
    have hk_e_RY : k.1 < RY.edges.length := by
      have := hRY_p.2.2.1; omega
    have hRY_e_eq : RY.edges[k.1]'hk_e_RY = (fn.PY_orig i).edges[k.1]'hk_e := by
      rw [hge_edge]; simp only [RY, Path.reverse]
      rw [List.getElem_reverse]; simp only [RYraw, pathSlice, List.length_ofFn, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ (by have := (D.hpO_path col).1.2.2.1; have := D.hmid_lt col; change D.mid col + (L - 1 - D.mid col - 1 - k.1) < (D.pO col).edges.length; omega)]
      congr 1; have := D.hmid_lt col; change D.mid col + (L - 1 - D.mid col - 1 - k.1) = L - 2 - k.1; omega
    constructor
    · rintro (hAX | hAY)
      · have heC : RY.edges[k.1]'hk_e_RY ∈ (C r).edges := hRY_e_eq.symm ▸ dX.hAX_edges_C m _ hAX
        rw [← ha0_eq, ← ha1_eq]; exact (hE_rad ⟨k.1, hk_e_RY⟩).mp heC
      · have heC : RY.edges[k.1]'hk_e_RY ∈ (C r).edges := hRY_e_eq.symm ▸ dY.hAY_edges_C m _ hAY
        rw [← ha0_eq, ← ha1_eq]; exact (hE_rad ⟨k.1, hk_e_RY⟩).mp heC
    · intro hk
      right
      have heC : (fn.PY_orig i).edges[k.1]'hk_e ∈ (C r).edges := by
        rw [← hRY_e_eq]; exact (hE_rad ⟨k.1, hk_e_RY⟩).mpr (by rw [ha0_eq, ha1_eq]; exact hk)
      obtain ⟨t₁, ht1a, ht1b, ht1_lt, hgt1⟩ := (D.hc_mem_Y r col _).mp ⟨L - 1 - k.1, by omega, by omega, by omega, rfl⟩
      obtain ⟨t₂, ht2a, ht2b, ht2_lt, hgt2⟩ := (D.hc_mem_Y r col _).mp ⟨L - 1 - (k.1 + 1), by omega, by omega, by omega, rfl⟩
      have hne_v : (D.pO col).verts[L - 1 - k.1]'(by omega) ≠ (D.pO col).verts[L - 1 - (k.1 + 1)]'(by omega) := fun h => by
        have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h; omega
      have hne_t : t₁ ≠ t₂ := fun h => hne_v (hgt1.symm.trans (by subst h; exact hgt2))
      have hjo : Joins (S.graph.edge ⟨(fn.PY_orig i).edges[k.1]'hk_e, ((hPY_orig_p i).2.2.2.2 ⟨k.1, hk_e⟩).1⟩)
          (((D.ringCyc r).verts.rotate (D.rot r))[t₁]'ht1_lt)
          (((D.ringCyc r).verts.rotate (D.rot r))[t₂]'ht2_lt) := by
        rw [hgt1, hgt2]
        have hj := ((hPY_orig_p i).2.2.2.2 ⟨k.1, hk_e⟩).2.2
        rw [List.getD_eq_getElem _ _ (by omega : k.1 < (fn.PY_orig i).verts.length),
            List.getD_eq_getElem _ _ (by omega : k.1 + 1 < (fn.PY_orig i).verts.length)] at hj
        have hv1 : (fn.PY_orig i).verts[k.1]'(by omega) = (D.pO col).verts[L - 1 - k.1]'(by omega) := hPY_v k.1 (by omega)
        have hv2 : (fn.PY_orig i).verts[k.1 + 1]'(by omega) = (D.pO col).verts[L - 1 - (k.1 + 1)]'(by omega) := hPY_v (k.1 + 1) (by omega)
        rwa [hv1, hv2] at hj
      have hAY_in_ring : ∀ e ∈ (dY.AY_rev m).edges, e ∈ (D.ringCyc r).edges := fun e he =>
        (D.hringCyc_edges r e).mpr (dY.hAY_edges_C m e he)
      have hte1 : dY.tLY m < t₁ ∧ t₁ < dY.tRY m := by omega
      have hte2 : dY.tLY m < t₂ ∧ t₂ < dY.tRY m := by omega
      exact cc_ringArc_edge_of_verts (D.hringCyc_isCycle r) (cc_flip_ring_len_ge4 hw2 D r) htLR_Y
        (by rw [List.length_rotate] at htR_lt_Y; exact htR_lt_Y)
        (dY.hAY_path m) hAY_in_ring (Or.inr hAY_veq) ((D.hringCyc_edges r _).mpr heC) hte1 hte2 hne_t hjo

/-- Lift the 5 X radial paths and 5 Y radial paths into `fn.S_flip` and prove their orthogonality to
the 16-cycle nest `fn.C_flip`, pairwise disjointness, and exact contact indices with `fn.C_flip 14`.
-/
private theorem cc_flip_radials_orth {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {Z : Finset ℕ} {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    {Q : Transaction}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} {tr : FlipTracedMapData hs18 fm}
    (fn : FlipNestData hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr) :
    let r15 : Fin s := ⟨15, by omega⟩
    let r14' : Fin 16 := ⟨14, by decide⟩
    ∃ (PX PY : Fin 5 → Path),
      (∀ i : Fin 5, (PX i).verts = (fn.PX_orig i).verts ∧ (PY i).verts = (fn.PY_orig i).verts) ∧
      (∀ i : Fin 5, fn.T_flip.IsOrthogonal fn.arcChoice_flip (by decide)
        (fun k => fn.T_flip.fullTrace fn.hR_flip (fn.hN_flip.grounded k) (fn.hN_flip.avoids_center k))
        fn.C_flip (PX i)) ∧
      (∀ i : Fin 5, fn.T_flip.IsOrthogonal fn.arcChoice_flip (by decide)
        (fun k => fn.T_flip.fullTrace fn.hR_flip (fn.hN_flip.grounded k) (fn.hN_flip.avoids_center k))
        fn.C_flip (PY i)) ∧
      (∀ i : Fin 5,
        let col := cc_flipRadCol sk w' hsk_hi i
        ∀ k : Fin (PX i).verts.length, (PX i).verts[k] ∈ (fn.C_flip r14').verts ↔
          D.xLo col r15 ≤ k.1 ∧ k.1 ≤ D.xHi col r15) ∧
      (∀ i : Fin 5,
        let col := cc_flipRadCol sk w' hsk_hi i
        ∀ k : Fin (PY i).verts.length, (PY i).verts[k] ∈ (fn.C_flip r14').verts ↔
          (D.pO col).verts.length - 1 - D.yHi col r15 ≤ k.1 ∧
          k.1 ≤ (D.pO col).verts.length - 1 - D.yLo col r15) ∧
      (∀ i j : Fin 5, i ≠ j → Disjoint {v | v ∈ (PX i).verts} {v | v ∈ (PX j).verts}) ∧
      (∀ i j : Fin 5, i ≠ j → Disjoint {v | v ∈ (PY i).verts} {v | v ∈ (PY j).verts}) ∧
      (∀ i j : Fin 5, Disjoint {v | v ∈ (PX i).verts} {v | v ∈ (PY j).verts}) := by
  classical
  intro r15 r14'
  have hw2 : 2 ≤ w := by omega
  let colCutL : Fin w := ⟨sk + 16, by omega⟩
  let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
  have hPX_orig_p : ∀ i : Fin 5, (fn.PX_orig i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := fun i => by
    rw [fn.hPX_eq i]; exact pathSlice_isPathIn (D.hpO_path _).1 _ _
  have hPY_orig_p : ∀ i : Fin 5, (fn.PY_orig i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := fun i => by
    rw [fn.hPY_eq i]; exact Path.reverse_isPathIn (pathSlice_isPathIn (D.hpO_path _).1 _ _)
  let PX : Fin 5 → Path := fun i => cc_liftPathToFlip fn (fn.PX_orig i) (hPX_orig_p i)
  let PY : Fin 5 → Path := fun i => cc_liftPathToFlip fn (fn.PY_orig i) (hPY_orig_p i)
  have hPX_p : ∀ i : Fin 5, (PX i).IsPathIn fn.S_flip.graph {v | v < fn.S_flip.graph.n} {e | e < fn.S_flip.graph.m} := fun i =>
    cc_liftPathToFlip_isPathIn fn (fn.PX_orig i) (hPX_orig_p i) (fun k =>
      (fn.hkept_mem _).mpr (Or.inr (Or.inl ⟨i, Or.inl (List.getElem_mem k.2)⟩)))
  have hPY_p : ∀ i : Fin 5, (PY i).IsPathIn fn.S_flip.graph {v | v < fn.S_flip.graph.n} {e | e < fn.S_flip.graph.m} := fun i =>
    cc_liftPathToFlip_isPathIn fn (fn.PY_orig i) (hPY_orig_p i) (fun k =>
      (fn.hkept_mem _).mpr (Or.inr (Or.inl ⟨i, Or.inr (List.getElem_mem k.2)⟩)))
  have hL4 : ∀ r : Fin s, 4 ≤ (D.ringCyc r).verts.length := fun r => by
    have h0 := D.hc_bounds r ⟨0, by omega⟩
    have h1 := D.hc_bounds r ⟨1, by omega⟩
    have h2 := D.hc_bounds r ⟨2, by omega⟩
    have h3 := D.hc_bounds r ⟨3, by omega⟩
    have s01 := D.hc_strict r (show (⟨0, by omega⟩ : Fin (2 * w)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have s12 := D.hc_strict r (show (⟨1, by omega⟩ : Fin (2 * w)) < ⟨2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have s23 := D.hc_strict r (show (⟨2, by omega⟩ : Fin (2 * w)) < ⟨3, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  have hsites_sub : ∀ v ∈ fn.S_flip.sites, v ∈ S.sites := fun v hv => by
    rw [fn.hS_sites] at hv
    have hX : D.subBankX colCutL colCutR = [ctx.xXL] ++ ctx.inX ++ [ctx.xXR] := ctx.hX_cut.symm
    have hY : (D.subBankY colCutL colCutR).reverse = [ctx.yYR] ++ ctx.inY ++ [ctx.yYL] := ctx.hY_cut.symm
    have hv' : v ∈ D.subBankX colCutL colCutR ∨ v ∈ D.subBankY colCutL colCutR := by
      have : v ∈ [ctx.xXL] ++ ctx.inX ++ [ctx.xXR] ∨ v ∈ [ctx.yYR] ++ ctx.inY ++ [ctx.yYL] := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
        rcases hv with ((((h | h) | (h | h)) | h) | h)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr h)
      rcases this with h | h
      · left; exact hX ▸ h
      · right; exact List.mem_reverse.mp (hY ▸ h)
    rcases hv' with h | h
    · exact isSegmentList_subset hP.2.2.1 v ((subSlice_sublist X _ _).subset h)
    · exact isSegmentList_subset hP.2.2.2.1 v ((subSlice_sublist Y _ _).subset h)
  have hPX_orth_C := cc_flip_PX_orth_C hS hCyl hs18 hP hw' hsk_hi fn hPX_orig_p
  have hPY_orth_C := cc_flip_PY_orth_C hS hCyl hs18 hP hw' hsk_hi fn hPY_orig_p
  have hmem_subSlice : ∀ {l : List ℕ} {a b x : ℕ}, l.Nodup → a ∈ l → b ∈ l → x ∈ l →
      l.idxOf a ≤ l.idxOf x → l.idxOf x ≤ l.idxOf b → x ∈ subSlice l (l.idxOf a) (l.idxOf b) := by
    intro l a b x _ _ hb hx h1 h2
    have hb_lt : l.idxOf b < l.length := List.idxOf_lt_length_iff.mpr hb
    have hx_lt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
    rw [subSlice, List.mem_iff_getElem]
    refine ⟨l.idxOf x - l.idxOf a, by rw [List.length_take, List.length_drop]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    have : l.idxOf a + (l.idxOf x - l.idxOf a) = l.idxOf x := by omega
    simp only [this, List.getElem_idxOf hx_lt]
  refine ⟨PX, PY, fun _ => ⟨rfl, rfl⟩, ?_, ?_, fun i => (hPX_orth_C i r14').2.2.1,
    fun i => (hPY_orth_C i r14').2.2.1, ?_, ?_, ?_⟩
  · -- `PX i` is orthogonal to `fn.C_flip`:
    intro i
    let col := cc_flipRadCol sk w' hsk_hi i
    have hb := cc_flipRadCol_bounds hw' hsk_hi i
    have hfirst_eq : (PX i).first = D.xs col := by
      change (fn.PX_orig i).first = D.xs col
      rw [fn.hPX_eq i, pathSlice_first]
      have h0 : ∀ (l : List ℕ) (hl : l ≠ []), l[0]'(List.length_pos_of_ne_nil hl) = l.headD 0 := fun l hl => by
        cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl
      exact (h0 (D.pO col).verts (D.hpO_path col).1.1).trans (D.hpO_first col)
    refine ⟨⟨hPX_p i, ?_, fn.hPX_last_I0 i, ?_⟩, fun m => ?_⟩
    · rw [hfirst_eq, fn.hS_sites]
      have hx_mem : D.xs col ∈ D.subBankX colCutL colCutR :=
        hmem_subSlice (isSegmentList_nodup hS.2.1 hP.2.2.1) (D.xs_mem_X colCutL) (D.xs_mem_X colCutR)
          (D.xs_mem_X col) (le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr hb.1)))
          (le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr hb.2)))
      rw [← ctx.hX_cut] at hx_mem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx_mem ⊢
      rcases hx_mem with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · intro v hv hv_site
      have hvS : v ∈ S.sites := hsites_sub v hv_site
      have hsp := cc_firstNodeIdx_X_spec hS hCyl hw2 hP D col
      have hsub_inner : v ∈ (D.pO col).inner := by
        have hinner : v ∈ (fn.PX_orig i).verts.tail.dropLast := hv
        obtain ⟨t, ht, hgt⟩ := List.mem_iff_getElem.mp hinner
        rw [List.length_dropLast, List.length_tail] at ht
        rw [List.getElem_dropLast, List.getElem_tail] at hgt
        have hlen_px : (fn.PX_orig i).verts.length = cc_firstNodeIdx_X hS hCyl hw2 hP D col + 1 := by
          rw [fn.hPX_eq i, pathSlice_length]; dsimp only [col]; omega
        have hge : (fn.PX_orig i).verts[t + 1]'(by omega) = (D.pO col).verts[t + 1]'(by
            have := hsp.2.2.1.1; omega) := by
          simp only [fn.hPX_eq i, pathSlice_getElem, Nat.zero_add]; rfl
        have hord0 := D.hxy_ord col ⟨0, hs⟩
        have hlt_in : t < (D.pO col).verts.length - 2 := by have := hsp.2.1; omega
        rw [Path.inner, List.mem_iff_getElem]
        refine ⟨t, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail, ← hge, hgt]
      exact (D.hpO_path col).2 v hsub_inner hvS
    · obtain ⟨h1, h2, h3, h4⟩ := hPX_orth_C i m
      exact ⟨D.xLo col ⟨m.1 + 1, by omega⟩, D.xHi col ⟨m.1 + 1, by omega⟩, h1, h2, h3, h4⟩
  · -- `PY i` is orthogonal to `fn.C_flip`:
    intro i
    let col := cc_flipRadCol sk w' hsk_hi i
    have hb := cc_flipRadCol_bounds hw' hsk_hi i
    have hsp := cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D col
    have hfirst_eq : (PY i).first = D.ys col := by
      change (fn.PY_orig i).first = D.ys col
      rw [fn.hPY_eq i, Path.reverse_first (pathSlice_isPathIn (D.hpO_path col).1 _ _).1, pathSlice_last]
      have hgl : ∀ (l : List ℕ) (hl : l ≠ []), l[l.length - 1]'(by have := List.length_pos_of_ne_nil hl; omega) = l.getLastD 0 := by
        intro l; induction l with
        | nil => intro h; exact (h rfl).elim
        | cons a t ih =>
          intro _; cases t with | nil => rfl | cons b t' => exact ih (List.cons_ne_nil b t')
      exact (hgl (D.pO col).verts (D.hpO_path col).1.1).trans (D.hpO_last col)
    refine ⟨⟨hPY_p i, ?_, fn.hPY_last_I0 i, ?_⟩, fun m => ?_⟩
    · rw [hfirst_eq, fn.hS_sites]
      have hy_mem : D.ys col ∈ (D.subBankY colCutL colCutR).reverse :=
        List.mem_reverse.mpr (hmem_subSlice (isSegmentList_nodup hS.2.1 hP.2.2.2.1) (D.ys_mem_Y colCutL) (D.ys_mem_Y colCutR)
          (D.ys_mem_Y col) (le_of_lt (D.ys_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr hb.1)))
          (le_of_lt (D.ys_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr hb.2))))
      rw [← ctx.hY_cut] at hy_mem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy_mem ⊢
      rcases hy_mem with (h | h) | h
      · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · intro v hv hv_site
      have hvS : v ∈ S.sites := hsites_sub v hv_site
      have hsub_inner : v ∈ (D.pO col).inner := by
        have hinner : v ∈ (fn.PY_orig i).verts.tail.dropLast := hv
        obtain ⟨t, ht, hgt⟩ := List.mem_iff_getElem.mp hinner
        rw [List.length_dropLast, List.length_tail] at ht
        rw [List.getElem_dropLast, List.getElem_tail] at hgt
        have hlen_py : (fn.PY_orig i).verts.length = (D.pO col).verts.length - cc_lastNodeIdx_Y hS hCyl hw2 hP D col := by
          rw [fn.hPY_eq i]; simp only [Path.reverse, List.length_reverse, pathSlice_length]
          have := hsp.2.2.1.1; dsimp only [col] at *; omega
        have hge : (fn.PY_orig i).verts[t + 1]'(by omega) =
            (D.pO col).verts[(D.pO col).verts.length - 1 - (t + 1)]'(by omega) := by
          simp only [fn.hPY_eq i, Path.reverse]
          rw [List.getElem_reverse, pathSlice_getElem]; congr 1; rw [pathSlice_length]
          have := hsp.2.2.1.1; dsimp only [col] at *; omega
        have hord0 := D.hxy_ord col ⟨0, hs⟩
        have hkY_pos : 0 < cc_lastNodeIdx_Y hS hCyl hw2 hP D col := by have := hsp.1; omega
        rw [Path.inner, List.mem_iff_getElem]
        refine ⟨(D.pO col).verts.length - 3 - t, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]
        have hidx : (D.pO col).verts.length - 3 - t + 1 = (D.pO col).verts.length - 1 - (t + 1) := by omega
        simp only [hidx, ← hge, hgt]
      exact (D.hpO_path col).2 v hsub_inner hvS
    · obtain ⟨h1, h2, h3, h4⟩ := hPY_orth_C i m
      exact ⟨_, _, h1, h2, h3, h4⟩
  · -- `PX i` pairwise disjoint:
    intro i j hij
    rw [Set.disjoint_left]; intro v h1 h2
    have h1' : v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts := by
      change v ∈ (fn.PX_orig i).verts at h1; rw [fn.hPX_eq i] at h1
      obtain ⟨k, _, _, hk, rfl⟩ := (pathSlice_verts_mem _ _ v).mp h1; exact List.getElem_mem hk
    have h2' : v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi j)).verts := by
      change v ∈ (fn.PX_orig j).verts at h2; rw [fn.hPX_eq j] at h2
      obtain ⟨k, _, _, hk, rfl⟩ := (pathSlice_verts_mem _ _ v).mp h2; exact List.getElem_mem hk
    have hcol_ne : cc_flipRadCol sk w' hsk_hi i ≠ cc_flipRadCol sk w' hsk_hi j :=
      fun h => hij (cc_flipRadCol_injective hw' hsk_hi h)
    exact Set.disjoint_left.mp (D.hpO_disj _ _ hcol_ne) h1' h2'
  · -- `PY i` pairwise disjoint:
    intro i j hij
    rw [Set.disjoint_left]; intro v h1 h2
    have h1' : v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts := by
      change v ∈ (fn.PY_orig i).verts at h1; rw [fn.hPY_eq i] at h1
      simp only [Path.reverse, List.mem_reverse] at h1
      obtain ⟨k, _, _, hk, rfl⟩ := (pathSlice_verts_mem _ _ v).mp h1; exact List.getElem_mem hk
    have h2' : v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi j)).verts := by
      change v ∈ (fn.PY_orig j).verts at h2; rw [fn.hPY_eq j] at h2
      simp only [Path.reverse, List.mem_reverse] at h2
      obtain ⟨k, _, _, hk, rfl⟩ := (pathSlice_verts_mem _ _ v).mp h2; exact List.getElem_mem hk
    have hcol_ne : cc_flipRadCol sk w' hsk_hi i ≠ cc_flipRadCol sk w' hsk_hi j :=
      fun h => hij (cc_flipRadCol_injective hw' hsk_hi h)
    exact Set.disjoint_left.mp (D.hpO_disj _ _ hcol_ne) h1' h2'
  · -- `PX i` disjoint from `PY j`:
    intro i j
    rw [Set.disjoint_left]; intro v h1 h2
    change v ∈ (fn.PX_orig i).verts at h1; rw [fn.hPX_eq i] at h1
    change v ∈ (fn.PY_orig j).verts at h2; rw [fn.hPY_eq j] at h2
    simp only [Path.reverse, List.mem_reverse] at h2
    obtain ⟨k1, _, hk1_hi, hk1_lt, hgk1⟩ := (pathSlice_verts_mem _ _ v).mp h1
    obtain ⟨k2, hk2_lo, _, hk2_lt, hgk2⟩ := (pathSlice_verts_mem _ _ v).mp h2
    by_cases hij : i = j
    · subst hij
      have hnd := (D.hpO_path (cc_flipRadCol sk w' hsk_hi i)).1.2.1
      have heq : k1 = k2 := (hnd.getElem_inj_iff).mp (hgk1.trans hgk2.symm)
      have hspX := cc_firstNodeIdx_X_spec hS hCyl hw2 hP D (cc_flipRadCol sk w' hsk_hi i)
      have hspY := cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D (cc_flipRadCol sk w' hsk_hi i)
      have hord0 := D.hxy_ord (cc_flipRadCol sk w' hsk_hi i) ⟨0, hs⟩
      omega
    · have hcol_ne : cc_flipRadCol sk w' hsk_hi i ≠ cc_flipRadCol sk w' hsk_hi j :=
        fun h => hij (cc_flipRadCol_injective hw' hsk_hi h)
      exact Set.disjoint_left.mp (D.hpO_disj _ _ hcol_ne) (hgk1 ▸ List.getElem_mem hk1_lt) (hgk2 ▸ List.getElem_mem hk2_lt)

/-- Lifting a proper cross of `stripSociety SZ Q XQ YQ.reverse` into `fn.S_flip` yields
`¬ fn.S_flip.HasOrdinaryRendition`. -/
private theorem cc_flip_not_ordinary {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {Z : Finset ℕ} {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    {Q : Transaction}
    (hQ_cc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hnotFlat : ¬ IsFlatTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩).reverse)
    {ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY} {tr : FlipTracedMapData hs18 fm}
    (fn : FlipNestData hS hCyl hs18 hP Z hw' hsk_hi Q ctx dX dY fm tr) :
    ¬ fn.S_flip.HasOrdinaryRendition := by
  classical
  let SZ := deleteVertsSociety S Z
  let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
  let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
  let colCutL : Fin w := ⟨sk + 16, by omega⟩
  let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
  have hSZ : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hcross : (stripSociety SZ Q XQ YQ.reverse).HasProperCross := by
    by_contra hnc
    exact hnotFlat ((isFlatTransaction_rev_iff_no_properCross_cc hSZ hQ_cc).mpr hnc)
  obtain ⟨P₁, P₂, ⟨hP1p, hP1in⟩, ⟨hP2p, hP2in⟩, hdisj12, hne1, hne2, hf1, hl1, hf2, hl2, hcr⟩ := hcross
  -- Every edge of `stripSociety SZ Q XQ YQ.reverse` comes from an edge of `S.graph` in `fn.keptList`:
  have hedge_lift : ∀ (e_str : Fin (stripSociety SZ Q XQ YQ.reverse).graph.m),
      ∃ e_S : Fin S.graph.m, e_S ∈ fn.keptList ∧
        S.graph.edge e_S = (stripSociety SZ Q XQ YQ.reverse).graph.edge e_str ∧
        (S.graph.edge e_S).1 ∈ (stripSubgraph SZ Q XQ YQ).verts ∧
        (S.graph.edge e_S).2 ∈ (stripSubgraph SZ Q XQ YQ).verts := by
    intro e_str
    have hmem : (stripSociety SZ Q XQ YQ.reverse).graph.edge e_str ∈ (stripSociety SZ Q XQ YQ.reverse).graph.edges :=
      List.getElem_mem e_str.2
    simp only [stripSociety, List.mem_filterMap, List.mem_finRange, true_and] at hmem
    obtain ⟨idx, hidx⟩ := hmem
    split_ifs at hidx with hdec
    simp only [Option.some.injEq] at hidx
    have hidx_in : idx.1 ∈ (stripSubgraph SZ Q XQ YQ).edges := by
      have h1 : idx.1 ∈ (stripSubgraph SZ Q XQ YQ.reverse).edges := by simpa only [decide_eq_true_eq] using hdec
      rwa [stripSubgraph_reverse_Y] at h1
    have hmem_S : SZ.graph.edge idx ∈ S.graph.edges := by
      have h1 : SZ.graph.edge idx ∈ SZ.graph.edges := List.getElem_mem idx.2
      simp only [SZ, deleteVertsSociety, deleteVertsGraph, List.mem_filter] at h1
      exact h1.1
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hmem_S
    have hstrip : cc_isStripEdge S Z Q XQ YQ ⟨k, hk⟩ := ⟨idx, hidx_in, hgk⟩
    have hkept : (⟨k, hk⟩ : Fin S.graph.m) ∈ fn.keptList := (fn.hkept_mem _).mpr (Or.inl hstrip)
    have hends := cc_isStripEdge_ends_in_strip hQ_cc.1 hstrip
    exact ⟨⟨k, hk⟩, hkept, hgk.trans hidx, hends.1, hends.2⟩
  -- `(XQ ++ YQ.reverse).Sublist fn.S_flip.sites`:
  have hsites_eq : fn.S_flip.sites = D.subBankX colCutL colCutR ++ (D.subBankY colCutL colCutR).reverse := by
    rw [fn.hS_sites, ← ctx.hX_cut, ← ctx.hY_cut]; simp [List.append_assoc]
  have hsub_sites : (XQ ++ YQ.reverse).Sublist fn.S_flip.sites := by
    rw [hsites_eq]
    have hsubSlice_sub : ∀ (l : List ℕ) (a₁ a₂ b₂ b₁ : ℕ), a₁ ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ b₁ →
        (subSlice l a₂ b₂).Sublist (subSlice l a₁ b₁) := by
      intro l a₁ a₂ b₂ b₁ h1 h2 h3
      unfold subSlice
      have hsplit : (l.drop a₁).take (b₁ - a₁ + 1) =
          (l.drop a₁).take (a₂ - a₁) ++ ((l.drop a₂).take (b₁ - a₂ + 1)) := by
        have h1' : (l.drop a₁).take (b₁ - a₁ + 1) =
            (l.drop a₁).take (a₂ - a₁) ++ ((l.drop a₁).drop (a₂ - a₁)).take (b₁ - a₂ + 1) := by
          rw [← List.take_add]; congr 1; omega
        rw [h1', List.drop_drop, show a₁ + (a₂ - a₁) = a₂ by omega]
      rw [hsplit]
      have htake : ((l.drop a₂).take (b₂ - a₂ + 1)).Sublist ((l.drop a₂).take (b₁ - a₂ + 1)) := by
        have h2' : (l.drop a₂).take (b₁ - a₂ + 1) =
            (l.drop a₂).take (b₂ - a₂ + 1) ++ ((l.drop a₂).drop (b₂ - a₂ + 1)).take (b₁ - b₂) := by
          rw [← List.take_add]; congr 1; omega
        rw [h2']; exact List.sublist_append_left _ _
      exact htake.trans (List.sublist_append_right _ _)
    have hsubX : XQ.Sublist (D.subBankX colCutL colCutR) :=
      hsubSlice_sub X _ _ _ _
        (le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
        (le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
        (le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
    have hsubY : YQ.Sublist (D.subBankY colCutL colCutR) :=
      hsubSlice_sub Y _ _ _ _
        (le_of_lt (D.ys_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
        (le_of_lt (D.ys_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
        (le_of_lt (D.ys_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
    exact List.Sublist.append hsubX (List.reverse_sublist.mpr hsubY)
  have hsites_in_S : ∀ v ∈ fn.S_flip.sites, v ∈ SZ.sites := fun v hv => by
    rw [hsites_eq, List.mem_append, List.mem_reverse] at hv
    rcases hv with h | h
    · exact isSegmentList_subset hP.2.2.1 v ((subSlice_sublist X _ _).subset h)
    · exact isSegmentList_subset hP.2.2.2.1 v ((subSlice_sublist Y _ _).subset h)
  -- Lift a proper path of `stripSociety SZ Q XQ YQ.reverse` into `fn.S_flip`:
  have hlift_proper : ∀ (A : Path),
      A.IsPathIn (stripSociety SZ Q XQ YQ.reverse).graph
        {v | v < (stripSociety SZ Q XQ YQ.reverse).graph.n}
        {j | j < (stripSociety SZ Q XQ YQ.reverse).graph.m} →
      (∀ v ∈ A.inner, v ∉ (stripSociety SZ Q XQ YQ.reverse).sites) →
      ∃ A' : Path, A'.verts = A.verts ∧
        A'.IsPathIn fn.S_flip.graph {v | v < fn.S_flip.graph.n} {j | j < fn.S_flip.graph.m} ∧
        ∀ v ∈ A'.inner, v ∉ fn.S_flip.sites := by
    intro A hAp hAin
    let edges' : List ℕ := List.ofFn fun k : Fin A.edges.length =>
      fn.keptList.idxOf (Classical.choose (hedge_lift ⟨A.edges[k.1]'k.2, (hAp.2.2.2.2 k).1⟩))
    let A' : Path := ⟨A.verts, edges'⟩
    refine ⟨A', rfl, ⟨hAp.1, hAp.2.1, by simp [A', edges', hAp.2.2.1],
      fun v hv => by
        have hvS : v < S.graph.n := hAp.2.2.2.1 v hv
        change v < fn.S_flip.graph.n; rw [fn.hG_n]; omega, ?_⟩, ?_⟩
    · intro k
      have hk_A : k.1 < A.edges.length := by simpa [A', edges'] using k.2
      let e_str : Fin (stripSociety SZ Q XQ YQ.reverse).graph.m :=
        ⟨A.edges[k.1]'hk_A, (hAp.2.2.2.2 ⟨k.1, hk_A⟩).1⟩
      let e_S := Classical.choose (hedge_lift e_str)
      have hspec := Classical.choose_spec (hedge_lift e_str)
      have hlt_k : fn.keptList.idxOf e_S < fn.keptList.length := List.idxOf_lt_length_iff.mpr hspec.1
      have hke_eq : A'.edges[k] = fn.keptList.idxOf e_S := by
        simp only [A', edges', Fin.getElem_fin, List.getElem_ofFn, e_S, e_str]
      have hm_k : A'.edges[k] < fn.S_flip.graph.m := by rw [hke_eq, fn.hG_m]; omega
      refine ⟨hm_k, hm_k, ?_⟩
      have h1 : (⟨A'.edges[k], hm_k⟩ : Fin fn.S_flip.graph.m) = ⟨fn.keptList.idxOf e_S, by rw [fn.hG_m]; omega⟩ :=
        Fin.ext hke_eq
      rw [h1, fn.hG_edge_base _ hlt_k, List.getElem_idxOf hlt_k, hspec.2.1]
      exact (hAp.2.2.2.2 ⟨k.1, hk_A⟩).2.2
    · intro v hv hvs
      have hv_not : v ∉ XQ ++ YQ.reverse := hAin v hv
      -- `v ∈ A.inner` lies on an edge of `A`, hence in `(stripSubgraph SZ Q XQ YQ).verts`:
      have hv_in : v ∈ A.verts.tail.dropLast := hv
      obtain ⟨t, ht, hgt⟩ := List.mem_iff_getElem.mp hv_in
      rw [List.length_dropLast, List.length_tail] at ht
      rw [List.getElem_dropLast, List.getElem_tail] at hgt
      have ht_e : t < A.edges.length := by have := hAp.2.2.1; omega
      let e_str : Fin (stripSociety SZ Q XQ YQ.reverse).graph.m :=
        ⟨A.edges[t]'ht_e, (hAp.2.2.2.2 ⟨t, ht_e⟩).1⟩
      have hspec := Classical.choose_spec (hedge_lift e_str)
      have hjo : Joins ((stripSociety SZ Q XQ YQ.reverse).graph.edge e_str)
          (A.verts[t]'(by omega)) (A.verts[t + 1]'(by omega)) := by
        have h := (hAp.2.2.2.2 ⟨t, ht_e⟩).2.2
        rw [List.getD_eq_getElem _ _ (by omega : t < A.verts.length),
            List.getD_eq_getElem _ _ (by omega : t + 1 < A.verts.length)] at h
        exact h
      rw [← hspec.2.1] at hjo
      have hv_strip : v ∈ (stripSubgraph SZ Q XQ YQ).verts := by
        rw [← hgt]
        rcases hjo with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ hspec.2.2.2
        · exact h1 ▸ hspec.2.2.1
      rcases stripSubgraph_sites_subset_cc hQ_cc hv_strip (hsites_in_S v hvs) with hX | hY
      · exact hv_not (List.mem_append_left _ hX)
      · exact hv_not (List.mem_append_right _ (List.mem_reverse.mpr hY))
  obtain ⟨P₁', hV1, hP1'p, hP1'in⟩ := hlift_proper P₁ hP1p hP1in
  obtain ⟨P₂', hV2, hP2'p, hP2'in⟩ := hlift_proper P₂ hP2p hP2in
  have h1f : P₁'.first = P₁.first := by simp [Path.first, hV1]
  have h1l : P₁'.last = P₁.last := by simp [Path.last, hV1]
  have h2f : P₂'.first = P₂.first := by simp [Path.first, hV2]
  have h2l : P₂'.last = P₂.last := by simp [Path.last, hV2]
  have hflip_cross : fn.S_flip.HasProperCross := by
    refine ⟨P₁', P₂', ⟨hP1'p, hP1'in⟩, ⟨hP2'p, hP2'in⟩,
      fun v hv1 hv2 => hdisj12 v (hV1 ▸ hv1) (hV2 ▸ hv2),
      by rw [h1f, h1l]; exact hne1, by rw [h2f, h2l]; exact hne2,
      by rw [h1f]; exact hsub_sites.subset hf1, by rw [h1l]; exact hsub_sites.subset hl1,
      by rw [h2f]; exact hsub_sites.subset hf2, by rw [h2l]; exact hsub_sites.subset hl2, ?_⟩
    rw [h1f, h1l, h2f, h2l]
    exact (Crosses.cyclicSublist_iff fn.hS_flip.2.1 (CyclicSublist.of_sublist hsub_sites) hf1 hl1 hf2 hl2).mp hcr
  exact (lemma_8_3_iff fn.hS_flip).not.mpr (not_not.mpr hflip_cross)

end FlipCylinderHelpers

/-! ## 2. Main theorem: raw crossing pair in `ccFlipCombGraph` -/

public section

/-- **Raw crossing pair in the flip-cylinder combined graph (`Case 2` of `[GSW, Lemma 7.1]`):**
For a clean, isolated, non-flat block `[sk .. sk + w' + 39]` (`18 ≤ s`), builds the untwisted
flip-cylinder society `S_flip` with 16-cycle nest `C_flip`, invokes `reroute_crosses_inner` on
the 5+5 truncated radial paths, and pulls back the resulting inner crossing pair `(A₀, A₁)` into
`ccFlipCombGraph S uL vL uR vR` (restricted to `CI_{15} ∪ {dL 0..14, dR 0..14}`). -/
theorem cc_flipCylinder_raw_cross {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ} {𝒴 : Finset (Fin w)}
    (hZ_CI0 : ∀ z ∈ Z, z ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (hpO_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z)
    {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (hclean : ∀ d : ℕ, d < w' + 40 → ∀ hlt : sk + d < w, (⟨sk + d, hlt⟩ : Fin w) ∉ 𝒴)
    {Q : Transaction}
    (hQ_len : Q.paths.length = w')
    (hQ_props : ∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨sk + 20 + t.1, by omega⟩).verts ∧
      Q.paths[t].first = D.xs ⟨sk + 20 + t.1, by omega⟩ ∧
      Q.paths[t].last = D.ys ⟨sk + 20 + t.1, by omega⟩)
    (hQ_cc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hnotFlat : ¬ IsFlatTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩).reverse) :
    have hw2 : 2 ≤ w := by omega
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    let colCutL : Fin w := ⟨sk + 16, by omega⟩
    let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
    let colL0 : Fin w := ⟨sk + 17, by omega⟩
    let colR0 : Fin w := ⟨sk + 20 + w' + 1, by omega⟩
    let SZ := deleteVertsSociety S Z
    let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let ringOf : Fin 15 → Fin s := fun m => ⟨m.1 + 1, by omega⟩
    let uL (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL]'(
        (cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose)
    let vL (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL]'(
        (cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose)
    let uR (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR]'(
        (cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose)
    let vR (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR]'(
        (cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose)
    ∃ A₀ A₁ : List ℕ,
      IsSimplePath (ccFlipCombGraph S uL vL uR vR) A₀ ∧
      IsSimplePath (ccFlipCombGraph S uL vL uR vR) A₁ ∧
      (∀ v ∈ A₀, v ∉ A₁) ∧
      A₀.head? = some ((D.pO colL0).verts[D.xLo colL0 r15]'(by have := D.hxy_ord colL0 r15; omega)) ∧
      A₀.getLast? = some ((D.pO colR0).verts[D.yHi colR0 r15]'(D.hxy_ord colR0 r15).2.2.2.2) ∧
      A₁.head? = some ((D.pO colR0).verts[D.xLo colR0 r15]'(by have := D.hxy_ord colR0 r15; omega)) ∧
      A₁.getLast? = some ((D.pO colL0).verts[D.yHi colL0 r15]'(D.hxy_ord colL0 r15).2.2.2.2) ∧
      (∀ v, (v ∈ A₀ ∨ v ∈ A₁) →
        (v < S.graph.n ∧ v ∈ CI15.verts ∧
          (v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
           (∃ i : Fin 5, v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts) ∨
           (∃ (m : Fin 15),
             let r := ringOf m
             let ov := (D.ringCyc r).verts.rotate (D.rot r)
             ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
               ((cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL ≤ t ∧ t ≤ cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR) ∨
                (cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL ≤ t ∧ t ≤ cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR))))) ∨
        (∃ m : Fin 15, v = S.graph.n + m.1 ∨ v = S.graph.n + 16 + m.1)) := by
  classical
  intro hw2 r15 CI15 colCutL colCutR colL0 colR0 SZ XQ YQ ringOf uL vL uR vR
  -- Build the flip-cylinder stack:
  obtain ⟨ctx⟩ := build_flipRectsCtx hS hCyl (by omega) hP D
    (show colCutL < colCutR from Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨dX⟩ := cc_build_recDivData_X hS hCyl hs18 hw2 hP (by change sk + 16 + 1 < sk + 20 + w' + 2; omega) ctx
  obtain ⟨dY⟩ := cc_build_recDivData_Y hS hCyl hs18 hw2 hP (by change sk + 16 + 1 < sk + 20 + w' + 2; omega) ctx
  obtain ⟨fm⟩ := cc_build_flipMapData hs18 ctx dX dY
  obtain ⟨tr⟩ := cc_build_flipTracedMap hCyl hs18 fm
  obtain ⟨fn⟩ := cc_build_flipNest hS hCyl hs18 hP hZ_CI0 hpO_noZ hw' hsk_hi hclean
    hQ_len hQ_props hQ_cc hIso ctx dX dY fm tr
  -- Match `dX.tLX/tRX`, `dY.tLY/tRY` and `dX.uL/uR`, `dY.vL/vR` with `cc_maxNodeIdx_X/Y` and `uL/vL/uR/vR`!
  have htLX_eq : ∀ m : Fin 15, dX.tLX ⟨m.1, by omega⟩ = cc_maxNodeIdx_X hS hCyl hw2 hP D (ringOf m) colCutL := fun m => by
    have h1 := dX.htLX_spec ⟨m.1, by omega⟩
    have h2 := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D (ringOf m) colCutL
    obtain ⟨ht1, hg1, hn1⟩ := h1.2.2.1
    obtain ⟨ht2, hn2⟩ := h2.2.2.1
    exact le_antisymm (h2.2.2.2 _ ht1 h1.1 h1.2.1 (hg1.symm ▸ hn1)) (h1.2.2.2 _ ht2 h2.1 h2.2.1 hn2)
  have htRX_eq : ∀ m : Fin 15, dX.tRX ⟨m.1, by omega⟩ = cc_minNodeIdx_X hS hCyl hw2 hP D (ringOf m) colCutR := fun m => by
    have h1 := dX.htRX_spec ⟨m.1, by omega⟩
    have h2 := cc_minNodeIdx_X_spec hS hCyl hw2 hP D (ringOf m) colCutR
    obtain ⟨ht1, hg1, hn1⟩ := h1.2.2.1
    obtain ⟨ht2, hn2⟩ := h2.2.2.1
    exact le_antisymm (h1.2.2.2 _ ht2 h2.1 h2.2.1 hn2) (h2.2.2.2 _ ht1 h1.1 h1.2.1 (hg1.symm ▸ hn1))
  have htLY_eq : ∀ m : Fin 15, dY.tLY ⟨m.1, by omega⟩ = cc_maxNodeIdx_Y hS hCyl hw2 hP D (ringOf m) colCutL := fun m => by
    have h1 := dY.htLY_spec ⟨m.1, by omega⟩
    have h2 := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D (ringOf m) colCutL
    obtain ⟨ht1, hg1, hn1⟩ := h1.2.2.1
    obtain ⟨ht2, hn2⟩ := h2.2.2.1
    exact le_antisymm (h2.2.2.2 _ ht1 h1.1 h1.2.1 (hg1.symm ▸ hn1)) (h1.2.2.2 _ ht2 h2.1 h2.2.1 hn2)
  have htRY_eq : ∀ m : Fin 15, dY.tRY ⟨m.1, by omega⟩ = cc_minNodeIdx_Y hS hCyl hw2 hP D (ringOf m) colCutR := fun m => by
    have h1 := dY.htRY_spec ⟨m.1, by omega⟩
    have h2 := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D (ringOf m) colCutR
    obtain ⟨ht1, hg1, hn1⟩ := h1.2.2.1
    obtain ⟨ht2, hn2⟩ := h2.2.2.1
    exact le_antisymm (h1.2.2.2 _ ht2 h2.1 h2.2.1 hn2) (h2.2.2.2 _ ht1 h1.1 h1.2.1 (hg1.symm ▸ hn1))
  have huL_eq : ∀ m : Fin 15, dX.uL ⟨m.1, by omega⟩ = uL m := fun m => by
    obtain ⟨ht1, hg1, _⟩ := (dX.htLX_spec ⟨m.1, by omega⟩).2.2.1
    rw [← hg1]; dsimp only [uL]; congr 1; exact htLX_eq m
  have huR_eq : ∀ m : Fin 15, dX.uR ⟨m.1, by omega⟩ = uR m := fun m => by
    obtain ⟨ht1, hg1, _⟩ := (dX.htRX_spec ⟨m.1, by omega⟩).2.2.1
    rw [← hg1]; dsimp only [uR]; congr 1; exact htRX_eq m
  have hvL_eq : ∀ m : Fin 15, dY.vL ⟨m.1, by omega⟩ = vL m := fun m => by
    obtain ⟨ht1, hg1, _⟩ := (dY.htLY_spec ⟨m.1, by omega⟩).2.2.1
    rw [← hg1]; dsimp only [vL]; congr 1; exact htLY_eq m
  have hvR_eq : ∀ m : Fin 15, dY.vR ⟨m.1, by omega⟩ = vR m := fun m => by
    obtain ⟨ht1, hg1, _⟩ := (dY.htRY_spec ⟨m.1, by omega⟩).2.2.1
    rw [← hg1]; dsimp only [vR]; congr 1; exact htRY_eq m
  -- Lift the 5+5 radial paths and prove `¬ fn.S_flip.HasOrdinaryRendition`:
  obtain ⟨PX, PY, hPXY_v, hPX_orth, hPY_orth, hPX_C14, hPY_C14, hPX_disj, hPY_disj, hPXY_disj⟩ :=
    cc_flip_radials_orth hS hCyl hs18 hP hw' hsk_hi fn
  have hnot_ord : ¬ fn.S_flip.HasOrdinaryRendition :=
    cc_flip_not_ordinary hS hCyl hs18 hP hw' hsk_hi hQ_cc hnotFlat fn
  let P10 : Fin 10 → Path := fun k => if h : k.1 < 5 then PX ⟨k.1, h⟩ else PY ⟨k.1 - 5, by omega⟩
  have hP10_orth : ∀ k : Fin 10, fn.T_flip.IsOrthogonal fn.arcChoice_flip (by decide)
      (fun m => fn.T_flip.fullTrace fn.hR_flip (fn.hN_flip.grounded m) (fn.hN_flip.avoids_center m))
      fn.C_flip (P10 k) := fun k => by
    dsimp only [P10]; split_ifs with h
    · exact hPX_orth ⟨k.1, h⟩
    · exact hPY_orth ⟨k.1 - 5, by omega⟩
  have hP10_disj : ∀ k₁ k₂ : Fin 10, k₁ ≠ k₂ → Disjoint {v | v ∈ (P10 k₁).verts} {v | v ∈ (P10 k₂).verts} := by
    intro k₁ k₂ hne
    dsimp only [P10]; split_ifs with h1 h2
    · exact hPX_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this)))
    · exact hPXY_disj _ _
    · exact (hPXY_disj _ _).symm
    · exact hPY_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
  let Q4 : Fin 4 → Path := fun j => match j.1 with
    | 0 => PX ⟨0, by decide⟩
    | 1 => PX ⟨4, by decide⟩
    | 2 => PY ⟨4, by decide⟩
    | _ => PY ⟨0, by decide⟩
  have hQ4_orth : ∀ j : Fin 4, fn.T_flip.IsOrthogonal fn.arcChoice_flip (by decide)
      (fun m => fn.T_flip.fullTrace fn.hR_flip (fn.hN_flip.grounded m) (fn.hN_flip.avoids_center m))
      fn.C_flip (Q4 j) := fun j => by
    fin_cases j <;> simp only [Q4] <;> [exact hPX_orth _; exact hPX_orth _; exact hPY_orth _; exact hPY_orth _]
  have hQ4_disj : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → Disjoint {v | v ∈ (Q4 j₁).verts} {v | v ∈ (Q4 j₂).verts} := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂ <;> try exact (hne rfl).elim
    all_goals simp only [Q4]
    · exact hPX_disj _ _ (by decide)
    · exact hPXY_disj _ _
    · exact hPXY_disj _ _
    · exact hPX_disj _ _ (by decide)
    · exact hPXY_disj _ _
    · exact hPXY_disj _ _
    · exact (hPXY_disj _ _).symm
    · exact (hPXY_disj _ _).symm
    · exact hPY_disj _ _ (by decide)
    · exact (hPXY_disj _ _).symm
    · exact (hPXY_disj _ _).symm
    · exact hPY_disj _ _ (by decide)
  -- Direct rotation-0 cyclic sublist `[D.xs colL0, D.xs colR0, D.ys colR0, D.ys colL0].Sublist fn.S_flip.sites`:
  have hQ4_firsts : List.ofFn (fun j : Fin 4 => (Q4 j).first) = [D.xs colL0, D.xs colR0, D.ys colR0, D.ys colL0] := by
    have hpx_f : ∀ i : Fin 5, (PX i).first = D.xs (cc_flipRadCol sk w' hsk_hi i) := fun i => by
      have h0 : (PX i).verts = (fn.PX_orig i).verts := (hPXY_v i).1
      have hrf : (fn.PX_orig i).first = D.xs (cc_flipRadCol sk w' hsk_hi i) := by
        rw [fn.hPX_eq i, pathSlice_first]
        have h0' : ∀ (l : List ℕ) (hl : l ≠ []), l[0]'(List.length_pos_of_ne_nil hl) = l.headD 0 := fun l hl => by
          cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl
        exact (h0' _ (D.hpO_path _).1.1).trans (D.hpO_first _)
      simpa only [Path.first, h0] using hrf
    have hpy_f : ∀ i : Fin 5, (PY i).first = D.ys (cc_flipRadCol sk w' hsk_hi i) := fun i => by
      have h0 : (PY i).verts = (fn.PY_orig i).verts := (hPXY_v i).2
      have hrf : (fn.PY_orig i).first = D.ys (cc_flipRadCol sk w' hsk_hi i) := by
        rw [fn.hPY_eq i, Path.reverse_first (pathSlice_isPathIn (D.hpO_path _).1 _ _).1, pathSlice_last]
        have hgl : ∀ (l : List ℕ) (hl : l ≠ []), l[l.length - 1]'(by have := List.length_pos_of_ne_nil hl; omega) = l.getLastD 0 := by
          intro l; induction l with
          | nil => intro h; exact (h rfl).elim
          | cons a t ih => intro _; cases t with | nil => rfl | cons b t' => exact ih (List.cons_ne_nil b t')
        exact (hgl _ (D.hpO_path _).1.1).trans (D.hpO_last _)
      simpa only [Path.first, h0] using hrf
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [Q4, Fin.val_zero, Fin.val_succ, hpx_f, hpy_f, cc_flipRadCol]
    rfl
  have hQ4_cyc : CyclicSublist (List.ofFn fun j : Fin 4 => (Q4 j).first) fn.S_flip.sites := by
    rw [hQ4_firsts]
    have hsites_eq : fn.S_flip.sites = D.subBankX colCutL colCutR ++ (D.subBankY colCutL colCutR).reverse := by
      rw [fn.hS_sites, ← ctx.hX_cut, ← ctx.hY_cut]; simp [List.append_assoc]
    rw [hsites_eq]
    have hmem_subSlice : ∀ {l : List ℕ} {a b x : ℕ}, l.Nodup → a ∈ l → b ∈ l → x ∈ l →
        l.idxOf a ≤ l.idxOf x → l.idxOf x ≤ l.idxOf b → x ∈ subSlice l (l.idxOf a) (l.idxOf b) := by
      intro l a b x _ _ hb hx h1 h2
      have hb_lt : l.idxOf b < l.length := List.idxOf_lt_length_iff.mpr hb
      have hx_lt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
      rw [subSlice, List.mem_iff_getElem]
      refine ⟨l.idxOf x - l.idxOf a, by rw [List.length_take, List.length_drop]; omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      have : l.idxOf a + (l.idxOf x - l.idxOf a) = l.idxOf x := by omega
      simp only [this, List.getElem_idxOf hx_lt]
    have hsub2 : ∀ {l : List ℕ} {a b : ℕ}, l.Nodup → a ∈ l → b ∈ l → l.idxOf a < l.idxOf b → [a, b].Sublist l := by
      intro l a b hnd ha hb hlt
      have ha_lt : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
      have hb_lt : l.idxOf b < l.length := List.idxOf_lt_length_iff.mpr hb
      have hsplit : l = l.take (l.idxOf a + 1) ++ l.drop (l.idxOf a + 1) := (List.take_append_drop _ _).symm
      rw [hsplit]
      have h1 : [a].Sublist (l.take (l.idxOf a + 1)) := by
        refine List.singleton_sublist.mpr ?_
        rw [List.mem_iff_getElem]
        exact ⟨l.idxOf a, by rw [List.length_take]; omega, by rw [List.getElem_take, List.getElem_idxOf ha_lt]⟩
      have h2 : [b].Sublist (l.drop (l.idxOf a + 1)) := by
        refine List.singleton_sublist.mpr ?_
        rw [List.mem_iff_getElem]
        refine ⟨l.idxOf b - (l.idxOf a + 1), by rw [List.length_drop]; omega, ?_⟩
        rw [List.getElem_drop]; have : l.idxOf a + 1 + (l.idxOf b - (l.idxOf a + 1)) = l.idxOf b := by omega
        simp only [this, List.getElem_idxOf hb_lt]
      exact List.Sublist.append h1 h2
    have hndX : (D.subBankX colCutL colCutR).Nodup := (subSlice_sublist X _ _).nodup (isSegmentList_nodup hS.2.1 hP.2.2.1)
    have hndY : (D.subBankY colCutL colCutR).Nodup := (subSlice_sublist Y _ _).nodup (isSegmentList_nodup hS.2.1 hP.2.2.2.1)
    have hsubX : [D.xs colL0, D.xs colR0].Sublist (D.subBankX colCutL colCutR) := by
      have ha : D.xs colL0 ∈ D.subBankX colCutL colCutR :=
        hmem_subSlice (isSegmentList_nodup hS.2.1 hP.2.2.1) (D.xs_mem_X colCutL) (D.xs_mem_X colCutR)
          (D.xs_mem_X colL0) (le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
          (le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
      have hb : D.xs colR0 ∈ D.subBankX colCutL colCutR :=
        hmem_subSlice (isSegmentList_nodup hS.2.1 hP.2.2.1) (D.xs_mem_X colCutL) (D.xs_mem_X colCutR)
          (D.xs_mem_X colR0) (le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
          (le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
      have hlt : (D.subBankX colCutL colCutR).idxOf (D.xs colL0) < (D.subBankX colCutL colCutR).idxOf (D.xs colR0) := by
        by_contra hge
        have hlt_rev : (D.subBankX colCutL colCutR).idxOf (D.xs colR0) < (D.subBankX colCutL colCutR).idxOf (D.xs colL0) := by
          have hne : D.xs colL0 ≠ D.xs colR0 := fun h => by
            have h1 := D.xs_idxOf_strictMono hS hP (show colL0 < colR0 from Fin.mk_lt_mk.mpr (by omega))
            dsimp only at h1; rw [h] at h1; omega
          have hne_i : (D.subBankX colCutL colCutR).idxOf (D.xs colL0) ≠ (D.subBankX colCutL colCutR).idxOf (D.xs colR0) := fun h => by
            have g1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
            have g2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
            exact hne (g1.symm.trans ((by congr 1 : _ = _).trans g2))
          omega
        have hrev_X := sublist_idxOf_lt (subSlice_sublist X (X.idxOf (D.xs colCutL)) (X.idxOf (D.xs colCutR)))
          (isSegmentList_nodup hS.2.1 hP.2.2.1)
          (List.idxOf_lt_length_iff.mpr hb) (List.idxOf_lt_length_iff.mpr ha) hlt_rev
        simp only [List.getElem_idxOf] at hrev_X
        have h1 := D.xs_idxOf_strictMono hS hP (show colL0 < colR0 from Fin.mk_lt_mk.mpr (by omega))
        dsimp only at h1; omega
      exact hsub2 hndX ha hb hlt
    have hsubY : [D.ys colR0, D.ys colL0].Sublist (D.subBankY colCutL colCutR).reverse := by
      have ha : D.ys colL0 ∈ D.subBankY colCutL colCutR :=
        hmem_subSlice (isSegmentList_nodup hS.2.1 hP.2.2.2.1) (D.ys_mem_Y colCutL) (D.ys_mem_Y colCutR)
          (D.ys_mem_Y colL0) (le_of_lt (D.ys_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
          (le_of_lt (D.ys_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
      have hb : D.ys colR0 ∈ D.subBankY colCutL colCutR :=
        hmem_subSlice (isSegmentList_nodup hS.2.1 hP.2.2.2.1) (D.ys_mem_Y colCutL) (D.ys_mem_Y colCutR)
          (D.ys_mem_Y colR0) (le_of_lt (D.ys_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
          (le_of_lt (D.ys_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega))))
      have hlt : (D.subBankY colCutL colCutR).idxOf (D.ys colL0) < (D.subBankY colCutL colCutR).idxOf (D.ys colR0) := by
        by_contra hge
        have hlt_rev : (D.subBankY colCutL colCutR).idxOf (D.ys colR0) < (D.subBankY colCutL colCutR).idxOf (D.ys colL0) := by
          have hne : D.ys colL0 ≠ D.ys colR0 := fun h => by
            have h1 := D.ys_idxOf_strictMono hS hP (show colL0 < colR0 from Fin.mk_lt_mk.mpr (by omega))
            dsimp only at h1; rw [h] at h1; omega
          have hne_i : (D.subBankY colCutL colCutR).idxOf (D.ys colL0) ≠ (D.subBankY colCutL colCutR).idxOf (D.ys colR0) := fun h => by
            have g1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
            have g2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
            exact hne (g1.symm.trans ((by congr 1 : _ = _).trans g2))
          omega
        have hrev_Y := sublist_idxOf_lt (subSlice_sublist Y (Y.idxOf (D.ys colCutL)) (Y.idxOf (D.ys colCutR)))
          (isSegmentList_nodup hS.2.1 hP.2.2.2.1)
          (List.idxOf_lt_length_iff.mpr hb) (List.idxOf_lt_length_iff.mpr ha) hlt_rev
        simp only [List.getElem_idxOf] at hrev_Y
        have h1 := D.ys_idxOf_strictMono hS hP (show colL0 < colR0 from Fin.mk_lt_mk.mpr (by omega))
        dsimp only at h1; omega
      simpa using List.reverse_sublist.mpr (hsub2 hndY ha hb hlt)
    exact CyclicSublist.of_sublist (List.Sublist.append hsubX hsubY)
  -- Invoke `reroute_crosses_inner` on `fn.S_flip`!
  obtain ⟨qA0_14, hq0lt, A₀_p, A₁_p, hq14_props, hA0p, hA1p, hAdisj, hA0_CI14, hA1_CI14,
      hA0f, hA0l, hA1f, hA1l⟩ :=
    reroute_crosses_inner fn.T_flip fn.hS_flip fn.hR_flip fn.hCyl_flip fn.arcChoice_flip
      (by decide : 16 ≤ 16) fn.hN_flip P10 hP10_orth hP10_disj Q4 hQ4_orth hQ4_disj hQ4_cyc hnot_ord
  -- Identify the 4 first-contact vertices `(Q4 j).verts[qA0_14 j]`!
  have hcol0 : cc_flipRadCol sk w' hsk_hi ⟨0, by decide⟩ = colL0 := rfl
  have hcol4 : cc_flipRadCol sk w' hsk_hi ⟨4, by decide⟩ = colR0 := rfl
  have hr15_eq : (⟨(⟨14, by decide⟩ : Fin 16).1 + 1, by omega⟩ : Fin s) = r15 := rfl
  have hq0_eq : (Q4 0).verts[qA0_14 0]'(hq0lt 0) = (D.pO colL0).verts[D.xLo colL0 r15]'(by have := D.hxy_ord colL0 r15; omega) := by
    have h1 : D.xLo colL0 r15 ≤ qA0_14 0 ∧ qA0_14 0 ≤ D.xHi colL0 r15 := by
      simpa only [hcol0] using (hPX_C14 ⟨0, by decide⟩ ⟨qA0_14 0, hq0lt 0⟩).mp (hq14_props 0).1
    have hle : qA0_14 0 ≤ D.xLo colL0 r15 := by
      by_contra hgt
      have hlt_lo : D.xLo colL0 r15 < (Q4 0).verts.length := by have := hq0lt 0; omega
      have hmem : (Q4 0).verts[D.xLo colL0 r15]'hlt_lo ∈ (fn.C_flip ⟨14, by decide⟩).verts :=
        (hPX_C14 ⟨0, by decide⟩ ⟨D.xLo colL0 r15, hlt_lo⟩).mpr (by simpa only [hcol0] using And.intro le_rfl (D.hxy_ord colL0 r15).1)
      exact (hq14_props 0).2 (D.xLo colL0 r15) (by omega) (Or.inr hmem)
    have hq_val : qA0_14 0 = D.xLo colL0 r15 := by omega
    have hgv : (Q4 0).verts[qA0_14 0]'(hq0lt 0) = (fn.PX_orig ⟨0, by decide⟩).verts[qA0_14 0]'(by rw [← (hPXY_v _).1]; exact hq0lt 0) := by
      simp [Q4, (hPXY_v _).1]
    rw [hgv]; simp only [fn.hPX_eq _, pathSlice_getElem, Nat.zero_add]; congr 1
  have hq1_eq : (Q4 1).verts[qA0_14 1]'(hq0lt 1) = (D.pO colR0).verts[D.xLo colR0 r15]'(by have := D.hxy_ord colR0 r15; omega) := by
    have h1 : D.xLo colR0 r15 ≤ qA0_14 1 ∧ qA0_14 1 ≤ D.xHi colR0 r15 := by
      simpa only [hcol4] using (hPX_C14 ⟨4, by decide⟩ ⟨qA0_14 1, hq0lt 1⟩).mp (hq14_props 1).1
    have hle : qA0_14 1 ≤ D.xLo colR0 r15 := by
      by_contra hgt
      have hlt_lo : D.xLo colR0 r15 < (Q4 1).verts.length := by have := hq0lt 1; omega
      have hmem : (Q4 1).verts[D.xLo colR0 r15]'hlt_lo ∈ (fn.C_flip ⟨14, by decide⟩).verts :=
        (hPX_C14 ⟨4, by decide⟩ ⟨D.xLo colR0 r15, hlt_lo⟩).mpr (by simpa only [hcol4] using And.intro le_rfl (D.hxy_ord colR0 r15).1)
      exact (hq14_props 1).2 (D.xLo colR0 r15) (by omega) (Or.inr hmem)
    have hq_val : qA0_14 1 = D.xLo colR0 r15 := by omega
    have hgv : (Q4 1).verts[qA0_14 1]'(hq0lt 1) = (fn.PX_orig ⟨4, by decide⟩).verts[qA0_14 1]'(by rw [← (hPXY_v _).1]; exact hq0lt 1) := by
      simp [Q4, (hPXY_v _).1]
    rw [hgv]; simp only [fn.hPX_eq _, pathSlice_getElem, Nat.zero_add]; congr 1
  have hq2_eq : (Q4 2).verts[qA0_14 2]'(hq0lt 2) = (D.pO colR0).verts[D.yHi colR0 r15]'(D.hxy_ord colR0 r15).2.2.2.2 := by
    have h1 : (D.pO colR0).verts.length - 1 - D.yHi colR0 r15 ≤ qA0_14 2 ∧
        qA0_14 2 ≤ (D.pO colR0).verts.length - 1 - D.yLo colR0 r15 := by
      simpa only [hcol4] using (hPY_C14 ⟨4, by decide⟩ ⟨qA0_14 2, hq0lt 2⟩).mp (hq14_props 2).1
    have hle : qA0_14 2 ≤ (D.pO colR0).verts.length - 1 - D.yHi colR0 r15 := by
      by_contra hgt
      have hlt_lo : (D.pO colR0).verts.length - 1 - D.yHi colR0 r15 < (Q4 2).verts.length := by have := hq0lt 2; omega
      have hmem : (Q4 2).verts[(D.pO colR0).verts.length - 1 - D.yHi colR0 r15]'hlt_lo ∈ (fn.C_flip ⟨14, by decide⟩).verts :=
        (hPY_C14 ⟨4, by decide⟩ ⟨(D.pO colR0).verts.length - 1 - D.yHi colR0 r15, hlt_lo⟩).mpr (by
          simp only [hcol4, hr15_eq]; have := D.hxy_ord colR0 r15; exact ⟨le_rfl, by omega⟩)
      exact (hq14_props 2).2 ((D.pO colR0).verts.length - 1 - D.yHi colR0 r15) (by omega) (Or.inr hmem)
    have hq_val : qA0_14 2 = (D.pO colR0).verts.length - 1 - D.yHi colR0 r15 := by omega
    have hgv : (Q4 2).verts[qA0_14 2]'(hq0lt 2) = (fn.PY_orig ⟨4, by decide⟩).verts[qA0_14 2]'(by rw [← (hPXY_v _).2]; exact hq0lt 2) := by
      simp [Q4, (hPXY_v _).2]
    rw [hgv]; simp only [fn.hPY_eq _, Path.reverse]
    rw [List.getElem_reverse, pathSlice_getElem]; congr 1
    rw [pathSlice_length]
    have hsp := cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D colR0
    have hord := D.hxy_ord colR0 r15
    have hord0 := D.hxy_ord colR0 ⟨0, hs⟩
    have hmono := D.hxy_ring_ord colR0 (show (⟨0, hs⟩ : Fin s) < r15 from Fin.mk_lt_mk.mpr (by change 0 < 15; omega))
    have h1' : cc_lastNodeIdx_Y hS hCyl hw2 hP D colR0 ≤ D.yHi colR0 ⟨0, hs⟩ := hsp.2.1
    rw [hcol4]; omega
  have hq3_eq : (Q4 3).verts[qA0_14 3]'(hq0lt 3) = (D.pO colL0).verts[D.yHi colL0 r15]'(D.hxy_ord colL0 r15).2.2.2.2 := by
    have h1 : (D.pO colL0).verts.length - 1 - D.yHi colL0 r15 ≤ qA0_14 3 ∧
        qA0_14 3 ≤ (D.pO colL0).verts.length - 1 - D.yLo colL0 r15 := by
      simpa only [hcol0] using (hPY_C14 ⟨0, by decide⟩ ⟨qA0_14 3, hq0lt 3⟩).mp (hq14_props 3).1
    have hle : qA0_14 3 ≤ (D.pO colL0).verts.length - 1 - D.yHi colL0 r15 := by
      by_contra hgt
      have hlt_lo : (D.pO colL0).verts.length - 1 - D.yHi colL0 r15 < (Q4 3).verts.length := by have := hq0lt 3; omega
      have hmem : (Q4 3).verts[(D.pO colL0).verts.length - 1 - D.yHi colL0 r15]'hlt_lo ∈ (fn.C_flip ⟨14, by decide⟩).verts :=
        (hPY_C14 ⟨0, by decide⟩ ⟨(D.pO colL0).verts.length - 1 - D.yHi colL0 r15, hlt_lo⟩).mpr (by
          simp only [hcol0, hr15_eq]; have := D.hxy_ord colL0 r15; exact ⟨le_rfl, by omega⟩)
      exact (hq14_props 3).2 ((D.pO colL0).verts.length - 1 - D.yHi colL0 r15) (by omega) (Or.inr hmem)
    have hq_val : qA0_14 3 = (D.pO colL0).verts.length - 1 - D.yHi colL0 r15 := by omega
    have hgv : (Q4 3).verts[qA0_14 3]'(hq0lt 3) = (fn.PY_orig ⟨0, by decide⟩).verts[qA0_14 3]'(by rw [← (hPXY_v _).2]; exact hq0lt 3) := by
      simp [Q4, (hPXY_v _).2]
    rw [hgv]; simp only [fn.hPY_eq _, Path.reverse]
    rw [List.getElem_reverse, pathSlice_getElem]; congr 1
    rw [pathSlice_length]
    have hsp := cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D colL0
    have hord := D.hxy_ord colL0 r15
    have hord0 := D.hxy_ord colL0 ⟨0, hs⟩
    have hmono := D.hxy_ring_ord colL0 (show (⟨0, hs⟩ : Fin s) < r15 from Fin.mk_lt_mk.mpr (by change 0 < 15; omega))
    have h1' : cc_lastNodeIdx_Y hS hCyl hw2 hP D colL0 ≤ D.yHi colL0 ⟨0, hs⟩ := hsp.2.1
    rw [hcol0]; omega
  -- Pull back edges and vertices of `A₀_p` and `A₁_p` into `ccFlipCombGraph S uL vL uR vR`!
  have hcolLR_ne : colL0 ≠ colR0 := fun h => by
    have := congrArg Fin.val h; dsimp only [colL0, colR0] at this; omega
  have hA0_ne_ends : A₀_p.first ≠ A₀_p.last := fun h => by
    rw [hA0f, hq0_eq, hA0l, hq2_eq] at h
    exact Set.disjoint_left.mp (D.hpO_disj colL0 colR0 hcolLR_ne) (List.getElem_mem _) (h.symm ▸ List.getElem_mem _)
  have hA1_ne_ends : A₁_p.first ≠ A₁_p.last := fun h => by
    rw [hA1f, hq1_eq, hA1l, hq3_eq] at h
    exact Set.disjoint_left.mp (D.hpO_disj colR0 colL0 hcolLR_ne.symm) (List.getElem_mem _) (h.symm ▸ List.getElem_mem _)
  have hpull_path : ∀ (Ap : Path),
      Ap.IsPathIn fn.S_flip.graph {v | v < fn.S_flip.graph.n} {e | e < fn.S_flip.graph.m} →
      (∀ v ∈ Ap.verts, v ∈ (fn.T_flip.closedInnerSubgraph fn.arcChoice_flip
        (fn.T_flip.fullTrace fn.hR_flip (fn.hN_flip.grounded ⟨14, by decide⟩) (fn.hN_flip.avoids_center ⟨14, by decide⟩))
        (fn.C_flip ⟨14, by decide⟩)).verts) →
      Ap.first ≠ Ap.last →
      IsSimplePath (ccFlipCombGraph S uL vL uR vR) Ap.verts ∧
      ∀ v ∈ Ap.verts,
        (v < S.graph.n ∧ v ∈ CI15.verts ∧
          (v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
           (∃ i : Fin 5, v ∈ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts) ∨
           (∃ (m : Fin 15),
             let r := ringOf m
             let ov := (D.ringCyc r).verts.rotate (D.rot r)
             ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
               ((cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL ≤ t ∧ t ≤ cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR) ∨
                (cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL ≤ t ∧ t ≤ cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR))))) ∨
        (∃ m : Fin 15, v = S.graph.n + m.1 ∨ v = S.graph.n + 16 + m.1) := by
    intro Ap hAp hAp_CI14 hne_fl
    have hlen2 : 2 ≤ Ap.verts.length := by
      by_contra hlt
      have hlen1 : Ap.verts.length = 1 := by have := List.length_pos_of_ne_nil hAp.1; omega
      cases h : Ap.verts with
      | nil => exact hAp.1 h
      | cons a t =>
        cases t with
        | nil => exact hne_fl (by simp [Path.first, Path.last, h])
        | cons b t' => simp [h] at hlen1
    have hedge_at : ∀ k (hk : k + 1 < Ap.verts.length),
        let e_f : Fin fn.S_flip.graph.m := ⟨Ap.edges[k]'(by have := hAp.2.2.1; omega), (hAp.2.2.2.2 ⟨k, by have := hAp.2.2.1; omega⟩).1⟩
        Joins (fn.S_flip.graph.edge e_f) (Ap.verts[k]'(by omega)) (Ap.verts[k + 1]'hk) ∧
        (fn.S_flip.graph.edge e_f).1 ∈ (fn.T_flip.closedInnerSubgraph fn.arcChoice_flip
          (fn.T_flip.fullTrace fn.hR_flip (fn.hN_flip.grounded ⟨14, by decide⟩) (fn.hN_flip.avoids_center ⟨14, by decide⟩))
          (fn.C_flip ⟨14, by decide⟩)).verts ∧
        (fn.S_flip.graph.edge e_f).2 ∈ (fn.T_flip.closedInnerSubgraph fn.arcChoice_flip
          (fn.T_flip.fullTrace fn.hR_flip (fn.hN_flip.grounded ⟨14, by decide⟩) (fn.hN_flip.avoids_center ⟨14, by decide⟩))
          (fn.C_flip ⟨14, by decide⟩)).verts := by
      intro k hk e_f
      have hjo : Joins (fn.S_flip.graph.edge e_f) (Ap.verts[k]'(by omega)) (Ap.verts[k + 1]'hk) := by
        have h := (hAp.2.2.2.2 ⟨k, by have := hAp.2.2.1; omega⟩).2.2
        rw [List.getD_eq_getElem _ _ (by omega : k < Ap.verts.length),
            List.getD_eq_getElem _ _ hk] at h
        exact h
      refine ⟨hjo, ?_, ?_⟩
      · rcases hjo with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1 ▸ hAp_CI14 _ (List.getElem_mem _)
        · exact h1 ▸ hAp_CI14 _ (List.getElem_mem _)
      · rcases hjo with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2 ▸ hAp_CI14 _ (List.getElem_mem _)
        · exact h2 ▸ hAp_CI14 _ (List.getElem_mem _)
    refine ⟨⟨hAp.1, hAp.2.1, fun k hk => ?_⟩, ?_⟩
    · let e_f : Fin fn.S_flip.graph.m := ⟨Ap.edges[k]'(by have := hAp.2.2.1; omega), (hAp.2.2.2.2 ⟨k, by have := hAp.2.2.1; omega⟩).1⟩
      have htmp := hedge_at k hk
      have hjo : Joins (fn.S_flip.graph.edge e_f) (Ap.verts[k]'(by omega)) (Ap.verts[k + 1]'hk) := htmp.1
      have he1 := htmp.2.1
      have he2 := htmp.2.2
      have hne : Ap.verts[k]'(by omega) ≠ Ap.verts[k + 1]'hk := fun h => by
        have := (hAp.2.1.getElem_inj_iff).mp h; omega
      have hpb := (fn.hEdge_CI14_pullback e_f he1 he2).2
      rcases hpb with ⟨⟨q, hq⟩, hqe⟩ | ⟨m, hm⟩
      · left
        have hef_eq : e_f = ⟨q, by rw [fn.hG_m]; omega⟩ := Fin.ext hqe
        rw [hef_eq, fn.hG_edge_base q hq] at hjo
        exact ⟨hne, S.graph.edge (fn.keptList[q]'hq), List.getElem_mem _, hjo⟩
      · right
        let j : Fin 16 := ⟨15 - m.1, by omega⟩
        have hmj : (⟨15 - j.1, by omega⟩ : Fin 16) = ⟨m.1, by omega⟩ := Fin.ext (by dsimp only [j]; have := m.2; omega)
        have hmj_val : 15 - j.1 = m.1 := by dsimp only [j]; have := m.2; omega
        refine ⟨hne, ?_⟩
        rcases hm with h1 | h2 | h3 | h4
        · have hef_eq : e_f = ⟨fn.keptList.length + 2 * j.1, by rw [fn.hG_m]; have := j.2; omega⟩ := Fin.ext h1
          rw [hef_eq, fn.hG_edge_rungL1 j] at hjo
          simp only [hmj, hmj_val, hvL_eq m] at hjo
          rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨m, Or.inl ⟨ha.symm, hb.symm⟩⟩
          · exact Or.inr ⟨m, Or.inl ⟨ha.symm, hb.symm⟩⟩
        · have hef_eq : e_f = ⟨fn.keptList.length + 2 * j.1 + 1, by rw [fn.hG_m]; have := j.2; omega⟩ := Fin.ext h2
          rw [hef_eq, fn.hG_edge_rungL2 j] at hjo
          simp only [hmj, hmj_val, huL_eq m] at hjo
          rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨m, Or.inr (Or.inl ⟨ha.symm, hb.symm⟩)⟩
          · exact Or.inr ⟨m, Or.inr (Or.inl ⟨ha.symm, hb.symm⟩)⟩
        · have hef_eq : e_f = ⟨fn.keptList.length + 32 + 2 * j.1, by rw [fn.hG_m]; have := j.2; omega⟩ := Fin.ext h3
          rw [hef_eq, fn.hG_edge_rungR1 j] at hjo
          simp only [hmj, hmj_val, huR_eq m] at hjo
          rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨m, Or.inr (Or.inr (Or.inl ⟨ha.symm, hb.symm⟩))⟩
          · exact Or.inr ⟨m, Or.inr (Or.inr (Or.inl ⟨ha.symm, hb.symm⟩))⟩
        · have hef_eq : e_f = ⟨fn.keptList.length + 32 + 2 * j.1 + 1, by rw [fn.hG_m]; have := j.2; omega⟩ := Fin.ext h4
          rw [hef_eq, fn.hG_edge_rungR2 j] at hjo
          simp only [hmj, hmj_val, hvR_eq m] at hjo
          rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨m, Or.inr (Or.inr (Or.inr ⟨ha.symm, hb.symm⟩))⟩
          · exact Or.inr ⟨m, Or.inr (Or.inr (Or.inr ⟨ha.symm, hb.symm⟩))⟩
    · intro v hv
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      have hclass_raw :
          (Ap.verts[idx]'hidx < S.graph.n ∧ Ap.verts[idx]'hidx ∈ CI15.verts ∧
            (Ap.verts[idx]'hidx ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
             (∃ i : Fin 5, Ap.verts[idx]'hidx ∈ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts) ∨
             (∃ m : Fin 15, Ap.verts[idx]'hidx ∈ (dX.AX ⟨m.1, by omega⟩).verts ∨
               Ap.verts[idx]'hidx ∈ (dY.AY_rev ⟨m.1, by omega⟩).verts))) ∨
          (∃ m : Fin 15, Ap.verts[idx]'hidx = S.graph.n + m.1 ∨ Ap.verts[idx]'hidx = S.graph.n + 16 + m.1) := by
        by_cases hk : idx + 1 < Ap.verts.length
        · have ⟨hjo, he1, he2⟩ := hedge_at idx hk
          refine (fn.hEdge_CI14_pullback _ he1 he2).1 _ ?_
          rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm
        · have hk' : idx - 1 + 1 < Ap.verts.length := by omega
          have ⟨hjo, he1, he2⟩ := hedge_at (idx - 1) hk'
          have hge : Ap.verts[idx - 1 + 1]'hk' = Ap.verts[idx]'hidx := by congr 1; omega
          rw [hge] at hjo
          refine (fn.hEdge_CI14_pullback _ he1 he2).1 _ ?_
          rcases hjo with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2.symm
          · exact Or.inl h1.symm
      rcases hclass_raw with ⟨hlt, hCI, hst | hrad | ⟨m, hAX | hAY⟩⟩ | hrung
      · exact Or.inl ⟨hlt, hCI, Or.inl hst⟩
      · exact Or.inl ⟨hlt, hCI, Or.inr (Or.inl hrad)⟩
      · left; refine ⟨hlt, hCI, Or.inr (Or.inr ⟨m, ?_⟩)⟩
        obtain ⟨htLR, htR_lt, hveq⟩ := dX.hAX_verts_eq ⟨m.1, by omega⟩
        dsimp only at htLR htR_lt
        rw [hveq, List.mem_ofFn] at hAX
        obtain ⟨d, hd⟩ := hAX
        have hL := htLX_eq m; have hR := htRX_eq m
        refine ⟨dX.tLX ⟨m.1, by omega⟩ + d.1, by have := d.2; dsimp only [ringOf]; omega, hd, Or.inl ⟨by omega, by have := d.2; omega⟩⟩
      · left; refine ⟨hlt, hCI, Or.inr (Or.inr ⟨m, ?_⟩)⟩
        obtain ⟨htLR, htR_lt, hveq⟩ := dY.hAY_verts_eq ⟨m.1, by omega⟩
        dsimp only at htLR htR_lt
        rw [hveq, List.mem_reverse, List.mem_ofFn] at hAY
        obtain ⟨d, hd⟩ := hAY
        have hL := htLY_eq m; have hR := htRY_eq m
        refine ⟨dY.tLY ⟨m.1, by omega⟩ + d.1, by have := d.2; dsimp only [ringOf]; omega, hd, Or.inr ⟨by omega, by have := d.2; omega⟩⟩
      · exact Or.inr hrung
  obtain ⟨hA0_sp, hA0_cls⟩ := hpull_path A₀_p hA0p hA0_CI14 hA0_ne_ends
  obtain ⟨hA1_sp, hA1_cls⟩ := hpull_path A₁_p hA1p hA1_CI14 hA1_ne_ends
  have hhead : ∀ (P : Path), P.verts ≠ [] → P.verts.head? = some P.first := fun P hne => by
    unfold Path.first; cases h : P.verts with | nil => exact (hne h).elim | cons a t => rfl
  have hlast : ∀ (P : Path), P.verts ≠ [] → P.verts.getLast? = some P.last := fun P hne => by
    have hgl : ∀ (l : List ℕ) (hl : l ≠ []), l.getLast? = some (l.getLastD 0) := by
      intro l; induction l with
      | nil => intro h; exact (h rfl).elim
      | cons a t ih => intro _; cases t with | nil => rfl | cons b t' => exact ih (List.cons_ne_nil b t')
    exact hgl P.verts hne
  exact ⟨A₀_p.verts, A₁_p.verts, hA0_sp, hA1_sp, hAdisj,
    (hhead A₀_p hA0p.1).trans (congrArg some (hA0f.trans hq0_eq)),
    (hlast A₀_p hA0p.1).trans (congrArg some (hA0l.trans hq2_eq)),
    (hhead A₁_p hA1p.1).trans (congrArg some (hA1f.trans hq1_eq)),
    (hlast A₁_p hA1p.1).trans (congrArg some (hA1l.trans hq3_eq)),
    fun v hv => hv.elim (hA0_cls v) (hA1_cls v)⟩

end

end Wall

end MinorDecomp
