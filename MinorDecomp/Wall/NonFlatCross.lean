module

public import MinorDecomp.Wall.JumpElim
public import MinorDecomp.Wall.BlockSubtrans
import MinorDecomp.Wall.NonFlatRawCross
import MinorDecomp.Wall.NonFlatDetours
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import MinorDecomp.Wram.FastArithHook

namespace MinorDecomp

namespace Wall

private lemma nf_c_mono {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (a b : Fin (2 * w)) (hab : a.1 ≤ b.1) :
    D.cLo r a ≤ D.cLo r b ∧ D.cHi r a ≤ D.cHi r b := by
  by_cases he : a.1 = b.1
  · have : a = b := Fin.ext he; subst this; exact ⟨le_rfl, le_rfl⟩
  · have := D.hc_strict r (show a < b from Fin.mk_lt_mk.mpr (by omega))
    have := (D.hc_bounds r a).1; have := (D.hc_bounds r b).1; omega

private lemma nf_path_step_keep {G : Graph} {keep : Fin G.m → Bool} {P0 : Path}
    (hP0 : P0.IsPathIn G {x | x < G.n} {e | e < G.m})
    (hke : ∀ e ∈ P0.edges, ∃ h : e < G.m, keep ⟨e, h⟩ = true)
    (j : ℕ) (hj : j + 1 < P0.verts.length) :
    ∃ e : Fin G.m, keep e = true ∧ Joins (G.edge e) (P0.verts[j]'(by omega)) (P0.verts[j + 1]'hj) := by
  have hje : j < P0.edges.length := by have := hP0.2.2.1; omega
  obtain ⟨hlt, hkeep_e⟩ := hke _ (List.getElem_mem hje)
  obtain ⟨_, _, hjo⟩ := hP0.2.2.2.2 ⟨j, hje⟩
  rw [List.getD_eq_getElem P0.verts 0 (n := j) (by omega), List.getD_eq_getElem P0.verts 0 (n := j + 1) hj] at hjo
  exact ⟨⟨P0.edges[j]'hje, hlt⟩, hkeep_e, hjo⟩

private lemma nf_path_vert_class {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (radCol : Fin 5 → Fin w) {stripVerts : Set ℕ} {keep : Fin S.graph.m → Bool}
    (hkeep_spec : ∀ e : Fin S.graph.m, keep e = true →
      ((S.graph.edge e).1 ∈ stripVerts ∧ (S.graph.edge e).2 ∈ stripVerts) ∨
      (∃ m : Fin 16, e.1 ∈ (C ⟨m.1 + 1, by omega⟩).edges) ∨
      (∃ i : Fin 5, e.1 ∈ (truncX1 hs17 D (radCol i)).edges ∨ e.1 ∈ (truncY1 hs17 D (radCol i)).edges))
    (hCI15_disj_C16 : ∀ v, v ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨15, by omega⟩) (hN.avoids_center ⟨15, by omega⟩)) (C ⟨15, by omega⟩)).verts →
      v ∉ (C ⟨16, by omega⟩).verts)
    {P0 : Path} (hP0 : P0.IsPathIn S.graph {x | x < S.graph.n} {e | e < S.graph.m})
    (hlen2 : 2 ≤ P0.verts.length)
    (hCI : ∀ x ∈ P0.verts, x ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨15, by omega⟩) (hN.avoids_center ⟨15, by omega⟩)) (C ⟨15, by omega⟩)).verts)
    (hke : ∀ e ∈ P0.edges, ∃ h : e < S.graph.m, keep ⟨e, h⟩ = true)
    {v : ℕ} (hvP : v ∈ P0.verts) :
    v ∈ stripVerts ∨
    (∃ i : Fin 5, v ∈ (D.pO (radCol i)).verts) ∨
    (∃ m : Fin 15, v ∈ (C ⟨m.1 + 1, by omega⟩).verts) := by
  rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
  have hex_e : ∃ (e : Fin S.graph.m), keep e = true ∧
      (P0.verts[k]'hk = (S.graph.edge e).1 ∨ P0.verts[k]'hk = (S.graph.edge e).2) := by
    by_cases hk1 : k + 1 < P0.verts.length
    · obtain ⟨e, hkeep_e, hjo⟩ := nf_path_step_keep hP0 hke k hk1
      exact ⟨e, hkeep_e, hjo.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.2.symm)⟩
    · have hk_pos : 0 < k := by omega
      obtain ⟨e, hkeep_e, hjo⟩ := nf_path_step_keep hP0 hke (k - 1) (by omega)
      have hidx : k - 1 + 1 = k := by omega
      simp only [hidx] at hjo
      exact ⟨e, hkeep_e, hjo.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.1.symm)⟩
  obtain ⟨e, hkeep_e, hend⟩ := hex_e
  rcases hkeep_spec e hkeep_e with ⟨h1, h2⟩ | ⟨m, hm⟩ | ⟨i, hi⟩
  · exact Or.inl (hend.elim (fun h => h.symm ▸ h1) (fun h => h.symm ▸ h2))
  · right; right
    rcases List.mem_iff_getElem.mp hm with ⟨j, hj, hgj⟩
    obtain ⟨hlt', hjo'⟩ := (hN.grounded ⟨m.1 + 1, by omega⟩).1.2.2.2.2.2 ⟨j, hj⟩
    have hge : S.graph.edge e = S.graph.edge ⟨(C ⟨m.1 + 1, by omega⟩).edges[j]'hj, hlt'⟩ := by
      congr 1; exact Fin.ext hgj.symm
    rw [hge] at hend
    have hlen := (hN.grounded ⟨m.1 + 1, by omega⟩).1.2.1
    have hpos := (hN.grounded ⟨m.1 + 1, by omega⟩).1.1
    have hv1 : (C ⟨m.1 + 1, by omega⟩).verts.getD j 0 ∈ (C ⟨m.1 + 1, by omega⟩).verts := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hv2 : (C ⟨m.1 + 1, by omega⟩).verts.getD ((j + 1) % (C ⟨m.1 + 1, by omega⟩).verts.length) 0 ∈
        (C ⟨m.1 + 1, by omega⟩).verts := by
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]; exact List.getElem_mem _
    have hvCm : P0.verts[k]'hk ∈ (C ⟨m.1 + 1, by omega⟩).verts := by
      rcases hend with h | h <;> rcases hjo' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact (h.trans ha) ▸ hv1
      · exact (h.trans ha) ▸ hv2
      · exact (h.trans hb) ▸ hv2
      · exact (h.trans hb) ▸ hv1
    have hm15 : m.1 < 15 := by
      by_contra hge15
      have hm_eq : m.1 = 15 := by have := m.2; omega
      have hfeq : (⟨m.1 + 1, by omega⟩ : Fin s) = ⟨16, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfeq] at hvCm
      exact hCI15_disj_C16 _ (hCI _ (List.getElem_mem hk)) hvCm
    exact ⟨⟨m.1, hm15⟩, hvCm⟩
  · right; left; refine ⟨i, ?_⟩
    have hfromP : ∀ {Q0 : Path}, Q0.IsPathIn S.graph {x | x < S.graph.n} {e | e < S.graph.m} →
        e.1 ∈ Q0.edges → P0.verts[k]'hk ∈ Q0.verts := by
      intro Q0 hQ0 he0
      rcases List.mem_iff_getElem.mp he0 with ⟨j, hj, hgj⟩
      obtain ⟨hlt', _, hjo'⟩ := hQ0.2.2.2.2 ⟨j, hj⟩
      have hge : S.graph.edge e = S.graph.edge ⟨Q0.edges[j]'hj, hlt'⟩ := by congr 1; exact Fin.ext hgj.symm
      rw [hge] at hend
      have hlen := hQ0.2.2.1
      have hv1 : Q0.verts.getD j 0 ∈ Q0.verts := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hv2 : Q0.verts.getD (j + 1) 0 ∈ Q0.verts := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      rcases hend with h | h <;> rcases hjo' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact (h.trans ha) ▸ hv1
      · exact (h.trans ha) ▸ hv2
      · exact (h.trans hb) ▸ hv2
      · exact (h.trans hb) ▸ hv1
    rcases hi with hX | hY
    · rcases (pathSlice_verts_mem _ _ _).mp (hfromP (truncX1_props hs17 D (radCol i)).1 hX) with ⟨_, _, _, hj, heq⟩
      exact heq ▸ List.getElem_mem hj
    · rcases (pathSlice_verts_mem _ _ _).mp (List.mem_reverse.mp (hfromP (truncY1_props hs17 D (radCol i)).1 hY)) with
        ⟨_, _, _, hj, heq⟩
      exact heq ▸ List.getElem_mem hj

private lemma nf_col_not_open {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (colL0 colR0 col : Fin w) (hlo : colL0.1 ≤ col.1) (hhi : col.1 ≤ colR0.1)
    {v : ℕ} (hv : v ∈ (D.pO col).verts) :
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    (¬ ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
      (t < D.cLo r ⟨colL0.1, by omega⟩ ∨ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < t)) ∧
    (¬ ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
      D.cHi r ⟨colR0.1, by omega⟩ < t ∧ t < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩) := by
  have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup :=
    List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hcm := nf_c_mono D r
  have hcol_lt : col.1 < w := col.2
  have hL_lt : colL0.1 < w := colL0.2
  have hR_lt : colR0.1 < w := colR0.2
  constructor
  · rintro ⟨t, ht, rfl, hts⟩
    have hvC : ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ (C r).verts :=
      (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, heq⟩
    rcases (D.hxy_mem_C col r k hk).mp (heq ▸ hvC) with hX | hY
    · obtain ⟨t', ht1', ht2', _, heqt⟩ := (D.hc_mem_X r col _).mp ⟨k, hX.1, hX.2, hk, heq⟩
      have := (hnd.getElem_inj_iff).mp heqt
      have h1 := (hcm ⟨colL0.1, by omega⟩ ⟨col.1, by omega⟩ hlo).1
      have h2 := D.hc_strict r (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      have := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
    · obtain ⟨t', ht1', ht2', _, heqt⟩ := (D.hc_mem_Y r col _).mp ⟨k, hY.1, hY.2, hk, heq⟩
      have := (hnd.getElem_inj_iff).mp heqt
      have h1 := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - col.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      have h2 := (hcm ⟨2 * w - 1 - col.1, by omega⟩ ⟨2 * w - 1 - colL0.1, by omega⟩ (by dsimp only; omega)).2
      have := (D.hc_bounds r ⟨colL0.1, by omega⟩).1; omega
  · rintro ⟨t, ht, rfl, ht1, ht2⟩
    have hvC : ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ (C r).verts :=
      (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, heq⟩
    rcases (D.hxy_mem_C col r k hk).mp (heq ▸ hvC) with hX | hY
    · obtain ⟨t', _, ht2', _, heqt⟩ := (D.hc_mem_X r col _).mp ⟨k, hX.1, hX.2, hk, heq⟩
      have := (hnd.getElem_inj_iff).mp heqt
      have := (hcm ⟨col.1, by omega⟩ ⟨colR0.1, by omega⟩ hhi).2; omega
    · obtain ⟨t', ht1', _, _, heqt⟩ := (D.hc_mem_Y r col _).mp ⟨k, hY.1, hY.2, hk, heq⟩
      have := (hnd.getElem_inj_iff).mp heqt
      have := (hcm ⟨2 * w - 1 - colR0.1, by omega⟩ ⟨2 * w - 1 - col.1, by omega⟩ (by dsimp only; omega)).1; omega

private lemma nf_detL_not_openR {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (colL colL0 colR0 : Fin w) (hLL0 : colL.1 < colL0.1) (hL0R0 : colL0.1 < colR0.1)
    {x : ℕ}
    (hxL : x ∈ (D.pO colL).verts ∨
      ∃ (t' : ℕ) (ht' : t' < ((D.ringCyc r).verts.rotate (D.rot r)).length),
        ((D.ringCyc r).verts.rotate (D.rot r))[t']'ht' = x ∧
        ((D.cLo r ⟨colL.1, by have := colL.2; omega⟩ ≤ t' ∧ t' ≤ D.cLo r ⟨colL0.1, by have := colL0.2; omega⟩) ∨
         (D.cHi r ⟨2 * w - 1 - colL0.1, by have := colL0.2; omega⟩ ≤ t' ∧ t' ≤ D.cHi r ⟨2 * w - 1 - colL.1, by have := colL.2; omega⟩))) :
    ¬ ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
        ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = x ∧
        D.cHi r ⟨colR0.1, by have := colR0.2; omega⟩ < t ∧ t < D.cLo r ⟨2 * w - 1 - colR0.1, by have := colR0.2; omega⟩ := by
  have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup :=
    List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hR_lt : colR0.1 < w := colR0.2
  rintro ⟨t, ht, rfl, ht1, ht2⟩
  have hxC : ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ (C r).verts :=
    (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  rcases hxL with hxPL | ⟨t', _, heqt, htr⟩
  · rcases List.mem_iff_getElem.mp hxPL with ⟨j, hj, heqj⟩
    rcases (D.hxy_mem_C colL r j hj).mp (heqj ▸ hxC) with hX | hY
    · obtain ⟨t', _, ht2', _, heqt⟩ := (D.hc_mem_X r colL _).mp ⟨j, hX.1, hX.2, hj, heqj⟩
      have := (hnd.getElem_inj_iff).mp heqt
      have := D.hc_strict r (show (⟨colL.1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      have := (D.hc_bounds r ⟨colR0.1, by omega⟩).1; omega
    · obtain ⟨t', ht1', _, _, heqt⟩ := (D.hc_mem_Y r colL _).mp ⟨j, hY.1, hY.2, hj, heqj⟩
      have := (hnd.getElem_inj_iff).mp heqt
      have := D.hc_strict r (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      have := (D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩).1; omega
  · have := (hnd.getElem_inj_iff).mp heqt
    have h1 := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    have h2 := D.hc_strict r (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    have := (D.hc_bounds r ⟨colL0.1, by omega⟩).1; have := (D.hc_bounds r ⟨colR0.1, by omega⟩).1
    have := (D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩).1; have := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1
    omega

/-- Abstract 15-stage rerouting of two disjoint simple paths `(A₀, A₁)` off 15 pairs of open arcs
`(OpenArcL m, OpenArcR m)` using disjoint detour paths `(DetL m, DetR m)`. -/
private lemma nf_reroute_15_stages {adj : SimpleGraph ℕ} {A₀ A₁ : List ℕ}
    (hA0p : IsSimplePath adj A₀) (hA1p : IsSimplePath adj A₁) (hAdisj : ∀ x ∈ A₀, x ∉ A₁)
    (OpenArcL OpenArcR : Fin 15 → Set ℕ) (uL vL uR vR : Fin 15 → ℕ)
    (DetL DetR : Fin 15 → List ℕ)
    (hDetL_sp : ∀ mk, IsSimplePath adj (DetL mk) ∧ (DetL mk).head? = some (uL mk) ∧ (DetL mk).getLast? = some (vL mk))
    (hDetR_sp : ∀ mk, IsSimplePath adj (DetR mk) ∧ (DetR mk).head? = some (uR mk) ∧ (DetR mk).getLast? = some (vR mk))
    (huvL : ∀ mk, uL mk ≠ vL mk) (huL_nb : ∀ mk, uL mk ∉ OpenArcL mk) (hvL_nb : ∀ mk, vL mk ∉ OpenArcL mk)
    (huvR : ∀ mk, uR mk ≠ vR mk) (huR_nb : ∀ mk, uR mk ∉ OpenArcR mk) (hvR_nb : ∀ mk, vR mk ∉ OpenArcR mk)
    (hendsL : ∀ mk,
      (∀ x, A₀.head? = some x → x ∉ OpenArcL mk) ∧ (∀ x, A₀.getLast? = some x → x ∉ OpenArcL mk) ∧
      (∀ x, A₁.head? = some x → x ∉ OpenArcL mk) ∧ (∀ x, A₁.getLast? = some x → x ∉ OpenArcL mk))
    (hendsR : ∀ mk,
      (∀ x, A₀.head? = some x → x ∉ OpenArcR mk) ∧ (∀ x, A₀.getLast? = some x → x ∉ OpenArcR mk) ∧
      (∀ x, A₁.head? = some x → x ∉ OpenArcR mk) ∧ (∀ x, A₁.getLast? = some x → x ∉ OpenArcR mk))
    (hA_isoL : ∀ (mk : Fin 15) {P : List ℕ}, (P = A₀ ∨ P = A₁) → ∀ j (hj : j + 1 < P.length),
      (P[j]'(by omega) ∈ OpenArcL mk → P[j + 1]'hj ∉ OpenArcL mk → P[j + 1]'hj = uL mk ∨ P[j + 1]'hj = vL mk) ∧
      (P[j]'(by omega) ∉ OpenArcL mk → P[j + 1]'hj ∈ OpenArcL mk → P[j]'(by omega) = uL mk ∨ P[j]'(by omega) = vL mk))
    (hA_isoR : ∀ (mk : Fin 15) {P : List ℕ}, (P = A₀ ∨ P = A₁) → ∀ j (hj : j + 1 < P.length),
      (P[j]'(by omega) ∈ OpenArcR mk → P[j + 1]'hj ∉ OpenArcR mk → P[j + 1]'hj = uR mk ∨ P[j + 1]'hj = vR mk) ∧
      (P[j]'(by omega) ∉ OpenArcR mk → P[j + 1]'hj ∈ OpenArcR mk → P[j]'(by omega) = uR mk ∨ P[j]'(by omega) = vR mk))
    (hDet_old_not_OpenL : ∀ m mk : Fin 15, m.1 < mk.1 → ∀ x, (x ∈ DetL m ∨ x ∈ DetR m) → x ∉ OpenArcL mk)
    (hDet_old_not_OpenR : ∀ m mk : Fin 15, m.1 < mk.1 → ∀ x, (x ∈ DetL m ∨ x ∈ DetR m) → x ∉ OpenArcR mk)
    (hDetL_not_OpenR : ∀ mk : Fin 15, ∀ x ∈ DetL mk, x ∉ OpenArcR mk)
    (hDetL_in_A : ∀ mk : Fin 15, ∀ x ∈ pathInner (DetL mk), (x ∈ A₀ ∨ x ∈ A₁) →
      (∀ m : Fin 15, m.1 < mk.1 → x ∉ OpenArcL m ∧ x ∉ OpenArcR m) → x ∈ OpenArcL mk)
    (hDetR_in_A : ∀ mk : Fin 15, ∀ x ∈ pathInner (DetR mk), (x ∈ A₀ ∨ x ∈ A₁) →
      (∀ m : Fin 15, m.1 < mk.1 → x ∉ OpenArcL m ∧ x ∉ OpenArcR m) → x ∈ OpenArcR mk)
    (hDetL_disj_DetL : ∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ x ∈ DetL m₁, x ∉ DetL m₂)
    (hDetR_disj_DetR : ∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ x ∈ DetR m₁, x ∉ DetR m₂)
    (hDetL_disj_DetR : ∀ m₁ m₂ : Fin 15, ∀ x ∈ DetL m₁, x ∉ DetR m₂) :
    ∃ X1 X2 : List ℕ,
      IsSimplePath adj X1 ∧ IsSimplePath adj X2 ∧ (∀ x ∈ X1, x ∉ X2) ∧
      X1.head? = A₀.head? ∧ X1.getLast? = A₀.getLast? ∧
      X2.head? = A₁.head? ∧ X2.getLast? = A₁.getLast? ∧
      (∀ x ∈ X1, (x ∈ A₀ ∧ ∀ m : Fin 15, x ∉ OpenArcL m ∧ x ∉ OpenArcR m) ∨
        ∃ m : Fin 15, x ∈ DetL m ∨ x ∈ DetR m) ∧
      (∀ x ∈ X2, (x ∈ A₁ ∧ ∀ m : Fin 15, x ∉ OpenArcL m ∧ x ∉ OpenArcR m) ∨
        ∃ m : Fin 15, x ∈ DetL m ∨ x ∈ DetR m) := by
  have hind : ∀ k : ℕ, k ≤ 15 →
      ∃ B₀ B₁ : List ℕ,
        IsSimplePath adj B₀ ∧ IsSimplePath adj B₁ ∧ (∀ x ∈ B₀, x ∉ B₁) ∧
        B₀.head? = A₀.head? ∧ B₀.getLast? = A₀.getLast? ∧
        B₁.head? = A₁.head? ∧ B₁.getLast? = A₁.getLast? ∧
        (∀ x ∈ B₀, (x ∈ A₀ ∧ ∀ m : Fin 15, m.1 < k → x ∉ OpenArcL m ∧ x ∉ OpenArcR m) ∨
          ∃ m : Fin 15, m.1 < k ∧ (x ∈ DetL m ∨ x ∈ DetR m)) ∧
        (∀ x ∈ B₁, (x ∈ A₁ ∧ ∀ m : Fin 15, m.1 < k → x ∉ OpenArcL m ∧ x ∉ OpenArcR m) ∨
          ∃ m : Fin 15, m.1 < k ∧ (x ∈ DetL m ∨ x ∈ DetR m)) ∧
        (∀ i (hi : i + 1 < B₀.length),
          (∃ m : Fin 15, m.1 < k ∧ ((B₀[i]'(by omega) ∈ DetL m ∧ B₀[i + 1]'hi ∈ DetL m) ∨ (B₀[i]'(by omega) ∈ DetR m ∧ B₀[i + 1]'hi ∈ DetR m))) ∨
          ∃ (j : ℕ) (hj : j + 1 < A₀.length), B₀[i]'(by omega) = A₀[j]'(by omega) ∧ B₀[i + 1]'hi = A₀[j + 1]'hj) ∧
        (∀ i (hi : i + 1 < B₁.length),
          (∃ m : Fin 15, m.1 < k ∧ ((B₁[i]'(by omega) ∈ DetL m ∧ B₁[i + 1]'hi ∈ DetL m) ∨ (B₁[i]'(by omega) ∈ DetR m ∧ B₁[i + 1]'hi ∈ DetR m))) ∨
          ∃ (j : ℕ) (hj : j + 1 < A₁.length), B₁[i]'(by omega) = A₁[j]'(by omega) ∧ B₁[i + 1]'hi = A₁[j + 1]'hj) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨A₀, A₁, hA0p, hA1p, hAdisj, rfl, rfl, rfl, rfl,
        fun x hx => Or.inl ⟨hx, fun m hm => (Nat.not_lt_zero _ hm).elim⟩,
        fun x hx => Or.inl ⟨hx, fun m hm => (Nat.not_lt_zero _ hm).elim⟩,
        fun i hi => Or.inr ⟨i, hi, rfl, rfl⟩, fun i hi => Or.inr ⟨i, hi, rfl, rfl⟩⟩
    | succ k ih =>
      intro hk15
      obtain ⟨B₀, B₁, hB0p, hB1p, hBdisj, hB0h, hB0t, hB1h, hB1t, hB0m, hB1m, hB0st, hB1st⟩ := ih (by omega)
      let mk : Fin 15 := ⟨k, by omega⟩
      have hDetL_in_one : ∀ {B P : List ℕ}, (P = A₀ ∨ P = A₁) →
          (∀ x ∈ B, (x ∈ P ∧ ∀ m : Fin 15, m.1 < k → x ∉ OpenArcL m ∧ x ∉ OpenArcR m) ∨
            ∃ m : Fin 15, m.1 < k ∧ (x ∈ DetL m ∨ x ∈ DetR m)) →
          ∀ x ∈ pathInner (DetL mk), x ∈ B → x ∈ OpenArcL mk := by
        intro B P hP hBm x hx hxB
        rcases hBm x hxB with ⟨hxP, hno⟩ | ⟨m, hm, hL | hR'⟩
        · exact hDetL_in_A mk x hx (hP.elim (fun h => Or.inl (h ▸ hxP)) (fun h => Or.inr (h ▸ hxP))) hno
        · exact (hDetL_disj_DetL mk m (fun h => by have := congrArg Fin.val h; dsimp only [mk] at this; omega) x
            (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)) hL).elim
        · exact (hDetL_disj_DetR mk m x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)) hR').elim
      have hB_isoL : ∀ {B P : List ℕ}, (P = A₀ ∨ P = A₁) →
          (∀ i (hi : i + 1 < B.length),
            (∃ m : Fin 15, m.1 < k ∧ ((B[i]'(by omega) ∈ DetL m ∧ B[i + 1]'hi ∈ DetL m) ∨ (B[i]'(by omega) ∈ DetR m ∧ B[i + 1]'hi ∈ DetR m))) ∨
            ∃ (j : ℕ) (hj : j + 1 < P.length), B[i]'(by omega) = P[j]'(by omega) ∧ B[i + 1]'hi = P[j + 1]'hj) →
          ∀ i (hi : i + 1 < B.length),
            (B[i]'(by omega) ∈ OpenArcL mk → B[i + 1]'hi ∉ OpenArcL mk → B[i + 1]'hi = uL mk ∨ B[i + 1]'hi = vL mk) ∧
            (B[i]'(by omega) ∉ OpenArcL mk → B[i + 1]'hi ∈ OpenArcL mk → B[i]'(by omega) = uL mk ∨ B[i]'(by omega) = vL mk) := by
        intro B P hP hBst i hi
        constructor
        · intro hx hy
          rcases hBst i hi with ⟨m, hm, ⟨hxD, _⟩ | ⟨hxD, _⟩⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDet_old_not_OpenL m mk hm _ (Or.inl hxD) hx).elim
          · exact (hDet_old_not_OpenL m mk hm _ (Or.inr hxD) hx).elim
          · rw [h2]; exact (hA_isoL mk hP j hj).1 (h1 ▸ hx) (h2 ▸ hy)
        · intro hx hy
          rcases hBst i hi with ⟨m, hm, ⟨_, hyD⟩ | ⟨_, hyD⟩⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDet_old_not_OpenL m mk hm _ (Or.inl hyD) hy).elim
          · exact (hDet_old_not_OpenL m mk hm _ (Or.inr hyD) hy).elim
          · rw [h1]; exact (hA_isoL mk hP j hj).2 (h1 ▸ hx) (h2 ▸ hy)
      obtain ⟨C₀, C₁, hC0p, hC1p, hCdisj, hC0h, hC0t, hC1h, hC1t, hC0m, hC1m, hC0st, hC1st⟩ :=
        reroute_one_bad_arc hB0p hB1p hBdisj (hDetL_sp mk).1 (hDetL_sp mk).2.1 (hDetL_sp mk).2.2
          (huvL mk) (huL_nb mk) (hvL_nb mk)
          ⟨fun x hx => (hendsL mk).1 x (hB0h.symm.trans hx), fun x hx => (hendsL mk).2.1 x (hB0t.symm.trans hx)⟩
          ⟨fun x hx => (hendsL mk).2.2.1 x (hB1h.symm.trans hx), fun x hx => (hendsL mk).2.2.2 x (hB1t.symm.trans hx)⟩
          (hB_isoL (Or.inl rfl) hB0st) (hB_isoL (Or.inr rfl) hB1st)
          (fun x hx => ⟨hDetL_in_one (Or.inl rfl) hB0m x hx, hDetL_in_one (Or.inr rfl) hB1m x hx⟩)
      have hDetR_in_one : ∀ {C B P : List ℕ}, (P = A₀ ∨ P = A₁) →
          (∀ x ∈ C, (x ∈ B ∧ x ∉ OpenArcL mk) ∨ x ∈ DetL mk) →
          (∀ x ∈ B, (x ∈ P ∧ ∀ m : Fin 15, m.1 < k → x ∉ OpenArcL m ∧ x ∉ OpenArcR m) ∨
            ∃ m : Fin 15, m.1 < k ∧ (x ∈ DetL m ∨ x ∈ DetR m)) →
          ∀ x ∈ pathInner (DetR mk), x ∈ C → x ∈ OpenArcR mk := by
        intro C B P hP hCm hBm x hx hxC
        rcases hCm x hxC with ⟨hxB, _⟩ | hxDL
        · rcases hBm x hxB with ⟨hxP, hno⟩ | ⟨m, hm, hL | hR'⟩
          · exact hDetR_in_A mk x hx (hP.elim (fun h => Or.inl (h ▸ hxP)) (fun h => Or.inr (h ▸ hxP))) hno
          · exact (hDetL_disj_DetR m mk x hL (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))).elim
          · exact (hDetR_disj_DetR mk m (fun h => by have := congrArg Fin.val h; dsimp only [mk] at this; omega) x
              (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)) hR').elim
        · exact (hDetL_disj_DetR mk mk x hxDL (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))).elim
      have hC_isoR : ∀ {C B P : List ℕ}, (P = A₀ ∨ P = A₁) →
          (∀ i (hi : i + 1 < C.length),
            (C[i]'(by omega) ∈ DetL mk ∧ C[i + 1]'hi ∈ DetL mk) ∨
            ∃ (j : ℕ) (hj : j + 1 < B.length), C[i]'(by omega) = B[j]'(by omega) ∧ C[i + 1]'hi = B[j + 1]'hj) →
          (∀ i (hi : i + 1 < B.length),
            (∃ m : Fin 15, m.1 < k ∧ ((B[i]'(by omega) ∈ DetL m ∧ B[i + 1]'hi ∈ DetL m) ∨ (B[i]'(by omega) ∈ DetR m ∧ B[i + 1]'hi ∈ DetR m))) ∨
            ∃ (j : ℕ) (hj : j + 1 < P.length), B[i]'(by omega) = P[j]'(by omega) ∧ B[i + 1]'hi = P[j + 1]'hj) →
          ∀ i (hi : i + 1 < C.length),
            (C[i]'(by omega) ∈ OpenArcR mk → C[i + 1]'hi ∉ OpenArcR mk → C[i + 1]'hi = uR mk ∨ C[i + 1]'hi = vR mk) ∧
            (C[i]'(by omega) ∉ OpenArcR mk → C[i + 1]'hi ∈ OpenArcR mk → C[i]'(by omega) = uR mk ∨ C[i]'(by omega) = vR mk) := by
        intro C B P hP hCst hBst i hi
        constructor
        · intro hx hy
          rcases hCst i hi with ⟨hxDL, _⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDetL_not_OpenR mk _ hxDL hx).elim
          · rcases hBst j hj with ⟨m, hm, ⟨hxD, _⟩ | ⟨hxD, _⟩⟩ | ⟨j', hj', h3, h4⟩
            · exact (hDet_old_not_OpenR m mk hm _ (Or.inl (h1 ▸ hxD)) hx).elim
            · exact (hDet_old_not_OpenR m mk hm _ (Or.inr (h1 ▸ hxD)) hx).elim
            · rw [h2, h4]; exact (hA_isoR mk hP j' hj').1 (h3 ▸ h1 ▸ hx) (h4 ▸ h2 ▸ hy)
        · intro hx hy
          rcases hCst i hi with ⟨_, hyDL⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDetL_not_OpenR mk _ hyDL hy).elim
          · rcases hBst j hj with ⟨m, hm, ⟨_, hyD⟩ | ⟨_, hyD⟩⟩ | ⟨j', hj', h3, h4⟩
            · exact (hDet_old_not_OpenR m mk hm _ (Or.inl (h2 ▸ hyD)) hy).elim
            · exact (hDet_old_not_OpenR m mk hm _ (Or.inr (h2 ▸ hyD)) hy).elim
            · rw [h1, h3]; exact (hA_isoR mk hP j' hj').2 (h3 ▸ h1 ▸ hx) (h4 ▸ h2 ▸ hy)
      obtain ⟨D₀, D₁, hD0p, hD1p, hDdisj, hD0h, hD0t, hD1h, hD1t, hD0m, hD1m, hD0st, hD1st⟩ :=
        reroute_one_bad_arc hC0p hC1p hCdisj (hDetR_sp mk).1 (hDetR_sp mk).2.1 (hDetR_sp mk).2.2
          (huvR mk) (huR_nb mk) (hvR_nb mk)
          ⟨fun x hx => (hendsR mk).1 x (hB0h.symm.trans (hC0h.symm.trans hx)),
           fun x hx => (hendsR mk).2.1 x (hB0t.symm.trans (hC0t.symm.trans hx))⟩
          ⟨fun x hx => (hendsR mk).2.2.1 x (hB1h.symm.trans (hC1h.symm.trans hx)),
           fun x hx => (hendsR mk).2.2.2 x (hB1t.symm.trans (hC1t.symm.trans hx))⟩
          (hC_isoR (Or.inl rfl) hC0st hB0st) (hC_isoR (Or.inr rfl) hC1st hB1st)
          (fun x hx => ⟨hDetR_in_one (Or.inl rfl) hC0m hB0m x hx, hDetR_in_one (Or.inr rfl) hC1m hB1m x hx⟩)
      have hcomb_m : ∀ {D C B P : List ℕ},
          (∀ x ∈ D, (x ∈ C ∧ x ∉ OpenArcR mk) ∨ x ∈ DetR mk) →
          (∀ x ∈ C, (x ∈ B ∧ x ∉ OpenArcL mk) ∨ x ∈ DetL mk) →
          (∀ x ∈ B, (x ∈ P ∧ ∀ m : Fin 15, m.1 < k → x ∉ OpenArcL m ∧ x ∉ OpenArcR m) ∨
            ∃ m : Fin 15, m.1 < k ∧ (x ∈ DetL m ∨ x ∈ DetR m)) →
          ∀ x ∈ D, (x ∈ P ∧ ∀ m : Fin 15, m.1 < k + 1 → x ∉ OpenArcL m ∧ x ∉ OpenArcR m) ∨
            ∃ m : Fin 15, m.1 < k + 1 ∧ (x ∈ DetL m ∨ x ∈ DetR m) := by
        intro D C B P hDm hCm hBm x hx
        rcases hDm x hx with ⟨hxC, hx_noR⟩ | hxDR
        · rcases hCm x hxC with ⟨hxB, hx_noL⟩ | hxDL
          · rcases hBm x hxB with ⟨hxP, hno_old⟩ | ⟨m, hm, hDm'⟩
            · left; refine ⟨hxP, fun m hm => ?_⟩
              by_cases he : m.1 = k
              · have : m = mk := Fin.ext he; exact this ▸ ⟨hx_noL, hx_noR⟩
              · exact hno_old m (by omega)
            · right; exact ⟨m, by omega, hDm'⟩
          · right; exact ⟨mk, by dsimp only [mk]; omega, Or.inl hxDL⟩
        · right; exact ⟨mk, by dsimp only [mk]; omega, Or.inr hxDR⟩
      have hcomb_st : ∀ {D C B P : List ℕ},
          (∀ i (hi : i + 1 < D.length),
            (D[i]'(by omega) ∈ DetR mk ∧ D[i + 1]'hi ∈ DetR mk) ∨
            ∃ (j : ℕ) (hj : j + 1 < C.length), D[i]'(by omega) = C[j]'(by omega) ∧ D[i + 1]'hi = C[j + 1]'hj) →
          (∀ i (hi : i + 1 < C.length),
            (C[i]'(by omega) ∈ DetL mk ∧ C[i + 1]'hi ∈ DetL mk) ∨
            ∃ (j : ℕ) (hj : j + 1 < B.length), C[i]'(by omega) = B[j]'(by omega) ∧ C[i + 1]'hi = B[j + 1]'hj) →
          (∀ i (hi : i + 1 < B.length),
            (∃ m : Fin 15, m.1 < k ∧ ((B[i]'(by omega) ∈ DetL m ∧ B[i + 1]'hi ∈ DetL m) ∨ (B[i]'(by omega) ∈ DetR m ∧ B[i + 1]'hi ∈ DetR m))) ∨
            ∃ (j : ℕ) (hj : j + 1 < P.length), B[i]'(by omega) = P[j]'(by omega) ∧ B[i + 1]'hi = P[j + 1]'hj) →
          ∀ i (hi : i + 1 < D.length),
            (∃ m : Fin 15, m.1 < k + 1 ∧ ((D[i]'(by omega) ∈ DetL m ∧ D[i + 1]'hi ∈ DetL m) ∨ (D[i]'(by omega) ∈ DetR m ∧ D[i + 1]'hi ∈ DetR m))) ∨
            ∃ (j : ℕ) (hj : j + 1 < P.length), D[i]'(by omega) = P[j]'(by omega) ∧ D[i + 1]'hi = P[j + 1]'hj := by
        intro D C B P hDst hCst hBst i hi
        rcases hDst i hi with ⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩
        · left; exact ⟨mk, by dsimp only [mk]; omega, Or.inr ⟨h1, h2⟩⟩
        · rcases hCst j hj with ⟨h3, h4⟩ | ⟨j', hj', h3, h4⟩
          · left; exact ⟨mk, by dsimp only [mk]; omega, Or.inl ⟨h1.symm ▸ h3, h2.symm ▸ h4⟩⟩
          · rcases hBst j' hj' with ⟨m, hm, hDm'⟩ | ⟨j'', hj'', h5, h6⟩
            · left; exact ⟨m, by omega, hDm'.elim
                (fun ⟨a, b⟩ => Or.inl ⟨h1.symm ▸ (h3.symm ▸ a), h2.symm ▸ (h4.symm ▸ b)⟩)
                (fun ⟨a, b⟩ => Or.inr ⟨h1.symm ▸ (h3.symm ▸ a), h2.symm ▸ (h4.symm ▸ b)⟩)⟩
            · right; exact ⟨j'', hj'', h1.trans (h3.trans h5), h2.trans (h4.trans h6)⟩
      exact ⟨D₀, D₁, hD0p, hD1p, hDdisj,
        hD0h.trans (hC0h.trans hB0h), hD0t.trans (hC0t.trans hB0t),
        hD1h.trans (hC1h.trans hB1h), hD1t.trans (hC1t.trans hB1t),
        hcomb_m hD0m hC0m hB0m, hcomb_m hD1m hC1m hB1m,
        hcomb_st hD0st hC0st hB0st, hcomb_st hD1st hC1st hB1st⟩
  obtain ⟨X1, X2, hX1p, hX2p, hXdisj, hX1h, hX1t, hX2h, hX2t, hX1m, hX2m, _, _⟩ := hind 15 le_rfl
  exact ⟨X1, X2, hX1p, hX2p, hXdisj, hX1h, hX1t, hX2h, hX2t,
    fun x hx => (hX1m x hx).elim (fun ⟨hA, hno⟩ => Or.inl ⟨hA, fun m => hno m m.2⟩) (fun ⟨m, _, hD⟩ => Or.inr ⟨m, hD⟩),
    fun x hx => (hX2m x hx).elim (fun ⟨hA, hno⟩ => Or.inl ⟨hA, fun m => hno m m.2⟩) (fun ⟨m, _, hD⟩ => Or.inr ⟨m, hD⟩)⟩

public section

/-- **Case 2 of `[GSW, Lemma 7.1]`:**
If a clean block `[sk .. sk + w' + 39]` avoiding `𝒴` (`L = sk + 20`, `Rf = sk + 20 + w' - 1`,
`w' ≥ 2`, `17 ≤ s`) has its inner subtransaction `Q` **isolated** and **not flat** in
`SZ := deleteVertsSociety S Z`, then there exist two vertex-disjoint simple paths `X1, X2 ⊆ CI_{15}`
linking `(pO (L - 3))[xLo 15] ↔ (pO (Rf + 2))[yHi 15]` and
`(pO (Rf + 2))[xLo 15] ↔ (pO (L - 3))[yHi 15]` whose vertices all lie in
`(stripSubgraph SZ Q XQ YQ).verts`, on `D.pO col` (`sk + 2 ≤ col ≤ Rf + 17`), or on the
`[sk + 2 .. Rf + 17]` sub-arcs of `C 1 .. C 15`. -/
theorem OrthTransData.non_flat_isolated_block_cross {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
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
    (hQ_planar : IsPlanarWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hnotFlat : ¬ IsFlatTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)) :
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    let colL0 : Fin w := ⟨sk + 17, by omega⟩
    let colR0 : Fin w := ⟨sk + 20 + w' + 1, by omega⟩
    let SZ := deleteVertsSociety S Z
    let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    ∃ X1 X2 : List ℕ,
      IsSimplePath S.graph.adj X1 ∧ (∀ v ∈ X1, v < S.graph.n) ∧ (∀ v ∈ X1, v ∈ CI15.verts) ∧
      IsSimplePath S.graph.adj X2 ∧ (∀ v ∈ X2, v < S.graph.n) ∧ (∀ v ∈ X2, v ∈ CI15.verts) ∧
      (∀ v ∈ X1, v ∉ X2) ∧
      X1.head? = some ((D.pO colL0).verts[D.xLo colL0 r15]'(by have := D.hxy_ord colL0 r15; omega)) ∧
      X1.getLast? = some ((D.pO colR0).verts[D.yHi colR0 r15]'(D.hxy_ord colR0 r15).2.2.2.2) ∧
      X2.head? = some ((D.pO colR0).verts[D.xLo colR0 r15]'(by have := D.hxy_ord colR0 r15; omega)) ∧
      X2.getLast? = some ((D.pO colL0).verts[D.yHi colL0 r15]'(D.hxy_ord colL0 r15).2.2.2.2) ∧
      (∀ v, (v ∈ X1 ∨ v ∈ X2) →
        v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
        (∃ col : Fin w, sk + 2 ≤ col.1 ∧ col.1 ≤ sk + w' + 36 ∧ v ∈ (D.pO col).verts) ∨
        (∃ (m : Fin 15),
          let r : Fin s := ⟨m.1 + 1, by omega⟩
          ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
            ((D.cLo r ⟨sk + 2, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨sk + w' + 36, by omega⟩) ∨
             (D.cLo r ⟨2 * w - 1 - (sk + w' + 36), by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - (sk + 2), by omega⟩)))) := by
  classical
  intro r15 CI15 colL0 colR0 SZ XQ YQ
  have hSZ_valid : SZ.IsValid := deleteVertsSociety_isValid hS Z
  let radCol : Fin 5 → Fin w := fun i => match i.1 with
    | 0 => colL0
    | 1 => ⟨sk + 18, by omega⟩
    | 2 => ⟨sk + 19, by omega⟩
    | 3 => ⟨sk + 20 + w', by omega⟩
    | _ => colR0
  have hradCol_inj : Function.Injective radCol := by
    intro a b hab
    have hval := congrArg Fin.val hab
    fin_cases a <;> fin_cases b <;> simp [radCol, colL0, colR0] at hval ⊢ <;> omega
  have hradCol_bounds : ∀ i : Fin 5, colL0.1 ≤ (radCol i).1 ∧ (radCol i).1 ≤ colR0.1 := by
    intro i; fin_cases i <;> simp [radCol, colL0, colR0] <;> omega
  let keep : Fin S.graph.m → Bool := fun j =>
    decide (
      (∃ idx : Fin SZ.graph.m, idx.1 ∈ (stripSubgraph SZ Q XQ YQ).edges ∧ S.graph.edge j = SZ.graph.edge idx) ∨
      (∃ m : Fin 16, j.1 ∈ (C ⟨m.1 + 1, by omega⟩).edges) ∨
      (∃ i : Fin 5, j.1 ∈ (truncX1 hs17 D (radCol i)).edges ∨ j.1 ∈ (truncY1 hs17 D (radCol i)).edges))
  obtain ⟨A₀, A₁, hA0p, hA1p, hAdisj, hA0CI, hA1CI, hA0e, hA1e, hA0f, hA0l, hA1f, hA1l⟩ :=
    nonFlat_raw_cross hS hCyl hs17 hP D hw' hsk_hi hQ_planar hnotFlat radCol rfl rfl hradCol_inj keep
      (fun j h => by simp only [keep, decide_eq_true_eq]; exact Or.inl h)
      (fun m j h => by simp only [keep, decide_eq_true_eq]; exact Or.inr (Or.inl ⟨m, h⟩))
      (fun i j h => by simp only [keep, decide_eq_true_eq]; exact Or.inr (Or.inr ⟨i, h⟩))
  let ringOf (m : Fin 15) : Fin s := ⟨m.1 + 1, by omega⟩
  let colL (m : Fin 15) : Fin w := ⟨sk + 16 - m.1, by omega⟩
  let colR (m : Fin 15) : Fin w := ⟨sk + 20 + w' + 2 + m.1, by omega⟩
  let OpenArcL (m : Fin 15) : Set ℕ :=
    let r := ringOf m
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    {v | ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
      (t < D.cLo r ⟨colL0.1, by omega⟩ ∨ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < t)}
  let OpenArcR (m : Fin 15) : Set ℕ :=
    let r := ringOf m
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    {v | ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
      D.cHi r ⟨colR0.1, by omega⟩ < t ∧ t < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩}
  let uL (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨colL0.1, by omega⟩]'(by
      rw [List.length_rotate]; have := D.hc_bounds r ⟨colL0.1, by omega⟩; omega)
  let vL (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩]'(by
      rw [List.length_rotate]; exact (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).2)
  let uR (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨colR0.1, by omega⟩]'(by
      rw [List.length_rotate]; exact (D.hc_bounds r ⟨colR0.1, by omega⟩).2)
  let vR (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩]'(by
      rw [List.length_rotate]; have := D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩; omega)
  obtain ⟨hkeep_edge_OpenL, hkeep_edge_OpenR, hCI_sub_CI15, hCI_disj_C, DetL, DetR,
    hDetL_sp, hDetR_sp, hDetL_disj_DetL, hDetR_disj_DetR, hDetL_disj_DetR⟩ :=
    nonFlat_detour_package hS hCyl hs17 hP D hZ_CI0 hpO_noZ hw' hsk_hi hclean hQ_len hQ_props hQ_planar hIso
  have hA_len2 : 2 ≤ A₀.verts.length ∧ 2 ≤ A₁.verts.length := by
    have hl : ∀ {P0 : Path}, P0.verts ≠ [] → P0.first ≠ P0.last → 2 ≤ P0.verts.length := by
      intro P0 hne hfl
      have hpos := List.length_pos_of_ne_nil hne
      by_contra hlt; have h1 : P0.verts.length = 1 := by omega
      apply hfl; rw [← path_verts_zero_nf hne, ← path_verts_last_nf hne]; congr 1; omega
    have hdisjLR := D.hpO_disj colL0 colR0 (fun he => by have := congrArg Fin.val he; dsimp only [colL0, colR0] at this; omega)
    exact ⟨hl hA0p.1 (by rw [hA0f, hA0l]; intro h; exact Set.disjoint_left.mp hdisjLR (List.getElem_mem _) (h ▸ (List.getElem_mem _ : _ ∈ (D.pO colR0).verts))),
      hl hA1p.1 (by rw [hA1f, hA1l]; intro h; exact Set.disjoint_left.mp hdisjLR.symm (List.getElem_mem _) (h ▸ (List.getElem_mem _ : _ ∈ (D.pO colL0).verts)))⟩
  have hkeep_spec : ∀ e : Fin S.graph.m, keep e = true →
      ((S.graph.edge e).1 ∈ (stripSubgraph SZ Q XQ YQ).verts ∧ (S.graph.edge e).2 ∈ (stripSubgraph SZ Q XQ YQ).verts) ∨
      (∃ m : Fin 16, e.1 ∈ (C ⟨m.1 + 1, by omega⟩).edges) ∨
      (∃ i : Fin 5, e.1 ∈ (truncX1 hs17 D (radCol i)).edges ∨ e.1 ∈ (truncY1 hs17 D (radCol i)).edges) := by
    intro e he; simp only [keep, decide_eq_true_eq] at he
    rcases he with ⟨idx, hidx, heq⟩ | h | h
    · left; obtain ⟨_, h1, h2⟩ := (stripSubgraph_isSubgraphOf hSZ_valid hQ_planar).2 idx.1 hidx
      rw [heq]; exact ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hA_vert_class : ∀ v, (v ∈ A₀.verts ∨ v ∈ A₁.verts) →
      v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
      (∃ i : Fin 5, v ∈ (D.pO (radCol i)).verts) ∨
      (∃ m : Fin 15, v ∈ (C (ringOf m)).verts) := fun v hv =>
    hv.elim
      (nf_path_vert_class hs17 D radCol hkeep_spec (hCI_disj_C (show r15 < ⟨16, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)))
        hA0p hA_len2.1 hA0CI hA0e)
      (nf_path_vert_class hs17 D radCol hkeep_spec (hCI_disj_C (show r15 < ⟨16, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)))
        hA1p hA_len2.2 hA1CI hA1e)
  have hends_not_open : ∀ m : Fin 15,
      A₀.first ∉ OpenArcL m ∧ A₀.last ∉ OpenArcL m ∧ A₁.first ∉ OpenArcL m ∧ A₁.last ∉ OpenArcL m ∧
      A₀.first ∉ OpenArcR m ∧ A₀.last ∉ OpenArcR m ∧ A₁.first ∉ OpenArcR m ∧ A₁.last ∉ OpenArcR m := by
    intro m
    have hL_ok := fun (v : ℕ) (hv : v ∈ (D.pO colL0).verts) =>
      nf_col_not_open D (ringOf m) colL0 colR0 colL0 le_rfl (by dsimp only [colL0, colR0]; omega) hv
    have hR_ok := fun (v : ℕ) (hv : v ∈ (D.pO colR0).verts) =>
      nf_col_not_open D (ringOf m) colL0 colR0 colR0 (by dsimp only [colL0, colR0]; omega) le_rfl hv
    have h1 := hL_ok ((D.pO colL0).verts[D.xLo colL0 r15]'(by have := D.hxy_ord colL0 r15; omega)) (List.getElem_mem _)
    have h2 := hR_ok ((D.pO colR0).verts[D.yHi colR0 r15]'(by have := D.hxy_ord colR0 r15; omega)) (List.getElem_mem _)
    have h3 := hR_ok ((D.pO colR0).verts[D.xLo colR0 r15]'(by have := D.hxy_ord colR0 r15; omega)) (List.getElem_mem _)
    have h4 := hL_ok ((D.pO colL0).verts[D.yHi colL0 r15]'(by have := D.hxy_ord colL0 r15; omega)) (List.getElem_mem _)
    exact ⟨hA0f ▸ h1.1, hA0l ▸ h2.1, hA1f ▸ h3.1, hA1l ▸ h4.1,
           hA0f ▸ h1.2, hA0l ▸ h2.2, hA1f ▸ h3.2, hA1l ▸ h4.2⟩
  have hDet_old_not_C : ∀ m mk : Fin 15, m.1 < mk.1 → ∀ x, (x ∈ DetL m ∨ x ∈ DetR m) → x ∉ (C (ringOf mk)).verts := by
    intro m mk hm x hx
    have hlt : ringOf m < ringOf mk := Fin.mk_lt_mk.mpr (by omega)
    exact hx.elim (fun hL => hCI_disj_C hlt x ((hDetL_sp m).2.2.2.1 x hL).1)
      (fun hR' => hCI_disj_C hlt x ((hDetR_sp m).2.2.2.1 x hR').1)
  have hOpenL_sub_C : ∀ mk x, x ∈ OpenArcL mk → x ∈ (C (ringOf mk)).verts := fun mk x ⟨t, ht, htx, _⟩ =>
    htx ▸ (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hOpenR_sub_C : ∀ mk x, x ∈ OpenArcR mk → x ∈ (C (ringOf mk)).verts := fun mk x ⟨t, ht, htx, _⟩ =>
    htx ▸ (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hL_ord : ∀ mk : Fin 15,
      D.cLo (ringOf mk) ⟨colL0.1, by omega⟩ < D.cHi (ringOf mk) ⟨2 * w - 1 - colL0.1, by omega⟩ := fun mk => by
    have := D.hc_strict (ringOf mk) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by dsimp only [colL0]; omega))
    have := (D.hc_bounds (ringOf mk) ⟨colL0.1, by omega⟩).1
    have := (D.hc_bounds (ringOf mk) ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
  have hR_ord : ∀ mk : Fin 15,
      D.cHi (ringOf mk) ⟨colR0.1, by omega⟩ < D.cLo (ringOf mk) ⟨2 * w - 1 - colR0.1, by omega⟩ := fun mk =>
    D.hc_strict (ringOf mk) (show (⟨colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colR0.1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by dsimp only [colR0]; omega))
  have hnd_rot : ∀ mk : Fin 15, ((D.ringCyc (ringOf mk)).verts.rotate (D.rot (ringOf mk))).Nodup := fun mk =>
    List.nodup_rotate.mpr (D.hringCyc_isCycle (ringOf mk)).2.2.1
  obtain ⟨X1, X2, hX1p, hX2p, hXdisj, hX1h, hX1t, hX2h, hX2t, hX1m, hX2m⟩ :=
    nf_reroute_15_stages (path_isSimplePath_nf hA0p) (path_isSimplePath_nf hA1p) hAdisj
      OpenArcL OpenArcR uL vL uR vR DetL DetR
      (fun mk => ⟨(hDetL_sp mk).1, (hDetL_sp mk).2.1, (hDetL_sp mk).2.2.1⟩)
      (fun mk => ⟨(hDetR_sp mk).1, (hDetR_sp mk).2.1, (hDetR_sp mk).2.2.1⟩)
      (fun mk heq => by have := ((hnd_rot mk).getElem_inj_iff).mp heq; have := hL_ord mk; omega)
      (fun mk ⟨_, _, heq, hts⟩ => by have := ((hnd_rot mk).getElem_inj_iff).mp heq; have := hL_ord mk; omega)
      (fun mk ⟨_, _, heq, hts⟩ => by have := ((hnd_rot mk).getElem_inj_iff).mp heq; have := hL_ord mk; omega)
      (fun mk heq => by have := ((hnd_rot mk).getElem_inj_iff).mp heq; have := hR_ord mk; omega)
      (fun mk ⟨_, _, heq, ht1, _⟩ => by have := ((hnd_rot mk).getElem_inj_iff).mp heq; omega)
      (fun mk ⟨_, _, heq, _, ht2⟩ => by have := ((hnd_rot mk).getElem_inj_iff).mp heq; omega)
      (fun mk => ⟨fun x hx => by rw [path_head_eq_nf hA0p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).1,
        fun x hx => by rw [path_getLast_eq_nf hA0p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.1,
        fun x hx => by rw [path_head_eq_nf hA1p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.1,
        fun x hx => by rw [path_getLast_eq_nf hA1p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.2.1⟩)
      (fun mk => ⟨fun x hx => by rw [path_head_eq_nf hA0p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.2.2.1,
        fun x hx => by rw [path_getLast_eq_nf hA0p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.2.2.2.1,
        fun x hx => by rw [path_head_eq_nf hA1p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.2.2.2.2.1,
        fun x hx => by rw [path_getLast_eq_nf hA1p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.2.2.2.2.2⟩)
      (fun mk P hP j hj => by
        rcases hP with rfl | rfl
        · obtain ⟨e, hke, hjo⟩ := nf_path_step_keep hA0p hA0e j hj
          exact ⟨fun hx hy => hkeep_edge_OpenL mk e hke _ _ hjo hx hy,
            fun hx hy => hkeep_edge_OpenL mk e hke _ _ hjo.symm hy hx⟩
        · obtain ⟨e, hke, hjo⟩ := nf_path_step_keep hA1p hA1e j hj
          exact ⟨fun hx hy => hkeep_edge_OpenL mk e hke _ _ hjo hx hy,
            fun hx hy => hkeep_edge_OpenL mk e hke _ _ hjo.symm hy hx⟩)
      (fun mk P hP j hj => by
        rcases hP with rfl | rfl
        · obtain ⟨e, hke, hjo⟩ := nf_path_step_keep hA0p hA0e j hj
          exact ⟨fun hx hy => hkeep_edge_OpenR mk e hke _ _ hjo hx hy,
            fun hx hy => hkeep_edge_OpenR mk e hke _ _ hjo.symm hy hx⟩
        · obtain ⟨e, hke, hjo⟩ := nf_path_step_keep hA1p hA1e j hj
          exact ⟨fun hx hy => hkeep_edge_OpenR mk e hke _ _ hjo hx hy,
            fun hx hy => hkeep_edge_OpenR mk e hke _ _ hjo.symm hy hx⟩)
      (fun m mk hm x hx hxO => hDet_old_not_C m mk hm x hx (hOpenL_sub_C mk x hxO))
      (fun m mk hm x hx hxO => hDet_old_not_C m mk hm x hx (hOpenR_sub_C mk x hxO))
      (fun mk x hxL => nf_detL_not_openR D (ringOf mk) (colL mk) colL0 colR0
        (by dsimp only [colL, colL0]; omega) (by dsimp only [colL0, colR0]; omega)
        ((hDetL_sp mk).2.2.2.2.1 x hxL))
      (fun mk x hx hxA hno => by
        have hpr := (hDetL_sp mk).2.2.2.2.2 x hx
        have hCIk := ((hDetL_sp mk).2.2.2.1 x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))).1
        rcases hA_vert_class x hxA with hSt | ⟨i, hi⟩ | ⟨m', hm'⟩
        · exact (hpr.1 hSt).elim
        · exact (hpr.2.1 i hi).elim
        · have hm'_le : m'.1 ≤ mk.1 := by
            by_contra hgt
            exact hCI_disj_C (show ringOf mk < ringOf m' from Fin.mk_lt_mk.mpr (by omega)) x hCIk hm'
          by_cases he : m'.1 = mk.1
          · exact hpr.2.2 mk (by have : m' = mk := Fin.ext he; exact this ▸ hm')
          · exact ((hno m' (by omega)).1 (hpr.2.2 m' hm')).elim)
      (fun mk x hx hxA hno => by
        have hpr := (hDetR_sp mk).2.2.2.2.2 x hx
        have hCIk := ((hDetR_sp mk).2.2.2.1 x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))).1
        rcases hA_vert_class x hxA with hSt | ⟨i, hi⟩ | ⟨m', hm'⟩
        · exact (hpr.1 hSt).elim
        · exact (hpr.2.1 i hi).elim
        · have hm'_le : m'.1 ≤ mk.1 := by
            by_contra hgt
            exact hCI_disj_C (show ringOf mk < ringOf m' from Fin.mk_lt_mk.mpr (by omega)) x hCIk hm'
          by_cases he : m'.1 = mk.1
          · exact hpr.2.2 mk (by have : m' = mk := Fin.ext he; exact this ▸ hm')
          · exact ((hno m' (by omega)).2 (hpr.2.2 m' hm')).elim)
      hDetL_disj_DetL hDetR_disj_DetR hDetL_disj_DetR
  have hDet_CI15 : ∀ (m : Fin 15) (v : ℕ), (v ∈ DetL m ∨ v ∈ DetR m) → v ∈ CI15.verts ∧ v < S.graph.n := fun m v hv =>
    hv.elim
      (fun hL => let h := (hDetL_sp m).2.2.2.1 v hL; ⟨hCI_sub_CI15 (ringOf m) (by dsimp only [ringOf]; have := m.2; omega) h.1, h.2⟩)
      (fun hR' => let h := (hDetR_sp m).2.2.2.1 v hR'; ⟨hCI_sub_CI15 (ringOf m) (by dsimp only [ringOf]; have := m.2; omega) h.1, h.2⟩)
  have hloc : ∀ v, (v ∈ X1 ∨ v ∈ X2) →
      v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
      (∃ col : Fin w, sk + 2 ≤ col.1 ∧ col.1 ≤ sk + w' + 36 ∧ v ∈ (D.pO col).verts) ∨
      (∃ (m : Fin 15),
        let r : Fin s := ⟨m.1 + 1, by omega⟩
        ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
          ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
          ((D.cLo r ⟨sk + 2, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨sk + w' + 36, by omega⟩) ∨
           (D.cLo r ⟨2 * w - 1 - (sk + w' + 36), by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - (sk + 2), by omega⟩))) := by
    intro v hv
    have hcase : ((v ∈ A₀.verts ∨ v ∈ A₁.verts) ∧ ∀ m : Fin 15, v ∉ OpenArcL m ∧ v ∉ OpenArcR m) ∨
        ∃ m : Fin 15, v ∈ DetL m ∨ v ∈ DetR m :=
      hv.elim (fun h1 => (hX1m v h1).elim (fun ⟨hA, hno⟩ => Or.inl ⟨Or.inl hA, hno⟩) Or.inr)
        (fun h2 => (hX2m v h2).elim (fun ⟨hA, hno⟩ => Or.inl ⟨Or.inr hA, hno⟩) Or.inr)
    rcases hcase with ⟨hA, hno⟩ | ⟨m, hDL | hDR⟩
    · rcases hA_vert_class v hA with hSt | ⟨i, hi⟩ | ⟨m, hm⟩
      · exact Or.inl hSt
      · right; left; have hb := hradCol_bounds i
        exact ⟨radCol i, by dsimp only [colL0] at hb; omega, by dsimp only [colR0] at hb; omega, hi⟩
      · right; right; refine ⟨m, ?_⟩
        let r : Fin s := ringOf m
        have hv_rot : v ∈ (D.ringCyc r).verts.rotate (D.rot r) :=
          List.mem_rotate.mpr ((D.hringCyc_verts r v).mpr hm)
        rcases List.mem_iff_getElem.mp hv_rot with ⟨t, ht, rfl⟩
        have hnoL := (hno m).1; have hnoR := (hno m).2
        have ht_ge_L0 : D.cLo r ⟨colL0.1, by omega⟩ ≤ t := by
          by_contra hlt; dsimp only [r] at hlt; exact hnoL ⟨t, ht, rfl, Or.inl (by omega)⟩
        have ht_le_L0 : t ≤ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ := by
          by_contra hgt; dsimp only [r] at hgt; exact hnoL ⟨t, ht, rfl, Or.inr (by omega)⟩
        have ht_notR : t ≤ D.cHi r ⟨colR0.1, by omega⟩ ∨ D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ ≤ t := by
          by_contra hmid; push Not at hmid; exact hnoR ⟨t, ht, rfl, hmid.1, hmid.2⟩
        have h1 := (nf_c_mono D r ⟨sk + 2, by omega⟩ ⟨colL0.1, by omega⟩ (by dsimp only [colL0]; omega)).1
        have h2 := (nf_c_mono D r ⟨colR0.1, by omega⟩ ⟨sk + w' + 36, by omega⟩ (by dsimp only [colR0]; omega)).2
        have h3 := (nf_c_mono D r ⟨2 * w - 1 - (sk + w' + 36), by omega⟩ ⟨2 * w - 1 - colR0.1, by omega⟩ (by dsimp only [colR0]; omega)).1
        have h4 := (nf_c_mono D r ⟨2 * w - 1 - colL0.1, by omega⟩ ⟨2 * w - 1 - (sk + 2), by omega⟩ (by dsimp only [colL0]; omega)).2
        dsimp only [r, ringOf] at h1 h2 h3 h4 ht_ge_L0 ht_le_L0 ht_notR ⊢
        exact ⟨t, ht, rfl, ht_notR.elim (fun h => Or.inl ⟨by omega, by omega⟩) (fun h => Or.inr ⟨by omega, by omega⟩)⟩
    · rcases (hDetL_sp m).2.2.2.2.1 v hDL with hvP | ⟨t, ht, rfl, hr⟩
      · right; left; exact ⟨colL m, by dsimp only [colL]; have := m.2; omega, by dsimp only [colL]; omega, hvP⟩
      · right; right; refine ⟨m, t, ht, rfl, ?_⟩
        let r : Fin s := ringOf m
        have h1 := (nf_c_mono D r ⟨sk + 2, by omega⟩ ⟨(colL m).1, by omega⟩ (by dsimp only [colL]; have := m.2; omega)).1
        have h2 := (nf_c_mono D r ⟨colL0.1, by omega⟩ ⟨sk + w' + 36, by omega⟩ (by dsimp only [colL0]; omega)).2
        have h2' := (D.hc_bounds r ⟨colL0.1, by omega⟩).1
        have h3 := (nf_c_mono D r ⟨2 * w - 1 - (sk + w' + 36), by omega⟩ ⟨2 * w - 1 - colL0.1, by omega⟩ (by dsimp only [colL0]; omega)).1
        have h3' := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1
        have h4 := (nf_c_mono D r ⟨2 * w - 1 - (colL m).1, by omega⟩ ⟨2 * w - 1 - (sk + 2), by omega⟩ (by dsimp only [colL]; have := m.2; omega)).2
        dsimp only [r, ringOf, colL, colL0] at h1 h2 h2' h3 h3' h4 hr ⊢
        exact hr.elim (fun ⟨_, _⟩ => Or.inl ⟨by omega, by omega⟩) (fun ⟨_, _⟩ => Or.inr ⟨by omega, by omega⟩)
    · rcases (hDetR_sp m).2.2.2.2.1 v hDR with hvP | ⟨t, ht, rfl, hr⟩
      · right; left; exact ⟨colR m, by dsimp only [colR]; omega, by dsimp only [colR]; have := m.2; omega, hvP⟩
      · right; right; refine ⟨m, t, ht, rfl, ?_⟩
        let r : Fin s := ringOf m
        have h1 := (nf_c_mono D r ⟨sk + 2, by omega⟩ ⟨colR0.1, by omega⟩ (by dsimp only [colR0]; omega)).1
        have h1' := (D.hc_bounds r ⟨colR0.1, by omega⟩).1
        have h2 := (nf_c_mono D r ⟨(colR m).1, by omega⟩ ⟨sk + w' + 36, by omega⟩ (by dsimp only [colR]; have := m.2; omega)).2
        have h3 := (nf_c_mono D r ⟨2 * w - 1 - (sk + w' + 36), by omega⟩ ⟨2 * w - 1 - (colR m).1, by omega⟩ (by dsimp only [colR]; have := m.2; omega)).1
        have h4 := (nf_c_mono D r ⟨2 * w - 1 - colR0.1, by omega⟩ ⟨2 * w - 1 - (sk + 2), by omega⟩ (by dsimp only [colR0]; omega)).2
        have h4' := (D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩).1
        dsimp only [r, ringOf, colR, colR0] at h1 h1' h2 h3 h4 h4' hr ⊢
        exact hr.elim (fun ⟨_, _⟩ => Or.inl ⟨by omega, by omega⟩) (fun ⟨_, _⟩ => Or.inr ⟨by omega, by omega⟩)
  refine ⟨X1, X2, hX1p,
    fun v hv => (hX1m v hv).elim (fun ⟨hA, _⟩ => hA0p.2.2.2.1 v hA) (fun ⟨m, hD⟩ => (hDet_CI15 m v hD).2),
    fun v hv => (hX1m v hv).elim (fun ⟨hA, _⟩ => hA0CI v hA) (fun ⟨m, hD⟩ => (hDet_CI15 m v hD).1),
    hX2p,
    fun v hv => (hX2m v hv).elim (fun ⟨hA, _⟩ => hA1p.2.2.2.1 v hA) (fun ⟨m, hD⟩ => (hDet_CI15 m v hD).2),
    fun v hv => (hX2m v hv).elim (fun ⟨hA, _⟩ => hA1CI v hA) (fun ⟨m, hD⟩ => (hDet_CI15 m v hD).1),
    hXdisj,
    hX1h.trans ((path_head_eq_nf hA0p.1).trans (congrArg some hA0f)),
    hX1t.trans ((path_getLast_eq_nf hA0p.1).trans (congrArg some hA0l)),
    hX2h.trans ((path_head_eq_nf hA1p.1).trans (congrArg some hA1f)),
    hX2t.trans ((path_getLast_eq_nf hA1p.1).trans (congrArg some hA1l)),
    hloc⟩

end

end Wall

end MinorDecomp
