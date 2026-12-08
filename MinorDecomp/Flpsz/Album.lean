/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.Snapshot
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Section 13.1 of `[FLPSZ]`: Snapshot Collections, Albums, Redundancy Stamps, and Terminal-Free Frames

This file formalizes Section 13.1 of `[FLPSZ]` (Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi,
*Hitting Topological Minors is FPT*, `arXiv:1904.02944v2`):

* **Part 1 (Shared Flap-Port & Frame-Step Helpers)**:
  - `Workspace.inFrame_of_adj_cell`: any `I.D.plane`-neighbor of a vertex in `Frame[i]` (`i + 1 < q`)
    lies in `Frame[t]` for some `t` with `t ≤ i + 1` and `i ≤ t + 1` (hence in `W.diskVerts (i + 1)`).
  - `FlpszInstance.flap_entry_exit_ports`: any simple `I.G`-path avoiding `I.A` whose endpoints lie
    outside `I.D.interior F` and which visits `I.D.interior F` contains two distinct ports of `F`.
  - `FlpszInstance.flap_ports_four_false`: 2 + 2 = 4 > 3 pigeonhole on `I.D.ports F`.
* **Part 2 (Definitions 13.1–13.3, Lemma 13.1, Corollary 13.1)**:
  - `FlpszInstance.snapshotCol` (`col_{ℓ,η}`), `FlpszInstance.album` (`album_{η,λ}`),
    `FlpszInstance.IsRedundantStamp` (`μ`-redundancy stamp).
  - `FlpszInstance.lemma_13_1_monotone` (**Lemma 13.1**): for every `i + 1 < q`,
    every `(i, η)`-partial solution lifts to an `(i + 1, η)`-partial solution with identical
    `H, H', out`, identical `phi` on `T_set`, and identical `camera`.
  - `FlpszInstance.snapshotCol_mono`, `FlpszInstance.snapshotCol_mono_le`, and
    `FlpszInstance.album_mono` (**Corollary 13.1**).
* **Part 3 (Lemma 13.2 — Redundant Album Existence, `c = 33`)**:
  - `FlpszInstance.lemma_13_2` (**Lemma 13.2**): explicit constant `c = 33`.
* **Part 4 (Observation 13.1 — Terminal-Free Frame Inside a Redundant Album, `c' = 13`)**:
  - `FlpszInstance.extRegion_frameBand_disjoint`: disjointness of extended frame bands separated by
    `≥ 3` album steps.
  - `FlpszInstance.observation_13_1`: folio-wide version for any iso-invariant `S : FolioSolution I`
    with explicit constant `c' = 13`.
-/

namespace MinorDecomp

/-! ## Part 1: Shared Frame-Step and Flap-Port Pigeonhole Helpers -/

namespace Workspace

/-- Frame index of any cell `(r, c) : Fin (2 * q) × Fin (2 * q)` in a `2q`-workspace. -/
@[expose] public def cellFrame {q : ℕ} (r c : Fin (2 * q)) : ℕ :=
  max (if r.1 < q then q - 1 - r.1 else r.1 - q)
      (if c.1 < q then q - 1 - c.1 else c.1 - q)

public theorem inFrame_cellFrame {q : ℕ} (r c : Fin (2 * q)) :
    inFrame q (cellFrame r c) r c := by
  have hr := r.2; have hc := c.2
  unfold cellFrame
  set dr := if r.1 < q then q - 1 - r.1 else r.1 - q
  set dc := if c.1 < q then q - 1 - c.1 else c.1 - q
  have hdr : dr < q := by dsimp [dr]; split_ifs <;> omega
  have hdc : dc < q := by dsimp [dc]; split_ifs <;> omega
  refine ⟨max_lt hdr hdc, ?_⟩
  have hrm : q - 1 - max dr dc ≤ r.1 ∧ r.1 ≤ q + max dr dc := by
    have h1 : dr ≤ max dr dc := le_max_left _ _
    by_cases hrlt : r.1 < q
    · have hdr_eq : dr = q - 1 - r.1 := by dsimp [dr]; simp [hrlt]
      omega
    · have hdr_eq : dr = r.1 - q := by dsimp [dr]; simp [hrlt]
      omega
  have hcm : q - 1 - max dr dc ≤ c.1 ∧ c.1 ≤ q + max dr dc := by
    have h2 : dc ≤ max dr dc := le_max_right _ _
    by_cases hclt : c.1 < q
    · have hdc_eq : dc = q - 1 - c.1 := by dsimp [dc]; simp [hclt]
      omega
    · have hdc_eq : dc = c.1 - q := by dsimp [dc]; simp [hclt]
      omega
  rcases le_total dr dc with hle | hge
  · have hmax : max dr dc = dc := max_eq_right hle
    change r.1 = q - 1 - max dr dc ∧ _ ∨ r.1 = q + max dr dc ∧ _ ∨
      c.1 = q - 1 - max dr dc ∧ _ ∨ c.1 = q + max dr dc ∧ _
    rw [hmax]
    by_cases hclt : c.1 < q
    · right; right; left
      have hdc_eq : dc = q - 1 - c.1 := by dsimp [dc]; simp [hclt]
      exact ⟨by omega, hmax ▸ hrm.1, hmax ▸ hrm.2⟩
    · right; right; right
      have hdc_eq : dc = c.1 - q := by dsimp [dc]; simp [hclt]
      exact ⟨by omega, hmax ▸ hrm.1, hmax ▸ hrm.2⟩
  · have hmax : max dr dc = dr := max_eq_left hge
    change r.1 = q - 1 - max dr dc ∧ _ ∨ r.1 = q + max dr dc ∧ _ ∨
      c.1 = q - 1 - max dr dc ∧ _ ∨ c.1 = q + max dr dc ∧ _
    rw [hmax]
    by_cases hrlt : r.1 < q
    · left
      have hdr_eq : dr = q - 1 - r.1 := by dsimp [dr]; simp [hrlt]
      exact ⟨by omega, hmax ▸ hcm.1, hmax ▸ hcm.2⟩
    · right; left
      have hdr_eq : dr = r.1 - q := by dsimp [dr]; simp [hrlt]
      exact ⟨by omega, hmax ▸ hcm.1, hmax ▸ hcm.2⟩

public theorem cellFrame_eq_of_inFrame {q t : ℕ} {r c : Fin (2 * q)}
    (h : inFrame q t r c) : cellFrame r c = t := by
  have h1 := inFrame_cellFrame r c
  rcases h with ⟨htq, hr1 | hr2 | hc1 | hc2⟩ <;>
    rcases h1 with ⟨_, hr1' | hr2' | hc1' | hc2'⟩ <;> omega

/-- Every `Γ.adj`-neighbor `v` of a vertex `u ∈ W.cell p.1 p.2` (`p ∈ Frame[i]`, `i + 1 < q`)
lies in `W.cell r' c'` with `inFrame q t r' c'`, `t ≤ i + 1`, and `i ≤ t + 1` (hence `v ∈ W.diskVerts (i + 1)`). -/
public theorem adj_of_inFrame_lt {Γ : PlaneGraph} {q i : ℕ} (W : Workspace Γ (2 * q))
    (hiq : i + 1 < q) {p : Fin (2 * q) × Fin (2 * q)} (hp : inFrame q i p.1 p.2)
    {u v : ℕ} (hu : u ∈ W.cell p.1 p.2) (hadj : Γ.adj.Adj u v) :
    ∃ (r' c' : Fin (2 * q)) (t : ℕ),
      inFrame q t r' c' ∧ t ≤ i + 1 ∧ i ≤ t + 1 ∧ v ∈ W.cell r' c' := by
  have hrange : q - 1 - i ≤ p.1.1 ∧ p.1.1 ≤ q + i ∧ q - 1 - i ≤ p.2.1 ∧ p.2.1 ≤ q + i := by
    rcases hp.2 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
  have hobs := W.observation_10_1 p.1 p.2 hu hadj
  rcases hobs with ⟨r', c', hv', hdr, hdc⟩ | ⟨hbd, _⟩
  · have hdr' : p.1.1 ≤ r'.1 + 1 ∧ r'.1 ≤ p.1.1 + 1 := by omega
    have hdc' : p.2.1 ≤ c'.1 + 1 ∧ c'.1 ≤ p.2.1 + 1 := by omega
    refine ⟨r', c', cellFrame r' c', inFrame_cellFrame r' c', ?_, ?_, hv'⟩
    · have h1 := inFrame_cellFrame r' c'
      have h1lt := h1.1
      have hplt := hp.1
      rcases h1.2 with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ <;> omega
    · have h1 := inFrame_cellFrame r' c'
      have h1lt := h1.1
      have hplt := hp.1
      rcases hp.2 with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ <;>
        rcases h1.2 with ⟨_, b, c⟩ | ⟨_, b, c⟩ | ⟨_, b, c⟩ | ⟨_, b, c⟩ <;> omega
  · omega

end Workspace

namespace FlpszInstance

private theorem walk_support_zero {G : SimpleGraph ℕ} {a b : ℕ} (w : G.Walk a b) :
    w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = a := by
  cases w <;> rfl

/-- Flap-port pigeonhole (`2 + 2 = 4 > 3`): two disjoint 2-element subsets of `I.D.ports F`
cannot both exist since `(I.D.ports F).card ≤ 3`. -/
public theorem flap_ports_four_false (I : FlpszInstance) {F : FinSimpleGraph} (hF : F ∈ I.D.flaps)
    {p₁ p₂ q₁ q₂ : ℕ}
    (hpne : p₁ ≠ p₂) (hqne : q₁ ≠ q₂)
    (hp₁ : p₁ ∈ I.D.ports F) (hp₂ : p₂ ∈ I.D.ports F)
    (hq₁ : q₁ ∈ I.D.ports F) (hq₂ : q₂ ∈ I.D.ports F)
    (h11 : p₁ ≠ q₁) (h12 : p₁ ≠ q₂) (h21 : p₂ ≠ q₁) (h22 : p₂ ≠ q₂) : False := by
  classical
  have hsub : ({p₁, p₂, q₁, q₂} : Finset ℕ) ⊆ I.D.ports F := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({p₁, p₂, q₁, q₂} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hpne, h11, h12]),
        Finset.card_insert_of_notMem (by simp [h21, h22]),
        Finset.card_insert_of_notMem (by simp [hqne]),
        Finset.card_singleton]
  have hle : ({p₁, p₂, q₁, q₂} : Finset ℕ).card ≤ (I.D.ports F).card := Finset.card_le_card hsub
  have h3 : (I.D.ports F).card ≤ 3 := I.D.flap_attach_card F hF
  omega

/-- Every simple `I.G`-path `w` avoiding `I.A` whose endpoints lie outside `I.D.interior F` and
which visits some vertex of `I.D.interior F` contains two distinct ports of `F`. -/
public theorem flap_entry_exit_ports (I : FlpszInstance) {F : FinSimpleGraph} (hF : F ∈ I.D.flaps)
    {a b : ℕ} (w : I.G.graph.adj.Walk a b) (hw : w.IsPath)
    (hnoA : ∀ x ∈ w.support, x ∉ I.A)
    (ha : a ∉ I.D.interior F) (hb : b ∉ I.D.interior F)
    (hex : ∃ x ∈ w.support, x ∈ I.D.interior F) :
    ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁ ∈ w.support ∧ p₂ ∈ w.support ∧
      p₁ ∈ I.D.ports F ∧ p₂ ∈ I.D.ports F := by
  classical
  obtain ⟨x, hx_supp, hxI⟩ := hex
  obtain ⟨k, hk, heqk⟩ := List.mem_iff_getElem.mp hx_supp
  have hlen := SimpleGraph.Walk.length_support w
  have hk_pos : 0 < k := by
    by_contra h0; have : k = 0 := by omega
    subst this
    rw [walk_support_zero w] at heqk
    exact ha (heqk ▸ hxI)
  have hk_lt : k < w.length := by
    by_contra hL; have hkL : k = w.length := by omega
    have hlast : w.support[k]'hk = b := by
      have h1 : w.support[k]'hk = w.support[w.length]'(by omega) := by congr 1
      rw [h1, ← SimpleGraph.Walk.getVert_eq_support_getElem w le_rfl, SimpleGraph.Walk.getVert_length]
    exact hb (hlast ▸ heqk ▸ hxI)
  -- Helper: any `I.G`-edge from `I.D.interior F` to outside `I.D.interior F` (avoiding `I.A`) lands in `I.D.ports F`.
  have hstep_port : ∀ {u v : ℕ}, I.G.graph.adj.Adj u v → u ∉ I.A → v ∉ I.A →
      u ∈ I.D.interior F → v ∉ I.D.interior F → v ∈ I.D.ports F := by
    intro u v hadj huA hvA huI hvNotI
    have hGA : (I.G.graph.deleteVerts I.A).adj.Adj u v :=
      FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hadj, huA, hvA⟩
    have hu_notG0 : u ∉ I.D.G0.verts := (Finset.mem_sdiff.mp huI).2
    have hu_notA' : u ∉ I.A'.verts := fun hA' => by
      have hB' : u ∈ I.B'.verts := I.Bstar_verts ▸ (I.D.flaps_sub F hF).1 (Finset.mem_sdiff.mp huI).1
      have honC := (I.sep_eq_C u).mp (Finset.mem_inter.mpr ⟨hA', hB'⟩)
      exact hu_notG0 (by rw [I.D.G0_verts_eq, PlaneGraph.mem_verts_iff]; rcases honC with ⟨c, _, hl⟩; exact ⟨c, hl⟩)
    have hBs : I.Bstar.adj.Adj u v := by
      rcases (I.sep.2.2.2.1 u v).mp hGA with hA' | hB'
      · exact absurd (I.A'.adj_verts u v hA').1 hu_notA'
      · exact I.B'_adj_le hB'
    rcases I.D.edges_cover u v hBs with hG0 | ⟨F', hF', hF'adj⟩
    · exact absurd (I.D.G0.adj_verts u v hG0).1 hu_notG0
    · have hFeq : F = F' := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hF
        obtain ⟨j, hj, hF'_eq⟩ := List.mem_iff_getElem.mp hF'
        by_cases hij : (⟨i, hi⟩ : Fin I.D.flaps.length) = ⟨j, hj⟩
        · cases hij; exact hF'_eq
        · exfalso
          exact hu_notG0 (I.D.flaps_inter_G0 ⟨i, hi⟩ ⟨j, hj⟩ hij
            (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp huI).1, hF'_eq ▸ (F'.adj_verts u v hF'adj).1⟩))
      subst hFeq
      have hvF : v ∈ F.verts := (F.adj_verts u v hF'adj).2
      have hvG0 : v ∈ I.D.G0.verts := by
        by_contra hnot; exact hvNotI (Finset.mem_sdiff.mpr ⟨hvF, hnot⟩)
      exact Finset.mem_inter.mpr ⟨hvF, hvG0⟩
  -- Left port: largest `i < k` with `w.support[i] ∉ I.D.interior F`.
  let SL := (Finset.range k).filter fun i => ∃ hi : i < w.support.length, w.support[i]'hi ∉ I.D.interior F
  have hSL_ne : SL.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_pos, by omega, by
    rw [walk_support_zero w]; exact ha⟩⟩
  let iL := SL.max' hSL_ne
  have hiL_lt : iL < k := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem SL hSL_ne)).1
  obtain ⟨hiL_s, hiL_notI⟩ := (Finset.mem_filter.mp (Finset.max'_mem SL hSL_ne)).2
  have hiL1_I : w.support[iL + 1]'(by omega) ∈ I.D.interior F := by
    by_contra hnot
    by_cases h1 : iL + 1 = k
    · exact hnot ((by congr 1 : w.support[iL + 1]'(by omega) = w.support[k]'hk).symm ▸ (heqk.symm ▸ hxI))
    · have := Finset.le_max' SL (iL + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hnot⟩)
      omega
  have hadjL : I.G.graph.adj.Adj (w.support[iL + 1]'(by omega)) (w.support[iL]'hiL_s) := by
    have hstep : s(w.support[iL]'hiL_s, w.support[iL + 1]'(by omega)) ∈ w.edges := by
      have hge := SimpleGraph.Walk.getElem_edges (p := w) (i := iL) (by rw [SimpleGraph.Walk.length_edges]; omega)
      rw [SimpleGraph.Walk.getVert_eq_support_getElem w (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)] at hge
      rw [← hge]; exact List.getElem_mem _
    exact (w.adj_of_mem_edges hstep).symm
  have hpL : w.support[iL]'hiL_s ∈ I.D.ports F :=
    hstep_port hadjL (hnoA _ (List.getElem_mem _)) (hnoA _ (List.getElem_mem _)) hiL1_I hiL_notI
  -- Right port: smallest `i > k` with `i ≤ w.length` and `w.support[i] ∉ I.D.interior F`.
  let SR := (Finset.range (w.length + 1)).filter fun i =>
    k < i ∧ ∃ hi : i < w.support.length, w.support[i]'hi ∉ I.D.interior F
  have hSR_ne : SR.Nonempty := ⟨w.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_lt, by omega, by
    have hlast : w.support[w.length]'(by omega) = b := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem w le_rfl, SimpleGraph.Walk.getVert_length]
    rwa [hlast]⟩⟩
  let iR := SR.min' hSR_ne
  have hiR_le : iR ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem SR hSR_ne)).1)
  obtain ⟨hiR_gt, hiR_s, hiR_notI⟩ := (Finset.mem_filter.mp (Finset.min'_mem SR hSR_ne)).2
  have hiR1_I : w.support[iR - 1]'(by omega) ∈ I.D.interior F := by
    by_contra hnot
    by_cases h1 : iR - 1 = k
    · exact hnot ((by congr 1 : w.support[iR - 1]'(by omega) = w.support[k]'hk).symm ▸ (heqk.symm ▸ hxI))
    · have := Finset.min'_le SR (iR - 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hnot⟩)
      omega
  have hadjR : I.G.graph.adj.Adj (w.support[iR - 1]'(by omega)) (w.support[iR]'hiR_s) := by
    have hstep : s(w.support[iR - 1]'(by omega), w.support[iR]'hiR_s) ∈ w.edges := by
      have hge := SimpleGraph.Walk.getElem_edges (p := w) (i := iR - 1) (by rw [SimpleGraph.Walk.length_edges]; omega)
      rw [SimpleGraph.Walk.getVert_eq_support_getElem w (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)] at hge
      have hcast : w.support[iR - 1 + 1]'(by omega) = w.support[iR]'hiR_s := by congr 1; omega
      rw [hcast] at hge
      rw [← hge]; exact List.getElem_mem _
    exact w.adj_of_mem_edges hstep
  have hpR : w.support[iR]'hiR_s ∈ I.D.ports F :=
    hstep_port hadjR (hnoA _ (List.getElem_mem _)) (hnoA _ (List.getElem_mem _)) hiR1_I hiR_notI
  have hne : w.support[iL]'hiL_s ≠ w.support[iR]'hiR_s := fun h => by
    have := (List.Nodup.getElem_inj_iff hw.support_nodup).mp h; omega
  exact ⟨w.support[iL]'hiL_s, w.support[iR]'hiR_s, hne, List.getElem_mem _, List.getElem_mem _, hpL, hpR⟩

end FlpszInstance

/-! ## Part 2: Snapshot Collections, Albums, Redundancy Stamps, and Lemma 13.1 -/

@[expose] public section

namespace FlpszInstance

open Classical in
/-- The `(ℓ, η)`-snapshot collection `col_{ℓ,η}` (`[FLPSZ, Definition 13.1]`):
the set of all `(ℓ, η)`-realizable canonical `η`-snapshots. -/
noncomputable def snapshotCol (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ η : ℕ) : Finset (CanonicalSnapshot I η) :=
  Finset.univ.filter fun σ => I.IsRealizable W ℓ η σ

open Classical in
/-- The `(η, lam)`-album (`[FLPSZ, Definition 13.2]`):
`album W lam η j = snapshotCol W (j * lam - 1) η` for `j ∈ {1, …, q / lam}`. -/
noncomputable def album (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (lam η j : ℕ) : Finset (CanonicalSnapshot I η) :=
  I.snapshotCol W (j * lam - 1) η

/-- `s` is a `μ`-redundancy stamp for the `(η, lam)`-album (`[FLPSZ, Definition 13.3]`): `1 ≤ s`,
`s + μ - 1 ≤ q / lam`, and `album j = album s` for all `s ≤ j ≤ s + μ - 1`. -/
def IsRedundantStamp (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (lam η μ s : ℕ) : Prop :=
  1 ≤ s ∧ s + μ - 1 ≤ q / lam ∧
  ∀ j, s ≤ j → j ≤ s + μ - 1 → I.album W lam η j = I.album W lam η s

end FlpszInstance

end

namespace FlpszInstance

/-- Helper: shortest simple `I.D.plane`-path from `u ∈ W.cell p` to `W.cell p'` staying inside
`W.cell p ∪ W.cell p'`, so every vertex except the endpoint `w` lies in `W.cell p`. -/
private theorem exists_shortest_cell_step (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {p p' : Fin (2 * q) × Fin (2 * q)}
    (hadj : CellGridAdj p p') (_hne : p ≠ p') {u : ℕ} (hu : u ∈ W.cell p.1 p.2) :
    ∃ (w : ℕ) (Y : I.D.plane.adj.Walk u w),
      w ∈ W.cell p'.1 p'.2 ∧
      Y.IsPath ∧
      (∀ x ∈ Y.support, x = w ∨ x ∈ W.cell p.1 p.2) := by
  classical
  obtain ⟨u₀, hu₀, w₀, hw₀, hadj₀⟩ := W.cell_adj hadj
  obtain ⟨wu, hwu⟩ := W.cell_conn p.1 p.2 hu hu₀
  let baseWalk : I.D.plane.adj.Walk u w₀ := wu.append (.cons hadj₀ .nil)
  have hbase_mem : ∀ x ∈ baseWalk.support, x ∈ W.cell p.1 p.2 ∪ W.cell p'.1 p'.2 := by
    intro x hx
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact Finset.mem_union_left _ (hwu x hx1)
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_singleton] at hx2
      exact Finset.mem_union_right _ (hx2 ▸ hw₀)
  -- Minimize walk length over all simple paths from `u` to some `w ∈ W.cell p'` staying in `W.cell p ∪ W.cell p'`.
  let P_len : ℕ → Prop := fun n =>
    ∃ (w : ℕ) (Y : I.D.plane.adj.Walk u w),
      Y.length = n ∧ w ∈ W.cell p'.1 p'.2 ∧ Y.IsPath ∧
      ∀ x ∈ Y.support, x ∈ W.cell p.1 p.2 ∪ W.cell p'.1 p'.2
  have hex : ∃ n, P_len n :=
    ⟨baseWalk.toPath.1.length, w₀, baseWalk.toPath.1, rfl, hw₀, baseWalk.toPath.2,
      fun x hx => hbase_mem x (SimpleGraph.Walk.support_toPath_subset_support baseWalk hx)⟩
  let n₀ := Nat.find hex
  obtain ⟨w, Y, hYlen, hw_cell, hY_path, hY_union⟩ := Nat.find_spec hex
  have hmin : ∀ m < n₀, ¬ P_len m := fun m hm => Nat.find_min hex hm
  -- Every vertex `x ∈ Y.support` except `w` lies in `W.cell p` (otherwise taking the prefix to `x` is strictly shorter!).
  refine ⟨w, Y, hw_cell, hY_path, fun x hx => ?_⟩
  by_cases hxw : x = w
  · exact Or.inl hxw
  · right
    rcases Finset.mem_union.mp (hY_union x hx) with hxp | hxp'
    · exact hxp
    · exfalso
      let pref := Y.takeUntil x hx
      have hpref_path : pref.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hspec := SimpleGraph.Walk.take_spec Y hx
        have hsupp := congrArg SimpleGraph.Walk.support hspec
        rw [SimpleGraph.Walk.support_append] at hsupp
        have hnd : (pref.support ++ (Y.dropUntil x hx).support.tail).Nodup := hsupp.symm ▸ hY_path.support_nodup
        exact (List.nodup_append.mp hnd).1
      have hlen_pref : pref.length < Y.length := by
        have hlt_le : pref.length ≤ Y.length := SimpleGraph.Walk.length_takeUntil_le_length Y hx
        by_contra hge
        have heq : pref.length = Y.length := by omega
        have hdrop : (Y.dropUntil x hx).length = 0 := by
          have hspec := SimpleGraph.Walk.take_spec Y hx
          have hsum := congrArg SimpleGraph.Walk.length hspec
          rw [SimpleGraph.Walk.length_append] at hsum
          dsimp only [pref] at heq; omega
        have hx_eq_w : x = w := by
          have h0 := SimpleGraph.Walk.getVert_zero (Y.dropUntil x hx)
          have hL := SimpleGraph.Walk.getVert_length (Y.dropUntil x hx)
          rw [hdrop] at hL; exact h0.symm.trans hL
        exact hxw hx_eq_w
      exact hmin pref.length (by omega) ⟨x, pref, rfl, hxp', hpref_path,
        fun z hz => hY_union z (SimpleGraph.Walk.support_takeUntil_subset_support Y hx hz)⟩

/-- Helper: lift an `I.G.graph`-walk staying in `I.diskExtVerts W ℓ` to `(I.starRooted W ℓ).graph`. -/
private theorem lift_walk_to_starRooted (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) {x y : ℕ} (w : I.G.graph.adj.Walk x y)
    (hall : ∀ z ∈ w.support, z ∈ I.diskExtVerts W ℓ) :
    ∃ w' : (I.starRooted W ℓ).graph.adj.Walk x y, w'.support = w.support := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab rest ih =>
    have haD : a ∈ I.diskExtVerts W ℓ := hall a (by simp)
    have hbD : b ∈ I.diskExtVerts W ℓ := hall b (by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support)
    obtain ⟨r', hr'⟩ := ih (fun z hz => hall z (by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz))
    exact ⟨.cons ⟨hab, haD, hbD⟩ r', by change a :: r'.support = a :: rest.support; rw [hr']⟩

/-- Helper: two partial solutions with the same `H, H', out, cList` and agreeing `phi` on `T_set`
have identical canonical snapshots `camera`. -/
private theorem camera_eq_of_eq_parts (I : FlpszInstance) {q ℓ₁ ℓ₂ η : ℕ}
    (W : Workspace I.D.plane (2 * q))
    (P₁ : I.PartialSolution W ℓ₁ η) (P₂ : I.PartialSolution W ℓ₂ η)
    (hH : P₁.H = P₂.H) (hH' : P₁.H' = P₂.H') (hout : P₁.out = P₂.out)
    (hcL : P₁.cList = P₂.cList)
    (hphiT : ∀ v ∈ P₁.T_set, P₁.M_phys.phi v = P₂.M_phys.phi v) :
    I.camera W ℓ₁ η P₁ = I.camera W ℓ₂ η P₂ := by
  classical
  have htL : P₁.tList = P₂.tList := by
    unfold PartialSolution.tList PartialSolution.T_set
    rw [hH, hH']
  have hT_eq : (I.camera W ℓ₁ η P₁).T = (I.camera W ℓ₂ η P₂).T := by
    unfold camera; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, htL]
  have hT'_eq : (I.camera W ℓ₁ η P₁).T' = (I.camera W ℓ₂ η P₂).T' := by
    unfold camera; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, htL, hH']
  have hrho_eq : (I.camera W ℓ₁ η P₁).rho = (I.camera W ℓ₂ η P₂).rho := by
    funext k
    unfold camera; dsimp only
    by_cases hk : k.1 < P₁.tList.length
    · have hk2 : k.1 < P₂.tList.length := htL ▸ hk
      rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hk2)]
      have hget : P₁.tList[k.1]'hk = P₂.tList[k.1]'hk2 := by simp [htL]
      by_cases hr : P₁.tList[k.1]'hk ∈ P₁.H'.roots
      · have hr2 : P₂.tList[k.1]'hk2 ∈ P₂.H'.roots := hH' ▸ hget ▸ hr
        rw [ite_eq_left_iff.mpr (fun h => absurd hr h), ite_eq_left_iff.mpr (fun h => absurd hr2 h)]
        have hvT : P₁.tList[k.1]'hk ∈ P₁.T_set := P₁.mem_tList.mp (List.getElem_mem hk)
        rw [hphiT _ hvT, hget]
      · have hr2 : P₂.tList[k.1]'hk2 ∉ P₂.H'.roots := fun h => hr (hH'.symm ▸ hget.symm ▸ h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hr), ite_eq_right_iff.mpr (fun h => absurd h hr2)]
    · have hk2 : ¬ k.1 < P₂.tList.length := htL ▸ hk
      rw [dite_eq_right_of_eq_false (eq_false hk), dite_eq_right_of_eq_false (eq_false hk2)]
  have he_eq : (I.camera W ℓ₁ η P₁).edges = (I.camera W ℓ₂ η P₂).edges := by
    unfold camera; simp only [htL, hH']
  have hout_eq : (I.camera W ℓ₁ η P₁).out = (I.camera W ℓ₂ η P₂).out := by
    unfold camera; funext p; ext a; simp only [htL, hH', hout]
  have hs_eq : (I.camera W ℓ₁ η P₁).s = (I.camera W ℓ₂ η P₂).s := by
    unfold camera; exact Fin.ext (by simp [hcL])
  -- Helper: characterize `(I.camera W ℓ' η P).f k` cleanly without proof-generalization friction.
  have hcam_f_spec : ∀ {ℓ' : ℕ} (P : I.PartialSolution W ℓ' η) (k : Fin (I.camera W ℓ' η P).s.1),
      ∃ w, P.H'.graph.adj.Adj (P.cList[k.1]'k.2) w ∧
        match (I.camera W ℓ' η P).f k with
        | Sum.inl i => w ∈ P.T_set ∧ ∃ h : i.1 < P.tList.length, P.tList[i.1]'h = w
        | Sum.inr j => w ∉ P.T_set ∧ P.cList[j.1]'j.2 = w := by
    intro ℓ' P k
    refine ⟨(P.cList_unique_neighbor (P.mem_cList.mp (List.getElem_mem k.2))).choose,
      (P.cList_unique_neighbor (P.mem_cList.mp (List.getElem_mem k.2))).choose_spec.1, ?_⟩
    unfold camera; dsimp only
    split_ifs with hwT
    · refine ⟨hwT, ?_⟩
      generalize_proofs _ _ hex
      exact hex.choose_spec
    · refine ⟨hwT, ?_⟩
      generalize_proofs _ _ _ hex
      exact hex.choose_spec
  -- Prove equality of the dependent `f` field via `HEq`!
  have hf_heq : HEq (I.camera W ℓ₁ η P₁).f (I.camera W ℓ₂ η P₂).f := by
    have hcl_len : P₁.cList.length = P₂.cList.length := congrArg List.length hcL
    have hTset_eq : P₁.T_set = P₂.T_set := by unfold PartialSolution.T_set; rw [hH, hH']
    have hfin_val : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) {a : Fin n₁} {b : Fin n₂}, HEq a b → a.1 = b.1 := by
      intro n₁ n₂ hn a b hab; subst hn; cases hab; rfl
    have hheq_inl : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) {a b : Fin I.snapBound}, a = b →
        HEq (Sum.inl a : Fin I.snapBound ⊕ Fin n₁) (Sum.inl b : Fin I.snapBound ⊕ Fin n₂) := by
      intro n₁ n₂ hn a b hab; subst hn; subst hab; exact HEq.rfl
    have hheq_inr : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) {a : Fin n₁} {b : Fin n₂}, a.1 = b.1 →
        HEq (Sum.inr a : Fin I.snapBound ⊕ Fin n₁) (Sum.inr b : Fin I.snapBound ⊕ Fin n₂) := by
      intro n₁ n₂ hn a b hab; subst hn; have : a = b := Fin.ext hab; subst this; exact HEq.rfl
    refine Function.hfunext (by rw [hs_eq]) fun k₁ k₂ hk => ?_
    have hkval : k₁.1 = k₂.1 := hfin_val hcl_len hk
    have hk1 : k₁.1 < P₁.cList.length := k₁.2
    have hk2 : k₂.1 < P₂.cList.length := k₂.2
    have hu_eq : P₁.cList[k₁.1]'hk1 = P₂.cList[k₂.1]'hk2 := by simp only [hcL, hkval]
    have hmem2 : P₂.cList[k₂.1]'hk2 ∈ P₂.C_set := P₂.mem_cList.mp (List.getElem_mem hk2)
    obtain ⟨w1, hadj1, hsp1⟩ := hcam_f_spec P₁ k₁
    obtain ⟨w2, hadj2, hsp2⟩ := hcam_f_spec P₂ k₂
    have hw_eq : w1 = w2 := by
      rw [hH'] at hadj1
      have hadj1' : P₂.H'.graph.adj.Adj (P₂.cList[k₂.1]'hk2) w1 := hu_eq ▸ hadj1
      have hu := P₂.cList_unique_neighbor hmem2
      exact (hu.choose_spec.2 w1 hadj1').trans (hu.choose_spec.2 w2 hadj2).symm
    subst hw_eq
    cases h1 : (I.camera W ℓ₁ η P₁).f k₁ with
    | inl i₁ =>
      cases h2 : (I.camera W ℓ₂ η P₂).f k₂ with
      | inl i₂ =>
        rw [h1] at hsp1; rw [h2] at hsp2
        apply hheq_inl hcl_len
        apply Fin.ext
        have h1' : P₂.tList[i₁.1]'(htL ▸ hsp1.2.1) = w1 := by
          simpa only [htL] using hsp1.2.2
        exact (List.Nodup.getElem_inj_iff P₂.tList_nodup).mp (h1'.trans hsp2.2.2.symm)
      | inr j₂ =>
        rw [h1] at hsp1; rw [h2] at hsp2
        exact absurd (hTset_eq ▸ hsp1.1) hsp2.1
    | inr j₁ =>
      cases h2 : (I.camera W ℓ₂ η P₂).f k₂ with
      | inl i₂ =>
        rw [h1] at hsp1; rw [h2] at hsp2
        exact absurd (hTset_eq.symm ▸ hsp2.1) hsp1.1
      | inr j₂ =>
        rw [h1] at hsp1; rw [h2] at hsp2
        apply hheq_inr hcl_len
        have h1' : P₂.cList[j₁.1]'(hcl_len ▸ j₁.2) = w1 := by
          simpa only [hcL] using hsp1.2
        exact (List.Nodup.getElem_inj_iff P₂.cList_nodup).mp (h1'.trans hsp2.2.symm)
  -- Assemble `CanonicalSnapshot` equality from field equalities:
  cases hc1 : I.camera W ℓ₁ η P₁ with
  | mk T1 T'1 rho1 e1 ec1 out1 s1 f1 =>
    cases hc2 : I.camera W ℓ₂ η P₂ with
    | mk T2 T'2 rho2 e2 ec2 out2 s2 f2 =>
      rw [hc1, hc2] at hT_eq hT'_eq hrho_eq he_eq hout_eq hs_eq hf_heq
      dsimp only at hT_eq hT'_eq hrho_eq he_eq hout_eq hs_eq hf_heq
      subst hT_eq; subst hT'_eq; subst hrho_eq; subst he_eq; subst hout_eq; subst hs_eq
      have hfeq : f1 = f2 := eq_of_heq hf_heq
      subst hfeq
      rfl

/-- Per-vertex one-frame shift data for `lemma_13_1_monotone`. -/
private structure StepData (I : FlpszInstance) {q i η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hi : i + 1 < q)
    (P : I.PartialSolution W i η) (v : ℕ) where
  p : Fin (2 * q) × Fin (2 * q)
  p' : Fin (2 * q) × Fin (2 * q)
  w : ℕ
  Y : I.D.plane.adj.Walk (P.M_phys.phi v) w
  YG : I.G.graph.adj.Walk (P.M_phys.phi v) w
  hopt : P.cellOfOpt v = some p
  hp'_eq : p' = Workspace.shiftLR i hi p
  hfr : Workspace.inFrame q i p.1 p.2
  hlr : Workspace.frameSide q i p.1 p.2 = .left ∨ Workspace.frameSide q i p.1 p.2 = .right
  hmem : P.M_phys.phi v ∈ W.cell p.1 p.2
  hfr' : Workspace.inFrame q (i + 1) p'.1 p'.2
  hlr' : Workspace.frameSide q (i + 1) p'.1 p'.2 = .left ∨ Workspace.frameSide q (i + 1) p'.1 p'.2 = .right
  hw_cell : w ∈ W.cell p'.1 p'.2
  hY_path : Y.IsPath
  hY_supp : ∀ x ∈ Y.support, x = w ∨ x ∈ W.cell p.1 p.2
  hYG_path : YG.IsPath
  hYG_supp : ∀ x ∈ YG.support, x ∈ Y.support ∨
    ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
      ∃ a b : ℕ, a ≠ b ∧ a ∈ Y.support ∧ b ∈ Y.support ∧ a ∈ I.D.ports F ∧ b ∈ I.D.ports F
  hYG_noA : ∀ x ∈ YG.support, x ∉ I.A
  hYG_disk : ∀ x ∈ YG.support, x ∈ I.diskExtVerts W (i + 1)

/-- Helper: every vertex on a walk in `(I.starRooted W i).graph` starting in `I.diskExtVerts W i`
stays in `I.diskExtVerts W i`. -/
private theorem starRooted_walk_mem_diskExtVerts (I : FlpszInstance) {q i : ℕ}
    (W : Workspace I.D.plane (2 * q)) {s t : ℕ} (w : (I.starRooted W i).graph.adj.Walk s t)
    (hs : s ∈ I.diskExtVerts W i) : ∀ z ∈ w.support, z ∈ I.diskExtVerts W i := by
  induction w with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hs
  | @cons p' q' _ hpq rest ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hpq.2.1
    · exact ih hpq.2.2 z hz

/-- **Lemma 13.1** (`[FLPSZ, Lemma 13.1]`):
For every `i` with `i + 1 < q` and every `(i, η)`-partial solution `P`, there exists an
`(i + 1, η)`-partial solution `P'` with `P'.H = P.H`, `P'.H' = P.H'`, `P'.out = P.out`,
`P'.M_phys.phi v = P.M_phys.phi v` for all `v ∈ P.T_set`, and
`I.camera W (i + 1) η P' = I.camera W i η P`. -/
public theorem lemma_13_1_monotone (I : FlpszInstance) {q i η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hi : i + 1 < q)
    (P : I.PartialSolution W i η) :
    ∃ P' : I.PartialSolution W (i + 1) η,
      P'.H = P.H ∧
      P'.H' = P.H' ∧
      P'.out = P.out ∧
      (∀ v ∈ P.T_set, P'.M_phys.phi v = P.M_phys.phi v) ∧
      I.camera W (i + 1) η P' = I.camera W i η P := by
  classical
  -- Special case `i = 0`: `Frame[0]` has no left/right cells and `rep_in_prev` forces `V(H') = ∅`.
  by_cases hi0 : i = 0
  · subst hi0
    have hC_empty : P.C_set = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨r, c, hfr, hlr, _⟩ := P.new_in_lr v hv
      have hne : q ≠ q - 1 := by omega
      have hrc : r.1 = q - 1 ∨ r.1 = q := by
        rcases hfr.2 with ⟨hr, _, _⟩ | ⟨hr, _, _⟩ | ⟨_, hr1, hr2⟩ | ⟨_, hr1, hr2⟩ <;> omega
      rcases hrc with hr | hr
      · unfold Workspace.frameSide at hlr
        simp only [Nat.sub_zero, hr, ↓reduceIte] at hlr
        rcases hlr with h | h <;> cases h
      · unfold Workspace.frameSide at hlr
        simp only [Nat.sub_zero, Nat.add_zero, hr, hne, ↓reduceIte] at hlr
        rcases hlr with h | h <;> cases h
    have hV_empty : P.H'.graph.verts = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hv_rep : P.M_phys.phi v ∈ (I.repWitness (I.liftStarTopoMinor W 0 P.M_phys)).realization.verts :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      have hnotC : P.M_phys.phi v ∉ (P.H'.graph.verts \ P.H.graph.verts).image P.M_phys.phi := by
        change P.M_phys.phi v ∉ P.C_set.image P.M_phys.phi
        rw [hC_empty]; simp
      have := (P.rep_in_prev _ hv_rep hnotC).1
      omega
    let hlift_M : RootedTopoMinor P.H' (I.starRooted W 1) :=
      { phi := P.M_phys.phi
        phi_maps := fun v hv => absurd hv (by rw [hV_empty]; simp)
        phi_inj := fun v hv => absurd hv (by rw [hV_empty]; simp)
        phi_roots := fun v hv => absurd (P.H'.roots_sub hv) (by rw [hV_empty]; simp)
        varphi := fun u v _ hadj => absurd (P.H'.graph.adj_verts u v hadj).1 (by rw [hV_empty]; simp)
        varphi_isPath := fun u v _ hadj => absurd (P.H'.graph.adj_verts u v hadj).1 (by rw [hV_empty]; simp)
        intern_avoid_branch := fun u v _ hadj => absurd (P.H'.graph.adj_verts u v hadj).1 (by rw [hV_empty]; simp)
        intern_disjoint := fun u v _ hadj => absurd (P.H'.graph.adj_verts u v hadj).1 (by rw [hV_empty]; simp) }
    let P' : I.PartialSolution W 1 η :=
      { H := P.H
        H' := P.H'
        H_size := P.H_size
        TP_size := P.TP_size
        H'_sd := P.H'_sd
        M_phys := hlift_M
        out := P.out
        rep_in_prev := fun x hx _ => by
          exfalso
          rcases Finset.mem_union.mp hx with hxT | hxE
          · obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hxT; rw [hV_empty] at hv; simp at hv
          · obtain ⟨p, hp, _⟩ := Finset.mem_biUnion.mp hxE
            have hv := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
            rw [hV_empty] at hv; simp at hv
        new_in_lr := fun v hv => absurd (Finset.mem_sdiff.mp hv).1 (by rw [hV_empty]; simp)
        noose_uniq := fun _ _ _ v hv => absurd hv (by rw [hV_empty]; simp)
        out_sub := fun v hv => absurd (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1 (by rw [hV_empty]; simp) }
    have hcL_eq : P'.cList = P.cList := by
      have h1 : P'.C_set = ∅ := hC_empty
      have hlen1 : P'.cList.length = 0 := by rw [P'.cList_length, h1]; simp
      have hlen2 : P.cList.length = 0 := by rw [P.cList_length, hC_empty]; simp
      rw [List.eq_nil_of_length_eq_zero hlen1, List.eq_nil_of_length_eq_zero hlen2]
    exact ⟨P', rfl, rfl, rfl, fun _ _ => rfl,
      I.camera_eq_of_eq_parts W P' P rfl rfl rfl hcL_eq (fun _ _ => rfl)⟩
  -- Main case: `1 ≤ i` and `i + 1 < q`.
  have hi1 : 1 ≤ i := by omega
  -- Step 1: For each `v ∈ P.C_set`, build its `StepData`.
  have hex_ext : ∀ v, v ∈ P.C_set → Nonempty (StepData I W hi P v) := by
    intro v hv
    obtain ⟨p, hopt, hfr, hlr, hmem⟩ := P.cellOfOpt_spec hv
    let p' := Workspace.shiftLR i hi p
    have hsp := Workspace.shiftLR_spec hi hfr hlr
    have hgrid : CellGridAdj p p' := by
      dsimp only [CellGridAdj, p']
      have hrow : p'.1.1 = p.1.1 := congrArg Fin.val hsp.2.2.1
      rcases hsp.2.2.2 with ⟨_, hc1, hc2⟩ | ⟨_, hc1, hc2⟩ <;> omega
    have hp_ne : p ≠ p' := fun heq => by
      have hcol : p.2.1 = (Workspace.shiftLR i hi p).2.1 := congrArg (fun x => x.2.1) heq
      rcases hsp.2.2.2 with ⟨_, hc1, hc2⟩ | ⟨_, hc1, hc2⟩ <;> omega
    obtain ⟨w, Y, hw_cell, hY_path, hY_supp⟩ := I.exists_shortest_cell_step W hgrid hp_ne hmem
    have hY_W : ∀ x ∈ Y.support, x ∈ W.verts := fun x hx => by
      rcases hY_supp x hx with rfl | hxp
      · exact W.cell_sub_verts _ _ hw_cell
      · exact W.cell_sub_verts _ _ hxp
    obtain ⟨YG, hYG_path, hYG_supp, hYG_noA, _, _⟩ := I.expand_plane_path_to_G_sublist W Y hY_path hY_W
    have hYG_disk : ∀ x ∈ YG.support, x ∈ I.diskExtVerts W (i + 1) := by
      intro x hx
      rcases hYG_supp x hx with hxY | ⟨F, hF, hxI, a, b, hab, haY, hbY, haP, hbP⟩
      · rcases hY_supp x hxY with rfl | hxp
        · exact (I.mem_diskExtVerts_iff W (i + 1) _).mpr (Or.inl
            ((W.mem_diskVerts_iff (i + 1) _).mpr ⟨i + 1, le_rfl, (W.mem_frameVerts_iff (i + 1) _).mpr ⟨p'.1, p'.2, hsp.1, hw_cell⟩⟩))
        · exact (I.mem_diskExtVerts_iff W (i + 1) _).mpr (Or.inl
            ((W.mem_diskVerts_iff (i + 1) _).mpr ⟨i, by omega, (W.mem_frameVerts_iff i _).mpr ⟨p.1, p.2, hfr, hxp⟩⟩))
      · have ha0 : ∃ a₀ ∈ I.D.ports F, a₀ ∈ W.cell p.1 p.2 := by
          rcases hY_supp a haY with rfl | hap
          · rcases hY_supp b hbY with rfl | hbp
            · exact absurd rfl hab
            · exact ⟨b, hbP, hbp⟩
          · exact ⟨a, haP, hap⟩
        obtain ⟨a₀, ha₀P, ha₀c⟩ := ha0
        have hports_sub : I.D.ports F ⊆ W.diskVerts (i + 1) := by
          intro c hc
          by_cases hca : c = a₀
          · subst hca
            exact (W.mem_diskVerts_iff (i + 1) _).mpr ⟨i, by omega, (W.mem_frameVerts_iff i _).mpr ⟨p.1, p.2, hfr, ha₀c⟩⟩
          · have hadj_ac : I.D.plane.adj.Adj a₀ c := I.flap_ports_adj hF ha₀P hc (Ne.symm hca)
            obtain ⟨r', c', t, hfr', htle, _, hvc'⟩ := W.adj_of_inFrame_lt hi hfr ha₀c hadj_ac
            exact (W.mem_diskVerts_iff (i + 1) c).mpr ⟨t, htle, (W.mem_frameVerts_iff t c).mpr ⟨r', c', hfr', hvc'⟩⟩
        exact (I.mem_diskExtVerts_iff W (i + 1) x).mpr (Or.inr ⟨F, hF, hports_sub, (Finset.mem_sdiff.mp hxI).1⟩)
    exact ⟨⟨p, p', w, Y, YG, hopt, rfl, hfr, hlr, hmem, hsp.1, by rw [hsp.2.1]; exact hlr,
      hw_cell, hY_path, hY_supp, hYG_path, hYG_supp, hYG_noA, hYG_disk⟩⟩
  let sd : ∀ v, v ∈ P.C_set → StepData I W hi P v := fun v hv => Classical.choice (hex_ext v hv)
  -- Key disjointness facts:
  -- (A) `(sd v).p` and `(sd v).p'` are injective on `P.C_set`, and `(sd v₁).Y` is disjoint from `(sd v₂).Y`.
  have hp_inj : ∀ {v₁ v₂ : ℕ} (h1 : v₁ ∈ P.C_set) (h2 : v₂ ∈ P.C_set),
      (sd v₁ h1).p = (sd v₂ h2).p → v₁ = v₂ := by
    intro v₁ v₂ h1 h2 heq
    exact P.noose_uniq (sd v₁ h1).p.1 (sd v₁ h1).p.2 (sd v₁ h1).hfr
      v₁ (Finset.mem_sdiff.mp h1).1 v₂ (Finset.mem_sdiff.mp h2).1
      (sd v₁ h1).hmem (heq ▸ (sd v₂ h2).hmem)
  have hp'_inj : ∀ {v₁ v₂ : ℕ} (h1 : v₁ ∈ P.C_set) (h2 : v₂ ∈ P.C_set),
      (sd v₁ h1).p' = (sd v₂ h2).p' → v₁ = v₂ := by
    intro v₁ v₂ h1 h2 heq
    rw [(sd v₁ h1).hp'_eq, (sd v₂ h2).hp'_eq] at heq
    have sp1 := Workspace.shiftLR_spec hi (sd v₁ h1).hfr (sd v₁ h1).hlr
    have sp2 := Workspace.shiftLR_spec hi (sd v₂ h2).hfr (sd v₂ h2).hlr
    have hrow : (sd v₁ h1).p.1 = (sd v₂ h2).p.1 := by
      have := congrArg Prod.fst heq; rwa [sp1.2.2.1, sp2.2.2.1] at this
    have hcol : (sd v₁ h1).p.2 = (sd v₂ h2).p.2 := by
      have h2eq : (Workspace.shiftLR i hi (sd v₁ h1).p).2.1 = (Workspace.shiftLR i hi (sd v₂ h2).p).2.1 :=
        congrArg (fun x => x.2.1) heq
      rcases sp1.2.2.2 with ⟨_, c1, d1⟩ | ⟨_, c1, d1⟩ <;>
        rcases sp2.2.2.2 with ⟨_, c2, d2⟩ | ⟨_, c2, d2⟩
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)
    exact hp_inj h1 h2 (Prod.ext hrow hcol)
  have hY_disj : ∀ {v₁ v₂ : ℕ} (h1 : v₁ ∈ P.C_set) (h2 : v₂ ∈ P.C_set),
      v₁ ≠ v₂ → ∀ x, x ∈ (sd v₁ h1).Y.support → x ∈ (sd v₂ h2).Y.support → False := by
    intro v₁ v₂ h1 h2 hne x hx1 hx2
    have hpne : (sd v₁ h1).p ≠ (sd v₂ h2).p := fun h => hne (hp_inj h1 h2 h)
    have hp'ne : (sd v₁ h1).p' ≠ (sd v₂ h2).p' := fun h => hne (hp'_inj h1 h2 h)
    rcases (sd v₁ h1).hY_supp x hx1 with hxw1 | hx1p <;>
      rcases (sd v₂ h2).hY_supp x hx2 with hxw2 | hx2p
    · exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hp'ne)
        (hxw1 ▸ (sd v₁ h1).hw_cell) (hxw2 ▸ (sd v₂ h2).hw_cell)
    · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show i + 1 ≠ i by omega))
        ((W.mem_frameVerts_iff (i + 1) _).mpr ⟨_, _, (sd v₁ h1).hfr', hxw1 ▸ (sd v₁ h1).hw_cell⟩)
        ((W.mem_frameVerts_iff i _).mpr ⟨_, _, (sd v₂ h2).hfr, hx2p⟩)
    · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show i ≠ i + 1 by omega))
        ((W.mem_frameVerts_iff i _).mpr ⟨_, _, (sd v₁ h1).hfr, hx1p⟩)
        ((W.mem_frameVerts_iff (i + 1) _).mpr ⟨_, _, (sd v₂ h2).hfr', hxw2 ▸ (sd v₂ h2).hw_cell⟩)
    · exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hpne) hx1p hx2p
  -- (B) `(sd v₁).YG` and `(sd v₂).YG` are completely vertex-disjoint for `v₁ ≠ v₂` (2 + 2 = 4 > 3)!
  have hYG_disj : ∀ {v₁ v₂ : ℕ} (h1 : v₁ ∈ P.C_set) (h2 : v₂ ∈ P.C_set),
      v₁ ≠ v₂ → ∀ x, x ∈ (sd v₁ h1).YG.support → x ∈ (sd v₂ h2).YG.support → False := by
    intro v₁ v₂ h1 h2 hne x hx1 hx2
    have hY_in_G0 : ∀ {v'} (hv' : v' ∈ P.C_set) {y}, y ∈ (sd v' hv').Y.support → y ∈ I.D.G0.verts := by
      intro v' hv' y hy
      rcases (sd v' hv').hY_supp y hy with rfl | hyp
      · exact I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ (sd v' hv').hw_cell)
      · exact I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hyp)
    rcases (sd v₁ h1).hYG_supp x hx1 with hxY1 | ⟨F₁, hF₁, hxI₁, a₁, b₁, hab₁, ha1, hb1, haP1, hbP1⟩
    · rcases (sd v₂ h2).hYG_supp x hx2 with hxY2 | ⟨F₂, _, hxI₂, _⟩
      · exact hY_disj h1 h2 hne x hxY1 hxY2
      · exact (Finset.mem_sdiff.mp hxI₂).2 (hY_in_G0 h1 hxY1)
    · rcases (sd v₂ h2).hYG_supp x hx2 with hxY2 | ⟨F₂, hF₂, hxI₂, a₂, b₂, hab₂, ha2, hb2, haP2, hbP2⟩
      · exact (Finset.mem_sdiff.mp hxI₁).2 (hY_in_G0 h2 hxY2)
      · have hFeq : F₁ = F₂ := by
          obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp hF₁
          obtain ⟨j₂, hj₂, hF₂_eq⟩ := List.mem_iff_getElem.mp hF₂
          by_cases hij : (⟨j₁, hj₁⟩ : Fin I.D.flaps.length) = ⟨j₂, hj₂⟩
          · cases hij; exact hF₂_eq
          · exfalso
            exact (Finset.mem_sdiff.mp hxI₁).2 (I.D.flaps_inter_G0 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hij
              (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxI₁).1, hF₂_eq ▸ (Finset.mem_sdiff.mp hxI₂).1⟩))
        subst hFeq
        exact I.flap_ports_four_false hF₁ hab₁ hab₂ haP1 hbP1 haP2 hbP2
          (fun h => hY_disj h1 h2 hne a₁ ha1 (h ▸ ha2))
          (fun h => hY_disj h1 h2 hne a₁ ha1 (h ▸ hb2))
          (fun h => hY_disj h1 h2 hne b₁ hb1 (h ▸ ha2))
          (fun h => hY_disj h1 h2 hne b₁ hb1 (h ▸ hb2))
  -- (C) Every `x ∈ (sd v).YG` is disjoint from `I.diskExtVerts W (i - 1)`.
  have hYG_not_prev : ∀ {v : ℕ} (hv : v ∈ P.C_set) {x : ℕ},
      x ∈ (sd v hv).YG.support → x ∉ I.diskExtVerts W (i - 1) := by
    intro v hv x hx hxP
    rcases (sd v hv).hYG_supp x hx with hxY | ⟨F, hF, hxI, a, b, hab, haY, hbY, haP, hbP⟩
    · rcases (sd v hv).hY_supp x hxY with rfl | hxp
      · have hxG0 : (sd v hv).w ∈ I.D.G0.verts :=
          I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ (sd v hv).hw_cell)
        rcases (W.mem_diskVerts_iff (i - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hxG0).mp hxP) with ⟨t, ht, hfrt⟩
        exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ i + 1 by omega)) hfrt
          ((W.mem_frameVerts_iff (i + 1) _).mpr ⟨_, _, (sd v hv).hfr', (sd v hv).hw_cell⟩)
      · have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hxp)
        rcases (W.mem_diskVerts_iff (i - 1) x).mp ((I.mem_diskExtVerts_of_mem_G0 W hxG0).mp hxP) with ⟨t, ht, hfrt⟩
        exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ i by omega)) hfrt
          ((W.mem_frameVerts_iff i x).mpr ⟨_, _, (sd v hv).hfr, hxp⟩)
    · rcases (I.mem_diskExtVerts_iff W (i - 1) x).mp hxP with hxD | ⟨F', hF', hsub', hxF'⟩
      · exact (Finset.mem_sdiff.mp hxI).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.diskVerts_sub_verts _ hxD))
      · have hFeq : F = F' := by
          obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp hF
          obtain ⟨j₂, hj₂, hF'_eq⟩ := List.mem_iff_getElem.mp hF'
          by_cases hij : (⟨j₁, hj₁⟩ : Fin I.D.flaps.length) = ⟨j₂, hj₂⟩
          · cases hij; exact hF'_eq
          · exfalso
            exact (Finset.mem_sdiff.mp hxI).2 (I.D.flaps_inter_G0 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hij
              (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxI).1, hF'_eq ▸ hxF'⟩))
        subst hFeq
        have ha0 : ∃ a₀ ∈ I.D.ports F, a₀ ∈ W.cell (sd v hv).p.1 (sd v hv).p.2 := by
          rcases (sd v hv).hY_supp a haY with rfl | hap
          · rcases (sd v hv).hY_supp b hbY with rfl | hbp
            · exact absurd rfl hab
            · exact ⟨b, hbP, hbp⟩
          · exact ⟨a, haP, hap⟩
        obtain ⟨a₀, ha₀P, ha₀c⟩ := ha0
        rcases (W.mem_diskVerts_iff (i - 1) a₀).mp (hsub' ha₀P) with ⟨t, ht, hfrt⟩
        exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ i by omega)) hfrt
          ((W.mem_frameVerts_iff i a₀).mpr ⟨_, _, (sd v hv).hfr, ha₀c⟩)
  -- (D) Every vertex `v' ∈ P.T_set` has `P.M_phys.phi v' ∈ I.diskExtVerts W (i - 1)`.
  have hT_prev : ∀ v' ∈ P.T_set, P.M_phys.phi v' ∈ I.diskExtVerts W (i - 1) := by
    intro v' hv'
    have hv'_V : v' ∈ P.H'.graph.verts := (Finset.mem_inter.mp hv').1
    have hv'_H : v' ∈ P.H.graph.verts := (Finset.mem_inter.mp hv').2
    have hmem_rep : P.M_phys.phi v' ∈ (I.repWitness P.M_G).realization.verts :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v', hv'_V, rfl⟩)
    have hnotC : P.M_phys.phi v' ∉ P.C_set.image P.M_phys.phi := by
      intro hC
      obtain ⟨c, hcC, heq⟩ := Finset.mem_image.mp hC
      have hveq := P.M_phys.phi_inj c (Finset.mem_sdiff.mp hcC).1 v' hv'_V heq
      exact (Finset.mem_sdiff.mp hcC).2 (hveq ▸ hv'_H)
    exact (P.rep_in_prev _ hmem_rep hnotC).2
  -- (E) `(sd v).YG` is disjoint from `P.M_G.varphi a b` whenever `v ≠ a` and `v ≠ b`!
  have hYG_disj_edge : ∀ {v : ℕ} (hv : v ∈ P.C_set) {a b : ℕ} (hab : a < b)
      (hadj : P.H'.graph.adj.Adj a b), v ≠ a → v ≠ b →
      ∀ x, x ∈ (sd v hv).YG.support → x ∈ (P.M_G.varphi a b hab hadj).support → False := by
    intro v hv a b hab hadj hva hvb x hxYG hxE
    have hE_disk : ∀ z ∈ (P.M_G.varphi a b hab hadj).support, z ∈ I.diskExtVerts W i := fun z hz => by
      have hz' : z ∈ (P.M_phys.varphi a b hab hadj).support := by
        simpa [PartialSolution.M_G, liftStarTopoMinor, SimpleGraph.Walk.support_map] using hz
      exact I.starRooted_walk_mem_diskExtVerts W (P.M_phys.varphi a b hab hadj)
        (Finset.mem_inter.mp (P.M_phys.phi_maps a (P.H'.graph.adj_verts a b hadj).1)).2 z hz'
    have hnoG0_hit : ∀ y ∈ (P.M_G.varphi a b hab hadj).support, y ∈ (sd v hv).Y.support → False := by
      intro y hyE hyY
      rcases (sd v hv).hY_supp y hyY with rfl | hyp
      · have hyG0 : (sd v hv).w ∈ I.D.G0.verts :=
          I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ (sd v hv).hw_cell)
        rcases (W.mem_diskVerts_iff i _).mp ((I.mem_diskExtVerts_of_mem_G0 W hyG0).mp (hE_disk _ hyE)) with ⟨t, ht, hfrt⟩
        exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ i + 1 by omega)) hfrt
          ((W.mem_frameVerts_iff (i + 1) _).mpr ⟨_, _, (sd v hv).hfr', (sd v hv).hw_cell⟩)
      · have hyG0 : y ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hyp)
        have hy_rep : y ∈ (I.repWitness P.M_G).realization.verts := by
          have hyR : y ∈ (I.repWalk (P.M_G.varphi a b hab hadj)).support :=
            (I.repWalk_props (P.M_G.varphi a b hab hadj)).2.1 y hyE hyG0
          have hp_mem : (a, b) ∈ P.H'.graph.edgePairs := by
            simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨(P.H'.graph.adj_verts a b hadj).1, (P.H'.graph.adj_verts a b hadj).2⟩, hab, hadj⟩
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a, b), hp_mem, ?_⟩)
          rw [dite_eq_left_of_eq_true (eq_true (show a < b ∧ P.H'.graph.adj.Adj a b from ⟨hab, hadj⟩)),
              List.mem_toFinset]
          exact hyR
        have hy_notP : y ∉ I.diskExtVerts W (i - 1) := fun hP => by
          rcases (W.mem_diskVerts_iff (i - 1) y).mp ((I.mem_diskExtVerts_of_mem_G0 W hyG0).mp hP) with ⟨t, ht, hfrt⟩
          exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ i by omega)) hfrt
            ((W.mem_frameVerts_iff i y).mpr ⟨_, _, (sd v hv).hfr, hyp⟩)
        have hyC : y ∈ P.C_set.image P.M_phys.phi := by
          by_contra hnotC; exact hy_notP (P.rep_in_prev y hy_rep hnotC).2
        obtain ⟨v', hv'C, rfl⟩ := Finset.mem_image.mp hyC
        have hv'eq : v' = v := P.noose_uniq (sd v hv).p.1 (sd v hv).p.2 (sd v hv).hfr
          v' (Finset.mem_sdiff.mp hv'C).1 v (Finset.mem_sdiff.mp hv).1 hyp (sd v hv).hmem
        subst hv'eq
        have hne_a : P.M_phys.phi v' ≠ P.M_G.phi a := fun h => hva (P.M_phys.phi_inj _ (Finset.mem_sdiff.mp hv'C).1 _ (P.H'.graph.adj_verts a b hadj).1 h)
        have hne_b : P.M_phys.phi v' ≠ P.M_G.phi b := fun h => hvb (P.M_phys.phi_inj _ (Finset.mem_sdiff.mp hv'C).1 _ (P.H'.graph.adj_verts a b hadj).2 h)
        have hint : P.M_G.phi v' ∈ (P.M_G.varphi a b hab hadj).support.tail.dropLast := by
          obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hyE
          have hlen := SimpleGraph.Walk.length_support (P.M_G.varphi a b hab hadj)
          have h0 : 0 < idx := by
            by_contra h0'; have : idx = 0 := by omega
            subst this
            exact hne_a (heq.symm.trans (walk_support_zero (P.M_G.varphi a b hab hadj)))
          have hL : idx < (P.M_G.varphi a b hab hadj).length := by
            by_contra hL'; have hidxL : idx = (P.M_G.varphi a b hab hadj).length := by omega
            have hlast : (P.M_G.varphi a b hab hadj).support[idx]'hidx = P.M_G.phi b := by
              have : (P.M_G.varphi a b hab hadj).support[idx]'hidx = (P.M_G.varphi a b hab hadj).support[(P.M_G.varphi a b hab hadj).length]'(by omega) := by congr 1
              rw [this, ← SimpleGraph.Walk.getVert_eq_support_getElem _ le_rfl, SimpleGraph.Walk.getVert_length]
            exact hne_b (heq.symm.trans hlast)
          rw [List.mem_iff_getElem]
          refine ⟨idx - 1, by simp [List.length_dropLast, List.length_tail, hlen]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          have hidx' : idx - 1 + 1 = idx := by omega
          change (P.M_G.varphi a b hab hadj).support[idx - 1 + 1]'(by omega) = P.M_phys.phi v'
          simpa only [hidx'] using heq
        exact P.M_G.intern_avoid_branch a b hab hadj v' (Finset.mem_sdiff.mp hv'C).1 hint
    rcases (sd v hv).hYG_supp x hxYG with hxY | ⟨F, hF, hxI, a₁, b₁, hab₁, ha1, hb1, haP1, hbP1⟩
    · exact hnoG0_hit x hxE hxY
    · have hE_noA : ∀ z ∈ (P.M_G.varphi a b hab hadj).support, z ∉ I.A := fun z hz hzA =>
        I.diskExtVerts_disjoint_A W i (Finset.mem_inter.mpr ⟨hE_disk z hz, hzA⟩)
      have hnot_int_end : ∀ u' ∈ P.H'.graph.verts, P.M_G.phi u' ∉ I.D.interior F := by
        intro u' hu' hu'I
        by_cases hu'C : u' ∈ P.C_set
        · obtain ⟨_, _, _, _, hmc⟩ := P.cellOfOpt_spec hu'C
          exact (Finset.mem_sdiff.mp hu'I).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hmc))
        · have hu'T : u' ∈ P.T_set := Finset.mem_inter.mpr ⟨hu', by
            by_contra hnotH; exact hu'C (Finset.mem_sdiff.mpr ⟨hu', hnotH⟩)⟩
          have hu'P : P.M_phys.phi u' ∈ I.diskExtVerts W (i - 1) := hT_prev u' hu'T
          rcases (I.mem_diskExtVerts_iff W (i - 1) _).mp hu'P with hD | ⟨F', hF', hsub', hF'v⟩
          · exact (Finset.mem_sdiff.mp hu'I).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.diskVerts_sub_verts _ hD))
          · have hFeq : F = F' := by
              obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp hF
              obtain ⟨j₂, hj₂, hF'_eq⟩ := List.mem_iff_getElem.mp hF'
              by_cases hij : (⟨j₁, hj₁⟩ : Fin I.D.flaps.length) = ⟨j₂, hj₂⟩
              · cases hij; exact hF'_eq
              · exfalso
                exact (Finset.mem_sdiff.mp hu'I).2 (I.D.flaps_inter_G0 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hij
                  (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu'I).1, hF'_eq ▸ hF'v⟩))
            subst hFeq
            have ha0 : ∃ a₀ ∈ I.D.ports F, a₀ ∈ W.cell (sd v hv).p.1 (sd v hv).p.2 := by
              rcases (sd v hv).hY_supp a₁ ha1 with rfl | hap
              · rcases (sd v hv).hY_supp b₁ hb1 with rfl | hbp
                · exact absurd rfl hab₁
                · exact ⟨b₁, hbP1, hbp⟩
              · exact ⟨a₁, haP1, hap⟩
            obtain ⟨a₀, ha₀P, ha₀c⟩ := ha0
            rcases (W.mem_diskVerts_iff (i - 1) a₀).mp (hsub' ha₀P) with ⟨t, ht, hfrt⟩
            exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ i by omega)) hfrt
              ((W.mem_frameVerts_iff i a₀).mpr ⟨_, _, (sd v hv).hfr, ha₀c⟩)
      obtain ⟨q₁, q₂, hqne, hq1E, hq2E, hq1P, hq2P⟩ :=
        I.flap_entry_exit_ports hF (P.M_G.varphi a b hab hadj) (P.M_G.varphi_isPath a b hab hadj)
          hE_noA (hnot_int_end a (P.H'.graph.adj_verts a b hadj).1)
          (hnot_int_end b (P.H'.graph.adj_verts a b hadj).2) ⟨x, hxE, hxI⟩
      exact I.flap_ports_four_false hF hab₁ hqne haP1 hbP1 hq1P hq2P
        (fun h => hnoG0_hit q₁ hq1E (h ▸ ha1))
        (fun h => hnoG0_hit q₂ hq2E (h ▸ ha1))
        (fun h => hnoG0_hit q₁ hq1E (h ▸ hb1))
        (fun h => hnoG0_hit q₂ hq2E (h ▸ hb1))
  -- (F) `(sd v).YG` avoids `P.M_phys.phi u'` for EVERY `u' ∈ P.H'.graph.verts` with `u' ≠ v`.
  have hYG_avoid_phi : ∀ {v : ℕ} (hv : v ∈ P.C_set) {u' : ℕ} (hu' : u' ∈ P.H'.graph.verts),
      u' ≠ v → P.M_phys.phi u' ∉ (sd v hv).YG.support := by
    intro v hv u' hu' hne hmem
    by_cases hu'C : u' ∈ P.C_set
    · exact hYG_disj hv hu'C hne.symm (P.M_phys.phi u') hmem (sd u' hu'C).YG.start_mem_support
    · have hu'T : u' ∈ P.T_set := Finset.mem_inter.mpr ⟨hu', by
        by_contra hnotH; exact hu'C (Finset.mem_sdiff.mpr ⟨hu', hnotH⟩)⟩
      exact hYG_not_prev hv hmem (hT_prev u' hu'T)
  -- (G) `(sd v).w` avoids `P.M_G.varphi a b` for EVERY edge `(a, b)` of `P.H'`.
  have hw_avoid_old_edge : ∀ {v : ℕ} (hv : v ∈ P.C_set) {a b : ℕ} (hab : a < b)
      (hadj : P.H'.graph.adj.Adj a b), (sd v hv).w ∉ (P.M_G.varphi a b hab hadj).support := by
    intro v hv a b hab hadj hmem
    have hE_disk : (sd v hv).w ∈ I.diskExtVerts W i := by
      have hz' : (sd v hv).w ∈ (P.M_phys.varphi a b hab hadj).support := by
        simpa [PartialSolution.M_G, liftStarTopoMinor, SimpleGraph.Walk.support_map] using hmem
      exact I.starRooted_walk_mem_diskExtVerts W (P.M_phys.varphi a b hab hadj)
        (Finset.mem_inter.mp (P.M_phys.phi_maps a (P.H'.graph.adj_verts a b hadj).1)).2 _ hz'
    have hwG0 : (sd v hv).w ∈ I.D.G0.verts :=
      I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ (sd v hv).hw_cell)
    rcases (W.mem_diskVerts_iff i _).mp ((I.mem_diskExtVerts_of_mem_G0 W hwG0).mp hE_disk) with ⟨t, ht, hfrt⟩
    exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ i + 1 by omega)) hfrt
      ((W.mem_frameVerts_iff (i + 1) _).mpr ⟨_, _, (sd v hv).hfr', (sd v hv).hw_cell⟩)
  -- Step 2: Define the new branch map `phi'` and new edge walks `W_G a b`.
  let phi' : ℕ → ℕ := fun v => if hv : v ∈ P.C_set then (sd v hv).w else P.M_phys.phi v
  have hphi'_T : ∀ v ∈ P.T_set, phi' v = P.M_phys.phi v := fun v hv => by
    have hnotC : v ∉ P.C_set := fun hC => (Finset.mem_sdiff.mp hC).2 (Finset.mem_inter.mp hv).2
    dsimp only [phi']; rw [dite_eq_right_of_eq_false (eq_false hnotC)]
  have hphi'_C : ∀ v (hv : v ∈ P.C_set), phi' v = (sd v hv).w := fun v hv => by
    dsimp only [phi']; rw [dite_eq_left_of_eq_true (eq_true hv)]
  have hphi'_maps : ∀ v ∈ P.H'.graph.verts, phi' v ∈ (I.starRooted W (i + 1)).graph.verts := by
    intro v hv
    by_cases hvC : v ∈ P.C_set
    · rw [hphi'_C v hvC]
      have hwD := (sd v hvC).hYG_disk _ (sd v hvC).YG.end_mem_support
      exact Finset.mem_inter.mpr
        ⟨(I.plane_verts_sub_G (W.verts_sub (W.cell_sub_verts _ _ (sd v hvC).hw_cell))).1, hwD⟩
    · have hvT : v ∈ P.T_set := Finset.mem_inter.mpr ⟨hv, by
        by_contra hnotH; exact hvC (Finset.mem_sdiff.mpr ⟨hv, hnotH⟩)⟩
      rw [hphi'_T v hvT]
      have hmaps := Finset.mem_inter.mp (P.M_phys.phi_maps v hv)
      exact Finset.mem_inter.mpr ⟨hmaps.1, I.diskExtVerts_mono W (by omega) hmaps.2⟩
  -- Build spliced simple `I.G`-paths for each edge `(a, b)` of `P.H'`.
  have hedge_walk : ∀ (a b : ℕ) (hab : a < b) (hadj : P.H'.graph.adj.Adj a b),
      ∃ W_G : I.G.graph.adj.Walk (phi' a) (phi' b),
        W_G.IsPath ∧
        (∀ x ∈ W_G.support,
          x ∈ (P.M_G.varphi a b hab hadj).support ∨
          (∃ ha : a ∈ P.C_set, x ∈ (sd a ha).YG.support) ∨
          (∃ hb : b ∈ P.C_set, x ∈ (sd b hb).YG.support)) ∧
        (∀ x ∈ W_G.support, x ∈ I.diskExtVerts W (i + 1)) := by
    intro a b hab hadj
    have hE_disk : ∀ x ∈ (P.M_G.varphi a b hab hadj).support, x ∈ I.diskExtVerts W (i + 1) := fun x hx => by
      have hz' : x ∈ (P.M_phys.varphi a b hab hadj).support := by
        simpa [PartialSolution.M_G, liftStarTopoMinor, SimpleGraph.Walk.support_map] using hx
      exact I.diskExtVerts_mono W (by omega) (I.starRooted_walk_mem_diskExtVerts W (P.M_phys.varphi a b hab hadj)
        (Finset.mem_inter.mp (P.M_phys.phi_maps a (P.H'.graph.adj_verts a b hadj).1)).2 x hz')
    let eWalk : I.G.graph.adj.Walk (P.M_phys.phi a) (P.M_phys.phi b) :=
      (P.M_G.varphi a b hab hadj).copy rfl rfl
    have heWalk_supp : eWalk.support = (P.M_G.varphi a b hab hadj).support := by
      dsimp only [eWalk]; exact SimpleGraph.Walk.support_copy _ _ _
    by_cases haC : a ∈ P.C_set <;> by_cases hbC : b ∈ P.C_set
    · let raw : I.G.graph.adj.Walk (sd a haC).w (sd b hbC).w :=
        ((sd a haC).YG.reverse.append eWalk).append (sd b hbC).YG
      let W_G := raw.toPath.1.copy (hphi'_C a haC).symm (hphi'_C b hbC).symm
      refine ⟨W_G, by
        dsimp only [W_G]
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
        exact raw.toPath.2.support_nodup, ?_, ?_⟩
      · intro x hx
        dsimp only [W_G] at hx
        rw [SimpleGraph.Walk.support_copy] at hx
        have hx' := SimpleGraph.Walk.support_toPath_subset_support raw hx
        dsimp only [raw] at hx'
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx'
        rcases hx' with h1 | h2
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at h1
          rcases h1 with h1a | h1b
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1a
            exact Or.inr (Or.inl ⟨haC, h1a⟩)
          · exact Or.inl (heWalk_supp ▸ List.mem_of_mem_tail h1b)
        · exact Or.inr (Or.inr ⟨hbC, List.mem_of_mem_tail h2⟩)
      · intro x hx
        dsimp only [W_G] at hx
        rw [SimpleGraph.Walk.support_copy] at hx
        have hx' := SimpleGraph.Walk.support_toPath_subset_support raw hx
        dsimp only [raw] at hx'
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx'
        rcases hx' with h1 | h2
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at h1
          rcases h1 with h1a | h1b
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1a
            exact (sd a haC).hYG_disk x h1a
          · exact hE_disk x (heWalk_supp ▸ List.mem_of_mem_tail h1b)
        · exact (sd b hbC).hYG_disk x (List.mem_of_mem_tail h2)
    · have hbT : b ∈ P.T_set := Finset.mem_inter.mpr ⟨(P.H'.graph.adj_verts a b hadj).2, by
        by_contra hnotH; exact hbC (Finset.mem_sdiff.mpr ⟨(P.H'.graph.adj_verts a b hadj).2, hnotH⟩)⟩
      let raw : I.G.graph.adj.Walk (sd a haC).w (P.M_phys.phi b) :=
        (sd a haC).YG.reverse.append eWalk
      let W_G := raw.toPath.1.copy (hphi'_C a haC).symm (hphi'_T b hbT).symm
      refine ⟨W_G, by
        dsimp only [W_G]
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
        exact raw.toPath.2.support_nodup, ?_, ?_⟩
      · intro x hx
        dsimp only [W_G] at hx
        rw [SimpleGraph.Walk.support_copy] at hx
        have hx' := SimpleGraph.Walk.support_toPath_subset_support raw hx
        dsimp only [raw] at hx'
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx'
        rcases hx' with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          exact Or.inr (Or.inl ⟨haC, h1⟩)
        · exact Or.inl (heWalk_supp ▸ List.mem_of_mem_tail h2)
      · intro x hx
        dsimp only [W_G] at hx
        rw [SimpleGraph.Walk.support_copy] at hx
        have hx' := SimpleGraph.Walk.support_toPath_subset_support raw hx
        dsimp only [raw] at hx'
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx'
        rcases hx' with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          exact (sd a haC).hYG_disk x h1
        · exact hE_disk x (heWalk_supp ▸ List.mem_of_mem_tail h2)
    · have haT : a ∈ P.T_set := Finset.mem_inter.mpr ⟨(P.H'.graph.adj_verts a b hadj).1, by
        by_contra hnotH; exact haC (Finset.mem_sdiff.mpr ⟨(P.H'.graph.adj_verts a b hadj).1, hnotH⟩)⟩
      let raw : I.G.graph.adj.Walk (P.M_phys.phi a) (sd b hbC).w :=
        eWalk.append (sd b hbC).YG
      let W_G := raw.toPath.1.copy (hphi'_T a haT).symm (hphi'_C b hbC).symm
      refine ⟨W_G, by
        dsimp only [W_G]
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
        exact raw.toPath.2.support_nodup, ?_, ?_⟩
      · intro x hx
        dsimp only [W_G] at hx
        rw [SimpleGraph.Walk.support_copy] at hx
        have hx' := SimpleGraph.Walk.support_toPath_subset_support raw hx
        dsimp only [raw] at hx'
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx'
        rcases hx' with h1 | h2
        · exact Or.inl (heWalk_supp ▸ h1)
        · exact Or.inr (Or.inr ⟨hbC, List.mem_of_mem_tail h2⟩)
      · intro x hx
        dsimp only [W_G] at hx
        rw [SimpleGraph.Walk.support_copy] at hx
        have hx' := SimpleGraph.Walk.support_toPath_subset_support raw hx
        dsimp only [raw] at hx'
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx'
        rcases hx' with h1 | h2
        · exact hE_disk x (heWalk_supp ▸ h1)
        · exact (sd b hbC).hYG_disk x (List.mem_of_mem_tail h2)
    · have haT : a ∈ P.T_set := Finset.mem_inter.mpr ⟨(P.H'.graph.adj_verts a b hadj).1, by
        by_contra hnotH; exact haC (Finset.mem_sdiff.mpr ⟨(P.H'.graph.adj_verts a b hadj).1, hnotH⟩)⟩
      have hbT : b ∈ P.T_set := Finset.mem_inter.mpr ⟨(P.H'.graph.adj_verts a b hadj).2, by
        by_contra hnotH; exact hbC (Finset.mem_sdiff.mpr ⟨(P.H'.graph.adj_verts a b hadj).2, hnotH⟩)⟩
      let W_G := eWalk.copy (hphi'_T a haT).symm (hphi'_T b hbT).symm
      refine ⟨W_G, by
        dsimp only [W_G]
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy, heWalk_supp]
        exact (P.M_G.varphi_isPath a b hab hadj).support_nodup, ?_, ?_⟩
      · intro x hx; dsimp only [W_G] at hx; rw [SimpleGraph.Walk.support_copy, heWalk_supp] at hx; exact Or.inl hx
      · intro x hx; dsimp only [W_G] at hx; rw [SimpleGraph.Walk.support_copy, heWalk_supp] at hx; exact hE_disk x hx
  -- Lift each `W_G` to `(I.starRooted W (i + 1)).graph`.
  have hstar_walk : ∀ (a b : ℕ) (hab : a < b) (hadj : P.H'.graph.adj.Adj a b),
      ∃ w' : (I.starRooted W (i + 1)).graph.adj.Walk (phi' a) (phi' b),
        w'.support = (hedge_walk a b hab hadj).choose.support :=
    fun a b hab hadj => I.lift_walk_to_starRooted W (hedge_walk a b hab hadj).choose
      (hedge_walk a b hab hadj).choose_spec.2.2
  -- Helper: internal vertices of a path are distinct from its endpoints.
  have hmem_intern_ne : ∀ {G : FinSimpleGraph} {u v : ℕ} (w : G.adj.Walk u v) (hw : w.IsPath)
      {x : ℕ}, x ∈ w.support.tail.dropLast → x ∈ w.support ∧ x ≠ u ∧ x ≠ v := by
    intro G u v w hw x hx
    have hx_supp : x ∈ w.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hx
    have hlen := SimpleGraph.Walk.length_support w
    have hlen_td : w.support.tail.dropLast.length = w.length - 1 := by
      rw [List.length_dropLast, List.length_tail, hlen]; omega
    have hget : w.support[idx + 1]'(by omega) = x := by
      rw [List.getElem_dropLast, List.getElem_tail] at heq; exact heq
    have hne_u : x ≠ u := fun h => by
      have h0 : w.support[0]'(by omega) = u := walk_support_zero w
      have := (List.Nodup.getElem_inj_iff hw.support_nodup).mp (hget.trans (h.trans h0.symm)); omega
    have hne_v : x ≠ v := fun h => by
      have hL : w.support[w.length]'(by omega) = v := by
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem w le_rfl, SimpleGraph.Walk.getVert_length]
      have := (List.Nodup.getElem_inj_iff hw.support_nodup).mp (hget.trans (h.trans hL.symm)); omega
    exact ⟨hx_supp, hne_u, hne_v⟩
  -- Build `M_phys' : RootedTopoMinor P.H' (I.starRooted W (i + 1))`.
  have hphi'_inj : ∀ u ∈ P.H'.graph.verts, ∀ v ∈ P.H'.graph.verts, phi' u = phi' v → u = v := by
    intro u hu v hv heq
    by_cases huC : u ∈ P.C_set <;> by_cases hvC : v ∈ P.C_set
    · rw [hphi'_C u huC, hphi'_C v hvC] at heq
      have hp'eq : (sd u huC).p' = (sd v hvC).p' := by
        by_contra hne
        exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne)
          (sd u huC).hw_cell (heq ▸ (sd v hvC).hw_cell)
      exact hp'_inj huC hvC hp'eq
    · exfalso
      have hvT : v ∈ P.T_set := Finset.mem_inter.mpr ⟨hv, by by_contra h; exact hvC (Finset.mem_sdiff.mpr ⟨hv, h⟩)⟩
      rw [hphi'_C u huC, hphi'_T v hvT] at heq
      exact hYG_not_prev huC (sd u huC).YG.end_mem_support (heq ▸ hT_prev v hvT)
    · exfalso
      have huT : u ∈ P.T_set := Finset.mem_inter.mpr ⟨hu, by by_contra h; exact huC (Finset.mem_sdiff.mpr ⟨hu, h⟩)⟩
      rw [hphi'_T u huT, hphi'_C v hvC] at heq
      exact hYG_not_prev hvC (sd v hvC).YG.end_mem_support (heq.symm ▸ hT_prev u huT)
    · have huT : u ∈ P.T_set := Finset.mem_inter.mpr ⟨hu, by by_contra h; exact huC (Finset.mem_sdiff.mpr ⟨hu, h⟩)⟩
      have hvT : v ∈ P.T_set := Finset.mem_inter.mpr ⟨hv, by by_contra h; exact hvC (Finset.mem_sdiff.mpr ⟨hv, h⟩)⟩
      rw [hphi'_T u huT, hphi'_T v hvT] at heq
      exact P.M_phys.phi_inj u hu v hv heq
  let M_phys' : RootedTopoMinor P.H' (I.starRooted W (i + 1)) :=
    { phi := phi'
      phi_maps := hphi'_maps
      phi_inj := hphi'_inj
      phi_roots := fun r hr => by
        have hrT : r ∈ P.T_set := by
          have h1 := P.H'_sd.1; rw [h1] at hr
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1, P.H.roots_sub (Finset.mem_inter.mp hr).2⟩
        rw [hphi'_T r hrT]
        have hpr := P.M_phys.phi_roots r hr
        exact ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hpr.1).1,
          I.diskExtVerts_mono W (by omega) (Finset.mem_inter.mp hpr.1).2⟩, hpr.2⟩
      varphi := fun a b hab hadj => (hstar_walk a b hab hadj).choose
      varphi_isPath := fun a b hab hadj => by
        rw [SimpleGraph.Walk.isPath_def, (hstar_walk a b hab hadj).choose_spec]
        exact (hedge_walk a b hab hadj).choose_spec.1.support_nodup
      intern_avoid_branch := fun a b hab hadj h hh hmem => by
        rw [(hstar_walk a b hab hadj).choose_spec] at hmem
        obtain ⟨hx_supp, hne_a, hne_b⟩ := hmem_intern_ne _ (hedge_walk a b hab hadj).choose_spec.1 hmem
        have hh_nea : h ≠ a := fun heq => hne_a (congrArg phi' heq)
        have hh_neb : h ≠ b := fun heq => hne_b (congrArg phi' heq)
        rcases (hedge_walk a b hab hadj).choose_spec.2.1 _ hx_supp with hOld | ⟨haC, hYa⟩ | ⟨hbC, hYb⟩
        · by_cases hhC : h ∈ P.C_set
          · rw [hphi'_C h hhC] at hOld; exact hw_avoid_old_edge hhC hab hadj hOld
          · have hhT : h ∈ P.T_set := Finset.mem_inter.mpr ⟨hh, by by_contra hH; exact hhC (Finset.mem_sdiff.mpr ⟨hh, hH⟩)⟩
            rw [hphi'_T h hhT] at hOld
            have hnea' : P.M_G.phi h ≠ P.M_G.phi a := fun heq => hh_nea (P.M_phys.phi_inj h hh a (P.H'.graph.adj_verts a b hadj).1 heq)
            have hneb' : P.M_G.phi h ≠ P.M_G.phi b := fun heq => hh_neb (P.M_phys.phi_inj h hh b (P.H'.graph.adj_verts a b hadj).2 heq)
            have hint : P.M_G.phi h ∈ (P.M_G.varphi a b hab hadj).support.tail.dropLast := by
              obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hOld
              have hlen := SimpleGraph.Walk.length_support (P.M_G.varphi a b hab hadj)
              have h0 : 0 < idx := by
                by_contra h0'; have : idx = 0 := by omega
                subst this; exact hnea' (heq.symm.trans (walk_support_zero (P.M_G.varphi a b hab hadj)))
              have hL : idx < (P.M_G.varphi a b hab hadj).length := by
                by_contra hL'; have hidxL : idx = (P.M_G.varphi a b hab hadj).length := by omega
                have hlast : (P.M_G.varphi a b hab hadj).support[idx]'hidx = P.M_G.phi b := by
                  have : (P.M_G.varphi a b hab hadj).support[idx]'hidx = (P.M_G.varphi a b hab hadj).support[(P.M_G.varphi a b hab hadj).length]'(by omega) := by congr 1
                  rw [this, ← SimpleGraph.Walk.getVert_eq_support_getElem _ le_rfl, SimpleGraph.Walk.getVert_length]
                exact hneb' (heq.symm.trans hlast)
              rw [List.mem_iff_getElem]
              refine ⟨idx - 1, by simp [List.length_dropLast, List.length_tail, hlen]; omega, ?_⟩
              rw [List.getElem_dropLast, List.getElem_tail]
              have hidx' : idx - 1 + 1 = idx := by omega
              change (P.M_G.varphi a b hab hadj).support[idx - 1 + 1]'(by omega) = P.M_phys.phi h
              simpa only [hidx'] using heq
            exact P.M_G.intern_avoid_branch a b hab hadj h hh hint
        · by_cases hhC : h ∈ P.C_set
          · rw [hphi'_C h hhC] at hYa
            exact hYG_disj haC hhC hh_nea.symm _ hYa (sd h hhC).YG.end_mem_support
          · have hhT : h ∈ P.T_set := Finset.mem_inter.mpr ⟨hh, by by_contra hH; exact hhC (Finset.mem_sdiff.mpr ⟨hh, hH⟩)⟩
            rw [hphi'_T h hhT] at hYa; exact hYG_avoid_phi haC hh hh_nea hYa
        · by_cases hhC : h ∈ P.C_set
          · rw [hphi'_C h hhC] at hYb
            exact hYG_disj hbC hhC hh_neb.symm _ hYb (sd h hhC).YG.end_mem_support
          · have hhT : h ∈ P.T_set := Finset.mem_inter.mpr ⟨hh, by by_contra hH; exact hhC (Finset.mem_sdiff.mpr ⟨hh, hH⟩)⟩
            rw [hphi'_T h hhT] at hYb; exact hYG_avoid_phi hbC hh hh_neb hYb
      intern_disjoint := fun u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1 hx2 => by
        rw [(hstar_walk u₁ v₁ h1 ha1).choose_spec] at hx1
        rw [(hstar_walk u₂ v₂ h2 ha2).choose_spec] at hx2
        obtain ⟨hx1_s, hx1_u, hx1_v⟩ := hmem_intern_ne _ (hedge_walk u₁ v₁ h1 ha1).choose_spec.1 hx1
        obtain ⟨hx2_s, hx2_u, hx2_v⟩ := hmem_intern_ne _ (hedge_walk u₂ v₂ h2 ha2).choose_spec.1 hx2
        have hC_no_share : ∀ {c : ℕ}, c ∈ P.C_set → (c = u₁ ∨ c = v₁) → (c = u₂ ∨ c = v₂) → False := by
          intro c hcC h1c h2c
          obtain ⟨w0, _, huniq⟩ := P.cList_unique_neighbor hcC
          rcases h1c with rfl | rfl <;> rcases h2c with rfl | rfl
          · exact hne (Prod.ext rfl ((huniq v₁ ha1).trans (huniq v₂ ha2).symm))
          · have := (huniq v₁ ha1).trans (huniq u₂ ha2.symm).symm; omega
          · have := (huniq u₁ ha1.symm).trans (huniq v₂ ha2).symm; omega
          · exact hne (Prod.ext ((huniq u₁ ha1.symm).trans (huniq u₂ ha2.symm).symm) rfl)
        rcases (hedge_walk u₁ v₁ h1 ha1).choose_spec.2.1 x hx1_s with h1Old | ⟨hu1C, h1Y⟩ | ⟨hv1C, h1Y⟩ <;>
          rcases (hedge_walk u₂ v₂ h2 ha2).choose_spec.2.1 x hx2_s with h2Old | ⟨hu2C, h2Y⟩ | ⟨hv2C, h2Y⟩
        · have hx_not_old_end : ∀ {a b : ℕ} (hab : a < b) (hadj : P.H'.graph.adj.Adj a b),
              x ≠ phi' a → x ≠ phi' b →
              x ∈ (P.M_G.varphi a b hab hadj).support →
              x ∈ (P.M_G.varphi a b hab hadj).support.tail.dropLast ∨
              (∃ ha : a ∈ P.C_set, x = P.M_phys.phi a) ∨
              (∃ hb : b ∈ P.C_set, x = P.M_phys.phi b) := by
            intro a b hab hadj hna hnb hxE
            by_cases hxa : x = P.M_G.phi a
            · right; left
              by_cases haC : a ∈ P.C_set
              · exact ⟨haC, hxa⟩
              · have haT : a ∈ P.T_set := Finset.mem_inter.mpr ⟨(P.H'.graph.adj_verts a b hadj).1, by
                  by_contra hH; exact haC (Finset.mem_sdiff.mpr ⟨(P.H'.graph.adj_verts a b hadj).1, hH⟩)⟩
                exact absurd (hxa.trans (hphi'_T a haT).symm) hna
            · by_cases hxb : x = P.M_G.phi b
              · right; right
                by_cases hbC : b ∈ P.C_set
                · exact ⟨hbC, hxb⟩
                · have hbT : b ∈ P.T_set := Finset.mem_inter.mpr ⟨(P.H'.graph.adj_verts a b hadj).2, by
                    by_contra hH; exact hbC (Finset.mem_sdiff.mpr ⟨(P.H'.graph.adj_verts a b hadj).2, hH⟩)⟩
                  exact absurd (hxb.trans (hphi'_T b hbT).symm) hnb
              · left
                obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hxE
                have hlen := SimpleGraph.Walk.length_support (P.M_G.varphi a b hab hadj)
                have h0 : 0 < idx := by
                  by_contra h0'; have : idx = 0 := by omega
                  subst this; exact hxa (heq.symm.trans (walk_support_zero (P.M_G.varphi a b hab hadj)))
                have hL : idx < (P.M_G.varphi a b hab hadj).length := by
                  by_contra hL'; have hidxL : idx = (P.M_G.varphi a b hab hadj).length := by omega
                  have hlast : (P.M_G.varphi a b hab hadj).support[idx]'hidx = P.M_G.phi b := by
                    have : (P.M_G.varphi a b hab hadj).support[idx]'hidx = (P.M_G.varphi a b hab hadj).support[(P.M_G.varphi a b hab hadj).length]'(by omega) := by congr 1
                    rw [this, ← SimpleGraph.Walk.getVert_eq_support_getElem _ le_rfl, SimpleGraph.Walk.getVert_length]
                  exact hxb (heq.symm.trans hlast)
                rw [List.mem_iff_getElem]
                refine ⟨idx - 1, by simp [List.length_dropLast, List.length_tail, hlen]; omega, ?_⟩
                rw [List.getElem_dropLast, List.getElem_tail]
                have hidx' : idx - 1 + 1 = idx := by omega
                simpa only [hidx'] using heq
          rcases hx_not_old_end h1 ha1 hx1_u hx1_v h1Old with h1i | ⟨hu1C, rfl⟩ | ⟨hv1C, rfl⟩
          · rcases hx_not_old_end h2 ha2 hx2_u hx2_v h2Old with h2i | ⟨hu2C, rfl⟩ | ⟨hv2C, rfl⟩
            · exact P.M_G.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x h1i h2i
            · exact P.M_G.intern_avoid_branch u₁ v₁ h1 ha1 u₂ (Finset.mem_sdiff.mp hu2C).1 h1i
            · exact P.M_G.intern_avoid_branch u₁ v₁ h1 ha1 v₂ (Finset.mem_sdiff.mp hv2C).1 h1i
          · rcases hx_not_old_end h2 ha2 hx2_u hx2_v h2Old with h2i | ⟨hu2C, heq⟩ | ⟨hv2C, heq⟩
            · exact P.M_G.intern_avoid_branch u₂ v₂ h2 ha2 u₁ (Finset.mem_sdiff.mp hu1C).1 h2i
            · have := P.M_phys.phi_inj u₁ (Finset.mem_sdiff.mp hu1C).1 u₂ (Finset.mem_sdiff.mp hu2C).1 heq
              exact hC_no_share hu1C (Or.inl rfl) (Or.inl this)
            · have := P.M_phys.phi_inj u₁ (Finset.mem_sdiff.mp hu1C).1 v₂ (Finset.mem_sdiff.mp hv2C).1 heq
              exact hC_no_share hu1C (Or.inl rfl) (Or.inr this)
          · rcases hx_not_old_end h2 ha2 hx2_u hx2_v h2Old with h2i | ⟨hu2C, heq⟩ | ⟨hv2C, heq⟩
            · exact P.M_G.intern_avoid_branch u₂ v₂ h2 ha2 v₁ (Finset.mem_sdiff.mp hv1C).1 h2i
            · have := P.M_phys.phi_inj v₁ (Finset.mem_sdiff.mp hv1C).1 u₂ (Finset.mem_sdiff.mp hu2C).1 heq
              exact hC_no_share hv1C (Or.inr rfl) (Or.inl this)
            · have := P.M_phys.phi_inj v₁ (Finset.mem_sdiff.mp hv1C).1 v₂ (Finset.mem_sdiff.mp hv2C).1 heq
              exact hC_no_share hv1C (Or.inr rfl) (Or.inr this)
        · exact hYG_disj_edge hu2C h1 ha1 (fun h => hC_no_share hu2C (Or.inl h) (Or.inl rfl))
            (fun h => hC_no_share hu2C (Or.inr h) (Or.inl rfl)) x h2Y h1Old
        · exact hYG_disj_edge hv2C h1 ha1 (fun h => hC_no_share hv2C (Or.inl h) (Or.inr rfl))
            (fun h => hC_no_share hv2C (Or.inr h) (Or.inr rfl)) x h2Y h1Old
        · exact hYG_disj_edge hu1C h2 ha2 (fun h => hC_no_share hu1C (Or.inl rfl) (Or.inl h))
            (fun h => hC_no_share hu1C (Or.inl rfl) (Or.inr h)) x h1Y h2Old
        · exact hYG_disj hu1C hu2C (fun h => hC_no_share hu1C (Or.inl rfl) (Or.inl h)) x h1Y h2Y
        · exact hYG_disj hu1C hv2C (fun h => hC_no_share hu1C (Or.inl rfl) (Or.inr h)) x h1Y h2Y
        · exact hYG_disj_edge hv1C h2 ha2 (fun h => hC_no_share hv1C (Or.inr rfl) (Or.inl h))
            (fun h => hC_no_share hv1C (Or.inr rfl) (Or.inr h)) x h1Y h2Old
        · exact hYG_disj hv1C hu2C (fun h => hC_no_share hv1C (Or.inr rfl) (Or.inl h)) x h1Y h2Y
        · exact hYG_disj hv1C hv2C (fun h => hC_no_share hv1C (Or.inr rfl) (Or.inr h)) x h1Y h2Y }
  -- Step 3: Verify `rep_in_prev`, `new_in_lr`, `noose_uniq`, `out_sub` for `M_phys'`.
  have hrep_in_prev' : ∀ x ∈ (I.repWitness (I.liftStarTopoMinor W (i + 1) M_phys')).realization.verts,
      x ∉ (P.H'.graph.verts \ P.H.graph.verts).image M_phys'.phi →
      1 ≤ i + 1 ∧ x ∈ I.diskExtVerts W i := by
    intro x hx hxNotC
    refine ⟨by omega, ?_⟩
    rcases Finset.mem_union.mp hx with hxT | hxE
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxT
      by_cases hvC : v ∈ P.C_set
      · exact absurd (Finset.mem_image.mpr ⟨v, hvC, rfl⟩) hxNotC
      · have hvT : v ∈ P.T_set := Finset.mem_inter.mpr ⟨hv, by by_contra hH; exact hvC (Finset.mem_sdiff.mpr ⟨hv, hH⟩)⟩
        change phi' v ∈ I.diskExtVerts W i
        rw [hphi'_T v hvT]
        exact I.diskExtVerts_mono W (by omega) (hT_prev v hvT)
    · obtain ⟨⟨a, b⟩, _, hxp⟩ := Finset.mem_biUnion.mp hxE
      split_ifs at hxp with hp
      · have hx_rep : x ∈ (I.repWalk ((I.liftStarTopoMinor W (i + 1) M_phys').varphi a b hp.1 hp.2)).support :=
          List.mem_toFinset.mp hxp
        let W_G := (hedge_walk a b hp.1 hp.2).choose
        have hw_eq : (I.liftStarTopoMinor W (i + 1) M_phys').varphi a b hp.1 hp.2 = W_G := by
          apply SimpleGraph.Walk.ext_support
          simp only [liftStarTopoMinor, SimpleGraph.Walk.support_map, M_phys']
          simpa [W_G] using (hstar_walk a b hp.1 hp.2).choose_spec
        rw [hw_eq] at hx_rep
        have hx_WG : x ∈ W_G.support := (I.repWalk_props W_G).1 x hx_rep
        have hYG_rep_in : ∀ {v : ℕ} (hv : v ∈ P.C_set), x ∈ (sd v hv).YG.support → x ∈ I.diskExtVerts W i := by
          intro v hv hxYG
          rcases (sd v hv).hYG_supp x hxYG with hxY | ⟨F, hF, hxI, a₁, b₁, hab₁, ha1, hb1, haP1, hbP1⟩
          · rcases (sd v hv).hY_supp x hxY with rfl | hxp_c
            · exact absurd (Finset.mem_image.mpr ⟨v, hv, hphi'_C v hv⟩) hxNotC
            · exact (I.mem_diskExtVerts_iff W i x).mpr (Or.inl
                ((W.mem_diskVerts_iff i x).mpr ⟨i, le_rfl, (W.mem_frameVerts_iff i x).mpr ⟨_, _, (sd v hv).hfr, hxp_c⟩⟩))
          · exfalso
            have hnot_end : ∀ u' ∈ P.H'.graph.verts, phi' u' ∉ I.D.interior F := by
              intro u' hu' hu'I
              by_cases hu'C : u' ∈ P.C_set
              · rw [hphi'_C u' hu'C] at hu'I
                exact (Finset.mem_sdiff.mp hu'I).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ (sd u' hu'C).hw_cell))
              · have hu'T : u' ∈ P.T_set := Finset.mem_inter.mpr ⟨hu', by by_contra hH; exact hu'C (Finset.mem_sdiff.mpr ⟨hu', hH⟩)⟩
                rw [hphi'_T u' hu'T] at hu'I
                rcases (I.mem_diskExtVerts_iff W (i - 1) _).mp (hT_prev u' hu'T) with hD | ⟨F', hF', hsub', hF'v⟩
                · exact (Finset.mem_sdiff.mp hu'I).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.diskVerts_sub_verts _ hD))
                · have hFeq : F = F' := by
                    obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp hF
                    obtain ⟨j₂, hj₂, hF'_eq⟩ := List.mem_iff_getElem.mp hF'
                    by_cases hij : (⟨j₁, hj₁⟩ : Fin I.D.flaps.length) = ⟨j₂, hj₂⟩
                    · cases hij; exact hF'_eq
                    · exfalso
                      exact (Finset.mem_sdiff.mp hu'I).2 (I.D.flaps_inter_G0 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hij
                        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu'I).1, hF'_eq ▸ hF'v⟩))
                  subst hFeq
                  have ha0 : ∃ a₀ ∈ I.D.ports F, a₀ ∈ W.cell (sd v hv).p.1 (sd v hv).p.2 := by
                    rcases (sd v hv).hY_supp a₁ ha1 with rfl | hap
                    · rcases (sd v hv).hY_supp b₁ hb1 with rfl | hbp
                      · exact absurd rfl hab₁
                      · exact ⟨b₁, hbP1, hbp⟩
                    · exact ⟨a₁, haP1, hap⟩
                  obtain ⟨a₀, ha₀P, ha₀c⟩ := ha0
                  rcases (W.mem_diskVerts_iff (i - 1) a₀).mp (hsub' ha₀P) with ⟨t, ht, hfrt⟩
                  exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ i by omega)) hfrt
                    ((W.mem_frameVerts_iff i a₀).mpr ⟨_, _, (sd v hv).hfr, ha₀c⟩)
            have hnoA_WG : ∀ a' ∈ I.A, ∀ z ∈ F.verts, s(a', z) ∉ W_G.edges := fun a' ha' _ _ he =>
              I.diskExtVerts_disjoint_A W (i + 1) (Finset.mem_inter.mpr
                ⟨(hedge_walk a b hp.1 hp.2).choose_spec.2.2 a' (W_G.fst_mem_support_of_mem_edges he), ha'⟩)
            exact (I.repWalk_props W_G).2.2.2.2 F hF (hedge_walk a b hp.1 hp.2).choose_spec.1
              (hnot_end a (P.H'.graph.adj_verts a b hp.2).1)
              (hnot_end b (P.H'.graph.adj_verts a b hp.2).2)
              hnoA_WG x hx_rep hxI
        rcases (hedge_walk a b hp.1 hp.2).choose_spec.2.1 x hx_WG with hOld | ⟨haC, hYa⟩ | ⟨hbC, hYb⟩
        · have hx' : x ∈ (P.M_phys.varphi a b hp.1 hp.2).support := by
            simpa [PartialSolution.M_G, liftStarTopoMinor, SimpleGraph.Walk.support_map] using hOld
          exact I.starRooted_walk_mem_diskExtVerts W (P.M_phys.varphi a b hp.1 hp.2)
            (Finset.mem_inter.mp (P.M_phys.phi_maps a (P.H'.graph.adj_verts a b hp.2).1)).2 x hx'
        · exact hYG_rep_in haC hYa
        · exact hYG_rep_in hbC hYb
      · simp at hxp
  let P' : I.PartialSolution W (i + 1) η :=
    { H := P.H
      H' := P.H'
      H_size := P.H_size
      TP_size := P.TP_size
      H'_sd := P.H'_sd
      M_phys := M_phys'
      out := P.out
      rep_in_prev := hrep_in_prev'
      new_in_lr := fun v hv =>
        ⟨(sd v hv).p'.1, (sd v hv).p'.2, (sd v hv).hfr', (sd v hv).hlr', by
          change phi' v ∈ W.cell (sd v hv).p'.1 (sd v hv).p'.2
          rw [hphi'_C v hv]; exact (sd v hv).hw_cell⟩
      noose_uniq := fun r c hfr v₁ hv₁ v₂ hv₂ hm₁ hm₂ => by
        change phi' v₁ ∈ W.cell r c at hm₁
        change phi' v₂ ∈ W.cell r c at hm₂
        have hmem_C : ∀ v ∈ P.H'.graph.verts, phi' v ∈ W.cell r c → v ∈ P.C_set := fun v hv hmc => by
          by_contra hnotC
          have hvT : v ∈ P.T_set := Finset.mem_inter.mpr ⟨hv, by by_contra hH; exact hnotC (Finset.mem_sdiff.mpr ⟨hv, hH⟩)⟩
          rw [hphi'_T v hvT] at hmc
          have hG0 : P.M_phys.phi v ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hmc)
          rcases (W.mem_diskVerts_iff (i - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp (hT_prev v hvT)) with ⟨t, ht, hfrt⟩
          exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ i + 1 by omega)) hfrt
            ((W.mem_frameVerts_iff (i + 1) _).mpr ⟨r, c, hfr, hmc⟩)
        have h1C := hmem_C v₁ hv₁ hm₁
        have h2C := hmem_C v₂ hv₂ hm₂
        rw [hphi'_C v₁ h1C] at hm₁; rw [hphi'_C v₂ h2C] at hm₂
        have hp1 : (sd v₁ h1C).p' = (r, c) := by
          by_contra hne
          exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) (sd v₁ h1C).hw_cell hm₁
        have hp2 : (sd v₂ h2C).p' = (r, c) := by
          by_contra hne
          exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) (sd v₂ h2C).hw_cell hm₂
        exact hp'_inj h1C h2C (hp1.trans hp2.symm)
      out_sub := fun v hv a ha => by
        have hvT : v ∈ P.T_set := (Finset.mem_sdiff.mp hv).1
        change a ∈ I.A ∧ I.G.graph.adj.Adj a (phi' v)
        rw [hphi'_T v hvT]
        exact P.out_sub v hv a ha }
  -- Step 4: Verify `P'.cList = P.cList` (via `Workspace.frameLt_shiftLR_iff`) and `camera` equality!
  have hcList_eq : P'.cList = P.cList := by
    have hperm : P'.cList.Perm P.cList := by
      rw [List.perm_ext_iff_of_nodup P'.cList_nodup P.cList_nodup]
      intro v; rw [P'.mem_cList, P.mem_cList]; rfl
    have hpw_P' : P'.cList.Pairwise (fun u v => P.cKey u < P.cKey v) := by
      rw [List.pairwise_iff_getElem]
      intro k₁ k₂ hk₁ hk₂ hlt
      have hm₁ : P'.cList[k₁]'hk₁ ∈ P.C_set := P'.mem_cList.mp (List.getElem_mem hk₁)
      have hm₂ : P'.cList[k₂]'hk₂ ∈ P.C_set := P'.mem_cList.mp (List.getElem_mem hk₂)
      have hopt1' : P'.cellOfOpt (P'.cList[k₁]'hk₁) = some (sd _ hm₁).p' :=
        P'.cellOfOpt_eq_of_mem_cell hm₁ (by change phi' _ ∈ _; rw [hphi'_C _ hm₁]; exact (sd _ hm₁).hw_cell)
      have hopt2' : P'.cellOfOpt (P'.cList[k₂]'hk₂) = some (sd _ hm₂).p' :=
        P'.cellOfOpt_eq_of_mem_cell hm₂ (by change phi' _ ∈ _; rw [hphi'_C _ hm₂]; exact (sd _ hm₂).hw_cell)
      have hflt' : Workspace.frameLt q (i + 1) (sd _ hm₁).p' (sd _ hm₂).p' :=
        (P'.cList_frameLt hk₁ hk₂ hopt1' hopt2').mp hlt
      rw [(sd _ hm₁).hp'_eq, (sd _ hm₂).hp'_eq] at hflt'
      have hflt : Workspace.frameLt q i (sd _ hm₁).p (sd _ hm₂).p :=
        (Workspace.frameLt_shiftLR_iff hi (sd _ hm₁).hfr (sd _ hm₂).hfr (sd _ hm₁).hlr (sd _ hm₂).hlr).mp hflt'
      have hkey_lt := (Workspace.frameLt_iff_frameKey_lt (sd _ hm₁).hfr (sd _ hm₂).hfr).mp hflt
      unfold PartialSolution.cKey
      rw [(sd _ hm₁).hopt, (sd _ hm₂).hopt]; exact hkey_lt
    have hpw_P : P.cList.Pairwise (fun u v => P.cKey u < P.cKey v) := by
      rw [List.pairwise_iff_getElem]
      intro k₁ k₂ hk₁ hk₂ hlt
      exact P.cList_strict_order hk₁ hk₂ hlt
    exact List.Perm.eq_of_pairwise
      (fun u hu v hv h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
      hpw_P' hpw_P hperm
  exact ⟨P', rfl, rfl, rfl, hphi'_T,
    I.camera_eq_of_eq_parts W P' P rfl rfl rfl hcList_eq hphi'_T⟩

/-- Monotonicity of snapshot collections (`[FLPSZ, Lemma 13.1]`):
for every `i + 1 < q`, `col_{i,η} ⊆ col_{i+1,η}`. -/
public theorem snapshotCol_mono (I : FlpszInstance) {q i η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hi : i + 1 < q) :
    I.snapshotCol W i η ⊆ I.snapshotCol W (i + 1) η := by
  classical
  intro σ hσ
  simp only [snapshotCol, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  obtain ⟨P, rfl⟩ := hσ
  obtain ⟨P', _, _, _, _, hcam⟩ := I.lemma_13_1_monotone W hi P
  exact ⟨P', hcam⟩

/-- Iterated monotonicity of snapshot collections: for `i₁ ≤ i₂ < q`, `col_{i₁,η} ⊆ col_{i₂,η}`. -/
public theorem snapshotCol_mono_le (I : FlpszInstance) {q i₁ i₂ η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hle : i₁ ≤ i₂) (h2q : i₂ < q) :
    I.snapshotCol W i₁ η ⊆ I.snapshotCol W i₂ η := by
  induction i₂ with
  | zero =>
    have h0 : i₁ = 0 := by omega
    subst h0; exact Finset.Subset.rfl
  | succ k ih =>
    by_cases heq : i₁ = k + 1
    · subst heq; exact Finset.Subset.rfl
    · exact Finset.Subset.trans (ih (by omega) (by omega)) (I.snapshotCol_mono W h2q)

/-- **Corollary 13.1** (`[FLPSZ, Corollary 13.1]`):
for `1 ≤ j₁ ≤ j₂ ≤ q / lam` (`1 ≤ lam`, `lam ∣ q`), `album W lam η j₁ ⊆ album W lam η j₂`. -/
public theorem album_mono (I : FlpszInstance) {q lam η j₁ j₂ : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hlam : 1 ≤ lam) (hdvd : lam ∣ q)
    (h1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) (h2 : j₂ ≤ q / lam) :
    I.album W lam η j₁ ⊆ I.album W lam η j₂ := by
  have hmul : j₂ * lam ≤ q := by
    calc j₂ * lam ≤ (q / lam) * lam := Nat.mul_le_mul_right lam h2
      _ = q := Nat.div_mul_cancel hdvd
  have hj2_pos : 1 ≤ j₂ * lam := by
    have : 1 * 1 ≤ j₂ * lam := Nat.mul_le_mul (by omega) hlam
    omega
  exact I.snapshotCol_mono_le W (by have := Nat.mul_le_mul_right lam hle; omega) (by omega)

/-! ## Part 3: Lemma 13.2 — Existence of a `μ`-Redundancy Stamp (`c = 33`) -/

/-- **Lemma 13.2** (`[FLPSZ, Lemma 13.2]`, explicit constant **`c = 33`**):
if `(I.t + I.δ_star) ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (33 * η) * (2 * μ) < q / lam - μ + 1`,
then the `(η, lam)`-album has a `μ`-redundancy stamp `s`. -/
public theorem lemma_13_2 (I : FlpszInstance) {q lam η μ : ℕ}
    (W : Workspace I.D.plane (2 * q))
    (ht : 1 ≤ I.t) (hδ : 1 ≤ I.δ_star) (hη : 2 ≤ η)
    (hR : I.G.roots.card ≤ I.δ_star)
    (hlam : 1 ≤ lam) (hμ : 1 ≤ μ) (hdvd : lam ∣ q)
    (hq : (I.t + I.δ_star) ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (33 * η) * (2 * μ) <
      q / lam - μ + 1) :
    ∃ s, I.IsRedundantStamp W lam η μ s := by
  classical
  set N := Fintype.card (CanonicalSnapshot I η)
  have hN_le : N ≤ (I.t + I.δ_star) ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (33 * η) :=
    I.card_canonicalSnapshot_le ht hδ hη hR
  have hbound : (N + 1) * μ ≤ q / lam := by
    have hLHS_ge : 2 ≤ (I.t + I.δ_star) ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (33 * η) * (2 * μ) := by
      have hp1 : 1 ≤ (I.t + I.δ_star) ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) := Nat.one_le_pow _ _ (by omega)
      have hp2 : 1 ≤ η ^ (33 * η) := Nat.one_le_pow _ _ (by omega)
      have hp12 : 1 ≤ (I.t + I.δ_star) ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (33 * η) := by nlinarith
      nlinarith
    have h1 : N * (2 * μ) < q / lam - μ + 1 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (2 * μ) hN_le) hq
    have h2 : N * μ ≤ N * (2 * μ) := Nat.mul_le_mul_left N (by omega)
    have hq_ge : μ + 2 ≤ q / lam := by omega
    have h3 : N * μ < q / lam - μ + 1 := lt_of_le_of_lt h2 h1
    have h4 : N * μ + μ ≤ q / lam := by omega
    linarith
  by_contra hno
  push Not at hno
  -- For every `k ≤ N`, block `[1 + k * μ, (k + 1) * μ]` cannot be constant, so card grows by ≥ 1!
  have hgrow : ∀ k ≤ N + 1, k ≤ (I.album W lam η (1 + k * μ)).card ∨ k = N + 1 ∧ N + 1 ≤ (I.album W lam η ((N + 1) * μ)).card := by
    intro k
    induction k with
    | zero => intro _; left; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := by omega
      have hbase : k ≤ (I.album W lam η (1 + k * μ)).card := by
        rcases ih (by omega) with h | ⟨heq, _⟩
        · exact h
        · omega
      set s := 1 + k * μ
      have hs1 : 1 ≤ s := by omega
      have hsend : s + μ - 1 = (k + 1) * μ := by dsimp [s]; ring_nf; omega
      have hsend_le : s + μ - 1 ≤ q / lam := by
        rw [hsend]
        exact le_trans (Nat.mul_le_mul_right μ (show k + 1 ≤ N + 1 by omega)) hbound
      have hnot_eq : I.album W lam η (s + μ - 1) ≠ I.album W lam η s := by
        intro heq
        refine hno s ⟨hs1, hsend_le, fun j hj1 hj2 => ?_⟩
        have hsub1 := I.album_mono W (η := η) hlam hdvd hs1 hj1 (le_trans hj2 hsend_le)
        have hsub2 := I.album_mono W (η := η) hlam hdvd (le_trans hs1 hj1) hj2 hsend_le
        rw [heq] at hsub2
        exact Finset.Subset.antisymm hsub2 hsub1
      have hssub : I.album W lam η s ⊂ I.album W lam η (s + μ - 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨I.album_mono W (η := η) hlam hdvd hs1 (by omega) hsend_le, hnot_eq.symm⟩
      have hcard_lt : (I.album W lam η s).card < (I.album W lam η (s + μ - 1)).card :=
        Finset.card_lt_card hssub
      by_cases hlast : k + 1 = N + 1
      · right; refine ⟨hlast, ?_⟩
        rw [← hlast, ← hsend]; omega
      · left
        have hnext_le : 1 + (k + 1) * μ ≤ q / lam := by
          have : 1 + (k + 1) * μ ≤ (N + 1) * μ := by
            have hk2 : k + 2 ≤ N + 1 := by omega
            have : (k + 1) * μ + 1 ≤ (k + 1) * μ + μ := by omega
            have hmul : (k + 1) * μ + μ = (k + 2) * μ := by ring
            have hle2 := Nat.mul_le_mul_right μ hk2
            omega
          exact le_trans this hbound
        have hmono_next := Finset.card_le_card (I.album_mono W (η := η) hlam hdvd (by omega) (show s + μ - 1 ≤ 1 + (k + 1) * μ by omega) hnext_le)
        omega
  rcases hgrow (N + 1) le_rfl with h | ⟨_, h⟩
  · have hle := Finset.card_le_univ (I.album W lam η (1 + (N + 1) * μ))
    have : (Finset.univ : Finset (CanonicalSnapshot I η)).card = N := Finset.card_univ
    omega
  · have hle := Finset.card_le_univ (I.album W lam η ((N + 1) * μ))
    have : (Finset.univ : Finset (CanonicalSnapshot I η)).card = N := Finset.card_univ
    omega

/-! ## Part 4: Observation 13.1 — Terminal-Free Frame in a Redundant Album (`c' = 13`) -/

/-- Extended frame bands separated by at least `3` album steps (`3 ≤ lam`, `j₁ + 3 ≤ j₂`,
`j₂ * lam + (lam - 1) < q`) are completely disjoint. -/
public theorem extRegion_frameBand_disjoint (I : FlpszInstance) {q lam j₁ j₂ : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hlam : 3 ≤ lam)
    (hj1 : 1 ≤ j₁) (hsep : j₁ + 3 ≤ j₂) (hj2 : j₂ * lam + (lam - 1) < q) :
    Disjoint (I.extRegion (W.frameBandVerts (j₁ * lam) (lam - 1)))
             (I.extRegion (W.frameBandVerts (j₂ * lam) (lam - 1))) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  -- Helper: any vertex in `U_k = W.frameBandVerts (j * lam) (lam - 1)` lies in `Frame[t]` for `|(j*lam) - t| ≤ lam - 1`.
  have hband_frame : ∀ {j y : ℕ}, 1 ≤ j → y ∈ W.frameBandVerts (j * lam) (lam - 1) →
      ∃ t, j * lam - (lam - 1) ≤ t ∧ t ≤ j * lam + (lam - 1) ∧ y ∈ W.frameVerts t := fun {j y} _ hy => by
    rcases (W.mem_frameBandVerts_iff (j * lam) (lam - 1) y).mp hy with ⟨t, h1, h2, hfr⟩
    exact ⟨t, h1, h2, hfr⟩
  have hsep_frames : ∀ {t₁ t₂ : ℕ},
      t₁ ≤ j₁ * lam + (lam - 1) → j₂ * lam - (lam - 1) ≤ t₂ → t₁ + 3 ≤ t₂ := by
    intro t₁ t₂ h1 h2
    have hmul : (j₁ + 3) * lam ≤ j₂ * lam := Nat.mul_le_mul_right lam hsep
    have h1' : j₁ * lam + 3 * lam ≤ j₂ * lam := by linarith
    omega
  have hband_disj : ∀ y, y ∈ W.frameBandVerts (j₁ * lam) (lam - 1) →
      y ∈ W.frameBandVerts (j₂ * lam) (lam - 1) → False := by
    intro y hy1 hy2
    obtain ⟨t₁, _, ht1, hfr1⟩ := hband_frame hj1 hy1
    obtain ⟨t₂, ht2, _, hfr2⟩ := hband_frame (by omega) hy2
    have hgap := hsep_frames ht1 ht2
    exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t₁ ≠ t₂ by omega)) hfr1 hfr2
  -- Helper: no flap `F` can touch both `U₁` and `U₂` (since ports are `I.D.plane`-adjacent, `|t₁ - t₂| ≤ 1`).
  have hflap_disj : ∀ F ∈ I.D.flaps,
      (F.verts ∩ W.frameBandVerts (j₁ * lam) (lam - 1)).Nonempty →
      (F.verts ∩ W.frameBandVerts (j₂ * lam) (lam - 1)).Nonempty → False := by
    intro F hF ⟨a, ha⟩ ⟨b, hb⟩
    rcases Finset.mem_inter.mp ha with ⟨haF, haU1⟩
    rcases Finset.mem_inter.mp hb with ⟨hbF, hbU2⟩
    have haP : a ∈ I.D.ports F := Finset.mem_inter.mpr
      ⟨haF, I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts _ _ haU1)⟩
    have hbP : b ∈ I.D.ports F := Finset.mem_inter.mpr
      ⟨hbF, I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts _ _ hbU2)⟩
    obtain ⟨t₁, _, ht1, hfr1⟩ := hband_frame hj1 haU1
    obtain ⟨t₂, ht2, _, hfr2⟩ := hband_frame (by omega) hbU2
    have hgap := hsep_frames ht1 ht2
    have hab : a ≠ b := fun h => hband_disj a haU1 (h ▸ hbU2)
    have hadj_ab : I.D.plane.adj.Adj a b := I.flap_ports_adj hF haP hbP hab
    rcases (W.mem_frameVerts_iff t₁ a).mp hfr1 with ⟨r₁, c₁, hfr_c1, hac1⟩
    have ht1_lt : t₁ + 1 < q := by omega
    obtain ⟨r', c', t', hfr', ht'le, _, hbc'⟩ := W.adj_of_inFrame_lt (p := (r₁, c₁)) ht1_lt hfr_c1 hac1 hadj_ab
    have ht'eq : t' = t₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (W.frameVerts_disjoint hne)
        ((W.mem_frameVerts_iff t' b).mpr ⟨r', c', hfr', hbc'⟩) hfr2
    omega
  -- Helper: if `F ∈ I.D.flaps` touches `U₁` and `x ∈ F.verts ∩ U₂`, then `F` touches both `U₁` and `U₂`!
  rcases (I.mem_extRegion_iff _ x).mp hx1 with hxU1 | ⟨F₁, hF₁, hne1, hxF1⟩ <;>
    rcases (I.mem_extRegion_iff _ x).mp hx2 with hxU2 | ⟨F₂, hF₂, hne2, hxF2⟩
  · exact hband_disj x hxU1 hxU2
  · exact hflap_disj F₂ hF₂ ⟨x, Finset.mem_inter.mpr ⟨hxF2, hxU1⟩⟩ hne2
  · exact hflap_disj F₁ hF₁ hne1 ⟨x, Finset.mem_inter.mpr ⟨hxF1, hxU2⟩⟩
  · by_cases hxG0 : x ∈ I.D.G0.verts
    · obtain ⟨a₁, ha1⟩ := hne1
      obtain ⟨a₂, ha2⟩ := hne2
      rcases Finset.mem_inter.mp ha1 with ⟨ha1F, ha1U1⟩
      rcases Finset.mem_inter.mp ha2 with ⟨ha2F, ha2U2⟩
      obtain ⟨t₁, _, ht1, hfr1⟩ := hband_frame hj1 ha1U1
      obtain ⟨t₂, ht2, _, hfr2⟩ := hband_frame (by omega) ha2U2
      have hgap := hsep_frames ht1 ht2
      have ha1P : a₁ ∈ I.D.ports F₁ := Finset.mem_inter.mpr
        ⟨ha1F, I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts _ _ ha1U1)⟩
      have hxP1 : x ∈ I.D.ports F₁ := Finset.mem_inter.mpr ⟨hxF1, hxG0⟩
      have ha2P : a₂ ∈ I.D.ports F₂ := Finset.mem_inter.mpr
        ⟨ha2F, I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts _ _ ha2U2)⟩
      have hxP2 : x ∈ I.D.ports F₂ := Finset.mem_inter.mpr ⟨hxF2, hxG0⟩
      have htx1 : ∃ tx, tx ≤ t₁ + 1 ∧ x ∈ W.frameVerts tx := by
        by_cases hxa : x = a₁
        · exact ⟨t₁, by omega, hxa ▸ hfr1⟩
        · rcases (W.mem_frameVerts_iff t₁ a₁).mp hfr1 with ⟨r₁, c₁, hfr_c1, hac1⟩
          have ht1_lt : t₁ + 1 < q := by omega
          obtain ⟨r', c', tx, hfrx, htxle, _, hxc'⟩ :=
            W.adj_of_inFrame_lt (p := (r₁, c₁)) ht1_lt hfr_c1 hac1 (I.flap_ports_adj hF₁ ha1P hxP1 (Ne.symm hxa))
          exact ⟨tx, htxle, (W.mem_frameVerts_iff tx x).mpr ⟨r', c', hfrx, hxc'⟩⟩
      obtain ⟨tx, htx_le, hfrx⟩ := htx1
      by_cases hxa2 : x = a₂
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show tx ≠ t₂ by omega)) hfrx (hxa2 ▸ hfr2)
      · rcases (W.mem_frameVerts_iff tx x).mp hfrx with ⟨rx, cx, hfr_cx, hxc⟩
        have htx_lt : tx + 1 < q := by omega
        obtain ⟨r', c', t', hfr', ht'le, _, ha2c'⟩ :=
          W.adj_of_inFrame_lt (p := (rx, cx)) htx_lt hfr_cx hxc (I.flap_ports_adj hF₂ hxP2 ha2P hxa2)
        have ht'eq : t' = t₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (W.frameVerts_disjoint hne)
            ((W.mem_frameVerts_iff t' a₂).mpr ⟨r', c', hfr', ha2c'⟩) hfr2
        omega
    · -- `x ∈ I.D.interior F₁ ∩ I.D.interior F₂`, so `F₁ = F₂`, hence `F₁` touches both `U₁` and `U₂`!
      have hFeq : F₁ = F₂ := by
        obtain ⟨j₁', hj₁', rfl⟩ := List.mem_iff_getElem.mp hF₁
        obtain ⟨j₂', hj₂', hF₂_eq⟩ := List.mem_iff_getElem.mp hF₂
        by_cases hij : (⟨j₁', hj₁'⟩ : Fin I.D.flaps.length) = ⟨j₂', hj₂'⟩
        · cases hij; exact hF₂_eq
        · exfalso
          exact hxG0 (I.D.flaps_inter_G0 ⟨j₁', hj₁'⟩ ⟨j₂', hj₂'⟩ hij
            (Finset.mem_inter.mpr ⟨hxF1, hF₂_eq ▸ hxF2⟩))
      subst hFeq
      exact hflap_disj F₁ hF₁ hne1 hne2

open Classical in
/-- Helper: for any single witness `M : RootedTopoMinor H I.G` with `|E(H)| + is(H) ≤ I.δ_star`,
the set of "bad" vertices (terminals of `M` plus `M.realization`-neighbors of `I.A`) has
cardinality at most `2 * I.δ_star * (I.t + 1)`. -/
private theorem badVerts_card_le (I : FlpszInstance) {H : RootedGraph}
    (hH : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ I.δ_star)
    (M : RootedTopoMinor H I.G) :
    (M.terminals ∪ M.realization.verts.filter fun x => ∃ a ∈ I.A, M.realization.adj.Adj a x).card ≤
      2 * I.δ_star * (I.t + 1) := by
  have hV_le : H.graph.verts.card ≤ 2 * H.graph.edgePairs.card + H.graph.isolatedVerts.card := by
    have hsplit : H.graph.verts = H.graph.isolatedVerts ∪ (H.graph.verts \ H.graph.isolatedVerts) :=
      (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hnoniso : (H.graph.verts \ H.graph.isolatedVerts) ⊆
        H.graph.edgePairs.image Prod.fst ∪ H.graph.edgePairs.image Prod.snd := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvV, hvNotIso⟩
      simp only [FinSimpleGraph.isolatedVerts, Finset.mem_filter, hvV, true_and, not_forall, Classical.not_not] at hvNotIso
      obtain ⟨w, _, hadj⟩ := hvNotIso
      have hne := H.graph.adj.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v, w), by
          simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hvV, (H.graph.adj_verts v w hadj).2⟩, hlt, hadj⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w, v), by
          simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(H.graph.adj_verts v w hadj).2, hvV⟩, hgt, hadj.symm⟩, rfl⟩)
    calc H.graph.verts.card
        ≤ H.graph.isolatedVerts.card + (H.graph.verts \ H.graph.isolatedVerts).card := by
          conv_lhs => rw [hsplit]
          exact Finset.card_union_le _ _
      _ ≤ H.graph.isolatedVerts.card +
          (H.graph.edgePairs.image Prod.fst ∪ H.graph.edgePairs.image Prod.snd).card :=
          Nat.add_le_add_left (Finset.card_le_card hnoniso) _
      _ ≤ H.graph.isolatedVerts.card +
          ((H.graph.edgePairs.image Prod.fst).card + (H.graph.edgePairs.image Prod.snd).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ H.graph.isolatedVerts.card + (H.graph.edgePairs.card + H.graph.edgePairs.card) :=
          Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
      _ = 2 * H.graph.edgePairs.card + H.graph.isolatedVerts.card := by omega
  have hterm_le : M.terminals.card ≤ 2 * I.δ_star :=
    le_trans Finset.card_image_le (le_trans hV_le (by omega))
  let S_nbr := M.realization.verts.filter fun x => ∃ a ∈ I.A, M.realization.adj.Adj a x
  let T_tags : Finset ((ℕ × (ℕ × ℕ)) × Bool) := (I.A ×ˢ H.graph.edgePairs) ×ˢ ({false, true} : Finset Bool)
  have htag : ∀ x ∈ S_nbr,
      ∃ tag ∈ T_tags,
        ∃ (hp : tag.1.2.1 < tag.1.2.2 ∧ H.graph.adj.Adj tag.1.2.1 tag.1.2.2),
          let w := M.varphi tag.1.2.1 tag.1.2.2 hp.1 hp.2
          ∃ (k : ℕ) (hk : k < w.support.length), w.support[k]'hk = tag.1.1 ∧
            ((tag.2 = false ∧ ∃ h0 : 0 < k, w.support[k - 1]'(by omega) = x) ∨
             (tag.2 = true ∧ ∃ hL : k + 1 < w.support.length, w.support[k + 1]'hL = x)) := by
    intro x hx
    obtain ⟨_, a, haA, e, hp, he⟩ := Finset.mem_filter.mp hx
    let w := M.varphi e.1 e.2 hp.1 hp.2
    obtain ⟨idx, hidx, he_eq⟩ := List.mem_iff_getElem.mp he
    have hidx_lt : idx < w.length := by rwa [SimpleGraph.Walk.length_edges] at hidx
    have hlen := SimpleGraph.Walk.length_support w
    have hge := SimpleGraph.Walk.getElem_edges (p := w) (i := idx) hidx
    rw [SimpleGraph.Walk.getVert_eq_support_getElem w (by omega),
        SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)] at hge
    rw [hge] at he_eq
    have he_mem : e ∈ H.graph.edgePairs := by
      simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp.1, hp.2⟩
    rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨((a, e), true), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨haA, he_mem⟩, by simp⟩,
        hp, idx, ?_, h1, Or.inr ⟨rfl, ?_, h2⟩⟩
      · dsimp only; exact show idx < w.support.length by omega
      · dsimp only; exact show idx + 1 < w.support.length by omega
    · refine ⟨((a, e), false), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨haA, he_mem⟩, by simp⟩,
        hp, idx + 1, ?_, h2, Or.inl ⟨rfl, by omega, by simpa using h1⟩⟩
      · dsimp only; exact show idx + 1 < w.support.length by omega
  let f : ℕ → (ℕ × (ℕ × ℕ)) × Bool := fun x =>
    if hx : x ∈ S_nbr then (htag x hx).choose else ((0, (0, 0)), false)
  have hf_maps : Set.MapsTo f (S_nbr : Set ℕ) (T_tags : Set ((ℕ × (ℕ × ℕ)) × Bool)) := by
    intro x hx
    have hx' : x ∈ S_nbr := Finset.mem_coe.mp hx
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hx')]
    exact Finset.mem_coe.mpr (htag x hx').choose_spec.1
  have hf_inj : Set.InjOn f (S_nbr : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ S_nbr := Finset.mem_coe.mp hx₁
    have hx₂' : x₂ ∈ S_nbr := Finset.mem_coe.mp hx₂
    dsimp only [f] at heq
    rw [dite_eq_left_of_eq_true (eq_true hx₁'), dite_eq_left_of_eq_true (eq_true hx₂')] at heq
    have sp1 := (htag x₁ hx₁').choose_spec.2
    have sp2 := (htag x₂ hx₂').choose_spec.2
    rw [heq] at sp1
    obtain ⟨hp, k₁, hk₁, ha1, hdir1⟩ := sp1
    obtain ⟨_, k₂, hk₂, ha2, hdir2⟩ := sp2
    have hk_eq : k₁ = k₂ :=
      (List.Nodup.getElem_inj_iff (M.varphi_isPath _ _ hp.1 hp.2).support_nodup).mp (ha1.trans ha2.symm)
    subst hk_eq
    rcases hdir1 with ⟨hb1, _, hx1e⟩ | ⟨hb1, _, hx1e⟩ <;>
      rcases hdir2 with ⟨hb2, _, hx2e⟩ | ⟨hb2, _, hx2e⟩
    · exact hx1e.symm.trans hx2e
    · exact absurd (hb1.symm.trans hb2) (by decide)
    · exact absurd (hb1.symm.trans hb2) (by decide)
    · exact hx1e.symm.trans hx2e
  have hnbr_le : S_nbr.card ≤ 2 * I.δ_star * I.t := by
    have hcard : S_nbr.card ≤ T_tags.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
    dsimp only [T_tags] at hcard
    rw [Finset.card_product, Finset.card_product] at hcard
    have hbool : ({false, true} : Finset Bool).card = 2 := by decide
    rw [hbool] at hcard
    have hA : I.A.card ≤ I.t := I.A_card
    have hE : H.graph.edgePairs.card ≤ I.δ_star := by omega
    calc S_nbr.card ≤ I.A.card * H.graph.edgePairs.card * 2 := hcard
      _ ≤ I.t * I.δ_star * 2 := by nlinarith
      _ = 2 * I.δ_star * I.t := by ring
  calc (M.terminals ∪ S_nbr).card
      ≤ M.terminals.card + S_nbr.card := Finset.card_union_le _ _
    _ ≤ 2 * I.δ_star + 2 * I.δ_star * I.t := Nat.add_le_add hterm_le hnbr_le
    _ = 2 * I.δ_star * (I.t + 1) := by ring

/-- Canonical isomorphism representation of a `δ⋆`-folio rooted graph on `Fin (2 * I.δ_star)`. -/
private structure CanonicalFolioGraph (I : FlpszInstance) where
  n : Fin (2 * I.δ_star + 1)
  E : Finset {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1}
  R : Finset (Fin (2 * I.δ_star))
  lab : Fin (2 * I.δ_star) → Option (Fin I.G.roots.card)

private def CanonicalFolioGraph.equivProd (I : FlpszInstance) :
    CanonicalFolioGraph I ≃
      Fin (2 * I.δ_star + 1) ×
      Finset {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1} ×
      Finset (Fin (2 * I.δ_star)) ×
      (Fin (2 * I.δ_star) → Option (Fin I.G.roots.card)) where
  toFun g := (g.n, g.E, g.R, g.lab)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

/-- Folio-wide **Observation 13.1** (`[FLPSZ, Observation 13.1]`, explicit
constant **`c' = 13`**, with `j ∈ {s + 1, …, s + μ - 2}`):
for any iso-invariant folio solution `S : FolioSolution I` (meaning isomorphic graphs in
`InDeltaFolio I.δ_star I.G` share the same realization vertices and edges, i.e., `S` chooses one
witness per isomorphism class as in `[FLPSZ]`), there exists `j ∈ {s + 1, …, s + μ - 2}` such
that `S` is `(j * lam, lam - 1)`-terminal-free! -/
public theorem observation_13_1 (I : FlpszInstance) {q lam η μ s : ℕ}
    (W : Workspace I.D.plane (2 * q))
    (ht : 1 ≤ I.t) (hδ : 1 ≤ I.δ_star) (hR : I.G.roots.card ≤ I.δ_star)
    (hlam : 3 ≤ lam) (hdvd : lam ∣ q)
    (hstamp : I.IsRedundantStamp W lam η μ s)
    (hμ : 2 ^ (13 * I.δ_star ^ 2) * I.t < μ)
    (S : FolioSolution I)
    (hiso : ∀ H₁ (h₁ : InDeltaFolio I.δ_star I.G H₁) H₂ (h₂ : InDeltaFolio I.δ_star I.G H₂),
      (∃ (f : ℕ → ℕ) (g : ℕ → ℕ),
        (∀ v ∈ H₁.graph.verts, f v ∈ H₂.graph.verts ∧ g (f v) = v) ∧
        (∀ v ∈ H₂.graph.verts, g v ∈ H₁.graph.verts ∧ f (g v) = v) ∧
        (∀ u ∈ H₁.graph.verts, ∀ v ∈ H₁.graph.verts, H₁.graph.adj.Adj u v ↔ H₂.graph.adj.Adj (f u) (f v)) ∧
        (∀ v ∈ H₁.graph.verts, (v ∈ H₁.roots ↔ f v ∈ H₂.roots) ∧ (v ∈ H₁.roots → H₁.label v = H₂.label (f v)))) →
      (S H₁ h₁).terminals = (S H₂ h₂).terminals ∧
      (S H₁ h₁).realization = (S H₂ h₂).realization) :
    ∃ j, s + 1 ≤ j ∧ j ≤ s + μ - 2 ∧ I.IsTermFree W (j * lam) (lam - 1) S := by
  classical
  let _ : Fintype (CanonicalFolioGraph I) :=
    let _ := Classical.decEq (Fin (2 * I.δ_star))
    let _ := Classical.decEq {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1}
    Fintype.ofEquiv _ (CanonicalFolioGraph.equivProd I).symm
  -- Cardinality bound on `CanonicalFolioGraph I`: `≤ 2 ^ (7 * I.δ_star ^ 2)`.
  have hcard_canon : Fintype.card (CanonicalFolioGraph I) ≤ 2 ^ (7 * I.δ_star ^ 2) := by
    rw [Fintype.card_congr (CanonicalFolioGraph.equivProd I)]
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option]
    have hlt_card : Fintype.card {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1} ≤
        2 * I.δ_star ^ 2 - I.δ_star := by
      have h2 : 2 * Fintype.card {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1} ≤
          2 * I.δ_star * (2 * I.δ_star - 1) := by
        -- Disjoint upper and lower triangles inside off-diagonal pairs of `Fin (2δ*) × Fin (2δ*)`:
        let Slt := (Finset.univ : Finset (Fin (2 * I.δ_star) × Fin (2 * I.δ_star))).filter fun p => p.1.1 < p.2.1
        let Sgt := (Finset.univ : Finset (Fin (2 * I.δ_star) × Fin (2 * I.δ_star))).filter fun p => p.2.1 < p.1.1
        let Sdiag := (Finset.univ : Finset (Fin (2 * I.δ_star) × Fin (2 * I.δ_star))).filter fun p => p.1 = p.2
        have hcard_sub : Fintype.card {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1} = Slt.card := by
          rw [Fintype.card_subtype]
        have hswap : Sgt.card = Slt.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
          · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
          · intro p hp; exact ⟨(p.2, p.1), by simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
        have hdiag : Sdiag.card = 2 * I.δ_star := by
          have : Sdiag = Finset.univ.image (fun i : Fin (2 * I.δ_star) => (i, i)) := by
            ext ⟨a, b⟩; simp [Sdiag, eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ, Fintype.card_fin]
        have hdisj1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
        have hdisj2 : Disjoint (Slt ∪ Sgt) Sdiag := Finset.disjoint_left.mpr fun p hp1 hp2 => by
          have heq : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
          rcases Finset.mem_union.mp hp1 with h | h <;>
            · have := (Finset.mem_filter.mp h).2; rw [heq] at this; omega
        have hle_univ := Finset.card_le_univ ((Slt ∪ Sgt) ∪ Sdiag)
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
            hswap, hdiag, Fintype.card_prod, Fintype.card_fin] at hle_univ
        rw [hcard_sub]
        have : 2 * I.δ_star * (2 * I.δ_star - 1) + 2 * I.δ_star = 2 * I.δ_star * (2 * I.δ_star) := by
          cases h2d : 2 * I.δ_star with
          | zero => omega
          | succ k => simp [Nat.mul_succ]
        omega
      have heq2 : 2 * (2 * I.δ_star ^ 2 - I.δ_star) = 2 * I.δ_star * (2 * I.δ_star - 1) := by
        have h1 : I.δ_star ≤ 2 * I.δ_star ^ 2 := by nlinarith
        zify [h1, show 1 ≤ 2 * I.δ_star by omega]; ring
      omega
    have h2n : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [Nat.pow_succ]; omega
    have hf1 : 2 * I.δ_star + 1 ≤ 2 ^ (2 * I.δ_star) := h2n (2 * I.δ_star)
    have hf2 : 2 ^ Fintype.card {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1} ≤
        2 ^ (2 * I.δ_star ^ 2 - I.δ_star) := Nat.pow_le_pow_right (by omega) hlt_card
    have hR1 : I.G.roots.card + 1 ≤ 2 ^ I.δ_star := le_trans (Nat.add_le_add_right hR 1) (h2n I.δ_star)
    have hf4 : (I.G.roots.card + 1) ^ (2 * I.δ_star) ≤ 2 ^ (2 * I.δ_star ^ 2) := by
      calc (I.G.roots.card + 1) ^ (2 * I.δ_star)
          ≤ (2 ^ I.δ_star) ^ (2 * I.δ_star) := Nat.pow_le_pow_left hR1 _
        _ = 2 ^ (I.δ_star * (2 * I.δ_star)) := by rw [← pow_mul]
        _ = 2 ^ (2 * I.δ_star ^ 2) := by congr 1; ring
    have hsub : I.δ_star ≤ 2 * I.δ_star ^ 2 := by nlinarith
    calc (2 * I.δ_star + 1) * (2 ^ Fintype.card {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1} *
            (2 ^ (2 * I.δ_star) * (I.G.roots.card + 1) ^ (2 * I.δ_star)))
        ≤ 2 ^ (2 * I.δ_star) * (2 ^ (2 * I.δ_star ^ 2 - I.δ_star) *
            (2 ^ (2 * I.δ_star) * 2 ^ (2 * I.δ_star ^ 2))) := by gcongr
      _ = 2 ^ (2 * I.δ_star + (2 * I.δ_star ^ 2 - I.δ_star) + 2 * I.δ_star + 2 * I.δ_star ^ 2) := by
          simp only [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (7 * I.δ_star ^ 2) := by
          apply Nat.pow_le_pow_right (by omega)
          have : I.δ_star ≤ I.δ_star ^ 2 := by nlinarith
          omega
  -- Map each `H` with `InDeltaFolio I.δ_star I.G H` to a `CanonicalFolioGraph I` via its sorted vertex list.
  have hV_le : ∀ H, InDeltaFolio I.δ_star I.G H → H.graph.verts.card ≤ 2 * I.δ_star := fun H hH => by
    have hHsz := hH.1
    have hsplit : H.graph.verts = H.graph.isolatedVerts ∪ (H.graph.verts \ H.graph.isolatedVerts) :=
      (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hnoniso : (H.graph.verts \ H.graph.isolatedVerts) ⊆
        H.graph.edgePairs.image Prod.fst ∪ H.graph.edgePairs.image Prod.snd := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvV, hvNotIso⟩
      simp only [FinSimpleGraph.isolatedVerts, Finset.mem_filter, hvV, true_and, not_forall, Classical.not_not] at hvNotIso
      obtain ⟨w, _, hadj⟩ := hvNotIso
      rcases lt_or_gt_of_ne (H.graph.adj.ne_of_adj hadj) with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v, w), by
          simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hvV, (H.graph.adj_verts v w hadj).2⟩, hlt, hadj⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w, v), by
          simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(H.graph.adj_verts v w hadj).2, hvV⟩, hgt, hadj.symm⟩, rfl⟩)
    calc H.graph.verts.card
        ≤ H.graph.isolatedVerts.card + (H.graph.verts \ H.graph.isolatedVerts).card := by
          conv_lhs => rw [hsplit]
          exact Finset.card_union_le _ _
      _ ≤ H.graph.isolatedVerts.card +
          (H.graph.edgePairs.image Prod.fst ∪ H.graph.edgePairs.image Prod.snd).card :=
          Nat.add_le_add_left (Finset.card_le_card hnoniso) _
      _ ≤ H.graph.isolatedVerts.card +
          ((H.graph.edgePairs.image Prod.fst).card + (H.graph.edgePairs.image Prod.snd).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ H.graph.isolatedVerts.card + (H.graph.edgePairs.card + H.graph.edgePairs.card) :=
          Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
      _ ≤ 2 * I.δ_star := by omega
  let canonOf (H : RootedGraph) (hH : InDeltaFolio I.δ_star I.G H) : CanonicalFolioGraph I :=
    let L := H.graph.verts.sort (· ≤ ·)
    { n := ⟨L.length, Nat.lt_succ_of_le (by rw [Finset.length_sort]; exact hV_le H hH)⟩
      E := Finset.univ.filter fun p : {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1} =>
        ∃ (h1 : p.1.1.1 < L.length) (h2 : p.1.2.1 < L.length), H.graph.adj.Adj (L[p.1.1.1]'h1) (L[p.1.2.1]'h2)
      R := Finset.univ.filter fun i : Fin (2 * I.δ_star) => ∃ h : i.1 < L.length, L[i.1]'h ∈ H.roots
      lab := fun i =>
        if h : i.1 < L.length then
          if hr : L[i.1]'h ∈ H.roots then I.rootIdx ((S H hH).phi (L[i.1]'h)) else none
        else none }
  -- Equal canonical forms imply rooted graph isomorphism!
  have hcanon_iso : ∀ H₁ (h₁ : InDeltaFolio I.δ_star I.G H₁) H₂ (h₂ : InDeltaFolio I.δ_star I.G H₂),
      canonOf H₁ h₁ = canonOf H₂ h₂ →
      (S H₁ h₁).terminals = (S H₂ h₂).terminals ∧
      (S H₁ h₁).realization = (S H₂ h₂).realization := by
    intro H₁ h₁ H₂ h₂ heq
    apply hiso H₁ h₁ H₂ h₂
    let L₁ := H₁.graph.verts.sort (· ≤ ·)
    let L₂ := H₂.graph.verts.sort (· ≤ ·)
    have hV1 : L₁.length ≤ 2 * I.δ_star := by rw [Finset.length_sort]; exact hV_le H₁ h₁
    have hV2 : L₂.length ≤ 2 * I.δ_star := by rw [Finset.length_sort]; exact hV_le H₂ h₂
    have hlen_eq : L₁.length = L₂.length := congrArg (fun g => g.n.1) heq
    let f : ℕ → ℕ := fun v =>
      if h : ∃ (k : ℕ) (hk : k < L₁.length), L₁[k]'hk = v then L₂[h.choose]'(hlen_eq ▸ h.choose_spec.1) else 0
    let g : ℕ → ℕ := fun v =>
      if h : ∃ (k : ℕ) (hk : k < L₂.length), L₂[k]'hk = v then L₁[h.choose]'(hlen_eq.symm ▸ h.choose_spec.1) else 0
    have hf_get : ∀ (k : ℕ) (hk : k < L₁.length), f (L₁[k]'hk) = L₂[k]'(hlen_eq ▸ hk) := by
      intro k hk
      have hex : ∃ (j : ℕ) (hj : j < L₁.length), L₁[j]'hj = L₁[k]'hk := ⟨k, hk, rfl⟩
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hjeq := (List.Nodup.getElem_inj_iff (H₁.graph.verts.sort_nodup (· ≤ ·))).mp hex.choose_spec.2
      congr 1
    have hg_get : ∀ (k : ℕ) (hk : k < L₂.length), g (L₂[k]'hk) = L₁[k]'(hlen_eq.symm ▸ hk) := by
      intro k hk
      have hex : ∃ (j : ℕ) (hj : j < L₂.length), L₂[j]'hj = L₂[k]'hk := ⟨k, hk, rfl⟩
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hjeq := (List.Nodup.getElem_inj_iff (H₂.graph.verts.sort_nodup (· ≤ ·))).mp hex.choose_spec.2
      congr 1
    refine ⟨f, g, ?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hv)
      rw [hf_get k hk, hg_get k (hlen_eq ▸ hk)]
      exact ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), rfl⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hv)
      rw [hg_get k hk, hf_get k (hlen_eq.symm ▸ hk)]
      exact ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), rfl⟩
    · intro u hu v hv
      obtain ⟨ku, hku, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hu)
      obtain ⟨kv, hkv, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hv)
      rw [hf_get ku hku, hf_get kv hkv]
      have hE := congrArg CanonicalFolioGraph.E heq
      by_cases hkuv : ku = kv
      · subst hkuv
        exact ⟨fun h => absurd h (H₁.graph.adj.loopless.irrefl _),
               fun h => absurd h (H₂.graph.adj.loopless.irrefl _)⟩
      · rcases lt_or_gt_of_ne hkuv with hlt | hgt
        · let p : {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1} :=
            ⟨(⟨ku, lt_of_lt_of_le hku hV1⟩, ⟨kv, lt_of_lt_of_le hkv hV1⟩), hlt⟩
          have hp_iff : p ∈ (canonOf H₁ h₁).E ↔ p ∈ (canonOf H₂ h₂).E := by rw [hE]
          simp only [canonOf, Finset.mem_filter, Finset.mem_univ, true_and, p] at hp_iff
          exact ⟨fun h => (hp_iff.mp ⟨hku, hkv, h⟩).2.2, fun h => (hp_iff.mpr ⟨hlen_eq ▸ hku, hlen_eq ▸ hkv, h⟩).2.2⟩
        · let p : {p : Fin (2 * I.δ_star) × Fin (2 * I.δ_star) // p.1.1 < p.2.1} :=
            ⟨(⟨kv, lt_of_lt_of_le hkv hV1⟩, ⟨ku, lt_of_lt_of_le hku hV1⟩), hgt⟩
          have hp_iff : p ∈ (canonOf H₁ h₁).E ↔ p ∈ (canonOf H₂ h₂).E := by rw [hE]
          simp only [canonOf, Finset.mem_filter, Finset.mem_univ, true_and, p] at hp_iff
          exact ⟨fun h => (hp_iff.mp ⟨hkv, hku, h.symm⟩).2.2.symm,
                 fun h => (hp_iff.mpr ⟨hlen_eq ▸ hkv, hlen_eq ▸ hku, h.symm⟩).2.2.symm⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hv)
      rw [hf_get k hk]
      have hRe := congrArg CanonicalFolioGraph.R heq
      have hle := congrArg CanonicalFolioGraph.lab heq
      let kF : Fin (2 * I.δ_star) := ⟨k, lt_of_lt_of_le hk hV1⟩
      have hkR : kF ∈ (canonOf H₁ h₁).R ↔ kF ∈ (canonOf H₂ h₂).R := by rw [hRe]
      simp only [canonOf, Finset.mem_filter, Finset.mem_univ, true_and, kF] at hkR
      have hr_iff : L₁[k]'hk ∈ H₁.roots ↔ L₂[k]'(hlen_eq ▸ hk) ∈ H₂.roots :=
        ⟨fun h => (hkR.mp ⟨hk, h⟩).2, fun h => (hkR.mpr ⟨hlen_eq ▸ hk, h⟩).2⟩
      refine ⟨hr_iff, fun hr1 => ?_⟩
      have hr2 := hr_iff.mp hr1
      have hlab_k := congrFun hle kF
      have hk2 : k < L₂.length := hlen_eq ▸ hk
      change (if h : k < L₁.length then if hr : L₁[k]'h ∈ H₁.roots then I.rootIdx ((S H₁ h₁).phi (L₁[k]'h)) else none else none) =
             (if h : k < L₂.length then if hr : L₂[k]'h ∈ H₂.roots then I.rootIdx ((S H₂ h₂).phi (L₂[k]'h)) else none else none) at hlab_k
      rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hk2),
          dite_eq_left_of_eq_true (eq_true hr1), dite_eq_left_of_eq_true (eq_true hr2)] at hlab_k
      have hp1 := (S H₁ h₁).phi_roots _ hr1
      have hp2 := (S H₂ h₂).phi_roots _ hr2
      have hphi_eq : (S H₁ h₁).phi (L₁[k]'hk) = (S H₂ h₂).phi (L₂[k]'hk2) :=
        I.rootIdx_inj hp1.1 hp2.1 hlab_k
      exact hp1.2.trans (hphi_eq ▸ hp2.2.symm)
  -- Now union the bad vertices over the finite set `Finset.univ : Finset (CanonicalFolioGraph I)`!
  let badOfCanon (g : CanonicalFolioGraph I) : Finset ℕ :=
    if h : ∃ (H : RootedGraph) (hH : InDeltaFolio I.δ_star I.G H), canonOf H hH = g then
      let M := S h.choose h.choose_spec.choose
      M.terminals ∪ M.realization.verts.filter fun x => ∃ a ∈ I.A, M.realization.adj.Adj a x
    else ∅
  let B_all : Finset ℕ := Finset.univ.biUnion badOfCanon
  have hB_all_card : B_all.card ≤ 2 ^ (7 * I.δ_star ^ 2) * (2 * I.δ_star * (I.t + 1)) := by
    calc B_all.card
        ≤ ∑ g : CanonicalFolioGraph I, (badOfCanon g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g : CanonicalFolioGraph I, (2 * I.δ_star * (I.t + 1)) := by
          refine Finset.sum_le_sum fun g _ => ?_
          dsimp only [badOfCanon]
          split_ifs with h
          · exact I.badVerts_card_le h.choose_spec.choose.1 (S h.choose h.choose_spec.choose)
          · simp
      _ = Fintype.card (CanonicalFolioGraph I) * (2 * I.δ_star * (I.t + 1)) := by simp
      _ ≤ 2 ^ (7 * I.δ_star ^ 2) * (2 * I.δ_star * (I.t + 1)) :=
          Nat.mul_le_mul_right _ hcard_canon
  let K := 2 ^ (7 * I.δ_star ^ 2) * (2 * I.δ_star * (I.t + 1)) + 1
  have hK_le : 3 * K + 3 ≤ μ := by
    have hpow : 12 * I.δ_star + 6 ≤ 2 ^ (6 * I.δ_star ^ 2) := by
      have h2 : ∀ n : ℕ, 1 ≤ n → 12 * n + 6 ≤ 2 ^ (6 * n ^ 2) := by
        intro n hn
        rcases eq_or_lt_of_le hn with rfl | hge2
        · norm_num
        · have hlin : ∀ m : ℕ, 2 ≤ m → 12 * m + 6 ≤ 2 ^ (6 * m ^ 2) := by
            intro m hm
            induction m with
            | zero => omega
            | succ m' ih =>
              by_cases hm2 : m' = 1
              · subst hm2; norm_num
              · have hm'2 : 2 ≤ m' := by omega
                have hprev := ih hm'2
                have hexp : 6 * m' ^ 2 + 1 ≤ 6 * (m' + 1) ^ 2 := by nlinarith
                have hpow2 : 2 * 2 ^ (6 * m' ^ 2) ≤ 2 ^ (6 * (m' + 1) ^ 2) := by
                  calc 2 * 2 ^ (6 * m' ^ 2) = 2 ^ (6 * m' ^ 2 + 1) := (pow_succ' 2 (6 * m' ^ 2)).symm
                    _ ≤ 2 ^ (6 * (m' + 1) ^ 2) := Nat.pow_le_pow_right (by omega) hexp
                omega
          exact hlin n hge2
      exact h2 I.δ_star hδ
    have hmul_pow : 2 ^ (7 * I.δ_star ^ 2) * 2 ^ (6 * I.δ_star ^ 2) = 2 ^ (13 * I.δ_star ^ 2) := by
      rw [← pow_add]; congr 1; ring
    have h3K : 3 * K + 3 ≤ 2 ^ (7 * I.δ_star ^ 2) * (12 * I.δ_star + 6) * I.t := by
      dsimp [K]
      have hpos : 1 ≤ 2 ^ (7 * I.δ_star ^ 2) := Nat.one_le_pow _ _ (by omega)
      have ht2 : I.t + 1 ≤ 2 * I.t := by omega
      have hstep1 : 2 * I.δ_star * (I.t + 1) ≤ 4 * I.δ_star * I.t := by nlinarith
      have hstep2 : 3 * (2 ^ (7 * I.δ_star ^ 2) * (2 * I.δ_star * (I.t + 1))) ≤
          2 ^ (7 * I.δ_star ^ 2) * (12 * I.δ_star * I.t) := by nlinarith
      have hstep3 : 6 ≤ 2 ^ (7 * I.δ_star ^ 2) * (6 * I.t) := by nlinarith
      linarith
    have hstep : 2 ^ (7 * I.δ_star ^ 2) * (12 * I.δ_star + 6) * I.t ≤ 2 ^ (13 * I.δ_star ^ 2) * I.t := by
      calc 2 ^ (7 * I.δ_star ^ 2) * (12 * I.δ_star + 6) * I.t
          ≤ 2 ^ (7 * I.δ_star ^ 2) * 2 ^ (6 * I.δ_star ^ 2) * I.t := by gcongr
        _ = 2 ^ (13 * I.δ_star ^ 2) * I.t := by rw [hmul_pow]
    omega
  have hK_range : ∀ k < K, s + 1 + 3 * k ≤ s + μ - 2 := fun k hk => by omega
  have hK_q : ∀ k < K, (s + 1 + 3 * k) * lam + (lam - 1) < q := fun k hk => by
    have hj_le : s + 1 + 3 * k + 1 ≤ q / lam := by have := hK_range k hk; have := hstamp.2.1; omega
    have hmul : (s + 1 + 3 * k + 1) * lam ≤ q := by
      calc (s + 1 + 3 * k + 1) * lam ≤ (q / lam) * lam := Nat.mul_le_mul_right lam hj_le
        _ = q := Nat.div_mul_cancel hdvd
    have : (s + 1 + 3 * k + 1) * lam = (s + 1 + 3 * k) * lam + lam := by ring
    omega
  let U' : ℕ → Finset ℕ := fun k => I.extRegion (W.frameBandVerts ((s + 1 + 3 * k) * lam) (lam - 1))
  have hU'_disj : ∀ {k₁ k₂ : ℕ}, k₁ < K → k₂ < K → k₁ ≠ k₂ → Disjoint (U' k₁) (U' k₂) := by
    intro k₁ k₂ hk1 hk2 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact I.extRegion_frameBand_disjoint W hlam (by omega) (by omega) (hK_q k₂ hk2)
    · exact (I.extRegion_frameBand_disjoint W hlam (by omega) (by omega) (hK_q k₁ hk1)).symm
  have hex_good : ∃ k < K, ∀ x ∈ B_all, x ∉ U' k := by
    by_contra hall
    push Not at hall
    have hpick : ∀ k ∈ Finset.range K, ∃ x ∈ B_all, x ∈ U' k := fun k hk => hall k (Finset.mem_range.mp hk)
    let g : ℕ → ℕ := fun k => if hk : k ∈ Finset.range K then (hpick k hk).choose else 0
    have hg_maps : Set.MapsTo g (Finset.range K : Set ℕ) (B_all : Set ℕ) := fun k hk => by
      have hk' : k ∈ Finset.range K := Finset.mem_coe.mp hk
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hk')]; exact Finset.mem_coe.mpr (hpick k hk').choose_spec.1
    have hg_inj : Set.InjOn g (Finset.range K : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq => by
      have hk₁' : k₁ ∈ Finset.range K := Finset.mem_coe.mp hk₁
      have hk₂' : k₂ ∈ Finset.range K := Finset.mem_coe.mp hk₂
      by_contra hne
      dsimp only [g] at heq
      rw [dite_eq_left_of_eq_true (eq_true hk₁'), dite_eq_left_of_eq_true (eq_true hk₂')] at heq
      exact Finset.disjoint_left.mp (hU'_disj (Finset.mem_range.mp hk₁') (Finset.mem_range.mp hk₂') hne)
        (hpick k₁ hk₁').choose_spec.2 (heq ▸ (hpick k₂ hk₂').choose_spec.2)
    have hle := Finset.card_le_card_of_injOn g hg_maps hg_inj
    rw [Finset.card_range] at hle
    dsimp [K] at hle; omega
  obtain ⟨k, hk, hgood⟩ := hex_good
  refine ⟨s + 1 + 3 * k, by omega, hK_range k hk, fun H hH => ?_⟩
  let g := canonOf H hH
  have hex_g : ∃ (H₀ : RootedGraph) (hH₀ : InDeltaFolio I.δ_star I.G H₀), canonOf H₀ hH₀ = g := ⟨H, hH, rfl⟩
  have hsame := hcanon_iso H hH hex_g.choose hex_g.choose_spec.choose hex_g.choose_spec.choose_spec.symm
  have hbad_sub : ∀ x ∈ (S H hH).terminals ∪
      (S H hH).realization.verts.filter (fun x => ∃ a ∈ I.A, (S H hH).realization.adj.Adj a x),
      x ∈ B_all := by
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, ?_⟩
    dsimp only [badOfCanon]
    rw [dite_eq_left_of_eq_true (eq_true hex_g)]
    rw [← hsame.1, ← hsame.2]; exact hx
  refine ⟨fun x hxT hxU => hgood x (hbad_sub x (Finset.mem_union_left _ hxT)) hxU,
          fun a haA x hxU hadj => ?_⟩
  have hxV : x ∈ (S H hH).realization.verts := ((S H hH).realization.adj_verts a x hadj).2
  exact hgood x (hbad_sub x (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxV, a, haA, hadj⟩))) hxU

end FlpszInstance

end MinorDecomp
