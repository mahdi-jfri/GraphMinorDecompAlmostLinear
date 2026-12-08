module

public import MinorDecomp.Wall.CrosscapJumpElim
public import MinorDecomp.Wall.CrosscapBlockSubtrans
public import MinorDecomp.Wall.CrosscapStrip
public import MinorDecomp.Wall.NonFlatRawCross
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions: node contacts, open arcs, and 30 detours

This file supplies the geometric ingredients for Case 2 (`non_flat_isolated_block_cross`) on a
`CrosscapOrthTransData`:

1. **`cc_ring_col_has_node_X`, `cc_ring_col_has_node_Y`**: pigeonhole on `≤ 3`-terminal non-vortex
   cells proves that every cycle `C r` (`r : Fin s`) and column `col : Fin w` (`2 ≤ w`) share at
   least one node of `R.map` on the X-side (`[cLo r col, cHi r col]`) and on the Y-side
   (`[cLo r (w + col), cHi r (w + col)]`).
2. **`cc_maxNodeIdx_X`, `cc_minNodeIdx_X`, `cc_maxNodeIdx_Y`, `cc_minNodeIdx_Y`**: canonical
   extremal node positions of `C r ∩ pO col` used as rung attachment points in `S_flip`.
3. **`cc_nonFlat_openArc_props`**: clean outside columns (`col ∉ [L..Rf]`) and outside cycle arcs
   (`OpenArcL`, `OpenArcR` on `C 1 .. C 16`) are completely disjoint from
   `(stripSubgraph SZ Q XQ YQ).verts`.
4. **`cc_nonFlat_detour_package`**: constructs 30 pairwise vertex-disjoint simple paths
   `DetL m : uL_nd (m+1) ↔ vL_nd (m+1)` (using `colL m = sk + 15 - m`) and
   `DetR m : uR_nd (m+1) ↔ vR_nd (m+1)` (using `colR m = sk + 20 + w' + 3 + m`) inside `CI_{m+1}`,
   whose interiors completely avoid `stripSubgraph SZ Q XQ YQ`, all 5 radial paths `radCol 0..4`,
   and all retained cycle arcs `ArcX 1..16` and `ArcY 1..16`.
-/

namespace MinorDecomp

namespace Wall

/-! ## 1. Pigeonhole node contacts between cycles and columns -/

section RingColNodes

/-- On any path `P` starting and ending at nodes of `R.map`, a non-node vertex `P.verts[k]` lies
strictly between two distinct nodes `P.verts[k₁]` and `P.verts[k₂]` that are both terminals of the
unique non-vortex cell `i` containing `P.verts[k]`. -/
private lemma path_nonNode_cell_two_ports {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hfirst : R.map.IsNode P.first) (hlast : R.map.IsNode P.last)
    {k : ℕ} (hk : k < P.verts.length) (hnot : ¬ R.map.IsNode (P.verts[k]'hk))
    {i : Fin R.cells.length} (hi_ne : i.1 ≠ R.center) (hv_in : P.verts[k]'hk ∈ R.cells[i].verts) :
    ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ < P.verts.length) (hk₂ : k₂ < P.verts.length),
      k₁ < k ∧ k < k₂ ∧
      R.map.IsNode (P.verts[k₁]'hk₁) ∧ R.map.IsNode (P.verts[k₂]'hk₂) ∧
      P.verts[k₁]'hk₁ ∈ R.cells[i].ports ∧ P.verts[k₂]'hk₂ ∈ R.cells[i].ports ∧
      P.verts[k₁]'hk₁ ≠ P.verts[k₂]'hk₂ := by
  classical
  have hlen_e : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have h0_node : R.map.IsNode (P.verts[0]'(by omega)) := by
    rw [path_verts_zero_nf hP.1]; exact hfirst
  have hlast_node : R.map.IsNode (P.verts[P.verts.length - 1]'(by omega)) := by
    rw [path_verts_last_nf hP.1]; exact hlast
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 => hnot (h0 ▸ h0_node)
  have hk_lt_last : k < P.verts.length - 1 := by
    by_contra hge; exact hnot ((show k = P.verts.length - 1 by omega) ▸ hlast_node)
  -- `k₁` = largest index `< k` with `R.map.IsNode`.
  let S1 := (Finset.range k).filter fun j => ∃ hj : j < P.verts.length, R.map.IsNode (P.verts[j]'hj)
  have hS1_ne : S1.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_pos, by omega, h0_node⟩⟩
  let k₁ := S1.max' hS1_ne
  have hk1_mem := Finset.mem_filter.mp (Finset.max'_mem S1 hS1_ne)
  have hk1_lt_k : k₁ < k := Finset.mem_range.mp hk1_mem.1
  obtain ⟨hk1_lt, hk1_node⟩ := hk1_mem.2
  have hno_node1 : ∀ j (hj : j < P.verts.length), k₁ < j → j ≤ k → ¬ R.map.IsNode (P.verts[j]'hj) := by
    intro j hj h1 h2 hnd
    rcases lt_or_eq_of_le h2 with hlt | rfl
    · have := Finset.le_max' S1 j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hj, hnd⟩); omega
    · exact hnot hnd
  -- `k₂` = smallest index `> k` with `R.map.IsNode`.
  have hex2 : ∃ j, k < j ∧ ∃ hj : j < P.verts.length, R.map.IsNode (P.verts[j]'hj) :=
    ⟨P.verts.length - 1, hk_lt_last, by omega, hlast_node⟩
  let k₂ := Nat.find hex2
  obtain ⟨hk_lt_k2, hk2_lt, hk2_node⟩ := Nat.find_spec hex2
  have hno_node2 : ∀ j (hj : j < P.verts.length), k ≤ j → j < k₂ → ¬ R.map.IsNode (P.verts[j]'hj) := by
    intro j hj h1 h2 hnd
    rcases lt_or_eq_of_le h1 with hlt | rfl
    · exact Nat.find_min hex2 h2 ⟨hlt, hj, hnd⟩
    · exact hnot hnd
  -- Helper: adjacent vertex across a path edge from a non-node in cell `i` also lies in cell `i`!
  have hstep_cell : ∀ (t : ℕ) (ht : t < P.edges.length) (v_side : ℕ),
      (v_side = P.verts[t]'(by omega) ∨ v_side = P.verts[t + 1]'(by omega)) →
      ¬ R.map.IsNode v_side → v_side ∈ R.cells[i].verts →
      P.verts[t]'(by omega) ∈ R.cells[i].verts ∧ P.verts[t + 1]'(by omega) ∈ R.cells[i].verts := by
    intro t ht v_side hv_eq hv_nn hv_ci
    obtain ⟨hlt_e, _, hjo⟩ := hP.2.2.2.2 ⟨t, ht⟩
    rw [List.getD_eq_getElem P.verts 0 (by omega), List.getD_eq_getElem P.verts 0 (by omega)] at hjo
    let j := Rendition.cellOfEdge hR hlt_e
    have hj_mem : P.edges[t]'ht ∈ R.cells[j].edges := Rendition.cellOfEdge_mem hR hlt_e
    obtain ⟨_, hu, hv⟩ := hR.edge_ends_in_cell (List.getElem_mem j.2) hj_mem
    have hboth_j : P.verts[t]'(by omega) ∈ R.cells[j].verts ∧ P.verts[t + 1]'(by omega) ∈ R.cells[j].verts := by
      rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩
      · exact ⟨h2.symm ▸ hv, h1.symm ▸ hu⟩
    have hv_cj : v_side ∈ R.cells[j].verts := hv_eq.elim (· ▸ hboth_j.1) (· ▸ hboth_j.2)
    have hij : i = j := by
      by_contra hne; exact hv_nn (hR.shared_vert_is_node hne hv_ci hv_cj)
    exact hij ▸ hboth_j
  -- Walk backward from `k` to `k₁` inside cell `i`:
  have hback : ∀ d, d ≤ k - k₁ → P.verts[k - d]'(by omega) ∈ R.cells[i].verts := by
    intro d; induction d with
    | zero => intro _; simpa using hv_in
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hnn := hno_node1 (k - d) (by omega) (by omega) (by omega)
      have h := hstep_cell (k - (d + 1)) (by omega) (P.verts[k - d]'(by omega))
        (Or.inr (by congr 1; omega)) hnn hprev
      exact h.1
  -- Walk forward from `k` to `k₂` inside cell `i`:
  have hfwd : ∀ d (hd : d ≤ k₂ - k), P.verts[k + d]'(by omega) ∈ R.cells[i].verts := by
    intro d; induction d with
    | zero => intro _; simpa using hv_in
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hnn := hno_node2 (k + d) (by omega) (by omega) (by omega)
      have h := hstep_cell (k + d) (by omega) (P.verts[k + d]'(by omega)) (Or.inl rfl) hnn hprev
      simpa only [show k + (d + 1) = k + d + 1 by omega] using h.2
  have hk1_in : P.verts[k₁]'hk1_lt ∈ R.cells[i].verts := by
    simpa only [show k - (k - k₁) = k₁ by omega] using hback (k - k₁) le_rfl
  have hk2_in : P.verts[k₂]'hk2_lt ∈ R.cells[i].verts := by
    simpa only [show k + (k₂ - k) = k₂ by omega] using hfwd (k₂ - k) le_rfl
  exact ⟨k₁, k₂, hk1_lt, hk2_lt, hk1_lt_k, hk_lt_k2, hk1_node, hk2_node,
    hR.node_in_cell_is_port (List.getElem_mem i.2) hk1_in hk1_node,
    hR.node_in_cell_is_port (List.getElem_mem i.2) hk2_in hk2_node,
    fun heq => by have := (hP.2.1.getElem_inj_iff).mp heq; omega⟩

/-- On any cycle `C r` (`r : Fin s`) and column `col : Fin w` (`2 ≤ w`), the X-side intersection
`[cLo r col, cHi r col]` contains at least one node of `R.map`. -/
public lemma cc_ring_col_has_node_X {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (col : Fin w) :
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    ∃ (t : ℕ) (ht : t < ov.length),
      D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩ ∧
      R.map.IsNode (ov[t]'ht) := by
  classical
  intro ov
  have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hlen : ov.length = (D.ringCyc r).verts.length := by simp [ov]
  have hb := D.hc_bounds r ⟨col.1, by omega⟩
  have hL2 : 2 ≤ ov.length := by
    have h0 := D.hc_bounds r ⟨0, by omega⟩
    have h1 := D.hc_bounds r ⟨1, by omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by omega⟩ : Fin (2 * w)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  let t0 := D.cLo r ⟨col.1, by omega⟩
  have ht0_lt : t0 < ov.length := by rw [hlen]; omega
  by_cases hnode0 : R.map.IsNode (ov[t0]'ht0_lt)
  · exact ⟨t0, ht0_lt, le_rfl, hb.1, hnode0⟩
  · -- Locate the unique non-vortex cell `i` containing the non-node `ov[t0] ∈ (C r).verts`:
    have hvC : ov[t0]'ht0_lt ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht0_lt))
    obtain ⟨k0, hk0_1, hk0_2, hk0_lt, hgk0⟩ := (D.hc_mem_X r col _).mpr ⟨t0, le_rfl, hb.1, ht0_lt, rfl⟩
    -- Edge of `C r` incident to `ov[t0]` gives non-vortex cell `i ≠ R.center`:
    have hcell_ex : ∃ (i : Fin R.cells.length), i.1 ≠ R.center ∧ ov[t0]'ht0_lt ∈ R.cells[i].verts := by
      rcases List.mem_iff_getElem.mp hvC with ⟨j, hj, hgj⟩
      have hj_e : j < (C r).edges.length := by have := (hN.grounded r).1.2.1; omega
      obtain ⟨he_lt, hjo⟩ := (hN.grounded r).1.2.2.2.2.2 ⟨j, hj_e⟩
      let i := Rendition.cellOfEdge hR he_lt
      have hi_mem : (C r).edges[j]'hj_e ∈ R.cells[i].edges := Rendition.cellOfEdge_mem hR he_lt
      have hi_ne : i.1 ≠ R.center := fun hctr => by
        have hce : R.cells[i] = R.cells[R.center]'hCyl.1 := by simp only [Fin.getElem_fin]; congr 1
        exact hN.avoids_center r hCyl.1 _ (List.getElem_mem hj_e) (hce ▸ hi_mem)
      obtain ⟨_, hu, hv⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hi_mem
      rw [List.getD_eq_getElem _ _ hj] at hjo
      refine ⟨i, hi_ne, ?_⟩
      rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hgj ▸ h1.symm ▸ hu
      · exact hgj ▸ h2.symm ▸ hv
    obtain ⟨i, hi_ne, hv_ci⟩ := hcell_ex
    have hi_ord : R.cells[i].ports.length ≤ 3 := hCyl.2 i hi_ne
    have hsite_node : ∀ v ∈ S.sites, R.map.IsNode v := fun v hv => by
      obtain ⟨ho, r0, _, pos, _, _, hlab⟩ := hR.2.2.2.1
      rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
      exact ⟨R.map.faceStep^[pos ⟨idx, hidx⟩] r0, hlab ⟨idx, hidx⟩⟩
    -- Two distinct terminals of `i` on `pO col`:
    obtain ⟨k1, k2, hk1_lt, hk2_lt, hk1_k0, hk0_k2, hk1_nd, hk2_nd, hk1_p, hk2_p, hb12_ne⟩ :=
      path_nonNode_cell_two_ports hR hCyl (D.hpO_path col).1
        (hsite_node _ (D.hpO_first col ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col)))
        (hsite_node _ (D.hpO_last col ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col)))
        hk0_lt (hgk0.symm ▸ hnode0) hi_ne (hgk0.symm ▸ hv_ci)
    -- Helper: any step along `ov` from a non-node in cell `i` stays in cell `i`!
    have hov_step_cell : ∀ (t : ℕ) (v_side : ℕ),
        (v_side = ov[t % ov.length]'(Nat.mod_lt _ (by omega)) ∨
         v_side = ov[(t + 1) % ov.length]'(Nat.mod_lt _ (by omega))) →
        ¬ R.map.IsNode v_side → v_side ∈ R.cells[i].verts →
        ov[t % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[i].verts ∧
        ov[(t + 1) % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[i].verts := by
      intro t v_side hveq hvnn hvci
      have hadj := cycle_adj_rot_nf (D.hringCyc_isCycle r) (by omega) (D.rot r) t
      rcases hadj with ⟨_, e, he_mem, hjo⟩
      rcases List.mem_iff_getElem.mp he_mem with ⟨eidx, heidx, hge⟩
      let j := Rendition.cellOfEdge hR heidx
      have hj_mem : eidx ∈ R.cells[j].edges := Rendition.cellOfEdge_mem hR heidx
      obtain ⟨_, hu, hv⟩ := hR.edge_ends_in_cell (List.getElem_mem j.2) hj_mem
      have hjeq : S.graph.edge ⟨eidx, heidx⟩ = e := hge
      rw [← hjeq] at hjo
      have hboth : ov[t % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[j].verts ∧
          ov[(t + 1) % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[j].verts := by
        rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by simpa only [hlen] using (h1.symm ▸ hu), by simpa only [hlen] using (h2.symm ▸ hv)⟩
        · exact ⟨by simpa only [hlen] using (h2.symm ▸ hv), by simpa only [hlen] using (h1.symm ▸ hu)⟩
      have hv_cj : v_side ∈ R.cells[j].verts := hveq.elim (· ▸ hboth.1) (· ▸ hboth.2)
      have hij : i = j := by by_contra hne; exact hvnn (hR.shared_vert_is_node hne hvci hv_cj)
      exact hij ▸ hboth
    -- No vertex of another column `col' ≠ col` can be a non-node in cell `i` (else 4 terminals in
    -- `i`)!
    have hno_other_nonNode : ∀ (col' : Fin w), col' ≠ col → ∀ (k' : ℕ) (hk' : k' < (D.pO col').verts.length),
        (D.pO col').verts[k']'hk' ∈ R.cells[i].verts → R.map.IsNode ((D.pO col').verts[k']'hk') := by
      intro col' hne_col k' hk' hmem_ci
      by_contra hnn'
      obtain ⟨c1, c2, hc1_lt, hc2_lt, _, _, _, _, hc1_p, hc2_p, hc12_ne⟩ :=
        path_nonNode_cell_two_ports hR hCyl (D.hpO_path col').1
          (hsite_node _ (D.hpO_first col' ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col')))
          (hsite_node _ (D.hpO_last col' ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col')))
          hk' hnn' hi_ne hmem_ci
      have hdisj := D.hpO_disj col col' hne_col.symm
      have h13 : (D.pO col).verts[k1]'hk1_lt ≠ (D.pO col').verts[c1]'hc1_lt := fun h =>
        Set.disjoint_left.mp hdisj (List.getElem_mem hk1_lt) (h ▸ List.getElem_mem hc1_lt)
      have h14 : (D.pO col).verts[k1]'hk1_lt ≠ (D.pO col').verts[c2]'hc2_lt := fun h =>
        Set.disjoint_left.mp hdisj (List.getElem_mem hk1_lt) (h ▸ List.getElem_mem hc2_lt)
      have h23 : (D.pO col).verts[k2]'hk2_lt ≠ (D.pO col').verts[c1]'hc1_lt := fun h =>
        Set.disjoint_left.mp hdisj (List.getElem_mem hk2_lt) (h ▸ List.getElem_mem hc1_lt)
      have h24 : (D.pO col).verts[k2]'hk2_lt ≠ (D.pO col').verts[c2]'hc2_lt := fun h =>
        Set.disjoint_left.mp hdisj (List.getElem_mem hk2_lt) (h ▸ List.getElem_mem hc2_lt)
      let S4 : Finset ℕ := {(D.pO col).verts[k1]'hk1_lt, (D.pO col).verts[k2]'hk2_lt,
        (D.pO col').verts[c1]'hc1_lt, (D.pO col').verts[c2]'hc2_lt}
      have hcard4 : S4.card = 4 := by
        simp [S4, hb12_ne, h13, h14, h23, h24, hc12_ne]
      have hsub : S4 ⊆ R.cells[i].ports.toFinset := by
        intro x hx; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_le R.cells[i].ports)
      omega
    -- Pick a different column `col' ≠ col`:
    let col' : Fin w := ⟨(col.1 + 1) % w, Nat.mod_lt _ (by omega)⟩
    have hne_col' : col' ≠ col := fun h => by
      have hv := congrArg Fin.val h; dsimp only [col'] at hv
      by_cases hc : col.1 + 1 < w
      · rw [Nat.mod_eq_of_lt hc] at hv; omega
      · have : col.1 + 1 = w := by omega
        rw [this, Nat.mod_self] at hv; omega
    -- Locate two slots `q_fwd` and `q_bwd` of `col'` that separate `col` and `w + col` on `ov`:
    -- In fact `ov[D.cLo r ⟨col'.1, _⟩]` and `ov[D.cLo r ⟨w + col'.1, _⟩]` lie on `pO col'`!
    have hcol'_mem : ∀ (q : Fin (2 * w)), (q.1 = col'.1 ∨ q.1 = w + col'.1) →
        ∃ (k' : ℕ) (hk' : k' < (D.pO col').verts.length),
          (D.pO col').verts[k']'hk' = ov[D.cLo r q]'(by rw [hlen]; have := D.hc_bounds r q; omega) := by
      intro q hq; rcases hq with hq | hq
      · have hqeq : q = ⟨col'.1, by have := col'.2; omega⟩ := Fin.ext hq
        obtain ⟨k', _, _, hk', heq⟩ := (D.hc_mem_X r col' _).mpr ⟨D.cLo r ⟨col'.1, by have := col'.2; omega⟩, le_rfl,
          (D.hc_bounds r ⟨col'.1, by have := col'.2; omega⟩).1,
          by rw [hlen]; have := D.hc_bounds r ⟨col'.1, by have := col'.2; omega⟩; omega, rfl⟩
        exact ⟨k', hk', by simpa only [hqeq] using heq⟩
      · have hqeq : q = ⟨w + col'.1, by have := col'.2; omega⟩ := Fin.ext hq
        obtain ⟨k', _, _, hk', heq⟩ := (D.hc_mem_Y r col' _).mpr ⟨D.cLo r ⟨w + col'.1, by have := col'.2; omega⟩, le_rfl,
          (D.hc_bounds r ⟨w + col'.1, by have := col'.2; omega⟩).1,
          by rw [hlen]; have := D.hc_bounds r ⟨w + col'.1, by have := col'.2; omega⟩; omega, rfl⟩
        exact ⟨k', hk', by simpa only [hqeq] using heq⟩
    have hex_fwd : ∃ d : ℕ, 0 < d ∧ d < ov.length ∧ R.map.IsNode (ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega))) := by
      by_contra hnone
      push Not at hnone
      have hall_ci : ∀ d ≤ ov.length, ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[i].verts := by
        intro d; induction d with
        | zero => intro _; simpa [Nat.mod_eq_of_lt ht0_lt] using hv_ci
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hnn : ¬ R.map.IsNode (ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega))) := by
            by_cases hd0 : d = 0
            · subst hd0; simpa [Nat.mod_eq_of_lt ht0_lt] using hnode0
            · exact hnone d (by omega) (by omega)
          have h := hov_step_cell (t0 + d) (ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega))) (Or.inl rfl) hnn hprev
          simpa only [show t0 + (d + 1) = t0 + d + 1 by omega] using h.2
      let tc := D.cLo r ⟨col'.1, by omega⟩
      have htc_lt : tc < ov.length := by rw [hlen]; have := D.hc_bounds r ⟨col'.1, by omega⟩; omega
      let d0 := (tc + ov.length - t0) % ov.length
      have hd0_mod : (t0 + d0) % ov.length = tc := by
        dsimp only [d0]; rw [Nat.add_mod_mod, show t0 + (tc + ov.length - t0) = tc + ov.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt htc_lt]
      have htc_ci : ov[tc]'htc_lt ∈ R.cells[i].verts := by
        have := hall_ci d0 (le_of_lt (Nat.mod_lt _ (by omega)))
        simpa only [hd0_mod] using this
      obtain ⟨k', hk', hgk'⟩ := hcol'_mem ⟨col'.1, by omega⟩ (Or.inl rfl)
      have htc_nd := hno_other_nonNode col' hne_col' k' hk' (hgk'.symm ▸ htc_ci)
      rw [hgk'] at htc_nd
      by_cases hd0_0 : d0 = 0
      · rw [hd0_0, Nat.add_zero, Nat.mod_eq_of_lt ht0_lt] at hd0_mod
        exact hnode0 (by simpa only [hd0_mod] using htc_nd)
      · exact hnone d0 (by omega) (Nat.mod_lt _ (by omega)) (by simpa only [hd0_mod] using htc_nd)
    let df := Nat.find hex_fwd
    obtain ⟨hdf_pos, hdf_lt, hdf_nd⟩ := Nat.find_spec hex_fwd
    -- Similarly walking BACKWARD from `t0`:
    have hex_bwd : ∃ d : ℕ, 0 < d ∧ d < ov.length ∧ R.map.IsNode (ov[(t0 + ov.length - d) % ov.length]'(Nat.mod_lt _ (by omega))) := by
      refine ⟨ov.length - df, by omega, by omega, ?_⟩
      have heq : (t0 + ov.length - (ov.length - df)) % ov.length = (t0 + df) % ov.length := by congr 1; omega
      simpa only [heq] using hdf_nd
    let db := Nat.find hex_bwd
    obtain ⟨hdb_pos, hdb_lt, hdb_nd⟩ := Nat.find_spec hex_bwd
    let tf := (t0 + df) % ov.length
    let tb := (t0 + ov.length - db) % ov.length
    have htf_lt : tf < ov.length := Nat.mod_lt _ (by omega)
    have htb_lt : tb < ov.length := Nat.mod_lt _ (by omega)
    -- Both `ov[tf]` and `ov[tb]` lie in `R.cells[i].ports`!
    have hfwd_ci : ∀ d ≤ df, ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[i].verts := by
      intro d; induction d with
      | zero => intro _; simpa [Nat.mod_eq_of_lt ht0_lt] using hv_ci
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hnn : ¬ R.map.IsNode (ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega))) := by
          by_cases hd0 : d = 0
          · subst hd0; simpa [Nat.mod_eq_of_lt ht0_lt] using hnode0
          · intro hnd; exact Nat.find_min hex_fwd (by omega : d < df) ⟨by omega, by omega, hnd⟩
        have h := hov_step_cell (t0 + d) (ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega))) (Or.inl rfl) hnn hprev
        simpa only [show t0 + (d + 1) = t0 + d + 1 by omega] using h.2
    have hbwd_ci : ∀ d ≤ db, ov[(t0 + ov.length - d) % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[i].verts := by
      intro d; induction d with
      | zero => intro _; simpa [Nat.add_mod_right, Nat.mod_eq_of_lt ht0_lt] using hv_ci
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hnn : ¬ R.map.IsNode (ov[(t0 + ov.length - d) % ov.length]'(Nat.mod_lt _ (by omega))) := by
          by_cases hd0 : d = 0
          · subst hd0; simpa [Nat.add_mod_right, Nat.mod_eq_of_lt ht0_lt] using hnode0
          · intro hnd; exact Nat.find_min hex_bwd (by omega : d < db) ⟨by omega, by omega, hnd⟩
        have h := hov_step_cell (t0 + ov.length - (d + 1)) (ov[(t0 + ov.length - d) % ov.length]'(Nat.mod_lt _ (by omega)))
          (Or.inr (by congr 2; omega)) hnn hprev
        exact h.1
    have htf_p : ov[tf]'htf_lt ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) (hfwd_ci df le_rfl) hdf_nd
    have htb_p : ov[tb]'htb_lt ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) (hbwd_ci db le_rfl) hdb_nd
    have htf_ne_tb : tf ≠ tb := by
      intro heq
      have hsum : df + db = ov.length := by
        dsimp only [tf, tb] at heq
        have h1 : (t0 + df) % ov.length = if t0 + df < ov.length then t0 + df else t0 + df - ov.length := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (t0 + ov.length - db) % ov.length = if db ≤ t0 then t0 - db else t0 + ov.length - db := by
          split_ifs with h
          · rw [show t0 + ov.length - db = (t0 - db) + ov.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at heq; split_ifs at heq <;> omega
      let tc1 := D.cLo r ⟨col'.1, by omega⟩
      let tc2 := D.cLo r ⟨w + col'.1, by omega⟩
      have htc1_ne_tc2 : tc1 ≠ tc2 := by
        have := D.hc_strict r (show (⟨col'.1, by omega⟩ : Fin (2 * w)) < ⟨w + col'.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have := (D.hc_bounds r ⟨col'.1, by omega⟩).1; dsimp only [tc1, tc2]; omega
      have hchoose : ∃ (q : Fin (2 * w)), (q.1 = col'.1 ∨ q.1 = w + col'.1) ∧ D.cLo r q ≠ tf := by
        by_cases h1 : tc1 = tf
        · exact ⟨⟨w + col'.1, by omega⟩, Or.inr rfl, fun h => htc1_ne_tc2 (h1.trans h.symm)⟩
        · exact ⟨⟨col'.1, by omega⟩, Or.inl rfl, h1⟩
      obtain ⟨q, hq, hq_ne⟩ := hchoose
      have hq_lt : D.cLo r q < ov.length := by rw [hlen]; have := D.hc_bounds r q; omega
      let d0 := (D.cLo r q + ov.length - t0) % ov.length
      have hd0_mod : (t0 + d0) % ov.length = D.cLo r q := by
        dsimp only [d0]; rw [Nat.add_mod_mod, show t0 + (D.cLo r q + ov.length - t0) = D.cLo r q + ov.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
      have hd0_ne_df : d0 ≠ df := fun h => hq_ne (by rw [← hd0_mod, h])
      have hd0_lt : d0 < ov.length := Nat.mod_lt _ (by omega)
      have hq_in_ci_nn : ov[D.cLo r q]'hq_lt ∈ R.cells[i].verts ∧ ¬ R.map.IsNode (ov[D.cLo r q]'hq_lt) := by
        by_cases hlt : d0 < df
        · refine ⟨by simpa only [hd0_mod] using hfwd_ci d0 (by omega), ?_⟩
          by_cases hd0_0 : d0 = 0
          · rw [hd0_0, Nat.add_zero, Nat.mod_eq_of_lt ht0_lt] at hd0_mod
            simpa only [hd0_mod] using hnode0
          · intro hnd'; exact Nat.find_min hex_fwd hlt ⟨by omega, Nat.mod_lt _ (by omega), by simpa only [hd0_mod] using hnd'⟩
        · have hd_b : ov.length - d0 < db := by omega
          have hmod_b : (t0 + ov.length - (ov.length - d0)) % ov.length = D.cLo r q := by
            rw [show t0 + ov.length - (ov.length - d0) = t0 + d0 by omega]; exact hd0_mod
          refine ⟨by simpa only [hmod_b] using hbwd_ci (ov.length - d0) (by omega), fun hnd' =>
            Nat.find_min hex_bwd hd_b ⟨by omega, by omega, by simpa only [hmod_b] using hnd'⟩⟩
      obtain ⟨k', hk', hgk'⟩ := hcol'_mem q hq
      exact hq_in_ci_nn.2 (hgk' ▸ hno_other_nonNode col' hne_col' k' hk' (hgk'.symm ▸ hq_in_ci_nn.1))
    -- Pigeonhole on `{ov[tf], ov[tb]}` and `{b1, b2}` inside `R.cells[i].ports` (`≤ 3`):
    have htf_ne_tb_v : ov[tf]'htf_lt ≠ ov[tb]'htb_lt := fun h => htf_ne_tb ((hnd.getElem_inj_iff).mp h)
    have hhit : (ov[tf]'htf_lt = (D.pO col).verts[k1]'hk1_lt ∨ ov[tf]'htf_lt = (D.pO col).verts[k2]'hk2_lt) ∨
        (ov[tb]'htb_lt = (D.pO col).verts[k1]'hk1_lt ∨ ov[tb]'htb_lt = (D.pO col).verts[k2]'hk2_lt) := by
      by_contra hnone
      push Not at hnone
      let S4 : Finset ℕ := {ov[tf]'htf_lt, ov[tb]'htb_lt, (D.pO col).verts[k1]'hk1_lt, (D.pO col).verts[k2]'hk2_lt}
      have hcard4 : S4.card = 4 := by
        simp [S4, htf_ne_tb_v, hnone.1.1, hnone.1.2, hnone.2.1, hnone.2.2, hb12_ne]
      have hsub : S4 ⊆ R.cells[i].ports.toFinset := by
        intro x hx; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]; rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have := (Finset.card_le_card hsub).trans (List.toFinset_card_le R.cells[i].ports); omega
    -- Helper: if `ov[tx]` (`tx ∈ {tf, tb}`) lies in `(D.pO col).verts`, it MUST lie in `[cLo col, cHi col]`
    -- (not `[cLo (w + col), cHi (w + col)]`), because `df` / `db` cannot pass a vertex of `pO col'`!
    have hnot_Y : ∀ (tx : ℕ) (htx : tx < ov.length), (tx = tf ∨ tx = tb) →
        R.map.IsNode (ov[tx]'htx) → ov[tx]'htx ∈ (D.pO col).verts →
        D.cLo r ⟨col.1, by omega⟩ ≤ tx ∧ tx ≤ D.cHi r ⟨col.1, by omega⟩ := by
      intro tx htx htx_c htx_nd htx_P
      rcases List.mem_iff_getElem.mp htx_P with ⟨kx, hkx, hgkx⟩
      have htx_C : ov[tx]'htx ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem htx))
      rcases (D.hxy_mem_C col r kx hkx).mp (hgkx ▸ htx_C) with hX | hY
      · obtain ⟨t', h1, h2, _, heqt⟩ := (D.hc_mem_X r col _).mp ⟨kx, hX.1, hX.2, hkx, hgkx⟩
        have := (hnd.getElem_inj_iff).mp heqt; omega
      · -- Contradiction: `tx ∈ [cLo (w + col), cHi (w + col)]`, so whichever arc (`fwd` or `bwd`) connects
        -- `t0 = cLo col` to `tx` passes strictly through `cLo col'` or `cLo (w + col')`!
        exfalso
        obtain ⟨t', ht'1, ht'2, _, heqt⟩ := (D.hc_mem_Y r col _).mp ⟨kx, hY.1, hY.2, hkx, hgkx⟩
        have htx_eq : tx = t' := ((hnd.getElem_inj_iff).mp heqt).symm
        rcases htx_c with rfl | rfl
        · -- Forward arc `t0 → tf` reaches `[cLo (w + col), cHi (w + col)]`, hence passes `q_mid ∈ (col, w + col)`!
          let q_mid : Fin (2 * w) := if col.1 < col'.1 then ⟨col'.1, by omega⟩ else ⟨w + col'.1, by omega⟩
          have hqm_mem : q_mid.1 = col'.1 ∨ q_mid.1 = w + col'.1 := by dsimp only [q_mid]; split_ifs <;> simp
          have hqm_gt : t0 < D.cLo r q_mid := by
            have hlt : (⟨col.1, by omega⟩ : Fin (2 * w)) < q_mid := Fin.mk_lt_mk.mpr (by
              have : col'.1 ≠ col.1 := fun he => hne_col' (Fin.ext he)
              change col.1 < (if col.1 < col'.1 then (⟨col'.1, by omega⟩ : Fin (2 * w)) else ⟨w + col'.1, by omega⟩).1
              split_ifs <;> dsimp only <;> omega)
            have := D.hc_strict r hlt; omega
          have hqm_lt : D.cLo r q_mid < tf := by
            have hlt : q_mid < ⟨w + col.1, by omega⟩ := Fin.mk_lt_mk.mpr (by
              have : col'.1 ≠ col.1 := fun he => hne_col' (Fin.ext he)
              change (if col.1 < col'.1 then (⟨col'.1, by omega⟩ : Fin (2 * w)) else ⟨w + col'.1, by omega⟩).1 < w + col.1
              split_ifs <;> dsimp only <;> omega)
            have := D.hc_strict r hlt; have := (D.hc_bounds r q_mid).1; omega
          have htf_gt : t0 < tf := lt_trans hqm_gt hqm_lt
          have hdf_eq : df = tf - t0 := by
            dsimp only [tf] at htf_gt ⊢
            by_cases h : t0 + df < ov.length
            · rw [Nat.mod_eq_of_lt h] at htf_gt ⊢; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at htf_gt; omega
          let dm := D.cLo r q_mid - t0
          have hdm_mod : (t0 + dm) % ov.length = D.cLo r q_mid := by
            rw [show t0 + dm = D.cLo r q_mid by dsimp only [dm]; omega, Nat.mod_eq_of_lt (by rw [hlen]; have := D.hc_bounds r q_mid; omega)]
          have hqm_ci : ov[D.cLo r q_mid]'(by rw [hlen]; have := D.hc_bounds r q_mid; omega) ∈ R.cells[i].verts := by
            simpa only [hdm_mod] using hfwd_ci dm (by dsimp only [dm]; omega)
          obtain ⟨k', hk', hgk'⟩ := hcol'_mem q_mid hqm_mem
          have hqm_nd := hno_other_nonNode col' hne_col' k' hk' (hgk'.symm ▸ hqm_ci)
          exact Nat.find_min hex_fwd (by dsimp only [dm]; omega : dm < df)
            ⟨by dsimp only [dm]; omega, by dsimp only [dm]; omega, by simpa only [hdm_mod] using (hgk' ▸ hqm_nd)⟩
        · -- Backward arc `t0 → tb` reaches `[cLo (w + col), cHi (w + col)]`, hence passes `q_out` outside `(col, w + col)`!
          let q_out : Fin (2 * w) := if col.1 < col'.1 then ⟨w + col'.1, by omega⟩ else ⟨col'.1, by omega⟩
          have hqo_mem : q_out.1 = col'.1 ∨ q_out.1 = w + col'.1 := by dsimp only [q_out]; split_ifs <;> simp
          have hqo_pos : (D.cLo r q_out < t0) ∨ (tb < D.cLo r q_out) := by
            dsimp only [q_out]; split_ifs with hlt
            · right
              have h1 := D.hc_strict r (show (⟨w + col.1, by omega⟩ : Fin (2 * w)) < ⟨w + col'.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
              omega
            · left
              have h1 := D.hc_strict r (show (⟨col'.1, by omega⟩ : Fin (2 * w)) < ⟨col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by
                have : col'.1 ≠ col.1 := fun he => hne_col' (Fin.ext he); omega))
              have := (D.hc_bounds r ⟨col'.1, by omega⟩).1; omega
          have htb_gt : t0 < tb := by
            have := D.hc_strict r (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨w + col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
            omega
          have hdb_eq : db = t0 + ov.length - tb := by
            dsimp only [tb] at htb_gt ⊢
            by_cases h : db ≤ t0
            · rw [show t0 + ov.length - db = (t0 - db) + ov.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at htb_gt; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at htb_gt ⊢; omega
          let dm := (t0 + ov.length - D.cLo r q_out) % ov.length
          have hqo_lt : D.cLo r q_out < ov.length := by rw [hlen]; have := D.hc_bounds r q_out; omega
          have hdm_lt : 0 < dm ∧ dm < db := by
            dsimp only [dm]
            rcases hqo_pos with h1 | h2
            · rw [show t0 + ov.length - D.cLo r q_out = (t0 - D.cLo r q_out) + ov.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hdm_mod : (t0 + ov.length - dm) % ov.length = D.cLo r q_out := by
            dsimp only [dm]
            rcases hqo_pos with h1 | h2
            · rw [show t0 + ov.length - D.cLo r q_out = (t0 - D.cLo r q_out) + ov.length by omega,
                  Nat.add_mod_right,
                  show (t0 - D.cLo r q_out) % ov.length = t0 - D.cLo r q_out from Nat.mod_eq_of_lt (by omega),
                  show t0 + ov.length - (t0 - D.cLo r q_out) = D.cLo r q_out + ov.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hqo_lt]
            · rw [show (t0 + ov.length - D.cLo r q_out) % ov.length = t0 + ov.length - D.cLo r q_out from Nat.mod_eq_of_lt (by omega),
                  show t0 + ov.length - (t0 + ov.length - D.cLo r q_out) = D.cLo r q_out by omega,
                  Nat.mod_eq_of_lt hqo_lt]
          have hqo_ci : ov[D.cLo r q_out]'hqo_lt ∈ R.cells[i].verts := by simpa only [hdm_mod] using hbwd_ci dm (by omega)
          obtain ⟨k', hk', hgk'⟩ := hcol'_mem q_out hqo_mem
          have hqo_nd := hno_other_nonNode col' hne_col' k' hk' (hgk'.symm ▸ hqo_ci)
          exact Nat.find_min hex_bwd hdm_lt.2 ⟨hdm_lt.1, by omega, by simpa only [hdm_mod] using (hgk' ▸ hqo_nd)⟩
    rcases hhit with (hf1 | hf2) | (hb1 | hb2)
    · have h := hnot_Y tf htf_lt (Or.inl rfl) hdf_nd (hf1 ▸ List.getElem_mem hk1_lt)
      exact ⟨tf, htf_lt, h.1, h.2, hdf_nd⟩
    · have h := hnot_Y tf htf_lt (Or.inl rfl) hdf_nd (hf2 ▸ List.getElem_mem hk2_lt)
      exact ⟨tf, htf_lt, h.1, h.2, hdf_nd⟩
    · have h := hnot_Y tb htb_lt (Or.inr rfl) hdb_nd (hb1 ▸ List.getElem_mem hk1_lt)
      exact ⟨tb, htb_lt, h.1, h.2, hdb_nd⟩
    · have h := hnot_Y tb htb_lt (Or.inr rfl) hdb_nd (hb2 ▸ List.getElem_mem hk2_lt)
      exact ⟨tb, htb_lt, h.1, h.2, hdb_nd⟩

/-- Symmetric Y-side pigeonhole lemma: on any cycle `C r` (`r : Fin s`) and column `col : Fin w`
(`2 ≤ w`), the Y-side intersection `[cLo r (w + col), cHi r (w + col)]` contains at least one node
of `R.map`. -/
public lemma cc_ring_col_has_node_Y {S : Society} {R : Rendition} {T : TracedMap S R}
    (_hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (col : Fin w) :
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    ∃ (t : ℕ) (ht : t < ov.length),
      D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩ ∧
      R.map.IsNode (ov[t]'ht) := by
  classical
  intro ov
  have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hlen : ov.length = (D.ringCyc r).verts.length := by simp [ov]
  have hb := D.hc_bounds r ⟨w + col.1, by omega⟩
  have hL2 : 2 ≤ ov.length := by
    have h0 := D.hc_bounds r ⟨0, by omega⟩
    have h1 := D.hc_bounds r ⟨1, by omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by omega⟩ : Fin (2 * w)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  let t0 := D.cLo r ⟨w + col.1, by omega⟩
  have ht0_lt : t0 < ov.length := by rw [hlen]; omega
  by_cases hnode0 : R.map.IsNode (ov[t0]'ht0_lt)
  · exact ⟨t0, ht0_lt, le_rfl, hb.1, hnode0⟩
  · have hvC : ov[t0]'ht0_lt ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht0_lt))
    obtain ⟨k0, hk0_1, hk0_2, hk0_lt, hgk0⟩ := (D.hc_mem_Y r col _).mpr ⟨t0, le_rfl, hb.1, ht0_lt, rfl⟩
    have hcell_ex : ∃ (i : Fin R.cells.length), i.1 ≠ R.center ∧ ov[t0]'ht0_lt ∈ R.cells[i].verts := by
      rcases List.mem_iff_getElem.mp hvC with ⟨j, hj, hgj⟩
      have hj_e : j < (C r).edges.length := by have := (hN.grounded r).1.2.1; omega
      obtain ⟨he_lt, hjo⟩ := (hN.grounded r).1.2.2.2.2.2 ⟨j, hj_e⟩
      let i := Rendition.cellOfEdge hR he_lt
      have hi_mem : (C r).edges[j]'hj_e ∈ R.cells[i].edges := Rendition.cellOfEdge_mem hR he_lt
      have hi_ne : i.1 ≠ R.center := fun hctr => by
        have hce : R.cells[i] = R.cells[R.center]'hCyl.1 := by simp only [Fin.getElem_fin]; congr 1
        exact hN.avoids_center r hCyl.1 _ (List.getElem_mem hj_e) (hce ▸ hi_mem)
      obtain ⟨_, hu, hv⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hi_mem
      rw [List.getD_eq_getElem _ _ hj] at hjo
      refine ⟨i, hi_ne, ?_⟩
      rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hgj ▸ h1.symm ▸ hu
      · exact hgj ▸ h2.symm ▸ hv
    obtain ⟨i, hi_ne, hv_ci⟩ := hcell_ex
    have hi_ord : R.cells[i].ports.length ≤ 3 := hCyl.2 i hi_ne
    have hsite_node : ∀ v ∈ S.sites, R.map.IsNode v := fun v hv => by
      obtain ⟨ho, r0, _, pos, _, _, hlab⟩ := hR.2.2.2.1
      rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
      exact ⟨R.map.faceStep^[pos ⟨idx, hidx⟩] r0, hlab ⟨idx, hidx⟩⟩
    obtain ⟨k1, k2, hk1_lt, hk2_lt, _, _, _, _, hk1_p, hk2_p, hb12_ne⟩ :=
      path_nonNode_cell_two_ports hR hCyl (D.hpO_path col).1
        (hsite_node _ (D.hpO_first col ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col)))
        (hsite_node _ (D.hpO_last col ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col)))
        hk0_lt (hgk0.symm ▸ hnode0) hi_ne (hgk0.symm ▸ hv_ci)
    have hov_step_cell : ∀ (t : ℕ) (v_side : ℕ),
        (v_side = ov[t % ov.length]'(Nat.mod_lt _ (by omega)) ∨
         v_side = ov[(t + 1) % ov.length]'(Nat.mod_lt _ (by omega))) →
        ¬ R.map.IsNode v_side → v_side ∈ R.cells[i].verts →
        ov[t % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[i].verts ∧
        ov[(t + 1) % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[i].verts := by
      intro t v_side hveq hvnn hvci
      have hadj := cycle_adj_rot_nf (D.hringCyc_isCycle r) (by omega) (D.rot r) t
      rcases hadj with ⟨_, e, he_mem, hjo⟩
      rcases List.mem_iff_getElem.mp he_mem with ⟨eidx, heidx, hge⟩
      let j := Rendition.cellOfEdge hR heidx
      have hj_mem : eidx ∈ R.cells[j].edges := Rendition.cellOfEdge_mem hR heidx
      obtain ⟨_, hu, hv⟩ := hR.edge_ends_in_cell (List.getElem_mem j.2) hj_mem
      have hjeq : S.graph.edge ⟨eidx, heidx⟩ = e := hge
      rw [← hjeq] at hjo
      have hboth : ov[t % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[j].verts ∧
          ov[(t + 1) % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[j].verts := by
        rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by simpa only [hlen] using (h1.symm ▸ hu), by simpa only [hlen] using (h2.symm ▸ hv)⟩
        · exact ⟨by simpa only [hlen] using (h2.symm ▸ hv), by simpa only [hlen] using (h1.symm ▸ hu)⟩
      have hv_cj : v_side ∈ R.cells[j].verts := hveq.elim (· ▸ hboth.1) (· ▸ hboth.2)
      have hij : i = j := by by_contra hne; exact hvnn (hR.shared_vert_is_node hne hvci hv_cj)
      exact hij ▸ hboth
    have hno_other_nonNode : ∀ (col' : Fin w), col' ≠ col → ∀ (k' : ℕ) (hk' : k' < (D.pO col').verts.length),
        (D.pO col').verts[k']'hk' ∈ R.cells[i].verts → R.map.IsNode ((D.pO col').verts[k']'hk') := by
      intro col' hne_col k' hk' hmem_ci
      by_contra hnn'
      obtain ⟨c1, c2, hc1_lt, hc2_lt, _, _, _, _, hc1_p, hc2_p, hc12_ne⟩ :=
        path_nonNode_cell_two_ports hR hCyl (D.hpO_path col').1
          (hsite_node _ (D.hpO_first col' ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col')))
          (hsite_node _ (D.hpO_last col' ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col')))
          hk' hnn' hi_ne hmem_ci
      have hdisj := D.hpO_disj col col' hne_col.symm
      have h13 : (D.pO col).verts[k1]'hk1_lt ≠ (D.pO col').verts[c1]'hc1_lt := fun h =>
        Set.disjoint_left.mp hdisj (List.getElem_mem hk1_lt) (h ▸ List.getElem_mem hc1_lt)
      have h14 : (D.pO col).verts[k1]'hk1_lt ≠ (D.pO col').verts[c2]'hc2_lt := fun h =>
        Set.disjoint_left.mp hdisj (List.getElem_mem hk1_lt) (h ▸ List.getElem_mem hc2_lt)
      have h23 : (D.pO col).verts[k2]'hk2_lt ≠ (D.pO col').verts[c1]'hc1_lt := fun h =>
        Set.disjoint_left.mp hdisj (List.getElem_mem hk2_lt) (h ▸ List.getElem_mem hc1_lt)
      have h24 : (D.pO col).verts[k2]'hk2_lt ≠ (D.pO col').verts[c2]'hc2_lt := fun h =>
        Set.disjoint_left.mp hdisj (List.getElem_mem hk2_lt) (h ▸ List.getElem_mem hc2_lt)
      let S4 : Finset ℕ := {(D.pO col).verts[k1]'hk1_lt, (D.pO col).verts[k2]'hk2_lt,
        (D.pO col').verts[c1]'hc1_lt, (D.pO col').verts[c2]'hc2_lt}
      have hcard4 : S4.card = 4 := by simp [S4, hb12_ne, h13, h14, h23, h24, hc12_ne]
      have hsub : S4 ⊆ R.cells[i].ports.toFinset := by
        intro x hx; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]; rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have := (Finset.card_le_card hsub).trans (List.toFinset_card_le R.cells[i].ports); omega
    let col' : Fin w := ⟨(col.1 + 1) % w, Nat.mod_lt _ (by omega)⟩
    have hne_col' : col' ≠ col := fun h => by
      have hv := congrArg Fin.val h; dsimp only [col'] at hv
      by_cases hc : col.1 + 1 < w
      · rw [Nat.mod_eq_of_lt hc] at hv; omega
      · have hcw : col.1 + 1 = w := by omega
        rw [hcw, Nat.mod_self] at hv; omega
    have hcol'_mem : ∀ (q : Fin (2 * w)), (q.1 = col'.1 ∨ q.1 = w + col'.1) →
        ∃ (k' : ℕ) (hk' : k' < (D.pO col').verts.length),
          (D.pO col').verts[k']'hk' = ov[D.cLo r q]'(by rw [hlen]; have := D.hc_bounds r q; omega) := by
      intro q hq; rcases hq with hq | hq
      · have hqeq : q = ⟨col'.1, by have := col'.2; omega⟩ := Fin.ext hq
        obtain ⟨k', _, _, hk', heq⟩ := (D.hc_mem_X r col' _).mpr ⟨D.cLo r ⟨col'.1, by have := col'.2; omega⟩, le_rfl,
          (D.hc_bounds r ⟨col'.1, by have := col'.2; omega⟩).1,
          by rw [hlen]; have := D.hc_bounds r ⟨col'.1, by have := col'.2; omega⟩; omega, rfl⟩
        exact ⟨k', hk', by simpa only [hqeq] using heq⟩
      · have hqeq : q = ⟨w + col'.1, by have := col'.2; omega⟩ := Fin.ext hq
        obtain ⟨k', _, _, hk', heq⟩ := (D.hc_mem_Y r col' _).mpr ⟨D.cLo r ⟨w + col'.1, by have := col'.2; omega⟩, le_rfl,
          (D.hc_bounds r ⟨w + col'.1, by have := col'.2; omega⟩).1,
          by rw [hlen]; have := D.hc_bounds r ⟨w + col'.1, by have := col'.2; omega⟩; omega, rfl⟩
        exact ⟨k', hk', by simpa only [hqeq] using heq⟩
    have hex_fwd : ∃ d : ℕ, 0 < d ∧ d < ov.length ∧ R.map.IsNode (ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega))) := by
      by_contra hnone; push Not at hnone
      have hall_ci : ∀ d ≤ ov.length, ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[i].verts := by
        intro d; induction d with
        | zero => intro _; simpa [Nat.mod_eq_of_lt ht0_lt] using hv_ci
        | succ d ih =>
          intro hd; have hprev := ih (by omega)
          have hnn : ¬ R.map.IsNode (ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega))) := by
            by_cases hd0 : d = 0
            · subst hd0; simpa [Nat.mod_eq_of_lt ht0_lt] using hnode0
            · exact hnone d (by omega) (by omega)
          have h := hov_step_cell (t0 + d) (ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega))) (Or.inl rfl) hnn hprev
          simpa only [show t0 + (d + 1) = t0 + d + 1 by omega] using h.2
      let tc := D.cLo r ⟨col'.1, by omega⟩
      have htc_lt : tc < ov.length := by rw [hlen]; have := D.hc_bounds r ⟨col'.1, by omega⟩; omega
      let d0 := (tc + ov.length - t0) % ov.length
      have hd0_mod : (t0 + d0) % ov.length = tc := by
        dsimp only [d0]; rw [Nat.add_mod_mod, show t0 + (tc + ov.length - t0) = tc + ov.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt htc_lt]
      have htc_ci : ov[tc]'htc_lt ∈ R.cells[i].verts := by
        simpa only [hd0_mod] using hall_ci d0 (le_of_lt (Nat.mod_lt _ (by omega)))
      obtain ⟨k', hk', hgk'⟩ := hcol'_mem ⟨col'.1, by omega⟩ (Or.inl rfl)
      have htc_nd := hno_other_nonNode col' hne_col' k' hk' (hgk'.symm ▸ htc_ci)
      rw [hgk'] at htc_nd
      by_cases hd0_0 : d0 = 0
      · rw [hd0_0, Nat.add_zero, Nat.mod_eq_of_lt ht0_lt] at hd0_mod
        exact hnode0 (by simpa only [hd0_mod] using htc_nd)
      · exact hnone d0 (by omega) (Nat.mod_lt _ (by omega)) (by simpa only [hd0_mod] using htc_nd)
    let df := Nat.find hex_fwd
    obtain ⟨hdf_pos, hdf_lt, hdf_nd⟩ := Nat.find_spec hex_fwd
    have hex_bwd : ∃ d : ℕ, 0 < d ∧ d < ov.length ∧ R.map.IsNode (ov[(t0 + ov.length - d) % ov.length]'(Nat.mod_lt _ (by omega))) := by
      refine ⟨ov.length - df, by omega, by omega, ?_⟩
      have heq : (t0 + ov.length - (ov.length - df)) % ov.length = (t0 + df) % ov.length := by congr 1; omega
      simpa only [heq] using hdf_nd
    let db := Nat.find hex_bwd
    obtain ⟨hdb_pos, hdb_lt, hdb_nd⟩ := Nat.find_spec hex_bwd
    let tf := (t0 + df) % ov.length
    let tb := (t0 + ov.length - db) % ov.length
    have htf_lt : tf < ov.length := Nat.mod_lt _ (by omega)
    have htb_lt : tb < ov.length := Nat.mod_lt _ (by omega)
    have hfwd_ci : ∀ d ≤ df, ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[i].verts := by
      intro d; induction d with
      | zero => intro _; simpa [Nat.mod_eq_of_lt ht0_lt] using hv_ci
      | succ d ih =>
        intro hd; have hprev := ih (by omega)
        have hnn : ¬ R.map.IsNode (ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega))) := by
          by_cases hd0 : d = 0
          · subst hd0; simpa [Nat.mod_eq_of_lt ht0_lt] using hnode0
          · intro hnd'; exact Nat.find_min hex_fwd (by omega : d < df) ⟨by omega, by omega, hnd'⟩
        have h := hov_step_cell (t0 + d) (ov[(t0 + d) % ov.length]'(Nat.mod_lt _ (by omega))) (Or.inl rfl) hnn hprev
        simpa only [show t0 + (d + 1) = t0 + d + 1 by omega] using h.2
    have hbwd_ci : ∀ d ≤ db, ov[(t0 + ov.length - d) % ov.length]'(Nat.mod_lt _ (by omega)) ∈ R.cells[i].verts := by
      intro d; induction d with
      | zero => intro _; simpa [Nat.add_mod_right, Nat.mod_eq_of_lt ht0_lt] using hv_ci
      | succ d ih =>
        intro hd; have hprev := ih (by omega)
        have hnn : ¬ R.map.IsNode (ov[(t0 + ov.length - d) % ov.length]'(Nat.mod_lt _ (by omega))) := by
          by_cases hd0 : d = 0
          · subst hd0; simpa [Nat.add_mod_right, Nat.mod_eq_of_lt ht0_lt] using hnode0
          · intro hnd'; exact Nat.find_min hex_bwd (by omega : d < db) ⟨by omega, by omega, hnd'⟩
        have h := hov_step_cell (t0 + ov.length - (d + 1)) (ov[(t0 + ov.length - d) % ov.length]'(Nat.mod_lt _ (by omega)))
          (Or.inr (by congr 2; omega)) hnn hprev
        exact h.1
    have htf_p : ov[tf]'htf_lt ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) (hfwd_ci df le_rfl) hdf_nd
    have htb_p : ov[tb]'htb_lt ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) (hbwd_ci db le_rfl) hdb_nd
    have htf_ne_tb : tf ≠ tb := by
      intro heq
      have hsum : df + db = ov.length := by
        dsimp only [tf, tb] at heq
        have h1 : (t0 + df) % ov.length = if t0 + df < ov.length then t0 + df else t0 + df - ov.length := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (t0 + ov.length - db) % ov.length = if db ≤ t0 then t0 - db else t0 + ov.length - db := by
          split_ifs with h
          · rw [show t0 + ov.length - db = (t0 - db) + ov.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at heq; split_ifs at heq <;> omega
      let tc1 := D.cLo r ⟨col'.1, by omega⟩
      let tc2 := D.cLo r ⟨w + col'.1, by omega⟩
      have htc1_ne_tc2 : tc1 ≠ tc2 := by
        have := D.hc_strict r (show (⟨col'.1, by omega⟩ : Fin (2 * w)) < ⟨w + col'.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have := (D.hc_bounds r ⟨col'.1, by omega⟩).1; dsimp only [tc1, tc2]; omega
      have hchoose : ∃ (q : Fin (2 * w)), (q.1 = col'.1 ∨ q.1 = w + col'.1) ∧ D.cLo r q ≠ tf := by
        by_cases h1 : tc1 = tf
        · exact ⟨⟨w + col'.1, by omega⟩, Or.inr rfl, fun h => htc1_ne_tc2 (h1.trans h.symm)⟩
        · exact ⟨⟨col'.1, by omega⟩, Or.inl rfl, h1⟩
      obtain ⟨q, hq, hq_ne⟩ := hchoose
      have hq_lt : D.cLo r q < ov.length := by rw [hlen]; have := D.hc_bounds r q; omega
      let d0 := (D.cLo r q + ov.length - t0) % ov.length
      have hd0_mod : (t0 + d0) % ov.length = D.cLo r q := by
        dsimp only [d0]; rw [Nat.add_mod_mod, show t0 + (D.cLo r q + ov.length - t0) = D.cLo r q + ov.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
      have hd0_ne_df : d0 ≠ df := fun h => hq_ne (by rw [← hd0_mod, h])
      have hd0_lt : d0 < ov.length := Nat.mod_lt _ (by omega)
      have hq_in_ci_nn : ov[D.cLo r q]'hq_lt ∈ R.cells[i].verts ∧ ¬ R.map.IsNode (ov[D.cLo r q]'hq_lt) := by
        by_cases hlt : d0 < df
        · refine ⟨by simpa only [hd0_mod] using hfwd_ci d0 (by omega), ?_⟩
          by_cases hd0_0 : d0 = 0
          · rw [hd0_0, Nat.add_zero, Nat.mod_eq_of_lt ht0_lt] at hd0_mod
            simpa only [hd0_mod] using hnode0
          · intro hnd'; exact Nat.find_min hex_fwd hlt ⟨by omega, Nat.mod_lt _ (by omega), by simpa only [hd0_mod] using hnd'⟩
        · have hd_b : ov.length - d0 < db := by omega
          have hmod_b : (t0 + ov.length - (ov.length - d0)) % ov.length = D.cLo r q := by
            rw [show t0 + ov.length - (ov.length - d0) = t0 + d0 by omega]; exact hd0_mod
          refine ⟨by simpa only [hmod_b] using hbwd_ci (ov.length - d0) (by omega), fun hnd' =>
            Nat.find_min hex_bwd hd_b ⟨by omega, by omega, by simpa only [hmod_b] using hnd'⟩⟩
      obtain ⟨k', hk', hgk'⟩ := hcol'_mem q hq
      exact hq_in_ci_nn.2 (hgk' ▸ hno_other_nonNode col' hne_col' k' hk' (hgk'.symm ▸ hq_in_ci_nn.1))
    have htf_ne_tb_v : ov[tf]'htf_lt ≠ ov[tb]'htb_lt := fun h => htf_ne_tb ((hnd.getElem_inj_iff).mp h)
    have hhit : (ov[tf]'htf_lt = (D.pO col).verts[k1]'hk1_lt ∨ ov[tf]'htf_lt = (D.pO col).verts[k2]'hk2_lt) ∨
        (ov[tb]'htb_lt = (D.pO col).verts[k1]'hk1_lt ∨ ov[tb]'htb_lt = (D.pO col).verts[k2]'hk2_lt) := by
      by_contra hnone; push Not at hnone
      let S4 : Finset ℕ := {ov[tf]'htf_lt, ov[tb]'htb_lt, (D.pO col).verts[k1]'hk1_lt, (D.pO col).verts[k2]'hk2_lt}
      have hcard4 : S4.card = 4 := by simp [S4, htf_ne_tb_v, hnone.1.1, hnone.1.2, hnone.2.1, hnone.2.2, hb12_ne]
      have hsub : S4 ⊆ R.cells[i].ports.toFinset := by
        intro x hx; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]; rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have := (Finset.card_le_card hsub).trans (List.toFinset_card_le R.cells[i].ports); omega
    have hnot_X : ∀ (tx : ℕ) (htx : tx < ov.length), (tx = tf ∨ tx = tb) →
        R.map.IsNode (ov[tx]'htx) → ov[tx]'htx ∈ (D.pO col).verts →
        D.cLo r ⟨w + col.1, by omega⟩ ≤ tx ∧ tx ≤ D.cHi r ⟨w + col.1, by omega⟩ := by
      intro tx htx htx_c htx_nd htx_P
      rcases List.mem_iff_getElem.mp htx_P with ⟨kx, hkx, hgkx⟩
      have htx_C : ov[tx]'htx ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem htx))
      rcases (D.hxy_mem_C col r kx hkx).mp (hgkx ▸ htx_C) with hX | hY
      · exfalso
        obtain ⟨t', ht'1, ht'2, _, heqt⟩ := (D.hc_mem_X r col _).mp ⟨kx, hX.1, hX.2, hkx, hgkx⟩
        have htx_eq : tx = t' := ((hnd.getElem_inj_iff).mp heqt).symm
        rcases htx_c with rfl | rfl
        · -- Forward arc `t0 → tf` wraps past `ov.length - 1` to `[cLo col, cHi col]`, passing `q_out`!
          let q_out : Fin (2 * w) := if col.1 < col'.1 then ⟨w + col'.1, by omega⟩ else ⟨col'.1, by omega⟩
          have hqo_mem : q_out.1 = col'.1 ∨ q_out.1 = w + col'.1 := by dsimp only [q_out]; split_ifs <;> simp
          have hqo_pos : (t0 < D.cLo r q_out) ∨ (D.cLo r q_out < tf) := by
            dsimp only [q_out]; split_ifs with hlt
            · left; have := D.hc_strict r (show (⟨w + col.1, by omega⟩ : Fin (2 * w)) < ⟨w + col'.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
            · right; have := D.hc_strict r (show (⟨col'.1, by omega⟩ : Fin (2 * w)) < ⟨col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by
                have : col'.1 ≠ col.1 := fun he => hne_col' (Fin.ext he); omega))
              have := (D.hc_bounds r ⟨col'.1, by omega⟩).1; omega
          have htf_lt_t0 : tf < t0 := by
            have := D.hc_strict r (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨w + col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
          have hdf_eq : df = tf + ov.length - t0 := by
            dsimp only [tf] at htf_lt_t0 ⊢
            by_cases h : t0 + df < ov.length
            · rw [Nat.mod_eq_of_lt h] at htf_lt_t0; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at htf_lt_t0 ⊢; omega
          have hqo_lt : D.cLo r q_out < ov.length := by rw [hlen]; have := D.hc_bounds r q_out; omega
          let dm := (D.cLo r q_out + ov.length - t0) % ov.length
          have hdm_lt : 0 < dm ∧ dm < df := by
            dsimp only [dm]
            rcases hqo_pos with h1 | h2
            · rw [show D.cLo r q_out + ov.length - t0 = (D.cLo r q_out - t0) + ov.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hdm_mod : (t0 + dm) % ov.length = D.cLo r q_out := by
            dsimp only [dm]; rw [Nat.add_mod_mod, show t0 + (D.cLo r q_out + ov.length - t0) = D.cLo r q_out + ov.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hqo_lt]
          have hqo_ci : ov[D.cLo r q_out]'hqo_lt ∈ R.cells[i].verts := by simpa only [hdm_mod] using hfwd_ci dm (by omega)
          obtain ⟨k', hk', hgk'⟩ := hcol'_mem q_out hqo_mem
          have hqo_nd := hno_other_nonNode col' hne_col' k' hk' (hgk'.symm ▸ hqo_ci)
          exact Nat.find_min hex_fwd hdm_lt.2 ⟨hdm_lt.1, by omega, by simpa only [hdm_mod] using (hgk' ▸ hqo_nd)⟩
        · -- Backward arc `t0 → tb` reaches `[cLo col, cHi col]`, passing `q_mid ∈ (col, w + col)`!
          let q_mid : Fin (2 * w) := if col.1 < col'.1 then ⟨col'.1, by omega⟩ else ⟨w + col'.1, by omega⟩
          have hqm_mem : q_mid.1 = col'.1 ∨ q_mid.1 = w + col'.1 := by dsimp only [q_mid]; split_ifs <;> simp
          have hqm_gt : tb < D.cLo r q_mid := by
            have hlt : (⟨col.1, by omega⟩ : Fin (2 * w)) < q_mid := Fin.mk_lt_mk.mpr (by
              have : col'.1 ≠ col.1 := fun he => hne_col' (Fin.ext he)
              change col.1 < (if col.1 < col'.1 then (⟨col'.1, by omega⟩ : Fin (2 * w)) else ⟨w + col'.1, by omega⟩).1
              split_ifs <;> dsimp only <;> omega)
            have := D.hc_strict r hlt; omega
          have hqm_lt : D.cLo r q_mid < t0 := by
            have hlt : q_mid < ⟨w + col.1, by omega⟩ := Fin.mk_lt_mk.mpr (by
              have : col'.1 ≠ col.1 := fun he => hne_col' (Fin.ext he)
              change (if col.1 < col'.1 then (⟨col'.1, by omega⟩ : Fin (2 * w)) else ⟨w + col'.1, by omega⟩).1 < w + col.1
              split_ifs <;> dsimp only <;> omega)
            have := D.hc_strict r hlt; have := (D.hc_bounds r q_mid).1; omega
          have htb_lt_t0 : tb < t0 := lt_trans hqm_gt hqm_lt
          have hdb_eq : db = t0 - tb := by
            dsimp only [tb] at htb_lt_t0 ⊢
            by_cases h : db ≤ t0
            · rw [show t0 + ov.length - db = (t0 - db) + ov.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at htb_lt_t0 ⊢; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at htb_lt_t0; omega
          let dm := t0 - D.cLo r q_mid
          have hqm_lt_ov : D.cLo r q_mid < ov.length := by rw [hlen]; have := D.hc_bounds r q_mid; omega
          have hdm_mod : (t0 + ov.length - dm) % ov.length = D.cLo r q_mid := by
            rw [show t0 + ov.length - dm = D.cLo r q_mid + ov.length by dsimp only [dm]; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hqm_lt_ov]
          have hqm_ci : ov[D.cLo r q_mid]'hqm_lt_ov ∈ R.cells[i].verts := by simpa only [hdm_mod] using hbwd_ci dm (by dsimp only [dm]; omega)
          obtain ⟨k', hk', hgk'⟩ := hcol'_mem q_mid hqm_mem
          have hqm_nd := hno_other_nonNode col' hne_col' k' hk' (hgk'.symm ▸ hqm_ci)
          exact Nat.find_min hex_bwd (by dsimp only [dm]; omega : dm < db)
            ⟨by dsimp only [dm]; omega, by dsimp only [dm]; omega, by simpa only [hdm_mod] using (hgk' ▸ hqm_nd)⟩
      · obtain ⟨t', h1, h2, _, heqt⟩ := (D.hc_mem_Y r col _).mp ⟨kx, hY.1, hY.2, hkx, hgkx⟩
        have := (hnd.getElem_inj_iff).mp heqt; omega
    rcases hhit with (hf1 | hf2) | (hb1 | hb2)
    · have h := hnot_X tf htf_lt (Or.inl rfl) hdf_nd (hf1 ▸ List.getElem_mem hk1_lt)
      exact ⟨tf, htf_lt, h.1, h.2, hdf_nd⟩
    · have h := hnot_X tf htf_lt (Or.inl rfl) hdf_nd (hf2 ▸ List.getElem_mem hk2_lt)
      exact ⟨tf, htf_lt, h.1, h.2, hdf_nd⟩
    · have h := hnot_X tb htb_lt (Or.inr rfl) hdb_nd (hb1 ▸ List.getElem_mem hk1_lt)
      exact ⟨tb, htb_lt, h.1, h.2, hdb_nd⟩
    · have h := hnot_X tb htb_lt (Or.inr rfl) hdb_nd (hb2 ▸ List.getElem_mem hk2_lt)
      exact ⟨tb, htb_lt, h.1, h.2, hdb_nd⟩

/-- Canonical largest node index in `[cLo r col, cHi r col]` on `ov = (D.ringCyc r).verts.rotate (D.rot r)`. -/
public noncomputable def cc_maxNodeIdx_X {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (col : Fin w) : ℕ :=
  open Classical in
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  let S_nd := (Finset.range ov.length).filter fun t =>
    D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩ ∧
    ∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)
  have hne : S_nd.Nonempty := by
    classical
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_X hS hCyl hw2 hP D r col
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, h1, h2, ht, hnd⟩⟩
  S_nd.max' hne

/-- Canonical smallest node index in `[cLo r col, cHi r col]` on `ov`. -/
public noncomputable def cc_minNodeIdx_X {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (col : Fin w) : ℕ :=
  open Classical in
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  let S_nd := (Finset.range ov.length).filter fun t =>
    D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩ ∧
    ∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)
  have hne : S_nd.Nonempty := by
    classical
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_X hS hCyl hw2 hP D r col
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, h1, h2, ht, hnd⟩⟩
  S_nd.min' hne

/-- Canonical largest node index in `[cLo r (w + col), cHi r (w + col)]` on `ov`. -/
public noncomputable def cc_maxNodeIdx_Y {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (col : Fin w) : ℕ :=
  open Classical in
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  let S_nd := (Finset.range ov.length).filter fun t =>
    D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩ ∧
    ∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)
  have hne : S_nd.Nonempty := by
    classical
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_Y hS hCyl hw2 hP D r col
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, h1, h2, ht, hnd⟩⟩
  S_nd.max' hne

/-- Canonical smallest node index in `[cLo r (w + col), cHi r (w + col)]` on `ov`. -/
public noncomputable def cc_minNodeIdx_Y {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (col : Fin w) : ℕ :=
  open Classical in
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  let S_nd := (Finset.range ov.length).filter fun t =>
    D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩ ∧
    ∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)
  have hne : S_nd.Nonempty := by
    classical
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_Y hS hCyl hw2 hP D r col
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, h1, h2, ht, hnd⟩⟩
  S_nd.min' hne

public lemma cc_maxNodeIdx_X_spec {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (col : Fin w) :
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    let t := cc_maxNodeIdx_X hS hCyl hw2 hP D r col
    D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩ ∧
    (∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)) ∧
    (∀ t' (ht' : t' < ov.length), D.cLo r ⟨col.1, by omega⟩ ≤ t' → t' ≤ D.cHi r ⟨col.1, by omega⟩ →
      R.map.IsNode (ov[t']'ht') → t' ≤ t) := by
  classical
  dsimp only [cc_maxNodeIdx_X]
  set ov := (D.ringCyc r).verts.rotate (D.rot r)
  set S_nd := (Finset.range ov.length).filter fun t =>
    D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩ ∧
    ∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)
  have hS_ne : S_nd.Nonempty := by
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_X hS hCyl hw2 hP D r col
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, h1, h2, ht, hnd⟩⟩
  have hm := Finset.mem_filter.mp (Finset.max'_mem S_nd hS_ne)
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2, fun t' ht' h1 h2 hnd =>
    Finset.le_max' S_nd t' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht', h1, h2, ht', hnd⟩)⟩

public lemma cc_minNodeIdx_X_spec {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (col : Fin w) :
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    let t := cc_minNodeIdx_X hS hCyl hw2 hP D r col
    D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩ ∧
    (∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)) ∧
    (∀ t' (ht' : t' < ov.length), D.cLo r ⟨col.1, by omega⟩ ≤ t' → t' ≤ D.cHi r ⟨col.1, by omega⟩ →
      R.map.IsNode (ov[t']'ht') → t ≤ t') := by
  classical
  dsimp only [cc_minNodeIdx_X]
  set ov := (D.ringCyc r).verts.rotate (D.rot r)
  set S_nd := (Finset.range ov.length).filter fun t =>
    D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩ ∧
    ∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)
  have hS_ne : S_nd.Nonempty := by
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_X hS hCyl hw2 hP D r col
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, h1, h2, ht, hnd⟩⟩
  have hm := Finset.mem_filter.mp (Finset.min'_mem S_nd hS_ne)
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2, fun t' ht' h1 h2 hnd =>
    Finset.min'_le S_nd t' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht', h1, h2, ht', hnd⟩)⟩

public lemma cc_maxNodeIdx_Y_spec {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (col : Fin w) :
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    let t := cc_maxNodeIdx_Y hS hCyl hw2 hP D r col
    D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩ ∧
    (∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)) ∧
    (∀ t' (ht' : t' < ov.length), D.cLo r ⟨w + col.1, by omega⟩ ≤ t' → t' ≤ D.cHi r ⟨w + col.1, by omega⟩ →
      R.map.IsNode (ov[t']'ht') → t' ≤ t) := by
  classical
  dsimp only [cc_maxNodeIdx_Y]
  set ov := (D.ringCyc r).verts.rotate (D.rot r)
  set S_nd := (Finset.range ov.length).filter fun t =>
    D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩ ∧
    ∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)
  have hS_ne : S_nd.Nonempty := by
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_Y hS hCyl hw2 hP D r col
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, h1, h2, ht, hnd⟩⟩
  have hm := Finset.mem_filter.mp (Finset.max'_mem S_nd hS_ne)
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2, fun t' ht' h1 h2 hnd =>
    Finset.le_max' S_nd t' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht', h1, h2, ht', hnd⟩)⟩

public lemma cc_minNodeIdx_Y_spec {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (col : Fin w) :
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    let t := cc_minNodeIdx_Y hS hCyl hw2 hP D r col
    D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩ ∧
    (∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)) ∧
    (∀ t' (ht' : t' < ov.length), D.cLo r ⟨w + col.1, by omega⟩ ≤ t' → t' ≤ D.cHi r ⟨w + col.1, by omega⟩ →
      R.map.IsNode (ov[t']'ht') → t ≤ t') := by
  classical
  dsimp only [cc_minNodeIdx_Y]
  set ov := (D.ringCyc r).verts.rotate (D.rot r)
  set S_nd := (Finset.range ov.length).filter fun t =>
    D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩ ∧
    ∃ ht : t < ov.length, R.map.IsNode (ov[t]'ht)
  have hS_ne : S_nd.Nonempty := by
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_Y hS hCyl hw2 hP D r col
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, h1, h2, ht, hnd⟩⟩
  have hm := Finset.mem_filter.mp (Finset.min'_mem S_nd hS_ne)
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2, fun t' ht' h1 h2 hnd =>
    Finset.min'_le S_nd t' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht', h1, h2, ht', hnd⟩)⟩

end RingColNodes

/-! ## 2. Disjointness of outside columns and outside cycle arcs from `stripSubgraph` -/

section OpenArcsAndDetours

/-- Clean outside columns (`col ∉ [L..Rf]`) and outside cycle arcs on `C 1 .. C 16` are completely
disjoint from `(stripSubgraph SZ Q XQ YQ).verts`. -/
public lemma cc_nonFlat_outside_strip {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (_hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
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
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)) :
    let SZ := deleteVertsSociety S Z
    let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    (∀ (col : Fin w), col ∉ 𝒴 → (col.1 < sk + 20 ∨ sk + 20 + w' - 1 < col.1) →
      ∀ v ∈ (D.pO col).verts, v ∉ (stripSubgraph SZ Q XQ YQ).verts) ∧
    (∀ (r : Fin s), 0 < r.1 →
      let ov := (D.ringCyc r).verts.rotate (D.rot r)
      ∀ (t : ℕ) (ht : t < ov.length),
        (t < D.cLo r ⟨sk + 17, by omega⟩ ∨
         (D.cHi r ⟨sk + 20 + w' + 1, by omega⟩ < t ∧ t < D.cLo r ⟨w + (sk + 17), by omega⟩) ∨
         D.cHi r ⟨w + (sk + 20 + w' + 1), by omega⟩ < t) →
        ov[t]'ht ∉ (stripSubgraph SZ Q XQ YQ).verts) := by
  classical
  intro SZ XQ YQ
  let colCutL : Fin w := ⟨sk + 16, by omega⟩
  let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
  let r0 : Fin s := ⟨0, hs⟩
  let L : Fin w := ⟨sk + 20, by omega⟩
  let Rf : Fin w := ⟨sk + 20 + w' - 1, by omega⟩
  have hSZ_valid : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hL2 : ∀ r : Fin s, 2 ≤ (D.ringCyc r).verts.length := fun r => by
    have h0 := D.hc_bounds r ⟨0, by omega⟩
    have h1 := D.hc_bounds r ⟨1, by omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by omega⟩ : Fin (2 * w)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  have hCr_noZ : ∀ (r : Fin s), 0 < r.1 → ∀ v ∈ (C r).verts, v ∉ Z := fun r hr v hv hvZ =>
    Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r0 < r from Fin.mk_lt_mk.mpr hr)).1
      (hZ_CI0 v hvZ) (Or.inr hv)
  have hbdQ_eq : ∀ v, v ∈ boundaryPathsVerts Q ↔ v ∈ (D.pO L).verts ∨ v ∈ (D.pO Rf).verts := by
    intro v; unfold boundaryPathsVerts
    have hQne : Q.paths ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.head?_eq_some_head hQne, List.head_eq_getElem_zero,
        List.getLast?_eq_getLast_of_ne_nil hQne, List.getLast_eq_getElem]
    simp only [Option.mem_def, Option.some.injEq, Set.mem_ofPred_eq, exists_eq_left']
    have h0v : (Q.paths[0]'(by omega)).verts = (D.pO L).verts := by
      have h := (hQ_props ⟨0, by omega⟩).1; rw [Fin.getElem_fin] at h
      exact (show (⟨sk + 20 + 0, by omega⟩ : Fin w) = L from Fin.ext (by simp [L])) ▸ h
    have hlv : (Q.paths[Q.paths.length - 1]'(by omega)).verts = (D.pO Rf).verts := by
      have h := (hQ_props ⟨Q.paths.length - 1, by omega⟩).1; rw [Fin.getElem_fin] at h
      exact (show (⟨sk + 20 + (Q.paths.length - 1), by omega⟩ : Fin w) = Rf from Fin.ext (by dsimp only [Rf]; omega)) ▸ h
    rw [h0v, hlv]
  have hpO_out_strip : ∀ (col : Fin w), col ∉ 𝒴 → (col.1 < sk + 20 ∨ sk + 20 + w' - 1 < col.1) →
      ∀ v ∈ (D.pO col).verts, v ∉ (stripSubgraph SZ Q XQ YQ).verts := by
    intro col hcol_c hout v hvP hvSt
    have hxs_out : D.xs col ∉ (stripSubgraph SZ Q XQ YQ).verts := fun h => by
      have hXY := stripSubgraph_sites_subset_cc hQ_cc h (isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col))
      have hout' := D.xs_not_subBank_outside hS hP (L := L) (R_idx := Rf) (by dsimp only [L, Rf]; omega) hout
      rcases hXY with hX | hY
      · exact hout'.1 hX
      · exact hout'.2.1 hY
    obtain ⟨P', hP'p, hP'v, _, _, _⟩ := liftPath_deleteVerts (S := S) (Z := Z) (D.hpO_path col).1 (hpO_noZ col hcol_c)
    have hwalk : ∀ (a b : ℕ), a ∈ P'.verts → b ∈ P'.verts →
        ∃ wk : SZ.graph.adj.Walk a b, ∀ z ∈ wk.support, z ∈ P'.verts := by
      have hsub : ∀ (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < P'.verts.length),
          ∃ wk : SZ.graph.adj.Walk (P'.verts[lo]'(by omega)) (P'.verts[hi]'hhi), ∀ z ∈ wk.support, z ∈ P'.verts := by
        intro lo hi hlo hhi
        induction hi with
        | zero =>
          have hlo0 : lo = 0 := by omega
          subst hlo0
          exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ List.getElem_mem _⟩
        | succ hi ih =>
          by_cases he : lo = hi + 1
          · subst he; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ List.getElem_mem _⟩
          · obtain ⟨wk, hwk⟩ := ih (by omega) (by omega)
            have hke : hi < P'.edges.length := by have := hP'p.2.2.1; omega
            obtain ⟨hlt, _, hjo⟩ := hP'p.2.2.2.2 ⟨hi, hke⟩
            rw [List.getD_eq_getElem P'.verts 0 (n := hi) (by omega), List.getD_eq_getElem P'.verts 0 (n := hi + 1) hhi] at hjo
            have hne : P'.verts[hi]'(by omega) ≠ P'.verts[hi + 1]'hhi := fun h => by
              have := (hP'p.2.1.getElem_inj_iff).mp h; omega
            have hadj : SZ.graph.adj.Adj (P'.verts[hi]'(by omega)) (P'.verts[hi + 1]'hhi) :=
              ⟨hne, SZ.graph.edge ⟨P'.edges[hi]'hke, hlt⟩, List.getElem_mem hlt, hjo⟩
            refine ⟨wk.append (.cons hadj .nil), fun z hz => ?_⟩
            rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with h1 | h2
            · exact hwk z h1
            · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
              subst h2; exact List.getElem_mem _
      intro a b ha hb
      rcases List.mem_iff_getElem.mp ha with ⟨i1, hi1, rfl⟩
      rcases List.mem_iff_getElem.mp hb with ⟨i2, hi2, rfl⟩
      by_cases hle : i1 ≤ i2
      · exact hsub i1 i2 hle hi2
      · obtain ⟨wk, hwk⟩ := hsub i2 i1 (by omega) hi1
        exact ⟨wk.reverse, fun z hz => hwk z (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz; exact hz)⟩
    obtain ⟨wk, hwk⟩ := hwalk v (D.xs col) (hP'v ▸ hvP) (hP'v ▸ (D.hpO_first col ▸ path_first_mem_nf (D.hpO_path col).1.1))
    have hav : ∀ z ∈ wk.support, z ∉ boundaryPathsVerts Q := fun z hz hbd => by
      have hzP : z ∈ (D.pO col).verts := hP'v ▸ hwk z hz
      rcases (hbdQ_eq z).mp hbd with hL | hRf
      · exact Set.disjoint_left.mp (D.hpO_disj col L (fun h => by have := congrArg Fin.val h; dsimp only [L] at *; omega)) hzP hL
      · exact Set.disjoint_left.mp (D.hpO_disj col Rf (fun h => by have := congrArg Fin.val h; dsimp only [Rf] at *; omega)) hzP hRf
    exact hxs_out (isIsolatedTransaction_walk_stays_in hIso wk hvSt hav)
  have hS_adj_SZ : ∀ x y, S.graph.adj.Adj x y → x ∉ Z → y ∉ Z → SZ.graph.adj.Adj x y := by
    intro x y ⟨hne, e, he, hjo⟩ hx hy
    refine ⟨hne, e, ?_, hjo⟩
    simp only [SZ, deleteVertsSociety, deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨he, ?_⟩
    rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hx, h2 ▸ hy⟩
    · exact ⟨h1 ▸ hy, h2 ▸ hx⟩
  refine ⟨hpO_out_strip, fun r hr => ?_⟩
  dsimp only
  intro t ht hrange hvSt
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hlen : ov.length = (D.ringCyc r).verts.length := by simp [ov]
  have hwalk_arc : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b < ov.length),
      (∀ j (hj : j < ov.length), a ≤ j → j ≤ b → ov[j]'hj ∉ boundaryPathsVerts Q) →
      ∀ j (hj : j < ov.length), a ≤ j → j ≤ b →
      ∃ wk : SZ.graph.adj.Walk (ov[a]'(by omega)) (ov[j]'hj), ∀ z ∈ wk.support, z ∉ boundaryPathsVerts Q := by
    intro a b ha hb hno j hj h1 h2
    induction j with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hno 0 hj le_rfl h2⟩
    | succ j ih =>
      by_cases he : a = j + 1
      · subst he; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hno (j + 1) hj le_rfl h2⟩
      · obtain ⟨wk, hwk⟩ := ih (by omega) (by omega) (by omega)
        have hstep_S := cycle_adj_rot_nf (D.hringCyc_isCycle r) (hL2 r) (D.rot r) j
        have hstep_S' : S.graph.adj.Adj (ov[j]'(by omega)) (ov[j + 1]'hj) := by
          simpa only [ov, Nat.mod_eq_of_lt (by omega : j < (D.ringCyc r).verts.length),
            Nat.mod_eq_of_lt (by omega : j + 1 < (D.ringCyc r).verts.length)] using hstep_S
        have hstep_SZ := hS_adj_SZ _ _ hstep_S'
          (hCr_noZ r hr _ ((D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _))))
          (hCr_noZ r hr _ ((D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _))))
        refine ⟨wk.append (.cons hstep_SZ .nil), fun z hz => ?_⟩
        rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with hz1 | hz2
        · exact hwk z hz1
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at hz2
          subst hz2; exact hno (j + 1) hj (by omega) h2
  have hov_no_bd : ∀ j (hj : j < ov.length),
      (j < D.cLo r ⟨sk + 17, by omega⟩ ∨
       (D.cHi r ⟨sk + 20 + w' + 1, by omega⟩ < j ∧ j < D.cLo r ⟨w + (sk + 17), by omega⟩) ∨
       D.cHi r ⟨w + (sk + 20 + w' + 1), by omega⟩ < j) →
      ov[j]'hj ∉ boundaryPathsVerts Q := by
    intro j hj hjs hbd
    have hjC : ov[j]'hj ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem hj))
    have hcontra_col : ∀ (col : Fin w), col = L ∨ col = Rf → ov[j]'hj ∈ (D.pO col).verts → False := by
      intro col hcol hvP
      have hcb : sk + 17 < col.1 ∧ col.1 < sk + 20 + w' + 1 := by
        rcases hcol with rfl | rfl <;> dsimp only [L, Rf] <;> omega
      rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, heq⟩
      rcases (D.hxy_mem_C col r k hk).mp (heq ▸ hjC) with hX | hY
      · obtain ⟨t', ht1, ht2, _, heqt⟩ := (D.hc_mem_X r col _).mp ⟨k, hX.1, hX.2, hk, heq⟩
        have := (hnd.getElem_inj_iff).mp heqt
        have h1 := D.hc_strict r (show (⟨sk + 17, by omega⟩ : Fin (2 * w)) < ⟨col.1, by omega⟩ from Fin.mk_lt_mk.mpr hcb.1)
        have h2 := D.hc_strict r (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨sk + 20 + w' + 1, by omega⟩ from Fin.mk_lt_mk.mpr hcb.2)
        have h3 := D.hc_strict r (show (⟨sk + 20 + w' + 1, by omega⟩ : Fin (2 * w)) < ⟨w + (sk + 20 + w' + 1), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have := (D.hc_bounds r ⟨sk + 17, by omega⟩).1; have := (D.hc_bounds r ⟨sk + 20 + w' + 1, by omega⟩).1
        have := (D.hc_bounds r ⟨w + (sk + 20 + w' + 1), by omega⟩).1; omega
      · obtain ⟨t', ht1, ht2, _, heqt⟩ := (D.hc_mem_Y r col _).mp ⟨k, hY.1, hY.2, hk, heq⟩
        have := (hnd.getElem_inj_iff).mp heqt
        have h1 := D.hc_strict r (show (⟨sk + 17, by omega⟩ : Fin (2 * w)) < ⟨w + (sk + 17), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have h2 := D.hc_strict r (show (⟨w + (sk + 17), by omega⟩ : Fin (2 * w)) < ⟨w + col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have h3 := D.hc_strict r (show (⟨w + col.1, by omega⟩ : Fin (2 * w)) < ⟨w + (sk + 20 + w' + 1), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have := (D.hc_bounds r ⟨sk + 17, by omega⟩).1; have := (D.hc_bounds r ⟨w + (sk + 17), by omega⟩).1
        have := (D.hc_bounds r ⟨w + (sk + 20 + w' + 1), by omega⟩).1; omega
    rcases (hbdQ_eq _).mp hbd with hL | hRf
    · exact hcontra_col L (Or.inl rfl) hL
    · exact hcontra_col Rf (Or.inr rfl) hRf
  have hcolCutL_c : colCutL ∉ 𝒴 := hclean 16 (by omega) (by omega)
  have hcolCutR_c : colCutR ∉ 𝒴 := by
    have heq : colCutR = ⟨sk + (20 + w' + 2), by omega⟩ := Fin.ext (by dsimp only [colCutR]; omega)
    rw [heq]; exact hclean (20 + w' + 2) (by omega) (by omega)
  rcases hrange with ht1 | ⟨ht2a, ht2b⟩ | ht3
  · -- Walk in `[0 .. cLo (sk + 17) - 1]` to `cLo colCutL ∈ pO colCutL`!
    have hc_lt : D.cLo r ⟨colCutL.1, by omega⟩ < D.cLo r ⟨sk + 17, by omega⟩ := by
      have := D.hc_strict r (show (⟨colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨sk + 17, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colCutL]; omega))
      have := (D.hc_bounds r ⟨colCutL.1, by omega⟩).1; omega
    have hhit : ov[D.cLo r ⟨colCutL.1, by omega⟩]'(by rw [hlen]; have := D.hc_bounds r ⟨colCutL.1, by omega⟩; omega) ∈ (D.pO colCutL).verts := by
      obtain ⟨k, _, _, hk, heq⟩ := (D.hc_mem_X r colCutL _).mpr ⟨D.cLo r ⟨colCutL.1, by omega⟩, le_rfl, (D.hc_bounds r ⟨colCutL.1, by omega⟩).1,
        by rw [hlen]; have := D.hc_bounds r ⟨colCutL.1, by omega⟩; omega, rfl⟩
      exact heq ▸ List.getElem_mem hk
    obtain ⟨wk1, hwk1⟩ := hwalk_arc 0 (D.cLo r ⟨sk + 17, by omega⟩ - 1) (Nat.zero_le _)
      (by rw [hlen]; have := D.hc_bounds r ⟨sk + 17, by omega⟩; omega)
      (fun j hj _ h2 => hov_no_bd j hj (Or.inl (by omega))) t ht (Nat.zero_le _) (by omega)
    obtain ⟨wk2, hwk2⟩ := hwalk_arc 0 (D.cLo r ⟨sk + 17, by omega⟩ - 1) (Nat.zero_le _)
      (by rw [hlen]; have := D.hc_bounds r ⟨sk + 17, by omega⟩; omega)
      (fun j hj _ h2 => hov_no_bd j hj (Or.inl (by omega))) (D.cLo r ⟨colCutL.1, by omega⟩)
      (by rw [hlen]; have := D.hc_bounds r ⟨colCutL.1, by omega⟩; omega) (Nat.zero_le _) (by omega)
    have hreach := isIsolatedTransaction_walk_stays_in hIso (wk1.reverse.append wk2) hvSt fun z hz => by
      rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with h1 | h2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwk1 z h1
      · exact hwk2 z (List.mem_of_mem_tail h2)
    exact hpO_out_strip colCutL hcolCutL_c (Or.inl (by dsimp only [colCutL]; omega)) _ hhit hreach
  · -- Walk in `[cHi (sk + 20 + w' + 1) + 1 .. cLo (w + sk + 17) - 1]` to `cLo colCutR ∈ pO colCutR`!
    have hc_gt : D.cHi r ⟨sk + 20 + w' + 1, by omega⟩ < D.cLo r ⟨colCutR.1, by omega⟩ :=
      D.hc_strict r (show (⟨sk + 20 + w' + 1, by omega⟩ : Fin (2 * w)) < ⟨colCutR.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colCutR]; omega))
    have hc_lt : D.cLo r ⟨colCutR.1, by omega⟩ < D.cLo r ⟨w + (sk + 17), by omega⟩ := by
      have := D.hc_strict r (show (⟨colCutR.1, by omega⟩ : Fin (2 * w)) < ⟨w + (sk + 17), by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colCutR]; omega))
      have := (D.hc_bounds r ⟨colCutR.1, by omega⟩).1; omega
    have hhit : ov[D.cLo r ⟨colCutR.1, by omega⟩]'(by rw [hlen]; have := D.hc_bounds r ⟨colCutR.1, by omega⟩; omega) ∈ (D.pO colCutR).verts := by
      obtain ⟨k, _, _, hk, heq⟩ := (D.hc_mem_X r colCutR _).mpr ⟨D.cLo r ⟨colCutR.1, by omega⟩, le_rfl, (D.hc_bounds r ⟨colCutR.1, by omega⟩).1,
        by rw [hlen]; have := D.hc_bounds r ⟨colCutR.1, by omega⟩; omega, rfl⟩
      exact heq ▸ List.getElem_mem hk
    obtain ⟨wk1, hwk1⟩ := hwalk_arc (D.cHi r ⟨sk + 20 + w' + 1, by omega⟩ + 1) (D.cLo r ⟨w + (sk + 17), by omega⟩ - 1) (by omega)
      (by rw [hlen]; have := D.hc_bounds r ⟨w + (sk + 17), by omega⟩; omega)
      (fun j hj h1 h2 => hov_no_bd j hj (Or.inr (Or.inl ⟨by omega, by omega⟩))) t ht (by omega) (by omega)
    obtain ⟨wk2, hwk2⟩ := hwalk_arc (D.cHi r ⟨sk + 20 + w' + 1, by omega⟩ + 1) (D.cLo r ⟨w + (sk + 17), by omega⟩ - 1) (by omega)
      (by rw [hlen]; have := D.hc_bounds r ⟨w + (sk + 17), by omega⟩; omega)
      (fun j hj h1 h2 => hov_no_bd j hj (Or.inr (Or.inl ⟨by omega, by omega⟩))) (D.cLo r ⟨colCutR.1, by omega⟩)
      (by rw [hlen]; have := D.hc_bounds r ⟨colCutR.1, by omega⟩; omega) (by omega) (by omega)
    have hreach := isIsolatedTransaction_walk_stays_in hIso (wk1.reverse.append wk2) hvSt fun z hz => by
      rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with h1 | h2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwk1 z h1
      · exact hwk2 z (List.mem_of_mem_tail h2)
    exact hpO_out_strip colCutR hcolCutR_c (Or.inr (by dsimp only [colCutR]; omega)) _ hhit hreach
  · -- Walk in `[cHi (w + sk + 20 + w' + 1) + 1 .. ov.length - 1]` to `cLo (w + colCutR) ∈ pO colCutR`!
    have hc_gt : D.cHi r ⟨w + (sk + 20 + w' + 1), by omega⟩ < D.cLo r ⟨w + colCutR.1, by omega⟩ :=
      D.hc_strict r (show (⟨w + (sk + 20 + w' + 1), by omega⟩ : Fin (2 * w)) < ⟨w + colCutR.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colCutR]; omega))
    have hc_lt : D.cLo r ⟨w + colCutR.1, by omega⟩ < ov.length := by rw [hlen]; have := D.hc_bounds r ⟨w + colCutR.1, by omega⟩; omega
    have hhit : ov[D.cLo r ⟨w + colCutR.1, by omega⟩]'hc_lt ∈ (D.pO colCutR).verts := by
      obtain ⟨k, _, _, hk, heq⟩ := (D.hc_mem_Y r colCutR _).mpr ⟨D.cLo r ⟨w + colCutR.1, by omega⟩, le_rfl, (D.hc_bounds r _).1, hc_lt, rfl⟩
      exact heq ▸ List.getElem_mem hk
    have ht_ov : t < ov.length := ht
    obtain ⟨wk1, hwk1⟩ := hwalk_arc (D.cHi r ⟨w + (sk + 20 + w' + 1), by omega⟩ + 1) (ov.length - 1) (by omega) (by omega)
      (fun j hj h1 _ => hov_no_bd j hj (Or.inr (Or.inr (by omega)))) t ht_ov (by omega) (by omega)
    obtain ⟨wk2, hwk2⟩ := hwalk_arc (D.cHi r ⟨w + (sk + 20 + w' + 1), by omega⟩ + 1) (ov.length - 1) (by omega) (by omega)
      (fun j hj h1 _ => hov_no_bd j hj (Or.inr (Or.inr (by omega)))) (D.cLo r ⟨w + colCutR.1, by omega⟩) hc_lt (by omega) (by omega)
    have hreach := isIsolatedTransaction_walk_stays_in hIso (wk1.reverse.append wk2) hvSt fun z hz => by
      rcases List.mem_append.mp (by rw [← SimpleGraph.Walk.support_append]; exact hz) with h1 | h2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwk1 z h1
      · exact hwk2 z (List.mem_of_mem_tail h2)
    exact hpO_out_strip colCutR hcolCutR_c (Or.inr (by dsimp only [colCutR]; omega)) _ hhit hreach

private lemma cc_disj_ivl_2x2 {t a1 b1 a2 b2 c1 d1 c2 d2 : ℕ}
    (h1 : (a1 ≤ t ∧ t ≤ b1) ∨ (a2 ≤ t ∧ t ≤ b2))
    (h2 : (c1 ≤ t ∧ t ≤ d1) ∨ (c2 ≤ t ∧ t ≤ d2))
    (h11 : b1 < c1 ∨ d1 < a1) (h12 : b1 < c2 ∨ d2 < a1)
    (h21 : b2 < c1 ∨ d1 < a2) (h22 : b2 < c2 ∨ d2 < a2) : False := by omega

private lemma cc_disj_ivl_lt {t a1 b1 a2 b2 c1 d1 c2 d2 : ℕ}
    (h1 : (a1 ≤ t ∧ t ≤ b1) ∨ (a2 ≤ t ∧ t ≤ b2))
    (h2 : (c1 ≤ t ∧ t < d1) ∨ (c2 ≤ t ∧ t < d2))
    (h11 : b1 < c1 ∨ d1 ≤ a1) (h12 : b1 < c2 ∨ d2 ≤ a1)
    (h21 : b2 < c1 ∨ d1 ≤ a2) (h22 : b2 < c2 ∨ d2 ≤ a2) : False := by omega

private lemma cc_disj_ivl_gt {t a1 b1 a2 b2 c1 d1 c2 d2 : ℕ}
    (h1 : (a1 ≤ t ∧ t ≤ b1) ∨ (a2 ≤ t ∧ t ≤ b2))
    (h2 : (c1 < t ∧ t ≤ d1) ∨ (c2 < t ∧ t ≤ d2))
    (h11 : b1 ≤ c1 ∨ d1 < a1) (h12 : b1 ≤ c2 ∨ d2 < a1)
    (h21 : b2 ≤ c1 ∨ d1 < a2) (h22 : b2 ≤ c2 ∨ d2 < a2) : False := by omega

private lemma cc_ring_len2 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) :
    2 ≤ (D.ringCyc r).verts.length := by
  have h0 := D.hc_bounds r ⟨0, by omega⟩
  have h1 := D.hc_bounds r ⟨1, by omega⟩
  have hs01 := D.hc_strict r (show (⟨0, by omega⟩ : Fin (2 * w)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
  omega

private lemma cc_c_lt {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s)
    {i j : ℕ} (hij : i < j) (hj : j < 2 * w) :
    D.cHi r ⟨i, by omega⟩ < D.cLo r ⟨j, hj⟩ :=
  D.hc_strict r (Fin.mk_lt_mk.mpr hij)

private lemma cc_ring_col_idx {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) (col : Fin w) {v : ℕ}
    (hvP : v ∈ (D.pO col).verts) (hvC : v ∈ (C r).verts) :
    ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
      ((D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩) ∨
       (D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩)) := by
  rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
  rcases (D.hxy_mem_C col r k hk).mp hvC with hX | hY
  · obtain ⟨t, h1, h2, ht, heq⟩ := (D.hc_mem_X r col _).mp ⟨k, hX.1, hX.2, hk, rfl⟩
    exact ⟨t, ht, heq, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨t, h1, h2, ht, heq⟩ := (D.hc_mem_Y r col _).mp ⟨k, hY.1, hY.2, hk, rfl⟩
    exact ⟨t, ht, heq, Or.inr ⟨h1, h2⟩⟩

private lemma cc_ring_col_idx_eq {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) (col : Fin w)
    {t : ℕ} (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length)
    (hvP : ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ (D.pO col).verts) :
    (D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩) ∨
    (D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩) := by
  have hvC : ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ (C r).verts :=
    (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  obtain ⟨t', ht', heq, hr⟩ := cc_ring_col_idx D r col hvP hvC
  have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup :=
    List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hteq : t' = t := (hnd.getElem_inj_iff).mp heq
  exact hteq ▸ hr

private lemma splice_cc_detour_core {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) (col : Fin w)
    {lo1 hi1 lo2 hi2 u v : ℕ} {Arc1 Arc2 : List ℕ}
    (hhi1_lt_lo2 : hi1 < lo2)
    (ht1_mem : ∃ (t1 : ℕ) (ht1 : t1 < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      lo1 ≤ t1 ∧ t1 ≤ hi1 ∧ ((D.ringCyc r).verts.rotate (D.rot r))[t1]'ht1 = (D.pO col).verts[D.xHi col r]'(by have := D.hxy_ord col r; omega))
    (ht2_mem : ∃ (t2 : ℕ) (ht2 : t2 < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      lo2 ≤ t2 ∧ t2 ≤ hi2 ∧ ((D.ringCyc r).verts.rotate (D.rot r))[t2]'ht2 = (D.pO col).verts[D.yLo col r]'(by have := D.hxy_ord col r; omega))
    (hA1p : IsSimplePath S.graph.adj Arc1) (hA1h : Arc1.head? = some u)
    (hA1t : Arc1.getLast? = some ((D.pO col).verts[D.xHi col r]'(by have := D.hxy_ord col r; omega)))
    (hA1m : ∀ x, x ∈ Arc1 ↔ ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      lo1 ≤ t ∧ t ≤ hi1 ∧ ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = x)
    (hA2p : IsSimplePath S.graph.adj Arc2)
    (hA2h : Arc2.head? = some ((D.pO col).verts[D.yLo col r]'(by have := D.hxy_ord col r; omega)))
    (hA2t : Arc2.getLast? = some v)
    (hA2m : ∀ x, x ∈ Arc2 ↔ ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      lo2 ≤ t ∧ t ≤ hi2 ∧ ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = x) :
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
    ∃ Det : List ℕ, IsSimplePath S.graph.adj Det ∧ Det.head? = some u ∧ Det.getLast? = some v ∧
      (∀ x ∈ Det, x ∈ CIr.verts ∧ x < S.graph.n) ∧
      (∀ x ∈ Det, x ∈ (D.pO col).verts ∨
        ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = x ∧ ((lo1 ≤ t ∧ t ≤ hi1) ∨ (lo2 ≤ t ∧ t ≤ hi2))) ∧
      (∀ x ∈ pathInner Det, x ∈ (D.pO col).verts ∨
        ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = x ∧
          ((lo1 ≤ t ∧ t ≤ hi1 ∧ ov[t]'ht ≠ u) ∨ (lo2 ≤ t ∧ t ≤ hi2 ∧ ov[t]'ht ≠ v))) := by
  intro ov CIr
  have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hord := D.hxy_ord col r
  obtain ⟨t1, ht1_lt, ht1_lo, ht1_hi, ht1_eq⟩ := ht1_mem
  obtain ⟨t2, ht2_lt, ht2_lo, ht2_hi, ht2_eq⟩ := ht2_mem
  let Mid := (pathSlice (D.pO col) (D.xHi col r) (D.yLo col r) (by omega) (by omega)).verts
  have hMidp : IsSimplePath S.graph.adj Mid := path_isSimplePath_nf (pathSlice_isPathIn (D.hpO_path col).1 _ _)
  have hMidh : Mid.head? = some ((D.pO col).verts[D.xHi col r]'(by omega)) :=
    (path_head_eq_nf hMidp.1).trans (congrArg some (pathSlice_first _ _))
  have hMidt : Mid.getLast? = some ((D.pO col).verts[D.yLo col r]'(by omega)) :=
    (path_getLast_eq_nf hMidp.1).trans (congrArg some (pathSlice_last _ _))
  have hMid_C : ∀ x ∈ Mid, x ∈ (C r).verts →
      x = (D.pO col).verts[D.xHi col r]'(by omega) ∨ x = (D.pO col).verts[D.yLo col r]'(by omega) := by
    intro x hx hxC; rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨k, hk1, hk2, hklt, rfl⟩
    rcases (D.hxy_mem_C col r k hklt).mp hxC with hX | hY
    · left; congr 1; omega
    · right; congr 1; omega
  have hA1_Mid : ∀ x ∈ Arc1, x ∈ Mid → x = (D.pO col).verts[D.xHi col r]'(by omega) := by
    intro x hx1 hxM; obtain ⟨t, ht_lt, _, ht_hi, rfl⟩ := (hA1m x).mp hx1
    have hxC : ov[t]'ht_lt ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
    rcases hMid_C _ hxM hxC with h | h
    · exact h
    · exfalso; have := (hnd.getElem_inj_iff).mp (h.trans ht2_eq.symm); omega
  obtain ⟨hAMp, hAMh, hAMt, hAMm, _⟩ := simplePath_splice_nf hA1p hMidp hA1t hMidh hA1_Mid
  have hAM_A2 : ∀ x ∈ Arc1 ++ Mid.tail, x ∈ Arc2 → x = (D.pO col).verts[D.yLo col r]'(by omega) := by
    intro x hxAM hx2; obtain ⟨t, ht_lt, ht_lo, _, rfl⟩ := (hA2m x).mp hx2
    rcases (hAMm _).mp hxAM with hx1 | hxM
    · exfalso; obtain ⟨t', _, _, ht'_hi, heq⟩ := (hA1m _).mp hx1
      have := (hnd.getElem_inj_iff).mp heq; omega
    · have hxC : ov[t]'ht_lt ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
      rcases hMid_C _ hxM hxC with h | h
      · exfalso; have := (hnd.getElem_inj_iff).mp (h.trans ht1_eq.symm); omega
      · exact h
  obtain ⟨hDp, hDh, hDt, hDm, _⟩ := simplePath_splice_nf hAMp hA2p (hAMt.trans hMidt) hA2h hAM_A2
  let Det := (Arc1 ++ Mid.tail) ++ Arc2.tail
  have hDet_hd : Det.head? = some u := hDh.trans (hAMh.trans hA1h)
  have hDet_tl : Det.getLast? = some v := hDt.trans hA2t
  refine ⟨Det, hDp, hDet_hd, hDet_tl, ?_, ?_, ?_⟩
  · intro x hx
    rcases (hDm x).mp hx with hvAM | hv2
    · rcases (hAMm x).mp hvAM with hv1 | hvM
      · obtain ⟨t, ht_lt, _, _, rfl⟩ := (hA1m x).mp hv1
        have hvC := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
        exact ⟨Or.inr hvC, (hN.grounded r).1.2.2.2.2.1 _ hvC⟩
      · rcases (pathSlice_verts_mem _ _ x).mp hvM with ⟨k, hk1, hk2, hklt, rfl⟩
        exact ⟨D.hxy_closedInner col r k hklt ⟨by omega, by omega⟩, (D.hpO_path col).1.2.2.2.1 _ (List.getElem_mem hklt)⟩
    · obtain ⟨t, ht_lt, _, _, rfl⟩ := (hA2m x).mp hv2
      have hvC := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
      exact ⟨Or.inr hvC, (hN.grounded r).1.2.2.2.2.1 _ hvC⟩
  · intro x hx
    rcases (hDm x).mp hx with hvAM | hv2
    · rcases (hAMm x).mp hvAM with hv1 | hvM
      · right; obtain ⟨t, ht, h1, h2, rfl⟩ := (hA1m x).mp hv1; exact ⟨t, ht, rfl, Or.inl ⟨h1, h2⟩⟩
      · left; rcases (pathSlice_verts_mem _ _ x).mp hvM with ⟨_, _, _, hklt, rfl⟩; exact List.getElem_mem hklt
    · right; obtain ⟨t, ht, h1, h2, rfl⟩ := (hA2m x).mp hv2; exact ⟨t, ht, rfl, Or.inr ⟨h1, h2⟩⟩
  · intro x hx
    obtain ⟨hvD, hxu, hxv⟩ := (mem_pathInner_iff_nf hDp.2.1 hDet_hd hDet_tl x).mp hx
    rcases (hDm x).mp hvD with hvAM | hv2
    · rcases (hAMm x).mp hvAM with hv1 | hvM
      · right; obtain ⟨t, ht, h1, h2, rfl⟩ := (hA1m x).mp hv1; exact ⟨t, ht, rfl, Or.inl ⟨h1, h2, hxu⟩⟩
      · left; rcases (pathSlice_verts_mem _ _ x).mp hvM with ⟨_, _, _, hklt, rfl⟩; exact List.getElem_mem hklt
    · right; obtain ⟨t, ht, h1, h2, rfl⟩ := (hA2m x).mp hv2; exact ⟨t, ht, rfl, Or.inr ⟨h1, h2, hxv⟩⟩

private lemma cc_detour_CI_facts {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C} :
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    (∀ (r : Fin s), r.1 ≤ 15 →
      (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts ⊆ CI15.verts) ∧
    (∀ {r₁ r₂ : Fin s}, r₁ < r₂ →
      ∀ v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₁) (hN.avoids_center r₁)) (C r₁)).verts,
      v ∉ (C r₂).verts) := by
  intro r15 CI15
  refine ⟨?_, fun hlt v hv1 hv2 => Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1 hv1 (Or.inr hv2)⟩
  intro r hr v hv
  by_cases he : r.1 = 15
  · have : r = r15 := Fin.ext he; subst this; exact hv
  · have hlt : r < r15 := Fin.mk_lt_mk.mpr (by omega)
    have hmono := (hN.fullTrace_inner_mono arcChoice (le_of_lt hlt)).1
    rcases hv with hI | hC
    · exact Or.inl (hmono hI)
    · have hnotO : v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15))).verts := fun hO =>
        Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1 (Or.inr hC) (Or.inl hO)
      have hv_lt := (hN.grounded r).1.2.2.2.2.1 v hC
      have hpart : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15))).verts ∪
          (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15))).verts := by
        rw [(T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)) (hN.separates r15)).2.2.2.1]
        exact hv_lt
      exact Or.inl (hpart.resolve_right hnotO)

private lemma build_cc_nonFlat_detourL {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {𝒴 : Finset (Fin w)} {sk w' : ℕ} (hsk_hi : sk + w' + 40 ≤ w)
    (hclean : ∀ d : ℕ, d < w' + 40 → ∀ hlt : sk + d < w, (⟨sk + d, hlt⟩ : Fin w) ∉ 𝒴)
    {stripVerts : Set ℕ}
    (hpO_out_strip : ∀ col : Fin w, col ∉ 𝒴 →
      (col.1 < sk + 20 ∨ sk + 20 + w' - 1 < col.1) → ∀ v ∈ (D.pO col).verts, v ∉ stripVerts)
    (hArc_out_strip : ∀ (r : Fin s) (_hr : 0 < r.1) (t : ℕ)
      (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      (t < D.cLo r ⟨sk + 17, by omega⟩ ∨
       (D.cHi r ⟨sk + 20 + w' + 1, by omega⟩ < t ∧ t < D.cLo r ⟨w + (sk + 17), by omega⟩) ∨
       D.cHi r ⟨w + (sk + 20 + w' + 1), by omega⟩ < t) →
      ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∉ stripVerts)
    (m : Fin 15) :
    let hw2 : 2 ≤ w := by omega
    let colCutL : Fin w := ⟨sk + 16, by omega⟩
    let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
    let radCol : Fin 5 → Fin w := fun i => match i.1 with
      | 0 => ⟨sk + 17, by omega⟩ | 1 => ⟨sk + 18, by omega⟩ | 2 => ⟨sk + 19, by omega⟩
      | 3 => ⟨sk + 20 + w', by omega⟩ | _ => ⟨sk + 20 + w' + 1, by omega⟩
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let col : Fin w := ⟨sk + 15 - m.1, by omega⟩
    let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
    let uLm := ((D.ringCyc r).verts.rotate (D.rot r))[cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL]'(
      (cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose)
    let vLm := ((D.ringCyc r).verts.rotate (D.rot r))[cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL]'(
      (cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose)
    ∃ Det : List ℕ, IsSimplePath S.graph.adj Det ∧ Det.head? = some uLm ∧ Det.getLast? = some vLm ∧
      (∀ v ∈ Det, v ∈ CIr.verts ∧ v < S.graph.n) ∧
      (∀ v ∈ Det, v ∈ (D.pO col).verts ∨
        ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
          ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
          ((D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL) ∨
           (D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL))) ∧
      (∀ v ∈ pathInner Det, v ∉ stripVerts ∧
        (∀ i : Fin 5, v ∉ (D.pO (radCol i)).verts) ∧
        (∀ (r' : Fin s) (_hr' : 0 < r'.1) (t : ℕ) (ht : t < ((D.ringCyc r').verts.rotate (D.rot r')).length),
          ((D.ringCyc r').verts.rotate (D.rot r'))[t]'ht = v →
          ¬ (cc_maxNodeIdx_X hS hCyl hw2 hP D r' colCutL ≤ t ∧ t ≤ cc_minNodeIdx_X hS hCyl hw2 hP D r' colCutR) ∧
          ¬ (cc_maxNodeIdx_Y hS hCyl hw2 hP D r' colCutL ≤ t ∧ t ≤ cc_minNodeIdx_Y hS hCyl hw2 hP D r' colCutR))) := by
  intro hw2 colCutL colCutR radCol r col CIr uLm vLm
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hord := D.hxy_ord col r
  have huL_sp := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL
  have hvL_sp := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL
  set tu := cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL
  set tv := cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL
  obtain ⟨t1, ht1_lo, ht1_hi, ht1_lt, ht1_eq⟩ := (D.hc_mem_X r col _).mp ⟨D.xHi col r, hord.1, le_rfl, by omega, rfl⟩
  obtain ⟨t2, ht2_lo, ht2_hi, ht2_lt, ht2_eq⟩ := (D.hc_mem_Y r col _).mp ⟨D.yLo col r, le_rfl, hord.2.2.2.1, by omega, rfl⟩
  have h1 := cc_c_lt D r (i := col.1) (j := colCutL.1) (by dsimp only [col, colCutL]; omega) (by omega)
  have h2 := cc_c_lt D r (i := colCutL.1) (j := w + col.1) (by dsimp only [colCutL]; omega) (by omega)
  have h3 := cc_c_lt D r (i := w + col.1) (j := w + colCutL.1) (by dsimp only [col, colCutL]; omega) (by omega)
  have htu_lt_C : tu < (D.ringCyc r).verts.length := by have := D.hc_bounds r ⟨colCutL.1, by omega⟩; omega
  have htv_lt_C : tv < (D.ringCyc r).verts.length := by have := D.hc_bounds r ⟨w + colCutL.1, by omega⟩; omega
  obtain ⟨hA1p, hA1h, hA1t, hA1m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (cc_ring_len2 hw2 D r) (D.rot r) t1 tu (by omega) htu_lt_C
  obtain ⟨hA2p, hA2h, hA2t, hA2m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (cc_ring_len2 hw2 D r) (D.rot r) t2 tv (by omega) htv_lt_C
  obtain ⟨Det, hDp, hDh, hDt, hCI, hloc, hinner⟩ := splice_cc_detour_core D r col
    (lo1 := t1) (hi1 := tu) (lo2 := t2) (hi2 := tv) (u := uLm) (v := vLm) (by omega)
    ⟨t1, ht1_lt, le_rfl, by omega, ht1_eq⟩ ⟨t2, ht2_lt, le_rfl, by omega, ht2_eq⟩
    (isSimplePath_reverse_nf hA1p) (by rw [List.head?_reverse, hA1t])
    ((List.getLast?_reverse.trans hA1h).trans (congrArg some ht1_eq))
    (fun x => (List.mem_reverse.trans (hA1m x)).trans ⟨fun ⟨t, a, b, c, d⟩ => ⟨t, c, a, b, d⟩, fun ⟨t, c, a, b, d⟩ => ⟨t, a, b, c, d⟩⟩)
    hA2p (hA2h.trans (congrArg some ht2_eq)) hA2t
    (fun x => (hA2m x).trans ⟨fun ⟨t, a, b, c, d⟩ => ⟨t, c, a, b, d⟩, fun ⟨t, c, a, b, d⟩ => ⟨t, a, b, c, d⟩⟩)
  refine ⟨Det, hDp, hDh, hDt, hCI, ?_, ?_⟩
  · intro v hv
    rcases hloc v hv with hP | ⟨t, ht, rfl, ⟨a, b⟩ | ⟨a, b⟩⟩
    · exact Or.inl hP
    · exact Or.inr ⟨t, ht, rfl, Or.inl ⟨by omega, b⟩⟩
    · exact Or.inr ⟨t, ht, rfl, Or.inr ⟨by omega, b⟩⟩
  · intro v hv
    have hv_case : v ∈ (D.pO col).verts ∨
        ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
          ((D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t < tu) ∨ (D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t < tv)) := by
      rcases hinner v hv with hP | ⟨t, ht, rfl, ⟨a, b, hne⟩ | ⟨a, b, hne⟩⟩
      · exact Or.inl hP
      · exact Or.inr ⟨t, ht, rfl, Or.inl ⟨by omega, lt_of_le_of_ne b fun heq => hne (by dsimp only [uLm, r]; congr 1)⟩⟩
      · exact Or.inr ⟨t, ht, rfl, Or.inr ⟨by omega, lt_of_le_of_ne b fun heq => hne (by dsimp only [vLm, r]; congr 1)⟩⟩
    have hrad_b : ∀ i : Fin 5, sk + 17 ≤ (radCol i).1 ∧ (radCol i).1 ≤ sk + 20 + w' + 1 := by
      intro i; fin_cases i <;> simp [radCol] <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rcases hv_case with hPv | ⟨t, ht, rfl, htr⟩
      · have hcol_c : col ∉ 𝒴 := by
          have heq : col = ⟨sk + (15 - m.1), by omega⟩ := Fin.ext (by dsimp only [col]; omega)
          rw [heq]; exact hclean (15 - m.1) (by omega) (by omega)
        exact hpO_out_strip col hcol_c (Or.inl (by dsimp only [col]; omega)) v hPv
      · refine hArc_out_strip r (by dsimp only [r]; omega) t ht ?_
        rcases htr with ⟨_, h2⟩ | ⟨h1, h2⟩
        · left; have := cc_c_lt D r (i := colCutL.1) (j := sk + 17) (by dsimp only [colCutL]; omega) (by omega); omega
        · right; left
          have h1' := cc_c_lt D r (i := sk + 20 + w' + 1) (j := w + col.1) (by omega) (by omega)
          have h2' := cc_c_lt D r (i := w + colCutL.1) (j := w + (sk + 17)) (by dsimp only [colCutL]; omega) (by omega)
          omega
    · intro i hvR
      rcases hv_case with hPv | ⟨t, ht, rfl, htr⟩
      · have hne : col ≠ radCol i := fun h => by have hval := congrArg Fin.val h; have hb := hrad_b i; dsimp only [col] at hval; omega
        exact Set.disjoint_left.mp (D.hpO_disj col (radCol i) hne) hPv hvR
      · have hb := hrad_b i
        have h1' := le_of_lt (lt_of_le_of_lt huL_sp.2.1 (cc_c_lt D r (i := colCutL.1) (j := (radCol i).1) (by dsimp only [colCutL]; omega) (by omega)))
        have h2' := cc_c_lt D r (i := (radCol i).1) (j := w + col.1) (by have := (radCol i).2; omega) (by omega)
        have h3' := le_of_lt (lt_of_le_of_lt huL_sp.2.1 (cc_c_lt D r (i := colCutL.1) (j := w + (radCol i).1) (by dsimp only [colCutL]; omega) (by omega)))
        have h4' := le_of_lt (lt_of_le_of_lt hvL_sp.2.1 (cc_c_lt D r (i := w + colCutL.1) (j := w + (radCol i).1) (by dsimp only [colCutL]; omega) (by omega)))
        exact cc_disj_ivl_lt (cc_ring_col_idx_eq D r (radCol i) ht hvR) htr
          (Or.inr h1') (Or.inl h2') (Or.inr h3') (Or.inr h4')
    · intro r' hr' t' ht' heqv
      have huL'_sp := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r' colCutL
      have huR'_sp := cc_minNodeIdx_X_spec hS hCyl hw2 hP D r' colCutR
      have hvL'_sp := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r' colCutL
      have hvR'_sp := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r' colCutR
      rcases hv_case with hPv | ⟨t, ht, rfl, htr⟩
      · have hidx := cc_ring_col_idx_eq D r' col ht' (heqv.symm ▸ hPv)
        have h1' := lt_of_lt_of_le (cc_c_lt D r' (i := col.1) (j := colCutL.1) (by dsimp only [col, colCutL]; omega) (by omega)) huL'_sp.1
        have h2' := lt_of_lt_of_le (cc_c_lt D r' (i := col.1) (j := w + colCutL.1) (by omega) (by omega)) hvL'_sp.1
        have h3' := lt_of_le_of_lt huR'_sp.2.1 (cc_c_lt D r' (i := colCutR.1) (j := w + col.1) (by dsimp only [colCutR]; omega) (by omega))
        have h4' := lt_of_lt_of_le (cc_c_lt D r' (i := w + col.1) (j := w + colCutL.1) (by dsimp only [col, colCutL]; omega) (by omega)) hvL'_sp.1
        exact ⟨fun h => hidx.elim
            (fun h0 => Nat.not_lt.mpr h.1 (lt_of_le_of_lt h0.2 h1'))
            (fun h0 => Nat.not_lt.mpr h0.1 (lt_of_le_of_lt h.2 h3')),
          fun h => hidx.elim
            (fun h0 => Nat.not_lt.mpr h.1 (lt_of_le_of_lt h0.2 h2'))
            (fun h0 => Nat.not_lt.mpr h.1 (lt_of_le_of_lt h0.2 h4'))⟩
      · have hr_eq : r' = r := by
          by_contra hne
          have hc1 := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
          have hc2 := heqv ▸ (D.hringCyc_verts r' _).mp (List.mem_rotate.mp (List.getElem_mem ht'))
          exact Set.disjoint_left.mp (hN.disjoint r r' (Ne.symm hne)) hc1 hc2
        subst hr_eq
        have hteq : t' = t := (hnd.getElem_inj_iff).mp heqv
        have h1' := lt_of_le_of_lt huR'_sp.2.1 (cc_c_lt D r (i := colCutR.1) (j := w + col.1) (by dsimp only [colCutR]; omega) (by omega))
        have h2' := le_of_lt (lt_of_le_of_lt huL'_sp.2.1 (lt_of_lt_of_le (cc_c_lt D r (i := colCutL.1) (j := w + colCutL.1) (by omega) (by omega)) hvL'_sp.1))
        exact ⟨fun h => htr.elim
            (fun h0 => Nat.not_lt.mpr (hteq ▸ h.1) h0.2)
            (fun h0 => Nat.not_lt.mpr h0.1 (lt_of_le_of_lt (hteq ▸ h.2) h1')),
          fun h => htr.elim
            (fun h0 => Nat.not_lt.mpr (hteq ▸ h.1) (lt_of_lt_of_le h0.2 h2'))
            (fun h0 => Nat.not_lt.mpr (hteq ▸ h.1) h0.2)⟩

private lemma build_cc_nonFlat_detourR {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {𝒴 : Finset (Fin w)} {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (hclean : ∀ d : ℕ, d < w' + 40 → ∀ hlt : sk + d < w, (⟨sk + d, hlt⟩ : Fin w) ∉ 𝒴)
    {stripVerts : Set ℕ}
    (hpO_out_strip : ∀ col : Fin w, col ∉ 𝒴 →
      (col.1 < sk + 20 ∨ sk + 20 + w' - 1 < col.1) → ∀ v ∈ (D.pO col).verts, v ∉ stripVerts)
    (hArc_out_strip : ∀ (r : Fin s) (_hr : 0 < r.1) (t : ℕ)
      (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      (t < D.cLo r ⟨sk + 17, by omega⟩ ∨
       (D.cHi r ⟨sk + 20 + w' + 1, by omega⟩ < t ∧ t < D.cLo r ⟨w + (sk + 17), by omega⟩) ∨
       D.cHi r ⟨w + (sk + 20 + w' + 1), by omega⟩ < t) →
      ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∉ stripVerts)
    (m : Fin 15) :
    let hw2 : 2 ≤ w := by omega
    let colCutL : Fin w := ⟨sk + 16, by omega⟩
    let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
    let radCol : Fin 5 → Fin w := fun i => match i.1 with
      | 0 => ⟨sk + 17, by omega⟩ | 1 => ⟨sk + 18, by omega⟩ | 2 => ⟨sk + 19, by omega⟩
      | 3 => ⟨sk + 20 + w', by omega⟩ | _ => ⟨sk + 20 + w' + 1, by omega⟩
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let col : Fin w := ⟨sk + 20 + w' + 3 + m.1, by omega⟩
    let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
    let uRm := ((D.ringCyc r).verts.rotate (D.rot r))[cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR]'(
      (cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose)
    let vRm := ((D.ringCyc r).verts.rotate (D.rot r))[cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR]'(
      (cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose)
    ∃ Det : List ℕ, IsSimplePath S.graph.adj Det ∧ Det.head? = some uRm ∧ Det.getLast? = some vRm ∧
      (∀ v ∈ Det, v ∈ CIr.verts ∧ v < S.graph.n) ∧
      (∀ v ∈ Det, v ∈ (D.pO col).verts ∨
        ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
          ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
          ((cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩) ∨
           (cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩))) ∧
      (∀ v ∈ pathInner Det, v ∉ stripVerts ∧
        (∀ i : Fin 5, v ∉ (D.pO (radCol i)).verts) ∧
        (∀ (r' : Fin s) (_hr' : 0 < r'.1) (t : ℕ) (ht : t < ((D.ringCyc r').verts.rotate (D.rot r')).length),
          ((D.ringCyc r').verts.rotate (D.rot r'))[t]'ht = v →
          ¬ (cc_maxNodeIdx_X hS hCyl hw2 hP D r' colCutL ≤ t ∧ t ≤ cc_minNodeIdx_X hS hCyl hw2 hP D r' colCutR) ∧
          ¬ (cc_maxNodeIdx_Y hS hCyl hw2 hP D r' colCutL ≤ t ∧ t ≤ cc_minNodeIdx_Y hS hCyl hw2 hP D r' colCutR))) := by
  intro hw2 colCutL colCutR radCol r col CIr uRm vRm
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hlen : ov.length = (D.ringCyc r).verts.length := by simp [ov]
  have hord := D.hxy_ord col r
  have huR_sp := cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR
  have hvR_sp := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR
  set tu := cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR
  set tv := cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR
  obtain ⟨t1, ht1_lo, ht1_hi, ht1_lt, ht1_eq⟩ := (D.hc_mem_X r col _).mp ⟨D.xHi col r, hord.1, le_rfl, by omega, rfl⟩
  obtain ⟨t2, ht2_lo, ht2_hi, ht2_lt, ht2_eq⟩ := (D.hc_mem_Y r col _).mp ⟨D.yLo col r, le_rfl, hord.2.2.2.1, by omega, rfl⟩
  have h1 := cc_c_lt D r (i := colCutR.1) (j := col.1) (by dsimp only [col, colCutR]; omega) (by omega)
  have h2 := cc_c_lt D r (i := col.1) (j := w + colCutR.1) (by have := col.2; omega) (by omega)
  have h3 := cc_c_lt D r (i := w + colCutR.1) (j := w + col.1) (by dsimp only [col, colCutR]; omega) (by omega)
  obtain ⟨hA1p, hA1h, hA1t, hA1m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (cc_ring_len2 hw2 D r) (D.rot r) tu t1 (by omega) (by rw [← hlen]; exact ht1_lt)
  obtain ⟨hA2p, hA2h, hA2t, hA2m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (cc_ring_len2 hw2 D r) (D.rot r) tv t2 (by omega) (by rw [← hlen]; exact ht2_lt)
  obtain ⟨Det, hDp, hDh, hDt, hCI, hloc, hinner⟩ := splice_cc_detour_core D r col
    (lo1 := tu) (hi1 := t1) (lo2 := tv) (hi2 := t2) (u := uRm) (v := vRm) (by omega)
    ⟨t1, ht1_lt, by omega, le_rfl, ht1_eq⟩ ⟨t2, ht2_lt, by omega, le_rfl, ht2_eq⟩
    hA1p hA1h (hA1t.trans (congrArg some ht1_eq))
    (fun x => (hA1m x).trans ⟨fun ⟨t, a, b, c, d⟩ => ⟨t, c, a, b, d⟩, fun ⟨t, c, a, b, d⟩ => ⟨t, a, b, c, d⟩⟩)
    (isSimplePath_reverse_nf hA2p) ((List.head?_reverse.trans hA2t).trans (congrArg some ht2_eq))
    (by rw [List.getLast?_reverse, hA2h])
    (fun x => (List.mem_reverse.trans (hA2m x)).trans ⟨fun ⟨t, a, b, c, d⟩ => ⟨t, c, a, b, d⟩, fun ⟨t, c, a, b, d⟩ => ⟨t, a, b, c, d⟩⟩)
  refine ⟨Det, hDp, hDh, hDt, hCI, ?_, ?_⟩
  · intro v hv
    rcases hloc v hv with hP | ⟨t, ht, rfl, ⟨a, b⟩ | ⟨a, b⟩⟩
    · exact Or.inl hP
    · exact Or.inr ⟨t, ht, rfl, Or.inl ⟨a, by omega⟩⟩
    · exact Or.inr ⟨t, ht, rfl, Or.inr ⟨a, by omega⟩⟩
  · intro v hv
    have hv_case : v ∈ (D.pO col).verts ∨
        ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
          ((tu < t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩) ∨ (tv < t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩)) := by
      rcases hinner v hv with hP | ⟨t, ht, rfl, ⟨a, b, hne⟩ | ⟨a, b, hne⟩⟩
      · exact Or.inl hP
      · exact Or.inr ⟨t, ht, rfl, Or.inl ⟨lt_of_le_of_ne a fun heq => hne (by dsimp only [uRm, r]; congr 1; exact heq.symm), by omega⟩⟩
      · exact Or.inr ⟨t, ht, rfl, Or.inr ⟨lt_of_le_of_ne a fun heq => hne (by dsimp only [vRm, r]; congr 1; exact heq.symm), by omega⟩⟩
    have hrad_b : ∀ i : Fin 5, sk + 17 ≤ (radCol i).1 ∧ (radCol i).1 ≤ sk + 20 + w' + 1 := by
      intro i; fin_cases i <;> simp [radCol] <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rcases hv_case with hPv | ⟨t, ht, rfl, htr⟩
      · have hcol_c : col ∉ 𝒴 := by
          have heq : col = ⟨sk + (20 + w' + 3 + m.1), by omega⟩ := Fin.ext (by dsimp only [col]; omega)
          rw [heq]; exact hclean (20 + w' + 3 + m.1) (by omega) (by omega)
        exact hpO_out_strip col hcol_c (Or.inr (by dsimp only [col]; omega)) v hPv
      · refine hArc_out_strip r (by dsimp only [r]; omega) t ht ?_
        rcases htr with ⟨h1', h2'⟩ | ⟨h1', _⟩
        · right; left
          have h1'' := cc_c_lt D r (i := sk + 20 + w' + 1) (j := colCutR.1) (by dsimp only [colCutR]; omega) (by omega)
          have h2'' := cc_c_lt D r (i := col.1) (j := w + (sk + 17)) (by have := col.2; omega) (by omega)
          omega
        · right; right
          have h1'' := cc_c_lt D r (i := w + (sk + 20 + w' + 1)) (j := w + colCutR.1) (by dsimp only [colCutR]; omega) (by omega)
          omega
    · intro i hvR
      rcases hv_case with hPv | ⟨t, ht, rfl, htr⟩
      · have hne : col ≠ radCol i := fun h => by have hval := congrArg Fin.val h; have hb := hrad_b i; dsimp only [col] at hval; omega
        exact Set.disjoint_left.mp (D.hpO_disj col (radCol i) hne) hPv hvR
      · have hb := hrad_b i
        have h1' := le_of_lt (lt_of_lt_of_le (cc_c_lt D r (i := (radCol i).1) (j := colCutR.1) (by dsimp only [colCutR]; omega) (by omega)) huR_sp.1)
        have h2' := le_of_lt (lt_of_lt_of_le (cc_c_lt D r (i := (radCol i).1) (j := w + colCutR.1) (by dsimp only [colCutR]; omega) (by omega)) hvR_sp.1)
        have h3' := cc_c_lt D r (i := col.1) (j := w + (radCol i).1) (by have := col.2; omega) (by omega)
        have h4' := le_of_lt (lt_of_lt_of_le (cc_c_lt D r (i := w + (radCol i).1) (j := w + colCutR.1) (by dsimp only [colCutR]; omega) (by omega)) hvR_sp.1)
        exact cc_disj_ivl_gt (cc_ring_col_idx_eq D r (radCol i) ht hvR) htr
          (Or.inl h1') (Or.inl h2') (Or.inr h3') (Or.inl h4')
    · intro r' hr' t' ht' heqv
      have huL'_sp := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r' colCutL
      have huR'_sp := cc_minNodeIdx_X_spec hS hCyl hw2 hP D r' colCutR
      have hvL'_sp := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r' colCutL
      have hvR'_sp := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r' colCutR
      rcases hv_case with hPv | ⟨t, ht, rfl, htr⟩
      · have hidx := cc_ring_col_idx_eq D r' col ht' (heqv.symm ▸ hPv)
        have h1' := lt_of_le_of_lt huR'_sp.2.1 (cc_c_lt D r' (i := colCutR.1) (j := col.1) (by dsimp only [col, colCutR]; omega) (by omega))
        have h2' := lt_of_lt_of_le (cc_c_lt D r' (i := col.1) (j := w + colCutL.1) (by have := col.2; omega) (by omega)) hvL'_sp.1
        have h3' := lt_of_le_of_lt huR'_sp.2.1 (cc_c_lt D r' (i := colCutR.1) (j := w + col.1) (by dsimp only [colCutR]; omega) (by omega))
        have h4' := lt_of_le_of_lt hvR'_sp.2.1 (cc_c_lt D r' (i := w + colCutR.1) (j := w + col.1) (by dsimp only [col, colCutR]; omega) (by omega))
        exact ⟨fun h => hidx.elim
            (fun h0 => Nat.not_lt.mpr h0.1 (lt_of_le_of_lt h.2 h1'))
            (fun h0 => Nat.not_lt.mpr h0.1 (lt_of_le_of_lt h.2 h3')),
          fun h => hidx.elim
            (fun h0 => Nat.not_lt.mpr h.1 (lt_of_le_of_lt h0.2 h2'))
            (fun h0 => Nat.not_lt.mpr h0.1 (lt_of_le_of_lt h.2 h4'))⟩
      · have hr_eq : r' = r := by
          by_contra hne
          have hc1 := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
          have hc2 := heqv ▸ (D.hringCyc_verts r' _).mp (List.mem_rotate.mp (List.getElem_mem ht'))
          exact Set.disjoint_left.mp (hN.disjoint r r' (Ne.symm hne)) hc1 hc2
        subst hr_eq
        have hteq : t' = t := (hnd.getElem_inj_iff).mp heqv
        have h1' := lt_of_lt_of_le (cc_c_lt D r (i := col.1) (j := w + colCutL.1) (by have := col.2; omega) (by omega)) hvL'_sp.1
        have h2' := le_of_lt (lt_of_le_of_lt huR'_sp.2.1 (lt_of_lt_of_le (cc_c_lt D r (i := colCutR.1) (j := w + colCutR.1) (by omega) (by omega)) hvR'_sp.1))
        exact ⟨fun h => htr.elim
            (fun h0 => Nat.not_lt.mpr (hteq ▸ h.2) h0.1)
            (fun h0 => Nat.not_lt.mpr (hteq ▸ h.2) (lt_of_le_of_lt h2' h0.1)),
          fun h => htr.elim
            (fun h0 => Nat.not_lt.mpr (hteq ▸ h.1) (lt_of_le_of_lt h0.2 h1'))
            (fun h0 => Nat.not_lt.mpr (hteq ▸ h.2) h0.1)⟩

private lemma cc_nonFlat_detours_disjoint {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {sk w' : ℕ} (hsk_hi : sk + w' + 40 ≤ w)
    (hCI_disj_C : ∀ {r₁ r₂ : Fin s}, r₁ < r₂ →
      ∀ v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₁) (hN.avoids_center r₁)) (C r₁)).verts,
      v ∉ (C r₂).verts)
    {DetL DetR : Fin 15 → List ℕ}
    (hL_CI : ∀ m : Fin 15, ∀ v ∈ DetL m,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨m.1 + 1, by omega⟩) (hN.avoids_center ⟨m.1 + 1, by omega⟩))
        (C ⟨m.1 + 1, by omega⟩)).verts)
    (hR_CI : ∀ m : Fin 15, ∀ v ∈ DetR m,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨m.1 + 1, by omega⟩) (hN.avoids_center ⟨m.1 + 1, by omega⟩))
        (C ⟨m.1 + 1, by omega⟩)).verts)
    (hL_loc : ∀ m : Fin 15, ∀ v ∈ DetL m, v ∈ (D.pO ⟨sk + 15 - m.1, by omega⟩).verts ∨
      ∃ (t : ℕ) (ht : t < ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩)).length),
        ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩))[t]'ht = v ∧
        ((D.cLo ⟨m.1 + 1, by omega⟩ ⟨sk + 15 - m.1, by omega⟩ ≤ t ∧ t ≤ cc_maxNodeIdx_X hS hCyl (by omega) hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 16, by omega⟩) ∨
         (D.cLo ⟨m.1 + 1, by omega⟩ ⟨w + (sk + 15 - m.1), by omega⟩ ≤ t ∧ t ≤ cc_maxNodeIdx_Y hS hCyl (by omega) hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 16, by omega⟩)))
    (hR_loc : ∀ m : Fin 15, ∀ v ∈ DetR m, v ∈ (D.pO ⟨sk + 20 + w' + 3 + m.1, by omega⟩).verts ∨
      ∃ (t : ℕ) (ht : t < ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩)).length),
        ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩))[t]'ht = v ∧
        ((cc_minNodeIdx_X hS hCyl (by omega) hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩ ≤ t ∧ t ≤ D.cHi ⟨m.1 + 1, by omega⟩ ⟨sk + 20 + w' + 3 + m.1, by omega⟩) ∨
         (cc_minNodeIdx_Y hS hCyl (by omega) hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩ ≤ t ∧ t ≤ D.cHi ⟨m.1 + 1, by omega⟩ ⟨w + (sk + 20 + w' + 3 + m.1), by omega⟩))) :
    (∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ v ∈ DetL m₁, v ∉ DetL m₂) ∧
    (∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ v ∈ DetR m₁, v ∉ DetR m₂) ∧
    (∀ m₁ m₂ : Fin 15, ∀ v ∈ DetL m₁, v ∉ DetR m₂) := by
  have hw2 : 2 ≤ w := by omega
  let colCutL : Fin w := ⟨sk + 16, by omega⟩
  let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
  let ringOf (m : Fin 15) : Fin s := ⟨m.1 + 1, by omega⟩
  let colL (m : Fin 15) : Fin w := ⟨sk + 15 - m.1, by omega⟩
  let colR (m : Fin 15) : Fin w := ⟨sk + 20 + w' + 3 + m.1, by omega⟩
  have hLL_lt : ∀ a b : Fin 15, a.1 < b.1 → ∀ v ∈ DetL a, v ∉ DetL b := by
    intro a b hab v hva hvb
    rcases hL_loc b v hvb with hvPb | ⟨t, ht, rfl, _⟩
    · rcases hL_loc a v hva with hvPa | ⟨t, ht, rfl, htr⟩
      · exact Set.disjoint_left.mp (D.hpO_disj (colL a) (colL b) (fun h => by have := congrArg Fin.val h; dsimp only [colL] at this; omega)) hvPa hvPb
      · have huL_sp := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D (ringOf a) colCutL
        have h1 := cc_c_lt D (ringOf a) (i := (colL b).1) (j := (colL a).1) (by dsimp only [colL]; omega) (by omega)
        have h2 := cc_c_lt D (ringOf a) (i := (colL b).1) (j := w + (colL a).1) (by dsimp only [colL]; omega) (by omega)
        have h3 := lt_of_le_of_lt huL_sp.2.1 (cc_c_lt D (ringOf a) (i := colCutL.1) (j := w + (colL b).1) (by dsimp only [colCutL, colL]; omega) (by omega))
        have h4 := cc_c_lt D (ringOf a) (i := w + (colL b).1) (j := w + (colL a).1) (by dsimp only [colL]; omega) (by omega)
        exact cc_disj_ivl_2x2 (cc_ring_col_idx_eq D (ringOf a) (colL b) ht hvPb) htr
          (Or.inl h1) (Or.inl h2) (Or.inr h3) (Or.inl h4)
    · exact hCI_disj_C (show ringOf a < ringOf b from Fin.mk_lt_mk.mpr (by omega)) _ (hL_CI a _ hva)
        ((D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht)))
  have hRR_lt : ∀ a b : Fin 15, a.1 < b.1 → ∀ v ∈ DetR a, v ∉ DetR b := by
    intro a b hab v hva hvb
    rcases hR_loc b v hvb with hvPb | ⟨t, ht, rfl, _⟩
    · rcases hR_loc a v hva with hvPa | ⟨t, ht, rfl, htr⟩
      · exact Set.disjoint_left.mp (D.hpO_disj (colR a) (colR b) (fun h => by have := congrArg Fin.val h; dsimp only [colR] at this; omega)) hvPa hvPb
      · have hvR_sp := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D (ringOf a) colCutR
        have h1 := cc_c_lt D (ringOf a) (i := (colR a).1) (j := (colR b).1) (by dsimp only [colR]; omega) (by omega)
        have h2 := lt_of_lt_of_le (cc_c_lt D (ringOf a) (i := (colR b).1) (j := w + colCutR.1) (by have := (colR b).2; omega) (by omega)) hvR_sp.1
        have h3 := cc_c_lt D (ringOf a) (i := (colR a).1) (j := w + (colR b).1) (by have := (colR a).2; omega) (by omega)
        have h4 := cc_c_lt D (ringOf a) (i := w + (colR a).1) (j := w + (colR b).1) (by dsimp only [colR]; omega) (by omega)
        exact cc_disj_ivl_2x2 (cc_ring_col_idx_eq D (ringOf a) (colR b) ht hvPb) htr
          (Or.inr h1) (Or.inl h2) (Or.inr h3) (Or.inr h4)
    · exact hCI_disj_C (show ringOf a < ringOf b from Fin.mk_lt_mk.mpr (by omega)) _ (hR_CI a _ hva)
        ((D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht)))
  refine ⟨fun m₁ m₂ hne v h1 h2 => (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h => hLL_lt _ _ h v h1 h2) (fun h => hLL_lt _ _ h v h2 h1),
    fun m₁ m₂ hne v h1 h2 => (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h => hRR_lt _ _ h v h1 h2) (fun h => hRR_lt _ _ h v h2 h1), ?_⟩
  intro m₁ m₂ v h1 h2
  rcases hL_loc m₁ v h1 with hvPL | ⟨t1, ht1, rfl, hr1⟩
  · rcases hR_loc m₂ v h2 with hvPR | ⟨t2, ht2, rfl, hr2⟩
    · exact Set.disjoint_left.mp (D.hpO_disj (colL m₁) (colR m₂) (fun h => by have := congrArg Fin.val h; dsimp only [colL, colR] at this; omega)) hvPL hvPR
    · have huR_sp := cc_minNodeIdx_X_spec hS hCyl hw2 hP D (ringOf m₂) colCutR
      have hvR_sp := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D (ringOf m₂) colCutR
      have h1' := lt_of_lt_of_le (cc_c_lt D (ringOf m₂) (i := (colL m₁).1) (j := colCutR.1) (by dsimp only [colL, colCutR]; omega) (by omega)) huR_sp.1
      have h2' := lt_of_lt_of_le (cc_c_lt D (ringOf m₂) (i := (colL m₁).1) (j := w + colCutR.1) (by dsimp only [colL, colCutR]; omega) (by omega)) hvR_sp.1
      have h3' := cc_c_lt D (ringOf m₂) (i := (colR m₂).1) (j := w + (colL m₁).1) (by have := (colR m₂).2; omega) (by omega)
      have h4' := lt_of_lt_of_le (cc_c_lt D (ringOf m₂) (i := w + (colL m₁).1) (j := w + colCutR.1) (by dsimp only [colL, colCutR]; omega) (by omega)) hvR_sp.1
      exact cc_disj_ivl_2x2 (cc_ring_col_idx_eq D (ringOf m₂) (colL m₁) ht2 hvPL) hr2
        (Or.inl h1') (Or.inl h2') (Or.inr h3') (Or.inl h4')
  · rcases hR_loc m₂ _ h2 with hvPR | ⟨t2, ht2, heq2, hr2⟩
    · have huL_sp := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D (ringOf m₁) colCutL
      have hvL_sp := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D (ringOf m₁) colCutL
      have h1' := lt_of_le_of_lt huL_sp.2.1 (cc_c_lt D (ringOf m₁) (i := colCutL.1) (j := (colR m₂).1) (by dsimp only [colCutL, colR]; omega) (by omega))
      have h2' := cc_c_lt D (ringOf m₁) (i := (colR m₂).1) (j := w + (colL m₁).1) (by have := (colR m₂).2; omega) (by omega)
      have h3' := lt_of_le_of_lt huL_sp.2.1 (cc_c_lt D (ringOf m₁) (i := colCutL.1) (j := w + (colR m₂).1) (by dsimp only [colCutL, colR]; omega) (by omega))
      have h4' := lt_of_le_of_lt hvL_sp.2.1 (cc_c_lt D (ringOf m₁) (i := w + colCutL.1) (j := w + (colR m₂).1) (by dsimp only [colCutL, colR]; omega) (by omega))
      exact cc_disj_ivl_2x2 (cc_ring_col_idx_eq D (ringOf m₁) (colR m₂) ht1 hvPR) hr1
        (Or.inr h1') (Or.inl h2') (Or.inr h3') (Or.inr h4')
    · have hm_eq : m₁ = m₂ := by
        by_contra hne
        have hc1 := (D.hringCyc_verts (ringOf m₁) _).mp (List.mem_rotate.mp (List.getElem_mem ht1))
        have hc2 := heq2 ▸ (D.hringCyc_verts (ringOf m₂) _).mp (List.mem_rotate.mp (List.getElem_mem ht2))
        exact Set.disjoint_left.mp (hN.disjoint (ringOf m₁) (ringOf m₂) (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only [ringOf] at this; omega)))) hc1 hc2
      subst hm_eq
      have hnd : ((D.ringCyc (ringOf m₁)).verts.rotate (D.rot (ringOf m₁))).Nodup :=
        List.nodup_rotate.mpr (D.hringCyc_isCycle (ringOf m₁)).2.2.1
      have hteq : t2 = t1 := (hnd.getElem_inj_iff).mp heq2
      have huL_sp := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D (ringOf m₁) colCutL
      have hvL_sp := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D (ringOf m₁) colCutL
      have huR_sp := cc_minNodeIdx_X_spec hS hCyl hw2 hP D (ringOf m₁) colCutR
      have hvR_sp := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D (ringOf m₁) colCutR
      have h1' := lt_of_le_of_lt huL_sp.2.1 (lt_of_lt_of_le (cc_c_lt D (ringOf m₁) (i := colCutL.1) (j := colCutR.1) (by dsimp only [colCutL, colCutR]; omega) (by omega)) huR_sp.1)
      have h2' := lt_of_le_of_lt huL_sp.2.1 (lt_of_lt_of_le (cc_c_lt D (ringOf m₁) (i := colCutL.1) (j := w + colCutR.1) (by dsimp only [colCutL, colCutR]; omega) (by omega)) hvR_sp.1)
      have h3' := cc_c_lt D (ringOf m₁) (i := (colR m₁).1) (j := w + (colL m₁).1) (by have := (colR m₁).2; omega) (by omega)
      have h4' := lt_of_le_of_lt hvL_sp.2.1 (lt_of_lt_of_le (cc_c_lt D (ringOf m₁) (i := w + colCutL.1) (j := w + colCutR.1) (by dsimp only [colCutL, colCutR]; omega) (by omega)) hvR_sp.1)
      exact cc_disj_ivl_2x2 hr1 (hteq ▸ hr2) (Or.inl h1') (Or.inl h2') (Or.inr h3') (Or.inl h4')

/-- **30-detour package for crosscap Case 2:**
Constructs 30 pairwise vertex-disjoint simple paths `DetL m : uL_nd (m+1) ↔ vL_nd (m+1)` and
`DetR m : uR_nd (m+1) ↔ vR_nd (m+1)` (`m : Fin 15`) inside `CI_{m+1}` using columns
`colL m = sk + 15 - m` (`sk + 1 .. sk + 15`) and `colR m = sk + 20 + w' + 3 + m`
(`sk + w' + 23 .. sk + w' + 37`), whose interiors completely avoid `stripSubgraph SZ Q XQ YQ`,
all 5 radial paths `radCol 0..4`, and all retained cycle arcs `ArcX r` (`[uL_idx r .. uR_idx r]`)
and `ArcY r` (`[vL_idx r .. vR_idx r]`) for `r = 1..16`. -/
public lemma cc_nonFlat_detour_package {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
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
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)) :
    let hw2 : 2 ≤ w := by omega
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    let colCutL : Fin w := ⟨sk + 16, by omega⟩
    let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
    let SZ := deleteVertsSociety S Z
    let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let radCol : Fin 5 → Fin w := fun i => match i.1 with
      | 0 => ⟨sk + 17, by omega⟩ | 1 => ⟨sk + 18, by omega⟩ | 2 => ⟨sk + 19, by omega⟩
      | 3 => ⟨sk + 20 + w', by omega⟩ | _ => ⟨sk + 20 + w' + 1, by omega⟩
    let ringOf (m : Fin 15) : Fin s := ⟨m.1 + 1, by omega⟩
    let colL (m : Fin 15) : Fin w := ⟨sk + 15 - m.1, by omega⟩
    let colR (m : Fin 15) : Fin w := ⟨sk + 20 + w' + 3 + m.1, by omega⟩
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
    (∀ (r : Fin s), r.1 ≤ 15 →
      (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts ⊆ CI15.verts) ∧
    (∀ {r₁ r₂ : Fin s}, r₁ < r₂ →
      ∀ v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₁) (hN.avoids_center r₁)) (C r₁)).verts,
      v ∉ (C r₂).verts) ∧
    ∃ (DetL DetR : Fin 15 → List ℕ),
      (∀ m : Fin 15,
        let r := ringOf m
        let col := colL m
        let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
        IsSimplePath S.graph.adj (DetL m) ∧ (DetL m).head? = some (uL m) ∧ (DetL m).getLast? = some (vL m) ∧
        (∀ v ∈ DetL m, v ∈ CIr.verts ∧ v < S.graph.n) ∧
        (∀ v ∈ DetL m, v ∈ (D.pO col).verts ∨
          ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
            ((D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL) ∨
             (D.cLo r ⟨w + col.1, by omega⟩ ≤ t ∧ t ≤ cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL))) ∧
        (∀ v ∈ pathInner (DetL m), v ∉ (stripSubgraph SZ Q XQ YQ).verts ∧
          (∀ i : Fin 5, v ∉ (D.pO (radCol i)).verts) ∧
          (∀ (r' : Fin s) (_hr' : 0 < r'.1) (t : ℕ) (ht : t < ((D.ringCyc r').verts.rotate (D.rot r')).length),
            ((D.ringCyc r').verts.rotate (D.rot r'))[t]'ht = v →
            ¬ (cc_maxNodeIdx_X hS hCyl hw2 hP D r' colCutL ≤ t ∧ t ≤ cc_minNodeIdx_X hS hCyl hw2 hP D r' colCutR) ∧
            ¬ (cc_maxNodeIdx_Y hS hCyl hw2 hP D r' colCutL ≤ t ∧ t ≤ cc_minNodeIdx_Y hS hCyl hw2 hP D r' colCutR)))) ∧
      (∀ m : Fin 15,
        let r := ringOf m
        let col := colR m
        let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
        IsSimplePath S.graph.adj (DetR m) ∧ (DetR m).head? = some (uR m) ∧ (DetR m).getLast? = some (vR m) ∧
        (∀ v ∈ DetR m, v ∈ CIr.verts ∧ v < S.graph.n) ∧
        (∀ v ∈ DetR m, v ∈ (D.pO col).verts ∨
          ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
            ((cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩) ∨
             (cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR ≤ t ∧ t ≤ D.cHi r ⟨w + col.1, by omega⟩))) ∧
        (∀ v ∈ pathInner (DetR m), v ∉ (stripSubgraph SZ Q XQ YQ).verts ∧
          (∀ i : Fin 5, v ∉ (D.pO (radCol i)).verts) ∧
          (∀ (r' : Fin s) (_hr' : 0 < r'.1) (t : ℕ) (ht : t < ((D.ringCyc r').verts.rotate (D.rot r')).length),
            ((D.ringCyc r').verts.rotate (D.rot r'))[t]'ht = v →
            ¬ (cc_maxNodeIdx_X hS hCyl hw2 hP D r' colCutL ≤ t ∧ t ≤ cc_minNodeIdx_X hS hCyl hw2 hP D r' colCutR) ∧
            ¬ (cc_maxNodeIdx_Y hS hCyl hw2 hP D r' colCutL ≤ t ∧ t ≤ cc_minNodeIdx_Y hS hCyl hw2 hP D r' colCutR)))) ∧
      (∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ v ∈ DetL m₁, v ∉ DetL m₂) ∧
      (∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ v ∈ DetR m₁, v ∉ DetR m₂) ∧
      (∀ m₁ m₂ : Fin 15, ∀ v ∈ DetL m₁, v ∉ DetR m₂) := by
  classical
  intro hw2 r15 CI15 colCutL colCutR SZ XQ YQ radCol ringOf colL colR uL vL uR vR
  obtain ⟨hpO_out_strip, hArc_out_strip⟩ :=
    cc_nonFlat_outside_strip hS hCyl hs17 hP D hZ_CI0 hpO_noZ hw' hsk_hi hclean hQ_len hQ_props hQ_cc hIso
  obtain ⟨hCI_sub_CI15, hCI_disj_C⟩ := cc_detour_CI_facts (hN := hN) (hs := hs) hCyl hs17 (arcChoice := arcChoice)
  have hbuild_L := build_cc_nonFlat_detourL hS hCyl hs17 hP D hsk_hi hclean hpO_out_strip hArc_out_strip
  have hbuild_R := build_cc_nonFlat_detourR hS hCyl hs17 hP D hw' hsk_hi hclean hpO_out_strip hArc_out_strip
  let DetL : Fin 15 → List ℕ := fun m => (hbuild_L m).choose
  let DetR : Fin 15 → List ℕ := fun m => (hbuild_R m).choose
  obtain ⟨hLL, hRR, hLR⟩ := cc_nonFlat_detours_disjoint hS hCyl hs17 hP D hsk_hi hCI_disj_C
    (fun m v hv => ((hbuild_L m).choose_spec.2.2.2.1 v hv).1)
    (fun m v hv => ((hbuild_R m).choose_spec.2.2.2.1 v hv).1)
    (fun m => (hbuild_L m).choose_spec.2.2.2.2.1)
    (fun m => (hbuild_R m).choose_spec.2.2.2.2.1)
  exact ⟨hCI_sub_CI15, hCI_disj_C, DetL, DetR,
    fun m => (hbuild_L m).choose_spec, fun m => (hbuild_R m).choose_spec, hLL, hRR, hLR⟩

end OpenArcsAndDetours

end Wall

end MinorDecomp
