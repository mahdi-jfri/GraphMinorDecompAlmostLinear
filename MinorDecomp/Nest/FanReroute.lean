module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Nest.PathOps
public import MinorDecomp.Bridge.Menger
public import MinorDecomp.Crooked.CyclicOrder
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Fan tail rerouting, backwards status selection, and Menger bridge for Lemma 10.2

This file formalizes the graph-theoretic core of the branch bound in **Lemma 10.2** ("Fill a disk
with few disjoint crossing pairs", `\label{lem:classify-disk}`, Section 10)
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

1. **Tail rerouting (`fan_reroute_rails_bound`):**
   Keeping the `k` tail starts of one fan fixed and minimizing the total number of off-path edges
   in its `k` disjoint tails (using their union with all later paths, allowing old red targets and
   later paths' red ends as targets) yields `k` disjoint simple tails in that union touched by at
   most `k` later paths.
2. **Backwards status selection (`backwards_status_selection`):**
   Given `k = 2B - 1` fans (`B ≥ 2`) where every target of fan `i` has label `> i`, visiting fans
   backwards from `∞` selects `B` fans of one status each having at least `B` targets of the
   opposite status.
3. **Menger `B`-path extraction (`fan_menger_paths`):**
   Given `B` pairwise vertex-disjoint connected source sets `A_j` containing blue society vertices
   `b_j` and, for each `j`, `B` pairwise vertex-disjoint tails outside `⋃ A` attached to `A_j` by
   original edges and ending in `redSet`, Menger's theorem
   (`Graph.exists_disjointPathsIn_of_separatorIn`) yields `B` pairwise vertex-disjoint simple paths
   from `{b_j}` to `redSet` using only edges in the source sets, the tails, and the attachment
   edges.
4. **Greedy distinct path selection (`choose_distinct_from_finsets`):**
   If each of `B` indices has at least `B` available elements, one can choose `B` pairwise
   distinct elements, one per index.
-/

namespace MinorDecomp

public section

/-! ## 1. Path concatenation helpers (`Path.append` is in `PathOps.lean`) -/

private lemma path_first_eq_getElem {P : Path} (h : 0 < P.verts.length) :
    P.first = P.verts[0]'h := by
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h) with ⟨x, xs, hvs⟩
  simp [Path.first, hvs]

private lemma path_last_eq_getElem {P : Path} (h : 0 < P.verts.length) :
    P.last = P.verts[P.verts.length - 1]'(by omega) := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have hlt : P.verts.length - 1 < P.verts.length := by omega
  rw [List.getElem?_eq_getElem hlt]
  rfl

private lemma path_concat_isPathIn {G : Graph} {V E : Set ℕ} {P₁ P₂ : Path}
    (h1 : P₁.IsPathIn G V E) (h2 : P₂.IsPathIn G V E)
    (hjoin : P₁.last = P₂.first)
    (hdisj : ∀ v ∈ P₁.verts, v ∉ P₂.verts.tail) :
    (P₁.append P₂).IsPathIn G V E := by
  have h1pos : 0 < P₁.verts.length := List.length_pos_iff.mpr h1.1
  have h2pos : 0 < P₂.verts.length := List.length_pos_iff.mpr h2.1
  have hlen_tail : P₂.verts.tail.length = P₂.verts.length - 1 := List.length_tail
  have hne : (P₁.append P₂).verts ≠ [] := by
    simp [Path.append, h1.1]
  have hnd : (P₁.append P₂).verts.Nodup := by
    unfold Path.append
    rw [List.nodup_append]
    refine ⟨h1.2.1, h2.2.1.sublist (List.tail_sublist _), fun a ha b hb hab => ?_⟩
    exact hdisj a ha (hab ▸ hb)
  have hlen : (P₁.append P₂).edges.length + 1 = (P₁.append P₂).verts.length := by
    simp only [Path.append, List.length_append, hlen_tail]
    have := h1.2.2.1; have := h2.2.2.1; omega
  have hvV : ∀ v ∈ (P₁.append P₂).verts, v ∈ V := by
    intro v hv
    simp only [Path.append, List.mem_append] at hv
    rcases hv with hv | hv
    · exact h1.2.2.2.1 v hv
    · exact h2.2.2.2.1 v (List.mem_of_mem_tail hv)
  refine ⟨hne, hnd, hlen, hvV, fun ⟨i, hi⟩ => ?_⟩
  have hlen1 := h1.2.2.1
  have hlen2 := h2.2.2.1
  by_cases hi1 : i < P₁.edges.length
  · obtain ⟨hm, heE, hJ⟩ := h1.2.2.2.2 ⟨i, hi1⟩
    simp only [Path.append, Fin.getElem_fin, List.getElem_append_left hi1]
    refine ⟨hm, heE, ?_⟩
    have hd1 : (P₁.verts ++ P₂.verts.tail).getD i 0 = P₁.verts.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
          List.getD_eq_getElem _ _ (by omega)]
    have hd2 : (P₁.verts ++ P₂.verts.tail).getD (i + 1) 0 = P₁.verts.getD (i + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
          List.getD_eq_getElem _ _ (by omega)]
    rw [hd1, hd2]
    exact hJ
  · have hi2 : i - P₁.edges.length < P₂.edges.length := by
      simp only [Path.append, List.length_append] at hi; omega
    obtain ⟨hm, heE, hJ⟩ := h2.2.2.2.2 ⟨i - P₁.edges.length, hi2⟩
    simp only [Path.append, Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hi1)]
    refine ⟨hm, heE, ?_⟩
    have hd1 : (P₁.verts ++ P₂.verts.tail).getD i 0 = P₂.verts.getD (i - P₁.edges.length) 0 := by
      by_cases heq : i = P₁.edges.length
      · subst heq
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
            Nat.sub_self, List.getD_eq_getElem _ _ h2pos]
        have hlast := path_last_eq_getElem h1pos
        have hfirst := path_first_eq_getElem h2pos
        have hi_eq : P₁.edges.length = P₁.verts.length - 1 := by omega
        calc P₁.verts[P₁.edges.length]'(by omega)
            = P₁.verts[P₁.verts.length - 1]'(by omega) := by congr 1
          _ = P₁.last := hlast.symm
          _ = P₂.first := hjoin
          _ = P₂.verts[0]'h2pos := hfirst
      · rw [List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_right (by omega),
            List.getD_eq_getElem _ _ (by omega),
            List.getElem_tail]
        congr 1; omega
    have hd2 : (P₁.verts ++ P₂.verts.tail).getD (i + 1) 0 = P₂.verts.getD (i - P₁.edges.length + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_right (by omega),
          List.getD_eq_getElem _ _ (by omega),
          List.getElem_tail]
      congr 1; omega
    rw [hd1, hd2]
    exact hJ

private lemma path_concat_first {P₁ P₂ : Path} (h1 : P₁.verts ≠ []) :
    (P₁.append P₂).first = P₁.first := by
  cases hv : P₁.verts with
  | nil => exact (h1 hv).elim
  | cons x xs => simp [Path.append, Path.first, hv]

private lemma path_concat_last {P₁ P₂ : Path} (h2 : P₂.verts ≠ [])
    (hjoin : P₁.last = P₂.first) :
    (P₁.append P₂).last = P₂.last := by
  cases hv2 : P₂.verts with
  | nil => exact (h2 hv2).elim
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [Path.append, hv2, List.tail_cons, List.append_nil]
      simpa [Path.first, Path.last, hv2] using hjoin
    | cons y ys =>
      simp only [Path.append, hv2, List.tail_cons, Path.last]
      rw [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys),
          List.getLastD_eq_getLast?]
      simp

/-! ## 2. Tail rerouting bound (Lemma 10.2) -/

/-- **Tail rerouting (Lemma 10.2):**
Given `k` pairwise vertex-disjoint tails `tails` starting at `starts` and ending in `oldTargets`,
and `L` pairwise vertex-disjoint later paths `laterRails` whose red ends `(laterRails r).last` are
their only vertices in `oldTargets ∪ range (fun r => (laterRails r).last)`, there exist `k`
pairwise vertex-disjoint simple paths `tails'` inside `(⋃ tails) ∪ (⋃ laterRails)` with the same
starts `starts`, ending in `oldTargets ∪ range (fun r => (laterRails r).last)`, such that:
1. every later path meeting `⋃ tails'` has its red end used as the end of some `tails' t`, and
2. at most `k` later paths meet `⋃ tails'`. -/
theorem fan_reroute_rails_bound {G : Graph} {k L : ℕ}
    (starts : Fin k → ℕ) (oldTargets : Set ℕ)
    (tails : Fin k → Path) (laterRails : Fin L → Path)
    (htails_path : ∀ t : Fin k, (tails t).IsPathIn G {v | v < G.n} {e | e < G.m})
    (htails_start : ∀ t : Fin k, (tails t).first = starts t)
    (htails_end : ∀ t : Fin k, (tails t).last ∈ oldTargets)
    (htails_disj : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ →
      Disjoint {v | v ∈ (tails t₁).verts} {v | v ∈ (tails t₂).verts})
    (hrails_path : ∀ r : Fin L, (laterRails r).IsPathIn G {v | v < G.n} {e | e < G.m})
    (hrails_disj : ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ →
      Disjoint {v | v ∈ (laterRails r₁).verts} {v | v ∈ (laterRails r₂).verts})
    (hrail_targets : ∀ r : Fin L, ∀ w ∈ oldTargets ∪ Set.range (fun r' : Fin L => (laterRails r').last),
      w ∈ (laterRails r).verts → w = (laterRails r).last)
    (htails_targets : ∀ t : Fin k, ∀ w ∈ oldTargets ∪ Set.range (fun r' : Fin L => (laterRails r').last),
      w ∈ (tails t).verts → w = (tails t).last) :
    let H_verts : Set ℕ :=
      {v | (∃ t : Fin k, v ∈ (tails t).verts) ∨ (∃ r : Fin L, v ∈ (laterRails r).verts)}
    let H_edges : Set ℕ :=
      {e | (∃ t : Fin k, e ∈ (tails t).edges) ∨ (∃ r : Fin L, e ∈ (laterRails r).edges)}
    let allTargets : Set ℕ := oldTargets ∪ Set.range (fun r : Fin L => (laterRails r).last)
    ∃ tails' : Fin k → Path,
      (∀ t : Fin k, (tails' t).IsPathIn G H_verts H_edges) ∧
      (∀ t : Fin k, (tails' t).first = starts t) ∧
      (∀ t : Fin k, (tails' t).last ∈ allTargets) ∧
      (∀ t₁ t₂ : Fin k, t₁ ≠ t₂ →
        Disjoint {v | v ∈ (tails' t₁).verts} {v | v ∈ (tails' t₂).verts}) ∧
      (∀ t : Fin k, ∀ w ∈ allTargets, w ∈ (tails' t).verts → w = (tails' t).last) ∧
      (∀ r : Fin L, (∃ t : Fin k, ∃ v ∈ (tails' t).verts, v ∈ (laterRails r).verts) →
        ∃ t : Fin k, (tails' t).last = (laterRails r).last) ∧
      (Finset.univ.filter fun r : Fin L =>
        ∃ t : Fin k, ∃ v ∈ (tails' t).verts, v ∈ (laterRails r).verts).card ≤ k := by
  classical
  intro H_verts H_edges allTargets
  let railEdges : Set ℕ := {e | ∃ r : Fin L, e ∈ (laterRails r).edges}
  let Feasible : (Fin k → Path) → Prop := fun T' =>
    (∀ t : Fin k, (T' t).IsPathIn G H_verts H_edges) ∧
    (∀ t : Fin k, (T' t).first = starts t) ∧
    (∀ t : Fin k, (T' t).last ∈ allTargets) ∧
    (∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → Disjoint {v | v ∈ (T' t₁).verts} {v | v ∈ (T' t₂).verts}) ∧
    (∀ t : Fin k, ∀ w ∈ allTargets, w ∈ (T' t).verts → w = (T' t).last)
  let offCount (P : Path) : ℕ := (P.edges.filter fun e => decide (e ∉ railEdges)).length
  let totalOff (T' : Fin k → Path) : ℕ := ∑ t : Fin k, offCount (T' t)
  have hfeas_orig : Feasible tails := by
    refine ⟨fun t => ?_, htails_start, fun t => Or.inl (htails_end t), htails_disj, htails_targets⟩
    have hp := htails_path t
    exact ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => Or.inl ⟨t, hv⟩, fun i =>
      let ⟨hm, _, hJ⟩ := hp.2.2.2.2 i
      ⟨hm, Or.inl ⟨t, List.getElem_mem i.2⟩, hJ⟩⟩
  let S_vals : Set ℕ := {n | ∃ T', Feasible T' ∧ totalOff T' = n}
  have hS_ne : S_vals.Nonempty := ⟨totalOff tails, tails, hfeas_orig, rfl⟩
  let m_min := WellFounded.min Nat.lt_wfRel.wf S_vals hS_ne
  obtain ⟨T_min, hT_feas, hT_eq⟩ := WellFounded.min_mem Nat.lt_wfRel.wf S_vals hS_ne
  -- Helper: if every edge of a path `Q` lies in `railEdges` and `Q.first ∈ (laterRails r).verts`,
  -- then every vertex of `Q` lies in `(laterRails r).verts`.
  have hstay_rail : ∀ {r : Fin L} {Q : Path}, Q.IsPathIn G H_verts H_edges →
      (∀ e ∈ Q.edges, e ∈ railEdges) → Q.first ∈ (laterRails r).verts →
      ∀ v ∈ Q.verts, v ∈ (laterRails r).verts := by
    intro r Q hQ hall hfirst
    have hidx : ∀ i (hi : i < Q.verts.length), Q.verts[i]'hi ∈ (laterRails r).verts := by
      intro i
      induction i with
      | zero =>
        intro hi
        rwa [← path_first_eq_getElem hi]
      | succ i ih =>
        intro hi
        have hi0 : i < Q.verts.length := by omega
        have hprev := ih hi0
        have he_lt : i < Q.edges.length := by have := hQ.2.2.1; omega
        have he_mem : Q.edges[i]'he_lt ∈ railEdges := hall _ (List.getElem_mem he_lt)
        obtain ⟨r', hr'⟩ := he_mem
        -- Both endpoints of `Q.edges[i]` lie in `(laterRails r').verts`.
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hr'
        have hPr' := hrails_path r'
        obtain ⟨hm_r', _, hJ_r'⟩ := hPr'.2.2.2.2 ⟨j, hj⟩
        obtain ⟨hm_Q, _, hJ_Q⟩ := hQ.2.2.2.2 ⟨i, he_lt⟩
        simp only [Fin.getElem_fin] at hJ_r' hJ_Q
        have hedge_eq : G.edge ⟨Q.edges[i]'he_lt, hm_Q⟩ = G.edge ⟨(laterRails r').edges[j]'hj, hm_r'⟩ := by
          congr 1; exact Fin.ext hj_eq.symm
        rw [hedge_eq] at hJ_Q
        rw [List.getD_eq_getElem _ _ hi0, List.getD_eq_getElem _ _ hi] at hJ_Q
        have hELr' := hPr'.2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : j < (laterRails r').verts.length),
            List.getD_eq_getElem _ _ (by omega : j + 1 < (laterRails r').verts.length)] at hJ_r'
        have hv1_r' : Q.verts[i]'hi0 ∈ (laterRails r').verts := by
          rcases hJ_Q with ⟨ha, _⟩ | ⟨_, ha⟩ <;> rcases hJ_r' with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · exact (ha.symm.trans b1) ▸ List.getElem_mem _
          · exact (ha.symm.trans b1) ▸ List.getElem_mem _
          · exact (ha.symm.trans b2) ▸ List.getElem_mem _
          · exact (ha.symm.trans b2) ▸ List.getElem_mem _
        have hv2_r' : Q.verts[i + 1]'hi ∈ (laterRails r').verts := by
          rcases hJ_Q with ⟨_, ha⟩ | ⟨ha, _⟩ <;> rcases hJ_r' with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · exact (ha.symm.trans b2) ▸ List.getElem_mem _
          · exact (ha.symm.trans b2) ▸ List.getElem_mem _
          · exact (ha.symm.trans b1) ▸ List.getElem_mem _
          · exact (ha.symm.trans b1) ▸ List.getElem_mem _
        have hrr' : r = r' := by
          by_contra hne
          exact Set.disjoint_left.mp (hrails_disj r r' hne) hprev hv1_r'
        exact hrr' ▸ hv2_r'
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hidx i hi
  -- Core optimality property: every touched later path has its red end used!
  have hused : ∀ r : Fin L, (∃ t : Fin k, ∃ v ∈ (T_min t).verts, v ∈ (laterRails r).verts) →
      ∃ t : Fin k, (T_min t).last = (laterRails r).last := by
    intro r ⟨t_hit, v_hit, hv_T, hv_R⟩
    by_contra hunused
    push Not at hunused
    have hRr := hrails_path r
    have hn_pos : 0 < (laterRails r).verts.length := List.length_pos_iff.mpr hRr.1
    set n := (laterRails r).verts.length
    have hex_d : ∃ d : ℕ, d < n ∧ ∃ t : Fin k, (laterRails r).verts[n - 1 - d]'(by omega) ∈ (T_min t).verts := by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv_R
      refine ⟨n - 1 - idx, by omega, t_hit, ?_⟩
      have hidx_eq : n - 1 - (n - 1 - idx) = idx := by omega
      simpa [hidx_eq] using hv_T
    let d := Nat.find hex_d
    have hd_spec := Nat.find_spec hex_d
    have hd_lt : d < n := hd_spec.1
    obtain ⟨t₀, ht₀_mem⟩ := hd_spec.2
    have hd_min : ∀ d' < d, ∀ t : Fin k,
        (laterRails r).verts[n - 1 - d']'(by omega) ∉ (T_min t).verts := by
      intro d' hd' t hmem
      exact Nat.find_min hex_d hd' ⟨by omega, t, hmem⟩
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := List.mem_iff_getElem.mp ht₀_mem
    have hPt0 := hT_feas.1 t₀
    have hPt0_pos : 0 < (T_min t₀).verts.length := List.length_pos_iff.mpr hPt0.1
    let P_pref := (T_min t₀).subpath 0 p₀
    let P_suff_old := (T_min t₀).subpath p₀ ((T_min t₀).verts.length - 1)
    let P_rail := (laterRails r).subpath (n - 1 - d) (n - 1)
    have hP_pref : P_pref.IsPathIn G H_verts H_edges :=
      Path.subpath_isPathIn hPt0 (lo := 0) (hi := p₀) (by omega) (by omega)
    have hP_suff_old : P_suff_old.IsPathIn G H_verts H_edges :=
      Path.subpath_isPathIn hPt0 (lo := p₀) (hi := (T_min t₀).verts.length - 1) (by omega) (by omega)
    have hRr_H : (laterRails r).IsPathIn G H_verts H_edges :=
      ⟨hRr.1, hRr.2.1, hRr.2.2.1, fun v hv => Or.inr ⟨r, hv⟩, fun i =>
        let ⟨hm, _, hJ⟩ := hRr.2.2.2.2 i
        ⟨hm, Or.inr ⟨r, List.getElem_mem i.2⟩, hJ⟩⟩
    have hP_rail : P_rail.IsPathIn G H_verts H_edges :=
      Path.subpath_isPathIn hRr_H (lo := n - 1 - d) (hi := n - 1) (by omega) (by omega)
    have hjoin : P_pref.last = P_rail.first := by
      rw [Path.subpath_last (P := T_min t₀) (lo := 0) (hi := p₀) (by omega) (by omega),
          Path.subpath_first (P := laterRails r) (lo := n - 1 - d) (hi := n - 1) (by omega) (by omega),
          hp₀_eq]
    -- Every vertex in `P_rail.verts.tail` is strictly closer to the red end, hence misses ALL `T_min t`.
    have hrail_tail_miss : ∀ v ∈ P_rail.verts.tail, ∀ t : Fin k, v ∉ (T_min t).verts := by
      intro v hv t
      have hv_mem : v ∈ P_rail.verts := List.mem_of_mem_tail hv
      obtain ⟨q, hq_lo, hq_hi, hq_lt, rfl⟩ :=
        (Path.mem_subpath_verts_iff (P := laterRails r) (lo := n - 1 - d) (hi := n - 1) (by omega) (by omega) v).mp hv_mem
      have hq_gt : n - 1 - d < q := by
        by_contra hle
        have hq_eq : q = n - 1 - d := by omega
        -- `P_rail.verts` is Nodup and starts with `(laterRails r).verts[n - 1 - d]`.
        have hhead : P_rail.verts.headD 0 = (laterRails r).verts[q]'hq_lt := by
          have := Path.subpath_first (P := laterRails r) (lo := n - 1 - d) (hi := n - 1) (by omega) (by omega)
          simpa [Path.first, hq_eq] using this
        cases hvs : P_rail.verts with
        | nil => exact hP_rail.1 hvs
        | cons x xs =>
          simp only [hvs, List.headD_cons] at hhead
          simp only [hvs, List.tail_cons] at hv
          have hnd := hP_rail.2.1
          rw [hvs, List.nodup_cons] at hnd
          exact hnd.1 (hhead.symm ▸ hv)
      have hd' : n - 1 - q < d := by omega
      have hidx_eq : n - 1 - (n - 1 - q) = q := by omega
      simpa [hidx_eq] using hd_min (n - 1 - q) hd' t
    let P_new := P_pref.append P_rail
    have hP_new_path : P_new.IsPathIn G H_verts H_edges :=
      path_concat_isPathIn hP_pref hP_rail hjoin fun v hv1 hv2 => by
        obtain ⟨q, _, _, hq_lt, rfl⟩ :=
          (Path.mem_subpath_verts_iff (P := T_min t₀) (lo := 0) (hi := p₀) (by omega) (by omega) v).mp hv1
        exact hrail_tail_miss _ hv2 t₀ (List.getElem_mem hq_lt)
    have hP_new_first : P_new.first = starts t₀ := by
      rw [path_concat_first hP_pref.1,
          Path.subpath_first (P := T_min t₀) (lo := 0) (hi := p₀) (by omega) (by omega),
          ← path_first_eq_getElem hPt0_pos, hT_feas.2.1 t₀]
    have hP_new_last : P_new.last = (laterRails r).last := by
      rw [path_concat_last hP_rail.1 hjoin,
          Path.subpath_last (P := laterRails r) (lo := n - 1 - d) (hi := n - 1) (by omega) (by omega),
          ← path_last_eq_getElem hn_pos]
    let T_alt : Fin k → Path := Function.update T_min t₀ P_new
    have hT_alt_feas : Feasible T_alt := by
      refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t₁ t₂ hne => ?_, fun t w hw hwm => ?_⟩
      · by_cases ht : t = t₀
        · subst ht; simpa [T_alt] using hP_new_path
        · simpa [T_alt, ht] using hT_feas.1 t
      · by_cases ht : t = t₀
        · subst ht; simpa [T_alt] using hP_new_first
        · simpa [T_alt, ht] using hT_feas.2.1 t
      · by_cases ht : t = t₀
        · subst ht
          simp only [T_alt, Function.update_self, hP_new_last]
          exact Or.inr ⟨r, rfl⟩
        · simpa [T_alt, ht] using hT_feas.2.2.1 t
      · rw [Set.disjoint_left]
        intro v hv1 hv2
        by_cases h1 : t₁ = t₀
        · subst h1
          have h2 : t₂ ≠ t₁ := hne.symm
          simp only [T_alt, Function.update_self, Function.update_of_ne h2] at hv1 hv2
          simp only [Set.mem_ofPred_eq, P_new, Path.append, List.mem_append] at hv1
          rcases hv1 with hv1 | hv1
          · obtain ⟨q, _, _, hq_lt, rfl⟩ :=
              (Path.mem_subpath_verts_iff (P := T_min t₁) (lo := 0) (hi := p₀) (by omega) (by omega) v).mp hv1
            exact Set.disjoint_left.mp (hT_feas.2.2.2.1 t₁ t₂ hne) (List.getElem_mem hq_lt) hv2
          · exact hrail_tail_miss v hv1 t₂ hv2
        · by_cases h2 : t₂ = t₀
          · subst h2
            simp only [T_alt, Function.update_self, Function.update_of_ne h1] at hv1 hv2
            simp only [Set.mem_ofPred_eq, P_new, Path.append, List.mem_append] at hv2
            rcases hv2 with hv2 | hv2
            · obtain ⟨q, _, _, hq_lt, rfl⟩ :=
                (Path.mem_subpath_verts_iff (P := T_min t₂) (lo := 0) (hi := p₀) (by omega) (by omega) v).mp hv2
              exact Set.disjoint_left.mp (hT_feas.2.2.2.1 t₁ t₂ hne) hv1 (List.getElem_mem hq_lt)
            · exact hrail_tail_miss v hv2 t₁ hv1
          · simp only [T_alt, Function.update_of_ne h1, Function.update_of_ne h2] at hv1 hv2
            exact Set.disjoint_left.mp (hT_feas.2.2.2.1 t₁ t₂ hne) hv1 hv2
      · by_cases ht : t = t₀
        · subst ht
          simp only [T_alt, Function.update_self] at hwm ⊢
          simp only [P_new, Path.append, List.mem_append] at hwm
          rcases hwm with hwm | hwm
          · obtain ⟨q, _, hq_le, hq_lt, rfl⟩ :=
              (Path.mem_subpath_verts_iff (P := T_min t) (lo := 0) (hi := p₀) (by omega) (by omega) w).mp hwm
            have hw_last : (T_min t).verts[q]'hq_lt = (T_min t).last :=
              hT_feas.2.2.2.2 t _ hw (List.getElem_mem hq_lt)
            have hq_end : q = (T_min t).verts.length - 1 :=
              (List.Nodup.getElem_inj_iff hPt0.2.1).mp (hw_last.trans (path_last_eq_getElem hPt0_pos))
            have hp0_end : p₀ = (T_min t).verts.length - 1 := by omega
            have hrail_w : (T_min t).verts[p₀]'hp₀ ∈ (laterRails r).verts :=
              hp₀_eq ▸ List.getElem_mem (by omega)
            have hlast_eq : (T_min t).verts[p₀]'hp₀ = (laterRails r).last :=
              hrail_targets r _ (by convert hw using 1; congr 1; omega) hrail_w
            exact (hunused t ((path_last_eq_getElem hPt0_pos).trans (by convert hlast_eq using 1; congr 1; omega))).elim
          · have hmem_r : w ∈ (laterRails r).verts := by
              have h1 : w ∈ P_rail.verts := List.mem_of_mem_tail hwm
              obtain ⟨q, _, _, hq_lt, rfl⟩ :=
                (Path.mem_subpath_verts_iff (P := laterRails r) (lo := n - 1 - d) (hi := n - 1) (by omega) (by omega) w).mp h1
              exact List.getElem_mem hq_lt
            exact (hrail_targets r w hw hmem_r).trans hP_new_last.symm
        · simp only [T_alt, Function.update_of_ne ht] at hwm ⊢
          exact hT_feas.2.2.2.2 t w hw hwm
    -- Show `offCount P_new < offCount (T_min t₀)`!
    have hP_rail_zero : offCount P_rail = 0 := by
      unfold offCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he
      have he_r : e ∈ (laterRails r).edges := by
        simp only [P_rail, Path.subpath, List.mem_map, List.mem_range] at he
        obtain ⟨d', hd', rfl⟩ := he
        have hELr := hRr.2.2.1
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      simp [railEdges, show ∃ r' : Fin L, e ∈ (laterRails r').edges from ⟨r, he_r⟩]
    have hS_old_pos : 0 < offCount P_suff_old := by
      by_contra h0
      have h0' : offCount P_suff_old = 0 := by omega
      have hall : ∀ e ∈ P_suff_old.edges, e ∈ railEdges := by
        intro e he
        unfold offCount at h0'
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0'
        have := h0' e he
        simpa using this
      have hsf_first : P_suff_old.first ∈ (laterRails r).verts := by
        rw [Path.subpath_first (P := T_min t₀) (lo := p₀) (hi := (T_min t₀).verts.length - 1) (by omega) (by omega),
            hp₀_eq]
        exact List.getElem_mem _
      have hsf_last : P_suff_old.last = (T_min t₀).last := by
        rw [Path.subpath_last (P := T_min t₀) (lo := p₀) (hi := (T_min t₀).verts.length - 1) (by omega) (by omega),
            ← path_last_eq_getElem hPt0_pos]
      have hlast_mem : P_suff_old.last ∈ P_suff_old.verts := by
        rw [path_last_eq_getElem (List.length_pos_iff.mpr hP_suff_old.1)]
        exact List.getElem_mem _
      have hlast_in_r : (T_min t₀).last ∈ (laterRails r).verts :=
        hsf_last ▸ hstay_rail hP_suff_old hall hsf_first _ hlast_mem
      exact hunused t₀ (hrail_targets r _ (hT_feas.2.2.1 t₀) hlast_in_r)
    have hedges_split : (T_min t₀).edges = P_pref.edges ++ P_suff_old.edges := by
      have hEL := hPt0.2.2.1
      apply List.ext_getElem
      · simp [P_pref, P_suff_old, Path.subpath]; omega
      · intro i hi1 hi2
        simp only [P_pref, P_suff_old, Path.subpath]
        by_cases hip : i < p₀
        · rw [List.getElem_append_left (by simp; exact hip), List.getElem_map, List.getElem_range,
              Nat.zero_add, List.getD_eq_getElem _ _ hi1]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ (by omega)]
          congr 1; omega
    have hoff_lt : offCount P_new < offCount (T_min t₀) := by
      have h1 : offCount P_new = offCount P_pref + offCount P_rail := by
        simp [offCount, P_new, Path.append, List.filter_append]
      have h2 : offCount (T_min t₀) = offCount P_pref + offCount P_suff_old := by
        dsimp only [offCount]
        rw [hedges_split, List.filter_append, List.length_append]
      omega
    have htot_lt : totalOff T_alt < totalOff T_min := by
      unfold totalOff
      have h1 := Finset.add_sum_erase Finset.univ (fun t => offCount (T_alt t)) (Finset.mem_univ t₀)
      have h2 := Finset.add_sum_erase Finset.univ (fun t => offCount (T_min t)) (Finset.mem_univ t₀)
      have heq_rest : ∑ t ∈ Finset.univ.erase t₀, offCount (T_alt t) =
          ∑ t ∈ Finset.univ.erase t₀, offCount (T_min t) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
        simp [T_alt, hne]
      have hself : offCount (T_alt t₀) = offCount P_new := by simp [T_alt]
      omega
    exact WellFounded.not_lt_min Nat.lt_wfRel.wf S_vals
      (x := totalOff T_alt) ⟨T_alt, hT_alt_feas, rfl⟩ (hT_eq ▸ htot_lt)
  -- Cardinality bound: at most `k` paths meet `⋃ T_min`.
  refine ⟨T_min, hT_feas.1, hT_feas.2.1, hT_feas.2.2.1, hT_feas.2.2.2.1, hT_feas.2.2.2.2, hused, ?_⟩
  let touched := Finset.univ.filter fun r : Fin L =>
    ∃ t : Fin k, ∃ v ∈ (T_min t).verts, v ∈ (laterRails r).verts
  have hmaps : ∀ r ∈ touched, ∃ t : Fin k, (T_min t).last = (laterRails r).last :=
    fun r hr => hused r (Finset.mem_filter.mp hr).2
  let f : touched → Fin k := fun ⟨r, hr⟩ => (hmaps r hr).choose
  have hfinj : Function.Injective f := by
    rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
    apply Subtype.ext
    by_contra hne
    have h1 : (T_min (f ⟨r₁, hr₁⟩)).last = (laterRails r₁).last := (hmaps r₁ hr₁).choose_spec
    have h2 : (T_min (f ⟨r₂, hr₂⟩)).last = (laterRails r₂).last := (hmaps r₂ hr₂).choose_spec
    rw [heq] at h1
    have hlast_eq : (laterRails r₁).last = (laterRails r₂).last := h1.symm.trans h2
    have hm1 : (laterRails r₁).last ∈ (laterRails r₁).verts := by
      rw [path_last_eq_getElem (List.length_pos_iff.mpr (hrails_path r₁).1)]
      exact List.getElem_mem _
    have hm2 : (laterRails r₂).last ∈ (laterRails r₂).verts := by
      rw [path_last_eq_getElem (List.length_pos_iff.mpr (hrails_path r₂).1)]
      exact List.getElem_mem _
    exact Set.disjoint_left.mp (hrails_disj r₁ r₂ hne) hm1 (hlast_eq ▸ hm2)
  have hcard := Fintype.card_le_of_injective f hfinj
  simpa using hcard

/-! ## 3. Backwards status selection (Lemma 10.2) -/

/-- Recursive backwards status table: `sel` maps every label `l ≥ k` (representing `∞`) to `false`,
and visits `i = k - 1, …, 0` setting `sel i = true` iff at least `B` targets of fan `i` have
unselected (`false`) labels. -/
private noncomputable def backwardsSel {B k : ℕ} (lbl : Fin k → Fin k → ℕ) :
    ℕ → ℕ → Bool
  | 0, _ => false
  | rem + 1, l =>
    if h : l < k then
      if l = k - 1 - rem then
        decide (B ≤ (Finset.univ.filter fun t : Fin k =>
          backwardsSel (B := B) lbl rem (lbl ⟨l, h⟩ t) = false).card)
      else backwardsSel (B := B) lbl rem l
    else false

private lemma backwardsSel_agree_gt {B k : ℕ} (lbl : Fin k → Fin k → ℕ) :
    ∀ (rem : ℕ) (l : ℕ), rem < k → k - rem ≤ l →
      backwardsSel (B := B) lbl rem l =
        backwardsSel (B := B) lbl (rem + 1) l := by
  intro rem l hrem hl
  conv_rhs => unfold backwardsSel
  by_cases hlt : l < k
  · have hne : l ≠ k - 1 - rem := by omega
    simp only [hlt, hne, ↓reduceDIte, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte]
    cases rem with
    | zero => rfl
    | succ r => simp [backwardsSel, hlt]

private lemma backwardsSel_stable {B k : ℕ} (lbl : Fin k → Fin k → ℕ) :
    ∀ (rem₁ rem₂ l : ℕ), rem₁ ≤ rem₂ → rem₂ ≤ k → k - rem₁ ≤ l →
      backwardsSel (B := B) lbl rem₁ l = backwardsSel (B := B) lbl rem₂ l := by
  intro rem₁ rem₂ l hle hle_k hl
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    have hrm : rem₁ ≤ m := hm
    rw [ih (by omega), backwardsSel_agree_gt lbl m l (by omega) (by omega)]

/-- **Backwards status selection (Lemma 10.2):**
For `B ≥ 2` and `k = 2B - 1`, if every target `t : Fin k` of fan `i : Fin k` has label
`lbl i t > i`, then there exist a status function `sel : ℕ → Bool`, a majority status `b : Bool`,
and an injection `chosen : Fin B → Fin k` such that every `chosen j` has status `b` and at least
`B` targets whose labels have the opposite status `!b`. -/
theorem backwards_status_selection {B : ℕ} (hB : 2 ≤ B)
    (lbl : Fin (2 * B - 1) → Fin (2 * B - 1) → ℕ)
    (hgt : ∀ i t : Fin (2 * B - 1), i.1 < lbl i t) :
    ∃ (sel : ℕ → Bool) (b : Bool) (chosen : Fin B → Fin (2 * B - 1)),
      Function.Injective chosen ∧
      (∀ j : Fin B, sel (chosen j).1 = b) ∧
      (∀ j : Fin B,
        B ≤ (Finset.univ.filter fun t : Fin (2 * B - 1) => sel (lbl (chosen j) t) = !b).card) := by
  classical
  let sel : ℕ → Bool := backwardsSel (B := B) lbl (2 * B - 1)
  have hstep : ∀ i : Fin (2 * B - 1),
      sel i.1 = decide (B ≤ (Finset.univ.filter fun t : Fin (2 * B - 1) => sel (lbl i t) = false).card) := by
    intro i
    let rem := (2 * B - 1) - 1 - i.1
    have hrem_le : rem + 1 ≤ 2 * B - 1 := by omega
    have hcur : i.1 = (2 * B - 1) - 1 - rem := by omega
    have h1 : sel i.1 = backwardsSel (B := B) lbl (rem + 1) i.1 :=
      (backwardsSel_stable lbl (rem + 1) (2 * B - 1) i.1 hrem_le le_rfl (by omega)).symm
    rw [h1]
    unfold backwardsSel
    have hilt : i.1 < 2 * B - 1 := i.2
    simp only [hilt, ↓reduceDIte]
    split_ifs
    have hfin_eq : (⟨i.1, hilt⟩ : Fin (2 * B - 1)) = i := Fin.ext rfl
    rw [hfin_eq]
    congr 1
    have hfilt : (Finset.univ.filter fun t : Fin (2 * B - 1) => backwardsSel (B := B) lbl rem (lbl i t) = false) =
        (Finset.univ.filter fun t : Fin (2 * B - 1) => sel (lbl i t) = false) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hgt_t : i.1 < lbl i t := hgt i t
      rw [backwardsSel_stable lbl rem (2 * B - 1) (lbl i t) (by omega) le_rfl (by omega)]
    rw [hfilt]
  have hopp : ∀ i : Fin (2 * B - 1),
      B ≤ (Finset.univ.filter fun t : Fin (2 * B - 1) => sel (lbl i t) = !(sel i.1)).card := by
    intro i
    cases hb : sel i.1
    · have hdec := hstep i
      rw [hb] at hdec
      have hlt : (Finset.univ.filter fun t : Fin (2 * B - 1) => sel (lbl i t) = false).card < B := by
        have := Eq.symm hdec
        rw [decide_eq_false_iff_not] at this
        omega
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * B - 1))))
        (p := fun t : Fin (2 * B - 1) => sel (lbl i t) = false)
      have htrue_eq : (Finset.univ.filter fun t : Fin (2 * B - 1) => ¬ sel (lbl i t) = false) =
          (Finset.univ.filter fun t : Fin (2 * B - 1) => sel (lbl i t) = true) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases sel (lbl i t) <;> simp
      rw [htrue_eq, Finset.card_univ, Fintype.card_fin] at hpart
      simp only [Bool.not_false]
      omega
    · have hdec := hstep i
      rw [hb] at hdec
      have hge : B ≤ (Finset.univ.filter fun t : Fin (2 * B - 1) => sel (lbl i t) = false).card :=
        decide_eq_true_eq.mp hdec.symm
      simpa using hge
  let S_true := Finset.univ.filter fun i : Fin (2 * B - 1) => sel i.1 = true
  let S_false := Finset.univ.filter fun i : Fin (2 * B - 1) => sel i.1 = false
  have hsum : S_true.card + S_false.card = 2 * B - 1 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * B - 1))))
      (p := fun i : Fin (2 * B - 1) => sel i.1 = true)
    have hfeq : (Finset.univ.filter fun i : Fin (2 * B - 1) => ¬ sel i.1 = true) = S_false := by
      ext i; simp only [S_false, Finset.mem_filter, Finset.mem_univ, true_and]; cases sel i.1 <;> simp
    rw [hfeq, Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart
  have hpick : ∃ b : Bool, B ≤ (Finset.univ.filter fun i : Fin (2 * B - 1) => sel i.1 = b).card := by
    by_cases h1 : B ≤ S_true.card
    · exact ⟨true, h1⟩
    · exact ⟨false, show B ≤ S_false.card by omega⟩
  obtain ⟨b, hb_card⟩ := hpick
  let Sb := Finset.univ.filter fun i : Fin (2 * B - 1) => sel i.1 = b
  let L := Sb.toList
  have hL_len : B ≤ L.length := by simpa [L] using hb_card
  have hL_nd : L.Nodup := Finset.nodup_toList Sb
  let chosen : Fin B → Fin (2 * B - 1) := fun j => L[j.1]'(by omega)
  refine ⟨sel, b, chosen, ?_, ?_, ?_⟩
  · intro j₁ j₂ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp heq)
  · intro j
    have hmem : chosen j ∈ Sb := Finset.mem_toList.mp (List.getElem_mem _)
    exact (Finset.mem_filter.mp hmem).2
  · intro j
    have hmem : chosen j ∈ Sb := Finset.mem_toList.mp (List.getElem_mem _)
    have hsb : sel (chosen j).1 = b := (Finset.mem_filter.mp hmem).2
    have h := hopp (chosen j)
    rwa [hsb] at h

/-! ## 4. Menger `B`-path extraction from disjoint source sets and tails (Lemma 10.2) -/

/-- Convert a `SimpleGraph.Walk` in a subgraph `G_sub` (whose edges are a subset of `G`'s edges via
`eList`) into a `Path` in `G` using only edges from `eList`. -/
private lemma walk_to_path_in_subgraph {G : Graph} {eList : List (Fin G.m)}
    (hG : G.IsValid)
    {u v : ℕ} (hu : u < G.n) (hv : v < G.n)
    (G_sub : Graph)
    (hGedges : G_sub.edges = eList.map fun j => G.edge j)
    (w : G_sub.adj.Walk u v) (hw : w.IsPath) :
    ∃ P : Path,
      P.IsPathIn G {x | x < G.n} {e | ∃ j ∈ eList, j.1 = e} ∧
      P.first = u ∧ P.last = v ∧ P.verts = w.support := by
  induction w with
  | @nil x =>
    refine ⟨⟨[x], []⟩, ⟨by simp, by simp, by simp, ?_, fun ⟨i, hi⟩ => by simp at hi⟩, rfl, rfl, by simp⟩
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; exact hy ▸ hu
  | @cons a b c hab rest ih =>
    have hrest_path : rest.IsPath := hw.of_cons
    have hnd_w : (SimpleGraph.Walk.cons hab rest).support.Nodup := hw.support_nodup
    have hsupp_w : (SimpleGraph.Walk.cons hab rest).support = a :: rest.support := rfl
    have ha_not_rest : a ∉ rest.support := (List.nodup_cons.mp (hsupp_w ▸ hnd_w)).1
    have hb_lt : b < G.n := by
      obtain ⟨_, e, he_m, hJ⟩ := hab
      rw [hGedges, List.mem_map] at he_m
      obtain ⟨j, _, rfl⟩ := he_m
      have hje := hG (G.edge j) (List.getElem_mem j.2)
      rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hje.2
      · exact hje.1
    obtain ⟨P_r, hPr, hPr_f, hPr_l, hPr_v⟩ := ih hb_lt hv hrest_path
    have hhab := hab
    obtain ⟨_, e, he_m, hJ⟩ := hhab
    rw [hGedges, List.mem_map] at he_m
    obtain ⟨j, hj_mem, rfl⟩ := he_m
    let P : Path := ⟨a :: P_r.verts, j.1 :: P_r.edges⟩
    have ha_not : a ∉ P_r.verts := hPr_v.symm ▸ ha_not_rest
    refine ⟨P, ⟨by simp [P], List.nodup_cons.mpr ⟨ha_not, hPr.2.1⟩, by simp [P, hPr.2.2.1], ?_, ?_⟩,
      rfl, ?_, by simp [P, hPr_v, hsupp_w]⟩
    · intro x hx
      simp only [P, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hu
      · exact hPr.2.2.2.1 x hx
    · intro ⟨i, hi⟩
      cases i with
      | zero =>
        refine ⟨j.2, ⟨j, hj_mem, rfl⟩, ?_⟩
        simp only [P, Fin.getElem_fin, List.getElem_cons_zero, List.getD_cons_zero]
        have h1 : (a :: P_r.verts).getD 1 0 = b := by
          cases hvs : P_r.verts with
          | nil => exact (hPr.1 hvs).elim
          | cons y ys =>
            have : y = b := by simpa [Path.first, hvs] using hPr_f
            simp [this]
        rw [h1]
        exact hJ
      | succ i' =>
        have hi' : i' < P_r.edges.length := by simpa [P] using hi
        obtain ⟨hm, heE, hJi⟩ := hPr.2.2.2.2 ⟨i', hi'⟩
        refine ⟨hm, heE, ?_⟩
        simpa [P, Fin.getElem_fin, List.getElem_cons_succ, List.getD_cons_succ] using hJi
    · have hne_r : P_r.verts ≠ [] := hPr.1
      simp only [P, Path.last]
      rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne_r, ← List.getLastD_eq_getLast?]
      exact hPr_l

/-- **Menger `B`-path extraction (Lemma 10.2):**
Given `B` pairwise vertex-disjoint connected source sets `A_j` (each containing `blue j`), and for
each `j : Fin B`, `B` pairwise vertex-disjoint simple tails `tails j t` outside `⋃ A`, each
attached to `A j` by an edge `attach j t < G.m`, ending in `redSet`:
there exist `B` pairwise vertex-disjoint simple paths `Q : Fin B → Path` in `G`, starting at
distinct vertices in `{blue j | j : Fin B}` (in fact `Q j` starts at `blue (σ j)` for a
bijection, so we orient/index them so `(Q j).first = blue j`!), ending in `redSet`, using only
vertices in `(⋃ A) ∪ (⋃ tails)` and only edges in `A`-internal edges, `tails`-edges, and `attach`
edges. -/
theorem fan_menger_paths {G : Graph} (hG : G.IsValid) {B : ℕ}
    (A : Fin B → Finset ℕ) (blue : Fin B → ℕ)
    (hA_sub : ∀ j : Fin B, ∀ v ∈ A j, v < G.n)
    (hA_conn : ∀ j : Fin B, (G.adj.induce (A j : Set ℕ)).Connected)
    (hA_disj : ∀ j₁ j₂ : Fin B, j₁ ≠ j₂ → Disjoint (A j₁) (A j₂))
    (hblue_mem : ∀ j : Fin B, blue j ∈ A j)
    (tails : Fin B → Fin B → Path)
    (attach : Fin B → Fin B → ℕ)
    (redSet : Finset ℕ)
    (htails_path : ∀ j t : Fin B, (tails j t).IsPathIn G {v | v < G.n} {e | e < G.m})
    (htails_disj : ∀ j t₁ t₂ : Fin B, t₁ ≠ t₂ →
      Disjoint {v | v ∈ (tails j t₁).verts} {v | v ∈ (tails j t₂).verts})
    (htails_off_A : ∀ j t : Fin B, ∀ v ∈ (tails j t).verts, v ∉ A j)
    (htails_end : ∀ j t : Fin B, (tails j t).last ∈ redSet)
    (hattach : ∀ j t : Fin B, ∃ h : attach j t < G.m, ∃ a ∈ A j,
      Joins (G.edge ⟨attach j t, h⟩) a (tails j t).first) :
    let H_verts : Set ℕ :=
      {v | (∃ j : Fin B, v ∈ A j) ∨ (∃ j t : Fin B, v ∈ (tails j t).verts)}
    let H_edges : Set ℕ :=
      {e | ∃ h : e < G.m,
        (∃ j : Fin B, (G.edge ⟨e, h⟩).1 ∈ A j ∧ (G.edge ⟨e, h⟩).2 ∈ A j) ∨
        (∃ j t : Fin B, e ∈ (tails j t).edges) ∨
        (∃ j t : Fin B, e = attach j t)}
    ∃ Q : Fin B → Path,
      (∀ j : Fin B, (Q j).IsPathIn G H_verts H_edges) ∧
      (∀ j : Fin B, (Q j).first = blue j) ∧
      (∀ j : Fin B, (Q j).last ∈ redSet) ∧
      (∀ j₁ j₂ : Fin B, j₁ ≠ j₂ →
        Disjoint {v | v ∈ (Q j₁).verts} {v | v ∈ (Q j₂).verts}) := by
  classical
  intro H_verts H_edges
  let eList : List (Fin G.m) := (List.finRange G.m).filter fun e => decide (e.1 ∈ H_edges)
  let G_sub : Graph := ⟨G.n, eList.map fun e => G.edge e⟩
  let V_fin : Finset ℕ := (Finset.univ.biUnion A) ∪
    (Finset.univ.biUnion fun j : Fin B => Finset.univ.biUnion fun t : Fin B => (tails j t).verts.toFinset)
  let X₁ : Finset ℕ := Finset.univ.image blue
  have hmem_V : ∀ v, v ∈ V_fin ↔ v ∈ H_verts := by
    intro v
    simp only [V_fin, H_verts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset, Set.mem_ofPred_eq]
  have hV_lt : ∀ v ∈ V_fin, v < G.n := by
    intro v hv
    rcases (hmem_V v).mp hv with ⟨j, hj⟩ | ⟨j, t, hvt⟩
    · exact hA_sub j v hj
    · exact (htails_path j t).2.2.2.1 v hvt
  have hmem_eList : ∀ j : Fin G.m, j ∈ eList ↔ j.1 ∈ H_edges := by
    intro j
    simp [eList]
  have hadj_sub : ∀ (e : Fin G.m) (u v : ℕ), e.1 ∈ H_edges → u ≠ v →
      Joins (G.edge e) u v → G_sub.adj.Adj u v := by
    intro e u v he hne hJ
    refine ⟨hne, G.edge e, List.mem_map.mpr ⟨e, (hmem_eList e).mpr he, rfl⟩, hJ⟩
  -- Every `(X₁, redSet)`-separator `Z` in `G_sub[V_fin]` has size `≥ B`.
  have hsep_ge : ∀ Z : Finset ℕ, G_sub.IsSeparatorIn V_fin X₁ redSet Z → B ≤ Z.card := by
    intro Z hZ
    by_contra hlt
    have hlt' : Z.card < B := by omega
    -- Pigeonhole 1: some `A j₀` misses `Z`.
    have hex_A : ∃ j₀ : Fin B, Disjoint (A j₀) Z := by
      by_contra hall
      push Not at hall
      have hhit : ∀ j : Fin B, ∃ v, v ∈ A j ∧ v ∈ Z := fun j => Finset.not_disjoint_iff.mp (hall j)
      choose f hfA hfZ using hhit
      have hinj : Function.Injective (fun j : Fin B => (⟨f j, hfZ j⟩ : Z)) := by
        intro j₁ j₂ heq
        by_contra hne
        have hfv : f j₁ = f j₂ := congrArg Subtype.val heq
        exact Finset.disjoint_left.mp (hA_disj j₁ j₂ hne) (hfA j₁) (hfv ▸ hfA j₂)
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard
      omega
    obtain ⟨j₀, hAj₀_disj⟩ := hex_A
    -- Pigeonhole 2: some `tails j₀ t₀` misses `Z`.
    have hex_t : ∃ t₀ : Fin B, ∀ v ∈ (tails j₀ t₀).verts, v ∉ Z := by
      by_contra hall
      push Not at hall
      choose f hft hfZ using hall
      have hinj : Function.Injective (fun t : Fin B => (⟨f t, hfZ t⟩ : Z)) := by
        intro t₁ t₂ heq
        by_contra hne
        have hfv : f t₁ = f t₂ := congrArg Subtype.val heq
        exact Set.disjoint_left.mp (htails_disj j₀ t₁ t₂ hne) (hft t₁) (hfv ▸ hft t₂)
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard
      omega
    obtain ⟨t₀, ht₀_disj⟩ := hex_t
    -- Build a walk in `G_sub[V_fin]` from `blue j₀` to `(tails j₀ t₀).last` missing `Z`!
    obtain ⟨hat_lt, a₀, ha₀_A, hat_J⟩ := hattach j₀ t₀
    -- 1. Walk inside `A j₀` from `blue j₀` to `a₀`.
    have hreach_A : (G.adj.induce (A j₀ : Set ℕ)).Reachable
        ⟨blue j₀, hblue_mem j₀⟩ ⟨a₀, ha₀_A⟩ := hA_conn j₀ _ _
    obtain ⟨wA⟩ := hreach_A
    have lift_A : ∀ {x y : ↥(A j₀ : Set ℕ)} (w : (G.adj.induce (A j₀ : Set ℕ)).Walk x y),
        ∃ w' : G_sub.adj.Walk x.1 y.1, ∀ v ∈ w'.support, v ∈ A j₀ := by
      intro x y w
      induction w with
      | @nil u =>
        exact ⟨.nil, fun v hv => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          exact hv ▸ Finset.mem_coe.mp u.2⟩
      | @cons p q s hpq rest ih =>
        obtain ⟨w', hw'⟩ := ih
        obtain ⟨hne, e, he_m, hJ⟩ := hpq
        dsimp only [Function.Embedding.subtype_apply] at hJ
        obtain ⟨eidx, heidx, rfl⟩ := List.mem_iff_getElem.mp he_m
        have he_H : eidx ∈ H_edges := by
          refine ⟨heidx, Or.inl ⟨j₀, ?_, ?_⟩⟩
          · rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1.symm ▸ Finset.mem_coe.mp p.2
            · exact h1.symm ▸ Finset.mem_coe.mp q.2
          · rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2.symm ▸ Finset.mem_coe.mp q.2
            · exact h2.symm ▸ Finset.mem_coe.mp p.2
        have hadj' : G_sub.adj.Adj p.1 q.1 := hadj_sub ⟨eidx, heidx⟩ p.1 q.1 he_H hne hJ
        refine ⟨.cons hadj' w', fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact Finset.mem_coe.mp p.2
        · exact hw' v hv
    obtain ⟨wA', hwA'_in⟩ := lift_A wA
    -- 2. Attachment edge from `a₀` to `(tails j₀ t₀).first`.
    have hne_att : a₀ ≠ (tails j₀ t₀).first := fun heq =>
      htails_off_A j₀ t₀ (tails j₀ t₀).first
        (by rw [path_first_eq_getElem (List.length_pos_iff.mpr (htails_path j₀ t₀).1)]; exact List.getElem_mem _)
        (heq ▸ ha₀_A)
    have hadj_att : G_sub.adj.Adj a₀ (tails j₀ t₀).first :=
      hadj_sub ⟨attach j₀ t₀, hat_lt⟩ a₀ (tails j₀ t₀).first
        ⟨hat_lt, Or.inr (Or.inr ⟨j₀, t₀, rfl⟩)⟩ hne_att hat_J
    -- 3. Walk along `tails j₀ t₀`.
    have lift_tail : ∀ (P : Path), P.IsPathIn G {v | v < G.n} {e | e < G.m} →
        (∀ e ∈ P.edges, e ∈ H_edges) →
        ∃ w : G_sub.adj.Walk P.first P.last, ∀ v ∈ w.support, v ∈ P.verts := by
      intro P hP hPe
      have hstep : ∀ k (hk : k < P.verts.length),
          ∃ w : G_sub.adj.Walk (P.verts[0]'(by omega)) (P.verts[k]'hk), ∀ v ∈ w.support, v ∈ P.verts := by
        intro k
        induction k with
        | zero =>
          intro hk
          exact ⟨.nil, fun v hv => by simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv; exact hv ▸ List.getElem_mem hk⟩
        | succ k ih =>
          intro hk
          obtain ⟨w, hw⟩ := ih (by omega)
          have hke : k < P.edges.length := by have := hP.2.2.1; omega
          obtain ⟨hm, _, hJ⟩ := hP.2.2.2.2 ⟨k, hke⟩
          rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
              List.getD_eq_getElem _ _ hk] at hJ
          have hne_k : P.verts[k]'(by omega) ≠ P.verts[k + 1]'hk := fun h => by
            have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; omega
          have hadj_k : G_sub.adj.Adj (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) :=
            hadj_sub ⟨P.edges[k]'hke, hm⟩ _ _ (hPe _ (List.getElem_mem hke)) hne_k hJ
          refine ⟨w.append (.cons hadj_k .nil), fun v hv => ?_⟩
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
          rcases hv with hv | hv
          · exact hw v hv
          · have hv' := List.mem_of_mem_tail hv
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl <;> exact List.getElem_mem _
      have hpos : 0 < P.verts.length := List.length_pos_iff.mpr hP.1
      obtain ⟨w, hw⟩ := hstep (P.verts.length - 1) (by omega)
      exact ⟨w.copy (path_first_eq_getElem hpos).symm (path_last_eq_getElem hpos).symm,
        fun v hv => hw v (by simpa using hv)⟩
    obtain ⟨wT, hwT_in⟩ := lift_tail (tails j₀ t₀) (htails_path j₀ t₀) (fun e he => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨((htails_path j₀ t₀).2.2.2.2 ⟨idx, hidx⟩).1, Or.inr (Or.inl ⟨j₀, t₀, List.getElem_mem hidx⟩)⟩)
    let w_full : G_sub.adj.Walk (blue j₀) (tails j₀ t₀).last :=
      wA'.append (.cons hadj_att wT)
    have hw_V : ∀ v ∈ w_full.support, v ∈ V_fin := by
      intro v hv
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
      rcases hv with hv | hv
      · exact (hmem_V v).mpr (Or.inl ⟨j₀, hwA'_in v hv⟩)
      · have hv' := List.mem_of_mem_tail hv
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv'
        rcases hv' with hva | hv'
        · exact (hmem_V v).mpr (Or.inl ⟨j₀, hva ▸ ha₀_A⟩)
        · exact (hmem_V v).mpr (Or.inr ⟨j₀, t₀, hwT_in v hv'⟩)
    obtain ⟨z, hz_supp, hz_Z⟩ := (Graph.isSeparatorIn_iff_walk.mp hZ).2
      (blue j₀) (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, rfl⟩)
      (tails j₀ t₀).last (htails_end j₀ t₀) w_full hw_V
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz_supp
    rcases hz_supp with hz | hz
    · exact Finset.disjoint_left.mp hAj₀_disj (hwA'_in z hz) hz_Z
    · have hz' := List.mem_of_mem_tail hz
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz'
      rcases hz' with hza | hz'
      · exact Finset.disjoint_left.mp hAj₀_disj (hza ▸ ha₀_A) hz_Z
      · exact ht₀_disj z (hwT_in z hz') hz_Z
  -- Apply Menger's theorem in `G_sub[V_fin]`!
  obtain ⟨P_m, hPm_V, hPm_disj⟩ := Graph.exists_disjointPathsIn_of_separatorIn hsep_ge
  -- The `B` starts of `P_m` are pairwise distinct elements of `X₁ = image blue`, so they form a
  -- bijection with `Fin B`; reindex so path `j` starts at `blue j`!
  have hblue_inj : Function.Injective blue := by
    intro j₁ j₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (hA_disj j₁ j₂ hne) (hblue_mem j₁) (heq ▸ hblue_mem j₂)
  have hstart_idx : ∀ i : Fin B, ∃ j : Fin B, blue j = (P_m i).start := fun i =>
    let ⟨j, _, hj⟩ := Finset.mem_image.mp (P_m i).start_mem
    ⟨j, hj⟩
  let σ : Fin B → Fin B := fun i => (hstart_idx i).choose
  have hσ_eq : ∀ i : Fin B, blue (σ i) = (P_m i).start := fun i => (hstart_idx i).choose_spec
  have hσ_inj : Function.Injective σ := by
    intro i₁ i₂ heq
    by_contra hne
    have hst : (P_m i₁).start = (P_m i₂).start := (hσ_eq i₁).symm.trans ((congrArg blue heq).trans (hσ_eq i₂))
    exact hPm_disj i₁ i₂ hne (P_m i₁).start (P_m i₁).walk.start_mem_support
      (by rw [hst]; exact (P_m i₂).walk.start_mem_support)
  let σ_eqv : Fin B ≃ Fin B := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have hconvert : ∀ i : Fin B, ∃ Q : Path,
      Q.IsPathIn G H_verts H_edges ∧ Q.first = (P_m i).start ∧ Q.last = (P_m i).finish ∧
      Q.verts = (P_m i).walk.support := by
    intro i
    obtain ⟨Q, hQ, hQf, hQl, hQv⟩ := walk_to_path_in_subgraph hG
      (hV_lt _ (hPm_V i _ (P_m i).walk.start_mem_support))
      (hV_lt _ (hPm_V i _ (P_m i).walk.end_mem_support))
      G_sub rfl (P_m i).walk (P_m i).isPath
    refine ⟨Q, ⟨hQ.1, hQ.2.1, hQ.2.2.1, fun v hv => (hmem_V v).mp (hPm_V i v (by rwa [← hQv])), fun e => ?_⟩,
      hQf, hQl, hQv⟩
    obtain ⟨hm, ⟨j, hj, hj_eq⟩, hJ⟩ := hQ.2.2.2.2 e
    exact ⟨hm, hj_eq ▸ (hmem_eList j).mp hj, hJ⟩
  choose Q_raw hQ_raw_p hQ_raw_f hQ_raw_l hQ_raw_v using hconvert
  refine ⟨fun j => Q_raw (σ_eqv.symm j),
    fun j => hQ_raw_p (σ_eqv.symm j),
    fun j => (hQ_raw_f (σ_eqv.symm j)).trans ((hσ_eq (σ_eqv.symm j)).symm.trans (congrArg blue (σ_eqv.apply_symm_apply j))),
    fun j => by rw [hQ_raw_l (σ_eqv.symm j)]; exact (P_m (σ_eqv.symm j)).finish_mem,
    fun j₁ j₂ hne => Set.disjoint_left.mpr fun v hv1 hv2 => ?_⟩
  have hne' : σ_eqv.symm j₁ ≠ σ_eqv.symm j₂ := fun h => hne (σ_eqv.symm.injective h)
  rw [hQ_raw_v] at hv1 hv2
  exact hPm_disj _ _ hne' v hv1 hv2

/-! ## 5. Greedy selection of `B` pairwise distinct elements (Lemma 10.2) -/

/-- If each of `B` slots has a finset of at least `B` available items, we can pick `B` pairwise
distinct items, one from each slot's finset. -/
theorem choose_distinct_from_finsets {α : Type*} [DecidableEq α] {B : ℕ}
    (avail : Fin B → Finset α) (hcard : ∀ j : Fin B, B ≤ (avail j).card) :
    ∃ pick : Fin B → α, Function.Injective pick ∧ ∀ j : Fin B, pick j ∈ avail j := by
  have haux : ∀ n (hn : n ≤ B),
      ∃ pick : Fin n → α, Function.Injective pick ∧
        ∀ j : Fin n, pick j ∈ avail ⟨j.1, by omega⟩ := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ n ih =>
      intro hn
      obtain ⟨pick, hinj, hmem⟩ := ih (by omega)
      let used : Finset α := Finset.univ.image pick
      have hused_le : used.card ≤ n := by
        calc used.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := by simp
      let rem := avail ⟨n, by omega⟩ \ used
      have hrem_pos : 0 < rem.card := by
        have h1 := Finset.le_card_sdiff used (avail ⟨n, by omega⟩)
        have h2 := hcard ⟨n, by omega⟩
        dsimp only [rem]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hrem_pos
      have hx_av : x ∈ avail ⟨n, by omega⟩ := (Finset.mem_sdiff.mp hx).1
      have hx_not : x ∉ used := (Finset.mem_sdiff.mp hx).2
      let pick' : Fin (n + 1) → α := fun j =>
        if h : j.1 < n then pick ⟨j.1, h⟩ else x
      refine ⟨pick', ?_, ?_⟩
      · intro j₁ j₂ heq
        dsimp only [pick'] at heq
        by_cases h1 : j₁.1 < n <;> by_cases h2 : j₂.1 < n
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hval : (⟨j₁.1, h1⟩ : Fin n).1 = (⟨j₂.1, h2⟩ : Fin n).1 := congrArg Fin.val (hinj heq)
          exact Fin.ext hval
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact (hx_not (Finset.mem_image.mpr ⟨⟨j₁.1, h1⟩, Finset.mem_univ _, heq⟩)).elim
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact (hx_not (Finset.mem_image.mpr ⟨⟨j₂.1, h2⟩, Finset.mem_univ _, heq.symm⟩)).elim
        · exact Fin.ext (by omega)
      · intro j
        dsimp only [pick']
        by_cases h : j.1 < n
        · simp only [h, ↓reduceDIte]; exact hmem ⟨j.1, h⟩
        · simp only [h, ↓reduceDIte]
          have hj_eq : (⟨j.1, by omega⟩ : Fin B) = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hj_eq]; exact hx_av
  obtain ⟨pick, hinj, hmem⟩ := haux B le_rfl
  exact ⟨pick, hinj, fun j => hmem j⟩

end

end MinorDecomp
