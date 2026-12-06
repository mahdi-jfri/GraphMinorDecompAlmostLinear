module

public import MinorDecomp.Flpsz.FourWallStrip
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# 4-Wall Chord-Cutting Induction and Concentric Cycles (`FourWallMain.lean`)

This file completes the direct 4-wall concentric-cycle bypass for `[FLPSZ, Lemma 11.3]`:

* `Workspace.exists_fourWall_cycle`: strong induction on `#{f | InsideFlag H f}` starting from a
  chamber cycle `H₀` enclosing `v_star` inside rows `[r_lo, r_hi]`, cutting `H` along any interior
  edge of `P_L` or `P_R` until `H` lies entirely inside columns `[c_L, c_R]` and inside
  `L₀ ∪ P_L.support ∪ P_R.support`.
* `Workspace.exists_concentric_cycles_of_crossing_paths`: from `2 * r + 3` pairwise vertex-disjoint
  crossing paths `Q_0, …, Q_{2r+2}` in rows `[r_lo, r_hi]` (`0 < r_lo ≤ r_hi < q - 1`) and
  `2 * r + 4` alternate oriented columns `P_0, …, P_{2r+3}` (with gap ≥ 2), constructs `v_star`
  (used by some `Q a` and avoiding all `P m`) and `r + 1` concentric real cycles `C_0, …, C_r`
  with `v_star ∈ InStrictInner (C 0)` and every vertex of every `C k` lying in
  `(⋃ a, Q a) ∪ (⋃ m, P m)` and inside `[r_lo, r_hi] × [j 0, j (2r+3)]`.
-/

namespace MinorDecomp

namespace Workspace

/-! ## Step 1: Walk helpers (discrete entry into `InClosedInner`, discrete column IVT) -/

private theorem walk_support_zero {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
  cases w <;> rfl

private theorem walk_mem_tail_dropLast_iff_ne {V : Type*} {G : SimpleGraph V} {u v x : V}
    (w : G.Walk u v) (hp : w.IsPath) :
    x ∈ w.support.tail.dropLast ↔ x ∈ w.support ∧ x ≠ u ∧ x ≠ v := by
  have hnd := hp.support_nodup
  constructor
  · intro hx
    refine ⟨List.mem_of_mem_tail (List.dropLast_subset _ hx), ?_, ?_⟩
    · intro heq
      cases w with
      | nil => simp at hx
      | cons _ _ =>
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
        exact hnd.1 (heq ▸ List.dropLast_subset _ hx)
    · intro heq
      have hcat := List.dropLast_append_getLast w.support_ne_nil
      rw [← hcat, SimpleGraph.Walk.getLast_support, List.nodup_append] at hnd
      have hdl : x ∈ w.support.dropLast := by
        cases w with
        | nil => simp at hx
        | cons _ rest =>
          rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
          rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil]
          exact List.mem_cons_of_mem _ hx
      exact hnd.2.2 x hdl v (List.mem_singleton_self _) heq
  · rintro ⟨hx, hne1, hne2⟩
    cases w with
    | nil => simp at hx; exact absurd hx hne1
    | cons _ rest =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      have hxrest : x ∈ rest.support := hx.resolve_left hne1
      rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      have hcat := List.dropLast_append_getLast rest.support_ne_nil
      rw [← hcat, SimpleGraph.Walk.getLast_support, List.mem_append, List.mem_singleton] at hxrest
      exact hxrest.resolve_right hne2

private theorem walk_support_last {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[w.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
  have h := SimpleGraph.Walk.getLast_support w
  rw [List.getLast_eq_getElem] at h
  simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using h

private theorem walk_step_adj {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (k : ℕ) (hk : k < w.length) :
    G.Adj (w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
          (w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  induction w generalizing k with
  | nil => simp at hk
  | @cons a b c hab rest ih =>
    cases k with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [walk_support_zero rest]; exact hab
    | succ k' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih k' (by simp at hk; omega)

private theorem walk_edge_to_idx {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    {e : Sym2 V} (he : e ∈ w.edges) :
    ∃ (k : ℕ) (hk : k < w.length),
      e = s(w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
            w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  induction w with
  | nil => simp at he
  | @cons a b c hab rest ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hrest
    · exact ⟨0, by simp, by simp [walk_support_zero rest]⟩
    · obtain ⟨k, hk, rfl⟩ := ih hrest
      exact ⟨k + 1, by simp; omega, rfl⟩

/-- If `w[i] ∉ InClosedInner H` and `w[j] ∈ InClosedInner H` with `i ≤ j`, then there is an index
`k` with `i < k ≤ j` such that `w[k] ∈ OnCycleVert H`. -/
private theorem exists_onCycle_fwd {Γ : PlaneGraph} {H : List (Fin Γ.map.F)}
    (hH : Γ.map.toMap.IsCycle H) {u v : ℕ} (w : Γ.adj.Walk u v)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ w.length)
    (hi_out : ¬ Γ.InClosedInner H (w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hj_in : Γ.InClosedInner H (w.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega))) :
    ∃ (k : ℕ) (_ : k ≤ w.length), i < k ∧ k ≤ j ∧
      Γ.OnCycleVert H (w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  suffices h : ∀ d i' j', j' - i' = d → (hij' : i' ≤ j') → (hj' : j' ≤ w.length) →
      ¬ Γ.InClosedInner H (w.support[i']'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      Γ.InClosedInner H (w.support[j']'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      ∃ (k : ℕ) (_ : k ≤ w.length), i' < k ∧ k ≤ j' ∧
        Γ.OnCycleVert H (w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) by
    exact h (j - i) i j rfl hij hj hi_out hj_in
  intro d
  induction d with
  | zero =>
    intro i j hd hij _ hi_o hj_i
    have : i = j := by omega
    subst this; exact absurd hj_i hi_o
  | succ d ih =>
    intro i j hd hij hj hi_o hj_i
    by_cases h1 : Γ.InClosedInner H (w.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
    · have hnot_str : ¬ Γ.InStrictInner H (w.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
        Γ.not_inStrictInner_of_adj_not_inClosedInner hH hi_o (walk_step_adj w i (by omega))
      exact ⟨i + 1, by omega, by omega, by omega, h1.resolve_right hnot_str⟩
    · obtain ⟨k, hk, h1k, hkj, hon⟩ := ih (i + 1) j (by omega) (by omega) hj h1 hj_i
      exact ⟨k, hk, by omega, hkj, hon⟩

/-- Reverse direction: if `w[j] ∈ InClosedInner H` and `w[i] ∉ InClosedInner H` with `j ≤ i`, then
there is `k` with `j ≤ k < i` and `w[k] ∈ OnCycleVert H`. -/
private theorem exists_onCycle_bwd {Γ : PlaneGraph} {H : List (Fin Γ.map.F)}
    (hH : Γ.map.toMap.IsCycle H) {u v : ℕ} (w : Γ.adj.Walk u v)
    (j i : ℕ) (hji : j ≤ i) (hi : i ≤ w.length)
    (hj_in : Γ.InClosedInner H (w.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hi_out : ¬ Γ.InClosedInner H (w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega))) :
    ∃ (k : ℕ) (_ : k ≤ w.length), j ≤ k ∧ k < i ∧
      Γ.OnCycleVert H (w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  suffices h : ∀ d j' i', i' - j' = d → (hji' : j' ≤ i') → (hi' : i' ≤ w.length) →
      Γ.InClosedInner H (w.support[j']'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      ¬ Γ.InClosedInner H (w.support[i']'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      ∃ (k : ℕ) (_ : k ≤ w.length), j' ≤ k ∧ k < i' ∧
        Γ.OnCycleVert H (w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) by
    exact h (i - j) j i rfl hji hi hj_in hi_out
  intro d
  induction d with
  | zero =>
    intro j i hd hji _ hj_i hi_o
    have : j = i := by omega
    subst this; exact absurd hj_i hi_o
  | succ d ih =>
    intro j i hd hji hi hj_i hi_o
    by_cases h1 : Γ.InClosedInner H (w.support[i - 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
    · have hadj : Γ.adj.Adj (w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega))
          (w.support[i - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        have hstep := walk_step_adj w (i - 1) (by omega)
        have heq : i - 1 + 1 = i := by omega
        have hstep' : Γ.adj.Adj (w.support[i - 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
            (w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by simpa only [heq] using hstep
        exact hstep'.symm
      have hnot_str := Γ.not_inStrictInner_of_adj_not_inClosedInner hH hi_o hadj
      exact ⟨i - 1, by omega, by omega, by omega, h1.resolve_right hnot_str⟩
    · obtain ⟨k, hk, hjk, hki, hon⟩ := ih j (i - 1) (by omega) (by omega) (by omega) hj_i h1
      exact ⟨k, hk, hjk, by omega, hon⟩

/-- Discrete IVT on column index along any walk in `W`: if every vertex of `w` lies in some cell of
`W`, `w` starts in column `≤ c₀` and ends in column `≥ c₁` with `c₀ ≤ target ≤ c₁`, then `w` hits a
vertex in column `target`. -/
private theorem walk_hits_col_between {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    {u v : ℕ} (w : Γ.adj.Walk u v)
    (hw_W : ∀ x ∈ w.support, ∃ r c : Fin q, x ∈ W.cell r c)
    {ru rv cu cv : Fin q} (hu : u ∈ W.cell ru cu) (hv : v ∈ W.cell rv cv)
    (target : Fin q) (hlo : cu.1 ≤ target.1) (hhi : target.1 ≤ cv.1) :
    ∃ (x : ℕ) (rx : Fin q), x ∈ w.support ∧ x ∈ W.cell rx target := by
  classical
  let colOf (k : ℕ) (hk : k ≤ w.length) : ℕ :=
    (hw_W (w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) (List.getElem_mem _)).choose_spec.choose.1
  have hcol_cell : ∀ k (hk : k ≤ w.length),
      ∃ r : Fin q, w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
        W.cell r ⟨colOf k hk, (hw_W _ (List.getElem_mem _)).choose_spec.choose.2⟩ := by
    intro k hk
    exact ⟨(hw_W _ (List.getElem_mem _)).choose, (hw_W _ (List.getElem_mem _)).choose_spec.choose_spec⟩
  have hcol_eq : ∀ k (hk : k ≤ w.length) (r c : Fin q),
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c → colOf k hk = c.1 := by
    intro k hk r c hrc
    obtain ⟨r', hr'⟩ := hcol_cell k hk
    by_contra hne
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
      (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; exact hne this)) hr' hrc
  have h0 : colOf 0 (Nat.zero_le _) = cu.1 := hcol_eq 0 (Nat.zero_le _) ru cu (by rw [walk_support_zero]; exact hu)
  have hL : colOf w.length le_rfl = cv.1 := hcol_eq w.length le_rfl rv cv (by rw [walk_support_last]; exact hv)
  have hstep : ∀ k (hk : k < w.length), colOf (k + 1) (by omega) ≤ colOf k (by omega) + 1 := by
    intro k hk
    obtain ⟨r₁, h1⟩ := hcol_cell k (by omega)
    obtain ⟨r₂, h2⟩ := hcol_cell (k + 1) (by omega)
    rcases W.observation_10_1 r₁ _ h1 (walk_step_adj w k hk) with ⟨r', c', h', _, hdj⟩ | ⟨_, hnot⟩
    · have hlt2 : colOf (k + 1) (by omega) < q :=
        (hw_W (w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) (List.getElem_mem _)).choose_spec.choose.2
      have heq : (r', c') = (r₂, ⟨colOf (k + 1) (by omega), hlt2⟩) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h' h2
      rcases Prod.mk.inj heq with ⟨_, hc'⟩
      have hval : c'.1 = colOf (k + 1) (by omega) := congrArg Fin.val hc'
      dsimp only at hdj
      rcases Int.natAbs_eq ((colOf k (by omega) : ℤ) - c'.1) with hpos | hneg <;> omega
    · exact absurd (W.cell_sub_verts _ _ h2) hnot
  -- Induction on `n ≤ w.length`: if `colOf 0 ≤ target` and `target ≤ colOf n`, find `k ≤ n` with `colOf k = target`.
  suffices h : ∀ (n : ℕ) (hn : n ≤ w.length), target.1 ≤ colOf n hn →
      ∃ (k : ℕ) (hk : k ≤ w.length), colOf k hk = target.1 by
    obtain ⟨k, hk, hkeq⟩ := h w.length le_rfl (hL ▸ hhi)
    obtain ⟨rx, hrx⟩ := hcol_cell k hk
    refine ⟨w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega), rx, List.getElem_mem _, ?_⟩
    convert hrx using 2; exact Fin.ext hkeq.symm
  intro n
  induction n with
  | zero =>
    intro hn hge; exact ⟨0, hn, by omega⟩
  | succ n ih =>
    intro hn hge
    by_cases hprev : target.1 ≤ colOf n (by omega)
    · exact ih (by omega) hprev
    · have hup := hstep n (by omega)
      exact ⟨n + 1, hn, by omega⟩

/-! ## Step 2: Single-loop 4-wall chord-cutting induction (`exists_fourWall_cycle`) -/

/-- **Single-loop 4-wall chord-cutting induction**: given a real cycle `H₀` (vertex list `L₀`)
enclosing `v_star ∈ W.cell r_s c_s` (`c_L < c_s < c_R`), supported in rows `[r_lo, r_hi]`
(`0 < r_lo ≤ r_hi < q - 1`), and excluding `W.ambient.cell 0 0`:
Repeatedly cutting `H` along any interior edge of `P_L` or `P_R` until no such edge lies inside `H`
yields a simple vertex cycle `L` lifted to a real flag cycle `H` such that:
1. `Γ.InStrictInner H v_star`,
2. `∀ x, Γ.InsideFlag H x → Γ.InsideFlag H₀ x` (hence `∀ v ∈ L, Γ.InClosedInner H₀ v`),
3. `∀ v ∈ L, v ∈ L₀ ∨ v ∈ P_L.support ∨ v ∈ P_R.support`,
4. every vertex of `L` lies in `[r_lo, r_hi] × [c_L, c_R]`. -/
public theorem exists_fourWall_cycle {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q)
    {r_lo r_hi : ℕ} (hr_lo : 0 < r_lo) (_hr_le : r_lo ≤ r_hi) (hr_hi : r_hi + 1 < q)
    {c_L c_R : Fin q} (hcL0 : 0 < c_L.1) (hLR : c_L.1 + 1 < c_R.1) (hcR1 : c_R.1 + 1 < q)
    {uL vL uR vR : ℕ}
    (P_L : Γ.adj.Walk uL vL) (hPL : W.IsOrientedColumn (by omega) c_L P_L)
    (P_R : Γ.adj.Walk uR vR) (hPR : W.IsOrientedColumn (by omega) c_R P_R)
    {v_star : ℕ} {r_s c_s : Fin q} (hr_s1 : 0 < r_s.1) (hr_s2 : r_s.1 + 1 < q)
    (hc_s1 : c_L.1 < c_s.1) (hc_s2 : c_s.1 < c_R.1) (hv_cell : v_star ∈ W.cell r_s c_s)
    {L₀ : List ℕ} {H₀ : List (Fin Γ.map.F)}
    (hL₀ : Γ.IsVertexCycle L₀) (hH₀ : Γ.IsRealCycle H₀)
    (hH₀_len : H₀.length = L₀.length)
    (hH₀_lab : ∀ (i : ℕ) (hi : i < L₀.length), Γ.map.lab (H₀[i]'(hH₀_len.symm ▸ hi)) = some (L₀[i]'hi))
    (hH₀_on : ∀ v, Γ.OnCycleVert H₀ v ↔ v ∈ L₀)
    (hv_in₀ : Γ.InStrictInner H₀ v_star)
    (hL₀_rows : ∀ v ∈ L₀, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c)
    (hv00_out : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner H₀ v₀) :
    ∃ (L : List ℕ) (H : List (Fin Γ.map.F)),
      Γ.IsVertexCycle L ∧ Γ.IsRealCycle H ∧
      (∀ v, Γ.OnCycleVert H v ↔ v ∈ L) ∧
      Γ.InStrictInner H v_star ∧
      (∀ x, Γ.InsideFlag H x → Γ.InsideFlag H₀ x) ∧
      (∀ v ∈ L, v ∈ L₀ ∨ v ∈ P_L.support ∨ v ∈ P_R.support) ∧
      (∀ v ∈ L, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ c_L.1 ≤ c.1 ∧ c.1 ≤ c_R.1 ∧ v ∈ W.cell r c) := by
  classical
  -- Obtain `LeftC` (for `P_L`) and `RightC` (for `P_R`) once for the termination branch.
  obtain ⟨_, _, LeftC, _, _, _, hLC_real, _, _, _, _, _, hLC_left, hLC_right, hLC_edges, _⟩ :=
    W.exists_column_chord_split hq c_L hcL0 (by omega) P_L hPL
  obtain ⟨_, _, _, RightC, _, _, _, hRC_real, _, _, _, _, hRC_left, hRC_right, _, hRC_edges⟩ :=
    W.exists_column_chord_split hq c_R (by omega) hcR1 P_R hPR
  -- Single-step chord-cutting helper for any oriented column `P` at `c_P ≠ c_s`.
  have hstep_cut : ∀ {L : List ℕ} {H : List (Fin Γ.map.F)}
      (_hL : Γ.IsVertexCycle L) (_hH : Γ.IsRealCycle H)
      (hHlen : H.length = L.length)
      (_hHlab : ∀ (i : ℕ) (hi : i < L.length), Γ.map.lab (H[i]'(hHlen.symm ▸ hi)) = some (L[i]'hi))
      (_hHon : ∀ v, Γ.OnCycleVert H v ↔ v ∈ L)
      (_hv_in : Γ.InStrictInner H v_star)
      (_hH_in₀ : ∀ x, Γ.InsideFlag H x → Γ.InsideFlag H₀ x)
      (_hL_rows : ∀ v ∈ L, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c)
      {c_P : Fin q} (_hcP_ne : c_P.1 ≠ c_s.1)
      {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (_hP : W.IsOrientedColumn (by omega) c_P P)
      (m : ℕ) (hm : m < P.length) (z : Fin Γ.map.F)
      (_hfz : Γ.flagOfEdge (s(P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                               P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) z)
      (_hnot_on : ¬ Γ.map.toMap.OnCycle H z) (_hin_z : Γ.InsideFlag H z),
      ∃ (L' : List ℕ) (H' : List (Fin Γ.map.F)),
        Γ.IsVertexCycle L' ∧ Γ.IsRealCycle H' ∧
        (∃ hlen' : H'.length = L'.length, ∀ (i : ℕ) (hi : i < L'.length),
          Γ.map.lab (H'[i]'(hlen'.symm ▸ hi)) = some (L'[i]'hi)) ∧
        (∀ v, Γ.OnCycleVert H' v ↔ v ∈ L') ∧
        Γ.InStrictInner H' v_star ∧
        (∀ x, Γ.InsideFlag H' x → Γ.InsideFlag H x) ∧
        (Finset.univ.filter (Γ.InsideFlag H')).card < (Finset.univ.filter (Γ.InsideFlag H)).card ∧
        (∀ v ∈ L', v ∈ L ∨ v ∈ P.support) ∧
        (∀ v ∈ L', ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c) := by
    intro L H hL hH hHlen hHlab hHon hv_in hH_in₀ hL_rows c_P hcP_ne uP vP P hP m hm z hfz hnot_on hin_z
    -- First show `H` excludes ambient outer collar (including `P[0]` and `P[P.length]`).
    have hH_box : ∀ v, Γ.OnCycleVert H v →
        ∃ p : Fin (q + 4) × Fin (q + 4),
          3 ≤ p.1.1 ∧ p.1.1 ≤ q ∧ 2 ≤ p.2.1 ∧ p.2.1 ≤ q + 1 ∧ v ∈ W.ambient.cell p.1 p.2 := by
      intro v hv
      obtain ⟨r, c, hr1, hr2, hvc⟩ := hL_rows v ((hHon v).mp hv)
      exact ⟨(⟨r.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩), by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hvc⟩
    have hv0_out_H : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner H v₀ := by
      obtain ⟨v₀, hv₀_c, hv₀_o⟩ := hv00_out
      refine ⟨v₀, hv₀_c, ?_⟩
      rintro (hon | ⟨_, _, x, hlabx, hinx⟩)
      · obtain ⟨p, h1, _, _, _, hvp⟩ := hH_box v₀ hon
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
          (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hv₀_c hvp
      · exact Γ.not_insideFlag_of_not_inClosedInner hv₀_o hlabx (hH_in₀ x hinx)
    have hOuter := W.not_inClosedInner_outside_ambient_rect hH (ar_lo := 3) (ar_hi := q) (ac_lo := 2) (ac_hi := q + 1)
      (by omega) (by omega) (by omega) (by omega) hH_box hv0_out_H
    have hP0_out : ¬ Γ.InClosedInner H (P.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      rw [walk_support_zero]
      exact hOuter (⟨2, by omega⟩, ⟨c_P.1 + 2, by omega⟩) (Or.inl (by dsimp only; omega)) uP hP.2.1
    have hPL_out : ¬ Γ.InClosedInner H (P.support[P.length]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      rw [walk_support_last]
      have hcell : vP ∈ W.ambient.cell ⟨q + 1, by omega⟩ ⟨c_P.1 + 2, by omega⟩ := by
        have h := hP.2.2; dsimp only [Workspace.cell] at h; convert h using 2; exact Fin.ext (by dsimp only; omega)
      exact hOuter (⟨q + 1, by omega⟩, ⟨c_P.1 + 2, by omega⟩) (Or.inr (Or.inl (by dsimp only; omega))) vP hcell
    -- Both endpoints `P[m]` and `P[m+1]` lie in `InClosedInner H`!
    have hm_in : Γ.InClosedInner H (P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
        Γ.InClosedInner H (P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      rcases hfz with ⟨_, a, b, ha, hb, heq⟩
      have ht0_in : Γ.InsideFlag H (Γ.map.t0 z) := fun hout =>
        hin_z (Relation.EqvGen.trans _ _ _ hout
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel z (Γ.map.t0 z) (Or.inl (Or.inl rfl)))))
      have ha_in : Γ.InClosedInner H a := by
        by_contra hno; exact Γ.not_insideFlag_of_not_inClosedInner hno ha hin_z
      have hb_in : Γ.InClosedInner H b := by
        by_contra hno; exact Γ.not_insideFlag_of_not_inClosedInner hno hb ht0_in
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha_in, hb_in⟩
      · exact ⟨hb_in, ha_in⟩
    -- Find `a = max { k ≤ m | P[k] ∈ L }` and `b = min { k ≥ m + 1 | P[k] ∈ L }`.
    obtain ⟨k_a0, _, _, hk_a0_le, hk_a0_on⟩ := exists_onCycle_fwd hH.1 P 0 m (Nat.zero_le _) (by omega) hP0_out hm_in.1
    obtain ⟨k_b0, _, hk_b0_ge, _, hk_b0_on⟩ := exists_onCycle_bwd hH.1 P (m + 1) P.length (by omega) le_rfl hm_in.2 hPL_out
    let Aset : Finset ℕ := (Finset.Icc 0 m).filter fun k =>
      ∃ hk : k ≤ P.length, Γ.OnCycleVert H (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    let Bset : Finset ℕ := (Finset.Icc (m + 1) P.length).filter fun k =>
      ∃ hk : k ≤ P.length, Γ.OnCycleVert H (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    have hAne : Aset.Nonempty := ⟨k_a0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk_a0_le⟩, ⟨by omega, hk_a0_on⟩⟩⟩
    have hBne : Bset.Nonempty := ⟨k_b0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_b0_ge, by omega⟩, ⟨by omega, hk_b0_on⟩⟩⟩
    let a := Aset.max' hAne
    let b := Bset.min' hBne
    have ha_mem := Finset.mem_filter.mp (Finset.max'_mem Aset hAne)
    have hb_mem := Finset.mem_filter.mp (Finset.min'_mem Bset hBne)
    have ha_le_m : a ≤ m := (Finset.mem_Icc.mp ha_mem.1).2
    have hm1_le_b : m + 1 ≤ b := (Finset.mem_Icc.mp hb_mem.1).1
    have hb_le_P : b ≤ P.length := (Finset.mem_Icc.mp hb_mem.1).2
    have ha_on : Γ.OnCycleVert H (P.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega)) := ha_mem.2.2
    have hb_on : Γ.OnCycleVert H (P.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega)) := hb_mem.2.2
    have hab_not_on : ∀ (k : ℕ) (hk : k ≤ P.length), a < k → k < b →
        ¬ Γ.OnCycleVert H (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      intro k hk h1 h2 hon
      by_cases hkm : k ≤ m
      · have hkA : k ∈ Aset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hkm⟩, ⟨hk, hon⟩⟩
        have := Finset.le_max' Aset k hkA; omega
      · have hkB : k ∈ Bset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk⟩, ⟨hk, hon⟩⟩
        have := Finset.min'_le Bset k hkB; omega
    -- Every `k` with `a < k < b` lies in `InStrictInner H`!
    have hab_str : ∀ (k : ℕ) (hk : k ≤ P.length), a < k → k < b →
        Γ.InStrictInner H (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      intro k hk h1 h2
      by_cases hkm : k ≤ m
      · have hm_str : Γ.InStrictInner H (P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
          hm_in.1.resolve_left (hab_not_on m (by omega) (by omega) (by omega))
        set sl_km := walkSlice P k m hkm (by omega)
        have hav : ∀ x ∈ sl_km.2.2.support, ¬ Γ.OnCycleVert H x := fun x hx => by
          obtain ⟨j, hj, hj1, hj2, rfl⟩ := (mem_walkSlice_support_iff P k m hkm (by omega) x).mp hx
          exact hab_not_on j hj (by omega) (by omega)
        have hiff := Γ.inStrictInner_iff_of_walk_avoiding hH.1 sl_km.2.2 hav
        dsimp only [sl_km] at hiff
        rw [walkSlice_snd, walkSlice_fst] at hiff
        exact hiff.mpr hm_str
      · have hm1_str : Γ.InStrictInner H (P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
          hm_in.2.resolve_left (hab_not_on (m + 1) (by omega) (by omega) (by omega))
        set sl_mk := walkSlice P (m + 1) k (by omega) hk
        have hav : ∀ x ∈ sl_mk.2.2.support, ¬ Γ.OnCycleVert H x := fun x hx => by
          obtain ⟨j, hj, hj1, hj2, rfl⟩ := (mem_walkSlice_support_iff P (m + 1) k (by omega) hk x).mp hx
          exact hab_not_on j hj (by omega) (by omega)
        have hiff := Γ.inStrictInner_iff_of_walk_avoiding hH.1 sl_mk.2.2 hav
        dsimp only [sl_mk] at hiff
        rw [walkSlice_snd, walkSlice_fst] at hiff
        exact hiff.mp hm1_str
    -- Build the chord `γ := walkSlice P a b`!
    set sl := walkSlice P a b (by omega) hb_le_P
    let va := P.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega)
    let vb := P.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega)
    have hsl_fst : sl.1 = va := walkSlice_fst P a b (by omega) hb_le_P
    have hsl_snd : sl.2.1 = vb := walkSlice_snd P a b (by omega) hb_le_P
    let γ : Γ.adj.Walk va vb := sl.2.2.copy hsl_fst hsl_snd
    have hγ_path : γ.IsPath :=
      SimpleGraph.Walk.IsPath.mk' (by simpa [γ, SimpleGraph.Walk.support_copy] using
        (walkSlice_isPath P a b (by omega) hb_le_P hP.1.1).support_nodup)
    have hγ_supp_iff : ∀ x, x ∈ γ.support ↔ ∃ (k : ℕ) (hk : k ≤ P.length), a ≤ k ∧ k ≤ b ∧
        P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := by
      intro x; simp only [γ, SimpleGraph.Walk.support_copy, sl, mem_walkSlice_support_iff]
    have hγ_sub_P : ∀ x ∈ γ.support, x ∈ P.support := fun x hx => by
      obtain ⟨k, _, _, _, rfl⟩ := (hγ_supp_iff x).mp hx; exact List.getElem_mem _
    have hγ_rows : ∀ x ∈ γ.support, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ x ∈ W.cell r c := by
      obtain ⟨ra, ca, hra1, hra2, hva_c⟩ := hL_rows va ((hHon va).mp ha_on)
      obtain ⟨rb, cb, hrb1, hrb2, hvb_c⟩ := hL_rows vb ((hHon vb).mp hb_on)
      obtain ⟨ra', hva_P⟩ := hP.1.2.1 va (List.getElem_mem _)
      obtain ⟨rb', hvb_P⟩ := hP.1.2.1 vb (List.getElem_mem _)
      have hca : ca = c_P := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
          (by intro h; exact hne (congrArg Prod.snd h))) hva_c hva_P
      have hcb : cb = c_P := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
          (by intro h; exact hne (congrArg Prod.snd h))) hvb_c hvb_P
      intro x hx
      obtain ⟨k, _, hak, hkb, rfl⟩ := (hγ_supp_iff x).mp hx
      obtain ⟨rk, hrk1, hrk2, hrk_c⟩ := hP.subpath_rows_between W (by omega) c_P (by omega) hb_le_P
        (hca ▸ hva_c) (hcb ▸ hvb_c) hra1 hrb2 hak hkb
      exact ⟨rk, c_P, hrk1, hrk2, hrk_c⟩
    have hγ_int : ∀ x ∈ γ.support.tail.dropLast, x ∉ L := by
      intro x hx hxL
      obtain ⟨hxγ, hne1, hne2⟩ := (walk_mem_tail_dropLast_iff_ne γ hγ_path).mp hx
      obtain ⟨k, hk, hak, hkb, rfl⟩ := (hγ_supp_iff x).mp hxγ
      have hka : a < k := Nat.lt_of_le_of_ne hak (fun h => hne1 (by subst h; rfl))
      have hkb' : k < b := Nat.lt_of_le_of_ne hkb (fun h => hne2 (by subst h; rfl))
      exact hab_not_on k hk hka hkb' ((hHon _).mpr hxL)
    have hγ_edges : ∀ e ∈ γ.edges, ¬ PlaneGraph.vCycleHasEdge L e ∧
        ∀ z' : Fin Γ.map.F, Γ.flagOfEdge e z' → Γ.InsideFlag H z' := by
      intro e he
      have he_sl : e ∈ sl.2.2.edges := by simpa [γ, SimpleGraph.Walk.edges_copy] using he
      have hsup_sl : sl.2.2.support = (P.support.drop a).take (b - a + 1) :=
        walkSlice_support P a b (by omega) hb_le_P
      have hsl_len : sl.2.2.length = b - a := by
        have h1 := congrArg List.length hsup_sl
        rw [SimpleGraph.Walk.length_support, List.length_take, List.length_drop,
          SimpleGraph.Walk.length_support, Nat.min_eq_left (by omega)] at h1; omega
      obtain ⟨j, hj, rfl⟩ := walk_edge_to_idx sl.2.2 he_sl
      have hsl_get : ∀ i (hi : i ≤ sl.2.2.length),
          sl.2.2.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            P.support[a + i]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
        intro i hi
        have hlt : i < ((P.support.drop a).take (b - a + 1)).length := by
          rw [← hsup_sl, SimpleGraph.Walk.length_support]; omega
        trans ((P.support.drop a).take (b - a + 1))[i]'hlt
        · congr 1
        · simp [List.getElem_take, List.getElem_drop]
      rw [hsl_get j (by omega), hsl_get (j + 1) (by omega)]
      have hja_eq : a + (j + 1) = (a + j) + 1 := by omega
      simp only [hja_eq]
      by_cases hjm : a + j = m
      · have he_eq : s(P.support[a + j]'(by rw [SimpleGraph.Walk.length_support]; omega),
            P.support[a + j + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) =
            s(P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
            P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
          congr 1; · congr 1
          · congr 1; omega
        rw [he_eq]
        exact insideFlag_edge_of_not_onCycle hH hHlen hHlab hfz hnot_on hin_z
      · have hin_pt : ∃ u' v', s(P.support[a + j]'(by rw [SimpleGraph.Walk.length_support]; omega),
            P.support[a + j + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) = s(u', v') ∧
            Γ.InStrictInner H u' := by
          by_cases hj0 : 0 < j
          · exact ⟨_, _, rfl, hab_str (a + j) (by omega) (by omega) (by omega)⟩
          · exact ⟨_, _, Sym2.eq_swap, hab_str (a + j + 1) (by omega) (by omega) (by omega)⟩
        obtain ⟨u', v', huv_eq, hu'_in⟩ := hin_pt
        constructor
        · rintro ⟨i, hi, heL⟩
          have heq := huv_eq.symm.trans heL
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hu'_in.2.1 ((hHon _).mpr (List.getElem_mem hi))
          · exact hu'_in.2.1 ((hHon _).mpr (List.getElem_mem (Nat.mod_lt (i + 1) (Nat.lt_of_lt_of_le (by decide : 0 < 3) hL.1))))
        · rintro z' ⟨hreal_z', x1, x2, hx1, hx2, hx12⟩
          have heq := huv_eq.symm.trans hx12
          rw [Sym2.eq_iff] at heq
          have hdisj_ab : (Γ.map.lab z' = some u' ∧ Γ.map.lab (Γ.map.t0 z') = some v') ∨
              (Γ.map.lab z' = some v' ∧ Γ.map.lab (Γ.map.t0 z') = some u') := by
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hx1, hx2⟩
            · exact Or.inr ⟨hx1, hx2⟩
          exact (Γ.insideFlag_of_endpoint_inStrictInner hH.1 hu'_in hreal_z' hdisj_ab).2
    -- Apply `split_realCycle_by_chord` to `(L, H)` and `γ` (oriented from smaller to larger index in `L`).
    obtain ⟨ia, hia, hva_eq⟩ := List.mem_iff_getElem.mp ((hHon va).mp ha_on)
    obtain ⟨ib, hib, hvb_eq⟩ := List.mem_iff_getElem.mp ((hHon vb).mp hb_on)
    have hne_ab : va ≠ vb := by
      intro h
      have hnd := List.nodup_iff_injective_getElem.mp hP.1.1.support_nodup
      have := Fin.mk.inj (hnd (a₁ := ⟨a, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨b, by rw [SimpleGraph.Walk.length_support]; omega⟩) h); omega
    have hi_ne : ia ≠ ib := fun h => hne_ab (hva_eq.symm.trans ((by congr 1 : L[ia]'hia = L[ib]'hib).trans hvb_eq))
    have hfinish : ∀ {idx₁ idx₂ : ℕ} (h12 : idx₁ < idx₂) (h2 : idx₂ < L.length)
        (γ' : Γ.adj.Walk (L[idx₁]'(by omega)) (L[idx₂]'h2)),
        γ'.IsPath → (∀ x, x ∈ γ'.support ↔ x ∈ γ.support) → (∀ e, e ∈ γ'.edges ↔ e ∈ γ.edges) →
        (∀ x ∈ γ'.support.tail.dropLast, x ∉ L) →
        ∃ (L' : List ℕ) (H' : List (Fin Γ.map.F)),
          Γ.IsVertexCycle L' ∧ Γ.IsRealCycle H' ∧
          (∃ hlen' : H'.length = L'.length, ∀ (i : ℕ) (hi : i < L'.length),
            Γ.map.lab (H'[i]'(hlen'.symm ▸ hi)) = some (L'[i]'hi)) ∧
          (∀ v, Γ.OnCycleVert H' v ↔ v ∈ L') ∧
          Γ.InStrictInner H' v_star ∧
          (∀ x, Γ.InsideFlag H' x → Γ.InsideFlag H x) ∧
          (Finset.univ.filter (Γ.InsideFlag H')).card < (Finset.univ.filter (Γ.InsideFlag H)).card ∧
          (∀ v ∈ L', v ∈ L ∨ v ∈ P.support) ∧
          (∀ v ∈ L', ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c) := by
      intro idx₁ idx₂ h12 h2 γ' hγ'p hγ's hγ'e hγ'int
      obtain ⟨L₁, L₂, C₁, C₂, hL₁, hL₂, hC₁, hC₂, h1l, h2l, hL₁m, hL₂m, hC₁on, hC₂on,
          hsub1, hsub2, hcov, hdisj, hne1, hne2, _, _, _, _⟩ :=
        Γ.split_realCycle_by_chord hL hH hHlen hHlab h12 h2 γ' hγ'p hγ'int
          (fun e he => (hγ_edges e ((hγ'e e).mp he)).1)
          (fun e he z' hz' => (hγ_edges e ((hγ'e e).mp he)).2 z' hz')
      have hvs_notP : v_star ∉ P.support := fun h => by
        obtain ⟨r', hr'⟩ := hP.1.2.1 v_star h
        exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
          (by intro he; exact hcP_ne (congrArg (fun p => p.2.1) he).symm)) hv_cell hr'
      have hvs_notL : v_star ∉ L := fun h => hv_in.2.1 ((hHon v_star).mpr h)
      have hvs_not1 : ¬ Γ.OnCycleVert C₁ v_star := fun h => by
        rcases (hL₁m v_star).mp ((hC₁on v_star).mp h) with ⟨k, _, _, rfl⟩ | hvγ
        · exact hvs_notL (List.getElem_mem _)
        · exact hvs_notP (hγ_sub_P v_star ((hγ's v_star).mp hvγ))
      have hvs_not2 : ¬ Γ.OnCycleVert C₂ v_star := fun h => by
        rcases (hL₂m v_star).mp ((hC₂on v_star).mp h) with ⟨k, hk, _, rfl⟩ | hvγ
        · exact hvs_notL (List.getElem_mem hk)
        · exact hvs_notP (hγ_sub_P v_star ((hγ's v_star).mp hvγ))
      rcases hv_in with ⟨hv_node, _, x_v, hlab_v, hin_v⟩
      rcases hcov x_v hin_v with h1 | h2
      · refine ⟨L₁, C₁, hL₁, hC₁, h1l, hC₁on, ⟨hv_node, hvs_not1, x_v, hlab_v, h1⟩, hsub1, ?_, ?_, ?_⟩
        · apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub1 f (Finset.mem_filter.mp hf).2⟩)]
          obtain ⟨f2, hf2⟩ := hne2
          exact ⟨f2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub2 f2 hf2⟩,
            fun h => hdisj f2 ⟨(Finset.mem_filter.mp h).2, hf2⟩⟩
        · intro v hv
          rcases (hL₁m v).mp hv with ⟨k, _, _, rfl⟩ | hvγ
          · exact Or.inl (List.getElem_mem _)
          · exact Or.inr (hγ_sub_P v ((hγ's v).mp hvγ))
        · intro v hv
          rcases (hL₁m v).mp hv with ⟨k, _, _, rfl⟩ | hvγ
          · exact hL_rows _ (List.getElem_mem _)
          · exact hγ_rows v ((hγ's v).mp hvγ)
      · refine ⟨L₂, C₂, hL₂, hC₂, h2l, hC₂on, ⟨hv_node, hvs_not2, x_v, hlab_v, h2⟩, hsub2, ?_, ?_, ?_⟩
        · apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub2 f (Finset.mem_filter.mp hf).2⟩)]
          obtain ⟨f1, hf1⟩ := hne1
          exact ⟨f1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub1 f1 hf1⟩,
            fun h => hdisj f1 ⟨hf1, (Finset.mem_filter.mp h).2⟩⟩
        · intro v hv
          rcases (hL₂m v).mp hv with ⟨k, hk, _, rfl⟩ | hvγ
          · exact Or.inl (List.getElem_mem hk)
          · exact Or.inr (hγ_sub_P v ((hγ's v).mp hvγ))
        · intro v hv
          rcases (hL₂m v).mp hv with ⟨k, hk, _, rfl⟩ | hvγ
          · exact hL_rows _ (List.getElem_mem hk)
          · exact hγ_rows v ((hγ's v).mp hvγ)
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · let γ' : Γ.adj.Walk (L[ia]'hia) (L[ib]'hib) := γ.copy hva_eq.symm hvb_eq.symm
      exact hfinish hlt hib γ'
        (SimpleGraph.Walk.IsPath.mk' (by simpa [γ', SimpleGraph.Walk.support_copy] using hγ_path.support_nodup))
        (fun x => by simp [γ', SimpleGraph.Walk.support_copy])
        (fun e => by simp [γ', SimpleGraph.Walk.edges_copy])
        (fun x hx => by rw [SimpleGraph.Walk.support_copy] at hx; exact hγ_int x hx)
    · let γ' : Γ.adj.Walk (L[ib]'hib) (L[ia]'hia) := γ.reverse.copy hvb_eq.symm hva_eq.symm
      have hrev_int : ∀ x ∈ γ.reverse.support.tail.dropLast, x ∉ L := by
        intro x hx
        have hrev : γ.reverse.support.tail.dropLast = γ.support.tail.dropLast.reverse := by
          rw [SimpleGraph.Walk.support_reverse]
          cases hs : γ.support with
          | nil => simp
          | cons a l =>
            cases l using List.reverseRecOn with
            | nil => simp
            | append_singleton m b => simp [List.reverse_append]
        rw [hrev, List.mem_reverse] at hx
        exact hγ_int x hx
      exact hfinish hgt hia γ'
        (SimpleGraph.Walk.IsPath.mk' (by simpa [γ', SimpleGraph.Walk.support_copy] using hγ_path.reverse.support_nodup))
        (fun x => by simp [γ', SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse])
        (fun e => by simp [γ', SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse])
        (fun x hx => by rw [SimpleGraph.Walk.support_copy] at hx; exact hrev_int x hx)
  -- Strong induction on `N = (Finset.univ.filter (Γ.InsideFlag H)).card`.
  suffices hind : ∀ (N : ℕ) (L : List ℕ) (H : List (Fin Γ.map.F)),
      (Finset.univ.filter (Γ.InsideFlag H)).card = N →
      Γ.IsVertexCycle L → Γ.IsRealCycle H →
      (∃ hlen : H.length = L.length, ∀ (i : ℕ) (hi : i < L.length),
        Γ.map.lab (H[i]'(hlen.symm ▸ hi)) = some (L[i]'hi)) →
      (∀ v, Γ.OnCycleVert H v ↔ v ∈ L) →
      Γ.InStrictInner H v_star →
      (∀ x, Γ.InsideFlag H x → Γ.InsideFlag H₀ x) →
      (∀ v ∈ L, v ∈ L₀ ∨ v ∈ P_L.support ∨ v ∈ P_R.support) →
      (∀ v ∈ L, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c) →
      ∃ (L' : List ℕ) (H' : List (Fin Γ.map.F)),
        Γ.IsVertexCycle L' ∧ Γ.IsRealCycle H' ∧
        (∀ v, Γ.OnCycleVert H' v ↔ v ∈ L') ∧
        Γ.InStrictInner H' v_star ∧
        (∀ x, Γ.InsideFlag H' x → Γ.InsideFlag H₀ x) ∧
        (∀ v ∈ L', v ∈ L₀ ∨ v ∈ P_L.support ∨ v ∈ P_R.support) ∧
        (∀ v ∈ L', ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ c_L.1 ≤ c.1 ∧ c.1 ≤ c_R.1 ∧ v ∈ W.cell r c) by
    exact hind _ L₀ H₀ rfl hL₀ hH₀ ⟨hH₀_len, hH₀_lab⟩ hH₀_on hv_in₀ (fun _ h => h) (fun _ h => Or.inl h) hL₀_rows
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro L H hcard hL hH ⟨hHlen, hHlab⟩ hHon hv_in hH_in₀ hL_sub hL_rows
    -- Branch 1: an edge of `P_L` lies in `InsideFlag H \ OnCycle H`.
    by_cases hcutL : ∃ (m : ℕ) (hm : m < P_L.length) (z : Fin Γ.map.F),
        Γ.flagOfEdge (s(P_L.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                        P_L.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) z ∧
        ¬ Γ.map.toMap.OnCycle H z ∧ Γ.InsideFlag H z
    · obtain ⟨m, hm, z, hfz, hnot, hinz⟩ := hcutL
      obtain ⟨L', H', hL', hH', hl', hon', hvin', hinH, hlt, hsub', hrows'⟩ :=
        hstep_cut hL hH hHlen hHlab hHon hv_in hH_in₀ hL_rows (by omega) P_L hPL m hm z hfz hnot hinz
      exact ih _ (hcard ▸ hlt) L' H' rfl hL' hH' hl' hon' hvin'
        (fun x hx => hH_in₀ x (hinH x hx))
        (fun v hv => (hsub' v hv).elim (hL_sub v) (fun h => Or.inr (Or.inl h))) hrows'
    -- Branch 2: an edge of `P_R` lies in `InsideFlag H \ OnCycle H`.
    · by_cases hcutR : ∃ (m : ℕ) (hm : m < P_R.length) (z : Fin Γ.map.F),
          Γ.flagOfEdge (s(P_R.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                          P_R.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) z ∧
          ¬ Γ.map.toMap.OnCycle H z ∧ Γ.InsideFlag H z
      · obtain ⟨m, hm, z, hfz, hnot, hinz⟩ := hcutR
        obtain ⟨L', H', hL', hH', hl', hon', hvin', hinH, hlt, hsub', hrows'⟩ :=
          hstep_cut hL hH hHlen hHlab hHon hv_in hH_in₀ hL_rows (by omega) P_R hPR m hm z hfz hnot hinz
        exact ih _ (hcard ▸ hlt) L' H' rfl hL' hH' hl' hon' hvin'
          (fun x hx => hH_in₀ x (hinH x hx))
          (fun v hv => (hsub' v hv).elim (hL_sub v) (fun h => Or.inr (Or.inr h))) hrows'
      -- Branch 3 (termination): no edge of `P_L` or `P_R` lies in `InsideFlag H \ OnCycle H`!
      · refine ⟨L, H, hL, hH, hHon, hv_in, hH_in₀, hL_sub, fun w hw => ?_⟩
        obtain ⟨r_w, c_w, hrw1, hrw2, hwc⟩ := hL_rows w hw
        -- `H` excludes the ambient outer collar.
        have hH_box : ∀ v, Γ.OnCycleVert H v →
            ∃ p : Fin (q + 4) × Fin (q + 4),
              3 ≤ p.1.1 ∧ p.1.1 ≤ q ∧ 2 ≤ p.2.1 ∧ p.2.1 ≤ q + 1 ∧ v ∈ W.ambient.cell p.1 p.2 := by
          intro v hv; obtain ⟨r, c, hr1, hr2, hvc⟩ := hL_rows v ((hHon v).mp hv)
          exact ⟨(⟨r.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩), by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hvc⟩
        have hv0_out_H : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner H v₀ := by
          obtain ⟨v₀, hv₀_c, hv₀_o⟩ := hv00_out
          refine ⟨v₀, hv₀_c, ?_⟩
          rintro (hon | ⟨_, _, x, hlabx, hinx⟩)
          · obtain ⟨p, h1, _, _, _, hvp⟩ := hH_box v₀ hon
            exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
              (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hv₀_c hvp
          · exact Γ.not_insideFlag_of_not_inClosedInner hv₀_o hlabx (hH_in₀ x hinx)
        have hOuter := W.not_inClosedInner_outside_ambient_rect hH (ar_lo := 3) (ar_hi := q) (ac_lo := 2) (ac_hi := q + 1)
          (by omega) (by omega) (by omega) (by omega) hH_box hv0_out_H
        -- Generic lifting of `SameFaceSide H a b` (with `InsideFlag H a`) to `SameFaceSide C' a b`
        -- whenever no flag `z` with `¬ OnCycle H z ∧ InsideFlag H z` lies on `C'`.
        have hlift_sf : ∀ (C' : List (Fin Γ.map.F)),
            (∀ z, ¬ Γ.map.toMap.OnCycle H z → Γ.InsideFlag H z → ¬ Γ.map.toMap.OnCycle C' z) →
            ∀ a b, Γ.map.toMap.SameFaceSide H a b → Γ.InsideFlag H a →
              Γ.map.toMap.SameFaceSide C' a b := by
          intro C' hno a b hab
          induction hab with
          | refl _ => intro _; exact .refl _
          | symm u v huv ih' => intro hv; exact (ih' (fun h => hv (.trans _ _ _ h huv))).symm
          | trans u v t huv _ ih1 ih2 =>
            intro hu; exact .trans _ _ _ (ih1 hu) (ih2 (fun h => hu (.trans _ _ _ h huv.symm)))
          | rel u v huv =>
            intro hu
            rcases huv with hf | ⟨rfl, hnotu⟩
            · exact .rel _ _ (Or.inl hf)
            · exact .rel _ _ (Or.inr ⟨rfl, hno u hnotu hu⟩)
        obtain ⟨x_w, hlab_w, hxw_in⟩ := Γ.exists_insideFlag_of_onCycleVert hH ((hHon w).mpr hw)
        rcases hv_in with ⟨_, _, x_v, hlab_v, hxv_in⟩
        have hsf_H : Γ.map.toMap.SameFaceSide H x_w x_v := Γ.sameFaceSide_of_insideFlags hH hxw_in hxv_in
        -- No flag in `InsideFlag H \ OnCycle H` lies on `LeftC`.
        have hno_LC : ∀ z, ¬ Γ.map.toMap.OnCycle H z → Γ.InsideFlag H z → ¬ Γ.map.toMap.OnCycle LeftC z := by
          intro z hnot hinz hzLC
          rcases hLC_edges z hzLC with ⟨e, heP, hfz⟩ | ⟨u, hlabu, p, hpout, hup⟩
          · obtain ⟨m, hm, rfl⟩ := walk_edge_to_idx P_L heP
            exact hcutL ⟨m, hm, z, hfz, hnot, hinz⟩
          · exact Γ.not_insideFlag_of_not_inClosedInner (hOuter p (by omega) u hup) hlabu hinz
        have hno_RC : ∀ z, ¬ Γ.map.toMap.OnCycle H z → Γ.InsideFlag H z → ¬ Γ.map.toMap.OnCycle RightC z := by
          intro z hnot hinz hzRC
          rcases hRC_edges z hzRC with ⟨e, heP, hfz⟩ | ⟨u, hlabu, p, hpout, hup⟩
          · obtain ⟨m, hm, rfl⟩ := walk_edge_to_idx P_R heP
            exact hcutR ⟨m, hm, z, hfz, hnot, hinz⟩
          · exact Γ.not_insideFlag_of_not_inClosedInner (hOuter p (by omega) u hup) hlabu hinz
        have hcw_ge : c_L.1 ≤ c_w.1 := by
          by_contra hlt
          have hsf_L := hlift_sf LeftC hno_LC x_w x_v hsf_H hxw_in
          have hxv_out : Γ.map.toMap.SameFaceSide LeftC Γ.outerFace x_v := by
            by_contra hin
            exact Γ.not_insideFlag_of_not_inClosedInner 
              (hLC_right r_s c_s hr_s1 hr_s2 hc_s1 v_star hv_cell).2 hlab_v hin
          have hxw_in_L : Γ.InsideFlag LeftC x_w :=
            Γ.inStrictInner_forall hLC_real.1 (hLC_left r_w c_w (by omega) (by omega) (by omega) w hwc).1 hlab_w
          exact hxw_in_L (.trans _ _ _ hxv_out hsf_L.symm)
        have hcw_le : c_w.1 ≤ c_R.1 := by
          by_contra hgt
          have hsf_R := hlift_sf RightC hno_RC x_w x_v hsf_H hxw_in
          have hxv_out : Γ.map.toMap.SameFaceSide RightC Γ.outerFace x_v := by
            by_contra hin
            exact Γ.not_insideFlag_of_not_inClosedInner 
              (hRC_left r_s c_s hr_s1 hr_s2 hc_s2 v_star hv_cell).2 hlab_v hin
          have hxw_in_R : Γ.InsideFlag RightC x_w :=
            Γ.inStrictInner_forall hRC_real.1 (hRC_right r_w c_w (by omega) (by omega) (by omega) w hwc).1 hlab_w
          exact hxw_in_R (.trans _ _ _ hxv_out hsf_R.symm)
        exact ⟨r_w, c_w, hrw1, hrw2, hcw_ge, hcw_le, hwc⟩

/-! ## Step 3: Direct 4-wall concentric-cycle theorem (`exists_concentric_cycles_of_crossing_paths`) -/

/-- Helper: given a simple chord `R` of `(L, M)` between `L[idx₁]` and `L[idx₂]` (`idx₁ < idx₂`),
with `2 ≤ R.length`, all internal vertices in `InStrictInner M`, and any other simple path `S`
disjoint from `R` whose internal vertices lie in `InStrictInner M`, with `2 ≤ S.length`, and whose
endpoints lie at `L[iS], L[jS]`:
1. `iS` and `jS` CANNOT alternate with `idx₁, idx₂` (both lie in `[idx₁, idx₂]` or both outside `(idx₁, idx₂)`).
2. If `S`'s first endpoint `L[iS]` lies strictly inside `(idx₁, idx₂)`, then ALL internal vertices
   of `S` lie in `InStrictInner C₁` (disjoint from `InClosedInner C₂`).
3. If `S`'s first endpoint `L[iS]` lies strictly outside `[idx₁, idx₂]` (`iS < idx₁ ∨ idx₂ < iS`),
   then ALL internal vertices of `S` lie in `InStrictInner C₂` (disjoint from `InClosedInner C₁`). -/
private theorem chord_split_path_side {Γ : PlaneGraph}
    {L : List ℕ} {M C₁ C₂ : List (Fin Γ.map.F)} {L₁ L₂ : List ℕ}
    (hL : Γ.IsVertexCycle L) (hM : Γ.IsRealCycle M)
    (hC₁ : Γ.IsRealCycle C₁) (hC₂ : Γ.IsRealCycle C₂)
    (hMon : ∀ v, Γ.OnCycleVert M v ↔ v ∈ L)
    (hC₁on : ∀ v, Γ.OnCycleVert C₁ v ↔ v ∈ L₁)
    (hC₂on : ∀ v, Γ.OnCycleVert C₂ v ↔ v ∈ L₂)
    {idx₁ idx₂ : ℕ} (h12 : idx₁ < idx₂) (h2 : idx₂ < L.length)
    {R_verts : List ℕ}
    (hR1 : L[idx₁]'(by omega) ∈ R_verts) (hR2 : L[idx₂]'h2 ∈ R_verts)
    (hL₁m : ∀ v, v ∈ L₁ ↔ (∃ (k : ℕ) (_ : k ≤ idx₂), idx₁ ≤ k ∧ v = L[k]'(by omega)) ∨ v ∈ R_verts)
    (hL₂m : ∀ v, v ∈ L₂ ↔ (∃ (k : ℕ) (hk : k < L.length), (k ≤ idx₁ ∨ idx₂ ≤ k) ∧ v = L[k]'hk) ∨ v ∈ R_verts)
    (hsub₁ : ∀ x, Γ.InsideFlag C₁ x → Γ.InsideFlag M x)
    (hsub₂ : ∀ x, Γ.InsideFlag C₂ x → Γ.InsideFlag M x)
    (hcov : ∀ x, Γ.InsideFlag M x → Γ.InsideFlag C₁ x ∨ Γ.InsideFlag C₂ x)
    (hdisj : ∀ x, ¬ (Γ.InsideFlag C₁ x ∧ Γ.InsideFlag C₂ x))
    {uS vS : ℕ} (S : Γ.adj.Walk uS vS) (hS_len : 2 ≤ S.length)
    (hS_disj : ∀ x ∈ S.support, x ∉ R_verts)
    (hS_int : ∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
      Γ.InStrictInner M (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    {iS jS : ℕ} (hiS : iS < L.length) (hjS : jS < L.length)
    (huS_eq : L[iS]'hiS = uS) (hvS_eq : L[jS]'hjS = vS) :
    ((idx₁ < iS ∧ iS < idx₂) →
      (idx₁ < jS ∧ jS < idx₂) ∧
      ∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
        Γ.InStrictInner C₁ (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
        ¬ Γ.InClosedInner C₂ (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) ∧
    ((iS < idx₁ ∨ idx₂ < iS) →
      (jS < idx₁ ∨ idx₂ < jS) ∧
      ∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
        Γ.InStrictInner C₂ (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
        ¬ Γ.InClosedInner C₁ (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) := by
  have hnd := List.nodup_iff_injective_getElem.mp hL.2.1
  have hnot_str_M : ∀ (C' : List (Fin Γ.map.F)), Γ.IsRealCycle C' →
      (∀ x, Γ.InsideFlag C' x → Γ.InsideFlag M x) → ∀ v, Γ.OnCycleVert M v → ¬ Γ.InStrictInner C' v := by
    intro C' hC' hsub' v ⟨c0, hc0, hlc0⟩ hstr
    have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hM.1
    rcases htwo.2.2 c0 hc0 Γ.outerFace with hout | hout
    · exact hsub' c0 (Γ.inStrictInner_forall hC'.1 hstr hlc0) hout
    · exact hsub' (Γ.map.t2 c0) (Γ.inStrictInner_forall hC'.1 hstr ((Γ.map_valid.1.2.1 c0).2.trans hlc0)) hout
  -- All internal vertices of `S` avoid `C₁` and `C₂`.
  have hS_int_av : ∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
      ¬ Γ.OnCycleVert C₁ (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
      ¬ Γ.OnCycleVert C₂ (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro k hk hk0 hkL
    have hstr := hS_int k hk hk0 hkL
    have hnotL : S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ L := fun h => hstr.2.1 ((hMon _).mpr h)
    have hnotR : S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ R_verts := hS_disj _ (List.getElem_mem _)
    constructor
    · intro hon
      rcases (hL₁m _).mp ((hC₁on _).mp hon) with ⟨m, _, _, hm⟩ | hm
      · exact hnotL (hm ▸ List.getElem_mem _)
      · exact hnotR hm
    · intro hon
      rcases (hL₂m _).mp ((hC₂on _).mp hon) with ⟨m, hm', _, hm⟩ | hm
      · exact hnotL (hm ▸ List.getElem_mem hm')
      · exact hnotR hm
  -- All internal vertices of `S` lie in the SAME half `C₁` or `C₂`!
  have hS_same_half :
      (∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
        Γ.InStrictInner C₁ (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) ∨
      (∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
        Γ.InStrictInner C₂ (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) := by
    have h1_in := hS_int 1 (by omega) (by omega) (by omega)
    have h1_av := hS_int_av 1 (by omega) (by omega) (by omega)
    rcases h1_in with ⟨hn1, _, x1, hlab1, hinx1⟩
    have htrans : ∀ (C' : List (Fin Γ.map.F)), Γ.IsRealCycle C' →
        (∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
          ¬ Γ.OnCycleVert C' (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) →
        Γ.InStrictInner C' (S.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
        ∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
          Γ.InStrictInner C' (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      intro C' hC' hav h1 k hk hk0 hkL
      set sl := walkSlice S 1 k (by omega) hk
      have hsl_av : ∀ z ∈ sl.2.2.support, ¬ Γ.OnCycleVert C' z := fun z hz => by
        obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff S 1 k (by omega) hk z).mp hz
        exact hav m hm (by omega) (by omega)
      have hiff := Γ.inStrictInner_iff_of_walk_avoiding hC'.1 sl.2.2 hsl_av
      dsimp only [sl] at hiff
      rw [walkSlice_snd, walkSlice_fst] at hiff
      exact hiff.mp h1
    rcases hcov x1 hinx1 with h1C₁ | h1C₂
    · left; exact htrans C₁ hC₁ (fun k hk h1 h2 => (hS_int_av k hk h1 h2).1) ⟨hn1, h1_av.1, x1, hlab1, h1C₁⟩
    · right; exact htrans C₂ hC₂ (fun k hk h1 h2 => (hS_int_av k hk h1 h2).2) ⟨hn1, h1_av.2, x1, hlab1, h1C₂⟩
  -- Endpoints `uS, vS` lie on whichever half contains `S`'s interior.
  have hends_on : ∀ (C' : List (Fin Γ.map.F)) (L' : List ℕ), Γ.IsRealCycle C' →
      (∀ v, Γ.OnCycleVert C' v ↔ v ∈ L') → (∀ x, Γ.InsideFlag C' x → Γ.InsideFlag M x) →
      (∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
        Γ.InStrictInner C' (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) →
      uS ∈ L' ∧ vS ∈ L' := by
    intro C' L' hC' hC'on hsub' hall
    have h1 := hall 1 (by omega) (by omega) (by omega)
    have hL1 := hall (S.length - 1) (by omega) (by omega) (by omega)
    have hadj0 : Γ.adj.Adj (S.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) uS := by
      have := walk_step_adj S 0 (by omega); rw [walk_support_zero] at this; exact this.symm
    have hadjL : Γ.adj.Adj (S.support[S.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) vS := by
      have := walk_step_adj S (S.length - 1) (by omega)
      have heq : S.length - 1 + 1 = S.length := by omega
      simpa only [heq, walk_support_last] using this
    constructor
    · exact (hC'on uS).mp ((Γ.adj_closedInner_of_strictInner hC'.1 h1 hadj0).resolve_right
        (hnot_str_M C' hC' hsub' uS ((hMon uS).mpr (huS_eq ▸ List.getElem_mem hiS))))
    · exact (hC'on vS).mp ((Γ.adj_closedInner_of_strictInner hC'.1 hL1 hadjL).resolve_right
        (hnot_str_M C' hC' hsub' vS ((hMon vS).mpr (hvS_eq ▸ List.getElem_mem hjS))))
  have huS_notR : uS ∉ R_verts := hS_disj uS (SimpleGraph.Walk.start_mem_support S)
  have hvS_notR : vS ∉ R_verts := hS_disj vS (SimpleGraph.Walk.end_mem_support S)
  have hdisj_in : ∀ (C_a C_b : List (Fin Γ.map.F)), Γ.IsRealCycle C_a →
      (∀ x, ¬ (Γ.InsideFlag C_a x ∧ Γ.InsideFlag C_b x)) →
      ∀ v, Γ.InStrictInner C_a v → ¬ Γ.OnCycleVert C_b v → ¬ Γ.InClosedInner C_b v := by
    intro C_a C_b hCa hd v hva hnotb hcl
    rcases hcl with hon | ⟨_, _, x, hlabx, hinb⟩
    · exact hnotb hon
    · exact hd x ⟨Γ.inStrictInner_forall hCa.1 hva hlabx, hinb⟩
  constructor
  · intro ⟨h1, h2'⟩
    have hall1 : ∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
        Γ.InStrictInner C₁ (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      rcases hS_same_half with hC1 | hC2
      · exact hC1
      · exfalso
        have hu2 := (hends_on C₂ L₂ hC₂ hC₂on hsub₂ hC2).1
        rcases (hL₂m uS).mp hu2 with ⟨m, hm, hmrng, heq⟩ | hm
        · have := Fin.mk.inj (hnd (a₁ := ⟨iS, hiS⟩) (a₂ := ⟨m, hm⟩) (huS_eq.trans heq)); omega
        · exact huS_notR hm
    have hv1 := (hends_on C₁ L₁ hC₁ hC₁on hsub₁ hall1).2
    have hj_rng : idx₁ < jS ∧ jS < idx₂ := by
      rcases (hL₁m vS).mp hv1 with ⟨m, hm2, hm1, heq⟩ | hm
      · have hmeq := Fin.mk.inj (hnd (a₁ := ⟨jS, hjS⟩) (a₂ := ⟨m, by omega⟩) (hvS_eq.trans heq))
        have hne1 : jS ≠ idx₁ := fun h => hvS_notR (hvS_eq ▸ h ▸ hR1)
        have hne2 : jS ≠ idx₂ := fun h => hvS_notR (hvS_eq ▸ h ▸ hR2)
        omega
      · exact absurd hm hvS_notR
    exact ⟨hj_rng, fun k hk hk0 hkL =>
      ⟨hall1 k hk hk0 hkL, hdisj_in C₁ C₂ hC₁ hdisj _ (hall1 k hk hk0 hkL) (hS_int_av k hk hk0 hkL).2⟩⟩
  · intro hout
    have hall2 : ∀ (k : ℕ) (hk : k ≤ S.length), 0 < k → k < S.length →
        Γ.InStrictInner C₂ (S.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      rcases hS_same_half with hC1 | hC2
      · exfalso
        have hu1 := (hends_on C₁ L₁ hC₁ hC₁on hsub₁ hC1).1
        rcases (hL₁m uS).mp hu1 with ⟨m, hm2, hm1, heq⟩ | hm
        · have := Fin.mk.inj (hnd (a₁ := ⟨iS, hiS⟩) (a₂ := ⟨m, by omega⟩) (huS_eq.trans heq)); omega
        · exact huS_notR hm
      · exact hC2
    have hv2 := (hends_on C₂ L₂ hC₂ hC₂on hsub₂ hall2).2
    have hj_rng : jS < idx₁ ∨ idx₂ < jS := by
      rcases (hL₂m vS).mp hv2 with ⟨m, hm, hmrng, heq⟩ | hm
      · have hmeq := Fin.mk.inj (hnd (a₁ := ⟨jS, hjS⟩) (a₂ := ⟨m, hm⟩) (hvS_eq.trans heq))
        have hne1 : jS ≠ idx₁ := fun h => hvS_notR (hvS_eq ▸ h ▸ hR1)
        have hne2 : jS ≠ idx₂ := fun h => hvS_notR (hvS_eq ▸ h ▸ hR2)
        omega
      · exact absurd hm hvS_notR
    exact ⟨hj_rng, fun k hk hk0 hkL =>
      ⟨hall2 k hk hk0 hkL, hdisj_in C₂ C₁ hC₂ (fun x ⟨a, b⟩ => hdisj x ⟨b, a⟩) _
        (hall2 k hk hk0 hkL) (hS_int_av k hk hk0 hkL).1⟩⟩

/-- **Direct 4-wall concentric-cycle theorem**: from `2 * r + 3` pairwise vertex-disjoint simple
paths `Q 0, …, Q (2 * r + 2)` staying in rows `[r_lo, r_hi]` (`0 < r_lo ≤ r_hi < q - 1`) and
`2 * r + 4` alternate oriented columns `P 0, …, P (2 * r + 3)` (strictly increasing with gap ≥ 2),
such that every `Q a` intersects `P 0` and `P (2 * r + 3)`:
There exist a vertex `v_star` (on some `Q a` and avoiding every `P m`) and `r + 1` concentric real
cycles `C 0, …, C r` enclosing `v_star`, all supported inside `(⋃ a, Q a) ∪ (⋃ m, P m)` and inside
the rectangle `[r_lo, r_hi] × [j 0, j (2 * r + 3)]`. -/
public theorem exists_concentric_cycles_of_crossing_paths {Γ : PlaneGraph} {q : ℕ}
    (W : Workspace Γ q) (hq : 3 ≤ q) (r : ℕ)
    {r_lo r_hi : ℕ} (hr_lo : 0 < r_lo) (hr_le : r_lo ≤ r_hi) (hr_hi : r_hi + 1 < q)
    (j : Fin (2 * r + 4) → Fin q)
    (hj0 : 0 < (j ⟨0, by omega⟩).1)
    (hj_last : (j ⟨2 * r + 3, by omega⟩).1 + 1 < q)
    (hj_gap : ∀ (m : ℕ) (hm : m + 1 < 2 * r + 4),
      (j ⟨m, by omega⟩).1 + 1 < (j ⟨m + 1, hm⟩).1)
    {uP vP : Fin (2 * r + 4) → ℕ}
    (P : ∀ m : Fin (2 * r + 4), Γ.adj.Walk (uP m) (vP m))
    (hP : ∀ m : Fin (2 * r + 4), W.IsOrientedColumn (by omega) (j m) (P m))
    {uQ vQ : Fin (2 * r + 3) → ℕ}
    (Q : ∀ a : Fin (2 * r + 3), Γ.adj.Walk (uQ a) (vQ a))
    (hQ_path : ∀ a, (Q a).IsPath)
    (hQ_disj : ∀ a b, a ≠ b → ∀ x, x ∈ (Q a).support → x ∉ (Q b).support)
    (hQ_rows : ∀ a, ∀ x ∈ (Q a).support, ∃ rw cl : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ x ∈ W.cell rw cl)
    (hQ_hit0 : ∀ a, ∃ x ∈ (Q a).support, x ∈ (P ⟨0, by omega⟩).support)
    (hQ_hitLast : ∀ a, ∃ x ∈ (Q a).support, x ∈ (P ⟨2 * r + 3, by omega⟩).support) :
    ∃ (v_star : ℕ) (C : Fin (r + 1) → List (Fin Γ.map.F)),
      (∃ a : Fin (2 * r + 3), v_star ∈ (Q a).support) ∧
      (∀ m : Fin (2 * r + 4), v_star ∉ (P m).support) ∧
      (∃ (rw cl : Fin q), r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧
        (j ⟨0, by omega⟩).1 < cl.1 ∧ cl.1 < (j ⟨2 * r + 3, by omega⟩).1 ∧
        v_star ∈ W.cell rw cl) ∧
      Γ.IsConcentric r C ∧
      Γ.InStrictInner (C ⟨0, by omega⟩) v_star ∧
      (∀ k : Fin (r + 1), ∀ v, Γ.OnCycleVert (C k) v →
        (∃ a : Fin (2 * r + 3), v ∈ (Q a).support) ∨
        (∃ m : Fin (2 * r + 4), v ∈ (P m).support)) ∧
      (∀ k : Fin (r + 1), ∀ v, Γ.OnCycleVert (C k) v →
        ∃ (rw cl : Fin q), r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧
          (j ⟨0, by omega⟩).1 ≤ cl.1 ∧ cl.1 ≤ (j ⟨2 * r + 3, by omega⟩).1 ∧
          v ∈ W.cell rw cl) ∧
      (∀ k : Fin (r + 1), ∀ v ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩,
        ¬ Γ.InClosedInner (C k) v) := by
  classical
  -- Monotonicity of `j`: for `m₁ < m₂`, `(j m₁).1 + 1 < (j m₂).1`!
  have hj_mono : ∀ (m₁ m₂ : Fin (2 * r + 4)), m₁.1 < m₂.1 → (j m₁).1 + 1 < (j m₂).1 := by
    intro m₁ m₂ hlt
    suffices h : ∀ (d : ℕ) (a : ℕ) (ha : a + d < 2 * r + 4), 0 < d →
        (j ⟨a, by omega⟩).1 + 1 < (j ⟨a + d, ha⟩).1 by
      have h1 : (⟨m₁.1, by omega⟩ : Fin (2 * r + 4)) = m₁ := Fin.ext rfl
      have h2 : (⟨m₁.1 + (m₂.1 - m₁.1), by omega⟩ : Fin (2 * r + 4)) = m₂ := Fin.ext (by dsimp only; omega)
      have hres := h (m₂.1 - m₁.1) m₁.1 (by omega) (by omega)
      rwa [h1, h2] at hres
    intro d
    induction d with
    | zero => intro _ _ h0; omega
    | succ d ih =>
      intro a ha _
      by_cases hd0 : d = 0
      · subst hd0; exact hj_gap a ha
      · have h1 := ih a (by omega) (by omega)
        have h2 := hj_gap (a + d) (by omega)
        have h3 : (⟨a + (d + 1), ha⟩ : Fin (2 * r + 4)) = ⟨a + d + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [h3]; omega
  let c0 := j ⟨0, by omega⟩
  let cL := j ⟨2 * r + 3, by omega⟩
  let P0 := P ⟨0, by omega⟩
  let PL := P ⟨2 * r + 3, by omega⟩
  have h0L_gap : c0.1 + 1 < cL.1 := hj_mono ⟨0, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega)
  -- Build the outer strip cycle `(L_D, D)` between `P0` and `PL`!
  obtain ⟨L_D, D, M, hLD_cyc, hD_real, ⟨hD_len, hD_lab⟩, hD_on, hM_lt, hv00_out_D, hD_in_strip,
      hLD_int_row, hPL_in_D, hPL_ord_D, hPR_in_D, hPR_ord_D⟩ :=
    W.exists_column_strip_cycle hq c0 cL hj0 h0L_gap hj_last P0 (hP ⟨0, by omega⟩) PL (hP ⟨2 * r + 3, by omega⟩)
  -- Trim each `Q a` to a minimal subpath `R_raw a` connecting `P0` to `PL`!
  have hdisj_P0_PL : Disjoint {v | v ∈ P0.support} {v | v ∈ PL.support} := by
    rw [Set.disjoint_left]; intro v h1 h2
    obtain ⟨r1, hr1⟩ := (hP ⟨0, by omega⟩).1.2.1 v h1
    obtain ⟨r2, hr2⟩ := (hP ⟨2 * r + 3, by omega⟩).1.2.1 v h2
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
      (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hr1 hr2
  have hex_R : ∀ a : Fin (2 * r + 3),
      ∃ (u w : ℕ) (R : Γ.adj.Walk u w),
        u ∈ P0.support ∧ w ∈ PL.support ∧ R.IsPath ∧
        (∀ x ∈ R.support, x ∈ (Q a).support) ∧
        (∀ k (hk : k ≤ R.length), 0 < k → k < R.length →
          R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ P0.support ∧
          R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ PL.support) := fun a =>
    exists_minimal_connecting_subpath (Q a) (hQ_path a) {v | v ∈ P0.support} {v | v ∈ PL.support}
      hdisj_P0_PL (hQ_hit0 a) (hQ_hitLast a)
  obtain ⟨uR, wR, R, hR_spec⟩ :
      ∃ (uR wR : Fin (2 * r + 3) → ℕ) (R : ∀ a : Fin (2 * r + 3), Γ.adj.Walk (uR a) (wR a)),
        ∀ a : Fin (2 * r + 3),
          uR a ∈ P0.support ∧ wR a ∈ PL.support ∧ (R a).IsPath ∧
          (∀ x ∈ (R a).support, x ∈ (Q a).support) ∧
          (∀ k (hk : k ≤ (R a).length), 0 < k → k < (R a).length →
            (R a).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ P0.support ∧
            (R a).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ PL.support) :=
    ⟨fun a => (hex_R a).choose, fun a => (hex_R a).choose_spec.choose,
      fun a => (hex_R a).choose_spec.choose_spec.choose,
      fun a => (hex_R a).choose_spec.choose_spec.choose_spec⟩
  -- Extract positions `pos0 a` on `P0` and `posL a` on `PL`, plus `iD a < M ≤ jD a` on `L_D`.
  have hR_pos0 : ∀ a, ∃ (k : ℕ) (hk : k ≤ P0.length) (rw : Fin q),
      r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ uR a ∈ W.cell rw c0 ∧
      P0.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = uR a := by
    intro a
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (hR_spec a).1
    obtain ⟨rw, cl, hr1, hr2, hcell⟩ := hQ_rows a (uR a) ((hR_spec a).2.2.2.1 _ (SimpleGraph.Walk.start_mem_support _))
    obtain ⟨rw', hcell'⟩ := (hP ⟨0, by omega⟩).1.2.1 (uR a) (hR_spec a).1
    have hcl : cl = c0 := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ (by intro h; exact hne (congrArg Prod.snd h))) hcell hcell'
    exact ⟨k, by rw [SimpleGraph.Walk.length_support] at hk; omega, rw, hr1, hr2, hcl ▸ hcell, hkeq⟩
  have hR_posL : ∀ a, ∃ (k : ℕ) (hk : k ≤ PL.length) (rw : Fin q),
      r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ wR a ∈ W.cell rw cL ∧
      PL.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = wR a := by
    intro a
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (hR_spec a).2.1
    obtain ⟨rw, cl, hr1, hr2, hcell⟩ := hQ_rows a (wR a) ((hR_spec a).2.2.2.1 _ (SimpleGraph.Walk.end_mem_support _))
    obtain ⟨rw', hcell'⟩ := (hP ⟨2 * r + 3, by omega⟩).1.2.1 (wR a) (hR_spec a).2.1
    have hcl : cl = cL := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ (by intro h; exact hne (congrArg Prod.snd h))) hcell hcell'
    exact ⟨k, by rw [SimpleGraph.Walk.length_support] at hk; omega, rw, hr1, hr2, hcl ▸ hcell, hkeq⟩
  -- For every `a`, `2 ≤ (R a).length`, every internal vertex lies in `InStrictInner D`, and `R a` is a valid chord of `D`!
  have hR_len_ge2 : ∀ a, 2 ≤ (R a).length := by
    intro a
    obtain ⟨_, _, ru, _, _, hru, _⟩ := hR_pos0 a
    obtain ⟨_, _, rw, _, _, hrw, _⟩ := hR_posL a
    by_contra hlt
    have hle1 : (R a).length ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have huw : uR a = wR a :=
        (walk_support_zero (R a)).symm.trans
          ((by congr 1; exact h0.symm :
            (R a).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            (R a).support[(R a).length]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans
            (walk_support_last (R a)))
      exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
        (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hru (huw ▸ hrw)
    · have hadj : Γ.adj.Adj (uR a) (wR a) := by
        have := walk_step_adj (R a) 0 (by omega)
        rw [walk_support_zero] at this
        have h1' : (R a).support[1]'(by rw [SimpleGraph.Walk.length_support]; omega) = wR a := by
          simpa only [h1] using walk_support_last (R a)
        rwa [h1'] at this
      rcases W.observation_10_1 ru c0 hru hadj with ⟨r', c', h', _, hdj⟩ | ⟨_, hnot⟩
      · have heq : (r', c') = (rw, cL) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h' hrw
        rcases Prod.mk.inj heq with ⟨_, rfl⟩
        rcases Int.natAbs_eq ((c0.1 : ℤ) - cL.1) with hp | hn <;> omega
      · exact absurd (W.cell_sub_verts _ _ hrw) hnot
  have hR_int_in_D : ∀ a (k : ℕ) (hk : k ≤ (R a).length), 0 < k → k < (R a).length →
      Γ.InStrictInner D ((R a).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro a k hk hk0 hkL
    obtain ⟨_, _, ru, _, _, hru, _⟩ := hR_pos0 a
    obtain ⟨_, _, rw, _, _, hrw, _⟩ := hR_posL a
    have hR_W : ∀ x ∈ (R a).support, ∃ rw cl : Fin q, x ∈ W.cell rw cl := fun x hx => by
      obtain ⟨rw', cl', _, _, hc⟩ := hQ_rows a x ((hR_spec a).2.2.2.1 x hx); exact ⟨rw', cl', hc⟩
    -- Hit column `c0 + 1` strictly between `c0` and `cL`!
    obtain ⟨z, rz, hzR, hzc⟩ := walk_hits_col_between W (R a) hR_W hru hrw ⟨c0.1 + 1, by omega⟩
      (by dsimp only; omega) (by dsimp only; omega)
    obtain ⟨rz', cz', hrz1, hrz2, hzc'⟩ := hQ_rows a z ((hR_spec a).2.2.2.1 z hzR)
    have hreq : (rz, ⟨c0.1 + 1, by omega⟩) = (rz', cz') := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hzc hzc'
    rcases Prod.mk.inj hreq with ⟨rfl, _⟩
    have hz_in : Γ.InStrictInner D z :=
      hD_in_strip rz ⟨c0.1 + 1, by omega⟩ (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega) z hzc
    obtain ⟨kz, hkz, hz_eq⟩ := List.mem_iff_getElem.mp hzR
    have hkz_le : kz ≤ (R a).length := by rw [SimpleGraph.Walk.length_support] at hkz; omega
    have hkz0 : 0 < kz := Nat.pos_of_ne_zero fun h => by
      subst h
      have hz_u : z = uR a := hz_eq.symm.trans (walk_support_zero (R a))
      exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
        (by intro h'; have := congrArg (fun p => p.2.1) h'; dsimp only at this; omega)) hzc (hz_u ▸ hru)
    have hkzL : kz < (R a).length := Nat.lt_of_le_of_ne hkz_le fun h => by
      subst h
      have hz_w : z = wR a := hz_eq.symm.trans (walk_support_last (R a))
      exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
        (by intro h'; have := congrArg (fun p => p.2.1) h'; dsimp only at this; omega)) hzc (hz_w ▸ hrw)
    let lo := min k kz; let hi := max k kz
    set sl := walkSlice (R a) lo hi min_le_max (max_le hk hkz_le)
    have hsl_av : ∀ x ∈ sl.2.2.support, ¬ Γ.OnCycleVert D x := by
      intro x hx hxD
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff (R a) lo hi min_le_max (max_le hk hkz_le) x).mp hx
      obtain ⟨rm, cm, hrm1, hrm2, hmc⟩ := hQ_rows a _ ((hR_spec a).2.2.2.1 _ (List.getElem_mem _))
      have hnotP := (hR_spec a).2.2.2.2 m hm (by omega) (by omega)
      rcases hLD_int_row _ ((hD_on _).mp hxD) rm cm (by omega) (by omega) hmc with ⟨_, hP0m⟩ | ⟨_, hPLm⟩
      · exact hnotP.1 hP0m
      · exact hnotP.2 hPLm
    have hiff := Γ.inStrictInner_iff_of_walk_avoiding hD_real.1 sl.2.2 hsl_av
    dsimp only [sl] at hiff
    rw [walkSlice_snd, walkSlice_fst] at hiff
    by_cases hle : k ≤ kz
    · have hlo : lo = k := Nat.min_eq_left hle
      have hhi : hi = kz := Nat.max_eq_right hle
      have hiff' : Γ.InStrictInner D ((R a).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ↔
          Γ.InStrictInner D ((R a).support[kz]'hkz) := by simpa only [hlo, hhi] using hiff
      exact hiff'.mpr (hz_eq.symm ▸ hz_in)
    · have hlo : lo = kz := Nat.min_eq_right (by omega)
      have hhi : hi = k := Nat.max_eq_left (by omega)
      have hiff' : Γ.InStrictInner D ((R a).support[kz]'hkz) ↔
          Γ.InStrictInner D ((R a).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        simpa only [hlo, hhi] using hiff
      exact hiff'.mp (hz_eq.symm ▸ hz_in)
  -- Sort the `2 * r + 3` paths `R a` by their index `pos0 a` along `P0`!
  let pos0 (a : Fin (2 * r + 3)) : ℕ := (hR_pos0 a).choose
  have hpos0_inj : Function.Injective pos0 := by
    intro a b heq
    by_contra hne
    have ha_eq := (hR_pos0 a).choose_spec.choose_spec.choose_spec.2.2.2
    have hb_eq := (hR_pos0 b).choose_spec.choose_spec.choose_spec.2.2.2
    have hu_eq : uR a = uR b := by
      rw [← ha_eq, ← hb_eq]; congr 1
    exact hQ_disj a b hne (uR a) ((hR_spec a).2.2.2.1 _ (SimpleGraph.Walk.start_mem_support _))
      (hu_eq ▸ (hR_spec b).2.2.2.1 _ (SimpleGraph.Walk.start_mem_support _))
  -- Rank `a` by `#{b | pos0 b < pos0 a}` to get a bijection `ord : Fin (2 * r + 3) → Fin (2 * r + 3)` with `pos0 (ord s)` strictly increasing!
  let rank0 (a : Fin (2 * r + 3)) : ℕ :=
    ((Finset.univ : Finset (Fin (2 * r + 3))).filter fun b => pos0 b < pos0 a).card
  have hrank0_lt : ∀ a b, pos0 a < pos0 b → rank0 a < rank0 b := by
    intro a b hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx).2 hlt⟩
  have hrank0_le : ∀ a, rank0 a < 2 * r + 3 := by
    intro a
    have hss : ((Finset.univ : Finset (Fin (2 * r + 3))).filter fun b => pos0 b < pos0 a) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨a, Finset.mem_univ _, fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
    simpa using Finset.card_lt_card hss
  let rankFin (a : Fin (2 * r + 3)) : Fin (2 * r + 3) := ⟨rank0 a, hrank0_le a⟩
  have hrank_inj : Function.Injective rankFin := by
    intro a b h; by_contra hne
    have hv : rank0 a = rank0 b := Fin.mk.inj h
    rcases lt_or_gt_of_ne (fun he => hne (hpos0_inj he)) with hlt | hgt
    · exact absurd hv (ne_of_lt (hrank0_lt a b hlt))
    · exact absurd hv (ne_of_gt (hrank0_lt b a hgt))
  let ordEquiv := (Equiv.ofBijective rankFin ((Fintype.bijective_iff_injective_and_card rankFin).mpr ⟨hrank_inj, rfl⟩)).symm
  let ord : Fin (2 * r + 3) → Fin (2 * r + 3) := ordEquiv
  have hord_inj : Function.Injective ord := ordEquiv.injective
  have hord_mono : ∀ s₁ s₂ : Fin (2 * r + 3), s₁.1 < s₂.1 → pos0 (ord s₁) < pos0 (ord s₂) := by
    intro s₁ s₂ hlt
    have hr1 : rank0 (ord s₁) = s₁.1 := congrArg Fin.val (ordEquiv.symm.apply_symm_apply s₁)
    have hr2 : rank0 (ord s₂) = s₂.1 := congrArg Fin.val (ordEquiv.symm.apply_symm_apply s₂)
    by_contra hge
    have hne : ord s₁ ≠ ord s₂ := fun h => by have := congrArg Fin.val (hord_inj h); omega
    have hgt : pos0 (ord s₂) < pos0 (ord s₁) := lt_of_le_of_ne (by omega) (fun h => hne (hpos0_inj h.symm))
    have := hrank0_lt _ _ hgt; omega
  -- Indices `iD s < M ≤ jD s` on `L_D` of `uR (ord s)` and `wR (ord s)`.
  have hex_iD : ∀ s : Fin (2 * r + 3), ∃ (i : ℕ) (_ : i < M), L_D[i]'(by omega) = uR (ord s) := by
    intro s
    obtain ⟨k, hk, rw, hr1, hr2, hcell, hkeq⟩ := hR_pos0 (ord s)
    obtain ⟨i, _, hiM, higet⟩ := hPL_in_D k hk rw (by omega) (by omega) (hkeq.symm ▸ hcell)
    exact ⟨i, hiM, higet.trans hkeq⟩
  have hex_jD : ∀ s : Fin (2 * r + 3), ∃ (j' : ℕ) (_ : j' < L_D.length), M ≤ j' ∧ L_D[j']'‹_› = wR (ord s) := by
    intro s
    obtain ⟨k, hk, rw, hr1, hr2, hcell, hkeq⟩ := hR_posL (ord s)
    obtain ⟨j', hj', hMj, hjget⟩ := hPR_in_D k hk rw (by omega) (by omega) (hkeq.symm ▸ hcell)
    exact ⟨j', hj', hMj, hjget.trans hkeq⟩
  let iD (s : Fin (2 * r + 3)) : ℕ := (hex_iD s).choose
  let jD (s : Fin (2 * r + 3)) : ℕ := (hex_jD s).choose
  have hiD_lt (s : Fin (2 * r + 3)) : iD s < M := (hex_iD s).choose_spec.choose
  have hiD_len (s : Fin (2 * r + 3)) : iD s < L_D.length := lt_trans (hiD_lt s) hM_lt
  have hiD_eq (s : Fin (2 * r + 3)) : L_D[iD s]'(hiD_len s) = uR (ord s) := (hex_iD s).choose_spec.choose_spec
  have hjD_lt (s : Fin (2 * r + 3)) : jD s < L_D.length := (hex_jD s).choose_spec.choose
  have hjD_ge (s : Fin (2 * r + 3)) : M ≤ jD s := (hex_jD s).choose_spec.choose_spec.1
  have hjD_eq (s : Fin (2 * r + 3)) : L_D[jD s]'(hjD_lt s) = wR (ord s) := (hex_jD s).choose_spec.choose_spec.2
  -- Monotonicity on `L_D`: for `s₁ < s₂`, `iD s₂ < iD s₁ < M` (from `hPL_ord_D`)!
  have hiD_anti : ∀ s₁ s₂ : Fin (2 * r + 3), s₁.1 < s₂.1 →
      iD s₂ < iD s₁ ∧
      ∀ (idx : ℕ) (hidx : idx < L_D.length), iD s₂ ≤ idx → idx ≤ iD s₁ →
        L_D[idx]'hidx ∈ P0.support ∧
        ∃ rw : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ L_D[idx]'hidx ∈ W.cell rw c0 := by
    intro s₁ s₂ hlt
    have hp12 := hord_mono s₁ s₂ hlt
    have hs1 := (hR_pos0 (ord s₁)).choose_spec
    have hs2 := (hR_pos0 (ord s₂)).choose_spec
    obtain ⟨rw1, hrw1a, hrw1b, hcell1, h1eq⟩ := hs1.choose_spec
    obtain ⟨rw2, hrw2a, hrw2b, hcell2, h2eq⟩ := hs2.choose_spec
    obtain ⟨hanti, _, hbet⟩ := hPL_ord_D (pos0 (ord s₁)) (pos0 (ord s₂)) hs1.choose hs2.choose
      rw1 rw2 hp12 (by omega) (by omega) (by omega) (by omega)
      (by rw [h1eq]; exact hcell1) (by rw [h2eq]; exact hcell2)
      (iD s₁) (iD s₂) (hiD_len s₁) (hiD_len s₂)
      ((hiD_eq s₁).trans h1eq.symm) ((hiD_eq s₂).trans h2eq.symm)
    refine ⟨hanti, fun idx hidx h1 h2 => ?_⟩
    obtain ⟨hP, rw, hr1, hr2, hrc⟩ := hbet idx hidx h1 h2
    exact ⟨hP, rw, by omega, by omega, hrc⟩
  -- Helper: cutting `D` by `R (ord s)` gives `(Top_s, Bot_s)` (`C₁, C₂`), AND proves `jD` is strictly increasing!
  have hcut_D : ∀ s : Fin (2 * r + 3),
      ∃ (L₁ L₂ : List ℕ) (C₁ C₂ : List (Fin Γ.map.F)),
        Γ.IsVertexCycle L₁ ∧ Γ.IsVertexCycle L₂ ∧
        Γ.IsRealCycle C₁ ∧ Γ.IsRealCycle C₂ ∧
        (∃ h1 : C₁.length = L₁.length, ∀ (i : ℕ) (hi : i < L₁.length),
          Γ.map.lab (C₁[i]'(h1.symm ▸ hi)) = some (L₁[i]'hi)) ∧
        (∃ h2 : C₂.length = L₂.length, ∀ (i : ℕ) (hi : i < L₂.length),
          Γ.map.lab (C₂[i]'(h2.symm ▸ hi)) = some (L₂[i]'hi)) ∧
        (∀ v, v ∈ L₁ ↔ (∃ (k : ℕ) (_ : k ≤ jD s), iD s ≤ k ∧ v = L_D[k]'(by have := hjD_lt s; omega)) ∨ v ∈ (R (ord s)).support) ∧
        (∀ v, v ∈ L₂ ↔ (∃ (k : ℕ) (hk : k < L_D.length), (k ≤ iD s ∨ jD s ≤ k) ∧ v = L_D[k]'hk) ∨ v ∈ (R (ord s)).support) ∧
        (∀ v, Γ.OnCycleVert C₁ v ↔ v ∈ L₁) ∧
        (∀ v, Γ.OnCycleVert C₂ v ↔ v ∈ L₂) ∧
        (∀ x, Γ.InsideFlag C₁ x → Γ.InsideFlag D x) ∧
        (∀ x, Γ.InsideFlag C₂ x → Γ.InsideFlag D x) ∧
        (∀ x, Γ.InsideFlag D x → Γ.InsideFlag C₁ x ∨ Γ.InsideFlag C₂ x) ∧
        (∀ x, ¬ (Γ.InsideFlag C₁ x ∧ Γ.InsideFlag C₂ x)) ∧
        (∃ hL2 : L₂.length = (L_D.length - (jD s - iD s)) + (R (ord s)).length,
          (∀ (i : ℕ) (hi : i < L_D.length - (jD s - iD s)),
            L₂[i]'(by omega) = L_D[(jD s + i) % L_D.length]'(Nat.mod_lt _ (by have := hLD_cyc.1; omega))) ∧
          (∀ (i : ℕ) (hi : i < (R (ord s)).length),
            L₂[(L_D.length - (jD s - iD s)) + i]'(by omega) =
              (R (ord s)).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega))) := by
    intro s
    have h12 : iD s < jD s := lt_of_lt_of_le (hiD_lt s) (hjD_ge s)
    let γ := (R (ord s)).copy (hiD_eq s).symm (hjD_eq s).symm
    have hγp : γ.IsPath := SimpleGraph.Walk.IsPath.mk' (by simpa [γ, SimpleGraph.Walk.support_copy] using (hR_spec (ord s)).2.2.1.support_nodup)
    have hγ_int : ∀ x ∈ γ.support.tail.dropLast, x ∉ L_D := by
      intro x hx hxL
      rw [SimpleGraph.Walk.support_copy] at hx
      obtain ⟨hxR, hne1, hne2⟩ := (walk_mem_tail_dropLast_iff_ne (R (ord s)) (hR_spec (ord s)).2.2.1).mp hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxR
      have hk_le : k ≤ (R (ord s)).length := by rw [SimpleGraph.Walk.length_support] at hk; omega
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by subst h; exact hne1 (walk_support_zero _)
      have hkL : k < (R (ord s)).length := Nat.lt_of_le_of_ne hk_le fun h => by subst h; exact hne2 (walk_support_last _)
      exact (hR_int_in_D (ord s) k hk_le hk0 hkL).2.1 ((hD_on _).mpr hxL)
    have hγ_edges : ∀ e ∈ γ.edges, ¬ PlaneGraph.vCycleHasEdge L_D e ∧
        ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag D z := by
      intro e he
      have he' : e ∈ (R (ord s)).edges := by simpa [γ, SimpleGraph.Walk.edges_copy] using he
      obtain ⟨k, hk, rfl⟩ := walk_edge_to_idx (R (ord s)) he'
      have hlen2 := hR_len_ge2 (ord s)
      have hin_pt : ∃ u' v', s((R (ord s)).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
          (R (ord s)).support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) = s(u', v') ∧
          Γ.InStrictInner D u' := by
        by_cases hk0 : 0 < k
        · exact ⟨_, _, rfl, hR_int_in_D (ord s) k (by omega) hk0 hk⟩
        · exact ⟨_, _, Sym2.eq_swap, hR_int_in_D (ord s) (k + 1) (by omega) (by omega) (by omega)⟩
      obtain ⟨u', v', huv_eq, hu'_in⟩ := hin_pt
      constructor
      · rintro ⟨i, hi, heL⟩
        have heq := huv_eq.symm.trans heL; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu'_in.2.1 ((hD_on _).mpr (List.getElem_mem hi))
        · exact hu'_in.2.1 ((hD_on _).mpr (List.getElem_mem (Nat.mod_lt (i + 1) (Nat.lt_of_lt_of_le (by decide : 0 < 3) hLD_cyc.1))))
      · rintro z ⟨hreal_z, a, b, ha, hb, hab⟩
        have heq := huv_eq.symm.trans hab; rw [Sym2.eq_iff] at heq
        have hdisj : (Γ.map.lab z = some u' ∧ Γ.map.lab (Γ.map.t0 z) = some v') ∨
            (Γ.map.lab z = some v' ∧ Γ.map.lab (Γ.map.t0 z) = some u') := by
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hb⟩
        exact (Γ.insideFlag_of_endpoint_inStrictInner hD_real.1 hu'_in hreal_z hdisj).2
    obtain ⟨L₁, L₂, C₁, C₂, hL₁, hL₂, hC₁, hC₂, h1l, h2l, hL₁m, hL₂m, hC₁on, hC₂on,
        hsub₁, hsub₂, hcov, hdisj, _, _, _, _, _, ⟨hL2len, hL2g1, hL2g2⟩⟩ :=
      Γ.split_realCycle_by_chord hLD_cyc hD_real hD_len hD_lab h12 (hjD_lt s) γ hγp hγ_int
        (fun e he => (hγ_edges e he).1) (fun e he z hz => (hγ_edges e he).2 z hz)
    have hγs : ∀ v, v ∈ γ.support ↔ v ∈ (R (ord s)).support := fun v => by simp [γ, SimpleGraph.Walk.support_copy]
    have hγlen : γ.length = (R (ord s)).length := SimpleGraph.Walk.length_copy _ _ _
    refine ⟨L₁, L₂, C₁, C₂, hL₁, hL₂, hC₁, hC₂, h1l, h2l,
      fun v => by simpa only [hγs] using hL₁m v, fun v => by simpa only [hγs] using hL₂m v,
      hC₁on, hC₂on, hsub₁, hsub₂, hcov, hdisj, hγlen ▸ hL2len, hL2g1, fun i hi => ?_⟩
    simpa only [γ, SimpleGraph.Walk.support_copy] using hL2g2 i (hγlen.symm ▸ hi)
  -- Deduce `jD s₁ < jD s₂` (and `betweenness` on `PL`!) for `s₁ < s₂`!
  have hjD_mono : ∀ s₁ s₂ : Fin (2 * r + 3), s₁.1 < s₂.1 →
      jD s₁ < jD s₂ ∧
      ∀ (idx : ℕ) (hidx : idx < L_D.length), jD s₁ ≤ idx → idx ≤ jD s₂ →
        L_D[idx]'hidx ∈ PL.support ∧
        ∃ rw : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ L_D[idx]'hidx ∈ W.cell rw cL := by
    intro s₁ s₂ hlt
    obtain ⟨L₁, L₂, C₁, C₂, _, _, hC₁, hC₂, _, _, hL₁m, hL₂m, hC₁on, hC₂on, hsub₁, hsub₂, hcov, hdisj, _⟩ := hcut_D s₁
    have hi_anti := (hiD_anti s₁ s₂ hlt).1
    have hne : ord s₂ ≠ ord s₁ := fun h => by have := congrArg Fin.val (hord_inj h); omega
    have hdisj_R : ∀ x ∈ (R (ord s₂)).support, x ∉ (R (ord s₁)).support := fun x hx1 hx2 =>
      hQ_disj _ _ hne x ((hR_spec (ord s₂)).2.2.2.1 x hx1) ((hR_spec (ord s₁)).2.2.2.1 x hx2)
    have hside := chord_split_path_side hLD_cyc hD_real hC₁ hC₂ hD_on hC₁on hC₂on
      (lt_of_lt_of_le (hiD_lt s₁) (hjD_ge s₁)) (hjD_lt s₁)
      ((hiD_eq s₁).symm ▸ SimpleGraph.Walk.start_mem_support _)
      ((hjD_eq s₁).symm ▸ SimpleGraph.Walk.end_mem_support _)
      hL₁m hL₂m hsub₁ hsub₂ hcov hdisj
      (R (ord s₂)) (hR_len_ge2 (ord s₂)) hdisj_R (hR_int_in_D (ord s₂))
      (hiD_len s₂) (hjD_lt s₂) (hiD_eq s₂) (hjD_eq s₂)
    have hj_out : jD s₂ < iD s₁ ∨ jD s₁ < jD s₂ := (hside.2 (Or.inl hi_anti)).1
    have hj_lt : jD s₁ < jD s₂ := hj_out.resolve_left (by have := hiD_lt s₁; have := hjD_ge s₂; omega)
    -- Now get `betweenness` from `hPR_ord_D`!
    obtain ⟨k₁, hk1, rw1, hr1a, hr1b, hcell1, hk1eq⟩ := hR_posL (ord s₁)
    obtain ⟨k₂, hk2, rw2, hr2a, hr2b, hcell2, hk2eq⟩ := hR_posL (ord s₂)
    have hk12 : k₁ < k₂ := by
      by_contra hge
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hgt | heq
      · have hrev := (hPR_ord_D k₂ k₁ hk2 hk1 rw2 rw1 hgt (by omega) (by omega) (by omega) (by omega)
          (hk2eq.symm ▸ hcell2) (hk1eq.symm ▸ hcell1) (jD s₂) (jD s₁) (hjD_lt s₂) (hjD_lt s₁)
          ((hjD_eq s₂).trans hk2eq.symm) ((hjD_eq s₁).trans hk1eq.symm)).2.1
        omega
      · subst heq
        have hw_eq : wR (ord s₂) = wR (ord s₁) := hk2eq.symm.trans hk1eq
        exact hdisj_R (wR (ord s₂)) (SimpleGraph.Walk.end_mem_support _)
          (hw_eq.symm ▸ SimpleGraph.Walk.end_mem_support (R (ord s₁)))
    obtain ⟨_, _, hbet⟩ := hPR_ord_D k₁ k₂ hk1 hk2 rw1 rw2 hk12 (by omega) (by omega) (by omega) (by omega)
      (hk1eq.symm ▸ hcell1) (hk2eq.symm ▸ hcell2) (jD s₁) (jD s₂) (hjD_lt s₁) (hjD_lt s₂)
      ((hjD_eq s₁).trans hk1eq.symm) ((hjD_eq s₂).trans hk2eq.symm)
    refine ⟨hj_lt, fun idx hidx h1 h2 => ?_⟩
    obtain ⟨hPLm, rw, hrw1, hrw2, hrc⟩ := hbet idx hidx h1 h2
    exact ⟨hPLm, rw, by omega, by omega, hrc⟩
  -- Pick `v_star` on `R (ord (r + 1))` in column `(j (r + 1)).1 + 1`!
  let s_mid : Fin (2 * r + 3) := ⟨r + 1, by omega⟩
  have hvs_ex : ∃ (v_star : ℕ) (r_s : Fin q),
      v_star ∈ (R (ord s_mid)).support ∧
      v_star ∈ W.cell r_s ⟨(j ⟨r + 1, by omega⟩).1 + 1, by
        have := hj_mono ⟨r + 1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega); omega⟩ ∧
      r_lo ≤ r_s.1 ∧ r_s.1 ≤ r_hi := by
    obtain ⟨_, _, ru, _, _, hru, _⟩ := hR_pos0 (ord s_mid)
    obtain ⟨_, _, rw, _, _, hrw, _⟩ := hR_posL (ord s_mid)
    have hR_W : ∀ x ∈ (R (ord s_mid)).support, ∃ rw cl : Fin q, x ∈ W.cell rw cl := fun x hx => by
      obtain ⟨rw', cl', _, _, hc⟩ := hQ_rows (ord s_mid) x ((hR_spec (ord s_mid)).2.2.2.1 x hx); exact ⟨rw', cl', hc⟩
    have h1 := hj_mono ⟨0, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp only; omega)
    have h2 := hj_mono ⟨r + 1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega)
    obtain ⟨v_star, r_s, hvsR, hvsc⟩ := walk_hits_col_between W (R (ord s_mid)) hR_W hru hrw
      ⟨(j ⟨r + 1, by omega⟩).1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    obtain ⟨r_s', c_s', hr1, hr2, hvsc'⟩ := hQ_rows (ord s_mid) v_star ((hR_spec (ord s_mid)).2.2.2.1 v_star hvsR)
    have heq : (r_s, ⟨(j ⟨r + 1, by omega⟩).1 + 1, by omega⟩) = (r_s', c_s') := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvsc hvsc'
    rcases Prod.mk.inj heq with ⟨rfl, _⟩
    exact ⟨v_star, r_s, hvsR, hvsc, hr1, hr2⟩
  obtain ⟨v_star, r_s, hvs_Rmid, hvs_cell, hvs_r1, hvs_r2⟩ := hvs_ex
  let c_s : Fin q := ⟨(j ⟨r + 1, by omega⟩).1 + 1, by
    have := hj_mono ⟨r + 1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega); omega⟩
  have hvs_notP : ∀ m : Fin (2 * r + 4), v_star ∉ (P m).support := by
    intro m hm
    obtain ⟨rm, hrm⟩ := (hP m).1.2.1 v_star hm
    have hne_c : c_s.1 ≠ (j m).1 := by
      rcases lt_trichotomy m.1 (r + 1) with hlt | heq | hgt
      · have := hj_mono m ⟨r + 1, by omega⟩ hlt; dsimp only [c_s]; omega
      · have hm_eq : m = ⟨r + 1, by omega⟩ := Fin.ext heq; rw [hm_eq]; dsimp only [c_s]; omega
      · have := hj_mono ⟨r + 1, by omega⟩ m hgt; dsimp only [c_s]; omega
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
      (by intro h; exact hne_c (congrArg (fun p => p.2.1) h))) hvs_cell hrm
  -- For each `k : Fin (r + 1)`, build `Mid_k` and cut by `P (r + 1 - k)` and `P (r + 2 + k)`!
  have hbuild_k : ∀ k : Fin (r + 1),
      ∃ (C_k : List (Fin Γ.map.F)) (Mid_k : List (Fin Γ.map.F)),
        Γ.IsRealCycle C_k ∧ Γ.IsRealCycle Mid_k ∧
        Γ.InStrictInner C_k v_star ∧
        (∀ v, Γ.OnCycleVert C_k v → Γ.InClosedInner Mid_k v) ∧
        (∀ v, Γ.OnCycleVert C_k v →
          v ∈ (R (ord ⟨r - k.1, by omega⟩)).support ∨
          v ∈ (R (ord ⟨r + 2 + k.1, by omega⟩)).support ∨
          v ∈ (P ⟨r + 1 - k.1, by omega⟩).support ∨
          v ∈ (P ⟨r + 2 + k.1, by omega⟩).support) ∧
        (∀ v, Γ.OnCycleVert C_k v →
          ∃ rw cl : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧
            (j ⟨r + 1 - k.1, by omega⟩).1 ≤ cl.1 ∧ cl.1 ≤ (j ⟨r + 2 + k.1, by omega⟩).1 ∧
            v ∈ W.cell rw cl) ∧
        (∀ s' : Fin (2 * r + 3), (s'.1 < r - k.1 ∨ r + 2 + k.1 < s'.1) →
          ∀ v ∈ (R (ord s')).support, ¬ Γ.InClosedInner Mid_k v) ∧
        (∀ v ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner C_k v) := by
    intro k
    let s_top : Fin (2 * r + 3) := ⟨r - k.1, by omega⟩
    let s_bot : Fin (2 * r + 3) := ⟨r + 2 + k.1, by omega⟩
    -- Cut 1: cut `D` by `R (ord s_top)` → `(Top_k, Bot_k)`.
    obtain ⟨L_top, L_bot, Top_k, Bot_k, hLt_cyc, hLb_cyc, hTop_real, hBot_real, _, ⟨hBot_len, hBot_lab⟩,
        hLt_mem, hLb_mem, hTop_on, hBot_on, hsub_top, hsub_bot, hcov_1, hdisj_1,
        ⟨hLb_len, hLb_get1, hLb_get2⟩⟩ := hcut_D s_top
    -- Every `R (ord s')` with `s_top < s'` has all internal vertices in `InStrictInner Bot_k`!
    have hbelow_top : ∀ (s' : Fin (2 * r + 3)), s_top.1 < s'.1 →
        ∀ (m : ℕ) (hm : m ≤ (R (ord s')).length), 0 < m → m < (R (ord s')).length →
          Γ.InStrictInner Bot_k ((R (ord s')).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      intro s' hs' m hm hm0 hmL
      have hi' := (hiD_anti s_top s' hs').1
      have hne : ord s' ≠ ord s_top := fun h => by have := congrArg Fin.val (hord_inj h); omega
      have hdisj' : ∀ x ∈ (R (ord s')).support, x ∉ (R (ord s_top)).support := fun x hx1 hx2 =>
        hQ_disj _ _ hne x ((hR_spec (ord s')).2.2.2.1 x hx1) ((hR_spec (ord s_top)).2.2.2.1 x hx2)
      have hside := chord_split_path_side hLD_cyc hD_real hTop_real hBot_real hD_on hTop_on hBot_on
        (lt_of_lt_of_le (hiD_lt s_top) (hjD_ge s_top)) (hjD_lt s_top)
        ((hiD_eq s_top).symm ▸ SimpleGraph.Walk.start_mem_support _)
        ((hjD_eq s_top).symm ▸ SimpleGraph.Walk.end_mem_support _)
        hLt_mem hLb_mem hsub_top hsub_bot hcov_1 hdisj_1
        (R (ord s')) (hR_len_ge2 (ord s')) hdisj' (hR_int_in_D (ord s'))
        (hiD_len s') (hjD_lt s') (hiD_eq s') (hjD_eq s')
      exact ((hside.2 (Or.inl hi')).2 m hm hm0 hmL).1
    -- Every `R (ord s')` with `s' < s_top` is COMPLETELY outside `InClosedInner Bot_k`!
    have habove_top : ∀ (s' : Fin (2 * r + 3)), s'.1 < s_top.1 →
        ∀ v ∈ (R (ord s')).support, ¬ Γ.InClosedInner Bot_k v := by
      intro s' hs' v hv
      have hi' := (hiD_anti s' s_top hs').1
      have hj' := (hjD_mono s' s_top hs').1
      have hne : ord s' ≠ ord s_top := fun h => by have := congrArg Fin.val (hord_inj h); omega
      have hdisj' : ∀ x ∈ (R (ord s')).support, x ∉ (R (ord s_top)).support := fun x hx1 hx2 =>
        hQ_disj _ _ hne x ((hR_spec (ord s')).2.2.2.1 x hx1) ((hR_spec (ord s_top)).2.2.2.1 x hx2)
      have hside := chord_split_path_side hLD_cyc hD_real hTop_real hBot_real hD_on hTop_on hBot_on
        (lt_of_lt_of_le (hiD_lt s_top) (hjD_ge s_top)) (hjD_lt s_top)
        ((hiD_eq s_top).symm ▸ SimpleGraph.Walk.start_mem_support _)
        ((hjD_eq s_top).symm ▸ SimpleGraph.Walk.end_mem_support _)
        hLt_mem hLb_mem hsub_top hsub_bot hcov_1 hdisj_1
        (R (ord s')) (hR_len_ge2 (ord s')) hdisj' (hR_int_in_D (ord s'))
        (hiD_len s') (hjD_lt s') (hiD_eq s') (hjD_eq s')
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
      have hm_le : m ≤ (R (ord s')).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
      by_cases hm0 : m = 0
      · subst hm0; rw [walk_support_zero]
        have hnot_Lb : uR (ord s') ∉ L_bot := by
          intro h
          rcases (hLb_mem _).mp h with ⟨idx, hidx, hrng, heq⟩ | hRtop
          · have hnd := List.nodup_iff_injective_getElem.mp hLD_cyc.2.1
            have := Fin.mk.inj (hnd (a₁ := ⟨iD s', hiD_len s'⟩) (a₂ := ⟨idx, hidx⟩) ((hiD_eq s').trans heq))
            have := hiD_lt s'; have := hjD_ge s_top; omega
          · exact hdisj' _ (SimpleGraph.Walk.start_mem_support _) hRtop
        rintro (hon | ⟨_, _, x, hlabx, hinx⟩)
        · exact hnot_Lb ((hBot_on _).mp hon)
        · -- `uR (ord s') ∈ OnCycleVert D` cannot lie in `InStrictInner Bot_k`!
          have ⟨c0, hc0, hlc0⟩ : Γ.OnCycleVert D (uR (ord s')) := (hD_on _).mpr ((hiD_eq s') ▸ List.getElem_mem _)
          have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hD_real.1
          rcases htwo.2.2 c0 hc0 Γ.outerFace with hout | hout
          · exact hsub_bot c0 (Γ.inStrictInner_forall hBot_real.1 ⟨⟨x, hlabx⟩, fun h => hnot_Lb ((hBot_on _).mp h), x, hlabx, hinx⟩ hlc0) hout
          · exact hsub_bot (Γ.map.t2 c0) (Γ.inStrictInner_forall hBot_real.1 ⟨⟨x, hlabx⟩, fun h => hnot_Lb ((hBot_on _).mp h), x, hlabx, hinx⟩ ((Γ.map_valid.1.2.1 c0).2.trans hlc0)) hout
      · by_cases hmL : m = (R (ord s')).length
        · subst hmL; rw [walk_support_last]
          have hnot_Lb : wR (ord s') ∉ L_bot := by
            intro h
            rcases (hLb_mem _).mp h with ⟨idx, hidx, hrng, heq⟩ | hRtop
            · have hnd := List.nodup_iff_injective_getElem.mp hLD_cyc.2.1
              have := Fin.mk.inj (hnd (a₁ := ⟨jD s', hjD_lt s'⟩) (a₂ := ⟨idx, hidx⟩) ((hjD_eq s').trans heq))
              have := hiD_lt s_top; have := hjD_ge s'; omega
            · exact hdisj' _ (SimpleGraph.Walk.end_mem_support _) hRtop
          rintro (hon | ⟨_, _, x, hlabx, hinx⟩)
          · exact hnot_Lb ((hBot_on _).mp hon)
          · have ⟨c0, hc0, hlc0⟩ : Γ.OnCycleVert D (wR (ord s')) := (hD_on _).mpr ((hjD_eq s') ▸ List.getElem_mem _)
            have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hD_real.1
            rcases htwo.2.2 c0 hc0 Γ.outerFace with hout | hout
            · exact hsub_bot c0 (Γ.inStrictInner_forall hBot_real.1 ⟨⟨x, hlabx⟩, fun h => hnot_Lb ((hBot_on _).mp h), x, hlabx, hinx⟩ hlc0) hout
            · exact hsub_bot (Γ.map.t2 c0) (Γ.inStrictInner_forall hBot_real.1 ⟨⟨x, hlabx⟩, fun h => hnot_Lb ((hBot_on _).mp h), x, hlabx, hinx⟩ ((Γ.map_valid.1.2.1 c0).2.trans hlc0)) hout
        · exact ((hside.1 ⟨hi', lt_of_lt_of_le (hiD_lt s') (hjD_ge s_top)⟩).2 m hm_le (by omega) (by omega)).2
    -- Cut 2: cut `Bot_k` by `(R (ord s_bot)).reverse` between `idx_w := jD s_bot - jD s_top` and
    -- `idx_u := (L_D.length - jD s_top) + iD s_bot` to get `Mid_k := C₂`!
    have htb_lt : s_top.1 < s_bot.1 := by dsimp only [s_top, s_bot]; omega
    have hi_tb : iD s_bot < iD s_top := (hiD_anti s_top s_bot htb_lt).1
    have hj_tb : jD s_top < jD s_bot := (hjD_mono s_top s_bot htb_lt).1
    let idx_w := jD s_bot - jD s_top
    let idx_u := (L_D.length - jD s_top) + iD s_bot
    have hidx_wu : idx_w < idx_u := by have := hjD_lt s_bot; omega
    have hidx_u_lt : idx_u < L_bot.length := by
      have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega
    have hw_Lb : L_bot[idx_w]'(by omega) = wR (ord s_bot) := by
      have h1 := hLb_get1 idx_w (by have := hjD_lt s_bot; have := hiD_lt s_top; have := hjD_ge s_top; omega)
      have hmod : (jD s_top + idx_w) % L_D.length = jD s_bot := by
        rw [show jD s_top + idx_w = jD s_bot by omega, Nat.mod_eq_of_lt (hjD_lt s_bot)]
      rw [h1]; simpa only [hmod] using hjD_eq s_bot
    have hu_Lb : L_bot[idx_u]'hidx_u_lt = uR (ord s_bot) := by
      have h1 := hLb_get1 idx_u (by have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; omega)
      have hmod : (jD s_top + idx_u) % L_D.length = iD s_bot := by
        have := hjD_lt s_top
        rw [show jD s_top + idx_u = iD s_bot + L_D.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (hiD_len s_bot)]
      rw [h1]; simpa only [hmod] using hiD_eq s_bot
    let γ_bot := (R (ord s_bot)).reverse.copy hw_Lb.symm hu_Lb.symm
    have hγb_path : γ_bot.IsPath := SimpleGraph.Walk.IsPath.mk'
      (by simpa [γ_bot, SimpleGraph.Walk.support_copy] using (hR_spec (ord s_bot)).2.2.1.reverse.support_nodup)
    have hγb_supp : ∀ x, x ∈ γ_bot.support ↔ x ∈ (R (ord s_bot)).support := fun x => by
      simp [γ_bot, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse]
    have hγb_int : ∀ x ∈ γ_bot.support.tail.dropLast, x ∉ L_bot := by
      intro x hx hxL
      rw [SimpleGraph.Walk.support_copy] at hx
      obtain ⟨hxR, hne1, hne2⟩ := (walk_mem_tail_dropLast_iff_ne (R (ord s_bot)).reverse (hR_spec (ord s_bot)).2.2.1.reverse).mp hx
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxR
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hxR
      have hm_le : m ≤ (R (ord s_bot)).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; exact hne2 (walk_support_zero _)
      have hmL : m < (R (ord s_bot)).length := Nat.lt_of_le_of_ne hm_le fun h => by subst h; exact hne1 (walk_support_last _)
      exact (hbelow_top s_bot htb_lt m hm_le hm0 hmL).2.1 ((hBot_on _).mpr hxL)
    have hγb_edges : ∀ e ∈ γ_bot.edges, ¬ PlaneGraph.vCycleHasEdge L_bot e ∧
        ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag Bot_k z := by
      intro e he
      have he' : e ∈ (R (ord s_bot)).edges := by simpa [γ_bot, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse] using he
      obtain ⟨m, hm, rfl⟩ := walk_edge_to_idx (R (ord s_bot)) he'
      have hlen2 := hR_len_ge2 (ord s_bot)
      have hin_pt : ∃ u' v', s((R (ord s_bot)).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
          (R (ord s_bot)).support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) = s(u', v') ∧
          Γ.InStrictInner Bot_k u' := by
        by_cases hm0 : 0 < m
        · exact ⟨_, _, rfl, hbelow_top s_bot htb_lt m (by omega) hm0 hm⟩
        · exact ⟨_, _, Sym2.eq_swap, hbelow_top s_bot htb_lt (m + 1) (by omega) (by omega) (by omega)⟩
      obtain ⟨u', v', huv_eq, hu'_in⟩ := hin_pt
      constructor
      · rintro ⟨i, hi, heL⟩
        have heq := huv_eq.symm.trans heL; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu'_in.2.1 ((hBot_on _).mpr (List.getElem_mem hi))
        · exact hu'_in.2.1 ((hBot_on _).mpr (List.getElem_mem (Nat.mod_lt (i + 1) (Nat.lt_of_lt_of_le (by decide : 0 < 3) hLb_cyc.1))))
      · rintro z ⟨hreal_z, a, b, ha, hb, hab⟩
        have heq := huv_eq.symm.trans hab; rw [Sym2.eq_iff] at heq
        have hdisj : (Γ.map.lab z = some u' ∧ Γ.map.lab (Γ.map.t0 z) = some v') ∨
            (Γ.map.lab z = some v' ∧ Γ.map.lab (Γ.map.t0 z) = some u') := by
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hb⟩
        exact (Γ.insideFlag_of_endpoint_inStrictInner hBot_real.1 hu'_in hreal_z hdisj).2
    obtain ⟨L_low, L_mid, Low_k, Mid_k, _, hLm_cyc, hLow_real, hMid_real, _, ⟨hMid_len, hMid_lab⟩,
        hLlow_mem, hLmid_mem, hLow_on, hMid_on, hsub_low, hsub_mid, hcov_2, hdisj_2, _, _, _, _, _, _⟩ :=
      Γ.split_realCycle_by_chord hLb_cyc hBot_real hBot_len hBot_lab hidx_wu hidx_u_lt γ_bot hγb_path hγb_int
        (fun e he => (hγb_edges e he).1) (fun e he z hz => (hγb_edges e he).2 z hz)
    -- Every vertex of `L_mid` lies in `P0 ∪ PL ∪ R s_top ∪ R s_bot` AND in rows `[r_lo, r_hi]`!
    have hLmid_info : ∀ v ∈ L_mid,
        (v ∈ P0.support ∨ v ∈ PL.support ∨ v ∈ (R (ord s_top)).support ∨ v ∈ (R (ord s_bot)).support) ∧
        (∃ rw cl : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ v ∈ W.cell rw cl) := by
      intro v hv
      rcases (hLmid_mem v).mp hv with ⟨idx, hidx, hrng, rfl⟩ | hvγ
      · by_cases hlt1 : idx ≤ idx_w
        · -- `L_bot[idx] = L_D[jD s_top + idx]`, with `jD s_top ≤ jD s_top + idx ≤ jD s_bot` → on `PL`!
          have hget := hLb_get1 idx (by have := hjD_lt s_bot; have := hiD_lt s_top; have := hjD_ge s_top; omega)
          have hmod : (jD s_top + idx) % L_D.length = jD s_top + idx := Nat.mod_eq_of_lt (by have := hjD_lt s_bot; omega)
          rw [hget]
          have heq : L_D[(jD s_top + idx) % L_D.length]'(Nat.mod_lt _ (by have := hLD_cyc.1; omega)) =
              L_D[jD s_top + idx]'(by have := hjD_lt s_bot; omega) := by congr 1
          rw [heq]
          obtain ⟨hPLm, rw, hr1, hr2, hrc⟩ := (hjD_mono s_top s_bot htb_lt).2 (jD s_top + idx) (by have := hjD_lt s_bot; omega) (by omega) (by omega)
          exact ⟨Or.inr (Or.inl hPLm), rw, cL, hr1, hr2, hrc⟩
        · by_cases hlt2 : idx < L_D.length - (jD s_top - iD s_top)
          · -- `idx_u ≤ idx < L_D.length - (jD s_top - iD s_top)`: `L_bot[idx] = L_D[idx - (L_D.length - jD s_top)]`,
            -- with `iD s_bot ≤ idx - (L_D.length - jD s_top) ≤ iD s_top` → on `P0`!
            have hget := hLb_get1 idx hlt2
            have hmod : (jD s_top + idx) % L_D.length = idx - (L_D.length - jD s_top) := by
              have hge_idx : idx_u ≤ idx := by omega
              have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top
              rw [show jD s_top + idx = (idx - (L_D.length - jD s_top)) + L_D.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hget]
            have heq : L_D[(jD s_top + idx) % L_D.length]'(Nat.mod_lt _ (by have := hLD_cyc.1; omega)) =
                L_D[idx - (L_D.length - jD s_top)]'(by have := hiD_lt s_top; have := hjD_ge s_top; omega) := by congr 1
            rw [heq]
            have hge_idx : idx_u ≤ idx := by omega
            obtain ⟨hP0m, rw, hr1, hr2, hrc⟩ := (hiD_anti s_top s_bot htb_lt).2 (idx - (L_D.length - jD s_top))
              (by have := hiD_lt s_top; have := hjD_ge s_top; omega) (by omega) (by omega)
            exact ⟨Or.inl hP0m, rw, c0, hr1, hr2, hrc⟩
          · -- `L_bot[idx]` lies on `R (ord s_top)`!
            let t := idx - (L_D.length - (jD s_top - iD s_top))
            have ht : t < (R (ord s_top)).length := by omega
            have hget := hLb_get2 t ht
            have heq_idx : (L_D.length - (jD s_top - iD s_top)) + t = idx := by omega
            have hv_eq : L_bot[idx]'hidx = (R (ord s_top)).support[t]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
              simpa only [heq_idx] using hget
            rw [hv_eq]
            exact ⟨Or.inr (Or.inr (Or.inl (List.getElem_mem _))),
              hQ_rows (ord s_top) _ ((hR_spec (ord s_top)).2.2.2.1 _ (List.getElem_mem _))⟩
      · have hvR := (hγb_supp v).mp hvγ
        exact ⟨Or.inr (Or.inr (Or.inr hvR)), hQ_rows (ord s_bot) v ((hR_spec (ord s_bot)).2.2.2.1 v hvR)⟩
    -- Check `v_star ∈ InStrictInner Mid_k`!
    have hvs_in_Mid : Γ.InStrictInner Mid_k v_star := by
      have hs_top_mid : s_top.1 < s_mid.1 := by dsimp only [s_top, s_mid]; omega
      have hs_mid_bot : s_mid.1 < s_bot.1 := by dsimp only [s_mid, s_bot]; omega
      have hi_tm : iD s_mid < iD s_top := (hiD_anti s_top s_mid hs_top_mid).1
      have hi_mb : iD s_bot < iD s_mid := (hiD_anti s_mid s_bot hs_mid_bot).1
      have hj_tm : jD s_top < jD s_mid := (hjD_mono s_top s_mid hs_top_mid).1
      have hj_mb : jD s_mid < jD s_bot := (hjD_mono s_mid s_bot hs_mid_bot).1
      let i_mid_Lb := (L_D.length - jD s_top) + iD s_mid
      let j_mid_Lb := jD s_mid - jD s_top
      have hi_mid_eq : L_bot[i_mid_Lb]'(by have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega) = uR (ord s_mid) := by
        have h1 := hLb_get1 i_mid_Lb (by have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; omega)
        have hmod : (jD s_top + i_mid_Lb) % L_D.length = iD s_mid := by
          have := hjD_lt s_top
          rw [show jD s_top + i_mid_Lb = iD s_mid + L_D.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (hiD_len s_mid)]
        rw [h1]; simpa only [hmod] using hiD_eq s_mid
      have hj_mid_eq : L_bot[j_mid_Lb]'(by have := hjD_lt s_mid; have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega) = wR (ord s_mid) := by
        have h1 := hLb_get1 j_mid_Lb (by have := hjD_lt s_mid; have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; omega)
        have hmod : (jD s_top + j_mid_Lb) % L_D.length = jD s_mid := by
          rw [show jD s_top + j_mid_Lb = jD s_mid by omega, Nat.mod_eq_of_lt (hjD_lt s_mid)]
        rw [h1]; simpa only [hmod] using hjD_eq s_mid
      have hne_mb : ord s_mid ≠ ord s_bot := fun h => by have := congrArg Fin.val (hord_inj h); omega
      have hdisj_mb : ∀ x ∈ (R (ord s_mid)).support, x ∉ γ_bot.support := fun x hx1 hx2 =>
        hQ_disj _ _ hne_mb x ((hR_spec (ord s_mid)).2.2.2.1 x hx1) ((hR_spec (ord s_bot)).2.2.2.1 x ((hγb_supp x).mp hx2))
      have hside := chord_split_path_side hLb_cyc hBot_real hLow_real hMid_real hBot_on hLow_on hMid_on
        hidx_wu hidx_u_lt
        (SimpleGraph.Walk.start_mem_support γ_bot) (SimpleGraph.Walk.end_mem_support γ_bot)
        hLlow_mem hLmid_mem hsub_low hsub_mid hcov_2 hdisj_2
        (R (ord s_mid)) (hR_len_ge2 (ord s_mid)) hdisj_mb (hbelow_top s_mid hs_top_mid)
        (by have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega)
        (by have := hjD_lt s_mid; have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega)
        hi_mid_eq hj_mid_eq
      obtain ⟨mv, hmv, hv_eq⟩ := List.mem_iff_getElem.mp hvs_Rmid
      have hmv_le : mv ≤ (R (ord s_mid)).length := by rw [SimpleGraph.Walk.length_support] at hmv; omega
      have hmv0 : 0 < mv := Nat.pos_of_ne_zero fun h => by
        subst h; exact hvs_notP ⟨0, by omega⟩ ((hv_eq.symm.trans (walk_support_zero _)) ▸ (hR_spec (ord s_mid)).1)
      have hmvL : mv < (R (ord s_mid)).length := Nat.lt_of_le_of_ne hmv_le fun h => by
        subst h; exact hvs_notP ⟨2 * r + 3, by omega⟩ ((hv_eq.symm.trans (walk_support_last _)) ▸ (hR_spec (ord s_mid)).2.1)
      exact hv_eq ▸ ((hside.2 (Or.inr (by dsimp only [i_mid_Lb, idx_u]; omega))).2 mv hmv_le hmv0 hmvL).1
    -- Check every `R (ord s')` with `s' < s_top ∨ s_bot < s'` is COMPLETELY outside `InClosedInner Mid_k`!
    have hexcl_Mid : ∀ s' : Fin (2 * r + 3), (s'.1 < r - k.1 ∨ r + 2 + k.1 < s'.1) →
        ∀ v ∈ (R (ord s')).support, ¬ Γ.InClosedInner Mid_k v := by
      intro s' hs' v hv hcl
      have hcl_Bot : Γ.InClosedInner Bot_k v := by
        rcases hcl with hon | ⟨_, _, x, hlabx, hinx⟩
        · obtain ⟨x, hlabx, hinx⟩ := Γ.exists_insideFlag_of_onCycleVert hMid_real hon
          by_contra hno; exact Γ.not_insideFlag_of_not_inClosedInner hno hlabx (hsub_mid x hinx)
        · by_contra hno; exact Γ.not_insideFlag_of_not_inClosedInner hno hlabx (hsub_mid x hinx)
      rcases hs' with hlt_top | hgt_bot
      · exact habove_top s' hlt_top v hv hcl_Bot
      · -- `s_bot < s'`: `R (ord s')` has `idx_w < j_s'_Lb < i_s'_Lb < idx_u`, so it lies strictly inside `Low_k`!
        have hs_ts' : s_top.1 < s'.1 := lt_trans htb_lt hgt_bot
        have hi_bs' : iD s' < iD s_bot := (hiD_anti s_bot s' hgt_bot).1
        have hj_bs' : jD s_bot < jD s' := (hjD_mono s_bot s' hgt_bot).1
        let i_s'_Lb := (L_D.length - jD s_top) + iD s'
        let j_s'_Lb := jD s' - jD s_top
        have hi_s'_eq : L_bot[i_s'_Lb]'(by have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega) = uR (ord s') := by
          have h1 := hLb_get1 i_s'_Lb (by have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; omega)
          have hmod : (jD s_top + i_s'_Lb) % L_D.length = iD s' := by
            have := hjD_lt s_top
            rw [show jD s_top + i_s'_Lb = iD s' + L_D.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (hiD_len s')]
          rw [h1]; simpa only [hmod] using hiD_eq s'
        have hj_s'_eq : L_bot[j_s'_Lb]'(by have := hjD_lt s'; have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega) = wR (ord s') := by
          have h1 := hLb_get1 j_s'_Lb (by have := hjD_lt s'; have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; omega)
          have hmod : (jD s_top + j_s'_Lb) % L_D.length = jD s' := by
            rw [show jD s_top + j_s'_Lb = jD s' by omega, Nat.mod_eq_of_lt (hjD_lt s')]
          rw [h1]; simpa only [hmod] using hjD_eq s'
        have hne_bs' : ord s' ≠ ord s_bot := fun h => by
          have := congrArg Fin.val (hord_inj h); dsimp only [s_bot] at this; omega
        have hdisj_bs' : ∀ x ∈ (R (ord s')).support, x ∉ γ_bot.support := fun x hx1 hx2 =>
          hQ_disj _ _ hne_bs' x ((hR_spec (ord s')).2.2.2.1 x hx1) ((hR_spec (ord s_bot)).2.2.2.1 x ((hγb_supp x).mp hx2))
        have hside := chord_split_path_side hLb_cyc hBot_real hLow_real hMid_real hBot_on hLow_on hMid_on
          hidx_wu hidx_u_lt
          (SimpleGraph.Walk.start_mem_support γ_bot) (SimpleGraph.Walk.end_mem_support γ_bot)
          hLlow_mem hLmid_mem hsub_low hsub_mid hcov_2 hdisj_2
          (R (ord s')) (hR_len_ge2 (ord s')) hdisj_bs' (hbelow_top s' hs_ts')
          (by have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega)
          (by have := hjD_lt s'; have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega)
          hi_s'_eq hj_s'_eq
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
        have hm_le : m ≤ (R (ord s')).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
        have hnot_Mid_end : ∀ idx_e (hidx_e : idx_e < L_bot.length), idx_w < idx_e → idx_e < idx_u →
            L_bot[idx_e]'hidx_e ∉ γ_bot.support → ¬ Γ.InClosedInner Mid_k (L_bot[idx_e]'hidx_e) := by
          intro idx_e hidx_e he1 he2 hnotg hcl_e
          have hnot_Lm : L_bot[idx_e]'hidx_e ∉ L_mid := by
            intro hm'
            rcases (hLmid_mem _).mp hm' with ⟨j', hj', hjrng, heq⟩ | hgm
            · have hnd := List.nodup_iff_injective_getElem.mp hLb_cyc.2.1
              have := Fin.mk.inj (hnd (a₁ := ⟨idx_e, hidx_e⟩) (a₂ := ⟨j', hj'⟩) heq); omega
            · exact hnotg hgm
          rcases hcl_e with hon | ⟨_, _, x, hlabx, hinx⟩
          · exact hnot_Lm ((hMid_on _).mp hon)
          · have ⟨c0, hc0, hlc0⟩ : Γ.OnCycleVert Bot_k (L_bot[idx_e]'hidx_e) := (hBot_on _).mpr (List.getElem_mem hidx_e)
            have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hBot_real.1
            rcases htwo.2.2 c0 hc0 Γ.outerFace with hout | hout
            · exact hsub_mid c0 (Γ.inStrictInner_forall hMid_real.1 ⟨⟨x, hlabx⟩, fun h => hnot_Lm ((hMid_on _).mp h), x, hlabx, hinx⟩ hlc0) hout
            · exact hsub_mid (Γ.map.t2 c0) (Γ.inStrictInner_forall hMid_real.1 ⟨⟨x, hlabx⟩, fun h => hnot_Lm ((hMid_on _).mp h), x, hlabx, hinx⟩ ((Γ.map_valid.1.2.1 c0).2.trans hlc0)) hout
        by_cases hm0 : m = 0
        · subst hm0; rw [walk_support_zero] at hcl
          exact hnot_Mid_end i_s'_Lb (by have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega)
            (by have := hjD_lt s_bot; dsimp only [i_s'_Lb, idx_w]; omega)
            (by dsimp only [i_s'_Lb, idx_u]; omega)
            (hi_s'_eq.symm ▸ hdisj_bs' _ (SimpleGraph.Walk.start_mem_support _)) (hi_s'_eq.symm ▸ hcl)
        · by_cases hmL : m = (R (ord s')).length
          · subst hmL; rw [walk_support_last] at hcl
            exact hnot_Mid_end j_s'_Lb (by have := hjD_lt s'; have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; have := hR_len_ge2 (ord s_top); omega)
              (by dsimp only [j_s'_Lb, idx_w]; omega)
              (by have := hjD_lt s'; dsimp only [j_s'_Lb, idx_u]; omega)
              (hj_s'_eq.symm ▸ hdisj_bs' _ (SimpleGraph.Walk.end_mem_support _)) (hj_s'_eq.symm ▸ hcl)
          · exact ((hside.1 ⟨by have := hjD_lt s_bot; dsimp only [i_s'_Lb, idx_w]; omega,
              by dsimp only [i_s'_Lb, idx_u]; omega⟩).2 m hm_le (by omega) (by omega)).2 hcl
    -- Now apply `exists_fourWall_cycle` to `Mid_k` with `P_L := P (r + 1 - k)` and `P_R := P (r + 2 + k)`!
    let cLk := j ⟨r + 1 - k.1, by omega⟩
    let cRk := j ⟨r + 2 + k.1, by omega⟩
    have hv00_Mid : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner Mid_k v₀ := by
      obtain ⟨v₀, hv₀⟩ := W.ambient.cell_nonempty ⟨0, by omega⟩ ⟨0, by omega⟩
      refine ⟨v₀, hv₀, ?_⟩
      rintro (hon | ⟨_, _, x, hlabx, hinx⟩)
      · obtain ⟨rw, cl, _, _, hvc⟩ := (hLmid_info v₀ ((hMid_on v₀).mp hon)).2
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
          (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hv₀ hvc
      · exact Γ.not_insideFlag_of_not_inClosedInner (hv00_out_D v₀ hv₀) hlabx (hsub_bot x (hsub_mid x hinx))
    have hcLk_gt0 : 0 < cLk.1 := by have := hj_mono ⟨0, by omega⟩ ⟨r + 1 - k.1, by omega⟩ (by dsimp only; omega); omega
    have hcLk_cs : cLk.1 < c_s.1 := by
      by_cases hk0 : k.1 = 0
      · have heq : (⟨r + 1 - k.1, by omega⟩ : Fin (2 * r + 4)) = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only [cLk, c_s]; rw [heq]; omega
      · have := hj_mono ⟨r + 1 - k.1, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp only; omega); dsimp only [cLk, c_s]; omega
    have hcs_cRk : c_s.1 < cRk.1 := by
      have := hj_mono ⟨r + 1, by omega⟩ ⟨r + 2 + k.1, by omega⟩ (by dsimp only; omega); dsimp only [cRk, c_s]; omega
    have hcRk_ltq : cRk.1 + 1 < q := by
      have := hj_mono ⟨r + 2 + k.1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega); omega
    obtain ⟨L_k, C_k, _, hCk_real, hCk_on, hCk_vs, hCk_inMid, hCk_sub, hCk_box⟩ :=
      W.exists_fourWall_cycle hq hr_lo hr_le hr_hi hcLk_gt0 (by omega) hcRk_ltq
        (P ⟨r + 1 - k.1, by omega⟩) (hP ⟨r + 1 - k.1, by omega⟩)
        (P ⟨r + 2 + k.1, by omega⟩) (hP ⟨r + 2 + k.1, by omega⟩)
        (by omega) (by omega) hcLk_cs hcs_cRk hvs_cell
        hLm_cyc hMid_real hMid_len hMid_lab hMid_on hvs_in_Mid
        (fun v hv => (hLmid_info v hv).2) hv00_Mid
    refine ⟨C_k, Mid_k, hCk_real, hMid_real, hCk_vs, ?_, ?_, ?_, hexcl_Mid, ?_⟩
    · intro v hv
      obtain ⟨x, hlabx, hinx⟩ := Γ.exists_insideFlag_of_onCycleVert hCk_real hv
      by_contra hno; exact Γ.not_insideFlag_of_not_inClosedInner hno hlabx (hCk_inMid x hinx)
    · intro v hv
      have hvL := (hCk_on v).mp hv
      obtain ⟨rw, cl, _, _, hcl1, hcl2, hvc⟩ := hCk_box v hvL
      rcases hCk_sub v hvL with hvMid | hPLk | hPRk
      · rcases (hLmid_info v hvMid).1 with hP0v | hPLv | hRtop | hRbot
        · exfalso
          obtain ⟨r', hr'⟩ := (hP ⟨0, by omega⟩).1.2.1 v hP0v
          have h0L := hj_mono ⟨0, by omega⟩ ⟨r + 1 - k.1, by omega⟩ (by dsimp only; omega)
          exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
            (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hvc hr'
        · exfalso
          obtain ⟨r', hr'⟩ := (hP ⟨2 * r + 3, by omega⟩).1.2.1 v hPLv
          have hRL := hj_mono ⟨r + 2 + k.1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega)
          exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
            (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hvc hr'
        · exact Or.inl hRtop
        · exact Or.inr (Or.inl hRbot)
      · exact Or.inr (Or.inr (Or.inl hPLk))
      · exact Or.inr (Or.inr (Or.inr hPRk))
    · intro v hv; exact hCk_box v ((hCk_on v).mp hv)
    · intro v hv0 hcl
      rcases hcl with hon | ⟨_, _, x, hlabx, hinx⟩
      · obtain ⟨rw, cl, _, _, _, _, hvc⟩ := hCk_box v ((hCk_on v).mp hon)
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
          (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hv0 hvc
      · exact Γ.not_insideFlag_of_not_inClosedInner (hv00_out_D v hv0) hlabx (hsub_bot x (hsub_mid x (hCk_inMid x hinx)))
  -- Collect `Craw k` and prove pairwise vertex-disjointness in 15 lines!
  let Craw (k : Fin (r + 1)) : List (Fin Γ.map.F) := (hbuild_k k).choose
  have hCraw_spec (k : Fin (r + 1)) := (hbuild_k k).choose_spec
  have hCraw_disj : ∀ k₁ k₂ : Fin (r + 1), k₁ ≠ k₂ → ∀ v, ¬ (Γ.OnCycleVert (Craw k₁) v ∧ Γ.OnCycleVert (Craw k₂) v) := by
    have hlt_disj : ∀ k₁ k₂ : Fin (r + 1), k₁.1 < k₂.1 → ∀ v, ¬ (Γ.OnCycleVert (Craw k₁) v ∧ Γ.OnCycleVert (Craw k₂) v) := by
      intro k₁ k₂ hlt v ⟨hv1, hv2⟩
      obtain ⟨Mid₁, _, _, _, hC1_inM1, _, hC1_box, hexcl₁, _⟩ := hCraw_spec k₁
      obtain ⟨_, _, _, _, _, hC2_sub, _, _, _⟩ := hCraw_spec k₂
      have hv_M1 := hC1_inM1 v hv1
      obtain ⟨rw, cl, _, _, hcl1, hcl2, hvc⟩ := hC1_box v hv1
      rcases hC2_sub v hv2 with hRt | hRb | hPL2 | hPR2
      · exact hexcl₁ ⟨r - k₂.1, by omega⟩ (Or.inl (by dsimp only; omega)) v hRt hv_M1
      · exact hexcl₁ ⟨r + 2 + k₂.1, by omega⟩ (Or.inr (by dsimp only; omega)) v hRb hv_M1
      · obtain ⟨r', hr'⟩ := (hP ⟨r + 1 - k₂.1, by omega⟩).1.2.1 v hPL2
        have hgap := hj_mono ⟨r + 1 - k₂.1, by omega⟩ ⟨r + 1 - k₁.1, by omega⟩ (by dsimp only; omega)
        exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
          (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hvc hr'
      · obtain ⟨r', hr'⟩ := (hP ⟨r + 2 + k₂.1, by omega⟩).1.2.1 v hPR2
        have hgap := hj_mono ⟨r + 2 + k₁.1, by omega⟩ ⟨r + 2 + k₂.1, by omega⟩ (by dsimp only; omega)
        exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
          (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hvc hr'
    intro k₁ k₂ hne v hv
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hlt_disj k₁ k₂ hlt v hv
    · exact hlt_disj k₂ k₁ hgt v ⟨hv.2, hv.1⟩
  -- Sort `Craw` into a `Γ.IsConcentric r` sequence!
  obtain ⟨π, _, hconc, hvs_C0⟩ := Γ.exists_concentric_of_disjoint_enclosing r Craw
    (fun k => (hCraw_spec k).choose_spec.1) hCraw_disj (fun k => (hCraw_spec k).choose_spec.2.2.1)
  refine ⟨v_star, fun k => Craw (π k),
    ⟨ord s_mid, (hR_spec (ord s_mid)).2.2.2.1 v_star hvs_Rmid⟩,
    hvs_notP,
    ⟨r_s, c_s, hvs_r1, hvs_r2,
      by have := hj_mono ⟨0, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp only; omega); dsimp only [c_s]; omega,
      by have := hj_mono ⟨r + 1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega); dsimp only [c_s]; omega,
      hvs_cell⟩,
    hconc, hvs_C0, ?_, ?_, ?_⟩
  · intro k v hv
    rcases (hCraw_spec (π k)).choose_spec.2.2.2.2.1 v hv with h1 | h2 | h3 | h4
    · exact Or.inl ⟨ord ⟨r - (π k).1, by omega⟩, (hR_spec _).2.2.2.1 v h1⟩
    · exact Or.inl ⟨ord ⟨r + 2 + (π k).1, by omega⟩, (hR_spec _).2.2.2.1 v h2⟩
    · exact Or.inr ⟨⟨r + 1 - (π k).1, by omega⟩, h3⟩
    · exact Or.inr ⟨⟨r + 2 + (π k).1, by omega⟩, h4⟩
  · intro k v hv
    obtain ⟨rw, cl, hr1, hr2, hc1, hc2, hvc⟩ := (hCraw_spec (π k)).choose_spec.2.2.2.2.2.1 v hv
    have h0L := hj_mono ⟨0, by omega⟩ ⟨r + 1 - (π k).1, by omega⟩ (by dsimp only; omega)
    have hRL := hj_mono ⟨r + 2 + (π k).1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega)
    exact ⟨rw, cl, hr1, hr2, by omega, by omega, hvc⟩
  · intro k; exact (hCraw_spec (π k)).choose_spec.2.2.2.2.2.2.2

end Workspace

end MinorDecomp
