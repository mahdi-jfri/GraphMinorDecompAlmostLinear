module

public import MinorDecomp.Flpsz.FourWallStrip
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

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

/-! ## Shared low-level helpers -/

private lemma chord_edge_of_strictInner {Γ : PlaneGraph}
    {L : List ℕ} {C : List (Fin Γ.map.F)}
    (hL : Γ.IsVertexCycle L) (hC : Γ.IsRealCycle C)
    (hOn : ∀ v, Γ.OnCycleVert C v ↔ v ∈ L)
    {e : Sym2 ℕ} {u' v' : ℕ} (huv_eq : e = s(u', v')) (hu'_in : Γ.InStrictInner C u') :
    ¬ PlaneGraph.vCycleHasEdge L e ∧
      ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag C z := by
  constructor
  · rintro ⟨i, hi, heL⟩
    have heq := huv_eq.symm.trans heL
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hu'_in.2.1 ((hOn _).mpr (List.getElem_mem hi))
    · exact hu'_in.2.1 ((hOn _).mpr
        (List.getElem_mem (Nat.mod_lt (i + 1) (Nat.lt_of_lt_of_le (by decide : 0 < 3) hL.1))))
  · rintro z ⟨hreal_z, a, b, ha, hb, hab⟩
    have heq := huv_eq.symm.trans hab
    rw [Sym2.eq_iff] at heq
    have hdisj : (Γ.map.lab z = some u' ∧ Γ.map.lab (Γ.map.t0 z) = some v') ∨
        (Γ.map.lab z = some v' ∧ Γ.map.lab (Γ.map.t0 z) = some u') := by
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
    exact (Γ.insideFlag_of_endpoint_inStrictInner hC.1 hu'_in hreal_z hdisj).2

private lemma chord_walk_edges_of_int_strictInner {Γ : PlaneGraph}
    {L : List ℕ} {C : List (Fin Γ.map.F)}
    (hL : Γ.IsVertexCycle L) (hC : Γ.IsRealCycle C)
    (hOn : ∀ v, Γ.OnCycleVert C v ↔ v ∈ L)
    {u w : ℕ} (R : Γ.adj.Walk u w) (hR_len : 2 ≤ R.length)
    (hR_int : ∀ k (hk : k ≤ R.length), 0 < k → k < R.length →
      Γ.InStrictInner C (R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    {e : Sym2 ℕ} (he : e ∈ R.edges) :
    ¬ PlaneGraph.vCycleHasEdge L e ∧
      ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag C z := by
  obtain ⟨k, hk, rfl⟩ := walk_edge_to_idx R he
  by_cases hk0 : 0 < k
  · exact chord_edge_of_strictInner hL hC hOn rfl (hR_int k (by omega) hk0 hk)
  · exact chord_edge_of_strictInner hL hC hOn Sym2.eq_swap
      (hR_int (k + 1) (by omega) (by omega) (by omega))

private lemma not_inClosedInner_subcycle_of_onOuter {Γ : PlaneGraph}
    {D Sub : List (Fin Γ.map.F)} (hD : Γ.IsRealCycle D) (hSub : Γ.IsRealCycle Sub)
    (hsub_flag : ∀ x, Γ.InsideFlag Sub x → Γ.InsideFlag D x)
    {v : ℕ} (hOnD : Γ.OnCycleVert D v) (hNotOnSub : ¬ Γ.OnCycleVert Sub v) :
    ¬ Γ.InClosedInner Sub v := by
  rintro (hon | ⟨_, _, x, hlabx, hinx⟩)
  · exact hNotOnSub hon
  · obtain ⟨c0, hc0, hlc0⟩ := hOnD
    have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hD.1
    have hstr : Γ.InStrictInner Sub v := ⟨⟨x, hlabx⟩, hNotOnSub, x, hlabx, hinx⟩
    rcases htwo.2.2 c0 hc0 Γ.outerFace with hout | hout
    · exact hsub_flag c0 (Γ.inStrictInner_forall hSub.1 hstr hlc0) hout
    · exact hsub_flag (Γ.map.t2 c0)
        (Γ.inStrictInner_forall hSub.1 hstr ((Γ.map_valid.1.2.1 c0).2.trans hlc0)) hout

private lemma cycle_excludes_ambient_outer {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) {r_lo r_hi : ℕ} (hr_lo : 0 < r_lo) (hr_hi : r_hi + 1 < q)
    {L : List ℕ} {H H₀ : List (Fin Γ.map.F)}
    (hH : Γ.IsRealCycle H) (hHon : ∀ v, Γ.OnCycleVert H v ↔ v ∈ L)
    (hH_in₀ : ∀ x, Γ.InsideFlag H x → Γ.InsideFlag H₀ x)
    (hL_rows : ∀ v ∈ L, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c)
    (hv00_out : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner H₀ v₀) :
    ∀ p : Fin (q + 4) × Fin (q + 4),
      (p.1.1 < 3 ∨ q < p.1.1 ∨ p.2.1 < 2 ∨ q + 1 < p.2.1) →
      ∀ v ∈ W.ambient.cell p.1 p.2, ¬ Γ.InClosedInner H v := by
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
  exact W.not_inClosedInner_outside_ambient_rect hH (ar_lo := 3) (ar_hi := q) (ac_lo := 2)
    (ac_hi := q + 1) (by omega) (by omega) (by omega) (by omega) hH_box hv0_out_H

private lemma lift_sameFaceSide {Γ : PlaneGraph} {H C' : List (Fin Γ.map.F)}
    (hno : ∀ z, ¬ Γ.map.toMap.OnCycle H z → Γ.InsideFlag H z → ¬ Γ.map.toMap.OnCycle C' z)
    {a b : Fin Γ.map.F} (hab : Γ.map.toMap.SameFaceSide H a b) (ha : Γ.InsideFlag H a) :
    Γ.map.toMap.SameFaceSide C' a b := by
  induction hab with
  | refl _ => exact .refl _
  | symm u v huv ih' => exact (ih' (fun h => ha (.trans _ _ _ h huv))).symm
  | trans u v t huv _ ih1 ih2 =>
    exact .trans _ _ _ (ih1 ha) (ih2 (fun h => ha (.trans _ _ _ h huv.symm)))
  | rel u v huv =>
    rcases huv with hf | ⟨rfl, hnotu⟩
    · exact .rel _ _ (Or.inl hf)
    · exact .rel _ _ (Or.inr ⟨rfl, hno u hnotu ha⟩)

/-! ## Modularized `exists_fourWall_cycle` -/

private structure FourWallStepOut (Γ : PlaneGraph) where
  L' : List ℕ
  H' : List (Fin Γ.map.F)

private structure FourWallStepProps {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (r_lo r_hi v_star : ℕ) (L : List ℕ) (H : List (Fin Γ.map.F))
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (out : FourWallStepOut Γ) : Prop where
  vcyc : Γ.IsVertexCycle out.L'
  rcyc : Γ.IsRealCycle out.H'
  hlen : out.H'.length = out.L'.length
  hlab : ∀ (i : ℕ) (hi : i < out.L'.length),
    Γ.map.lab (out.H'[i]'(hlen.symm ▸ hi)) = some (out.L'[i]'hi)
  hon : ∀ v, Γ.OnCycleVert out.H' v ↔ v ∈ out.L'
  vin : Γ.InStrictInner out.H' v_star
  sub_in : ∀ x, Γ.InsideFlag out.H' x → Γ.InsideFlag H x
  strict_flag : ∃ f, Γ.InsideFlag H f ∧ ¬ Γ.InsideFlag out.H' f
  vert_sub : ∀ v ∈ out.L', v ∈ L ∨ v ∈ P.support
  rows : ∀ v ∈ out.L', ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c

private lemma fourWall_pick_side {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    {r_lo r_hi v_star : ℕ} {L : List ℕ} {H : List (Fin Γ.map.F)}
    {uP vP : ℕ} {P : Γ.adj.Walk uP vP}
    (hL_rows : ∀ v ∈ L, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c)
    {L_s : List ℕ} {C_s C_o : List (Fin Γ.map.F)}
    (hLs : Γ.IsVertexCycle L_s) (hCs : Γ.IsRealCycle C_s)
    (hsl : ∃ hlen : C_s.length = L_s.length, ∀ (i : ℕ) (hi : i < L_s.length),
      Γ.map.lab (C_s[i]'(hlen.symm ▸ hi)) = some (L_s[i]'hi))
    (hCson : ∀ v, Γ.OnCycleVert C_s v ↔ v ∈ L_s)
    (hsub_s : ∀ x, Γ.InsideFlag C_s x → Γ.InsideFlag H x)
    (hsub_o : ∀ x, Γ.InsideFlag C_o x → Γ.InsideFlag H x)
    (hdisj : ∀ x, ¬ (Γ.InsideFlag C_s x ∧ Γ.InsideFlag C_o x))
    (hne_o : ∃ f, Γ.InsideFlag C_o f)
    {γ_supp : Set ℕ}
    (hLsm : ∀ v, v ∈ L_s → v ∈ L ∨ v ∈ γ_supp)
    (hγ_sub_P : ∀ v ∈ γ_supp, v ∈ P.support)
    (hγ_rows : ∀ v ∈ γ_supp, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c)
    (hv_node : Γ.map.IsNode v_star) (hvs_not_s : ¬ Γ.OnCycleVert C_s v_star)
    {x_v : Fin Γ.map.F} (hlab_v : Γ.map.lab x_v = some v_star) (hx_s : Γ.InsideFlag C_s x_v) :
    ∃ out : FourWallStepOut Γ, FourWallStepProps W r_lo r_hi v_star L H P out := by
  classical
  obtain ⟨hlen, hlab⟩ := hsl
  refine ⟨⟨L_s, C_s⟩, ⟨hLs, hCs, hlen, hlab, hCson, ⟨hv_node, hvs_not_s, x_v, hlab_v, hx_s⟩,
    hsub_s, ?_, ?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := hne_o
    exact ⟨f, hsub_o f hf, fun h => hdisj f ⟨h, hf⟩⟩
  · intro v hv
    rcases hLsm v hv with hL' | hγ'
    · exact Or.inl hL'
    · exact Or.inr (hγ_sub_P v hγ')
  · intro v hv
    rcases hLsm v hv with hL' | hγ'
    · exact hL_rows v hL'
    · exact hγ_rows v hγ'

private lemma fourWall_step_cut {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (hq : 3 ≤ q)
    {r_lo r_hi : ℕ} (hr_lo : 0 < r_lo) (hr_hi : r_hi + 1 < q)
    {v_star : ℕ} {r_s c_s : Fin q} (hv_cell : v_star ∈ W.cell r_s c_s)
    {H₀ : List (Fin Γ.map.F)}
    (hv00_out : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner H₀ v₀)
    {L : List ℕ} {H : List (Fin Γ.map.F)}
    (hL : Γ.IsVertexCycle L) (hH : Γ.IsRealCycle H)
    (hHlen : H.length = L.length)
    (hHlab : ∀ (i : ℕ) (hi : i < L.length), Γ.map.lab (H[i]'(hHlen.symm ▸ hi)) = some (L[i]'hi))
    (hHon : ∀ v, Γ.OnCycleVert H v ↔ v ∈ L)
    (hv_in : Γ.InStrictInner H v_star)
    (hH_in₀ : ∀ x, Γ.InsideFlag H x → Γ.InsideFlag H₀ x)
    (hL_rows : ∀ v ∈ L, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c)
    {c_P : Fin q} (hcP_ne : c_P.1 ≠ c_s.1)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumn (by omega) c_P P)
    (m : ℕ) (hm : m < P.length) (z : Fin Γ.map.F)
    (hfz : Γ.flagOfEdge (s(P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                           P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) z)
    (hnot_on : ¬ Γ.map.toMap.OnCycle H z) (hin_z : Γ.InsideFlag H z) :
    ∃ out : FourWallStepOut Γ, FourWallStepProps W r_lo r_hi v_star L H P out := by
  classical
  have hOuter := cycle_excludes_ambient_outer W hq hr_lo hr_hi hH hHon hH_in₀ hL_rows hv00_out
  have hP0_out : ¬ Γ.InClosedInner H (P.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    rw [walk_support_zero]
    exact hOuter (⟨2, by omega⟩, ⟨c_P.1 + 2, by omega⟩) (Or.inl (by dsimp only; omega)) uP hP.2.1
  have hPL_out : ¬ Γ.InClosedInner H (P.support[P.length]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    rw [walk_support_last]
    have hcell : vP ∈ W.ambient.cell ⟨q + 1, by omega⟩ ⟨c_P.1 + 2, by omega⟩ := by
      have h := hP.2.2; dsimp only [Workspace.cell] at h; convert h using 2; exact Fin.ext (by dsimp only; omega)
    exact hOuter (⟨q + 1, by omega⟩, ⟨c_P.1 + 2, by omega⟩) (Or.inr (Or.inl (by dsimp only; omega))) vP hcell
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
      dsimp only [sl_km] at hiff; rw [walkSlice_snd, walkSlice_fst] at hiff
      exact hiff.mpr hm_str
    · have hm1_str : Γ.InStrictInner H (P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
        hm_in.2.resolve_left (hab_not_on (m + 1) (by omega) (by omega) (by omega))
      set sl_mk := walkSlice P (m + 1) k (by omega) hk
      have hav : ∀ x ∈ sl_mk.2.2.support, ¬ Γ.OnCycleVert H x := fun x hx => by
        obtain ⟨j, hj, hj1, hj2, rfl⟩ := (mem_walkSlice_support_iff P (m + 1) k (by omega) hk x).mp hx
        exact hab_not_on j hj (by omega) (by omega)
      have hiff := Γ.inStrictInner_iff_of_walk_avoiding hH.1 sl_mk.2.2 hav
      dsimp only [sl_mk] at hiff; rw [walkSlice_snd, walkSlice_fst] at hiff
      exact hiff.mp hm1_str
  set sl := walkSlice P a b (by omega) hb_le_P
  let va := P.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega)
  let vb := P.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega)
  let γ : Γ.adj.Walk va vb := sl.2.2.copy (walkSlice_fst P a b (by omega) hb_le_P) (walkSlice_snd P a b (by omega) hb_le_P)
  have hγ_path : γ.IsPath := SimpleGraph.Walk.IsPath.mk'
    (by simpa [γ, SimpleGraph.Walk.support_copy] using (walkSlice_isPath P a b (by omega) hb_le_P hP.1.1).support_nodup)
  have hγ_supp_iff : ∀ x, x ∈ γ.support ↔ ∃ (k : ℕ) (hk : k ≤ P.length), a ≤ k ∧ k ≤ b ∧
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := fun x => by
    simp only [γ, SimpleGraph.Walk.support_copy, sl, mem_walkSlice_support_iff]
  have hγ_sub_P : ∀ x ∈ γ.support, x ∈ P.support := fun x hx => by
    obtain ⟨k, _, _, _, rfl⟩ := (hγ_supp_iff x).mp hx; exact List.getElem_mem _
  have hγ_rows : ∀ x ∈ γ.support, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ x ∈ W.cell r c := by
    obtain ⟨ra, ca, hra1, hra2, hva_c⟩ := hL_rows va ((hHon va).mp ha_on)
    obtain ⟨rb, cb, hrb1, hrb2, hvb_c⟩ := hL_rows vb ((hHon vb).mp hb_on)
    obtain ⟨_, hva_P⟩ := hP.1.2.1 va (List.getElem_mem _)
    obtain ⟨_, hvb_P⟩ := hP.1.2.1 vb (List.getElem_mem _)
    have hca : ca = c_P := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ (fun h => hne (congrArg Prod.snd h))) hva_c hva_P
    have hcb : cb = c_P := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ (fun h => hne (congrArg Prod.snd h))) hvb_c hvb_P
    intro x hx
    obtain ⟨k, _, hak, hkb, rfl⟩ := (hγ_supp_iff x).mp hx
    obtain ⟨rk, hrk1, hrk2, hrk_c⟩ := hP.subpath_rows_between W (by omega) c_P (by omega) hb_le_P
      (hca ▸ hva_c) (hcb ▸ hvb_c) hra1 hrb2 hak hkb
    exact ⟨rk, c_P, hrk1, hrk2, hrk_c⟩
  have hγ_int : ∀ x ∈ γ.support.tail.dropLast, x ∉ L := by
    intro x hx hxL
    obtain ⟨hxγ, hne1, hne2⟩ := (walk_mem_tail_dropLast_iff_ne γ hγ_path).mp hx
    obtain ⟨k, hk, hak, hkb, rfl⟩ := (hγ_supp_iff x).mp hxγ
    exact hab_not_on k hk (Nat.lt_of_le_of_ne hak (fun h => hne1 (by subst h; rfl)))
      (Nat.lt_of_le_of_ne hkb (fun h => hne2 (by subst h; rfl))) ((hHon _).mpr hxL)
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
    · by_cases hj0 : 0 < j
      · exact chord_edge_of_strictInner hL hH hHon rfl (hab_str (a + j) (by omega) (by omega) (by omega))
      · exact chord_edge_of_strictInner hL hH hHon Sym2.eq_swap (hab_str (a + j + 1) (by omega) (by omega) (by omega))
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
      ∃ out : FourWallStepOut Γ, FourWallStepProps W r_lo r_hi v_star L H P out := by
    intro idx₁ idx₂ h12 h2 γ' hγ'p hγ's hγ'e hγ'int
    obtain ⟨L₁, L₂, C₁, C₂, hL₁, hL₂, hC₁, hC₂, h1l, h2l, hL₁m, hL₂m, hC₁on, hC₂on,
        hsub1, hsub2, hcov, hdisj, hne1, hne2, _, _, _, _⟩ :=
      Γ.split_realCycle_by_chord hL hH hHlen hHlab h12 h2 γ' hγ'p hγ'int
        (fun e he => (hγ_edges e ((hγ'e e).mp he)).1)
        (fun e he z' hz' => (hγ_edges e ((hγ'e e).mp he)).2 z' hz')
    have hvs_notP : v_star ∉ P.support := fun h => by
      obtain ⟨r', hr'⟩ := hP.1.2.1 v_star h
      exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
        (fun he => hcP_ne (congrArg (fun p => p.2.1) he).symm)) hv_cell hr'
    have hvs_notL : v_star ∉ L := fun h => hv_in.2.1 ((hHon v_star).mpr h)
    have hL1_sub : ∀ v, v ∈ L₁ → v ∈ L ∨ v ∈ {x | x ∈ γ.support} := fun v hv => by
      rcases (hL₁m v).mp hv with ⟨k, _, _, rfl⟩ | hvγ
      · exact Or.inl (List.getElem_mem _)
      · exact Or.inr ((hγ's v).mp hvγ)
    have hL2_sub : ∀ v, v ∈ L₂ → v ∈ L ∨ v ∈ {x | x ∈ γ.support} := fun v hv => by
      rcases (hL₂m v).mp hv with ⟨k, hk, _, rfl⟩ | hvγ
      · exact Or.inl (List.getElem_mem hk)
      · exact Or.inr ((hγ's v).mp hvγ)
    rcases hv_in with ⟨hv_node, _, x_v, hlab_v, hin_v⟩
    rcases hcov x_v hin_v with h1 | h2
    · exact fourWall_pick_side W hL_rows hL₁ hC₁ h1l hC₁on hsub1 hsub2 hdisj hne2
        hL1_sub hγ_sub_P hγ_rows hv_node
        (fun h => (hL1_sub v_star ((hC₁on v_star).mp h)).elim hvs_notL (fun h' => hvs_notP (hγ_sub_P v_star h')))
        hlab_v h1
    · exact fourWall_pick_side W hL_rows hL₂ hC₂ h2l hC₂on hsub2 hsub1
        (fun x ⟨hx2, hx1⟩ => hdisj x ⟨hx1, hx2⟩) hne1
        hL2_sub hγ_sub_P hγ_rows hv_node
        (fun h => (hL2_sub v_star ((hC₂on v_star).mp h)).elim hvs_notL (fun h' => hvs_notP (hγ_sub_P v_star h')))
        hlab_v h2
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
      rw [hrev, List.mem_reverse] at hx; exact hγ_int x hx
    exact hfinish hgt hia γ'
      (SimpleGraph.Walk.IsPath.mk' (by simpa [γ', SimpleGraph.Walk.support_copy] using hγ_path.reverse.support_nodup))
      (fun x => by simp [γ', SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse])
      (fun e => by simp [γ', SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse])
      (fun x hx => by rw [SimpleGraph.Walk.support_copy] at hx; exact hrev_int x hx)

private lemma fourWall_col_bound {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (hq : 3 ≤ q)
    {r_lo r_hi : ℕ} (hr_lo : 0 < r_lo) (hr_hi : r_hi + 1 < q)
    {L : List ℕ} {H H₀ SideC : List (Fin Γ.map.F)}
    (hH : Γ.IsRealCycle H) (hHon : ∀ v, Γ.OnCycleVert H v ↔ v ∈ L)
    (hH_in₀ : ∀ x, Γ.InsideFlag H x → Γ.InsideFlag H₀ x)
    (hL_rows : ∀ v ∈ L, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cell r c)
    (hv00_out : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner H₀ v₀)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP)
    (hSide_real : Γ.IsRealCycle SideC)
    (hSide_edges : ∀ z, Γ.map.toMap.OnCycle SideC z →
      (∃ e ∈ P.edges, Γ.flagOfEdge e z) ∨
      ∃ u, Γ.map.lab z = some u ∧ ∃ p : Fin (q + 4) × Fin (q + 4),
        (p.1.1 < 3 ∨ q < p.1.1 ∨ p.2.1 < 2 ∨ q + 1 < p.2.1) ∧ u ∈ W.ambient.cell p.1 p.2)
    (hno_cut : ¬ ∃ (m : ℕ) (hm : m < P.length) (z : Fin Γ.map.F),
      Γ.flagOfEdge (s(P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                      P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) z ∧
      ¬ Γ.map.toMap.OnCycle H z ∧ Γ.InsideFlag H z)
    {v_star w : ℕ} (hv_in : Γ.InStrictInner H v_star) (hw : w ∈ L)
    (hvs_out_side : ¬ Γ.InClosedInner SideC v_star) :
    ¬ Γ.InStrictInner SideC w := by
  intro hw_in_side
  have hOuter := cycle_excludes_ambient_outer W hq hr_lo hr_hi hH hHon hH_in₀ hL_rows hv00_out
  have hno_Side : ∀ z, ¬ Γ.map.toMap.OnCycle H z → Γ.InsideFlag H z → ¬ Γ.map.toMap.OnCycle SideC z := by
    intro z hnot hinz hzS
    rcases hSide_edges z hzS with ⟨e, heP, hfz⟩ | ⟨u, hlabu, p, hpout, hup⟩
    · obtain ⟨m, hm, rfl⟩ := walk_edge_to_idx P heP
      exact hno_cut ⟨m, hm, z, hfz, hnot, hinz⟩
    · exact Γ.not_insideFlag_of_not_inClosedInner (hOuter p hpout u hup) hlabu hinz
  obtain ⟨x_w, hlab_w, hxw_in⟩ := Γ.exists_insideFlag_of_onCycleVert hH ((hHon w).mpr hw)
  rcases hv_in with ⟨_, _, x_v, hlab_v, hxv_in⟩
  have hsf_S := lift_sameFaceSide hno_Side (Γ.sameFaceSide_of_insideFlags hH hxw_in hxv_in) hxw_in
  have hxv_out : Γ.map.toMap.SameFaceSide SideC Γ.outerFace x_v := by
    by_contra hin
    exact Γ.not_insideFlag_of_not_inClosedInner hvs_out_side hlab_v hin
  exact Γ.inStrictInner_forall hSide_real.1 hw_in_side hlab_w (.trans _ _ _ hxv_out hsf_S.symm)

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
  obtain ⟨_, _, LeftC, _, _, _, hLC_real, _, _, _, _, _, hLC_left, hLC_right, hLC_edges, _⟩ :=
    W.exists_column_chord_split hq c_L hcL0 (by omega) P_L hPL
  obtain ⟨_, _, _, RightC, _, _, _, hRC_real, _, _, _, _, hRC_left, hRC_right, _, hRC_edges⟩ :=
    W.exists_column_chord_split hq c_R (by omega) hcR1 P_R hPR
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
    by_cases hcutL : ∃ (m : ℕ) (hm : m < P_L.length) (z : Fin Γ.map.F),
        Γ.flagOfEdge (s(P_L.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                        P_L.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) z ∧
        ¬ Γ.map.toMap.OnCycle H z ∧ Γ.InsideFlag H z
    · obtain ⟨m, hm, z, hfz, hnot, hinz⟩ := hcutL
      obtain ⟨out, hp⟩ := fourWall_step_cut W hq hr_lo hr_hi hv_cell hv00_out hL hH hHlen hHlab
        hHon hv_in hH_in₀ hL_rows (by omega) P_L hPL m hm z hfz hnot hinz
      have hcard_lt : (Finset.univ.filter (Γ.InsideFlag out.H')).card < N := by
        rw [← hcard]; apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset fun f hf =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.sub_in f (Finset.mem_filter.mp hf).2⟩]
        obtain ⟨f, hfH, hfnot⟩ := hp.strict_flag
        exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfH⟩, fun h => hfnot (Finset.mem_filter.mp h).2⟩
      exact ih _ hcard_lt out.L' out.H' rfl hp.vcyc hp.rcyc ⟨hp.hlen, hp.hlab⟩ hp.hon
        hp.vin (fun x hx => hH_in₀ x (hp.sub_in x hx))
        (fun v hv => (hp.vert_sub v hv).elim (hL_sub v) (fun h => Or.inr (Or.inl h))) hp.rows
    · by_cases hcutR : ∃ (m : ℕ) (hm : m < P_R.length) (z : Fin Γ.map.F),
          Γ.flagOfEdge (s(P_R.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                          P_R.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) z ∧
          ¬ Γ.map.toMap.OnCycle H z ∧ Γ.InsideFlag H z
      · obtain ⟨m, hm, z, hfz, hnot, hinz⟩ := hcutR
        obtain ⟨out, hp⟩ := fourWall_step_cut W hq hr_lo hr_hi hv_cell hv00_out hL hH hHlen hHlab
          hHon hv_in hH_in₀ hL_rows (by omega) P_R hPR m hm z hfz hnot hinz
        have hcard_lt : (Finset.univ.filter (Γ.InsideFlag out.H')).card < N := by
          rw [← hcard]; apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset fun f hf =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.sub_in f (Finset.mem_filter.mp hf).2⟩]
          obtain ⟨f, hfH, hfnot⟩ := hp.strict_flag
          exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfH⟩, fun h => hfnot (Finset.mem_filter.mp h).2⟩
        exact ih _ hcard_lt out.L' out.H' rfl hp.vcyc hp.rcyc ⟨hp.hlen, hp.hlab⟩ hp.hon
          hp.vin (fun x hx => hH_in₀ x (hp.sub_in x hx))
          (fun v hv => (hp.vert_sub v hv).elim (hL_sub v) (fun h => Or.inr (Or.inr h))) hp.rows
      · refine ⟨L, H, hL, hH, hHon, hv_in, hH_in₀, hL_sub, fun w hw => ?_⟩
        obtain ⟨r_w, c_w, hrw1, hrw2, hwc⟩ := hL_rows w hw
        have hcw_ge : c_L.1 ≤ c_w.1 := by
          by_contra hlt
          exact fourWall_col_bound W hq hr_lo hr_hi hH hHon hH_in₀ hL_rows hv00_out P_L hLC_real
            (fun z hz => (hLC_edges z hz).imp id fun ⟨u, hu, p, hp, hup⟩ => ⟨u, hu, p, by omega, hup⟩)
            hcutL hv_in hw (hLC_right r_s c_s hr_s1 hr_s2 hc_s1 v_star hv_cell).2
            (hLC_left r_w c_w (by omega) (by omega) (by omega) w hwc).1
        have hcw_le : c_w.1 ≤ c_R.1 := by
          by_contra hgt
          exact fourWall_col_bound W hq hr_lo hr_hi hH hHon hH_in₀ hL_rows hv00_out P_R hRC_real
            (fun z hz => (hRC_edges z hz).imp id fun ⟨u, hu, p, hp, hup⟩ => ⟨u, hu, p, by omega, hup⟩)
            hcutR hv_in hw (hRC_left r_s c_s hr_s1 hr_s2 hc_s2 v_star hv_cell).2
            (hRC_right r_w c_w (by omega) (by omega) (by omega) w hwc).1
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

/-! ## Modularized `exists_concentric_cycles_of_crossing_paths` -/

private lemma gap_mono {q n : ℕ} (j : Fin n → Fin q)
    (hj_gap : ∀ (m : ℕ) (hm : m + 1 < n), (j ⟨m, by omega⟩).1 + 1 < (j ⟨m + 1, hm⟩).1) :
    ∀ (m₁ m₂ : Fin n), m₁.1 < m₂.1 → (j m₁).1 + 1 < (j m₂).1 := by
  intro m₁ m₂ hlt
  suffices h : ∀ (d : ℕ) (a : ℕ) (ha : a + d < n), 0 < d →
      (j ⟨a, by omega⟩).1 + 1 < (j ⟨a + d, ha⟩).1 by
    have h1 : (⟨m₁.1, by omega⟩ : Fin n) = m₁ := Fin.ext rfl
    have h2 : (⟨m₁.1 + (m₂.1 - m₁.1), by omega⟩ : Fin n) = m₂ := Fin.ext (by dsimp only; omega)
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
      have h3 : (⟨a + (d + 1), ha⟩ : Fin n) = ⟨a + d + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h3]; omega

private lemma rank_strictMono_perm {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∃ ord : Fin n → Fin n, Function.Injective ord ∧
      ∀ s₁ s₂ : Fin n, s₁.1 < s₂.1 → f (ord s₁) < f (ord s₂) := by
  classical
  let rank0 (a : Fin n) : ℕ := ((Finset.univ : Finset (Fin n)).filter fun b => f b < f a).card
  have hrank0_lt : ∀ a b, f a < f b → rank0 a < rank0 b := by
    intro a b hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx).2 hlt⟩
  have hrank0_le : ∀ a, rank0 a < n := by
    intro a
    have hss : ((Finset.univ : Finset (Fin n)).filter fun b => f b < f a) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨a, Finset.mem_univ _, fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
    simpa using Finset.card_lt_card hss
  let rankFin (a : Fin n) : Fin n := ⟨rank0 a, hrank0_le a⟩
  have hrank_inj : Function.Injective rankFin := by
    intro a b h; by_contra hne
    have hv : rank0 a = rank0 b := Fin.mk.inj h
    rcases lt_or_gt_of_ne (fun he => hne (hf he)) with hlt | hgt
    · exact absurd hv (ne_of_lt (hrank0_lt a b hlt))
    · exact absurd hv (ne_of_gt (hrank0_lt b a hgt))
  let ordEquiv :=
    (Equiv.ofBijective rankFin ((Fintype.bijective_iff_injective_and_card rankFin).mpr ⟨hrank_inj, rfl⟩)).symm
  refine ⟨ordEquiv, ordEquiv.injective, fun s₁ s₂ hlt => ?_⟩
  have hr1 : rank0 (ordEquiv s₁) = s₁.1 := congrArg Fin.val (ordEquiv.symm.apply_symm_apply s₁)
  have hr2 : rank0 (ordEquiv s₂) = s₂.1 := congrArg Fin.val (ordEquiv.symm.apply_symm_apply s₂)
  by_contra hge
  have hne : ordEquiv s₁ ≠ ordEquiv s₂ := fun h => by
    have := congrArg Fin.val (ordEquiv.injective h); omega
  have hgt : f (ordEquiv s₂) < f (ordEquiv s₁) :=
    lt_of_le_of_ne (by omega) (fun h => hne (hf h.symm))
  have := hrank0_lt _ _ hgt; omega

private lemma strip_chord_len_ge2 {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    {c0 cL ru rw : Fin q} (h0L : c0.1 + 1 < cL.1)
    {u w : ℕ} (R : Γ.adj.Walk u w) (hru : u ∈ W.cell ru c0) (hrw : w ∈ W.cell rw cL) :
    2 ≤ R.length := by
  by_contra hlt
  have hle1 : R.length ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have huw : u = w :=
      (walk_support_zero R).symm.trans
        ((by congr 1; exact h0.symm :
          R.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          R.support[R.length]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans
          (walk_support_last R))
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
      (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hru (huw ▸ hrw)
  · have hadj : Γ.adj.Adj u w := by
      have := walk_step_adj R 0 (by omega)
      rw [walk_support_zero] at this
      have h1' : R.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega) = w := by
        simpa only [h1] using walk_support_last R
      rwa [h1'] at this
    rcases W.observation_10_1 ru c0 hru hadj with ⟨r', c', h', _, hdj⟩ | ⟨_, hnot⟩
    · have heq : (r', c') = (rw, cL) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h' hrw
      rcases Prod.mk.inj heq with ⟨_, rfl⟩
      rcases Int.natAbs_eq ((c0.1 : ℤ) - c'.1) with hp | hn <;> omega
    · exact absurd (W.cell_sub_verts _ _ hrw) hnot

private lemma strip_chord_int_in_D {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    {r_lo r_hi : ℕ} (hr_lo : 0 < r_lo) (hr_hi : r_hi + 1 < q)
    {c0 cL ru rw : Fin q} (h0L : c0.1 + 1 < cL.1)
    {L_D : List ℕ} {D : List (Fin Γ.map.F)} (hD_real : Γ.IsRealCycle D)
    (hD_on : ∀ v, Γ.OnCycleVert D v ↔ v ∈ L_D)
    (hD_in_strip : ∀ (r c : Fin q), 0 < r.1 → r.1 + 1 < q → c0.1 < c.1 → c.1 < cL.1 →
      ∀ v ∈ W.cell r c, Γ.InStrictInner D v)
    {uP0 vP0 uPL vPL : ℕ} {P0 : Γ.adj.Walk uP0 vP0} {PL : Γ.adj.Walk uPL vPL}
    (hLD_int_row : ∀ v ∈ L_D, ∀ r c : Fin q, 0 < r.1 → r.1 + 1 < q → v ∈ W.cell r c →
      (c = c0 ∧ v ∈ P0.support) ∨ (c = cL ∧ v ∈ PL.support))
    {u w : ℕ} (R : Γ.adj.Walk u w) (hru : u ∈ W.cell ru c0) (hrw : w ∈ W.cell rw cL)
    (hR_rows : ∀ x ∈ R.support, ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ x ∈ W.cell r c)
    (hR_int_notP : ∀ k (hk : k ≤ R.length), 0 < k → k < R.length →
      R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ P0.support ∧
      R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ PL.support)
    (k : ℕ) (hk : k ≤ R.length) (hk0 : 0 < k) (hkL : k < R.length) :
    Γ.InStrictInner D (R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  have hR_W : ∀ x ∈ R.support, ∃ r c : Fin q, x ∈ W.cell r c := fun x hx => by
    obtain ⟨r', c', _, _, hc⟩ := hR_rows x hx; exact ⟨r', c', hc⟩
  obtain ⟨z, rz, hzR, hzc⟩ := walk_hits_col_between W R hR_W hru hrw ⟨c0.1 + 1, by omega⟩
    (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨rz', cz', hrz1, hrz2, hzc'⟩ := hR_rows z hzR
  have hreq : (rz, ⟨c0.1 + 1, by omega⟩) = (rz', cz') := by
    by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hzc hzc'
  rcases Prod.mk.inj hreq with ⟨rfl, _⟩
  have hz_in : Γ.InStrictInner D z :=
    hD_in_strip rz ⟨c0.1 + 1, by omega⟩ (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega) z hzc
  obtain ⟨kz, hkz, hz_eq⟩ := List.mem_iff_getElem.mp hzR
  have hkz_le : kz ≤ R.length := by rw [SimpleGraph.Walk.length_support] at hkz; omega
  have hkz0 : 0 < kz := Nat.pos_of_ne_zero fun h => by
    subst h
    have hz_u : z = u := hz_eq.symm.trans (walk_support_zero R)
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
      (by intro h'; have := congrArg (fun p => p.2.1) h'; dsimp only at this; omega)) hzc (hz_u ▸ hru)
  have hkzL : kz < R.length := Nat.lt_of_le_of_ne hkz_le fun h => by
    subst h
    have hz_w : z = w := hz_eq.symm.trans (walk_support_last R)
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
      (by intro h'; have := congrArg (fun p => p.2.1) h'; dsimp only at this; omega)) hzc (hz_w ▸ hrw)
  let lo := min k kz; let hi := max k kz
  set sl := walkSlice R lo hi min_le_max (max_le hk hkz_le)
  have hsl_av : ∀ x ∈ sl.2.2.support, ¬ Γ.OnCycleVert D x := by
    intro x hx hxD
    obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff R lo hi min_le_max (max_le hk hkz_le) x).mp hx
    obtain ⟨rm, cm, hrm1, hrm2, hmc⟩ := hR_rows _ (List.getElem_mem _)
    have hnotP := hR_int_notP m hm (by omega) (by omega)
    rcases hLD_int_row _ ((hD_on _).mp hxD) rm cm (by omega) (by omega) hmc with ⟨_, hP0m⟩ | ⟨_, hPLm⟩
    · exact hnotP.1 hP0m
    · exact hnotP.2 hPLm
  have hiff := Γ.inStrictInner_iff_of_walk_avoiding hD_real.1 sl.2.2 hsl_av
  dsimp only [sl] at hiff; rw [walkSlice_snd, walkSlice_fst] at hiff
  by_cases hle : k ≤ kz
  · have hlo : lo = k := Nat.min_eq_left hle
    have hhi : hi = kz := Nat.max_eq_right hle
    have hiff' : Γ.InStrictInner D (R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ↔
        Γ.InStrictInner D (R.support[kz]'hkz) := by simpa only [hlo, hhi] using hiff
    exact hiff'.mpr (hz_eq.symm ▸ hz_in)
  · have hlo : lo = kz := Nat.min_eq_right (by omega)
    have hhi : hi = k := Nat.max_eq_left (by omega)
    have hiff' : Γ.InStrictInner D (R.support[kz]'hkz) ↔
        Γ.InStrictInner D (R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      simpa only [hlo, hhi] using hiff
    exact hiff'.mp (hz_eq.symm ▸ hz_in)

private structure ChordSplitD (Γ : PlaneGraph) where
  L₁ : List ℕ
  L₂ : List ℕ
  C₁ : List (Fin Γ.map.F)
  C₂ : List (Fin Γ.map.F)

private structure ChordSplitDProps {Γ : PlaneGraph}
    (L_D : List ℕ) (D : List (Fin Γ.map.F)) (iD jD : ℕ) (hjD_lt : jD < L_D.length)
    {u w : ℕ} (R : Γ.adj.Walk u w) (sp : ChordSplitD Γ) : Prop where
  vcyc1 : Γ.IsVertexCycle sp.L₁
  vcyc2 : Γ.IsVertexCycle sp.L₂
  rcyc1 : Γ.IsRealCycle sp.C₁
  rcyc2 : Γ.IsRealCycle sp.C₂
  len2 : sp.C₂.length = sp.L₂.length
  lab2 : ∀ (i : ℕ) (hi : i < sp.L₂.length),
    Γ.map.lab (sp.C₂[i]'(len2.symm ▸ hi)) = some (sp.L₂[i]'hi)
  mem1 : ∀ v, v ∈ sp.L₁ ↔
    (∃ (k : ℕ) (_ : k ≤ jD), iD ≤ k ∧ v = L_D[k]'(by omega)) ∨ v ∈ R.support
  mem2 : ∀ v, v ∈ sp.L₂ ↔
    (∃ (k : ℕ) (hk : k < L_D.length), (k ≤ iD ∨ jD ≤ k) ∧ v = L_D[k]'hk) ∨ v ∈ R.support
  on1 : ∀ v, Γ.OnCycleVert sp.C₁ v ↔ v ∈ sp.L₁
  on2 : ∀ v, Γ.OnCycleVert sp.C₂ v ↔ v ∈ sp.L₂
  sub1 : ∀ x, Γ.InsideFlag sp.C₁ x → Γ.InsideFlag D x
  sub2 : ∀ x, Γ.InsideFlag sp.C₂ x → Γ.InsideFlag D x
  cov : ∀ x, Γ.InsideFlag D x → Γ.InsideFlag sp.C₁ x ∨ Γ.InsideFlag sp.C₂ x
  disj : ∀ x, ¬ (Γ.InsideFlag sp.C₁ x ∧ Γ.InsideFlag sp.C₂ x)
  L2_len : sp.L₂.length = (L_D.length - (jD - iD)) + R.length
  L2_get1 : ∀ (i : ℕ) (hi : i < L_D.length - (jD - iD)),
    sp.L₂[i]'(by omega) = L_D[(jD + i) % L_D.length]'(Nat.mod_lt _ (by omega))
  L2_get2 : ∀ (i : ℕ) (hi : i < R.length),
    sp.L₂[(L_D.length - (jD - iD)) + i]'(by omega) =
      R.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega)

private lemma concentric_cut_D {Γ : PlaneGraph}
    {L_D : List ℕ} {D : List (Fin Γ.map.F)}
    (hLD_cyc : Γ.IsVertexCycle L_D) (hD_real : Γ.IsRealCycle D)
    (hD_len : D.length = L_D.length)
    (hD_lab : ∀ (i : ℕ) (hi : i < L_D.length), Γ.map.lab (D[i]'(hD_len.symm ▸ hi)) = some (L_D[i]'hi))
    (hD_on : ∀ v, Γ.OnCycleVert D v ↔ v ∈ L_D)
    {iD jD : ℕ} (h12 : iD < jD) (hjD_lt : jD < L_D.length)
    {u w : ℕ} (R : Γ.adj.Walk u w) (hRp : R.IsPath) (hR_len : 2 ≤ R.length)
    (hiD_eq : L_D[iD]'(by omega) = u) (hjD_eq : L_D[jD]'hjD_lt = w)
    (hR_int : ∀ k (hk : k ≤ R.length), 0 < k → k < R.length →
      Γ.InStrictInner D (R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) :
    ∃ sp : ChordSplitD Γ, ChordSplitDProps L_D D iD jD hjD_lt R sp := by
  let γ := R.copy hiD_eq.symm hjD_eq.symm
  have hγp : γ.IsPath := SimpleGraph.Walk.IsPath.mk'
    (by simpa [γ, SimpleGraph.Walk.support_copy] using hRp.support_nodup)
  have hγ_int : ∀ x ∈ γ.support.tail.dropLast, x ∉ L_D := by
    intro x hx hxL
    rw [SimpleGraph.Walk.support_copy] at hx
    obtain ⟨hxR, hne1, hne2⟩ := (walk_mem_tail_dropLast_iff_ne R hRp).mp hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxR
    have hk_le : k ≤ R.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by subst h; exact hne1 (walk_support_zero _)
    have hkL : k < R.length := Nat.lt_of_le_of_ne hk_le fun h => by subst h; exact hne2 (walk_support_last _)
    exact (hR_int k hk_le hk0 hkL).2.1 ((hD_on _).mpr hxL)
  have hγ_edges : ∀ e ∈ γ.edges, ¬ PlaneGraph.vCycleHasEdge L_D e ∧
      ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag D z := fun e he =>
    chord_walk_edges_of_int_strictInner hLD_cyc hD_real hD_on R hR_len hR_int
      (by simpa [γ, SimpleGraph.Walk.edges_copy] using he)
  obtain ⟨L₁, L₂, C₁, C₂, hL₁, hL₂, hC₁, hC₂, _, ⟨h2len, h2lab⟩, hL₁m, hL₂m, hC₁on, hC₂on,
      hsub₁, hsub₂, hcov, hdisj, _, _, _, _, _, ⟨hL2len, hL2g1, hL2g2⟩⟩ :=
    Γ.split_realCycle_by_chord hLD_cyc hD_real hD_len hD_lab h12 hjD_lt γ hγp hγ_int
      (fun e he => (hγ_edges e he).1) (fun e he z hz => (hγ_edges e he).2 z hz)
  have hγs : ∀ v, v ∈ γ.support ↔ v ∈ R.support := fun v => by simp [γ, SimpleGraph.Walk.support_copy]
  have hγlen : γ.length = R.length := SimpleGraph.Walk.length_copy _ _ _
  refine ⟨⟨L₁, L₂, C₁, C₂⟩, ⟨hL₁, hL₂, hC₁, hC₂, h2len, h2lab,
    fun v => by simpa only [hγs] using hL₁m v, fun v => by simpa only [hγs] using hL₂m v,
    hC₁on, hC₂on, hsub₁, hsub₂, hcov, hdisj, hγlen ▸ hL2len, hL2g1, fun i hi => ?_⟩⟩
  simpa only [γ, SimpleGraph.Walk.support_copy] using hL2g2 i (hγlen.symm ▸ hi)

private structure ConcentricShell (Γ : PlaneGraph) where
  C_k : List (Fin Γ.map.F)
  Mid_k : List (Fin Γ.map.F)

private structure ConcentricShellProps {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) (r r_lo r_hi v_star : ℕ)
    (j : Fin (2 * r + 4) → Fin q)
    {uP vP : Fin (2 * r + 4) → ℕ} (P : ∀ m, Γ.adj.Walk (uP m) (vP m))
    {uR wR : Fin (2 * r + 3) → ℕ} (R : ∀ a, Γ.adj.Walk (uR a) (wR a))
    (ord : Fin (2 * r + 3) → Fin (2 * r + 3))
    (k : Fin (r + 1)) (sh : ConcentricShell Γ) : Prop where
  rcyc_C : Γ.IsRealCycle sh.C_k
  rcyc_Mid : Γ.IsRealCycle sh.Mid_k
  vs_in : Γ.InStrictInner sh.C_k v_star
  C_in_Mid : ∀ v, Γ.OnCycleVert sh.C_k v → Γ.InClosedInner sh.Mid_k v
  C_verts : ∀ v, Γ.OnCycleVert sh.C_k v →
    v ∈ (R (ord ⟨r - k.1, by omega⟩)).support ∨
    v ∈ (R (ord ⟨r + 2 + k.1, by omega⟩)).support ∨
    v ∈ (P ⟨r + 1 - k.1, by omega⟩).support ∨
    v ∈ (P ⟨r + 2 + k.1, by omega⟩).support
  C_box : ∀ v, Γ.OnCycleVert sh.C_k v →
    ∃ rw cl : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧
      (j ⟨r + 1 - k.1, by omega⟩).1 ≤ cl.1 ∧ cl.1 ≤ (j ⟨r + 2 + k.1, by omega⟩).1 ∧
      v ∈ W.cell rw cl
  excl_Mid : ∀ s' : Fin (2 * r + 3), (s'.1 < r - k.1 ∨ r + 2 + k.1 < s'.1) →
    ∀ v ∈ (R (ord s')).support, ¬ Γ.InClosedInner sh.Mid_k v
  v00_out : ∀ v ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner sh.C_k v

private lemma concentric_build_shell {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (hq : 3 ≤ q)
    (r : ℕ) {r_lo r_hi : ℕ} (hr_lo : 0 < r_lo) (hr_le : r_lo ≤ r_hi) (hr_hi : r_hi + 1 < q)
    (j : Fin (2 * r + 4) → Fin q)
    (hj_mono : ∀ m₁ m₂ : Fin (2 * r + 4), m₁.1 < m₂.1 → (j m₁).1 + 1 < (j m₂).1)
    (hj0 : 0 < (j ⟨0, by omega⟩).1) (hj_last : (j ⟨2 * r + 3, by omega⟩).1 + 1 < q)
    {uP vP : Fin (2 * r + 4) → ℕ} (P : ∀ m, Γ.adj.Walk (uP m) (vP m))
    (hP : ∀ m, W.IsOrientedColumn (by omega) (j m) (P m))
    {uR wR : Fin (2 * r + 3) → ℕ} (R : ∀ a, Γ.adj.Walk (uR a) (wR a))
    (hR_path : ∀ a, (R a).IsPath) (hR_len : ∀ a, 2 ≤ (R a).length)
    (hR_disj : ∀ a b, a ≠ b → ∀ x ∈ (R a).support, x ∉ (R b).support)
    (hR_rows : ∀ a, ∀ x ∈ (R a).support, ∃ rw cl : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ x ∈ W.cell rw cl)
    (hR_end0 : ∀ a, uR a ∈ (P ⟨0, by omega⟩).support)
    (hR_endL : ∀ a, wR a ∈ (P ⟨2 * r + 3, by omega⟩).support)
    (ord : Fin (2 * r + 3) → Fin (2 * r + 3)) (hord_inj : Function.Injective ord)
    {L_D : List ℕ} {D : List (Fin Γ.map.F)} {M : ℕ}
    (hLD_cyc : Γ.IsVertexCycle L_D) (hD_real : Γ.IsRealCycle D)
    (hD_len : D.length = L_D.length)
    (hD_lab : ∀ (i : ℕ) (hi : i < L_D.length), Γ.map.lab (D[i]'(hD_len.symm ▸ hi)) = some (L_D[i]'hi))
    (hD_on : ∀ v, Γ.OnCycleVert D v ↔ v ∈ L_D)
    (hv00_out_D : ∀ v ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner D v)
    (iD jD : Fin (2 * r + 3) → ℕ)
    (hiD_lt : ∀ s, iD s < M) (hiD_len : ∀ s, iD s < L_D.length)
    (hiD_eq : ∀ s, L_D[iD s]'(hiD_len s) = uR (ord s))
    (hjD_lt : ∀ s, jD s < L_D.length) (hjD_ge : ∀ s, M ≤ jD s)
    (hjD_eq : ∀ s, L_D[jD s]'(hjD_lt s) = wR (ord s))
    (hR_int_in_D : ∀ a (k : ℕ) (hk : k ≤ (R a).length), 0 < k → k < (R a).length →
      Γ.InStrictInner D ((R a).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hiD_anti : ∀ s₁ s₂ : Fin (2 * r + 3), s₁.1 < s₂.1 →
      iD s₂ < iD s₁ ∧
      ∀ (idx : ℕ) (hidx : idx < L_D.length), iD s₂ ≤ idx → idx ≤ iD s₁ →
        L_D[idx]'hidx ∈ (P ⟨0, by omega⟩).support ∧
        ∃ rw : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ L_D[idx]'hidx ∈ W.cell rw (j ⟨0, by omega⟩))
    (hjD_mono : ∀ s₁ s₂ : Fin (2 * r + 3), s₁.1 < s₂.1 →
      jD s₁ < jD s₂ ∧
      ∀ (idx : ℕ) (hidx : idx < L_D.length), jD s₁ ≤ idx → idx ≤ jD s₂ →
        L_D[idx]'hidx ∈ (P ⟨2 * r + 3, by omega⟩).support ∧
        ∃ rw : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ L_D[idx]'hidx ∈ W.cell rw (j ⟨2 * r + 3, by omega⟩))
    {v_star : ℕ} {r_s c_s : Fin q}
    (hcs_def : c_s.1 = (j ⟨r + 1, by omega⟩).1 + 1)
    (hvs_Rmid : v_star ∈ (R (ord ⟨r + 1, by omega⟩)).support)
    (hvs_cell : v_star ∈ W.cell r_s c_s) (hvs_r1 : r_lo ≤ r_s.1) (hvs_r2 : r_s.1 ≤ r_hi)
    (hvs_notP : ∀ m : Fin (2 * r + 4), v_star ∉ (P m).support)
    (k : Fin (r + 1)) :
    ∃ sh : ConcentricShell Γ,
      ConcentricShellProps W hq r r_lo r_hi v_star j P R ord k sh := by
  let s_top : Fin (2 * r + 3) := ⟨r - k.1, by omega⟩
  let s_bot : Fin (2 * r + 3) := ⟨r + 2 + k.1, by omega⟩
  let s_mid : Fin (2 * r + 3) := ⟨r + 1, by omega⟩
  have hdisj_ord : ∀ s₁ s₂, s₁ ≠ s₂ → ∀ x ∈ (R (ord s₁)).support, x ∉ (R (ord s₂)).support :=
    fun s₁ s₂ hne => hR_disj _ _ (fun h => hne (hord_inj h))
  -- Cut 1: cut `D` by `R (ord s_top)` → `(Top_k, Bot_k)`.
  obtain ⟨sp1, hsp1⟩ := concentric_cut_D hLD_cyc hD_real hD_len hD_lab hD_on
    (lt_of_lt_of_le (hiD_lt s_top) (hjD_ge s_top)) (hjD_lt s_top)
    (R (ord s_top)) (hR_path _) (hR_len _) (hiD_eq s_top) (hjD_eq s_top) (hR_int_in_D _)
  have hside1 : ∀ s' : Fin (2 * r + 3), s' ≠ s_top →
      ((iD s_top < iD s' ∧ iD s' < jD s_top) →
        (iD s_top < jD s' ∧ jD s' < jD s_top) ∧
        ∀ m (hm : m ≤ (R (ord s')).length), 0 < m → m < (R (ord s')).length →
          Γ.InStrictInner sp1.C₁ ((R (ord s')).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
          ¬ Γ.InClosedInner sp1.C₂ ((R (ord s')).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega))) ∧
      ((iD s' < iD s_top ∨ jD s_top < iD s') →
        (jD s' < iD s_top ∨ jD s_top < jD s') ∧
        ∀ m (hm : m ≤ (R (ord s')).length), 0 < m → m < (R (ord s')).length →
          Γ.InStrictInner sp1.C₂ ((R (ord s')).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
          ¬ Γ.InClosedInner sp1.C₁ ((R (ord s')).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega))) :=
    fun s' hne => chord_split_path_side hLD_cyc hD_real hsp1.rcyc1 hsp1.rcyc2 hD_on hsp1.on1 hsp1.on2
      (lt_of_lt_of_le (hiD_lt s_top) (hjD_ge s_top)) (hjD_lt s_top)
      ((hiD_eq s_top).symm ▸ SimpleGraph.Walk.start_mem_support _)
      ((hjD_eq s_top).symm ▸ SimpleGraph.Walk.end_mem_support _)
      hsp1.mem1 hsp1.mem2 hsp1.sub1 hsp1.sub2 hsp1.cov hsp1.disj
      (R (ord s')) (hR_len _) (hdisj_ord s' s_top hne) (hR_int_in_D _)
      (hiD_len s') (hjD_lt s') (hiD_eq s') (hjD_eq s')
  have hbelow_top : ∀ (s' : Fin (2 * r + 3)), s_top.1 < s'.1 →
      ∀ (m : ℕ) (hm : m ≤ (R (ord s')).length), 0 < m → m < (R (ord s')).length →
        Γ.InStrictInner sp1.C₂ ((R (ord s')).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro s' hs' m hm hm0 hmL
    exact ((hside1 s' (fun h => by subst h; omega)).2 (Or.inl (hiD_anti s_top s' hs').1)).2 m hm hm0 hmL |>.1
  have habove_top : ∀ (s' : Fin (2 * r + 3)), s'.1 < s_top.1 →
      ∀ v ∈ (R (ord s')).support, ¬ Γ.InClosedInner sp1.C₂ v := by
    intro s' hs' v hv
    have hi' := (hiD_anti s' s_top hs').1
    have hj' := (hjD_mono s' s_top hs').1
    have hne : s' ≠ s_top := fun h => by subst h; omega
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
    have hm_le : m ≤ (R (ord s')).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
    by_cases hm0 : m = 0
    · subst hm0; rw [walk_support_zero]
      have hnot_Lb : uR (ord s') ∉ sp1.L₂ := by
        intro h
        rcases (hsp1.mem2 _).mp h with ⟨idx, hidx, hrng, heq⟩ | hRtop
        · have hnd := List.nodup_iff_injective_getElem.mp hLD_cyc.2.1
          have := Fin.mk.inj (hnd (a₁ := ⟨iD s', hiD_len s'⟩) (a₂ := ⟨idx, hidx⟩) ((hiD_eq s').trans heq))
          have := hiD_lt s'; have := hjD_ge s_top; omega
        · exact hdisj_ord s' s_top hne _ (SimpleGraph.Walk.start_mem_support _) hRtop
      exact not_inClosedInner_subcycle_of_onOuter hD_real hsp1.rcyc2 hsp1.sub2
        ((hD_on _).mpr ((hiD_eq s') ▸ List.getElem_mem _)) (fun h => hnot_Lb ((hsp1.on2 _).mp h))
    · by_cases hmL : m = (R (ord s')).length
      · subst hmL; rw [walk_support_last]
        have hnot_Lb : wR (ord s') ∉ sp1.L₂ := by
          intro h
          rcases (hsp1.mem2 _).mp h with ⟨idx, hidx, hrng, heq⟩ | hRtop
          · have hnd := List.nodup_iff_injective_getElem.mp hLD_cyc.2.1
            have := Fin.mk.inj (hnd (a₁ := ⟨jD s', hjD_lt s'⟩) (a₂ := ⟨idx, hidx⟩) ((hjD_eq s').trans heq))
            have := hiD_lt s_top; have := hjD_ge s'; omega
          · exact hdisj_ord s' s_top hne _ (SimpleGraph.Walk.end_mem_support _) hRtop
        exact not_inClosedInner_subcycle_of_onOuter hD_real hsp1.rcyc2 hsp1.sub2
          ((hD_on _).mpr ((hjD_eq s') ▸ List.getElem_mem _)) (fun h => hnot_Lb ((hsp1.on2 _).mp h))
      · exact ((hside1 s' hne).1 ⟨hi', lt_of_lt_of_le (hiD_lt s') (hjD_ge s_top)⟩).2 m hm_le (by omega) (by omega) |>.2
  -- Index helper on `sp1.L₂` for any `s'` with `s_top < s'`.
  have hLb_u : ∀ (s' : Fin (2 * r + 3)), s_top.1 < s'.1 →
      ∃ hi : (L_D.length - jD s_top) + iD s' < sp1.L₂.length,
        sp1.L₂[(L_D.length - jD s_top) + iD s']'hi = uR (ord s') := by
    intro s' hs'
    have hi_lt' := (hiD_anti s_top s' hs').1
    have hlt_D : (L_D.length - jD s_top) + iD s' < L_D.length - (jD s_top - iD s_top) := by
      have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top; omega
    have hi_len : (L_D.length - jD s_top) + iD s' < sp1.L₂.length := by
      have := hsp1.L2_len; have := hR_len (ord s_top); omega
    refine ⟨hi_len, ?_⟩
    have h1 := hsp1.L2_get1 ((L_D.length - jD s_top) + iD s') hlt_D
    have hmod : (jD s_top + ((L_D.length - jD s_top) + iD s')) % L_D.length = iD s' := by
      have := hjD_lt s_top
      rw [show jD s_top + ((L_D.length - jD s_top) + iD s') = iD s' + L_D.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (hiD_len s')]
    rw [h1]; simpa only [hmod] using hiD_eq s'
  have hLb_w : ∀ (s' : Fin (2 * r + 3)), s_top.1 < s'.1 →
      ∃ hj : jD s' - jD s_top < sp1.L₂.length,
        sp1.L₂[jD s' - jD s_top]'hj = wR (ord s') := by
    intro s' hs'
    have hj_lt' := (hjD_mono s_top s' hs').1
    have hlt_D : jD s' - jD s_top < L_D.length - (jD s_top - iD s_top) := by
      have := hjD_lt s'; have := hiD_lt s_top; have := hjD_ge s_top; omega
    have hj_len : jD s' - jD s_top < sp1.L₂.length := by
      have := hsp1.L2_len; have := hR_len (ord s_top); omega
    refine ⟨hj_len, ?_⟩
    have h1 := hsp1.L2_get1 (jD s' - jD s_top) hlt_D
    have hmod : (jD s_top + (jD s' - jD s_top)) % L_D.length = jD s' := by
      rw [show jD s_top + (jD s' - jD s_top) = jD s' by omega, Nat.mod_eq_of_lt (hjD_lt s')]
    rw [h1]; simpa only [hmod] using hjD_eq s'
  -- Cut 2: cut `sp1.C₂` (`Bot_k`) by `(R (ord s_bot)).reverse` → `(Low_k, Mid_k)`.
  have htb_lt : s_top.1 < s_bot.1 := by dsimp only [s_top, s_bot]; omega
  have hi_tb : iD s_bot < iD s_top := (hiD_anti s_top s_bot htb_lt).1
  have hj_tb : jD s_top < jD s_bot := (hjD_mono s_top s_bot htb_lt).1
  let idx_w := jD s_bot - jD s_top
  let idx_u := (L_D.length - jD s_top) + iD s_bot
  have hidx_wu : idx_w < idx_u := by have := hjD_lt s_bot; omega
  obtain ⟨hidx_w_lt, hw_Lb⟩ := hLb_w s_bot htb_lt
  obtain ⟨hidx_u_lt, hu_Lb⟩ := hLb_u s_bot htb_lt
  let γ_bot := (R (ord s_bot)).reverse.copy hw_Lb.symm hu_Lb.symm
  have hγb_path : γ_bot.IsPath := SimpleGraph.Walk.IsPath.mk'
    (by simpa [γ_bot, SimpleGraph.Walk.support_copy] using (hR_path (ord s_bot)).reverse.support_nodup)
  have hγb_supp : ∀ x, x ∈ γ_bot.support ↔ x ∈ (R (ord s_bot)).support := fun x => by
    simp [γ_bot, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse]
  have hγb_int : ∀ x ∈ γ_bot.support.tail.dropLast, x ∉ sp1.L₂ := by
    intro x hx hxL
    rw [SimpleGraph.Walk.support_copy] at hx
    obtain ⟨hxR, hne1, hne2⟩ := (walk_mem_tail_dropLast_iff_ne (R (ord s_bot)).reverse (hR_path _).reverse).mp hx
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxR
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hxR
    have hm_le : m ≤ (R (ord s_bot)).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; exact hne2 (walk_support_zero _)
    have hmL : m < (R (ord s_bot)).length := Nat.lt_of_le_of_ne hm_le fun h => by subst h; exact hne1 (walk_support_last _)
    exact (hbelow_top s_bot htb_lt m hm_le hm0 hmL).2.1 ((hsp1.on2 _).mpr hxL)
  have hγb_edges : ∀ e ∈ γ_bot.edges, ¬ PlaneGraph.vCycleHasEdge sp1.L₂ e ∧
      ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag sp1.C₂ z := fun e he =>
    chord_walk_edges_of_int_strictInner hsp1.vcyc2 hsp1.rcyc2 hsp1.on2 (R (ord s_bot)) (hR_len _)
      (hbelow_top s_bot htb_lt) (by simpa [γ_bot, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse] using he)
  obtain ⟨L_low, L_mid, Low_k, Mid_k, _, hLm_cyc, hLow_real, hMid_real, _, ⟨hMid_len, hMid_lab⟩,
      hLlow_mem, hLmid_mem, hLow_on, hMid_on, hsub_low, hsub_mid, hcov_2, hdisj_2, _, _, _, _, _, _⟩ :=
    Γ.split_realCycle_by_chord hsp1.vcyc2 hsp1.rcyc2 hsp1.len2 hsp1.lab2 hidx_wu hidx_u_lt γ_bot hγb_path hγb_int
      (fun e he => (hγb_edges e he).1) (fun e he z hz => (hγb_edges e he).2 z hz)
  -- Vertex info for `L_mid`.
  have hLmid_info : ∀ v ∈ L_mid,
      (v ∈ (P ⟨0, by omega⟩).support ∨ v ∈ (P ⟨2 * r + 3, by omega⟩).support ∨
       v ∈ (R (ord s_top)).support ∨ v ∈ (R (ord s_bot)).support) ∧
      (∃ rw cl : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ v ∈ W.cell rw cl) := by
    intro v hv
    rcases (hLmid_mem v).mp hv with ⟨idx, hidx, hrng, rfl⟩ | hvγ
    · by_cases hlt1 : idx ≤ idx_w
      · have hget := hsp1.L2_get1 idx (by have := hjD_lt s_bot; have := hiD_lt s_top; have := hjD_ge s_top; omega)
        have hmod : (jD s_top + idx) % L_D.length = jD s_top + idx := Nat.mod_eq_of_lt (by have := hjD_lt s_bot; omega)
        rw [hget]
        have heq : L_D[(jD s_top + idx) % L_D.length]'(Nat.mod_lt _ (by have := hLD_cyc.1; omega)) =
            L_D[jD s_top + idx]'(by have := hjD_lt s_bot; omega) := by congr 1
        rw [heq]
        obtain ⟨hPLm, rw, hr1, hr2, hrc⟩ := (hjD_mono s_top s_bot htb_lt).2 (jD s_top + idx)
          (by have := hjD_lt s_bot; omega) (by omega) (by omega)
        exact ⟨Or.inr (Or.inl hPLm), rw, j ⟨2 * r + 3, by omega⟩, hr1, hr2, hrc⟩
      · by_cases hlt2 : idx < L_D.length - (jD s_top - iD s_top)
        · have hget := hsp1.L2_get1 idx hlt2
          have hge_idx : idx_u ≤ idx := by omega
          have hmod : (jD s_top + idx) % L_D.length = idx - (L_D.length - jD s_top) := by
            have := hjD_lt s_top; have := hiD_lt s_top; have := hjD_ge s_top
            rw [show jD s_top + idx = (idx - (L_D.length - jD s_top)) + L_D.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hget]
          have heq : L_D[(jD s_top + idx) % L_D.length]'(Nat.mod_lt _ (by have := hLD_cyc.1; omega)) =
              L_D[idx - (L_D.length - jD s_top)]'(by have := hiD_lt s_top; have := hjD_ge s_top; omega) := by congr 1
          rw [heq]
          obtain ⟨hP0m, rw, hr1, hr2, hrc⟩ := (hiD_anti s_top s_bot htb_lt).2 (idx - (L_D.length - jD s_top))
            (by have := hiD_lt s_top; have := hjD_ge s_top; omega) (by omega) (by omega)
          exact ⟨Or.inl hP0m, rw, j ⟨0, by omega⟩, hr1, hr2, hrc⟩
        · let t := idx - (L_D.length - (jD s_top - iD s_top))
          have ht : t < (R (ord s_top)).length := by have := hsp1.L2_len; omega
          have hget := hsp1.L2_get2 t ht
          have heq_idx : (L_D.length - (jD s_top - iD s_top)) + t = idx := by omega
          have hv_eq : sp1.L₂[idx]'hidx = (R (ord s_top)).support[t]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
            simpa only [heq_idx] using hget
          rw [hv_eq]
          exact ⟨Or.inr (Or.inr (Or.inl (List.getElem_mem _))), hR_rows (ord s_top) _ (List.getElem_mem _)⟩
    · have hvR := (hγb_supp v).mp hvγ
      exact ⟨Or.inr (Or.inr (Or.inr hvR)), hR_rows (ord s_bot) v hvR⟩
  -- `v_star ∈ InStrictInner Mid_k`.
  have hvs_in_Mid : Γ.InStrictInner Mid_k v_star := by
    have hs_top_mid : s_top.1 < s_mid.1 := by dsimp only [s_top, s_mid]; omega
    have hs_mid_bot : s_mid.1 < s_bot.1 := by dsimp only [s_mid, s_bot]; omega
    have hi_mb : iD s_bot < iD s_mid := (hiD_anti s_mid s_bot hs_mid_bot).1
    obtain ⟨hi_mid_lt, hi_mid_eq⟩ := hLb_u s_mid hs_top_mid
    obtain ⟨hj_mid_lt, hj_mid_eq⟩ := hLb_w s_mid hs_top_mid
    have hdisj_mb : ∀ x ∈ (R (ord s_mid)).support, x ∉ γ_bot.support := fun x hx1 hx2 =>
      hdisj_ord s_mid s_bot (fun h => by have := congrArg Fin.val h; dsimp only [s_mid, s_bot] at this; omega)
        x hx1 ((hγb_supp x).mp hx2)
    have hside := chord_split_path_side hsp1.vcyc2 hsp1.rcyc2 hLow_real hMid_real hsp1.on2 hLow_on hMid_on
      hidx_wu hidx_u_lt (SimpleGraph.Walk.start_mem_support γ_bot) (SimpleGraph.Walk.end_mem_support γ_bot)
      hLlow_mem hLmid_mem hsub_low hsub_mid hcov_2 hdisj_2
      (R (ord s_mid)) (hR_len _) hdisj_mb (hbelow_top s_mid hs_top_mid)
      hi_mid_lt hj_mid_lt hi_mid_eq hj_mid_eq
    obtain ⟨mv, hmv, hv_eq⟩ := List.mem_iff_getElem.mp hvs_Rmid
    have hmv_le : mv ≤ (R (ord s_mid)).length := by
      rw [SimpleGraph.Walk.length_support] at hmv; dsimp only [s_mid]; omega
    have hmv0 : 0 < mv := Nat.pos_of_ne_zero fun h => by
      subst h; exact hvs_notP ⟨0, by omega⟩ ((hv_eq.symm.trans (walk_support_zero _)) ▸ hR_end0 _)
    have hmvL : mv < (R (ord s_mid)).length := Nat.lt_of_le_of_ne hmv_le fun h => by
      subst h; exact hvs_notP ⟨2 * r + 3, by omega⟩ ((hv_eq.symm.trans (walk_support_last _)) ▸ hR_endL _)
    exact hv_eq ▸ ((hside.2 (Or.inr (by dsimp only [idx_u]; omega))).2 mv hmv_le hmv0 hmvL).1
  -- Exclusion of `R (ord s')` for `s' < s_top ∨ s_bot < s'`.
  have hexcl_Mid : ∀ s' : Fin (2 * r + 3), (s'.1 < r - k.1 ∨ r + 2 + k.1 < s'.1) →
      ∀ v ∈ (R (ord s')).support, ¬ Γ.InClosedInner Mid_k v := by
    intro s' hs' v hv hcl
    have hcl_Bot : Γ.InClosedInner sp1.C₂ v := by
      rcases hcl with hon | ⟨_, _, x, hlabx, hinx⟩
      · obtain ⟨x, hlabx, hinx⟩ := Γ.exists_insideFlag_of_onCycleVert hMid_real hon
        by_contra hno; exact Γ.not_insideFlag_of_not_inClosedInner hno hlabx (hsub_mid x hinx)
      · by_contra hno; exact Γ.not_insideFlag_of_not_inClosedInner hno hlabx (hsub_mid x hinx)
    rcases hs' with hlt_top | hgt_bot
    · exact habove_top s' hlt_top v hv hcl_Bot
    · have hs_ts' : s_top.1 < s'.1 := lt_trans htb_lt hgt_bot
      have hi_bs' : iD s' < iD s_bot := (hiD_anti s_bot s' hgt_bot).1
      have hj_bs' : jD s_bot < jD s' := (hjD_mono s_bot s' hgt_bot).1
      obtain ⟨hi_s'_lt, hi_s'_eq⟩ := hLb_u s' hs_ts'
      obtain ⟨hj_s'_lt, hj_s'_eq⟩ := hLb_w s' hs_ts'
      have hdisj_bs' : ∀ x ∈ (R (ord s')).support, x ∉ γ_bot.support := fun x hx1 hx2 =>
        hdisj_ord s' s_bot (fun h => by have := congrArg Fin.val h; dsimp only [s_bot] at this; omega)
          x hx1 ((hγb_supp x).mp hx2)
      have hside := chord_split_path_side hsp1.vcyc2 hsp1.rcyc2 hLow_real hMid_real hsp1.on2 hLow_on hMid_on
        hidx_wu hidx_u_lt (SimpleGraph.Walk.start_mem_support γ_bot) (SimpleGraph.Walk.end_mem_support γ_bot)
        hLlow_mem hLmid_mem hsub_low hsub_mid hcov_2 hdisj_2
        (R (ord s')) (hR_len _) hdisj_bs' (hbelow_top s' hs_ts')
        hi_s'_lt hj_s'_lt hi_s'_eq hj_s'_eq
      have hnot_Mid_end : ∀ idx_e (hidx_e : idx_e < sp1.L₂.length), idx_w < idx_e → idx_e < idx_u →
          sp1.L₂[idx_e]'hidx_e ∉ γ_bot.support → ¬ Γ.InClosedInner Mid_k (sp1.L₂[idx_e]'hidx_e) := by
        intro idx_e hidx_e he1 he2 hnotg
        have hnot_Lm : sp1.L₂[idx_e]'hidx_e ∉ L_mid := by
          intro hm'
          rcases (hLmid_mem _).mp hm' with ⟨j', hj', hjrng, heq⟩ | hgm
          · have hnd := List.nodup_iff_injective_getElem.mp hsp1.vcyc2.2.1
            have := Fin.mk.inj (hnd (a₁ := ⟨idx_e, hidx_e⟩) (a₂ := ⟨j', hj'⟩) heq); omega
          · exact hnotg hgm
        exact not_inClosedInner_subcycle_of_onOuter hsp1.rcyc2 hMid_real hsub_mid
          ((hsp1.on2 _).mpr (List.getElem_mem hidx_e)) (fun h => hnot_Lm ((hMid_on _).mp h))
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
      have hm_le : m ≤ (R (ord s')).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
      by_cases hm0 : m = 0
      · subst hm0; rw [walk_support_zero] at hcl
        exact hnot_Mid_end ((L_D.length - jD s_top) + iD s') hi_s'_lt
          (by have := hjD_lt s_bot; dsimp only [idx_w]; omega) (by dsimp only [idx_u]; omega)
          (hi_s'_eq.symm ▸ hdisj_bs' _ (SimpleGraph.Walk.start_mem_support _)) (hi_s'_eq.symm ▸ hcl)
      · by_cases hmL : m = (R (ord s')).length
        · subst hmL; rw [walk_support_last] at hcl
          exact hnot_Mid_end (jD s' - jD s_top) hj_s'_lt
            (by dsimp only [idx_w]; omega) (by have := hjD_lt s'; dsimp only [idx_u]; omega)
            (hj_s'_eq.symm ▸ hdisj_bs' _ (SimpleGraph.Walk.end_mem_support _)) (hj_s'_eq.symm ▸ hcl)
        · exact ((hside.1 ⟨by have := hjD_lt s_bot; dsimp only [idx_w]; omega,
            by dsimp only [idx_u]; omega⟩).2 m hm_le (by omega) (by omega)).2 hcl
  -- Apply `exists_fourWall_cycle` to `Mid_k` with `P (r + 1 - k)` and `P (r + 2 + k)`.
  let cLk := j ⟨r + 1 - k.1, by omega⟩
  let cRk := j ⟨r + 2 + k.1, by omega⟩
  have hv00_Mid : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner Mid_k v₀ := by
    obtain ⟨v₀, hv₀⟩ := W.ambient.cell_nonempty ⟨0, by omega⟩ ⟨0, by omega⟩
    refine ⟨v₀, hv₀, ?_⟩
    rintro (hon | ⟨_, _, x, hlabx, hinx⟩)
    · obtain ⟨rw, cl, _, _, hvc⟩ := (hLmid_info v₀ ((hMid_on v₀).mp hon)).2
      exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
        (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hv₀ hvc
    · exact Γ.not_insideFlag_of_not_inClosedInner (hv00_out_D v₀ hv₀) hlabx (hsp1.sub2 x (hsub_mid x hinx))
  have hcLk_gt0 : 0 < cLk.1 := by have := hj_mono ⟨0, by omega⟩ ⟨r + 1 - k.1, by omega⟩ (by dsimp only; omega); omega
  have hcLk_cs : cLk.1 < c_s.1 := by
    by_cases hk0 : k.1 = 0
    · have heq : (⟨r + 1 - k.1, by omega⟩ : Fin (2 * r + 4)) = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      dsimp only [cLk]; rw [heq]; omega
    · have := hj_mono ⟨r + 1 - k.1, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp only; omega); dsimp only [cLk]; omega
  have hcs_cRk : c_s.1 < cRk.1 := by
    have := hj_mono ⟨r + 1, by omega⟩ ⟨r + 2 + k.1, by omega⟩ (by dsimp only; omega); dsimp only [cRk]; omega
  have hcRk_ltq : cRk.1 + 1 < q := by
    have := hj_mono ⟨r + 2 + k.1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega); omega
  obtain ⟨L_k, C_k, _, hCk_real, hCk_on, hCk_vs, hCk_inMid, hCk_sub, hCk_box⟩ :=
    exists_fourWall_cycle W hq hr_lo hr_le hr_hi hcLk_gt0 (by omega) hcRk_ltq
      (P ⟨r + 1 - k.1, by omega⟩) (hP ⟨r + 1 - k.1, by omega⟩)
      (P ⟨r + 2 + k.1, by omega⟩) (hP ⟨r + 2 + k.1, by omega⟩)
      (by omega) (by omega) hcLk_cs hcs_cRk hvs_cell
      hLm_cyc hMid_real hMid_len hMid_lab hMid_on hvs_in_Mid
      (fun v hv => (hLmid_info v hv).2) hv00_Mid
  refine ⟨⟨C_k, Mid_k⟩, ⟨hCk_real, hMid_real, hCk_vs, ?_, ?_, fun v hv => hCk_box v ((hCk_on v).mp hv), hexcl_Mid, ?_⟩⟩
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
  · intro v hv0 hcl
    rcases hcl with hon | ⟨_, _, x, hlabx, hinx⟩
    · obtain ⟨rw, cl, _, _, _, _, hvc⟩ := hCk_box v ((hCk_on v).mp hon)
      exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
        (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hv0 hvc
    · exact Γ.not_insideFlag_of_not_inClosedInner (hv00_out_D v hv0) hlabx (hsp1.sub2 x (hsub_mid x (hCk_inMid x hinx)))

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
  have hj_mono := gap_mono j hj_gap
  let c0 := j ⟨0, by omega⟩
  let cL := j ⟨2 * r + 3, by omega⟩
  let P0 := P ⟨0, by omega⟩
  let PL := P ⟨2 * r + 3, by omega⟩
  have h0L_gap : c0.1 + 1 < cL.1 := hj_mono ⟨0, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega)
  obtain ⟨L_D, D, M, hLD_cyc, hD_real, ⟨hD_len, hD_lab⟩, hD_on, hM_lt, hv00_out_D, hD_in_strip,
      hLD_int_row, hPL_in_D, hPL_ord_D, hPR_in_D, hPR_ord_D⟩ :=
    W.exists_column_strip_cycle hq c0 cL hj0 h0L_gap hj_last P0 (hP ⟨0, by omega⟩) PL (hP ⟨2 * r + 3, by omega⟩)
  have hdisj_P0_PL : Disjoint {v | v ∈ P0.support} {v | v ∈ PL.support} := by
    rw [Set.disjoint_left]; intro v h1 h2
    obtain ⟨_, hr1⟩ := (hP ⟨0, by omega⟩).1.2.1 v h1
    obtain ⟨_, hr2⟩ := (hP ⟨2 * r + 3, by omega⟩).1.2.1 v h2
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
      (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hr1 hr2
  have hex_R := fun a : Fin (2 * r + 3) =>
    exists_minimal_connecting_subpath (Q a) (hQ_path a) {v | v ∈ P0.support} {v | v ∈ PL.support}
      hdisj_P0_PL (hQ_hit0 a) (hQ_hitLast a)
  let uR (a : Fin (2 * r + 3)) := (hex_R a).choose
  let wR (a : Fin (2 * r + 3)) := (hex_R a).choose_spec.choose
  let R (a : Fin (2 * r + 3)) : Γ.adj.Walk (uR a) (wR a) := (hex_R a).choose_spec.choose_spec.choose
  have hR_spec (a : Fin (2 * r + 3)) := (hex_R a).choose_spec.choose_spec.choose_spec
  have hR_disj : ∀ a b, a ≠ b → ∀ x ∈ (R a).support, x ∉ (R b).support := fun a b hne x hx1 hx2 =>
    hQ_disj a b hne x ((hR_spec a).2.2.2.1 x hx1) ((hR_spec b).2.2.2.1 x hx2)
  have hR_rows : ∀ a, ∀ x ∈ (R a).support, ∃ rw cl : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ x ∈ W.cell rw cl :=
    fun a x hx => hQ_rows a x ((hR_spec a).2.2.2.1 x hx)
  have hR_pos0 : ∀ a, ∃ (k : ℕ) (hk : k ≤ P0.length) (rw : Fin q),
      r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ uR a ∈ W.cell rw c0 ∧
      P0.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = uR a := by
    intro a
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (hR_spec a).1
    obtain ⟨rw, cl, hr1, hr2, hcell⟩ := hR_rows a (uR a) (SimpleGraph.Walk.start_mem_support _)
    obtain ⟨_, hcell'⟩ := (hP ⟨0, by omega⟩).1.2.1 (uR a) (hR_spec a).1
    have hcl : cl = c0 := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ (fun h => hne (congrArg Prod.snd h))) hcell hcell'
    exact ⟨k, by rw [SimpleGraph.Walk.length_support] at hk; omega, rw, hr1, hr2, hcl ▸ hcell, hkeq⟩
  have hR_posL : ∀ a, ∃ (k : ℕ) (hk : k ≤ PL.length) (rw : Fin q),
      r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ wR a ∈ W.cell rw cL ∧
      PL.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = wR a := by
    intro a
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (hR_spec a).2.1
    obtain ⟨rw, cl, hr1, hr2, hcell⟩ := hR_rows a (wR a) (SimpleGraph.Walk.end_mem_support _)
    obtain ⟨_, hcell'⟩ := (hP ⟨2 * r + 3, by omega⟩).1.2.1 (wR a) (hR_spec a).2.1
    have hcl : cl = cL := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ (fun h => hne (congrArg Prod.snd h))) hcell hcell'
    exact ⟨k, by rw [SimpleGraph.Walk.length_support] at hk; omega, rw, hr1, hr2, hcl ▸ hcell, hkeq⟩
  have hR_len_ge2 : ∀ a, 2 ≤ (R a).length := fun a => by
    obtain ⟨_, _, ru, _, _, hru, _⟩ := hR_pos0 a
    obtain ⟨_, _, rw, _, _, hrw, _⟩ := hR_posL a
    exact strip_chord_len_ge2 W h0L_gap (R a) hru hrw
  have hR_int_in_D : ∀ a (k : ℕ) (hk : k ≤ (R a).length), 0 < k → k < (R a).length →
      Γ.InStrictInner D ((R a).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := fun a => by
    obtain ⟨_, _, ru, _, _, hru, _⟩ := hR_pos0 a
    obtain ⟨_, _, rw, _, _, hrw, _⟩ := hR_posL a
    exact strip_chord_int_in_D W hr_lo hr_hi h0L_gap hD_real hD_on hD_in_strip hLD_int_row
      (R a) hru hrw (hR_rows a) (hR_spec a).2.2.2.2
  let pos0 (a : Fin (2 * r + 3)) : ℕ := (hR_pos0 a).choose
  have hpos0_inj : Function.Injective pos0 := by
    intro a b heq; by_contra hne
    have ha_eq := (hR_pos0 a).choose_spec.choose_spec.choose_spec.2.2.2
    have hb_eq := (hR_pos0 b).choose_spec.choose_spec.choose_spec.2.2.2
    have hu_eq : uR a = uR b := by rw [← ha_eq, ← hb_eq]; congr 1
    exact hR_disj a b hne (uR a) (SimpleGraph.Walk.start_mem_support (R a))
      (hu_eq.symm ▸ SimpleGraph.Walk.start_mem_support (R b))
  obtain ⟨ord, hord_inj, hord_mono⟩ := rank_strictMono_perm pos0 hpos0_inj
  have hex_iD : ∀ s : Fin (2 * r + 3), ∃ (i : ℕ) (_ : i < M), L_D[i]'(by omega) = uR (ord s) := fun s => by
    obtain ⟨k, hk, rw, hr1, hr2, hcell, hkeq⟩ := hR_pos0 (ord s)
    obtain ⟨i, _, hiM, higet⟩ := hPL_in_D k hk rw (by omega) (by omega) (hkeq.symm ▸ hcell)
    exact ⟨i, hiM, higet.trans hkeq⟩
  have hex_jD : ∀ s : Fin (2 * r + 3), ∃ (j' : ℕ) (_ : j' < L_D.length), M ≤ j' ∧ L_D[j']'‹_› = wR (ord s) := fun s => by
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
  have hiD_anti : ∀ s₁ s₂ : Fin (2 * r + 3), s₁.1 < s₂.1 →
      iD s₂ < iD s₁ ∧
      ∀ (idx : ℕ) (hidx : idx < L_D.length), iD s₂ ≤ idx → idx ≤ iD s₁ →
        L_D[idx]'hidx ∈ P0.support ∧
        ∃ rw : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ L_D[idx]'hidx ∈ W.cell rw c0 := by
    intro s₁ s₂ hlt
    have hs1 := (hR_pos0 (ord s₁)).choose_spec
    have hs2 := (hR_pos0 (ord s₂)).choose_spec
    obtain ⟨rw1, hrw1a, hrw1b, hcell1, h1eq⟩ := hs1.choose_spec
    obtain ⟨rw2, hrw2a, hrw2b, hcell2, h2eq⟩ := hs2.choose_spec
    obtain ⟨hanti, _, hbet⟩ := hPL_ord_D (pos0 (ord s₁)) (pos0 (ord s₂)) hs1.choose hs2.choose
      rw1 rw2 (hord_mono s₁ s₂ hlt) (by omega) (by omega) (by omega) (by omega)
      (by rw [h1eq]; exact hcell1) (by rw [h2eq]; exact hcell2)
      (iD s₁) (iD s₂) (hiD_len s₁) (hiD_len s₂)
      ((hiD_eq s₁).trans h1eq.symm) ((hiD_eq s₂).trans h2eq.symm)
    exact ⟨hanti, fun idx hidx h1 h2 => by
      obtain ⟨hP, rw, _, _, hrc⟩ := hbet idx hidx h1 h2; exact ⟨hP, rw, by omega, by omega, hrc⟩⟩
  have hjD_mono : ∀ s₁ s₂ : Fin (2 * r + 3), s₁.1 < s₂.1 →
      jD s₁ < jD s₂ ∧
      ∀ (idx : ℕ) (hidx : idx < L_D.length), jD s₁ ≤ idx → idx ≤ jD s₂ →
        L_D[idx]'hidx ∈ PL.support ∧
        ∃ rw : Fin q, r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ L_D[idx]'hidx ∈ W.cell rw cL := by
    intro s₁ s₂ hlt
    obtain ⟨sp, hsp⟩ := concentric_cut_D hLD_cyc hD_real hD_len hD_lab hD_on
      (lt_of_lt_of_le (hiD_lt s₁) (hjD_ge s₁)) (hjD_lt s₁)
      (R (ord s₁)) (hR_spec _).2.2.1 (hR_len_ge2 _) (hiD_eq s₁) (hjD_eq s₁) (hR_int_in_D _)
    have hne : ord s₂ ≠ ord s₁ := fun h => by have := congrArg Fin.val (hord_inj h); omega
    have hside := chord_split_path_side hLD_cyc hD_real hsp.rcyc1 hsp.rcyc2 hD_on hsp.on1 hsp.on2
      (lt_of_lt_of_le (hiD_lt s₁) (hjD_ge s₁)) (hjD_lt s₁)
      ((hiD_eq s₁).symm ▸ SimpleGraph.Walk.start_mem_support _)
      ((hjD_eq s₁).symm ▸ SimpleGraph.Walk.end_mem_support _)
      hsp.mem1 hsp.mem2 hsp.sub1 hsp.sub2 hsp.cov hsp.disj
      (R (ord s₂)) (hR_len_ge2 _) (hR_disj _ _ hne) (hR_int_in_D _)
      (hiD_len s₂) (hjD_lt s₂) (hiD_eq s₂) (hjD_eq s₂)
    have hj_lt : jD s₁ < jD s₂ :=
      ((hside.2 (Or.inl (hiD_anti s₁ s₂ hlt).1)).1).resolve_left (by have := hiD_lt s₁; have := hjD_ge s₂; omega)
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
        exact hR_disj _ _ hne (wR (ord s₂)) (SimpleGraph.Walk.end_mem_support _)
          ((hk2eq.symm.trans hk1eq).symm ▸ SimpleGraph.Walk.end_mem_support _)
    obtain ⟨_, _, hbet⟩ := hPR_ord_D k₁ k₂ hk1 hk2 rw1 rw2 hk12 (by omega) (by omega) (by omega) (by omega)
      (hk1eq.symm ▸ hcell1) (hk2eq.symm ▸ hcell2) (jD s₁) (jD s₂) (hjD_lt s₁) (hjD_lt s₂)
      ((hjD_eq s₁).trans hk1eq.symm) ((hjD_eq s₂).trans hk2eq.symm)
    exact ⟨hj_lt, fun idx hidx h1 h2 => by
      obtain ⟨hPLm, rw, _, _, hrc⟩ := hbet idx hidx h1 h2; exact ⟨hPLm, rw, by omega, by omega, hrc⟩⟩
  let s_mid : Fin (2 * r + 3) := ⟨r + 1, by omega⟩
  let c_s : Fin q := ⟨(j ⟨r + 1, by omega⟩).1 + 1, by
    have := hj_mono ⟨r + 1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega); omega⟩
  have hvs_ex : ∃ (v_star : ℕ) (r_s : Fin q),
      v_star ∈ (R (ord s_mid)).support ∧ v_star ∈ W.cell r_s c_s ∧ r_lo ≤ r_s.1 ∧ r_s.1 ≤ r_hi := by
    obtain ⟨_, _, ru, _, _, hru, _⟩ := hR_pos0 (ord s_mid)
    obtain ⟨_, _, rw, _, _, hrw, _⟩ := hR_posL (ord s_mid)
    have h1 := hj_mono ⟨0, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp only; omega)
    have h2 := hj_mono ⟨r + 1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega)
    obtain ⟨v_star, r_s, hvsR, hvsc⟩ := walk_hits_col_between W (R (ord s_mid))
      (fun x hx => by obtain ⟨r', c', _, _, hc⟩ := hR_rows _ x hx; exact ⟨r', c', hc⟩)
      hru hrw c_s (by dsimp only [c_s, c0]; omega) (by dsimp only [c_s, cL]; omega)
    obtain ⟨r_s', c_s', hr1, hr2, hvsc'⟩ := hR_rows (ord s_mid) v_star hvsR
    have heq : (r_s, c_s) = (r_s', c_s') := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvsc hvsc'
    rcases Prod.mk.inj heq with ⟨rfl, _⟩
    exact ⟨v_star, r_s, hvsR, hvsc, hr1, hr2⟩
  obtain ⟨v_star, r_s, hvs_Rmid, hvs_cell, hvs_r1, hvs_r2⟩ := hvs_ex
  have hvs_notP : ∀ m : Fin (2 * r + 4), v_star ∉ (P m).support := by
    intro m hm
    obtain ⟨_, hrm⟩ := (hP m).1.2.1 v_star hm
    have hne_c : c_s.1 ≠ (j m).1 := by
      rcases lt_trichotomy m.1 (r + 1) with hlt | heq | hgt
      · have := hj_mono m ⟨r + 1, by omega⟩ hlt; dsimp only [c_s]; omega
      · have hm_eq : m = ⟨r + 1, by omega⟩ := Fin.ext heq; rw [hm_eq]; dsimp only [c_s]; omega
      · have := hj_mono ⟨r + 1, by omega⟩ m hgt; dsimp only [c_s]; omega
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
      (fun h => hne_c (congrArg (fun p => p.2.1) h))) hvs_cell hrm
  have hsh := fun k : Fin (r + 1) => concentric_build_shell W hq r hr_lo hr_le hr_hi j hj_mono hj0 hj_last
    P hP R (fun a => (hR_spec a).2.2.1) hR_len_ge2 hR_disj hR_rows (fun a => (hR_spec a).1) (fun a => (hR_spec a).2.1)
    ord hord_inj hLD_cyc hD_real hD_len hD_lab hD_on hv00_out_D iD jD hiD_lt hiD_len hiD_eq hjD_lt hjD_ge hjD_eq
    hR_int_in_D hiD_anti hjD_mono rfl hvs_Rmid hvs_cell hvs_r1 hvs_r2 hvs_notP k
  let sh (k : Fin (r + 1)) := (hsh k).choose
  have hshp (k : Fin (r + 1)) := (hsh k).choose_spec
  let Craw (k : Fin (r + 1)) := (sh k).C_k
  have hCraw_disj : ∀ k₁ k₂ : Fin (r + 1), k₁ ≠ k₂ → ∀ v, ¬ (Γ.OnCycleVert (Craw k₁) v ∧ Γ.OnCycleVert (Craw k₂) v) := by
    have hlt_disj : ∀ k₁ k₂ : Fin (r + 1), k₁.1 < k₂.1 → ∀ v, ¬ (Γ.OnCycleVert (Craw k₁) v ∧ Γ.OnCycleVert (Craw k₂) v) := by
      intro k₁ k₂ hlt v ⟨hv1, hv2⟩
      have hv_M1 := (hshp k₁).C_in_Mid v hv1
      obtain ⟨rw, cl, _, _, hcl1, hcl2, hvc⟩ := (hshp k₁).C_box v hv1
      rcases (hshp k₂).C_verts v hv2 with hRt | hRb | hPL2 | hPR2
      · exact (hshp k₁).excl_Mid ⟨r - k₂.1, by omega⟩ (Or.inl (by dsimp only; omega)) v hRt hv_M1
      · exact (hshp k₁).excl_Mid ⟨r + 2 + k₂.1, by omega⟩ (Or.inr (by dsimp only; omega)) v hRb hv_M1
      · obtain ⟨_, hr'⟩ := (hP ⟨r + 1 - k₂.1, by omega⟩).1.2.1 v hPL2
        have hgap := hj_mono ⟨r + 1 - k₂.1, by omega⟩ ⟨r + 1 - k₁.1, by omega⟩ (by dsimp only; omega)
        exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
          (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hvc hr'
      · obtain ⟨_, hr'⟩ := (hP ⟨r + 2 + k₂.1, by omega⟩).1.2.1 v hPR2
        have hgap := hj_mono ⟨r + 2 + k₁.1, by omega⟩ ⟨r + 2 + k₂.1, by omega⟩ (by dsimp only; omega)
        exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _
          (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hvc hr'
    intro k₁ k₂ hne v hv
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hlt_disj k₁ k₂ hlt v hv
    · exact hlt_disj k₂ k₁ hgt v ⟨hv.2, hv.1⟩
  obtain ⟨π, _, hconc, hvs_C0⟩ := Γ.exists_concentric_of_disjoint_enclosing r Craw
    (fun k => (hshp k).rcyc_C) hCraw_disj (fun k => (hshp k).vs_in)
  refine ⟨v_star, fun k => Craw (π k),
    ⟨ord s_mid, (hR_spec (ord s_mid)).2.2.2.1 v_star hvs_Rmid⟩,
    hvs_notP,
    ⟨r_s, c_s, hvs_r1, hvs_r2,
      by have := hj_mono ⟨0, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp only; omega); dsimp only [c_s]; omega,
      by have := hj_mono ⟨r + 1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega); dsimp only [c_s]; omega,
      hvs_cell⟩,
    hconc, hvs_C0, ?_, ?_, fun k => (hshp (π k)).v00_out⟩
  · intro k v hv
    rcases (hshp (π k)).C_verts v hv with h1 | h2 | h3 | h4
    · exact Or.inl ⟨ord ⟨r - (π k).1, by omega⟩, (hR_spec _).2.2.2.1 v h1⟩
    · exact Or.inl ⟨ord ⟨r + 2 + (π k).1, by omega⟩, (hR_spec _).2.2.2.1 v h2⟩
    · exact Or.inr ⟨⟨r + 1 - (π k).1, by omega⟩, h3⟩
    · exact Or.inr ⟨⟨r + 2 + (π k).1, by omega⟩, h4⟩
  · intro k v hv
    obtain ⟨rw, cl, hr1, hr2, hc1, hc2, hvc⟩ := (hshp (π k)).C_box v hv
    have h0L := hj_mono ⟨0, by omega⟩ ⟨r + 1 - (π k).1, by omega⟩ (by dsimp only; omega)
    have hRL := hj_mono ⟨r + 2 + (π k).1, by omega⟩ ⟨2 * r + 3, by omega⟩ (by dsimp only; omega)
    exact ⟨rw, cl, hr1, hr2, by omega, by omega, hvc⟩

end Workspace

end MinorDecomp
