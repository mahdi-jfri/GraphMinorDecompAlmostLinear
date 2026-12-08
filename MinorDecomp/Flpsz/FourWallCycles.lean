module

public import MinorDecomp.Flpsz.FourWall
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# 4-Wall Strip Cycles, Chord-Cutting Induction, and Concentric Cycles (`FourWallCycles.lean`)

This file builds on `FourWall.lean` to complete the direct 4-wall concentric-cycle theorem
`exists_concentric_cycles_of_crossing_paths` used by `[FLPSZ, Lemma 11.3]`:

* `PlaneGraph.vertexCycle_of_realCycle`: extract the underlying `IsVertexCycle` vertex list from
  any real flag cycle `C` (`3 ≤ C.length`).
* `Workspace.exists_column_chord_split`: split the ambient collar cycle `C_amb` by an oriented
  column `P` at column `c` (`0 < c`, `c + 1 < q`) into `LeftC` (enclosing interior rows in columns
  `< c`) and `RightC` (enclosing interior rows in columns `> c`).
* `Workspace.exists_column_strip_cycle`: cut `C_amb` by two oriented columns `P_L, P_R`
  (`c_L + 1 < c_R`) to obtain the strip cycle `D` enclosing all interior rows in columns
  `(c_L, c_R)`.
* `exists_fourWall_cycle`: single-loop strong induction on `#{f | InsideFlag H f}` cutting a
  chamber `Mid_k` by interior edges of `P_L` and `P_R` simultaneously to extract a real cycle
  `C_k` enclosing `v*` inside the 4-wall subgraph and columns `[j_L, j_R]`.
* `exists_concentric_cycles_of_crossing_paths`: main theorem producing `v*` (avoiding all alternate
  columns) and `r + 1` concentric real cycles `C₀, …, C_r` in the crossing grid.
-/

namespace MinorDecomp

/-! ## Step 1: Extracting vertex lists from real cycles & basic walk helpers -/

namespace PlaneGraph

/-- Extract the simple vertex cycle `L` (`3 ≤ L.length`, `L.Nodup`, cyclic edges in `Γ.adj`)
directly from any real flag cycle `C` with `3 ≤ C.length`. -/
public theorem vertexCycle_of_realCycle (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) (h3 : 3 ≤ C.length) :
    ∃ L : List ℕ,
      Γ.IsVertexCycle L ∧
      ∃ hlen : C.length = L.length,
        (∀ (i : ℕ) (hi : i < L.length), Γ.map.lab (C[i]'(hlen.symm ▸ hi)) = some (L[i]'hi)) ∧
        (∀ v, Γ.OnCycleVert C v ↔ v ∈ L) := by
  let L : List ℕ := C.map fun c => (Γ.map.lab c).getD 0
  have hlen : C.length = L.length := by simp [L]
  have hlab_i : ∀ (i : ℕ) (hi : i < L.length),
      Γ.map.lab (C[i]'(hlen.symm ▸ hi)) = some (L[i]'hi) := by
    intro i hi
    have hiC : i < C.length := hlen.symm ▸ hi
    have hreal := hC.2 (C[i]'hiC) (List.getElem_mem hiC)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 _ hreal).1
    have hget : L[i]'hi = v := by simp [L, hv]
    rw [hget]; exact hv
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    have hli := hlab_i i.1 i.2
    have hlj := hlab_i j.1 j.2
    have hsame_v := Γ.map_valid.1.2.2 _ _ (L[i.1]'i.2) hli (hlj.trans (congrArg some hij.symm))
    by_contra hne
    have hne_C : (⟨i.1, hlen.symm ▸ i.2⟩ : Fin C.length) ≠ ⟨j.1, hlen.symm ▸ j.2⟩ :=
      fun h => hne (Fin.ext (Fin.mk.inj h))
    exact hC.1.2.1 _ _ hne_C hsame_v
  have hadj : ∀ (i : ℕ) (hi : i < L.length),
      Γ.adj.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hiC : i < C.length := hlen.symm ▸ hi
    have hreal := hC.2 (C[i]'hiC) (List.getElem_mem hiC)
    have hnext := hC.1.2.2.2 ⟨i, hiC⟩
    have hlab_eq := NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 hnext
    have hidx : C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1.1) =
        C[(i + 1) % L.length]'(hlen.symm ▸ Nat.mod_lt _ (by omega)) := by
      congr 1; simp [hlen]
    exact ⟨C[i]'hiC, hreal, hlab_i i hi,
      hlab_eq.trans (by rw [hidx]; exact hlab_i ((i + 1) % L.length) (Nat.mod_lt _ (by omega)))⟩
  refine ⟨L, ⟨by omega, hnodup, hadj⟩, hlen, hlab_i, fun v => ?_⟩
  constructor
  · rintro ⟨c, hc, hlabc⟩
    obtain ⟨i, hiC, rfl⟩ := List.mem_iff_getElem.mp hc
    have hiL : i < L.length := hlen ▸ hiC
    have heq : L[i]'hiL = v := Option.some.inj ((hlab_i i hiL).symm.trans hlabc)
    exact heq ▸ List.getElem_mem hiL
  · intro hv
    obtain ⟨i, hiL, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨C[i]'(hlen.symm ▸ hiL), List.getElem_mem _, hlab_i i hiL⟩

/-- In a `PlaneGraph`, if `InStrictInner C u` and `u ~ v` (`Γ.adj.Adj u v`), then `v ∈ InClosedInner C`.
Equivalently, if `¬ InClosedInner C u` and `u ~ v`, then `¬ InStrictInner C v`. -/
public theorem not_inStrictInner_of_adj_not_inClosedInner (Γ : PlaneGraph)
    {C : List (Fin Γ.map.F)} (hC : Γ.map.toMap.IsCycle C)
    {u v : ℕ} (hu : ¬ Γ.InClosedInner C u) (huv : Γ.adj.Adj u v) :
    ¬ Γ.InStrictInner C v := by
  intro hv
  exact hu (Γ.adj_closedInner_of_strictInner hC hv huv.symm)

/-- If a vertex `v` lies on a real cycle `C` (`OnCycleVert C v`), then `v` has at least one incident
flag in `InsideFlag C`! -/
public theorem exists_insideFlag_of_onCycleVert (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) {v : ℕ} (hv : Γ.OnCycleVert C v) :
    ∃ x : Fin Γ.map.F, Γ.map.lab x = some v ∧ Γ.InsideFlag C x := by
  rcases hv with ⟨c, hc, hlab⟩
  have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hC.1
  rcases htwo.2.2 c hc Γ.outerFace with hc_out | ht2c_out
  · refine ⟨Γ.map.t2 c, (Γ.map_valid.1.2.1 c).2.trans hlab, fun h => ?_⟩
    exact htwo.2.1 c hc (Relation.EqvGen.trans _ _ _ hc_out.symm h)
  · refine ⟨c, hlab, fun h => ?_⟩
    exact htwo.2.1 c hc (Relation.EqvGen.trans _ _ _ h.symm ht2c_out)

/-- Any two flags in `InsideFlag C` (for a real cycle `C` in `Γ`) are in the same `SameFaceSide C`
equivalence class. -/
public theorem sameFaceSide_of_insideFlags (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) {x y : Fin Γ.map.F}
    (hx : Γ.InsideFlag C x) (hy : Γ.InsideFlag C y) :
    Γ.map.toMap.SameFaceSide C x y := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C (List.ne_nil_of_length_pos hC.1.1)
  have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hC.1
  rcases htwo.2.2 c hc Γ.outerFace with hc_out | ht2c_out
  · have h1 := (htwo.2.2 c hc x).resolve_left (fun h => hx (Relation.EqvGen.trans _ _ _ hc_out h.symm))
    have h2 := (htwo.2.2 c hc y).resolve_left (fun h => hy (Relation.EqvGen.trans _ _ _ hc_out h.symm))
    exact Relation.EqvGen.trans _ _ _ h1 h2.symm
  · have h1 := (htwo.2.2 c hc x).resolve_right (fun h => hx (Relation.EqvGen.trans _ _ _ ht2c_out h.symm))
    have h2 := (htwo.2.2 c hc y).resolve_right (fun h => hy (Relation.EqvGen.trans _ _ _ ht2c_out h.symm))
    exact Relation.EqvGen.trans _ _ _ h1 h2.symm

end PlaneGraph

/-! ## Step 2: Column chord split (`Workspace.exists_column_chord_split`) and strip cycle -/

namespace Workspace

/-- Helper: concatenate two simple paths `p₁ : Walk a b` and `p₂ : Walk b c` whose only common
vertex is `b`, producing a simple path `p₁.append p₂`. -/
private theorem isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p₁ : G.Walk a b) (p₂ : G.Walk b c) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hinter : ∀ x, x ∈ p₁.support → x ∈ p₂.support → x = b) :
    (p₁.append p₂).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hp₁.support_nodup, hp₂.support_nodup.sublist (List.tail_sublist _), ?_⟩
  intro x hx1 y hy2 hxy
  subst hxy
  have hxb : x = b := hinter x hx1 (List.mem_of_mem_tail hy2)
  subst hxb
  cases p₂ with
  | nil => simp at hy2
  | cons _ rest =>
    have hnd2 := hp₂.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hy2
    exact hnd2.1 hy2

/-- Helper: build an interior simple chord `γ_P` of the ambient collar cycle `C_amb` from a
`c`-oriented column `P` of `W` (`0 < c`, `c + 1 < q`), connecting a vertex `v_top ∈ C_amb` in
ambient cell `(1, c + 2)` to a vertex `v_bot ∈ C_amb` in ambient cell `(q + 2, c + 2)` while
staying in ambient column `c + 2` and agreeing with `P` on all rows `1 .. q - 2`. -/
public theorem exists_column_chord_on_ambient {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) (c : Fin q)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumn (by omega) c P)
    {C_amb : List (Fin Γ.map.F)}
    (_hC_sub : ∀ v, Γ.OnCycleVert C_amb v →
      ∃ p ∈ rectPerim (⟨1, by omega⟩ : Fin (q + 4)) ⟨q + 2, by omega⟩
        ⟨1, by omega⟩ ⟨q + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
        v ∈ W.ambient.cell p.1 p.2)
    (hC_hit : ∀ p ∈ rectPerim (⟨1, by omega⟩ : Fin (q + 4)) ⟨q + 2, by omega⟩
        ⟨1, by omega⟩ ⟨q + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
        ∃ v ∈ W.ambient.cell p.1 p.2, Γ.OnCycleVert C_amb v)
    (hC_in : ∀ (r c' : Fin (q + 4)), 1 < r.1 → r.1 < q + 2 → 1 < c'.1 → c'.1 < q + 2 →
        ∀ v ∈ W.ambient.cell r c', Γ.InStrictInner C_amb v) :
    ∃ (v_top v_bot : ℕ) (γ : Γ.adj.Walk v_top v_bot),
      Γ.OnCycleVert C_amb v_top ∧ Γ.OnCycleVert C_amb v_bot ∧
      v_top ∈ W.ambient.cell ⟨1, by omega⟩ ⟨c.1 + 2, by omega⟩ ∧
      v_bot ∈ W.ambient.cell ⟨q + 2, by omega⟩ ⟨c.1 + 2, by omega⟩ ∧
      γ.IsPath ∧
      (∀ x ∈ γ.support.tail.dropLast, ¬ Γ.OnCycleVert C_amb x) ∧
      (∀ x ∈ γ.support, ∃ r : Fin (q + 4), 1 ≤ r.1 ∧ r.1 ≤ q + 2 ∧
        x ∈ W.ambient.cell r ⟨c.1 + 2, by omega⟩) ∧
      (∀ x ∈ γ.support, ∀ r : Fin q, 0 < r.1 → r.1 + 1 < q → x ∈ W.cell r c → x ∈ P.support) ∧
      (∀ x ∈ P.support, ∀ r : Fin q, 0 < r.1 → r.1 + 1 < q → x ∈ W.cell r c → x ∈ γ.support) ∧
      (∀ x y, s(x, y) ∈ γ.edges → ∀ r : Fin q, 0 < r.1 → r.1 + 1 < q → x ∈ W.cell r c →
        s(x, y) ∈ P.edges) ∧
      (∀ (k₁ k₂ : ℕ) (hk1 : k₁ ≤ P.length) (hk2 : k₂ ≤ P.length), k₁ < k₂ →
        (∃ r₁ : Fin q, 0 < r₁.1 ∧ r₁.1 + 1 < q ∧
          P.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₁ c) →
        (∃ r₂ : Fin q, 0 < r₂.1 ∧ r₂.1 + 1 < q ∧
          P.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₂ c) →
        ∃ (m₁ m₂ : ℕ) (_ : m₁ < γ.length) (_ : m₂ < γ.length),
          0 < m₁ ∧ m₁ < m₂ ∧
          γ.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            P.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
          γ.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            P.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
          (∀ (m : ℕ) (hm : m ≤ γ.length), m₁ ≤ m → m ≤ m₂ →
            ∃ (k : ℕ) (hk : k ≤ P.length), k₁ ≤ k ∧ k ≤ k₂ ∧
              γ.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) := by
  classical
  let ar₁ : Fin (q + 4) := ⟨1, by omega⟩
  let ar₂ : Fin (q + 4) := ⟨q + 2, by omega⟩
  let ac₁ : Fin (q + 4) := ⟨1, by omega⟩
  let ac₂ : Fin (q + 4) := ⟨q + 2, by omega⟩
  let per := rectPerim ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ac₁, ac₂]; omega)
  obtain ⟨_, _, hper_mem, _, _⟩ :=
    GridPartition.rectPerim_props ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ac₁, ac₂]; omega)
  let p_top : Fin (q + 4) × Fin (q + 4) := (ar₁, ⟨c.1 + 2, by omega⟩)
  let p_bot : Fin (q + 4) × Fin (q + 4) := (ar₂, ⟨c.1 + 2, by omega⟩)
  have hp_top_mem : p_top ∈ per := (hper_mem p_top).mpr (Or.inl ⟨rfl, by dsimp only [p_top, ac₁]; omega, by dsimp only [p_top, ac₂]; omega⟩)
  have hp_bot_mem : p_bot ∈ per := (hper_mem p_bot).mpr (Or.inr (Or.inl ⟨rfl, by dsimp only [p_bot, ac₁]; omega, by dsimp only [p_bot, ac₂]; omega⟩))
  obtain ⟨w_top, hw_top_cell, hw_top_C⟩ := hC_hit p_top hp_top_mem
  obtain ⟨w_bot, hw_bot_cell, hw_bot_C⟩ := hC_hit p_bot hp_bot_mem
  -- Connect `w_top` to `uP ∈ W.cell 0 c = ambient.cell 2 (c+2)` inside `(1, c+2) ∪ (2, c+2)`.
  let TopPred : Fin (q + 4) × Fin (q + 4) → Prop :=
    fun p => (p = p_top) ∨ (p = (⟨2, by omega⟩, ⟨c.1 + 2, by omega⟩))
  have hTop_conn := W.ambient.cellUnion_connected TopPred fun p₁ p₂ hp₁ hp₂ => by
    have hadj_tb : CellGridAdj p_top (⟨2, by omega⟩, ⟨c.1 + 2, by omega⟩) := by
      dsimp only [CellGridAdj, p_top, ar₁]; omega
    have hadj_bt : CellGridAdj (⟨2, by omega⟩, ⟨c.1 + 2, by omega⟩) p_top := by
      dsimp only [CellGridAdj, p_top, ar₁]; omega
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, hadj_tb⟩
    · exact Relation.ReflTransGen.single ⟨Or.inr rfl, Or.inl rfl, hadj_bt⟩
    · exact Relation.ReflTransGen.refl
  obtain ⟨wt_raw, hwt_sub⟩ := hTop_conn w_top ⟨p_top, Or.inl rfl, hw_top_cell⟩
    uP ⟨(⟨2, by omega⟩, ⟨c.1 + 2, by omega⟩), Or.inr rfl, hP.2.1⟩
  -- Minimize `wt_raw.toPath` between `{v | OnCycleVert C_amb v}` and `{v | v ∈ P.support}`!
  have hdisj_CP : Disjoint {v | Γ.OnCycleVert C_amb v} {v | v ∈ P.support} := by
    rw [Set.disjoint_left]
    intro v hvC hvP
    obtain ⟨i, hvi⟩ := hP.1.2.1 v hvP
    exact (hC_in ⟨i.1 + 2, by omega⟩ ⟨c.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) v hvi).2.1 hvC
  obtain ⟨v_top, a_top, B_top, hv_top_C, ha_top_P, hBt_path, hBt_sub, hBt_int⟩ :=
    exists_minimal_connecting_subpath wt_raw.toPath.1 wt_raw.toPath.2
      {v | Γ.OnCycleVert C_amb v} {v | v ∈ P.support} hdisj_CP
      ⟨w_top, SimpleGraph.Walk.start_mem_support _, hw_top_C⟩
      ⟨uP, SimpleGraph.Walk.end_mem_support _, SimpleGraph.Walk.start_mem_support P⟩
  have hBt_cells : ∀ x ∈ B_top.support,
      x ∈ W.ambient.cell ar₁ ⟨c.1 + 2, by omega⟩ ∨ x ∈ W.ambient.cell ⟨2, by omega⟩ ⟨c.1 + 2, by omega⟩ := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := hwt_sub x (SimpleGraph.Walk.support_toPath_subset_support wt_raw (hBt_sub x hx))
    rcases hp with rfl | rfl
    · exact Or.inl hxp
    · exact Or.inr hxp
  -- Connect `vP ∈ W.cell (q-1) c = ambient.cell (q+1) (c+2)` to `w_bot` inside `(q+1, c+2) ∪ (q+2, c+2)`.
  let BotPred : Fin (q + 4) × Fin (q + 4) → Prop :=
    fun p => (p = (⟨q + 1, by omega⟩, ⟨c.1 + 2, by omega⟩)) ∨ (p = p_bot)
  have hBot_conn := W.ambient.cellUnion_connected BotPred fun p₁ p₂ hp₁ hp₂ => by
    have hadj_bb : CellGridAdj (⟨q + 1, by omega⟩, ⟨c.1 + 2, by omega⟩) p_bot := by
      dsimp only [CellGridAdj, p_bot, ar₂]; omega
    have hadj_bb' : CellGridAdj p_bot (⟨q + 1, by omega⟩, ⟨c.1 + 2, by omega⟩) := by
      dsimp only [CellGridAdj, p_bot, ar₂]; omega
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, hadj_bb⟩
    · exact Relation.ReflTransGen.single ⟨Or.inr rfl, Or.inl rfl, hadj_bb'⟩
    · exact Relation.ReflTransGen.refl
  have hvP_amb : vP ∈ W.ambient.cell ⟨q + 1, by omega⟩ ⟨c.1 + 2, by omega⟩ := by
    have h := hP.2.2
    dsimp only [Workspace.cell] at h
    convert h using 2
    exact Fin.ext (by dsimp only; omega)
  obtain ⟨wb_raw, hwb_sub⟩ := hBot_conn vP ⟨(⟨q + 1, by omega⟩, ⟨c.1 + 2, by omega⟩), Or.inl rfl, hvP_amb⟩
    w_bot ⟨p_bot, Or.inr rfl, hw_bot_cell⟩
  obtain ⟨a_bot, v_bot, B_bot, ha_bot_P, hv_bot_C, hBb_path, hBb_sub, hBb_int⟩ :=
    exists_minimal_connecting_subpath wb_raw.toPath.1 wb_raw.toPath.2
      {v | v ∈ P.support} {v | Γ.OnCycleVert C_amb v} hdisj_CP.symm
      ⟨vP, SimpleGraph.Walk.start_mem_support _, SimpleGraph.Walk.end_mem_support P⟩
      ⟨w_bot, SimpleGraph.Walk.end_mem_support _, hw_bot_C⟩
  have hBb_cells : ∀ x ∈ B_bot.support,
      x ∈ W.ambient.cell ⟨q + 1, by omega⟩ ⟨c.1 + 2, by omega⟩ ∨ x ∈ W.ambient.cell ar₂ ⟨c.1 + 2, by omega⟩ := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := hwb_sub x (SimpleGraph.Walk.support_toPath_subset_support wb_raw (hBb_sub x hx))
    rcases hp with rfl | rfl
    · exact Or.inl hxp
    · exact Or.inr hxp
  -- Check `v_top ∈ cell (1, c+2)`, `a_top ∈ W.cell 0 c`, `a_bot ∈ W.cell (q-1) c`, `v_bot ∈ cell (q+2, c+2)`!
  have hv_top_cell : v_top ∈ W.ambient.cell ar₁ ⟨c.1 + 2, by omega⟩ := by
    rcases hBt_cells v_top (SimpleGraph.Walk.start_mem_support B_top) with h1 | h2
    · exact h1
    · exact absurd hv_top_C (hC_in ⟨2, by omega⟩ ⟨c.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) v_top h2).2.1
  have hv_bot_cell : v_bot ∈ W.ambient.cell ar₂ ⟨c.1 + 2, by omega⟩ := by
    rcases hBb_cells v_bot (SimpleGraph.Walk.end_mem_support B_bot) with h1 | h2
    · exact absurd hv_bot_C (hC_in ⟨q + 1, by omega⟩ ⟨c.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) v_bot h1).2.1
    · exact h2
  have ha_top_cell : a_top ∈ W.cell ⟨0, by omega⟩ c := by
    rcases hBt_cells a_top (SimpleGraph.Walk.end_mem_support B_top) with h1 | h2
    · obtain ⟨i, hia⟩ := hP.1.2.1 a_top ha_top_P
      have hne : (ar₁, (⟨c.1 + 2, by omega⟩ : Fin (q + 4))) ≠ (⟨i.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩) := by
        intro h; have := congrArg (fun p => p.1.1) h; dsimp only [ar₁] at this; omega
      exact absurd hia (Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) h1)
    · exact h2
  have ha_bot_cell : a_bot ∈ W.cell ⟨q - 1, by omega⟩ c := by
    rcases hBb_cells a_bot (SimpleGraph.Walk.start_mem_support B_bot) with h1 | h2
    · dsimp only [Workspace.cell]; convert h1 using 2; exact Fin.ext (by dsimp only; omega)
    · obtain ⟨i, hib⟩ := hP.1.2.1 a_bot ha_bot_P
      have hne : (ar₂, (⟨c.1 + 2, by omega⟩ : Fin (q + 4))) ≠ (⟨i.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩) := by
        intro h; have := congrArg (fun p => p.1.1) h; dsimp only [ar₂] at this; omega
      exact absurd hib (Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) h2)
  -- Find indices `i_top < i_bot` of `a_top, a_bot` on `P`, and slice `P`!
  obtain ⟨i_top, hi_top, hi_top_eq⟩ := List.mem_iff_getElem.mp ha_top_P
  obtain ⟨i_bot, hi_bot, hi_bot_eq⟩ := List.mem_iff_getElem.mp ha_bot_P
  have hi_top_le : i_top ≤ P.length := by rw [SimpleGraph.Walk.length_support] at hi_top; omega
  have hi_bot_le : i_bot ≤ P.length := by rw [SimpleGraph.Walk.length_support] at hi_bot; omega
  have hi_lt : i_top < i_bot := by
    by_contra hge
    have hle : i_bot ≤ i_top := by omega
    have hmono := hP.row_mono W (by omega) c hle hi_top_le (hi_bot_eq.symm ▸ ha_bot_cell) (hi_top_eq.symm ▸ ha_top_cell)
    dsimp only at hmono; omega
  set sl := walkSlice P i_top i_bot (le_of_lt hi_lt) hi_bot_le
  have hsl_fst : sl.1 = a_top := (walkSlice_fst P i_top i_bot (le_of_lt hi_lt) hi_bot_le).trans hi_top_eq
  have hsl_snd : sl.2.1 = a_bot := (walkSlice_snd P i_top i_bot (le_of_lt hi_lt) hi_bot_le).trans hi_bot_eq
  let P_mid : Γ.adj.Walk a_top a_bot := sl.2.2.copy hsl_fst hsl_snd
  have hPmid_path : P_mid.IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by simpa [P_mid, SimpleGraph.Walk.support_copy] using
      (walkSlice_isPath P i_top i_bot (le_of_lt hi_lt) hi_bot_le hP.1.1).support_nodup)
  have hPmid_sub : ∀ x ∈ P_mid.support, x ∈ P.support := by
    intro x hx
    rw [SimpleGraph.Walk.support_copy] at hx
    obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff P i_top i_bot (le_of_lt hi_lt) hi_bot_le x).mp hx
    exact List.getElem_mem _
  have hPmid_edges : ∀ e ∈ P_mid.edges, e ∈ P.edges := fun e he => by
    rw [SimpleGraph.Walk.edges_copy] at he
    exact walkSlice_edges_subset P i_top i_bot (le_of_lt hi_lt) hi_bot_le e he
  -- Concatenate `γ = (B_top.append P_mid).append B_bot`.
  have hBt_P_inter : ∀ x, x ∈ B_top.support → x ∈ P.support → x = a_top := by
    intro x hxB hxP
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxB
    have hk_le : k ≤ B_top.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : B_top.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = v_top := by
        cases B_top <;> rfl
      exact absurd (h0 ▸ hxP) (Set.disjoint_left.mp hdisj_CP hv_top_C)
    · by_cases hkL : k = B_top.length
      · subst hkL
        have hL := SimpleGraph.Walk.getLast_support B_top
        rw [List.getLast_eq_getElem] at hL
        simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using hL
      · exact absurd hxP (hBt_int k hk_le (by omega) (by omega)).2
  have hBb_P_inter : ∀ x, x ∈ P.support → x ∈ B_bot.support → x = a_bot := by
    intro x hxP hxB
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxB
    have hk_le : k ≤ B_bot.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
    by_cases hk0 : k = 0
    · subst hk0
      cases B_bot <;> rfl
    · by_cases hkL : k = B_bot.length
      · subst hkL
        have hL := SimpleGraph.Walk.getLast_support B_bot
        rw [List.getLast_eq_getElem] at hL
        have heq : B_bot.support[B_bot.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v_bot := by
          simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using hL
        exact absurd (heq ▸ hxP) (Set.disjoint_left.mp hdisj_CP hv_bot_C)
      · exact absurd hxP (hBb_int k hk_le (by omega) (by omega)).1
  have hBt_Bb_disj : ∀ x, x ∈ B_top.support → x ∉ B_bot.support := by
    intro x hx1 hx2
    rcases hBt_cells x hx1 with h1 | h2 <;> rcases hBb_cells x hx2 with h3 | h4
    · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only [ar₁] at this; omega)) h1 h3
    · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only [ar₁, ar₂] at this; omega)) h1 h4
    · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) h2 h3
    · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only [ar₂] at this; omega)) h2 h4
  have hmem_app : ∀ {u₁ u₂ u₃ : ℕ} (w₁ : Γ.adj.Walk u₁ u₂) (w₂ : Γ.adj.Walk u₂ u₃) (x : ℕ),
      x ∈ (w₁.append w₂).support ↔ x ∈ w₁.support ∨ x ∈ w₂.support := by
    intro u₁ u₂ u₃ w₁ w₂ x
    induction w₁ with
    | nil =>
      simp only [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.support_nil, List.mem_singleton]
      exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ SimpleGraph.Walk.start_mem_support w₂) id⟩
    | cons _ rest ih =>
      simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons]
      rw [ih, or_assoc]
  have hBP_path : (B_top.append P_mid).IsPath :=
    isPath_append_of_inter_eq B_top P_mid hBt_path hPmid_path
      (fun x h1 h2 => hBt_P_inter x h1 (hPmid_sub x h2))
  let γ : Γ.adj.Walk v_top v_bot := (B_top.append P_mid).append B_bot
  have hγ_path : γ.IsPath :=
    isPath_append_of_inter_eq (B_top.append P_mid) B_bot hBP_path hBb_path fun x h1 h2 => by
      rcases (hmem_app B_top P_mid x).mp h1 with hBt | hPm
      · exact absurd h2 (hBt_Bb_disj x hBt)
      · exact hBb_P_inter x (hPmid_sub x hPm) h2
  have hγ_supp_iff : ∀ x, x ∈ γ.support ↔ x ∈ B_top.support ∨ x ∈ P_mid.support ∨ x ∈ B_bot.support := by
    intro x
    rw [hmem_app (B_top.append P_mid) B_bot x, hmem_app B_top P_mid x, or_assoc]
  refine ⟨v_top, v_bot, γ, hv_top_C, hv_bot_C, hv_top_cell, hv_bot_cell, hγ_path,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Internal vertices of `γ` avoid `C_amb`.
    intro x hx hxC
    have hne1 : x ≠ v_top := by
      have hnd := hγ_path.support_nodup
      cases hγw : γ with
      | nil => rw [hγw] at hx; simp at hx
      | cons _ _ =>
        rw [hγw, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        rw [hγw, SimpleGraph.Walk.support_cons, List.tail_cons] at hx
        intro h; exact hnd.1 (h ▸ List.dropLast_subset _ hx)
    have hne2 : x ≠ v_bot := by
      have hnd := hγ_path.support_nodup
      have hcat := List.dropLast_append_getLast γ.support_ne_nil
      rw [← hcat, SimpleGraph.Walk.getLast_support, List.nodup_append] at hnd
      have hdl : x ∈ γ.support.dropLast := by
        cases hs : γ.support with
        | nil => rw [hs] at hx; simp at hx
        | cons a l =>
          cases l with
          | nil => rw [hs] at hx; simp at hx
          | cons b l' =>
            rw [hs, List.tail_cons] at hx
            exact List.mem_cons_of_mem a hx
      intro h; exact hnd.2.2 x hdl v_bot (List.mem_singleton_self _) h
    have hx_mem : x ∈ γ.support := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    rcases (hγ_supp_iff x).mp hx_mem with hBt | hPm | hBb
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hBt
      have hk_le : k ≤ B_top.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0; exact hne1 (by cases B_top <;> rfl)
      · by_cases hkL : k = B_top.length
        · subst hkL
          have hL := SimpleGraph.Walk.getLast_support B_top
          rw [List.getLast_eq_getElem] at hL
          have heq : B_top.support[B_top.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = a_top := by
            simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using hL
          exact Set.disjoint_left.mp hdisj_CP hxC (heq.symm ▸ ha_top_P)
        · exact (hBt_int k hk_le (by omega) (by omega)).1 hxC
    · exact Set.disjoint_left.mp hdisj_CP hxC (hPmid_sub x hPm)
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hBb
      have hk_le : k ≤ B_bot.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0
        have h0 : B_bot.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = a_bot := by
          cases B_bot <;> rfl
        exact Set.disjoint_left.mp hdisj_CP hxC (h0.symm ▸ ha_bot_P)
      · by_cases hkL : k = B_bot.length
        · subst hkL
          have hL := SimpleGraph.Walk.getLast_support B_bot
          rw [List.getLast_eq_getElem] at hL
          exact hne2 (by simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using hL)
        · exact (hBb_int k hk_le (by omega) (by omega)).2 hxC
  · -- Every vertex of `γ` lies in ambient column `c + 2`, rows `1 .. q + 2`.
    intro x hx
    rcases (hγ_supp_iff x).mp hx with hBt | hPm | hBb
    · rcases hBt_cells x hBt with h1 | h2
      · exact ⟨ar₁, by dsimp only [ar₁]; omega, by dsimp only [ar₁]; omega, h1⟩
      · exact ⟨⟨2, by omega⟩, by dsimp only; omega, by dsimp only; omega, h2⟩
    · obtain ⟨r, hr⟩ := hP.1.2.1 x (hPmid_sub x hPm)
      exact ⟨⟨r.1 + 2, by omega⟩, by dsimp only; omega, by dsimp only; omega, hr⟩
    · rcases hBb_cells x hBb with h1 | h2
      · exact ⟨⟨q + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, h1⟩
      · exact ⟨ar₂, by dsimp only [ar₂]; omega, by dsimp only [ar₂]; omega, h2⟩
  · -- Any vertex of `γ` in an interior row `0 < r < q - 1` lies on `P`.
    intro x hx r hr1 hr2 hxr
    rcases (hγ_supp_iff x).mp hx with hBt | hPm | hBb
    · exfalso
      rcases hBt_cells x hBt with h1 | h2
      · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only [ar₁] at this; omega)) h1 hxr
      · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) h2 hxr
    · exact hPmid_sub x hPm
    · exfalso
      rcases hBb_cells x hBb with h1 | h2
      · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) h1 hxr
      · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only [ar₂] at this; omega)) h2 hxr
  · -- Any vertex of `P` in an interior row `0 < r < q - 1` lies on `γ` (via `row_mono`!).
    intro x hx r hr1 hr2 hxr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk_le : k ≤ P.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
    have hk_gt : i_top < k := by
      by_contra hle
      have hmono := hP.row_mono W (by omega) c (by omega) hi_top_le hxr (hi_top_eq.symm ▸ ha_top_cell)
      dsimp only at hmono; omega
    have hk_lt : k < i_bot := by
      by_contra hge
      have hmono := hP.row_mono W (by omega) c (by omega) hk_le (hi_bot_eq.symm ▸ ha_bot_cell) hxr
      dsimp only at hmono; omega
    apply (hγ_supp_iff _).mpr
    right; left
    rw [SimpleGraph.Walk.support_copy]
    exact (mem_walkSlice_support_iff P i_top i_bot (le_of_lt hi_lt) hi_bot_le _).mpr
      ⟨k, hk_le, by omega, by omega, rfl⟩
  · -- Any edge of `γ` with an endpoint in an interior row `0 < r < q - 1` lies in `P.edges`.
    intro x y hxy r hr1 hr2 hxr
    simp only [γ, SimpleGraph.Walk.edges_append, List.mem_append] at hxy
    rcases hxy with (hBt | hPm) | hBb
    · exfalso
      have hxB : x ∈ B_top.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges B_top hBt
      rcases hBt_cells x hxB with h1 | h2
      · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only [ar₁] at this; omega)) h1 hxr
      · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) h2 hxr
    · exact hPmid_edges _ hPm
    · exfalso
      have hxB : x ∈ B_bot.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges B_bot hBb
      rcases hBb_cells x hxB with h1 | h2
      · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) h1 hxr
      · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only [ar₂] at this; omega)) h2 hxr
  · -- Order preservation on `γ` for interior-row vertices of `P`.
    intro k₁ k₂ hk1 hk2 h12 ⟨r₁, hr1a, hr1b, hx1⟩ ⟨r₂, hr2a, hr2b, hx2⟩
    have hbounds : ∀ (k : ℕ) (hk : k ≤ P.length) (r : Fin q), 0 < r.1 → r.1 + 1 < q →
        P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c →
        i_top < k ∧ k < i_bot := by
      intro k hk r hr1 hr2 hxk
      constructor
      · by_contra hle
        have hmono := hP.row_mono W (by omega) c (by omega) hi_top_le hxk (hi_top_eq.symm ▸ ha_top_cell)
        dsimp only at hmono; omega
      · by_contra hge
        have hmono := hP.row_mono W (by omega) c (by omega) hk (hi_bot_eq.symm ▸ ha_bot_cell) hxk
        dsimp only at hmono; omega
    obtain ⟨hk1_gt, hk1_lt⟩ := hbounds k₁ hk1 r₁ hr1a hr1b hx1
    obtain ⟨hk2_gt, hk2_lt⟩ := hbounds k₂ hk2 r₂ hr2a hr2b hx2
    have hPmid_len : P_mid.length = i_bot - i_top := by
      have hsup := walkSlice_support P i_top i_bot (le_of_lt hi_lt) hi_bot_le
      have hlen := congrArg List.length hsup
      rw [SimpleGraph.Walk.length_support, List.length_take, List.length_drop,
        SimpleGraph.Walk.length_support, Nat.min_eq_left (by omega)] at hlen
      have hlen' : sl.2.2.length = i_bot - i_top := by dsimp only [sl]; omega
      simp only [P_mid, SimpleGraph.Walk.length_copy, hlen']
    have hγ_len : γ.length = B_top.length + P_mid.length + B_bot.length := by
      simp [γ, SimpleGraph.Walk.length_append]
    have hget_γ : ∀ (k : ℕ) (hk : k ≤ P.length) (_h1 : i_top < k) (_h2 : k < i_bot),
        γ.support[B_top.length + (k - i_top)]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
      intro k hk h1 h2
      have hsup1 : γ.support = (B_top.append P_mid).support ++ B_bot.support.tail :=
        SimpleGraph.Walk.support_append _ _
      have hsup2 : (B_top.append P_mid).support = B_top.support ++ P_mid.support.tail :=
        SimpleGraph.Walk.support_append _ _
      have hi1 : B_top.length + (k - i_top) < (B_top.append P_mid).support.length := by
        rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_append]; omega
      have hstep1 : γ.support[B_top.length + (k - i_top)]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          ((B_top.append P_mid).support ++ B_bot.support.tail)[B_top.length + (k - i_top)]'(by rw [← hsup1, SimpleGraph.Walk.length_support]; omega) := by
        congr 1
      rw [hstep1, List.getElem_append_left hi1]
      have hi2 : B_top.length + (k - i_top) < (B_top.support ++ P_mid.support.tail).length := by
        rw [← hsup2, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_append]; omega
      have hstep2 : (B_top.append P_mid).support[B_top.length + (k - i_top)]'hi1 =
          (B_top.support ++ P_mid.support.tail)[B_top.length + (k - i_top)]'hi2 := by
        congr 1
      have hge_bt : B_top.support.length ≤ B_top.length + (k - i_top) := by
        rw [SimpleGraph.Walk.length_support]; omega
      rw [hstep2, List.getElem_append_right hge_bt]
      have hsub_eq : B_top.length + (k - i_top) - B_top.support.length = (k - i_top) - 1 := by
        rw [SimpleGraph.Walk.length_support]; omega
      rw [List.getElem_tail]
      have hsup_pm : P_mid.support = (P.support.drop i_top).take (i_bot - i_top + 1) := by
        simp only [P_mid, SimpleGraph.Walk.support_copy, sl]
        exact walkSlice_support P i_top i_bot (le_of_lt hi_lt) hi_bot_le
      have hlt_pm : (B_top.length + (k - i_top) - B_top.support.length + 1) <
          ((P.support.drop i_top).take (i_bot - i_top + 1)).length := by
        rw [← hsup_pm, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support]; omega
      trans ((P.support.drop i_top).take (i_bot - i_top + 1))[B_top.length + (k - i_top) - B_top.support.length + 1]'hlt_pm
      · congr 1
      · simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
    refine ⟨B_top.length + (k₁ - i_top), B_top.length + (k₂ - i_top), by omega, by omega,
      by omega, by omega, hget_γ k₁ hk1 hk1_gt hk1_lt, hget_γ k₂ hk2 hk2_gt hk2_lt, ?_⟩
    intro m hm hm1 hm2
    refine ⟨i_top + (m - B_top.length), by omega, by omega, by omega, ?_⟩
    have hm_eq : B_top.length + ((i_top + (m - B_top.length)) - i_top) = m := by omega
    simpa only [hm_eq] using hget_γ (i_top + (m - B_top.length)) (by omega) (by omega) (by omega)

/-- **Column chord split (`LeftC` and `RightC`)**: for any `c`-oriented column `P` (`0 < c`,
`c + 1 < q`), cutting the ambient collar cycle `C_amb` by `γ_P` produces two real cycles
`LeftC` and `RightC` such that:
1. Every vertex of `W` in interior rows `0 < r < q - 1` and columns `< c` lies in
   `InStrictInner LeftC` and `¬ InClosedInner RightC`.
2. Every vertex of `W` in interior rows `0 < r < q - 1` and columns `> c` lies in
   `InStrictInner RightC` and `¬ InClosedInner LeftC`.
3. Every edge of `LeftC` (resp. `RightC`) whose flag lies in `InsideFlag` of any cycle enclosed in
   interior rows `0 < r < q - 1` is an edge of `P` (since every vertex of `LeftC`/`RightC` in
   interior rows lies in `P.support`, and every edge of `LeftC`/`RightC` incident to an interior-row
   vertex lies in `P.edges`). -/
public theorem exists_column_chord_split {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) (c : Fin q) (hc0 : 0 < c.1) (hc1 : c.1 + 1 < q)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumn (by omega) c P) :
    ∃ (L_L L_R : List ℕ) (LeftC RightC : List (Fin Γ.map.F)),
      Γ.IsVertexCycle L_L ∧ Γ.IsVertexCycle L_R ∧
      Γ.IsRealCycle LeftC ∧ Γ.IsRealCycle RightC ∧
      (∃ h1 : LeftC.length = L_L.length, ∀ (i : ℕ) (hi : i < L_L.length),
        Γ.map.lab (LeftC[i]'(h1.symm ▸ hi)) = some (L_L[i]'hi)) ∧
      (∃ h2 : RightC.length = L_R.length, ∀ (i : ℕ) (hi : i < L_R.length),
        Γ.map.lab (RightC[i]'(h2.symm ▸ hi)) = some (L_R[i]'hi)) ∧
      (∀ v, Γ.OnCycleVert LeftC v ↔ v ∈ L_L) ∧
      (∀ v, Γ.OnCycleVert RightC v ↔ v ∈ L_R) ∧
      (∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c'.1 < c.1 →
        ∀ v ∈ W.cell r c', Γ.InStrictInner LeftC v ∧ ¬ Γ.InClosedInner RightC v) ∧
      (∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c.1 < c'.1 →
        ∀ v ∈ W.cell r c', Γ.InStrictInner RightC v ∧ ¬ Γ.InClosedInner LeftC v) ∧
      (∀ z : Fin Γ.map.F, Γ.map.toMap.OnCycle LeftC z →
        (∃ e ∈ P.edges, Γ.flagOfEdge e z) ∨
        (∃ v, Γ.map.lab z = some v ∧
          ∃ p : Fin (q + 4) × Fin (q + 4),
            (p.1.1 ≤ 2 ∨ q + 1 ≤ p.1.1 ∨ p.2.1 ≤ 1 ∨ q + 2 ≤ p.2.1) ∧
            v ∈ W.ambient.cell p.1 p.2)) ∧
      (∀ z : Fin Γ.map.F, Γ.map.toMap.OnCycle RightC z →
        (∃ e ∈ P.edges, Γ.flagOfEdge e z) ∨
        (∃ v, Γ.map.lab z = some v ∧
          ∃ p : Fin (q + 4) × Fin (q + 4),
            (p.1.1 ≤ 2 ∨ q + 1 ≤ p.1.1 ∨ p.2.1 ≤ 1 ∨ q + 2 ≤ p.2.1) ∧
            v ∈ W.ambient.cell p.1 p.2)) := by
  classical
  let ar₁ : Fin (q + 4) := ⟨1, by omega⟩
  let ar₂ : Fin (q + 4) := ⟨q + 2, by omega⟩
  let ac₁ : Fin (q + 4) := ⟨1, by omega⟩
  let ac₂ : Fin (q + 4) := ⟨q + 2, by omega⟩
  let per := rectPerim ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ac₁, ac₂]; omega)
  obtain ⟨hper_len, _, hper_mem, _, hper_get⟩ :=
    GridPartition.rectPerim_props ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ac₁, ac₂]; omega)
  have hper_len' : per.length = 4 * (q + 1) := by
    have h1 := hper_len
    change per.length = 2 * (ac₂.1 - ac₁.1) + 2 * (ar₂.1 - ar₁.1) at h1
    dsimp only [ar₁, ar₂, ac₁, ac₂] at h1; omega
  have hper_len_raw : (rectPerim ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ac₁, ac₂]; omega)).length = 4 * (q + 1) :=
    hper_len'
  obtain ⟨C_amb, hC_real, hC3, hC_sub, hC_hit, hC_mono, hC_in_raw, _, _⟩ :=
    W.ambient.exists_rectCycle_separates ar₁ ar₂ ac₁ ac₂
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ar₂]; omega)
      (by dsimp only [ac₁]; omega) (by dsimp only [ac₁, ac₂]; omega) (by dsimp only [ac₂]; omega)
  have hC_in : ∀ (r c' : Fin (q + 4)), 1 < r.1 → r.1 < q + 2 → 1 < c'.1 → c'.1 < q + 2 →
      ∀ v ∈ W.ambient.cell r c', Γ.InStrictInner C_amb v :=
    fun r c' h1 h2 h3 h4 => hC_in_raw r c' h1 h2 h3 h4
  obtain ⟨L_amb, hL_amb, hCamb_len, hCamb_lab, hCamb_on⟩ := Γ.vertexCycle_of_realCycle hC_real hC3
  obtain ⟨v_top, v_bot, γ, hvt_C, hvb_C, hvt_cell, hvb_cell, hγ_path, hγ_int, hγ_col,
      hγ_to_P, hP_to_γ, hγ_edges_P, _⟩ :=
    W.exists_column_chord_on_ambient hq c P hP hC_sub hC_hit hC_in
  -- Indices `i_top, i_bot` of `v_top, v_bot` in `L_amb`, with `i_top < i_bot` via `hC_mono`!
  obtain ⟨i_top, hi_top, hvt_eq⟩ := List.mem_iff_getElem.mp ((hCamb_on v_top).mp hvt_C)
  obtain ⟨i_bot, hi_bot, hvb_eq⟩ := List.mem_iff_getElem.mp ((hCamb_on v_bot).mp hvb_C)
  have hpT_idx : per[c.1 + 1]'(by omega) = (ar₁, ⟨c.1 + 2, by omega⟩) := by
    have h := (hper_get (c.1 + 1) (by omega)).1 (by dsimp only [ac₁, ac₂]; omega)
    exact Prod.ext (Fin.ext (by dsimp only [per, ar₁, ac₁] at h ⊢; exact h.1))
      (Fin.ext (by dsimp only [per, ac₁] at h ⊢; omega))
  have hpB_idx : per[2 * (q + 1) + (q + 1 - (c.1 + 1))]'(by omega) = (ar₂, ⟨c.1 + 2, by omega⟩) := by
    have h := (hper_get (2 * (q + 1) + (q + 1 - (c.1 + 1))) (by omega)).2.2.1
      (by dsimp only [ar₁, ar₂, ac₁, ac₂]; omega) (by dsimp only [ar₁, ar₂, ac₁, ac₂]; omega)
    exact Prod.ext (Fin.ext (by dsimp only [per, ar₂] at h ⊢; exact h.1))
      (Fin.ext (by dsimp only [per, ar₁, ar₂, ac₁, ac₂] at h ⊢; omega))
  have hi_lt : i_top < i_bot := hC_mono (c.1 + 1) (2 * (q + 1) + (q + 1 - (c.1 + 1)))
    (by omega) (by omega) (by omega)
    i_top i_bot (hCamb_len.symm ▸ hi_top) (hCamb_len.symm ▸ hi_bot) v_top v_bot
    (by rw [hCamb_lab i_top hi_top, hvt_eq]) (by rw [hpT_idx]; exact hvt_cell)
    (by rw [hCamb_lab i_bot hi_bot, hvb_eq]) (by rw [hpB_idx]; exact hvb_cell)
  have h0_walk : ∀ {u v : ℕ} (w : Γ.adj.Walk u v),
      w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
    intro u v w; cases w <;> rfl
  have hL_walk : ∀ {u v : ℕ} (w : Γ.adj.Walk u v),
      w.support[w.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
    intro u v w
    have hlast := SimpleGraph.Walk.getLast_support w
    rw [List.getLast_eq_getElem] at hlast
    simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using hlast
  -- Helper: any walk avoiding a cycle `C` preserves `InStrictInner`.
  have hγ_int_in : ∀ x ∈ γ.support, x ≠ v_top → x ≠ v_bot → Γ.InStrictInner C_amb x := by
    intro x hx hne1 hne2
    obtain ⟨e', he'_spec, _⟩ := hP.1.2.2 0 (by omega)
    rcases he'_spec with ⟨he'_mem, a', b', heq', _, hb'⟩
    have hw₁P : b' ∈ P.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges P (heq' ▸ he'_mem)
    have hw₁_γ : b' ∈ γ.support := hP_to_γ b' hw₁P ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hb'
    have hw₁_in : Γ.InStrictInner C_amb b' :=
      hC_in ⟨3, by omega⟩ ⟨c.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) b' hb'
    obtain ⟨kx, hkx, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨kw, hkw, hw₁_eq⟩ := List.mem_iff_getElem.mp hw₁_γ
    have hkx_le : kx ≤ γ.length := by rw [SimpleGraph.Walk.length_support] at hkx; omega
    have hkw_le : kw ≤ γ.length := by rw [SimpleGraph.Walk.length_support] at hkw; omega
    have h0_γ := h0_walk γ
    have hL_γ := hL_walk γ
    have hkx_int : 0 < kx ∧ kx < γ.length := by
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.lt_of_le_of_ne hkx_le fun hL => ?_⟩
      · subst h0; exact hne1 h0_γ
      · subst hL; exact hne2 hL_γ
    have hkw_int : 0 < kw ∧ kw < γ.length := by
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.lt_of_le_of_ne hkw_le fun hL => ?_⟩
      · subst h0; exact hw₁_in.2.1 (by rw [← hw₁_eq, h0_γ]; exact hvt_C)
      · subst hL; exact hw₁_in.2.1 (by rw [← hw₁_eq, hL_γ]; exact hvb_C)
    let lo := min kx kw; let hi := max kx kw
    set sl' := walkSlice γ lo hi min_le_max (max_le hkx_le hkw_le)
    have hsl'_av : ∀ z ∈ sl'.2.2.support, ¬ Γ.OnCycleVert C_amb z := by
      intro z hz
      obtain ⟨k, hk, h1, h2, rfl⟩ :=
        (mem_walkSlice_support_iff γ lo hi min_le_max (max_le hkx_le hkw_le) z).mp hz
      have hnd := List.nodup_iff_injective_getElem.mp hγ_path.support_nodup
      have hne1' : γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠ v_top := by
        intro h
        have := Fin.mk.inj (hnd (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
          (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans h0_γ.symm)); omega
      have hne2' : γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠ v_bot := by
        intro h
        have := Fin.mk.inj (hnd (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
          (a₂ := ⟨γ.length, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans hL_γ.symm)); omega
      exact hγ_int _ (by
        have hmem_int : ∀ {u v x : ℕ} (w : Γ.adj.Walk u v) (hp : w.IsPath),
            x ∈ w.support → x ≠ u → x ≠ v → x ∈ w.support.tail.dropLast := by
          intro u v x w hp hxs hu hv
          cases w with
          | nil => simp at hxs; exact absurd hxs hu
          | cons _ rest =>
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hxs
            have hxr := hxs.resolve_left hu
            rw [SimpleGraph.Walk.support_cons, List.tail_cons]
            have hcat := List.dropLast_append_getLast rest.support_ne_nil
            rw [← hcat, SimpleGraph.Walk.getLast_support, List.mem_append, List.mem_singleton] at hxr
            exact hxr.resolve_right hv
        exact hmem_int γ hγ_path (List.getElem_mem _) hne1' hne2')
    have hiff := Γ.inStrictInner_iff_of_walk_avoiding hC_real.1 sl'.2.2 hsl'_av
    have hfst := walkSlice_fst γ lo hi min_le_max (max_le hkx_le hkw_le)
    have hsnd := walkSlice_snd γ lo hi min_le_max (max_le hkx_le hkw_le)
    have hiff0 : Γ.InStrictInner C_amb (γ.support[lo]'(by rw [SimpleGraph.Walk.length_support]; omega)) ↔
        Γ.InStrictInner C_amb (γ.support[hi]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      dsimp only [sl'] at hiff
      simpa only [hfst, hsnd] using hiff
    by_cases hle : kx ≤ kw
    · have hlo : lo = kx := Nat.min_eq_left hle
      have hhi : hi = kw := Nat.max_eq_right hle
      have hiff' : Γ.InStrictInner C_amb (γ.support[kx]'hkx) ↔ Γ.InStrictInner C_amb (γ.support[kw]'hkw) := by
        simpa only [hlo, hhi] using hiff0
      exact hiff'.mpr (hw₁_eq.symm ▸ hw₁_in)
    · have hlo : lo = kw := Nat.min_eq_right (by omega)
      have hhi : hi = kx := Nat.max_eq_left (by omega)
      have hiff' : Γ.InStrictInner C_amb (γ.support[kw]'hkw) ↔ Γ.InStrictInner C_amb (γ.support[kx]'hkx) := by
        simpa only [hlo, hhi] using hiff0
      exact hiff'.mp (hw₁_eq.symm ▸ hw₁_in)
  have hγ_len_ge2 : 2 ≤ γ.length := by
    obtain ⟨e', ⟨he'_mem, _, b', heq', _, hb'⟩, _⟩ := hP.1.2.2 0 (by omega)
    have hw₁P : b' ∈ P.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges P (heq' ▸ he'_mem)
    have hw₁_γ : b' ∈ γ.support := hP_to_γ b' hw₁P ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hb'
    have hw₁_in : Γ.InStrictInner C_amb b' :=
      hC_in ⟨3, by omega⟩ ⟨c.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) b' hb'
    obtain ⟨kw, hkw, hw₁_eq⟩ := List.mem_iff_getElem.mp hw₁_γ
    have h0_γ := h0_walk γ
    have hL_γ := hL_walk γ
    have hkw_le : kw ≤ γ.length := by rw [SimpleGraph.Walk.length_support] at hkw; omega
    have hkw0 : kw ≠ 0 := fun h => by
      subst h; exact hw₁_in.2.1 (by rw [← hw₁_eq, h0_γ]; exact hvt_C)
    have hkwL : kw ≠ γ.length := fun h => by
      subst h; exact hw₁_in.2.1 (by rw [← hw₁_eq, hL_γ]; exact hvb_C)
    omega
  -- Every edge of `γ` has an endpoint in `InStrictInner C_amb`, hence avoids `L_amb` and lies in `InsideFlag C_amb`!
  have hγ_edges_in : ∀ e ∈ γ.edges, ¬ PlaneGraph.vCycleHasEdge L_amb e ∧
      ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag C_amb z := by
    intro e he
    have hedge_idx : ∀ {u v : ℕ} (w : Γ.adj.Walk u v) (e' : Sym2 ℕ), e' ∈ w.edges →
        ∃ (k : ℕ) (hk : k < w.length),
          e' = s(w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
                 w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      intro u v w e'
      induction w with
      | nil => simp
      | @cons a b d hab rest ih =>
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
        rintro (rfl | hrest)
        · refine ⟨0, by simp, ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
          have h0 : rest.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = b := by
            cases rest <;> rfl
          rw [h0]
        · obtain ⟨k, hk, rfl⟩ := ih hrest
          exact ⟨k + 1, by simp; omega, rfl⟩
    obtain ⟨k, hk, rfl⟩ := hedge_idx γ e he
    have h0_γ := h0_walk γ
    have hL_γ := hL_walk γ
    have hnd := List.nodup_iff_injective_getElem.mp hγ_path.support_nodup
    have hin_pt : ∃ u v, s(γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
        γ.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) = s(u, v) ∧
        Γ.InStrictInner C_amb u := by
      by_cases hk0 : 0 < k
      · refine ⟨γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
          γ.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega), rfl,
          hγ_int_in _ (List.getElem_mem _) ?_ ?_⟩
        · intro h; have := Fin.mk.inj (hnd (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
            (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans h0_γ.symm)); omega
        · intro h; have := Fin.mk.inj (hnd (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
            (a₂ := ⟨γ.length, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans hL_γ.symm)); omega
      · refine ⟨γ.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega),
          γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega), Sym2.eq_swap,
          hγ_int_in _ (List.getElem_mem _) ?_ ?_⟩
        · intro h; have := Fin.mk.inj (hnd (a₁ := ⟨k + 1, by rw [SimpleGraph.Walk.length_support]; omega⟩)
            (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans h0_γ.symm)); omega
        · intro h; have := Fin.mk.inj (hnd (a₁ := ⟨k + 1, by rw [SimpleGraph.Walk.length_support]; omega⟩)
            (a₂ := ⟨γ.length, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans hL_γ.symm)); omega
    obtain ⟨u, v, huv_eq, hu_in⟩ := hin_pt
    constructor
    · rintro ⟨i, hi, heL⟩
      have heq := huv_eq.symm.trans heL
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hu_in.2.1 ((hCamb_on _).mpr (List.getElem_mem hi))
      · exact hu_in.2.1 ((hCamb_on _).mpr (List.getElem_mem _))
    · rintro z ⟨hreal_z, a, b, ha, hb, hab_eq⟩
      have heq := huv_eq.symm.trans hab_eq
      rw [Sym2.eq_iff] at heq
      have hdisj_ab : (Γ.map.lab z = some u ∧ Γ.map.lab (Γ.map.t0 z) = some v) ∨
          (Γ.map.lab z = some v ∧ Γ.map.lab (Γ.map.t0 z) = some u) := by
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
      exact (Γ.insideFlag_of_endpoint_inStrictInner hC_real.1 hu_in hreal_z hdisj_ab).2
  -- Apply `split_realCycle_by_chord` ONCE (`i_top < i_bot`) to get `RightC := C₁` and `LeftC := C₂`!
  let γ' : Γ.adj.Walk (L_amb[i_top]'hi_top) (L_amb[i_bot]'hi_bot) := γ.copy hvt_eq.symm hvb_eq.symm
  obtain ⟨L_R, L_L, RightC, LeftC, hLR_cyc, hLL_cyc, hRC_real, hLC_real, hR_l, hL_l,
      hLR_mem, hLL_mem, hRC_on, hLC_on, hsubR, hsubL, hcov, hdisj, _, _,
      hRC_edge, hLC_edge, _, _⟩ :=
    Γ.split_realCycle_by_chord hL_amb hC_real hCamb_len hCamb_lab hi_lt hi_bot γ'
      (SimpleGraph.Walk.IsPath.mk' (by simpa [γ', SimpleGraph.Walk.support_copy] using hγ_path.support_nodup))
      (fun x hx => by
        rw [SimpleGraph.Walk.support_copy] at hx
        exact fun hxL => hγ_int x hx ((hCamb_on x).mpr hxL))
      (fun e he => (hγ_edges_in e (by simpa [γ', SimpleGraph.Walk.edges_copy] using he)).1)
      (fun e he z hz => (hγ_edges_in e (by simpa [γ', SimpleGraph.Walk.edges_copy] using he)).2 z hz)
  have hγ'_supp : ∀ x, x ∈ γ'.support ↔ x ∈ γ.support := fun x => by simp [γ', SimpleGraph.Walk.support_copy]
  have hγ'_edges : ∀ e, e ∈ γ'.edges ↔ e ∈ γ.edges := fun e => by simp [γ', SimpleGraph.Walk.edges_copy]
  have hLR_sub : ∀ v, v ∈ L_R → v ∈ L_amb ∨ v ∈ γ.support := fun v hv => by
    rcases (hLR_mem v).mp hv with ⟨k, _, _, rfl⟩ | hγv
    · exact Or.inl (List.getElem_mem _)
    · exact Or.inr ((hγ'_supp v).mp hγv)
  have hLL_sub : ∀ v, v ∈ L_L → v ∈ L_amb ∨ v ∈ γ.support := fun v hv => by
    rcases (hLL_mem v).mp hv with ⟨k, hk, _, rfl⟩ | hγv
    · exact Or.inl (List.getElem_mem hk)
    · exact Or.inr ((hγ'_supp v).mp hγv)
  have hnot_on_LR : ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c'.1 ≠ c.1 →
      ∀ v ∈ W.cell r c', ¬ Γ.OnCycleVert LeftC v ∧ ¬ Γ.OnCycleVert RightC v ∧ Γ.InStrictInner C_amb v := by
    intro r c' hr1 hr2 hne v hv
    have hvin : Γ.InStrictInner C_amb v :=
      hC_in ⟨r.1 + 2, by omega⟩ ⟨c'.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) v hv
    have hnot_amb : v ∉ L_amb := fun h => hvin.2.1 ((hCamb_on v).mpr h)
    have hnot_γ : v ∉ γ.support := by
      intro h
      obtain ⟨r', _, _, hr'⟩ := hγ_col v h
      have hne_p : (⟨r.1 + 2, by omega⟩, (⟨c'.1 + 2, by omega⟩ : Fin (q + 4))) ≠ (r', ⟨c.1 + 2, by omega⟩) := by
        intro he; have := congrArg (fun p => p.2.1) he; dsimp only at this; omega
      exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne_p) hv hr'
    exact ⟨fun h => (hLL_sub v ((hLC_on v).mp h)).elim hnot_amb hnot_γ,
      fun h => (hLR_sub v ((hRC_on v).mp h)).elim hnot_amb hnot_γ, hvin⟩
  -- Pin down `v_L0 ∈ W.cell 1 0` in `InStrictInner LeftC` and `v_R0 ∈ W.cell 1 (q - 1)` in `InStrictInner RightC`!
  obtain ⟨v_L0, hvL0⟩ := W.cell_nonempty ⟨1, by omega⟩ ⟨0, by omega⟩
  obtain ⟨v_R0, hvR0⟩ := W.cell_nonempty ⟨1, by omega⟩ ⟨q - 1, by omega⟩
  have hvL_info := hnot_on_LR ⟨1, by omega⟩ ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) v_L0 hvL0
  have hvR_info := hnot_on_LR ⟨1, by omega⟩ ⟨q - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) v_R0 hvR0
  have hv_split : ∀ v, Γ.InStrictInner C_amb v → ¬ Γ.OnCycleVert LeftC v → ¬ Γ.OnCycleVert RightC v →
      Γ.InStrictInner LeftC v ∨ Γ.InStrictInner RightC v := by
    intro v ⟨hv_node, _, x, hlabx, hinx⟩ hnotL hnotR
    rcases hcov x hinx with hR | hL
    · exact Or.inr ⟨hv_node, hnotR, x, hlabx, hR⟩
    · exact Or.inl ⟨hv_node, hnotL, x, hlabx, hL⟩
  let p_left : Fin (q + 4) × Fin (q + 4) := (⟨3, by omega⟩, ac₁)
  let p_right : Fin (q + 4) × Fin (q + 4) := (⟨3, by omega⟩, ac₂)
  have hpL_mem : p_left ∈ per := (hper_mem p_left).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only [p_left, ar₁]; omega, by dsimp only [p_left, ar₂]; omega⟩)))
  have hpR_mem : p_right ∈ per := (hper_mem p_right).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only [p_right, ar₁]; omega, by dsimp only [p_right, ar₂]; omega⟩)))
  obtain ⟨B_L, w_L, hvL0_B, hBL_sub, hBL_av, hBL_conn, hwL_cell, hwL_C, hBL_adj⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_left) (p₁ := (⟨3, by omega⟩, ⟨2, by omega⟩))
      (by dsimp only [CellGridAdj, p_left, ac₁]; omega) (hC_hit p_left hpL_mem)
      (fun z hz => (hC_in ⟨3, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) z hz).2.1) hvL0
  have hvR0_amb : v_R0 ∈ W.ambient.cell ⟨3, by omega⟩ ⟨q + 1, by omega⟩ := by
    dsimp only [Workspace.cell] at hvR0; convert hvR0 using 2; exact Fin.ext (by dsimp only; omega)
  obtain ⟨B_R, w_R, hvR0_B, hBR_sub, hBR_av, hBR_conn, hwR_cell, hwR_C, hBR_adj⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_right) (p₁ := (⟨3, by omega⟩, ⟨q + 1, by omega⟩))
      (by dsimp only [CellGridAdj, p_right, ac₂]; omega) (hC_hit p_right hpR_mem)
      (fun z hz => (hC_in ⟨3, by omega⟩ ⟨q + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) z hz).2.1) hvR0_amb
  have htouch : ∀ (C' : List (Fin Γ.map.F)) (L' : List ℕ),
      Γ.IsRealCycle C' → (∀ v, Γ.OnCycleVert C' v ↔ v ∈ L') →
      (∀ v, v ∈ L' → v ∈ L_amb ∨ v ∈ γ.support) →
      (∀ x, Γ.InsideFlag C' x → Γ.InsideFlag C_amb x) →
      (Γ.InStrictInner C' v_L0 → w_L ∈ L') ∧ (Γ.InStrictInner C' v_R0 → w_R ∈ L') := by
    intro C' L' hC' hC'on hL'sub hC'sub
    have hC'_av_L : ∀ x ∈ B_L, ¬ Γ.OnCycleVert C' x := by
      intro x hx hxC'
      rcases hL'sub x ((hC'on x).mp hxC') with hxL | hxγ
      · exact hBL_av x hx ((hCamb_on x).mpr hxL)
      · obtain ⟨r', _, _, hr'⟩ := hγ_col x hxγ
        rcases hBL_sub x hx with h1 | h2
        · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) h1 hr'
        · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only [p_left, ac₁] at this; omega)) h2 hr'
    have hC'_av_R : ∀ x ∈ B_R, ¬ Γ.OnCycleVert C' x := by
      intro x hx hxC'
      rcases hL'sub x ((hC'on x).mp hxC') with hxL | hxγ
      · exact hBR_av x hx ((hCamb_on x).mpr hxL)
      · obtain ⟨r', _, _, hr'⟩ := hγ_col x hxγ
        rcases hBR_sub x hx with h1 | h2
        · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) h1 hr'
        · exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only [p_right, ac₂] at this; omega)) h2 hr'
    have hnot_str_amb : ∀ w, Γ.OnCycleVert C_amb w → ¬ Γ.InStrictInner C' w := by
      intro w ⟨c0, hc0, hlc0⟩ hstr
      have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hC_real.1
      rcases htwo.2.2 c0 hc0 Γ.outerFace with hout | hout
      · exact hC'sub c0 (Γ.inStrictInner_forall hC'.1 hstr hlc0) hout
      · exact hC'sub (Γ.map.t2 c0) (Γ.inStrictInner_forall hC'.1 hstr ((Γ.map_valid.1.2.1 c0).2.trans hlc0)) hout
    constructor
    · intro hvL_in
      rcases hBL_adj with ⟨bL, hbLB, hbL_adj⟩
      obtain ⟨wk, hwk⟩ := hBL_conn v_L0 hvL0_B bL hbLB
      have hbL_in : Γ.InStrictInner C' bL :=
        (Γ.inStrictInner_iff_of_walk_avoiding hC'.1 wk (fun z hz => hC'_av_L z (hwk z hz))).mp hvL_in
      rcases Γ.adj_closedInner_of_strictInner hC'.1 hbL_in hbL_adj with hon | hstr
      · exact (hC'on w_L).mp hon
      · exact absurd hstr (hnot_str_amb w_L hwL_C)
    · intro hvR_in
      rcases hBR_adj with ⟨bR, hbRB, hbR_adj⟩
      obtain ⟨wk, hwk⟩ := hBR_conn v_R0 hvR0_B bR hbRB
      have hbR_in : Γ.InStrictInner C' bR :=
        (Γ.inStrictInner_iff_of_walk_avoiding hC'.1 wk (fun z hz => hC'_av_R z (hwk z hz))).mp hvR_in
      rcases Γ.adj_closedInner_of_strictInner hC'.1 hbR_in hbR_adj with hon | hstr
      · exact (hC'on w_R).mp hon
      · exact absurd hstr (hnot_str_amb w_R hwR_C)
  have hpR_idx : per[(q + 1) + 2]'(by omega) = p_right := by
    have h := (hper_get ((q + 1) + 2) (by omega)).2.1
      (by dsimp only [ac₁, ac₂]; omega) (by dsimp only [ar₁, ar₂, ac₁, ac₂]; omega)
    exact Prod.ext (Fin.ext (by dsimp only [per, p_right, ar₁, ac₁, ac₂] at h ⊢; omega))
      (Fin.ext (by dsimp only [per, p_right, ac₂] at h ⊢; omega))
  have hpL_idx : per[3 * (q + 1) + (q - 1)]'(by omega) = p_left := by
    have h := (hper_get (3 * (q + 1) + (q - 1)) (by omega)).2.2.2
      (by dsimp only [ar₁, ar₂, ac₁, ac₂]; omega)
    exact Prod.ext (Fin.ext (by dsimp only [per, p_left, ar₁, ar₂, ac₁, ac₂] at h ⊢; omega))
      (Fin.ext (by dsimp only [per, p_left, ac₁] at h ⊢; omega))
  obtain ⟨i_L, hi_L, hwL_eq⟩ := List.mem_iff_getElem.mp ((hCamb_on w_L).mp hwL_C)
  obtain ⟨i_R, hi_R, hwR_eq⟩ := List.mem_iff_getElem.mp ((hCamb_on w_R).mp hwR_C)
  have hord_TR : i_top < i_R := hC_mono (c.1 + 1) ((q + 1) + 2)
    (by omega) (by omega) (by omega)
    i_top i_R (hCamb_len.symm ▸ hi_top) (hCamb_len.symm ▸ hi_R) v_top w_R
    (by rw [hCamb_lab i_top hi_top, hvt_eq]) (by rw [hpT_idx]; exact hvt_cell)
    (by rw [hCamb_lab i_R hi_R, hwR_eq]) (by rw [hpR_idx]; exact hwR_cell)
  have hord_RB : i_R < i_bot := hC_mono ((q + 1) + 2) (2 * (q + 1) + (q + 1 - (c.1 + 1)))
    (by omega) (by omega) (by omega)
    i_R i_bot (hCamb_len.symm ▸ hi_R) (hCamb_len.symm ▸ hi_bot) w_R v_bot
    (by rw [hCamb_lab i_R hi_R, hwR_eq]) (by rw [hpR_idx]; exact hwR_cell)
    (by rw [hCamb_lab i_bot hi_bot, hvb_eq]) (by rw [hpB_idx]; exact hvb_cell)
  have hord_BL : i_bot < i_L := hC_mono (2 * (q + 1) + (q + 1 - (c.1 + 1))) (3 * (q + 1) + (q - 1))
    (by omega) (by omega) (by omega)
    i_bot i_L (hCamb_len.symm ▸ hi_bot) (hCamb_len.symm ▸ hi_L) v_bot w_L
    (by rw [hCamb_lab i_bot hi_bot, hvb_eq]) (by rw [hpB_idx]; exact hvb_cell)
    (by rw [hCamb_lab i_L hi_L, hwL_eq]) (by rw [hpL_idx]; exact hwL_cell)
  have hwL_not_LR : w_L ∉ L_R := by
    intro h
    rcases (hLR_mem w_L).mp h with ⟨k, hk2, hk1, heq⟩ | hγw
    · have hnd := List.nodup_iff_injective_getElem.mp hL_amb.2.1
      have := Fin.mk.inj (hnd (a₁ := ⟨i_L, hi_L⟩) (a₂ := ⟨k, by omega⟩) (hwL_eq.trans heq)); omega
    · obtain ⟨r', _, _, hr'⟩ := hγ_col w_L ((hγ'_supp w_L).mp hγw)
      exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h'; have := congrArg (fun p => p.2.1) h'; dsimp only [p_left, ac₁] at this; omega)) hwL_cell hr'
  have hwR_not_LL : w_R ∉ L_L := by
    intro h
    rcases (hLL_mem w_R).mp h with ⟨k, hk, hkrng, heq⟩ | hγw
    · have hnd := List.nodup_iff_injective_getElem.mp hL_amb.2.1
      have := Fin.mk.inj (hnd (a₁ := ⟨i_R, hi_R⟩) (a₂ := ⟨k, hk⟩) (hwR_eq.trans heq)); omega
    · obtain ⟨r', _, _, hr'⟩ := hγ_col w_R ((hγ'_supp w_R).mp hγw)
      exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ (by intro h'; have := congrArg (fun p => p.2.1) h'; dsimp only [p_right, ac₂] at this; omega)) hwR_cell hr'
  have hvL0_in_L : Γ.InStrictInner LeftC v_L0 :=
    (hv_split v_L0 hvL_info.2.2 hvL_info.1 hvL_info.2.1).resolve_right
      (fun hR => hwL_not_LR ((htouch RightC L_R hRC_real hRC_on hLR_sub hsubR).1 hR))
  have hvR0_in_R : Γ.InStrictInner RightC v_R0 :=
    (hv_split v_R0 hvR_info.2.2 hvR_info.1 hvR_info.2.1).resolve_left
      (fun hL => hwR_not_LL ((htouch LeftC L_L hLC_real hLC_on hLL_sub hsubL).2 hL))
  -- Propagate `InStrictInner LeftC` across `LeftBox` and `InStrictInner RightC` across `RightBox`.
  let LeftBox : Fin (q + 4) × Fin (q + 4) → Prop :=
    fun p => 3 ≤ p.1.1 ∧ p.1.1 ≤ q ∧ 2 ≤ p.2.1 ∧ p.2.1 < c.1 + 2
  let RightBox : Fin (q + 4) × Fin (q + 4) → Prop :=
    fun p => 3 ≤ p.1.1 ∧ p.1.1 ≤ q ∧ c.1 + 2 < p.2.1 ∧ p.2.1 ≤ q + 1
  have hrect_conn : ∀ (r₁ r₂ c₁ c₂ : ℕ),
      ∀ (Pbox : Fin (q + 4) × Fin (q + 4) → Prop),
      (∀ p, Pbox p ↔ r₁ ≤ p.1.1 ∧ p.1.1 ≤ r₂ ∧ c₁ ≤ p.2.1 ∧ p.2.1 ≤ c₂) →
      ∀ p₁ p₂, Pbox p₁ → Pbox p₂ →
        Relation.ReflTransGen (fun a b => Pbox a ∧ Pbox b ∧ CellGridAdj a b) p₁ p₂ := by
    intro r₁ r₂ c₁ c₂ Pbox hPbox p₁ p₂ hp₁ hp₂
    -- First move row from `p₁.1` to `p₂.1` keeping col `p₁.2`, then move col from `p₁.2` to `p₂.2` keeping row `p₂.1`.
    have hrow : ∀ (k : ℕ) (a b : Fin (q + 4)) (col : Fin (q + 4)),
        (a.1 + k = b.1 ∨ b.1 + k = a.1) → Pbox (a, col) → Pbox (b, col) →
        Relation.ReflTransGen (fun x y => Pbox x ∧ Pbox y ∧ CellGridAdj x y) (a, col) (b, col) := by
      intro k
      induction k with
      | zero =>
        intro a b col h _ _
        have : a = b := Fin.ext (by omega)
        subst this; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro a b col h ha hb
        rcases h with h1 | h2
        · let a' : Fin (q + 4) := ⟨a.1 + 1, by omega⟩
          have ha' : Pbox (a', col) := (hPbox _).mpr ⟨by have h' := (hPbox _).mp ha; dsimp only [a'] at h' ⊢; omega,
            by have h' := (hPbox _).mp hb; dsimp only [a'] at h' ⊢; omega, ((hPbox _).mp ha).2.2.1, ((hPbox _).mp ha).2.2.2⟩
          exact Relation.ReflTransGen.head ⟨ha, ha', by dsimp only [CellGridAdj, a']; omega⟩
            (ih a' b col (Or.inl (by dsimp only [a']; omega)) ha' hb)
        · let a' : Fin (q + 4) := ⟨a.1 - 1, by omega⟩
          have ha' : Pbox (a', col) := (hPbox _).mpr ⟨by have h' := (hPbox _).mp hb; dsimp only [a'] at h' ⊢; omega,
            by have h' := (hPbox _).mp ha; dsimp only [a'] at h' ⊢; omega, ((hPbox _).mp ha).2.2.1, ((hPbox _).mp ha).2.2.2⟩
          exact Relation.ReflTransGen.head ⟨ha, ha', by dsimp only [CellGridAdj, a']; omega⟩
            (ih a' b col (Or.inr (by dsimp only [a']; omega)) ha' hb)
    have hcol : ∀ (k : ℕ) (row : Fin (q + 4)) (a b : Fin (q + 4)),
        (a.1 + k = b.1 ∨ b.1 + k = a.1) → Pbox (row, a) → Pbox (row, b) →
        Relation.ReflTransGen (fun x y => Pbox x ∧ Pbox y ∧ CellGridAdj x y) (row, a) (row, b) := by
      intro k
      induction k with
      | zero =>
        intro row a b h _ _
        have : a = b := Fin.ext (by omega)
        subst this; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro row a b h ha hb
        rcases h with h1 | h2
        · let a' : Fin (q + 4) := ⟨a.1 + 1, by omega⟩
          have ha' : Pbox (row, a') := (hPbox _).mpr ⟨((hPbox _).mp ha).1, ((hPbox _).mp ha).2.1,
            by have h' := (hPbox _).mp ha; dsimp only [a'] at h' ⊢; omega,
            by have h' := (hPbox _).mp hb; dsimp only [a'] at h' ⊢; omega⟩
          exact Relation.ReflTransGen.head ⟨ha, ha', by dsimp only [CellGridAdj, a']; omega⟩
            (ih row a' b (Or.inl (by dsimp only [a']; omega)) ha' hb)
        · let a' : Fin (q + 4) := ⟨a.1 - 1, by omega⟩
          have ha' : Pbox (row, a') := (hPbox _).mpr ⟨((hPbox _).mp ha).1, ((hPbox _).mp ha).2.1,
            by have h' := (hPbox _).mp hb; dsimp only [a'] at h' ⊢; omega,
            by have h' := (hPbox _).mp ha; dsimp only [a'] at h' ⊢; omega⟩
          exact Relation.ReflTransGen.head ⟨ha, ha', by dsimp only [CellGridAdj, a']; omega⟩
            (ih row a' b (Or.inr (by dsimp only [a']; omega)) ha' hb)
    have hmid : Pbox (p₂.1, p₁.2) := (hPbox _).mpr
      ⟨((hPbox _).mp hp₂).1, ((hPbox _).mp hp₂).2.1, ((hPbox _).mp hp₁).2.2.1, ((hPbox _).mp hp₁).2.2.2⟩
    have s1 := hrow (if p₁.1.1 ≤ p₂.1.1 then p₂.1.1 - p₁.1.1 else p₁.1.1 - p₂.1.1) p₁.1 p₂.1 p₁.2
      (by split_ifs <;> omega) hp₁ hmid
    have s2 := hcol (if p₁.2.1 ≤ p₂.2.1 then p₂.2.1 - p₁.2.1 else p₁.2.1 - p₂.2.1) p₂.1 p₁.2 p₂.2
      (by split_ifs <;> omega) hmid hp₂
    exact s1.trans s2
  have hLB_conn := W.ambient.cellUnion_connected LeftBox
    (hrect_conn 3 q 2 (c.1 + 1) LeftBox (fun p => by dsimp only [LeftBox]; omega))
  have hRB_conn := W.ambient.cellUnion_connected RightBox
    (hrect_conn 3 q (c.1 + 3) (q + 1) RightBox (fun p => by dsimp only [RightBox]; omega))
  have hdisj_LR_v : ∀ C_a C_b : List (Fin Γ.map.F),
      Γ.IsRealCycle C_a → Γ.IsRealCycle C_b →
      (∀ x, ¬ (Γ.InsideFlag C_a x ∧ Γ.InsideFlag C_b x)) →
      ∀ v, Γ.InStrictInner C_a v → ¬ Γ.OnCycleVert C_b v → ¬ Γ.InClosedInner C_b v := by
    intro C_a C_b hCa _ hdisj_ab v hva hnotb hcl
    rcases hcl with hon | ⟨_, _, x, hlabx, hinb⟩
    · exact hnotb hon
    · exact hdisj_ab x ⟨Γ.inStrictInner_forall hCa.1 hva hlabx, hinb⟩
  have hLeft_all : ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c'.1 < c.1 →
      ∀ v ∈ W.cell r c', Γ.InStrictInner LeftC v ∧ ¬ Γ.InClosedInner RightC v := by
    intro r c' hr1 hr2 hlt v hv
    obtain ⟨wk, hwk⟩ := hLB_conn v_L0 ⟨(⟨3, by omega⟩, ⟨2, by omega⟩), by dsimp only [LeftBox]; omega, hvL0⟩
      v ⟨(⟨r.1 + 2, by omega⟩, ⟨c'.1 + 2, by omega⟩), by dsimp only [LeftBox]; omega, hv⟩
    have hvin : Γ.InStrictInner LeftC v :=
      (Γ.inStrictInner_iff_of_walk_avoiding hLC_real.1 wk fun z hz => by
        obtain ⟨p, hp, hzp⟩ := hwk z hz
        exact (hnot_on_LR ⟨p.1.1 - 2, by dsimp only [LeftBox] at hp; omega⟩
          ⟨p.2.1 - 2, by dsimp only [LeftBox] at hp; omega⟩
          (by dsimp only [LeftBox] at hp ⊢; omega) (by dsimp only [LeftBox] at hp ⊢; omega)
          (by dsimp only [LeftBox] at hp ⊢; omega) z
          (by dsimp only [Workspace.cell]; convert hzp using 2 <;> exact Fin.ext (by dsimp only [LeftBox] at hp ⊢; omega))).1).mp hvL0_in_L
    exact ⟨hvin, hdisj_LR_v LeftC RightC hLC_real hRC_real (fun x ⟨h1, h2⟩ => hdisj x ⟨h2, h1⟩)
      v hvin (hnot_on_LR r c' hr1 hr2 (by omega) v hv).2.1⟩
  have hRight_all : ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c.1 < c'.1 →
      ∀ v ∈ W.cell r c', Γ.InStrictInner RightC v ∧ ¬ Γ.InClosedInner LeftC v := by
    intro r c' hr1 hr2 hgt v hv
    obtain ⟨wk, hwk⟩ := hRB_conn v_R0 ⟨(⟨3, by omega⟩, ⟨q + 1, by omega⟩), by dsimp only [RightBox]; omega, hvR0_amb⟩
      v ⟨(⟨r.1 + 2, by omega⟩, ⟨c'.1 + 2, by omega⟩), by dsimp only [RightBox]; omega, hv⟩
    have hvin : Γ.InStrictInner RightC v :=
      (Γ.inStrictInner_iff_of_walk_avoiding hRC_real.1 wk fun z hz => by
        obtain ⟨p, hp, hzp⟩ := hwk z hz
        exact (hnot_on_LR ⟨p.1.1 - 2, by dsimp only [RightBox] at hp; omega⟩
          ⟨p.2.1 - 2, by dsimp only [RightBox] at hp; omega⟩
          (by dsimp only [RightBox] at hp ⊢; omega) (by dsimp only [RightBox] at hp ⊢; omega)
          (by dsimp only [RightBox] at hp ⊢; omega) z
          (by dsimp only [Workspace.cell]; convert hzp using 2 <;> exact Fin.ext (by dsimp only [RightBox] at hp ⊢; omega))).2.1).mp hvR0_in_R
    exact ⟨hvin, hdisj_LR_v RightC LeftC hRC_real hLC_real hdisj
      v hvin (hnot_on_LR r c' hr1 hr2 (by omega) v hv).1⟩
  -- Edge classification for `LeftC` and `RightC` (from `hLC_edge` / `hRC_edge`).
  have hedge_class : ∀ C' : List (Fin Γ.map.F),
      (∀ z, Γ.map.toMap.OnCycle C' z → Γ.map.toMap.OnCycle C_amb z ∨ ∃ e ∈ γ'.edges, Γ.flagOfEdge e z) →
      ∀ z : Fin Γ.map.F, Γ.map.toMap.OnCycle C' z →
        (∃ e ∈ P.edges, Γ.flagOfEdge e z) ∨
        (∃ v, Γ.map.lab z = some v ∧
          ∃ p : Fin (q + 4) × Fin (q + 4),
            (p.1.1 ≤ 2 ∨ q + 1 ≤ p.1.1 ∨ p.2.1 ≤ 1 ∨ q + 2 ≤ p.2.1) ∧
            v ∈ W.ambient.cell p.1 p.2) := by
    intro C' hC'e z hz
    rcases hC'e z hz with hCamb_z | ⟨e, heγ', hfz⟩
    · right
      obtain ⟨e, heL, _, a, b, ha, _, _⟩ := (Γ.onCycle_iff_vCycleHasEdge hC_real hCamb_len hCamb_lab z).mp hCamb_z
      have ha_on : Γ.OnCycleVert C_amb a := by
        rcases (Γ.onCycle_iff_vCycleHasEdge hC_real hCamb_len hCamb_lab z).mp hCamb_z with ⟨e', ⟨j, hj, he'⟩, _, a', b', ha', hb', heq'⟩
        have haa' : a = a' := Option.some.inj (ha.symm.trans ha')
        subst haa'
        have hsym := he'.symm.trans heq'
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (hCamb_on _).mpr (List.getElem_mem hj)
        · exact (hCamb_on _).mpr (List.getElem_mem _)
      obtain ⟨p, hp_per, hap⟩ := hC_sub a ha_on
      have hp_out : p.1.1 ≤ 2 ∨ q + 1 ≤ p.1.1 ∨ p.2.1 ≤ 1 ∨ q + 2 ≤ p.2.1 := by
        rcases (hper_mem p).mp hp_per with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
        · left; rw [h1]; change 1 ≤ 2; omega
        · right; left; rw [h1]; change q + 1 ≤ q + 2; omega
        · right; right; left; rw [h2]
        · right; right; right; rw [h2]
      exact ⟨a, ha, p, hp_out, hap⟩
    · have heγ : e ∈ γ.edges := (hγ'_edges e).mp heγ'
      rcases hfz with ⟨hreal_z, a, b, ha, hb, rfl⟩
      have ha_γ : a ∈ γ.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges γ heγ
      obtain ⟨r', hr'1, hr'2, har'⟩ := hγ_col a ha_γ
      by_cases hint : 3 ≤ r'.1 ∧ r'.1 ≤ q
      · left
        have hac : a ∈ W.cell ⟨r'.1 - 2, by omega⟩ c := by
          dsimp only [Workspace.cell]; convert har' using 2; exact Fin.ext (by dsimp only; omega)
        exact ⟨s(a, b), hγ_edges_P a b heγ ⟨r'.1 - 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hac,
          hreal_z, a, b, ha, hb, rfl⟩
      · right
        exact ⟨a, ha, (r', ⟨c.1 + 2, by omega⟩), by dsimp only; omega, har'⟩
  exact ⟨L_L, L_R, LeftC, RightC, hLL_cyc, hLR_cyc, hLC_real, hRC_real, hL_l, hR_l,
    hLC_on, hRC_on, hLeft_all, hRight_all,
    hedge_class LeftC hLC_edge, hedge_class RightC hRC_edge⟩

/-! ## Step 3: Edge flag propagation, outer-collar exclusion, and rectangle containment -/

/-- If a real flag `z` of an edge `e` satisfies `¬ OnCycle C z ∧ InsideFlag C z`, then EVERY real
flag `z'` of `e` lies in `InsideFlag C` (and `e` is not an edge of `L`). -/
public theorem insideFlag_edge_of_not_onCycle {Γ : PlaneGraph}
    {L : List ℕ} {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) (hClen : C.length = L.length)
    (hClab : ∀ (i : ℕ) (hi : i < L.length), Γ.map.lab (C[i]'(hClen.symm ▸ hi)) = some (L[i]'hi))
    {e : Sym2 ℕ} {z : Fin Γ.map.F}
    (hfz : Γ.flagOfEdge e z) (hnot : ¬ Γ.map.toMap.OnCycle C z) (hin : Γ.InsideFlag C z) :
    ¬ PlaneGraph.vCycleHasEdge L e ∧ ∀ z' : Fin Γ.map.F, Γ.flagOfEdge e z' → Γ.InsideFlag C z' := by
  constructor
  · intro heL
    exact hnot ((Γ.onCycle_iff_vCycleHasEdge hC hClen hClab z).mpr ⟨e, heL, hfz⟩)
  · intro z' hfz'
    rcases hfz with ⟨hreal_z, a, b, ha, hb, heq⟩
    rcases hfz' with ⟨hreal_z', a', b', ha', hb', heq'⟩
    have hlab_eq : s(Γ.map.lab z, Γ.map.lab (Γ.map.t0 z)) =
        s(Γ.map.lab z', Γ.map.lab (Γ.map.t0 z')) := by
      rw [ha, hb, ha', hb']
      have hsym : s(a, b) = s(a', b') := heq.symm.trans heq'
      rw [Sym2.eq_iff] at hsym ⊢
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hse : Γ.map.toMap.SameEdge z z' := Γ.map_valid.2.2.2 z z' hreal_z hreal_z' hlab_eq
    have ht0_sf : Γ.map.toMap.SameFaceSide C z (Γ.map.t0 z) :=
      Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    have ht2_sf : Γ.map.toMap.SameFaceSide C z (Γ.map.t2 z) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot⟩)
    have hnot_t0 : ¬ Γ.map.toMap.OnCycle C (Γ.map.t0 z) := by
      rintro ⟨c, hc, hsec⟩
      exact hnot ⟨c, hc, hsec.trans (Γ.map.toMap.sameEdge_t0 z).symm⟩
    have ht02_sf : Γ.map.toMap.SameFaceSide C z (Γ.map.t0 (Γ.map.t2 z)) := by
      rw [Γ.map_valid.1.1.t0_t2]
      exact Relation.EqvGen.trans _ _ _ ht0_sf (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_t0⟩))
    have hsf_zz' : Γ.map.toMap.SameFaceSide C z z' := by
      rcases (Γ.map.toMap.sameEdge_iff Γ.map_valid.1.1).mp hse with rfl | rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact ht0_sf
      · exact ht2_sf
      · exact ht02_sf
    exact fun hout => hin (Relation.EqvGen.trans _ _ _ hout hsf_zz'.symm)

/-- Any sub-rectangle `[r₁, r₂] × [c₁, c₂]` in `Fin a × Fin b` is connected under `CellGridAdj`. -/
public theorem gridRect_connected {a b : ℕ} (r₁ r₂ c₁ c₂ : ℕ)
    (Pbox : Fin a × Fin b → Prop)
    (hPbox : ∀ p, Pbox p ↔ r₁ ≤ p.1.1 ∧ p.1.1 ≤ r₂ ∧ c₁ ≤ p.2.1 ∧ p.2.1 ≤ c₂) :
    ∀ p₁ p₂, Pbox p₁ → Pbox p₂ →
      Relation.ReflTransGen (fun x y => Pbox x ∧ Pbox y ∧ CellGridAdj x y) p₁ p₂ := by
  intro p₁ p₂ hp₁ hp₂
  have hrow : ∀ (k : ℕ) (x y : Fin a) (col : Fin b),
      (x.1 + k = y.1 ∨ y.1 + k = x.1) → Pbox (x, col) → Pbox (y, col) →
      Relation.ReflTransGen (fun u v => Pbox u ∧ Pbox v ∧ CellGridAdj u v) (x, col) (y, col) := by
    intro k
    induction k with
    | zero =>
      intro x y col h _ _; have : x = y := Fin.ext (by omega); subst this; exact .refl
    | succ k ih =>
      intro x y col h hx hy
      rcases h with h1 | h2
      · let x' : Fin a := ⟨x.1 + 1, by omega⟩
        have hx' : Pbox (x', col) := (hPbox _).mpr ⟨by have h' := (hPbox _).mp hx; dsimp only [x'] at h' ⊢; omega,
          by have h' := (hPbox _).mp hy; dsimp only [x'] at h' ⊢; omega, ((hPbox _).mp hx).2.2.1, ((hPbox _).mp hx).2.2.2⟩
        exact .head ⟨hx, hx', by dsimp only [CellGridAdj, x']; omega⟩
          (ih x' y col (Or.inl (by dsimp only [x']; omega)) hx' hy)
      · let x' : Fin a := ⟨x.1 - 1, by omega⟩
        have hx' : Pbox (x', col) := (hPbox _).mpr ⟨by have h' := (hPbox _).mp hy; dsimp only [x'] at h' ⊢; omega,
          by have h' := (hPbox _).mp hx; dsimp only [x'] at h' ⊢; omega, ((hPbox _).mp hx).2.2.1, ((hPbox _).mp hx).2.2.2⟩
        exact .head ⟨hx, hx', by dsimp only [CellGridAdj, x']; omega⟩
          (ih x' y col (Or.inr (by dsimp only [x']; omega)) hx' hy)
  have hcol : ∀ (k : ℕ) (row : Fin a) (x y : Fin b),
      (x.1 + k = y.1 ∨ y.1 + k = x.1) → Pbox (row, x) → Pbox (row, y) →
      Relation.ReflTransGen (fun u v => Pbox u ∧ Pbox v ∧ CellGridAdj u v) (row, x) (row, y) := by
    intro k
    induction k with
    | zero =>
      intro row x y h _ _; have : x = y := Fin.ext (by omega); subst this; exact .refl
    | succ k ih =>
      intro row x y h hx hy
      rcases h with h1 | h2
      · let x' : Fin b := ⟨x.1 + 1, by omega⟩
        have hx' : Pbox (row, x') := (hPbox _).mpr ⟨((hPbox _).mp hx).1, ((hPbox _).mp hx).2.1,
          by have h' := (hPbox _).mp hx; dsimp only [x'] at h' ⊢; omega,
          by have h' := (hPbox _).mp hy; dsimp only [x'] at h' ⊢; omega⟩
        exact .head ⟨hx, hx', by dsimp only [CellGridAdj, x']; omega⟩
          (ih row x' y (Or.inl (by dsimp only [x']; omega)) hx' hy)
      · let x' : Fin b := ⟨x.1 - 1, by omega⟩
        have hx' : Pbox (row, x') := (hPbox _).mpr ⟨((hPbox _).mp hx).1, ((hPbox _).mp hx).2.1,
          by have h' := (hPbox _).mp hy; dsimp only [x'] at h' ⊢; omega,
          by have h' := (hPbox _).mp hx; dsimp only [x'] at h' ⊢; omega⟩
        exact .head ⟨hx, hx', by dsimp only [CellGridAdj, x']; omega⟩
          (ih row x' y (Or.inr (by dsimp only [x']; omega)) hx' hy)
  have hmid : Pbox (p₂.1, p₁.2) := (hPbox _).mpr
    ⟨((hPbox _).mp hp₂).1, ((hPbox _).mp hp₂).2.1, ((hPbox _).mp hp₁).2.2.1, ((hPbox _).mp hp₁).2.2.2⟩
  exact (hrow (if p₁.1.1 ≤ p₂.1.1 then p₂.1.1 - p₁.1.1 else p₁.1.1 - p₂.1.1) p₁.1 p₂.1 p₁.2
    (by split_ifs <;> omega) hp₁ hmid).trans
    (hcol (if p₁.2.1 ≤ p₂.2.1 then p₂.2.1 - p₁.2.1 else p₁.2.1 - p₂.2.1) p₂.1 p₁.2 p₂.2
      (by split_ifs <;> omega) hmid hp₂)

/-- **Rectangle-exterior exclusion**: for any real cycle `H` in `W` whose vertices all lie in an
ambient box `[ar_lo, ar_hi] × [ac_lo, ac_hi]` (`1 ≤ ar_lo`, `ar_hi + 1 < q + 4`,
`1 ≤ ac_lo`, `ac_hi + 1 < q + 4`) and which excludes at least one vertex in `W.ambient.cell 0 0`
(for example, whenever `InsideFlag H ⊆ InsideFlag C_amb`), every ambient cell strictly outside
`[ar_lo, ar_hi] × [ac_lo, ac_hi]` lies strictly outside `InClosedInner H`. -/
public theorem not_inClosedInner_outside_ambient_rect {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    {H : List (Fin Γ.map.F)} (hH : Γ.IsRealCycle H)
    {ar_lo ar_hi ac_lo ac_hi : ℕ}
    (hlo_r : 1 ≤ ar_lo) (hhi_r : ar_hi + 1 < q + 4)
    (hlo_c : 1 ≤ ac_lo) (hhi_c : ac_hi + 1 < q + 4)
    (hH_box : ∀ v, Γ.OnCycleVert H v →
      ∃ p : Fin (q + 4) × Fin (q + 4),
        ar_lo ≤ p.1.1 ∧ p.1.1 ≤ ar_hi ∧ ac_lo ≤ p.2.1 ∧ p.2.1 ≤ ac_hi ∧
        v ∈ W.ambient.cell p.1 p.2)
    (hv0_out : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner H v₀) :
    ∀ p : Fin (q + 4) × Fin (q + 4),
      (p.1.1 < ar_lo ∨ ar_hi < p.1.1 ∨ p.2.1 < ac_lo ∨ ac_hi < p.2.1) →
      ∀ v ∈ W.ambient.cell p.1 p.2, ¬ Γ.InClosedInner H v := by
  let OutP : Fin (q + 4) × Fin (q + 4) → Prop :=
    fun p => p.1.1 < ar_lo ∨ ar_hi < p.1.1 ∨ p.2.1 < ac_lo ∨ ac_hi < p.2.1
  -- Every cell in `OutP` connects to `(0, 0)` inside `OutP` (move along row 0 / col 0 / row q+3 / col q+3).
  have hto00 : ∀ p, OutP p →
      Relation.ReflTransGen (fun x y => OutP x ∧ OutP y ∧ CellGridAdj x y) p (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    intro p hp
    have hstep_sub : ∀ (Psub : Fin (q + 4) × Fin (q + 4) → Prop),
        (∀ x, Psub x → OutP x) →
        ∀ x y, Relation.ReflTransGen (fun u v => Psub u ∧ Psub v ∧ CellGridAdj u v) x y →
          Relation.ReflTransGen (fun u v => OutP u ∧ OutP v ∧ CellGridAdj u v) x y := by
      intro Psub hsub x y h
      induction h with
      | refl => exact .refl
      | tail _ hst ih => exact ih.tail ⟨hsub _ hst.1, hsub _ hst.2.1, hst.2.2⟩
    have htop : ∀ x : Fin (q + 4) × Fin (q + 4), x.1.1 < ar_lo →
        Relation.ReflTransGen (fun u v => OutP u ∧ OutP v ∧ CellGridAdj u v) x (⟨0, by omega⟩, ⟨0, by omega⟩) := by
      intro x hx
      let B : Fin (q + 4) × Fin (q + 4) → Prop := fun u => 0 ≤ u.1.1 ∧ u.1.1 ≤ ar_lo - 1 ∧ 0 ≤ u.2.1 ∧ u.2.1 ≤ q + 3
      exact hstep_sub B (fun u hu => Or.inl (by dsimp only [B] at hu; omega)) x _
        (gridRect_connected 0 (ar_lo - 1) 0 (q + 3) B (fun u => Iff.rfl) x _
          (by dsimp only [B]; omega) (by dsimp only [B]; omega))
    have hleft : ∀ x : Fin (q + 4) × Fin (q + 4), x.2.1 < ac_lo →
        Relation.ReflTransGen (fun u v => OutP u ∧ OutP v ∧ CellGridAdj u v) x (⟨0, by omega⟩, ⟨0, by omega⟩) := by
      intro x hx
      let B : Fin (q + 4) × Fin (q + 4) → Prop := fun u => 0 ≤ u.1.1 ∧ u.1.1 ≤ q + 3 ∧ 0 ≤ u.2.1 ∧ u.2.1 ≤ ac_lo - 1
      exact hstep_sub B (fun u hu => Or.inr (Or.inr (Or.inl (by dsimp only [B] at hu; omega)))) x _
        (gridRect_connected 0 (q + 3) 0 (ac_lo - 1) B (fun u => Iff.rfl) x _
          (by dsimp only [B]; omega) (by dsimp only [B]; omega))
    have hbot : ∀ x : Fin (q + 4) × Fin (q + 4), ar_hi < x.1.1 →
        Relation.ReflTransGen (fun u v => OutP u ∧ OutP v ∧ CellGridAdj u v) x (⟨0, by omega⟩, ⟨0, by omega⟩) := by
      intro x hx
      let B : Fin (q + 4) × Fin (q + 4) → Prop := fun u => ar_hi + 1 ≤ u.1.1 ∧ u.1.1 ≤ q + 3 ∧ 0 ≤ u.2.1 ∧ u.2.1 ≤ q + 3
      have s1 := hstep_sub B (fun u hu => Or.inr (Or.inl (by dsimp only [B] at hu; omega))) x (⟨q + 3, by omega⟩, ⟨0, by omega⟩)
        (gridRect_connected (ar_hi + 1) (q + 3) 0 (q + 3) B (fun u => Iff.rfl) x _
          (by dsimp only [B]; omega) (by dsimp only [B]; omega))
      exact s1.trans (hleft (⟨q + 3, by omega⟩, ⟨0, by omega⟩) (by dsimp only; omega))
    have hright : ∀ x : Fin (q + 4) × Fin (q + 4), ac_hi < x.2.1 →
        Relation.ReflTransGen (fun u v => OutP u ∧ OutP v ∧ CellGridAdj u v) x (⟨0, by omega⟩, ⟨0, by omega⟩) := by
      intro x hx
      let B : Fin (q + 4) × Fin (q + 4) → Prop := fun u => 0 ≤ u.1.1 ∧ u.1.1 ≤ q + 3 ∧ ac_hi + 1 ≤ u.2.1 ∧ u.2.1 ≤ q + 3
      have s1 := hstep_sub B (fun u hu => Or.inr (Or.inr (Or.inr (by dsimp only [B] at hu; omega)))) x (⟨0, by omega⟩, ⟨q + 3, by omega⟩)
        (gridRect_connected 0 (q + 3) (ac_hi + 1) (q + 3) B (fun u => Iff.rfl) x _
          (by dsimp only [B]; omega) (by dsimp only [B]; omega))
      exact s1.trans (htop (⟨0, by omega⟩, ⟨q + 3, by omega⟩) (by dsimp only; omega))
    rcases hp with h1 | h2 | h3 | h4
    · exact htop p h1
    · exact hbot p h2
    · exact hleft p h3
    · exact hright p h4
  have hOut_symm : ∀ x y,
      Relation.ReflTransGen (fun u v => OutP u ∧ OutP v ∧ CellGridAdj u v) x y →
      Relation.ReflTransGen (fun u v => OutP u ∧ OutP v ∧ CellGridAdj u v) y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨hu, hv, ha⟩
      exact Relation.ReflTransGen.head ⟨hv, hu, by dsimp only [CellGridAdj] at ha ⊢; omega⟩ ih
  have hOut_conn := W.ambient.cellUnion_connected OutP fun p₁ p₂ hp₁ hp₂ =>
    (hto00 p₁ hp₁).trans (hOut_symm _ _ (hto00 p₂ hp₂))
  have hOut_av : ∀ p, OutP p → ∀ z ∈ W.ambient.cell p.1 p.2, ¬ Γ.OnCycleVert H z := by
    intro p hp z hz hzH
    obtain ⟨p', h1, h2, h3, h4, hzp'⟩ := hH_box z hzH
    have hne : p ≠ p' := by
      intro he; subst he; dsimp only [OutP] at hp; omega
    exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) hz hzp'
  obtain ⟨v₀, hv₀_cell, hv₀_out⟩ := hv0_out
  intro p hp v hv
  obtain ⟨wk, hwk⟩ := hOut_conn v₀ ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Or.inl (by dsimp only; omega), hv₀_cell⟩
    v ⟨p, hp, hv⟩
  have hwk_av : ∀ z ∈ wk.support, ¬ Γ.OnCycleVert H z := fun z hz => by
    obtain ⟨p', hp', hzp'⟩ := hwk z hz
    exact hOut_av p' hp' z hzp'
  have hv_not_str : ¬ Γ.InStrictInner H v := by
    rw [← Γ.inStrictInner_iff_of_walk_avoiding hH.1 wk hwk_av]
    exact fun h => hv₀_out (Or.inr h)
  rintro (hon | hstr)
  · exact hOut_av p hp v hv hon
  · exact hv_not_str hstr

end Workspace

end MinorDecomp
