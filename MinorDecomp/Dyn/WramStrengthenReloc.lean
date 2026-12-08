module

public import MinorDecomp.Dyn.WramStrengthenProcs
public import MinorDecomp.Dyn.WramStrengthenBU
public import MinorDecomp.Dyn.WramRefineDriverSpec
public import MinorDecomp.Dyn.WramPlaceEdgeH

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Edge Relocation & Annotated-TD Lifting for `dynStrengthen` (`WramStrengthenReloc`, `[Dyn2023, §7.1]`)

After `stInsertVertOnPrefix` inserts `u` on `W = pathToRoot (top u) ∪ pathToRoot (top v)` and
promotes `top[u] := root`, any existing edge `s(u, w)` that was stored at `tu = old top[u]` with
`tw = top[w] ≠ tu` must move up to `tw` so that `AnnotatedTD.IsAnnotatedTD` holds for the updated
tree decomposition `D₁`, before `tdPlaceEdge(u, v)` installs the new edge `s(u, v)` at `tv`.

* **Section 1 (`stRelocateUEdges`):** Deterministic `O(B² + 1)` Word-RAM procedure scanning the
  `idxU`-th row of `edges[tu]`, clearing each edge `s(u, w)` with `top[w] ≠ tu` from `edges[tu]`
  (`clearSymAdj_encodeClAdj`), and placing it into `edges[top[w]]` via `tdPlaceEdge`.
* **Section 2 (`strengthenAnnTD`):** Pure annotated tree decomposition `D₁` for
  `s.addEdge hu hv huv`, proving `strengthenAnnTD_isAnnotatedTD`, exact agreement with
  `relocModel` + `tdPlaceEdge(u, v)`, and invariance of `component` and any symmetric
  `DetTDAutomaton.run` outside `W`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

private lemma mem_pathToRoot_reloc {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {x v : V} : x ∈ pathToRoot T v ↔ T.Ancestor x v := by
  simp [pathToRoot]

/-! ## Section 1: Pure Model & Verified Word-RAM `stRelocateUEdges` (`O(B² + 1)`) -/

section RelocateUEdges

/-- One step of `stRelocateUEdges` at index `j` of `vs = (HOf tu).verts.sort (· ≤ ·)`:
if `s(u, vs[j])` is an edge at `tu` and `tw = top[vs[j]] ≠ tu`, move it from `tu` to `tw`. -/
noncomputable def relocStep (B tu u : ℕ) (topList : List ℕ) (vs : List ℕ)
    (st : (ℕ → FinGraph) × List ℕ) (j : ℕ) : (ℕ → FinGraph) × List ℕ :=
  let HCur := st.1
  let edgesCur := st.2
  let w := vs.getD j 0
  let tw := topList.getD w 0
  if (HCur tu).toSimpleGraph.Adj u w ∧ tw ≠ tu then
    let Htu' : FinGraph := ⟨(HCur tu).verts, (HCur tu).edges.erase s(u, w)⟩
    let Htw' : FinGraph := ⟨(HCur tw).verts, insert s(u, w) (HCur tw).edges⟩
    let HNext := fun x => if x = tu then Htu' else if x = tw then Htw' else HCur x
    let edges1 := flatSetRow edgesCur (B * B) tu (encodeClAdj B Htu')
    let edges2 := flatSetRow edges1 (B * B) tw (encodeClAdj B Htw')
    (HNext, edges2)
  else
    (HCur, edgesCur)

/-- Functional model of `stRelocateUEdges` after `k` iterations of the loop `j = 0 .. k - 1`. -/
noncomputable def relocModel (B tu u : ℕ) (topList : List ℕ) (vs : List ℕ)
    (HOf : ℕ → FinGraph) (edgesFlat : List ℕ) : ℕ → (ℕ → FinGraph) × List ℕ
  | 0 => (HOf, edgesFlat)
  | k + 1 => relocStep B tu u topList vs (relocModel B tu u topList vs HOf edgesFlat k) k

lemma relocModel_verts (B tu u : ℕ) (topList vs : List ℕ)
    (HOf : ℕ → FinGraph) (edgesFlat : List ℕ) (k x : ℕ) :
    ((relocModel B tu u topList vs HOf edgesFlat k).1 x).verts = (HOf x).verts := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [relocModel, relocStep]
    by_cases h : ((relocModel B tu u topList vs HOf edgesFlat k).1 tu).toSimpleGraph.Adj u (vs.getD k 0) ∧
        topList.getD (vs.getD k 0) 0 ≠ tu
    · rw [ite_eq_left h]; dsimp only
      by_cases hx1 : x = tu
      · subst hx1; rw [ite_eq_left rfl]; exact ih
      · rw [ite_eq_right (fun h' => hx1 h')]
        by_cases hx2 : x = topList.getD (vs.getD k 0) 0
        · subst hx2; rw [ite_eq_left rfl]; exact ih
        · rw [ite_eq_right (fun h' => hx2 h')]; exact ih
    · rw [ite_eq_right (fun h' => h h')]; exact ih

lemma relocModel_tu_edges_sub (B tu u : ℕ) (topList vs : List ℕ)
    (HOf : ℕ → FinGraph) (edgesFlat : List ℕ) (k : ℕ) :
    ((relocModel B tu u topList vs HOf edgesFlat k).1 tu).edges ⊆ (HOf tu).edges := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    simp only [relocModel, relocStep]
    by_cases h : ((relocModel B tu u topList vs HOf edgesFlat k).1 tu).toSimpleGraph.Adj u (vs.getD k 0) ∧
        topList.getD (vs.getD k 0) 0 ≠ tu
    · rw [ite_eq_left h]; dsimp only; rw [ite_eq_left rfl]
      exact Finset.Subset.trans (Finset.erase_subset _ _) ih
    · rw [ite_eq_right (fun h' => h h')]
      exact ih

lemma relocModel_edges_len {cap B tu u : ℕ} {topList vs : List ℕ}
    {HOf : ℕ → FinGraph} {edgesFlat : List ℕ}
    (hlen : edgesFlat.length = cap * (B * B))
    (htu : tu < cap)
    (htw : ∀ j < vs.length, (HOf tu).toSimpleGraph.Adj u (vs.getD j 0) →
      topList.getD (vs.getD j 0) 0 < cap)
    (k : ℕ) (hk : k ≤ vs.length) :
    (relocModel B tu u topList vs HOf edgesFlat k).2.length = cap * (B * B) := by
  induction k with
  | zero => exact hlen
  | succ k ih =>
    have hprev := ih (by wr_omega)
    simp only [relocModel, relocStep]
    by_cases h : ((relocModel B tu u topList vs HOf edgesFlat k).1 tu).toSimpleGraph.Adj u (vs.getD k 0) ∧
        topList.getD (vs.getD k 0) 0 ≠ tu
    · rw [ite_eq_left h]; dsimp only
      have hvt := relocModel_verts B tu u topList vs HOf edgesFlat k tu
      have hadj0 : (HOf tu).toSimpleGraph.Adj u (vs.getD k 0) :=
        ⟨h.1.1, hvt ▸ h.1.2.1, hvt ▸ h.1.2.2.1,
         relocModel_tu_edges_sub B tu u topList vs HOf edgesFlat k h.1.2.2.2⟩
      have htw_lt : topList.getD (vs.getD k 0) 0 < cap := htw k (by wr_omega) hadj0
      let Htu' : FinGraph := ⟨((relocModel B tu u topList vs HOf edgesFlat k).1 tu).verts,
        ((relocModel B tu u topList vs HOf edgesFlat k).1 tu).edges.erase s(u, vs.getD k 0)⟩
      let Htw' : FinGraph := ⟨((relocModel B tu u topList vs HOf edgesFlat k).1 (topList.getD (vs.getD k 0) 0)).verts,
        insert s(u, vs.getD k 0)
          ((relocModel B tu u topList vs HOf edgesFlat k).1 (topList.getD (vs.getD k 0) 0)).edges⟩
      have hlen1 := flatSetRow_length hprev (encodeClAdj_length B Htu') htu
      exact flatSetRow_length hlen1 (encodeClAdj_length B Htw') htw_lt
    · rw [ite_eq_right (fun h' => h h')]
      exact hprev

lemma relocModel_isCanonical {B tu u : ℕ} {topList vs : List ℕ}
    {HOf : ℕ → FinGraph} {edgesFlat : List ℕ}
    (hcan : ∀ x, (HOf x).IsCanonical)
    (htw_mem : ∀ j < vs.length, (HOf tu).toSimpleGraph.Adj u (vs.getD j 0) →
      topList.getD (vs.getD j 0) 0 ≠ tu →
      u ∈ (HOf (topList.getD (vs.getD j 0) 0)).verts ∧
      vs.getD j 0 ∈ (HOf (topList.getD (vs.getD j 0) 0)).verts)
    (k : ℕ) (hk : k ≤ vs.length) (x : ℕ) :
    ((relocModel B tu u topList vs HOf edgesFlat k).1 x).IsCanonical := by
  induction k generalizing x with
  | zero => exact hcan x
  | succ k ih =>
    simp only [relocModel, relocStep]
    by_cases h : ((relocModel B tu u topList vs HOf edgesFlat k).1 tu).toSimpleGraph.Adj u (vs.getD k 0) ∧
        topList.getD (vs.getD k 0) 0 ≠ tu
    · rw [ite_eq_left h]; dsimp only
      by_cases hx1 : x = tu
      · subst hx1; rw [ite_eq_left rfl]
        intro e he
        exact ih (by wr_omega) x e (Finset.mem_of_mem_erase he)
      · rw [ite_eq_right (fun h' => hx1 h')]
        by_cases hx2 : x = topList.getD (vs.getD k 0) 0
        · subst hx2; rw [ite_eq_left rfl]
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · have hvt := relocModel_verts B tu u topList vs HOf edgesFlat k tu
            have hadj0 : (HOf tu).toSimpleGraph.Adj u (vs.getD k 0) :=
              ⟨h.1.1, hvt ▸ h.1.2.1, hvt ▸ h.1.2.2.1,
               relocModel_tu_edges_sub B tu u topList vs HOf edgesFlat k h.1.2.2.2⟩
            have hmem := htw_mem k (by wr_omega) hadj0 h.2
            refine ⟨by simpa [Sym2.mk_isDiag_iff] using h.1.1, fun y hy => ?_⟩
            rw [relocModel_verts]
            rw [Sym2.mem_iff] at hy
            rcases hy with rfl | rfl
            · exact hmem.1
            · exact hmem.2
          · exact ih (by wr_omega) _ e he'
        · rw [ite_eq_right (fun h' => hx2 h')]
          exact ih (by wr_omega) x
    · rw [ite_eq_right (fun h' => h h')]
      exact ih (by wr_omega) x

lemma relocModel_edges_exact {B tu u : ℕ} {topList : List ℕ}
    {HOf : ℕ → FinGraph} {edgesFlat : List ℕ}
    (hcan : (HOf tu).IsCanonical)
    (k : ℕ) (hk : k ≤ ((HOf tu).verts.sort (· ≤ ·)).length) :
    let vs := (HOf tu).verts.sort (· ≤ ·)
    let HCur := (relocModel B tu u topList vs HOf edgesFlat k).1
    (∀ e, e ∈ (HCur tu).edges ↔ e ∈ (HOf tu).edges ∧
      ∀ i < k, ¬ (topList.getD (vs.getD i 0) 0 ≠ tu ∧ e = s(u, vs.getD i 0))) ∧
    (∀ x, x ≠ tu → ∀ e, e ∈ (HCur x).edges ↔
      e ∈ (HOf x).edges ∨ (e ∈ (HOf tu).edges ∧
        ∃ i < k, topList.getD (vs.getD i 0) 0 = x ∧ e = s(u, vs.getD i 0))) := by
  wr_set vs := (HOf tu).verts.sort (· ≤ ·)
  have hvs_nd : vs.Nodup := Finset.sort_nodup _ _
  induction k with
  | zero =>
    refine ⟨fun e => by simp [relocModel], fun x _ e => by simp [relocModel]⟩
  | succ k ih =>
    obtain ⟨ih_tu, ih_ne⟩ := ih (by wr_omega)
    wr_set Hprev := (relocModel B tu u topList vs HOf edgesFlat k).1
    wr_set w := vs.getD k 0
    wr_set tw := topList.getD w 0
    have hk_lt : k < vs.length := by wr_omega
    have hw_eq : w = vs[k]'hk_lt := List.getD_eq_getElem _ _ hk_lt
    have hw_ne_prev : ∀ i < k, vs.getD i 0 ≠ w := fun i hi heq => by
      have hi_lt : i < vs.length := by wr_omega
      rw [List.getD_eq_getElem _ _ hi_lt, hw_eq] at heq
      have hidx := (List.Nodup.getElem_inj_iff hvs_nd).mp heq
      wr_omega
    have hadj_iff : (Hprev tu).toSimpleGraph.Adj u w ↔ (HOf tu).toSimpleGraph.Adj u w := by
      have hvt : (Hprev tu).verts = (HOf tu).verts := relocModel_verts B tu u topList vs HOf edgesFlat k tu
      constructor
      · intro h
        exact ⟨h.1, hvt ▸ h.2.1, hvt ▸ h.2.2.1, ((ih_tu _).mp h.2.2.2).1⟩
      · intro h
        refine ⟨h.1, hvt.symm ▸ h.2.1, hvt.symm ▸ h.2.2.1, (ih_tu _).mpr ⟨h.2.2.2, ?_⟩⟩
        intro i hi ⟨_, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hw_ne_prev i hi h2.symm
        · exact h.1 h2.symm
    have hstep_tu : ∀ e, e ∈ ((relocModel B tu u topList vs HOf edgesFlat (k + 1)).1 tu).edges ↔
        e ∈ (HOf tu).edges ∧
        ∀ i < k + 1, ¬ (topList.getD (vs.getD i 0) 0 ≠ tu ∧ e = s(u, vs.getD i 0)) := by
      intro e
      simp only [relocModel, relocStep]
      by_cases h : (Hprev tu).toSimpleGraph.Adj u w ∧ tw ≠ tu
      · rw [ite_eq_left h]; dsimp only; rw [ite_eq_left rfl, Finset.mem_erase]
        change e ≠ s(u, w) ∧ e ∈ (Hprev tu).edges ↔ _
        rw [ih_tu]
        constructor
        · rintro ⟨hne, he0, hall⟩
          refine ⟨he0, fun i hi => ?_⟩
          by_cases hik : i = k
          · subst hik; rintro ⟨_, rfl⟩; exact hne rfl
          · exact hall i (by wr_omega)
        · rintro ⟨he0, hall⟩
          refine ⟨fun heq => hall k (by wr_omega) ⟨h.2, heq⟩, he0, fun i hi => hall i (by wr_omega)⟩
      · rw [ite_eq_right (fun h' => h h')]; dsimp only
        change e ∈ (Hprev tu).edges ↔ _
        rw [ih_tu]
        constructor
        · rintro ⟨he0, hall⟩
          refine ⟨he0, fun i hi => ?_⟩
          by_cases hik : i = k
          · subst hik
            rintro ⟨htw_ne, rfl⟩
            apply h
            refine ⟨hadj_iff.mpr ⟨?_, ?_, ?_, he0⟩, htw_ne⟩
            · exact fun heq => (hcan _ he0).1 (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
            · exact (hcan _ he0).2 u (Sym2.mem_mk_left _ _)
            · exact (hcan _ he0).2 w (Sym2.mem_mk_right _ _)
          · exact hall i (by wr_omega)
        · rintro ⟨he0, hall⟩
          exact ⟨he0, fun i hi => hall i (by wr_omega)⟩
    have hstep_ne : ∀ x, x ≠ tu → ∀ e,
        e ∈ ((relocModel B tu u topList vs HOf edgesFlat (k + 1)).1 x).edges ↔
        e ∈ (HOf x).edges ∨ (e ∈ (HOf tu).edges ∧
          ∃ i < k + 1, topList.getD (vs.getD i 0) 0 = x ∧ e = s(u, vs.getD i 0)) := by
      intro x hx e
      simp only [relocModel, relocStep]
      by_cases h : (Hprev tu).toSimpleGraph.Adj u w ∧ tw ≠ tu
      · rw [ite_eq_left h]; dsimp only; rw [ite_eq_right (fun h' => hx h')]
        by_cases hxt : x = tw
        · subst hxt
          rw [ite_eq_left rfl, Finset.mem_insert]
          change e = s(u, w) ∨ e ∈ (Hprev tw).edges ↔ _
          rw [ih_ne tw hx]
          constructor
          · rintro (rfl | h0 | ⟨he0, i, hi, h1, h2⟩)
            · right; exact ⟨(hadj_iff.mp h.1).2.2.2, k, by wr_omega, rfl, rfl⟩
            · left; exact h0
            · right; exact ⟨he0, i, by wr_omega, h1, h2⟩
          · rintro (h0 | ⟨he0, i, hi, h1, h2⟩)
            · right; left; exact h0
            · by_cases hik : i = k
              · subst hik; left; exact h2
              · right; right; exact ⟨he0, i, by wr_omega, h1, h2⟩
        · rw [ite_eq_right (fun h' => hxt h')]
          change e ∈ (Hprev x).edges ↔ _
          rw [ih_ne x hx]
          constructor
          · rintro (h0 | ⟨he0, i, hi, h1, h2⟩)
            · left; exact h0
            · right; exact ⟨he0, i, by wr_omega, h1, h2⟩
          · rintro (h0 | ⟨he0, i, hi, h1, h2⟩)
            · left; exact h0
            · by_cases hik : i = k
              · subst hik; exact absurd h1.symm hxt
              · right; exact ⟨he0, i, by wr_omega, h1, h2⟩
      · rw [ite_eq_right (fun h' => h h')]; dsimp only
        change e ∈ (Hprev x).edges ↔ _
        rw [ih_ne x hx]
        constructor
        · rintro (h0 | ⟨he0, i, hi, h1, h2⟩)
          · left; exact h0
          · right; exact ⟨he0, i, by wr_omega, h1, h2⟩
        · rintro (h0 | ⟨he0, i, hi, h1, h2⟩)
          · left; exact h0
          · by_cases hik : i = k
            · subst hik
              exfalso; apply h
              have htw_ne' : tw ≠ tu := by rw [show tw = x from h1]; exact hx
              refine ⟨hadj_iff.mpr ⟨?_, ?_, ?_, h2 ▸ he0⟩, htw_ne'⟩
              · exact fun heq => (hcan _ he0).1 (by rw [h2, heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
              · exact (hcan _ he0).2 u (by rw [h2]; exact Sym2.mem_mk_left _ _)
              · exact (hcan _ he0).2 w (by rw [h2]; exact Sym2.mem_mk_right _ _)
            · right; exact ⟨he0, i, by wr_omega, h1, h2⟩
    exact ⟨hstep_tu, hstep_ne⟩

lemma relocModel_flatRow {cap B tu u : ℕ} {topList vs : List ℕ}
    {HOf : ℕ → FinGraph} {edgesFlat : List ℕ}
    (hlen : edgesFlat.length = cap * (B * B))
    (htu : tu < cap)
    (htw : ∀ j < vs.length, (HOf tu).toSimpleGraph.Adj u (vs.getD j 0) →
      topList.getD (vs.getD j 0) 0 < cap)
    (k : ℕ) (hk : k ≤ vs.length) (x : ℕ) (hx : x < cap)
    (hrow : flatRow edgesFlat (B * B) x = encodeClAdj B (HOf x)) :
    flatRow (relocModel B tu u topList vs HOf edgesFlat k).2 (B * B) x =
      encodeClAdj B ((relocModel B tu u topList vs HOf edgesFlat k).1 x) := by
  induction k with
  | zero => exact hrow
  | succ k ih =>
    have hprev_len := relocModel_edges_len hlen htu htw k (by wr_omega)
    have ih' := ih (by wr_omega)
    simp only [relocModel, relocStep]
    by_cases h : ((relocModel B tu u topList vs HOf edgesFlat k).1 tu).toSimpleGraph.Adj u (vs.getD k 0) ∧
        topList.getD (vs.getD k 0) 0 ≠ tu
    · rw [ite_eq_left h]
      have hvt := relocModel_verts B tu u topList vs HOf edgesFlat k tu
      have hadj0 : (HOf tu).toSimpleGraph.Adj u (vs.getD k 0) :=
        ⟨h.1.1, hvt ▸ h.1.2.1, hvt ▸ h.1.2.2.1,
         relocModel_tu_edges_sub B tu u topList vs HOf edgesFlat k h.1.2.2.2⟩
      have htw_lt : topList.getD (vs.getD k 0) 0 < cap := htw k (by wr_omega) hadj0
      let Htu' : FinGraph := ⟨((relocModel B tu u topList vs HOf edgesFlat k).1 tu).verts,
        ((relocModel B tu u topList vs HOf edgesFlat k).1 tu).edges.erase s(u, vs.getD k 0)⟩
      let Htw' : FinGraph := ⟨((relocModel B tu u topList vs HOf edgesFlat k).1 (topList.getD (vs.getD k 0) 0)).verts,
        insert s(u, vs.getD k 0)
          ((relocModel B tu u topList vs HOf edgesFlat k).1 (topList.getD (vs.getD k 0) 0)).edges⟩
      have hlen1 := flatSetRow_length hprev_len (encodeClAdj_length B Htu') htu
      by_cases hxt : x = topList.getD (vs.getD k 0) 0
      · subst hxt
        rw [flatRow_flatSetRow_self hlen1 (encodeClAdj_length B Htw') htw_lt]
        dsimp only
        rw [ite_eq_right (fun h' => h.2 h'), ite_eq_left rfl]
      · rw [flatRow_flatSetRow_ne hlen1 (encodeClAdj_length B Htw') htw_lt hx hxt]
        by_cases hxu : x = tu
        · subst hxu
          rw [flatRow_flatSetRow_self hprev_len (encodeClAdj_length B Htu') htu]
          dsimp only
          rw [ite_eq_left rfl]
        · rw [flatRow_flatSetRow_ne hprev_len (encodeClAdj_length B Htu') htu hx hxu]
          dsimp only
          rw [ite_eq_right (fun h' => hxu h'), ite_eq_right (fun h' => hxt h'), ih']
    · rw [ite_eq_right (fun h' => absurd h' h)]
      exact ih'

/-- One iteration of `stRelocateUEdges`: checks entry `(idxU, j)` in `edges[tu]`; if it is `1` and
`tw = top[bag[tu][j]] ≠ tu`, clears `(idxU, j)`/`(j, idxU)` from `edges[tu]` and places `(u, w)` via
`tdPlaceEdgeH` (`O(B + 1)`). -/
wram_def stRelocateOne (placeEdgeP : ℕ)
    (pTop, pHeight, pBagLen, pBag, pEdges, B, tu, u, idxU, j) {
  pMat := pEdges + tu * (B * B)
  hasE := mem[pMat + idxU * B + j]
  if hasE == 1 {
    w := mem[pBag + tu * B + j]
    tw := mem[pTop + w]
    if tw == tu {
    } else {
      mem[pMat + idxU * B + j] := 0
      mem[pMat + j * B + idxU] := 0
      _x := placeEdgeP(pTop, pHeight, pBagLen, pBag, pEdges, B, u, w)
    }
  }
  return 0
}

/-- Input bundle for `stRelocateOneSpec`. -/
structure StRelocOneIn where
  cap : ℕ
  n : ℕ
  B : ℕ
  tu : ℕ
  u : ℕ
  j : ℕ
  topList : List ℕ
  heightList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  HOf : ℕ → FinGraph

noncomputable def stRelocateOneSpec (ws : ℕ) : Spec StRelocOneIn where
  pre := fun d args =>
    ⨆ (pTop : ℕ) (pHeight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      let vs := (d.HOf d.tu).verts.sort (· ≤ ·)
      let idxU := vs.idxOf d.u
      ⌜args = [pTop, pHeight, pBagLen, pBag, pEdges, d.B, d.tu, d.u, idxU, d.j] ∧
        1 ≤ d.B ∧ d.u < d.n ∧ d.tu < d.cap ∧ d.j < (d.HOf d.tu).verts.card ∧
        d.topList.length = d.n ∧ d.heightList.length = d.cap ∧ d.blList.length = d.cap ∧
        d.bagFlat.length = d.cap * d.B ∧ d.edgesFlat.length = d.cap * (d.B * d.B) ∧
        d.topList.getD d.u 0 < d.cap ∧
        (d.HOf d.tu).IsCanonical ∧ (d.HOf d.tu).verts.card ≤ d.B ∧ d.u ∈ (d.HOf d.tu).verts ∧
        flatRow d.bagFlat d.B d.tu = encodeBagRow d.B (d.HOf d.tu).verts ∧
        flatRow d.edgesFlat (d.B * d.B) d.tu = encodeClAdj d.B (d.HOf d.tu) ∧
        (let w := vs.getD d.j 0
         (d.HOf d.tu).toSimpleGraph.Adj d.u w →
          w < d.n ∧
          let tw := d.topList.getD w 0
          tw < d.cap ∧
          (tw ≠ d.tu →
            (d.HOf tw).IsCanonical ∧ (d.HOf tw).verts.card ≤ d.B ∧
            d.u ∈ (d.HOf tw).verts ∧ w ∈ (d.HOf tw).verts ∧
            (tw = d.topList.getD d.u 0 ∨ d.heightList.getD tw 0 < d.heightList.getD (d.topList.getD d.u 0) 0) ∧
            d.blList.getD tw 0 = (d.HOf tw).verts.card ∧
            flatRow d.bagFlat d.B tw = encodeBagRow d.B (d.HOf tw).verts ∧
            flatRow d.edgesFlat (d.B * d.B) tw = encodeClAdj d.B (d.HOf tw))) ∧
        d.cap * (d.B * d.B) + d.n + 64 < 2 ^ ws⌝ *
      Assn.list pTop d.topList * Assn.list pHeight d.heightList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat
  post := fun d args r =>
    ⨆ (pTop : ℕ) (pHeight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      let vs := (d.HOf d.tu).verts.sort (· ≤ ·)
      let idxU := vs.idxOf d.u
      let res := relocStep d.B d.tu d.u d.topList vs (d.HOf, d.edgesFlat) d.j
      ⌜args = [pTop, pHeight, pBagLen, pBag, pEdges, d.B, d.tu, d.u, idxU, d.j] ∧ r = 0⌝ *
      Assn.list pTop d.topList * Assn.list pHeight d.heightList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pEdges res.2

theorem stRelocateOne_meets {ws : ℕ} {prog : Program} {f placeEdgeP : ℕ} {Kpl : ℕ}
    (hf : prog.procs[f]? = some (stRelocateOne placeEdgeP))
    (hpl : Meets ws prog placeEdgeP ((tdPlaceEdgeHSpec ws).withCost fun d _ => Kpl * (d.B + 1))) :
    Meets ws prog f ((stRelocateOneSpec ws).withCost fun d _ => Kpl * (d.B + 1) + 96) := by
  sep_enter d with hB1 hu htu hj_lt htop_l hh_l hbl_l hbag_l hedg_l
    htopu_lt hcan_tu htu_card hu_mem hbag_tu hedg_tu hnbr hws
  sep_words
  wr_set vs := (d.HOf d.tu).verts.sort (· ≤ ·) with hvs_def
  wr_set kB := (d.HOf d.tu).verts.card with hkB_def
  have hvs_len : vs.length = kB := Finset.length_sort _
  have hu_vs : d.u ∈ vs := (Finset.mem_sort _).mpr hu_mem
  wr_set idxU := vs.idxOf d.u with hidxU_def
  have hidxU_lt : idxU < vs.length := List.idxOf_lt_length_iff.mpr hu_vs
  have hvs_idxU : vs[idxU]'hidxU_lt = d.u := List.getElem_idxOf hidxU_lt
  have hj_vs : d.j < vs.length := by wr_omega
  have hB_pos : 0 < d.B := by wr_omega
  have hBB_ge : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
  have hcapB_le : d.cap * d.B ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_left d.cap hBB_ge
  have hBB_le : d.B * d.B ≤ d.cap * (d.B * d.B) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have htuB_lt : d.tu * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right htu hB_pos
  have htuBB_lt : d.tu * (d.B * d.B) < d.cap * (d.B * d.B) :=
    Nat.mul_lt_mul_of_pos_right htu (Nat.mul_pos hB_pos hB_pos)
  have hpTop_end : pTop + d.n ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBag_end : pBag + d.cap * d.B ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hbag_l]; exact Nat.mul_pos (by wr_omega) hB_pos)); wr_omega
  have hpEdg_end : pEdges + d.cap * (d.B * d.B) ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by rw [hedg_l]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos))); wr_omega
  have hpRow_end : pBag + d.tu * d.B + d.B ≤ 2 ^ ws := by
    have : (d.tu + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B htu
    have : d.tu * d.B + d.B = (d.tu + 1) * d.B := by ring
    wr_omega
  have hpMat_end : pEdges + d.tu * (d.B * d.B) + d.B * d.B ≤ 2 ^ ws := by
    have : (d.tu + 1) * (d.B * d.B) ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_right _ htu
    have : d.tu * (d.B * d.B) + d.B * d.B = (d.tu + 1) * (d.B * d.B) := by ring
    wr_omega
  have hidxU_B : idxU < d.B := by wr_omega
  have hj_B : d.j < d.B := by wr_omega
  have hij_lt : idxU * d.B + d.j < d.B * d.B := by
    have : (idxU + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B hidxU_B
    have : idxU * d.B + d.B = (idxU + 1) * d.B := by ring
    wr_omega
  have hji_lt : d.j * d.B + idxU < d.B * d.B := by
    have : (d.j + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B hj_B
    have : d.j * d.B + d.B = (d.j + 1) * d.B := by ring
    wr_omega
  wr_set w := vs[d.j]'hj_vs with hw_def
  have hw_getD : vs.getD d.j 0 = w := List.getD_eq_getElem _ _ hj_vs
  have hw_mem_tu : w ∈ (d.HOf d.tu).verts := (Finset.mem_sort _).mp (List.getElem_mem hj_vs)
  have hhasE_val : (encodeClAdj d.B (d.HOf d.tu))[idxU * d.B + d.j]'(by rw [encodeClAdj_length]; exact hij_lt) =
      if (d.HOf d.tu).toSimpleGraph.Adj d.u w then 1 else 0 := by
    rw [← List.getD_eq_getElem _ 0 (by rw [encodeClAdj_length]; exact hij_lt),
      encodeClAdj_getD hidxU_B hj_B]
    change (match vs[idxU]?, vs[d.j]? with
      | some a, some b => if (d.HOf d.tu).toSimpleGraph.Adj a b then 1 else 0
      | _, _ => 0) = _
    rw [List.getElem?_eq_getElem hidxU_lt, List.getElem?_eq_getElem hj_vs, hvs_idxU]
  have hmat_len : (encodeClAdj d.B (d.HOf d.tu)).length = d.B * d.B := encodeClAdj_length d.B _
  sep_step -- pMat := pEdges + tu * (B * B)
  try subst pMat
  sep_apply (assn_flat_split_row pEdges hedg_l htu)
  sep_apply (show Assn.list (pEdges + d.tu * (d.B * d.B)) (flatRow d.edgesFlat (d.B * d.B) d.tu) =
    Assn.list (pEdges + d.tu * (d.B * d.B)) (encodeClAdj d.B (d.HOf d.tu)) from congrArg _ hedg_tu)
  sep_step -- hasE := mem[pMat + idxU * B + j]
  have hhasE' : hasE = if (d.HOf d.tu).toSimpleGraph.Adj d.u w then 1 else 0 := by
    rw [hhasE, hhasE_val]
  subst hhasE'
  sep_step -- if hasE == 1
  · have hadj : (d.HOf d.tu).toSimpleGraph.Adj d.u w := by
      by_contra hna; simp [hna] at hcond
    have hnbr_w := hnbr (hw_getD.symm ▸ hadj)
    have hw_lt_n : w < d.n := hw_getD ▸ hnbr_w.1
    wr_set tw := d.topList.getD w 0 with htw_def
    have htw_lt : tw < d.cap := by rw [htw_def, ← hw_getD]; exact hnbr_w.2.1
    have htw_get : d.topList[w]'(by wr_omega) = tw := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step -- seq_assoc
    sep_apply (assn_flat_split_row pBag hbag_l htu)
    sep_apply (show Assn.list (pBag + d.tu * d.B) (flatRow d.bagFlat d.B d.tu) =
      Assn.list (pBag + d.tu * d.B) vs *
      Assn.list (pBag + d.tu * d.B + kB) (List.replicate (d.B - kB) 0) from by
      rw [hbag_tu, assn_encodeBagRow_split])
    sep_step -- w := mem[pBag + tu * B + j]
    try subst w_1
    sep_apply (show Assn.list (pBag + d.tu * d.B) vs *
        Assn.list (pBag + d.tu * d.B + kB) (List.replicate (d.B - kB) 0) =
      Assn.list (pBag + d.tu * d.B) (flatRow d.bagFlat d.B d.tu) from by
      rw [hbag_tu, assn_encodeBagRow_split])
    sep_apply (assn_flat_split_row pBag hbag_l htu).symm
    sep_step -- seq_assoc
    sep_step -- tw := mem[pTop + w]
    have htw1 : tw_1 = tw := htw_1.trans htw_get
    subst htw1
    sep_step -- if tw == tu
    · have htw_eq : tw = d.tu := hcond_1
      sep_step -- skip
      sep_apply (show Assn.list (pEdges + d.tu * (d.B * d.B)) (encodeClAdj d.B (d.HOf d.tu)) =
        Assn.list (pEdges + d.tu * (d.B * d.B)) (flatRow d.edgesFlat (d.B * d.B) d.tu) from congrArg _ hedg_tu.symm)
      sep_apply (assn_flat_split_row pEdges hedg_l htu).symm
      have hnxt : (relocStep d.B d.tu d.u d.topList vs (d.HOf, d.edgesFlat) d.j).2 = d.edgesFlat := by
        simp only [relocStep]
        rw [ite_eq_right (fun h => h.2 (by rw [hw_getD, ← htw_def, htw_eq]))]
      sep_apply (show Assn.list pEdges d.edgesFlat =
        Assn.list pEdges (relocStep d.B d.tu d.u d.topList vs (d.HOf, d.edgesFlat) d.j).2 from by rw [hnxt])
      sep_step -- return 0
    · have htw_ne : tw ≠ d.tu := hcond_1
      have hnbr_tw := hnbr_w.2.2 (by rwa [hw_getD, ← htw_def])
      rw [hw_getD] at hnbr_tw
      have hclr_eq : clearSymAdj d.B (encodeClAdj d.B (d.HOf d.tu)) idxU d.j =
          encodeClAdj d.B ⟨(d.HOf d.tu).verts, (d.HOf d.tu).edges.erase s(d.u, w)⟩ := by
        have hidx_w : vs.idxOf w = d.j := by
          rw [hw_def]; exact List.Nodup.idxOf_getElem (Finset.sort_nodup _ _) d.j hj_vs
        have h1 := clearSymAdj_encodeClAdj (B := d.B) hcan_tu htu_card hu_mem hw_mem_tu hadj.1
        simpa only [← hvs_def, ← hidxU_def, hidx_w] using h1
      sep_step -- seq_assoc
      sep_step -- mem[pMat + idxU * B + j] := 0
      sep_step -- seq_assoc
      sep_step -- mem[pMat + j * B + idxU] := 0
      sep_apply (show Assn.list (pEdges + d.tu * (d.B * d.B))
          (((encodeClAdj d.B (d.HOf d.tu)).set (idxU * d.B + d.j) 0).set (d.j * d.B + idxU) 0) =
        Assn.list (pEdges + d.tu * (d.B * d.B))
          (encodeClAdj d.B ⟨(d.HOf d.tu).verts, (d.HOf d.tu).edges.erase s(d.u, w)⟩) from by
        change Assn.list _ (clearSymAdj d.B (encodeClAdj d.B (d.HOf d.tu)) idxU d.j) = _; rw [hclr_eq])
      sep_apply (assn_flat_set_row pEdges hedg_l (encodeClAdj_length d.B _) htu).symm
      wr_set edges1 := flatSetRow d.edgesFlat (d.B * d.B) d.tu
        (encodeClAdj d.B ⟨(d.HOf d.tu).verts, (d.HOf d.tu).edges.erase s(d.u, w)⟩)
      have hedg1_len : edges1.length = d.cap * (d.B * d.B) :=
        flatSetRow_length hedg_l (encodeClAdj_length d.B _) htu
      have hedg1_tw : flatRow edges1 (d.B * d.B) tw = encodeClAdj d.B (d.HOf tw) := by
        rw [flatRow_flatSetRow_ne hedg_l (encodeClAdj_length d.B _) htu htw_lt htw_ne, hnbr_tw.2.2.2.2.2.2.2]
      wr_set dPl : TdPlaceEdgeHIn :=
        ⟨d.cap, d.n, d.B, d.u, w, d.topList, d.heightList, d.blList, d.bagFlat, edges1, d.HOf tw⟩
      have hpl_node : tdPlaceEdgeHNode dPl = tw := by
        unfold tdPlaceEdgeHNode; dsimp only [dPl]
        rw [← htw_def]
        rcases hnbr_tw.2.2.2.2.1 with heq | hlt
        · rw [← htw_def] at heq; rw [← heq]; simp
        · rw [← htw_def] at hlt; exact ite_eq_left hlt
      have hdPl_ne : dPl.u ≠ dPl.v := hadj.1
      have hdPl_tu : dPl.topList.getD dPl.u 0 < dPl.cap := htopu_lt
      have hdPl_tv : dPl.topList.getD dPl.v 0 < dPl.cap := htw_lt
      have hdPl_can : dPl.H.IsCanonical := hnbr_tw.1
      have hdPl_card : dPl.H.verts.card ≤ dPl.B := hnbr_tw.2.1
      have hdPl_uH : dPl.u ∈ dPl.H.verts := hnbr_tw.2.2.1
      have hdPl_vH : dPl.v ∈ dPl.H.verts := hnbr_tw.2.2.2.1
      have hdPl_bl : dPl.blList.getD (tdPlaceEdgeHNode dPl) 0 = dPl.H.verts.card := by
        rw [hpl_node]; exact hnbr_tw.2.2.2.2.2.1
      have hdPl_bag : flatRow dPl.bagFlat dPl.B (tdPlaceEdgeHNode dPl) = encodeBagRow dPl.B dPl.H.verts := by
        rw [hpl_node]; exact hnbr_tw.2.2.2.2.2.2.1
      have hdPl_edg : flatRow dPl.edgesFlat (dPl.B * dPl.B) (tdPlaceEdgeHNode dPl) = encodeClAdj dPl.B dPl.H := by
        rw [hpl_node]; exact hedg1_tw
      have hdPl_ws : dPl.cap * (dPl.B * dPl.B) + dPl.n + 32 < 2 ^ ws := by dsimp only [dPl]; wr_omega
      sep_step from dPl
      have hnxt : (relocStep d.B d.tu d.u d.topList vs (d.HOf, d.edgesFlat) d.j).2 =
          flatSetRow edges1 (d.B * d.B) tw
            (encodeClAdj d.B ⟨(d.HOf tw).verts, insert s(d.u, w) (d.HOf tw).edges⟩) := by
        simp only [relocStep]
        rw [ite_eq_left ⟨by rwa [hw_getD], by rwa [hw_getD, ← htw_def]⟩]
        simp only [hw_getD, ← htw_def, edges1]
      sep_apply (show Assn.list pEdges (flatSetRow edges1 (d.B * d.B) (tdPlaceEdgeHNode dPl)
          (encodeClAdj d.B ⟨(d.HOf tw).verts, insert s(d.u, w) (d.HOf tw).edges⟩)) =
        Assn.list pEdges (relocStep d.B d.tu d.u d.topList vs (d.HOf, d.edgesFlat) d.j).2 from by
        rw [hpl_node, ← hnxt])
      have hcost_pl : (0 : ℤ) ≤ ((Kpl * (d.B + 1) + 96 : ℕ) : ℤ) - 67 -
          ((Kpl * (dPl.B + 1) : ℕ) : ℤ) - 12 := by
        dsimp only [dPl]; push_cast; wr_omega
      sep_step -- return 0
  · have hna : ¬ (d.HOf d.tu).toSimpleGraph.Adj d.u w := by
      intro ha; simp [ha] at hcond
    sep_step -- skip
    sep_apply (show Assn.list (pEdges + d.tu * (d.B * d.B)) (encodeClAdj d.B (d.HOf d.tu)) =
      Assn.list (pEdges + d.tu * (d.B * d.B)) (flatRow d.edgesFlat (d.B * d.B) d.tu) from congrArg _ hedg_tu.symm)
    sep_apply (assn_flat_split_row pEdges hedg_l htu).symm
    have hnxt : (relocStep d.B d.tu d.u d.topList vs (d.HOf, d.edgesFlat) d.j).2 = d.edgesFlat := by
      simp only [relocStep]
      rw [ite_eq_right (fun h => hna (hw_getD ▸ h.1))]
    sep_apply (show Assn.list pEdges d.edgesFlat =
      Assn.list pEdges (relocStep d.B d.tu d.u d.topList vs (d.HOf, d.edgesFlat) d.j).2 from by rw [hnxt])
    sep_step -- return 0

/-- Relocates all edges `s(u, w)` stored at `tu = old top[u]` whose other endpoint has
`top[w] ≠ tu`, calling `stRelocateOne` across `j = 0 .. bagLen[tu] - 1` (`O(B² + 1)`). -/
wram_def stRelocateUEdges (idxOfP relocOneP : ℕ)
    (pTop, pHeight, pBagLen, pBag, pEdges, B, tu, u) {
  kB := mem[pBagLen + tu]
  pRow := pBag + tu * B
  idxU := idxOfP(pRow, kB, u)
  j := 0
  while j < kB {
    _r := relocOneP(pTop, pHeight, pBagLen, pBag, pEdges, B, tu, u, idxU, j)
    j := j + 1
  }
  return 0
}

/-- Input bundle for `stRelocateUEdgesSpec`. -/
structure StRelocIn where
  cap : ℕ
  n : ℕ
  B : ℕ
  tu : ℕ
  u : ℕ
  topList : List ℕ
  heightList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  HOf : ℕ → FinGraph

noncomputable def stRelocateUEdgesSpec (ws : ℕ) : Spec StRelocIn where
  pre := fun d args =>
    ⨆ (pTop : ℕ) (pHeight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      ⌜args = [pTop, pHeight, pBagLen, pBag, pEdges, d.B, d.tu, d.u] ∧
        1 ≤ d.B ∧ d.u < d.n ∧ d.tu < d.cap ∧
        d.topList.length = d.n ∧ d.heightList.length = d.cap ∧ d.blList.length = d.cap ∧
        d.bagFlat.length = d.cap * d.B ∧ d.edgesFlat.length = d.cap * (d.B * d.B) ∧
        d.topList.getD d.u 0 < d.cap ∧
        (∀ x, (d.HOf x).IsCanonical) ∧
        (d.HOf d.tu).verts.card ≤ d.B ∧ d.u ∈ (d.HOf d.tu).verts ∧
        d.blList.getD d.tu 0 = (d.HOf d.tu).verts.card ∧
        flatRow d.bagFlat d.B d.tu = encodeBagRow d.B (d.HOf d.tu).verts ∧
        flatRow d.edgesFlat (d.B * d.B) d.tu = encodeClAdj d.B (d.HOf d.tu) ∧
        (∀ w ∈ (d.HOf d.tu).verts, (d.HOf d.tu).toSimpleGraph.Adj d.u w →
          w < d.n ∧
          let tw := d.topList.getD w 0
          tw < d.cap ∧
          (tw ≠ d.tu →
            (d.HOf tw).verts.card ≤ d.B ∧
            d.u ∈ (d.HOf tw).verts ∧ w ∈ (d.HOf tw).verts ∧
            (tw = d.topList.getD d.u 0 ∨ d.heightList.getD tw 0 < d.heightList.getD (d.topList.getD d.u 0) 0) ∧
            d.blList.getD tw 0 = (d.HOf tw).verts.card ∧
            flatRow d.bagFlat d.B tw = encodeBagRow d.B (d.HOf tw).verts ∧
            flatRow d.edgesFlat (d.B * d.B) tw = encodeClAdj d.B (d.HOf tw))) ∧
        d.cap * (d.B * d.B) + d.n + 64 < 2 ^ ws⌝ *
      Assn.list pTop d.topList * Assn.list pHeight d.heightList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat
  post := fun d args r =>
    ⨆ (pTop : ℕ) (pHeight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      let vs := (d.HOf d.tu).verts.sort (· ≤ ·)
      let res := relocModel d.B d.tu d.u d.topList vs d.HOf d.edgesFlat vs.length
      ⌜args = [pTop, pHeight, pBagLen, pBag, pEdges, d.B, d.tu, d.u] ∧ r = 0⌝ *
      Assn.list pTop d.topList * Assn.list pHeight d.heightList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pEdges res.2

theorem stRelocateUEdges_meets {ws : ℕ} {prog : Program} {f idxOfP relocOneP : ℕ}
    {Kidx Kone : ℕ}
    (hf : prog.procs[f]? = some (stRelocateUEdges idxOfP relocOneP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Kidx * (xs.length + 1)))
    (hone : Meets ws prog relocOneP ((stRelocateOneSpec ws).withCost fun d _ => Kone * (d.B + 1))) :
    Meets ws prog f ((stRelocateUEdgesSpec ws).withCost fun d _ =>
      Kidx * (d.B + 1) + d.B * (Kone * (d.B + 1) + 40) + 64) := by
  sep_enter d with hB1 hu htu htop_l hh_l hbl_l hbag_l hedg_l
    htopu_lt hcan htu_card hu_mem hbl_tu hbag_tu hedg_tu hnbr hws
  sep_words
  wr_set vs := (d.HOf d.tu).verts.sort (· ≤ ·) with hvs_def
  wr_set kB := (d.HOf d.tu).verts.card with hkB_def
  have hvs_len : vs.length = kB := Finset.length_sort _
  have hu_vs : d.u ∈ vs := (Finset.mem_sort _).mpr hu_mem
  wr_set idxU := vs.idxOf d.u with hidxU_def
  have hidxU_lt : idxU < vs.length := List.idxOf_lt_length_iff.mpr hu_vs
  have hB_pos : 0 < d.B := by wr_omega
  have hBB_ge : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
  have hcapB_le : d.cap * d.B ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_left d.cap hBB_ge
  have hBB_le : d.B * d.B ≤ d.cap * (d.B * d.B) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have htuB_lt : d.tu * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right htu hB_pos
  have hpBL_end : pBagLen + d.cap ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBag_end : pBag + d.cap * d.B ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hbag_l]; exact Nat.mul_pos (by wr_omega) hB_pos)); wr_omega
  have hhtw : ∀ j < vs.length, (d.HOf d.tu).toSimpleGraph.Adj d.u (vs.getD j 0) →
      d.topList.getD (vs.getD j 0) 0 < d.cap := fun j hj hadj => by
    have hw_mem : vs.getD j 0 ∈ (d.HOf d.tu).verts := by
      rw [List.getD_eq_getElem _ _ hj]; exact (Finset.mem_sort _).mp (List.getElem_mem hj)
    exact (hnbr _ hw_mem hadj).2.1
  have hbl_tu_get : d.blList[d.tu]'(by wr_omega) = kB := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hbl_tu
  sep_step -- kB := mem[pBagLen + tu]
  have hkB1 : kB_1 = kB := by rw [hkB_1, hbl_tu_get]
  subst hkB1
  sep_step -- pRow := pBag + tu * B
  try subst pRow
  sep_apply (assn_flat_split_row pBag hbag_l htu)
  sep_apply (show Assn.list (pBag + d.tu * d.B) (flatRow d.bagFlat d.B d.tu) =
    Assn.list (pBag + d.tu * d.B) vs *
    Assn.list (pBag + d.tu * d.B + kB) (List.replicate (d.B - kB) 0) from by
    rw [hbag_tu, assn_encodeBagRow_split])
  sep_step from (vs, d.u)
  have hidxU1 : idxU_1 = idxU := hidxU_1
  subst hidxU1
  sep_apply (show Assn.list (pBag + d.tu * d.B) vs *
      Assn.list (pBag + d.tu * d.B + kB) (List.replicate (d.B - kB) 0) =
    Assn.list (pBag + d.tu * d.B) (flatRow d.bagFlat d.B d.tu) from by
    rw [hbag_tu, assn_encodeBagRow_split])
  sep_apply (assn_flat_split_row pBag hbag_l htu).symm
  sep_step -- j := 0
  wr_set stepC := Kone * (d.B + 1) + 40 with hsc_def
  have hinit_cost : (0 : ℤ) ≤
      ((Kidx * (d.B + 1) + d.B * stepC + 64 : ℕ) : ℤ) - 13 -
        ((Kidx * (vs.length + 1) : ℕ) : ℤ) - 10 - 1 -
        (((kB : ℤ) - ((0 : ℕ) : ℤ)) * (stepC : ℤ) + 16) := by
    have h1 : Kidx * (vs.length + 1) ≤ Kidx * (d.B + 1) := Nat.mul_le_mul_left Kidx (by wr_omega)
    have h2 : kB * stepC ≤ d.B * stepC := Nat.mul_le_mul_right stepC htu_card
    push_cast; wr_linarith
  sep_while (fun st : ℕ × ℕ =>
    let j := st.1
    let cur := relocModel d.B d.tu d.u d.topList vs d.HOf d.edgesFlat j
    (⟨[pTop, pHeight, pBagLen, pBag, pEdges, d.B, d.tu, d.u,
       kB, pBag + d.tu * d.B, idxU, j, st.2],
      j ≤ kB,
      (kB - j) * stepC + 16,
      [Assn.list pTop d.topList, Assn.list pHeight d.heightList, Assn.list pBagLen d.blList,
       Assn.list pBag d.bagFlat, Assn.list pEdges cur.2]⟩ : SInv))
    (fun st => kB - st.1)
    from (0, 0) with st
  · rcases st with ⟨j, _⟩
    dsimp only at hinv hcond ⊢
    have hj_lt : j < kB := by wr_omega
    have hj_vs : j < vs.length := by wr_omega
    wr_set cur := relocModel d.B d.tu d.u d.topList vs d.HOf d.edgesFlat j
    have hcur_len : cur.2.length = d.cap * (d.B * d.B) :=
      relocModel_edges_len hedg_l htu hhtw j (by wr_omega)
    have hcur_row_tu : flatRow cur.2 (d.B * d.B) d.tu = encodeClAdj d.B (cur.1 d.tu) :=
      relocModel_flatRow hedg_l htu hhtw j (by wr_omega) d.tu htu hedg_tu
    have hcur_verts : ∀ x, (cur.1 x).verts = (d.HOf x).verts :=
      fun x => relocModel_verts d.B d.tu d.u d.topList vs d.HOf d.edgesFlat j x
    have hcur_can : ∀ x, (cur.1 x).IsCanonical :=
      relocModel_isCanonical hcan (fun i hi hadj hne => by
        have hw_mem : vs.getD i 0 ∈ (d.HOf d.tu).verts := by
          rw [List.getD_eq_getElem _ _ hi]; exact (Finset.mem_sort _).mp (List.getElem_mem hi)
        have h := (hnbr _ hw_mem hadj).2.2 hne
        exact ⟨h.2.1, h.2.2.1⟩) j (by wr_omega)
    have hvs_cur : (cur.1 d.tu).verts.sort (· ≤ ·) = vs := by rw [hcur_verts d.tu]
    have hremZ : (((kB : ℤ) - (j : ℤ)) * (stepC : ℤ)) =
        (((kB : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ)) + (stepC : ℤ) := by
      push_cast; ring
    have hnbr_j : let w := ((cur.1 d.tu).verts.sort (· ≤ ·)).getD j 0
        (cur.1 d.tu).toSimpleGraph.Adj d.u w →
        w < d.n ∧
        let tw := d.topList.getD w 0
        tw < d.cap ∧
        (tw ≠ d.tu →
          (cur.1 tw).IsCanonical ∧ (cur.1 tw).verts.card ≤ d.B ∧
          d.u ∈ (cur.1 tw).verts ∧ w ∈ (cur.1 tw).verts ∧
          (tw = d.topList.getD d.u 0 ∨ d.heightList.getD tw 0 < d.heightList.getD (d.topList.getD d.u 0) 0) ∧
          d.blList.getD tw 0 = (cur.1 tw).verts.card ∧
          flatRow d.bagFlat d.B tw = encodeBagRow d.B (cur.1 tw).verts ∧
          flatRow cur.2 (d.B * d.B) tw = encodeClAdj d.B (cur.1 tw)) := by
      dsimp only
      rw [hvs_cur]
      intro hadj_cur
      have hw_mem : vs.getD j 0 ∈ (d.HOf d.tu).verts := by
        rw [List.getD_eq_getElem _ _ hj_vs]; exact (Finset.mem_sort _).mp (List.getElem_mem hj_vs)
      have hadj0 : (d.HOf d.tu).toSimpleGraph.Adj d.u (vs.getD j 0) :=
        ⟨hadj_cur.1, (hcur_verts d.tu) ▸ hadj_cur.2.1, (hcur_verts d.tu) ▸ hadj_cur.2.2.1,
         relocModel_tu_edges_sub d.B d.tu d.u d.topList vs d.HOf d.edgesFlat j hadj_cur.2.2.2⟩
      have h0 := hnbr _ hw_mem hadj0
      refine ⟨h0.1, h0.2.1, fun hne => ?_⟩
      have htw := h0.2.2 hne
      refine ⟨hcur_can _, by rw [hcur_verts]; exact htw.1, by rw [hcur_verts]; exact htw.2.1,
        by rw [hcur_verts]; exact htw.2.2.1, htw.2.2.2.1, by rw [hcur_verts]; exact htw.2.2.2.2.1,
        by rw [hcur_verts]; exact htw.2.2.2.2.2.1,
        relocModel_flatRow hedg_l htu hhtw j (by wr_omega) _ h0.2.1 htw.2.2.2.2.2.2⟩
    wr_set dOne : StRelocOneIn :=
      ⟨d.cap, d.n, d.B, d.tu, d.u, j, d.topList, d.heightList, d.blList, d.bagFlat, cur.2, cur.1⟩
    have hdOne_idxU : ((dOne.HOf dOne.tu).verts.sort (· ≤ ·)).idxOf dOne.u = idxU := by
      dsimp only [dOne]; rw [hvs_cur]
    have hdOne_j : dOne.j < (dOne.HOf dOne.tu).verts.card := by
      dsimp only [dOne]; rw [hcur_verts]; exact hj_lt
    have hdOne_card : (dOne.HOf dOne.tu).verts.card ≤ dOne.B := by
      dsimp only [dOne]; rw [hcur_verts]; exact htu_card
    have hdOne_u : dOne.u ∈ (dOne.HOf dOne.tu).verts := by
      dsimp only [dOne]; rw [hcur_verts]; exact hu_mem
    have hdOne_bag : flatRow dOne.bagFlat dOne.B dOne.tu = encodeBagRow dOne.B (dOne.HOf dOne.tu).verts := by
      dsimp only [dOne]; rw [hcur_verts]; exact hbag_tu
    have hdOne_can : (dOne.HOf dOne.tu).IsCanonical := hcur_can d.tu
    have hstep_cost : (0 : ℤ) ≤ ((kB : ℤ) - (j : ℤ)) * (stepC : ℤ) + 16 - 4 -
        ((Kone * (dOne.B + 1) : ℕ) : ℤ) - 16 -
        (((kB : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 16) := by
      dsimp only [dOne]; rw [hremZ, hsc_def]; push_cast; wr_omega
    sep_step from dOne
    sep_apply (show Assn.list pEdges (relocStep d.B d.tu d.u d.topList ((cur.1 d.tu).verts.sort (· ≤ ·))
        (cur.1, cur.2) j).2 =
      Assn.list pEdges (relocModel d.B d.tu d.u d.topList vs d.HOf d.edgesFlat (j + 1)).2 from by
      rw [hvs_cur]; rfl)
    sep_step -- j := j + 1
  · rcases st with ⟨j, _⟩
    dsimp only at hinv hcond ⊢
    have hj_eq : j = kB := by wr_omega
    subst j
    sep_apply (show Assn.list pEdges (relocModel d.B d.tu d.u d.topList vs d.HOf d.edgesFlat kB).2 =
      Assn.list pEdges (relocModel d.B d.tu d.u d.topList vs d.HOf d.edgesFlat vs.length).2 from by
      rw [hvs_len])
    sep_step -- return 0

theorem stRelocateUEdges_meetsO (Kidx Kpl : ℕ) :
    ∃ Krel : ℕ, ∀ {ws : ℕ} {prog : Program} {f idxOfP relocOneP placeEdgeP : ℕ},
      prog.procs[f]? = some (stRelocateUEdges idxOfP relocOneP) →
      prog.procs[relocOneP]? = some (stRelocateOne placeEdgeP) →
      Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Kidx * (xs.length + 1)) →
      Meets ws prog placeEdgeP ((tdPlaceEdgeHSpec ws).withCost fun d _ => Kpl * (d.B + 1)) →
      Meets ws prog f ((stRelocateUEdgesSpec ws).withCost fun d _ => Krel * (d.B * d.B + 1)) := by
  refine ⟨2 * Kidx + 2 * (Kpl + 96) + 256, ?_⟩
  intro ws prog f idxOfP relocOneP placeEdgeP hf h1 hidx' hpl'
  have hone : Meets ws prog relocOneP
      ((stRelocateOneSpec ws).withCost fun d _ => (Kpl + 96) * (d.B + 1)) :=
    (stRelocateOne_meets h1 hpl').withCost_mono fun d _ => by
      have : 96 ≤ 96 * (d.B + 1) := by wr_omega
      wr_nlinarith
  refine (stRelocateUEdges_meets hf hidx' hone).withCost_mono fun d _ => ?_
  have hB1 : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
  have h1' : Kidx * (d.B + 1) ≤ Kidx * (d.B * d.B + 1) := Nat.mul_le_mul_left Kidx (by wr_omega)
  have h2' : d.B * ((Kpl + 96) * (d.B + 1) + 40) ≤ (2 * (Kpl + 96) + 40) * (d.B * d.B + 1) := by
    have : d.B * (d.B + 1) = d.B * d.B + d.B := by ring
    wr_nlinarith
  wr_nlinarith

end RelocateUEdges

/-! ## Section 2: Pure Strengthened `AnnotatedTD` & Invariance Outside `W` -/

section StrengthenAnnTD

/-- The `RootedTD` `addVertexOnPrefix D W u` (where `W = pathToRoot tu ∪ pathToRoot tv`) is a
valid `RootedTD` of `s.addEdge hu hv huv`. -/
theorem addVertexOnPrefix_isRootedTD_addEdge {numColors m : ℕ} {s : ColoredGraph numColors}
    {D : RootedTD (Fin m)} (hD : D.IsRootedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) (huv : u ≠ v) :
    let tu := D.topNode hD (Finset.mem_range.mpr hu)
    let tv := D.topNode hD (Finset.mem_range.mpr hv)
    let W := pathToRoot D.tree tu ∪ pathToRoot D.tree tv
    (addVertexOnPrefix D W u).IsRootedTD (s.addEdge hu hv huv).adj (Finset.range s.n) := by
  intro tu tv W
  wr_set D₁ := addVertexOnPrefix D W u
  have hu_r : u ∈ Finset.range s.n := Finset.mem_range.mpr hu
  have hv_r : v ∈ Finset.range s.n := Finset.mem_range.mpr hv
  have htu_W : tu ∈ W := Finset.mem_union_left _ ((mem_pathToRoot_reloc D.tree).mpr (D.tree.ancestor_refl _))
  have htv_W : tv ∈ W := Finset.mem_union_right _ ((mem_pathToRoot_reloc D.tree).mpr (D.tree.ancestor_refl _))
  have hW_pref : D.tree.IsPrefix W := by
    intro x hx p hp
    simp only [W, Finset.mem_union, mem_pathToRoot_reloc] at hx ⊢
    rcases hx with h1 | h2
    · exact Or.inl (D.tree.ancestor_trans (D.tree.ancestor_of_parent hp) h1)
    · exact Or.inr (D.tree.ancestor_trans (D.tree.ancestor_of_parent hp) h2)
  have hroot_W : D.tree.root ∈ W := D.tree.root_mem_of_isPrefix_nonempty hW_pref ⟨tu, htu_W⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x hx
    dsimp only [D₁, addVertexOnPrefix] at hx
    split_ifs at hx
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu_r
      · exact hD.1 t hx'
    · exact hD.1 t hx
  · intro x hx
    obtain ⟨t, ht⟩ := hD.2.1 x hx
    refine ⟨t, ?_⟩
    dsimp only [D₁, addVertexOnPrefix]; split_ifs
    · exact Finset.mem_insert_of_mem ht
    · exact ht
  · intro a ha b hb hadj
    rcases Finset.mem_insert.mp hadj.2 with heq | he_old
    · refine ⟨tv, ?_, ?_⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [D₁, addVertexOnPrefix, htv_W]
        · simp only [D₁, addVertexOnPrefix, htv_W, ↓reduceIte]
          exact Finset.mem_insert_of_mem (D.topNode_mem_bag hD hv_r)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [D₁, addVertexOnPrefix, htv_W, ↓reduceIte]
          exact Finset.mem_insert_of_mem (D.topNode_mem_bag hD hv_r)
        · simp [D₁, addVertexOnPrefix, htv_W]
    · obtain ⟨t, hat, hbt⟩ := hD.2.2.1 a ha b hb ⟨hadj.1, he_old⟩
      refine ⟨t, ?_, ?_⟩
      · dsimp only [D₁, addVertexOnPrefix]; split_ifs
        · exact Finset.mem_insert_of_mem hat
        · exact hat
      · dsimp only [D₁, addVertexOnPrefix]; split_ifs
        · exact Finset.mem_insert_of_mem hbt
        · exact hbt
  · intro x hx
    by_cases hxu : x = u
    · subst hxu
      have htu_mem : x ∈ D₁.bag tu := by simp [D₁, addVertexOnPrefix, htu_W]
      have hroot_mem : x ∈ D₁.bag D.tree.root := by simp [D₁, addVertexOnPrefix, hroot_W]
      have hreach_root_W : ∀ t : {t : Fin m // x ∈ D₁.bag t}, t.1 ∈ W →
          (D₁.tree.toSimpleGraph.induce {t : Fin m | x ∈ D₁.bag t}).Reachable t ⟨D.tree.root, hroot_mem⟩ := by
        rintro ⟨t, ht⟩ htW
        suffices hwalk : ∀ d : ℕ, ∀ y : Fin m, D.tree.depth y = d → y ∈ W → (hy : x ∈ D₁.bag y) →
            (D₁.tree.toSimpleGraph.induce {t : Fin m | x ∈ D₁.bag t}).Reachable ⟨y, hy⟩
              ⟨D.tree.root, hroot_mem⟩ from hwalk (D.tree.depth t) t rfl htW ht
        intro d; induction d with
        | zero =>
          intro y hdy _ hy
          have hyr := (D.tree.depth_eq_zero_iff).mp hdy
          subst hyr; exact SimpleGraph.Reachable.refl _
        | succ d ihd =>
          intro y hdy hyW hy
          cases hp : D.tree.parent y with
          | none => rw [D.tree.parent_eq_none_iff.mp hp, D.tree.depth_root] at hdy; wr_omega
          | some p =>
            have hpW : p ∈ W := hW_pref y hyW p hp
            have hp_mem : x ∈ D₁.bag p := by simp [D₁, addVertexOnPrefix, hpW]
            have hadj : (D₁.tree.toSimpleGraph.induce {t : Fin m | x ∈ D₁.bag t}).Adj ⟨y, hy⟩ ⟨p, hp_mem⟩ :=
              Or.inl hp
            have hdp := D.tree.depth_eq_succ_of_parent hp
            exact hadj.reachable.trans (ihd p (by wr_omega) hpW hp_mem)
      have hreach_tu : ∀ t : {t : Fin m // x ∈ D₁.bag t},
          (D₁.tree.toSimpleGraph.induce {t : Fin m | x ∈ D₁.bag t}).Reachable t ⟨tu, htu_mem⟩ := by
        rintro ⟨t, ht⟩
        by_cases htW : t ∈ W
        · exact (hreach_root_W ⟨t, ht⟩ htW).trans (hreach_root_W ⟨tu, htu_mem⟩ htu_W).symm
        · have ht_old : x ∈ D.bag t := by simpa [D₁, addVertexOnPrefix, htW] using ht
          have hconn_old := hD.2.2.2 x hu_r
          obtain ⟨p⟩ := hconn_old.preconnected ⟨t, ht_old⟩ ⟨tu, D.topNode_mem_bag hD hu_r⟩
          have hsub_bag : ∀ y, x ∈ D.bag y → x ∈ D₁.bag y := fun y hy => by
            dsimp only [D₁, addVertexOnPrefix]; split_ifs
            · exact Finset.mem_insert_of_mem hy
            · exact hy
          let f : (D.tree.toSimpleGraph.induce {t : Fin m | x ∈ D.bag t}) →g
              (D₁.tree.toSimpleGraph.induce {t : Fin m | x ∈ D₁.bag t}) :=
            ⟨fun a => ⟨a.1, hsub_bag a.1 a.2⟩, fun h => h⟩
          exact ⟨p.map f⟩
      exact { preconnected := fun a b => (hreach_tu a).trans (hreach_tu b).symm,
              nonempty := ⟨⟨tu, htu_mem⟩⟩ }
    · have hset_eq : {t : Fin m | x ∈ D₁.bag t} = {t : Fin m | x ∈ D.bag t} := by
        ext t; simp only [Set.mem_ofPred_eq, D₁, addVertexOnPrefix]
        split_ifs
        · simp [hxu]
        · rfl
      rw [hset_eq]; exact hD.2.2.2 x hx

/-- Strengthened `AnnotatedTD (Fin m)` after inserting `u` along `W = pathToRoot tu ∪ pathToRoot tv`,
relocating `u`-incident edges from `tu`, and adding edge `s(u, v)` at `tv`. -/
noncomputable def strengthenAnnTD {numColors m : ℕ} {s : ColoredGraph numColors}
    (D : AnnotatedTD (Fin m)) (hD : D.IsAnnotatedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) : AnnotatedTD (Fin m) :=
  let tu := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hu)
  let tv := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hv)
  let W := pathToRoot D.tree tu ∪ pathToRoot D.tree tv
  let D₁ := addVertexOnPrefix D.toRootedTD W u
  let relocEdges : Fin m → Finset (Sym2 ℕ) := fun x =>
    if x = tu then
      (D.edges tu).filter (fun e => ¬ ∃ w ∈ D.bag tu, ∃ hw : w < s.n,
        D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw) ≠ tu ∧ e = s(u, w))
    else
      D.edges x ∪ (D.edges tu).filter (fun e => ∃ w ∈ D.bag tu, ∃ hw : w < s.n,
        D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw) = x ∧ e = s(u, w))
  { toRootedTD := D₁
    edges := fun x => if x = tv then insert s(u, v) (relocEdges x) else relocEdges x }

/-- `strengthenAnnTD D hD hu hv` is a valid `AnnotatedTD` of `s.addEdge hu hv huv`. -/
theorem strengthenAnnTD_isAnnotatedTD {numColors m : ℕ} {s : ColoredGraph numColors}
    (D : AnnotatedTD (Fin m)) (hD : D.IsAnnotatedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) (huv : u ≠ v) :
    (strengthenAnnTD D hD hu hv).IsAnnotatedTD (s.addEdge hu hv huv).adj (Finset.range s.n) := by
  wr_set tu := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hu)
  wr_set tv := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hv)
  wr_set W := pathToRoot D.tree tu ∪ pathToRoot D.tree tv
  wr_set s' := s.addEdge hu hv huv
  have hD₁ : (addVertexOnPrefix D.toRootedTD W u).IsRootedTD s'.adj (Finset.range s.n) :=
    addVertexOnPrefix_isRootedTD_addEdge hD.1 hu hv huv
  have htop_u : (addVertexOnPrefix D.toRootedTD W u).topNode hD₁ (Finset.mem_range.mpr hu) = D.tree.root := by
    have hroot_W : D.tree.root ∈ W := Finset.mem_union_left _ ((mem_pathToRoot_reloc D.tree).mpr (D.tree.root_ancestor _))
    have hu_root : u ∈ (addVertexOnPrefix D.toRootedTD W u).bag D.tree.root := by
      simp [addVertexOnPrefix, hroot_W]
    exact D.tree.ancestor_antisymm
      ((addVertexOnPrefix D.toRootedTD W u).topNode_ancestor_of_mem_bag hD₁ _ hu_root)
      (D.tree.root_ancestor _)
  have htop_ne : ∀ w (hw : w < s.n), w ≠ u →
      (addVertexOnPrefix D.toRootedTD W u).topNode hD₁ (Finset.mem_range.mpr hw) =
      D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw) := by
    intro w hw hwu
    have hbag_iff : ∀ t, w ∈ (addVertexOnPrefix D.toRootedTD W u).bag t ↔ w ∈ D.bag t := fun t => by
      dsimp only [addVertexOnPrefix]; split_ifs <;> simp [hwu]
    exact D.tree.ancestor_antisymm
      ((addVertexOnPrefix D.toRootedTD W u).topNode_ancestor_of_mem_bag hD₁ _
        ((hbag_iff _).mpr (D.toRootedTD.topNode_mem_bag hD.1 _)))
      (D.toRootedTD.topNode_ancestor_of_mem_bag hD.1 _
        ((hbag_iff _).mp ((addVertexOnPrefix D.toRootedTD W u).topNode_mem_bag hD₁ _)))
  have htopEdge_u : ∀ w (hw : w < s.n), w ≠ u →
      (addVertexOnPrefix D.toRootedTD W u).topEdgeNode hD₁
        (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hw) =
      D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw) := by
    intro w hw hwu
    unfold RootedTD.topEdgeNode
    simp only [htop_u, htop_ne w hw hwu]
    have h0 : (addVertexOnPrefix D.toRootedTD W u).tree.depth D.tree.root ≤
        (addVertexOnPrefix D.toRootedTD W u).tree.depth (D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw)) := by
      change D.tree.depth D.tree.root ≤ _; rw [D.tree.depth_root]; exact Nat.zero_le _
    simp [h0]
  have htopEdge_u_symm : ∀ w (hw : w < s.n), w ≠ u →
      (addVertexOnPrefix D.toRootedTD W u).topEdgeNode hD₁
        (Finset.mem_range.mpr hw) (Finset.mem_range.mpr hu) =
      D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw) := by
    intro w hw hwu
    unfold RootedTD.topEdgeNode
    simp only [htop_u, htop_ne w hw hwu]
    split_ifs with hle
    · change D.tree.depth (D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw)) ≤ D.tree.depth D.tree.root at hle
      exact D.tree.eq_of_ancestor_of_depth_eq
        (D.tree.root_ancestor (D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw)))
        (by rw [D.tree.depth_root] at hle ⊢; wr_omega)
    · rfl
  have htopEdge_ne : ∀ a (ha : a < s.n) b (hb : b < s.n), a ≠ u → b ≠ u →
      (addVertexOnPrefix D.toRootedTD W u).topEdgeNode hD₁
        (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) =
      D.toRootedTD.topEdgeNode hD.1 (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) := by
    intro a ha b hb hau hbu
    unfold RootedTD.topEdgeNode
    simp only [htop_ne a ha hau, htop_ne b hb hbu]
    rfl
  refine ⟨hD₁, fun x e => ?_⟩
  have hmem_iff : ∀ a (ha : a < s.n) b (hb : b < s.n), s.adj.Adj a b →
      D.toRootedTD.topEdgeNode hD.1 (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) = tu →
      a ∈ D.bag tu ∧ b ∈ D.bag tu := fun a ha b hb hadj ht => by
    have hsp := (D.toRootedTD.topEdgeNode_spec hD.1 (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) hadj).1
    rwa [ht] at hsp
  constructor
  · intro he
    unfold strengthenAnnTD at he; dsimp only at he
    have handle_reloc : ∀ hr : e ∈ (if x = tu then
        (D.edges tu).filter (fun e => ¬ ∃ w ∈ D.bag tu, ∃ hw : w < s.n,
          D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw) ≠ tu ∧ e = s(u, w))
      else
        D.edges x ∪ (D.edges tu).filter (fun e => ∃ w ∈ D.bag tu, ∃ hw : w < s.n,
          D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw) = x ∧ e = s(u, w))),
        ∃ a ∈ Finset.range s.n, ∃ b ∈ Finset.range s.n,
        ∃ (ha : a ∈ Finset.range s.n) (hb : b ∈ Finset.range s.n),
          s'.adj.Adj a b ∧ e = s(a, b) ∧
          (addVertexOnPrefix D.toRootedTD W u).topEdgeNode hD₁ ha hb = x := by
      intro hr
      by_cases hxtu : x = tu
      · subst hxtu
        simp only [↓reduceIte, Finset.mem_filter] at hr
        obtain ⟨a, ha_r, b, hb_r, ha, hb, hadj, heq, htop⟩ := (hD.2 tu e).mp hr.1
        have ha' : a < s.n := Finset.mem_range.mp ha
        have hb' : b < s.n := Finset.mem_range.mp hb
        refine ⟨a, ha_r, b, hb_r, ha, hb, ⟨hadj.1, Finset.mem_insert_of_mem hadj.2⟩, heq, ?_⟩
        by_cases hau : a = u
        · subst hau
          rw [htopEdge_u b hb' hadj.1.symm]
          by_contra hne
          exact hr.2 ⟨b, (hmem_iff a ha' b hb' hadj htop).2, hb', hne, heq⟩
        · by_cases hbu : b = u
          · subst hbu
            rw [htopEdge_u_symm a ha' hau]
            by_contra hne
            exact hr.2 ⟨a, (hmem_iff a ha' b hb' hadj htop).1, ha', hne, heq.trans Sym2.eq_swap⟩
          · rw [htopEdge_ne a ha' b hb' hau hbu, htop]
      · simp only [hxtu, ↓reduceIte, Finset.mem_union, Finset.mem_filter] at hr
        rcases hr with hx_old | ⟨htu_old, w, _, hw, htw_eq, heq⟩
        · obtain ⟨a, ha_r, b, hb_r, ha, hb, hadj, heq, htop⟩ := (hD.2 x e).mp hx_old
          have ha' : a < s.n := Finset.mem_range.mp ha
          have hb' : b < s.n := Finset.mem_range.mp hb
          refine ⟨a, ha_r, b, hb_r, ha, hb, ⟨hadj.1, Finset.mem_insert_of_mem hadj.2⟩, heq, ?_⟩
          by_cases hau : a = u
          · subst hau
            have htop_b : D.toRootedTD.topNode hD.1 hb = x := by
              unfold RootedTD.topEdgeNode at htop
              split_ifs at htop with hle
              · exact htop
              · exact absurd htop.symm hxtu
            rw [htopEdge_u b hb' hadj.1.symm, htop_b]
          · by_cases hbu : b = u
            · subst hbu
              have htop_a : D.toRootedTD.topNode hD.1 ha = x := by
                unfold RootedTD.topEdgeNode at htop
                split_ifs at htop with hle
                · exact absurd htop.symm hxtu
                · exact htop
              rw [htopEdge_u_symm a ha' hau, htop_a]
            · rw [htopEdge_ne a ha' b hb' hau hbu, htop]
        · obtain ⟨a, _, b, _, ha, hb, hadj, heq2, _⟩ := (hD.2 tu e).mp htu_old
          have hne_uw : u ≠ w := by
            intro h; subst h
            rcases Sym2.eq_iff.mp (heq.symm.trans heq2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hadj.1 rfl
          have hadj_uw : s.adj.Adj u w := by
            rcases Sym2.eq_iff.mp (heq.symm.trans heq2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj
            · exact hadj.symm
          refine ⟨u, Finset.mem_range.mpr hu, w, Finset.mem_range.mpr hw,
            Finset.mem_range.mpr hu, Finset.mem_range.mpr hw,
            ⟨hne_uw, Finset.mem_insert_of_mem hadj_uw.2⟩, heq, ?_⟩
          rw [htopEdge_u w hw hne_uw.symm, htw_eq]
    by_cases hxtv : x = tv
    · rw [ite_eq_left hxtv, Finset.mem_insert] at he
      rcases he with rfl | hr
      · subst hxtv
        exact ⟨u, Finset.mem_range.mpr hu, v, Finset.mem_range.mpr hv,
          Finset.mem_range.mpr hu, Finset.mem_range.mpr hv,
          ⟨huv, Finset.mem_insert_self _ _⟩, rfl, htopEdge_u v hv huv.symm⟩
      · exact handle_reloc hr
    · rw [ite_eq_right (fun h => absurd h hxtv)] at he
      exact handle_reloc he
  · rintro ⟨a, _, b, _, ha, hb, hadj', heq, htop'⟩
    have ha' : a < s.n := Finset.mem_range.mp ha
    have hb' : b < s.n := Finset.mem_range.mp hb
    unfold strengthenAnnTD; dsimp only
    rcases Finset.mem_insert.mp hadj'.2 with hnew | hold
    · have htop_tv : x = tv := by
        rcases Sym2.eq_iff.mp hnew with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
        · subst hau; subst hbv
          exact htop'.symm.trans (htopEdge_u b hb' huv.symm)
        · subst hav; subst hbu
          exact htop'.symm.trans (htopEdge_u_symm a ha' huv.symm)
      rw [ite_eq_left htop_tv, Finset.mem_insert]
      left; exact heq.trans hnew
    · have hadj : s.adj.Adj a b := ⟨hadj'.1, hold⟩
      have he_orig : e ∈ D.edges (D.toRootedTD.topEdgeNode hD.1 ha hb) :=
        (hD.2 _ e).mpr ⟨a, ha, b, hb, ha, hb, hadj, heq, rfl⟩
      suffices hrel : e ∈ (if x = tu then
          (D.edges tu).filter (fun e => ¬ ∃ w ∈ D.bag tu, ∃ hw : w < s.n,
            D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw) ≠ tu ∧ e = s(u, w))
        else
          D.edges x ∪ (D.edges tu).filter (fun e => ∃ w ∈ D.bag tu, ∃ hw : w < s.n,
            D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw) = x ∧ e = s(u, w))) by
        by_cases hxtv : x = tv
        · rw [ite_eq_left hxtv]; exact Finset.mem_insert_of_mem hrel
        · rw [ite_eq_right (fun h => absurd h hxtv)]; exact hrel
      by_cases hau : a = u
      · subst hau
        have htop_b : D.toRootedTD.topNode hD.1 hb = x :=
          (htopEdge_u b hb' hadj.1.symm).symm.trans htop'
        by_cases hxtu : x = tu
        · subst hxtu
          have htop_old : D.toRootedTD.topEdgeNode hD.1 ha hb = tu := by
            unfold RootedTD.topEdgeNode; change (if D.tree.depth tu ≤ D.tree.depth _ then _ else tu) = tu
            rw [htop_b]; split_ifs <;> rfl
          simp only [↓reduceIte, Finset.mem_filter]
          refine ⟨htop_old ▸ he_orig, ?_⟩
          rintro ⟨w, _, hw, htw_ne, hew⟩
          rcases Sym2.eq_iff.mp (heq.symm.trans hew) with ⟨_, rfl⟩ | ⟨h1, h2⟩
          · exact htw_ne htop_b
          · exact hadj.1 h2.symm
        · simp only [hxtu, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
          by_cases hle : D.tree.depth tu ≤ D.tree.depth x
          · left
            have htop_old : D.toRootedTD.topEdgeNode hD.1 ha hb = x := by
              unfold RootedTD.topEdgeNode; change (if D.tree.depth tu ≤ D.tree.depth _ then _ else tu) = x
              rw [htop_b]; simp [hle]
            exact htop_old ▸ he_orig
          · right
            have htop_old : D.toRootedTD.topEdgeNode hD.1 ha hb = tu := by
              unfold RootedTD.topEdgeNode; change (if D.tree.depth tu ≤ D.tree.depth _ then _ else tu) = tu
              rw [htop_b]; simp [hle]
            refine ⟨htop_old ▸ he_orig, b, (hmem_iff a ha' b hb' hadj htop_old).2, hb', htop_b, heq⟩
      · by_cases hbu : b = u
        · subst hbu
          have htop_a : D.toRootedTD.topNode hD.1 ha = x :=
            (htopEdge_u_symm a ha' hau).symm.trans htop'
          by_cases hxtu : x = tu
          · subst hxtu
            have htop_old : D.toRootedTD.topEdgeNode hD.1 ha hb = tu := by
              unfold RootedTD.topEdgeNode; change (if D.tree.depth _ ≤ D.tree.depth tu then tu else _) = tu
              rw [htop_a]; split_ifs <;> rfl
            simp only [↓reduceIte, Finset.mem_filter]
            refine ⟨htop_old ▸ he_orig, ?_⟩
            rintro ⟨w, _, hw, htw_ne, hew⟩
            rcases Sym2.eq_iff.mp (heq.symm.trans hew) with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hau h1
            · subst h1; exact htw_ne htop_a
          · simp only [hxtu, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
            by_cases hle : D.tree.depth x ≤ D.tree.depth tu
            · right
              have htop_old : D.toRootedTD.topEdgeNode hD.1 ha hb = tu := by
                unfold RootedTD.topEdgeNode; change (if D.tree.depth _ ≤ D.tree.depth tu then tu else _) = tu
                rw [htop_a]; simp [hle]
              refine ⟨htop_old ▸ he_orig, a, (hmem_iff a ha' b hb' hadj htop_old).1, ha', htop_a,
                heq.trans Sym2.eq_swap⟩
            · left
              have htop_old : D.toRootedTD.topEdgeNode hD.1 ha hb = x := by
                unfold RootedTD.topEdgeNode; change (if D.tree.depth _ ≤ D.tree.depth tu then tu else _) = x
                rw [htop_a]; simp [hle]
              exact htop_old ▸ he_orig
        · have htop_old : D.toRootedTD.topEdgeNode hD.1 ha hb = x :=
            (htopEdge_ne a ha' b hb' hau hbu).symm.trans htop'
          by_cases hxtu : x = tu
          · subst hxtu
            simp only [↓reduceIte, Finset.mem_filter]
            refine ⟨htop_old ▸ he_orig, ?_⟩
            rintro ⟨w, _, _, _, hew⟩
            rcases Sym2.eq_iff.mp (heq.symm.trans hew) with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hau h1
            · exact hbu h2
          · simp only [hxtu, ↓reduceIte, Finset.mem_union]
            left; exact htop_old ▸ he_orig

/-- Outside `W = pathToRoot tu ∪ pathToRoot tv`, `strengthenAnnTD` leaves `bag`, `edges`,
`adhesion`, and `component` completely unchanged. -/
theorem strengthenAnnTD_outside_eq {numColors m : ℕ} {s : ColoredGraph numColors}
    (D : AnnotatedTD (Fin m)) (hD : D.IsAnnotatedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) :
    let tu := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hv)
    let W := pathToRoot D.tree tu ∪ pathToRoot D.tree tv
    let D₁ := strengthenAnnTD D hD hu hv
    ∀ x : Fin m, x ∉ W →
      D₁.bag x = D.bag x ∧ D₁.edges x = D.edges x ∧
      D₁.adhesion x = D.adhesion x ∧ D₁.component x = D.component x := by
  intro tu tv W D₁ x hx
  have htu_W : tu ∈ W := Finset.mem_union_left _ ((mem_pathToRoot_reloc D.tree).mpr (D.tree.ancestor_refl _))
  have htv_W : tv ∈ W := Finset.mem_union_right _ ((mem_pathToRoot_reloc D.tree).mpr (D.tree.ancestor_refl _))
  have hW_pref : D.tree.IsPrefix W := by
    intro y hy p hp
    simp only [W, Finset.mem_union, mem_pathToRoot_reloc] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (D.tree.ancestor_trans (D.tree.ancestor_of_parent hp) h1)
    · exact Or.inr (D.tree.ancestor_trans (D.tree.ancestor_of_parent hp) h2)
  have hne_tu : x ≠ tu := fun h => hx (h ▸ htu_W)
  have hne_tv : x ≠ tv := fun h => hx (h ▸ htv_W)
  have hbag : D₁.bag x = D.bag x := by
    change (if x ∈ W then insert u (D.bag x) else D.bag x) = D.bag x
    exact ite_eq_right (fun h => absurd h hx)
  have hedges : D₁.edges x = D.edges x := by
    dsimp only [D₁, strengthenAnnTD]
    rw [ite_eq_right (fun h => absurd h hne_tv), ite_eq_right (fun h => absurd h hne_tu)]
    have hempty : (D.edges tu).filter (fun e => ∃ w ∈ D.bag tu, ∃ hw : w < s.n,
        D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hw) = x ∧ e = s(u, w)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro e _ ⟨w, hw_bag, hw, htop_w, _⟩
      have hanc : D.tree.Ancestor x tu := by
        rw [← htop_w]; exact D.toRootedTD.topNode_ancestor_of_mem_bag hD.1 (Finset.mem_range.mpr hw) hw_bag
      exact hx (Finset.mem_union_left _ ((mem_pathToRoot_reloc D.tree).mpr hanc))
    rw [hempty, Finset.union_empty]
  have hadh : D₁.adhesion x = D.adhesion x := by
    unfold RootedTD.adhesion
    dsimp only [D₁, strengthenAnnTD, addVertexOnPrefix]
    cases hp : D.tree.parent x with
    | none => rfl
    | some p =>
      by_cases hpW : p ∈ W
      · exact addVertexOnPrefix_adhesion_eq hD.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)
          x ((D.tree.mem_appendices_iff).mpr ⟨hx, p, hpW, hp⟩) p hp
      · change (if x ∈ W then insert u (D.bag x) else D.bag x) ∩
            (if p ∈ W then insert u (D.bag p) else D.bag p) = D.bag x ∩ D.bag p
        rw [ite_eq_right (fun h => absurd h hx), ite_eq_right (fun h => absurd h hpW)]
  have hsub_out : ∀ y ∈ D.tree.subtree x, y ∉ W := fun y hy hyW => by
    have hanc : D.tree.Ancestor x y := (D.tree.mem_subtree_iff).mp hy
    rcases hanc with ⟨d, hd⟩
    induction d generalizing y with
    | zero =>
      have : y = x := Option.some.inj hd
      exact hx (this ▸ hyW)
    | succ d ih =>
      rw [Function.iterate_succ_apply] at hd
      change D.tree.step^[d] (D.tree.parent y) = some x at hd
      cases hp : D.tree.parent y with
      | none =>
        rw [hp] at hd
        have hstep_none : ∀ k : ℕ, D.tree.step^[k] none = none := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
        rw [hstep_none d] at hd; cases hd
      | some p =>
        rw [hp] at hd
        exact ih p ((D.tree.mem_subtree_iff).mpr ⟨d, hd⟩) (hW_pref y hyW p hp) hd
  have hcmp : D₁.component x = D.component x := by
    unfold RootedTD.component RootedTD.bags
    rw [hadh]
    congr 1
    dsimp only [D₁, strengthenAnnTD, addVertexOnPrefix]
    apply Finset.biUnion_congr rfl
    intro y hy
    change (if y ∈ W then insert u (D.bag y) else D.bag y) = D.bag y
    exact ite_eq_right (fun h => absurd h (hsub_out y hy))
  exact ⟨hbag, hedges, hadh, hcmp⟩

/-- For any symmetric `DetTDAutomaton A` and any node `x ∉ W`, `A.run` at `x` on `strengthenAnnTD`
equals `A.run` at `x` on `D`. -/
theorem strengthenAnnTD_run_outside_eq {numColors m ℓ : ℕ} {Q : Type*}
    {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD s.adj (Finset.range s.n)) (hbin : D.tree.IsBinary)
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) (huv : u ≠ v)
    (A : DetTDAutomaton ℓ Q) (hsym : A.IsSymmetric) :
    let tu := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hv)
    let W := pathToRoot D.tree tu ∪ pathToRoot D.tree tv
    let D₁ := strengthenAnnTD D hD hu hv
    let BG : BoundariedGraph :=
      ⟨s.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let BG₁ : BoundariedGraph :=
      ⟨(s.addEdge hu hv huv).adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let hBT : (BoundariedTD.ofAnnotatedTD D).IsBoundariedTD BG := ⟨hD, Finset.empty_subset _, rfl⟩
    let hBT₁ : (BoundariedTD.ofAnnotatedTD D₁).IsBoundariedTD BG₁ :=
      ⟨strengthenAnnTD_isAnnotatedTD D hD hu hv huv, Finset.empty_subset _, rfl⟩
    ∀ x : Fin m, x ∉ W →
      A.run hsym (BoundariedTD.ofAnnotatedTD D₁) hBT₁ hbin x =
      A.run hsym (BoundariedTD.ofAnnotatedTD D) hBT hbin x := by
  intro tu tv W D₁ BG BG₁ hBT hBT₁
  have hW_pref : D.tree.IsPrefix W := by
    intro y hy p hp
    simp only [W, Finset.mem_union, mem_pathToRoot_reloc] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (D.tree.ancestor_trans (D.tree.ancestor_of_parent hp) h1)
    · exact Or.inr (D.tree.ancestor_trans (D.tree.ancestor_of_parent hp) h2)
  have hchild_out : ∀ x y, x ∉ W → D.tree.parent y = some x → y ∉ W := fun x y hx hp hy =>
    hx (hW_pref y hy x hp)
  have hch_lt : ∀ x y : Fin m, D.tree.parent y = some x → D.tree.height y < D.tree.height x := by
    intro x y hp
    have hdy : D.tree.depth y = D.tree.depth x + 1 := D.tree.depth_eq_succ_of_parent hp
    have hanc_xy : D.tree.Ancestor x y := D.tree.ancestor_of_parent hp
    have hle : D.tree.height y + 1 ≤ D.tree.height x := by
      unfold RootedTree.height
      have hsup : (D.tree.subtree y).sup (fun z => D.tree.depth z - D.tree.depth y + 1) + 1 ≤
          (D.tree.subtree x).sup (fun z => D.tree.depth z - D.tree.depth x + 1) := by
        have hne : (D.tree.subtree y).Nonempty := ⟨y, D.tree.self_mem_subtree y⟩
        obtain ⟨z, hz, hzeq⟩ := Finset.exists_mem_eq_sup _ hne (fun z => D.tree.depth z - D.tree.depth y + 1)
        rw [hzeq]
        have hanc_yz : D.tree.Ancestor y z := (D.tree.mem_subtree_iff).mp hz
        have hz_x : z ∈ D.tree.subtree x := (D.tree.mem_subtree_iff).mpr (D.tree.ancestor_trans hanc_xy hanc_yz)
        have hdz : D.tree.depth y ≤ D.tree.depth z := D.tree.depth_le_of_ancestor hanc_yz
        have h1 : D.tree.depth z - D.tree.depth y + 1 + 1 = D.tree.depth z - D.tree.depth x + 1 := by wr_omega
        rw [h1]
        exact Finset.le_sup (f := fun z => D.tree.depth z - D.tree.depth x + 1) hz_x
      exact hsup
    wr_omega
  have hrun := A.run_isRun hsym (BoundariedTD.ofAnnotatedTD D) hBT hbin
  have hrun₁ := A.run_isRun hsym (BoundariedTD.ofAnnotatedTD D₁) hBT₁ hbin
  have hbadh_eq : ∀ y, y ∉ W →
      (BoundariedTD.ofAnnotatedTD D₁).bAdhesion y = (BoundariedTD.ofAnnotatedTD D).bAdhesion y := by
    intro y hy
    have h1 := (strengthenAnnTD_outside_eq D hD hu hv y hy).2.2.1
    unfold BoundariedTD.bAdhesion BoundariedTD.ofAnnotatedTD
    unfold RootedTD.adhesion at h1
    dsimp only [D₁, strengthenAnnTD, addVertexOnPrefix] at h1 ⊢
    cases hp : D.tree.parent y with
    | none => rfl
    | some p => simpa [hp] using h1
  intro x hx
  induction hht : D.tree.height x using Nat.strongRecOn generalizing x with
  | ind d ih =>
    have hout := strengthenAnnTD_outside_eq D hD hu hv x hx
    have hbag_x : (BoundariedTD.ofAnnotatedTD D₁).bag x = (BoundariedTD.ofAnnotatedTD D).bag x := hout.1
    have hedg_x : (BoundariedTD.ofAnnotatedTD D₁).edges x = (BoundariedTD.ofAnnotatedTD D).edges x := hout.2.1
    have hadh_x := hbadh_eq x hx
    rcases D.tree.binary_children_cases hbin x with h0 | ⟨y, h1⟩ | ⟨y, z, hyz, h2⟩
    · rw [hrun₁.1 x h0, hrun.1 x h0]
      congr 1
      have hsub_out : ∀ w ∈ D.tree.subtree x, w ∉ W := fun w hw hwW => by
        have hanc : D.tree.Ancestor x w := (D.tree.mem_subtree_iff).mp hw
        rcases hanc with ⟨k, hk⟩
        induction k generalizing w with
        | zero => exact hx (Option.some.inj hk ▸ hwW)
        | succ k ihk =>
          rw [Function.iterate_succ_apply] at hk
          change D.tree.step^[k] (D.tree.parent w) = some x at hk
          cases hp : D.tree.parent w with
          | none =>
            rw [hp] at hk
            have hsn : ∀ j : ℕ, D.tree.step^[j] none = none := by
              intro j; induction j with | zero => rfl | succ j ihj => rw [Function.iterate_succ_apply]; exact ihj
            rw [hsn k] at hk; cases hk
          | some p =>
            rw [hp] at hk
            exact ihk p ((D.tree.mem_subtree_iff).mpr ⟨k, hk⟩) (hW_pref w hwW p hp) hk
      unfold BoundariedTD.inducedBG
      simp only [BoundariedGraph.mk.injEq]
      refine ⟨?_, ?_, hadh_x⟩
      · ext a b
        constructor
        · rintro ⟨hne, w, hw, he⟩
          have hw' : w ∈ D.tree.subtree x := hw
          exact ⟨hne, w, hw', (strengthenAnnTD_outside_eq D hD hu hv w (hsub_out w hw')).2.1 ▸ he⟩
        · rintro ⟨hne, w, hw, he⟩
          have hw' : w ∈ D.tree.subtree x := hw
          exact ⟨hne, w, hw', ((strengthenAnnTD_outside_eq D hD hu hv w (hsub_out w hw')).2.1).symm ▸ he⟩
      · unfold RootedTD.bags
        apply Finset.biUnion_congr rfl
        intro w hw
        exact (strengthenAnnTD_outside_eq D hD hu hv w (hsub_out w hw)).1
    · have hpy : D.tree.parent y = some x :=
        (D.tree.mem_children_iff).mp (h1 ▸ Finset.mem_singleton_self y)
      have hy_out : y ∉ W := hchild_out x y hx hpy
      have hhy : D.tree.height y < d := by have := hch_lt x y hpy; wr_omega
      have hiy := ih _ hhy y hy_out rfl
      rw [hrun₁.2.1 x y h1, hrun.2.1 x y h1, hbag_x, hadh_x, hedg_x, hbadh_eq y hy_out, hiy]
    · have hpy : D.tree.parent y = some x :=
        (D.tree.mem_children_iff).mp (h2 ▸ Finset.mem_insert_self y {z})
      have hpz : D.tree.parent z = some x :=
        (D.tree.mem_children_iff).mp (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
      have hy_out : y ∉ W := hchild_out x y hx hpy
      have hz_out : z ∉ W := hchild_out x z hx hpz
      have hhy : D.tree.height y < d := by have := hch_lt x y hpy; wr_omega
      have hhz : D.tree.height z < d := by have := hch_lt x z hpz; wr_omega
      have hiy := ih _ hhy y hy_out rfl
      have hiz := ih _ hhz z hz_out rfl
      rcases hrun₁.2.2 x y z hyz h2 with h1' | h1' <;>
      rcases hrun.2.2 x y z hyz h2 with h0' | h0'
      · rw [h1', h0', hbag_x, hadh_x, hedg_x, hbadh_eq y hy_out, hbadh_eq z hz_out, hiy, hiz]
      · rw [h1', h0', hbag_x, hadh_x, hedg_x, hbadh_eq y hy_out, hbadh_eq z hz_out, hiy, hiz, hsym]
      · rw [h1', h0', hbag_x, hadh_x, hedg_x, hbadh_eq y hy_out, hbadh_eq z hz_out, hiy, hiz, hsym]
      · rw [h1', h0', hbag_x, hadh_x, hedg_x, hbadh_eq y hy_out, hbadh_eq z hz_out, hiy, hiz]

end StrengthenAnnTD

end MinorDecomp.Dyn
