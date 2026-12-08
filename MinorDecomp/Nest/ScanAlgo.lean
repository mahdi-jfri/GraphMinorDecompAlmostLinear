module

public import MinorDecomp.Nest.Claim10A
public import MinorDecomp.Nest.Lemma103
public import MinorDecomp.Wram.Induced
public import WordRAM.Std.Bfs
import MinorDecomp.Wram.FastArithHook

/-!
# Incidence-list scan procedures for Claim 10.A, Lemma 10.3, and the restricted graph

This file implements and verifies the deterministic linear-time word-RAM scan procedures for:
* **Claim 10.A** ("Trace a cycle through non-vortex cells", Section 10):
  1. `traceSideScan`: given a closed map `M` by its involution tables `t0, t1, t2` (`F` flags), a
     cycle-edge mark array `onC` (`onC[z] ≠ 0 ↔ M.OnCycle Γ z`), and `outerFlag < F`, runs a
     bounded-degree BFS on `M.faceStepOff (M.OnCycle Γ)` to classify every flag to the outer side
     (`1`, `M.SameFaceSide Γ outerFlag z`) or disk side (`0`) in `O(F + 1)` time.
  2. `markCellEdges` / `extractInnerEdges`: given cell-edge CSR arrays `(cOff, cEdg)`, each cell's
     representative face flag `cFace`, and the `side` array, marks the `0/1` edge mask of the inner
     subgraph `I(Γ)` (cells with `side[cFace[i]] = 0`) in `O(m + numCells + totalCellEdges + 1)`
     time.
* **Lemma 10.3** ("Read cycles and path pairs", Section 10):
  3. `ringContactScan`: using a reusable zero-initialized vertex mark array of length `n`, scans a
     cycle `C.verts` and a radial path `P.verts`, computes the first and last contact indices
     `(first, last)` of `P` on `C` (exact contact interval `[a₀, a₁]` when `P` is orthogonal to
     `C`), and restores the mark array to all zeros, in `O(|C.verts| + |P.verts| + 1)` time.
* **Restricted graph construction** (`par:surface-crop`, Section 10):
  4. `buildCropGraph`: given a valid graph `G.encode`, an initial `0/1` edge mask `eMask`
     (for `I_{c-2}`), concatenated radial path edge lists `rayEdges`, and a deleted-vertex mask
     `delV` (for `S.sites \ X`), constructs `J = (I_{c-2} ∪ ⋃ P_i) \ (S.sites \ X)` in
     `Graph.encode` format (preserving vertex IDs `0, …, G.n - 1` so `X` needs no renumbering, with
     deleted vertices isolated) together with the back-map `origE` from new edge IDs to original
     edge IDs of `G`, in `O(G.m + rayEdges.length + 1)` time.

All procedures are collected in one deterministic linkable module `nestScanMod` (independent of all
parameters, with direct `2 ^ w` preconditions and no parameter-dependent word-size constants).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## 1. Claim 10.A: Face-side classification BFS (`traceSideScan`) -/

/-- Pure one-neighbor relaxation for the `0/1` face-side BFS on `F` flags. -/
def relaxFlag (vis Qs : List ℕ) (v : ℕ) : List ℕ × List ℕ :=
  if vis.getD v 0 = 0 then (vis.set v 1, Qs ++ [v]) else (vis, Qs)

/-- Pure one-vertex expansion in `traceSideScan`: relax `t0[u]`, `t1[u]`, and (if `onC[u] = 0`)
`t2[u]`. -/
def expandFlag (t0 t1 t2 onC : List ℕ) (st : List ℕ × List ℕ) (u : ℕ) : List ℕ × List ℕ :=
  let st1 := relaxFlag st.1 st.2 (t0.getD u 0)
  let st2 := relaxFlag st1.1 st1.2 (t1.getD u 0)
  if onC.getD u 0 = 0 then relaxFlag st2.1 st2.2 (t2.getD u 0) else st2

/-- Neighbors of flag `u` under `faceStepOff`: `[t0[u], t1[u]]` plus `t2[u]` when `onC[u] = 0`. -/
def flagNbrs (t0 t1 t2 onC : List ℕ) (u : ℕ) : List ℕ :=
  if onC.getD u 0 = 0 then [t0.getD u 0, t1.getD u 0, t2.getD u 0]
  else [t0.getD u 0, t1.getD u 0]

/-- Well-formedness of the `0/1` visited array `vis` and BFS queue `Qs` on `F` flags. -/
structure FlagGood (F : ℕ) (vis Qs : List ℕ) : Prop where
  length : vis.length = F
  nodup : Qs.Nodup
  lt : ∀ x ∈ Qs, x < F
  mem_iff : ∀ v < F, v ∈ Qs ↔ vis.getD v 0 ≠ 0
  bin : ∀ v < F, vis.getD v 0 = 0 ∨ vis.getD v 0 = 1

/-- BFS loop invariant for `traceSideScan` after `hd` flags have been expanded. -/
structure SideBfsInv (F : ℕ) (t0 t1 t2 onC : List ℕ) (s hd : ℕ) (Qs vis : List ℕ) : Prop where
  good : FlagGood F vis Qs
  src : s ∈ Qs
  hd_le : hd ≤ Qs.length
  reach : ∀ v ∈ Qs, Relation.ReflTransGen (fun a b => b ∈ flagNbrs t0 t1 t2 onC a) s v
  closed : ∀ u ∈ Qs.take hd, ∀ v ∈ flagNbrs t0 t1 t2 onC u, v ∈ Qs

/-- Specification predicate for the output `side` array of `traceSideScan`. -/
def IsFaceSideArray (F : ℕ) (t0 t1 t2 onC : List ℕ) (s : ℕ) (side : List ℕ) : Prop :=
  side.length = F ∧
  (∀ v < F, side.getD v 0 = 0 ∨ side.getD v 0 = 1) ∧
  (∀ v < F, side.getD v 0 = 1 ↔
    Relation.ReflTransGen (fun a b => b ∈ flagNbrs t0 t1 t2 onC a) s v)

theorem FlagGood.length_le {F : ℕ} {vis Qs : List ℕ} (hg : FlagGood F vis Qs) : Qs.length ≤ F :=
  length_le_of_nodup hg.nodup hg.lt

theorem FlagGood.length_lt {F : ℕ} {vis Qs : List ℕ} (hg : FlagGood F vis Qs) {v : ℕ}
    (hv : v < F) (h0 : vis.getD v 0 = 0) : Qs.length < F := by
  have hnot : v ∉ Qs := fun h => (hg.mem_iff v hv).1 h h0
  have := length_le_of_nodup (List.nodup_cons.2 ⟨hnot, hg.nodup⟩)
    (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exacts [hv, hg.lt x hx])
  simpa using this

theorem FlagGood.relax {F : ℕ} {vis Qs : List ℕ} (hg : FlagGood F vis Qs) {v : ℕ} (hv : v < F) :
    FlagGood F (relaxFlag vis Qs v).1 (relaxFlag vis Qs v).2 ∧
    (∃ new, (relaxFlag vis Qs v).2 = Qs ++ new ∧ (∀ x ∈ new, x = v ∧ x ∉ Qs) ∧
      v ∈ (relaxFlag vis Qs v).2) := by
  unfold relaxFlag
  split_ifs with h0
  · have hnot : v ∉ Qs := fun h => (hg.mem_iff v hv).1 h h0
    have hvL : v < vis.length := hg.length ▸ hv
    refine ⟨⟨by simp [hg.length], List.nodup_append.2 ⟨hg.nodup, List.nodup_singleton v, ?_⟩,
      ?_, ?_, ?_⟩, ⟨[v], rfl, fun x hx => by simp at hx; exact ⟨hx, hx ▸ hnot⟩, by simp⟩⟩
    · intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb; exact fun h => hnot (h ▸ ha)
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hg.lt x hx
      · simp at hx; wr_omega
    · intro x hx
      by_cases hxv : x = v
      · subst hxv; rw [getD_set_self hvL]; simp
      · rw [getD_set_ne hxv, List.mem_append, List.mem_singleton, hg.mem_iff x hx]; simp [hxv]
    · intro x hx
      by_cases hxv : x = v
      · subst hxv; rw [getD_set_self hvL]; exact Or.inr rfl
      · rw [getD_set_ne hxv]; exact hg.bin x hx
  · exact ⟨hg, ⟨[], by simp, by simp, (hg.mem_iff v hv).2 h0⟩⟩

theorem sideBfsInv_init {F s : ℕ} (t0 t1 t2 onC : List ℕ) (hs : s < F) :
    SideBfsInv F t0 t1 t2 onC s 0 [s] ((List.replicate F 0).set s 1) := by
  have hsL : s < (List.replicate F 0).length := by simp [hs]
  refine ⟨⟨by simp, List.nodup_singleton s, by simpa using hs, ?_, ?_⟩,
    by simp, by simp, ?_, by simp⟩
  · intro v hv
    by_cases hvs : v = s
    · subst hvs; rw [getD_set_self hsL]; simp
    · rw [getD_set_ne hvs, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
      simp [hvs]
  · intro v hv
    by_cases hvs : v = s
    · subst hvs; rw [getD_set_self hsL]; exact Or.inr rfl
    · rw [getD_set_ne hvs, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
      exact Or.inl rfl
  · intro v hv; simp at hv; subst hv; exact Relation.ReflTransGen.refl

theorem SideBfsInv.step {F s hd : ℕ} {t0 t1 t2 onC Qs vis : List ℕ}
    (ht0 : ∀ u < F, t0.getD u 0 < F) (ht1 : ∀ u < F, t1.getD u 0 < F)
    (ht2 : ∀ u < F, t2.getD u 0 < F)
    (hi : SideBfsInv F t0 t1 t2 onC s hd Qs vis) (hhd : hd < Qs.length) :
    let u := Qs.getD hd 0
    SideBfsInv F t0 t1 t2 onC s (hd + 1)
      (expandFlag t0 t1 t2 onC (vis, Qs) u).2 (expandFlag t0 t1 t2 onC (vis, Qs) u).1 := by
  intro u
  have huQ : u ∈ Qs := by
    dsimp only [u]; rw [List.getD_eq_getElem _ _ hhd]; exact List.getElem_mem hhd
  have huF : u < F := hi.good.lt u huQ
  have htake : Qs.take (hd + 1) = Qs.take hd ++ [u] := by
    dsimp only [u]; rw [List.getD_eq_getElem _ _ hhd, List.take_add_one, List.getElem?_eq_getElem hhd]; rfl
  obtain ⟨hg1, n1, hn1, h1m, hv1⟩ := hi.good.relax (ht0 u huF)
  wr_set st1 := relaxFlag vis Qs (t0.getD u 0)
  obtain ⟨hg2, n2, hn2, h2m, hv2⟩ := hg1.relax (ht1 u huF)
  wr_set st2 := relaxFlag st1.1 st1.2 (t1.getD u 0)
  have hstep_base : ∀ (st' : List ℕ × List ℕ) (hg' : FlagGood F st'.1 st'.2)
      (extra : List ℕ) (hQ' : st'.2 = Qs ++ extra)
      (hex : ∀ x ∈ extra, x ∈ flagNbrs t0 t1 t2 onC u)
      (hall : ∀ v ∈ flagNbrs t0 t1 t2 onC u, v ∈ st'.2),
      SideBfsInv F t0 t1 t2 onC s (hd + 1) st'.2 st'.1 := by
    intro st' hg' extra hQ' hex hall
    refine ⟨hg', by rw [hQ']; exact List.mem_append_left _ hi.src, by rw [hQ']; simp; wr_omega, ?_, ?_⟩
    · intro v hv
      rw [hQ', List.mem_append] at hv
      rcases hv with hv | hv
      · exact hi.reach v hv
      · exact (hi.reach u huQ).tail (hex v hv)
    · intro x hx v hv
      rw [hQ', List.take_append_of_le_length (by wr_omega), htake, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [hQ']; exact List.mem_append_left _ (hi.closed x hx v hv)
      · simp at hx; subst hx; exact hall v hv
  unfold expandFlag
  dsimp only [st1, st2] at hg1 hg2 hn1 hn2 hv1 hv2 ⊢
  split_ifs with hc
  · obtain ⟨hg3, n3, hn3, h3m, hv3⟩ := hg2.relax (ht2 u huF)
    apply hstep_base _ hg3 (n1 ++ n2 ++ n3) (by rw [hn3, hn2, hn1]; simp only [List.append_assoc])
    · intro x hx
      simp only [List.mem_append, flagNbrs, hc, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (h1m x hx).1
      · exact Or.inr (Or.inl (h2m x hx).1)
      · exact Or.inr (Or.inr (h3m x hx).1)
    · intro v hv
      simp only [flagNbrs, hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · rw [hn3, hn2]; exact List.mem_append_left _ (List.mem_append_left _ hv1)
      · rw [hn3]; exact List.mem_append_left _ hv2
      · exact hv3
  · apply hstep_base _ hg2 (n1 ++ n2) (by rw [hn2, hn1, List.append_assoc])
    · intro x hx
      simp only [List.mem_append, flagNbrs, hc, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (h1m x hx).1
      · exact Or.inr (h2m x hx).1
    · intro v hv
      simp only [flagNbrs, hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · rw [hn2]; exact List.mem_append_left _ hv1
      · exact hv2

theorem SideBfsInv.finish {F s : ℕ} {t0 t1 t2 onC Qs vis : List ℕ}
    (hi : SideBfsInv F t0 t1 t2 onC s Qs.length Qs vis) :
    IsFaceSideArray F t0 t1 t2 onC s vis := by
  have hreach_mem : ∀ w, Relation.ReflTransGen (fun a b => b ∈ flagNbrs t0 t1 t2 onC a) s w → w ∈ Qs := by
    intro w hr
    induction hr with
    | refl => exact hi.src
    | @tail b c _ hbc ih =>
      exact hi.closed b (by rw [List.take_length]; exact ih) c hbc
  refine ⟨hi.good.length, hi.good.bin, fun v hv => ?_⟩
  have h1 : vis.getD v 0 = 1 ↔ v ∈ Qs := by
    have hbin := hi.good.bin v hv
    have hm := hi.good.mem_iff v hv
    constructor
    · intro h; exact hm.2 (by wr_omega)
    · intro h; have := hm.1 h; wr_omega
  rw [h1]
  exact ⟨hi.reach v, hreach_mem v⟩

/-- Bridge theorem connecting `IsFaceSideArray` directly to `Map.SameFaceSide` (and hence
`TracedMap.onOuterSide` / `TracedMap.onDiskSide`, Claim 10.A). -/
theorem isFaceSideArray_iff_sameFaceSide {M : Map} (hM : M.IsClosed) (Γ : List (Fin M.F))
    (outerFlag : Fin M.F) {t0 t1 t2 onC side : List ℕ}
    (ht0 : ∀ z : Fin M.F, t0.getD z.1 0 = (M.t0 z).1)
    (ht1 : ∀ z : Fin M.F, t1.getD z.1 0 = (M.t1 z).1)
    (ht2 : ∀ z : Fin M.F, t2.getD z.1 0 = (M.t2 z).1)
    (honC : ∀ z : Fin M.F, onC.getD z.1 0 ≠ 0 ↔ M.OnCycle Γ z)
    (hside : IsFaceSideArray M.F t0 t1 t2 onC outerFlag.1 side) :
    ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.SameFaceSide Γ outerFlag z := by
  intro z
  rw [hside.2.2 z.1 z.2]
  have hstep_symm : ∀ a b : Fin M.F, M.faceStepOff (M.OnCycle Γ) a b →
      b.1 ∈ flagNbrs t0 t1 t2 onC a.1 ∧ a.1 ∈ flagNbrs t0 t1 t2 onC b.1 := by
    intro a b hab
    rcases hab with (rfl | rfl) | ⟨rfl, hnot⟩
    · constructor
      · unfold flagNbrs; split_ifs <;> simp only [ht0 a, List.mem_cons, true_or]
      · unfold flagNbrs; split_ifs <;> simp only [ht0 (M.t0 a), hM.t0_t0, List.mem_cons, true_or]
    · constructor
      · unfold flagNbrs; split_ifs <;> simp only [ht1 a, List.mem_cons, true_or, or_true]
      · unfold flagNbrs; split_ifs <;> simp only [ht1 (M.t1 a), hM.t1_t1, List.mem_cons, true_or, or_true]
    · have ha0 : onC.getD a.1 0 = 0 := by
        by_contra hne; exact hnot ((honC a).1 hne)
      have hbnot : ¬ M.OnCycle Γ (M.t2 a) := fun ⟨c, hc, hse⟩ =>
        hnot ⟨c, hc, hse.trans (M.sameEdge_t2 a).symm⟩
      have hb0 : onC.getD (M.t2 a).1 0 = 0 := by
        by_contra hne; exact hbnot ((honC (M.t2 a)).1 hne)
      constructor
      · unfold flagNbrs; simp only [ha0, ↓reduceIte, ht2 a]; simp
      · unfold flagNbrs; simp only [hb0, ↓reduceIte, ht2 (M.t2 a), hM.t2_t2]; simp
  have hnbr_lt : ∀ x < M.F, ∀ y ∈ flagNbrs t0 t1 t2 onC x, y < M.F := by
    intro x hx y hy
    unfold flagNbrs at hy
    split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    · rcases hy with rfl | rfl | rfl
      · rw [ht0 ⟨x, hx⟩]; exact (M.t0 ⟨x, hx⟩).2
      · rw [ht1 ⟨x, hx⟩]; exact (M.t1 ⟨x, hx⟩).2
      · rw [ht2 ⟨x, hx⟩]; exact (M.t2 ⟨x, hx⟩).2
    · rcases hy with rfl | rfl
      · rw [ht0 ⟨x, hx⟩]; exact (M.t0 ⟨x, hx⟩).2
      · rw [ht1 ⟨x, hx⟩]; exact (M.t1 ⟨x, hx⟩).2
  have hnbr_symm : ∀ x < M.F, ∀ y ∈ flagNbrs t0 t1 t2 onC x, x ∈ flagNbrs t0 t1 t2 onC y := by
    intro x hx y hy
    unfold flagNbrs at hy
    split_ifs at hy with hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · have h0 := (hstep_symm ⟨x, hx⟩ (M.t0 ⟨x, hx⟩) (Or.inl (Or.inl rfl))).2
        rwa [← ht0 ⟨x, hx⟩] at h0
      · have h1 := (hstep_symm ⟨x, hx⟩ (M.t1 ⟨x, hx⟩) (Or.inl (Or.inr rfl))).2
        rwa [← ht1 ⟨x, hx⟩] at h1
      · have hnot : ¬ M.OnCycle Γ ⟨x, hx⟩ := fun h => (honC ⟨x, hx⟩).2 h hc
        have h2 := (hstep_symm ⟨x, hx⟩ (M.t2 ⟨x, hx⟩) (Or.inr ⟨rfl, hnot⟩)).2
        rwa [← ht2 ⟨x, hx⟩] at h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · have h0 := (hstep_symm ⟨x, hx⟩ (M.t0 ⟨x, hx⟩) (Or.inl (Or.inl rfl))).2
        rwa [← ht0 ⟨x, hx⟩] at h0
      · have h1 := (hstep_symm ⟨x, hx⟩ (M.t1 ⟨x, hx⟩) (Or.inl (Or.inr rfl))).2
        rwa [← ht1 ⟨x, hx⟩] at h1
  have hrtg_lt : ∀ {x y : ℕ}, Relation.ReflTransGen (fun a b => b ∈ flagNbrs t0 t1 t2 onC a) x y →
      x < M.F → y < M.F := by
    intro x y hr hx
    induction hr with
    | refl => exact hx
    | @tail b c _ hbc ih => exact hnbr_lt b ih c hbc
  have hrtg_symm : ∀ {x y : ℕ}, Relation.ReflTransGen (fun a b => b ∈ flagNbrs t0 t1 t2 onC a) x y →
      x < M.F → Relation.ReflTransGen (fun a b => b ∈ flagNbrs t0 t1 t2 onC a) y x := by
    intro x y hr hx
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hxb hbc ih =>
      exact Relation.ReflTransGen.head (hnbr_symm b (hrtg_lt hxb hx) c hbc) ih
  constructor
  · intro hr
    suffices ∀ {x y : ℕ}, Relation.ReflTransGen (fun a b => b ∈ flagNbrs t0 t1 t2 onC a) x y →
        ∀ (hx : x < M.F) (hy : y < M.F), M.SameFaceSide Γ ⟨x, hx⟩ ⟨y, hy⟩ from
      this hr outerFlag.2 z.2
    intro x y hr'
    induction hr' with
    | refl => intro hx hy; exact Relation.EqvGen.refl _
    | @tail b c hxb hbc ih =>
      intro hx hc
      have hb : b < M.F := hrtg_lt hxb hx
      have hstep : M.SameFaceSide Γ ⟨b, hb⟩ ⟨c, hc⟩ := by
        unfold flagNbrs at hbc
        split_ifs at hbc with h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc
          rcases hbc with rfl | rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (Fin.ext (ht0 ⟨b, hb⟩))))
          · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Fin.ext (ht1 ⟨b, hb⟩))))
          · have hnot : ¬ M.OnCycle Γ ⟨b, hb⟩ := fun h => (honC ⟨b, hb⟩).2 h h0
            exact Relation.EqvGen.rel _ _ (Or.inr ⟨Fin.ext (ht2 ⟨b, hb⟩), hnot⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc
          rcases hbc with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (Fin.ext (ht0 ⟨b, hb⟩))))
          · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Fin.ext (ht1 ⟨b, hb⟩))))
      exact Relation.EqvGen.trans _ _ _ (ih hx hb) hstep
  · clear hside
    intro hsf
    unfold Map.SameFaceSide at hsf
    induction hsf with
    | refl _ => exact Relation.ReflTransGen.refl
    | rel a b hab => exact Relation.ReflTransGen.single (hstep_symm a b hab).1
    | symm a _ _ ih => exact hrtg_symm ih a.2
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.ReflTransGen.trans ih1 ih2

/-- Helper procedure relaxing one neighbor flag `v` in `traceSideScan`. -/
wram_def traceRelaxFlag (h, q, v, tl) {
  if mem[h + v] == 0 {
    mem[h + v] := 1
    mem[q + tl] := v
    tl := tl + 1
  }
  return tl
}

def traceRelaxFlagSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (F, vis, Qs, v) args =>
    ⨆ (h : ℕ) (q : ℕ),
      ⌜args = [h, q, v, Qs.length] ∧ FlagGood F vis Qs ∧ v < F ∧ F < 2 ^ w⌝ *
      Assn.list h vis * Assn.list q (qcells F Qs)
  post := fun (F, vis, Qs, v) args ret =>
    ⨆ (h : ℕ) (q : ℕ),
      ⌜args = [h, q, v, Qs.length] ∧ ret = (relaxFlag vis Qs v).2.length⌝ *
      Assn.list h (relaxFlag vis Qs v).1 * Assn.list q (qcells F (relaxFlag vis Qs v).2)

theorem traceRelaxFlag_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some traceRelaxFlag) :
    Meets w p f ((traceRelaxFlagSpec w).withCost fun _ _ => 35) := by
  sep_enter ⟨F, vis, Qs, v⟩ with hgood hv hFw
  have hvisl := hgood.length
  have hql := length_qcells F Qs
  have hget : vis[v]'(by wr_omega) = vis.getD v 0 := (List.getD_eq_getElem _ _ _).symm
  sep_step -- if mem[h + v] == 0
  · have h0 : vis.getD v 0 = 0 := hget ▸ hcond
    have hQlt := hgood.length_lt hv h0
    dsimp only [traceRelaxFlagSpec, Spec.withCost]
    simp only [relaxFlag, h0, ↓reduceIte]
    sep_run
    rw [qcells_append F Qs v]
  · have h0 : vis.getD v 0 ≠ 0 := hget ▸ hcond
    dsimp only [traceRelaxFlagSpec, Spec.withCost]
    simp only [relaxFlag, h0, ↓reduceIte]
    sep_run

/-- Word-RAM procedure `traceSideScan` (Claim 10.A): classifies all `F` flags of
the map into outer side (`1`) and disk side (`0`) relative to cycle mark array `onC`, allocating
`2 * F` cells at `h` (`side` at `h` and BFS queue at `h + F`) and returning the number of outer
flags. -/
wram_def traceSideScan (relaxP : ℕ) (p0, p1, p2, pC, F, s, h) {
  for i in 0 .. F {
    mem[h + i] := 0
  }
  q := h + F
  mem[h + s] := 1
  mem[q] := s
  hd := 0
  tl := 1
  while hd < tl {
    u := mem[q + hd]
    hd := hd + 1
    v := mem[p0 + u]
    tl := relaxP(h, q, v, tl)
    v := mem[p1 + u]
    tl := relaxP(h, q, v, tl)
    if mem[pC + u] == 0 {
      v := mem[p2 + u]
      tl := relaxP(h, q, v, tl)
    }
  }
  return tl
}

/-- Specification of `traceSideScan` with direct word-size precondition `h + F + F < 2 ^ w`. -/
def traceSideScanSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (F, t0, t1, t2, onC, s, r) args =>
    ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pC : ℕ) (h : ℕ),
      ⌜args = [p0, p1, p2, pC, F, s, h] ∧
        t0.length = F ∧ t1.length = F ∧ t2.length = F ∧ onC.length = F ∧
        s < F ∧ (∀ u < F, t0.getD u 0 < F ∧ t1.getD u 0 < F ∧ t2.getD u 0 < F) ∧
        h + F + F < 2 ^ w⌝ *
      Assn.list p0 t0 * Assn.list p1 t1 * Assn.list p2 t2 * Assn.list pC onC *
      Assn.tank h (F + F + r)
  post := fun (F, t0, t1, t2, onC, s, r) args _ =>
    ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pC : ℕ) (h : ℕ) (side : List ℕ),
      ⌜args = [p0, p1, p2, pC, F, s, h] ∧ IsFaceSideArray F t0 t1 t2 onC s side⌝ *
      Assn.list p0 t0 * Assn.list p1 t1 * Assn.list p2 t2 * Assn.list pC onC *
      Assn.list h side * Assn.block (h + F) F * Assn.tank (h + (F + F)) r

/-- Explicit linear step bound for `traceSideScan`. -/
def traceSideScanCost (F : ℕ) : ℕ := 260 * F + 110

theorem traceSideScan_meets {w : ℕ} {p : Program} {f relaxP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (traceSideScan relaxP))
    (hrel : Meets w p relaxP ((traceRelaxFlagSpec w).withCost fun _ _ => 35)) :
    Meets w p f ((traceSideScanSpec w).withCost fun x _ => traceSideScanCost x.1) := by
  sep_enter ⟨F, t0, t1, t2, onC, s, r⟩ with ht0l ht1l ht2l honCl hs hlt hfit
  sep_apply Assn.tank_take h (F + F) r
  sep_apply list_replicate_split h F F
  sep_apply (congrArg (Assn.list (h + F)) (qcells_nil F)).symm
  sep_for fun i => ⟨[p0, p1, p2, pC, F, s, h, i, 0, 0, 0, 0, 0], i ≤ F,
    18 * (F - i) + (230 * F + 70),
    [Assn.list p0 t0, Assn.list p1 t1, Assn.list p2 t2, Assn.list pC onC,
     Assn.list h (List.replicate F 0), Assn.list (h + F) (qcells F []),
     Assn.tank (h + (F + F)) r]⟩
  · sep_run
  · have hq0 := length_qcells F []
    sep_step -- q := h + F
    sep_step -- mem[h + s] := 1
    sep_step -- mem[q] := s
    have hq1 : (qcells F []).set 0 s = qcells F [s] := by
      simpa using qcells_append F [] s
    rw [hq1]
    sep_step -- hd := 0
    sep_step -- tl := 1
    have hinit := sideBfsInv_init t0 t1 t2 onC hs
    sep_while (fun (st : ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      (⟨[p0, p1, p2, pC, F, s, h, F, h + F, st.1, st.2.1.length, st.2.2.2.1, st.2.2.2.2],
        SideBfsInv F t0 t1 t2 onC s st.1 st.2.1 st.2.2.1,
        220 * (F - st.1) + 30,
        [Assn.list p0 t0, Assn.list p1 t1, Assn.list p2 t2, Assn.list pC onC,
         Assn.list h st.2.2.1, Assn.list (h + F) (qcells F st.2.1),
         Assn.tank (h + (F + F)) r]⟩ : SInv))
      (fun st => F - st.1) from (0, [s], (List.replicate F 0).set s 1, 0, 0)
      with ⟨hd, Qs, vis, u_old, v_old⟩
    · have hgood := hinv_1.good
      have hQle := hgood.length_le
      have hvisl := hgood.length
      have hql := length_qcells F Qs
      have huQ : Qs.getD hd 0 ∈ Qs := by
        rw [List.getD_eq_getElem _ _ hcond]; exact List.getElem_mem hcond
      have huF : Qs.getD hd 0 < F := hgood.lt _ huQ
      have hstep := hinv_1.step (fun u hu => (hlt u hu).1) (fun u hu => (hlt u hu).2.1)
        (fun u hu => (hlt u hu).2.2) hcond
      dsimp only at hstep
      wr_set u := Qs.getD hd 0
      sep_step -- u := mem[q + hd]
      rw [qcells_getElem] at hu_1; subst hu_1
      sep_step -- hd := hd + 1
      -- Neighbor 0: t0[u]
      have ht0u : t0[u]'(by wr_omega) = t0.getD u 0 := (List.getD_eq_getElem _ _ _).symm
      have hv0 : t0.getD u 0 < F := (hlt u huF).1
      obtain ⟨hg1, -⟩ := hgood.relax hv0
      sep_step -- v := mem[p0 + u]
      rw [ht0u] at hv; subst hv
      sep_step -- tl := relaxP(h, q, v, tl)
      -- Neighbor 1: t1[u]
      wr_set st1 := relaxFlag vis Qs (t0.getD u 0)
      have hv1 : t1.getD u 0 < F := (hlt u huF).2.1
      have ht1u : t1[u]'(by wr_omega) = t1.getD u 0 := (List.getD_eq_getElem _ _ _).symm
      obtain ⟨hg2, -⟩ := hg1.relax hv1
      sep_step -- v := mem[p1 + u]
      rw [ht1u] at hv; subst hv
      sep_step -- tl := relaxP(h, q, v, tl)
      -- Neighbor 2: t2[u] if onC[u] == 0
      wr_set st2 := relaxFlag st1.1 st1.2 (t1.getD u 0)
      have honCu : onC[u]'(by wr_omega) = onC.getD u 0 := (List.getD_eq_getElem _ _ _).symm
      sep_step -- if mem[pC + u] == 0
      · have hc0 : onC.getD u 0 = 0 := honCu ▸ hcond_1
        have hv2 : t2.getD u 0 < F := (hlt u huF).2.2
        have ht2u : t2[u]'(by wr_omega) = t2.getD u 0 := (List.getD_eq_getElem _ _ _).symm
        sep_step -- v := mem[p2 + u]
        rw [ht2u] at hv; subst hv
        have hexp : expandFlag t0 t1 t2 onC (vis, Qs) u = relaxFlag st2.1 st2.2 (t2.getD u 0) := by
          unfold expandFlag; simp only [st1, st2, hc0, ↓reduceIte]
        rw [hexp] at hstep
        sep_run
      · have hc0 : onC.getD u 0 ≠ 0 := honCu ▸ hcond_1
        have hexp : expandFlag t0 t1 t2 onC (vis, Qs) u = st2 := by
          unfold expandFlag; simp only [st1, st2, hc0, ↓reduceIte]
        rw [hexp] at hstep
        sep_run
    · obtain rfl : hd = Qs.length := by have := hinv_1.hd_le; wr_omega
      have hQle := hinv_1.good.length_le
      have hfin := hinv_1.finish
      sep_apply Assn.qcells_le_block (h + F) F Qs
      sep_run
  · unfold traceSideScanCost; push_cast; wr_omega

/-! ## 2. Claim 10.A: Inner-graph edge mask extraction (`extractInnerEdges`) -/

/-- Pure one-edge mark update on an `m`-word mask. -/
def markEdge (m : ℕ) (mask : List ℕ) (e : ℕ) : List ℕ :=
  if e < m then mask.set e 1 else mask

/-- Pure marking of a slice of edges onto an `m`-word mask. -/
def markEdges (m : ℕ) (mask es : List ℕ) : List ℕ :=
  es.foldl (markEdge m) mask

theorem length_markEdge (m : ℕ) (mask : List ℕ) (e : ℕ) :
    (markEdge m mask e).length = mask.length := by
  unfold markEdge; split_ifs <;> simp

theorem length_markEdges (m : ℕ) (mask es : List ℕ) :
    (markEdges m mask es).length = mask.length := by
  unfold markEdges
  induction es generalizing mask with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, length_markEdge]

theorem markEdge_getD {m : ℕ} {mask : List ℕ} (hm : mask.length = m) (e x : ℕ) :
    (markEdge m mask e).getD x 0 =
      if x = e ∧ e < m then 1 else mask.getD x 0 := by
  unfold markEdge
  by_cases he : e < m
  · simp only [he, ↓reduceIte, and_true]
    by_cases hxe : x = e
    · subst hxe; simp only [↓reduceIte]; exact getD_set_self (hm ▸ he)
    · simp only [hxe, ↓reduceIte]; exact getD_set_ne hxe
  · simp [he]

theorem markEdges_getD {m : ℕ} {mask : List ℕ} (hm : mask.length = m) (es : List ℕ) (x : ℕ) :
    (markEdges m mask es).getD x 0 =
      if x ∈ es ∧ x < m then 1 else mask.getD x 0 := by
  unfold markEdges
  induction es generalizing mask with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih (by rw [length_markEdge, hm]), markEdge_getD hm]
    by_cases hx : x < m
    · by_cases hxa : x = a
      · subst hxa; simp [hx]
      · simp [hx, hxa]
    · simp only [hx, and_false, ↓reduceIte]
      split_ifs with h
      · wr_omega
      · rfl

/-- Mark every edge `< m` in `cEdg[lo .. hi)` with `1` in the `m`-word mask at `h`. -/
wram_def markCellEdges (cEdg, lo, hi, m, h) {
  for j in lo .. hi {
    e := mem[cEdg + j]
    if e < m {
      mem[h + e] := 1
    }
  }
  return 0
}

/-- Word-RAM procedure `extractInnerEdges` (Claim 10.A): given cell-edge CSR arrays
`(cOff, cEdg)`, cell face flags `cFace`, and the `side` array, writes at `h` an `m`-word `0/1`
mask of the edges belonging to disk-side (`side[cFace[i]] == 0`) cells. -/
wram_def extractInnerEdges (markP : ℕ) (cOff, cEdg, cFace, sidePtr, numCells, m, h) {
  for e in 0 .. m {
    mem[h + e] := 0
  }
  for i in 0 .. numCells {
    if mem[sidePtr + mem[cFace + i]] == 0 {
      lo := mem[cOff + i]
      hi := mem[cOff + i + 1]
      tmp := markP(cEdg, lo, hi, m, h)
    }
  }
  return m
}

/-! ## 3. Lemma 10.3: Cycle-radial contact interval scan (`ringContactScan`) -/

/-- Word-RAM procedure `ringContactScan` (Lemma 10.3): marks `C.verts` in a
reusable zero-initialized vertex array `markPtr` of length `n`, scans `P.verts` to find the first
and last contact indices `(first, last)`, restores `markPtr` to all zeros, writes `(first, last)`
to `outPtr, outPtr + 1`, and returns `first`, in `O(|C.verts| + |P.verts| + 1)` time. -/
wram_def ringContactScan (markPtr, cPtr, cLen, pPtr, pLen, outPtr) {
  for i in 0 .. cLen {
    mem[markPtr + mem[cPtr + i]] := 1
  }
  first := pLen
  last := 0
  for k in 0 .. pLen {
    if mem[markPtr + mem[pPtr + k]] {
      if first == pLen {
        first := k
      }
      last := k
    }
  }
  for i in 0 .. cLen {
    mem[markPtr + mem[cPtr + i]] := 0
  }
  mem[outPtr] := first
  mem[outPtr + 1] := last
  return first
}

/-! ## 4. Restricted graph construction (`buildCropGraph`, `par:surface-crop`) -/

/-- Pure edge-filter predicate for `buildCropGraph`: edge `j < G.m` is kept iff it is marked in
`eMask` or belongs to `rayEdges`, and neither endpoint is marked deleted in `delV`. -/
def cropKeepEdge (G : Graph) (eMask rayEdges delV : List ℕ) (j : ℕ) : Bool :=
  let e := G.edges.getD j (0, 0)
  (decide (eMask.getD j 0 ≠ 0) || decide (j ∈ rayEdges)) &&
    decide (delV.getD e.1 0 = 0) && decide (delV.getD e.2 0 = 0)

/-- Prefix of original edge IDs kept from `0 .. i - 1`. -/
def cropOrigEPrefix (G : Graph) (eMask rayEdges delV : List ℕ) (i : ℕ) : List ℕ :=
  (List.range i).filter (cropKeepEdge G eMask rayEdges delV)

/-- Prefix of kept edge endpoint pairs from `0 .. i - 1`. -/
def cropEdgesPrefix (G : Graph) (eMask rayEdges delV : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (cropOrigEPrefix G eMask rayEdges delV i).map fun j => G.edges.getD j (0, 0)

/-- The list of original edge IDs kept by `buildCropGraph`, in input order. -/
def cropOrigE (G : Graph) (eMask rayEdges delV : List ℕ) : List ℕ :=
  cropOrigEPrefix G eMask rayEdges delV G.m

/-- The restricted graph `J = (I_{c-2} ∪ ⋃ P_i) \ (S.sites \ X)` keeping vertex IDs `0, …, G.n - 1`
(with deleted vertices isolated) and filtered edges in input order. -/
def cropGraph (G : Graph) (eMask rayEdges delV : List ℕ) : Graph where
  n := G.n
  edges := cropEdgesPrefix G eMask rayEdges delV G.m

theorem cropGraph_isValid {G : Graph} (hG : G.IsValid) (eMask rayEdges delV : List ℕ) :
    (cropGraph G eMask rayEdges delV).IsValid := by
  intro e he
  simp only [cropGraph, cropEdgesPrefix, cropOrigEPrefix, List.mem_map, List.mem_filter,
    List.mem_range] at he
  obtain ⟨j, ⟨hj, _⟩, rfl⟩ := he
  rw [List.getD_eq_getElem _ _ hj]
  exact hG _ (List.getElem_mem hj)

theorem cropGraph_m (G : Graph) (eMask rayEdges delV : List ℕ) :
    (cropGraph G eMask rayEdges delV).m = (cropOrigE G eMask rayEdges delV).length := by
  simp [cropGraph, Graph.m, cropEdgesPrefix, cropOrigE]

theorem cropGraph_edge_back {G : Graph} (eMask rayEdges delV : List ℕ) {k : ℕ}
    (hk : k < (cropGraph G eMask rayEdges delV).m) :
    let orig := (cropOrigE G eMask rayEdges delV).getD k 0
    orig < G.m ∧
    (cropGraph G eMask rayEdges delV).edges.getD k (0, 0) = G.edges.getD orig (0, 0) ∧
    cropKeepEdge G eMask rayEdges delV orig = true := by
  rw [cropGraph_m] at hk
  have hmem : (cropOrigE G eMask rayEdges delV).getD k 0 ∈ cropOrigE G eMask rayEdges delV := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  simp only [cropOrigE, cropOrigEPrefix, List.mem_filter, List.mem_range] at hmem
  refine ⟨hmem.1, ?_, hmem.2⟩
  have hk' : k < (cropOrigEPrefix G eMask rayEdges delV G.m).length := hk
  simp only [cropGraph, cropEdgesPrefix, cropOrigE]
  rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_map, ← List.getD_eq_getElem _ 0 hk']

/-- Output memory layout of `buildCropGraph` at `h` (`2 + 4 * G.m` cells):
`J.encode` at `h`, `origE` at `h + 2 + 2 * G.m`, and `G.m` scratch cells. -/
def cropGraphAssn (h m : ℕ) (J : Graph) (origE : List ℕ) : Assn :=
  Assn.list h J.encode *
  Assn.block (h + 1 + 1 + (J.m + J.m)) (m + m - (J.m + J.m)) *
  Assn.list (h + 1 + 1 + (m + m)) origE *
  Assn.block (h + 1 + 1 + (m + m) + origE.length) (m - origE.length) *
  Assn.block (h + 1 + 1 + (m + m) + m) m

/-- Word-RAM procedure `buildCropGraph` (`par:surface-crop`): builds
`cropGraph G eMask rayEdges delV` in `Graph.encode` format at `h` (within `2 + 2 * G.m` cells)
and its edge back-map `cropOrigE` at `h + 2 + 2 * G.m` (within `G.m` cells), using `G.m` scratch
cells at `h + 2 + 3 * G.m`, and returns `J.m`. -/
wram_def buildCropGraph (gPtr, eMaskPtr, rPtr, rLen, delPtr, h) {
  n := mem[gPtr]
  m := mem[gPtr + 1]
  ePtr := gPtr + 1 + 1
  m2 := m + m
  oe := h + 1 + 1 + m2
  kPtr := oe + m
  for j in 0 .. m {
    mem[kPtr + j] := mem[eMaskPtr + j]
  }
  for i in 0 .. rLen {
    e := mem[rPtr + i]
    if e < m {
      mem[kPtr + e] := 1
    }
  }
  cnt := 0
  for j in 0 .. m {
    if mem[kPtr + j] {
      u := mem[ePtr + j + j]
      v := mem[ePtr + j + j + 1]
      if mem[delPtr + u] == 0 {
        if mem[delPtr + v] == 0 {
          mem[h + 1 + 1 + cnt + cnt] := u
          mem[h + 1 + 1 + cnt + cnt + 1] := v
          mem[oe + cnt] := j
          cnt := cnt + 1
        }
      }
    }
  }
  mem[h] := n
  mem[h + 1] := cnt
  return cnt
}

def buildCropGraphSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (G, eMask, rayEdges, delV, r) args =>
    ⨆ (gPtr : ℕ) (eMaskPtr : ℕ) (rPtr : ℕ) (delPtr : ℕ) (h : ℕ),
      ⌜args = [gPtr, eMaskPtr, rPtr, rayEdges.length, delPtr, h] ∧
        G.IsValid ∧ eMask.length = G.m ∧ delV.length = G.n ∧
        gPtr + 1 + 1 < 2 ^ w ∧ h + 1 + 1 + (G.m + G.m) + G.m + G.m < 2 ^ w⌝ *
      Assn.list gPtr G.encode * Assn.list eMaskPtr eMask * Assn.list rPtr rayEdges *
      Assn.list delPtr delV * Assn.tank h (1 + 1 + (G.m + G.m) + G.m + G.m + r)
  post := fun (G, eMask, rayEdges, delV, r) args ret =>
    ⨆ (gPtr : ℕ) (eMaskPtr : ℕ) (rPtr : ℕ) (delPtr : ℕ) (h : ℕ),
      ⌜args = [gPtr, eMaskPtr, rPtr, rayEdges.length, delPtr, h] ∧
        ret = (cropGraph G eMask rayEdges delV).m⌝ *
      Assn.list gPtr G.encode * Assn.list eMaskPtr eMask * Assn.list rPtr rayEdges *
      Assn.list delPtr delV *
      cropGraphAssn h G.m (cropGraph G eMask rayEdges delV) (cropOrigE G eMask rayEdges delV) *
      Assn.tank (h + (1 + 1 + (G.m + G.m) + G.m + G.m)) r

def buildCropGraphCost (m rLen : ℕ) : ℕ := 155 * m + 45 * rLen + 110

private def copyPrefix (src : List ℕ) (m k : ℕ) : List ℕ :=
  src.take k ++ List.replicate (m - k) 0

private theorem length_copyPrefix {src : List ℕ} {m k : ℕ} (hs : src.length = m) (hk : k ≤ m) :
    (copyPrefix src m k).length = m := by
  simp [copyPrefix, hs]; wr_omega

private theorem copyPrefix_zero (src : List ℕ) (m : ℕ) : copyPrefix src m 0 = List.replicate m 0 := by
  simp [copyPrefix]

private theorem copyPrefix_full {src : List ℕ} {m : ℕ} (hs : src.length = m) :
    copyPrefix src m m = src := by
  simp [copyPrefix, hs]

private theorem copyPrefix_set_succ {src : List ℕ} {m k : ℕ} (hs : src.length = m) (hk : k < m) :
    (copyPrefix src m k).set k (src[k]'(by wr_omega)) = copyPrefix src m (k + 1) := by
  apply List.ext_getElem
  · rw [List.length_set, length_copyPrefix hs (by wr_omega), length_copyPrefix hs (by wr_omega)]
  · intro i hi _
    have him : i < m := by rw [List.length_set, length_copyPrefix hs (by wr_omega)] at hi; exact hi
    rw [List.getElem_set]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, copyPrefix]
      rw [List.getElem_append_left (by simp [hs]; wr_omega), List.getElem_take]
    · simp only [hki, ↓reduceIte, copyPrefix]
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by simp [hs]; wr_omega), List.getElem_take,
          List.getElem_append_left (by simp [hs]; wr_omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp [hs]; wr_omega), List.getElem_replicate,
          List.getElem_append_right (by simp [hs]; wr_omega), List.getElem_replicate]

theorem buildCropGraph_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some buildCropGraph) :
    Meets w p f ((buildCropGraphSpec w).withCost fun x _ =>
      buildCropGraphCost x.1.m x.2.2.1.length) := by
  sep_enter ⟨G, eMask, rayEdges, delV, r⟩ with hvalid heMaskl hdelVl hgfit hfit
  sep_apply list_encode_eq gPtr G
  sep_apply Assn.tank_take h (1 + 1 + (G.m + G.m) + G.m + G.m) r
  sep_apply list_replicate_split h (1 + 1 + (G.m + G.m) + G.m) G.m
  sep_apply list_replicate_split h (1 + 1 + (G.m + G.m)) G.m
  sep_apply list_replicate_split h (1 + 1) (G.m + G.m)
  sep_apply list_replicate_split h 1 1
  have hrep1 : ∀ a, Assn.list a (List.replicate 1 0) = (a ↦ 0) := fun a => by simp
  sep_apply hrep1 h
  sep_apply hrep1 (h + 1)
  sep_apply (congrArg (Assn.list (h + 1 + 1)) (padList_nil (G.m + G.m))).symm
  sep_apply (congrArg (Assn.list (h + 1 + 1 + (G.m + G.m))) (padList_nil G.m)).symm
  sep_apply (congrArg (Assn.list (h + 1 + 1 + (G.m + G.m) + G.m)) (copyPrefix_zero eMask G.m)).symm
  sep_run -- up to loop 1
  -- Loop 1: copy eMask into kPtr
  sep_for fun j =>
    ⟨[gPtr, eMaskPtr, rPtr, rayEdges.length, delPtr, h,
      G.n, G.m, gPtr + 1 + 1, G.m + G.m, h + 1 + 1 + (G.m + G.m),
      h + 1 + 1 + (G.m + G.m) + G.m, j, 0, 0, 0, 0, 0],
      j ≤ G.m,
      20 * (G.m - j) + (40 * rayEdges.length + 115 * G.m + 55),
      [gPtr ↦ G.n, gPtr + 1 ↦ G.m, Assn.list (gPtr + 1 + 1) (edgeCells G.edges),
       Assn.list eMaskPtr eMask, Assn.list rPtr rayEdges, Assn.list delPtr delV,
       h ↦ 0, h + 1 ↦ 0,
       Assn.list (h + 1 + 1) (padList (G.m + G.m) []),
       Assn.list (h + 1 + 1 + (G.m + G.m)) (padList G.m []),
       Assn.list (h + 1 + 1 + (G.m + G.m) + G.m) (copyPrefix eMask G.m j),
       Assn.tank (h + (1 + 1 + (G.m + G.m) + G.m + G.m)) r]⟩
  · have hcl := length_copyPrefix heMaskl (show j ≤ G.m by wr_omega)
    sep_run
    rw [copyPrefix_set_succ heMaskl hhi]
  · rw [copyPrefix_full heMaskl]
    have hm0 : markEdges G.m eMask (rayEdges.take 0) = eMask := rfl
    sep_apply (congrArg (Assn.list (h + 1 + 1 + (G.m + G.m) + G.m)) hm0).symm
    -- Loop 2: mark rayEdges into kPtr
    sep_for (fun i (e_old : ℕ) =>
      ⟨[gPtr, eMaskPtr, rPtr, rayEdges.length, delPtr, h,
        G.n, G.m, gPtr + 1 + 1, G.m + G.m, h + 1 + 1 + (G.m + G.m),
        h + 1 + 1 + (G.m + G.m) + G.m, G.m, i, e_old, 0, 0, 0],
        i ≤ rayEdges.length,
        25 * (rayEdges.length - i) + (115 * G.m + 45),
        [gPtr ↦ G.n, gPtr + 1 ↦ G.m, Assn.list (gPtr + 1 + 1) (edgeCells G.edges),
         Assn.list eMaskPtr eMask, Assn.list rPtr rayEdges, Assn.list delPtr delV,
         h ↦ 0, h + 1 ↦ 0,
         Assn.list (h + 1 + 1) (padList (G.m + G.m) []),
         Assn.list (h + 1 + 1 + (G.m + G.m)) (padList G.m []),
         Assn.list (h + 1 + 1 + (G.m + G.m) + G.m) (markEdges G.m eMask (rayEdges.take i)),
         Assn.tank (h + (1 + 1 + (G.m + G.m) + G.m + G.m)) r]⟩)
      with e_old
    · have hml : (markEdges G.m eMask (rayEdges.take i)).length = G.m := by
        rw [length_markEdges, heMaskl]
      have htake : rayEdges.take (i + 1) = rayEdges.take i ++ [rayEdges[i]'hhi] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
      have hmS : markEdges G.m eMask (rayEdges.take (i + 1)) =
          markEdge G.m (markEdges G.m eMask (rayEdges.take i)) (rayEdges[i]'hhi) := by
        unfold markEdges; rw [htake, List.foldl_append]; rfl
      rw [hmS]
      sep_step -- e := mem[rPtr + i]
      sep_step -- if e < m
      · simp only [markEdge, hcond, ↓reduceIte]; sep_run
      · simp only [markEdge]; rw [ite_eq_right_iff.2 (fun _ => by wr_omega)]; sep_run
    · rw [List.take_length]
      wr_set keepE := markEdges G.m eMask rayEdges
      have hkeepL : keepE.length = G.m := by rw [length_markEdges, heMaskl]
      sep_step -- cnt := 0
      -- Loop 3: filter edges of G
      sep_for (fun j (uv : ℕ × ℕ) =>
        ⟨[gPtr, eMaskPtr, rPtr, rayEdges.length, delPtr, h,
          G.n, G.m, gPtr + 1 + 1, G.m + G.m, h + 1 + 1 + (G.m + G.m),
          h + 1 + 1 + (G.m + G.m) + G.m, j, rayEdges.length, e_old,
          (cropOrigEPrefix G eMask rayEdges delV j).length, uv.1, uv.2],
          j ≤ G.m,
          95 * (G.m - j) + 25,
          [gPtr ↦ G.n, gPtr + 1 ↦ G.m, Assn.list (gPtr + 1 + 1) (edgeCells G.edges),
           Assn.list eMaskPtr eMask, Assn.list rPtr rayEdges, Assn.list delPtr delV,
           h ↦ 0, h + 1 ↦ 0,
           Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells (cropEdgesPrefix G eMask rayEdges delV j))),
           Assn.list (h + 1 + 1 + (G.m + G.m)) (padList G.m (cropOrigEPrefix G eMask rayEdges delV j)),
           Assn.list (h + 1 + 1 + (G.m + G.m) + G.m) keepE,
           Assn.tank (h + (1 + 1 + (G.m + G.m) + G.m + G.m)) r]⟩)
        with ⟨u_old, v_old⟩
      · have hle : (cropOrigEPrefix G eMask rayEdges delV j).length ≤ j := by
          simpa [cropOrigEPrefix] using List.length_filter_le _ (List.range j)
        have hesL : (cropEdgesPrefix G eMask rayEdges delV j).length =
            (cropOrigEPrefix G eMask rayEdges delV j).length := by simp [cropEdgesPrefix]
        have hpadE : (padList (G.m + G.m) (edgeCells (cropEdgesPrefix G eMask rayEdges delV j))).length =
            G.m + G.m := length_padList (by rw [length_edgeCells, hesL]; wr_omega)
        have hpadOE : (padList G.m (cropOrigEPrefix G eMask rayEdges delV j)).length = G.m :=
          length_padList (by wr_omega)
        have hkget : keepE[j]'(by wr_omega) = if j ∈ rayEdges then 1 else eMask.getD j 0 := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega), markEdges_getD heMaskl rayEdges j]
          simp [hhi]
        have hsucc : ∀ b, cropKeepEdge G eMask rayEdges delV j = b →
            cropOrigEPrefix G eMask rayEdges delV (j + 1) =
              if b then cropOrigEPrefix G eMask rayEdges delV j ++ [j]
              else cropOrigEPrefix G eMask rayEdges delV j := fun b hb => by
          cases b <;> simp [cropOrigEPrefix, List.range_succ, List.filter_append, hb]
        sep_step -- if mem[kPtr + j]
        · have hk1 : eMask.getD j 0 ≠ 0 ∨ j ∈ rayEdges := by
            rw [hkget] at hcond; split_ifs at hcond with hm
            · exact Or.inr hm
            · exact Or.inl hcond
          have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
          have hmem : G.edges.getD j (0, 0) ∈ G.edges := by
            rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
          have hu : (G.edges.getD j (0, 0)).1 < G.n := (hvalid _ hmem).1
          have hv : (G.edges.getD j (0, 0)).2 < G.n := (hvalid _ hmem).2
          have hU : (edgeCells G.edges)[j + j]'(by wr_omega) = (G.edges.getD j (0, 0)).1 :=
            edgeCells_getElem_fst hhi _
          have hV : (edgeCells G.edges)[j + j + 1]'(by wr_omega) = (G.edges.getD j (0, 0)).2 :=
            edgeCells_getElem_snd hhi _
          sep_step -- u := mem[ePtr + j + j]
          rw [hU] at hu_1; subst hu_1
          sep_step -- v := mem[ePtr + j + j + 1]
          rw [hV] at hv_1; subst hv_1
          have hdU : delV[(G.edges.getD j (0, 0)).1]'(by wr_omega) = delV.getD (G.edges.getD j (0, 0)).1 0 :=
            (List.getD_eq_getElem _ _ _).symm
          have hdV : delV[(G.edges.getD j (0, 0)).2]'(by wr_omega) = delV.getD (G.edges.getD j (0, 0)).2 0 :=
            (List.getD_eq_getElem _ _ _).symm
          sep_step -- if mem[delPtr + u] == 0
          · sep_step -- if mem[delPtr + v] == 0
            · have hkeepT : cropKeepEdge G eMask rayEdges delV j = true := by
                simp only [cropKeepEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
                exact ⟨⟨hk1, hdU ▸ hcond_1⟩, hdV ▸ hcond_2⟩
              have hoS : cropOrigEPrefix G eMask rayEdges delV (j + 1) =
                  cropOrigEPrefix G eMask rayEdges delV j ++ [j] := by
                simpa using hsucc true hkeepT
              have heS : cropEdgesPrefix G eMask rayEdges delV (j + 1) =
                  cropEdgesPrefix G eMask rayEdges delV j ++ [G.edges.getD j (0, 0)] := by
                simp [cropEdgesPrefix, hoS]
              sep_run
              · rw [heS, ← padList_set_two (by wr_omega), hesL]
              · rw [hoS, ← padList_set_append (by wr_omega)]
            · have hkeepF : cropKeepEdge G eMask rayEdges delV j = false := by
                simp only [cropKeepEdge, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                exact Or.inr (hdV ▸ hcond_2)
              have hoS := hsucc false hkeepF
              simp only [Bool.false_eq_true, ↓reduceIte] at hoS
              rw [show cropEdgesPrefix G eMask rayEdges delV (j + 1) =
                  cropEdgesPrefix G eMask rayEdges delV j by simp [cropEdgesPrefix, hoS], hoS]
              sep_run
          · have hkeepF : cropKeepEdge G eMask rayEdges delV j = false := by
              simp only [cropKeepEdge, Bool.and_eq_false_iff, decide_eq_false_iff_not]
              exact Or.inl (Or.inr (hdU ▸ hcond_1))
            have hoS := hsucc false hkeepF
            simp only [Bool.false_eq_true, ↓reduceIte] at hoS
            rw [show cropEdgesPrefix G eMask rayEdges delV (j + 1) =
                cropEdgesPrefix G eMask rayEdges delV j by simp [cropEdgesPrefix, hoS], hoS]
            sep_run
        · have hk0 : ¬ (eMask.getD j 0 ≠ 0 ∨ j ∈ rayEdges) := by
            rw [hkget] at hcond
            by_cases hm : j ∈ rayEdges
            · simp only [hm, ↓reduceIte] at hcond; wr_omega
            · simp only [hm, ↓reduceIte] at hcond; exact fun h => h.elim (fun hne => hne hcond) hm
          have hkeepF : cropKeepEdge G eMask rayEdges delV j = false := by
            simp only [cropKeepEdge, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
              decide_eq_false_iff_not]
            exact Or.inl (Or.inl ⟨fun h => hk0 (Or.inl h), fun h => hk0 (Or.inr h)⟩)
          have hoS := hsucc false hkeepF
          simp only [Bool.false_eq_true, ↓reduceIte] at hoS
          rw [show cropEdgesPrefix G eMask rayEdges delV (j + 1) =
              cropEdgesPrefix G eMask rayEdges delV j by simp [cropEdgesPrefix, hoS], hoS]
          sep_run
      · sep_run
        · sep_apply (list_encode_eq gPtr G).symm
          have hmle : (cropGraph G eMask rayEdges delV).m ≤ G.m := by
            rw [cropGraph_m]; simpa [cropOrigE, cropOrigEPrefix] using List.length_filter_le _ (List.range G.m)
          have h1 := list_padList_le (h + 1 + 1) (G.m + G.m) (xs := edgeCells (cropGraph G eMask rayEdges delV).edges)
            (by rw [length_edgeCells]; exact Nat.add_le_add hmle hmle)
          rw [length_edgeCells] at h1
          have hmn' : (cropGraph G eMask rayEdges delV).edges.length =
              (cropOrigEPrefix G eMask rayEdges delV G.m).length := cropGraph_m G eMask rayEdges delV
          rw [hmn'] at h1
          have h2 := list_padList_le (h + 1 + 1 + (G.m + G.m)) G.m (xs := cropOrigE G eMask rayEdges delV)
            (by rwa [← cropGraph_m])
          have h3 := Assn.list_le_block (a := h + 1 + 1 + (G.m + G.m) + G.m) hkeepL
          have hent : (h ↦ G.n) * (h + 1 ↦ (cropOrigEPrefix G eMask rayEdges delV G.m).length) *
              Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells (cropEdgesPrefix G eMask rayEdges delV G.m))) *
              Assn.list (h + 1 + 1 + (G.m + G.m)) (padList G.m (cropOrigEPrefix G eMask rayEdges delV G.m)) *
              Assn.list (h + 1 + 1 + (G.m + G.m) + G.m) keepE ≤
              cropGraphAssn h G.m (cropGraph G eMask rayEdges delV) (cropOrigE G eMask rayEdges delV) := by
            unfold cropGraphAssn
            rw [list_encode_eq h (cropGraph G eMask rayEdges delV)]
            have hmn : (cropGraph G eMask rayEdges delV).m = (cropOrigEPrefix G eMask rayEdges delV G.m).length :=
              cropGraph_m G eMask rayEdges delV
            rw [hmn]
            exact le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) h2) h3)
              (le_of_eq (by ac_rfl))
          sep_apply hent
          sep_entail
        · exact (cropGraph_m G eMask rayEdges delV).symm
  · unfold buildCropGraphCost; push_cast; wr_omega

/-! ## 5. Combined linkable scan module (`nestScanMod`) and non-vacuity -/

/-- One deterministic linkable module containing all Section 10.3 scan procedures:
* `traceSideScan` (Claim 10.A face-side BFS, `O(F + 1)`)
* `markCellEdges`, `extractInnerEdges` (Claim 10.A inner-graph edge mask,
  `O(m + |cells| + ∑|c.edges| + 1)`)
* `ringContactScan` (Lemma 10.3 cycle-radial contact interval scan, `O(|C| + |P| + 1)`)
* `buildCropGraph` (`par:surface-crop` restricted graph builder, `O(G.m + |rayEdges| + 1)`) -/
def nestScanMod : Module String :=
  ⟨[("traceRelaxFlag", fun _ => traceRelaxFlag),
    ("traceSideScan", fun idx => traceSideScan (idx "traceRelaxFlag")),
    ("markCellEdges", fun _ => markCellEdges),
    ("extractInnerEdges", fun idx => extractInnerEdges (idx "markCellEdges")),
    ("ringContactScan", fun _ => ringContactScan),
    ("buildCropGraph", fun _ => buildCropGraph)]⟩

theorem nestScanMod_noRand : nestScanMod.NoRand := by
  unfold nestScanMod; wram_no_rand

end MinorDecomp
