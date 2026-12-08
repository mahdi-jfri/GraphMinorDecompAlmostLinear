module

public import MinorDecomp.Torso.AddChords
public import MinorDecomp.Drivers.SurfaceContract
public import MinorDecomp.Wram.Module
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM base-map chord drawing for Lemma 6.1

This file implements and verifies the linear-time Word-RAM base-map construction of
**Lemma 6.1 (An almost embedded supergraph of the torso)** (Section 6):

> Draw every pair of boundary nodes of non-vortex cells along a boundary arc of its own cell. For
> two attachment vertices choose either arc, and for three choose the arc avoiding the third
> attachment vertex. Distinct such arcs have disjoint interiors. Insert all chords as unmarked
> edges of the map, and mark one copy of each pair, found by bucketing the endpoints.

## Design

1. `mapAddEdge`: `O(1)` in-place `BaseMap.addEdge` on 5 pre-allocated flag arrays
   `(t0, t1, t2, lab, real)` of capacity `cap ≥ F + 4`.
2. `ordFindPorts`: walks the `faceStep`-orbit of `c.face` in `O(faceLength(c.face) + 1)` time to
   locate corners `(x₀, x₁)` (for 2 terminals) or `(x₀, x₁, x₂)` (for 3 terminals) in strictly
   increasing orbit-index order.
3. `ordCellDrawOne`: skips vortex cells (`≥ 4` terminals) and `≤ 1`-terminal non-vortex cells; for
   2-terminal and 3-terminal non-vortex cells, draws 1 or 3 non-real boundary-arc chords via
   `mapAddEdge` and appends their unordered endpoint pairs `(u, v)` and first-flag indices `f` to
   `(candE, candF)`.
4. `mapMarkRealList`: after deduplicating the candidate graph `⟨n, candE⟩` via `incBuild` +
   `simpleShadow` (`wramGraphMod`), marks the 4-flag edge orbit of each surviving representative
   `candF[origE[j]]` real.
5. `ordCellsBuildMap`: puts all pieces together to transform `(R.map, R.cells)` into `M'.encode`
   satisfying every base-map conclusion of Lemma 6.1 in `O(J.n + R.map.F + R.cells.length + 1)`
   time.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## 1. Pure buffer invariant and map lemmas -/

/-- The 5 arrays `(a0, a1, a2, al, ar)` of capacity `cap` store `M : BaseMap` in their first `M.F`
entries. -/
def BaseMapBuf (M : BaseMap) (cap : ℕ) (a0 a1 a2 al ar : List ℕ) : Prop :=
  M.F ≤ cap ∧
  a0.length = cap ∧ a1.length = cap ∧ a2.length = cap ∧ al.length = cap ∧ ar.length = cap ∧
  ∀ z : Fin M.F,
    a0.getD z.1 0 = (M.t0 z).1 ∧
    a1.getD z.1 0 = (M.t1 z).1 ∧
    a2.getD z.1 0 = (M.t2 z).1 ∧
    al.getD z.1 0 = labCode (M.lab z) ∧
    ar.getD z.1 0 = (M.real z).toNat

private lemma list_getD_set_eq {l : List ℕ} {i j v : ℕ} (hi : i < l.length) :
    (l.set i v).getD j 0 = if j = i then v else l.getD j 0 := by
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]
  · rw [ite_eq_right hji]
    by_cases hj : j < l.length
    · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
        List.getElem_set_ne (Ne.symm hji)]
    · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

private lemma getD_eq_getElem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := List.getD_eq_getElem l 0 hi

private lemma labCode_eq_succ_iff {o : Option ℕ} {v : ℕ} :
    labCode o = v + 1 ↔ o = some v := by
  cases o <;> simp [labCode]

/-- Every vertex appearing around a face `f` of a valid `NodeMap` appears on the `faceStep`-orbit
of `f` itself (since `lab (t1 z) = lab z` and `corner_orbit_split` puts either `z` or `t1 z` on
the `faceStep`-orbit of `f`). -/
theorem exists_faceStep_lab_of_appearsAround {M : BaseMap} (hM : M.IsValid) {f : Fin M.F}
    {ports : List ℕ} (happ : M.AppearsAround f ports) {p : ℕ} (hp : p ∈ ports) :
    ∃ k < M.faceLength f, M.lab (M.faceStep^[k] f) = some p := by
  obtain ⟨x, hfx, pos, _, _, hlab⟩ := happ
  rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
  let z : Fin M.F := M.faceStep^[pos ⟨i, hi⟩] x
  have hfz : M.SameFace f z := hfx.trans (M.toMap.sameFace_faceStep_iterate x (pos ⟨i, hi⟩))
  have hlabz : M.lab z = some ports[i] := hlab ⟨i, hi⟩
  rcases hM.isClosed.corner_orbit_split hfz with ⟨horb, _⟩ | ⟨_, horb⟩
  · obtain ⟨k, hk, hkf⟩ := hM.isClosed.exists_lt_faceLength_of_sameFaceOrbit horb
    exact ⟨k, hk, hkf ▸ hlabz⟩
  · obtain ⟨k, hk, hkf⟩ := hM.isClosed.exists_lt_faceLength_of_sameFaceOrbit horb
    exact ⟨k, hk, by rw [hkf, hM.lab_t1, hlabz]⟩

/-- Marking a list of flag representatives real (whose endpoint label pairs are pairwise distinct
and non-loop) preserves `BaseMap.IsValid` and adds exactly those edges to `BaseAdj`. -/
def markRealListFn (M : BaseMap) : List ℕ → BaseMap
  | [] => M
  | f :: fs =>
    if h : f < M.F then markRealListFn (M.markReal ⟨f, h⟩) fs
    else markRealListFn M fs

lemma markRealListFn_F (M : BaseMap) (fs : List ℕ) : (markRealListFn M fs).F = M.F := by
  induction fs generalizing M with
  | nil => rfl
  | cons f fs ih =>
    unfold markRealListFn
    split_ifs <;> exact ih _

lemma markRealListFn_toNodeMap (M : BaseMap) (fs : List ℕ) :
    (markRealListFn M fs).toNodeMap = M.toNodeMap := by
  induction fs generalizing M with
  | nil => rfl
  | cons f fs ih =>
    unfold markRealListFn
    split_ifs <;> exact ih _

private lemma markRealListFn_isValid_and_adj {M : BaseMap} (hM : M.IsValid)
    (fs : List ℕ) (es : List (ℕ × ℕ))
    (hlen : fs.length = es.length)
    (hmatch : ∀ k (_hk : k < fs.length),
      ∃ hf : fs.getD k 0 < M.F,
        let e := es.getD k (0, 0)
        e.1 ≠ e.2 ∧
        ((M.lab ⟨fs.getD k 0, hf⟩ = some e.1 ∧ M.lab (M.t0 ⟨fs.getD k 0, hf⟩) = some e.2) ∨
         (M.lab ⟨fs.getD k 0, hf⟩ = some e.2 ∧ M.lab (M.t0 ⟨fs.getD k 0, hf⟩) = some e.1)))
    (hnd : (es.map fun e => s(e.1, e.2)).Nodup)
    (hfresh : ∀ e ∈ es, ¬ M.BaseAdj e.1 e.2) :
    (markRealListFn M fs).IsValid ∧
    ∀ a b, (markRealListFn M fs).BaseAdj a b ↔ M.BaseAdj a b ∨ ∃ e ∈ es, Joins e a b := by
  induction fs generalizing M es with
  | nil =>
    have hes : es = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hes
    exact ⟨hM, fun a b => by simp [markRealListFn]⟩
  | cons f fs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have hlen' : fs.length = es.length := by simpa using hlen
      have h0 := hmatch 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      have hnd_cons : s(e.1, e.2) ∉ (es.map fun e => s(e.1, e.2)) ∧
          (es.map fun e => s(e.1, e.2)).Nodup :=
        List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
      rcases h0 with ⟨hf, hene, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hfr0 : ¬ M.BaseAdj e.1 e.2 := hfresh e (by simp)
        have hV1 : (M.markReal ⟨f, hf⟩).IsValid :=
          BaseMap.markReal_isValid hM h1 h2 hene hfr0
        have hadj1 : ∀ a b, (M.markReal ⟨f, hf⟩).BaseAdj a b ↔
            M.BaseAdj a b ∨ (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) :=
          BaseMap.markReal_baseAdj_iff hM h1 h2
        have hmatch' : ∀ k (hk : k < fs.length),
            ∃ hf' : fs.getD k 0 < (M.markReal ⟨f, hf⟩).F,
              let e' := es.getD k (0, 0)
              e'.1 ≠ e'.2 ∧
              (((M.markReal ⟨f, hf⟩).lab ⟨fs.getD k 0, hf'⟩ = some e'.1 ∧
                (M.markReal ⟨f, hf⟩).lab ((M.markReal ⟨f, hf⟩).t0 ⟨fs.getD k 0, hf'⟩) = some e'.2) ∨
               ((M.markReal ⟨f, hf⟩).lab ⟨fs.getD k 0, hf'⟩ = some e'.2 ∧
                (M.markReal ⟨f, hf⟩).lab ((M.markReal ⟨f, hf⟩).t0 ⟨fs.getD k 0, hf'⟩) = some e'.1)) :=
          fun k hk => hmatch (k + 1) (by simp; wr_omega)
        have hfresh' : ∀ e' ∈ es, ¬ (M.markReal ⟨f, hf⟩).BaseAdj e'.1 e'.2 := by
          intro e' he' hbad
          rcases (hadj1 e'.1 e'.2).mp hbad with hold | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hfresh e' (List.mem_cons_of_mem e he') hold
          · exact hnd_cons.1 (List.mem_map.mpr ⟨e', he', by rw [h1', h2']⟩)
          · exact hnd_cons.1 (List.mem_map.mpr ⟨e', he', by rw [h1', h2', Sym2.eq_swap]⟩)
        obtain ⟨hVf, hadjf⟩ := ih hV1 es hlen' hmatch' hnd_cons.2 hfresh'
        refine ⟨by simp [markRealListFn, hf]; exact hVf, fun a b => ?_⟩
        simp only [markRealListFn, hf, ↓reduceDIte]
        rw [hadjf, hadj1]
        constructor
        · rintro ((h | h12 | h21) | ⟨e', he', hj⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e, List.mem_cons_self, Or.inl ⟨h12.1.symm, h12.2.symm⟩⟩
          · exact Or.inr ⟨e, List.mem_cons_self, Or.inr ⟨h21.2.symm, h21.1.symm⟩⟩
          · exact Or.inr ⟨e', List.mem_cons_of_mem e he', hj⟩
        · rintro (h | ⟨e', he', hj⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp he' with rfl | he'
            · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
            · exact Or.inr ⟨e', he', hj⟩
      · have hfr0 : ¬ M.BaseAdj e.2 e.1 := fun h => hfresh e (by simp) (h.symm hM)
        have hV1 : (M.markReal ⟨f, hf⟩).IsValid :=
          BaseMap.markReal_isValid hM h1 h2 hene.symm hfr0
        have hadj1 : ∀ a b, (M.markReal ⟨f, hf⟩).BaseAdj a b ↔
            M.BaseAdj a b ∨ (a = e.2 ∧ b = e.1) ∨ (a = e.1 ∧ b = e.2) :=
          BaseMap.markReal_baseAdj_iff hM h1 h2
        have hmatch' : ∀ k (hk : k < fs.length),
            ∃ hf' : fs.getD k 0 < (M.markReal ⟨f, hf⟩).F,
              let e' := es.getD k (0, 0)
              e'.1 ≠ e'.2 ∧
              (((M.markReal ⟨f, hf⟩).lab ⟨fs.getD k 0, hf'⟩ = some e'.1 ∧
                (M.markReal ⟨f, hf⟩).lab ((M.markReal ⟨f, hf⟩).t0 ⟨fs.getD k 0, hf'⟩) = some e'.2) ∨
               ((M.markReal ⟨f, hf⟩).lab ⟨fs.getD k 0, hf'⟩ = some e'.2 ∧
                (M.markReal ⟨f, hf⟩).lab ((M.markReal ⟨f, hf⟩).t0 ⟨fs.getD k 0, hf'⟩) = some e'.1)) :=
          fun k hk => hmatch (k + 1) (by simp; wr_omega)
        have hfresh' : ∀ e' ∈ es, ¬ (M.markReal ⟨f, hf⟩).BaseAdj e'.1 e'.2 := by
          intro e' he' hbad
          rcases (hadj1 e'.1 e'.2).mp hbad with hold | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hfresh e' (List.mem_cons_of_mem e he') hold
          · exact hnd_cons.1 (List.mem_map.mpr ⟨e', he', by rw [h1', h2', Sym2.eq_swap]⟩)
          · exact hnd_cons.1 (List.mem_map.mpr ⟨e', he', by rw [h1', h2']⟩)
        obtain ⟨hVf, hadjf⟩ := ih hV1 es hlen' hmatch' hnd_cons.2 hfresh'
        refine ⟨by simp [markRealListFn, hf]; exact hVf, fun a b => ?_⟩
        simp only [markRealListFn, hf, ↓reduceDIte]
        rw [hadjf, hadj1]
        constructor
        · rintro ((h | h21 | h12) | ⟨e', he', hj⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e, List.mem_cons_self, Or.inr ⟨h21.2.symm, h21.1.symm⟩⟩
          · exact Or.inr ⟨e, List.mem_cons_self, Or.inl ⟨h12.1.symm, h12.2.symm⟩⟩
          · exact Or.inr ⟨e', List.mem_cons_of_mem e he', hj⟩
        · rintro (h | ⟨e', he', hj⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp he' with rfl | he'
            · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
              · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr ⟨e', he', hj⟩

/-! ## 2. `mapAddEdge`: O(1) in-place `BaseMap.addEdge` -/

/-- Add a non-real edge inside a face between corners `x` and `y` in `O(1)` time on pre-allocated
arrays `(t0, t1, t2, lab, real)` of capacity `≥ F + 4`. Returns `F + 4`. -/
wram_def mapAddEdge (t0, t1, t2, lab, real, F, x, y) {
  tx := mem[t1 + x]
  ty := mem[t1 + y]
  lx := mem[lab + x]
  ly := mem[lab + y]
  f0 := F
  f1 := F + 1
  f2 := F + 2
  f3 := F + 3
  mem[t0 + f0] := f1
  mem[t0 + f1] := f0
  mem[t0 + f2] := f3
  mem[t0 + f3] := f2
  mem[t2 + f0] := f2
  mem[t2 + f1] := f3
  mem[t2 + f2] := f0
  mem[t2 + f3] := f1
  mem[t1 + x] := f0
  mem[t1 + tx] := f2
  mem[t1 + y] := f3
  mem[t1 + ty] := f1
  mem[t1 + f0] := x
  mem[t1 + f1] := ty
  mem[t1 + f2] := tx
  mem[t1 + f3] := y
  mem[lab + f0] := lx
  mem[lab + f1] := ly
  mem[lab + f2] := lx
  mem[lab + f3] := ly
  mem[real + f0] := 0
  mem[real + f1] := 0
  mem[real + f2] := 0
  mem[real + f3] := 0
  return F + 4
}

/-- Input bundle for `mapAddEdge`. -/
structure MapAddEdgeInput where
  M : BaseMap
  cap : ℕ
  a0 : List ℕ
  a1 : List ℕ
  a2 : List ℕ
  al : List ℕ
  ar : List ℕ
  x : Fin M.F
  y : Fin M.F

/-- Specification of `mapAddEdge`. -/
def mapAddEdgeSpec (w : ℕ) : Spec MapAddEdgeInput where
  pre := fun s args => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pl : ℕ) (pr : ℕ),
    ⌜args = [p0, p1, p2, pl, pr, s.M.F, s.x.1, s.y.1] ∧
      s.M.IsValid ∧ s.M.SameFaceOrbit s.x s.y ∧ s.x ≠ s.y ∧
      BaseMapBuf s.M s.cap s.a0 s.a1 s.a2 s.al s.ar ∧
      s.M.F + 4 ≤ s.cap ∧ s.cap < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list p0 s.a0 * Assn.list p1 s.a1 * Assn.list p2 s.a2 * Assn.list pl s.al * Assn.list pr s.ar
  post := fun s args ret => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pl : ℕ) (pr : ℕ)
      (a0' : List ℕ) (a1' : List ℕ) (a2' : List ℕ) (al' : List ℕ) (ar' : List ℕ),
    ⌜args = [p0, p1, p2, pl, pr, s.M.F, s.x.1, s.y.1] ∧
      ret = s.M.F + 4 ∧
      BaseMapBuf (s.M.addEdge s.x s.y) s.cap a0' a1' a2' al' ar'⌝ *
    Assn.list p0 a0' * Assn.list p1 a1' * Assn.list p2 a2' * Assn.list pl al' * Assn.list pr ar'

private lemma mapAddEdge_buf_correct {M : BaseMap} (hM : M.IsValid) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {cap : ℕ} {a0 a1 a2 al ar : List ℕ}
    (hbuf : BaseMapBuf M cap a0 a1 a2 al ar) (hcap : M.F + 4 ≤ cap) :
    let tx := (M.t1 x).1
    let ty := (M.t1 y).1
    let lx := labCode (M.lab x)
    let ly := labCode (M.lab y)
    let a0' := (((a0.set M.F (M.F + 1)).set (M.F + 1) M.F).set (M.F + 2) (M.F + 3)).set (M.F + 3) (M.F + 2)
    let a2' := (((a2.set M.F (M.F + 2)).set (M.F + 1) (M.F + 3)).set (M.F + 2) M.F).set (M.F + 3) (M.F + 1)
    let a1' := (((((((a1.set x.1 M.F).set tx (M.F + 2)).set y.1 (M.F + 3)).set ty (M.F + 1)).set
      M.F x.1).set (M.F + 1) ty).set (M.F + 2) tx).set (M.F + 3) y.1
    let al' := (((al.set M.F lx).set (M.F + 1) ly).set (M.F + 2) lx).set (M.F + 3) ly
    let ar' := (((ar.set M.F 0).set (M.F + 1) 0).set (M.F + 2) 0).set (M.F + 3) 0
    BaseMapBuf (M.addEdge x y) cap a0' a1' a2' al' ar' := by
  rcases hbuf with ⟨_, h0, h1, h2, hl, hr, hget⟩
  have hC := hM.isClosed
  have hdist : x ≠ M.t1 x ∧ x ≠ M.t1 y ∧ M.t1 x ≠ y ∧ M.t1 x ≠ M.t1 y ∧ y ≠ M.t1 y := by
    refine ⟨(hC.t1_ne x).symm, ?_, ?_, fun h => hne (hC.t1_injective h), (hC.t1_ne y).symm⟩
    · intro h
      have h1' : M.SameFaceOrbit (M.t0 x) (M.t1 y) :=
        Map.sameFaceOrbit_trans (hC.sameFaceOrbit_t0_iff.mpr (by rw [hC.t0_t0]; exact hxy))
          (hC.sameFaceOrbit_t0_t1 y)
      rw [← h] at h1'
      exact hC.sameFaceOrbit_disjoint_t0 x x ⟨M.toMap.sameFaceOrbit_refl x, h1'⟩
    · intro h; rw [← h] at hxy; exact hC.not_sameFaceOrbit_t1 x hxy
  refine ⟨hcap, by simp [h0], by simp [h1], by simp [h2], by simp [hl], by simp [hr], fun z => ?_⟩
  rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
  · have hu := u.2
    have hgu := hget u
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [list_getD_set_eq, List.length_set, h0, show M.F < cap by wr_omega,
        show M.F + 1 < cap by wr_omega, show M.F + 2 < cap by wr_omega, show M.F + 3 < cap by wr_omega]
      simp only [Map.oldFlag, show u.1 ≠ M.F by wr_omega, show u.1 ≠ M.F + 1 by wr_omega,
        show u.1 ≠ M.F + 2 by wr_omega, show u.1 ≠ M.F + 3 by wr_omega, ↓reduceIte]
      change a0.getD u.1 0 = (M.toMap.extT0 (M.toMap.oldFlag u)).1
      rw [Map.extT0_old]; exact hgu.1
    · simp only [list_getD_set_eq, List.length_set, h1, show x.1 < cap by wr_omega,
        show (M.t1 x).1 < cap by wr_omega, show y.1 < cap by wr_omega, show (M.t1 y).1 < cap by wr_omega,
        show M.F < cap by wr_omega, show M.F + 1 < cap by wr_omega, show M.F + 2 < cap by wr_omega,
        show M.F + 3 < cap by wr_omega]
      simp only [Map.oldFlag, show u.1 ≠ M.F by wr_omega, show u.1 ≠ M.F + 1 by wr_omega,
        show u.1 ≠ M.F + 2 by wr_omega, show u.1 ≠ M.F + 3 by wr_omega, ↓reduceIte]
      by_cases hux : u = x
      · subst hux
        have h1' : u.1 ≠ (M.t1 y).1 := fun h => hdist.2.1 (Fin.ext h)
        have h2' : u.1 ≠ y.1 := fun h => hne (Fin.ext h)
        have h3' : u.1 ≠ (M.t1 u).1 := fun h => hdist.1 (Fin.ext h)
        simp only [h1', h2', h3', ↓reduceIte]
        simp [u.2, Map.newFlag0]
      · by_cases hutx : u = M.t1 x
        · subst hutx
          have h1' : (M.t1 x).1 ≠ (M.t1 y).1 := fun h => hdist.2.2.2.1 (Fin.ext h)
          have h2' : (M.t1 x).1 ≠ y.1 := fun h => hdist.2.2.1 (Fin.ext h)
          simp only [h1', h2', ↓reduceIte]
          simp [(M.t1 x).2, hC.t1_ne x, Map.newFlag2]
        · by_cases huy : u = y
          · subst huy
            have h1' : u.1 ≠ (M.t1 u).1 := fun h => hdist.2.2.2.2 (Fin.ext h)
            simp only [h1', ↓reduceIte]
            simp [u.2, hux, hutx, Map.newFlag3]
          · by_cases huty : u = M.t1 y
            · subst huty
              simp only [↓reduceIte]
              simp [(M.t1 y).2, hux, hutx, huy, Map.newFlag1]
            · have h1' : u.1 ≠ (M.t1 y).1 := fun h => huty (Fin.ext h)
              have h2' : u.1 ≠ y.1 := fun h => huy (Fin.ext h)
              have h3' : u.1 ≠ (M.t1 x).1 := fun h => hutx (Fin.ext h)
              have h4' : u.1 ≠ x.1 := fun h => hux (Fin.ext h)
              simp only [h1', h2', h3', h4', ↓reduceIte]
              simp only [u.2, ↓reduceDIte, hux, hutx, huy, huty, ↓reduceIte]
              exact hgu.2.1
    · simp only [list_getD_set_eq, List.length_set, h2, show M.F < cap by wr_omega,
        show M.F + 1 < cap by wr_omega, show M.F + 2 < cap by wr_omega, show M.F + 3 < cap by wr_omega]
      simp only [Map.oldFlag, show u.1 ≠ M.F by wr_omega, show u.1 ≠ M.F + 1 by wr_omega,
        show u.1 ≠ M.F + 2 by wr_omega, show u.1 ≠ M.F + 3 by wr_omega, ↓reduceIte]
      change a2.getD u.1 0 = (M.toMap.extT2 (M.toMap.oldFlag u)).1
      rw [Map.extT2_old]; exact hgu.2.2.1
    · simp only [list_getD_set_eq, List.length_set, hl, show M.F < cap by wr_omega,
        show M.F + 1 < cap by wr_omega, show M.F + 2 < cap by wr_omega, show M.F + 3 < cap by wr_omega]
      simp only [Map.oldFlag, show u.1 ≠ M.F by wr_omega, show u.1 ≠ M.F + 1 by wr_omega,
        show u.1 ≠ M.F + 2 by wr_omega, show u.1 ≠ M.F + 3 by wr_omega, ↓reduceIte]
      simp only [u.2, ↓reduceDIte]
      exact hgu.2.2.2.1
    · simp only [list_getD_set_eq, List.length_set, hr, show M.F < cap by wr_omega,
        show M.F + 1 < cap by wr_omega, show M.F + 2 < cap by wr_omega, show M.F + 3 < cap by wr_omega]
      simp only [Map.oldFlag, show u.1 ≠ M.F by wr_omega, show u.1 ≠ M.F + 1 by wr_omega,
        show u.1 ≠ M.F + 2 by wr_omega, show u.1 ≠ M.F + 3 by wr_omega, ↓reduceIte]
      simp only [u.2, ↓reduceDIte]
      exact hgu.2.2.2.2
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [list_getD_set_eq, List.length_set, h0, show M.F < cap by wr_omega,
        show M.F + 1 < cap by wr_omega, show M.F + 2 < cap by wr_omega, show M.F + 3 < cap by wr_omega]
      simp [Map.extT0, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
    · simp only [list_getD_set_eq, List.length_set, h1, show x.1 < cap by wr_omega,
        show (M.t1 x).1 < cap by wr_omega, show y.1 < cap by wr_omega, show (M.t1 y).1 < cap by wr_omega,
        show M.F < cap by wr_omega, show M.F + 1 < cap by wr_omega, show M.F + 2 < cap by wr_omega,
        show M.F + 3 < cap by wr_omega]
      simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3, Map.oldFlag]
    · simp only [list_getD_set_eq, List.length_set, h2, show M.F < cap by wr_omega,
        show M.F + 1 < cap by wr_omega, show M.F + 2 < cap by wr_omega, show M.F + 3 < cap by wr_omega]
      simp [Map.extT2, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
    · simp only [list_getD_set_eq, List.length_set, hl, show M.F < cap by wr_omega,
        show M.F + 1 < cap by wr_omega, show M.F + 2 < cap by wr_omega, show M.F + 3 < cap by wr_omega]
      simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
    · simp only [list_getD_set_eq, List.length_set, hr, show M.F < cap by wr_omega,
        show M.F + 1 < cap by wr_omega, show M.F + 2 < cap by wr_omega, show M.F + 3 < cap by wr_omega]
      simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]

set_option maxHeartbeats 800000 in
theorem mapAddEdge_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mapAddEdge) :
    Meets w p f ((mapAddEdgeSpec w).withCost fun _ _ => 220) := by
  sep_enter s with hM hxy hne hbuf hcap hcapFit hw4
  have hbuf' := hbuf
  rcases hbuf with ⟨hFcap, h0, h1, h2, hl, hr, hget⟩
  have htx : s.a1[s.x.1]'(by wr_omega) = (s.M.t1 s.x).1 := by
    rw [← getD_eq_getElem_of_lt]; exact (hget s.x).2.1
  have hty : s.a1[s.y.1]'(by wr_omega) = (s.M.t1 s.y).1 := by
    rw [← getD_eq_getElem_of_lt]; exact (hget s.y).2.1
  have hlx : s.al[s.x.1]'(by wr_omega) = labCode (s.M.lab s.x) := by
    rw [← getD_eq_getElem_of_lt]; exact (hget s.x).2.2.2.1
  have hly : s.al[s.y.1]'(by wr_omega) = labCode (s.M.lab s.y) := by
    rw [← getD_eq_getElem_of_lt]; exact (hget s.y).2.2.2.1
  have hok := mapAddEdge_buf_correct hM hxy hne hbuf' hcap
  have htx_lt : (s.M.t1 s.x).1 < s.cap := by wr_omega
  have hty_lt : (s.M.t1 s.y).1 < s.cap := by wr_omega
  sep_step with htx_eq; rw [htx] at htx_eq; subst htx_eq
  sep_step with hty_eq; rw [hty] at hty_eq; subst hty_eq
  sep_step with hlx_eq; rw [hlx] at hlx_eq; subst hlx_eq
  sep_step with hly_eq; rw [hly] at hly_eq; subst hly_eq
  sep_run

/-! ## 3. `ordFindPorts`: locate 2 or 3 non-vortex cell terminal corners in orbit order -/

/-- Walk the `faceStep`-orbit of `f` (`cur := t1[t0[cur]]`), recording the first corner encountered
for each terminal in `{p0, p1}` (when `kPorts = 2`) or `{p0, p1, p2}` (when `kPorts = 3`) into
`outC[0..kPorts-1]`. Returns `found` (`= kPorts`). -/
wram_def ordFindPorts (t0, t1, lab, f, kPorts, p0, p1, p2, outC) {
  cur := f
  found := 0
  got0 := 0
  got1 := 0
  got2 := 0
  done := 0
  while done == 0 {
    lv := mem[lab + cur]
    if lv == p0 + 1 {
      if got0 == 0 {
        mem[outC + found] := cur
        found := found + 1
        got0 := 1
      }
    }
    if lv == p1 + 1 {
      if got1 == 0 {
        mem[outC + found] := cur
        found := found + 1
        got1 := 1
      }
    }
    if kPorts == 3 {
      if lv == p2 + 1 {
        if got2 == 0 {
          mem[outC + found] := cur
          found := found + 1
          got2 := 1
        }
      }
    }
    cur := mem[t1 + mem[t0 + cur]]
    if cur == f {
      done := 1
    }
  }
  return found
}

/-- Input bundle for `ordFindPorts`. -/
structure OrdFindPortsInput where
  M : BaseMap
  cap : ℕ
  a0 : List ℕ
  a1 : List ℕ
  al : List ℕ
  f : Fin M.F
  ports : List ℕ
  out0 : List ℕ

/-- Postcondition characterizing the 2 or 3 found corners in strictly increasing `faceStep`-index
order around `f`. -/
def FoundPortCorners (M : BaseMap) (f : Fin M.F) (ports : List ℕ) (outL : List ℕ) : Prop :=
  outL.length = 3 ∧
  ∃ js : Fin ports.length → ℕ,
    StrictMono js ∧
    (∀ i : Fin ports.length, js i < M.faceLength f) ∧
    (∀ i : Fin ports.length, outL.getD i.1 0 = (M.faceStep^[js i] f).1) ∧
    (∀ i : Fin ports.length, ∃ v ∈ ports, M.lab (M.faceStep^[js i] f) = some v) ∧
    (∀ p ∈ ports, ∃ i : Fin ports.length, M.lab (M.faceStep^[js i] f) = some p)

/-- Specification of `ordFindPorts`. -/
def ordFindPortsSpec (w : ℕ) : Spec OrdFindPortsInput where
  pre := fun s args => ⨆ (p0p : ℕ) (p1p : ℕ) (plp : ℕ) (pOut : ℕ),
    ⌜args = [p0p, p1p, plp, s.f.1, s.ports.length, s.ports.getD 0 0, s.ports.getD 1 0,
        s.ports.getD 2 0, pOut] ∧
      s.M.IsValid ∧ (s.ports.length = 2 ∨ s.ports.length = 3) ∧
      s.ports.Nodup ∧ s.M.AppearsAround s.f s.ports ∧
      s.M.F ≤ s.cap ∧ s.a0.length = s.cap ∧ s.a1.length = s.cap ∧ s.al.length = s.cap ∧
      (∀ z : Fin s.M.F, s.a0.getD z.1 0 = (s.M.t0 z).1 ∧
        s.a1.getD z.1 0 = (s.M.t1 z).1 ∧ s.al.getD z.1 0 = labCode (s.M.lab z)) ∧
      s.out0.length = 3 ∧
      (∀ p ∈ s.ports, p + 1 < 2 ^ w) ∧ 4 < 2 ^ w ∧ s.cap < 2 ^ w⌝ *
    Assn.list p0p s.a0 * Assn.list p1p s.a1 * Assn.list plp s.al * Assn.list pOut s.out0
  post := fun s args ret => ⨆ (p0p : ℕ) (p1p : ℕ) (plp : ℕ) (pOut : ℕ) (outL : List ℕ),
    ⌜args = [p0p, p1p, plp, s.f.1, s.ports.length, s.ports.getD 0 0, s.ports.getD 1 0,
        s.ports.getD 2 0, pOut] ∧
      ret = s.ports.length ∧
      FoundPortCorners s.M s.f s.ports outL⌝ *
    Assn.list p0p s.a0 * Assn.list p1p s.a1 * Assn.list plp s.al * Assn.list pOut outL

/-- Loop invariant for `ordFindPorts`. -/
private structure FindPortsInv (M : BaseMap) (f : Fin M.F) (ports : List ℕ)
    (step cur found got0 got1 got2 done : ℕ) (outL : List ℕ) : Prop where
  out_len : outL.length = 3
  done_lt : done = 0 ∨ done = 1
  step_le : step ≤ M.faceLength f
  done0_iff : done = 0 ↔ step < M.faceLength f
  cur_eq : cur = (M.faceStep^[step] f).1
  g0_le : got0 ≤ 1
  g1_le : got1 ≤ 1
  g2_le : got2 ≤ 1
  g2_zero : ports.length = 2 → got2 = 0
  found_eq : found = got0 + got1 + got2
  g0_iff : got0 = 1 ↔ ∃ j < step, M.lab (M.faceStep^[j] f) = some (ports.getD 0 0)
  g1_iff : got1 = 1 ↔ ∃ j < step, M.lab (M.faceStep^[j] f) = some (ports.getD 1 0)
  g2_iff : ports.length = 3 → (got2 = 1 ↔ ∃ j < step, M.lab (M.faceStep^[j] f) = some (ports.getD 2 0))
  corners : ∃ js : Fin found → ℕ,
    StrictMono js ∧
    (∀ i : Fin found, js i < step) ∧
    (∀ i : Fin found, outL.getD i.1 0 = (M.faceStep^[js i] f).1) ∧
    (∀ i : Fin found, ∃ idx : Fin ports.length, M.lab (M.faceStep^[js i] f) = some ports[idx]) ∧
    (got0 = 1 → ∃ i : Fin found, M.lab (M.faceStep^[js i] f) = some (ports.getD 0 0)) ∧
    (got1 = 1 → ∃ i : Fin found, M.lab (M.faceStep^[js i] f) = some (ports.getD 1 0)) ∧
    (ports.length = 3 → got2 = 1 → ∃ i : Fin found, M.lab (M.faceStep^[js i] f) = some (ports.getD 2 0))

private lemma findPorts_append_corner {M : BaseMap} {f : Fin M.F} {ports : List ℕ}
    {step found : ℕ} {outL : List ℕ}
    (hout : outL.length = 3) (hf3 : found < 3)
    {js : Fin found → ℕ} (hmono : StrictMono js)
    (hlt : ∀ i : Fin found, js i < step)
    (hget : ∀ i : Fin found, outL.getD i.1 0 = (M.faceStep^[js i] f).1)
    (hmem : ∀ i : Fin found, ∃ idx : Fin ports.length, M.lab (M.faceStep^[js i] f) = some ports[idx])
    {idxNew : Fin ports.length} (hlabNew : M.lab (M.faceStep^[step] f) = some ports[idxNew]) :
    ∃ js' : Fin (found + 1) → ℕ,
      StrictMono js' ∧
      (∀ i : Fin (found + 1), js' i < step + 1) ∧
      (∀ i : Fin (found + 1), (outL.set found (M.faceStep^[step] f).1).getD i.1 0 = (M.faceStep^[js' i] f).1) ∧
      (∀ i : Fin (found + 1), ∃ idx : Fin ports.length, M.lab (M.faceStep^[js' i] f) = some ports[idx]) ∧
      (∀ i : Fin found, js' ⟨i.1, by wr_omega⟩ = js i) ∧
      js' ⟨found, by wr_omega⟩ = step := by
  let js' : Fin (found + 1) → ℕ := fun i =>
    if h : i.1 < found then js ⟨i.1, h⟩ else step
  refine ⟨js', ?_, ?_, ?_, ?_, fun i => by simp [js', i.2], by simp [js']⟩
  · intro a b hab
    change a.1 < b.1 at hab
    by_cases hb : b.1 < found
    · have ha : a.1 < found := lt_trans hab hb
      simp only [js', ha, hb, ↓reduceDIte]
      exact hmono (Fin.mk_lt_mk.mpr hab)
    · have ha : a.1 < found := by wr_omega
      simp only [js', ha, hb, ↓reduceDIte]
      exact hlt ⟨a.1, ha⟩
  · intro i
    by_cases hi : i.1 < found
    · simp only [js', hi, ↓reduceDIte]; have := hlt ⟨i.1, hi⟩; wr_omega
    · simp only [js', hi, ↓reduceDIte]; wr_omega
  · intro i
    rw [list_getD_set_eq (by wr_omega)]
    by_cases hi : i.1 < found
    · have hne : i.1 ≠ found := by wr_omega
      simp only [hne, ↓reduceIte, js', hi, ↓reduceDIte]
      exact hget ⟨i.1, hi⟩
    · have heq : i.1 = found := by wr_omega
      simp only [heq, ↓reduceIte, js', lt_self_iff_false, ↓reduceDIte]
  · intro i
    by_cases hi : i.1 < found
    · simp only [js', hi, ↓reduceDIte]; exact hmem ⟨i.1, hi⟩
    · simp only [js', hi, ↓reduceDIte]; exact ⟨idxNew, hlabNew⟩

private lemma findPorts_next_done {M : BaseMap} (hM : M.IsValid) {f : Fin M.F} {step : ℕ}
    (hstep_lt : step < M.faceLength f) {done' : ℕ}
    (hdone_eq : done' = if (M.faceStep^[step + 1] f).1 = f.1 then 1 else 0) :
    (done' = 0 ∨ done' = 1) ∧ (done' = 0 ↔ step + 1 < M.faceLength f) := by
  have hnext_eq_iff : (M.faceStep^[step + 1] f).1 = f.1 ↔ step + 1 = M.faceLength f := by
    constructor
    · intro heq
      have hfin : M.faceStep^[step + 1] f = f := Fin.ext heq
      by_contra hne
      have hlt : step + 1 < M.faceLength f := by wr_omega
      have h0 := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hlt (hM.isClosed.faceLength_pos f)).mp hfin
      wr_omega
    · intro heq
      rw [heq, M.toMap.faceStep_iterate_faceLength f]
  subst hdone_eq
  refine ⟨by split_ifs <;> simp, ?_⟩
  split_ifs with h
  · simp only [false_iff]; have := hnext_eq_iff.mp h; wr_omega
  · simp only [true_iff]; have : step + 1 ≠ M.faceLength f := fun he => h (hnext_eq_iff.mpr he); wr_omega

private lemma findPorts_ports_ne {ports : List ℕ} (hnd : ports.Nodup) {i j : ℕ}
    (hi : i < ports.length) (hj : j < ports.length) (hne : i ≠ j) :
    ports.getD i 0 ≠ ports.getD j 0 := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  intro heq
  have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
  exact hne (congrArg Fin.val this)

/-- Pure step transition for `ordFindPorts`: hit terminal 0. -/
private lemma findPorts_step_hit0 {M : BaseMap} (hM : M.IsValid) {f : Fin M.F} {ports : List ℕ}
    (hlen : ports.length = 2 ∨ ports.length = 3) (hnd : ports.Nodup)
    {step cur found got0 got1 got2 done' : ℕ} {outL : List ℕ}
    (hinv : FindPortsInv M f ports step cur found got0 got1 got2 0 outL)
    (hlv : labCode (M.lab (M.faceStep^[step] f)) = ports.getD 0 0 + 1) (hg0 : got0 = 0)
    (hdone_eq : done' = if (M.faceStep^[step + 1] f).1 = f.1 then 1 else 0) :
    FindPortsInv M f ports (step + 1) (M.faceStep^[step + 1] f).1 (found + 1) 1 got1 got2 done' (outL.set found cur) := by
  have hstep_lt : step < M.faceLength f := hinv.done0_iff.mp rfl
  obtain ⟨hdone_01, hdone_iff⟩ := findPorts_next_done hM hstep_lt hdone_eq
  have hp01 : ports.getD 0 0 ≠ ports.getD 1 0 := findPorts_ports_ne hnd (by wr_omega) (by wr_omega) (by wr_omega)
  have hp02 : ports.length = 3 → ports.getD 0 0 ≠ ports.getD 2 0 := fun h3 =>
    findPorts_ports_ne hnd (by wr_omega) (by wr_omega) (by wr_omega)
  have hlab0 : M.lab (M.faceStep^[step] f) = some (ports.getD 0 0) := labCode_eq_succ_iff.mp hlv
  have hfound_lt : found < 3 := by
    rcases hlen with h2 | h3
    · have := hinv.g2_zero h2; have := hinv.found_eq; have := hinv.g1_le; wr_omega
    · have := hinv.found_eq; have := hinv.g1_le; have := hinv.g2_le; wr_omega
  have hlab_idx : M.lab (M.faceStep^[step] f) = some ports[(⟨0, by wr_omega⟩ : Fin ports.length)] := by
    rw [List.getD_eq_getElem _ _ (show 0 < ports.length by wr_omega)] at hlab0; exact hlab0
  obtain ⟨js, hmono, hjs_lt, hjs_get, hjs_mem, _, hg1_ex, hg2_ex⟩ := hinv.corners
  obtain ⟨js', hmono', hlt', hget', hmem', hold', hnew'⟩ :=
    findPorts_append_corner hinv.out_len hfound_lt hmono hjs_lt hjs_get hjs_mem hlab_idx
  refine ⟨by simp [hinv.out_len], hdone_01, by wr_omega, hdone_iff, rfl, le_rfl, hinv.g1_le, hinv.g2_le,
    hinv.g2_zero, by have := hinv.found_eq; wr_omega, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => ⟨step, by wr_omega, hlab0⟩, fun _ => rfl⟩
  · rw [hinv.g1_iff]
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, by wr_omega, hl⟩
    · rintro ⟨j, hj, hl⟩
      by_cases hjs' : j = step
      · subst hjs'; rw [hlab0] at hl; exact absurd (Option.some.inj hl) hp01
      · exact ⟨j, by wr_omega, hl⟩
  · intro h3; rw [hinv.g2_iff h3]
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, by wr_omega, hl⟩
    · rintro ⟨j, hj, hl⟩
      by_cases hjs' : j = step
      · subst hjs'; rw [hlab0] at hl; exact absurd (Option.some.inj hl) (hp02 h3)
      · exact ⟨j, by wr_omega, hl⟩
  · refine ⟨js', hmono', hlt', ?_, hmem', ?_, ?_, ?_⟩
    · intro i; rw [hinv.cur_eq]; exact hget' i
    · intro _; exact ⟨⟨found, by wr_omega⟩, by rw [hnew']; exact hlab0⟩
    · intro h1; obtain ⟨i, hi⟩ := hg1_ex h1; exact ⟨⟨i.1, by wr_omega⟩, by rw [hold' i]; exact hi⟩
    · intro h3 h2; obtain ⟨i, hi⟩ := hg2_ex h3 h2; exact ⟨⟨i.1, by wr_omega⟩, by rw [hold' i]; exact hi⟩

/-- Pure step transition for `ordFindPorts`: hit terminal 1. -/
private lemma findPorts_step_hit1 {M : BaseMap} (hM : M.IsValid) {f : Fin M.F} {ports : List ℕ}
    (hlen : ports.length = 2 ∨ ports.length = 3) (hnd : ports.Nodup)
    {step cur found got0 got1 got2 done' : ℕ} {outL : List ℕ}
    (hinv : FindPortsInv M f ports step cur found got0 got1 got2 0 outL)
    (hlv : labCode (M.lab (M.faceStep^[step] f)) = ports.getD 1 0 + 1) (hg1 : got1 = 0)
    (hdone_eq : done' = if (M.faceStep^[step + 1] f).1 = f.1 then 1 else 0) :
    FindPortsInv M f ports (step + 1) (M.faceStep^[step + 1] f).1 (found + 1) got0 1 got2 done' (outL.set found cur) := by
  have hstep_lt : step < M.faceLength f := hinv.done0_iff.mp rfl
  obtain ⟨hdone_01, hdone_iff⟩ := findPorts_next_done hM hstep_lt hdone_eq
  have hp01 : ports.getD 0 0 ≠ ports.getD 1 0 := findPorts_ports_ne hnd (by wr_omega) (by wr_omega) (by wr_omega)
  have hp12 : ports.length = 3 → ports.getD 1 0 ≠ ports.getD 2 0 := fun h3 =>
    findPorts_ports_ne hnd (by wr_omega) (by wr_omega) (by wr_omega)
  have hlab1 : M.lab (M.faceStep^[step] f) = some (ports.getD 1 0) := labCode_eq_succ_iff.mp hlv
  have hfound_lt : found < 3 := by
    rcases hlen with h2 | h3
    · have := hinv.g2_zero h2; have := hinv.found_eq; have := hinv.g0_le; wr_omega
    · have := hinv.found_eq; have := hinv.g0_le; have := hinv.g2_le; wr_omega
  have hlab_idx : M.lab (M.faceStep^[step] f) = some ports[(⟨1, by wr_omega⟩ : Fin ports.length)] := by
    rw [List.getD_eq_getElem _ _ (show 1 < ports.length by wr_omega)] at hlab1; exact hlab1
  obtain ⟨js, hmono, hjs_lt, hjs_get, hjs_mem, hg0_ex, _, hg2_ex⟩ := hinv.corners
  obtain ⟨js', hmono', hlt', hget', hmem', hold', hnew'⟩ :=
    findPorts_append_corner hinv.out_len hfound_lt hmono hjs_lt hjs_get hjs_mem hlab_idx
  refine ⟨by simp [hinv.out_len], hdone_01, by wr_omega, hdone_iff, rfl, hinv.g0_le, le_rfl, hinv.g2_le,
    hinv.g2_zero, by have := hinv.found_eq; wr_omega, ?_, ?_, ?_, ?_⟩
  · rw [hinv.g0_iff]
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, by wr_omega, hl⟩
    · rintro ⟨j, hj, hl⟩
      by_cases hjs' : j = step
      · subst hjs'; rw [hlab1] at hl; exact absurd (Option.some.inj hl).symm hp01
      · exact ⟨j, by wr_omega, hl⟩
  · exact ⟨fun _ => ⟨step, by wr_omega, hlab1⟩, fun _ => rfl⟩
  · intro h3; rw [hinv.g2_iff h3]
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, by wr_omega, hl⟩
    · rintro ⟨j, hj, hl⟩
      by_cases hjs' : j = step
      · subst hjs'; rw [hlab1] at hl; exact absurd (Option.some.inj hl) (hp12 h3)
      · exact ⟨j, by wr_omega, hl⟩
  · refine ⟨js', hmono', hlt', ?_, hmem', ?_, ?_, ?_⟩
    · intro i; rw [hinv.cur_eq]; exact hget' i
    · intro h0; obtain ⟨i, hi⟩ := hg0_ex h0; exact ⟨⟨i.1, by wr_omega⟩, by rw [hold' i]; exact hi⟩
    · intro _; exact ⟨⟨found, by wr_omega⟩, by rw [hnew']; exact hlab1⟩
    · intro h3 h2; obtain ⟨i, hi⟩ := hg2_ex h3 h2; exact ⟨⟨i.1, by wr_omega⟩, by rw [hold' i]; exact hi⟩

/-- Pure step transition for `ordFindPorts`: hit terminal 2. -/
private lemma findPorts_step_hit2 {M : BaseMap} (hM : M.IsValid) {f : Fin M.F} {ports : List ℕ}
    (h3 : ports.length = 3) (hnd : ports.Nodup)
    {step cur found got0 got1 got2 done' : ℕ} {outL : List ℕ}
    (hinv : FindPortsInv M f ports step cur found got0 got1 got2 0 outL)
    (hlv : labCode (M.lab (M.faceStep^[step] f)) = ports.getD 2 0 + 1) (hg2 : got2 = 0)
    (hdone_eq : done' = if (M.faceStep^[step + 1] f).1 = f.1 then 1 else 0) :
    FindPortsInv M f ports (step + 1) (M.faceStep^[step + 1] f).1 (found + 1) got0 got1 1 done' (outL.set found cur) := by
  have hstep_lt : step < M.faceLength f := hinv.done0_iff.mp rfl
  obtain ⟨hdone_01, hdone_iff⟩ := findPorts_next_done hM hstep_lt hdone_eq
  have hp02 : ports.getD 0 0 ≠ ports.getD 2 0 := findPorts_ports_ne hnd (by wr_omega) (by wr_omega) (by wr_omega)
  have hp12 : ports.getD 1 0 ≠ ports.getD 2 0 := findPorts_ports_ne hnd (by wr_omega) (by wr_omega) (by wr_omega)
  have hlab2 : M.lab (M.faceStep^[step] f) = some (ports.getD 2 0) := labCode_eq_succ_iff.mp hlv
  have hfound_lt : found < 3 := by
    have := hinv.found_eq; have := hinv.g0_le; have := hinv.g1_le; wr_omega
  have hlab_idx : M.lab (M.faceStep^[step] f) = some ports[(⟨2, by wr_omega⟩ : Fin ports.length)] := by
    rw [List.getD_eq_getElem _ _ (show 2 < ports.length by wr_omega)] at hlab2; exact hlab2
  obtain ⟨js, hmono, hjs_lt, hjs_get, hjs_mem, hg0_ex, hg1_ex, _⟩ := hinv.corners
  obtain ⟨js', hmono', hlt', hget', hmem', hold', hnew'⟩ :=
    findPorts_append_corner hinv.out_len hfound_lt hmono hjs_lt hjs_get hjs_mem hlab_idx
  refine ⟨by simp [hinv.out_len], hdone_01, by wr_omega, hdone_iff, rfl, hinv.g0_le, hinv.g1_le, le_rfl,
    fun h2 => by wr_omega, by have := hinv.found_eq; wr_omega, ?_, ?_, ?_, ?_⟩
  · rw [hinv.g0_iff]
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, by wr_omega, hl⟩
    · rintro ⟨j, hj, hl⟩
      by_cases hjs' : j = step
      · subst hjs'; rw [hlab2] at hl; exact absurd (Option.some.inj hl).symm hp02
      · exact ⟨j, by wr_omega, hl⟩
  · rw [hinv.g1_iff]
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, by wr_omega, hl⟩
    · rintro ⟨j, hj, hl⟩
      by_cases hjs' : j = step
      · subst hjs'; rw [hlab2] at hl; exact absurd (Option.some.inj hl).symm hp12
      · exact ⟨j, by wr_omega, hl⟩
  · intro _; exact ⟨fun _ => ⟨step, by wr_omega, hlab2⟩, fun _ => rfl⟩
  · refine ⟨js', hmono', hlt', ?_, hmem', ?_, ?_, ?_⟩
    · intro i; rw [hinv.cur_eq]; exact hget' i
    · intro h0; obtain ⟨i, hi⟩ := hg0_ex h0; exact ⟨⟨i.1, by wr_omega⟩, by rw [hold' i]; exact hi⟩
    · intro h1; obtain ⟨i, hi⟩ := hg1_ex h1; exact ⟨⟨i.1, by wr_omega⟩, by rw [hold' i]; exact hi⟩
    · intro _ _; exact ⟨⟨found, by wr_omega⟩, by rw [hnew']; exact hlab2⟩

/-- Pure step transition for `ordFindPorts`: no new terminal found at `step`. -/
private lemma findPorts_step_miss {M : BaseMap} (hM : M.IsValid) {f : Fin M.F} {ports : List ℕ}
    {step cur found got0 got1 got2 done' : ℕ} {outL : List ℕ}
    (hinv : FindPortsInv M f ports step cur found got0 got1 got2 0 outL)
    (hnot0 : ¬ (labCode (M.lab (M.faceStep^[step] f)) = ports.getD 0 0 + 1 ∧ got0 = 0))
    (hnot1 : ¬ (labCode (M.lab (M.faceStep^[step] f)) = ports.getD 1 0 + 1 ∧ got1 = 0))
    (hnot2 : ¬ (ports.length = 3 ∧ labCode (M.lab (M.faceStep^[step] f)) = ports.getD 2 0 + 1 ∧ got2 = 0))
    (hdone_eq : done' = if (M.faceStep^[step + 1] f).1 = f.1 then 1 else 0) :
    FindPortsInv M f ports (step + 1) (M.faceStep^[step + 1] f).1 found got0 got1 got2 done' outL := by
  have hstep_lt : step < M.faceLength f := hinv.done0_iff.mp rfl
  obtain ⟨hdone_01, hdone_iff⟩ := findPorts_next_done hM hstep_lt hdone_eq
  obtain ⟨js, hmono, hjs_lt, hjs_get, hjs_mem, hg0_ex, hg1_ex, hg2_ex⟩ := hinv.corners
  refine ⟨hinv.out_len, hdone_01, by wr_omega, hdone_iff, rfl, hinv.g0_le, hinv.g1_le, hinv.g2_le,
    hinv.g2_zero, hinv.found_eq, ?_, ?_, ?_, ?_⟩
  · rw [hinv.g0_iff]
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, by wr_omega, hl⟩
    · rintro ⟨j, hj, hl⟩
      by_cases hjs' : j = step
      · subst j
        have hcode : labCode (M.lab (M.faceStep^[step] f)) = ports.getD 0 0 + 1 := by rw [hl]; rfl
        have hg0_ne : got0 ≠ 0 := fun hg0 => hnot0 ⟨hcode, hg0⟩
        have hg0_1 : got0 = 1 := by have := hinv.g0_le; wr_omega
        exact hinv.g0_iff.mp hg0_1
      · exact ⟨j, by wr_omega, hl⟩
  · rw [hinv.g1_iff]
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, by wr_omega, hl⟩
    · rintro ⟨j, hj, hl⟩
      by_cases hjs' : j = step
      · subst j
        have hcode : labCode (M.lab (M.faceStep^[step] f)) = ports.getD 1 0 + 1 := by rw [hl]; rfl
        have hg1_ne : got1 ≠ 0 := fun hg1 => hnot1 ⟨hcode, hg1⟩
        have hg1_1 : got1 = 1 := by have := hinv.g1_le; wr_omega
        exact hinv.g1_iff.mp hg1_1
      · exact ⟨j, by wr_omega, hl⟩
  · intro h3; rw [hinv.g2_iff h3]
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, by wr_omega, hl⟩
    · rintro ⟨j, hj, hl⟩
      by_cases hjs' : j = step
      · subst j
        have hcode : labCode (M.lab (M.faceStep^[step] f)) = ports.getD 2 0 + 1 := by rw [hl]; rfl
        have hg2_ne : got2 ≠ 0 := fun hg2 => hnot2 ⟨h3, hcode, hg2⟩
        have hg2_1 : got2 = 1 := by have := hinv.g2_le; wr_omega
        exact (hinv.g2_iff h3).mp hg2_1
      · exact ⟨j, by wr_omega, hl⟩
  · exact ⟨js, hmono, fun i => by have := hjs_lt i; wr_omega, hjs_get, hjs_mem, hg0_ex, hg1_ex, hg2_ex⟩

private lemma findPorts_finish_pure {M : BaseMap} (hM : M.IsValid) {f : Fin M.F} {ports : List ℕ}
    (hlen : ports.length = 2 ∨ ports.length = 3) (happ : M.AppearsAround f ports)
    {step cur found got0 got1 got2 : ℕ} {outL : List ℕ}
    (hinv : FindPortsInv M f ports step cur found got0 got1 got2 1 outL) :
    found = ports.length ∧ FoundPortCorners M f ports outL := by
  have hstep_eq : step = M.faceLength f := by
    have hnot : ¬ step < M.faceLength f := fun h => by
      have := hinv.done0_iff.mpr h; wr_omega
    have := hinv.step_le; wr_omega
  have hp0_mem : ports.getD 0 0 ∈ ports := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have hp1_mem : ports.getD 1 0 ∈ ports := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have hg0 : got0 = 1 := hinv.g0_iff.mpr (hstep_eq ▸ exists_faceStep_lab_of_appearsAround hM happ hp0_mem)
  have hg1 : got1 = 1 := hinv.g1_iff.mpr (hstep_eq ▸ exists_faceStep_lab_of_appearsAround hM happ hp1_mem)
  have hfound_eq : found = ports.length := by
    rcases hlen with h2 | h3
    · have := hinv.g2_zero h2; have := hinv.found_eq; wr_omega
    · have hp2_mem : ports.getD 2 0 ∈ ports := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
      have hg2 : got2 = 1 := (hinv.g2_iff h3).mpr (hstep_eq ▸ exists_faceStep_lab_of_appearsAround hM happ hp2_mem)
      have := hinv.found_eq; wr_omega
  obtain ⟨js, hmono, hjs_lt, hjs_get, hjs_mem, hg0_ex, hg1_ex, hg2_ex⟩ := hinv.corners
  let js' : Fin ports.length → ℕ := fun i => js ⟨i.1, hfound_eq ▸ i.2⟩
  refine ⟨hfound_eq, hinv.out_len, js', fun a b hab => hmono (Fin.mk_lt_mk.mpr hab),
    fun i => hstep_eq ▸ hjs_lt ⟨i.1, hfound_eq ▸ i.2⟩,
    fun i => hjs_get ⟨i.1, hfound_eq ▸ i.2⟩,
    fun i => let ⟨idx, hi⟩ := hjs_mem ⟨i.1, hfound_eq ▸ i.2⟩; ⟨ports[idx], List.getElem_mem idx.2, hi⟩,
    fun p hp => ?_⟩
  rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ (ports.length = 3 ∧ k = 2) := by wr_omega
  rcases hk_cases with rfl | rfl | ⟨h3, rfl⟩
  · obtain ⟨i, hi⟩ := hg0_ex hg0
    refine ⟨⟨i.1, hfound_eq ▸ i.2⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hk] at hi; exact hi
  · obtain ⟨i, hi⟩ := hg1_ex hg1
    refine ⟨⟨i.1, hfound_eq ▸ i.2⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hk] at hi; exact hi
  · have hp2_mem : ports.getD 2 0 ∈ ports := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
    have hg2 : got2 = 1 := (hinv.g2_iff h3).mpr (hstep_eq ▸ exists_faceStep_lab_of_appearsAround hM happ hp2_mem)
    obtain ⟨i, hi⟩ := hg2_ex h3 hg2
    refine ⟨⟨i.1, hfound_eq ▸ i.2⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hk] at hi; exact hi

set_option maxHeartbeats 1200000 in
theorem ordFindPorts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ordFindPorts) :
    Meets w p f ((ordFindPortsSpec w).withCost fun s _ => 140 * s.M.faceLength s.f + 50) := by
  sep_enter s with hM hlen hnd happ hFcap ha0 ha1 hal hget hout0 hpfit hw4 hcapFit
  have hLpos : 0 < s.M.faceLength s.f := hM.isClosed.faceLength_pos s.f
  have hp0_fit : s.ports.getD 0 0 + 1 < 2 ^ w := hpfit _ (by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
  have hp1_fit : s.ports.getD 1 0 + 1 < 2 ^ w := hpfit _ (by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
  have hp2_fit : s.ports.length = 3 → s.ports.getD 2 0 + 1 < 2 ^ w := fun h3 => hpfit _ (by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hinv0 : FindPortsInv s.M s.f s.ports 0 s.f.1 0 0 0 0 0 s.out0 :=
    ⟨hout0, Or.inl rfl, Nat.zero_le _, ⟨fun _ => hLpos, fun _ => rfl⟩, rfl,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ => rfl, rfl,
      ⟨fun h => by wr_omega, fun ⟨j, hj, _⟩ => by wr_omega⟩,
      ⟨fun h => by wr_omega, fun ⟨j, hj, _⟩ => by wr_omega⟩,
      fun _ => ⟨fun h => by wr_omega, fun ⟨j, hj, _⟩ => by wr_omega⟩,
      ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun h => by wr_omega, fun h => by wr_omega, fun _ h => by wr_omega⟩⟩
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ) =>
      (⟨[p0p, p1p, plp, s.f.1, s.ports.length, s.ports.getD 0 0, s.ports.getD 1 0, s.ports.getD 2 0, pOut,
         st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2],
        FindPortsInv s.M s.f s.ports st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1,
        140 * (s.M.faceLength s.f - st.1) + 20,
        [Assn.list p0p s.a0, Assn.list p1p s.a1, Assn.list plp s.al, Assn.list pOut st.2.2.2.2.2.2.2.1]⟩ : SInv))
    (fun st => s.M.faceLength s.f - st.1)
    from (0, s.f.1, 0, 0, 0, 0, 0, s.out0, 0)
    with ⟨step, cur, found, got0, got1, got2, done, outL, lv0⟩
  · subst hcond
    have hstep_lt : step < s.M.faceLength s.f := hinv.done0_iff.mp rfl
    have hcur_eq : cur = (s.M.faceStep^[step] s.f).1 := hinv.cur_eq
    wr_set z : Fin s.M.F := s.M.faceStep^[step] s.f
    have hcur_lt : cur < s.cap := by rw [hcur_eq]; exact lt_of_lt_of_le z.2 hFcap
    have hlv_el : s.al[cur]'(by wr_omega) = labCode (s.M.lab z) := by
      rw [← getD_eq_getElem_of_lt, hcur_eq]; exact (hget z).2.2
    have ht0_el : s.a0[cur]'(by wr_omega) = (s.M.t0 z).1 := by
      rw [← getD_eq_getElem_of_lt, hcur_eq]; exact (hget z).1
    have ht0_lt : (s.M.t0 z).1 < s.cap := lt_of_lt_of_le (s.M.t0 z).2 hFcap
    have ht1_el : s.a1[(s.M.t0 z).1]'(by wr_omega) = (s.M.faceStep z).1 := by
      rw [← getD_eq_getElem_of_lt]; exact (hget (s.M.t0 z)).2.1
    have hnext_eq : (s.M.faceStep z).1 = (s.M.faceStep^[step + 1] s.f).1 := by
      rw [Function.iterate_succ_apply']
    have hstep_dec : s.M.faceLength s.f - (step + 1) < s.M.faceLength s.f - step := by wr_omega
    have hp01_ne : s.ports.getD 0 0 ≠ s.ports.getD 1 0 :=
      findPorts_ports_ne hnd (by wr_omega) (by wr_omega) (by wr_omega)
    have hp02_ne : s.ports.length = 3 → s.ports.getD 0 0 ≠ s.ports.getD 2 0 := fun h3 =>
      findPorts_ports_ne hnd (by wr_omega) (by wr_omega) (by wr_omega)
    have hp12_ne : s.ports.length = 3 → s.ports.getD 1 0 ≠ s.ports.getD 2 0 := fun h3 =>
      findPorts_ports_ne hnd (by wr_omega) (by wr_omega) (by wr_omega)
    have hout_l : outL.length = 3 := hinv.out_len
    have hfound_le : found ≤ 3 := by
      have := hinv.found_eq; have := hinv.g0_le; have := hinv.g1_le; have := hinv.g2_le; wr_omega
    -- Read `lv := mem[lab + cur]` and step through the 3 terminal checks.
    sep_step with hlv_eq; rw [hlv_el] at hlv_eq; subst hlv_eq
    sep_step -- if lv == p0 + 1
    · sep_step -- if got0 == 0
      · have hfound_lt : found < 3 := by
          have := hinv.found_eq; have := hinv.g1_le; have := hinv.g2_le; wr_omega
        sep_step; sep_step; sep_step; sep_step; sep_step -- 2 reassocs + store + found++ + got0:=1
        sep_step -- if lv == p1 + 1 (auto-false via hp01_ne) -> hcond_2
        sep_step -- nop
        sep_step -- if kPorts == 3 -> hcond_3
        · have hp02' := hp02_ne hcond_3
          sep_step -- if lv == p2 + 1 (auto-false via hp02') -> hcond_4
          sep_step -- nop
          sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
          sep_step -- if cur == f -> hcond_5
          · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found + 1, 1, got1, got2, 1, outL.set found cur, labCode (s.M.lab z))
            exact findPorts_step_hit0 hM hlen hnd hinv hcond hcond_1 (done' := 1) (by simp only [hcond_5, ↓reduceIte])
          · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found + 1, 1, got1, got2, 0, outL.set found cur, labCode (s.M.lab z))
            exact findPorts_step_hit0 hM hlen hnd hinv hcond hcond_1 (done' := 0) (by simp only [hcond_5, ↓reduceIte])
        · sep_step -- nop
          sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
          sep_step -- if cur == f -> hcond_4
          · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found + 1, 1, got1, got2, 1, outL.set found cur, labCode (s.M.lab z))
            exact findPorts_step_hit0 hM hlen hnd hinv hcond hcond_1 (done' := 1) (by simp only [hcond_4, ↓reduceIte])
          · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found + 1, 1, got1, got2, 0, outL.set found cur, labCode (s.M.lab z))
            exact findPorts_step_hit0 hM hlen hnd hinv hcond hcond_1 (done' := 0) (by simp only [hcond_4, ↓reduceIte])
      · sep_step -- nop (got0 ≠ 0)
        have hnot0 : ¬ (labCode (s.M.lab z) = s.ports.getD 0 0 + 1 ∧ got0 = 0) := fun h => hcond_1 h.2
        have hnot1 : ¬ (labCode (s.M.lab z) = s.ports.getD 1 0 + 1 ∧ got1 = 0) := fun h =>
          hp01_ne (Nat.succ.inj (hcond.symm.trans h.1))
        have hnot2 : ¬ (s.ports.length = 3 ∧ labCode (s.M.lab z) = s.ports.getD 2 0 + 1 ∧ got2 = 0) := fun h =>
          hp02_ne h.1 (Nat.succ.inj (hcond.symm.trans h.2.1))
        sep_step -- if lv == p1 + 1 (auto-false via hp01_ne) -> hcond_2
        sep_step -- nop
        sep_step -- if kPorts == 3 -> hcond_3
        · have hp02' := hp02_ne hcond_3
          sep_step -- if lv == p2 + 1 (auto-false via hp02') -> hcond_4
          sep_step -- nop
          sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
          sep_step -- if cur == f -> hcond_5
          · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 1, outL, labCode (s.M.lab z))
            exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 1) (by simp only [hcond_5, ↓reduceIte])
          · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 0, outL, labCode (s.M.lab z))
            exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 0) (by simp only [hcond_5, ↓reduceIte])
        · sep_step -- nop
          sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
          sep_step -- if cur == f -> hcond_4
          · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 1, outL, labCode (s.M.lab z))
            exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 1) (by simp only [hcond_4, ↓reduceIte])
          · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 0, outL, labCode (s.M.lab z))
            exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 0) (by simp only [hcond_4, ↓reduceIte])
    · sep_step -- nop (lv ≠ p0 + 1)
      have hnot0 : ¬ (labCode (s.M.lab z) = s.ports.getD 0 0 + 1 ∧ got0 = 0) := fun h => hcond h.1
      sep_step -- if lv == p1 + 1 -> hcond_1
      · sep_step -- if got1 == 0 -> hcond_2
        · have hfound_lt : found < 3 := by
            have := hinv.found_eq; have := hinv.g0_le; have := hinv.g2_le; wr_omega
          sep_step; sep_step; sep_step; sep_step; sep_step -- 2 reassocs + store + found++ + got1:=1
          sep_step -- if kPorts == 3 -> hcond_3
          · have hp12' := hp12_ne hcond_3
            sep_step -- if lv == p2 + 1 (auto-false via hp12') -> hcond_4
            sep_step -- nop
            sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
            sep_step -- if cur == f -> hcond_5
            · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found + 1, got0, 1, got2, 1, outL.set found cur, labCode (s.M.lab z))
              exact findPorts_step_hit1 hM hlen hnd hinv hcond_1 hcond_2 (done' := 1) (by simp only [hcond_5, ↓reduceIte])
            · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found + 1, got0, 1, got2, 0, outL.set found cur, labCode (s.M.lab z))
              exact findPorts_step_hit1 hM hlen hnd hinv hcond_1 hcond_2 (done' := 0) (by simp only [hcond_5, ↓reduceIte])
          · sep_step -- nop
            sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
            sep_step -- if cur == f -> hcond_4
            · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found + 1, got0, 1, got2, 1, outL.set found cur, labCode (s.M.lab z))
              exact findPorts_step_hit1 hM hlen hnd hinv hcond_1 hcond_2 (done' := 1) (by simp only [hcond_4, ↓reduceIte])
            · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found + 1, got0, 1, got2, 0, outL.set found cur, labCode (s.M.lab z))
              exact findPorts_step_hit1 hM hlen hnd hinv hcond_1 hcond_2 (done' := 0) (by simp only [hcond_4, ↓reduceIte])
        · sep_step -- nop (got1 ≠ 0)
          have hnot1 : ¬ (labCode (s.M.lab z) = s.ports.getD 1 0 + 1 ∧ got1 = 0) := fun h => hcond_2 h.2
          have hnot2 : ¬ (s.ports.length = 3 ∧ labCode (s.M.lab z) = s.ports.getD 2 0 + 1 ∧ got2 = 0) := fun h =>
            hp12_ne h.1 (Nat.succ.inj (hcond_1.symm.trans h.2.1))
          sep_step -- if kPorts == 3 -> hcond_3
          · have hp12' := hp12_ne hcond_3
            sep_step -- if lv == p2 + 1 (auto-false via hp12') -> hcond_4
            sep_step -- nop
            sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
            sep_step -- if cur == f -> hcond_5
            · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 1, outL, labCode (s.M.lab z))
              exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 1) (by simp only [hcond_5, ↓reduceIte])
            · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 0, outL, labCode (s.M.lab z))
              exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 0) (by simp only [hcond_5, ↓reduceIte])
          · sep_step -- nop
            sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
            sep_step -- if cur == f -> hcond_4
            · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 1, outL, labCode (s.M.lab z))
              exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 1) (by simp only [hcond_4, ↓reduceIte])
            · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 0, outL, labCode (s.M.lab z))
              exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 0) (by simp only [hcond_4, ↓reduceIte])
      · sep_step -- nop (lv ≠ p1 + 1)
        have hnot1 : ¬ (labCode (s.M.lab z) = s.ports.getD 1 0 + 1 ∧ got1 = 0) := fun h => hcond_1 h.1
        sep_step -- if kPorts == 3 -> hcond_2
        · have hp2_f := hp2_fit hcond_2
          sep_step -- if lv == p2 + 1 -> hcond_3
          · sep_step -- if got2 == 0 -> hcond_4
            · have hfound_lt : found < 3 := by
                have := hinv.found_eq; have := hinv.g0_le; have := hinv.g1_le; wr_omega
              sep_step; sep_step; sep_step; sep_step; sep_step -- 2 reassocs + store + found++ + got2:=1
              sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
              sep_step -- if cur == f -> hcond_5
              · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found + 1, got0, got1, 1, 1, outL.set found cur, labCode (s.M.lab z))
                exact findPorts_step_hit2 hM hcond_2 hnd hinv hcond_3 hcond_4 (done' := 1) (by simp only [hcond_5, ↓reduceIte])
              · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found + 1, got0, got1, 1, 0, outL.set found cur, labCode (s.M.lab z))
                exact findPorts_step_hit2 hM hcond_2 hnd hinv hcond_3 hcond_4 (done' := 0) (by simp only [hcond_5, ↓reduceIte])
            · sep_step -- nop (got2 ≠ 0)
              have hnot2 : ¬ (s.ports.length = 3 ∧ labCode (s.M.lab z) = s.ports.getD 2 0 + 1 ∧ got2 = 0) :=
                fun h => hcond_4 h.2.2
              sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
              sep_step -- if cur == f -> hcond_5
              · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 1, outL, labCode (s.M.lab z))
                exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 1) (by simp only [hcond_5, ↓reduceIte])
              · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 0, outL, labCode (s.M.lab z))
                exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 0) (by simp only [hcond_5, ↓reduceIte])
          · sep_step -- nop (lv ≠ p2 + 1)
            have hnot2 : ¬ (s.ports.length = 3 ∧ labCode (s.M.lab z) = s.ports.getD 2 0 + 1 ∧ got2 = 0) :=
              fun h => hcond_3 h.2.1
            sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
            sep_step -- if cur == f -> hcond_4
            · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 1, outL, labCode (s.M.lab z))
              exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 1) (by simp only [hcond_4, ↓reduceIte])
            · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 0, outL, labCode (s.M.lab z))
              exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 0) (by simp only [hcond_4, ↓reduceIte])
        · sep_step -- nop (kPorts ≠ 3)
          have hnot2 : ¬ (s.ports.length = 3 ∧ labCode (s.M.lab z) = s.ports.getD 2 0 + 1 ∧ got2 = 0) :=
            fun h => hcond_2 h.1
          sep_step with hcur1; simp only [ht0_el, ht1_el, hnext_eq] at hcur1; subst hcur1
          sep_step -- if cur == f -> hcond_3
          · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 1, outL, labCode (s.M.lab z))
            exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 1) (by simp only [hcond_3, ↓reduceIte])
          · sep_step; sep_exists (step + 1, (s.M.faceStep^[step + 1] s.f).1, found, got0, got1, got2, 0, outL, labCode (s.M.lab z))
            exact findPorts_step_miss hM hinv hnot0 hnot1 hnot2 (done' := 0) (by simp only [hcond_3, ↓reduceIte])
  · -- Loop exit: `done ≠ 0`, so `done = 1`.
    have hdone1 : done = 1 := by rcases hinv.done_lt with h0 | h1; exact absurd h0 hcond; exact h1
    subst hdone1
    have hstep_le := hinv.step_le
    obtain ⟨hf_eq, hcorners⟩ := findPorts_finish_pure hM hlen happ hinv
    sep_run

/-! ## 4. Pure 1-cell and multi-cell chord-drawing invariant (`OrdDrawn`) -/

set_option maxHeartbeats 800000 in
/-- Pure specification of adding 1 chord (for 2 terminals) or 3 boundary-arc chords (for 3
terminals) inside a single non-vortex cell's face `f`, without marking any edge real yet. -/
theorem fill_ordinaryCell_raw {M : BaseMap} (hM : M.IsValid) (hreal0 : ∀ z, M.real z = false)
    {f : Fin M.F} {ports : List ℕ} (hnd : ports.Nodup) (hlen : ports.length = 2 ∨ ports.length = 3)
    {outL : List ℕ} (hfc : FoundPortCorners M f ports outL) :
    let x0 := outL.getD 0 0
    let x1 := outL.getD 1 0
    let x2 := outL.getD 2 0
    ∃ (hx0 : x0 < M.F) (hx1 : x1 < M.F),
      M.SameFaceOrbit ⟨x0, hx0⟩ ⟨x1, hx1⟩ ∧ (⟨x0, hx0⟩ : Fin M.F) ≠ ⟨x1, hx1⟩ ∧
      ∃ u0 u1, M.lab ⟨x0, hx0⟩ = some u0 ∧ M.lab ⟨x1, hx1⟩ = some u1 ∧ u0 ≠ u1 ∧
      let M₁ := M.addEdge ⟨x0, hx0⟩ ⟨x1, hx1⟩
      (ports.length = 2 →
        M₁.F = M.F + 4 ∧ M₁.IsValid ∧ (∀ z, M₁.real z = false) ∧
        M₁.eulerChar = M.eulerChar ∧ (M₁.IsOrientable ↔ M.IsOrientable) ∧
        (∀ v, M₁.IsNode v ↔ M.IsNode v) ∧
        M₁.lab M.toMap.newFlag0 = some u0 ∧ M₁.lab (M₁.t0 M.toMap.newFlag0) = some u1 ∧
        (∀ a b, a ≠ b → (Joins (u0, u1) a b ↔ a ∈ ports ∧ b ∈ ports)) ∧
        ∀ z : Fin M.F, ¬ M.SameFace f z →
          M₁.lab (M.toMap.oldFlag z) = M.lab z ∧
          M₁.faceStep (M.toMap.oldFlag z) = M.toMap.oldFlag (M.faceStep z) ∧
          M₁.faceLength (M.toMap.oldFlag z) = M.faceLength z ∧
          (∀ ω, M.AppearsAround z ω → M₁.AppearsAround (M.toMap.oldFlag z) ω) ∧
          (∀ w : Fin M.F, M₁.SameFace (M.toMap.oldFlag z) (M.toMap.oldFlag w) ↔ M.SameFace z w)) ∧
      (ports.length = 3 →
        ∃ (hx2 : x2 < M.F) (u2 : ℕ),
          M.lab ⟨x2, hx2⟩ = some u2 ∧ u1 ≠ u2 ∧ u2 ≠ u0 ∧
          let y1 : Fin M₁.F := M.toMap.oldFlag ⟨x1, hx1⟩
          let y2 : Fin M₁.F := M.toMap.oldFlag ⟨x2, hx2⟩
          let y0 : Fin M₁.F := M.toMap.newFlag2
          M₁.SameFaceOrbit y1 y2 ∧ y1 ≠ y2 ∧
          let M₂ := M₁.addEdge y1 y2
          let z2 : Fin M₂.F := M₁.toMap.oldFlag y2
          let z0 : Fin M₂.F := M₁.toMap.oldFlag y0
          M₂.SameFaceOrbit z2 z0 ∧ z2 ≠ z0 ∧
          let M₃ := M₂.addEdge z2 z0
          M₃.F = M.F + 12 ∧ M₃.IsValid ∧ (∀ z, M₃.real z = false) ∧
          M₃.eulerChar = M.eulerChar ∧ (M₃.IsOrientable ↔ M.IsOrientable) ∧
          (∀ v, M₃.IsNode v ↔ M.IsNode v) ∧
          M₃.lab ⟨M.F, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩ = some u0 ∧
          M₃.lab (M₃.t0 ⟨M.F, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩) = some u1 ∧
          M₃.lab ⟨M.F + 4, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩ = some u1 ∧
          M₃.lab (M₃.t0 ⟨M.F + 4, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩) = some u2 ∧
          M₃.lab ⟨M.F + 8, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩ = some u2 ∧
          M₃.lab (M₃.t0 ⟨M.F + 8, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩) = some u0 ∧
          (∀ a b, a ≠ b →
            ((Joins (u0, u1) a b ∨ Joins (u1, u2) a b ∨ Joins (u2, u0) a b) ↔ a ∈ ports ∧ b ∈ ports)) ∧
          ∀ z : Fin M.F, ¬ M.SameFace f z →
            M₃.lab ⟨z.1, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩ = M.lab z ∧
            M₃.faceStep ⟨z.1, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩ =
              ⟨(M.faceStep z).1, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩ ∧
            M₃.faceLength ⟨z.1, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩ = M.faceLength z ∧
            (∀ ω, M.AppearsAround z ω →
              M₃.AppearsAround ⟨z.1, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩ ω) ∧
            (∀ w : Fin M.F,
              M₃.SameFace ⟨z.1, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩
                ⟨w.1, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩ ↔ M.SameFace z w)) := by
  rcases hfc with ⟨_, js, hmono, hjs_lt, hjs_get, hjs_mem, hports_cov⟩
  have hC := hM.isClosed
  have hi0 : 0 < ports.length := by wr_omega
  have hi1 : 1 < ports.length := by wr_omega
  let c0 : Fin M.F := M.faceStep^[js ⟨0, hi0⟩] f
  let c1 : Fin M.F := M.faceStep^[js ⟨1, hi1⟩] f
  have hx0_eq : outL.getD 0 0 = c0.1 := hjs_get ⟨0, hi0⟩
  have hx1_eq : outL.getD 1 0 = c1.1 := hjs_get ⟨1, hi1⟩
  have hx0 : outL.getD 0 0 < M.F := hx0_eq ▸ c0.2
  have hx1 : outL.getD 1 0 < M.F := hx1_eq ▸ c1.2
  have hfin0 : (⟨outL.getD 0 0, hx0⟩ : Fin M.F) = c0 := Fin.ext hx0_eq
  have hfin1 : (⟨outL.getD 1 0, hx1⟩ : Fin M.F) = c1 := Fin.ext hx1_eq
  obtain ⟨u0, hu0_mem, hlab0⟩ := hjs_mem ⟨0, hi0⟩
  obtain ⟨u1, hu1_mem, hlab1⟩ := hjs_mem ⟨1, hi1⟩
  -- Distinctness of `u0, u1` (and `u2` if `ports.length = 3`):
  -- since `ports` has size `ports.length` (`Nodup`) and every `p ∈ ports` is hit by some `i : Fin ports.length`,
  -- the map `i ↦ val(M.lab (faceStep^[js i] f))` is surjective from `Fin ports.length` onto `ports.toFinset`,
  -- hence injective!
  have hlab_inj : ∀ i j : Fin ports.length,
      M.lab (M.faceStep^[js i] f) = M.lab (M.faceStep^[js j] f) → i = j := by
    let g : Fin ports.length → Fin ports.length := fun i =>
      let v := (hjs_mem i).choose
      have hv : v ∈ ports := (hjs_mem i).choose_spec.1
      ⟨ports.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩
    have hg_surj : Function.Surjective g := by
      intro k
      obtain ⟨i, hi⟩ := hports_cov ports[k] (List.getElem_mem k.2)
      refine ⟨i, Fin.ext ?_⟩
      dsimp only [g]
      have heq : (hjs_mem i).choose = ports[k] := Option.some.inj ((hjs_mem i).choose_spec.2.symm.trans hi)
      rw [heq]; exact hnd.idxOf_getElem k.1 k.2
    have hg_inj : Function.Injective g := Finite.injective_iff_surjective.mpr hg_surj
    intro i j hij
    apply hg_inj
    apply Fin.ext
    dsimp only [g]
    have heq : (hjs_mem i).choose = (hjs_mem j).choose :=
      Option.some.inj ((hjs_mem i).choose_spec.2.symm.trans (hij.trans (hjs_mem j).choose_spec.2))
    rw [heq]
  have hu01 : u0 ≠ u1 := fun heq => by
    have h01 := hlab_inj ⟨0, hi0⟩ ⟨1, hi1⟩ (hlab0.trans (heq ▸ hlab1.symm))
    simp at h01
  have hp01 : js ⟨0, hi0⟩ < js ⟨1, hi1⟩ := hmono (Fin.mk_lt_mk.mpr (by wr_omega))
  have hc0_to_c1 : M.faceStep^[js ⟨1, hi1⟩ - js ⟨0, hi0⟩] c0 = c1 := by
    dsimp only [c0, c1]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp01)]
  have hc0c1 : M.SameFaceOrbit c0 c1 := ⟨js ⟨1, hi1⟩ - js ⟨0, hi0⟩, hc0_to_c1⟩
  have hne01 : c0 ≠ c1 := fun heq => hu01 (Option.some.inj (by
    have h0' : M.lab c0 = some u0 := hlab0
    have h1' : M.lab c1 = some u1 := hlab1
    rw [heq] at h0'; exact h0'.symm.trans h1'))
  have hL0 : M.faceLength c0 = M.faceLength f :=
    hC.faceLength_eq_of_sameFace (M.toMap.sameFace_faceStep_iterate f _)
  have hfc0 : M.SameFace f c0 := M.toMap.sameFace_faceStep_iterate f _
  have hlab_x0 : M.lab ⟨outL.getD 0 0, hx0⟩ = some u0 := by rw [hfin0]; exact hlab0
  have hlab_x1 : M.lab ⟨outL.getD 1 0, hx1⟩ = some u1 := by rw [hfin1]; exact hlab1
  refine ⟨hx0, hx1, hfin0 ▸ hfin1 ▸ hc0c1, by intro h; exact hne01 (hfin0.symm.trans (h.trans hfin1)),
    u0, u1, hlab_x0, hlab_x1, hu01, ?_, ?_⟩
  · -- Case `ports.length = 2`
    intro h2
    let M₁ := M.addEdge ⟨outL.getD 0 0, hx0⟩ ⟨outL.getD 1 0, hx1⟩
    have hxy' : M.SameFaceOrbit ⟨outL.getD 0 0, hx0⟩ ⟨outL.getD 1 0, hx1⟩ := hfin0 ▸ hfin1 ▸ hc0c1
    have hne' : (⟨outL.getD 0 0, hx0⟩ : Fin M.F) ≠ ⟨outL.getD 1 0, hx1⟩ :=
      fun h => hne01 (hfin0.symm.trans (h.trans hfin1))
    refine ⟨rfl, BaseMap.addEdge_isValid hM hxy' hne', fun z => by
        dsimp [M₁, BaseMap.addEdge]; split_ifs with h; exact hreal0 _; rfl,
      Map.eulerChar_addEdge hC hxy' hne', Map.isOrientable_addEdge_iff hC hxy' hne',
      BaseMap.addEdge_isNode_iff M _ _,
      by simp [Map.newFlag0]; exact hlab_x0,
      by
        change M₁.lab (M.toMap.extT0 M.toMap.newFlag0) = some u1
        rw [Map.extT0_new0]; simp [M₁, Map.newFlag1]; exact hlab_x1,
      fun a b hab => ?_,
      fun z hz => ?_⟩
    · constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hu0_mem, hu1_mem⟩
        · exact ⟨hu1_mem, hu0_mem⟩
      · rintro ⟨ha, hb⟩
        obtain ⟨ia, hia⟩ := hports_cov a ha
        obtain ⟨ib, hib⟩ := hports_cov b hb
        have hval : ∀ i : Fin ports.length, M.lab (M.faceStep^[js i] f) = some u0 ∨
            M.lab (M.faceStep^[js i] f) = some u1 := fun i => by
          have : i.1 = 0 ∨ i.1 = 1 := by wr_omega
          rcases this with h0 | h1
          · left; exact (show i = ⟨0, hi0⟩ from Fin.ext h0) ▸ hlab0
          · right; exact (show i = ⟨1, hi1⟩ from Fin.ext h1) ▸ hlab1
        rcases hval ia with ha0 | ha1 <;> rcases hval ib with hb0 | hb1
        · exact absurd (Option.some.inj (hia.symm.trans ha0) ▸ Option.some.inj (hib.symm.trans hb0) ▸ rfl) hab
        · exact Or.inl ⟨(Option.some.inj (hia.symm.trans ha0)).symm, (Option.some.inj (hib.symm.trans hb1)).symm⟩
        · exact Or.inr ⟨(Option.some.inj (hib.symm.trans hb0)).symm, (Option.some.inj (hia.symm.trans ha1)).symm⟩
        · exact absurd (Option.some.inj (hia.symm.trans ha1) ▸ Option.some.inj (hib.symm.trans hb1) ▸ rfl) hab
    · have hxz : ¬ M.SameFace ⟨outL.getD 0 0, hx0⟩ z := fun h => hz (hfc0.trans (hfin0 ▸ h))
      exact ⟨by simp [Map.oldFlag, z.2],
        Map.addEdge_faceStep_untouched hC hxy' hxz,
        Map.addEdge_faceLength_untouched hC hxy' hxz,
        fun ω hω => BaseMap.addEdge_appearsAround_untouched hC hxy' hxz hω,
        fun w => Map.addEdge_sameFace_untouched_iff hC hxy' hne' hxz w⟩
  · -- Case `ports.length = 3`
    intro h3
    have hi2 : 2 < ports.length := by wr_omega
    let c2 : Fin M.F := M.faceStep^[js ⟨2, hi2⟩] f
    have hx2_eq : outL.getD 2 0 = c2.1 := hjs_get ⟨2, hi2⟩
    have hx2 : outL.getD 2 0 < M.F := hx2_eq ▸ c2.2
    have hfin2 : (⟨outL.getD 2 0, hx2⟩ : Fin M.F) = c2 := Fin.ext hx2_eq
    obtain ⟨u2, hu2_mem, hlab2⟩ := hjs_mem ⟨2, hi2⟩
    have hu12 : u1 ≠ u2 := fun heq => by
      have h := hlab_inj ⟨1, hi1⟩ ⟨2, hi2⟩ (hlab1.trans (heq ▸ hlab2.symm)); simp at h
    have hu20 : u2 ≠ u0 := fun heq => by
      have h := hlab_inj ⟨2, hi2⟩ ⟨0, hi0⟩ (hlab2.trans (heq ▸ hlab0.symm)); simp at h
    have hp12 : js ⟨1, hi1⟩ < js ⟨2, hi2⟩ := hmono (Fin.mk_lt_mk.mpr (by wr_omega))
    have hp2L : js ⟨2, hi2⟩ < M.faceLength f := hjs_lt ⟨2, hi2⟩
    let k1 := js ⟨1, hi1⟩ - js ⟨0, hi0⟩
    let k2 := js ⟨2, hi2⟩ - js ⟨1, hi1⟩
    let k3 := M.faceLength c0 - (js ⟨2, hi2⟩ - js ⟨0, hi0⟩)
    have hk1_lt : k1 < M.faceLength c0 := by wr_omega
    have hk12_eq : M.faceStep^[k1 + k2] c0 = c2 := by
      dsimp only [k1, k2, c0, c2]; rw [← Function.iterate_add_apply]; congr 1; wr_omega
    -- Step 1: `M₁ = M.addEdge x0 x1`
    wr_set x0' : Fin M.F := ⟨outL.getD 0 0, hx0⟩
    wr_set x1' : Fin M.F := ⟨outL.getD 1 0, hx1⟩
    wr_set x2' : Fin M.F := ⟨outL.getD 2 0, hx2⟩
    have hx0'_eq : x0' = c0 := hfin0
    have hx1'_eq : x1' = c1 := hfin1
    have hx2'_eq : x2' = c2 := hfin2
    have hlab_x2 : M.lab x2' = some u2 := by rw [hx2'_eq]; exact hlab2
    have hxy1 : M.SameFaceOrbit x0' x1' := by rw [hx0'_eq, hx1'_eq]; exact hc0c1
    have hne1 : x0' ≠ x1' := by rw [hx0'_eq, hx1'_eq]; exact hne01
    let M₁ := M.addEdge x0' x1'
    have hV1 : M₁.IsValid := BaseMap.addEdge_isValid hM hxy1 hne1
    have hC1 : M₁.IsClosed := hV1.isClosed
    have hk1_lt' : k1 < M.faceLength x0' := by rw [hx0'_eq]; exact hk1_lt
    have hk1_eq' : M.faceStep^[k1] x0' = x1' := by rw [hx0'_eq, hx1'_eq]; exact hc0_to_c1
    have hright1 := Map.addEdge_faceStep_right hC hxy1 hne1 hk1_lt' hk1_eq'
    have hfl1 : M₁.faceLength (M.toMap.oldFlag x1') = M.faceLength x0' - k1 + 1 :=
      (Map.faceLength_addEdge hC hxy1 hne1 hk1_lt' hk1_eq').2
    let y1 : Fin M₁.F := M.toMap.oldFlag x1'
    let y2 : Fin M₁.F := M.toMap.oldFlag x2'
    let y0 : Fin M₁.F := M.toMap.newFlag2
    have hy1_y2 : M₁.faceStep^[k2] y1 = y2 := by
      have h := hright1.1 k2 (by rw [hx0'_eq]; wr_omega)
      have h12' : M.faceStep^[k1 + k2] x0' = x2' := by rw [hx0'_eq, hx2'_eq]; exact hk12_eq
      simpa only [M₁, y1, y2, h12'] using h
    have hy1_y0 : M₁.faceStep^[k2 + k3] y1 = y0 := by
      have heq : k2 + k3 = M.faceLength x0' - k1 := by rw [hx0'_eq]; wr_omega
      rw [heq]; exact hright1.2
    have hlab1_y1 : M₁.lab y1 = some u1 := by simp [M₁, y1, Map.oldFlag, x1'.2]; exact hlab_x1
    have hlab1_y2 : M₁.lab y2 = some u2 := by simp [M₁, y2, Map.oldFlag, x2'.2]; exact hlab_x2
    have hlab1_y0 : M₁.lab y0 = some u0 := by simp [M₁, y0, Map.newFlag2]; exact hlab_x0
    have hy1y2 : M₁.SameFaceOrbit y1 y2 := ⟨k2, hy1_y2⟩
    have hne2 : y1 ≠ y2 := fun h => hu12 (Option.some.inj (hlab1_y1.symm.trans (h ▸ hlab1_y2)))
    have hk2_lt1 : k2 < M₁.faceLength y1 := by rw [hfl1, hx0'_eq]; wr_omega
    -- Step 2: `M₂ = M₁.addEdge y1 y2`
    let M₂ := M₁.addEdge y1 y2
    have hV2 : M₂.IsValid := BaseMap.addEdge_isValid hV1 hy1y2 hne2
    have hC2 : M₂.IsClosed := hV2.isClosed
    let z2 : Fin M₂.F := M₁.toMap.oldFlag y2
    let z0 : Fin M₂.F := M₁.toMap.oldFlag y0
    have hright2 := Map.addEdge_faceStep_right hC1 hy1y2 hne2 hk2_lt1 hy1_y2
    have hz2_z0 : M₂.faceStep^[k3] z2 = z0 := by
      have h := hright2.1 k3 (by rw [hfl1, hx0'_eq]; wr_omega)
      simpa only [M₂, z2, z0, hy1_y0] using h
    have hlab2_z2 : M₂.lab z2 = some u2 := by simp [M₂, z2, Map.oldFlag, y2.2]; exact hlab1_y2
    have hlab2_z0 : M₂.lab z0 = some u0 := by simp [M₂, z0, Map.oldFlag, y0.2]; exact hlab1_y0
    have hz2z0 : M₂.SameFaceOrbit z2 z0 := ⟨k3, hz2_z0⟩
    have hne3 : z2 ≠ z0 := fun h => hu20 (Option.some.inj (hlab2_z2.symm.trans (h ▸ hlab2_z0)))
    -- Step 3: `M₃ = M₂.addEdge z2 z0`
    let M₃ := M₂.addEdge z2 z0
    have hV3 : M₃.IsValid := BaseMap.addEdge_isValid hV2 hz2z0 hne3
    have hM1_lab0 : M₁.lab M.toMap.newFlag0 = some u0 := by simp [M₁, Map.newFlag0]; exact hlab_x0
    have hM1_lab1 : M₁.lab M.toMap.newFlag1 = some u1 := by simp [M₁, Map.newFlag1]; exact hlab_x1
    have hM2_lab0 : M₂.lab M₁.toMap.newFlag0 = some u1 := by simp [M₂, Map.newFlag0]; exact hlab1_y1
    have hM2_lab1 : M₂.lab M₁.toMap.newFlag1 = some u2 := by simp [M₂, Map.newFlag1]; exact hlab1_y2
    have hlab_old : ∀ (B : BaseMap) (a b z : Fin B.F),
        (B.addEdge a b).lab (B.toMap.oldFlag z) = B.lab z := fun B a b z => by
      simp [Map.oldFlag, z.2]
    have ht0_old : ∀ (B : BaseMap) (a b z : Fin B.F),
        (B.addEdge a b).t0 (B.toMap.oldFlag z) = B.toMap.oldFlag (B.t0 z) := fun B _ _ z =>
      Map.extT0_old B.toMap z
    refine ⟨hx2, u2, hlab_x2, hu12, hu20, hy1y2, hne2, hz2z0, hne3,
      rfl, hV3,
      fun z => by
        dsimp [M₃, M₂, M₁, BaseMap.addEdge]
        split_ifs <;> try rfl
        exact hreal0 _,
      (Map.eulerChar_addEdge hC2 hz2z0 hne3).trans ((Map.eulerChar_addEdge hC1 hy1y2 hne2).trans (Map.eulerChar_addEdge hC hxy1 hne1)),
      (Map.isOrientable_addEdge_iff hC2 hz2z0 hne3).trans ((Map.isOrientable_addEdge_iff hC1 hy1y2 hne2).trans (Map.isOrientable_addEdge_iff hC hxy1 hne1)),
      fun v => (BaseMap.addEdge_isNode_iff M₂ z2 z0 v).trans ((BaseMap.addEdge_isNode_iff M₁ y1 y2 v).trans (BaseMap.addEdge_isNode_iff M x0' x1' v)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change M₃.lab (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag0)) = some u0
      rw [hlab_old M₂ z2 z0, hlab_old M₁ y1 y2]; exact hM1_lab0
    · change M₃.lab (M₃.t0 (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag0))) = some u1
      rw [ht0_old M₂ z2 z0, ht0_old M₁ y1 y2]
      change M₃.lab (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.extT0 M.toMap.newFlag0))) = some u1
      rw [Map.extT0_new0, hlab_old M₂ z2 z0, hlab_old M₁ y1 y2]; exact hM1_lab1
    · change M₃.lab (M₂.toMap.oldFlag M₁.toMap.newFlag0) = some u1
      rw [hlab_old M₂ z2 z0]; exact hM2_lab0
    · change M₃.lab (M₃.t0 (M₂.toMap.oldFlag M₁.toMap.newFlag0)) = some u2
      rw [ht0_old M₂ z2 z0]
      change M₃.lab (M₂.toMap.oldFlag (M₁.toMap.extT0 M₁.toMap.newFlag0)) = some u2
      rw [Map.extT0_new0, hlab_old M₂ z2 z0]; exact hM2_lab1
    · change M₃.lab M₂.toMap.newFlag0 = some u2
      simp [M₃, Map.newFlag0]; exact hlab2_z2
    · change M₃.lab (M₂.toMap.extT0 M₂.toMap.newFlag0) = some u0
      rw [Map.extT0_new0]
      simp [M₃, Map.newFlag1]; exact hlab2_z0
    · intro a b hab
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hu0_mem, hu1_mem⟩
        · exact ⟨hu1_mem, hu0_mem⟩
        · exact ⟨hu1_mem, hu2_mem⟩
        · exact ⟨hu2_mem, hu1_mem⟩
        · exact ⟨hu2_mem, hu0_mem⟩
        · exact ⟨hu0_mem, hu2_mem⟩
      · rintro ⟨ha, hb⟩
        obtain ⟨ia, hia⟩ := hports_cov a ha
        obtain ⟨ib, hib⟩ := hports_cov b hb
        have hval : ∀ i : Fin ports.length, M.lab (M.faceStep^[js i] f) = some u0 ∨
            M.lab (M.faceStep^[js i] f) = some u1 ∨ M.lab (M.faceStep^[js i] f) = some u2 := fun i => by
          have : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by wr_omega
          rcases this with h0 | h1 | h2'
          · left; exact (show i = ⟨0, hi0⟩ from Fin.ext h0) ▸ hlab0
          · right; left; exact (show i = ⟨1, hi1⟩ from Fin.ext h1) ▸ hlab1
          · right; right; exact (show i = ⟨2, hi2⟩ from Fin.ext h2') ▸ hlab2
        rcases hval ia with ha0 | ha1 | ha2 <;> rcases hval ib with hb0 | hb1 | hb2
        · exact absurd (Option.some.inj (hia.symm.trans ha0) ▸ Option.some.inj (hib.symm.trans hb0) ▸ rfl) hab
        · exact Or.inl (Or.inl ⟨(Option.some.inj (hia.symm.trans ha0)).symm, (Option.some.inj (hib.symm.trans hb1)).symm⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨(Option.some.inj (hib.symm.trans hb2)).symm, (Option.some.inj (hia.symm.trans ha0)).symm⟩))
        · exact Or.inl (Or.inr ⟨(Option.some.inj (hib.symm.trans hb0)).symm, (Option.some.inj (hia.symm.trans ha1)).symm⟩)
        · exact absurd (Option.some.inj (hia.symm.trans ha1) ▸ Option.some.inj (hib.symm.trans hb1) ▸ rfl) hab
        · exact Or.inr (Or.inl (Or.inl ⟨(Option.some.inj (hia.symm.trans ha1)).symm, (Option.some.inj (hib.symm.trans hb2)).symm⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨(Option.some.inj (hia.symm.trans ha2)).symm, (Option.some.inj (hib.symm.trans hb0)).symm⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨(Option.some.inj (hib.symm.trans hb1)).symm, (Option.some.inj (hia.symm.trans ha2)).symm⟩))
        · exact absurd (Option.some.inj (hia.symm.trans ha2) ▸ Option.some.inj (hib.symm.trans hb2) ▸ rfl) hab
    · intro z hz
      have hxz : ¬ M.SameFace x0' z := fun h => hz (hfc0.trans (hfin0 ▸ h))
      have hsplit1 := Map.addEdge_not_sameFace_split_untouched hC hxy1 hne1 hxz
      have hz1 : ¬ M₁.SameFace y1 (M.toMap.oldFlag z) := hsplit1.2
      have hsplit2 := Map.addEdge_not_sameFace_split_untouched hC1 hy1y2 hne2 hz1
      have hz2 : ¬ M₂.SameFace z2 (M₁.toMap.oldFlag (M.toMap.oldFlag z)) := hsplit2.2
      have hcast : ∀ a : Fin M.F,
          M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag a)) =
            ⟨a.1, by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega⟩ := fun _ => Fin.ext rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [← hcast z]
        have hz1' : z.1 < M₁.F := by dsimp [M₁]; wr_omega
        have hz2' : z.1 < M₂.F := by dsimp [M₂, M₁]; wr_omega
        simp only [M₂, M₁, Map.oldFlag, z.2, hz1', hz2', ↓reduceDIte]
      · rw [← hcast z, Map.addEdge_faceStep_untouched hC2 hz2z0 hz2,
          Map.addEdge_faceStep_untouched hC1 hy1y2 hz1,
          Map.addEdge_faceStep_untouched hC hxy1 hxz, hcast]
      · rw [← hcast z, Map.addEdge_faceLength_untouched hC2 hz2z0 hz2,
          Map.addEdge_faceLength_untouched hC1 hy1y2 hz1,
          Map.addEdge_faceLength_untouched hC hxy1 hxz]
      · intro ω hω
        rw [← hcast z]
        exact BaseMap.addEdge_appearsAround_untouched hC2 hz2z0 hz2
          (BaseMap.addEdge_appearsAround_untouched hC1 hy1y2 hz1
            (BaseMap.addEdge_appearsAround_untouched hC hxy1 hxz hω))
      · intro w
        rw [← hcast z, ← hcast w,
          Map.addEdge_sameFace_untouched_iff hC2 hz2z0 hne3 hz2 _,
          Map.addEdge_sameFace_untouched_iff hC1 hy1y2 hne2 hz1 _,
          Map.addEdge_sameFace_untouched_iff hC hxy1 hne1 hxz _]

/-! ## 5. `ordCellDrawOne`: draw chords for one encoded cell `c` -/

/-- Process one encoded cell `c` at `cPtr` (`encList c.ports ++ encList c.verts ++ encList c.edges ++ [c.face]`).
If `c` is an non-vortex cell with 2 or 3 terminals, draws its 1 or 3 non-real boundary-arc chords in
`(t0, t1, t2, lab, real)`, appends their endpoints to `candE` (2 words per edge) and first flags
to `candF`, and updates `mem[stPtr] = F` and `mem[stPtr + 1] = mCand`. Returns the address
immediately after `c.encode`. -/
wram_def ordCellDrawOne (findP addEdgeP : ℕ)
    (t0, t1, t2, lab, real, cPtr, stPtr, candE, candF, outC) {
  kP := mem[cPtr]
  vPtr := cPtr + 1 + kP
  vLen := mem[vPtr]
  ePtr := vPtr + 1 + vLen
  eLen := mem[ePtr]
  fPtr := ePtr + 1 + eLen
  nextPtr := fPtr + 1
  if kP == 2 {
    p0 := mem[cPtr + 1]
    p1 := mem[cPtr + 2]
    f := mem[fPtr]
    dummy := findP(t0, t1, lab, f, 2, p0, p1, 0, outC)
    x0 := mem[outC]
    x1 := mem[outC + 1]
    u0 := mem[lab + x0] - 1
    u1 := mem[lab + x1] - 1
    F := mem[stPtr]
    mc := mem[stPtr + 1]
    F := addEdgeP(t0, t1, t2, lab, real, F, x0, x1)
    mem[candE + mc + mc] := u0
    mem[candE + mc + mc + 1] := u1
    mem[candF + mc] := F - 4
    mem[stPtr] := F
    mem[stPtr + 1] := mc + 1
    return nextPtr
  } else {
    if kP == 3 {
      p0 := mem[cPtr + 1]
      p1 := mem[cPtr + 2]
      p2 := mem[cPtr + 3]
      f := mem[fPtr]
      dummy := findP(t0, t1, lab, f, 3, p0, p1, p2, outC)
      x0 := mem[outC]
      x1 := mem[outC + 1]
      x2 := mem[outC + 2]
      u0 := mem[lab + x0] - 1
      u1 := mem[lab + x1] - 1
      u2 := mem[lab + x2] - 1
      F0 := mem[stPtr]
      mc := mem[stPtr + 1]
      F1 := addEdgeP(t0, t1, t2, lab, real, F0, x0, x1)
      F2 := addEdgeP(t0, t1, t2, lab, real, F1, x1, x2)
      F3 := addEdgeP(t0, t1, t2, lab, real, F2, x2, F0 + 2)
      mem[candE + mc + mc] := u0
      mem[candE + mc + mc + 1] := u1
      mem[candF + mc] := F0
      mc := mc + 1
      mem[candE + mc + mc] := u1
      mem[candE + mc + mc + 1] := u2
      mem[candF + mc] := F1
      mc := mc + 1
      mem[candE + mc + mc] := u2
      mem[candE + mc + mc + 1] := u0
      mem[candF + mc] := F2
      mc := mc + 1
      mem[stPtr] := F3
      mem[stPtr + 1] := mc
      return nextPtr
    } else {
      return nextPtr
    }
  }
}

/-- Cumulative invariant across a prefix `cs` of cells processed by `ordCellDrawOne`. -/
def OrdDrawn (M₀ : BaseMap) (cs : List Cell) (M : BaseMap)
    (candE : List (ℕ × ℕ)) (candF : List ℕ) : Prop :=
  ∃ hF : M₀.F ≤ M.F,
    M.F ≤ M₀.F + 12 * cs.length ∧
    M.IsValid ∧ (∀ z, M.real z = false) ∧
    M.eulerChar = M₀.eulerChar ∧ (M.IsOrientable ↔ M₀.IsOrientable) ∧
    (∀ v, M.IsNode v ↔ M₀.IsNode v) ∧
    candE.length = candF.length ∧ candE.length ≤ 3 * cs.length ∧
    (∀ k (_hk : k < candE.length),
      ∃ hf : candF.getD k 0 < M.F,
        (candE.getD k (0, 0)).1 ≠ (candE.getD k (0, 0)).2 ∧
        M.lab ⟨candF.getD k 0, hf⟩ = some (candE.getD k (0, 0)).1 ∧
        M.lab (M.t0 ⟨candF.getD k 0, hf⟩) = some (candE.getD k (0, 0)).2) ∧
    (∀ a b, a ≠ b →
      ((∃ e ∈ candE, Joins e a b) ↔ ∃ c ∈ cs, c.IsOrdinary ∧ a ∈ c.ports ∧ b ∈ c.ports)) ∧
    ∀ u : Fin M₀.F, (∀ c ∈ cs, c.IsOrdinary → ∀ hc : c.face < M₀.F, ¬ M₀.SameFace ⟨c.face, hc⟩ u) →
      M.lab ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = M₀.lab u ∧
      M.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = ⟨(M₀.faceStep u).1, Nat.lt_of_lt_of_le (M₀.faceStep u).2 hF⟩ ∧
      M.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = M₀.faceLength u ∧
      (∀ ω, M₀.AppearsAround u ω → M.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω) ∧
      ∀ v : Fin M₀.F,
        M.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M₀.SameFace u v

lemma cell_encode_split (p : ℕ) (c : Cell) :
    Assn.list p c.encode =
      (p ↦ c.ports.length) * Assn.list (p + 1) c.ports *
      (p + 1 + c.ports.length ↦ c.verts.length) *
      Assn.list (p + 1 + c.ports.length + 1) c.verts *
      (p + 1 + c.ports.length + 1 + c.verts.length ↦ c.edges.length) *
      Assn.list (p + 1 + c.ports.length + 1 + c.verts.length + 1) c.edges *
      (p + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length ↦ c.face) := by
  unfold Cell.encode encList
  simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, List.length_append, List.length_cons,
    mul_one, ← Nat.add_assoc]
  have h1 : p + c.ports.length + 1 = p + 1 + c.ports.length := by wr_omega
  have h2 : p + c.ports.length + 1 + 1 = p + 1 + c.ports.length + 1 := by wr_omega
  have h3 : p + c.ports.length + 1 + c.verts.length + 1 = p + 1 + c.ports.length + 1 + c.verts.length := by wr_omega
  have h4 : p + c.ports.length + 1 + c.verts.length + 1 + 1 =
      p + 1 + c.ports.length + 1 + c.verts.length + 1 := by wr_omega
  have h5 : p + c.ports.length + 1 + c.verts.length + 1 + c.edges.length + 1 =
      p + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length := by wr_omega
  rw [h5, h4, h3, h2, h1]
  ac_rfl

lemma l61_cell_encode_length (c : Cell) :
    c.encode.length = 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length + 1 := by
  simp [Cell.encode, encList]; wr_omega

private lemma padList_set_append {cap : ℕ} {xs : List ℕ} {v : ℕ} (h : xs.length < cap) :
    (padList cap xs).set xs.length v = padList cap (xs ++ [v]) := by
  apply List.ext_getElem
  · simp [padList]; wr_omega
  · intro i hi1 hi2
    simp only [padList, List.length_append, List.length_replicate, List.length_set] at hi1 hi2 ⊢
    by_cases hix : i = xs.length
    · subst hix
      rw [List.getElem_set_self, List.getElem_append_left (by simp),
        List.getElem_append_right (le_refl _)]
      simp
    · rw [List.getElem_set_ne (Ne.symm hix)]
      by_cases hlt : i < xs.length
      · rw [List.getElem_append_left hlt, List.getElem_append_left (by simp; wr_omega),
          List.getElem_append_left hlt]
      · have hgt : xs.length < i := by wr_omega
        rw [List.getElem_append_right (by wr_omega), List.getElem_replicate,
          List.getElem_append_right (by simp; wr_omega), List.getElem_replicate]

private lemma padList_set_edge {cap : ℕ} {es : List (ℕ × ℕ)} {u v : ℕ}
    (h : es.length + 1 ≤ cap) :
    ((padList (cap + cap) (edgeCells es)).set (es.length + es.length) u).set
      (es.length + es.length + 1) v =
    padList (cap + cap) (edgeCells (es ++ [(u, v)])) := by
  have h1 : edgeCells (es ++ [(u, v)]) = (edgeCells es ++ [u]) ++ [v] := by
    simp [edgeCells]
  have hl : (edgeCells es).length = es.length + es.length := length_edgeCells es
  have hstep1 : (padList (cap + cap) (edgeCells es)).set (es.length + es.length) u =
      padList (cap + cap) (edgeCells es ++ [u]) := by
    rw [← hl]; exact padList_set_append (by wr_omega)
  have hl2 : (edgeCells es ++ [u]).length = es.length + es.length + 1 := by simp [hl]
  rw [h1, hstep1, ← hl2]
  exact padList_set_append (by wr_omega)

/-- Input bundle for `ordCellDrawOne`. -/
structure OrdCellDrawInput where
  M : BaseMap
  cap : ℕ
  a0 : List ℕ
  a1 : List ℕ
  a2 : List ℕ
  al : List ℕ
  ar : List ℕ
  c : Cell
  eCap : ℕ
  candE : List (ℕ × ℕ)
  candF : List ℕ
  out0 : List ℕ

/-- Cost of processing one cell in `ordCellDrawOne`: `O(faceLength(c.face) + 1)` for 2/3-terminal
non-vortex cells, and `O(1)` for all other cells. -/
noncomputable def ordCellDrawCost (M : BaseMap) (c : Cell) : ℕ :=
  if h : (c.ports.length = 2 ∨ c.ports.length = 3) ∧ c.face < M.F then
    140 * M.faceLength ⟨c.face, h.2⟩ + 1100
  else 120

/-- Specification of `ordCellDrawOne`. -/
def ordCellDrawOneSpec (w : ℕ) : Spec OrdCellDrawInput where
  pre := fun s args => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pl : ℕ) (pr : ℕ)
      (cPtr : ℕ) (stPtr : ℕ) (cePtr : ℕ) (cfPtr : ℕ) (outC : ℕ),
    ⌜args = [p0, p1, p2, pl, pr, cPtr, stPtr, cePtr, cfPtr, outC] ∧
      s.M.IsValid ∧ (∀ z, s.M.real z = false) ∧
      BaseMapBuf s.M s.cap s.a0 s.a1 s.a2 s.al s.ar ∧
      s.M.F + 12 ≤ s.cap ∧ s.cap < 2 ^ w ∧ 4 < 2 ^ w ∧
      s.c.ports.Nodup ∧ (∃ hf : s.c.face < s.M.F, s.M.AppearsAround ⟨s.c.face, hf⟩ s.c.ports) ∧
      (∀ p ∈ s.c.ports, p + 1 < 2 ^ w) ∧
      s.candE.length = s.candF.length ∧ s.candE.length + 3 ≤ s.eCap ∧
      s.eCap + s.eCap < 2 ^ w ∧
      cPtr + s.c.encode.length < 2 ^ w ∧
      s.out0.length = 3⌝ *
    Assn.list p0 s.a0 * Assn.list p1 s.a1 * Assn.list p2 s.a2 * Assn.list pl s.al * Assn.list pr s.ar *
    Assn.list cPtr s.c.encode * (stPtr ↦ s.M.F) * (stPtr + 1 ↦ s.candE.length) *
    Assn.list cePtr (padList (s.eCap + s.eCap) (edgeCells s.candE)) *
    Assn.list cfPtr (padList s.eCap s.candF) *
    Assn.list outC s.out0
  post := fun s args nextPtr => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pl : ℕ) (pr : ℕ)
      (cPtr : ℕ) (stPtr : ℕ) (cePtr : ℕ) (cfPtr : ℕ) (outC : ℕ)
      (M' : BaseMap) (a0' : List ℕ) (a1' : List ℕ) (a2' : List ℕ) (al' : List ℕ) (ar' : List ℕ)
      (newE : List (ℕ × ℕ)) (newF : List ℕ) (out' : List ℕ),
    ⌜args = [p0, p1, p2, pl, pr, cPtr, stPtr, cePtr, cfPtr, outC] ∧
      nextPtr = cPtr + s.c.encode.length ∧
      BaseMapBuf M' s.cap a0' a1' a2' al' ar' ∧
      out'.length = 3 ∧
      (∃ hF : s.M.F ≤ M'.F,
        M'.F ≤ s.M.F + 12 ∧ M'.IsValid ∧ (∀ z, M'.real z = false) ∧
        M'.eulerChar = s.M.eulerChar ∧ (M'.IsOrientable ↔ s.M.IsOrientable) ∧
        (∀ v, M'.IsNode v ↔ s.M.IsNode v) ∧
        newE.length = newF.length ∧ newE.length ≤ 3 ∧
        (∀ k (_hk : k < newE.length),
          ∃ hf : newF.getD k 0 < M'.F,
            (newE.getD k (0, 0)).1 ≠ (newE.getD k (0, 0)).2 ∧
            M'.lab ⟨newF.getD k 0, hf⟩ = some (newE.getD k (0, 0)).1 ∧
            M'.lab (M'.t0 ⟨newF.getD k 0, hf⟩) = some (newE.getD k (0, 0)).2) ∧
        (∀ z : Fin s.M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = s.M.lab z ∧
          M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(s.M.t0 z).1, Nat.lt_of_lt_of_le (s.M.t0 z).2 hF⟩) ∧
        (∀ a b, a ≠ b →
          ((∃ e ∈ newE, Joins e a b) ↔ s.c.IsOrdinary ∧ a ∈ s.c.ports ∧ b ∈ s.c.ports)) ∧
        ∀ u : Fin s.M.F, (s.c.IsOrdinary → ∀ hc : s.c.face < s.M.F, ¬ s.M.SameFace ⟨s.c.face, hc⟩ u) →
          M'.lab ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = s.M.lab u ∧
          M'.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = ⟨(s.M.faceStep u).1, Nat.lt_of_lt_of_le (s.M.faceStep u).2 hF⟩ ∧
          M'.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = s.M.faceLength u ∧
          (∀ ω, s.M.AppearsAround u ω → M'.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω) ∧
          ∀ v : Fin s.M.F,
            M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ s.M.SameFace u v)⌝ *
    Assn.list p0 a0' * Assn.list p1 a1' * Assn.list p2 a2' * Assn.list pl al' * Assn.list pr ar' *
    Assn.list cPtr s.c.encode * (stPtr ↦ M'.F) * (stPtr + 1 ↦ (s.candE ++ newE).length) *
    Assn.list cePtr (padList (s.eCap + s.eCap) (edgeCells (s.candE ++ newE))) *
    Assn.list cfPtr (padList s.eCap (s.candF ++ newF)) *
    Assn.list outC out'

set_option maxHeartbeats 1200000 in
theorem ordCellDrawOne_meets {w : ℕ} {p : Program} {f findP addEdgeP : ℕ}
    (hp : p.procs[f]? = some (ordCellDrawOne findP addEdgeP))
    (hfind : Meets w p findP ((ordFindPortsSpec w).withCost fun s _ => 140 * s.M.faceLength s.f + 50))
    (hadd : Meets w p addEdgeP ((mapAddEdgeSpec w).withCost fun _ _ => 220)) :
    Meets w p f ((ordCellDrawOneSpec w).withCost fun s _ => ordCellDrawCost s.M s.c) := by
  sep_enter s with hM hreal0 hbuf hFcap hcapFit hw4 hnd happ hpfit hce_cf hce_cap heCapFit hcFit hout0
  rcases happ with ⟨hcf, happ⟩
  have hclen := l61_cell_encode_length s.c
  sep_apply cell_encode_split cPtr s.c
  sep_step with hkP; subst hkP -- kP := mem[cPtr]
  sep_step with hvPtr; subst hvPtr -- vPtr := cPtr + 1 + kP
  sep_step with hvLen; subst hvLen -- vLen := mem[vPtr]
  sep_step with hePtr; subst hePtr -- ePtr := vPtr + 1 + vLen
  sep_step with heLen; subst heLen -- eLen := mem[ePtr]
  sep_step with hfPtr; subst hfPtr -- fPtr := ePtr + 1 + eLen
  sep_step with hnextPtr; subst hnextPtr -- nextPtr := fPtr + 1
  sep_step -- if kP == 2
  · have h2 : s.c.ports.length = 2 := hcond
    have hp0_el : s.c.ports[0]'(by wr_omega) = s.c.ports.getD 0 0 := (getD_eq_getElem_of_lt _).symm
    have hp1_el : s.c.ports[1]'(by wr_omega) = s.c.ports.getD 1 0 := (getD_eq_getElem_of_lt _).symm
    have hp2_def : s.c.ports.getD 2 0 = 0 := List.getD_eq_default _ _ (by wr_omega)
    sep_step with hp0_eq; rw [hp0_el] at hp0_eq; subst hp0_eq -- p0 := mem[cPtr + 1]
    sep_step with hp1_eq; rw [hp1_el] at hp1_eq; subst hp1_eq -- p1 := mem[cPtr + 2]
    sep_step with hf_eq; subst hf_eq -- f := mem[fPtr]
    have hbuf' := hbuf
    rcases hbuf with ⟨hF_le_cap, ha0, ha1, ha2, hal, har, hget⟩
    have hbuf_find : ∀ z : Fin s.M.F,
        s.a0.getD z.1 0 = (s.M.t0 z).1 ∧ s.a1.getD z.1 0 = (s.M.t1 z).1 ∧
        s.al.getD z.1 0 = labCode (s.M.lab z) :=
      fun z => ⟨(hget z).1, (hget z).2.1, (hget z).2.2.2.1⟩
    sep_step from ⟨s.M, s.cap, s.a0, s.a1, s.al, ⟨s.c.face, hcf⟩, s.c.ports, s.out0⟩
      with _ _ hfc hret2 -- findP
    obtain ⟨hx0, hx1, hxy1, hne1, u0, u1, hlu0, hlu1, hu01, hcase2, _⟩ :=
      fill_ordinaryCell_raw hM hreal0 hnd (Or.inl h2) hfc
    obtain ⟨hF1_eq, hV1, hreal1, hchi1, hor1, hnode1, hlab1_0, hlab1_1, hadj1, hunt1⟩ := hcase2 h2
    have hout_l : outL.length = 3 := hfc.1
    have hx0_el : outL[0]'(by wr_omega) = outL.getD 0 0 := (getD_eq_getElem_of_lt _).symm
    have hx1_el : outL[1]'(by wr_omega) = outL.getD 1 0 := (getD_eq_getElem_of_lt _).symm
    have hlu0_el : s.al[outL.getD 0 0]'(by wr_omega) = u0 + 1 := by
      rw [← getD_eq_getElem_of_lt, (hget ⟨outL.getD 0 0, hx0⟩).2.2.2.1, hlu0]; rfl
    have hlu1_el : s.al[outL.getD 1 0]'(by wr_omega) = u1 + 1 := by
      rw [← getD_eq_getElem_of_lt, (hget ⟨outL.getD 1 0, hx1⟩).2.2.2.1, hlu1]; rfl
    sep_step; rw [hx0_el] -- x0 := mem[outC]
    sep_step; rw [hx1_el] -- x1 := mem[outC + 1]
    sep_step with hu0_eq; rw [hlu0_el, Nat.add_sub_cancel] at hu0_eq; subst u0_1
    sep_step with hu1_eq; rw [hlu1_el, Nat.add_sub_cancel] at hu1_eq; subst u1_1
    sep_step with hF0_eq; subst hF0_eq -- F := mem[stPtr]
    sep_step with hmc_eq; subst hmc_eq -- mc := mem[stPtr + 1]
    sep_step from ⟨s.M, s.cap, s.a0, s.a1, s.a2, s.al, s.ar, ⟨outL.getD 0 0, hx0⟩, ⟨outL.getD 1 0, hx1⟩⟩
      with hbuf1 hF1_ret -- addEdgeP
    subst hF1_ret
    wr_set M₁ := s.M.addEdge ⟨outL.getD 0 0, hx0⟩ ⟨outL.getD 1 0, hx1⟩
    have hpadE_len : (padList (s.eCap + s.eCap) (edgeCells s.candE)).length = s.eCap + s.eCap := by
      simp [padList, length_edgeCells]; wr_omega
    have hpadF_len : (padList s.eCap s.candF).length = s.eCap := by
      simp [padList]; wr_omega
    sep_step -- mem[candE + mc + mc] := u0
    -- length preserved after first write
    have hpadE_len1 : ((padList (s.eCap + s.eCap) (edgeCells s.candE)).set
        (s.candE.length + s.candE.length) u0).length = s.eCap + s.eCap := by
      rw [List.length_set, hpadE_len]
    sep_step -- mem[candE + mc + mc + 1] := u1
    sep_step -- mem[candF + mc] := F - 4
    sep_step -- mem[stPtr] := F
    sep_step -- mem[stPtr + 1] := mc + 1
    rw [padList_set_edge (by wr_omega : s.candE.length + 1 ≤ s.eCap),
      hce_cf, padList_set_append (by wr_omega : s.candF.length < s.eCap)]
    sep_apply (cell_encode_split cPtr s.c).symm
    have hcost : ordCellDrawCost s.M s.c = 140 * s.M.faceLength ⟨s.c.face, hcf⟩ + 1100 := by
      simp [ordCellDrawCost, h2, hcf]
    have hpost_pure : ∃ hF : s.M.F ≤ M₁.F,
        M₁.F ≤ s.M.F + 12 ∧ M₁.IsValid ∧ (∀ z, M₁.real z = false) ∧
        M₁.eulerChar = s.M.eulerChar ∧ (M₁.IsOrientable ↔ s.M.IsOrientable) ∧
        (∀ v, M₁.IsNode v ↔ s.M.IsNode v) ∧
        ([(u0, u1)] : List (ℕ × ℕ)).length = ([s.M.F] : List ℕ).length ∧
        ([(u0, u1)] : List (ℕ × ℕ)).length ≤ 3 ∧
        (∀ k (_hk : k < ([(u0, u1)] : List (ℕ × ℕ)).length),
          ∃ hf : ([s.M.F] : List ℕ).getD k 0 < M₁.F,
            (([(u0, u1)] : List (ℕ × ℕ)).getD k (0, 0)).1 ≠ (([(u0, u1)] : List (ℕ × ℕ)).getD k (0, 0)).2 ∧
            M₁.lab ⟨([s.M.F] : List ℕ).getD k 0, hf⟩ = some (([(u0, u1)] : List (ℕ × ℕ)).getD k (0, 0)).1 ∧
            M₁.lab (M₁.t0 ⟨([s.M.F] : List ℕ).getD k 0, hf⟩) = some (([(u0, u1)] : List (ℕ × ℕ)).getD k (0, 0)).2) ∧
        (∀ z : Fin s.M.F, M₁.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 (by dsimp [M₁]; wr_omega)⟩ = s.M.lab z ∧
          M₁.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 (by dsimp [M₁]; wr_omega)⟩ =
            ⟨(s.M.t0 z).1, Nat.lt_of_lt_of_le (s.M.t0 z).2 (by dsimp [M₁]; wr_omega)⟩) ∧
        (∀ a b, a ≠ b →
          ((∃ e ∈ ([(u0, u1)] : List (ℕ × ℕ)), Joins e a b) ↔ s.c.IsOrdinary ∧ a ∈ s.c.ports ∧ b ∈ s.c.ports)) ∧
        ∀ u : Fin s.M.F, (s.c.IsOrdinary → ∀ hc : s.c.face < s.M.F, ¬ s.M.SameFace ⟨s.c.face, hc⟩ u) →
          M₁.lab ⟨u.1, Nat.lt_of_lt_of_le u.2 (by dsimp [M₁]; wr_omega)⟩ = s.M.lab u ∧
          M₁.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 (by dsimp [M₁]; wr_omega)⟩ =
            ⟨(s.M.faceStep u).1, Nat.lt_of_lt_of_le (s.M.faceStep u).2 (by dsimp [M₁]; wr_omega)⟩ ∧
          M₁.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 (by dsimp [M₁]; wr_omega)⟩ = s.M.faceLength u ∧
          (∀ ω, s.M.AppearsAround u ω → M₁.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 (by dsimp [M₁]; wr_omega)⟩ ω) ∧
          ∀ v : Fin s.M.F,
            M₁.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 (by dsimp [M₁]; wr_omega)⟩
              ⟨v.1, Nat.lt_of_lt_of_le v.2 (by dsimp [M₁]; wr_omega)⟩ ↔ s.M.SameFace u v := by
      refine ⟨by dsimp [M₁]; wr_omega, by dsimp [M₁]; wr_omega, hV1, hreal1, hchi1, hor1, hnode1, rfl, by simp,
        fun k hk => ?_, fun z => ?_, fun a b hab => ?_, fun u hu => ?_⟩
      · have hk0 : k = 0 := by simp at hk; wr_omega
        subst hk0
        exact ⟨by simp [M₁], hu01, hlab1_0, hlab1_1⟩
      · exact ⟨by simp [M₁], by
          change M₁.toMap.t0 (s.M.toMap.oldFlag z) = s.M.toMap.oldFlag (s.M.t0 z)
          exact s.M.toMap.extT0_old z⟩
      · have hord : s.c.IsOrdinary := by unfold Cell.IsOrdinary; wr_omega
        simpa [hord] using hadj1 a b hab
      · exact hunt1 u (hu (by unfold Cell.IsOrdinary; wr_omega) hcf)
    have hce1 : s.candF.length + 1 = (s.candE ++ [(u0, u1)]).length := by simp [hce_cf]
    rw [hce1, ← hF1_eq]
    sep_run
  · sep_step -- if kP == 3
    · have h3 : s.c.ports.length = 3 := hcond_1
      have hp0_el : s.c.ports[0]'(by wr_omega) = s.c.ports.getD 0 0 := (getD_eq_getElem_of_lt _).symm
      have hp1_el : s.c.ports[1]'(by wr_omega) = s.c.ports.getD 1 0 := (getD_eq_getElem_of_lt _).symm
      have hp2_el : s.c.ports[2]'(by wr_omega) = s.c.ports.getD 2 0 := (getD_eq_getElem_of_lt _).symm
      sep_step with hp0_eq; rw [hp0_el] at hp0_eq; subst hp0_eq -- p0 := mem[cPtr + 1]
      sep_step with hp1_eq; rw [hp1_el] at hp1_eq; subst hp1_eq -- p1 := mem[cPtr + 2]
      sep_step with hp2_eq; rw [hp2_el] at hp2_eq; subst hp2_eq -- p2 := mem[cPtr + 3]
      sep_step with hf_eq; subst hf_eq -- f := mem[fPtr]
      have hbuf' := hbuf
      rcases hbuf with ⟨hF_le_cap, ha0, ha1, ha2, hal, har, hget⟩
      have hbuf_find : ∀ z : Fin s.M.F,
          s.a0.getD z.1 0 = (s.M.t0 z).1 ∧ s.a1.getD z.1 0 = (s.M.t1 z).1 ∧
          s.al.getD z.1 0 = labCode (s.M.lab z) :=
        fun z => ⟨(hget z).1, (hget z).2.1, (hget z).2.2.2.1⟩
      sep_step from ⟨s.M, s.cap, s.a0, s.a1, s.al, ⟨s.c.face, hcf⟩, s.c.ports, s.out0⟩
        with _ hfc hret3 -- findP
      obtain ⟨hx0, hx1, hxy1, hne1, u0, u1, hlu0, hlu1, hu01, _, hcase3⟩ :=
        fill_ordinaryCell_raw hM hreal0 hnd (Or.inr h3) hfc
      obtain ⟨hx2, u2, hlu2, hu12, hu20, hy1y2, hne2, hz2z0, hne3, hF3_eq, hV3, hreal3, hchi3, hor3,
        hnode3, hl3_0, hl3_1, hl3_2, hl3_3, hl3_4, hl3_5, hadj3, hunt3⟩ := hcase3 h3
      wr_set M₁ := s.M.addEdge ⟨outL.getD 0 0, hx0⟩ ⟨outL.getD 1 0, hx1⟩
      wr_set M₂ := M₁.addEdge (s.M.toMap.oldFlag ⟨outL.getD 1 0, hx1⟩) (s.M.toMap.oldFlag ⟨outL.getD 2 0, hx2⟩)
      wr_set M₃ := M₂.addEdge (M₁.toMap.oldFlag (s.M.toMap.oldFlag ⟨outL.getD 2 0, hx2⟩)) (M₁.toMap.oldFlag s.M.toMap.newFlag2)
      have hV1 : M₁.IsValid := BaseMap.addEdge_isValid hM hxy1 hne1
      have hV2 : M₂.IsValid := BaseMap.addEdge_isValid hV1 hy1y2 hne2
      have hout_l : outL.length = 3 := hfc.1
      have hx0_el : outL[0]'(by wr_omega) = outL.getD 0 0 := (getD_eq_getElem_of_lt _).symm
      have hx1_el : outL[1]'(by wr_omega) = outL.getD 1 0 := (getD_eq_getElem_of_lt _).symm
      have hx2_el : outL[2]'(by wr_omega) = outL.getD 2 0 := (getD_eq_getElem_of_lt _).symm
      have hlu0_el : s.al[outL.getD 0 0]'(by wr_omega) = u0 + 1 := by
        rw [← getD_eq_getElem_of_lt, (hget ⟨outL.getD 0 0, hx0⟩).2.2.2.1, hlu0]; rfl
      have hlu1_el : s.al[outL.getD 1 0]'(by wr_omega) = u1 + 1 := by
        rw [← getD_eq_getElem_of_lt, (hget ⟨outL.getD 1 0, hx1⟩).2.2.2.1, hlu1]; rfl
      have hlu2_el : s.al[outL.getD 2 0]'(by wr_omega) = u2 + 1 := by
        rw [← getD_eq_getElem_of_lt, (hget ⟨outL.getD 2 0, hx2⟩).2.2.2.1, hlu2]; rfl
      sep_step; rw [hx0_el] -- x0 := mem[outC]
      sep_step; rw [hx1_el] -- x1 := mem[outC + 1]
      sep_step; rw [hx2_el] -- x2 := mem[outC + 2]
      sep_step with hu0_eq; rw [hlu0_el, Nat.add_sub_cancel] at hu0_eq; subst u0_1
      sep_step with hu1_eq; rw [hlu1_el, Nat.add_sub_cancel] at hu1_eq; subst u1_1
      sep_step with hu2_eq; rw [hlu2_el, Nat.add_sub_cancel] at hu2_eq; subst u2_1
      sep_step with hF0_eq; subst hF0_eq -- F0 := mem[stPtr]
      sep_step with hmc_eq; subst hmc_eq -- mc := mem[stPtr + 1]
      sep_step from ⟨s.M, s.cap, s.a0, s.a1, s.a2, s.al, s.ar, ⟨outL.getD 0 0, hx0⟩, ⟨outL.getD 1 0, hx1⟩⟩
        with hbuf1 hF1_ret -- addEdgeP 1
      subst hF1_ret
      sep_step from ⟨M₁, s.cap, a0', a1', a2', al', ar',
        s.M.toMap.oldFlag ⟨outL.getD 1 0, hx1⟩, s.M.toMap.oldFlag ⟨outL.getD 2 0, hx2⟩⟩
        with _ _ hbuf2 hF2_ret -- addEdgeP 2
      subst hF2_ret
      sep_step from ⟨M₂, s.cap, a0'_1, a1'_1, a2'_1, al'_1, ar'_1,
        M₁.toMap.oldFlag (s.M.toMap.oldFlag ⟨outL.getD 2 0, hx2⟩), M₁.toMap.oldFlag s.M.toMap.newFlag2⟩
        with _ _ hbuf3 hF3_ret -- addEdgeP 3
      subst hF3_ret
      have hpadE_len : (padList (s.eCap + s.eCap) (edgeCells s.candE)).length = s.eCap + s.eCap := by
        simp [padList, length_edgeCells]; wr_omega
      have hpadF_len : (padList s.eCap s.candF).length = s.eCap := by
        simp [padList]; wr_omega
      -- edge 0 + mc := mc + 1
      sep_step
      have hpadE_len0a : ((padList (s.eCap + s.eCap) (edgeCells s.candE)).set
          (s.candE.length + s.candE.length) u0).length = s.eCap + s.eCap := by
        rw [List.length_set, hpadE_len]
      sep_step
      sep_apply (show Assn.list cePtr (((padList (s.eCap + s.eCap) (edgeCells s.candE)).set
          (s.candE.length + s.candE.length) u0).set (s.candE.length + s.candE.length + 1) u1) =
        Assn.list cePtr (padList (s.eCap + s.eCap) (edgeCells (s.candE ++ [(u0, u1)]))) by
        rw [padList_set_edge (by wr_omega : s.candE.length + 1 ≤ s.eCap)])
      have hpadE_len1 : (padList (s.eCap + s.eCap) (edgeCells (s.candE ++ [(u0, u1)]))).length =
          s.eCap + s.eCap := by simp [padList, length_edgeCells]; wr_omega
      sep_step
      sep_apply (show Assn.list cfPtr ((padList s.eCap s.candF).set s.candE.length s.M.F) =
        Assn.list cfPtr (padList s.eCap (s.candF ++ [s.M.F])) by
        rw [hce_cf, padList_set_append (by wr_omega : s.candF.length < s.eCap)])
      have hpadF_len1 : (padList s.eCap (s.candF ++ [s.M.F])).length = s.eCap := by
        simp [padList]; wr_omega
      sep_step with hmc1; subst hmc1
      -- edge 1 + mc := mc + 1
      sep_step
      have hpadE_len1a : ((padList (s.eCap + s.eCap) (edgeCells (s.candE ++ [(u0, u1)]))).set
          (s.candE.length + s.candE.length + 2) u1).length = s.eCap + s.eCap := by
        rw [List.length_set, hpadE_len1]
      sep_step
      have hlen1 : (s.candE ++ [(u0, u1)]).length = s.candE.length + 1 := by simp
      sep_apply (show Assn.list cePtr (((padList (s.eCap + s.eCap) (edgeCells (s.candE ++ [(u0, u1)]))).set
          (s.candE.length + s.candE.length + 2) u1).set (s.candE.length + s.candE.length + 3) u2) =
        Assn.list cePtr (padList (s.eCap + s.eCap) (edgeCells (s.candE ++ [(u0, u1)] ++ [(u1, u2)]))) by
        rw [show s.candE.length + s.candE.length + 2 =
            (s.candE ++ [(u0, u1)]).length + (s.candE ++ [(u0, u1)]).length by wr_omega,
          show s.candE.length + s.candE.length + 3 =
            (s.candE ++ [(u0, u1)]).length + (s.candE ++ [(u0, u1)]).length + 1 by wr_omega,
          padList_set_edge (by wr_omega : (s.candE ++ [(u0, u1)]).length + 1 ≤ s.eCap)])
      have hpadE_len2 : (padList (s.eCap + s.eCap) (edgeCells (s.candE ++ [(u0, u1)] ++ [(u1, u2)]))).length =
          s.eCap + s.eCap := by simp [padList, length_edgeCells]; wr_omega
      sep_step
      have hf1 : (s.candF ++ [s.M.F]).length = s.candF.length + 1 := by simp
      sep_apply (show Assn.list cfPtr ((padList s.eCap (s.candF ++ [s.M.F])).set
          (s.candE.length + 1) (s.M.F + 4)) =
        Assn.list cfPtr (padList s.eCap (s.candF ++ [s.M.F] ++ [s.M.F + 4])) by
        rw [show s.candE.length + 1 = (s.candF ++ [s.M.F]).length by wr_omega,
          padList_set_append (by wr_omega : (s.candF ++ [s.M.F]).length < s.eCap)])
      have hpadF_len2 : (padList s.eCap (s.candF ++ [s.M.F] ++ [s.M.F + 4])).length = s.eCap := by
        simp [padList]; wr_omega
      sep_step with hmc2; subst hmc2
      -- edge 2 + mc := mc + 1
      sep_step
      have hpadE_len2a : ((padList (s.eCap + s.eCap) (edgeCells (s.candE ++ [(u0, u1)] ++ [(u1, u2)]))).set
          (s.candE.length + s.candE.length + 4) u2).length = s.eCap + s.eCap := by
        rw [List.length_set, hpadE_len2]
      sep_step; sep_step; sep_step with hmc3; subst hmc3
      sep_step; sep_step -- mem[stPtr] := F3; mem[stPtr + 1] := mc
      have hlen2 : (s.candE ++ [(u0, u1)] ++ [(u1, u2)]).length = s.candE.length + 1 + 1 := by simp
      rw [show s.candE.length + s.candE.length + 4 =
          (s.candE ++ [(u0, u1)] ++ [(u1, u2)]).length + (s.candE ++ [(u0, u1)] ++ [(u1, u2)]).length by wr_omega,
        show s.candE.length + s.candE.length + 5 =
          (s.candE ++ [(u0, u1)] ++ [(u1, u2)]).length + (s.candE ++ [(u0, u1)] ++ [(u1, u2)]).length + 1 by wr_omega,
        padList_set_edge (by wr_omega : (s.candE ++ [(u0, u1)] ++ [(u1, u2)]).length + 1 ≤ s.eCap)]
      rw [show s.candE ++ [(u0, u1)] ++ [(u1, u2)] ++ [(u2, u0)] = s.candE ++ [(u0, u1), (u1, u2), (u2, u0)] by simp]
      have hM1F4 : M₁.F + 4 = s.M.F + 4 + 4 := rfl
      have hf2 : s.candE.length + 1 + 1 = (s.candF ++ [s.M.F] ++ [s.M.F + 4]).length := by simp [hce_cf]
      rw [hM1F4, hf2,
        padList_set_append (by wr_omega : (s.candF ++ [s.M.F] ++ [s.M.F + 4]).length < s.eCap)]
      rw [show s.candF ++ [s.M.F] ++ [s.M.F + 4] ++ [s.M.F + 4 + 4] =
          s.candF ++ [s.M.F, s.M.F + 4, s.M.F + 8] by simp [show s.M.F + 4 + 4 = s.M.F + 8 by wr_omega]]
      sep_apply (cell_encode_split cPtr s.c).symm
      have hcost : ordCellDrawCost s.M s.c = 140 * s.M.faceLength ⟨s.c.face, hcf⟩ + 1100 := by
        simp [ordCellDrawCost, h3, hcf]
      have hpost_pure : ∃ hF : s.M.F ≤ M₃.F,
          M₃.F ≤ s.M.F + 12 ∧ M₃.IsValid ∧ (∀ z, M₃.real z = false) ∧
          M₃.eulerChar = s.M.eulerChar ∧ (M₃.IsOrientable ↔ s.M.IsOrientable) ∧
          (∀ v, M₃.IsNode v ↔ s.M.IsNode v) ∧
          ([(u0, u1), (u1, u2), (u2, u0)] : List (ℕ × ℕ)).length = ([s.M.F, s.M.F + 4, s.M.F + 8] : List ℕ).length ∧
          ([(u0, u1), (u1, u2), (u2, u0)] : List (ℕ × ℕ)).length ≤ 3 ∧
          (∀ k (hk : k < ([(u0, u1), (u1, u2), (u2, u0)] : List (ℕ × ℕ)).length),
            ∃ hf : ([s.M.F, s.M.F + 4, s.M.F + 8] : List ℕ).getD k 0 < M₃.F,
              (([(u0, u1), (u1, u2), (u2, u0)] : List (ℕ × ℕ)).getD k (0, 0)).1 ≠
                (([(u0, u1), (u1, u2), (u2, u0)] : List (ℕ × ℕ)).getD k (0, 0)).2 ∧
              M₃.lab ⟨([s.M.F, s.M.F + 4, s.M.F + 8] : List ℕ).getD k 0, hf⟩ =
                some (([(u0, u1), (u1, u2), (u2, u0)] : List (ℕ × ℕ)).getD k (0, 0)).1 ∧
              M₃.lab (M₃.t0 ⟨([s.M.F, s.M.F + 4, s.M.F + 8] : List ℕ).getD k 0, hf⟩) =
                some (([(u0, u1), (u1, u2), (u2, u0)] : List (ℕ × ℕ)).getD k (0, 0)).2) ∧
          (∀ z : Fin s.M.F, M₃.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 (by dsimp [M₃, M₂, M₁]; wr_omega)⟩ = s.M.lab z ∧
            M₃.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 (by dsimp [M₃, M₂, M₁]; wr_omega)⟩ =
              ⟨(s.M.t0 z).1, Nat.lt_of_lt_of_le (s.M.t0 z).2 (by dsimp [M₃, M₂, M₁]; wr_omega)⟩) ∧
          (∀ a b, a ≠ b →
            ((∃ e ∈ ([(u0, u1), (u1, u2), (u2, u0)] : List (ℕ × ℕ)), Joins e a b) ↔
              s.c.IsOrdinary ∧ a ∈ s.c.ports ∧ b ∈ s.c.ports)) ∧
          ∀ u : Fin s.M.F, (s.c.IsOrdinary → ∀ hc : s.c.face < s.M.F, ¬ s.M.SameFace ⟨s.c.face, hc⟩ u) →
            M₃.lab ⟨u.1, Nat.lt_of_lt_of_le u.2 (by dsimp [M₃, M₂, M₁]; wr_omega)⟩ = s.M.lab u ∧
            M₃.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 (by dsimp [M₃, M₂, M₁]; wr_omega)⟩ =
              ⟨(s.M.faceStep u).1, Nat.lt_of_lt_of_le (s.M.faceStep u).2 (by dsimp [M₃, M₂, M₁]; wr_omega)⟩ ∧
            M₃.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 (by dsimp [M₃, M₂, M₁]; wr_omega)⟩ = s.M.faceLength u ∧
            (∀ ω, s.M.AppearsAround u ω → M₃.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 (by dsimp [M₃, M₂, M₁]; wr_omega)⟩ ω) ∧
            ∀ v : Fin s.M.F,
              M₃.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 (by dsimp [M₃, M₂, M₁]; wr_omega)⟩
                ⟨v.1, Nat.lt_of_lt_of_le v.2 (by dsimp [M₃, M₂, M₁]; wr_omega)⟩ ↔ s.M.SameFace u v := by
        refine ⟨by dsimp [M₃, M₂, M₁]; wr_omega, by dsimp [M₃, M₂, M₁]; wr_omega, hV3, hreal3, hchi3, hor3, hnode3,
          rfl, by simp, fun k hk => ?_, fun z => ?_, fun a b hab => ?_, fun u hu => ?_⟩
        · have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; wr_omega
          rcases hk3 with rfl | rfl | rfl
          · exact ⟨by simp [M₃, M₂, M₁]; wr_omega, hu01, hl3_0, hl3_1⟩
          · exact ⟨by simp [M₃, M₂, M₁], hu12, hl3_2, hl3_3⟩
          · exact ⟨by simp [M₃, M₂, M₁], hu20, hl3_4, hl3_5⟩
        · have hz1 : z.1 < M₁.F := by dsimp [M₁]; wr_omega
          have hz2 : z.1 < M₂.F := by dsimp [M₂, M₁]; wr_omega
          refine ⟨by simp [M₃, M₂, M₁, z.2, hz1, hz2], ?_⟩
          have ht1 : M₁.toMap.t0 (s.M.toMap.oldFlag z) = s.M.toMap.oldFlag (s.M.t0 z) := s.M.toMap.extT0_old z
          have ht2 : M₂.toMap.t0 (M₁.toMap.oldFlag (s.M.toMap.oldFlag z)) =
              M₁.toMap.oldFlag (s.M.toMap.oldFlag (s.M.t0 z)) :=
            (M₁.toMap.extT0_old (s.M.toMap.oldFlag z)).trans (congrArg M₁.toMap.oldFlag ht1)
          have ht3 : M₃.toMap.t0 (M₂.toMap.oldFlag (M₁.toMap.oldFlag (s.M.toMap.oldFlag z))) =
              M₂.toMap.oldFlag (M₁.toMap.oldFlag (s.M.toMap.oldFlag (s.M.t0 z))) :=
            (M₂.toMap.extT0_old (M₁.toMap.oldFlag (s.M.toMap.oldFlag z))).trans (congrArg M₂.toMap.oldFlag ht2)
          exact ht3
        · have hord : s.c.IsOrdinary := by unfold Cell.IsOrdinary; wr_omega
          simpa [hord] using hadj3 a b hab
        · exact hunt3 u (hu (by unfold Cell.IsOrdinary; wr_omega) hcf)
      have hce3 : (s.candF ++ [s.M.F] ++ [s.M.F + 4]).length + 1 =
          (s.candE ++ [(u0, u1), (u1, u2), (u2, u0)]).length := by simp [hce_cf]
      have hF3_eq' : M₂.F + 4 = M₃.F := by simp [M₃, M₂, M₁]
      rw [hce3, hF3_eq']
      sep_run
      simp [M₁]; wr_omega
    · sep_apply (cell_encode_split cPtr s.c).symm
      have hpost_pure : ∃ hF : s.M.F ≤ s.M.F,
          s.M.F ≤ s.M.F + 12 ∧ s.M.IsValid ∧ (∀ z, s.M.real z = false) ∧
          s.M.eulerChar = s.M.eulerChar ∧ (s.M.IsOrientable ↔ s.M.IsOrientable) ∧
          (∀ v, s.M.IsNode v ↔ s.M.IsNode v) ∧
          ([] : List (ℕ × ℕ)).length = ([] : List ℕ).length ∧ ([] : List (ℕ × ℕ)).length ≤ 3 ∧
          (∀ k (hk : k < ([] : List (ℕ × ℕ)).length),
            ∃ hf : ([] : List ℕ).getD k 0 < s.M.F,
              (([] : List (ℕ × ℕ)).getD k (0, 0)).1 ≠ (([] : List (ℕ × ℕ)).getD k (0, 0)).2 ∧
              s.M.lab ⟨([] : List ℕ).getD k 0, hf⟩ = some (([] : List (ℕ × ℕ)).getD k (0, 0)).1 ∧
              s.M.lab (s.M.t0 ⟨([] : List ℕ).getD k 0, hf⟩) = some (([] : List (ℕ × ℕ)).getD k (0, 0)).2) ∧
          (∀ z : Fin s.M.F, s.M.lab z = s.M.lab z ∧ s.M.t0 z = s.M.t0 z) ∧
          (∀ a b, a ≠ b → ((∃ e ∈ ([] : List (ℕ × ℕ)), Joins e a b) ↔ s.c.IsOrdinary ∧ a ∈ s.c.ports ∧ b ∈ s.c.ports)) ∧
          ∀ u : Fin s.M.F, (s.c.IsOrdinary → ∀ hc : s.c.face < s.M.F, ¬ s.M.SameFace ⟨s.c.face, hc⟩ u) →
            s.M.lab u = s.M.lab u ∧ s.M.faceStep u = s.M.faceStep u ∧ s.M.faceLength u = s.M.faceLength u ∧
            (∀ ω, s.M.AppearsAround u ω → s.M.AppearsAround u ω) ∧
            ∀ v : Fin s.M.F, s.M.SameFace u v ↔ s.M.SameFace u v := by
        refine ⟨le_rfl, by wr_omega, hM, hreal0, rfl, Iff.rfl, fun _ => Iff.rfl, rfl, by decide,
          fun _ hk => by simp at hk, fun _ => ⟨rfl, rfl⟩, fun a b hab => ?_,
          fun _ _ => ⟨rfl, rfl, rfl, fun _ h => h, fun _ => Iff.rfl⟩⟩
        simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
        intro hord ha hb
        unfold Cell.IsOrdinary at hord
        have hle1 : s.c.ports.length ≤ 1 := by wr_omega
        rcases List.mem_iff_getElem.mp ha with ⟨ia, hia, rfl⟩
        rcases List.mem_iff_getElem.mp hb with ⟨ib, hib, rfl⟩
        have hia0 : ia = 0 := by wr_omega
        have hib0 : ib = 0 := by wr_omega
        subst hia0; subst hib0; exact hab rfl
      have hcost : ordCellDrawCost s.M s.c = 120 := by
        simp [ordCellDrawCost, hcond, hcond_1]
      rw [show s.candE = s.candE ++ [] by simp, show s.candF = s.candF ++ [] by simp]
      sep_run

/-! ## 6. `mapMarkRealList`: mark deduplicated chord flags real in O(mSimple + 1) time -/

/-- Mark the 4-flag edge orbit of `candF[origE[j]]` real in `(t0, t2, real)` for `j = 0..mSimple-1`. -/
wram_def mapMarkRealList (t0, t2, real, candF, origE, mSimple) {
  j := 0
  while j < mSimple {
    k := mem[origE + j]
    f := mem[candF + k]
    f0 := mem[t0 + f]
    f2 := mem[t2 + f]
    f02 := mem[t0 + f2]
    mem[real + f] := 1
    mem[real + f0] := 1
    mem[real + f2] := 1
    mem[real + f02] := 1
    j := j + 1
  }
  return 0
}

/-- Input bundle for `mapMarkRealList`. -/
structure MapMarkRealInput where
  M : BaseMap
  cap : ℕ
  a0 : List ℕ
  a1 : List ℕ
  a2 : List ℕ
  al : List ℕ
  ar : List ℕ
  candF : List ℕ
  origE : List ℕ

/-- Specification of `mapMarkRealList`. -/
def mapMarkRealListSpec (w : ℕ) : Spec MapMarkRealInput where
  pre := fun s args => ⨆ (p0 : ℕ) (p2 : ℕ) (pr : ℕ) (cfPtr : ℕ) (oePtr : ℕ),
    ⌜args = [p0, p2, pr, cfPtr, oePtr, s.origE.length] ∧
      s.M.IsValid ∧ BaseMapBuf s.M s.cap s.a0 s.a1 s.a2 s.al s.ar ∧
      (∀ j < s.origE.length, s.origE.getD j 0 < s.candF.length ∧
        s.candF.getD (s.origE.getD j 0) 0 < s.M.F) ∧
      s.origE.length < 2 ^ w ∧ s.cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list p0 s.a0 * Assn.list p2 s.a2 * Assn.list pr s.ar *
    Assn.list cfPtr s.candF * Assn.list oePtr s.origE
  post := fun s args _ => ⨆ (p0 : ℕ) (p2 : ℕ) (pr : ℕ) (cfPtr : ℕ) (oePtr : ℕ) (ar' : List ℕ),
    let fs := s.origE.map fun k => s.candF.getD k 0
    ⌜args = [p0, p2, pr, cfPtr, oePtr, s.origE.length] ∧
      BaseMapBuf (markRealListFn s.M fs) s.cap s.a0 s.a1 s.a2 s.al ar'⌝ *
    Assn.list p0 s.a0 * Assn.list p2 s.a2 * Assn.list pr ar' *
    Assn.list cfPtr s.candF * Assn.list oePtr s.origE

private lemma baseMapBuf_markReal {M : BaseMap} {cap : ℕ} {a0 a1 a2 al ar : List ℕ}
    (hbuf : BaseMapBuf M cap a0 a1 a2 al ar) (x : Fin M.F) :
    let f0 := (M.t0 x).1
    let f2 := (M.t2 x).1
    let f02 := (M.t0 (M.t2 x)).1
    BaseMapBuf (M.markReal x) cap a0 a1 a2 al
      ((((ar.set x.1 1).set f0 1).set f2 1).set f02 1) := by
  rcases hbuf with ⟨hFcap, h0, h1, h2, hl, hr, hget⟩
  refine ⟨hFcap, h0, h1, h2, hl, by simp [hr], fun z => ?_⟩
  have hz := hget z
  refine ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, ?_⟩
  simp only [list_getD_set_eq, List.length_set, hr,
    show x.1 < cap by wr_omega, show (M.t0 x).1 < cap by wr_omega,
    show (M.t2 x).1 < cap by wr_omega, show (M.t0 (M.t2 x)).1 < cap by wr_omega]
  have h1' : (z == x) = decide (z.1 = x.1) := by
    by_cases h : z = x
    · rw [h]; simp
    · have hne : z.1 ≠ x.1 := fun he => h (Fin.ext he)
      simp [h, hne]
  have h2' : (z == M.t0 x) = decide (z.1 = (M.t0 x).1) := by
    by_cases h : z = M.t0 x
    · rw [h]; simp
    · have hne : z.1 ≠ (M.t0 x).1 := fun he => h (Fin.ext he)
      simp [h, hne]
  have h3' : (z == M.t2 x) = decide (z.1 = (M.t2 x).1) := by
    by_cases h : z = M.t2 x
    · rw [h]; simp
    · have hne : z.1 ≠ (M.t2 x).1 := fun he => h (Fin.ext he)
      simp [h, hne]
  have h4' : (z == M.t0 (M.t2 x)) = decide (z.1 = (M.t0 (M.t2 x)).1) := by
    by_cases h : z = M.t0 (M.t2 x)
    · rw [h]; simp
    · have hne : z.1 ≠ (M.t0 (M.t2 x)).1 := fun he => h (Fin.ext he)
      simp [h, hne]
  rw [h1', h2', h3', h4']
  split_ifs <;> simp_all

private lemma markRealListFn_append (M : BaseMap) (xs ys : List ℕ) :
    markRealListFn M (xs ++ ys) = markRealListFn (markRealListFn M xs) ys := by
  induction xs generalizing M with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, markRealListFn]
    split_ifs <;> exact ih _

theorem mapMarkRealList_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mapMarkRealList) :
    Meets w p f ((mapMarkRealListSpec w).withCost fun s _ => 90 * s.origE.length + 30) := by
  sep_enter s with hM hbuf hlt hoeFit hcapFit hw1
  wr_set fs := s.origE.map fun k => s.candF.getD k 0
  have hfs_len : fs.length = s.origE.length := List.length_map ..
  sep_step -- j := 0
  sep_while (fun (st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨[p0, p2, pr, cfPtr, oePtr, s.origE.length, st.1,
         st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
        st.1 ≤ s.origE.length ∧
          BaseMapBuf (markRealListFn s.M (fs.take st.1)) s.cap s.a0 s.a1 s.a2 s.al st.2.1,
        85 * (s.origE.length - st.1) + 15,
        [Assn.list p0 s.a0, Assn.list p2 s.a2, Assn.list pr st.2.1,
         Assn.list cfPtr s.candF, Assn.list oePtr s.origE]⟩ : SInv))
    (fun st => s.origE.length - st.1)
    from (0, s.ar, 0, 0, 0, 0, 0)
    with ⟨j, ar', rk, rf, rf0, rf2, rf02⟩
  · have hlt_j := hlt j hcond
    have hMcur_F : (markRealListFn s.M (fs.take j)).F = s.M.F := markRealListFn_F s.M _
    have hk_el : s.origE[j]'hcond = s.origE.getD j 0 := (getD_eq_getElem_of_lt _).symm
    wr_set k := s.origE.getD j 0
    have hf_el : s.candF[k]'hlt_j.1 = s.candF.getD k 0 := (getD_eq_getElem_of_lt _).symm
    wr_set fl := s.candF.getD k 0
    have hfl_lt : fl < (markRealListFn s.M (fs.take j)).F := hMcur_F ▸ hlt_j.2
    let x : Fin (markRealListFn s.M (fs.take j)).F := ⟨fl, hfl_lt⟩
    rcases hinv_1 with ⟨hFcap, ha0, ha1, ha2, hal, har, hget⟩
    have hf0_el : s.a0[fl]'(by wr_omega) = ((markRealListFn s.M (fs.take j)).t0 x).1 := by
      rw [← getD_eq_getElem_of_lt]; exact (hget x).1
    have hf2_el : s.a2[fl]'(by wr_omega) = ((markRealListFn s.M (fs.take j)).t2 x).1 := by
      rw [← getD_eq_getElem_of_lt]; exact (hget x).2.2.1
    have hf2_lt : ((markRealListFn s.M (fs.take j)).t2 x).1 < s.cap := by wr_omega
    have hf02_el : s.a0[((markRealListFn s.M (fs.take j)).t2 x).1]'(by wr_omega) =
        ((markRealListFn s.M (fs.take j)).t0 ((markRealListFn s.M (fs.take j)).t2 x)).1 := by
      rw [← getD_eq_getElem_of_lt]; exact (hget ((markRealListFn s.M (fs.take j)).t2 x)).1
    have hstep_buf := baseMapBuf_markReal ⟨hFcap, ha0, ha1, ha2, hal, har, hget⟩ x
    have htake : fs.take (j + 1) = fs.take j ++ [fl] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega : j < fs.length), Option.toList_some]
      congr 1; simp only [fs, List.getElem_map, fl, k]; rw [hk_el]
    have hfn_eq : markRealListFn s.M (fs.take (j + 1)) = (markRealListFn s.M (fs.take j)).markReal x := by
      rw [htake, markRealListFn_append]
      simp [markRealListFn, hfl_lt, x]
    sep_step with hk_eq; rw [hk_el] at hk_eq; subst hk_eq
    sep_step with hf_eq; rw [hf_el] at hf_eq; subst hf_eq
    sep_step with hf0_eq; rw [hf0_el] at hf0_eq; subst hf0_eq
    sep_step with hf2_eq; rw [hf2_el] at hf2_eq; subst hf2_eq
    sep_step with hf02_eq; rw [hf02_el] at hf02_eq; subst hf02_eq
    sep_step; sep_step; sep_step; sep_step; sep_step
    rw [hfn_eq]
    exact hstep_buf
  · have hj_eq : j = s.origE.length := by wr_omega
    rw [hj_eq, ← hfs_len, List.take_length] at hinv_1
    sep_run

/-! ## 7. `ordCellsBuildMap`: full base-map construction for Lemma 6.1 -/

/-- Space in words needed by `ordCellsBuildMap` for a rendition `(R.map, R.cells)` on a graph with
`n` vertices (`F₀ = R.map.F`, `cCnt = R.cells.length`, `Fcap = F₀ + 12 * cCnt`, `eCap = 3 * cCnt`):
- `5 * Fcap` for the 5 flag buffers `(t0, t1, t2, lab, real)`
- `2 + 6 * cCnt` for the candidate graph `G_cand.encode` (`n, mCand, 2 * eCap`)
- `3 * cCnt` for `candF`
- `5` words for `(stPtr[0..1], outC[0..2])`
- `n + 1 + 12 * cCnt` for `incBuild` on `G_cand` (`mCand ≤ 3 * cCnt`)
- `2 + 9 * cCnt + n` for `simpleShadow` on `G_cand`. -/
def ordCellsMapSpace (n F₀ cCnt : ℕ) : ℕ :=
  5 * (F₀ + 12 * cCnt) + 2 * n + 30 * cCnt + 10

/-- Pack `(t0, t1, t2, lab, real)` of length `F` (from capacity-`cap` buffers) into `outPtr` as
`M.encode`. Returns `1 + 5 * F`. -/
wram_def mapPackBase (copyP : ℕ) (t0, t1, t2, lab, real, F, outPtr) {
  mem[outPtr] := F
  cur := outPtr + 1
  u := copyP(t0, cur, F)
  cur := cur + F
  u := copyP(t1, cur, F)
  cur := cur + F
  u := copyP(t2, cur, F)
  cur := cur + F
  u := copyP(lab, cur, F)
  cur := cur + F
  u := copyP(real, cur, F)
  return 1 + 5 * F
}

/-- Input bundle for `mapPackBase`. -/
structure MapPackBaseInput where
  M : BaseMap
  cap : ℕ
  a0 : List ℕ
  a1 : List ℕ
  a2 : List ℕ
  al : List ℕ
  ar : List ℕ

/-- Specification of `mapPackBase`. -/
def mapPackBaseSpec (w : ℕ) : Spec MapPackBaseInput where
  pre := fun s args => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pl : ℕ) (pr : ℕ) (outPtr : ℕ),
    ⌜args = [p0, p1, p2, pl, pr, s.M.F, outPtr] ∧
      BaseMapBuf s.M s.cap s.a0 s.a1 s.a2 s.al s.ar ∧
      outPtr + (1 + 5 * s.M.F) < 2 ^ w ∧ 5 < 2 ^ w⌝ *
    Assn.list p0 s.a0 * Assn.list p1 s.a1 * Assn.list p2 s.a2 * Assn.list pl s.al * Assn.list pr s.ar *
    Assn.block outPtr (1 + 5 * s.M.F)
  post := fun s args ret => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pl : ℕ) (pr : ℕ) (outPtr : ℕ),
    ⌜args = [p0, p1, p2, pl, pr, s.M.F, outPtr] ∧ ret = 1 + 5 * s.M.F⌝ *
    Assn.list p0 s.a0 * Assn.list p1 s.a1 * Assn.list p2 s.a2 * Assn.list pl s.al * Assn.list pr s.ar *
    Assn.list outPtr s.M.encode

private lemma baseMap_take_eq {M : BaseMap} {cap : ℕ} {a0 a1 a2 al ar : List ℕ}
    (hbuf : BaseMapBuf M cap a0 a1 a2 al ar) :
    a0.take M.F = (List.ofFn fun z : Fin M.F => (M.t0 z).1) ∧
    a1.take M.F = (List.ofFn fun z : Fin M.F => (M.t1 z).1) ∧
    a2.take M.F = (List.ofFn fun z : Fin M.F => (M.t2 z).1) ∧
    al.take M.F = (List.ofFn fun z : Fin M.F => labCode (M.lab z)) ∧
    ar.take M.F = (List.ofFn fun z : Fin M.F => (M.real z).toNat) := by
  rcases hbuf with ⟨hFcap, h0, h1, h2, hl, hr, hget⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply List.ext_getElem
    · simp [h0, h1, h2, hl, hr, hFcap]
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_ofFn]
      rw [← getD_eq_getElem_of_lt]
      first
      | exact (hget ⟨i, by simpa using hi2⟩).1
      | exact (hget ⟨i, by simpa using hi2⟩).2.1
      | exact (hget ⟨i, by simpa using hi2⟩).2.2.1
      | exact (hget ⟨i, by simpa using hi2⟩).2.2.2.1
      | exact (hget ⟨i, by simpa using hi2⟩).2.2.2.2

private lemma list_split_at_len (p : ℕ) (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) :
    Assn.list p l = Assn.list p (l.take k) * Assn.list (p + k) (l.drop k) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [Assn.list_append, List.length_take_of_le hk]

private lemma baseMap_encode_split (p : ℕ) (M : BaseMap) :
    Assn.list p M.encode =
      (p ↦ M.F) *
      Assn.list (p + 1) (List.ofFn fun z : Fin M.F => (M.t0 z).1) *
      Assn.list (p + 1 + M.F) (List.ofFn fun z : Fin M.F => (M.t1 z).1) *
      Assn.list (p + 1 + M.F + M.F) (List.ofFn fun z : Fin M.F => (M.t2 z).1) *
      Assn.list (p + 1 + M.F + M.F + M.F) (List.ofFn fun z : Fin M.F => labCode (M.lab z)) *
      Assn.list (p + 1 + M.F + M.F + M.F + M.F) (List.ofFn fun z : Fin M.F => (M.real z).toNat) := by
  unfold BaseMap.encode NodeMap.encode Map.encode
  simp only [List.cons_append, Assn.list_cons, Assn.list_append, List.length_append, List.length_ofFn,
    ← Nat.add_assoc]
  ac_rfl

private lemma block_split_pack (p F : ℕ) :
    Assn.block p (1 + 5 * F) ≤
      ⨆ (v0 : ℕ) (b0 : List ℕ) (b1 : List ℕ) (b2 : List ℕ) (b3 : List ℕ) (b4 : List ℕ),
        ⌜b0.length = F ∧ b1.length = F ∧ b2.length = F ∧ b3.length = F ∧ b4.length = F⌝ *
        (p ↦ v0) * Assn.list (p + 1) b0 * Assn.list (p + 1 + F) b1 *
        Assn.list (p + 1 + F + F) b2 * Assn.list (p + 1 + F + F + F) b3 *
        Assn.list (p + 1 + F + F + F + F) b4 := by
  refine Assn.block_le_iff.mpr fun l hl => ?_
  cases l with
  | nil => simp at hl; wr_omega
  | cons v0 rest =>
    have hrest : rest.length = 5 * F := by simp at hl; wr_omega
    let b0 := rest.take F
    let b1 := (rest.drop F).take F
    let b2 := (rest.drop (2 * F)).take F
    let b3 := (rest.drop (3 * F)).take F
    let b4 := (rest.drop (4 * F)).take F
    have hb0 : b0.length = F := by simp [b0, hrest]; wr_omega
    have hb1 : b1.length = F := by simp [b1, hrest]; wr_omega
    have hb2 : b2.length = F := by simp [b2, hrest]; wr_omega
    have hb3 : b3.length = F := by simp [b3, hrest]; wr_omega
    have hb4 : b4.length = F := by simp [b4, hrest]; wr_omega
    have hcat : rest = b0 ++ (b1 ++ (b2 ++ (b3 ++ b4))) := by
      have hstep : ∀ k, rest.drop (k * F) = (rest.drop (k * F)).take F ++ rest.drop ((k + 1) * F) := fun k => by
        rw [show (k + 1) * F = k * F + F by ring, ← List.drop_drop, List.take_append_drop]
      have h5 : rest.drop (5 * F) = [] := List.drop_eq_nil_of_le (by wr_omega)
      have h0' : rest = rest.drop (0 * F) := by simp
      conv_lhs =>
        rw [h0', hstep 0, hstep 1, hstep 2, hstep 3, hstep 4, h5, List.append_nil]
      simp [b0, b1, b2, b3, b4]
    refine Assn.le_iSup_of v0 (Assn.le_iSup_of b0 (Assn.le_iSup_of b1
      (Assn.le_iSup_of b2 (Assn.le_iSup_of b3 (Assn.le_iSup_of b4 ?_)))))
    rw [Assn.pure_of_holds ⟨hb0, hb1, hb2, hb3, hb4⟩, one_mul, Assn.list_cons, hcat]
    simp only [Assn.list_append, hb0, hb1, hb2, hb3]
    exact le_of_eq (by ac_rfl)

set_option maxHeartbeats 600000 in
theorem mapPackBase_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (mapPackBase copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((mapPackBaseSpec w).withCost fun s _ => 100 * s.M.F + 140) := by
  sep_enter s with hbuf houtFit hw1
  obtain ⟨ht0, ht1, ht2, htl, htr⟩ := baseMap_take_eq hbuf
  rcases hbuf with ⟨hFcap, h0, h1, h2, hl, hr, _⟩
  sep_apply block_split_pack outPtr s.M.F
  sep_apply list_split_at_len p0 s.a0 s.M.F (by wr_omega)
  sep_apply list_split_at_len p1 s.a1 s.M.F (by wr_omega)
  sep_apply list_split_at_len p2 s.a2 s.M.F (by wr_omega)
  sep_apply list_split_at_len pl s.al s.M.F (by wr_omega)
  sep_apply list_split_at_len pr s.ar s.M.F (by wr_omega)
  have htl0 : (s.a0.take s.M.F).length = s.M.F := by rw [ht0]; simp
  have htl1 : (s.a1.take s.M.F).length = s.M.F := by rw [ht1]; simp
  have htl2 : (s.a2.take s.M.F).length = s.M.F := by rw [ht2]; simp
  have htll : (s.al.take s.M.F).length = s.M.F := by rw [htl]; simp
  have htlr : (s.ar.take s.M.F).length = s.M.F := by rw [htr]; simp
  sep_step -- mem[outPtr] := F
  sep_step -- cur := outPtr + 1
  sep_step from (s.a0.take s.M.F, b0) -- copy t0
  sep_step with hc1; subst hc1
  sep_step from (s.a1.take s.M.F, b1) -- copy t1
  sep_step with hc2; subst hc2
  sep_step from (s.a2.take s.M.F, b2) -- copy t2
  sep_step with hc3; subst hc3
  sep_step from (s.al.take s.M.F, b3) -- copy lab
  sep_step with hc4; subst hc4
  sep_step from (s.ar.take s.M.F, b4) -- copy real
  sep_apply (list_split_at_len p0 s.a0 s.M.F (by wr_omega)).symm
  sep_apply (list_split_at_len p1 s.a1 s.M.F (by wr_omega)).symm
  sep_apply (list_split_at_len p2 s.a2 s.M.F (by wr_omega)).symm
  sep_apply (list_split_at_len pl s.al s.M.F (by wr_omega)).symm
  sep_apply (list_split_at_len pr s.ar s.M.F (by wr_omega)).symm
  rw [ht0, ht1, ht2, htl, htr]
  sep_apply (baseMap_encode_split outPtr s.M).symm
  sep_run
  rw [List.length_ofFn, List.length_ofFn, List.length_ofFn, List.length_ofFn, List.length_ofFn]
  clear * -; wr_omega

/-- Loop over all `cCnt` encoded cells starting at `cellsPtr`, calling `ordCellDrawOne` on each. -/
wram_def ordCellsDrawLoop (drawOneP : ℕ)
    (t0, t1, t2, lab, real, cellsPtr, cCnt, stPtr, candE, candF, outC) {
  i := 0
  cur := cellsPtr
  while i < cCnt {
    cur := drawOneP(t0, t1, t2, lab, real, cur, stPtr, candE, candF, outC)
    i := i + 1
  }
  return cur
}

/-- Sum of `ordCellDrawCost` over all non-vortex cells of `R.cells` is `O(R.map.F + R.cells.length)`
because distinct cells occupy distinct faces of `R.map`. -/
theorem sum_faceLength_distinct_faces {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hface : ∀ c ∈ cs, c.face < M.F)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    (∑ i : Fin cs.length, M.faceLength ⟨cs[i].face, hface cs[i] (List.getElem_mem i.2)⟩) ≤ M.F := by
  classical
  let orb : Fin cs.length → Finset (Fin M.F) := fun i =>
    Finset.univ.filter fun z => M.SameFaceOrbit ⟨cs[i].face, hface cs[i] (List.getElem_mem i.2)⟩ z
  have hcard : ∀ i : Fin cs.length,
      (orb i).card = M.faceLength ⟨cs[i].face, hface cs[i] (List.getElem_mem i.2)⟩ := fun i => by
    rw [← hM.1.card_faceOrbit_eq_faceLength]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin cs.length)) orb := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzi hzj
    have h1 := (Finset.mem_filter.mp hzi).2
    have h2 := (Finset.mem_filter.mp hzj).2
    exact hdist i j hij (hface _ (List.getElem_mem i.2)) (hface _ (List.getElem_mem j.2))
      ((Map.IsClosed.sameFace_of_sameFaceOrbit h1).trans (Map.IsClosed.sameFace_of_sameFaceOrbit h2).symm)
  calc ∑ i : Fin cs.length, M.faceLength ⟨cs[i].face, hface cs[i] (List.getElem_mem i.2)⟩
      = ∑ i : Fin cs.length, (orb i).card := by simp_rw [hcard]
    _ = (Finset.univ.biUnion orb).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin M.F)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = M.F := by simp

/-- Input bundle for `ordCellsDrawLoop`. -/
structure OrdCellsDrawLoopInput where
  M₀ : BaseMap
  cap : ℕ
  a0 : List ℕ
  a1 : List ℕ
  a2 : List ℕ
  al : List ℕ
  ar : List ℕ
  cells : List Cell
  out0 : List ℕ

/-- Specification of `ordCellsDrawLoop`. -/
def ordCellsDrawLoopSpec (w : ℕ) : Spec OrdCellsDrawLoopInput where
  pre := fun s args => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pl : ℕ) (pr : ℕ)
      (cellsPtr : ℕ) (stPtr : ℕ) (cePtr : ℕ) (cfPtr : ℕ) (outC : ℕ),
    let eCap := 3 * s.cells.length
    ⌜args = [p0, p1, p2, pl, pr, cellsPtr, s.cells.length, stPtr, cePtr, cfPtr, outC] ∧
      s.M₀.IsValid ∧ (∀ z, s.M₀.real z = false) ∧
      BaseMapBuf s.M₀ s.cap s.a0 s.a1 s.a2 s.al s.ar ∧
      s.M₀.F + 12 * s.cells.length ≤ s.cap ∧ s.cap < 2 ^ w ∧ 4 < 2 ^ w ∧
      (∀ c ∈ s.cells, c.ports.Nodup ∧ (∀ p ∈ c.ports, p + 1 < 2 ^ w) ∧
        ∃ hf : c.face < s.M₀.F, s.M₀.AppearsAround ⟨c.face, hf⟩ c.ports) ∧
      (∀ i j : Fin s.cells.length, i ≠ j →
        ∀ (hi : s.cells[i].face < s.M₀.F) (hj : s.cells[j].face < s.M₀.F),
          ¬ s.M₀.SameFace ⟨s.cells[i].face, hi⟩ ⟨s.cells[j].face, hj⟩) ∧
      eCap + eCap < 2 ^ w ∧
      cellsPtr + (s.cells.flatMap Cell.encode).length < 2 ^ w ∧
      s.out0.length = 3⌝ *
    Assn.list p0 s.a0 * Assn.list p1 s.a1 * Assn.list p2 s.a2 * Assn.list pl s.al * Assn.list pr s.ar *
    Assn.list cellsPtr (s.cells.flatMap Cell.encode) * (stPtr ↦ s.M₀.F) * (stPtr + 1 ↦ 0) *
    Assn.list cePtr (padList (eCap + eCap) (edgeCells [])) *
    Assn.list cfPtr (padList eCap []) *
    Assn.list outC s.out0
  post := fun s args endPtr => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pl : ℕ) (pr : ℕ)
      (cellsPtr : ℕ) (stPtr : ℕ) (cePtr : ℕ) (cfPtr : ℕ) (outC : ℕ)
      (M : BaseMap) (a0' : List ℕ) (a1' : List ℕ) (a2' : List ℕ) (al' : List ℕ) (ar' : List ℕ)
      (candE : List (ℕ × ℕ)) (candF : List ℕ) (out' : List ℕ),
    let eCap := 3 * s.cells.length
    ⌜args = [p0, p1, p2, pl, pr, cellsPtr, s.cells.length, stPtr, cePtr, cfPtr, outC] ∧
      endPtr = cellsPtr + (s.cells.flatMap Cell.encode).length ∧
      BaseMapBuf M s.cap a0' a1' a2' al' ar' ∧
      OrdDrawn s.M₀ s.cells M candE candF ∧
      out'.length = 3⌝ *
    Assn.list p0 a0' * Assn.list p1 a1' * Assn.list p2 a2' * Assn.list pl al' * Assn.list pr ar' *
    Assn.list cellsPtr (s.cells.flatMap Cell.encode) * (stPtr ↦ M.F) * (stPtr + 1 ↦ candE.length) *
    Assn.list cePtr (padList (eCap + eCap) (edgeCells candE)) *
    Assn.list cfPtr (padList eCap candF) *
    Assn.list outC out'

private lemma ordDrawn_snoc {M₀ M M' : BaseMap} {cs : List Cell} {c : Cell}
    {candE newE : List (ℕ × ℕ)} {candF newF : List ℕ}
    (hd : OrdDrawn M₀ cs M candE candF)
    (hcf0 : c.face < M₀.F)
    (hdist_c : ∀ c' ∈ cs, ∀ hc' : c'.face < M₀.F, ¬ M₀.SameFace ⟨c'.face, hc'⟩ ⟨c.face, hcf0⟩)
    (hstep : ∃ hF : M.F ≤ M'.F,
      M'.F ≤ M.F + 12 ∧ M'.IsValid ∧ (∀ z, M'.real z = false) ∧
      M'.eulerChar = M.eulerChar ∧ (M'.IsOrientable ↔ M.IsOrientable) ∧
      (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      newE.length = newF.length ∧ newE.length ≤ 3 ∧
      (∀ k (_hk : k < newE.length),
        ∃ hf : newF.getD k 0 < M'.F,
          (newE.getD k (0, 0)).1 ≠ (newE.getD k (0, 0)).2 ∧
          M'.lab ⟨newF.getD k 0, hf⟩ = some (newE.getD k (0, 0)).1 ∧
          M'.lab (M'.t0 ⟨newF.getD k 0, hf⟩) = some (newE.getD k (0, 0)).2) ∧
      (∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z ∧
        M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩) ∧
      (∀ a b, a ≠ b → ((∃ e ∈ newE, Joins e a b) ↔ c.IsOrdinary ∧ a ∈ c.ports ∧ b ∈ c.ports)) ∧
      ∀ u : Fin M.F, (c.IsOrdinary → ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u) →
        M'.lab ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = M.lab u ∧
        M'.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = ⟨(M.faceStep u).1, Nat.lt_of_lt_of_le (M.faceStep u).2 hF⟩ ∧
        M'.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = M.faceLength u ∧
        (∀ ω, M.AppearsAround u ω → M'.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω) ∧
        ∀ v : Fin M.F,
          M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace u v) :
    OrdDrawn M₀ (cs ++ [c]) M' (candE ++ newE) (candF ++ newF) := by
  rcases hd with ⟨hF1, hF1_le, hV1, hr1, hchi1, hor1, hnode1, hlen1, hle1, hmatch1, hadj1, hunt1⟩
  rcases hstep with ⟨hF2, hF2_le, hV2, hr2, hchi2, hor2, hnode2, hlen2, hle2, hmatch2, hpres, hadj2, hunt2⟩
  refine ⟨le_trans hF1 hF2, by simp; wr_omega, hV2, hr2, hchi2.trans hchi1, hor2.trans hor1,
    fun v => (hnode2 v).trans (hnode1 v), by simp [hlen1, hlen2], by simp; wr_omega, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hlt : k < candE.length
    · obtain ⟨hf, hne, hl1, hl2⟩ := hmatch1 k hlt
      have hfl : (candF ++ newF).getD k 0 = candF.getD k 0 := by
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
          List.getElem_append_left (by wr_omega)]
      have hel : (candE ++ newE).getD k (0, 0) = candE.getD k (0, 0) := by
        rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hlt, List.getElem_append_left hlt]
      rw [hfl, hel]
      refine ⟨Nat.lt_of_lt_of_le hf hF2, hne, ?_, ?_⟩
      · exact (hpres ⟨candF.getD k 0, hf⟩).1.trans hl1
      · rw [(hpres ⟨candF.getD k 0, hf⟩).2]
        exact (hpres (M.t0 ⟨candF.getD k 0, hf⟩)).1.trans hl2
    · have hk2 : k - candE.length < newE.length := by simp at hk; wr_omega
      obtain ⟨hf, hne, hl1, hl2⟩ := hmatch2 (k - candE.length) hk2
      have hfl : (candF ++ newF).getD k 0 = newF.getD (k - candE.length) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
          List.getElem_append_right (by wr_omega)]
        congr 1; wr_omega
      have hel : (candE ++ newE).getD k (0, 0) = newE.getD (k - candE.length) (0, 0) := by
        rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk2,
          List.getElem_append_right (by wr_omega)]
      rw [hfl, hel]
      exact ⟨hf, hne, hl1, hl2⟩
  · intro a b hab
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨e, he | he, hj⟩
      · obtain ⟨c', hc', ho', ha, hb⟩ := (hadj1 a b hab).mp ⟨e, he, hj⟩
        exact ⟨c', Or.inl hc', ho', ha, hb⟩
      · obtain ⟨ho, ha, hb⟩ := (hadj2 a b hab).mp ⟨e, he, hj⟩
        exact ⟨c, Or.inr rfl, ho, ha, hb⟩
    · rintro ⟨c', hc' | rfl, ho', ha, hb⟩
      · obtain ⟨e, he, hj⟩ := (hadj1 a b hab).mpr ⟨c', hc', ho', ha, hb⟩
        exact ⟨e, Or.inl he, hj⟩
      · obtain ⟨e, he, hj⟩ := (hadj2 a b hab).mpr ⟨ho', ha, hb⟩
        exact ⟨e, Or.inr he, hj⟩
  · intro u hu
    have hu_prev : ∀ c' ∈ cs, c'.IsOrdinary → ∀ hc' : c'.face < M₀.F, ¬ M₀.SameFace ⟨c'.face, hc'⟩ u :=
      fun c' hc' ho' hcf' => hu c' (by simp [hc']) ho' hcf'
    have hu_c : c.IsOrdinary → ¬ M₀.SameFace ⟨c.face, hcf0⟩ u := fun ho => hu c (by simp) ho hcf0
    rcases hunt1 u hu_prev with ⟨hl1, hfs1, hfl1, ha1, hsf1⟩
    have hc_unt : c.IsOrdinary → ∀ hc : c.face < M.F,
        ¬ M.SameFace ⟨c.face, hc⟩ ⟨u.1, Nat.lt_of_lt_of_le u.2 hF1⟩ := fun ho _ hsf => by
      have hsf_iff := (hunt1 u hu_prev).2.2.2.2 ⟨c.face, hcf0⟩
      exact hu_c ho (hsf_iff.mp hsf.symm).symm
    rcases hunt2 ⟨u.1, Nat.lt_of_lt_of_le u.2 hF1⟩ hc_unt with ⟨hl2, hfs2, hfl2, ha2, hsf2⟩
    refine ⟨hl2.trans hl1, ?_, hfl2.trans hfl1, fun ω hω => ha2 ω (ha1 ω hω), fun v => ?_⟩
    · rw [hfs2]; exact Fin.ext (by simpa using congrArg Fin.val hfs1)
    · exact (hsf2 ⟨v.1, Nat.lt_of_lt_of_le v.2 hF1⟩).trans (hsf1 v)

private lemma flatMap_encode_take_succ (cs : List Cell) {i : ℕ} (hi : i < cs.length) :
    (cs.take (i + 1)).flatMap Cell.encode =
      (cs.take i).flatMap Cell.encode ++ (cs[i]'hi).encode := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_append,
    List.flatMap_singleton]

private lemma list_split_flatMap_cell (p : ℕ) (cs : List Cell) {i : ℕ} (hi : i < cs.length) :
    Assn.list p (cs.flatMap Cell.encode) =
      Assn.list p ((cs.take i).flatMap Cell.encode) *
      Assn.list (p + ((cs.take i).flatMap Cell.encode).length) (cs[i]'hi).encode *
      Assn.list (p + ((cs.take i).flatMap Cell.encode).length + (cs[i]'hi).encode.length)
        ((cs.drop (i + 1)).flatMap Cell.encode) := by
  have hcat : cs = cs.take i ++ [cs[i]'hi] ++ cs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => rw [hcat, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  simp only [Assn.list_append, List.length_append, ← Nat.add_assoc]

/-- Remaining face-length sum for cells `i .. cs.length - 1` (used as loop credit potential). -/
noncomputable def remFaceLen (M₀ : BaseMap) (cs : List Cell) (i : ℕ) : ℕ :=
  (cs.drop i).foldl (fun acc c =>
    acc + if h : c.face < M₀.F then M₀.faceLength ⟨c.face, h⟩ else 0) 0

private lemma remFaceLen_step (M₀ : BaseMap) (cs : List Cell) {i : ℕ} (hi : i < cs.length) :
    remFaceLen M₀ cs i =
      (if h : (cs[i]'hi).face < M₀.F then M₀.faceLength ⟨(cs[i]'hi).face, h⟩ else 0) +
      remFaceLen M₀ cs (i + 1) := by
  have hfold : ∀ (l : List Cell) (a : ℕ),
      l.foldl (fun acc c => acc + if h : c.face < M₀.F then M₀.faceLength ⟨c.face, h⟩ else 0) a =
      a + l.foldl (fun acc c => acc + if h : c.face < M₀.F then M₀.faceLength ⟨c.face, h⟩ else 0) 0 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      wr_set v := if h : x.face < M₀.F then M₀.faceLength ⟨x.face, h⟩ else 0
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + v), ih v]
      wr_omega
  unfold remFaceLen
  rw [List.drop_eq_getElem_cons hi, List.foldl_cons, Nat.zero_add, hfold]

private lemma remFaceLen_zero_le {M₀ : BaseMap} (hM₀ : M₀.IsValid) (cs : List Cell)
    (hface : ∀ c ∈ cs, c.face < M₀.F)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M₀.F) (hj : cs[j].face < M₀.F),
        ¬ M₀.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    remFaceLen M₀ cs 0 ≤ M₀.F := by
  have hsum : ∀ (k : ℕ) (hk : k ≤ cs.length),
      remFaceLen M₀ cs k =
        ∑ j : Fin cs.length, if k ≤ j.1 then
          M₀.faceLength ⟨cs[j].face, hface cs[j] (List.getElem_mem j.2)⟩ else 0 := by
    intro k hk
    induction hrem : cs.length - k generalizing k with
    | zero =>
      have hk_eq : k = cs.length := by wr_omega
      subst hk_eq
      simp only [remFaceLen, List.drop_length, List.foldl_nil]
      symm
      apply Finset.sum_eq_zero
      intro j _
      simp only [show ¬ cs.length ≤ j.1 by wr_omega, ↓reduceIte]
    | succ d ih =>
      have hk_lt : k < cs.length := by wr_omega
      have hcfk : (cs[k]'hk_lt).face < M₀.F := hface _ (List.getElem_mem hk_lt)
      rw [remFaceLen_step M₀ cs hk_lt, ih (k + 1) (by wr_omega) (by wr_omega)]
      simp only [hcfk, ↓reduceDIte]
      have hsplit : (∑ j : Fin cs.length, if k ≤ j.1 then
            M₀.faceLength ⟨cs[j].face, hface cs[j] (List.getElem_mem j.2)⟩ else 0) =
          M₀.faceLength ⟨cs[k].face, hface _ (List.getElem_mem hk_lt)⟩ +
          ∑ j : Fin cs.length, if k + 1 ≤ j.1 then
            M₀.faceLength ⟨cs[j].face, hface cs[j] (List.getElem_mem j.2)⟩ else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk_lt⟩ : Fin cs.length))]
        simp only [le_refl, ↓reduceIte]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk_lt⟩ : Fin cs.length))]
        simp only [show ¬ k + 1 ≤ k by wr_omega, ↓reduceIte, Nat.zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.1 ≠ k := fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he)
        by_cases hlt : k ≤ j.1
        · simp only [hlt, show k + 1 ≤ j.1 by wr_omega, ↓reduceIte]
        · simp only [hlt, show ¬ k + 1 ≤ j.1 by wr_omega, ↓reduceIte]
      rw [hsplit]
  rw [hsum 0 (Nat.zero_le _)]
  simpa using sum_faceLength_distinct_faces hM₀.1 cs hface hdist

set_option maxHeartbeats 1200000 in
theorem ordCellsDrawLoop_meets {w : ℕ} {p : Program} {f drawOneP : ℕ}
    (hp : p.procs[f]? = some (ordCellsDrawLoop drawOneP))
    (hdraw : Meets w p drawOneP ((ordCellDrawOneSpec w).withCost fun s _ => ordCellDrawCost s.M s.c)) :
    Meets w p f ((ordCellsDrawLoopSpec w).withCost fun s _ =>
      140 * s.M₀.F + 1160 * s.cells.length + 60) := by
  sep_enter s with hM₀ hr0 hbuf0 hFcap hcapFit hw4 hcells hdist heCapFit hcFit hout0
  have hface_all : ∀ c ∈ s.cells, c.face < s.M₀.F := fun c hc => (hcells c hc).2.2.1
  have hrem0 : remFaceLen s.M₀ s.cells 0 ≤ s.M₀.F := remFaceLen_zero_le hM₀ s.cells hface_all hdist
  wr_set eCap := 3 * s.cells.length
  sep_step -- i := 0
  sep_step -- cur := cellsPtr
  sep_apply (show (stPtr + 1 ↦ 0) = (stPtr + 1 ↦ ([] : List (ℕ × ℕ)).length) from rfl)
  sep_while (fun (st : ℕ × BaseMap × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × List ℕ × List ℕ) =>
      (⟨[p0, p1, p2, pl, pr, cellsPtr, s.cells.length, stPtr, cePtr, cfPtr, outC,
         st.1, cellsPtr + ((s.cells.take st.1).flatMap Cell.encode).length],
        st.1 ≤ s.cells.length ∧
          BaseMapBuf st.2.1 s.cap st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 ∧
          OrdDrawn s.M₀ (s.cells.take st.1) st.2.1 st.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.1 ∧
          st.2.2.2.2.2.2.2.2.2.length = 3,
        140 * remFaceLen s.M₀ s.cells st.1 + 1160 * (s.cells.length - st.1) + 20,
        [Assn.list p0 st.2.2.1, Assn.list p1 st.2.2.2.1, Assn.list p2 st.2.2.2.2.1,
         Assn.list pl st.2.2.2.2.2.1, Assn.list pr st.2.2.2.2.2.2.1,
         Assn.list cellsPtr (s.cells.flatMap Cell.encode),
         (stPtr ↦ st.2.1.F), (stPtr + 1 ↦ st.2.2.2.2.2.2.2.1.length),
         Assn.list cePtr (padList (eCap + eCap) (edgeCells st.2.2.2.2.2.2.2.1)),
         Assn.list cfPtr (padList eCap st.2.2.2.2.2.2.2.2.1),
         Assn.list outC st.2.2.2.2.2.2.2.2.2]⟩ : SInv))
    (fun st => s.cells.length - st.1)
    from (0, s.M₀, s.a0, s.a1, s.a2, s.al, s.ar, [], [], s.out0)
    with ⟨i, Mcur, a0c, a1c, a2c, alc, arc, candE, candF, outc⟩
  · have hbufc := hinv_1
    have hd_copy := hinv_2
    have houtc := hinv_3
    rcases hinv_2 with ⟨hF_le, hF_bound, hMc_val, hMc_real0, _, _, _, hlen_ec, hle_ec, _, _, hunt_c⟩
    wr_set ci := s.cells[i]'hcond
    have hci_mem : ci ∈ s.cells := List.getElem_mem hcond
    obtain ⟨hci_nd, hci_pfit, hci_f0, hci_app0⟩ := hcells ci hci_mem
    have hdist_ci : ∀ c' ∈ s.cells.take i, ∀ hc' : c'.face < s.M₀.F,
        ¬ s.M₀.SameFace ⟨c'.face, hc'⟩ ⟨ci.face, hci_f0⟩ := by
      intro c' hc' hcf'
      rcases List.mem_iff_getElem.mp hc' with ⟨k, hk, rfl⟩
      have hk_len : k < s.cells.length := by simp at hk; wr_omega
      have hne : (⟨k, hk_len⟩ : Fin s.cells.length) ≠ ⟨i, hcond⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; simp at hk; wr_omega
      have heq_c : (s.cells.take i)[k]'hk = s.cells[k]'hk_len := List.getElem_take
      have hcf'' : (s.cells[k]'hk_len).face < s.M₀.F := heq_c ▸ hcf'
      simpa [heq_c] using hdist ⟨k, hk_len⟩ ⟨i, hcond⟩ hne hcf'' hci_f0
    have hunt_ci := hunt_c ⟨ci.face, hci_f0⟩ (fun c' hc' _ hcf' => hdist_ci c' hc' hcf')
    have hci_f_cur : ci.face < Mcur.F := Nat.lt_of_lt_of_le hci_f0 hF_le
    have hci_app_cur : Mcur.AppearsAround ⟨ci.face, hci_f_cur⟩ ci.ports :=
      hunt_ci.2.2.2.1 ci.ports hci_app0
    have hci_fl_eq : Mcur.faceLength ⟨ci.face, hci_f_cur⟩ = s.M₀.faceLength ⟨ci.face, hci_f0⟩ :=
      hunt_ci.2.2.1
    have htake_len : (s.cells.take i).length = i := List.length_take_of_le (by wr_omega)
    have hF_room : Mcur.F + 12 ≤ s.cap := by rw [htake_len] at hF_bound; wr_omega
    have hE_room : candE.length + 3 ≤ eCap := by rw [htake_len] at hle_ec; dsimp [eCap]; wr_omega
    have hsplit_len : ((s.cells.take i).flatMap Cell.encode).length + ci.encode.length ≤
        (s.cells.flatMap Cell.encode).length := by
      have hcat : s.cells = s.cells.take i ++ [ci] ++ s.cells.drop (i + 1) := by
        rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hcond, List.take_append_drop]
      conv_rhs => rw [hcat, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
      simp [List.length_append]
    have hci_fit : cellsPtr + ((s.cells.take i).flatMap Cell.encode).length + ci.encode.length < 2 ^ w := by wr_omega
    sep_apply list_split_flatMap_cell cellsPtr s.cells hcond
    sep_step from ⟨Mcur, s.cap, a0c, a1c, a2c, alc, arc, ci, eCap, candE, candF, outc⟩
      with hbuf' hout' hstep_pure hnext_eq <;> try exact ⟨hci_f_cur, hci_app_cur⟩ -- drawOneP
    sep_apply (list_split_flatMap_cell cellsPtr s.cells hcond).symm
    have hdrawn_next : OrdDrawn s.M₀ (s.cells.take (i + 1)) M' (candE ++ newE) (candF ++ newF) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hcond, Option.toList_some]
      exact ordDrawn_snoc hd_copy hci_f0 hdist_ci hstep_pure
    have hcur_next : cur = cellsPtr + ((s.cells.take (i + 1)).flatMap Cell.encode).length := by
      rw [hnext_eq, flatMap_encode_take_succ s.cells hcond, List.length_append]; dsimp [ci]; wr_omega
    rw [hcur_next]
    sep_step -- i := i + 1 (last stmt of loop body -> auto sep_entail!)
    have hrem_step := remFaceLen_step s.M₀ s.cells hcond
    have hci_f0' : (s.cells[i]'hcond).face < s.M₀.F := hci_f0
    simp only [hci_f0', ↓reduceDIte] at hrem_step
    have hcost_le : ordCellDrawCost Mcur ci ≤ 140 * s.M₀.faceLength ⟨ci.face, hci_f0⟩ + 1100 := by
      unfold ordCellDrawCost
      split_ifs with hc
      · rw [hci_fl_eq]
      · wr_omega
    dsimp [ci] at hcost_le ⊢
    clear * - hrem_step hcost_le hcond; wr_omega
  · have hi_eq : i = s.cells.length := by wr_omega
    subst hi_eq
    rw [List.take_length] at hinv_2 ⊢
    sep_run

/-- Load `R.map : NodeMap` from `mapPtr` into `(t0, t1, t2, lab, real)` (initializing `real` to `0`). -/
wram_def mapLoadNode (copyP fillP : ℕ) (mapPtr, F, t0, t1, t2, lab, real) {
  cur := mapPtr + 1
  u := copyP(cur, t0, F)
  cur := cur + F
  u := copyP(cur, t1, F)
  cur := cur + F
  u := copyP(cur, t2, F)
  cur := cur + F
  u := copyP(cur, lab, F)
  u := fillP(real, F, 0)
  return 0
}

/-- Input bundle for `mapLoadNode`. -/
structure MapLoadNodeInput where
  M : NodeMap
  cap : ℕ
  a0 : List ℕ
  a1 : List ℕ
  a2 : List ℕ
  al : List ℕ
  ar : List ℕ

/-- Specification of `mapLoadNode`. -/
def mapLoadNodeSpec (w : ℕ) : Spec MapLoadNodeInput where
  pre := fun s args => ⨆ (mapPtr : ℕ) (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pl : ℕ) (pr : ℕ),
    ⌜args = [mapPtr, s.M.F, p0, p1, p2, pl, pr] ∧
      s.M.F ≤ s.cap ∧
      s.a0.length = s.cap ∧ s.a1.length = s.cap ∧ s.a2.length = s.cap ∧
      s.al.length = s.cap ∧ s.ar.length = s.cap ∧
      mapPtr + (1 + 4 * s.M.F) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list mapPtr s.M.encode *
    Assn.list p0 s.a0 * Assn.list p1 s.a1 * Assn.list p2 s.a2 * Assn.list pl s.al * Assn.list pr s.ar
  post := fun s args _ => ⨆ (mapPtr : ℕ) (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pl : ℕ) (pr : ℕ)
      (a0' : List ℕ) (a1' : List ℕ) (a2' : List ℕ) (al' : List ℕ) (ar' : List ℕ),
    ⌜args = [mapPtr, s.M.F, p0, p1, p2, pl, pr] ∧
      BaseMapBuf ⟨s.M, fun _ => false⟩ s.cap a0' a1' a2' al' ar'⌝ *
    Assn.list mapPtr s.M.encode *
    Assn.list p0 a0' * Assn.list p1 a1' * Assn.list p2 a2' * Assn.list pl al' * Assn.list pr ar'

private lemma nodeMap_encode_split (p : ℕ) (M : NodeMap) :
    Assn.list p M.encode =
      (p ↦ M.F) *
      Assn.list (p + 1) (List.ofFn fun z : Fin M.F => (M.t0 z).1) *
      Assn.list (p + 1 + M.F) (List.ofFn fun z : Fin M.F => (M.t1 z).1) *
      Assn.list (p + 1 + M.F + M.F) (List.ofFn fun z : Fin M.F => (M.t2 z).1) *
      Assn.list (p + 1 + M.F + M.F + M.F) (List.ofFn fun z : Fin M.F => labCode (M.lab z)) := by
  unfold NodeMap.encode Map.encode
  simp only [List.cons_append, Assn.list_cons, Assn.list_append, List.length_append, List.length_ofFn,
    ← Nat.add_assoc]
  ac_rfl

theorem mapLoadNode_meets {w : ℕ} {p : Program} {f copyP fillP : ℕ}
    (hp : p.procs[f]? = some (mapLoadNode copyP fillP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((mapLoadNodeSpec w).withCost fun s _ => 90 * s.M.F + 140) := by
  sep_enter s with hFcap h0 h1 h2 hl hr hmapFit hw1
  sep_apply nodeMap_encode_split mapPtr s.M
  sep_apply list_split_at_len p0 s.a0 s.M.F (by wr_omega)
  sep_apply list_split_at_len p1 s.a1 s.M.F (by wr_omega)
  sep_apply list_split_at_len p2 s.a2 s.M.F (by wr_omega)
  sep_apply list_split_at_len pl s.al s.M.F (by wr_omega)
  sep_apply list_split_at_len pr s.ar s.M.F (by wr_omega)
  have ht0_l : (s.a0.take s.M.F).length = s.M.F := List.length_take_of_le (by wr_omega)
  have ht1_l : (s.a1.take s.M.F).length = s.M.F := List.length_take_of_le (by wr_omega)
  have ht2_l : (s.a2.take s.M.F).length = s.M.F := List.length_take_of_le (by wr_omega)
  have htl_l : (s.al.take s.M.F).length = s.M.F := List.length_take_of_le (by wr_omega)
  have htr_l : (s.ar.take s.M.F).length = s.M.F := List.length_take_of_le (by wr_omega)
  sep_step -- cur := mapPtr + 1
  sep_step from (List.ofFn (fun z : Fin s.M.F => (s.M.t0 z).1), s.a0.take s.M.F)
  sep_step with hc1; subst hc1
  sep_step from (List.ofFn (fun z : Fin s.M.F => (s.M.t1 z).1), s.a1.take s.M.F) <;> try simp [ht1_l]
  sep_step with hc2; subst hc2
  sep_step from (List.ofFn (fun z : Fin s.M.F => (s.M.t2 z).1), s.a2.take s.M.F) <;> try simp [ht2_l]
  sep_step with hc3; subst hc3
  sep_step from (List.ofFn (fun z : Fin s.M.F => labCode (s.M.lab z)), s.al.take s.M.F) <;> try simp [htl_l]
  sep_step from (s.ar.take s.M.F, 0)
  rw [htr_l]
  sep_apply (nodeMap_encode_split mapPtr s.M).symm
  let a0' := (List.ofFn fun z : Fin s.M.F => (s.M.t0 z).1) ++ s.a0.drop s.M.F
  let a1' := (List.ofFn fun z : Fin s.M.F => (s.M.t1 z).1) ++ s.a1.drop s.M.F
  let a2' := (List.ofFn fun z : Fin s.M.F => (s.M.t2 z).1) ++ s.a2.drop s.M.F
  let al' := (List.ofFn fun z : Fin s.M.F => labCode (s.M.lab z)) ++ s.al.drop s.M.F
  let ar' := List.replicate s.M.F 0 ++ s.ar.drop s.M.F
  have ha0'_eq : Assn.list p0 a0' =
      Assn.list p0 (List.ofFn fun z : Fin s.M.F => (s.M.t0 z).1) * Assn.list (p0 + s.M.F) (s.a0.drop s.M.F) := by
    simp [a0', Assn.list_append]
  have ha1'_eq : Assn.list p1 a1' =
      Assn.list p1 (List.ofFn fun z : Fin s.M.F => (s.M.t1 z).1) * Assn.list (p1 + s.M.F) (s.a1.drop s.M.F) := by
    simp [a1', Assn.list_append]
  have ha2'_eq : Assn.list p2 a2' =
      Assn.list p2 (List.ofFn fun z : Fin s.M.F => (s.M.t2 z).1) * Assn.list (p2 + s.M.F) (s.a2.drop s.M.F) := by
    simp [a2', Assn.list_append]
  have hal'_eq : Assn.list pl al' =
      Assn.list pl (List.ofFn fun z : Fin s.M.F => labCode (s.M.lab z)) * Assn.list (pl + s.M.F) (s.al.drop s.M.F) := by
    simp [al', Assn.list_append]
  have har'_eq : Assn.list pr ar' =
      Assn.list pr (List.replicate s.M.F 0) * Assn.list (pr + s.M.F) (s.ar.drop s.M.F) := by
    simp [ar', Assn.list_append]
  sep_apply ha0'_eq.symm
  sep_apply ha1'_eq.symm
  sep_apply ha2'_eq.symm
  sep_apply hal'_eq.symm
  sep_apply har'_eq.symm
  have hbuf' : BaseMapBuf ⟨s.M, fun _ => false⟩ s.cap a0' a1' a2' al' ar' := by
    refine ⟨hFcap, by simp [a0', h0]; wr_omega, by simp [a1', h1]; wr_omega, by simp [a2', h2]; wr_omega,
      by simp [al', hl]; wr_omega, by simp [ar', hr]; wr_omega, fun z => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [getD_eq_getElem_of_lt (by simp [a0', h0]; wr_omega)]; dsimp [a0']; rw [List.getElem_append_left (by simp)]; exact List.getElem_ofFn ..
    · rw [getD_eq_getElem_of_lt (by simp [a1', h1]; wr_omega)]; dsimp [a1']; rw [List.getElem_append_left (by simp)]; exact List.getElem_ofFn ..
    · rw [getD_eq_getElem_of_lt (by simp [a2', h2]; wr_omega)]; dsimp [a2']; rw [List.getElem_append_left (by simp)]; exact List.getElem_ofFn ..
    · rw [getD_eq_getElem_of_lt (by simp [al', hl]; wr_omega)]; dsimp [al']; rw [List.getElem_append_left (by simp)]; exact List.getElem_ofFn ..
    · rw [getD_eq_getElem_of_lt (by simp [ar', hr]; wr_omega)]; dsimp [ar']; rw [List.getElem_append_left (by simp)]; exact List.getElem_replicate _
  sep_run

/-- Full base-map chord-drawing procedure for Lemma 6.1:
Given `R.encode` at `rPtr` (`R.map.encode ++ R.cells.length :: R.cells.flatMap Cell.encode`),
vertex count `n = J.n`, output buffer `outPtr` of size `1 + 5 * (R.map.F + 12 * R.cells.length)`,
and tank `h` of size `ordCellsMapSpace n R.map.F R.cells.length + r`:
1. Loads `R.map` into 5 capacity-`Fcap` arrays (`real := 0`).
2. Runs `ordCellsDrawLoop` over all cells, drawing 1 or 3 boundary-arc chords per 2/3-terminal
   non-vortex cell and recording `(candE, candF)`.
3. Deduplicates `G_cand = ⟨n, candE⟩` via `incBuild` + `simpleShadow` (`wramGraphMod`).
4. Calls `mapMarkRealList` to mark the surviving representative chord flags real.
5. Packs `M'.encode` into `outPtr` via `mapPackBase` and returns `M'.encode.length = 1 + 5 * M'.F`. -/
wram_def ordCellsBuildMap (loadP drawLoopP incP shadowP markRealP packP : ℕ)
    (n, rPtr, outPtr, h) {
  F0 := mem[rPtr]
  cellsHdr := rPtr + 1 + F0 + F0 + F0 + F0
  cCnt := mem[cellsHdr]
  cellsPtr := cellsHdr + 1
  Fcap := F0 + 12 * cCnt
  eCap := 3 * cCnt
  p0 := h
  p1 := p0 + Fcap
  p2 := p1 + Fcap
  pl := p2 + Fcap
  pr := pl + Fcap
  gCand := pr + Fcap
  cePtr := gCand + 2
  cfPtr := cePtr + eCap + eCap
  stPtr := cfPtr + eCap
  outC := stPtr + 2
  workH := outC + 3
  u := loadP(rPtr, F0, p0, p1, p2, pl, pr)
  mem[stPtr] := F0
  mem[stPtr + 1] := 0
  endC := drawLoopP(p0, p1, p2, pl, pr, cellsPtr, cCnt, stPtr, cePtr, cfPtr, outC)
  Ffin := mem[stPtr]
  mCand := mem[stPtr + 1]
  mem[gCand] := n
  mem[gCand + 1] := mCand
  hInc := incP(gCand, workH)
  hShad := shadowP(workH, workH + n + 1, workH + n + 1 + (mCand + mCand), n, mCand, hInc)
  mSimp := mem[hInc + 1]
  oePtr := hInc + 1 + 1 + (mCand + mCand)
  u := markRealP(p0, p2, pr, cfPtr, oePtr, mSimp)
  outLen := packP(p0, p1, p2, pl, pr, Ffin, outPtr)
  return outLen
}

/-- Input bundle for `ordCellsBuildMap`. -/
structure OrdCellsBuildMapInput where
  n : ℕ
  R : SurfaceRendition
  r : ℕ

/-- Postcondition predicate of `ordCellsBuildMap` matching the exact base-map guarantees of
Lemma 6.1. -/
def OrdCellsMapResult (R : SurfaceRendition) (M' : BaseMap) : Prop :=
  ∃ hF : R.map.F ≤ M'.F,
    M'.F ≤ R.map.F + 12 * R.cells.length ∧
    M'.IsValid ∧
    M'.eulerChar = R.map.eulerChar ∧
    (M'.IsOrientable ↔ R.map.IsOrientable) ∧
    (∀ v, M'.IsNode v ↔ R.map.IsNode v) ∧
    (∀ a b, M'.BaseAdj a b ↔ ∃ c ∈ R.ordinaryCells, a ≠ b ∧ a ∈ c.ports ∧ b ∈ c.ports) ∧
    ∀ u : Fin R.map.F, (∀ c ∈ R.ordinaryCells, ∀ hc : c.face < R.map.F, ¬ R.map.SameFace ⟨c.face, hc⟩ u) →
      M'.lab ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = R.map.lab u ∧
      M'.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = ⟨(R.map.faceStep u).1, Nat.lt_of_lt_of_le (R.map.faceStep u).2 hF⟩ ∧
      M'.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = R.map.faceLength u ∧
      (∀ ω, R.map.AppearsAround u ω → M'.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω) ∧
      ∀ v : Fin R.map.F,
        M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ R.map.SameFace u v

/-- Specification of `ordCellsBuildMap`. -/
def ordCellsBuildMapSpec (w : ℕ) : Spec OrdCellsBuildMapInput where
  pre := fun s args => ⨆ (rPtr : ℕ) (outPtr : ℕ) (h : ℕ),
    let Fcap := s.R.map.F + 12 * s.R.cells.length
    let sp := ordCellsMapSpace s.n s.R.map.F s.R.cells.length
    ⌜args = [s.n, rPtr, outPtr, h] ∧
      s.R.map.IsValid ∧
      (∀ c ∈ s.R.cells, c.ports.Nodup ∧ (∀ p ∈ c.ports, p < s.n) ∧
        ∃ hf : c.face < s.R.map.F, s.R.map.AppearsAround ⟨c.face, hf⟩ c.ports) ∧
      (∀ i j : Fin s.R.cells.length, i ≠ j →
        ∀ (hi : s.R.cells[i].face < s.R.map.F) (hj : s.R.cells[j].face < s.R.map.F),
          ¬ s.R.map.SameFace ⟨s.R.cells[i].face, hi⟩ ⟨s.R.cells[j].face, hj⟩) ∧
      s.n + 1 < 2 ^ w ∧ 12 < 2 ^ w ∧
      rPtr + s.R.encode.length < 2 ^ w ∧
      outPtr + (1 + 5 * Fcap) < 2 ^ w ∧
      h + sp + s.r < 2 ^ w⌝ *
    Assn.list rPtr s.R.encode *
    Assn.block outPtr (1 + 5 * Fcap) *
    Assn.tank h (sp + s.r)
  post := fun s args outLen => ⨆ (rPtr : ℕ) (outPtr : ℕ) (h : ℕ) (M' : BaseMap),
    let Fcap := s.R.map.F + 12 * s.R.cells.length
    let sp := ordCellsMapSpace s.n s.R.map.F s.R.cells.length
    ⌜args = [s.n, rPtr, outPtr, h] ∧
      outLen = 1 + 5 * M'.F ∧
      OrdCellsMapResult s.R M'⌝ *
    Assn.list rPtr s.R.encode *
    Assn.list outPtr M'.encode *
    Assn.block (outPtr + (1 + 5 * M'.F)) (5 * (Fcap - M'.F)) *
    Assn.block h sp * Assn.tank (h + sp) s.r

/-- Pure bridge from `OrdDrawn` + `IsSimpleShadow` + `markRealListFn` to `OrdCellsMapResult`. -/
private lemma ordCellsMapResult_of_drawn_shadow {n : ℕ} {R : SurfaceRendition} {M : BaseMap}
    {candE : List (ℕ × ℕ)} {candF : List ℕ} {G' : Graph} {origE : List ℕ}
    (hd : OrdDrawn ⟨R.map, fun _ => false⟩ R.cells M candE candF)
    (hsh : IsSimpleShadow ⟨n, candE⟩ G' origE) :
    let fs := origE.map fun k => candF.getD k 0
    OrdCellsMapResult R (markRealListFn M fs) := by
  rcases hd with ⟨hF_le, hF_bound, hM_val, hM_real0, hchi, hor, hnode, hlen_ec, _, hmatch, hadj_cand, hunt⟩
  rcases hsh with ⟨_, hG'_simp, hG'_adj, hoe_len, _, hoe_prop⟩
  wr_set fs := origE.map fun k => candF.getD k 0
  have hfs_len : fs.length = G'.edges.length := by rw [List.length_map, hoe_len]; rfl
  have hmatch_fs : ∀ k (hk : k < fs.length),
      ∃ hf : fs.getD k 0 < M.F,
        let e := G'.edges.getD k (0, 0)
        e.1 ≠ e.2 ∧
        ((M.lab ⟨fs.getD k 0, hf⟩ = some e.1 ∧ M.lab (M.t0 ⟨fs.getD k 0, hf⟩) = some e.2) ∨
         (M.lab ⟨fs.getD k 0, hf⟩ = some e.2 ∧ M.lab (M.t0 ⟨fs.getD k 0, hf⟩) = some e.1)) := by
    intro k hk
    have hk' : k < G'.m := by simpa [fs, hoe_len] using hk
    obtain ⟨hok_lt, hjoins⟩ := hoe_prop k hk'
    wr_set idx := origE.getD k 0
    obtain ⟨hf, hne, hl1, hl2⟩ := hmatch idx hok_lt
    have hfs_k : fs.getD k 0 = candF.getD idx 0 := by
      rw [getD_eq_getElem_of_lt hk]; simp only [fs, List.getElem_map]
      rw [← getD_eq_getElem_of_lt (by wr_omega : k < origE.length)]
    rw [hfs_k]
    refine ⟨hf, ?_, ?_⟩
    · rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ hne
      · exact h1 ▸ h2 ▸ hne.symm
    · rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ hl1, h2 ▸ hl2⟩
      · exact Or.inr ⟨h1 ▸ hl1, h2 ▸ hl2⟩
  have hfresh : ∀ e ∈ G'.edges, ¬ M.BaseAdj e.1 e.2 := fun _ _ ⟨z, hr, _⟩ => by
    rw [hM_real0 z] at hr; cases hr
  obtain ⟨hV_fin, hadj_fin⟩ := markRealListFn_isValid_and_adj hM_val fs G'.edges hfs_len hmatch_fs hG'_simp.2.2 hfresh
  have hnode_eq : (markRealListFn M fs).toNodeMap = M.toNodeMap := markRealListFn_toNodeMap M fs
  have hF_eq : (markRealListFn M fs).F = M.F := markRealListFn_F M fs
  refine ⟨hF_eq ▸ hF_le, hF_eq ▸ hF_bound, hV_fin, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnode_eq]; exact hchi
  · rw [hnode_eq]; exact hor
  · intro v
    rw [hnode_eq]; exact hnode v
  · intro a b
    rw [hadj_fin]
    have hM0 : ¬ M.BaseAdj a b := fun ⟨z, hr, _⟩ => by rw [hM_real0 z] at hr; cases hr
    simp only [hM0, false_or]
    constructor
    · rintro ⟨e, he, hj⟩
      have hne : a ≠ b := by
        have hlo := hG'_simp.2.1 e he
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hlo; exact hlo.symm]
      have hadj_G' : G'.adj.Adj a b := ⟨hne, e, he, hj⟩
      rw [hG'_adj] at hadj_G'
      obtain ⟨_, e0, he0, hj0⟩ := hadj_G'
      obtain ⟨c, hc, ho, ha, hb⟩ := (hadj_cand a b hne).mp ⟨e0, he0, hj0⟩
      exact ⟨c, SurfaceRendition.mem_ordinaryCells_iff.mpr ⟨hc, ho⟩, hne, ha, hb⟩
    · rintro ⟨c, hc_ord, hne, ha, hb⟩
      rcases SurfaceRendition.mem_ordinaryCells_iff.mp hc_ord with ⟨hc, ho⟩
      obtain ⟨e0, he0, hj0⟩ := (hadj_cand a b hne).mpr ⟨c, hc, ho, ha, hb⟩
      have hadj_cand' : (Graph.mk n candE).adj.Adj a b := ⟨hne, e0, he0, hj0⟩
      rw [← hG'_adj] at hadj_cand'
      exact hadj_cand'.2
  · intro u hu
    have hu' : ∀ c ∈ R.cells, c.IsOrdinary → ∀ hc : c.face < R.map.F, ¬ R.map.SameFace ⟨c.face, hc⟩ u :=
      fun c hc ho hcf => hu c (SurfaceRendition.mem_ordinaryCells_iff.mpr ⟨hc, ho⟩) hcf
    rcases hunt u hu' with ⟨hl, hfs, hfl, happ, hsf⟩
    have hM_fin_eq : (markRealListFn M fs).toNodeMap = M.toNodeMap := hnode_eq
    -- Since `(markRealListFn M fs).toNodeMap = M.toNodeMap`, all NodeMap properties transfer directly!
    have htransfer : ∀ (A B : NodeMap) (heq : A = B) (h1 : R.map.F ≤ A.F),
        (A.lab ⟨u.1, Nat.lt_of_lt_of_le u.2 h1⟩ = R.map.lab u ∧
          A.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 h1⟩ = ⟨(R.map.faceStep u).1, Nat.lt_of_lt_of_le (R.map.faceStep u).2 h1⟩ ∧
          A.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 h1⟩ = R.map.faceLength u ∧
          (∀ ω, R.map.AppearsAround u ω → A.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 h1⟩ ω) ∧
          ∀ v : Fin R.map.F,
            A.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 h1⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 h1⟩ ↔ R.map.SameFace u v) →
        (B.lab ⟨u.1, Nat.lt_of_lt_of_le u.2 (heq ▸ h1)⟩ = R.map.lab u ∧
          B.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 (heq ▸ h1)⟩ = ⟨(R.map.faceStep u).1, Nat.lt_of_lt_of_le (R.map.faceStep u).2 (heq ▸ h1)⟩ ∧
          B.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 (heq ▸ h1)⟩ = R.map.faceLength u ∧
          (∀ ω, R.map.AppearsAround u ω → B.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 (heq ▸ h1)⟩ ω) ∧
          ∀ v : Fin R.map.F,
            B.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 (heq ▸ h1)⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 (heq ▸ h1)⟩ ↔ R.map.SameFace u v) := by
      rintro A _ rfl h1 h; exact h
    exact htransfer M.toNodeMap (markRealListFn M fs).toNodeMap hM_fin_eq.symm hF_le ⟨hl, hfs, hfl, happ, hsf⟩

private lemma surfaceRendition_encode_split (p : ℕ) (R : SurfaceRendition) :
    Assn.list p R.encode =
      Assn.list p R.map.encode *
      (p + (1 + 4 * R.map.F) ↦ R.cells.length) *
      Assn.list (p + (1 + 4 * R.map.F) + 1) (R.cells.flatMap Cell.encode) := by
  unfold SurfaceRendition.encode
  have hlen : R.map.encode.length = 1 + 4 * R.map.F := by
    simp [NodeMap.encode, Map.encode]; wr_omega
  rw [Assn.list_append, hlen, Assn.list_cons, mul_assoc]

private lemma rep_split_eq (a m k : ℕ) :
    Assn.list a (List.replicate (m + k) 0) =
      Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate k 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

set_option maxHeartbeats 3200000 in
theorem ordCellsBuildMap_meets {w : ℕ} {p : Program}
    {f loadP drawLoopP incP shadowP markRealP packP Kinc : ℕ}
    (hp : p.procs[f]? = some (ordCellsBuildMap loadP drawLoopP incP shadowP markRealP packP))
    (hload : Meets w p loadP ((mapLoadNodeSpec w).withCost fun s _ => 90 * s.M.F + 140))
    (hloop : Meets w p drawLoopP ((ordCellsDrawLoopSpec w).withCost fun s _ =>
      140 * s.M₀.F + 1160 * s.cells.length + 60))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => Kinc * (x.1.size + 1)))
    (hshad : Meets w p shadowP ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m))
    (hmark : Meets w p markRealP ((mapMarkRealListSpec w).withCost fun s _ => 90 * s.origE.length + 30))
    (hpack : Meets w p packP ((mapPackBaseSpec w).withCost fun s _ => 100 * s.M.F + 140)) :
    Meets w p f ((ordCellsBuildMapSpec w).withCost fun s _ =>
      (Kinc + 120) * s.n + 360 * s.R.map.F + (3 * Kinc + 3600) * s.R.cells.length + Kinc + 750) := by
  sep_enter s with hMap hcells hdist hn1Fit hw4 hrFit houtFit hspFit
  wr_set F0 := s.R.map.F
  wr_set cCnt := s.R.cells.length
  wr_set Fcap := F0 + 12 * cCnt
  wr_set eCap := 3 * cCnt
  wr_set sp := ordCellsMapSpace s.n F0 cCnt
  have hw1 : 1 < 2 ^ w := by wr_omega
  -- Split `R.encode` and read `F0` and `cCnt`
  sep_apply surfaceRendition_encode_split rPtr s.R
  sep_apply nodeMap_encode_split rPtr s.R.map
  sep_step with hF0_1; subst hF0_1 -- F0 := mem[rPtr]
  sep_apply (nodeMap_encode_split rPtr s.R.map).symm
  have hcellsHdr_eq : rPtr + 1 + F0 + F0 + F0 + F0 = rPtr + (1 + 4 * F0) := by wr_omega
  sep_step with hch; subst hch
  rw [hcellsHdr_eq]
  sep_step with hcCnt_1; subst hcCnt_1 -- cCnt := mem[cellsHdr]
  have hcp_fit : rPtr + (1 + 4 * F0) + 1 < 2 ^ w := by
    have hRlen : s.R.encode.length = 1 + 4 * F0 + 1 + (s.R.cells.flatMap Cell.encode).length := by
      simp [SurfaceRendition.encode, NodeMap.encode, Map.encode, F0]; wr_omega
    wr_omega
  sep_step with hcp; subst hcp
  sep_step with hFc; subst hFc
  sep_step with hec; subst hec
  -- Split tank `h` into `5 * Fcap + (2 + 2 * eCap) + eCap + 2 + 3` plus work tank `spWork`
  wr_set spHead := 5 * Fcap + 2 + (eCap + eCap) + eCap + 2 + 3
  wr_set spWork := sp - spHead
  have hsp_split : sp + s.r = spHead + (spWork + s.r) := by
    dsimp [sp, spHead, spWork, ordCellsMapSpace, Fcap, eCap]; wr_omega
  rw [hsp_split]
  sep_apply Assn.tank_take h spHead (spWork + s.r)
  have hhead_sum : spHead = Fcap + (Fcap + (Fcap + (Fcap + (Fcap + (1 + (1 + ((eCap + eCap) + (eCap + (1 + (1 + 3)))))))))) := by
    dsimp [spHead]; wr_omega
  rw [hhead_sum]
  sep_apply rep_split_eq h Fcap _
  sep_apply rep_split_eq (h + Fcap) Fcap _
  sep_apply rep_split_eq (h + Fcap + Fcap) Fcap _
  sep_apply rep_split_eq (h + Fcap + Fcap + Fcap) Fcap _
  sep_apply rep_split_eq (h + Fcap + Fcap + Fcap + Fcap) Fcap _
  sep_apply rep_split_eq (h + Fcap + Fcap + Fcap + Fcap + Fcap) 1 _
  sep_apply rep_split_eq (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1) 1 _
  sep_apply rep_split_eq (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1) (eCap + eCap) _
  sep_apply rep_split_eq (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap)) eCap _
  sep_apply rep_split_eq (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap) + eCap) 1 _
  sep_apply rep_split_eq (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap) + eCap + 1) 1 _
  have hrep1 : ∀ a, Assn.list a (List.replicate 1 0) = (a ↦ 0) := fun a => by simp
  sep_apply hrep1 (h + Fcap + Fcap + Fcap + Fcap + Fcap)
  sep_apply hrep1 (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1)
  sep_apply hrep1 (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap) + eCap)
  sep_apply hrep1 (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap) + eCap + 1)
  sep_step -- p0 := h
  sep_step with hp1; subst hp1
  sep_step with hp2; subst hp2
  sep_step with hpl; subst hpl
  sep_step with hpr; subst hpr
  sep_step with hgc; subst hgc
  sep_step with hce; subst hce
  sep_step with hcf; subst hcf
  sep_step with hst; subst hst
  sep_step with hoc; subst hoc
  sep_step with hwh; subst hwh
  -- Step 1: `loadP`
  sep_step from ⟨s.R.map, Fcap, List.replicate Fcap 0, List.replicate Fcap 0, List.replicate Fcap 0,
      List.replicate Fcap 0, List.replicate Fcap 0⟩ with hbuf0
  -- Step 2: `mem[stPtr] := F0; mem[stPtr + 1] := 0; drawLoopP`
  sep_step; sep_step
  have hpadE0 : List.replicate (eCap + eCap) 0 = padList (eCap + eCap) (edgeCells []) := by
    simp [padList, edgeCells]
  have hpadF0 : List.replicate eCap 0 = padList eCap [] := by simp [padList]
  rw [hpadE0, hpadF0]
  have hM0_val : (BaseMap.mk s.R.map fun _ => false).IsValid :=
    ⟨hMap, fun _ => ⟨rfl, rfl⟩, fun _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩
  have hcells' : ∀ c ∈ s.R.cells, c.ports.Nodup ∧ (∀ p ∈ c.ports, p + 1 < 2 ^ w) ∧
      ∃ hf : c.face < F0, s.R.map.AppearsAround ⟨c.face, hf⟩ c.ports := fun c hc => by
    obtain ⟨h1, h2, h3⟩ := hcells c hc
    exact ⟨h1, fun p hp => by have := h2 p hp; wr_omega, h3⟩
  have hr_len : s.R.encode.length = 1 + 4 * F0 + 1 + (s.R.cells.flatMap Cell.encode).length := by
    simp [SurfaceRendition.encode, NodeMap.encode, Map.encode, F0]; wr_omega
  sep_step from ⟨⟨s.R.map, fun _ => false⟩, Fcap, a0', a1', a2', al', ar', s.R.cells, List.replicate 3 0⟩
    with hbuf_d hdrawn hout_d hendC
  sep_apply (surfaceRendition_encode_split rPtr s.R).symm
  -- Step 3: read `Ffin, mCand`, build `G_cand.encode`, run `incBuild` + `simpleShadow`
  sep_step -- Ffin := mem[stPtr]
  sep_step -- mCand := mem[stPtr + 1]
  sep_step -- mem[gCand] := n
  sep_step -- mem[gCand + 1] := mCand
  wr_set Gcand : Graph := ⟨s.n, candE⟩
  have hdrawn_c := hdrawn
  rcases hdrawn with ⟨hF_le, hF_bound, hM_val, hM_real0, _, _, _, hlen_ec, hle_ec, hmatch_d, hadj_d, _⟩
  have hGcand_val : Gcand.IsValid := by
    intro e he
    by_cases hne : e.1 = e.2
    · rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
      obtain ⟨_, hne', _, _⟩ := hmatch_d k hk
      rw [List.getD_eq_getElem _ _ hk] at hne'
      exact absurd hne hne'
    · obtain ⟨c, hc, _, h1, h2⟩ := (hadj_d e.1 e.2 hne).mp ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨(hcells c hc).2.1 e.1 h1, (hcells c hc).2.1 e.2 h2⟩
  -- Split `padList (eCap + eCap) (edgeCells candE)` into `edgeCells candE` + tail block
  have hce_split : padList (eCap + eCap) (edgeCells candE) =
      edgeCells candE ++ List.replicate (eCap + eCap - (candE.length + candE.length)) 0 := by
    simp [padList, length_edgeCells]
  rw [hce_split]
  sep_apply Assn.list_append (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1) (edgeCells candE) _
  have hg_enc : (h + Fcap + Fcap + Fcap + Fcap + Fcap ↦ s.n) *
      (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 ↦ candE.length) *
      Assn.list (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1) (edgeCells candE) =
      Assn.list (h + Fcap + Fcap + Fcap + Fcap + Fcap) Gcand.encode := (list_encode_eq _ Gcand).symm
  sep_apply hg_enc
  -- Split `spWork + s.r` for `incBuild` (`n + 1 + 4 * mCand`) and `simpleShadow` (`2 + 3 * mCand + n`)
  wr_set spInc := s.n + 1 + (Gcand.m + Gcand.m) + (Gcand.m + Gcand.m)
  wr_set spShad := 1 + 1 + (Gcand.m + Gcand.m) + Gcand.m + s.n
  wr_set spRem := spWork - spInc - spShad
  have hspWork_ge : spInc + spShad ≤ spWork := by
    dsimp [spInc, spShad, spWork, sp, spHead, ordCellsMapSpace, Fcap, eCap, Gcand, Graph.m]; wr_omega
  have hwork_eq : spWork + s.r = spInc + (spShad + (spRem + s.r)) := by wr_omega
  rw [hwork_eq]
  have hwh_addr : h + Fcap + Fcap + Fcap + Fcap + Fcap + 2 + eCap + eCap + eCap + 2 + 3 = h + spHead := by
    dsimp [spHead]; wr_omega
  rw [hwh_addr]
  have hinc_fit : h + spHead + Gcand.n + 1 + (Gcand.m + Gcand.m) + (Gcand.m + Gcand.m) < 2 ^ w := by
    have hsp_eq : spHead + spWork = sp := by
      dsimp [spHead, spWork, sp, ordCellsMapSpace, Fcap, eCap]; wr_omega
    have hgn : Gcand.n = s.n := rfl
    dsimp [spInc] at hspWork_ge
    wr_omega
  sep_step from (Gcand, spShad + (spRem + s.r)) with hhInc_eq -- incBuild
  subst hhInc_eq
  have hhInc_assoc : h + spHead + Gcand.n + 1 + (Gcand.m + Gcand.m) + (Gcand.m + Gcand.m) =
      h + spHead + spInc := by dsimp [spInc, Gcand]; wr_omega
  rw [hhInc_assoc]
  have hinc_addr :
      incAssn (h + spHead) (h + spHead + Gcand.n + 1) (h + spHead + Gcand.n + 1 + (Gcand.m + Gcand.m)) Gcand =
      incAssn (h + spHead) (h + spHead + s.n + 1) (h + spHead + s.n + 1 + (candE.length + candE.length)) Gcand := rfl
  sep_apply hinc_addr
  have hshad_fit : h + spHead + s.n + 1 + (candE.length + candE.length) < 2 ^ w := by
    have hgn : Gcand.n = s.n := rfl
    have hgm : Gcand.m = candE.length := rfl
    wr_omega
  sep_step from (Gcand, spRem + s.r) -- simpleShadow
  sep_apply hinc_addr.symm
  -- Unpack `simpleShadowAssn` to get `G'` and `origE`
  sep_apply (show simpleShadowAssn (h + spHead + spInc) Gcand =
      ⨆ (G' : Graph) (origE : List ℕ),
        ⌜IsSimpleShadow Gcand G' origE ∧ G'.m ≤ Gcand.m⌝ *
        Assn.list (h + spHead + spInc) G'.encode *
        Assn.block (h + spHead + spInc + 1 + 1 + (G'.m + G'.m)) (Gcand.m + Gcand.m - (G'.m + G'.m)) *
        Assn.list (h + spHead + spInc + 1 + 1 + (Gcand.m + Gcand.m)) origE *
        Assn.block (h + spHead + spInc + 1 + 1 + (Gcand.m + Gcand.m) + G'.m) (Gcand.m - G'.m) *
        Assn.block (h + spHead + spInc + 1 + 1 + (Gcand.m + Gcand.m) + Gcand.m) Gcand.n from rfl)
  sep_apply list_encode_eq (h + spHead + spInc) G'
  sep_step -- mSimp := mem[hInc + 1]
  sep_step with hoePtr; subst hoePtr -- oePtr := hInc + 1 + 1 + (mCand + mCand)
  -- Step 4: `mapMarkRealList`
  have hsh : IsSimpleShadow Gcand G' origE ∧ G'.m ≤ Gcand.m := ⟨by assumption, by assumption⟩
  have hres := ordCellsMapResult_of_drawn_shadow hdrawn_c hsh.1
  have hoe_len : origE.length = G'.m := hsh.1.2.2.2.1
  have hpadF_len : (padList eCap candF).length = eCap := by
    simp only [padList, List.length_append, List.length_replicate]; dsimp only [eCap]; wr_omega
  have hcf_pad_lt : ∀ j < origE.length,
      origE.getD j 0 < (padList eCap candF).length ∧
      (padList eCap candF).getD (origE.getD j 0) 0 < M.F := by
    intro j hj
    have hj' : j < G'.m := hoe_len ▸ hj
    have hlt_m := (hsh.1.2.2.2.2.2 j hj').1
    have hlt_f : origE.getD j 0 < candF.length := by rw [← hlen_ec]; exact hlt_m
    refine ⟨by rw [hpadF_len]; dsimp only [eCap]; wr_omega, ?_⟩
    have hget_pad : (padList eCap candF).getD (origE.getD j 0) 0 = candF.getD (origE.getD j 0) 0 := by
      rw [getD_eq_getElem_of_lt (by rw [hpadF_len]; dsimp only [eCap]; wr_omega), getD_eq_getElem_of_lt hlt_f]
      simp only [padList, List.getElem_append_left hlt_f]
    rw [hget_pad]
    exact (hmatch_d (origE.getD j 0) hlt_m).1
  sep_step from ⟨M, Fcap, a0'_1, a1'_1, a2'_1, al'_1, ar'_1, padList eCap candF, origE⟩
    with _ hbuf_real -- markRealP
  have hfs_pad_eq : (origE.map fun k => (padList eCap candF).getD k 0) =
      (origE.map fun k => candF.getD k 0) := by
    refine List.map_congr_left fun k hk => ?_
    rcases List.mem_iff_getElem.mp hk with ⟨j, hj, rfl⟩
    have hj' : j < G'.m := hoe_len ▸ hj
    have hlt_m : origE[j]'hj < candE.length := by
      rw [← getD_eq_getElem_of_lt hj]; exact (hsh.1.2.2.2.2.2 j hj').1
    have hlt_f : origE[j]'hj < candF.length := hlen_ec ▸ hlt_m
    rw [getD_eq_getElem_of_lt (by rw [hpadF_len]; dsimp only [eCap]; wr_omega), getD_eq_getElem_of_lt hlt_f]
    simp only [padList, List.getElem_append_left hlt_f]
  rw [hfs_pad_eq] at hbuf_real
  wr_set M' := markRealListFn M (origE.map fun k => candF.getD k 0)
  have hM'_F : M'.F = M.F := markRealListFn_F M _
  -- Step 5: split `outPtr` block (`1 + 5 * Fcap = (1 + 5 * M'.F) + 5 * (Fcap - M'.F)`) and call `mapPackBase`
  have hF_bd' : M.F ≤ Fcap := by
    have h1 : M.F ≤ F0 + 12 * cCnt := hF_bound
    dsimp only [Fcap]; wr_omega
  have hout_split : 1 + 5 * Fcap = (1 + 5 * M'.F) + 5 * (Fcap - M'.F) := by
    rw [hM'_F]; wr_omega
  rw [hout_split]
  sep_apply Assn.block_add outPtr (1 + 5 * M'.F) (5 * (Fcap - M'.F))
  sep_step from ⟨M', Fcap, a0'_1, a1'_1, a2'_1, al'_1, ar'_2⟩ with houtLen_eq -- packP
  subst houtLen_eq
  -- Reassemble scratch memory `[h, h + sp)` into `Assn.block h sp * Assn.tank (h + sp) s.r`
  have hpt_blk : ∀ a v : ℕ, (a ↦ v) ≤ Assn.block a 1 := fun a v => by
    simpa [Assn.list_singleton] using Assn.list_le_block (a := a) (l := [v]) rfl
  have hinc_blk : incAssn (h + spHead) (h + spHead + Gcand.n + 1)
      (h + spHead + Gcand.n + 1 + (Gcand.m + Gcand.m)) Gcand ≤ Assn.block (h + spHead) spInc := by
    rw [Wram.incAssn_eq]
    have h1 : Assn.adj (h + spHead) (h + spHead + Gcand.n + 1) Gcand.n (Wram.incNbrList Gcand) ≤
        Assn.block (h + spHead) (Gcand.n + 1 + (Gcand.m + Gcand.m)) := by
      rw [Assn.adj]
      have ha := Assn.list_le_block (a := h + spHead) (length_offsets Gcand.n (Wram.incNbrList Gcand))
      have hb : Assn.list (h + spHead + Gcand.n + 1) (targets Gcand.n (Wram.incNbrList Gcand)) ≤
          Assn.block (h + spHead + (Gcand.n + 1)) (Gcand.m + Gcand.m) := by
        rw [show h + spHead + (Gcand.n + 1) = h + spHead + Gcand.n + 1 by wr_omega]
        exact Assn.list_le_block (by rw [length_targets, Wram.start_incNbrList_eq hGcand_val])
      exact le_trans (Assn.mul_le_mul_of_le ha hb)
        (le_of_eq (Assn.block_add (h + spHead) (Gcand.n + 1) (Gcand.m + Gcand.m)).symm)
    have h2 : Assn.list (h + spHead + Gcand.n + 1 + (Gcand.m + Gcand.m))
        (targets Gcand.n (Wram.incEidList Gcand)) ≤
        Assn.block (h + spHead + (Gcand.n + 1 + (Gcand.m + Gcand.m))) (Gcand.m + Gcand.m) := by
      rw [show h + spHead + (Gcand.n + 1 + (Gcand.m + Gcand.m)) =
        h + spHead + Gcand.n + 1 + (Gcand.m + Gcand.m) by wr_omega]
      exact Assn.list_le_block (Wram.length_targets_incEidList hGcand_val)
    exact le_trans (Assn.mul_le_mul_of_le h1 h2)
      (le_of_eq (Assn.block_add (h + spHead) (Gcand.n + 1 + (Gcand.m + Gcand.m)) (Gcand.m + Gcand.m)).symm)
  sep_apply (list_encode_eq (h + spHead + spInc) G').symm
  sep_apply Assn.list_le_block (a := h) hbuf_real.2.1
  sep_apply Assn.list_le_block (a := h + Fcap) hbuf_real.2.2.1
  sep_apply Assn.list_le_block (a := h + Fcap + Fcap) hbuf_real.2.2.2.1
  sep_apply Assn.list_le_block (a := h + Fcap + Fcap + Fcap) hbuf_real.2.2.2.2.1
  sep_apply Assn.list_le_block (a := h + Fcap + Fcap + Fcap + Fcap) hbuf_real.2.2.2.2.2.1
  sep_apply Assn.list_le_block (a := h + Fcap + Fcap + Fcap + Fcap + Fcap) (graph_encode_length Gcand)
  sep_apply Assn.list_le_block (a := h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (edgeCells candE).length)
    (List.length_replicate (n := eCap + eCap - (candE.length + candE.length)) (a := 0))
  sep_apply Assn.list_le_block (a := h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap)) hpadF_len
  sep_apply hpt_blk (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap) + eCap) M.F
  sep_apply hpt_blk (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap) + eCap + 1) candE.length
  sep_apply Assn.list_le_block (a := h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap) + eCap + 2) hout_d
  sep_apply hinc_blk
  sep_apply Assn.list_le_block (a := h + spHead + spInc) (graph_encode_length G')
  sep_apply Assn.list_le_block (a := h + spHead + spInc + 1 + 1 + (Gcand.m + Gcand.m)) hoe_len
  sep_apply Assn.tank_take (h + spHead + spInc + spShad) spRem s.r
  sep_apply Assn.list_le_block (a := h + spHead + spInc + spShad) (List.length_replicate (n := spRem) (a := 0))
  have hmerge :
      Assn.block h Fcap * Assn.block (h + Fcap) Fcap * Assn.block (h + Fcap + Fcap) Fcap *
      Assn.block (h + Fcap + Fcap + Fcap) Fcap * Assn.block (h + Fcap + Fcap + Fcap + Fcap) Fcap *
      Assn.block (h + Fcap + Fcap + Fcap + Fcap + Fcap) (2 + 2 * Gcand.m) *
      Assn.block (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (edgeCells candE).length)
        (eCap + eCap - (candE.length + candE.length)) *
      Assn.block (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap)) eCap *
      Assn.block (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap) + eCap) 1 *
      Assn.block (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap) + eCap + 1) 1 *
      Assn.block (h + Fcap + Fcap + Fcap + Fcap + Fcap + 1 + 1 + (eCap + eCap) + eCap + 2) 3 *
      Assn.block (h + spHead) spInc *
      Assn.block (h + spHead + spInc) (2 + 2 * G'.m) *
      Assn.block (h + spHead + spInc + 1 + 1 + (G'.m + G'.m)) (Gcand.m + Gcand.m - (G'.m + G'.m)) *
      Assn.block (h + spHead + spInc + 1 + 1 + (Gcand.m + Gcand.m)) G'.m *
      Assn.block (h + spHead + spInc + 1 + 1 + (Gcand.m + Gcand.m) + G'.m) (Gcand.m - G'.m) *
      Assn.block (h + spHead + spInc + 1 + 1 + (Gcand.m + Gcand.m) + Gcand.m) Gcand.n *
      Assn.block (h + spHead + spInc + spShad) spRem = Assn.block h sp := by
    have hba : ∀ {a b k m : ℕ}, b = a + k → Assn.block a k * Assn.block b m = Assn.block a (k + m) := by
      intro a b k m h; subst h; exact (Assn.block_add a k m).symm
    have hgm_le : G'.m ≤ Gcand.m := hsh.2
    dsimp only [Gcand, Graph.m] at hgm_le
    have hce_l : (edgeCells candE).length = candE.length + candE.length := length_edgeCells candE
    rw [hce_l]
    have hce_ecap : candE.length ≤ eCap := by dsimp [eCap]; wr_omega
    rw [hba (by wr_omega), hba (by wr_omega), hba (by wr_omega), hba (by wr_omega), hba (by wr_omega),
      hba (by dsimp [Gcand, Graph.m]; wr_omega), hba (by dsimp [Gcand, Graph.m]; wr_omega),
      hba (by dsimp [Gcand, Graph.m]; wr_omega), hba (by dsimp [Gcand, Graph.m]; wr_omega),
      hba (by dsimp [Gcand, Graph.m]; wr_omega),
      hba (by dsimp [spHead, Gcand, Graph.m]; wr_omega),
      hba (by dsimp [spHead, spInc, Gcand, Graph.m]; wr_omega),
      hba (by dsimp [spHead, spInc, Gcand, Graph.m]; wr_omega),
      hba (by dsimp [spHead, spInc, Gcand, Graph.m]; wr_omega),
      hba (by dsimp [spHead, spInc, Gcand, Graph.m]; wr_omega),
      hba (by dsimp [spHead, spInc, Gcand, Graph.m]; wr_omega),
      hba (by dsimp [spHead, spInc, spShad, Gcand, Graph.m]; wr_omega)]
    congr 1; dsimp [sp, spHead, spWork, spInc, spShad, spRem, ordCellsMapSpace, Fcap, eCap, Gcand, Graph.m]; wr_omega
  sep_apply hmerge
  have hsp_end : h + spHead + spInc + spShad + spRem = h + sp := by wr_omega
  rw [hsp_end]
  sep_run
  -- Credit bound
  have hm_le : Gcand.m ≤ 3 * cCnt := hle_ec
  have hgm_le : G'.m ≤ 3 * cCnt := hsh.2.trans hm_le
  have hM'_le : M'.F ≤ F0 + 12 * cCnt := by rw [hM'_F]; exact hF_bound
  have hGn : Gcand.n = s.n := rfl
  have horig : origE.length = G'.m := hsh.1.2.2.2.1
  have hsz : Gcand.size = s.n + Gcand.m := rfl
  have hKmul : Kinc * (Gcand.size + 1) ≤ Kinc * s.n + 3 * Kinc * cCnt + Kinc := by
    rw [hsz]
    calc Kinc * (s.n + Gcand.m + 1) = Kinc * s.n + Kinc * Gcand.m + Kinc := by ring
      _ ≤ Kinc * s.n + Kinc * (3 * cCnt) + Kinc := by
        have := Nat.mul_le_mul_left Kinc hm_le; wr_omega
      _ = Kinc * s.n + 3 * Kinc * cCnt + Kinc := by ring
  unfold simpleShadowCost
  rw [hGn, horig]
  have h1 : (Kinc + 120) * s.n = Kinc * s.n + 120 * s.n := by ring
  have h2 : (3 * Kinc + 3600) * cCnt = 3 * Kinc * cCnt + 3600 * cCnt := by ring
  rw [h1, h2]
  clear * - hm_le hgm_le hM'_le hKmul
  wr_omega

/-! ## 8. Linkable module `lemma61ChordsMod` -/

/-- Linkable Word-RAM module for the non-vortex cell base-map chord construction of Lemma 6.1.
Link alongside `wramGraphMod` and `arrayMod`. -/
def lemma61ChordsMod : Module String :=
  ⟨[("mapAddEdge", fun _ => mapAddEdge),
    ("ordFindPorts", fun _ => ordFindPorts),
    ("ordCellDrawOne", fun idx => ordCellDrawOne (idx "ordFindPorts") (idx "mapAddEdge")),
    ("ordCellsDrawLoop", fun idx => ordCellsDrawLoop (idx "ordCellDrawOne")),
    ("mapLoadNode", fun idx => mapLoadNode (idx "copy") (idx "fill")),
    ("mapMarkRealList", fun _ => mapMarkRealList),
    ("mapPackBase", fun idx => mapPackBase (idx "copy")),
    ("ordCellsBuildMap", fun idx => ordCellsBuildMap (idx "mapLoadNode") (idx "ordCellsDrawLoop")
      (idx "incBuild") (idx "simpleShadow") (idx "mapMarkRealList") (idx "mapPackBase"))]⟩

theorem lemma61ChordsMod_noRand : lemma61ChordsMod.NoRand := by
  intro q hq idx
  simp only [lemma61ChordsMod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [mapAddEdge, ordFindPorts, ordCellDrawOne, ordCellsDrawLoop,
    mapLoadNode, mapMarkRealList, mapPackBase, ordCellsBuildMap, Stmt.NoRand]

end MinorDecomp
