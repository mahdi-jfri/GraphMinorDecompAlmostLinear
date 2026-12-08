module

public import MinorDecomp.Wall.OrthTrans
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Shared oriented view (`OrthFullView`) and simple-path helpers for planar and crosscap transactions

Bundles the shared fields of `OrthTransData` (`revY = true`) and `CrosscapOrthTransData`
(`revY = false`) extending `OrthMeshView`, together with orientation-parametric lemmas on
`orthYSlot` and shared cycle/path/splicing helpers used across `JumpElim`, `CrossedBlocks*`,
`FlatTransDisj`, `NonIsolatedCross`, and `FlatTransAlgoJumpElimMath`.
-/

namespace MinorDecomp

namespace Wall

@[expose] public section

/-- Unified view of `OrthTransData` (`revY = true`) and `CrosscapOrthTransData` (`revY = false`)
extending `OrthMeshView` with the remaining inner/outer separation and `cLo r 0 = 0` fields. -/
structure OrthFullView {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (w : ℕ) (revY : Bool)
    extends OrthMeshView T hR arcChoice hs hN w revY where
  hxy_outer : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (k ≤ xLo i r ∨ yHi i r ≤ k) →
      (pO i).verts[k]'hk ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts
  hxy_not_inner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (k < xLo i r ∨ yHi i r < k) →
      (pO i).verts[k]'hk ∉ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts
  hxy_inner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (xHi i r ≤ k ∧ k ≤ yLo i r) →
      (pO i).verts[k]'hk ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts
  hxy_closedInner : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (xLo i r ≤ k ∧ k ≤ yHi i r) →
      (pO i).verts[k]'hk ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts
  hxy_not_outer : ∀ (i : Fin w) (r : Fin s) (k : ℕ) (hk : k < (pO i).verts.length),
    (xHi i r < k ∧ k < yLo i r) →
      (pO i).verts[k]'hk ∉ ((T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).union (C r).toSubgraph).verts
  hcLo_zero : ∀ r : Fin s, cLo r ⟨0, by omega⟩ = 0

/-- Embed `OrthTransData` into `OrthFullView ... true`. -/
def OrthTransData.toFullView {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) :
    OrthFullView T hR arcChoice hs hN w true where
  hw_pos := D.hw_pos
  pO := D.pO
  hpO_path := D.hpO_path
  hpO_disj := D.hpO_disj
  mid := D.mid
  xLo := D.xLo
  xHi := D.xHi
  yLo := D.yLo
  yHi := D.yHi
  hxy_ord := D.hxy_ord
  hxy_ring_ord := D.hxy_ring_ord
  hxy_mem_C := D.hxy_mem_C
  ringCyc := D.ringCyc
  hringCyc_isCycle := D.hringCyc_isCycle
  hringCyc_verts := D.hringCyc_verts
  rot := D.rot
  cLo := D.cLo
  cHi := D.cHi
  hc_bounds := D.hc_bounds
  hc_strict := D.hc_strict
  hc_mem_X := D.hc_mem_X
  hc_mem_Y := D.hc_mem_Y
  hxy_outer := D.hxy_outer
  hxy_not_inner := D.hxy_not_inner
  hxy_inner := D.hxy_inner
  hxy_closedInner := D.hxy_closedInner
  hxy_not_outer := D.hxy_not_outer
  hcLo_zero := D.hcLo_zero

/-- Inverse of `orthYSlot revY w` on slots `q ≥ w`. -/
def orthYSlotInv (revY : Bool) (w : ℕ) (q : Fin (2 * w)) (hq : w ≤ q.1) : Fin w :=
  if revY then ⟨2 * w - 1 - q.1, by have := q.2; omega⟩
  else ⟨q.1 - w, by have := q.2; omega⟩

/-- Lower endpoint slot of the Y-interval between columns `i < j`. -/
def orthYSlotLo (revY : Bool) (w : ℕ) (i j : Fin w) : Fin (2 * w) :=
  if revY then orthYSlot true w j else orthYSlot false w i

/-- Upper endpoint slot of the Y-interval between columns `i < j`. -/
def orthYSlotHi (revY : Bool) (w : ℕ) (i j : Fin w) : Fin (2 * w) :=
  if revY then orthYSlot true w i else orthYSlot false w j

/-- Unified `q`-th arc of `C 0` partitioning `V(C 0)`. -/
def OrthFullView.ring0Arc {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (q : Fin (2 * w)) : List ℕ :=
  let r0 : Fin s := ⟨0, hs⟩
  let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
  let lo := D.cLo r0 q
  let hi := if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1
  List.ofFn fun d : Fin (hi - lo + 1) =>
    ov[lo + d.1]'(by
      dsimp only [ov]; rw [List.length_rotate]
      have hb := D.hc_bounds r0 q
      have hd := d.2
      dsimp only [lo, hi] at hd ⊢
      split_ifs at hd ⊢ with h
      · have hs' := D.hc_strict r0 (show q < ⟨q.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hb2 := D.hc_bounds r0 ⟨q.1 + 1, h⟩
        omega
      · omega)

/-- Unified `i`-th inner subgraph vertex set `V(P_i ∩ CI_0) ∪ Q_{X, i} ∪ Q_{Y, i}`. -/
def OrthFullView.innerHVerts {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (i : Fin w) : Set ℕ :=
  let r0 : Fin s := ⟨0, hs⟩
  {v | v ∈ (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
          (by have := D.hxy_ord i r0; omega) (D.hxy_ord i r0).2.2.2.2).verts ∨
       v ∈ D.ring0Arc ⟨i.1, by omega⟩ ∨
       v ∈ D.ring0Arc (orthYSlot revY w i)}

end

public section

lemma orthYSlot_ge (revY : Bool) (w : ℕ) (i : Fin w) : w ≤ (orthYSlot revY w i).1 := by
  cases revY <;> dsimp [orthYSlot] <;> have := i.2 <;> omega

lemma orthYSlot_inj {revY : Bool} {w : ℕ} {i j : Fin w}
    (h : orthYSlot revY w i = orthYSlot revY w j) : i = j := by
  have hv := congrArg Fin.val h
  cases revY <;> dsimp [orthYSlot] at hv <;> exact Fin.ext (by have := i.2; have := j.2; omega)

lemma orthYSlot_lt_X (revY : Bool) (w : ℕ) (i j : Fin w) :
    (⟨i.1, by omega⟩ : Fin (2 * w)) < orthYSlot revY w j :=
  Fin.lt_def.mpr (lt_of_lt_of_le i.2 (orthYSlot_ge revY w j))

lemma orthYSlot_ne_X (revY : Bool) (w : ℕ) (i j : Fin w) :
    (⟨i.1, by omega⟩ : Fin (2 * w)) ≠ orthYSlot revY w j :=
  ne_of_lt (orthYSlot_lt_X revY w i j)

lemma orthYSlot_orthYSlotInv (revY : Bool) (w : ℕ) (q : Fin (2 * w)) (hq : w ≤ q.1) :
    orthYSlot revY w (orthYSlotInv revY w q hq) = q := by
  cases revY <;> exact Fin.ext (by dsimp [orthYSlot, orthYSlotInv]; have := q.2; omega)

lemma orthYSlotLo_lt_Hi (revY : Bool) (w : ℕ) {i j : Fin w} (hij : i < j) :
    orthYSlotLo revY w i j < orthYSlotHi revY w i j := by
  cases revY <;> exact Fin.lt_def.mpr (by
    simp only [orthYSlotLo, orthYSlotHi, orthYSlot, Bool.false_eq_true, ↓reduceIte]
    have := i.2; have := j.2; have : i.1 < j.1 := hij; omega)

lemma orthYSlotLo_ge (revY : Bool) (w : ℕ) (i j : Fin w) : w ≤ (orthYSlotLo revY w i j).1 := by
  cases revY <;> simp only [orthYSlotLo, Bool.false_eq_true, ↓reduceIte] <;> exact orthYSlot_ge _ _ _

lemma orthYSlotHi_ge (revY : Bool) (w : ℕ) (i j : Fin w) : w ≤ (orthYSlotHi revY w i j).1 := by
  cases revY <;> simp only [orthYSlotHi, Bool.false_eq_true, ↓reduceIte] <;> exact orthYSlot_ge _ _ _

/-- Shared cycle-rotation adjacency lemma (for simple graphs `G.adj`). -/
lemma ov_cycle_adj_rot {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (hL2 : 2 ≤ C.verts.length) (rot k : ℕ) :
    let L := C.verts.length
    G.adj.Adj ((C.verts.rotate rot)[k % L]'(by rw [List.length_rotate]; exact Nat.mod_lt _ hC.1))
      ((C.verts.rotate rot)[(k + 1) % L]'(by rw [List.length_rotate]; exact Nat.mod_lt _ hC.1)) := by
  intro L
  have hL : 0 < L := hC.1
  have hmod1 : (k % L + rot) % L = (k + rot) % L := by rw [Nat.mod_add_mod]
  have hmod2 : ((k + 1) % L + rot) % L = ((k + rot) % L + 1) % L := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  rw [List.getElem_rotate, List.getElem_rotate]
  have hge1 : C.verts[(k % L + rot) % L]'(Nat.mod_lt _ hL) = C.verts[(k + rot) % L]'(Nat.mod_lt _ hL) := by congr 1
  have hge2 : C.verts[((k + 1) % L + rot) % L]'(Nat.mod_lt _ hL) =
      C.verts[((k + rot) % L + 1) % L]'(Nat.mod_lt _ hL) := by congr 1
  rw [hge1, hge2]
  let idx : Fin C.edges.length := ⟨(k + rot) % L, by rw [hC.2.1]; exact Nat.mod_lt _ hL⟩
  have hlt := hC.edge_lt idx
  have hjoin := hC.edge_joins idx
  have hne : C.verts[(k + rot) % L]'(Nat.mod_lt _ hL) ≠ C.verts[((k + rot) % L + 1) % L]'(Nat.mod_lt _ hL) := by
    intro heq
    have hidx := (hC.2.2.1.getElem_inj_iff).mp heq
    have hm := Nat.mod_lt (k + rot) hL
    by_cases hlast : (k + rot) % L + 1 < L
    · rw [Nat.mod_eq_of_lt hlast] at hidx; omega
    · have : (k + rot) % L + 1 = L := by omega
      rw [this, Nat.mod_self] at hidx; omega
  exact ⟨hne, G.edge ⟨C.edges[idx], hlt⟩, List.getElem_mem hlt, hjoin⟩

/-- Consecutive vertices of a valid `Path` are adjacent in `G.adj`. -/
lemma ov_path_adj_step {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) (k : ℕ) (hk : k + 1 < P.verts.length) :
    G.adj.Adj (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) := by
  have he : k < P.edges.length := by have := hP.2.2.1; omega
  obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 ⟨k, he⟩
  rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length), List.getD_eq_getElem _ _ hk] at hj
  have hne : P.verts[k]'(by omega) ≠ P.verts[k + 1]'hk := fun h => by
    have := (hP.2.1.getElem_inj_iff).mp h; omega
  exact ⟨hne, G.edge ⟨P.edges[k]'he, hm⟩, List.getElem_mem hm, hj⟩

/-- Shortest simple path along a simple path `L` from `u ∈ L` to the first vertex meeting `T`. -/
lemma ov_path_to_first_hit {G : Graph} {L : List ℕ} {T : Set ℕ}
    (hL : IsSimplePath G.adj L) {u : ℕ} (hu : u ∈ L) (hT : ∃ t ∈ L, t ∈ T) :
    ∃ R : List ℕ, IsSimplePath G.adj R ∧ R.head? = some u ∧
      (∃ v ∈ T, R.getLast? = some v) ∧
      (∀ x ∈ R, x ∈ L) ∧
      (∀ k (hk : k + 1 < R.length), R[k]'(by omega) ∉ T) := by
  classical
  rcases List.mem_iff_getElem.mp hu with ⟨iu, hiu, rfl⟩
  by_cases huT : L[iu]'hiu ∈ T
  · refine ⟨[L[iu]'hiu], ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun _ hi => by simp at hi⟩,
      rfl, ⟨L[iu]'hiu, huT, rfl⟩, fun x hx => by simp at hx; subst hx; exact List.getElem_mem hiu,
      fun _ hk => by simp at hk⟩
  · rcases hT with ⟨t0, ht0L, ht0T⟩
    rcases List.mem_iff_getElem.mp ht0L with ⟨it0, hit0, rfl⟩
    have hne : it0 ≠ iu := fun h => huT (h ▸ ht0T)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let S : Finset ℕ := (Finset.range iu).filter fun j => ∃ hj : j < L.length, L[j]'hj ∈ T
      have hSne : S.Nonempty := ⟨it0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hit0, ht0T⟩⟩
      let j := S.max' hSne
      have hj_mem := Finset.max'_mem S hSne
      have hj_lt : j < iu := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
      obtain ⟨hj_len, hj_T⟩ := (Finset.mem_filter.mp hj_mem).2
      let R : List ℕ := List.ofFn fun d : Fin (iu - j + 1) => L[iu - d.1]'(by omega)
      have hRne : R ≠ [] := List.ne_nil_of_length_pos (by simp [R])
      refine ⟨R, ⟨hRne, ?_, ?_⟩, ?_, ⟨L[j]'hj_len, hj_T, ?_⟩, ?_, ?_⟩
      · rw [List.nodup_ofFn]; intro a b hab
        have := (hL.2.1.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
      · intro k hk; simp only [R, List.length_ofFn] at hk; simp only [R, List.getElem_ofFn]
        have hstep := hL.2.2 (iu - (k + 1)) (by omega)
        have hidx : iu - (k + 1) + 1 = iu - k := by omega
        exact (by simpa only [hidx] using hstep : G.adj.Adj _ _).symm
      · rw [List.head?_eq_some_head hRne, List.head_eq_getElem_zero]; simp [R]
      · rw [List.getLast?_eq_getLast_of_ne_nil hRne, List.getLast_eq_getElem]
        simp only [R, List.length_ofFn, List.getElem_ofFn]; congr 2; omega
      · intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨d, rfl⟩; exact List.getElem_mem _
      · intro k hk hmem; simp only [R, List.length_ofFn] at hk; simp only [R, List.getElem_ofFn] at hmem
        by_cases hk0 : k = 0
        · subst hk0; exact huT (by simpa using hmem)
        · have hinS : iu - k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hmem⟩
          have := Finset.le_max' S (iu - k) hinS; omega
    · have hex : ∃ j, iu < j ∧ ∃ hj : j < L.length, L[j]'hj ∈ T := ⟨it0, hgt, hit0, ht0T⟩
      let j := Nat.find hex
      obtain ⟨hj_gt, hj_lt, hj_T⟩ := Nat.find_spec hex
      let R : List ℕ := List.ofFn fun d : Fin (j - iu + 1) => L[iu + d.1]'(by omega)
      have hRne : R ≠ [] := List.ne_nil_of_length_pos (by simp [R])
      refine ⟨R, ⟨hRne, ?_, ?_⟩, ?_, ⟨L[j]'hj_lt, hj_T, ?_⟩, ?_, ?_⟩
      · rw [List.nodup_ofFn]; intro a b hab
        have := (hL.2.1.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
      · intro k hk; simp only [R, List.length_ofFn] at hk; simp only [R, List.getElem_ofFn]
        have hstep := hL.2.2 (iu + k) (by omega)
        have hidx : iu + k + 1 = iu + (k + 1) := by omega
        simpa only [hidx] using hstep
      · rw [List.head?_eq_some_head hRne, List.head_eq_getElem_zero]; simp [R]
      · rw [List.getLast?_eq_getLast_of_ne_nil hRne, List.getLast_eq_getElem]
        simp only [R, List.length_ofFn, List.getElem_ofFn]; congr 2; omega
      · intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨d, rfl⟩; exact List.getElem_mem _
      · intro k hk hmem; simp only [R, List.length_ofFn] at hk; simp only [R, List.getElem_ofFn] at hmem
        by_cases hk0 : k = 0
        · subst hk0; exact huT (by simpa using hmem)
        · exact Nat.find_min hex (show iu + k < j by omega) ⟨by omega, by omega, hmem⟩

/-- Splice two simple paths meeting only at their shared endpoint `z`. -/
lemma ov_simplePath_splice_list {G : Graph} {A B : List ℕ} {z : ℕ}
    (hA : IsSimplePath G.adj A) (hB : IsSimplePath G.adj B)
    (hAl : A.getLast? = some z) (hBh : B.head? = some z)
    (hinter : ∀ v ∈ A, v ∈ B → v = z) :
    ∃ Q : List ℕ, IsSimplePath G.adj Q ∧ Q.head? = A.head? ∧ Q.getLast? = B.getLast? ∧
      ∀ v, v ∈ Q ↔ v ∈ A ∨ v ∈ B := by
  cases B with
  | nil => simp at hBh
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hBh
    subst hBh
    refine ⟨A ++ t, ?_⟩
    have ha_in_A : a ∈ A := by
      rw [List.getLast?_eq_getLast_of_ne_nil hA.1] at hAl
      exact Option.some.inj hAl ▸ List.getLast_mem hA.1
    have hmem : ∀ v, v ∈ A ++ t ↔ v ∈ A ∨ v ∈ a :: t := fun v => by
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
      · rintro (h | (rfl | h)) <;> [exact Or.inl h; exact Or.inl ha_in_A; exact Or.inr h]
    refine ⟨⟨by simp [hA.1], ?_, ?_⟩, ?_, ?_, hmem⟩
    · rw [List.nodup_append]
      refine ⟨hA.2.1, (List.nodup_cons.mp hB.2.1).2, fun x hx y hy heq => ?_⟩
      subst heq
      have hxa : x = a := hinter x hx (List.mem_cons_of_mem a hy)
      subst hxa; exact (List.nodup_cons.mp hB.2.1).1 hy
    · intro i hi
      rw [List.length_append] at hi
      by_cases hiA : i + 1 < A.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hiA]; exact hA.2.2 i hiA
      · by_cases hiEq : i + 1 = A.length
        · have hA_last : A[i]'(by omega) = a := by
            rw [List.getLast?_eq_getLast_of_ne_nil hA.1, List.getLast_eq_getElem] at hAl
            have : i = A.length - 1 := by omega
            subst this; exact Option.some.inj hAl
          rw [List.getElem_append_left (by omega), hA_last, List.getElem_append_right (by omega)]
          have hz : i + 1 - A.length = 0 := by omega
          simp only [hz]
          have htpos : 0 < t.length := by omega
          simpa using hB.2.2 0 (by simp; exact htpos)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hj : i - A.length + 1 < t.length := by omega
          have hstep := hB.2.2 (i - A.length + 1) (by simp; omega)
          have hidx : i + 1 - A.length = i - A.length + 1 := by omega
          simpa only [List.getElem_cons_succ, hidx] using hstep
    · rw [List.head?_append_of_ne_nil _ hA.1]
    · cases t with
      | nil => simpa using hAl
      | cons b t' => simp [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b t')]

lemma ov_isSimplePath_reverse_list {G : Graph} {L : List ℕ} (h : IsSimplePath G.adj L) :
    IsSimplePath G.adj L.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr h.1, List.nodup_reverse.mpr h.2.1, fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h2 := (h.2.2 (L.length - 1 - (i + 1)) (by omega)).symm
  have hidx : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  simpa only [hidx] using h2

lemma ov_mem_pathInner_iff_list {α : Type*} [DecidableEq α] {L : List α} {u v x : α}
    (hnd : L.Nodup) (hu : L.head? = some u) (hv : L.getLast? = some v) :
    x ∈ pathInner L ↔ x ∈ L ∧ x ≠ u ∧ x ≠ v := by
  unfold pathInner
  cases L with
  | nil => simp at hu
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
    rw [List.nodup_cons] at hnd
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hv; subst hv; simp
    | cons b t' =>
      have hlast : (a :: b :: t').getLast? = (b :: t').getLast? := rfl
      rw [hlast] at hv
      have hne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hdrop : (b :: t').dropLast ++ [v] = b :: t' := by
        have hgl : (b :: t').getLast hne = v := by
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at hv; exact Option.some.inj hv
        exact hgl ▸ List.dropLast_append_getLast hne
      have hnd_t := hnd.2; rw [← hdrop, List.nodup_append] at hnd_t
      simp only [List.tail_cons]
      rw [List.mem_cons]
      constructor
      · intro hx
        have hxt : x ∈ b :: t' := by rw [← hdrop]; exact List.mem_append_left _ hx
        refine ⟨Or.inr hxt, fun h => hnd.1 (h ▸ hxt), fun h => hnd_t.2.2 v (h ▸ hx) v (List.mem_singleton_self _) rfl⟩
      · rintro ⟨rfl | hxt, hxu, hxv⟩
        · exact (hxu rfl).elim
        · rw [← hdrop, List.mem_append, List.mem_singleton] at hxt
          rcases hxt with h | rfl
          · exact h
          · exact (hxv rfl).elim

end

end Wall

end MinorDecomp
