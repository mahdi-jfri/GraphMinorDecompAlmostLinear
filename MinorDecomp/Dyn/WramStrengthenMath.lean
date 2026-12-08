module

public import MinorDecomp.Dyn.WramDynamicTD
public import MinorDecomp.Dyn.WramPrefixEngine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Strengthening Math and Mark Clearing (`WramStrengthenMath`)

Provides the pure combinatorial lemmas and the mark-clearing Word-RAM procedure for edge-insertion
strengthening (`[Dyn2023, §7.1]`, `DynamicTD.lean` `addVertexOnPrefix`):

* **Section 1 (Sorted insertion & canonical adjacency-matrix expansion):**
  - `insertPosSorted`, `insertAtList`, and `insertAtList_eq_sort_insert`: inserting a
    vertex `u ∉ S` at its lower-bound index `pos` recovers `(insert u S).sort (· ≤ ·)`.
  - `insertZeroRowCol` and `insertZeroRowCol_encodeClAdj`: shifting rows/columns `≥ pos` and
    inserting a zero row/column at `pos` transforms `encodeClAdj B H` into
    `encodeClAdj B ⟨insert u H.verts, H.edges⟩`.
  - `addVertexOnPrefix_adhesion_eq`: adding `u` to bags on
    `W = pathToRoot (top u) ∪ pathToRoot (top v)` preserves every appendix adhesion
    `bag(a) ∩ bag(parent a)` (hence every appendix closure state) and updates only `top[u] := root`.
* **Section 2 (Clearing marks and the path model):**
  - `stClearMarks` (`O(len + 1)`): clears `pMark[pList[i]] := 0` for `i < len`.
  - `tdPathModel_mem_lt` and `tdPathModel_length_le`: bounds on the path model `tdPathModel`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Pure Strengthening Combinatorics -/

section StrengthenMath

/-- First index in `xs` where `u ≤ xs[i]` (or `xs.length` if all elements are `< u`). -/
def insertPosSorted : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, u => if x < u then insertPosSorted xs u + 1 else 0

lemma insertPosSorted_le_length : ∀ (xs : List ℕ) (u : ℕ), insertPosSorted xs u ≤ xs.length
  | [], _ => le_rfl
  | x :: xs, u => by
    unfold insertPosSorted
    split_ifs
    · have := insertPosSorted_le_length xs u; simp; wr_omega
    · simp

lemma insertPosSorted_lt_of_lt : ∀ (xs : List ℕ) (u i : ℕ),
    i < insertPosSorted xs u → xs.getD i 0 < u
  | [], _, _, hi => by simp [insertPosSorted] at hi
  | x :: xs, u, i, hi => by
    unfold insertPosSorted at hi
    split_ifs at hi with hxu
    · cases i with
      | zero => simpa using hxu
      | succ i' => exact insertPosSorted_lt_of_lt xs u i' (by wr_omega)
    · wr_omega

lemma insertPosSorted_ge_of_ge : ∀ (xs : List ℕ) (u i : ℕ),
    xs.Pairwise (· < ·) → insertPosSorted xs u ≤ i → i < xs.length → u ≤ xs.getD i 0
  | [], _, _, _, _, hi => by simp at hi
  | x :: xs, u, i, hpw, hpos, hi => by
    unfold insertPosSorted at hpos
    rw [List.pairwise_cons] at hpw
    split_ifs at hpos with hxu
    · cases i with
      | zero => wr_omega
      | succ i' => exact insertPosSorted_ge_of_ge xs u i' hpw.2 (by wr_omega) (by simpa using hi)
    · cases i with
      | zero => simp; wr_omega
      | succ i' =>
        have hmem : xs.getD i' 0 ∈ xs := by
          rw [List.getD_eq_getElem _ _ (by simpa using hi)]
          exact List.getElem_mem _
        have hxi := hpw.1 _ hmem
        simp only [List.getD_cons_succ]; wr_omega

/-- Insert `u` at position `pos` of `xs` (`xs.take pos ++ [u] ++ xs.drop pos`). -/
def insertAtList (xs : List ℕ) (pos u : ℕ) : List ℕ :=
  xs.take pos ++ [u] ++ xs.drop pos

lemma insertAtList_length {xs : List ℕ} {pos u : ℕ} (hpos : pos ≤ xs.length) :
    (insertAtList xs pos u).length = xs.length + 1 := by
  unfold insertAtList
  rw [List.length_append, List.length_append, List.length_take, List.length_singleton,
    List.length_drop, Nat.min_eq_left hpos]
  wr_omega

lemma insertAtList_getElem_lt {xs : List ℕ} {pos u i : ℕ}
    (hpos : pos ≤ xs.length) (hi : i < pos) :
    (insertAtList xs pos u)[i]'(by rw [insertAtList_length hpos]; wr_omega) = xs[i]'(by wr_omega) := by
  have htl : (xs.take pos).length = pos := by rw [List.length_take, Nat.min_eq_left hpos]
  simp only [insertAtList, List.append_assoc]
  rw [List.getElem_append_left (by wr_omega), List.getElem_take]

lemma insertAtList_getElem_eq {xs : List ℕ} {pos u : ℕ} (hpos : pos ≤ xs.length) :
    (insertAtList xs pos u)[pos]'(by rw [insertAtList_length hpos]; wr_omega) = u := by
  have htl : (xs.take pos).length = pos := by rw [List.length_take, Nat.min_eq_left hpos]
  simp only [insertAtList, List.append_assoc]
  rw [List.getElem_append_right (by wr_omega)]
  simp [htl]

lemma insertAtList_getElem_gt {xs : List ℕ} {pos u i : ℕ}
    (hpos : pos ≤ xs.length) (hi1 : pos < i) (hi2 : i < xs.length + 1) :
    (insertAtList xs pos u)[i]'(by rw [insertAtList_length hpos]; wr_omega) = xs[i - 1]'(by wr_omega) := by
  have htl : (xs.take pos ++ [u]).length = pos + 1 := by
    rw [List.length_append, List.length_take, List.length_singleton, Nat.min_eq_left hpos]
  simp only [insertAtList]
  rw [List.getElem_append_right (by wr_omega), List.getElem_drop]
  congr 1; wr_omega

/-- Inserting `u ∉ S` into `S.sort (· ≤ ·)` at `pos = insertPosSorted (S.sort (· ≤ ·)) u`
produces `(insert u S).sort (· ≤ ·)`. -/
theorem insertAtList_eq_sort_insert (S : Finset ℕ) {u : ℕ} (hu : u ∉ S) :
    insertAtList (S.sort (· ≤ ·)) (insertPosSorted (S.sort (· ≤ ·)) u) u =
      (insert u S).sort (· ≤ ·) := by
  wr_set xs := S.sort (· ≤ ·)
  wr_set pos := insertPosSorted xs u
  have hpw_le : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : xs.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hpw_lt : xs.Pairwise (· < ·) :=
    List.Pairwise.imp_of_mem (fun {a b} _ _ h => lt_of_le_of_ne h.1 h.2)
      (List.pairwise_and_iff.mpr ⟨hpw_le, hnd⟩)
  have hpos_le : pos ≤ xs.length := insertPosSorted_le_length xs u
  have hlen : (insertAtList xs pos u).length = xs.length + 1 := insertAtList_length hpos_le
  have hpw_ins : (insertAtList xs pos u).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    by_cases hi_lt : i < pos
    · rw [insertAtList_getElem_lt hpos_le hi_lt]
      by_cases hj_lt : j < pos
      · rw [insertAtList_getElem_lt hpos_le hj_lt]
        exact (List.pairwise_iff_getElem.mp hpw_lt) i j (by wr_omega) (by wr_omega) hij
      · by_cases hj_eq : j = pos
        · subst hj_eq; rw [insertAtList_getElem_eq hpos_le]
          have := insertPosSorted_lt_of_lt xs u i hi_lt
          rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
        · rw [insertAtList_getElem_gt hpos_le (by wr_omega) (by wr_omega)]
          exact (List.pairwise_iff_getElem.mp hpw_lt) i (j - 1) (by wr_omega) (by wr_omega) (by wr_omega)
    · by_cases hi_eq : i = pos
      · subst hi_eq; rw [insertAtList_getElem_eq hpos_le, insertAtList_getElem_gt hpos_le hij (by wr_omega)]
        have hge := insertPosSorted_ge_of_ge xs u (j - 1) hpw_lt (by wr_omega) (by wr_omega)
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at hge
        have hne : xs[j - 1]'(by wr_omega) ≠ u := fun heq =>
          hu ((Finset.mem_sort (· ≤ ·)).mp (heq ▸ List.getElem_mem _))
        wr_omega
      · rw [insertAtList_getElem_gt hpos_le (by wr_omega) (by wr_omega),
            insertAtList_getElem_gt hpos_le (by wr_omega) (by wr_omega)]
        exact (List.pairwise_iff_getElem.mp hpw_lt) (i - 1) (j - 1) (by wr_omega) (by wr_omega) (by wr_omega)
  have hpw_ins_le : (insertAtList xs pos u).Pairwise (· ≤ ·) := hpw_ins.imp fun h => le_of_lt h
  have hnd_ins : (insertAtList xs pos u).Nodup := hpw_ins.imp fun h => ne_of_lt h
  have hmem_iff : ∀ x, x ∈ insertAtList xs pos u ↔ x ∈ (insert u S).sort (· ≤ ·) := by
    intro x
    rw [Finset.mem_sort, Finset.mem_insert]
    unfold insertAtList
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | rfl) | h)
      · right; exact (Finset.mem_sort _).mp (List.mem_of_mem_take h)
      · left; rfl
      · right; exact (Finset.mem_sort _).mp (List.mem_of_mem_drop h)
    · rintro (rfl | h)
      · left; right; rfl
      · have hx : x ∈ xs := (Finset.mem_sort _).mpr h
        rw [← List.take_append_drop pos xs, List.mem_append] at hx
        rcases hx with ht | hd
        · left; left; exact ht
        · right; exact hd
  have hperm : (insertAtList xs pos u).Perm ((insert u S).sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup hnd_ins (Finset.sort_nodup _ _)).mpr hmem_iff
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    hpw_ins_le (Finset.pairwise_sort _ _) hperm

/-- Pure `B × B` adjacency matrix transformation inserting a zero row and column at index `pos`
for a `kB × kB` prefix (`pos ≤ kB < B`). -/
def insertZeroRowCol (B kB pos : ℕ) (mat : List ℕ) : List ℕ :=
  (List.range (B * B)).map fun idx =>
    let r := idx / B
    let c := idx % B
    if r ≤ kB ∧ c ≤ kB ∧ r ≠ pos ∧ c ≠ pos then
      let r0 := if r < pos then r else r - 1
      let c0 := if c < pos then c else c - 1
      mat.getD (r0 * B + c0) 0
    else 0

lemma insertZeroRowCol_length (B kB pos : ℕ) (mat : List ℕ) :
    (insertZeroRowCol B kB pos mat).length = B * B := by
  simp [insertZeroRowCol]

/-- Inserting an isolated vertex `u ∉ H.verts` into a canonical `FinGraph` `H` (`|H.verts| < B`)
transforms `encodeClAdj B H` into `encodeClAdj B ⟨insert u H.verts, H.edges⟩` via `insertZeroRowCol`. -/
theorem insertZeroRowCol_encodeClAdj {B u : ℕ} {H : FinGraph}
    (hcan : H.IsCanonical) (hu : u ∉ H.verts) (hB : H.verts.card < B) :
    let pos := insertPosSorted (H.verts.sort (· ≤ ·)) u
    insertZeroRowCol B H.verts.card pos (encodeClAdj B H) =
      encodeClAdj B ⟨insert u H.verts, H.edges⟩ := by
  intro pos
  wr_set xs := H.verts.sort (· ≤ ·)
  wr_set xs' := (insert u H.verts).sort (· ≤ ·)
  have hxs_len : xs.length = H.verts.card := Finset.length_sort _
  have hpos_le : pos ≤ xs.length := insertPosSorted_le_length xs u
  have hxs'_eq : xs' = insertAtList xs pos u := (insertAtList_eq_sort_insert H.verts hu).symm
  have hxs'_len : xs'.length = H.verts.card + 1 := by
    rw [hxs'_eq, insertAtList_length hpos_le, hxs_len]
  have hB_pos : 0 < B := by wr_omega
  apply List.ext_getElem
  · simp [insertZeroRowCol, encodeClAdj]
  · intro idx hi1 hi2
    have hidx_lt : idx < B * B := by simpa [insertZeroRowCol] using hi1
    have hr_lt : idx / B < B := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hc_lt : idx % B < B := Nat.mod_lt idx hB_pos
    simp only [insertZeroRowCol, encodeClAdj, List.getElem_map, List.getElem_range]
    wr_set r := idx / B
    wr_set c := idx % B
    by_cases hrc : r ≤ H.verts.card ∧ c ≤ H.verts.card
    · have hr' : r < xs'.length := by wr_omega
      have hc' : c < xs'.length := by wr_omega
      change (if r ≤ H.verts.card ∧ c ≤ H.verts.card ∧ r ≠ pos ∧ c ≠ pos then _ else 0) =
        match xs'[r]?, xs'[c]? with
        | some a, some b => if (⟨insert u H.verts, H.edges⟩ : FinGraph).toSimpleGraph.Adj a b then 1 else 0
        | _, _ => 0
      rw [List.getElem?_eq_getElem hr', List.getElem?_eq_getElem hc']
      by_cases hne : r ≠ pos ∧ c ≠ pos
      · rw [ite_eq_left ⟨hrc.1, hrc.2, hne.1, hne.2⟩]
        wr_set r0 := if r < pos then r else r - 1
        wr_set c0 := if c < pos then c else c - 1
        have hr0_lt : r0 < xs.length := by dsimp only [r0]; split_ifs <;> wr_omega
        have hc0_lt : c0 < xs.length := by dsimp only [c0]; split_ifs <;> wr_omega
        have hidx0_lt : r0 * B + c0 < B * B := by
          have h1 : (r0 + 1) * B ≤ B * B := Nat.mul_le_mul_right B (by wr_omega)
          have h2 : (r0 + 1) * B = r0 * B + B := by ring
          wr_omega
        have hdiv0 : (r0 * B + c0) / B = r0 := by
          rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt (by wr_omega), Nat.add_zero]
        have hmod0 : (r0 * B + c0) % B = c0 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega)]
        rw [List.getD_eq_getElem _ _ (by simp; exact hidx0_lt)]
        simp only [List.getElem_map, List.getElem_range, hdiv0, hmod0]
        change (match xs[r0]?, xs[c0]? with
          | some a, some b => if H.toSimpleGraph.Adj a b then 1 else 0
          | _, _ => 0) = _
        rw [List.getElem?_eq_getElem hr0_lt, List.getElem?_eq_getElem hc0_lt]
        have hget_r : xs'[r]'hr' = xs[r0]'hr0_lt := by
          simp only [hxs'_eq]
          by_cases hrl : r < pos
          · simp only [r0, hrl, ↓reduceIte]; exact insertAtList_getElem_lt hpos_le hrl
          · simp only [r0, hrl, ↓reduceIte]
            exact insertAtList_getElem_gt hpos_le (by wr_omega) (by wr_omega)
        have hget_c : xs'[c]'hc' = xs[c0]'hc0_lt := by
          simp only [hxs'_eq]
          by_cases hcl : c < pos
          · simp only [c0, hcl, ↓reduceIte]; exact insertAtList_getElem_lt hpos_le hcl
          · simp only [c0, hcl, ↓reduceIte]
            exact insertAtList_getElem_gt hpos_le (by wr_omega) (by wr_omega)
        rw [hget_r, hget_c]
        have hadj_iff : H.toSimpleGraph.Adj (xs[r0]'hr0_lt) (xs[c0]'hc0_lt) ↔
            (⟨insert u H.verts, H.edges⟩ : FinGraph).toSimpleGraph.Adj (xs[r0]'hr0_lt) (xs[c0]'hc0_lt) := by
          simp only [FinGraph.toSimpleGraph, Finset.mem_insert]
          have hmr : xs[r0]'hr0_lt ∈ H.verts := (Finset.mem_sort _).mp (List.getElem_mem _)
          have hmc : xs[c0]'hc0_lt ∈ H.verts := (Finset.mem_sort _).mp (List.getElem_mem _)
          simp [hmr, hmc]
        simp [hadj_iff]
      · rw [ite_eq_right (fun h => hne ⟨h.2.2.1, h.2.2.2⟩)]
        have hnot_adj : ¬ (⟨insert u H.verts, H.edges⟩ : FinGraph).toSimpleGraph.Adj (xs'[r]'hr') (xs'[c]'hc') := by
          intro hadj
          have hmemE : s(xs'[r]'hr', xs'[c]'hc') ∈ H.edges := hadj.2.2.2
          by_cases hrp : r = pos
          · have hxr : xs'[r]'hr' = u := by simp only [hrp, hxs'_eq]; exact insertAtList_getElem_eq hpos_le
            rw [hxr] at hmemE
            exact hu ((hcan _ hmemE).2 u (Sym2.mem_mk_left _ _))
          · have hcp : c = pos := by wr_omega
            have hxc : xs'[c]'hc' = u := by simp only [hcp, hxs'_eq]; exact insertAtList_getElem_eq hpos_le
            rw [hxc] at hmemE
            exact hu ((hcan _ hmemE).2 u (Sym2.mem_mk_right _ _))
        simp [hnot_adj]
    · have hnot : ¬ (r ≤ H.verts.card ∧ c ≤ H.verts.card ∧ r ≠ pos ∧ c ≠ pos) := fun h => hrc ⟨h.1, h.2.1⟩
      rw [ite_eq_right hnot]
      change 0 = match xs'[r]?, xs'[c]? with
        | some a, some b => if (⟨insert u H.verts, H.edges⟩ : FinGraph).toSimpleGraph.Adj a b then 1 else 0
        | _, _ => 0
      by_cases hrl : r < xs'.length
      · have hcl : xs'.length ≤ c := by wr_omega
        rw [List.getElem?_eq_none hcl]
        cases xs'[r]? <;> rfl
      · have hrge : xs'.length ≤ r := by wr_omega
        rw [List.getElem?_eq_none hrge]

/-- Key invariance lemma for `[Dyn2023, §7.1]` `strengthen`:
adding `u` to every bag on `W = pathToRoot (top u) ∪ pathToRoot (top v)` preserves every appendix
adhesion `bag(a) ∩ bag(parent a)` for `a ∈ App(W)` (hence every appendix closure & witness state). -/
theorem addVertexOnPrefix_adhesion_eq {m : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD (Fin m)} (hD : D.IsRootedTD G VG) {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) :
    let W := pathToRoot D.tree (D.topNode hD hu) ∪ pathToRoot D.tree (D.topNode hD hv)
    let D₁ := addVertexOnPrefix D W u
    ∀ a ∈ D.tree.appendices W, ∀ p : Fin m, D.tree.parent a = some p →
      D₁.bag a ∩ D₁.bag p = D.bag a ∩ D.bag p := by
  intro W D₁ a ha p hp
  have ha_not : a ∉ W := ((D.tree.mem_appendices_iff).mp ha).1
  have hp_mem : p ∈ W := by
    obtain ⟨_, p', hp'W, hp'⟩ := (D.tree.mem_appendices_iff).mp ha
    have : p' = p := Option.some.inj (hp'.symm.trans hp)
    rwa [← this]
  ext w
  simp only [D₁, addVertexOnPrefix, ha_not, hp_mem, ↓reduceIte, Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨hwa, rfl | hwp⟩
    · refine ⟨hwa, ?_⟩
      have htop_anc_a : D.tree.Ancestor (D.topNode hD hu) a := D.topNode_ancestor_of_mem_bag hD hu hwa
      have htop_mem_W : D.topNode hD hu ∈ W := Finset.mem_union_left _ (by
        simp [pathToRoot]; exact D.tree.ancestor_refl _)
      have hne_top : a ≠ D.topNode hD hu := fun heq => ha_not (heq ▸ htop_mem_W)
      have htop_anc_p : D.tree.Ancestor (D.topNode hD hu) p := by
        rcases htop_anc_a with ⟨k, hk⟩
        cases k with
        | zero => exact absurd (Option.some.inj hk) hne_top
        | succ k' =>
          rw [Function.iterate_succ_apply] at hk
          change D.tree.step^[k'] (D.tree.parent a) = some (D.topNode hD hu) at hk
          rw [hp] at hk
          exact ⟨k', hk⟩
      exact D.mem_bag_of_ancestor_of_mem_bag hD hu htop_anc_p (D.tree.ancestor_of_parent hp) hwa
    · exact ⟨hwa, hwp⟩
  · rintro ⟨hwa, hwp⟩
    exact ⟨hwa, Or.inr hwp⟩

end StrengthenMath

/-! ## Section 2: Clearing Marks (`stClearMarks`) and the Path Model -/

section StrengthenPathProcs

/-- Pure model of `stClearMarks`: zeroes `marks[x]` for every `x ∈ xs`. -/
def clearMarksModel (xs marks : List ℕ) : List ℕ :=
  xs.foldl (fun m x => m.set x 0) marks

lemma clearMarksModel_len (xs marks : List ℕ) : (clearMarksModel xs marks).length = marks.length := by
  unfold clearMarksModel
  induction xs generalizing marks with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, List.length_set]

lemma clearMarksModel_eq_replicate_zero {xs marks : List ℕ}
    (hzero : ∀ i < marks.length, marks.getD i 0 ≠ 0 → i ∈ xs) :
    clearMarksModel xs marks = List.replicate marks.length 0 := by
  have hget : ∀ (ys ms : List ℕ) (i : ℕ), i < ms.length →
      (clearMarksModel ys ms).getD i 0 = if i ∈ ys then 0 else ms.getD i 0 := by
    intro ys
    induction ys with
    | nil => intro ms i _; simp [clearMarksModel]
    | cons y ys ih =>
      intro ms i hi
      unfold clearMarksModel; simp only [List.foldl_cons]
      change (clearMarksModel ys (ms.set y 0)).getD i 0 = _
      rw [ih (ms.set y 0) i (by rw [List.length_set]; exact hi)]
      by_cases hiy : i ∈ ys
      · simp [hiy]
      · simp only [hiy, List.mem_cons, or_false, ↓reduceIte]
        by_cases heq : i = y
        · subst heq; simp only [↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_set_self]
        · simp only [heq, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_set_ne (Ne.symm heq),
            ← List.getD_eq_getElem _ _ hi]
  apply List.ext_getElem
  · rw [clearMarksModel_len, List.length_replicate]
  · intro i hi1 hi2
    have hi : i < marks.length := by rw [clearMarksModel_len] at hi1; exact hi1
    rw [← List.getD_eq_getElem _ 0 hi1, hget xs marks i hi, List.getElem_replicate]
    split_ifs with him
    · rfl
    · by_contra hne; exact him (hzero i hi hne)

/-- Clears `mem[pMark + pList[i]] := 0` for `i = 0..len-1` (`O(len + 1)`). -/
wram_def stClearMarks (pList, len, pMark) {
  i := 0
  while i < len {
    x := mem[pList + i]
    mem[pMark + x] := 0
    i := i + 1
  }
  return 0
}

def stClearMarksSpec (ws : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, marks) args =>
    ⨆ (pList : ℕ) (pMark : ℕ),
      ⌜args = [pList, xs.length, pMark] ∧
        (∀ x ∈ xs, x < marks.length) ∧
        marks.length + xs.length + 16 < 2 ^ ws⌝ *
      Assn.list pList xs * Assn.list pMark marks
  post := fun (xs, marks) args r =>
    ⨆ (pList : ℕ) (pMark : ℕ),
      ⌜args = [pList, xs.length, pMark] ∧ r = 0⌝ *
      Assn.list pList xs * Assn.list pMark (clearMarksModel xs marks)

theorem stClearMarks_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some stClearMarks) :
    Meets ws prog f ((stClearMarksSpec ws).withCost fun (xs, _) _ => 45 * xs.length + 25) := by
  sep_enter ⟨xs, marks⟩ with hxs_lt hws
  sep_words
  have hpL_end : 0 < xs.length → pList + xs.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpM_end : 0 < marks.length → pMark + marks.length ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos h); wr_omega
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ =>
    let k := st.1
    (⟨[pList, xs.length, pMark, k, st.2],
      k ≤ xs.length,
      45 * (xs.length - k) + 12,
      [Assn.list pList xs, Assn.list pMark (clearMarksModel (xs.take k) marks)]⟩ : SInv))
    (fun st => xs.length - st.1)
    from (0, 0) with st
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < xs.length := by wr_omega
    have hmlen : (clearMarksModel (xs.take k) marks).length = marks.length := clearMarksModel_len _ _
    have hx_lt : xs[k]'hk_lt < marks.length := hxs_lt _ (List.getElem_mem hk_lt)
    have hpL_k : pList + k < 2 ^ ws := by have := hpL_end (by wr_omega); wr_omega
    have hpM_x : pMark + xs[k]'hk_lt < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
    sep_step -- x := mem[pList + i]
    sep_step -- mem[pMark + x] := 0
    have hnxt : clearMarksModel (xs.take (k + 1)) marks =
        (clearMarksModel (xs.take k) marks).set (xs[k]'hk_lt) 0 := by
      unfold clearMarksModel
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    sep_apply (show Assn.list pMark ((clearMarksModel (xs.take k) marks).set (xs[k]'hk_lt) 0) =
      Assn.list pMark (clearMarksModel (xs.take (k + 1)) marks) from by rw [hnxt])
    sep_step -- i := i + 1
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = xs.length := by wr_omega
    subst k
    sep_apply (show Assn.list pMark (clearMarksModel (xs.take xs.length) marks) =
      Assn.list pMark (clearMarksModel xs marks) from by simp)
    sep_step -- return 0

structure StBuildPrefIn where
  n : ℕ
  cap : ℕ
  capTmp : ℕ
  capW : ℕ
  u : ℕ
  v : ℕ
  parList : List ℕ
  depList : List ℕ
  topList : List ℕ

lemma tdPathModel_mem_lt (cap : ℕ) (parList : List ℕ)
    (hple : ∀ x < cap, parList.getD x cap ≤ cap) :
    ∀ fuel cur, cur < cap → ∀ x ∈ tdPathModel cap parList fuel cur, x < cap
  | 0, _, _, _, hx => by simp [tdPathModel] at hx
  | fuel + 1, cur, hcur, x, hx => by
    simp only [tdPathModel, hcur, ↓reduceIte, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hcur
    · by_cases hp : parList.getD cur cap < cap
      · exact tdPathModel_mem_lt cap parList hple fuel _ hp x hx'
      · cases fuel with
        | zero => simp [tdPathModel] at hx'
        | succ f' => simp [tdPathModel] at hx'; exact absurd hx'.1 hp

lemma tdPathModel_length_le (cap : ℕ) (parList : List ℕ) :
    ∀ fuel cur, (tdPathModel cap parList fuel cur).length ≤ fuel
  | 0, _ => by simp [tdPathModel]
  | fuel + 1, cur => by
    simp only [tdPathModel]
    split_ifs
    · have := tdPathModel_length_le cap parList fuel (parList.getD cur cap)
      simp only [List.length_cons]; wr_omega
    · simp

end StrengthenPathProcs

end MinorDecomp.Dyn
