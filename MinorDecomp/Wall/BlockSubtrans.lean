module

public import MinorDecomp.Wall.OrthTrans
public import MinorDecomp.Wall.Substrip
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Block subtransactions and boundary sub-intervals for orthogonal planar transactions

This file provides shared helpers used across `[GSW, Lemma 7.1]` and **Lemma 10.6**
(`lem:strip-cuts`):

* `liftPath_deleteVerts`: lift any `Z`-avoiding `S`-path into `deleteVertsSociety S Z`.
* `subSlice`, `subSlice_sublist`, `subSlice_isSegmentList`, `mem_subSlice_iff`: contiguous slices
  of cyclic segment lists.
* `OrthTransData.subBankX`, `OrthTransData.subBankY`, `OrthTransData.xs_idxOf_strictMono`,
  `OrthTransData.ys_idxOf_strictAnti`, `OrthTransData.xs_not_subBank_outside`: minimal boundary
  sub-intervals for a contiguous block `L .. R` of paths in an `OrthTransData`.
* `OrthTransData.block_subtransaction`: build the lifted `deleteVertsSociety S Z` planar
  subtransaction `Q` on a `Z`-avoiding contiguous block `L .. R`.
-/

namespace MinorDecomp

namespace Wall

@[expose] public section

/-- Contiguous slice of a list `l` from index `lo` to `hi` inclusive. -/
def subSlice (l : List ℕ) (lo hi : ℕ) : List ℕ :=
  (l.drop lo).take (hi - lo + 1)

/-- Minimal contiguous boundary sub-interval `X_Q ⊆ X` for a consecutive block `L .. R`
(`L ≤ R < w`) of an `OrthTransData` `D`. -/
def OrthTransData.subBankX {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (L R_idx : Fin w) : List ℕ :=
  subSlice X (X.idxOf (D.xs L)) (X.idxOf (D.xs R_idx))

/-- Minimal contiguous boundary sub-interval `Y_Q ⊆ Y` for a consecutive block `L .. R`
(`L ≤ R < w`) of an `OrthTransData` `D` (ordered from `ys R` to `ys L` along `Y`). -/
def OrthTransData.subBankY {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (L R_idx : Fin w) : List ℕ :=
  subSlice Y (Y.idxOf (D.ys R_idx)) (Y.idxOf (D.ys L))

end

public section

/-- Lift a `Path` in `S.graph` whose vertices all avoid `Z` to a `Path` in
`(deleteVertsSociety S Z).graph` with identical `.verts`, `.first`, `.last`, `.inner`. -/
lemma liftPath_deleteVerts {S : Society} {Z : Finset ℕ} {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hnoZ : ∀ v ∈ P.verts, v ∉ Z) :
    ∃ P' : Path,
      P'.IsPathIn (deleteVertsSociety S Z).graph
        {v | v < (deleteVertsSociety S Z).graph.n}
        {e | e < (deleteVertsSociety S Z).graph.m} ∧
      P'.verts = P.verts ∧ P'.first = P.first ∧ P'.last = P.last ∧ P'.inner = P.inner := by
  classical
  have hstep : ∀ i : Fin P.edges.length,
      ∃ idx : Fin (deleteVertsSociety S Z).graph.m,
        (deleteVertsSociety S Z).graph.edge idx = S.graph.edge ⟨P.edges[i], (hP.2.2.2.2 i).1⟩ := by
    intro i
    have hjo := (hP.2.2.2.2 i).2.2
    have hlt1 : i.1 < P.verts.length := by have := hP.2.2.1; omega
    have hlt2 : i.1 + 1 < P.verts.length := by have := hP.2.2.1; omega
    have hu_noZ : P.verts.getD i.1 0 ∉ Z := by
      rw [List.getD_eq_getElem _ _ hlt1]; exact hnoZ _ (List.getElem_mem hlt1)
    have hv_noZ : P.verts.getD (i.1 + 1) 0 ∉ Z := by
      rw [List.getD_eq_getElem _ _ hlt2]; exact hnoZ _ (List.getElem_mem hlt2)
    have he_mem : S.graph.edge ⟨P.edges[i], (hP.2.2.2.2 i).1⟩ ∈ (deleteVertsSociety S Z).graph.edges := by
      simp only [deleteVertsSociety, deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
        Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨List.getElem_mem _, ?_⟩
      rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hu_noZ, h2 ▸ hv_noZ⟩
      · exact ⟨h1 ▸ hv_noZ, h2 ▸ hu_noZ⟩
    rcases List.mem_iff_getElem.mp he_mem with ⟨k, hk, hgk⟩
    exact ⟨⟨k, hk⟩, hgk⟩
  let P' : Path := ⟨P.verts, List.ofFn fun i : Fin P.edges.length => (hstep i).choose.1⟩
  refine ⟨P', ⟨hP.1, hP.2.1, by simp [P', hP.2.2.1], hP.2.2.2.1, ?_⟩, rfl, rfl, rfl, rfl⟩
  intro ⟨i, hi⟩
  have hi' : i < P.edges.length := by simpa [P'] using hi
  have hget : P'.edges[i]'hi = (hstep ⟨i, hi'⟩).choose.1 := by simp [P']
  have hlt := (hstep ⟨i, hi'⟩).choose.2
  refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
  have hge : (deleteVertsSociety S Z).graph.edge ⟨P'.edges[i]'hi, hget ▸ hlt⟩ =
      (deleteVertsSociety S Z).graph.edge (hstep ⟨i, hi'⟩).choose := by congr 1; exact Fin.ext hget
  change Joins ((deleteVertsSociety S Z).graph.edge ⟨P'.edges[i]'hi, hget ▸ hlt⟩)
    (P.verts.getD i 0) (P.verts.getD (i + 1) 0)
  rw [hge, (hstep ⟨i, hi'⟩).choose_spec]
  exact (hP.2.2.2.2 ⟨i, hi'⟩).2.2

lemma subSlice_sublist (l : List ℕ) (lo hi : ℕ) : (subSlice l lo hi).Sublist l :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

lemma subSlice_isSegmentList {Ω L : List ℕ} (hL : IsSegmentList Ω L) (lo hi : ℕ) :
    IsSegmentList Ω (subSlice L lo hi) := by
  rcases hL with ⟨r, hpref⟩
  rcases hpref with ⟨rest, hrot⟩
  by_cases hlo : lo ≤ L.length
  · refine ⟨r + lo, ?_⟩
    rw [← List.rotate_rotate, ← hrot]
    have hdrop : (L ++ rest).rotate lo = L.drop lo ++ (rest ++ L.take lo) := by
      have hlen : (L.take lo).length = lo := by simp [hlo]
      have h1 : L ++ rest = L.take lo ++ (L.drop lo ++ rest) := by
        rw [← List.append_assoc, List.take_append_drop]
      have hrot_app := List.rotate_append_length_eq (L.take lo) (L.drop lo ++ rest)
      rw [hlen] at hrot_app
      rw [h1, hrot_app, List.append_assoc]
    rw [hdrop]
    have h2 : L.drop lo = (L.drop lo).take (hi - lo + 1) ++ (L.drop lo).drop (hi - lo + 1) :=
      (List.take_append_drop _ _).symm
    conv_rhs => rw [h2, List.append_assoc]
    exact ⟨(L.drop lo).drop (hi - lo + 1) ++ (rest ++ L.take lo), rfl⟩
  · have hle : L.length ≤ lo := by omega
    have hnil : subSlice L lo hi = [] := by simp [subSlice, List.drop_eq_nil_of_le hle]
    rw [hnil]; exact ⟨0, List.nil_prefix⟩

lemma mem_subSlice_iff {l : List ℕ} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < l.length) (v : ℕ) :
    v ∈ subSlice l lo hi ↔ ∃ k, lo ≤ k ∧ k ≤ hi ∧ ∃ hk : k < l.length, l[k]'hk = v := by
  unfold subSlice
  constructor
  · intro hv
    rcases List.mem_iff_getElem.mp hv with ⟨d, hd, rfl⟩
    rw [List.length_take, List.length_drop] at hd
    rw [List.getElem_take, List.getElem_drop]
    exact ⟨lo + d, by omega, by omega, by omega, rfl⟩
  · rintro ⟨k, h1, h2, hk, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨k - lo, by rw [List.length_take, List.length_drop]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop]; congr 1; omega

lemma sublist_idxOf_lt {l₁ l₂ : List ℕ} (hsub : l₁.Sublist l₂) (hnd : l₂.Nodup)
    {i j : ℕ} (hi : i < l₁.length) (hj : j < l₁.length) (hij : i < j) :
    l₂.idxOf (l₁[i]'hi) < l₂.idxOf (l₁[j]'hj) := by
  induction hsub generalizing i j with
  | slnil => simp at hi
  | @cons l₁ l₂ a hsub' ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hne_i : l₁[i]'hi ≠ a := fun h => hnot (h ▸ hsub'.subset (List.getElem_mem hi))
    have hne_j : l₁[j]'hj ≠ a := fun h => hnot (h ▸ hsub'.subset (List.getElem_mem hj))
    rw [List.idxOf_cons_ne _ hne_i.symm, List.idxOf_cons_ne _ hne_j.symm]
    exact Nat.succ_lt_succ (ih hnd' hi hj hij)
  | @cons_cons l₁ l₂ a hsub' ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.idxOf_cons_self]
        have hne_j : l₁[j']'(by simpa using hj) ≠ a := fun h => hnot (h ▸ hsub'.subset (List.getElem_mem _))
        rw [List.idxOf_cons_ne _ hne_j.symm]; exact Nat.zero_lt_succ _
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hne_i : l₁[i']'(by simpa using hi) ≠ a := fun h => hnot (h ▸ hsub'.subset (List.getElem_mem _))
        have hne_j : l₁[j']'(by simpa using hj) ≠ a := fun h => hnot (h ▸ hsub'.subset (List.getElem_mem _))
        rw [List.idxOf_cons_ne _ hne_i.symm, List.idxOf_cons_ne _ hne_j.symm]
        exact Nat.succ_lt_succ (ih hnd' (by simpa using hi) (by simpa using hj) (by omega))

lemma OrthTransData.xs_idxOf_strictMono {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w) :
    StrictMono (fun i : Fin w => X.idxOf (D.xs i)) := by
  intro i j hij
  have hndX : X.Nodup := isSegmentList_nodup hS.2.1 hP.2.2.1
  have hlt := sublist_idxOf_lt D.hxs_sub hndX (i := i.1) (j := j.1) (by simp) (by simp) hij
  simpa using hlt

lemma OrthTransData.ys_idxOf_strictAnti {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w) :
    StrictAnti (fun i : Fin w => Y.idxOf (D.ys i)) := by
  intro i j hij
  have hndY : Y.Nodup := isSegmentList_nodup hS.2.1 hP.2.2.2.1
  have hi2 := i.2; have hj2 := j.2; have hij' : i.1 < j.1 := hij
  have hlt := sublist_idxOf_lt D.hys_sub hndY
    (i := w - 1 - j.1) (j := w - 1 - i.1) (by simp; omega) (by simp; omega) (by omega)
  have h1 : (List.ofFn D.ys).reverse[w - 1 - j.1]'(by simp; omega) = D.ys j := by
    rw [List.getElem_reverse]; simp only [List.length_ofFn, List.getElem_ofFn]
    exact congrArg D.ys (Fin.ext (by dsimp only; omega))
  have h2 : (List.ofFn D.ys).reverse[w - 1 - i.1]'(by simp; omega) = D.ys i := by
    rw [List.getElem_reverse]; simp only [List.length_ofFn, List.getElem_ofFn]
    exact congrArg D.ys (Fin.ext (by dsimp only; omega))
  rwa [h1, h2] at hlt

lemma OrthTransData.xs_mem_X {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) :
    D.xs i ∈ X :=
  D.hxs_sub.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)

lemma OrthTransData.ys_mem_Y {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) :
    D.ys i ∈ Y :=
  D.hys_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))

lemma OrthTransData.xs_not_subBank_outside {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {L R_idx j : Fin w} (hLR : L.1 ≤ R_idx.1) (hout : j.1 < L.1 ∨ R_idx.1 < j.1) :
    D.xs j ∉ D.subBankX L R_idx ∧ D.xs j ∉ D.subBankY L R_idx ∧
    D.ys j ∉ D.subBankX L R_idx ∧ D.ys j ∉ D.subBankY L R_idx := by
  have hndX : X.Nodup := isSegmentList_nodup hS.2.1 hP.2.2.1
  have hndY : Y.Nodup := isSegmentList_nodup hS.2.1 hP.2.2.2.1
  have hsmX := D.xs_idxOf_strictMono hS hP
  have hsmY := D.ys_idxOf_strictAnti hS hP
  have hloX : X.idxOf (D.xs L) ≤ X.idxOf (D.xs R_idx) := by
    by_cases h : L = R_idx
    · subst h; exact le_rfl
    · exact le_of_lt (hsmX (Fin.mk_lt_mk.mpr (by have := Fin.val_ne_of_ne h; omega)))
  have hhiX : X.idxOf (D.xs R_idx) < X.length := List.idxOf_lt_length_iff.mpr (D.xs_mem_X R_idx)
  have hloY : Y.idxOf (D.ys R_idx) ≤ Y.idxOf (D.ys L) := by
    by_cases h : L = R_idx
    · subst h; exact le_rfl
    · exact le_of_lt (hsmY (Fin.mk_lt_mk.mpr (by have := Fin.val_ne_of_ne h; omega)))
  have hhiY : Y.idxOf (D.ys L) < Y.length := List.idxOf_lt_length_iff.mpr (D.ys_mem_Y L)
  refine ⟨?_, fun h => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X j) ((subSlice_sublist Y _ _).subset h),
          fun h => Set.disjoint_left.mp hP.2.2.2.2.1 ((subSlice_sublist X _ _).subset h) (D.ys_mem_Y j), ?_⟩
  · intro hm
    rcases (mem_subSlice_iff hloX hhiX _).mp hm with ⟨k, hk1, hk2, hklt, hgk⟩
    have hkeq : k = X.idxOf (D.xs j) :=
      (hndX.getElem_inj_iff).mp (hgk.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (D.xs_mem_X j))).symm)
    rcases hout with hlt | hgt
    · have h1 : X.idxOf (D.xs j) < X.idxOf (D.xs L) := hsmX (show j < L from Fin.mk_lt_mk.mpr hlt)
      omega
    · have h1 : X.idxOf (D.xs R_idx) < X.idxOf (D.xs j) := hsmX (show R_idx < j from Fin.mk_lt_mk.mpr hgt)
      omega
  · intro hm
    rcases (mem_subSlice_iff hloY hhiY _).mp hm with ⟨k, hk1, hk2, hklt, hgk⟩
    have hkeq : k = Y.idxOf (D.ys j) :=
      (hndY.getElem_inj_iff).mp (hgk.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y j))).symm)
    rcases hout with hlt | hgt
    · have h1 : Y.idxOf (D.ys L) < Y.idxOf (D.ys j) := hsmY (show j < L from Fin.mk_lt_mk.mpr hlt)
      omega
    · have h1 : Y.idxOf (D.ys j) < Y.idxOf (D.ys R_idx) := hsmY (show R_idx < j from Fin.mk_lt_mk.mpr hgt)
      omega

/-- Build the lifted `deleteVertsSociety S Z` subtransaction `Q` for a contiguous block `L .. R`
avoiding `Z`, and prove `IsPlanarWithSegments (deleteVertsSociety S Z) Q (D.subBankX L R) (D.subBankY L R)`. -/
lemma OrthTransData.block_subtransaction {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ} {L R_idx : Fin w} (hLR : L.1 < R_idx.1)
    (hnoZ : ∀ j : Fin w, L.1 ≤ j.1 → j.1 ≤ R_idx.1 → ∀ v ∈ (D.pO j).verts, v ∉ Z) :
    ∃ (Q : Transaction) (hQlen : Q.paths.length = R_idx.1 - L.1 + 1),
      (∀ t : Fin Q.paths.length,
        Q.paths[t].verts = (D.pO ⟨L.1 + t.1, by have := t.2; have := R_idx.2; omega⟩).verts ∧
        Q.paths[t].first = D.xs ⟨L.1 + t.1, by have := t.2; have := R_idx.2; omega⟩ ∧
        Q.paths[t].last = D.ys ⟨L.1 + t.1, by have := t.2; have := R_idx.2; omega⟩) ∧
      IsPlanarWithSegments (deleteVertsSociety S Z) Q (D.subBankX L R_idx) (D.subBankY L R_idx) := by
  classical
  let SZ := deleteVertsSociety S Z
  let len := R_idx.1 - L.1 + 1
  have hR2 : R_idx.1 < w := R_idx.2
  have hlift := fun t : Fin len =>
    liftPath_deleteVerts (S := S) (Z := Z) (D.hpO_path ⟨L.1 + t.1, by have ht : t.1 < R_idx.1 - L.1 + 1 := t.2; omega⟩).1
      (hnoZ ⟨L.1 + t.1, by have ht : t.1 < R_idx.1 - L.1 + 1 := t.2; omega⟩ (by dsimp only; omega) (by have ht : t.1 < R_idx.1 - L.1 + 1 := t.2; dsimp only; omega))
  let Q : Transaction := ⟨List.ofFn fun t : Fin len => (hlift t).choose⟩
  have hQlen : Q.paths.length = len := List.length_ofFn
  have hQprops : ∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨L.1 + t.1, by have := t.2; dsimp only [len] at hQlen; omega⟩).verts ∧
      Q.paths[t].first = D.xs ⟨L.1 + t.1, by have := t.2; dsimp only [len] at hQlen; omega⟩ ∧
      Q.paths[t].last = D.ys ⟨L.1 + t.1, by have := t.2; dsimp only [len] at hQlen; omega⟩ := by
    intro t
    have ht : t.1 < len := hQlen ▸ t.2
    have hsp := (hlift ⟨t.1, ht⟩).choose_spec
    have hget : Q.paths[t] = (hlift ⟨t.1, ht⟩).choose := by
      simp only [Q, Fin.getElem_fin, List.getElem_ofFn]
    rw [hget]
    exact ⟨hsp.2.1, hsp.2.2.1.trans (D.hpO_first _), hsp.2.2.2.1.trans (D.hpO_last _)⟩
  have hXQ_sub : (D.subBankX L R_idx).Sublist X := subSlice_sublist X _ _
  have hYQ_sub : (D.subBankY L R_idx).Sublist Y := subSlice_sublist Y _ _
  have hXQ_seg : IsSegmentList S.sites (D.subBankX L R_idx) := subSlice_isSegmentList hP.2.2.1 _ _
  have hYQ_seg : IsSegmentList S.sites (D.subBankY L R_idx) := subSlice_isSegmentList hP.2.2.2.1 _ _
  have hXY_disj : Disjoint {v | v ∈ D.subBankX L R_idx} {v | v ∈ D.subBankY L R_idx} :=
    hP.2.2.2.2.1.mono (fun _ h => hXQ_sub.subset h) (fun _ h => hYQ_sub.subset h)
  have hXY_cyc : CyclicSublist (D.subBankX L R_idx ++ D.subBankY L R_idx) S.sites ∨
      CyclicSublist (D.subBankX L R_idx ++ D.subBankY L R_idx) S.sites.reverse := by
    have hsub := List.Sublist.append hXQ_sub hYQ_sub
    rcases hP.2.2.2.2.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨r, hsub.trans hr⟩
    · exact Or.inr ⟨r, hsub.trans hr⟩
  have hsub_gen : ∀ {m : ℕ} {B : List ℕ} (f : Fin m → Fin B.length), StrictMono f →
      (List.ofFn fun t => B[f t]).Sublist B := by
    intro m B f hf
    induction B generalizing m with
    | nil =>
      cases m with
      | zero => exact List.Sublist.slnil
      | succ _ => exact (f ⟨0, by omega⟩).elim0
    | cons b bs ih =>
      cases m with
      | zero => exact List.nil_sublist _
      | succ m' =>
        by_cases h0 : (f 0).1 = 0
        · have hpos : ∀ t : Fin m', 0 < (f t.succ).1 := fun t => by
            have h1 : (f 0).1 < (f t.succ).1 := hf (Fin.succ_pos t)
            omega
          let f' : Fin m' → Fin bs.length := fun t => ⟨(f t.succ).1 - 1, by
            have h1 : (f t.succ).1 < bs.length + 1 := (f t.succ).2
            have h2 := hpos t; omega⟩
          have hf' : StrictMono f' := fun a b hab => by
            have h1 : (f a.succ).1 < (f b.succ).1 := hf (Fin.succ_lt_succ_iff.mpr hab)
            have h2 := hpos a
            exact Fin.mk_lt_mk.mpr (by omega)
          rw [List.ofFn_succ]
          have hhead : (b :: bs)[f 0] = b := by
            simp only [Fin.getElem_fin, h0, List.getElem_cons_zero]
          rw [hhead]; refine List.Sublist.cons_cons b ?_
          have htail_eq : (List.ofFn fun i : Fin m' => (b :: bs)[f i.succ]) =
              (List.ofFn fun t : Fin m' => bs[f' t]) := by
            congr 1; funext t
            have hp := hpos t
            have hidx : (f t.succ).1 = (f' t).1 + 1 := by change (f t.succ).1 = (f t.succ).1 - 1 + 1; omega
            simp only [Fin.getElem_fin, hidx, List.getElem_cons_succ]
          rw [htail_eq]; exact ih f' hf'
        · have hpos : ∀ t : Fin (m' + 1), 0 < (f t).1 := fun t => by
            by_cases ht : t = 0
            · subst ht; omega
            · have h1 : (f 0).1 < (f t).1 := hf (Fin.pos_of_ne_zero ht)
              omega
          let f' : Fin (m' + 1) → Fin bs.length := fun t => ⟨(f t).1 - 1, by
            have h1 : (f t).1 < bs.length + 1 := (f t).2
            have h2 := hpos t; omega⟩
          have hf' : StrictMono f' := fun a b hab => by
            have h1 : (f a).1 < (f b).1 := hf hab
            have h2 := hpos a
            exact Fin.mk_lt_mk.mpr (by omega)
          refine List.Sublist.cons b ?_
          have heq : (List.ofFn fun t : Fin (m' + 1) => (b :: bs)[f t]) =
              (List.ofFn fun t : Fin (m' + 1) => bs[f' t]) := by
            congr 1; funext t
            have hp := hpos t
            have hidx : (f t).1 = (f' t).1 + 1 := by change (f t).1 = (f t).1 - 1 + 1; omega
            simp only [Fin.getElem_fin, hidx, List.getElem_cons_succ]
          rw [heq]; exact ih f' hf'
  have hget_sub : ∀ (l : List ℕ) (lo hi d : ℕ) (hd : d < (subSlice l lo hi).length),
      (subSlice l lo hi)[d]'hd = l[lo + d]'(by simp [subSlice] at hd; omega) := fun l lo hi d hd => by
    simp [subSlice]
  let xsQ : List ℕ := List.ofFn fun t : Fin len => D.xs ⟨L.1 + t.1, by have ht : t.1 < R_idx.1 - L.1 + 1 := t.2; omega⟩
  let ysQ : List ℕ := List.ofFn fun t : Fin len => D.ys ⟨L.1 + t.1, by have ht : t.1 < R_idx.1 - L.1 + 1 := t.2; omega⟩
  have hxsQ_sub : xsQ.Sublist (D.subBankX L R_idx) := by
    have hhi_lt : X.idxOf (D.xs R_idx) < X.length := List.idxOf_lt_length_iff.mpr (D.xs_mem_X R_idx)
    have h1_le : ∀ t : Fin len, X.idxOf (D.xs L) ≤ X.idxOf (D.xs ⟨L.1 + t.1, by have ht : t.1 < R_idx.1 - L.1 + 1 := t.2; omega⟩) := by
      intro t
      have ht : t.1 < R_idx.1 - L.1 + 1 := t.2
      by_cases h0 : t.1 = 0
      · have : (⟨L.1 + t.1, by omega⟩ : Fin w) = L := Fin.ext (by dsimp only; omega); rw [this]
      · exact le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega)))
    have h2_le : ∀ t : Fin len, X.idxOf (D.xs ⟨L.1 + t.1, by have ht : t.1 < R_idx.1 - L.1 + 1 := t.2; omega⟩) ≤ X.idxOf (D.xs R_idx) := by
      intro t
      have ht : t.1 < R_idx.1 - L.1 + 1 := t.2
      by_cases he : L.1 + t.1 = R_idx.1
      · have : (⟨L.1 + t.1, by omega⟩ : Fin w) = R_idx := Fin.ext he; rw [this]
      · exact le_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr (by omega)))
    let g : Fin len → Fin (D.subBankX L R_idx).length := fun t =>
      ⟨X.idxOf (D.xs ⟨L.1 + t.1, by have ht : t.1 < R_idx.1 - L.1 + 1 := t.2; omega⟩) - X.idxOf (D.xs L), by
        have := h1_le t; have := h2_le t
        simp only [OrthTransData.subBankX, subSlice, List.length_take, List.length_drop]; omega⟩
    have hg_sm : StrictMono g := fun a b hab => by
      have h1 := h1_le a
      have ha : a.1 < R_idx.1 - L.1 + 1 := a.2; have hb : b.1 < R_idx.1 - L.1 + 1 := b.2
      have hlt : X.idxOf (D.xs ⟨L.1 + a.1, by omega⟩) < X.idxOf (D.xs ⟨L.1 + b.1, by omega⟩) :=
        D.xs_idxOf_strictMono hS hP (show (⟨L.1 + a.1, by omega⟩ : Fin w) < ⟨L.1 + b.1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega))
      exact Fin.mk_lt_mk.mpr (by omega)
    have hxsQ_eq : xsQ = List.ofFn (fun t : Fin len => (D.subBankX L R_idx)[g t]) := by
      dsimp only [xsQ]; congr 1; funext t
      rw [Fin.getElem_fin]
      have hsub_eq := hget_sub X (X.idxOf (D.xs L)) (X.idxOf (D.xs R_idx)) (g t).1 (g t).2
      change D.xs ⟨L.1 + t.1, _⟩ = (subSlice X (X.idxOf (D.xs L)) (X.idxOf (D.xs R_idx)))[(g t).1]'(g t).2
      rw [hsub_eq]
      have h1 := h1_le t
      have hmem : X.idxOf (D.xs ⟨L.1 + t.1, by have ht : t.1 < R_idx.1 - L.1 + 1 := t.2; omega⟩) < X.length :=
        List.idxOf_lt_length_iff.mpr (D.xs_mem_X _)
      rw [← List.getElem_idxOf hmem]
      congr 1; dsimp only [g]; omega
    rw [hxsQ_eq]; exact hsub_gen g hg_sm
  have hysQ_sub : ysQ.reverse.Sublist (D.subBankY L R_idx) := by
    have hhi_lt : Y.idxOf (D.ys L) < Y.length := List.idxOf_lt_length_iff.mpr (D.ys_mem_Y L)
    have h1_le : ∀ t : Fin len, Y.idxOf (D.ys R_idx) ≤ Y.idxOf (D.ys ⟨R_idx.1 - t.1, by omega⟩) := by
      intro t
      have ht : t.1 < R_idx.1 - L.1 + 1 := t.2
      by_cases h0 : t.1 = 0
      · have : (⟨R_idx.1 - t.1, by omega⟩ : Fin w) = R_idx := Fin.ext (by dsimp only; omega); rw [this]
      · exact le_of_lt (D.ys_idxOf_strictAnti hS hP (Fin.mk_lt_mk.mpr (by omega)))
    have h2_le : ∀ t : Fin len, Y.idxOf (D.ys ⟨R_idx.1 - t.1, by omega⟩) ≤ Y.idxOf (D.ys L) := by
      intro t
      have ht : t.1 < R_idx.1 - L.1 + 1 := t.2
      by_cases he : R_idx.1 - t.1 = L.1
      · have : (⟨R_idx.1 - t.1, by omega⟩ : Fin w) = L := Fin.ext he; rw [this]
      · exact le_of_lt (D.ys_idxOf_strictAnti hS hP (Fin.mk_lt_mk.mpr (by omega)))
    let g : Fin len → Fin (D.subBankY L R_idx).length := fun t =>
      ⟨Y.idxOf (D.ys ⟨R_idx.1 - t.1, by omega⟩) - Y.idxOf (D.ys R_idx), by
        have := h1_le t; have := h2_le t
        simp only [OrthTransData.subBankY, subSlice, List.length_take, List.length_drop]; omega⟩
    have hg_sm : StrictMono g := fun a b hab => by
      have h1 := h1_le a
      have hb : b.1 < R_idx.1 - L.1 + 1 := b.2
      have hlt : Y.idxOf (D.ys ⟨R_idx.1 - a.1, by omega⟩) < Y.idxOf (D.ys ⟨R_idx.1 - b.1, by omega⟩) :=
        D.ys_idxOf_strictAnti hS hP (show (⟨R_idx.1 - b.1, by omega⟩ : Fin w) < ⟨R_idx.1 - a.1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega))
      exact Fin.mk_lt_mk.mpr (by omega)
    have hrev_eq : ysQ.reverse = List.ofFn (fun t : Fin len => (D.subBankY L R_idx)[g t]) := by
      refine List.ext_getElem (by simp [ysQ]) fun k hk1 hk2 => ?_
      have hk_len : k < len := by simpa only [List.length_ofFn] using hk2
      have hk_len' : k < R_idx.1 - L.1 + 1 := hk_len
      rw [List.getElem_reverse]
      simp only [ysQ, List.length_ofFn, List.getElem_ofFn, Fin.getElem_fin]
      have hsub_eq := hget_sub Y (Y.idxOf (D.ys R_idx)) (Y.idxOf (D.ys L)) (g ⟨k, hk_len⟩).1 (g ⟨k, hk_len⟩).2
      change D.ys ⟨L.1 + (len - 1 - k), _⟩ = (subSlice Y (Y.idxOf (D.ys R_idx)) (Y.idxOf (D.ys L)))[(g ⟨k, hk_len⟩).1]'(g ⟨k, hk_len⟩).2
      rw [hsub_eq]
      have hidx_eq : L.1 + (len - 1 - k) = R_idx.1 - k := by dsimp only [len]; omega
      have h1 : Y.idxOf (D.ys R_idx) ≤ Y.idxOf (D.ys ⟨R_idx.1 - k, by omega⟩) := h1_le ⟨k, hk_len⟩
      have hmem : Y.idxOf (D.ys ⟨R_idx.1 - k, by omega⟩) < Y.length :=
        List.idxOf_lt_length_iff.mpr (D.ys_mem_Y _)
      have hadd_y : Y.idxOf (D.ys R_idx) + (g ⟨k, hk_len⟩).1 = Y.idxOf (D.ys ⟨R_idx.1 - k, by omega⟩) := by
        change Y.idxOf (D.ys R_idx) + (Y.idxOf (D.ys ⟨R_idx.1 - k, by omega⟩) - Y.idxOf (D.ys R_idx)) = _; omega
      have heq_y : Y[Y.idxOf (D.ys R_idx) + (g ⟨k, hk_len⟩).1]'(by omega) =
          D.ys ⟨R_idx.1 - k, by omega⟩ := by
        rw [← List.getElem_idxOf hmem]; congr 1
      rw [heq_y]
      exact congrArg D.ys (Fin.ext hidx_eq)
    rw [hrev_eq]; exact hsub_gen g hg_sm
  have hQ_trans : Q.IsTransaction SZ := by
    refine ⟨?_, ?_, {v | v ∈ D.subBankX L R_idx}, {v | v ∈ D.subBankY L R_idx},
      isSegmentList_to_isSegment hXQ_seg, isSegmentList_to_isSegment hYQ_seg, hXY_disj, ?_⟩
    · intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨t, ht, rfl⟩
      have ht' : t < len := Nat.lt_of_lt_of_eq ht hQlen
      have ht'' : t < R_idx.1 - L.1 + 1 := ht'
      have hsp := (hlift ⟨t, ht'⟩).choose_spec
      have hget : Q.paths[t]'ht = (hlift ⟨t, ht'⟩).choose := by simp only [Q, List.getElem_ofFn]
      rw [hget]
      refine ⟨hsp.1, ?_⟩
      change ∀ v ∈ (hlift ⟨t, ht'⟩).choose.inner, v ∉ S.sites
      rw [hsp.2.2.2.2]
      exact (D.hpO_path ⟨L.1 + t, by omega⟩).2
    · intro i j hne v hvi hvj
      rw [(hQprops i).1] at hvi; rw [(hQprops j).1] at hvj
      have hi2 : i.1 < R_idx.1 - L.1 + 1 := Nat.lt_of_lt_of_eq i.2 hQlen
      have hj2 : j.1 < R_idx.1 - L.1 + 1 := Nat.lt_of_lt_of_eq j.2 hQlen
      have hne' : (⟨L.1 + i.1, by omega⟩ : Fin w) ≠ ⟨L.1 + j.1, by omega⟩ :=
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      exact Set.disjoint_left.mp (D.hpO_disj _ _ hne') hvi hvj
    · intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨t, ht, rfl⟩
      have ht' : t < len := Nat.lt_of_lt_of_eq ht hQlen
      left
      refine ⟨(hQprops ⟨t, ht⟩).2.1 ▸ hxsQ_sub.subset (List.mem_ofFn.mpr ⟨⟨t, ht'⟩, rfl⟩),
              (hQprops ⟨t, ht⟩).2.2 ▸ hysQ_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨t, ht'⟩, rfl⟩))⟩
  refine ⟨Q, hQlen, hQprops, hQ_trans, by omega, hXQ_seg, hYQ_seg, hXY_disj, hXY_cyc,
    xsQ, ysQ, by simp [xsQ, Q], by simp [ysQ, Q], ?_, hxsQ_sub, hysQ_sub⟩
  intro i
  left
  have hi' : i.1 < len := Nat.lt_of_lt_of_eq i.2 hQlen
  refine ⟨(hQprops i).2.1.trans ?_, (hQprops i).2.2.trans ?_⟩
  · simp only [xsQ, List.getElem_ofFn]
  · simp only [ysQ, List.getElem_ofFn]

end

end Wall

end MinorDecomp
