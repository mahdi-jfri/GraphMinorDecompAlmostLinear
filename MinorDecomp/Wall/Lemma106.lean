module

public import MinorDecomp.Wall.FlatTransaction
public import MinorDecomp.Wall.SubstripFlat
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.6 (`lem:strip-cuts`, "Disjoint rural strips")

This file formalizes **Lemma 10.6** (`\label{lem:strip-cuts}`, Section 10)
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

* `lemma106B p := 8 * p ^ 3`, `lemma106L p := p + 19`,
  `lemma106A p := 97 * p ^ 3 * (2 * (2 * lemma106B p) + 42) + 1`: the exact paper parameters
  (`b = 8p^3`, `L = p + 19`, `a = 97 p^3 (2 z_max + 42) + 1` with `z_max = 2 b`).
* `lemma_10_6_single`: for one orthogonal planar path family of at least `lemma106A p * n` paths
  (`p ≥ 5`, `n ≥ 2`) on `lemma106L p` cycles in a `K_p`-minor-free cylinder, finds at most
  `lemma106A p` non-society deletions `Z` missing the penultimate cycle and its exterior, together
  with `n` original paths forming an isolated flat strip in `deleteVertsSociety S Z` that avoids
  any given family of pairwise disjoint proper society specified additional paths.
* `lemma_10_6_two`: for two pairwise vertex-disjoint orthogonal planar path families on disjoint
  pairs of boundary intervals, each of at least `lemma106A p * n` paths, pools their deletions into
  a single set `Z` of size at most `lemma106A p` missing the penultimate cycle and its exterior, and
  finds `n` original paths in each family whose isolated flat strips in `deleteVertsSociety S Z` are
  pairwise vertex-disjoint.
-/

namespace MinorDecomp

namespace Wall

/-! ## Paper parameters for Lemma 10.6 -/

@[expose] public def lemma106B (p : ℕ) : ℕ := 8 * p ^ 3

@[expose] public def lemma106L (p : ℕ) : ℕ := p + 19

@[expose] public def lemma106A (p : ℕ) : ℕ :=
  97 * p ^ 3 * (2 * (2 * lemma106B p) + 42) + 1

/-! ## Private helper 1: extracting an isolated flat substrip from a monotone index selection -/

private lemma extract_substrip {S : Society} (hS : S.IsValid)
    {T : Transaction} {X Y : List ℕ}
    (hT : IsPlanarWithSegments S T X Y)
    (hIso : IsIsolatedTransaction S T X Y)
    (hFlat : IsFlatTransaction S T X Y)
    {m : ℕ} (hm : 2 ≤ m)
    (idx : Fin m → Fin T.paths.length) (hidx : StrictMono idx) :
    ∃ (Q : Transaction) (XQ YQ : List ℕ) (hQlen : Q.paths.length = m),
      (∀ i : Fin m, Q.paths[i.1]'(hQlen.symm ▸ i.2) = T.paths[idx i]) ∧
      XQ.Sublist X ∧ YQ.Sublist Y ∧
      IsPlanarWithSegments S Q XQ YQ ∧
      IsIsolatedTransaction S Q XQ YQ ∧
      IsFlatTransaction S Q XQ YQ ∧
      (stripSubgraph S Q XQ YQ).verts ⊆ (stripSubgraph S T X Y).verts ∧
      (∃ xL xR yL yR : ℕ,
        xL ∈ X ∧ xR ∈ X ∧ yL ∈ Y ∧ yR ∈ Y ∧
        ((T.paths[idx ⟨0, by omega⟩]).first = xL ∧ (T.paths[idx ⟨0, by omega⟩]).last = yL ∨
         (T.paths[idx ⟨0, by omega⟩]).first = yL ∧ (T.paths[idx ⟨0, by omega⟩]).last = xL) ∧
        ((T.paths[idx ⟨m - 1, by omega⟩]).first = xR ∧ (T.paths[idx ⟨m - 1, by omega⟩]).last = yR ∨
         (T.paths[idx ⟨m - 1, by omega⟩]).first = yR ∧ (T.paths[idx ⟨m - 1, by omega⟩]).last = xR) ∧
        (∀ v ∈ X, v ∈ XQ ↔ X.idxOf xL ≤ X.idxOf v ∧ X.idxOf v ≤ X.idxOf xR) ∧
        (∀ v ∈ Y, v ∈ YQ ↔ Y.idxOf yR ≤ Y.idxOf v ∧ Y.idxOf v ≤ Y.idxOf yL)) := by
  have hndX : X.Nodup := isSegmentList_nodup hS.2.1 hT.2.2.1
  have hndY : Y.Nodup := isSegmentList_nodup hS.2.1 hT.2.2.2.1
  obtain ⟨xs, ys, hxs_len, hys_len, hends, hxs_sub, hys_sub⟩ := hT.2.2.2.2.2.2
  have hxs_mem : ∀ j : Fin T.paths.length, xs[j.1]'(by omega) ∈ X := fun j =>
    hxs_sub.subset (List.getElem_mem _)
  have hys_mem : ∀ j : Fin T.paths.length, ys[j.1]'(by omega) ∈ Y := fun j =>
    hys_sub.subset (List.mem_reverse.mpr (List.getElem_mem _))
  have hxs_mono : ∀ {a b : Fin T.paths.length}, a < b →
      X.idxOf (xs[a.1]'(by omega)) < X.idxOf (xs[b.1]'(by omega)) := fun {a b} hab =>
    sublist_idxOf_lt hxs_sub hndX (i := a.1) (j := b.1) (by omega) (by omega) hab
  have hys_anti : ∀ {a b : Fin T.paths.length}, a < b →
      Y.idxOf (ys[b.1]'(by omega)) < Y.idxOf (ys[a.1]'(by omega)) := by
    intro a b hab
    have hlt := sublist_idxOf_lt hys_sub hndY
      (i := ys.length - 1 - b.1) (j := ys.length - 1 - a.1)
      (by rw [List.length_reverse]; omega) (by rw [List.length_reverse]; omega) (by omega)
    rw [List.getElem_reverse, List.getElem_reverse] at hlt
    have h1 : ys.length - 1 - (ys.length - 1 - b.1) = b.1 := by omega
    have h2 : ys.length - 1 - (ys.length - 1 - a.1) = a.1 := by omega
    simpa only [h1, h2] using hlt
  let i0 : Fin T.paths.length := idx ⟨0, by omega⟩
  let im : Fin T.paths.length := idx ⟨m - 1, by omega⟩
  have hi0m : i0 < im := hidx (Fin.mk_lt_mk.mpr (by omega))
  let xL := xs[i0.1]'(by omega)
  let xR := xs[im.1]'(by omega)
  let yL := ys[i0.1]'(by omega)
  let yR := ys[im.1]'(by omega)
  have hxL : xL ∈ X := hxs_mem i0
  have hxR : xR ∈ X := hxs_mem im
  have hyL : yL ∈ Y := hys_mem i0
  have hyR : yR ∈ Y := hys_mem im
  have hxLR : X.idxOf xL < X.idxOf xR := hxs_mono hi0m
  have hyRL : Y.idxOf yR < Y.idxOf yL := hys_anti hi0m
  let Q : Transaction := ⟨List.ofFn fun i : Fin m => T.paths[idx i]⟩
  let XQ : List ℕ := subSlice X (X.idxOf xL) (X.idxOf xR)
  let YQ : List ℕ := subSlice Y (Y.idxOf yR) (Y.idxOf yL)
  have hQlen : Q.paths.length = m := List.length_ofFn
  have hQget : ∀ i : Fin m, Q.paths[i.1]'(by omega) = T.paths[idx i] := fun i => by
    simp only [Q, List.getElem_ofFn, Fin.getElem_fin]
  have hXQ_sub : XQ.Sublist X := subSlice_sublist X _ _
  have hYQ_sub : YQ.Sublist Y := subSlice_sublist Y _ _
  have hXQ_iff : ∀ v ∈ X, v ∈ XQ ↔ X.idxOf xL ≤ X.idxOf v ∧ X.idxOf v ≤ X.idxOf xR := by
    intro v hv
    rw [mem_subSlice_iff (le_of_lt hxLR) (List.idxOf_lt_length_iff.mpr hxR)]
    constructor
    · rintro ⟨k, hk1, hk2, hklt, rfl⟩
      have hidx_k : X.idxOf (X[k]'hklt) = k := by
        have := (hndX.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hklt)))
        exact this
      rw [hidx_k]; exact ⟨hk1, hk2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨X.idxOf v, h1, h2, List.idxOf_lt_length_iff.mpr hv, List.getElem_idxOf _⟩
  have hYQ_iff : ∀ v ∈ Y, v ∈ YQ ↔ Y.idxOf yR ≤ Y.idxOf v ∧ Y.idxOf v ≤ Y.idxOf yL := by
    intro v hv
    rw [mem_subSlice_iff (le_of_lt hyRL) (List.idxOf_lt_length_iff.mpr hyL)]
    constructor
    · rintro ⟨k, hk1, hk2, hklt, rfl⟩
      have hidx_k : Y.idxOf (Y[k]'hklt) = k := by
        have := (hndY.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hklt)))
        exact this
      rw [hidx_k]; exact ⟨hk1, hk2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Y.idxOf v, h1, h2, List.idxOf_lt_length_iff.mpr hv, List.getElem_idxOf _⟩
  have hsub_of_mono : ∀ {l : List ℕ} (_hnd : l.Nodup)
      {k : ℕ} (f : Fin k → ℕ) (_hf_mem : ∀ i, f i ∈ l)
      (_hf_mono : ∀ {a b : Fin k}, a < b → l.idxOf (f a) < l.idxOf (f b)),
      (List.ofFn f).Sublist l := by
    have hmap : ∀ (l A : List ℕ), l.Nodup → A.Nodup → (∀ a ∈ A, a ∈ l) →
        (∀ i j (hi : i < A.length) (hj : j < A.length), i < j → l.idxOf (A[i]'hi) < l.idxOf (A[j]'hj)) →
        A.Sublist l := by
      intro l
      induction l with
      | nil =>
        intro A _ _ hmem _
        cases A with
        | nil => exact List.Sublist.slnil
        | cons a _ => exact (List.not_mem_nil (hmem a (List.mem_cons_self))).elim
      | cons x xs ih =>
        intro A hnd hndA hmem hord
        obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
        cases A with
        | nil => exact List.nil_sublist _
        | cons a as =>
          obtain ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hndA
          by_cases hax : a = x
          · subst hax
            refine List.Sublist.cons_cons a (ih as hnd_xs hnd_as ?_ ?_)
            · intro b hb
              have hne : b ≠ a := fun h => ha_not (h ▸ hb)
              exact (List.mem_cons.mp (hmem b (List.mem_cons_of_mem _ hb))).resolve_left hne
            · intro i j hi hj hij
              have hne_i : as[i]'hi ≠ a := fun h => ha_not (h ▸ List.getElem_mem hi)
              have hne_j : as[j]'hj ≠ a := fun h => ha_not (h ▸ List.getElem_mem hj)
              have hstep := hord (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
              simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne_i.symm,
                List.idxOf_cons_ne _ hne_j.symm] at hstep
              omega
          · refine List.Sublist.cons x (ih (a :: as) hnd_xs hndA ?_ ?_)
            · intro b hb
              have hne : b ≠ x := by
                rcases List.mem_cons.mp hb with rfl | hb'
                · exact hax
                · intro hbx; subst b
                  rcases List.mem_iff_getElem.mp hb' with ⟨j, hj, hgj⟩
                  have hstep := hord 0 (j + 1) (by simp) (by simp; omega) (by omega)
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hgj,
                    List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hax)] at hstep
                  omega
              exact (List.mem_cons.mp (hmem b hb)).resolve_left hne
            · intro i j hi hj hij
              have hne_i : (a :: as)[i]'hi ≠ x := by
                cases i with
                | zero => exact hax
                | succ i' =>
                  intro heq
                  have hstep := hord 0 (i' + 1) (by simp) hi (by omega)
                  simp only [List.getElem_cons_zero, heq, List.idxOf_cons_self,
                    List.idxOf_cons_ne _ (Ne.symm hax)] at hstep
                  omega
              have hne_j : (a :: as)[j]'hj ≠ x := by
                cases j with
                | zero => omega
                | succ j' =>
                  intro heq
                  have hstep := hord 0 (j' + 1) (by simp) hj (by omega)
                  simp only [List.getElem_cons_zero, heq, List.idxOf_cons_self,
                    List.idxOf_cons_ne _ (Ne.symm hax)] at hstep
                  omega
              have hstep := hord i j hi hj hij
              rw [List.idxOf_cons_ne _ hne_i.symm, List.idxOf_cons_ne _ hne_j.symm] at hstep
              omega
    intro l hnd k f hf_mem hf_mono
    refine hmap l (List.ofFn f) hnd ?_ ?_ ?_
    · rw [List.nodup_ofFn]; intro a b hab
      rcases lt_trichotomy a b with h | rfl | h
      · exact (ne_of_lt (hf_mono h) (congrArg (List.idxOf · l) hab)).elim
      · rfl
      · exact (ne_of_gt (hf_mono h) (congrArg (List.idxOf · l) hab)).elim
    · intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact hf_mem i
    · intro i j hi hj hij
      rw [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      exact hf_mono (Fin.mk_lt_mk.mpr hij)
  have hQ_planar : IsPlanarWithSegments S Q XQ YQ := by
    obtain ⟨A, B, hA, hB, hAB, hendsAB⟩ := hT.1.2.2
    refine ⟨⟨fun P hP => by
      rcases List.mem_ofFn.mp hP with ⟨i, rfl⟩
      exact hT.1.1 _ (List.getElem_mem _),
      fun i j hij v hv1 hv2 => by
        simp only [Q, Fin.getElem_fin, List.getElem_ofFn] at hv1 hv2
        have hi : i.1 < m := hQlen ▸ i.2
        have hj : j.1 < m := hQlen ▸ j.2
        have hne : idx ⟨i.1, hi⟩ ≠ idx ⟨j.1, hj⟩ := fun h =>
          hij (Fin.ext (by simpa using congrArg Fin.val (hidx.injective h)))
        exact hT.1.2.1 (idx ⟨i.1, hi⟩) (idx ⟨j.1, hj⟩) hne v hv1 hv2,
      ⟨A, B, hA, hB, hAB, fun P hP => by
        rcases List.mem_ofFn.mp hP with ⟨i, rfl⟩
        exact hendsAB _ (List.getElem_mem _)⟩⟩,
      by omega,
      subSlice_isSegmentList hT.2.2.1 _ _,
      subSlice_isSegmentList hT.2.2.2.1 _ _,
      Set.disjoint_left.mpr (fun v h1 h2 =>
        Set.disjoint_left.mp hT.2.2.2.2.1 (hXQ_sub.subset h1) (hYQ_sub.subset h2)),
      by rcases hT.2.2.2.2.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
         · exact Or.inl ⟨r, (List.Sublist.append hXQ_sub hYQ_sub).trans hr⟩
         · exact Or.inr ⟨r, (List.Sublist.append hXQ_sub hYQ_sub).trans hr⟩,
      ?_⟩
    let xsQ : List ℕ := List.ofFn fun i : Fin m => xs[(idx i).1]'(by omega)
    let ysQ : List ℕ := List.ofFn fun i : Fin m => ys[(idx i).1]'(by omega)
    refine ⟨xsQ, ysQ, by simp [xsQ, hQlen], by simp [ysQ, hQlen], fun i => ?_, ?_, ?_⟩
    · simp only [Q, xsQ, ysQ, List.getElem_ofFn, Fin.getElem_fin]
      exact hends (idx ⟨i.1, by omega⟩)
    · have hndXQ : XQ.Nodup := hXQ_sub.nodup hndX
      refine hsub_of_mono hndXQ (fun i : Fin m => xs[(idx i).1]'(by omega)) (fun i => ?_) (fun {a b} hab => ?_)
      · rw [hXQ_iff _ (hxs_mem (idx i))]
        refine ⟨?_, ?_⟩
        · by_cases h0 : i.1 = 0
          · have : idx i = i0 := congrArg idx (Fin.ext h0); rw [this]
          · exact le_of_lt (hxs_mono (hidx (Fin.mk_lt_mk.mpr (by omega))))
        · by_cases hm1 : i.1 = m - 1
          · have : idx i = im := congrArg idx (Fin.ext hm1); rw [this]
          · exact le_of_lt (hxs_mono (hidx (Fin.mk_lt_mk.mpr (by have := i.2; omega))))
      · have hltX : X.idxOf (xs[(idx a).1]'(by omega)) < X.idxOf (xs[(idx b).1]'(by omega)) :=
          hxs_mono (hidx hab)
        have haXQ : xs[(idx a).1]'(by omega) ∈ XQ := by
          rw [hXQ_iff _ (hxs_mem (idx a))]
          refine ⟨?_, ?_⟩
          · by_cases h : a.1 = 0
            · exact le_of_eq (by rw [show idx a = i0 from congrArg idx (Fin.ext h)])
            · exact le_of_lt (hxs_mono (hidx (Fin.mk_lt_mk.mpr (by omega))))
          · by_cases h : a.1 = m - 1
            · exact le_of_eq (by rw [show idx a = im from congrArg idx (Fin.ext h)])
            · exact le_of_lt (hxs_mono (hidx (Fin.mk_lt_mk.mpr (by have := a.2; omega))))
        have hbXQ : xs[(idx b).1]'(by omega) ∈ XQ := by
          rw [hXQ_iff _ (hxs_mem (idx b))]
          refine ⟨?_, ?_⟩
          · by_cases h : b.1 = 0
            · exact le_of_eq (by rw [show idx b = i0 from congrArg idx (Fin.ext h)])
            · exact le_of_lt (hxs_mono (hidx (Fin.mk_lt_mk.mpr (by omega))))
          · by_cases h : b.1 = m - 1
            · exact le_of_eq (by rw [show idx b = im from congrArg idx (Fin.ext h)])
            · exact le_of_lt (hxs_mono (hidx (Fin.mk_lt_mk.mpr (by have := b.2; omega))))
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · have hsame : xs[(idx b).1]'(by omega) = xs[(idx a).1]'(by omega) := by
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr haXQ)
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hbXQ)
            have hget : XQ[XQ.idxOf (xs[(idx b).1]'(by omega))]'(List.idxOf_lt_length_iff.mpr hbXQ) =
                XQ[XQ.idxOf (xs[(idx a).1]'(by omega))]'(List.idxOf_lt_length_iff.mpr haXQ) := by congr 1
            rwa [h1, h2] at hget
          exact ne_of_lt hltX (congrArg (List.idxOf · X) hsame.symm)
        · have hback := sublist_idxOf_lt hXQ_sub hndX
            (i := XQ.idxOf (xs[(idx b).1]'(by omega))) (j := XQ.idxOf (xs[(idx a).1]'(by omega)))
            (List.idxOf_lt_length_iff.mpr hbXQ) (List.idxOf_lt_length_iff.mpr haXQ) hgt
          simp only [List.getElem_idxOf] at hback; omega
    · have hndYQ : YQ.Nodup := hYQ_sub.nodup hndY
      have hrev_eq : ysQ.reverse = List.ofFn (fun i : Fin m => ys[(idx ⟨m - 1 - i.1, by omega⟩).1]'(by omega)) := by
        refine List.ext_getElem (by simp [ysQ]) fun k hk1 hk2 => ?_
        simp only [ysQ, List.length_reverse, List.length_ofFn] at hk1 hk2
        rw [List.getElem_reverse]
        simp only [ysQ, List.length_ofFn, List.getElem_ofFn]
      rw [hrev_eq]
      refine hsub_of_mono hndYQ (fun i : Fin m => ys[(idx ⟨m - 1 - i.1, by omega⟩).1]'(by omega)) (fun i => ?_) (fun {a b} hab => ?_)
      · rw [hYQ_iff _ (hys_mem (idx ⟨m - 1 - i.1, by omega⟩))]
        refine ⟨?_, ?_⟩
        · by_cases h0 : i.1 = 0
          · have : idx ⟨m - 1 - i.1, by omega⟩ = im := congrArg idx (Fin.ext (by dsimp only; omega)); rw [this]
          · exact le_of_lt (hys_anti (hidx (Fin.mk_lt_mk.mpr (by omega))))
        · by_cases hm1 : i.1 = m - 1
          · have : idx ⟨m - 1 - i.1, by omega⟩ = i0 := congrArg idx (Fin.ext (by dsimp only; omega)); rw [this]
          · exact le_of_lt (hys_anti (hidx (Fin.mk_lt_mk.mpr (by have := i.2; omega))))
      · have hltY : Y.idxOf (ys[(idx ⟨m - 1 - a.1, by omega⟩).1]'(by omega)) <
            Y.idxOf (ys[(idx ⟨m - 1 - b.1, by omega⟩).1]'(by omega)) :=
          hys_anti (hidx (Fin.mk_lt_mk.mpr (by have := b.2; have : a.1 < b.1 := hab; omega)))
        have haYQ : ys[(idx ⟨m - 1 - a.1, by omega⟩).1]'(by omega) ∈ YQ := by
          rw [hYQ_iff _ (hys_mem _)]
          refine ⟨?_, ?_⟩
          · by_cases h : a.1 = 0
            · exact le_of_eq (by rw [show idx ⟨m - 1 - a.1, by omega⟩ = im from congrArg idx (Fin.ext (by dsimp only; omega))])
            · exact le_of_lt (hys_anti (hidx (Fin.mk_lt_mk.mpr (by omega))))
          · by_cases h : a.1 = m - 1
            · exact le_of_eq (by rw [show idx ⟨m - 1 - a.1, by omega⟩ = i0 from congrArg idx (Fin.ext (by dsimp only; omega))])
            · exact le_of_lt (hys_anti (hidx (Fin.mk_lt_mk.mpr (by have := a.2; omega))))
        have hbYQ : ys[(idx ⟨m - 1 - b.1, by omega⟩).1]'(by omega) ∈ YQ := by
          rw [hYQ_iff _ (hys_mem _)]
          refine ⟨?_, ?_⟩
          · by_cases h : b.1 = 0
            · exact le_of_eq (by rw [show idx ⟨m - 1 - b.1, by omega⟩ = im from congrArg idx (Fin.ext (by dsimp only; omega))])
            · exact le_of_lt (hys_anti (hidx (Fin.mk_lt_mk.mpr (by omega))))
          · by_cases h : b.1 = m - 1
            · exact le_of_eq (by rw [show idx ⟨m - 1 - b.1, by omega⟩ = i0 from congrArg idx (Fin.ext (by dsimp only; omega))])
            · exact le_of_lt (hys_anti (hidx (Fin.mk_lt_mk.mpr (by have := b.2; omega))))
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · have hsame : ys[(idx ⟨m - 1 - b.1, by omega⟩).1]'(by omega) = ys[(idx ⟨m - 1 - a.1, by omega⟩).1]'(by omega) := by
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr haYQ)
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hbYQ)
            have hget : YQ[YQ.idxOf (ys[(idx ⟨m - 1 - b.1, by omega⟩).1]'(by omega))]'(List.idxOf_lt_length_iff.mpr hbYQ) =
                YQ[YQ.idxOf (ys[(idx ⟨m - 1 - a.1, by omega⟩).1]'(by omega))]'(List.idxOf_lt_length_iff.mpr haYQ) := by congr 1
            rwa [h1, h2] at hget
          exact ne_of_lt hltY (congrArg (List.idxOf · Y) hsame.symm)
        · have hback := sublist_idxOf_lt hYQ_sub hndY
            (i := YQ.idxOf (ys[(idx ⟨m - 1 - b.1, by omega⟩).1]'(by omega)))
            (j := YQ.idxOf (ys[(idx ⟨m - 1 - a.1, by omega⟩).1]'(by omega)))
            (List.idxOf_lt_length_iff.mpr hbYQ) (List.idxOf_lt_length_iff.mpr haYQ) hgt
          simp only [List.getElem_idxOf] at hback; omega
  let idxQ : Fin Q.paths.length → Fin T.paths.length := fun i => idx ⟨i.1, by omega⟩
  have hidxQ_mono : StrictMono idxQ := fun a b hab => hidx (Fin.mk_lt_mk.mpr hab)
  have hidxQ_eq : ∀ i : Fin Q.paths.length, Q.paths[i] = T.paths[idxQ i] := fun i => by
    rw [Fin.getElem_fin]; exact hQget ⟨i.1, by omega⟩
  obtain ⟨hQIso, hQFlat, hQsubV, _⟩ := substrip_isolated_and_flat hS hT hIso hFlat hQ_planar
    (by omega) idxQ hidxQ_mono hidxQ_eq hXQ_sub hYQ_sub xL xR yL yR
    (by rw [hQget ⟨0, by omega⟩]; exact hends i0)
    (by simp only [hQlen]; rw [hQget ⟨m - 1, by omega⟩]; exact hends im)
    hxL hxR hyL hyR hxLR hyRL hXQ_iff hYQ_iff
  exact ⟨Q, XQ, YQ, hQlen, hQget, hXQ_sub, hYQ_sub, hQ_planar, hQIso, hQFlat, hQsubV,
    ⟨xL, xR, yL, yR, hxL, hxR, hyL, hyR, hends i0, hends im, hXQ_iff, hYQ_iff⟩⟩

/-! ## Private helper 2: deleting additional vertices disjoint from `Q` preserves isolation and flatness -/

private lemma deleteVerts_preserves_flat_and_isolated {S : Society} (hS : S.IsValid)
    {Z₁ Z₂ : Finset ℕ} (hZsub : Z₁ ⊆ Z₂)
    {Q : Transaction} {XQ YQ : List ℕ}
    (hQ : IsPlanarWithSegments (deleteVertsSociety S Z₁) Q XQ YQ)
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z₁) Q XQ YQ)
    (hFlat : IsFlatTransaction (deleteVertsSociety S Z₁) Q XQ YQ)
    (hnoZ2 : ∀ P ∈ Q.paths, ∀ v ∈ P.verts, v ∉ Z₂) :
    ∃ (Q' : Transaction) (hQ'len : Q'.paths.length = Q.paths.length),
      (∀ i : Fin Q.paths.length, (Q'.paths[i.1]'(hQ'len.symm ▸ i.2)).verts = Q.paths[i].verts) ∧
      IsPlanarWithSegments (deleteVertsSociety S Z₂) Q' XQ YQ ∧
      IsIsolatedTransaction (deleteVertsSociety S Z₂) Q' XQ YQ ∧
      IsFlatTransaction (deleteVertsSociety S Z₂) Q' XQ YQ := by
  classical
  let S₁ := deleteVertsSociety S Z₁
  let S₂ := deleteVertsSociety S Z₂
  have hS₁ : S₁.IsValid := deleteVertsSociety_isValid hS Z₁
  have hS₂ : S₂.IsValid := deleteVertsSociety_isValid hS Z₂
  -- Every edge of `S₂` is an edge of `S₁`!
  have hedge_21 : ∀ j : Fin S₂.graph.m, ∃ i : Fin S₁.graph.m, S₁.graph.edge i = S₂.graph.edge j := by
    intro j
    have hj_mem : S₂.graph.edge j ∈ S₂.graph.edges := List.getElem_mem j.2
    simp only [S₂, deleteVertsSociety, deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not] at hj_mem
    have h1_mem : S₂.graph.edge j ∈ S₁.graph.edges := by
      simp only [S₁, deleteVertsSociety, deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
        Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨hj_mem.1, fun h => hj_mem.2.1 (hZsub h), fun h => hj_mem.2.2 (hZsub h)⟩
    rcases List.mem_iff_getElem.mp h1_mem with ⟨i, hi, heq⟩
    exact ⟨⟨i, hi⟩, heq⟩
  -- Lift each path `P ∈ Q.paths` from `S₁` to `S₂` (same vertices, first, last, inner)!
  have hliftP : ∀ (P : Path), P ∈ Q.paths → ∃ P' : Path,
      P'.IsPathIn S₂.graph {v | v < S₂.graph.n} {e | e < S₂.graph.m} ∧
      P'.verts = P.verts ∧ P'.first = P.first ∧ P'.last = P.last ∧ P'.inner = P.inner ∧
      ∀ k : Fin P'.edges.length, ∃ k₁ : Fin P.edges.length,
        ∃ h2 : P'.edges[k] < S₂.graph.m, ∃ h1 : P.edges[k₁] < S₁.graph.m,
          S₂.graph.edge ⟨P'.edges[k], h2⟩ = S₁.graph.edge ⟨P.edges[k₁], h1⟩ := by
    intro P hPm
    have hPp := (hQ.1.1 P hPm).1
    have hstep : ∀ k : Fin P.edges.length, ∃ idx : Fin S₂.graph.m,
        S₂.graph.edge idx = S₁.graph.edge ⟨P.edges[k], (hPp.2.2.2.2 k).1⟩ := by
      intro k
      obtain ⟨hlt, _, hjo⟩ := hPp.2.2.2.2 k
      have hmem1 : S₁.graph.edge ⟨P.edges[k], hlt⟩ ∈ S₁.graph.edges := List.getElem_mem hlt
      simp only [S₁, deleteVertsSociety, deleteVertsGraph, List.mem_filter] at hmem1
      have hlen := hPp.2.2.1
      have hv1 : P.verts.getD k.1 0 ∈ P.verts := by
        rw [List.getD_eq_getElem P.verts 0 (n := k.1) (by omega)]; exact List.getElem_mem _
      have hv2 : P.verts.getD (k.1 + 1) 0 ∈ P.verts := by
        rw [List.getD_eq_getElem P.verts 0 (n := k.1 + 1) (by omega)]; exact List.getElem_mem _
      have hno1 : (S₁.graph.edge ⟨P.edges[k], hlt⟩).1 ∉ Z₂ := by
        rcases hjo with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact ha ▸ hnoZ2 P hPm _ hv1
        · exact ha ▸ hnoZ2 P hPm _ hv2
      have hno2 : (S₁.graph.edge ⟨P.edges[k], hlt⟩).2 ∉ Z₂ := by
        rcases hjo with ⟨_, hb⟩ | ⟨_, hb⟩
        · exact hb ▸ hnoZ2 P hPm _ hv2
        · exact hb ▸ hnoZ2 P hPm _ hv1
      have hmem2 : S₁.graph.edge ⟨P.edges[k], hlt⟩ ∈ S₂.graph.edges := by
        simp only [S₂, deleteVertsSociety, deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
          Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨hmem1.1, hno1, hno2⟩
      rcases List.mem_iff_getElem.mp hmem2 with ⟨idx, hidx, heq⟩
      exact ⟨⟨idx, hidx⟩, heq⟩
    let P' : Path := ⟨P.verts, List.ofFn fun k : Fin P.edges.length => (hstep k).choose.1⟩
    refine ⟨P', ⟨hPp.1, hPp.2.1, by simp [P', hPp.2.2.1], hPp.2.2.2.1, fun ⟨k, hk⟩ => ?_⟩,
      rfl, rfl, rfl, rfl, fun ⟨k, hk⟩ => ?_⟩
    · have hk' : k < P.edges.length := by simpa [P'] using hk
      have hget : P'.edges[k]'hk = (hstep ⟨k, hk'⟩).choose.1 := by simp [P']
      have hlt2 := (hstep ⟨k, hk'⟩).choose.2
      refine ⟨hget ▸ hlt2, hget ▸ hlt2, ?_⟩
      have hge : S₂.graph.edge ⟨P'.edges[k]'hk, hget ▸ hlt2⟩ = S₂.graph.edge (hstep ⟨k, hk'⟩).choose := by
        congr 1; exact Fin.ext hget
      change Joins (S₂.graph.edge ⟨P'.edges[k]'hk, hget ▸ hlt2⟩) (P.verts.getD k 0) (P.verts.getD (k + 1) 0)
      rw [hge, (hstep ⟨k, hk'⟩).choose_spec]
      exact (hPp.2.2.2.2 ⟨k, hk'⟩).2.2
    · have hk' : k < P.edges.length := by simpa [P'] using hk
      have hget : P'.edges[k]'hk = (hstep ⟨k, hk'⟩).choose.1 := by simp [P']
      have hlt2 := (hstep ⟨k, hk'⟩).choose.2
      refine ⟨⟨k, hk'⟩, by simpa only [Fin.getElem_fin] using hget ▸ hlt2, (hPp.2.2.2.2 ⟨k, hk'⟩).1, ?_⟩
      have hge : S₂.graph.edge ⟨P'.edges[k]'hk, hget ▸ hlt2⟩ =
          S₂.graph.edge (hstep ⟨k, hk'⟩).choose := by
        congr 1; exact Fin.ext hget
      simpa only [Fin.getElem_fin] using hge.trans (hstep ⟨k, hk'⟩).choose_spec
  let Q' : Transaction := ⟨List.ofFn fun i : Fin Q.paths.length => (hliftP Q.paths[i] (List.getElem_mem i.2)).choose⟩
  have hQ'len : Q'.paths.length = Q.paths.length := List.length_ofFn
  have hQ'get_v : ∀ i : Fin Q.paths.length, (Q'.paths[i.1]'(by omega)).verts = Q.paths[i].verts := fun i => by
    simp only [Q', List.getElem_ofFn]; exact (hliftP Q.paths[i] (List.getElem_mem i.2)).choose_spec.2.1
  have hQ'get_f : ∀ i : Fin Q.paths.length, (Q'.paths[i.1]'(by omega)).first = Q.paths[i].first := fun i => by
    simp only [Q', List.getElem_ofFn]; exact (hliftP Q.paths[i] (List.getElem_mem i.2)).choose_spec.2.2.1
  have hQ'get_l : ∀ i : Fin Q.paths.length, (Q'.paths[i.1]'(by omega)).last = Q.paths[i].last := fun i => by
    simp only [Q', List.getElem_ofFn]; exact (hliftP Q.paths[i] (List.getElem_mem i.2)).choose_spec.2.2.2.1
  have hQ'planar : IsPlanarWithSegments S₂ Q' XQ YQ := by
    obtain ⟨A, B, hA, hB, hAB, hendsAB⟩ := hQ.1.2.2
    refine ⟨⟨fun P' hP' => by
      rcases List.mem_ofFn.mp hP' with ⟨i, rfl⟩
      have hsp := (hliftP Q.paths[i] (List.getElem_mem i.2)).choose_spec
      exact ⟨hsp.1, fun v hv => (hQ.1.1 Q.paths[i] (List.getElem_mem i.2)).2 v (hsp.2.2.2.2.1 ▸ hv)⟩,
      fun i j hij v hv1 hv2 => by
        have hi : i.1 < Q.paths.length := hQ'len ▸ i.2
        have hj : j.1 < Q.paths.length := hQ'len ▸ j.2
        have h1 := hQ'get_v ⟨i.1, hi⟩
        have h2 := hQ'get_v ⟨j.1, hj⟩
        simp only [Fin.getElem_fin] at hv1 hv2 ⊢
        rw [h1] at hv1; rw [h2] at hv2
        exact hQ.1.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) v hv1 hv2,
      ⟨A, B, hA, hB, hAB, fun P' hP' => by
        rcases List.mem_ofFn.mp hP' with ⟨i, rfl⟩
        have hsp := (hliftP Q.paths[i] (List.getElem_mem i.2)).choose_spec
        rw [hsp.2.2.1, hsp.2.2.2.1]
        exact hendsAB Q.paths[i] (List.getElem_mem i.2)⟩⟩,
      by have := hQ.2.1; omega, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2.1, ?_⟩
    obtain ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩ := hQ.2.2.2.2.2.2
    refine ⟨xs, ys, by omega, by omega, fun i => ?_, hsubX, hsubY⟩
    have hi : i.1 < Q.paths.length := hQ'len ▸ i.2
    have hf := hQ'get_f ⟨i.1, hi⟩
    have hl := hQ'get_l ⟨i.1, hi⟩
    simp only [Fin.getElem_fin] at hf hl ⊢
    rw [hf, hl]; exact hends ⟨i.1, hi⟩
  -- Shared vertex sets: `stripBaseH`, `stripBaseH'`, `boundaryPathsVerts`, `stripInnerCore` are IDENTICAL!
  have hmem_paths_iff : ∀ v, (∃ P' ∈ Q'.paths, v ∈ P'.verts) ↔ (∃ P ∈ Q.paths, v ∈ P.verts) := by
    intro v; constructor
    · rintro ⟨P', hP', hv⟩
      rcases List.mem_iff_getElem.mp hP' with ⟨i, hi, rfl⟩
      exact ⟨Q.paths[i]'(by omega), List.getElem_mem _, (hQ'get_v ⟨i, by omega⟩) ▸ hv⟩
    · rintro ⟨P, hP, hv⟩
      rcases List.mem_iff_getElem.mp hP with ⟨i, hi, rfl⟩
      exact ⟨Q'.paths[i]'(by omega), List.getElem_mem _, (hQ'get_v ⟨i, hi⟩).symm ▸ hv⟩
  have hH_eq : (stripBaseH S₂ Q').verts = (stripBaseH S₁ Q).verts := by
    ext v; unfold stripBaseH unionPaths
    simp only [Set.mem_union, Set.mem_ofPred_eq, hmem_paths_iff]; rfl
  have hH'_eq : (stripBaseH' Q' XQ YQ).verts = (stripBaseH' Q XQ YQ).verts := by
    ext v; unfold stripBaseH' unionPaths
    simp only [Set.mem_union, Set.mem_ofPred_eq, hmem_paths_iff]
  have hbd_eq : boundaryPathsVerts Q' = boundaryPathsVerts Q := by
    ext v; unfold boundaryPathsVerts
    have hpos : 0 < Q.paths.length := by have := hQ.2.1; omega
    have hne1 : Q.paths ≠ [] := List.ne_nil_of_length_pos hpos
    have hne2 : Q'.paths ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.head?_eq_some_head hne2, List.head_eq_getElem_zero,
        List.getLast?_eq_getLast_of_ne_nil hne2, List.getLast_eq_getElem,
        List.head?_eq_some_head hne1, List.head_eq_getElem_zero,
        List.getLast?_eq_getLast_of_ne_nil hne1, List.getLast_eq_getElem]
    simp only [Option.mem_def, Option.some.injEq, Set.mem_ofPred_eq, exists_eq_left']
    have h0 := hQ'get_v ⟨0, hpos⟩
    have hl := hQ'get_v ⟨Q.paths.length - 1, by omega⟩
    simp only [hQ'len]
    rw [h0, hl]; rfl
  have hcore_eq : stripInnerCore Q' XQ YQ = stripInnerCore Q XQ YQ := by
    ext v; simp only [stripInnerCore, Set.mem_sdiff, hH'_eq, hbd_eq]
  -- `SameOffComp` in `S₂` implies `SameOffComp` in `S₁`!
  have hcomp_21 : ∀ c x, SameOffComp S₂.graph (stripBaseH S₂ Q') c x →
      SameOffComp S₁.graph (stripBaseH S₁ Q) c x := by
    intro c x h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ⟨hstep.1, hstep.2.1, hH_eq ▸ hstep.2.2.1, hH_eq ▸ hstep.2.2.2.1, ?_⟩
      obtain ⟨hne, e, he, hjo⟩ := hstep.2.2.2.2
      rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      obtain ⟨i, hi⟩ := hedge_21 ⟨j, hj⟩
      exact ⟨hne, S₁.graph.edge i, List.getElem_mem i.2, hi.symm ▸ hjo⟩
  -- Key helper: every `S₁`-vertex in `(stripSubgraph S₁ Q XQ YQ).verts ∩ (stripBaseH S₁ Q).verts` lies in `H'`!
  have hstrip1_inter_H : ∀ v, v ∈ (stripSubgraph S₁ Q XQ YQ).verts → v ∈ (stripBaseH S₁ Q).verts →
      v ∈ (stripBaseH' Q XQ YQ).verts := by
    intro v hvSt hvH
    rcases hvSt with hvH' | ⟨_, _, _, hvNotDel⟩
    · exact hvH'
    · by_contra hnot; exact hvNotDel ⟨hvH, hnot⟩
  -- `hchords` for `S₂`:
  have hchords2 : ∀ (j : Fin S₂.graph.m) (u v : ℕ), Joins (S₂.graph.edge j) u v →
      u ∈ stripInnerCore Q' XQ YQ → v ∈ (stripBaseH S₂ Q').verts → v ∈ (stripBaseH' Q' XQ YQ).verts := by
    intro j u v hjo huCore hvH
    obtain ⟨i, hi⟩ := hedge_21 j
    rw [hcore_eq] at huCore
    have hvSt1 : v ∈ (stripSubgraph S₁ Q XQ YQ).verts :=
      hIso i u v (hi.symm ▸ hjo) ⟨Or.inl huCore.1, huCore.2⟩
    exact hH'_eq.symm ▸ hstrip1_inter_H v hvSt1 (hH_eq ▸ hvH)
  -- Every component strip bridge of `Q'` in `S₂` sits inside a component strip bridge of `Q` in `S₁`!
  have hcompBr_21 : ∀ (c : ℕ) (hc_lt : c < S₂.graph.n) (hc_out : c ∉ (stripBaseH S₂ Q').verts),
      IsStripBridge S₂ Q' XQ YQ (compBridge S₂.graph (stripBaseH S₂ Q') c) →
      IsStripBridge S₁ Q XQ YQ (compBridge S₁.graph (stripBaseH S₁ Q) c) := by
    intro c hc_lt hc_out hB
    obtain ⟨u, ⟨huB, huH⟩, huCore⟩ := hB.2
    have hu_att1 : u ∈ bridgeAttachments (stripBaseH S₁ Q) (compBridge S₁.graph (stripBaseH S₁ Q) c) := by
      refine ⟨?_, hH_eq ▸ huH⟩
      rcases huB with hcu | ⟨_, j, x, hcx, hjo⟩
      · exact ((sameOffComp_lt_and_notMem hc_lt hc_out hcu).2 huH).elim
      · obtain ⟨i, hi⟩ := hedge_21 j
        exact Or.inr ⟨hH_eq ▸ huH, i, x, hcomp_21 c x hcx, hi.symm ▸ hjo⟩
    have hB1_br : IsHBridge S₁.graph (stripBaseH S₁ Q) (compBridge S₁.graph (stripBaseH S₁ Q) c) := by
      refine Or.inr ⟨c, hc_lt, hH_eq ▸ hc_out, ?_, rfl⟩
      rcases hu_att1.1 with hcu | ⟨_, i, x, hcx, hjo⟩
      · exact ((sameOffComp_lt_and_notMem (G := S₁.graph) (hc_lt : c < S₁.graph.n) (hH_eq ▸ hc_out) hcu).2 hu_att1.2).elim
      · exact ⟨i, x, u, hcx, hu_att1.2, hjo⟩
    exact ⟨hB1_br, ⟨u, hu_att1, hcore_eq ▸ huCore⟩⟩
  -- Isolation of `Q'` in `S₂` via `isIsolatedTransaction_of_bridges_stay_in_H'`!
  have hQ'Iso : IsIsolatedTransaction S₂ Q' XQ YQ := by
    refine isIsolatedTransaction_of_bridges_stay_in_H' hS₂ hQ'planar (fun B hB w ⟨hwB, hwH⟩ => ?_) hchords2
    rcases hB.1 with ⟨e, he, _, _, _, rfl⟩ | ⟨c, hc_lt, hc_out, _, rfl⟩
    · obtain ⟨u, ⟨huB, _⟩, huCore⟩ := hB.2
      by_cases hwu : w = u
      · exact hwu ▸ huCore.1
      · have hjo : Joins (S₂.graph.edge ⟨e, he⟩) u w := by
          rcases huB with h1 | h1 <;> rcases hwB with h2 | h2
          · exact (hwu (h2.trans h1.symm)).elim
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
          · exact (hwu (h2.trans h1.symm)).elim
        exact hchords2 ⟨e, he⟩ u w hjo huCore hwH
    · have hB1 := hcompBr_21 c hc_lt hc_out hB
      rcases hwB with hcw | ⟨_, j, x, hcx, hjo⟩
      · exact ((sameOffComp_lt_and_notMem hc_lt hc_out hcw).2 hwH).elim
      · obtain ⟨i, hi⟩ := hedge_21 j
        have hcx1 := hcomp_21 c x hcx
        have hx_notH1 : x ∉ (stripBaseH S₁ Q).verts := (sameOffComp_lt_and_notMem (G := S₁.graph) (hc_lt : c < S₁.graph.n) (hH_eq ▸ hc_out) hcx1).2
        have hx_notBd : x ∉ boundaryPathsVerts Q := fun hbd => by
          rcases hbd with ⟨P, hPh, hxP⟩ | ⟨P, hPl, hxP⟩
          · exact hx_notH1 (Or.inl ⟨P, List.mem_of_head? hPh, hxP⟩)
          · exact hx_notH1 (Or.inl ⟨P, List.mem_of_getLast? hPl, hxP⟩)
        have hx_St1 : x ∈ (stripSubgraph S₁ Q XQ YQ).verts :=
          Or.inr ⟨compBridge S₁.graph (stripBaseH S₁ Q) c, hB1, Or.inl hcx1, fun h => hx_notH1 h.1⟩
        have hw_St1 : w ∈ (stripSubgraph S₁ Q XQ YQ).verts := hIso i x w (hi.symm ▸ hjo) ⟨hx_St1, hx_notBd⟩
        exact hH'_eq.symm ▸ hstrip1_inter_H w hw_St1 (hH_eq ▸ hwH)
  -- Every edge of `stripSubgraph S₂ Q' XQ YQ` has a matching edge (same endpoints) in `stripSubgraph S₁ Q XQ YQ`!
  have hstrip_edge_21 : ∀ e ∈ (stripSubgraph S₂ Q' XQ YQ).edges, ∃ h2 : e < S₂.graph.m,
      ∃ e₁ ∈ (stripSubgraph S₁ Q XQ YQ).edges, ∃ h1 : e₁ < S₁.graph.m,
        S₁.graph.edge ⟨e₁, h1⟩ = S₂.graph.edge ⟨e, h2⟩ := by
    intro e he
    have hsub2 := stripSubgraph_isSubgraphOf hS₂ hQ'planar
    have h2 : e < S₂.graph.m := (hsub2.2 e he).1
    rcases he with ⟨P', hP', heP'⟩ | ⟨B, hB, heB, heNoDel⟩
    · rcases List.mem_iff_getElem.mp hP' with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp heP' with ⟨k, hk, rfl⟩
      have hiQ : i < Q.paths.length := hQ'len ▸ hi
      have hsp := (hliftP (Q.paths[i]'hiQ) (List.getElem_mem hiQ)).choose_spec
      have hk' : k < ((hliftP (Q.paths[i]'hiQ) (List.getElem_mem hiQ)).choose).edges.length := by
        simpa [Q'] using hk
      obtain ⟨k₁, h2', h1', heq⟩ := hsp.2.2.2.2.2 ⟨k, hk'⟩
      have heq_e : (Q'.paths[i]'hi).edges[k]'hk =
          ((hliftP (Q.paths[i]'hiQ) (List.getElem_mem hiQ)).choose).edges[k]'hk' := by
        simp [Q']
      refine ⟨h2, (Q.paths[i]'hiQ).edges[k₁], Or.inl ⟨Q.paths[i]'hiQ, List.getElem_mem hiQ, List.getElem_mem _⟩, h1', ?_⟩
      exact heq.symm.trans (by congr 1; exact Fin.ext (by simpa only [Fin.getElem_fin] using heq_e.symm))
    · obtain ⟨i, hi⟩ := hedge_21 ⟨e, h2⟩
      rcases hB.1 with ⟨e', he', he'_notH, h1', h2', rfl⟩ | ⟨c, hc_lt, hc_out, _, rfl⟩
      · have hi' : S₁.graph.edge i = S₂.graph.edge ⟨e', he'⟩ := hi.trans (congrArg S₂.graph.edge (Fin.ext heB))
        by_cases hiH1 : i.1 ∈ (stripBaseH S₁ Q).edges
        · exact ⟨h2, i.1, Or.inl hiH1, i.2, hi⟩
        · have hB1_br : IsHBridge S₁.graph (stripBaseH S₁ Q) (chordBridge S₁.graph i.1 i.2) :=
            Or.inl ⟨i.1, i.2, hiH1, hi'.symm ▸ (hH_eq ▸ h1'), hi'.symm ▸ (hH_eq ▸ h2'), rfl⟩
          have hB1_st : IsStripBridge S₁ Q XQ YQ (chordBridge S₁.graph i.1 i.2) := by
            obtain ⟨u, ⟨huB, huH⟩, huCore⟩ := hB.2
            refine ⟨hB1_br, ⟨u, ⟨?_, hH_eq ▸ huH⟩, hcore_eq ▸ huCore⟩⟩
            rcases huB with h | h
            · exact Or.inl (hi'.symm ▸ h)
            · exact Or.inr (hi'.symm ▸ h)
          obtain ⟨_, ⟨_, h1_nd⟩, ⟨_, h2_nd⟩⟩ := heNoDel
          refine ⟨h2, i.1, Or.inr ⟨chordBridge S₁.graph i.1 i.2, hB1_st, rfl,
            ⟨i.2, ⟨Or.inl rfl, fun h => h1_nd ⟨hH_eq.symm ▸ (hi ▸ h.1), fun hn => h.2 (hi.symm ▸ (hH'_eq ▸ hn))⟩⟩,
                  ⟨Or.inr rfl, fun h => h2_nd ⟨hH_eq.symm ▸ (hi ▸ h.1), fun hn => h.2 (hi.symm ▸ (hH'_eq ▸ hn))⟩⟩⟩⟩,
            i.2, hi⟩
      · have hB1_st := hcompBr_21 c hc_lt hc_out hB
        have hcb_21 : ∀ v ∈ (compBridge S₂.graph (stripBaseH S₂ Q') c).verts,
            v ∈ (compBridge S₁.graph (stripBaseH S₁ Q) c).verts := fun v hv => by
          rcases hv with hcv | ⟨hvH, j, x, hcx, hjo⟩
          · exact Or.inl (hcomp_21 c v hcv)
          · obtain ⟨j₁, hj₁⟩ := hedge_21 j
            exact Or.inr ⟨hH_eq ▸ hvH, j₁, x, hcomp_21 c x hcx, hj₁.symm ▸ hjo⟩
        obtain ⟨_, ⟨h1_b, h1_nd⟩, ⟨h2_b, h2_nd⟩⟩ := heNoDel
        refine ⟨h2, i.1, Or.inr ⟨compBridge S₁.graph (stripBaseH S₁ Q) c, hB1_st, ?_,
          ⟨i.2, ⟨hi.symm ▸ hcb_21 _ h1_b, fun h => h1_nd ⟨hH_eq.symm ▸ (hi ▸ h.1), fun hn => h.2 (hi.symm ▸ (hH'_eq ▸ hn))⟩⟩,
                ⟨hi.symm ▸ hcb_21 _ h2_b, fun h => h2_nd ⟨hH_eq.symm ▸ (hi ▸ h.1), fun hn => h.2 (hi.symm ▸ (hH'_eq ▸ hn))⟩⟩⟩⟩,
          i.2, hi⟩
        obtain ⟨_, hmem⟩ := heB
        refine ⟨i.2, ?_⟩
        rcases hmem with h | h
        · exact Or.inl (hi.symm ▸ hcomp_21 c _ h)
        · exact Or.inr (hi.symm ▸ hcomp_21 c _ h)
  -- Flatness of `Q'` in `S₂` via `isFlatTransaction_iff_no_properCross`!
  have hQ'Flat : IsFlatTransaction S₂ Q' XQ YQ := by
    rw [isFlatTransaction_iff_no_properCross hS₂ hQ'planar]
    intro ⟨K₁, K₂, hK1, hK2, hKdisj, hK1ne, hK2ne, hK1f, hK1l, hK2f, hK2l, hKcr⟩
    have hliftK : ∀ {K : Path},
        K.IsPathIn (stripSociety S₂ Q' XQ YQ).graph {v | v < (stripSociety S₂ Q' XQ YQ).graph.n}
          {e | e < (stripSociety S₂ Q' XQ YQ).graph.m} ∧
        (∀ v ∈ K.inner, v ∉ (stripSociety S₂ Q' XQ YQ).sites) →
        ∃ K' : Path,
          K'.IsPathIn (stripSociety S₁ Q XQ YQ).graph {v | v < (stripSociety S₁ Q XQ YQ).graph.n}
            {e | e < (stripSociety S₁ Q XQ YQ).graph.m} ∧
          (∀ v ∈ K'.inner, v ∉ (stripSociety S₁ Q XQ YQ).sites) ∧
          K'.verts = K.verts ∧ K'.first = K.first ∧ K'.last = K.last := by
      intro K ⟨hKp, hKin⟩
      have hstep : ∀ k : Fin K.edges.length, ∃ idx : Fin (stripSociety S₁ Q XQ YQ).graph.m,
          (stripSociety S₁ Q XQ YQ).graph.edge idx =
            (stripSociety S₂ Q' XQ YQ).graph.edge ⟨K.edges[k], (hKp.2.2.2.2 k).1⟩ := by
        intro k
        have hlt := (hKp.2.2.2.2 k).1
        have hmem2 : (stripSociety S₂ Q' XQ YQ).graph.edge ⟨K.edges[k], hlt⟩ ∈
            (stripSociety S₂ Q' XQ YQ).graph.edges := List.getElem_mem hlt
        unfold stripSociety at hmem2
        dsimp only at hmem2
        rw [List.mem_filterMap] at hmem2
        rcases hmem2 with ⟨j2, _, hj2⟩
        split_ifs at hj2 with hdec
        have hj2_in : j2.1 ∈ (stripSubgraph S₂ Q' XQ YQ).edges := of_decide_eq_true hdec
        have heq2 : S₂.graph.edge j2 = (stripSociety S₂ Q' XQ YQ).graph.edge ⟨K.edges[k], hlt⟩ :=
          Option.some.inj hj2
        obtain ⟨_, e1, he1_in, h1, heq12⟩ := hstrip_edge_21 j2.1 hj2_in
        have hmem1 : S₁.graph.edge ⟨e1, h1⟩ ∈ (stripSociety S₁ Q XQ YQ).graph.edges := by
          unfold stripSociety; dsimp only; rw [List.mem_filterMap]
          refine ⟨⟨e1, h1⟩, List.mem_finRange _, ?_⟩
          rw [ite_eq_left (decide_eq_true he1_in)]
        rcases List.mem_iff_getElem.mp hmem1 with ⟨idx, hidx, hget⟩
        exact ⟨⟨idx, hidx⟩, hget.trans (heq12.trans heq2)⟩
      let K' : Path := ⟨K.verts, List.ofFn fun k : Fin K.edges.length => (hstep k).choose.1⟩
      refine ⟨K', ⟨hKp.1, hKp.2.1, by simp [K', hKp.2.2.1], hKp.2.2.2.1, fun ⟨k, hk⟩ => ?_⟩,
        hKin, rfl, rfl, rfl⟩
      have hk' : k < K.edges.length := by simpa [K'] using hk
      have hget : K'.edges[k]'hk = (hstep ⟨k, hk'⟩).choose.1 := by simp [K']
      have hlt1 := (hstep ⟨k, hk'⟩).choose.2
      refine ⟨hget ▸ hlt1, hget ▸ hlt1, ?_⟩
      have hge : (stripSociety S₁ Q XQ YQ).graph.edge ⟨K'.edges[k]'hk, hget ▸ hlt1⟩ =
          (stripSociety S₁ Q XQ YQ).graph.edge (hstep ⟨k, hk'⟩).choose := by
        congr 1; exact Fin.ext hget
      change Joins ((stripSociety S₁ Q XQ YQ).graph.edge ⟨K'.edges[k]'hk, hget ▸ hlt1⟩)
        (K.verts.getD k 0) (K.verts.getD (k + 1) 0)
      rw [hge, (hstep ⟨k, hk'⟩).choose_spec]
      exact (hKp.2.2.2.2 ⟨k, hk'⟩).2.2
    obtain ⟨K₁', hK1'p, hK1'in, hK1'v, hK1'f, hK1'l⟩ := hliftK hK1
    obtain ⟨K₂', hK2'p, hK2'in, hK2'v, hK2'f, hK2'l⟩ := hliftK hK2
    exact (isFlatTransaction_iff_no_properCross hS₁ hQ).mp hFlat
      ⟨K₁', K₂', ⟨hK1'p, hK1'in⟩, ⟨hK2'p, hK2'in⟩,
        fun v h1 h2 => hKdisj v (hK1'v ▸ h1) (hK2'v ▸ h2),
        by rw [hK1'f, hK1'l]; exact hK1ne, by rw [hK2'f, hK2'l]; exact hK2ne,
        hK1'f ▸ hK1f, hK1'l ▸ hK1l, hK2'f ▸ hK2f, hK2'l ▸ hK2l,
        by rw [hK1'f, hK1'l, hK2'f, hK2'l]; exact hKcr⟩
  exact ⟨Q', hQ'len, hQ'get_v, hQ'planar, hQ'Iso, hQ'Flat⟩

/-! ## Private helper 3: cycle & society vertex exclusion from `CI_0` -/

private lemma ci0_misses_penultimate_and_sites {S : Society} {R : Rendition} (T : TracedMap S R)
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {p : ℕ} {C : Fin (lemma106L p) → Cycle} (hN : T.IsNest hR C)
    {z : ℕ}
    (hz : z ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨0, by simp [lemma106L]⟩) (hN.avoids_center ⟨0, by simp [lemma106L]⟩))
      (C ⟨0, by simp [lemma106L]⟩)).verts) :
    let r_pen : Fin (lemma106L p) := ⟨p + 17, by simp [lemma106L]⟩
    z ∉ S.sites ∧
    z ∉ (C r_pen).verts ∧
    z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen))).verts := by
  intro r_pen
  have hlt : (⟨0, by simp [lemma106L]⟩ : Fin (lemma106L p)) < r_pen :=
    Fin.mk_lt_mk.mpr (by omega)
  have hpart := (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1
  have hnotC : z ∉ (C r_pen).verts := fun h => Set.disjoint_left.mp hpart hz (Or.inr h)
  have hnotO : z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen))).verts := fun h =>
    Set.disjoint_left.mp hpart hz (Or.inl h)
  obtain ⟨_, _, _, _, _, _, hsites, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r_pen) (hN.avoids_center r_pen)) (hN.separates r_pen)
  exact ⟨fun hs => hnotO (hsites z hs), hnotC, hnotO⟩

/-! ## Private helper 4: arithmetic bounds for Lemma 10.6 -/

private lemma lemma106_order_bound {p n f : ℕ} (hn : 2 ≤ n) (hf : f ≤ 2) :
    let z := f * lemma106B p
    let w' := (z + 1) * n + z
    97 * p ^ 3 * (w' + 40) ≤ lemma106A p * n := by
  intro z w'
  have hz : z ≤ 2 * lemma106B p := Nat.mul_le_mul_right _ hf
  have hw : w' + 40 ≤ (2 * (2 * lemma106B p) + 42) * n := by
    dsimp only [w']
    have h1 : (z + 1) * n ≤ (2 * lemma106B p + 1) * n := Nat.mul_le_mul_right n (by omega)
    have h2 : z + 40 ≤ (2 * lemma106B p + 41) * n := by
      have : (2 * lemma106B p + 41) * 2 ≤ (2 * lemma106B p + 41) * n := Nat.mul_le_mul_left _ hn
      omega
    calc (z + 1) * n + z + 40 = (z + 1) * n + (z + 40) := by omega
      _ ≤ (2 * lemma106B p + 1) * n + (2 * lemma106B p + 41) * n := Nat.add_le_add h1 h2
      _ = (2 * (2 * lemma106B p) + 42) * n := by ring
  calc 97 * p ^ 3 * (w' + 40)
      ≤ 97 * p ^ 3 * ((2 * (2 * lemma106B p) + 42) * n) := Nat.mul_le_mul_left _ hw
    _ = 97 * p ^ 3 * (2 * (2 * lemma106B p) + 42) * n := by ring
    _ ≤ (97 * p ^ 3 * (2 * (2 * lemma106B p) + 42) + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ _)
    _ = lemma106A p * n := rfl

private lemma lemma106_card_bound {p : ℕ} : 2 * lemma106B p ≤ lemma106A p := by
  unfold lemma106A lemma106B
  have h1 : 16 * p ^ 3 ≤ 97 * p ^ 3 * 42 := by
    calc 16 * p ^ 3 ≤ 97 * 42 * p ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = 97 * p ^ 3 * 42 := by ring
  have h2 : 97 * p ^ 3 * 42 ≤ 97 * p ^ 3 * (2 * (2 * (8 * p ^ 3)) + 42) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private structure SubstripBlock (SZ : Society) (Qall : Transaction) (Xall Yall : List ℕ)
    (n start : ℕ) (hstart : start + n ≤ Qall.paths.length) (hn : 2 ≤ n) where
  Q : Transaction
  Xb : List ℕ
  Yb : List ℕ
  hlen : Q.paths.length = n
  hget : ∀ i : Fin n, Q.paths[i.1]'(hlen.symm ▸ i.2) = Qall.paths[start + i.1]'(by have := i.2; omega)
  hXsub : Xb.Sublist Xall
  hYsub : Yb.Sublist Yall
  hplanar : IsPlanarWithSegments SZ Q Xb Yb
  hiso : IsIsolatedTransaction SZ Q Xb Yb
  hflat : IsFlatTransaction SZ Q Xb Yb
  xL : ℕ
  xR : ℕ
  yL : ℕ
  yR : ℕ
  hxL : xL ∈ Xall
  hxR : xR ∈ Xall
  hyL : yL ∈ Yall
  hyR : yR ∈ Yall
  hPL : (Qall.paths[start]'(by omega)).first = xL ∧ (Qall.paths[start]'(by omega)).last = yL ∨
        (Qall.paths[start]'(by omega)).first = yL ∧ (Qall.paths[start]'(by omega)).last = xL
  hPR : (Qall.paths[start + (n - 1)]'(by omega)).first = xR ∧ (Qall.paths[start + (n - 1)]'(by omega)).last = yR ∨
        (Qall.paths[start + (n - 1)]'(by omega)).first = yR ∧ (Qall.paths[start + (n - 1)]'(by omega)).last = xR
  hXb : ∀ v ∈ Xall, v ∈ Xb ↔ Xall.idxOf xL ≤ Xall.idxOf v ∧ Xall.idxOf v ≤ Xall.idxOf xR
  hYb : ∀ v ∈ Yall, v ∈ Yb ↔ Yall.idxOf yR ≤ Yall.idxOf v ∧ Yall.idxOf v ≤ Yall.idxOf yL

/-! ## Public main theorems: Lemma 10.6 (`lemma_10_6_single` and `lemma_10_6_two`) -/

public section

/-- **Lemma 10.6 (`lem:strip-cuts`, single-family case with guard avoidance):**
In a valid `K_p`-minor-free (`p ≥ 5`) society `S` with cylindrical rendition `R`, a nest of
`lemma106L p = p + 19` cycles around `R.center`, an orthogonal planar transaction `P` (with boundary
intervals `X, Y`) of at least `lemma106A p * n` paths (`n ≥ 2`), and any list `guards` of pairwise
vertex-disjoint proper `S`-paths disjoint from `P` with both ends outside `X ∪ Y`, there exist a
deletion set `Z` of at most `lemma106A p` non-society vertices missing the penultimate cycle
`p + 17` and its exterior, and `n` original paths forming an isolated flat strip in
`deleteVertsSociety S Z` whose strip subgraph is completely disjoint from all vertices of `guards`.
-/
theorem lemma_10_6_single {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {p n : ℕ} (hp : 5 ≤ p) (hn : 2 ≤ n)
    {C : Fin (lemma106L p) → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : IsOrthogonalPlanarTransaction T hR arcChoice (by simp [lemma106L]) hN P X Y)
    (horder : lemma106A p * n ≤ P.paths.length)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (guards : List Path)
    (hguards_p : ∀ g ∈ guards,
      g.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      g.first ∈ S.sites ∧ g.last ∈ S.sites ∧ ∀ v ∈ g.inner, v ∉ S.sites)
    (hguards_disj : ∀ i j : Fin guards.length, i ≠ j →
      ∀ v ∈ guards[i].verts, v ∉ guards[j].verts)
    (hguards_miss_P : ∀ g ∈ guards, ∀ q ∈ P.paths,
      Disjoint {v | v ∈ g.verts} {v | v ∈ q.verts})
    (hguards_ends_out : ∀ g ∈ guards,
      g.first ∉ X ∧ g.first ∉ Y ∧ g.last ∉ X ∧ g.last ∉ Y) :
    let r_pen : Fin (lemma106L p) := ⟨p + 17, by simp [lemma106L]⟩
    ∃ (Z : Finset ℕ) (Q : Transaction) (XQ YQ : List ℕ),
      Z.card ≤ lemma106A p ∧
      (∀ z ∈ Z, z ∉ S.sites ∧ z ∉ (C r_pen).verts ∧
        z ∉ (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen))).verts) ∧
      Q.paths.length = n ∧
      (∀ q ∈ Q.paths, ∃ p₀ ∈ P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
      XQ.Sublist X ∧ YQ.Sublist Y ∧
      IsPlanarWithSegments (deleteVertsSociety S Z) Q XQ YQ ∧
      IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ ∧
      IsFlatTransaction (deleteVertsSociety S Z) Q XQ YQ ∧
      (∀ g ∈ guards, ∀ v ∈ g.verts,
        v ∉ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts) := by
  classical
  intro r_pen
  let z := lemma106B p
  let w' := (z + 1) * n + z
  have hw'2 : 2 ≤ w' := by
    have : 2 ≤ 1 * n := by omega
    have : 1 * n ≤ (z + 1) * n := Nat.mul_le_mul_right n (by omega)
    dsimp only [w']; omega
  have hord' : 97 * p ^ 3 * (w' + 40) ≤ P.paths.length := by
    have h1 := lemma106_order_bound (p := p) (f := 1) hn (by omega)
    simp only [one_mul] at h1
    exact le_trans h1 horder
  obtain ⟨Z, Qall, Xall, Yall, hZlt, hZ_CI0, hQall_len, hQall_orig, hXall_sub, hYall_sub,
    hQall_planar, hQall_iso, hQall_flat⟩ :=
    find_flat_transaction T hS hR hCyl arcChoice (by simp [lemma106L]) hN hOT hp hw'2
      (by simp [lemma106L]) hord' hnoKp
  let SZ := deleteVertsSociety S Z
  have hSZ : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hZ_le_z : Z.card ≤ z := le_of_lt hZlt
  have hZ_le_a : Z.card ≤ lemma106A p := le_trans (by omega : Z.card ≤ 2 * lemma106B p) lemma106_card_bound
  -- Partition the first `(z + 1) * n` paths of `Qall` into `z + 1` consecutive disjoint blocks of `n`!
  have hbn_le : ∀ b : Fin (z + 1), b.1 * n + n ≤ Qall.paths.length := fun b => by
    have := b.2
    have h1 : (b.1 + 1) * n ≤ (z + 1) * n := Nat.mul_le_mul_right n (by omega)
    have h2 : b.1 * n + n = (b.1 + 1) * n := by ring
    dsimp only [w'] at hQall_len; omega
  have hblk_ne : ∀ b : Fin (z + 1), Nonempty (SubstripBlock SZ Qall Xall Yall n (b.1 * n) (hbn_le b) hn) := by
    intro b
    let idx : Fin n → Fin Qall.paths.length := fun i => ⟨b.1 * n + i.1, by have := hbn_le b; have := i.2; omega⟩
    have hidx : StrictMono idx := fun i j hij => Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega)
    obtain ⟨Qb, Xb, Yb, h1, h2, h3, h4, h5, h6, h7, _, ⟨xL, xR, yL, yR, hxL, hxR, hyL, hyR, hPL, hPR, hXb, hYb⟩⟩ :=
      extract_substrip hSZ hQall_planar hQall_iso hQall_flat hn idx hidx
    exact ⟨⟨Qb, Xb, Yb, h1, fun i => by simpa only [idx, Fin.getElem_fin] using h2 i,
      h3, h4, h5, h6, h7, xL, xR, yL, yR, hxL, hxR, hyL, hyR,
      by simpa only [idx, Nat.add_zero, Fin.getElem_fin] using hPL,
      by simpa only [idx, Fin.getElem_fin] using hPR, hXb, hYb⟩⟩
  let blk (b : Fin (z + 1)) := Classical.choice (hblk_ne b)
  -- Pairwise disjointness of the `z + 1` strip subgraphs via `disjoint_stripSubgraphs`!
  have hQdisj : Pairwise fun b₁ b₂ =>
      Disjoint (stripSubgraph SZ (blk b₁).Q (blk b₁).Xb (blk b₁).Yb).verts
               (stripSubgraph SZ (blk b₂).Q (blk b₂).Xb (blk b₂).Yb).verts := by
    have hlt_disj : ∀ b₁ b₂ : Fin (z + 1), b₁.1 < b₂.1 →
        Disjoint (stripSubgraph SZ (blk b₁).Q (blk b₁).Xb (blk b₁).Yb).verts
                 (stripSubgraph SZ (blk b₂).Q (blk b₂).Xb (blk b₂).Yb).verts := by
      intro b₁ b₂ hlt
      refine disjoint_stripSubgraphs hSZ (blk b₁).hplanar (blk b₂).hplanar
        (blk b₁).hiso (blk b₂).hiso ?_ ?_
      · intro P₁ hP1 P₂ hP2
        rcases List.mem_iff_getElem.mp hP1 with ⟨i₁, hi1, rfl⟩
        rcases List.mem_iff_getElem.mp hP2 with ⟨i₂, hi2, rfl⟩
        have hlen1 := (blk b₁).hlen; have hlen2 := (blk b₂).hlen
        rw [(blk b₁).hget ⟨i₁, by omega⟩, (blk b₂).hget ⟨i₂, by omega⟩]
        have hne : b₁.1 * n + i₁ ≠ b₂.1 * n + i₂ := by
          have : (b₁.1 + 1) * n ≤ b₂.1 * n := Nat.mul_le_mul_right n (by omega)
          have : b₁.1 * n + n = (b₁.1 + 1) * n := by ring
          omega
        exact Set.disjoint_left.mpr (hQall_planar.1.2.1
          ⟨b₁.1 * n + i₁, by have := hbn_le b₁; omega⟩ ⟨b₂.1 * n + i₂, by have := hbn_le b₂; omega⟩
          (fun h => hne (by simpa using congrArg Fin.val h)))
      · obtain ⟨xs, ys, hxs_len, hys_len, hends, hxs_sub, hys_sub⟩ := hQall_planar.2.2.2.2.2.2
        have hndX : Xall.Nodup := isSegmentList_nodup hSZ.2.1 hQall_planar.2.2.1
        have hndY : Yall.Nodup := isSegmentList_nodup hSZ.2.1 hQall_planar.2.2.2.1
        have hb1_lt : b₁.1 * n + (n - 1) < Qall.paths.length := by have := hbn_le b₁; omega
        have hb2_lt : b₂.1 * n < Qall.paths.length := by have := hbn_le b₂; omega
        have hR1_eq : (blk b₁).xR = xs[b₁.1 * n + (n - 1)]'(by omega) ∧ (blk b₁).yR = ys[b₁.1 * n + (n - 1)]'(by omega) := by
          have he := hends ⟨b₁.1 * n + (n - 1), hb1_lt⟩
          simp only [Fin.getElem_fin] at he
          have hdisjXY := hQall_planar.2.2.2.2.1
          have hxm : xs[b₁.1 * n + (n - 1)]'(hxs_len ▸ hb1_lt) ∈ Xall := hxs_sub.subset (List.getElem_mem _)
          have hym : ys[b₁.1 * n + (n - 1)]'(hys_len ▸ hb1_lt) ∈ Yall := hys_sub.subset (List.mem_reverse.mpr (List.getElem_mem _))
          rcases (blk b₁).hPR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · exact ⟨h1.symm.trans g1, h2.symm.trans g2⟩
          · exact (Set.disjoint_left.mp hdisjXY (blk b₁).hxR ((h1.symm.trans g1) ▸ hym)).elim
          · exact (Set.disjoint_left.mp hdisjXY hxm ((g1.symm.trans h1) ▸ (blk b₁).hyR)).elim
          · exact ⟨h2.symm.trans g2, h1.symm.trans g1⟩
        have hL2_eq : (blk b₂).xL = xs[b₂.1 * n]'(by omega) ∧ (blk b₂).yL = ys[b₂.1 * n]'(by omega) := by
          have he := hends ⟨b₂.1 * n, hb2_lt⟩
          simp only [Fin.getElem_fin] at he
          have hdisjXY := hQall_planar.2.2.2.2.1
          have hxm : xs[b₂.1 * n]'(hxs_len ▸ hb2_lt) ∈ Xall := hxs_sub.subset (List.getElem_mem _)
          have hym : ys[b₂.1 * n]'(hys_len ▸ hb2_lt) ∈ Yall := hys_sub.subset (List.mem_reverse.mpr (List.getElem_mem _))
          rcases (blk b₂).hPL with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · exact ⟨h1.symm.trans g1, h2.symm.trans g2⟩
          · exact (Set.disjoint_left.mp hdisjXY (blk b₂).hxL ((h1.symm.trans g1) ▸ hym)).elim
          · exact (Set.disjoint_left.mp hdisjXY hxm ((g1.symm.trans h1) ▸ (blk b₂).hyL)).elim
          · exact ⟨h2.symm.trans g2, h1.symm.trans g1⟩
        have hidx_lt : b₁.1 * n + (n - 1) < b₂.1 * n := by
          have : (b₁.1 + 1) * n ≤ b₂.1 * n := Nat.mul_le_mul_right n (by omega)
          have : b₁.1 * n + n = (b₁.1 + 1) * n := by ring
          omega
        have hx_sep : Xall.idxOf (blk b₁).xR < Xall.idxOf (blk b₂).xL := by
          rw [hR1_eq.1, hL2_eq.1]
          exact sublist_idxOf_lt hxs_sub hndX (i := b₁.1 * n + (n - 1)) (j := b₂.1 * n) (by omega) (by omega) hidx_lt
        have hy_sep : Yall.idxOf (blk b₂).yL < Yall.idxOf (blk b₁).yR := by
          rw [hR1_eq.2, hL2_eq.2]
          have hrev := sublist_idxOf_lt hys_sub hndY
            (i := ys.length - 1 - b₂.1 * n) (j := ys.length - 1 - (b₁.1 * n + (n - 1)))
            (by rw [List.length_reverse]; omega) (by rw [List.length_reverse]; omega) (by omega)
          rw [List.getElem_reverse, List.getElem_reverse] at hrev
          have h1 : ys.length - 1 - (ys.length - 1 - b₂.1 * n) = b₂.1 * n := by omega
          have h2 : ys.length - 1 - (ys.length - 1 - (b₁.1 * n + (n - 1))) = b₁.1 * n + (n - 1) := by omega
          simpa only [h1, h2] using hrev
        rw [Set.disjoint_left]
        intro v hv1 hv2
        rcases hv1 with hvX1 | hvY1 <;> rcases hv2 with hvX2 | hvY2
        · have hvX : v ∈ Xall := (blk b₁).hXsub.subset hvX1
          have h1 := (((blk b₁).hXb v hvX).mp hvX1).2
          have h2 := (((blk b₂).hXb v hvX).mp hvX2).1; omega
        · exact Set.disjoint_left.mp hQall_planar.2.2.2.2.1
            ((blk b₁).hXsub.subset hvX1) ((blk b₂).hYsub.subset hvY2)
        · exact Set.disjoint_left.mp hQall_planar.2.2.2.2.1
            ((blk b₂).hXsub.subset hvX2) ((blk b₁).hYsub.subset hvY1)
        · have hvY : v ∈ Yall := (blk b₁).hYsub.subset hvY1
          have h1 := (((blk b₁).hYb v hvY).mp hvY1).1
          have h2 := (((blk b₂).hYb v hvY).mp hvY2).2; omega
    intro b₁ b₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_disj b₁ b₂ hlt
    · exact (hlt_disj b₂ b₁ hgt).symm
  -- Apply `guard_avoidance_pigeonhole` to pick a block avoiding all guards!
  obtain ⟨b, hb_miss⟩ := guard_avoidance_pigeonhole hS hZ_le_z
    (fun b => (blk b).Q) (fun b => (blk b).Xb) (fun b => (blk b).Yb)
    (fun b => (blk b).hplanar) (fun b => (blk b).hiso) hQdisj
    guards hguards_p hguards_disj
    (fun g hg b q hq => by
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      have hlen := (blk b).hlen
      have hq_mem : (blk b).Q.paths[i]'hi ∈ Qall.paths := by
        rw [(blk b).hget ⟨i, by omega⟩]
        exact List.getElem_mem _
      obtain ⟨p₀, hp₀, hveq⟩ := hQall_orig _ hq_mem
      rw [Set.disjoint_left]
      intro v hvg hvq
      have hvp0 : v ∈ p₀.verts := by
        rcases hveq with h | h
        · exact h ▸ hvq
        · exact List.mem_reverse.mp (h ▸ hvq)
      exact Set.disjoint_left.mp (hguards_miss_P g hg p₀ hp₀) hvg hvp0)
    (fun g hg b => by
      have hout := hguards_ends_out g hg
      have hXsub : (blk b).Xb ⊆ X := ((blk b).hXsub.trans hXall_sub).subset
      have hYsub : (blk b).Yb ⊆ Y := ((blk b).hYsub.trans hYall_sub).subset
      exact ⟨fun h => hout.1 (hXsub h), fun h => hout.2.1 (hYsub h),
             fun h => hout.2.2.1 (hXsub h), fun h => hout.2.2.2 (hYsub h)⟩)
  refine ⟨Z, (blk b).Q, (blk b).Xb, (blk b).Yb, hZ_le_a, fun z hz => ci0_misses_penultimate_and_sites T hCyl arcChoice hN (hZ_CI0 z hz),
    (blk b).hlen, fun q hq => ?_,
    (blk b).hXsub.trans hXall_sub, (blk b).hYsub.trans hYall_sub,
    (blk b).hplanar, (blk b).hiso, (blk b).hflat, hb_miss⟩
  rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
  have hlen := (blk b).hlen
  rw [(blk b).hget ⟨i, by omega⟩]
  exact hQall_orig _ (List.getElem_mem _)

/-- **Lemma 10.6 (`lem:strip-cuts`, two-family case):**
In a valid `K_p`-minor-free (`p ≥ 5`) society `S` with cylindrical rendition `R`, a nest of
`lemma106L p = p + 19` cycles around `R.center`, and two pairwise vertex-disjoint orthogonal planar
transactions `P₁, P₂` on disjoint boundary pairs `(X₁, Y₁)` and `(X₂, Y₂)`, each of at least
`lemma106A p * n` paths (`n ≥ 2`), there exist a pooled deletion set `Z` of at most `lemma106A p`
non-society vertices missing the penultimate cycle `p + 17` and its exterior, and `n` original paths
in each family forming isolated flat strips in `deleteVertsSociety S Z` whose strip subgraphs are
pairwise vertex-disjoint. -/
theorem lemma_10_6_two {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {p n : ℕ} (hp : 5 ≤ p) (hn : 2 ≤ n)
    {C : Fin (lemma106L p) → Cycle} (hN : T.IsNest hR C)
    {P₁ P₂ : Transaction} {X₁ Y₁ X₂ Y₂ : List ℕ}
    (hOT₁ : IsOrthogonalPlanarTransaction T hR arcChoice (by simp [lemma106L]) hN P₁ X₁ Y₁)
    (hOT₂ : IsOrthogonalPlanarTransaction T hR arcChoice (by simp [lemma106L]) hN P₂ X₂ Y₂)
    (horder₁ : lemma106A p * n ≤ P₁.paths.length)
    (horder₂ : lemma106A p * n ≤ P₂.paths.length)
    (hP_disj : ∀ q₁ ∈ P₁.paths, ∀ q₂ ∈ P₂.paths, Disjoint {v | v ∈ q₁.verts} {v | v ∈ q₂.verts})
    (hbanks_disj : Disjoint {v | v ∈ X₁ ∨ v ∈ Y₁} {v | v ∈ X₂ ∨ v ∈ Y₂})
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    let r_pen : Fin (lemma106L p) := ⟨p + 17, by simp [lemma106L]⟩
    ∃ (Z : Finset ℕ) (Q₁ : Transaction) (XQ₁ YQ₁ : List ℕ)
      (Q₂ : Transaction) (XQ₂ YQ₂ : List ℕ),
      Z.card ≤ lemma106A p ∧
      (∀ z ∈ Z, z ∉ S.sites ∧ z ∉ (C r_pen).verts ∧
        z ∉ (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen))).verts) ∧
      Q₁.paths.length = n ∧ Q₂.paths.length = n ∧
      (∀ q ∈ Q₁.paths, ∃ p₀ ∈ P₁.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
      (∀ q ∈ Q₂.paths, ∃ p₀ ∈ P₂.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
      XQ₁.Sublist X₁ ∧ YQ₁.Sublist Y₁ ∧ XQ₂.Sublist X₂ ∧ YQ₂.Sublist Y₂ ∧
      IsPlanarWithSegments (deleteVertsSociety S Z) Q₁ XQ₁ YQ₁ ∧
      IsIsolatedTransaction (deleteVertsSociety S Z) Q₁ XQ₁ YQ₁ ∧
      IsFlatTransaction (deleteVertsSociety S Z) Q₁ XQ₁ YQ₁ ∧
      IsPlanarWithSegments (deleteVertsSociety S Z) Q₂ XQ₂ YQ₂ ∧
      IsIsolatedTransaction (deleteVertsSociety S Z) Q₂ XQ₂ YQ₂ ∧
      IsFlatTransaction (deleteVertsSociety S Z) Q₂ XQ₂ YQ₂ ∧
      Disjoint (stripSubgraph (deleteVertsSociety S Z) Q₁ XQ₁ YQ₁).verts
               (stripSubgraph (deleteVertsSociety S Z) Q₂ XQ₂ YQ₂).verts := by
  classical
  intro r_pen
  let z := 2 * lemma106B p
  let w' := (z + 1) * n + z
  have hw'2 : 2 ≤ w' := by
    have : 2 ≤ 1 * n := by omega
    have : 1 * n ≤ (z + 1) * n := Nat.mul_le_mul_right n (by omega)
    dsimp only [w']; omega
  have hord1' : 97 * p ^ 3 * (w' + 40) ≤ P₁.paths.length :=
    le_trans (lemma106_order_bound (p := p) (f := 2) hn le_rfl) horder₁
  have hord2' : 97 * p ^ 3 * (w' + 40) ≤ P₂.paths.length :=
    le_trans (lemma106_order_bound (p := p) (f := 2) hn le_rfl) horder₂
  obtain ⟨Z₁, Q1a, X1a, Y1a, hZ1lt, hZ1_CI0, hQ1a_len, hQ1a_orig, hX1a_sub, hY1a_sub,
    hQ1a_planar, hQ1a_iso, hQ1a_flat⟩ :=
    find_flat_transaction T hS hR hCyl arcChoice (by simp [lemma106L]) hN hOT₁ hp hw'2
      (by simp [lemma106L]) hord1' hnoKp
  obtain ⟨Z₂, Q2a, X2a, Y2a, hZ2lt, hZ2_CI0, hQ2a_len, hQ2a_orig, hX2a_sub, hY2a_sub,
    hQ2a_planar, hQ2a_iso, hQ2a_flat⟩ :=
    find_flat_transaction T hS hR hCyl arcChoice (by simp [lemma106L]) hN hOT₂ hp hw'2
      (by simp [lemma106L]) hord2' hnoKp
  let Z : Finset ℕ := Z₁ ∪ Z₂
  have hZ_le_z : Z.card ≤ z := by
    have h1 : Z.card ≤ Z₁.card + Z₂.card := Finset.card_union_le Z₁ Z₂
    dsimp only [z, lemma106B]; omega
  have hZ_le_a : Z.card ≤ lemma106A p := le_trans hZ_le_z lemma106_card_bound
  have hZ_CI0 : ∀ v ∈ Z, v ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨0, by simp [lemma106L]⟩) (hN.avoids_center ⟨0, by simp [lemma106L]⟩))
      (C ⟨0, by simp [lemma106L]⟩)).verts := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact hZ1_CI0 v h
    · exact hZ2_CI0 v h
  -- Helper: from `Qall` (`w' = (z + 1) * n + z` pairwise disjoint paths in `deleteVertsSociety S Zk`),
  -- pick `n` surviving paths avoiding `Z` (`|Z| ≤ z`), extract their isolated flat substrip in `SZk`,
  -- and lift it to `SZ := deleteVertsSociety S Z`!
  have hpick_family : ∀ (Zk : Finset ℕ) (hZk_sub : Zk ⊆ Z)
      (P : Transaction) (X Y : List ℕ)
      (Qall : Transaction) (Xall Yall : List ℕ),
      Qall.paths.length = w' →
      (∀ q ∈ Qall.paths, ∃ p₀ ∈ P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) →
      Xall.Sublist X → Yall.Sublist Y →
      IsPlanarWithSegments (deleteVertsSociety S Zk) Qall Xall Yall →
      IsIsolatedTransaction (deleteVertsSociety S Zk) Qall Xall Yall →
      IsFlatTransaction (deleteVertsSociety S Zk) Qall Xall Yall →
      ∃ (Q : Transaction) (XQ YQ : List ℕ),
        Q.paths.length = n ∧
        (∀ q ∈ Q.paths, ∃ p₀ ∈ P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
        XQ.Sublist X ∧ YQ.Sublist Y ∧
        IsPlanarWithSegments (deleteVertsSociety S Z) Q XQ YQ ∧
        IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ ∧
        IsFlatTransaction (deleteVertsSociety S Z) Q XQ YQ := by
    intro Zk hZk_sub P X Y Qall Xall Yall hQlen hQorig hXsub hYsub hQpl hQiso hQfl
    let hit : Finset (Fin Qall.paths.length) :=
      Finset.univ.filter fun i => ∃ v ∈ Qall.paths[i].verts, v ∈ Z
    have hhit_card : hit.card ≤ Z.card := by
      have hex : ∀ i ∈ hit, ∃ v ∈ Z, v ∈ Qall.paths[i].verts := fun i hi => by
        simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨v, hv1, hv2⟩ := hi; exact ⟨v, hv2, hv1⟩
      let f : Fin Qall.paths.length → ℕ := fun i =>
        if h : i ∈ hit then (hex i h).choose else 0
      refine Finset.card_le_card_of_injOn f (fun i hi => by
        have hi' : i ∈ hit := Finset.mem_coe.mp hi
        dsimp only [f]; rw [dite_eq_left hi']; exact (hex i hi').choose_spec.1) ?_
      intro i hi j hj heq
      have hi' : i ∈ hit := Finset.mem_coe.mp hi
      have hj' : j ∈ hit := Finset.mem_coe.mp hj
      dsimp only [f] at heq; rw [dite_eq_left hi', dite_eq_left hj'] at heq
      by_contra hne
      exact hQpl.1.2.1 i j hne _ (hex i hi').choose_spec.2 (heq ▸ (hex j hj').choose_spec.2)
    let surv : Finset (Fin Qall.paths.length) := Finset.univ \ hit
    have hsurv_card : n ≤ surv.card := by
      have h1 : surv.card = Qall.paths.length - hit.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have h2 : n ≤ (z + 1) * n := by
        calc n = 1 * n := (one_mul n).symm
          _ ≤ (z + 1) * n := Nat.mul_le_mul_right n (by omega)
      dsimp only [w'] at hQlen; omega
    let emb : Fin surv.card ↪o Fin Qall.paths.length := surv.orderEmbOfFin rfl
    let idx : Fin n → Fin Qall.paths.length := fun i => emb ⟨i.1, by have := i.2; omega⟩
    have hidx_mono : StrictMono idx := fun a b hab => emb.strictMono (Fin.mk_lt_mk.mpr hab)
    obtain ⟨Qsub, XQ, YQ, hQsub_len, hQsub_get, hXQ_sub, hYQ_sub, hQsub_pl, hQsub_iso, hQsub_fl, _, _⟩ :=
      extract_substrip (deleteVertsSociety_isValid hS Zk) hQpl hQiso hQfl hn idx hidx_mono
    have hQsub_noZ : ∀ q ∈ Qsub.paths, ∀ v ∈ q.verts, v ∉ Z := by
      intro q hq v hvq hvZ
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      rw [hQsub_get ⟨i, by omega⟩] at hvq
      have hmem_surv : idx ⟨i, by omega⟩ ∈ surv := Finset.orderEmbOfFin_mem surv rfl ⟨i, by omega⟩
      have hnot_hit : idx ⟨i, by omega⟩ ∉ hit := (Finset.mem_sdiff.mp hmem_surv).2
      apply hnot_hit; simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hvq, hvZ⟩
    obtain ⟨Q', hQ'len, hQ'v, hQ'pl, hQ'iso, hQ'fl⟩ :=
      deleteVerts_preserves_flat_and_isolated hS hZk_sub hQsub_pl hQsub_iso hQsub_fl hQsub_noZ
    refine ⟨Q', XQ, YQ, hQ'len.trans hQsub_len, fun q hq => ?_,
      hXQ_sub.trans hXsub, hYQ_sub.trans hYsub, hQ'pl, hQ'iso, hQ'fl⟩
    rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
    have hvi : (Q'.paths[i]'hi).verts = (Qsub.paths[i]'(by omega)).verts := hQ'v ⟨i, by omega⟩
    have hsub_mem : Qsub.paths[i]'(by omega) ∈ Qall.paths := by
      rw [hQsub_get ⟨i, by omega⟩]; exact List.getElem_mem _
    obtain ⟨p₀, hp₀, hveq⟩ := hQorig _ hsub_mem
    exact ⟨p₀, hp₀, hveq.elim (fun h => Or.inl (hvi.trans h)) (fun h => Or.inr (hvi.trans h))⟩
  obtain ⟨Q₁, XQ₁, YQ₁, hQ1_len, hQ1_orig, hXQ1_sub, hYQ1_sub, hQ1_pl, hQ1_iso, hQ1_fl⟩ :=
    hpick_family Z₁ Finset.subset_union_left P₁ X₁ Y₁ Q1a X1a Y1a
      hQ1a_len hQ1a_orig hX1a_sub hY1a_sub hQ1a_planar hQ1a_iso hQ1a_flat
  obtain ⟨Q₂, XQ₂, YQ₂, hQ2_len, hQ2_orig, hXQ2_sub, hYQ2_sub, hQ2_pl, hQ2_iso, hQ2_fl⟩ :=
    hpick_family Z₂ Finset.subset_union_right P₂ X₂ Y₂ Q2a X2a Y2a
      hQ2a_len hQ2a_orig hX2a_sub hY2a_sub hQ2a_planar hQ2a_iso hQ2a_flat
  have hstrips_disj : Disjoint (stripSubgraph (deleteVertsSociety S Z) Q₁ XQ₁ YQ₁).verts
      (stripSubgraph (deleteVertsSociety S Z) Q₂ XQ₂ YQ₂).verts := by
    refine disjoint_stripSubgraphs (deleteVertsSociety_isValid hS Z) hQ1_pl hQ2_pl hQ1_iso hQ2_iso ?_ ?_
    · intro q₁ hq1 q₂ hq2
      obtain ⟨p₁, hp1, hv1⟩ := hQ1_orig q₁ hq1
      obtain ⟨p₂, hp2, hv2⟩ := hQ2_orig q₂ hq2
      rw [Set.disjoint_left]; intro v h1 h2
      have h1' : v ∈ p₁.verts := hv1.elim (fun h => h ▸ h1) (fun h => List.mem_reverse.mp (h ▸ h1))
      have h2' : v ∈ p₂.verts := hv2.elim (fun h => h ▸ h2) (fun h => List.mem_reverse.mp (h ▸ h2))
      exact Set.disjoint_left.mp (hP_disj p₁ hp1 p₂ hp2) h1' h2'
    · rw [Set.disjoint_left]; intro v h1 h2
      exact Set.disjoint_left.mp hbanks_disj
        (h1.elim (fun h => Or.inl (hXQ1_sub.subset h)) (fun h => Or.inr (hYQ1_sub.subset h)))
        (h2.elim (fun h => Or.inl (hXQ2_sub.subset h)) (fun h => Or.inr (hYQ2_sub.subset h)))
  exact ⟨Z, Q₁, XQ₁, YQ₁, Q₂, XQ₂, YQ₂, hZ_le_a,
    fun z hz => ci0_misses_penultimate_and_sites T hCyl arcChoice hN (hZ_CI0 z hz),
    hQ1_len, hQ2_len, hQ1_orig, hQ2_orig, hXQ1_sub, hYQ1_sub, hXQ2_sub, hYQ2_sub,
    hQ1_pl, hQ1_iso, hQ1_fl, hQ2_pl, hQ2_iso, hQ2_fl, hstrips_disj⟩

end

end Wall

end MinorDecomp
