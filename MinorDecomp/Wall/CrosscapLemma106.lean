module

public import MinorDecomp.Nest.Lemma107LetterHyp
import MinorDecomp.Wall.CrosscapFlatTransaction
import MinorDecomp.Wall.CrosscapSubstrip
import MinorDecomp.Wall.CrosscapStrip
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.6 (`lem:strip-cuts`, "Disjoint rural strips") for one crosscap family

This file formalizes **Lemma 10.6** (`\label{lem:strip-cuts}`, Section 10)
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026) for one crosscap path family, discharging
`Wall.Lemma106CrosscapStatement` from `MinorDecomp/Nest/Lemma107LetterHyp.lean`:

* `lemma_10_6_single_crosscap`: for one orthogonal crosscap path family `P` of at least
  `lemma106A p * n` paths (`p ≥ 5`, `n ≥ 2`) on `lemma106L p = p + 19` cycles in a
  `K_p`-minor-free cylinder, and any family `guards` of pairwise vertex-disjoint proper society
  paths disjoint from `P` with both ends outside `X ∪ Y`, finds a deletion set `Z` of at most
  `lemma106A p` non-society vertices missing the penultimate cycle `p + 17` and its exterior,
  together with `n` original paths `Q` (with boundary intervals `XQ ⊆ X`, `YQ ⊆ Y`) forming an
  isolated crosscap strip in `deleteVertsSociety S Z` that is flat on `XQ ++ YQ.reverse` and
  completely disjoint from all vertices of `guards`.
-/

namespace MinorDecomp

namespace Wall

/-! ## Private helper 1: extracting an isolated flat crosscap substrip from a monotone index selection -/

private lemma extract_substrip_cc {S : Society} (hS : S.IsValid)
    {T : Transaction} {X Y : List ℕ}
    (hT : IsCrosscapWithSegments S T X Y)
    (hIso : IsIsolatedTransaction S T X Y)
    (hFlat : IsFlatTransaction S T X Y.reverse)
    {m : ℕ} (hm : 2 ≤ m)
    (idx : Fin m → Fin T.paths.length) (hidx : StrictMono idx) :
    ∃ (Q : Transaction) (XQ YQ : List ℕ) (hQlen : Q.paths.length = m),
      (∀ i : Fin m, Q.paths[i.1]'(hQlen.symm ▸ i.2) = T.paths[idx i]) ∧
      XQ.Sublist X ∧ YQ.Sublist Y ∧
      IsCrosscapWithSegments S Q XQ YQ ∧
      IsIsolatedTransaction S Q XQ YQ ∧
      IsFlatTransaction S Q XQ YQ.reverse ∧
      (stripSubgraph S Q XQ YQ).verts ⊆ (stripSubgraph S T X Y).verts ∧
      (∃ xL xR yL yR : ℕ,
        xL ∈ X ∧ xR ∈ X ∧ yL ∈ Y ∧ yR ∈ Y ∧
        ((T.paths[idx ⟨0, by omega⟩]).first = xL ∧ (T.paths[idx ⟨0, by omega⟩]).last = yL ∨
         (T.paths[idx ⟨0, by omega⟩]).first = yL ∧ (T.paths[idx ⟨0, by omega⟩]).last = xL) ∧
        ((T.paths[idx ⟨m - 1, by omega⟩]).first = xR ∧ (T.paths[idx ⟨m - 1, by omega⟩]).last = yR ∨
         (T.paths[idx ⟨m - 1, by omega⟩]).first = yR ∧ (T.paths[idx ⟨m - 1, by omega⟩]).last = xR) ∧
        (∀ v ∈ X, v ∈ XQ ↔ X.idxOf xL ≤ X.idxOf v ∧ X.idxOf v ≤ X.idxOf xR) ∧
        (∀ v ∈ Y, v ∈ YQ ↔ Y.idxOf yL ≤ Y.idxOf v ∧ Y.idxOf v ≤ Y.idxOf yR)) := by
  have hndX : X.Nodup := isSegmentList_nodup hS.2.1 hT.2.2.1
  have hndY : Y.Nodup := isSegmentList_nodup hS.2.1 hT.2.2.2.1
  obtain ⟨xs, ys, hxs_len, hys_len, hends, hxs_sub, hys_sub⟩ := hT.2.2.2.2.2.2
  have hxs_mem : ∀ j : Fin T.paths.length, xs[j.1]'(by omega) ∈ X := fun j =>
    hxs_sub.subset (List.getElem_mem _)
  have hys_mem : ∀ j : Fin T.paths.length, ys[j.1]'(by omega) ∈ Y := fun j =>
    hys_sub.subset (List.getElem_mem _)
  have hxs_mono : ∀ {a b : Fin T.paths.length}, a < b →
      X.idxOf (xs[a.1]'(by omega)) < X.idxOf (xs[b.1]'(by omega)) := fun {a b} hab =>
    sublist_idxOf_lt hxs_sub hndX (i := a.1) (j := b.1) (by omega) (by omega) hab
  have hys_mono : ∀ {a b : Fin T.paths.length}, a < b →
      Y.idxOf (ys[a.1]'(by omega)) < Y.idxOf (ys[b.1]'(by omega)) := fun {a b} hab =>
    sublist_idxOf_lt hys_sub hndY (i := a.1) (j := b.1) (by omega) (by omega) hab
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
  have hyLR : Y.idxOf yL < Y.idxOf yR := hys_mono hi0m
  let Q : Transaction := ⟨List.ofFn fun i : Fin m => T.paths[idx i]⟩
  let XQ : List ℕ := subSlice X (X.idxOf xL) (X.idxOf xR)
  let YQ : List ℕ := subSlice Y (Y.idxOf yL) (Y.idxOf yR)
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
      have hidx_k : X.idxOf (X[k]'hklt) = k :=
        (hndX.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hklt)))
      rw [hidx_k]; exact ⟨hk1, hk2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨X.idxOf v, h1, h2, List.idxOf_lt_length_iff.mpr hv, List.getElem_idxOf _⟩
  have hYQ_iff : ∀ v ∈ Y, v ∈ YQ ↔ Y.idxOf yL ≤ Y.idxOf v ∧ Y.idxOf v ≤ Y.idxOf yR := by
    intro v hv
    rw [mem_subSlice_iff (le_of_lt hyLR) (List.idxOf_lt_length_iff.mpr hyR)]
    constructor
    · rintro ⟨k, hk1, hk2, hklt, rfl⟩
      have hidx_k : Y.idxOf (Y[k]'hklt) = k :=
        (hndY.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hklt)))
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
  have hQ_cc : IsCrosscapWithSegments S Q XQ YQ := by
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
      have hmemXQ : ∀ i : Fin m, xs[(idx i).1]'(by omega) ∈ XQ := fun i => by
        rw [hXQ_iff _ (hxs_mem (idx i))]
        refine ⟨?_, ?_⟩
        · by_cases h0 : i.1 = 0
          · have : idx i = i0 := congrArg idx (Fin.ext h0); simp only [this]; exact le_rfl
          · exact le_of_lt (hxs_mono (hidx (Fin.mk_lt_mk.mpr (by omega))))
        · by_cases hm1 : i.1 = m - 1
          · have : idx i = im := congrArg idx (Fin.ext hm1); simp only [this]; exact le_rfl
          · exact le_of_lt (hxs_mono (hidx (Fin.mk_lt_mk.mpr (by have := i.2; omega))))
      refine hsub_of_mono hndXQ (fun i : Fin m => xs[(idx i).1]'(by omega)) hmemXQ (fun {a b} hab => ?_)
      have hltX : X.idxOf (xs[(idx a).1]'(by omega)) < X.idxOf (xs[(idx b).1]'(by omega)) :=
        hxs_mono (hidx hab)
      have hma := hmemXQ a
      have hmb := hmemXQ b
      by_contra hge
      have hne : XQ.idxOf (xs[(idx a).1]'(by omega)) ≠ XQ.idxOf (xs[(idx b).1]'(by omega)) := fun heq => by
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hma)
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmb)
        have hv : xs[(idx a).1]'(by omega) = xs[(idx b).1]'(by omega) :=
          g1.symm.trans ((by congr 1 : _ = _).trans g2)
        rw [hv] at hltX; omega
      have hlt_rev : XQ.idxOf (xs[(idx b).1]'(by omega)) < XQ.idxOf (xs[(idx a).1]'(by omega)) := by omega
      have hrev := sublist_idxOf_lt hXQ_sub hndX (List.idxOf_lt_length_iff.mpr hmb) (List.idxOf_lt_length_iff.mpr hma) hlt_rev
      rw [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmb), List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hma)] at hrev
      omega
    · have hndYQ : YQ.Nodup := hYQ_sub.nodup hndY
      have hmemYQ : ∀ i : Fin m, ys[(idx i).1]'(by omega) ∈ YQ := fun i => by
        rw [hYQ_iff _ (hys_mem (idx i))]
        refine ⟨?_, ?_⟩
        · by_cases h0 : i.1 = 0
          · have : idx i = i0 := congrArg idx (Fin.ext h0); simp only [this]; exact le_rfl
          · exact le_of_lt (hys_mono (hidx (Fin.mk_lt_mk.mpr (by omega))))
        · by_cases hm1 : i.1 = m - 1
          · have : idx i = im := congrArg idx (Fin.ext hm1); simp only [this]; exact le_rfl
          · exact le_of_lt (hys_mono (hidx (Fin.mk_lt_mk.mpr (by have := i.2; omega))))
      refine hsub_of_mono hndYQ (fun i : Fin m => ys[(idx i).1]'(by omega)) hmemYQ (fun {a b} hab => ?_)
      have hltY : Y.idxOf (ys[(idx a).1]'(by omega)) < Y.idxOf (ys[(idx b).1]'(by omega)) :=
        hys_mono (hidx hab)
      have hma := hmemYQ a
      have hmb := hmemYQ b
      by_contra hge
      have hne : YQ.idxOf (ys[(idx a).1]'(by omega)) ≠ YQ.idxOf (ys[(idx b).1]'(by omega)) := fun heq => by
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hma)
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmb)
        have hv : ys[(idx a).1]'(by omega) = ys[(idx b).1]'(by omega) :=
          g1.symm.trans ((by congr 1 : _ = _).trans g2)
        rw [hv] at hltY; omega
      have hlt_rev : YQ.idxOf (ys[(idx b).1]'(by omega)) < YQ.idxOf (ys[(idx a).1]'(by omega)) := by omega
      have hrev := sublist_idxOf_lt hYQ_sub hndY (List.idxOf_lt_length_iff.mpr hmb) (List.idxOf_lt_length_iff.mpr hma) hlt_rev
      rw [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmb), List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hma)] at hrev
      omega
  have hPL_ends : (Q.paths[0]'(by omega)).first = xL ∧ (Q.paths[0]'(by omega)).last = yL ∨
      (Q.paths[0]'(by omega)).first = yL ∧ (Q.paths[0]'(by omega)).last = xL := by
    rw [hQget ⟨0, by omega⟩]; exact hends i0
  have hPR_ends : (Q.paths[Q.paths.length - 1]'(by omega)).first = xR ∧
        (Q.paths[Q.paths.length - 1]'(by omega)).last = yR ∨
      (Q.paths[Q.paths.length - 1]'(by omega)).first = yR ∧
        (Q.paths[Q.paths.length - 1]'(by omega)).last = xR := by
    have h1 : Q.paths[Q.paths.length - 1]'(by omega) = Q.paths[m - 1]'(by omega) := by congr 1; omega
    rw [h1, hQget ⟨m - 1, by omega⟩]; exact hends im
  obtain ⟨hQIso, hQFlat, hQsubV, _⟩ := substrip_isolated_and_flat_cc hS hT hIso hFlat hQ_cc (by omega)
    (fun i : Fin Q.paths.length => idx ⟨i.1, hQlen ▸ i.2⟩)
    (fun i j hij => hidx (Fin.mk_lt_mk.mpr hij))
    (fun i => by simpa only [Fin.getElem_fin] using hQget ⟨i.1, hQlen ▸ i.2⟩)
    hXQ_sub hYQ_sub xL xR yL yR hPL_ends hPR_ends hxL hxR hyL hyR hxLR hyLR hXQ_iff hYQ_iff
  exact ⟨Q, XQ, YQ, hQlen, hQget, hXQ_sub, hYQ_sub, hQ_cc, hQIso, hQFlat, hQsubV,
    xL, xR, yL, yR, hxL, hxR, hyL, hyR, hends i0, hends im, hXQ_iff, hYQ_iff⟩

/-! ## Private helper 2: cycle & society vertex exclusion from `CI_0` and arithmetic bounds -/

private lemma cc_ci0_misses_penultimate_and_sites {S : Society} {R : Rendition} (T : TracedMap S R)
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

private lemma cc_lemma106_order_bound {p n : ℕ} (hn : 2 ≤ n) :
    let z := lemma106B p
    let w' := (z + 1) * n + z
    97 * p ^ 3 * (w' + 40) ≤ lemma106A p * n := by
  intro z w'
  have hz : z ≤ 2 * lemma106B p := by dsimp only [z]; omega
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

private lemma cc_lemma106_card_bound {p : ℕ} : lemma106B p ≤ lemma106A p := by
  unfold lemma106A lemma106B
  have h1 : 8 * p ^ 3 ≤ 97 * p ^ 3 * 42 := by
    calc 8 * p ^ 3 ≤ 97 * 42 * p ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = 97 * p ^ 3 * 42 := by ring
  have h2 : 97 * p ^ 3 * 42 ≤ 97 * p ^ 3 * (2 * (2 * (8 * p ^ 3)) + 42) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private structure CcSubstripBlock (SZ : Society) (Qall : Transaction) (Xall Yall : List ℕ)
    (n start : ℕ) (hstart : start + n ≤ Qall.paths.length) (hn : 2 ≤ n) where
  Q : Transaction
  Xb : List ℕ
  Yb : List ℕ
  hlen : Q.paths.length = n
  hget : ∀ i : Fin n, Q.paths[i.1]'(hlen.symm ▸ i.2) = Qall.paths[start + i.1]'(by have := i.2; omega)
  hXsub : Xb.Sublist Xall
  hYsub : Yb.Sublist Yall
  hcc : IsCrosscapWithSegments SZ Q Xb Yb
  hiso : IsIsolatedTransaction SZ Q Xb Yb
  hflat : IsFlatTransaction SZ Q Xb Yb.reverse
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
  hYb : ∀ v ∈ Yall, v ∈ Yb ↔ Yall.idxOf yL ≤ Yall.idxOf v ∧ Yall.idxOf v ≤ Yall.idxOf yR

/-! ## Public main theorem: Lemma 10.6 for one crosscap family -/

public section

/-- **Lemma 10.6 (`lem:strip-cuts`, single crosscap family with guard avoidance):**
Discharges `Wall.Lemma106CrosscapStatement` from `MinorDecomp/Nest/Lemma107LetterHyp.lean`. -/
theorem lemma_10_6_single_crosscap : Lemma106CrosscapStatement := by
  classical
  intro S R T hS hR hCyl arcChoice p n hp hn C hN P X Y hOT horder hnoKp
    guards hguards_p hguards_disj hguards_miss_P hguards_ends_out r_pen
  let z := lemma106B p
  let w' := (z + 1) * n + z
  have hw'2 : 2 ≤ w' := by
    have : 2 ≤ 1 * n := by omega
    have : 1 * n ≤ (z + 1) * n := Nat.mul_le_mul_right n (by omega)
    dsimp only [w']; omega
  have hord' : 97 * p ^ 3 * (w' + 40) ≤ P.paths.length :=
    le_trans (cc_lemma106_order_bound (p := p) hn) horder
  obtain ⟨Z, Qall, Xall, Yall, hZlt, hZ_CI0, hQall_len, hQall_orig, hXall_sub, hYall_sub,
    hQall_cc, hQall_iso, hQall_flat⟩ :=
    find_flat_transaction_crosscap T hS hR hCyl arcChoice (by simp [lemma106L]) hN hOT hp hw'2
      (by simp [lemma106L]) hord' hnoKp
  let SZ := deleteVertsSociety S Z
  have hSZ : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hZ_le_z : Z.card ≤ z := le_of_lt hZlt
  have hZ_le_a : Z.card ≤ lemma106A p := le_trans hZ_le_z cc_lemma106_card_bound
  have hbn_le : ∀ b : Fin (z + 1), b.1 * n + n ≤ Qall.paths.length := fun b => by
    have := b.2
    have h1 : (b.1 + 1) * n ≤ (z + 1) * n := Nat.mul_le_mul_right n (by omega)
    have h2 : b.1 * n + n = (b.1 + 1) * n := by ring
    dsimp only [w'] at hQall_len; omega
  have hblk_ne : ∀ b : Fin (z + 1), Nonempty (CcSubstripBlock SZ Qall Xall Yall n (b.1 * n) (hbn_le b) hn) := by
    intro b
    let idx : Fin n → Fin Qall.paths.length := fun i => ⟨b.1 * n + i.1, by have := hbn_le b; have := i.2; omega⟩
    have hidx : StrictMono idx := fun i j hij => Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega)
    obtain ⟨Qb, Xb, Yb, h1, h2, h3, h4, h5, h6, h7, _, ⟨xL, xR, yL, yR, hxL, hxR, hyL, hyR, hPL, hPR, hXb, hYb⟩⟩ :=
      extract_substrip_cc hSZ hQall_cc hQall_iso hQall_flat hn idx hidx
    exact ⟨⟨Qb, Xb, Yb, h1, fun i => by simpa only [idx, Fin.getElem_fin] using h2 i,
      h3, h4, h5, h6, h7, xL, xR, yL, yR, hxL, hxR, hyL, hyR,
      by simpa only [idx, Nat.add_zero, Fin.getElem_fin] using hPL,
      by simpa only [idx, Fin.getElem_fin] using hPR, hXb, hYb⟩⟩
  let blk (b : Fin (z + 1)) := Classical.choice (hblk_ne b)
  -- Pairwise disjointness of the `z + 1` strip subgraphs via `disjoint_stripSubgraphs_cc`
  have hQdisj : Pairwise fun b₁ b₂ =>
      Disjoint (stripSubgraph SZ (blk b₁).Q (blk b₁).Xb (blk b₁).Yb).verts
               (stripSubgraph SZ (blk b₂).Q (blk b₂).Xb (blk b₂).Yb).verts := by
    have hlt_disj : ∀ b₁ b₂ : Fin (z + 1), b₁.1 < b₂.1 →
        Disjoint (stripSubgraph SZ (blk b₁).Q (blk b₁).Xb (blk b₁).Yb).verts
                 (stripSubgraph SZ (blk b₂).Q (blk b₂).Xb (blk b₂).Yb).verts := by
      intro b₁ b₂ hlt
      refine disjoint_stripSubgraphs_cc hSZ (blk b₁).hcc (blk b₂).hcc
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
        exact Set.disjoint_left.mpr (hQall_cc.1.2.1
          ⟨b₁.1 * n + i₁, by have := hbn_le b₁; omega⟩ ⟨b₂.1 * n + i₂, by have := hbn_le b₂; omega⟩
          (fun h => hne (by simpa using congrArg Fin.val h)))
      · obtain ⟨xs, ys, hxs_len, hys_len, hends, hxs_sub, hys_sub⟩ := hQall_cc.2.2.2.2.2.2
        have hndX : Xall.Nodup := isSegmentList_nodup hSZ.2.1 hQall_cc.2.2.1
        have hndY : Yall.Nodup := isSegmentList_nodup hSZ.2.1 hQall_cc.2.2.2.1
        have hb1_lt : b₁.1 * n + (n - 1) < Qall.paths.length := by have := hbn_le b₁; omega
        have hb2_lt : b₂.1 * n < Qall.paths.length := by have := hbn_le b₂; omega
        have hR1_eq : (blk b₁).xR = xs[b₁.1 * n + (n - 1)]'(by omega) ∧ (blk b₁).yR = ys[b₁.1 * n + (n - 1)]'(by omega) := by
          have he := hends ⟨b₁.1 * n + (n - 1), hb1_lt⟩
          simp only [Fin.getElem_fin] at he
          have hdisjXY := hQall_cc.2.2.2.2.1
          have hxm : xs[b₁.1 * n + (n - 1)]'(hxs_len ▸ hb1_lt) ∈ Xall := hxs_sub.subset (List.getElem_mem _)
          have hym : ys[b₁.1 * n + (n - 1)]'(hys_len ▸ hb1_lt) ∈ Yall := hys_sub.subset (List.getElem_mem _)
          rcases (blk b₁).hPR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · exact ⟨h1.symm.trans g1, h2.symm.trans g2⟩
          · exact (Set.disjoint_left.mp hdisjXY (blk b₁).hxR ((h1.symm.trans g1) ▸ hym)).elim
          · exact (Set.disjoint_left.mp hdisjXY hxm ((g1.symm.trans h1) ▸ (blk b₁).hyR)).elim
          · exact ⟨h2.symm.trans g2, h1.symm.trans g1⟩
        have hL2_eq : (blk b₂).xL = xs[b₂.1 * n]'(by omega) ∧ (blk b₂).yL = ys[b₂.1 * n]'(by omega) := by
          have he := hends ⟨b₂.1 * n, hb2_lt⟩
          simp only [Fin.getElem_fin] at he
          have hdisjXY := hQall_cc.2.2.2.2.1
          have hxm : xs[b₂.1 * n]'(hxs_len ▸ hb2_lt) ∈ Xall := hxs_sub.subset (List.getElem_mem _)
          have hym : ys[b₂.1 * n]'(hys_len ▸ hb2_lt) ∈ Yall := hys_sub.subset (List.getElem_mem _)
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
        have hy_sep : Yall.idxOf (blk b₁).yR < Yall.idxOf (blk b₂).yL := by
          rw [hR1_eq.2, hL2_eq.2]
          exact sublist_idxOf_lt hys_sub hndY (i := b₁.1 * n + (n - 1)) (j := b₂.1 * n) (by omega) (by omega) hidx_lt
        rw [Set.disjoint_left]
        intro v hv1 hv2
        rcases hv1 with hvX1 | hvY1 <;> rcases hv2 with hvX2 | hvY2
        · have hvX : v ∈ Xall := (blk b₁).hXsub.subset hvX1
          have h1 := (((blk b₁).hXb v hvX).mp hvX1).2
          have h2 := (((blk b₂).hXb v hvX).mp hvX2).1; omega
        · exact Set.disjoint_left.mp hQall_cc.2.2.2.2.1
            ((blk b₁).hXsub.subset hvX1) ((blk b₂).hYsub.subset hvY2)
        · exact Set.disjoint_left.mp hQall_cc.2.2.2.2.1
            ((blk b₂).hXsub.subset hvX2) ((blk b₁).hYsub.subset hvY1)
        · have hvY : v ∈ Yall := (blk b₁).hYsub.subset hvY1
          have h1 := (((blk b₁).hYb v hvY).mp hvY1).2
          have h2 := (((blk b₂).hYb v hvY).mp hvY2).1; omega
    intro b₁ b₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_disj b₁ b₂ hlt
    · exact (hlt_disj b₂ b₁ hgt).symm
  -- Apply `guard_avoidance_pigeonhole_cc` to pick a block avoiding all guards
  obtain ⟨b, hb_miss⟩ := guard_avoidance_pigeonhole_cc hS hZ_le_z
    (fun b => (blk b).Q) (fun b => (blk b).Xb) (fun b => (blk b).Yb)
    (fun b => (blk b).hcc) (fun b => (blk b).hiso) hQdisj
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
  refine ⟨Z, (blk b).Q, (blk b).Xb, (blk b).Yb, hZ_le_a,
    fun z hz => cc_ci0_misses_penultimate_and_sites T hCyl arcChoice hN (hZ_CI0 z hz),
    (blk b).hlen, fun q hq => ?_,
    (blk b).hXsub.trans hXall_sub, (blk b).hYsub.trans hYall_sub,
    (blk b).hcc, (blk b).hiso, (blk b).hflat, hb_miss⟩
  rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
  have hlen := (blk b).hlen
  rw [(blk b).hget ⟨i, by omega⟩]
  exact hQall_orig _ (List.getElem_mem _)

end

end Wall

end MinorDecomp
