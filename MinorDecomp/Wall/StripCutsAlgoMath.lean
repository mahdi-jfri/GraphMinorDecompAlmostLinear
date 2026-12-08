module

public import MinorDecomp.Wall.Lemma106
public import MinorDecomp.Wall.FlatTransAlgoStripMath
public import MinorDecomp.Wall.FlatTransAlgoTxSlice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Pure mathematical bridges for the Lemma 10.6 (`lem:strip-cuts`) Word-RAM algorithm

This file packages the pure graph-theoretic and combinatorial lemmas needed by the
Word-RAM procedures of Lemma 10.6 (`stripCutsSingle` and `stripCutsTwo`):

1. `sc_lemma106_order_bound`, `sc_lemma106_card_bound`, `sc_ci0_misses_penultimate_and_sites`:
   arithmetic and cycle-exclusion bounds for Lemma 10.6.
2. `sc_extract_substrip_oriented`: extracts an isolated flat substrip `(Q_orig, XQ, YQ)` from
   an oriented flat transaction `Qall_orig` along any `StrictMono idx : Fin m → Fin Qall_orig.paths.length`
   (`2 ≤ m`), preserving `canonicalLiftTx` explicitly.
3. `sc_single_blocks_exist_guard_free`: proves pairwise strip disjointness of the `z + 1`
   consecutive blocks `[b * n .. (b + 1) * n)` of `Qall_orig` and applies
   `guard_avoidance_pigeonhole` to guarantee a guard-free block `b < z + 1`.
4. `sc_canonical_deleteVerts_preserves_flat_and_isolated`: lifts `(Planar, Isolated, Flat)` of
   `canonicalLiftTx S.graph Z₁ Q_orig` to `canonicalLiftTx S.graph Z₂ Q_orig` whenever `Z₁ ⊆ Z₂`
   and `Q_orig` avoids `Z₂`.
5. `sc_surviving_paths_substrip`: proves that `⟨survivingPaths Qall_orig.paths M_Z n⟩` has
   length `n`, is an order-preserving subsequence of `Qall_orig`, avoids `Z`, and yields an
   isolated flat strip in `deleteVertsSociety S Z`.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-! ## 1. Arithmetic and cycle-exclusion helpers -/

theorem sc_lemma106_order_bound {p n f : ℕ} (hn : 2 ≤ n) (hf : f ≤ 2) :
    let z := f * lemma106B p
    let w' := (z + 1) * n + z
    97 * p ^ 3 * (w' + 40) ≤ lemma106A p * n := by
  intro z w'
  have hz : z ≤ 2 * lemma106B p := Nat.mul_le_mul_right _ hf
  have hw : w' + 40 ≤ (2 * (2 * lemma106B p) + 42) * n := by
    dsimp only [w']
    have h1 : (z + 1) * n ≤ (2 * lemma106B p + 1) * n := Nat.mul_le_mul_right n (by wr_omega)
    have h2 : z + 40 ≤ (2 * lemma106B p + 41) * n := by
      have : (2 * lemma106B p + 41) * 2 ≤ (2 * lemma106B p + 41) * n := Nat.mul_le_mul_left _ hn
      wr_omega
    calc (z + 1) * n + z + 40 = (z + 1) * n + (z + 40) := by wr_omega
      _ ≤ (2 * lemma106B p + 1) * n + (2 * lemma106B p + 41) * n := Nat.add_le_add h1 h2
      _ = (2 * (2 * lemma106B p) + 42) * n := by ring
  calc 97 * p ^ 3 * (w' + 40)
      ≤ 97 * p ^ 3 * ((2 * (2 * lemma106B p) + 42) * n) := Nat.mul_le_mul_left _ hw
    _ = 97 * p ^ 3 * (2 * (2 * lemma106B p) + 42) * n := by ring
    _ ≤ (97 * p ^ 3 * (2 * (2 * lemma106B p) + 42) + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ _)
    _ = lemma106A p * n := rfl

theorem sc_lemma106_card_bound {p : ℕ} : 2 * lemma106B p ≤ lemma106A p := by
  unfold lemma106A lemma106B
  have h1 : 16 * p ^ 3 ≤ 97 * p ^ 3 * 42 := by
    calc 16 * p ^ 3 ≤ 97 * 42 * p ^ 3 := Nat.mul_le_mul_right _ (by wr_omega)
      _ = 97 * p ^ 3 * 42 := by ring
  have h2 : 97 * p ^ 3 * 42 ≤ 97 * p ^ 3 * (2 * (2 * (8 * p ^ 3)) + 42) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

theorem sc_ci0_misses_penultimate_and_sites {S : Society} {R : Rendition} (T : TracedMap S R)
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
    Fin.mk_lt_mk.mpr (by wr_omega)
  have hpart := (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1
  have hnotC : z ∉ (C r_pen).verts := fun h => Set.disjoint_left.mp hpart hz (Or.inr h)
  have hnotO : z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen))).verts := fun h =>
    Set.disjoint_left.mp hpart hz (Or.inl h)
  obtain ⟨_, _, _, _, _, _, hsites, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r_pen) (hN.avoids_center r_pen)) (hN.separates r_pen)
  exact ⟨fun hs => hnotO (hsites z hs), hnotC, hnotO⟩

/-! ## 2. Oriented substrip extraction preserving `canonicalLiftTx` -/

private lemma sc_sublist_of_mono {l : List ℕ} (hnd : l.Nodup)
    {k : ℕ} (f : Fin k → ℕ) (hf_mem : ∀ i, f i ∈ l)
    (hf_mono : ∀ {a b : Fin k}, a < b → l.idxOf (f a) < l.idxOf (f b)) :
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
      | cons a _ => exact (List.not_mem_nil (hmem a List.mem_cons_self)).elim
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
            have hstep := hord (i + 1) (j + 1) (by simp; wr_omega) (by simp; wr_omega) (by wr_omega)
            simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne_i.symm,
              List.idxOf_cons_ne _ hne_j.symm] at hstep
            wr_omega
        · refine List.Sublist.cons x (ih (a :: as) hnd_xs hndA ?_ ?_)
          · intro b hb
            have hne : b ≠ x := by
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact hax
              · intro hbx; subst b
                rcases List.mem_iff_getElem.mp hb' with ⟨j, hj, hgj⟩
                have hstep := hord 0 (j + 1) (by simp) (by simp; wr_omega) (by wr_omega)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ, hgj,
                  List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hax)] at hstep
                wr_omega
            exact (List.mem_cons.mp (hmem b hb)).resolve_left hne
          · intro i j hi hj hij
            have hne_i : (a :: as)[i]'hi ≠ x := by
              cases i with
              | zero => exact hax
              | succ i' =>
                intro heq
                have hstep := hord 0 (i' + 1) (by simp) hi (by wr_omega)
                simp only [List.getElem_cons_zero, heq, List.idxOf_cons_self,
                  List.idxOf_cons_ne _ (Ne.symm hax)] at hstep
                wr_omega
            have hne_j : (a :: as)[j]'hj ≠ x := by
              cases j with
              | zero => wr_omega
              | succ j' =>
                intro heq
                have hstep := hord 0 (j' + 1) (by simp) hj (by wr_omega)
                simp only [List.getElem_cons_zero, heq, List.idxOf_cons_self,
                  List.idxOf_cons_ne _ (Ne.symm hax)] at hstep
                wr_omega
            have hstep := hord i j hi hj hij
            rw [List.idxOf_cons_ne _ hne_i.symm, List.idxOf_cons_ne _ hne_j.symm] at hstep
            wr_omega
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

/-- Given an oriented flat isolated transaction `Qall_orig` (whose `canonicalLiftTx S.graph Z` is
planar, isolated, flat in `SZ` with boundaries `Xall, Yall`, with `first ∈ Xall` increasing and
`last ∈ Yall` decreasing), any `StrictMono idx : Fin m → Fin Qall_orig.paths.length` (`2 ≤ m`)
extracts an explicit isolated flat substrip `(Q_orig, XQ, YQ)` whose `canonicalLiftTx` matches
the exact slice extracted by the Word-RAM algorithm. -/
theorem sc_extract_substrip_oriented {S : Society} (hS : S.IsValid) {Z : Finset ℕ}
    {Qall_orig : Transaction} {Xall Yall : List ℕ}
    (hPl : IsPlanarWithSegments (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Qall_orig) Xall Yall)
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Qall_orig) Xall Yall)
    (hFlat : IsFlatTransaction (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Qall_orig) Xall Yall)
    (hends : ∀ i : Fin Qall_orig.paths.length, Qall_orig.paths[i].first ∈ Xall ∧ Qall_orig.paths[i].last ∈ Yall)
    (hmonoX : StrictMono fun i : Fin Qall_orig.paths.length => Xall.idxOf Qall_orig.paths[i].first)
    (hantiY : StrictAnti fun i : Fin Qall_orig.paths.length => Yall.idxOf Qall_orig.paths[i].last)
    {m : ℕ} (hm : 2 ≤ m)
    (idx : Fin m → Fin Qall_orig.paths.length) (hidx : StrictMono idx) :
    let SZ := deleteVertsSociety S Z
    let Q_orig : Transaction := ⟨List.ofFn fun i : Fin m => Qall_orig.paths[idx i]⟩
    let Q := canonicalLiftTx S.graph Z Q_orig
    let xL := Qall_orig.paths[idx ⟨0, by wr_omega⟩].first
    let xR := Qall_orig.paths[idx ⟨m - 1, by wr_omega⟩].first
    let yL := Qall_orig.paths[idx ⟨0, by wr_omega⟩].last
    let yR := Qall_orig.paths[idx ⟨m - 1, by wr_omega⟩].last
    let XQ := subSlice Xall (Xall.idxOf xL) (Xall.idxOf xR)
    let YQ := subSlice Yall (Yall.idxOf yR) (Yall.idxOf yL)
    XQ.Sublist Xall ∧ YQ.Sublist Yall ∧
    (XQ ++ YQ).Nodup ∧
    xL ∈ Xall ∧ xR ∈ Xall ∧ Xall.idxOf xL < Xall.idxOf xR ∧
    yR ∈ Yall ∧ yL ∈ Yall ∧ Yall.idxOf yR < Yall.idxOf yL ∧
    (∀ v ∈ Xall, v ∈ XQ ↔ Xall.idxOf xL ≤ Xall.idxOf v ∧ Xall.idxOf v ≤ Xall.idxOf xR) ∧
    (∀ v ∈ Yall, v ∈ YQ ↔ Yall.idxOf yR ≤ Yall.idxOf v ∧ Yall.idxOf v ≤ Yall.idxOf yL) ∧
    IsPlanarWithSegments SZ Q XQ YQ ∧
    IsIsolatedTransaction SZ Q XQ YQ ∧
    IsFlatTransaction SZ Q XQ YQ ∧
    (stripSubgraph SZ Q XQ YQ).verts ⊆ (stripSubgraph SZ (canonicalLiftTx S.graph Z Qall_orig) Xall Yall).verts := by
  intro SZ Q_orig Q xL xR yL yR XQ YQ
  have hSZ : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hndX : Xall.Nodup := isSegmentList_nodup hSZ.2.1 hPl.2.2.1
  have hndY : Yall.Nodup := isSegmentList_nodup hSZ.2.1 hPl.2.2.2.1
  let T := canonicalLiftTx S.graph Z Qall_orig
  have hTlen : T.paths.length = Qall_orig.paths.length := by simp [T, canonicalLiftTx]
  have hQlen : Q.paths.length = m := by simp [Q, Q_orig, canonicalLiftTx]
  have hQ_get : ∀ i : Fin m, Q.paths[i.1]'(by wr_omega) = T.paths[(idx i).1]'(by rw [hTlen]; exact (idx i).2) := by
    intro i; simp [Q, Q_orig, T, canonicalLiftTx]
  have hi0m : idx ⟨0, by wr_omega⟩ < idx ⟨m - 1, by wr_omega⟩ := hidx (Fin.mk_lt_mk.mpr (by wr_omega))
  have hxL : xL ∈ Xall := (hends _).1
  have hxR : xR ∈ Xall := (hends _).1
  have hyL : yL ∈ Yall := (hends _).2
  have hyR : yR ∈ Yall := (hends _).2
  have hxLR : Xall.idxOf xL < Xall.idxOf xR := hmonoX hi0m
  have hyRL : Yall.idxOf yR < Yall.idxOf yL := hantiY hi0m
  have hXQ_sub : XQ.Sublist Xall := subSlice_sublist Xall _ _
  have hYQ_sub : YQ.Sublist Yall := subSlice_sublist Yall _ _
  have hndXQ : XQ.Nodup := hXQ_sub.nodup hndX
  have hndYQ : YQ.Nodup := hYQ_sub.nodup hndY
  have hXYnd : (XQ ++ YQ).Nodup := by
    rw [List.nodup_append]
    exact ⟨hndXQ, hndYQ, fun a ha b hb hab => by
      subst hab; exact Set.disjoint_left.mp hPl.2.2.2.2.1 (hXQ_sub.subset ha) (hYQ_sub.subset hb)⟩
  have hXQ_iff : ∀ v ∈ Xall, v ∈ XQ ↔ Xall.idxOf xL ≤ Xall.idxOf v ∧ Xall.idxOf v ≤ Xall.idxOf xR := by
    intro v hv
    rw [mem_subSlice_iff (le_of_lt hxLR) (List.idxOf_lt_length_iff.mpr hxR)]
    constructor
    · rintro ⟨k, hk1, hk2, hklt, rfl⟩
      have hidx_k : Xall.idxOf (Xall[k]'hklt) = k :=
        (hndX.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hklt)))
      rw [hidx_k]; exact ⟨hk1, hk2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Xall.idxOf v, h1, h2, List.idxOf_lt_length_iff.mpr hv, List.getElem_idxOf _⟩
  have hYQ_iff : ∀ v ∈ Yall, v ∈ YQ ↔ Yall.idxOf yR ≤ Yall.idxOf v ∧ Yall.idxOf v ≤ Yall.idxOf yL := by
    intro v hv
    rw [mem_subSlice_iff (le_of_lt hyRL) (List.idxOf_lt_length_iff.mpr hyL)]
    constructor
    · rintro ⟨k, hk1, hk2, hklt, rfl⟩
      have hidx_k : Yall.idxOf (Yall[k]'hklt) = k :=
        (hndY.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hklt)))
      rw [hidx_k]; exact ⟨hk1, hk2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Yall.idxOf v, h1, h2, List.idxOf_lt_length_iff.mpr hv, List.getElem_idxOf _⟩
  have hQ_planar : IsPlanarWithSegments SZ Q XQ YQ := by
    obtain ⟨A, B, hA, hB, hAB, hendsAB⟩ := hPl.1.2.2
    refine ⟨⟨fun P hP => by
      rcases List.mem_iff_getElem.mp hP with ⟨i, hi, rfl⟩
      rw [hQ_get ⟨i, by wr_omega⟩]; exact hPl.1.1 _ (List.getElem_mem _),
      fun i j hij v hv1 hv2 => by
        have hi : i.1 < m := hQlen ▸ i.2
        have hj : j.1 < m := hQlen ▸ j.2
        have h1 := hQ_get ⟨i.1, hi⟩
        have h2 := hQ_get ⟨j.1, hj⟩
        simp only [Fin.getElem_fin] at hv1 hv2
        rw [h1] at hv1; rw [h2] at hv2
        have hne : (⟨(idx ⟨i.1, hi⟩).1, by rw [hTlen]; exact (idx ⟨i.1, hi⟩).2⟩ : Fin T.paths.length) ≠
            ⟨(idx ⟨j.1, hj⟩).1, by rw [hTlen]; exact (idx ⟨j.1, hj⟩).2⟩ := fun h => by
          have hv : (idx ⟨i.1, hi⟩).1 = (idx ⟨j.1, hj⟩).1 := by simpa using congrArg Fin.val h
          have hij' : (⟨i.1, hi⟩ : Fin m) = ⟨j.1, hj⟩ := hidx.injective (Fin.ext hv)
          exact hij (Fin.ext (by simpa using congrArg Fin.val hij'))
        exact hPl.1.2.1 _ _ hne v hv1 hv2,
      ⟨A, B, hA, hB, hAB, fun P hP => by
        rcases List.mem_iff_getElem.mp hP with ⟨i, hi, rfl⟩
        rw [hQ_get ⟨i, by wr_omega⟩]; exact hendsAB _ (List.getElem_mem _)⟩⟩,
      by wr_omega,
      subSlice_isSegmentList hPl.2.2.1 _ _,
      subSlice_isSegmentList hPl.2.2.2.1 _ _,
      Set.disjoint_left.mpr (fun v h1 h2 =>
        Set.disjoint_left.mp hPl.2.2.2.2.1 (hXQ_sub.subset h1) (hYQ_sub.subset h2)),
      by rcases hPl.2.2.2.2.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
         · exact Or.inl ⟨r, (List.Sublist.append hXQ_sub hYQ_sub).trans hr⟩
         · exact Or.inr ⟨r, (List.Sublist.append hXQ_sub hYQ_sub).trans hr⟩,
      ?_⟩
    let xsQ : List ℕ := List.ofFn fun i : Fin m => Qall_orig.paths[idx i].first
    let ysQ : List ℕ := List.ofFn fun i : Fin m => Qall_orig.paths[idx i].last
    refine ⟨xsQ, ysQ, by simp [xsQ, hQlen], by simp [ysQ, hQlen], fun i => ?_, ?_, ?_⟩
    · have hi : i.1 < m := hQlen ▸ i.2
      have hq : Q.paths[i.1]'i.2 = canonicalLiftPath S.graph Z Qall_orig.paths[idx ⟨i.1, hi⟩] := by
        simpa [T, canonicalLiftTx] using hQ_get ⟨i.1, hi⟩
      have hf : (Q.paths[i.1]'i.2).first = Qall_orig.paths[idx ⟨i.1, hi⟩].first := by
        rw [hq]; rfl
      have hl : (Q.paths[i.1]'i.2).last = Qall_orig.paths[idx ⟨i.1, hi⟩].last := by
        rw [hq]; rfl
      left; simp only [xsQ, ysQ, List.getElem_ofFn, Fin.getElem_fin]; exact ⟨hf, hl⟩
    · refine sc_sublist_of_mono hndXQ (fun i : Fin m => Qall_orig.paths[idx i].first) (fun i => ?_) (fun {a b} hab => ?_)
      · rw [hXQ_iff _ (hends (idx i)).1]
        refine ⟨?_, ?_⟩
        · by_cases h0 : i.1 = 0
          · have : idx i = idx ⟨0, by wr_omega⟩ := congrArg idx (Fin.ext h0); rw [this]
          · exact le_of_lt (hmonoX (hidx (Fin.mk_lt_mk.mpr (by wr_omega))))
        · by_cases hm1 : i.1 = m - 1
          · have : idx i = idx ⟨m - 1, by wr_omega⟩ := congrArg idx (Fin.ext hm1); rw [this]
          · exact le_of_lt (hmonoX (hidx (Fin.mk_lt_mk.mpr (by have := i.2; wr_omega))))
      · have hltX : Xall.idxOf Qall_orig.paths[idx a].first < Xall.idxOf Qall_orig.paths[idx b].first :=
          hmonoX (hidx hab)
        have haXQ : Qall_orig.paths[idx a].first ∈ XQ := by
          rw [hXQ_iff _ (hends (idx a)).1]
          refine ⟨?_, ?_⟩
          · by_cases h : a.1 = 0
            · exact le_of_eq (by rw [show idx a = idx ⟨0, by wr_omega⟩ from congrArg idx (Fin.ext h)])
            · exact le_of_lt (hmonoX (hidx (Fin.mk_lt_mk.mpr (by wr_omega))))
          · by_cases h : a.1 = m - 1
            · exact le_of_eq (by rw [show idx a = idx ⟨m - 1, by wr_omega⟩ from congrArg idx (Fin.ext h)])
            · exact le_of_lt (hmonoX (hidx (Fin.mk_lt_mk.mpr (by have := a.2; wr_omega))))
        have hbXQ : Qall_orig.paths[idx b].first ∈ XQ := by
          rw [hXQ_iff _ (hends (idx b)).1]
          refine ⟨?_, ?_⟩
          · by_cases h : b.1 = 0
            · exact le_of_eq (by rw [show idx b = idx ⟨0, by wr_omega⟩ from congrArg idx (Fin.ext h)])
            · exact le_of_lt (hmonoX (hidx (Fin.mk_lt_mk.mpr (by wr_omega))))
          · by_cases h : b.1 = m - 1
            · exact le_of_eq (by rw [show idx b = idx ⟨m - 1, by wr_omega⟩ from congrArg idx (Fin.ext h)])
            · exact le_of_lt (hmonoX (hidx (Fin.mk_lt_mk.mpr (by have := b.2; wr_omega))))
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · have hsame : Qall_orig.paths[idx b].first = Qall_orig.paths[idx a].first := by
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr haXQ)
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hbXQ)
            have hget : XQ[XQ.idxOf Qall_orig.paths[idx b].first]'(List.idxOf_lt_length_iff.mpr hbXQ) =
                XQ[XQ.idxOf Qall_orig.paths[idx a].first]'(List.idxOf_lt_length_iff.mpr haXQ) := by congr 1
            rwa [h1, h2] at hget
          exact ne_of_lt hltX (congrArg (List.idxOf · Xall) hsame.symm)
        · have hback := sublist_idxOf_lt hXQ_sub hndX
            (i := XQ.idxOf Qall_orig.paths[idx b].first) (j := XQ.idxOf Qall_orig.paths[idx a].first)
            (List.idxOf_lt_length_iff.mpr hbXQ) (List.idxOf_lt_length_iff.mpr haXQ) hgt
          simp only [List.getElem_idxOf] at hback; wr_omega
    · have hrev_eq : ysQ.reverse = List.ofFn (fun i : Fin m => Qall_orig.paths[idx ⟨m - 1 - i.1, by wr_omega⟩].last) := by
        refine List.ext_getElem (by simp [ysQ]) fun k hk1 hk2 => ?_
        simp only [ysQ, List.length_reverse, List.length_ofFn] at hk1 hk2
        rw [List.getElem_reverse]
        simp only [ysQ, List.length_ofFn, List.getElem_ofFn]
      rw [hrev_eq]
      refine sc_sublist_of_mono hndYQ (fun i : Fin m => Qall_orig.paths[idx ⟨m - 1 - i.1, by wr_omega⟩].last)
        (fun i => ?_) (fun {a b} hab => ?_)
      · rw [hYQ_iff _ (hends _).2]
        refine ⟨?_, ?_⟩
        · by_cases h0 : i.1 = 0
          · have : idx ⟨m - 1 - i.1, by wr_omega⟩ = idx ⟨m - 1, by wr_omega⟩ := congrArg idx (Fin.ext (by dsimp only; wr_omega)); rw [this]
          · exact le_of_lt (hantiY (hidx (Fin.mk_lt_mk.mpr (by wr_omega))))
        · by_cases hm1 : i.1 = m - 1
          · have : idx ⟨m - 1 - i.1, by wr_omega⟩ = idx ⟨0, by wr_omega⟩ := congrArg idx (Fin.ext (by dsimp only; wr_omega)); rw [this]
          · exact le_of_lt (hantiY (hidx (Fin.mk_lt_mk.mpr (by have := i.2; wr_omega))))
      · have hltY : Yall.idxOf Qall_orig.paths[idx ⟨m - 1 - a.1, by wr_omega⟩].last <
            Yall.idxOf Qall_orig.paths[idx ⟨m - 1 - b.1, by wr_omega⟩].last :=
          hantiY (hidx (Fin.mk_lt_mk.mpr (by have := b.2; have : a.1 < b.1 := hab; wr_omega)))
        have haYQ : Qall_orig.paths[idx ⟨m - 1 - a.1, by wr_omega⟩].last ∈ YQ := by
          rw [hYQ_iff _ (hends _).2]
          refine ⟨?_, ?_⟩
          · by_cases h : a.1 = 0
            · exact le_of_eq (by rw [show idx ⟨m - 1 - a.1, by wr_omega⟩ = idx ⟨m - 1, by wr_omega⟩ from congrArg idx (Fin.ext (by dsimp only; wr_omega))])
            · exact le_of_lt (hantiY (hidx (Fin.mk_lt_mk.mpr (by wr_omega))))
          · by_cases h : a.1 = m - 1
            · exact le_of_eq (by rw [show idx ⟨m - 1 - a.1, by wr_omega⟩ = idx ⟨0, by wr_omega⟩ from congrArg idx (Fin.ext (by dsimp only; wr_omega))])
            · exact le_of_lt (hantiY (hidx (Fin.mk_lt_mk.mpr (by have := a.2; wr_omega))))
        have hbYQ : Qall_orig.paths[idx ⟨m - 1 - b.1, by wr_omega⟩].last ∈ YQ := by
          rw [hYQ_iff _ (hends _).2]
          refine ⟨?_, ?_⟩
          · by_cases h : b.1 = 0
            · exact le_of_eq (by rw [show idx ⟨m - 1 - b.1, by wr_omega⟩ = idx ⟨m - 1, by wr_omega⟩ from congrArg idx (Fin.ext (by dsimp only; wr_omega))])
            · exact le_of_lt (hantiY (hidx (Fin.mk_lt_mk.mpr (by wr_omega))))
          · by_cases h : b.1 = m - 1
            · exact le_of_eq (by rw [show idx ⟨m - 1 - b.1, by wr_omega⟩ = idx ⟨0, by wr_omega⟩ from congrArg idx (Fin.ext (by dsimp only; wr_omega))])
            · exact le_of_lt (hantiY (hidx (Fin.mk_lt_mk.mpr (by have := b.2; wr_omega))))
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · have hsame : Qall_orig.paths[idx ⟨m - 1 - b.1, by wr_omega⟩].last =
              Qall_orig.paths[idx ⟨m - 1 - a.1, by wr_omega⟩].last := by
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr haYQ)
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hbYQ)
            have hget : YQ[YQ.idxOf Qall_orig.paths[idx ⟨m - 1 - b.1, by wr_omega⟩].last]'(List.idxOf_lt_length_iff.mpr hbYQ) =
                YQ[YQ.idxOf Qall_orig.paths[idx ⟨m - 1 - a.1, by wr_omega⟩].last]'(List.idxOf_lt_length_iff.mpr haYQ) := by congr 1
            rwa [h1, h2] at hget
          exact ne_of_lt hltY (congrArg (List.idxOf · Yall) hsame.symm)
        · have hback := sublist_idxOf_lt hYQ_sub hndY
            (i := YQ.idxOf Qall_orig.paths[idx ⟨m - 1 - b.1, by wr_omega⟩].last)
            (j := YQ.idxOf Qall_orig.paths[idx ⟨m - 1 - a.1, by wr_omega⟩].last)
            (List.idxOf_lt_length_iff.mpr hbYQ) (List.idxOf_lt_length_iff.mpr haYQ) hgt
          simp only [List.getElem_idxOf] at hback; wr_omega
  let idxQ : Fin Q.paths.length → Fin T.paths.length := fun i =>
    ⟨(idx ⟨i.1, by wr_omega⟩).1, by rw [hTlen]; exact (idx ⟨i.1, by wr_omega⟩).2⟩
  have hidxQ_mono : StrictMono idxQ := fun a b hab =>
    Fin.mk_lt_mk.mpr (hidx (Fin.mk_lt_mk.mpr hab))
  have hidxQ_eq : ∀ i : Fin Q.paths.length, Q.paths[i] = T.paths[idxQ i] := fun i => by
    simp only [Fin.getElem_fin, idxQ]; exact hQ_get ⟨i.1, by wr_omega⟩
  have hPL_ends : (Q.paths[0]'(by wr_omega)).first = xL ∧ (Q.paths[0]'(by wr_omega)).last = yL := by
    simp [Q, Q_orig, canonicalLiftTx, canonicalLiftPath, Path.first, Path.last, xL, yL]
  have hPR_ends : (Q.paths[Q.paths.length - 1]'(by wr_omega)).first = xR ∧
      (Q.paths[Q.paths.length - 1]'(by wr_omega)).last = yR := by
    simp only [hQlen]
    simp [Q, Q_orig, canonicalLiftTx, canonicalLiftPath, Path.first, Path.last, xR, yR]
  obtain ⟨hQIso, hQFlat, hQsubV, _⟩ := substrip_isolated_and_flat hSZ hPl hIso hFlat hQ_planar
    (by wr_omega) idxQ hidxQ_mono hidxQ_eq hXQ_sub hYQ_sub xL xR yL yR
    (Or.inl hPL_ends) (Or.inl hPR_ends) hxL hxR hyL hyR hxLR hyRL hXQ_iff hYQ_iff
  exact ⟨hXQ_sub, hYQ_sub, hXYnd, hxL, hxR, hxLR, hyR, hyL, hyRL, hXQ_iff, hYQ_iff,
    hQ_planar, hQIso, hQFlat, hQsubV⟩

/-! ## 3. Single-family `z + 1` consecutive blocks & guard-free existence -/

/-- For `Qall_orig` of length `w' ≥ (z + 1) * n` (`n ≥ 2`), the `z + 1` consecutive blocks
`[b * n .. (b + 1) * n)` are isolated flat substrips with pairwise vertex-disjoint strip
subgraphs, so by `guard_avoidance_pigeonhole` at least one block `b < z + 1` avoids all guards. -/
theorem sc_single_blocks_exist_guard_free {S : Society} (hS : S.IsValid) {Z : Finset ℕ}
    {z n : ℕ} (hn : 2 ≤ n) (hZ_le_z : Z.card ≤ z)
    {P Qall_orig : Transaction} {X Y Xall Yall : List ℕ}
    (hXall_sub : Xall.Sublist X) (hYall_sub : Yall.Sublist Y)
    (hQall_len : (z + 1) * n ≤ Qall_orig.paths.length)
    (hQall_orig : ∀ q ∈ Qall_orig.paths, ∃ p₀ ∈ P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse)
    (hPl : IsPlanarWithSegments (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Qall_orig) Xall Yall)
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Qall_orig) Xall Yall)
    (hFlat : IsFlatTransaction (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Qall_orig) Xall Yall)
    (hends : ∀ i : Fin Qall_orig.paths.length, Qall_orig.paths[i].first ∈ Xall ∧ Qall_orig.paths[i].last ∈ Yall)
    (hmonoX : StrictMono fun i : Fin Qall_orig.paths.length => Xall.idxOf Qall_orig.paths[i].first)
    (hantiY : StrictAnti fun i : Fin Qall_orig.paths.length => Yall.idxOf Qall_orig.paths[i].last)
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
    let SZ := deleteVertsSociety S Z
    ∃ b : Fin (z + 1),
      let lo := b.1 * n
      let hi := lo + n
      let Qb_orig : Transaction := ⟨(Qall_orig.paths.drop lo).take n⟩
      let Qb := canonicalLiftTx S.graph Z Qb_orig
      let Plo := Qall_orig.paths.getD lo ⟨[], []⟩
      let Phi := Qall_orig.paths.getD (hi - 1) ⟨[], []⟩
      let Xb := subSlice Xall (Xall.idxOf Plo.first) (Xall.idxOf Phi.first)
      let Yb := subSlice Yall (Yall.idxOf Phi.last) (Yall.idxOf Plo.last)
      ∀ g ∈ guards, ∀ v ∈ g.verts, v ∉ (stripSubgraph SZ Qb Xb Yb).verts := by
  intro SZ
  have hSZ : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hbn_le : ∀ b : Fin (z + 1), b.1 * n + n ≤ Qall_orig.paths.length := fun b => by
    have h1 : (b.1 + 1) * n ≤ (z + 1) * n := Nat.mul_le_mul_right n (by have := b.2; wr_omega)
    have h2 : b.1 * n + n = (b.1 + 1) * n := by ring
    wr_omega
  let idxB (b : Fin (z + 1)) : Fin n → Fin Qall_orig.paths.length := fun i =>
    ⟨b.1 * n + i.1, by have := hbn_le b; have := i.2; wr_omega⟩
  have hidxB_mono : ∀ b, StrictMono (idxB b) := fun b i j hij =>
    Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; wr_omega)
  let Qb_orig (b : Fin (z + 1)) : Transaction := ⟨(Qall_orig.paths.drop (b.1 * n)).take n⟩
  have hQb_eq : ∀ b : Fin (z + 1),
      Qb_orig b = ⟨List.ofFn fun i : Fin n => Qall_orig.paths[idxB b i]⟩ := by
    intro b
    dsimp only [Qb_orig]
    congr 1
    refine List.ext_getElem (by simp; have := hbn_le b; wr_omega) fun i hi1 hi2 => ?_
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, Fin.getElem_fin, idxB]
  let Xb (b : Fin (z + 1)) : List ℕ :=
    let Plo := Qall_orig.paths.getD (b.1 * n) ⟨[], []⟩
    let Phi := Qall_orig.paths.getD (b.1 * n + n - 1) ⟨[], []⟩
    subSlice Xall (Xall.idxOf Plo.first) (Xall.idxOf Phi.first)
  let Yb (b : Fin (z + 1)) : List ℕ :=
    let Plo := Qall_orig.paths.getD (b.1 * n) ⟨[], []⟩
    let Phi := Qall_orig.paths.getD (b.1 * n + n - 1) ⟨[], []⟩
    subSlice Yall (Yall.idxOf Phi.last) (Yall.idxOf Plo.last)
  have hPlo_eq : ∀ b : Fin (z + 1),
      Qall_orig.paths.getD (b.1 * n) ⟨[], []⟩ = Qall_orig.paths[idxB b ⟨0, by wr_omega⟩] := fun b => by
    rw [List.getD_eq_getElem _ _ (by have := hbn_le b; wr_omega)]; simp [idxB]
  have hPhi_eq : ∀ b : Fin (z + 1),
      Qall_orig.paths.getD (b.1 * n + n - 1) ⟨[], []⟩ = Qall_orig.paths[idxB b ⟨n - 1, by wr_omega⟩] := fun b => by
    rw [List.getD_eq_getElem _ _ (by have := hbn_le b; wr_omega)]
    simp only [idxB, Fin.getElem_fin]; congr 1; wr_omega
  have hblk := fun b : Fin (z + 1) =>
    sc_extract_substrip_oriented hS hPl hIso hFlat hends hmonoX hantiY hn (idxB b) (hidxB_mono b)
  have hPl_b : ∀ b : Fin (z + 1), IsPlanarWithSegments SZ (canonicalLiftTx S.graph Z (Qb_orig b)) (Xb b) (Yb b) := fun b => by
    have hb := (hblk b).2.2.2.2.2.2.2.2.2.2.2.1
    rw [hQb_eq b]; dsimp only [Xb, Yb]; rw [hPlo_eq b, hPhi_eq b]; exact hb
  have hIso_b : ∀ b : Fin (z + 1), IsIsolatedTransaction SZ (canonicalLiftTx S.graph Z (Qb_orig b)) (Xb b) (Yb b) := fun b => by
    have hb := (hblk b).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hQb_eq b]; dsimp only [Xb, Yb]; rw [hPlo_eq b, hPhi_eq b]; exact hb
  have hQdisj : Pairwise fun b₁ b₂ =>
      Disjoint (stripSubgraph SZ (canonicalLiftTx S.graph Z (Qb_orig b₁)) (Xb b₁) (Yb b₁)).verts
               (stripSubgraph SZ (canonicalLiftTx S.graph Z (Qb_orig b₂)) (Xb b₂) (Yb b₂)).verts := by
    have hlt_disj : ∀ b₁ b₂ : Fin (z + 1), b₁.1 < b₂.1 →
        Disjoint (stripSubgraph SZ (canonicalLiftTx S.graph Z (Qb_orig b₁)) (Xb b₁) (Yb b₁)).verts
                 (stripSubgraph SZ (canonicalLiftTx S.graph Z (Qb_orig b₂)) (Xb b₂) (Yb b₂)).verts := by
      intro b₁ b₂ hlt
      refine disjoint_stripSubgraphs hSZ (hPl_b b₁) (hPl_b b₂) (hIso_b b₁) (hIso_b b₂) ?_ ?_
      · intro P₁ hP1 P₂ hP2
        rw [hQb_eq b₁] at hP1; rw [hQb_eq b₂] at hP2
        rcases List.mem_map.mp hP1 with ⟨q1, hq1, rfl⟩
        rcases List.mem_map.mp hP2 with ⟨q2, hq2, rfl⟩
        rcases List.mem_ofFn.mp hq1 with ⟨i1, rfl⟩
        rcases List.mem_ofFn.mp hq2 with ⟨i2, rfl⟩
        have hne : (idxB b₁ i1).1 ≠ (idxB b₂ i2).1 := by
          dsimp only [idxB]
          have : (b₁.1 + 1) * n ≤ b₂.1 * n := Nat.mul_le_mul_right n (by wr_omega)
          have : b₁.1 * n + n = (b₁.1 + 1) * n := by ring
          have := i1.2; wr_omega
        have hTlen : (canonicalLiftTx S.graph Z Qall_orig).paths.length = Qall_orig.paths.length := by
          simp [canonicalLiftTx]
        have hdisj := hPl.1.2.1 ⟨(idxB b₁ i1).1, hTlen.symm ▸ (idxB b₁ i1).2⟩
          ⟨(idxB b₂ i2).1, hTlen.symm ▸ (idxB b₂ i2).2⟩
          (fun h => hne (by simpa using congrArg Fin.val h))
        rw [Set.disjoint_left]
        intro v hv1 hv2
        exact hdisj v (by simpa [canonicalLiftTx, canonicalLiftPath] using hv1)
          (by simpa [canonicalLiftTx, canonicalLiftPath] using hv2)
      · have hidx_lt : idxB b₁ ⟨n - 1, by wr_omega⟩ < idxB b₂ ⟨0, by wr_omega⟩ := by
          refine Fin.mk_lt_mk.mpr ?_
          dsimp only [idxB]
          have : (b₁.1 + 1) * n ≤ b₂.1 * n := Nat.mul_le_mul_right n (by wr_omega)
          have : b₁.1 * n + n = (b₁.1 + 1) * n := by ring
          wr_omega
        have hx_sep : Xall.idxOf Qall_orig.paths[idxB b₁ ⟨n - 1, by wr_omega⟩].first <
            Xall.idxOf Qall_orig.paths[idxB b₂ ⟨0, by wr_omega⟩].first := hmonoX hidx_lt
        have hy_sep : Yall.idxOf Qall_orig.paths[idxB b₂ ⟨0, by wr_omega⟩].last <
            Yall.idxOf Qall_orig.paths[idxB b₁ ⟨n - 1, by wr_omega⟩].last := hantiY hidx_lt
        have hXb1_iff := (hblk b₁).2.2.2.2.2.2.2.2.2.1
        have hXb2_iff := (hblk b₂).2.2.2.2.2.2.2.2.2.1
        have hYb1_iff := (hblk b₁).2.2.2.2.2.2.2.2.2.2.1
        have hYb2_iff := (hblk b₂).2.2.2.2.2.2.2.2.2.2.1
        rw [Set.disjoint_left]
        intro v hv1 hv2
        rcases hv1 with hvX1 | hvY1 <;> rcases hv2 with hvX2 | hvY2
        · dsimp only [Xb] at hvX1 hvX2; rw [hPlo_eq, hPhi_eq] at hvX1 hvX2
          have hvX : v ∈ Xall := (subSlice_sublist Xall _ _).subset hvX1
          have h1 := ((hXb1_iff v hvX).mp hvX1).2
          have h2 := ((hXb2_iff v hvX).mp hvX2).1; wr_omega
        · exact Set.disjoint_left.mp hPl.2.2.2.2.1
            ((subSlice_sublist Xall _ _).subset hvX1) ((subSlice_sublist Yall _ _).subset hvY2)
        · exact Set.disjoint_left.mp hPl.2.2.2.2.1
            ((subSlice_sublist Xall _ _).subset hvX2) ((subSlice_sublist Yall _ _).subset hvY1)
        · dsimp only [Yb] at hvY1 hvY2; rw [hPlo_eq, hPhi_eq] at hvY1 hvY2
          have hvY : v ∈ Yall := (subSlice_sublist Yall _ _).subset hvY1
          have h1 := ((hYb1_iff v hvY).mp hvY1).1
          have h2 := ((hYb2_iff v hvY).mp hvY2).2; wr_omega
    intro b₁ b₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_disj b₁ b₂ hlt
    · exact (hlt_disj b₂ b₁ hgt).symm
  obtain ⟨b, hb_miss⟩ := guard_avoidance_pigeonhole hS hZ_le_z
    (fun b => canonicalLiftTx S.graph Z (Qb_orig b)) Xb Yb hPl_b hIso_b hQdisj
    guards hguards_p hguards_disj
    (fun g hg b q hq => by
      rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      have hsub : (Qb_orig b).paths.Sublist Qall_orig.paths :=
        (List.take_sublist _ _).trans (List.drop_sublist _ _)
      obtain ⟨p₀, hp₀, hveq⟩ := hQall_orig q0 (hsub.subset hq0)
      rw [Set.disjoint_left]
      intro v hvg hvq
      have hvq0 : v ∈ q0.verts := hvq
      have hvp0 : v ∈ p₀.verts := hveq.elim (fun h => h ▸ hvq0) (fun h => List.mem_reverse.mp (h ▸ hvq0))
      exact Set.disjoint_left.mp (hguards_miss_P g hg p₀ hp₀) hvg hvp0)
    (fun g hg b => by
      have hout := hguards_ends_out g hg
      have hXsub : Xb b ⊆ X := ((subSlice_sublist Xall _ _).trans hXall_sub).subset
      have hYsub : Yb b ⊆ Y := ((subSlice_sublist Yall _ _).trans hYall_sub).subset
      exact ⟨fun h => hout.1 (hXsub h), fun h => hout.2.1 (hYsub h),
             fun h => hout.2.2.1 (hXsub h), fun h => hout.2.2.2 (hYsub h)⟩)
  exact ⟨b, hb_miss⟩

/-! ## 4. Lifting `canonicalLiftTx` from `deleteVertsSociety S Z₁` to `deleteVertsSociety S Z₂` -/

/-- Deleting additional vertices `Z₂ ⊇ Z₁` disjoint from `Q_orig` preserves planarity, isolation,
and flatness of `canonicalLiftTx S.graph Z₂ Q_orig`. -/
theorem sc_canonical_deleteVerts_preserves_flat_and_isolated {S : Society} (hS : S.IsValid)
    {Z₁ Z₂ : Finset ℕ} (hZsub : Z₁ ⊆ Z₂)
    {Q_orig : Transaction} {XQ YQ : List ℕ}
    (hQpaths : ∀ q ∈ Q_orig.paths, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hnoZ2 : ∀ q ∈ Q_orig.paths, ∀ v ∈ q.verts, v ∉ Z₂)
    (hQ : IsPlanarWithSegments (deleteVertsSociety S Z₁) (canonicalLiftTx S.graph Z₁ Q_orig) XQ YQ)
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z₁) (canonicalLiftTx S.graph Z₁ Q_orig) XQ YQ)
    (hFlat : IsFlatTransaction (deleteVertsSociety S Z₁) (canonicalLiftTx S.graph Z₁ Q_orig) XQ YQ) :
    IsPlanarWithSegments (deleteVertsSociety S Z₂) (canonicalLiftTx S.graph Z₂ Q_orig) XQ YQ ∧
    IsIsolatedTransaction (deleteVertsSociety S Z₂) (canonicalLiftTx S.graph Z₂ Q_orig) XQ YQ ∧
    IsFlatTransaction (deleteVertsSociety S Z₂) (canonicalLiftTx S.graph Z₂ Q_orig) XQ YQ := by
  let S₁ := deleteVertsSociety S Z₁
  let S₂ := deleteVertsSociety S Z₂
  let Q := canonicalLiftTx S.graph Z₁ Q_orig
  let Q' := canonicalLiftTx S.graph Z₂ Q_orig
  have hS₁ : S₁.IsValid := deleteVertsSociety_isValid hS Z₁
  have hS₂ : S₂.IsValid := deleteVertsSociety_isValid hS Z₂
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
  have hQlen : Q.paths.length = Q_orig.paths.length := by simp [Q, canonicalLiftTx]
  have hQ'len : Q'.paths.length = Q_orig.paths.length := by simp [Q', canonicalLiftTx]
  have hlift_path : ∀ q ∈ Q_orig.paths,
      (canonicalLiftPath S.graph Z₂ q).IsPathIn S₂.graph {v | v < S₂.graph.n} {e | e < S₂.graph.m} ∧
      ∀ (k : Fin (canonicalLiftPath S.graph Z₂ q).edges.length),
        ∃ (h2 : (canonicalLiftPath S.graph Z₂ q).edges[k] < S₂.graph.m)
          (h1 : (canonicalLiftPath S.graph Z₁ q).edges[k.1]'(by simpa [canonicalLiftPath] using k.2) < S₁.graph.m),
          S₂.graph.edge ⟨(canonicalLiftPath S.graph Z₂ q).edges[k], h2⟩ =
          S₁.graph.edge ⟨(canonicalLiftPath S.graph Z₁ q).edges[k.1]'(by simpa [canonicalLiftPath] using k.2), h1⟩ := by
    intro q hq
    have hqp := hQpaths q hq
    have hnoZ2q := hnoZ2 q hq
    have hnoZ1q : ∀ v ∈ q.verts, v ∉ Z₁ := fun v hv hz => hnoZ2q v hv (hZsub hz)
    have hmiss : ∀ (k : Fin q.edges.length),
        edgeMissesZ S.graph Z₂ q.edges[k] = true ∧ edgeMissesZ S.graph Z₁ q.edges[k] = true := by
      intro k
      obtain ⟨hlt, _, hjo⟩ := hqp.2.2.2.2 k
      have hv1 : q.verts.getD k.1 0 ∈ q.verts := by
        have : k.1 < q.verts.length := by have := hqp.2.2.1; wr_omega
        rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem this
      have hv2 : q.verts.getD (k.1 + 1) 0 ∈ q.verts := by
        have : k.1 + 1 < q.verts.length := by have := hqp.2.2.1; wr_omega
        rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem this
      have h12 : (S.graph.edge ⟨q.edges[k], hlt⟩).1 ∉ Z₂ ∧ (S.graph.edge ⟨q.edges[k], hlt⟩).2 ∉ Z₂ := by
        rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨ha ▸ hnoZ2q _ hv1, hb ▸ hnoZ2q _ hv2⟩
        · exact ⟨ha ▸ hnoZ2q _ hv2, hb ▸ hnoZ2q _ hv1⟩
      have hedge_get : S.graph.edges.getD q.edges[k] (0, 0) = S.graph.edge ⟨q.edges[k], hlt⟩ :=
        List.getD_eq_getElem _ _ hlt
      constructor
      · simp only [edgeMissesZ, hedge_get, decide_eq_true_eq]
        exact ⟨hlt, h12.1, h12.2⟩
      · simp only [edgeMissesZ, hedge_get, decide_eq_true_eq]
        exact ⟨hlt, fun h => h12.1 (hZsub h), fun h => h12.2 (hZsub h)⟩
    refine ⟨⟨hqp.1, hqp.2.1, by simp [canonicalLiftPath, hqp.2.2.1], hqp.2.2.2.1, fun ⟨k, hk⟩ => ?_⟩, fun ⟨k, hk⟩ => ?_⟩
    · have hk' : k < q.edges.length := by simpa [canonicalLiftPath] using hk
      obtain ⟨hlt, _, hjo⟩ := hqp.2.2.2.2 ⟨k, hk'⟩
      have hm2 := (hmiss ⟨k, hk'⟩).1
      have he_eq : (canonicalLiftPath S.graph Z₂ q).edges[k]'hk = delEdgeNewId S.graph Z₂ (q.edges[k]'hk') := by
        simp [canonicalLiftPath]
      have hlt2 : delEdgeNewId S.graph Z₂ (q.edges[k]'hk') < S₂.graph.m := delEdgeNewId_lt hlt hm2
      refine ⟨he_eq ▸ hlt2, he_eq ▸ hlt2, ?_⟩
      have hedge : S₂.graph.edge ⟨(canonicalLiftPath S.graph Z₂ q).edges[k]'hk, he_eq ▸ hlt2⟩ =
          S.graph.edge ⟨q.edges[k]'hk', hlt⟩ := by
        have := deleteVertsGraph_edge_delEdgeNewId hlt hm2
        dsimp only [S₂, deleteVertsSociety]; simpa [he_eq] using this
      change Joins _ (q.verts.getD k 0) (q.verts.getD (k + 1) 0)
      simp only [Fin.getElem_fin]; rw [hedge]; exact hjo
    · have hk' : k < q.edges.length := by simpa [canonicalLiftPath] using hk
      obtain ⟨hlt, _, _⟩ := hqp.2.2.2.2 ⟨k, hk'⟩
      obtain ⟨hm2, hm1⟩ := hmiss ⟨k, hk'⟩
      have he2 : (canonicalLiftPath S.graph Z₂ q).edges[k]'hk = delEdgeNewId S.graph Z₂ (q.edges[k]'hk') := by
        simp [canonicalLiftPath]
      have he1 : (canonicalLiftPath S.graph Z₁ q).edges[k]'(by simpa [canonicalLiftPath] using hk') =
          delEdgeNewId S.graph Z₁ (q.edges[k]'hk') := by simp [canonicalLiftPath]
      have hlt2 := delEdgeNewId_lt hlt hm2
      have hlt1 := delEdgeNewId_lt hlt hm1
      refine ⟨he2 ▸ hlt2, he1 ▸ hlt1, ?_⟩
      have h2 := deleteVertsGraph_edge_delEdgeNewId hlt hm2
      have h1 := deleteVertsGraph_edge_delEdgeNewId hlt hm1
      have h2' : S₂.graph.edge ⟨(canonicalLiftPath S.graph Z₂ q).edges[k]'hk, he2 ▸ hlt2⟩ = S.graph.edge ⟨q.edges[k]'hk', hlt⟩ := by
        dsimp only [S₂, deleteVertsSociety]; simpa [he2] using h2
      have h1' : S₁.graph.edge ⟨(canonicalLiftPath S.graph Z₁ q).edges[k]'(by simpa [canonicalLiftPath] using hk'), he1 ▸ hlt1⟩ =
          S.graph.edge ⟨q.edges[k]'hk', hlt⟩ := by
        dsimp only [S₁, deleteVertsSociety]; simpa [he1] using h1
      exact h2'.trans h1'.symm
  have hQpos : 0 < Q.paths.length := hQ.2.1
  have hQ'planar : IsPlanarWithSegments S₂ Q' XQ YQ := by
    obtain ⟨A, B, hA, hB, hAB, hendsAB⟩ := hQ.1.2.2
    have hQlen' : Q'.paths.length = Q.paths.length := by wr_omega
    refine ⟨⟨fun P' hP' => by
      rcases List.mem_map.mp hP' with ⟨q, hq, rfl⟩
      have h1 := (hlift_path q hq).1
      have h2 := (hQ.1.1 (canonicalLiftPath S.graph Z₁ q) (List.mem_map.mpr ⟨q, hq, rfl⟩)).2
      exact ⟨h1, h2⟩,
      fun i j hij v hv1 hv2 => by
        have hi : i.1 < Q.paths.length := by wr_omega
        have hj : j.1 < Q.paths.length := by wr_omega
        have hne : (⟨i.1, hi⟩ : Fin Q.paths.length) ≠ ⟨j.1, hj⟩ := fun h =>
          hij (Fin.ext (by simpa using congrArg Fin.val h))
        have hv1' : v ∈ (Q.paths[i.1]'hi).verts := by
          have heq : (Q'.paths[i.1]'i.2).verts = (Q.paths[i.1]'hi).verts := by
            simp only [Q, Q', canonicalLiftTx, canonicalLiftPath, List.getElem_map]
          exact heq ▸ hv1
        have hv2' : v ∈ (Q.paths[j.1]'hj).verts := by
          have heq : (Q'.paths[j.1]'j.2).verts = (Q.paths[j.1]'hj).verts := by
            simp only [Q, Q', canonicalLiftTx, canonicalLiftPath, List.getElem_map]
          exact heq ▸ hv2
        exact hQ.1.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne v hv1' hv2',
      ⟨A, B, hA, hB, hAB, fun P' hP' => by
        rcases List.mem_map.mp hP' with ⟨q, hq, rfl⟩
        exact hendsAB (canonicalLiftPath S.graph Z₁ q) (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩⟩,
      by wr_omega, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2.1, ?_⟩
    obtain ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩ := hQ.2.2.2.2.2.2
    have hxs' : xs.length = Q.paths.length := hxs
    have hys' : ys.length = Q.paths.length := hys
    refine ⟨xs, ys, by wr_omega, by wr_omega, fun i => ?_, hsubX, hsubY⟩
    have hi : i.1 < Q.paths.length := by wr_omega
    have hveq : (Q'.paths[i.1]'i.2).verts = (Q.paths[i.1]'hi).verts := by
      simp only [Q, Q', canonicalLiftTx, canonicalLiftPath, List.getElem_map]
    have hfeq : (Q'.paths[i.1]'i.2).first = (Q.paths[i.1]'hi).first := by
      simp only [Path.first, hveq]
    have hleq : (Q'.paths[i.1]'i.2).last = (Q.paths[i.1]'hi).last := by
      simp only [Path.last, hveq]
    simpa only [Fin.getElem_fin, hfeq, hleq] using hends ⟨i.1, hi⟩
  have hmem_paths_iff : ∀ v, (∃ P' ∈ Q'.paths, v ∈ P'.verts) ↔ (∃ P ∈ Q.paths, v ∈ P.verts) := by
    intro v; simp [Q, Q', canonicalLiftTx, canonicalLiftPath]
  have hH_eq : (stripBaseH S₂ Q').verts = (stripBaseH S₁ Q).verts := by
    ext v; unfold stripBaseH unionPaths
    simp only [Set.mem_union, Set.mem_ofPred_eq, hmem_paths_iff]; rfl
  have hH'_eq : (stripBaseH' Q' XQ YQ).verts = (stripBaseH' Q XQ YQ).verts := by
    ext v; unfold stripBaseH' unionPaths
    simp only [Set.mem_union, Set.mem_ofPred_eq, hmem_paths_iff]
  have hbd_eq : boundaryPathsVerts Q' = boundaryPathsVerts Q := by
    ext v; unfold boundaryPathsVerts
    have hpos : 0 < Q_orig.paths.length := by wr_omega
    have hne1 : Q.paths ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    have hne2 : Q'.paths ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    rw [List.head?_eq_some_head hne2, List.head_eq_getElem_zero,
        List.getLast?_eq_getLast_of_ne_nil hne2, List.getLast_eq_getElem,
        List.head?_eq_some_head hne1, List.head_eq_getElem_zero,
        List.getLast?_eq_getLast_of_ne_nil hne1, List.getLast_eq_getElem]
    simp only [Option.mem_def, Option.some.injEq, Set.mem_ofPred_eq, exists_eq_left']
    simp [Q, Q', canonicalLiftTx, canonicalLiftPath]
  have hcore_eq : stripInnerCore Q' XQ YQ = stripInnerCore Q XQ YQ := by
    ext v; simp only [stripInnerCore, Set.mem_sdiff, hH'_eq, hbd_eq]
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
  have hstrip1_inter_H : ∀ v, v ∈ (stripSubgraph S₁ Q XQ YQ).verts → v ∈ (stripBaseH S₁ Q).verts →
      v ∈ (stripBaseH' Q XQ YQ).verts := by
    intro v hvSt hvH
    rcases hvSt with hvH' | ⟨_, _, _, hvNotDel⟩
    · exact hvH'
    · by_contra hnot; exact hvNotDel ⟨hvH, hnot⟩
  have hchords2 : ∀ (j : Fin S₂.graph.m) (u v : ℕ), Joins (S₂.graph.edge j) u v →
      u ∈ stripInnerCore Q' XQ YQ → v ∈ (stripBaseH S₂ Q').verts → v ∈ (stripBaseH' Q' XQ YQ).verts := by
    intro j u v hjo huCore hvH
    obtain ⟨i, hi⟩ := hedge_21 j
    rw [hcore_eq] at huCore
    have hvSt1 : v ∈ (stripSubgraph S₁ Q XQ YQ).verts :=
      hIso i u v (hi.symm ▸ hjo) ⟨Or.inl huCore.1, huCore.2⟩
    exact hH'_eq.symm ▸ hstrip1_inter_H v hvSt1 (hH_eq ▸ hvH)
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
        have hx_notH1 : x ∉ (stripBaseH S₁ Q).verts :=
          (sameOffComp_lt_and_notMem (G := S₁.graph) (hc_lt : c < S₁.graph.n) (hH_eq ▸ hc_out) hcx1).2
        have hx_notBd : x ∉ boundaryPathsVerts Q := fun hbd => by
          rcases hbd with ⟨P, hPh, hxP⟩ | ⟨P, hPl, hxP⟩
          · exact hx_notH1 (Or.inl ⟨P, List.mem_of_head? hPh, hxP⟩)
          · exact hx_notH1 (Or.inl ⟨P, List.mem_of_getLast? hPl, hxP⟩)
        have hx_St1 : x ∈ (stripSubgraph S₁ Q XQ YQ).verts :=
          Or.inr ⟨compBridge S₁.graph (stripBaseH S₁ Q) c, hB1, Or.inl hcx1, fun h => hx_notH1 h.1⟩
        have hw_St1 : w ∈ (stripSubgraph S₁ Q XQ YQ).verts := hIso i x w (hi.symm ▸ hjo) ⟨hx_St1, hx_notBd⟩
        exact hH'_eq.symm ▸ hstrip1_inter_H w hw_St1 (hH_eq ▸ hwH)
  have hstrip_edge_21 : ∀ e ∈ (stripSubgraph S₂ Q' XQ YQ).edges, ∃ h2 : e < S₂.graph.m,
      ∃ e₁ ∈ (stripSubgraph S₁ Q XQ YQ).edges, ∃ h1 : e₁ < S₁.graph.m,
        S₁.graph.edge ⟨e₁, h1⟩ = S₂.graph.edge ⟨e, h2⟩ := by
    intro e he
    have hsub2 := stripSubgraph_isSubgraphOf hS₂ hQ'planar
    have h2 : e < S₂.graph.m := (hsub2.2 e he).1
    rcases he with ⟨P', hP', heP'⟩ | ⟨B, hB, heB, heNoDel⟩
    · rcases List.mem_map.mp hP' with ⟨q, hq, rfl⟩
      rcases List.mem_iff_getElem.mp heP' with ⟨k, hk, rfl⟩
      obtain ⟨h2', h1', heq⟩ := (hlift_path q hq).2 ⟨k, hk⟩
      exact ⟨h2, (canonicalLiftPath S.graph Z₁ q).edges[k]'(by simpa [canonicalLiftPath] using hk),
        Or.inl ⟨canonicalLiftPath S.graph Z₁ q, List.mem_map.mpr ⟨q, hq, rfl⟩, List.getElem_mem _⟩,
        h1', heq.symm⟩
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
  have hQ'Flat : IsFlatTransaction S₂ Q' XQ YQ := by
    classical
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
  exact ⟨hQ'planar, hQ'Iso, hQ'Flat⟩

/-! ## 5. Surviving-paths substrip for `stripCutsTwo` -/

private lemma filter_eq_map_finRange {α : Type*} (l : List α) (p : α → Bool) :
    l.filter p = ((List.finRange l.length).filter fun i => p l[i]).map (fun i => l[i]) := by
  have h1 : l = (List.finRange l.length).map (fun i => l[i]) :=
    List.ext_getElem (by simp) fun k hk1 hk2 => by simp
  have h2 : ∀ (xs : List (Fin l.length)) (f : Fin l.length → α) (q : α → Bool),
      (xs.map f).filter q = (xs.filter (fun x => q (f x))).map f := by
    intro xs f q
    induction xs with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.filter_cons]; cases q (f a) <;> simp [ih]
  conv_lhs => rw [h1]
  exact h2 (List.finRange l.length) (fun i : Fin l.length => l[i]) p

private lemma filter_eq_ofFn_orderEmb {α : Type*} (l : List α) (p : α → Bool) :
    let surv : Finset (Fin l.length) := Finset.univ.filter fun i => p l[i] = true
    l.filter p = List.ofFn fun j : Fin surv.card => l[surv.orderEmbOfFin rfl j] := by
  intro surv
  rw [filter_eq_map_finRange l p]
  have hfr_eq : (List.finRange l.length).filter (fun i => p l[i]) = surv.sort (· ≤ ·) := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) ?_ (surv.pairwise_sort (· ≤ ·)) ?_
    · exact List.Pairwise.filter _ (by
        have : List.Pairwise (· < ·) (List.finRange l.length) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simpa using hij
        exact this.imp le_of_lt)
    · refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (surv.sort_nodup _)).mpr fun i => ?_
      simp [surv, Finset.mem_sort]
  rw [hfr_eq]
  refine List.ext_getElem (by simp [Finset.length_sort]) fun k hk1 hk2 => ?_
  simp only [List.getElem_map, List.getElem_ofFn, Finset.orderEmbOfFin_apply, Fin.getElem_fin]

/-- For `Qall_orig` of length `w' = (z + 1) * n + z` (`n ≥ 2`) in `deleteVertsSociety S Zk` with
`Zk ⊆ Z` and `|Z| ≤ z`, the deterministic Word-RAM subsequence `Q_orig := ⟨survivingPaths Qall_orig.paths M_Z n⟩`
has length `n`, avoids `Z`, and yields an isolated flat substrip in `deleteVertsSociety S Z`. -/
theorem sc_surviving_paths_substrip {S : Society} (hS : S.IsValid)
    {Zk Z : Finset ℕ} (hZk_sub : Zk ⊆ Z) {M_Z : List ℕ}
    (hMZlen : M_Z.length = S.graph.n) (hMZset : Wram.markSet M_Z = (Z : Set ℕ))
    {z n : ℕ} (hn : 2 ≤ n) (hZ_le_z : Z.card ≤ z)
    {P Qall_orig : Transaction} {X Y Xall Yall : List ℕ}
    (hXall_sub : Xall.Sublist X) (hYall_sub : Yall.Sublist Y)
    (hQall_len : (z + 1) * n + z ≤ Qall_orig.paths.length)
    (hQall_paths : ∀ q ∈ Qall_orig.paths, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQall_orig : ∀ q ∈ Qall_orig.paths, ∃ p₀ ∈ P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse)
    (hPl : IsPlanarWithSegments (deleteVertsSociety S Zk) (canonicalLiftTx S.graph Zk Qall_orig) Xall Yall)
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Zk) (canonicalLiftTx S.graph Zk Qall_orig) Xall Yall)
    (hFlat : IsFlatTransaction (deleteVertsSociety S Zk) (canonicalLiftTx S.graph Zk Qall_orig) Xall Yall)
    (hends : ∀ i : Fin Qall_orig.paths.length, Qall_orig.paths[i].first ∈ Xall ∧ Qall_orig.paths[i].last ∈ Yall)
    (hmonoX : StrictMono fun i : Fin Qall_orig.paths.length => Xall.idxOf Qall_orig.paths[i].first)
    (hantiY : StrictAnti fun i : Fin Qall_orig.paths.length => Yall.idxOf Qall_orig.paths[i].last) :
    let SZ := deleteVertsSociety S Z
    let Q_orig : Transaction := ⟨survivingPaths Qall_orig.paths M_Z n⟩
    let Q := canonicalLiftTx S.graph Z Q_orig
    let Plo := Q_orig.paths.getD 0 ⟨[], []⟩
    let Phi := Q_orig.paths.getD (n - 1) ⟨[], []⟩
    let XQ := subSlice Xall (Xall.idxOf Plo.first) (Xall.idxOf Phi.first)
    let YQ := subSlice Yall (Yall.idxOf Phi.last) (Yall.idxOf Plo.last)
    Q_orig.paths.length = n ∧
    Q_orig.encode.length ≤ Qall_orig.encode.length ∧
    (∀ q ∈ Q_orig.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < S.graph.n ∧ v ∉ Z) ∧
      (∀ e ∈ q.edges, e < S.graph.m) ∧
      q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
    (∀ q ∈ Q_orig.paths, ∃ p₀ ∈ P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
    Plo.first ∈ Xall ∧ Phi.first ∈ Xall ∧ Xall.idxOf Plo.first ≤ Xall.idxOf Phi.first ∧
    Phi.last ∈ Yall ∧ Plo.last ∈ Yall ∧ Yall.idxOf Phi.last ≤ Yall.idxOf Plo.last ∧
    XQ.Sublist X ∧ YQ.Sublist Y ∧ (XQ ++ YQ).Nodup ∧
    IsPlanarWithSegments SZ Q XQ YQ ∧
    IsIsolatedTransaction SZ Q XQ YQ ∧
    IsFlatTransaction SZ Q XQ YQ := by
  classical
  intro SZ Q_orig Q Plo Phi XQ YQ
  let surv : Finset (Fin Qall_orig.paths.length) :=
    Finset.univ.filter fun i => pathMissesMask Qall_orig.paths[i] M_Z = true
  let hit : Finset (Fin Qall_orig.paths.length) := Finset.univ \ surv
  have hmiss_iff : ∀ i : Fin Qall_orig.paths.length,
      pathMissesMask Qall_orig.paths[i] M_Z = true ↔ ∀ v ∈ Qall_orig.paths[i].verts, v ∉ Z := by
    intro i
    rw [pathMissesMask_eq_true_iff]
    constructor
    · intro hall v hv hvZ
      have hm : v ∈ Wram.markSet M_Z := hMZset.symm ▸ hvZ
      exact hm.2 (hall v hv)
    · intro hall v hv
      have hv_lt : v < S.graph.n := (hQall_paths _ (List.getElem_mem i.2)).2.2.2.1 v hv
      by_contra hnz
      exact hall v hv (Finset.mem_coe.mp (hMZset ▸ ⟨hMZlen.symm ▸ hv_lt, hnz⟩))
  have hhit_card : hit.card ≤ Z.card := by
    have hex : ∀ i ∈ hit, ∃ v ∈ Z, v ∈ Qall_orig.paths[i].verts := fun i hi => by
      have hns : i ∉ surv := (Finset.mem_sdiff.mp hi).2
      have hnot : ¬ (∀ v ∈ Qall_orig.paths[i].verts, v ∉ Z) := fun hall =>
        hns (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hmiss_iff i).mpr hall⟩)
      push Not at hnot
      rcases hnot with ⟨v, hv1, hv2⟩; exact ⟨v, hv2, hv1⟩
    let f : Fin Qall_orig.paths.length → ℕ := fun i =>
      if h : i ∈ hit then (hex i h).choose else 0
    refine Finset.card_le_card_of_injOn f (fun i hi => by
      have hi' : i ∈ hit := Finset.mem_coe.mp hi
      dsimp only [f]; rw [dite_eq_left hi']; exact (hex i hi').choose_spec.1) ?_
    intro i hi j hj heq
    have hi' : i ∈ hit := Finset.mem_coe.mp hi
    have hj' : j ∈ hit := Finset.mem_coe.mp hj
    dsimp only [f] at heq; rw [dite_eq_left hi', dite_eq_left hj'] at heq
    by_contra hne
    have hTlen : (canonicalLiftTx S.graph Zk Qall_orig).paths.length = Qall_orig.paths.length := by
      simp [canonicalLiftTx]
    have hv1 : (hex i hi').choose ∈ ((canonicalLiftTx S.graph Zk Qall_orig).paths[i.1]'(hTlen.symm ▸ i.2)).verts := by
      simpa [canonicalLiftTx, canonicalLiftPath] using (hex i hi').choose_spec.2
    have hv2 : (hex i hi').choose ∈ ((canonicalLiftTx S.graph Zk Qall_orig).paths[j.1]'(hTlen.symm ▸ j.2)).verts := by
      rw [heq]; simpa [canonicalLiftTx, canonicalLiftPath] using (hex j hj').choose_spec.2
    exact hPl.1.2.1 ⟨i.1, hTlen.symm ▸ i.2⟩ ⟨j.1, hTlen.symm ▸ j.2⟩
      (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) _ hv1 hv2
  have hsurv_card : n ≤ surv.card := by
    have h1 : surv.card + hit.card = Qall_orig.paths.length := by
      have hsub : surv ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      simpa [hit, Finset.card_univ, Fintype.card_fin, Nat.add_comm] using this
    have h2 : n ≤ (z + 1) * n := by
      calc n = 1 * n := (one_mul n).symm
        _ ≤ (z + 1) * n := Nat.mul_le_mul_right n (by wr_omega)
    wr_omega
  let emb : Fin surv.card ↪o Fin Qall_orig.paths.length := surv.orderEmbOfFin rfl
  let idx : Fin n → Fin Qall_orig.paths.length := fun i => emb ⟨i.1, by have := i.2; wr_omega⟩
  have hidx_mono : StrictMono idx := fun a b hab => emb.strictMono (Fin.mk_lt_mk.mpr hab)
  have hfilt_eq : Qall_orig.paths.filter (fun q => pathMissesMask q M_Z) =
      List.ofFn fun j : Fin surv.card => Qall_orig.paths[emb j] :=
    filter_eq_ofFn_orderEmb Qall_orig.paths (fun q => pathMissesMask q M_Z)
  have hQorig_eq : Q_orig = ⟨List.ofFn fun i : Fin n => Qall_orig.paths[idx i]⟩ := by
    dsimp only [Q_orig, survivingPaths]
    congr 1
    rw [hfilt_eq]
    refine List.ext_getElem (by simp; wr_omega) fun i hi1 hi2 => ?_
    simp [idx]
  have hQlen : Q_orig.paths.length = n := by rw [hQorig_eq]; simp
  have hQsub : Q_orig.paths.Sublist Qall_orig.paths :=
    (List.take_sublist _ _).trans (List.filter_sublist)
  have hQenc_le : Q_orig.encode.length ≤ Qall_orig.encode.length := by
    have hfm : ∀ {l₁ l₂ : List Path}, l₁.Sublist l₂ →
        (l₁.flatMap Path.encode).length ≤ (l₂.flatMap Path.encode).length := by
      intro l₁ l₂ hs
      induction hs with
      | slnil => simp
      | cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
      | cons_cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
    simp only [Transaction.encode, List.length_cons]
    have := hfm hQsub; wr_omega
  have hQnoZ : ∀ q ∈ Q_orig.paths, ∀ v ∈ q.verts, v ∉ Z := by
    intro q hq v hv
    rw [hQorig_eq] at hq
    rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
    have hmem_s : idx i ∈ surv := Finset.orderEmbOfFin_mem surv rfl ⟨i.1, by have := i.2; wr_omega⟩
    exact (hmiss_iff (idx i)).mp (Finset.mem_filter.mp hmem_s).2 v hv
  have hQprops : ∀ q ∈ Q_orig.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < S.graph.n ∧ v ∉ Z) ∧
      (∀ e ∈ q.edges, e < S.graph.m) ∧
      q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
    intro q hq
    have hp := hQall_paths q (hQsub.subset hq)
    refine ⟨hp.1, fun v hv => ⟨hp.2.2.2.1 v hv, hQnoZ q hq v hv⟩, fun e he => ?_, hp⟩
    rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
    exact (hp.2.2.2.2 ⟨k, hk⟩).1
  have hQorig_from_P : ∀ q ∈ Q_orig.paths, ∃ p₀ ∈ P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse :=
    fun q hq => hQall_orig q (hQsub.subset hq)
  have hPlo_eq : Plo = Qall_orig.paths[idx ⟨0, by wr_omega⟩] := by
    dsimp only [Plo]; rw [hQorig_eq, List.getD_eq_getElem _ _ (by simp; wr_omega)]; simp
  have hPhi_eq : Phi = Qall_orig.paths[idx ⟨n - 1, by wr_omega⟩] := by
    dsimp only [Phi]; rw [hQorig_eq, List.getD_eq_getElem _ _ (by simp; wr_omega)]; simp
  obtain ⟨hXQ_sub_a, hYQ_sub_a, hXYnd_a, hxL, hxR, hxLR, hyR, hyL, hyRL, _, _,
    hQpl_k, hQiso_k, hQfl_k, _⟩ :=
    sc_extract_substrip_oriented hS hPl hIso hFlat hends hmonoX hantiY hn idx hidx_mono
  have hXQ_eq : XQ = subSlice Xall (Xall.idxOf Qall_orig.paths[idx ⟨0, by wr_omega⟩].first)
      (Xall.idxOf Qall_orig.paths[idx ⟨n - 1, by wr_omega⟩].first) := by
    dsimp only [XQ]; rw [hPlo_eq, hPhi_eq]
  have hYQ_eq : YQ = subSlice Yall (Yall.idxOf Qall_orig.paths[idx ⟨n - 1, by wr_omega⟩].last)
      (Yall.idxOf Qall_orig.paths[idx ⟨0, by wr_omega⟩].last) := by
    dsimp only [YQ]; rw [hPlo_eq, hPhi_eq]
  rw [← hQorig_eq, ← hXQ_eq, ← hYQ_eq] at hQpl_k hQiso_k hQfl_k
  obtain ⟨hQpl_Z, hQiso_Z, hQfl_Z⟩ :=
    sc_canonical_deleteVerts_preserves_flat_and_isolated hS hZk_sub
      (fun q hq => (hQprops q hq).2.2.2) hQnoZ hQpl_k hQiso_k hQfl_k
  exact ⟨hQlen, hQenc_le, hQprops, hQorig_from_P,
    hPlo_eq ▸ hxL, hPhi_eq ▸ hxR, hPlo_eq ▸ hPhi_eq ▸ le_of_lt hxLR,
    hPhi_eq ▸ hyR, hPlo_eq ▸ hyL, hPlo_eq ▸ hPhi_eq ▸ le_of_lt hyRL,
    (hXQ_eq ▸ hXQ_sub_a).trans hXall_sub, (hYQ_eq ▸ hYQ_sub_a).trans hYall_sub,
    hXQ_eq ▸ hYQ_eq ▸ hXYnd_a, hQpl_Z, hQiso_Z, hQfl_Z⟩

end

end MinorDecomp.Wall
