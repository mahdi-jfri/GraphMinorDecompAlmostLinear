module

public import MinorDecomp.Wall.OrthTrans
public import MinorDecomp.Wall.BlockSubtrans
public import MinorDecomp.Wall.NonIsolatedHelpers
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Geometric disjointness helpers for `[GSW, Lemma 7.1]` (`FlatTransaction`)

Extracts the standalone path, strip, and cycle-arc disjointness lemmas used to assemble the
`c = (p - 3) * (p - 4) / 2` pairwise vertex-disjoint crossed blocks in
`MinorDecomp/Wall/FlatTransaction.lean`.
-/

namespace MinorDecomp

namespace Wall

public section

lemma ft_path_verts_zero {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  have h0 : ∀ (l : List ℕ) (hl : l ≠ []), l[0]'(List.length_pos_of_ne_nil hl) = l.headD 0 :=
    fun l hl => by cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl
  exact h0 P.verts hne

lemma ft_mem_pathInner_iff {α : Type*} [DecidableEq α] {J : List α} (hnd : J.Nodup)
    {u v : α} (hh : J.head? = some u) (ht : J.getLast? = some v) (x : α) :
    x ∈ pathInner J ↔ x ∈ J ∧ x ≠ u ∧ x ≠ v := by
  unfold pathInner
  have hne : J ≠ [] := by intro h; rw [h] at hh; simp at hh
  have h0 : J[0]'(List.length_pos_of_ne_nil hne) = u := by
    rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero] at hh; exact Option.some.inj hh
  have hl : J[J.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = v := by
    rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem] at ht; exact Option.some.inj ht
  constructor
  · intro hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    rw [List.length_dropLast, List.length_tail] at hi
    rw [List.getElem_dropLast, List.getElem_tail]
    have hlt : i + 1 < J.length := by omega
    refine ⟨List.getElem_mem hlt, ?_, ?_⟩
    · intro heq; rw [← h0] at heq; have := (hnd.getElem_inj_iff).mp heq; omega
    · intro heq; rw [← hl] at heq; have := (hnd.getElem_inj_iff).mp heq; omega
  · rintro ⟨hx, hxu, hxv⟩
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hxu (by subst h; exact h0)
    have hkl : k + 1 < J.length := by
      by_contra hge
      exact hxv (by rw [← hl]; congr 1; omega)
    rw [List.mem_iff_getElem]
    refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega

lemma ft_shortcut_walk {G : SimpleGraph ℕ} :
    ∀ (W : List ℕ), W ≠ [] →
      (∀ k (hk : k + 1 < W.length), G.Adj (W[k]'(by omega)) (W[k + 1]'hk)) →
      ∃ L : List ℕ, IsSimplePath G L ∧ L.head? = W.head? ∧ L.getLast? = W.getLast? ∧
        ∀ x ∈ L, x ∈ W := fun W hne hadj => by
  obtain ⟨L, h1, h2, h3, h4, _⟩ := shortcut_walk_list W hne hadj
  exact ⟨L, h1, h2, h3, h4⟩

lemma ft_simplePath_walk_between {G : SimpleGraph ℕ} {L : List ℕ}
    (hL : IsSimplePath G L) {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    ∃ Q : List ℕ, IsSimplePath G Q ∧ Q.head? = some (L[i]'hi) ∧ Q.getLast? = some (L[j]'hj) ∧
      ∀ x ∈ Q, ∃ (k : ℕ) (hk : k < L.length), min i j ≤ k ∧ k ≤ max i j ∧ L[k]'hk = x := by
  have hmk : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < L.length),
      ∃ Q : List ℕ, IsSimplePath G Q ∧ Q.head? = some (L[a]'(by omega)) ∧ Q.getLast? = some (L[b]'hb) ∧
        ∀ x ∈ Q, ∃ (k : ℕ) (hk : k < L.length), a ≤ k ∧ k ≤ b ∧ L[k]'hk = x := by
    intro a b hab hb
    let Q : List ℕ := List.ofFn fun d : Fin (b - a + 1) => L[a + d.1]'(by omega)
    have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by simp [Q])
    refine ⟨Q, ⟨hQne, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]; intro x y hxy; have := (hL.2.1.getElem_inj_iff).mp hxy; exact Fin.ext (by omega)
    · intro k hk; simp only [Q, List.length_ofFn] at hk; simp only [Q, List.getElem_ofFn]
      have hidx : a + (k + 1) = a + k + 1 := by omega
      simpa only [hidx] using hL.2.2 (a + k) (by omega)
    · rw [List.head?_eq_some_head hQne, List.head_eq_getElem_zero]; simp [Q]
    · rw [List.getLast?_eq_getLast_of_ne_nil hQne, List.getLast_eq_getElem]
      simp only [Q, List.length_ofFn, List.getElem_ofFn]; congr 2; omega
    · intro x hx; simp only [Q, List.mem_ofFn] at hx; rcases hx with ⟨⟨d, hd⟩, rfl⟩
      exact ⟨a + d, by omega, by omega, by omega, rfl⟩
  by_cases hij : i ≤ j
  · obtain ⟨Q, h1, h2, h3, h4⟩ := hmk i j hij hj
    exact ⟨Q, h1, h2, h3, fun x hx => by
      rcases h4 x hx with ⟨k, hk, ha, hb, heq⟩; exact ⟨k, hk, by omega, by omega, heq⟩⟩
  · obtain ⟨Q, hQp, hQh, hQt, hQsub⟩ := hmk j i (by omega) hi
    have hrev : IsSimplePath G Q.reverse := by
      refine ⟨by simpa using hQp.1, List.nodup_reverse.mpr hQp.2.1, fun k hk => ?_⟩
      rw [List.length_reverse] at hk; rw [List.getElem_reverse, List.getElem_reverse]
      have h1 : Q.length - 1 - (k + 1) + 1 = Q.length - 1 - k := by omega
      have hadj : G.Adj (Q[Q.length - 1 - (k + 1)]'(by omega)) (Q[Q.length - 1 - k]'(by omega)) := by
        simpa only [h1] using hQp.2.2 (Q.length - 1 - (k + 1)) (by omega)
      exact hadj.symm
    exact ⟨Q.reverse, hrev, by rw [List.head?_reverse, hQt], by rw [List.getLast?_reverse, hQh],
      fun x hx => by
        rcases hQsub x (List.mem_reverse.mp hx) with ⟨k, hk, ha, hb, heq⟩
        exact ⟨k, hk, by omega, by omega, heq⟩⟩

lemma ft_innerHVerts_disj_col {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (c1 c2 : Fin w) (hne' : c1 ≠ c2) :
    ∀ x ∈ D.innerHVerts c1, x ∉ (D.pO c2).verts ∧ x ∉ D.innerHVerts c2 := by
  intro x hx1
  let r0 : Fin s := ⟨0, hs⟩
  have hnd : ((D.ringCyc r0).verts.rotate (D.rot r0)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have harc_disj : ∀ (q₁ q₂ : Fin (2 * w)), q₁ ≠ q₂ → ∀ y ∈ D.ring0Arc q₁, y ∉ D.ring0Arc q₂ := by
    intro q₁ q₂ hne_q y h1 h2
    unfold OrthTransData.ring0Arc at h1 h2; simp only [List.mem_ofFn] at h1 h2
    rcases h1 with ⟨⟨d1, hd1⟩, rfl⟩; rcases h2 with ⟨⟨d2, hd2⟩, heq⟩
    have hteq := (hnd.getElem_inj_iff).mp heq.symm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_q) with hlt | hgt
    · have hq1 : q₁.1 + 1 < 2 * w := by have := q₂.2; omega
      rw [dite_eq_left hq1] at hd1
      have hle : D.cLo ⟨0, hs⟩ ⟨q₁.1 + 1, hq1⟩ ≤ D.cLo ⟨0, hs⟩ q₂ := by
        by_cases h : q₁.1 + 1 = q₂.1
        · have : (⟨q₁.1 + 1, hq1⟩ : Fin (2 * w)) = q₂ := Fin.ext h; rw [this]
        · have := D.hc_strict ⟨0, hs⟩ (show (⟨q₁.1 + 1, hq1⟩ : Fin (2 * w)) < q₂ from Fin.mk_lt_mk.mpr (by omega))
          have := (D.hc_bounds ⟨0, hs⟩ ⟨q₁.1 + 1, hq1⟩).1; omega
      have hpos : D.cLo ⟨0, hs⟩ q₁ < D.cLo ⟨0, hs⟩ ⟨q₁.1 + 1, hq1⟩ := by
        have := D.hc_strict ⟨0, hs⟩ (show q₁ < ⟨q₁.1 + 1, hq1⟩ from Fin.mk_lt_mk.mpr (by omega))
        have := (D.hc_bounds ⟨0, hs⟩ q₁).1; omega
      dsimp only [r0, Fin.val_cast] at *; omega
    · have hq2 : q₂.1 + 1 < 2 * w := by have := q₁.2; omega
      rw [dite_eq_left hq2] at hd2
      have hle : D.cLo ⟨0, hs⟩ ⟨q₂.1 + 1, hq2⟩ ≤ D.cLo ⟨0, hs⟩ q₁ := by
        by_cases h : q₂.1 + 1 = q₁.1
        · have : (⟨q₂.1 + 1, hq2⟩ : Fin (2 * w)) = q₁ := Fin.ext h; rw [this]
        · have := D.hc_strict ⟨0, hs⟩ (show (⟨q₂.1 + 1, hq2⟩ : Fin (2 * w)) < q₁ from Fin.mk_lt_mk.mpr (by omega))
          have := (D.hc_bounds ⟨0, hs⟩ ⟨q₂.1 + 1, hq2⟩).1; omega
      have hpos : D.cLo ⟨0, hs⟩ q₂ < D.cLo ⟨0, hs⟩ ⟨q₂.1 + 1, hq2⟩ := by
        have := D.hc_strict ⟨0, hs⟩ (show q₂ < ⟨q₂.1 + 1, hq2⟩ from Fin.mk_lt_mk.mpr (by omega))
        have := (D.hc_bounds ⟨0, hs⟩ q₂).1; omega
      dsimp only [r0, Fin.val_cast] at *; omega
  have hPin_C0 : ∀ (i : Fin w) (y : ℕ), y ∈ (D.pO i).verts → y ∈ (C r0).verts →
      y ∈ D.ring0Arc ⟨i.1, by omega⟩ ∨ y ∈ D.ring0Arc ⟨2 * w - 1 - i.1, by omega⟩ := by
    intro i y hyP hyC
    rcases List.mem_iff_getElem.mp hyP with ⟨j, hj, rfl⟩
    rcases (D.hxy_mem_C i r0 j hj).mp hyC with hX | hY
    · left; obtain ⟨t, ht1, ht2, _, heq⟩ := (D.hc_mem_X r0 i _).mp ⟨j, hX.1, hX.2, hj, rfl⟩
      unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
      have hhi : D.cHi r0 ⟨i.1, by omega⟩ ≤ (if h : i.1 + 1 < 2 * w then D.cLo r0 ⟨i.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) := by
        split_ifs with h
        · have := D.hc_strict r0 (show (⟨i.1, by omega⟩ : Fin (2 * w)) < ⟨i.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
        · have := D.hc_bounds r0 ⟨i.1, by omega⟩; omega
      dsimp only [r0] at hhi ht1 ht2 heq ⊢
      exact ⟨⟨t - D.cLo ⟨0, hs⟩ ⟨i.1, by omega⟩, by omega⟩, by simpa only [Fin.val_cast, Nat.add_sub_cancel' ht1] using heq⟩
    · right; obtain ⟨t, ht1, ht2, _, heq⟩ := (D.hc_mem_Y r0 i _).mp ⟨j, hY.1, hY.2, hj, rfl⟩
      unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
      have hhi : D.cHi r0 ⟨2 * w - 1 - i.1, by omega⟩ ≤ (if h : 2 * w - 1 - i.1 + 1 < 2 * w then D.cLo r0 ⟨2 * w - 1 - i.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) := by
        split_ifs with h
        · have := D.hc_strict r0 (show (⟨2 * w - 1 - i.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - i.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
        · have := D.hc_bounds r0 ⟨2 * w - 1 - i.1, by omega⟩; omega
      dsimp only [r0] at hhi ht1 ht2 heq ⊢
      exact ⟨⟨t - D.cLo ⟨0, hs⟩ ⟨2 * w - 1 - i.1, by omega⟩, by omega⟩, by simpa only [Fin.val_cast, Nat.add_sub_cancel' ht1] using heq⟩
  have hne_v : c1.1 ≠ c2.1 := Fin.val_ne_of_ne hne'
  have hqne : ∀ (p1 p2 : Fin (2 * w)), p1.1 ≠ p2.1 → p1 ≠ p2 := fun p1 p2 h he => h (congrArg Fin.val he)
  have hnot_pO : x ∉ (D.pO c2).verts := fun hx2 => by
    rcases hx1 with hPin | hAX | hAY
    · rcases (pathSlice_verts_mem _ _ x).mp hPin with ⟨_, _, _, hk, rfl⟩
      exact Set.disjoint_left.mp (D.hpO_disj c1 c2 hne') (List.getElem_mem hk) hx2
    · have hxC : x ∈ (C r0).verts := by
        unfold OrthTransData.ring0Arc at hAX; simp only [List.mem_ofFn] at hAX
        rcases hAX with ⟨_, rfl⟩; exact (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem _))
      rcases hPin_C0 c2 x hx2 hxC with h | h <;> exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x hAX h
    · have hxC : x ∈ (C r0).verts := by
        unfold OrthTransData.ring0Arc at hAY; simp only [List.mem_ofFn] at hAY
        rcases hAY with ⟨_, rfl⟩; exact (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem _))
      rcases hPin_C0 c2 x hx2 hxC with h | h <;> exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x hAY h
  refine ⟨hnot_pO, fun hx2 => ?_⟩
  rcases hx2 with hPin2 | hBX | hBY
  · rcases (pathSlice_verts_mem _ _ x).mp hPin2 with ⟨_, _, _, hk, rfl⟩; exact hnot_pO (List.getElem_mem hk)
  · rcases hx1 with hPin1 | hAX | hAY
    · rcases (pathSlice_verts_mem _ _ x).mp hPin1 with ⟨k, _, _, hk, rfl⟩
      have hxC : (D.pO c1).verts[k]'hk ∈ (C r0).verts := by
        unfold OrthTransData.ring0Arc at hBX; simp only [List.mem_ofFn] at hBX
        rcases hBX with ⟨_, heq⟩; rw [← heq]; exact (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem _))
      rcases hPin_C0 c1 _ (List.getElem_mem hk) hxC with h | h <;> exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) _ h hBX
    · exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x hAX hBX
    · exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x hAY hBX
  · rcases hx1 with hPin1 | hAX | hAY
    · rcases (pathSlice_verts_mem _ _ x).mp hPin1 with ⟨k, _, _, hk, rfl⟩
      have hxC : (D.pO c1).verts[k]'hk ∈ (C r0).verts := by
        unfold OrthTransData.ring0Arc at hBY; simp only [List.mem_ofFn] at hBY
        rcases hBY with ⟨_, heq⟩; rw [← heq]; exact (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem _))
      rcases hPin_C0 c1 _ (List.getElem_mem hk) hxC with h | h <;> exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) _ h hBY
    · exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x hAX hBY
    · exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x hAY hBY

lemma ft_innerHVerts_sub_CI0 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) (x : ℕ) (hx : x ∈ D.innerHVerts col) :
    x ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts := by
  let r0 : Fin s := ⟨0, hs⟩
  rcases hx with hPin | hAX | hAY
  · rcases (pathSlice_verts_mem _ _ x).mp hPin with ⟨i, hi1, hi2, hi, rfl⟩; exact D.hxy_closedInner col r0 i hi ⟨hi1, hi2⟩
  · unfold OrthTransData.ring0Arc at hAX; simp only [List.mem_ofFn] at hAX
    rcases hAX with ⟨_, rfl⟩; exact Or.inr ((D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem _)))
  · unfold OrthTransData.ring0Arc at hAY; simp only [List.mem_ofFn] at hAY
    rcases hAY with ⟨_, rfl⟩; exact Or.inr ((D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem _)))

lemma ft_ring0Arc_isSimplePath {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (q : Fin (2 * w)) : IsSimplePath S.graph.adj (D.ring0Arc q) := by
  let r0 : Fin s := ⟨0, hs⟩
  have hL2 : 2 ≤ (D.ringCyc r0).verts.length := by
    have h0 := D.hc_bounds r0 ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r0 ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r0 (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  have hnd : ((D.ringCyc r0).verts.rotate (D.rot r0)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  unfold OrthTransData.ring0Arc
  refine ⟨List.ne_nil_of_length_pos (by simp), ?_, fun i hi => ?_⟩
  · rw [List.nodup_ofFn]; intro a b hab; have := (hnd.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
  · simp only [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
    have h1 := cycle_adj_rot_ni (D.hringCyc_isCycle r0) hL2 (D.rot r0) (D.cLo r0 q + i)
    have hhi_lt : (if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) < (D.ringCyc r0).verts.length := by
      split_ifs with h
      · have := D.hc_strict r0 (show q < ⟨q.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
        have := D.hc_bounds r0 ⟨q.1 + 1, h⟩; omega
      · omega
    have hb := D.hc_bounds r0 q
    dsimp only [r0] at hi h1 hhi_lt hb ⊢
    have hm1 : (D.cLo ⟨0, hs⟩ q + i) % (D.ringCyc ⟨0, hs⟩).verts.length = D.cLo ⟨0, hs⟩ q + i := Nat.mod_eq_of_lt (by omega)
    have hm2 : (D.cLo ⟨0, hs⟩ q + i + 1) % (D.ringCyc ⟨0, hs⟩).verts.length = D.cLo ⟨0, hs⟩ q + (i + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa only [hm1, hm2] using h1

lemma ft_pO_disj_ringArc {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (loC hiC : Fin w) (_hlo_le : loC.1 ≤ hiC.1)
    (col : Fin w) (hcol : col.1 < loC.1 ∨ hiC.1 < col.1)
    (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length)
    (htr : (D.cLo r ⟨loC.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨hiC.1, by omega⟩) ∨
           (D.cLo r ⟨2 * w - 1 - hiC.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - loC.1, by omega⟩)) :
    ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∉ (D.pO col).verts := by
  intro hvP
  have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hvC : ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ (C r).verts :=
    (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  rcases List.mem_iff_getElem.mp hvP with ⟨i, hi, heq⟩
  rcases (D.hxy_mem_C col r i hi).mp (heq ▸ hvC) with hX | hY
  · obtain ⟨t', ht1', ht2', _, heqt⟩ := (D.hc_mem_X r col _).mp ⟨i, hX.1, hX.2, hi, heq⟩
    have := (hnd.getElem_inj_iff).mp heqt
    have h1 := D.hc_strict r (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - hiC.1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by have := col.2; have := hiC.2; omega))
    rcases hcol with hlt | hgt
    · have := D.hc_strict r (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨loC.1, by omega⟩ from Fin.mk_lt_mk.mpr hlt); omega
    · have := D.hc_strict r (show (⟨hiC.1, by omega⟩ : Fin (2 * w)) < ⟨col.1, by omega⟩ from Fin.mk_lt_mk.mpr hgt); omega
  · obtain ⟨t', ht1', ht2', _, heqt⟩ := (D.hc_mem_Y r col _).mp ⟨i, hY.1, hY.2, hi, heq⟩
    have := (hnd.getElem_inj_iff).mp heqt
    have h1 := D.hc_strict r (show (⟨hiC.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - col.1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by have := col.2; have := hiC.2; omega))
    rcases hcol with hlt | hgt
    · have := D.hc_strict r (show (⟨2 * w - 1 - loC.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
    · have := D.hc_strict r (show (⟨2 * w - 1 - col.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - hiC.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)); omega

lemma ft_list_to_SZwalk {S : Society} {Z : Finset ℕ}
    {L : List ℕ} (hLp : IsSimplePath S.graph.adj L) (hnoZ : ∀ x ∈ L, x ∉ Z)
    {a b : ℕ} (ha : L.head? = some a) (hb : L.getLast? = some b) :
    ∃ wk : (deleteVertsSociety S Z).graph.adj.Walk a b, ∀ z ∈ wk.support, z ∈ L := by
  have hS_adj_SZ : ∀ x y, S.graph.adj.Adj x y → x ∉ Z → y ∉ Z → (deleteVertsSociety S Z).graph.adj.Adj x y := by
    intro x y ⟨hne, e, he, hjo⟩ hx hy
    refine ⟨hne, e, ?_, hjo⟩
    simp only [deleteVertsSociety, deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨he, ?_⟩
    rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hx, h2 ▸ hy⟩
    · exact ⟨h1 ▸ hy, h2 ▸ hx⟩
  have h0 : L[0]'(List.length_pos_of_ne_nil hLp.1) = a := by
    rw [List.head?_eq_some_head hLp.1, List.head_eq_getElem_zero] at ha; exact Option.some.inj ha
  have hl : L[L.length - 1]'(by have := List.length_pos_of_ne_nil hLp.1; omega) = b := by
    rw [List.getLast?_eq_getLast_of_ne_nil hLp.1, List.getLast_eq_getElem] at hb; exact Option.some.inj hb
  have hpref : ∀ m (hm : m < L.length),
      ∃ wk : (deleteVertsSociety S Z).graph.adj.Walk (L[0]'(List.length_pos_of_ne_nil hLp.1)) (L[m]'hm),
        ∀ z ∈ wk.support, z ∈ L := by
    intro m hm
    induction m with
    | zero => exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ List.getElem_mem _⟩
    | succ m ih =>
      obtain ⟨wk, hwk⟩ := ih (by omega)
      have hadj : (deleteVertsSociety S Z).graph.adj.Adj (L[m]'(by omega)) (L[m + 1]'hm) :=
        hS_adj_SZ _ _ (hLp.2.2 m hm) (hnoZ _ (List.getElem_mem _)) (hnoZ _ (List.getElem_mem _))
      refine ⟨wk.append (.cons hadj .nil), fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
      rcases hz with h1 | h2
      · exact hwk z h1
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
        exact h2 ▸ List.getElem_mem _
  obtain ⟨wk, hwk⟩ := hpref (L.length - 1) (by have := List.length_pos_of_ne_nil hLp.1; omega)
  exact ⟨h0 ▸ hl ▸ wk, fun z hz => hwk z (by subst a; subst b; exact hz)⟩

lemma ft_pO_out_strip {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (hS : S.IsValid) (hPl : IsPlanarWithSegments S P X Y)
    {Z : Finset ℕ} {Q : Transaction} {Lf Rf : Fin w} (hLR : Lf ≤ Rf)
    (hQpl : IsPlanarWithSegments (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hbdQ : ∀ v, v ∈ boundaryPathsVerts Q ↔ v ∈ (D.pO Lf).verts ∨ v ∈ (D.pO Rf).verts)
    {col : Fin w} (hcol_noZ : ∀ x ∈ (D.pO col).verts, x ∉ Z)
    (hout : col.1 < Lf.1 ∨ Rf.1 < col.1) :
    ∀ v ∈ (D.pO col).verts,
      v ∉ (stripSubgraph (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf)).verts := by
  intro v hvP hvSt
  have hxs_out : D.xs col ∉ (stripSubgraph (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf)).verts := fun h => by
    have hXY := stripSubgraph_sites_subset hQpl h (isSegmentList_subset hPl.2.2.1 _ (D.xs_mem_X col))
    have hout' := D.xs_not_subBank_outside hS hPl hLR hout
    rcases hXY with hX | hY
    · exact hout'.1 hX
    · exact hout'.2.1 hY
  have hpO_sp : IsSimplePath S.graph.adj (D.pO col).verts := by
    refine ⟨(D.hpO_path col).1.1, (D.hpO_path col).1.2.1, fun i hi => ?_⟩
    have hie : i < (D.pO col).edges.length := by have := (D.hpO_path col).1.2.2.1; omega
    obtain ⟨hlt, _, hjo⟩ := (D.hpO_path col).1.2.2.2.2 ⟨i, hie⟩
    have hne : (D.pO col).verts[i]'(by omega) ≠ (D.pO col).verts[i + 1]'hi := fun h => by
      have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h; omega
    rw [List.getD_eq_getElem (D.pO col).verts 0 (n := i) (by omega), List.getD_eq_getElem (D.pO col).verts 0 (n := i + 1) hi] at hjo
    exact ⟨hne, S.graph.edge ⟨(D.pO col).edges[i]'hie, hlt⟩, List.getElem_mem hlt, hjo⟩
  rcases List.mem_iff_getElem.mp hvP with ⟨i, hi, rfl⟩
  obtain ⟨Psub, hPsub_p, hPsub_h, hPsub_t, hPsub_m⟩ :=
    ft_simplePath_walk_between hpO_sp hi (List.length_pos_of_ne_nil (D.hpO_path col).1.1)
  have hPsub_mem : ∀ x ∈ Psub, x ∈ (D.pO col).verts := fun x hx => by
    rcases hPsub_m x hx with ⟨_, hk, _, _, rfl⟩; exact List.getElem_mem hk
  have h0eq : (D.pO col).verts[0]'(List.length_pos_of_ne_nil (D.hpO_path col).1.1) = D.xs col :=
    (ft_path_verts_zero (D.hpO_path col).1.1).trans (D.hpO_first col)
  obtain ⟨wk, hwk⟩ := ft_list_to_SZwalk hPsub_p (fun x hx => hcol_noZ x (hPsub_mem x hx)) hPsub_h (h0eq ▸ hPsub_t)
  have hav : ∀ z ∈ wk.support, z ∉ boundaryPathsVerts Q := fun z hz hbd => by
    have hzP : z ∈ (D.pO col).verts := hPsub_mem z (hwk z hz)
    rcases (hbdQ z).mp hbd with hL | hR'
    · exact Set.disjoint_left.mp (D.hpO_disj col Lf (fun h => by have := congrArg Fin.val h; omega)) hzP hL
    · exact Set.disjoint_left.mp (D.hpO_disj col Rf (fun h => by have := congrArg Fin.val h; omega)) hzP hR'
  exact hxs_out (isIsolatedTransaction_walk_stays_in hIso wk hvSt hav)

lemma ft_innerH_out_strip {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (hS : S.IsValid) (hPl : IsPlanarWithSegments S P X Y)
    {Z : Finset ℕ} {Q : Transaction} {Lf Rf : Fin w} (hLR : Lf ≤ Rf)
    (hQpl : IsPlanarWithSegments (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hbdQ : ∀ v, v ∈ boundaryPathsVerts Q ↔ v ∈ (D.pO Lf).verts ∨ v ∈ (D.pO Rf).verts)
    {col : Fin w} (hcol_noZ : ∀ x ∈ (D.pO col).verts, x ∉ Z)
    (hcol_HnoZ : ∀ x ∈ D.innerHVerts col, x ∉ Z)
    (hout : col.1 < Lf.1 ∨ Rf.1 < col.1) :
    ∀ v ∈ D.innerHVerts col,
      v ∉ (stripSubgraph (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf)).verts := by
  intro v hvH hvSt
  let r0 : Fin s := ⟨0, hs⟩
  have hdisj_H_bd : ∀ z ∈ D.innerHVerts col, z ∉ boundaryPathsVerts Q := by
    intro z hzH hbd
    rcases (hbdQ z).mp hbd with hL | hR'
    · exact (ft_innerHVerts_disj_col D col Lf (fun h => by have := congrArg Fin.val h; omega) z hzH).1 hL
    · exact (ft_innerHVerts_disj_col D col Rf (fun h => by have := congrArg Fin.val h; omega) z hzH).1 hR'
  rcases hvH with hPin | hAX | hAY
  · rcases (pathSlice_verts_mem _ _ v).mp hPin with ⟨_, _, _, hk, rfl⟩
    exact ft_pO_out_strip D hS hPl hLR hQpl hIso hbdQ hcol_noZ hout _ (List.getElem_mem hk) hvSt
  · let q : Fin (2 * w) := ⟨col.1, by omega⟩
    have harc_sp := ft_ring0Arc_isSimplePath D q
    rcases List.mem_iff_getElem.mp hAX with ⟨i, hi, rfl⟩
    obtain ⟨Psub, hPsub_p, hPsub_h, hPsub_t, hPsub_m⟩ :=
      ft_simplePath_walk_between harc_sp hi (List.length_pos_of_ne_nil harc_sp.1)
    have hPsub_mem : ∀ x ∈ Psub, x ∈ D.ring0Arc q := fun x hx => by
      rcases hPsub_m x hx with ⟨_, hk, _, _, rfl⟩; exact List.getElem_mem hk
    obtain ⟨wk, hwk⟩ := ft_list_to_SZwalk hPsub_p
      (fun x hx => hcol_HnoZ x (Or.inr (Or.inl (hPsub_mem x hx)))) hPsub_h hPsub_t
    have hreach := isIsolatedTransaction_walk_stays_in hIso wk hvSt
      (fun z hz => hdisj_H_bd z (Or.inr (Or.inl (hPsub_mem z (hwk z hz)))))
    have h0_mem_pO : (D.ring0Arc q)[0]'(List.length_pos_of_ne_nil harc_sp.1) ∈ (D.pO col).verts := by
      have h0eq : (D.ring0Arc q)[0]'(List.length_pos_of_ne_nil harc_sp.1) =
          ((D.ringCyc r0).verts.rotate (D.rot r0))[D.cLo r0 q]'(by rw [List.length_rotate]; have := D.hc_bounds r0 q; omega) := by
        simp [OrthTransData.ring0Arc, r0]
      rw [h0eq]
      obtain ⟨j, _, _, hj, heq⟩ := (D.hc_mem_X r0 col _).mpr ⟨D.cLo r0 q, le_rfl, (D.hc_bounds r0 q).1, by rw [List.length_rotate]; have := D.hc_bounds r0 q; omega, rfl⟩
      exact heq ▸ List.getElem_mem hj
    exact ft_pO_out_strip D hS hPl hLR hQpl hIso hbdQ hcol_noZ hout _ h0_mem_pO hreach
  · let q : Fin (2 * w) := ⟨2 * w - 1 - col.1, by omega⟩
    have harc_sp := ft_ring0Arc_isSimplePath D q
    rcases List.mem_iff_getElem.mp hAY with ⟨i, hi, rfl⟩
    obtain ⟨Psub, hPsub_p, hPsub_h, hPsub_t, hPsub_m⟩ :=
      ft_simplePath_walk_between harc_sp hi (List.length_pos_of_ne_nil harc_sp.1)
    have hPsub_mem : ∀ x ∈ Psub, x ∈ D.ring0Arc q := fun x hx => by
      rcases hPsub_m x hx with ⟨_, hk, _, _, rfl⟩; exact List.getElem_mem hk
    obtain ⟨wk, hwk⟩ := ft_list_to_SZwalk hPsub_p
      (fun x hx => hcol_HnoZ x (Or.inr (Or.inr (hPsub_mem x hx)))) hPsub_h hPsub_t
    have hreach := isIsolatedTransaction_walk_stays_in hIso wk hvSt
      (fun z hz => hdisj_H_bd z (Or.inr (Or.inr (hPsub_mem z (hwk z hz)))))
    have h0_mem_pO : (D.ring0Arc q)[0]'(List.length_pos_of_ne_nil harc_sp.1) ∈ (D.pO col).verts := by
      have h0eq : (D.ring0Arc q)[0]'(List.length_pos_of_ne_nil harc_sp.1) =
          ((D.ringCyc r0).verts.rotate (D.rot r0))[D.cLo r0 q]'(by rw [List.length_rotate]; have := D.hc_bounds r0 q; omega) := by
        simp [OrthTransData.ring0Arc, r0]
      rw [h0eq]
      obtain ⟨j, _, _, hj, heq⟩ := (D.hc_mem_Y r0 col _).mpr ⟨D.cLo r0 q, le_rfl, (D.hc_bounds r0 q).1, by rw [List.length_rotate]; have := D.hc_bounds r0 q; omega, rfl⟩
      exact heq ▸ List.getElem_mem hj
    exact ft_pO_out_strip D hS hPl hLR hQpl hIso hbdQ hcol_noZ hout _ h0_mem_pO hreach

lemma ft_ringArc_out_strip {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (hS : S.IsValid) (hPl : IsPlanarWithSegments S P X Y)
    {Z : Finset ℕ} {Q : Transaction} {Lf Rf : Fin w} (hLR : Lf ≤ Rf)
    (hQpl : IsPlanarWithSegments (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hbdQ : ∀ v, v ∈ boundaryPathsVerts Q ↔ v ∈ (D.pO Lf).verts ∨ v ∈ (D.pO Rf).verts)
    (r : Fin s) (hCr_noZ : ∀ v ∈ (C r).verts, v ∉ Z)
    (loC hiC : Fin w) (hlo_lt : loC.1 < hiC.1)
    (hlo_noZ : ∀ x ∈ (D.pO loC).verts, x ∉ Z)
    (hsep : hiC.1 < Lf.1 ∨ Rf.1 < loC.1)
    (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length)
    (htr : (D.cLo r ⟨loC.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨hiC.1, by omega⟩) ∨
           (D.cLo r ⟨2 * w - 1 - hiC.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - loC.1, by omega⟩)) :
    ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∉
      (stripSubgraph (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf)).verts := by
  intro hvSt
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hL : 2 ≤ (D.ringCyc r).verts.length := by
    have h0 := D.hc_bounds r ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  have hno_bd : ∀ (j : ℕ) (hj : j < ov.length),
      ((D.cLo r ⟨loC.1, by omega⟩ ≤ j ∧ j ≤ D.cHi r ⟨hiC.1, by omega⟩) ∨
       (D.cLo r ⟨2 * w - 1 - hiC.1, by omega⟩ ≤ j ∧ j ≤ D.cHi r ⟨2 * w - 1 - loC.1, by omega⟩)) →
      ov[j]'hj ∉ boundaryPathsVerts Q := by
    intro j hj hjr hbd
    rcases (hbdQ _).mp hbd with hLP | hRP
    · exact ft_pO_disj_ringArc D r loC hiC (by omega) Lf (by have := hLR; omega) j hj hjr hLP
    · exact ft_pO_disj_ringArc D r loC hiC (by omega) Rf (by have := hLR; omega) j hj hjr hRP
  have hwalk_C : ∀ (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < ov.length),
      (∀ j (hj : j < ov.length), lo ≤ j → j ≤ hi → ov[j]'hj ∉ boundaryPathsVerts Q) →
      lo ≤ t → t ≤ hi → ov[lo]'(by omega) ∈ (D.pO loC).verts ∨ ov[hi]'hhi ∈ (D.pO loC).verts → False := by
    intro lo hi hlo hhi hno ht1 ht2 hhit
    let arc : List ℕ := List.ofFn fun d : Fin (hi - lo + 1) => ov[lo + d.1]'(by omega)
    have harc_sp : IsSimplePath S.graph.adj arc := by
      refine ⟨List.ne_nil_of_length_pos (by simp [arc]), ?_, fun i hia => ?_⟩
      · rw [List.nodup_ofFn]; intro a b hab; have := (hnd.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
      · simp only [arc, List.length_ofFn] at hia; simp only [arc, List.getElem_ofFn]
        have hbound : lo + (i + 1) < (D.ringCyc r).verts.length := by rw [List.length_rotate] at hhi; omega
        have h1 := cycle_adj_rot_ni (D.hringCyc_isCycle r) hL (D.rot r) (lo + i)
        have hm1 : (lo + i) % (D.ringCyc r).verts.length = lo + i := Nat.mod_eq_of_lt (by omega)
        have hm2 : (lo + i + 1) % (D.ringCyc r).verts.length = lo + (i + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        simpa only [hm1, hm2] using h1
    have hlo_out : loC.1 < Lf.1 ∨ Rf.1 < loC.1 := by rcases hsep with h | h <;> [left; right] <;> omega
    have ht_in : t - lo < arc.length := by simp [arc]; omega
    have ht_get : arc[t - lo]'ht_in = ov[t]'ht := by simp only [arc, List.getElem_ofFn]; congr 1; omega
    have harc_noZ : ∀ x ∈ arc, x ∉ Z := fun x hx => by
      simp only [arc, List.mem_ofFn] at hx; rcases hx with ⟨_, rfl⟩
      exact hCr_noZ _ ((D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _)))
    have harc_no_bd : ∀ x ∈ arc, x ∉ boundaryPathsVerts Q := fun x hx => by
      simp only [arc, List.mem_ofFn] at hx; rcases hx with ⟨⟨d, hd⟩, rfl⟩
      exact hno (lo + d) (by omega) (by omega) (by omega)
    rcases hhit with hhit_lo | hhit_hi
    · obtain ⟨Psub, hPsub_p, hPsub_h, hPsub_t, hPsub_m⟩ := ft_simplePath_walk_between harc_sp ht_in (List.length_pos_of_ne_nil harc_sp.1)
      have hPsub_mem : ∀ x ∈ Psub, x ∈ arc := fun x hx => by rcases hPsub_m x hx with ⟨_, hk, _, _, rfl⟩; exact List.getElem_mem hk
      have h0get : arc[0]'(List.length_pos_of_ne_nil harc_sp.1) = ov[lo]'(by omega) := by simp [arc]
      obtain ⟨wk, hwk⟩ := ft_list_to_SZwalk hPsub_p (fun x hx => harc_noZ x (hPsub_mem x hx)) (ht_get ▸ hPsub_h) (h0get ▸ hPsub_t)
      exact ft_pO_out_strip D hS hPl hLR hQpl hIso hbdQ hlo_noZ hlo_out _ hhit_lo
        (isIsolatedTransaction_walk_stays_in hIso wk hvSt (fun z hz => harc_no_bd z (hPsub_mem z (hwk z hz))))
    · obtain ⟨Psub, hPsub_p, hPsub_h, hPsub_t, hPsub_m⟩ := ft_simplePath_walk_between harc_sp ht_in (by simp [arc] : hi - lo < arc.length)
      have hPsub_mem : ∀ x ∈ Psub, x ∈ arc := fun x hx => by rcases hPsub_m x hx with ⟨_, hk, _, _, rfl⟩; exact List.getElem_mem hk
      have hlget : arc[hi - lo]'(by simp [arc]) = ov[hi]'hhi := by simp only [arc, List.getElem_ofFn]; congr 1; omega
      obtain ⟨wk, hwk⟩ := ft_list_to_SZwalk hPsub_p (fun x hx => harc_noZ x (hPsub_mem x hx)) (ht_get ▸ hPsub_h) (hlget ▸ hPsub_t)
      exact ft_pO_out_strip D hS hPl hLR hQpl hIso hbdQ hlo_noZ hlo_out _ hhit_hi
        (isIsolatedTransaction_walk_stays_in hIso wk hvSt (fun z hz => harc_no_bd z (hPsub_mem z (hwk z hz))))
  rcases htr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hhi : D.cHi r ⟨hiC.1, by omega⟩ < ov.length := by rw [List.length_rotate]; exact (D.hc_bounds r _).2
    have hlo_le : D.cLo r ⟨loC.1, by omega⟩ ≤ D.cHi r ⟨hiC.1, by omega⟩ := by
      have := D.hc_strict r (show (⟨loC.1, by omega⟩ : Fin (2 * w)) < ⟨hiC.1, by omega⟩ from Fin.mk_lt_mk.mpr hlo_lt)
      have := (D.hc_bounds r ⟨loC.1, by omega⟩).1; have := (D.hc_bounds r ⟨hiC.1, by omega⟩).1; omega
    have hhit_lo : ov[D.cLo r ⟨loC.1, by omega⟩]'(by omega) ∈ (D.pO loC).verts := by
      obtain ⟨j, _, _, hj, heq⟩ := (D.hc_mem_X r loC _).mpr ⟨D.cLo r ⟨loC.1, by omega⟩, le_rfl, (D.hc_bounds r _).1, by omega, rfl⟩
      exact heq ▸ List.getElem_mem hj
    exact hwalk_C _ _ hlo_le hhi (fun j hj a b => hno_bd j hj (Or.inl ⟨a, b⟩)) h1 h2 (Or.inl hhit_lo)
  · have hhi : D.cHi r ⟨2 * w - 1 - loC.1, by omega⟩ < ov.length := by rw [List.length_rotate]; exact (D.hc_bounds r _).2
    have hlo_le : D.cLo r ⟨2 * w - 1 - hiC.1, by omega⟩ ≤ D.cHi r ⟨2 * w - 1 - loC.1, by omega⟩ := by
      have := D.hc_strict r (show (⟨2 * w - 1 - hiC.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - loC.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      have := (D.hc_bounds r ⟨2 * w - 1 - hiC.1, by omega⟩).1; have := (D.hc_bounds r ⟨2 * w - 1 - loC.1, by omega⟩).1; omega
    have hhit_hi : ov[D.cHi r ⟨2 * w - 1 - loC.1, by omega⟩]'hhi ∈ (D.pO loC).verts := by
      obtain ⟨j, _, _, hj, heq⟩ := (D.hc_mem_Y r loC _).mpr ⟨D.cHi r ⟨2 * w - 1 - loC.1, by omega⟩, (D.hc_bounds r _).1, le_rfl, hhi, rfl⟩
      exact heq ▸ List.getElem_mem hj
    exact hwalk_C _ _ hlo_le hhi (fun j hj a b => hno_bd j hj (Or.inr ⟨a, b⟩)) h1 h2 (Or.inr hhit_hi)

lemma ft_case1_splice_contra {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ} {𝒴 : Finset (Fin w)}
    (hno_jumps : ∀ (J : List ℕ) (i₁ i₂ : Fin w),
      IsSimplePath S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
      (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ → i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴)
    {Ja Jb : List ℕ} {ja1 jb2 : Fin w} {ua va ub vb w₀ : ℕ}
    (hJap : IsSimplePath S.graph.adj Ja) (hJbp : IsSimplePath S.graph.adj Jb)
    (hJaCI : ∀ v ∈ Ja, v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts ∧ v ∉ Z)
    (hJbCI : ∀ v ∈ Jb, v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts ∧ v ∉ Z)
    (hJain : ∀ v ∈ pathInner Ja, ∀ j : Fin w, v ∉ D.innerHVerts j)
    (hJbin : ∀ v ∈ pathInner Jb, ∀ j : Fin w, v ∉ D.innerHVerts j)
    (hua : ua ∈ D.innerHVerts ja1) (hJah : Ja.head? = some ua) (hJat : Ja.getLast? = some va)
    (hJbh : Jb.head? = some ub) (hvb : vb ∈ D.innerHVerts jb2) (hJbt : Jb.getLast? = some vb)
    (hseq : SeqIndep ja1 jb2) (hja1_c : ja1 ∉ 𝒴)
    (hwJa : w₀ ∈ pathInner Ja) (hwJb : w₀ ∈ pathInner Jb) : False := by
  obtain ⟨hwJa_m, _, _⟩ := (ft_mem_pathInner_iff hJap.2.1 hJah hJat w₀).mp hwJa
  obtain ⟨hwJb_m, _, _⟩ := (ft_mem_pathInner_iff hJbp.2.1 hJbh hJbt w₀).mp hwJb
  rcases List.mem_iff_getElem.mp hwJa_m with ⟨ia, hia, rfl⟩
  rcases List.mem_iff_getElem.mp hwJb_m with ⟨ib, hib, heq_ab⟩
  obtain ⟨Pa, hPap, hPah, hPat, hPam⟩ := ft_simplePath_walk_between hJap (List.length_pos_of_ne_nil hJap.1) hia
  obtain ⟨Pb, hPbp, hPbh, hPbt, hPbm⟩ := ft_simplePath_walk_between hJbp hib (by have := List.length_pos_of_ne_nil hJbp.1; omega : Jb.length - 1 < Jb.length)
  have hPa_h : Pa.head? = some ua := hPah.trans (by rw [List.head?_eq_some_head hJap.1, List.head_eq_getElem_zero] at hJah; exact hJah)
  have hPb_t : Pb.getLast? = some vb := hPbt.trans (by rw [List.getLast?_eq_getLast_of_ne_nil hJbp.1, List.getLast_eq_getElem] at hJbt; exact hJbt)
  have hPb_ne : Pb ≠ [] := hPbp.1
  have hPb0 : Pb[0]'(List.length_pos_of_ne_nil hPb_ne) = Ja[ia]'hia := by
    rw [List.head?_eq_some_head hPb_ne, List.head_eq_getElem_zero] at hPbh
    exact (Option.some.inj hPbh).trans heq_ab
  have hPal : Pa[Pa.length - 1]'(by have := List.length_pos_of_ne_nil hPap.1; omega) = Ja[ia]'hia := by
    rw [List.getLast?_eq_getLast_of_ne_nil hPap.1, List.getLast_eq_getElem] at hPat
    exact Option.some.inj hPat
  let W := Pa ++ Pb.tail
  have hWne : W ≠ [] := List.append_ne_nil_of_left_ne_nil hPap.1 _
  have hWadj : ∀ k (hk : k + 1 < W.length), S.graph.adj.Adj (W[k]'(by omega)) (W[k + 1]'hk) := by
    intro k hk
    rcases List.exists_cons_of_ne_nil hPb_ne with ⟨p0, ps, hPbeq⟩
    dsimp only [W] at hk ⊢; simp only [hPbeq, List.tail_cons] at hk ⊢
    rw [List.length_append] at hk
    by_cases h1 : k + 1 < Pa.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hPap.2.2 k h1
    · by_cases h2 : k + 1 = Pa.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have h0 : k + 1 - Pa.length = 0 := by omega
        have heq1 : Pa[k]'(by omega) = p0 := by
          have hka : k = Pa.length - 1 := by omega
          have hp0 : p0 = Ja[ia]'hia := by rw [← hPb0]; simp [hPbeq]
          rw [hp0, ← hPal]; congr 1
        rw [heq1]; simp only [h0]
        have hstep := hPbp.2.2 0 (by rw [hPbeq]; simp; omega)
        simp only [hPbeq, List.getElem_cons_zero, List.getElem_cons_succ] at hstep; exact hstep
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx : k + 1 - Pa.length = (k - Pa.length) + 1 := by omega
        have hstep := hPbp.2.2 (k - Pa.length + 1) (by rw [hPbeq]; simp; omega)
        simp only [hPbeq, List.getElem_cons_succ] at hstep; simpa only [hidx] using hstep
  obtain ⟨J', hJ'p, hJ'h, hJ't, hJ'sub⟩ := ft_shortcut_walk W hWne hWadj
  have hJ'h' : J'.head? = some ua := hJ'h.trans (by dsimp only [W]; rw [List.head?_append_of_ne_nil _ hPap.1]; exact hPa_h)
  have hJ't' : J'.getLast? = some vb := hJ't.trans (by
    rcases List.exists_cons_of_ne_nil hPb_ne with ⟨p0, ps, hPbeq⟩
    cases ps with
    | nil =>
      exfalso; have hp0 : p0 = Ja[ia]'hia := by rw [← hPb0]; simp [hPbeq]
      have hvb_eq : vb = p0 := by rw [hPbeq] at hPb_t; simp at hPb_t; exact hPb_t.symm
      exact ((ft_mem_pathInner_iff hJbp.2.1 hJbh hJbt _).mp hwJb).2.2 (hp0.symm.trans hvb_eq.symm)
    | cons p1 ps' =>
      dsimp only [W]; rw [hPbeq, List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rw [hPbeq] at hPb_t; simpa using hPb_t)
  have hua_ne_vb : ua ≠ vb := fun h =>
    (ft_innerHVerts_disj_col D ja1 jb2 (fun he => by unfold SeqIndep at hseq; have := congrArg Fin.val he; omega) ua hua).2 (h ▸ hvb)
  have hJ'len : 2 ≤ J'.length := by
    have hpos := List.length_pos_of_ne_nil hJ'p.1
    by_contra hlt; have h1 : J'.length = 1 := by omega
    apply hua_ne_vb
    have h0 := Option.some.inj (hJ'h'.symm.trans (by rw [List.head?_eq_some_head hJ'p.1, List.head_eq_getElem_zero]))
    have hl := Option.some.inj (hJ't'.symm.trans (by rw [List.getLast?_eq_getLast_of_ne_nil hJ'p.1, List.getLast_eq_getElem]))
    rw [h0, hl]; congr 1; omega
  have hJ'CI : ∀ x ∈ J', x ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts ∧ x ∉ Z := fun x hx => by
    rcases List.mem_append.mp (hJ'sub x hx) with h1 | h2
    · rcases hPam x h1 with ⟨k, hk, _, _, rfl⟩; exact hJaCI _ (List.getElem_mem hk)
    · rcases hPbm x (List.mem_of_mem_tail h2) with ⟨k, hk, _, _, rfl⟩; exact hJbCI _ (List.getElem_mem hk)
  have hia_lt : ia < Ja.length - 1 := by
    by_contra hge
    have hia_eq : ia = Ja.length - 1 := by omega
    have : Ja[ia]'hia = va := by
      rw [List.getLast?_eq_getLast_of_ne_nil hJap.1, List.getLast_eq_getElem] at hJat
      rw [← Option.some.inj hJat]; congr 1
    exact ((ft_mem_pathInner_iff hJap.2.1 hJah hJat _).mp hwJa).2.2 this
  have hib_pos : 0 < ib := Nat.pos_of_ne_zero fun h0 => by
    have : Jb[ib]'hib = ub := by
      rw [List.head?_eq_some_head hJbp.1, List.head_eq_getElem_zero] at hJbh
      rw [← Option.some.inj hJbh]; congr 1
    exact ((ft_mem_pathInner_iff hJbp.2.1 hJbh hJbt _).mp hwJb).2.1 (heq_ab.symm.trans this)
  have hJ'in : ∀ x ∈ pathInner J', ∀ j : Fin w, x ∉ D.innerHVerts j := fun x hx j hxH => by
    obtain ⟨hxJ', hxua, hxvb⟩ := (ft_mem_pathInner_iff hJ'p.2.1 hJ'h' hJ't' x).mp hx
    rcases List.mem_append.mp (hJ'sub x hxJ') with h1 | h2
    · rcases hPam x h1 with ⟨k, hk, _, hk_le, rfl⟩
      have hk_ne_last : Ja[k]'hk ≠ va := fun heq => by
        rw [List.getLast?_eq_getLast_of_ne_nil hJap.1, List.getLast_eq_getElem] at hJat
        have := (hJap.2.1.getElem_inj_iff).mp (heq.trans (Option.some.inj hJat).symm); omega
      exact hJain _ ((ft_mem_pathInner_iff hJap.2.1 hJah hJat _).mpr ⟨List.getElem_mem hk, hxua, hk_ne_last⟩) j hxH
    · rcases hPbm x (List.mem_of_mem_tail h2) with ⟨k, hk, hk_ge, _, rfl⟩
      have hk_ne_first : Jb[k]'hk ≠ ub := fun heq => by
        rw [List.head?_eq_some_head hJbp.1, List.head_eq_getElem_zero] at hJbh
        have := (hJbp.2.1.getElem_inj_iff).mp (heq.trans (Option.some.inj hJbh).symm); omega
      exact hJbin _ ((ft_mem_pathInner_iff hJbp.2.1 hJbh hJbt _).mpr ⟨List.getElem_mem hk, hk_ne_first, hxvb⟩) j hxH
  exact hja1_c (hno_jumps J' ja1 jb2 hJ'p hJ'len hJ'CI hJ'in ⟨ua, hua, hJ'h'⟩ ⟨vb, hvb, hJ't'⟩ hseq).1

lemma ft_subBank_disj {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (hS : S.IsValid) (hPl : IsPlanarWithSegments S P X Y)
    {La Ra Lb Rb : Fin w} (hLa : La < Ra) (hLb : Lb < Rb) (hsep : Ra < Lb ∨ Rb < La) :
    Disjoint {v | v ∈ D.subBankX La Ra ∨ v ∈ D.subBankY La Ra}
      {v | v ∈ D.subBankX Lb Rb ∨ v ∈ D.subBankY Lb Rb} := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  have hndX := isSegmentList_nodup hS.2.1 hPl.2.2.1
  have hndY := isSegmentList_nodup hS.2.1 hPl.2.2.2.1
  rcases hz1 with hX1 | hY1 <;> rcases hz2 with hX2 | hY2
  · rcases (mem_subSlice_iff (le_of_lt (D.xs_idxOf_strictMono hS hPl hLa))
      (List.idxOf_lt_length_iff.mpr (D.xs_mem_X Ra)) z).mp hX1 with ⟨k1, hk1a, hk1b, hk1lt, rfl⟩
    rcases (mem_subSlice_iff (le_of_lt (D.xs_idxOf_strictMono hS hPl hLb))
      (List.idxOf_lt_length_iff.mpr (D.xs_mem_X Rb)) _).mp hX2 with ⟨k2, hk2a, hk2b, hk2lt, heq⟩
    have hkeq : k1 = k2 := (hndX.getElem_inj_iff).mp heq.symm
    rcases hsep with hlt | hgt
    · have := D.xs_idxOf_strictMono hS hPl hlt; omega
    · have := D.xs_idxOf_strictMono hS hPl hgt; omega
  · exact Set.disjoint_left.mp hPl.2.2.2.2.1 ((subSlice_sublist X _ _).subset hX1) ((subSlice_sublist Y _ _).subset hY2)
  · exact Set.disjoint_left.mp hPl.2.2.2.2.1 ((subSlice_sublist X _ _).subset hX2) ((subSlice_sublist Y _ _).subset hY1)
  · rcases (mem_subSlice_iff (le_of_lt (D.ys_idxOf_strictAnti hS hPl hLa))
      (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y La)) z).mp hY1 with ⟨k1, hk1a, hk1b, hk1lt, rfl⟩
    rcases (mem_subSlice_iff (le_of_lt (D.ys_idxOf_strictAnti hS hPl hLb))
      (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y Lb)) _).mp hY2 with ⟨k2, hk2a, hk2b, hk2lt, heq⟩
    have hkeq : k1 = k2 := (hndY.getElem_inj_iff).mp heq.symm
    rcases hsep with hlt | hgt
    · have := D.ys_idxOf_strictAnti hS hPl hlt; omega
    · have := D.ys_idxOf_strictAnti hS hPl hgt; omega

end

end Wall

end MinorDecomp
