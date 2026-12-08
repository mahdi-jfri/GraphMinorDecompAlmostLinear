module

public import MinorDecomp.Wall.OrthView
public import MinorDecomp.Wall.GallaiJumps
import MinorDecomp.Wall.JumpsClique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Fixed `[GSW, Lemma 7.1]` jump elimination step (zero-Menger, degree `≤ 4`)

Unified for both planar (`revY = true`, `OrthTransData`) and crosscap (`revY = false`,
`CrosscapOrthTransData`) orthogonal transactions via `OrthFullView`:

* Partition `V(C 0)` directly into `2w` pairwise vertex-disjoint arcs `Q_X i, Q_Y i` covering all of
  `V(C 0)`, and set `H_i := (P_i ∩ CI_0) ∪ Q_X i ∪ Q_Y i` inside `G_0^+ := S.graph.adj.induce CI_0.verts`.
* Prove `OrthFullView.no_jump_packing`: in a `K_p`-minor-free cylinder, an independent family of
  `p ^ 3` column jumps over any monotone subsequence `f : Fin w_sub → Fin w` yields a `K_p` minor
  contradiction via `kt_from_jumps`.
* Prove `OrthFullView.jump_elim` via `pp_jumps` (`d = 4, q = p ^ 3`), using `no_jump_packing` in
  the packing branch and `extract_clean_blocks` in the deletion branch.
-/

namespace MinorDecomp

namespace Wall

/-! ## Helpers for `adjAlongList`, degree `≤ 2`, and block extraction -/

private def adjAlongList (L : List ℕ) (a b : ℕ) : Prop :=
  ∃ (k : ℕ) (hk : k + 1 < L.length),
    (L[k]'(by omega) = a ∧ L[k + 1]'hk = b) ∨ (L[k]'(by omega) = b ∧ L[k + 1]'hk = a)

private lemma adjAlongList_symm {L : List ℕ} {a b : ℕ} (h : adjAlongList L a b) :
    adjAlongList L b a := by
  rcases h with ⟨k, hk, h1 | h2⟩
  · exact ⟨k, hk, Or.inr h1⟩
  · exact ⟨k, hk, Or.inl h2⟩

private lemma adjAlongList_mem_left {L : List ℕ} {a b : ℕ} (h : adjAlongList L a b) : a ∈ L := by
  rcases h with ⟨k, hk, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ <;> exact List.getElem_mem _

private lemma adjAlongList_ne {L : List ℕ} (hnd : L.Nodup) {a b : ℕ} (h : adjAlongList L a b) :
    a ≠ b := by
  intro heq; subst heq
  rcases h with ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    (have := (hnd.getElem_inj_iff).mp (h1.trans h2.symm); omega)

private lemma adjAlongList_adj {G : Graph} {L : List ℕ}
    (hchain : ∀ (k : ℕ) (hk : k + 1 < L.length), G.adj.Adj (L[k]'(by omega)) (L[k + 1]'hk))
    {a b : ℕ} (h : adjAlongList L a b) : G.adj.Adj a b := by
  rcases h with ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hchain k hk
  · exact (hchain k hk).symm

private lemma adjAlongList_neighbors_subset {L : List ℕ} (hnd : L.Nodup) (a : ℕ) :
    ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ b, adjAlongList L a b → b ∈ s := by
  classical
  by_cases ha : a ∈ L
  · rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
    let s1 : Finset ℕ := if h : 0 < i then {L[i - 1]'(by omega)} else ∅
    let s2 : Finset ℕ := if h : i + 1 < L.length then {L[i + 1]'h} else ∅
    refine ⟨s1 ∪ s2, ?_, ?_⟩
    · have hc1 : s1.card ≤ 1 := by dsimp [s1]; split_ifs <;> simp
      have hc2 : s2.card ≤ 1 := by dsimp [s2]; split_ifs <;> simp
      have := Finset.card_union_le s1 s2; omega
    · intro b ⟨k, hk, h⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hki : k = i := (hnd.getElem_inj_iff).mp h1
        subst hki
        refine Finset.mem_union_right _ ?_
        dsimp [s2]; rw [dite_eq_left hk]; exact Finset.mem_singleton.mpr h2.symm
      · have hki : k + 1 = i := (hnd.getElem_inj_iff).mp h2
        refine Finset.mem_union_left _ ?_
        dsimp [s1]; rw [dite_eq_left (by omega : 0 < i)]
        apply Finset.mem_singleton.mpr; rw [← h1]; congr 1; omega
  · exact ⟨∅, by simp, fun b h => (ha (adjAlongList_mem_left h)).elim⟩

private lemma extract_clean_blocks {w B M k : ℕ} (hB : 1 ≤ B) (hw : (M + k) * B ≤ w)
    (𝒴 : Finset (Fin w)) (h𝒴 : 𝒴.card ≤ M) :
    ∃ starts : Fin k → ℕ,
      (∀ b : Fin k, starts b + B ≤ w) ∧
      (∀ b₁ b₂ : Fin k, b₁ < b₂ → starts b₁ + B ≤ starts b₂) ∧
      (∀ (b : Fin k) (d : ℕ), d < B → ∀ (hlt : starts b + d < w), (⟨starts b + d, hlt⟩ : Fin w) ∉ 𝒴) := by
  let clean : Finset (Fin (M + k)) := Finset.univ.filter fun j =>
    ∀ d (hd : d < B), (⟨j.1 * B + d, by
      have : (j.1 + 1) * B ≤ (M + k) * B := Nat.mul_le_mul_right B (by omega)
      rw [Nat.add_mul, one_mul] at this; omega⟩ : Fin w) ∉ 𝒴
  have hclean_card : k ≤ clean.card := by
    let dirty : Finset (Fin (M + k)) := Finset.univ \ clean
    have hdirty_le : dirty.card ≤ 𝒴.card := by
      have hpick : ∀ j ∈ dirty, ∃ i ∈ 𝒴, i.1 / B = j.1 := by
        intro j hj
        have hnot : j ∉ clean := (Finset.mem_sdiff.mp hj).2
        simp only [clean, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
        rcases hnot with ⟨d, hd, hiY⟩
        refine ⟨⟨j.1 * B + d, _⟩, hiY, ?_⟩
        dsimp only
        calc (j.1 * B + d) / B = (B * j.1 + d) / B := by rw [Nat.mul_comm]
          _ = j.1 + d / B := Nat.mul_add_div (by omega) j.1 d
          _ = j.1 := by rw [Nat.div_eq_of_lt hd, Nat.add_zero]
      have hcard_le : dirty.card ≤ (𝒴.image fun i : Fin w => i.1 / B).card := by
        have hsub : dirty.image Fin.val ⊆ 𝒴.image (fun i : Fin w => i.1 / B) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          obtain ⟨i, hiY, hdiv⟩ := hpick j hj; exact Finset.mem_image.mpr ⟨i, hiY, hdiv⟩
        calc dirty.card = (dirty.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (𝒴.image fun i : Fin w => i.1 / B).card := Finset.card_le_card hsub
      exact hcard_le.trans Finset.card_image_le
    have hsum : clean.card + dirty.card = M + k := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (M + k))) clean
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      dsimp only [dirty]; omega
    omega
  let emb := clean.orderEmbOfFin rfl
  let starts : Fin k → ℕ := fun b => (emb ⟨b.1, by omega⟩).1 * B
  have hbound : ∀ b : Fin k, starts b + B ≤ w := fun b => by
    have hlt := (emb ⟨b.1, by omega⟩).2
    have h1 : ((emb ⟨b.1, by omega⟩).1 + 1) * B ≤ (M + k) * B := Nat.mul_le_mul_right B (by omega)
    rw [Nat.add_mul, one_mul] at h1; dsimp only [starts]; omega
  refine ⟨starts, hbound, ?_, ?_⟩
  · intro b₁ b₂ hlt
    have hsm : (emb ⟨b₁.1, by omega⟩).1 < (emb ⟨b₂.1, by omega⟩).1 := emb.strictMono (Fin.mk_lt_mk.mpr hlt)
    have h1 : ((emb ⟨b₁.1, by omega⟩).1 + 1) * B ≤ (emb ⟨b₂.1, by omega⟩).1 * B := Nat.mul_le_mul_right B (by omega)
    rw [Nat.add_mul, one_mul] at h1; dsimp only [starts]; omega
  · intro b d _hd hlt
    have hmem : emb ⟨b.1, by omega⟩ ∈ clean := Finset.orderEmbOfFin_mem clean rfl ⟨b.1, by omega⟩
    exact (Finset.mem_filter.mp hmem).2 d ‹d < B›

/-! ## Unified `OrthFullView` lemmas for `ring0Arc`, `innerHVerts`, `no_jump_packing`, `jump_elim` -/

public section

lemma OrthFullView.ring0Arc_bounds {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (q : Fin (2 * w)) :
    let r0 : Fin s := ⟨0, hs⟩
    let hi := if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1
    D.cLo r0 q ≤ D.cHi r0 q ∧ D.cHi r0 q ≤ hi ∧ hi < (D.ringCyc r0).verts.length := by
  intro r0 hi
  have hb := D.hc_bounds r0 q
  dsimp only [hi]; split_ifs with h
  · have hs' := D.hc_strict r0 (show q < ⟨q.1 + 1, h⟩ from Fin.lt_def.mpr (by dsimp; omega))
    have hb2 := D.hc_bounds r0 ⟨q.1 + 1, h⟩; omega
  · omega

lemma OrthFullView.ring0Arc_mem {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (q : Fin (2 * w)) (v : ℕ) :
    let r0 : Fin s := ⟨0, hs⟩
    v ∈ D.ring0Arc q ↔
      ∃ t, D.cLo r0 q ≤ t ∧
        t ≤ (if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) ∧
        ∃ ht : t < ((D.ringCyc r0).verts.rotate (D.rot r0)).length,
          ((D.ringCyc r0).verts.rotate (D.rot r0))[t]'ht = v := by
  intro r0
  unfold OrthFullView.ring0Arc
  simp only [List.mem_ofFn]
  have hb := D.ring0Arc_bounds q
  dsimp only [r0] at hb ⊢
  constructor
  · rintro ⟨⟨d, hd⟩, rfl⟩
    split_ifs at hb hd ⊢ <;> exact ⟨D.cLo ⟨0, hs⟩ q + d, by omega, by omega, by rw [List.length_rotate]; omega, rfl⟩
  · rintro ⟨t, h1, h2, ht, rfl⟩
    refine ⟨⟨t - D.cLo ⟨0, hs⟩ q, by split_ifs at hb h2 ⊢ <;> omega⟩, ?_⟩
    dsimp only; congr 1; omega

lemma OrthFullView.ring0Arc_isSimplePath {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (q : Fin (2 * w)) :
    IsSimplePath S.graph.adj (D.ring0Arc q) := by
  let r0 : Fin s := ⟨0, hs⟩
  have hL2 : 2 ≤ (D.ringCyc r0).verts.length := by
    have h0 := D.hc_bounds r0 ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r0 ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r0 (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  have hb := D.ring0Arc_bounds q
  dsimp only [r0] at hb
  have hrc := D.hringCyc_isCycle r0
  have hnd_rot : ((D.ringCyc r0).verts.rotate (D.rot r0)).Nodup := List.nodup_rotate.mpr hrc.2.2.1
  refine ⟨List.ne_nil_of_length_pos (by simp [OrthFullView.ring0Arc]), ?_, ?_⟩
  · unfold OrthFullView.ring0Arc; rw [List.nodup_ofFn]; intro a b hab
    have := (hnd_rot.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
  · intro k hk
    simp only [OrthFullView.ring0Arc, List.length_ofFn] at hk
    simp only [OrthFullView.ring0Arc, List.getElem_ofFn]
    have h1 := ov_cycle_adj_rot hrc hL2 (D.rot r0) (D.cLo r0 q + k)
    have hm1 : (D.cLo r0 q + k) % (D.ringCyc r0).verts.length = D.cLo r0 q + k :=
      Nat.mod_eq_of_lt (by dsimp only [r0]; split_ifs at hb hk <;> omega)
    have hm2 : (D.cLo r0 q + k + 1) % (D.ringCyc r0).verts.length = D.cLo r0 q + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by dsimp only [r0]; split_ifs at hb hk <;> omega)]; omega
    simpa only [hm1, hm2] using h1

lemma OrthFullView.ring0Arc_mem_C0 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (q : Fin (2 * w)) (v : ℕ)
    (hv : v ∈ D.ring0Arc q) : v ∈ (C ⟨0, hs⟩).verts := by
  rcases (D.ring0Arc_mem q v).mp hv with ⟨_, _, _, ht, rfl⟩
  exact (D.hringCyc_verts ⟨0, hs⟩ _).mp (List.mem_rotate.mp (List.getElem_mem ht))

lemma OrthFullView.ring0Arc_disj {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (q₁ q₂ : Fin (2 * w)) (hne : q₁ ≠ q₂) :
    ∀ v ∈ D.ring0Arc q₁, v ∉ D.ring0Arc q₂ := by
  intro v hv1 hv2
  let r0 : Fin s := ⟨0, hs⟩
  rcases (D.ring0Arc_mem q₁ v).mp hv1 with ⟨t1, h1l, h1h, ht1, rfl⟩
  rcases (D.ring0Arc_mem q₂ _).mp hv2 with ⟨t2, h2l, h2h, ht2, heq⟩
  have hnd : ((D.ringCyc r0).verts.rotate (D.rot r0)).Nodup :=
    List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hteq : t1 = t2 := (hnd.getElem_inj_iff).mp heq.symm
  subst hteq
  have hstep : ∀ (a b : Fin (2 * w)), a.1 < b.1 →
      t1 ≤ (if h : a.1 + 1 < 2 * w then D.cLo r0 ⟨a.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) →
      D.cLo r0 b ≤ t1 → False := by
    intro a b hab ha hb
    have hqa : a.1 + 1 < 2 * w := by have := b.2; omega
    rw [dite_eq_left hqa] at ha
    have hle : D.cLo r0 ⟨a.1 + 1, hqa⟩ ≤ D.cLo r0 b := by
      by_cases he : a.1 + 1 = b.1
      · have : (⟨a.1 + 1, hqa⟩ : Fin (2 * w)) = b := Fin.ext he; rw [this]
      · have := D.hc_strict r0 (show (⟨a.1 + 1, hqa⟩ : Fin (2 * w)) < b from Fin.lt_def.mpr (by dsimp; omega))
        have := (D.hc_bounds r0 ⟨a.1 + 1, hqa⟩).1; omega
    have hpos : 0 < D.cLo r0 ⟨a.1 + 1, hqa⟩ := by
      have := D.hc_strict r0 (show a < ⟨a.1 + 1, hqa⟩ from Fin.lt_def.mpr (by dsimp; omega)); omega
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact hstep q₁ q₂ hlt h1h h2l
  · exact hstep q₂ q₁ hlt h2h h1l

lemma OrthFullView.pO_inter_C0_mem_ring0Arc {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (i : Fin w) (v : ℕ)
    (hvP : v ∈ (D.pO i).verts) (hvC : v ∈ (C ⟨0, hs⟩).verts) :
    v ∈ D.ring0Arc ⟨i.1, by omega⟩ ∨ v ∈ D.ring0Arc (orthYSlot revY w i) := by
  let r0 : Fin s := ⟨0, hs⟩
  rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
  rcases (D.hxy_mem_C i r0 k hk).mp hvC with hX | hY
  · left
    obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_X r0 i _).mp ⟨k, hX.1, hX.2, hk, rfl⟩
    have hb := D.ring0Arc_bounds ⟨i.1, by omega⟩
    exact (D.ring0Arc_mem ⟨i.1, by omega⟩ _).mpr ⟨t, ht1, le_trans ht2 hb.2.1, htlt, heq⟩
  · right
    obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_Y r0 i _).mp ⟨k, hY.1, hY.2, hk, rfl⟩
    have hb := D.ring0Arc_bounds (orthYSlot revY w i)
    exact (D.ring0Arc_mem (orthYSlot revY w i) _).mpr ⟨t, ht1, by dsimp only [r0] at ht2 ⊢; omega, htlt, heq⟩

lemma OrthFullView.innerHVerts_sub_CI0 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (i : Fin w) (v : ℕ)
    (hv : v ∈ D.innerHVerts i) :
    v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts ∧
    v < S.graph.n := by
  let r0 : Fin s := ⟨0, hs⟩
  rcases hv with hP | hX | hY
  · rcases (pathSlice_verts_mem _ _ v).mp hP with ⟨k, h1, h2, hk, rfl⟩
    exact ⟨D.hxy_closedInner i r0 k hk ⟨h1, h2⟩, (D.hpO_path i).1.2.2.2.1 _ (List.getElem_mem hk)⟩
  · exact ⟨Or.inr (D.ring0Arc_mem_C0 _ v hX), (hN.grounded r0).1.2.2.2.2.1 v (D.ring0Arc_mem_C0 _ v hX)⟩
  · exact ⟨Or.inr (D.ring0Arc_mem_C0 _ v hY), (hN.grounded r0).1.2.2.2.2.1 v (D.ring0Arc_mem_C0 _ v hY)⟩

lemma OrthFullView.innerHVerts_disj_col {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (c1 c2 : Fin w) (hne : c1 ≠ c2) :
    ∀ x ∈ D.innerHVerts c1, x ∉ (D.pO c2).verts ∧ x ∉ D.innerHVerts c2 := by
  intro x hx1
  have hXne : (⟨c1.1, by omega⟩ : Fin (2 * w)) ≠ ⟨c2.1, by omega⟩ :=
    fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
  have hYne : orthYSlot revY w c1 ≠ orthYSlot revY w c2 := fun h => hne (orthYSlot_inj h)
  have hnot_pO : x ∉ (D.pO c2).verts := fun hx2 => by
    rcases hx1 with hPin | hAX | hAY
    · rcases (pathSlice_verts_mem _ _ x).mp hPin with ⟨_, _, _, hk, rfl⟩
      exact Set.disjoint_left.mp (D.hpO_disj c1 c2 hne) (List.getElem_mem hk) hx2
    · rcases D.pO_inter_C0_mem_ring0Arc c2 x hx2 (D.ring0Arc_mem_C0 _ x hAX) with h | h
      · exact D.ring0Arc_disj _ _ hXne x hAX h
      · exact D.ring0Arc_disj _ _ (orthYSlot_ne_X revY w c1 c2) x hAX h
    · rcases D.pO_inter_C0_mem_ring0Arc c2 x hx2 (D.ring0Arc_mem_C0 _ x hAY) with h | h
      · exact D.ring0Arc_disj _ _ (orthYSlot_ne_X revY w c2 c1).symm x hAY h
      · exact D.ring0Arc_disj _ _ hYne x hAY h
  refine ⟨hnot_pO, fun hx2 => ?_⟩
  rcases hx2 with hPin2 | hBX | hBY
  · rcases (pathSlice_verts_mem _ _ x).mp hPin2 with ⟨_, _, _, hk, rfl⟩; exact hnot_pO (List.getElem_mem hk)
  · rcases hx1 with hPin1 | hAX | hAY
    · rcases (pathSlice_verts_mem _ _ x).mp hPin1 with ⟨_, _, _, hk, rfl⟩
      rcases D.pO_inter_C0_mem_ring0Arc c1 _ (List.getElem_mem hk) (D.ring0Arc_mem_C0 _ _ hBX) with h | h
      · exact D.ring0Arc_disj _ _ hXne _ h hBX
      · exact D.ring0Arc_disj _ _ (orthYSlot_ne_X revY w c2 c1).symm _ h hBX
    · exact D.ring0Arc_disj _ _ hXne x hAX hBX
    · exact D.ring0Arc_disj _ _ (orthYSlot_ne_X revY w c2 c1).symm x hAY hBX
  · rcases hx1 with hPin1 | hAX | hAY
    · rcases (pathSlice_verts_mem _ _ x).mp hPin1 with ⟨_, _, _, hk, rfl⟩
      rcases D.pO_inter_C0_mem_ring0Arc c1 _ (List.getElem_mem hk) (D.ring0Arc_mem_C0 _ _ hBY) with h | h
      · exact D.ring0Arc_disj _ _ (orthYSlot_ne_X revY w c1 c2) _ h hBY
      · exact D.ring0Arc_disj _ _ hYne _ h hBY
    · exact D.ring0Arc_disj _ _ (orthYSlot_ne_X revY w c1 c2) x hAX hBY
    · exact D.ring0Arc_disj _ _ hYne x hAY hBY

/-- Unified `ring0_subset_innerHVerts`: every vertex of `C 0` belongs to `D.innerHVerts i` for some `i`. -/
theorem OrthFullView.ring0_subset_innerHVerts {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) {v : ℕ} (hv : v ∈ (C ⟨0, hs⟩).verts) :
    ∃ i : Fin w, v ∈ D.innerHVerts i := by
  let r0 : Fin s := ⟨0, hs⟩
  have hv_rot : v ∈ (D.ringCyc r0).verts.rotate (D.rot r0) :=
    List.mem_rotate.mpr ((D.hringCyc_verts r0 v).mpr hv)
  rcases List.mem_iff_getElem.mp hv_rot with ⟨t, ht, rfl⟩
  rw [List.length_rotate] at ht
  let Sq : Finset (Fin (2 * w)) := Finset.univ.filter fun q => D.cLo r0 q ≤ t
  have hSq_ne : Sq.Nonempty := ⟨⟨0, by have := D.hw_pos; omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [D.hcLo_zero r0]; exact Nat.zero_le _⟩⟩
  let q := Sq.max' hSq_ne
  have hq_le : D.cLo r0 q ≤ t := (Finset.mem_filter.mp (Finset.max'_mem Sq hSq_ne)).2
  have hq_hi : t ≤ if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1 := by
    split_ifs with h
    · by_contra hgt
      have hle := Finset.le_max' Sq ⟨q.1 + 1, h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have : q.1 + 1 ≤ q.1 := hle; omega
    · omega
  have hv_arc : ((D.ringCyc r0).verts.rotate (D.rot r0))[t]'(by rw [List.length_rotate]; exact ht) ∈ D.ring0Arc q :=
    (D.ring0Arc_mem q _).mpr ⟨t, hq_le, hq_hi, by rw [List.length_rotate]; exact ht, rfl⟩
  by_cases hqw : q.1 < w
  · exact ⟨⟨q.1, hqw⟩, Or.inr (Or.inl hv_arc)⟩
  · refine ⟨orthYSlotInv revY w q (by omega), Or.inr (Or.inr ?_)⟩
    rw [orthYSlot_orthYSlotInv revY w q (by omega)]; exact hv_arc

/-- Unified negative-linkage theorem: in a `K_p`-minor-free cylinder, an independent family of
`p ^ 3` column jumps over any monotone subsequence `f : Fin w_sub → Fin w` is impossible. -/
theorem OrthFullView.no_jump_packing {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    let V0 := {v : Fin S.graph.n // v.1 ∈ CI0.verts}
    let G0 : SimpleGraph V0 := {
      Adj := fun u v => S.graph.adj.Adj u.1.1 v.1.1
      symm := ⟨fun _ _ h => S.graph.adj.symm.symm _ _ h⟩
      loopless := ⟨fun u h => S.graph.adj.loopless.irrefl u.1.1 h⟩ }
    ∀ (𝒢 : Fin w → FinSubgraph G0),
      (∀ i u, u ∈ (𝒢 i).verts ↔ u.1.1 ∈ D.innerHVerts i) →
      ∀ {w_sub : ℕ} (f : Fin w_sub → Fin w), StrictMono f →
      ∀ (ℛ : Finset (List V0)), ℛ.card = p ^ 3 →
      (∀ J ∈ ℛ, IsSeqJump G0 (fun k => 𝒢 (f k)) J) →
      PairwiseDisjointPaths ℛ → HasIndepEndpoints (fun k => 𝒢 (f k)) ℛ → False := by
  classical
  intro r0 CI0 V0 G0 𝒢 hmem𝒢 w_sub f hf_sm ℛ hℛ_card hℛ_jumps hℛ_disj hℛ_ind
  let Pin : Fin w → List ℕ := fun i =>
    (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
      (by have := D.hxy_ord i r0; omega) (D.hxy_ord i r0).2.2.2.2).verts
  have hH_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → ∀ v ∈ D.innerHVerts i₁, v ∉ D.innerHVerts i₂ :=
    fun i₁ i₂ hne v hv => (D.innerHVerts_disj_col i₁ i₂ hne v hv).2
  have hq_pos : 1 ≤ p ^ 3 := by have : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3; omega
  have hw_sub_pos : 0 < w_sub := by
    obtain ⟨J, hJ⟩ := Finset.card_pos.mp (by omega : 0 < ℛ.card)
    obtain ⟨_, _, _, k₁, _, _, _, _⟩ := hℛ_jumps J hJ
    exact Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ k₁)
  obtain ⟨ℛ₀, hℛ₀_sub, hℛ₀_card⟩ := Finset.exists_subset_card_eq (s := ℛ) (by rw [hℛ_card]; omega : p ^ 3 - 2 ≤ ℛ.card)
  let M := D.toMesh (r₀ := 0) (p := p) (by omega) (by omega) hw_sub_pos f hf_sm
  obtain ⟨hM_is, hM_mid, hM_horiz_out⟩ := D.toMesh_isMesh hCyl (r₀ := 0) (p := p) (by omega) (by omega) hw_sub_pos f hf_sm
  have hext_one : ∀ J : {J // J ∈ ℛ₀},
      ∃ (R : List ℕ) (k₁ k₂ : Fin w_sub),
        SeqIndep k₁ k₂ ∧
        IsMiddleJump S.graph (by omega : 1 ≤ p) M R ∧
        (∃ u ∈ (𝒢 (f k₁)).verts, J.1.head? = some u) ∧
        (∃ v ∈ (𝒢 (f k₂)).verts, J.1.getLast? = some v) ∧
        (∃ u ∈ Pin (f k₁), R.head? = some u) ∧
        (∃ v ∈ Pin (f k₂), R.getLast? = some v) ∧
        (∀ x ∈ R, x ∈ J.1.map (fun a : V0 => a.1.1) ∨ x ∈ D.innerHVerts (f k₁) ∨ x ∈ D.innerHVerts (f k₂)) := by
    intro ⟨J, hJ0⟩
    have hJm : J ∈ ℛ := hℛ₀_sub hJ0
    obtain ⟨hJs, hJlen, hJin, k₁, k₂, hkind, ⟨u, hu, hJhd⟩, ⟨v, hv, hJtl⟩⟩ := hℛ_jumps J hJm
    have hk12_ne : k₁ ≠ k₂ := fun h => by subst h; rcases hkind with h | h <;> omega
    let Jn : List ℕ := J.map (fun a : V0 => a.1.1)
    have hJn_p : IsSimplePath S.graph.adj Jn := by
      refine ⟨by simpa [Jn] using hJs.1, hJs.2.1.map (fun a b h => Subtype.ext (Fin.ext h)), fun t ht => ?_⟩
      simp only [Jn, List.length_map] at ht; simp only [Jn, List.getElem_map]; exact hJs.2.2 t ht
    have hJn_hd : Jn.head? = some u.1.1 := by simp [Jn, List.head?_map, hJhd]
    have hJn_tl : Jn.getLast? = some v.1.1 := by simp [Jn, List.getLast?_map, hJtl]
    have hJn_CI0 : ∀ x ∈ Jn, x ∈ CI0.verts ∧ x < S.graph.n := by
      intro x hx; simp only [Jn, List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; exact ⟨a.2, a.1.2⟩
    have hJn_in_out : ∀ x ∈ pathInner Jn, ∀ k : Fin w_sub, x ∉ D.innerHVerts (f k) := by
      intro x hx k hxk
      have hx_in : x ∈ Jn ∧ x ≠ u.1.1 ∧ x ≠ v.1.1 := (ov_mem_pathInner_iff_list hJn_p.2.1 hJn_hd hJn_tl).mp hx
      rcases List.mem_map.mp hx_in.1 with ⟨a, haJ, rfl⟩
      have ha_in : a ∈ pathInner J := (ov_mem_pathInner_iff_list hJs.2.1 hJhd hJtl).mpr
        ⟨haJ, fun h => hx_in.2.1 (congrArg (fun z : V0 => z.1.1) h),
              fun h => hx_in.2.2 (congrArg (fun z : V0 => z.1.1) h)⟩
      exact hJin a ha_in (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (hmem𝒢 (f k) a).mpr hxk⟩)
    have hroute : ∀ (k : Fin w_sub) (a : ℕ), a ∈ D.innerHVerts (f k) →
        ∃ E : List ℕ, IsSimplePath S.graph.adj E ∧ E.head? = some a ∧
          (∃ b ∈ Pin (f k), E.getLast? = some b) ∧
          (∀ x ∈ E, x ∈ D.innerHVerts (f k)) ∧
          (∀ t (ht : t + 1 < E.length), E[t]'(by omega) ∉ Pin (f k)) := by
      intro k a ha
      have ho0 := D.hxy_ord (f k) r0
      by_cases haP : a ∈ Pin (f k)
      · exact ⟨[a], ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun _ h => by simp at h⟩,
          rfl, ⟨a, haP, rfl⟩, fun x hx => by simp at hx; subst hx; exact ha, fun _ h => by simp at h⟩
      · rcases ha with h | hX | hY
        · exact (haP h).elim
        · have hhit : ∃ t ∈ D.ring0Arc ⟨(f k).1, by omega⟩, t ∈ Pin (f k) := by
            refine ⟨(D.pO (f k)).verts[D.xLo (f k) r0]'(by omega), ?_,
              (pathSlice_verts_mem _ _ _).mpr ⟨D.xLo (f k) r0, le_rfl, by omega, by omega, rfl⟩⟩
            obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_X r0 (f k) _).mp ⟨D.xLo (f k) r0, le_rfl, ho0.1, by omega, rfl⟩
            have hb := D.ring0Arc_bounds ⟨(f k).1, by omega⟩
            exact (D.ring0Arc_mem ⟨(f k).1, by omega⟩ _).mpr ⟨t, ht1, le_trans ht2 hb.2.1, htlt, heq⟩
          obtain ⟨E, hEp, hEh, ⟨b, hb, hEt⟩, hEsub, hEfree⟩ :=
            ov_path_to_first_hit (T := {x | x ∈ Pin (f k)}) (D.ring0Arc_isSimplePath ⟨(f k).1, by omega⟩) hX hhit
          exact ⟨E, hEp, hEh, ⟨b, hb, hEt⟩, fun x hx => Or.inr (Or.inl (hEsub x hx)), hEfree⟩
        · have hhit : ∃ t ∈ D.ring0Arc (orthYSlot revY w (f k)), t ∈ Pin (f k) := by
            refine ⟨(D.pO (f k)).verts[D.yHi (f k) r0]'ho0.2.2.2.2, ?_,
              (pathSlice_verts_mem _ _ _).mpr ⟨D.yHi (f k) r0, by omega, le_rfl, ho0.2.2.2.2, rfl⟩⟩
            obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_Y r0 (f k) _).mp ⟨D.yHi (f k) r0, ho0.2.2.2.1, le_rfl, ho0.2.2.2.2, rfl⟩
            have hb := D.ring0Arc_bounds (orthYSlot revY w (f k))
            exact (D.ring0Arc_mem (orthYSlot revY w (f k)) _).mpr ⟨t, ht1, by dsimp only [r0] at ht2 ⊢; omega, htlt, heq⟩
          obtain ⟨E, hEp, hEh, ⟨b, hb, hEt⟩, hEsub, hEfree⟩ :=
            ov_path_to_first_hit (T := {x | x ∈ Pin (f k)}) (D.ring0Arc_isSimplePath (orthYSlot revY w (f k))) hY hhit
          exact ⟨E, hEp, hEh, ⟨b, hb, hEt⟩, fun x hx => Or.inr (Or.inr (hEsub x hx)), hEfree⟩
    obtain ⟨E₁, hE1p, hE1h, ⟨b₁, hb1, hE1t⟩, hE1sub, hE1free⟩ := hroute k₁ u.1.1 ((hmem𝒢 (f k₁) u).mp hu)
    obtain ⟨E₂, hE2p, hE2h, ⟨b₂, hb2, hE2t⟩, hE2sub, hE2free⟩ := hroute k₂ v.1.1 ((hmem𝒢 (f k₂) v).mp hv)
    have hE1r_p := ov_isSimplePath_reverse_list hE1p
    have hE1r_h : E₁.reverse.head? = some b₁ := by rw [List.head?_reverse, hE1t]
    have hE1r_t : E₁.reverse.getLast? = some u.1.1 := by rw [List.getLast?_reverse, hE1h]
    have hinter1 : ∀ x ∈ E₁.reverse, x ∈ Jn → x = u.1.1 := by
      intro x hx1 hxJ
      have hxH1 : x ∈ D.innerHVerts (f k₁) := hE1sub x (List.mem_reverse.mp hx1)
      by_contra hxu
      by_cases hxv : x = v.1.1
      · subst hxv; exact hH_disj (f k₁) (f k₂) (hf_sm.injective.ne hk12_ne) _ hxH1 ((hmem𝒢 (f k₂) v).mp hv)
      · exact hJn_in_out x ((ov_mem_pathInner_iff_list hJn_p.2.1 hJn_hd hJn_tl).mpr ⟨hxJ, hxu, hxv⟩) k₁ hxH1
    obtain ⟨S1, hS1p, hS1h, hS1t, hS1m⟩ := ov_simplePath_splice_list hE1r_p hJn_p hE1r_t hJn_hd hinter1
    have hinter2 : ∀ x ∈ S1, x ∈ E₂ → x = v.1.1 := by
      intro x hxS hx2
      have hxH2 : x ∈ D.innerHVerts (f k₂) := hE2sub x hx2
      rcases (hS1m x).mp hxS with hx1 | hxJ
      · exact (hH_disj (f k₁) (f k₂) (hf_sm.injective.ne hk12_ne) x (hE1sub x (List.mem_reverse.mp hx1)) hxH2).elim
      · by_contra hxv
        by_cases hxu : x = u.1.1
        · subst hxu; exact hH_disj (f k₁) (f k₂) (hf_sm.injective.ne hk12_ne) _ ((hmem𝒢 (f k₁) u).mp hu) hxH2
        · exact hJn_in_out x ((ov_mem_pathInner_iff_list hJn_p.2.1 hJn_hd hJn_tl).mpr ⟨hxJ, hxu, hxv⟩) k₂ hxH2
    obtain ⟨R, hRp, hRh, hRt, hRm⟩ := ov_simplePath_splice_list hS1p hE2p (hS1t.trans hJn_tl) hE2h hinter2
    have hR_hd : R.head? = some b₁ := hRh.trans (hS1h.trans hE1r_h)
    have hR_tl : R.getLast? = some b₂ := hRt.trans hE2t
    have hR_mem : ∀ x, x ∈ R ↔ x ∈ E₁ ∨ x ∈ Jn ∨ x ∈ E₂ := fun x => by
      rw [hRm, hS1m, List.mem_reverse]; tauto
    have hb1_mid : M.IsMiddleVertexOn (by omega) k₁ b₁ := by
      rcases (pathSlice_verts_mem _ _ b₁).mp hb1 with ⟨t, ht1, ht2, htlt, rfl⟩; exact hM_mid k₁ t htlt ht1 ht2
    have hb2_mid : M.IsMiddleVertexOn (by omega) k₂ b₂ := by
      rcases (pathSlice_verts_mem _ _ b₂).mp hb2 with ⟨t, ht1, ht2, htlt, rfl⟩; exact hM_mid k₂ t htlt ht1 ht2
    have hb12_ne : b₁ ≠ b₂ := fun h => by
      subst h; exact hH_disj (f k₁) (f k₂) (hf_sm.injective.ne hk12_ne) b₁ (Or.inl hb1) (Or.inl hb2)
    have hR_CI0 : ∀ x ∈ R, x ∈ CI0.verts ∧ x < S.graph.n := fun x hx => by
      rcases (hR_mem x).mp hx with h1 | hJ | h2
      · exact D.innerHVerts_sub_CI0 (f k₁) x (hE1sub x h1)
      · exact hJn_CI0 x hJ
      · exact D.innerHVerts_sub_CI0 (f k₂) x (hE2sub x h2)
    have hR_in_out : ∀ x ∈ pathInner R, x ∉ M.verts := by
      intro x hx hxM
      obtain ⟨hxR, hxb1, hxb2⟩ := (ov_mem_pathInner_iff_list hRp.2.1 hR_hd hR_tl).mp hx
      have hE_last : ∀ (E : List ℕ) (hEp : IsSimplePath S.graph.adj E) (k : Fin w_sub) (b : ℕ),
          E.getLast? = some b → (∀ t (ht : t + 1 < E.length), E[t]'(by omega) ∉ Pin (f k)) →
          x ∈ E → x ∈ Pin (f k) → x ≠ b → False := by
        intro E hEp k b hEt hEfree hxE hxP hxb
        rcases List.mem_iff_getElem.mp hxE with ⟨t, ht, rfl⟩
        by_cases hlast : t + 1 < E.length
        · exact hEfree t hlast hxP
        · have hbe : E[t]'ht = b := by
            rw [List.getLast?_eq_getLast_of_ne_nil hEp.1] at hEt
            rw [← Option.some.inj hEt, List.getLast_eq_getElem]; congr 1; omega
          exact hxb hbe
      rcases hxM with ⟨k, hxkV⟩ | ⟨j, hxjH⟩
      · have hxPin : x ∈ Pin (f k) := by
          dsimp only [M, OrthMeshView.toMesh] at hxkV
          rcases (pathSlice_verts_mem _ _ x).mp hxkV with ⟨t, _, _, htlt, hxt⟩
          have h1 : D.xLo (f k) r0 ≤ t := by
            by_contra hlt; exact D.hxy_not_inner (f k) r0 t htlt (Or.inl (by omega)) (hxt ▸ (hR_CI0 x hxR).1)
          have h2 : t ≤ D.yHi (f k) r0 := by
            by_contra hgt; exact D.hxy_not_inner (f k) r0 t htlt (Or.inr (by omega)) (hxt ▸ (hR_CI0 x hxR).1)
          exact (pathSlice_verts_mem _ _ x).mpr ⟨t, h1, h2, htlt, hxt⟩
        have hxHk : x ∈ D.innerHVerts (f k) := Or.inl hxPin
        rcases (hR_mem x).mp hxR with h1 | hJ | h2
        · have hk_eq : k = k₁ := by
            by_contra hne; exact hH_disj (f k) (f k₁) (hf_sm.injective.ne hne) x hxHk (hE1sub x h1)
          subst hk_eq; exact hE_last E₁ hE1p k b₁ hE1t hE1free h1 hxPin hxb1
        · by_cases hxu : x = u.1.1
          · subst hxu
            have hk_eq : k = k₁ := by
              by_contra hne; exact hH_disj (f k) (f k₁) (hf_sm.injective.ne hne) _ hxHk ((hmem𝒢 (f k₁) u).mp hu)
            subst hk_eq
            have hu_E1 : u.1.1 ∈ E₁ := by
              cases E₁ with | nil => simp at hE1h | cons a _ => simp at hE1h; subst hE1h; exact List.mem_cons_self
            exact hE_last E₁ hE1p k b₁ hE1t hE1free hu_E1 hxPin hxb1
          · by_cases hxv : x = v.1.1
            · subst hxv
              have hk_eq : k = k₂ := by
                by_contra hne; exact hH_disj (f k) (f k₂) (hf_sm.injective.ne hne) _ hxHk ((hmem𝒢 (f k₂) v).mp hv)
              subst hk_eq
              have hv_E2 : v.1.1 ∈ E₂ := by
                cases E₂ with | nil => simp at hE2h | cons a _ => simp at hE2h; subst hE2h; exact List.mem_cons_self
              exact hE_last E₂ hE2p k b₂ hE2t hE2free hv_E2 hxPin hxb2
            · exact hJn_in_out x ((ov_mem_pathInner_iff_list hJn_p.2.1 hJn_hd hJn_tl).mpr ⟨hJ, hxu, hxv⟩) k hxHk
        · have hk_eq : k = k₂ := by
            by_contra hne; exact hH_disj (f k) (f k₂) (hf_sm.injective.ne hne) x hxHk (hE2sub x h2)
          subst hk_eq; exact hE_last E₂ hE2p k b₂ hE2t hE2free h2 hxPin hxb2
      · exact hM_horiz_out j x hxjH (hR_CI0 x hxR).1
    refine ⟨R, k₁, k₂, hkind,
      ⟨hRp, fun x hx => (hR_CI0 x hx).2, hR_in_out, b₁, b₂, hR_hd, hR_tl, hb12_ne,
       k₁, k₂, by rcases hkind with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)],
       hb1_mid, hb2_mid⟩,
      ⟨u, hu, hJhd⟩, ⟨v, hv, hJtl⟩,
      ⟨b₁, hb1, hR_hd⟩, ⟨b₂, hb2, hR_tl⟩, fun x hx => ?_⟩
    rcases (hR_mem x).mp hx with h1 | hJ | h2
    · exact Or.inr (Or.inl (hE1sub x h1))
    · exact Or.inl hJ
    · exact Or.inr (Or.inr (hE2sub x h2))
  choose extR ek1 ek2 hek_ind hek_mj hek_Jhd hek_Jtl hek_hd hek_tl hek_mem using hext_one
  have hek_col_indep : ∀ (a b : {J // J ∈ ℛ₀}), a ≠ b →
      SeqIndep (ek1 a) (ek1 b) ∧ SeqIndep (ek1 a) (ek2 b) ∧
      SeqIndep (ek2 a) (ek1 b) ∧ SeqIndep (ek2 a) (ek2 b) := by
    intro a b hne
    have hne1 : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    obtain ⟨ua, hua, hah⟩ := hek_Jhd a; obtain ⟨va, hva, hat⟩ := hek_Jtl a
    obtain ⟨ub, hub, hbh⟩ := hek_Jhd b; obtain ⟨vb, hvb, hbt⟩ := hek_Jtl b
    exact ⟨hℛ_ind a.1 (hℛ₀_sub a.2) b.1 (hℛ₀_sub b.2) ua (Or.inl hah) ub (Or.inl hbh) (Or.inl hne1) _ _ hua hub,
           hℛ_ind a.1 (hℛ₀_sub a.2) b.1 (hℛ₀_sub b.2) ua (Or.inl hah) vb (Or.inr hbt) (Or.inl hne1) _ _ hua hvb,
           hℛ_ind a.1 (hℛ₀_sub a.2) b.1 (hℛ₀_sub b.2) va (Or.inr hat) ub (Or.inl hbh) (Or.inl hne1) _ _ hva hub,
           hℛ_ind a.1 (hℛ₀_sub a.2) b.1 (hℛ₀_sub b.2) va (Or.inr hat) vb (Or.inr hbt) (Or.inl hne1) _ _ hva hvb⟩
  have hek_disj : ∀ (a b : {J // J ∈ ℛ₀}), a ≠ b → ∀ x ∈ extR a, x ∉ extR b := by
    intro a b hne x hxa hxb
    have hne1 : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have hind := hek_col_indep a b hne
    have hne_col : ∀ k₁ k₂ : Fin w_sub, SeqIndep k₁ k₂ → f k₁ ≠ f k₂ := fun k₁ k₂ hs =>
      hf_sm.injective.ne fun h => by subst h; rcases hs with h | h <;> omega
    have hJ_miss_H : ∀ (c : {J // J ∈ ℛ₀}) (k : Fin w_sub), k ≠ ek1 c → k ≠ ek2 c →
        ∀ y ∈ c.1.map (fun z : V0 => z.1.1), y ∉ D.innerHVerts (f k) := by
      intro c k hk1 hk2 y hy hyH
      rcases List.mem_map.mp hy with ⟨z, hzc, rfl⟩
      obtain ⟨uc, huc, hch⟩ := hek_Jhd c; obtain ⟨vc, hvc, hct⟩ := hek_Jtl c
      have hcs := (hℛ_jumps c.1 (hℛ₀_sub c.2)).1
      have hcin := (hℛ_jumps c.1 (hℛ₀_sub c.2)).2.2.1
      by_cases hzu : z = uc
      · subst hzu; exact hH_disj (f k) (f (ek1 c)) (hf_sm.injective.ne hk1) _ hyH ((hmem𝒢 (f (ek1 c)) z).mp huc)
      · by_cases hzv : z = vc
        · subst hzv; exact hH_disj (f k) (f (ek2 c)) (hf_sm.injective.ne hk2) _ hyH ((hmem𝒢 (f (ek2 c)) z).mp hvc)
        · exact hcin z ((ov_mem_pathInner_iff_list hcs.2.1 hch hct).mpr ⟨hzc, hzu, hzv⟩)
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (hmem𝒢 (f k) z).mpr hyH⟩)
    rcases hek_mem a x hxa with haJ | ha1 | ha2 <;> rcases hek_mem b x hxb with hbJ | hb1 | hb2
    · rcases List.mem_map.mp haJ with ⟨za, hza, rfl⟩
      rcases List.mem_map.mp hbJ with ⟨zb, hzb, heq⟩
      exact hℛ_disj a.1 (hℛ₀_sub a.2) b.1 (hℛ₀_sub b.2) hne1 za hza (Subtype.ext (Fin.ext heq) ▸ hzb)
    · exact hJ_miss_H a (ek1 b) (fun h => by rw [h] at hind; rcases hind.1 with h1 | h1 <;> omega)
        (fun h => by rw [h] at hind; rcases hind.2.2.1 with h1 | h1 <;> omega) x haJ hb1
    · exact hJ_miss_H a (ek2 b) (fun h => by rw [h] at hind; rcases hind.2.1 with h1 | h1 <;> omega)
        (fun h => by rw [h] at hind; rcases hind.2.2.2 with h1 | h1 <;> omega) x haJ hb2
    · exact hJ_miss_H b (ek1 a) (fun h => by rw [h] at hind; rcases hind.1 with h1 | h1 <;> omega)
        (fun h => by rw [h] at hind; rcases hind.2.1 with h1 | h1 <;> omega) x hbJ ha1
    · exact hH_disj _ _ (hne_col _ _ hind.1) x ha1 hb1
    · exact hH_disj _ _ (hne_col _ _ hind.2.1) x ha1 hb2
    · exact hJ_miss_H b (ek2 a) (fun h => by rw [h] at hind; rcases hind.2.2.1 with h1 | h1 <;> omega)
        (fun h => by rw [h] at hind; rcases hind.2.2.2 with h1 | h1 <;> omega) x hbJ ha2
    · exact hH_disj _ _ (hne_col _ _ hind.2.2.1) x ha2 hb1
    · exact hH_disj _ _ (hne_col _ _ hind.2.2.2) x ha2 hb2
  have hek_inj : Function.Injective extR := by
    intro a b heq; by_contra hne
    obtain ⟨u, _, huh⟩ := hek_hd a
    have hu_mem : u ∈ extR a := by
      cases hR : extR a with | nil => simp [hR] at huh | cons x _ => simp [hR] at huh; subst huh; exact List.mem_cons_self
    exact hek_disj a b hne u hu_mem (heq ▸ hu_mem)
  let ℛ_mesh : Finset (List ℕ) := Finset.univ.image extR
  have hℛ_mesh_card : ℛ_mesh.card = p ^ 3 - 2 := by
    rw [Finset.card_image_of_injective _ hek_inj, Finset.card_univ, Fintype.card_coe, hℛ₀_card]
  have hℛ_mesh_jumps : ∀ R ∈ ℛ_mesh, IsMiddleJump S.graph (by omega : 1 ≤ p) M R := by
    intro R hR; rcases Finset.mem_image.mp hR with ⟨a, _, rfl⟩; exact hek_mj a
  have hℛ_mesh_disj : PairwiseDisjointPaths ℛ_mesh := by
    intro R₁ h1 R₂ h2 hne x hx1 hx2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
    exact hek_disj a b (fun h => hne (congrArg extR h)) x hx1 hx2
  have hℛ_mesh_ind : HasIndepMiddleEndpoints (by omega : 1 ≤ p) M ℛ_mesh := by
    intro R₁ h1 R₂ h2 hne u₁ hu₁ u₂ hu₂ i₁ i₂ hm₁ hm₂
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h => hne (congrArg extR h)
    have hmid_col : ∀ (c : {J // J ∈ ℛ₀}) (u : ℕ) (i : Fin w_sub),
        u ∈ pathEnds (extR c) → M.IsMiddleVertexOn (by omega) i u → i = ek1 c ∨ i = ek2 c := by
      intro c u i hu hmi
      rcases hmi with ⟨t, ht, _, _, rfl⟩
      have hu_mem_v : (M.vert i)[t]'ht ∈ M.vert i := List.getElem_mem ht
      dsimp only [M, OrthMeshView.toMesh] at hu_mem_v
      rcases (pathSlice_verts_mem _ _ _).mp hu_mem_v with ⟨m, _, _, hm_lt, heqm⟩
      have hcol_eq : ∀ (k : Fin w_sub), (M.vert i)[t]'ht ∈ Pin (f k) → i = k := by
        intro k hpin
        rcases (pathSlice_verts_mem _ _ _).mp hpin with ⟨m', _, _, hm'_lt, heqm'⟩
        by_contra hne_ik
        exact Set.disjoint_left.mp (D.hpO_disj (f i) (f k) (hf_sm.injective.ne hne_ik))
          (List.getElem_mem hm_lt) ((heqm.trans heqm'.symm) ▸ List.getElem_mem hm'_lt)
      rcases hu with hhd | htl
      · obtain ⟨b₁, hb₁, h1h⟩ := hek_hd c
        left; exact hcol_eq (ek1 c) ((Option.some.inj (hhd.symm.trans h1h)) ▸ hb₁)
      · obtain ⟨b₂, hb₂, h2t⟩ := hek_tl c
        right; exact hcol_eq (ek2 c) ((Option.some.inj (htl.symm.trans h2t)) ▸ hb₂)
    have hind := hek_col_indep a b hab
    rcases hmid_col a u₁ i₁ hu₁ hm₁ with rfl | rfl <;> rcases hmid_col b u₂ i₂ hu₂ hm₂ with rfl | rfl
    · rcases hind.1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · rcases hind.2.1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · rcases hind.2.2.1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · rcases hind.2.2.2 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  obtain ⟨φ, hφ, _⟩ := kt_from_jumps hp hM_is hℛ_mesh_card hℛ_mesh_jumps hℛ_mesh_disj hℛ_mesh_ind
  exact hnoKp ⟨φ, hφ⟩

/-- Unified `[GSW, Lemma 7.1]` jump-elimination step (`pp_jumps` at `d = 4, q = p ^ 3` +
`OrthFullView.no_jump_packing`). -/
theorem OrthFullView.jump_elim {S : Society} {R : Rendition} {T : TracedMap S R}
    (_hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    {p B : ℕ} (hp : 5 ≤ p) (hB : 1 ≤ B) (hps : p < s) (hw : 97 * p ^ 3 * B ≤ w)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ (Z : Finset ℕ) (𝒴 : Finset (Fin w)) (starts : Fin (p ^ 3) → ℕ),
      Z.card < 8 * p ^ 3 ∧
      𝒴.card < 96 * p ^ 3 ∧
      (∀ z ∈ Z, z ∈ CI0.verts) ∧
      (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z) ∧
      (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z) ∧
      (∀ (J : List ℕ) (i₁ i₂ : Fin w),
        IsSimplePath S.graph.adj J → 2 ≤ J.length →
        (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
        (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
        (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
        (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
        SeqIndep i₁ i₂ →
        i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴) ∧
      (∀ b : Fin (p ^ 3), starts b + B ≤ w) ∧
      (∀ b₁ b₂ : Fin (p ^ 3), b₁ < b₂ → starts b₁ + B ≤ starts b₂) ∧
      (∀ (b : Fin (p ^ 3)) (d : ℕ) (_hd : d < B) (hlt : starts b + d < w),
        (⟨starts b + d, hlt⟩ : Fin w) ∉ 𝒴) := by
  classical
  intro r0 CI0
  let Pin : Fin w → List ℕ := fun i =>
    (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
      (by have := D.hxy_ord i r0; omega) (D.hxy_ord i r0).2.2.2.2).verts
  have hPin_path : ∀ i : Fin w, IsSimplePath S.graph.adj (Pin i) := fun i => by
    have hp' := pathSlice_isPathIn (D.hpO_path i).1
      (by have := D.hxy_ord i r0; omega : D.xLo i r0 ≤ D.yHi i r0) (D.hxy_ord i r0).2.2.2.2
    exact ⟨hp'.1, hp'.2.1, fun k hk => ov_path_adj_step hp' k hk⟩
  have hH_disj_set : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → ∀ v ∈ D.innerHVerts i₁, v ∉ D.innerHVerts i₂ :=
    fun i₁ i₂ hne v hv => (D.innerHVerts_disj_col i₁ i₂ hne v hv).2
  let V0 := {v : Fin S.graph.n // v.1 ∈ CI0.verts}
  let G0 : SimpleGraph V0 := {
    Adj := fun u v => S.graph.adj.Adj u.1.1 v.1.1
    symm := ⟨fun _ _ h => S.graph.adj.symm.symm _ _ h⟩
    loopless := ⟨fun u h => S.graph.adj.loopless.irrefl u.1.1 h⟩
  }
  let 𝒢 : Fin w → FinSubgraph G0 := fun i => {
    verts := Finset.univ.filter fun u : V0 => u.1.1 ∈ D.innerHVerts i
    adj := {
      Adj := fun u v =>
        adjAlongList (Pin i) u.1.1 v.1.1 ∨
        adjAlongList (D.ring0Arc ⟨i.1, by omega⟩) u.1.1 v.1.1 ∨
        adjAlongList (D.ring0Arc (orthYSlot revY w i)) u.1.1 v.1.1
      symm := ⟨fun _ _ h => by
        rcases h with h1 | h2 | h3
        · exact Or.inl (adjAlongList_symm h1)
        · exact Or.inr (Or.inl (adjAlongList_symm h2))
        · exact Or.inr (Or.inr (adjAlongList_symm h3))⟩
      loopless := ⟨fun u h => by
        rcases h with h1 | h2 | h3
        · exact adjAlongList_ne (hPin_path i).2.1 h1 rfl
        · exact adjAlongList_ne (D.ring0Arc_isSimplePath _).2.1 h2 rfl
        · exact adjAlongList_ne (D.ring0Arc_isSimplePath _).2.1 h3 rfl⟩
    }
    le := fun _ _ h => by
      rcases h with h1 | h2 | h3
      · exact adjAlongList_adj (hPin_path i).2.2 h1
      · exact adjAlongList_adj (D.ring0Arc_isSimplePath _).2.2 h2
      · exact adjAlongList_adj (D.ring0Arc_isSimplePath _).2.2 h3
    mem_of_adj := fun {_ _} h => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases h with h1 | h2 | h3
      · exact Or.inl (adjAlongList_mem_left h1)
      · exact Or.inr (Or.inl (adjAlongList_mem_left h2))
      · exact Or.inr (Or.inr (adjAlongList_mem_left h3))
  }
  have h𝒢_disj : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → Disjoint (𝒢 i₁).verts (𝒢 i₂).verts := by
    intro i₁ i₂ hne; rw [Finset.disjoint_left]; intro u hu1 hu2
    exact hH_disj_set i₁ i₂ hne u.1.1 (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
  have h𝒢_conn : ∀ i : Fin w, (𝒢 i).IsConnected := by
    intro i
    have hchain_reach : ∀ (L : List ℕ) (hL_sub : ∀ x ∈ L, x ∈ D.innerHVerts i)
        (hL_adj : ∀ k (hk : k + 1 < L.length), adjAlongList L (L[k]'(by omega)) (L[k + 1]'hk) →
          ∀ u v : ((𝒢 i).verts : Set V0), u.1.1.1 = L[k]'(by omega) → v.1.1.1 = L[k + 1]'hk →
            ((𝒢 i).adj.induce ((𝒢 i).verts : Set V0)).Adj u v),
        ∀ (u v : ((𝒢 i).verts : Set V0)), u.1.1.1 ∈ L → v.1.1.1 ∈ L →
          ((𝒢 i).adj.induce ((𝒢 i).verts : Set V0)).Reachable u v := by
      intro L hL_sub hL_adj u v hu hv
      have hpos : 0 < L.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hu)
      let mkV : ∀ k (hk : k < L.length), ((𝒢 i).verts : Set V0) := fun k hk =>
        ⟨⟨⟨L[k]'hk, (D.innerHVerts_sub_CI0 i _ (hL_sub _ (List.getElem_mem hk))).2⟩,
          (D.innerHVerts_sub_CI0 i _ (hL_sub _ (List.getElem_mem hk))).1⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_sub _ (List.getElem_mem hk)⟩)⟩
      have hto0 : ∀ k (hk : k < L.length),
          ((𝒢 i).adj.induce ((𝒢 i).verts : Set V0)).Reachable (mkV 0 hpos) (mkV k hk) := by
        intro k; induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ k ih =>
          intro hk
          exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
            (hL_adj k hk ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩ (mkV k (by omega)) (mkV (k + 1) hk) rfl rfl))
      rcases List.mem_iff_getElem.mp hu with ⟨a, ha, hae⟩
      rcases List.mem_iff_getElem.mp hv with ⟨b, hb, hbe⟩
      have hueq : u = mkV a ha := Subtype.ext (Subtype.ext (Fin.ext hae.symm))
      have hveq : v = mkV b hb := Subtype.ext (Subtype.ext (Fin.ext hbe.symm))
      rw [hueq, hveq]; exact (hto0 a ha).symm.trans (hto0 b hb)
    have ho0 := D.hxy_ord i r0
    have hx_in_P : (D.pO i).verts[D.xLo i r0]'(by omega) ∈ Pin i :=
      (pathSlice_verts_mem _ _ _).mpr ⟨D.xLo i r0, le_rfl, by omega, by omega, rfl⟩
    have hy_in_P : (D.pO i).verts[D.yHi i r0]'ho0.2.2.2.2 ∈ Pin i :=
      (pathSlice_verts_mem _ _ _).mpr ⟨D.yHi i r0, by omega, le_rfl, ho0.2.2.2.2, rfl⟩
    have hx_in_QX : (D.pO i).verts[D.xLo i r0]'(by omega) ∈ D.ring0Arc ⟨i.1, by omega⟩ := by
      obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_X r0 i _).mp ⟨D.xLo i r0, le_rfl, ho0.1, by omega, rfl⟩
      have hb := D.ring0Arc_bounds ⟨i.1, by omega⟩
      exact (D.ring0Arc_mem ⟨i.1, by omega⟩ _).mpr ⟨t, ht1, le_trans ht2 hb.2.1, htlt, heq⟩
    have hy_in_QY : (D.pO i).verts[D.yHi i r0]'ho0.2.2.2.2 ∈ D.ring0Arc (orthYSlot revY w i) := by
      obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_Y r0 i _).mp ⟨D.yHi i r0, ho0.2.2.2.1, le_rfl, ho0.2.2.2.2, rfl⟩
      have hb := D.ring0Arc_bounds (orthYSlot revY w i)
      exact (D.ring0Arc_mem (orthYSlot revY w i) _).mpr ⟨t, ht1, by dsimp only [r0] at ht2 ⊢; omega, htlt, heq⟩
    let vx : ((𝒢 i).verts : Set V0) :=
      ⟨⟨⟨(D.pO i).verts[D.xLo i r0]'(by omega), (D.innerHVerts_sub_CI0 i _ (Or.inl hx_in_P)).2⟩,
        (D.innerHVerts_sub_CI0 i _ (Or.inl hx_in_P)).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hx_in_P⟩⟩
    let vy : ((𝒢 i).verts : Set V0) :=
      ⟨⟨⟨(D.pO i).verts[D.yHi i r0]'ho0.2.2.2.2, (D.innerHVerts_sub_CI0 i _ (Or.inl hy_in_P)).2⟩,
        (D.innerHVerts_sub_CI0 i _ (Or.inl hy_in_P)).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hy_in_P⟩⟩
    have hP_reach := hchain_reach (Pin i) (fun _ h => Or.inl h) (fun _ _ hadj _ _ hu hv => Or.inl (hu ▸ hv ▸ hadj))
    have hQX_reach := hchain_reach (D.ring0Arc ⟨i.1, by omega⟩) (fun _ h => Or.inr (Or.inl h)) (fun _ _ hadj _ _ hu hv => Or.inr (Or.inl (hu ▸ hv ▸ hadj)))
    have hQY_reach := hchain_reach (D.ring0Arc (orthYSlot revY w i)) (fun _ h => Or.inr (Or.inr h)) (fun _ _ hadj _ _ hu hv => Or.inr (Or.inr (hu ▸ hv ▸ hadj)))
    have hto_vx : ∀ u : ((𝒢 i).verts : Set V0),
        ((𝒢 i).adj.induce ((𝒢 i).verts : Set V0)).Reachable u vx := by
      intro u
      rcases (Finset.mem_filter.mp u.2).2 with hP | hX | hY
      · exact hP_reach u vx hP hx_in_P
      · exact hQX_reach u vx hX hx_in_QX
      · exact (hQY_reach u vy hY hy_in_QY).trans (hP_reach vy vx hy_in_P hx_in_P)
    exact { preconnected := fun u v => (hto_vx u).trans (hto_vx v).symm, nonempty := ⟨vx⟩ }
  have h𝒢_deg : ∀ i : Fin w, (𝒢 i).MaxDegAtMost 4 := by
    intro i u _
    obtain ⟨sP, hsP_c, hsP⟩ := adjAlongList_neighbors_subset (hPin_path i).2.1 u.1.1
    obtain ⟨sX, hsX_c, hsX⟩ := adjAlongList_neighbors_subset (D.ring0Arc_isSimplePath ⟨i.1, by omega⟩).2.1 u.1.1
    obtain ⟨sY, hsY_c, hsY⟩ := adjAlongList_neighbors_subset (D.ring0Arc_isSimplePath (orthYSlot revY w i)).2.1 u.1.1
    have hdisj_XY : ∀ x ∈ D.ring0Arc ⟨i.1, by omega⟩, x ∉ D.ring0Arc (orthYSlot revY w i) :=
      D.ring0Arc_disj _ _ (orthYSlot_ne_X revY w i i)
    let bound : Finset ℕ := sP ∪ (if u.1.1 ∈ D.ring0Arc ⟨i.1, by omega⟩ then sX else sY)
    have hbound_c : bound.card ≤ 4 := by
      have h1 := Finset.card_union_le sP (if u.1.1 ∈ D.ring0Arc ⟨i.1, by omega⟩ then sX else sY)
      dsimp only [bound]; split_ifs at h1 ⊢ <;> omega
    have hsub : ((𝒢 i).verts.filter ((𝒢 i).adj.Adj u)).image (fun v : V0 => v.1.1) ⊆ bound := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rcases (Finset.mem_filter.mp hv).2 with hP | hX | hY
      · exact Finset.mem_union_left _ (hsP _ hP)
      · refine Finset.mem_union_right _ ?_; rw [ite_eq_left (adjAlongList_mem_left hX)]; exact hsX _ hX
      · refine Finset.mem_union_right _ ?_
        have hnotX : u.1.1 ∉ D.ring0Arc ⟨i.1, by omega⟩ := fun h => hdisj_XY _ h (adjAlongList_mem_left hY)
        rw [ite_eq_right hnotX]; exact hsY _ hY
    have hinj : Function.Injective (fun v : V0 => v.1.1) := fun a b h => Subtype.ext (Fin.ext h)
    have hdeg_eq : (𝒢 i).deg u = ((𝒢 i).verts.filter ((𝒢 i).adj.Adj u)).card := by
      unfold FinSubgraph.deg; congr 1; ext v; simp
    rw [hdeg_eq]
    calc ((𝒢 i).verts.filter ((𝒢 i).adj.Adj u)).card
        = (((𝒢 i).verts.filter ((𝒢 i).adj.Adj u)).image (fun v : V0 => v.1.1)).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ bound.card := Finset.card_le_card hsub
      _ ≤ 4 := hbound_c
  have hq_pos : 1 ≤ p ^ 3 := by have : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3; omega
  rcases pp_jumps (by omega : 1 ≤ 4) hq_pos 𝒢 h𝒢_disj h𝒢_conn h𝒢_deg with
      ⟨w_sub, f, ℛ, hf_sm, hℛ_card, hℛ_jumps, hℛ_disj, hℛ_ind⟩ |
      ⟨Z0, 𝒴, hZ0_card, h𝒴_card, hZ0_sub, hZ0_jumps⟩
  · exact (D.no_jump_packing hCyl hp hps hnoKp 𝒢
      (fun i u => by simp [𝒢]) f hf_sm ℛ hℛ_card hℛ_jumps hℛ_disj hℛ_ind).elim
  · let Z : Finset ℕ := Z0.image (fun u : V0 => u.1.1)
    have hZ_card : Z.card < 8 * p ^ 3 := (Finset.card_image_le).trans_lt hZ0_card
    have h𝒴_card' : 𝒴.card < 96 * p ^ 3 := by omega
    have hZ_CI0 : ∀ z ∈ Z, z ∈ CI0.verts := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩; exact u.2
    have hH_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z := by
      intro i hi v hv hvZ
      rcases Finset.mem_image.mp hvZ with ⟨u, huZ0, hvu⟩
      have hu_in_seq : u ∈ seqVerts 𝒢 := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu ▸ hv⟩⟩
      rcases Finset.mem_biUnion.mp (hZ0_sub (Finset.mem_inter.mpr ⟨huZ0, hu_in_seq⟩)) with ⟨j, hj𝒴, huj⟩
      exact hH_disj_set i j (fun h => hi (h ▸ hj𝒴)) v hv (hvu ▸ (Finset.mem_filter.mp huj).2)
    have hpO_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z := by
      intro i hi v hv hvZ
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
      have hvCI := hZ_CI0 _ hvZ
      have h1 : D.xLo i r0 ≤ k := by by_contra hlt; exact D.hxy_not_inner i r0 k hk (Or.inl (by omega)) hvCI
      have h2 : k ≤ D.yHi i r0 := by by_contra hgt; exact D.hxy_not_inner i r0 k hk (Or.inr (by omega)) hvCI
      exact hH_noZ i hi _ (Or.inl ((pathSlice_verts_mem _ _ _).mpr ⟨k, h1, h2, hk, rfl⟩)) hvZ
    have hno_jumps : ∀ (J : List ℕ) (i₁ i₂ : Fin w),
        IsSimplePath S.graph.adj J → 2 ≤ J.length →
        (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
        (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
        (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
        (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
        SeqIndep i₁ i₂ → i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴 := by
      intro J i₁ i₂ hJp hJlen hJCI hJin ⟨u, hu, hJhd⟩ ⟨v, hv, hJtl⟩ hind
      have hJlt : ∀ x ∈ J, x < S.graph.n := fun x hx => by
        rcases (hJCI x hx).1 with hI | hC
        · exact (T.inner_outer_partition hR hCyl arcChoice
            (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)).1.1 x hI
        · exact (hN.grounded r0).1.2.2.2.2.1 x hC
      let J0 : List V0 := List.ofFn fun k : Fin J.length =>
        ⟨⟨J[k.1]'k.2, hJlt _ (List.getElem_mem k.2)⟩, (hJCI _ (List.getElem_mem k.2)).1⟩
      have hJ0_val : J0.map (fun a : V0 => a.1.1) = J :=
        List.ext_getElem (by simp [J0]) fun k hk1 hk2 => by simp [J0]
      have hJ0_p : IsSimplePath G0 J0 := by
        refine ⟨List.ne_nil_of_length_pos (by simp [J0]; omega), ?_, ?_⟩
        · rw [show J0 = _ from rfl, List.nodup_ofFn]; intro a b hab
          exact Fin.ext ((hJp.2.1.getElem_inj_iff).mp (congrArg (fun z : V0 => z.1.1) hab))
        · intro k hk; simp only [J0, List.length_ofFn] at hk; simp only [J0, List.getElem_ofFn]; exact hJp.2.2 k hk
      have hJ0_noZ : ∀ a ∈ J0, a ∉ Z0 := fun a ha haZ0 =>
        (hJCI a.1.1 (by rw [← hJ0_val]; exact List.mem_map_of_mem ha)).2 (Finset.mem_image.mpr ⟨a, haZ0, rfl⟩)
      have hJ0_hd : ∃ u0 ∈ (𝒢 i₁).verts, J0.head? = some u0 := by
        have hpos : 0 < J.length := by omega
        have h0eq : J[0]'hpos = u := by
          rw [List.head?_eq_some_head hJp.1, List.head_eq_getElem_zero] at hJhd; exact Option.some.inj hJhd
        let u0 : V0 := ⟨⟨J[0]'hpos, hJlt _ (List.getElem_mem hpos)⟩, (hJCI _ (List.getElem_mem hpos)).1⟩
        refine ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change J[0]'hpos ∈ D.innerHVerts i₁; rw [h0eq]; exact hu⟩, ?_⟩
        rw [List.head?_eq_some_head hJ0_p.1, List.head_eq_getElem_zero]; simp [J0, u0]
      have hJ0_tl : ∃ v0 ∈ (𝒢 i₂).verts, J0.getLast? = some v0 := by
        have hpos : 0 < J.length := by omega
        have hleq : J[J.length - 1]'(by omega) = v := by
          rw [List.getLast?_eq_getLast_of_ne_nil hJp.1, List.getLast_eq_getElem] at hJtl; exact Option.some.inj hJtl
        let v0 : V0 := ⟨⟨J[J.length - 1]'(by omega), hJlt _ (List.getElem_mem _)⟩, (hJCI _ (List.getElem_mem _)).1⟩
        refine ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change J[J.length - 1]'(by omega) ∈ D.innerHVerts i₂; rw [hleq]; exact hv⟩, ?_⟩
        rw [List.getLast?_eq_getLast_of_ne_nil hJ0_p.1, List.getLast_eq_getElem]
        simp only [J0, List.length_ofFn, List.getElem_ofFn]; rfl
      have hJ0_in : ∀ a ∈ pathInner J0, a ∉ seqVerts 𝒢 := by
        intro a ha haSeq
        rcases Finset.mem_biUnion.mp haSeq with ⟨j, _, haj⟩
        obtain ⟨u0, _, hu0h⟩ := hJ0_hd; obtain ⟨v0, _, hv0t⟩ := hJ0_tl
        have ha_m := (ov_mem_pathInner_iff_list hJ0_p.2.1 hu0h hv0t).mp ha
        have haJ : a.1.1 ∈ J := by rw [← hJ0_val]; exact List.mem_map_of_mem ha_m.1
        have hu0v : u0.1.1 = u := by
          have := congrArg (Option.map (fun z : V0 => z.1.1)) hu0h
          rw [← List.head?_map, hJ0_val, hJhd] at this; exact Option.some.inj this.symm
        have hv0v : v0.1.1 = v := by
          have := congrArg (Option.map (fun z : V0 => z.1.1)) hv0t
          rw [← List.getLast?_map, hJ0_val, hJtl] at this; exact Option.some.inj this.symm
        have ha_inJ : a.1.1 ∈ pathInner J := (ov_mem_pathInner_iff_list hJp.2.1 hJhd hJtl).mpr
          ⟨haJ, fun h => ha_m.2.1 (Subtype.ext (Fin.ext (h.trans hu0v.symm))),
                fun h => ha_m.2.2 (Subtype.ext (Fin.ext (h.trans hv0v.symm)))⟩
        exact hJin a.1.1 ha_inJ j (Finset.mem_filter.mp haj).2
      have hJ0_jump : IsSeqJump G0 𝒢 J0 :=
        ⟨hJ0_p, by simp [J0]; exact hJlen, hJ0_in, i₁, i₂, hind, hJ0_hd, hJ0_tl⟩
      obtain ⟨u0, hu0, hu0h⟩ := hJ0_hd; obtain ⟨v0, hv0, hv0t⟩ := hJ0_tl
      rcases Finset.mem_biUnion.mp (hZ0_jumps J0 hJ0_jump hJ0_noZ u0 (Or.inl hu0h)) with ⟨j₁, hj1𝒴, hu0j1⟩
      rcases Finset.mem_biUnion.mp (hZ0_jumps J0 hJ0_jump hJ0_noZ v0 (Or.inr hv0t)) with ⟨j₂, hj2𝒴, hv0j2⟩
      have heq1 : i₁ = j₁ := by by_contra hne; exact Finset.disjoint_left.mp (h𝒢_disj i₁ j₁ hne) hu0 hu0j1
      have heq2 : i₂ = j₂ := by by_contra hne; exact Finset.disjoint_left.mp (h𝒢_disj i₂ j₂ hne) hv0 hv0j2
      exact ⟨heq1 ▸ hj1𝒴, heq2 ▸ hj2𝒴⟩
    obtain ⟨starts, hsb, hso, hsc⟩ := extract_clean_blocks (M := 96 * p ^ 3) (k := p ^ 3) hB
      (by have h97 : 96 * p ^ 3 + p ^ 3 = 97 * p ^ 3 := by omega
          rw [h97]; exact hw) 𝒴 (by omega)
    exact ⟨Z, 𝒴, starts, hZ_card, h𝒴_card', hZ_CI0, hH_noZ, hpO_noZ, hno_jumps, hsb, hso, hsc⟩

/-! ## Planar (`OrthTransData`) public definitions and thin wrappers -/

/-- The `q`-th arc (`q : Fin (2 * w)`) of `C 0` partitioning `V(C 0)` around the `2w` contacts
of an `OrthTransData` `D`. -/
@[expose] def OrthTransData.ring0Arc {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (q : Fin (2 * w)) : List ℕ :=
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

/-- The `i`-th inner subgraph vertex set `H_verts i = V(P_i ∩ CI_0) ∪ Q_{X, i} ∪ Q_{Y, i}` inside
`CI_0.verts` (the fixed degree-`≤ 4` sequence for `[GSW, Lemma 7.1]`). -/
@[expose] def OrthTransData.innerHVerts {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) : Set ℕ :=
  let r0 : Fin s := ⟨0, hs⟩
  {v | v ∈ (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
          (by have := D.hxy_ord i r0; omega) (D.hxy_ord i r0).2.2.2.2).verts ∨
       v ∈ D.ring0Arc ⟨i.1, by omega⟩ ∨
       v ∈ D.ring0Arc ⟨2 * w - 1 - i.1, by omega⟩}

/-- Every vertex of `C 0` belongs to `D.innerHVerts i` for some `i : Fin w`. -/
theorem OrthTransData.ring0_subset_innerHVerts {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) {v : ℕ} (hv : v ∈ (C ⟨0, hs⟩).verts) :
    ∃ i : Fin w, v ∈ D.innerHVerts i :=
  D.toFullView.ring0_subset_innerHVerts hv

/-- Fixed `[GSW, Lemma 7.1]` jump-elimination step for `OrthTransData`. -/
theorem OrthTransData.jump_elim {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {p B : ℕ} (hp : 5 ≤ p) (hB : 1 ≤ B) (hps : p < s) (hw : 97 * p ^ 3 * B ≤ w)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ (Z : Finset ℕ) (𝒴 : Finset (Fin w)) (starts : Fin (p ^ 3) → ℕ),
      Z.card < 8 * p ^ 3 ∧
      𝒴.card < 96 * p ^ 3 ∧
      (∀ z ∈ Z, z ∈ CI0.verts) ∧
      (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z) ∧
      (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z) ∧
      (∀ (J : List ℕ) (i₁ i₂ : Fin w),
        IsSimplePath S.graph.adj J → 2 ≤ J.length →
        (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
        (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
        (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
        (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
        SeqIndep i₁ i₂ →
        i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴) ∧
      (∀ b : Fin (p ^ 3), starts b + B ≤ w) ∧
      (∀ b₁ b₂ : Fin (p ^ 3), b₁ < b₂ → starts b₁ + B ≤ starts b₂) ∧
      (∀ (b : Fin (p ^ 3)) (d : ℕ) (_hd : d < B) (hlt : starts b + d < w),
        (⟨starts b + d, hlt⟩ : Fin w) ∉ 𝒴) :=
  D.toFullView.jump_elim hS hCyl hp hB hps hw hnoKp

end

end Wall

end MinorDecomp
