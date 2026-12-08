module

public import MinorDecomp.Wall.JumpElim
public import MinorDecomp.Wall.BlockSubtrans
public import MinorDecomp.Wall.NonIsolatedHelpers
public import MinorDecomp.Nest.KTW44
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import MinorDecomp.Wram.FastArithHook

namespace MinorDecomp

namespace Wall

/-! ## Extracting a `CI_0`-jump from `InnerSide(L, Rf)` to `OuterSide(L, Rf)` via `ktw_lemma_4_4` -/

/-- Vertices of `(⋃_j D.innerHVerts j) \ (V(pO L) ∪ V(pO Rf))` on the strip-interior side (`j ∈ [L .. Rf]`). -/
@[expose] public def InnerSide {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (L Rf : Fin w) (v : ℕ) : Prop :=
  (∃ j : Fin w, L.1 < j.1 ∧ j.1 < Rf.1 ∧ v ∈ D.innerHVerts j) ∨
  (v ∈ D.ring0Arc ⟨L.1, by omega⟩ ∧ v ∉ (D.pO L).verts) ∨
  (v ∈ D.ring0Arc ⟨2 * w - 1 - Rf.1, by omega⟩ ∧ v ∉ (D.pO Rf).verts)

/-- Vertices of `(⋃_j D.innerHVerts j) \ (V(pO L) ∪ V(pO Rf))` on the strip-exterior side (`j ≤ L ∨ j ≥ Rf`). -/
@[expose] public def OuterSide {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (L Rf : Fin w) (v : ℕ) : Prop :=
  (∃ j : Fin w, (j.1 < L.1 ∨ Rf.1 < j.1) ∧ v ∈ D.innerHVerts j) ∨
  (v ∈ D.ring0Arc ⟨2 * w - 1 - L.1, by omega⟩ ∧ v ∉ (D.pO L).verts) ∨
  (v ∈ D.ring0Arc ⟨Rf.1, by omega⟩ ∧ v ∉ (D.pO Rf).verts)

private lemma ring0_arc_walk_col {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) (t₁ t₂ : ℕ)
    (ht1 : t₁ < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length)
    (ht2 : t₂ < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length)
    (hsame :
      let r0 : Fin s := ⟨0, hs⟩
      let qX : Fin (2 * w) := ⟨col.1, by omega⟩
      let qY : Fin (2 * w) := ⟨2 * w - 1 - col.1, by omega⟩
      ((D.cHi r0 qX < t₁ ∧ t₁ < D.cLo r0 qY ∧ D.cHi r0 qX < t₂ ∧ t₂ < D.cLo r0 qY) ∨
       ((t₁ < D.cLo r0 qX ∨ D.cHi r0 qY < t₁) ∧ (t₂ < D.cLo r0 qX ∨ D.cHi r0 qY < t₂)))) :
    let r0 : Fin s := ⟨0, hs⟩
    let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
    ∃ A : List ℕ, A ≠ [] ∧ A.head? = some (ov[t₁]'ht1) ∧ A.getLast? = some (ov[t₂]'ht2) ∧
      (∀ x ∈ A, x ∈ (C r0).verts ∧ x ∉ (D.pO col).verts) ∧
      (∀ k (hk : k + 1 < A.length),
        ∃ e : Fin S.graph.m, e.1 ∈ (C r0).edges ∧
          Joins (S.graph.edge e) (A[k]'(by omega)) (A[k + 1]'hk) ∧
          S.graph.adj.Adj (A[k]'(by omega)) (A[k + 1]'hk)) := by
  intro r0 ov
  have hL2 : 2 ≤ (D.ringCyc r0).verts.length := by
    have h0 := D.hc_bounds r0 ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r0 ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r0 (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  have hov_len : ov.length = (D.ringCyc r0).verts.length := by simp [ov]
  have hov_nd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hov_mem_C0 : ∀ t (ht : t < ov.length), ov[t]'ht ∈ (C r0).verts := fun t ht =>
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hov_not_pO : ∀ (c : Fin w) (t : ℕ) (ht : t < ov.length),
      ¬ (D.cLo r0 ⟨c.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨c.1, by omega⟩) →
      ¬ (D.cLo r0 ⟨2 * w - 1 - c.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨2 * w - 1 - c.1, by omega⟩) →
      ov[t]'ht ∉ (D.pO c).verts := by
    intro c t ht hnotX hnotY hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
    rcases (D.hxy_mem_C c r0 k hk).mp (hgk ▸ hov_mem_C0 t ht) with hX | hY
    · obtain ⟨t', ht1, ht2, htlt', heq⟩ := (D.hc_mem_X r0 c _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact hnotX ⟨by omega, by omega⟩
    · obtain ⟨t', ht1, ht2, htlt', heq⟩ := (D.hc_mem_Y r0 c _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact hnotY ⟨by omega, by omega⟩
  let qX : Fin (2 * w) := ⟨col.1, by omega⟩
  let qY : Fin (2 * w) := ⟨2 * w - 1 - col.1, by omega⟩
  have hq_s := D.hc_strict r0 (show qX < qY from Fin.mk_lt_mk.mpr (by omega))
  have hqXb := D.hc_bounds r0 qX; have hqYb := D.hc_bounds r0 qY
  have hstep_C0 : ∀ k : ℕ, ∃ e : Fin S.graph.m, e.1 ∈ (C r0).edges ∧
      Joins (S.graph.edge e)
        (ov[k % ov.length]'(Nat.mod_lt _ (by omega)))
        (ov[(k + 1) % ov.length]'(Nat.mod_lt _ (by omega))) ∧
      S.graph.adj.Adj
        (ov[k % ov.length]'(Nat.mod_lt _ (by omega)))
        (ov[(k + 1) % ov.length]'(Nat.mod_lt _ (by omega))) := by
    intro k
    have hadj := cycle_adj_rot_ni (D.hringCyc_isCycle r0) hL2 (D.rot r0) k
    have hlen : (D.ringCyc r0).verts.length = (D.ringCyc r0).edges.length := (D.hringCyc_isCycle r0).2.1.symm
    let idx := (k % (D.ringCyc r0).verts.length + D.rot r0) % (D.ringCyc r0).verts.length
    have hidx_lt : idx < (D.ringCyc r0).edges.length := by rw [← hlen]; exact Nat.mod_lt _ (by omega)
    obtain ⟨hlt, hjo⟩ := (D.hringCyc_isCycle r0).2.2.2.2.2 ⟨idx, hidx_lt⟩
    refine ⟨⟨(D.ringCyc r0).edges[idx]'hidx_lt, hlt⟩, (D.hringCyc_edges r0 _).mp (List.getElem_mem hidx_lt),
      ?_, by simpa only [hov_len] using hadj⟩
    have h1 : (D.ringCyc r0).verts.getD idx 0 = ov[k % ov.length]'(Nat.mod_lt _ (by omega)) := by
      rw [List.getD_eq_getElem (D.ringCyc r0).verts 0 (n := idx) (Nat.mod_lt _ (by omega))]
      dsimp only [ov]; rw [List.getElem_rotate]; congr 1
      simp only [List.length_rotate, idx]
    have h2 : (D.ringCyc r0).verts.getD ((idx + 1) % (D.ringCyc r0).verts.length) 0 =
        ov[(k + 1) % ov.length]'(Nat.mod_lt _ (by omega)) := by
      rw [List.getD_eq_getElem (D.ringCyc r0).verts 0 (n := (idx + 1) % (D.ringCyc r0).verts.length) (Nat.mod_lt _ (by omega))]
      dsimp only [ov]; rw [List.getElem_rotate]; congr 1
      simp only [List.length_rotate, idx]
      calc ((k % (D.ringCyc r0).verts.length + D.rot r0) % (D.ringCyc r0).verts.length + 1) % (D.ringCyc r0).verts.length
          = (k % (D.ringCyc r0).verts.length + D.rot r0 + 1) % (D.ringCyc r0).verts.length := Nat.mod_add_mod _ _ _
        _ = (k % (D.ringCyc r0).verts.length + (D.rot r0 + 1)) % (D.ringCyc r0).verts.length := by rw [Nat.add_assoc]
        _ = (k + (D.rot r0 + 1)) % (D.ringCyc r0).verts.length := Nat.mod_add_mod _ _ _
        _ = (k + 1 + D.rot r0) % (D.ringCyc r0).verts.length := by congr 1; omega
        _ = ((k + 1) % (D.ringCyc r0).verts.length + D.rot r0) % (D.ringCyc r0).verts.length := (Nat.mod_add_mod _ _ _).symm
    rwa [h1, h2] at hjo
  have hmk_fwd : ∀ (s d : ℕ) (hs_lt : s < ov.length)
      (hsafe : ∀ j ≤ d, let t := (s + j) % ov.length;
        (D.cHi r0 qX < t ∧ t < D.cLo r0 qY) ∨ (t < D.cLo r0 qX ∨ D.cHi r0 qY < t)),
      ∃ A : List ℕ, A ≠ [] ∧ A.head? = some (ov[s]'hs_lt) ∧
        A.getLast? = some (ov[(s + d) % ov.length]'(Nat.mod_lt _ (by omega))) ∧
        (∀ x ∈ A, x ∈ (C r0).verts ∧ x ∉ (D.pO col).verts) ∧
        (∀ k (hk : k + 1 < A.length), ∃ e : Fin S.graph.m, e.1 ∈ (C r0).edges ∧
          Joins (S.graph.edge e) (A[k]'(by omega)) (A[k + 1]'hk) ∧
          S.graph.adj.Adj (A[k]'(by omega)) (A[k + 1]'hk)) := by
    intro s d hs_lt hsafe
    let A := List.ofFn fun j : Fin (d + 1) => ov[(s + j.1) % ov.length]'(Nat.mod_lt _ (by omega))
    refine ⟨A, List.ne_nil_of_length_pos (by simp [A]), ?_, ?_, ?_, ?_⟩
    · rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by simp [A])), List.head_eq_getElem_zero]
      simp only [A, List.getElem_ofFn, Nat.add_zero, Nat.mod_eq_of_lt hs_lt]
    · rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by simp [A])), List.getLast_eq_getElem]
      simp only [A, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel]
    · intro x hx; simp only [A, List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
      have hs := hsafe j.1 (by omega)
      exact ⟨hov_mem_C0 _ _, hov_not_pO col _ _ (by dsimp only [qX, qY] at *; omega) (by dsimp only [qX, qY] at *; omega)⟩
    · intro k hk; simp only [A, List.length_ofFn] at hk; simp only [A, List.getElem_ofFn]
      have h1 : s + (k + 1) = s + k + 1 := by omega
      simpa only [h1] using hstep_C0 (s + k)
  have hrev_walk : ∀ {u v : ℕ} {A : List ℕ},
      A ≠ [] → A.head? = some u → A.getLast? = some v →
      (∀ x ∈ A, x ∈ (C r0).verts ∧ x ∉ (D.pO col).verts) →
      (∀ k (hk : k + 1 < A.length), ∃ e : Fin S.graph.m, e.1 ∈ (C r0).edges ∧
        Joins (S.graph.edge e) (A[k]'(by omega)) (A[k + 1]'hk) ∧
        S.graph.adj.Adj (A[k]'(by omega)) (A[k + 1]'hk)) →
      ∃ A' : List ℕ, A' ≠ [] ∧ A'.head? = some v ∧ A'.getLast? = some u ∧
        (∀ x ∈ A', x ∈ (C r0).verts ∧ x ∉ (D.pO col).verts) ∧
        (∀ k (hk : k + 1 < A'.length), ∃ e : Fin S.graph.m, e.1 ∈ (C r0).edges ∧
          Joins (S.graph.edge e) (A'[k]'(by omega)) (A'[k + 1]'hk) ∧
          S.graph.adj.Adj (A'[k]'(by omega)) (A'[k + 1]'hk)) := by
    intro u v A hne hh ht hsub hst
    refine ⟨A.reverse, by simpa using hne, by rw [List.head?_reverse, ht], by rw [List.getLast?_reverse, hh],
      fun x hx => hsub x (List.mem_reverse.mp hx), fun k hk => ?_⟩
    rw [List.length_reverse] at hk; rw [List.getElem_reverse, List.getElem_reverse]
    obtain ⟨e, he, hjo, hadj⟩ := hst (A.length - 1 - (k + 1)) (by omega)
    have h1 : A.length - 1 - (k + 1) + 1 = A.length - 1 - k := by omega
    have hjo' : Joins (S.graph.edge e) (A[A.length - 1 - (k + 1)]'(by omega)) (A[A.length - 1 - k]'(by omega)) := by
      simpa only [h1] using hjo
    have hadj' : S.graph.adj.Adj (A[A.length - 1 - (k + 1)]'(by omega)) (A[A.length - 1 - k]'(by omega)) := by
      simpa only [h1] using hadj
    exact ⟨e, he, by unfold Joins; exact Or.symm hjo', hadj'.symm⟩
  change ((D.cHi r0 qX < t₁ ∧ t₁ < D.cLo r0 qY ∧ D.cHi r0 qX < t₂ ∧ t₂ < D.cLo r0 qY) ∨
       ((t₁ < D.cLo r0 qX ∨ D.cHi r0 qY < t₁) ∧ (t₂ < D.cLo r0 qX ∨ D.cHi r0 qY < t₂))) at hsame
  change t₁ < ov.length at ht1
  change t₂ < ov.length at ht2
  rcases hsame with ⟨h1l, h1h, h2l, h2h⟩ | ⟨hs1, hs2⟩
  · by_cases h12 : t₁ ≤ t₂
    · obtain ⟨A, hne, hh, ht, hsub, hst⟩ := hmk_fwd t₁ (t₂ - t₁) ht1 (fun j hj => by
        have hm : (t₁ + j) % ov.length = t₁ + j := Nat.mod_eq_of_lt (by omega)
        rw [hm]; exact Or.inl ⟨by omega, by omega⟩)
      have hmod : (t₁ + (t₂ - t₁)) % ov.length = t₂ := by rw [show t₁ + (t₂ - t₁) = t₂ by omega]; exact Nat.mod_eq_of_lt ht2
      exact ⟨A, hne, hh, by simpa only [hmod] using ht, hsub, hst⟩
    · obtain ⟨A, hne, hh, ht, hsub, hst⟩ := hmk_fwd t₂ (t₁ - t₂) ht2 (fun j hj => by
        have hm : (t₂ + j) % ov.length = t₂ + j := Nat.mod_eq_of_lt (by omega)
        rw [hm]; exact Or.inl ⟨by omega, by omega⟩)
      have hmod : (t₂ + (t₁ - t₂)) % ov.length = t₁ := by rw [show t₂ + (t₁ - t₂) = t₁ by omega]; exact Nat.mod_eq_of_lt ht1
      exact hrev_walk hne hh (by simpa only [hmod] using ht) hsub hst
  · let lin : ℕ → ℕ := fun t => if D.cHi r0 qY < t then t else t + ov.length
    have hlin_mod : ∀ t < ov.length, lin t % ov.length = t := fun t ht => by
      dsimp only [lin]; split_ifs
      · exact Nat.mod_eq_of_lt ht
      · rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt ht
    have hlin_safe : ∀ x, D.cHi r0 qY < x → x < D.cLo r0 qX + ov.length →
        x % ov.length < D.cLo r0 qX ∨ D.cHi r0 qY < x % ov.length := fun x h1 h2 => by
      by_cases hx : x < ov.length
      · rw [Nat.mod_eq_of_lt hx]; exact Or.inr h1
      · have hm : x % ov.length = x - ov.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm]; exact Or.inl (by omega)
    have hlin1 : D.cHi r0 qY < lin t₁ ∧ lin t₁ < D.cLo r0 qX + ov.length := by
      dsimp only [lin]; rcases hs1 with h | h <;> (split_ifs <;> omega)
    have hlin2 : D.cHi r0 qY < lin t₂ ∧ lin t₂ < D.cLo r0 qX + ov.length := by
      dsimp only [lin]; rcases hs2 with h | h <;> (split_ifs <;> omega)
    by_cases h12 : lin t₁ ≤ lin t₂
    · obtain ⟨A, hne, hh, ht, hsub, hst⟩ := hmk_fwd t₁ (lin t₂ - lin t₁) ht1 (fun j hj => by
        have hm : (t₁ + j) % ov.length = (lin t₁ + j) % ov.length :=
          calc (t₁ + j) % ov.length = (lin t₁ % ov.length + j) % ov.length := by rw [hlin_mod t₁ ht1]
            _ = (lin t₁ + j) % ov.length := Nat.mod_add_mod _ _ _
        rw [hm]; exact Or.inr (hlin_safe (lin t₁ + j) (by omega) (by omega)))
      have hmod : (t₁ + (lin t₂ - lin t₁)) % ov.length = t₂ :=
        calc (t₁ + (lin t₂ - lin t₁)) % ov.length
            = (lin t₁ % ov.length + (lin t₂ - lin t₁)) % ov.length := by rw [hlin_mod t₁ ht1]
          _ = (lin t₁ + (lin t₂ - lin t₁)) % ov.length := Nat.mod_add_mod _ _ _
          _ = lin t₂ % ov.length := by rw [show lin t₁ + (lin t₂ - lin t₁) = lin t₂ by omega]
          _ = t₂ := hlin_mod t₂ ht2
      exact ⟨A, hne, hh, by simpa only [hmod] using ht, hsub, hst⟩
    · obtain ⟨A, hne, hh, ht, hsub, hst⟩ := hmk_fwd t₂ (lin t₁ - lin t₂) ht2 (fun j hj => by
        have hm : (t₂ + j) % ov.length = (lin t₂ + j) % ov.length :=
          calc (t₂ + j) % ov.length = (lin t₂ % ov.length + j) % ov.length := by rw [hlin_mod t₂ ht2]
            _ = (lin t₂ + j) % ov.length := Nat.mod_add_mod _ _ _
        rw [hm]; exact Or.inr (hlin_safe (lin t₂ + j) (by omega) (by omega)))
      have hmod : (t₂ + (lin t₁ - lin t₂)) % ov.length = t₁ :=
        calc (t₂ + (lin t₁ - lin t₂)) % ov.length
            = (lin t₂ % ov.length + (lin t₁ - lin t₂)) % ov.length := by rw [hlin_mod t₂ ht2]
          _ = (lin t₂ + (lin t₁ - lin t₂)) % ov.length := Nat.mod_add_mod _ _ _
          _ = lin t₁ % ov.length := by rw [show lin t₂ + (lin t₁ - lin t₂) = lin t₁ by omega]
          _ = t₁ := hlin_mod t₁ ht1
      exact hrev_walk hne hh (by simpa only [hmod] using ht) hsub hst

/-- Any `Z`-avoiding proper `S`-path `W` from `a ∈ (subBankX L Rf ∪ subBankY L Rf) \ {xs L, xs Rf, ys L, ys Rf}`
to `v ∈ S.sites \ (subBankX L Rf ∪ subBankY L Rf)` disjoint from `pO L ∪ pO Rf` MUST contain a
`Z`-avoiding simple `CI_0`-jump `J` (`length ≥ 2`) avoiding `pO L ∪ pO Rf`, internally avoiding
ALL `D.innerHVerts j`, and linking `InnerSide D L Rf` to `OuterSide D L Rf`. -/
public lemma escape_has_strip_jump {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs2 : 2 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ} {L Rf : Fin w} (hLpos : 0 < L.1) (hLR : L.1 < Rf.1) (hRlt : Rf.1 + 1 < w)
    {W : Path}
    (hWp : W.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ W.inner, v ∉ S.sites)
    (hW_noZ : ∀ v ∈ W.verts, v ∉ Z)
    (hW_disj : ∀ v ∈ W.verts, v ∉ (D.pO L).verts ∧ v ∉ (D.pO Rf).verts)
    (haXY : W.first ∈ D.subBankX L Rf ∨ W.first ∈ D.subBankY L Rf)
    (ha_not : W.first ≠ D.xs L ∧ W.first ≠ D.xs Rf ∧ W.first ≠ D.ys L ∧ W.first ≠ D.ys Rf)
    (hvS : W.last ∈ S.sites) (hv_not : W.last ∉ D.subBankX L Rf ∧ W.last ∉ D.subBankY L Rf) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ J : List ℕ,
      IsSimplePath S.graph.adj J ∧ 2 ≤ J.length ∧
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z ∧ v ∉ (D.pO L).verts ∧ v ∉ (D.pO Rf).verts) ∧
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) ∧
      (∃ u, InnerSide D L Rf u ∧ J.head? = some u) ∧
      (∃ v, OuterSide D L Rf v ∧ J.getLast? = some v) := by
  classical
  intro r0 CI0
  by_contra hnoJ
  let r1 : Fin s := ⟨1, by omega⟩
  let Γ0 := T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)
  let I0 := T.innerSubgraph arcChoice Γ0
  let O0 := T.outerSubgraph arcChoice Γ0
  have hpart0 := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)
  have hpart1 := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r1) (hN.avoids_center r1)) (hN.separates r1)
  have hdisj01 := (T.lemma_10_3_part1 hR hCyl arcChoice hN
    (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))).1
  have hsites_not_CI0 : ∀ v ∈ S.sites, v ∉ CI0.verts := fun v hv hvCI =>
    Set.disjoint_left.mp hdisj01 hvCI (Or.inl (hpart1.2.2.2.2.2.2.1 v hv))
  have hC0_not_sites : ∀ v ∈ (C r0).verts, v ∉ S.sites := fun v hvC hvS =>
    hsites_not_CI0 v hvS (Or.inr hvC)
  have haS : W.first ∈ S.sites := by
    rcases haXY with h | h
    · exact isSegmentList_subset hP.2.2.1 _ ((subSlice_sublist X _ _).subset h)
    · exact isSegmentList_subset hP.2.2.2.1 _ ((subSlice_sublist Y _ _).subset h)
  have hW_ne : W.first ≠ W.last := fun h => by
    rw [h] at haXY; exact haXY.elim hv_not.1 hv_not.2
  have hL2 : 2 ≤ (D.ringCyc r0).verts.length := by
    have h0 := D.hc_bounds r0 ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r0 ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r0 (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hov_len : ov.length = (D.ringCyc r0).verts.length := by simp [ov]
  have hov_nd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  let qLX : Fin (2 * w) := ⟨L.1, by omega⟩
  let qRX : Fin (2 * w) := ⟨Rf.1, by omega⟩
  let qRY : Fin (2 * w) := ⟨2 * w - 1 - Rf.1, by omega⟩
  let qLY : Fin (2 * w) := ⟨2 * w - 1 - L.1, by omega⟩
  have hq_1 := D.hc_strict r0 (show qLX < qRX from Fin.mk_lt_mk.mpr (by omega))
  have hq_2 := D.hc_strict r0 (show qRX < qRY from Fin.mk_lt_mk.mpr (by omega))
  have hq_3 := D.hc_strict r0 (show qRY < qLY from Fin.mk_lt_mk.mpr (by omega))
  have hb_LX := D.hc_bounds r0 qLX; have hb_RX := D.hc_bounds r0 qRX
  have hb_RY := D.hc_bounds r0 qRY; have hb_LY := D.hc_bounds r0 qLY
  have hov_mem_C0 : ∀ t (ht : t < ov.length), ov[t]'ht ∈ (C r0).verts := fun t ht =>
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hov_not_pO : ∀ (c : Fin w) (t : ℕ) (ht : t < ov.length),
      ¬ (D.cLo r0 ⟨c.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨c.1, by omega⟩) →
      ¬ (D.cLo r0 ⟨2 * w - 1 - c.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨2 * w - 1 - c.1, by omega⟩) →
      ov[t]'ht ∉ (D.pO c).verts := by
    intro c t ht hnotX hnotY hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
    rcases (D.hxy_mem_C c r0 k hk).mp (hgk ▸ hov_mem_C0 t ht) with hX | hY
    · obtain ⟨t', ht1, ht2, htlt', heq⟩ := (D.hc_mem_X r0 c _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact hnotX ⟨by omega, by omega⟩
    · obtain ⟨t', ht1, ht2, htlt', heq⟩ := (D.hc_mem_Y r0 c _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact hnotY ⟨by omega, by omega⟩
  -- Define `InArc(t)` and `OutArcL(t)`, `OutArcR(t)` on positions `t < ov.length`:
  let InArc (t : ℕ) : Prop := (D.cHi r0 qLX < t ∧ t < D.cLo r0 qRX) ∨ (D.cHi r0 qRY < t ∧ t < D.cLo r0 qLY)
  let OutArcL (t : ℕ) : Prop := t < D.cLo r0 qLX ∨ D.cHi r0 qLY < t
  let OutArcR (t : ℕ) : Prop := D.cHi r0 qRX < t ∧ t < D.cLo r0 qRY
  -- Every vertex of `(C r0).verts \ (V(pO L) ∪ V(pO Rf))` sits in `InArc`, `OutArcL`, or `OutArcR`!
  have hC0_part : ∀ v ∈ (C r0).verts, v ∉ (D.pO L).verts → v ∉ (D.pO Rf).verts →
      ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧ (InArc t ∨ OutArcL t ∨ OutArcR t) := by
    intro v hvC hvL hvR
    have hv_ov : v ∈ ov := List.mem_rotate.mpr ((D.hringCyc_verts r0 v).mpr hvC)
    rcases List.mem_iff_getElem.mp hv_ov with ⟨t, ht, rfl⟩
    refine ⟨t, ht, rfl, ?_⟩
    by_contra hbad; dsimp only [InArc, OutArcL, OutArcR] at hbad; push Not at hbad
    have h4 : (D.cLo r0 qLX ≤ t ∧ t ≤ D.cHi r0 qLX) ∨ (D.cLo r0 qRX ≤ t ∧ t ≤ D.cHi r0 qRX) ∨
        (D.cLo r0 qRY ≤ t ∧ t ≤ D.cHi r0 qRY) ∨ (D.cLo r0 qLY ≤ t ∧ t ≤ D.cHi r0 qLY) := by omega
    rcases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_X r0 L _).mpr ⟨t, h1, h2, ht, rfl⟩; exact hvL (hgk ▸ List.getElem_mem hk)
    · obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_X r0 Rf _).mpr ⟨t, h1, h2, ht, rfl⟩; exact hvR (hgk ▸ List.getElem_mem hk)
    · obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_Y r0 Rf _).mpr ⟨t, h1, h2, ht, rfl⟩; exact hvR (hgk ▸ List.getElem_mem hk)
    · obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_Y r0 L _).mpr ⟨t, h1, h2, ht, rfl⟩; exact hvL (hgk ▸ List.getElem_mem hk)
  -- `InArc` ⊆ `InnerSide`, and `OutArcL ∪ OutArcR` ⊆ `OuterSide`!
  have hInArc_inner : ∀ t (ht : t < ov.length), InArc t → InnerSide D L Rf (ov[t]'ht) := by
    intro t ht hIn
    have hvNotL := hov_not_pO L t ht (by dsimp only [InArc, qLX, qRX, qRY, qLY] at *; omega)
      (by dsimp only [InArc, qLX, qRX, qRY, qLY] at *; omega)
    have hvNotR := hov_not_pO Rf t ht (by dsimp only [InArc, qLX, qRX, qRY, qLY] at *; omega)
      (by dsimp only [InArc, qLX, qRX, qRY, qLY] at *; omega)
    obtain ⟨j, hj⟩ := D.ring0_subset_innerHVerts (hov_mem_C0 t ht)
    by_cases hmid : L.1 < j.1 ∧ j.1 < Rf.1
    · exact Or.inl ⟨j, hmid.1, hmid.2, hj⟩
    · by_cases hjL : j.1 = L.1
      · have : j = L := Fin.ext hjL; subst j
        rcases hj with hPin | hX | hY
        · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩; exact (hvNotL (hgk ▸ List.getElem_mem hk)).elim
        · exact Or.inr (Or.inl ⟨hX, hvNotL⟩)
        · exfalso; unfold OrthTransData.ring0Arc at hY; simp only [List.mem_ofFn] at hY
          rcases hY with ⟨⟨d, hd⟩, hgd⟩; have hteq := (hov_nd.getElem_inj_iff).mp hgd
          dsimp only [InArc, qLX, qRX, qRY, qLY, r0] at *; omega
      · by_cases hjR : j.1 = Rf.1
        · have : j = Rf := Fin.ext hjR; subst j
          rcases hj with hPin | hX | hY
          · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩; exact (hvNotR (hgk ▸ List.getElem_mem hk)).elim
          · exfalso; unfold OrthTransData.ring0Arc at hX; simp only [List.mem_ofFn] at hX
            rcases hX with ⟨⟨d, hd⟩, hgd⟩; have hteq := (hov_nd.getElem_inj_iff).mp hgd
            have hqlt : Rf.1 + 1 < 2 * w := by omega
            rw [dite_eq_left hqlt] at hd
            have hle : D.cLo r0 ⟨Rf.1 + 1, hqlt⟩ ≤ D.cLo r0 qRY := by
              by_cases h : Rf.1 + 1 = 2 * w - 1 - Rf.1
              · have : (⟨Rf.1 + 1, hqlt⟩ : Fin (2 * w)) = qRY := Fin.ext h; rw [this]
              · have := D.hc_strict r0 (show (⟨Rf.1 + 1, hqlt⟩ : Fin (2 * w)) < qRY from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r0 ⟨Rf.1 + 1, hqlt⟩).1; omega
            have hlt_q : D.cLo r0 qRX < D.cLo r0 ⟨Rf.1 + 1, hqlt⟩ := by
              have := D.hc_strict r0 (show qRX < ⟨Rf.1 + 1, hqlt⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
            dsimp only [InArc, qLX, qRX, qRY, qLY, r0, Fin.val_cast] at *; omega
          · exact Or.inr (Or.inr ⟨hY, hvNotR⟩)
        · -- `j < L` or `j > Rf`: impossible since `ov[t]` is in `InArc`!
          exfalso
          have hjb : j.1 < L.1 ∨ Rf.1 < j.1 := by omega
          have harc_imp : ∀ (q : Fin (2 * w)), ov[t]'ht ∈ D.ring0Arc q →
              D.cLo r0 q ≤ t ∧ (∀ q' : Fin (2 * w), q < q' → t < D.cLo r0 q') := by
            intro q hq
            unfold OrthTransData.ring0Arc at hq; simp only [List.mem_ofFn] at hq
            rcases hq with ⟨⟨d, hd⟩, hgd⟩; have hteq := (hov_nd.getElem_inj_iff).mp hgd
            dsimp only [r0] at hteq hd ⊢
            refine ⟨by omega, fun q' hlt' => ?_⟩
            have hq1 : q.1 + 1 < 2 * w := by have := q'.2; omega
            rw [dite_eq_left hq1] at hd
            have hle : D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ ≤ D.cLo ⟨0, hs⟩ q' := by
              by_cases h : q.1 + 1 = q'.1
              · have : (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) = q' := Fin.ext h; rw [this]
              · have := D.hc_strict ⟨0, hs⟩ (show (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) < q' from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩).1; omega
            have hpos : D.cLo ⟨0, hs⟩ q < D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ := by
              have := D.hc_strict ⟨0, hs⟩ (show q < ⟨q.1 + 1, hq1⟩ from Fin.mk_lt_mk.mpr (by omega))
              have := (D.hc_bounds ⟨0, hs⟩ q).1; omega
            omega
          have hPin_imp : ov[t]'ht ∈ (pathSlice (D.pO j) (D.xLo j r0) (D.yHi j r0)
              (by have := D.hxy_ord j r0; omega) (D.hxy_ord j r0).2.2.2.2).verts →
              (D.cLo r0 ⟨j.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨j.1, by omega⟩) ∨
              (D.cLo r0 ⟨2 * w - 1 - j.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨2 * w - 1 - j.1, by omega⟩) := by
            intro hPin
            rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩
            rcases (D.hxy_mem_C j r0 k hk).mp (hgk ▸ hov_mem_C0 t ht) with hX | hY
            · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_X r0 j _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
              have := (hov_nd.getElem_inj_iff).mp heq; exact Or.inl ⟨by omega, by omega⟩
            · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_Y r0 j _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
              have := (hov_nd.getElem_inj_iff).mp heq; exact Or.inr ⟨by omega, by omega⟩
          rcases hjb with hjlt | hjgt
          · rcases hj with hPin | hX | hY
            · rcases hPin_imp hPin with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := D.hc_strict r0 (show (⟨j.1, by omega⟩ : Fin (2 * w)) < qLX from Fin.mk_lt_mk.mpr hjlt)
                dsimp only [InArc] at hIn; omega
              · have := D.hc_strict r0 (show qLY < (⟨2 * w - 1 - j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega))
                dsimp only [InArc] at hIn; omega
            · have := (harc_imp _ hX).2 qLX (Fin.mk_lt_mk.mpr hjlt); dsimp only [InArc] at hIn; omega
            · have := (harc_imp _ hY).1
              have := D.hc_strict r0 (show qLY < (⟨2 * w - 1 - j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega))
              dsimp only [InArc] at hIn; omega
          · rcases hj with hPin | hX | hY
            · rcases hPin_imp hPin with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := D.hc_strict r0 (show qRX < (⟨j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr hjgt)
                have := D.hc_strict r0 (show (⟨j.1, by omega⟩ : Fin (2 * w)) < qRY from Fin.mk_lt_mk.mpr (by omega))
                dsimp only [InArc] at hIn; omega
              · have := D.hc_strict r0 (show qRX < (⟨2 * w - 1 - j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega))
                have := D.hc_strict r0 (show (⟨2 * w - 1 - j.1, by omega⟩ : Fin (2 * w)) < qRY from Fin.mk_lt_mk.mpr (by omega))
                dsimp only [InArc] at hIn; omega
            · have h1 := (harc_imp _ hX).1; have h2 := (harc_imp _ hX).2 qRY (Fin.mk_lt_mk.mpr (by omega))
              have := D.hc_strict r0 (show qRX < (⟨j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr hjgt)
              dsimp only [InArc] at hIn; omega
            · have h1 := (harc_imp _ hY).1; have h2 := (harc_imp _ hY).2 qRY (Fin.mk_lt_mk.mpr (by omega))
              have := D.hc_strict r0 (show qRX < (⟨2 * w - 1 - j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega))
              dsimp only [InArc] at hIn; omega
  have hOutArc_outer : ∀ t (ht : t < ov.length), (OutArcL t ∨ OutArcR t) → OuterSide D L Rf (ov[t]'ht) := by
    intro t ht hOut
    have hvNotL := hov_not_pO L t ht (by dsimp only [OutArcL, OutArcR, qLX, qRX, qRY, qLY] at *; omega)
      (by dsimp only [OutArcL, OutArcR, qLX, qRX, qRY, qLY] at *; omega)
    have hvNotR := hov_not_pO Rf t ht (by dsimp only [OutArcL, OutArcR, qLX, qRX, qRY, qLY] at *; omega)
      (by dsimp only [OutArcL, OutArcR, qLX, qRX, qRY, qLY] at *; omega)
    obtain ⟨j, hj⟩ := D.ring0_subset_innerHVerts (hov_mem_C0 t ht)
    by_cases hjb : j.1 < L.1 ∨ Rf.1 < j.1
    · exact Or.inl ⟨j, hjb, hj⟩
    · by_cases hjL : j.1 = L.1
      · have : j = L := Fin.ext hjL; subst j
        rcases hj with hPin | hX | hY
        · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩; exact (hvNotL (hgk ▸ List.getElem_mem hk)).elim
        · exfalso; unfold OrthTransData.ring0Arc at hX; simp only [List.mem_ofFn] at hX
          rcases hX with ⟨⟨d, hd⟩, hgd⟩; have hteq := (hov_nd.getElem_inj_iff).mp hgd
          have hqlt : L.1 + 1 < 2 * w := by omega
          rw [dite_eq_left hqlt] at hd
          have hle : D.cLo r0 ⟨L.1 + 1, hqlt⟩ ≤ D.cLo r0 qRX := by
            by_cases h : L.1 + 1 = Rf.1
            · have : (⟨L.1 + 1, hqlt⟩ : Fin (2 * w)) = qRX := Fin.ext h; rw [this]
            · have := D.hc_strict r0 (show (⟨L.1 + 1, hqlt⟩ : Fin (2 * w)) < qRX from Fin.mk_lt_mk.mpr (by omega))
              have := (D.hc_bounds r0 ⟨L.1 + 1, hqlt⟩).1; omega
          have hlt_q : D.cLo r0 qLX < D.cLo r0 ⟨L.1 + 1, hqlt⟩ := by
            have := D.hc_strict r0 (show qLX < ⟨L.1 + 1, hqlt⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
          dsimp only [OutArcL, OutArcR, qLX, qRX, qRY, qLY, r0, Fin.val_cast] at *; omega
        · exact Or.inr (Or.inl ⟨hY, hvNotL⟩)
      · by_cases hjR : j.1 = Rf.1
        · have : j = Rf := Fin.ext hjR; subst j
          rcases hj with hPin | hX | hY
          · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩; exact (hvNotR (hgk ▸ List.getElem_mem hk)).elim
          · exact Or.inr (Or.inr ⟨hX, hvNotR⟩)
          · exfalso; unfold OrthTransData.ring0Arc at hY; simp only [List.mem_ofFn] at hY
            rcases hY with ⟨⟨d, hd⟩, hgd⟩; have hteq := (hov_nd.getElem_inj_iff).mp hgd
            have hqlt : 2 * w - 1 - Rf.1 + 1 < 2 * w := by omega
            rw [dite_eq_left hqlt] at hd
            have hle : D.cLo r0 ⟨2 * w - 1 - Rf.1 + 1, hqlt⟩ ≤ D.cLo r0 qLY := by
              by_cases h : 2 * w - 1 - Rf.1 + 1 = 2 * w - 1 - L.1
              · have : (⟨2 * w - 1 - Rf.1 + 1, hqlt⟩ : Fin (2 * w)) = qLY := Fin.ext h; rw [this]
              · have := D.hc_strict r0 (show (⟨2 * w - 1 - Rf.1 + 1, hqlt⟩ : Fin (2 * w)) < qLY from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r0 ⟨2 * w - 1 - Rf.1 + 1, hqlt⟩).1; omega
            have hlt_q : D.cLo r0 qRY < D.cLo r0 ⟨2 * w - 1 - Rf.1 + 1, hqlt⟩ := by
              have := D.hc_strict r0 (show qRY < ⟨2 * w - 1 - Rf.1 + 1, hqlt⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
            dsimp only [OutArcL, OutArcR, qLX, qRX, qRY, qLY, r0, Fin.val_cast] at *; omega
        · -- `L < j < Rf`: impossible since `ov[t]` is in `OutArcL ∪ OutArcR`!
          exfalso
          have harc_imp : ∀ (q : Fin (2 * w)), ov[t]'ht ∈ D.ring0Arc q →
              D.cLo r0 q ≤ t ∧ (∀ q' : Fin (2 * w), q < q' → t < D.cLo r0 q') := by
            intro q hq
            unfold OrthTransData.ring0Arc at hq; simp only [List.mem_ofFn] at hq
            rcases hq with ⟨⟨d, hd⟩, hgd⟩; have hteq := (hov_nd.getElem_inj_iff).mp hgd
            dsimp only [r0] at hteq hd ⊢
            refine ⟨by omega, fun q' hlt' => ?_⟩
            have hq1 : q.1 + 1 < 2 * w := by have := q'.2; omega
            rw [dite_eq_left hq1] at hd
            have hle : D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ ≤ D.cLo ⟨0, hs⟩ q' := by
              by_cases h : q.1 + 1 = q'.1
              · have : (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) = q' := Fin.ext h; rw [this]
              · have := D.hc_strict ⟨0, hs⟩ (show (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) < q' from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩).1; omega
            have hpos : D.cLo ⟨0, hs⟩ q < D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ := by
              have := D.hc_strict ⟨0, hs⟩ (show q < ⟨q.1 + 1, hq1⟩ from Fin.mk_lt_mk.mpr (by omega))
              have := (D.hc_bounds ⟨0, hs⟩ q).1; omega
            omega
          rcases hj with hPin | hX | hY
          · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩
            rcases (D.hxy_mem_C j r0 k hk).mp (hgk ▸ hov_mem_C0 t ht) with hX | hY
            · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_X r0 j _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
              have := (hov_nd.getElem_inj_iff).mp heq
              have := D.hc_strict r0 (show qLX < (⟨j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega))
              have := D.hc_strict r0 (show (⟨j.1, by omega⟩ : Fin (2 * w)) < qRX from Fin.mk_lt_mk.mpr (by omega))
              dsimp only [OutArcL, OutArcR] at hOut; omega
            · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_Y r0 j _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
              have := (hov_nd.getElem_inj_iff).mp heq
              have := D.hc_strict r0 (show qRY < (⟨2 * w - 1 - j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega))
              have := D.hc_strict r0 (show (⟨2 * w - 1 - j.1, by omega⟩ : Fin (2 * w)) < qLY from Fin.mk_lt_mk.mpr (by omega))
              dsimp only [OutArcL, OutArcR] at hOut; omega
          · have h1 := (harc_imp _ hX).1; have h2 := (harc_imp _ hX).2 qRX (Fin.mk_lt_mk.mpr (by omega))
            have := D.hc_strict r0 (show qLX < (⟨j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega))
            dsimp only [OutArcL, OutArcR] at hOut; omega
          · have h1 := (harc_imp _ hY).1; have h2 := (harc_imp _ hY).2 qLY (Fin.mk_lt_mk.mpr (by omega))
            have := D.hc_strict r0 (show qRY < (⟨2 * w - 1 - j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega))
            dsimp only [OutArcL, OutArcR] at hOut; omega
  -- Helper: any `CI0`-subpath `W[a..b]` cannot link `InnerSide` to `OuterSide`!
  have hno_cross_sub : ∀ (a b : ℕ) (ha : a < W.verts.length) (hb : b < W.verts.length), a < b →
      (∀ k (hk : k < W.verts.length), a ≤ k → k ≤ b → W.verts[k]'hk ∈ CI0.verts) →
      ¬ ((InnerSide D L Rf (W.verts[a]'ha) ∧ OuterSide D L Rf (W.verts[b]'hb)) ∨
         (OuterSide D L Rf (W.verts[a]'ha) ∧ InnerSide D L Rf (W.verts[b]'hb))) := by
    intro a b ha hb hab hCI hio
    have hmemH_side : ∀ x, x ∉ (D.pO L).verts → x ∉ (D.pO Rf).verts →
        (∃ j : Fin w, x ∈ D.innerHVerts j) → InnerSide D L Rf x ∨ OuterSide D L Rf x := by
      intro x hxL hxR ⟨j, hj⟩
      by_cases hmid : L.1 < j.1 ∧ j.1 < Rf.1
      · exact Or.inl (Or.inl ⟨j, hmid.1, hmid.2, hj⟩)
      · by_cases hjL : j.1 = L.1
        · have : j = L := Fin.ext hjL; subst this
          rcases hj with hPin | hX | hY
          · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩; exact (hxL (hgk ▸ List.getElem_mem hk)).elim
          · exact Or.inl (Or.inr (Or.inl ⟨hX, hxL⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hY, hxL⟩))
        · by_cases hjR : j.1 = Rf.1
          · have : j = Rf := Fin.ext hjR; subst this
            rcases hj with hPin | hX | hY
            · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩; exact (hxR (hgk ▸ List.getElem_mem hk)).elim
            · exact Or.inr (Or.inr (Or.inr ⟨hX, hxR⟩))
            · exact Or.inl (Or.inr (Or.inr ⟨hY, hxR⟩))
          · exact Or.inr (Or.inl ⟨j, by omega, hj⟩)
    have hex_pair : ∃ (p q : ℕ) (hp : p < W.verts.length) (hq : q < W.verts.length),
        a ≤ p ∧ p < q ∧ q ≤ b ∧
        (∀ m (hm : m < W.verts.length), p < m → m < q → ∀ j : Fin w, W.verts[m]'hm ∉ D.innerHVerts j) ∧
        ((InnerSide D L Rf (W.verts[p]'hp) ∧ OuterSide D L Rf (W.verts[q]'hq)) ∨
         (OuterSide D L Rf (W.verts[p]'hp) ∧ InnerSide D L Rf (W.verts[q]'hq))) := by
      have hind : ∀ d (a b : ℕ) (ha : a < W.verts.length) (hb : b < W.verts.length),
          b - a = d → a < b →
          ((InnerSide D L Rf (W.verts[a]'ha) ∧ OuterSide D L Rf (W.verts[b]'hb)) ∨
           (OuterSide D L Rf (W.verts[a]'ha) ∧ InnerSide D L Rf (W.verts[b]'hb))) →
          ∃ (p q : ℕ) (hp : p < W.verts.length) (hq : q < W.verts.length),
            a ≤ p ∧ p < q ∧ q ≤ b ∧
            (∀ m (hm : m < W.verts.length), p < m → m < q → ∀ j : Fin w, W.verts[m]'hm ∉ D.innerHVerts j) ∧
            ((InnerSide D L Rf (W.verts[p]'hp) ∧ OuterSide D L Rf (W.verts[q]'hq)) ∨
             (OuterSide D L Rf (W.verts[p]'hp) ∧ InnerSide D L Rf (W.verts[q]'hq))) := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro a b ha hb hd hab hio'
          by_cases hmid : ∃ (m : ℕ) (hm : m < W.verts.length), a < m ∧ m < b ∧ ∃ j : Fin w, W.verts[m]'hm ∈ D.innerHVerts j
          · rcases hmid with ⟨m, hm, ham, hmb, hjm⟩
            rcases hmemH_side (W.verts[m]'hm) (hW_disj _ (List.getElem_mem hm)).1 (hW_disj _ (List.getElem_mem hm)).2 hjm with hIm | hOm
            · rcases hio' with ⟨_, hOb⟩ | ⟨hOa, _⟩
              · obtain ⟨p, q, hp, hq, hp1, hpq, hq2, hfree, hpair⟩ := ih (b - m) (by omega) m b hm hb rfl hmb (Or.inl ⟨hIm, hOb⟩)
                exact ⟨p, q, hp, hq, by omega, hpq, hq2, hfree, hpair⟩
              · obtain ⟨p, q, hp, hq, hp1, hpq, hq2, hfree, hpair⟩ := ih (m - a) (by omega) a m ha hm rfl ham (Or.inr ⟨hOa, hIm⟩)
                exact ⟨p, q, hp, hq, hp1, hpq, by omega, hfree, hpair⟩
            · rcases hio' with ⟨hIa, _⟩ | ⟨_, hIb⟩
              · obtain ⟨p, q, hp, hq, hp1, hpq, hq2, hfree, hpair⟩ := ih (m - a) (by omega) a m ha hm rfl ham (Or.inl ⟨hIa, hOm⟩)
                exact ⟨p, q, hp, hq, hp1, hpq, by omega, hfree, hpair⟩
              · obtain ⟨p, q, hp, hq, hp1, hpq, hq2, hfree, hpair⟩ := ih (b - m) (by omega) m b hm hb rfl hmb (Or.inr ⟨hOm, hIb⟩)
                exact ⟨p, q, hp, hq, by omega, hpq, hq2, hfree, hpair⟩
          · push Not at hmid
            exact ⟨a, b, ha, hb, le_rfl, hab, le_rfl, fun m hm h1 h2 => hmid m hm h1 h2, hio'⟩
      exact hind (b - a) a b ha hb rfl hab hio
    rcases hex_pair with ⟨p, q, hp, hq, hap, hpq, hqb, hfree, hpair⟩
    let J0 : List ℕ := List.ofFn fun d : Fin (q - p + 1) => W.verts[p + d.1]'(by omega)
    have hJ0_p : IsSimplePath S.graph.adj J0 := by
      refine ⟨List.ne_nil_of_length_pos (by simp [J0]), ?_, ?_⟩
      · unfold J0; rw [List.nodup_ofFn]; intro x y hxy
        have := (hWp.1.2.1.getElem_inj_iff).mp hxy; exact Fin.ext (by omega)
      · intro k hk; simp only [J0, List.length_ofFn] at hk; simp only [J0, List.getElem_ofFn]
        have h1 : p + (k + 1) = p + k + 1 := by omega
        simpa only [h1] using path_adj_step_ni hWp.1 (p + k) (by omega)
    have hJ0_hd : J0.head? = some (W.verts[p]'(by omega)) := by
      rw [List.head?_eq_some_head hJ0_p.1, List.head_eq_getElem_zero]; simp [J0]
    have hJ0_tl : J0.getLast? = some (W.verts[q]'(by omega)) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hJ0_p.1, List.getLast_eq_getElem]
      simp only [J0, List.length_ofFn, List.getElem_ofFn]; congr 2; omega
    have hJ0_CI : ∀ v ∈ J0, v ∈ CI0.verts ∧ v ∉ Z ∧ v ∉ (D.pO L).verts ∧ v ∉ (D.pO Rf).verts := by
      intro v hv; simp only [J0, List.mem_ofFn] at hv; rcases hv with ⟨d, rfl⟩
      exact ⟨hCI (p + d.1) (by omega) (by omega) (by omega),
             hW_noZ _ (List.getElem_mem _), (hW_disj _ (List.getElem_mem _)).1, (hW_disj _ (List.getElem_mem _)).2⟩
    have hJ0_in : ∀ v ∈ pathInner J0, ∀ j : Fin w, v ∉ D.innerHVerts j := by
      intro v hv j
      obtain ⟨hvJ, hvp, hvq⟩ := (mem_pathInner_iff_ni hJ0_p.2.1 hJ0_hd hJ0_tl v).mp hv
      simp only [J0, List.mem_ofFn] at hvJ; rcases hvJ with ⟨d, rfl⟩
      have hd0 : 0 < d.1 := Nat.pos_of_ne_zero fun h => hvp (by simp [h])
      have hdl : p + d.1 < q := lt_of_le_of_ne (by omega) fun h => hvq (by congr 1)
      exact hfree (p + d.1) (by omega) (by omega) hdl j
    rcases hpair with ⟨hIp, hOq⟩ | ⟨hOp, hIq⟩
    · exact hnoJ ⟨J0, hJ0_p, by simp [J0]; omega, hJ0_CI, hJ0_in, ⟨_, hIp, hJ0_hd⟩, ⟨_, hOq, hJ0_tl⟩⟩
    · have hJr_p := isSimplePath_reverse_ni hJ0_p
      have hJr_hd : J0.reverse.head? = some (W.verts[q]'(by omega)) := by rw [List.head?_reverse, hJ0_tl]
      have hJr_tl : J0.reverse.getLast? = some (W.verts[p]'(by omega)) := by rw [List.getLast?_reverse, hJ0_hd]
      refine hnoJ ⟨J0.reverse, hJr_p, by simp [J0]; omega,
        fun v hv => hJ0_CI v (List.mem_reverse.mp hv),
        fun v hv j => ?_, ⟨_, hIq, hJr_hd⟩, ⟨_, hOp, hJr_tl⟩⟩
      obtain ⟨hvR, hvq, hvp⟩ := (mem_pathInner_iff_ni hJr_p.2.1 hJr_hd hJr_tl v).mp hv
      exact hJ0_in v ((mem_pathInner_iff_ni hJ0_p.2.1 hJ0_hd hJ0_tl v).mpr ⟨List.mem_reverse.mp hvR, hvp, hvq⟩) j
  -- Helper: arc walk on `C r0` avoiding `D.pO col` (`col ∈ {L, Rf}`) between two vertices in `RightArc(col)` or `LeftArc(col)`!
  have harc_walk_col := ring0_arc_walk_col D
  -- Helper: given ANY `R.center`-free walk `M` from `W.first` to `b_end ∈ S.sites` avoiding `pO col`
  -- and internally avoiding `S.sites` such that `(W.first, b_end)` crosses `(xs col, ys col)`, derive `False`!
  have hcontra_walk : ∀ (col : Fin w) (b_end : ℕ) (M : List ℕ),
      M ≠ [] → M.head? = some W.first → M.getLast? = some b_end →
      b_end ∈ S.sites → W.first ≠ b_end →
      (∀ x ∈ M, x < S.graph.n ∧ x ∉ (D.pO col).verts) →
      (∀ x ∈ M, x ≠ W.first → x ≠ b_end → x ∉ S.sites) →
      (∀ i (hi : i + 1 < M.length),
        ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
          Joins (S.graph.edge e) (M[i]'(by omega)) (M[i + 1]'hi) ∧
          S.graph.adj.Adj (M[i]'(by omega)) (M[i + 1]'hi)) →
      ((CyclicBetween (S.sites.idxOf (D.xs col)) (S.sites.idxOf (D.ys col)) (S.sites.idxOf W.first) ∧
        CyclicBetween (S.sites.idxOf (D.ys col)) (S.sites.idxOf (D.xs col)) (S.sites.idxOf b_end)) ∨
       (CyclicBetween (S.sites.idxOf (D.xs col)) (S.sites.idxOf (D.ys col)) (S.sites.idxOf b_end) ∧
        CyclicBetween (S.sites.idxOf (D.ys col)) (S.sites.idxOf (D.xs col)) (S.sites.idxOf W.first))) →
      False := by
    intro col b_end M hMne hMh hMt hbS' hne_ab hMsub hMsites hMst hcross
    obtain ⟨M', hM'p, hM'h, hM't, hM'sub, hM'step⟩ :=
      shortcut_walk_list M hMne (fun i hi => (hMst i hi).choose_spec.2.2)
    have hM'h' : M'.head? = some W.first := hM'h.trans hMh
    have hM't' : M'.getLast? = some b_end := hM't.trans hMt
    obtain ⟨W_s, hWsp, hWsv, hWse⟩ :=
      list_to_path_in hM'p.1 hM'p.2.1 (fun x hx => (hMsub x (hM'sub x hx)).1)
        (fun e => e ∉ (R.cells[R.center]'hCyl.1).edges) (fun i hi => by
          obtain ⟨j, hj, h1, h2⟩ := hM'step i hi
          obtain ⟨e, he, hjo, _⟩ := hMst j hj
          exact ⟨e, he, h1.symm ▸ h2.symm ▸ hjo⟩)
    have hWsf : W_s.first = W.first := by
      rw [← path_verts_zero_ni hWsp.1]
      have h0 := List.head?_eq_some_head hM'p.1; rw [hM'h', List.head_eq_getElem_zero] at h0
      simpa [hWsv] using Option.some.inj h0.symm
    have hWsl : W_s.last = b_end := by
      rw [← path_verts_last_ni hWsp.1]
      have h0 := List.getLast?_eq_getLast_of_ne_nil hM'p.1; rw [hM't', List.getLast_eq_getElem] at h0
      simpa [hWsv] using Option.some.inj h0.symm
    have hWsin : ∀ v ∈ W_s.inner, v ∉ S.sites := by
      intro v hv
      obtain ⟨hvM', hvf, hvl⟩ := (mem_pathInner_iff_ni hM'p.2.1 hM'h' hM't' v).mp
        (by simpa [Path.inner, pathInner, hWsv] using hv)
      exact hMsites v (hM'sub v hvM') hvf hvl
    obtain ⟨hTr, hCr⟩ := two_path_crooked_transaction hS ⟨hWsp, hWsin⟩ (D.hpO_path col)
      (fun v hv => (hMsub v (hM'sub v (hWsv ▸ hv))).2)
      (hWsf ▸ haS) (hWsl ▸ hbS')
      ((D.hpO_first col) ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col))
      ((D.hpO_last col) ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col))
      (hWsf ▸ hWsl ▸ hne_ab)
      ((D.hpO_first col) ▸ (D.hpO_last col) ▸ (fun heq => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X col) (heq ▸ D.ys_mem_Y col)))
      (by simpa only [hWsf, hWsl, D.hpO_first col, D.hpO_last col] using hcross)
    obtain ⟨e, heW, heCtr⟩ := T.ktw_lemma_4_4 hS hR hCyl hTr hCr W_s List.mem_cons_self
    exact hWse e heW heCtr
  -- Core rerouting lemma: for ANY `k_lim < W.verts.length` such that `Good (W.verts[k_lim])` and
  -- NO `m < k_lim` has `W.verts[m] ∈ OutArcL ∪ OutArcR` (i.e. every `C r0` vertex strictly before `k_lim` lies in `InArc`),
  -- AND for EITHER `col = L` or `col = Rf`:
  -- we get an `R.center`-free walk from `W.first` to `W.verts[k_lim]` avoiding `pO col` and `S.sites` internally!
  let Good : ℕ → Prop := fun v => v ∉ I0.verts ∨ v ∈ (C r0).verts
  have hGood_0 : Good (W.verts[0]'(List.length_pos_of_ne_nil hWp.1.1)) :=
    Or.inl (fun h => hsites_not_CI0 _ (path_verts_zero_ni hWp.1.1 ▸ haS) (Or.inl h))
  have hGood_last : Good (W.verts[W.verts.length - 1]'(by have := List.length_pos_of_ne_nil hWp.1.1; omega)) :=
    Or.inl (fun h => hsites_not_CI0 _ (path_verts_last_ni hWp.1.1 ▸ hvS) (Or.inl h))
  let IsOutC0 (v : ℕ) : Prop := ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧ (OutArcL t ∨ OutArcR t)
  have hreroute_prefix : ∀ (col : Fin w), (col = L ∨ col = Rf) →
      ∀ (k_lim : ℕ) (hk_lim : k_lim < W.verts.length), Good (W.verts[k_lim]'hk_lim) →
      (∀ m (hm : m < W.verts.length), m < k_lim → ¬ IsOutC0 (W.verts[m]'hm)) →
      (¬ IsOutC0 (W.verts[k_lim]'hk_lim) ∨
        (col = L ∧ ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = W.verts[k_lim]'hk_lim ∧ OutArcL t) ∨
        (col = Rf ∧ ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = W.verts[k_lim]'hk_lim ∧ OutArcR t)) →
      ∃ M : List ℕ, M ≠ [] ∧ M.head? = some W.first ∧ M.getLast? = some (W.verts[k_lim]'hk_lim) ∧
        (∀ x ∈ M, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
        (∀ x ∈ M, x ≠ W.first → x ≠ W.verts[k_lim]'hk_lim → x ∉ S.sites) ∧
        (∀ i (hi : i + 1 < M.length),
          ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
            Joins (S.graph.edge e) (M[i]'(by omega)) (M[i + 1]'hi) ∧
            S.graph.adj.Adj (M[i]'(by omega)) (M[i + 1]'hi)) := by
    intro col hcol_LR k_lim
    induction k_lim using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hGk hnoOut_lt hlast_ok
      by_cases hk0 : k = 0
      · subst hk0
        have h0eq : W.verts[0]'hk = W.first := path_verts_zero_ni hWp.1.1
        refine ⟨[W.first], List.cons_ne_nil _ _, rfl, by simp [h0eq],
          fun x hx => by
            simp at hx; subst hx
            exact ⟨hWp.1.2.2.2.1 _ (path_first_mem_ni hWp.1.1),
              hcol_LR.elim (fun h => h ▸ (hW_disj _ (path_first_mem_ni hWp.1.1)).1) (fun h => h ▸ (hW_disj _ (path_first_mem_ni hWp.1.1)).2)⟩,
          fun x hx h1 _ => by simp at hx; exact (h1 hx).elim,
          fun _ h => by simp at h⟩
      · let Sa := (Finset.univ : Finset (Fin k)).filter fun a => Good (W.verts[a.1]'(by omega))
        have hSa_ne : Sa.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGood_0⟩⟩
        let a := Sa.max' hSa_ne
        have hGa : Good (W.verts[a.1]'(by omega)) := (Finset.mem_filter.mp (Finset.max'_mem Sa hSa_ne)).2
        have hmid_a : ∀ m (hm : m < W.verts.length), a.1 < m → m < k → ¬ Good (W.verts[m]'hm) := by
          intro m hm h1 h2 hGm
          have hle := Finset.le_max' Sa ⟨m, h2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGm⟩)
          have : m ≤ a.1 := hle; omega
        obtain ⟨L1, hL1ne, hL1h, hL1t, hL1sub, hL1sites, hL1st⟩ :=
          ih a.1 a.2 (by omega) hGa (fun m hm hlt => hnoOut_lt m hm (by omega)) (Or.inl (hnoOut_lt a.1 (by omega) a.2))
        -- Bridge from `W[a]` to `W[k]`!
        have hbridge_ak : ∃ A : List ℕ, A ≠ [] ∧ A.head? = some (W.verts[a.1]'(by omega)) ∧ A.getLast? = some (W.verts[k]'hk) ∧
            (∀ x ∈ A, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
            (∀ x ∈ A, x ≠ W.verts[a.1]'(by omega) → x ≠ W.verts[k]'hk → x ∉ S.sites) ∧
            (∀ i (hi : i + 1 < A.length),
              ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
                Joins (S.graph.edge e) (A[i]'(by omega)) (A[i + 1]'hi) ∧
                S.graph.adj.Adj (A[i]'(by omega)) (A[i + 1]'hi)) := by
          by_cases h1 : k = a.1 + 1 ∧ ¬ (W.verts[a.1]'(by omega) ∈ (C r0).verts ∧ W.verts[k]'hk ∈ (C r0).verts)
          · rcases h1 with ⟨hk_eq, hnotBoth⟩
            have hke : a.1 < W.edges.length := by have := hWp.1.2.2.1; omega
            obtain ⟨hlt, _, hjo⟩ := hWp.1.2.2.2.2 ⟨a.1, hke⟩
            rw [List.getD_eq_getElem W.verts 0 (n := a.1) (by omega), List.getD_eq_getElem W.verts 0 (n := a.1 + 1) (by omega)] at hjo
            have hjo' : Joins (S.graph.edge ⟨W.edges[a.1]'hke, hlt⟩) (W.verts[a.1]'(by omega)) (W.verts[k]'hk) := by
              simpa only [← hk_eq, Fin.getElem_fin] using hjo
            have hnot_ctr : W.edges[a.1]'hke ∉ (R.cells[R.center]'hCyl.1).edges := by
              intro hctr
              obtain ⟨_, he1, he2⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem hCyl.1) _ hctr
              have haI : W.verts[a.1]'(by omega) ∈ I0.verts := by
                rcases hjo' with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · exact hpart0.2.2.2.2.2.2.2.1 _ (e1 ▸ he1)
                · exact hpart0.2.2.2.2.2.2.2.1 _ (e2 ▸ he2)
              have hkI : W.verts[k]'hk ∈ I0.verts := by
                rcases hjo' with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · exact hpart0.2.2.2.2.2.2.2.1 _ (e2 ▸ he2)
                · exact hpart0.2.2.2.2.2.2.2.1 _ (e1 ▸ he1)
              exact hnotBoth ⟨hGa.elim (fun h => (h haI).elim) id,
                              hGk.elim (fun h => (h hkI).elim) id⟩
            have hdisj_col : ∀ y ∈ W.verts, y ∉ (D.pO col).verts := fun y hy =>
              hcol_LR.elim (fun h => h ▸ (hW_disj y hy).1) (fun h => h ▸ (hW_disj y hy).2)
            refine ⟨[W.verts[a.1]'(by omega), W.verts[k]'hk], List.cons_ne_nil _ _, rfl, rfl,
              fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact ⟨hWp.1.2.2.2.1 _ (List.getElem_mem _), hdisj_col _ (List.getElem_mem _)⟩
                · exact ⟨hWp.1.2.2.2.1 _ (List.getElem_mem _), hdisj_col _ (List.getElem_mem _)⟩,
              fun x hx hxa hxk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> contradiction,
              fun i hi => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0
                exact ⟨⟨W.edges[a.1]'hke, hlt⟩, hnot_ctr, hjo',
                  by simpa only [List.getElem_cons_zero, List.getElem_cons_succ, ← hk_eq] using path_adj_step_ni hWp.1 a.1 (by omega)⟩⟩
          · -- Both `W[a]` and `W[k]` lie in `(C r0).verts`, and all `W[a..k]` lie in `CI0.verts`!
            have haC : W.verts[a.1]'(by omega) ∈ (C r0).verts := by
              by_cases hka : k = a.1 + 1
              · by_contra hnot; exact h1 ⟨hka, fun h => hnot h.1⟩
              · have hng := hmid_a (a.1 + 1) (by omega) (by omega) (by omega)
                have hmI : W.verts[a.1 + 1]'(by omega) ∈ I0.verts := by by_contra h; exact hng (Or.inl h)
                have hmNotC : W.verts[a.1 + 1]'(by omega) ∉ (C r0).verts := fun hc => hng (Or.inr hc)
                have hmNotO : W.verts[a.1 + 1]'(by omega) ∉ O0.verts := fun ho =>
                  hmNotC (T.trackNodes_fullTrace_subset hR (hN.grounded r0) (hN.avoids_center r0) (hpart0.2.2.1 ▸ ⟨hmI, ho⟩))
                have hke : a.1 < W.edges.length := by have := hWp.1.2.2.1; omega
                obtain ⟨hlt, _, hjo⟩ := hWp.1.2.2.2.2 ⟨a.1, hke⟩
                rw [List.getD_eq_getElem W.verts 0 (n := a.1) (by omega), List.getD_eq_getElem W.verts 0 (n := a.1 + 1) (by omega)] at hjo
                have heI : W.edges[a.1]'hke ∈ I0.edges := by
                  have hin : W.edges[a.1]'hke ∈ I0.edges ∪ O0.edges := by rw [hpart0.2.2.2.2.2.1]; exact hlt
                  rcases hin with hI | hO
                  · exact hI
                  · exfalso; obtain ⟨_, e1, e2⟩ := hpart0.2.1.2 _ hO
                    exact hjo.elim (fun j => hmNotO (j.2 ▸ e2)) (fun j => hmNotO (j.1 ▸ e1))
                obtain ⟨_, e1, e2⟩ := hpart0.1.2 _ heI
                have haI : W.verts[a.1]'(by omega) ∈ I0.verts := by
                  exact hjo.elim (fun j => j.1 ▸ e1) (fun j => j.2 ▸ e2)
                exact hGa.elim (fun h => (h haI).elim) id
            have hkC : W.verts[k]'hk ∈ (C r0).verts := by
              by_cases hka : k = a.1 + 1
              · by_contra hnot; exact h1 ⟨hka, fun h => hnot h.2⟩
              · have hng := hmid_a (k - 1) (by omega) (by omega) (by omega)
                have hmI : W.verts[k - 1]'(by omega) ∈ I0.verts := by by_contra h; exact hng (Or.inl h)
                have hmNotC : W.verts[k - 1]'(by omega) ∉ (C r0).verts := fun hc => hng (Or.inr hc)
                have hmNotO : W.verts[k - 1]'(by omega) ∉ O0.verts := fun ho =>
                  hmNotC (T.trackNodes_fullTrace_subset hR (hN.grounded r0) (hN.avoids_center r0) (hpart0.2.2.1 ▸ ⟨hmI, ho⟩))
                have hke : k - 1 < W.edges.length := by have := hWp.1.2.2.1; omega
                obtain ⟨hlt, _, hjo⟩ := hWp.1.2.2.2.2 ⟨k - 1, hke⟩
                have hk_eq : k - 1 + 1 = k := by omega
                rw [List.getD_eq_getElem W.verts 0 (n := k - 1) (by omega), List.getD_eq_getElem W.verts 0 (n := k - 1 + 1) (by omega)] at hjo
                have heI : W.edges[k - 1]'hke ∈ I0.edges := by
                  have hin : W.edges[k - 1]'hke ∈ I0.edges ∪ O0.edges := by rw [hpart0.2.2.2.2.2.1]; exact hlt
                  rcases hin with hI | hO
                  · exact hI
                  · exfalso; obtain ⟨_, e1, e2⟩ := hpart0.2.1.2 _ hO
                    exact hjo.elim (fun j => hmNotO (j.1 ▸ e1)) (fun j => hmNotO (j.2 ▸ e2))
                obtain ⟨_, e1, e2⟩ := hpart0.1.2 _ heI
                have hkI : W.verts[k]'hk ∈ I0.verts := by
                  rcases hjo with ⟨j1, j2⟩ | ⟨j1, j2⟩
                  · exact (by simpa only [hk_eq] using j2) ▸ e2
                  · exact (by simpa only [hk_eq] using j1) ▸ e1
                exact hGk.elim (fun h => (h hkI).elim) id
            have hCI_ak : ∀ m (hm : m < W.verts.length), a.1 ≤ m → m ≤ k → W.verts[m]'hm ∈ CI0.verts := by
              intro m hm h1' h2'
              by_cases hma : m = a.1
              · subst hma; exact Or.inr haC
              · by_cases hmk : m = k
                · subst hmk; exact Or.inr hkC
                · have hng := hmid_a m hm (by omega) (by omega)
                  exact Or.inl (by by_contra h; exact hng (Or.inl h))
            -- `W[a]` is in `InArc` (since `a < k` and `¬ IsOutC0 W[a]`)!
            obtain ⟨ta, hta, hgta, hsa⟩ := hC0_part _ haC (hW_disj _ (List.getElem_mem _)).1 (hW_disj _ (List.getElem_mem _)).2
            have hta_in : InArc ta := by
              exact hsa.elim id (fun h => (hnoOut_lt a.1 (by omega) a.2 ⟨ta, hta, hgta, h⟩).elim)
            -- `W[k]` MUST also be in `InArc` (otherwise `W[a..k]` is a `CI0`-subpath from `InnerSide` to `OuterSide`, contradicting `hno_cross_sub`!)!
            obtain ⟨tk, htk, hgtk, hsk⟩ := hC0_part _ hkC (hW_disj _ (List.getElem_mem _)).1 (hW_disj _ (List.getElem_mem _)).2
            have htk_in : InArc tk := by
              rcases hsk with h | h
              · exact h
              · exact (hno_cross_sub a.1 k (by omega) hk a.2 hCI_ak
                  (Or.inl ⟨hgta ▸ hInArc_inner ta hta hta_in, hgtk ▸ hOutArc_outer tk htk h⟩)).elim
            -- Both `ta, tk` are in `InArc`, which is `⊆ RightArc(L)` AND `⊆ LeftArc(Rf)`!
            have hsame : ((D.cHi r0 ⟨col.1, by omega⟩ < ta ∧ ta < D.cLo r0 ⟨2 * w - 1 - col.1, by omega⟩ ∧
                D.cHi r0 ⟨col.1, by omega⟩ < tk ∧ tk < D.cLo r0 ⟨2 * w - 1 - col.1, by omega⟩) ∨
               ((ta < D.cLo r0 ⟨col.1, by omega⟩ ∨ D.cHi r0 ⟨2 * w - 1 - col.1, by omega⟩ < ta) ∧
                (tk < D.cLo r0 ⟨col.1, by omega⟩ ∨ D.cHi r0 ⟨2 * w - 1 - col.1, by omega⟩ < tk))) := by
              rcases hcol_LR with hcolL | hcolR
              · rw [hcolL]; left
                dsimp only [InArc, qLX, qRX, qRY, qLY] at hta_in htk_in hq_1 hq_2 hq_3 hb_LX hb_RX hb_RY hb_LY
                refine ⟨?_, ?_, ?_, ?_⟩
                · rcases hta_in with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
                · rcases hta_in with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
                · rcases htk_in with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
                · rcases htk_in with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
              · rw [hcolR]; right
                dsimp only [InArc, qLX, qRX, qRY, qLY] at hta_in htk_in
                exact ⟨hta_in.elim (fun h => Or.inl h.2) (fun h => Or.inr h.1),
                       htk_in.elim (fun h => Or.inl h.2) (fun h => Or.inr h.1)⟩
            obtain ⟨A, hAne, hAhd, hAtl, hAsub, hAst⟩ := harc_walk_col col ta tk hta htk hsame
            refine ⟨A, hAne, hgta ▸ hAhd, hgtk ▸ hAtl,
              fun x hx => ⟨(hN.grounded r0).1.2.2.2.2.1 x (hAsub x hx).1, (hAsub x hx).2⟩,
              fun x hx _ _ => hC0_not_sites x (hAsub x hx).1,
              fun i hi => ?_⟩
            obtain ⟨e, heC, hjo, hadj⟩ := hAst i hi
            exact ⟨e, fun hctr => hN.avoids_center r0 hCyl.1 e.1 heC hctr, hjo, hadj⟩
        obtain ⟨A, hAne, hAh, hAt, hAsub, hAsites, hAst⟩ := hbridge_ak
        cases hAeq : A with
        | nil => exact (hAne hAeq).elim
        | cons a0 as =>
          rw [hAeq] at hAh hAt hAsub hAsites hAst
          have ha0 : a0 = W.verts[a.1]'(by omega) := Option.some.inj hAh
          subst ha0
          have hL1last : L1[L1.length - 1]'(by have := List.length_pos_of_ne_nil hL1ne; omega) = W.verts[a.1]'(by omega) := by
            rw [List.getLast?_eq_getLast_of_ne_nil hL1ne, List.getLast_eq_getElem] at hL1t; exact Option.some.inj hL1t
          refine ⟨L1 ++ as, List.append_ne_nil_of_left_ne_nil hL1ne _,
            by rw [List.head?_append_of_ne_nil _ hL1ne]; exact hL1h,
            by cases as with
               | nil => rw [List.append_nil, hL1t]; simpa using hAt
               | cons b bs => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs)]; simpa using hAt,
            fun x hx => by
              exact (List.mem_append.mp hx).elim (hL1sub x) (fun h => hAsub x (List.mem_cons_of_mem _ h)),
            fun x hx hxf hxk => by
              have ha_not_site : a.1 > 0 → W.verts[a.1]'(by omega) ∉ S.sites := fun hpos => by
                have hin : W.verts[a.1]'(by omega) ∈ W.inner := by
                  unfold Path.inner; rw [List.mem_iff_getElem]
                  refine ⟨a.1 - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
                  rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
                exact hWp.2 _ hin
              rcases List.mem_append.mp hx with h | h
              · by_cases hxa : x = W.verts[a.1]'(by omega)
                · subst hxa
                  by_cases ha0' : a.1 = 0
                  · exfalso; apply hxf; rw [← path_verts_zero_ni hWp.1.1]; congr 1
                  · exact ha_not_site (by omega)
                · exact hL1sites x h hxf hxa
              · by_cases hxa : x = W.verts[a.1]'(by omega)
                · subst hxa
                  by_cases ha0' : a.1 = 0
                  · exfalso; apply hxf; rw [← path_verts_zero_ni hWp.1.1]; congr 1
                  · exact ha_not_site (by omega)
                · exact hAsites x (List.mem_cons_of_mem _ h) hxa hxk,
            fun i hi => ?_⟩
          simp only [List.length_append] at hi
          by_cases h1 : i + 1 < L1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hL1st i h1
          · by_cases h2 : i + 1 = L1.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hi_eq : L1[i]'(by omega) = W.verts[a.1]'(by omega) := by rw [← hL1last]; congr 1; omega
              have h0 : i + 1 - L1.length = 0 := by omega
              rw [hi_eq]; simp only [h0]; exact hAst 0 (by simp; omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hidx : i + 1 - L1.length = (i - L1.length) + 1 := by omega
              have hst := hAst (i - L1.length + 1) (by simp; omega)
              simp only [List.getElem_cons_succ] at hst; simpa only [hidx] using hst
  -- Now split on whether `W` EVER visits `IsOutC0`!
  by_cases hexOut : ∃ (m : ℕ) (hm : m < W.verts.length), IsOutC0 (W.verts[m]'hm)
  · -- Case B: take the FIRST index `k_out` on `W` with `IsOutC0 (W.verts[k_out])`!
    let Sout := (Finset.univ : Finset (Fin W.verts.length)).filter fun m => IsOutC0 (W.verts[m])
    have hSout_ne : Sout.Nonempty := by
      rcases hexOut with ⟨m, hm, hmO⟩
      exact ⟨⟨m, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmO⟩⟩
    let k_out := Sout.min' hSout_ne
    have hk_out_is : IsOutC0 (W.verts[k_out]) := (Finset.mem_filter.mp (Finset.min'_mem Sout hSout_ne)).2
    have hk_out_min : ∀ m (hm : m < W.verts.length), m < k_out.1 → ¬ IsOutC0 (W.verts[m]'hm) := by
      intro m hm hlt hmO
      have hle := Finset.min'_le Sout ⟨m, hm⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmO⟩)
      have : k_out.1 ≤ m := hle; omega
    rcases hk_out_is with ⟨t_out, ht_out, hgt_out, hOut_LR⟩
    have hk_out_Good : Good (W.verts[k_out]) := Or.inr (hgt_out ▸ hov_mem_C0 t_out ht_out)
    have hnb := bank_crosses_neighbor hS hP D hLR haXY ha_not
    -- Helper: splice `M1` (`W.first → ov[t_out]`), `C0`-arc (`ov[t_out] → pO nb[xLo 0]`), and `pO nb[xLo 0 .. 0]` (`→ xs nb`)!
    have hextend_and_contra : ∀ (col nb : Fin w),
        (col = L ∨ col = Rf) → nb ≠ col →
        (∃ (t_nb : ℕ) (ht_nb : t_nb < ov.length),
          ov[t_nb]'ht_nb = (D.pO nb).verts[D.xLo nb r0]'(by have := D.hxy_ord nb r0; omega) ∧
          let qX : Fin (2 * w) := ⟨col.1, by omega⟩
          let qY : Fin (2 * w) := ⟨2 * w - 1 - col.1, by omega⟩
          ((D.cHi r0 qX < t_out ∧ t_out < D.cLo r0 qY ∧ D.cHi r0 qX < t_nb ∧ t_nb < D.cLo r0 qY) ∨
           ((t_out < D.cLo r0 qX ∨ D.cHi r0 qY < t_out) ∧ (t_nb < D.cLo r0 qX ∨ D.cHi r0 qY < t_nb)))) →
        (¬ IsOutC0 (W.verts[k_out]) ∨
          (col = L ∧ ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = W.verts[k_out] ∧ OutArcL t) ∨
          (col = Rf ∧ ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = W.verts[k_out] ∧ OutArcR t)) →
        (W.first ≠ D.xs nb) →
        ((CyclicBetween (S.sites.idxOf (D.xs col)) (S.sites.idxOf (D.ys col)) (S.sites.idxOf W.first) ∧
          CyclicBetween (S.sites.idxOf (D.ys col)) (S.sites.idxOf (D.xs col)) (S.sites.idxOf (D.xs nb))) ∨
         (CyclicBetween (S.sites.idxOf (D.xs col)) (S.sites.idxOf (D.ys col)) (S.sites.idxOf (D.xs nb)) ∧
          CyclicBetween (S.sites.idxOf (D.ys col)) (S.sites.idxOf (D.xs col)) (S.sites.idxOf W.first))) →
        False := by
      intro col nb hcol_LR hnb_ne ⟨t_nb, ht_nb, hgt_nb, hsame_arc⟩ hlast_ok hne_a_nb hcross_nb
      obtain ⟨M1, hM1ne, hM1h, hM1t, hM1sub, hM1sites, hM1st⟩ :=
        hreroute_prefix col hcol_LR k_out.1 k_out.2 hk_out_Good hk_out_min hlast_ok
      obtain ⟨A2, hA2ne, hA2h, hA2t, hA2sub, hA2st⟩ := harc_walk_col col t_out t_nb ht_out ht_nb hsame_arc
      -- Build the reverse radial path `R3` from `(D.pO nb)[xLo nb r0]` back to `D.xs nb`!
      let R3 : List ℕ := (pathSlice (D.pO nb) 0 (D.xLo nb r0) (Nat.zero_le _) (by have := D.hxy_ord nb r0; omega)).verts.reverse
      have hR3_p := pathSlice_isPathIn (D.hpO_path nb).1 (Nat.zero_le _) (by have := D.hxy_ord nb r0; omega : D.xLo nb r0 < (D.pO nb).verts.length)
      have hR3_ne : R3 ≠ [] := by simp [R3, hR3_p.1]
      have hR3_h : R3.head? = some ((D.pO nb).verts[D.xLo nb r0]'(by have := D.hxy_ord nb r0; omega)) := by
        dsimp only [R3]
        rw [List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil hR3_p.1, List.getLast_eq_getElem]
        simp only [pathSlice_length, pathSlice_getElem]; congr 2; omega
      have hR3_t : R3.getLast? = some (D.xs nb) := by
        dsimp only [R3]
        rw [List.getLast?_reverse, List.head?_eq_some_head hR3_p.1, List.head_eq_getElem_zero]
        simp only [pathSlice_getElem, Nat.add_zero]
        rw [path_verts_zero_ni (D.hpO_path nb).1.1, D.hpO_first nb]
      have hR3_sub : ∀ x ∈ R3, x < S.graph.n ∧ x ∉ (D.pO col).verts := fun x hx => by
        rcases (pathSlice_verts_mem _ _ x).mp (List.mem_reverse.mp hx) with ⟨m, _, _, hm, rfl⟩
        exact ⟨(D.hpO_path nb).1.2.2.2.1 _ (List.getElem_mem hm),
               Set.disjoint_left.mp (D.hpO_disj nb col hnb_ne) (List.getElem_mem hm)⟩
      have hR3_sites : ∀ x ∈ R3, x ≠ D.xs nb → x ∉ S.sites := fun x hx hxn hxS => by
        rcases (pathSlice_verts_mem _ _ x).mp (List.mem_reverse.mp hx) with ⟨m, _, hm2, hm, rfl⟩
        have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hxn (by subst h; rw [path_verts_zero_ni (D.hpO_path nb).1.1, D.hpO_first nb])
        have hml : m + 1 < (D.pO nb).verts.length := by have := D.hxy_ord nb r0; omega
        have hin : (D.pO nb).verts[m]'hm ∈ (D.pO nb).inner := by
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
        exact (D.hpO_path nb).2 _ hin hxS
      have hR3_st : ∀ i (hi : i + 1 < R3.length),
          ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
            Joins (S.graph.edge e) (R3[i]'(by omega)) (R3[i + 1]'hi) ∧
            S.graph.adj.Adj (R3[i]'(by omega)) (R3[i + 1]'hi) := by
        intro i hi
        dsimp only [R3] at hi ⊢
        rw [List.length_reverse, pathSlice_length] at hi
        rw [List.getElem_reverse, List.getElem_reverse]
        simp only [pathSlice_length, pathSlice_getElem]
        let m := D.xLo nb r0 - (i + 1)
        have hm_lt : m < D.xLo nb r0 := by omega
        have hm1 : m + 1 = D.xLo nb r0 - i := by omega
        have hke : m < (D.pO nb).edges.length := by have := (D.hpO_path nb).1.2.2.1; have := D.hxy_ord nb r0; omega
        obtain ⟨hlt, _, hjo⟩ := (D.hpO_path nb).1.2.2.2.2 ⟨m, hke⟩
        rw [List.getD_eq_getElem (D.pO nb).verts 0 (n := m) (by have := D.hxy_ord nb r0; omega),
            List.getD_eq_getElem (D.pO nb).verts 0 (n := m + 1) (by have := D.hxy_ord nb r0; omega)] at hjo
        have hnot_ctr : (D.pO nb).edges[m]'hke ∉ (R.cells[R.center]'hCyl.1).edges := by
          intro hctr
          obtain ⟨_, he1, he2⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem hCyl.1) _ hctr
          have hmI : (D.pO nb).verts[m]'(by have := D.hxy_ord nb r0; omega) ∈ I0.verts := by
            rcases hjo with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact hpart0.2.2.2.2.2.2.2.1 _ (e1 ▸ he1)
            · exact hpart0.2.2.2.2.2.2.2.1 _ (e2 ▸ he2)
          exact D.hxy_not_inner nb r0 m (by have := D.hxy_ord nb r0; omega) (Or.inl hm_lt) (Or.inl hmI)
        have hjo0 : Joins (S.graph.edge ⟨(D.pO nb).edges[m]'hke, hlt⟩)
            ((D.pO nb).verts[m]'(by have := D.hxy_ord nb r0; omega))
            ((D.pO nb).verts[D.xLo nb r0 - i]'(by have := D.hxy_ord nb r0; omega)) := by
          simpa only [hm1, Fin.getElem_fin] using hjo
        have hjo' : Joins (S.graph.edge ⟨(D.pO nb).edges[m]'hke, hlt⟩)
            ((D.pO nb).verts[D.xLo nb r0 - i]'(by have := D.hxy_ord nb r0; omega))
            ((D.pO nb).verts[m]'(by have := D.hxy_ord nb r0; omega)) := by
          unfold Joins at hjo0 ⊢; exact Or.symm hjo0
        have hadj0 : S.graph.adj.Adj
            ((D.pO nb).verts[m]'(by have := D.hxy_ord nb r0; omega))
            ((D.pO nb).verts[D.xLo nb r0 - i]'(by have := D.hxy_ord nb r0; omega)) := by
          simpa only [hm1] using path_adj_step_ni (D.hpO_path nb).1 m (by have := D.hxy_ord nb r0; omega)
        have hadj' : S.graph.adj.Adj
            ((D.pO nb).verts[D.xLo nb r0 - i]'(by have := D.hxy_ord nb r0; omega))
            ((D.pO nb).verts[m]'(by have := D.hxy_ord nb r0; omega)) := hadj0.symm
        have heq1 : 0 + (D.xLo nb r0 - 0 + 1 - 1 - i) = D.xLo nb r0 - i := by omega
        have heq2 : 0 + (D.xLo nb r0 - 0 + 1 - 1 - (i + 1)) = m := by dsimp only [m]; omega
        refine ⟨⟨(D.pO nb).edges[m]'hke, hlt⟩, hnot_ctr, ?_, ?_⟩
        · simpa only [heq1, heq2] using hjo'
        · simpa only [heq1, heq2] using hadj'
      -- Concatenate `M1 ++ A2.tail ++ R3.tail`!
      have hjoin_walk : ∀ (P1 P2 : List ℕ) (u m v : ℕ),
          P1 ≠ [] → P2 ≠ [] → P1.head? = some u → P1.getLast? = some m → P2.head? = some m → P2.getLast? = some v →
          (∀ x ∈ P1, x < S.graph.n ∧ x ∉ (D.pO col).verts) →
          (∀ x ∈ P2, x < S.graph.n ∧ x ∉ (D.pO col).verts) →
          (∀ x ∈ P1, x ≠ u → x ≠ m → x ∉ S.sites) →
          (∀ x ∈ P2, x ≠ m → x ≠ v → x ∉ S.sites) →
          m ∉ S.sites →
          (∀ i (hi : i + 1 < P1.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
            Joins (S.graph.edge e) (P1[i]'(by omega)) (P1[i + 1]'hi) ∧ S.graph.adj.Adj (P1[i]'(by omega)) (P1[i + 1]'hi)) →
          (∀ i (hi : i + 1 < P2.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
            Joins (S.graph.edge e) (P2[i]'(by omega)) (P2[i + 1]'hi) ∧ S.graph.adj.Adj (P2[i]'(by omega)) (P2[i + 1]'hi)) →
          ∃ Q : List ℕ, Q ≠ [] ∧ Q.head? = some u ∧ Q.getLast? = some v ∧
            (∀ x ∈ Q, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
            (∀ x ∈ Q, x ≠ u → x ≠ v → x ∉ S.sites) ∧
            (∀ i (hi : i + 1 < Q.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
              Joins (S.graph.edge e) (Q[i]'(by omega)) (Q[i + 1]'hi) ∧ S.graph.adj.Adj (Q[i]'(by omega)) (Q[i + 1]'hi)) := by
        intro P1 P2 u m v h1ne h2ne h1h h1t h2h h2t h1sub h2sub h1s h2s hmS h1st h2st
        cases h2eq : P2 with
        | nil => exact (h2ne h2eq).elim
        | cons p0 ps =>
          rw [h2eq] at h2h h2t h2sub h2s h2st
          have hp0 : p0 = m := Option.some.inj h2h; subst p0
          have h1l : P1[P1.length - 1]'(by have := List.length_pos_of_ne_nil h1ne; omega) = m := by
            rw [List.getLast?_eq_getLast_of_ne_nil h1ne, List.getLast_eq_getElem] at h1t; exact Option.some.inj h1t
          refine ⟨P1 ++ ps, List.append_ne_nil_of_left_ne_nil h1ne _,
            by rw [List.head?_append_of_ne_nil _ h1ne]; exact h1h,
            by cases ps with
               | nil => rw [List.append_nil, h1t]; simpa using h2t
               | cons b bs => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs)]; simpa using h2t,
            fun x hx => (List.mem_append.mp hx).elim (h1sub x) (fun h => h2sub x (List.mem_cons_of_mem _ h)),
            fun x hx hxu hxv => by
              by_cases hxm : x = m
              · exact hxm ▸ hmS
              · exact (List.mem_append.mp hx).elim (fun h => h1s x h hxu hxm) (fun h => h2s x (List.mem_cons_of_mem _ h) hxm hxv),
            fun i hi => ?_⟩
          simp only [List.length_append] at hi
          by_cases h1 : i + 1 < P1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact h1st i h1
          · by_cases h2 : i + 1 = P1.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hi_eq : P1[i]'(by omega) = m := by rw [← h1l]; congr 1; omega
              have h0 : i + 1 - P1.length = 0 := by omega
              rw [hi_eq]; simp only [h0]; exact h2st 0 (by simp; omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hidx : i + 1 - P1.length = (i - P1.length) + 1 := by omega
              have hst := h2st (i - P1.length + 1) (by simp; omega)
              simp only [List.getElem_cons_succ] at hst; simpa only [hidx] using hst
      obtain ⟨M12, h12ne, h12h, h12t, h12sub, h12s, h12st⟩ := hjoin_walk M1 A2 W.first (ov[t_out]'ht_out) (ov[t_nb]'ht_nb)
        hM1ne hA2ne hM1h (hgt_out ▸ hM1t) hA2h hA2t hM1sub
        (fun x hx => ⟨(hN.grounded r0).1.2.2.2.2.1 x (hA2sub x hx).1, (hA2sub x hx).2⟩)
        (fun x hx h1 h2 => hM1sites x hx h1 (hgt_out ▸ h2))
        (fun x hx _ _ => hC0_not_sites x (hA2sub x hx).1)
        (hC0_not_sites _ (hov_mem_C0 t_out ht_out))
        hM1st (fun i hi => by obtain ⟨e, heC, hjo, hadj⟩ := hA2st i hi; exact ⟨e, fun h => hN.avoids_center r0 hCyl.1 e.1 heC h, hjo, hadj⟩)
      obtain ⟨M123, h123ne, h123h, h123t, h123sub, h123s, h123st⟩ := hjoin_walk M12 R3 W.first
        ((D.pO nb).verts[D.xLo nb r0]'(by have := D.hxy_ord nb r0; omega)) (D.xs nb)
        h12ne hR3_ne h12h (hgt_nb ▸ h12t) hR3_h hR3_t h12sub hR3_sub
        (fun x hx h1 h2 => h12s x hx h1 (hgt_nb ▸ h2))
        (fun x hx _ h2 => hR3_sites x hx h2)
        (hC0_not_sites _ (hgt_nb ▸ hov_mem_C0 t_nb ht_nb)) h12st hR3_st
      exact hcontra_walk col (D.xs nb) M123 h123ne h123h h123t
        (isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X nb)) hne_a_nb h123sub h123s h123st hcross_nb
    rcases hOut_LR with hOutL | hOutR
    · -- `W[k_out] ∈ OutArcL`: extend to `nb := ⟨L.1 - 1, _⟩` and contradict `ktw_lemma_4_4` against `pO L`!
      let nb : Fin w := ⟨L.1 - 1, by omega⟩
      have ho_nb := D.hxy_ord nb r0
      obtain ⟨t_nb, ht1, ht2, ht_nb, hgt_nb⟩ := (D.hc_mem_X r0 nb _).mp ⟨D.xLo nb r0, le_rfl, ho_nb.1, by omega, rfl⟩
      have ht_nb_L : t_nb < D.cLo r0 qLX := by
        have := D.hc_strict r0 (show (⟨nb.1, by omega⟩ : Fin (2 * w)) < qLX from Fin.mk_lt_mk.mpr (by dsimp only [nb, qLX]; omega))
        omega
      have hne_a_nb : W.first ≠ D.xs nb := fun h => by
        have hout := D.xs_not_subBank_outside hS hP (L := L) (R_idx := Rf) (j := nb) (le_of_lt hLR) (Or.inl (by dsimp only [nb]; omega))
        rw [h] at haXY; exact haXY.elim hout.1 hout.2.1
      exact hextend_and_contra L nb (Or.inl rfl) (fun h => by have := congrArg Fin.val h; dsimp only [nb] at this; omega)
        ⟨t_nb, ht_nb, hgt_nb, Or.inr ⟨hOutL, Or.inl ht_nb_L⟩⟩
        (Or.inr (Or.inl ⟨rfl, t_out, ht_out, hgt_out, hOutL⟩))
        hne_a_nb (hnb.1 nb (by dsimp only [nb]; omega))
    · -- `W[k_out] ∈ OutArcR`: extend to `nb := ⟨Rf.1 + 1, _⟩` and contradict `ktw_lemma_4_4` against `pO Rf`!
      let nb : Fin w := ⟨Rf.1 + 1, by omega⟩
      have ho_nb := D.hxy_ord nb r0
      obtain ⟨t_nb, ht1, ht2, ht_nb, hgt_nb⟩ := (D.hc_mem_X r0 nb _).mp ⟨D.xLo nb r0, le_rfl, ho_nb.1, by omega, rfl⟩
      have ht_nb_R : D.cHi r0 qRX < t_nb ∧ t_nb < D.cLo r0 qRY := by
        have h1 := D.hc_strict r0 (show qRX < (⟨nb.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by dsimp only [nb, qRX]; omega))
        have h2 := D.hc_strict r0 (show (⟨nb.1, by omega⟩ : Fin (2 * w)) < qRY from Fin.mk_lt_mk.mpr (by dsimp only [nb, qRY]; omega))
        omega
      have hne_a_nb : W.first ≠ D.xs nb := fun h => by
        have hout := D.xs_not_subBank_outside hS hP (L := L) (R_idx := Rf) (j := nb) (le_of_lt hLR) (Or.inr (by dsimp only [nb]; omega))
        rw [h] at haXY; exact haXY.elim hout.1 hout.2.1
      exact hextend_and_contra Rf nb (Or.inr rfl) (fun h => by have := congrArg Fin.val h; dsimp only [nb] at this; omega)
        ⟨t_nb, ht_nb, hgt_nb, Or.inl ⟨hOutR.1, hOutR.2, ht_nb_R.1, ht_nb_R.2⟩⟩
        (Or.inr (Or.inr ⟨rfl, t_out, ht_out, hgt_out, hOutR⟩))
        hne_a_nb (hnb.2 nb (by dsimp only [nb]; omega))
  · -- Case A: `W` NEVER visits `IsOutC0`! Reroute ALL of `W` against whichever of `L, Rf` is crossed by `(W.first, W.last)`!
    push Not at hexOut
    have hcross_LR := bank_escape_crosses_boundary hS hP D hLR haXY ha_not hvS hv_not
    rcases hcross_LR with hL | hR'
    · obtain ⟨M, hMne, hMh, hMt, hMsub, hMsites, hMst⟩ :=
        hreroute_prefix L (Or.inl rfl) (W.verts.length - 1) (by have := List.length_pos_of_ne_nil hWp.1.1; omega)
          hGood_last (fun m hm _ => hexOut m hm) (Or.inl (hexOut _ _))
      rw [path_verts_last_ni hWp.1.1] at hMt hMsites
      exact hcontra_walk L W.last M hMne hMh hMt hvS hW_ne hMsub hMsites hMst hL
    · obtain ⟨M, hMne, hMh, hMt, hMsub, hMsites, hMst⟩ :=
        hreroute_prefix Rf (Or.inr rfl) (W.verts.length - 1) (by have := List.length_pos_of_ne_nil hWp.1.1; omega)
          hGood_last (fun m hm _ => hexOut m hm) (Or.inl (hexOut _ _))
      rw [path_verts_last_ni hWp.1.1] at hMt hMsites
      exact hcontra_walk Rf W.last M hMne hMh hMt hvS hW_ne hMsub hMsites hMst hR'


end Wall

end MinorDecomp
