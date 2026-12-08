module

public import MinorDecomp.Wall.MeshIntervals
import MinorDecomp.Wall.CrossesClique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import MinorDecomp.Wram.FastArithHook

/-!
# Clique minors forced by middle jumps (`[GSW, Lemma 4.3]`)

This file formalizes Lemma 4.3 (`KtFromJumps`) of Gorsky, Seweryn, and Wiederrecht,
*Polynomial bounds for the Graph Minor Structure Theorem* (`arXiv:2504.02532v1`, `[GSW]`):

* `kt_from_jumps`: for `t ≥ 5`, a `(w × 2t)`-mesh in `G` with `t^3` pairwise vertex-disjoint
  middle jumps whose endpoints lie on `2t^3` pairwise non-consecutive vertical paths yields a
  `K_t` minor model in `G` controlled by the mesh.
-/

namespace MinorDecomp

namespace Wall

/-! ## Proof of Lemma 4.3 (`[GSW]`, `KtFromJumps`) -/

private lemma isSimplePath_reverse' {V : Type*} {G : SimpleGraph V} {P : List V}
    (hP : IsSimplePath G P) : IsSimplePath G P.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr hP.1, List.nodup_reverse.mpr hP.2.1, ?_⟩
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h2 := hP.2.2 (P.length - 1 - (i + 1)) (by omega)
  have hidx : P.length - 1 - (i + 1) + 1 = P.length - 1 - i := by omega
  simpa only [hidx] using h2.symm

private lemma isConnectedSet_union_of_inter {G : Graph} {S₁ S₂ : Set ℕ}
    (h₁ : G.IsConnectedSet S₁) (h₂ : G.IsConnectedSet S₂)
    {v : ℕ} (hv₁ : v ∈ S₁) (hv₂ : v ∈ S₂) :
    G.IsConnectedSet (S₁ ∪ S₂) := by
  refine { preconnected := ?_, nonempty := ⟨⟨v, Or.inl hv₁⟩⟩ }
  let emb₁ : (G.adj.induce S₁) →g (G.adj.induce (S₁ ∪ S₂)) :=
    { toFun := fun x => ⟨x.1, Or.inl x.2⟩, map_rel' := fun h => h }
  let emb₂ : (G.adj.induce S₂) →g (G.adj.induce (S₁ ∪ S₂)) :=
    { toFun := fun x => ⟨x.1, Or.inr x.2⟩, map_rel' := fun h => h }
  have hto : ∀ x : (S₁ ∪ S₂ : Set ℕ),
      (G.adj.induce (S₁ ∪ S₂)).Reachable x ⟨v, Or.inl hv₁⟩ := by
    intro ⟨u, hu⟩
    rcases hu with hu₁ | hu₂
    · obtain ⟨w⟩ := h₁.preconnected ⟨u, hu₁⟩ ⟨v, hv₁⟩
      exact (w.map emb₁).reachable
    · obtain ⟨w⟩ := h₂.preconnected ⟨u, hu₂⟩ ⟨v, hv₂⟩
      exact (w.map emb₂).reachable
  intro x y
  exact (hto x).trans (hto y).symm

private lemma isConnectedSet_of_simplePath {G : Graph} {L : List ℕ} (h : IsSimplePath G.adj L) :
    G.IsConnectedSet {v | v ∈ L} :=
  isConnectedSet_of_chain h.1 h.2.2

private lemma isConnectedSet_append_of_inter {G : Graph} {L₁ L₂ : List ℕ}
    (h₁ : G.IsConnectedSet {v | v ∈ L₁}) (h₂ : G.IsConnectedSet {v | v ∈ L₂})
    {v : ℕ} (hv₁ : v ∈ L₁) (hv₂ : v ∈ L₂) :
    G.IsConnectedSet {v | v ∈ L₁ ++ L₂} := by
  have heq : {u | u ∈ L₁ ++ L₂} = {u | u ∈ L₁} ∪ {u | u ∈ L₂} := by
    ext u; simp [List.mem_append]
  rw [heq]
  exact isConnectedSet_union_of_inter h₁ h₂ hv₁ hv₂

private lemma isConnectedSet_append_of_adj {G : Graph} {L₁ L₂ : List ℕ}
    (h₁ : G.IsConnectedSet {v | v ∈ L₁}) (h₂ : G.IsConnectedSet {v | v ∈ L₂})
    {u v : ℕ} (hu : u ∈ L₁) (hv : v ∈ L₂) (hadj : G.adj.Adj u v) :
    G.IsConnectedSet {w | w ∈ L₁ ++ L₂} := by
  have heq : {w | w ∈ L₁ ++ L₂} = {w | w ∈ L₁} ∪ {w | w ∈ L₂} := by
    ext w; simp [List.mem_append]
  rw [heq]
  exact isConnectedSet_union_of_adj h₁ h₂ hu hv hadj

private lemma isMiddleVertexOn_notMem_horiz {G : Graph} {w t : ℕ} {ht : 1 ≤ t}
    {M : Mesh w (2 * t)} (hM : M.IsMesh G) {i : Fin w} {v : ℕ}
    (hmid : M.IsMiddleVertexOn ht i v) (j : Fin (2 * t)) : v ∉ M.horiz j := by
  rcases hmid with ⟨k, hk, hlo, hhi, rfl⟩
  intro hv
  have hrng := (hM.2.2.2.2.2.2.2.2.2.1 i j k hk).mp hv
  by_cases hjt : j.1 < t
  · by_cases hjeq : j.1 = t - 1
    · have : j = ⟨t - 1, by omega⟩ := Fin.ext hjeq; rw [this] at hrng; omega
    · have hord := hM.2.2.2.2.2.1 i j ⟨t - 1, by omega⟩ (by show j.1 < t - 1; omega)
      have hb := hM.2.2.2.2.1 i ⟨t - 1, by omega⟩
      omega
  · by_cases hjeq : j.1 = t
    · have : j = ⟨t, by omega⟩ := Fin.ext hjeq; rw [this] at hrng; omega
    · have hord := hM.2.2.2.2.2.1 i ⟨t, by omega⟩ j (by show t < j.1; omega)
      have hb := hM.2.2.2.2.1 i ⟨t, by omega⟩
      omega

private lemma isMiddleVertexOn_mem_vert {w t : ℕ} {ht : 1 ≤ t} {M : Mesh w (2 * t)}
    {i : Fin w} {v : ℕ} (h : M.IsMiddleVertexOn ht i v) : v ∈ M.vert i := by
  rcases h with ⟨k, hk, _, _, rfl⟩
  exact List.getElem_mem hk

private lemma isMiddleVertexOn_unique_col {G : Graph} {w t : ℕ} {ht : 1 ≤ t}
    {M : Mesh w (2 * t)} (hM : M.IsMesh G) {i₁ i₂ : Fin w} {v : ℕ}
    (h₁ : M.IsMiddleVertexOn ht i₁ v) (h₂ : M.IsMiddleVertexOn ht i₂ v) : i₁ = i₂ := by
  by_contra hne
  exact hM.2.2.1 i₁ i₂ hne v (isMiddleVertexOn_mem_vert h₁) (isMiddleVertexOn_mem_vert h₂)

private lemma simplePath_splice {G : Graph} {X Y : List ℕ} {z : ℕ}
    (hX : IsSimplePath G.adj X) (hY : IsSimplePath G.adj Y)
    (hXl : X.getLast? = some z) (hYh : Y.head? = some z)
    (hinter : ∀ v ∈ X, v ∈ Y → v = z) :
    IsSimplePath G.adj (X ++ Y.tail) ∧
    (X ++ Y.tail).head? = X.head? ∧
    (X ++ Y.tail).getLast? = Y.getLast? ∧
    (∀ v, v ∈ X ++ Y.tail ↔ v ∈ X ∨ v ∈ Y) := by
  cases Y with
  | nil => simp at hYh
  | cons y₀ ys =>
    simp only [List.head?_cons, Option.some.injEq] at hYh
    subst y₀
    simp only [List.tail_cons]
    have hdisj_Xys : ∀ v ∈ X, v ∉ ys := fun v hvX hvys => by
      have hvz : v = z := hinter v hvX (List.mem_cons_of_mem _ hvys)
      subst hvz
      exact (List.nodup_cons.mp hY.2.1).1 hvys
    have hnd : (X ++ ys).Nodup :=
      List.nodup_append.mpr ⟨hX.2.1, (List.nodup_cons.mp hY.2.1).2,
        fun u huX v hvys heq => hdisj_Xys u huX (heq ▸ hvys)⟩
    have hne : X ++ ys ≠ [] := by intro h; exact hX.1 (List.append_eq_nil_iff.mp h).1
    have hchain : ∀ (i : ℕ) (hi : i + 1 < (X ++ ys).length),
        G.adj.Adj (X ++ ys)[i] (X ++ ys)[i + 1] := by
      intro i hi
      rw [List.length_append] at hi
      by_cases h1 : i + 1 < X.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact hX.2.2 i h1
      · by_cases h2 : i < X.length
        · have hi_eq : i = X.length - 1 := by omega
          rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
          have hx_last : X[i]'h2 = z := by
            have hgl : X.getLast? = some (X[X.length - 1]'(by omega)) := by
              rw [List.getLast?_eq_getLast_of_ne_nil hX.1, List.getLast_eq_getElem]
            have := Option.some.inj (hgl.symm.trans hXl)
            simpa [hi_eq] using this
          have hidx0 : i + 1 - X.length = 0 := by omega
          rw [hx_last]
          have hy0 : G.adj.Adj ((z :: ys)[0]'(by simp)) ((z :: ys)[1]'(by simp; omega)) :=
            hY.2.2 0 (by simp; omega)
          simpa [hidx0] using hy0
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hadj := hY.2.2 (i - X.length + 1) (by simp; omega)
          have he2 : i + 1 - X.length = (i - X.length) + 1 := by omega
          simpa [he2] using hadj
    refine ⟨⟨hne, hnd, hchain⟩, by rw [List.head?_append, List.head?_eq_some_head hX.1]; rfl, ?_, ?_⟩
    · cases ys with
      | nil => simpa using hXl
      | cons y₁ ys' =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)]
    · intro v
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl (by
            have hgl := List.getLast?_eq_getLast_of_ne_nil hX.1
            rw [hXl] at hgl
            exact Option.some.inj hgl ▸ List.getLast_mem hX.1)
        · exact Or.inr h

private lemma mem_pathInner_of_not_end {V : Type*} {P : List V} {v : V}
    (hv : v ∈ P) (hnot : v ∉ pathEnds P) : v ∈ pathInner P := by
  cases P with
  | nil => simp at hv
  | cons x xs =>
    have hvx : v ≠ x := fun h => hnot (Or.inl (by simp [h]))
    have hvxs : v ∈ xs := (List.mem_cons.mp hv).resolve_left hvx
    have hxs_ne : xs ≠ [] := by intro h; subst h; simp at hvxs
    have hgl : (x :: xs).getLast? = some (xs.getLast hxs_ne) := by
      rw [List.getLast?_cons_of_ne_nil hxs_ne, List.getLast?_eq_getLast_of_ne_nil hxs_ne]
    have hv_ne_last : v ≠ xs.getLast hxs_ne := fun h => hnot (Or.inr (hgl.trans (congrArg some h.symm)))
    simp only [pathInner, List.tail_cons]
    have hsplit : xs = xs.dropLast ++ [xs.getLast hxs_ne] := (List.dropLast_append_getLast hxs_ne).symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hvxs
    exact hvxs.resolve_right hv_ne_last

private lemma mem_pathInner_reverse {V : Type*} {P : List V} (hnd : P.Nodup) {v : V}
    (hv : v ∈ pathInner P.reverse) : v ∈ pathInner P := by
  have hv_tail : v ∈ P.reverse.tail := List.mem_of_mem_dropLast hv
  have hv_rev : v ∈ P.reverse := List.mem_of_mem_tail hv_tail
  have hvP : v ∈ P := List.mem_reverse.mp hv_rev
  refine mem_pathInner_of_not_end hvP fun hend => ?_
  have hnd_rev : P.reverse.Nodup := List.nodup_reverse.mpr hnd
  rcases hend with hhd | htl
  · -- `P.head? = some v`, so `P.reverse.getLast? = some v`!
    have hgl : P.reverse.getLast? = some v := by rw [List.getLast?_reverse]; exact hhd
    cases hr : P.reverse with
    | nil => simp [hr] at hv_rev
    | cons y ys =>
      rw [hr] at hnd_rev hv hgl
      simp only [pathInner, List.tail_cons] at hv
      have hys_ne : ys ≠ [] := by intro h; subst h; simp at hv
      rw [List.getLast?_cons_of_ne_nil hys_ne, List.getLast?_eq_getLast_of_ne_nil hys_ne,
        Option.some.injEq] at hgl
      have hnd_ys := (List.nodup_cons.mp hnd_rev).2
      have hsplit : ys = ys.dropLast ++ [ys.getLast hys_ne] := (List.dropLast_append_getLast hys_ne).symm
      rw [hsplit, List.nodup_append] at hnd_ys
      exact hnd_ys.2.2 v hv (ys.getLast hys_ne) (List.mem_singleton_self _) hgl.symm
  · -- `P.getLast? = some v`, so `P.reverse.head? = some v`!
    have hhd' : P.reverse.head? = some v := by rw [List.head?_reverse]; exact htl
    cases hr : P.reverse with
    | nil => simp [hr] at hv_rev
    | cons y ys =>
      rw [hr] at hnd_rev hv_tail hhd'
      simp only [List.head?_cons, Option.some.injEq] at hhd'
      subst hhd'
      simp only [List.tail_cons] at hv_tail
      exact (List.nodup_cons.mp hnd_rev).1 hv_tail

/-- Horizontal submesh of `M` restricted to columns `lo .. hi` (`lo ≤ hi < w`). -/
private def Mesh.subMesh {w h : ℕ} (M : Mesh w h) (lo hi : ℕ)
    (hlo_hi : lo ≤ hi) (hhi_lt : hi < w) : Mesh (hi - lo + 1) h where
  vert := fun i => M.vert ⟨lo + i.1, by omega⟩
  horiz := fun j => listSlice (M.horiz j) (M.qLo ⟨lo, by omega⟩ j) (M.qHi ⟨hi, hhi_lt⟩ j)
  pLo := fun i j => M.pLo ⟨lo + i.1, by omega⟩ j
  pHi := fun i j => M.pHi ⟨lo + i.1, by omega⟩ j
  qLo := fun i j => M.qLo ⟨lo + i.1, by omega⟩ j - M.qLo ⟨lo, by omega⟩ j
  qHi := fun i j => M.qHi ⟨lo + i.1, by omega⟩ j - M.qLo ⟨lo, by omega⟩ j

private lemma Mesh.subMesh_isMesh {G : Graph} {w h : ℕ} {M : Mesh w h} (hM : M.IsMesh G)
    {lo hi : ℕ} (hlo_hi : lo ≤ hi) (hhi_lt : hi < w) :
    (M.subMesh lo hi hlo_hi hhi_lt).IsMesh G := by
  rcases hM with ⟨hV, hH, hVd, hHd, hB, hPord, hQord, hPends, hQends, hPmem, hQmem⟩
  have hqLo_le : ∀ (i : Fin (hi - lo + 1)) (j : Fin h),
      M.qLo ⟨lo, by omega⟩ j ≤ M.qLo ⟨lo + i.1, by omega⟩ j ∧
      M.qHi ⟨lo + i.1, by omega⟩ j ≤ M.qHi ⟨hi, hhi_lt⟩ j := by
    intro i j
    have h1 : M.qLo ⟨lo, by omega⟩ j ≤ M.qLo ⟨lo + i.1, by omega⟩ j := by
      by_cases hi0 : i.1 = 0
      · have : (⟨lo + i.1, by omega⟩ : Fin w) = ⟨lo, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]
      · have hord := hQord j ⟨lo, by omega⟩ ⟨lo + i.1, by omega⟩ (by show lo < lo + i.1; omega)
        have := hB ⟨lo, by omega⟩ j
        omega
    have h2 : M.qHi ⟨lo + i.1, by omega⟩ j ≤ M.qHi ⟨hi, hhi_lt⟩ j := by
      by_cases hih : lo + i.1 = hi
      · have : (⟨lo + i.1, by omega⟩ : Fin w) = ⟨hi, hhi_lt⟩ := Fin.ext hih
        rw [this]
      · have hord := hQord j ⟨lo + i.1, by omega⟩ ⟨hi, hhi_lt⟩ (by show lo + i.1 < hi; omega)
        have := hB ⟨hi, hhi_lt⟩ j
        omega
    exact ⟨h1, h2⟩
  have hlo_hi_q : ∀ j : Fin h, M.qLo ⟨lo, by omega⟩ j ≤ M.qHi ⟨hi, hhi_lt⟩ j := fun j => by
    have h0 := hqLo_le ⟨0, by omega⟩ j
    have hfin : (⟨lo + (⟨0, by omega⟩ : Fin (hi - lo + 1)).1, by omega⟩ : Fin w) = ⟨lo, by omega⟩ :=
      Fin.ext (Nat.add_zero lo)
    rw [hfin] at h0
    have := hB ⟨lo, by omega⟩ j
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact hV ⟨lo + i.1, by omega⟩
  · intro j
    have hbh := hB ⟨hi, hhi_lt⟩ j
    refine ⟨isSimplePath_listSlice (hH j).1 (hlo_hi_q j) hbh.2.2.2, fun v hv => ?_⟩
    exact (hH j).2 v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  · intro i₁ i₂ hne
    exact hVd ⟨lo + i₁.1, by omega⟩ ⟨lo + i₂.1, by omega⟩
      (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
  · intro j₁ j₂ hne v hv₁ hv₂
    exact hHd j₁ j₂ hne v (List.mem_of_mem_drop (List.mem_of_mem_take hv₁))
      (List.mem_of_mem_drop (List.mem_of_mem_take hv₂))
  · intro i j
    dsimp only [Mesh.subMesh]
    have hb := hB ⟨lo + i.1, by omega⟩ j
    have hbh := hB ⟨hi, hhi_lt⟩ j
    have hq := hqLo_le i j
    rw [listSlice_length (hlo_hi_q j) hbh.2.2.2]
    omega
  · intro i j₁ j₂ hlt; exact hPord ⟨lo + i.1, by omega⟩ j₁ j₂ hlt
  · intro j i₁ i₂ hlt
    dsimp only [Mesh.subMesh]
    have hord := hQord j ⟨lo + i₁.1, by omega⟩ ⟨lo + i₂.1, by omega⟩ (by show lo + i₁.1 < lo + i₂.1; omega)
    have hq₁ := hqLo_le i₁ j
    have hq₂ := hqLo_le i₂ j
    have hb₁ := hB ⟨lo + i₁.1, by omega⟩ j
    omega
  · intro i hh; exact hPends ⟨lo + i.1, by omega⟩ hh
  · intro j _
    dsimp only [Mesh.subMesh]
    have hbh := hB ⟨hi, hhi_lt⟩ j
    rw [listSlice_length (hlo_hi_q j) hbh.2.2.2]
    have h0 : (⟨lo + 0, by omega⟩ : Fin w) = ⟨lo, by omega⟩ := Fin.ext (Nat.add_zero lo)
    have h1 : (⟨lo + (hi - lo + 1 - 1), by omega⟩ : Fin w) = ⟨hi, hhi_lt⟩ := Fin.ext (by dsimp; omega)
    rw [h0, h1]
    have := hlo_hi_q j
    omega
  · intro i j k hk
    dsimp only [Mesh.subMesh]
    have hbh := hB ⟨hi, hhi_lt⟩ j
    have hq := hqLo_le i j
    constructor
    · intro hv
      exact (hPmem ⟨lo + i.1, by omega⟩ j k hk).mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))
    · intro hrng
      have hvH : (M.vert ⟨lo + i.1, by omega⟩)[k]'hk ∈ M.horiz j :=
        (hPmem ⟨lo + i.1, by omega⟩ j k hk).mpr hrng
      rcases List.mem_iff_getElem.mp hvH with ⟨idx, hidx, heq⟩
      rw [mem_listSlice_iff (hlo_hi_q j) hbh.2.2.2]
      have hidx_rng := (hQmem ⟨lo + i.1, by omega⟩ j idx hidx).mp (heq.symm ▸ List.getElem_mem hk)
      exact ⟨idx, hidx, by omega, by omega, heq⟩
  · intro i j k hk
    dsimp only [Mesh.subMesh] at hk ⊢
    have hbh := hB ⟨hi, hhi_lt⟩ j
    have hq := hqLo_le i j
    have h0 := hlo_hi_q j
    have hk' : k < M.qHi ⟨hi, hhi_lt⟩ j + 1 - M.qLo ⟨lo, by omega⟩ j := by
      rwa [listSlice_length h0 hbh.2.2.2] at hk
    rw [listSlice_getElem hk]
    rw [hQmem ⟨lo + i.1, by omega⟩ j _ (by omega)]
    have hbi := hB ⟨lo + i.1, by omega⟩ j
    omega

/-- Two submeshes `[lo₁, hi₁]` and `[lo₂, hi₂]` with `hi₁ ≤ lo₂` meet ONLY inside `M.vert hi₁`
(and are completely disjoint when `hi₁ < lo₂`). -/
private lemma Mesh.subMesh_inter_subset {G : Graph} {w h : ℕ} {M : Mesh w h} (hM : M.IsMesh G)
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (h1 : lo₁ ≤ hi₁) (h1' : hi₁ < w) (h2 : lo₂ ≤ hi₂) (h2' : hi₂ < w)
    (hle : hi₁ ≤ lo₂) {v : ℕ}
    (hv₁ : v ∈ (M.subMesh lo₁ hi₁ h1 h1').verts) (hv₂ : v ∈ (M.subMesh lo₂ hi₂ h2 h2').verts) :
    hi₁ = lo₂ ∧ v ∈ M.vert ⟨hi₁, h1'⟩ := by
  rcases hM with ⟨_, hH, hVd, hHd, hB, _, hQord, _, _, _, hQmem⟩
  have hlo_hi_q : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < w) (j : Fin h),
      M.qLo ⟨a, by omega⟩ j ≤ M.qHi ⟨b, hb⟩ j := by
    intro a b hab hb j
    by_cases heq : a = b
    · subst heq; exact (hB ⟨a, hb⟩ j).2.2.1
    · have := hQord j ⟨a, by omega⟩ ⟨b, hb⟩ (by show a < b; omega)
      have := hB ⟨a, by omega⟩ j; have := hB ⟨b, hb⟩ j; omega
  rcases hv₁ with ⟨i₁, hv₁⟩ | ⟨j₁, hv₁⟩ <;> rcases hv₂ with ⟨i₂, hv₂⟩ | ⟨j₂, hv₂⟩
  · dsimp only [Mesh.subMesh] at hv₁ hv₂
    by_contra h
    have hne : (⟨lo₁ + i₁.1, by omega⟩ : Fin w) ≠ ⟨lo₂ + i₂.1, by omega⟩ := by
      intro heq
      have hval := congrArg Fin.val heq; dsimp at hval
      have heq1 : hi₁ = lo₂ := by omega
      have hcol : (⟨lo₁ + i₁.1, by omega⟩ : Fin w) = ⟨hi₁, h1'⟩ := Fin.ext (by dsimp; omega)
      exact h ⟨heq1, hcol ▸ hv₁⟩
    exact hVd _ _ hne v hv₁ hv₂
  · dsimp only [Mesh.subMesh] at hv₁ hv₂
    have hbh2 := hB ⟨hi₂, h2'⟩ j₂
    rw [mem_listSlice_iff (hlo_hi_q h2 h2' j₂) hbh2.2.2.2] at hv₂
    rcases hv₂ with ⟨k, hk, hklo, _, rfl⟩
    have hrng := (hQmem ⟨lo₁ + i₁.1, by omega⟩ j₂ k hk).mp hv₁
    by_cases hlt : lo₁ + i₁.1 < lo₂
    · have hord := hQord j₂ ⟨lo₁ + i₁.1, by omega⟩ ⟨lo₂, by omega⟩ (by show lo₁ + i₁.1 < lo₂; omega)
      omega
    · have heq1 : hi₁ = lo₂ := by omega
      have hcol : (⟨lo₁ + i₁.1, by omega⟩ : Fin w) = ⟨hi₁, h1'⟩ := Fin.ext (by dsimp; omega)
      exact ⟨heq1, hcol ▸ hv₁⟩
  · dsimp only [Mesh.subMesh] at hv₁ hv₂
    have hbh1 := hB ⟨hi₁, h1'⟩ j₁
    rw [mem_listSlice_iff (hlo_hi_q h1 h1' j₁) hbh1.2.2.2] at hv₁
    rcases hv₁ with ⟨k, hk, _, hkhi, rfl⟩
    have hrng := (hQmem ⟨lo₂ + i₂.1, by omega⟩ j₁ k hk).mp hv₂
    by_cases hlt : hi₁ < lo₂ + i₂.1
    · have hord := hQord j₁ ⟨hi₁, h1'⟩ ⟨lo₂ + i₂.1, by omega⟩ (by show hi₁ < lo₂ + i₂.1; omega)
      omega
    · have heq1 : hi₁ = lo₂ := by omega
      have hcol : (⟨lo₂ + i₂.1, by omega⟩ : Fin w) = ⟨hi₁, h1'⟩ := Fin.ext (by dsimp; omega)
      exact ⟨heq1, hcol ▸ hv₂⟩
  · dsimp only [Mesh.subMesh] at hv₁ hv₂
    have hbh1 := hB ⟨hi₁, h1'⟩ j₁
    have hbh2 := hB ⟨hi₂, h2'⟩ j₂
    rw [mem_listSlice_iff (hlo_hi_q h1 h1' j₁) hbh1.2.2.2] at hv₁
    rw [mem_listSlice_iff (hlo_hi_q h2 h2' j₂) hbh2.2.2.2] at hv₂
    rcases hv₁ with ⟨k₁, hk₁, _, hk₁hi, rfl⟩
    rcases hv₂ with ⟨k₂, hk₂, hk₂lo, _, heq⟩
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      exact hHd j₁ j₂ hne _ (List.getElem_mem hk₁) (heq.symm ▸ List.getElem_mem hk₂)
    subst hj_eq
    have hk_eq : k₁ = k₂ := nodup_getElem_inj (hH j₁).1.2.1 hk₁ hk₂ heq.symm
    subst hk_eq
    by_cases hlt : hi₁ < lo₂
    · have hord := hQord j₁ ⟨hi₁, h1'⟩ ⟨lo₂, by omega⟩ (by show hi₁ < lo₂; omega)
      omega
    · have heq1 : hi₁ = lo₂ := by omega
      have hfin : (⟨lo₂, by omega⟩ : Fin w) = ⟨hi₁, h1'⟩ := Fin.ext heq1.symm
      rw [hfin] at hk₂lo
      exact ⟨heq1, (hQmem ⟨hi₁, h1'⟩ j₁ k₁ hk₁).mpr ⟨hk₂lo, hk₁hi⟩⟩

/-- Composition of a minor model `φ` of `H` in `K` with a list-represented minor model `C` of `K`
in `G`, yielding a minor model `χ` of `H` in `G` with explicit branch sets. -/
private lemma minorModel_comp_lists {H K G : Graph} (hH : H.IsValid)
    (hH_ne : ∀ j : Fin H.m, (H.edge j).1 ≠ (H.edge j).2)
    {φ : MinorModel} (hφ : φ.IsModel H K)
    (C : Fin K.n → List ℕ)
    (hC_lt : ∀ y : Fin K.n, ∀ v ∈ C y, v < G.n)
    (hC_conn : ∀ y : Fin K.n, G.IsConnectedSet {v | v ∈ C y})
    (hC_disj : ∀ y₁ y₂ : Fin K.n, y₁ ≠ y₂ → Disjoint {v | v ∈ C y₁} {v | v ∈ C y₂})
    (hC_adj : ∀ y₁ y₂ : Fin K.n, K.adj.Adj y₁.1 y₂.1 →
      ∃ u ∈ C y₁, ∃ v ∈ C y₂, G.adj.Adj u v) :
    ∃ χ : MinorModel, χ.IsModel H G ∧
      ∀ x : Fin H.n, χ.branchSet x.1 = {v | ∃ y : Fin K.n, y.1 ∈ φ.branchSet x.1 ∧ v ∈ C y} := by
  classical
  let B : Fin H.n → List ℕ := fun x =>
    ((List.finRange K.n).filter (fun y => decide (y.1 ∈ φ.branchSet x.1))).flatMap C
  have hB_mem : ∀ (x : Fin H.n) (v : ℕ), v ∈ B x ↔ ∃ y : Fin K.n, y.1 ∈ φ.branchSet x.1 ∧ v ∈ C y := by
    intro x v
    simp only [B, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hres := exists_minorModel_of_branches (G := G) hH B ?_ ?_ ?_ ?_
  · rcases hres with ⟨χ, hχ, hχB⟩
    refine ⟨χ, hχ, fun x => ?_⟩
    rw [hχB x]
    ext v; exact hB_mem x v
  · intro x v hv
    rcases (hB_mem x v).mp hv with ⟨y, _, hvy⟩
    exact hC_lt y v hvy
  · intro x
    have hconn_φ := hφ.2.2.2.1 x.1 x.2
    obtain ⟨⟨y₀, hy₀⟩⟩ := hconn_φ.nonempty
    have hy₀_lt : y₀ < K.n := hφ.2.2.1 x.1 x.2 y₀ hy₀
    obtain ⟨⟨v₀, hv₀⟩⟩ := (hC_conn ⟨y₀, hy₀_lt⟩).nonempty
    refine { preconnected := ?_, nonempty := ⟨⟨v₀, (hB_mem x v₀).mpr ⟨⟨y₀, hy₀_lt⟩, hy₀, hv₀⟩⟩⟩ }
    -- Any `u ∈ C y₁` and `v ∈ C y₂` with `y₁, y₂ ∈ φ.branchSet x` are connected in `G[B x]`!
    have hwalk_reach : ∀ {y₁ y₂ : {y : ℕ // y ∈ φ.branchSet x.1}}
        (w : (K.adj.induce (φ.branchSet x.1)).Walk y₁ y₂),
        ∀ (u : ℕ) (hu : u ∈ C ⟨y₁.1, hφ.2.2.1 x.1 x.2 y₁.1 y₁.2⟩)
          (v : ℕ) (hv : v ∈ C ⟨y₂.1, hφ.2.2.1 x.1 x.2 y₂.1 y₂.2⟩),
          (G.adj.induce {a | a ∈ B x}).Reachable
            ⟨u, (hB_mem x u).mpr ⟨_, y₁.2, hu⟩⟩ ⟨v, (hB_mem x v).mpr ⟨_, y₂.2, hv⟩⟩ := by
      intro y₁ y₂ w
      induction w with
      | @nil y =>
        intro u hu v hv
        let emb : (G.adj.induce {a | a ∈ C ⟨y.1, hφ.2.2.1 x.1 x.2 y.1 y.2⟩}) →g
            (G.adj.induce {a | a ∈ B x}) :=
          { toFun := fun a => ⟨a.1, (hB_mem x a.1).mpr ⟨_, y.2, a.2⟩⟩, map_rel' := fun h => h }
        obtain ⟨p⟩ := (hC_conn ⟨y.1, hφ.2.2.1 x.1 x.2 y.1 y.2⟩).preconnected ⟨u, hu⟩ ⟨v, hv⟩
        exact (p.map emb).reachable
      | @cons y₁ y₂ y₃ hadj _ ih =>
        intro u hu v hv
        obtain ⟨a₁, ha₁, a₂, ha₂, hGadj⟩ := hC_adj ⟨y₁.1, hφ.2.2.1 x.1 x.2 y₁.1 y₁.2⟩
          ⟨y₂.1, hφ.2.2.1 x.1 x.2 y₂.1 y₂.2⟩ hadj
        let emb₁ : (G.adj.induce {a | a ∈ C ⟨y₁.1, hφ.2.2.1 x.1 x.2 y₁.1 y₁.2⟩}) →g
            (G.adj.induce {a | a ∈ B x}) :=
          { toFun := fun a => ⟨a.1, (hB_mem x a.1).mpr ⟨_, y₁.2, a.2⟩⟩, map_rel' := fun h => h }
        obtain ⟨p₁⟩ := (hC_conn ⟨y₁.1, hφ.2.2.1 x.1 x.2 y₁.1 y₁.2⟩).preconnected ⟨u, hu⟩ ⟨a₁, ha₁⟩
        have hstep : (G.adj.induce {a | a ∈ B x}).Reachable
            ⟨a₁, (hB_mem x a₁).mpr ⟨_, y₁.2, ha₁⟩⟩ ⟨a₂, (hB_mem x a₂).mpr ⟨_, y₂.2, ha₂⟩⟩ :=
          SimpleGraph.Adj.reachable hGadj
        exact (p₁.map emb₁).reachable.trans (hstep.trans (ih a₂ ha₂ v hv))
    intro ⟨u, hu⟩ ⟨v, hv⟩
    rcases (hB_mem x u).mp hu with ⟨y₁, hy₁, huy₁⟩
    rcases (hB_mem x v).mp hv with ⟨y₂, hy₂, hvy₂⟩
    obtain ⟨w⟩ := hconn_φ.preconnected ⟨y₁.1, hy₁⟩ ⟨y₂.1, hy₂⟩
    exact hwalk_reach w u huy₁ v hvy₂
  · intro x₁ x₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    rcases (hB_mem x₁ v).mp hv₁ with ⟨y₁, hy₁, hvy₁⟩
    rcases (hB_mem x₂ v).mp hv₂ with ⟨y₂, hy₂, hvy₂⟩
    by_cases hy : y₁ = y₂
    · subst hy
      exact Set.disjoint_left.mp (hφ.2.2.2.2.1 x₁.1 x₁.2 x₂.1 x₂.2 (fun h => hne (Fin.ext h))) hy₁ hy₂
    · exact Set.disjoint_left.mp (hC_disj y₁ y₂ hy) hvy₁ hvy₂
  · intro j
    have he := hH (H.edge j) (List.getElem_mem j.2)
    obtain ⟨he_lt, u_K, hu_K, v_K, hv_K, hjoins⟩ := hφ.2.2.2.2.2 j
    have hu_lt : u_K < K.n := hφ.2.2.1 _ he.1 u_K hu_K
    have hv_lt : v_K < K.n := hφ.2.2.1 _ he.2 v_K hv_K
    have huv_ne : u_K ≠ v_K := fun heq =>
      Set.disjoint_left.mp (hφ.2.2.2.2.1 _ he.1 _ he.2 (hH_ne j)) hu_K (heq ▸ hv_K)
    have hKadj : K.adj.Adj u_K v_K := ⟨huv_ne, K.edge ⟨φ.edge.getD j 0, he_lt⟩, List.getElem_mem he_lt, hjoins⟩
    obtain ⟨u_G, hu_G, v_G, hv_G, hGadj⟩ := hC_adj ⟨u_K, hu_lt⟩ ⟨v_K, hv_lt⟩ hKadj
    exact ⟨he.1, he.2, u_G, (hB_mem ⟨(H.edge j).1, he.1⟩ u_G).mpr ⟨⟨u_K, hu_lt⟩, hu_K, hu_G⟩,
      v_G, (hB_mem ⟨(H.edge j).2, he.2⟩ v_G).mpr ⟨⟨v_K, hv_lt⟩, hv_K, hv_G⟩, hGadj⟩

/-- Short-jumps branch of `[GSW, Lemma 4.3]`: given `c'` sorted disjoint middle jumps
`R_0, …, R_{c'-1}` over `M` with `0 < a_0`, `a_α + 2 ≤ b_α`, `b_α + 2 ≤ a_{α+1}`, `b_{c'-1} < w - 1`,
where `t ≥ 5`, `(t - 3)(t - 4)/2 ≤ c'`, and `t ≤ 3 * c' + 1`, builds a model of `H'_{c', 2t}` in
`G`, composes it with Lemma 4.2, and deduces control by `M`. -/
private lemma kt_from_short_jumps {G : Graph} {w t c' : ℕ} (ht : 5 ≤ t)
    (hc' : (t - 3) * (t - 4) / 2 ≤ c') (hw_c' : t ≤ 3 * c' + 1) (hc'_pos : 1 ≤ c')
    {M : Mesh w (2 * t)} (hM : M.IsMesh G)
    (a b : Fin c' → Fin w)
    (ha0 : 0 < (a ⟨0, by omega⟩).1)
    (hab : ∀ α : Fin c', (a α).1 + 2 ≤ (b α).1)
    (hsep : ∀ (α : ℕ) (hα : α + 1 < c'), (b ⟨α, by omega⟩).1 + 2 ≤ (a ⟨α + 1, hα⟩).1)
    (hblast : (b ⟨c' - 1, by omega⟩).1 + 1 < w)
    (R : Fin c' → List ℕ)
    (hR_path : ∀ α : Fin c', IsSimplePath G.adj (R α) ∧ ∀ v ∈ R α, v < G.n)
    (hR_inner : ∀ α : Fin c', ∀ v ∈ pathInner (R α), v ∉ M.verts)
    (hR_disj : ∀ α₁ α₂ : Fin c', α₁ ≠ α₂ → ∀ v ∈ R α₁, v ∉ R α₂)
    (ma mb : Fin c' → ℕ)
    (hma_lt : ∀ α : Fin c', ma α < (M.vert (a α)).length)
    (hmb_lt : ∀ α : Fin c', mb α < (M.vert (b α)).length)
    (hma_rng : ∀ α : Fin c', M.pHi (a α) ⟨t - 1, by omega⟩ < ma α ∧ ma α < M.pLo (a α) ⟨t, by omega⟩)
    (hmb_rng : ∀ α : Fin c', M.pHi (b α) ⟨t - 1, by omega⟩ < mb α ∧ mb α < M.pLo (b α) ⟨t, by omega⟩)
    (hR_head : ∀ α : Fin c', (R α).head? = some ((M.vert (a α))[ma α]'(hma_lt α)))
    (hR_last : ∀ α : Fin c', (R α).getLast? = some ((M.vert (b α))[mb α]'(hmb_lt α))) :
    ∃ φ : MinorModel, φ.IsModel (completeGraph t) G ∧ IsControlledByMesh G (completeGraph t) M φ := by
  classical
  -- Establish monotonicity and bounds of `a` and `b`.
  have hb_mono : ∀ (i j : Fin c'), i.1 ≤ j.1 → (b i).1 ≤ (b j).1 := by
    intro i j hij
    induction hdiff : j.1 - i.1 generalizing i j with
    | zero => have : i = j := Fin.ext (by omega); rw [this]
    | succ d ih =>
      have h1 : i.1 + 1 < c' := by omega
      have hstep := hsep i.1 h1
      have hi_eta : (⟨i.1, by omega⟩ : Fin c') = i := rfl
      rw [hi_eta] at hstep
      have hab' := hab ⟨i.1 + 1, h1⟩
      have hrec := ih ⟨i.1 + 1, h1⟩ j (by dsimp; omega) (by dsimp; omega); omega
  have ha_lt_w : ∀ α : Fin c', (a α).1 < w := fun α => (a α).2
  have hb_lt_w : ∀ α : Fin c', (b α).1 < w := fun α => (b α).2
  have hb_lt_a : ∀ (α β : Fin c'), α.1 < β.1 → (b α).1 + 2 ≤ (a β).1 := by
    intro α β hlt
    have hstep := hsep α.1 (by omega)
    have hα_eta : (⟨α.1, by omega⟩ : Fin c') = α := rfl
    rw [hα_eta] at hstep
    by_cases heq : α.1 + 1 = β.1
    · have : (⟨α.1 + 1, by omega⟩ : Fin c') = β := Fin.ext heq; rw [← this]; exact hstep
    · have := hb_mono ⟨α.1 + 1, by omega⟩ ⟨β.1 - 1, by omega⟩ (by dsimp; omega)
      have := hab ⟨α.1 + 1, by omega⟩
      have hstep2 := hsep (β.1 - 1) (by omega)
      have hβ : (⟨β.1 - 1 + 1, by omega⟩ : Fin c') = β := Fin.ext (by dsimp; omega)
      rw [hβ] at hstep2
      omega
  have ha_inj : Function.Injective (fun α : Fin c' => (a α).1) := fun α β h => by
    dsimp only at h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
    · have := hb_lt_a α β hlt; have := hab α; omega
    · have := hb_lt_a β α hgt; have := hab β; omega
  have hb_inj : Function.Injective (fun α : Fin c' => (b α).1) := fun α β h => by
    dsimp only at h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
    · have := hb_lt_a α β hlt; have := hab β; omega
    · have := hb_lt_a β α hgt; have := hab α; omega
  have ha_ne_b : ∀ α β : Fin c', (a α).1 ≠ (b β).1 := fun α β h => by
    by_cases hlt : α.1 < β.1
    · have := hb_lt_a α β hlt; have := hab α; have := hab β; omega
    · by_cases heq : α.1 = β.1
      · have : α = β := Fin.ext heq; subst this; have := hab α; omega
      · have := hb_lt_a β α (by omega); omega
  -- Helper: column bounds `colLo y x`, `colHi y x` partitioning `[0, w - 1]` for each row `y < 2*t`.
  let colLo : ℕ → ℕ → ℕ := fun y x =>
    let α := x / 3
    let rem := x % 3
    if rem = 0 then
      if h0 : α = 0 then 0
      else if hlt : α - 1 < c' then (b ⟨α - 1, hlt⟩).1 + 1 else 0
    else if hα : α < c' then
      if rem = 1 then (a ⟨α, hα⟩).1
      else if y < t then (a ⟨α, hα⟩).1 + 1 else (b ⟨α, hα⟩).1
    else 0
  let colHi : ℕ → ℕ → ℕ := fun y x =>
    let α := x / 3
    let rem := x % 3
    if rem = 0 then
      if hlt : α < c' then (a ⟨α, hlt⟩).1 - 1 else w - 1
    else if hα : α < c' then
      if rem = 1 then (if y < t then (a ⟨α, hα⟩).1 else (b ⟨α, hα⟩).1 - 1)
      else (b ⟨α, hα⟩).1
    else 0
  have hcol_valid : ∀ (y x : ℕ), x < 3 * c' + 1 → colLo y x ≤ colHi y x ∧ colHi y x < w := by
    intro y x hx
    dsimp only [colLo, colHi]
    by_cases hr0 : x % 3 = 0
    · simp only [hr0, ↓reduceIte]
      by_cases h0 : x / 3 = 0
      · have hlt : x / 3 < c' := by omega
        have hlt0 : 0 < c' := by omega
        simp only [h0, hlt0, ↓reduceDIte]
        have := ha_lt_w ⟨0, hlt0⟩; have := ha0; omega
      · have hm1 : x / 3 - 1 < c' := by omega
        simp only [h0, hm1, ↓reduceDIte]
        by_cases hlt : x / 3 < c'
        · simp only [hlt, ↓reduceDIte]
          have hstep := hsep (x / 3 - 1) (by omega)
          have hfin : (⟨x / 3 - 1 + 1, by omega⟩ : Fin c') = ⟨x / 3, hlt⟩ := Fin.ext (by dsimp; omega)
          rw [hfin] at hstep
          have := ha_lt_w ⟨x / 3, hlt⟩; omega
        · simp only [hlt, ↓reduceDIte]
          have hfin : (⟨x / 3 - 1, hm1⟩ : Fin c') = ⟨c' - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]; omega
    · have hα : x / 3 < c' := by omega
      simp only [hr0, hα, ↓reduceIte, ↓reduceDIte]
      have := hab ⟨x / 3, hα⟩; have := ha_lt_w ⟨x / 3, hα⟩; have := hb_lt_w ⟨x / 3, hα⟩
      split_ifs <;> omega
  have hcol_adj : ∀ (y x : ℕ), x + 1 < 3 * c' + 1 → colHi y x + 1 = colLo y (x + 1) := by
    intro y x hx
    dsimp only [colLo, colHi]
    have hrem : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hrem with hr0 | hr1 | hr2
    · have hα : x / 3 < c' := by omega
      have hdiv : (x + 1) / 3 = x / 3 := by omega
      have hmod : (x + 1) % 3 = 1 := by omega
      have h10 : ¬ ((x + 1) % 3 = 0) := by omega
      simp only [hr0, hα, h10, ↓reduceIte, ↓reduceDIte]
      simp only [hdiv, hmod, hα, ↓reduceIte, ↓reduceDIte]
      have ha_pos : 0 < (a ⟨x / 3, hα⟩).1 := by
        by_cases h0 : x / 3 = 0
        · have : (⟨x / 3, hα⟩ : Fin c') = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this]; exact ha0
        · have := hb_lt_a ⟨0, by omega⟩ ⟨x / 3, hα⟩ (by dsimp; omega); omega
      omega
    · have hα : x / 3 < c' := by omega
      have hdiv : (x + 1) / 3 = x / 3 := by omega
      have hmod : (x + 1) % 3 = 2 := by omega
      have h10 : ¬ (x % 3 = 0) := by omega
      have h20 : ¬ ((x + 1) % 3 = 0) := by omega
      have h21 : ¬ ((x + 1) % 3 = 1) := by omega
      simp only [h10, h20, h21, ↓reduceIte]
      simp only [hr1, hα, hdiv, ↓reduceIte, ↓reduceDIte]
      have := hab ⟨x / 3, hα⟩
      split_ifs <;> omega
    · have hα : x / 3 < c' := by omega
      have hdiv : (x + 1) / 3 = x / 3 + 1 := by omega
      have hmod : (x + 1) % 3 = 0 := by omega
      have h20 : ¬ (x % 3 = 0) := by omega
      have h21 : ¬ (x % 3 = 1) := by omega
      have hne0 : ¬ (x / 3 + 1 = 0) := by omega
      have hsub : x / 3 + 1 - 1 = x / 3 := by omega
      simp only [h20, h21, hα, hmod, ↓reduceIte, ↓reduceDIte]
      simp only [hdiv, hne0, hsub, hα, ↓reduceDIte]
  have hcol_lo_strict : ∀ (y x₁ x₂ : ℕ), x₁ < x₂ → x₂ < 3 * c' + 1 →
      colHi y x₁ < colLo y x₂ := by
    intro y x₁ x₂ hlt hx₂
    induction hdiff : x₂ - x₁ generalizing x₁ x₂ with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · have hx2 : x₂ = x₁ + 1 := by omega
        subst hx2; have := hcol_adj y x₁ hx₂; omega
      · have h1 := hcol_adj y x₁ (by omega)
        have h2 := hcol_valid y (x₁ + 1) (by omega)
        have h3 := ih (x₁ + 1) x₂ (by omega) hx₂ (by omega)
        omega
  -- Vertical slicing of each `M.vert i` across the `2 * t` rows `y : Fin (2 * t)`.
  let vLo : Fin w → Fin (2 * t) → ℕ := fun i y =>
    if y.1 = t then
      if ha : ∃ α : Fin c', (a α).1 = i.1 then ma (Classical.choose ha) + 1
      else if hb : ∃ α : Fin c', (b α).1 = i.1 then mb (Classical.choose hb) + 1
      else M.pLo i y
    else M.pLo i y
  let vHi : Fin w → Fin (2 * t) → ℕ := fun i y =>
    if hy : y.1 + 1 < 2 * t then
      if y.1 = t - 1 then
        if ha : ∃ α : Fin c', (a α).1 = i.1 then ma (Classical.choose ha)
        else if hb : ∃ α : Fin c', (b α).1 = i.1 then mb (Classical.choose hb) - 1
        else M.pLo i ⟨y.1 + 1, hy⟩ - 1
      else M.pLo i ⟨y.1 + 1, hy⟩ - 1
    else (M.vert i).length - 1
  have hv_bounds : ∀ (i : Fin w) (y : Fin (2 * t)),
      vLo i y ≤ M.pLo i y ∧ M.pHi i y ≤ vHi i y ∧ vHi i y < (M.vert i).length := by
    intro i y
    have hB := hM.2.2.2.2.1 i y
    have hlo : vLo i y ≤ M.pLo i y := by
      dsimp only [vLo]
      split_ifs with hyt ha hb
      · have hi_eq : a (Classical.choose ha) = i := Fin.ext (Classical.choose_spec ha)
        have hy_eq : y = ⟨t, by omega⟩ := Fin.ext hyt
        have hr := (hma_rng (Classical.choose ha)).2
        rw [hi_eq] at hr; rw [hy_eq]; omega
      · have hi_eq : b (Classical.choose hb) = i := Fin.ext (Classical.choose_spec hb)
        have hy_eq : y = ⟨t, by omega⟩ := Fin.ext hyt
        have hr := (hmb_rng (Classical.choose hb)).2
        rw [hi_eq] at hr; rw [hy_eq]; omega
      · exact le_rfl
      · exact le_rfl
    have hhi : M.pHi i y ≤ vHi i y ∧ vHi i y < (M.vert i).length := by
      dsimp only [vHi]
      split_ifs with hy hyt ha hb
      · have hi_eq : a (Classical.choose ha) = i := Fin.ext (Classical.choose_spec ha)
        have hy_eq : y = ⟨t - 1, by omega⟩ := Fin.ext hyt
        have hr := hma_rng (Classical.choose ha)
        have hlt := hma_lt (Classical.choose ha)
        rw [hi_eq] at hr hlt; rw [hy_eq]; omega
      · have hi_eq : b (Classical.choose hb) = i := Fin.ext (Classical.choose_spec hb)
        have hy_eq : y = ⟨t - 1, by omega⟩ := Fin.ext hyt
        have hr := hmb_rng (Classical.choose hb)
        have hlt := hmb_lt (Classical.choose hb)
        rw [hi_eq] at hr hlt; rw [hy_eq]; omega
      · have hord := hM.2.2.2.2.2.1 i y ⟨y.1 + 1, hy⟩ (by show y.1 < y.1 + 1; omega)
        have hB' := hM.2.2.2.2.1 i ⟨y.1 + 1, hy⟩; omega
      · have hord := hM.2.2.2.2.2.1 i y ⟨y.1 + 1, hy⟩ (by show y.1 < y.1 + 1; omega)
        have hB' := hM.2.2.2.2.1 i ⟨y.1 + 1, hy⟩; omega
      · omega
    exact ⟨hlo, hhi.1, hhi.2⟩
  have hv_step : ∀ (i : Fin w) (y : Fin (2 * t)) (hy : y.1 + 1 < 2 * t),
      (y.1 = t - 1 → ¬ ∃ α : Fin c', (b α).1 = i.1) →
      vHi i y + 1 = vLo i ⟨y.1 + 1, hy⟩ := by
    intro i y hy hnob
    dsimp only [vLo, vHi]
    by_cases hyt : y.1 = t - 1
    · have hyt' : y.1 + 1 = t := by omega
      simp only [hy, ↓reduceDIte]
      simp only [hyt', ↓reduceIte]
      simp only [hyt, ↓reduceIte]
      by_cases ha : ∃ α : Fin c', (a α).1 = i.1
      · simp only [ha, ↓reduceDIte]
      · have hb : ¬ ∃ α : Fin c', (b α).1 = i.1 := hnob hyt
        simp only [ha, hb, ↓reduceDIte]
        have hord := hM.2.2.2.2.2.1 i y ⟨y.1 + 1, hy⟩ (by show y.1 < y.1 + 1; omega)
        have hfin : (⟨y.1 + 1, hy⟩ : Fin (2 * t)) = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at hord
        omega
    · have hyt' : ¬ (y.1 + 1 = t) := by omega
      simp only [hy, ↓reduceDIte]
      simp only [hyt', ↓reduceIte]
      simp only [hyt, ↓reduceIte]
      have hord := hM.2.2.2.2.2.1 i y ⟨y.1 + 1, hy⟩ (by show y.1 < y.1 + 1; omega)
      omega
  have hv_disj : ∀ (i : Fin w) (y₁ y₂ : Fin (2 * t)), y₁.1 < y₂.1 → vHi i y₁ < vLo i y₂ := by
    intro i y₁ y₂ hlt
    have hstep1 : ∀ (y : Fin (2 * t)) (hy : y.1 + 1 < 2 * t), vHi i y < vLo i ⟨y.1 + 1, hy⟩ := by
      intro y hy
      by_cases hcond : y.1 = t - 1 ∧ ∃ α : Fin c', (b α).1 = i.1
      · rcases hcond with ⟨hyt, hb⟩
        have hyt' : y.1 + 1 = t := by omega
        have hna : ¬ ∃ α : Fin c', (a α).1 = i.1 := by
          rintro ⟨α, hα⟩; rcases hb with ⟨β, hβ⟩; exact ha_ne_b α β (hα.trans hβ.symm)
        dsimp only [vLo, vHi]
        simp only [hy, ↓reduceDIte]
        simp only [hyt', ↓reduceIte]
        simp only [hyt, hna, hb, ↓reduceDIte, ↓reduceIte]
        omega
      · have := hv_step i y hy (fun h => fun hb => hcond ⟨h, hb⟩); omega
    induction hdiff : y₂.1 - y₁.1 generalizing y₁ y₂ with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · have hfin : (⟨y₁.1 + 1, by omega⟩ : Fin (2 * t)) = y₂ := Fin.ext (by dsimp; omega)
        rw [← hfin]; exact hstep1 y₁ (by omega)
      · have h1 := hstep1 y₁ (by omega)
        have hb := hv_bounds i ⟨y₁.1 + 1, by omega⟩
        have hBp := hM.2.2.2.2.1 i ⟨y₁.1 + 1, by omega⟩
        have h2 := ih ⟨y₁.1 + 1, by omega⟩ y₂ (by dsimp; omega) (by dsimp; omega)
        omega
  -- Horizontal slicing of each `M.horiz y` across columns `i : Fin w`.
  let hHi : Fin w → Fin (2 * t) → ℕ := fun i y =>
    if hi : i.1 + 1 < w then M.qLo ⟨i.1 + 1, hi⟩ y - 1 else M.qHi i y
  have hh_bounds : ∀ (i : Fin w) (y : Fin (2 * t)),
      M.qLo i y ≤ M.qHi i y ∧ M.qHi i y ≤ hHi i y ∧ hHi i y < (M.horiz y).length := by
    intro i y
    have hB := hM.2.2.2.2.1 i y
    dsimp only [hHi]
    split_ifs with hi
    · have hord := hM.2.2.2.2.2.2.1 y i ⟨i.1 + 1, hi⟩ (by show i.1 < i.1 + 1; omega)
      have hB' := hM.2.2.2.2.1 ⟨i.1 + 1, hi⟩ y; omega
    · exact ⟨hB.2.2.1, le_rfl, hB.2.2.2⟩
  -- Atomic grid cell `η₀ y i` in `M`: horizontal slice + vertical slice!
  let η₀ : Fin (2 * t) → Fin w → List ℕ := fun y i =>
    listSlice (M.horiz y) (M.qLo i y) (hHi i y) ++ listSlice (M.vert i) (vLo i y) (vHi i y)
  have hη₀_lt : ∀ (y : Fin (2 * t)) (i : Fin w), ∀ v ∈ η₀ y i, v < G.n := by
    intro y i v hv
    rw [List.mem_append] at hv
    rcases hv with h | h
    · exact (hM.2.1 y).2 v (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact (hM.1 i).2 v (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hη₀_conn : ∀ (y : Fin (2 * t)) (i : Fin w), G.IsConnectedSet {v | v ∈ η₀ y i} := by
    intro y i
    have hhb := hh_bounds i y
    have hvb := hv_bounds i y
    have hBp := hM.2.2.2.2.1 i y
    have hcH := isConnectedSet_of_simplePath (isSimplePath_listSlice (hM.2.1 y).1 (show M.qLo i y ≤ hHi i y by omega) hhb.2.2)
    have hcV := isConnectedSet_of_simplePath (isSimplePath_listSlice (hM.1 i).1 (show vLo i y ≤ vHi i y by omega) hvb.2.2)
    have hv_in_H : (M.horiz y)[M.qLo i y]'(by omega) ∈ listSlice (M.horiz y) (M.qLo i y) (hHi i y) :=
      (mem_listSlice_iff (show M.qLo i y ≤ hHi i y by omega) hhb.2.2).mpr ⟨M.qLo i y, by omega, le_rfl, by omega, rfl⟩
    have hv_in_Vi : (M.horiz y)[M.qLo i y]'(by omega) ∈ M.vert i :=
      (hM.2.2.2.2.2.2.2.2.2.2 i y (M.qLo i y) (by omega)).mpr ⟨le_rfl, hhb.1⟩
    rcases List.mem_iff_getElem.mp hv_in_Vi with ⟨k, hk, heqk⟩
    have hk_rng := (hM.2.2.2.2.2.2.2.2.2.1 i y k hk).mp (heqk.symm ▸ List.getElem_mem (by omega))
    have hv_in_V : (M.horiz y)[M.qLo i y]'(by omega) ∈ listSlice (M.vert i) (vLo i y) (vHi i y) :=
      (mem_listSlice_iff (show vLo i y ≤ vHi i y by omega) hvb.2.2).mpr ⟨k, hk, by omega, by omega, heqk⟩
    exact isConnectedSet_append_of_inter hcH hcV hv_in_H hv_in_V
  have hη₀_disj : ∀ (y₁ y₂ : Fin (2 * t)) (i₁ i₂ : Fin w), (y₁ ≠ y₂ ∨ i₁ ≠ i₂) →
      ∀ v ∈ η₀ y₁ i₁, v ∉ η₀ y₂ i₂ := by
    intro y₁ y₂ i₁ i₂ hne v hv₁ hv₂
    have hhb₁ := hh_bounds i₁ y₁; have hhb₂ := hh_bounds i₂ y₂
    have hvb₁ := hv_bounds i₁ y₁; have hvb₂ := hv_bounds i₂ y₂
    have hBp₁ := hM.2.2.2.2.1 i₁ y₁; have hBp₂ := hM.2.2.2.2.1 i₂ y₂
    rw [List.mem_append] at hv₁ hv₂
    rcases hv₁ with hH₁ | hV₁ <;> rcases hv₂ with hH₂ | hV₂
    · rw [mem_listSlice_iff (by omega) hhb₁.2.2] at hH₁
      rw [mem_listSlice_iff (by omega) hhb₂.2.2] at hH₂
      rcases hH₁ with ⟨k₁, hk₁, hk₁l, hk₁h, rfl⟩
      rcases hH₂ with ⟨k₂, hk₂, hk₂l, hk₂h, heq⟩
      have hy : y₁ = y₂ := by
        by_contra hny
        exact hM.2.2.2.1 y₁ y₂ hny _ (List.getElem_mem hk₁) (heq.symm ▸ List.getElem_mem hk₂)
      subst hy
      have hi : i₁ ≠ i₂ := hne.resolve_left (fun h => h rfl)
      have hk_eq : k₁ = k₂ := nodup_getElem_inj (hM.2.1 y₁).1.2.1 hk₁ hk₂ heq.symm
      subst hk_eq
      rcases Nat.lt_or_gt_of_ne (fun h => hi (Fin.ext h)) with hlt | hgt
      · have hi1 : i₁.1 + 1 < w := by omega
        have hhi_eq : hHi i₁ y₁ = M.qLo ⟨i₁.1 + 1, hi1⟩ y₁ - 1 := by dsimp only [hHi]; simp only [hi1, ↓reduceDIte]
        have hord1 := hM.2.2.2.2.2.2.1 y₁ i₁ ⟨i₁.1 + 1, hi1⟩ (by show i₁.1 < i₁.1 + 1; omega)
        have hle : M.qLo ⟨i₁.1 + 1, hi1⟩ y₁ ≤ M.qLo i₂ y₁ := by
          by_cases he : i₁.1 + 1 = i₂.1
          · have : (⟨i₁.1 + 1, hi1⟩ : Fin w) = i₂ := Fin.ext he; rw [this]
          · have := hM.2.2.2.2.2.2.1 y₁ ⟨i₁.1 + 1, hi1⟩ i₂ (by show i₁.1 + 1 < i₂.1; omega)
            have := hM.2.2.2.2.1 ⟨i₁.1 + 1, hi1⟩ y₁; omega
        omega
      · have hi2 : i₂.1 + 1 < w := by omega
        have hhi_eq : hHi i₂ y₁ = M.qLo ⟨i₂.1 + 1, hi2⟩ y₁ - 1 := by dsimp only [hHi]; simp only [hi2, ↓reduceDIte]
        have hord2 := hM.2.2.2.2.2.2.1 y₁ i₂ ⟨i₂.1 + 1, hi2⟩ (by show i₂.1 < i₂.1 + 1; omega)
        have hle : M.qLo ⟨i₂.1 + 1, hi2⟩ y₁ ≤ M.qLo i₁ y₁ := by
          by_cases he : i₂.1 + 1 = i₁.1
          · have : (⟨i₂.1 + 1, hi2⟩ : Fin w) = i₁ := Fin.ext he; rw [this]
          · have := hM.2.2.2.2.2.2.1 y₁ ⟨i₂.1 + 1, hi2⟩ i₁ (by show i₂.1 + 1 < i₁.1; omega)
            have := hM.2.2.2.2.1 ⟨i₂.1 + 1, hi2⟩ y₁; omega
        omega
    · rw [mem_listSlice_iff (by omega) hhb₁.2.2] at hH₁
      rw [mem_listSlice_iff (by omega) hvb₂.2.2] at hV₂
      rcases hH₁ with ⟨k₁, hk₁, hk₁l, hk₁h, rfl⟩
      rcases hV₂ with ⟨k₂, hk₂, hk₂l, hk₂h, heq⟩
      have hkr₁ := (hM.2.2.2.2.2.2.2.2.2.2 i₂ y₁ k₁ hk₁).mp (heq.symm ▸ List.getElem_mem hk₂)
      have hkr₂ := (hM.2.2.2.2.2.2.2.2.2.1 i₂ y₁ k₂ hk₂).mp (heq ▸ List.getElem_mem hk₁)
      have hi : i₁ = i₂ := by
        by_contra hni
        rcases Nat.lt_or_gt_of_ne (fun h => hni (Fin.ext h)) with hlt | hgt
        · have hi1 : i₁.1 + 1 < w := by omega
          have hhi_eq : hHi i₁ y₁ = M.qLo ⟨i₁.1 + 1, hi1⟩ y₁ - 1 := by dsimp only [hHi]; simp only [hi1, ↓reduceDIte]
          have hord1 := hM.2.2.2.2.2.2.1 y₁ i₁ ⟨i₁.1 + 1, hi1⟩ (by show i₁.1 < i₁.1 + 1; omega)
          have hle : M.qLo ⟨i₁.1 + 1, hi1⟩ y₁ ≤ M.qLo i₂ y₁ := by
            by_cases he : i₁.1 + 1 = i₂.1
            · have : (⟨i₁.1 + 1, hi1⟩ : Fin w) = i₂ := Fin.ext he; rw [this]
            · have := hM.2.2.2.2.2.2.1 y₁ ⟨i₁.1 + 1, hi1⟩ i₂ (by show i₁.1 + 1 < i₂.1; omega)
              have := hM.2.2.2.2.1 ⟨i₁.1 + 1, hi1⟩ y₁; omega
          omega
        · have := hM.2.2.2.2.2.2.1 y₁ i₂ i₁ hgt; omega
      subst hi
      have hy : y₁ ≠ y₂ := hne.resolve_right (fun h => h rfl)
      rcases Nat.lt_or_gt_of_ne (fun h => hy (Fin.ext h)) with hlt | hgt
      · have hd := hv_disj i₁ y₁ y₂ hlt; omega
      · have hd := hv_disj i₁ y₂ y₁ hgt; omega
    · rw [mem_listSlice_iff (by omega) hvb₁.2.2] at hV₁
      rw [mem_listSlice_iff (by omega) hhb₂.2.2] at hH₂
      rcases hV₁ with ⟨k₁, hk₁, hk₁l, hk₁h, rfl⟩
      rcases hH₂ with ⟨k₂, hk₂, hk₂l, hk₂h, heq⟩
      have hkr₁ := (hM.2.2.2.2.2.2.2.2.2.1 i₁ y₂ k₁ hk₁).mp (heq.symm ▸ List.getElem_mem hk₂)
      have hkr₂ := (hM.2.2.2.2.2.2.2.2.2.2 i₁ y₂ k₂ hk₂).mp (heq ▸ List.getElem_mem hk₁)
      have hi : i₁ = i₂ := by
        by_contra hni
        rcases Nat.lt_or_gt_of_ne (fun h => hni (Fin.ext h)) with hlt | hgt
        · have := hM.2.2.2.2.2.2.1 y₂ i₁ i₂ hlt; omega
        · have hi2 : i₂.1 + 1 < w := by omega
          have hhi_eq : hHi i₂ y₂ = M.qLo ⟨i₂.1 + 1, hi2⟩ y₂ - 1 := by dsimp only [hHi]; simp only [hi2, ↓reduceDIte]
          have hord2 := hM.2.2.2.2.2.2.1 y₂ i₂ ⟨i₂.1 + 1, hi2⟩ (by show i₂.1 < i₂.1 + 1; omega)
          have hle : M.qLo ⟨i₂.1 + 1, hi2⟩ y₂ ≤ M.qLo i₁ y₂ := by
            by_cases he : i₂.1 + 1 = i₁.1
            · have : (⟨i₂.1 + 1, hi2⟩ : Fin w) = i₁ := Fin.ext he; rw [this]
            · have := hM.2.2.2.2.2.2.1 y₂ ⟨i₂.1 + 1, hi2⟩ i₁ (by show i₂.1 + 1 < i₁.1; omega)
              have := hM.2.2.2.2.1 ⟨i₂.1 + 1, hi2⟩ y₂; omega
          omega
      subst hi
      have hy : y₁ ≠ y₂ := hne.resolve_right (fun h => h rfl)
      rcases Nat.lt_or_gt_of_ne (fun h => hy (Fin.ext h)) with hlt | hgt
      · have hd := hv_disj i₁ y₁ y₂ hlt; omega
      · have hd := hv_disj i₁ y₂ y₁ hgt; omega
    · rw [mem_listSlice_iff (by omega) hvb₁.2.2] at hV₁
      rw [mem_listSlice_iff (by omega) hvb₂.2.2] at hV₂
      rcases hV₁ with ⟨k₁, hk₁, hk₁l, hk₁h, rfl⟩
      rcases hV₂ with ⟨k₂, hk₂, hk₂l, hk₂h, heq⟩
      have hi : i₁ = i₂ := by
        by_contra hni
        exact hM.2.2.1 i₁ i₂ hni _ (List.getElem_mem hk₁) (heq.symm ▸ List.getElem_mem hk₂)
      subst hi
      have hy : y₁ ≠ y₂ := hne.resolve_right (fun h => h rfl)
      have hk_eq : k₁ = k₂ := nodup_getElem_inj (hM.1 i₁).1.2.1 hk₁ hk₂ heq.symm
      subst hk_eq
      rcases Nat.lt_or_gt_of_ne (fun h => hy (Fin.ext h)) with hlt | hgt
      · have hd := hv_disj i₁ y₁ y₂ hlt; omega
      · have hd := hv_disj i₁ y₂ y₁ hgt; omega
  -- `R α` intersects `η₀ y i` ONLY at its head `(M.vert (a α))[ma α]`, which lies in `η₀ (t - 1) (a α)`.
  have hR_inter_η₀ : ∀ (α : Fin c') (y : Fin (2 * t)) (i : Fin w) (v : ℕ),
      v ∈ R α → v ∈ η₀ y i → y.1 = t - 1 ∧ i.1 = (a α).1 := by
    intro α y i v hvR hvη
    have hvM : v ∈ M.verts := by
      rw [List.mem_append] at hvη
      rcases hvη with h | h
      · exact Or.inr ⟨y, List.mem_of_mem_drop (List.mem_of_mem_take h)⟩
      · exact Or.inl ⟨i, List.mem_of_mem_drop (List.mem_of_mem_take h)⟩
    have hvEnd : v ∈ pathEnds (R α) := by
      by_contra hnot
      exact hR_inner α v (mem_pathInner_of_not_end hvR hnot) hvM
    rcases hvEnd with hhd | htl
    · rw [hR_head α, Option.some.injEq] at hhd
      subst hhd
      have ha_mid : M.IsMiddleVertexOn (by omega) (a α) ((M.vert (a α))[ma α]'(hma_lt α)) :=
        ⟨ma α, hma_lt α, (hma_rng α).1, (hma_rng α).2, rfl⟩
      rw [List.mem_append] at hvη
      rcases hvη with hH | hV
      · exact absurd (List.mem_of_mem_drop (List.mem_of_mem_take hH))
          (isMiddleVertexOn_notMem_horiz hM ha_mid y)
      · have hv_in_Vi : (M.vert (a α))[ma α]'(hma_lt α) ∈ M.vert i :=
          List.mem_of_mem_drop (List.mem_of_mem_take hV)
        have hi_eq : i = a α := by
          by_contra hne
          exact hM.2.2.1 i (a α) hne _ hv_in_Vi (List.getElem_mem (hma_lt α))
        subst hi_eq
        have hvb := hv_bounds (a α) y
        have hBp := hM.2.2.2.2.1 (a α) y
        rw [mem_listSlice_iff (by omega) hvb.2.2] at hV
        rcases hV with ⟨k, hk, hkl, hkh, heqk⟩
        have hk_eq : k = ma α := nodup_getElem_inj (hM.1 (a α)).1.2.1 hk (hma_lt α) heqk
        subst hk_eq
        have hya : y.1 = t - 1 := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hd := hv_disj (a α) y ⟨t - 1, by omega⟩ (by show y.1 < t - 1; omega)
            have hvb' := hv_bounds (a α) ⟨t - 1, by omega⟩
            have hBp' := hM.2.2.2.2.1 (a α) ⟨t - 1, by omega⟩
            have hr := hma_rng α
            omega
          · have hlo_t : vLo (a α) ⟨t, by omega⟩ = ma α + 1 := by
              dsimp only [vLo]
              have hex : ∃ β : Fin c', (a β).1 = (a α).1 := ⟨α, rfl⟩
              simp only [hex, ↓reduceIte, ↓reduceDIte]
              have := ha_inj (Classical.choose_spec hex)
              rw [this]
            by_cases hyt : y.1 = t
            · have : y = ⟨t, by omega⟩ := Fin.ext hyt; rw [this, hlo_t] at hkl; omega
            · have hd := hv_disj (a α) ⟨t, by omega⟩ y (by show t < y.1; omega)
              have hvb' := hv_bounds (a α) ⟨t, by omega⟩
              have hBp' := hM.2.2.2.2.1 (a α) ⟨t, by omega⟩
              omega
        exact ⟨hya, rfl⟩
    · -- `v = mb α`: NOT in ANY `η₀ y i`!
      rw [hR_last α, Option.some.injEq] at htl
      subst htl
      have hb_mid : M.IsMiddleVertexOn (by omega) (b α) ((M.vert (b α))[mb α]'(hmb_lt α)) :=
        ⟨mb α, hmb_lt α, (hmb_rng α).1, (hmb_rng α).2, rfl⟩
      rw [List.mem_append] at hvη
      rcases hvη with hH | hV
      · exact absurd (List.mem_of_mem_drop (List.mem_of_mem_take hH))
          (isMiddleVertexOn_notMem_horiz hM hb_mid y)
      · have hv_in_Vi : (M.vert (b α))[mb α]'(hmb_lt α) ∈ M.vert i :=
          List.mem_of_mem_drop (List.mem_of_mem_take hV)
        have hi_eq : i = b α := by
          by_contra hne
          exact hM.2.2.1 i (b α) hne _ hv_in_Vi (List.getElem_mem (hmb_lt α))
        subst hi_eq
        have hvb := hv_bounds (b α) y
        have hBp := hM.2.2.2.2.1 (b α) y
        rw [mem_listSlice_iff (by omega) hvb.2.2] at hV
        rcases hV with ⟨k, hk, hkl, hkh, heqk⟩
        have hk_eq : k = mb α := nodup_getElem_inj (hM.1 (b α)).1.2.1 hk (hmb_lt α) heqk
        subst hk_eq
        have hna : ¬ ∃ β : Fin c', (a β).1 = (b α).1 := fun ⟨β, hβ⟩ => ha_ne_b β α hβ
        have hex : ∃ β : Fin c', (b β).1 = (b α).1 := ⟨α, rfl⟩
        have hhi_t1 : vHi (b α) ⟨t - 1, by omega⟩ = mb α - 1 := by
          dsimp only [vHi]
          have hlt1 : t - 1 + 1 < 2 * t := by omega
          simp only [hlt1, hna, hex, ↓reduceDIte, ↓reduceIte]
          rw [hb_inj (Classical.choose_spec hex)]
        have hlo_t : vLo (b α) ⟨t, by omega⟩ = mb α + 1 := by
          dsimp only [vLo]
          simp only [hna, hex, ↓reduceDIte, ↓reduceIte]
          rw [hb_inj (Classical.choose_spec hex)]
        by_cases hlt : y.1 < t
        · by_cases heq : y.1 = t - 1
          · have : y = ⟨t - 1, by omega⟩ := Fin.ext heq; rw [this, hhi_t1] at hkh
            have := (hmb_rng α).1; omega
          · have hd := hv_disj (b α) y ⟨t - 1, by omega⟩ (by show y.1 < t - 1; omega)
            have hvb' := hv_bounds (b α) ⟨t - 1, by omega⟩
            have hBp' := hM.2.2.2.2.1 (b α) ⟨t - 1, by omega⟩
            omega
        · by_cases heq : y.1 = t
          · have : y = ⟨t, by omega⟩ := Fin.ext heq; rw [this, hlo_t] at hkl; omega
          · have hd := hv_disj (b α) ⟨t, by omega⟩ y (by show t < y.1; omega)
            have hvb' := hv_bounds (b α) ⟨t, by omega⟩
            have hBp' := hM.2.2.2.2.1 (b α) ⟨t, by omega⟩
            omega
  -- Horizontal adjacency `η₀ y i` ↔ `η₀ y (i + 1)` and vertical adjacency `η₀ y i` ↔ `η₀ (y + 1) i`.
  have hη₀_hadj : ∀ (y : Fin (2 * t)) (i : ℕ) (hi : i + 1 < w),
      ∃ u ∈ η₀ y ⟨i, by omega⟩, ∃ v ∈ η₀ y ⟨i + 1, hi⟩, G.adj.Adj u v := by
    intro y i hi
    have hhb := hh_bounds ⟨i, by omega⟩ y
    have hhb' := hh_bounds ⟨i + 1, hi⟩ y
    have hhi_eq : hHi ⟨i, by omega⟩ y = M.qLo ⟨i + 1, hi⟩ y - 1 := by
      dsimp only [hHi]; simp only [hi, ↓reduceDIte]
    have hord := hM.2.2.2.2.2.2.1 y ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by show i < i + 1; omega)
    have hstep : hHi ⟨i, by omega⟩ y + 1 = M.qLo ⟨i + 1, hi⟩ y := by omega
    refine ⟨(M.horiz y)[hHi ⟨i, by omega⟩ y]'hhb.2.2,
      List.mem_append_left _ ((mem_listSlice_iff (show M.qLo ⟨i, by omega⟩ y ≤ hHi ⟨i, by omega⟩ y by omega) hhb.2.2).mpr ⟨_, hhb.2.2, by omega, le_rfl, rfl⟩),
      (M.horiz y)[M.qLo ⟨i + 1, hi⟩ y]'(by omega),
      List.mem_append_left _ ((mem_listSlice_iff (show M.qLo ⟨i + 1, hi⟩ y ≤ hHi ⟨i + 1, hi⟩ y by omega) hhb'.2.2).mpr ⟨_, by omega, le_rfl, by omega, rfl⟩), ?_⟩
    simpa only [hstep] using (hM.2.1 y).1.2.2 (hHi ⟨i, by omega⟩ y) (by omega)
  have hη₀_vadj : ∀ (y : ℕ) (hy : y + 1 < 2 * t) (i : Fin w),
      (y = t - 1 → ¬ ∃ α : Fin c', (b α).1 = i.1) →
      ∃ u ∈ η₀ ⟨y, by omega⟩ i, ∃ v ∈ η₀ ⟨y + 1, hy⟩ i, G.adj.Adj u v := by
    intro y hy i hnob
    have hvb := hv_bounds i ⟨y, by omega⟩
    have hvb' := hv_bounds i ⟨y + 1, hy⟩
    have hBp := hM.2.2.2.2.1 i ⟨y, by omega⟩
    have hBp' := hM.2.2.2.2.1 i ⟨y + 1, hy⟩
    have hstep : vHi i ⟨y, by omega⟩ + 1 = vLo i ⟨y + 1, hy⟩ := hv_step i ⟨y, by omega⟩ hy hnob
    refine ⟨(M.vert i)[vHi i ⟨y, by omega⟩]'hvb.2.2,
      List.mem_append_right _ ((mem_listSlice_iff (show vLo i ⟨y, by omega⟩ ≤ vHi i ⟨y, by omega⟩ by omega) hvb.2.2).mpr ⟨_, hvb.2.2, by omega, le_rfl, rfl⟩),
      (M.vert i)[vLo i ⟨y + 1, hy⟩]'(by omega),
      List.mem_append_right _ ((mem_listSlice_iff (show vLo i ⟨y + 1, hy⟩ ≤ vHi i ⟨y + 1, hy⟩ by omega) hvb'.2.2).mpr ⟨_, by omega, le_rfl, by omega, rfl⟩), ?_⟩
    simpa only [hstep] using (hM.1 i).1.2.2 (vHi i ⟨y, by omega⟩) (by omega)
  -- Build the branch sets `C : Fin (crossedGrid c' (2 * t)).n → List ℕ` of `H'_{c', 2t}` in `G`!
  let W := 3 * c' + 1
  have hW_pos : 0 < W := by omega
  have hv_div_lt : ∀ v : Fin (crossedGrid c' (2 * t)).n, v.1 / W < 2 * t := fun v => by
    have hv : v.1 < 2 * t * W := v.2
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hv (Nat.mul_comm (2 * t) W))
  let η : Fin (crossedGrid c' (2 * t)).n → List ℕ := fun v =>
    let y := v.1 / W
    let x := v.1 % W
    let lo := colLo y x
    let hi := colHi y x
    let base := (List.range (hi + 1 - lo)).flatMap (fun d =>
      if hlt : y < 2 * t ∧ lo + d < w then η₀ ⟨y, hlt.1⟩ ⟨lo + d, hlt.2⟩ else [])
    if hjump : y = t - 1 ∧ x % 3 = 1 ∧ x / 3 < c' then
      base ++ R ⟨x / 3, hjump.2.2⟩
    else base
  have hη_mem : ∀ (v : Fin (crossedGrid c' (2 * t)).n) (u : ℕ),
      u ∈ η v ↔
        (∃ i : Fin w, colLo (v.1 / W) (v.1 % W) ≤ i.1 ∧ i.1 ≤ colHi (v.1 / W) (v.1 % W) ∧
          u ∈ η₀ ⟨v.1 / W, hv_div_lt v⟩ i) ∨
        (∃ (hα : v.1 % W / 3 < c'), v.1 / W = t - 1 ∧ v.1 % W % 3 = 1 ∧ u ∈ R ⟨v.1 % W / 3, hα⟩) := by
    intro v u
    have hy_lt : v.1 / W < 2 * t := hv_div_lt v
    have hx_lt : v.1 % W < W := Nat.mod_lt _ hW_pos
    have hcv := hcol_valid (v.1 / W) (v.1 % W) hx_lt
    dsimp only [η]
    have hbase : u ∈ (List.range (colHi (v.1 / W) (v.1 % W) + 1 - colLo (v.1 / W) (v.1 % W))).flatMap
        (fun d => if hlt : v.1 / W < 2 * t ∧ colLo (v.1 / W) (v.1 % W) + d < w then
          η₀ ⟨v.1 / W, hlt.1⟩ ⟨colLo (v.1 / W) (v.1 % W) + d, hlt.2⟩ else []) ↔
        ∃ i : Fin w, colLo (v.1 / W) (v.1 % W) ≤ i.1 ∧ i.1 ≤ colHi (v.1 / W) (v.1 % W) ∧
          u ∈ η₀ ⟨v.1 / W, hy_lt⟩ i := by
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨d, hd, hu⟩
        rw [List.mem_range] at hd
        have hlt : v.1 / W < 2 * t ∧ colLo (v.1 / W) (v.1 % W) + d < w := ⟨hy_lt, by omega⟩
        simp only [hlt, and_self, ↓reduceDIte] at hu
        exact ⟨⟨colLo (v.1 / W) (v.1 % W) + d, hlt.2⟩, by dsimp; omega, by dsimp; omega, hu⟩
      · rintro ⟨i, hlo, hhi, hu⟩
        refine ⟨i.1 - colLo (v.1 / W) (v.1 % W), List.mem_range.mpr (by omega), ?_⟩
        have hlt : v.1 / W < 2 * t ∧ colLo (v.1 / W) (v.1 % W) + (i.1 - colLo (v.1 / W) (v.1 % W)) < w :=
          ⟨hy_lt, by omega⟩
        simp only [hlt, and_self, ↓reduceDIte]
        have hfin : (⟨colLo (v.1 / W) (v.1 % W) + (i.1 - colLo (v.1 / W) (v.1 % W)), hlt.2⟩ : Fin w) = i :=
          Fin.ext (by dsimp; omega)
        rwa [hfin]
    split_ifs with hj
    · rw [List.mem_append, hbase]
      exact ⟨fun h => h.elim Or.inl (fun hr => Or.inr ⟨hj.2.2, hj.1, hj.2.1, hr⟩),
        fun h => h.elim Or.inl (fun ⟨_, _, _, hr⟩ => Or.inr hr)⟩
    · rw [hbase]
      exact ⟨Or.inl, fun h => h.elim id (fun ⟨hα, h1, h2, _⟩ => absurd ⟨h1, h2, hα⟩ hj)⟩
  -- Helper: coordinates `(y, x)` to `Fin (crossedGrid c' (2 * t)).n`.
  have hdiv_mod : ∀ (y x : ℕ), y < 2 * t → x < W →
      (crossedGridVertex c' y x) / W = y ∧ (crossedGridVertex c' y x) % W = x := by
    intro y x _ hx
    unfold crossedGridVertex gridVertex
    exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt hx, Nat.add_zero],
      by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]⟩
  -- Verify `η` is a valid model of `crossedGrid c' (2 * t)` in `G`!
  have hη_lt : ∀ v : Fin (crossedGrid c' (2 * t)).n, ∀ u ∈ η v, u < G.n := by
    intro v u hu
    rcases (hη_mem v u).mp hu with ⟨i, _, _, h⟩ | ⟨_, _, _, h⟩
    · exact hη₀_lt _ i u h
    · exact (hR_path _).2 u h
  have hη_conn : ∀ v : Fin (crossedGrid c' (2 * t)).n, G.IsConnectedSet {u | u ∈ η v} := by
    intro v
    have hy_lt : v.1 / W < 2 * t := hv_div_lt v
    have hx_lt : v.1 % W < W := Nat.mod_lt _ hW_pos
    have hcv := hcol_valid (v.1 / W) (v.1 % W) hx_lt
    -- First show `base` is connected by induction on `n = hi + 1 - lo ≥ 1`.
    set y := v.1 / W with hy_def
    set x := v.1 % W with hx_def
    set lo := colLo y x with hlo_def
    set hi := colHi y x with hhi_def
    have hbase_conn : ∀ n : ℕ, 1 ≤ n → lo + n ≤ w →
        G.IsConnectedSet {u | u ∈ (List.range n).flatMap (fun d =>
          if hlt : y < 2 * t ∧ lo + d < w then η₀ ⟨y, hlt.1⟩ ⟨lo + d, hlt.2⟩ else [])} := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _ hle
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hlt_cur : y < 2 * t ∧ lo + n < w := ⟨hy_lt, by omega⟩
        have hcur_eq : (if hlt : y < 2 * t ∧ lo + n < w then η₀ ⟨y, hlt.1⟩ ⟨lo + n, hlt.2⟩ else []) =
            η₀ ⟨y, hy_lt⟩ ⟨lo + n, hlt_cur.2⟩ := by simp only [hlt_cur, and_self, ↓reduceDIte]
        rw [hcur_eq]
        by_cases hn0 : n = 0
        · subst hn0; simpa using hη₀_conn ⟨y, hy_lt⟩ ⟨lo, by omega⟩
        · have ih' := ih (by omega) (by omega)
          have hcur := hη₀_conn ⟨y, hy_lt⟩ ⟨lo + n, by omega⟩
          obtain ⟨u₁, hu₁, u₂, hu₂, hadj⟩ := hη₀_hadj ⟨y, hy_lt⟩ (lo + (n - 1)) (by omega)
          have hu₁_in : u₁ ∈ (List.range n).flatMap (fun d =>
              if hlt : y < 2 * t ∧ lo + d < w then η₀ ⟨y, hlt.1⟩ ⟨lo + d, hlt.2⟩ else []) := by
            rw [List.mem_flatMap]
            refine ⟨n - 1, List.mem_range.mpr (by omega), ?_⟩
            have hlt_p : y < 2 * t ∧ lo + (n - 1) < w := ⟨hy_lt, by omega⟩
            simp only [hlt_p, and_self, ↓reduceDIte]; exact hu₁
          have hfin : (⟨lo + (n - 1) + 1, by omega⟩ : Fin w) = ⟨lo + n, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin] at hu₂
          exact isConnectedSet_append_of_adj ih' hcur hu₁_in hu₂ hadj
    have hbc := hbase_conn (hi + 1 - lo) (by omega) (by omega)
    dsimp only [η]
    split_ifs with hj
    · -- Attach `R ⟨x / 3, hj.2.2⟩` to `base`: they share `(M.vert (a α))[ma α]`!
      let α : Fin c' := ⟨x / 3, hj.2.2⟩
      have hlo_eq : lo = (a α).1 := by
        rw [hlo_def]; dsimp only [colLo]
        have h10 : ¬ (x % 3 = 0) := by omega
        have h1 : x % 3 = 1 := hj.2.1
        have hα : x / 3 < c' := hj.2.2
        simp only [h10, ↓reduceIte]
        simp only [h1, hα, ↓reduceIte, ↓reduceDIte]
        rfl
      have hhead_mem_R : (M.vert (a α))[ma α]'(hma_lt α) ∈ R α := by
        have hne := (hR_path α).1.1
        have hh := List.head?_eq_some_head hne
        rw [hR_head α, Option.some.injEq] at hh
        exact hh ▸ List.head_mem hne
      have hhead_mem_base : (M.vert (a α))[ma α]'(hma_lt α) ∈
          (List.range (hi + 1 - lo)).flatMap (fun d =>
            if hlt : y < 2 * t ∧ lo + d < w then η₀ ⟨y, hlt.1⟩ ⟨lo + d, hlt.2⟩ else []) := by
        rw [List.mem_flatMap]
        refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
        have hlt0 : y < 2 * t ∧ lo + 0 < w := ⟨hy_lt, by omega⟩
        simp only [hlt0, and_self, ↓reduceDIte]
        have hfin_i : (⟨lo + 0, hlt0.2⟩ : Fin w) = a α := Fin.ext (by dsimp; omega)
        have hfin_y : (⟨y, hy_lt⟩ : Fin (2 * t)) = ⟨t - 1, by omega⟩ := Fin.ext hj.1
        rw [hfin_i, hfin_y]
        apply List.mem_append_right
        have hvb := hv_bounds (a α) ⟨t - 1, by omega⟩
        have hBp := hM.2.2.2.2.1 (a α) ⟨t - 1, by omega⟩
        have hvhi_eq : vHi (a α) ⟨t - 1, by omega⟩ = ma α := by
          dsimp only [vHi]
          have hlt1 : t - 1 + 1 < 2 * t := by omega
          have hex : ∃ β : Fin c', (a β).1 = (a α).1 := ⟨α, rfl⟩
          simp only [hlt1, hex, ↓reduceDIte, ↓reduceIte]
          rw [ha_inj (Classical.choose_spec hex)]
        rw [mem_listSlice_iff (show vLo (a α) ⟨t - 1, by omega⟩ ≤ vHi (a α) ⟨t - 1, by omega⟩ by omega) hvb.2.2]
        exact ⟨ma α, hma_lt α, by have := (hma_rng α).1; omega, by omega, rfl⟩
      exact isConnectedSet_append_of_inter hbc (isConnectedSet_of_simplePath (hR_path α).1)
        hhead_mem_base hhead_mem_R
    · exact hbc
  have hη_disj : ∀ v₁ v₂ : Fin (crossedGrid c' (2 * t)).n, v₁ ≠ v₂ →
      Disjoint {u | u ∈ η v₁} {u | u ∈ η v₂} := by
    intro v₁ v₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    have hy₁ : v₁.1 / W < 2 * t := hv_div_lt v₁
    have hx₁ : v₁.1 % W < W := Nat.mod_lt _ hW_pos
    have hy₂ : v₂.1 / W < 2 * t := hv_div_lt v₂
    have hx₂ : v₂.1 % W < W := Nat.mod_lt _ hW_pos
    have hdivmod : ∀ a b : ℕ, a / W = b / W → a % W = b % W → a = b := fun a b h1 h2 => by
      have hda := Nat.div_add_mod a W; have hdb := Nat.div_add_mod b W; rw [h1, h2] at hda; omega
    rcases (hη_mem v₁ u).mp hu₁ with ⟨i₁, hlo₁, hhi₁, hη₁⟩ | ⟨hα₁, hy₁_eq, hx₁_m, hR₁⟩ <;>
    rcases (hη_mem v₂ u).mp hu₂ with ⟨i₂, hlo₂, hhi₂, hη₂⟩ | ⟨hα₂, hy₂_eq, hx₂_m, hR₂⟩
    · have heq : (⟨v₁.1 / W, hy₁⟩ : Fin (2 * t)) = ⟨v₂.1 / W, hy₂⟩ ∧ i₁ = i₂ := by
        by_contra h
        exact hη₀_disj _ _ i₁ i₂ (by tauto) u hη₁ hη₂
      have hy_eq : v₁.1 / W = v₂.1 / W := congrArg Fin.val heq.1
      have hi_eq : i₁ = i₂ := heq.2
      subst hi_eq
      have hx_eq : v₁.1 % W = v₂.1 % W := by
        by_contra hnx
        rcases Nat.lt_or_gt_of_ne hnx with hlt | hgt
        · have h1 := hcol_lo_strict (v₁.1 / W) (v₁.1 % W) (v₂.1 % W) hlt hx₂
          rw [hy_eq] at h1 hhi₁; omega
        · have h1 := hcol_lo_strict (v₂.1 / W) (v₂.1 % W) (v₁.1 % W) hgt hx₁
          rw [← hy_eq] at h1 hhi₂; omega
      exact hne (Fin.ext (hdivmod v₁.1 v₂.1 hy_eq hx_eq))
    · obtain ⟨hy_eq, hi_eq⟩ := hR_inter_η₀ ⟨v₂.1 % W / 3, hα₂⟩ ⟨v₁.1 / W, hy₁⟩ i₁ u hR₂ hη₁
      dsimp only at hy_eq
      have hy_same : v₁.1 / W = v₂.1 / W := by omega
      have hx_eq : v₁.1 % W = v₂.1 % W := by
        have hlo_a : colLo (v₂.1 / W) (v₂.1 % W) = (a ⟨v₂.1 % W / 3, hα₂⟩).1 := by
          dsimp only [colLo]; have h0 : ¬ (v₂.1 % W % 3 = 0) := by omega
          simp only [h0, ↓reduceIte]; simp only [hx₂_m, hα₂, ↓reduceIte, ↓reduceDIte]
        have hhi_a : colHi (v₂.1 / W) (v₂.1 % W) = (a ⟨v₂.1 % W / 3, hα₂⟩).1 := by
          dsimp only [colHi]; have h0 : ¬ (v₂.1 % W % 3 = 0) := by omega
          have hlt : v₂.1 / W < t := by omega
          simp only [h0, ↓reduceIte]; simp only [hx₂_m, hα₂, hlt, ↓reduceIte, ↓reduceDIte]
        by_contra hnx
        rcases Nat.lt_or_gt_of_ne hnx with hlt | hgt
        · have h1 := hcol_lo_strict (v₁.1 / W) (v₁.1 % W) (v₂.1 % W) hlt hx₂
          rw [hy_same, hlo_a] at h1; rw [hy_same] at hhi₁; omega
        · have h1 := hcol_lo_strict (v₁.1 / W) (v₂.1 % W) (v₁.1 % W) hgt hx₁
          rw [hy_same, hhi_a] at h1; rw [hy_same] at hlo₁; omega
      exact hne (Fin.ext (hdivmod v₁.1 v₂.1 hy_same hx_eq))
    · obtain ⟨hy_eq, hi_eq⟩ := hR_inter_η₀ ⟨v₁.1 % W / 3, hα₁⟩ ⟨v₂.1 / W, hy₂⟩ i₂ u hR₁ hη₂
      dsimp only at hy_eq
      have hy_same : v₁.1 / W = v₂.1 / W := by omega
      have hx_eq : v₁.1 % W = v₂.1 % W := by
        have hlo_a : colLo (v₁.1 / W) (v₁.1 % W) = (a ⟨v₁.1 % W / 3, hα₁⟩).1 := by
          dsimp only [colLo]; have h0 : ¬ (v₁.1 % W % 3 = 0) := by omega
          simp only [h0, ↓reduceIte]; simp only [hx₁_m, hα₁, ↓reduceIte, ↓reduceDIte]
        have hhi_a : colHi (v₁.1 / W) (v₁.1 % W) = (a ⟨v₁.1 % W / 3, hα₁⟩).1 := by
          dsimp only [colHi]; have h0 : ¬ (v₁.1 % W % 3 = 0) := by omega
          have hlt : v₁.1 / W < t := by omega
          simp only [h0, ↓reduceIte]; simp only [hx₁_m, hα₁, hlt, ↓reduceIte, ↓reduceDIte]
        by_contra hnx
        rcases Nat.lt_or_gt_of_ne hnx with hlt | hgt
        · have h1 := hcol_lo_strict (v₁.1 / W) (v₁.1 % W) (v₂.1 % W) hlt hx₂
          rw [← hy_same] at hlo₂; rw [hhi_a] at h1; omega
        · have h1 := hcol_lo_strict (v₁.1 / W) (v₂.1 % W) (v₁.1 % W) hgt hx₁
          rw [← hy_same] at hhi₂; rw [hlo_a] at h1; omega
      exact hne (Fin.ext (hdivmod v₁.1 v₂.1 hy_same hx_eq))
    · have hα_eq : (⟨v₁.1 % W / 3, hα₁⟩ : Fin c') = ⟨v₂.1 % W / 3, hα₂⟩ := by
        by_contra hne_α; exact hR_disj _ _ hne_α u hR₁ hR₂
      have hdiv_eq : v₁.1 % W / 3 = v₂.1 % W / 3 := congrArg Fin.val hα_eq
      exact hne (Fin.ext (hdivmod v₁.1 v₂.1 (by omega) (by omega)))
  have hη_adj : ∀ v₁ v₂ : Fin (crossedGrid c' (2 * t)).n,
      (crossedGrid c' (2 * t)).adj.Adj v₁.1 v₂.1 →
      ∃ u₁ ∈ η v₁, ∃ u₂ ∈ η v₂, G.adj.Adj u₁ u₂ := by
    -- Helper handling directed edge `(y₁, x₁) → (y₂, x₂)` (symmetric via `Or.inl`/`Or.inr`).
    have hdir : ∀ (y₁ x₁ y₂ x₂ : ℕ) (hy₁ : y₁ < 2 * t) (hx₁ : x₁ < W) (hy₂ : y₂ < 2 * t) (hx₂ : x₂ < W)
        (v₁ v₂ : Fin (crossedGrid c' (2 * t)).n),
        v₁.1 = crossedGridVertex c' y₁ x₁ → v₂.1 = crossedGridVertex c' y₂ x₂ →
        ((y₁ = y₂ ∧ x₂ = x₁ + 1) ∨
         (x₁ = x₂ ∧ y₂ = y₁ + 1 ∧ y₂ ≠ t) ∨
         (y₁ = t - 1 ∧ y₂ = t ∧ x₁ = x₂ ∧ x₁ % 3 = 0) ∨
         (y₁ = t - 1 ∧ y₂ = t ∧ ∃ k < c', x₁ = 3 * k + 1 ∧ x₂ = 3 * k + 2) ∨
         (y₁ = t - 1 ∧ y₂ = t ∧ ∃ k < c', x₁ = 3 * k + 2 ∧ x₂ = 3 * k + 1)) →
        ∃ u₁ ∈ η v₁, ∃ u₂ ∈ η v₂, G.adj.Adj u₁ u₂ := by
      intro y₁ x₁ y₂ x₂ hy₁ hx₁ hy₂ hx₂ v₁ v₂ hv₁ hv₂ hcase
      have hdm₁ := hdiv_mod y₁ x₁ hy₁ hx₁; rw [← hv₁] at hdm₁
      have hdm₂ := hdiv_mod y₂ x₂ hy₂ hx₂; rw [← hv₂] at hdm₂
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hne_t⟩ | ⟨hy₁_eq, hy₂_eq, rfl, hm0⟩ |
        ⟨hy₁_eq, hy₂_eq, k, hk, hx₁_eq, hx₂_eq⟩ | ⟨hy₁_eq, hy₂_eq, k, hk, hx₁_eq, hx₂_eq⟩
      · -- Horizontal edge `(y₁, x₁) ↔ (y₁, x₁ + 1)`: use `colHi y₁ x₁ + 1 = colLo y₁ (x₁ + 1)`!
        have hcv₁ := hcol_valid y₁ x₁ hx₁
        have hcv₂ := hcol_valid y₁ (x₁ + 1) hx₂
        have hadj_c := hcol_adj y₁ x₁ hx₂
        obtain ⟨u₁, hu₁, u₂, hu₂, hGadj⟩ := hη₀_hadj ⟨y₁, hy₁⟩ (colHi y₁ x₁) (by omega)
        refine ⟨u₁, (hη_mem v₁ u₁).mpr (Or.inl ⟨⟨colHi y₁ x₁, hcv₁.2⟩, by dsimp; rw [hdm₁.1, hdm₁.2]; exact hcv₁.1,
          by dsimp; rw [hdm₁.1, hdm₁.2], by simpa only [Fin.ext_iff, hdm₁.1] using hu₁⟩),
          u₂, (hη_mem v₂ u₂).mpr (Or.inl ⟨⟨colHi y₁ x₁ + 1, by omega⟩, by dsimp; rw [hdm₂.1, hdm₂.2]; omega,
          by dsimp; rw [hdm₂.1, hdm₂.2]; omega, by simpa only [Fin.ext_iff, hdm₂.1] using hu₂⟩), hGadj⟩
      · -- Vertical non-seam edge `(y₁, x₁) ↔ (y₁ + 1, x₁)`: `colLo y₁ x₁ = colLo (y₁ + 1) x₁`!
        have hcv₁ := hcol_valid y₁ x₁ hx₁
        have hcv₂ := hcol_valid (y₁ + 1) x₁ hx₂
        have hsame : colLo y₁ x₁ = colLo (y₁ + 1) x₁ := by
          dsimp only [colLo]
          have hiff : y₁ < t ↔ y₁ + 1 < t := by omega
          simp only [hiff]
        obtain ⟨u₁, hu₁, u₂, hu₂, hGadj⟩ := hη₀_vadj y₁ hy₂ ⟨colLo y₁ x₁, by omega⟩ (fun h => by omega)
        refine ⟨u₁, (hη_mem v₁ u₁).mpr (Or.inl ⟨⟨colLo y₁ x₁, by omega⟩, by dsimp; rw [hdm₁.1, hdm₁.2],
          by dsimp; rw [hdm₁.1, hdm₁.2]; exact hcv₁.1, by simpa only [Fin.ext_iff, hdm₁.1] using hu₁⟩),
          u₂, (hη_mem v₂ u₂).mpr (Or.inl ⟨⟨colLo y₁ x₁, by omega⟩, by dsimp; rw [hdm₂.1, hdm₂.2]; omega,
          by dsimp; rw [hdm₂.1, hdm₂.2]; omega, by simpa only [Fin.ext_iff, hdm₂.1] using hu₂⟩), hGadj⟩
      · -- Seam bridge `(t - 1, 3k) ↔ (t, 3k)`: `colLo (t - 1) x₁ = colLo t x₁` is NOT any `b α`!
        subst y₁; subst y₂
        have hcv₁ := hcol_valid (t - 1) x₁ hx₁
        have hcv₂ := hcol_valid t x₁ hx₂
        have hsame : colLo (t - 1) x₁ = colLo t x₁ := by
          dsimp only [colLo]; simp only [hm0, ↓reduceIte]
        have hnob : ¬ ∃ α : Fin c', (b α).1 = colLo (t - 1) x₁ := by
          rintro ⟨α, hα⟩
          dsimp only [colLo] at hα; simp only [hm0, ↓reduceIte] at hα
          by_cases h0 : x₁ / 3 = 0
          · simp only [h0, ↓reduceDIte] at hα
            have := hab α; have := ha0
            have : (a ⟨0, by omega⟩).1 ≤ (a α).1 := by
              by_cases hα0 : α.1 = 0
              · exact le_of_eq (congrArg (fun z : Fin c' => (a z).1) (Fin.ext hα0.symm))
              · have := hb_lt_a ⟨0, by omega⟩ α (by dsimp; omega); have := hab ⟨0, by omega⟩; omega
            omega
          · have hm1 : x₁ / 3 - 1 < c' := by omega
            simp only [h0, hm1, ↓reduceDIte] at hα
            by_cases hle : α.1 ≤ x₁ / 3 - 1
            · have := hb_mono α ⟨x₁ / 3 - 1, hm1⟩ hle; omega
            · have := hb_lt_a ⟨x₁ / 3 - 1, hm1⟩ α (by dsimp; omega); have := hab α; omega
        obtain ⟨u₁, hu₁, u₂, hu₂, hGadj⟩ := hη₀_vadj (t - 1) (by omega) ⟨colLo (t - 1) x₁, by omega⟩ (fun _ => hnob)
        have ht_eq : t - 1 + 1 = t := by omega
        refine ⟨u₁, (hη_mem v₁ u₁).mpr (Or.inl ⟨⟨colLo (t - 1) x₁, by omega⟩, by dsimp; rw [hdm₁.1, hdm₁.2],
          by dsimp; rw [hdm₁.1, hdm₁.2]; exact hcv₁.1, by simpa only [Fin.ext_iff, hdm₁.1] using hu₁⟩),
          u₂, (hη_mem v₂ u₂).mpr (Or.inl ⟨⟨colLo (t - 1) x₁, by omega⟩, by dsimp; rw [hdm₂.1, hdm₂.2]; omega,
          by dsimp; rw [hdm₂.1, hdm₂.2]; omega, by simpa only [Fin.ext_iff, hdm₂.1, ht_eq] using hu₂⟩), hGadj⟩
      · -- `cross1`: `(t - 1, 3k + 1) ↔ (t, 3k + 2)` via `mb k ∈ R k` adjacent to `mb k + 1 ∈ η₀ t (b k)`!
        subst y₁; subst y₂; subst x₁; subst x₂
        let α : Fin c' := ⟨k, hk⟩
        have hu₁_R : (M.vert (b α))[mb α]'(hmb_lt α) ∈ R α := by
          have hne := (hR_path α).1.1
          have hl := List.getLast?_eq_getLast_of_ne_nil hne
          rw [hR_last α, Option.some.injEq] at hl
          exact hl ▸ List.getLast_mem hne
        have hu₁_η : (M.vert (b α))[mb α]'(hmb_lt α) ∈ η v₁ := by
          rw [hη_mem]; right
          refine ⟨by rw [hdm₁.2]; omega, hdm₁.1, by rw [hdm₁.2]; omega, ?_⟩
          have hfin : (⟨v₁.1 % W / 3, by rw [hdm₁.2]; omega⟩ : Fin c') = α := Fin.ext (by dsimp [α]; rw [hdm₁.2]; omega)
          rw [hfin]; exact hu₁_R
        have hvb := hv_bounds (b α) ⟨t, by omega⟩
        have hBp := hM.2.2.2.2.1 (b α) ⟨t, by omega⟩
        have hvlo_b : vLo (b α) ⟨t, by omega⟩ = mb α + 1 := by
          dsimp only [vLo]
          have hna : ¬ ∃ β : Fin c', (a β).1 = (b α).1 := fun ⟨β, hβ⟩ => ha_ne_b β α hβ
          have hex : ∃ β : Fin c', (b β).1 = (b α).1 := ⟨α, rfl⟩
          simp only [eq_self, hna, hex, ↓reduceDIte, ↓reduceIte]
          rw [hb_inj (Classical.choose_spec hex)]
        have hmb1_lt : mb α + 1 < (M.vert (b α)).length := by
          have := (hmb_rng α).2; omega
        have hu₂_η₀ : (M.vert (b α))[mb α + 1]'hmb1_lt ∈ η₀ ⟨t, by omega⟩ (b α) := by
          apply List.mem_append_right
          rw [mem_listSlice_iff (show vLo (b α) ⟨t, by omega⟩ ≤ vHi (b α) ⟨t, by omega⟩ by omega) hvb.2.2]
          exact ⟨mb α + 1, hmb1_lt, by omega, by have := (hmb_rng α).2; omega, rfl⟩
        have hcol_b : colLo t (3 * k + 2) = (b α).1 ∧ colHi t (3 * k + 2) = (b α).1 := by
          dsimp only [colLo, colHi]
          have h0 : ¬ ((3 * k + 2) % 3 = 0) := by omega
          have h1 : ¬ ((3 * k + 2) % 3 = 1) := by omega
          have hdiv : (3 * k + 2) / 3 = k := by omega
          have hnt : ¬ (t < t) := by omega
          simp only [h0, h1, hnt, ↓reduceIte]; simp only [hdiv, hk, ↓reduceDIte]; exact ⟨rfl, rfl⟩
        have hu₂_η : (M.vert (b α))[mb α + 1]'hmb1_lt ∈ η v₂ := by
          rw [hη_mem]; left
          refine ⟨b α, by rw [hdm₂.1, hdm₂.2, hcol_b.1], by rw [hdm₂.1, hdm₂.2, hcol_b.2],
            by simpa only [Fin.ext_iff, hdm₂.1] using hu₂_η₀⟩
        exact ⟨_, hu₁_η, _, hu₂_η, (hM.1 (b α)).1.2.2 (mb α) hmb1_lt⟩
      · -- `cross2`: `(t - 1, 3k + 2) ↔ (t, 3k + 1)` via column `a k + 1` (which is NOT any `b β`)!
        subst y₁; subst y₂; subst x₁; subst x₂
        let α : Fin c' := ⟨k, hk⟩
        have ha1_lt : (a α).1 + 1 < w := by have := hab α; have := hb_lt_w α; omega
        have hnob : ¬ ∃ β : Fin c', (b β).1 = (a α).1 + 1 := by
          rintro ⟨β, hβ⟩
          by_cases hlt : β.1 < α.1
          · have := hb_lt_a β α hlt; omega
          · by_cases heq : β.1 = α.1
            · have : β = α := Fin.ext heq; subst this; have := hab α; omega
            · have := hb_lt_a α β (by omega); have := hab α; have := hab β; omega
        obtain ⟨u₁, hu₁, u₂, hu₂, hGadj⟩ := hη₀_vadj (t - 1) (by omega) ⟨(a α).1 + 1, ha1_lt⟩ (fun _ => hnob)
        have ht_eq : t - 1 + 1 = t := by omega
        have hcol₁ : colLo (t - 1) (3 * k + 2) = (a α).1 + 1 ∧ colHi (t - 1) (3 * k + 2) = (b α).1 := by
          dsimp only [colLo, colHi]
          have h0 : ¬ ((3 * k + 2) % 3 = 0) := by omega
          have h1 : ¬ ((3 * k + 2) % 3 = 1) := by omega
          have hdiv : (3 * k + 2) / 3 = k := by omega
          have hlt : t - 1 < t := by omega
          simp only [h0, h1, hlt, ↓reduceIte]; simp only [hdiv, hk, ↓reduceDIte]; exact ⟨rfl, rfl⟩
        have hcol₂ : colLo t (3 * k + 1) = (a α).1 ∧ colHi t (3 * k + 1) = (b α).1 - 1 := by
          dsimp only [colLo, colHi]
          have h0 : ¬ ((3 * k + 1) % 3 = 0) := by omega
          have h1 : (3 * k + 1) % 3 = 1 := by omega
          have hdiv : (3 * k + 1) / 3 = k := by omega
          have hnt : ¬ (t < t) := by omega
          simp only [h0, hnt, ↓reduceIte]; simp only [h1, hdiv, hk, ↓reduceIte, ↓reduceDIte]; exact ⟨rfl, rfl⟩
        have hab_α := hab α
        refine ⟨u₁, (hη_mem v₁ u₁).mpr (Or.inl ⟨⟨(a α).1 + 1, ha1_lt⟩, by dsimp; rw [hdm₁.1, hdm₁.2, hcol₁.1],
          by dsimp; rw [hdm₁.1, hdm₁.2, hcol₁.2]; omega, by simpa only [Fin.ext_iff, hdm₁.1] using hu₁⟩),
          u₂, (hη_mem v₂ u₂).mpr (Or.inl ⟨⟨(a α).1 + 1, ha1_lt⟩, by dsimp; rw [hdm₂.1, hdm₂.2, hcol₂.1]; omega,
          by dsimp; rw [hdm₂.1, hdm₂.2, hcol₂.2]; omega, by simpa only [Fin.ext_iff, hdm₂.1, ht_eq] using hu₂⟩), hGadj⟩
    intro v₁ v₂ ⟨_, e, he, hjoins⟩
    have hmid : (2 * t) / 2 = t := by omega
    simp only [crossedGrid, List.mem_append] at he
    rcases he with ((hH | hV) | hB) | hC
    · rw [List.mem_flatMap] at hH; rcases hH with ⟨y, hy, hH⟩
      rw [List.mem_range] at hy; rw [List.mem_map] at hH; rcases hH with ⟨x, hx, rfl⟩
      rw [List.mem_range] at hx
      rcases hjoins with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · exact hdir y x y (x + 1) hy (by omega) hy (by omega) v₁ v₂ he1.symm he2.symm (Or.inl ⟨rfl, rfl⟩)
      · obtain ⟨u₂, hu₂, u₁, hu₁, hadj⟩ := hdir y x y (x + 1) hy (by omega) hy (by omega) v₂ v₁ he1.symm he2.symm (Or.inl ⟨rfl, rfl⟩)
        exact ⟨u₁, hu₁, u₂, hu₂, hadj.symm⟩
    · rw [List.mem_flatMap] at hV; rcases hV with ⟨y, hy, hV⟩
      rw [List.mem_range] at hy
      split_ifs at hV with hm
      · simp at hV
      · rw [List.mem_map] at hV; rcases hV with ⟨x, hx, rfl⟩; rw [List.mem_range] at hx
        rcases hjoins with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · exact hdir y x (y + 1) x (by omega) hx (by omega) hx v₁ v₂ he1.symm he2.symm (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
        · obtain ⟨u₂, hu₂, u₁, hu₁, hadj⟩ := hdir y x (y + 1) x (by omega) hx (by omega) hx v₂ v₁ he1.symm he2.symm (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
          exact ⟨u₁, hu₁, u₂, hu₂, hadj.symm⟩
    · have hcond : 1 ≤ t ∧ t < 2 * t := by omega
      simp only [hmid, hcond, and_self, ↓reduceIte, List.mem_map, List.mem_range] at hB
      rcases hB with ⟨k, hk, rfl⟩
      rcases hjoins with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · exact hdir (t - 1) (3 * k) t (3 * k) (by omega) (by omega) (by omega) (by omega) v₁ v₂ he1.symm he2.symm
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega⟩)))
      · obtain ⟨u₂, hu₂, u₁, hu₁, hadj⟩ := hdir (t - 1) (3 * k) t (3 * k) (by omega) (by omega) (by omega) (by omega) v₂ v₁ he1.symm he2.symm
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega⟩)))
        exact ⟨u₁, hu₁, u₂, hu₂, hadj.symm⟩
    · have hcond : 1 ≤ t ∧ t < 2 * t := by omega
      simp only [hmid, hcond, and_self, ↓reduceIte, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with ⟨k, hk, rfl | rfl⟩
      · rcases hjoins with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · exact hdir (t - 1) (3 * k + 1) t (3 * k + 2) (by omega) (by omega) (by omega) (by omega) v₁ v₂ he1.symm he2.symm
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, k, hk, rfl, rfl⟩))))
        · obtain ⟨u₂, hu₂, u₁, hu₁, hadj⟩ := hdir (t - 1) (3 * k + 1) t (3 * k + 2) (by omega) (by omega) (by omega) (by omega) v₂ v₁ he1.symm he2.symm
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, k, hk, rfl, rfl⟩))))
          exact ⟨u₁, hu₁, u₂, hu₂, hadj.symm⟩
      · rcases hjoins with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · exact hdir (t - 1) (3 * k + 2) t (3 * k + 1) (by omega) (by omega) (by omega) (by omega) v₁ v₂ he1.symm he2.symm
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, k, hk, rfl, rfl⟩))))
        · obtain ⟨u₂, hu₂, u₁, hu₁, hadj⟩ := hdir (t - 1) (3 * k + 2) t (3 * k + 1) (by omega) (by omega) (by omega) (by omega) v₂ v₁ he1.symm he2.symm
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, k, hk, rfl, rfl⟩))))
          exact ⟨u₁, hu₁, u₂, hu₂, hadj.symm⟩
  -- Compose with Lemma 4.2 (`kt_from_crosses_explicit`)!
  obtain ⟨μ₀, hμ₀, hμ₀B⟩ := kt_from_crosses_explicit ht hc'
  obtain ⟨χ, hχ, hχB⟩ := minorModel_comp_lists (completeGraph_isValid t)
    (fun j => by have := mem_completeGraph_edges_iff.mp (List.getElem_mem j.2); dsimp [Graph.edge]; omega)
    hμ₀ η hη_lt hη_conn hη_disj hη_adj
  -- Prove control by `M` via `controlled_of_hits_many_paths` + `crossedBranchCoords_coverage`!
  have hw_ge_t : t ≤ w := by
    have h0 := hcol_valid 0 (3 * c') (by omega)
    have hmono : ∀ k ≤ 3 * c', k ≤ colLo 0 k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hcol_valid 0 k (by omega)
        have h3 := hcol_adj 0 k (by omega)
        omega
    have := hmono (3 * c') le_rfl
    omega
  refine ⟨χ, hχ, controlled_of_hits_many_paths hχ hM (by dsimp [completeGraph]; omega) ?_⟩
  intro x hx
  have hx' : x < t := hx
  rcases crossedBranchCoords_coverage ht hc' hw_c' ⟨x, hx'⟩ with hall_bot | ⟨S, hScard, hS⟩
  · -- Hits all `3c' + 1 ≥ t` vertical paths `colLo (2*t - 1) col`!
    left
    let f : Fin W → Fin w := fun col => ⟨colLo (2 * t - 1) col.1, by
      have := hcol_valid (2 * t - 1) col.1 col.2; omega⟩
    have hf_inj : Function.Injective f := fun c₁ c₂ heq => by
      by_contra hne
      have hv := congrArg Fin.val heq; dsimp [f] at hv
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hcol_lo_strict (2 * t - 1) c₁.1 c₂.1 hlt c₂.2
        have := hcol_valid (2 * t - 1) c₁.1 c₁.2; omega
      · have := hcol_lo_strict (2 * t - 1) c₂.1 c₁.1 hgt c₁.2
        have := hcol_valid (2 * t - 1) c₂.1 c₂.2; omega
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hf_inj]; simp [completeGraph, W]; omega
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨col, _, rfl⟩
      have hv_lt : crossedGridVertex c' (2 * t - 1) col.1 < (crossedGrid c' (2 * t)).n :=
        gridVertex_lt (by omega) col.2
      have hv_mem : crossedGridVertex c' (2 * t - 1) col.1 ∈ μ₀.branchSet x := by
        rw [hμ₀B ⟨x, hx'⟩]; exact List.mem_map.mpr ⟨(2 * t - 1, col.1), hall_bot col.1 col.2, rfl⟩
      have hdm := hdiv_mod (2 * t - 1) col.1 (by omega) col.2
      have hcv := hcol_valid (2 * t - 1) col.1 col.2
      have hBp := hM.2.2.2.2.1 (f col) ⟨2 * t - 1, by omega⟩
      have hvb := hv_bounds (f col) ⟨2 * t - 1, by omega⟩
      let u := (M.vert (f col))[M.pLo (f col) ⟨2 * t - 1, by omega⟩]'(by omega)
      refine ⟨u, ?_, List.getElem_mem (by omega)⟩
      rw [hχB ⟨x, hx'⟩]
      refine ⟨⟨crossedGridVertex c' (2 * t - 1) col.1, hv_lt⟩, hv_mem, ?_⟩
      rw [hη_mem]; left
      refine ⟨f col, by rw [hdm.1, hdm.2], by rw [hdm.1, hdm.2]; exact hcv.1, ?_⟩
      have hy_fin : (⟨crossedGridVertex c' (2 * t - 1) col.1 / W,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hv_lt (Nat.mul_comm (2 * t) W))⟩ : Fin (2 * t)) = ⟨2 * t - 1, by omega⟩ :=
        Fin.ext hdm.1
      rw [hy_fin]
      exact List.mem_append_right _ ((mem_listSlice_iff (by omega) hvb.2.2).mpr ⟨_, by omega, hvb.1, by omega, rfl⟩)
  · -- Hits `≥ t` distinct horizontal paths `y ∈ S`!
    right
    refine ⟨S, hScard, fun y hyS => ?_⟩
    obtain ⟨col, hcol, hp⟩ := hS y hyS
    have hv_lt : crossedGridVertex c' y.1 col < (crossedGrid c' (2 * t)).n := gridVertex_lt y.2 hcol
    have hv_mem : crossedGridVertex c' y.1 col ∈ μ₀.branchSet x := by
      rw [hμ₀B ⟨x, hx'⟩]; exact List.mem_map.mpr ⟨(y.1, col), hp, rfl⟩
    have hdm := hdiv_mod y.1 col y.2 hcol
    have hcv := hcol_valid y.1 col hcol
    let i₀ : Fin w := ⟨colLo y.1 col, by omega⟩
    have hhb := hh_bounds i₀ y
    let u := (M.horiz y)[M.qLo i₀ y]'(by omega)
    refine ⟨u, ?_, List.getElem_mem (by omega)⟩
    rw [hχB ⟨x, hx'⟩]
    refine ⟨⟨crossedGridVertex c' y.1 col, hv_lt⟩, hv_mem, ?_⟩
    rw [hη_mem]; left
    refine ⟨i₀, by rw [hdm.1, hdm.2], by rw [hdm.1, hdm.2]; exact hcv.1, ?_⟩
    have hy_fin : (⟨crossedGridVertex c' y.1 col / W,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hv_lt (Nat.mul_comm (2 * t) W))⟩ : Fin (2 * t)) = y := Fin.ext hdm.1
    rw [hy_fin]
    exact List.mem_append_left _ ((mem_listSlice_iff (by omega) hhb.2.2).mpr ⟨_, by omega, le_rfl, by omega, rfl⟩)

private lemma completeGraph_edges_length (t : ℕ) :
    (completeGraph t).edges.length = t * (t - 1) / 2 := by
  by_cases ht0 : t = 0
  · subst ht0; rfl
  have hnd : (completeGraph t).edges.Nodup := by
    unfold completeGraph
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (List.nodup_map_iff_inj_on List.nodup_range).mpr (fun d₁ _ d₂ _ h => by
        have := congrArg Prod.snd h; dsimp at this; omega), ?_⟩
    exact List.pairwise_iff_getElem.mpr fun i₁ i₂ hi₁ hi₂ hlt => by
      rw [List.getElem_range, List.getElem_range]
      intro p hp₁ hp₂
      rw [List.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, h⟩
      have := congrArg Prod.fst h; dsimp at this; omega
  have hfinset_eq : (completeGraph t).edges.toFinset =
      ((Finset.range t ×ˢ Finset.range t).filter (fun p => p.1 < p.2)) := by
    ext ⟨a, b⟩
    simp only [List.mem_toFinset, mem_completeGraph_edges_iff, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨by omega, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  have hcard_eq : (completeGraph t).edges.length =
      ((Finset.range t ×ˢ Finset.range t).filter (fun p => p.1 < p.2)).card := by
    rw [← hfinset_eq, List.toFinset_card_of_nodup hnd]
  -- Double-counting: `2 * |{a < b}| + t = t * t`!
  let Slt := (Finset.range t ×ˢ Finset.range t).filter (fun p => p.1 < p.2)
  let Sgt := (Finset.range t ×ˢ Finset.range t).filter (fun p => p.2 < p.1)
  let Seq := (Finset.range t ×ˢ Finset.range t).filter (fun p => p.1 = p.2)
  have hswap : Sgt = Slt.image Prod.swap := by
    ext ⟨a, b⟩; simp only [Sgt, Slt, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Prod.swap]
    exact ⟨fun ⟨⟨ha, hb⟩, h⟩ => ⟨(b, a), ⟨⟨hb, ha⟩, h⟩, rfl⟩,
      fun ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, h⟩, he⟩ => by cases he; exact ⟨⟨hy, hx⟩, h⟩⟩
  have hSgt_card : Sgt.card = Slt.card := by
    rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hSeq_card : Seq.card = t := by
    have heq : Seq = (Finset.range t).image (fun a => (a, a)) := by
      ext ⟨a, b⟩; simp only [Seq, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨fun ⟨⟨ha, _⟩, h⟩ => ⟨a, ha, Prod.ext rfl h⟩, fun ⟨x, hx, h⟩ => by cases h; exact ⟨⟨hx, hx⟩, rfl⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_range]
  have htot : Slt.card + Sgt.card + Seq.card = t * t := by
    have hd1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      rw [Finset.mem_union] at hp1
      have h3 := (Finset.mem_filter.mp hp2).2
      rcases hp1 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
    have hun : Slt ∪ Sgt ∪ Seq = Finset.range t ×ˢ Finset.range t := by
      ext ⟨a, b⟩; simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro h; rcases lt_trichotomy a b with h1 | h1 | h1
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · exact Or.inr ⟨h, h1⟩
        · exact Or.inl (Or.inr ⟨h, h1⟩)
    rw [hun, Finset.card_product, Finset.card_range]
  have hmul : t * (t - 1) + t = t * t := by
    have : t * (t - 1) + t = t * ((t - 1) + 1) := by rw [Nat.mul_succ]
    rw [this, show t - 1 + 1 = t by omega]
  dsimp only [Slt] at hSgt_card htot
  rw [hcard_eq]; omega

private lemma long_jumps_col_strict {w k : ℕ} {t : ℕ} (col : Fin (2 * k) → Fin w)
    (hcol_sep : ∀ (α : ℕ) (hα : α + 1 < 2 * k), (col ⟨α, by omega⟩).1 + (t + 1) ≤ (col ⟨α + 1, hα⟩).1)
    (α β : Fin (2 * k)) (hlt : α.1 < β.1) : (col α).1 < (col β).1 := by
  induction hdiff : β.1 - α.1 generalizing α β with
  | zero => omega
  | succ d ih =>
    have h1 := hcol_sep α.1 (by omega)
    have hα_eq : (⟨α.1, by omega⟩ : Fin (2 * k)) = α := Fin.ext rfl
    rw [hα_eq] at h1
    by_cases hd0 : d = 0
    · have hfin : (⟨α.1 + 1, by omega⟩ : Fin (2 * k)) = β := Fin.ext (by dsimp; omega)
      rw [← hfin]; omega
    · have := ih ⟨α.1 + 1, by omega⟩ β (by dsimp; omega) (by dsimp; omega); omega

private lemma long_jumps_seg_of_subMesh {G : Graph} {w t : ℕ} (ht : 1 ≤ t)
    {M : Mesh w (2 * t)} (hM : M.IsMesh G)
    (c1 c2 : Fin w) (hsep : c1.1 + (t + 1) ≤ c2.1)
    (j1 j2 : ℕ) (hj1 : j1 ≤ t) (hj2 : j2 ≤ t) :
    let hlo_hi : c1.1 ≤ c2.1 := by omega
    let subM := M.subMesh c1.1 c2.1 hlo_hi c2.2
    ∃ seg : Fin t → List ℕ,
      (∀ a : Fin t, IsSimplePath G.adj (seg a)) ∧
      (∀ a b : Fin t, a ≠ b → ∀ v ∈ seg a, v ∉ seg b) ∧
      (∀ a : Fin t,
        let r₁ : Fin (2 * t) := ⟨j1 + a.1, by omega⟩
        let r₂ : Fin (2 * t) := ⟨j2 + a.1, by omega⟩
        (seg a).head? = some ((M.horiz r₁)[M.qLo c1 r₁]'(by have := hM.2.2.2.2.1 c1 r₁; omega)) ∧
        (seg a).getLast? = some ((M.horiz r₂)[M.qLo c2 r₂]'(by have := hM.2.2.2.2.1 c2 r₂; omega)) ∧
        (∀ v ∈ seg a, v ∈ subM.verts) ∧
        (∀ v ∈ M.vert c1, v ∈ seg a ↔ v ∈ M.horiz r₁) ∧
        (∀ v ∈ M.vert c2, v ∈ seg a ↔
          v = (M.horiz r₂)[M.qLo c2 r₂]'(by have := hM.2.2.2.2.1 c2 r₂; omega)) ∧
        (∀ i : Fin w, c1.1 ≤ i.1 → i.1 ≤ c2.1 → ∃ v ∈ seg a, v ∈ M.vert i)) := by
  set lo := c1.1
  set hi := c2.1
  have hlo_hi : lo ≤ hi := by omega
  have hhi_lt : hi < w := c2.2
  let subM := M.subMesh lo hi hlo_hi hhi_lt
  have hsubM := M.subMesh_isMesh hM hlo_hi hhi_lt
  obtain ⟨seg, hsp, hsd, hsr⟩ := left_to_right_linkage ht (by omega : t + 2 ≤ hi - lo + 1)
    hsubM hj1 hj2
  refine ⟨seg, hsp, hsd, fun a => ?_⟩
  obtain ⟨hh, hl, hmv, hv0, hvw, hhit⟩ := hsr a
  set r₁ : Fin (2 * t) := ⟨j1 + a.1, by omega⟩
  set r₂ : Fin (2 * t) := ⟨j2 + a.1, by omega⟩
  have hlo_hi_q : ∀ r : Fin (2 * t), M.qLo ⟨lo, by omega⟩ r ≤ M.qHi ⟨hi, hhi_lt⟩ r := fun r => by
    have hord := hM.2.2.2.2.2.2.1 r ⟨lo, by omega⟩ ⟨hi, hhi_lt⟩ (by show lo < hi; omega)
    have := hM.2.2.2.2.1 ⟨lo, by omega⟩ r; have := hM.2.2.2.2.1 ⟨hi, hhi_lt⟩ r; omega
  have hget_left : (subM.horiz r₁)[subM.qLo ⟨0, by omega⟩ r₁]'(by
      dsimp only [subM]; have := hsubM.2.2.2.2.1 ⟨0, by omega⟩ r₁; omega) =
      (M.horiz r₁)[M.qLo c1 r₁]'(by have := hM.2.2.2.2.1 c1 r₁; omega) := by
    dsimp only [subM, Mesh.subMesh]
    have hbh := hM.2.2.2.2.1 ⟨hi, hhi_lt⟩ r₁
    have hq := hlo_hi_q r₁
    have h0 : (⟨lo + 0, by omega⟩ : Fin w) = ⟨lo, by omega⟩ := Fin.ext (by simp)
    have h0' : (⟨lo, by omega⟩ : Fin w) = c1 := Fin.ext rfl
    have hsub_len : M.qLo ⟨lo + 0, by omega⟩ r₁ - M.qLo ⟨lo, by omega⟩ r₁ <
        (listSlice (M.horiz r₁) (M.qLo ⟨lo, by omega⟩ r₁) (M.qHi ⟨hi, hhi_lt⟩ r₁)).length := by
      rw [h0, Nat.sub_self, listSlice_length hq hbh.2.2.2]; omega
    refine (listSlice_getElem hsub_len).trans ?_
    congr 1; rw [h0, h0']; omega
  have hget_right : (subM.horiz r₂)[subM.qLo ⟨hi - lo + 1 - 1, by omega⟩ r₂]'(by
      dsimp only [subM]; have := hsubM.2.2.2.2.1 ⟨hi - lo + 1 - 1, by omega⟩ r₂; omega) =
      (M.horiz r₂)[M.qLo c2 r₂]'(by have := hM.2.2.2.2.1 c2 r₂; omega) := by
    dsimp only [subM, Mesh.subMesh]
    have hbh := hM.2.2.2.2.1 ⟨hi, hhi_lt⟩ r₂
    have hq := hlo_hi_q r₂
    have h1 : (⟨lo + (hi - lo + 1 - 1), by omega⟩ : Fin w) = ⟨hi, hhi_lt⟩ := Fin.ext (by dsimp; omega)
    have h1' : (⟨hi, hhi_lt⟩ : Fin w) = c2 := Fin.ext rfl
    have hord := hM.2.2.2.2.2.2.1 r₂ ⟨lo, by omega⟩ ⟨hi, hhi_lt⟩ (by show lo < hi; omega)
    have hb0 := hM.2.2.2.2.1 ⟨lo, by omega⟩ r₂
    have hsub_len : M.qLo ⟨lo + (hi - lo + 1 - 1), by omega⟩ r₂ - M.qLo ⟨lo, by omega⟩ r₂ <
        (listSlice (M.horiz r₂) (M.qLo ⟨lo, by omega⟩ r₂) (M.qHi ⟨hi, hhi_lt⟩ r₂)).length := by
      rw [h1, listSlice_length hq hbh.2.2.2]; omega
    refine (listSlice_getElem hsub_len).trans ?_
    congr 1; rw [h1, h1']; rw [h1'] at hord; omega
  refine ⟨hh.trans (congrArg some hget_left), hl.trans (congrArg some hget_right), hmv, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ subM.vert ⟨0, by omega⟩ := by
      dsimp only [subM, Mesh.subMesh]
      have h0 : (⟨lo + 0, by omega⟩ : Fin w) = c1 := Fin.ext (by simp [lo])
      rwa [h0]
    rw [hv0 v hv']
    constructor
    · intro h; exact List.mem_of_mem_drop (List.mem_of_mem_take h)
    · intro h
      dsimp only [subM, Mesh.subMesh]
      have hbh := hM.2.2.2.2.1 ⟨hi, hhi_lt⟩ r₁
      rw [mem_listSlice_iff (hlo_hi_q r₁) hbh.2.2.2]
      rcases List.mem_iff_getElem.mp h with ⟨idx, hidx, rfl⟩
      have hrng := (hM.2.2.2.2.2.2.2.2.2.2 c1 r₁ idx hidx).mp hv
      have h0 : (⟨lo, by omega⟩ : Fin w) = c1 := Fin.ext rfl
      have hord := hM.2.2.2.2.2.2.1 r₁ c1 ⟨hi, hhi_lt⟩ (by show lo < hi; omega)
      have hbh' := hM.2.2.2.2.1 ⟨hi, hhi_lt⟩ r₁
      rw [h0]; exact ⟨idx, hidx, hrng.1, by omega, rfl⟩
  · intro v hv
    have hv' : v ∈ subM.vert ⟨hi - lo + 1 - 1, by omega⟩ := by
      dsimp only [subM, Mesh.subMesh]
      have h1 : (⟨lo + (hi - lo + 1 - 1), by omega⟩ : Fin w) = c2 := Fin.ext (by dsimp; omega)
      rwa [h1]
    rw [hvw v hv', hget_right]
  · intro i hlo hhi
    obtain ⟨v, hvS, hvV⟩ := hhit ⟨i.1 - lo, by omega⟩
    refine ⟨v, hvS, ?_⟩
    dsimp only [subM, Mesh.subMesh] at hvV
    have hfin : (⟨lo + (i.1 - lo), by omega⟩ : Fin w) = i := Fin.ext (by dsimp; omega)
    rwa [hfin] at hvV

private lemma long_jumps_splice_segments {G : Graph} {w t k : ℕ} (ht : 1 ≤ t) (hk_pos : 1 ≤ k)
    {M : Mesh w (2 * t)} (hM : M.IsMesh G)
    (col : Fin (2 * k) → Fin w)
    (hcol_sep : ∀ (α : ℕ) (hα : α + 1 < 2 * k), (col ⟨α, by omega⟩).1 + (t + 1) ≤ (col ⟨α + 1, hα⟩).1)
    (jOf : Fin (2 * k) → ℕ) (hjOf_le : ∀ α : Fin (2 * k), jOf α ≤ t) :
    have h0lt : 0 < 2 * k := by omega
    have hLlt : 2 * k - 1 < 2 * k := by omega
    ∃ P : Fin t → List ℕ,
      (∀ a : Fin t, IsSimplePath G.adj (P a)) ∧
      (∀ a b : Fin t, a ≠ b → ∀ v ∈ P a, v ∉ P b) ∧
      (∀ a : Fin t,
        let r₀ : Fin (2 * t) := ⟨jOf ⟨0, h0lt⟩ + a.1, by have := hjOf_le ⟨0, h0lt⟩; omega⟩
        let rn : Fin (2 * t) := ⟨jOf ⟨2 * k - 1, hLlt⟩ + a.1, by have := hjOf_le ⟨2 * k - 1, hLlt⟩; omega⟩
        (P a).head? = some ((M.horiz r₀)[M.qLo (col ⟨0, h0lt⟩) r₀]'(by have := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) r₀; omega)) ∧
        (P a).getLast? = some ((M.horiz rn)[M.qLo (col ⟨2 * k - 1, hLlt⟩) rn]'(by have := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) rn; omega)) ∧
        (∀ v ∈ P a, v ∈ (M.subMesh (col ⟨0, h0lt⟩).1 (col ⟨2 * k - 1, hLlt⟩).1
          (by have := long_jumps_col_strict col hcol_sep ⟨0, h0lt⟩ ⟨2 * k - 1, hLlt⟩ (by dsimp; omega); omega)
          (col ⟨2 * k - 1, hLlt⟩).2).verts) ∧
        (∀ v ∈ M.vert (col ⟨0, h0lt⟩), v ∈ P a ↔ v ∈ M.horiz r₀) ∧
        (∀ v ∈ M.vert (col ⟨2 * k - 1, hLlt⟩), v ∈ P a ↔
          v = (M.horiz rn)[M.qLo (col ⟨2 * k - 1, hLlt⟩) rn]'(by have := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) rn; omega)) ∧
        (∀ (α : Fin (2 * k)), α.1 < 2 * k - 1 → ∀ v ∈ M.vert (col α),
          v ∈ P a → v ∈ M.horiz ⟨jOf α + a.1, by have := hjOf_le α; omega⟩) ∧
        (∀ (α : Fin (2 * k)), α.1 < 2 * k - 1 → ∀ v ∈ M.vert (col α),
          v ∈ M.horiz ⟨jOf α + a.1, by have := hjOf_le α; omega⟩ → v ∈ P a) ∧
        (∀ i : Fin w, (col ⟨0, h0lt⟩).1 ≤ i.1 → i.1 ≤ (col ⟨2 * k - 1, hLlt⟩).1 →
          ∃ v ∈ P a, v ∈ M.vert i)) := by
  classical
  have h0lt : 0 < 2 * k := by omega
  have hLlt : 2 * k - 1 < 2 * k := by omega
  have hcol_strict := long_jumps_col_strict col hcol_sep
  have hex_seg := fun (α : Fin (2 * k - 1)) =>
    long_jumps_seg_of_subMesh ht hM (col ⟨α.1, by omega⟩) (col ⟨α.1 + 1, by omega⟩)
      (hcol_sep α.1 (by omega)) (jOf ⟨α.1, by omega⟩) (jOf ⟨α.1 + 1, by omega⟩)
      (hjOf_le ⟨α.1, by omega⟩) (hjOf_le ⟨α.1 + 1, by omega⟩)
  choose seg hseg_path hseg_disj hseg_props using hex_seg
  have hpref : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hnle : n ≤ 2 * k - 1),
      ∃ P : Fin t → List ℕ,
        (∀ a : Fin t, IsSimplePath G.adj (P a)) ∧
        (∀ a b : Fin t, a ≠ b → ∀ v ∈ P a, v ∉ P b) ∧
        (∀ a : Fin t,
          let r₀ : Fin (2 * t) := ⟨jOf ⟨0, h0lt⟩ + a.1, by have := hjOf_le ⟨0, h0lt⟩; omega⟩
          let rn : Fin (2 * t) := ⟨jOf ⟨n, by omega⟩ + a.1, by have := hjOf_le ⟨n, by omega⟩; omega⟩
          (P a).head? = some ((M.horiz r₀)[M.qLo (col ⟨0, h0lt⟩) r₀]'(by
            have := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) r₀; omega)) ∧
          (P a).getLast? = some ((M.horiz rn)[M.qLo (col ⟨n, by omega⟩) rn]'(by
            have := hM.2.2.2.2.1 (col ⟨n, by omega⟩) rn; omega)) ∧
          (∀ v ∈ P a, v ∈ (M.subMesh (col ⟨0, h0lt⟩).1 (col ⟨n, by omega⟩).1
            (by have := hcol_strict ⟨0, h0lt⟩ ⟨n, by omega⟩ (by dsimp; omega); omega)
            (col ⟨n, by omega⟩).2).verts) ∧
          (∀ v ∈ M.vert (col ⟨0, h0lt⟩), v ∈ P a ↔ v ∈ M.horiz r₀) ∧
          (∀ v ∈ M.vert (col ⟨n, by omega⟩), v ∈ P a ↔
            v = (M.horiz rn)[M.qLo (col ⟨n, by omega⟩) rn]'(by
              have := hM.2.2.2.2.1 (col ⟨n, by omega⟩) rn; omega)) ∧
          (∀ (α : Fin (2 * k)), α.1 < n → ∀ v ∈ M.vert (col α),
            v ∈ P a → v ∈ M.horiz ⟨jOf α + a.1, by have := hjOf_le α; omega⟩) ∧
          (∀ (α : Fin (2 * k)), α.1 < n → ∀ v ∈ M.vert (col α),
            v ∈ M.horiz ⟨jOf α + a.1, by have := hjOf_le α; omega⟩ → v ∈ P a) ∧
          (∀ i : Fin w, (col ⟨0, h0lt⟩).1 ≤ i.1 → i.1 ≤ (col ⟨n, by omega⟩).1 →
            ∃ v ∈ P a, v ∈ M.vert i)) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hnle
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨seg ⟨0, by omega⟩, hseg_path _, hseg_disj _, fun a => ?_⟩
        obtain ⟨hh, hl, hmv, hv0, hv1, hhit⟩ := hseg_props ⟨0, by omega⟩ a
        refine ⟨hh, hl, hmv, hv0, hv1, ?_, ?_, hhit⟩
        · intro α hα v hvV hvS
          have hα0 : α = ⟨0, h0lt⟩ := Fin.ext (by dsimp; omega)
          subst hα0; exact (hv0 v hvV).mp hvS
        · intro α hα v hvV hvH
          have hα0 : α = ⟨0, h0lt⟩ := Fin.ext (by dsimp; omega)
          subst hα0; exact (hv0 v hvV).mpr hvH
      · obtain ⟨P, hPp, hPd, hPr⟩ := ih (by omega) (by omega)
        let Q := seg ⟨n, by omega⟩
        let P' : Fin t → List ℕ := fun a => P a ++ (Q a).tail
        -- Helper: `subMesh 0 n` and `subMesh n (n + 1)` meet only on `M.vert (col n)`!
        have hinter_sub : ∀ (a b : Fin t) (v : ℕ), v ∈ P a → v ∈ Q b →
            v ∈ M.vert (col ⟨n, by omega⟩) := by
          intro a b v hvP hvQ
          have h1 := (hPr a).2.2.1 v hvP
          have h2 := (hseg_props ⟨n, by omega⟩ b).2.2.1 v hvQ
          exact (Mesh.subMesh_inter_subset hM _ _ _ _ le_rfl h1 h2).2
        have hsp_a : ∀ a : Fin t,
            IsSimplePath G.adj (P' a) ∧ (P' a).head? = (P a).head? ∧
            (P' a).getLast? = (Q a).getLast? ∧ ∀ v, v ∈ P' a ↔ v ∈ P a ∨ v ∈ Q a := by
          intro a
          refine simplePath_splice (hPp a) (hseg_path ⟨n, by omega⟩ a) (hPr a).2.1 (hseg_props ⟨n, by omega⟩ a).1 ?_
          intro v hvP hvQ
          exact ((hPr a).2.2.2.2.1 v (hinter_sub a a v hvP hvQ)).mp hvP
        -- Show `subMesh 0 n ∪ subMesh n (n+1) ⊆ subMesh 0 (n+1)`.
        have hsub_union : ∀ (v : ℕ),
            (v ∈ (M.subMesh (col ⟨0, h0lt⟩).1 (col ⟨n, by omega⟩).1
              (by have := hcol_strict ⟨0, h0lt⟩ ⟨n, by omega⟩ (by dsimp; omega); omega) (col ⟨n, by omega⟩).2).verts ∨
             v ∈ (M.subMesh (col ⟨n, by omega⟩).1 (col ⟨n + 1, by omega⟩).1
              (by have := hcol_sep n (by omega); omega) (col ⟨n + 1, by omega⟩).2).verts) →
            v ∈ (M.subMesh (col ⟨0, h0lt⟩).1 (col ⟨n + 1, by omega⟩).1
              (by have := hcol_strict ⟨0, h0lt⟩ ⟨n + 1, by omega⟩ (by dsimp; omega); omega) (col ⟨n + 1, by omega⟩).2).verts := by
          intro v hv
          have h0n := hcol_strict ⟨0, h0lt⟩ ⟨n, by omega⟩ (by dsimp; omega)
          have hnn1 := hcol_sep n (by omega)
          rcases hv with (⟨i, hi⟩ | ⟨j, hj⟩) | (⟨i, hi⟩ | ⟨j, hj⟩)
          · left; refine ⟨⟨i.1, by omega⟩, hi⟩
          · right; refine ⟨j, ?_⟩
            dsimp only [Mesh.subMesh] at hj ⊢
            have hq0n : M.qLo ⟨(col ⟨0, h0lt⟩).1, by omega⟩ j ≤ M.qHi ⟨(col ⟨n, by omega⟩).1, (col ⟨n, by omega⟩).2⟩ j := by
              have := hM.2.2.2.2.2.2.1 j ⟨(col ⟨0, h0lt⟩).1, by omega⟩ ⟨(col ⟨n, by omega⟩).1, (col ⟨n, by omega⟩).2⟩ h0n
              have := hM.2.2.2.2.1 ⟨(col ⟨0, h0lt⟩).1, by omega⟩ j; have := hM.2.2.2.2.1 ⟨(col ⟨n, by omega⟩).1, (col ⟨n, by omega⟩).2⟩ j; omega
            have hqnn1 := hM.2.2.2.2.2.2.1 j ⟨(col ⟨n, by omega⟩).1, (col ⟨n, by omega⟩).2⟩ ⟨(col ⟨n + 1, by omega⟩).1, (col ⟨n + 1, by omega⟩).2⟩ (by show (col ⟨n, by omega⟩).1 < (col ⟨n + 1, by omega⟩).1; omega)
            have hbn := hM.2.2.2.2.1 ⟨(col ⟨n, by omega⟩).1, (col ⟨n, by omega⟩).2⟩ j
            have hbn1 := hM.2.2.2.2.1 ⟨(col ⟨n + 1, by omega⟩).1, (col ⟨n + 1, by omega⟩).2⟩ j
            rw [mem_listSlice_iff hq0n hbn.2.2.2] at hj
            rw [mem_listSlice_iff (by omega) hbn1.2.2.2]
            rcases hj with ⟨idx, hidx, hl, hh, rfl⟩
            exact ⟨idx, hidx, hl, by omega, rfl⟩
          · left; refine ⟨⟨(col ⟨n, by omega⟩).1 - (col ⟨0, h0lt⟩).1 + i.1, by omega⟩, ?_⟩
            dsimp only [Mesh.subMesh] at hi ⊢
            have hfin : (⟨(col ⟨0, h0lt⟩).1 + ((col ⟨n, by omega⟩).1 - (col ⟨0, h0lt⟩).1 + i.1), by omega⟩ : Fin w) =
                ⟨(col ⟨n, by omega⟩).1 + i.1, by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [hfin]
          · right; refine ⟨j, ?_⟩
            dsimp only [Mesh.subMesh] at hj ⊢
            have hq0n := hM.2.2.2.2.2.2.1 j ⟨(col ⟨0, by omega⟩).1, by omega⟩ ⟨(col ⟨n, by omega⟩).1, (col ⟨n, by omega⟩).2⟩ h0n
            have hqnn1 := hM.2.2.2.2.2.2.1 j ⟨(col ⟨n, by omega⟩).1, (col ⟨n, by omega⟩).2⟩ ⟨(col ⟨n + 1, by omega⟩).1, (col ⟨n + 1, by omega⟩).2⟩ (by show (col ⟨n, by omega⟩).1 < (col ⟨n + 1, by omega⟩).1; omega)
            have hb0 := hM.2.2.2.2.1 ⟨(col ⟨0, by omega⟩).1, by omega⟩ j
            have hbn := hM.2.2.2.2.1 ⟨(col ⟨n, by omega⟩).1, (col ⟨n, by omega⟩).2⟩ j
            have hbn1 := hM.2.2.2.2.1 ⟨(col ⟨n + 1, by omega⟩).1, (col ⟨n + 1, by omega⟩).2⟩ j
            rw [mem_listSlice_iff (by omega) hbn1.2.2.2] at hj
            rw [mem_listSlice_iff (by omega) hbn1.2.2.2]
            rcases hj with ⟨idx, hidx, hl, hh, rfl⟩
            exact ⟨idx, hidx, by omega, hh, rfl⟩
        refine ⟨P', fun a => (hsp_a a).1, ?_, fun a => ?_⟩
        · intro a b hne v hva hvb
          rcases ((hsp_a a).2.2.2 v).mp hva with hPa | hQa <;>
          rcases ((hsp_a b).2.2.2 v).mp hvb with hPb | hQb
          · exact hPd a b hne v hPa hPb
          · have hvV := hinter_sub a b v hPa hQb
            have hv1 := ((hPr a).2.2.2.2.1 v hvV).mp hPa
            have hv2 := ((hseg_props ⟨n, by omega⟩ b).2.2.2.1 v hvV).mp hQb
            have hv1H : v ∈ M.horiz ⟨jOf ⟨n, by omega⟩ + a.1, by have := hjOf_le ⟨n, by omega⟩; omega⟩ := by
              rw [hv1]; exact List.getElem_mem _
            exact hM.2.2.2.1 _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) v hv1H hv2
          · have hvV := hinter_sub b a v hPb hQa
            have hv1 := ((hPr b).2.2.2.2.1 v hvV).mp hPb
            have hv2 := ((hseg_props ⟨n, by omega⟩ a).2.2.2.1 v hvV).mp hQa
            have hv1H : v ∈ M.horiz ⟨jOf ⟨n, by omega⟩ + b.1, by have := hjOf_le ⟨n, by omega⟩; omega⟩ := by
              rw [hv1]; exact List.getElem_mem _
            exact hM.2.2.2.1 _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) v hv2 hv1H
          · exact hseg_disj ⟨n, by omega⟩ a b hne v hQa hQb
        · refine ⟨(hsp_a a).2.1.trans (hPr a).1, (hsp_a a).2.2.1.trans (hseg_props ⟨n, by omega⟩ a).2.1,
            fun v hv => by
              rcases ((hsp_a a).2.2.2 v).mp hv with h1 | h2
              · exact hsub_union v (Or.inl ((hPr a).2.2.1 v h1))
              · exact hsub_union v (Or.inr ((hseg_props ⟨n, by omega⟩ a).2.2.1 v h2)),
            ?_, ?_, ?_, ?_, ?_⟩
          · intro v hv0
            rw [(hsp_a a).2.2.2]
            refine ⟨fun h => h.elim ((hPr a).2.2.2.1 v hv0).mp (fun hQ => ?_),
              fun h => Or.inl (((hPr a).2.2.2.1 v hv0).mpr h)⟩
            -- `v ∈ M.vert (col 0)` and `v ∈ subMesh n (n+1)` is impossible since `col 0 < col n`!
            have h0n := hcol_strict ⟨0, h0lt⟩ ⟨n, by omega⟩ (by dsimp; omega)
            have hnn1 := hcol_sep n (by omega)
            have hv_sub0 : v ∈ (M.subMesh (col ⟨0, h0lt⟩).1 (col ⟨0, h0lt⟩).1 le_rfl (col ⟨0, h0lt⟩).2).verts :=
              Or.inl ⟨⟨0, by omega⟩, by dsimp [Mesh.subMesh]; simpa using hv0⟩
            have heq := (Mesh.subMesh_inter_subset hM le_rfl (col ⟨0, h0lt⟩).2
              _ _ (by dsimp; omega)
              hv_sub0 ((hseg_props ⟨n, by omega⟩ a).2.2.1 v hQ)).1
            dsimp only at heq; omega
          · intro v hvn1
            rw [(hsp_a a).2.2.2]
            refine ⟨fun h => h.elim (fun hP => ?_) ((hseg_props ⟨n, by omega⟩ a).2.2.2.2.1 v hvn1).mp,
              fun h => Or.inr (((hseg_props ⟨n, by omega⟩ a).2.2.2.2.1 v hvn1).mpr h)⟩
            have h0n := hcol_strict ⟨0, h0lt⟩ ⟨n, by omega⟩ (by dsimp; omega)
            have hnn1 := hcol_sep n (by omega)
            have hv_subn1 : v ∈ (M.subMesh (col ⟨n + 1, by omega⟩).1 (col ⟨n + 1, by omega⟩).1 le_rfl (col ⟨n + 1, by omega⟩).2).verts :=
              Or.inl ⟨⟨0, by omega⟩, by dsimp [Mesh.subMesh]; simpa using hvn1⟩
            have heq := (Mesh.subMesh_inter_subset hM (by omega) (col ⟨n, by omega⟩).2
              le_rfl (col ⟨n + 1, by omega⟩).2 (by omega)
              ((hPr a).2.2.1 v hP) hv_subn1).1
            omega
          · intro α hα v hvV hvP'
            have hnlt : n < 2 * k := by omega
            rcases ((hsp_a a).2.2.2 v).mp hvP' with hP | hQ
            · by_cases hlt : α.1 < n
              · exact (hPr a).2.2.2.2.2.1 α hlt v hvV hP
              · have hαn : α = ⟨n, hnlt⟩ := Fin.ext (by dsimp; omega)
                subst hαn
                rw [((hPr a).2.2.2.2.1 v hvV).mp hP]
                exact List.getElem_mem _
            · by_cases hlt : α.1 < n
              · have hαn := hcol_strict α ⟨n, hnlt⟩ hlt
                have hnn1 := hcol_sep n (by omega)
                have hv_subα : v ∈ (M.subMesh (col α).1 (col α).1 le_rfl (col α).2).verts :=
                  Or.inl ⟨⟨0, by omega⟩, by dsimp [Mesh.subMesh]; simpa using hvV⟩
                have heq := (Mesh.subMesh_inter_subset hM le_rfl (col α).2
                  _ _ (by dsimp; omega)
                  hv_subα ((hseg_props ⟨n, by omega⟩ a).2.2.1 v hQ)).1
                dsimp only at heq; omega
              · have hαn : α = ⟨n, hnlt⟩ := Fin.ext (by dsimp; omega)
                subst hαn
                exact ((hseg_props ⟨n, by omega⟩ a).2.2.2.1 v hvV).mp hQ
          · intro α hα v hvV hvH
            have hnlt : n < 2 * k := by omega
            rw [(hsp_a a).2.2.2]
            by_cases hlt : α.1 < n
            · exact Or.inl ((hPr a).2.2.2.2.2.2.1 α hlt v hvV hvH)
            · have hαn : α = ⟨n, hnlt⟩ := Fin.ext (by dsimp; omega)
              subst hαn
              exact Or.inr (((hseg_props ⟨n, by omega⟩ a).2.2.2.1 v hvV).mpr hvH)
          · intro i hlo hhi
            by_cases hle : i.1 ≤ (col ⟨n, by omega⟩).1
            · obtain ⟨v, hvP, hvV⟩ := (hPr a).2.2.2.2.2.2.2 i hlo hle
              exact ⟨v, ((hsp_a a).2.2.2 v).mpr (Or.inl hvP), hvV⟩
            · obtain ⟨v, hvQ, hvV⟩ := (hseg_props ⟨n, by omega⟩ a).2.2.2.2.2 i (by dsimp; omega) hhi
              exact ⟨v, ((hsp_a a).2.2.2 v).mpr (Or.inr hvQ), hvV⟩
  obtain ⟨P, hPp, hPd, hPr⟩ := hpref (2 * k - 1) (by omega) le_rfl
  exact hpref (2 * k - 1) (by omega) le_rfl

private lemma long_jumps_extend_horiz {G : Graph} {w t k : ℕ} (ht : 5 ≤ t) (hk_pos : 1 ≤ k)
    {M : Mesh w (2 * t)} (hM : M.IsMesh G)
    (col : Fin (2 * k) → Fin w)
    (hcol_sep : ∀ (α : ℕ) (hα : α + 1 < 2 * k), (col ⟨α, by omega⟩).1 + (t + 1) ≤ (col ⟨α + 1, hα⟩).1)
    (lab : Fin (2 * k) → Fin t) :
    ∃ S : Fin t → List ℕ,
      (∀ a : Fin t, IsSimplePath G.adj (S a) ∧ (∀ v ∈ S a, v < G.n) ∧ (∀ v ∈ S a, v ∈ M.verts)) ∧
      (∀ a b : Fin t, a ≠ b → ∀ v ∈ S a, v ∉ S b) ∧
      (∀ (a : Fin t) (i : Fin w), ∃ v ∈ S a, v ∈ M.vert i) ∧
      (∀ α : Fin (2 * k),
        (M.vert (col α))[M.pLo (col α) ⟨t, by omega⟩]'(by have := hM.2.2.2.2.1 (col α) ⟨t, by omega⟩; omega) ∈
          S (lab α)) ∧
      (∀ (a : Fin t) (α : Fin (2 * k)) (v : ℕ),
        M.IsMiddleVertexOn (by omega) (col α) v → v ∉ S a) := by
  have h0lt : 0 < 2 * k := by omega
  have hLlt : 2 * k - 1 < 2 * k := by omega
  have hcol_strict := long_jumps_col_strict col hcol_sep
  let jOf : Fin (2 * k) → ℕ := fun α => t - (lab α).1
  have hjOf_le : ∀ α : Fin (2 * k), jOf α ≤ t := fun α => by dsimp [jOf]; omega
  obtain ⟨P, hPp, hPd, hPr⟩ := long_jumps_splice_segments (by omega : 1 ≤ t) hk_pos hM col hcol_sep jOf hjOf_le
  let r0Of : Fin t → Fin (2 * t) := fun a => ⟨jOf ⟨0, h0lt⟩ + a.1, by dsimp [jOf]; omega⟩
  let rLOf : Fin t → Fin (2 * t) := fun a => ⟨jOf ⟨2 * k - 1, hLlt⟩ + a.1, by dsimp [jOf]; omega⟩
  let L_ext : Fin t → List ℕ := fun a =>
    listSlice (M.horiz (r0Of a)) 0 (M.qLo (col ⟨0, h0lt⟩) (r0Of a))
  let R_ext : Fin t → List ℕ := fun a =>
    listSlice (M.horiz (rLOf a)) (M.qLo (col ⟨2 * k - 1, hLlt⟩) (rLOf a)) ((M.horiz (rLOf a)).length - 1)
  let S : Fin t → List ℕ := fun a => (L_ext a ++ (P a).tail) ++ (R_ext a).tail
  have hL_p : ∀ a : Fin t, IsSimplePath G.adj (L_ext a) ∧
      (L_ext a).getLast? = some ((M.horiz (r0Of a))[M.qLo (col ⟨0, h0lt⟩) (r0Of a)]'(by
        have := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) (r0Of a); omega)) := fun a =>
    ⟨isSimplePath_listSlice (hM.2.1 (r0Of a)).1 (Nat.zero_le _) (by have := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) (r0Of a); omega),
     listSlice_getLast? (Nat.zero_le _) (by have := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) (r0Of a); omega)⟩
  have hR_p : ∀ a : Fin t, IsSimplePath G.adj (R_ext a) ∧
      (R_ext a).head? = some ((M.horiz (rLOf a))[M.qLo (col ⟨2 * k - 1, hLlt⟩) (rLOf a)]'(by
        have := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) (rLOf a); omega)) := fun a =>
    ⟨isSimplePath_listSlice (hM.2.1 (rLOf a)).1 (by have := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) (rLOf a); omega)
      (by have := (hM.2.1 (rLOf a)).1.1; exact Nat.sub_lt (List.length_pos_of_ne_nil this) Nat.one_pos),
     listSlice_head? (by have := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) (rLOf a); omega)
      (by have := (hM.2.1 (rLOf a)).1.1; exact Nat.sub_lt (List.length_pos_of_ne_nil this) Nat.one_pos)⟩
  have hL_inter_P : ∀ (a b : Fin t) (v : ℕ), v ∈ L_ext a → v ∈ P b →
      v = (M.horiz (r0Of a))[M.qLo (col ⟨0, h0lt⟩) (r0Of a)]'(by
        have := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) (r0Of a); omega) ∧ a = b := by
    intro a b v hvL hvP
    have hb0 := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) (r0Of a)
    rw [mem_listSlice_iff (Nat.zero_le _) (by omega)] at hvL
    rcases hvL with ⟨idx, hidx, _, hidx_le, rfl⟩
    have hv_sub := (hPr b).2.2.1 _ hvP
    have hidx_eq : idx = M.qLo (col ⟨0, h0lt⟩) (r0Of a) := by
      rcases hv_sub with ⟨i, hi⟩ | ⟨j, hj⟩
      · dsimp only [Mesh.subMesh] at hi
        have hrng := (hM.2.2.2.2.2.2.2.2.2.2 ⟨(col ⟨0, h0lt⟩).1 + i.1, by omega⟩ (r0Of a) idx hidx).mp hi
        by_cases hi0 : i.1 = 0
        · have hfin : (⟨(col ⟨0, h0lt⟩).1 + i.1, by omega⟩ : Fin w) = col ⟨0, h0lt⟩ := Fin.ext (by dsimp; omega)
          rw [hfin] at hrng; omega
        · have hord := hM.2.2.2.2.2.2.1 (r0Of a) (col ⟨0, h0lt⟩) ⟨(col ⟨0, h0lt⟩).1 + i.1, by omega⟩
            (by show (col ⟨0, h0lt⟩).1 < (col ⟨0, h0lt⟩).1 + i.1; omega)
          omega
      · dsimp only [Mesh.subMesh] at hj
        have h0eta : (⟨(col ⟨0, h0lt⟩).1, (col ⟨0, h0lt⟩).2⟩ : Fin w) = col ⟨0, h0lt⟩ := rfl
        have hLeta : (⟨(col ⟨2 * k - 1, hLlt⟩).1, (col ⟨2 * k - 1, hLlt⟩).2⟩ : Fin w) = col ⟨2 * k - 1, hLlt⟩ := rfl
        have hq0L : M.qLo (col ⟨0, h0lt⟩) j ≤ M.qHi (col ⟨2 * k - 1, hLlt⟩) j := by
          have := hM.2.2.2.2.2.2.1 j (col ⟨0, h0lt⟩) (col ⟨2 * k - 1, hLlt⟩) (hcol_strict ⟨0, h0lt⟩ ⟨2 * k - 1, hLlt⟩ (by dsimp; omega))
          have := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) j; have := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) j; omega
        have hbL := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) j
        change (M.horiz (r0Of a))[idx]'hidx ∈ listSlice (M.horiz j) (M.qLo (col ⟨0, h0lt⟩) j) (M.qHi (col ⟨2 * k - 1, hLlt⟩) j) at hj
        rw [mem_listSlice_iff hq0L hbL.2.2.2] at hj
        rcases hj with ⟨idx', hidx', hlo', _, heq⟩
        have hj_eq : r0Of a = j := by
          by_contra hne; exact hM.2.2.2.1 (r0Of a) j hne _ (List.getElem_mem hidx) (heq.symm ▸ List.getElem_mem hidx')
        subst hj_eq
        have hk_eq := nodup_getElem_inj (hM.2.1 (r0Of a)).1.2.1 hidx hidx' heq.symm
        omega
    have hvV : (M.horiz (r0Of a))[idx]'hidx ∈ M.vert (col ⟨0, h0lt⟩) :=
      (hM.2.2.2.2.2.2.2.2.2.2 (col ⟨0, h0lt⟩) (r0Of a) idx hidx).mpr ⟨by omega, by omega⟩
    have hvHb := ((hPr b).2.2.2.1 _ hvV).mp hvP
    have hab : a = b := by
      by_contra hne
      exact hM.2.2.2.1 (r0Of a) (r0Of b)
        (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [r0Of] at this; omega)))
        _ (List.getElem_mem hidx) hvHb
    exact ⟨by simp only [hidx_eq], hab⟩
  have hR_inter_P : ∀ (a b : Fin t) (v : ℕ), v ∈ R_ext a → v ∈ P b →
      v = (M.horiz (rLOf a))[M.qLo (col ⟨2 * k - 1, hLlt⟩) (rLOf a)]'(by
        have := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) (rLOf a); omega) ∧ a = b := by
    intro a b v hvR hvP
    have hbL := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) (rLOf a)
    have hlen := Nat.sub_lt (List.length_pos_of_ne_nil (hM.2.1 (rLOf a)).1.1) Nat.one_pos
    rw [mem_listSlice_iff (by omega) hlen] at hvR
    rcases hvR with ⟨idx, hidx, hidx_ge, _, rfl⟩
    have hv_sub := (hPr b).2.2.1 _ hvP
    have hvV : (M.horiz (rLOf a))[idx]'hidx ∈ M.vert (col ⟨2 * k - 1, hLlt⟩) := by
      rcases hv_sub with ⟨i, hi⟩ | ⟨j, hj⟩
      · dsimp only [Mesh.subMesh] at hi
        have hrng := (hM.2.2.2.2.2.2.2.2.2.2 ⟨(col ⟨0, h0lt⟩).1 + i.1, by omega⟩ (rLOf a) idx hidx).mp hi
        by_cases hil : (col ⟨0, h0lt⟩).1 + i.1 = (col ⟨2 * k - 1, hLlt⟩).1
        · have hfin : (⟨(col ⟨0, h0lt⟩).1 + i.1, by omega⟩ : Fin w) = col ⟨2 * k - 1, hLlt⟩ := Fin.ext hil
          rwa [hfin] at hi
        · have hlt0L := hcol_strict ⟨0, h0lt⟩ ⟨2 * k - 1, hLlt⟩ (by dsimp; omega)
          have hord := hM.2.2.2.2.2.2.1 (rLOf a) ⟨(col ⟨0, h0lt⟩).1 + i.1, by omega⟩ (col ⟨2 * k - 1, hLlt⟩)
            (by show (col ⟨0, h0lt⟩).1 + i.1 < (col ⟨2 * k - 1, hLlt⟩).1; omega)
          omega
      · dsimp only [Mesh.subMesh] at hj
        have hq0L : M.qLo (col ⟨0, h0lt⟩) j ≤ M.qHi (col ⟨2 * k - 1, hLlt⟩) j := by
          have := hM.2.2.2.2.2.2.1 j (col ⟨0, h0lt⟩) (col ⟨2 * k - 1, hLlt⟩) (hcol_strict ⟨0, h0lt⟩ ⟨2 * k - 1, hLlt⟩ (by dsimp; omega))
          have := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) j; have := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) j; omega
        have hbLj := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) j
        change (M.horiz (rLOf a))[idx]'hidx ∈ listSlice (M.horiz j) (M.qLo (col ⟨0, h0lt⟩) j) (M.qHi (col ⟨2 * k - 1, hLlt⟩) j) at hj
        rw [mem_listSlice_iff hq0L hbLj.2.2.2] at hj
        rcases hj with ⟨idx', hidx', _, hhi', heq⟩
        have hj_eq : rLOf a = j := by
          by_contra hne; exact hM.2.2.2.1 (rLOf a) j hne _ (List.getElem_mem hidx) (heq.symm ▸ List.getElem_mem hidx')
        subst hj_eq
        have hk_eq := nodup_getElem_inj (hM.2.1 (rLOf a)).1.2.1 hidx hidx' heq.symm
        exact (hM.2.2.2.2.2.2.2.2.2.2 (col ⟨2 * k - 1, hLlt⟩) (rLOf a) idx hidx).mpr ⟨hidx_ge, by omega⟩
    have hv_eq := ((hPr b).2.2.2.2.1 _ hvV).mp hvP
    have hvHb : (M.horiz (rLOf a))[idx]'hidx ∈ M.horiz (rLOf b) := by
      rw [hv_eq]; exact List.getElem_mem _
    have hab : a = b := by
      by_contra hne
      exact hM.2.2.2.1 (rLOf a) (rLOf b)
        (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [rLOf] at this; omega)))
        _ (List.getElem_mem hidx) hvHb
    subst hab
    exact ⟨hv_eq, rfl⟩
  have hL_disj_R : ∀ (a b : Fin t) (v : ℕ), v ∈ L_ext a → v ∉ R_ext b := by
    intro a b v hvL hvR
    have hb0 := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) (r0Of a)
    have hbL := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) (rLOf b)
    have hlen := Nat.sub_lt (List.length_pos_of_ne_nil (hM.2.1 (rLOf b)).1.1) Nat.one_pos
    rw [mem_listSlice_iff (Nat.zero_le _) (by omega)] at hvL
    rw [mem_listSlice_iff (by omega) hlen] at hvR
    rcases hvL with ⟨i₁, hi₁, _, hi₁h, rfl⟩
    rcases hvR with ⟨i₂, hi₂, hi₂l, _, heq⟩
    have hr : r0Of a = rLOf b := by
      by_contra hne; exact hM.2.2.2.1 (r0Of a) (rLOf b) hne _ (List.getElem_mem hi₁) (heq.symm ▸ List.getElem_mem hi₂)
    have hord := hM.2.2.2.2.2.2.1 (r0Of a) (col ⟨0, h0lt⟩) (col ⟨2 * k - 1, hLlt⟩)
      (hcol_strict ⟨0, h0lt⟩ ⟨2 * k - 1, hLlt⟩ (by dsimp; omega))
    have hi₂' : i₂ < (M.horiz (r0Of a)).length := hr ▸ hi₂
    have heq' : (M.horiz (r0Of a))[i₂]'hi₂' = (M.horiz (r0Of a))[i₁]'hi₁ := by
      have hcast : ∀ {r₁ r₂ : Fin (2 * t)} (he : r₁ = r₂) (h2 : i₂ < (M.horiz r₂).length),
          (M.horiz r₂)[i₂]'h2 = (M.horiz r₁)[i₂]'(he ▸ h2) := by
        intro _ _ he; subst he; intro _; rfl
      exact (hcast hr hi₂).symm.trans heq
    have hk_eq := nodup_getElem_inj (hM.2.1 (r0Of a)).1.2.1 hi₁ hi₂' heq'.symm
    rw [← hr] at hi₂l
    omega
  -- Combine `L_ext a`, `P a`, `R_ext a` into `S a`!
  have hS_props : ∀ a : Fin t,
      IsSimplePath G.adj (S a) ∧ (∀ v ∈ S a, v < G.n) ∧
      (∀ v, v ∈ S a ↔ v ∈ L_ext a ∨ v ∈ P a ∨ v ∈ R_ext a) := by
    intro a
    obtain ⟨hLP_p, _, hLP_l, hLP_m⟩ := simplePath_splice (hL_p a).1 (hPp a) (hL_p a).2 (hPr a).1
      (fun v h1 h2 => (hL_inter_P a a v h1 h2).1)
    obtain ⟨hS_p, _, _, hS_m⟩ := simplePath_splice hLP_p (hR_p a).1 (hLP_l.trans (hPr a).2.1) (hR_p a).2
      (fun v h1 h2 => ((hLP_m v).mp h1).elim (fun hL => absurd h2 (hL_disj_R a a v hL))
        (fun hP => (hR_inter_P a a v h2 hP).1))
    refine ⟨hS_p, fun v hv => ?_, fun v => by rw [hS_m, hLP_m, or_assoc]⟩
    rcases (hS_m v).mp hv with hLP | hR
    · rcases (hLP_m v).mp hLP with hL | hP
      · exact (hM.2.1 _).2 v (List.mem_of_mem_drop (List.mem_of_mem_take hL))
      · rcases (hPr a).2.2.1 v hP with ⟨i, hi⟩ | ⟨j, hj⟩
        · exact (hM.1 _).2 v hi
        · exact (hM.2.1 j).2 v (List.mem_of_mem_drop (List.mem_of_mem_take hj))
    · exact (hM.2.1 _).2 v (List.mem_of_mem_drop (List.mem_of_mem_take hR))
  have hS_disj : ∀ a b : Fin t, a ≠ b → ∀ v ∈ S a, v ∉ S b := by
    intro a b hne v hva hvb
    rcases ((hS_props a).2.2 v).mp hva with hLa | hPa | hRa <;>
    rcases ((hS_props b).2.2 v).mp hvb with hLb | hPb | hRb
    · exact hM.2.2.2.1 _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [r0Of] at this; omega)))
        v (List.mem_of_mem_drop (List.mem_of_mem_take hLa)) (List.mem_of_mem_drop (List.mem_of_mem_take hLb))
    · exact hne (hL_inter_P a b v hLa hPb).2
    · exact hL_disj_R a b v hLa hRb
    · exact hne (hL_inter_P b a v hLb hPa).2.symm
    · exact hPd a b hne v hPa hPb
    · exact hne (hR_inter_P b a v hRb hPa).2.symm
    · exact hL_disj_R b a v hLb hRa
    · exact hne (hR_inter_P a b v hRa hPb).2
    · exact hM.2.2.2.1 _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [rLOf] at this; omega)))
        v (List.mem_of_mem_drop (List.mem_of_mem_take hRa)) (List.mem_of_mem_drop (List.mem_of_mem_take hRb))
  -- Key properties of `S a`:
  -- (1) Every `S a` hits EVERY vertical path `M.vert i` (`i : Fin w`).
  have hS_hits : ∀ (a : Fin t) (i : Fin w), ∃ v ∈ S a, v ∈ M.vert i := by
    intro a i
    by_cases h1 : i.1 < (col ⟨0, h0lt⟩).1
    · have hb := hM.2.2.2.2.1 i (r0Of a)
      have hb0 := hM.2.2.2.2.1 (col ⟨0, h0lt⟩) (r0Of a)
      have hord := hM.2.2.2.2.2.2.1 (r0Of a) i (col ⟨0, h0lt⟩) h1
      refine ⟨(M.horiz (r0Of a))[M.qLo i (r0Of a)]'(by omega), ((hS_props a).2.2 _).mpr (Or.inl ?_),
        (hM.2.2.2.2.2.2.2.2.2.2 i (r0Of a) _ (by omega)).mpr ⟨le_rfl, hb.2.2.1⟩⟩
      exact (mem_listSlice_iff (Nat.zero_le _) (by omega)).mpr ⟨_, by omega, Nat.zero_le _, by omega, rfl⟩
    · by_cases h2 : i.1 ≤ (col ⟨2 * k - 1, hLlt⟩).1
      · obtain ⟨v, hvP, hvV⟩ := (hPr a).2.2.2.2.2.2.2 i (by omega) h2
        exact ⟨v, ((hS_props a).2.2 v).mpr (Or.inr (Or.inl hvP)), hvV⟩
      · have hb := hM.2.2.2.2.1 i (rLOf a)
        have hbL := hM.2.2.2.2.1 (col ⟨2 * k - 1, hLlt⟩) (rLOf a)
        have hord := hM.2.2.2.2.2.2.1 (rLOf a) (col ⟨2 * k - 1, hLlt⟩) i (by show (col ⟨2 * k - 1, hLlt⟩).1 < i.1; omega)
        have hlen := Nat.sub_lt (List.length_pos_of_ne_nil (hM.2.1 (rLOf a)).1.1) Nat.one_pos
        refine ⟨(M.horiz (rLOf a))[M.qLo i (rLOf a)]'(by omega), ((hS_props a).2.2 _).mpr (Or.inr (Or.inr ?_)),
          (hM.2.2.2.2.2.2.2.2.2.2 i (rLOf a) _ (by omega)).mpr ⟨le_rfl, hb.2.2.1⟩⟩
        exact (mem_listSlice_iff (by omega) hlen).mpr ⟨_, by omega, by omega, by omega, rfl⟩
  -- (2) `S (lab α)` contains `(M.vert (col α))[M.pLo (col α) t]` for EVERY `α : Fin (2 * k)`!
  have hS_at_col : ∀ α : Fin (2 * k),
      (M.vert (col α))[M.pLo (col α) ⟨t, by omega⟩]'(by have := hM.2.2.2.2.1 (col α) ⟨t, by omega⟩; omega) ∈
        S (lab α) := by
    intro α
    have hBα := hM.2.2.2.2.1 (col α) ⟨t, by omega⟩
    have hvV : (M.vert (col α))[M.pLo (col α) ⟨t, by omega⟩]'(by omega) ∈ M.vert (col α) := List.getElem_mem _
    have hvH : (M.vert (col α))[M.pLo (col α) ⟨t, by omega⟩]'(by omega) ∈ M.horiz ⟨t, by omega⟩ :=
      (hM.2.2.2.2.2.2.2.2.2.1 (col α) ⟨t, by omega⟩ _ (by omega)).mpr ⟨le_rfl, hBα.1⟩
    have hr_eq : (⟨jOf α + (lab α).1, by dsimp [jOf]; omega⟩ : Fin (2 * t)) = ⟨t, by omega⟩ :=
      Fin.ext (by dsimp [jOf]; omega)
    rw [(hS_props (lab α)).2.2]
    by_cases hlt : α.1 < 2 * k - 1
    · right; left
      have hvH' : (M.vert (col α))[M.pLo (col α) ⟨t, by omega⟩]'(by omega) ∈
          M.horiz ⟨jOf α + (lab α).1, by dsimp [jOf]; omega⟩ := by rw [hr_eq]; exact hvH
      exact (hPr (lab α)).2.2.2.2.2.2.1 α hlt _ hvV hvH'
    · right; right
      have hα_last : α = ⟨2 * k - 1, hLlt⟩ := Fin.ext (by dsimp; omega)
      subst hα_last
      rcases List.mem_iff_getElem.mp hvH with ⟨idx, hidx, heq⟩
      have hrng := (hM.2.2.2.2.2.2.2.2.2.2 (col ⟨2 * k - 1, hLlt⟩) ⟨t, by omega⟩ idx hidx).mp (heq.symm ▸ hvV)
      have hlen := Nat.sub_lt (List.length_pos_of_ne_nil (hM.2.1 ⟨t, by omega⟩).1.1) Nat.one_pos
      dsimp only [R_ext, rLOf]
      rw [hr_eq, mem_listSlice_iff (by omega) hlen]
      exact ⟨idx, hidx, hrng.1, by omega, heq⟩
  -- (3) NO `S a` contains ANY middle vertex of ANY `col α` (`α : Fin (2 * k)`)!
  have hS_no_mid : ∀ (a : Fin t) (α : Fin (2 * k)) (v : ℕ),
      M.IsMiddleVertexOn (by omega) (col α) v → v ∉ S a := by
    intro a α v hmid hvS
    have hvV := isMiddleVertexOn_mem_vert hmid
    rcases ((hS_props a).2.2 v).mp hvS with hL | hP | hR
    · exact isMiddleVertexOn_notMem_horiz hM hmid _ (List.mem_of_mem_drop (List.mem_of_mem_take hL))
    · by_cases hlt : α.1 < 2 * k - 1
      · exact isMiddleVertexOn_notMem_horiz hM hmid _ ((hPr a).2.2.2.2.2.1 α hlt v hvV hP)
      · have hα_last : α = ⟨2 * k - 1, hLlt⟩ := Fin.ext (by dsimp; omega)
        subst hα_last
        have heq := ((hPr a).2.2.2.2.1 v hvV).mp hP
        exact isMiddleVertexOn_notMem_horiz hM hmid _ (heq ▸ List.getElem_mem _)
    · exact isMiddleVertexOn_notMem_horiz hM hmid _ (List.mem_of_mem_drop (List.mem_of_mem_take hR))
  have hS_verts : ∀ (a : Fin t) (v : ℕ), v ∈ S a → v ∈ M.verts := by
    intro a v hvS
    rcases ((hS_props a).2.2 v).mp hvS with hL | hP | hR'
    · exact Or.inr ⟨_, List.mem_of_mem_drop (List.mem_of_mem_take hL)⟩
    · rcases (hPr a).2.2.1 v hP with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨_, hi⟩
      · exact Or.inr ⟨j, List.mem_of_mem_drop (List.mem_of_mem_take hj)⟩
    · exact Or.inr ⟨_, List.mem_of_mem_drop (List.mem_of_mem_take hR')⟩
  exact ⟨S, fun a => ⟨(hS_props a).1, (hS_props a).2.1, hS_verts a⟩, hS_disj, hS_hits, hS_at_col, hS_no_mid⟩

/-- Long-jumps branch of `[GSW, Lemma 4.3]`: given `k = t(t-1)/2` pairwise disjoint middle jumps
whose `2k` endpoint columns are `(t + 1)`-independent (listed in increasing order
`col_0 < … < col_{2k-1}` with `col_α + (t + 1) ≤ col_{α+1}`), uses `left_to_right_linkage` on each
submesh `[col_α, col_{α+1}]` to construct `t` disjoint horizontal paths `S_0, …, S_{t-1}` spanning
all `w` vertical paths and attaches the `k` jumps to form a `K_t`-model controlled by `M`. -/
private lemma kt_from_long_jumps {G : Graph} {w t : ℕ} (ht : 5 ≤ t)
    {M : Mesh w (2 * t)} (hM : M.IsMesh G)
    (k : ℕ) (hk_eq : k = t * (t - 1) / 2)
    (col : Fin (2 * k) → Fin w)
    (hcol_sep : ∀ (α : ℕ) (hα : α + 1 < 2 * k), (col ⟨α, by omega⟩).1 + (t + 1) ≤ (col ⟨α + 1, hα⟩).1)
    (mid : Fin (2 * k) → ℕ)
    (hmid_lt : ∀ α : Fin (2 * k), mid α < (M.vert (col α)).length)
    (hmid_rng : ∀ α : Fin (2 * k),
      M.pHi (col α) ⟨t - 1, by omega⟩ < mid α ∧ mid α < M.pLo (col α) ⟨t, by omega⟩)
    (eA eB : Fin k → Fin (2 * k))
    (hpair_bij : ∀ α : Fin (2 * k),
      (∃ e : Fin k, eA e = α ∨ eB e = α) ∧
      ∀ e₁ e₂ : Fin k, eA e₁ = α → eA e₂ = α → e₁ = e₂)
    (hpair_disj : ∀ e₁ e₂ : Fin k, eA e₁ ≠ eB e₂)
    (heB_inj : Function.Injective eB)
    (R : Fin k → List ℕ)
    (hR_path : ∀ e : Fin k, IsSimplePath G.adj (R e) ∧ ∀ v ∈ R e, v < G.n)
    (hR_inner : ∀ e : Fin k, ∀ v ∈ pathInner (R e), v ∉ M.verts)
    (hR_disj : ∀ e₁ e₂ : Fin k, e₁ ≠ e₂ → ∀ v ∈ R e₁, v ∉ R e₂)
    (hR_head : ∀ e : Fin k, (R e).head? = some ((M.vert (col (eA e)))[mid (eA e)]'(hmid_lt (eA e))))
    (hR_last : ∀ e : Fin k, (R e).getLast? = some ((M.vert (col (eB e)))[mid (eB e)]'(hmid_lt (eB e)))) :
    ∃ φ : MinorModel, φ.IsModel (completeGraph t) G ∧ IsControlledByMesh G (completeGraph t) M φ := by
  classical
  have hk_pos : 1 ≤ k := by
    have : 5 * 4 ≤ t * (t - 1) := Nat.mul_le_mul ht (by omega)
    omega
  have h0lt : 0 < 2 * k := by omega
  have hLlt : 2 * k - 1 < 2 * k := by omega
  have hcol_strict := long_jumps_col_strict col hcol_sep
  have hcol_inj : Function.Injective col := fun α β h => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
    · have := hcol_strict α β hlt; rw [h] at this; omega
    · have := hcol_strict β α hgt; rw [h] at this; omega
  have hw_ge_t : t ≤ w := by
    have h1 := hcol_sep 0 (by omega)
    have h2 := (col ⟨1, by omega⟩).2
    omega
  have hedges_len : (completeGraph t).edges.length = k :=
    (completeGraph_edges_length t).trans hk_eq.symm
  -- Pair each jump `e : Fin k` with edge `(edgeU e, edgeV e)` of `completeGraph t` (`edgeU e < edgeV e`).
  let edgeU : Fin k → Fin t := fun e =>
    ⟨((completeGraph t).edges[e.1]'(by omega)).1, by
      have := mem_completeGraph_edges_iff.mp (List.getElem_mem (by omega : e.1 < (completeGraph t).edges.length))
      omega⟩
  let edgeV : Fin k → Fin t := fun e =>
    ⟨((completeGraph t).edges[e.1]'(by omega)).2, by
      have := mem_completeGraph_edges_iff.mp (List.getElem_mem (by omega : e.1 < (completeGraph t).edges.length))
      exact this.2⟩
  -- Label each of the `2k` endpoint columns `α : Fin (2 * k)` by `lab α : Fin t`:
  -- `lab (eA e) = edgeU e`, `lab (eB e) = edgeV e`!
  let lab : Fin (2 * k) → Fin t := fun α =>
    if hA : ∃ e : Fin k, eA e = α then edgeU (Classical.choose hA)
    else if hB : ∃ e : Fin k, eB e = α then edgeV (Classical.choose hB)
    else ⟨0, by omega⟩
  have hlab_A : ∀ e : Fin k, lab (eA e) = edgeU e := fun e => by
    dsimp only [lab]
    have hA : ∃ e' : Fin k, eA e' = eA e := ⟨e, rfl⟩
    simp only [hA, ↓reduceDIte]
    have heq := (hpair_bij (eA e)).2 (Classical.choose hA) e (Classical.choose_spec hA) rfl
    rw [heq]
  have hlab_B : ∀ e : Fin k, lab (eB e) = edgeV e := fun e => by
    dsimp only [lab]
    have hna : ¬ ∃ e' : Fin k, eA e' = eB e := fun ⟨e', h⟩ => hpair_disj e' e h
    have hB : ∃ e' : Fin k, eB e' = eB e := ⟨e, rfl⟩
    simp only [hna, hB, ↓reduceDIte]
    rw [heB_inj (Classical.choose_spec hB)]
  -- Offset `jOf α = t - (lab α).1` (`1 ≤ jOf α ≤ t`), so `jOf α + (lab α).1 = t`!
  obtain ⟨S, hS_props, hS_disj, hS_hits, hS_at_col, hS_no_mid⟩ :=
    long_jumps_extend_horiz ht hk_pos hM col hcol_sep lab
  -- Define the middle tail `T α` on `M.vert (col α)` from `mid α` to `M.pLo (col α) t - 1`!
  let T : Fin (2 * k) → List ℕ := fun α =>
    listSlice (M.vert (col α)) (mid α) (M.pLo (col α) ⟨t, by omega⟩ - 1)
  have hT_mid : ∀ (α : Fin (2 * k)) (v : ℕ), v ∈ T α → M.IsMiddleVertexOn (by omega) (col α) v := by
    intro α v hv
    have hBα := hM.2.2.2.2.1 (col α) ⟨t, by omega⟩
    have hmr := hmid_rng α
    rw [mem_listSlice_iff (by omega) (by omega)] at hv
    rcases hv with ⟨idx, hidx, hl, hh, rfl⟩
    exact ⟨idx, hidx, by omega, by omega, rfl⟩
  have hT_conn : ∀ α : Fin (2 * k), G.IsConnectedSet {v | v ∈ T α} := fun α => by
    have hBα := hM.2.2.2.2.1 (col α) ⟨t, by omega⟩
    have hmr := hmid_rng α
    exact isConnectedSet_of_simplePath (isSimplePath_listSlice (hM.1 (col α)).1 (by omega) (by omega))
  -- Build the branch sets `B : Fin (completeGraph t).n → List ℕ`:
  -- `B a` = `S a` plus, for every jump `e : Fin k` with `edgeU e = a`, the bridge `T (eA e) ++ R e ++ T (eB e)`!
  let bridge : Fin k → List ℕ := fun e => T (eA e) ++ R e ++ T (eB e)
  let B : Fin (completeGraph t).n → List ℕ := fun a =>
    S a ++ ((List.finRange k).filter (fun e => decide (edgeU e = a))).flatMap bridge
  have hB_mem : ∀ (a : Fin t) (v : ℕ), v ∈ B a ↔ v ∈ S a ∨ ∃ e : Fin k, edgeU e = a ∧ v ∈ bridge e := by
    intro a v
    simp only [B, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hbridge_conn : ∀ e : Fin k, G.IsConnectedSet {v | v ∈ bridge e} := by
    intro e
    have hBA := hM.2.2.2.2.1 (col (eA e)) ⟨t, by omega⟩
    have hBB := hM.2.2.2.2.1 (col (eB e)) ⟨t, by omega⟩
    have hmrA := hmid_rng (eA e); have hmrB := hmid_rng (eB e)
    have hhead_R : (M.vert (col (eA e)))[mid (eA e)]'(hmid_lt (eA e)) ∈ R e := by
      have hne := (hR_path e).1.1; have hh := List.head?_eq_some_head hne
      rw [hR_head e, Option.some.injEq] at hh; exact hh ▸ List.head_mem hne
    have hlast_R : (M.vert (col (eB e)))[mid (eB e)]'(hmid_lt (eB e)) ∈ R e := by
      have hne := (hR_path e).1.1; have hl := List.getLast?_eq_getLast_of_ne_nil hne
      rw [hR_last e, Option.some.injEq] at hl; exact hl ▸ List.getLast_mem hne
    have hhead_TA : (M.vert (col (eA e)))[mid (eA e)]'(hmid_lt (eA e)) ∈ T (eA e) :=
      (mem_listSlice_iff (by omega) (by omega)).mpr ⟨mid (eA e), hmid_lt (eA e), le_rfl, by omega, rfl⟩
    have hlast_TB : (M.vert (col (eB e)))[mid (eB e)]'(hmid_lt (eB e)) ∈ T (eB e) :=
      (mem_listSlice_iff (by omega) (by omega)).mpr ⟨mid (eB e), hmid_lt (eB e), le_rfl, by omega, rfl⟩
    have h1 := isConnectedSet_append_of_inter (hT_conn (eA e)) (isConnectedSet_of_simplePath (hR_path e).1)
      hhead_TA hhead_R
    exact isConnectedSet_append_of_inter h1 (hT_conn (eB e)) (List.mem_append_right _ hlast_R) hlast_TB
  have hT_adj_S : ∀ α : Fin (2 * k),
      ∃ u ∈ T α, ∃ v ∈ S (lab α), G.adj.Adj u v := by
    intro α
    have hBα := hM.2.2.2.2.1 (col α) ⟨t, by omega⟩
    have hmr := hmid_rng α
    refine ⟨(M.vert (col α))[M.pLo (col α) ⟨t, by omega⟩ - 1]'(by omega),
      (mem_listSlice_iff (by omega) (by omega)).mpr ⟨_, by omega, by omega, le_rfl, rfl⟩,
      (M.vert (col α))[M.pLo (col α) ⟨t, by omega⟩]'(by omega), hS_at_col α, ?_⟩
    have hstep : (M.pLo (col α) ⟨t, by omega⟩ - 1) + 1 = M.pLo (col α) ⟨t, by omega⟩ := by omega
    simpa only [hstep] using (hM.1 (col α)).1.2.2 (M.pLo (col α) ⟨t, by omega⟩ - 1) (by omega)
  -- Check disjointness of `bridge e` with `S b` and with `bridge e'` (`e ≠ e'`).
  have hbridge_disj_S : ∀ (e : Fin k) (b : Fin t) (v : ℕ), v ∈ bridge e → v ∉ S b := by
    intro e b v hvb hvS
    simp only [bridge, List.mem_append] at hvb
    rcases hvb with (hTA | hR) | hTB
    · exact hS_no_mid b (eA e) v (hT_mid (eA e) v hTA) hvS
    · have hvM : v ∈ M.verts := (hS_props b).2.2 v hvS
      have hvEnd : v ∈ pathEnds (R e) := by
        by_contra hnot; exact hR_inner e v (mem_pathInner_of_not_end hR hnot) hvM
      rcases hvEnd with hhd | htl
      · rw [hR_head e, Option.some.injEq] at hhd; subst hhd
        exact hS_no_mid b (eA e) _ ⟨mid (eA e), hmid_lt (eA e), (hmid_rng (eA e)).1, (hmid_rng (eA e)).2, rfl⟩ hvS
      · rw [hR_last e, Option.some.injEq] at htl; subst htl
        exact hS_no_mid b (eB e) _ ⟨mid (eB e), hmid_lt (eB e), (hmid_rng (eB e)).1, (hmid_rng (eB e)).2, rfl⟩ hvS
    · exact hS_no_mid b (eB e) v (hT_mid (eB e) v hTB) hvS
  have hbridge_disj_bridge : ∀ (e₁ e₂ : Fin k), e₁ ≠ e₂ → ∀ v ∈ bridge e₁, v ∉ bridge e₂ := by
    intro e₁ e₂ hne v hv₁ hv₂
    have heA_ne : eA e₁ ≠ eA e₂ := fun h => hne ((hpair_bij (eA e₁)).2 e₁ e₂ rfl h.symm)
    have heB_ne : eB e₁ ≠ eB e₂ := fun h => hne (heB_inj h)
    have hR_not_T : ∀ (e : Fin k) (α : Fin (2 * k)) (u : ℕ),
        α ≠ eA e → α ≠ eB e → u ∈ R e → u ∉ T α := by
      intro e α u hnA hnB huR huT
      have hmid := hT_mid α u huT
      have huM : u ∈ M.verts := Or.inl ⟨col α, isMiddleVertexOn_mem_vert hmid⟩
      have huEnd : u ∈ pathEnds (R e) := by
        by_contra hnot; exact hR_inner e u (mem_pathInner_of_not_end huR hnot) huM
      rcases huEnd with hhd | htl
      · rw [hR_head e, Option.some.injEq] at hhd; subst hhd
        have hce := isMiddleVertexOn_unique_col hM hmid ⟨mid (eA e), hmid_lt (eA e), (hmid_rng (eA e)).1, (hmid_rng (eA e)).2, rfl⟩
        exact hnA (hcol_inj hce)
      · rw [hR_last e, Option.some.injEq] at htl; subst htl
        have hce := isMiddleVertexOn_unique_col hM hmid ⟨mid (eB e), hmid_lt (eB e), (hmid_rng (eB e)).1, (hmid_rng (eB e)).2, rfl⟩
        exact hnB (hcol_inj hce)
    simp only [bridge, List.mem_append] at hv₁ hv₂
    rcases hv₁ with (h1 | h1) | h1 <;> rcases hv₂ with (h2 | h2) | h2
    · exact hM.2.2.1 _ _ (fun h => heA_ne (hcol_inj h)) v (isMiddleVertexOn_mem_vert (hT_mid _ v h1)) (isMiddleVertexOn_mem_vert (hT_mid _ v h2))
    · exact hR_not_T e₂ (eA e₁) v heA_ne (hpair_disj e₁ e₂) h2 h1
    · exact hM.2.2.1 _ _ (fun h => hpair_disj e₁ e₂ (hcol_inj h)) v (isMiddleVertexOn_mem_vert (hT_mid _ v h1)) (isMiddleVertexOn_mem_vert (hT_mid _ v h2))
    · exact hR_not_T e₁ (eA e₂) v heA_ne.symm (hpair_disj e₂ e₁) h1 h2
    · exact hR_disj e₁ e₂ hne v h1 h2
    · exact hR_not_T e₁ (eB e₂) v (hpair_disj e₁ e₂).symm heB_ne.symm h1 h2
    · exact hM.2.2.1 _ _ (fun h => hpair_disj e₂ e₁ (hcol_inj h).symm) v (isMiddleVertexOn_mem_vert (hT_mid _ v h1)) (isMiddleVertexOn_mem_vert (hT_mid _ v h2))
    · exact hR_not_T e₂ (eB e₁) v (hpair_disj e₂ e₁).symm heB_ne h2 h1
    · exact hM.2.2.1 _ _ (fun h => heB_ne (hcol_inj h)) v (isMiddleVertexOn_mem_vert (hT_mid _ v h1)) (isMiddleVertexOn_mem_vert (hT_mid _ v h2))
  -- Build the `K_t` minor model via `exists_minorModel_of_branches`!
  have hres := exists_minorModel_of_branches (G := G) (completeGraph_isValid t) B ?_ ?_ ?_ ?_
  · rcases hres with ⟨φ, hφ, hφB⟩
    refine ⟨φ, hφ, controlled_of_hits_many_paths hφ hM (by dsimp [completeGraph]; omega) ?_⟩
    intro x hx
    left
    refine ⟨Finset.univ, by simp [completeGraph]; omega, fun i _ => ?_⟩
    obtain ⟨v, hvS, hvV⟩ := hS_hits ⟨x, hx⟩ i
    exact ⟨v, by rw [hφB ⟨x, hx⟩]; exact (hB_mem ⟨x, hx⟩ v).mpr (Or.inl hvS), hvV⟩
  · intro a v hv
    rcases (hB_mem a v).mp hv with hS | ⟨e, _, hbr⟩
    · exact (hS_props a).2.1 v hS
    · simp only [bridge, List.mem_append] at hbr
      rcases hbr with (hTA | hR) | hTB
      · exact (hM.1 _).2 v (isMiddleVertexOn_mem_vert (hT_mid _ v hTA))
      · exact (hR_path e).2 v hR
      · exact (hM.1 _).2 v (isMiddleVertexOn_mem_vert (hT_mid _ v hTB))
  · intro a
    -- Induction over any list `L : List (Fin k)` of bridges with `edgeU e = a`!
    have hattach : ∀ L : List (Fin k), (∀ e ∈ L, edgeU e = a) →
        G.IsConnectedSet {v | v ∈ S a ++ L.flatMap bridge} := by
      intro L
      induction L with
      | nil => intro _; simpa using isConnectedSet_of_simplePath (hS_props a).1
      | cons e es ih =>
        intro hall
        have heq_set : {v | v ∈ S a ++ (e :: es).flatMap bridge} =
            {v | v ∈ (S a ++ es.flatMap bridge) ++ bridge e} := by
          ext v; simp only [Set.mem_ofPred_eq, List.flatMap_cons, List.mem_append]
          exact ⟨fun h => h.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim Or.inr (fun h3 => Or.inl (Or.inr h3))),
            fun h => h.elim (fun h1 => h1.elim Or.inl (fun h3 => Or.inr (Or.inr h3))) (fun h2 => Or.inr (Or.inl h2))⟩
        rw [heq_set]
        obtain ⟨u, huT, v, hvS, hadj⟩ := hT_adj_S (eA e)
        rw [hlab_A e, hall e (List.mem_cons_self ..)] at hvS
        exact isConnectedSet_append_of_adj (ih (fun e' he' => hall e' (List.mem_cons_of_mem _ he')))
          (hbridge_conn e) (List.mem_append_left _ hvS)
          (List.mem_append_left _ (List.mem_append_left _ huT)) hadj.symm
    exact hattach _ (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
  · intro a b hne
    rw [Set.disjoint_left]
    intro v hva hvb
    rcases (hB_mem a v).mp hva with hSa | ⟨e₁, he₁, hbr₁⟩ <;>
    rcases (hB_mem b v).mp hvb with hSb | ⟨e₂, he₂, hbr₂⟩
    · exact hS_disj a b hne v hSa hSb
    · exact hbridge_disj_S e₂ a v hbr₂ hSa
    · exact hbridge_disj_S e₁ b v hbr₁ hSb
    · exact hbridge_disj_bridge e₁ e₂ (fun h => hne (he₁.symm.trans (h ▸ he₂))) v hbr₁ hbr₂
  · intro j
    have he := mem_completeGraph_edges_iff.mp (List.getElem_mem j.2)
    have h1 : ((completeGraph t).edge j).1 < t := by dsimp [Graph.edge]; omega
    have h2 : ((completeGraph t).edge j).2 < t := he.2
    have hj : j.1 < (completeGraph t).edges.length := j.2
    let e : Fin k := ⟨j.1, by omega⟩
    have heU : edgeU e = ⟨((completeGraph t).edge j).1, h1⟩ := Fin.ext rfl
    have heV : edgeV e = ⟨((completeGraph t).edge j).2, h2⟩ := Fin.ext rfl
    obtain ⟨u, huT, v, hvS, hadj⟩ := hT_adj_S (eB e)
    rw [hlab_B e, heV] at hvS
    refine ⟨h1, h2, u, (hB_mem _ u).mpr (Or.inr ⟨e, heU, List.mem_append_right _ huT⟩),
      v, (hB_mem _ v).mpr (Or.inl hvS), hadj⟩


/-- **Lemma 4.3 (`[GSW]`, `KtFromJumps`):**
Let `t ≥ 5`, let `M` be a `(w × 2t)`-mesh in `G`, and let `ℛ` be a set of `t ^ 3 - 2` pairwise
vertex-disjoint middle jumps over `M` with pairwise independent endpoints (so no two distinct
endpoints of jumps in `ℛ` lie on the same or adjacent vertical paths of `M`). Then `G` contains a
`K_t`-minor model controlled by `M`. -/
public theorem kt_from_jumps {G : Graph} {w t : ℕ} (ht : 5 ≤ t)
    {M : Mesh w (2 * t)} (hM : M.IsMesh G)
    {ℛ : Finset (List ℕ)} (hcard : ℛ.card = t ^ 3 - 2)
    (hjumps : ∀ R ∈ ℛ, IsMiddleJump G (by omega) M R)
    (hdisj : PairwiseDisjointPaths ℛ)
    (hind : HasIndepMiddleEndpoints (by omega) M ℛ) :
    ∃ φ : MinorModel, φ.IsModel (completeGraph t) G ∧ IsControlledByMesh G (completeGraph t) M φ := by
  classical
  -- Extract for each `R ∈ ℛ` its sorted endpoint columns `lo < hi` (`lo + 2 ≤ hi`), oriented copy
  -- `R'` from `lo` to `hi`, and middle-vertex indices `mLo, mHi`.
  have hex_jump : ∀ R : {R // R ∈ ℛ},
      ∃ (lo hi : Fin w) (mLo mHi : ℕ) (hmLo : mLo < (M.vert lo).length) (hmHi : mHi < (M.vert hi).length)
        (R' : List ℕ),
        lo.1 + 2 ≤ hi.1 ∧
        M.pHi lo ⟨t - 1, by omega⟩ < mLo ∧ mLo < M.pLo lo ⟨t, by omega⟩ ∧
        M.pHi hi ⟨t - 1, by omega⟩ < mHi ∧ mHi < M.pLo hi ⟨t, by omega⟩ ∧
        (R' = R.1 ∨ R' = R.1.reverse) ∧
        IsSimplePath G.adj R' ∧ (∀ v ∈ R', v < G.n) ∧
        (∀ v ∈ pathInner R', v ∉ M.verts) ∧
        R'.head? = some ((M.vert lo)[mLo]'hmLo) ∧
        R'.getLast? = some ((M.vert hi)[mHi]'hmHi) := by
    intro ⟨R, hR⟩
    obtain ⟨hRp, hRlt, hRin, u, v, hhd, htl, _, i, j, hsep, ⟨ku, hku, hulo, huhi, hequ⟩,
      ⟨kv, hkv, hvlo, hvhi, heqv⟩⟩ := hjumps R hR
    subst hequ; subst heqv
    rcases hsep with hij | hji
    · exact ⟨i, j, ku, kv, hku, hkv, R, hij, hulo, huhi, hvlo, hvhi, Or.inl rfl, hRp, hRlt, hRin, hhd, htl⟩
    · refine ⟨j, i, kv, ku, hkv, hku, R.reverse, hji, hvlo, hvhi, hulo, huhi, Or.inr rfl,
        isSimplePath_reverse' hRp, fun x hx => hRlt x (List.mem_reverse.mp hx),
        fun x hx => hRin x (mem_pathInner_reverse hRp.2.1 hx),
        by rw [List.head?_reverse, htl], by rw [List.getLast?_reverse, hhd]⟩
  choose jLo jHi mLo mHi hmLo hmHi jR' hlo_hi hmLo_lo hmLo_hi hmHi_lo hmHi_hi
    hjR'_eq hjR'_p hjR'_lt hjR'_in hjR'_hd hjR'_tl using hex_jump
  -- Map each `R ∈ ℛ` to its interval `toInt R := ⟨(jLo R).1, (jHi R).1⟩`.
  let toInt : {R // R ∈ ℛ} → IntInterval := fun R => ⟨(jLo R).1, (jHi R).1⟩
  have hmem_ends_R : ∀ (R : {R // R ∈ ℛ}),
      (M.vert (jLo R))[mLo R]'(hmLo R) ∈ pathEnds R.1 ∧
      (M.vert (jHi R))[mHi R]'(hmHi R) ∈ pathEnds R.1 := fun R => by
    have hh := hjR'_hd R
    have htl := hjR'_tl R
    rcases hjR'_eq R with h | h
    · rw [h] at hh htl
      exact ⟨Or.inl hh, Or.inr htl⟩
    · rw [h, List.head?_reverse] at hh
      rw [h, List.getLast?_reverse] at htl
      exact ⟨Or.inr hh, Or.inl htl⟩
  have h2ind_R : ∀ (R₁ R₂ : {R // R ∈ ℛ}), R₁ ≠ R₂ →
      ((jLo R₁).1 + 2 ≤ (jLo R₂).1 ∨ (jLo R₂).1 + 2 ≤ (jLo R₁).1) ∧
      ((jLo R₁).1 + 2 ≤ (jHi R₂).1 ∨ (jHi R₂).1 + 2 ≤ (jLo R₁).1) ∧
      ((jHi R₁).1 + 2 ≤ (jLo R₂).1 ∨ (jLo R₂).1 + 2 ≤ (jHi R₁).1) ∧
      ((jHi R₁).1 + 2 ≤ (jHi R₂).1 ∨ (jHi R₂).1 + 2 ≤ (jHi R₁).1) := by
    intro R₁ R₂ hne
    have hne' : R₁.1 ≠ R₂.1 := fun h => hne (Subtype.ext h)
    have hm1L : M.IsMiddleVertexOn (by omega) (jLo R₁) _ := ⟨mLo R₁, hmLo R₁, hmLo_lo R₁, hmLo_hi R₁, rfl⟩
    have hm1H : M.IsMiddleVertexOn (by omega) (jHi R₁) _ := ⟨mHi R₁, hmHi R₁, hmHi_lo R₁, hmHi_hi R₁, rfl⟩
    have hm2L : M.IsMiddleVertexOn (by omega) (jLo R₂) _ := ⟨mLo R₂, hmLo R₂, hmLo_lo R₂, hmLo_hi R₂, rfl⟩
    have hm2H : M.IsMiddleVertexOn (by omega) (jHi R₂) _ := ⟨mHi R₂, hmHi R₂, hmHi_lo R₂, hmHi_hi R₂, rfl⟩
    exact ⟨hind R₁.1 R₁.2 R₂.1 R₂.2 hne' _ (hmem_ends_R R₁).1 _ (hmem_ends_R R₂).1 _ _ hm1L hm2L,
           hind R₁.1 R₁.2 R₂.1 R₂.2 hne' _ (hmem_ends_R R₁).1 _ (hmem_ends_R R₂).2 _ _ hm1L hm2H,
           hind R₁.1 R₁.2 R₂.1 R₂.2 hne' _ (hmem_ends_R R₁).2 _ (hmem_ends_R R₂).1 _ _ hm1H hm2L,
           hind R₁.1 R₁.2 R₂.1 R₂.2 hne' _ (hmem_ends_R R₁).2 _ (hmem_ends_R R₂).2 _ _ hm1H hm2H⟩
  have htoInt_inj : Function.Injective toInt := fun R₁ R₂ h => by
    by_contra hne
    have hlo_eq : (jLo R₁).1 = (jLo R₂).1 := congrArg IntInterval.lo h
    rcases (h2ind_R R₁ R₂ hne).1 with h1 | h1 <;> omega
  let ℐ : Finset IntInterval := Finset.univ.image toInt
  have hℐ_card : ℐ.card = t ^ 3 - 2 := by
    rw [Finset.card_image_of_injective _ htoInt_inj, Finset.card_univ, Fintype.card_coe, hcard]
  have hℐ_ind : IsDIndependent 2 ℐ := by
    intro I₁ hI₁ I₂ hI₂ hne
    rcases Finset.mem_image.mp hI₁ with ⟨R₁, _, rfl⟩
    rcases Finset.mem_image.mp hI₂ with ⟨R₂, _, rfl⟩
    exact h2ind_R R₁ R₂ (fun h => hne (congrArg toInt h))
  -- Split `ℐ` into short intervals (`hi ≤ lo + t`) and long intervals (`lo + t + 1 ≤ hi`).
  let ℐ_short := ℐ.filter (fun I => I.hi ≤ I.lo + t)
  let ℐ_long := ℐ.filter (fun I => ¬ (I.hi ≤ I.lo + t))
  have hsplit_card : ℐ_short.card + ℐ_long.card = t ^ 3 - 2 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hun : ℐ_short ∪ ℐ_long = ℐ := by
      ext I; simp only [ℐ_short, ℐ_long, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; by_cases hc : I.hi ≤ I.lo + t
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
    rw [hun, hℐ_card]
  -- Drop from `ℐ_short` the at most `2` intervals touching column `0` or `w - 1`.
  let ℐ_short' := ℐ_short.filter (fun I => 0 < I.lo ∧ I.hi + 1 < w)
  have hshort'_card : ℐ_short.card ≤ ℐ_short'.card + 2 := by
    let B0 := ℐ_short.filter (fun I => I.lo = 0)
    let Bw := ℐ_short.filter (fun I => I.hi + 1 = w)
    have hB0 : B0.card ≤ 1 := Finset.card_le_one.mpr fun I₁ hI₁ I₂ hI₂ => by
      by_contra hne
      have h1 := (Finset.mem_filter.mp hI₁).2; have h2 := (Finset.mem_filter.mp hI₂).2
      have hd := hℐ_ind I₁ (Finset.filter_subset _ _ (Finset.mem_filter.mp hI₁).1)
        I₂ (Finset.filter_subset _ _ (Finset.mem_filter.mp hI₂).1) hne
      rcases hd.1 with h | h <;> omega
    have hBw : Bw.card ≤ 1 := Finset.card_le_one.mpr fun I₁ hI₁ I₂ hI₂ => by
      by_contra hne
      have h1 := (Finset.mem_filter.mp hI₁).2; have h2 := (Finset.mem_filter.mp hI₂).2
      have hd := hℐ_ind I₁ (Finset.filter_subset _ _ (Finset.mem_filter.mp hI₁).1)
        I₂ (Finset.filter_subset _ _ (Finset.mem_filter.mp hI₂).1) hne
      rcases hd.2.2.2 with h | h <;> omega
    have hsub : ℐ_short ⊆ ℐ_short' ∪ B0 ∪ Bw := by
      intro I hI
      rcases Finset.mem_image.mp (Finset.filter_subset _ _ hI) with ⟨R, _, rfl⟩
      have hhi_lt : (jHi R).1 < w := (jHi R).2
      by_cases h0 : (jLo R).1 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, h0⟩))
      · by_cases hw1 : (jHi R).1 + 1 = w
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, hw1⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hI, by dsimp [toInt]; omega, by dsimp [toInt]; omega⟩))
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (ℐ_short' ∪ B0) Bw
    have hc3 := Finset.card_union_le ℐ_short' B0
    omega
  -- Parameters for the two cases:
  -- Short: `c' = max ((t - 3) * (t - 4) / 2) 2`, `ℓ = t` (`3 * c' + 1 ≥ t` for all `t ≥ 5`!).
  -- Long: `k = t * (t - 1) / 2`, `d = t + 1`.
  set c' := max ((t - 3) * (t - 4) / 2) 2 with hc'_def
  set k := t * (t - 1) / 2 with hk_def
  have h3c'_ge : t ≤ 3 * c' + 1 := by
    by_cases ht5 : t = 5
    · subst ht5; simp [hc'_def]
    · have ht6 : 6 ≤ t := by omega
      have hmul : (t - 3) * 2 ≤ (t - 3) * (t - 4) := Nat.mul_le_mul_left (t - 3) (by omega)
      have : t - 3 ≤ (t - 3) * (t - 4) / 2 := by omega
      omega
  -- Arithmetic pigeonhole: either `ℐ_short'` meets Lemma 4.4 or `ℐ_long` meets Lemma 4.5!
  have hor : t * (c' - 1) + 2 ≤ 2 * ℐ_short'.card ∨ (3 * (t + 1) - 1) * (k - 1) + 2 ≤ 2 * ℐ_long.card := by
    by_contra hboth
    push Not at hboth
    have hsum : 2 * (t ^ 3 - 2) ≤ t * (c' - 1) + (3 * (t + 1) - 1) * (k - 1) + 6 := by omega
    by_cases ht5 : t = 5
    · subst ht5
      have hc'v : c' = 2 := by simp [hc'_def]
      have hkv : k = 10 := by simp [hk_def]
      rw [hc'v, hkv] at hsum; omega
    · have ht6 : 6 ≤ t := by omega
      have hge2 : 2 ≤ (t - 3) * (t - 4) / 2 := by
        have : 3 * 2 ≤ (t - 3) * (t - 4) := Nat.mul_le_mul (by omega) (by omega); omega
      have hc'v : c' = (t - 3) * (t - 4) / 2 := by rw [hc'_def]; omega
      have heven1 : 2 ∣ (t - 3) * (t - 4) := by
        rcases Nat.even_or_odd (t - 3) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (t - 4), by rw [hr]; ring⟩
        · have : t - 4 = 2 * r := by omega
          exact ⟨(t - 3) * r, by rw [this]; ring⟩
      have heven2 : 2 ∣ t * (t - 1) := by
        rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (t - 1), by rw [hr]; ring⟩
        · have : t - 1 = 2 * r := by omega
          exact ⟨t * r, by rw [this]; ring⟩
      have h2c' : 2 * c' = (t - 3) * (t - 4) := by rw [hc'v]; exact Nat.mul_div_cancel' heven1
      have h2k : 2 * k = t * (t - 1) := by rw [hk_def]; exact Nat.mul_div_cancel' heven2
      -- Compare `4 * (t^3 - 2)` against `2 * t * (c' - 1) + 2 * (3*t + 2) * (k - 1) + 12` in `ℤ`!
      have hsum_z : (4 * ((t : ℤ) ^ 3 - 2)) ≤
          (t : ℤ) * ((2 * (c' : ℤ)) - 2) + (3 * (t : ℤ) + 2) * ((2 * (k : ℤ)) - 2) + 12 := by
        have h1 : (2 * (t ^ 3 - 2) : ℕ) ≤ t * (c' - 1) + (3 * (t + 1) - 1) * (k - 1) + 6 := hsum
        have hc'1 : 1 ≤ c' := by omega
        have hk1 : 1 ≤ k := by have : 6 * 5 ≤ t * (t - 1) := Nat.mul_le_mul (by omega) (by omega); omega
        have ht3 : 2 ≤ t ^ 3 := by
          have : 6 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left ht6 3; omega
        zify [ht3, hc'1, hk1] at h1
        have h31 : ((3 * (t + 1) - 1 : ℕ) : ℤ) = 3 * (t : ℤ) + 2 := by omega
        rw [h31] at h1
        linarith only [h1]
      have h2c'_z : 2 * (c' : ℤ) = ((t : ℤ) - 3) * ((t : ℤ) - 4) := by
        have h1 : ((2 * c' : ℕ) : ℤ) = (((t - 3) * (t - 4) : ℕ) : ℤ) := congrArg Nat.cast h2c'
        have ht3 : 3 ≤ t := by omega
        have ht4 : 4 ≤ t := by omega
        zify [ht3, ht4] at h1; exact h1
      have h2k_z : 2 * (k : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
        have h1 : ((2 * k : ℕ) : ℤ) = ((t * (t - 1) : ℕ) : ℤ) := congrArg Nat.cast h2k
        have ht1 : 1 ≤ t := by omega
        zify [ht1] at h1; exact h1
      rw [h2c'_z, h2k_z] at hsum_z
      have ht_z : (6 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht6
      have hdiff : (4 * ((t : ℤ) ^ 3 - 2)) -
          ((t : ℤ) * (((t : ℤ) - 3) * ((t : ℤ) - 4) - 2) +
            (3 * (t : ℤ) + 2) * ((t : ℤ) * ((t : ℤ) - 1) - 2) + 12) =
          8 * (t : ℤ) ^ 2 - 2 * (t : ℤ) - 16 := by ring
      have hpos : (0 : ℤ) < 8 * (t : ℤ) ^ 2 - 2 * (t : ℤ) - 16 := by nlinarith only [ht_z]
      linarith only [hsum_z, hdiff, hpos]
  -- Helper: recover the unique jump `R ∈ ℛ` for any `I ∈ ℐ`.
  have hinv_I : ∀ I : IntInterval, I ∈ ℐ → ∃ R : {R // R ∈ ℛ}, toInt R = I := fun I hI => by
    rcases Finset.mem_image.mp hI with ⟨R, _, hR⟩; exact ⟨R, hR⟩
  rcases hor with hshort_ok | hlong_ok
  · -- **Case 1: Short jumps → Lemma 4.4 → `kt_from_short_jumps`!**
    have hshort'_sub : ℐ_short' ⊆ ℐ := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hshort'_ind : IsDIndependent 2 ℐ_short' := fun A hA B hB => hℐ_ind A (hshort'_sub hA) B (hshort'_sub hB)
    have hshort'_len : ∀ I ∈ ℐ_short', I.lo + 2 ≤ I.hi ∧ I.hi ≤ I.lo + t := by
      intro I hI
      have h1 := (Finset.mem_filter.mp (Finset.filter_subset _ _ hI)).2
      rcases Finset.mem_image.mp (hshort'_sub hI) with ⟨R, _, rfl⟩
      exact ⟨hlo_hi R, h1⟩
    obtain ⟨ℐ', hℐ'_sub, hℐ'_card, hℐ'_disj⟩ := disjoint_short_intervals (k := c') (ℓ := t)
      (by omega) (by omega) hshort'_ind hshort'_len hshort_ok
    -- Sort `ℐ'` by `IntInterval.lo` (`Finset.sort` on `lo`)!
    let L_lo : Finset ℕ := ℐ'.image IntInterval.lo
    have hlo_inj_on : Set.InjOn IntInterval.lo ℐ' := fun A hA B hB h => by
      by_contra hne
      rcases (hℐ_ind A (hshort'_sub (hℐ'_sub hA)) B (hshort'_sub (hℐ'_sub hB)) hne).1 with h1 | h1 <;> omega
    have hL_card : L_lo.card = c' := by rw [Finset.card_image_of_injOn hlo_inj_on, hℐ'_card]
    let iso := L_lo.orderIsoOfFin hL_card
    have hex_I : ∀ α : Fin c', ∃ I ∈ ℐ', I.lo = (iso α).1 := fun α => by
      rcases Finset.mem_image.mp (iso α).2 with ⟨I, hI, heq⟩; exact ⟨I, hI, heq⟩
    choose Iα hIα_mem hIα_lo using hex_I
    choose Rα hRα_eq using fun α : Fin c' => hinv_I (Iα α) (hshort'_sub (hℐ'_sub (hIα_mem α)))
    have hIα_eq : ∀ α : Fin c', (jLo (Rα α)).1 = (Iα α).lo ∧ (jHi (Rα α)).1 = (Iα α).hi := fun α =>
      ⟨congrArg IntInterval.lo (hRα_eq α), congrArg IntInterval.hi (hRα_eq α)⟩
    have hIα_lt : ∀ α β : Fin c', α.1 < β.1 → (Iα α).lo < (Iα β).lo := fun α β hlt => by
      rw [hIα_lo α, hIα_lo β]; exact iso.strictMono hlt
    have hsep_α : ∀ (α : ℕ) (hα : α + 1 < c'), (Iα ⟨α, by omega⟩).hi + 2 ≤ (Iα ⟨α + 1, hα⟩).lo := by
      intro α hα
      have hne : Iα ⟨α, by omega⟩ ≠ Iα ⟨α + 1, hα⟩ := fun h => by
        have := hIα_lt ⟨α, by omega⟩ ⟨α + 1, hα⟩ (by dsimp; omega); rw [h] at this; omega
      have hdj := hℐ'_disj _ (hIα_mem ⟨α, by omega⟩) _ (hIα_mem ⟨α + 1, hα⟩) hne
      have hind2 := hℐ_ind _ (hshort'_sub (hℐ'_sub (hIα_mem ⟨α, by omega⟩)))
        _ (hshort'_sub (hℐ'_sub (hIα_mem ⟨α + 1, hα⟩))) hne
      have hlt := hIα_lt ⟨α, by omega⟩ ⟨α + 1, hα⟩ (by dsimp; omega)
      have hs₁ := hshort'_len _ (hℐ'_sub (hIα_mem ⟨α, by omega⟩))
      have hs₂ := hshort'_len _ (hℐ'_sub (hIα_mem ⟨α + 1, hα⟩))
      rcases hdj with h1 | h1
      · rcases hind2.2.2.1 with h2 | h2 <;> omega
      · omega
    have hRα_ne : ∀ α₁ α₂ : Fin c', α₁ ≠ α₂ → (Rα α₁).1 ≠ (Rα α₂).1 := fun α₁ α₂ hne heq => by
      have hsub : Rα α₁ = Rα α₂ := Subtype.ext heq
      have hIeq : Iα α₁ = Iα α₂ := (hRα_eq α₁).symm.trans ((congrArg toInt hsub).trans (hRα_eq α₂))
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hIα_lt α₁ α₂ hlt; rw [hIeq] at this; omega
      · have := hIα_lt α₂ α₁ hgt; rw [hIeq] at this; omega
    refine kt_from_short_jumps ht (by omega) h3c'_ge (by omega) hM
      (fun α => jLo (Rα α)) (fun α => jHi (Rα α))
      (by rw [(hIα_eq ⟨0, by omega⟩).1]; exact (Finset.mem_filter.mp (hℐ'_sub (hIα_mem ⟨0, by omega⟩))).2.1)
      (fun α => hlo_hi (Rα α))
      (fun α hα => by
        rw [(hIα_eq ⟨α, by omega⟩).2, (hIα_eq ⟨α + 1, hα⟩).1]
        exact hsep_α α hα)
      (by rw [(hIα_eq ⟨c' - 1, by omega⟩).2]; exact (Finset.mem_filter.mp (hℐ'_sub (hIα_mem ⟨c' - 1, by omega⟩))).2.2)
      (fun α => jR' (Rα α))
      (fun α => ⟨hjR'_p (Rα α), hjR'_lt (Rα α)⟩)
      (fun α => hjR'_in (Rα α))
      (fun α₁ α₂ hne v hv₁ hv₂ => by
        have hm₁ : v ∈ (Rα α₁).1 := by
          rcases hjR'_eq (Rα α₁) with h | h <;> rw [h] at hv₁
          · exact hv₁
          · exact List.mem_reverse.mp hv₁
        have hm₂ : v ∈ (Rα α₂).1 := by
          rcases hjR'_eq (Rα α₂) with h | h <;> rw [h] at hv₂
          · exact hv₂
          · exact List.mem_reverse.mp hv₂
        exact hdisj _ (Rα α₁).2 _ (Rα α₂).2 (hRα_ne α₁ α₂ hne) v hm₁ hm₂)
      (fun α => mLo (Rα α)) (fun α => mHi (Rα α))
      (fun α => hmLo (Rα α))
      (fun α => hmHi (Rα α))
      (fun α => ⟨hmLo_lo (Rα α), hmLo_hi (Rα α)⟩)
      (fun α => ⟨hmHi_lo (Rα α), hmHi_hi (Rα α)⟩)
      (fun α => hjR'_hd (Rα α))
      (fun α => hjR'_tl (Rα α))
  · -- **Case 2: Long jumps → Lemma 4.5 → `kt_from_long_jumps`!**
    have hk_pos : 1 ≤ k := by have : 5 * 4 ≤ t * (t - 1) := Nat.mul_le_mul ht (by omega); omega
    have hlong_sub : ℐ_long ⊆ ℐ := Finset.filter_subset _ _
    have hlong_ind : IsDIndependent 2 ℐ_long := fun A hA B hB => hℐ_ind A (hlong_sub hA) B (hlong_sub hB)
    have hlong_len : ∀ I ∈ ℐ_long, I.lo + (t + 1) ≤ I.hi := fun I hI => by
      have h1 := (Finset.mem_filter.mp hI).2; omega
    obtain ⟨ℐ', hℐ'_sub, hℐ'_card, hℐ'_ind⟩ := d_independent_intervals (k := k) (d := t + 1)
      hk_pos (by omega) hlong_ind (fun I hI => by have := hlong_len I hI; omega) hlong_ok
    -- Enumerate `ℐ'` as `Ie : Fin k → IntInterval`, and collect all `2k` endpoints in `E_cols : Finset ℕ`.
    let isoI := ℐ'.equivFinOfCardEq hℐ'_card
    let Ie : Fin k → IntInterval := fun e => (isoI.symm e).1
    have hIe_mem : ∀ e : Fin k, Ie e ∈ ℐ' := fun e => (isoI.symm e).2
    have hIe_inj : Function.Injective Ie := fun e₁ e₂ h =>
      isoI.symm.injective (Subtype.ext h)
    choose Re hRe_eq using fun e : Fin k => hinv_I (Ie e) (hlong_sub (hℐ'_sub (hIe_mem e)))
    have hIe_eq : ∀ e : Fin k, (jLo (Re e)).1 = (Ie e).lo ∧ (jHi (Re e)).1 = (Ie e).hi := fun e =>
      ⟨congrArg IntInterval.lo (hRe_eq e), congrArg IntInterval.hi (hRe_eq e)⟩
    -- All `2k` endpoint columns are pairwise at distance `≥ t + 1`!
    let E_lo : Finset ℕ := Finset.univ.image (fun e : Fin k => (Ie e).lo)
    let E_hi : Finset ℕ := Finset.univ.image (fun e : Fin k => (Ie e).hi)
    let E_cols : Finset ℕ := E_lo ∪ E_hi
    have hlo_inj : Function.Injective (fun e : Fin k => (Ie e).lo) := fun e₁ e₂ h => by
      dsimp only at h
      by_contra hne
      rcases (hℐ'_ind _ (hIe_mem e₁) _ (hIe_mem e₂) (fun he => hne (hIe_inj he))).1 with h1 | h1 <;> omega
    have hhi_inj : Function.Injective (fun e : Fin k => (Ie e).hi) := fun e₁ e₂ h => by
      dsimp only at h
      by_contra hne
      rcases (hℐ'_ind _ (hIe_mem e₁) _ (hIe_mem e₂) (fun he => hne (hIe_inj he))).2.2.2 with h1 | h1 <;> omega
    have hE_disj : Disjoint E_lo E_hi := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨e₂, _, heq⟩
      by_cases h : e₁ = e₂
      · subst h; have := hlong_len _ (hℐ'_sub (hIe_mem e₁)); omega
      · rcases (hℐ'_ind _ (hIe_mem e₁) _ (hIe_mem e₂) (fun he => h (hIe_inj he))).2.1 with h1 | h1 <;> omega
    have hE_card : E_cols.card = 2 * k := by
      rw [Finset.card_union_of_disjoint hE_disj, Finset.card_image_of_injective _ hlo_inj,
        Finset.card_image_of_injective _ hhi_inj]
      simp; omega
    have hE_sep : ∀ x ∈ E_cols, ∀ y ∈ E_cols, x < y → x + (t + 1) ≤ y := by
      intro x hx y hy hlt
      rw [Finset.mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rcases Finset.mem_image.mp hx with ⟨e₁, _, rfl⟩; rcases Finset.mem_image.mp hy with ⟨e₂, _, rfl⟩
        have hne : e₁ ≠ e₂ := fun h => by subst h; omega
        rcases (hℐ'_ind _ (hIe_mem e₁) _ (hIe_mem e₂) (fun he => hne (hIe_inj he))).1 with h1 | h1 <;> omega
      · rcases Finset.mem_image.mp hx with ⟨e₁, _, rfl⟩; rcases Finset.mem_image.mp hy with ⟨e₂, _, rfl⟩
        by_cases h : e₁ = e₂
        · subst h; exact hlong_len _ (hℐ'_sub (hIe_mem e₁))
        · rcases (hℐ'_ind _ (hIe_mem e₁) _ (hIe_mem e₂) (fun he => h (hIe_inj he))).2.1 with h1 | h1 <;> omega
      · rcases Finset.mem_image.mp hx with ⟨e₁, _, rfl⟩; rcases Finset.mem_image.mp hy with ⟨e₂, _, rfl⟩
        by_cases h : e₁ = e₂
        · subst h; have := hlong_len _ (hℐ'_sub (hIe_mem e₁)); omega
        · rcases (hℐ'_ind _ (hIe_mem e₁) _ (hIe_mem e₂) (fun he => h (hIe_inj he))).2.2.1 with h1 | h1 <;> omega
      · rcases Finset.mem_image.mp hx with ⟨e₁, _, rfl⟩; rcases Finset.mem_image.mp hy with ⟨e₂, _, rfl⟩
        have hne : e₁ ≠ e₂ := fun h => by subst h; omega
        rcases (hℐ'_ind _ (hIe_mem e₁) _ (hIe_mem e₂) (fun he => hne (hIe_inj he))).2.2.2 with h1 | h1 <;> omega
    have hE_lt_w : ∀ x ∈ E_cols, x < w := by
      intro x hx; rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; rw [← (hIe_eq e).1]; exact (jLo (Re e)).2
      · rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; rw [← (hIe_eq e).2]; exact (jHi (Re e)).2
    -- Sort `E_cols` into `col : Fin (2 * k) → Fin w` via `orderIsoOfFin`!
    let isoE := E_cols.orderIsoOfFin hE_card
    let col : Fin (2 * k) → Fin w := fun α => ⟨(isoE α).1, hE_lt_w _ (isoE α).2⟩
    let eA : Fin k → Fin (2 * k) := fun e => isoE.symm ⟨(Ie e).lo, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩
    let eB : Fin k → Fin (2 * k) := fun e => isoE.symm ⟨(Ie e).hi, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩
    have hcol_eA : ∀ e : Fin k, col (eA e) = jLo (Re e) := fun e => by
      apply Fin.ext; dsimp [col, eA]; rw [isoE.apply_symm_apply]; exact (hIe_eq e).1.symm
    have hcol_eB : ∀ e : Fin k, col (eB e) = jHi (Re e) := fun e => by
      apply Fin.ext; dsimp [col, eB]; rw [isoE.apply_symm_apply]; exact (hIe_eq e).2.symm
    have heA_inj : Function.Injective eA := fun e₁ e₂ h => by
      have := congrArg (fun α => (isoE α).1) h
      dsimp [eA] at this; rw [isoE.apply_symm_apply, isoE.apply_symm_apply] at this
      exact hlo_inj this
    have heB_inj : Function.Injective eB := fun e₁ e₂ h => by
      have := congrArg (fun α => (isoE α).1) h
      dsimp [eB] at this; rw [isoE.apply_symm_apply, isoE.apply_symm_apply] at this
      exact hhi_inj this
    have hpair_disj : ∀ e₁ e₂ : Fin k, eA e₁ ≠ eB e₂ := fun e₁ e₂ h => by
      have heq := congrArg (fun α => (isoE α).1) h
      dsimp only [eA, eB] at heq
      rw [isoE.apply_symm_apply, isoE.apply_symm_apply] at heq
      dsimp only at heq
      have hmem2 : (Ie e₁).lo ∈ E_hi := by rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e₂)
      exact Finset.disjoint_left.mp hE_disj (Finset.mem_image_of_mem _ (Finset.mem_univ e₁)) hmem2
    have hpair_bij : ∀ α : Fin (2 * k), (∃ e : Fin k, eA e = α ∨ eB e = α) ∧
        ∀ e₁ e₂ : Fin k, eA e₁ = α → eA e₂ = α → e₁ = e₂ := by
      intro α
      refine ⟨?_, fun e₁ e₂ h₁ h₂ => heA_inj (h₁.trans h₂.symm)⟩
      rcases Finset.mem_union.mp (isoE α).2 with h | h
      · rcases Finset.mem_image.mp h with ⟨e, _, he⟩
        exact ⟨e, Or.inl (isoE.injective (Subtype.ext (by dsimp [eA]; rw [isoE.apply_symm_apply]; exact he)))⟩
      · rcases Finset.mem_image.mp h with ⟨e, _, he⟩
        exact ⟨e, Or.inr (isoE.injective (Subtype.ext (by dsimp [eB]; rw [isoE.apply_symm_apply]; exact he)))⟩
    -- Define `mid α` for every `α : Fin (2 * k)` via `eA` / `eB`!
    let mid : Fin (2 * k) → ℕ := fun α =>
      if hA : ∃ e : Fin k, eA e = α then mLo (Re (Classical.choose hA))
      else if hB : ∃ e : Fin k, eB e = α then mHi (Re (Classical.choose hB))
      else 0
    have hmid_eA : ∀ e : Fin k, mid (eA e) = mLo (Re e) := fun e => by
      dsimp only [mid]
      have hA : ∃ e' : Fin k, eA e' = eA e := ⟨e, rfl⟩
      simp only [hA, ↓reduceDIte]
      rw [heA_inj (Classical.choose_spec hA)]
    have hmid_eB : ∀ e : Fin k, mid (eB e) = mHi (Re e) := fun e => by
      dsimp only [mid]
      have hna : ¬ ∃ e' : Fin k, eA e' = eB e := fun ⟨e', h⟩ => hpair_disj e' e h
      have hB : ∃ e' : Fin k, eB e' = eB e := ⟨e, rfl⟩
      simp only [hna, hB, ↓reduceDIte]
      rw [heB_inj (Classical.choose_spec hB)]
    have hmid_lt : ∀ α : Fin (2 * k), mid α < (M.vert (col α)).length := fun α => by
      rcases (hpair_bij α).1 with ⟨e, rfl | rfl⟩
      · rw [hmid_eA e, hcol_eA e]; exact hmLo (Re e)
      · rw [hmid_eB e, hcol_eB e]; exact hmHi (Re e)
    have hmid_rng : ∀ α : Fin (2 * k),
        M.pHi (col α) ⟨t - 1, by omega⟩ < mid α ∧ mid α < M.pLo (col α) ⟨t, by omega⟩ := fun α => by
      rcases (hpair_bij α).1 with ⟨e, rfl | rfl⟩
      · rw [hmid_eA e, hcol_eA e]; exact ⟨hmLo_lo (Re e), hmLo_hi (Re e)⟩
      · rw [hmid_eB e, hcol_eB e]; exact ⟨hmHi_lo (Re e), hmHi_hi (Re e)⟩
    have hRe_ne : ∀ e₁ e₂ : Fin k, e₁ ≠ e₂ → (Re e₁).1 ≠ (Re e₂).1 := fun e₁ e₂ hne heq =>
      hne (hIe_inj ((hRe_eq e₁).symm.trans ((congrArg toInt (Subtype.ext heq)).trans (hRe_eq e₂))))
    refine kt_from_long_jumps ht hM k hk_def col
      (fun α hα => hE_sep _ (isoE ⟨α, by omega⟩).2 _ (isoE ⟨α + 1, hα⟩).2
        (isoE.strictMono (by show α < α + 1; omega)))
      mid hmid_lt hmid_rng eA eB hpair_bij hpair_disj heB_inj
      (fun e => jR' (Re e))
      (fun e => ⟨hjR'_p (Re e), hjR'_lt (Re e)⟩)
      (fun e => hjR'_in (Re e))
      (fun e₁ e₂ hne v hv₁ hv₂ => by
        have hm₁ : v ∈ (Re e₁).1 := by
          rcases hjR'_eq (Re e₁) with h | h <;> rw [h] at hv₁
          · exact hv₁
          · exact List.mem_reverse.mp hv₁
        have hm₂ : v ∈ (Re e₂).1 := by
          rcases hjR'_eq (Re e₂) with h | h <;> rw [h] at hv₂
          · exact hv₂
          · exact List.mem_reverse.mp hv₂
        exact hdisj _ (Re e₁).2 _ (Re e₂).2 (hRe_ne e₁ e₂ hne) v hm₁ hm₂)
      (fun e => by
        rw [hjR'_hd (Re e)]
        congr 1
        have hcast : ∀ {i₁ i₂ : Fin w} (hi : i₁ = i₂) {m₁ m₂ : ℕ} (hm : m₁ = m₂) (hlt : m₁ < (M.vert i₁).length),
            (M.vert i₁)[m₁]'hlt = (M.vert i₂)[m₂]'(hi ▸ hm ▸ hlt) := by
          intro _ _ hi _ _ hm; subst hi; subst hm; intro _; rfl
        exact hcast (hcol_eA e).symm (hmid_eA e).symm (hmLo (Re e)))
      (fun e => by
        rw [hjR'_tl (Re e)]
        congr 1
        have hcast : ∀ {i₁ i₂ : Fin w} (hi : i₁ = i₂) {m₁ m₂ : ℕ} (hm : m₁ = m₂) (hlt : m₁ < (M.vert i₁).length),
            (M.vert i₁)[m₁]'hlt = (M.vert i₂)[m₂]'(hi ▸ hm ▸ hlt) := by
          intro _ _ hi _ _ hm; subst hi; subst hm; intro _; rfl
        exact hcast (hcol_eB e).symm (hmid_eB e).symm (hmHi (Re e)))

end Wall

end MinorDecomp
