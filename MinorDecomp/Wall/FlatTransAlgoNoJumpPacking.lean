module

public import MinorDecomp.Wall.FlatTransDisj
public import MinorDecomp.Wall.FlatTransAlgoConsecutiveFamily
import MinorDecomp.Wall.JumpsClique
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# Excluding the packing outcome in the inner graph

The forest program needs the negative linkage case. In GSW
Lemma 7.1, an independent family of `p³` column jumps would give a clique
minor. This file exposes that part of `OrthTransData.jump_elim`: extend
jumps inside their endpoint columns to the transaction paths, then apply
the mesh clique lemma. The argument applies to every surviving subsequence,
as required for both passes of jump elimination.
-/

namespace MinorDecomp.Wall

private lemma cycle_adj_rot'' {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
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

private lemma path_adj_step' {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) (k : ℕ) (hk : k + 1 < P.verts.length) :
    G.adj.Adj (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) := by
  have he : k < P.edges.length := by have := hP.2.2.1; omega
  obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 ⟨k, he⟩
  rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
      List.getD_eq_getElem _ _ hk] at hj
  have hne : P.verts[k]'(by omega) ≠ P.verts[k + 1]'hk := fun h => by
    have := (hP.2.1.getElem_inj_iff).mp h; omega
  exact ⟨hne, G.edge ⟨P.edges[k]'he, hm⟩, List.getElem_mem hm, hj⟩

/-- Shortest simple path along a simple path `L` from `u ∈ L` to the first vertex of `L` meeting
a nonempty target set `T` (`∃ t ∈ L, t ∈ T`): every vertex strictly before the last lies outside `T`. -/
private lemma path_to_first_hit {G : Graph} {L : List ℕ} {T : Set ℕ}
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
  · -- Either some `t ∈ T` appears at index `> iu`, or some `t ∈ T` appears at index `< iu`.
    rcases hT with ⟨t0, ht0L, ht0T⟩
    rcases List.mem_iff_getElem.mp ht0L with ⟨it0, hit0, rfl⟩
    have hne : it0 ≠ iu := fun h => huT (h ▸ ht0T)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Walk backward from `iu` to the LARGEST `j < iu` with `L[j] ∈ T`!
      let S : Finset ℕ := (Finset.range iu).filter fun j => ∃ hj : j < L.length, L[j]'hj ∈ T
      have hSne : S.Nonempty := ⟨it0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hit0, ht0T⟩⟩
      let j := S.max' hSne
      have hj_mem := Finset.max'_mem S hSne
      have hj_lt : j < iu := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
      have hj_T : L[j]'(by omega) ∈ T := (Finset.mem_filter.mp hj_mem).2.choose_spec
      let R : List ℕ := List.ofFn fun d : Fin (iu - j + 1) => L[iu - d.1]'(by omega)
      refine ⟨R, ⟨List.ne_nil_of_length_pos (by simp [R]), ?_, ?_⟩, ?_, ⟨L[j]'(by omega), hj_T, ?_⟩, ?_, ?_⟩
      · rw [show R = _ from rfl, List.nodup_ofFn]; intro a b hab
        have := (hL.2.1.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
      · intro k hk; simp only [R, List.length_ofFn] at hk
        simp only [R, List.getElem_ofFn]
        have := (hL.2.2 (iu - (k + 1)) (by omega)).symm
        have hidx : iu - (k + 1) + 1 = iu - k := by omega
        simpa only [hidx] using this
      · rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by simp [R])),
            List.head_eq_getElem_zero]; simp [R]
      · rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by simp [R])),
            List.getLast_eq_getElem]; simp only [R, List.length_ofFn, List.getElem_ofFn]
        congr 2; omega
      · intro x hx; simp only [R, List.mem_ofFn] at hx; rcases hx with ⟨d, rfl⟩; exact List.getElem_mem _
      · intro k hk hmem
        simp only [R, List.length_ofFn] at hk
        simp only [R, List.getElem_ofFn] at hmem
        by_cases hk0 : k = 0
        · subst hk0; exact huT (by simpa using hmem)
        · have hinS : iu - k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hmem⟩
          have := Finset.le_max' S (iu - k) hinS; omega
    · -- Walk forward from `iu` to the SMALLEST `j > iu` with `L[j] ∈ T`!
      have hex : ∃ j, iu < j ∧ ∃ hj : j < L.length, L[j]'hj ∈ T := ⟨it0, hgt, hit0, ht0T⟩
      let j := Nat.find hex
      obtain ⟨hj_gt, hj_lt, hj_T⟩ := Nat.find_spec hex
      let R : List ℕ := List.ofFn fun d : Fin (j - iu + 1) => L[iu + d.1]'(by omega)
      refine ⟨R, ⟨List.ne_nil_of_length_pos (by simp [R]), ?_, ?_⟩, ?_, ⟨L[j]'hj_lt, hj_T, ?_⟩, ?_, ?_⟩
      · rw [show R = _ from rfl, List.nodup_ofFn]; intro a b hab
        have := (hL.2.1.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
      · intro k hk; simp only [R, List.length_ofFn] at hk
        simp only [R, List.getElem_ofFn]
        have := hL.2.2 (iu + k) (by omega)
        have hidx : iu + (k + 1) = iu + k + 1 := by omega
        simpa only [hidx] using this
      · rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by simp [R])),
            List.head_eq_getElem_zero]; simp [R]
      · rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by simp [R])),
            List.getLast_eq_getElem]; simp only [R, List.length_ofFn, List.getElem_ofFn]
        congr 2; omega
      · intro x hx; simp only [R, List.mem_ofFn] at hx; rcases hx with ⟨d, rfl⟩; exact List.getElem_mem _
      · intro k hk hmem
        simp only [R, List.length_ofFn] at hk
        simp only [R, List.getElem_ofFn] at hmem
        by_cases hk0 : k = 0
        · subst hk0; exact huT (by simpa using hmem)
        · exact Nat.find_min hex (show iu + k < j by omega) ⟨by omega, by omega, hmem⟩

private lemma simplePath_splice_list {G : Graph} {A B : List ℕ} {z : ℕ}
    (hA : IsSimplePath G.adj A) (hB : IsSimplePath G.adj B)
    (hAl : A.getLast? = some z) (hBh : B.head? = some z)
    (hinter : ∀ v ∈ A, v ∈ B → v = z) :
    IsSimplePath G.adj (A ++ B.tail) ∧
    (A ++ B.tail).head? = A.head? ∧
    (A ++ B.tail).getLast? = B.getLast? ∧
    (∀ v, v ∈ A ++ B.tail ↔ v ∈ A ∨ v ∈ B) := by
  cases B with
  | nil => simp at hBh
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hBh
    subst hBh
    simp only [List.tail_cons]
    have ha_in_A : a ∈ A := by
      rw [List.getLast?_eq_some_iff] at hAl; rcases hAl with ⟨l, rfl⟩; simp
    have hmem : ∀ v, v ∈ A ++ t ↔ v ∈ A ∨ v ∈ a :: t := fun v => by
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | (rfl | h))
        · exact Or.inl h
        · exact Or.inl ha_in_A
        · exact Or.inr h
    refine ⟨⟨by simp [hA.1], ?_, ?_⟩, ?_, ?_, hmem⟩
    · rw [List.nodup_append]
      refine ⟨hA.2.1, (List.nodup_cons.mp hB.2.1).2, fun x hx y hy heq => ?_⟩
      subst heq
      have hxa : x = a := hinter x hx (List.mem_cons_of_mem _ hy)
      subst hxa; exact (List.nodup_cons.mp hB.2.1).1 hy
    · intro i hi
      rw [List.length_append] at hi
      by_cases h1 : i + 1 < A.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hA.2.2 i h1
      · by_cases h2 : i + 1 = A.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hAi : A[i]'(by omega) = a := by
            have := List.getLast?_eq_getLast_of_ne_nil hA.1
            rw [this] at hAl
            rw [← Option.some.inj hAl, List.getLast_eq_getElem]; congr 1; omega
          have h0 : i + 1 - A.length = 0 := by omega
          simp only [hAi, h0]
          exact hB.2.2 0 (by simp; omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hstep := hB.2.2 (i - A.length + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at hstep
          have h1' : i + 1 - A.length = i - A.length + 1 := by omega
          simpa only [h1'] using hstep
    · cases A with
      | nil => exact (hA.1 rfl).elim
      | cons x xs => rfl
    · cases t with
      | nil => simpa using hAl
      | cons b t' => simp [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b t')]

private lemma isSimplePath_reverse_list {G : Graph} {L : List ℕ} (h : IsSimplePath G.adj L) :
    IsSimplePath G.adj L.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr h.1, List.nodup_reverse.mpr h.2.1, fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h2 := (h.2.2 (L.length - 1 - (i + 1)) (by omega)).symm
  have hidx : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  simpa only [hidx] using h2

private lemma mem_pathInner_iff_list {α : Type*} [DecidableEq α] {L : List α} {u v x : α}
    (hnd : L.Nodup) (hu : L.head? = some u) (hv : L.getLast? = some v) :
    x ∈ pathInner L ↔ x ∈ L ∧ x ≠ u ∧ x ≠ v := by
  unfold pathInner
  cases L with
  | nil => simp at hu
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.nodup_cons] at hnd
    simp only [List.tail_cons, List.mem_cons]
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hv; subst hv; simp
    | cons b t' =>
      have hlast : (a :: b :: t').getLast? = (b :: t').getLast? := rfl
      rw [hlast] at hv
      have hne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hdrop : (b :: t').dropLast ++ [v] = b :: t' := by
        have := List.dropLast_append_getLast hne
        have hgl : (b :: t').getLast hne = v := by
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at hv; exact Option.some.inj hv
        rwa [hgl] at this
      have hnd_t := hnd.2
      rw [← hdrop, List.nodup_append] at hnd_t
      constructor
      · intro hx
        have hxt : x ∈ b :: t' := by rw [← hdrop]; exact List.mem_append_left _ hx
        exact ⟨Or.inr hxt, fun h => hnd.1 (h ▸ hxt), fun h => hnd_t.2.2 x hx v (List.mem_singleton_self _) h⟩
      · rintro ⟨rfl | hxt, hxu, hxv⟩
        · exact (hxu rfl).elim
        · rw [← hdrop, List.mem_append, List.mem_singleton] at hxt
          rcases hxt with h | rfl
          · exact h
          · exact (hxv rfl).elim

public section

/-- The packing branch in the proof of GSW Lemma 7.1 is impossible
in a `K_p`-minor-free cylinder, for every subsequence of inner columns. -/
theorem OrthTransData.flatInner_no_jump_packing {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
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
  intro r0 CI0 V0 G0 𝒢 hverts w_sub f hf_sm ℛ hℛ_card hℛ_jumps hℛ_disj hℛ_ind
  have hmem𝒢 : ∀ (i : Fin w) (u : V0), u ∈ (𝒢 i).verts ↔ u.1.1 ∈ D.innerHVerts i := by
    exact hverts
  have hL2 : 2 ≤ (D.ringCyc r0).verts.length := by
    have h0 := D.hc_bounds r0 ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r0 ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r0 (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  -- Basic properties of `ring0Arc q`: simple path in `S.graph`, inside `C 0 ⊆ CI0`, pairwise disjoint!
  have harc_bounds : ∀ q : Fin (2 * w),
      let hi := if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1
      D.cLo r0 q ≤ D.cHi r0 q ∧ D.cHi r0 q ≤ hi ∧ hi < (D.ringCyc r0).verts.length := by
    intro q hi
    have hb := D.hc_bounds r0 q
    dsimp only [hi]; split_ifs with h
    · have hs' := D.hc_strict r0 (show q < ⟨q.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
      have hb2 := D.hc_bounds r0 ⟨q.1 + 1, h⟩; omega
    · omega
  have harc_mem : ∀ (q : Fin (2 * w)) (v : ℕ), v ∈ D.ring0Arc q ↔
      ∃ t, D.cLo r0 q ≤ t ∧
        t ≤ (if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) ∧
        ∃ ht : t < ((D.ringCyc r0).verts.rotate (D.rot r0)).length,
          ((D.ringCyc r0).verts.rotate (D.rot r0))[t]'ht = v := by
    intro q v
    unfold OrthTransData.ring0Arc
    simp only [List.mem_ofFn]
    have hb := harc_bounds q
    dsimp only [r0] at hb ⊢
    constructor
    · rintro ⟨⟨d, hd⟩, rfl⟩
      split_ifs at hb hd ⊢
      · exact ⟨D.cLo ⟨0, hs⟩ q + d, by omega, by omega, by rw [List.length_rotate]; omega, rfl⟩
      · exact ⟨D.cLo ⟨0, hs⟩ q + d, by omega, by omega, by rw [List.length_rotate]; omega, rfl⟩
    · rintro ⟨t, h1, h2, ht, rfl⟩
      refine ⟨⟨t - D.cLo ⟨0, hs⟩ q, by split_ifs at hb h2 ⊢ <;> omega⟩, ?_⟩
      dsimp only; congr 1; omega
  have harc_path : ∀ q : Fin (2 * w), IsSimplePath S.graph.adj (D.ring0Arc q) := by
    intro q
    have hb := harc_bounds q
    dsimp only [r0] at hb
    have hrc := D.hringCyc_isCycle r0
    have hnd_rot : ((D.ringCyc r0).verts.rotate (D.rot r0)).Nodup := List.nodup_rotate.mpr hrc.2.2.1
    refine ⟨List.ne_nil_of_length_pos (by simp [OrthTransData.ring0Arc]), ?_, ?_⟩
    · unfold OrthTransData.ring0Arc; rw [List.nodup_ofFn]; intro a b hab
      have := (hnd_rot.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
    · intro k hk
      simp only [OrthTransData.ring0Arc, List.length_ofFn] at hk
      simp only [OrthTransData.ring0Arc, List.getElem_ofFn]
      have h1 := cycle_adj_rot'' hrc hL2 (D.rot r0) (D.cLo r0 q + k)
      have hm1 : (D.cLo r0 q + k) % (D.ringCyc r0).verts.length = D.cLo r0 q + k :=
        Nat.mod_eq_of_lt (by dsimp only [r0]; split_ifs at hb hk <;> omega)
      have hm2 : (D.cLo r0 q + k + 1) % (D.ringCyc r0).verts.length = D.cLo r0 q + (k + 1) := by
        rw [Nat.mod_eq_of_lt (by dsimp only [r0]; split_ifs at hb hk <;> omega)]; omega
      simpa only [hm1, hm2] using h1
  have harc_C0 : ∀ (q : Fin (2 * w)) (v : ℕ), v ∈ D.ring0Arc q → v ∈ (C r0).verts := fun q v hv => by
    rcases (harc_mem q v).mp hv with ⟨_, _, _, ht, rfl⟩
    exact (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  -- `Pin i := pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)`
  let Pin : Fin w → List ℕ := fun i =>
    (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
      (by have := D.hxy_ord i r0; omega) (D.hxy_ord i r0).2.2.2.2).verts
  have hPin_path : ∀ i : Fin w, IsSimplePath S.graph.adj (Pin i) := fun i => by
    have hp := pathSlice_isPathIn (D.hpO_path i).1
      (by have := D.hxy_ord i r0; omega : D.xLo i r0 ≤ D.yHi i r0) (D.hxy_ord i r0).2.2.2.2
    refine ⟨hp.1, hp.2.1, fun k hk => path_adj_step' hp k hk⟩
  have hPin_CI0 : ∀ (i : Fin w) (v : ℕ), v ∈ Pin i → v ∈ CI0.verts := fun i v hv => by
    rcases (pathSlice_verts_mem _ _ v).mp hv with ⟨k, h1, h2, hk, rfl⟩
    exact D.hxy_closedInner i r0 k hk ⟨h1, h2⟩
  have hPin_lt : ∀ (i : Fin w) (v : ℕ), v ∈ Pin i → v < S.graph.n := fun i v hv => by
    rcases (pathSlice_verts_mem _ _ v).mp hv with ⟨k, _, _, hk, rfl⟩
    exact (D.hpO_path i).1.2.2.2.1 _ (List.getElem_mem hk)
  have hPin_inter_C0 : ∀ (i : Fin w) (v : ℕ), v ∈ Pin i → v ∈ (C r0).verts →
      v ∈ D.ring0Arc ⟨i.1, by omega⟩ ∨ v ∈ D.ring0Arc ⟨2 * w - 1 - i.1, by omega⟩ := by
    intro i v hv hvC
    rcases (pathSlice_verts_mem _ _ v).mp hv with ⟨k, _, _, hk, rfl⟩
    rcases (D.hxy_mem_C i r0 k hk).mp hvC with hX | hY
    · left
      obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_X r0 i _).mp ⟨k, hX.1, hX.2, hk, rfl⟩
      have hb := harc_bounds ⟨i.1, by omega⟩
      exact (harc_mem ⟨i.1, by omega⟩ _).mpr ⟨t, ht1, by omega, htlt, heq⟩
    · right
      obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_Y r0 i _).mp ⟨k, hY.1, hY.2, hk, rfl⟩
      have hb := harc_bounds ⟨2 * w - 1 - i.1, by omega⟩
      exact (harc_mem ⟨2 * w - 1 - i.1, by omega⟩ _).mpr ⟨t, ht1, by omega, htlt, heq⟩
  -- Every vertex of `D.innerHVerts i` lies in `CI0.verts` and is `< S.graph.n`!
  have hH_CI0 : ∀ (i : Fin w) (v : ℕ), v ∈ D.innerHVerts i → v ∈ CI0.verts ∧ v < S.graph.n := by
    intro i v hv
    rcases hv with hP | hX | hY
    · exact ⟨hPin_CI0 i v hP, hPin_lt i v hP⟩
    · exact ⟨Or.inr (harc_C0 _ v hX), (hN.grounded r0).1.2.2.2.2.1 v (harc_C0 _ v hX)⟩
    · exact ⟨Or.inr (harc_C0 _ v hY), (hN.grounded r0).1.2.2.2.2.1 v (harc_C0 _ v hY)⟩
  have hH_disj_set : ∀ i₁ i₂ : Fin w, i₁ ≠ i₂ →
      ∀ v ∈ D.innerHVerts i₁, v ∉ D.innerHVerts i₂ := by
    intro i₁ i₂ hne v hv
    exact (ft_innerHVerts_disj_col D i₁ i₂ hne v hv).2
  have hq_pos : 1 ≤ p ^ 3 := by
    have : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
    omega
  have hw_sub_pos : 0 < w_sub := by
    have hne : ℛ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨J, hJ⟩ := hne
    obtain ⟨_, _, _, k₁, _, _, _, _⟩ := hℛ_jumps J hJ
    exact Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ k₁))
  -- Pick a subset `ℛ₀ ⊆ ℛ` of size `p ^ 3 - 2`!
  have hsub_ex : ∃ ℛ₀ ⊆ ℛ, ℛ₀.card = p ^ 3 - 2 :=
    Finset.exists_subset_card_eq (by rw [hℛ_card]; omega)
  obtain ⟨ℛ₀, hℛ₀_sub, hℛ₀_card⟩ := hsub_ex
  let M := D.toMesh (r₀ := 0) (p := p) (by omega) (by omega) hw_sub_pos f hf_sm
  obtain ⟨hM_is, hM_mid, hM_horiz_out⟩ := D.toMesh_isMesh hCyl (r₀ := 0) (p := p) (by omega) (by omega) hw_sub_pos f hf_sm
  -- For each `J ∈ ℛ₀`, extend `J` inside its two endpoint graphs `H (f k₁)` and `H (f k₂)` to `Pin (f k₁)` and `Pin (f k₂)`!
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
      simp only [Jn, List.length_map] at ht
      simp only [Jn, List.getElem_map]
      exact hJs.2.2 t ht
    have hJn_hd : Jn.head? = some u.1.1 := by simp [Jn, List.head?_map, hJhd]
    have hJn_tl : Jn.getLast? = some v.1.1 := by simp [Jn, List.getLast?_map, hJtl]
    have hJn_CI0 : ∀ x ∈ Jn, x ∈ CI0.verts ∧ x < S.graph.n := by
      intro x hx; simp only [Jn, List.mem_map] at hx
      rcases hx with ⟨a, _, rfl⟩; exact ⟨a.2, a.1.2⟩
    have hJn_in_out : ∀ x ∈ pathInner Jn, ∀ k : Fin w_sub, x ∉ D.innerHVerts (f k) := by
      intro x hx k hxk
      have hx_in : x ∈ Jn ∧ x ≠ u.1.1 ∧ x ≠ v.1.1 := (mem_pathInner_iff_list hJn_p.2.1 hJn_hd hJn_tl).mp hx
      rcases List.mem_map.mp hx_in.1 with ⟨a, haJ, rfl⟩
      have ha_in : a ∈ pathInner J := (mem_pathInner_iff_list hJs.2.1 hJhd hJtl).mpr
        ⟨haJ, fun h => hx_in.2.1 (congrArg (fun z : V0 => z.1.1) h),
              fun h => hx_in.2.2 (congrArg (fun z : V0 => z.1.1) h)⟩
      exact hJin a ha_in (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (hmem𝒢 _ _).mpr hxk⟩)
    -- Helper: route from any `a ∈ D.innerHVerts (f k)` inside `D.innerHVerts (f k)` to `Pin (f k)`!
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
            have hb := harc_bounds ⟨(f k).1, by omega⟩
            exact (harc_mem ⟨(f k).1, by omega⟩ _).mpr ⟨t, ht1, by omega, htlt, heq⟩
          obtain ⟨E, hEp, hEh, ⟨b, hb, hEt⟩, hEsub, hEfree⟩ :=
            path_to_first_hit (T := {x | x ∈ Pin (f k)}) (harc_path ⟨(f k).1, by omega⟩) hX hhit
          exact ⟨E, hEp, hEh, ⟨b, hb, hEt⟩, fun x hx => Or.inr (Or.inl (hEsub x hx)), hEfree⟩
        · have hhit : ∃ t ∈ D.ring0Arc ⟨2 * w - 1 - (f k).1, by omega⟩, t ∈ Pin (f k) := by
            refine ⟨(D.pO (f k)).verts[D.yHi (f k) r0]'ho0.2.2.2.2, ?_,
              (pathSlice_verts_mem _ _ _).mpr ⟨D.yHi (f k) r0, by omega, le_rfl, ho0.2.2.2.2, rfl⟩⟩
            obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_Y r0 (f k) _).mp ⟨D.yHi (f k) r0, ho0.2.2.2.1, le_rfl, ho0.2.2.2.2, rfl⟩
            have hb := harc_bounds ⟨2 * w - 1 - (f k).1, by omega⟩
            exact (harc_mem ⟨2 * w - 1 - (f k).1, by omega⟩ _).mpr ⟨t, ht1, by omega, htlt, heq⟩
          obtain ⟨E, hEp, hEh, ⟨b, hb, hEt⟩, hEsub, hEfree⟩ :=
            path_to_first_hit (T := {x | x ∈ Pin (f k)}) (harc_path ⟨2 * w - 1 - (f k).1, by omega⟩) hY hhit
          exact ⟨E, hEp, hEh, ⟨b, hb, hEt⟩, fun x hx => Or.inr (Or.inr (hEsub x hx)), hEfree⟩
    obtain ⟨E₁, hE1p, hE1h, ⟨b₁, hb1, hE1t⟩, hE1sub, hE1free⟩ := hroute k₁ u.1.1 ((hmem𝒢 _ _).mp hu)
    obtain ⟨E₂, hE2p, hE2h, ⟨b₂, hb2, hE2t⟩, hE2sub, hE2free⟩ := hroute k₂ v.1.1 ((hmem𝒢 _ _).mp hv)
    -- Splice `E₁.reverse ++ Jn.tail ++ E₂.tail`!
    have hE1r_p := isSimplePath_reverse_list hE1p
    have hE1r_h : E₁.reverse.head? = some b₁ := by rw [List.head?_reverse, hE1t]
    have hE1r_t : E₁.reverse.getLast? = some u.1.1 := by rw [List.getLast?_reverse, hE1h]
    have hinter1 : ∀ x ∈ E₁.reverse, x ∈ Jn → x = u.1.1 := by
      intro x hx1 hxJ
      have hxH1 : x ∈ D.innerHVerts (f k₁) := hE1sub x (List.mem_reverse.mp hx1)
      by_contra hxu
      by_cases hxv : x = v.1.1
      · subst hxv
        exact hH_disj_set (f k₁) (f k₂) (hf_sm.injective.ne hk12_ne) _ hxH1 ((hmem𝒢 _ _).mp hv)
      · exact hJn_in_out x ((mem_pathInner_iff_list hJn_p.2.1 hJn_hd hJn_tl).mpr ⟨hxJ, hxu, hxv⟩) k₁ hxH1
    obtain ⟨hS1p, hS1h, hS1t, hS1m⟩ := simplePath_splice_list hE1r_p hJn_p hE1r_t hJn_hd hinter1
    have hinter2 : ∀ x ∈ E₁.reverse ++ Jn.tail, x ∈ E₂ → x = v.1.1 := by
      intro x hxS hx2
      have hxH2 : x ∈ D.innerHVerts (f k₂) := hE2sub x hx2
      rcases (hS1m x).mp hxS with hx1 | hxJ
      · exact (hH_disj_set (f k₁) (f k₂) (hf_sm.injective.ne hk12_ne) x (hE1sub x (List.mem_reverse.mp hx1)) hxH2).elim
      · by_contra hxv
        by_cases hxu : x = u.1.1
        · subst hxu
          exact hH_disj_set (f k₁) (f k₂) (hf_sm.injective.ne hk12_ne) _ ((hmem𝒢 _ _).mp hu) hxH2
        · exact hJn_in_out x ((mem_pathInner_iff_list hJn_p.2.1 hJn_hd hJn_tl).mpr ⟨hxJ, hxu, hxv⟩) k₂ hxH2
    obtain ⟨hRp, hRh, hRt, hRm⟩ := simplePath_splice_list hS1p hE2p (hS1t.trans hJn_tl) hE2h hinter2
    let R := (E₁.reverse ++ Jn.tail) ++ E₂.tail
    have hR_hd : R.head? = some b₁ := hRh.trans (hS1h.trans hE1r_h)
    have hR_tl : R.getLast? = some b₂ := hRt.trans hE2t
    have hR_mem : ∀ x, x ∈ R ↔ x ∈ E₁ ∨ x ∈ Jn ∨ x ∈ E₂ := fun x => by
      rw [hRm, hS1m, List.mem_reverse]; tauto
    have hb1_mid : M.IsMiddleVertexOn (by omega) k₁ b₁ := by
      rcases (pathSlice_verts_mem _ _ b₁).mp hb1 with ⟨t, ht1, ht2, htlt, rfl⟩
      exact hM_mid k₁ t htlt ht1 ht2
    have hb2_mid : M.IsMiddleVertexOn (by omega) k₂ b₂ := by
      rcases (pathSlice_verts_mem _ _ b₂).mp hb2 with ⟨t, ht1, ht2, htlt, rfl⟩
      exact hM_mid k₂ t htlt ht1 ht2
    have hb12_ne : b₁ ≠ b₂ := fun h => by
      subst h
      exact hH_disj_set (f k₁) (f k₂) (hf_sm.injective.ne hk12_ne) b₁ (Or.inl hb1) (Or.inl hb2)
    -- Every vertex of `R` lies in `CI0.verts` and is `< S.graph.n`!
    have hR_CI0 : ∀ x ∈ R, x ∈ CI0.verts ∧ x < S.graph.n := fun x hx => by
      rcases (hR_mem x).mp hx with h1 | hJ | h2
      · exact hH_CI0 (f k₁) x (hE1sub x h1)
      · exact hJn_CI0 x hJ
      · exact hH_CI0 (f k₂) x (hE2sub x h2)
    -- Every vertex of `pathInner R` avoids `M.verts`!
    have hR_in_out : ∀ x ∈ pathInner R, x ∉ M.verts := by
      intro x hx hxM
      obtain ⟨hxR, hxb1, hxb2⟩ := (mem_pathInner_iff_list hRp.2.1 hR_hd hR_tl).mp hx
      rcases hxM with ⟨k, hxkV⟩ | ⟨j, hxjH⟩
      · -- `x ∈ M.vert k ∩ CI0.verts ⊆ Pin (f k)`!
        have hxPin : x ∈ Pin (f k) := by
          dsimp only [M, OrthTransData.toMesh] at hxkV
          rcases (pathSlice_verts_mem _ _ x).mp hxkV with ⟨t, ht1, ht2, htlt, hxt⟩
          have h1 : D.xLo (f k) r0 ≤ t := by
            by_contra hlt
            exact D.hxy_not_inner (f k) r0 t htlt (Or.inl (by omega)) (hxt ▸ (hR_CI0 x hxR).1)
          have h2 : t ≤ D.yHi (f k) r0 := by
            by_contra hgt
            exact D.hxy_not_inner (f k) r0 t htlt (Or.inr (by omega)) (hxt ▸ (hR_CI0 x hxR).1)
          exact (pathSlice_verts_mem _ _ x).mpr ⟨t, h1, h2, htlt, hxt⟩
        have hxHk : x ∈ D.innerHVerts (f k) := Or.inl hxPin
        rcases (hR_mem x).mp hxR with h1 | hJ | h2
        · have hk_eq : k = k₁ := by
            by_contra hne
            exact hH_disj_set (f k) (f k₁) (hf_sm.injective.ne hne) x hxHk (hE1sub x h1)
          subst hk_eq
          rcases List.mem_iff_getElem.mp h1 with ⟨t, ht, rfl⟩
          by_cases hlast : t + 1 < E₁.length
          · exact hE1free t hlast hxPin
          · have hteq : t = E₁.length - 1 := by omega
            have hbe : E₁[t]'ht = b₁ := by
              have := List.getLast?_eq_getLast_of_ne_nil hE1p.1
              rw [this] at hE1t
              rw [← Option.some.inj hE1t, List.getLast_eq_getElem]; congr 1
            exact hxb1 hbe
        · by_cases hxu : x = u.1.1
          · subst hxu
            have hk_eq : k = k₁ := by
              by_contra hne
              exact hH_disj_set (f k) (f k₁) (hf_sm.injective.ne hne) _ hxHk ((hmem𝒢 _ _).mp hu)
            subst hk_eq
            have hu_E1 : u.1.1 ∈ E₁ := by
              cases E₁ with | nil => simp at hE1h | cons a _ => simp at hE1h; subst hE1h; exact List.mem_cons_self
            rcases List.mem_iff_getElem.mp hu_E1 with ⟨t, ht, heq⟩
            by_cases hlast : t + 1 < E₁.length
            · exact hE1free t hlast (heq ▸ hxPin)
            · have hbe : E₁[t]'ht = b₁ := by
                have := List.getLast?_eq_getLast_of_ne_nil hE1p.1
                rw [this] at hE1t
                rw [← Option.some.inj hE1t, List.getLast_eq_getElem]; congr 1; omega
              exact hxb1 (heq.symm.trans hbe)
          · by_cases hxv : x = v.1.1
            · subst hxv
              have hk_eq : k = k₂ := by
                by_contra hne
                exact hH_disj_set (f k) (f k₂) (hf_sm.injective.ne hne) _ hxHk ((hmem𝒢 _ _).mp hv)
              subst hk_eq
              have hv_E2 : v.1.1 ∈ E₂ := by
                cases E₂ with | nil => simp at hE2h | cons a _ => simp at hE2h; subst hE2h; exact List.mem_cons_self
              rcases List.mem_iff_getElem.mp hv_E2 with ⟨t, ht, heq⟩
              by_cases hlast : t + 1 < E₂.length
              · exact hE2free t hlast (heq ▸ hxPin)
              · have hbe : E₂[t]'ht = b₂ := by
                  have := List.getLast?_eq_getLast_of_ne_nil hE2p.1
                  rw [this] at hE2t
                  rw [← Option.some.inj hE2t, List.getLast_eq_getElem]; congr 1; omega
                exact hxb2 (heq.symm.trans hbe)
            · exact hJn_in_out x ((mem_pathInner_iff_list hJn_p.2.1 hJn_hd hJn_tl).mpr ⟨hJ, hxu, hxv⟩) k hxHk
        · have hk_eq : k = k₂ := by
            by_contra hne
            exact hH_disj_set (f k) (f k₂) (hf_sm.injective.ne hne) x hxHk (hE2sub x h2)
          subst hk_eq
          rcases List.mem_iff_getElem.mp h2 with ⟨t, ht, rfl⟩
          by_cases hlast : t + 1 < E₂.length
          · exact hE2free t hlast hxPin
          · have hbe : E₂[t]'ht = b₂ := by
              have := List.getLast?_eq_getLast_of_ne_nil hE2p.1
              rw [this] at hE2t
              rw [← Option.some.inj hE2t, List.getLast_eq_getElem]; congr 1; omega
            exact hxb2 hbe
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
    obtain ⟨ua, hua, hah⟩ := hek_Jhd a
    obtain ⟨va, hva, hat⟩ := hek_Jtl a
    obtain ⟨ub, hub, hbh⟩ := hek_Jhd b
    obtain ⟨vb, hvb, hbt⟩ := hek_Jtl b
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
      obtain ⟨uc, huc, hch⟩ := hek_Jhd c
      obtain ⟨vc, hvc, hct⟩ := hek_Jtl c
      have hcs := (hℛ_jumps c.1 (hℛ₀_sub c.2)).1
      have hcin := (hℛ_jumps c.1 (hℛ₀_sub c.2)).2.2.1
      by_cases hzu : z = uc
      · subst hzu; exact hH_disj_set (f k) (f (ek1 c)) (hf_sm.injective.ne hk1) _ hyH ((hmem𝒢 _ _).mp huc)
      · by_cases hzv : z = vc
        · subst hzv; exact hH_disj_set (f k) (f (ek2 c)) (hf_sm.injective.ne hk2) _ hyH ((hmem𝒢 _ _).mp hvc)
        · exact hcin z ((mem_pathInner_iff_list hcs.2.1 hch hct).mpr ⟨hzc, hzu, hzv⟩)
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (hmem𝒢 _ _).mpr hyH⟩)
    rcases hek_mem a x hxa with haJ | ha1 | ha2 <;> rcases hek_mem b x hxb with hbJ | hb1 | hb2
    · rcases List.mem_map.mp haJ with ⟨za, hza, rfl⟩
      rcases List.mem_map.mp hbJ with ⟨zb, hzb, heq⟩
      have hzab : zb = za := Subtype.ext (Fin.ext heq)
      exact hℛ_disj a.1 (hℛ₀_sub a.2) b.1 (hℛ₀_sub b.2) hne1 za hza (hzab ▸ hzb)
    · exact hJ_miss_H a (ek1 b) (fun h => by rw [h] at hind; rcases hind.1 with h1 | h1 <;> omega)
        (fun h => by rw [h] at hind; rcases hind.2.2.1 with h1 | h1 <;> omega) x haJ hb1
    · exact hJ_miss_H a (ek2 b) (fun h => by rw [h] at hind; rcases hind.2.1 with h1 | h1 <;> omega)
        (fun h => by rw [h] at hind; rcases hind.2.2.2 with h1 | h1 <;> omega) x haJ hb2
    · exact hJ_miss_H b (ek1 a) (fun h => by rw [h] at hind; rcases hind.1 with h1 | h1 <;> omega)
        (fun h => by rw [h] at hind; rcases hind.2.1 with h1 | h1 <;> omega) x hbJ ha1
    · exact hH_disj_set _ _ (hne_col _ _ hind.1) x ha1 hb1
    · exact hH_disj_set _ _ (hne_col _ _ hind.2.1) x ha1 hb2
    · exact hJ_miss_H b (ek2 a) (fun h => by rw [h] at hind; rcases hind.2.2.1 with h1 | h1 <;> omega)
        (fun h => by rw [h] at hind; rcases hind.2.2.2 with h1 | h1 <;> omega) x hbJ ha2
    · exact hH_disj_set _ _ (hne_col _ _ hind.2.2.1) x ha2 hb1
    · exact hH_disj_set _ _ (hne_col _ _ hind.2.2.2) x ha2 hb2
  have hek_inj : Function.Injective extR := by
    intro a b heq
    by_contra hne
    obtain ⟨u, _, huh⟩ := hek_hd a
    have hu_mem : u ∈ extR a := by
      cases hR : extR a with
      | nil => simp [hR] at huh
      | cons x _ => simp [hR] at huh; subst huh; exact List.mem_cons_self
    exact hek_disj a b hne u hu_mem (heq ▸ hu_mem)
  let ℛ_mesh : Finset (List ℕ) := Finset.univ.image extR
  have hℛ_mesh_card : ℛ_mesh.card = p ^ 3 - 2 := by
    rw [Finset.card_image_of_injective _ hek_inj, Finset.card_univ, Fintype.card_coe, hℛ₀_card]
  have hℛ_mesh_jumps : ∀ R ∈ ℛ_mesh, IsMiddleJump S.graph (by omega : 1 ≤ p) M R := by
    intro R hR; rcases Finset.mem_image.mp hR with ⟨a, _, rfl⟩; exact hek_mj a
  have hℛ_mesh_disj : PairwiseDisjointPaths ℛ_mesh := by
    intro R₁ h1 R₂ h2 hne x hx1 hx2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
    exact hek_disj a b (fun h => hne (congrArg extR h)) x hx1 hx2
  have hℛ_mesh_ind : HasIndepMiddleEndpoints (by omega : 1 ≤ p) M ℛ_mesh := by
    intro R₁ h1 R₂ h2 hne u₁ hu₁ u₂ hu₂ i₁ i₂ hm₁ hm₂
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h => hne (congrArg extR h)
    have hmid_col : ∀ (c : {J // J ∈ ℛ₀}) (u : ℕ) (i : Fin w_sub),
        u ∈ pathEnds (extR c) → M.IsMiddleVertexOn (by omega) i u → i = ek1 c ∨ i = ek2 c := by
      intro c u i hu hmi
      rcases hmi with ⟨t, ht, _, _, rfl⟩
      have hu_mem_v : (M.vert i)[t]'ht ∈ M.vert i := List.getElem_mem ht
      dsimp only [M, OrthTransData.toMesh] at hu_mem_v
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

/-- The mesh contradiction supplies the negative-linkage hypothesis for
each forest pass of GSW Lemma 7.1. -/
theorem OrthTransData.flatInner_no_family_linkage {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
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
      (∀ i j : Fin w, i ≠ j → Disjoint (𝒢 i).verts (𝒢 j).verts) →
      ∀ {w_sub : ℕ} (f : Fin w_sub → Fin w), StrictMono f →
      ∀ (hw_sub : 2 ≤ w_sub),
      ¬ ∃ ℛ : Finset (List V0),
        IsFamilyLinkage G0 (flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k))) ℛ ∧
          ℛ.card = p ^ 3 := by
  classical
  intro r0 CI0 V0 G0 𝒢 hverts hdisj w_sub f hf hw_sub
  rintro ⟨ℛ, hℛ, hcard⟩
  have hsubdisj : ∀ i j : Fin w_sub, i ≠ j →
      Disjoint (𝒢 (f i)).verts (𝒢 (f j)).verts := by
    intro i j hne
    exact hdisj _ _ (hf.injective.ne hne)
  obtain ⟨hjumps, hpaths, hind⟩ :=
    flatConsecutiveFamily_linkage_jumps hw_sub (fun k => 𝒢 (f k)) hsubdisj hℛ
  exact D.flatInner_no_jump_packing hCyl hp hps hnoKp 𝒢 hverts f hf
    ℛ hcard hjumps hpaths hind

end

end MinorDecomp.Wall
