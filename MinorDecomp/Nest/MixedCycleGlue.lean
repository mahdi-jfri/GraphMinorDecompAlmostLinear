module

public import MinorDecomp.Nest.PlanarCycleColor
public import MinorDecomp.Nest.Lemma107Color
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Mixed-Band Cycle Gluing and Switch-Vertex Parity (Lemma 10.7)

Pure graph/list/map helpers shared by mixed-band tracing:
1. `sublist_pos_map`: strictly monotone position map witnessing `l₁.Sublist l₂`.
2. `same_cell_along_nonnodes`: an edge-covered path segment with no internal map nodes stays in one cell.
3. `glueMixedCycle_aux`: glues two internally vertex-disjoint traced simple flag paths into a cycle.
4. `mixedCycle_switch_inX_odd`: computes odd `inX`-switch parity via `SwitchVerts.switchVerts_arc_parity`.
-/

namespace MinorDecomp

public section

/-- Strictly monotone position map realizing `l₁.Sublist l₂`. -/
theorem sublist_pos_map {α : Type*} {l₁ l₂ : List α} (hsub : l₁.Sublist l₂) :
    ∃ f : Fin l₁.length → Fin l₂.length,
      StrictMono f ∧ ∀ k : Fin l₁.length, l₂[(f k).1]'(f k).2 = l₁[k.1]'k.2 := by
  induction hsub with
  | slnil => exact ⟨fun k => Fin.elim0 k, fun a => Fin.elim0 a, fun k => Fin.elim0 k⟩
  | cons a _ ih =>
    obtain ⟨f, hmono, hget⟩ := ih
    refine ⟨fun k => ⟨(f k).1 + 1, Nat.succ_lt_succ (f k).2⟩,
      fun i j hij => Nat.succ_lt_succ (hmono hij), fun k => hget k⟩
  | cons_cons a _ ih =>
    obtain ⟨f, hmono, hget⟩ := ih
    refine ⟨fun k => if h0 : k.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
        else ⟨(f ⟨k.1 - 1, by have := k.2; simp only [List.length_cons] at this; omega⟩).1 + 1,
          Nat.succ_lt_succ (f _).2⟩, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.1 = 0
      · have hj : j.1 ≠ 0 := by have := hij; change i.1 < j.1 at this; omega
        simp only [hi, hj, ↓reduceDIte, Fin.mk_lt_mk]; exact Nat.zero_lt_succ _
      · have hj : j.1 ≠ 0 := by have := hij; change i.1 < j.1 at this; omega
        simp only [hi, hj, ↓reduceDIte, Fin.mk_lt_mk]
        exact Nat.succ_lt_succ (hmono (Fin.mk_lt_mk.mpr (by change i.1 < j.1 at hij; omega)))
    · intro k
      by_cases hk : k.1 = 0
      · simp only [hk, ↓reduceDIte]; rfl
      · simp only [hk, ↓reduceDIte, List.getElem_cons_succ]
        rw [hget ⟨k.1 - 1, by have := k.2; simp only [List.length_cons] at this; omega⟩]
        cases k with | mk kv hklt =>
          cases kv with
          | zero => exact (hk rfl).elim
          | succ m => rfl

/-- If `P` is a path covered by `cs` and no internal vertex between `p` and `q` is a node of `M`,
then every edge `P.edges[t]` for `p ≤ t < q` belongs to the same cell `cs[i]`. -/
theorem same_cell_along_nonnodes {G : Graph} {M : NodeMap}
    {cs : List Cell}
    (hcells_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_cov : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ i : Fin cs.length, e ∈ cs[i].edges ∧ ∀ i' : Fin cs.length, e ∈ cs[i'].edges → i' = i)
    (hcells_shared : ∀ i j : Fin cs.length, i ≠ j →
      ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    {P : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hP_edges : ∀ e ∈ P.edges, ∃ c ∈ cs, e ∈ c.edges)
    {p q : ℕ} (hq : q < P.verts.length)
    (hno_node : ∀ t, p < t → t < q → ∀ ht : t < P.verts.length, ¬ M.IsNode (P.verts[t]'ht))
    {i : Fin cs.length} (hp_lt : p < P.edges.length) (hp_cell : P.edges[p]'hp_lt ∈ cs[i].edges) :
    ∀ t (_ht1 : p ≤ t) (_ht2 : t < q) (hte : t < P.edges.length), P.edges[t]'hte ∈ cs[i].edges := by
  intro t ht1 ht2 hte
  obtain ⟨d, rfl⟩ : ∃ d, t = p + d := ⟨t - p, by omega⟩
  induction d with
  | zero => exact hp_cell
  | succ d ih =>
    have hprev : P.edges[p + d]'(by omega) ∈ cs[i].edges := ih (by omega) (by omega) (by omega)
    obtain ⟨j, hj_mem, _⟩ := hcells_cov _ (hP_edges _ (List.getElem_mem hte))
    by_cases hij : i = j
    · exact hij ▸ hj_mem
    · exfalso
      have hjoin_prev := (hP.2.2.2.2 ⟨p + d, by omega⟩).2.2
      have hjoin_cur := (hP.2.2.2.2 ⟨p + d + 1, hte⟩).2.2
      obtain ⟨_, hu1, hv1⟩ := hcells_edges _ (List.getElem_mem i.2) _ hprev
      obtain ⟨_, hu2, hv2⟩ := hcells_edges _ (List.getElem_mem j.2) _ hj_mem
      have hmid_i : P.verts[p + d + 1]'(by omega) ∈ cs[i].verts := by
        simp only [List.getD_eq_getElem _ _ (show p + d < P.verts.length by omega),
          List.getD_eq_getElem _ _ (show p + d + 1 < P.verts.length by omega)] at hjoin_prev
        rcases hjoin_prev with ⟨_, h⟩ | ⟨h, _⟩
        · exact h ▸ hv1
        · exact h ▸ hu1
      have hmid_j : P.verts[p + d + 1]'(by omega) ∈ cs[j].verts := by
        simp only [List.getD_eq_getElem _ _ (show p + d + 1 < P.verts.length by omega),
          List.getD_eq_getElem _ _ (show p + d + 2 < P.verts.length by omega)] at hjoin_cur
        rcases hjoin_cur with ⟨h, _⟩ | ⟨_, h⟩
        · exact h ▸ hu2
        · exact h ▸ hv2
      exact hno_node (p + d + 1) (by omega) (by omega) (by omega)
        (hcells_shared i j hij _ hmid_i hmid_j)

/-- Glues two internally vertex-disjoint traced simple flag-paths `Φ_A, Φ_B` in an opaque `M`
into a simple cycle `Γ := Φ_A ++ Φ_B.reverse.map M.t0`. -/
theorem glueMixedCycle_aux {M : NodeMap} (hM : M.IsValid)
    {uX uY : ℕ}
    {Φ_A Φ_B : List (Fin M.F)} {nds_A nds_B : List ℕ}
    (hA_pos : 0 < Φ_A.length) (hndsA_len : nds_A.length = Φ_A.length + 1)
    (hndsA_nd : nds_A.Nodup) (hndsA_0 : nds_A[0]'(by omega) = uX)
    (hndsA_l : nds_A[Φ_A.length]'(by omega) = uY)
    (hA_ends : ∀ k : Fin Φ_A.length,
      M.lab Φ_A[k] = some (nds_A[k.1]'(by omega)) ∧ M.lab (M.t0 Φ_A[k]) = some (nds_A[k.1 + 1]'(by omega)))
    (hA_edg : ∀ a b : Fin Φ_A.length, a ≠ b → ¬ M.SameEdge Φ_A[a] Φ_A[b])
    (hB_pos : 0 < Φ_B.length) (hndsB_len : nds_B.length = Φ_B.length + 1)
    (hndsB_nd : nds_B.Nodup) (hndsB_0 : nds_B[0]'(by omega) = uX)
    (hndsB_l : nds_B[Φ_B.length]'(by omega) = uY)
    (hB_ends : ∀ k : Fin Φ_B.length,
      M.lab Φ_B[k] = some (nds_B[k.1]'(by omega)) ∧ M.lab (M.t0 Φ_B[k]) = some (nds_B[k.1 + 1]'(by omega)))
    (hB_edg : ∀ a b : Fin Φ_B.length, a ≠ b → ¬ M.SameEdge Φ_B[a] Φ_B[b])
    (hinter : ∀ v, v ∈ nds_A → v ∈ nds_B → v = uX ∨ v = uY)
    (hno_single_dup : Φ_A.length = 1 → ∀ c ∈ Φ_B, ¬ M.SameEdge (Φ_A[0]'hA_pos) c) :
    let Γ := Φ_A ++ Φ_B.reverse.map M.t0
    M.IsCycle Γ ∧
    (∀ c ∈ Γ, (∃ v, (v ∈ nds_A ∨ v ∈ nds_B) ∧ M.lab c = some v) ∧
      (∃ v, (v ∈ nds_A ∨ v ∈ nds_B) ∧ M.lab (M.t0 c) = some v)) ∧
    (∀ v, (∃ c ∈ Γ, M.lab c = some v) ↔ v ∈ nds_A ∨ v ∈ nds_B) ∧
    nds_A.Sublist (Γ.map fun c => (M.lab c).getD 0) := by
  intro Γ
  have hlen : Γ.length = Φ_A.length + Φ_B.length := by simp [Γ]
  have hΓ_A : ∀ (k : ℕ) (hk : k < Φ_A.length), Γ[k]'(by omega) = Φ_A[k]'hk := fun k hk =>
    List.getElem_append_left hk
  have hΓ_B : ∀ (k : ℕ) (hk : k < Φ_B.length),
      Γ[Φ_A.length + k]'(by omega) = M.t0 (Φ_B[Φ_B.length - 1 - k]'(by omega)) := fun k hk => by
    dsimp only [Γ]
    rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_reverse]
    congr 2; omega
  have hΓ_lab_idx : ∀ k : Fin Γ.length,
      (∃ hk : k.1 < Φ_A.length,
        M.lab Γ[k] = some (nds_A[k.1]'(by omega)) ∧ M.lab (M.t0 Γ[k]) = some (nds_A[k.1 + 1]'(by omega))) ∨
      (∃ hk : Φ_A.length ≤ k.1,
        M.lab Γ[k] = some (nds_B[Φ_B.length - (k.1 - Φ_A.length)]'(by omega)) ∧
        M.lab (M.t0 Γ[k]) = some (nds_B[Φ_B.length - 1 - (k.1 - Φ_A.length)]'(by omega))) := by
    intro k
    by_cases hk : k.1 < Φ_A.length
    · left; refine ⟨hk, ?_, ?_⟩
      · rw [Fin.getElem_fin, hΓ_A k.1 hk]; exact (hA_ends ⟨k.1, hk⟩).1
      · rw [Fin.getElem_fin, hΓ_A k.1 hk]; exact (hA_ends ⟨k.1, hk⟩).2
    · right; refine ⟨by omega, ?_⟩
      have hj : k.1 - Φ_A.length < Φ_B.length := by omega
      have hget : Γ[k] = M.t0 (Φ_B[Φ_B.length - 1 - (k.1 - Φ_A.length)]'(by omega)) := by
        rw [Fin.getElem_fin]
        have h1 : Γ[k.1]'k.2 = Γ[Φ_A.length + (k.1 - Φ_A.length)]'(by omega) := by congr 1; omega
        rw [h1, hΓ_B _ hj]
      rw [hget]
      have he := hB_ends ⟨Φ_B.length - 1 - (k.1 - Φ_A.length), by omega⟩
      constructor
      · have hi : Φ_B.length - 1 - (k.1 - Φ_A.length) + 1 = Φ_B.length - (k.1 - Φ_A.length) := by omega
        have heq : nds_B[Φ_B.length - 1 - (k.1 - Φ_A.length) + 1]'(by omega) =
            nds_B[Φ_B.length - (k.1 - Φ_A.length)]'(by omega) := by congr 1
        exact he.2.trans (congrArg some heq)
      · rw [(hM.1.2.1 _).1]; exact he.1
  have hcyc : M.IsCycle Γ := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro a b hab hsv
      have hlab := hM.lab_eq_of_sameVertex hsv
      rcases hΓ_lab_idx a with ⟨ha, hla, _⟩ | ⟨ha, hla, _⟩ <;>
      rcases hΓ_lab_idx b with ⟨hb, hlb, _⟩ | ⟨hb, hlb, _⟩
      · have heq := Option.some.inj (hla.symm.trans (hlab.trans hlb))
        exact hab (Fin.ext ((List.Nodup.getElem_inj_iff hndsA_nd).mp heq))
      · have heq := Option.some.inj (hla.symm.trans (hlab.trans hlb))
        have hmA : nds_A[a.1]'(by omega) ∈ nds_A := List.getElem_mem _
        have hmB : nds_B[Φ_B.length - (b.1 - Φ_A.length)]'(by omega) ∈ nds_B := List.getElem_mem _
        rcases hinter _ hmA (heq ▸ hmB) with h | h
        · have ha0 : a.1 = 0 := (List.Nodup.getElem_inj_iff hndsA_nd).mp (h.trans hndsA_0.symm)
          have hb0 : Φ_B.length - (b.1 - Φ_A.length) = 0 :=
            (List.Nodup.getElem_inj_iff hndsB_nd).mp ((heq.symm.trans h).trans hndsB_0.symm)
          omega
        · have hal : a.1 = Φ_A.length := (List.Nodup.getElem_inj_iff hndsA_nd).mp (h.trans hndsA_l.symm)
          omega
      · have heq := Option.some.inj (hla.symm.trans (hlab.trans hlb))
        have hmB : nds_B[Φ_B.length - (a.1 - Φ_A.length)]'(by omega) ∈ nds_B := List.getElem_mem _
        have hmA : nds_A[b.1]'(by omega) ∈ nds_A := List.getElem_mem _
        rcases hinter _ (heq ▸ hmA) hmB with h | h
        · have hb0 : b.1 = 0 := (List.Nodup.getElem_inj_iff hndsA_nd).mp ((heq.symm.trans h).trans hndsA_0.symm)
          have ha0 : Φ_B.length - (a.1 - Φ_A.length) = 0 :=
            (List.Nodup.getElem_inj_iff hndsB_nd).mp (h.trans hndsB_0.symm)
          omega
        · have hbl : b.1 = Φ_A.length := (List.Nodup.getElem_inj_iff hndsA_nd).mp ((heq.symm.trans h).trans hndsA_l.symm)
          omega
      · have heq := Option.some.inj (hla.symm.trans (hlab.trans hlb))
        have := (List.Nodup.getElem_inj_iff hndsB_nd).mp heq
        exact hab (Fin.ext (by omega))
    · intro a b hab hse
      have hAB_no : ∀ (ia : Fin Φ_A.length) (ib : Fin Φ_B.length), ¬ M.SameEdge Φ_A[ia] Φ_B[ib] := by
        intro ia ib hse'
        obtain ⟨ha1, ha2⟩ := hA_ends ia
        obtain ⟨hb1, hb2⟩ := hB_ends ib
        have hmem_B : ∀ v, (v = nds_A[ia.1]'(by omega) ∨ v = nds_A[ia.1 + 1]'(by omega)) → v ∈ nds_B := by
          intro v hv
          rcases sameEdge_end_labels hM hse' ha1 ha2 hb1 hb2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          · rcases hv with rfl | rfl
            · rw [e1]; exact List.getElem_mem _
            · rw [e2]; exact List.getElem_mem _
        have h1_xy := hinter _ (List.getElem_mem _) (hmem_B _ (Or.inl rfl))
        have h2_xy := hinter _ (List.getElem_mem _) (hmem_B _ (Or.inr rfl))
        have hne_12 : nds_A[ia.1]'(by omega) ≠ nds_A[ia.1 + 1]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hndsA_nd).mp h; omega
        have hlen1 : Φ_A.length = 1 ∧ ia.1 = 0 := by
          rcases h1_xy with h1 | h1 <;> rcases h2_xy with h2 | h2
          · exact (hne_12 (h1.trans h2.symm)).elim
          · have hi0 : ia.1 = 0 := (List.Nodup.getElem_inj_iff hndsA_nd).mp (h1.trans hndsA_0.symm)
            have hil : ia.1 + 1 = Φ_A.length := (List.Nodup.getElem_inj_iff hndsA_nd).mp (h2.trans hndsA_l.symm)
            exact ⟨by omega, hi0⟩
          · have hil : ia.1 = Φ_A.length := (List.Nodup.getElem_inj_iff hndsA_nd).mp (h1.trans hndsA_l.symm)
            omega
          · exact (hne_12 (h1.trans h2.symm)).elim
        have hia0 : Φ_A[ia] = Φ_A[0]'hA_pos := by simp only [Fin.getElem_fin]; congr 1; exact hlen1.2
        exact hno_single_dup hlen1.1 _ (List.getElem_mem ib.2) (hia0 ▸ hse')
      by_cases ha : a.1 < Φ_A.length <;> by_cases hb : b.1 < Φ_A.length
      · rw [Fin.getElem_fin, hΓ_A a.1 ha, Fin.getElem_fin, hΓ_A b.1 hb] at hse
        exact hA_edg ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Fin.ext (Fin.mk.inj h))) hse
      · have hja : b.1 - Φ_A.length < Φ_B.length := by omega
        have hgetB : Γ[b] = M.t0 (Φ_B[Φ_B.length - 1 - (b.1 - Φ_A.length)]'(by omega)) := by
          rw [Fin.getElem_fin]
          have h1 : Γ[b.1]'b.2 = Γ[Φ_A.length + (b.1 - Φ_A.length)]'(by omega) := by congr 1; omega
          rw [h1, hΓ_B _ hja]
        rw [Fin.getElem_fin, hΓ_A a.1 ha, hgetB] at hse
        exact hAB_no ⟨a.1, ha⟩ ⟨Φ_B.length - 1 - (b.1 - Φ_A.length), by omega⟩
          (hse.trans (M.toMap.sameEdge_t0 _).symm)
      · have hja : a.1 - Φ_A.length < Φ_B.length := by omega
        have hgetA : Γ[a] = M.t0 (Φ_B[Φ_B.length - 1 - (a.1 - Φ_A.length)]'(by omega)) := by
          rw [Fin.getElem_fin]
          have h1 : Γ[a.1]'a.2 = Γ[Φ_A.length + (a.1 - Φ_A.length)]'(by omega) := by congr 1; omega
          rw [h1, hΓ_B _ hja]
        rw [hgetA, Fin.getElem_fin, hΓ_A b.1 hb] at hse
        exact hAB_no ⟨b.1, hb⟩ ⟨Φ_B.length - 1 - (a.1 - Φ_A.length), by omega⟩
          (hse.symm.trans (M.toMap.sameEdge_t0 _).symm)
      · have hja : a.1 - Φ_A.length < Φ_B.length := by omega
        have hjb : b.1 - Φ_A.length < Φ_B.length := by omega
        have hgetA : Γ[a] = M.t0 (Φ_B[Φ_B.length - 1 - (a.1 - Φ_A.length)]'(by omega)) := by
          rw [Fin.getElem_fin]
          have h1 : Γ[a.1]'a.2 = Γ[Φ_A.length + (a.1 - Φ_A.length)]'(by omega) := by congr 1; omega
          rw [h1, hΓ_B _ hja]
        have hgetB : Γ[b] = M.t0 (Φ_B[Φ_B.length - 1 - (b.1 - Φ_A.length)]'(by omega)) := by
          rw [Fin.getElem_fin]
          have h1 : Γ[b.1]'b.2 = Γ[Φ_A.length + (b.1 - Φ_A.length)]'(by omega) := by congr 1; omega
          rw [h1, hΓ_B _ hjb]
        rw [hgetA, hgetB] at hse
        exact hB_edg ⟨Φ_B.length - 1 - (a.1 - Φ_A.length), by omega⟩
          ⟨Φ_B.length - 1 - (b.1 - Φ_A.length), by omega⟩
          (fun h => hab (Fin.ext (by have := Fin.mk.inj h; omega)))
          ((M.toMap.sameEdge_t0 _).trans (hse.trans (M.toMap.sameEdge_t0 _).symm))
    · intro k
      have hk_next : (k.1 + 1) % Γ.length < Γ.length := Nat.mod_lt _ (by omega)
      rcases hΓ_lab_idx k with ⟨hk, _, hlt0⟩ | ⟨hk, _, hlt0⟩
      · by_cases hk1 : k.1 + 1 < Φ_A.length
        · have hmod : (k.1 + 1) % Γ.length = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hget : Γ[(k.1 + 1) % Γ.length]'hk_next = Φ_A[k.1 + 1]'hk1 := by
            rw [show Γ[(k.1 + 1) % Γ.length]'hk_next = Γ[k.1 + 1]'(by omega) by congr 1]; exact hΓ_A _ hk1
          rw [hget]; exact hM.2.2 _ _ _ hlt0 (hA_ends ⟨k.1 + 1, hk1⟩).1
        · have hkeq : k.1 + 1 = Φ_A.length := by omega
          have hmod : (k.1 + 1) % Γ.length = Φ_A.length := by rw [hkeq, Nat.mod_eq_of_lt (by omega)]
          have hget : Γ[(k.1 + 1) % Γ.length]'hk_next = Γ[Φ_A.length + 0]'(by omega) := by congr 1
          rw [hget, hΓ_B 0 hB_pos]
          have he := (hB_ends ⟨Φ_B.length - 1, by omega⟩).2
          have hl1 : nds_A[k.1 + 1]'(by omega) = uY := (show nds_A[k.1 + 1]'(by omega) = nds_A[Φ_A.length]'(by omega) by congr 1).trans hndsA_l
          have hl2 : nds_B[Φ_B.length - 1 + 1]'(by omega) = uY := (show nds_B[Φ_B.length - 1 + 1]'(by omega) = nds_B[Φ_B.length]'(by omega) by congr 1; omega).trans hndsB_l
          exact hM.2.2 _ _ uY (hlt0.trans (congrArg some hl1)) (he.trans (congrArg some hl2))
      · by_cases hk1 : k.1 + 1 < Γ.length
        · have hmod : (k.1 + 1) % Γ.length = k.1 + 1 := Nat.mod_eq_of_lt hk1
          have hget : Γ[(k.1 + 1) % Γ.length]'hk_next = Γ[Φ_A.length + (k.1 + 1 - Φ_A.length)]'(by omega) := by congr 1; omega
          rw [hget, hΓ_B _ (by omega)]
          have he := (hB_ends ⟨Φ_B.length - 1 - (k.1 + 1 - Φ_A.length), by omega⟩).2
          have hi : Φ_B.length - 1 - (k.1 + 1 - Φ_A.length) + 1 = Φ_B.length - 1 - (k.1 - Φ_A.length) := by omega
          have heq : nds_B[Φ_B.length - 1 - (k.1 + 1 - Φ_A.length) + 1]'(by omega) =
              nds_B[Φ_B.length - 1 - (k.1 - Φ_A.length)]'(by omega) := by congr 1
          exact hM.2.2 _ _ _ hlt0 (he.trans (congrArg some heq))
        · have hkeq : k.1 + 1 = Γ.length := by omega
          have hmod : (k.1 + 1) % Γ.length = 0 := by rw [hkeq, Nat.mod_self]
          have hget : Γ[(k.1 + 1) % Γ.length]'hk_next = Φ_A[0]'hA_pos := by
            rw [show Γ[(k.1 + 1) % Γ.length]'hk_next = Γ[0]'(by omega) by congr 1]; exact hΓ_A 0 hA_pos
          rw [hget]
          have hl1 : nds_B[Φ_B.length - 1 - (k.1 - Φ_A.length)]'(by omega) = uX :=
            (show nds_B[Φ_B.length - 1 - (k.1 - Φ_A.length)]'(by omega) = nds_B[0]'(by omega) by congr 1; omega).trans hndsB_0
          exact hM.2.2 _ _ uX (hlt0.trans (congrArg some hl1)) ((hA_ends ⟨0, hA_pos⟩).1.trans (congrArg some hndsA_0))
  refine ⟨hcyc, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases hΓ_lab_idx ⟨k, hk⟩ with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact ⟨⟨_, Or.inl (List.getElem_mem _), h1⟩, ⟨_, Or.inl (List.getElem_mem _), h2⟩⟩
    · exact ⟨⟨_, Or.inr (List.getElem_mem _), h1⟩, ⟨_, Or.inr (List.getElem_mem _), h2⟩⟩
  · intro v; constructor
    · rintro ⟨c, hc, hlc⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      rcases hΓ_lab_idx ⟨k, hk⟩ with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
      · exact Or.inl (Option.some.inj (hlc.symm.trans h1) ▸ List.getElem_mem _)
      · exact Or.inr (Option.some.inj (hlc.symm.trans h1) ▸ List.getElem_mem _)
    · rintro (hv | hv)
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        by_cases hkl : k < Φ_A.length
        · refine ⟨Γ[k]'(by omega), List.getElem_mem _, ?_⟩
          rw [hΓ_A k hkl]; exact (hA_ends ⟨k, hkl⟩).1
        · have hke : k = Φ_A.length := by omega
          refine ⟨Γ[Φ_A.length + 0]'(by omega), List.getElem_mem _, ?_⟩
          rw [hΓ_B 0 hB_pos]
          have he := (hB_ends ⟨Φ_B.length - 1, by omega⟩).2
          have hl : nds_B[Φ_B.length - 1 + 1]'(by omega) = nds_A[k]'hk :=
            ((show nds_B[Φ_B.length - 1 + 1]'(by omega) = nds_B[Φ_B.length]'(by omega) by congr 1; omega).trans
              (hndsB_l.trans hndsA_l.symm)).trans (by congr 1; omega)
          exact he.trans (congrArg some hl)
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        by_cases hkz : k = 0
        · refine ⟨Γ[0]'(by omega), List.getElem_mem _, ?_⟩
          rw [hΓ_A 0 hA_pos]
          have hl : nds_A[0]'(by omega) = nds_B[k]'hk :=
            (hndsA_0.trans hndsB_0.symm).trans (by congr 1; omega)
          exact (hA_ends ⟨0, hA_pos⟩).1.trans (congrArg some hl)
        · refine ⟨Γ[Φ_A.length + (Φ_B.length - k)]'(by omega), List.getElem_mem _, ?_⟩
          rw [hΓ_B (Φ_B.length - k) (by omega)]
          have he := (hB_ends ⟨Φ_B.length - 1 - (Φ_B.length - k), by omega⟩).2
          have hl : nds_B[Φ_B.length - 1 - (Φ_B.length - k) + 1]'(by omega) = nds_B[k]'hk := by congr 1; omega
          exact he.trans (congrArg some hl)
  · have hpref : nds_A = (Φ_A.map fun c => (M.lab c).getD 0) ++ [uY] := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      by_cases hil : i < Φ_A.length
      · rw [List.getElem_append_left (by simp [hil]), List.getElem_map]
        have h1 := (hA_ends ⟨i, hil⟩).1; rw [Fin.getElem_fin] at h1; rw [h1]; rfl
      · have hie : i = Φ_A.length := by omega
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, show i - Φ_A.length = 0 by omega, List.getElem_singleton]
        exact (show nds_A[i]'hi1 = nds_A[Φ_A.length]'(by omega) by congr 1).trans hndsA_l
    have hmapΓ : (Γ.map fun c => (M.lab c).getD 0) =
        (Φ_A.map fun c => (M.lab c).getD 0) ++ ((Φ_B.reverse.map M.t0).map fun c => (M.lab c).getD 0) := by
      simp [Γ]
    have hheadB : ∃ tl, ((Φ_B.reverse.map M.t0).map fun c => (M.lab c).getD 0) = uY :: tl := by
      have hne : 0 < ((Φ_B.reverse.map M.t0).map fun c => (M.lab c).getD 0).length := by simp; omega
      cases hL : ((Φ_B.reverse.map M.t0).map fun c => (M.lab c).getD 0) with
      | nil => rw [hL] at hne; simp at hne
      | cons hd tl =>
        refine ⟨tl, ?_⟩
        have h0 : ((Φ_B.reverse.map M.t0).map fun c => (M.lab c).getD 0)[0]'hne = hd := by
          have : ((Φ_B.reverse.map M.t0).map fun c => (M.lab c).getD 0).head? = some hd := by rw [hL]; rfl
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hne] at this; exact Option.some.inj this
        have h0' : ((Φ_B.reverse.map M.t0).map fun c => (M.lab c).getD 0)[0]'hne = uY := by
          simp only [List.getElem_map, List.getElem_reverse]
          have he := (hB_ends ⟨Φ_B.length - 1, by omega⟩).2
          rw [Fin.getElem_fin] at he
          have h1 : Φ_B[Φ_B.length - 1 - 0]'(by omega) = Φ_B[Φ_B.length - 1]'(by omega) := by congr 1
          rw [h1, he, Option.getD_some]
          exact (show nds_B[Φ_B.length - 1 + 1]'(by omega) = nds_B[Φ_B.length]'(by omega) by congr 1; omega).trans hndsB_l
        rw [h0.symm.trans h0']
    obtain ⟨tl, htl⟩ := hheadB
    rw [hpref, hmapΓ, htl]
    exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons_cons uY (List.nil_sublist tl))

/-- Pure `SwitchVerts` arc-parity check for `Γ = Φ_A ++ Φ_B.reverse.map M.t0` in an opaque `M`. -/
theorem mixedCycle_switch_inX_odd {M : NodeMap} {inX inY : List ℕ}
    (hXY_disj : ∀ v, v ∈ inX → v ∉ inY)
    {Φ_A Φ_B : List (Fin M.F)} {nds_A : List ℕ}
    (hA_pos : 0 < Φ_A.length) (hB_pos : 0 < Φ_B.length)
    (hndsA_len : nds_A.length = Φ_A.length + 1)
    (hA_lab : ∀ k : Fin Φ_A.length, M.lab Φ_A[k] = some (nds_A[k.1]'(by omega)))
    (hB_head_lab : ∃ uY ∈ inY, M.lab (M.t0 (Φ_B[Φ_B.length - 1]'(by omega))) = some uY)
    (side : Fin M.F → Bool)
    (hB_side : ∀ c ∈ Φ_B.reverse.map M.t0, side c = false)
    (s₂ : Fin Φ_A.length) (hs₂_side : side Φ_A[s₂] = true)
    (hpre_X : ∀ (q : ℕ) (hq : q ≤ s₂.1) (hqL : q < (Φ_A ++ Φ_B.reverse.map M.t0).length)
      (hspL : (q + (Φ_A ++ Φ_B.reverse.map M.t0).length - 1) % (Φ_A ++ Φ_B.reverse.map M.t0).length < (Φ_A ++ Φ_B.reverse.map M.t0).length),
      side ((Φ_A ++ Φ_B.reverse.map M.t0)[q]'hqL) ≠
        side ((Φ_A ++ Φ_B.reverse.map M.t0)[(q + (Φ_A ++ Φ_B.reverse.map M.t0).length - 1) % (Φ_A ++ Φ_B.reverse.map M.t0).length]'hspL) →
      nds_A[q]'(by omega) ∈ inX)
    (hpost_Y : ∀ (q : ℕ) (_hq1 : s₂.1 < q) (hq2 : q < Φ_A.length)
      (hqL : q < (Φ_A ++ Φ_B.reverse.map M.t0).length)
      (hspL : (q + (Φ_A ++ Φ_B.reverse.map M.t0).length - 1) % (Φ_A ++ Φ_B.reverse.map M.t0).length < (Φ_A ++ Φ_B.reverse.map M.t0).length),
      side ((Φ_A ++ Φ_B.reverse.map M.t0)[q]'hqL) ≠
        side ((Φ_A ++ Φ_B.reverse.map M.t0)[(q + (Φ_A ++ Φ_B.reverse.map M.t0).length - 1) % (Φ_A ++ Φ_B.reverse.map M.t0).length]'hspL) →
      nds_A[q]'(by omega) ∈ inY) :
    let Γ := Φ_A ++ Φ_B.reverse.map M.t0
    xorParity (fun v => decide (v ∈ inX)) (switchVerts Γ side M.lab) = true := by
  intro Γ
  have hlen : Γ.length = Φ_A.length + Φ_B.length := by simp [Γ]
  have hpos : 0 < Γ.length := by omega
  let s₁ : ℕ := Φ_A.length
  have hs₁ : s₁ < Γ.length := by omega
  have hs₂ : s₂.1 < Γ.length := by omega
  have hside1 : side (Γ[s₁]'hs₁) = false := by
    apply hB_side; dsimp only [Γ, s₁]
    rw [List.getElem_append_right (le_refl _)]; exact List.getElem_mem _
  have hside2 : side (Γ[s₂.1]'hs₂) = true := by
    dsimp only [Γ]; rw [List.getElem_append_left s₂.2]; exact hs₂_side
  have hdist : (s₂.1 + Γ.length - s₁) % Γ.length = Φ_B.length + s₂.1 := by
    have h1 : s₂.1 + Γ.length - s₁ = Φ_B.length + s₂.1 := by dsimp only [s₁]; omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hpar := switchVerts_arc_parity hpos side M.lab (fun v => decide (v ∈ inX)) hs₁ hs₂
    (fun d hd hne => by
      rw [hdist] at hd
      by_cases hdB : d + 1 < Φ_B.length
      · exfalso
        have hm1 : (s₁ + d + 1) % Γ.length = Φ_A.length + (d + 1) := by
          dsimp only [s₁]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hm2 : (s₁ + d) % Γ.length = Φ_A.length + d := by
          dsimp only [s₁]; rw [Nat.mod_eq_of_lt (by omega)]
        have h1 : side (Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos)) = false := by
          have hg : Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos) = Γ[Φ_A.length + (d + 1)]'(by omega) := by congr 1
          rw [hg]; dsimp only [Γ]; rw [List.getElem_append_right (by omega)]; exact hB_side _ (List.getElem_mem _)
        have h2 : side (Γ[(s₁ + d) % Γ.length]'(Nat.mod_lt _ hpos)) = false := by
          have hg : Γ[(s₁ + d) % Γ.length]'(Nat.mod_lt _ hpos) = Γ[Φ_A.length + d]'(by omega) := by congr 1
          rw [hg]; dsimp only [Γ]; rw [List.getElem_append_right (by omega)]; exact hB_side _ (List.getElem_mem _)
        exact hne (h1.trans h2.symm)
      · let q := d + 1 - Φ_B.length
        have hq_le : q ≤ s₂.1 := by omega
        have hq_lt : q < Φ_A.length := by omega
        have hm1 : (s₁ + d + 1) % Γ.length = q := by
          dsimp only [s₁, q]
          rw [show Φ_A.length + d + 1 = (d + 1 - Φ_B.length) + Γ.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hm2 : (s₁ + d) % Γ.length = (q + Γ.length - 1) % Γ.length := by
          dsimp only [s₁, q]
          by_cases hqz : d + 1 = Φ_B.length
          · rw [show Φ_A.length + d = Γ.length - 1 by omega, show d + 1 - Φ_B.length = 0 by omega, Nat.zero_add]
          · rw [show Φ_A.length + d = (d + 1 - Φ_B.length - 1) + Γ.length by omega, Nat.add_mod_right,
                show d + 1 - Φ_B.length + Γ.length - 1 = (d + 1 - Φ_B.length - 1) + Γ.length by omega, Nat.add_mod_right]
        have hne' : side (Γ[q]'(by omega)) ≠ side (Γ[(q + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos)) := by
          have hg1 : Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos) = Γ[q]'(by omega) := by congr 1
          have hg2 : Γ[(s₁ + d) % Γ.length]'(Nat.mod_lt _ hpos) = Γ[(q + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos) := by congr 1
          rwa [hg1, hg2] at hne
        have hlabq : M.lab (Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos)) = some (nds_A[q]'(by omega)) := by
          have hg1 : Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos) = Φ_A[q]'hq_lt := by
            rw [show Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos) = Γ[q]'(by omega) by congr 1]
            exact List.getElem_append_left hq_lt
          rw [hg1]; exact hA_lab ⟨q, hq_lt⟩
        rw [hlabq, Option.getD_some]
        exact decide_eq_true (hpre_X q hq_le (by simp only [List.length_append, List.length_map, List.length_reverse]; omega)
          (Nat.mod_lt _ hpos) hne'))
    (fun d hd1 hd2 hne => by
      rw [hdist] at hd1
      let q := d + 1 - Φ_B.length
      by_cases hq_lt : q < Φ_A.length
      · have hq1 : s₂.1 < q := by omega
        have hm1 : (s₁ + d + 1) % Γ.length = q := by
          dsimp only [s₁, q]
          rw [show Φ_A.length + d + 1 = (d + 1 - Φ_B.length) + Γ.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hm2 : (s₁ + d) % Γ.length = (q + Γ.length - 1) % Γ.length := by
          dsimp only [s₁, q]
          rw [show Φ_A.length + d = (d + 1 - Φ_B.length - 1) + Γ.length by omega, Nat.add_mod_right,
              show d + 1 - Φ_B.length + Γ.length - 1 = (d + 1 - Φ_B.length - 1) + Γ.length by omega, Nat.add_mod_right]
        have hne' : side (Γ[q]'(by omega)) ≠ side (Γ[(q + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos)) := by
          have hg1 : Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos) = Γ[q]'(by omega) := by congr 1
          have hg2 : Γ[(s₁ + d) % Γ.length]'(Nat.mod_lt _ hpos) = Γ[(q + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos) := by congr 1
          rwa [hg1, hg2] at hne
        have hlabq : M.lab (Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos)) = some (nds_A[q]'(by omega)) := by
          have hg1 : Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos) = Φ_A[q]'hq_lt := by
            rw [show Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos) = Γ[q]'(by omega) by congr 1]
            exact List.getElem_append_left hq_lt
          rw [hg1]; exact hA_lab ⟨q, hq_lt⟩
        rw [hlabq, Option.getD_some]
        exact decide_eq_false (fun hX => hXY_disj _ hX (hpost_Y q hq1 hq_lt
          (by simp only [List.length_append, List.length_map, List.length_reverse]; omega) (Nat.mod_lt _ hpos) hne'))
      · have hq_eq : q = Φ_A.length := by omega
        have hm1 : (s₁ + d + 1) % Γ.length = Φ_A.length := by
          dsimp only [s₁]
          rw [show Φ_A.length + d + 1 = Φ_A.length + Γ.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨uY, huY, hlabY⟩ := hB_head_lab
        have hg1 : Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos) = M.t0 (Φ_B[Φ_B.length - 1]'(by omega)) := by
          rw [show Γ[(s₁ + d + 1) % Γ.length]'(Nat.mod_lt _ hpos) = Γ[Φ_A.length]'(by omega) by congr 1]
          dsimp only [Γ]
          rw [List.getElem_append_right (le_refl _), List.getElem_map, List.getElem_reverse]
          congr 2; omega
        rw [hg1, hlabY, Option.getD_some]
        exact decide_eq_false (fun hX => hXY_disj _ hX huY))
  rw [hpar, hside1, hside2]; rfl


end

end MinorDecomp
