/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.RegretShortcut
import MinorDecomp.Wram.FastArithHook

/-!
# `[FLPSZ]` Regret Rerouting and Cost Decrease

This file proves `FlpszInstance.reroute_witness_decreases_cost`: given a regret segment
`seg = (e, (a, b))` of `M' = I.repWitness M` with deepest frame `h_star`, a vertex `v_hit` on
`Frame[h_star]` strictly between `p_idx` and `q_idx` along `D.Q`, and a shortcut path `R` in
`I.D.plane` along `Frame[t_cut]` (strictly less deep than `h_star`, inside `Frame[ℓ - d₂ .. ℓ + d₂]`
and `vacantRow` of quadrant `y`) whose internal vertices avoid `M'.realization.verts`, rerouting
`M.varphi e` through the flap-expanded walk `R_G` produces a valid witness `M_new : RootedTopoMinor H I.G`
preserving `phi`, `(ℓ, d₁)`-terminal-freeness, `(ℓ, d₁, α)`-vacancy, crossing bounds for every
`(side', y')`, exterior vertices/edges outside `I.extRegion (W.frameBandVerts ℓ d₁)`, and strictly
decreasing `regretCostOfWitness` under `costLt`.
-/

namespace MinorDecomp

namespace FlpszInstance

/-! ## Part 1: Helpers for Walk Splitting and Flap-Interior Disjointness -/

private theorem walk_support_zero_r {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
  cases w <;> rfl

private theorem walk_support_last_r {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[w.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
  have h := SimpleGraph.Walk.getLast_support w
  rw [List.getLast_eq_getElem] at h
  simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using h

private theorem list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i j : ℕ} (hi : i < l₁.length) (hj : j < l₂.length) (hij : i = j) :
    l₁[i]'hi = l₂[j]'hj := by
  subst h hij; rfl

private theorem walk_adj_at_idx {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (m : ℕ) (hm : m < w.length) :
    G.Adj (w.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega))
          (w.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  induction w generalizing m with
  | nil => simp at hm
  | @cons x₁ x₂ _ h12 rest ih =>
    cases m with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [walk_support_zero_r rest]; exact h12
    | succ m' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih m' (by simp at hm; omega)

private theorem walk_edge_at_idx {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (m : ℕ) (hm : m < w.length) :
    s(w.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
      w.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ w.edges := by
  induction w generalizing m with
  | nil => simp at hm
  | @cons x₁ x₂ _ h12 rest ih =>
    cases m with
    | zero =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; left
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [walk_support_zero_r rest]
    | succ m' =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; right
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih m' (by simp at hm; omega)

private theorem mem_tail_dropLast_of_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {x : V} (hx : x ∈ w.support) (hu : x ≠ u) (hv : x ≠ v) :
    x ∈ w.support.tail.dropLast := by
  cases w with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact absurd hx hu
  | @cons u' w' v' _ rest =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact absurd rfl hu
    · rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      have hne_last : x ≠ rest.support.getLast (SimpleGraph.Walk.support_ne_nil rest) := by
        rwa [SimpleGraph.Walk.getLast_support]
      have hdl : rest.support = rest.support.dropLast ++ [rest.support.getLast (SimpleGraph.Walk.support_ne_nil rest)] :=
        (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil rest)).symm
      rw [hdl, List.mem_append, List.mem_singleton] at hrest
      exact hrest.resolve_right hne_last

public theorem regretFrameCol_lt {q ℓ d₁ t : ℕ} (hℓd₁ : ℓ + d₁ < q) (ht : t ≤ ℓ + d₁)
    (y : Workspace.Quadrant) : regretFrameCol q y t < 2 * q := by
  cases y <;> dsimp only [regretFrameCol] <;> omega

private def sideExtremum (side : Workspace.SegmentSide) (S : Finset ℕ) (hS : S.Nonempty) : ℕ :=
  match side with
  | .exterior => S.min' hS
  | .interior => S.max' hS

/-- Splitting a simple path `w_G` in `I.G.graph` at a `G0`-vertex appearing at index `idx` of
`I.repWalk w_G`, so `w_G = p.append q` and `(I.repWalk p).length = idx`. -/
private theorem split_G_walk_at_rep_idx (I : FlpszInstance) {s t : ℕ}
    (w_G : I.G.graph.adj.Walk s t) (hw_p : w_G.IsPath)
    {idx : ℕ} (hidx : idx ≤ (I.repWalk w_G).length)
    (hxG0 : (I.repWalk w_G).support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts) :
    let x := (I.repWalk w_G).support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega)
    ∃ (p : I.G.graph.adj.Walk s x) (q : I.G.graph.adj.Walk x t),
      w_G = p.append q ∧ (I.repWalk p).length = idx ∧
      I.repWalk w_G = (I.repWalk p).append (I.repWalk q) := by
  intro x
  have hx_rep : x ∈ (I.repWalk w_G).support := List.getElem_mem _
  have hx_G : x ∈ w_G.support := (I.repWalk_props w_G).1 x hx_rep
  obtain ⟨p, q, hEq⟩ := walk_split_at_mem w_G hx_G
  have hrep_eq : I.repWalk w_G = (I.repWalk p).append (I.repWalk q) := by
    rw [hEq, I.repWalk_append_of_mem_G0 p q hxG0]
  have hrep_p : (I.repWalk w_G).IsPath := (I.repWalk_props w_G).2.2.1 hw_p
  have hlen_p : (I.repWalk p).length = idx := by
    have hsup_eq : (I.repWalk w_G).support = (I.repWalk p).support.dropLast ++ (I.repWalk q).support := by
      rw [hrep_eq, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
    have hdl : (I.repWalk p).support.dropLast.length = (I.repWalk p).length := by
      rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
    have hlp_le : (I.repWalk p).length ≤ (I.repWalk w_G).length := by
      rw [hrep_eq, SimpleGraph.Walk.length_append]; omega
    have hget_lp : (I.repWalk w_G).support[(I.repWalk p).length]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := by
      have h1 : (I.repWalk w_G).support[(I.repWalk p).length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          ((I.repWalk p).support.dropLast ++ (I.repWalk q).support)[(I.repWalk p).length]'(by
            rw [← hsup_eq, SimpleGraph.Walk.length_support]; omega) := by congr 1
      rw [h1, List.getElem_append_right (by rw [hdl])]
      have hsub : (I.repWalk p).length - (I.repWalk p).support.dropLast.length = 0 := by rw [hdl]; omega
      have h0 : (I.repWalk q).support[(I.repWalk p).length - (I.repWalk p).support.dropLast.length]'(by
          rw [SimpleGraph.Walk.length_support]; omega) =
          (I.repWalk q).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1
      rw [h0, walk_support_zero_r]
    have hinj := List.nodup_iff_injective_getElem.mp hrep_p.support_nodup
    exact Fin.mk.inj (hinj (a₁ := ⟨(I.repWalk p).length, by rw [SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨idx, by rw [SimpleGraph.Walk.length_support]; omega⟩) hget_lp)
  exact ⟨p, q, hEq, hlen_p, hrep_eq⟩

/-- Any simple path `p` in `I.G.graph` whose endpoints lie outside `I.D.interior F` and which has
no edges between `I.A` and `F.verts`, if it visits `I.D.interior F`, must contain TWO DISTINCT
ports of `F` in `p.support` (hence in `(I.repWalk p).support`). -/
private theorem two_ports_of_mem_flap_interior (I : FlpszInstance)
    {F : FinSimpleGraph} (hF : F ∈ I.D.flaps)
    {s t : ℕ} (p : I.G.graph.adj.Walk s t) (hp : p.IsPath)
    (hs_not : s ∉ I.D.interior F) (ht_not : t ∉ I.D.interior F)
    (hnoA : ∀ a ∈ I.A, ∀ x ∈ F.verts, s(a, x) ∉ p.edges)
    {x : ℕ} (hx_sup : x ∈ p.support) (hxI : x ∈ I.D.interior F) :
    ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁ ∈ I.D.ports F ∧ p₂ ∈ I.D.ports F ∧
      p₁ ∈ (I.repWalk p).support ∧ p₂ ∈ (I.repWalk p).support := by
  classical
  obtain ⟨ix, hix, hix_eq⟩ := List.mem_iff_getElem.mp hx_sup
  have hlen := SimpleGraph.Walk.length_support p
  have h0_not : p.support[0]'(by omega) ∉ I.D.interior F := by rw [walk_support_zero_r]; exact hs_not
  have hL_not : p.support[p.length]'(by omega) ∉ I.D.interior F := by rw [walk_support_last_r]; exact ht_not
  have hix0 : 0 < ix := by
    by_contra h; have : ix = 0 := by omega
    have hget : p.support[0]'(by omega) = x := (by congr 1; omega : p.support[0]'(by omega) = p.support[ix]'hix).trans hix_eq
    exact h0_not (hget.symm ▸ hxI)
  have hixL : ix < p.length := by
    by_contra h; have : ix = p.length := by omega
    have hget : p.support[p.length]'(by omega) = x := (by congr 1; omega : p.support[p.length]'(by omega) = p.support[ix]'hix).trans hix_eq
    exact hL_not (hget.symm ▸ hxI)
  have hstep_port : ∀ (k : ℕ) (hk : k < p.length) (a b : ℕ),
      ((a = p.support[k]'(by omega) ∧ b = p.support[k + 1]'(by omega)) ∨
       (a = p.support[k + 1]'(by omega) ∧ b = p.support[k]'(by omega))) →
      a ∈ I.D.interior F → b ∉ I.D.interior F → b ∈ I.D.ports F := by
    intro k hk a b hpair haI hbnot
    have hadj : I.G.graph.adj.Adj a b := by
      have hs := walk_adj_at_idx p k hk
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hs; exact hs.symm
    have hedge : s(a, b) ∈ p.edges := by
      have hs := walk_edge_at_idx p k hk
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hs; rwa [Sym2.eq_swap]
    have hbA : b ∉ I.A := fun hbA =>
      hnoA b hbA a (Finset.mem_sdiff.mp haI).1 (by rwa [Sym2.eq_swap])
    have hFadj : F.adj.Adj a b := I.adj_of_mem_flap_interior hF haI hbA hadj
    have hbF : b ∈ F.verts := (F.adj_verts a b hFadj).2
    refine Finset.mem_inter.mpr ⟨hbF, ?_⟩
    by_contra hnotG0; exact hbnot (Finset.mem_sdiff.mpr ⟨hbF, hnotG0⟩)
  -- Last index `< ix` outside `I.D.interior F`
  let S₁ := (Finset.range ix).filter fun k => ∃ hk : k < p.support.length, p.support[k]'hk ∉ I.D.interior F
  have hS1_ne : S₁.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hix0, by omega, h0_not⟩⟩
  let i₁ := S₁.max' hS1_ne
  rcases Finset.mem_filter.mp (Finset.max'_mem S₁ hS1_ne) with ⟨hi1_r, _, hi1_not⟩
  have hi1_lt : i₁ < ix := Finset.mem_range.mp hi1_r
  have hi1_succ_I : p.support[i₁ + 1]'(by omega) ∈ I.D.interior F := by
    by_contra hnot
    by_cases hmeq : i₁ + 1 = ix
    · have hget : p.support[i₁ + 1]'(by omega) = x :=
        (by congr 1 : p.support[i₁ + 1]'(by omega) = p.support[ix]'hix).trans hix_eq
      exact hnot (hget.symm ▸ hxI)
    · have hmS : i₁ + 1 ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hnot⟩
      have := Finset.le_max' S₁ (i₁ + 1) hmS; omega
  have hp1_port : p.support[i₁]'(by omega) ∈ I.D.ports F :=
    hstep_port i₁ (by omega) _ _ (Or.inr ⟨rfl, rfl⟩) hi1_succ_I hi1_not
  -- First index `> ix` outside `I.D.interior F`
  let S₂ := (Finset.Icc (ix + 1) p.length).filter fun k => ∃ hk : k < p.support.length, p.support[k]'hk ∉ I.D.interior F
  have hS2_ne : S₂.Nonempty := ⟨p.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega, hL_not⟩⟩
  let i₂ := S₂.min' hS2_ne
  rcases Finset.mem_filter.mp (Finset.min'_mem S₂ hS2_ne) with ⟨hi2_i, _, hi2_not⟩
  rcases Finset.mem_Icc.mp hi2_i with ⟨hi2_ge, hi2_le⟩
  have hi2_prev_I : p.support[i₂ - 1]'(by omega) ∈ I.D.interior F := by
    by_contra hnot
    by_cases hmeq : i₂ - 1 = ix
    · have hget : p.support[i₂ - 1]'(by omega) = x :=
        (by congr 1 : p.support[i₂ - 1]'(by omega) = p.support[ix]'hix).trans hix_eq
      exact hnot (hget.symm ▸ hxI)
    · have hmS : i₂ - 1 ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hnot⟩
      have := Finset.min'_le S₂ (i₂ - 1) hmS; omega
  have hp2_port : p.support[i₂]'(by omega) ∈ I.D.ports F :=
    hstep_port (i₂ - 1) (by omega) _ _
      (Or.inl ⟨rfl, by congr 1; omega⟩) hi2_prev_I hi2_not
  have hne : p.support[i₁]'(by omega) ≠ p.support[i₂]'(by omega) := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hp.support_nodup
    have := Fin.mk.inj (hinj (a₁ := ⟨i₁, by omega⟩) (a₂ := ⟨i₂, by omega⟩) heq); omega
  exact ⟨p.support[i₁]'(by omega), p.support[i₂]'(by omega), hne, hp1_port, hp2_port,
    (I.repWalk_props p).2.1 _ (List.getElem_mem _) (Finset.mem_inter.mp hp1_port).2,
    (I.repWalk_props p).2.1 _ (List.getElem_mem _) (Finset.mem_inter.mp hp2_port).2⟩

/-- Four distinct vertices cannot all lie in a set of cardinality `≤ 3`. -/
private theorem no_four_in_card_le_three {S : Finset ℕ} (hS : S.card ≤ 3)
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : False := by
  have hsub : ({a, b} ∪ {c, d} : Finset ℕ) ⊆ S := by
    intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl) <;> assumption
  have hdisj : Disjoint ({a, b} : Finset ℕ) {c, d} := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      first | exact hac rfl | exact had rfl | exact hbc rfl | exact hbd rfl
  have hc1 := Finset.card_pair hab
  have hc2 := Finset.card_pair hcd
  have hcu := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_card hsub
  omega

/-- Generic helper: for a walk `w = P₁ ++ M_mid ++ S₂` where `M_mid` has endpoints in
`Frame[ℓ - d₁] ∪ Frame[ℓ + d₁]` and all internal vertices in `W.strictBandVerts ℓ d₁`,
every `(ℓ, d₁)`-annulus segment `(a', b')` of `w` lies either inside `P₁` (`b' ≤ P₁.length`),
inside `S₂` (`P₁.length + M_mid.length ≤ a'`), or equals `(P₁.length, P₁.length + M_mid.length)`. -/
private theorem annulus_seg_trichotomy (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    {ℓ d₁ : ℕ} {s u₀ v₀ t : ℕ}
    (P₁ : I.repGraph.graph.adj.Walk s u₀) (M_mid : I.repGraph.graph.adj.Walk u₀ v₀)
    (S₂ : I.repGraph.graph.adj.Walk v₀ t)
    (hM_pos : 1 ≤ M_mid.length)
    (hu₀_end : u₀ ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁))
    (hv₀_end : v₀ ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁))
    (hM_int : ∀ k (hk : k ≤ M_mid.length), 0 < k → k < M_mid.length →
      M_mid.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁)
    {a' b' : ℕ} (hab' : a' < b') (hb' : b' ≤ (P₁.append (M_mid.append S₂)).length)
    (ha'_end : (P₁.append (M_mid.append S₂)).support[a']'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁))
    (hb'_end : (P₁.append (M_mid.append S₂)).support[b']'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁))
    (hint' : ∀ k (hk : k ≤ (P₁.append (M_mid.append S₂)).length), a' < k → k < b' →
      (P₁.append (M_mid.append S₂)).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
        W.strictBandVerts ℓ d₁) :
    b' ≤ P₁.length ∨ P₁.length + M_mid.length ≤ a' ∨ (a' = P₁.length ∧ b' = P₁.length + M_mid.length) := by
  set w := P₁.append (M_mid.append S₂)
  have hlen_w : w.length = P₁.length + (M_mid.length + S₂.length) := by simp [w]
  have hdisj : Disjoint (W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁)) (W.strictBandVerts ℓ d₁) := by
    rw [Finset.disjoint_left]; intro z hE hS
    rcases (W.mem_strictBandVerts_iff ℓ d₁ z).mp hS with ⟨t', ht1, ht2, hzt⟩
    rcases Finset.mem_union.mp hE with h1 | h2
    · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ - d₁ ≠ t')) h1 hzt
    · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ + d₁ ≠ t')) h2 hzt
  have hsup_w : w.support = P₁.support.dropLast ++ (M_mid.support.dropLast ++ S₂.support) := by
    simp only [w, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
  have hdl1 : P₁.support.dropLast.length = P₁.length := by rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have hdlM : M_mid.support.dropLast.length = M_mid.length := by rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have hget_a : w.support[P₁.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = u₀ := by
    have h1 : w.support[P₁.length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (P₁.support.dropLast ++ (M_mid.support.dropLast ++ S₂.support))[P₁.length]'(by
          rw [← hsup_w, SimpleGraph.Walk.length_support]; omega) := by congr 1
    rw [h1, List.getElem_append_right (by rw [hdl1]),
      List.getElem_append_left (by rw [hdl1, hdlM]; omega),
      List.getElem_dropLast (by rw [hdl1, hdlM]; omega)]
    have h0 : M_mid.support[P₁.length - P₁.support.dropLast.length]'(by rw [SimpleGraph.Walk.length_support, hdl1]; omega) =
        M_mid.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; rw [hdl1]; omega
    exact h0.trans (walk_support_zero_r M_mid)
  have hget_b : w.support[P₁.length + M_mid.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v₀ := by
    have h1 : w.support[P₁.length + M_mid.length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (P₁.support.dropLast ++ (M_mid.support.dropLast ++ S₂.support))[P₁.length + M_mid.length]'(by
          rw [← hsup_w, SimpleGraph.Walk.length_support]; omega) := by congr 1
    rw [h1, List.getElem_append_right (by rw [hdl1]; omega),
      List.getElem_append_right (by rw [hdl1, hdlM]; omega)]
    have h0 : S₂.support[P₁.length + M_mid.length - P₁.support.dropLast.length - M_mid.support.dropLast.length]'(by
        rw [SimpleGraph.Walk.length_support, hdl1, hdlM]; omega) =
        S₂.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; rw [hdl1, hdlM]; omega
    exact h0.trans (walk_support_zero_r S₂)
  have hget_mid : ∀ k (hk1 : P₁.length < k) (hk2 : k < P₁.length + M_mid.length),
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁ := by
    intro k hk1 hk2
    have h1 : w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (P₁.support.dropLast ++ (M_mid.support.dropLast ++ S₂.support))[k]'(by
          rw [← hsup_w, SimpleGraph.Walk.length_support]; omega) := by congr 1
    rw [h1, List.getElem_append_right (by rw [hdl1]; omega),
      List.getElem_append_left (by rw [hdl1, hdlM]; omega),
      List.getElem_dropLast (by rw [hdl1, hdlM]; omega)]
    exact hM_int (k - P₁.support.dropLast.length) (by rw [hdl1]; omega) (by rw [hdl1]; omega) (by rw [hdl1]; omega)
  have ha'_not_mid : ¬ (P₁.length < a' ∧ a' < P₁.length + M_mid.length) := fun ⟨h1, h2⟩ =>
    Finset.disjoint_left.mp hdisj ha'_end (hget_mid a' h1 h2)
  have hb'_not_mid : ¬ (P₁.length < b' ∧ b' < P₁.length + M_mid.length) := fun ⟨h1, h2⟩ =>
    Finset.disjoint_left.mp hdisj hb'_end (hget_mid b' h1 h2)
  have hnot_str_a : ¬ (a' < P₁.length ∧ P₁.length < b') := fun ⟨h1, h2⟩ =>
    Finset.disjoint_left.mp hdisj (hget_a ▸ hu₀_end) (hint' P₁.length (by omega) h1 h2)
  have hnot_str_b : ¬ (a' < P₁.length + M_mid.length ∧ P₁.length + M_mid.length < b') := fun ⟨h1, h2⟩ =>
    Finset.disjoint_left.mp hdisj (hget_b ▸ hv₀_end) (hint' (P₁.length + M_mid.length) (by omega) h1 h2)
  omega

/-- Index access helper for `P₁ ++ M_mid ++ S₂`. -/
private theorem triple_append_getElem {V : Type*} {G : SimpleGraph V} {s u₀ v₀ t : V}
    (P₁ : G.Walk s u₀) (M_mid : G.Walk u₀ v₀) (S₂ : G.Walk v₀ t) :
    let w := P₁.append (M_mid.append S₂)
    (∀ (k : ℕ) (hk : k ≤ P₁.length),
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; simp [w]; omega) =
        P₁.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
    (∀ (k : ℕ) (hk : k ≤ M_mid.length),
      w.support[P₁.length + k]'(by rw [SimpleGraph.Walk.length_support]; simp [w]; omega) =
        M_mid.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
    (∀ (k : ℕ) (hk : k ≤ S₂.length),
      w.support[P₁.length + M_mid.length + k]'(by rw [SimpleGraph.Walk.length_support]; simp [w]; omega) =
        S₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  intro w
  have hsup : w.support = P₁.support.dropLast ++ (M_mid.support.dropLast ++ S₂.support) := by
    simp only [w, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
  have hdl1 : P₁.support.dropLast.length = P₁.length := by rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have hdlM : M_mid.support.dropLast.length = M_mid.length := by rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have hpart3 : ∀ (k : ℕ) (hk : k ≤ S₂.length),
      w.support[P₁.length + M_mid.length + k]'(by rw [SimpleGraph.Walk.length_support]; simp [w]; omega) =
        S₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro k hk
    have h1 : w.support[P₁.length + M_mid.length + k]'(by rw [SimpleGraph.Walk.length_support]; simp [w]; omega) =
        (P₁.support.dropLast ++ (M_mid.support.dropLast ++ S₂.support))[P₁.length + M_mid.length + k]'(by
          rw [← hsup, SimpleGraph.Walk.length_support]; simp [w]; omega) := by congr 1
    rw [h1, List.getElem_append_right (by rw [hdl1]; omega),
      List.getElem_append_right (by rw [hdl1, hdlM]; omega)]
    congr 1; rw [hdl1, hdlM]; omega
  have hpart2 : ∀ (k : ℕ) (hk : k ≤ M_mid.length),
      w.support[P₁.length + k]'(by rw [SimpleGraph.Walk.length_support]; simp [w]; omega) =
        M_mid.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro k hk
    by_cases hlt : k < M_mid.length
    · have h1 : w.support[P₁.length + k]'(by rw [SimpleGraph.Walk.length_support]; simp [w]; omega) =
          (P₁.support.dropLast ++ (M_mid.support.dropLast ++ S₂.support))[P₁.length + k]'(by
            rw [← hsup, SimpleGraph.Walk.length_support]; simp [w]; omega) := by congr 1
      rw [h1, List.getElem_append_right (by rw [hdl1]; omega),
        List.getElem_append_left (by rw [hdl1, hdlM]; omega),
        List.getElem_dropLast (by rw [hdl1, hdlM]; omega)]
      congr 1; rw [hdl1]; omega
    · have hk_eq : k = M_mid.length := by omega
      subst hk_eq
      have h3 : w.support[P₁.length + M_mid.length]'(by rw [SimpleGraph.Walk.length_support]; simp [w]) =
          S₂.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
        simpa only [Nat.add_zero] using hpart3 0 (Nat.zero_le _)
      rw [h3, walk_support_zero_r S₂, walk_support_last_r M_mid]
  refine ⟨?_, hpart2, hpart3⟩
  intro k hk
  by_cases hlt : k < P₁.length
  · have h1 : w.support[k]'(by rw [SimpleGraph.Walk.length_support]; simp [w]; omega) =
        (P₁.support.dropLast ++ (M_mid.support.dropLast ++ S₂.support))[k]'(by
          rw [← hsup, SimpleGraph.Walk.length_support]; simp [w]; omega) := by congr 1
    rw [h1, List.getElem_append_left (by rw [hdl1]; exact hlt), List.getElem_dropLast (by rw [hdl1]; exact hlt)]
  · have hk_eq : k = P₁.length := by omega
    subst hk_eq
    have h2 : w.support[P₁.length]'(by rw [SimpleGraph.Walk.length_support]; simp [w]) =
        M_mid.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
      simpa only [Nat.add_zero] using hpart2 0 (Nat.zero_le _)
    rw [h2, walk_support_zero_r M_mid, walk_support_last_r P₁]

/-- Helper: a flap touching `U` has all its vertices in `I.extRegion U`. -/
private theorem flap_verts_sub_extRegion (I : FlpszInstance) {U : Finset ℕ}
    {F : FinSimpleGraph} (hF : F ∈ I.D.flaps) {x : ℕ} (hxF : x ∈ F.verts) (hxU : x ∈ U) :
    F.verts ⊆ I.extRegion U := by
  intro z hz
  refine Finset.mem_union_right _ ?_
  have hmem_filt : F ∈ I.D.flaps.filter fun F' => decide ((F'.verts ∩ U).Nonempty) :=
    List.mem_filter.mpr ⟨hF, decide_eq_true ⟨x, Finset.mem_inter.mpr ⟨hxF, hxU⟩⟩⟩
  have hfold : ∀ (L : List FinSimpleGraph), F ∈ L → z ∈ L.foldr (fun F' acc => F'.verts ∪ acc) ∅ := by
    intro L hL
    induction L with
    | nil => simp at hL
    | cons F' rest ih =>
      simp only [List.foldr_cons, Finset.mem_union]
      rcases List.mem_cons.mp hL with rfl | hL'
      · exact Or.inl hz
      · exact Or.inr (ih hL')
  exact hfold _ hmem_filt

/-- Any walk `p` in `I.G.graph` whose `I.repWalk p` stays in `W.frameBandVerts ℓ d₁` and which
has no edge between `I.A` and `I.extRegion (W.frameBandVerts ℓ d₁)` stays entirely inside
`I.extRegion (W.frameBandVerts ℓ d₁)`, with every vertex either in `W.frameBandVerts ℓ d₁` or in
`I.D.interior F` for some `F ∈ I.D.flaps`. -/
private theorem walk_sub_extRegion_of_repWalk_sub (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ : ℕ} {s t : ℕ}
    (p : I.G.graph.adj.Walk s t)
    (hrep_sub : ∀ x ∈ (I.repWalk p).support, x ∈ W.frameBandVerts ℓ d₁)
    (hnoA : ∀ a ∈ I.A, ∀ x ∈ I.extRegion (W.frameBandVerts ℓ d₁), s(a, x) ∉ p.edges) :
    ∀ x ∈ p.support, x ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ x ∉ I.A ∧
      (x ∈ W.frameBandVerts ℓ d₁ ∨ ∃ F ∈ I.D.flaps, x ∈ I.D.interior F) := by
  have hlen := SimpleGraph.Walk.length_support p
  have hinv : ∀ (k : ℕ) (hk : k ≤ p.length),
      let x := p.support[k]'(by omega)
      x ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ x ∉ I.A ∧
      (x ∈ W.frameBandVerts ℓ d₁ ∨ ∃ F ∈ I.D.flaps, x ∈ I.D.interior F) := by
    intro k
    induction k with
    | zero =>
      intro _
      dsimp only
      rw [walk_support_zero_r p]
      have hs_band : s ∈ W.frameBandVerts ℓ d₁ := hrep_sub s (I.repWalk p).start_mem_support
      exact ⟨Finset.mem_union_left _ hs_band,
        (I.plane_verts_sub_G (W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ hs_band))).2,
        Or.inl hs_band⟩
    | succ k ih =>
      intro hk
      dsimp only
      obtain ⟨hu_ext, huA, hu_case⟩ := ih (by omega)
      set u := p.support[k]'(by omega)
      set v := p.support[k + 1]'(by omega)
      have hadj : I.G.graph.adj.Adj u v := by
        have hs : ∀ {a b : ℕ} (w : I.G.graph.adj.Walk a b) (m : ℕ) (hm : m < w.length),
            I.G.graph.adj.Adj (w.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega))
              (w.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
          intro a b w; induction w with
          | nil => intro m hm; simp at hm
          | @cons x₁ x₂ _ h12 rest ihr =>
            intro m hm; cases m with
            | zero =>
              simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
              rw [walk_support_zero_r rest]; exact h12
            | succ m' =>
              simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
              exact ihr m' (by simp at hm; omega)
        exact hs p k (by omega)
      have hedge : s(u, v) ∈ p.edges := by
        have hs : ∀ {a b : ℕ} (w : I.G.graph.adj.Walk a b) (m : ℕ) (hm : m < w.length),
            s(w.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
              w.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ w.edges := by
          intro a b w; induction w with
          | nil => intro m hm; simp at hm
          | @cons x₁ x₂ _ h12 rest ihr =>
            intro m hm; cases m with
            | zero =>
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; left
              simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
              rw [walk_support_zero_r rest]
            | succ m' =>
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; right
              simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
              exact ihr m' (by simp at hm; omega)
        exact hs p k (by omega)
      have hvA : v ∉ I.A := fun hvA => hnoA v hvA u hu_ext (by rwa [Sym2.eq_swap])
      have hv_sup : v ∈ p.support := List.getElem_mem _
      by_cases hvG0 : v ∈ I.D.G0.verts
      · have hv_band : v ∈ W.frameBandVerts ℓ d₁ :=
          hrep_sub v ((I.repWalk_props p).2.1 v hv_sup hvG0)
        exact ⟨Finset.mem_union_left _ hv_band, hvA, Or.inl hv_band⟩
      · rcases hu_case with hu_band | ⟨F, hF, huI⟩
        · have huW : u ∈ W.verts := W.frameBandVerts_sub_verts ℓ d₁ hu_band
          have hu_notA' : u ∉ I.A'.verts := I.not_mem_A'_of_mem_workspace W huW
          have hGA : (I.G.graph.deleteVerts I.A).adj.Adj u v :=
            FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hadj, huA, hvA⟩
          have hB' : I.B'.adj.Adj u v := by
            rcases (I.sep.2.2.2.1 u v).mp hGA with hA' | hB'
            · exact absurd (I.A'.adj_verts u v hA').1 hu_notA'
            · exact hB'
          have hBstar : I.Bstar.adj.Adj u v := I.B'_adj_le hB'
          have hv_Bstar : v ∈ I.Bstar.verts := (I.Bstar.adj_verts u v hBstar).2
          have hexF : ∃ F ∈ I.D.flaps, v ∈ I.D.interior F := by
            rcases I.D.verts_cover v hv_Bstar with hvG0' | ⟨F, hF, hvF⟩
            · exact absurd hvG0' hvG0
            · exact ⟨F, hF, Finset.mem_sdiff.mpr ⟨hvF, hvG0⟩⟩
          obtain ⟨F, hF, hvI⟩ := hexF
          have hFadj : F.adj.Adj v u := I.adj_of_mem_flap_interior hF hvI huA hadj.symm
          have huF : u ∈ F.verts := (F.adj_verts v u hFadj).2
          have hv_ext : v ∈ I.extRegion (W.frameBandVerts ℓ d₁) :=
            flap_verts_sub_extRegion I hF huF hu_band (Finset.mem_sdiff.mp hvI).1
          exact ⟨hv_ext, hvA, Or.inr ⟨F, hF, hvI⟩⟩
        · have hFadj : F.adj.Adj u v := I.adj_of_mem_flap_interior hF huI hvA hadj
          have hvF : v ∈ F.verts := (F.adj_verts u v hFadj).2
          have hvI : v ∈ I.D.interior F := Finset.mem_sdiff.mpr ⟨hvF, hvG0⟩
          have hF_ext : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ d₁) := by
            -- Since `u ∈ I.D.interior F` and `u ∈ I.extRegion U`, `F` must touch `U`!
            rcases Finset.mem_union.mp hu_ext with huU | huFlaps
            · exact absurd (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ huU))
                (Finset.mem_sdiff.mp huI).2
            · have hex : ∃ F' ∈ I.D.flaps.filter (fun F' => decide ((F'.verts ∩ W.frameBandVerts ℓ d₁).Nonempty)),
                  u ∈ F'.verts := by
                have hfold : ∀ (L : List FinSimpleGraph),
                    u ∈ L.foldr (fun F' acc => F'.verts ∪ acc) ∅ → ∃ F' ∈ L, u ∈ F'.verts := by
                  intro L; induction L with
                  | nil => simp
                  | cons F' rest ihL =>
                    simp only [List.foldr_cons, Finset.mem_union]
                    rintro (h1 | h2)
                    · exact ⟨F', List.mem_cons_self, h1⟩
                    · obtain ⟨F'', h1, h2⟩ := ihL h2; exact ⟨F'', List.mem_cons_of_mem _ h1, h2⟩
                exact hfold _ huFlaps
              obtain ⟨F', hF'_filt, huF'⟩ := hex
              rcases List.mem_filter.mp hF'_filt with ⟨hF', hne'⟩
              obtain ⟨w, hw⟩ := of_decide_eq_true hne'
              have hEqF : F' = F := by
                rcases List.mem_iff_getElem.mp hF' with ⟨i', hi', rfl⟩
                rcases List.mem_iff_getElem.mp hF with ⟨i, hi, rfl⟩
                by_contra hneF
                have hij : (⟨i', hi'⟩ : Fin I.D.flaps.length) ≠ ⟨i, hi⟩ := fun h => hneF (congrArg (fun j : Fin I.D.flaps.length => I.D.flaps[j]) h)
                have hsub := I.D.flaps_inter_G0 ⟨i', hi'⟩ ⟨i, hi⟩ hij (Finset.mem_inter.mpr ⟨huF', (Finset.mem_sdiff.mp huI).1⟩)
                exact (Finset.mem_sdiff.mp huI).2 hsub
              subst hEqF
              exact flap_verts_sub_extRegion I hF (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
          exact ⟨hF_ext hvF, hvA, Or.inr ⟨F, hF, hvI⟩⟩
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  exact hinv k (by omega)

/-- Cost comparison helper for the single modified segment `(e, a, b_new)` vs `(e, a, b)`:
removing `v_hit ∈ Frame[h_star]` and only adding vertices on `Frame[t_cut]` (strictly shallower
than `h_star`) keeps all frames deeper than `h_star` untouched (`0`) and strictly lowers the
contribution at `h_star`. -/
private theorem regretCostOfSeg_strict_at_hstar (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₂ : ℕ} (side : Workspace.SegmentSide)
    {H : RootedGraph} (M' M_new' : RootedTopoMinor H I.repGraph)
    {seg_old seg_new : (ℕ × ℕ) × ℕ × ℕ}
    {h_star t_cut v_hit : ℕ}
    (hh_star : h_star = (I.regretCostOfSeg W ℓ d₂ side M' seg_old).1)
    (hh_range : ℓ - d₂ ≤ h_star ∧ h_star ≤ ℓ + d₂)
    (ht_shallower : match side with | .exterior => h_star < t_cut | .interior => t_cut < h_star)
    (hvhit_old : v_hit ∈ I.segVerts M' seg_old)
    (hvhit_fr : v_hit ∈ W.frameVerts h_star)
    (hvhit_not_new : v_hit ∉ I.segVerts M_new' seg_new)
    (hnew_sub : ∀ x ∈ I.segVerts M_new' seg_new, x ∈ I.segVerts M' seg_old ∨ x ∈ W.frameVerts t_cut) :
    let costOld := I.regretCostOfSeg W ℓ d₂ side M' seg_old
    let costNew := I.regretCostOfSeg W ℓ d₂ side M_new' seg_new
    (∀ h' : ℕ, ℓ - d₂ ≤ h' → h' ≤ ℓ + d₂ →
      (match side with | .exterior => h' < h_star | .interior => h_star < h') →
      costOld.1 ≠ h' ∧ (costNew.1 = h' → costNew.2 = 0)) ∧
    (0 < costOld.2) ∧
    (costNew.1 = h_star → costNew.2 < costOld.2) := by
  classical
  intro costOld costNew
  let vsOld := I.segVerts M' seg_old
  let hitOld := (Finset.Icc (ℓ - d₂) (ℓ + d₂)).filter fun h' => ∃ v ∈ vsOld, v ∈ W.frameVerts h'
  have hhitOld_ne : hitOld.Nonempty :=
    ⟨h_star, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hh_range, v_hit, hvhit_old, hvhit_fr⟩⟩
  have hcostOld_eq : costOld = (sideExtremum side hitOld hhitOld_ne,
      (vsOld.filter fun v => v ∈ W.frameVerts (sideExtremum side hitOld hhitOld_ne)).card) := by
    cases side <;> simp only [costOld, regretCostOfSeg, sideExtremum, vsOld, hitOld, hhitOld_ne, ↓reduceDIte]
  have hh_star_eq : h_star = sideExtremum side hitOld hhitOld_ne := by
    rw [hh_star]; change costOld.1 = _; rw [hcostOld_eq]
  have hcostOld_2 : costOld.2 = (vsOld.filter fun v => v ∈ W.frameVerts h_star).card := by
    rw [hcostOld_eq, ← hh_star_eq]
  have hpos_old : 0 < costOld.2 := by
    rw [hcostOld_2]
    exact Finset.card_pos.mpr ⟨v_hit, Finset.mem_filter.mpr ⟨hvhit_old, hvhit_fr⟩⟩
  let vsNew := I.segVerts M_new' seg_new
  let hitNew := (Finset.Icc (ℓ - d₂) (ℓ + d₂)).filter fun h' => ∃ v ∈ vsNew, v ∈ W.frameVerts h'
  refine ⟨?_, hpos_old, ?_⟩
  · intro h' h1 h2 hdeep
    refine ⟨?_, ?_⟩
    · rw [← hh_star]; cases side <;> dsimp only at hdeep <;> omega
    · intro hEqNew
      by_cases hne : hitNew.Nonempty
      · exfalso
        have hcostNew_1 : costNew.1 = sideExtremum side hitNew hne := by
          cases side <;> simp only [costNew, regretCostOfSeg, sideExtremum, vsNew, hitNew, hne, ↓reduceDIte]
        have hh'_in : h' ∈ hitNew := by
          rw [← hEqNew, hcostNew_1]
          cases side <;> dsimp only [sideExtremum]
          · exact Finset.min'_mem hitNew hne
          · exact Finset.max'_mem hitNew hne
        rcases Finset.mem_filter.mp hh'_in with ⟨_, v, hv_new, hv_fr⟩
        have hv_old : v ∈ vsOld := by
          rcases hnew_sub v hv_new with h | ht
          · exact h
          · exfalso
            have hne_ht : h' ≠ t_cut := by cases side <;> dsimp only at hdeep ht_shallower <;> omega
            exact Finset.disjoint_left.mp (W.frameVerts_disjoint hne_ht) hv_fr ht
        have hh'_old : h' ∈ hitOld := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, v, hv_old, hv_fr⟩
        cases side <;> dsimp only [sideExtremum] at hdeep hh_star_eq
        · have := Finset.min'_le hitOld h' hh'_old; omega
        · have := Finset.le_max' hitOld h' hh'_old; omega
      · simp only [costNew, regretCostOfSeg, vsNew, hitNew, hne, ↓reduceDIte]
  · intro hEqNew
    by_cases hne : hitNew.Nonempty
    · have hcostNew_2 : costNew.2 = (vsNew.filter fun v => v ∈ W.frameVerts h_star).card := by
        have hc2 : costNew.2 = (vsNew.filter fun v => v ∈ W.frameVerts costNew.1).card := by
          cases side <;> simp only [costNew, regretCostOfSeg, vsNew, hitNew, hne, ↓reduceDIte]
        rw [hc2, hEqNew]
      rw [hcostNew_2, hcostOld_2]
      have hsub : (vsNew.filter fun v => v ∈ W.frameVerts h_star) ⊆
          (vsOld.filter fun v => v ∈ W.frameVerts h_star).erase v_hit := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hv_new, hv_fr⟩
        refine Finset.mem_erase.mpr ⟨fun h => hvhit_not_new (h ▸ hv_new), Finset.mem_filter.mpr ⟨?_, hv_fr⟩⟩
        rcases hnew_sub v hv_new with h | ht
        · exact h
        · exfalso
          have hne_ht : h_star ≠ t_cut := by cases side <;> dsimp only at ht_shallower <;> omega
          exact Finset.disjoint_left.mp (W.frameVerts_disjoint hne_ht) hv_fr ht
      have hle := Finset.card_le_card hsub
      have her := Finset.card_erase_lt_of_mem (s := vsOld.filter fun v => v ∈ W.frameVerts h_star)
        (Finset.mem_filter.mpr ⟨hvhit_old, hvhit_fr⟩)
      omega
    · have hc2 : costNew.2 = 0 := by simp only [costNew, regretCostOfSeg, vsNew, hitNew, hne, ↓reduceDIte]
      omega

/-! ## Part 2: Constructing the Rerouted Witness `M_new` -/

/-- Split a walk `w = p ++ q` and access elements of `p` and `q`. -/
private theorem append_getElem_left_right {V : Type*} {G : SimpleGraph V} {s m t : V}
    (p : G.Walk s m) (q : G.Walk m t) :
    (∀ (k : ℕ) (hk : k ≤ p.length),
      (p.append q).support[k]'(by rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_append]; omega) =
        p.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
    (∀ (k : ℕ) (hk : k ≤ q.length),
      (p.append q).support[p.length + k]'(by rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_append]; omega) =
        q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  have h := triple_append_getElem p q .nil
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simpa only [SimpleGraph.Walk.append_nil] using h.1 k hk
  · simpa only [SimpleGraph.Walk.append_nil] using h.2.1 k hk

/-- Helper: `R_G` (the flap-expansion of a shortcut path `R` whose internal vertices avoid
`M'.realization.verts`) is disjoint from `M.terminals`, from every other edge walk `M.varphi e'`,
and from `pref₁` and `suff₂`. -/
private theorem rg_disjoint_from_M_and_ends (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ : ℕ}
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    {e : ℕ × ℕ} (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2)
    {a b p_idx q_idx : ℕ}
    (hab : a < b) (hb : b ≤ ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).length)
    (hp0 : 0 < p_idx) (hpq : p_idx < q_idx) (hqL : q_idx < b - a)
    {uR vR : ℕ}
    (R : I.D.plane.adj.Walk uR vR)
    (huR_eq : uR = ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[a + p_idx]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hvR_eq : vR = ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[a + q_idx]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hR_band : ∀ x ∈ R.support, x ∈ W.frameBandVerts ℓ d₁)
    (hR_int_disj : ∀ x ∈ R.support.tail.dropLast, x ∉ (I.repWitness M).realization.verts)
    {sR tR : ℕ} (R_G : I.G.graph.adj.Walk sR tR)
    (hRG_v : ∀ x ∈ R_G.support, x ∈ R.support ∨
      ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
        ∃ r₁ r₂ : ℕ, r₁ ≠ r₂ ∧ r₁ ∈ R.support ∧ r₂ ∈ R.support ∧ r₁ ∈ I.D.ports F ∧ r₂ ∈ I.D.ports F)
    (hRG_ext : ∀ x ∈ R_G.support, x ∈ I.extRegion (W.frameBandVerts ℓ d₁))
    {u₀ v₀ : ℕ}
    (pref₁ : I.G.graph.adj.Walk (M.phi e.1) u₀) (hpref1_path : pref₁.IsPath)
    (hu0_G0 : u₀ ∈ I.D.G0.verts)
    (hpref1_edges : ∀ ed ∈ pref₁.edges, ed ∈ (M.varphi e.1 e.2 hp.1 hp.2).edges)
    (hpref1_len : (I.repWalk pref₁).length = a)
    (hpref1_get : ∀ (k : ℕ) (hk : k ≤ a),
      (I.repWalk pref₁).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (suff₂ : I.G.graph.adj.Walk v₀ (M.phi e.2)) (hsuff2_path : suff₂.IsPath)
    (hv0_G0 : v₀ ∈ I.D.G0.verts)
    (hsuff2_edges : ∀ ed ∈ suff₂.edges, ed ∈ (M.varphi e.1 e.2 hp.1 hp.2).edges)
    (hsuff2_len : (I.repWalk suff₂).length = ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).length - b)
    (hsuff2_get : ∀ (k : ℕ) (hk : k ≤ (I.repWalk suff₂).length),
      (I.repWalk suff₂).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[b + k]'(by rw [SimpleGraph.Walk.length_support]; omega)) :
    (∀ x ∈ R_G.support, x ∉ M.terminals) ∧
    (∀ (u' v' : ℕ) (hlt' : u' < v') (hadj' : H.graph.adj.Adj u' v'),
      (u', v') ≠ e → ∀ x ∈ R_G.support, x ∉ (M.varphi u' v' hlt' hadj').support) ∧
    (∀ x ∈ R_G.support, x ∉ pref₁.support) ∧
    (∀ x ∈ R_G.support, x ∉ suff₂.support) := by
  classical
  set M' := I.repWitness M
  set w_G := M.varphi e.1 e.2 hp.1 hp.2
  set w_old := M'.varphi e.1 e.2 hp.1 hp.2
  have hw_old_path : w_old.IsPath := (I.repWalk_props w_G).2.2.1 (M.varphi_isPath e.1 e.2 hp.1 hp.2)
  have hlenW := SimpleGraph.Walk.length_support w_old
  have hR_W : ∀ x ∈ R.support, x ∈ W.verts := fun x hx => W.frameBandVerts_sub_verts ℓ d₁ (hR_band x hx)
  have hRG_disj : ∀ {s' t' : ℕ} (p : I.G.graph.adj.Walk s' t'), p.IsPath →
      (∀ F ∈ I.D.flaps, F.verts ⊆ I.extRegion (W.frameBandVerts ℓ d₁) → s' ∉ I.D.interior F ∧ t' ∉ I.D.interior F) →
      (∀ a' ∈ I.A, ∀ x ∈ I.extRegion (W.frameBandVerts ℓ d₁), s(a', x) ∉ p.edges) →
      (∀ x ∈ R.support, x ∉ (I.repWalk p).support) →
      ∀ x ∈ R_G.support, x ∉ p.support := by
    intro s' t' p hp_p hends hnoA hdisjR x hxRG hxp
    rcases hRG_v x hxRG with hxR | ⟨F, hF, hxI, r₁, r₂, hr12, hr1R, hr2R, hr1P, hr2P⟩
    · have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (hR_W x hxR)
      exact hdisjR x hxR ((I.repWalk_props p).2.1 x hxp hxG0)
    · have hF_ext : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ d₁) :=
        flap_verts_sub_extRegion I hF (Finset.mem_inter.mp hr1P).1 (hR_band r₁ hr1R)
      obtain ⟨hs_not, ht_not⟩ := hends F hF hF_ext
      obtain ⟨p₁, p₂, hp12, hp1P, hp2P, hp1_rep, hp2_rep⟩ :=
        two_ports_of_mem_flap_interior I hF p hp_p hs_not ht_not
          (fun a' ha' y' hy' => hnoA a' ha' y' (hF_ext hy')) hxp hxI
      exact no_four_in_card_le_three (I.D.flap_attach_card F hF) hr1P hr2P hp1P hp2P hr12 hp12
        (fun h => hdisjR r₁ hr1R (h ▸ hp1_rep)) (fun h => hdisjR r₁ hr1R (h ▸ hp2_rep))
        (fun h => hdisjR r₂ hr2R (h ▸ hp1_rep)) (fun h => hdisjR r₂ hr2R (h ▸ hp2_rep))
  have hR_split_case : ∀ x ∈ R.support,
      x = w_old.support[a + p_idx]'(by omega) ∨
      x = w_old.support[a + q_idx]'(by omega) ∨
      x ∉ M'.realization.verts := by
    intro x hxR
    by_cases h1 : x = uR
    · exact Or.inl (h1.trans huR_eq)
    · by_cases h2 : x = vR
      · exact Or.inr (Or.inl (h2.trans hvR_eq))
      · exact Or.inr (Or.inr (hR_int_disj x (mem_tail_dropLast_of_mem_support R hxR h1 h2)))
  have hM'_in_real : ∀ (e' : ℕ × ℕ) (hp' : e'.1 < e'.2 ∧ H.graph.adj.Adj e'.1 e'.2) (z : ℕ),
      z ∈ (M'.varphi e'.1 e'.2 hp'.1 hp'.2).support → z ∈ M'.realization.verts := by
    intro e' hp' z hz
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e', ?_, ?_⟩)
    · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(H.graph.adj_verts e'.1 e'.2 hp'.2).1, (H.graph.adj_verts e'.1 e'.2 hp'.2).2⟩, hp'.1, hp'.2⟩
    · rw [dite_eq_left_of_eq_true (eq_true hp'), List.mem_toFinset]; exact hz
  have hup_uq_int_w : ∀ (idx : ℕ) (h1 : a < idx) (h2 : idx < b),
      w_old.support[idx]'(by omega) ∈ w_old.support.tail.dropLast := by
    intro idx h1 h2
    have hinj := List.nodup_iff_injective_getElem.mp hw_old_path.support_nodup
    have hne1 : w_old.support[idx]'(by omega) ≠ M.phi e.1 := fun h => by
      have := Fin.mk.inj (hinj (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨0, by omega⟩) (h.trans (walk_support_zero_r w_old).symm)); omega
    have hne2 : w_old.support[idx]'(by omega) ≠ M.phi e.2 := fun h => by
      have := Fin.mk.inj (hinj (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨w_old.length, by omega⟩) (h.trans (walk_support_last_r w_old).symm)); omega
    exact mem_intern_of_mem_support (G := I.repGraph.graph) w_old hw_old_path (List.getElem_mem _) hne1 hne2
  have hnoA_M : ∀ (e' : ℕ × ℕ) (hp' : e'.1 < e'.2 ∧ H.graph.adj.Adj e'.1 e'.2)
      (a' : ℕ), a' ∈ I.A → ∀ x ∈ I.extRegion (W.frameBandVerts ℓ d₁),
      s(a', x) ∉ (M.varphi e'.1 e'.2 hp'.1 hp'.2).edges := fun e' hp' a' ha' x hx he =>
    htf.2 a' ha' x hx ⟨e', hp', he⟩
  refine ⟨fun x hx hxt => htf.1 x hxt (hRG_ext x hx), ?_, ?_, ?_⟩
  · intro u' v' hlt' hadj' hne'
    refine hRG_disj (M.varphi u' v' hlt' hadj') (M.varphi_isPath u' v' hlt' hadj')
      (fun F _ hF_ext => ⟨fun h1 => htf.1 (M.phi u') (Finset.mem_image_of_mem M.phi (H.graph.adj_verts u' v' hadj').1)
            (hF_ext (Finset.mem_sdiff.mp h1).1),
          fun h2 => htf.1 (M.phi v') (Finset.mem_image_of_mem M.phi (H.graph.adj_verts u' v' hadj').2)
            (hF_ext (Finset.mem_sdiff.mp h2).1)⟩)
      (hnoA_M (u', v') ⟨hlt', hadj'⟩)
      (fun x hxR hx_rep => ?_)
    rcases hR_split_case x hxR with rfl | rfl | hnotM'
    · have hne1 : w_old.support[a + p_idx]'(by omega) ≠ M.phi u' := fun h =>
        htf.1 (M.phi u') (Finset.mem_image_of_mem M.phi (H.graph.adj_verts u' v' hadj').1)
          (h ▸ Finset.mem_union_left _ (hR_band _ hxR))
      have hne2 : w_old.support[a + p_idx]'(by omega) ≠ M.phi v' := fun h =>
        htf.1 (M.phi v') (Finset.mem_image_of_mem M.phi (H.graph.adj_verts u' v' hadj').2)
          (h ▸ Finset.mem_union_left _ (hR_band _ hxR))
      exact M'.intern_disjoint e.1 e.2 hp.1 hp.2 u' v' hlt' hadj' hne'.symm _
        (hup_uq_int_w (a + p_idx) (by omega) (by omega))
        (mem_intern_of_mem_support (G := I.repGraph.graph) (M'.varphi u' v' hlt' hadj')
          (M'.varphi_isPath u' v' hlt' hadj') hx_rep hne1 hne2)
    · have hne1 : w_old.support[a + q_idx]'(by omega) ≠ M.phi u' := fun h =>
        htf.1 (M.phi u') (Finset.mem_image_of_mem M.phi (H.graph.adj_verts u' v' hadj').1)
          (h ▸ Finset.mem_union_left _ (hR_band _ hxR))
      have hne2 : w_old.support[a + q_idx]'(by omega) ≠ M.phi v' := fun h =>
        htf.1 (M.phi v') (Finset.mem_image_of_mem M.phi (H.graph.adj_verts u' v' hadj').2)
          (h ▸ Finset.mem_union_left _ (hR_band _ hxR))
      exact M'.intern_disjoint e.1 e.2 hp.1 hp.2 u' v' hlt' hadj' hne'.symm _
        (hup_uq_int_w (a + q_idx) (by omega) (by omega))
        (mem_intern_of_mem_support (G := I.repGraph.graph) (M'.varphi u' v' hlt' hadj')
          (M'.varphi_isPath u' v' hlt' hadj') hx_rep hne1 hne2)
    · exact hnotM' (hM'_in_real (u', v') ⟨hlt', hadj'⟩ x hx_rep)
  · refine hRG_disj pref₁ hpref1_path
      (fun F _ hF_ext => ⟨fun h1 => htf.1 (M.phi e.1) (Finset.mem_image_of_mem M.phi (H.graph.adj_verts e.1 e.2 hp.2).1)
            (hF_ext (Finset.mem_sdiff.mp h1).1),
          fun h2 => (Finset.mem_sdiff.mp h2).2 hu0_G0⟩)
      (fun a' ha' x hx he => hnoA_M e hp a' ha' x hx (hpref1_edges _ he))
      (fun x hxR hx_rep => ?_)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx_rep
    have hlenp := SimpleGraph.Walk.length_support (I.repWalk pref₁)
    have hgetp : (I.repWalk pref₁).support[k]'hk = w_old.support[k]'(by omega) := hpref1_get k (by omega)
    have hinj := List.nodup_iff_injective_getElem.mp hw_old_path.support_nodup
    rcases hR_split_case _ hxR with h1 | h2 | hnotM'
    · have := Fin.mk.inj (hinj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨a + p_idx, by omega⟩) (hgetp.symm.trans h1)); omega
    · have := Fin.mk.inj (hinj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨a + q_idx, by omega⟩) (hgetp.symm.trans h2)); omega
    · exact hnotM' (hM'_in_real e hp _ (hgetp ▸ List.getElem_mem _))
  · refine hRG_disj suff₂ hsuff2_path
      (fun F _ hF_ext => ⟨fun h1 => (Finset.mem_sdiff.mp h1).2 hv0_G0,
          fun h2 => htf.1 (M.phi e.2) (Finset.mem_image_of_mem M.phi (H.graph.adj_verts e.1 e.2 hp.2).2)
            (hF_ext (Finset.mem_sdiff.mp h2).1)⟩)
      (fun a' ha' x hx he => hnoA_M e hp a' ha' x hx (hsuff2_edges _ he))
      (fun x hxR hx_rep => ?_)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx_rep
    have hlens := SimpleGraph.Walk.length_support (I.repWalk suff₂)
    have hgets : (I.repWalk suff₂).support[k]'hk = w_old.support[b + k]'(by omega) := hsuff2_get k (by omega)
    have hinj := List.nodup_iff_injective_getElem.mp hw_old_path.support_nodup
    rcases hR_split_case _ hxR with h1 | h2 | hnotM'
    · have := Fin.mk.inj (hinj (a₁ := ⟨b + k, by omega⟩) (a₂ := ⟨a + p_idx, by omega⟩) (hgets.symm.trans h1)); omega
    · have := Fin.mk.inj (hinj (a₁ := ⟨b + k, by omega⟩) (a₂ := ⟨a + q_idx, by omega⟩) (hgets.symm.trans h2)); omega
    · exact hnotM' (hM'_in_real e hp _ (hgets ▸ List.getElem_mem _))

/-- Generic path-splicing helper with free vertex endpoints (avoiding dependent `isDefEq` overhead):
given a simple path `w_G = pref₁ ++ (pref₂ ++ mid_drop ++ suff₁) ++ suff₂` and a walk `R_G`
disjoint from `pref₁` and `suff₂`, splicing `mid_new := (pref₂ ++ R_G ++ suff₁).toPath` yields a
simple path `w_new := pref₁ ++ mid_new ++ suff₂` whose vertices/edges lie in `w_G ∪ R_G`. -/
private theorem splice_mid_path {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s u₀ up uq v₀ t : V}
    {w_G : G.Walk s t} (hwG_path : w_G.IsPath)
    (pref₁ : G.Walk s u₀) (tail₁ : G.Walk u₀ t) (hwG_1 : w_G = pref₁.append tail₁)
    (mid_old : G.Walk u₀ v₀) (suff₂ : G.Walk v₀ t) (htail1_eq : tail₁ = mid_old.append suff₂)
    (pref₂ : G.Walk u₀ up) (tail₂ : G.Walk up v₀) (hmidold_1 : mid_old = pref₂.append tail₂)
    (mid_drop : G.Walk up uq) (suff₁ : G.Walk uq v₀) (htail2_eq : tail₂ = mid_drop.append suff₁)
    (R_G : G.Walk up uq)
    (hRG_disj_pref1 : ∀ x ∈ R_G.support, x ∉ pref₁.support)
    (hRG_disj_suff2 : ∀ x ∈ R_G.support, x ∉ suff₂.support) :
    ∃ (mid_new : G.Walk u₀ v₀),
      mid_new.IsPath ∧ (pref₁.append (mid_new.append suff₂)).IsPath ∧
      (∀ x ∈ mid_new.support, x ∈ pref₂.support ∨ x ∈ R_G.support ∨ x ∈ suff₁.support) ∧
      (∀ x ∈ (pref₁.append (mid_new.append suff₂)).support, x ∈ w_G.support ∨ x ∈ R_G.support) ∧
      (∀ ed ∈ (pref₁.append (mid_new.append suff₂)).edges, ed ∈ w_G.edges ∨ ed ∈ R_G.edges) := by
  let mid_new : G.Walk u₀ v₀ := (pref₂.append (R_G.append suff₁)).toPath.1
  let w_new : G.Walk s t := pref₁.append (mid_new.append suff₂)
  have hmid_new_path : mid_new.IsPath := (pref₂.append (R_G.append suff₁)).toPath.2
  have htail1_path : tail₁.IsPath := by
    have hnd := hwG_path.support_nodup
    rw [hwG_1, SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd
    exact SimpleGraph.Walk.IsPath.mk' hnd.2.1
  have hsuff2_path : suff₂.IsPath := by
    have hnd := htail1_path.support_nodup
    rw [htail1_eq, SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd
    exact SimpleGraph.Walk.IsPath.mk' hnd.2.1
  have hmid_new_supp_sub : ∀ x ∈ mid_new.support, x ∈ pref₂.support ∨ x ∈ R_G.support ∨ x ∈ suff₁.support := by
    intro x hx
    have h1 := SimpleGraph.Walk.support_toPath_subset_support (pref₂.append (R_G.append suff₁)) hx
    rcases (SimpleGraph.Walk.mem_support_append_iff pref₂ (R_G.append suff₁)).mp h1 with hp2 | hr
    · exact Or.inl hp2
    · rcases (SimpleGraph.Walk.mem_support_append_iff R_G suff₁).mp hr with hrg | hs1
      · exact Or.inr (Or.inl hrg)
      · exact Or.inr (Or.inr hs1)
  have hmid_new_edges_sub : ∀ ed ∈ mid_new.edges, ed ∈ w_G.edges ∨ ed ∈ R_G.edges := by
    intro ed hed
    have h1 := SimpleGraph.Walk.edges_toPath_subset_edges (pref₂.append (R_G.append suff₁)) hed
    simp only [SimpleGraph.Walk.edges_append, List.mem_append] at h1
    rcases h1 with hp2 | hrg | hs1
    · left; rw [hwG_1, htail1_eq, hmidold_1]
      simp only [SimpleGraph.Walk.edges_append, List.mem_append]; exact Or.inr (Or.inl (Or.inl hp2))
    · exact Or.inr hrg
    · left; rw [hwG_1, htail1_eq, hmidold_1, htail2_eq]
      simp only [SimpleGraph.Walk.edges_append, List.mem_append]; exact Or.inr (Or.inl (Or.inr (Or.inr hs1)))
  have hp2_sub_mid : ∀ x ∈ pref₂.support, x ∈ mid_old.support := fun x hx => by
    rw [hmidold_1]; exact (SimpleGraph.Walk.mem_support_append_iff pref₂ tail₂).mpr (Or.inl hx)
  have hs1_sub_mid : ∀ x ∈ suff₁.support, x ∈ mid_old.support := fun x hx => by
    rw [hmidold_1, htail2_eq]
    exact (SimpleGraph.Walk.mem_support_append_iff pref₂ (mid_drop.append suff₁)).mpr
      (Or.inr ((SimpleGraph.Walk.mem_support_append_iff mid_drop suff₁).mpr (Or.inr hx)))
  have hsup_mo : mid_old.support = mid_old.support.dropLast ++ [mid_old.support.getLast (SimpleGraph.Walk.support_ne_nil mid_old)] :=
    (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil mid_old)).symm
  have hmid_disj_pref1_dl : ∀ x ∈ mid_new.support, x ∉ pref₁.support.dropLast := by
    intro x hx hxp1
    have hnd := hwG_path.support_nodup
    rw [hwG_1, htail1_eq, SimpleGraph.Walk.support_append_eq_support_dropLast_append,
      SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd
    rcases hmid_new_supp_sub x hx with h2 | hrg | hs1
    · have hm := hp2_sub_mid x h2
      rw [hsup_mo, List.mem_append, List.mem_singleton] at hm
      rcases hm with hdl | hlast
      · exact hnd.2.2 x hxp1 x (List.mem_append_left _ hdl) rfl
      · rw [SimpleGraph.Walk.getLast_support] at hlast
        exact hnd.2.2 x hxp1 x (List.mem_append_right _ (hlast ▸ suff₂.start_mem_support)) rfl
    · exact hRG_disj_pref1 x hrg (List.dropLast_subset _ hxp1)
    · have hm := hs1_sub_mid x hs1
      rw [hsup_mo, List.mem_append, List.mem_singleton] at hm
      rcases hm with hdl | hlast
      · exact hnd.2.2 x hxp1 x (List.mem_append_left _ hdl) rfl
      · rw [SimpleGraph.Walk.getLast_support] at hlast
        exact hnd.2.2 x hxp1 x (List.mem_append_right _ (hlast ▸ suff₂.start_mem_support)) rfl
  have hmid_dl_disj_suff2 : ∀ x ∈ mid_new.support.dropLast, x ∉ suff₂.support := by
    intro x hx hxs2
    have hnd := htail1_path.support_nodup
    rw [htail1_eq, SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd
    have hne_end : x ≠ v₀ := by
      intro heq
      have hndm := hmid_new_path.support_nodup
      have hsup : mid_new.support = mid_new.support.dropLast ++ [mid_new.support.getLast (SimpleGraph.Walk.support_ne_nil mid_new)] :=
        (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil mid_new)).symm
      rw [hsup, List.nodup_append] at hndm
      exact hndm.2.2 x hx x (List.mem_singleton.mpr (heq.trans (SimpleGraph.Walk.getLast_support mid_new).symm)) rfl
    rcases hmid_new_supp_sub x (List.dropLast_subset _ hx) with h2 | hrg | hs1
    · have hm := hp2_sub_mid x h2
      rw [hsup_mo, List.mem_append, List.mem_singleton] at hm
      rcases hm with hdl | hlast
      · exact hnd.2.2 x hdl x hxs2 rfl
      · rw [SimpleGraph.Walk.getLast_support] at hlast; exact hne_end hlast
    · exact hRG_disj_suff2 x hrg hxs2
    · have hm := hs1_sub_mid x hs1
      rw [hsup_mo, List.mem_append, List.mem_singleton] at hm
      rcases hm with hdl | hlast
      · exact hnd.2.2 x hdl x hxs2 rfl
      · rw [SimpleGraph.Walk.getLast_support] at hlast; exact hne_end hlast
  have hw_new_path : w_new.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [w_new, SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append]
    have hnd_orig := hwG_path.support_nodup
    rw [hwG_1, htail1_eq, SimpleGraph.Walk.support_append_eq_support_dropLast_append,
      SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd_orig
    refine ⟨hnd_orig.1, ⟨hmid_new_path.support_nodup.sublist (List.dropLast_sublist _), hsuff2_path.support_nodup,
      fun x hx y hy heq => by subst heq; exact hmid_dl_disj_suff2 x hx hy⟩, fun x hxp1 y hyms heq => ?_⟩
    subst heq
    rcases List.mem_append.mp hyms with hxm | hxs2
    · exact hmid_disj_pref1_dl x (List.dropLast_subset _ hxm) hxp1
    · exact hnd_orig.2.2 x hxp1 x (List.mem_append_right _ hxs2) rfl
  have hw_new_supp_sub : ∀ x ∈ w_new.support, x ∈ w_G.support ∨ x ∈ R_G.support := by
    intro x hx
    rcases (SimpleGraph.Walk.mem_support_append_iff pref₁ (mid_new.append suff₂)).mp hx with hp1 | hms
    · left; rw [hwG_1]; exact (SimpleGraph.Walk.mem_support_append_iff pref₁ tail₁).mpr (Or.inl hp1)
    · rcases (SimpleGraph.Walk.mem_support_append_iff mid_new suff₂).mp hms with hm | hs2
      · rcases hmid_new_supp_sub x hm with hp2 | hrg | hs1
        · left; rw [hwG_1, htail1_eq]; exact (SimpleGraph.Walk.mem_support_append_iff pref₁ (mid_old.append suff₂)).mpr
            (Or.inr ((SimpleGraph.Walk.mem_support_append_iff mid_old suff₂).mpr (Or.inl (hp2_sub_mid x hp2))))
        · exact Or.inr hrg
        · left; rw [hwG_1, htail1_eq]; exact (SimpleGraph.Walk.mem_support_append_iff pref₁ (mid_old.append suff₂)).mpr
            (Or.inr ((SimpleGraph.Walk.mem_support_append_iff mid_old suff₂).mpr (Or.inl (hs1_sub_mid x hs1))))
      · left; rw [hwG_1, htail1_eq]; exact (SimpleGraph.Walk.mem_support_append_iff pref₁ (mid_old.append suff₂)).mpr
          (Or.inr ((SimpleGraph.Walk.mem_support_append_iff mid_old suff₂).mpr (Or.inr hs2)))
  have hw_new_edges_sub : ∀ ed ∈ w_new.edges, ed ∈ w_G.edges ∨ ed ∈ R_G.edges := by
    intro ed hed
    simp only [w_new, SimpleGraph.Walk.edges_append, List.mem_append] at hed
    rcases hed with hp1 | hm | hs2
    · left; rw [hwG_1, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ hp1
    · exact hmid_new_edges_sub ed hm
    · left; rw [hwG_1, htail1_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append]
      exact List.mem_append_right _ (List.mem_append_right _ hs2)
  exact ⟨mid_new, hmid_new_path, hw_new_path, hmid_new_supp_sub, hw_new_supp_sub, hw_new_edges_sub⟩

/-- Helper with free vertex endpoints analyzing `I.repWalk mid_new`: proves `1 ≤ length`,
strict-band interior, support inclusion in `segVerts ∪ R.support`, and avoidance of `v_hit`. -/
private theorem repWalk_mid_new_props (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ : ℕ}
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    {seg : (ℕ × ℕ) × ℕ × ℕ}
    {T : FinSimpleGraph} (D : I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg)
    {h_star t_cut : ℕ} (ht_ne : t_cut ≠ h_star)
    {k_hit p_idx q_idx : ℕ}
    (_hp0 : 0 < p_idx) (hpk : p_idx < k_hit) (hkq : k_hit < q_idx) (hqL : q_idx < D.Q.length)
    (hvhit_fr : D.Q.support[k_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts h_star)
    {uR vR : ℕ} (R : I.D.plane.adj.Walk uR vR)
    (hR_fr : ∀ x ∈ R.support, x ∈ W.frameVerts t_cut)
    (hR_str : ∀ x ∈ R.support, x ∈ W.strictBandVerts ℓ d₁)
    (hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2)
    (hab : seg.2.1 < seg.2.2) (hb : seg.2.2 ≤ ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).length)
    (hQ_band : ∀ j (hj : j ≤ D.Q.length), D.Q.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₁)
    {u₀ up uq v₀ : ℕ}
    (hu0_G0 : u₀ ∈ I.D.G0.verts) (hv0_G0 : v₀ ∈ I.D.G0.verts)
    (hu0_eq : u₀ = ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hv0_eq : v₀ = ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (mid_old : I.G.graph.adj.Walk u₀ v₀)
    (pref₂ : I.G.graph.adj.Walk u₀ up) (tail₂ : I.G.graph.adj.Walk up v₀)
    (hmidold_1 : mid_old = pref₂.append tail₂)
    (hrep_midold_1 : I.repWalk mid_old = (I.repWalk pref₂).append (I.repWalk tail₂))
    (mid_drop : I.G.graph.adj.Walk up uq) (suff₁ : I.G.graph.adj.Walk uq v₀)
    (htail2_eq : tail₂ = mid_drop.append suff₁)
    (hrep_tail2 : I.repWalk tail₂ = (I.repWalk mid_drop).append (I.repWalk suff₁))
    (hmidold_len : (I.repWalk mid_old).length = seg.2.2 - seg.2.1)
    (hpref2_len : (I.repWalk pref₂).length = p_idx)
    (hmiddrop_len : (I.repWalk mid_drop).length = q_idx - p_idx)
    (hmidold_get : ∀ (k : ℕ) (hk : k ≤ seg.2.2 - seg.2.1),
      (I.repWalk mid_old).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      D.Q.support[k]'(by rw [SimpleGraph.Walk.length_support, D.hQ_len_eq]; omega))
    (htail2_get : ∀ (k : ℕ) (hk : k ≤ seg.2.2 - seg.2.1 - p_idx),
      (I.repWalk tail₂).support[k]'(by
        have h1 : (I.repWalk mid_old).length = (I.repWalk pref₂).length + (I.repWalk tail₂).length :=
          (congrArg SimpleGraph.Walk.length hrep_midold_1).trans (SimpleGraph.Walk.length_append _ _)
        rw [SimpleGraph.Walk.length_support]; omega) =
      D.Q.support[p_idx + k]'(by have := D.hQ_len_eq; rw [SimpleGraph.Walk.length_support]; omega))
    (hmidold_edges : ∀ ed ∈ mid_old.edges, ed ∈ (M.varphi seg.1.1 seg.1.2 hp.1 hp.2).edges)
    (R_G : I.G.graph.adj.Walk up uq)
    (hRG_v : ∀ x ∈ R_G.support, x ∈ R.support ∨
      ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
        ∃ r₁ r₂ : ℕ, r₁ ≠ r₂ ∧ r₁ ∈ R.support ∧ r₂ ∈ R.support ∧ r₁ ∈ I.D.ports F ∧ r₂ ∈ I.D.ports F)
    (hRG_A : ∀ x ∈ R_G.support, x ∉ I.A)
    (mid_new : I.G.graph.adj.Walk u₀ v₀) (hmid_new_path : mid_new.IsPath)
    (hmid_new_supp_sub : ∀ x ∈ mid_new.support, x ∈ pref₂.support ∨ x ∈ R_G.support ∨ x ∈ suff₁.support) :
    1 ≤ (I.repWalk mid_new).length ∧
    (∀ k (hk : k ≤ (I.repWalk mid_new).length), 0 < k → k < (I.repWalk mid_new).length →
      (I.repWalk mid_new).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁) ∧
    (∀ x ∈ (I.repWalk mid_new).support, x ∈ I.segVerts (I.repWitness M) seg ∨ x ∈ R.support) ∧
    (D.Q.support[k_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ (I.repWalk mid_new).support) := by
  let M' := I.repWitness M
  let e := seg.1
  let a := seg.2.1
  let b := seg.2.2
  let w_old := M'.varphi e.1 e.2 hp.1 hp.2
  have hb_w : b ≤ w_old.length := hb
  have hw_old_path : w_old.IsPath := (I.repWalk_props (M.varphi e.1 e.2 hp.1 hp.2)).2.2.1 (M.varphi_isPath e.1 e.2 hp.1 hp.2)
  have hQ_len_eq : D.Q.length = b - a := D.hQ_len_eq
  have hQ_get : ∀ (j : ℕ) (hj : j ≤ D.Q.length),
      D.Q.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      w_old.support[a + j]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
    D.hQ_get hp (by omega) hb
  have hlenQ := SimpleGraph.Walk.length_support D.Q
  have hlenW := SimpleGraph.Walk.length_support w_old
  have htail2_len : (I.repWalk tail₂).length = b - a - p_idx := by
    have : (I.repWalk mid_old).length = (I.repWalk pref₂).length + (I.repWalk tail₂).length :=
      (congrArg SimpleGraph.Walk.length hrep_midold_1).trans (SimpleGraph.Walk.length_append _ _)
    omega
  have hp2_sub_mid : ∀ x ∈ pref₂.support, x ∈ mid_old.support := fun x hx => by
    rw [hmidold_1]; exact (SimpleGraph.Walk.mem_support_append_iff pref₂ tail₂).mpr (Or.inl hx)
  have hs1_sub_mid : ∀ x ∈ suff₁.support, x ∈ mid_old.support := fun x hx => by
    rw [hmidold_1, htail2_eq]
    exact (SimpleGraph.Walk.mem_support_append_iff pref₂ (mid_drop.append suff₁)).mpr
      (Or.inr ((SimpleGraph.Walk.mem_support_append_iff mid_drop suff₁).mpr (Or.inr hx)))
  have hmid_old_ext : ∀ x ∈ mid_old.support, x ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ x ∉ I.A ∧
      (x ∈ W.frameBandVerts ℓ d₁ ∨ ∃ F ∈ I.D.flaps, x ∈ I.D.interior F) :=
    walk_sub_extRegion_of_repWalk_sub I W mid_old
      (fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        have hlm := SimpleGraph.Walk.length_support (I.repWalk mid_old)
        rw [hmidold_get k (by omega)]
        exact hQ_band k (by omega))
      (fun a' ha' x hx he => htf.2 a' ha' x hx ⟨e, hp, hmidold_edges _ he⟩)
  have hmid_new_noA : ∀ x ∈ mid_new.support, x ∉ I.A := by
    intro x hx
    rcases hmid_new_supp_sub x hx with h2 | hrg | hs1
    · exact (hmid_old_ext x (hp2_sub_mid x h2)).2.1
    · exact hRG_A x hrg
    · exact (hmid_old_ext x (hs1_sub_mid x hs1)).2.1
  have hrep_mid_supp : ∀ x ∈ (I.repWalk mid_new).support,
      x ∈ (I.repWalk pref₂).support ∨ x ∈ R.support ∨ x ∈ (I.repWalk suff₁).support := by
    intro x hx
    have hx_mid : x ∈ mid_new.support := (I.repWalk_props mid_new).1 x hx
    have hx_not_int : ∀ F ∈ I.D.flaps, x ∉ I.D.interior F := fun F hF =>
      (I.repWalk_props mid_new).2.2.2.2 F hF hmid_new_path
        (fun h => (Finset.mem_sdiff.mp h).2 hu0_G0)
        (fun h => (Finset.mem_sdiff.mp h).2 hv0_G0)
        (fun a' ha' _ _ he => hmid_new_noA a' (mid_new.fst_mem_support_of_mem_edges he) ha')
        x hx
    rcases hmid_new_supp_sub x hx_mid with hp2 | hrg | hs1
    · left
      rcases (hmid_old_ext x (hp2_sub_mid x hp2)).2.2 with hband | ⟨F, hF, hxI⟩
      · exact (I.repWalk_props pref₂).2.1 x hp2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ hband))
      · exact absurd hxI (hx_not_int F hF)
    · right; left
      rcases hRG_v x hrg with hxR | ⟨F, hF, hxI, _⟩
      · exact hxR
      · exact absurd hxI (hx_not_int F hF)
    · right; right
      rcases (hmid_old_ext x (hs1_sub_mid x hs1)).2.2 with hband | ⟨F, hF, hxI⟩
      · exact (I.repWalk_props suff₁).2.1 x hs1 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ hband))
      · exact absurd hxI (hx_not_int F hF)
  have hrep_pref2_Q : ∀ x ∈ (I.repWalk pref₂).support,
      ∃ (j : ℕ) (hj : j ≤ D.Q.length), j ≤ p_idx ∧ D.Q.support[j]'(by omega) = x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlp2 := SimpleGraph.Walk.length_support (I.repWalk pref₂)
    have h2 : (I.repWalk pref₂).support[k]'hk =
        (I.repWalk mid_old).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      ((append_getElem_left_right (I.repWalk pref₂) (I.repWalk tail₂)).1 k (by omega)).symm.trans
        (list_getElem_eq_of_eq (congrArg SimpleGraph.Walk.support hrep_midold_1.symm) _ _ rfl)
    exact ⟨k, by omega, by omega, (hmidold_get k (by omega)).symm.trans h2.symm⟩
  have hrep_suff1_Q : ∀ x ∈ (I.repWalk suff₁).support,
      ∃ (j : ℕ) (hj : j ≤ D.Q.length), q_idx ≤ j ∧ D.Q.support[j]'(by omega) = x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hls1 := SimpleGraph.Walk.length_support (I.repWalk suff₁)
    have hls1_len : (I.repWalk suff₁).length = b - a - q_idx := by
      have : (I.repWalk tail₂).length = (I.repWalk mid_drop).length + (I.repWalk suff₁).length :=
        (congrArg SimpleGraph.Walk.length hrep_tail2).trans (SimpleGraph.Walk.length_append _ _)
      omega
    have h2 : (I.repWalk suff₁).support[k]'hk =
        (I.repWalk tail₂).support[(q_idx - p_idx) + k]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      ((append_getElem_left_right (I.repWalk mid_drop) (I.repWalk suff₁)).2 k (by omega)).symm.trans
        (list_getElem_eq_of_eq (congrArg SimpleGraph.Walk.support hrep_tail2.symm) _ _ (by omega))
    refine ⟨q_idx + k, by omega, by omega, ?_⟩
    have h3 := htail2_get ((q_idx - p_idx) + k) (by omega)
    rw [h2, h3]; congr 1; omega
  have hM_mid_pos : 1 ≤ (I.repWalk mid_new).length := by
    have hne_uv : u₀ ≠ v₀ := fun h => by
      have hinj := List.nodup_iff_injective_getElem.mp hw_old_path.support_nodup
      have := Fin.mk.inj (hinj (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) ((hu0_eq.symm.trans h).trans hv0_eq)); omega
    cases hM : I.repWalk mid_new with
    | nil => exact absurd rfl hne_uv
    | cons _ _ => simp
  have hMmid_sub_R : ∀ x ∈ (I.repWalk mid_new).support, x ∈ I.segVerts M' seg ∨ x ∈ R.support := by
    intro x hx
    rcases hrep_mid_supp x hx with hp2 | hxR | hs1
    · obtain ⟨j, hj, _, rfl⟩ := hrep_pref2_Q x hp2
      exact Or.inl ((D.hQ_supp _).mp (List.getElem_mem _))
    · exact Or.inr hxR
    · obtain ⟨j, hj, _, rfl⟩ := hrep_suff1_Q x hs1
      exact Or.inl ((D.hQ_supp _).mp (List.getElem_mem _))
  refine ⟨hM_mid_pos, ?_, hMmid_sub_R, ?_⟩
  · intro k hk hk0 hkL
    have hmem_m := List.getElem_mem (l := (I.repWalk mid_new).support) (n := k) (by rw [SimpleGraph.Walk.length_support]; omega)
    have hM_mid_p : (I.repWalk mid_new).IsPath := (I.repWalk_props mid_new).2.2.1 hmid_new_path
    have hinjM := List.nodup_iff_injective_getElem.mp hM_mid_p.support_nodup
    have hne0 : (I.repWalk mid_new).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠ u₀ := fun h => by
      have := Fin.mk.inj (hinjM (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans (walk_support_zero_r (I.repWalk mid_new)).symm)); omega
    have hneL : (I.repWalk mid_new).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠ v₀ := fun h => by
      have := Fin.mk.inj (hinjM (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨(I.repWalk mid_new).length, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans (walk_support_last_r (I.repWalk mid_new)).symm)); omega
    rcases hrep_mid_supp _ hmem_m with hp2 | hxR | hs1
    · obtain ⟨j, hj, hjp, hjeq⟩ := hrep_pref2_Q _ hp2
      have hj0 : 0 < j := by
        by_contra h; have : j = 0 := by omega
        subst this
        have h0 := hQ_get 0 (Nat.zero_le _)
        have ha0 : w_old.support[a + 0]'(by omega) = w_old.support[a]'(by omega) := by congr 1
        exact hne0 ((hjeq.symm.trans (h0.trans ha0)).trans hu0_eq.symm)
      rw [← hjeq]; exact D.hQ_int_band j hj hj0 (by omega)
    · exact hR_str _ hxR
    · obtain ⟨j, hj, hjq, hjeq⟩ := hrep_suff1_Q _ hs1
      have hjL' : j < D.Q.length := by
        by_contra h; have : j = D.Q.length := by omega
        subst this
        have hL := hQ_get D.Q.length le_rfl
        have hbL : w_old.support[a + D.Q.length]'(by omega) = w_old.support[b]'(by omega) := by congr 1; omega
        exact hneL ((hjeq.symm.trans (hL.trans hbL)).trans hv0_eq.symm)
      rw [← hjeq]; exact D.hQ_int_band j hj (by omega) hjL'
  · intro hmem
    have hinjQ := List.nodup_iff_injective_getElem.mp D.hQ_path.support_nodup
    rcases hrep_mid_supp _ hmem with hp2 | hxR | hs1
    · obtain ⟨j, hj, hjp, hjeq⟩ := hrep_pref2_Q _ hp2
      have := Fin.mk.inj (hinjQ (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k_hit, by omega⟩) hjeq); omega
    · exact Finset.disjoint_left.mp (W.frameVerts_disjoint ht_ne) (hR_fr _ hxR) hvhit_fr
    · obtain ⟨j, hj, hjq, hjeq⟩ := hrep_suff1_Q _ hs1
      have := Fin.mk.inj (hinjQ (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k_hit, by omega⟩) hjeq); omega

/-- Split a simple path `w_G` in `I.G.graph` at 4 `G0`-vertices occurring at indices
`a < a + p_idx < a + q_idx < b` of `I.repWalk w_G`, exposing clean free-variable endpoints
`u₀, up, uq, v₀` so downstream walk types stay small. -/
private structure WalkRepSplit (I : FlpszInstance) (s t : ℕ) where
  m : ℕ
  pref : I.G.graph.adj.Walk s m
  suff : I.G.graph.adj.Walk m t

private structure WalkRepSplitProps (I : FlpszInstance) {s t : ℕ}
    (w_G : I.G.graph.adj.Walk s t) (k : ℕ) (hk : k ≤ (I.repWalk w_G).length)
    (S : WalkRepSplit I s t) : Prop where
  hm_eq : S.m = (I.repWalk w_G).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)
  hwG_eq : w_G = S.pref.append S.suff
  hw_rep_eq : I.repWalk w_G = (I.repWalk S.pref).append (I.repWalk S.suff)
  hpref_path : S.pref.IsPath
  hsuff_path : S.suff.IsPath
  hpref_len : (I.repWalk S.pref).length = k
  hsuff_len : (I.repWalk S.suff).length = (I.repWalk w_G).length - k
  hpref_get : ∀ (j : ℕ) (hj1 : j < (I.repWalk S.pref).support.length) (hj2 : j < (I.repWalk w_G).support.length),
    (I.repWalk S.pref).support[j] = (I.repWalk w_G).support[j]
  hsuff_get : ∀ (j : ℕ) (hj1 : j < (I.repWalk S.suff).support.length) (hj2 : k + j < (I.repWalk w_G).support.length),
    (I.repWalk S.suff).support[j] = (I.repWalk w_G).support[k + j]

private theorem split_G_walk_at_rep_idx_full (I : FlpszInstance) {s t : ℕ}
    (w_G : I.G.graph.adj.Walk s t) (hwG_path : w_G.IsPath)
    {k : ℕ} (hk : k ≤ (I.repWalk w_G).length)
    (hm_G0 : (I.repWalk w_G).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts) :
    ∃ S : WalkRepSplit I s t, WalkRepSplitProps I w_G k hk S := by
  obtain ⟨pref, suff, hwG_eq, hpref_len, hw_rep_eq⟩ :=
    split_G_walk_at_rep_idx I w_G hwG_path hk hm_G0
  have hnd := hwG_path.support_nodup
  have hpref_path : pref.IsPath := by
    rw [hwG_eq, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
    exact SimpleGraph.Walk.IsPath.mk' hnd.1
  have hsuff_path : suff.IsPath := by
    have hnd2 := hwG_path.support_nodup
    rw [hwG_eq, SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd2
    exact SimpleGraph.Walk.IsPath.mk' hnd2.2.1
  have hsuff_len : (I.repWalk suff).length = (I.repWalk w_G).length - k := by
    have h1 : (I.repWalk w_G).length = (I.repWalk pref).length + (I.repWalk suff).length :=
      (congrArg SimpleGraph.Walk.length hw_rep_eq).trans (SimpleGraph.Walk.length_append _ _)
    omega
  refine ⟨⟨_, pref, suff⟩, ⟨rfl, hwG_eq, hw_rep_eq, hpref_path, hsuff_path, hpref_len, hsuff_len, ?_, ?_⟩⟩
  · intro j hj1 hj2
    have hj_le : j ≤ (I.repWalk pref).length := by
      have := SimpleGraph.Walk.length_support (I.repWalk pref); dsimp only at hj1; omega
    exact ((append_getElem_left_right (I.repWalk pref) (I.repWalk suff)).1 j hj_le).symm.trans
      (list_getElem_eq_of_eq (congrArg SimpleGraph.Walk.support hw_rep_eq.symm) _ _ rfl)
  · intro j hj1 hj2
    have hj_le : j ≤ (I.repWalk suff).length := by
      have := SimpleGraph.Walk.length_support (I.repWalk suff); dsimp only at hj1; omega
    exact ((append_getElem_left_right (I.repWalk pref) (I.repWalk suff)).2 j hj_le).symm.trans
      (list_getElem_eq_of_eq (congrArg SimpleGraph.Walk.support hw_rep_eq.symm) _ _ (by omega))

private structure SplitGWalk4Data (I : FlpszInstance) (s t : ℕ) where
  u₀ : ℕ
  up : ℕ
  uq : ℕ
  v₀ : ℕ
  pref₁ : I.G.graph.adj.Walk s u₀
  tail₁ : I.G.graph.adj.Walk u₀ t
  mid_old : I.G.graph.adj.Walk u₀ v₀
  suff₂ : I.G.graph.adj.Walk v₀ t
  pref₂ : I.G.graph.adj.Walk u₀ up
  tail₂ : I.G.graph.adj.Walk up v₀
  mid_drop : I.G.graph.adj.Walk up uq
  suff₁ : I.G.graph.adj.Walk uq v₀

private structure SplitGWalk4Props (I : FlpszInstance) {s t : ℕ}
    (w_G : I.G.graph.adj.Walk s t) {a b p_idx q_idx : ℕ}
    (hab : a < b) (hb : b ≤ (I.repWalk w_G).length)
    (hpq : p_idx < q_idx) (hqL : q_idx < b - a)
    (S : SplitGWalk4Data I s t) : Prop where
  hu0_eq : S.u₀ = (I.repWalk w_G).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega)
  hup_eq : S.up = (I.repWalk w_G).support[a + p_idx]'(by rw [SimpleGraph.Walk.length_support]; omega)
  huq_eq : S.uq = (I.repWalk w_G).support[a + q_idx]'(by rw [SimpleGraph.Walk.length_support]; omega)
  hv0_eq : S.v₀ = (I.repWalk w_G).support[b]'(by rw [SimpleGraph.Walk.length_support]; omega)
  hwG_1 : w_G = S.pref₁.append S.tail₁
  htail1_eq : S.tail₁ = S.mid_old.append S.suff₂
  hmidold_1 : S.mid_old = S.pref₂.append S.tail₂
  htail2_eq : S.tail₂ = S.mid_drop.append S.suff₁
  hwold_1 : I.repWalk w_G = (I.repWalk S.pref₁).append (I.repWalk S.tail₁)
  hrep_tail1 : I.repWalk S.tail₁ = (I.repWalk S.mid_old).append (I.repWalk S.suff₂)
  hrep_midold_1 : I.repWalk S.mid_old = (I.repWalk S.pref₂).append (I.repWalk S.tail₂)
  hrep_tail2 : I.repWalk S.tail₂ = (I.repWalk S.mid_drop).append (I.repWalk S.suff₁)
  hpref1_path : S.pref₁.IsPath
  hsuff2_path : S.suff₂.IsPath
  hpref1_len : (I.repWalk S.pref₁).length = a
  hmidold_len : (I.repWalk S.mid_old).length = b - a
  hsuff2_len : (I.repWalk S.suff₂).length = (I.repWalk w_G).length - b
  hpref2_len : (I.repWalk S.pref₂).length = p_idx
  hmiddrop_len : (I.repWalk S.mid_drop).length = q_idx - p_idx
  hpref1_get : ∀ (k : ℕ) (hk1 : k < (I.repWalk S.pref₁).support.length) (hk2 : k < (I.repWalk w_G).support.length),
    (I.repWalk S.pref₁).support[k] = (I.repWalk w_G).support[k]
  hsuff2_get : ∀ (k : ℕ) (hk1 : k < (I.repWalk S.suff₂).support.length) (hk2 : b + k < (I.repWalk w_G).support.length),
    (I.repWalk S.suff₂).support[k] = (I.repWalk w_G).support[b + k]
  hmidold_get : ∀ (k : ℕ) (hk1 : k < (I.repWalk S.mid_old).support.length) (hk2 : a + k < (I.repWalk w_G).support.length),
    (I.repWalk S.mid_old).support[k] = (I.repWalk w_G).support[a + k]
  htail2_get : ∀ (k : ℕ) (hk1 : k < (I.repWalk S.tail₂).support.length) (hk2 : a + p_idx + k < (I.repWalk w_G).support.length),
    (I.repWalk S.tail₂).support[k] = (I.repWalk w_G).support[a + p_idx + k]

private theorem split_G_walk_four_way (I : FlpszInstance) {s t : ℕ}
    (w_G : I.G.graph.adj.Walk s t) (hwG_path : w_G.IsPath)
    {a b p_idx q_idx : ℕ}
    (hab : a < b) (hb : b ≤ (I.repWalk w_G).length)
    (_hp0 : 0 < p_idx) (hpq : p_idx < q_idx) (hqL : q_idx < b - a)
    (hu0_G0 : (I.repWalk w_G).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts)
    (hv0_G0 : (I.repWalk w_G).support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts)
    (hup_G0 : (I.repWalk w_G).support[a + p_idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts)
    (huq_G0 : (I.repWalk w_G).support[a + q_idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts) :
    ∃ S : SplitGWalk4Data I s t, SplitGWalk4Props I w_G hab hb hpq hqL S := by
  have ha_le : a ≤ (I.repWalk w_G).length := le_trans (le_of_lt hab) hb
  have hlenW := SimpleGraph.Walk.length_support (I.repWalk w_G)
  obtain ⟨S1, hS1⟩ := split_G_walk_at_rep_idx_full I w_G hwG_path ha_le hu0_G0
  have hba_le : b - a ≤ (I.repWalk S1.suff).length := by rw [hS1.hsuff_len]; omega
  have hv0_eq : (I.repWalk S1.suff).support[b - a]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (I.repWalk w_G).support[b]'(by omega) :=
    (hS1.hsuff_get (b - a) (by rw [SimpleGraph.Walk.length_support]; omega) (by omega)).trans
      (list_getElem_eq_of_eq rfl _ _ (by omega))
  obtain ⟨S2, hS2⟩ := split_G_walk_at_rep_idx_full I S1.suff hS1.hsuff_path hba_le (hv0_eq.symm ▸ hv0_G0)
  have hsuff2_len : (I.repWalk S2.suff).length = (I.repWalk w_G).length - b := by
    rw [hS2.hsuff_len, hS1.hsuff_len]; omega
  have hmidold_get : ∀ (k : ℕ) (hk1 : k < (I.repWalk S2.pref).support.length) (hk2 : a + k < (I.repWalk w_G).support.length),
      (I.repWalk S2.pref).support[k] = (I.repWalk w_G).support[a + k] := fun k hk1 hk2 =>
    have hk_t1 : k < (I.repWalk S1.suff).support.length := by
      have := SimpleGraph.Walk.length_support (I.repWalk S2.pref)
      have := SimpleGraph.Walk.length_support (I.repWalk S1.suff)
      have := hS2.hpref_len; have := hS1.hsuff_len; omega
    (hS2.hpref_get k hk1 hk_t1).trans (hS1.hsuff_get k hk_t1 hk2)
  have hsuff2_get : ∀ (k : ℕ) (hk1 : k < (I.repWalk S2.suff).support.length) (hk2 : b + k < (I.repWalk w_G).support.length),
      (I.repWalk S2.suff).support[k] = (I.repWalk w_G).support[b + k] := fun k hk1 hk2 =>
    have hk_t1 : (b - a) + k < (I.repWalk S1.suff).support.length := by
      have := SimpleGraph.Walk.length_support (I.repWalk S2.suff)
      have := SimpleGraph.Walk.length_support (I.repWalk S1.suff)
      have := hS1.hsuff_len; omega
    (hS2.hsuff_get k hk1 hk_t1).trans
      ((hS1.hsuff_get ((b - a) + k) hk_t1 (by omega)).trans (list_getElem_eq_of_eq rfl _ _ (by omega)))
  have hp_le : p_idx ≤ (I.repWalk S2.pref).length := by rw [hS2.hpref_len]; omega
  have hup_eq : (I.repWalk S2.pref).support[p_idx]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (I.repWalk w_G).support[a + p_idx]'(by omega) :=
    hmidold_get p_idx (by rw [SimpleGraph.Walk.length_support]; omega) (by omega)
  obtain ⟨S3, hS3⟩ := split_G_walk_at_rep_idx_full I S2.pref hS2.hpref_path hp_le (hup_eq.symm ▸ hup_G0)
  have htail2_get : ∀ (k : ℕ) (hk1 : k < (I.repWalk S3.suff).support.length) (hk2 : a + p_idx + k < (I.repWalk w_G).support.length),
      (I.repWalk S3.suff).support[k] = (I.repWalk w_G).support[a + p_idx + k] := fun k hk1 hk2 =>
    have hk_m : p_idx + k < (I.repWalk S2.pref).support.length := by
      have := SimpleGraph.Walk.length_support (I.repWalk S3.suff)
      have := SimpleGraph.Walk.length_support (I.repWalk S2.pref)
      have := hS3.hsuff_len; omega
    (hS3.hsuff_get k hk1 hk_m).trans
      ((hmidold_get (p_idx + k) hk_m (by omega)).trans (list_getElem_eq_of_eq rfl _ _ (by omega)))
  have hqp_le : q_idx - p_idx ≤ (I.repWalk S3.suff).length := by rw [hS3.hsuff_len, hS2.hpref_len]; omega
  have huq_eq : (I.repWalk S3.suff).support[q_idx - p_idx]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (I.repWalk w_G).support[a + q_idx]'(by omega) :=
    (htail2_get (q_idx - p_idx) (by rw [SimpleGraph.Walk.length_support]; omega) (by omega)).trans
      (list_getElem_eq_of_eq rfl _ _ (by omega))
  obtain ⟨S4, hS4⟩ := split_G_walk_at_rep_idx_full I S3.suff hS3.hsuff_path hqp_le (huq_eq.symm ▸ huq_G0)
  exact ⟨⟨S1.m, S3.m, S4.m, S2.m, S1.pref, S1.suff, S2.pref, S2.suff, S3.pref, S3.suff, S4.pref, S4.suff⟩,
    ⟨hS1.hm_eq, hS3.hm_eq.trans hup_eq, hS4.hm_eq.trans huq_eq, hS2.hm_eq.trans hv0_eq,
     hS1.hwG_eq, hS2.hwG_eq, hS3.hwG_eq, hS4.hwG_eq,
     hS1.hw_rep_eq, hS2.hw_rep_eq, hS3.hw_rep_eq, hS4.hw_rep_eq,
     hS1.hpref_path, hS2.hsuff_path, hS1.hpref_len, hS2.hpref_len, hsuff2_len, hS3.hpref_len, hS4.hpref_len,
     hS1.hpref_get, hsuff2_get, hmidold_get, htail2_get⟩⟩

private structure ReroutedWalkData (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) (e : ℕ × ℕ) where
  u₀ : ℕ
  v₀ : ℕ
  w_new : I.G.graph.adj.Walk (M.phi e.1) (M.phi e.2)
  P₁ : I.repGraph.graph.adj.Walk (M.phi e.1) u₀
  M_old : I.repGraph.graph.adj.Walk u₀ v₀
  M_mid : I.repGraph.graph.adj.Walk u₀ v₀
  S₂ : I.repGraph.graph.adj.Walk v₀ (M.phi e.2)

private structure ReroutedWalkProps (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ d₂ : ℕ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (seg : (ℕ × ℕ) × ℕ × ℕ) {T : FinSimpleGraph}
    (D : I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg)
    (t_cut k_hit : ℕ) (hkL : k_hit < D.Q.length)
    {uR vR : ℕ} (R : I.D.plane.adj.Walk uR vR)
    (RW : ReroutedWalkData I M seg.1) : Prop where
  hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2
  hab : seg.2.1 < seg.2.2
  hb : seg.2.2 ≤ ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).length
  hw_new_path : RW.w_new.IsPath
  hw_new_supp : ∀ x ∈ RW.w_new.support, x ∈ (M.varphi seg.1.1 seg.1.2 hp.1 hp.2).support ∨
    (x ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ x ∉ M.terminals ∧
     ∀ u' v' hlt' hadj', (u', v') ≠ seg.1 → x ∉ (M.varphi u' v' hlt' hadj').support)
  hw_new_edges : ∀ u w, s(u, w) ∈ RW.w_new.edges → s(u, w) ∈ (M.varphi seg.1.1 seg.1.2 hp.1 hp.2).edges ∨
    (u ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧
     u ∉ I.A ∧ w ∉ I.A)
  hw_old_eq : (I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2 = RW.P₁.append (RW.M_old.append RW.S₂)
  hrep_wnew_eq : I.repWalk RW.w_new = RW.P₁.append (RW.M_mid.append RW.S₂)
  hP1_len : RW.P₁.length = seg.2.1
  hMold_len : RW.M_old.length = seg.2.2 - seg.2.1
  hMmid_pos : 1 ≤ RW.M_mid.length
  hMmid_int : ∀ k (hk : k ≤ RW.M_mid.length), 0 < k → k < RW.M_mid.length →
    RW.M_mid.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁
  hMmid_sub_R : ∀ x ∈ RW.M_mid.support, x ∈ I.segVerts (I.repWitness M) seg ∨ x ∈ R.support
  hMmid_sub : ∀ x ∈ RW.M_mid.support, x ∈ I.segVerts (I.repWitness M) seg ∨ x ∈ W.frameVerts t_cut
  hvhit_not : D.Q.support[k_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ RW.M_mid.support

private theorem q_support_in_frameBand (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ : ℕ}
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    {seg : (ℕ × ℕ) × ℕ × ℕ} {T : FinSimpleGraph}
    (D : I.RegretCycleData W ℓ d₁ d₂ side y M' T seg)
    (hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2)
    (hab : seg.2.1 < seg.2.2) (hb : seg.2.2 ≤ (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length)
    (ha_end : (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁))
    (hb_end : (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁)) :
    ∀ j (hj : j ≤ D.Q.length), D.Q.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₁ := by
  intro j hj
  have hQ_len_eq : D.Q.length = seg.2.2 - seg.2.1 := D.hQ_len_eq
  have hQ_get := D.hQ_get hp (le_of_lt hab) hb j hj
  by_cases hj0 : j = 0
  · subst hj0; rw [hQ_get]
    have h0 : (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1 + 0]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1
    rw [h0]
    rcases Finset.mem_union.mp ha_end with h1 | h2
    · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h1⟩
    · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h2⟩
  · by_cases hjL : j = D.Q.length
    · subst hjL; rw [hQ_get]
      have hL : (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1 + D.Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
      rw [hL]
      rcases Finset.mem_union.mp hb_end with h1 | h2
      · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h1⟩
      · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h2⟩
    · rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (D.hQ_int_band j hj (by omega) (by omega)) with ⟨t', h1, h2, hvt⟩
      exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t', by omega, by omega, hvt⟩

/-- Helper: build the rerouted edge walk `w_new` for `e = seg.1`, together with its triple-split
representation `P₁ ++ M_mid ++ S₂` and all disjointness/support/vacancy properties needed to
package `M_new`. -/
private theorem build_rerouted_walk (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ α : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    {seg : (ℕ × ℕ) × ℕ × ℕ}
    (hseg : seg ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M))
    {T : FinSimpleGraph} (D : I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg)
    {h_star t_cut : ℕ}
    (ht_range : ℓ - d₂ ≤ t_cut ∧ t_cut ≤ ℓ + d₂)
    (ht_ne : t_cut ≠ h_star)
    {k_hit p_idx q_idx : ℕ}
    (hp0 : 0 < p_idx) (hpk : p_idx < k_hit) (hkq : k_hit < q_idx) (hqL : q_idx < D.Q.length)
    (hvhit_fr : D.Q.support[k_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts h_star)
    (R : I.D.plane.adj.Walk (D.Q.support[p_idx]'(by rw [SimpleGraph.Walk.length_support]; omega))
                            (D.Q.support[q_idx]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hR_cells : ∀ x ∈ R.support, ∃ rx : Fin (2 * q),
      Workspace.inQuadrant q y rx ⟨regretFrameCol q y t_cut, regretFrameCol_lt hℓd₁ (by omega) y⟩ ∧
      Workspace.vacantRow q ℓ d₁ α rx ∧
      x ∈ W.cell rx ⟨regretFrameCol q y t_cut, regretFrameCol_lt hℓd₁ (by omega) y⟩)
    (hR_int_disj : ∀ x ∈ R.support.tail.dropLast, x ∉ (I.repWitness M).realization.verts) :
    ∃ RW : ReroutedWalkData I M seg.1,
      ReroutedWalkProps I W ℓ d₁ d₂ side y M seg D t_cut k_hit (lt_trans hkq hqL) R RW := by
  classical
  have hpq : p_idx < q_idx := lt_trans hpk hkq
  have hp_le_L : p_idx ≤ D.Q.length := le_of_lt (lt_trans hpq hqL)
  have hq_le_L : q_idx ≤ D.Q.length := le_of_lt hqL
  have ht_d1_lo : ℓ - d₁ ≤ t_cut := by omega
  have ht_d1_hi : t_cut ≤ ℓ + d₁ := by omega
  have ht_s_lo : ℓ - d₁ < t_cut := by omega
  have ht_s_hi : t_cut < ℓ + d₁ := by omega
  let M' := I.repWitness M
  let e := seg.1
  let a := seg.2.1
  let b := seg.2.2
  have hreg := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' e a b).mp hseg
  rcases hreg with ⟨⟨⟨hp, hab, hb, _, ha_end, hb_end, _, _⟩, _, _⟩, ⟨_, _, _, _, _⟩⟩
  let w_G := M.varphi e.1 e.2 hp.1 hp.2
  have hwG_path : w_G.IsPath := M.varphi_isPath e.1 e.2 hp.1 hp.2
  have hb_w : b ≤ (I.repWalk w_G).length := hb
  have hQ_len_eq : D.Q.length = b - a := D.hQ_len_eq
  have hqL_ba : q_idx < b - a := hQ_len_eq ▸ hqL
  have hQ_get : ∀ (j : ℕ) (hj : j ≤ D.Q.length),
      D.Q.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (I.repWalk w_G).support[a + j]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
    D.hQ_get hp (le_of_lt hab) hb
  have hR_fr : ∀ x ∈ R.support, x ∈ W.frameVerts t_cut := fun x hx => by
    obtain ⟨rx, hqy, hvr, hxc⟩ := hR_cells x hx
    exact (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α ht_d1_lo ht_d1_hi y hqy hvr hxc).mpr rfl
  have hR_str : ∀ x ∈ R.support, x ∈ W.strictBandVerts ℓ d₁ := fun x hx =>
    (W.mem_strictBandVerts_iff ℓ d₁ x).mpr ⟨t_cut, ht_s_lo, ht_s_hi, hR_fr x hx⟩
  have hR_band : ∀ x ∈ R.support, x ∈ W.frameBandVerts ℓ d₁ := fun x hx =>
    (W.mem_frameBandVerts_iff ℓ d₁ x).mpr ⟨t_cut, ht_d1_lo, ht_d1_hi, hR_fr x hx⟩
  have hR_W : ∀ x ∈ R.support, x ∈ W.verts := fun x hx => W.frameVerts_sub_verts t_cut (hR_fr x hx)
  have hQ_band := q_support_in_frameBand I W side y M' D hp hab hb ha_end hb_end
  have hQ_idx_G0 : ∀ (j : ℕ) (hj : j ≤ D.Q.length),
      (I.repWalk w_G).support[a + j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts :=
    fun j hj => (hQ_get j hj) ▸ (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ (hQ_band j hj)))
  have hu0_G0 : (I.repWalk w_G).support[a]'(by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le (le_trans (le_of_lt hab) hb_w)) ∈ I.D.G0.verts := by
    simpa only [Nat.add_zero] using hQ_idx_G0 0 (Nat.zero_le _)
  have hv0_G0 : (I.repWalk w_G).support[b]'(by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le hb_w) ∈ I.D.G0.verts :=
    (list_getElem_eq_of_eq rfl _ _ (by omega : a + D.Q.length = b)) ▸ hQ_idx_G0 D.Q.length le_rfl
  obtain ⟨S, hS⟩ := split_G_walk_four_way I w_G hwG_path hab hb_w hp0 hpq hqL_ba
    hu0_G0 hv0_G0 (hQ_idx_G0 p_idx hp_le_L) (hQ_idx_G0 q_idx hq_le_L)
  have hu0_G0' : S.u₀ ∈ I.D.G0.verts := hS.hu0_eq.symm ▸ hu0_G0
  have hv0_G0' : S.v₀ ∈ I.D.G0.verts := hS.hv0_eq.symm ▸ hv0_G0
  have hup_Q : S.up = D.Q.support[p_idx]'(by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le hp_le_L) :=
    hS.hup_eq.trans (hQ_get p_idx hp_le_L).symm
  have huq_Q : S.uq = D.Q.support[q_idx]'(by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le hq_le_L) :=
    hS.huq_eq.trans (hQ_get q_idx hq_le_L).symm
  obtain ⟨R_G_raw, hRG_raw_v, hRG_raw_A⟩ := I.expand_plane_walk_to_G W R hR_W
  let R_G : I.G.graph.adj.Walk S.up S.uq := R_G_raw.copy hup_Q.symm huq_Q.symm
  have hRG_v : ∀ x ∈ R_G.support, x ∈ R.support ∨
      ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
        ∃ r₁ r₂ : ℕ, r₁ ≠ r₂ ∧ r₁ ∈ R.support ∧ r₂ ∈ R.support ∧ r₁ ∈ I.D.ports F ∧ r₂ ∈ I.D.ports F := fun x hx =>
    hRG_raw_v x (by simpa [R_G, SimpleGraph.Walk.support_copy] using hx)
  have hRG_A : ∀ x ∈ R_G.support, x ∉ I.A := fun x hx =>
    hRG_raw_A x (by simpa [R_G, SimpleGraph.Walk.support_copy] using hx)
  have hRG_ext : ∀ x ∈ R_G.support, x ∈ I.extRegion (W.frameBandVerts ℓ d₁) := fun x hx => by
    rcases hRG_v x hx with hxR | ⟨F, hF, hxI, r₁, _, _, hr1R, _, hr1P, _⟩
    · exact Finset.mem_union_left _ (hR_band x hxR)
    · exact flap_verts_sub_extRegion I hF (Finset.mem_inter.mp hr1P).1 (hR_band r₁ hr1R) (Finset.mem_sdiff.mp hxI).1
  obtain ⟨hRG_not_term, hRG_disj_other, hRG_disj_pref1, hRG_disj_suff2⟩ :=
    rg_disjoint_from_M_and_ends I W M htf hp hab hb hp0 hpq hqL_ba R
      (hQ_get p_idx hp_le_L) (hQ_get q_idx hq_le_L) hR_band hR_int_disj
      R_G hRG_v hRG_ext
      S.pref₁ hS.hpref1_path hu0_G0'
      (fun ed hed => by change ed ∈ w_G.edges; rw [hS.hwG_1, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ hed)
      hS.hpref1_len (fun k hk => hS.hpref1_get k (by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le (hS.hpref1_len.symm ▸ hk))
        (by rw [SimpleGraph.Walk.length_support]; omega))
      S.suff₂ hS.hsuff2_path hv0_G0'
      (fun ed hed => by
        change ed ∈ w_G.edges
        rw [hS.hwG_1, hS.htail1_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append]
        exact List.mem_append_right _ (List.mem_append_right _ hed))
      hS.hsuff2_len (fun k hk => hS.hsuff2_get k (by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le hk)
        (by rw [SimpleGraph.Walk.length_support]; have := hS.hsuff2_len; omega))
  obtain ⟨mid_new, hmid_new_path, hw_new_path, hmid_new_supp_sub, hw_new_supp_sub, hw_new_edges_sub⟩ :=
    splice_mid_path hwG_path S.pref₁ S.tail₁ hS.hwG_1 S.mid_old S.suff₂ hS.htail1_eq
      S.pref₂ S.tail₂ hS.hmidold_1 S.mid_drop S.suff₁ hS.htail2_eq R_G hRG_disj_pref1 hRG_disj_suff2
  have htail2_len : (I.repWalk S.tail₂).length = b - a - p_idx := by
    have h1 : (I.repWalk S.mid_old).length = (I.repWalk S.pref₂).length + (I.repWalk S.tail₂).length :=
      (congrArg SimpleGraph.Walk.length hS.hrep_midold_1).trans (SimpleGraph.Walk.length_append _ _)
    have := hS.hmidold_len; have := hS.hpref2_len; omega
  obtain ⟨hMmid_pos_raw, hMmid_int_raw, hMmid_sub_R_raw, hvhit_not_raw⟩ :=
    repWalk_mid_new_props I W side y M htf D ht_ne hp0 hpk hkq hqL hvhit_fr R hR_fr hR_str
      hp hab hb hQ_band hu0_G0' hv0_G0' hS.hu0_eq hS.hv0_eq
      S.mid_old S.pref₂ S.tail₂ hS.hmidold_1 hS.hrep_midold_1 S.mid_drop S.suff₁ hS.htail2_eq hS.hrep_tail2
      hS.hmidold_len hS.hpref2_len hS.hmiddrop_len
      (fun k hk => (hS.hmidold_get k (by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le (hS.hmidold_len.symm ▸ hk))
          (by rw [SimpleGraph.Walk.length_support]; omega)).trans (hQ_get k (hQ_len_eq.symm ▸ hk)).symm)
      (fun k hk => ((hS.htail2_get k (by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le (htail2_len.symm ▸ hk))
          (by rw [SimpleGraph.Walk.length_support]; omega)).trans
          (list_getElem_eq_of_eq rfl _ _ (by omega))).trans (hQ_get (p_idx + k) (by omega)).symm)
      (fun ed hed => by
        change ed ∈ w_G.edges
        rw [hS.hwG_1, hS.htail1_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append]
        exact List.mem_append_right _ (List.mem_append_left _ hed))
      R_G hRG_v hRG_A mid_new hmid_new_path hmid_new_supp_sub
  refine ⟨⟨S.u₀, S.v₀, S.pref₁.append (mid_new.append S.suff₂),
      I.repWalk S.pref₁, I.repWalk S.mid_old, I.repWalk mid_new, I.repWalk S.suff₂⟩,
    ⟨hp, hab, hb, hw_new_path,
      fun x hx => (hw_new_supp_sub x hx).imp id (fun hrg =>
        ⟨hRG_ext x hrg, hRG_not_term x hrg, fun u' v' hlt' hadj' hne' => hRG_disj_other u' v' hlt' hadj' hne' x hrg⟩),
      fun u w he => (hw_new_edges_sub s(u, w) he).imp id (fun hrg =>
        ⟨hRG_ext u (R_G.fst_mem_support_of_mem_edges hrg),
         hRG_ext w (R_G.snd_mem_support_of_mem_edges hrg),
         hRG_A u (R_G.fst_mem_support_of_mem_edges hrg),
         hRG_A w (R_G.snd_mem_support_of_mem_edges hrg)⟩),
      by change I.repWalk w_G = _; exact hS.hwold_1.trans (congrArg (I.repWalk S.pref₁).append hS.hrep_tail1),
      by rw [I.repWalk_append_of_mem_G0 S.pref₁ (mid_new.append S.suff₂) hu0_G0',
             I.repWalk_append_of_mem_G0 mid_new S.suff₂ hv0_G0'],
      hS.hpref1_len, hS.hmidold_len, hMmid_pos_raw, hMmid_int_raw,
      hMmid_sub_R_raw, fun x hx => (hMmid_sub_R_raw x hx).imp id (hR_fr x), hvhit_not_raw⟩⟩

private structure ReroutedWitnessData (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) (e : ℕ × ℕ) where
  M_new : RootedTopoMinor H I.G
  u₀ : ℕ
  v₀ : ℕ
  P₁ : I.repGraph.graph.adj.Walk (M.phi e.1) u₀
  M_old : I.repGraph.graph.adj.Walk u₀ v₀
  M_mid : I.repGraph.graph.adj.Walk u₀ v₀
  S₂ : I.repGraph.graph.adj.Walk v₀ (M.phi e.2)

private structure ReroutedWitnessProps (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ d₂ α : ℕ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (seg : (ℕ × ℕ) × ℕ × ℕ) {T : FinSimpleGraph}
    (D : I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg)
    (t_cut k_hit : ℕ) (hkL : k_hit < D.Q.length)
    (RD : ReroutedWitnessData I M seg.1) : Prop where
  hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2
  hab : seg.2.1 < seg.2.2
  hb : seg.2.2 ≤ ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).length
  hphi_eq : RD.M_new.phi = M.phi
  hrep_ne_supp : ∀ u v hlt hadj, (u, v) ≠ seg.1 →
    ((I.repWitness RD.M_new).varphi u v hlt hadj).support = ((I.repWitness M).varphi u v hlt hadj).support
  htf_new : I.IsWitnessTermFree W ℓ d₁ RD.M_new
  hvac_new : I.IsWitnessVacant W ℓ d₁ α RD.M_new
  hex_v : ∀ x ∈ RD.M_new.realization.verts,
    x ∉ I.extRegion (W.frameBandVerts ℓ d₁) → x ∈ M.realization.verts
  hex_e : ∀ u w, RD.M_new.realization.adj.Adj u w →
    ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d₁)) →
    M.realization.adj.Adj u w
  hw_old_eq : (I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2 = RD.P₁.append (RD.M_old.append RD.S₂)
  hw_new_supp : ((I.repWitness RD.M_new).varphi seg.1.1 seg.1.2 hp.1 hp.2).support =
    (RD.P₁.append (RD.M_mid.append RD.S₂)).support
  hP1_len : RD.P₁.length = seg.2.1
  hMold_len : RD.M_old.length = seg.2.2 - seg.2.1
  hMmid_pos : 1 ≤ RD.M_mid.length
  hMmid_int : ∀ k (hk : k ≤ RD.M_mid.length), 0 < k → k < RD.M_mid.length →
    RD.M_mid.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁
  hMmid_sub : ∀ x ∈ RD.M_mid.support, x ∈ I.segVerts (I.repWitness M) seg ∨ x ∈ W.frameVerts t_cut
  hvhit_not : D.Q.support[k_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ RD.M_mid.support

private theorem mk_rerouted_topo_minor (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ : ℕ}
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (e : ℕ × ℕ) (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2)
    (w_new : I.G.graph.adj.Walk (M.phi e.1) (M.phi e.2))
    (hw_new_path : w_new.IsPath)
    (hw_new_supp : ∀ x ∈ w_new.support, x ∈ (M.varphi e.1 e.2 hp.1 hp.2).support ∨
      (x ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ x ∉ M.terminals ∧
       ∀ u' v' hlt' hadj', (u', v') ≠ e → x ∉ (M.varphi u' v' hlt' hadj').support))
    (hw_new_edges : ∀ u w, s(u, w) ∈ w_new.edges → s(u, w) ∈ (M.varphi e.1 e.2 hp.1 hp.2).edges ∨
      (u ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧
       u ∉ I.A ∧ w ∉ I.A)) :
    ∃ M_new : RootedTopoMinor H I.G,
      M_new.phi = M.phi ∧
      ((I.repWitness M_new).varphi e.1 e.2 hp.1 hp.2).support = (I.repWalk w_new).support ∧
      (∀ u v hlt hadj, (u, v) ≠ e →
        ((I.repWitness M_new).varphi u v hlt hadj).support = ((I.repWitness M).varphi u v hlt hadj).support) ∧
      (∀ x ∈ M_new.realization.verts, x ∈ M.realization.verts ∨ x ∈ I.extRegion (W.frameBandVerts ℓ d₁)) ∧
      (∀ u w, M_new.realization.adj.Adj u w →
        M.realization.adj.Adj u w ∨
        (u ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ u ∉ I.A ∧ w ∉ I.A)) := by
  classical
  let w_G := M.varphi e.1 e.2 hp.1 hp.2
  have hwG_path : w_G.IsPath := M.varphi_isPath e.1 e.2 hp.1 hp.2
  let M_new : RootedTopoMinor H I.G :=
    { phi := M.phi
      phi_maps := M.phi_maps
      phi_inj := M.phi_inj
      phi_roots := M.phi_roots
      varphi := fun u v hlt hadj =>
        if hEq : (u, v) = e then
          w_new.copy (congrArg M.phi (Prod.mk.inj hEq).1.symm) (congrArg M.phi (Prod.mk.inj hEq).2.symm)
        else M.varphi u v hlt hadj
      varphi_isPath := fun u v hlt hadj => by
        by_cases hEq : (u, v) = e
        · simp only [hEq, ↓reduceDIte, SimpleGraph.Walk.isPath_copy]; exact hw_new_path
        · simp only [hEq, ↓reduceDIte]; exact M.varphi_isPath u v hlt hadj
      intern_avoid_branch := fun u v hlt hadj h hh hmem => by
        by_cases hEq : (u, v) = e
        · simp only [hEq, ↓reduceDIte, SimpleGraph.Walk.support_copy] at hmem
          have hne := walk_mem_intern_ne_ends (G := I.G.graph) w_new hw_new_path hmem
          rcases hw_new_supp (M.phi h) (List.mem_of_mem_tail (List.dropLast_subset _ hmem)) with h1 | ⟨_, hnt, _⟩
          · exact M.intern_avoid_branch e.1 e.2 hp.1 hp.2 h hh
              (mem_intern_of_mem_support (G := I.G.graph) w_G hwG_path h1 hne.1 hne.2)
          · exact hnt (Finset.mem_image_of_mem M.phi hh)
        · simp only [hEq, ↓reduceDIte] at hmem
          exact M.intern_avoid_branch u v hlt hadj h hh hmem
      intern_disjoint := fun u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1 hx2 => by
        by_cases hEq1 : (u₁, v₁) = e
        · have hEq2 : (u₂, v₂) ≠ e := fun h => hne (hEq1.trans h.symm)
          simp only [hEq1, ↓reduceDIte, SimpleGraph.Walk.support_copy] at hx1
          simp only [hEq2, ↓reduceDIte] at hx2
          have hne1 := walk_mem_intern_ne_ends (G := I.G.graph) w_new hw_new_path hx1
          rcases hw_new_supp x (List.mem_of_mem_tail (List.dropLast_subset _ hx1)) with hw | ⟨_, _, hdo⟩
          · exact M.intern_disjoint e.1 e.2 hp.1 hp.2 u₂ v₂ h2 ha2 hEq2.symm x
              (mem_intern_of_mem_support (G := I.G.graph) w_G hwG_path hw hne1.1 hne1.2) hx2
          · exact hdo u₂ v₂ h2 ha2 hEq2 (List.mem_of_mem_tail (List.dropLast_subset _ hx2))
        · by_cases hEq2 : (u₂, v₂) = e
          · simp only [hEq1, ↓reduceDIte] at hx1
            simp only [hEq2, ↓reduceDIte, SimpleGraph.Walk.support_copy] at hx2
            have hne2 := walk_mem_intern_ne_ends (G := I.G.graph) w_new hw_new_path hx2
            rcases hw_new_supp x (List.mem_of_mem_tail (List.dropLast_subset _ hx2)) with hw | ⟨_, _, hdo⟩
            · exact M.intern_disjoint u₁ v₁ h1 ha1 e.1 e.2 hp.1 hp.2 hEq1 x hx1
                (mem_intern_of_mem_support (G := I.G.graph) w_G hwG_path hw hne2.1 hne2.2)
            · exact hdo u₁ v₁ h1 ha1 hEq1 (List.mem_of_mem_tail (List.dropLast_subset _ hx1))
          · simp only [hEq1, hEq2, ↓reduceDIte] at hx1 hx2
            exact M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1 hx2 }
  refine ⟨M_new, rfl, by
      rw [I.repWitness_varphi]
      have hcopy : M_new.varphi e.1 e.2 hp.1 hp.2 = w_new := by
        simp only [M_new, ↓reduceDIte, SimpleGraph.Walk.copy_rfl_rfl]
      rw [hcopy]; rfl,
    fun u v hlt hadj hne => by simp only [I.repWitness_varphi, M_new, hne, ↓reduceDIte]; rfl, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with ht | hbi
    · exact Or.inl (Finset.mem_union_left _ ht)
    · rcases Finset.mem_biUnion.mp hbi with ⟨e', he'_ep, hxe'⟩
      split_ifs at hxe' with hp'
      · by_cases hEq : e' = e
        · rcases hEq with rfl
          have hmem : x ∈ w_new.support := by
            have := List.mem_toFinset.mp hxe'
            simpa only [M_new, show (e'.1, e'.2) = e' from rfl, ↓reduceDIte, SimpleGraph.Walk.support_copy] using this
          rcases hw_new_supp x hmem with hw | ⟨hext, _, _⟩
          · left; refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e', he'_ep, ?_⟩)
            rw [dite_eq_left_of_eq_true (eq_true hp'), List.mem_toFinset]; exact hw
          · exact Or.inr hext
        · left; refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e', he'_ep, ?_⟩)
          rw [dite_eq_left_of_eq_true (eq_true hp')]
          simpa only [M_new, hEq, ↓reduceDIte] using hxe'
      · simp at hxe'
  · rintro u w ⟨e', hp', he⟩
    by_cases hEq : e' = e
    · rcases hEq with rfl
      have hmem : s(u, w) ∈ w_new.edges := by
        simpa only [M_new, show (e'.1, e'.2) = e' from rfl, ↓reduceDIte, SimpleGraph.Walk.edges_copy] using he
      rcases hw_new_edges u w hmem with hw | hrg
      · exact Or.inl ⟨e', hp', hw⟩
      · exact Or.inr hrg
    · left; refine ⟨e', hp', ?_⟩
      simpa only [M_new, hEq, ↓reduceDIte] using he

/-- Helper: package the rerouted walk from `build_rerouted_walk` into a valid `RootedTopoMinor`
`M_new` preserving `phi`, `(ℓ, d₁)`-terminal-freeness, `(ℓ, d₁, α)`-vacancy, and exterior
vertices/edges, together with the support-level triple-split identity. -/
private theorem build_rerouted_witness (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ α : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M) (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    {seg : (ℕ × ℕ) × ℕ × ℕ}
    (hseg : seg ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M))
    {T : FinSimpleGraph} (D : I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg)
    {h_star t_cut : ℕ}
    (ht_range : ℓ - d₂ ≤ t_cut ∧ t_cut ≤ ℓ + d₂)
    (ht_ne : t_cut ≠ h_star)
    {k_hit p_idx q_idx : ℕ}
    (hp0 : 0 < p_idx) (hpk : p_idx < k_hit) (hkq : k_hit < q_idx) (hqL : q_idx < D.Q.length)
    (hvhit_fr : D.Q.support[k_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts h_star)
    (R : I.D.plane.adj.Walk (D.Q.support[p_idx]'(by rw [SimpleGraph.Walk.length_support]; omega))
                            (D.Q.support[q_idx]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hR_cells : ∀ x ∈ R.support, ∃ rx : Fin (2 * q),
      Workspace.inQuadrant q y rx ⟨regretFrameCol q y t_cut, regretFrameCol_lt hℓd₁ (by omega) y⟩ ∧
      Workspace.vacantRow q ℓ d₁ α rx ∧
      x ∈ W.cell rx ⟨regretFrameCol q y t_cut, regretFrameCol_lt hℓd₁ (by omega) y⟩)
    (hR_int_disj : ∀ x ∈ R.support.tail.dropLast, x ∉ (I.repWitness M).realization.verts) :
    ∃ RD : ReroutedWitnessData I M seg.1,
      ReroutedWitnessProps I W ℓ d₁ d₂ α side y M seg D t_cut k_hit (lt_trans hkq hqL) RD := by
  classical
  have ht_d1 : t_cut ≤ ℓ + d₁ := by omega
  obtain ⟨RW, hRW⟩ := build_rerouted_walk I W hℓd₁ hd₂d₁ hd₁α side y M htf hseg D ht_range ht_ne
    hp0 hpk hkq hqL hvhit_fr R hR_cells hR_int_disj
  obtain ⟨M_new, hphi_eq, hrep_e_supp_w, hrep_ne_supp, hM_new_verts, hM_new_edges⟩ :=
    mk_rerouted_topo_minor I W M seg.1 hRW.hp RW.w_new hRW.hw_new_path hRW.hw_new_supp hRW.hw_new_edges
  have hrep_e_supp : ((I.repWitness M_new).varphi seg.1.1 seg.1.2 hRW.hp.1 hRW.hp.2).support =
      (RW.P₁.append (RW.M_mid.append RW.S₂)).support :=
    hrep_e_supp_w.trans (congrArg SimpleGraph.Walk.support hRW.hrep_wnew_eq)
  have hM'_in_real : ∀ (e' : ℕ × ℕ) (hp' : e'.1 < e'.2 ∧ H.graph.adj.Adj e'.1 e'.2) (z : ℕ),
      z ∈ ((I.repWitness M).varphi e'.1 e'.2 hp'.1 hp'.2).support → z ∈ (I.repWitness M).realization.verts := by
    intro e' hp' z hz
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e', ?_, ?_⟩)
    · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(H.graph.adj_verts e'.1 e'.2 hp'.2).1, (H.graph.adj_verts e'.1 e'.2 hp'.2).2⟩, hp'.1, hp'.2⟩
    · rw [dite_eq_left_of_eq_true (eq_true hp'), List.mem_toFinset]; exact hz
  have htf_new : I.IsWitnessTermFree W ℓ d₁ M_new := by
    refine ⟨fun x hx => htf.1 x (by rwa [RootedTopoMinor.terminals, hphi_eq] at hx),
      fun a' ha' x hx hadj => ?_⟩
    rcases hM_new_edges a' x hadj with hM | ⟨_, _, ha_notA, _⟩
    · exact htf.2 a' ha' x hx hM
    · exact ha_notA ha'
  have hvac_new : I.IsWitnessVacant W ℓ d₁ α M_new := by
    intro v hv r c hband hvc
    have hv_case : v ∈ (I.repWitness M).realization.verts ∨ v ∈ R.support := by
      rcases Finset.mem_union.mp hv with ht | hbi
      · exact Or.inl (Finset.mem_union_left _ (by rwa [RootedTopoMinor.terminals, I.repWitness_phi, hphi_eq] at ht))
      · rcases Finset.mem_biUnion.mp hbi with ⟨e', he'_ep, hve'⟩
        split_ifs at hve' with hp'
        · by_cases hEq : e' = seg.1
          · subst hEq
            have hmem : v ∈ ((I.repWitness M_new).varphi seg.1.1 seg.1.2 hp'.1 hp'.2).support := List.mem_toFinset.mp hve'
            rw [hrep_e_supp] at hmem
            rcases (SimpleGraph.Walk.mem_support_append_iff RW.P₁ (RW.M_mid.append RW.S₂)).mp hmem with h1 | h2
            · left; exact hM'_in_real seg.1 hp' v (by
                rw [hRW.hw_old_eq]; exact (SimpleGraph.Walk.mem_support_append_iff RW.P₁ (RW.M_old.append RW.S₂)).mpr (Or.inl h1))
            · rcases (SimpleGraph.Walk.mem_support_append_iff RW.M_mid RW.S₂).mp h2 with hm | hs2
              · rcases hRW.hMmid_sub_R v hm with hsegv | hvR
                · left
                  rcases (I.mem_segVerts_iff (I.repWitness M) hp' (a := seg.2.1) (b := seg.2.2) (le_of_lt hRW.hab) hRW.hb v).mp hsegv with ⟨k, hk, _, _, rfl⟩
                  exact hM'_in_real seg.1 hp' _ (List.getElem_mem _)
                · exact Or.inr hvR
              · left; exact hM'_in_real seg.1 hp' v (by
                  rw [hRW.hw_old_eq]
                  exact (SimpleGraph.Walk.mem_support_append_iff RW.P₁ (RW.M_old.append RW.S₂)).mpr
                    (Or.inr ((SimpleGraph.Walk.mem_support_append_iff RW.M_old RW.S₂).mpr (Or.inr hs2))))
          · left; exact hM'_in_real e' hp' v ((hrep_ne_supp e'.1 e'.2 hp'.1 hp'.2 hEq) ▸ List.mem_toFinset.mp hve')
        · simp at hve'
    rcases hv_case with hvM' | hvR
    · exact hvac v hvM' r c hband hvc
    · obtain ⟨rx, _, hvr, hvc'⟩ := hR_cells v hvR
      have : (rx, ⟨regretFrameCol q y t_cut, regretFrameCol_lt hℓd₁ ht_d1 y⟩) = (r, c) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc' hvc
      exact (Prod.mk.inj this).1 ▸ hvr
  exact ⟨⟨M_new, RW.u₀, RW.v₀, RW.P₁, RW.M_old, RW.M_mid, RW.S₂⟩,
    ⟨hRW.hp, hRW.hab, hRW.hb, hphi_eq, hrep_ne_supp, htf_new, hvac_new,
     fun x hx hxnot => (hM_new_verts x hx).resolve_right hxnot,
     fun u w hadj hnot => (hM_new_edges u w hadj).resolve_right (fun ⟨hu, hw, _, _⟩ => hnot ⟨hu, hw⟩),
     hRW.hw_old_eq, hrep_e_supp,
     hRW.hP1_len, hRW.hMold_len, hRW.hMmid_pos, hRW.hMmid_int, hRW.hMmid_sub, hRW.hvhit_not⟩⟩

/-! ## Part 3: Main Rerouting Theorem (`reroute_witness_decreases_cost`) -/

/-- Helper: when `segVerts M₁ s₁ = segVerts M₂ s₂`, their `regretCostOfSeg` values are equal. -/
private theorem regretCostOfSeg_eq_of_segVerts_eq (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₂ : ℕ) (side : Workspace.SegmentSide)
    {H : RootedGraph} (M₁ M₂ : RootedTopoMinor H I.repGraph)
    {s₁ s₂ : (ℕ × ℕ) × ℕ × ℕ} (h : I.segVerts M₁ s₁ = I.segVerts M₂ s₂) :
    I.regretCostOfSeg W ℓ d₂ side M₁ s₁ = I.regretCostOfSeg W ℓ d₂ side M₂ s₂ := by
  simp only [regretCostOfSeg, h]

/-- Helper: if two walks `w₁, w₂` in `I.repGraph` agree pointwise on `[a₁ .. b₁]` vs `[a₂ .. b₂]`
(with `b₁ - a₁ = b₂ - a₂`), then `(e, a₁, b₁)` and `(e, a₂, b₂)` have identical `IsCrossingSeg`,
`IsRegretSeg`, and `segVerts`. -/
private theorem seg_props_of_pointwise_eq (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ d₂ : ℕ)
    (side' : Workspace.SegmentSide) (y' : Workspace.Quadrant)
    {H : RootedGraph} (M₁ M₂ : RootedTopoMinor H I.repGraph)
    {e : ℕ × ℕ} (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2)
    {a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ ≤ (M₁.varphi e.1 e.2 hp.1 hp.2).length)
    (hb₂ : b₂ ≤ (M₂.varphi e.1 e.2 hp.1 hp.2).length)
    (hdiff : b₁ - a₁ = b₂ - a₂) (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    (hpt : ∀ (k : ℕ) (hk : k ≤ b₁ - a₁),
      (M₁.varphi e.1 e.2 hp.1 hp.2).support[a₁ + k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (M₂.varphi e.1 e.2 hp.1 hp.2).support[a₂ + k]'(by rw [SimpleGraph.Walk.length_support]; omega)) :
    (I.segVerts M₁ (e, (a₁, b₁)) = I.segVerts M₂ (e, (a₂, b₂))) ∧
    (I.IsCrossingSeg W ℓ d₁ d₂ side' y' M₁ e a₁ b₁ ↔ I.IsCrossingSeg W ℓ d₁ d₂ side' y' M₂ e a₂ b₂) ∧
    (I.IsRegretSeg W ℓ d₁ d₂ side' y' M₁ e a₁ b₁ ↔ I.IsRegretSeg W ℓ d₁ d₂ side' y' M₂ e a₂ b₂) := by
  classical
  set w₁ := M₁.varphi e.1 e.2 hp.1 hp.2
  set w₂ := M₂.varphi e.1 e.2 hp.1 hp.2
  have hlen1 := SimpleGraph.Walk.length_support w₁
  have hlen2 := SimpleGraph.Walk.length_support w₂
  have ha_eq : w₁.support[a₁]'(by omega) = w₂.support[a₂]'(by omega) := by
    simpa only [Nat.add_zero] using hpt 0 (Nat.zero_le _)
  have hb_eq : w₁.support[b₁]'(by omega) = w₂.support[b₂]'(by omega) := by
    have h := hpt (b₁ - a₁) le_rfl
    have h1 : a₁ + (b₁ - a₁) = b₁ := by omega
    have h2 : a₂ + (b₁ - a₁) = b₂ := by omega
    have hg1 : w₁.support[a₁ + (b₁ - a₁)]'(by omega) = w₁.support[b₁]'(by omega) := by congr 1
    have hg2 : w₂.support[a₂ + (b₁ - a₁)]'(by omega) = w₂.support[b₂]'(by omega) := by congr 1
    exact hg1.symm.trans (h.trans hg2)
  have hsegV : I.segVerts M₁ (e, (a₁, b₁)) = I.segVerts M₂ (e, (a₂, b₂)) := by
    ext v
    rw [I.mem_segVerts_iff M₁ hp hab₁ hb₁, I.mem_segVerts_iff M₂ hp hab₂ hb₂]
    constructor
    · rintro ⟨k, hk, h1, h2, rfl⟩
      refine ⟨a₂ + (k - a₁), by omega, by omega, by omega, ?_⟩
      have h := hpt (k - a₁) (by omega)
      have hidx : a₁ + (k - a₁) = k := by omega
      exact h.symm.trans (by congr 1)
    · rintro ⟨k, hk, h1, h2, rfl⟩
      refine ⟨a₁ + (k - a₂), by omega, by omega, by omega, ?_⟩
      have h := hpt (k - a₂) (by omega)
      have hidx : a₂ + (k - a₂) = k := by omega
      exact h.trans (by congr 1)
  have hfwd : ∀ (M₁' M₂' : RootedTopoMinor H I.repGraph)
      (hp' : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2)
      (a₁' b₁' a₂' b₂' : ℕ)
      (hb₁' : b₁' ≤ (M₁'.varphi e.1 e.2 hp'.1 hp'.2).length)
      (hb₂' : b₂' ≤ (M₂'.varphi e.1 e.2 hp'.1 hp'.2).length)
      (hdiff' : b₁' - a₁' = b₂' - a₂') (hab₁' : a₁' ≤ b₁') (hab₂' : a₂' ≤ b₂')
      (hpt' : ∀ (k : ℕ) (hk : k ≤ b₁' - a₁'),
        (M₁'.varphi e.1 e.2 hp'.1 hp'.2).support[a₁' + k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (M₂'.varphi e.1 e.2 hp'.1 hp'.2).support[a₂' + k]'(by rw [SimpleGraph.Walk.length_support]; omega)),
      I.IsCrossingSeg W ℓ d₁ d₂ side' y' M₁' e a₁' b₁' →
      I.IsCrossingSeg W ℓ d₁ d₂ side' y' M₂' e a₂' b₂' := by
    intro M₁' M₂' hp' a₁' b₁' a₂' b₂' hb₁' hb₂' hdiff' hab₁' hab₂' hpt' hc
    set u₁ := M₁'.varphi e.1 e.2 hp'.1 hp'.2
    set u₂ := M₂'.varphi e.1 e.2 hp'.1 hp'.2
    have hae : u₁.support[a₁']'(by rw [SimpleGraph.Walk.length_support]; omega) =
        u₂.support[a₂']'(by rw [SimpleGraph.Walk.length_support]; omega) := by
      simpa only [Nat.add_zero] using hpt' 0 (Nat.zero_le _)
    have hbe : u₁.support[b₁']'(by rw [SimpleGraph.Walk.length_support]; omega) =
        u₂.support[b₂']'(by rw [SimpleGraph.Walk.length_support]; omega) := by
      have h := hpt' (b₁' - a₁') le_rfl
      have hg1 : u₁.support[a₁' + (b₁' - a₁')]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₁.support[b₁']'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
      have hg2 : u₂.support[a₂' + (b₁' - a₁')]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₂.support[b₂']'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
      exact hg1.symm.trans (h.trans hg2)
    rcases hc with ⟨⟨_, hablt, _, hpl, ha1e, hb1e, hside1, hint1⟩, ⟨_, _, hq1⟩, ⟨_, kh, hkh, hkh1, hkh2, hfr1⟩⟩
    refine ⟨⟨hp', by omega, hb₂', fun k hk hk1 hk2 => ?_, hae ▸ ha1e, hbe ▸ hb1e, ?_, fun k hk hk1 hk2 => ?_⟩,
      ⟨hp', hb₂', fun k hk hk1 hk2 => ?_⟩, ⟨hp', a₂' + (kh - a₁'), by omega, by omega, by omega, ?_⟩⟩
    · have hp1 : u₁.support[a₁' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₂.support[a₂' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega) := hpt' (k - a₂') (by omega)
      have hg1 : u₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₁.support[a₁' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
        (by congr 1; omega : u₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₂.support[a₂' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans hp1.symm
      rw [hg1]; exact hpl (a₁' + (k - a₂')) (by omega) (by omega) (by omega)
    · cases side' <;> dsimp only at hside1 ⊢ <;> rwa [← hae, ← hbe]
    · have hp1 : u₁.support[a₁' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₂.support[a₂' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega) := hpt' (k - a₂') (by omega)
      have hg1 : u₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₁.support[a₁' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
        (by congr 1; omega : u₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₂.support[a₂' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans hp1.symm
      rw [hg1]; exact hint1 (a₁' + (k - a₂')) (by omega) (by omega) (by omega)
    · have hp1 : u₁.support[a₁' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₂.support[a₂' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega) := hpt' (k - a₂') (by omega)
      have hg1 : u₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₁.support[a₁' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
        (by congr 1; omega : u₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₂.support[a₂' + (k - a₂')]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans hp1.symm
      rw [hg1]; exact hq1 (a₁' + (k - a₂')) (by omega) (by omega) (by omega)
    · have hp1 : u₁.support[a₁' + (kh - a₁')]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₂.support[a₂' + (kh - a₁')]'(by rw [SimpleGraph.Walk.length_support]; omega) := hpt' (kh - a₁') (by omega)
      have hg1 : u₂.support[a₂' + (kh - a₁')]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          u₁.support[kh]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
        hp1.symm.trans (by congr 1; omega)
      rw [hg1]; exact hfr1
  have hcross : I.IsCrossingSeg W ℓ d₁ d₂ side' y' M₁ e a₁ b₁ ↔ I.IsCrossingSeg W ℓ d₁ d₂ side' y' M₂ e a₂ b₂ :=
    ⟨hfwd M₁ M₂ hp a₁ b₁ a₂ b₂ hb₁ hb₂ hdiff hab₁ hab₂ hpt,
     hfwd M₂ M₁ hp a₂ b₂ a₁ b₁ hb₂ hb₁ hdiff.symm hab₂ hab₁ (fun k hk => (hpt k (by omega)).symm)⟩
  refine ⟨hsegV, hcross, ?_⟩
  constructor
  · rintro ⟨hc, _, _, _, h1, h2⟩
    exact ⟨hcross.mp hc, hp, hab₂, hb₂, ha_eq ▸ h1, hb_eq ▸ h2⟩
  · rintro ⟨hc, _, _, _, h1, h2⟩
    exact ⟨hcross.mpr hc, hp, hab₁, hb₁, ha_eq.symm ▸ h1, hb_eq.symm ▸ h2⟩

private theorem seg_side_quad_unique (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M₁ : RootedTopoMinor H I.repGraph)
    {e : ℕ × ℕ} {a b₁ : ℕ}
    (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2)
    (hab₁ : a < b₁) (hb₁ : b₁ ≤ (M₁.varphi e.1 e.2 hp.1 hp.2).length)
    (ha_bd : (M₁.varphi e.1 e.2 hp.1 hp.2).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      (match side with | .exterior => W.frameVerts (ℓ + d₁) | .interior => W.frameVerts (ℓ - d₁)))
    (hb_bd : (M₁.varphi e.1 e.2 hp.1 hp.2).support[b₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      (match side with | .exterior => W.frameVerts (ℓ + d₁) | .interior => W.frameVerts (ℓ - d₁)))
    (ha_quad : ∃ r₂ c₂, Workspace.inQuadrant q y r₂ c₂ ∧
      (M₁.varphi e.1 e.2 hp.1 hp.2).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₂ c₂)
    {s' : Workspace.SegmentSide} {y' : Workspace.Quadrant}
    (hc : I.IsCrossingSeg W ℓ d₁ d₂ s' y' M₁ e a b₁) :
    s' = side ∧ y' = y := by
  rcases hc with ⟨⟨_, _, _, _, _, _, hside', _⟩, ⟨_, _, hq'⟩, _⟩
  have hs'_eq : s' = side := by
    by_cases h : s' = side
    · exact h
    · exfalso
      cases s' <;> cases side <;> (try exact h rfl) <;> dsimp only at hside' ha_bd hb_bd
      · rcases hside' with hm | hm
        · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ + d₁ ≠ ℓ - d₁)) hm ha_bd
        · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ + d₁ ≠ ℓ - d₁)) hm hb_bd
      · rcases hside' with hm | hm
        · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ - d₁ ≠ ℓ + d₁)) hm ha_bd
        · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ - d₁ ≠ ℓ + d₁)) hm hb_bd
  have hy'_eq : y' = y := by
    obtain ⟨r1, c1, hq1, hc1⟩ := hq' a (le_trans (le_of_lt hab₁) hb₁) le_rfl (le_of_lt hab₁)
    obtain ⟨r2, c2, hq2, hc2⟩ := ha_quad
    have heq : (r1, c1) = (r2, c2) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hc1 hc2
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    cases y' <;> cases y <;> dsimp only [Workspace.inQuadrant] at hq1 hq2 <;> first | rfl | omega
  exact ⟨hs'_eq, hy'_eq⟩

private def spliceSegMap (e : ℕ × ℕ) (a b₁ b₂ : ℕ) (s : (ℕ × ℕ) × ℕ × ℕ) : (ℕ × ℕ) × ℕ × ℕ :=
  if s.1 = e then
    if s.2.2 ≤ a then s
    else if b₁ ≤ s.2.1 then (e, (b₂ + (s.2.1 - b₁), b₂ + (s.2.2 - b₁)))
    else (e, (a, b₂))
  else s

private theorem splice_map_other_props (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ : ℕ}
    {H : RootedGraph} (M₁ M₂ : RootedTopoMinor H I.repGraph)
    {e : ℕ × ℕ} {a b₁ b₂ L : ℕ}
    (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2)
    (ha_b1 : a < b₁) (ha_b2 : a < b₂)
    (hw1_len : (M₁.varphi e.1 e.2 hp.1 hp.2).length = b₁ + L)
    (hw2_len : (M₂.varphi e.1 e.2 hp.1 hp.2).length = b₂ + L)
    (hrep_ne : ∀ u v hlt hadj, (u, v) ≠ e →
      (M₁.varphi u v hlt hadj).support = (M₂.varphi u v hlt hadj).support)
    (hpref_pt : ∀ (k : ℕ) (hk : k ≤ a),
      (M₁.varphi e.1 e.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (M₂.varphi e.1 e.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hsuff_pt : ∀ (k : ℕ) (hk : k ≤ L),
      (M₁.varphi e.1 e.2 hp.1 hp.2).support[b₁ + k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (M₂.varphi e.1 e.2 hp.1 hp.2).support[b₂ + k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (htri₁ : ∀ s' y' a' b', I.IsCrossingSeg W ℓ d₁ d₂ s' y' M₁ e a' b' →
      b' ≤ a ∨ b₁ ≤ a' ∨ (a' = a ∧ b' = b₁))
    (s' : Workspace.SegmentSide) (y' : Workspace.Quadrant) (s : (ℕ × ℕ) × ℕ × ℕ)
    (hs : s ∈ I.crossingSegs W ℓ d₁ d₂ s' y' M₁) (hne : s ≠ (e, (a, b₁))) :
    let f := spliceSegMap e a b₁ b₂
    let g := spliceSegMap e a b₂ b₁
    f s ∈ I.crossingSegs W ℓ d₁ d₂ s' y' M₂ ∧ f s ≠ (e, (a, b₂)) ∧ g (f s) = s ∧
    I.segVerts M₁ s = I.segVerts M₂ (f s) ∧
    (s ∈ I.regretSegs W ℓ d₁ d₂ s' y' M₁ ↔ f s ∈ I.regretSegs W ℓ d₁ d₂ s' y' M₂) := by
  classical
  rcases s with ⟨e', a', b'⟩
  have hc := (I.mem_crossingSegs_iff W ℓ d₁ d₂ s' y' M₁ e' a' b').mp hs
  by_cases heq : e' = e
  · rcases heq with rfl
    rcases hc with ⟨⟨_, hab', hb', _⟩, _, _⟩
    rcases htri₁ s' y' a' b' ((I.mem_crossingSegs_iff W ℓ d₁ d₂ s' y' M₁ e' a' b').mp hs) with hpre | hsuf | ⟨rfl, rfl⟩
    · have hf_eq : spliceSegMap e' a b₁ b₂ (e', (a', b')) = (e', (a', b')) := by simp [spliceSegMap, hpre]
      have hg_eq : spliceSegMap e' a b₂ b₁ (e', (a', b')) = (e', (a', b')) := by simp [spliceSegMap, hpre]
      have hprops := seg_props_of_pointwise_eq I W ℓ d₁ d₂ s' y' M₁ M₂ hp
        (a₁ := a') (b₁ := b') (a₂ := a') (b₂ := b') hb' (by omega) rfl (by omega) (by omega)
        (fun k hk => hpref_pt (a' + k) (by omega))
      dsimp only; rw [hf_eq, hg_eq, I.mem_crossingSegs_iff, I.mem_regretSegs_iff, I.mem_regretSegs_iff]
      exact ⟨hprops.2.1.mp ((I.mem_crossingSegs_iff W ℓ d₁ d₂ s' y' M₁ e' a' b').mp hs),
        fun h => by have := congrArg (fun p => p.2.2) h; dsimp only at this; omega,
        rfl, hprops.1, hprops.2.2⟩
    · have hnot_le : ¬ b' ≤ a := by omega
      have hf_eq : spliceSegMap e' a b₁ b₂ (e', (a', b')) = (e', (b₂ + (a' - b₁), b₂ + (b' - b₁))) := by
        simp only [spliceSegMap, ↓reduceIte, hnot_le, hsuf]
      have hg_eq : spliceSegMap e' a b₂ b₁ (spliceSegMap e' a b₁ b₂ (e', (a', b'))) = (e', (a', b')) := by
        rw [hf_eq]; simp only [spliceSegMap, ↓reduceIte]
        have h1 : ¬ b₂ + (b' - b₁) ≤ a := by omega
        have h2 : b₂ ≤ b₂ + (a' - b₁) := by omega
        simp only [h1, h2, ↓reduceIte]; ext <;> dsimp <;> omega
      have hprops := seg_props_of_pointwise_eq I W ℓ d₁ d₂ s' y' M₁ M₂ hp
        (a₁ := a') (b₁ := b') (a₂ := b₂ + (a' - b₁)) (b₂ := b₂ + (b' - b₁))
        hb' (by omega) (by omega) (by omega) (by omega)
        (fun k hk =>
          (list_getElem_eq_of_eq rfl _ _ (by omega : a' + k = b₁ + ((a' - b₁) + k))).trans
            ((hsuff_pt ((a' - b₁) + k) (by omega)).trans
              (list_getElem_eq_of_eq rfl _ _ (by omega))))
      dsimp only; rw [hf_eq, I.mem_crossingSegs_iff, I.mem_regretSegs_iff, I.mem_regretSegs_iff]
      exact ⟨hprops.2.1.mp ((I.mem_crossingSegs_iff W ℓ d₁ d₂ s' y' M₁ e' a' b').mp hs),
        fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega,
        by rw [← hf_eq]; exact hg_eq, hprops.1, hprops.2.2⟩
    · exact absurd rfl hne
  · have hf_eq : spliceSegMap e a b₁ b₂ (e', (a', b')) = (e', (a', b')) := by simp [spliceSegMap, heq]
    have hg_eq : spliceSegMap e a b₂ b₁ (e', (a', b')) = (e', (a', b')) := by simp [spliceSegMap, heq]
    rcases hc with ⟨⟨hp', hab', hb', _⟩, _, _⟩
    have hsupp_eq := hrep_ne e'.1 e'.2 hp'.1 hp'.2 heq
    have hlen_eq : (M₁.varphi e'.1 e'.2 hp'.1 hp'.2).length = (M₂.varphi e'.1 e'.2 hp'.1 hp'.2).length := by
      have h := congrArg List.length hsupp_eq; simp only [SimpleGraph.Walk.length_support] at h; omega
    have hprops := seg_props_of_pointwise_eq I W ℓ d₁ d₂ s' y' M₁ M₂ hp'
      (a₁ := a') (b₁ := b') (a₂ := a') (b₂ := b') hb' (by omega) rfl (by omega) (by omega)
      (fun k hk => list_getElem_eq_of_eq hsupp_eq _ _ rfl)
    dsimp only; rw [hf_eq, hg_eq, I.mem_crossingSegs_iff, I.mem_regretSegs_iff, I.mem_regretSegs_iff]
    exact ⟨hprops.2.1.mp ((I.mem_crossingSegs_iff W ℓ d₁ d₂ s' y' M₁ e' a' b').mp hs),
      fun h => heq (congrArg Prod.fst h), rfl, hprops.1, hprops.2.2⟩

private theorem regretSum_eq_of_bij (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₂ : ℕ}
    (s' : Workspace.SegmentSide) {H : RootedGraph} (M₁ M₂ : RootedTopoMinor H I.repGraph)
    (f g : (ℕ × ℕ) × ℕ × ℕ → (ℕ × ℕ) × ℕ × ℕ)
    (S₁ S₂ : Finset ((ℕ × ℕ) × ℕ × ℕ))
    (hf_mem : ∀ s ∈ S₁, f s ∈ S₂ ∧ g (f s) = s ∧ I.segVerts M₁ s = I.segVerts M₂ (f s))
    (hg_mem : ∀ s ∈ S₂, g s ∈ S₁ ∧ f (g s) = s) :
    S₁.sum (fun s => (I.regretCostOfSeg W ℓ d₂ s' M₁ s).2) =
    S₂.sum (fun s => (I.regretCostOfSeg W ℓ d₂ s' M₂ s).2) := by
  refine Finset.sum_bij (fun s _ => f s) (fun s hs => (hf_mem s hs).1)
    (fun s₁ hs₁ s₂ hs₂ hfeq => by rw [← (hf_mem s₁ hs₁).2.1, ← (hf_mem s₂ hs₂).2.1, hfeq])
    (fun s hs => ⟨g s, (hg_mem s hs).1, (hg_mem s hs).2⟩)
    (fun s hs => by rw [regretCostOfSeg_eq_of_segVerts_eq I W ℓ d₂ s' M₁ M₂ (hf_mem s hs).2.2])

/-- Helper: given the triple-split comparison between `M'` and `M_new'` on edge `e` (with all
other edges having identical supports), establishes the crossing bound `≤ β` for every `(s', y')`,
exact regret-cost equality for every `(s', y') ≠ (side, y)`, and exact erased-sum equality on
`(side, y)` for every `idx : Fin (2 * d₂ + 1)`. -/
private theorem reroute_bijection_and_other_costs (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ β : ℕ}
    (hd₂d₁ : d₂ < d₁)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' M_new' : RootedTopoMinor H I.repGraph)
    (hfc : ∀ s qy, (I.crossingSegs W ℓ d₁ d₂ s qy M').card ≤ β)
    {seg : (ℕ × ℕ) × ℕ × ℕ}
    (hseg : seg ∈ I.regretSegs W ℓ d₁ d₂ side y M')
    {T : FinSimpleGraph} (D : I.RegretCycleData W ℓ d₁ d₂ side y M' T seg)
    (hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2)
    (hab : seg.2.1 < seg.2.2) (hb : seg.2.2 ≤ (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length)
    (hrep_ne_supp : ∀ u v hlt hadj, (u, v) ≠ seg.1 →
      (M_new'.varphi u v hlt hadj).support = (M'.varphi u v hlt hadj).support)
    {s₀ u₀ v₀ t₀ : ℕ}
    (P₁ : I.repGraph.graph.adj.Walk s₀ u₀)
    (M_old : I.repGraph.graph.adj.Walk u₀ v₀)
    (M_mid : I.repGraph.graph.adj.Walk u₀ v₀)
    (S₂ : I.repGraph.graph.adj.Walk v₀ t₀)
    (hw_old_supp : (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support = (P₁.append (M_old.append S₂)).support)
    (hw_new_supp : (M_new'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support = (P₁.append (M_mid.append S₂)).support)
    (hP1_len : P₁.length = seg.2.1) (hMold_len : M_old.length = seg.2.2 - seg.2.1)
    (hMmid_pos : 1 ≤ M_mid.length)
    (hMmid_int : ∀ k (hk : k ≤ M_mid.length), 0 < k → k < M_mid.length →
      M_mid.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁) :
    let seg_new : (ℕ × ℕ) × ℕ × ℕ := (seg.1, (seg.2.1, seg.2.1 + M_mid.length))
    (∀ s' y', (I.crossingSegs W ℓ d₁ d₂ s' y' M_new').card ≤ β) ∧
    (∀ s' y', (s' ≠ side ∨ y' ≠ y) →
      ∀ idx : Fin (2 * d₂ + 1),
        I.regretCostOfSideQuad W ℓ d₁ d₂ s' y' M_new' idx =
        I.regretCostOfSideQuad W ℓ d₁ d₂ s' y' M' idx) ∧
    (∀ idx : Fin (2 * d₂ + 1),
      let target := regretCostTargetFrame ℓ d₂ side idx
      (((I.regretSegs W ℓ d₁ d₂ side y M_new').filter fun s =>
          (I.regretCostOfSeg W ℓ d₂ side M_new' s).1 = target).erase seg_new).sum
        (fun s => (I.regretCostOfSeg W ℓ d₂ side M_new' s).2) =
      (((I.regretSegs W ℓ d₁ d₂ side y M').filter fun s =>
          (I.regretCostOfSeg W ℓ d₂ side M' s).1 = target).erase seg).sum
        (fun s => (I.regretCostOfSeg W ℓ d₂ side M' s).2)) := by
  classical
  intro seg_new
  have hd₁_pos : 0 < d₁ := Nat.zero_lt_of_lt hd₂d₁
  let e := seg.1; let a := seg.2.1; let b := seg.2.2; let b_new := a + M_mid.length
  have ha_bnew : a < b_new := by omega
  have hw_old_len : (M'.varphi e.1 e.2 hp.1 hp.2).length = b + S₂.length := by
    have h := congrArg List.length hw_old_supp
    simp only [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_append] at h
    dsimp only [e, a, b] at h ⊢; omega
  have hw_new_len : (M_new'.varphi e.1 e.2 hp.1 hp.2).length = b_new + S₂.length := by
    have h := congrArg List.length hw_new_supp
    simp only [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_append] at h
    dsimp only [e, a, b_new] at h ⊢; omega
  have hw_old_len_seg : (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length = b + S₂.length := hw_old_len
  have hw_new_len_seg : (M_new'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length = b_new + S₂.length := hw_new_len
  have hb_new_le : b_new ≤ (M_new'.varphi e.1 e.2 hp.1 hp.2).length := by omega
  have hreg_orig := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' e a b).mp hseg
  rcases hreg_orig with ⟨⟨⟨_, _, _, _, ha_end, hb_end, _, hint_ab⟩, _, _⟩, ⟨_, _, _, ha_bd, hb_bd⟩⟩
  have hMold_int : ∀ k (hk : k ≤ M_old.length), 0 < k → k < M_old.length →
      M_old.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁ := fun k hk hk0 hkL => by
    have h1 : M_old.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (M'.varphi e.1 e.2 hp.1 hp.2).support[a + k]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      ((triple_append_getElem P₁ M_old S₂).2.1 k hk).symm.trans (list_getElem_eq_of_eq hw_old_supp.symm _ _ (by omega))
    rw [h1]; exact hint_ab (a + k) (by omega) (by omega) (by omega)
  have hpref_pt : ∀ (k : ℕ) (hk : k ≤ a),
      (M_new'.varphi e.1 e.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (M'.varphi e.1 e.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := fun k hk =>
    ((list_getElem_eq_of_eq hw_new_supp _ _ rfl).trans
      ((triple_append_getElem P₁ M_mid S₂).1 k (by omega))).trans
      (((triple_append_getElem P₁ M_old S₂).1 k (by omega)).symm.trans
        (list_getElem_eq_of_eq hw_old_supp.symm _ _ rfl))
  have hsuff_pt : ∀ (k : ℕ) (hk : k ≤ S₂.length),
      (M_new'.varphi e.1 e.2 hp.1 hp.2).support[b_new + k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (M'.varphi e.1 e.2 hp.1 hp.2).support[b + k]'(by rw [SimpleGraph.Walk.length_support]; omega) := fun k hk =>
    ((list_getElem_eq_of_eq hw_new_supp _ _ (by omega)).trans
      ((triple_append_getElem P₁ M_mid S₂).2.2 k hk)).trans
      (((triple_append_getElem P₁ M_old S₂).2.2 k hk).symm.trans
        (list_getElem_eq_of_eq hw_old_supp.symm _ _ (by omega)))
  have hu0_eq : u₀ = (M'.varphi e.1 e.2 hp.1 hp.2).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
    (walk_support_last_r P₁).symm.trans (((triple_append_getElem P₁ M_old S₂).1 P₁.length le_rfl).symm.trans
      (list_getElem_eq_of_eq hw_old_supp.symm _ _ hP1_len))
  have hv0_eq : v₀ = (M'.varphi e.1 e.2 hp.1 hp.2).support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
    (walk_support_zero_r S₂).symm.trans (((triple_append_getElem P₁ M_old S₂).2.2 0 (Nat.zero_le _)).symm.trans
      (list_getElem_eq_of_eq hw_old_supp.symm _ _ (by omega)))
  have hu0_end : u₀ ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁) := hu0_eq.symm ▸ ha_end
  have hv0_end : v₀ ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁) := hv0_eq.symm ▸ hb_end
  have htri_new : ∀ s' y' a' b', I.IsCrossingSeg W ℓ d₁ d₂ s' y' M_new' e a' b' →
      b' ≤ a ∨ b_new ≤ a' ∨ (a' = a ∧ b' = b_new) := by
    intro s' y' a' b' hc
    rcases hc with ⟨⟨_, hab', hb', _, hae', hbe', _, hint'⟩, _, _⟩
    have hlen_t : (P₁.append (M_mid.append S₂)).length = b_new + S₂.length := by
      simp only [SimpleGraph.Walk.length_append]; omega
    have htri := annulus_seg_trichotomy I W P₁ M_mid S₂ hMmid_pos hu0_end hv0_end hMmid_int
      (a' := a') (b' := b') hab' (by omega)
      ((list_getElem_eq_of_eq hw_new_supp.symm _ _ rfl) ▸ hae')
      ((list_getElem_eq_of_eq hw_new_supp.symm _ _ rfl) ▸ hbe')
      (fun k hk h1 h2 => (list_getElem_eq_of_eq hw_new_supp.symm _ _ rfl) ▸ hint' k (by omega) h1 h2)
    rw [hP1_len] at htri; exact htri
  have htri_old : ∀ s' y' a' b', I.IsCrossingSeg W ℓ d₁ d₂ s' y' M' e a' b' →
      b' ≤ a ∨ b ≤ a' ∨ (a' = a ∧ b' = b) := by
    intro s' y' a' b' hc
    rcases hc with ⟨⟨_, hab', hb', _, hae', hbe', _, hint'⟩, _, _⟩
    have hlen_t : (P₁.append (M_old.append S₂)).length = b + S₂.length := by
      simp only [SimpleGraph.Walk.length_append]; omega
    have htri := annulus_seg_trichotomy I W P₁ M_old S₂ (by omega) hu0_end hv0_end hMold_int
      (a' := a') (b' := b') hab' (by omega)
      ((list_getElem_eq_of_eq hw_old_supp.symm _ _ rfl) ▸ hae')
      ((list_getElem_eq_of_eq hw_old_supp.symm _ _ rfl) ▸ hbe')
      (fun k hk h1 h2 => (list_getElem_eq_of_eq hw_old_supp.symm _ _ rfl) ▸ hint' k (by omega) h1 h2)
    have hadd : a + M_old.length = b := by omega
    rw [hP1_len, hadd] at htri; exact htri
  have ha_quad_old : ∃ r₂ c₂, Workspace.inQuadrant q y r₂ c₂ ∧
      (M'.varphi e.1 e.2 hp.1 hp.2).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₂ c₂ := by
    have h := D.hQ_get hp (le_of_lt hab) hb 0 (Nat.zero_le _)
    have h0 : (M'.varphi e.1 e.2 hp.1 hp.2).support[a + 0]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (M'.varphi e.1 e.2 hp.1 hp.2).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1
    exact D.hQ_quad _ (by rw [← h0, ← h]; exact List.getElem_mem _)
  have ha_new : (M_new'.varphi e.1 e.2 hp.1 hp.2).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (M'.varphi e.1 e.2 hp.1 hp.2).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) := hpref_pt a le_rfl
  have hb_new' : (M_new'.varphi e.1 e.2 hp.1 hp.2).support[b_new]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (M'.varphi e.1 e.2 hp.1 hp.2).support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    simpa only [Nat.add_zero] using hsuff_pt 0 (Nat.zero_le _)
  have hseg_new_only : ∀ s' y', I.IsCrossingSeg W ℓ d₁ d₂ s' y' M_new' e a b_new → s' = side ∧ y' = y :=
    fun s' y' hc => seg_side_quad_unique I W hd₁_pos side y M_new' hp ha_bnew hb_new_le
      (ha_new.symm ▸ ha_bd) (hb_new'.symm ▸ hb_bd) (ha_new.symm ▸ ha_quad_old) hc
  have hseg_old_only : ∀ s' y', I.IsCrossingSeg W ℓ d₁ d₂ s' y' M' e a b → s' = side ∧ y' = y :=
    fun s' y' hc => seg_side_quad_unique I W hd₁_pos side y M' hp hab hb ha_bd hb_bd ha_quad_old hc
  let fMap := spliceSegMap e a b_new b
  let gMap := spliceSegMap e a b b_new
  have hf_mid : fMap seg_new = seg := by
    have hnot : ¬ b_new ≤ a := Nat.not_le.mpr ha_bnew
    simp only [fMap, spliceSegMap, seg_new, e, a, b, b_new, ↓reduceIte, hnot]
  have hfMap_other : ∀ s' y' s, s ∈ I.crossingSegs W ℓ d₁ d₂ s' y' M_new' → s ≠ seg_new →
      fMap s ∈ I.crossingSegs W ℓ d₁ d₂ s' y' M' ∧ fMap s ≠ seg ∧ gMap (fMap s) = s ∧
      I.segVerts M_new' s = I.segVerts M' (fMap s) ∧
      (s ∈ I.regretSegs W ℓ d₁ d₂ s' y' M_new' ↔ fMap s ∈ I.regretSegs W ℓ d₁ d₂ s' y' M') :=
    fun s' y' s hs hne => splice_map_other_props I W M_new' M' hp ha_bnew hab hw_new_len hw_old_len
      hrep_ne_supp hpref_pt hsuff_pt htri_new s' y' s hs hne
  have hgMap_other : ∀ s' y' s, s ∈ I.crossingSegs W ℓ d₁ d₂ s' y' M' → s ≠ seg →
      gMap s ∈ I.crossingSegs W ℓ d₁ d₂ s' y' M_new' ∧ gMap s ≠ seg_new ∧ fMap (gMap s) = s ∧
      I.segVerts M' s = I.segVerts M_new' (gMap s) ∧
      (s ∈ I.regretSegs W ℓ d₁ d₂ s' y' M' ↔ gMap s ∈ I.regretSegs W ℓ d₁ d₂ s' y' M_new') :=
    fun s' y' s hs hne => splice_map_other_props I W M' M_new' hp hab ha_bnew hw_old_len hw_new_len
      (fun u v hlt hadj hne' => (hrep_ne_supp u v hlt hadj hne').symm)
      (fun k hk => (hpref_pt k hk).symm) (fun k hk => (hsuff_pt k hk).symm) htri_old s' y' s hs hne
  refine ⟨?_, ?_, ?_⟩
  · intro s' y'
    refine le_trans ?_ (hfc s' y')
    refine Finset.card_le_card_of_injOn fMap (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ hfeq => ?_)
    · by_cases hEq : s = seg_new
      · subst hEq
        have ⟨hs', hy'⟩ := hseg_new_only s' y' ((I.mem_crossingSegs_iff W ℓ d₁ d₂ s' y' M_new' e a b_new).mp hs)
        rw [hf_mid, hs', hy']
        exact I.regretSegs_subset_crossingSegs W ℓ d₁ d₂ side y M' hseg
      · exact (hfMap_other s' y' s hs hEq).1
    · by_cases h1 : s₁ = seg_new <;> by_cases h2 : s₂ = seg_new
      · exact h1.trans h2.symm
      · exact absurd (hfeq.symm.trans (h1 ▸ hf_mid)) (hfMap_other s' y' s₂ hs₂ h2).2.1
      · exact absurd (hfeq.trans (h2 ▸ hf_mid)) (hfMap_other s' y' s₁ hs₁ h1).2.1
      · rw [← (hfMap_other s' y' s₁ hs₁ h1).2.2.1, ← (hfMap_other s' y' s₂ hs₂ h2).2.2.1, hfeq]
  · intro s' y' hne idx
    simp only [regretCostOfSideQuad]
    refine regretSum_eq_of_bij I W s' M_new' M' fMap gMap _ _ (fun s hs => ?_) (fun s hs => ?_)
    · rcases Finset.mem_filter.mp hs with ⟨hreg_s, hcost_s⟩
      have hcr_s := I.regretSegs_subset_crossingSegs W ℓ d₁ d₂ s' y' M_new' hreg_s
      have hne_s : s ≠ seg_new := fun h => by
        subst h
        have ⟨hs', hy'⟩ := hseg_new_only s' y' ((I.mem_crossingSegs_iff W ℓ d₁ d₂ s' y' M_new' e a b_new).mp hcr_s)
        exact hne.elim (fun h1 => h1 hs') (fun h2 => h2 hy')
      obtain ⟨_, _, hgf, hv_eq, hreg_iff⟩ := hfMap_other s' y' s hcr_s hne_s
      exact ⟨Finset.mem_filter.mpr ⟨hreg_iff.mp hreg_s,
        by rw [← regretCostOfSeg_eq_of_segVerts_eq I W ℓ d₂ s' M_new' M' hv_eq]; exact hcost_s⟩, hgf, hv_eq⟩
    · rcases Finset.mem_filter.mp hs with ⟨hreg_s, hcost_s⟩
      have hcr_s := I.regretSegs_subset_crossingSegs W ℓ d₁ d₂ s' y' M' hreg_s
      have hne_s : s ≠ seg := fun h => by
        subst h
        have ⟨hs', hy'⟩ := hseg_old_only s' y' ((I.mem_crossingSegs_iff W ℓ d₁ d₂ s' y' M' e a b).mp hcr_s)
        exact hne.elim (fun h1 => h1 hs') (fun h2 => h2 hy')
      obtain ⟨_, _, hfg, hv_eq, hreg_iff⟩ := hgMap_other s' y' s hcr_s hne_s
      exact ⟨Finset.mem_filter.mpr ⟨hreg_iff.mp hreg_s,
        by rw [← regretCostOfSeg_eq_of_segVerts_eq I W ℓ d₂ s' M' M_new' hv_eq]; exact hcost_s⟩, hfg⟩
  · intro idx
    dsimp only
    refine regretSum_eq_of_bij I W side M_new' M' fMap gMap _ _ (fun s hs => ?_) (fun s hs => ?_)
    · rcases Finset.mem_erase.mp hs with ⟨hne_s, hfs⟩
      rcases Finset.mem_filter.mp hfs with ⟨hreg_s, hcost_s⟩
      have hcr_s := I.regretSegs_subset_crossingSegs W ℓ d₁ d₂ side y M_new' hreg_s
      obtain ⟨_, hne_old, hgf, hv_eq, hreg_iff⟩ := hfMap_other side y s hcr_s hne_s
      exact ⟨Finset.mem_erase.mpr ⟨hne_old, Finset.mem_filter.mpr ⟨hreg_iff.mp hreg_s,
        by rw [← regretCostOfSeg_eq_of_segVerts_eq I W ℓ d₂ side M_new' M' hv_eq]; exact hcost_s⟩⟩, hgf, hv_eq⟩
    · rcases Finset.mem_erase.mp hs with ⟨hne_s, hfs⟩
      rcases Finset.mem_filter.mp hfs with ⟨hreg_s, hcost_s⟩
      have hcr_s := I.regretSegs_subset_crossingSegs W ℓ d₁ d₂ side y M' hreg_s
      obtain ⟨_, hne_new, hfg, hv_eq, hreg_iff⟩ := hgMap_other side y s hcr_s hne_s
      exact ⟨Finset.mem_erase.mpr ⟨hne_new, Finset.mem_filter.mpr ⟨hreg_iff.mp hreg_s,
        by rw [← regretCostOfSeg_eq_of_segVerts_eq I W ℓ d₂ side M' M_new' hv_eq]; exact hcost_s⟩⟩, hfg⟩

private theorem segVerts_eq_of_triple_mid (I : FlpszInstance)
    {H : RootedGraph} (M_new' : RootedTopoMinor H I.repGraph)
    {e : ℕ × ℕ} {a : ℕ} (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2)
    {s₀ u₀ v₀ t₀ : ℕ}
    (P₁ : I.repGraph.graph.adj.Walk s₀ u₀)
    (M_mid : I.repGraph.graph.adj.Walk u₀ v₀)
    (S₂ : I.repGraph.graph.adj.Walk v₀ t₀)
    (hw_new_supp : (M_new'.varphi e.1 e.2 hp.1 hp.2).support = (P₁.append (M_mid.append S₂)).support)
    (hP1_len : P₁.length = a) :
    I.segVerts M_new' (e, (a, a + M_mid.length)) = M_mid.support.toFinset := by
  have hw_len : (M_new'.varphi e.1 e.2 hp.1 hp.2).length = a + M_mid.length + S₂.length := by
    have h := congrArg List.length hw_new_supp
    simp only [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_append] at h; omega
  ext v
  rw [I.mem_segVerts_iff M_new' hp (a := a) (b := a + M_mid.length) (by omega) (by omega), List.mem_toFinset]
  constructor
  · rintro ⟨k, hk, h1, h2, rfl⟩
    have hEq : (M_new'.varphi e.1 e.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        M_mid.support[k - a]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      (list_getElem_eq_of_eq hw_new_supp _ _ (by omega : k = P₁.length + (k - a))).trans
        ((triple_append_getElem P₁ M_mid S₂).2.1 (k - a) (by omega))
    rw [hEq]; exact List.getElem_mem _
  · intro hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hlm := SimpleGraph.Walk.length_support M_mid
    refine ⟨a + k, by omega, by omega, by omega, ?_⟩
    exact (list_getElem_eq_of_eq hw_new_supp _ _ (by omega : a + k = P₁.length + k)).trans
      ((triple_append_getElem P₁ M_mid S₂).2.1 k (by omega))

private theorem side_y_cost_cmp (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ : ℕ} (hd₂ℓ : d₂ ≤ ℓ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' M_new' : RootedTopoMinor H I.repGraph)
    {seg seg_new : (ℕ × ℕ) × ℕ × ℕ} {h_star : ℕ}
    (hseg : seg ∈ I.regretSegs W ℓ d₁ d₂ side y M')
    (hh_star : h_star = (I.regretCostOfSeg W ℓ d₂ side M' seg).1)
    (hh_range : ℓ - d₂ ≤ h_star ∧ h_star ≤ ℓ + d₂)
    (hrest_eq : ∀ idx : Fin (2 * d₂ + 1),
      let target := regretCostTargetFrame ℓ d₂ side idx
      (((I.regretSegs W ℓ d₁ d₂ side y M_new').filter fun s =>
          (I.regretCostOfSeg W ℓ d₂ side M_new' s).1 = target).erase seg_new).sum
        (fun s => (I.regretCostOfSeg W ℓ d₂ side M_new' s).2) =
      (((I.regretSegs W ℓ d₁ d₂ side y M').filter fun s =>
          (I.regretCostOfSeg W ℓ d₂ side M' s).1 = target).erase seg).sum
        (fun s => (I.regretCostOfSeg W ℓ d₂ side M' s).2))
    (hseg_cmp :
      (∀ t, ℓ - d₂ ≤ t → t ≤ ℓ + d₂ →
        (match side with | .exterior => t < h_star | .interior => h_star < t) →
        (I.regretCostOfSeg W ℓ d₂ side M' seg).1 ≠ t ∧
        ((I.regretCostOfSeg W ℓ d₂ side M_new' seg_new).1 = t →
         (I.regretCostOfSeg W ℓ d₂ side M_new' seg_new).2 = 0)) ∧
      0 < (I.regretCostOfSeg W ℓ d₂ side M' seg).2 ∧
      ((I.regretCostOfSeg W ℓ d₂ side M_new' seg_new).1 = h_star →
       (I.regretCostOfSeg W ℓ d₂ side M_new' seg_new).2 < (I.regretCostOfSeg W ℓ d₂ side M' seg).2)) :
    ∃ idx_star : Fin (2 * d₂ + 1),
      (∀ j : Fin (2 * d₂ + 1), j < idx_star →
        I.regretCostOfSideQuad W ℓ d₁ d₂ side y M_new' j =
        I.regretCostOfSideQuad W ℓ d₁ d₂ side y M' j) ∧
      I.regretCostOfSideQuad W ℓ d₁ d₂ side y M_new' idx_star <
      I.regretCostOfSideQuad W ℓ d₁ d₂ side y M' idx_star := by
  classical
  let idx_star : Fin (2 * d₂ + 1) :=
    Workspace.SegmentSide.casesOn (motive := fun _ => Fin (2 * d₂ + 1)) side
      ⟨h_star - (ℓ - d₂), by omega⟩ ⟨(ℓ + d₂) - h_star, by omega⟩
  have htarget_star : regretCostTargetFrame ℓ d₂ side idx_star = h_star := by
    cases side <;> dsimp only [idx_star, regretCostTargetFrame] <;> omega
  refine ⟨idx_star, ?_, ?_⟩
  · intro j hj
    set target := regretCostTargetFrame ℓ d₂ side j
    have ht_b : ℓ - d₂ ≤ target ∧ target ≤ ℓ + d₂ := by
      cases side <;> simp only [target, regretCostTargetFrame] <;> omega
    have ht_deep : match side with | .exterior => target < h_star | .interior => h_star < target := by
      cases side <;> dsimp only [idx_star, target, regretCostTargetFrame] at hj ⊢ <;>
        simp only [Fin.lt_def] at hj <;> omega
    obtain ⟨hold_ne, hnew_zero⟩ := hseg_cmp.1 target ht_b.1 ht_b.2 (by cases side <;> exact ht_deep)
    have hrest := hrest_eq j
    simp only [regretCostOfSideQuad]
    set S_new := (I.regretSegs W ℓ d₁ d₂ side y M_new').filter fun s => (I.regretCostOfSeg W ℓ d₂ side M_new' s).1 = target
    set S_old := (I.regretSegs W ℓ d₁ d₂ side y M').filter fun s => (I.regretCostOfSeg W ℓ d₂ side M' s).1 = target
    have hnot_old : seg ∉ S_old := fun h => hold_ne (Finset.mem_filter.mp h).2
    have hsum_old : S_old.sum (fun s => (I.regretCostOfSeg W ℓ d₂ side M' s).2) =
        (S_old.erase seg).sum (fun s => (I.regretCostOfSeg W ℓ d₂ side M' s).2) :=
      (Finset.erase_eq_of_notMem hnot_old).symm ▸ rfl
    rw [hsum_old, ← hrest]
    by_cases hmem_new : seg_new ∈ S_new
    · rw [← Finset.add_sum_erase S_new _ hmem_new, hnew_zero (Finset.mem_filter.mp hmem_new).2, Nat.zero_add]
    · rw [Finset.erase_eq_of_notMem hmem_new]
  · have hrest := hrest_eq idx_star
    simp only [regretCostOfSideQuad, htarget_star] at hrest ⊢
    set S_new := (I.regretSegs W ℓ d₁ d₂ side y M_new').filter fun s => (I.regretCostOfSeg W ℓ d₂ side M_new' s).1 = h_star
    set S_old := (I.regretSegs W ℓ d₁ d₂ side y M').filter fun s => (I.regretCostOfSeg W ℓ d₂ side M' s).1 = h_star
    have hmem_old : seg ∈ S_old := Finset.mem_filter.mpr ⟨hseg, hh_star.symm⟩
    rw [← Finset.add_sum_erase S_old _ hmem_old]
    by_cases hmem_new : seg_new ∈ S_new
    · rw [← Finset.add_sum_erase S_new _ hmem_new, hrest]
      exact Nat.add_lt_add_right (hseg_cmp.2.2 (Finset.mem_filter.mp hmem_new).2) _
    · rw [← Finset.erase_eq_of_notMem hmem_new, hrest]
      exact Nat.lt_add_of_pos_left hseg_cmp.2.1

private theorem costLt_of_side_quad_lt {n : ℕ}
    (f g : Workspace.SegmentSide → Workspace.Quadrant → Fin n → ℕ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant) (idx_star : Fin n)
    (hother : ∀ s' y', (s' ≠ side ∨ y' ≠ y) → ∀ idx, f s' y' idx = g s' y' idx)
    (heq : ∀ j, j < idx_star → f side y j = g side y j)
    (hlt : f side y idx_star < g side y idx_star) :
    costLt
      (fun idx =>
        f .exterior .upLeft idx + f .exterior .upRight idx +
        f .exterior .downLeft idx + f .exterior .downRight idx +
        f .interior .upLeft idx + f .interior .upRight idx +
        f .interior .downLeft idx + f .interior .downRight idx)
      (fun idx =>
        g .exterior .upLeft idx + g .exterior .upRight idx +
        g .exterior .downLeft idx + g .exterior .downRight idx +
        g .interior .upLeft idx + g .interior .upRight idx +
        g .interior .downLeft idx + g .interior .downRight idx) := by
  refine ⟨idx_star, fun j hj => ?_, ?_⟩
  · have h8 : ∀ s' y', f s' y' j = g s' y' j := fun s' y' => by
      by_cases hs : s' = side
      · by_cases hy : y' = y
        · subst hs hy; exact heq j hj
        · exact hother s' y' (Or.inr hy) j
      · exact hother s' y' (Or.inl hs) j
    simp only [h8]
  · have hle : ∀ s' y', f s' y' idx_star ≤ g s' y' idx_star := fun s' y' => by
      by_cases hs : s' = side
      · by_cases hy : y' = y
        · subst hs hy; exact Nat.le_of_lt hlt
        · exact Nat.le_of_eq (hother s' y' (Or.inr hy) idx_star)
      · exact Nat.le_of_eq (hother s' y' (Or.inl hs) idx_star)
    have h1 := hle .exterior .upLeft; have h2 := hle .exterior .upRight
    have h3 := hle .exterior .downLeft; have h4 := hle .exterior .downRight
    have h5 := hle .interior .upLeft; have h6 := hle .interior .upRight
    have h7 := hle .interior .downLeft; have h8 := hle .interior .downRight
    dsimp only
    cases side <;> cases y <;> omega

/-- **Rerouting decreases regret cost** (`[FLPSZ, Claim 11.3]` rerouting step):
when all internal vertices of the shortcut chord `R` (on `Frame[t_cut]`, strictly shallower than
`h_star`) avoid `(I.repWitness M).realization.verts`, rerouting `M` along the flap-expanded walk
`R_G` yields a witness `M_new` preserving `phi`, `(ℓ, d₁)`-terminal-freeness, `(ℓ, d₁, α)`-vacancy,
`(ℓ, d₁, d₂, β)`-few-crossings, exterior vertices/edges outside `I.extRegion (W.frameBandVerts ℓ d₁)`,
and strictly decreasing `I.regretCostOfWitness W ℓ d₁ d₂` under `costLt`. -/
public theorem reroute_witness_decreases_cost (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ α β : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M) (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (hfc : ∀ s qy, (I.crossingSegs W ℓ d₁ d₂ s qy (I.repWitness M)).card ≤ β)
    {seg : (ℕ × ℕ) × ℕ × ℕ}
    (hseg : seg ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M))
    {T : FinSimpleGraph} (D : I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg)
    {h_star t_cut : ℕ}
    (hh_star : h_star = (I.regretCostOfSeg W ℓ d₂ side (I.repWitness M) seg).1)
    (hh_range : ℓ - d₂ ≤ h_star ∧ h_star ≤ ℓ + d₂)
    (ht_range : ℓ - d₂ ≤ t_cut ∧ t_cut ≤ ℓ + d₂)
    (ht_shallower : match side with | .exterior => h_star < t_cut | .interior => t_cut < h_star)
    {k_hit p_idx q_idx : ℕ}
    (hp0 : 0 < p_idx) (hpk : p_idx < k_hit) (hkq : k_hit < q_idx) (hqL : q_idx < D.Q.length)
    (hvhit_fr : D.Q.support[k_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts h_star)
    (R : I.D.plane.adj.Walk (D.Q.support[p_idx]'(by rw [SimpleGraph.Walk.length_support]; omega))
                            (D.Q.support[q_idx]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hR_cells : ∀ x ∈ R.support, ∃ rx : Fin (2 * q),
      Workspace.inQuadrant q y rx ⟨regretFrameCol q y t_cut, regretFrameCol_lt hℓd₁ (by omega) y⟩ ∧
      Workspace.vacantRow q ℓ d₁ α rx ∧
      x ∈ W.cell rx ⟨regretFrameCol q y t_cut, regretFrameCol_lt hℓd₁ (by omega) y⟩)
    (hR_int_disj : ∀ x ∈ R.support.tail.dropLast, x ∉ (I.repWitness M).realization.verts) :
    ∃ M_new : RootedTopoMinor H I.G,
      M_new.phi = M.phi ∧
      I.IsWitnessTermFree W ℓ d₁ M_new ∧
      I.IsWitnessVacant W ℓ d₁ α M_new ∧
      (∀ s qy, (I.crossingSegs W ℓ d₁ d₂ s qy (I.repWitness M_new)).card ≤ β) ∧
      (∀ x ∈ M_new.realization.verts,
        x ∉ I.extRegion (W.frameBandVerts ℓ d₁) → x ∈ M.realization.verts) ∧
      (∀ u w, M_new.realization.adj.Adj u w →
        ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d₁)) →
        M.realization.adj.Adj u w) ∧
      costLt (I.regretCostOfWitness W ℓ d₁ d₂ (I.repWitness M_new))
             (I.regretCostOfWitness W ℓ d₁ d₂ (I.repWitness M)) := by
  classical
  have ht_ne : t_cut ≠ h_star := by cases side <;> dsimp only at ht_shallower <;> omega
  have hd₂ℓ : d₂ ≤ ℓ := by omega
  obtain ⟨RD, hRD⟩ := build_rerouted_witness I W hℓd₁ hd₂d₁ hd₁α side y M htf hvac hseg D ht_range ht_ne
    hp0 hpk hkq hqL hvhit_fr R hR_cells hR_int_disj
  let M' := I.repWitness M
  let M_new' := I.repWitness RD.M_new
  let seg_new : (ℕ × ℕ) × ℕ × ℕ := (seg.1, (seg.2.1, seg.2.1 + RD.M_mid.length))
  obtain ⟨hfc_new, hcost_other_sq, hrest_eq⟩ :=
    reroute_bijection_and_other_costs I W hd₂d₁ side y M' M_new' hfc hseg D hRD.hp hRD.hab hRD.hb
      hRD.hrep_ne_supp RD.P₁ RD.M_old RD.M_mid RD.S₂
      (congrArg SimpleGraph.Walk.support hRD.hw_old_eq) hRD.hw_new_supp
      hRD.hP1_len hRD.hMold_len hRD.hMmid_pos hRD.hMmid_int
  have hseg_new_verts : I.segVerts M_new' seg_new = RD.M_mid.support.toFinset :=
    segVerts_eq_of_triple_mid I M_new' hRD.hp RD.P₁ RD.M_mid RD.S₂ hRD.hw_new_supp hRD.hP1_len
  have hseg_cmp := regretCostOfSeg_strict_at_hstar I W side M' M_new' hh_star hh_range
    (by cases side <;> exact ht_shallower)
    ((D.hQ_supp _).mp (List.getElem_mem _)) hvhit_fr
    (by rw [hseg_new_verts, List.mem_toFinset]; exact hRD.hvhit_not)
    (fun x hx => hRD.hMmid_sub x (List.mem_toFinset.mp (hseg_new_verts ▸ hx)))
  obtain ⟨idx_star, hside_y_eq, hside_y_lt⟩ :=
    side_y_cost_cmp I W hd₂ℓ side y M' M_new' hseg hh_star hh_range hrest_eq
      ⟨fun t h1 h2 hlt => hseg_cmp.1 t h1 h2 (by cases side <;> exact hlt), hseg_cmp.2.1, hseg_cmp.2.2⟩
  have hcost_lt : costLt (I.regretCostOfWitness W ℓ d₁ d₂ M_new') (I.regretCostOfWitness W ℓ d₁ d₂ M') :=
    costLt_of_side_quad_lt
      (fun s' y' idx => I.regretCostOfSideQuad W ℓ d₁ d₂ s' y' M_new' idx)
      (fun s' y' idx => I.regretCostOfSideQuad W ℓ d₁ d₂ s' y' M' idx)
      side y idx_star hcost_other_sq hside_y_eq hside_y_lt
  exact ⟨RD.M_new, hRD.hphi_eq, hRD.htf_new, hRD.hvac_new, hfc_new, hRD.hex_v, hRD.hex_e, hcost_lt⟩

end FlpszInstance

end MinorDecomp
